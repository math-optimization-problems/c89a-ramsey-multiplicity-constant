#!/usr/bin/env python3
"""Independent Bit-Exact 22-Prime CRT Verifier for C_89a K_4 Ramsey Multiplicity.

Runs on GPU (--device cuda:0) or CPU (--device cpu) using primes p < 2^15 = 32,768:
- Every modular value is an exact integer in [0, p-1] < 2^15.
- Every product a*b is exact < 2^30; every sum of up to 15,360 products is exact < 2^44 << 2^53.
- Reduced modulo p after every product and sum -> bit-exact modular integer arithmetic.
- Cross-checked with 2 independent extra primes (collision prob < 2.3e-10) plus a built-in
  3-instance exact O(m^4) exact Fraction equivalence self-test.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import numpy as np
import torch

HERE = os.path.dirname(os.path.abspath(__file__))
PKG_ROOT = os.path.dirname(HERE)
DEFAULT_CERT = os.path.join(PKG_ROOT, "certificate", "cert_c89a_k4_ub.json.gz")

IQB2026_FRAC = Fraction(
    3402599865074642607619208992710681433031188189,
    112897522567561279654024573755282330124025856000,
)


def primes_below(limit: int, count: int) -> list[int]:
    out = []
    cand = limit - 1 if (limit - 1) % 2 == 1 else limit - 2
    while cand >= 3 and len(out) < count:
        is_p = True
        d = 3
        while d * d <= cand:
            if cand % d == 0:
                is_p = False
                break
            d += 2
        if is_p:
            out.append(cand)
        cand -= 2
    return out


def build_walks(nb: np.ndarray) -> np.ndarray:
    n, K = nb.shape
    nb_pos = [{int(nb[a, k]): k for k in range(K)} for a in range(n)]
    walks = []
    for a in range(n):
        for k in range(K):
            c = int(nb[a, k])
            for j in range(K):
                b = int(nb[c, j])
                if b in nb_pos[a]:
                    walks.append((a, k, c, j, b, nb_pos[a][b]))
    return np.array(walks, dtype=np.int64) if walks else np.zeros((0, 6), dtype=np.int64)


def exact_crt_weighted_c4(
    Cc_r_int: np.ndarray,
    nb: np.ndarray,
    F_r_int: np.ndarray,
    D: int,
    W_int: np.ndarray,
    device: torch.device,
    verbose: bool = True,
) -> Fraction:
    n, K, q, _ = F_r_int.shape
    W_tot = int(W_int.sum())
    assert n * q <= 32768
    walks = build_walks(nb)

    is_frac = np.zeros((n, n), dtype=bool)
    for a in range(n):
        is_frac[a, nb[a]] = True
    Cc_r_scaled = np.where(is_frac, 0, Cc_r_int * D).astype(np.int64)
    Cc_b_scaled = np.where(is_frac, 0, (1 - Cc_r_int) * D).astype(np.int64)
    F_b_int = D - F_r_int

    bound = 2 * (W_tot ** 4) * (D ** 6)
    P_list = primes_below(1 << 15, 60)
    need = []
    prod_p = 1
    for p in P_list:
        need.append(p)
        prod_p *= p
        if prod_p > 2 * bound:
            break
    extra1 = P_list[len(need)]
    extra2 = P_list[len(need) + 1]
    all_primes = need + [extra1, extra2]

    nb_t = torch.tensor(nb, dtype=torch.long, device=device)
    ar_n = torch.arange(n, dtype=torch.long, device=device)
    walks_t = torch.tensor(walks, dtype=torch.long, device=device) if len(walks) > 0 else None
    if len(walks) > 0:
        w_a, w_k, w_c, w_j, w_b, w_kb = walks_t.T
        c_np = walks[:, 2]
        b_np = walks[:, 4]
        touch = []
        for a0 in range(n):
            Nset = set(map(int, nb[a0]))
            idx = [w for w in range(len(walks)) if int(c_np[w]) in Nset or int(b_np[w]) in Nset]
            touch.append(torch.tensor(idx, dtype=torch.long, device=device))
    else:
        touch = [torch.empty(0, dtype=torch.long, device=device) for _ in range(n)]

    @torch.no_grad()
    def eval_mod(p: int) -> int:
        pf = float(p)
        Pw = torch.tensor((W_int % p).astype(np.float64), dtype=torch.float64, device=device)
        ps = torch.remainder(Pw.sum(dim=-1), pf)
        total = 0

        for Cc0_np, F0_np in ((Cc_r_scaled, F_r_int), (Cc_b_scaled, F_b_int)):
            Cc = torch.tensor((Cc0_np % p).astype(np.float64), dtype=torch.float64, device=device)
            F = torch.tensor((F0_np % p).astype(np.float64), dtype=torch.float64, device=device)
            Cnn = Cc[nb_t[:, :, None], nb_t[:, None, :]]
            Cn2 = Cc[nb_t[nb_t], ar_n[:, None, None]]
            Cnb = Cc[nb_t]

            if len(walks) > 0:
                nW = len(walks)
                T0 = torch.empty((nW, q), dtype=torch.float64, device=device)
                for st in range(0, nW, 2048):
                    ed = min(st + 2048, nW)
                    M1 = torch.remainder(F[w_a[st:ed], w_k[st:ed]] * Pw[w_c[st:ed]][:, None, :], pf)
                    M2 = torch.remainder(F[w_c[st:ed], w_j[st:ed]] * Pw[w_b[st:ed]][:, None, :], pf)
                    Pm = torch.remainder(torch.matmul(M1, M2), pf)
                    T0[st:ed] = torch.remainder(torch.remainder(Pm * F[w_a[st:ed], w_kb[st:ed]], pf).sum(dim=-1), pf)

            B_chunk = min(q, 40)
            chunk_w = 128 if q >= 64 else 256
            for a0 in range(n):
                V = Cc[a0][None, :, None].expand(q, n, q).clone()
                V[:, nb_t[a0], :] = F[a0].transpose(0, 1)
                U = torch.remainder(V * Pw[None, :, :], pf)

                N_idx = nb_t[a0]
                us0 = torch.remainder(Cc[a0] * ps, pf)
                H0 = torch.remainder(torch.remainder(Cc * us0[None, :], pf) @ Cc, pf)
                CN = Cc[N_idx]
                A0_mod = None
                if len(walks) > 0:
                    al = Cc[a0]
                    al_cb = torch.remainder(al[w_c] * al[w_b], pf)
                    w_scale = torch.remainder(al_cb[:, None] * T0, pf)
                    A0 = torch.zeros((n, q), dtype=torch.float64, device=device)
                    A0.index_add_(0, w_a, w_scale)
                    A0_mod = torch.remainder(A0, pf)
                tw = touch[a0]

                for b0 in range(0, q, B_chunk):
                    b1 = min(b0 + B_chunk, q)
                    Ub = U[b0:b1]
                    Un = Ub[:, nb_t, :]
                    us = torch.remainder(Ub.sum(dim=-1), pf)
                    fu = torch.remainder(torch.einsum("akst,bakt->baks", F, Un), pf)

                    CV = torch.remainder(Cc[None, :, :] * us[:, None, :], pf)
                    us_CN = torch.remainder(us[:, N_idx, None] * CN[None, :, :], pf)
                    H = torch.remainder(H0[None, :, :] + torch.remainder(torch.einsum("kx,bky->bxy", CN, us_CN), pf), pf)

                    EEE = torch.remainder(torch.remainder(H * CV, pf).sum(dim=-1), pf)
                    Hg = H[:, nb_t, ar_n[:, None]]
                    GEE = torch.remainder(torch.remainder(fu * Hg[:, :, :, None], pf).sum(dim=2), pf)

                    qq = torch.remainder(torch.remainder(Ub[:, :, None, :] * fu, pf).sum(dim=-1), pf)
                    Y = torch.remainder(torch.einsum("bck,cka->bca", qq, Cnb), pf)
                    EGE = torch.remainder(torch.remainder(Cc[None, :, :] * Y.transpose(1, 2), pf).sum(dim=-1), pf)

                    fuc = fu[:, nb_t, :, :]
                    z = torch.remainder(torch.einsum("akl,baklu->baku", Cn2, fuc), pf)
                    Un_z = torch.remainder(Un * z, pf)
                    GGE = torch.remainder(torch.einsum("akst,bakt->bas", F, Un_z), pf)

                    u_t = torch.remainder(torch.einsum("akl,bals->baks", Cnn, fu), pf)
                    GEG = torch.remainder(torch.remainder(fu * u_t, pf).sum(dim=2), pf)

                    GGG = torch.zeros_like(GEE)
                    if len(walks) > 0:
                        GGG = torch.remainder(GGG + A0_mod[None, :, :], pf)
                        if len(tw) > 0:
                            for st in range(0, len(tw), chunk_w):
                                tw_c = tw[st:st + chunk_w]
                                twa = w_a[tw_c]; twk = w_k[tw_c]; twc = w_c[tw_c]
                                twj = w_j[tw_c]; twb = w_b[tw_c]; twkb = w_kb[tw_c]
                                M1 = torch.remainder(F[twa, twk][None] * Ub[:, twc, None, :], pf)
                                M2 = torch.remainder(F[twc, twj][None] * Ub[:, twb, None, :], pf)
                                Pm = torch.remainder(torch.matmul(M1, M2), pf)
                                g = torch.remainder(torch.remainder(Pm * F[twa, twkb][None], pf).sum(dim=-1), pf)
                                GGG.index_add_(1, twa, g)
                                GGG = torch.remainder(GGG, pf)

                    S = torch.remainder(EEE[:, :, None] + 2.0 * GEE + EGE[:, :, None] + 2.0 * GGE + GEG + GGG, pf)
                    rsum = torch.remainder(torch.remainder(Ub * S, pf).sum(dim=(1, 2)), pf)
                    blk_sum = int(round(float(torch.remainder(torch.remainder(Pw[a0, b0:b1] * rsum, pf).sum(), pf).item())))
                    total = (total + blk_sum) % p
        return total

    t0 = time.perf_counter()
    residues = []
    for idx_p, p in enumerate(all_primes):
        residues.append(eval_mod(p))
        if verbose and ((idx_p + 1) % 5 == 0 or (idx_p + 1) == len(all_primes)):
            print(f"  [CRT {device}] {idx_p+1}/{len(all_primes)} primes done ({time.perf_counter()-t0:.1f}s)", flush=True)

    M = math.prod(need)
    N = 0
    for r, p in zip(residues[:len(need)], need):
        Mi = M // p
        N = (N + r * Mi * pow(Mi, -1, p)) % M
    assert 0 <= N <= bound, f"CRT bound violation: N={N} > bound={bound}"
    assert N % extra1 == residues[-2], "CRT extra prime 1 check FAILED!"
    assert N % extra2 == residues[-1], "CRT extra prime 2 check FAILED!"
    return Fraction(N, (W_tot ** 4) * (D ** 6))


def run_selftest(device: torch.device) -> None:
    sys.path.insert(0, HERE)
    import verify_stdlib as vstd

    rng = random.Random(20261204)
    for trial in range(3):
        n, K, q, D = 5, 2, 2, 16
        nb = [[1, 2], [0, 2], [0, 1], [3, 4], [4, 3]] if trial == 0 else [[1, 2], [0, 2], [0, 1], [4, 3], [3, 4]]
        nb_pos = [{nb[a][k]: k for k in range(K)} for a in range(n)]
        Cc_r = [[0] * n for _ in range(n)]
        for a in range(n):
            for b in range(a, n):
                v = rng.randint(0, 1)
                Cc_r[a][b] = Cc_r[b][a] = v
        W_q = [[rng.randint(1, 7) for _ in range(q)] for _ in range(n)]
        F_q = [[[[0] * q for _ in range(q)] for _ in range(K)] for _ in range(n)]
        for a in range(n):
            for k in range(K):
                b = nb[a][k]
                if a < b:
                    for s in range(q):
                        for t in range(q):
                            v = rng.randint(0, D)
                            F_q[a][k][s][t] = v
                            F_q[b][nb_pos[b][a]][t][s] = v
                elif a == b:
                    for s in range(q):
                        for t in range(s, q):
                            v = rng.randint(0, D)
                            F_q[a][k][s][t] = F_q[a][k][t][s] = v
        f_bf = vstd.brute_force_k4_fraction(Cc_r, nb, F_q, D, W_q)
        f_crt = exact_crt_weighted_c4(
            np.array(Cc_r, dtype=np.int64),
            np.array(nb, dtype=np.int64),
            np.array(F_q, dtype=np.int64),
            D,
            np.array(W_q, dtype=np.int64),
            device,
            verbose=False,
        )
        assert f_bf == f_crt, f"CRT selftest trial {trial} mismatch: {f_bf} != {f_crt}"


def main():
    ap = argparse.ArgumentParser(description="Bit-exact 22-prime CRT verifier for C_89a.")
    ap.add_argument("--cert", default=DEFAULT_CERT)
    ap.add_argument("--device", default="cuda:0" if torch.cuda.is_available() else "cpu")
    ap.add_argument("--selftest-only", action="store_true")
    args = ap.parse_args()

    dev = torch.device(args.device)
    run_selftest(dev)
    if args.selftest_only:
        print(f"PASS [CRT selftest 3/3 exact O(m^4) Fraction match on {dev}]")
        return

    sys.path.insert(0, HERE)
    import verify_stdlib as vstd

    cert, sha = vstd.load_cert(args.cert)
    vstd.verify_certificate_stdlib(cert)

    t0 = time.perf_counter()
    c4_ex = exact_crt_weighted_c4(
        np.array(cert["Cc_r"], dtype=np.int64),
        np.array(cert["nb"], dtype=np.int64),
        np.array(cert["F_q"], dtype=np.int64),
        int(cert["D"]),
        np.array(cert["W_q"], dtype=np.int64),
        dev,
        verbose=True,
    )
    dt = time.perf_counter() - t0
    expected = Fraction(int(cert["claimed_c4_num"]), int(cert["claimed_c4_den"]))
    assert c4_ex == expected, f"EXACT MISMATCH: {c4_ex} != {expected}"
    assert c4_ex < IQB2026_FRAC, "Does not beat [Iqb2026]!"
    print(json.dumps({
        "result": "PASS",
        "device": str(dev),
        "cert_sha256": sha,
        "c4_exact_num": str(c4_ex.numerator),
        "c4_exact_den": str(c4_ex.denominator),
        "beats_Iqb2026": True,
        "elapsed_s": round(dt, 2),
    }, indent=2))


if __name__ == "__main__":
    main()
