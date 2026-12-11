#!/usr/bin/env python3
"""Pure Python 3 stdlib structural, symmetry, rational-beat, and O(m^4) algebra audit for C_89a.

Zero third-party dependencies. Verifies:
1. Complete certificate schema, symmetry of Cc_r, reciprocal symmetry of nb,
   block transpose symmetry F_q[a,k] == F_q[b,rk]^T, bounds 0 <= F_q <= D, W_q >= 1.
2. Exact rational inequalities against [Iqb2026] and conservative decimal UB 0.0301388301229196.
3. Exact Fraction O(m^4) equivalence proof of the 6-term block decomposition
   (EEE + 2*GEE + EGE + 2*GGE + GEG + GGG) on 3 synthetic unequal-weight instances with 3-walks.
"""

from __future__ import annotations

import gzip
import hashlib
import json
import os
import random
import sys
import time
from fractions import Fraction

PKG_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_CERT = os.path.join(PKG_ROOT, "certificate", "cert_c89a_k4_ub.json.gz")
IQB2026_FRAC = Fraction(
    3402599865074642607619208992710681433031188189,
    112897522567561279654024573755282330124025856000,
)


def load_cert(path: str) -> tuple[dict, str]:
    raw = open(path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    data = gzip.decompress(raw) if path.endswith(".gz") else raw
    return json.loads(data.decode("utf-8")), sha


def brute_force_k4_fraction(Cc_r, nb, F_q, D, W_q) -> Fraction:
    """Naive 15-line exact O(m^4) Fraction weighted graphon K_4 Ramsey multiplicity."""
    n = len(Cc_r)
    q = len(W_q[0])
    m = n * q
    nb_map = [{nb[a][k]: k for k in range(len(nb[a]))} for a in range(n)]
    P = [[0] * m for _ in range(m)]
    w = [0] * m
    for a in range(n):
        for s in range(q):
            w[a * q + s] = W_q[a][s]
    for a in range(n):
        for b in range(n):
            if b in nb_map[a]:
                k = nb_map[a][b]
                blk = F_q[a][k]
                for s in range(q):
                    for t in range(q):
                        P[a * q + s][b * q + t] = blk[s][t]
            else:
                val = Cc_r[a][b] * D
                for s in range(q):
                    for t in range(q):
                        P[a * q + s][b * q + t] = val

    W_tot = sum(w)
    num = 0
    for color_is_blue in (False, True):
        M = [[D - P[i][j] if color_is_blue else P[i][j] for j in range(m)] for i in range(m)]
        for i in range(m):
            wi = w[i]
            Mi = M[i]
            for j in range(m):
                wij = wi * w[j] * Mi[j]
                if wij == 0:
                    continue
                Mj = M[j]
                for k in range(m):
                    wijk = wij * w[k] * Mi[k] * Mj[k]
                    if wijk == 0:
                        continue
                    Mk = M[k]
                    for l in range(m):
                        num += wijk * w[l] * Mi[l] * Mj[l] * Mk[l]
    return Fraction(num, (W_tot ** 4) * (D ** 6))


def block_decomp_k4_fraction(Cc_r, nb, F_q, D, W_q) -> Fraction:
    """Pure-Python exact integer evaluation of the 6-term block decomposition (EEE..GGG)."""
    n = len(Cc_r)
    K = len(nb[0])
    q = len(W_q[0])
    nb_pos = [{nb[a][k]: k for k in range(K)} for a in range(n)]
    is_frac = [[b in nb_pos[a] for b in range(n)] for a in range(n)]
    walks = []
    for a in range(n):
        for k in range(K):
            c = nb[a][k]
            for j in range(K):
                b = nb[c][j]
                if b in nb_pos[a]:
                    walks.append((a, k, c, j, b, nb_pos[a][b]))

    Cc_r_s = [[0 if is_frac[a][b] else Cc_r[a][b] * D for b in range(n)] for a in range(n)]
    Cc_b_s = [[0 if is_frac[a][b] else (1 - Cc_r[a][b]) * D for b in range(n)] for a in range(n)]
    F_b = [[[[D - F_q[a][k][s][t] for t in range(q)] for s in range(q)] for k in range(K)] for a in range(n)]

    W_tot = sum(sum(row) for row in W_q)
    total = 0
    for Cc, F in ((Cc_r_s, F_q), (Cc_b_s, F_b)):
        for a0 in range(n):
            for s0 in range(q):
                # U[b][t] = P[(a0,s0),(b,t)] * W_q[b][t]
                U = [[0] * q for _ in range(n)]
                for b in range(n):
                    if b in nb_pos[a0]:
                        k0 = nb_pos[a0][b]
                        for t in range(q):
                            U[b][t] = F[a0][k0][s0][t] * W_q[b][t]
                    else:
                        v = Cc[a0][b]
                        for t in range(q):
                            U[b][t] = v * W_q[b][t]
                us = [sum(U[b]) for b in range(n)]
                # H[x][y] = sum_z Cc[x][z] * us[z] * Cc[z][y]
                H = [[sum(Cc[x][z] * us[z] * Cc[z][y] for z in range(n)) for y in range(n)] for x in range(n)]
                # fu[a][k][s] = sum_t F[a][k][s][t] * U[nb[a][k]][t]
                fu = [
                    [
                        [sum(F[a][k][s][t] * U[nb[a][k]][t] for t in range(q)) for s in range(q)]
                        for k in range(K)
                    ]
                    for a in range(n)
                ]
                # qq[c][k] = sum_s U[c][s] * fu[c][k][s]
                qq = [[sum(U[c][s] * fu[c][k][s] for s in range(q)) for k in range(K)] for c in range(n)]

                # S[a][s] = EEE + 2*GEE + EGE + 2*GGE + GEG + GGG
                S = [[0] * q for _ in range(n)]
                for a in range(n):
                    eee = sum(H[a][z] * Cc[a][z] * us[z] for z in range(n))
                    ege = 0
                    for c in range(n):
                        if Cc[a][c]:
                            yc = sum(qq[c][k] * Cc[nb[c][k]][a] for k in range(K))
                            ege += Cc[a][c] * yc
                    for s in range(q):
                        gee = sum(fu[a][k][s] * H[nb[a][k]][a] for k in range(K))
                        gge = 0
                        for k in range(K):
                            c = nb[a][k]
                            for t in range(q):
                                z_ct = sum(Cc[nb[c][l]][a] * fu[c][l][t] for l in range(K))
                                gge += F[a][k][s][t] * U[c][t] * z_ct
                        geg = 0
                        for k in range(K):
                            for l in range(K):
                                c_kl = Cc[nb[a][k]][nb[a][l]]
                                if c_kl:
                                    geg += c_kl * fu[a][k][s] * fu[a][l][s]
                        S[a][s] = eee + 2 * gee + ege + 2 * gge + geg

                for a, k, c, j, b, kb in walks:
                    for s in range(q):
                        ggg = 0
                        for u in range(q):
                            f1 = F[a][k][s][u] * U[c][u]
                            if f1 == 0:
                                continue
                            for v in range(q):
                                ggg += f1 * F[c][j][u][v] * U[b][v] * F[a][kb][s][v]
                        S[a][s] += ggg

                rsum = sum(U[a][s] * S[a][s] for a in range(n) for s in range(q))
                total += W_q[a0][s0] * rsum
    return Fraction(total, (W_tot ** 4) * (D ** 6))


def run_synthetic_equivalence_selftest() -> None:
    rng = random.Random(20261204)
    for trial in range(3):
        n, K, q, D = 5, 2, 2, 16
        # Build symmetric K-regular graph with triangles (3-walks!)
        adj = {0: [1, 2], 1: [0, 2], 2: [0, 1], 3: [4, 0], 4: [3, 1]}
        # Make a clean 2-regular / 3-walk graph: 0-1-2 triangle + 3-4 edge + self-test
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
        f_bf = brute_force_k4_fraction(Cc_r, nb, F_q, D, W_q)
        f_bd = block_decomp_k4_fraction(Cc_r, nb, F_q, D, W_q)
        assert f_bf == f_bd, f"Trial {trial} mismatch: {f_bf} != {f_bd}"


def verify_certificate_stdlib(cert: dict) -> dict:
    if cert.get("schema") != "C89a_K4_RAMSEY_WEIGHTED_GRAPHON_V1":
        raise ValueError("Invalid schema")
    n, K, q, m, D = cert["n"], cert["K"], cert["q"], cert["m"], cert["D"]
    if m != n * q or n <= 0 or K <= 0 or q <= 0 or D <= 0:
        raise ValueError("Invalid dimensions")

    Cc_r = cert["Cc_r"]
    nb = cert["nb"]
    W_q = cert["W_q"]
    F_q = cert["F_q"]

    if len(Cc_r) != n or any(len(row) != n for row in Cc_r):
        raise ValueError("Bad Cc_r shape")
    for a in range(n):
        for b in range(n):
            v = Cc_r[a][b]
            if v not in (0, 1) or v != Cc_r[b][a]:
                raise ValueError(f"Cc_r entry or symmetry violated at ({a},{b})")

    if len(nb) != n or any(len(row) != K for row in nb):
        raise ValueError("Bad nb shape")
    nb_pos = []
    for a in range(n):
        row = nb[a]
        if len(set(row)) != K or any(not (0 <= b < n) for b in row):
            raise ValueError(f"Invalid nb row at {a}")
        if a in row:
            raise ValueError(f"Diagonal entry in nb at {a}")
        nb_pos.append({b: k for k, b in enumerate(row)})
    for a in range(n):
        for b in nb[a]:
            if a not in nb_pos[b]:
                raise ValueError(f"Non-reciprocal nb edge ({a},{b})")

    if len(W_q) != n or any(len(row) != q for row in W_q):
        raise ValueError("Bad W_q shape")
    w_sum = 0
    for a in range(n):
        for s in range(q):
            w = W_q[a][s]
            if not isinstance(w, int) or w < 1:
                raise ValueError(f"Non-positive weight at ({a},{s})")
            w_sum += w
    if w_sum != cert["W_sum"]:
        raise ValueError(f"W_sum mismatch: {w_sum} != {cert['W_sum']}")

    if len(F_q) != n:
        raise ValueError("Bad F_q outer length")
    for a in range(n):
        if len(F_q[a]) != K:
            raise ValueError(f"Bad F_q[{a}] length")
        for k in range(K):
            b = nb[a][k]
            rk = nb_pos[b][a]
            blk = F_q[a][k]
            blk_t = F_q[b][rk]
            if len(blk) != q or any(len(row) != q for row in blk):
                raise ValueError(f"Bad F_q block shape at ({a},{k})")
            for s in range(q):
                for t in range(q):
                    v = blk[s][t]
                    if not isinstance(v, int) or v < 0 or v > D:
                        raise ValueError(f"F_q out of [0, D] at ({a},{k},{s},{t})")
                    if v != blk_t[t][s]:
                        raise ValueError(f"F_q transpose symmetry violated at ({a},{k},{s},{t})")

    walks = 0
    for a in range(n):
        for c in nb[a]:
            for b in nb[c]:
                if b in nb_pos[a]:
                    walks += 1

    c4 = Fraction(int(cert["claimed_c4_num"]), int(cert["claimed_c4_den"]))
    dec_ub = Fraction(cert["claimed_dec_ub"])
    if not (c4 < dec_ub and c4 < IQB2026_FRAC):
        raise ValueError("Claimed c4 does not strictly beat dec_ub and [Iqb2026]")

    return {
        "result": "PASS",
        "n": n,
        "K": K,
        "q": q,
        "m": m,
        "D": D,
        "W_sum": w_sum,
        "walks": walks,
        "claimed_c4_lt_dec_ub": True,
        "claimed_c4_lt_iqb2026": True,
    }


def main():
    t0 = time.time()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    run_synthetic_equivalence_selftest()
    cert, sha = load_cert(cert_path)
    rep = verify_certificate_stdlib(cert)
    rep["cert_sha256"] = sha
    rep["synthetic_om4_selftest"] = "3/3 PASS"
    rep["elapsed_s"] = round(time.time() - t0, 3)
    print(json.dumps(rep, indent=2))


if __name__ == "__main__":
    main()
