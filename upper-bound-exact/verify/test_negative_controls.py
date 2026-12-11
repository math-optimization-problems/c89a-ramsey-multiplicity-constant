#!/usr/bin/env python3
"""8 adversarial negative controls for the C_89a K_4 Ramsey multiplicity certificate."""

import copy
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PKG_ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import verify_stdlib as vstd

DEFAULT_CERT = os.path.join(PKG_ROOT, "certificate", "cert_c89a_k4_ub.json.gz")


def build_mutations(orig):
    muts = []

    # NC01: Break Cc_r symmetry
    c = copy.deepcopy(orig)
    c["Cc_r"][0][1] = 1 - c["Cc_r"][0][1]
    muts.append(("NC01_broken_Ccr_symmetry", c))

    # NC02: Non-binary entry in Cc_r
    c = copy.deepcopy(orig)
    c["Cc_r"][0][0] = 2
    muts.append(("NC02_nonbinary_Ccr", c))

    # NC03: Break F_q transpose symmetry
    c = copy.deepcopy(orig)
    c["F_q"][0][0][0][1] = (c["F_q"][0][0][0][1] + 1) % (c["D"] + 1)
    muts.append(("NC03_broken_Fq_transpose_sym", c))

    # NC04: F_q > D (probability > 1)
    c = copy.deepcopy(orig)
    c["F_q"][0][0][0][0] = c["D"] + 1
    muts.append(("NC04_Fq_gt_D", c))

    # NC05: Negative F_q
    c = copy.deepcopy(orig)
    c["F_q"][0][0][0][0] = -1
    muts.append(("NC05_negative_Fq", c))

    # NC06: Zero block weight W_q = 0
    c = copy.deepcopy(orig)
    c["W_q"][0][0] = 0
    muts.append(("NC06_zero_weight_Wq", c))

    # NC07: Tampered W_sum
    c = copy.deepcopy(orig)
    c["W_sum"] += 1
    muts.append(("NC07_tampered_W_sum", c))

    # NC08: False claimed_c4 >= [Iqb2026]
    c = copy.deepcopy(orig)
    c["claimed_c4_num"] = "3402599865074642607619208992710681433031188190"
    c["claimed_c4_den"] = "112897522567561279654024573755282330124025856000"
    muts.append(("NC08_claimed_c4_ge_Iqb2026", c))

    return muts


def main():
    t0 = time.time()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    orig, _ = vstd.load_cert(cert_path)
    muts = build_mutations(orig)
    ok_all = True
    for name, mcert in muts:
        rej = False
        msg = ""
        try:
            vstd.verify_certificate_stdlib(mcert)
        except Exception as exc:
            rej = True
            msg = str(exc)
        ok_all = ok_all and rej
        print(f"  [{'PASS' if rej else 'FAIL'}] {name:30s} | REJ={rej} ({msg[:55]})")
    print(f"SUMMARY: {'8/8' if ok_all else 'FAIL'} negative controls rejected ({time.time()-t0:.2f}s)")
    if not ok_all:
        sys.exit(1)


if __name__ == "__main__":
    main()
