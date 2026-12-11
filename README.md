# $K_4$ Ramsey Multiplicity Constant Upper Bound (`C_89a`)

This repository contains a self-contained computer-assisted unequal-weight $m = 7{,}680$-block step-graphon certificate establishing the upper bound

$$
C_{89a} \le \frac{1347908690412308066654391025445228768846182874475220525538088850924656102407}{44723324857499088630017415751205910180002103085636290898536363352672413155328} = 0.030138830122919503\ldots < 0.0301388301229196^*
$$

for the $K_4$ Ramsey multiplicity constant (`teorth/optimizationproblems`, `constants/89a.md`), improving on `[Iqb2026]` (`0.0301388356*`) by $-5.41 \times 10^{-9}$ and on `[Sta2026]` (`0.0301388757`) by $-4.55 \times 10^{-8}$.

> **Verification status**: Computer-assisted exact rational certificate (`*` unverified by a formal proof assistant / awaiting independent third-party replay).

## Directory Layout

- `upper-bound-exact/` — Gzipped JSON step-graphon certificate (`certificate/cert_c89a_k4_ub.json.gz`, 4.70 MiB), pure Python stdlib structural & $O(m^4)$ equivalence verifier (`verify/verify_stdlib.py`), 8/8 negative-control suite (`verify/test_negative_controls.py`), bit-exact 22-prime CRT evaluator (`verify/verify_engine1_crt.py`), proof (`PROOF.md`), and specification (`SPEC.md`).
- `SHA256SUMS.txt` — SHA-256 integrity manifest for all tracked files.

## Quick Verification

```bash
python3 -I upper-bound-exact/verify/verify_stdlib.py
python3 -I upper-bound-exact/verify/test_negative_controls.py
python3 upper-bound-exact/verify/verify_engine1_crt.py --device cpu
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
