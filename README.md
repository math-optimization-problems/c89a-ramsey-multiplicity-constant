# $K_4$ Ramsey Multiplicity Constant Upper Bound (`C_89a`)

This repository establishes the upper bound

$$
C_{89a} \le \frac{1347908690412308066654391025445228768846182874475220525538088850924656102407}{44723324857499088630017415751205910180002103085636290898536363352672413155328} = 0.03013883012291950177\ldots \le \frac{301388301229196}{10^{16}}
$$

for the $K_4$ Ramsey multiplicity constant (`teorth/optimizationproblems`, `constants/89a.md`), improving on `[Iqb2026]` (`0.0301388356*`) by $-5.41 \times 10^{-9}$ and on `[Sta2026]` (`0.0301388757`) by $-4.55 \times 10^{-8}$.

## Directory Layout

- [`upper-bound-lean/`](upper-bound-lean/) — **Lean 4.36.0 formalization** (`Mathlib v4.36.0`, standard axioms `propext`, `Classical.choice`, `Quot.sound`) deriving the exact rational upper bound above from finite 2-colorings of $K_n$ via the unequal-weight $7{,}680$-block ($192 \times 40$) step-graphon certificate (`RamseyK4Certs.c89a_le_exact`, `c89a_le_decimal_ub`, `c89a_strictly_improves_iqb2026`, `c89a_strictly_improves_sta2026`). Lean bounds the $\limsup$ of minimum monochromatic $K_4$ densities; equality with the ordinary limit follows from standard subset averaging (not formalized here).
- [`upper-bound-exact/`](upper-bound-exact/) — **Original computer-assisted exact rational certificate** (commit `7a90379`): gzipped JSON step-graphon certificate (`certificate/cert_c89a_k4_ub.json.gz`, 4.70 MiB), pure Python stdlib structural & $O(m^4)$ equivalence verifier (`verify/verify_stdlib.py`), 8/8 negative-control suite (`verify/test_negative_controls.py`), bit-exact 22-prime CRT evaluator (`verify/verify_engine1_crt.py`), proof (`PROOF.md`), and specification (`SPEC.md`).
- `SHA256SUMS.txt` — SHA-256 integrity manifest for all tracked files, excluding `SHA256SUMS.txt` itself.

## Quick Verification

### Lean 4.36.0 formalization (`upper-bound-lean/`)

```bash
cd upper-bound-lean
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

### Exact rational certificate (`upper-bound-exact/`)

```bash
python3 -I upper-bound-exact/verify/verify_stdlib.py
python3 -I upper-bound-exact/verify/test_negative_controls.py
python3 upper-bound-exact/verify/verify_engine1_crt.py --device cpu
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
