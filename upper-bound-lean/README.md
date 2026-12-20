# Upper Bound on the Ramsey Multiplicity Constant of $K_4$ ($C_{89a}$)

We prove the following exact rational upper bound using Lean toolchain v4.36.0 and Mathlib v4.36.0:

$$C_{89a} \le \frac{1347908690412308066654391025445228768846182874475220525538088850924656102407}{44723324857499088630017415751205910180002103085636290898536363352672413155328} = 0.03013883012291950177\ldots \le \frac{301388301229196}{10^{16}}$$

from the finite-graph definition of `ramseyMultiplicityK4` over 2-colorings of $K_n$. Lean bounds the $\limsup$ of the minimum monochromatic $K_4$ densities; its equality with the ordinary limit follows from standard subset averaging, which is not formalized here. The numerical bound is unchanged from `[Du2026-89a]`: this Lean development formalizes its derivation from finite 2-colorings and its exact evaluation using the unequal-weight 7,680-block ($192 \times 40$) step-graphon certificate.

## Main results (`Challenge.lean` / `Solution.lean`)

- `RamseyK4Certs.c89a_le_exact`: Exact rational upper bound from the 7,680-block ($192 \times 40$) unequal-weight rational step graphon ($D = 2^{24}$, $W = 503{,}316{,}504$) introduced in `[Du2026-89a]`.
- `RamseyK4Certs.c89a_le_decimal_ub`: Decimal upper bound $C_{89a} \le 301388301229196 / 10^{16}$ (rounded upward to 16 decimal places).
- `RamseyK4Certs.c89a_strictly_improves_iqb2026`: Strict improvement over the rational upper bound of `[Iqb2026]` (Rahim Iqbal, 2026; $3402599865074642607619208992710681433031188189 / 112897522567561279654024573755282330124025856000 \approx 0.030138835536$).
- `RamseyK4Certs.c89a_strictly_improves_sta2026`: Strict improvement over the rational upper bound of `[Sta2026]` (I. Staroselets, 2026; $544416702963479534354424655876570459894446711323 / 18063603610809804744643931800845172819844136960000 \approx 0.030138875647$).

## Proof Architecture

1. `RamseyK4Certs/WeightedGraphonDef.lean`: Finite-coloring bound for step graphons with integer block weights and rational edge probabilities, transferring to `ramseyMultiplicityK4`.
2. `RamseyK4Certs/WitnessData/MacroGraph.lean`, `MacroCombinatorics.lean`, `Subgraph11.lean`, `Subgraph11BridgeLower.lean`, `Subgraph11BridgeUpper.lean`, `WitnessSpec.lean`, `WitnessDirSpec.lean`: The 7,680-block witness has 192 macroblocks (forming a 13-regular macrograph with 1,248 edges), each split into 40 microblocks; the 64 edge subsets of $K_4$ are grouped into 11 isomorphism classes via a sparse-complement reduction. For $C_4$ the evaluator uses a bipartite cover decomposition; for $K_4$ it sums over the 288 increasing macroblock quadruples supported on all six edges.
3. `RamseyK4Certs/FastKernel.lean`, `FastKernelAccel.lean`, `KroneckerMul.lean`, `KernelSoundness*.lean`: Kronecker-packed integer evaluation and its correctness proofs.
4. `RamseyK4Certs/Assembly.lean`, `RamseyK4Certs/Constant_89a.lean`, `Solution.lean`: `Assembly.lean` combines the 172 evaluation shards into the 22 concrete red/blue subgraph sums; `Constant_89a.lean` derives the exact upper bound and three corollaries from those 22 sums; `Solution.lean` publicly re-exports `RamseyK4Certs.Constant_89a`.

## References

- **[Erd1962]** P. Erdős, *On the number of complete subgraphs contained in certain graphs*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 7 (1962), 459–464.
- **[Tho1989]** A. Thomason, *A disproof of a conjecture of Erdős in Ramsey theory*, J. London Math. Soc. (2) 39 (1989), 246–255.
- **[PPSS2024]** O. Parczyk, S. Pokutta, C. Spiegel, and T. Szabó, *New Ramsey multiplicity bounds and search heuristics*, Foundations of Computational Mathematics 25 (2025), 1777–1814, [doi:10.1007/s10208-024-09675-6](https://doi.org/10.1007/s10208-024-09675-6).
- **[Sta2026]** I. Staroselets, *Certified 7680-block continuous balanced sign-split step graphon for the Ramsey multiplicity of $K_4$* (November 2026; [GitHub commit `477024c` (`c89_certificate_package`)](https://github.com/sunil123456897/lean-dag-rsi/tree/477024cffe4b2e28c6b310e879e38617d969f3ef/c89_certificate_package)).
- **[Iqb2026]** Rahim Iqbal, *Certified 3840-block step graphon for the Ramsey multiplicity of $K_4$: $C_{89} \le 0.0301388356$* (December 2026; [GitHub commit `00d4e4a` (`examples/erdos_c89a`)](https://github.com/abdulrahimiqbal/verified-world-records/tree/00d4e4acac99c86358b61959a5b7b0019b10a453/examples/erdos_c89a)).
- **[Du2026-89a]** G. Du, *Unequal-weight 7,680-block step-graphon upper bound ($0.0301388301229196$) for the Ramsey multiplicity of $K_4$* (December 2026; [GitHub commit `7a90379`](https://github.com/math-optimization-problems/c89a-ramsey-multiplicity-constant/tree/7a90379e6ccdb4b74fc9b5367e3d151960dbc837)).
- **[TaoOpt-89a]** D. Davis, P. Ivanisvili, T. Tao, and contributors, *Optimization Constants in Mathematics — Constant 89a*, [teorth.github.io/optimizationproblems/constants/89a.html](https://teorth.github.io/optimizationproblems/constants/89a.html).

## Build and Verification

Run from `upper-bound-lean/`:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

Building `Challenge.lean` emits four expected `sorry` warnings for its Comparator placeholders (`Solution.lean` does not import `Challenge.lean`). The four main theorems in `RamseyK4Certs.Constant_89a` depend only on `propext`, `Classical.choice`, and `Quot.sound` (verifiable via `#print axioms` and external Comparator checking with `comparator.json`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE) (matching `[Du2026-89a]`).
