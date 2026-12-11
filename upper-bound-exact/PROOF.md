# Upper Bound on the $K_4$ Ramsey Multiplicity Constant ($C_{89a} \le 0.0301388301229196^*$)

## 1. Main Result

For the $K_4$ Ramsey multiplicity constant $C_{89a} := \inf_W \bigl(t(K_4, W) + t(K_4, 1 - W)\bigr)$ over symmetric measurable graphons $W : [0, 1]^2 \to [0, 1]$, we construct an explicit unequal-weight $m = 7{,}680$-block ($n = 192$ coarse groups $\times$ $q = 40$ sub-blocks, denominator $D = 2^{24}$, total integer weight $W_{\mathrm{sum}} = 503{,}316{,}504$) symmetric step-graphon (`certificate/cert_c89a_k4_ub.json.gz`) certifying the exact 76/77-digit rational upper bound

$$
C_{89a} \le \frac{1347908690412308066654391025445228768846182874475220525538088850924656102407}{44723324857499088630017415751205910180002103085636290898536363352672413155328} = 0.030138830122919503\dots < 0.0301388301229196^*.
$$

| Reference | Exact / Published Upper Bound | Margin (Ours $-$ Reference) |
| --- | --- | --- |
| `[Sta2026]` (unstarred) | $0.030138875647032\ldots$ ($0.0301388757$) | $-4.552411 \times 10^{-8}$ |
| `[Iqb2026]` (starred `*`) | $0.030138835535903\ldots$ ($0.0301388356^*$) | $-5.412984 \times 10^{-9}$ |
| **This Work (`C_89a`)** | **$0.030138830122919503\ldots$ ($0.0301388301229196^*$)** | **Strict improvement** |

## 2. Exact Block-Decomposed Weighted $K_4$ Algebra and 22-Prime CRT

Partition the $m = n q$ blocks into $n = 192$ coarse groups of $q = 40$ sub-blocks each. Between non-adjacent coarse groups $(a, b) \notin E_{\mathrm{frac}}$, the edge density is constant ($C_{a,b} \in \{0, D\}$), while across the $K = 13$ reciprocal fractional neighbor groups $b = \mathrm{nb}[a, k]$ it is given by the $q \times q$ integer matrix $F_q[a, k] \in [0, D]^{q \times q}$. Splitting the edge matrix $P = C + G$ into its coarse constant part $C$ and sparse fractional part $G$ decomposes the 6-edge $K_4$ homomorphism sum rooted at $(a_0, s_0)$ into six exact combinatorial contractions (`EEE + 2*GEE + EGE + 2*GGE + GEG + GGG`, where `GGG` sums over all `6,912` coarse 3-walks).

Evaluating this exact integer sum modulo 20 primes $p_r < 2^{15} = 32{,}768$ ensures every intermediate product is $< 2^{30}$ and every unreduced sum is $< 2^{44} \ll 2^{53}$ (exact within IEEE-754 integer mantissa range, reduced modulo $p_r$ after every contraction). Since $\prod_{r=1}^{20} p_r > 2 \cdot (2 W_{\mathrm{sum}}^4 D^6)$, Chinese Remainder reconstruction recovers the exact 76/77-digit integer numerator uniquely, cross-checked against 2 additional independent primes ($p_{21}, p_{22} < 2^{15}$, collision probability $< 2.3 \times 10^{-10}$).

## 3. Verification Stack and Scope

- **Pure Python Stdlib Audit (`verify/verify_stdlib.py` & `verify/test_negative_controls.py`)**: Verifies exact symmetry of `Cc_r`, reciprocity of `nb`, transpose symmetry of all $192 \times 13$ blocks `F_q`, bounds $0 \le F_q \le D$, positive weights `W_q`, 3/3 exact `Fraction` $O(m^4)$ equivalence checks of the 6-term block decomposition on synthetic unequal-weight instances with 3-walks, strict rational improvement over `[Iqb2026]` and `< 301388301229196 / 10^{16}`, and 8/8 adversarial negative controls rejected.
- **Bit-Exact 22-Prime CRT Evaluator (`verify/verify_engine1_crt.py`)**: Reconstructs the exact 76/77-digit rational $c_4(W)$ modulo 20 + 2 independent primes $< 2^{15}$ (plus 3/3 $O(m^4)$ self-tests) on CPU or GPU and confirms exact equality with `claimed_c4_num / claimed_c4_den` and strict improvement over `[Iqb2026]`.
- **Graphon realization bound**: Relies on the standard step-graphon blow-up inequality $C_{89a} \le t(K_4, W) + t(K_4, 1 - W)$ (Thomason 1989; Lovász 2012). Marked with `*` as a computer-assisted certificate pending independent third-party replay.

## 4. References

- **[Iqb2026]** Live `teorth/optimizationproblems` `constants/89a.md` (`0.0301388356*`, $3{,}840$-block step graphon).
- **[Lov2012]** L. Lovász, *Large Networks and Graph Limits*, Amer. Math. Soc. Colloq. Publ. **60**, 2012.
- **[Tho1989]** A. Thomason, *A disproof of a conjecture of Erdős in Ramsey theory*, J. London Math. Soc. (2) **39** (1989), 246--255.
