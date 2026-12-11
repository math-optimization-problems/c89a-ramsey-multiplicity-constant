# Specification: $K_4$ Ramsey Multiplicity Constant Upper Bound (`C_89a`)

## 1. Constant and Weighted Step-Graphon Formula

For a symmetric measurable graphon $W : [0, 1]^2 \to [0, 1]$, the $K_4$ Ramsey multiplicity is
$$c_4(W) := t(K_4, W) + t(K_4, 1 - W) = \int_{[0, 1]^4} \left(\prod_{1 \le r < s \le 4} W(x_r, x_s) + \prod_{1 \le r < s \le 4} (1 - W(x_r, x_s))\right) dx_1\,dx_2\,dx_3\,dx_4,$$
and $C_{89a} := \inf_W c_4(W)$.

For a weighted step-graphon on $m = n q$ blocks with positive integer weights $w_i \ge 1$ ($W_{\mathrm{tot}} = \sum_{i=1}^m w_i$) and symmetric integer edge-probability numerators $P_{ij} \in \{0, 1, \dots, D\}$ (denominator $D > 0$),
$$C_{89a} \le c_4(W) = \frac{1}{W_{\mathrm{tot}}^4 D^6} \sum_{i, j, k, l = 1}^m w_i w_j w_k w_l \left(P_{ij} P_{ik} P_{il} P_{jk} P_{jl} P_{kl} + \bar P_{ij} \bar P_{ik} \bar P_{il} \bar P_{jk} \bar P_{jl} \bar P_{kl}\right),$$
where $\bar P_{ij} := D - P_{ij}$.

## 2. Certificate Schema (`certificate/cert_c89a_k4_ub.json.gz`)

Lossless gzipped pure JSON (`4,929,767` bytes, SHA-256 `e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222`):
- `schema`: `"C89a_K4_RAMSEY_WEIGHTED_GRAPHON_V1"`
- `n = 192`, `K = 13`, `q = 40`, `m = 7680`, `D = 16777216` ($2^{24}$), `W_sum = 503316504`
- `Cc_r`: $192 \times 192$ symmetric binary matrix (`0` or `1`) giving coarse red/blue values outside fractional neighbor pairs
- `nb`: $192 \times 13$ reciprocal neighbor index table (zero diagonal entries, yielding `6,912` coarse 3-walks)
- `W_q`: $192 \times 40$ positive integer block weights (`47,038 <= W_q <= 86,600`)
- `F_q`: $192 \times 13 \times 40 \times 40$ integer block matrices in $[0, D]$ satisfying exact transpose symmetry `F_q[a][k][s][t] == F_q[b][rk][t][s]`
- `claimed_c4_num` / `claimed_c4_den`: exact 76/77-digit rational numerator and denominator matching `0.030138830122919503... < 301388301229196 / 10^16`.

## 3. Exact 22-Prime CRT Guarantee

With $W_{\mathrm{tot}} = 503{,}316{,}504$ and $D = 2^{24}$, the numerator satisfies $0 \le N \le 2 W_{\mathrm{tot}}^4 D^6 < 2^{261}$. Choosing 20 primes $p_1, \dots, p_{20} < 2^{15} = 32{,}768$ gives $\prod_{r=1}^{20} p_r > 2 \cdot (2 W_{\mathrm{tot}}^4 D^6)$, ensuring exact unique integer recovery via CRT while keeping every unreduced inner product sum strictly below $15{,}360 \cdot 2^{30} < 2^{44} \ll 2^{53}$. Two additional primes $p_{21}, p_{22} < 2^{15}$ independently cross-check $N \bmod p_{21}$ and $N \bmod p_{22}$.
