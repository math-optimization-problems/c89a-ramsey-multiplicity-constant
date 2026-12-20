module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ramsey Multiplicity Constant of $K_4$ ($C_{89a}$): Upper Bound Challenge

Defines the Ramsey multiplicity constant $C_{89a}$ of $K_4$ directly from finite 2-colourings of
$K_n$:
$$C_{89a} = \limsup_{n \to \infty} \frac{\min_c k_4(K_n, c)}{\binom{n}{4}}$$
where $k_4(K_n, c)$ counts monochromatic $4$-cliques in an edge $2$-colouring $c$ of $K_n$.

The four theorems below certify:
1. `RamseyK4Certs.c89a_le_exact`:
   $C_{89a} \le \frac{1347908690412308066654391025445228768846182874475220525538088850924656102407}{44723324857499088630017415751205910180002103085636290898536363352672413155328} = 0.03013883012291950177\ldots$
2. `RamseyK4Certs.c89a_le_decimal_ub`:
   $C_{89a} \le \frac{301388301229196}{10^{16}} = 0.0301388301229196$.
3. `RamseyK4Certs.c89a_strictly_improves_iqb2026`:
   strict improvement over `[Iqb2026]`
   ($3402599865074642607619208992710681433031188189 / 112897522567561279654024573755282330124025856000$).
4. `RamseyK4Certs.c89a_strictly_improves_sta2026`:
   strict improvement over `[Sta2026]`
   ($544416702963479534354424655876570459894446711323 / 18063603610809804744643931800845172819844136960000$).
-/

@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators

/-- Unordered pairs of distinct vertices in `Fin n` (represented as ordered pairs `i < j`). -/
def edgeFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- A 2-coloring of the edges of `K_n` (value on unordered pair `{i, j}` read at `(i, j)` with `i < j`). -/
abbrev EdgeColoring (n : ℕ) := (Fin n × Fin n) → Bool

/-- Predicate that a 4-element vertex subset `s` is monochromatic red (`true`) under `c`. -/
def isMonoRed (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = true

/-- Predicate that a 4-element vertex subset `s` is monochromatic blue (`false`) under `c`. -/
def isMonoBlue (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = false

instance instDecidableIsMonoRed (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) :
    Decidable (isMonoRed n c s) :=
  inferInstanceAs (Decidable (∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = true))

instance instDecidableIsMonoBlue (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) :
    Decidable (isMonoBlue n c s) :=
  inferInstanceAs (Decidable (∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = false))

/-- Number of monochromatic `K_4` subgraphs in a 2-coloring `c` of `K_n`. -/
def monoK4Count (n : ℕ) (c : EdgeColoring n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard 4).sum fun s =>
    (if isMonoRed n c s then 1 else 0) + (if isMonoBlue n c s then 1 else 0)

/-- Minimum number of monochromatic `K_4` subgraphs over all 2-colorings of `K_n`. -/
noncomputable def minMonoK4 (n : ℕ) : ℕ :=
  sInf (Set.range (monoK4Count n))

/-- The Ramsey multiplicity constant `C_89a` of `K_4`:
    `lim sup_{n → ∞} (min k_4(K_n)) / C(n, 4)`. -/
noncomputable def ramseyMultiplicityK4 : ℝ :=
  Filter.limsup (fun n : ℕ => (minMonoK4 n : ℝ) / (Nat.choose n 4 : ℝ)) Filter.atTop

/-- Main certified exact rational upper bound on `C_89a = ramseyMultiplicityK4`. -/
theorem c89a_le_exact :
    ramseyMultiplicityK4 ≤
      (1347908690412308066654391025445228768846182874475220525538088850924656102407 : ℝ) /
        44723324857499088630017415751205910180002103085636290898536363352672413155328 := by
  sorry

/-- Rounded decimal upper bound `C_89a ≤ 301388301229196 / 10^16`. -/
theorem c89a_le_decimal_ub :
    ramseyMultiplicityK4 ≤ (301388301229196 : ℝ) / 10000000000000000 := by
  sorry

/-- Strict improvement over `[Iqb2026]` (`3402599865074642607619208992710681433031188189 / 112897522567561279654024573755282330124025856000`). -/
theorem c89a_strictly_improves_iqb2026 :
    ramseyMultiplicityK4 <
      (3402599865074642607619208992710681433031188189 : ℝ) /
        112897522567561279654024573755282330124025856000 := by
  sorry

/-- Strict improvement over `[Sta2026]` (`544416702963479534354424655876570459894446711323 / 18063603610809804744643931800845172819844136960000`). -/
theorem c89a_strictly_improves_sta2026 :
    ramseyMultiplicityK4 <
      (544416702963479534354424655876570459894446711323 : ℝ) /
        18063603610809804744643931800845172819844136960000 := by
  sorry

end RamseyK4Certs
