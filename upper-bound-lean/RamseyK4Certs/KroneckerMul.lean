module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
import RamseyK4Certs.WeightedGraphonDef


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators

def polyEval (B : ℕ) (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * B ^ i

def cauchyCoeff (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if i ≤ k ∧ k - i < m then f i * g (k - i) else 0

theorem polyEval_mul (B n m : ℕ) (f g : ℕ → ℕ) :
    polyEval B n f * polyEval B m g =
      polyEval B (n + m) (cauchyCoeff n m f g) := by
  unfold polyEval cauchyCoeff
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 :
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f i * B ^ i * (g j * B ^ j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, (f i * g j) * B ^ (i + j) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [pow_add]; ring
  rw [h1]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hite : ∀ k ∈ Finset.range (n + m),
      (if i ≤ k ∧ k - i < m then f i * g (k - i) else 0) * B ^ k =
      if i ≤ k ∧ k - i < m then f i * g (k - i) * B ^ k else 0 := by
    intro k _; split_ifs <;> simp
  rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => i + j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro a _ b _ h; omega
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    refine ⟨k - i, Finset.mem_range.mpr hk'.2.2, by omega⟩
  · intro j _
    have : i + j - i = j := by omega
    rw [this]

theorem polyEval_lt_pow (B : ℕ) :
    ∀ k (c : ℕ → ℕ), (∀ i < k, c i < B) → polyEval B k c < B ^ k := by
  intro k
  induction k with
  | zero =>
    intro c _
    simp [polyEval]
  | succ k ih =>
    intro c hc
    unfold polyEval
    rw [Finset.sum_range_succ]
    have hlo : ∑ i ∈ Finset.range k, c i * B ^ i < B ^ k :=
      ih c (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have htop : c k < B := hc k (Nat.lt_succ_self k)
    have hle : c k + 1 ≤ B := htop
    have hmul : (c k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hle
    have hpow : B * B ^ k = B ^ (k + 1) := by rw [pow_succ, mul_comm]
    have hadd : (c k + 1) * B ^ k = c k * B ^ k + B ^ k := by ring
    omega

theorem polyEval_split (B N k : ℕ) (hk : k ≤ N) (c : ℕ → ℕ) :
    polyEval B N c =
      polyEval B k c + B ^ k * polyEval B (N - k) (fun r => c (k + r)) := by
  unfold polyEval
  have hN : N = k + (N - k) := (Nat.add_sub_cancel' hk).symm
  conv_lhs => rw [hN]
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_add]
  ring

theorem polyEval_digit (B N k : ℕ) (hB : 0 < B) (hk : k < N) (c : ℕ → ℕ)
    (hc : ∀ i < N, c i < B) :
    (polyEval B N c / B ^ k) % B = c k := by
  have hBk : 0 < B ^ k := pow_pos hB k
  rw [polyEval_split B N k (Nat.le_of_lt hk) c]
  have hlo : polyEval B k c < B ^ k := polyEval_lt_pow B k c (fun i hi => hc i (lt_trans hi hk))
  rw [Nat.add_mul_div_left _ _ hBk, Nat.div_eq_of_lt hlo, zero_add]
  have hsub : 1 ≤ N - k := by omega
  rw [polyEval_split B (N - k) 1 hsub (fun r => c (k + r))]
  simp only [polyEval, Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one, pow_one]
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (hc k hk)

theorem kronecker_mul_shift_mod (b n m k : ℕ) (f g : ℕ → ℕ)
    (hk : k < n + m)
    (hbound : ∀ r < n + m, cauchyCoeff n m f g r < 2 ^ b) :
    ((polyEval (2 ^ b) n f * polyEval (2 ^ b) m g) >>> (b * k)) % (2 ^ b) =
      cauchyCoeff n m f g k := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul, polyEval_mul]
  exact polyEval_digit (2 ^ b) (n + m) k (pow_pos (by decide) b) hk (cauchyCoeff n m f g) hbound

theorem kronecker_dot_exact (b q : ℕ) (hq : 0 < q) (f g : ℕ → ℕ)
    (hbound : ∀ r < q + q, cauchyCoeff q q f (fun j => g (q - 1 - j)) r < 2 ^ b) :
    ((polyEval (2 ^ b) q f * polyEval (2 ^ b) q (fun j => g (q - 1 - j))) >>> (b * (q - 1))) % (2 ^ b) =
      ∑ i ∈ Finset.range q, f i * g i := by
  have hk : q - 1 < q + q := by omega
  rw [kronecker_mul_shift_mod b q q (q - 1) f (fun j => g (q - 1 - j)) hk hbound]
  unfold cauchyCoeff
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < q := Finset.mem_range.mp hi
  have hcond : i ≤ q - 1 ∧ q - 1 - i < q := ⟨by omega, by omega⟩
  rw [ite_eq_left hcond]
  dsimp only
  have hsub : q - 1 - (q - 1 - i) = i := by omega
  rw [hsub]

def pack4ColsPoly (B q : ℕ) (g0 g1 g2 g3 : ℕ → ℕ) : ℕ :=
  let c0 := polyEval B q (fun j => g0 (q - 1 - j))
  let c1 := polyEval B q (fun j => g1 (q - 1 - j))
  let c2 := polyEval B q (fun j => g2 (q - 1 - j))
  let c3 := polyEval B q (fun j => g3 (q - 1 - j))
  let S := B ^ (2 * q)
  ((c3 * S + c2) * S + c1) * S + c0

def pack4ColsCoeff (q : ℕ) (g0 g1 g2 g3 : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < q then g0 (q - 1 - j)
  else if 2 * q ≤ j ∧ j < 3 * q then g1 (3 * q - 1 - j)
  else if 4 * q ≤ j ∧ j < 5 * q then g2 (5 * q - 1 - j)
  else if 6 * q ≤ j ∧ j < 7 * q then g3 (7 * q - 1 - j)
  else 0

theorem pack4ColsPoly_eq_polyEval (B q : ℕ) (g0 g1 g2 g3 : ℕ → ℕ) :
    pack4ColsPoly B q g0 g1 g2 g3 =
      polyEval B (8 * q) (pack4ColsCoeff q g0 g1 g2 g3) := by
  have hseg : ∀ (off : ℕ) (g : ℕ → ℕ)
      (hmatch : ∀ j < q, pack4ColsCoeff q g0 g1 g2 g3 (off + j) = g (q - 1 - j)),
      ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (off + j) * B ^ (off + j) =
        B ^ off * polyEval B q (fun j => g (q - 1 - j)) := by
    intro off g hmatch
    unfold polyEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < q := Finset.mem_range.mp hj
    rw [hmatch j hj', pow_add]
    ring
  have hzero : ∀ (off : ℕ)
      (hz : ∀ j < q, pack4ColsCoeff q g0 g1 g2 g3 (off + j) = 0),
      ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (off + j) * B ^ (off + j) = 0 := by
    intro off hz
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz j (Finset.mem_range.mp hj), zero_mul]
  have h8 : 8 * q = q + q + q + q + q + q + q + q := by omega
  unfold polyEval
  rw [h8]
  repeat rw [Finset.sum_range_add]
  have s0 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 j * B ^ j =
      polyEval B q (fun j => g0 (q - 1 - j)) := by
    unfold polyEval
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < q := Finset.mem_range.mp hj
    simp [pack4ColsCoeff, hj']
  have s1 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (q + j) * B ^ (q + j) = 0 :=
    hzero q (fun j hj => by unfold pack4ColsCoeff; split_ifs <;> omega)
  have s2 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (q + q + j) * B ^ (q + q + j) =
      B ^ (2 * q) * polyEval B q (fun j => g1 (q - 1 - j)) := by
    have h := hseg (2 * q) g1 (fun j hj => by
      unfold pack4ColsCoeff
      have h1 : ¬ (2 * q + j < q) := by omega
      have h2 : 2 * q ≤ 2 * q + j ∧ 2 * q + j < 3 * q := by omega
      rw [ite_eq_right h1, ite_eq_left h2]
      have : 3 * q - 1 - (2 * q + j) = q - 1 - j := by omega
      rw [this])
    simpa [two_mul] using h
  have s3 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (q + q + q + j) * B ^ (q + q + q + j) = 0 := by
    have h := hzero (3 * q) (fun j hj => by unfold pack4ColsCoeff; split_ifs <;> omega)
    have h3 : 3 * q = q + q + q := by omega
    simpa [h3] using h
  have s4 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (q + q + q + q + j) * B ^ (q + q + q + q + j) =
      B ^ (4 * q) * polyEval B q (fun j => g2 (q - 1 - j)) := by
    have h := hseg (4 * q) g2 (fun j hj => by
      unfold pack4ColsCoeff
      have h1 : ¬ (4 * q + j < q) := by omega
      have h2 : ¬ (2 * q ≤ 4 * q + j ∧ 4 * q + j < 3 * q) := by omega
      have h3 : 4 * q ≤ 4 * q + j ∧ 4 * q + j < 5 * q := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      have : 5 * q - 1 - (4 * q + j) = q - 1 - j := by omega
      rw [this])
    have h4 : 4 * q = q + q + q + q := by omega
    simpa [h4] using h
  have s5 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (q + q + q + q + q + j) * B ^ (q + q + q + q + q + j) = 0 := by
    have h := hzero (5 * q) (fun j hj => by unfold pack4ColsCoeff; split_ifs <;> omega)
    have h5 : 5 * q = q + q + q + q + q := by omega
    simpa [h5] using h
  have s6 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (q + q + q + q + q + q + j) * B ^ (q + q + q + q + q + q + j) =
      B ^ (6 * q) * polyEval B q (fun j => g3 (q - 1 - j)) := by
    have h := hseg (6 * q) g3 (fun j hj => by
      unfold pack4ColsCoeff
      have h1 : ¬ (6 * q + j < q) := by omega
      have h2 : ¬ (2 * q ≤ 6 * q + j ∧ 6 * q + j < 3 * q) := by omega
      have h3 : ¬ (4 * q ≤ 6 * q + j ∧ 6 * q + j < 5 * q) := by omega
      have h4 : 6 * q ≤ 6 * q + j ∧ 6 * q + j < 7 * q := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
      have : 7 * q - 1 - (6 * q + j) = q - 1 - j := by omega
      rw [this])
    have h6 : 6 * q = q + q + q + q + q + q := by omega
    simpa [h6] using h
  have s7 : ∑ j ∈ Finset.range q, pack4ColsCoeff q g0 g1 g2 g3 (q + q + q + q + q + q + q + j) * B ^ (q + q + q + q + q + q + q + j) = 0 := by
    have h := hzero (7 * q) (fun j hj => by unfold pack4ColsCoeff; split_ifs <;> omega)
    have h7 : 7 * q = q + q + q + q + q + q + q := by omega
    simpa [h7] using h
  rw [s0, s1, s2, s3, s4, s5, s6, s7]
  unfold pack4ColsPoly
  dsimp only
  have hp4 : B ^ (4 * q) = B ^ (2 * q) * B ^ (2 * q) := by rw [← pow_add]; congr 1; omega
  have hp6 : B ^ (6 * q) = B ^ (2 * q) * B ^ (2 * q) * B ^ (2 * q) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hp4, hp6]
  ring

theorem kronecker_1x4_exact (b q : ℕ) (hq : 0 < q) (M_f M_g : ℕ)
    (hcap : q * (M_f * M_g) < 2 ^ b)
    (f g0 g1 g2 g3 : ℕ → ℕ)
    (hf : ∀ i < q, f i ≤ M_f)
    (hg0 : ∀ i < q, g0 i ≤ M_g) (hg1 : ∀ i < q, g1 i ≤ M_g)
    (hg2 : ∀ i < q, g2 i ≤ M_g) (hg3 : ∀ i < q, g3 i ≤ M_g) :
    let P := polyEval (2 ^ b) q f * pack4ColsPoly (2 ^ b) q g0 g1 g2 g3
    let x0 := P >>> (b * (q - 1))
    let x1 := x0 >>> (b * (2 * q))
    let x2 := x1 >>> (b * (2 * q))
    let x3 := x2 >>> (b * (2 * q))
    (x0 % (2 ^ b) = ∑ i ∈ Finset.range q, f i * g0 i) ∧
    (x1 % (2 ^ b) = ∑ i ∈ Finset.range q, f i * g1 i) ∧
    (x2 % (2 ^ b) = ∑ i ∈ Finset.range q, f i * g2 i) ∧
    (x3 % (2 ^ b) = ∑ i ∈ Finset.range q, f i * g3 i) := by
  dsimp only
  rw [pack4ColsPoly_eq_polyEval]
  have hG : ∀ j < 8 * q, pack4ColsCoeff q g0 g1 g2 g3 j ≤ M_g := by
    intro j _
    unfold pack4ColsCoeff
    split_ifs with h1 h2 h3 h4
    · exact hg0 _ (by omega)
    · exact hg1 _ (by omega)
    · exact hg2 _ (by omega)
    · exact hg3 _ (by omega)
    · exact Nat.zero_le _
  have hbound : ∀ r < q + 8 * q,
      cauchyCoeff q (8 * q) f (pack4ColsCoeff q g0 g1 g2 g3) r < 2 ^ b := by
    intro r _
    unfold cauchyCoeff
    have hle : (∑ i ∈ Finset.range q,
        if i ≤ r ∧ r - i < 8 * q then f i * pack4ColsCoeff q g0 g1 g2 g3 (r - i) else 0) ≤
        ∑ _i ∈ Finset.range q, M_f * M_g := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < q := Finset.mem_range.mp hi
      split_ifs with hc
      · exact Nat.mul_le_mul (hf i hi') (hG (r - i) hc.2)
      · exact Nat.zero_le _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    exact lt_of_le_of_lt hle hcap
  have hshr : ∀ (x a c : ℕ), (x >>> a) >>> c = x >>> (a + c) := by
    intro x a c
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
  have extract_slot : ∀ (slot : ℕ) (g : ℕ → ℕ) (hslot : slot < 4)
      (hmatch : ∀ i < q, pack4ColsCoeff q g0 g1 g2 g3 (2 * q * slot + (q - 1 - i)) = g i),
      ((polyEval (2 ^ b) q f * polyEval (2 ^ b) (8 * q) (pack4ColsCoeff q g0 g1 g2 g3)) >>>
        (b * (2 * q * slot + (q - 1)))) % (2 ^ b) =
        ∑ i ∈ Finset.range q, f i * g i := by
    intro slot g hslot hmatch
    have hsl : 2 * q * slot ≤ 6 * q := by
      have : slot ≤ 3 := by omega
      have := Nat.mul_le_mul_left (2 * q) this
      omega
    have hk : 2 * q * slot + (q - 1) < q + 8 * q := by omega
    rw [kronecker_mul_shift_mod b q (8 * q) (2 * q * slot + (q - 1)) f
        (pack4ColsCoeff q g0 g1 g2 g3) hk hbound]
    unfold cauchyCoeff
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < q := Finset.mem_range.mp hi
    have hc : i ≤ 2 * q * slot + (q - 1) ∧ 2 * q * slot + (q - 1) - i < 8 * q := by omega
    rw [ite_eq_left hc]
    have hsub : 2 * q * slot + (q - 1) - i = 2 * q * slot + (q - 1 - i) := by omega
    rw [hsub, hmatch i hi']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using extract_slot 0 g0 (by omega) (fun i hi => by
      unfold pack4ColsCoeff
      have h1 : q - 1 - i < q := by omega
      simp [h1, show q - 1 - (q - 1 - i) = i by omega])
  · rw [hshr, show b * (q - 1) + b * (2 * q) = b * (2 * q * 1 + (q - 1)) by ring]
    exact extract_slot 1 g1 (by omega) (fun i hi => by
      unfold pack4ColsCoeff
      have h1 : ¬ (2 * q * 1 + (q - 1 - i) < q) := by omega
      have h2 : 2 * q ≤ 2 * q * 1 + (q - 1 - i) ∧ 2 * q * 1 + (q - 1 - i) < 3 * q := by omega
      rw [ite_eq_right h1, ite_eq_left h2]
      congr 1; omega)
  · rw [hshr, hshr, show b * (q - 1) + (b * (2 * q) + b * (2 * q)) = b * (2 * q * 2 + (q - 1)) by ring]
    exact extract_slot 2 g2 (by omega) (fun i hi => by
      unfold pack4ColsCoeff
      have h1 : ¬ (2 * q * 2 + (q - 1 - i) < q) := by omega
      have h2 : ¬ (2 * q ≤ 2 * q * 2 + (q - 1 - i) ∧ 2 * q * 2 + (q - 1 - i) < 3 * q) := by omega
      have h3 : 4 * q ≤ 2 * q * 2 + (q - 1 - i) ∧ 2 * q * 2 + (q - 1 - i) < 5 * q := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      congr 1; omega)
  · rw [hshr, hshr, hshr,
        show b * (q - 1) + (b * (2 * q) + (b * (2 * q) + b * (2 * q))) = b * (2 * q * 3 + (q - 1)) by ring]
    exact extract_slot 3 g3 (by omega) (fun i hi => by
      unfold pack4ColsCoeff
      have h1 : ¬ (2 * q * 3 + (q - 1 - i) < q) := by omega
      have h2 : ¬ (2 * q ≤ 2 * q * 3 + (q - 1 - i) ∧ 2 * q * 3 + (q - 1 - i) < 3 * q) := by omega
      have h3 : ¬ (4 * q ≤ 2 * q * 3 + (q - 1 - i) ∧ 2 * q * 3 + (q - 1 - i) < 5 * q) := by omega
      have h4 : 6 * q ≤ 2 * q * 3 + (q - 1 - i) ∧ 2 * q * 3 + (q - 1 - i) < 7 * q := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
      congr 1; omega)

theorem horner_ofFn_eq_polyEval (B : ℕ) :
    ∀ (q : ℕ) (g : ℕ → ℕ),
      (List.ofFn (fun i : Fin q => g i.val)).foldl (fun acc v => acc * B + v) 0 =
        polyEval B q (fun j => g (q - 1 - j)) := by
  intro q
  induction q with
  | zero =>
    intro g
    simp [polyEval]
  | succ q ih =>
    intro g
    have hofFn : List.ofFn (fun i : Fin (q + 1) => g i.val) =
        List.ofFn (fun i : Fin q => g i.val) ++ [g q] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases h : i < q
        · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn, List.getElem_ofFn]
        · have hiq : i = q := by simp at hi1; omega
          subst hiq
          rw [List.getElem_append_right (by simp), List.getElem_ofFn]
          simp
    rw [hofFn, List.foldl_append, List.foldl_cons, List.foldl_nil, ih g]
    unfold polyEval
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hsub : q - (j + 1) = q - 1 - j := by omega
    rw [hsub, pow_succ]
    ring

theorem horner_reverse_ofFn_eq_polyEval (B q : ℕ) (f : ℕ → ℕ) :
    (List.ofFn (fun i : Fin q => f i.val)).reverse.foldl (fun acc v => acc * B + v) 0 =
      polyEval B q f := by
  have hrev : (List.ofFn (fun i : Fin q => f i.val)).reverse =
      List.ofFn (fun i : Fin q => f (q - 1 - i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  rw [hrev, horner_ofFn_eq_polyEval B q (fun k => f (q - 1 - k))]
  unfold polyEval
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < q := Finset.mem_range.mp hj
  dsimp only
  have : q - 1 - (q - 1 - j) = j := by omega
  rw [this]

end RamseyK4Certs
