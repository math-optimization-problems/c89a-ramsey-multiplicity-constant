module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RamseyK4Certs.Subgraph11BridgeUpper


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators
open RamseyK4Certs.Accel
open RamseyK4Certs.WitnessData
open RamseyK4Certs.WitnessData.MacroAccelDataR
open RamseyK4Certs.Eval.LowerChecks
open RamseyK4Certs.Eval.P4Common
open RamseyK4Certs.Eval.DiagCommon
open RamseyK4Certs.Eval.C4Common
open RamseyK4Certs.Eval.K4Common


lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private lemma ite_pos {P : Prop} {inst : Decidable P} {α : Sort*} {a b : α} (h : P) :
    @ite α P inst a b = a := by
  cases inst with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private lemma ite_neg {P : Prop} {inst : Decidable P} {α : Sort*} {a b : α} (h : ¬P) :
    @ite α P inst a b = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

lemma B30_eq : B30 = 2 ^ 30 := by decide
lemma P2_31_eq : P2_31 = 2 ^ 31 := by decide
lemma S39_71_eq_pow : S39_71 = pow71 39 := by decide +kernel
lemma S40_71_mul : S40_71 = S39_71 * B71 := by decide +kernel
lemma S80_71_s_mul : S80_71_s = S40_71 * S40_71 := by decide +kernel
lemma S120_71_mul : S120_71 = S80_71_s * S40_71 := by decide +kernel
lemma S200_71_mul : S200_71 = S120_71 * S80_71_s := by decide +kernel
lemma S400_71_mul : S400_71 = S200_71 * S200_71 := by decide +kernel

lemma S39_71_eq : S39_71 = B71 ^ 39 := by rw [S39_71_eq_pow, pow71_eq (by omega)]
lemma S40_71_eq : S40_71 = B71 ^ 40 := by rw [S40_71_mul, S39_71_eq]; ring
lemma S80_71_s_eq : S80_71_s = S40_71 ^ 2 := by rw [S80_71_s_mul]; ring
lemma S120_71_eq : S120_71 = S40_71 ^ 3 := by rw [S120_71_mul, S80_71_s_eq]; ring
lemma S200_71_eq : S200_71 = S40_71 ^ 5 := by rw [S200_71_mul, S120_71_eq, S80_71_s_eq]; ring
lemma S400_71_eq : S400_71 = S40_71 ^ 10 := by rw [S400_71_mul, S200_71_eq]; ring

lemma S39_96_eq_pow : S39_96 = pow96 39 := by decide +kernel
lemma S40_96_mul : S40_96 = S39_96 * B96 := by decide +kernel
lemma S80_96_mul : S80_96 = S40_96 * S40_96 := by decide +kernel
lemma S120_96_mul : S120_96 = S80_96 * S40_96 := by decide +kernel
lemma S200_96_mul : S200_96 = S120_96 * S80_96 := by decide +kernel
lemma S400_96_mul : S400_96 = S200_96 * S200_96 := by decide +kernel

lemma S39_96_eq : S39_96 = B96 ^ 39 := by rw [S39_96_eq_pow, pow96_eq (by omega)]
lemma S40_96_eq : S40_96 = B96 ^ 40 := by rw [S40_96_mul, S39_96_eq]; ring
lemma S80_96_eq : S80_96 = S40_96 ^ 2 := by rw [S80_96_mul]; ring
lemma S120_96_eq : S120_96 = S40_96 ^ 3 := by rw [S120_96_mul, S80_96_eq]; ring
lemma S200_96_eq : S200_96 = S40_96 ^ 5 := by rw [S200_96_mul, S120_96_eq, S80_96_eq]; ring
lemma S400_96_eq : S400_96 = S40_96 ^ 10 := by rw [S400_96_mul, S200_96_eq]; ring

lemma S191_30_eq : S191_30 = B30 ^ 191 := by decide +kernel
lemma S191_71_eq : S191_71 = B71 ^ 191 := by decide +kernel

lemma M31_eq : M31 = 2 ^ 31 - 1 := by decide
lemma M71_eq : M71 = 2 ^ 71 - 1 := by decide
lemma M96_eq : M96 = 2 ^ 96 - 1 := by decide
private lemma M80_71_add_one : M80_71 + 1 = S80_71_s := by decide +kernel
private lemma M120_71_add_one : M120_71 + 1 = S120_71 := by decide +kernel
private lemma M200_71_add_one : M200_71 + 1 = S200_71 := by decide +kernel
private lemma M400_71_add_one : M400_71 + 1 = S400_71 := by decide +kernel

lemma S39_71_pow2 : S39_71 = 2 ^ 2769 := by rw [S39_71_eq, B71_eq, ← pow_mul]
lemma S40_71_pow2 : S40_71 = 2 ^ 2840 := by rw [S40_71_eq, B71_eq, ← pow_mul]
lemma S80_71_s_pow2 : S80_71_s = 2 ^ 5680 := by rw [S80_71_s_eq, S40_71_pow2, ← pow_mul]
lemma S120_71_pow2 : S120_71 = 2 ^ 8520 := by rw [S120_71_eq, S40_71_pow2, ← pow_mul]
lemma S200_71_pow2 : S200_71 = 2 ^ 14200 := by rw [S200_71_eq, S40_71_pow2, ← pow_mul]
lemma S400_71_pow2 : S400_71 = 2 ^ 28400 := by rw [S400_71_eq, S40_71_pow2, ← pow_mul]
lemma S39_96_pow2 : S39_96 = 2 ^ 3744 := by rw [S39_96_eq, B96_eq, ← pow_mul]
lemma S40_96_pow2 : S40_96 = 2 ^ 3840 := by rw [S40_96_eq, B96_eq, ← pow_mul]

lemma shr_31_eq (x : ℕ) : Nat.shiftRight x 31 = x / P2_31 := by rw [nat_shr_div, ← P2_31_eq]
lemma shr_2769_eq (x : ℕ) : Nat.shiftRight x 2769 = x / S39_71 := by rw [nat_shr_div, ← S39_71_pow2]
lemma shr_2840_eq (x : ℕ) : Nat.shiftRight x 2840 = x / S40_71 := by rw [nat_shr_div, ← S40_71_pow2]
lemma shr_5680_eq (x : ℕ) : Nat.shiftRight x 5680 = x / S80_71_s := by rw [nat_shr_div, ← S80_71_s_pow2]
lemma shr_8520_eq (x : ℕ) : Nat.shiftRight x 8520 = x / S120_71 := by rw [nat_shr_div, ← S120_71_pow2]
lemma shr_14200_eq (x : ℕ) : Nat.shiftRight x 14200 = x / S200_71 := by rw [nat_shr_div, ← S200_71_pow2]
lemma shr_28400_eq (x : ℕ) : Nat.shiftRight x 28400 = x / S400_71 := by rw [nat_shr_div, ← S400_71_pow2]
lemma shr_3744_eq (x : ℕ) : Nat.shiftRight x 3744 = x / S39_96 := by rw [nat_shr_div, ← S39_96_pow2]

lemma shl_31_eq (x : ℕ) : Nat.shiftLeft x 31 = x * P2_31 := by rw [nat_shl_mul, ← P2_31_eq]
lemma shl_71_eq (x : ℕ) : Nat.shiftLeft x 71 = x * B71 := by rw [nat_shl_mul, ← B71_eq]
lemma shl_2840_eq (x : ℕ) : Nat.shiftLeft x 2840 = x * S40_71 := by rw [nat_shl_mul, ← S40_71_pow2]
lemma shl_14200_eq (x : ℕ) : Nat.shiftLeft x 14200 = x * S200_71 := by rw [nat_shl_mul, ← S200_71_pow2]
lemma shl_28400_eq (x : ℕ) : Nat.shiftLeft x 28400 = x * S400_71 := by rw [nat_shl_mul, ← S400_71_pow2]

lemma land_M31_eq (x : ℕ) : Nat.land x M31 = x % P2_31 := by
  rw [M31_eq, nat_land_mod, ← P2_31_eq]
lemma land_M71_eq (x : ℕ) : Nat.land x M71 = x % B71 := by
  rw [M71_eq, nat_land_mod, ← B71_eq]
lemma land_M96_eq (x : ℕ) : Nat.land x M96 = x % B96 := by
  rw [M96_eq, nat_land_mod, ← B96_eq]
lemma land_M80_71_eq (x : ℕ) : Nat.land x M80_71 = x % S80_71_s := by
  have hm : M80_71 = 2 ^ 5680 - 1 := by have := M80_71_add_one; rw [S80_71_s_pow2] at this; omega
  rw [hm, nat_land_mod, ← S80_71_s_pow2]
lemma land_M120_71_eq (x : ℕ) : Nat.land x M120_71 = x % S120_71 := by
  have hm : M120_71 = 2 ^ 8520 - 1 := by have := M120_71_add_one; rw [S120_71_pow2] at this; omega
  rw [hm, nat_land_mod, ← S120_71_pow2]
lemma land_M200_71_eq (x : ℕ) : Nat.land x M200_71 = x % S200_71 := by
  have hm : M200_71 = 2 ^ 14200 - 1 := by have := M200_71_add_one; rw [S200_71_pow2] at this; omega
  rw [hm, nat_land_mod, ← S200_71_pow2]
lemma land_M400_71_eq (x : ℕ) : Nat.land x M400_71 = x % S400_71 := by
  have hm : M400_71 = 2 ^ 28400 - 1 := by have := M400_71_add_one; rw [S400_71_pow2] at this; omega
  rw [hm, nat_land_mod, ← S400_71_pow2]

private def checkPow40_96 : Nat → Bool
  | 0 => Nat.beq (pow40_96 0) 1
  | k + 1 => Nat.beq (pow40_96 (k + 1)) (Nat.mul (pow40_96 k) S40_96) && checkPow40_96 k

private lemma thm_checkPow40_96 : checkPow40_96 19 = true := by decide +kernel

private lemma checkPow40_96_spec : ∀ k, checkPow40_96 k = true → ∀ i ≤ k, pow40_96 i = S40_96 ^ i
  | 0, h, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; simpa [checkPow40_96, nat_beq_iff] using h
  | k + 1, h, i, hi => by
    simp only [checkPow40_96, Bool.and_eq_true, nat_beq_iff, nat_mul_eq] at h
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [h.1, checkPow40_96_spec k h.2 k le_rfl, pow_succ]
    · exact checkPow40_96_spec k h.2 i (by omega)

lemma pow40_96_eq {i : ℕ} (hi : i < 20) : pow40_96 i = S40_96 ^ i :=
  checkPow40_96_spec 19 thm_checkPow40_96 i (by omega)

lemma forcePair_eq {α : Type} (p : ℕ × ℕ) (k : ℕ → ℕ → α) :
    forcePair p k = k p.1 p.2 := by
  rcases p with ⟨a, b⟩; simp [forcePair, forceNat_eq]

lemma force6_eq {α : Type} (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    force6 a1 a2 a3 a4 a5 a6 k = k a1 a2 a3 a4 a5 a6 := by
  simp [force6, forceNat_eq]

lemma forceQuads_eq {α : Type} :
    ∀ (qs : List (ℕ × ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ × ℕ) → α), forceQuads qs k = k qs
  | [], _ => rfl
  | q :: qs, k => by simp only [forceQuads, forceQuads_eq]

lemma forceTriples_eq {α : Type} :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → α), forceTriples ts k = k ts
  | [], _ => rfl
  | t :: ts, k => by simp only [forceTriples, forceTriples_eq]

lemma forceFwList_eq {α : Type} :
    ∀ (xs : List (ℕ × List ℕ)) (k : List (ℕ × List ℕ) → α), forceFwList xs k = k xs
  | [], _ => rfl
  | (a, fw) :: xs, k => by simp only [forceFwList, forceNatList_eq, forceFwList_eq]

lemma splitN_spec : ∀ (n : ℕ) (xs : List ℕ),
    splitN n xs = (xs.take n, xs.drop n)
  | 0, xs => by simp [splitN]
  | n + 1, [] => by simp [splitN]
  | n + 1, x :: xs => by simp [splitN, splitN_spec n xs]

lemma allZero_eq_true : ∀ (xs : List ℕ), allZero xs = true → ∀ i < xs.length, xs[i]! = 0
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, h, i, hi => by
    simp only [allZero] at h
    split_ifs at h with hx
    have hx0 : x = 0 := (nat_beq_iff x 0).mp hx
    cases i with
    | zero => simpa using hx0
    | succ i' => exact allZero_eq_true xs h i' (by simpa using hi)

lemma slot_mod {S B X a u : ℕ} (hB : B ∣ S) (hu : u < a) :
    ((X % S ^ a) / S ^ u) % B = (X / S ^ u) % B := by
  by_cases hS : S = 0
  · subst hS
    have ha0 : a ≠ 0 := by omega
    rw [zero_pow ha0, Nat.mod_zero]
  · have hSpos : 0 < S := Nat.pos_of_ne_zero hS
    have hSu : 0 < S ^ u := pow_pos hSpos u
    rcases hB with ⟨c, hc⟩
    have hsplit : S ^ a = S ^ u * (B * (c * S ^ (a - u - 1))) := by
      have ha : a = u + 1 + (a - u - 1) := by omega
      calc S ^ a = S ^ (u + 1 + (a - u - 1)) := congrArg (S ^ ·) ha
        _ = S ^ u * S * S ^ (a - u - 1) := by rw [pow_add, pow_add, pow_one]
        _ = S ^ u * (B * c) * S ^ (a - u - 1) := by rw [hc]
        _ = S ^ u * (B * (c * S ^ (a - u - 1))) := by ring
    have hX : X = S ^ u * (B * (c * S ^ (a - u - 1) * (X / S ^ a))) + X % S ^ a := by
      calc X = S ^ a * (X / S ^ a) + X % S ^ a := (Nat.div_add_mod X (S ^ a)).symm
        _ = S ^ u * (B * (c * S ^ (a - u - 1))) * (X / S ^ a) + X % S ^ a := by rw [hsplit]
        _ = S ^ u * (B * (c * S ^ (a - u - 1) * (X / S ^ a))) + X % S ^ a := by ring
    conv_rhs => rw [hX]
    rw [Nat.mul_add_div hSu, Nat.mul_add_mod]

lemma slot_div {S B X a u : ℕ} :
    ((X / S ^ a) / S ^ u) % B = (X / S ^ (a + u)) % B := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

lemma B71_dvd_S40_71 : B71 ∣ S40_71 := by
  rw [S40_71_eq]; exact dvd_pow_self B71 (by decide)

lemma B96_dvd_S40_96 : B96 ∣ S40_96 := by
  rw [S40_96_eq]; exact dvd_pow_self B96 (by decide)

def packKColsPoly (B q K : ℕ) (g : ℕ → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range K, polyEval B q (fun j => g u (q - 1 - j)) * (B ^ q) ^ u

def packKColsCoeff (q : ℕ) (g : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  g (j / q) (q - 1 - j % q)

theorem packKColsPoly_eq_polyEval (B q K : ℕ) (hq : 0 < q) (g : ℕ → ℕ → ℕ) :
    packKColsPoly B q K g = polyEval B (K * q) (packKColsCoeff q g) := by
  induction K with
  | zero => simp [packKColsPoly, polyEval]
  | succ K ih =>
    unfold packKColsPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, show (K + 1) * q = K * q + q by ring,
        polyEval_split B (K * q + q) (K * q) (by omega), Nat.add_sub_cancel_left]
    congr 1
    rw [← pow_mul, mul_comm q K, mul_comm (B ^ (K * q))]
    congr 1
    unfold polyEval
    apply Finset.sum_congr rfl; intro j hj
    have hj' := Finset.mem_range.mp hj
    unfold packKColsCoeff
    have hdiv : (K * q + j) / q = K := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hj', Nat.add_zero]
    have hmod : (K * q + j) % q = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
    dsimp only; rw [hdiv, hmod]

theorem kronecker_dense_pack_exact (B q K Mf Mg : ℕ) (hq : 0 < q) (hcap : q * (Mf * Mg) < B)
    (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (hf : ∀ t < q, f t ≤ Mf) (hg : ∀ u < K, ∀ t < q, g u t ≤ Mg) :
    let P := polyEval B q f * packKColsPoly B q K g
    ∀ u < K, ((P / B ^ (q - 1)) / (B ^ q) ^ u) % B = ∑ t ∈ Finset.range q, f t * g u t := by
  dsimp only
  intro u hu
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hcap
  have hP : polyEval B q f * packKColsPoly B q K g =
      polyEval B (q + K * q) (cauchyCoeff q (K * q) f (packKColsCoeff q g)) := by
    rw [packKColsPoly_eq_polyEval B q K hq g, polyEval_mul]
  have hbound : ∀ r < q + K * q, cauchyCoeff q (K * q) f (packKColsCoeff q g) r < B := by
    intro r _
    unfold cauchyCoeff
    have hle : ∑ i ∈ Finset.range q,
          (if i ≤ r ∧ r - i < K * q then f i * packKColsCoeff q g (r - i) else 0) ≤
        ∑ _i ∈ Finset.range q, Mf * Mg := by
      apply Finset.sum_le_sum; intro i hi
      have hi' := Finset.mem_range.mp hi
      split_ifs with hcond
      · unfold packKColsCoeff
        have hq_div : (r - i) / q < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcond.2)
        have hq_mod : q - 1 - (r - i) % q < q := by omega
        exact Nat.mul_le_mul (hf i hi') (hg _ hq_div _ hq_mod)
      · exact Nat.zero_le _
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle hcap
  have hidx : q - 1 + q * u < q + K * q := by
    have : q * u + q ≤ q * K := by
      have hu1 : u + 1 ≤ K := hu
      calc q * u + q = q * (u + 1) := by ring
        _ ≤ q * K := Nat.mul_le_mul_left q hu1
    rw [mul_comm K q]; omega
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, hP,
      polyEval_digit B (q + K * q) (q - 1 + q * u) hB hidx _ hbound]
  unfold cauchyCoeff
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  have hcond : i ≤ q - 1 + q * u ∧ q - 1 + q * u - i < K * q := by
    have hqu : q * u + q ≤ K * q := by
      rw [mul_comm K q]
      calc q * u + q = q * (u + 1) := by ring
        _ ≤ q * K := Nat.mul_le_mul_left q hu
    exact ⟨by omega, by omega⟩
  rw [ite_pos hcond]
  unfold packKColsCoeff
  have hsub : q - 1 + q * u - i = q * u + (q - 1 - i) := by omega
  have hrem : q - 1 - i < q := by omega
  rw [hsub, Nat.mul_add_div hq, Nat.div_eq_of_lt hrem, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hrem, show q - 1 - (q - 1 - i) = i by omega]

theorem kronecker_dense_pack_sum2_exact (B q K Mf Mg : ℕ) (hq : 0 < q)
    (hcap : 2 * (q * (Mf * Mg)) < B)
    (f1 f2 : ℕ → ℕ) (g1 g2 : ℕ → ℕ → ℕ)
    (hf1 : ∀ t < q, f1 t ≤ Mf) (hf2 : ∀ t < q, f2 t ≤ Mf)
    (hg1 : ∀ u < K, ∀ t < q, g1 u t ≤ Mg) (hg2 : ∀ u < K, ∀ t < q, g2 u t ≤ Mg) :
    let P := polyEval B q f1 * packKColsPoly B q K g1 + polyEval B q f2 * packKColsPoly B q K g2
    ∀ u < K, ((P / B ^ (q - 1)) / (B ^ q) ^ u) % B =
      (∑ t ∈ Finset.range q, f1 t * g1 u t) + (∑ t ∈ Finset.range q, f2 t * g2 u t) := by
  dsimp only
  intro u hu
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hcap
  have hP : polyEval B q f1 * packKColsPoly B q K g1 + polyEval B q f2 * packKColsPoly B q K g2 =
      polyEval B (q + K * q) (fun r =>
        cauchyCoeff q (K * q) f1 (packKColsCoeff q g1) r +
        cauchyCoeff q (K * q) f2 (packKColsCoeff q g2) r) := by
    rw [packKColsPoly_eq_polyEval B q K hq g1, packKColsPoly_eq_polyEval B q K hq g2,
        polyEval_mul, polyEval_mul]
    unfold polyEval
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  have hle_c : ∀ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ),
      (∀ t < q, f t ≤ Mf) → (∀ u < K, ∀ t < q, g u t ≤ Mg) →
      ∀ r, cauchyCoeff q (K * q) f (packKColsCoeff q g) r ≤ q * (Mf * Mg) := by
    intro f g hf hg r
    unfold cauchyCoeff
    have hle : ∑ i ∈ Finset.range q,
          (if i ≤ r ∧ r - i < K * q then f i * packKColsCoeff q g (r - i) else 0) ≤
        ∑ _i ∈ Finset.range q, Mf * Mg := by
      apply Finset.sum_le_sum; intro i hi
      have hi' := Finset.mem_range.mp hi
      split_ifs with hcond
      · unfold packKColsCoeff
        have hq_div : (r - i) / q < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcond.2)
        exact Nat.mul_le_mul (hf i hi') (hg _ hq_div _ (by omega))
      · exact Nat.zero_le _
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using hle
  have hbound : ∀ r < q + K * q,
      cauchyCoeff q (K * q) f1 (packKColsCoeff q g1) r +
      cauchyCoeff q (K * q) f2 (packKColsCoeff q g2) r < B := fun r _ => by
    have h1 := hle_c f1 g1 hf1 hg1 r
    have h2 := hle_c f2 g2 hf2 hg2 r
    omega
  have hidx : q - 1 + q * u < q + K * q := by
    have hqu : q * u + q ≤ K * q := by
      rw [mul_comm K q]
      calc q * u + q = q * (u + 1) := by ring
        _ ≤ q * K := Nat.mul_le_mul_left q hu
    omega
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, hP,
      polyEval_digit B (q + K * q) (q - 1 + q * u) hB hidx _ hbound]
  have heval : ∀ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ),
      cauchyCoeff q (K * q) f (packKColsCoeff q g) (q - 1 + q * u) =
      ∑ t ∈ Finset.range q, f t * g u t := by
    intro f g; unfold cauchyCoeff
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    have hcond : i ≤ q - 1 + q * u ∧ q - 1 + q * u - i < K * q := by
      have hqu : q * u + q ≤ K * q := by
        rw [mul_comm K q]
        calc q * u + q = q * (u + 1) := by ring
          _ ≤ q * K := Nat.mul_le_mul_left q hu
      exact ⟨by omega, by omega⟩
    rw [ite_pos hcond]; unfold packKColsCoeff
    have hsub : q - 1 + q * u - i = q * u + (q - 1 - i) := by omega
    have hrem : q - 1 - i < q := by omega
    rw [hsub, Nat.mul_add_div hq, Nat.div_eq_of_lt hrem, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hrem, show q - 1 - (q - 1 - i) = i by omega]
  rw [heval f1 g1, heval f2 g2]

theorem group20_40_spec (g : ℕ → ℕ → ℕ) (pC : List ℕ) (hlen : pC.length = 40)
    (hpC : ∀ u < 40, pC[u]! = polyEval B71 40 (fun j => g u (39 - j))) :
    (group20_40 pC).1 = packKColsPoly B71 40 20 (fun u t => g u t) ∧
    (group20_40 pC).2 = packKColsPoly B71 40 20 (fun u t => g (20 + u) t) := by
  have h5 : ∀ (off : ℕ) (xs : List ℕ), xs.length ≥ 5 →
      (∀ i < 5, xs[i]! = polyEval B71 40 (fun j => g (off + i) (39 - j))) →
      (pack5_40 xs).1 = ∑ u ∈ Finset.range 5, polyEval B71 40 (fun j => g (off + u) (39 - j)) * S40_71 ^ u ∧
      (pack5_40 xs).2 = xs.drop 5 := by
    intro off xs hxs hmatch
    rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, rest⟩⟩⟩⟩⟩ <;> try (exfalso; simp at hxs; done)
    refine ⟨?_, by simp [pack5_40]⟩
    have hc0 := hmatch 0 (by omega)
    have hc1 := hmatch 1 (by omega)
    have hc2 := hmatch 2 (by omega)
    have hc3 := hmatch 3 (by omega)
    have hc4 := hmatch 4 (by omega)
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Nat.add_zero] at hc0 hc1 hc2 hc3 hc4
    unfold pack5_40
    simp only [nat_add_eq, shl_2840_eq, hc0, hc1, hc2, hc3, hc4]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.add_zero]; ring
  have h10 : ∀ (off : ℕ) (xs : List ℕ), xs.length ≥ 10 →
      (∀ i < 10, xs[i]! = polyEval B71 40 (fun j => g (off + i) (39 - j))) →
      (pack10_40 xs).1 = ∑ u ∈ Finset.range 10, polyEval B71 40 (fun j => g (off + u) (39 - j)) * S40_71 ^ u ∧
      (pack10_40 xs).2 = xs.drop 10 := by
    intro off xs hxs hmatch
    have ha := h5 off xs (by omega) (fun i hi => hmatch i (by omega))
    have hb := h5 (off + 5) (xs.drop 5) (by simp; omega) (fun i hi => by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
      have := hmatch (5 + i) (by omega)
      rw [show off + (5 + i) = off + 5 + i by omega] at this
      exact this)
    rcases hp1 : pack5_40 xs with ⟨a, r1⟩
    rw [hp1] at ha; dsimp only at ha
    rw [← ha.2] at hb
    rcases hp2 : pack5_40 r1 with ⟨b, r2⟩
    rw [hp2] at hb; dsimp only at hb
    unfold pack10_40
    rw [hp1]; dsimp only; rw [hp2]; dsimp only
    refine ⟨?_, by rw [hb.2, ha.2, List.drop_drop]⟩
    simp only [nat_add_eq, shl_14200_eq, ha.1, hb.1, S200_71_eq]
    rw [show (10 : ℕ) = 5 + 5 by rfl, Finset.sum_range_add, Finset.sum_mul, add_comm]
    refine congrArg₂ (· + ·) rfl ?_
    apply Finset.sum_congr rfl; intro i _
    rw [show off + (5 + i) = off + 5 + i by omega, pow_add]; ring
  have h20 : ∀ (off : ℕ) (xs : List ℕ), xs.length ≥ 20 →
      (∀ i < 20, xs[i]! = polyEval B71 40 (fun j => g (off + i) (39 - j))) →
      (pack20_40 xs).1 = packKColsPoly B71 40 20 (fun u t => g (off + u) t) ∧
      (pack20_40 xs).2 = xs.drop 20 := by
    intro off xs hxs hmatch
    have ha := h10 off xs (by omega) (fun i hi => hmatch i (by omega))
    have hb := h10 (off + 10) (xs.drop 10) (by simp; omega) (fun i hi => by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
      have := hmatch (10 + i) (by omega)
      rw [show off + (10 + i) = off + 10 + i by omega] at this
      exact this)
    rcases hp1 : pack10_40 xs with ⟨a, r1⟩
    rw [hp1] at ha; dsimp only at ha
    rw [← ha.2] at hb
    rcases hp2 : pack10_40 r1 with ⟨b, r2⟩
    rw [hp2] at hb; dsimp only at hb
    unfold pack20_40 packKColsPoly
    rw [hp1]; dsimp only; rw [hp2]; dsimp only
    refine ⟨?_, by rw [hb.2, ha.2, List.drop_drop]⟩
    simp only [nat_add_eq, shl_28400_eq, ha.1, hb.1, S400_71_eq, ← S40_71_eq]
    rw [show (20 : ℕ) = 10 + 10 by rfl, Finset.sum_range_add, Finset.sum_mul, add_comm]
    refine congrArg₂ (· + ·) rfl ?_
    apply Finset.sum_congr rfl; intro i _
    rw [show off + (10 + i) = off + 10 + i by omega, pow_add]; ring
  have hL := h20 0 pC (by omega) (fun i hi => by simpa using hpC i (by omega))
  have hH := h20 20 (pC.drop 20) (by simp; omega) (fun i hi => by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
    exact hpC (20 + i) (by omega))
  rcases hpL : pack20_40 pC with ⟨aL, rL⟩
  rw [hpL] at hL; dsimp only at hL
  rw [← hL.2] at hH
  rcases hpH : pack20_40 rL with ⟨aH, rH⟩
  rw [hpH] at hH; dsimp only at hH
  unfold group20_40
  rw [hpL]; dsimp only; rw [hpH]; dsimp only
  exact ⟨by simpa only [zero_add] using hL.1, hH.1⟩


private lemma dot2_40_spec (x y w0 w1 : ℕ) :
    dot2_40 x y w0 w1 =
      w0 * (x % B71) * (y % B71) +
      w1 * ((x / S40_71) % B71) * ((y / S40_71) % B71) := by
  unfold dot2_40
  simp only [nat_add_eq, nat_mul_eq, land_M71_eq, shr_2840_eq]

private lemma dot5_40_spec (x y w0 w1 w2 w3 w4 : ℕ) :
    dot5_40 x y w0 w1 w2 w3 w4 =
      w0 * (x % B71) * (y % B71) +
      w1 * ((x / S40_71) % B71) * ((y / S40_71) % B71) +
      w2 * ((x / S40_71 ^ 2) % B71) * ((y / S40_71 ^ 2) % B71) +
      w3 * ((x / S40_71 ^ 3) % B71) * ((y / S40_71 ^ 3) % B71) +
      w4 * ((x / S40_71 ^ 4) % B71) * ((y / S40_71 ^ 4) % B71) := by
  unfold dot5_40 dot2_40
  simp only [nat_add_eq, nat_mul_eq, land_M71_eq, land_M80_71_eq, land_M120_71_eq,
    shr_2840_eq, shr_5680_eq, shr_8520_eq, S120_71_eq, S80_71_s_eq]
  have hm0 : ∀ z : ℕ, ((z % S40_71 ^ 3) % S40_71 ^ 2) % B71 = z % B71 := fun z => by
    simpa using (slot_mod B71_dvd_S40_71 (X := z % S40_71 ^ 3) (a := 2) (u := 0) (by omega)).trans
      (slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 0) (by omega))
  have hm1 : ∀ z : ℕ, (((z % S40_71 ^ 3) % S40_71 ^ 2) / S40_71) % B71 = (z / S40_71) % B71 := fun z => by
    simpa using (slot_mod B71_dvd_S40_71 (X := z % S40_71 ^ 3) (a := 2) (u := 1) (by omega)).trans
      (slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 1) (by omega))
  have hm2 : ∀ z : ℕ, ((z % S40_71 ^ 3) / S40_71 ^ 2) % B71 = (z / S40_71 ^ 2) % B71 := fun z =>
    slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 2) (by omega)
  have hm4 : ∀ z : ℕ, ((z / S40_71 ^ 3) / S40_71) % B71 = (z / S40_71 ^ 4) % B71 := fun z => by
    simpa using slot_div (S := S40_71) (B := B71) (X := z) (a := 3) (u := 1)
  rw [hm0 x, hm0 y, hm1 x, hm1 y, hm2 x, hm2 y, hm4 x, hm4 y]
  ring

private lemma dot10_40_spec (x y : ℕ) (ws : List ℕ) (hlen : ws.length = 10) :
    dot10_40 x y ws =
      ∑ u ∈ Finset.range 10, ws[u]! * ((x / S40_71 ^ u) % B71) * ((y / S40_71 ^ u) % B71) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hlen; done)
  unfold dot10_40
  simp only [nat_add_eq, land_M200_71_eq, shr_14200_eq, S200_71_eq, dot5_40_spec]
  have hm : ∀ (z u : ℕ), u < 5 → ((z % S40_71 ^ 5) / S40_71 ^ u) % B71 = (z / S40_71 ^ u) % B71 :=
    fun z u hu => slot_mod B71_dvd_S40_71 hu
  have hd : ∀ (z u : ℕ), ((z / S40_71 ^ 5) / S40_71 ^ u) % B71 = (z / S40_71 ^ (5 + u)) % B71 :=
    fun z u => slot_div
  have h0 := fun z => by simpa using hm z 0 (by omega)
  have h1 := fun z => by simpa using hm z 1 (by omega)
  have h2 := fun z => hm z 2 (by omega)
  have h3 := fun z => hm z 3 (by omega)
  have h4 := fun z => hm z 4 (by omega)
  have h6 := fun z => by simpa using hd z 1
  have h7 := fun z => by simpa using hd z 2
  have h8 := fun z => by simpa using hd z 3
  have h9 := fun z => by simpa using hd z 4
  rw [h0 x, h0 y, h1 x, h1 y, h2 x, h2 y, h3 x, h3 y, h4 x, h4 y,
      h6 x, h6 y, h7 x, h7 y, h8 x, h8 y, h9 x, h9 y]
  repeat rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]
  simp only [pow_zero, Nat.div_one, pow_one, List.getElem!_cons_zero, List.getElem!_cons_succ, zero_add]
  ring

lemma dot20_40_spec (x y : ℕ) (wL wH : List ℕ) (hL : wL.length = 10) (hH : wH.length = 10) :
    dot20_40 x y wL wH =
      ∑ u ∈ Finset.range 20, (wL ++ wH)[u]! * ((x / S40_71 ^ u) % B71) * ((y / S40_71 ^ u) % B71) := by
  unfold dot20_40
  simp only [nat_add_eq, land_M400_71_eq, shr_28400_eq, S400_71_eq, dot10_40_spec _ _ wL hL, dot10_40_spec _ _ wH hH]
  rw [show (20 : ℕ) = 10 + 10 by rfl, Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hw : (wL ++ wH)[u]! = wL[u]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
    rw [slot_mod B71_dvd_S40_71 hu', slot_mod B71_dvd_S40_71 hu', hw]
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hw : (wL ++ wH)[10 + u]! = wH[u]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show 10 + u - wL.length = u by omega, ← List.getElem!_eq_getElem?_getD]
    rw [slot_div, slot_div, hw]

theorem evalC4Pair_40_spec (wa wc pA1 pC1 pA2 pC2 : List ℕ)
    (A1 C1 A2 C2 : ℕ → ℕ → ℕ)
    (hwa : wa.length = 40) (hwc : wc.length = 40)
    (hA1l : pA1.length = 40) (hC1l : pC1.length = 40)
    (hA2l : pA2.length = 40) (hC2l : pC2.length = 40)
    (hbA1 : ∀ s < 40, ∀ t < 40, A1 s t ≤ D_DEN)
    (hbC1 : ∀ u < 40, ∀ t < 40, C1 u t ≤ 100000 * D_DEN)
    (hbA2 : ∀ s < 40, ∀ t < 40, A2 s t ≤ D_DEN)
    (hbC2 : ∀ u < 40, ∀ t < 40, C2 u t ≤ 100000 * D_DEN)
    (hpA1 : ∀ s < 40, pA1[s]! = polyEval B71 40 (A1 s))
    (hpC1 : ∀ u < 40, pC1[u]! = polyEval B71 40 (fun j => C1 u (39 - j)))
    (hpA2 : ∀ s < 40, pA2[s]! = polyEval B71 40 (A2 s))
    (hpC2 : ∀ u < 40, pC2[u]! = polyEval B71 40 (fun j => C2 u (39 - j))) :
    evalC4Pair_40 wa wc pA1 pC1 pA2 pC2 =
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! * (∑ t ∈ Finset.range 40, A1 s t * C1 u t) *
                          (∑ t ∈ Finset.range 40, A2 s t * C2 u t) := by
  have hB71 : 40 * (D_DEN * (100000 * D_DEN)) < B71 := by rw [B71_eq]; exact b71_cap_single
  have hg1 := group20_40_spec C1 pC1 hC1l hpC1
  have hg2 := group20_40_spec C2 pC2 hC2l hpC2
  set wL := wc.take 20
  set wH := wc.drop 20
  set w0 := wL.take 10; set w1 := wL.drop 10
  set w2 := wH.take 10; set w3 := wH.drop 10
  have hw0 : w0.length = 10 := by simp [w0, wL, hwc]
  have hw1 : w1.length = 10 := by simp [w1, wL, hwc]
  have hw2 : w2.length = 10 := by simp [w2, wH, hwc]
  have hw3 : w3.length = 10 := by simp [w3, wH, hwc]
  have hwL_app : w0 ++ w1 = wL := List.take_append_drop 10 wL
  have hwH_app : w2 ++ w3 = wH := List.take_append_drop 10 wH
  have hrow : ∀ s < 40,
      let sA := dot20_40 ((pA1[s]! * (group20_40 pC1).1) / S39_71) ((pA2[s]! * (group20_40 pC2).1) / S39_71) w0 w1
      let sB := dot20_40 ((pA1[s]! * (group20_40 pC1).2) / S39_71) ((pA2[s]! * (group20_40 pC2).2) / S39_71) w2 w3
      sA + sB = ∑ u ∈ Finset.range 40,
        wc[u]! * (∑ t ∈ Finset.range 40, A1 s t * C1 u t) * (∑ t ∈ Finset.range 40, A2 s t * C2 u t) := by
    intro s hs; dsimp only
    rw [dot20_40_spec _ _ w0 w1 hw0 hw1, dot20_40_spec _ _ w2 w3 hw2 hw3, hwL_app, hwH_app,
        show (40 : ℕ) = 20 + 20 by rfl, Finset.sum_range_add]
    have h1A := kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71
      (A1 s) (fun u t => C1 u t) (hbA1 s hs) (fun u hu => hbC1 u (by omega))
    have h2A := kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71
      (A2 s) (fun u t => C2 u t) (hbA2 s hs) (fun u hu => hbC2 u (by omega))
    have h1B := kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71
      (A1 s) (fun u t => C1 (20 + u) t) (hbA1 s hs) (fun u hu => hbC1 (20 + u) (by omega))
    have h2B := kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71
      (A2 s) (fun u t => C2 (20 + u) t) (hbA2 s hs) (fun u hu => hbC2 (20 + u) (by omega))
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro u hu
      have hu' := Finset.mem_range.mp hu
      have hw_eq : wL[u]! = wc[u]! := by
        simp [wL, List.getElem!_eq_getElem?_getD, hu']
      rw [hw_eq, hpA1 s hs, hpA2 s hs, hg1.1, hg2.1, S39_71_eq, S40_71_eq, h1A u hu', h2A u hu']
    · apply Finset.sum_congr rfl; intro u hu
      have hu' := Finset.mem_range.mp hu
      have hw_eq : wH[u]! = wc[20 + u]! := by
        simp [wH, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
      rw [hw_eq, hpA1 s hs, hpA2 s hs, hg1.2, hg2.2, S39_71_eq, S40_71_eq, h1B u hu', h2B u hu']
  have hloop : ∀ (m off : ℕ) (ws r1s r2s : List ℕ) (acc : ℕ),
      off + m = 40 → ws.length = m → r1s.length = m → r2s.length = m →
      (∀ j < m, ws[j]! = wa[off + j]!) →
      (∀ j < m, r1s[j]! = pA1[off + j]!) →
      (∀ j < m, r2s[j]! = pA2[off + j]!) →
      fusedPairRows40 w0 w1 w2 w3 (group20_40 pC1).1 (group20_40 pC1).2 (group20_40 pC2).1 (group20_40 pC2).2
        ws r1s r2s acc =
      acc + ∑ j ∈ Finset.range m, wa[off + j]! * ∑ u ∈ Finset.range 40,
        wc[u]! * (∑ t ∈ Finset.range 40, A1 (off + j) t * C1 u t) *
                 (∑ t ∈ Finset.range 40, A2 (off + j) t * C2 u t) := by
    intro m; induction m with
    | zero =>
      intro off ws r1s r2s acc _ h1 h2 h3 _ _ _
      rcases ws with _ | _
      · simp [fusedPairRows40]
      · simp at h1
    | succ m ih =>
      intro off ws r1s r2s acc hom h1 h2 h3 hws hr1 hr2
      rcases ws with _ | ⟨w, ws'⟩
      · simp at h1
      rcases r1s with _ | ⟨r1, r1s'⟩
      · simp at h2
      rcases r2s with _ | ⟨r2, r2s'⟩
      · simp at h3
      have hw0' : w = wa[off]! := by simpa using hws 0 (by omega)
      have hr10 : r1 = pA1[off]! := by simpa using hr1 0 (by omega)
      have hr20 : r2 = pA2[off]! := by simpa using hr2 0 (by omega)
      simp only [fusedPairRows40, forceNat_eq, nat_add_eq, nat_mul_eq, shr_2769_eq, hw0', hr10, hr20]
      rw [hrow off (by omega),
          ih (off + 1) ws' r1s' r2s' _ (by omega) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hws (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hr1 (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hr2 (j + 1) (by omega))]
      conv_rhs => rw [Finset.sum_range_succ']
      have hcong : ∑ j ∈ Finset.range m, wa[off + (j + 1)]! * ∑ u ∈ Finset.range 40,
            wc[u]! * (∑ t ∈ Finset.range 40, A1 (off + (j + 1)) t * C1 u t) *
                     (∑ t ∈ Finset.range 40, A2 (off + (j + 1)) t * C2 u t) =
          ∑ j ∈ Finset.range m, wa[off + 1 + j]! * ∑ u ∈ Finset.range 40,
            wc[u]! * (∑ t ∈ Finset.range 40, A1 (off + 1 + j) t * C1 u t) *
                     (∑ t ∈ Finset.range 40, A2 (off + 1 + j) t * C2 u t) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show off + (j + 1) = off + 1 + j by omega]
      simp only [Nat.add_zero]; rw [hcong]; ring
  unfold evalC4Pair_40
  simp only [forceNatList_eq, splitN_spec, forcePair_eq]
  have hfin := hloop 40 0 wa pA1 pA2 0 rfl hwa hA1l hA2l
    (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)
  simp only [zero_add] at hfin
  rw [hfin]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring

theorem evalC4K22_40_spec (wa wc pA1 pC1 pA2 pC2 pA3 pC3 pA4 pC4 : List ℕ)
    (A1 C1 A2 C2 A3 C3 A4 C4 : ℕ → ℕ → ℕ)
    (hwa : wa.length = 40) (hwc : wc.length = 40)
    (hA1l : pA1.length = 40) (hC1l : pC1.length = 40)
    (hA2l : pA2.length = 40) (hC2l : pC2.length = 40)
    (hA3l : pA3.length = 40) (hC3l : pC3.length = 40)
    (hA4l : pA4.length = 40) (hC4l : pC4.length = 40)
    (hbA1 : ∀ s < 40, ∀ t < 40, A1 s t ≤ D_DEN)
    (hbC1 : ∀ u < 40, ∀ t < 40, C1 u t ≤ 100000 * D_DEN)
    (hbA2 : ∀ s < 40, ∀ t < 40, A2 s t ≤ D_DEN)
    (hbC2 : ∀ u < 40, ∀ t < 40, C2 u t ≤ 100000 * D_DEN)
    (hbA3 : ∀ s < 40, ∀ t < 40, A3 s t ≤ D_DEN)
    (hbC3 : ∀ u < 40, ∀ t < 40, C3 u t ≤ 100000 * D_DEN)
    (hbA4 : ∀ s < 40, ∀ t < 40, A4 s t ≤ D_DEN)
    (hbC4 : ∀ u < 40, ∀ t < 40, C4 u t ≤ 100000 * D_DEN)
    (hpA1 : ∀ s < 40, pA1[s]! = polyEval B71 40 (A1 s))
    (hpC1 : ∀ u < 40, pC1[u]! = polyEval B71 40 (fun j => C1 u (39 - j)))
    (hpA2 : ∀ s < 40, pA2[s]! = polyEval B71 40 (A2 s))
    (hpC2 : ∀ u < 40, pC2[u]! = polyEval B71 40 (fun j => C2 u (39 - j)))
    (hpA3 : ∀ s < 40, pA3[s]! = polyEval B71 40 (A3 s))
    (hpC3 : ∀ u < 40, pC3[u]! = polyEval B71 40 (fun j => C3 u (39 - j)))
    (hpA4 : ∀ s < 40, pA4[s]! = polyEval B71 40 (A4 s))
    (hpC4 : ∀ u < 40, pC4[u]! = polyEval B71 40 (fun j => C4 u (39 - j))) :
    evalC4K22_40 wa wc pA1 pC1 pA2 pC2 pA3 pC3 pA4 pC4 =
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! *
          ((∑ t ∈ Finset.range 40, A1 s t * C1 u t) + (∑ t ∈ Finset.range 40, A2 s t * C2 u t)) *
          ((∑ t ∈ Finset.range 40, A3 s t * C3 u t) + (∑ t ∈ Finset.range 40, A4 s t * C4 u t)) := by
  have hB71_2 : 2 * (40 * (D_DEN * (100000 * D_DEN))) < B71 := by rw [B71_eq]; exact b71_cap_double
  have hg1 := group20_40_spec C1 pC1 hC1l hpC1
  have hg2 := group20_40_spec C2 pC2 hC2l hpC2
  have hg3 := group20_40_spec C3 pC3 hC3l hpC3
  have hg4 := group20_40_spec C4 pC4 hC4l hpC4
  set wL := wc.take 20; set wH := wc.drop 20
  set w0 := wL.take 10; set w1 := wL.drop 10
  set w2 := wH.take 10; set w3 := wH.drop 10
  have hw0 : w0.length = 10 := by simp [w0, wL, hwc]
  have hw1 : w1.length = 10 := by simp [w1, wL, hwc]
  have hw2 : w2.length = 10 := by simp [w2, wH, hwc]
  have hw3 : w3.length = 10 := by simp [w3, wH, hwc]
  have hwL_app : w0 ++ w1 = wL := List.take_append_drop 10 wL
  have hwH_app : w2 ++ w3 = wH := List.take_append_drop 10 wH
  have hrow : ∀ s < 40,
      let sA := dot20_40 ((pA1[s]! * (group20_40 pC1).1 + pA2[s]! * (group20_40 pC2).1) / S39_71)
                         ((pA3[s]! * (group20_40 pC3).1 + pA4[s]! * (group20_40 pC4).1) / S39_71) w0 w1
      let sB := dot20_40 ((pA1[s]! * (group20_40 pC1).2 + pA2[s]! * (group20_40 pC2).2) / S39_71)
                         ((pA3[s]! * (group20_40 pC3).2 + pA4[s]! * (group20_40 pC4).2) / S39_71) w2 w3
      sA + sB = ∑ u ∈ Finset.range 40,
        wc[u]! * ((∑ t ∈ Finset.range 40, A1 s t * C1 u t) + (∑ t ∈ Finset.range 40, A2 s t * C2 u t)) *
                 ((∑ t ∈ Finset.range 40, A3 s t * C3 u t) + (∑ t ∈ Finset.range 40, A4 s t * C4 u t)) := by
    intro s hs; dsimp only
    rw [dot20_40_spec _ _ w0 w1 hw0 hw1, dot20_40_spec _ _ w2 w3 hw2 hw3, hwL_app, hwH_app,
        show (40 : ℕ) = 20 + 20 by rfl, Finset.sum_range_add]
    have h12A := kronecker_dense_pack_sum2_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71_2
      (A1 s) (A2 s) (fun u t => C1 u t) (fun u t => C2 u t) (hbA1 s hs) (hbA2 s hs)
      (fun u hu => hbC1 u (by omega)) (fun u hu => hbC2 u (by omega))
    have h34A := kronecker_dense_pack_sum2_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71_2
      (A3 s) (A4 s) (fun u t => C3 u t) (fun u t => C4 u t) (hbA3 s hs) (hbA4 s hs)
      (fun u hu => hbC3 u (by omega)) (fun u hu => hbC4 u (by omega))
    have h12B := kronecker_dense_pack_sum2_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71_2
      (A1 s) (A2 s) (fun u t => C1 (20 + u) t) (fun u t => C2 (20 + u) t) (hbA1 s hs) (hbA2 s hs)
      (fun u hu => hbC1 (20 + u) (by omega)) (fun u hu => hbC2 (20 + u) (by omega))
    have h34B := kronecker_dense_pack_sum2_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71_2
      (A3 s) (A4 s) (fun u t => C3 (20 + u) t) (fun u t => C4 (20 + u) t) (hbA3 s hs) (hbA4 s hs)
      (fun u hu => hbC3 (20 + u) (by omega)) (fun u hu => hbC4 (20 + u) (by omega))
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro u hu
      have hu' := Finset.mem_range.mp hu
      have hw_eq : wL[u]! = wc[u]! := by simp [wL, List.getElem!_eq_getElem?_getD, hu']
      rw [hw_eq, hpA1 s hs, hpA2 s hs, hpA3 s hs, hpA4 s hs, hg1.1, hg2.1, hg3.1, hg4.1,
          S39_71_eq, S40_71_eq, h12A u hu', h34A u hu']
    · apply Finset.sum_congr rfl; intro u hu
      have hu' := Finset.mem_range.mp hu
      have hw_eq : wH[u]! = wc[20 + u]! := by simp [wH, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
      rw [hw_eq, hpA1 s hs, hpA2 s hs, hpA3 s hs, hpA4 s hs, hg1.2, hg2.2, hg3.2, hg4.2,
          S39_71_eq, S40_71_eq, h12B u hu', h34B u hu']
  have hloop : ∀ (m off : ℕ) (ws r1s r2s r3s r4s : List ℕ) (acc : ℕ),
      off + m = 40 → ws.length = m → r1s.length = m → r2s.length = m → r3s.length = m → r4s.length = m →
      (∀ j < m, ws[j]! = wa[off + j]!) →
      (∀ j < m, r1s[j]! = pA1[off + j]!) → (∀ j < m, r2s[j]! = pA2[off + j]!) →
      (∀ j < m, r3s[j]! = pA3[off + j]!) → (∀ j < m, r4s[j]! = pA4[off + j]!) →
      fusedK22Rows40 w0 w1 w2 w3
        (group20_40 pC1).1 (group20_40 pC1).2 (group20_40 pC2).1 (group20_40 pC2).2
        (group20_40 pC3).1 (group20_40 pC3).2 (group20_40 pC4).1 (group20_40 pC4).2
        ws r1s r2s r3s r4s acc =
      acc + ∑ j ∈ Finset.range m, wa[off + j]! * ∑ u ∈ Finset.range 40,
        wc[u]! * ((∑ t ∈ Finset.range 40, A1 (off + j) t * C1 u t) + (∑ t ∈ Finset.range 40, A2 (off + j) t * C2 u t)) *
                 ((∑ t ∈ Finset.range 40, A3 (off + j) t * C3 u t) + (∑ t ∈ Finset.range 40, A4 (off + j) t * C4 u t)) := by
    intro m; induction m with
    | zero =>
      intro off ws r1s r2s r3s r4s acc _ h1 _ _ _ _ _ _ _ _ _
      rcases ws with _ | _
      · simp [fusedK22Rows40]
      · simp at h1
    | succ m ih =>
      intro off ws r1s r2s r3s r4s acc hom h1 h2 h3 h4 h5 hws hr1 hr2 hr3 hr4
      rcases ws with _ | ⟨w, ws'⟩
      · simp at h1
      rcases r1s with _ | ⟨r1, r1s'⟩
      · simp at h2
      rcases r2s with _ | ⟨r2, r2s'⟩
      · simp at h3
      rcases r3s with _ | ⟨r3, r3s'⟩
      · simp at h4
      rcases r4s with _ | ⟨r4, r4s'⟩
      · simp at h5
      have hw0' : w = wa[off]! := by simpa using hws 0 (by omega)
      have hr10 : r1 = pA1[off]! := by simpa using hr1 0 (by omega)
      have hr20 : r2 = pA2[off]! := by simpa using hr2 0 (by omega)
      have hr30 : r3 = pA3[off]! := by simpa using hr3 0 (by omega)
      have hr40 : r4 = pA4[off]! := by simpa using hr4 0 (by omega)
      simp only [fusedK22Rows40, forceNat_eq, nat_add_eq, nat_mul_eq, shr_2769_eq,
        hw0', hr10, hr20, hr30, hr40]
      rw [hrow off (by omega),
          ih (off + 1) ws' r1s' r2s' r3s' r4s' _ (by omega) (by simpa using h1) (by simpa using h2)
            (by simpa using h3) (by simpa using h4) (by simpa using h5)
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hws (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hr1 (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hr2 (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hr3 (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hr4 (j + 1) (by omega))]
      conv_rhs => rw [Finset.sum_range_succ']
      have hcong : ∑ j ∈ Finset.range m, wa[off + (j + 1)]! * ∑ u ∈ Finset.range 40,
            wc[u]! * ((∑ t ∈ Finset.range 40, A1 (off + (j + 1)) t * C1 u t) + (∑ t ∈ Finset.range 40, A2 (off + (j + 1)) t * C2 u t)) *
                     ((∑ t ∈ Finset.range 40, A3 (off + (j + 1)) t * C3 u t) + (∑ t ∈ Finset.range 40, A4 (off + (j + 1)) t * C4 u t)) =
          ∑ j ∈ Finset.range m, wa[off + 1 + j]! * ∑ u ∈ Finset.range 40,
            wc[u]! * ((∑ t ∈ Finset.range 40, A1 (off + 1 + j) t * C1 u t) + (∑ t ∈ Finset.range 40, A2 (off + 1 + j) t * C2 u t)) *
                     ((∑ t ∈ Finset.range 40, A3 (off + 1 + j) t * C3 u t) + (∑ t ∈ Finset.range 40, A4 (off + 1 + j) t * C4 u t)) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show off + (j + 1) = off + 1 + j by omega]
      simp only [Nat.add_zero]; rw [hcong]; ring
  unfold evalC4K22_40
  simp only [forceNatList_eq, splitN_spec, forcePair_eq]
  have hfin := hloop 40 0 wa pA1 pA2 pA3 pA4 0 rfl hwa hA1l hA2l hA3l hA4l
    (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)
  simp only [zero_add] at hfin
  rw [hfin]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring

theorem evalC4BlueTask40_eq (a c b1 b2 b3 b4 : Fin 192)
    (h1a : isFrac a.val b1.val = true) (h1c : isFrac b1.val c.val = true)
    (h2a : isFrac a.val b2.val = true) (h2c : isFrac b2.val c.val = true)
    (h3a : isFrac a.val b3.val = true) (h3c : isFrac b3.val c.val = true)
    (h4a : isFrac a.val b4.val = true) (h4c : isFrac b4.val c.val = true) :
    evalC4BlueTask40 (a.val, c.val, b1.val, b2.val, b3.val, b4.val) =
      evalC4BlueTask (a.val, c.val, b1.val, b2.val, b3.val, b4.val) := by
  have hpair : ∀ (x y : Fin 192),
      isFrac a.val x.val = true → isFrac x.val c.val = true →
      isFrac a.val y.val = true → isFrac y.val c.val = true →
      evalC4Pair_40 (W_q a.val) (W_q c.val) (pADir a.val x.val) (pCDir x.val c.val)
        (pADir a.val y.val) (pCDir y.val c.val) =
      evalC4PairPre (W_q a.val) (W_q c.val) (pADir a.val x.val) (pCDir x.val c.val)
        (pADir a.val y.val) (pCDir y.val c.val) := by
    intro x y hxa hxc hya hyc
    have hAx := directed_tables_spec a x hxa
    have hCx := directed_tables_spec x c hxc
    have hAy := directed_tables_spec a y hya
    have hCy := directed_tables_spec y c hyc
    let A1 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a x ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
    let C1 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a x ⟨t, ht⟩ * Fb89a x c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
    let A2 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a y ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
    let C2 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a y ⟨t, ht⟩ * Fb89a y c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
    have h40 := evalC4Pair_40_spec (W_q a.val) (W_q c.val) (pADir a.val x.val) (pCDir x.val c.val)
      (pADir a.val y.val) (pCDir y.val c.val) A1 C1 A2 C2
      (W_q_spec a.val a.isLt).1 (W_q_spec c.val c.isLt).1 hAx.1 hCx.2.1 hAy.1 hCy.2.1
      (fun s hs t ht => by simp [A1, hs, ht, Fb89a_le_D])
      (fun u hu t ht => by simp [C1, hu, ht]; exact Nat.mul_le_mul ((W_q_spec x.val x.isLt).2.2 t ht) (Fb89a_le_D x c ⟨t, ht⟩ ⟨u, hu⟩))
      (fun s hs t ht => by simp [A2, hs, ht, Fb89a_le_D])
      (fun u hu t ht => by simp [C2, hu, ht]; exact Nat.mul_le_mul ((W_q_spec y.val y.isLt).2.2 t ht) (Fb89a_le_D y c ⟨t, ht⟩ ⟨u, hu⟩))
      (fun s hs => by rw [hAx.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A1, hs, Finset.mem_range.mp ht])
      (fun u hu => by rw [hCx.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C1, hu, show 39 - j < 40 by omega])
      (fun s hs => by rw [hAy.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A2, hs, Finset.mem_range.mp ht])
      (fun u hu => by rw [hCy.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C2, hu, show 39 - j < 40 by omega])
    have hpre := evalC4PairPre_spec (W_q a.val) (W_q c.val) (pADir a.val x.val) (pCDir x.val c.val)
      (pADir a.val y.val) (pCDir y.val c.val) A1 C1 A2 C2
      (W_q_spec a.val a.isLt).1 (W_q_spec c.val c.isLt).1 hAx.1 hCx.2.1 hAy.1 hCy.2.1
      (fun s hs t ht => by simp [A1, hs, ht, Fb89a_le_D])
      (fun s hs t ht => by simp [A2, hs, ht, Fb89a_le_D])
      (fun u hu t ht => by simp [C1, hu, ht]; exact Nat.mul_le_mul ((W_q_spec x.val x.isLt).2.2 t ht) (Fb89a_le_D x c ⟨t, ht⟩ ⟨u, hu⟩))
      (fun u hu t ht => by simp [C2, hu, ht]; exact Nat.mul_le_mul ((W_q_spec y.val y.isLt).2.2 t ht) (Fb89a_le_D y c ⟨t, ht⟩ ⟨u, hu⟩))
      (fun s hs => by rw [hAx.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A1, hs, Finset.mem_range.mp ht])
      (fun u hu => by rw [hCx.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C1, hu, show 39 - j < 40 by omega])
      (fun s hs => by rw [hAy.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A2, hs, Finset.mem_range.mp ht])
      (fun u hu => by rw [hCy.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C2, hu, show 39 - j < 40 by omega])
    rw [h40, hpre]
  unfold evalC4BlueTask40 evalC4BlueTask
  simp only [forceNatList_eq]
  rw [hpair b1 b2 h1a h1c h2a h2c, hpair b3 b4 h3a h3c h4a h4c]

theorem evalC4RedTask40_eq (a c b1 b2 b3 b4 : Fin 192)
    (h1a : isFrac a.val b1.val = true) (h1c : isFrac b1.val c.val = true)
    (h2a : isFrac a.val b2.val = true) (h2c : isFrac b2.val c.val = true)
    (h3a : isFrac a.val b3.val = true) (h3c : isFrac b3.val c.val = true)
    (h4a : isFrac a.val b4.val = true) (h4c : isFrac b4.val c.val = true) :
    evalC4RedTask40 (a.val, c.val, b1.val, b2.val, b3.val, b4.val) =
      evalC4RedTask (a.val, c.val, b1.val, b2.val, b3.val, b4.val) := by
  have hA1 := directed_tables_spec a b1 h1a; have hC1 := directed_tables_spec b1 c h1c
  have hA2 := directed_tables_spec a b2 h2a; have hC2 := directed_tables_spec b2 c h2c
  have hA3 := directed_tables_spec a b3 h3a; have hC3 := directed_tables_spec b3 c h3c
  have hA4 := directed_tables_spec a b4 h4a; have hC4 := directed_tables_spec b4 c h4c
  let A (x : Fin 192) (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a x ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C (x : Fin 192) (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a x ⟨t, ht⟩ * Fb89a x c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  have h40 := evalC4K22_40_spec (W_q a.val) (W_q c.val)
    (pADir a.val b1.val) (pCDir b1.val c.val) (pADir a.val b2.val) (pCDir b2.val c.val)
    (pADir a.val b3.val) (pCDir b3.val c.val) (pADir a.val b4.val) (pCDir b4.val c.val)
    (A b1) (C b1) (A b2) (C b2) (A b3) (C b3) (A b4) (C b4)
    (W_q_spec a.val a.isLt).1 (W_q_spec c.val c.isLt).1
    hA1.1 hC1.2.1 hA2.1 hC2.2.1 hA3.1 hC3.2.1 hA4.1 hC4.2.1
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b1.val b1.isLt).2.2 t ht) (Fb89a_le_D b1 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b2.val b2.isLt).2.2 t ht) (Fb89a_le_D b2 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b3.val b3.isLt).2.2 t ht) (Fb89a_le_D b3 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b4.val b4.isLt).2.2 t ht) (Fb89a_le_D b4 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun s hs => by rw [hA1.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC1.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
    (fun s hs => by rw [hA2.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC2.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
    (fun s hs => by rw [hA3.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC3.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
    (fun s hs => by rw [hA4.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC4.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
  have hpre := evalC4K22Pre_spec (W_q a.val) (W_q c.val)
    (pADir a.val b1.val) (pCDir b1.val c.val) (pADir a.val b2.val) (pCDir b2.val c.val)
    (pADir a.val b3.val) (pCDir b3.val c.val) (pADir a.val b4.val) (pCDir b4.val c.val)
    (A b1) (C b1) (A b2) (C b2) (A b3) (C b3) (A b4) (C b4)
    (W_q_spec a.val a.isLt).1 (W_q_spec c.val c.isLt).1
    hA1.1 hC1.2.1 hA2.1 hC2.2.1 hA3.1 hC3.2.1 hA4.1 hC4.2.1
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun s hs t ht => by simp [A, hs, ht, Fb89a_le_D])
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b1.val b1.isLt).2.2 t ht) (Fb89a_le_D b1 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b2.val b2.isLt).2.2 t ht) (Fb89a_le_D b2 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b3.val b3.isLt).2.2 t ht) (Fb89a_le_D b3 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun u hu t ht => by simp [C, hu, ht]; exact Nat.mul_le_mul ((W_q_spec b4.val b4.isLt).2.2 t ht) (Fb89a_le_D b4 c ⟨t, ht⟩ ⟨u, hu⟩))
    (fun s hs => by rw [hA1.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC1.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
    (fun s hs => by rw [hA2.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC2.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
    (fun s hs => by rw [hA3.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC3.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
    (fun s hs => by rw [hA4.2.2.2.1 s hs]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht; simp [A, hs, Finset.mem_range.mp ht])
    (fun u hu => by rw [hC4.2.2.2.2.1 u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj; have hj' := Finset.mem_range.mp hj; simp [C, hu, show 39 - j < 40 by omega])
  unfold evalC4RedTask40 evalC4RedTask
  dsimp only
  rw [h40, hpre]

lemma evalC4BlueList40_spec :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      evalC4BlueList40 ts acc = acc + (ts.map evalC4BlueTask40).sum
  | [], acc => by simp [evalC4BlueList40]
  | t :: ts, acc => by
    simp only [evalC4BlueList40, forceNat_eq, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalC4BlueList40_spec ts]; ring

lemma evalC4RedList40_spec :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      evalC4RedList40 ts acc = acc + (ts.map evalC4RedTask40).sum
  | [], acc => by simp [evalC4RedList40]
  | t :: ts, acc => by
    simp only [evalC4RedList40, forceNat_eq, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalC4RedList40_spec ts]; ring


private lemma packRevSplit2_spec :
    ∀ (xs : List ℕ) (lo hi : ℕ),
      packRevSplit2 xs lo hi =
        (lo * B71 ^ xs.length + polyEval B71 xs.length (fun j => xs[xs.length - 1 - j]! % P2_31),
         hi * B71 ^ xs.length + polyEval B71 xs.length (fun j => xs[xs.length - 1 - j]! / P2_31))
  | [], lo, hi => by simp [packRevSplit2, polyEval]
  | x :: xs, lo, hi => by
    simp only [packRevSplit2, nat_add_eq, shl_71_eq, land_M31_eq, shr_31_eq,
      packRevSplit2_spec xs, List.length_cons]
    apply Prod.ext
    · unfold polyEval
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Nat.sub_self, List.getElem!_cons_zero]
      have hcong : ∑ i ∈ Finset.range xs.length, (x :: xs)[xs.length - i]! % P2_31 * B71 ^ i =
          ∑ i ∈ Finset.range xs.length, xs[xs.length - 1 - i]! % P2_31 * B71 ^ i := by
        apply Finset.sum_congr rfl; intro i hi'
        have hi'' := Finset.mem_range.mp hi'
        rw [show xs.length - i = (xs.length - 1 - i) + 1 by omega, List.getElem!_cons_succ]
      rw [hcong, pow_succ]; ring
    · unfold polyEval
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Nat.sub_self, List.getElem!_cons_zero]
      have hcong : ∑ i ∈ Finset.range xs.length, (x :: xs)[xs.length - i]! / P2_31 * B71 ^ i =
          ∑ i ∈ Finset.range xs.length, xs[xs.length - 1 - i]! / P2_31 * B71 ^ i := by
        apply Finset.sum_congr rfl; intro i hi'
        have hi'' := Finset.mem_range.mp hi'
        rw [show xs.length - i = (xs.length - 1 - i) + 1 by omega, List.getElem!_cons_succ]
      rw [hcong, pow_succ]; ring

private lemma dot20_p4_spec (xLo xHi : ℕ) (rL rH : List ℕ) (hL : rL.length = 10) (hH : rH.length = 10) :
    dot20_p4 xLo xHi rL rH =
      ∑ u ∈ Finset.range 20,
        (((xLo / S40_71 ^ u) % B71) + ((xHi / S40_71 ^ u) % B71) * P2_31) * (rL ++ rH)[u]! := by
  have h5 : ∀ (a b r0 r1 r2 r3 r4 : ℕ),
      dot5_p4 a b r0 r1 r2 r3 r4 =
        ((a % B71) + (b % B71) * P2_31) * r0 +
        (((a / S40_71) % B71) + ((b / S40_71) % B71) * P2_31) * r1 +
        (((a / S40_71 ^ 2) % B71) + ((b / S40_71 ^ 2) % B71) * P2_31) * r2 +
        (((a / S40_71 ^ 3) % B71) + ((b / S40_71 ^ 3) % B71) * P2_31) * r3 +
        (((a / S40_71 ^ 4) % B71) + ((b / S40_71 ^ 4) % B71) * P2_31) * r4 := by
    intro a b r0 r1 r2 r3 r4
    unfold dot5_p4 dot2_p4
    simp only [nat_add_eq, nat_mul_eq, shl_31_eq, land_M71_eq, land_M80_71_eq, land_M120_71_eq,
      shr_2840_eq, shr_5680_eq, shr_8520_eq, S120_71_eq, S80_71_s_eq]
    have hm0 : ∀ z : ℕ, ((z % S40_71 ^ 3) % S40_71 ^ 2) % B71 = z % B71 := fun z => by
      simpa using (slot_mod B71_dvd_S40_71 (X := z % S40_71 ^ 3) (a := 2) (u := 0) (by omega)).trans
        (slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 0) (by omega))
    have hm1 : ∀ z : ℕ, (((z % S40_71 ^ 3) % S40_71 ^ 2) / S40_71) % B71 = (z / S40_71) % B71 := fun z => by
      simpa using (slot_mod B71_dvd_S40_71 (X := z % S40_71 ^ 3) (a := 2) (u := 1) (by omega)).trans
        (slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 1) (by omega))
    have hm2 : ∀ z : ℕ, ((z % S40_71 ^ 3) / S40_71 ^ 2) % B71 = (z / S40_71 ^ 2) % B71 := fun z =>
      slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 2) (by omega)
    have hm4 : ∀ z : ℕ, ((z / S40_71 ^ 3) / S40_71) % B71 = (z / S40_71 ^ 4) % B71 := fun z => by
      simpa using slot_div (S := S40_71) (B := B71) (X := z) (a := 3) (u := 1)
    rw [hm0 a, hm0 b, hm1 a, hm1 b, hm2 a, hm2 b, hm4 a, hm4 b]; ring
  have h10 : ∀ (a b : ℕ) (rs : List ℕ), rs.length = 10 →
      dot10_p4 a b rs = ∑ u ∈ Finset.range 10,
        (((a / S40_71 ^ u) % B71) + ((b / S40_71 ^ u) % B71) * P2_31) * rs[u]! := by
    intro a b rs hrs
    rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (exfalso; simp at hrs; done)
    unfold dot10_p4
    simp only [nat_add_eq, land_M200_71_eq, shr_14200_eq, S200_71_eq, h5]
    have hm : ∀ (z u : ℕ), u < 5 → ((z % S40_71 ^ 5) / S40_71 ^ u) % B71 = (z / S40_71 ^ u) % B71 :=
      fun z u hu => slot_mod B71_dvd_S40_71 hu
    have hd : ∀ (z u : ℕ), ((z / S40_71 ^ 5) / S40_71 ^ u) % B71 = (z / S40_71 ^ (5 + u)) % B71 :=
      fun z u => slot_div
    have h0 := fun z => by simpa using hm z 0 (by omega)
    have h1 := fun z => by simpa using hm z 1 (by omega)
    have h2 := fun z => hm z 2 (by omega)
    have h3 := fun z => hm z 3 (by omega)
    have h4 := fun z => hm z 4 (by omega)
    have h6 := fun z => by simpa using hd z 1
    have h7 := fun z => by simpa using hd z 2
    have h8 := fun z => by simpa using hd z 3
    have h9 := fun z => by simpa using hd z 4
    rw [h0 a, h0 b, h1 a, h1 b, h2 a, h2 b, h3 a, h3 b, h4 a, h4 b,
        h6 a, h6 b, h7 a, h7 b, h8 a, h8 b, h9 a, h9 b]
    repeat rw [Finset.sum_range_succ]
    rw [Finset.sum_range_zero]
    simp only [pow_zero, Nat.div_one, pow_one, List.getElem!_cons_zero, List.getElem!_cons_succ, zero_add]
    ring
  unfold dot20_p4
  simp only [nat_add_eq, land_M400_71_eq, shr_28400_eq, S400_71_eq, h10 _ _ rL hL, h10 _ _ rH hH]
  rw [show (20 : ℕ) = 10 + 10 by rfl, Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hr_w : (rL ++ rH)[u]! = rL[u]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
    rw [slot_mod B71_dvd_S40_71 hu', slot_mod B71_dvd_S40_71 hu', hr_w]
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hr_w : (rL ++ rH)[10 + u]! = rH[u]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show 10 + u - rL.length = u by omega, ← List.getElem!_eq_getElem?_getD]
    rw [slot_div, slot_div, hr_w]

lemma b71_cap_p4 : 40 * (2 ^ 35 * D_DEN) < B71 := by decide

theorem bilinear40_spec (lhs rhs : List ℕ) (F : ℕ → ℕ → ℕ) (pCols : List ℕ)
    (hl : lhs.length = 40) (hr : rhs.length = 40) (hp : pCols.length = 40)
    (hbL : ∀ t < 40, lhs[t]! ≤ 2 ^ 65)
    (hbF : ∀ t < 40, ∀ u < 40, F t u ≤ D_DEN)
    (hpC : ∀ u < 40, pCols[u]! = polyEval B71 40 (fun t => F t u)) :
    bilinear40 lhs (group20_40 pCols).1 (group20_40 pCols).2 rhs =
      ∑ t ∈ Finset.range 40, ∑ u ∈ Finset.range 40, lhs[t]! * F t u * rhs[u]! := by
  let g (u j : ℕ) : ℕ := F (39 - j) u
  have hpC' : ∀ u < 40, pCols[u]! = polyEval B71 40 (fun j => g u (39 - j)) := by
    intro u hu; rw [hpC u hu]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [g, show 39 - (39 - j) = j by omega]
  have hg := group20_40_spec g pCols hp hpC'
  have hlo_b : ∀ j < 40, lhs[39 - j]! % P2_31 ≤ 2 ^ 35 := fun j _ => by
    rw [P2_31_eq]
    exact le_trans (le_of_lt (Nat.mod_lt _ (by decide))) (by decide)
  have hhi_b : ∀ j < 40, lhs[39 - j]! / P2_31 ≤ 2 ^ 35 := fun j hj => by
    have h1 := hbL (39 - j) (by omega)
    rw [P2_31_eq]; exact Nat.div_le_of_le_mul (by linarith)
  have hloA := kronecker_dense_pack_exact B71 40 20 (2 ^ 35) D_DEN (by omega) b71_cap_p4
    (fun j => lhs[39 - j]! % P2_31) (fun u j => g u j) hlo_b (fun u hu j hj => hbF (39 - j) (by omega) u (by omega))
  have hhiA := kronecker_dense_pack_exact B71 40 20 (2 ^ 35) D_DEN (by omega) b71_cap_p4
    (fun j => lhs[39 - j]! / P2_31) (fun u j => g u j) hhi_b (fun u hu j hj => hbF (39 - j) (by omega) u (by omega))
  have hloB := kronecker_dense_pack_exact B71 40 20 (2 ^ 35) D_DEN (by omega) b71_cap_p4
    (fun j => lhs[39 - j]! % P2_31) (fun u j => g (20 + u) j) hlo_b (fun u hu j hj => hbF (39 - j) (by omega) (20 + u) (by omega))
  have hhiB := kronecker_dense_pack_exact B71 40 20 (2 ^ 35) D_DEN (by omega) b71_cap_p4
    (fun j => lhs[39 - j]! / P2_31) (fun u j => g (20 + u) j) hhi_b (fun u hu j hj => hbF (39 - j) (by omega) (20 + u) (by omega))
  have hrecomb : ∀ u < 40,
      (∑ j ∈ Finset.range 40, lhs[39 - j]! % P2_31 * g u j) +
      (∑ j ∈ Finset.range 40, lhs[39 - j]! / P2_31 * g u j) * P2_31 =
      ∑ t ∈ Finset.range 40, lhs[t]! * F t u := by
    intro u _
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have hrev : ∀ h : ℕ → ℕ, ∑ j ∈ Finset.range 40, h (39 - j) = ∑ t ∈ Finset.range 40, h t := fun h => by
      refine Finset.sum_bij (fun j _ => 39 - j) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun t ht => ⟨39 - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by have := Finset.mem_range.mp ht; omega⟩)
        (fun _ _ => rfl)
    rw [← hrev (fun t => lhs[t]! * F t u)]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [g]
    have hd := Nat.mod_add_div (lhs[39 - j]!) P2_31
    calc lhs[39 - j]! % P2_31 * F (39 - j) u + lhs[39 - j]! / P2_31 * F (39 - j) u * P2_31
        = (lhs[39 - j]! % P2_31 + P2_31 * (lhs[39 - j]! / P2_31)) * F (39 - j) u := by ring
      _ = lhs[39 - j]! * F (39 - j) u := by rw [hd]
  set rL := rhs.take 20; set rH := rhs.drop 20
  set r0 := rL.take 10; set r1 := rL.drop 10
  set r2 := rH.take 10; set r3 := rH.drop 10
  have hr0 : r0.length = 10 := by simp [r0, rL, hr]
  have hr1 : r1.length = 10 := by simp [r1, rL, hr]
  have hr2 : r2.length = 10 := by simp [r2, rH, hr]
  have hr3 : r3.length = 10 := by simp [r3, rH, hr]
  unfold bilinear40
  rw [packRevSplit2_spec lhs 0 0, hl]
  simp only [zero_mul, zero_add, forceNat_eq, splitN_spec, nat_add_eq, nat_mul_eq, shr_2769_eq]
  rw [dot20_p4_spec _ _ r0 r1 hr0 hr1, dot20_p4_spec _ _ r2 r3 hr2 hr3,
      List.take_append_drop, List.take_append_drop, S39_71_eq, S40_71_eq, hg.1, hg.2]
  rw [Finset.sum_comm, show (40 : ℕ) = 20 + 20 by rfl, Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hr_eq : rL[u]! = rhs[u]! := by simp [rL, List.getElem!_eq_getElem?_getD, hu']
    rw [hloA u hu', hhiA u hu', hrecomb u (by omega), hr_eq, Finset.sum_mul]
  · apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hr_eq : rH[u]! = rhs[20 + u]! := by simp [rH, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    rw [hloB u hu', hhiB u hu', hrecomb (20 + u) (by omega), hr_eq, Finset.sum_mul]

private lemma sumFwP4F_eq_sumFwP4 (m00 m01 m02 m03 m10 m11 m12 m13 : ℕ) :
    ∀ (xs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ p ∈ xs, p.1 < 192) →
      sumFwP4F m00 m01 m02 m03 m10 m11 m12 m13 xs acc =
      sumFwP4 m00 m01 m02 m03 m10 m11 m12 m13 xs acc
  | [], acc, _ => rfl
  | (a3, fw3) :: xs, acc, hxs => by
    have h3 : a3 < 192 := hxs (a3, fw3) (by simp)
    unfold sumFwP4F sumFwP4
    rw [getBit4F_eq_getBit4 _ _ _ _ a3 h3, getBit4F_eq_getBit4 _ _ _ _ a3 h3]
    split_ifs
    · exact sumFwP4F_eq_sumFwP4 _ _ _ _ _ _ _ _ xs (vecAdd acc fw3) (fun p hp => hxs p (by simp [hp]))
    · exact sumFwP4F_eq_sumFwP4 _ _ _ _ _ _ _ _ xs acc (fun p hp => hxs p (by simp [hp]))

theorem evalP4Edge40_eq (e : ℕ) (he : e < 1248) :
    evalP4Edge40 e = evalP4Edge e := by
  have hee := edgeEnds_spec e he
  let a1 : Fin 192 := ⟨(edgeEnds e).1, by omega⟩
  let a2 : Fin 192 := ⟨(edgeEnds e).2, hee.2.1⟩
  have hcert := all_blocks_certified e he
  have hsp := certBlockFull_spec _ _ (W_q_spec a1.val a1.isLt).1 (W_q_spec a2.val a2.isLt).1 _ _ _ _ _ _ _ hcert
  have hdir : ∀ (useRed swap : Bool) (u v : Fin 192) (pCols : List ℕ),
      (if swap then (u, v) = (a2, a1) else (u, v) = (a1, a2)) →
      pCols.length = 40 →
      (∀ s2 < 40, pCols[s2]! = polyEval B71 40 (fun s1 =>
        if swap then spLookup ((spBlock e)[s2]!) s1 else spLookup ((spBlock e)[s1]!) s2)) →
      evalP4OneDir40 useRed u.val v.val (W_q u.val) (W_q v.val)
        (group20_40 pCols).1 (group20_40 pCols).2 ((nb_list v.val).map (fun a3 => (a3, fwDir v.val a3))) =
      evalP4OneDir useRed swap u.val v.val (spBlock e) := by
    intro useRed swap u v pCols huv hpl hpC
    have hnbv := nb_list_spec v.val v.isLt
    have hnbu := nb_list_spec u.val u.isLt
    have hfwv : ∀ p ∈ (nb_list v.val).map (fun a3 => (a3, fwDir v.val a3)),
        p.1 < 192 ∧ p.2.length = 40 := fun p hp => by
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      have hx192 := hnbv.2.1 x hx
      exact ⟨hx192, (directed_tables_spec v ⟨x, hx192⟩ ((hnbv.2.2 x hx192).mp hx)).2.2.1⟩
    have hsumFw_len : ∀ (m00 m01 m02 m03 m10 m11 m12 m13 : ℕ) (xs : List (ℕ × List ℕ)) (acc : List ℕ),
        acc.length = 40 → (∀ p ∈ xs, p.2.length = 40) →
        (sumFwP4 m00 m01 m02 m03 m10 m11 m12 m13 xs acc).length = 40 := by
      intro m00 m01 m02 m03 m10 m11 m12 m13 xs
      induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons p rest ih =>
        intro acc hacc hlen
        rcases p with ⟨a3, fw3⟩
        unfold sumFwP4
        split_ifs
        · have hfwl : fw3.length = 40 := hlen (a3, fw3) (by simp)
          exact ih (vecAdd acc fw3) (by rw [(vecAdd_spec acc fw3 (by omega)).1, hacc])
            (fun q hq => hlen q (by simp [hq]))
        · exact ih acc hacc (fun q hq => hlen q (by simp [hq]))
    have hgo : ∀ (xs : List ℕ) (acc : ℕ),
        (∀ a0 ∈ xs, a0 < 192 ∧ isFrac u.val a0 = true) →
        Eval.P4Common.evalP4OneDir40.go useRed u.val (W_q u.val) (W_q v.val)
          (group20_40 pCols).1 (group20_40 pCols).2
          ((nb_list v.val).map (fun a3 => (a3, fwDir v.val a3)))
          (mask4C useRed u.val).1 (mask4C useRed u.val).2.1 (mask4C useRed u.val).2.2.1 (mask4C useRed u.val).2.2.2
          (mask4C useRed v.val).1 (mask4C useRed v.val).2.1 (mask4C useRed v.val).2.2.1 (mask4C useRed v.val).2.2.2
          xs acc =
        Eval.P4Common.evalP4OneDir.go useRed swap u.val (spBlock e) (W_q u.val) (W_q v.val)
          (mask4C useRed u.val).1 (mask4C useRed u.val).2.1 (mask4C useRed u.val).2.2.1 (mask4C useRed u.val).2.2.2
          (mask4C useRed v.val).1 (mask4C useRed v.val).2.1 (mask4C useRed v.val).2.2.1 (mask4C useRed v.val).2.2.2
          ((nb_list v.val).map (fun a3 => (a3, fwDir v.val a3))) xs acc := by
      intro xs
      induction xs with
      | nil => intro acc _; rfl
      | cons a0 rest ih =>
        intro acc hxs
        have h0 : a0 < 192 := (hxs a0 (by simp)).1
        have hf0 : isFrac u.val a0 = true := (hxs a0 (by simp)).2
        have hrest : ∀ x ∈ rest, x < 192 ∧ isFrac u.val x = true := fun x hx => hxs x (by simp [hx])
        simp only [Eval.P4Common.evalP4OneDir40.go, Eval.P4Common.evalP4OneDir.go]
        rw [getBit4F_eq_getBit4 _ _ _ _ a0 h0]
        by_cases hbit : Nat.beq (getBit4 (mask4C useRed v.val).1 (mask4C useRed v.val).2.1
            (mask4C useRed v.val).2.2.1 (mask4C useRed v.val).2.2.2 a0) 1 = true
        · rw [ite_pos hbit, ite_pos hbit]
          rcases hm0 : mask4C useRed a0 with ⟨m00, m01, m02, m03⟩
          dsimp only
          rw [sumFwP4F_eq_sumFwP4 _ _ _ _ _ _ _ _ _ _ (fun p hp => (hfwv p hp).1)]
          set accR := sumFwP4 m00 m01 m02 m03
            (mask4C useRed u.val).1 (mask4C useRed u.val).2.1 (mask4C useRed u.val).2.2.1 (mask4C useRed u.val).2.2.2
            ((nb_list v.val).map (fun a3 => (a3, fwDir v.val a3))) Eval.P4Common.zero40
          have haccR_l : accR.length = 40 := hsumFw_len _ _ _ _ _ _ _ _ _ _ (by simp [Eval.P4Common.zero40]) (fun p hp => (hfwv p hp).2)
          have hd0 := directed_tables_spec u ⟨a0, h0⟩ hf0
          have hlhs := vecMul_spec (W_q u.val) (fwDir u.val a0) (by rw [(W_q_spec u.val u.isLt).1, hd0.2.2.1])
          have hrhs := vecMul_spec (W_q v.val) accR (by rw [(W_q_spec v.val v.isLt).1, haccR_l])
          have hlhs_l : (vecMul (W_q u.val) (fwDir u.val a0)).length = 40 := by rw [hlhs.1, (W_q_spec u.val u.isLt).1]
          have hrhs_l : (vecMul (W_q v.val) accR).length = 40 := by rw [hrhs.1, (W_q_spec v.val v.isLt).1]
          have hsp_eq : (if swap then spBilinear (vecMul (W_q v.val) accR) (spBlock e) (vecMul (W_q u.val) (fwDir u.val a0))
                         else spBilinear (vecMul (W_q u.val) (fwDir u.val a0)) (spBlock e) (vecMul (W_q v.val) accR)) =
              ∑ t ∈ Finset.range 40, ∑ s2 ∈ Finset.range 40,
                (vecMul (W_q u.val) (fwDir u.val a0))[t]! *
                (if swap then spLookup ((spBlock e)[s2]!) t else spLookup ((spBlock e)[t]!) s2) *
                (vecMul (W_q v.val) accR)[s2]! := by
            cases swap
            · simp only [Bool.false_eq_true, ite_false]
              exact spBilinear_spec hlhs_l hrhs_l hsp.1 hsp.2.2.2.2.2.2.2.1
            · simp only [ite_true]
              rw [spBilinear_spec hrhs_l hlhs_l hsp.1 hsp.2.2.2.2.2.2.2.1, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro s2 _; ring
          by_cases haz : allZero accR = true
          · rw [ite_pos haz]
            have hzero : (if swap then spBilinear (vecMul (W_q v.val) accR) (spBlock e) (vecMul (W_q u.val) (fwDir u.val a0))
                          else spBilinear (vecMul (W_q u.val) (fwDir u.val a0)) (spBlock e) (vecMul (W_q v.val) accR)) = 0 := by
              rw [hsp_eq]
              apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro s2 hs2
              have hs2' := Finset.mem_range.mp hs2
              rw [hrhs.2 s2 (by rw [(W_q_spec v.val v.isLt).1]; exact hs2'),
                  allZero_eq_true accR haz s2 (by omega), mul_zero, mul_zero]
            rw [hzero, nat_add_eq, Nat.add_zero]
            exact ih acc hrest
          · rw [ite_neg haz]
            simp only [forceNat_eq]
            have hbL : ∀ t < 40, (vecMul (W_q u.val) (fwDir u.val a0))[t]! ≤ 2 ^ 65 := by
              intro t ht
              rw [hlhs.2 t (by rw [(W_q_spec u.val u.isLt).1]; exact ht), hd0.2.2.2.2.2.1 ⟨t, ht⟩]
              have hw1 : (W_q u.val)[t]! ≤ 100000 := (W_q_spec u.val u.isLt).2.2 t ht
              have hfw_b : fwSum w89a Fb89a u ⟨a0, h0⟩ ⟨t, ht⟩ ≤ 40 * (100000 * D_DEN) := by
                unfold fwSum
                have hle : ∑ s : Fin 40, w89a ⟨a0, h0⟩ s * Fb89a u ⟨a0, h0⟩ ⟨t, ht⟩ s ≤
                    ∑ _s : Fin 40, 100000 * D_DEN := Finset.sum_le_sum fun s _ =>
                  Nat.mul_le_mul ((W_q_spec a0 h0).2.2 s.val s.isLt) (Fb89a_le_D u ⟨a0, h0⟩ ⟨t, ht⟩ s)
                simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hle
              have hmul := Nat.mul_le_mul hw1 hfw_b
              have hnum : 100000 * (40 * (100000 * D_DEN)) ≤ 2 ^ 65 := by decide
              exact le_trans hmul hnum
            have hbF : ∀ t < 40, ∀ s2 < 40,
                (if swap then spLookup ((spBlock e)[s2]!) t else spLookup ((spBlock e)[t]!) s2) ≤ D_DEN := by
              intro t ht s2 hs2
              cases swap
              · simpa using hsp.2.2.2.2.2.2.2.2.1 t ht s2
              · simpa using hsp.2.2.2.2.2.2.2.2.1 s2 hs2 t
            rw [bilinear40_spec _ _ _ pCols hlhs_l hrhs_l hpl hbL hbF hpC, ← hsp_eq]
            exact ih _ hrest
        · rw [ite_neg hbit, ite_neg hbit]
          exact ih acc hrest
    unfold evalP4OneDir40 evalP4OneDir
    simp only [forceListHead_eq]
    exact hgo (nb_list u.val) 0 (fun x hx => ⟨hnbu.2.1 x hx, (hnbu.2.2 x (hnbu.2.1 x hx)).mp hx⟩)
  unfold evalP4Edge40 evalP4Edge
  simp only [forceNatList_eq, forcePair_eq, forceFwList_eq]
  have h1 := hdir false false a1 a2 (pA_rev e) rfl hsp.2.2.1 (fun s2 hs2 => by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.1 s2 hs2]; rfl)
  have h2 := hdir false true a2 a1 (pA_fwd e) rfl hsp.2.1 (fun s2 hs2 => by
    rw [hsp.2.2.2.2.2.2.2.2.2.1 s2 hs2]; rfl)
  have h3 := hdir true false a1 a2 (pA_rev e) rfl hsp.2.2.1 (fun s2 hs2 => by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.1 s2 hs2]; rfl)
  have h4 := hdir true true a2 a1 (pA_fwd e) rfl hsp.2.1 (fun s2 hs2 => by
    rw [hsp.2.2.2.2.2.2.2.2.2.1 s2 hs2]; rfl)
  exact Prod.ext (by dsimp only [a1, a2] at h1 h2; rw [h1, h2])
                 (by dsimp only [a1, a2] at h3 h4; rw [h3, h4])

lemma evalP4List40_spec :
    ∀ (es : List ℕ) (ab ar : ℕ),
      evalP4List40 es (ab, ar) =
        (ab + (es.map (fun e => (evalP4Edge40 e).1)).sum,
         ar + (es.map (fun e => (evalP4Edge40 e).2)).sum)
  | [], ab, ar => by simp [evalP4List40]
  | e :: es, ab, ar => by
    simp only [evalP4List40, forceNat_eq, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalP4List40_spec es]
    apply Prod.ext <;> dsimp only <;> ring


lemma listNodup_iff : ∀ (xs : List ℕ), listNodup xs = true ↔ xs.Nodup
  | [] => by simp [listNodup]
  | x :: xs => by
    simp only [listNodup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.nodup_cons, listNodup_iff xs]
    constructor
    · rintro ⟨hall, hnd⟩
      refine ⟨fun hmem => ?_, hnd⟩
      have h := hall x hmem
      have ht : Nat.beq x x = true := (nat_beq_iff x x).mpr rfl
      rw [ht] at h; simp at h
    · rintro ⟨hnmem, hnd⟩
      refine ⟨fun y hy => ?_, hnd⟩
      cases hb : Nat.beq x y
      · rfl
      · exact absurd ((nat_beq_iff x y).mp hb ▸ hy) hnmem

def diagExp (i j : ℕ) : ℕ :=
  if i = j then 1
  else if (i ≤ 5 ∧ 6 ≤ j ∧ j ≤ 11 ∧ j ≠ i + 6) ∨ (6 ≤ i ∧ i ≤ 11 ∧ j ≤ 5 ∧ i ≠ j + 6) then 1
  else 0

private lemma checkDiagMatrixRow_spec (i xi : ℕ) (hxi : xi < 192) :
    ∀ (j0 : ℕ) (xs : List ℕ), (∀ x ∈ xs, x < 192) →
      checkDiagMatrixRow i xi j0 xs = true →
      ∀ k (hk : k < xs.length), C_blue xi xs[k] = diagExp i (j0 + k)
  | _, [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | j0, xj :: rest, hbnd, hchk, k, hk => by
    have hxj : xj < 192 := hbnd xj (by simp)
    unfold checkDiagMatrixRow at hchk
    simp only [Bool.and_eq_true, nat_beq_iff] at hchk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have h1 := hchk.1
      rw [getBit4F_eq_getBit4 _ _ _ _ xj hxj, (mask4_spec xi xj hxi hxj).1] at h1
      rw [h1]; unfold diagExp
      by_cases hij : i = j0
      · simp [hij]
      · simp only [hij, ite_false]
        have hcond_iff :
            ((Nat.ble i 5 && Nat.ble 6 j0 && Nat.ble j0 11 && !Nat.beq j0 (Nat.add i 6)) ||
             (Nat.ble 6 i && Nat.ble i 11 && Nat.ble j0 5 && !Nat.beq i (Nat.add j0 6))) = true ↔
            ((i ≤ 5 ∧ 6 ≤ j0 ∧ j0 ≤ 11 ∧ j0 ≠ i + 6) ∨ (6 ≤ i ∧ i ≤ 11 ∧ j0 ≤ 5 ∧ i ≠ j0 + 6)) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff, nat_add_eq]
          have hne : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := fun a b => by
            cases h : Nat.beq a b
            · exact ⟨fun _ heq => by rw [heq, (nat_beq_iff b b).mpr rfl] at h; simp at h, fun _ => rfl⟩
            · exact ⟨fun h' => by simp at h', fun hne => absurd ((nat_beq_iff a b).mp h) hne⟩
          rw [hne, hne]; tauto
        by_cases hc : (i ≤ 5 ∧ 6 ≤ j0 ∧ j0 ≤ 11 ∧ j0 ≠ i + 6) ∨ (6 ≤ i ∧ i ≤ 11 ∧ j0 ≤ 5 ∧ i ≠ j0 + 6)
        · rw [ite_pos hc, ite_pos (hcond_iff.mpr hc)]
        · have hcf : ((Nat.ble i 5 && Nat.ble 6 j0 && Nat.ble j0 11 && !Nat.beq j0 (Nat.add i 6)) ||
              (Nat.ble 6 i && Nat.ble i 11 && Nat.ble j0 5 && !Nat.beq i (Nat.add j0 6))) = false := by
            cases h : ((Nat.ble i 5 && Nat.ble 6 j0 && Nat.ble j0 11 && !Nat.beq j0 (Nat.add i 6)) ||
              (Nat.ble 6 i && Nat.ble i 11 && Nat.ble j0 5 && !Nat.beq i (Nat.add j0 6))) with
            | false => rfl
            | true => exact absurd (hcond_iff.mp h) hc
          rw [ite_neg hc, hcf]; rfl
    | succ k' =>
      have hih := checkDiagMatrixRow_spec i xi hxi (Nat.add j0 1) rest (fun x hx => hbnd x (by simp [hx])) hchk.2 k' (by simpa using hk)
      simpa [show Nat.add j0 1 + k' = j0 + (k' + 1) by change j0 + 1 + k' = _; omega] using hih

private lemma checkDiagMatrix_spec (ord : List ℕ) (hbnd : ∀ x ∈ ord, x < 192) :
    ∀ (i0 : ℕ) (xs : List ℕ), (∀ x ∈ xs, x < 192) →
      checkDiagMatrix ord i0 xs = true →
      ∀ p (hp : p < xs.length), ∀ q (hq : q < ord.length), C_blue xs[p] ord[q] = diagExp (i0 + p) q
  | _, [], _, _, _, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | i0, xi :: rest, hxs, hchk, p, hp, q, hq => by
    unfold checkDiagMatrix at hchk
    rw [Bool.and_eq_true] at hchk
    cases p with
    | zero =>
      simpa using checkDiagMatrixRow_spec i0 xi (hxs xi (by simp)) 0 ord hbnd hchk.1 q hq
    | succ p' =>
      have hih := checkDiagMatrix_spec ord hbnd (Nat.add i0 1) rest (fun x hx => hxs x (by simp [hx])) hchk.2 p' (by simpa using hp) q hq
      simpa [show Nat.add i0 1 + p' = i0 + (p' + 1) by change i0 + 1 + p' = _; omega] using hih

private lemma checkDiagOrders_spec_go :
    ∀ k ≤ 192, checkDiagOrders k = true →
      ∀ a < 192, 192 - k ≤ a →
        C_blue a a = 1 ∧ (diagOrder a).length = 13 ∧ (nb_list a).length = 13 ∧
        (diagOrder a).Nodup ∧
        (∀ x ∈ diagOrder a, x < 192 ∧ isFrac a x = true) ∧
        (∀ p (hp : p < (diagOrder a).length), ∀ q (hq : q < (diagOrder a).length),
          C_blue (diagOrder a)[p] (diagOrder a)[q] = diagExp p q)
  | 0, _, _, a, ha, hge => by omega
  | k + 1, hle, hchk, a, ha, hge => by
    unfold checkDiagOrders at hchk
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    rw [h192] at hchk
    simp only [Bool.and_eq_true, nat_beq_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hcaa, hlen1⟩, hlen2⟩, hnd⟩, hall⟩, hmat⟩, hrest⟩
    by_cases haeq : a = 192 - (k + 1)
    · subst haeq
      have hmem : ∀ x ∈ diagOrder (192 - (k + 1)), x < 192 ∧ isFrac (192 - (k + 1)) x = true := by
        intro x hx
        have h := List.all_eq_true.mp hall x hx
        simp only [Bool.and_eq_true, nat_ble_iff, nat_add_eq] at h
        have hx192 : x < 192 := by omega
        exact ⟨hx192, by rw [← isFrac_bit_pow2 _ x hx192]; exact h.2⟩
      exact ⟨hcaa, hlen1, hlen2, (listNodup_iff _).mp hnd, hmem,
        fun p hp q hq => by simpa using checkDiagMatrix_spec _ (fun x hx => (hmem x hx).1) 0 _ (fun x hx => (hmem x hx).1) hmat p hp q hq⟩
    · exact checkDiagOrders_spec_go k (by omega) hrest a ha (by omega)

lemma diagCellVal_eq (v : Fin 13 → ℕ) :
    diagCellVal (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) =
    (∑ i : Fin 13, diagExp i.val i.val * (v i * v i)) +
    2 * ∑ i : Fin 13, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      diagExp i.val j.val * (v i * v j) := by
  unfold diagCellVal
  simp only [nat_add_eq, nat_mul_eq, nat_sub_eq]
  have hab_le : v 0 * v 6 + v 1 * v 7 + (v 2 * v 8 + v 3 * v 9 + (v 4 * v 10 + v 5 * v 11)) ≤
      (v 0 + v 1 + (v 2 + v 3) + (v 4 + v 5)) * (v 6 + v 7 + (v 8 + v 9) + (v 10 + v 11)) := by
    have : (v 0 + v 1 + (v 2 + v 3) + (v 4 + v 5)) * (v 6 + v 7 + (v 8 + v 9) + (v 10 + v 11)) =
        (v 0 * v 6 + v 1 * v 7 + (v 2 * v 8 + v 3 * v 9 + (v 4 * v 10 + v 5 * v 11))) +
        (v 0 * (v 7 + v 8 + v 9 + v 10 + v 11) + v 1 * (v 6 + v 8 + v 9 + v 10 + v 11) +
         v 2 * (v 6 + v 7 + v 9 + v 10 + v 11) + v 3 * (v 6 + v 7 + v 8 + v 10 + v 11) +
         v 4 * (v 6 + v 7 + v 8 + v 9 + v 11) + v 5 * (v 6 + v 7 + v 8 + v 9 + v 10)) := by ring
    omega
  zify [hab_le]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter, diagExp]
  norm_num
  ring

private lemma diag20_spec (s uOff : ℕ) (wL wH : List ℕ) (hL : wL.length = 10) (hH : wH.length = 10)
    (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 z : ℕ) :
    diag20 s uOff wL wH x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 z =
      ∑ u ∈ Finset.range 20,
        if uOff + u < s then 0
        else (if uOff + u = s then 1 else 2) * (wL ++ wH)[u]! *
          diagCellVal ((x0 / S40_71 ^ u) % B71) ((x1 / S40_71 ^ u) % B71) ((x2 / S40_71 ^ u) % B71)
                      ((x3 / S40_71 ^ u) % B71) ((x4 / S40_71 ^ u) % B71) ((x5 / S40_71 ^ u) % B71)
                      ((y0 / S40_71 ^ u) % B71) ((y1 / S40_71 ^ u) % B71) ((y2 / S40_71 ^ u) % B71)
                      ((y3 / S40_71 ^ u) % B71) ((y4 / S40_71 ^ u) % B71) ((y5 / S40_71 ^ u) % B71)
                      ((z / S40_71 ^ u) % B71) := by
  let cell (u w a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c : ℕ) : ℕ :=
    if u < s then 0
    else (if u = s then 1 else 2) * w *
      diagCellVal (a0 % B71) (a1 % B71) (a2 % B71) (a3 % B71) (a4 % B71) (a5 % B71)
                  (b0 % B71) (b1 % B71) (b2 % B71) (b3 % B71) (b4 % B71) (b5 % B71) (c % B71)
  have hslot : ∀ (u w a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c : ℕ),
      diagSlot s u w a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c =
      cell u w a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c := by
    intro u w a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c
    unfold diagSlot cell
    simp only [forceNat_eq, nat_ble_iff, nat_add_eq, nat_beq_iff, nat_mul_eq, land_M71_eq]
    split_ifs <;> omega
  have h2 : ∀ (u w0 w1 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c : ℕ),
      diag2 s u w0 w1 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c =
      cell u w0 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c +
      cell (u + 1) w1 (a0 / S40_71) (a1 / S40_71) (a2 / S40_71) (a3 / S40_71) (a4 / S40_71) (a5 / S40_71)
                      (b0 / S40_71) (b1 / S40_71) (b2 / S40_71) (b3 / S40_71) (b4 / S40_71) (b5 / S40_71) (c / S40_71) := by
    intro u w0 w1 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c
    unfold diag2
    simp only [nat_ble_iff, nat_add_eq, shr_2840_eq, hslot]
    split_ifs with hlt
    · simp only [cell]; rw [ite_pos (by omega), ite_pos (by omega)]
    · rfl
  have h3 : ∀ (u w0 w1 w2 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c : ℕ),
      diag3 s u w0 w1 w2 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c =
      cell u w0 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c +
      cell (u + 1) w1 (a0 / S40_71) (a1 / S40_71) (a2 / S40_71) (a3 / S40_71) (a4 / S40_71) (a5 / S40_71)
                      (b0 / S40_71) (b1 / S40_71) (b2 / S40_71) (b3 / S40_71) (b4 / S40_71) (b5 / S40_71) (c / S40_71) +
      cell (u + 2) w2 (a0 / S40_71 ^ 2) (a1 / S40_71 ^ 2) (a2 / S40_71 ^ 2) (a3 / S40_71 ^ 2) (a4 / S40_71 ^ 2) (a5 / S40_71 ^ 2)
                      (b0 / S40_71 ^ 2) (b1 / S40_71 ^ 2) (b2 / S40_71 ^ 2) (b3 / S40_71 ^ 2) (b4 / S40_71 ^ 2) (b5 / S40_71 ^ 2) (c / S40_71 ^ 2) := by
    intro u w0 w1 w2 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c
    unfold diag3
    simp only [nat_ble_iff, nat_add_eq, land_M80_71_eq, shr_5680_eq, S80_71_s_eq, h2, hslot]
    have hm0 : ∀ v : ℕ, (v % S40_71 ^ 2) % B71 = v % B71 := fun v => by simpa using slot_mod B71_dvd_S40_71 (X := v) (a := 2) (u := 0) (by omega)
    have hm1 : ∀ v : ℕ, ((v % S40_71 ^ 2) / S40_71) % B71 = (v / S40_71) % B71 := fun v => by simpa using slot_mod B71_dvd_S40_71 (X := v) (a := 2) (u := 1) (by omega)
    split_ifs with h3lt h2lt
    · simp only [cell]; rw [ite_pos (show u < s by omega), ite_pos (show u + 1 < s by omega), ite_pos (show u + 2 < s by omega)]
    · simp only [cell]; rw [ite_pos (show u < s by omega), ite_pos (show u + 1 < s by omega)]
    · simp only [cell, hm0, hm1]
  have h5 : ∀ (u w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c : ℕ),
      diag5 s u w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c =
      cell u w0 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c +
      cell (u + 1) w1 (a0 / S40_71) (a1 / S40_71) (a2 / S40_71) (a3 / S40_71) (a4 / S40_71) (a5 / S40_71)
                      (b0 / S40_71) (b1 / S40_71) (b2 / S40_71) (b3 / S40_71) (b4 / S40_71) (b5 / S40_71) (c / S40_71) +
      cell (u + 2) w2 (a0 / S40_71 ^ 2) (a1 / S40_71 ^ 2) (a2 / S40_71 ^ 2) (a3 / S40_71 ^ 2) (a4 / S40_71 ^ 2) (a5 / S40_71 ^ 2)
                      (b0 / S40_71 ^ 2) (b1 / S40_71 ^ 2) (b2 / S40_71 ^ 2) (b3 / S40_71 ^ 2) (b4 / S40_71 ^ 2) (b5 / S40_71 ^ 2) (c / S40_71 ^ 2) +
      cell (u + 3) w3 (a0 / S40_71 ^ 3) (a1 / S40_71 ^ 3) (a2 / S40_71 ^ 3) (a3 / S40_71 ^ 3) (a4 / S40_71 ^ 3) (a5 / S40_71 ^ 3)
                      (b0 / S40_71 ^ 3) (b1 / S40_71 ^ 3) (b2 / S40_71 ^ 3) (b3 / S40_71 ^ 3) (b4 / S40_71 ^ 3) (b5 / S40_71 ^ 3) (c / S40_71 ^ 3) +
      cell (u + 4) w4 (a0 / S40_71 ^ 4) (a1 / S40_71 ^ 4) (a2 / S40_71 ^ 4) (a3 / S40_71 ^ 4) (a4 / S40_71 ^ 4) (a5 / S40_71 ^ 4)
                      (b0 / S40_71 ^ 4) (b1 / S40_71 ^ 4) (b2 / S40_71 ^ 4) (b3 / S40_71 ^ 4) (b4 / S40_71 ^ 4) (b5 / S40_71 ^ 4) (c / S40_71 ^ 4) := by
    intro u w0 w1 w2 w3 w4 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c
    unfold diag5
    simp only [nat_ble_iff, nat_add_eq, land_M120_71_eq, shr_8520_eq, S120_71_eq, h3, h2]
    have hm0 : ∀ v : ℕ, (v % S40_71 ^ 3) % B71 = v % B71 := fun v => by simpa using slot_mod B71_dvd_S40_71 (X := v) (a := 3) (u := 0) (by omega)
    have hm1 : ∀ v : ℕ, ((v % S40_71 ^ 3) / S40_71) % B71 = (v / S40_71) % B71 := fun v => by simpa using slot_mod B71_dvd_S40_71 (X := v) (a := 3) (u := 1) (by omega)
    have hm2 : ∀ v : ℕ, ((v % S40_71 ^ 3) / S40_71 ^ 2) % B71 = (v / S40_71 ^ 2) % B71 := fun v => slot_mod B71_dvd_S40_71 (X := v) (a := 3) (u := 2) (by omega)
    have hd1 : ∀ v : ℕ, ((v / S40_71 ^ 3) / S40_71) % B71 = (v / S40_71 ^ 4) % B71 := fun v => by simpa using slot_div (S := S40_71) (B := B71) (X := v) (a := 3) (u := 1)
    split_ifs with h5lt h3lt
    · simp only [cell]
      rw [ite_pos (show u < s by omega), ite_pos (show u + 1 < s by omega), ite_pos (show u + 2 < s by omega),
          ite_pos (show u + 3 < s by omega), ite_pos (show u + 4 < s by omega)]
    · simp only [cell, hd1, show u + 3 + 1 = u + 4 by omega]
      rw [ite_pos (show u < s by omega), ite_pos (show u + 1 < s by omega), ite_pos (show u + 2 < s by omega)]; ring
    · simp only [cell, hm0, hm1, hm2, hd1, show u + 3 + 1 = u + 4 by omega]; ring
  have h10 : ∀ (u : ℕ) (ws : List ℕ) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c : ℕ), ws.length = 10 →
      diag10 s u ws a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c =
      ∑ i ∈ Finset.range 10,
        cell (u + i) ws[i]! (a0 / S40_71 ^ i) (a1 / S40_71 ^ i) (a2 / S40_71 ^ i) (a3 / S40_71 ^ i) (a4 / S40_71 ^ i) (a5 / S40_71 ^ i)
                            (b0 / S40_71 ^ i) (b1 / S40_71 ^ i) (b2 / S40_71 ^ i) (b3 / S40_71 ^ i) (b4 / S40_71 ^ i) (b5 / S40_71 ^ i) (c / S40_71 ^ i) := by
    intro u ws a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c hws
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (exfalso; simp at hws; done)
    unfold diag10
    simp only [nat_ble_iff, nat_add_eq, land_M200_71_eq, shr_14200_eq, S200_71_eq, h5]
    have hm : ∀ (v i : ℕ), i < 5 → ((v % S40_71 ^ 5) / S40_71 ^ i) % B71 = (v / S40_71 ^ i) % B71 :=
      fun v i hi => slot_mod B71_dvd_S40_71 hi
    have hd : ∀ (v i : ℕ), ((v / S40_71 ^ 5) / S40_71 ^ i) % B71 = (v / S40_71 ^ (5 + i)) % B71 :=
      fun v i => slot_div
    have hm0 := fun v => by simpa using hm v 0 (by omega)
    have hm1 := fun v => by simpa using hm v 1 (by omega)
    have hm2 := fun v => hm v 2 (by omega)
    have hm3 := fun v => hm v 3 (by omega)
    have hm4 := fun v => hm v 4 (by omega)
    have hd1 := fun v => by simpa using hd v 1
    have hd2 := fun v => by simpa using hd v 2
    have hd3 := fun v => by simpa using hd v 3
    have hd4 := fun v => by simpa using hd v 4
    split_ifs with h10lt h5lt
    · symm; apply Finset.sum_eq_zero; intro i hi
      have hi' := Finset.mem_range.mp hi; simp only [cell]; rw [ite_pos (by omega)]
    · repeat rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero]
      simp only [cell, pow_zero, Nat.div_one, pow_one, List.getElem!_cons_zero, List.getElem!_cons_succ,
        hd1, hd2, hd3, hd4, Nat.add_zero, zero_add, show u + 5 + 1 = u + 6 by omega,
        show u + 5 + 2 = u + 7 by omega, show u + 5 + 3 = u + 8 by omega, show u + 5 + 4 = u + 9 by omega]
      rw [ite_pos (show u < s by omega), ite_pos (show u + 1 < s by omega), ite_pos (show u + 2 < s by omega),
          ite_pos (show u + 3 < s by omega), ite_pos (show u + 4 < s by omega)]; ring
    · repeat rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero]
      simp only [cell, pow_zero, Nat.div_one, pow_one, List.getElem!_cons_zero, List.getElem!_cons_succ,
        hm0, hm1, hm2, hm3, hm4, hd1, hd2, hd3, hd4, Nat.add_zero, zero_add,
        show u + 5 + 1 = u + 6 by omega, show u + 5 + 2 = u + 7 by omega,
        show u + 5 + 3 = u + 8 by omega, show u + 5 + 4 = u + 9 by omega]; ring
  unfold diag20
  simp only [nat_ble_iff, nat_add_eq, land_M400_71_eq, shr_28400_eq, S400_71_eq,
    h10 uOff wL _ _ _ _ _ _ _ _ _ _ _ _ _ hL, h10 (uOff + 10) wH _ _ _ _ _ _ _ _ _ _ _ _ _ hH]
  rw [show (20 : ℕ) = 10 + 10 by rfl, Finset.sum_range_add]
  have hlo : (if uOff + 10 ≤ s then 0 else ∑ i ∈ Finset.range 10,
      cell (uOff + i) wL[i]! ((x0 % S40_71 ^ 10) / S40_71 ^ i) ((x1 % S40_71 ^ 10) / S40_71 ^ i)
        ((x2 % S40_71 ^ 10) / S40_71 ^ i) ((x3 % S40_71 ^ 10) / S40_71 ^ i) ((x4 % S40_71 ^ 10) / S40_71 ^ i)
        ((x5 % S40_71 ^ 10) / S40_71 ^ i) ((y0 % S40_71 ^ 10) / S40_71 ^ i) ((y1 % S40_71 ^ 10) / S40_71 ^ i)
        ((y2 % S40_71 ^ 10) / S40_71 ^ i) ((y3 % S40_71 ^ 10) / S40_71 ^ i) ((y4 % S40_71 ^ 10) / S40_71 ^ i)
        ((y5 % S40_71 ^ 10) / S40_71 ^ i) ((z % S40_71 ^ 10) / S40_71 ^ i)) =
      ∑ i ∈ Finset.range 10,
        cell (uOff + i) (wL ++ wH)[i]! (x0 / S40_71 ^ i) (x1 / S40_71 ^ i) (x2 / S40_71 ^ i) (x3 / S40_71 ^ i)
          (x4 / S40_71 ^ i) (x5 / S40_71 ^ i) (y0 / S40_71 ^ i) (y1 / S40_71 ^ i) (y2 / S40_71 ^ i)
          (y3 / S40_71 ^ i) (y4 / S40_71 ^ i) (y5 / S40_71 ^ i) (z / S40_71 ^ i) := by
    split_ifs with hlt
    · symm; apply Finset.sum_eq_zero; intro i hi
      have hi' := Finset.mem_range.mp hi; simp only [cell]; rw [ite_pos (by omega)]
    · apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      have hw : (wL ++ wH)[i]! = wL[i]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      simp only [cell, hw, slot_mod B71_dvd_S40_71 hi']
  have hhi : ∑ i ∈ Finset.range 10,
      cell (uOff + 10 + i) wH[i]! ((x0 / S40_71 ^ 10) / S40_71 ^ i) ((x1 / S40_71 ^ 10) / S40_71 ^ i)
        ((x2 / S40_71 ^ 10) / S40_71 ^ i) ((x3 / S40_71 ^ 10) / S40_71 ^ i) ((x4 / S40_71 ^ 10) / S40_71 ^ i)
        ((x5 / S40_71 ^ 10) / S40_71 ^ i) ((y0 / S40_71 ^ 10) / S40_71 ^ i) ((y1 / S40_71 ^ 10) / S40_71 ^ i)
        ((y2 / S40_71 ^ 10) / S40_71 ^ i) ((y3 / S40_71 ^ 10) / S40_71 ^ i) ((y4 / S40_71 ^ 10) / S40_71 ^ i)
        ((y5 / S40_71 ^ 10) / S40_71 ^ i) ((z / S40_71 ^ 10) / S40_71 ^ i) =
      ∑ i ∈ Finset.range 10,
        cell (uOff + (10 + i)) (wL ++ wH)[10 + i]! (x0 / S40_71 ^ (10 + i)) (x1 / S40_71 ^ (10 + i))
          (x2 / S40_71 ^ (10 + i)) (x3 / S40_71 ^ (10 + i)) (x4 / S40_71 ^ (10 + i)) (x5 / S40_71 ^ (10 + i))
          (y0 / S40_71 ^ (10 + i)) (y1 / S40_71 ^ (10 + i)) (y2 / S40_71 ^ (10 + i)) (y3 / S40_71 ^ (10 + i))
          (y4 / S40_71 ^ (10 + i)) (y5 / S40_71 ^ (10 + i)) (z / S40_71 ^ (10 + i)) := by
    apply Finset.sum_congr rfl; intro i hi
    have hw : (wL ++ wH)[10 + i]! = wH[i]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show 10 + i - wL.length = i by omega, ← List.getElem!_eq_getElem?_getD]
    simp only [cell, hw, slot_div, show uOff + 10 + i = uOff + (10 + i) by omega]
  rw [hlo, hhi]

private lemma sum_fin40_symm (G : Fin 40 → Fin 40 → ℕ) (hsym : ∀ s u, G s u = G u s) :
    (∑ s : Fin 40, ∑ u : Fin 40, if u < s then 0 else (if u = s then 1 else 2) * G s u) =
    ∑ s : Fin 40, ∑ u : Fin 40, G s u := by
  have hlow_eq : ∑ s : Fin 40, ∑ u : Fin 40, (if u < s then G s u else 0) =
      ∑ s : Fin 40, ∑ u : Fin 40, (if s < u then G s u else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro s _
    split_ifs
    · exact hsym s u
    · rfl
  have hdecomp : ∑ s : Fin 40, ∑ u : Fin 40, G s u =
      (∑ s : Fin 40, ∑ u : Fin 40, if u < s then G s u else 0) +
      (∑ s : Fin 40, ∑ u : Fin 40, if u = s then G s u else 0) +
      (∑ s : Fin 40, ∑ u : Fin 40, if s < u then G s u else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
    rcases lt_trichotomy u s with h | rfl | h
    · have h1 : ¬(u = s) := ne_of_lt h; have h2 : ¬(s < u) := not_lt.mpr (le_of_lt h)
      simp [h, h1, h2]
    · simp
    · have h1 : ¬(u < s) := not_lt.mpr (le_of_lt h); have h2 : ¬(u = s) := ne_of_gt h
      simp [h, h1, h2]
  rw [hdecomp, hlow_eq]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
  rcases lt_trichotomy u s with h | rfl | h
  · have h1 : ¬(u = s) := ne_of_lt h; have h2 : ¬(s < u) := not_lt.mpr (le_of_lt h)
    simp [h, h1, h2]
  · simp
  · have h1 : ¬(u < s) := not_lt.mpr (le_of_lt h); have h2 : ¬(u = s) := ne_of_gt h
    simp [h, h1, h2]; ring

theorem evalDiagNodeInl_eq (a : Fin 192) :
    evalDiagNodeInl a.val = evalDiagNodeById a.val := by
  have hord := checkDiagOrders_spec_go 192 le_rfl thm_checkDiagOrders a.val a.isLt (Nat.zero_le _)
  rcases hord with ⟨hcaa, hlen13, hnb13, hnd, hmem, hmat⟩
  have hnb := nb_list_spec a.val a.isLt
  have hmem_iff : ∀ b : Fin 192, b.val ∈ diagOrder a.val ↔ isFrac a.val b.val = true := by
    have hsub : (diagOrder a.val).toFinset ⊆ (nb_list a.val).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact (hnb.2.2 x (hmem x hx).1).mpr (hmem x hx).2
    have hcard : (diagOrder a.val).toFinset.card = (nb_list a.val).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (hnb.1.nodup), hlen13, hnb13]
    have heq : (diagOrder a.val).toFinset = (nb_list a.val).toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro b
    have := Finset.ext_iff.mp heq b.val
    simp only [List.mem_toFinset] at this
    rw [this, hnb.2.2 b.val b.isLt]
  rcases hord_eq : diagOrder a.val with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | ⟨n8, _ | ⟨n9, _ | ⟨n10, _ | ⟨n11, _ | ⟨n12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; rw [hord_eq] at hlen13; simp at hlen13; done)
  let bOf (i : Fin 13) : Fin 192 := ⟨(diagOrder a.val)[i.val]'(by omega), (hmem _ (List.getElem_mem (by omega))).1⟩
  have hbOf_frac : ∀ i : Fin 13, isFrac a.val (bOf i).val = true := fun i =>
    (hmem _ (List.getElem_mem (by omega))).2
  have hbOf_frac_rev : ∀ i : Fin 13, isFrac (bOf i).val a.val = true := fun i => by
    rw [← (macro_graph_props a.val (bOf i).val a.isLt (bOf i).isLt).2.1]; exact hbOf_frac i
  have hbOf_inj : Function.Injective bOf := by
    intro i j hij
    have hval : (diagOrder a.val)[i.val]'(by omega) = (diagOrder a.val)[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hsum_ord : ∀ (f : Fin 192 → ℕ), (∀ b : Fin 192, isFrac a.val b.val = false → f b = 0) →
      ∑ i : Fin 13, f (bOf i) = ∑ b : Fin 192, f b := by
    intro f hzero
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin 192 => isFrac a.val b.val = true)]
    have hz : ∑ b ∈ Finset.univ.filter (fun b : Fin 192 => ¬isFrac a.val b.val = true), f b = 0 :=
      Finset.sum_eq_zero fun b hb => hzero b (Bool.eq_false_iff.mpr (Finset.mem_filter.mp hb).2)
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun i _ => bOf i)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbOf_frac i⟩)
      (fun i _ j _ h => hbOf_inj h)
      (fun b hb => by
        have hmb : b.val ∈ diagOrder a.val := (hmem_iff b).mpr (Finset.mem_filter.mp hb).2
        rcases List.getElem_of_mem hmb with ⟨idx, hidx, hval⟩
        exact ⟨⟨idx, by omega⟩, Finset.mem_univ _, Fin.ext hval⟩)
      (fun _ _ => rfl)
  have hwa := (W_q_spec a.val a.isLt).1
  have hB71 : 40 * (D_DEN * (100000 * D_DEN)) < B71 := by rw [B71_eq]; exact b71_cap_single
  let pA (i : Fin 13) : List ℕ := pADir a.val (bOf i).val
  let pC (i : Fin 13) : List ℕ := pCDir (bOf i).val a.val
  let A (i : Fin 13) (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a (bOf i) ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C (i : Fin 13) (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a (bOf i) ⟨t, ht⟩ * Fb89a (bOf i) a ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  have hBmat : ∀ (i : Fin 13) (s u : Fin 40),
      ∑ t ∈ Finset.range 40, A i s.val t * C i u.val t = bMatSum w89a Fb89a a (bOf i) a s u := by
    intro i s u; unfold bMatSum
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro t _
    simp only [A, C, s.isLt, u.isLt, t.isLt, dite_true]; ring
  have hslot_half : ∀ (i : Fin 13) (s : Fin 40) (u : ℕ) (hu : u < 20),
      ((((pA i)[s.val]! * (group20_40 (pC i)).1) / S39_71) / S40_71 ^ u) % B71 =
        bMatSum w89a Fb89a a (bOf i) a s ⟨u, by omega⟩ ∧
      ((((pA i)[s.val]! * (group20_40 (pC i)).2) / S39_71) / S40_71 ^ u) % B71 =
        bMatSum w89a Fb89a a (bOf i) a s ⟨20 + u, by omega⟩ := by
    intro i s u hu
    have hAi := directed_tables_spec a (bOf i) (hbOf_frac i)
    have hCi := directed_tables_spec (bOf i) a (hbOf_frac_rev i)
    have hgi := group20_40_spec (C i) (pC i) hCi.2.1 (fun v hv => by
      rw [hCi.2.2.2.2.1 v hv]; unfold polyEval; apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj; simp [C, hv, show 39 - j < 40 by omega])
    have hpAs : (pA i)[s.val]! = polyEval B71 40 (A i s.val) := by
      rw [hAi.2.2.2.1 s.val s.isLt]; unfold polyEval; apply Finset.sum_congr rfl; intro t ht
      simp [A, s.isLt, Finset.mem_range.mp ht]
    have h1 := kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71
      (A i s.val) (fun v t => C i v t)
      (fun t ht => by simp [A, s.isLt, ht, Fb89a_le_D])
      (fun v hv t ht => by simp [C, show v < 40 by omega, ht]; exact Nat.mul_le_mul ((W_q_spec (bOf i).val (bOf i).isLt).2.2 t ht) (Fb89a_le_D (bOf i) a ⟨t, ht⟩ ⟨v, by omega⟩))
      u hu
    have h2 := kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71
      (A i s.val) (fun v t => C i (20 + v) t)
      (fun t ht => by simp [A, s.isLt, ht, Fb89a_le_D])
      (fun v hv t ht => by simp [C, show 20 + v < 40 by omega, ht]; exact Nat.mul_le_mul ((W_q_spec (bOf i).val (bOf i).isLt).2.2 t ht) (Fb89a_le_D (bOf i) a ⟨t, ht⟩ ⟨20 + v, by omega⟩))
      u hu
    refine ⟨?_, ?_⟩
    · rw [hpAs, hgi.1, S39_71_eq, S40_71_eq, h1, hBmat i s ⟨u, by omega⟩]
    · rw [hpAs, hgi.2, S39_71_eq, S40_71_eq, h2, hBmat i s ⟨20 + u, by omega⟩]
  set wa := W_q a.val
  set wL := wa.take 20; set wH := wa.drop 20
  set w0 := wL.take 10; set w1 := wL.drop 10
  set w2 := wH.take 10; set w3 := wH.drop 10
  have hw0 : w0.length = 10 := by simp [w0, wL, wa, hwa]
  have hw1 : w1.length = 10 := by simp [w1, wL, wa, hwa]
  have hw2 : w2.length = 10 := by simp [w2, wH, wa, hwa]
  have hw3 : w3.length = 10 := by simp [w3, wH, wa, hwa]
  have hwL_app : w0 ++ w1 = wL := List.take_append_drop 10 wL
  have hwH_app : w2 ++ w3 = wH := List.take_append_drop 10 wH
  let gCell (s u : Fin 40) : ℕ :=
    diagCellVal (bMatSum w89a Fb89a a (bOf 0) a s u) (bMatSum w89a Fb89a a (bOf 1) a s u)
      (bMatSum w89a Fb89a a (bOf 2) a s u) (bMatSum w89a Fb89a a (bOf 3) a s u)
      (bMatSum w89a Fb89a a (bOf 4) a s u) (bMatSum w89a Fb89a a (bOf 5) a s u)
      (bMatSum w89a Fb89a a (bOf 6) a s u) (bMatSum w89a Fb89a a (bOf 7) a s u)
      (bMatSum w89a Fb89a a (bOf 8) a s u) (bMatSum w89a Fb89a a (bOf 9) a s u)
      (bMatSum w89a Fb89a a (bOf 10) a s u) (bMatSum w89a Fb89a a (bOf 11) a s u)
      (bMatSum w89a Fb89a a (bOf 12) a s u)
  have hrow_eq : ∀ s : Fin 40,
      (if Nat.ble 20 s.val then 0 else
        diagHalfInl s.val 0 w0 w1
          (pA 0)[s.val]! (pA 1)[s.val]! (pA 2)[s.val]! (pA 3)[s.val]! (pA 4)[s.val]! (pA 5)[s.val]!
          (pA 6)[s.val]! (pA 7)[s.val]! (pA 8)[s.val]! (pA 9)[s.val]! (pA 10)[s.val]! (pA 11)[s.val]! (pA 12)[s.val]!
          (group20_40 (pC 0)).1 (group20_40 (pC 1)).1 (group20_40 (pC 2)).1 (group20_40 (pC 3)).1
          (group20_40 (pC 4)).1 (group20_40 (pC 5)).1 (group20_40 (pC 6)).1 (group20_40 (pC 7)).1
          (group20_40 (pC 8)).1 (group20_40 (pC 9)).1 (group20_40 (pC 10)).1 (group20_40 (pC 11)).1 (group20_40 (pC 12)).1) +
      diagHalfInl s.val 20 w2 w3
        (pA 0)[s.val]! (pA 1)[s.val]! (pA 2)[s.val]! (pA 3)[s.val]! (pA 4)[s.val]! (pA 5)[s.val]!
        (pA 6)[s.val]! (pA 7)[s.val]! (pA 8)[s.val]! (pA 9)[s.val]! (pA 10)[s.val]! (pA 11)[s.val]! (pA 12)[s.val]!
        (group20_40 (pC 0)).2 (group20_40 (pC 1)).2 (group20_40 (pC 2)).2 (group20_40 (pC 3)).2
        (group20_40 (pC 4)).2 (group20_40 (pC 5)).2 (group20_40 (pC 6)).2 (group20_40 (pC 7)).2
        (group20_40 (pC 8)).2 (group20_40 (pC 9)).2 (group20_40 (pC 10)).2 (group20_40 (pC 11)).2 (group20_40 (pC 12)).2 =
      ∑ u : Fin 40, if u < s then 0 else (if u = s then 1 else 2) * w89a a u * gCell s u := by
    intro s
    unfold diagHalfInl
    simp only [forceNat_eq, nat_mul_eq, shr_2769_eq, nat_ble_iff,
      diag20_spec s.val 0 w0 w1 hw0 hw1, diag20_spec s.val 20 w2 w3 hw2 hw3, hwL_app, hwH_app]
    have h40 : ∑ u : Fin 40, (if u < s then 0 else (if u = s then 1 else 2) * w89a a u * gCell s u) =
        ∑ u ∈ Finset.range (20 + 20), (if hu : u < 40 then
          if (⟨u, hu⟩ : Fin 40) < s then 0 else (if (⟨u, hu⟩ : Fin 40) = s then 1 else 2) * w89a a ⟨u, hu⟩ * gCell s ⟨u, hu⟩ else 0) := by
      change _ = ∑ u ∈ Finset.range 40, _
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro u _
      simp only [u.isLt, dite_true, Fin.eta]
    rw [h40, Finset.sum_range_add]
    apply congrArg₂ (· + ·)
    · split_ifs with hs20
      · symm; apply Finset.sum_eq_zero; intro u hu
        have hu' := Finset.mem_range.mp hu
        simp only [show u < 40 by omega, dite_true, Fin.lt_def]; rw [ite_pos (by omega)]
      · apply Finset.sum_congr rfl; intro u hu
        have hu' := Finset.mem_range.mp hu
        have hw : wL[u]! = w89a a ⟨u, by omega⟩ := by simp [wL, wa, w89a, List.getElem!_eq_getElem?_getD, hu']
        simp only [zero_add, show u < 40 by omega, dite_true, Fin.lt_def, Fin.ext_iff, hw,
          (hslot_half 0 s u hu').1, (hslot_half 1 s u hu').1, (hslot_half 2 s u hu').1,
          (hslot_half 3 s u hu').1, (hslot_half 4 s u hu').1, (hslot_half 5 s u hu').1,
          (hslot_half 6 s u hu').1, (hslot_half 7 s u hu').1, (hslot_half 8 s u hu').1,
          (hslot_half 9 s u hu').1, (hslot_half 10 s u hu').1, (hslot_half 11 s u hu').1,
          (hslot_half 12 s u hu').1]; rfl
    · apply Finset.sum_congr rfl; intro u hu
      have hu' := Finset.mem_range.mp hu
      have hw : wH[u]! = w89a a ⟨20 + u, by omega⟩ := by simp [wH, wa, w89a, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
      simp only [show 20 + u < 40 by omega, dite_true, Fin.lt_def, Fin.ext_iff, hw,
        (hslot_half 0 s u hu').2, (hslot_half 1 s u hu').2, (hslot_half 2 s u hu').2,
        (hslot_half 3 s u hu').2, (hslot_half 4 s u hu').2, (hslot_half 5 s u hu').2,
        (hslot_half 6 s u hu').2, (hslot_half 7 s u hu').2, (hslot_half 8 s u hu').2,
        (hslot_half 9 s u hu').2, (hslot_half 10 s u hu').2, (hslot_half 11 s u hu').2,
        (hslot_half 12 s u hu').2]; rfl
  have hrows : ∀ (m s0 : ℕ) (ws : List ℕ)
      (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 : List ℕ) (acc : ℕ),
      s0 + m = 40 → ws.length = m →
      (∀ j < m, ws[j]! = wa[s0 + j]!) →
      (l0 = (pA 0).drop s0 ∧ l1 = (pA 1).drop s0 ∧ l2 = (pA 2).drop s0 ∧ l3 = (pA 3).drop s0 ∧
       l4 = (pA 4).drop s0 ∧ l5 = (pA 5).drop s0 ∧ l6 = (pA 6).drop s0 ∧ l7 = (pA 7).drop s0 ∧
       l8 = (pA 8).drop s0 ∧ l9 = (pA 9).drop s0 ∧ l10 = (pA 10).drop s0 ∧ l11 = (pA 11).drop s0 ∧
       l12 = (pA 12).drop s0) →
      diagRowsInl w0 w1 w2 w3
        (group20_40 (pC 0)).1 (group20_40 (pC 1)).1 (group20_40 (pC 2)).1 (group20_40 (pC 3)).1
        (group20_40 (pC 4)).1 (group20_40 (pC 5)).1 (group20_40 (pC 6)).1 (group20_40 (pC 7)).1
        (group20_40 (pC 8)).1 (group20_40 (pC 9)).1 (group20_40 (pC 10)).1 (group20_40 (pC 11)).1 (group20_40 (pC 12)).1
        (group20_40 (pC 0)).2 (group20_40 (pC 1)).2 (group20_40 (pC 2)).2 (group20_40 (pC 3)).2
        (group20_40 (pC 4)).2 (group20_40 (pC 5)).2 (group20_40 (pC 6)).2 (group20_40 (pC 7)).2
        (group20_40 (pC 8)).2 (group20_40 (pC 9)).2 (group20_40 (pC 10)).2 (group20_40 (pC 11)).2 (group20_40 (pC 12)).2
        ws s0 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 acc =
      acc + ∑ j ∈ Finset.range m, if h : s0 + j < 40 then
        w89a a ⟨s0 + j, h⟩ * ∑ u : Fin 40,
          if u < ⟨s0 + j, h⟩ then 0 else (if u = ⟨s0 + j, h⟩ then 1 else 2) * w89a a u * gCell ⟨s0 + j, h⟩ u
      else 0 := by
    intro m; induction m with
    | zero =>
      intro s0 ws l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 acc _ hwl _ _
      rcases ws with _ | _
      · simp [diagRowsInl]
      · simp at hwl
    | succ m ih =>
      intro s0 ws l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 acc hs0 hwl hws hls
      rcases ws with _ | ⟨w, ws'⟩
      · simp at hwl
      have hs0lt : s0 < 40 := by omega
      have hw0' : w = w89a a ⟨s0, hs0lt⟩ := by simpa [wa, w89a] using hws 0 (by omega)
      have huncons : ∀ i : Fin 13, uncons0 ((pA i).drop s0) = ((pA i)[s0]!, (pA i).drop (s0 + 1)) := fun i => by
        have hlen : (pA i).length = 40 := (directed_tables_spec a (bOf i) (hbOf_frac i)).1
        have hdrop : (pA i).drop s0 = (pA i)[s0]'(by omega) :: (pA i).drop (s0 + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hdrop]; simp [uncons0, show s0 < (pA i).length by omega]
      rcases hls with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      unfold diagRowsInl
      simp only [huncons, forceNat_eq, nat_add_eq, nat_mul_eq, hw0']
      rw [hrow_eq ⟨s0, hs0lt⟩,
          ih (s0 + 1) ws' _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by simpa using hwl)
            (fun j hj => by simpa [show s0 + (j + 1) = s0 + 1 + j by omega] using hws (j + 1) (by omega))
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, hs0lt, dite_true]
      have hcong : ∑ j ∈ Finset.range m, (if h : s0 + (j + 1) < 40 then
            w89a a ⟨s0 + (j + 1), h⟩ * ∑ u : Fin 40,
              if u < ⟨s0 + (j + 1), h⟩ then 0 else (if u = ⟨s0 + (j + 1), h⟩ then 1 else 2) * w89a a u * gCell ⟨s0 + (j + 1), h⟩ u
          else 0) =
          ∑ j ∈ Finset.range m, (if h : s0 + 1 + j < 40 then
            w89a a ⟨s0 + 1 + j, h⟩ * ∑ u : Fin 40,
              if u < ⟨s0 + 1 + j, h⟩ then 0 else (if u = ⟨s0 + 1 + j, h⟩ then 1 else 2) * w89a a u * gCell ⟨s0 + 1 + j, h⟩ u
          else 0) := by
        apply Finset.sum_congr rfl; intro j _
        have heq : s0 + (j + 1) = s0 + 1 + j := by omega
        simp only [heq]
      rw [hcong]; ring
  have hInl : evalDiagNodeInl a.val =
      ∑ s : Fin 40, ∑ u : Fin 40, w89a a s * w89a a u * gCell s u := by
    have hfin := hrows 40 0 wa (pA 0) (pA 1) (pA 2) (pA 3) (pA 4) (pA 5) (pA 6)
      (pA 7) (pA 8) (pA 9) (pA 10) (pA 11) (pA 12) 0 rfl hwa (fun j _ => by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hstep : evalDiagNodeInl a.val =
        ∑ s : Fin 40, w89a a s * ∑ u : Fin 40,
          if u < s then 0 else (if u = s then 1 else 2) * w89a a u * gCell s u := by
      unfold evalDiagNodeInl
      rw [hord_eq]
      simp only [forceNatList_eq, splitN_spec, forcePair_eq]
      have hb_vals :
          (bOf 0).val = n0 ∧ (bOf 1).val = n1 ∧ (bOf 2).val = n2 ∧ (bOf 3).val = n3 ∧
          (bOf 4).val = n4 ∧ (bOf 5).val = n5 ∧ (bOf 6).val = n6 ∧ (bOf 7).val = n7 ∧
          (bOf 8).val = n8 ∧ (bOf 9).val = n9 ∧ (bOf 10).val = n10 ∧ (bOf 11).val = n11 ∧
          (bOf 12).val = n12 := by
        simp [bOf, hord_eq]
      rcases hb_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      simp only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12]
      rw [hfin, zero_add, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro s _; simp
    rw [hstep]
    have hsym : ∀ s u : Fin 40, w89a a s * w89a a u * gCell s u = w89a a u * w89a a s * gCell u s := by
      intro s u
      have hb : ∀ i : Fin 13, bMatSum w89a Fb89a a (bOf i) a s u = bMatSum w89a Fb89a a (bOf i) a u s :=
        fun i => (bMatSum_symm_ends a (bOf i) a s u).symm
      simp only [gCell, hb]; ring
    have hmul_in : (∑ s : Fin 40, w89a a s * ∑ u : Fin 40,
          if u < s then 0 else (if u = s then 1 else 2) * w89a a u * gCell s u) =
        ∑ s : Fin 40, ∑ u : Fin 40,
          if u < s then 0 else (if u = s then 1 else 2) * (w89a a s * w89a a u * gCell s u) := by
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      split_ifs <;> ring
    rw [hmul_in]
    exact sum_fin40_symm (fun s u => w89a a s * w89a a u * gCell s u) hsym
  rw [hInl, evalDiagNodeById_spec a]
  have hcaa' : C_blue89a a a = 1 := hcaa
  rw [hcaa', one_mul]
  have hgCell_eq : ∀ s u : Fin 40, gCell s u =
      (∑ i : Fin 13, C_blue89a (bOf i) (bOf i) * (bMatSum w89a Fb89a a (bOf i) a s u * bMatSum w89a Fb89a a (bOf i) a s u)) +
      2 * ∑ i : Fin 13, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
        C_blue89a (bOf i) (bOf j) * (bMatSum w89a Fb89a a (bOf i) a s u * bMatSum w89a Fb89a a (bOf j) a s u) := by
    intro s u
    have h1 := diagCellVal_eq (fun i => bMatSum w89a Fb89a a (bOf i) a s u)
    change diagCellVal _ _ _ _ _ _ _ _ _ _ _ _ _ = _
    rw [h1]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro i _
      have hm := hmat i.val (by omega) i.val (by omega)
      simp only [C_blue89a, bOf, hm]
    · apply congrArg (2 * ·); apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      have hm := hmat i.val (by omega) j.val (by omega)
      simp only [C_blue89a, bOf, hm]
  simp_rw [hgCell_eq, mul_add, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [← hsum_ord (fun b => C_blue89a b b * c4PairSum a a b b)
      (fun b hf => by rw [c4PairSum_eq_zero_of_not_frac a a b b (Or.inl hf), mul_zero])]
    simp only [c4PairSum, Finset.mul_sum]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _; ring
  · have h2out : ∑ s : Fin 40, ∑ u : Fin 40, w89a a s * w89a a u *
        (2 * ∑ i : Fin 13, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
          C_blue89a (bOf i) (bOf j) * (bMatSum w89a Fb89a a (bOf i) a s u * bMatSum w89a Fb89a a (bOf j) a s u)) =
      2 * ∑ s : Fin 40, ∑ u : Fin 40, w89a a s * w89a a u *
        ∑ i : Fin 13, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
          C_blue89a (bOf i) (bOf j) * (bMatSum w89a Fb89a a (bOf i) a s u * bMatSum w89a Fb89a a (bOf j) a s u) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
    rw [h2out]; apply congrArg (2 * ·)
    rw [← hsum_ord _ (fun b1 hf => by
      apply Finset.sum_eq_zero; intro b2 _
      rw [c4PairSum_eq_zero_of_not_frac a a b1 b2 (Or.inl hf), mul_zero])]
    have hinner : ∀ i : Fin 13,
        ∑ b2 ∈ Finset.univ.filter (fun b2 => bOf i ≠ b2), C_blue89a (bOf i) b2 * c4PairSum a a (bOf i) b2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 13 => i ≠ j), C_blue89a (bOf i) (bOf j) * c4PairSum a a (bOf i) (bOf j) := by
      intro i
      rw [Finset.sum_filter, Finset.sum_filter,
          ← hsum_ord _ (fun b2 hf => by
            split_ifs
            · rw [c4PairSum_eq_zero_of_not_frac a a (bOf i) b2 (Or.inr (Or.inr (Or.inl hf))), mul_zero]
            · rfl)]
      apply Finset.sum_congr rfl; intro j _
      by_cases hij : i = j
      · subst hij; simp
      · have hne : bOf i ≠ bOf j := fun h => hij (hbOf_inj h)
        simp [hij, hne]
    simp_rw [hinner, c4PairSum, Finset.mul_sum]
    conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma evalDiagListInl_spec :
    ∀ (as_ : List ℕ) (acc : ℕ),
      evalDiagListInl as_ acc = acc + (as_.map evalDiagNodeInl).sum
  | [], acc => by simp [evalDiagListInl]
  | a :: as_, acc => by
    simp only [evalDiagListInl, forceNat_eq, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalDiagListInl_spec as_]; ring


private lemma forcePairList_eq {α : Type} :
    ∀ (xs : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α), forcePairList xs k = k xs
  | [], _ => rfl
  | (a, b) :: xs, k => by simp only [forcePairList, forceNat_eq, forcePairList_eq]

private lemma forceMaskMat_eq {α : Type} :
    ∀ (rs : List (ℕ × List (ℕ × ℕ))) (k : List (ℕ × List (ℕ × ℕ)) → α), forceMaskMat rs k = k rs
  | [], _ => rfl
  | (m, r) :: rs, k => by simp only [forceMaskMat, forceNat_eq, forcePairList_eq, forceMaskMat_eq]

private lemma packFceRow1_spec (u : ℕ) (hu : u < 40) :
    ∀ (r : List ℕ) (a lo : ℕ), spRowValid lo r = true →
      packFceRow1 (Nat.mul (Nat.sub 39 u) 96) r a =
        a + ∑ v ∈ Finset.Ico lo 40, spLookup r v * B96 ^ (39 - u) * S40_96 ^ v
  | [], a, lo, _ => by simp [packFceRow1, spLookup]
  | x :: xs, a, lo, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    rcases hv with ⟨⟨⟨⟨hlo, hlt40⟩, hval_hi⟩, hval_pos⟩, hvxs⟩
    have hv0 : spRowValid (x % 64) (x :: xs) = true := by
      simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
      exact ⟨⟨⟨⟨le_rfl, hlt40⟩, hval_hi⟩, hval_pos⟩, hvxs⟩
    have hshl : Nat.shiftLeft (Nat.shiftRight x 6)
        (Nat.add (Nat.mul (Nat.sub 39 u) 96) (Nat.mul (Nat.land x 63) 3840)) =
        (x >>> 6) * B96 ^ (39 - u) * S40_96 ^ (x % 64) := by
      rw [nat_shl_mul, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_sub_eq, nat_land_63,
          pow_add, mul_comm (39 - u) 96, pow_mul, mul_comm (x % 64) 3840, pow_mul, ← B96_eq, ← S40_96_pow2]
      ring
    unfold packFceRow1
    rw [hshl, nat_add_eq, packFceRow1_spec u hu xs _ (x % 64 + 1) hvxs]
    have hsplit : Finset.Ico lo 40 = Finset.Ico lo (x % 64) ∪ {x % 64} ∪ Finset.Ico (x % 64 + 1) 40 := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Ico lo (x % 64)) {x % 64} := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico lo (x % 64) ∪ {x % 64}) (Finset.Ico (x % 64 + 1) 40) := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hlt_zero : ∑ v ∈ Finset.Ico lo (x % 64), spLookup (x :: xs) v * B96 ^ (39 - u) * S40_96 ^ v = 0 :=
      Finset.sum_eq_zero fun v hv' => by
        rw [spLookup_eq_zero_of_lt hv0 (Finset.mem_Ico.mp hv').2, zero_mul, zero_mul]
    have htail : ∑ v ∈ Finset.Ico (x % 64 + 1) 40, spLookup (x :: xs) v * B96 ^ (39 - u) * S40_96 ^ v =
        ∑ v ∈ Finset.Ico (x % 64 + 1) 40, spLookup xs v * B96 ^ (39 - u) * S40_96 ^ v := by
      apply Finset.sum_congr rfl; intro v hv'
      have hne : Nat.beq (x % 64) v = false := nat_beq_false_of_ne (by have := (Finset.mem_Ico.mp hv').1; omega)
      simp [spLookup, nat_mod_eq, hne]
    have hhere : spLookup (x :: xs) (x % 64) = x >>> 6 := by
      simp [spLookup, nat_mod_eq]
    rw [hlt_zero, htail, hhere]; ring

private lemma packFceMat1_spec (fceSp : List (List ℕ)) (hlen : fceSp.length = 40)
    (hvf : ∀ u < 40, spRowValid 0 (fceSp[u]!) = true) :
    packFceMat1 0 fceSp 0 = packKColsPoly B96 40 40 (fun v u => spLookup (fceSp[u]!) v) := by
  have hgo : ∀ (m off : ℕ) (rs : List (List ℕ)) (a : ℕ),
      off + m = 40 → rs.length = m → (∀ j < m, rs[j]! = fceSp[off + j]!) →
      packFceMat1 off rs a =
        a + ∑ j ∈ Finset.range m, ∑ v ∈ Finset.range 40,
          spLookup (fceSp[off + j]!) v * B96 ^ (39 - (off + j)) * S40_96 ^ v := by
    intro m; induction m with
    | zero =>
      intro off rs a _ hr _
      rcases rs with _ | _
      · simp [packFceMat1]
      · simp at hr
    | succ m ih =>
      intro off rs a hom hr hget
      rcases rs with _ | ⟨r, rs'⟩
      · simp at hr
      have hr0 : r = fceSp[off]! := by simpa using hget 0 (by omega)
      unfold packFceMat1
      rw [hr0, packFceRow1_spec off (by omega) (fceSp[off]!) a 0 (hvf off (by omega)),
          Nat.Ico_zero_eq_range, forceNat_eq, nat_add_eq]
      rw [ih (off + 1) rs' _ (by omega) (by simpa using hr)
          (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hget (j + 1) (by omega))]
      conv_rhs => rw [Finset.sum_range_succ']
      have hcong : ∑ j ∈ Finset.range m, ∑ v ∈ Finset.range 40,
            spLookup (fceSp[off + (j + 1)]!) v * B96 ^ (39 - (off + (j + 1))) * S40_96 ^ v =
          ∑ j ∈ Finset.range m, ∑ v ∈ Finset.range 40,
            spLookup (fceSp[off + 1 + j]!) v * B96 ^ (39 - (off + 1 + j)) * S40_96 ^ v := by
        apply Finset.sum_congr rfl; intro j _
        rw [show off + (j + 1) = off + 1 + j by omega]
      simp only [Nat.add_zero]; rw [hcong]; ring
  rw [hgo 40 0 fceSp 0 rfl hlen (fun j _ => by simp), zero_add]
  unfold packKColsPoly polyEval
  rw [← S40_96_eq]
  have hrev : ∀ v, ∑ j ∈ Finset.range 40, spLookup (fceSp[39 - j]!) v * B96 ^ j =
      ∑ u ∈ Finset.range 40, spLookup (fceSp[u]!) v * B96 ^ (39 - u) := fun v => by
    refine Finset.sum_bij (fun j _ => 39 - j)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
      (fun u hu => ⟨39 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega), by have := Finset.mem_range.mp hu; omega⟩)
      (fun j hj => by have := Finset.mem_range.mp hj; simp only [show 39 - (39 - j) = j by omega])
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
  simp only [zero_add, ← Finset.sum_mul, hrev]

private lemma dropLt_spec (cx : ℕ) :
    ∀ (ys : List ℕ) (lo : ℕ), spRowColsSorted lo ys →
      spRowColsSorted (max lo cx) (dropLt cx ys) ∧
      ∀ c ≥ cx, spLookup (dropLt cx ys) c = spLookup ys c
  | [], lo, _ => ⟨by simp [dropLt, spRowColsSorted], fun _ _ => rfl⟩
  | y :: ys, lo, hs => by
    rcases hs with ⟨hlo, hlt, hrest⟩
    unfold dropLt
    simp only [nat_ble_iff, nat_add_eq, nat_mod_eq]
    by_cases hylt : y % 64 + 1 ≤ cx
    · rw [ite_pos hylt]
      rcases dropLt_spec cx ys (y % 64 + 1) hrest with ⟨ih1, ih2⟩
      refine ⟨by rwa [show max (y % 64 + 1) cx = max lo cx by omega] at ih1, fun c hc => ?_⟩
      rw [ih2 c hc]
      have hne : Nat.beq (y % 64) c = false := nat_beq_false_of_ne (by omega)
      simp [spLookup, nat_mod_eq, hne]
    · rw [ite_neg hylt]
      exact ⟨⟨by omega, hlt, hrest⟩, fun _ _ => rfl⟩

private lemma dropLt_of_colsSorted : ∀ (cx : ℕ) (ys : List ℕ), spRowColsSorted cx ys → dropLt cx ys = ys
  | _, [], _ => rfl
  | cx, y :: ys, ⟨hlo, _, _⟩ => by
    unfold dropLt
    simp only [nat_ble_iff, nat_add_eq, nat_mod_eq]
    rw [ite_neg (by omega)]

private lemma spRowValid_imp_colsSorted : ∀ {lo : ℕ} {xs : List ℕ},
    spRowValid lo xs = true → spRowColsSorted lo xs
  | _, [], _ => trivial
  | lo, x :: xs, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    exact ⟨hv.1.1.1.1, hv.1.1.1.2, spRowValid_imp_colsSorted hv.2⟩

private lemma spLookup_zero_of_colsSorted : ∀ {lo : ℕ} {xs : List ℕ},
    spRowColsSorted lo xs → ∀ c < lo, spLookup xs c = 0
  | _, [], _, _, _ => rfl
  | lo, x :: xs, ⟨hlo, _, hrest⟩, c, hc => by
    have hne : Nat.beq (x % 64) c = false := nat_beq_false_of_ne (by omega)
    simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ↓reduceIte]
    exact spLookup_zero_of_colsSorted hrest c (by omega)

private def unpackL (stride : ℕ) (r : List ℕ) : List (ℕ × ℕ) :=
  r.map (fun x => ((x % 64) * stride, x >>> 6))

private def rowMask (r : List ℕ) : ℕ :=
  (r.map (fun x => 2 ^ (x % 64))).sum

private lemma unpackRowWithMask_spec (stride : ℕ) :
    ∀ (r : List ℕ) (m : ℕ), unpackRowWithMask stride r m = (m + rowMask r, unpackL stride r)
  | [], m => by simp [unpackRowWithMask, rowMask, unpackL]
  | x :: xs, m => by
    unfold unpackRowWithMask
    simp only [nat_land_63, nat_shr_eq, nat_add_eq, nat_shl_mul, one_mul, nat_mul_eq,
      unpackRowWithMask_spec stride xs, rowMask, unpackL, List.map_cons, List.sum_cons]
    exact Prod.ext (by ring) rfl

private lemma unpackMatMask_spec (stride : ℕ) :
    ∀ (rs : List (List ℕ)), unpackMatMask stride rs = rs.map (fun r => (rowMask r, unpackL stride r))
  | [] => rfl
  | r :: rs => by
    simp only [unpackMatMask, unpackRowWithMask_spec, zero_add, unpackMatMask_spec stride rs, List.map_cons]

private lemma rowMask_dvd : ∀ {lo : ℕ} {r : List ℕ}, spRowColsSorted lo r → 2 ^ lo ∣ rowMask r
  | _, [], _ => dvd_zero _
  | lo, x :: xs, ⟨hlo, _, hrest⟩ => by
    simp only [rowMask, List.map_cons, List.sum_cons]
    exact dvd_add (Nat.pow_dvd_pow 2 hlo) (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (rowMask_dvd hrest))

private lemma testBit_two_pow_add_dvd (d S c : ℕ) (hdvd : 2 ^ (d + 1) ∣ S) :
    (2 ^ d + S).testBit c = (decide (c = d) || S.testBit c) := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy c d with hlt | rfl | hgt
  · have hd_eq : 2 ^ d = 2 ^ c * (2 * 2 ^ (d - c - 1)) := by
      have h1 : d = c + 1 + (d - c - 1) := by omega
      conv_lhs => rw [h1, pow_add, pow_add, pow_one]
      ring
    have hd1_eq : 2 ^ (d + 1) * q = 2 ^ c * (2 * (2 ^ (d - c) * q)) := by
      have h1 : d + 1 = c + 1 + (d - c) := by omega
      rw [h1, pow_add, pow_add, pow_one]; ring
    have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
    have hL : (2 ^ d + 2 ^ (d + 1) * q) / 2 ^ c = 2 * (2 ^ (d - c - 1) + 2 ^ (d - c) * q) := by
      rw [hd_eq, hd1_eq, ← mul_add, ← mul_add, Nat.mul_div_cancel_left _ hpos]
    have hR : (2 ^ (d + 1) * q) / 2 ^ c = 2 * (2 ^ (d - c) * q) := by
      rw [hd1_eq, Nat.mul_div_cancel_left _ hpos]
    rw [hL, hR, Nat.mul_mod_right, Nat.mul_mod_right]
    simp [Nat.ne_of_lt hlt]
  · have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
    have hL : (2 ^ c + 2 ^ (c + 1) * q) / 2 ^ c = 1 + 2 * q := by
      have : 2 ^ c + 2 ^ (c + 1) * q = 2 ^ c * (1 + 2 * q) := by rw [pow_succ]; ring
      rw [this, Nat.mul_div_cancel_left _ hpos]
    rw [hL, show (1 + 2 * q) % 2 = 1 by omega]; simp
  · have hk : c = (d + 1) + (c - (d + 1)) := by omega
    set k := c - (d + 1)
    have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2c : 2 ^ c = 2 ^ (d + 1) * 2 ^ k := by conv_lhs => rw [hk, pow_add]
    have hq_split : q = 2 ^ k * (q / 2 ^ k) + q % 2 ^ k := (Nat.div_add_mod q (2 ^ k)).symm
    have hrem_lt : 2 ^ d + 2 ^ (d + 1) * (q % 2 ^ k) < 2 ^ c := by
      have hqmod : q % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt q h2k_pos
      have h1 : 2 ^ d < 2 ^ (d + 1) := by rw [pow_succ]; have := Nat.two_pow_pos d; omega
      have h2 : 2 ^ (d + 1) * (q % 2 ^ k + 1) ≤ 2 ^ (d + 1) * 2 ^ k := Nat.mul_le_mul_left _ hqmod
      rw [h2c]; linarith
    have hL : (2 ^ d + 2 ^ (d + 1) * q) / 2 ^ c = q / 2 ^ k := by
      have hnum : 2 ^ d + 2 ^ (d + 1) * q = 2 ^ c * (q / 2 ^ k) + (2 ^ d + 2 ^ (d + 1) * (q % 2 ^ k)) := by
        calc 2 ^ d + 2 ^ (d + 1) * q
            = 2 ^ d + 2 ^ (d + 1) * (2 ^ k * (q / 2 ^ k) + q % 2 ^ k) := by rw [← hq_split]
          _ = 2 ^ (d + 1) * 2 ^ k * (q / 2 ^ k) + (2 ^ d + 2 ^ (d + 1) * (q % 2 ^ k)) := by ring
          _ = 2 ^ c * (q / 2 ^ k) + (2 ^ d + 2 ^ (d + 1) * (q % 2 ^ k)) := by rw [← h2c]
      rw [hnum, Nat.mul_add_div (Nat.two_pow_pos c), Nat.div_eq_of_lt hrem_lt, add_zero]
    have hR : (2 ^ (d + 1) * q) / 2 ^ c = q / 2 ^ k := by
      rw [h2c, Nat.mul_div_mul_left q (2 ^ k) (Nat.two_pow_pos (d + 1))]
    rw [hL, hR]
    simp [Nat.ne_of_gt hgt]

private lemma rowMask_testBit :
    ∀ {lo : ℕ} {r : List ℕ}, spRowColsSorted lo r → ∀ c,
      (rowMask r).testBit c = decide (∃ x ∈ r, x % 64 = c)
  | _, [], _, c => by simp [rowMask]
  | lo, x :: xs, ⟨_, _, hrest⟩, c => by
    rw [show rowMask (x :: xs) = 2 ^ (x % 64) + rowMask xs from rfl]
    rw [testBit_two_pow_add_dvd (x % 64) (rowMask xs) c (rowMask_dvd hrest),
        rowMask_testBit hrest c]
    by_cases h1 : c = x % 64
    · subst h1; simp
    · by_cases h2 : ∃ y ∈ xs, y % 64 = c
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h1]

private lemma spLookup_eq_zero_of_not_mem :
    ∀ {r : List ℕ} {c : ℕ}, (¬ ∃ x ∈ r, x % 64 = c) → spLookup r c = 0
  | [], _, _ => rfl
  | x :: xs, c, h => by
    have hne : x % 64 ≠ c := fun heq => h ⟨x, by simp, heq⟩
    have hbf : Nat.beq (x % 64) c = false := nat_beq_false_of_ne hne
    simp only [spLookup, nat_mod_eq, hbf, Bool.false_eq_true, ↓reduceIte]
    exact spLookup_eq_zero_of_not_mem (fun ⟨y, hy, hyc⟩ => h ⟨y, by simp [hy], hyc⟩)

private lemma rowMask_zero_imp {r : List ℕ} (hs : spRowColsSorted 0 r) (hm : rowMask r = 0) :
    ∀ c, spLookup r c = 0 := fun c => by
  apply spLookup_eq_zero_of_not_mem
  have ht := rowMask_testBit hs c
  rw [hm, Nat.zero_testBit] at ht
  exact decide_eq_false_iff_not.mp ht.symm

private lemma rowMask_land_zero_imp {r1 r2 : List ℕ}
    (hs1 : spRowColsSorted 0 r1) (hs2 : spRowColsSorted 0 r2)
    (hm : Nat.land (rowMask r1) (rowMask r2) = 0) :
    ∀ c, spLookup r1 c * spLookup r2 c = 0 := fun c => by
  have ht : ((rowMask r1) &&& (rowMask r2)).testBit c = false := by
    change (Nat.land (rowMask r1) (rowMask r2)).testBit c = false; rw [hm]; simp
  rw [Nat.testBit_and, Bool.and_eq_false_iff] at ht
  rcases ht with h1 | h2
  · rw [rowMask_testBit hs1 c, decide_eq_false_iff_not] at h1
    rw [spLookup_eq_zero_of_not_mem h1, zero_mul]
  · rw [rowMask_testBit hs2 c, decide_eq_false_iff_not] at h2
    rw [spLookup_eq_zero_of_not_mem h2, mul_zero]

private lemma seekM_spec (stride : ℕ) (hstr : 0 < stride) (c : ℕ) :
    ∀ (ys : List ℕ) (lo : ℕ), spRowColsSorted lo ys →
      seekM (c * stride) (unpackL stride ys) =
        (spLookup ys c, unpackL stride (dropLt (c + 1) ys))
  | [], _, _ => by simp [seekM, unpackL, spLookup, dropLt]
  | y :: ys, lo, ⟨hlo, hlt, hrest⟩ => by
    rw [show unpackL stride (y :: ys) = (y % 64 * stride, y >>> 6) :: unpackL stride ys from rfl]
    unfold seekM
    by_cases heq : y % 64 = c
    · have hbt : Nat.beq (y % 64 * stride) (c * stride) = true := (nat_beq_iff _ _).mpr (by rw [heq])
      rw [hbt]; dsimp only
      have hbt' : Nat.beq (y % 64) c = true := (nat_beq_iff _ _).mpr heq
      have hdrop : dropLt (c + 1) (y :: ys) = ys := by
        unfold dropLt; simp only [nat_ble_iff, nat_add_eq, nat_mod_eq, heq, le_rfl, ite_true]
        exact dropLt_of_colsSorted (c + 1) ys (by rwa [heq] at hrest)
      simp only [spLookup, nat_mod_eq, nat_shr_eq, hbt', ite_true, hdrop]
    · have hbf : Nat.beq (y % 64 * stride) (c * stride) = false :=
        nat_beq_false_of_ne (fun h => heq (Nat.eq_of_mul_eq_mul_right hstr h))
      have hbf' : Nat.beq (y % 64) c = false := nat_beq_false_of_ne heq
      rw [hbf]; dsimp only
      by_cases hltc : y % 64 < c
      · have hble : Nat.ble (y % 64 * stride) (c * stride) = true :=
          (nat_ble_iff _ _).mpr (Nat.mul_le_mul_right stride (le_of_lt hltc))
        rw [hble]; dsimp only
        rw [seekM_spec stride hstr c ys (y % 64 + 1) hrest]
        have hdrop : dropLt (c + 1) (y :: ys) = dropLt (c + 1) ys := by
          conv_lhs => unfold dropLt; simp only [nat_ble_iff, nat_add_eq, nat_mod_eq]; rw [ite_pos (by omega)]
        simp only [spLookup, nat_mod_eq, hbf', Bool.false_eq_true, ite_false, hdrop]
      · have hgt : c < y % 64 := by omega
        have hble : Nat.ble (y % 64 * stride) (c * stride) = false := by
          cases h : Nat.ble (y % 64 * stride) (c * stride)
          · rfl
          · have := (nat_ble_iff _ _).mp h
            have : y % 64 ≤ c := Nat.le_of_mul_le_mul_right this hstr
            omega
        rw [hble]; dsimp only
        have hsp0 : spLookup (y :: ys) c = 0 :=
          spLookup_zero_of_colsSorted (lo := y % 64) (xs := y :: ys) ⟨le_rfl, hlt, hrest⟩ c hgt
        have hdrop : dropLt (c + 1) (y :: ys) = y :: ys := by
          unfold dropLt; simp only [nat_ble_iff, nat_add_eq, nat_mod_eq]; rw [ite_neg (by omega)]
        rw [hsp0, hdrop]; rfl

private lemma mergeUM_spec :
    ∀ (xs ys : List ℕ) (lo acc : ℕ),
      spRowColsSorted lo xs → spRowColsSorted lo ys →
      mergeUM (unpackL 96 xs) (unpackL 96 ys) acc =
        acc + ∑ u ∈ Finset.Ico lo 40, spLookup xs u * spLookup ys u * B96 ^ u
  | [], ys, lo, acc, _, _ => by simp [unpackL, mergeUM, spLookup]
  | x :: xs, ys, lo, acc, ⟨hlo, hlt40, hxs'⟩, hys => by
    rw [show unpackL 96 (x :: xs) = (x % 64 * 96, x >>> 6) :: unpackL 96 xs from rfl]
    unfold mergeUM
    rw [seekM_spec 96 (by decide) (x % 64) ys lo hys]
    dsimp only
    rcases dropLt_spec (x % 64 + 1) ys lo hys with ⟨hys_s, hys_l⟩
    have hys_s' : spRowColsSorted (x % 64 + 1) (dropLt (x % 64 + 1) ys) := by
      rwa [show max lo (x % 64 + 1) = x % 64 + 1 by omega] at hys_s
    have hsplit : Finset.Ico lo 40 = Finset.Ico lo (x % 64) ∪ {x % 64} ∪ Finset.Ico (x % 64 + 1) 40 := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Ico lo (x % 64)) {x % 64} := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico lo (x % 64) ∪ {x % 64}) (Finset.Ico (x % 64 + 1) 40) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
    have hlt_zero : ∑ u ∈ Finset.Ico lo (x % 64), spLookup (x :: xs) u * spLookup ys u * B96 ^ u = 0 :=
      Finset.sum_eq_zero fun u hu => by
        rw [spLookup_zero_of_colsSorted (lo := x % 64) (xs := x :: xs) ⟨le_rfl, hlt40, hxs'⟩ u (Finset.mem_Ico.mp hu).2, zero_mul, zero_mul]
    have htail : ∑ u ∈ Finset.Ico (x % 64 + 1) 40, spLookup (x :: xs) u * spLookup ys u * B96 ^ u =
        ∑ u ∈ Finset.Ico (x % 64 + 1) 40, spLookup xs u * spLookup (dropLt (x % 64 + 1) ys) u * B96 ^ u := by
      apply Finset.sum_congr rfl; intro u hu
      have hu1 := (Finset.mem_Ico.mp hu).1
      have hne : Nat.beq (x % 64) u = false := nat_beq_false_of_ne (by omega)
      simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ↓reduceIte, hys_l u hu1]
    have hhere : spLookup (x :: xs) (x % 64) = x >>> 6 := by
      simp [spLookup, nat_mod_eq]
    by_cases hvy : spLookup ys (x % 64) = 0
    · rw [(nat_beq_iff _ _).mpr hvy]; dsimp only
      rw [mergeUM_spec xs (dropLt (x % 64 + 1) ys) (x % 64 + 1) acc hxs' hys_s',
          hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hlt_zero, htail, hvy]
      ring
    · rw [nat_beq_false_of_ne hvy]; dsimp only
      have hshl : Nat.shiftLeft (Nat.mul (x >>> 6) (spLookup ys (x % 64))) (x % 64 * 96) =
          (x >>> 6) * spLookup ys (x % 64) * B96 ^ (x % 64) := by
        rw [nat_shl_mul, nat_mul_eq, mul_comm (x % 64) 96, pow_mul, ← B96_eq]
      rw [hshl, nat_add_eq, mergeUM_spec xs (dropLt (x % 64 + 1) ys) (x % 64 + 1) _ hxs' hys_s',
          hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hlt_zero, htail, hhere]
      ring

private lemma dotMergeM_spec (X : ℕ) :
    ∀ (xs ys : List ℕ) (prevC lo acc : ℕ),
      prevC ≤ lo → spRowColsSorted lo xs → spRowColsSorted lo ys →
      dotMergeM (X / 2 ^ (prevC * 3840)) (prevC * 3840) (unpackL 3840 xs) (unpackL 3840 ys) acc =
        acc + ∑ v ∈ Finset.Ico lo 40, spLookup xs v * spLookup ys v * ((X / S40_96 ^ v) % B96)
  | [], ys, _, lo, acc, _, _, _ => by simp [unpackL, dotMergeM, spLookup]
  | x :: xs, ys, prevC, lo, acc, hple, ⟨hlo, hlt40, hxs'⟩, hys => by
    rw [show unpackL 3840 (x :: xs) = (x % 64 * 3840, x >>> 6) :: unpackL 3840 xs from rfl]
    unfold dotMergeM
    rw [seekM_spec 3840 (by decide) (x % 64) ys lo hys]
    dsimp only
    rcases dropLt_spec (x % 64 + 1) ys lo hys with ⟨hys_s, hys_l⟩
    have hys_s' : spRowColsSorted (x % 64 + 1) (dropLt (x % 64 + 1) ys) := by
      rwa [show max lo (x % 64 + 1) = x % 64 + 1 by omega] at hys_s
    have hsplit : Finset.Ico lo 40 = Finset.Ico lo (x % 64) ∪ {x % 64} ∪ Finset.Ico (x % 64 + 1) 40 := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Ico lo (x % 64)) {x % 64} := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico lo (x % 64) ∪ {x % 64}) (Finset.Ico (x % 64 + 1) 40) := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
    have hlt_zero : ∑ v ∈ Finset.Ico lo (x % 64), spLookup (x :: xs) v * spLookup ys v * ((X / S40_96 ^ v) % B96) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        rw [spLookup_zero_of_colsSorted (lo := x % 64) (xs := x :: xs) ⟨le_rfl, hlt40, hxs'⟩ v (Finset.mem_Ico.mp hv).2, zero_mul, zero_mul]
    have htail : ∑ v ∈ Finset.Ico (x % 64 + 1) 40, spLookup (x :: xs) v * spLookup ys v * ((X / S40_96 ^ v) % B96) =
        ∑ v ∈ Finset.Ico (x % 64 + 1) 40, spLookup xs v * spLookup (dropLt (x % 64 + 1) ys) v * ((X / S40_96 ^ v) % B96) := by
      apply Finset.sum_congr rfl; intro v hv
      have hv1 := (Finset.mem_Ico.mp hv).1
      have hne : Nat.beq (x % 64) v = false := nat_beq_false_of_ne (by omega)
      simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ↓reduceIte, hys_l v hv1]
    have hhere : spLookup (x :: xs) (x % 64) = x >>> 6 := by
      simp [spLookup, nat_mod_eq]
    by_cases hvy : spLookup ys (x % 64) = 0
    · rw [(nat_beq_iff _ _).mpr hvy]; dsimp only
      rw [dotMergeM_spec X xs (dropLt (x % 64 + 1) ys) prevC (x % 64 + 1) acc (by omega) hxs' hys_s',
          hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hlt_zero, htail, hvy]
      ring
    · rw [nat_beq_false_of_ne hvy]; dsimp only
      have hx' : Nat.shiftRight (X / 2 ^ (prevC * 3840)) (Nat.sub (x % 64 * 3840) (prevC * 3840)) =
          X / 2 ^ (x % 64 * 3840) := by
        rw [nat_shr_div, nat_sub_eq, Nat.div_div_eq_div_mul, ← pow_add,
            show prevC * 3840 + (x % 64 * 3840 - prevC * 3840) = x % 64 * 3840 by
              have : prevC * 3840 ≤ x % 64 * 3840 := Nat.mul_le_mul_right 3840 (by omega); omega]
      have hpow_c : 2 ^ (x % 64 * 3840) = S40_96 ^ (x % 64) := by
        rw [mul_comm (x % 64) 3840, pow_mul, ← S40_96_pow2]
      rw [hx', land_M96_eq, nat_add_eq, nat_mul_eq, nat_mul_eq,
          dotMergeM_spec X xs (dropLt (x % 64 + 1) ys) (x % 64) (x % 64 + 1) _ (by omega) hxs' hys_s',
          hpow_c, hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
          hlt_zero, htail, hhere]
      ring

private lemma spLookup_le_D_DEN : ∀ {lo : ℕ} {r : List ℕ},
    spRowValid lo r = true → ∀ v, spLookup r v ≤ D_DEN
  | _, [], _, _ => Nat.zero_le _
  | lo, x :: xs, hv, v => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    unfold spLookup
    by_cases h : Nat.beq (x % 64) v = true
    · rw [nat_mod_eq, ite_pos h, nat_shr_eq]; exact hv.1.2
    · rw [nat_mod_eq, ite_neg h]; exact spLookup_le_D_DEN hv.2 v

theorem evalMacroK4_20_spec (wa wb : List ℕ)
    (sab sac sae sbcW sbeW fceSp : List (List ℕ))
    (hwa : wa.length = 40) (hwb : wb.length = 40)
    (hsab : sab.length = 40) (hsac : sac.length = 40) (hsae : sae.length = 40)
    (hsbc : sbcW.length = 40) (hsbe : sbeW.length = 40) (hfce : fceSp.length = 40)
    (hvsab : ∀ s < 40, spRowValid 0 (sab[s]!) = true)
    (hvsac : ∀ s < 40, spRowValid 0 (sac[s]!) = true)
    (hvsae : ∀ s < 40, spRowValid 0 (sae[s]!) = true)
    (hvsbc : ∀ t < 40, spRowColsSorted 0 (sbcW[t]!))
    (hvsbe : ∀ t < 40, spRowColsSorted 0 (sbeW[t]!))
    (hvfce : ∀ u < 40, spRowValid 0 (fceSp[u]!) = true)
    (hbSbc : ∀ t < 40, ∀ u < 40, spLookup (sbcW[t]!) u ≤ 100000 * D_DEN) :
    evalMacroK4_20 wa wb sab sac sae sbcW sbeW fceSp =
      ∑ s ∈ Finset.range 40, ∑ t ∈ Finset.range 40, ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
        wa[s]! * wb[t]! * spLookup (sab[s]!) t *
          spLookup (sac[s]!) u * spLookup (sae[s]!) v *
          spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v := by
  have hB96 : 40 * ((D_DEN * (100000 * D_DEN)) * D_DEN) < B96 := by
    rw [B96_eq]; have := b96_cap_k4; linarith
  have hpack := packFceMat1_spec fceSp hfce hvfce
  set cALL := packKColsPoly B96 40 40 (fun v u => spLookup (fceSp[u]!) v)
  have hbFce : ∀ u < 40, ∀ v < 40, spLookup (fceSp[u]!) v ≤ D_DEN := fun u hu v _ =>
    spLookup_le_D_DEN (hvfce u hu) v
  set sbcM := sbcW.map (fun r => (rowMask r, unpackL 96 r))
  set sbeM := sbeW.map (fun r => (rowMask r, unpackL 3840 r))
  set sacM := sac.map (fun r => (rowMask r, unpackL 96 r))
  set saeM := sae.map (fun r => (rowMask r, unpackL 3840 r))
  have hpair_eval : ∀ (s : ℕ) (hs : s < 40) (t : ℕ) (ht : t < 40),
      let uP := mergeUM (unpackL 96 (sac[s]!)) (unpackL 96 (sbcW[t]!)) 0
      let xAll := Nat.shiftRight (uP * cALL) 3744
      dotMergeM xAll 0 (unpackL 3840 (sae[s]!)) (unpackL 3840 (sbeW[t]!)) 0 =
        ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
          spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v := by
    intro s hs t ht; dsimp only
    have huP : mergeUM (unpackL 96 (sac[s]!)) (unpackL 96 (sbcW[t]!)) 0 =
        polyEval B96 40 (fun u => spLookup (sac[s]!) u * spLookup (sbcW[t]!) u) := by
      rw [mergeUM_spec _ _ 0 0 (spRowValid_imp_colsSorted (hvsac s hs)) (hvsbc t ht),
          zero_add, Nat.Ico_zero_eq_range]; rfl
    have hbf_u : ∀ u < 40, spLookup (sac[s]!) u * spLookup (sbcW[t]!) u ≤ D_DEN * (100000 * D_DEN) := fun u hu =>
      Nat.mul_le_mul (spLookup_le_D_DEN (hvsac s hs) u) (hbSbc t ht u hu)
    have hk := kronecker_dense_pack_exact B96 40 40 (D_DEN * (100000 * D_DEN)) D_DEN (by omega) hB96
      (fun u => spLookup (sac[s]!) u * spLookup (sbcW[t]!) u) (fun v u => spLookup (fceSp[u]!) v)
      hbf_u (fun v hv u hu => hbFce u hu v hv)
    set X := (mergeUM (unpackL 96 (sac[s]!)) (unpackL 96 (sbcW[t]!)) 0 * cALL) / S39_96
    have hxAll : Nat.shiftRight (mergeUM (unpackL 96 (sac[s]!)) (unpackL 96 (sbcW[t]!)) 0 * cALL) 3744 =
        X / 2 ^ (0 * 3840) := by
      simp only [shr_3744_eq, zero_mul, pow_zero, Nat.div_one, X]
    rw [hxAll, dotMergeM_spec X (sae[s]!) (sbeW[t]!) 0 0 0 le_rfl
        (spRowValid_imp_colsSorted (hvsae s hs)) (hvsbe t ht),
        zero_add, Nat.Ico_zero_eq_range, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v hv
    have hv' := Finset.mem_range.mp hv
    have hslot : (X / S40_96 ^ v) % B96 = ∑ u ∈ Finset.range 40, spLookup (sac[s]!) u * spLookup (sbcW[t]!) u * spLookup (fceSp[u]!) v := by
      dsimp only [X]; rw [huP, S39_96_eq, S40_96_eq]; exact hk v hv'
    rw [hslot, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  have hinner : ∀ (s : ℕ) (hs : s < 40) (cur : ℕ) (wbs : List ℕ) (rab : List ℕ)
      (lbc lbe : List (ℕ × List (ℕ × ℕ))) (acc : ℕ),
      cur + wbs.length = 40 → lbc.length = wbs.length → lbe.length = wbs.length →
      spRowValid cur rab = true →
      (∀ j < wbs.length, wbs[j]! = wb[cur + j]!) →
      (∀ j < wbs.length, lbc[j]! = sbcM[cur + j]!) →
      (∀ j < wbs.length, lbe[j]! = sbeM[cur + j]!) →
      k4InM2 wa[s]! cALL (rowMask (sac[s]!)) (rowMask (sae[s]!))
        (unpackL 96 (sac[s]!)) (unpackL 3840 (sae[s]!)) wbs cur rab lbc lbe acc =
        acc + ∑ t ∈ Finset.Ico cur 40,
          wa[s]! * wb[t]! * spLookup rab t *
            ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
              spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v := by
    intro s hs cur wbs
    induction wbs generalizing cur with
    | nil =>
      intro rab lbc lbe acc hlen _ _ _ _ _ _
      have h40 : cur = 40 := by simp at hlen; omega
      subst h40; simp [k4InM2]
    | cons wb_ wbs' ih =>
      intro rab lbc lbe acc hlen hlbc hlbe hvrab hwb' hbc' hbe'
      have hcur_lt : cur < 40 := by simp at hlen; omega
      rcases rab with _ | ⟨x, xs⟩
      · simp [k4InM2, spLookup]
      · rcases lbc with _ | ⟨⟨m_bc, rbc⟩, rbcs⟩
        · simp at hlbc
        rcases lbe with _ | ⟨⟨m_be, rbe⟩, rbes⟩
        · simp at hlbe
        have hwb0 : wb_ = wb[cur]! := by simpa using hwb' 0 (by simp)
        have hbc0 : (m_bc, rbc) = (rowMask (sbcW[cur]!), unpackL 96 (sbcW[cur]!)) := by
          have := hbc' 0 (by simp)
          simpa [sbcM, List.getElem!_eq_getElem?_getD, hsbc, hcur_lt] using this
        have hbe0 : (m_be, rbe) = (rowMask (sbeW[cur]!), unpackL 3840 (sbeW[cur]!)) := by
          have := hbe' 0 (by simp)
          simpa [sbeM, List.getElem!_eq_getElem?_getD, hsbe, hcur_lt] using this
        have hm_bc : m_bc = rowMask (sbcW[cur]!) := congrArg Prod.fst hbc0
        have hrbc : rbc = unpackL 96 (sbcW[cur]!) := congrArg Prod.snd hbc0
        have hm_be : m_be = rowMask (sbeW[cur]!) := congrArg Prod.fst hbe0
        have hrbe : rbe = unpackL 3840 (sbeW[cur]!) := congrArg Prod.snd hbe0
        simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hvrab
        have hsplit : Finset.Ico cur 40 = {cur} ∪ Finset.Ico (cur + 1) 40 := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hd : Disjoint ({cur} : Finset ℕ) (Finset.Ico (cur + 1) 40) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; omega
        unfold k4InM2
        simp only [nat_land_63, nat_add_eq, nat_mul_eq, forceNat_eq]
        by_cases hct : cur = x % 64
        · simp only [(nat_beq_iff _ _).mpr hct, hwb0, hm_bc, hrbc, hm_be, hrbe]
          have hxshr : Nat.shiftRight x 6 = spLookup (x :: xs) cur := by
            simp [spLookup, nat_mod_eq, (nat_beq_iff _ _).mpr hct.symm]
          have htail : ∑ t ∈ Finset.Ico (cur + 1) 40, wa[s]! * wb[t]! * spLookup (x :: xs) t *
                ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
                  spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v =
              ∑ t ∈ Finset.Ico (cur + 1) 40, wa[s]! * wb[t]! * spLookup xs t *
                ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
                  spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v := by
            apply Finset.sum_congr rfl; intro t ht
            have hne : Nat.beq (x % 64) t = false := nat_beq_false_of_ne (by have := (Finset.mem_Ico.mp ht).1; omega)
            simp [spLookup, nat_mod_eq, hne]
          have hih := fun acc' => ih (cur + 1) xs rbcs rbes acc' (by simp at hlen; omega) (by simpa using hlbc) (by simpa using hlbe)
            (by rw [← hct] at hvrab; exact hvrab.2)
            (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hwb' (j + 1) (by simp; omega))
            (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbc' (j + 1) (by simp; omega))
            (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbe' (j + 1) (by simp; omega))
          by_cases hu0 : Nat.land (rowMask (sac[s]!)) (rowMask (sbcW[cur]!)) = 0
          · rw [(nat_beq_iff _ _).mpr hu0, hih acc, hsplit, Finset.sum_union hd, Finset.sum_singleton, htail]
            have hz : ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
                spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[cur]!) u * spLookup (sbeW[cur]!) v * spLookup (fceSp[u]!) v = 0 := by
              apply Finset.sum_eq_zero; intro u _
              have hp0 := rowMask_land_zero_imp (spRowValid_imp_colsSorted (hvsac s hs)) (hvsbc cur hcur_lt) hu0 u
              apply Finset.sum_eq_zero; intro v _
              calc spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[cur]!) u * spLookup (sbeW[cur]!) v * spLookup (fceSp[u]!) v
                  = (spLookup (sac[s]!) u * spLookup (sbcW[cur]!) u) * (spLookup (sae[s]!) v * spLookup (sbeW[cur]!) v * spLookup (fceSp[u]!) v) := by ring
                _ = 0 := by rw [hp0, zero_mul]
            rw [hz, mul_zero, zero_add]
          · rw [nat_beq_false_of_ne hu0]
            by_cases hv0 : Nat.land (rowMask (sae[s]!)) (rowMask (sbeW[cur]!)) = 0
            · rw [(nat_beq_iff _ _).mpr hv0, hih acc, hsplit, Finset.sum_union hd, Finset.sum_singleton, htail]
              have hz : ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
                  spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[cur]!) u * spLookup (sbeW[cur]!) v * spLookup (fceSp[u]!) v = 0 := by
                apply Finset.sum_eq_zero; intro u _
                apply Finset.sum_eq_zero; intro v _
                have hp0 := rowMask_land_zero_imp (spRowValid_imp_colsSorted (hvsae s hs)) (hvsbe cur hcur_lt) hv0 v
                calc spLookup (sac[s]!) u * spLookup (sae[s]!) v * spLookup (sbcW[cur]!) u * spLookup (sbeW[cur]!) v * spLookup (fceSp[u]!) v
                    = (spLookup (sae[s]!) v * spLookup (sbeW[cur]!) v) * (spLookup (sac[s]!) u * spLookup (sbcW[cur]!) u * spLookup (fceSp[u]!) v) := by ring
                  _ = 0 := by rw [hp0, zero_mul]
              rw [hz, mul_zero, zero_add]
            · rw [nat_beq_false_of_ne hv0]
              dsimp only
              rw [hpair_eval s hs cur hcur_lt, hxshr, hih, hsplit, Finset.sum_union hd, Finset.sum_singleton, htail]
              ring
        · rw [nat_beq_false_of_ne hct]
          have hv_next : spRowValid (cur + 1) (x :: xs) = true := by
            simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
            exact ⟨⟨⟨⟨by omega, hvrab.1.1.1.2⟩, hvrab.1.1.2⟩, hvrab.1.2⟩, hvrab.2⟩
          rw [ih (cur + 1) (x :: xs) rbcs rbes acc (by simp at hlen; omega) (by simpa using hlbc) (by simpa using hlbe) hv_next
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hwb' (j + 1) (by simp; omega))
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbc' (j + 1) (by simp; omega))
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbe' (j + 1) (by simp; omega)),
              hsplit, Finset.sum_union hd, Finset.sum_singleton,
              spLookup_eq_zero_of_lt hv_next (Nat.lt_succ_self cur), mul_zero, zero_mul, zero_add]
  have houter : ∀ (m off : ℕ) (was : List ℕ) (rabs : List (List ℕ))
      (racs raes : List (ℕ × List (ℕ × ℕ))) (acc : ℕ),
      off + m = 40 → was.length = m → rabs.length = m → racs.length = m → raes.length = m →
      (∀ j < m, was[j]! = wa[off + j]!) → (∀ j < m, rabs[j]! = sab[off + j]!) →
      (∀ j < m, racs[j]! = sacM[off + j]!) → (∀ j < m, raes[j]! = saeM[off + j]!) →
      k4OutM2 cALL wb sbcM sbeM was rabs racs raes acc =
        acc + ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range 40,
          wa[off + j]! * wb[t]! * spLookup (sab[off + j]!) t *
            ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
              spLookup (sac[off + j]!) u * spLookup (sae[off + j]!) v *
              spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v := by
    intro m; induction m with
    | zero =>
      intro off was rabs racs raes acc _ h1 _ _ _ _ _ _ _
      rcases was with _ | _
      · simp [k4OutM2]
      · simp at h1
    | succ m ih =>
      intro off was rabs racs raes acc hom h1 h2 h3 h4 hwa' hab' hac' hae'
      rcases was with _ | ⟨w, ws⟩
      · simp at h1
      rcases rabs with _ | ⟨rab, rabs'⟩
      · simp at h2
      rcases racs with _ | ⟨⟨m_ac, rac⟩, racs'⟩
      · simp at h3
      rcases raes with _ | ⟨⟨m_ae, rae⟩, raes'⟩
      · simp at h4
      have hoff : off < 40 := by omega
      have hw0 : w = wa[off]! := by simpa using hwa' 0 (by omega)
      have hab0 : rab = sab[off]! := by simpa using hab' 0 (by omega)
      have hac0 : (m_ac, rac) = (rowMask (sac[off]!), unpackL 96 (sac[off]!)) := by
        have := hac' 0 (by omega)
        simpa [sacM, List.getElem!_eq_getElem?_getD, hsac, hoff] using this
      have hae0 : (m_ae, rae) = (rowMask (sae[off]!), unpackL 3840 (sae[off]!)) := by
        have := hae' 0 (by omega)
        simpa [saeM, List.getElem!_eq_getElem?_getD, hsae, hoff] using this
      have hm_ac : m_ac = rowMask (sac[off]!) := congrArg Prod.fst hac0
      have hrac : rac = unpackL 96 (sac[off]!) := congrArg Prod.snd hac0
      have hm_ae : m_ae = rowMask (sae[off]!) := congrArg Prod.fst hae0
      have hrae : rae = unpackL 3840 (sae[off]!) := congrArg Prod.snd hae0
      have hih := fun acc' => ih (off + 1) ws rabs' racs' raes' acc' (by omega) (by simpa using h1)
        (by simpa using h2) (by simpa using h3) (by simpa using h4)
        (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hwa' (j + 1) (by omega))
        (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hab' (j + 1) (by omega))
        (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hac' (j + 1) (by omega))
        (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hae' (j + 1) (by omega))
      have hcong : ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range 40, wa[off + (j + 1)]! * wb[t]! * spLookup (sab[off + (j + 1)]!) t *
            ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
              spLookup (sac[off + (j + 1)]!) u * spLookup (sae[off + (j + 1)]!) v *
              spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v =
          ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range 40, wa[off + 1 + j]! * wb[t]! * spLookup (sab[off + 1 + j]!) t *
            ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
              spLookup (sac[off + 1 + j]!) u * spLookup (sae[off + 1 + j]!) v *
              spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v := by
        apply Finset.sum_congr rfl; intro j _; rw [show off + (j + 1) = off + 1 + j by omega]
      unfold k4OutM2; dsimp only
      rw [hm_ac, hrac, hm_ae, hrae]
      by_cases hmac0 : rowMask (sac[off]!) = 0
      · rw [(nat_beq_iff _ _).mpr hmac0]; dsimp only
        rw [hih acc]
        conv_rhs => rw [Finset.sum_range_succ']
        have hz : ∑ t ∈ Finset.range 40, wa[off]! * wb[t]! * spLookup (sab[off]!) t *
            ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
              spLookup (sac[off]!) u * spLookup (sae[off]!) v * spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v = 0 := by
          apply Finset.sum_eq_zero; intro t _
          have hu0 := rowMask_zero_imp (spRowValid_imp_colsSorted (hvsac off hoff)) hmac0
          simp only [hu0, zero_mul, Finset.sum_const_zero, mul_zero]
        simp only [hz, hcong, add_zero]
      · rw [nat_beq_false_of_ne hmac0]
        by_cases hmae0 : rowMask (sae[off]!) = 0
        · rw [(nat_beq_iff _ _).mpr hmae0]; dsimp only
          rw [hih acc]
          conv_rhs => rw [Finset.sum_range_succ']
          have hz : ∑ t ∈ Finset.range 40, wa[off]! * wb[t]! * spLookup (sab[off]!) t *
              ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
                spLookup (sac[off]!) u * spLookup (sae[off]!) v * spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * spLookup (fceSp[u]!) v = 0 := by
            apply Finset.sum_eq_zero; intro t _
            have hv0 := rowMask_zero_imp (spRowValid_imp_colsSorted (hvsae off hoff)) hmae0
            simp only [hv0, mul_zero, zero_mul, Finset.sum_const_zero]
          simp only [hz, hcong, add_zero]
        · rw [nat_beq_false_of_ne hmae0]
          cases rab with
          | nil =>
            dsimp only; rw [hih acc]; conv_rhs => rw [Finset.sum_range_succ']
            simp only [← hab0, spLookup, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; rw [hcong]
          | cons r1 rs1 =>
            dsimp only
            simp only [forceNat_eq, hw0, hab0]
            have hi := hinner off hoff 0 wb (sab[off]!) sbcM sbeM acc (by omega)
              (by simp [sbcM, hsbc, hwb]) (by simp [sbeM, hsbe, hwb])
              (hvsab off hoff) (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)
            simp only [Nat.Ico_zero_eq_range] at hi
            rw [hi, hih]; conv_rhs => rw [Finset.sum_range_succ']
            simp only [Nat.add_zero]; rw [hcong]; ring
  unfold evalMacroK4_20
  rw [hpack, unpackMatMask_spec, unpackMatMask_spec, unpackMatMask_spec, unpackMatMask_spec]
  simp only [forceNat_eq, forceNatList_eq, forceMaskMat_eq]
  rw [houter 40 0 wa sab sacM saeM 0 rfl hwa hsab (by simp [sacM, hsac]) (by simp [saeM, hsae])
    (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp), zero_add]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring

theorem evalK4Task20_eq (a b c e : Fin 192)
    (hab : a < b) (hbc : b < c) (hce : c < e)
    (hfab : isFrac a.val b.val = true) (hfac : isFrac a.val c.val = true)
    (hfae : isFrac a.val e.val = true) (hfbc : isFrac b.val c.val = true)
    (hfbe : isFrac b.val e.val = true) (hfce : isFrac c.val e.val = true)
    (hce_cov : edgeId c.val e.val ∈ allCeEdges)
    (hbc_cov : edgeId b.val c.val ∈ allSpwEdges)
    (hbe_cov : edgeId b.val e.val ∈ allSpwEdges) :
    evalK4Task20 (a.val, b.val, c.val, e.val) = evalK4Task (a.val, b.val, c.val, e.val) := by
  have eab := (macro_graph_props a.val b.val a.isLt b.isLt).2.2.2.2 hab hfab
  have eac := (macro_graph_props a.val c.val a.isLt c.isLt).2.2.2.2 (lt_trans hab hbc) hfac
  have eae := (macro_graph_props a.val e.val a.isLt e.isLt).2.2.2.2 (lt_trans (lt_trans hab hbc) hce) hfae
  have ebc := (macro_graph_props b.val c.val b.isLt c.isLt).2.2.2.2 hbc hfbc
  have ebe := (macro_graph_props b.val e.val b.isLt e.isLt).2.2.2.2 (lt_trans hbc hce) hfbe
  have ece := (macro_graph_props c.val e.val c.isLt e.isLt).2.2.2.2 hce hfce
  have cab := all_blocks_certified (edgeId a.val b.val) eab.1; rw [eab.2] at cab
  have cac := all_blocks_certified (edgeId a.val c.val) eac.1; rw [eac.2] at cac
  have cae := all_blocks_certified (edgeId a.val e.val) eae.1; rw [eae.2] at cae
  have cbc := all_blocks_certified (edgeId b.val c.val) ebc.1; rw [ebc.2] at cbc
  have cbe := all_blocks_certified (edgeId b.val e.val) ebe.1; rw [ebe.2] at cbe
  have cce := all_blocks_certified (edgeId c.val e.val) ece.1; rw [ece.2] at cce
  have sab := certBlockFull_spec _ _ (W_q_spec a.val a.isLt).1 (W_q_spec b.val b.isLt).1 _ _ _ _ _ _ _ cab
  have sac := certBlockFull_spec _ _ (W_q_spec a.val a.isLt).1 (W_q_spec c.val c.isLt).1 _ _ _ _ _ _ _ cac
  have sae := certBlockFull_spec _ _ (W_q_spec a.val a.isLt).1 (W_q_spec e.val e.isLt).1 _ _ _ _ _ _ _ cae
  have sbc := certBlockFull_spec _ _ (W_q_spec b.val b.isLt).1 (W_q_spec c.val c.isLt).1 _ _ _ _ _ _ _ cbc
  have sbe := certBlockFull_spec _ _ (W_q_spec b.val b.isLt).1 (W_q_spec e.val e.isLt).1 _ _ _ _ _ _ _ cbe
  have sce := certBlockFull_spec _ _ (W_q_spec c.val c.isLt).1 (W_q_spec e.val e.isLt).1 _ _ _ _ _ _ _ cce
  have hwc := all_spw_certified (edgeId b.val c.val) hbc_cov; rw [ebc.2] at hwc
  have hwe := all_spw_certified (edgeId b.val e.val) hbe_cov; rw [ebe.2] at hwe
  have hspbc := checkSpWMat_spec (W_q c.val) (W_q_spec c.val c.isLt).1 (spBlock (edgeId b.val c.val))
    (spW (edgeId b.val c.val)) (fun s hs => sbc.2.2.2.2.2.2.2.1 s (by omega)) hwc.2
  have hspbe := checkSpWMat_spec (W_q e.val) (W_q_spec e.val e.isLt).1 (spBlock (edgeId b.val e.val))
    (spW (edgeId b.val e.val)) (fun s hs => sbe.2.2.2.2.2.2.2.1 s (by omega)) hwe.2
  have h20 : evalK4Task20 (a.val, b.val, c.val, e.val) = k4MacroSum a b c e := by
    unfold evalK4Task20; dsimp only
    rw [evalMacroK4_20_spec (W_q a.val) (W_q b.val)
        (spBlock (edgeId a.val b.val)) (spBlock (edgeId a.val c.val)) (spBlock (edgeId a.val e.val))
        (spW (edgeId b.val c.val)) (spW (edgeId b.val e.val)) (spBlock (edgeId c.val e.val))
        (W_q_spec a.val a.isLt).1 (W_q_spec b.val b.isLt).1
        sab.1 sac.1 sae.1 (by omega) (by omega) sce.1
        sab.2.2.2.2.2.2.2.1 sac.2.2.2.2.2.2.2.1 sae.2.2.2.2.2.2.2.1
        (fun t ht => (hspbc.2 t (by omega)).1) (fun t ht => (hspbe.2 t (by omega)).1)
        sce.2.2.2.2.2.2.2.1
        (fun t ht u hu => by
          rw [(hspbc.2 t (by omega)).2 u hu]
          exact Nat.mul_le_mul ((W_q_spec c.val c.isLt).2.2 u hu) (sbc.2.2.2.2.2.2.2.2.1 t ht u))]
    unfold k4MacroSum
    rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s0 _
    rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s1 _
    rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s2 _
    rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s3 _
    rw [(hspbc.2 s1.val (by omega)).2 s2.val s2.isLt, (hspbe.2 s1.val (by omega)).2 s3.val s3.isLt]
    have hf1 : Fb89a a b s0 s1 = spLookup ((spBlock (edgeId a.val b.val))[s0.val]!) s1.val := by simp [Fb89a, hfab, hab]
    have hf2 : Fb89a a c s0 s2 = spLookup ((spBlock (edgeId a.val c.val))[s0.val]!) s2.val := by simp [Fb89a, hfac, lt_trans hab hbc]
    have hf3 : Fb89a a e s0 s3 = spLookup ((spBlock (edgeId a.val e.val))[s0.val]!) s3.val := by simp [Fb89a, hfae, lt_trans (lt_trans hab hbc) hce]
    have hf4 : Fb89a b c s1 s2 = spLookup ((spBlock (edgeId b.val c.val))[s1.val]!) s2.val := by simp [Fb89a, hfbc, hbc]
    have hf5 : Fb89a b e s1 s3 = spLookup ((spBlock (edgeId b.val e.val))[s1.val]!) s3.val := by simp [Fb89a, hfbe, lt_trans hbc hce]
    have hf6 : Fb89a c e s2 s3 = spLookup ((spBlock (edgeId c.val e.val))[s2.val]!) s3.val := by simp [Fb89a, hfce, hce]
    simp only [hf1, hf2, hf3, hf4, hf5, hf6, w89a]; ring
  rw [h20, evalK4Task_spec a b c e hab hbc hce hfab hfac hfae hfbc hfbe hfce hce_cov hbc_cov hbe_cov]

lemma evalK4List20_spec :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      evalK4List20 ts acc = acc + (ts.map evalK4Task20).sum
  | [], acc => by simp [evalK4List20]
  | t :: ts, acc => by
    simp only [evalK4List20, forceNat_eq, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalK4List20_spec ts]; ring

end RamseyK4Certs
