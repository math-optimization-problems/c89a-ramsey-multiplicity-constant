module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RamseyK4Certs.KernelSoundnessAccelCore


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators
open RamseyK4Certs.Accel
open RamseyK4Certs.WitnessData
open RamseyK4Certs.WitnessData.MacroAccelDataB
open RamseyK4Certs.WitnessData.MacroAccelDataR
open RamseyK4Certs.WitnessData.MacroAccelDataS1
open RamseyK4Certs.Eval.LowerChecks
open RamseyK4Certs.Eval.LowerMacro
open RamseyK4Certs.Eval.EGCommon


private def mask4Word (useRed : Bool) (a : ℕ) : ℕ → ℕ
  | 0 => (mask4C useRed a).1
  | 1 => (mask4C useRed a).2.1
  | 2 => (mask4C useRed a).2.2.1
  | _ => (mask4C useRed a).2.2.2

private def wm30Bucket : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0 => wm30_0
  | 1 => wm30_1
  | 2 => wm30_2
  | _ => wm30_3

private def wm71Bucket : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => wm71_0
  | 1 => wm71_1
  | 2 => wm71_2
  | _ => wm71_3

private lemma fwSum_eq_zero_of_not_frac (a b : Fin 192) (s : Fin 40)
    (hf : isFrac a.val b.val = false) : fwSum w89a Fb89a a b s = 0 := by
  unfold fwSum
  exact Finset.sum_eq_zero fun t _ => by rw [Fb89a_eq_zero_of_not_frac a b s t hf, mul_zero]

private lemma s1Sum_eq_zero_of_not_frac (a b : Fin 192)
    (hf : isFrac a.val b.val = false) : s1Sum w89a Fb89a a b = 0 := by
  unfold s1Sum
  exact Finset.sum_eq_zero fun s _ => by rw [fwSum_eq_zero_of_not_frac a b s hf, mul_zero]

private lemma mask4Word_bit (useRed : Bool) (a : Fin 192) (b i : ℕ)
    (hb : b < 4) (hlo : 48 * b ≤ i) (hhi : i < 48 * b + 48) :
    ((mask4Word useRed a.val b) / 2 ^ (i - 48 * b)) % 2 = C_of_bool useRed a ⟨i, by omega⟩ := by
  have hm := mask4C_spec useRed a.val i a.isLt (by omega)
  rw [← hm]
  unfold getBit4
  simp only [nat_ble_iff, nat_mod_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow]
  rcases b with _ | _ | _ | _ | b'
  · have h1 : i ≤ 47 := by omega
    have h2 : i ≤ 95 := by omega
    simp only [mask4Word, h1, h2, ite_true, show i - 48 * 0 = i from Nat.sub_zero i]
  · have h1 : ¬ i ≤ 47 := by omega
    have h2 : i ≤ 95 := by omega
    simp only [mask4Word, h1, h2, ite_false, ite_true, show i - 48 * 1 = Nat.sub i 48 from rfl]
  · have h1 : ¬ i ≤ 47 := by omega
    have h2 : ¬ i ≤ 95 := by omega
    have h3 : i ≤ 143 := by omega
    simp only [mask4Word, h1, h2, h3, ite_false, ite_true, show i - 48 * 2 = Nat.sub i 96 from rfl]
  · have h1 : ¬ i ≤ 47 := by omega
    have h2 : ¬ i ≤ 95 := by omega
    have h3 : ¬ i ≤ 143 := by omega
    simp only [mask4Word, h1, h2, h3, ite_false, show i - 48 * 3 = Nat.sub i 144 from rfl]
  · omega

private lemma checkWm30Bucket_spec :
    ∀ (idx p2 p30 : ℕ) (ls : List (ℕ × ℕ × ℕ × ℕ)),
      checkWm30Bucket idx p2 p30 ls = true →
      ∀ j < ls.length,
        ls[j]! = (idx + j, p2 * 2 ^ j, W_macro (idx + j), W_macro (idx + j) * (p30 * B30 ^ j))
  | _, _, _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx, p2, p30, (i, q2, w, wp) :: rest, hchk, j, hj => by
    simp only [checkWm30Bucket, Bool.and_eq_true, nat_beq_iff, nat_add_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hi, hq2⟩, hw⟩, hwp⟩, hrest⟩
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero, Nat.add_zero, pow_zero, mul_one]
      exact Prod.ext hi (Prod.ext hq2 (Prod.ext hw (by rw [hwp, hw])))
    | succ j' =>
      simp only [List.length_cons] at hj
      have ih := checkWm30Bucket_spec (idx + 1) (p2 * 2) (p30 * B30) rest hrest j' (Nat.lt_of_succ_lt_succ hj)
      simp only [List.getElem!_cons_succ, ih]
      refine Prod.ext (by omega) (Prod.ext ?_ (Prod.ext (congrArg W_macro (by omega)) ?_))
      · rw [pow_succ']; ring
      · rw [show idx + 1 + j' = idx + (j' + 1) by omega, pow_succ']; ring

private lemma wm30_bucket_eq (b : ℕ) (ls : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ)
    (hlen : ls.length = 48) (hchk : checkWm30Bucket (48 * b) 1 c ls = true)
    (h0 : (ls[0]!).2.2.2 = W_macro (48 * b) * B30 ^ (48 * b))
    (hpos : 0 < W_macro (48 * b)) :
    ∀ j < 48,
      ls[j]! = (48 * b + j, 2 ^ j, W_macro (48 * b + j), W_macro (48 * b + j) * B30 ^ (48 * b + j)) := by
  have he0 := checkWm30Bucket_spec (48 * b) 1 c ls hchk 0 (by omega)
  have hmc : W_macro (48 * b) * c = W_macro (48 * b) * B30 ^ (48 * b) := by
    have h1 : (ls[0]!).2.2.2 = W_macro (48 * b) * c := by simpa using congrArg (fun q => q.2.2.2) he0
    exact h1.symm.trans h0
  have hc : c = B30 ^ (48 * b) := Nat.eq_of_mul_eq_mul_left hpos hmc
  intro j hj
  have he := checkWm30Bucket_spec (48 * b) 1 c ls hchk j (by omega)
  rw [he, hc, one_mul, ← pow_add]

private lemma wm30_all_spec (b : ℕ) (hb : b < 4) :
    (wm30Bucket b).length = 48 ∧
    ∀ j < 48, (wm30Bucket b)[j]! =
      (48 * b + j, 2 ^ j, W_macro (48 * b + j), W_macro (48 * b + j) * B30 ^ (48 * b + j)) := by
  have h := thm_checkWm30
  unfold checkWm30All at h
  simp only [Bool.and_eq_true, nat_beq_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩
  rcases b with _ | _ | _ | _ | b'
  · refine ⟨hl0, wm30_bucket_eq 0 wm30_0 1 hl0 hc0 ?_ (by decide)⟩
    have := checkWm30Bucket_spec 0 1 1 wm30_0 hc0 0 (by omega)
    simpa using congrArg (fun q => q.2.2.2) this
  · have h1ex : ∃ c, checkWm30Bucket 48 1 c wm30_1 = true := ⟨_, hc1⟩
    rcases h1ex with ⟨c1, hc1'⟩
    exact ⟨hl1, wm30_bucket_eq 1 wm30_1 c1 hl1 hc1' (by decide +kernel) (by decide)⟩
  · have h2ex : ∃ c, checkWm30Bucket 96 1 c wm30_2 = true := ⟨_, hc2⟩
    rcases h2ex with ⟨c2, hc2'⟩
    exact ⟨hl2, wm30_bucket_eq 2 wm30_2 c2 hl2 hc2' (by decide +kernel) (by decide)⟩
  · have h3ex : ∃ c, checkWm30Bucket 144 1 c wm30_3 = true := ⟨_, hc3⟩
    rcases h3ex with ⟨c3, hc3'⟩
    exact ⟨hl3, wm30_bucket_eq 3 wm30_3 c3 hl3 hc3' (by decide +kernel) (by decide)⟩
  · omega

private lemma checkWm71Bucket_spec :
    ∀ (idx p2 p71 : ℕ) (ls : List (ℕ × ℕ × ℕ)),
      checkWm71Bucket idx p2 p71 ls = true →
      ∀ j < ls.length, ls[j]! = (idx + j, p2 * 2 ^ j, p71 * B71 ^ j)
  | _, _, _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx, p2, p71, (i, q2, q71) :: rest, hchk, j, hj => by
    simp only [checkWm71Bucket, Bool.and_eq_true, nat_beq_iff, nat_add_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨hi, hq2⟩, hq71⟩, hrest⟩
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero, Nat.add_zero, pow_zero, mul_one]
      exact Prod.ext hi (Prod.ext hq2 hq71)
    | succ j' =>
      simp only [List.length_cons] at hj
      have ih := checkWm71Bucket_spec (idx + 1) (p2 * 2) (p71 * B71) rest hrest j' (Nat.lt_of_succ_lt_succ hj)
      simp only [List.getElem!_cons_succ, ih]
      refine Prod.ext (by omega) (Prod.ext ?_ ?_)
      · rw [pow_succ']; ring
      · rw [pow_succ']; ring

private lemma wm71_bucket_eq (b : ℕ) (ls : List (ℕ × ℕ × ℕ)) (c : ℕ)
    (hlen : ls.length = 48) (hchk : checkWm71Bucket (48 * b) 1 c ls = true)
    (h0 : (ls[0]!).2.2 = B71 ^ (48 * b)) :
    ∀ j < 48, ls[j]! = (48 * b + j, 2 ^ j, B71 ^ (48 * b + j)) := by
  have he0 := checkWm71Bucket_spec (48 * b) 1 c ls hchk 0 (by omega)
  have hc : c = B71 ^ (48 * b) := by
    have h1 : (ls[0]!).2.2 = c := by simpa using congrArg (fun q => q.2.2) he0
    exact h1.symm.trans h0
  intro j hj
  have he := checkWm71Bucket_spec (48 * b) 1 c ls hchk j (by omega)
  rw [he, hc, one_mul, ← pow_add]

private lemma wm71_all_spec (b : ℕ) (hb : b < 4) :
    (wm71Bucket b).length = 48 ∧
    ∀ j < 48, (wm71Bucket b)[j]! = (48 * b + j, 2 ^ j, B71 ^ (48 * b + j)) := by
  have h := thm_checkWm71
  unfold checkWm71All at h
  simp only [Bool.and_eq_true, nat_beq_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩
  rcases b with _ | _ | _ | _ | b'
  · refine ⟨hl0, wm71_bucket_eq 0 wm71_0 1 hl0 hc0 ?_⟩
    have := checkWm71Bucket_spec 0 1 1 wm71_0 hc0 0 (by omega)
    simpa using congrArg (fun q => q.2.2) this
  · have h1ex : ∃ c, checkWm71Bucket 48 1 c wm71_1 = true := ⟨_, hc1⟩
    rcases h1ex with ⟨c1, hc1'⟩
    exact ⟨hl1, wm71_bucket_eq 1 wm71_1 c1 hl1 hc1' (by decide +kernel)⟩
  · have h2ex : ∃ c, checkWm71Bucket 96 1 c wm71_2 = true := ⟨_, hc2⟩
    rcases h2ex with ⟨c2, hc2'⟩
    exact ⟨hl2, wm71_bucket_eq 2 wm71_2 c2 hl2 hc2' (by decide +kernel)⟩
  · have h3ex : ∃ c, checkWm71Bucket 144 1 c wm71_3 = true := ⟨_, hc3⟩
    rcases h3ex with ⟨c3, hc3'⟩
    exact ⟨hl3, wm71_bucket_eq 3 wm71_3 c3 hl3 hc3' (by decide +kernel)⟩
  · omega

private lemma hornerC30_spec (m0 m1 m2 m3 : ℕ) :
    ∀ (k acc : ℕ), k ≤ 192 →
      hornerC30 m0 m1 m2 m3 k acc =
        acc * B30 ^ k + ∑ i ∈ Finset.range k, getBit4F m0 m1 m2 m3 (192 - k + i) * B30 ^ (k - 1 - i)
  | 0, acc, _ => by simp [hornerC30]
  | k + 1, acc, hle => by
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    simp only [hornerC30, h192, nat_add_eq, nat_mul_eq]
    rw [hornerC30_spec m0 m1 m2 m3 k _ (by omega), Finset.sum_range_succ']
    have hcong : ∑ i ∈ Finset.range k, getBit4F m0 m1 m2 m3 (192 - k + i) * B30 ^ (k - 1 - i) =
        ∑ i ∈ Finset.range k, getBit4F m0 m1 m2 m3 (192 - (k + 1) + (i + 1)) * B30 ^ (k + 1 - 1 - (i + 1)) := by
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show 192 - (k + 1) + (i + 1) = 192 - k + i by omega,
          show k + 1 - 1 - (i + 1) = k - 1 - i by omega]
    rw [hcong, show k + 1 - 1 - 0 = k by omega, Nat.add_zero, pow_succ]; ring

private lemma checkCRow30_spec (useRed : Bool) :
    ∀ k ≤ 192, checkCRow30 useRed k = true →
      ∀ c : Fin 192, 192 - k ≤ c.val →
        cRow30 useRed c.val =
          polyEval B30 192 (fun j => if hj : j < 192 then C_of_bool useRed c ⟨191 - j, by omega⟩ else 0)
  | 0, _, _, c, hge => by omega
  | k + 1, hle, hchk, c, hge => by
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    simp only [checkCRow30, h192, Bool.and_eq_true, nat_beq_iff] at hchk
    by_cases hceq : c.val = 192 - (k + 1)
    · rw [hceq, ← hchk.1, hornerC30_spec _ _ _ _ 192 0 le_rfl, zero_mul, zero_add]
      unfold polyEval
      refine Finset.sum_bij (fun i _ => 191 - i)
        (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun j hj => ⟨191 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
        (fun i hi => by
          have hi' := Finset.mem_range.mp hi
          have hsub : 191 - i < 192 := by omega
          simp only [Nat.sub_self, zero_add, show 192 - 1 - i = 191 - i by omega, hsub, dite_true,
            show 191 - (191 - i) = i by omega]
          rw [getBit4F_eq_getBit4 _ _ _ _ i hi', ← hceq, mask4C_spec useRed c.val i c.isLt hi'])
    · exact checkCRow30_spec useRed k (by omega) hchk.2 c (by omega)

lemma cRow30_spec (useRed : Bool) (c : Fin 192) :
    cRow30 useRed c.val =
      polyEval B30 192 (fun j => if hj : j < 192 then C_of_bool useRed c ⟨191 - j, by omega⟩ else 0) :=
  checkCRow30_spec useRed 192 le_rfl (by cases useRed; exact thm_checkCRowB30; exact thm_checkCRowR30) c (Nat.zero_le _)

theorem kronecker_B30_dot (useRed : Bool) (c : Fin 192) (f : ℕ → ℕ)
    (hf : ∀ e < 192, f e ≤ W_macro e) :
    ((cRow30 useRed c.val * polyEval B30 192 f) / S191_30) % B30 =
      ∑ e : Fin 192, f e.val * C_of_bool useRed c e := by
  let g (j : ℕ) : ℕ := if hj : j < 192 then C_of_bool useRed c ⟨191 - j, by omega⟩ else 0
  have hB30pos : 0 < B30 := by rw [B30_eq]; positivity
  have hWTOT_lt : W_TOT < B30 := by decide
  have hbound : ∀ r < 192 + 192, cauchyCoeff 192 192 g f r < B30 := by
    intro r _
    unfold cauchyCoeff
    have hle1 : ∑ i ∈ Finset.range 192, (if i ≤ r ∧ r - i < 192 then g i * f (r - i) else 0) ≤
        ∑ i ∈ (Finset.range 192).filter (fun i => i ≤ r ∧ r - i < 192), W_macro (r - i) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum; intro i hi
      have hi' := Finset.mem_range.mp hi
      split_ifs with hcond
      · have hg1 : g i ≤ 1 := by simp only [g, hi', dite_true]; exact C_of_bool_le_one useRed c _
        calc g i * f (r - i) ≤ 1 * W_macro (r - i) := Nat.mul_le_mul hg1 (hf (r - i) hcond.2)
          _ = W_macro (r - i) := one_mul _
      · exact le_rfl
    have hle2 : ∑ i ∈ (Finset.range 192).filter (fun i => i ≤ r ∧ r - i < 192), W_macro (r - i) ≤
        ∑ e ∈ Finset.range 192, W_macro e := by
      have hinj : Set.InjOn (fun i => r - i) ((Finset.range 192).filter (fun i => i ≤ r ∧ r - i < 192)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
      rw [← Finset.sum_image (f := W_macro) hinj]
      refine Finset.sum_le_sum_of_subset ?_
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
    rw [sum_W_macro_eq_WTOT] at hle2
    exact lt_of_le_of_lt (le_trans hle1 hle2) hWTOT_lt
  rw [cRow30_spec useRed c, polyEval_mul, S191_30_eq,
      polyEval_digit B30 (192 + 192) 191 hB30pos (by omega) (cauchyCoeff 192 192 g f) hbound]
  unfold cauchyCoeff
  have hsum_rhs : (∑ e : Fin 192, f e.val * C_of_bool useRed c e) =
      ∑ e ∈ Finset.range 192, if he : e < 192 then f e * C_of_bool useRed c ⟨e, he⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun e _ => by simp [e.isLt]
  rw [hsum_rhs]
  refine Finset.sum_bij (fun i _ => 191 - i)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    (fun e he => ⟨191 - e, Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega), by have := Finset.mem_range.mp he; omega⟩)
    (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      have hcond : i ≤ 191 ∧ 191 - i < 192 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ite_true, g, hi', dite_true, mul_comm])

private lemma hornerS1_71_spec (c : Fin 192) :
    ∀ (k : ℕ) (nbs : List ℕ) (acc : ℕ),
      k ≤ 192 →
      nbs.Pairwise (· < ·) →
      (∀ y ∈ nbs, 192 - k ≤ y ∧ y < 192) →
      (∀ d : Fin 192, 192 - k ≤ d.val → (d.val ∈ nbs ↔ isFrac c.val d.val = true)) →
      hornerS1_71 c.val k nbs acc =
        acc * B71 ^ k + ∑ i ∈ Finset.range k,
          (if hi : 192 - k + i < 192 then s1Sum w89a Fb89a c ⟨192 - k + i, hi⟩ else 0) * B71 ^ (k - 1 - i)
  | 0, _, acc, _, _, _, _ => by simp [hornerS1_71]
  | k + 1, nbs, acc, hle, hpw, hbnd, hiff => by
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    have hdlt : 192 - (k + 1) < 192 := by omega
    let d0 : Fin 192 := ⟨192 - (k + 1), hdlt⟩
    have hcong : ∑ i ∈ Finset.range k,
          (if hi : 192 - k + i < 192 then s1Sum w89a Fb89a c ⟨192 - k + i, hi⟩ else 0) * B71 ^ (k - 1 - i) =
        ∑ i ∈ Finset.range k,
          (if hi : 192 - (k + 1) + (i + 1) < 192 then s1Sum w89a Fb89a c ⟨192 - (k + 1) + (i + 1), hi⟩ else 0) *
            B71 ^ (k + 1 - 1 - (i + 1)) := by
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 : 192 - (k + 1) + (i + 1) = 192 - k + i := by omega
      have h2 : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
      simp only [h1, h2]
    rcases nbs with _ | ⟨y, ys⟩
    · have hfd0 : isFrac c.val d0.val = false := by
        cases hf : isFrac c.val d0.val
        · rfl
        · have := (hiff d0 le_rfl).mpr hf; simp at this
      have hs0 : s1Sum w89a Fb89a c d0 = 0 := s1Sum_eq_zero_of_not_frac c d0 hfd0
      simp only [hornerS1_71, nat_mul_eq]
      rw [hornerS1_71_spec c k [] _ (by omega) List.Pairwise.nil (fun _ h => by simp at h)
            (fun d hd => by simpa using hiff d (by omega)),
          Finset.sum_range_succ', hcong]
      simp only [hdlt, dite_true, show (⟨192 - (k + 1), hdlt⟩ : Fin 192) = d0 from rfl,
        hs0, zero_mul, add_zero, pow_succ]
      ring
    · rw [List.pairwise_cons] at hpw
      have hy_ge : 192 - (k + 1) ≤ y := (hbnd y (by simp)).1
      simp only [hornerS1_71, h192, nat_add_eq, nat_mul_eq]
      by_cases hyd : y = 192 - (k + 1)
      · simp only [(nat_beq_iff _ _).mpr hyd, ↓reduceIte]
        have hf : isFrac c.val d0.val = true := (hiff d0 le_rfl).mp (by simp [d0, hyd])
        have hs1d : s1Dir c.val (192 - (k + 1)) = s1Sum w89a Fb89a c d0 :=
          (directed_tables_spec c d0 hf).2.2.2.2.2.2
        have hys_bnd : ∀ z ∈ ys, 192 - k ≤ z ∧ z < 192 := fun z hz =>
          ⟨by have := hpw.1 z hz; omega, (hbnd z (by simp [hz])).2⟩
        have hys_iff : ∀ d : Fin 192, 192 - k ≤ d.val → (d.val ∈ ys ↔ isFrac c.val d.val = true) := by
          intro d hd
          have hne : d.val ≠ y := by omega
          simpa [hne] using hiff d (by omega)
        rw [hornerS1_71_spec c k ys _ (by omega) hpw.2 hys_bnd hys_iff,
            Finset.sum_range_succ', hcong, hs1d]
        simp only [Nat.add_zero, hdlt, dite_true, show (⟨192 - (k + 1), hdlt⟩ : Fin 192) = d0 from rfl,
          show k + 1 - 1 - 0 = k by omega, pow_succ]
        ring
      · have hbf : Nat.beq y (192 - (k + 1)) = false := nat_beq_false_of_ne hyd
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hy_gt : 192 - (k + 1) < y := by omega
        have hd_nmem : d0.val ∉ y :: ys := by
          intro hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · dsimp only [d0] at h1; omega
          · have := hpw.1 d0.val h2; dsimp only [d0] at this; omega
        have hfd0 : isFrac c.val d0.val = false := by
          cases hf : isFrac c.val d0.val
          · rfl
          · exact absurd ((hiff d0 le_rfl).mpr hf) hd_nmem
        have hs0 : s1Sum w89a Fb89a c d0 = 0 := s1Sum_eq_zero_of_not_frac c d0 hfd0
        have hnb_bnd : ∀ z ∈ y :: ys, 192 - k ≤ z ∧ z < 192 := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | h2
          · exact ⟨by omega, (hbnd z (by simp)).2⟩
          · exact ⟨by have := hpw.1 z h2; omega, (hbnd z (by simp [h2])).2⟩
        rw [hornerS1_71_spec c k (y :: ys) _ (by omega) (List.pairwise_cons.mpr hpw) hnb_bnd
              (fun d hd => hiff d (by omega)),
            Finset.sum_range_succ', hcong]
        simp only [hdlt, dite_true, show (⟨192 - (k + 1), hdlt⟩ : Fin 192) = d0 from rfl,
          hs0, zero_mul, add_zero, pow_succ]
        ring

private lemma checkS1Row71_spec :
    ∀ k ≤ 192, checkS1Row71 k = true →
      ∀ c : Fin 192, 192 - k ≤ c.val →
        s1Row71 c.val =
          polyEval B71 192 (fun j => if hj : j < 192 then s1Sum w89a Fb89a c ⟨191 - j, by omega⟩ else 0)
  | 0, _, _, c, hge => by omega
  | k + 1, hle, hchk, c, hge => by
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    simp only [checkS1Row71, h192, Bool.and_eq_true, nat_beq_iff] at hchk
    by_cases hceq : c.val = 192 - (k + 1)
    · have hnb := nb_list_spec c.val c.isLt
      rw [hceq, ← hchk.1, ← hceq,
          hornerS1_71_spec c 192 (nb_list c.val) 0 le_rfl hnb.1
            (fun y hy => ⟨Nat.zero_le _, hnb.2.1 y hy⟩)
            (fun d _ => hnb.2.2 d.val d.isLt),
          zero_mul, zero_add]
      unfold polyEval
      refine Finset.sum_bij (fun i _ => 191 - i)
        (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun j hj => ⟨191 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
        (fun i hi => by
          have hi' := Finset.mem_range.mp hi
          have hsub : 191 - i < 192 := by omega
          simp only [Nat.sub_self, zero_add, hi', dite_true, show 192 - 1 - i = 191 - i by omega,
            hsub, show 191 - (191 - i) = i by omega])
    · exact checkS1Row71_spec k (by omega) hchk.2 c (by omega)

lemma s1Row71_spec (c : Fin 192) :
    s1Row71 c.val =
      polyEval B71 192 (fun j => if hj : j < 192 then s1Sum w89a Fb89a c ⟨191 - j, by omega⟩ else 0) :=
  checkS1Row71_spec 192 le_rfl thm_checkS1Row71 c (Nat.zero_le _)

private def sumS1Nb (c : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => sumS1Nb c ds (Nat.add acc (s1Dir c d))

private def checkS1RowSumLt : Nat → Bool
  | 0 => true
  | k + 1 =>
    let c := Nat.sub 191 k
    Nat.ble (Nat.add (sumS1Nb c (nb_list c) 0) 1) B71 && checkS1RowSumLt k

private theorem thm_checkS1RowSumLt : checkS1RowSumLt 192 = true := by decide +kernel

private lemma sumS1Nb_spec (c : Fin 192) :
    ∀ (xs : List ℕ) (acc : ℕ), (∀ x ∈ xs, x < 192 ∧ isFrac c.val x = true) →
      sumS1Nb c.val xs acc = acc + (xs.map (fun d => if hd : d < 192 then s1Sum w89a Fb89a c ⟨d, hd⟩ else 0)).sum
  | [], acc, _ => by simp [sumS1Nb]
  | d :: ds, acc, hxs => by
    have hd := hxs d (by simp)
    have hdir := (directed_tables_spec c ⟨d, hd.1⟩ hd.2).2.2.2.2.2.2
    simp only [sumS1Nb, nat_add_eq, List.map_cons, List.sum_cons, hd.1, dite_true]
    rw [sumS1Nb_spec c ds _ (fun x hx => hxs x (by simp [hx])), hdir]; ring

private lemma checkS1RowSumLt_spec :
    ∀ k ≤ 192, checkS1RowSumLt k = true →
      ∀ c : Fin 192, 192 - k ≤ c.val → ∑ d : Fin 192, s1Sum w89a Fb89a c d < B71
  | 0, _, _, c, hge => by omega
  | k + 1, hle, hchk, c, hge => by
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    simp only [checkS1RowSumLt, h192, Bool.and_eq_true, nat_ble_iff, nat_add_eq] at hchk
    by_cases hceq : c.val = 192 - (k + 1)
    · have hnb := nb_list_spec c.val c.isLt
      have hsm := sumS1Nb_spec c (nb_list c.val) 0 (fun x hx => ⟨hnb.2.1 x hx, (hnb.2.2 x (hnb.2.1 x hx)).mp hx⟩)
      rw [zero_add, sum_nb_list_eq_univ c (fun d => s1Sum w89a Fb89a c d)
            (fun d hf => s1Sum_eq_zero_of_not_frac c d hf)] at hsm
      rw [← hceq, hsm] at hchk; omega
    · exact checkS1RowSumLt_spec k (by omega) hchk.2 c (by omega)

theorem kronecker_B71_dot (c : Fin 192) (f : ℕ → ℕ) (hf : ∀ d < 192, f d ≤ 1) :
    ((s1Row71 c.val * polyEval B71 192 f) / S191_71) % B71 =
      ∑ d : Fin 192, f d.val * s1Sum w89a Fb89a c d := by
  let g (j : ℕ) : ℕ := if hj : j < 192 then s1Sum w89a Fb89a c ⟨191 - j, by omega⟩ else 0
  have hB71pos : 0 < B71 := by rw [B71_eq]; positivity
  have hrow_lt : ∑ d : Fin 192, s1Sum w89a Fb89a c d < B71 :=
    checkS1RowSumLt_spec 192 le_rfl thm_checkS1RowSumLt c (Nat.zero_le _)
  have hbound : ∀ r < 192 + 192, cauchyCoeff 192 192 g f r < B71 := by
    intro r _
    unfold cauchyCoeff
    have hle : ∑ i ∈ Finset.range 192, (if i ≤ r ∧ r - i < 192 then g i * f (r - i) else 0) ≤
        ∑ i ∈ Finset.range 192, g i := by
      apply Finset.sum_le_sum; intro i _
      split_ifs with hcond
      · calc g i * f (r - i) ≤ g i * 1 := Nat.mul_le_mul_left _ (hf (r - i) hcond.2)
          _ = g i := mul_one _
      · exact Nat.zero_le _
    have hsum_g : ∑ i ∈ Finset.range 192, g i = ∑ d : Fin 192, s1Sum w89a Fb89a c d := by
      have hsum_d : (∑ d : Fin 192, s1Sum w89a Fb89a c d) =
          ∑ d ∈ Finset.range 192, if hd : d < 192 then s1Sum w89a Fb89a c ⟨d, hd⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ => by simp [d.isLt]
      rw [hsum_d]
      refine Finset.sum_bij (fun i _ => 191 - i)
        (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun d hd => ⟨191 - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), by have := Finset.mem_range.mp hd; omega⟩)
        (fun i hi => by
          have hi' := Finset.mem_range.mp hi
          have hsub : 191 - i < 192 := by omega
          simp only [g, hi', hsub, dite_true])
    rw [hsum_g] at hle
    exact lt_of_le_of_lt hle hrow_lt
  rw [s1Row71_spec c, polyEval_mul, S191_71_eq,
      polyEval_digit B71 (192 + 192) 191 hB71pos (by omega) (cauchyCoeff 192 192 g f) hbound]
  unfold cauchyCoeff
  have hsum_d : (∑ d : Fin 192, f d.val * s1Sum w89a Fb89a c d) =
      ∑ d ∈ Finset.range 192, if hd : d < 192 then f d * s1Sum w89a Fb89a c ⟨d, hd⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun d _ => by simp [d.isLt]
  rw [hsum_d]
  refine Finset.sum_bij (fun i _ => 191 - i)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    (fun d hd => ⟨191 - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), by have := Finset.mem_range.mp hd; omega⟩)
    (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      have hcond : i ≤ 191 ∧ 191 - i < 192 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ite_true, g, hi', dite_true, mul_comm])


private def Wm30Inv (b : ℕ) (ls : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (ls.map Prod.fst).Pairwise (· < ·) ∧
  ∀ q ∈ ls, 48 * b ≤ q.1 ∧ q.1 < 48 * b + 48 ∧ q.2.1 = 2 ^ (q.1 - 48 * b) ∧
            q.2.2.1 = W_macro q.1 ∧ q.2.2.2 = W_macro q.1 * B30 ^ q.1

private def Wm71Inv (b : ℕ) (ls : List (ℕ × ℕ × ℕ)) : Prop :=
  (ls.map Prod.fst).Pairwise (· < ·) ∧
  ∀ q ∈ ls, 48 * b ≤ q.1 ∧ q.1 < 48 * b + 48 ∧ q.2.1 = 2 ^ (q.1 - 48 * b) ∧ q.2.2 = B71 ^ q.1

private lemma wm30Bucket_inv (b : ℕ) (hb : b < 4) :
    Wm30Inv b (wm30Bucket b) ∧
    ∀ i, 48 * b ≤ i → i < 48 * b + 48 → i ∈ (wm30Bucket b).map Prod.fst := by
  have hspec := wm30_all_spec b hb
  have hget : ∀ j (hj : j < (wm30Bucket b).length),
      (wm30Bucket b)[j] = (48 * b + j, 2 ^ j, W_macro (48 * b + j), W_macro (48 * b + j) * B30 ^ (48 * b + j)) := by
    intro j hj
    have h1 := hspec.2 j (by omega)
    simpa [List.getElem!_eq_getElem?_getD, hj] using h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, hget i hi, hget j hj]; omega
  · intro q hq
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rw [hget j hj]
    exact ⟨by omega, by omega, by simp, rfl, rfl⟩
  · intro i hlo hhi
    rw [List.mem_map]
    refine ⟨(wm30Bucket b)[i - 48 * b]'(by omega), List.getElem_mem _, ?_⟩
    rw [hget (i - 48 * b) (by omega)]; dsimp only; omega

private lemma wm71Bucket_inv (b : ℕ) (hb : b < 4) :
    Wm71Inv b (wm71Bucket b) ∧
    ∀ i, 48 * b ≤ i → i < 48 * b + 48 → i ∈ (wm71Bucket b).map Prod.fst := by
  have hspec := wm71_all_spec b hb
  have hget : ∀ j (hj : j < (wm71Bucket b).length),
      (wm71Bucket b)[j] = (48 * b + j, 2 ^ j, B71 ^ (48 * b + j)) := by
    intro j hj
    have h1 := hspec.2 j (by omega)
    simpa [List.getElem!_eq_getElem?_getD, hj] using h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, hget i hi, hget j hj]; omega
  · intro q hq
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rw [hget j hj]
    exact ⟨by omega, by omega, by simp, rfl⟩
  · intro i hlo hhi
    rw [List.mem_map]
    refine ⟨(wm71Bucket b)[i - 48 * b]'(by omega), List.getElem_mem _, ?_⟩
    rw [hget (i - 48 * b) (by omega)]; dsimp only; omega

private lemma wm30Bucket_drop_inv (b k : ℕ) (hb : b < 4) (hk : k ≤ 48) :
    Wm30Inv b ((wm30Bucket b).drop k) ∧
    ∀ i, (i ∈ ((wm30Bucket b).drop k).map Prod.fst ↔ 48 * b + k ≤ i ∧ i < 48 * b + 48) := by
  have hspec := wm30_all_spec b hb
  have hget : ∀ j (hj : j < ((wm30Bucket b).drop k).length),
      ((wm30Bucket b).drop k)[j] =
        (48 * b + k + j, 2 ^ (k + j), W_macro (48 * b + k + j), W_macro (48 * b + k + j) * B30 ^ (48 * b + k + j)) := by
    intro j hj
    rw [List.length_drop] at hj
    rw [List.getElem_drop]
    have h1 := hspec.2 (k + j) (by omega)
    simpa [List.getElem!_eq_getElem?_getD, hspec.1, show k + j < 48 by omega,
           show 48 * b + (k + j) = 48 * b + k + j by omega] using h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, hget i hi, hget j hj]; omega
  · intro q hq
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rw [List.length_drop] at hj
    rw [hget j (by rw [List.length_drop]; exact hj)]
    exact ⟨by omega, by omega, by rw [show 48 * b + k + j - 48 * b = k + j by omega], rfl, rfl⟩
  · intro i
    constructor
    · intro hi
      rcases List.mem_map.mp hi with ⟨q, hq, rfl⟩
      rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
      rw [hget j hj]; rw [List.length_drop] at hj; dsimp only; omega
    · rintro ⟨hlo, hhi⟩
      rw [List.mem_map]
      refine ⟨((wm30Bucket b).drop k)[i - (48 * b + k)]'(by rw [List.length_drop]; omega), List.getElem_mem _, ?_⟩
      rw [hget (i - (48 * b + k)) (by rw [List.length_drop]; omega)]; dsimp only; omega

private lemma filterOne30_eq (aW : ℕ) :
    ∀ ls, filterOne30 aW ls = ls.filter (fun q => Nat.beq (Nat.mod (Nat.div aW q.2.1) 2) 1)
  | [] => rfl
  | (idx, p2, w, wp) :: rest => by
    simp only [filterOne30, List.filter_cons]
    split_ifs <;> simp [filterOne30_eq aW rest]

private lemma filterOne71_eq (aW : ℕ) :
    ∀ ls, filterOne71 aW ls = ls.filter (fun q => Nat.beq (Nat.mod (Nat.div aW q.2.1) 2) 1)
  | [] => rfl
  | (idx, p2, p71) :: rest => by
    simp only [filterOne71, List.filter_cons]
    split_ifs <;> simp [filterOne71_eq aW rest]

private lemma collectOne30C_eq {α : Type} (bW : ℕ) :
    ∀ (ls : List (ℕ × ℕ × ℕ × ℕ)) (xs : List (ℕ × ℕ)) (wSum uP : ℕ) (k : List (ℕ × ℕ) → ℕ → ℕ → α),
      let hit := ls.filter (fun q => Nat.beq (Nat.mod (Nat.div bW q.2.1) 2) 1)
      collectOne30C bW ls xs wSum uP k =
        k ((hit.map (fun q => (q.1, q.2.2.1))).reverse ++ xs)
          (wSum + (hit.map (fun q => q.2.2.1)).sum)
          (uP + (hit.map (fun q => q.2.2.2)).sum)
  | [], xs, wSum, uP, k => by simp [collectOne30C]
  | (idx, p2, w, wp) :: rest, xs, wSum, uP, k => by
    dsimp only
    simp only [collectOne30C, List.filter_cons]
    by_cases h : Nat.beq (Nat.mod (Nat.div bW p2) 2) 1 = true
    · simp only [h, ite_true, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.sum_cons, nat_add_eq]
      rw [collectOne30C_eq bW rest ((idx, w) :: xs) (wSum + w) (uP + wp) k]
      congr 1 <;> ring
    · have hf : Nat.beq (Nat.mod (Nat.div bW p2) 2) 1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      exact collectOne30C_eq bW rest xs wSum uP k

private lemma collectOne71C_eq {α : Type} (bW : ℕ) :
    ∀ (ls : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (uP : ℕ) (k : List ℕ → ℕ → α),
      let hit := ls.filter (fun q => Nat.beq (Nat.mod (Nat.div bW q.2.1) 2) 1)
      collectOne71C bW ls xs uP k =
        k ((hit.map Prod.fst).reverse ++ xs) (uP + (hit.map (fun q => q.2.2)).sum)
  | [], xs, uP, k => by simp [collectOne71C]
  | (idx, p2, p71) :: rest, xs, uP, k => by
    dsimp only
    simp only [collectOne71C, List.filter_cons]
    by_cases h : Nat.beq (Nat.mod (Nat.div bW p2) 2) 1 = true
    · simp only [h, ite_true, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.sum_cons, nat_add_eq]
      rw [collectOne71C_eq bW rest (idx :: xs) (uP + p71) k]
      congr 1; ring
    · have hf : Nat.beq (Nat.mod (Nat.div bW p2) 2) 1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      exact collectOne71C_eq bW rest xs uP k

private lemma sumWP30_eq (bW : ℕ) :
    ∀ (ls : List (ℕ × ℕ × ℕ × ℕ)) (uP : ℕ),
      sumWP30 bW ls uP =
        uP + ((ls.filter (fun q => Nat.beq (Nat.mod (Nat.div bW q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum
  | [], uP => by simp [sumWP30]
  | (idx, p2, w, wp) :: rest, uP => by
    simp only [sumWP30, List.filter_cons]
    by_cases h : Nat.beq (Nat.mod (Nat.div bW p2) 2) 1 = true
    · simp only [h, ite_true, List.map_cons, List.sum_cons, nat_add_eq]
      rw [sumWP30_eq bW rest (uP + wp)]; ring
    · have hf : Nat.beq (Nat.mod (Nat.div bW p2) 2) 1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      exact sumWP30_eq bW rest uP

private lemma sumQ30_spec (useRed : Bool) (uP : ℕ) :
    ∀ (xs : List (ℕ × ℕ)) (acc : ℕ),
      sumQ30 useRed uP xs acc =
        acc + (xs.map (fun p => p.2 * (((cRow30 useRed p.1 * uP) / S191_30) % B30))).sum
  | [], acc => by simp [sumQ30]
  | (c, wc) :: rest, acc => by
    simp only [sumQ30, forceNat_eq, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq,
      List.map_cons, List.sum_cons]
    rw [sumQ30_spec useRed uP rest]; ring

private lemma sumS1_71_spec (uP : ℕ) :
    ∀ (xs : List ℕ) (acc : ℕ),
      sumS1_71 uP xs acc = acc + (xs.map (fun c => ((s1Row71 c * uP) / S191_71) % B71)).sum
  | [], acc => by simp [sumS1_71]
  | c :: rest, acc => by
    simp only [sumS1_71, forceNat_eq, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq,
      List.map_cons, List.sum_cons]
    rw [sumS1_71_spec uP rest]; ring

private lemma sum_wm30_bucket_filter (useRed : Bool) (b : ℕ) (hb : b < 4)
    (ls : List (ℕ × ℕ × ℕ × ℕ)) (hinv : Wm30Inv b ls)
    (P : Fin 192 → Prop) [DecidablePred P]
    (hmem : ∀ x : Fin 192, x.val ∈ ls.map Prod.fst ↔ (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x))
    (v : Fin 192) (f : Fin 192 → ℕ) :
    let hit := ls.filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4Word useRed v.val b) q.2.1) 2) 1)
    (hit.map (fun q => if hq : q.1 < 192 then f ⟨q.1, hq⟩ else 0)).sum =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 192 => 48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x ∧ C_of_bool useRed v x = 1), f x := by
  dsimp only
  set hit := ls.filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4Word useRed v.val b) q.2.1) 2) 1)
  have hpw_hit : (hit.map Prod.fst).Pairwise (· < ·) := by
    have hsub : hit.Sublist ls := List.filter_sublist
    exact hinv.1.sublist (hsub.map Prod.fst)
  have hbnd_hit : ∀ x ∈ hit.map Prod.fst, x < 192 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have := hinv.2 q (List.mem_filter.mp hq).1; omega
  have hmem_hit : ∀ x : Fin 192, x.val ∈ hit.map Prod.fst ↔
      (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x ∧ C_of_bool useRed v x = 1) := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
      have hq' := List.mem_filter.mp hq
      have hqi := hinv.2 q hq'.1
      have hxin : x.val ∈ ls.map Prod.fst := List.mem_map.mpr ⟨q, hq'.1, hqx⟩
      have hpx := (hmem x).mp hxin
      have hbit := hq'.2
      rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
          mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1] at hbit
      have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
      rw [hxe] at hbit
      exact ⟨hpx.1, hpx.2.1, hpx.2.2, hbit⟩
    · rintro ⟨hlo, hhi, hpx, hcx⟩
      have hxin : x.val ∈ ls.map Prod.fst := (hmem x).mpr ⟨hlo, hhi, hpx⟩
      rcases List.mem_map.mp hxin with ⟨q, hql, hqx⟩
      have hqi := hinv.2 q hql
      rw [List.mem_map]
      refine ⟨q, List.mem_filter.mpr ⟨hql, ?_⟩, hqx⟩
      rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
          mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1]
      have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
      rw [hxe]; exact hcx
  have hmap_eq : (hit.map (fun q => if hq : q.1 < 192 then f ⟨q.1, hq⟩ else 0)).sum =
      ((hit.map Prod.fst).map (fun x => if hx : x < 192 then f ⟨x, hx⟩ else 0)).sum := by
    rw [List.map_map]; rfl
  rw [hmap_eq]
  exact list_sum_fin192_of_pairwise hpw_hit hbnd_hit _ hmem_hit f

private lemma sum_wm71_bucket_filter (useRed : Bool) (b : ℕ) (hb : b < 4)
    (ls : List (ℕ × ℕ × ℕ)) (hinv : Wm71Inv b ls)
    (P : Fin 192 → Prop) [DecidablePred P]
    (hmem : ∀ x : Fin 192, x.val ∈ ls.map Prod.fst ↔ (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x))
    (v : Fin 192) (f : Fin 192 → ℕ) :
    let hit := ls.filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4Word useRed v.val b) q.2.1) 2) 1)
    (hit.map (fun q => if hq : q.1 < 192 then f ⟨q.1, hq⟩ else 0)).sum =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 192 => 48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x ∧ C_of_bool useRed v x = 1), f x := by
  dsimp only
  set hit := ls.filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4Word useRed v.val b) q.2.1) 2) 1)
  have hpw_hit : (hit.map Prod.fst).Pairwise (· < ·) := hinv.1.sublist (List.filter_sublist.map Prod.fst)
  have hbnd_hit : ∀ x ∈ hit.map Prod.fst, x < 192 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have := hinv.2 q (List.mem_filter.mp hq).1; omega
  have hmem_hit : ∀ x : Fin 192, x.val ∈ hit.map Prod.fst ↔
      (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x ∧ C_of_bool useRed v x = 1) := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
      have hq' := List.mem_filter.mp hq
      have hqi := hinv.2 q hq'.1
      have hpx := (hmem x).mp (List.mem_map.mpr ⟨q, hq'.1, hqx⟩)
      have hbit := hq'.2
      rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
          mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1] at hbit
      have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
      rw [hxe] at hbit
      exact ⟨hpx.1, hpx.2.1, hpx.2.2, hbit⟩
    · rintro ⟨hlo, hhi, hpx, hcx⟩
      rcases List.mem_map.mp ((hmem x).mpr ⟨hlo, hhi, hpx⟩) with ⟨q, hql, hqx⟩
      have hqi := hinv.2 q hql
      rw [List.mem_map]
      refine ⟨q, List.mem_filter.mpr ⟨hql, ?_⟩, hqx⟩
      rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
          mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1]
      have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
      rw [hxe]; exact hcx
  have hmap_eq : (hit.map (fun q => if hq : q.1 < 192 then f ⟨q.1, hq⟩ else 0)).sum =
      ((hit.map Prod.fst).map (fun x => if hx : x < 192 then f ⟨x, hx⟩ else 0)).sum := by
    rw [List.map_map]; rfl
  rw [hmap_eq]
  exact list_sum_fin192_of_pairwise hpw_hit hbnd_hit _ hmem_hit f

private lemma filterOne30_inv (useRed : Bool) (b : ℕ) (hb : b < 4) (v : Fin 192)
    (ls : List (ℕ × ℕ × ℕ × ℕ)) (hinv : Wm30Inv b ls)
    (P : Fin 192 → Prop)
    (hmem : ∀ x : Fin 192, x.val ∈ ls.map Prod.fst ↔ (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x)) :
    Wm30Inv b (filterOne30 (mask4Word useRed v.val b) ls) ∧
    ∀ x : Fin 192, x.val ∈ (filterOne30 (mask4Word useRed v.val b) ls).map Prod.fst ↔
      (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x ∧ C_of_bool useRed v x = 1) := by
  rw [filterOne30_eq]
  refine ⟨⟨hinv.1.sublist (List.filter_sublist.map Prod.fst),
           fun q hq => hinv.2 q (List.mem_filter.mp hq).1⟩, ?_⟩
  intro x
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
    have hq' := List.mem_filter.mp hq
    have hqi := hinv.2 q hq'.1
    have hpx := (hmem x).mp (List.mem_map.mpr ⟨q, hq'.1, hqx⟩)
    have hbit := hq'.2
    rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
        mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1] at hbit
    have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
    rw [hxe] at hbit
    exact ⟨hpx.1, hpx.2.1, hpx.2.2, hbit⟩
  · rintro ⟨hlo, hhi, hpx, hcx⟩
    rcases List.mem_map.mp ((hmem x).mpr ⟨hlo, hhi, hpx⟩) with ⟨q, hql, hqx⟩
    have hqi := hinv.2 q hql
    rw [List.mem_map]
    refine ⟨q, List.mem_filter.mpr ⟨hql, ?_⟩, hqx⟩
    rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
        mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1]
    have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
    rw [hxe]; exact hcx

private lemma filterOne71_inv (useRed : Bool) (b : ℕ) (hb : b < 4) (v : Fin 192)
    (ls : List (ℕ × ℕ × ℕ)) (hinv : Wm71Inv b ls)
    (P : Fin 192 → Prop)
    (hmem : ∀ x : Fin 192, x.val ∈ ls.map Prod.fst ↔ (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x)) :
    Wm71Inv b (filterOne71 (mask4Word useRed v.val b) ls) ∧
    ∀ x : Fin 192, x.val ∈ (filterOne71 (mask4Word useRed v.val b) ls).map Prod.fst ↔
      (48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ P x ∧ C_of_bool useRed v x = 1) := by
  rw [filterOne71_eq]
  refine ⟨⟨hinv.1.sublist (List.filter_sublist.map Prod.fst),
           fun q hq => hinv.2 q (List.mem_filter.mp hq).1⟩, ?_⟩
  intro x
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
    have hq' := List.mem_filter.mp hq
    have hqi := hinv.2 q hq'.1
    have hpx := (hmem x).mp (List.mem_map.mpr ⟨q, hq'.1, hqx⟩)
    have hbit := hq'.2
    rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
        mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1] at hbit
    have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
    rw [hxe] at hbit
    exact ⟨hpx.1, hpx.2.1, hpx.2.2, hbit⟩
  · rintro ⟨hlo, hhi, hpx, hcx⟩
    rcases List.mem_map.mp ((hmem x).mpr ⟨hlo, hhi, hpx⟩) with ⟨q, hql, hqx⟩
    have hqi := hinv.2 q hql
    rw [List.mem_map]
    refine ⟨q, List.mem_filter.mpr ⟨hql, ?_⟩, hqx⟩
    rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, nat_beq_iff,
        mask4Word_bit useRed v b q.1 hb hqi.1 hqi.2.1]
    have hxe : (⟨q.1, by omega⟩ : Fin 192) = x := Fin.ext hqx
    rw [hxe]; exact hcx

private lemma sum_fin192_4buckets (f : Fin 192 → ℕ) (P : Fin 192 → Prop) [DecidablePred P] :
    (∑ x ∈ Finset.univ.filter (fun x : Fin 192 => 0 ≤ x.val ∧ x.val < 48 ∧ P x), f x) +
    (∑ x ∈ Finset.univ.filter (fun x : Fin 192 => 48 ≤ x.val ∧ x.val < 96 ∧ P x), f x) +
    (∑ x ∈ Finset.univ.filter (fun x : Fin 192 => 96 ≤ x.val ∧ x.val < 144 ∧ P x), f x) +
    (∑ x ∈ Finset.univ.filter (fun x : Fin 192 => 144 ≤ x.val ∧ x.val < 192 ∧ P x), f x) =
      ∑ x ∈ Finset.univ.filter P, f x := by
  have hd01 : Disjoint (Finset.univ.filter fun x : Fin 192 => 0 ≤ x.val ∧ x.val < 48 ∧ P x)
                       (Finset.univ.filter fun x : Fin 192 => 48 ≤ x.val ∧ x.val < 96 ∧ P x) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  have hd23 : Disjoint (Finset.univ.filter fun x : Fin 192 => 96 ≤ x.val ∧ x.val < 144 ∧ P x)
                       (Finset.univ.filter fun x : Fin 192 => 144 ≤ x.val ∧ x.val < 192 ∧ P x) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  have hd0123 : Disjoint
      ((Finset.univ.filter fun x : Fin 192 => 0 ≤ x.val ∧ x.val < 48 ∧ P x) ∪
       (Finset.univ.filter fun x : Fin 192 => 48 ≤ x.val ∧ x.val < 96 ∧ P x))
      ((Finset.univ.filter fun x : Fin 192 => 96 ≤ x.val ∧ x.val < 144 ∧ P x) ∪
       (Finset.univ.filter fun x : Fin 192 => 144 ≤ x.val ∧ x.val < 192 ∧ P x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  have hunion :
      ((Finset.univ.filter fun x : Fin 192 => 0 ≤ x.val ∧ x.val < 48 ∧ P x) ∪
       (Finset.univ.filter fun x : Fin 192 => 48 ≤ x.val ∧ x.val < 96 ∧ P x)) ∪
      ((Finset.univ.filter fun x : Fin 192 => 96 ≤ x.val ∧ x.val < 144 ∧ P x) ∪
       (Finset.univ.filter fun x : Fin 192 => 144 ≤ x.val ∧ x.val < 192 ∧ P x)) =
      Finset.univ.filter P := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hx := x.isLt
    constructor
    · rintro ((h | h) | (h | h)) <;> exact h.2.2
    · intro hp
      by_cases h1 : x.val < 48
      · exact Or.inl (Or.inl ⟨Nat.zero_le _, h1, hp⟩)
      · by_cases h2 : x.val < 96
        · exact Or.inl (Or.inr ⟨by omega, h2, hp⟩)
        · by_cases h3 : x.val < 144
          · exact Or.inr (Or.inl ⟨by omega, h3, hp⟩)
          · exact Or.inr (Or.inr ⟨by omega, hx, hp⟩)
  rw [add_assoc _ _ (∑ x ∈ Finset.univ.filter (fun x : Fin 192 => 144 ≤ x.val ∧ x.val < 192 ∧ P x), f x),
      ← Finset.sum_union hd01, ← Finset.sum_union hd23, ← Finset.sum_union hd0123, hunion]

private lemma polyEval_of_finset_W (S : Finset (Fin 192)) :
    ∑ e ∈ S, W_macro e.val * B30 ^ e.val =
      polyEval B30 192 (fun e => if he : e < 192 then if (⟨e, he⟩ : Fin 192) ∈ S then W_macro e else 0 else 0) := by
  unfold polyEval
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.is_lt, dite_true, Fin.eta, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

private lemma polyEval_of_finset_1 (S : Finset (Fin 192)) :
    ∑ e ∈ S, B71 ^ e.val =
      polyEval B71 192 (fun e => if he : e < 192 then if (⟨e, he⟩ : Fin 192) ∈ S then 1 else 0 else 0) := by
  unfold polyEval
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.is_lt, dite_true, Fin.eta, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)


private lemma finishH0Pair_spec (useRed : Bool) (a b : Fin 192) (hab : a ≤ b)
    (hcab : C_of_bool useRed a b = 1) (wb bSelfW p2b : ℕ)
    (hwb : wb = W_macro b.val)
    (hcbb : Nat.beq (Nat.mod (Nat.div bSelfW p2b) 2) 1 = decide (C_of_bool useRed b b = 1))
    (xs : List (ℕ × ℕ)) (wGt uP : ℕ)
    (S : Finset (Fin 192))
    (hS : S = Finset.univ.filter (fun c : Fin 192 => b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1))
    (hxs : ∀ g : ℕ → ℕ, (xs.map (fun p => p.2 * g p.1)).sum = ∑ c ∈ S, W_macro c.val * g c.val)
    (hwGt : wGt = ∑ c ∈ S, W_macro c.val)
    (huP : uP = ∑ e ∈ S, W_macro e.val * B30 ^ e.val) :
    finishH0Pair useRed a.val b.val wb bSelfW p2b xs wGt uP =
      ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
        ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
          mult4Nat a.val b.val c.val e.val *
            (W_macro c.val * W_macro e.val *
              (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
               C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) := by
  have hqGt : sumQ30 useRed uP xs 0 =
      ∑ c ∈ S, ∑ e ∈ S, W_macro c.val * W_macro e.val * C_of_bool useRed c e := by
    rw [sumQ30_spec, zero_add, hxs (fun c => ((cRow30 useRed c * uP) / S191_30) % B30), huP, polyEval_of_finset_W S]
    apply Finset.sum_congr rfl; intro c _
    rw [kronecker_B30_dot useRed c _ (fun e he => by simp only [he, dite_true]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]),
        Finset.mul_sum]
    simp only [Fin.is_lt, dite_true, Fin.eta, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun e : Fin 192 => e ∈ S) = S := by ext e; simp
    rw [hfilt]; apply Finset.sum_congr rfl; intro e _; ring
  have hsymS : ∑ c ∈ S, ∑ e ∈ S, W_macro c.val * W_macro e.val * C_of_bool useRed c e =
      (∑ c ∈ S, W_macro c.val * W_macro c.val * C_of_bool useRed c c) +
      2 * ∑ c ∈ S, ∑ e ∈ S.filter (fun e => c < e), W_macro c.val * W_macro e.val * C_of_bool useRed c e := by
    let F (c e : Fin 192) : ℕ := if c ∈ S ∧ e ∈ S then W_macro c.val * W_macro e.val * C_of_bool useRed c e else 0
    have hFs : ∀ c e, F c e = F e c := fun c e => by
      by_cases hc : c ∈ S <;> by_cases he : e ∈ S
      · simp only [F, hc, he, and_self, ite_true, C_of_bool_symm useRed c e]; ring
      · simp [F, hc, he]
      · simp [F, hc, he]
      · simp [F, hc, he]
    have hL : ∑ c ∈ S, ∑ e ∈ S, W_macro c.val * W_macro e.val * C_of_bool useRed c e =
        ∑ c : Fin 192, ∑ e : Fin 192, F c e := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc => by
        apply Finset.sum_eq_zero; intro e _; simp [F, hc])]
      apply Finset.sum_congr rfl; intro c hc
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he => by simp [F, he])]
      apply Finset.sum_congr rfl; intro e he; simp [F, hc, he]
    rw [hL, sum_fin2_symm_eq_ordered F hFs, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc => by simp [F, hc])]
      apply Finset.sum_congr rfl; intro c hc; simp [F, hc]
    · apply congrArg (2 * ·)
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc => by
        apply Finset.sum_eq_zero; intro e _; simp [F, hc])]
      apply Finset.sum_congr rfl; intro c hc
      rw [Finset.sum_filter, Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he => by split_ifs <;> simp [F, he])]
      apply Finset.sum_congr rfl; intro e he; split_ifs <;> simp [F, hc, he]
  have hsp_c : Finset.univ.filter (fun c : Fin 192 => b ≤ c) =
      insert b (Finset.univ.filter (fun c : Fin 192 => b < c)) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id, fun h => by rcases h with rfl | hlt; exact le_rfl; exact le_of_lt hlt⟩
  rw [hsp_c, Finset.sum_insert (by simp)]
  have hpart1 : ∑ e ∈ Finset.univ.filter (fun e => b ≤ e),
        mult4Nat a.val b.val b.val e.val *
          (W_macro b.val * W_macro e.val *
            (C_of_bool useRed a b * C_of_bool useRed a b * C_of_bool useRed a e *
             C_of_bool useRed b b * C_of_bool useRed b e * C_of_bool useRed b e)) =
      if C_of_bool useRed b b = 1 then
        W_macro b.val * (if a = b then W_macro b.val + 4 * ∑ c ∈ S, W_macro c.val
                         else 4 * W_macro b.val + 12 * ∑ c ∈ S, W_macro c.val)
      else 0 := by
    rw [hsp_c, Finset.sum_insert (by simp)]
    by_cases hcbb1 : C_of_bool useRed b b = 1
    · simp only [hcbb1, ite_true, hcab, one_mul, mul_one]
      have hgt : ∑ e ∈ Finset.univ.filter (fun e => b < e),
            mult4Nat a.val b.val b.val e.val *
              (W_macro b.val * W_macro e.val * (C_of_bool useRed a e * C_of_bool useRed b e * C_of_bool useRed b e)) =
          (if a = b then 4 else 12) * W_macro b.val * ∑ e ∈ S, W_macro e.val := by
        rw [hS, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro e _
        by_cases hbe : b < e
        · by_cases he1 : C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1
          · simp only [hbe, he1, and_self, ite_true]
            have hm : mult4Nat a.val b.val b.val e.val = if a = b then 4 else 12 := by
              unfold mult4Nat
              have hne : b.val ≠ e.val := ne_of_lt hbe
              by_cases haeq : a = b
              · subst haeq; simp [hne]
              · have hneab : a.val ≠ b.val := fun h => haeq (Fin.ext h)
                simp [haeq, hneab, hne]
            rw [hm]; split_ifs <;> ring
          · have hz : C_of_bool useRed a e = 0 ∨ C_of_bool useRed b e = 0 := by
              have := C_of_bool_le_one useRed a e; have := C_of_bool_le_one useRed b e; omega
            simp only [hbe, he1, and_false, ite_false, ite_true]
            rcases hz with h0 | h0 <;> simp [h0]
        · simp [hbe]
      rw [hgt]
      have hmb : mult4Nat a.val b.val b.val b.val = if a = b then 1 else 4 := by
        unfold mult4Nat
        by_cases haeq : a = b
        · subst haeq; simp
        · have hneab : a.val ≠ b.val := fun h => haeq (Fin.ext h)
          simp [haeq, hneab]
      rw [hmb]; split_ifs <;> ring
    · have hcbb0 : C_of_bool useRed b b = 0 := by have := C_of_bool_le_one useRed b b; omega
      simp [hcbb0]
  have hpart2 : ∑ c ∈ Finset.univ.filter (fun c => b < c),
        ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
          mult4Nat a.val b.val c.val e.val *
            (W_macro c.val * W_macro e.val *
              (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
               C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) =
      (if a = b then 6 else 12) * ∑ c ∈ S, ∑ e ∈ S, W_macro c.val * W_macro e.val * C_of_bool useRed c e := by
    rw [hsymS, Nat.mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hlhs : ∑ c ∈ Finset.univ.filter (fun c => b < c),
          ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
            mult4Nat a.val b.val c.val e.val *
              (W_macro c.val * W_macro e.val *
                (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                 C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) =
        ∑ c ∈ S,
          ((if a = b then 6 else 12) * (W_macro c.val * W_macro c.val * C_of_bool useRed c c) +
           (if a = b then 6 else 12) * (2 * ∑ e ∈ S.filter (fun e => c < e),
              W_macro c.val * W_macro e.val * C_of_bool useRed c e)) := by
      rw [hS, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro c _
      by_cases hbc : b < c
      · by_cases hc1 : C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1
        · simp only [hbc, hc1, and_self, ite_true]
          have hsp_e : Finset.univ.filter (fun e : Fin 192 => c ≤ e) =
              insert c (Finset.univ.filter (fun e : Fin 192 => c < e)) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id, fun h => by rcases h with rfl | hlt; exact le_rfl; exact le_of_lt hlt⟩
          rw [hsp_e, Finset.sum_insert (by simp)]
          apply congrArg₂ (· + ·)
          · have hmc : mult4Nat a.val b.val c.val c.val = if a = b then 6 else 12 := by
              unfold mult4Nat
              have hnebc : b.val ≠ c.val := ne_of_lt hbc
              by_cases haeq : a = b
              · subst haeq; simp [hnebc]
              · have hneab : a.val ≠ b.val := fun h => haeq (Fin.ext h)
                simp [haeq, hneab, hnebc]
            rw [hmc, hcab, hc1.1, hc1.2]; split_ifs <;> ring
          · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro e _
            by_cases hce : c < e
            · have hbe : b < e := lt_trans hbc hce
              by_cases he1 : C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1
              · simp only [hce, hbe, he1, and_self, ite_true]
                have hme : mult4Nat a.val b.val c.val e.val = if a = b then 12 else 24 := by
                  unfold mult4Nat
                  have hnebc : b.val ≠ c.val := ne_of_lt hbc
                  have hnece : c.val ≠ e.val := ne_of_lt hce
                  by_cases haeq : a = b
                  · subst haeq; simp [hnebc, hnece]
                  · have hneab : a.val ≠ b.val := fun h => haeq (Fin.ext h)
                    simp [haeq, hneab, hnebc, hnece]
                rw [hme, hcab]; split_ifs <;> ring
              · have hz : C_of_bool useRed a e = 0 ∨ C_of_bool useRed b e = 0 := by
                  have := C_of_bool_le_one useRed a e; have := C_of_bool_le_one useRed b e; omega
                simp only [hce, hbe, he1, and_false, ite_false, ite_true]
                rcases hz with h0 | h0 <;> simp [h0]
            · simp [hce]
        · have hz : C_of_bool useRed a c = 0 ∨ C_of_bool useRed b c = 0 := by
            have := C_of_bool_le_one useRed a c; have := C_of_bool_le_one useRed b c; omega
          simp only [hbc, hc1, and_false, ite_false, ite_true]
          apply Finset.sum_eq_zero; intro e _
          rcases hz with h0 | h0 <;> simp [h0]
      · simp [hbc]
    rw [hlhs, Finset.sum_add_distrib]
  rw [hpart1, hpart2]
  unfold finishH0Pair
  simp only [forceNat_eq, hqGt, hcbb, hwGt, hwb, nat_add_eq, nat_mul_eq]
  have hab_beq : Nat.beq a.val b.val = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
      have hbf : Nat.beq a.val b.val = false := nat_beq_false_of_ne hne
      simp [h, hbf]
  rw [hab_beq]
  by_cases haeq : a = b <;> by_cases hcbb1 : C_of_bool useRed b b = 1 <;> simp [haeq, hcbb1]

private lemma walkH0BucketB_spec (useRed : Bool) (a : Fin 192) (wIdx : ℕ) (hw : wIdx < 4)
    (s1 s2 s3 ls : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ)
    (hinv : Wm30Inv wIdx ls)
    (hmem_ls : ∀ q (hq : q ∈ ls), a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hinv.2 q hq; omega⟩ = 1)
    (hgt_ls : ∀ q ∈ ls, ∀ x : Fin 192,
      (x.val ∈ (ls.filter (fun r => q.1 < r.1)).map Prod.fst ↔
        q.1 < x.val ∧ x.val < 48 * wIdx + 48 ∧ C_of_bool useRed a x = 1))
    (hs1 : wIdx = 0 → Wm30Inv 1 s1 ∧ ∀ x : Fin 192, x.val ∈ s1.map Prod.fst ↔ (48 ≤ x.val ∧ x.val < 96 ∧ C_of_bool useRed a x = 1))
    (hs2 : wIdx ≤ 1 → Wm30Inv 2 s2 ∧ ∀ x : Fin 192, x.val ∈ s2.map Prod.fst ↔ (96 ≤ x.val ∧ x.val < 144 ∧ C_of_bool useRed a x = 1))
    (hs3 : wIdx ≤ 2 → Wm30Inv 3 s3 ∧ ∀ x : Fin 192, x.val ∈ s3.map Prod.fst ↔ (144 ≤ x.val ∧ x.val < 192 ∧ C_of_bool useRed a x = 1)) :
    walkH0BucketB useRed a.val wIdx s1 s2 s3 ls acc =
      acc + (ls.map (fun q =>
        if hq : q.1 < 192 then
          W_macro q.1 * ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => (⟨q.1, hq⟩ : Fin 192) ≤ c),
            ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
              mult4Nat a.val q.1 c.val e.val *
                (W_macro c.val * W_macro e.val *
                  (C_of_bool useRed a ⟨q.1, hq⟩ * C_of_bool useRed a c * C_of_bool useRed a e *
                   C_of_bool useRed ⟨q.1, hq⟩ c * C_of_bool useRed ⟨q.1, hq⟩ e * C_of_bool useRed c e))
        else 0)).sum := by
  induction ls generalizing acc with
  | nil => simp [walkH0BucketB]
  | cons q rest ih =>
    rcases q with ⟨b0, p2b, wb, wpb⟩
    have hqi := hinv.2 (b0, p2b, wb, wpb) (by simp)
    dsimp only at hqi
    have hb192 : b0 < 192 := by omega
    let b : Fin 192 := ⟨b0, hb192⟩
    have hmem0 := hmem_ls (b0, p2b, wb, wpb) (by simp)
    have hab : a ≤ b := hmem0.1
    have hcab : C_of_bool useRed a b = 1 := hmem0.2
    have hpw_cons := hinv.1
    rw [List.map_cons, List.pairwise_cons] at hpw_cons
    have hrest_inv : Wm30Inv wIdx rest := ⟨hpw_cons.2, fun r hr => hinv.2 r (by simp [hr])⟩
    have hrest_mem : ∀ r (hr : r ∈ rest), a.val ≤ r.1 ∧ C_of_bool useRed a ⟨r.1, by have := hrest_inv.2 r hr; omega⟩ = 1 :=
      fun r hr => hmem_ls r (by simp [hr])
    have hrest_gt : ∀ r ∈ rest, ∀ x : Fin 192,
        (x.val ∈ (rest.filter (fun z => r.1 < z.1)).map Prod.fst ↔
          r.1 < x.val ∧ x.val < 48 * wIdx + 48 ∧ C_of_bool useRed a x = 1) := by
      intro r hr x
      have hbr : b0 < r.1 := hpw_cons.1 r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
      have hfilt_eq : ((b0, p2b, wb, wpb) :: rest).filter (fun z => r.1 < z.1) = rest.filter (fun z => r.1 < z.1) := by
        simp [show ¬ (r.1 < b0) by omega]
      simpa [hfilt_eq] using hgt_ls r (by simp [hr]) x
    have hrest_exact : ∀ x : Fin 192,
        x.val ∈ rest.map Prod.fst ↔ (48 * wIdx ≤ x.val ∧ x.val < 48 * wIdx + 48 ∧ b < x ∧ C_of_bool useRed a x = 1) := by
      intro x
      have hfilt_eq : ((b0, p2b, wb, wpb) :: rest).filter (fun z => b0 < z.1) = rest := by
        simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
        rw [List.filter_eq_self]
        intro z hz; simp [hpw_cons.1 z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)]
      have h := hgt_ls (b0, p2b, wb, wpb) (by simp) x
      rw [hfilt_eq] at h
      constructor
      · intro hx
        have h1 := h.mp hx
        exact ⟨by omega, h1.2.1, h1.1, h1.2.2⟩
      · rintro ⟨_, hhi, hlt, hca⟩
        exact h.mpr ⟨hlt, hhi, hca⟩
    set S : Finset (Fin 192) := Finset.univ.filter (fun c : Fin 192 => b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)
    have hhit_pair : ∀ (bk : ℕ) (hbk : bk < 4) (ls' : List (ℕ × ℕ × ℕ × ℕ)) (hi' : Wm30Inv bk ls')
        (P' : Fin 192 → Prop) [DecidablePred P']
        (hm' : ∀ x : Fin 192, x.val ∈ ls'.map Prod.fst ↔ (48 * bk ≤ x.val ∧ x.val < 48 * bk + 48 ∧ P' x)),
        let hit := ls'.filter (fun r => Nat.beq (Nat.mod (Nat.div (mask4Word useRed b.val bk) r.2.1) 2) 1)
        (∀ g : ℕ → ℕ, ((hit.map (fun r => (r.1, r.2.2.1))).reverse.map (fun p => p.2 * g p.1)).sum =
          ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ P' c ∧ C_of_bool useRed b c = 1),
            W_macro c.val * g c.val) ∧
        ((hit.map (fun r => r.2.2.1)).sum =
          ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ P' c ∧ C_of_bool useRed b c = 1),
            W_macro c.val) ∧
        ((hit.map (fun r => r.2.2.2)).sum =
          ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ P' c ∧ C_of_bool useRed b c = 1),
            W_macro c.val * B30 ^ c.val) := by
      intro bk hbk ls' hi' P' _ hm'
      dsimp only
      set hit := ls'.filter (fun r => Nat.beq (Nat.mod (Nat.div (mask4Word useRed b.val bk) r.2.1) 2) 1)
      have hcongr : ∀ (h1 h2 : (ℕ × ℕ × ℕ × ℕ) → ℕ),
          (∀ r ∈ hit, h1 r = h2 r) → (hit.map h1).sum = (hit.map h2).sum := fun h1 h2 heq => by
        rw [List.map_congr_left heq]
      refine ⟨fun g => ?_, ?_, ?_⟩
      · rw [List.map_reverse, List.sum_reverse, List.map_map]
        have h1 := sum_wm30_bucket_filter useRed bk hbk ls' hi' P' hm' b (fun c => W_macro c.val * g c.val)
        dsimp only at h1; rw [← h1]
        apply hcongr; intro r hr
        have hri := hi'.2 r (List.mem_filter.mp hr).1
        simp [show r.1 < 192 by omega, hri.2.2.2.1]
      · have h1 := sum_wm30_bucket_filter useRed bk hbk ls' hi' P' hm' b (fun c => W_macro c.val)
        dsimp only at h1; rw [← h1]
        apply hcongr; intro r hr
        have hri := hi'.2 r (List.mem_filter.mp hr).1
        simp [show r.1 < 192 by omega, hri.2.2.2.1]
      · have h1 := sum_wm30_bucket_filter useRed bk hbk ls' hi' P' hm' b (fun c => W_macro c.val * B30 ^ c.val)
        dsimp only at h1; rw [← h1]
        apply hcongr; intro r hr
        have hri := hi'.2 r (List.mem_filter.mp hr).1
        simp [show r.1 < 192 by omega, hri.2.2.2.2]
    have hcbb_eq : Nat.beq (Nat.mod (Nat.div (mask4Word useRed b.val wIdx) p2b) 2) 1 = decide (C_of_bool useRed b b = 1) := by
      rw [hqi.2.2.1, nat_mod_eq, nat_div_eq, mask4Word_bit useRed b wIdx b0 hw hqi.1 hqi.2.1]
      have hb_eta : (⟨b0, by omega⟩ : Fin 192) = b := rfl
      rw [hb_eta]
      by_cases h1 : C_of_bool useRed b b = 1
      · simp [h1]
      · have hbf : Nat.beq (C_of_bool useRed b b) 1 = false := nat_beq_false_of_ne h1
        simp [h1, hbf]
    have hterm_eq :
        (if Nat.beq wIdx 0 then
          collectOne30C (mask4C useRed b0).2.2.2 s3 [] 0 0 (fun x3 w3 u3 =>
          collectOne30C (mask4C useRed b0).2.2.1 s2 x3 w3 u3 (fun x2 w2 u2 =>
          collectOne30C (mask4C useRed b0).2.1 s1 x2 w2 u2 (fun x1 w1 u1 =>
          collectOne30C (mask4C useRed b0).1 rest x1 w1 u1 (finishH0Pair useRed a.val b0 wb (mask4C useRed b0).1 p2b))))
         else if Nat.beq wIdx 1 then
          collectOne30C (mask4C useRed b0).2.2.2 s3 [] 0 0 (fun x3 w3 u3 =>
          collectOne30C (mask4C useRed b0).2.2.1 s2 x3 w3 u3 (fun x2 w2 u2 =>
          collectOne30C (mask4C useRed b0).2.1 rest x2 w2 u2 (finishH0Pair useRed a.val b0 wb (mask4C useRed b0).2.1 p2b)))
         else if Nat.beq wIdx 2 then
          collectOne30C (mask4C useRed b0).2.2.2 s3 [] 0 0 (fun x3 w3 u3 =>
          collectOne30C (mask4C useRed b0).2.2.1 rest x3 w3 u3 (finishH0Pair useRed a.val b0 wb (mask4C useRed b0).2.2.1 p2b))
         else
          collectOne30C (mask4C useRed b0).2.2.2 rest [] 0 0 (finishH0Pair useRed a.val b0 wb (mask4C useRed b0).2.2.2 p2b)) =
        ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
          ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
            mult4Nat a.val b.val c.val e.val *
              (W_macro c.val * W_macro e.val *
                (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                 C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) := by
      rcases wIdx with _ | _ | _ | _ | w'
      · simp only [Nat.beq, ite_true]
        rw [collectOne30C_eq, collectOne30C_eq, collectOne30C_eq, collectOne30C_eq]
        have h3 := hhit_pair 3 (by omega) s3 (hs3 (by omega)).1 (fun x => C_of_bool useRed a x = 1) (hs3 (by omega)).2
        have h2 := hhit_pair 2 (by omega) s2 (hs2 (by omega)).1 (fun x => C_of_bool useRed a x = 1) (hs2 (by omega)).2
        have h1 := hhit_pair 1 (by omega) s1 (hs1 rfl).1 (fun x => C_of_bool useRed a x = 1) (hs1 rfl).2
        have h0 := hhit_pair 0 (by omega) rest hrest_inv (fun x => b < x ∧ C_of_bool useRed a x = 1) hrest_exact
        dsimp only [b] at h0 h1 h2 h3
        simp only [mask4Word] at h0 h1 h2 h3
        have hcomb : ∀ f : Fin 192 → ℕ,
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 0 ≤ c.val ∧ c.val < 48 ∧ (b < c ∧ C_of_bool useRed a c = 1) ∧ C_of_bool useRed b c = 1), f c) +
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 ≤ c.val ∧ c.val < 96 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1), f c) +
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 96 ≤ c.val ∧ c.val < 144 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1), f c) +
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 144 ≤ c.val ∧ c.val < 192 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1), f c) =
            ∑ c ∈ S, f c := fun f => by
          rw [← sum_fin192_4buckets f (fun c => b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)]
          congr 1; congr 1; congr 1
          · apply Finset.sum_congr (by ext x; simp; tauto) (fun _ _ => rfl)
          · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, b]; constructor <;> intro hx <;> refine ⟨hx.1, hx.2.1, ?_⟩ <;> [exact ⟨by omega, hx.2.2⟩; exact hx.2.2.2]) (fun _ _ => rfl)
          · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, b]; constructor <;> intro hx <;> refine ⟨hx.1, hx.2.1, ?_⟩ <;> [exact ⟨by omega, hx.2.2⟩; exact hx.2.2.2]) (fun _ _ => rfl)
          · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, b]; constructor <;> intro hx <;> refine ⟨hx.1, hx.2.1, ?_⟩ <;> [exact ⟨by omega, hx.2.2⟩; exact hx.2.2.2]) (fun _ _ => rfl)
        refine finishH0Pair_spec useRed a b hab hcab wb (mask4C useRed b0).1 p2b hqi.2.2.2.1 hcbb_eq _ _ _ S rfl ?_ ?_ ?_
        · intro g; simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
          rw [h0.1 g, h1.1 g, h2.1 g, h3.1 g, ← hcomb (fun c => W_macro c.val * g c.val)]; ring
        · simp only [zero_add, h0.2.1, h1.2.1, h2.2.1, h3.2.1]
          rw [← hcomb (fun c => W_macro c.val)]; ring
        · simp only [zero_add, h0.2.2, h1.2.2, h2.2.2, h3.2.2]
          rw [← hcomb (fun c => W_macro c.val * B30 ^ c.val)]; ring
      · simp only [Nat.beq, ite_false, ite_true, Bool.false_eq_true]
        rw [collectOne30C_eq, collectOne30C_eq, collectOne30C_eq]
        have h3 := hhit_pair 3 (by omega) s3 (hs3 (by omega)).1 (fun x => C_of_bool useRed a x = 1) (hs3 (by omega)).2
        have h2 := hhit_pair 2 (by omega) s2 (hs2 (by omega)).1 (fun x => C_of_bool useRed a x = 1) (hs2 (by omega)).2
        have h1 := hhit_pair 1 (by omega) rest hrest_inv (fun x => b < x ∧ C_of_bool useRed a x = 1) hrest_exact
        dsimp only [b] at h1 h2 h3
        simp only [mask4Word] at h1 h2 h3
        have hcomb : ∀ f : Fin 192 → ℕ,
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 ≤ c.val ∧ c.val < 96 ∧ (b < c ∧ C_of_bool useRed a c = 1) ∧ C_of_bool useRed b c = 1), f c) +
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 96 ≤ c.val ∧ c.val < 144 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1), f c) +
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 144 ≤ c.val ∧ c.val < 192 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1), f c) =
            ∑ c ∈ S, f c := fun f => by
          rw [← sum_fin192_4buckets f (fun c => b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)]
          have hz0 : (Finset.univ.filter fun c : Fin 192 => 0 ≤ c.val ∧ c.val < 48 ∧ b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.lt_def, b]; omega
          rw [hz0, Finset.sum_empty, zero_add]
          congr 1; congr 1
          · apply Finset.sum_congr (by ext x; simp; tauto) (fun _ _ => rfl)
          · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, b]; constructor <;> intro hx <;> refine ⟨hx.1, hx.2.1, ?_⟩ <;> [exact ⟨by omega, hx.2.2⟩; exact hx.2.2.2]) (fun _ _ => rfl)
          · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, b]; constructor <;> intro hx <;> refine ⟨hx.1, hx.2.1, ?_⟩ <;> [exact ⟨by omega, hx.2.2⟩; exact hx.2.2.2]) (fun _ _ => rfl)
        refine finishH0Pair_spec useRed a b hab hcab wb (mask4C useRed b0).2.1 p2b hqi.2.2.2.1 hcbb_eq _ _ _ S rfl ?_ ?_ ?_
        · intro g; simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
          rw [h1.1 g, h2.1 g, h3.1 g, ← hcomb (fun c => W_macro c.val * g c.val)]; ring
        · simp only [zero_add, h1.2.1, h2.2.1, h3.2.1]
          rw [← hcomb (fun c => W_macro c.val)]; ring
        · simp only [zero_add, h1.2.2, h2.2.2, h3.2.2]
          rw [← hcomb (fun c => W_macro c.val * B30 ^ c.val)]; ring
      · simp only [Nat.beq, ite_false, ite_true, Bool.false_eq_true]
        rw [collectOne30C_eq, collectOne30C_eq]
        have h3 := hhit_pair 3 (by omega) s3 (hs3 (by omega)).1 (fun x => C_of_bool useRed a x = 1) (hs3 (by omega)).2
        have h2 := hhit_pair 2 (by omega) rest hrest_inv (fun x => b < x ∧ C_of_bool useRed a x = 1) hrest_exact
        dsimp only [b] at h2 h3
        simp only [mask4Word] at h2 h3
        have hcomb : ∀ f : Fin 192 → ℕ,
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 96 ≤ c.val ∧ c.val < 144 ∧ (b < c ∧ C_of_bool useRed a c = 1) ∧ C_of_bool useRed b c = 1), f c) +
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 144 ≤ c.val ∧ c.val < 192 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1), f c) =
            ∑ c ∈ S, f c := fun f => by
          rw [← sum_fin192_4buckets f (fun c => b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)]
          have hz0 : (Finset.univ.filter fun c : Fin 192 => 0 ≤ c.val ∧ c.val < 48 ∧ b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.lt_def, b]; omega
          have hz1 : (Finset.univ.filter fun c : Fin 192 => 48 ≤ c.val ∧ c.val < 96 ∧ b < c ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.lt_def, b]; omega
          rw [hz0, hz1, Finset.sum_empty, zero_add, zero_add]
          congr 1
          · apply Finset.sum_congr (by ext x; simp; tauto) (fun _ _ => rfl)
          · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, b]; constructor <;> intro hx <;> refine ⟨hx.1, hx.2.1, ?_⟩ <;> [exact ⟨by omega, hx.2.2⟩; exact hx.2.2.2]) (fun _ _ => rfl)
        refine finishH0Pair_spec useRed a b hab hcab wb (mask4C useRed b0).2.2.1 p2b hqi.2.2.2.1 hcbb_eq _ _ _ S rfl ?_ ?_ ?_
        · intro g; simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
          rw [h2.1 g, h3.1 g, ← hcomb (fun c => W_macro c.val * g c.val)]
        · simp only [zero_add, h2.2.1, h3.2.1]
          rw [← hcomb (fun c => W_macro c.val)]; ring
        · simp only [zero_add, h2.2.2, h3.2.2]
          rw [← hcomb (fun c => W_macro c.val * B30 ^ c.val)]; ring
      · simp only [Nat.beq, ite_false, Bool.false_eq_true]
        rw [collectOne30C_eq]
        have h3 := hhit_pair 3 (by omega) rest hrest_inv (fun x => b < x ∧ C_of_bool useRed a x = 1) hrest_exact
        dsimp only [b] at h3
        simp only [mask4Word] at h3
        have hcomb : ∀ f : Fin 192 → ℕ,
            (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 144 ≤ c.val ∧ c.val < 192 ∧ (b < c ∧ C_of_bool useRed a c = 1) ∧ C_of_bool useRed b c = 1), f c) =
            ∑ c ∈ S, f c := fun f => by
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Fin.lt_def, b]; have := x.isLt; omega
        refine finishH0Pair_spec useRed a b hab hcab wb (mask4C useRed b0).2.2.2 p2b hqi.2.2.2.1 hcbb_eq _ _ _ S rfl ?_ ?_ ?_
        · intro g; simp only [List.append_nil]
          rw [h3.1 g, hcomb (fun c => W_macro c.val * g c.val)]
        · simp only [zero_add, h3.2.1]; rw [hcomb (fun c => W_macro c.val)]
        · simp only [zero_add, h3.2.2]; rw [hcomb (fun c => W_macro c.val * B30 ^ c.val)]
      · omega
    simp only [walkH0BucketB, forceNat_eq, nat_add_eq, nat_mul_eq, List.map_cons, List.sum_cons, hb192, dite_true]
    rw [ih _ hrest_inv hrest_mem hrest_gt, hterm_eq, hqi.2.2.2.1]
    ring

private lemma evalH0OneAK_spec (useRed : Bool) (a : Fin 192) :
    evalH0OneAK useRed a.val (W_macro a.val) =
      ∑ b ∈ Finset.univ.filter (fun b => a ≤ b),
        ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
          ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
            mult4Nat a.val b.val c.val e.val *
              (W_macro a.val * W_macro b.val * W_macro c.val * W_macro e.val *
                (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                 C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) := by
  let termB (b : Fin 192) : ℕ :=
    W_macro b.val * ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
      ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
        mult4Nat a.val b.val c.val e.val *
          (W_macro c.val * W_macro e.val *
            (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
             C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e))
  have hgt_helper : ∀ (bk : ℕ) (ls : List (ℕ × ℕ × ℕ × ℕ)) (hinv : Wm30Inv bk ls) (P : Fin 192 → Prop)
      (hmem : ∀ x : Fin 192, x.val ∈ ls.map Prod.fst ↔ (48 * bk ≤ x.val ∧ x.val < 48 * bk + 48 ∧ P x))
      (hP : ∀ x : Fin 192, a.val ≤ x.val → (P x ↔ C_of_bool useRed a x = 1))
      (hge_ls : ∀ q ∈ ls, a.val ≤ q.1),
      ∀ q ∈ ls, ∀ x : Fin 192,
        (x.val ∈ (ls.filter (fun r => q.1 < r.1)).map Prod.fst ↔
          q.1 < x.val ∧ x.val < 48 * bk + 48 ∧ C_of_bool useRed a x = 1) := by
    intro bk ls hinv P hmem hP hge_ls q hq x
    have hqi := hinv.2 q hq
    have hqa := hge_ls q hq
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨r, hr, hrx⟩
      have hr' := List.mem_filter.mp hr
      have hpx := (hmem x).mp (List.mem_map.mpr ⟨r, hr'.1, hrx⟩)
      have hqx : q.1 < x.val := by have := of_decide_eq_true hr'.2; omega
      exact ⟨hqx, hpx.2.1, (hP x (by omega)).mp hpx.2.2⟩
    · rintro ⟨hqx, hhi, hca⟩
      have hpx : P x := (hP x (by omega)).mpr hca
      rcases List.mem_map.mp ((hmem x).mpr ⟨by omega, hhi, hpx⟩) with ⟨r, hrl, hrx⟩
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hrl, decide_eq_true (by omega)⟩, hrx⟩
  have hsum_ls : ∀ (bk : ℕ) (hbk : bk < 4) (ls : List (ℕ × ℕ × ℕ × ℕ)) (hinv : Wm30Inv bk ls)
      (P : Fin 192 → Prop) [DecidablePred P]
      (hmem : ∀ x : Fin 192, x.val ∈ ls.map Prod.fst ↔ (48 * bk ≤ x.val ∧ x.val < 48 * bk + 48 ∧ P x)),
      (ls.map (fun q => if hq : q.1 < 192 then termB ⟨q.1, hq⟩ else 0)).sum =
        ∑ b ∈ Finset.univ.filter (fun b : Fin 192 => 48 * bk ≤ b.val ∧ b.val < 48 * bk + 48 ∧ P b), termB b := by
    intro bk hbk ls hinv P _ hmem
    have hmap : (ls.map (fun q => if hq : q.1 < 192 then termB ⟨q.1, hq⟩ else 0)).sum =
        ((ls.map Prod.fst).map (fun x => if hx : x < 192 then termB ⟨x, hx⟩ else 0)).sum := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact list_sum_fin192_of_pairwise hinv.1
      (fun x hx => by rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; have := hinv.2 q hq; omega)
      _ hmem termB
  have hRHS_eq : ∑ b ∈ Finset.univ.filter (fun b => a ≤ b),
        ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
          ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
            mult4Nat a.val b.val c.val e.val *
              (W_macro a.val * W_macro b.val * W_macro c.val * W_macro e.val *
                (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                 C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) =
      W_macro a.val * ∑ b ∈ Finset.univ.filter (fun b => a ≤ b ∧ C_of_bool useRed a b = 1), termB b := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro b _
    by_cases hab : a ≤ b
    · by_cases hc1 : C_of_bool useRed a b = 1
      · simp only [hab, hc1, and_self, ite_true, termB, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro e _; ring
      · have hc0 : C_of_bool useRed a b = 0 := by have := C_of_bool_le_one useRed a b; omega
        simp only [hab, hc1, and_false, ite_false, ite_true]
        apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro e _; simp [hc0]
    · simp [hab]
  rw [hRHS_eq]
  have hB0 := wm30Bucket_inv 0 (by omega)
  have hB1 := wm30Bucket_inv 1 (by omega)
  have hB2 := wm30Bucket_inv 2 (by omega)
  have hB3 := wm30Bucket_inv 3 (by omega)
  have hF1 := filterOne30_inv useRed 1 (by omega) a wm30_1 hB1.1 (fun _ => True)
    (fun x => ⟨fun hx => by rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩; have := hB1.1.2 q hq; exact ⟨by omega, by omega, trivial⟩,
               fun ⟨hlo, hhi, _⟩ => hB1.2 x.val hlo hhi⟩)
  have hF2 := filterOne30_inv useRed 2 (by omega) a wm30_2 hB2.1 (fun _ => True)
    (fun x => ⟨fun hx => by rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩; have := hB2.1.2 q hq; exact ⟨by omega, by omega, trivial⟩,
               fun ⟨hlo, hhi, _⟩ => hB2.2 x.val hlo hhi⟩)
  have hF3 := filterOne30_inv useRed 3 (by omega) a wm30_3 hB3.1 (fun _ => True)
    (fun x => ⟨fun hx => by rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩; have := hB3.1.2 q hq; exact ⟨by omega, by omega, trivial⟩,
               fun ⟨hlo, hhi, _⟩ => hB3.2 x.val hlo hhi⟩)
  simp only [mask4Word] at hF1 hF2 hF3
  have hF1' : Wm30Inv 1 (filterOne30 (mask4C useRed a.val).2.1 wm30_1) ∧
      ∀ x : Fin 192, x.val ∈ (filterOne30 (mask4C useRed a.val).2.1 wm30_1).map Prod.fst ↔
        (48 ≤ x.val ∧ x.val < 96 ∧ C_of_bool useRed a x = 1) :=
    ⟨hF1.1, fun x => by simpa using hF1.2 x⟩
  have hF2' : Wm30Inv 2 (filterOne30 (mask4C useRed a.val).2.2.1 wm30_2) ∧
      ∀ x : Fin 192, x.val ∈ (filterOne30 (mask4C useRed a.val).2.2.1 wm30_2).map Prod.fst ↔
        (96 ≤ x.val ∧ x.val < 144 ∧ C_of_bool useRed a x = 1) :=
    ⟨hF2.1, fun x => by simpa using hF2.2 x⟩
  have hF3' : Wm30Inv 3 (filterOne30 (mask4C useRed a.val).2.2.2 wm30_3) ∧
      ∀ x : Fin 192, x.val ∈ (filterOne30 (mask4C useRed a.val).2.2.2 wm30_3).map Prod.fst ↔
        (144 ≤ x.val ∧ x.val < 192 ∧ C_of_bool useRed a x = 1) :=
    ⟨hF3.1, fun x => by simpa using hF3.2 x⟩
  unfold evalH0OneAK
  simp only [nat_mul_eq, nat_ble_iff, forceQuads_eq]
  congr 1
  by_cases ha0 : a.val ≤ 47
  · simp only [ha0, ite_true]
    have hD0 := wm30Bucket_drop_inv 0 a.val (by omega) (by omega)
    have hF0 := filterOne30_inv useRed 0 (by omega) a (wm30_0.drop a.val) hD0.1 (fun x => a ≤ x)
      (fun x => by
        have := hD0.2 x.val
        simp only [Nat.mul_zero, Nat.zero_add, Fin.le_def] at this ⊢
        constructor
        · intro hx; have h1 := this.mp hx; exact ⟨Nat.zero_le _, h1.2, h1.1⟩
        · rintro ⟨_, hhi, hle⟩; exact this.mpr ⟨hle, hhi⟩)
    simp only [mask4Word] at hF0
    have hmem0 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).1 (wm30_0.drop a.val)),
        a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF0.1.2 q hq; omega⟩ = 1 := fun q hq => by
      have hqi := hF0.1.2 q hq
      have hm := (hF0.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact ⟨hm.2.2.1, hm.2.2.2⟩
    have hmem1 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.1 wm30_1),
        a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF1'.1.2 q hq; omega⟩ = 1 := fun q hq => by
      have hqi := hF1'.1.2 q hq
      have hm := (hF1'.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact ⟨by omega, hm.2.2⟩
    have hmem2 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.2.1 wm30_2),
        a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF2'.1.2 q hq; omega⟩ = 1 := fun q hq => by
      have hqi := hF2'.1.2 q hq
      have hm := (hF2'.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact ⟨by omega, hm.2.2⟩
    have hmem3 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.2.2 wm30_3),
        a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF3'.1.2 q hq; omega⟩ = 1 := fun q hq => by
      have hqi := hF3'.1.2 q hq
      have hm := (hF3'.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact ⟨by omega, hm.2.2⟩
    rw [walkH0BucketB_spec useRed a 3 (by omega) _ _ _ _ _ hF3'.1 hmem3
          (hgt_helper 3 _ hF3'.1 _ hF3'.2 (fun _ _ => Iff.rfl) (fun q hq => (hmem3 q hq).1))
          (fun h => by omega) (fun h => by omega) (fun h => by omega),
        walkH0BucketB_spec useRed a 2 (by omega) _ _ _ _ _ hF2'.1 hmem2
          (hgt_helper 2 _ hF2'.1 _ hF2'.2 (fun _ _ => Iff.rfl) (fun q hq => (hmem2 q hq).1))
          (fun h => by omega) (fun h => by omega) (fun _ => hF3'),
        walkH0BucketB_spec useRed a 1 (by omega) _ _ _ _ _ hF1'.1 hmem1
          (hgt_helper 1 _ hF1'.1 _ hF1'.2 (fun _ _ => Iff.rfl) (fun q hq => (hmem1 q hq).1))
          (fun h => by omega) (fun _ => hF2') (fun _ => hF3'),
        walkH0BucketB_spec useRed a 0 (by omega) _ _ _ _ _ hF0.1 hmem0
          (hgt_helper 0 _ hF0.1 _ hF0.2 (fun x hx => by simp [Fin.le_def, hx]) (fun q hq => (hmem0 q hq).1))
          (fun _ => hF1') (fun _ => hF2') (fun _ => hF3'),
        zero_add,
        hsum_ls 0 (by omega) _ hF0.1 (fun b => a ≤ b ∧ C_of_bool useRed a b = 1) hF0.2,
        hsum_ls 1 (by omega) _ hF1'.1 (fun b => C_of_bool useRed a b = 1) hF1'.2,
        hsum_ls 2 (by omega) _ hF2'.1 (fun b => C_of_bool useRed a b = 1) hF2'.2,
        hsum_ls 3 (by omega) _ hF3'.1 (fun b => C_of_bool useRed a b = 1) hF3'.2]
    rw [← sum_fin192_4buckets termB (fun b => a ≤ b ∧ C_of_bool useRed a b = 1)]
    congr 1; congr 1; congr 1
    · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega) (fun _ _ => rfl)
    · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega) (fun _ _ => rfl)
    · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega) (fun _ _ => rfl)
  · simp only [ha0, ite_false]
    by_cases ha1 : a.val ≤ 95
    · simp only [ha1, ite_true]
      have hD1 := wm30Bucket_drop_inv 1 (a.val - 48) (by omega) (by omega)
      have hF1d := filterOne30_inv useRed 1 (by omega) a (wm30_1.drop (a.val - 48)) hD1.1 (fun x => a ≤ x)
        (fun x => by
          have := hD1.2 x.val
          simp only [show 48 * 1 + (a.val - 48) = a.val by omega, Fin.le_def] at this ⊢
          constructor
          · intro hx; have h1 := this.mp hx; exact ⟨by omega, h1.2, h1.1⟩
          · rintro ⟨_, hhi, hle⟩; exact this.mpr ⟨hle, hhi⟩)
      simp only [mask4Word] at hF1d
      have hmem1 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.1 (wm30_1.drop (a.val - 48))),
          a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF1d.1.2 q hq; omega⟩ = 1 := fun q hq => by
        have hqi := hF1d.1.2 q hq
        have hm := (hF1d.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact ⟨hm.2.2.1, hm.2.2.2⟩
      have hmem2 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.2.1 wm30_2),
          a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF2'.1.2 q hq; omega⟩ = 1 := fun q hq => by
        have hqi := hF2'.1.2 q hq
        have hm := (hF2'.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact ⟨by omega, hm.2.2⟩
      have hmem3 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.2.2 wm30_3),
          a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF3'.1.2 q hq; omega⟩ = 1 := fun q hq => by
        have hqi := hF3'.1.2 q hq
        have hm := (hF3'.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact ⟨by omega, hm.2.2⟩
      have hsub1 : Nat.sub a.val 48 = a.val - 48 := rfl
      rw [hsub1,
          walkH0BucketB_spec useRed a 3 (by omega) _ _ _ _ _ hF3'.1 hmem3
            (hgt_helper 3 _ hF3'.1 _ hF3'.2 (fun _ _ => Iff.rfl) (fun q hq => (hmem3 q hq).1))
            (fun h => by omega) (fun h => by omega) (fun h => by omega),
          walkH0BucketB_spec useRed a 2 (by omega) _ _ _ _ _ hF2'.1 hmem2
            (hgt_helper 2 _ hF2'.1 _ hF2'.2 (fun _ _ => Iff.rfl) (fun q hq => (hmem2 q hq).1))
            (fun h => by omega) (fun h => by omega) (fun _ => hF3'),
          walkH0BucketB_spec useRed a 1 (by omega) _ _ _ _ _ hF1d.1 hmem1
            (hgt_helper 1 _ hF1d.1 _ hF1d.2 (fun x hx => by simp [Fin.le_def, hx]) (fun q hq => (hmem1 q hq).1))
            (fun h => by omega) (fun _ => hF2') (fun _ => hF3'),
          zero_add,
          hsum_ls 1 (by omega) _ hF1d.1 (fun b => a ≤ b ∧ C_of_bool useRed a b = 1) hF1d.2,
          hsum_ls 2 (by omega) _ hF2'.1 (fun b => C_of_bool useRed a b = 1) hF2'.2,
          hsum_ls 3 (by omega) _ hF3'.1 (fun b => C_of_bool useRed a b = 1) hF3'.2]
      rw [← sum_fin192_4buckets termB (fun b => a ≤ b ∧ C_of_bool useRed a b = 1)]
      have hz0 : (Finset.univ.filter fun b : Fin 192 => 0 ≤ b.val ∧ b.val < 48 ∧ a ≤ b ∧ C_of_bool useRed a b = 1) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.le_def]; omega
      rw [hz0, Finset.sum_empty, zero_add]
      congr 1; congr 1
      · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega) (fun _ _ => rfl)
      · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega) (fun _ _ => rfl)
    · simp only [ha1, ite_false]
      by_cases ha2 : a.val ≤ 143
      · simp only [ha2, ite_true]
        have hD2 := wm30Bucket_drop_inv 2 (a.val - 96) (by omega) (by omega)
        have hF2d := filterOne30_inv useRed 2 (by omega) a (wm30_2.drop (a.val - 96)) hD2.1 (fun x => a ≤ x)
          (fun x => by
            have := hD2.2 x.val
            simp only [show 48 * 2 + (a.val - 96) = a.val by omega, Fin.le_def] at this ⊢
            constructor
            · intro hx; have h1 := this.mp hx; exact ⟨by omega, h1.2, h1.1⟩
            · rintro ⟨_, hhi, hle⟩; exact this.mpr ⟨hle, hhi⟩)
        simp only [mask4Word] at hF2d
        have hmem2 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.2.1 (wm30_2.drop (a.val - 96))),
            a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF2d.1.2 q hq; omega⟩ = 1 := fun q hq => by
          have hqi := hF2d.1.2 q hq
          have hm := (hF2d.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
          exact ⟨hm.2.2.1, hm.2.2.2⟩
        have hmem3 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.2.2 wm30_3),
            a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF3'.1.2 q hq; omega⟩ = 1 := fun q hq => by
          have hqi := hF3'.1.2 q hq
          have hm := (hF3'.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
          exact ⟨by omega, hm.2.2⟩
        have hsub2 : Nat.sub a.val 96 = a.val - 96 := rfl
        rw [hsub2,
            walkH0BucketB_spec useRed a 3 (by omega) _ _ _ _ _ hF3'.1 hmem3
              (hgt_helper 3 _ hF3'.1 _ hF3'.2 (fun _ _ => Iff.rfl) (fun q hq => (hmem3 q hq).1))
              (fun h => by omega) (fun h => by omega) (fun h => by omega),
            walkH0BucketB_spec useRed a 2 (by omega) _ _ _ _ _ hF2d.1 hmem2
              (hgt_helper 2 _ hF2d.1 _ hF2d.2 (fun x hx => by simp [Fin.le_def, hx]) (fun q hq => (hmem2 q hq).1))
              (fun h => by omega) (fun h => by omega) (fun _ => hF3'),
            zero_add,
            hsum_ls 2 (by omega) _ hF2d.1 (fun b => a ≤ b ∧ C_of_bool useRed a b = 1) hF2d.2,
            hsum_ls 3 (by omega) _ hF3'.1 (fun b => C_of_bool useRed a b = 1) hF3'.2]
        rw [← sum_fin192_4buckets termB (fun b => a ≤ b ∧ C_of_bool useRed a b = 1)]
        have hz0 : (Finset.univ.filter fun b : Fin 192 => 0 ≤ b.val ∧ b.val < 48 ∧ a ≤ b ∧ C_of_bool useRed a b = 1) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.le_def]; omega
        have hz1 : (Finset.univ.filter fun b : Fin 192 => 48 ≤ b.val ∧ b.val < 96 ∧ a ≤ b ∧ C_of_bool useRed a b = 1) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.le_def]; omega
        rw [hz0, hz1, Finset.sum_empty, zero_add, zero_add]
        congr 1
        apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega) (fun _ _ => rfl)
      · simp only [ha2, ite_false]
        have hD3 := wm30Bucket_drop_inv 3 (a.val - 144) (by omega) (by have := a.isLt; omega)
        have hF3d := filterOne30_inv useRed 3 (by omega) a (wm30_3.drop (a.val - 144)) hD3.1 (fun x => a ≤ x)
          (fun x => by
            have := hD3.2 x.val
            simp only [show 48 * 3 + (a.val - 144) = a.val by omega, Fin.le_def] at this ⊢
            constructor
            · intro hx; have h1 := this.mp hx; exact ⟨by omega, h1.2, h1.1⟩
            · rintro ⟨_, hhi, hle⟩; exact this.mpr ⟨hle, hhi⟩)
        simp only [mask4Word] at hF3d
        have hmem3 : ∀ q (hq : q ∈ filterOne30 (mask4C useRed a.val).2.2.2 (wm30_3.drop (a.val - 144))),
            a.val ≤ q.1 ∧ C_of_bool useRed a ⟨q.1, by have := hF3d.1.2 q hq; omega⟩ = 1 := fun q hq => by
          have hqi := hF3d.1.2 q hq
          have hm := (hF3d.2 ⟨q.1, by omega⟩).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
          exact ⟨hm.2.2.1, hm.2.2.2⟩
        have hsub3 : Nat.sub a.val 144 = a.val - 144 := rfl
        rw [hsub3,
            walkH0BucketB_spec useRed a 3 (by omega) _ _ _ _ _ hF3d.1 hmem3
              (hgt_helper 3 _ hF3d.1 _ hF3d.2 (fun x hx => by simp [Fin.le_def, hx]) (fun q hq => (hmem3 q hq).1))
              (fun h => by omega) (fun h => by omega) (fun h => by omega),
            zero_add,
            hsum_ls 3 (by omega) _ hF3d.1 (fun b => a ≤ b ∧ C_of_bool useRed a b = 1) hF3d.2]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; have := x.isLt; omega

private lemma evalH0SliceK_eq (useRed : Bool) :
    ∀ (count start : ℕ) (ws : List ℕ) (acc : ℕ),
      start + count ≤ 192 → ws.length = 192 - start →
      (∀ i < ws.length, ws[i]! = W_macro (start + i)) →
      evalH0SliceK useRed count start ws acc = evalH0Slice useRed count start ws acc
  | 0, _, _, acc, _, _, _ => by simp [evalH0SliceK, evalH0Slice]
  | count + 1, start, [], acc, hle, hlen, _ => by simp at hlen; omega
  | count + 1, start, wa :: was, acc, hle, hlen, hws => by
    have hst : start < 192 := by omega
    have hwa : wa = W_macro start := by simpa using hws 0 (by simp)
    have hwas_len : was.length = 192 - (start + 1) := by simp at hlen; omega
    have hwas : ∀ i < was.length, was[i]! = W_macro (start + 1 + i) := fun i hi => by
      simpa [show start + (i + 1) = start + 1 + i by omega] using hws (i + 1) (by simp; omega)
    let a : Fin 192 := ⟨start, hst⟩
    have h1 : evalH0SliceK useRed (count + 1) start (wa :: was) acc =
        acc + evalH0OneAK useRed start wa +
          ∑ x ∈ (Finset.univ : Finset (Fin 192)).filter (fun x => start + 1 ≤ x.val ∧ x.val < start + 1 + count),
            ∑ b ∈ Finset.univ.filter (fun b => x ≤ b),
              ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
                ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
                  mult4Nat x.val b.val c.val e.val *
                    (W_macro x.val * W_macro b.val * W_macro c.val * W_macro e.val *
                      (C_of_bool useRed x b * C_of_bool useRed x c * C_of_bool useRed x e *
                       C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) := by
      simp only [evalH0SliceK, forceNat_eq, show Nat.add start 1 = start + 1 from rfl, nat_add_eq]
      rw [evalH0SliceK_eq useRed count (start + 1) was _ (by omega) hwas_len hwas,
          evalH0Slice_spec useRed count (start + 1) was _ (by omega) hwas_len hwas]
    rw [h1, evalH0Slice_spec useRed (count + 1) start (wa :: was) acc hle hlen hws, hwa, evalH0OneAK_spec useRed a]
    have hsplit : (Finset.univ : Finset (Fin 192)).filter (fun x => start ≤ x.val ∧ x.val < start + (count + 1)) =
        insert a ((Finset.univ : Finset (Fin 192)).filter (fun x => start + 1 ≤ x.val ∧ x.val < start + 1 + count)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, a]; omega
    have hnm : a ∉ (Finset.univ : Finset (Fin 192)).filter (fun x => start + 1 ≤ x.val ∧ x.val < start + 1 + count) := by
      simp [a]
    rw [hsplit, Finset.sum_insert hnm]; ring

theorem evalH0RangeK_eq (useRed : Bool) (start count : ℕ) (h : start + count ≤ 192) :
    evalH0RangeK useRed start count = evalH0Range useRed start count := by
  unfold evalH0RangeK evalH0Range
  have hlen : (W_macro_list.drop start).length = 192 - start := by rw [List.length_drop, W_macro_list_len]
  have hws : ∀ i < (W_macro_list.drop start).length, (W_macro_list.drop start)[i]! = W_macro (start + i) := by
    intro i hi
    have hsi : start + i < 192 := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_eq_getElem (by rw [W_macro_list_len]; exact hsi)]
    have := W_macro_list_spec (start + i) hsi
    simpa [List.getElem!_eq_getElem?_getD, W_macro_list_len, hsi] using this
  exact evalH0SliceK_eq useRed count start (W_macro_list.drop start) 0 h hlen hws

theorem subgraphSum_repEmpty_eq_evalH0K (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repEmpty =
      evalH0RangeK useRed 0 18 + evalH0RangeK useRed 18 24 +
      evalH0RangeK useRed 42 34 + evalH0RangeK useRed 76 116 := by
  rw [evalH0RangeK_eq useRed 0 18 (by omega), evalH0RangeK_eq useRed 18 24 (by omega),
      evalH0RangeK_eq useRed 42 34 (by omega), evalH0RangeK_eq useRed 76 116 (by omega)]
  exact subgraphSum_repEmpty_eq_evalH0 useRed

private lemma evalHK2OneA_spec (useRed : Bool) (a : Fin 192) :
    evalHK2OneA useRed a.val =
      ∑ b ∈ Finset.univ.filter (fun b => a < b),
        2 * s1Sum w89a Fb89a a b *
          ∑ c : Fin 192, ∑ e : Fin 192,
            macroWt w89a c * macroWt w89a e *
              (C_of_bool useRed a c * C_of_bool useRed a e *
               C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e) := by
  have hB : ∀ bk (hbk : bk < 4), Wm30Inv bk (filterOne30 (mask4Word useRed a.val bk) (wm30Bucket bk)) ∧
      ∀ x : Fin 192, x.val ∈ (filterOne30 (mask4Word useRed a.val bk) (wm30Bucket bk)).map Prod.fst ↔
        (48 * bk ≤ x.val ∧ x.val < 48 * bk + 48 ∧ C_of_bool useRed a x = 1) := by
    intro bk hbk
    have hb := wm30Bucket_inv bk hbk
    have hf := filterOne30_inv useRed bk hbk a (wm30Bucket bk) hb.1 (fun _ => True)
      (fun x => ⟨fun hx => by rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩; have := hb.1.2 q hq; exact ⟨by omega, by omega, trivial⟩,
                 fun ⟨hlo, hhi, _⟩ => hb.2 x.val hlo hhi⟩)
    exact ⟨hf.1, fun x => by simpa using hf.2 x⟩
  have hqv : ∀ b : Fin 192,
      collectOne30C (mask4C useRed b.val).2.2.2 (filterOne30 (mask4C useRed a.val).2.2.2 wm30_3) [] 0 0 (fun x3 _ u3 =>
      collectOne30C (mask4C useRed b.val).2.2.1 (filterOne30 (mask4C useRed a.val).2.2.1 wm30_2) x3 0 u3 (fun x2 _ u2 =>
      collectOne30C (mask4C useRed b.val).2.1 (filterOne30 (mask4C useRed a.val).2.1 wm30_1) x2 0 u2 (fun x1 _ u1 =>
      collectOne30C (mask4C useRed b.val).1 (filterOne30 (mask4C useRed a.val).1 wm30_0) x1 0 u1
        (fun xs _ uP => forceNat uP (fun uP' => sumQ30 useRed uP' xs 0))))) =
      ∑ c : Fin 192, ∑ e : Fin 192,
        macroWt w89a c * macroWt w89a e *
          (C_of_bool useRed a c * C_of_bool useRed a e *
           C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e) := by
    intro b
    rw [collectOne30C_eq, collectOne30C_eq, collectOne30C_eq, collectOne30C_eq]
    simp only [forceNat_eq, sumQ30_spec, zero_add, List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
    set S : Finset (Fin 192) := Finset.univ.filter (fun c : Fin 192 => C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)
    have hhit : ∀ bk (hbk : bk < 4),
        let ls := filterOne30 (mask4Word useRed a.val bk) (wm30Bucket bk)
        let hit := ls.filter (fun r => Nat.beq (Nat.mod (Nat.div (mask4Word useRed b.val bk) r.2.1) 2) 1)
        (∀ g : ℕ → ℕ, ((hit.map (fun r => (r.1, r.2.2.1))).reverse.map (fun p => p.2 * g p.1)).sum =
          ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
            W_macro c.val * g c.val) ∧
        (hit.map (fun r => r.2.2.2)).sum =
          ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
            W_macro c.val * B30 ^ c.val := by
      intro bk hbk; dsimp only
      have hbi := hB bk hbk
      set hit := (filterOne30 (mask4Word useRed a.val bk) (wm30Bucket bk)).filter
        (fun r => Nat.beq (Nat.mod (Nat.div (mask4Word useRed b.val bk) r.2.1) 2) 1)
      refine ⟨fun g => ?_, ?_⟩
      · rw [List.map_reverse, List.sum_reverse, List.map_map]
        have h1 := sum_wm30_bucket_filter useRed bk hbk _ hbi.1 (fun c => C_of_bool useRed a c = 1) hbi.2 b (fun c => W_macro c.val * g c.val)
        dsimp only at h1; rw [← h1]
        apply congrArg List.sum; apply List.map_congr_left; intro r hr
        have hri := hbi.1.2 r (List.mem_filter.mp hr).1
        have hr192 : r.1 < 192 := by omega
        simp only [Function.comp_apply, hr192, dite_true, hri.2.2.2.1]
      · have h1 := sum_wm30_bucket_filter useRed bk hbk _ hbi.1 (fun c => C_of_bool useRed a c = 1) hbi.2 b (fun c => W_macro c.val * B30 ^ c.val)
        dsimp only at h1; rw [← h1]
        apply congrArg List.sum; apply List.map_congr_left; intro r hr
        have hri := hbi.1.2 r (List.mem_filter.mp hr).1
        have hr192 : r.1 < 192 := by omega
        simp only [hr192, dite_true, hri.2.2.2.2]
    have huP :
        (((filterOne30 (mask4C useRed a.val).2.2.2 wm30_3).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).2.2.2 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum +
        (((filterOne30 (mask4C useRed a.val).2.2.1 wm30_2).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).2.2.1 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum +
        (((filterOne30 (mask4C useRed a.val).2.1 wm30_1).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).2.1 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum +
        (((filterOne30 (mask4C useRed a.val).1 wm30_0).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).1 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum =
        ∑ e ∈ S, W_macro e.val * B30 ^ e.val := by
      have h3 := (hhit 3 (by omega)).2; have h2 := (hhit 2 (by omega)).2
      have h1 := (hhit 1 (by omega)).2; have h0 := (hhit 0 (by omega)).2
      simp only [mask4Word, wm30Bucket] at h0 h1 h2 h3
      rw [h3, h2, h1, h0,
          ← sum_fin192_4buckets (fun e => W_macro e.val * B30 ^ e.val) (fun e => C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1)]
      ring
    rw [huP]
    have h0 := (hhit 0 (by omega)).1; have h1 := (hhit 1 (by omega)).1
    have h2 := (hhit 2 (by omega)).1; have h3 := (hhit 3 (by omega)).1
    simp only [mask4Word, wm30Bucket] at h0 h1 h2 h3
    let g0 : ℕ → ℕ := fun c => ((cRow30 useRed c * ∑ e ∈ S, W_macro e.val * B30 ^ e.val) / S191_30) % B30
    change _ + (_ + (_ + _)) = _
    rw [h0 g0, h1 g0, h2 g0, h3 g0]
    have hsum_xs :
        (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 0 ≤ c.val ∧ c.val < 48 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          W_macro c.val * (((cRow30 useRed c.val * ∑ e ∈ S, W_macro e.val * B30 ^ e.val) / S191_30) % B30)) +
        ((∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 ≤ c.val ∧ c.val < 96 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          W_macro c.val * (((cRow30 useRed c.val * ∑ e ∈ S, W_macro e.val * B30 ^ e.val) / S191_30) % B30)) +
         ((∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 96 ≤ c.val ∧ c.val < 144 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          W_macro c.val * (((cRow30 useRed c.val * ∑ e ∈ S, W_macro e.val * B30 ^ e.val) / S191_30) % B30)) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 144 ≤ c.val ∧ c.val < 192 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          W_macro c.val * (((cRow30 useRed c.val * ∑ e ∈ S, W_macro e.val * B30 ^ e.val) / S191_30) % B30)))) =
        ∑ c ∈ S, W_macro c.val * (((cRow30 useRed c.val * ∑ e ∈ S, W_macro e.val * B30 ^ e.val) / S191_30) % B30) := by
      rw [← sum_fin192_4buckets (fun c => W_macro c.val * (((cRow30 useRed c.val * ∑ e ∈ S, W_macro e.val * B30 ^ e.val) / S191_30) % B30))
            (fun c => C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)]; ring
    rw [hsum_xs, polyEval_of_finset_W S]
    have hinner : ∑ c ∈ S, W_macro c.val * (((cRow30 useRed c.val *
            polyEval B30 192 (fun e => if he : e < 192 then if (⟨e, he⟩ : Fin 192) ∈ S then W_macro e else 0 else 0)) / S191_30) % B30) =
        ∑ c ∈ S, ∑ e ∈ S, W_macro c.val * W_macro e.val * C_of_bool useRed c e := by
      apply Finset.sum_congr rfl; intro c _
      rw [kronecker_B30_dot useRed c _ (fun e he => by simp only [he, dite_true]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]),
          Finset.mul_sum]
      simp only [Fin.is_lt, dite_true, Fin.eta, ite_mul, mul_ite, zero_mul, mul_zero]
      rw [← Finset.sum_filter, show Finset.univ.filter (fun e : Fin 192 => e ∈ S) = S by ext e; simp]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [hinner]
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro c _
    by_cases hc : C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1
    · simp only [hc, and_self, ite_true]
      apply Finset.sum_congr rfl; intro e _
      by_cases he : C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1
      · simp only [he, and_self, ite_true, macroWt_w89a]; ring
      · have hz : C_of_bool useRed a e = 0 ∨ C_of_bool useRed b e = 0 := by
          have := C_of_bool_le_one useRed a e; have := C_of_bool_le_one useRed b e; omega
        simp only [he, ite_false]; rcases hz with h0 | h0 <;> simp [h0]
    · have hz : C_of_bool useRed a c = 0 ∨ C_of_bool useRed b c = 0 := by
        have := C_of_bool_le_one useRed a c; have := C_of_bool_le_one useRed b c; omega
      simp only [hc, ite_false]; symm; apply Finset.sum_eq_zero; intro e _
      rcases hz with h0 | h0 <;> simp [h0]
  have hgoNb : ∀ (xs : List ℕ) (acc : ℕ), (∀ b ∈ xs, b < 192 ∧ isFrac a.val b = true) →
      Eval.LowerMacro.evalHK2OneA.goNb useRed a.val
        (filterOne30 (mask4C useRed a.val).1 wm30_0)
        (filterOne30 (mask4C useRed a.val).2.1 wm30_1)
        (filterOne30 (mask4C useRed a.val).2.2.1 wm30_2)
        (filterOne30 (mask4C useRed a.val).2.2.2 wm30_3) xs acc =
      acc + (xs.map (fun b => if hb : b < 192 then if a < ⟨b, hb⟩ then
        2 * s1Sum w89a Fb89a a ⟨b, hb⟩ *
          ∑ c : Fin 192, ∑ e : Fin 192, macroWt w89a c * macroWt w89a e *
            (C_of_bool useRed a c * C_of_bool useRed a e *
             C_of_bool useRed ⟨b, hb⟩ c * C_of_bool useRed ⟨b, hb⟩ e * C_of_bool useRed c e) else 0 else 0)).sum := by
    intro xs; induction xs with
    | nil => intro acc _; simp [Eval.LowerMacro.evalHK2OneA.goNb]
    | cons b bs ih =>
      intro acc hxs
      have hb := hxs b (by simp)
      let bf : Fin 192 := ⟨b, hb.1⟩
      simp only [Eval.LowerMacro.evalHK2OneA.goNb, List.map_cons, List.sum_cons, hb.1, dite_true]
      by_cases hlt : a < bf
      · have hble : Nat.ble (Nat.add a.val 1) b = true := (nat_ble_iff _ _).mpr hlt
        have hdir := (directed_tables_spec a bf hb.2).2.2.2.2.2.2
        have hs1e : s1_edge (edgeId a.val b) = s1Sum w89a Fb89a a bf := by
          simpa [s1Dir, bf, hble] using hdir
        have hqvb := hqv bf; dsimp only [bf] at hqvb; simp only [forceNat_eq] at hqvb
        simp only [hble, ↓reduceIte, forceNat_eq, nat_add_eq, nat_mul_eq]
        rw [ih _ (fun x hx => hxs x (by simp [hx])), hqvb, hs1e]
        simp only [show a < ⟨b, hb.1⟩ from hlt, ↓reduceIte]; ring
      · have hble : Nat.ble (Nat.add a.val 1) b = false := by
          cases h : Nat.ble (Nat.add a.val 1) b with
          | false => rfl
          | true => exact absurd ((nat_ble_iff _ _).mp h) hlt
        simp only [hble, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ (fun x hx => hxs x (by simp [hx]))]
        simp only [show ¬ (a < ⟨b, hb.1⟩) from hlt, ↓reduceIte, zero_add]
  unfold evalHK2OneA
  simp only [forceQuads_eq]
  have hnb := nb_list_spec a.val a.isLt
  rw [hgoNb (nb_list a.val) 0 (fun x hx => ⟨hnb.2.1 x hx, (hnb.2.2 x (hnb.2.1 x hx)).mp hx⟩), zero_add,
      sum_nb_list_eq_univ a (fun b : Fin 192 => if a < b then
        2 * s1Sum w89a Fb89a a b *
          ∑ c : Fin 192, ∑ e : Fin 192, macroWt w89a c * macroWt w89a e *
            (C_of_bool useRed a c * C_of_bool useRed a e *
             C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e) else 0) (fun b hf => by
        split_ifs
        · have hs0 : s1Sum w89a Fb89a a b = 0 := s1Sum_eq_zero_of_not_frac a b hf
          simp [hs0]
        · rfl),
      ← Finset.sum_filter]

lemma evalHK2RangeA_acc (useRed : Bool) :
    ∀ n a acc, evalHK2RangeA useRed n a acc = acc + evalHK2RangeA useRed n a 0
  | 0, _, acc => by simp [evalHK2RangeA]
  | n + 1, a, acc => by
    simp only [evalHK2RangeA, forceNat_eq, nat_add_eq, zero_add]
    rw [evalHK2RangeA_acc useRed n (a + 1) (acc + evalHK2OneA useRed a),
        evalHK2RangeA_acc useRed n (a + 1) (evalHK2OneA useRed a)]; ring

lemma evalHK2RangeA_add (useRed : Bool) :
    ∀ n1 n2 a acc,
      evalHK2RangeA useRed (n1 + n2) a acc =
        evalHK2RangeA useRed n2 (a + n1) (evalHK2RangeA useRed n1 a acc)
  | 0, n2, a, acc => by simp [evalHK2RangeA]
  | n1 + 1, n2, a, acc => by
    rw [Nat.succ_add]
    simp only [evalHK2RangeA, forceNat_eq, show Nat.add a 1 = a + 1 from rfl]
    rw [evalHK2RangeA_add useRed n1 n2 (a + 1), show a + 1 + n1 = a + (n1 + 1) by omega]

theorem subgraphSum_repK2_eq_evalHK2RangeA (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repK2 = evalHK2RangeA useRed 192 0 0 := by
  have hrange : ∀ (n a acc : ℕ), a + n ≤ 192 →
      evalHK2RangeA useRed n a acc =
        acc + ∑ x ∈ (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + n),
          evalHK2OneA useRed x.val := by
    intro n; induction n with
    | zero =>
      intro a acc _
      simp [evalHK2RangeA]
    | succ n ih =>
      intro a acc hle
      simp only [evalHK2RangeA, forceNat_eq, show Nat.add a 1 = a + 1 from rfl, nat_add_eq]
      rw [ih (a + 1) _ (by omega)]
      let af : Fin 192 := ⟨a, by omega⟩
      have hsp : (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + (n + 1)) =
          insert af ((Finset.univ : Finset (Fin 192)).filter (fun x => a + 1 ≤ x.val ∧ x.val < a + 1 + n)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, af]; omega
      rw [hsp, Finset.sum_insert (by simp [af])]; ring
  rw [hrange 192 0 0 le_rfl, zero_add]
  have hall : (Finset.univ : Finset (Fin 192)).filter (fun x => 0 ≤ x.val ∧ x.val < 0 + 192) = Finset.univ := by
    ext x; simp
  rw [hall, subgraphSum_repK2]
  simp_rw [evalHK2OneA_spec useRed]
  let f (a b : Fin 192) : ℕ :=
    s1Sum w89a Fb89a a b *
      ∑ c : Fin 192, ∑ e : Fin 192,
        macroWt w89a c * macroWt w89a e *
          (C_of_bool useRed a c * C_of_bool useRed a e *
           C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)
  have hs1_sym : ∀ a b : Fin 192, s1Sum w89a Fb89a a b = s1Sum w89a Fb89a b a := fun a b => by
    unfold s1Sum fwSum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro s _
    rw [Fb89a_symm a b s t]; ring
  have hfsym : ∀ a b, f a b = f b a := fun a b => by
    dsimp only [f]; rw [hs1_sym a b]; refine congrArg₂ (· * ·) rfl ?_
    apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro e _; ring
  have hfirr : ∀ a, f a a = 0 := fun a => by
    have hf := ((macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl).1
    dsimp only [f]; rw [s1Sum_eq_zero_of_not_frac a a hf, zero_mul]
  change ∑ a : Fin 192, ∑ b : Fin 192, f a b = _
  rw [sum_fin2_irrefl_symm f hfsym hfirr, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; dsimp only [f]; ring

private lemma evalH2K2OneA_spec (useRed : Bool) (a : Fin 192) :
    evalH2K2OneA useRed a.val =
      ∑ b ∈ Finset.univ.filter (fun b => a < b),
        2 * s1Sum w89a Fb89a a b *
          ∑ c : Fin 192, ∑ e : Fin 192,
            s1Sum w89a Fb89a c e *
              (C_of_bool useRed a c * C_of_bool useRed a e *
               C_of_bool useRed b c * C_of_bool useRed b e) := by
  have hB : ∀ bk (hbk : bk < 4), Wm71Inv bk (filterOne71 (mask4Word useRed a.val bk) (wm71Bucket bk)) ∧
      ∀ x : Fin 192, x.val ∈ (filterOne71 (mask4Word useRed a.val bk) (wm71Bucket bk)).map Prod.fst ↔
        (48 * bk ≤ x.val ∧ x.val < 48 * bk + 48 ∧ C_of_bool useRed a x = 1) := by
    intro bk hbk
    have hb := wm71Bucket_inv bk hbk
    have hf := filterOne71_inv useRed bk hbk a (wm71Bucket bk) hb.1 (fun _ => True)
      (fun x => ⟨fun hx => by rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩; have := hb.1.2 q hq; exact ⟨by omega, by omega, trivial⟩,
                 fun ⟨hlo, hhi, _⟩ => hb.2 x.val hlo hhi⟩)
    exact ⟨hf.1, fun x => by simpa using hf.2 x⟩
  have hqv : ∀ b : Fin 192,
      collectOne71C (mask4C useRed b.val).2.2.2 (filterOne71 (mask4C useRed a.val).2.2.2 wm71_3) [] 0 (fun x3 u3 =>
      collectOne71C (mask4C useRed b.val).2.2.1 (filterOne71 (mask4C useRed a.val).2.2.1 wm71_2) x3 u3 (fun x2 u2 =>
      collectOne71C (mask4C useRed b.val).2.1 (filterOne71 (mask4C useRed a.val).2.1 wm71_1) x2 u2 (fun x1 u1 =>
      collectOne71C (mask4C useRed b.val).1 (filterOne71 (mask4C useRed a.val).1 wm71_0) x1 u1
        (fun xs uP => forceNat uP (fun uP' => sumS1_71 uP' xs 0))))) =
      ∑ c : Fin 192, ∑ e : Fin 192,
        s1Sum w89a Fb89a c e *
          (C_of_bool useRed a c * C_of_bool useRed a e *
           C_of_bool useRed b c * C_of_bool useRed b e) := by
    intro b
    rw [collectOne71C_eq, collectOne71C_eq, collectOne71C_eq, collectOne71C_eq]
    simp only [forceNat_eq, sumS1_71_spec, zero_add, List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
    set S : Finset (Fin 192) := Finset.univ.filter (fun c : Fin 192 => C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)
    have hhit : ∀ bk (hbk : bk < 4),
        let ls := filterOne71 (mask4Word useRed a.val bk) (wm71Bucket bk)
        let hit := ls.filter (fun r => Nat.beq (Nat.mod (Nat.div (mask4Word useRed b.val bk) r.2.1) 2) 1)
        (∀ g : ℕ → ℕ, ((hit.map Prod.fst).reverse.map g).sum =
          ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
            g c.val) ∧
        (hit.map (fun r => r.2.2)).sum =
          ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
            B71 ^ c.val := by
      intro bk hbk; dsimp only
      have hbi := hB bk hbk
      set hit := (filterOne71 (mask4Word useRed a.val bk) (wm71Bucket bk)).filter
        (fun r => Nat.beq (Nat.mod (Nat.div (mask4Word useRed b.val bk) r.2.1) 2) 1)
      refine ⟨fun g => ?_, ?_⟩
      · rw [List.map_reverse, List.sum_reverse, List.map_map]
        have h1 := sum_wm71_bucket_filter useRed bk hbk _ hbi.1 (fun c => C_of_bool useRed a c = 1) hbi.2 b (fun c => g c.val)
        dsimp only at h1; rw [← h1]
        apply congrArg List.sum; apply List.map_congr_left; intro r hr
        have hri := hbi.1.2 r (List.mem_filter.mp hr).1
        have hr192 : r.1 < 192 := by omega
        simp only [Function.comp_apply, hr192, dite_true]
      · have h1 := sum_wm71_bucket_filter useRed bk hbk _ hbi.1 (fun c => C_of_bool useRed a c = 1) hbi.2 b (fun c => B71 ^ c.val)
        dsimp only at h1; rw [← h1]
        apply congrArg List.sum; apply List.map_congr_left; intro r hr
        have hri := hbi.1.2 r (List.mem_filter.mp hr).1
        have hr192 : r.1 < 192 := by omega
        simp only [hr192, dite_true, hri.2.2.2]
    have huP :
        (((filterOne71 (mask4C useRed a.val).2.2.2 wm71_3).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).2.2.2 q.2.1) 2) 1)).map (fun q => q.2.2)).sum +
        (((filterOne71 (mask4C useRed a.val).2.2.1 wm71_2).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).2.2.1 q.2.1) 2) 1)).map (fun q => q.2.2)).sum +
        (((filterOne71 (mask4C useRed a.val).2.1 wm71_1).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).2.1 q.2.1) 2) 1)).map (fun q => q.2.2)).sum +
        (((filterOne71 (mask4C useRed a.val).1 wm71_0).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed b.val).1 q.2.1) 2) 1)).map (fun q => q.2.2)).sum =
        ∑ e ∈ S, B71 ^ e.val := by
      have h3 := (hhit 3 (by omega)).2; have h2 := (hhit 2 (by omega)).2
      have h1 := (hhit 1 (by omega)).2; have h0 := (hhit 0 (by omega)).2
      simp only [mask4Word, wm71Bucket] at h0 h1 h2 h3
      rw [h3, h2, h1, h0,
          ← sum_fin192_4buckets (fun e => B71 ^ e.val) (fun e => C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1)]
      ring
    rw [huP]
    have h0 := (hhit 0 (by omega)).1; have h1 := (hhit 1 (by omega)).1
    have h2 := (hhit 2 (by omega)).1; have h3 := (hhit 3 (by omega)).1
    simp only [mask4Word, wm71Bucket] at h0 h1 h2 h3
    let g0 : ℕ → ℕ := fun c => ((s1Row71 c * ∑ e ∈ S, B71 ^ e.val) / S191_71) % B71
    rw [h0 g0, h1 g0, h2 g0, h3 g0]
    have hsum_xs :
        (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 0 ≤ c.val ∧ c.val < 48 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          ((s1Row71 c.val * ∑ e ∈ S, B71 ^ e.val) / S191_71) % B71) +
        ((∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 ≤ c.val ∧ c.val < 96 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          ((s1Row71 c.val * ∑ e ∈ S, B71 ^ e.val) / S191_71) % B71) +
         ((∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 96 ≤ c.val ∧ c.val < 144 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          ((s1Row71 c.val * ∑ e ∈ S, B71 ^ e.val) / S191_71) % B71) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 144 ≤ c.val ∧ c.val < 192 ∧ C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1),
          ((s1Row71 c.val * ∑ e ∈ S, B71 ^ e.val) / S191_71) % B71))) =
        ∑ c ∈ S, ((s1Row71 c.val * ∑ e ∈ S, B71 ^ e.val) / S191_71) % B71 := by
      rw [← sum_fin192_4buckets (fun c => ((s1Row71 c.val * ∑ e ∈ S, B71 ^ e.val) / S191_71) % B71)
            (fun c => C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1)]; ring
    rw [hsum_xs, polyEval_of_finset_1 S]
    have hinner : ∑ c ∈ S, ((s1Row71 c.val *
            polyEval B71 192 (fun e => if he : e < 192 then if (⟨e, he⟩ : Fin 192) ∈ S then 1 else 0 else 0)) / S191_71) % B71 =
        ∑ c ∈ S, ∑ e ∈ S, s1Sum w89a Fb89a c e := by
      apply Finset.sum_congr rfl; intro c _
      rw [kronecker_B71_dot c _ (fun e he => by simp only [he, dite_true]; split_ifs <;> omega)]
      simp only [Fin.is_lt, dite_true, Fin.eta, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, show Finset.univ.filter (fun e : Fin 192 => e ∈ S) = S by ext e; simp]
    rw [hinner]
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro c _
    by_cases hc : C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1
    · simp only [hc, and_self, ite_true]
      apply Finset.sum_congr rfl; intro e _
      by_cases he : C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1
      · simp only [he, and_self, ite_true]; ring
      · have hz : C_of_bool useRed a e = 0 ∨ C_of_bool useRed b e = 0 := by
          have := C_of_bool_le_one useRed a e; have := C_of_bool_le_one useRed b e; omega
        simp only [he, ite_false]; rcases hz with h0 | h0 <;> simp [h0]
    · have hz : C_of_bool useRed a c = 0 ∨ C_of_bool useRed b c = 0 := by
        have := C_of_bool_le_one useRed a c; have := C_of_bool_le_one useRed b c; omega
      simp only [hc, ite_false]; symm; apply Finset.sum_eq_zero; intro e _
      rcases hz with h0 | h0 <;> simp [h0]
  have hgoNb : ∀ (xs : List ℕ) (acc : ℕ), (∀ b ∈ xs, b < 192 ∧ isFrac a.val b = true) →
      Eval.LowerMacro.evalH2K2OneA.goNb useRed a.val
        (filterOne71 (mask4C useRed a.val).1 wm71_0)
        (filterOne71 (mask4C useRed a.val).2.1 wm71_1)
        (filterOne71 (mask4C useRed a.val).2.2.1 wm71_2)
        (filterOne71 (mask4C useRed a.val).2.2.2 wm71_3) xs acc =
      acc + (xs.map (fun b => if hb : b < 192 then if a < ⟨b, hb⟩ then
        2 * s1Sum w89a Fb89a a ⟨b, hb⟩ *
          ∑ c : Fin 192, ∑ e : Fin 192, s1Sum w89a Fb89a c e *
            (C_of_bool useRed a c * C_of_bool useRed a e *
             C_of_bool useRed ⟨b, hb⟩ c * C_of_bool useRed ⟨b, hb⟩ e) else 0 else 0)).sum := by
    intro xs; induction xs with
    | nil => intro acc _; simp [Eval.LowerMacro.evalH2K2OneA.goNb]
    | cons b bs ih =>
      intro acc hxs
      have hb := hxs b (by simp)
      let bf : Fin 192 := ⟨b, hb.1⟩
      simp only [Eval.LowerMacro.evalH2K2OneA.goNb, List.map_cons, List.sum_cons, hb.1, dite_true]
      by_cases hlt : a < bf
      · have hble : Nat.ble (Nat.add a.val 1) b = true := (nat_ble_iff _ _).mpr hlt
        have hdir := (directed_tables_spec a bf hb.2).2.2.2.2.2.2
        have hs1e : s1_edge (edgeId a.val b) = s1Sum w89a Fb89a a bf := by
          simpa [s1Dir, bf, hble] using hdir
        have hqvb := hqv bf; dsimp only [bf] at hqvb; simp only [forceNat_eq] at hqvb
        simp only [hble, ↓reduceIte, forceNat_eq, nat_add_eq, nat_mul_eq]
        rw [ih _ (fun x hx => hxs x (by simp [hx])), hqvb, hs1e]
        simp only [show a < ⟨b, hb.1⟩ from hlt, ↓reduceIte]; ring
      · have hble : Nat.ble (Nat.add a.val 1) b = false := by
          cases h : Nat.ble (Nat.add a.val 1) b with
          | false => rfl
          | true => exact absurd ((nat_ble_iff _ _).mp h) hlt
        simp only [hble, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ (fun x hx => hxs x (by simp [hx]))]
        simp only [show ¬ (a < ⟨b, hb.1⟩) from hlt, ↓reduceIte, zero_add]
  unfold evalH2K2OneA
  simp only [forceTriples_eq]
  have hnb := nb_list_spec a.val a.isLt
  rw [hgoNb (nb_list a.val) 0 (fun x hx => ⟨hnb.2.1 x hx, (hnb.2.2 x (hnb.2.1 x hx)).mp hx⟩), zero_add,
      sum_nb_list_eq_univ a (fun b : Fin 192 => if a < b then
        2 * s1Sum w89a Fb89a a b *
          ∑ c : Fin 192, ∑ e : Fin 192, s1Sum w89a Fb89a c e *
            (C_of_bool useRed a c * C_of_bool useRed a e *
             C_of_bool useRed b c * C_of_bool useRed b e) else 0) (fun b hf => by
        split_ifs
        · have hs0 : s1Sum w89a Fb89a a b = 0 := s1Sum_eq_zero_of_not_frac a b hf
          simp [hs0]
        · rfl),
      ← Finset.sum_filter]

lemma evalH2K2RangeA_acc (useRed : Bool) :
    ∀ n a acc, evalH2K2RangeA useRed n a acc = acc + evalH2K2RangeA useRed n a 0
  | 0, _, acc => by simp [evalH2K2RangeA]
  | n + 1, a, acc => by
    simp only [evalH2K2RangeA, forceNat_eq, nat_add_eq, zero_add]
    rw [evalH2K2RangeA_acc useRed n (a + 1) (acc + evalH2K2OneA useRed a),
        evalH2K2RangeA_acc useRed n (a + 1) (evalH2K2OneA useRed a)]; ring

lemma evalH2K2RangeA_add (useRed : Bool) :
    ∀ n1 n2 a acc,
      evalH2K2RangeA useRed (n1 + n2) a acc =
        evalH2K2RangeA useRed n2 (a + n1) (evalH2K2RangeA useRed n1 a acc)
  | 0, n2, a, acc => by simp [evalH2K2RangeA]
  | n1 + 1, n2, a, acc => by
    rw [Nat.succ_add]
    simp only [evalH2K2RangeA, forceNat_eq, show Nat.add a 1 = a + 1 from rfl]
    rw [evalH2K2RangeA_add useRed n1 n2 (a + 1), show a + 1 + n1 = a + (n1 + 1) by omega]

theorem subgraphSum_rep2K2_eq_evalH2K2RangeA (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a rep2K2 = evalH2K2RangeA useRed 192 0 0 := by
  have hrange : ∀ (n a acc : ℕ), a + n ≤ 192 →
      evalH2K2RangeA useRed n a acc =
        acc + ∑ x ∈ (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + n),
          evalH2K2OneA useRed x.val := by
    intro n; induction n with
    | zero =>
      intro a acc _
      simp [evalH2K2RangeA]
    | succ n ih =>
      intro a acc hle
      simp only [evalH2K2RangeA, forceNat_eq, show Nat.add a 1 = a + 1 from rfl, nat_add_eq]
      rw [ih (a + 1) _ (by omega)]
      let af : Fin 192 := ⟨a, by omega⟩
      have hsp : (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + (n + 1)) =
          insert af ((Finset.univ : Finset (Fin 192)).filter (fun x => a + 1 ≤ x.val ∧ x.val < a + 1 + n)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, af]; omega
      rw [hsp, Finset.sum_insert (by simp [af])]; ring
  rw [hrange 192 0 0 le_rfl, zero_add]
  have hall : (Finset.univ : Finset (Fin 192)).filter (fun x => 0 ≤ x.val ∧ x.val < 0 + 192) = Finset.univ := by
    ext x; simp
  rw [hall, subgraphSum_rep2K2]
  simp_rw [evalH2K2OneA_spec useRed]
  let f (a b : Fin 192) : ℕ :=
    s1Sum w89a Fb89a a b *
      ∑ c : Fin 192, ∑ e : Fin 192,
        s1Sum w89a Fb89a c e *
          (C_of_bool useRed a c * C_of_bool useRed a e *
           C_of_bool useRed b c * C_of_bool useRed b e)
  have hs1_sym : ∀ a b : Fin 192, s1Sum w89a Fb89a a b = s1Sum w89a Fb89a b a := fun a b => by
    unfold s1Sum fwSum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro s _
    rw [Fb89a_symm a b s t]; ring
  have hfsym : ∀ a b, f a b = f b a := fun a b => by
    dsimp only [f]; rw [hs1_sym a b]; refine congrArg₂ (· * ·) rfl ?_
    apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro e _; ring
  have hfirr : ∀ a, f a a = 0 := fun a => by
    have hf := ((macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl).1
    dsimp only [f]; rw [s1Sum_eq_zero_of_not_frac a a hf, zero_mul]
  change ∑ a : Fin 192, ∑ b : Fin 192, f a b = _
  rw [sum_fin2_irrefl_symm f hfsym hfirr, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; dsimp only [f]; ring

private lemma countCommon3_kron (useRed : Bool) (a1 a0 a2 : Fin 192) :
    let s0 := filterOne30 (mask4C useRed a1.val).1 wm30_0
    let s1 := filterOne30 (mask4C useRed a1.val).2.1 wm30_1
    let s2 := filterOne30 (mask4C useRed a1.val).2.2.1 wm30_2
    let s3 := filterOne30 (mask4C useRed a1.val).2.2.2 wm30_3
    let uP := sumWP30 (mask4C useRed a0.val).1 s0
                (sumWP30 (mask4C useRed a0.val).2.1 s1
                  (sumWP30 (mask4C useRed a0.val).2.2.1 s2
                    (sumWP30 (mask4C useRed a0.val).2.2.2 s3 0)))
    ((cRow30 useRed a2.val * uP) / S191_30) % B30 =
      ∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
        C_of_bool useRed a2 a3 * macroWt w89a a3 := by
  dsimp only
  have hB : ∀ bk (hbk : bk < 4), Wm30Inv bk (filterOne30 (mask4Word useRed a1.val bk) (wm30Bucket bk)) ∧
      ∀ x : Fin 192, x.val ∈ (filterOne30 (mask4Word useRed a1.val bk) (wm30Bucket bk)).map Prod.fst ↔
        (48 * bk ≤ x.val ∧ x.val < 48 * bk + 48 ∧ C_of_bool useRed a1 x = 1) := by
    intro bk hbk
    have hb := wm30Bucket_inv bk hbk
    have hf := filterOne30_inv useRed bk hbk a1 (wm30Bucket bk) hb.1 (fun _ => True)
      (fun x => ⟨fun hx => by rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩; have := hb.1.2 q hq; exact ⟨by omega, by omega, trivial⟩,
                 fun ⟨hlo, hhi, _⟩ => hb.2 x.val hlo hhi⟩)
    exact ⟨hf.1, fun x => by simpa using hf.2 x⟩
  have hwp : ∀ bk (hbk : bk < 4),
      let ls := filterOne30 (mask4Word useRed a1.val bk) (wm30Bucket bk)
      ((ls.filter (fun r => Nat.beq (Nat.mod (Nat.div (mask4Word useRed a0.val bk) r.2.1) 2) 1)).map (fun r => r.2.2.2)).sum =
        ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 48 * bk ≤ c.val ∧ c.val < 48 * bk + 48 ∧ C_of_bool useRed a1 c = 1 ∧ C_of_bool useRed a0 c = 1),
          W_macro c.val * B30 ^ c.val := by
    intro bk hbk; dsimp only
    have hbi := hB bk hbk
    have h1 := sum_wm30_bucket_filter useRed bk hbk _ hbi.1 (fun c => C_of_bool useRed a1 c = 1) hbi.2 a0 (fun c => W_macro c.val * B30 ^ c.val)
    dsimp only at h1; rw [← h1]
    apply congrArg List.sum; apply List.map_congr_left; intro r hr
    have hri := hbi.1.2 r (List.mem_filter.mp hr).1
    have hr192 : r.1 < 192 := by omega
    simp only [hr192, dite_true, hri.2.2.2.2]
  set S : Finset (Fin 192) := Finset.univ.filter (fun c : Fin 192 => C_of_bool useRed a1 c = 1 ∧ C_of_bool useRed a0 c = 1)
  rw [sumWP30_eq, sumWP30_eq, sumWP30_eq, sumWP30_eq, zero_add]
  have huP :
      (((filterOne30 (mask4C useRed a1.val).2.2.2 wm30_3).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed a0.val).2.2.2 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum +
      (((filterOne30 (mask4C useRed a1.val).2.2.1 wm30_2).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed a0.val).2.2.1 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum +
      (((filterOne30 (mask4C useRed a1.val).2.1 wm30_1).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed a0.val).2.1 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum +
      (((filterOne30 (mask4C useRed a1.val).1 wm30_0).filter (fun q => Nat.beq (Nat.mod (Nat.div (mask4C useRed a0.val).1 q.2.1) 2) 1)).map (fun q => q.2.2.2)).sum =
      ∑ e ∈ S, W_macro e.val * B30 ^ e.val := by
    have h3 := hwp 3 (by omega); have h2 := hwp 2 (by omega)
    have h1 := hwp 1 (by omega); have h0 := hwp 0 (by omega)
    simp only [mask4Word, wm30Bucket] at h0 h1 h2 h3
    rw [h3, h2, h1, h0,
        ← sum_fin192_4buckets (fun e => W_macro e.val * B30 ^ e.val) (fun e => C_of_bool useRed a1 e = 1 ∧ C_of_bool useRed a0 e = 1)]
    ring
  rw [huP, polyEval_of_finset_W S,
      kronecker_B30_dot useRed a2 _ (fun e he => by simp only [he, dite_true]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _])]
  apply Finset.sum_congr rfl; intro a3 _
  simp only [Fin.is_lt, dite_true, Fin.eta, S, Finset.mem_filter, Finset.mem_univ, true_and, macroWt_w89a]
  by_cases h10 : C_of_bool useRed a1 a3 = 1 ∧ C_of_bool useRed a0 a3 = 1
  · simp only [h10, and_self, ↓reduceIte]; ring
  · have hz : C_of_bool useRed a1 a3 = 0 ∨ C_of_bool useRed a0 a3 = 0 := by
      have := C_of_bool_le_one useRed a1 a3; have := C_of_bool_le_one useRed a0 a3; omega
    simp only [h10, ↓reduceIte, zero_mul]
    rcases hz with h0 | h0 <;> simp [h0]

lemma evalHP3RangeA1_acc (useRed : Bool) :
    ∀ n a acc, evalHP3RangeA1 useRed n a acc = acc + evalHP3RangeA1 useRed n a 0
  | 0, _, acc => by simp [evalHP3RangeA1]
  | n + 1, a, acc => by
    simp only [evalHP3RangeA1, forceNat_eq, nat_add_eq, zero_add]
    rw [evalHP3RangeA1_acc useRed n (a + 1) (acc + evalHP3OneA1 useRed a),
        evalHP3RangeA1_acc useRed n (a + 1) (evalHP3OneA1 useRed a)]; ring

lemma evalHP3RangeA1_add (useRed : Bool) :
    ∀ n1 n2 a acc,
      evalHP3RangeA1 useRed (n1 + n2) a acc =
        evalHP3RangeA1 useRed n2 (a + n1) (evalHP3RangeA1 useRed n1 a acc)
  | 0, n2, a, acc => by simp [evalHP3RangeA1]
  | n1 + 1, n2, a, acc => by
    rw [Nat.succ_add]
    simp only [evalHP3RangeA1, forceNat_eq, show Nat.add a 1 = a + 1 from rfl]
    rw [evalHP3RangeA1_add useRed n1 n2 (a + 1), show a + 1 + n1 = a + (n1 + 1) by omega]

private lemma evalHP3OneA1_spec (useRed : Bool) (a1 : Fin 192) :
    evalHP3OneA1 useRed a1.val =
      ∑ a0 : Fin 192, ∑ a2 : Fin 192,
        C_of_bool useRed a0 a2 *
        (∑ s1 : Fin 40, w89a a1 s1 * fwSum w89a Fb89a a1 a0 s1 * fwSum w89a Fb89a a1 a2 s1) *
        (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
          C_of_bool useRed a2 a3 * macroWt w89a a3) := by
  let g (a0 a2 : Fin 192) : ℕ :=
    C_of_bool useRed a0 a2 *
    (∑ s1 : Fin 40, w89a a1 s1 * fwSum w89a Fb89a a1 a0 s1 * fwSum w89a Fb89a a1 a2 s1) *
    (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
      C_of_bool useRed a2 a3 * macroWt w89a a3)
  have hgsym : ∀ a0 a2, g a0 a2 = g a2 a0 := fun a0 a2 => by
    dsimp only [g]
    rw [C_of_bool_symm useRed a0 a2]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
    · apply Finset.sum_congr rfl; intro s1 _; ring
    · apply Finset.sum_congr rfl; intro a3 _; ring
  have hwdot : ∀ (a0 a2 : Fin 192), isFrac a1.val a0.val = true → isFrac a1.val a2.val = true →
      wDotList (W_q a1.val) (Eval.LowerMacro.fwDirLocal a1.val a0.val) (Eval.LowerMacro.fwDirLocal a1.val a2.val) =
        ∑ s1 : Fin 40, w89a a1 s1 * fwSum w89a Fb89a a1 a0 s1 * fwSum w89a Fb89a a1 a2 s1 := by
    intro a0 a2 hf0 hf2
    have hwa := W_q_spec a1.val a1.isLt
    have hd0 := directed_tables_spec a1 a0 hf0
    have hd2 := directed_tables_spec a1 a2 hf2
    rw [fwDirLocal_eq_fwDir, fwDirLocal_eq_fwDir, wDotList_spec (by omega) (by omega), hwa.1,
        ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro s1 _
    rw [hd0.2.2.2.2.2.1 s1, hd2.2.2.2.2.2.1 s1]; rfl
  let s0 := filterOne30 (mask4C useRed a1.val).1 wm30_0
  let s1 := filterOne30 (mask4C useRed a1.val).2.1 wm30_1
  let s2 := filterOne30 (mask4C useRed a1.val).2.2.1 wm30_2
  let s3 := filterOne30 (mask4C useRed a1.val).2.2.2 wm30_3
  have hgo2 : ∀ (a0 : Fin 192) (hf0 : isFrac a1.val a0.val = true) (xs : List ℕ) (acc : ℕ),
      (∀ x ∈ xs, x < 192 ∧ isFrac a1.val x = true) →
      let uP' := sumWP30 (mask4C useRed a0.val).1 s0
                   (sumWP30 (mask4C useRed a0.val).2.1 s1
                     (sumWP30 (mask4C useRed a0.val).2.2.1 s2
                       (sumWP30 (mask4C useRed a0.val).2.2.2 s3 0)))
      Eval.LowerMacro.evalHP3OneA1.go0.go2 useRed (W_q a1.val) (Eval.LowerMacro.fwDirLocal a1.val a0.val)
        (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1
        (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2 uP'
        (xs.map (fun x => (x, Eval.LowerMacro.fwDirLocal a1.val x))) acc =
      acc + (xs.map (fun x => if hx : x < 192 then 2 * g a0 ⟨x, hx⟩ else 0)).sum := by
    intro a0 hf0 xs
    induction xs with
    | nil => intro acc _; simp [Eval.LowerMacro.evalHP3OneA1.go0.go2]
    | cons a2 rest ih =>
      intro acc hxs
      have ha2 := hxs a2 (by simp)
      let a2f : Fin 192 := ⟨a2, ha2.1⟩
      have hm := mask4C_spec useRed a0.val a2 a0.isLt ha2.1
      have hbit := getBit4F_eq_getBit4 (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1
        (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2 a2 ha2.1
      simp only [List.map_cons, List.sum_cons, Eval.LowerMacro.evalHP3OneA1.go0.go2,
        hbit, hm, ha2.1, dite_true]
      by_cases hc : C_of_bool useRed a0 a2f = 1
      · have hbq : Nat.beq (C_of_bool useRed a0 a2f) 1 = true := (nat_beq_iff _ _).mpr hc
        dsimp only [a2f] at hbq
        simp only [hbq, ↓reduceIte, forceNat_eq, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
        rw [ih _ (fun x hx => hxs x (by simp [hx])), hwdot a0 a2f hf0 ha2.2,
            countCommon3_kron useRed a1 a0 a2f]
        dsimp only [g, a2f]; rw [hc]; ring
      · have h0 : C_of_bool useRed a0 a2f = 0 := by have := C_of_bool_le_one useRed a0 a2f; omega
        have hbq : Nat.beq (C_of_bool useRed a0 a2f) 1 = false := nat_beq_false_of_ne hc
        dsimp only [a2f] at hbq h0
        simp only [hbq, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ (fun x hx => hxs x (by simp [hx]))]
        dsimp only [g]; simp [h0]
  have hgo0 : ∀ (xs : List ℕ) (P : Fin 192 → Prop) [DecidablePred P] (acc : ℕ),
      xs.Pairwise (· < ·) →
      (∀ x ∈ xs, x < 192 ∧ isFrac a1.val x = true) →
      (∀ x : Fin 192, x.val ∈ xs ↔ P x) →
      Eval.LowerMacro.evalHP3OneA1.go0 useRed (W_q a1.val) s0 s1 s2 s3
        (xs.map (fun x => (x, Eval.LowerMacro.fwDirLocal a1.val x))) acc =
      acc + ∑ x ∈ Finset.univ.filter P, ∑ y ∈ Finset.univ.filter P, g x y := by
    intro xs
    induction xs with
    | nil =>
      intro P _ acc _ _ hmem
      have hempty : (Finset.univ : Finset (Fin 192)).filter P = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hp; have := (hmem x).mpr hp; simp at this
      simp [Eval.LowerMacro.evalHP3OneA1.go0, hempty]
    | cons a0 rest ih =>
      intro P _ acc hpw hxs hmem
      have ha0 := hxs a0 (by simp)
      let a0f : Fin 192 := ⟨a0, ha0.1⟩
      rw [List.pairwise_cons] at hpw
      have hrest_xs : ∀ x ∈ rest, x < 192 ∧ isFrac a1.val x = true := fun x hx => hxs x (by simp [hx])
      let Prest : Fin 192 → Prop := fun x => P x ∧ a0f < x
      have hmem_rest : ∀ x : Fin 192, x.val ∈ rest ↔ Prest x := by
        intro x; constructor
        · intro hx
          exact ⟨(hmem x).mp (by simp [hx]), hpw.1 x.val hx⟩
        · rintro ⟨hpx, hlt⟩
          have hx' := (hmem x).mpr hpx
          rcases List.mem_cons.mp hx' with hEq | hIn
          · exact absurd hEq (by rw [Fin.lt_def] at hlt; dsimp only [a0f] at hlt; omega)
          · exact hIn
      have hfilt : (Finset.univ : Finset (Fin 192)).filter P = insert a0f (Finset.univ.filter Prest) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prest]
        constructor
        · intro hpx
          rcases List.mem_cons.mp ((hmem x).mpr hpx) with hEq | hIn
          · exact Or.inl (Fin.ext hEq)
          · exact Or.inr ⟨hpx, hpw.1 x.val hIn⟩
        · rintro (rfl | ⟨hpx, _⟩)
          · exact (hmem a0f).mp (by simp [a0f])
          · exact hpx
      have hnmem : a0f ∉ (Finset.univ : Finset (Fin 192)).filter Prest := by
        simp [Prest]
      have hdiag :
          (if Nat.beq (getBit4F (mask4C useRed a0).1 (mask4C useRed a0).2.1
                (mask4C useRed a0).2.2.1 (mask4C useRed a0).2.2.2 a0) 1 then
            Nat.mul (wDotList (W_q a1.val) (Eval.LowerMacro.fwDirLocal a1.val a0) (Eval.LowerMacro.fwDirLocal a1.val a0))
              (Nat.mod (Nat.div (Nat.mul (cRow30 useRed a0)
                (sumWP30 (mask4C useRed a0).1 s0
                  (sumWP30 (mask4C useRed a0).2.1 s1
                    (sumWP30 (mask4C useRed a0).2.2.1 s2
                      (sumWP30 (mask4C useRed a0).2.2.2 s3 0))))) S191_30) B30)
           else 0) = g a0f a0f := by
        rw [getBit4F_eq_getBit4 _ _ _ _ a0 ha0.1, mask4C_spec useRed a0 a0 ha0.1 ha0.1]
        by_cases hc : C_of_bool useRed a0f a0f = 1
        · have hbq : Nat.beq (C_of_bool useRed a0f a0f) 1 = true := (nat_beq_iff _ _).mpr hc
          dsimp only [a0f] at hbq
          simp only [hbq, ↓reduceIte, nat_mul_eq, nat_div_eq, nat_mod_eq]
          rw [hwdot a0f a0f ha0.2 ha0.2, countCommon3_kron useRed a1 a0f a0f]
          dsimp only [g, a0f]; rw [hc]; ring
        · have h0 : C_of_bool useRed a0f a0f = 0 := by have := C_of_bool_le_one useRed a0f a0f; omega
          have hbq : Nat.beq (C_of_bool useRed a0f a0f) 1 = false := nat_beq_false_of_ne hc
          dsimp only [a0f] at hbq h0
          simp only [hbq, Bool.false_eq_true, ↓reduceIte]
          dsimp only [g, a0f]; simp [h0]
      simp only [List.map_cons, Eval.LowerMacro.evalHP3OneA1.go0, forceNat_eq, nat_add_eq]
      rw [hdiag, hgo2 a0f ha0.2 rest 0 hrest_xs, zero_add,
          list_sum_fin192_of_pairwise hpw.2 (fun x hx => (hrest_xs x hx).1) Prest hmem_rest (fun x => 2 * g a0f x),
          ih Prest _ hpw.2 hrest_xs hmem_rest]
      rw [hfilt, Finset.sum_insert hnmem, Finset.sum_insert hnmem]
      have hsym_sum : ∑ x ∈ Finset.univ.filter Prest, ∑ y ∈ insert a0f (Finset.univ.filter Prest), g x y =
          (∑ x ∈ Finset.univ.filter Prest, g a0f x) +
          ∑ x ∈ Finset.univ.filter Prest, ∑ y ∈ Finset.univ.filter Prest, g x y := by
        trans ∑ x ∈ Finset.univ.filter Prest, (g a0f x + ∑ y ∈ Finset.univ.filter Prest, g x y)
        · apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_insert hnmem, hgsym x a0f]
        · rw [Finset.sum_add_distrib]
      rw [hsym_sum, ← Finset.mul_sum]; ring
  unfold evalHP3OneA1
  simp only [forceNatList_eq, forceFwList_eq, forceQuads_eq]
  have hnb := nb_list_spec a1.val a1.isLt
  rw [hgo0 (nb_list a1.val) (fun x => isFrac a1.val x.val = true) 0 hnb.1
        (fun x hx => ⟨hnb.2.1 x hx, (hnb.2.2 x (hnb.2.1 x hx)).mp hx⟩)
        (fun x => hnb.2.2 x.val x.isLt), zero_add]
  have hzero_l : ∀ x y : Fin 192, isFrac a1.val x.val = false → g x y = 0 := fun x y hf => by
    dsimp only [g]
    have hfw : ∀ s1 : Fin 40, fwSum w89a Fb89a a1 x s1 = 0 := fun s1 => fwSum_eq_zero_of_not_frac a1 x s1 hf
    simp [hfw]
  have hzero_r : ∀ x y : Fin 192, isFrac a1.val y.val = false → g x y = 0 := fun x y hf => by
    rw [hgsym x y]; exact hzero_l y x hf
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro a0 _
  by_cases hf0 : isFrac a1.val a0.val = true
  · simp only [hf0, ↓reduceIte, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a2 _
    cases hf2 : isFrac a1.val a2.val
    · simp only [Bool.false_eq_true, ite_false]; exact (hzero_r a0 a2 hf2).symm
    · simp [g]
  · have hf0' : isFrac a1.val a0.val = false := Bool.eq_false_iff.mpr hf0
    simp only [hf0', Bool.false_eq_true, ite_false]
    symm; apply Finset.sum_eq_zero; intro a2 _; exact hzero_l a0 a2 hf0'

theorem subgraphSum_repP3_eq_evalHP3RangeA1 (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repP3 = evalHP3RangeA1 useRed 192 0 0 := by
  have hrange : ∀ (n a acc : ℕ), a + n ≤ 192 →
      evalHP3RangeA1 useRed n a acc =
        acc + ∑ x ∈ (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + n),
          evalHP3OneA1 useRed x.val := by
    intro n; induction n with
    | zero =>
      intro a acc _
      simp [evalHP3RangeA1]
    | succ n ih =>
      intro a acc hle
      simp only [evalHP3RangeA1, forceNat_eq, show Nat.add a 1 = a + 1 from rfl, nat_add_eq]
      rw [ih (a + 1) _ (by omega)]
      let af : Fin 192 := ⟨a, by omega⟩
      have hsp : (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + (n + 1)) =
          insert af ((Finset.univ : Finset (Fin 192)).filter (fun x => a + 1 ≤ x.val ∧ x.val < a + 1 + n)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, af]; omega
      rw [hsp, Finset.sum_insert (by simp [af])]; ring
  rw [hrange 192 0 0 le_rfl, zero_add]
  have hall : (Finset.univ : Finset (Fin 192)).filter (fun x => 0 ≤ x.val ∧ x.val < 0 + 192) = Finset.univ := by
    ext x; simp
  rw [hall, subgraphSum_repP3 w89a (C_of_bool useRed) Fb89a Fb89a_symm]
  apply Finset.sum_congr rfl; intro a1 _
  exact (evalHP3OneA1_spec useRed a1).symm

private lemma filterFwBit4F_spec (useRed : Bool) (a0 a1 : Fin 192) :
    ∀ (xs : List (ℕ × List ℕ)),
      (∀ p ∈ xs, p.1 < 192 ∧ p.2.length = 40 ∧
        ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s) →
      (∀ p ∈ filterFwBit4F (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1
          (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 xs,
        p.1 < 192 ∧ p.2.length = 40 ∧
          ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s) ∧
      ∀ (g : ℕ × List ℕ → ℕ),
        ((filterFwBit4F (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1
          (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 xs).map g).sum =
        (xs.map (fun p => if hp : p.1 < 192 then C_of_bool useRed a1 ⟨p.1, hp⟩ * g p else 0)).sum
  | [], _ => ⟨fun _ hp => by simp [filterFwBit4F] at hp, fun _ => by simp [filterFwBit4F]⟩
  | (a, fw) :: rest, hxs => by
    have ha := hxs (a, fw) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < 192 ∧ p.2.length = 40 ∧
        ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s :=
      fun p hp => hxs p (by simp [hp])
    have ih := filterFwBit4F_spec useRed a0 a1 rest hrest
    let af : Fin 192 := ⟨a, ha.1⟩
    have hm1 : getBit4F (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1
        (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 a = C_of_bool useRed a1 af := by
      rw [getBit4F_eq_getBit4 _ _ _ _ a ha.1, mask4C_spec useRed a1.val a a1.isLt ha.1]
    simp only [filterFwBit4F, hm1]
    by_cases hc : C_of_bool useRed a1 af = 1
    · have hbq : Nat.beq (C_of_bool useRed a1 af) 1 = true := (nat_beq_iff _ _).mpr hc
      simp only [hbq, ↓reduceIte]
      refine ⟨fun p hp => ?_, fun g => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ha
        · exact ih.1 p hp'
      · simp only [List.map_cons, List.sum_cons, ha.1, dite_true, ih.2 g]
        dsimp only [af] at hc; rw [hc, one_mul]
    · have h0 : C_of_bool useRed a1 af = 0 := by have := C_of_bool_le_one useRed a1 af; omega
      have hbq : Nat.beq (C_of_bool useRed a1 af) 1 = false := nat_beq_false_of_ne hc
      simp only [hbq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun g => ?_⟩
      simp only [List.map_cons, List.sum_cons, ha.1, dite_true, ih.2 g]
      dsimp only [af] at h0; rw [h0, zero_mul, zero_add]

private lemma sumFwMasked1F_spec (useRed : Bool) (a0 a2 : Fin 192) :
    ∀ (xs : List (ℕ × List ℕ)) (acc : List ℕ),
      acc.length = 40 →
      (∀ p ∈ xs, p.1 < 192 ∧ p.2.length = 40 ∧
        ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s) →
      (sumFwMasked1F
        (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1
        (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2 xs acc).length = 40 ∧
      ∀ s : Fin 40,
        (sumFwMasked1F
          (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1
          (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2 xs acc)[s.val]! =
        acc[s.val]! + (xs.map (fun p => if hp : p.1 < 192 then
          C_of_bool useRed a2 ⟨p.1, hp⟩ * fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s else 0)).sum
  | [], acc, hacc, _ => ⟨hacc, fun _ => by simp [sumFwMasked1F]⟩
  | (a3, fw3) :: rest, acc, hacc, hxs => by
    have h3 := hxs (a3, fw3) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < 192 ∧ p.2.length = 40 ∧
        ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s :=
      fun p hp => hxs p (by simp [hp])
    let a3f : Fin 192 := ⟨a3, h3.1⟩
    have hm2 : getBit4F (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1
        (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2 a3 = C_of_bool useRed a2 a3f := by
      rw [getBit4F_eq_getBit4 _ _ _ _ a3 h3.1, mask4C_spec useRed a2.val a3 a2.isLt h3.1]
    simp only [sumFwMasked1F, hm2, List.map_cons, List.sum_cons, h3.1, dite_true]
    by_cases hok : C_of_bool useRed a2 a3f = 1
    · have hc : Nat.beq (C_of_bool useRed a2 a3f) 1 = true := (nat_beq_iff _ _).mpr hok
      have h3len : fw3.length = 40 := h3.2.1
      have hva := vecAdd_spec acc fw3 (by omega)
      have hvalen : (vecAdd acc fw3).length = 40 := by rw [hva.1, hacc]
      have ih := sumFwMasked1F_spec useRed a0 a2 rest (vecAdd acc fw3) hvalen hrest
      simp only [hc, ↓reduceIte]
      refine ⟨ih.1, fun s => ?_⟩
      rw [ih.2 s, hva.2 s.val (by omega), h3.2.2 h3.1 s]
      dsimp only [a3f] at hok; rw [hok]; ring
    · have hz : C_of_bool useRed a2 a3f = 0 := by have := C_of_bool_le_one useRed a2 a3f; omega
      have hc : Nat.beq (C_of_bool useRed a2 a3f) 1 = false := nat_beq_false_of_ne hok
      have ih := sumFwMasked1F_spec useRed a0 a2 rest acc hacc hrest
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun s => ?_⟩
      rw [ih.2 s]; dsimp only [a3f] at hz; simp [hz]

lemma evalHK13RangeA0_acc (useRed : Bool) :
    ∀ n a acc, evalHK13RangeA0 useRed n a acc = acc + evalHK13RangeA0 useRed n a 0
  | 0, _, acc => by simp [evalHK13RangeA0]
  | n + 1, a, acc => by
    simp only [evalHK13RangeA0, forceNat_eq, nat_add_eq, zero_add]
    rw [evalHK13RangeA0_acc useRed n (a + 1) (acc + evalHK13OneA0 useRed a),
        evalHK13RangeA0_acc useRed n (a + 1) (evalHK13OneA0 useRed a)]; ring

lemma evalHK13RangeA0_add (useRed : Bool) :
    ∀ n1 n2 a acc,
      evalHK13RangeA0 useRed (n1 + n2) a acc =
        evalHK13RangeA0 useRed n2 (a + n1) (evalHK13RangeA0 useRed n1 a acc)
  | 0, n2, a, acc => by simp [evalHK13RangeA0]
  | n1 + 1, n2, a, acc => by
    rw [Nat.succ_add]
    simp only [evalHK13RangeA0, forceNat_eq, show Nat.add a 1 = a + 1 from rfl]
    rw [evalHK13RangeA0_add useRed n1 n2 (a + 1), show a + 1 + n1 = a + (n1 + 1) by omega]

private lemma evalHK13OneA0_spec (useRed : Bool) (a0 : Fin 192) :
    evalHK13OneA0 useRed a0.val =
      ∑ a1 : Fin 192, ∑ a2 : Fin 192,
        C_of_bool useRed a1 a2 *
        ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1 s0 * fwSum w89a Fb89a a0 a2 s0 *
          ∑ a3 : Fin 192, C_of_bool useRed a1 a3 * C_of_bool useRed a2 a3 * fwSum w89a Fb89a a0 a3 s0 := by
  have hnb := nb_list_spec a0.val a0.isLt
  let fwNbs := (nb_list a0.val).map (fun x => (x, Eval.LowerMacro.fwDirLocal a0.val x))
  have hfw_inv : ∀ p ∈ fwNbs, p.1 < 192 ∧ p.2.length = 40 ∧
      ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    have hx192 := hnb.2.1 x hx
    have hfx := (hnb.2.2 x hx192).mp hx
    have hd := directed_tables_spec a0 ⟨x, hx192⟩ hfx
    refine ⟨hx192, by rw [fwDirLocal_eq_fwDir]; exact hd.2.2.1, fun hp' s => ?_⟩
    rw [fwDirLocal_eq_fwDir]; exact hd.2.2.2.2.2.1 s
  have hz40 : zero40A.length = 40 ∧ ∀ s < 40, zero40A[s]! = 0 := by
    refine ⟨by simp [zero40A], fun s hs => ?_⟩
    rw [List.getElem!_eq_getElem?_getD, zero40A, List.getElem?_replicate]
    simp [hs]
  have hacc3 : ∀ a1 a2 : Fin 192,
      let fw1Nbs := filterFwBit4F
        (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1
        (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 fwNbs
      (sumFwMasked1F
        (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1
        (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2 fw1Nbs zero40A).length = 40 ∧
      ∀ s0 : Fin 40,
        (sumFwMasked1F
          (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1
          (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2 fw1Nbs zero40A)[s0.val]! =
        ∑ a3 : Fin 192, C_of_bool useRed a1 a3 * C_of_bool useRed a2 a3 * fwSum w89a Fb89a a0 a3 s0 := by
    intro a1 a2
    have hf1 := filterFwBit4F_spec useRed a0 a1 fwNbs hfw_inv
    have hs := sumFwMasked1F_spec useRed a0 a2 _ zero40A hz40.1 hf1.1
    refine ⟨hs.1, fun s0 => ?_⟩
    rw [hs.2 s0, hz40.2 s0.val s0.isLt, zero_add,
        hf1.2 (fun p => if hp : p.1 < 192 then C_of_bool useRed a2 ⟨p.1, hp⟩ * fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s0 else 0)]
    have hmap : (fwNbs.map (fun p => if hp : p.1 < 192 then
        C_of_bool useRed a1 ⟨p.1, hp⟩ *
          (if hp' : p.1 < 192 then C_of_bool useRed a2 ⟨p.1, hp'⟩ * fwSum w89a Fb89a a0 ⟨p.1, hp'⟩ s0 else 0)
        else 0)) =
        fwNbs.map (fun p => if hp : p.1 < 192 then
          C_of_bool useRed a1 ⟨p.1, hp⟩ * C_of_bool useRed a2 ⟨p.1, hp⟩ * fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s0 else 0) := by
      apply List.map_congr_left; intro p _
      by_cases hp : p.1 < 192
      · simp only [hp, dite_true, mul_assoc]
      · simp only [hp, dite_false]
    rw [hmap]
    dsimp only [fwNbs]
    rw [List.map_map]
    exact sum_nb_list_eq_univ a0
      (fun a3 : Fin 192 => C_of_bool useRed a1 a3 * C_of_bool useRed a2 a3 * fwSum w89a Fb89a a0 a3 s0)
      (fun a3 hf => by rw [fwSum_eq_zero_of_not_frac a0 a3 s0 hf, mul_zero])
  have hgo2 : ∀ (a1 : Fin 192) (w1 : List ℕ), w1.length = 40 →
      (∀ s0 : Fin 40, w1[s0.val]! = w89a a0 s0 * fwSum w89a Fb89a a0 a1 s0) →
      let fw1Nbs := filterFwBit4F
        (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1
        (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 fwNbs
      ∀ (xs2 : List (ℕ × List ℕ)) (acc : ℕ),
        (∀ p ∈ xs2, p.1 < 192 ∧ p.2.length = 40 ∧
          ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s) →
        evalHK13Go2 useRed w1 fw1Nbs xs2 acc =
        acc + (xs2.map (fun p => if hp : p.1 < 192 then
          ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1 s0 * fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s0 *
            ∑ a3 : Fin 192, C_of_bool useRed a1 a3 * C_of_bool useRed ⟨p.1, hp⟩ a3 * fwSum w89a Fb89a a0 a3 s0
          else 0)).sum := by
    intro a1 w1 hw1len hw1spec fw1Nbs xs2
    induction xs2 with
    | nil => intro acc _; simp [evalHK13Go2]
    | cons p rest ih =>
      rcases p with ⟨a2, fw2⟩
      intro acc hxs
      have h2 := hxs (a2, fw2) (by simp)
      let a2f : Fin 192 := ⟨a2, h2.1⟩
      have ha3 := hacc3 a1 a2f; dsimp only [a2f] at ha3
      simp only [evalHK13Go2, forceNat_eq, nat_add_eq, List.map_cons, List.sum_cons, h2.1, dite_true]
      rw [ih _ (fun q hq => hxs q (by simp [hq])),
          wDotList_spec (hw1len.trans h2.2.1.symm) (h2.2.1.trans ha3.1.symm), hw1len,
          ← Fin.sum_univ_eq_sum_range]
      have hsum : (∑ s0 : Fin 40, w1[s0.val]! * fw2[s0.val]! *
          (sumFwMasked1F
            (mask4C useRed a2).1 (mask4C useRed a2).2.1
            (mask4C useRed a2).2.2.1 (mask4C useRed a2).2.2.2 fw1Nbs zero40A)[s0.val]!) =
          ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1 s0 * fwSum w89a Fb89a a0 a2f s0 *
            ∑ a3 : Fin 192, C_of_bool useRed a1 a3 * C_of_bool useRed a2f a3 * fwSum w89a Fb89a a0 a3 s0 := by
        apply Finset.sum_congr rfl; intro s0 _
        rw [hw1spec s0, h2.2.2 h2.1 s0, ha3.2 s0]
      rw [hsum]; ring
  have hgo1 : ∀ (xs1 : List (ℕ × List ℕ)) (acc : ℕ),
      (∀ p ∈ xs1, p.1 < 192 ∧ p.2.length = 40 ∧
        ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s) →
      Eval.LowerMacro.evalHK13OneA0.go1 useRed (W_q a0.val) fwNbs xs1 acc =
      acc + (xs1.map (fun p => if hp : p.1 < 192 then
        ∑ a2 : Fin 192, C_of_bool useRed ⟨p.1, hp⟩ a2 *
          ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s0 * fwSum w89a Fb89a a0 a2 s0 *
            ∑ a3 : Fin 192, C_of_bool useRed ⟨p.1, hp⟩ a3 * C_of_bool useRed a2 a3 * fwSum w89a Fb89a a0 a3 s0
        else 0)).sum := by
    intro xs1
    induction xs1 with
    | nil => intro acc _; simp [Eval.LowerMacro.evalHK13OneA0.go1]
    | cons p rest ih =>
      rcases p with ⟨a1, fw1⟩
      intro acc hxs
      have h1 := hxs (a1, fw1) (by simp)
      let a1f : Fin 192 := ⟨a1, h1.1⟩
      have hwa := W_q_spec a0.val a0.isLt
      have hvm := vecMul_spec (W_q a0.val) fw1 (hwa.1.trans h1.2.1.symm)
      have hf1 := filterFwBit4F_spec useRed a0 a1f fwNbs hfw_inv
      simp only [Eval.LowerMacro.evalHK13OneA0.go1, forceNatList_eq, forceFwSpine_id, forceNat_eq, nat_add_eq,
        List.map_cons, List.sum_cons, h1.1, dite_true]
      rw [hgo2 a1f (vecMul (W_q a0.val) fw1) (hvm.1.trans hwa.1)
            (fun s0 => by rw [hvm.2 s0.val (by rw [hwa.1]; exact s0.isLt), h1.2.2 h1.1 s0]; rfl)
            _ 0 hf1.1, zero_add, ih _ (fun q hq => hxs q (by simp [hq])), hf1.2]
      have hmap2 : (fwNbs.map (fun p => if hp : p.1 < 192 then
          C_of_bool useRed a1f ⟨p.1, hp⟩ *
            (if hp' : p.1 < 192 then
              ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1f s0 * fwSum w89a Fb89a a0 ⟨p.1, hp'⟩ s0 *
                ∑ a3 : Fin 192, C_of_bool useRed a1f a3 * C_of_bool useRed ⟨p.1, hp'⟩ a3 * fwSum w89a Fb89a a0 a3 s0
            else 0)
          else 0)) =
          fwNbs.map (fun p => if hp : p.1 < 192 then
            C_of_bool useRed a1f ⟨p.1, hp⟩ *
            ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1f s0 * fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s0 *
              ∑ a3 : Fin 192, C_of_bool useRed a1f a3 * C_of_bool useRed ⟨p.1, hp⟩ a3 * fwSum w89a Fb89a a0 a3 s0
            else 0) := by
        apply List.map_congr_left; intro p _
        by_cases hp : p.1 < 192
        · simp only [hp, dite_true]
        · simp only [hp, dite_false]
      rw [hmap2]
      have hsum2 : (fwNbs.map (fun p => if hp : p.1 < 192 then
          C_of_bool useRed a1f ⟨p.1, hp⟩ *
          ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1f s0 * fwSum w89a Fb89a a0 ⟨p.1, hp⟩ s0 *
            ∑ a3 : Fin 192, C_of_bool useRed a1f a3 * C_of_bool useRed ⟨p.1, hp⟩ a3 * fwSum w89a Fb89a a0 a3 s0
          else 0)).sum =
          ∑ a2 : Fin 192, C_of_bool useRed a1f a2 *
            ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1f s0 * fwSum w89a Fb89a a0 a2 s0 *
              ∑ a3 : Fin 192, C_of_bool useRed a1f a3 * C_of_bool useRed a2 a3 * fwSum w89a Fb89a a0 a3 s0 := by
        dsimp only [fwNbs]; rw [List.map_map]
        exact sum_nb_list_eq_univ a0
          (fun a2 : Fin 192 => C_of_bool useRed a1f a2 *
            ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1f s0 * fwSum w89a Fb89a a0 a2 s0 *
              ∑ a3 : Fin 192, C_of_bool useRed a1f a3 * C_of_bool useRed a2 a3 * fwSum w89a Fb89a a0 a3 s0)
          (fun a2 hf => by
            have hfw : ∀ s0 : Fin 40, fwSum w89a Fb89a a0 a2 s0 = 0 := fun s0 => fwSum_eq_zero_of_not_frac a0 a2 s0 hf
            simp [hfw])
      dsimp only [a1f] at hsum2
      rw [hsum2]; ring
  unfold evalHK13OneA0
  simp only [forceNatList_eq, forceFwList_eq]
  rw [hgo1 fwNbs 0 hfw_inv, zero_add]
  dsimp only [fwNbs]; rw [List.map_map]
  exact sum_nb_list_eq_univ a0
    (fun a1 : Fin 192 => ∑ a2 : Fin 192, C_of_bool useRed a1 a2 *
      ∑ s0 : Fin 40, w89a a0 s0 * fwSum w89a Fb89a a0 a1 s0 * fwSum w89a Fb89a a0 a2 s0 *
        ∑ a3 : Fin 192, C_of_bool useRed a1 a3 * C_of_bool useRed a2 a3 * fwSum w89a Fb89a a0 a3 s0)
    (fun a1 hf => by
      have hfw : ∀ s0 : Fin 40, fwSum w89a Fb89a a0 a1 s0 = 0 := fun s0 => fwSum_eq_zero_of_not_frac a0 a1 s0 hf
      simp [hfw])

theorem subgraphSum_repK13_eq_evalHK13RangeA0 (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repK13 = evalHK13RangeA0 useRed 192 0 0 := by
  have hrange : ∀ (n a acc : ℕ), a + n ≤ 192 →
      evalHK13RangeA0 useRed n a acc =
        acc + ∑ x ∈ (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + n),
          evalHK13OneA0 useRed x.val := by
    intro n; induction n with
    | zero =>
      intro a acc _
      simp [evalHK13RangeA0]
    | succ n ih =>
      intro a acc hle
      simp only [evalHK13RangeA0, forceNat_eq, show Nat.add a 1 = a + 1 from rfl, nat_add_eq]
      rw [ih (a + 1) _ (by omega)]
      let af : Fin 192 := ⟨a, by omega⟩
      have hsp : (Finset.univ : Finset (Fin 192)).filter (fun x => a ≤ x.val ∧ x.val < a + (n + 1)) =
          insert af ((Finset.univ : Finset (Fin 192)).filter (fun x => a + 1 ≤ x.val ∧ x.val < a + 1 + n)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, af]; omega
      rw [hsp, Finset.sum_insert (by simp [af])]; ring
  rw [hrange 192 0 0 le_rfl, zero_add]
  have hall : (Finset.univ : Finset (Fin 192)).filter (fun x => 0 ≤ x.val ∧ x.val < 0 + 192) = Finset.univ := by
    ext x; simp
  rw [hall, subgraphSum_repK13 w89a (C_of_bool useRed) Fb89a]
  apply Finset.sum_congr rfl; intro a0 _
  exact (evalHK13OneA0_spec useRed a0).symm


def eg6Of7 (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2)

private lemma commonNbsF_eq_commonNbs (a0 a2 : Fin 192) :
    (nb_list a0.val).filter (fun x => Nat.beq (Nat.mod (Nat.div (isFrac_row a2.val) (pow2_192 x)) 2) 1) =
      commonNbs a0.val a2.val := by
  unfold commonNbs
  have hnb := (nb_list_spec a0.val a0.isLt).2.1
  have hgen : ∀ xs : List ℕ, (∀ x ∈ xs, x < 192) →
      xs.filter (fun x => Nat.beq (Nat.mod (Nat.div (isFrac_row a2.val) (pow2_192 x)) 2) 1) =
      xs.filter (fun x => isFrac a2.val x) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hxs
      have hx : x < 192 := hxs x (by simp)
      simp only [List.filter_cons, isFrac_bit_pow2 a2.val x hx]
      rw [ih (fun y hy => hxs y (by simp [hy]))]
  exact hgen (nb_list a0.val) hnb

private lemma checkAllEGEdges_spec :
    ∀ k ≤ 1248, checkAllEGEdges k = true →
      ∀ e < 1248, 1248 - k ≤ e →
        let p := edgeEnds e
        checkNoPawBForEdge p.1 p.2 (commonNbs p.1 p.2) = true ∧
        checkEG2Struct (commonNbs p.1 p.2) = true
  | 0, _, _, e, he, hge => by omega
  | k + 1, hle, hchk, e, he, hge => by
    have h1248 : Nat.sub 1247 k = 1248 - (k + 1) := by change 1247 - k = 1248 - (k + 1); omega
    simp only [checkAllEGEdges, h1248, Bool.and_eq_true] at hchk
    by_cases heq : e = 1248 - (k + 1)
    · have hee := edgeEnds_spec e he
      let a0 : Fin 192 := ⟨(edgeEnds e).1, by omega⟩
      let a2 : Fin 192 := ⟨(edgeEnds e).2, hee.2.1⟩
      have hcn := commonNbsF_eq_commonNbs a0 a2
      dsimp only [a0, a2] at hcn
      rw [← heq] at hchk
      simpa only [hcn] using hchk.1
    · exact checkAllEGEdges_spec k (by omega) hchk.2 e he (by omega)

private lemma checkNoPawBForEdge_spec (a0 a2 : Fin 192) :
    ∀ xs : List ℕ, checkNoPawBForEdge a0.val a2.val xs = true →
      ∀ a1 : Fin 192, a1.val ∈ xs →
        (∀ a3 : Fin 192, isFrac a0.val a3.val = true → C_blue89a a2 a3 * C_blue89a a1 a3 = 0) ∧
        (∀ a3 : Fin 192, isFrac a2.val a3.val = true → C_blue89a a0 a3 * C_blue89a a1 a3 = 0)
  | [], _, _, h => by simp at h
  | x :: rest, hchk, a1, hmem => by
    simp only [checkNoPawBForEdge, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hchk
    rcases List.mem_cons.mp hmem with hax | hrest
    · have h0 := hchk.1.1
      have h2 := hchk.1.2
      refine ⟨fun a3 hf => ?_, fun a3 hf => ?_⟩
      · have hm := ((nb_list_spec a0.val a0.isLt).2.2 a3.val a3.isLt).mpr hf
        have hfalse := h0 a3.val hm
        rw [getBit4F_eq_getBit4 _ _ _ _ a3.val a3.isLt, getBit4F_eq_getBit4 _ _ _ _ a3.val a3.isLt,
            ← hax, (mask4_spec a2.val a3.val a2.isLt a3.isLt).1,
            (mask4_spec a1.val a3.val a1.isLt a3.isLt).1] at hfalse
        have h1 : ¬ (C_blue a2.val a3.val = 1 ∧ C_blue a1.val a3.val = 1) := by
          intro hboth
          have ht : (Nat.beq (C_blue a2.val a3.val) 1 && Nat.beq (C_blue a1.val a3.val) 1) = true := by
            rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff]; exact hboth
          rw [ht] at hfalse; simp at hfalse
        have hb1 := C_blue_le_one a2.val a3.val; have hb2 := C_blue_le_one a1.val a3.val
        unfold C_blue89a
        have hz : C_blue a2.val a3.val = 0 ∨ C_blue a1.val a3.val = 0 := by omega
        rcases hz with h | h <;> simp [h]
      · have hm := ((nb_list_spec a2.val a2.isLt).2.2 a3.val a3.isLt).mpr hf
        have hfalse := h2 a3.val hm
        rw [getBit4F_eq_getBit4 _ _ _ _ a3.val a3.isLt, getBit4F_eq_getBit4 _ _ _ _ a3.val a3.isLt,
            ← hax, (mask4_spec a0.val a3.val a0.isLt a3.isLt).1,
            (mask4_spec a1.val a3.val a1.isLt a3.isLt).1] at hfalse
        have h1 : ¬ (C_blue a0.val a3.val = 1 ∧ C_blue a1.val a3.val = 1) := by
          intro hboth
          have ht : (Nat.beq (C_blue a0.val a3.val) 1 && Nat.beq (C_blue a1.val a3.val) 1) = true := by
            rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff]; exact hboth
          rw [ht] at hfalse; simp at hfalse
        have hb1 := C_blue_le_one a0.val a3.val; have hb2 := C_blue_le_one a1.val a3.val
        unfold C_blue89a
        have hz : C_blue a0.val a3.val = 0 ∨ C_blue a1.val a3.val = 0 := by omega
        rcases hz with h | h <;> simp [h]
    · exact checkNoPawBForEdge_spec a0 a2 rest hchk.2 a1 hrest

theorem evalEGEdgeById_pawB_zero (e : ℕ) (he : e < 1248) : (evalEGEdgeById e).2.1 = 0 := by
  have hev := (evalEGEdgeById_spec e he).2.1
  have hee := edgeEnds_spec e he
  let a0 : Fin 192 := ⟨(edgeEnds e).1, by omega⟩
  let a2 : Fin 192 := ⟨(edgeEnds e).2, hee.2.1⟩
  have hchk := (checkAllEGEdges_spec 1248 le_rfl thm_checkAllEGEdges e he (Nat.zero_le _)).1
  have hnp := checkNoPawBForEdge_spec a0 a2 (commonNbs a0.val a2.val) hchk
  have hcn := commonNbs_spec a0 a2
  rw [hev]
  have hz1 : pawEdgeSum false a0 a2 = 0 := by
    unfold pawEdgeSum
    apply Finset.sum_eq_zero; intro a1 _
    by_cases hmem : a1.val ∈ commonNbs a0.val a2.val
    · apply Finset.sum_eq_zero; intro s0 _; apply Finset.sum_eq_zero; intro s2 _
      have h3 : ∑ a3 : Fin 192, C_of_bool false a0 a3 * C_of_bool false a1 a3 * fwSum w89a Fb89a a2 a3 s2 = 0 := by
        apply Finset.sum_eq_zero; intro a3 _
        cases hf : isFrac a2.val a3.val
        · rw [fwSum_eq_zero_of_not_frac a2 a3 s2 hf, mul_zero]
        · have h0 := (hnp a1 hmem).2 a3 hf
          simp only [C_of_bool, Bool.false_eq_true, ite_false, h0, zero_mul]
      rw [h3, mul_zero]
    · have hnot : isFrac a0.val a1.val = false ∨ isFrac a2.val a1.val = false := by
        cases hfa : isFrac a0.val a1.val
        · exact Or.inl rfl
        · cases hfc : isFrac a2.val a1.val
          · exact Or.inr rfl
          · exact absurd ((hcn.2.2 a1).mpr ⟨hfa, hfc⟩) hmem
      apply Finset.sum_eq_zero; intro s0 _; apply Finset.sum_eq_zero; intro s2 _
      rcases hnot with hf | hf
      · rw [bMatSum_eq_zero_of_not_frac_left a0 a1 a2 s0 s2 hf, mul_zero, zero_mul]
      · rw [bMatSum_eq_zero_of_not_frac_right a0 a1 a2 s0 s2 hf, mul_zero, zero_mul]
  have hz2 : pawEdgeSum false a2 a0 = 0 := by
    unfold pawEdgeSum
    apply Finset.sum_eq_zero; intro a1 _
    by_cases hmem : a1.val ∈ commonNbs a0.val a2.val
    · apply Finset.sum_eq_zero; intro s0 _; apply Finset.sum_eq_zero; intro s2 _
      have h3 : ∑ a3 : Fin 192, C_of_bool false a2 a3 * C_of_bool false a1 a3 * fwSum w89a Fb89a a0 a3 s2 = 0 := by
        apply Finset.sum_eq_zero; intro a3 _
        cases hf : isFrac a0.val a3.val
        · rw [fwSum_eq_zero_of_not_frac a0 a3 s2 hf, mul_zero]
        · have h0 := (hnp a1 hmem).1 a3 hf
          simp only [C_of_bool, Bool.false_eq_true, ite_false, h0, zero_mul]
      rw [h3, mul_zero]
    · have hnot : isFrac a2.val a1.val = false ∨ isFrac a0.val a1.val = false := by
        cases hfc : isFrac a2.val a1.val
        · exact Or.inl rfl
        · cases hfa : isFrac a0.val a1.val
          · exact Or.inr rfl
          · exact absurd ((hcn.2.2 a1).mpr ⟨hfa, hfc⟩) hmem
      apply Finset.sum_eq_zero; intro s0 _; apply Finset.sum_eq_zero; intro s2 _
      rcases hnot with hf | hf
      · rw [bMatSum_eq_zero_of_not_frac_left a2 a1 a0 s0 s2 hf, mul_zero, zero_mul]
      · rw [bMatSum_eq_zero_of_not_frac_right a2 a1 a0 s0 s2 hf, mul_zero, zero_mul]
  rw [hz1, hz2]

theorem subgraphSum_repPaw_blue_zero :
    subgraphSum w89a (C_of_bool false) Fb89a repPaw = 0 := by
  rw [subgraphSum_repPaw_eq_eg false]
  simp only [Bool.false_eq_true, ite_false]
  have hzero : ∀ x ∈ (List.range 1248).map (fun e => (evalEGEdgeById e).2.1), x = 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    exact evalEGEdgeById_pawB_zero e (List.mem_range.mp he)
  exact List.sum_eq_zero hzero

private lemma land_pow2_eq_zero_iff (m k : ℕ) :
    (Nat.land m (2 ^ k) = 0) ↔ (m / 2 ^ k) % 2 = 0 := by
  change (m &&& 2 ^ k = 0) ↔ (m / 2 ^ k) % 2 = 0
  have htb : (m &&& 2 ^ k).testBit k = m.testBit k := by
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true]
  have htb_other : ∀ j ≠ k, (m &&& 2 ^ k).testBit j = false := fun j hj => by
    rw [Nat.testBit_and, Nat.testBit_two_pow, decide_eq_false (Ne.symm hj), Bool.and_false]
  constructor
  · intro h0
    have hf : m.testBit k = false := by rw [← htb, h0]; simp
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hf
    have := Nat.mod_lt (m / 2 ^ k) (by decide : 0 < 2); omega
  · intro hm0
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.zero_testBit]
    by_cases hjk : j = k
    · subst hjk; rw [htb, Nat.testBit_eq_decide_div_mod_eq, hm0]; rfl
    · exact htb_other j hjk

private lemma sumWord1_spec (useRed : Bool) (a0 a1 a2 : Fin 192) (b : ℕ) (hb : b < 4) :
    ∀ (ls : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ), Wm30Inv b ls →
      sumWord1 (Nat.land (Nat.land (mask4Word useRed a0.val b) (mask4Word useRed a1.val b)) (mask4Word useRed a2.val b)) ls acc =
        acc + (ls.map (fun q => if hq : q.1 < 192 then
          C_of_bool useRed a0 ⟨q.1, hq⟩ * C_of_bool useRed a1 ⟨q.1, hq⟩ * C_of_bool useRed a2 ⟨q.1, hq⟩ * W_macro q.1 else 0)).sum
  | [], acc, _ => by simp [sumWord1]
  | (idx, p2, w, wp) :: rest, acc, hinv => by
    have hqi := hinv.2 (idx, p2, w, wp) (by simp)
    dsimp only at hqi
    have h192 : idx < 192 := by omega
    have hpw := hinv.1; rw [List.map_cons, List.pairwise_cons] at hpw
    have hrest : Wm30Inv b rest := ⟨hpw.2, fun r hr => hinv.2 r (by simp [hr])⟩
    let x : Fin 192 := ⟨idx, h192⟩
    let k := idx - 48 * b
    let m0 := mask4Word useRed a0.val b
    let m1 := mask4Word useRed a1.val b
    let m2 := mask4Word useRed a2.val b
    let m := Nat.land (Nat.land m0 m1) m2
    have hm0 := mask4Word_bit useRed a0 b idx hb hqi.1 hqi.2.1
    have hm1 := mask4Word_bit useRed a1 b idx hb hqi.1 hqi.2.1
    have hm2 := mask4Word_bit useRed a2 b idx hb hqi.1 hqi.2.1
    have hbit_m : m.testBit k = (m0.testBit k && m1.testBit k && m2.testBit k) := by
      change ((m0 &&& m1) &&& m2).testBit k = _
      rw [Nat.testBit_and, Nat.testBit_and]
    have ht0 : m0.testBit k = decide (C_of_bool useRed a0 x = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; exact congrArg (fun t => decide (t = 1)) hm0
    have ht1 : m1.testBit k = decide (C_of_bool useRed a1 x = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; exact congrArg (fun t => decide (t = 1)) hm1
    have ht2 : m2.testBit k = decide (C_of_bool useRed a2 x = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; exact congrArg (fun t => decide (t = 1)) hm2
    have hzero_iff : (Nat.land m p2 = 0) ↔ ¬(C_of_bool useRed a0 x = 1 ∧ C_of_bool useRed a1 x = 1 ∧ C_of_bool useRed a2 x = 1) := by
      rw [hqi.2.2.1, land_pow2_eq_zero_iff]
      have hdiv_tb : (m / 2 ^ k) % 2 = 0 ↔ m.testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        have := Nat.mod_lt (m / 2 ^ k) (by decide : 0 < 2); omega
      rw [hdiv_tb, hbit_m, ht0, ht1, ht2]
      cases h0 : decide (C_of_bool useRed a0 x = 1) <;> cases h1 : decide (C_of_bool useRed a1 x = 1) <;>
        cases h2 : decide (C_of_bool useRed a2 x = 1) <;> simp_all
    simp only [sumWord1, nat_add_eq, List.map_cons, List.sum_cons, h192, dite_true]
    by_cases hok : C_of_bool useRed a0 x = 1 ∧ C_of_bool useRed a1 x = 1 ∧ C_of_bool useRed a2 x = 1
    · have hne0 : Nat.land m p2 ≠ 0 := fun h => hzero_iff.mp h hok
      have hbf : Nat.beq (Nat.land m p2) 0 = false := nat_beq_false_of_ne hne0
      change (match Nat.beq (Nat.land m p2) 0 with | true => sumWord1 m rest acc | false => sumWord1 m rest (acc + w)) = _
      rw [hbf]; dsimp only
      dsimp only [x] at hok
      rw [sumWord1_spec useRed a0 a1 a2 b hb rest _ hrest, hqi.2.2.2.1, hok.1, hok.2.1, hok.2.2]; ring
    · have heq0 : Nat.land m p2 = 0 := hzero_iff.mpr hok
      have hbt : Nat.beq (Nat.land m p2) 0 = true := (nat_beq_iff _ _).mpr heq0
      change (match Nat.beq (Nat.land m p2) 0 with | true => sumWord1 m rest acc | false => sumWord1 m rest (acc + w)) = _
      rw [hbt]; dsimp only
      have hz : C_of_bool useRed a0 x = 0 ∨ C_of_bool useRed a1 x = 0 ∨ C_of_bool useRed a2 x = 0 := by
        have := C_of_bool_le_one useRed a0 x; have := C_of_bool_le_one useRed a1 x; have := C_of_bool_le_one useRed a2 x; omega
      dsimp only [x] at hz
      rw [sumWord1_spec useRed a0 a1 a2 b hb rest _ hrest]
      rcases hz with h0 | h0 | h0 <;> simp [h0]

private lemma sumWord3_spec (useRed : Bool) (a0 a1 a2 : Fin 192) (b : ℕ) (hb : b < 4) :
    ∀ (ls : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ), Wm30Inv b ls →
      sumWord3 (mask4Word useRed a0.val b) (mask4Word useRed a1.val b) (mask4Word useRed a2.val b) ls acc =
        acc + (ls.map (fun q => if hq : q.1 < 192 then
          C_of_bool useRed a0 ⟨q.1, hq⟩ * C_of_bool useRed a1 ⟨q.1, hq⟩ * C_of_bool useRed a2 ⟨q.1, hq⟩ * W_macro q.1 else 0)).sum :=
  sumWord1_spec useRed a0 a1 a2 b hb

private lemma countCommon3B_spec (useRed : Bool) (a0 a1 a2 : Fin 192) :
    countCommon3B useRed a0.val a1.val a2.val =
      ∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
        C_of_bool useRed a2 a3 * macroWt w89a a3 := by
  let f (a3 : Fin 192) : ℕ :=
    C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * C_of_bool useRed a2 a3 * W_macro a3.val
  have hbk : ∀ b (hb : b < 4),
      sumWord3 (mask4Word useRed a0.val b) (mask4Word useRed a1.val b) (mask4Word useRed a2.val b) (wm30Bucket b) 0 =
        ∑ a3 ∈ Finset.univ.filter (fun x : Fin 192 => 48 * b ≤ x.val ∧ x.val < 48 * b + 48 ∧ True), f a3 := by
    intro b hb
    have hbi := wm30Bucket_inv b hb
    rw [sumWord3_spec useRed a0 a1 a2 b hb _ 0 hbi.1, zero_add]
    have hmap : ((wm30Bucket b).map (fun q => if hq : q.1 < 192 then f ⟨q.1, hq⟩ else 0)).sum =
        (((wm30Bucket b).map Prod.fst).map (fun x => if hx : x < 192 then f ⟨x, hx⟩ else 0)).sum := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact list_sum_fin192_of_pairwise hbi.1.1
      (fun x hx => by rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; have := hbi.1.2 q hq; omega)
      _ (fun x => ⟨fun hx => by rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩; have := hbi.1.2 q hq; exact ⟨by omega, by omega, trivial⟩,
                   fun ⟨hlo, hhi, _⟩ => hbi.2 x.val hlo hhi⟩) f
  unfold countCommon3B
  simp only [nat_add_eq]
  change sumWord3 (mask4Word useRed a0.val 0) (mask4Word useRed a1.val 0) (mask4Word useRed a2.val 0) (wm30Bucket 0) 0 +
         sumWord3 (mask4Word useRed a0.val 1) (mask4Word useRed a1.val 1) (mask4Word useRed a2.val 1) (wm30Bucket 1) 0 +
         (sumWord3 (mask4Word useRed a0.val 2) (mask4Word useRed a1.val 2) (mask4Word useRed a2.val 2) (wm30Bucket 2) 0 +
          sumWord3 (mask4Word useRed a0.val 3) (mask4Word useRed a1.val 3) (mask4Word useRed a2.val 3) (wm30Bucket 3) 0) = _
  rw [hbk 0 (by omega), hbk 1 (by omega), hbk 2 (by omega), hbk 3 (by omega),
      ← add_assoc, sum_fin192_4buckets f (fun _ => True), Finset.filter_true]
  apply Finset.sum_congr rfl; intro a3 _; simp [f, macroWt_w89a]

private lemma pawVecR_eq_pawVec (apex other a1 : Fin 192) :
    pawVecR apex.val other.val a1.val = pawVec true apex.val other.val a1.val := by
  have hgo : ∀ (xs acc : List ℕ), (∀ x ∈ xs, x < 192) →
      Eval.EGCommon.pawVecR.go apex.val
        (mask4R other.val).1 (mask4R other.val).2.1 (mask4R other.val).2.2.1 (mask4R other.val).2.2.2
        (mask4R a1.val).1 (mask4R a1.val).2.1 (mask4R a1.val).2.2.1 (mask4R a1.val).2.2.2 xs acc =
      Eval.EGCommon.pawVec.go apex.val
        (mask4R other.val).1 (mask4R other.val).2.1 (mask4R other.val).2.2.1 (mask4R other.val).2.2.2
        (mask4R a1.val).1 (mask4R a1.val).2.1 (mask4R a1.val).2.2.1 (mask4R a1.val).2.2.2 xs acc := by
    intro xs; induction xs with
    | nil => intro acc _; rfl
    | cons a3 rest ih =>
      intro acc hxs
      have h3 : a3 < 192 := hxs a3 (by simp)
      simp only [Eval.EGCommon.pawVecR.go, Eval.EGCommon.pawVec.go]
      rw [getBit4F_eq_getBit4 _ _ _ _ a3 h3, getBit4F_eq_getBit4 _ _ _ _ a3 h3]
      split_ifs <;> exact ih _ (fun x hx => hxs x (by simp [hx]))
  unfold pawVecR pawVec mask4C
  exact hgo (nb_list apex.val) Eval.EGCommon.zero40 (nb_list_spec apex.val apex.isLt).2.1

private lemma dropLt_of_valid :
    ∀ (u : ℕ) (sp : List ℕ), spRowValid u sp = true → dropLt u sp = sp
  | _, [], _ => rfl
  | u, x :: xs, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_mod_eq] at hv
    have hbf : Nat.ble (Nat.add (Nat.mod x 64) 1) u = false := by
      cases h : Nat.ble (Nat.add (Nat.mod x 64) 1) u
      · rfl
      · have := (nat_ble_iff _ _).mp h; simp only [nat_add_eq, nat_mod_eq] at this; omega
    simp [dropLt, hbf]

private lemma dropLt_valid :
    ∀ (u w : ℕ) (sp : List ℕ), u ≤ w → spRowValid u sp = true →
      spRowValid w (dropLt w sp) = true ∧ ∀ k, w ≤ k → spLookup (dropLt w sp) k = spLookup sp k
  | _, _, [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | u, w, x :: xs, huw, hv => by
    have hv' := hv
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv'
    by_cases hlt : x % 64 + 1 ≤ w
    · have ht : Nat.ble (Nat.add (Nat.mod x 64) 1) w = true := (nat_ble_iff _ _).mpr hlt
      have ih := dropLt_valid (x % 64 + 1) w xs hlt hv'.2
      simp only [dropLt, ht, ite_true]
      refine ⟨ih.1, fun k hk => ?_⟩
      rw [ih.2 k hk]
      have hne : Nat.beq (Nat.mod x 64) k = false := nat_beq_false_of_ne (by simp [nat_mod_eq]; omega)
      simp [spLookup, hne]
    · have hf : Nat.ble (Nat.add (Nat.mod x 64) 1) w = false := by
        cases h : Nat.ble (Nat.add (Nat.mod x 64) 1) w with
        | false => rfl
        | true => exact absurd ((nat_ble_iff _ _).mp h) hlt
      simp only [dropLt, hf, Bool.false_eq_true, ite_false]
      refine ⟨?_, fun _ _ => trivial⟩
      simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
      exact ⟨⟨⟨⟨by omega, hv'.1.1.1.2⟩, hv'.1.1.2⟩, hv'.1.2⟩, hv'.2⟩

private lemma dropLt_trans :
    ∀ (v w : ℕ) (sp : List ℕ), v ≤ w → dropLt w (dropLt v sp) = dropLt w sp
  | _, _, [], _ => rfl
  | v, w, x :: xs, hvw => by
    by_cases h1 : x % 64 + 1 ≤ v
    · have ht1 : Nat.ble (Nat.add (Nat.mod x 64) 1) v = true := (nat_ble_iff _ _).mpr h1
      have ht2 : Nat.ble (Nat.add (Nat.mod x 64) 1) w = true :=
        (nat_ble_iff _ _).mpr (by simp only [nat_add_eq, nat_mod_eq]; omega)
      simp only [dropLt, ht1, ht2, ite_true]
      exact dropLt_trans v w xs hvw
    · have hf1 : Nat.ble (Nat.add (Nat.mod x 64) 1) v = false := by
        cases h : Nat.ble (Nat.add (Nat.mod x 64) 1) v with
        | false => rfl
        | true => exact absurd ((nat_ble_iff _ _).mp h) h1
      simp only [dropLt, hf1, Bool.false_eq_true, ite_false]

private lemma spStep_eq_dropLt (u : ℕ) (sp : List ℕ) (hv : spRowValid u sp = true) :
    (spStep u sp).1 = spLookup sp u ∧ (spStep u sp).2 = dropLt (u + 1) sp := by
  rcases sp with _ | ⟨x, xs⟩
  · simp [spStep, spLookup, dropLt]
  · simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    by_cases hxu : x % 64 = u
    · have ht : Nat.beq (Nat.mod x 64) u = true := (nat_beq_iff _ _).mpr hxu
      have hbl : Nat.ble (Nat.add (Nat.mod x 64) 1) (u + 1) = true := (nat_ble_iff _ _).mpr (by simp [nat_mod_eq, hxu])
      simp only [spStep, spLookup, dropLt, ht, hbl, ite_true]
      refine ⟨trivial, ?_⟩
      rw [dropLt_of_valid (u + 1) xs (by rw [← hxu]; exact hv.2)]
    · have hf : Nat.beq (Nat.mod x 64) u = false := nat_beq_false_of_ne hxu
      have hbl : Nat.ble (Nat.add (Nat.mod x 64) 1) (u + 1) = false := by
        cases h : Nat.ble (Nat.add (Nat.mod x 64) 1) (u + 1)
        · rfl
        · have := (nat_ble_iff _ _).mp h; simp only [nat_add_eq, nat_mod_eq] at this; omega
      have hvu1 : spRowValid (u + 1) (x :: xs) = true := by
        simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
        exact ⟨⟨⟨⟨by omega, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
      simp only [spStep, dropLt, hf, hbl, Bool.false_eq_true, ite_false]
      exact ⟨(spLookup_eq_zero_of_lt hvu1 (Nat.lt_succ_self u)).symm, trivial⟩

private lemma spSkipRange_spec (u w : ℕ) (sp : List ℕ) (hv : spRowValid u sp = true)
    (hskip : spSkipRange w sp = true) :
    dropLt w sp = sp ∧ ∀ v < w, spLookup sp v = 0 := by
  rcases sp with _ | ⟨x, xs⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · simp only [spSkipRange, nat_ble_iff, nat_land_63] at hskip
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    have hvw : spRowValid w (x :: xs) = true := by
      simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
      exact ⟨⟨⟨⟨hskip, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
    exact ⟨dropLt_of_valid w (x :: xs) hvw, fun v hlt => spLookup_eq_zero_of_lt hvw hlt⟩

private lemma skipEG_eq (hasC4 : Bool) (uEnd : ℕ) (spF : List ℕ) :
    skipEG hasC4 uEnd spF = (!hasC4 && spSkipRange uEnd spF) := by
  cases hasC4 <;> rfl


private lemma zip3N_spec :
    ∀ (l0 l1 l2 : List ℕ), l0.length = l1.length → l0.length = l2.length →
      (zip3N l0 l1 l2).length = l0.length ∧
      ∀ i < l0.length, (zip3N l0 l1 l2)[i]! = (l0[i]!, l1[i]!, l2[i]!)
  | [], [], [], _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    have ih := zip3N_spec as bs cs (by simpa using h1) (by simpa using h2)
    refine ⟨by simp [zip3N, ih.1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => simpa [zip3N] using ih.2 i' (by simp at hi; omega)
  | [], _ :: _, _, h1, _ | _ :: _, [], _, h1, _ | [], [], _ :: _, _, h2 | _ :: _, _ :: _, [], _, h2 => by simp at *

private lemma split5N_40 (xs : List (ℕ × ℕ × ℕ)) (hlen : xs.length = 40) :
    ∃ t0 t1 t2 t3 t4 t5 t6 t7 : List (ℕ × ℕ × ℕ),
      split5N xs = [t0, t1, t2, t3, t4, t5, t6, t7] ∧
      t0 = [xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!] ∧
      t1 = [xs[5]!, xs[6]!, xs[7]!, xs[8]!, xs[9]!] ∧
      t2 = [xs[10]!, xs[11]!, xs[12]!, xs[13]!, xs[14]!] ∧
      t3 = [xs[15]!, xs[16]!, xs[17]!, xs[18]!, xs[19]!] ∧
      t4 = [xs[20]!, xs[21]!, xs[22]!, xs[23]!, xs[24]!] ∧
      t5 = [xs[25]!, xs[26]!, xs[27]!, xs[28]!, xs[29]!] ∧
      t6 = [xs[30]!, xs[31]!, xs[32]!, xs[33]!, xs[34]!] ∧
      t7 = [xs[35]!, xs[36]!, xs[37]!, xs[38]!, xs[39]!] := by
  have h5 : ∀ (k : ℕ) (ys : List (ℕ × ℕ × ℕ)), ys.length = 5 * k →
      (split5N ys).length = k ∧
      ∀ i < k, (split5N ys)[i]! = [ys[5 * i]!, ys[5 * i + 1]!, ys[5 * i + 2]!, ys[5 * i + 3]!, ys[5 * i + 4]!] := by
    intro k; induction k with
    | zero =>
      intro ys hy
      have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro ys hy
      rcases ys with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩ <;>
        try (simp only [List.length_nil, List.length_cons] at hy; omega)
      have ih' := ih rest (by simp at hy; omega)
      refine ⟨by simp [split5N, ih'.1], fun i hi => ?_⟩
      cases i with
      | zero => simp [split5N]
      | succ i' =>
        simp only [split5N, List.getElem!_cons_succ, ih'.2 i' (Nat.lt_of_succ_lt_succ hi)]
        simp [show 5 * (i' + 1) = 5 * i' + 5 by omega]
  have h := h5 8 xs hlen
  rcases hsp : split5N xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hsp] at h; simp only [List.length_nil, List.length_cons] at h; omega)
  refine ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hsp] using h.2 0 (by omega)
  · simpa [hsp] using h.2 1 (by omega)
  · simpa [hsp] using h.2 2 (by omega)
  · simpa [hsp] using h.2 3 (by omega)
  · simpa [hsp] using h.2 4 (by omega)
  · simpa [hsp] using h.2 5 (by omega)
  · simpa [hsp] using h.2 6 (by omega)
  · simpa [hsp] using h.2 7 (by omega)

private def eg2T1 (mkB0 mkB1 w f b0 b1 : ℕ) : ℕ := w * f * (b0 * mkB0 + b1 * mkB1)
private def eg2T2 (w f b0 b1 : ℕ) : ℕ := w * f * (b0 * b0 + b1 * b1)
private def eg2T3 (mkR0 mkR1 w f b0 b1 : ℕ) : ℕ := w * f * (b0 * mkR0 + b1 * mkR1)
private def eg2T4 (p0R0 p0R1 w r0 r1 f b0 b1 : ℕ) : ℕ := w * f * (b0 * (p0R0 + r0) + b1 * (p0R1 + r1))
private def eg2T5 (w f b0 b1 : ℕ) : ℕ := w * f * (2 * (b0 * b1))
private def eg2T6 (hasC4 : Bool) (w b0 b1 : ℕ) : ℕ := if hasC4 then w * (b0 * b1) else 0

private lemma and_M71_eq (x : ℕ) : (x &&& M71) = x % B71 := land_M71_eq x

private lemma eg2SlotC_spec {α : Type} (hasC4 : Bool) (mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u : ℕ)
    (tup : ℕ × ℕ × ℕ) (x0 x1 : ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let w := tup.1; let r0 := tup.2.1; let r1 := tup.2.2
    let f := spLookup spF u; let b0 := x0 % B71; let b1 := x1 % B71
    eg2SlotC hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u tup x0 x1 spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + eg2T1 mkB0 mkB1 w f b0 b1) (a2 + eg2T2 w f b0 b1)
        (a3 + eg2T3 mkR0 mkR1 w f b0 b1) (a4 + eg2T4 p0R0 p0R1 w r0 r1 f b0 b1)
        (a5 + eg2T5 w f b0 b1) (a6 + eg2T6 hasC4 w b0 b1) (dropLt (u + 1) spF) := by
  rcases tup with ⟨w, r0, r1⟩
  have hst := spStep_eq_dropLt u spF hv
  unfold eg2SlotC
  rcases hsp : spStep u spF with ⟨f02, sp'⟩
  rw [hsp] at hst
  rcases hst with ⟨rfl, rfl⟩
  dsimp only
  by_cases hf0 : spLookup spF u = 0
  · rw [hf0, (nat_beq_iff 0 0).mpr rfl]
    cases hasC4 <;> simp [eg2T1, eg2T2, eg2T3, eg2T4, eg2T5, eg2T6, forceNat_eq, and_M71_eq]
  · have hbf : Nat.beq (spLookup spF u) 0 = false := nat_beq_false_of_ne hf0
    rw [hbf]
    cases hasC4 <;> simp [eg2T1, eg2T2, eg2T3, eg2T4, eg2T5, eg2T6, forceNat_eq, and_M71_eq]

private lemma eg2_2C_spec {α : Type} (hasC4 : Bool) (mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u : ℕ)
    (t0 t1 : ℕ × ℕ × ℕ) (x0 x1 : ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let ts := [t0, t1]
    let f (j : ℕ) := spLookup spF (u + j)
    let b0 (j : ℕ) := (x0 / S40_71 ^ j) % B71
    let b1 (j : ℕ) := (x1 / S40_71 ^ j) % B71
    eg2_2C hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u t0 t1 x0 x1 spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 2, eg2T1 mkB0 mkB1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a2 + ∑ j ∈ Finset.range 2, eg2T2 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a3 + ∑ j ∈ Finset.range 2, eg2T3 mkR0 mkR1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a4 + ∑ j ∈ Finset.range 2, eg2T4 p0R0 p0R1 (ts[j]!).1 (ts[j]!).2.1 (ts[j]!).2.2 (f j) (b0 j) (b1 j))
        (a5 + ∑ j ∈ Finset.range 2, eg2T5 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a6 + ∑ j ∈ Finset.range 2, eg2T6 hasC4 (ts[j]!).1 (b0 j) (b1 j))
        (dropLt (u + 2) spF) := by
  unfold eg2_2C
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 2) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 2) spF hv hskip.2
    rw [hsp.1, hskip.1]
    simp [Finset.sum_range_succ, eg2T1, eg2T2, eg2T3, eg2T4, eg2T5, eg2T6,
          hsp.2 u (by omega), hsp.2 (u + 1) (by omega)]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 2) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf]
    have hd1 := dropLt_valid u (u + 1) spF (by omega) hv
    rw [eg2SlotC_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u t0 x0 x1 spF hv,
        eg2SlotC_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 (u + 1) t1 _ _ _ hd1.1,
        hd1.2 (u + 1) le_rfl, dropLt_trans (u + 1) (u + 2) spF (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, pow_one,
      Nat.div_one, List.getElem!_cons_zero, List.getElem!_cons_succ, shr_2840_eq]
    congr 1 <;> ring

private lemma eg2_5C_spec {α : Type} (hasC4 : Bool) (mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u : ℕ)
    (ts : List (ℕ × ℕ × ℕ)) (hlen : ts.length = 5) (x0 x1 : ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let f (j : ℕ) := spLookup spF (u + j)
    let b0 (j : ℕ) := (x0 / S40_71 ^ j) % B71
    let b1 (j : ℕ) := (x1 / S40_71 ^ j) % B71
    eg2_5C hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u ts x0 x1 spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 5, eg2T1 mkB0 mkB1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a2 + ∑ j ∈ Finset.range 5, eg2T2 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a3 + ∑ j ∈ Finset.range 5, eg2T3 mkR0 mkR1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a4 + ∑ j ∈ Finset.range 5, eg2T4 p0R0 p0R1 (ts[j]!).1 (ts[j]!).2.1 (ts[j]!).2.2 (f j) (b0 j) (b1 j))
        (a5 + ∑ j ∈ Finset.range 5, eg2T5 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a6 + ∑ j ∈ Finset.range 5, eg2T6 hasC4 (ts[j]!).1 (b0 j) (b1 j))
        (dropLt (u + 5) spF) := by
  unfold eg2_5C; dsimp only
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 5) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 5) spF hv hskip.2
    rw [hsp.1, hskip.1]
    have hz : ∀ j ∈ Finset.range 5, spLookup spF (u + j) = 0 := fun j hj =>
      hsp.2 (u + j) (by have := Finset.mem_range.mp hj; omega)
    have hs1 : ∑ j ∈ Finset.range 5, eg2T1 mkB0 mkB1 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T1, hz j hj]
    have hs2 : ∑ j ∈ Finset.range 5, eg2T2 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T2, hz j hj]
    have hs3 : ∑ j ∈ Finset.range 5, eg2T3 mkR0 mkR1 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T3, hz j hj]
    have hs4 : ∑ j ∈ Finset.range 5, eg2T4 p0R0 p0R1 (ts[j]!).1 (ts[j]!).2.1 (ts[j]!).2.2 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T4, hz j hj]
    have hs5 : ∑ j ∈ Finset.range 5, eg2T5 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T5, hz j hj]
    have hs6 : ∑ j ∈ Finset.range 5, eg2T6 false (ts[j]!).1 ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j _ => rfl
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; simp only [add_zero]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 5) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf]
    rcases ts with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩ <;>
      try (simp only [List.length_nil, List.length_cons] at hlen; omega)
    dsimp only
    have hd2 := dropLt_valid u (u + 2) spF (by omega) hv
    have hd3 := dropLt_valid u (u + 3) spF (by omega) hv
    rw [eg2_2C_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u t0 t1 _ _ spF hv,
        eg2SlotC_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 (u + 2) t2 _ _ _ hd2.1,
        dropLt_trans (u + 2) (u + 3) spF (by omega),
        eg2_2C_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 (u + 3) t3 t4 _ _ _ hd3.1,
        dropLt_trans (u + 3) (u + 5) spF (by omega)]
    have hm0 : ∀ z : ℕ, ((z % S40_71 ^ 3) % S40_71 ^ 2) % B71 = z % B71 := fun z =>
      calc ((z % S40_71 ^ 3) % S40_71 ^ 2) % B71
          = (z % S40_71 ^ 3) % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := z % S40_71 ^ 3) (a := 2) (u := 0) (by omega)
        _ = z % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 0) (by omega)
    have hm1 : ∀ z : ℕ, (((z % S40_71 ^ 3) % S40_71 ^ 2) / S40_71) % B71 = (z / S40_71) % B71 := fun z =>
      calc (((z % S40_71 ^ 3) % S40_71 ^ 2) / S40_71) % B71
          = ((z % S40_71 ^ 3) / S40_71) % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := z % S40_71 ^ 3) (a := 2) (u := 1) (by omega)
        _ = (z / S40_71) % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 1) (by omega)
    have hm2 : ∀ z : ℕ, ((z % S40_71 ^ 3) / S40_71 ^ 2) % B71 = (z / S40_71 ^ 2) % B71 := fun z =>
      slot_mod B71_dvd_S40_71 (X := z) (a := 3) (u := 2) (by omega)
    have hm4 : ∀ z : ℕ, ((z / S40_71 ^ 3) / S40_71) % B71 = (z / S40_71 ^ 4) % B71 := fun z => by
      simpa using slot_div (S := S40_71) (B := B71) (X := z) (a := 3) (u := 1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, pow_one,
      Nat.div_one, List.getElem!_cons_zero, List.getElem!_cons_succ, shr_5680_eq, shr_8520_eq,
      land_M80_71_eq, land_M120_71_eq,
      S120_71_eq, S80_71_s_eq, hm0, hm1, hm2, hm4,
      hd2.2 (u + 2) le_rfl, hd3.2 (u + 3) le_rfl, hd3.2 (u + 3 + 1) (by omega),
      show u + 3 + 1 = u + 4 by omega]
    congr 1 <;> ring

private lemma eg2_10C_spec {α : Type} (hasC4 : Bool) (mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u : ℕ)
    (tA tB : List (ℕ × ℕ × ℕ)) (hA : tA.length = 5) (hB : tB.length = 5)
    (x0 x1 : ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let ts := tA ++ tB
    let f (j : ℕ) := spLookup spF (u + j)
    let b0 (j : ℕ) := (x0 / S40_71 ^ j) % B71
    let b1 (j : ℕ) := (x1 / S40_71 ^ j) % B71
    eg2_10C hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u tA tB x0 x1 spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 10, eg2T1 mkB0 mkB1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a2 + ∑ j ∈ Finset.range 10, eg2T2 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a3 + ∑ j ∈ Finset.range 10, eg2T3 mkR0 mkR1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a4 + ∑ j ∈ Finset.range 10, eg2T4 p0R0 p0R1 (ts[j]!).1 (ts[j]!).2.1 (ts[j]!).2.2 (f j) (b0 j) (b1 j))
        (a5 + ∑ j ∈ Finset.range 10, eg2T5 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a6 + ∑ j ∈ Finset.range 10, eg2T6 hasC4 (ts[j]!).1 (b0 j) (b1 j))
        (dropLt (u + 10) spF) := by
  unfold eg2_10C; dsimp only
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 10) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 10) spF hv hskip.2
    rw [hsp.1, hskip.1]
    have hz : ∀ j ∈ Finset.range 10, spLookup spF (u + j) = 0 := fun j hj =>
      hsp.2 (u + j) (by have := Finset.mem_range.mp hj; omega)
    have hs1 : ∑ j ∈ Finset.range 10, eg2T1 mkB0 mkB1 ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T1, hz j hj]
    have hs2 : ∑ j ∈ Finset.range 10, eg2T2 ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T2, hz j hj]
    have hs3 : ∑ j ∈ Finset.range 10, eg2T3 mkR0 mkR1 ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T3, hz j hj]
    have hs4 : ∑ j ∈ Finset.range 10, eg2T4 p0R0 p0R1 ((tA ++ tB)[j]!).1 ((tA ++ tB)[j]!).2.1 ((tA ++ tB)[j]!).2.2 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T4, hz j hj]
    have hs5 : ∑ j ∈ Finset.range 10, eg2T5 ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T5, hz j hj]
    have hs6 : ∑ j ∈ Finset.range 10, eg2T6 false ((tA ++ tB)[j]!).1 ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j _ => rfl
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; simp only [add_zero]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 10) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf]
    have hd5 := dropLt_valid u (u + 5) spF (by omega) hv
    rw [eg2_5C_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u tA hA _ _ spF hv,
        eg2_5C_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 (u + 5) tB hB _ _ _ hd5.1,
        dropLt_trans (u + 5) (u + 10) spF (by omega)]
    have hsplit : ∀ F : (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ,
        (∑ j ∈ Finset.range 5, F (tA[j]!) (spLookup spF (u + j)) (((x0 % S200_71) / S40_71 ^ j) % B71) (((x1 % S200_71) / S40_71 ^ j) % B71)) +
        (∑ j ∈ Finset.range 5, F (tB[j]!) (spLookup (dropLt (u + 5) spF) (u + 5 + j)) (((x0 / S200_71) / S40_71 ^ j) % B71) (((x1 / S200_71) / S40_71 ^ j) % B71)) =
        ∑ j ∈ Finset.range 10, F ((tA ++ tB)[j]!) (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) := by
      intro F
      rw [show (10 : ℕ) = 5 + 5 by rfl, Finset.sum_range_add]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hget : (tA ++ tB)[j]! = tA[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        rw [S200_71_eq, slot_mod B71_dvd_S40_71 hj', slot_mod B71_dvd_S40_71 hj', hget]
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hget : (tA ++ tB)[5 + j]! = tB[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show 5 + j - tA.length = j by omega, ← List.getElem!_eq_getElem?_getD]
        rw [S200_71_eq, slot_div, slot_div, hd5.2 (u + 5 + j) (by omega),
            show u + 5 + j = u + (5 + j) by omega, hget]
    simp only [land_M200_71_eq, shr_14200_eq]
    rw [add_assoc, hsplit (fun t f b0 b1 => eg2T1 mkB0 mkB1 t.1 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T2 t.1 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T3 mkR0 mkR1 t.1 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T4 p0R0 p0R1 t.1 t.2.1 t.2.2 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T5 t.1 f b0 b1),
        add_assoc, hsplit (fun t _ b0 b1 => eg2T6 hasC4 t.1 b0 b1)]

private lemma eg2_20C_spec {α : Type} (hasC4 : Bool) (mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u : ℕ)
    (t0 t1 t2 t3 : List (ℕ × ℕ × ℕ)) (h0 : t0.length = 5) (h1 : t1.length = 5) (h2 : t2.length = 5) (h3 : t3.length = 5)
    (r0 r1 c0 c1 : ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let ts := (t0 ++ t1) ++ (t2 ++ t3)
    let x0 := (r0 * c0) / S39_71; let x1 := (r1 * c1) / S39_71
    let f (j : ℕ) := spLookup spF (u + j)
    let b0 (j : ℕ) := (x0 / S40_71 ^ j) % B71
    let b1 (j : ℕ) := (x1 / S40_71 ^ j) % B71
    eg2_20C hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u t0 t1 t2 t3 r0 r1 c0 c1 spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 20, eg2T1 mkB0 mkB1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a2 + ∑ j ∈ Finset.range 20, eg2T2 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a3 + ∑ j ∈ Finset.range 20, eg2T3 mkR0 mkR1 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a4 + ∑ j ∈ Finset.range 20, eg2T4 p0R0 p0R1 (ts[j]!).1 (ts[j]!).2.1 (ts[j]!).2.2 (f j) (b0 j) (b1 j))
        (a5 + ∑ j ∈ Finset.range 20, eg2T5 (ts[j]!).1 (f j) (b0 j) (b1 j))
        (a6 + ∑ j ∈ Finset.range 20, eg2T6 hasC4 (ts[j]!).1 (b0 j) (b1 j))
        (dropLt (u + 20) spF) := by
  unfold eg2_20C; dsimp only
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 20) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 20) spF hv hskip.2
    rw [hsp.1, hskip.1]
    have hz : ∀ j ∈ Finset.range 20, spLookup spF (u + j) = 0 := fun j hj =>
      hsp.2 (u + j) (by have := Finset.mem_range.mp hj; omega)
    set ts := (t0 ++ t1) ++ (t2 ++ t3)
    set x0 := (r0 * c0) / S39_71; set x1 := (r1 * c1) / S39_71
    have hs1 : ∑ j ∈ Finset.range 20, eg2T1 mkB0 mkB1 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T1, hz j hj]
    have hs2 : ∑ j ∈ Finset.range 20, eg2T2 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T2, hz j hj]
    have hs3 : ∑ j ∈ Finset.range 20, eg2T3 mkR0 mkR1 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T3, hz j hj]
    have hs4 : ∑ j ∈ Finset.range 20, eg2T4 p0R0 p0R1 (ts[j]!).1 (ts[j]!).2.1 (ts[j]!).2.2 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T4, hz j hj]
    have hs5 : ∑ j ∈ Finset.range 20, eg2T5 (ts[j]!).1 (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg2T5, hz j hj]
    have hs6 : ∑ j ∈ Finset.range 20, eg2T6 false (ts[j]!).1 ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j _ => rfl
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; simp only [add_zero]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 20) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf]
    simp only [forceNat_eq, shr_2769_eq, shr_28400_eq, land_M400_71_eq, nat_mul_eq, nat_add_eq]
    have hd10 := dropLt_valid u (u + 10) spF (by omega) hv
    rw [eg2_10C_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 u t0 t1 h0 h1 _ _ spF hv,
        eg2_10C_spec hasC4 mkB0 mkB1 mkR0 mkR1 p0R0 p0R1 (u + 10) t2 t3 h2 h3 _ _ _ hd10.1,
        dropLt_trans (u + 10) (u + 20) spF (by omega)]
    set x0 := (r0 * c0) / S39_71; set x1 := (r1 * c1) / S39_71
    have hlen01 : (t0 ++ t1).length = 10 := by simp [h0, h1]
    have hsplit : ∀ F : (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ,
        (∑ j ∈ Finset.range 10, F ((t0 ++ t1)[j]!) (spLookup spF (u + j)) (((x0 % S400_71) / S40_71 ^ j) % B71) (((x1 % S400_71) / S40_71 ^ j) % B71)) +
        (∑ j ∈ Finset.range 10, F ((t2 ++ t3)[j]!) (spLookup (dropLt (u + 10) spF) (u + 10 + j)) (((x0 / S400_71) / S40_71 ^ j) % B71) (((x1 / S400_71) / S40_71 ^ j) % B71)) =
        ∑ j ∈ Finset.range 20, F (((t0 ++ t1) ++ (t2 ++ t3))[j]!) (spLookup spF (u + j)) ((x0 / S40_71 ^ j) % B71) ((x1 / S40_71 ^ j) % B71) := by
      intro F
      rw [show (20 : ℕ) = 10 + 10 by rfl, Finset.sum_range_add]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hget : ((t0 ++ t1) ++ (t2 ++ t3))[j]! = (t0 ++ t1)[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        rw [S400_71_eq, slot_mod B71_dvd_S40_71 hj', slot_mod B71_dvd_S40_71 hj', hget]
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hget : ((t0 ++ t1) ++ (t2 ++ t3))[10 + j]! = (t2 ++ t3)[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show 10 + j - (t0 ++ t1).length = j by omega, ← List.getElem!_eq_getElem?_getD]
        rw [S400_71_eq, slot_div, slot_div, hd10.2 (u + 10 + j) (by omega),
            show u + 10 + j = u + (10 + j) by omega, hget]
    rw [add_assoc, hsplit (fun t f b0 b1 => eg2T1 mkB0 mkB1 t.1 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T2 t.1 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T3 mkR0 mkR1 t.1 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T4 p0R0 p0R1 t.1 t.2.1 t.2.2 f b0 b1),
        add_assoc, hsplit (fun t f b0 b1 => eg2T5 t.1 f b0 b1),
        add_assoc, hsplit (fun t _ b0 b1 => eg2T6 hasC4 t.1 b0 b1)]

theorem evalEG2CPS_spec (e : ℕ) (he : e < 1248)
    (hlen2 : (commonNbs (edgeEnds e).1 (edgeEnds e).2).length = 2) :
    evalEG2CPS e = eg6Of7 (evalEGEdgeById e) := by
  have hee := edgeEnds_spec e he
  let a0 : Fin 192 := ⟨(edgeEnds e).1, by omega⟩
  let a2 : Fin 192 := ⟨(edgeEnds e).2, hee.2.1⟩
  have hcn := commonNbs_spec a0 a2
  have hcnF := commonNbsF_eq_commonNbs a0 a2
  rcases hcn_eq : commonNbs a0.val a2.val with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;>
    try (rw [show commonNbs (edgeEnds e).1 (edgeEnds e).2 = commonNbs a0.val a2.val from rfl, hcn_eq] at hlen2; simp only [List.length_nil, List.length_cons] at hlen2; omega)
  have hn0_lt : n0 < 192 := hcn.2.1 n0 (by simp [hcn_eq])
  have hn1_lt : n1 < 192 := hcn.2.1 n1 (by simp [hcn_eq])
  let f0 : Fin 192 := ⟨n0, hn0_lt⟩
  let f1 : Fin 192 := ⟨n1, hn1_lt⟩
  have hf0_lt_f1 : f0 < f1 := by
    have hpw := hcn.1; rw [hcn_eq, List.pairwise_cons] at hpw
    exact hpw.1 n1 (by simp)
  have hstruct := (checkAllEGEdges_spec 1248 le_rfl thm_checkAllEGEdges e he (Nat.zero_le _)).2
  rw [show commonNbs (edgeEnds e).1 (edgeEnds e).2 = [n0, n1] from hcn_eq] at hstruct
  simp only [checkEG2Struct, Bool.and_eq_true, nat_beq_iff,
    getBit4F_eq_getBit4 _ _ _ _ n0 hn0_lt, getBit4F_eq_getBit4 _ _ _ _ n1 hn1_lt,
    (mask4_spec n0 n0 hn0_lt hn0_lt).1, (mask4_spec n1 n1 hn1_lt hn1_lt).1,
    (mask4_spec n0 n1 hn0_lt hn1_lt).1, (mask4_spec n1 n0 hn1_lt hn0_lt).1,
    (mask4_spec n0 n0 hn0_lt hn0_lt).2, (mask4_spec n1 n1 hn1_lt hn1_lt).2,
    (mask4_spec n0 n1 hn0_lt hn1_lt).2, (mask4_spec n1 n0 hn1_lt hn0_lt).2] at hstruct
  rcases hstruct with ⟨⟨⟨⟨⟨⟨⟨hB00, hB11⟩, hB01⟩, hB10⟩, hR00⟩, hR11⟩, hR01⟩, hR10⟩
  have hfr0 : isFrac a0.val n0 = true ∧ isFrac a2.val n0 = true := (hcn.2.2 f0).mp (by simp [hcn_eq, f0])
  have hfr1 : isFrac a0.val n1 = true ∧ isFrac a2.val n1 = true := (hcn.2.2 f1).mp (by simp [hcn_eq, f1])
  have hfr0_2 : isFrac n0 a2.val = true := by rw [(macro_graph_props n0 a2.val hn0_lt a2.isLt).2.1]; exact hfr0.2
  have hfr1_2 : isFrac n1 a2.val = true := by rw [(macro_graph_props n1 a2.val hn1_lt a2.isLt).2.1]; exact hfr1.2
  have hdA0 := directed_tables_spec a0 f0 hfr0.1
  have hdA1 := directed_tables_spec a0 f1 hfr1.1
  have hdC0 := directed_tables_spec f0 a2 hfr0_2
  have hdC1 := directed_tables_spec f1 a2 hfr1_2
  have hsp_cert := certBlockFull_spec _ _ (W_q_spec a0.val a0.isLt).1 (W_q_spec a2.val a2.isLt).1 _ _ _ _ _ _ _ (all_blocks_certified e he)
  have hF02 : ∀ s u : Fin 40, spLookup ((spBlock e)[s.val]!) u.val = Fb89a a0 a2 s u := fun s u => by
    simp only [Fb89a, a0, a2, hee.2.2.1, hee.1, hee.2.2.2.1, ite_true]
  have hp0R0 := pawVec_spec true a0 a2 f0
  have hp0R1 := pawVec_spec true a0 a2 f1
  have hp2R0 := pawVec_spec true a2 a0 f0
  have hp2R1 := pawVec_spec true a2 a0 f1
  let A0 (s t : ℕ) : ℕ := if hs : s < 40 then if ht : t < 40 then Fb89a a0 f0 ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C0 (u t : ℕ) : ℕ := if hu : u < 40 then if ht : t < 40 then w89a f0 ⟨t, ht⟩ * Fb89a f0 a2 ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  let A1 (s t : ℕ) : ℕ := if hs : s < 40 then if ht : t < 40 then Fb89a a0 f1 ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C1 (u t : ℕ) : ℕ := if hu : u < 40 then if ht : t < 40 then w89a f1 ⟨t, ht⟩ * Fb89a f1 a2 ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  have hg0 := group20_40_spec C0 (pCDir n0 a2.val) hdC0.2.1 (fun u hu => by
    simpa [C0, hu] using hdC0.2.2.2.2.1 u hu)
  have hg1 := group20_40_spec C1 (pCDir n1 a2.val) hdC1.2.1 (fun u hu => by
    simpa [C1, hu] using hdC1.2.2.2.2.1 u hu)
  have hB71cap : 40 * (D_DEN * (100000 * D_DEN)) < B71 := by decide
  have hk_slot : ∀ (s u : Fin 40),
      (((pADir a0.val n0)[s.val]! * (if u.val < 20 then (group20_40 (pCDir n0 a2.val)).1 else (group20_40 (pCDir n0 a2.val)).2)) /
        S39_71 / S40_71 ^ (if u.val < 20 then u.val else u.val - 20)) % B71 = bMatSum w89a Fb89a a0 f0 a2 s u ∧
      (((pADir a0.val n1)[s.val]! * (if u.val < 20 then (group20_40 (pCDir n1 a2.val)).1 else (group20_40 (pCDir n1 a2.val)).2)) /
        S39_71 / S40_71 ^ (if u.val < 20 then u.val else u.val - 20)) % B71 = bMatSum w89a Fb89a a0 f1 a2 s u := by
    intro s u
    have hdot : ∀ (fn : Fin 192) (pA : List ℕ) (pC : List ℕ)
        (hpAs : pA[s.val]! = polyEval B71 40 (fun t => if ht : t < 40 then Fb89a a0 fn s ⟨t, ht⟩ else 0))
        (hgL : (group20_40 pC).1 = packKColsPoly B71 40 20 (fun v t => if hv : v < 40 then if ht : t < 40 then w89a fn ⟨t, ht⟩ * Fb89a fn a2 ⟨t, ht⟩ ⟨v, hv⟩ else 0 else 0))
        (hgH : (group20_40 pC).2 = packKColsPoly B71 40 20 (fun v t => if hv : 20 + v < 40 then if ht : t < 40 then w89a fn ⟨t, ht⟩ * Fb89a fn a2 ⟨t, ht⟩ ⟨20 + v, hv⟩ else 0 else 0)),
        ((pA[s.val]! * (if u.val < 20 then (group20_40 pC).1 else (group20_40 pC).2)) /
          S39_71 / S40_71 ^ (if u.val < 20 then u.val else u.val - 20)) % B71 = bMatSum w89a Fb89a a0 fn a2 s u := by
      intro fn pA pC hpAs hgL hgH
      have hba : ∀ t < 40, (if ht : t < 40 then Fb89a a0 fn s ⟨t, ht⟩ else 0) ≤ D_DEN := fun t ht => by
        simp only [ht, dite_true]; exact Fb89a_le_D _ _ _ _
      by_cases hu20 : u.val < 20
      · simp only [hu20, ite_true, hpAs, hgL, S39_71_eq, S40_71_eq]
        rw [kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71cap _ _ hba
              (fun v hv t ht => by simp only [show v < 40 by omega, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec fn.val fn.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
              u.val hu20]
        unfold bMatSum
        have hsum_t : (∑ t : Fin 40, w89a fn t * Fb89a a0 fn s t * Fb89a fn a2 t u) =
            ∑ t ∈ Finset.range 40, if ht : t < 40 then w89a fn ⟨t, ht⟩ * Fb89a a0 fn s ⟨t, ht⟩ * Fb89a fn a2 ⟨t, ht⟩ u else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun t _ => by simp [t.isLt]
        rw [hsum_t]
        apply Finset.sum_congr rfl; intro t ht
        have ht' := Finset.mem_range.mp ht
        simp only [ht', u.isLt, dite_true, Fin.eta]; ring
      · simp only [hu20, ite_false, hpAs, hgH, S39_71_eq, S40_71_eq]
        rw [kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71cap _ _ hba
              (fun v hv t ht => by simp only [show 20 + v < 40 by omega, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec fn.val fn.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
              (u.val - 20) (by have := u.isLt; omega)]
        unfold bMatSum
        have hsum_t : (∑ t : Fin 40, w89a fn t * Fb89a a0 fn s t * Fb89a fn a2 t u) =
            ∑ t ∈ Finset.range 40, if ht : t < 40 then w89a fn ⟨t, ht⟩ * Fb89a a0 fn s ⟨t, ht⟩ * Fb89a fn a2 ⟨t, ht⟩ u else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun t _ => by simp [t.isLt]
        rw [hsum_t]
        apply Finset.sum_congr rfl; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hu40 := u.isLt
        have heq_u : (⟨20 + (u.val - 20), by omega⟩ : Fin 40) = u := Fin.ext (show 20 + (u.val - 20) = u.val by omega)
        simp only [ht', show 20 + (u.val - 20) < 40 by omega, dite_true, heq_u]; ring
    exact ⟨hdot f0 (pADir a0.val n0) (pCDir n0 a2.val) (hdA0.2.2.2.1 s.val s.isLt) hg0.1 hg0.2,
           hdot f1 (pADir a0.val n1) (pCDir n1 a2.val) (hdA1.2.2.2.1 s.val s.isLt) hg1.1 hg1.2⟩
  unfold evalEG2CPS
  have hhasC4 : Nat.beq (Nat.mod (Nat.div (coverRedp_row a0.val) (pow2_192 a2.val)) 2) 1 = inCoverRedp a0.val a2.val :=
    coverRow_bit_pow2 true a0.val a2.val a2.isLt
  have hpR00 := pawVecR_eq_pawVec a0 a2 f0; dsimp only [f0] at hpR00
  have hpR01 := pawVecR_eq_pawVec a0 a2 f1; dsimp only [f1] at hpR01
  have hpR20 := pawVecR_eq_pawVec a2 a0 f0; dsimp only [f0] at hpR20
  have hpR21 := pawVecR_eq_pawVec a2 a0 f1; dsimp only [f1] at hpR21
  simp only [show (edgeEnds e).1 = a0.val from rfl, show (edgeEnds e).2 = a2.val from rfl,
    hhasC4, hcnF, hcn_eq, forceNat_eq, forceNatList_eq, forcePair_eq,
    hpR00, hpR01, hpR20, hpR21]
  have hz3 := zip3N_spec (W_q a2.val) (pawVec true a2.val a0.val n0) (pawVec true a2.val a0.val n1)
    (by rw [(W_q_spec a2.val a2.isLt).1, hp2R0.1]) (by rw [(W_q_spec a2.val a2.isLt).1, hp2R1.1])
  rcases split5N_40 _ (by rw [hz3.1, (W_q_spec a2.val a2.isLt).1]) with
    ⟨t0, t1, t2, t3, t4, t5, t6, t7, hsp5, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩
  rw [hsp5]; dsimp only
  set Z := zip3N (W_q a2.val) (pawVec true a2.val a0.val n0) (pawVec true a2.val a0.val n1)
  have htsL : ∀ j < 20, (((t0 ++ t1) ++ (t2 ++ t3))[j]!) = Z[j]! := by
    intro j hj
    rw [ht0, ht1, ht2, ht3]
    have : ∀ k : Fin 20, ([Z[0]!, Z[1]!, Z[2]!, Z[3]!, Z[4]!] ++ [Z[5]!, Z[6]!, Z[7]!, Z[8]!, Z[9]!] ++
        ([Z[10]!, Z[11]!, Z[12]!, Z[13]!, Z[14]!] ++ [Z[15]!, Z[16]!, Z[17]!, Z[18]!, Z[19]!]))[k.val]! = Z[k.val]! := by
      intro k; fin_cases k <;> rfl
    exact this ⟨j, hj⟩
  have htsH : ∀ j < 20, (((t4 ++ t5) ++ (t6 ++ t7))[j]!) = Z[20 + j]! := by
    intro j hj
    rw [ht4, ht5, ht6, ht7]
    have : ∀ k : Fin 20, ([Z[20]!, Z[21]!, Z[22]!, Z[23]!, Z[24]!] ++ [Z[25]!, Z[26]!, Z[27]!, Z[28]!, Z[29]!] ++
        ([Z[30]!, Z[31]!, Z[32]!, Z[33]!, Z[34]!] ++ [Z[35]!, Z[36]!, Z[37]!, Z[38]!, Z[39]!]))[k.val]! = Z[20 + k.val]! := by
      intro k; fin_cases k <;> rfl
    exact this ⟨j, hj⟩
  set mkB0 := countCommon3B false a0.val n0 a2.val
  set mkB1 := countCommon3B false a0.val n1 a2.val
  set mkR0 := countCommon3B true a0.val n0 a2.val
  set mkR1 := countCommon3B true a0.val n1 a2.val
  let rowT (s : Fin 40) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * (bMatSum w89a Fb89a a0 f0 a2 s u * mkB0 + bMatSum w89a Fb89a a0 f1 a2 s u * mkB1),
     ∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * (bMatSum w89a Fb89a a0 f0 a2 s u * bMatSum w89a Fb89a a0 f0 a2 s u + bMatSum w89a Fb89a a0 f1 a2 s u * bMatSum w89a Fb89a a0 f1 a2 s u),
     ∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * (bMatSum w89a Fb89a a0 f0 a2 s u * mkR0 + bMatSum w89a Fb89a a0 f1 a2 s u * mkR1),
     ∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * (bMatSum w89a Fb89a a0 f0 a2 s u * ((pawVec true a0.val a2.val n0)[s.val]! + (pawVec true a2.val a0.val n0)[u.val]!) +
       bMatSum w89a Fb89a a0 f1 a2 s u * ((pawVec true a0.val a2.val n1)[s.val]! + (pawVec true a2.val a0.val n1)[u.val]!)),
     ∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * (2 * (bMatSum w89a Fb89a a0 f0 a2 s u * bMatSum w89a Fb89a a0 f1 a2 s u)),
     ∑ u : Fin 40, if inCoverRedp a0.val a2.val then w89a a0 s * w89a a2 u * (bMatSum w89a Fb89a a0 f0 a2 s u * bMatSum w89a Fb89a a0 f1 a2 s u) else 0)
  have hrows : ∀ (m off : ℕ) (ws : List ℕ) (sps : List (List ℕ)) (lr0 lr1 l0R0 l0R1 : List ℕ)
      (k1 k2 k3 k4 k5 k6 : ℕ),
      off + m = 40 → ws.length = m → sps.length = m → lr0.length = m → lr1.length = m →
      l0R0.length = m → l0R1.length = m →
      (∀ j < m, ws[j]! = (W_q a0.val)[off + j]!) →
      (∀ j < m, sps[j]! = (spBlock e)[off + j]!) →
      (∀ j < m, lr0[j]! = (pADir a0.val n0)[off + j]!) →
      (∀ j < m, lr1[j]! = (pADir a0.val n1)[off + j]!) →
      (∀ j < m, l0R0[j]! = (pawVec true a0.val a2.val n0)[off + j]!) →
      (∀ j < m, l0R1[j]! = (pawVec true a0.val a2.val n1)[off + j]!) →
      eg2RowsCPS (inCoverRedp a0.val a2.val) mkB0 mkB1 mkR0 mkR1
        (group20_40 (pCDir n0 a2.val)).1 (group20_40 (pCDir n0 a2.val)).2
        (group20_40 (pCDir n1 a2.val)).1 (group20_40 (pCDir n1 a2.val)).2
        t0 t1 t2 t3 t4 t5 t6 t7 ws sps lr0 lr1 l0R0 l0R1 k1 k2 k3 k4 k5 k6 =
      (k1 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).1 else 0,
       k2 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.1 else 0,
       k3 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.1 else 0,
       k4 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.2.1 else 0,
       k5 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.2.2.1 else 0,
       k6 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.2.2.2 else 0) := by
    intro m; induction m with
    | zero =>
      intro off ws _ _ _ _ _ k1 k2 k3 k4 k5 k6 _ hw _ _ _ _ _ _ _ _ _ _ _
      rcases ws with _ | _
      · simp [eg2RowsCPS]
      · simp at hw
    | succ m ih =>
      intro off ws sps lr0 lr1 l0R0 l0R1 k1 k2 k3 k4 k5 k6 hom hw hs hr0 hr1 h0r0 h0r1 gw gs gr0 gr1 g0r0 g0r1
      rcases ws with _ | ⟨w, ws'⟩
      · simp at hw
      rcases sps with _ | ⟨sp, sps'⟩
      · simp at hs
      rcases lr0 with _ | ⟨ra0, lr0'⟩
      · simp at hr0
      rcases lr1 with _ | ⟨ra1, lr1'⟩
      · simp at hr1
      rcases l0R0 with _ | ⟨q0R0, l0R0'⟩
      · simp at h0r0
      rcases l0R1 with _ | ⟨q0R1, l0R1'⟩
      · simp at h0r1
      have hoff : off < 40 := by omega
      let sf : Fin 40 := ⟨off, hoff⟩
      have hw0 : w = (W_q a0.val)[off]! := by simpa using gw 0 (by omega)
      have hsp0 : sp = (spBlock e)[off]! := by simpa using gs 0 (by omega)
      have hra0 : ra0 = (pADir a0.val n0)[off]! := by simpa using gr0 0 (by omega)
      have hra1 : ra1 = (pADir a0.val n1)[off]! := by simpa using gr1 0 (by omega)
      have hq0 : q0R0 = (pawVec true a0.val a2.val n0)[off]! := by simpa using g0r0 0 (by omega)
      have hq1 : q0R1 = (pawVec true a0.val a2.val n1)[off]! := by simpa using g0r1 0 (by omega)
      have hv0 : spRowValid 0 sp = true := hsp0 ▸ hsp_cert.2.2.2.2.2.2.2.1 off hoff
      have hd20 := dropLt_valid 0 20 sp (by omega) hv0
      unfold eg2RowsCPS
      simp only [unconsL, uncons0]
      rw [eg2_20C_spec (inCoverRedp a0.val a2.val) mkB0 mkB1 mkR0 mkR1 q0R0 q0R1 0 t0 t1 t2 t3
            (by rw [ht0]; rfl) (by rw [ht1]; rfl) (by rw [ht2]; rfl) (by rw [ht3]; rfl) _ _ _ _ sp hv0,
          eg2_20C_spec (inCoverRedp a0.val a2.val) mkB0 mkB1 mkR0 mkR1 q0R0 q0R1 20 t4 t5 t6 t7
            (by rw [ht4]; rfl) (by rw [ht5]; rfl) (by rw [ht6]; rfl) (by rw [ht7]; rfl) _ _ _ _ _ hd20.1]
      simp only [force6_eq, nat_add_eq, nat_mul_eq, zero_add]
      rw [ih (off + 1) ws' sps' lr0' lr1' l0R0' l0R1' _ _ _ _ _ _ (by omega)
            (by simpa using hw) (by simpa using hs) (by simpa using hr0) (by simpa using hr1)
            (by simpa using h0r0) (by simpa using h0r1)
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using gw (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using gs (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using gr0 (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using gr1 (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using g0r0 (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using g0r1 (j + 1) (by omega))]
      have hcomb40 : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ),
          w * ((∑ j ∈ Finset.range 20,
                F (((t0 ++ t1) ++ (t2 ++ t3))[j]!).1 (((t0 ++ t1) ++ (t2 ++ t3))[j]!).2.1 (((t0 ++ t1) ++ (t2 ++ t3))[j]!).2.2
                  (spLookup sp j) (((ra0 * (group20_40 (pCDir n0 a2.val)).1) / S39_71 / S40_71 ^ j) % B71)
                  (((ra1 * (group20_40 (pCDir n1 a2.val)).1) / S39_71 / S40_71 ^ j) % B71)) +
               ∑ j ∈ Finset.range 20,
                F (((t4 ++ t5) ++ (t6 ++ t7))[j]!).1 (((t4 ++ t5) ++ (t6 ++ t7))[j]!).2.1 (((t4 ++ t5) ++ (t6 ++ t7))[j]!).2.2
                  (spLookup (dropLt 20 sp) (20 + j)) (((ra0 * (group20_40 (pCDir n0 a2.val)).2) / S39_71 / S40_71 ^ j) % B71)
                  (((ra1 * (group20_40 (pCDir n1 a2.val)).2) / S39_71 / S40_71 ^ j) % B71)) =
          ∑ u : Fin 40, w89a a0 sf * F (w89a a2 u) ((pawVec true a2.val a0.val n0)[u.val]!) ((pawVec true a2.val a0.val n1)[u.val]!)
            (Fb89a a0 a2 sf u) (bMatSum w89a Fb89a a0 f0 a2 sf u) (bMatSum w89a Fb89a a0 f1 a2 sf u) := by
        intro F
        have hsum_u : (∑ u : Fin 40, w89a a0 sf * F (w89a a2 u) ((pawVec true a2.val a0.val n0)[u.val]!) ((pawVec true a2.val a0.val n1)[u.val]!)
              (Fb89a a0 a2 sf u) (bMatSum w89a Fb89a a0 f0 a2 sf u) (bMatSum w89a Fb89a a0 f1 a2 sf u)) =
            ∑ u ∈ Finset.range 40, if hu : u < 40 then w89a a0 sf *
              F (w89a a2 ⟨u, hu⟩) ((pawVec true a2.val a0.val n0)[u]!) ((pawVec true a2.val a0.val n1)[u]!)
                (Fb89a a0 a2 sf ⟨u, hu⟩) (bMatSum w89a Fb89a a0 f0 a2 sf ⟨u, hu⟩) (bMatSum w89a Fb89a a0 f1 a2 sf ⟨u, hu⟩) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun u _ => by simp [u.isLt]
        have h40 : Finset.range 40 = Finset.range (20 + 20) := rfl
        rw [hsum_u, h40, Finset.sum_range_add, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          let uf : Fin 40 := ⟨j, by omega⟩
          have hks := hk_slot sf uf
          simp only [show uf.val < 20 from hj', ite_true] at hks
          have hzj := hz3.2 j (by rw [(W_q_spec a2.val a2.isLt).1]; omega)
          rw [htsL j hj', hzj, hsp0, hF02 sf uf, hra0, hra1, hks.1, hks.2, hw0]
          simp [uf.isLt, w89a, sf, uf]
        · apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          let uf : Fin 40 := ⟨20 + j, by omega⟩
          have hks := hk_slot sf uf
          simp only [show ¬ (uf.val < 20) by simp [uf], ite_false, show uf.val - 20 = j by simp [uf]] at hks
          have hzj := hz3.2 (20 + j) (by rw [(W_q_spec a2.val a2.isLt).1]; omega)
          rw [htsH j hj', hzj, hd20.2 (20 + j) (by omega), hsp0, hF02 sf uf, hra0, hra1, hks.1, hks.2, hw0]
          simp [uf.isLt, w89a, sf, uf]
      have hsh : ∀ G : ℕ → ℕ, (∑ j ∈ Finset.range m, G (off + 1 + j)) = ∑ j ∈ Finset.range m, G (off + (j + 1)) :=
        fun G => Finset.sum_congr rfl fun j _ => by rw [show off + 1 + j = off + (j + 1) by omega]
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ _ f b0 b1 => eg2T1 mkB0 mkB1 wu f b0 b1)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT, eg2T1]
        have : ∑ u : Fin 40, w89a a0 sf * (w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * mkB0 + bMatSum w89a Fb89a a0 f1 a2 sf u * mkB1)) =
            ∑ u : Fin 40, w89a a0 sf * w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * mkB0 + bMatSum w89a Fb89a a0 f1 a2 sf u * mkB1) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ _ f b0 b1 => eg2T2 wu f b0 b1)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT, eg2T2]
        have : ∑ u : Fin 40, w89a a0 sf * (w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * bMatSum w89a Fb89a a0 f0 a2 sf u + bMatSum w89a Fb89a a0 f1 a2 sf u * bMatSum w89a Fb89a a0 f1 a2 sf u)) =
            ∑ u : Fin 40, w89a a0 sf * w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * bMatSum w89a Fb89a a0 f0 a2 sf u + bMatSum w89a Fb89a a0 f1 a2 sf u * bMatSum w89a Fb89a a0 f1 a2 sf u) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ _ f b0 b1 => eg2T3 mkR0 mkR1 wu f b0 b1)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT, eg2T3]
        have : ∑ u : Fin 40, w89a a0 sf * (w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * mkR0 + bMatSum w89a Fb89a a0 f1 a2 sf u * mkR1)) =
            ∑ u : Fin 40, w89a a0 sf * w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * mkR0 + bMatSum w89a Fb89a a0 f1 a2 sf u * mkR1) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu r0 r1 f b0 b1 => eg2T4 q0R0 q0R1 wu r0 r1 f b0 b1)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT, eg2T4, hq0, hq1]
        have : ∑ u : Fin 40, w89a a0 sf * (w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * ((pawVec true a0.val a2.val n0)[off]! + (pawVec true a2.val a0.val n0)[u.val]!) +
              bMatSum w89a Fb89a a0 f1 a2 sf u * ((pawVec true a0.val a2.val n1)[off]! + (pawVec true a2.val a0.val n1)[u.val]!))) =
            ∑ u : Fin 40, w89a a0 sf * w89a a2 u * Fb89a a0 a2 sf u * (bMatSum w89a Fb89a a0 f0 a2 sf u * ((pawVec true a0.val a2.val n0)[off]! + (pawVec true a2.val a0.val n0)[u.val]!) +
              bMatSum w89a Fb89a a0 f1 a2 sf u * ((pawVec true a0.val a2.val n1)[off]! + (pawVec true a2.val a0.val n1)[u.val]!)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ _ f b0 b1 => eg2T5 wu f b0 b1)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.2.2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT, eg2T5]
        have : ∑ u : Fin 40, w89a a0 sf * (w89a a2 u * Fb89a a0 a2 sf u * (2 * (bMatSum w89a Fb89a a0 f0 a2 sf u * bMatSum w89a Fb89a a0 f1 a2 sf u))) =
            ∑ u : Fin 40, w89a a0 sf * w89a a2 u * Fb89a a0 a2 sf u * (2 * (bMatSum w89a Fb89a a0 f0 a2 sf u * bMatSum w89a Fb89a a0 f1 a2 sf u)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      · dsimp only; rw [hcomb40 (fun wu _ _ _ b0 b1 => eg2T6 (inCoverRedp a0.val a2.val) wu b0 b1)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.2.2.2 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT, eg2T6]
        have : ∑ u : Fin 40, w89a a0 sf * (if inCoverRedp a0.val a2.val = true then w89a a2 u * (bMatSum w89a Fb89a a0 f0 a2 sf u * bMatSum w89a Fb89a a0 f1 a2 sf u) else 0) =
            ∑ u : Fin 40, if inCoverRedp a0.val a2.val = true then w89a a0 sf * w89a a2 u * (bMatSum w89a Fb89a a0 f0 a2 sf u * bMatSum w89a Fb89a a0 f1 a2 sf u) else 0 :=
          Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        rw [this]; ring
  rw [hrows 40 0 (W_q a0.val) (spBlock e) (pADir a0.val n0) (pADir a0.val n1)
        (pawVec true a0.val a2.val n0) (pawVec true a0.val a2.val n1) 0 0 0 0 0 0 rfl
        (W_q_spec a0.val a0.isLt).1 hsp_cert.1 hdA0.1 hdA1.1 hp0R0.1 hp0R1.1
        (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)
        (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)]
  have hev : (evalEGEdgeById e).1 = k3EdgeSum false a0 a2 ∧
      (evalEGEdgeById e).2.1 = pawEdgeSum false a0 a2 + pawEdgeSum false a2 a0 ∧
      (evalEGEdgeById e).2.2.1 = diamEdgeSum false a0 a2 ∧
      (evalEGEdgeById e).2.2.2.1 = k3EdgeSum true a0 a2 ∧
      (evalEGEdgeById e).2.2.2.2.1 = pawEdgeSum true a0 a2 + pawEdgeSum true a2 a0 ∧
      (evalEGEdgeById e).2.2.2.2.2.1 = diamEdgeSum true a0 a2 ∧
      (evalEGEdgeById e).2.2.2.2.2.2 =
        if inCoverRedp a0.val a2.val then
          ∑ a1 : Fin 192, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3),
            C_redp89a a1 a3 * c4PairSum a0 a2 a1 a3
        else 0 := evalEGEdgeById_spec e he
  dsimp only [eg6Of7] at hev ⊢
  have hsum2 : ∀ F : Fin 192 → ℕ, (∀ a1, a1 ≠ f0 → a1 ≠ f1 → F a1 = 0) →
      ∑ a1 : Fin 192, F a1 = F f0 + F f1 := fun F hz => by
    have hsub : ({f0, f1} : Finset (Fin 192)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun x _ hx => hz x (by intro h; exact hx (by simp [h])) (by intro h; exact hx (by simp [h]))),
        Finset.sum_pair (ne_of_lt hf0_lt_f1)]
  have hb0_out : ∀ a1 : Fin 192, a1 ≠ f0 → a1 ≠ f1 → ∀ s u : Fin 40, bMatSum w89a Fb89a a0 a1 a2 s u = 0 := by
    intro a1 hne0 hne1 s u
    have hnm : a1.val ∉ commonNbs a0.val a2.val := by
      rw [hcn_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hne0 (Fin.ext h), fun h => hne1 (Fin.ext h)⟩
    have hnot : isFrac a0.val a1.val = false ∨ isFrac a2.val a1.val = false := by
      cases hfa : isFrac a0.val a1.val
      · exact Or.inl rfl
      · cases hfc : isFrac a2.val a1.val
        · exact Or.inr rfl
        · exact absurd ((hcn.2.2 a1).mpr ⟨hfa, hfc⟩) hnm
    rcases hnot with hf | hf
    · exact bMatSum_eq_zero_of_not_frac_left _ _ _ _ _ hf
    · exact bMatSum_eq_zero_of_not_frac_right _ _ _ _ _ hf
  have hr40 : ∀ G : Fin 40 → ℕ, (∑ j ∈ Finset.range 40, if hj : j < 40 then G ⟨j, hj⟩ else 0) = ∑ s : Fin 40, G s := by
    intro G; rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s _; simp [s.isLt]
  simp only [zero_add]
  rw [hr40 (fun s => (rowT s).1), hr40 (fun s => (rowT s).2.1), hr40 (fun s => (rowT s).2.2.1),
      hr40 (fun s => (rowT s).2.2.2.1), hr40 (fun s => (rowT s).2.2.2.2.1), hr40 (fun s => (rowT s).2.2.2.2.2)]
  dsimp only [rowT]
  rw [hev.1, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2.1, hev.2.2.2.2.2.1, hev.2.2.2.2.2.2]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold k3EdgeSum
    rw [hsum2 (fun a1 => (∑ s : Fin 40, ∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * bMatSum w89a Fb89a a0 a1 a2 s u) *
          ∑ a3 : Fin 192, C_of_bool false a0 a3 * C_of_bool false a1 a3 * C_of_bool false a2 a3 * macroWt w89a a3)
          (fun a1 h0 h1 => by simp [hb0_out a1 h0 h1]),
        ← countCommon3B_spec false a0 f0 a2, ← countCommon3B_spec false a0 f1 a2]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _; ring
  · unfold diamEdgeSum
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
    apply congrArg₂ (· * ·) rfl
    rw [hsum2 _ (fun a1 h0 h1 => by simp [hb0_out a1 h0 h1]),
        hsum2 _ (fun a3 h0 h1 => by simp [hb0_out a3 h0 h1]),
        hsum2 _ (fun a3 h0 h1 => by simp [hb0_out a3 h0 h1])]
    simp only [C_of_bool, Bool.false_eq_true, ite_false, C_blue89a, f0, f1, hB00, hB11, hB01, hB10]; ring
  · unfold k3EdgeSum
    rw [hsum2 (fun a1 => (∑ s : Fin 40, ∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * bMatSum w89a Fb89a a0 a1 a2 s u) *
          ∑ a3 : Fin 192, C_of_bool true a0 a3 * C_of_bool true a1 a3 * C_of_bool true a2 a3 * macroWt w89a a3)
          (fun a1 h0 h1 => by simp [hb0_out a1 h0 h1]),
        ← countCommon3B_spec true a0 f0 a2, ← countCommon3B_spec true a0 f1 a2]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _; ring
  · unfold pawEdgeSum
    rw [hsum2 (fun a1 => ∑ s0 : Fin 40, ∑ s2 : Fin 40, w89a a0 s0 * w89a a2 s2 * Fb89a a0 a2 s0 s2 * bMatSum w89a Fb89a a0 a1 a2 s0 s2 *
          ∑ a3 : Fin 192, C_of_bool true a0 a3 * C_of_bool true a1 a3 * fwSum w89a Fb89a a2 a3 s2)
          (fun a1 h0 h1 => by simp [hb0_out a1 h0 h1]),
        hsum2 (fun a1 => ∑ s0 : Fin 40, ∑ s2 : Fin 40, w89a a2 s0 * w89a a0 s2 * Fb89a a2 a0 s0 s2 * bMatSum w89a Fb89a a2 a1 a0 s0 s2 *
          ∑ a3 : Fin 192, C_of_bool true a2 a3 * C_of_bool true a1 a3 * fwSum w89a Fb89a a0 a3 s2)
          (fun a1 h0 h1 => by
            have hb' : ∀ s u, bMatSum w89a Fb89a a2 a1 a0 s u = 0 := fun s u => by
              rw [bMatSum_symm_ends]; exact hb0_out a1 h0 h1 u s
            simp [hb'])]
    have hsw : ∀ (fn : Fin 192),
        (∑ s0 : Fin 40, ∑ s2 : Fin 40, w89a a2 s0 * w89a a0 s2 * Fb89a a2 a0 s0 s2 *
          bMatSum w89a Fb89a a2 fn a0 s0 s2 *
          ∑ a3 : Fin 192, C_of_bool true a2 a3 * C_of_bool true fn a3 * fwSum w89a Fb89a a0 a3 s2) =
        ∑ s0 : Fin 40, ∑ s2 : Fin 40, w89a a0 s0 * w89a a2 s2 * Fb89a a0 a2 s0 s2 *
          bMatSum w89a Fb89a a0 fn a2 s0 s2 * (pawVec true a0.val a2.val fn.val)[s0.val]! := by
      intro fn; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s0 _; apply Finset.sum_congr rfl; intro s2 _
      rw [Fb89a_symm a2 a0 s2 s0, bMatSum_symm_ends a2 fn a0 s2 s0, (pawVec_spec true a0 a2 fn).2 s0]; ring
    rw [hsw f0, hsw f1]
    simp only [← (pawVec_spec true a2 a0 f0).2, ← (pawVec_spec true a2 a0 f1).2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s0 _; apply Finset.sum_congr rfl; intro s2 _; ring
  · unfold diamEdgeSum
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
    apply congrArg₂ (· * ·) rfl
    rw [hsum2 _ (fun a1 h0 h1 => by simp [hb0_out a1 h0 h1]),
        hsum2 _ (fun a3 h0 h1 => by simp [hb0_out a3 h0 h1]),
        hsum2 _ (fun a3 h0 h1 => by simp [hb0_out a3 h0 h1])]
    simp only [C_of_bool, ite_true, C_redp89a, f0, f1, hR00, hR11, hR01, hR10]; ring
  · by_cases hcov : inCoverRedp a0.val a2.val = true
    · simp only [hcov, ite_true]
      rw [hsum2 _ (fun a1 h0 h1 => by apply Finset.sum_eq_zero; intro a3 _; simp [c4PairSum, hb0_out a1 h0 h1])]
      have h1 : ∑ a3 ∈ Finset.univ.filter (fun a3 => f0 < a3), C_redp89a f0 a3 * c4PairSum a0 a2 f0 a3 =
          c4PairSum a0 a2 f0 f1 := by
        rw [Finset.sum_filter, hsum2 _ (fun a3 h0 h1 => by split_ifs <;> simp [c4PairSum, hb0_out a3 h0 h1])]
        simp [hf0_lt_f1, C_redp89a, f0, f1, hR01]
      have h2 : ∑ a3 ∈ Finset.univ.filter (fun a3 => f1 < a3), C_redp89a f1 a3 * c4PairSum a0 a2 f1 a3 = 0 := by
        rw [Finset.sum_filter, hsum2 _ (fun a3 h0 h1 => by split_ifs <;> simp [c4PairSum, hb0_out a3 h0 h1])]
        simp [show ¬ (f1 < f0) from not_lt_of_gt hf0_lt_f1]
      rw [h1, h2, add_zero]; unfold c4PairSum
      apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _; ring
    · simp only [hcov, Bool.false_eq_true, ite_false, Finset.sum_const_zero]


private def eg12ExpB (i j : ℕ) : ℕ :=
  if i = j then 1
  else if (i ≤ 5 ∧ 6 ≤ j ∧ j ≠ i + 6) ∨ (6 ≤ i ∧ j ≤ 5 ∧ i ≠ j + 6) then 1
  else 0

private def eg12ExpR (i j : ℕ) : ℕ := if i = j then 0 else 1 - eg12ExpB i j

private lemma checkEG12MatrixRow_spec (i xi : ℕ) (hxi : xi < 192) :
    ∀ (j0 : ℕ) (xs : List ℕ), (∀ x ∈ xs, x < 192) →
      checkEG12MatrixRow i xi j0 xs = true →
      ∀ k (hk : k < xs.length),
        C_blue xi xs[k] = eg12ExpB i (j0 + k) ∧ C_redp xi xs[k] = eg12ExpR i (j0 + k)
  | _, [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | j0, xj :: rest, hbnd, hchk, k, hk => by
    have hxj : xj < 192 := hbnd xj (by simp)
    unfold checkEG12MatrixRow at hchk
    simp only [Bool.and_eq_true, nat_beq_iff] at hchk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have h1 := hchk.1.1; have h2 := hchk.1.2
      rw [getBit4F_eq_getBit4 _ _ _ _ xj hxj, (mask4_spec xi xj hxi hxj).1] at h1
      rw [getBit4F_eq_getBit4 _ _ _ _ xj hxj, (mask4_spec xi xj hxi hxj).2] at h2
      have hbe : (if i = j0 then 1
          else if ((Nat.ble i 5 && Nat.ble 6 j0 && !Nat.beq j0 (Nat.add i 6)) ||
                   (Nat.ble 6 i && Nat.ble j0 5 && !Nat.beq i (Nat.add j0 6))) = true then 1 else 0) =
          eg12ExpB i j0 := by
        unfold eg12ExpB
        by_cases hij : i = j0
        · simp [hij]
        · have hcond :
              ((Nat.ble i 5 && Nat.ble 6 j0 && !Nat.beq j0 (Nat.add i 6)) ||
               (Nat.ble 6 i && Nat.ble j0 5 && !Nat.beq i (Nat.add j0 6))) = true ↔
              ((i ≤ 5 ∧ 6 ≤ j0 ∧ j0 ≠ i + 6) ∨ (6 ≤ i ∧ j0 ≤ 5 ∧ i ≠ j0 + 6)) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff, nat_add_eq]
            have hne : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := fun a b => by
              cases h : Nat.beq a b
              · exact ⟨fun _ heq => by rw [heq, (nat_beq_iff b b).mpr rfl] at h; simp at h, fun _ => rfl⟩
              · exact ⟨fun h' => by simp at h', fun hne => absurd ((nat_beq_iff a b).mp h) hne⟩
            rw [hne, hne]
            simp only [and_assoc]
          simp only [hij, ite_false]
          by_cases hc : (i ≤ 5 ∧ 6 ≤ j0 ∧ j0 ≠ i + 6) ∨ (6 ≤ i ∧ j0 ≤ 5 ∧ i ≠ j0 + 6)
          · simp only [hcond.mpr hc, hc, ite_true]
          · have hfalse : ((Nat.ble i 5 && Nat.ble 6 j0 && !Nat.beq j0 (Nat.add i 6)) ||
                (Nat.ble 6 i && Nat.ble j0 5 && !Nat.beq i (Nat.add j0 6))) = false :=
              Bool.eq_false_iff.mpr (fun ht => hc (hcond.mp ht))
            simp only [hfalse, Bool.false_eq_true, hc, ite_false]
      have hre : (if i = j0 then 0 else Nat.sub 1 (eg12ExpB i j0)) = eg12ExpR i j0 := by
        unfold eg12ExpR
        by_cases hij : i = j0
        · simp [hij]
        · simp [hij]
      rw [hbe] at h1 h2; rw [hre] at h2
      exact ⟨h1, h2⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      have ih := checkEG12MatrixRow_spec i xi hxi (j0 + 1) rest (fun x hx => hbnd x (by simp [hx])) hchk.2 k' (Nat.lt_of_succ_lt_succ hk)
      simpa [show j0 + 1 + k' = j0 + (k' + 1) by omega] using ih

private lemma checkEG12Matrix_spec (ord : List ℕ) (hbnd : ∀ x ∈ ord, x < 192) :
    ∀ (i0 : ℕ) (xs : List ℕ), (∀ x ∈ xs, x < 192) →
      checkEG12Matrix ord i0 xs = true →
      ∀ r (hr : r < xs.length), ∀ c (hc : c < ord.length),
        C_blue xs[r] ord[c] = eg12ExpB (i0 + r) c ∧ C_redp xs[r] ord[c] = eg12ExpR (i0 + r) c
  | _, [], _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | i0, xi :: rest, hxs, hchk, r, hr, c, hc => by
    simp only [checkEG12Matrix, Bool.and_eq_true] at hchk
    cases r with
    | zero =>
      simpa using checkEG12MatrixRow_spec i0 xi (hxs xi (by simp)) 0 ord hbnd hchk.1 c hc
    | succ r' =>
      simp only [List.length_cons] at hr
      have ih := checkEG12Matrix_spec ord hbnd (i0 + 1) rest (fun x hx => hxs x (by simp [hx])) hchk.2 r' (Nat.lt_of_succ_lt_succ hr) c hc
      simpa [show i0 + 1 + r' = i0 + (r' + 1) by omega] using ih

private lemma checkEG12OrdersList_spec :
    ∀ (ls : List (ℕ × List ℕ)), checkEG12OrdersList ls = true →
      ∀ p ∈ ls, checkEG12One p.1 p.2 = true
  | [], _, _, h => by simp at h
  | p :: rest, hchk, q, hmem => by
    simp only [checkEG12OrdersList, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact hchk.1
    · exact checkEG12OrdersList_spec rest hchk.2 q hr

private lemma sum_fin12_split (f : Fin 12 → ℕ) :
    ∑ i : Fin 12, f i = (∑ i : Fin 6, f ⟨i.val, by omega⟩) + ∑ i : Fin 6, f ⟨i.val + 6, by omega⟩ := by
  have h12 : ∑ i : Fin 12, f i = ∑ i ∈ Finset.range 12, if hi : i < 12 then f ⟨i, hi⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have h6a : (∑ i : Fin 6, f ⟨i.val, by omega⟩) = ∑ i ∈ Finset.range 6, if hi : i < 12 then f ⟨i, hi⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by simp [show i.val < 12 by omega]
  have h6b : (∑ i : Fin 6, f ⟨i.val + 6, by omega⟩) = ∑ i ∈ Finset.range 6, if hi : 6 + i < 12 then f ⟨6 + i, hi⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      have hlt : 6 + i.val < 12 := by omega
      simp only [hlt, dite_true]
      exact congrArg f (Fin.ext (by dsimp only; omega))
  have h12r : Finset.range 12 = Finset.range (6 + 6) := rfl
  rw [h12, h6a, h6b, h12r, Finset.sum_range_add]

private lemma sum_fin12_irrefl_symm (F : Fin 12 → Fin 12 → ℕ)
    (hsym : ∀ i j, F i j = F j i) (hirr : ∀ i, F i i = 0) :
    ∑ i : Fin 12, ∑ j : Fin 12, F i j =
      2 * ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j), F i j := by
  have hlt_gt : ∀ i : Fin 12,
      ∑ j : Fin 12, F i j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j), F i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j < i), F i j) := by
    intro i
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hirr i]
    · simp [hgt, not_lt_of_gt hgt]
  simp_rw [hlt_gt, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j < i), F i j =
      ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j), F i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [hsym j i]
  rw [hswap]; ring

private lemma eg12Quad_spec (v : Fin 12 → ℕ) :
    let q := eg12Quad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
    q.1 = ∑ i : Fin 12, ∑ j : Fin 12, eg12ExpB i.val j.val * (v i * v j) ∧
    q.2 = ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j), eg12ExpR i.val j.val * (v i * v j) ∧
    2 * q.2 = ∑ i : Fin 12, ∑ j : Fin 12, eg12ExpR i.val j.val * (v i * v j) := by
  have h6 : ∀ f : Fin 6 → ℕ, ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
    simp [Fin.sum_univ_six]
  set A : Fin 6 → ℕ := fun i => v ⟨i.val, by omega⟩
  set B : Fin 6 → ℕ := fun i => v ⟨i.val + 6, by omega⟩
  have hB_aa : ∀ i j : Fin 6, eg12ExpB i.val j.val = if i = j then 1 else 0 := fun i j => by
    unfold eg12ExpB; have hi := i.isLt; have hj := j.isLt
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne, show ¬ (6 ≤ j.val) by omega, show ¬ (6 ≤ i.val) by omega]
  have hB_bb : ∀ i j : Fin 6, eg12ExpB (i.val + 6) (j.val + 6) = if i = j then 1 else 0 := fun i j => by
    unfold eg12ExpB; have hi := i.isLt; have hj := j.isLt
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne, show ¬ (i.val + 6 ≤ 5) by omega, show ¬ (j.val + 6 ≤ 5) by omega]
  have hB_ab : ∀ i j : Fin 6, eg12ExpB i.val (j.val + 6) = if i = j then 0 else 1 := fun i j => by
    unfold eg12ExpB; have hi := i.isLt; have hj := j.isLt
    by_cases h : i = j
    · subst h; simp
    · have hne1 : i.val ≠ j.val + 6 := by omega
      have hne2 : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
      simp [h, hne1, hne2, show i.val ≤ 5 by omega, show 6 ≤ j.val + 6 by omega]
  have hB_ba : ∀ i j : Fin 6, eg12ExpB (i.val + 6) j.val = if i = j then 0 else 1 := fun i j => by
    unfold eg12ExpB; have hi := i.isLt; have hj := j.isLt
    by_cases h : i = j
    · subst h; simp
    · have hne1 : i.val + 6 ≠ j.val := by omega
      have hne2 : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne1, hne2, show j.val ≤ 5 by omega, show 6 ≤ i.val + 6 by omega]
  have hR_aa : ∀ i j : Fin 6, eg12ExpR i.val j.val = if i = j then 0 else 1 := fun i j => by
    unfold eg12ExpR; rw [hB_aa i j]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv); simp [h, hne]
  have hR_bb : ∀ i j : Fin 6, eg12ExpR (i.val + 6) (j.val + 6) = if i = j then 0 else 1 := fun i j => by
    unfold eg12ExpR; rw [hB_bb i j]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv); simp [h, hne]
  have hR_ab : ∀ i j : Fin 6, eg12ExpR i.val (j.val + 6) = if i = j then 1 else 0 := fun i j => by
    unfold eg12ExpR; rw [hB_ab i j]
    have hne : i.val ≠ j.val + 6 := by have := i.isLt; omega
    by_cases h : i = j <;> simp [h, hne]
  have hR_ba : ∀ i j : Fin 6, eg12ExpR (i.val + 6) j.val = if i = j then 1 else 0 := fun i j => by
    unfold eg12ExpR; rw [hB_ba i j]
    have hne : i.val + 6 ≠ j.val := by have := j.isLt; omega
    by_cases h : i = j <;> simp [h, hne]
  have hsum_diag : ∀ f : Fin 6 → Fin 6 → ℕ,
      ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 1 else 0) * f i j = ∑ i : Fin 6, f i i := fun f => by
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single i (fun j _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ i) h)]; simp
  have hsum_off : ∀ (X Y : Fin 6 → ℕ),
      (∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 0 else 1) * (X i * Y j)) + ∑ i : Fin 6, X i * Y i =
      (∑ i : Fin 6, X i) * (∑ j : Fin 6, Y j) := fun X Y => by
    rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hsingle : X i * Y i = ∑ j : Fin 6, (if i = j then 1 else 0) * (X i * Y j) := by
      rw [Finset.sum_eq_single i (fun j _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ i) h)]; simp
    rw [hsingle, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : i = j <;> simp [h]
  have hpair6 : ∀ X : Fin 6 → ℕ,
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => i < j), X i * X j =
        X 0 * (X 1 + X 2 + (X 3 + (X 4 + X 5))) +
        (X 1 * (X 2 + X 3 + (X 4 + X 5)) +
        (X 2 * (X 3 + (X 4 + X 5)) +
        (X 3 * (X 4 + X 5) + X 4 * X 5))) := fun X => by
    simp only [Finset.sum_filter, h6]
    have hlt : ∀ a b : Fin 6, (if a < b then X a * X b else 0) = if decide (a < b) then X a * X b else 0 := fun _ _ => by simp
    simp only [hlt]
    norm_num [decide_eq_true_iff]
    ring
  have hA0 : A 0 = v 0 := rfl; have hA1 : A 1 = v 1 := rfl; have hA2 : A 2 = v 2 := rfl
  have hA3 : A 3 = v 3 := rfl; have hA4 : A 4 = v 4 := rfl; have hA5 : A 5 = v 5 := rfl
  have hB0 : B 0 = v 6 := rfl; have hB1 : B 1 = v 7 := rfl; have hB2 : B 2 = v 8 := rfl
  have hB3 : B 3 = v 9 := rfl; have hB4 : B 4 = v 10 := rfl; have hB5 : B 5 = v 11 := rfl
  have h1 : (eg12Quad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).1 =
      ∑ i : Fin 12, ∑ j : Fin 12, eg12ExpB i.val j.val * (v i * v j) := by
    rw [sum_fin12_split]
    simp_rw [sum_fin12_split, hB_aa, hB_bb, hB_ab, hB_ba, Finset.sum_add_distrib, hsum_diag]
    have hoffAB : ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 0 else 1) * (A i * B j) =
        (∑ i : Fin 6, A i) * (∑ j : Fin 6, B j) - ∑ i : Fin 6, A i * B i :=
      (Nat.sub_eq_of_eq_add (hsum_off A B).symm).symm
    have hoffBA : ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 0 else 1) * (B i * A j) =
        (∑ i : Fin 6, A i) * (∑ j : Fin 6, B j) - ∑ i : Fin 6, A i * B i := by
      have hcomm : ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 0 else 1) * (B i * A j) =
          ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 0 else 1) * (A i * B j) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        by_cases h : i = j <;> simp [h, Ne.symm, mul_comm]
      rw [hcomm, hoffAB]
    change _ = (∑ i : Fin 6, A i * A i) + (∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 0 else 1) * (A i * B j)) +
               ((∑ i : Fin 6, ∑ j : Fin 6, (if i = j then 0 else 1) * (B i * A j)) + ∑ i : Fin 6, B i * B i)
    rw [hoffAB, hoffBA]
    unfold eg12Quad
    simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, h6,
      hA0, hA1, hA2, hA3, hA4, hA5, hB0, hB1, hB2, hB3, hB4, hB5]
    have hsA : v 0 + v 1 + (v 2 + v 3) + (v 4 + v 5) = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 := by ring
    have hsB : v 6 + v 7 + (v 8 + v 9) + (v 10 + v 11) = v 6 + v 7 + v 8 + v 9 + v 10 + v 11 := by ring
    have hab : v 0 * v 6 + v 1 * v 7 + (v 2 * v 8 + v 3 * v 9 + (v 4 * v 10 + v 5 * v 11)) =
        v 0 * v 6 + v 1 * v 7 + v 2 * v 8 + v 3 * v 9 + v 4 * v 10 + v 5 * v 11 := by ring
    rw [hsA, hsB, hab]; ring
  have h2 : (eg12Quad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).2 =
      ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j), eg12ExpR i.val j.val * (v i * v j) := by
    simp_rw [Finset.sum_filter]
    rw [sum_fin12_split]
    simp_rw [sum_fin12_split, hR_aa, hR_bb, hR_ab, hR_ba, Finset.sum_add_distrib]
    have hAA : ∑ i : Fin 6, ∑ j : Fin 6,
        (if (⟨i.val, by omega⟩ : Fin 12) < ⟨j.val, by omega⟩ then (if i = j then 0 else 1) * (A i * A j) else 0) =
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => i < j), A i * A j := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      by_cases hlt : i < j
      · have hlt' : (⟨i.val, by omega⟩ : Fin 12) < ⟨j.val, by omega⟩ := hlt
        simp only [hlt, hlt', ne_of_lt hlt, ite_true, ite_false, one_mul]
      · have hlt' : ¬ ((⟨i.val, by omega⟩ : Fin 12) < ⟨j.val, by omega⟩) := hlt
        simp only [hlt, hlt', ite_false]
    have hBB : ∑ i : Fin 6, ∑ j : Fin 6,
        (if (⟨i.val + 6, by omega⟩ : Fin 12) < ⟨j.val + 6, by omega⟩ then (if i = j then 0 else 1) * (B i * B j) else 0) =
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => i < j), B i * B j := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      by_cases hlt : i < j
      · have hlt' : (⟨i.val + 6, by omega⟩ : Fin 12) < ⟨j.val + 6, by omega⟩ := by
          rw [Fin.lt_def] at hlt ⊢; dsimp only; omega
        simp only [hlt, hlt', ne_of_lt hlt, ite_true, ite_false, one_mul]
      · have hlt' : ¬ ((⟨i.val + 6, by omega⟩ : Fin 12) < ⟨j.val + 6, by omega⟩) := by
          rw [Fin.lt_def] at hlt ⊢; dsimp only; omega
        simp only [hlt, hlt', ite_false]
    have hAB : ∑ i : Fin 6, ∑ j : Fin 6,
        (if (⟨i.val, by omega⟩ : Fin 12) < ⟨j.val + 6, by omega⟩ then (if i = j then 1 else 0) * (A i * B j) else 0) =
        ∑ i : Fin 6, A i * B i := by
      have ht : ∀ i j : Fin 6, (⟨i.val, by omega⟩ : Fin 12) < ⟨j.val + 6, by omega⟩ := fun i _ => by
        rw [Fin.lt_def]; dsimp only; have := i.isLt; omega
      simp_rw [ht, ite_true, hsum_diag]
    have hBA : ∑ i : Fin 6, ∑ j : Fin 6,
        (if (⟨i.val + 6, by omega⟩ : Fin 12) < ⟨j.val, by omega⟩ then (if i = j then 1 else 0) * (B i * A j) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      have hf : ¬ ((⟨i.val + 6, by omega⟩ : Fin 12) < ⟨j.val, by omega⟩) := by
        rw [Fin.lt_def]; dsimp only; have := j.isLt; omega
      simp only [hf, ite_false]
    change _ = (∑ i : Fin 6, ∑ j : Fin 6, if (⟨i.val, by omega⟩ : Fin 12) < ⟨j.val, by omega⟩ then (if i = j then 0 else 1) * (A i * A j) else 0) +
               (∑ i : Fin 6, ∑ j : Fin 6, if (⟨i.val, by omega⟩ : Fin 12) < ⟨j.val + 6, by omega⟩ then (if i = j then 1 else 0) * (A i * B j) else 0) +
               ((∑ i : Fin 6, ∑ j : Fin 6, if (⟨i.val + 6, by omega⟩ : Fin 12) < ⟨j.val, by omega⟩ then (if i = j then 1 else 0) * (B i * A j) else 0) +
                (∑ i : Fin 6, ∑ j : Fin 6, if (⟨i.val + 6, by omega⟩ : Fin 12) < ⟨j.val + 6, by omega⟩ then (if i = j then 0 else 1) * (B i * B j) else 0))
    rw [hAA, hAB, hBA, hBB, hpair6 A, hpair6 B, h6]
    unfold eg12Quad
    simp only [nat_add_eq, nat_mul_eq, hA0, hA1, hA2, hA3, hA4, hA5, hB0, hB1, hB2, hB3, hB4, hB5]; ring
  have h3 : 2 * (eg12Quad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).2 =
      ∑ i : Fin 12, ∑ j : Fin 12, eg12ExpR i.val j.val * (v i * v j) := by
    rw [h2, ← sum_fin12_irrefl_symm (fun i j => eg12ExpR i.val j.val * (v i * v j))]
    · intro i j
      have hsymB : eg12ExpB i.val j.val = eg12ExpB j.val i.val := by
        unfold eg12ExpB; by_cases h : i.val = j.val
        · rw [h]
        · simp only [h, Ne.symm h, ite_false]; split_ifs <;> omega
      have hsymR : eg12ExpR i.val j.val = eg12ExpR j.val i.val := by
        unfold eg12ExpR; rw [hsymB]; by_cases h : i.val = j.val <;> simp [h, Ne.symm]
      rw [hsymR]; ring
    · intro i; simp [eg12ExpR]
  exact ⟨h1, h2, h3⟩

private lemma dot12_spec (v : Fin 12 → ℕ) (xs : List ℕ) (hlen : xs.length = 12) :
    dot12 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) xs =
      ∑ i : Fin 12, v i * xs[i.val]! := by
  rcases xs with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9, _ | ⟨m10, _ | ⟨m11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at hlen; omega)
  rw [sum_fin12_split]; simp [Fin.sum_univ_six, dot12]; ring

private lemma dot12Add_spec (v : Fin 12 → ℕ) (xs ys : List ℕ) (hx : xs.length = 12) (hy : ys.length = 12) :
    dot12Add (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) xs ys =
      ∑ i : Fin 12, v i * (xs[i.val]! + ys[i.val]!) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at hx; omega)
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | ⟨y8, _ | ⟨y9, _ | ⟨y10, _ | ⟨y11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at hy; omega)
  rw [sum_fin12_split]; simp [Fin.sum_univ_six, dot12Add]; ring

private lemma transpose12_spec :
    ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : List ℕ),
      l1.length = l0.length → l2.length = l0.length → l3.length = l0.length →
      l4.length = l0.length → l5.length = l0.length → l6.length = l0.length →
      l7.length = l0.length → l8.length = l0.length → l9.length = l0.length →
      l10.length = l0.length → l11.length = l0.length →
      (transpose12 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11).length = l0.length ∧
      ∀ s < l0.length,
        (transpose12 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11)[s]! =
          [l0[s]!, l1[s]!, l2[s]!, l3[s]!, l4[s]!, l5[s]!, l6[s]!, l7[s]!, l8[s]!, l9[s]!, l10[s]!, l11[s]!] := by
  intro l0; induction l0 with
  | nil =>
    intro l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 _ _ _ _ _ _ _ _ _ _ _
    exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons x0 r0 ih =>
    intro l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    rcases l1 with _ | ⟨x1, r1⟩; · simp at h1
    rcases l2 with _ | ⟨x2, r2⟩; · simp at h2
    rcases l3 with _ | ⟨x3, r3⟩; · simp at h3
    rcases l4 with _ | ⟨x4, r4⟩; · simp at h4
    rcases l5 with _ | ⟨x5, r5⟩; · simp at h5
    rcases l6 with _ | ⟨x6, r6⟩; · simp at h6
    rcases l7 with _ | ⟨x7, r7⟩; · simp at h7
    rcases l8 with _ | ⟨x8, r8⟩; · simp at h8
    rcases l9 with _ | ⟨x9, r9⟩; · simp at h9
    rcases l10 with _ | ⟨x10, r10⟩; · simp at h10
    rcases l11 with _ | ⟨x11, r11⟩; · simp at h11
    have ih' := ih r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
      (by simpa using h5) (by simpa using h6) (by simpa using h7) (by simpa using h8)
      (by simpa using h9) (by simpa using h10) (by simpa using h11)
    unfold transpose12
    simp only [uncons0, List.length_cons, ih'.1]
    refine ⟨trivial, fun s hs => ?_⟩
    cases s with
    | zero => rfl
    | succ s' => exact ih'.2 s' (Nat.lt_of_succ_lt_succ hs)

private lemma zip2M_spec :
    ∀ (ws : List ℕ) (rs : List (List ℕ)), ws.length = rs.length →
      (zip2M ws rs).length = ws.length ∧
      ∀ i < ws.length, (zip2M ws rs)[i]! = (ws[i]!, rs[i]!)
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | w :: ws, r :: rs, h => by
    have ih := zip2M_spec ws rs (by simpa using h)
    refine ⟨by simp [zip2M, ih.1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => simpa [zip2M] using ih.2 i' (by simp at hi; omega)
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private lemma split5M2_40 (xs : List (ℕ × List ℕ)) (hlen : xs.length = 40) :
    ∃ t0 t1 t2 t3 t4 t5 t6 t7 : List (ℕ × List ℕ),
      split5M2 xs = [t0, t1, t2, t3, t4, t5, t6, t7] ∧
      t0 = [xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!] ∧
      t1 = [xs[5]!, xs[6]!, xs[7]!, xs[8]!, xs[9]!] ∧
      t2 = [xs[10]!, xs[11]!, xs[12]!, xs[13]!, xs[14]!] ∧
      t3 = [xs[15]!, xs[16]!, xs[17]!, xs[18]!, xs[19]!] ∧
      t4 = [xs[20]!, xs[21]!, xs[22]!, xs[23]!, xs[24]!] ∧
      t5 = [xs[25]!, xs[26]!, xs[27]!, xs[28]!, xs[29]!] ∧
      t6 = [xs[30]!, xs[31]!, xs[32]!, xs[33]!, xs[34]!] ∧
      t7 = [xs[35]!, xs[36]!, xs[37]!, xs[38]!, xs[39]!] := by
  have h5 : ∀ (k : ℕ) (ys : List (ℕ × List ℕ)), ys.length = 5 * k →
      (split5M2 ys).length = k ∧
      ∀ i < k, (split5M2 ys)[i]! = [ys[5 * i]!, ys[5 * i + 1]!, ys[5 * i + 2]!, ys[5 * i + 3]!, ys[5 * i + 4]!] := by
    intro k; induction k with
    | zero =>
      intro ys hy
      have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro ys hy
      rcases ys with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩ <;>
        try (simp only [List.length_nil, List.length_cons] at hy; omega)
      have ih' := ih rest (by simp at hy; omega)
      refine ⟨by simp [split5M2, ih'.1], fun i hi => ?_⟩
      cases i with
      | zero => simp [split5M2]
      | succ i' =>
        simp only [split5M2, List.getElem!_cons_succ, ih'.2 i' (Nat.lt_of_succ_lt_succ hi)]
        simp [show 5 * (i' + 1) = 5 * i' + 5 by omega]
  have h := h5 8 xs hlen
  rcases hsp : split5M2 xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hsp] at h; simp only [List.length_nil, List.length_cons] at h; omega)
  refine ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hsp] using h.2 0 (by omega)
  · simpa [hsp] using h.2 1 (by omega)
  · simpa [hsp] using h.2 2 (by omega)
  · simpa [hsp] using h.2 3 (by omega)
  · simpa [hsp] using h.2 4 (by omega)
  · simpa [hsp] using h.2 5 (by omega)
  · simpa [hsp] using h.2 6 (by omega)
  · simpa [hsp] using h.2 7 (by omega)

private def eg12T1 (mkB : List ℕ) (w f : ℕ) (v : Fin 12 → ℕ) : ℕ :=
  w * f * dot12 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) mkB
private def eg12T2 (w f : ℕ) (v : Fin 12 → ℕ) : ℕ :=
  w * f * (eg12Quad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).1
private def eg12T3 (mkR : List ℕ) (w f : ℕ) (v : Fin 12 → ℕ) : ℕ :=
  w * f * dot12 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) mkR
private def eg12T4 (p0R qR : List ℕ) (w f : ℕ) (v : Fin 12 → ℕ) : ℕ :=
  w * f * dot12Add (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) p0R qR
private def eg12T5 (w f : ℕ) (v : Fin 12 → ℕ) : ℕ :=
  w * f * (2 * (eg12Quad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).2)
private def eg12T6 (hasC4 : Bool) (w : ℕ) (v : Fin 12 → ℕ) : ℕ :=
  if hasC4 then w * (eg12Quad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)).2 else 0

private lemma eg12SlotC_spec {α : Type} (hasC4 : Bool) (mkB mkR p0R_s : List ℕ) (u : ℕ)
    (tup : ℕ × List ℕ) (X : Fin 12 → ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let w := tup.1; let qR := tup.2
    let f := spLookup spF u; let v : Fin 12 → ℕ := fun i => X i % B71
    eg12SlotC hasC4 mkB mkR p0R_s u tup
      (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) (X 8) (X 9) (X 10) (X 11) spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + eg12T1 mkB w f v) (a2 + eg12T2 w f v) (a3 + eg12T3 mkR w f v)
        (a4 + eg12T4 p0R_s qR w f v) (a5 + eg12T5 w f v) (a6 + eg12T6 hasC4 w v) (dropLt (u + 1) spF) := by
  rcases tup with ⟨w, qR⟩
  have hst := spStep_eq_dropLt u spF hv
  unfold eg12SlotC
  rcases hsp : spStep u spF with ⟨f02, sp'⟩
  rw [hsp] at hst; rcases hst with ⟨rfl, rfl⟩
  dsimp only
  by_cases hf0 : spLookup spF u = 0
  · rw [hf0, (nat_beq_iff 0 0).mpr rfl]
    cases hasC4 <;> simp [eg12T1, eg12T2, eg12T3, eg12T4, eg12T5, eg12T6, forceNat_eq, and_M71_eq]
  · have hbf : Nat.beq (spLookup spF u) 0 = false := nat_beq_false_of_ne hf0
    rw [hbf]
    cases hasC4 <;> simp [eg12T1, eg12T2, eg12T3, eg12T4, eg12T5, eg12T6, forceNat_eq, and_M71_eq]

private lemma eg12_2C_spec {α : Type} (hasC4 : Bool) (mkB mkR p0R_s : List ℕ) (u : ℕ)
    (t0 t1 : ℕ × List ℕ) (X : Fin 12 → ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let ts := [t0, t1]
    let f (j : ℕ) := spLookup spF (u + j)
    let v (j : ℕ) (i : Fin 12) := (X i / S40_71 ^ j) % B71
    eg12_2C hasC4 mkB mkR p0R_s u t0 t1
      (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) (X 8) (X 9) (X 10) (X 11) spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 2, eg12T1 mkB (ts[j]!).1 (f j) (v j))
        (a2 + ∑ j ∈ Finset.range 2, eg12T2 (ts[j]!).1 (f j) (v j))
        (a3 + ∑ j ∈ Finset.range 2, eg12T3 mkR (ts[j]!).1 (f j) (v j))
        (a4 + ∑ j ∈ Finset.range 2, eg12T4 p0R_s (ts[j]!).2 (ts[j]!).1 (f j) (v j))
        (a5 + ∑ j ∈ Finset.range 2, eg12T5 (ts[j]!).1 (f j) (v j))
        (a6 + ∑ j ∈ Finset.range 2, eg12T6 hasC4 (ts[j]!).1 (v j))
        (dropLt (u + 2) spF) := by
  unfold eg12_2C
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 2) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 2) spF hv hskip.2
    rw [hsp.1, hskip.1]
    simp [Finset.sum_range_succ, eg12T1, eg12T2, eg12T3, eg12T4, eg12T5, eg12T6,
          hsp.2 u (by omega), hsp.2 (u + 1) (by omega)]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 2) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf, shr_2840_eq, nat_add_eq]
    have hd1 := dropLt_valid u (u + 1) spF (by omega) hv
    rw [eg12SlotC_spec hasC4 mkB mkR p0R_s u t0 X spF hv,
        eg12SlotC_spec hasC4 mkB mkR p0R_s (u + 1) t1 (fun i => X i / S40_71) _ hd1.1,
        hd1.2 (u + 1) le_rfl, dropLt_trans (u + 1) (u + 2) spF (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, pow_one,
      Nat.div_one, List.getElem!_cons_zero, List.getElem!_cons_succ]
    congr 1 <;> ring

private lemma eg12_5C_spec {α : Type} (hasC4 : Bool) (mkB mkR p0R_s : List ℕ) (u : ℕ)
    (ts : List (ℕ × List ℕ)) (hlen : ts.length = 5) (X : Fin 12 → ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let f (j : ℕ) := spLookup spF (u + j)
    let v (j : ℕ) (i : Fin 12) := (X i / S40_71 ^ j) % B71
    eg12_5C hasC4 mkB mkR p0R_s u ts
      (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) (X 8) (X 9) (X 10) (X 11) spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 5, eg12T1 mkB (ts[j]!).1 (f j) (v j))
        (a2 + ∑ j ∈ Finset.range 5, eg12T2 (ts[j]!).1 (f j) (v j))
        (a3 + ∑ j ∈ Finset.range 5, eg12T3 mkR (ts[j]!).1 (f j) (v j))
        (a4 + ∑ j ∈ Finset.range 5, eg12T4 p0R_s (ts[j]!).2 (ts[j]!).1 (f j) (v j))
        (a5 + ∑ j ∈ Finset.range 5, eg12T5 (ts[j]!).1 (f j) (v j))
        (a6 + ∑ j ∈ Finset.range 5, eg12T6 hasC4 (ts[j]!).1 (v j))
        (dropLt (u + 5) spF) := by
  unfold eg12_5C; dsimp only
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 5) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 5) spF hv hskip.2
    rw [hsp.1, hskip.1]
    have hz : ∀ j ∈ Finset.range 5, spLookup spF (u + j) = 0 := fun j hj =>
      hsp.2 (u + j) (by have := Finset.mem_range.mp hj; omega)
    have hs1 : ∑ j ∈ Finset.range 5, eg12T1 mkB (ts[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T1, hz j hj]
    have hs2 : ∑ j ∈ Finset.range 5, eg12T2 (ts[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T2, hz j hj]
    have hs3 : ∑ j ∈ Finset.range 5, eg12T3 mkR (ts[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T3, hz j hj]
    have hs4 : ∑ j ∈ Finset.range 5, eg12T4 p0R_s (ts[j]!).2 (ts[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T4, hz j hj]
    have hs5 : ∑ j ∈ Finset.range 5, eg12T5 (ts[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T5, hz j hj]
    have hs6 : ∑ j ∈ Finset.range 5, eg12T6 false (ts[j]!).1 (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j _ => rfl
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; simp only [add_zero]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 5) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf]
    rcases ts with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩ <;>
      try (simp only [List.length_nil, List.length_cons] at hlen; omega)
    dsimp only
    simp only [shr_5680_eq, shr_8520_eq, land_M80_71_eq, land_M120_71_eq, nat_add_eq]
    have hd2 := dropLt_valid u (u + 2) spF (by omega) hv
    have hd3 := dropLt_valid u (u + 3) spF (by omega) hv
    rw [eg12_2C_spec hasC4 mkB mkR p0R_s u t0 t1 (fun i => (X i % S120_71) % S80_71_s) spF hv,
        eg12SlotC_spec hasC4 mkB mkR p0R_s (u + 2) t2 (fun i => (X i % S120_71) / S80_71_s) _ hd2.1,
        dropLt_trans (u + 2) (u + 3) spF (by omega),
        eg12_2C_spec hasC4 mkB mkR p0R_s (u + 3) t3 t4 (fun i => X i / S120_71) _ hd3.1,
        dropLt_trans (u + 3) (u + 5) spF (by omega)]
    have hm0 : (fun i : Fin 12 => ((X i % S120_71) % S80_71_s) % B71) = (fun i => X i % B71) := by
      funext i; rw [S120_71_eq, S80_71_s_eq]
      calc ((X i % S40_71 ^ 3) % S40_71 ^ 2) % B71
          = (X i % S40_71 ^ 3) % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := X i % S40_71 ^ 3) (a := 2) (u := 0) (by omega)
        _ = X i % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := X i) (a := 3) (u := 0) (by omega)
    have hm1 : (fun i : Fin 12 => (((X i % S120_71) % S80_71_s) / S40_71) % B71) = (fun i => (X i / S40_71) % B71) := by
      funext i; rw [S120_71_eq, S80_71_s_eq]
      calc (((X i % S40_71 ^ 3) % S40_71 ^ 2) / S40_71) % B71
          = ((X i % S40_71 ^ 3) / S40_71) % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := X i % S40_71 ^ 3) (a := 2) (u := 1) (by omega)
        _ = (X i / S40_71) % B71 := by simpa using slot_mod B71_dvd_S40_71 (X := X i) (a := 3) (u := 1) (by omega)
    have hm2 : (fun i : Fin 12 => ((X i % S120_71) / S80_71_s) % B71) = (fun i => (X i / S40_71 ^ 2) % B71) := by
      funext i; rw [S120_71_eq, S80_71_s_eq]; exact slot_mod B71_dvd_S40_71 (X := X i) (a := 3) (u := 2) (by omega)
    have hm3 : (fun i : Fin 12 => (X i / S120_71) % B71) = (fun i => (X i / S40_71 ^ 3) % B71) := by
      funext i; rw [S120_71_eq]
    have hm4 : (fun i : Fin 12 => ((X i / S120_71) / S40_71) % B71) = (fun i => (X i / S40_71 ^ 4) % B71) := by
      funext i; rw [S120_71_eq]; simpa using slot_div (S := S40_71) (B := B71) (X := X i) (a := 3) (u := 1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, pow_one,
      Nat.div_one, List.getElem!_cons_zero, List.getElem!_cons_succ,
      hm0, hm1, hm2, hm3, hm4,
      hd2.2 (u + 2) le_rfl, hd3.2 (u + 3) le_rfl, hd3.2 (u + 3 + 1) (by omega),
      show u + 3 + 1 = u + 4 by omega]
    congr 1 <;> ring

private lemma eg12_10C_spec {α : Type} (hasC4 : Bool) (mkB mkR p0R_s : List ℕ) (u : ℕ)
    (tA tB : List (ℕ × List ℕ)) (hA : tA.length = 5) (hB : tB.length = 5)
    (X : Fin 12 → ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let ts := tA ++ tB
    let f (j : ℕ) := spLookup spF (u + j)
    let v (j : ℕ) (i : Fin 12) := (X i / S40_71 ^ j) % B71
    eg12_10C hasC4 mkB mkR p0R_s u tA tB
      (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) (X 8) (X 9) (X 10) (X 11) spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 10, eg12T1 mkB (ts[j]!).1 (f j) (v j))
        (a2 + ∑ j ∈ Finset.range 10, eg12T2 (ts[j]!).1 (f j) (v j))
        (a3 + ∑ j ∈ Finset.range 10, eg12T3 mkR (ts[j]!).1 (f j) (v j))
        (a4 + ∑ j ∈ Finset.range 10, eg12T4 p0R_s (ts[j]!).2 (ts[j]!).1 (f j) (v j))
        (a5 + ∑ j ∈ Finset.range 10, eg12T5 (ts[j]!).1 (f j) (v j))
        (a6 + ∑ j ∈ Finset.range 10, eg12T6 hasC4 (ts[j]!).1 (v j))
        (dropLt (u + 10) spF) := by
  unfold eg12_10C; dsimp only
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 10) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 10) spF hv hskip.2
    rw [hsp.1, hskip.1]
    have hz : ∀ j ∈ Finset.range 10, spLookup spF (u + j) = 0 := fun j hj =>
      hsp.2 (u + j) (by have := Finset.mem_range.mp hj; omega)
    have hs1 : ∑ j ∈ Finset.range 10, eg12T1 mkB ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T1, hz j hj]
    have hs2 : ∑ j ∈ Finset.range 10, eg12T2 ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T2, hz j hj]
    have hs3 : ∑ j ∈ Finset.range 10, eg12T3 mkR ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T3, hz j hj]
    have hs4 : ∑ j ∈ Finset.range 10, eg12T4 p0R_s ((tA ++ tB)[j]!).2 ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T4, hz j hj]
    have hs5 : ∑ j ∈ Finset.range 10, eg12T5 ((tA ++ tB)[j]!).1 (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T5, hz j hj]
    have hs6 : ∑ j ∈ Finset.range 10, eg12T6 false ((tA ++ tB)[j]!).1 (fun i => (X i / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j _ => rfl
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; simp only [add_zero]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 10) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf, land_M200_71_eq, shr_14200_eq, nat_add_eq]
    have hd5 := dropLt_valid u (u + 5) spF (by omega) hv
    rw [eg12_5C_spec hasC4 mkB mkR p0R_s u tA hA (fun i => X i % S200_71) spF hv,
        eg12_5C_spec hasC4 mkB mkR p0R_s (u + 5) tB hB (fun i => X i / S200_71) _ hd5.1,
        dropLt_trans (u + 5) (u + 10) spF (by omega)]
    have hsplit : ∀ F : (ℕ × List ℕ) → ℕ → (Fin 12 → ℕ) → ℕ,
        (∑ j ∈ Finset.range 5, F (tA[j]!) (spLookup spF (u + j)) (fun i => ((X i % S200_71) / S40_71 ^ j) % B71)) +
        (∑ j ∈ Finset.range 5, F (tB[j]!) (spLookup (dropLt (u + 5) spF) (u + 5 + j)) (fun i => ((X i / S200_71) / S40_71 ^ j) % B71)) =
        ∑ j ∈ Finset.range 10, F ((tA ++ tB)[j]!) (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) := by
      intro F
      rw [show (10 : ℕ) = 5 + 5 by rfl, Finset.sum_range_add]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hfn : (fun i : Fin 12 => ((X i % S200_71) / S40_71 ^ j) % B71) = (fun i => (X i / S40_71 ^ j) % B71) := by
          funext i; rw [S200_71_eq]; exact slot_mod B71_dvd_S40_71 hj'
        have hget : (tA ++ tB)[j]! = tA[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        rw [hfn, hget]
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hfn : (fun i : Fin 12 => ((X i / S200_71) / S40_71 ^ j) % B71) = (fun i => (X i / S40_71 ^ (5 + j)) % B71) := by
          funext i; rw [S200_71_eq]; exact slot_div
        have hget : (tA ++ tB)[5 + j]! = tB[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show 5 + j - tA.length = j by omega, ← List.getElem!_eq_getElem?_getD]
        rw [hfn, hd5.2 (u + 5 + j) (by omega), show u + 5 + j = u + (5 + j) by omega, hget]
    rw [add_assoc, hsplit (fun t f v => eg12T1 mkB t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T2 t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T3 mkR t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T4 p0R_s t.2 t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T5 t.1 f v),
        add_assoc, hsplit (fun t _ v => eg12T6 hasC4 t.1 v)]

private lemma eg12_20C_spec {α : Type} (hasC4 : Bool) (mkB mkR p0R_s : List ℕ) (u : ℕ)
    (t0 t1 t2 t3 : List (ℕ × List ℕ)) (h0 : t0.length = 5) (h1 : t1.length = 5) (h2 : t2.length = 5) (h3 : t3.length = 5)
    (R C : Fin 12 → ℕ) (spF : List ℕ) (hv : spRowValid u spF = true)
    (a1 a2 a3 a4 a5 a6 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    let ts := (t0 ++ t1) ++ (t2 ++ t3)
    let f (j : ℕ) := spLookup spF (u + j)
    let v (j : ℕ) (i : Fin 12) := (((R i * C i) / S39_71) / S40_71 ^ j) % B71
    eg12_20C hasC4 mkB mkR p0R_s u t0 t1 t2 t3
      (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11)
      (C 0) (C 1) (C 2) (C 3) (C 4) (C 5) (C 6) (C 7) (C 8) (C 9) (C 10) (C 11) spF a1 a2 a3 a4 a5 a6 k =
      k (a1 + ∑ j ∈ Finset.range 20, eg12T1 mkB (ts[j]!).1 (f j) (v j))
        (a2 + ∑ j ∈ Finset.range 20, eg12T2 (ts[j]!).1 (f j) (v j))
        (a3 + ∑ j ∈ Finset.range 20, eg12T3 mkR (ts[j]!).1 (f j) (v j))
        (a4 + ∑ j ∈ Finset.range 20, eg12T4 p0R_s (ts[j]!).2 (ts[j]!).1 (f j) (v j))
        (a5 + ∑ j ∈ Finset.range 20, eg12T5 (ts[j]!).1 (f j) (v j))
        (a6 + ∑ j ∈ Finset.range 20, eg12T6 hasC4 (ts[j]!).1 (v j))
        (dropLt (u + 20) spF) := by
  unfold eg12_20C; dsimp only
  rw [skipEG_eq]
  by_cases hskip : (!hasC4 && spSkipRange (Nat.add u 20) spF) = true
  · simp only [hskip]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hskip
    have hsp := spSkipRange_spec u (u + 20) spF hv hskip.2
    rw [hsp.1, hskip.1]
    have hz : ∀ j ∈ Finset.range 20, spLookup spF (u + j) = 0 := fun j hj =>
      hsp.2 (u + j) (by have := Finset.mem_range.mp hj; omega)
    set ts := (t0 ++ t1) ++ (t2 ++ t3)
    have hs1 : ∑ j ∈ Finset.range 20, eg12T1 mkB (ts[j]!).1 (spLookup spF (u + j)) (fun i => (((R i * C i) / S39_71) / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T1, hz j hj]
    have hs2 : ∑ j ∈ Finset.range 20, eg12T2 (ts[j]!).1 (spLookup spF (u + j)) (fun i => (((R i * C i) / S39_71) / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T2, hz j hj]
    have hs3 : ∑ j ∈ Finset.range 20, eg12T3 mkR (ts[j]!).1 (spLookup spF (u + j)) (fun i => (((R i * C i) / S39_71) / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T3, hz j hj]
    have hs4 : ∑ j ∈ Finset.range 20, eg12T4 p0R_s (ts[j]!).2 (ts[j]!).1 (spLookup spF (u + j)) (fun i => (((R i * C i) / S39_71) / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T4, hz j hj]
    have hs5 : ∑ j ∈ Finset.range 20, eg12T5 (ts[j]!).1 (spLookup spF (u + j)) (fun i => (((R i * C i) / S39_71) / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [eg12T5, hz j hj]
    have hs6 : ∑ j ∈ Finset.range 20, eg12T6 false (ts[j]!).1 (fun i => (((R i * C i) / S39_71) / S40_71 ^ j) % B71) = 0 :=
      Finset.sum_eq_zero fun j _ => rfl
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; simp only [add_zero]
  · have hbf : (!hasC4 && spSkipRange (Nat.add u 20) spF) = false := Bool.eq_false_iff.mpr hskip
    simp only [hbf]
    simp only [forceNat_eq, shr_2769_eq, shr_28400_eq, land_M400_71_eq, nat_mul_eq, nat_add_eq]
    have hd10 := dropLt_valid u (u + 10) spF (by omega) hv
    set X : Fin 12 → ℕ := fun i => (R i * C i) / S39_71
    rw [eg12_10C_spec hasC4 mkB mkR p0R_s u t0 t1 h0 h1 (fun i => X i % S400_71) spF hv,
        eg12_10C_spec hasC4 mkB mkR p0R_s (u + 10) t2 t3 h2 h3 (fun i => X i / S400_71) _ hd10.1,
        dropLt_trans (u + 10) (u + 20) spF (by omega)]
    have hlen01 : (t0 ++ t1).length = 10 := by simp [h0, h1]
    have hsplit : ∀ F : (ℕ × List ℕ) → ℕ → (Fin 12 → ℕ) → ℕ,
        (∑ j ∈ Finset.range 10, F ((t0 ++ t1)[j]!) (spLookup spF (u + j)) (fun i => ((X i % S400_71) / S40_71 ^ j) % B71)) +
        (∑ j ∈ Finset.range 10, F ((t2 ++ t3)[j]!) (spLookup (dropLt (u + 10) spF) (u + 10 + j)) (fun i => ((X i / S400_71) / S40_71 ^ j) % B71)) =
        ∑ j ∈ Finset.range 20, F (((t0 ++ t1) ++ (t2 ++ t3))[j]!) (spLookup spF (u + j)) (fun i => (X i / S40_71 ^ j) % B71) := by
      intro F
      rw [show (20 : ℕ) = 10 + 10 by rfl, Finset.sum_range_add]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hfn : (fun i : Fin 12 => ((X i % S400_71) / S40_71 ^ j) % B71) = (fun i => (X i / S40_71 ^ j) % B71) := by
          funext i; rw [S400_71_eq]; exact slot_mod B71_dvd_S40_71 hj'
        have hget : ((t0 ++ t1) ++ (t2 ++ t3))[j]! = (t0 ++ t1)[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        rw [hfn, hget]
      · apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hfn : (fun i : Fin 12 => ((X i / S400_71) / S40_71 ^ j) % B71) = (fun i => (X i / S40_71 ^ (10 + j)) % B71) := by
          funext i; rw [S400_71_eq]; exact slot_div
        have hget : ((t0 ++ t1) ++ (t2 ++ t3))[10 + j]! = (t2 ++ t3)[j]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show 10 + j - (t0 ++ t1).length = j by omega, ← List.getElem!_eq_getElem?_getD]
        rw [hfn, hd10.2 (u + 10 + j) (by omega), show u + 10 + j = u + (10 + j) by omega, hget]
    rw [add_assoc, hsplit (fun t f v => eg12T1 mkB t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T2 t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T3 mkR t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T4 p0R_s t.2 t.1 f v),
        add_assoc, hsplit (fun t f v => eg12T5 t.1 f v),
        add_assoc, hsplit (fun t _ v => eg12T6 hasC4 t.1 v)]

theorem evalEG12CPS_spec (e : ℕ) (ord : List ℕ) (hmem : (e, ord) ∈ eg12OrderPairs) :
    e < 1248 ∧ evalEG12CPS e ord = eg6Of7 (evalEGEdgeById e) := by
  have hone := checkEG12OrdersList_spec eg12OrderPairs thm_checkEG12Orders (e, ord) hmem
  unfold checkEG12One at hone
  simp only [Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_beq_iff, List.all_eq_true] at hone
  rcases hone with ⟨⟨⟨⟨⟨he, hordlen⟩, hcnlen⟩, hnd_b⟩, hall⟩, hmat⟩
  refine ⟨he, ?_⟩
  have hee := edgeEnds_spec e he
  let a0 : Fin 192 := ⟨(edgeEnds e).1, by omega⟩
  let a2 : Fin 192 := ⟨(edgeEnds e).2, hee.2.1⟩
  have hcn := commonNbs_spec a0 a2
  have hcnF := commonNbsF_eq_commonNbs a0 a2
  rw [show (edgeEnds e).1 = a0.val from rfl, show (edgeEnds e).2 = a2.val from rfl, hcnF] at hcnlen
  have hnd : ord.Nodup := (listNodup_iff ord).mp hnd_b
  have hord_props : ∀ x ∈ ord, x < 192 ∧ isFrac a0.val x = true ∧ isFrac a2.val x = true := by
    intro x hx
    have h := hall x hx
    have hlt : x < 192 := by have := h.1.1; omega
    have hb0 : isFrac a0.val x = true := by
      rw [← isFrac_bit_pow2 a0.val x hlt, nat_beq_iff]; exact h.1.2
    have hb2 : isFrac a2.val x = true := by
      rw [← isFrac_bit_pow2 a2.val x hlt, nat_beq_iff]; exact h.2
    exact ⟨hlt, hb0, hb2⟩
  have hord_iff : ∀ x : Fin 192, x.val ∈ ord ↔ (isFrac a0.val x.val = true ∧ isFrac a2.val x.val = true) := by
    have hsub : ord.toFinset ⊆ (commonNbs a0.val a2.val).toFinset := by
      intro x hx
      have hxm := List.mem_toFinset.mp hx
      have hp := hord_props x hxm
      exact List.mem_toFinset.mpr ((hcn.2.2 ⟨x, hp.1⟩).mpr ⟨hp.2.1, hp.2.2⟩)
    have hcn_nd : (commonNbs a0.val a2.val).Nodup := hcn.1.imp (fun h => Nat.ne_of_lt h)
    have hcard : (commonNbs a0.val a2.val).toFinset.card ≤ ord.toFinset.card := by
      rw [List.toFinset_card_of_nodup hcn_nd, List.toFinset_card_of_nodup hnd, hordlen, hcnlen]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro x
    have h1 : x.val ∈ ord ↔ x.val ∈ ord.toFinset := (List.mem_toFinset).symm
    rw [h1, heq, List.mem_toFinset]
    exact hcn.2.2 x
  rcases hord_eq : ord with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | ⟨n8, _ | ⟨n9, _ | ⟨n10, _ | ⟨n11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hord_eq] at hordlen; simp only [List.length_nil, List.length_cons] at hordlen; omega)
  subst hord_eq
  let ordL : List ℕ := [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
  have hordL_len : ordL.length = 12 := rfl
  have hord_lt : ∀ i : Fin 12, ordL[i.val] < 192 := fun i => (hord_props _ (List.getElem_mem (by simp))).1
  let fOf (i : Fin 12) : Fin 192 := ⟨ordL[i.val], hord_lt i⟩
  have hfOf_inj : Function.Injective fOf := by
    intro i j hij
    have hval : ordL[i.val] = ordL[j.val] := congrArg Fin.val hij
    have h1 := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩) hval
    exact Fin.ext (congrArg Fin.val h1)
  have hfOf_mat : ∀ i j : Fin 12,
      C_blue89a (fOf i) (fOf j) = eg12ExpB i.val j.val ∧ C_redp89a (fOf i) (fOf j) = eg12ExpR i.val j.val := by
    intro i j
    have hm := checkEG12Matrix_spec ordL (fun x hx => (hord_props x hx).1) 0 ordL (fun x hx => (hord_props x hx).1) hmat i.val (by rw [hordL_len]; exact i.isLt) j.val (by rw [hordL_len]; exact j.isLt)
    simpa [C_blue89a, C_redp89a, fOf] using hm
  have hsum12 : ∀ F : Fin 192 → ℕ,
      (∀ a1 : Fin 192, (isFrac a0.val a1.val = false ∨ isFrac a2.val a1.val = false) → F a1 = 0) →
      ∑ i : Fin 12, F (fOf i) = ∑ a1 : Fin 192, F a1 := by
    intro F hz
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fOf))]
    · exact (Finset.sum_image (fun i _ j _ h => hfOf_inj h)).symm
    · intro a1 _ ha1
      apply hz a1
      cases hfa : isFrac a0.val a1.val
      · exact Or.inl rfl
      · cases hfc : isFrac a2.val a1.val
        · exact Or.inr rfl
        · exfalso
          have hmem1 := (hord_iff a1).mpr ⟨hfa, hfc⟩
          rcases List.getElem_of_mem hmem1 with ⟨k, hk, hkeq⟩
          have hk12 : k < 12 := by simpa [ordL] using hk
          exact ha1 (Finset.mem_image.mpr ⟨⟨k, hk12⟩, Finset.mem_univ _, Fin.ext hkeq⟩)
  have hfOf_fr : ∀ i : Fin 12, isFrac a0.val (fOf i).val = true ∧ isFrac (fOf i).val a2.val = true := fun i => by
    have hp := hord_props ordL[i.val] (List.getElem_mem (l := ordL) (n := i.val) (by rw [hordL_len]; exact i.isLt))
    refine ⟨hp.2.1, ?_⟩
    rw [(macro_graph_props (fOf i).val a2.val (fOf i).isLt a2.isLt).2.1]; exact hp.2.2
  have hsp_cert := certBlockFull_spec _ _ (W_q_spec a0.val a0.isLt).1 (W_q_spec a2.val a2.isLt).1 _ _ _ _ _ _ _ (all_blocks_certified e he)
  have hF02 : ∀ s u : Fin 40, spLookup ((spBlock e)[s.val]!) u.val = Fb89a a0 a2 s u := fun s u => by
    simp only [Fb89a, a0, a2, hee.2.2.1, hee.1, hee.2.2.2.1, ite_true]
  have hB71cap : 40 * (D_DEN * (100000 * D_DEN)) < B71 := by decide
  have hk_slot : ∀ (i : Fin 12) (s u : Fin 40),
      (((pADir a0.val (fOf i).val)[s.val]! *
        (if u.val < 20 then (group20_40 (pCDir (fOf i).val a2.val)).1 else (group20_40 (pCDir (fOf i).val a2.val)).2)) /
        S39_71 / S40_71 ^ (if u.val < 20 then u.val else u.val - 20)) % B71 =
      bMatSum w89a Fb89a a0 (fOf i) a2 s u := by
    intro i s u
    have hdA := directed_tables_spec a0 (fOf i) (hfOf_fr i).1
    have hdC := directed_tables_spec (fOf i) a2 (hfOf_fr i).2
    let Ci (v t : ℕ) : ℕ := if hv : v < 40 then if ht : t < 40 then w89a (fOf i) ⟨t, ht⟩ * Fb89a (fOf i) a2 ⟨t, ht⟩ ⟨v, hv⟩ else 0 else 0
    have hgi := group20_40_spec Ci (pCDir (fOf i).val a2.val) hdC.2.1 (fun v hv => by simpa [Ci, hv] using hdC.2.2.2.2.1 v hv)
    have hba : ∀ t < 40, (if ht : t < 40 then Fb89a a0 (fOf i) s ⟨t, ht⟩ else 0) ≤ D_DEN := fun t ht => by
      simp only [ht, dite_true]; exact Fb89a_le_D _ _ _ _
    by_cases hu20 : u.val < 20
    · simp only [hu20, ite_true, hdA.2.2.2.1 s.val s.isLt, hgi.1, S39_71_eq, S40_71_eq]
      rw [kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71cap _ _ hba
            (fun v hv t ht => by simp only [Ci, show v < 40 by omega, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec (fOf i).val (fOf i).isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
            u.val hu20]
      unfold bMatSum
      have hsum_t : (∑ t : Fin 40, w89a (fOf i) t * Fb89a a0 (fOf i) s t * Fb89a (fOf i) a2 t u) =
          ∑ t ∈ Finset.range 40, if ht : t < 40 then w89a (fOf i) ⟨t, ht⟩ * Fb89a a0 (fOf i) s ⟨t, ht⟩ * Fb89a (fOf i) a2 ⟨t, ht⟩ u else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun t _ => by simp [t.isLt]
      rw [hsum_t]
      apply Finset.sum_congr rfl; intro t ht; have ht' := Finset.mem_range.mp ht
      simp only [Ci, ht', u.isLt, dite_true, Fin.eta]; ring
    · simp only [hu20, ite_false, hdA.2.2.2.1 s.val s.isLt, hgi.2, S39_71_eq, S40_71_eq]
      rw [kronecker_dense_pack_exact B71 40 20 D_DEN (100000 * D_DEN) (by omega) hB71cap _ _ hba
            (fun v hv t ht => by simp only [Ci, show 20 + v < 40 by omega, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec (fOf i).val (fOf i).isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
            (u.val - 20) (by have := u.isLt; omega)]
      unfold bMatSum
      have hsum_t : (∑ t : Fin 40, w89a (fOf i) t * Fb89a a0 (fOf i) s t * Fb89a (fOf i) a2 t u) =
          ∑ t ∈ Finset.range 40, if ht : t < 40 then w89a (fOf i) ⟨t, ht⟩ * Fb89a a0 (fOf i) s ⟨t, ht⟩ * Fb89a (fOf i) a2 ⟨t, ht⟩ u else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun t _ => by simp [t.isLt]
      rw [hsum_t]
      apply Finset.sum_congr rfl; intro t ht; have ht' := Finset.mem_range.mp ht
      have hu40 := u.isLt
      have heq_u : (⟨20 + (u.val - 20), by omega⟩ : Fin 40) = u := Fin.ext (show 20 + (u.val - 20) = u.val by omega)
      simp only [Ci, ht', show 20 + (u.val - 20) < 40 by omega, dite_true, heq_u]; ring
  unfold evalEG12CPS
  have hhasC4 : Nat.beq (Nat.mod (Nat.div (coverRedp_row a0.val) (pow2_192 a2.val)) 2) 1 = inCoverRedp a0.val a2.val :=
    coverRow_bit_pow2 true a0.val a2.val a2.isLt
  simp only [show (edgeEnds e).1 = a0.val from rfl, show (edgeEnds e).2 = a2.val from rfl,
    hhasC4, forceNatList_eq, forceVecList_eq, forcePair_eq]
  have hpAlen : ∀ i : Fin 12, (pADir a0.val (fOf i).val).length = 40 := fun i => (directed_tables_spec a0 (fOf i) (hfOf_fr i).1).1
  have hp0len : ∀ i : Fin 12, (pawVecR a0.val a2.val (fOf i).val).length = 40 := fun i => by
    rw [pawVecR_eq_pawVec a0 a2 (fOf i)]; exact (pawVec_spec true a0 a2 (fOf i)).1
  have hp2len : ∀ i : Fin 12, (pawVecR a2.val a0.val (fOf i).val).length = 40 := fun i => by
    rw [pawVecR_eq_pawVec a2 a0 (fOf i)]; exact (pawVec_spec true a2 a0 (fOf i)).1
  have htA := transpose12_spec (pADir a0.val n0) (pADir a0.val n1) (pADir a0.val n2) (pADir a0.val n3)
    (pADir a0.val n4) (pADir a0.val n5) (pADir a0.val n6) (pADir a0.val n7) (pADir a0.val n8) (pADir a0.val n9) (pADir a0.val n10) (pADir a0.val n11)
    ((hpAlen 1).trans (hpAlen 0).symm) ((hpAlen 2).trans (hpAlen 0).symm) ((hpAlen 3).trans (hpAlen 0).symm) ((hpAlen 4).trans (hpAlen 0).symm)
    ((hpAlen 5).trans (hpAlen 0).symm) ((hpAlen 6).trans (hpAlen 0).symm) ((hpAlen 7).trans (hpAlen 0).symm) ((hpAlen 8).trans (hpAlen 0).symm)
    ((hpAlen 9).trans (hpAlen 0).symm) ((hpAlen 10).trans (hpAlen 0).symm) ((hpAlen 11).trans (hpAlen 0).symm)
  have ht0 := transpose12_spec (pawVecR a0.val a2.val n0) (pawVecR a0.val a2.val n1) (pawVecR a0.val a2.val n2) (pawVecR a0.val a2.val n3)
    (pawVecR a0.val a2.val n4) (pawVecR a0.val a2.val n5) (pawVecR a0.val a2.val n6) (pawVecR a0.val a2.val n7)
    (pawVecR a0.val a2.val n8) (pawVecR a0.val a2.val n9) (pawVecR a0.val a2.val n10) (pawVecR a0.val a2.val n11)
    ((hp0len 1).trans (hp0len 0).symm) ((hp0len 2).trans (hp0len 0).symm) ((hp0len 3).trans (hp0len 0).symm) ((hp0len 4).trans (hp0len 0).symm)
    ((hp0len 5).trans (hp0len 0).symm) ((hp0len 6).trans (hp0len 0).symm) ((hp0len 7).trans (hp0len 0).symm) ((hp0len 8).trans (hp0len 0).symm)
    ((hp0len 9).trans (hp0len 0).symm) ((hp0len 10).trans (hp0len 0).symm) ((hp0len 11).trans (hp0len 0).symm)
  have ht2 := transpose12_spec (pawVecR a2.val a0.val n0) (pawVecR a2.val a0.val n1) (pawVecR a2.val a0.val n2) (pawVecR a2.val a0.val n3)
    (pawVecR a2.val a0.val n4) (pawVecR a2.val a0.val n5) (pawVecR a2.val a0.val n6) (pawVecR a2.val a0.val n7)
    (pawVecR a2.val a0.val n8) (pawVecR a2.val a0.val n9) (pawVecR a2.val a0.val n10) (pawVecR a2.val a0.val n11)
    ((hp2len 1).trans (hp2len 0).symm) ((hp2len 2).trans (hp2len 0).symm) ((hp2len 3).trans (hp2len 0).symm) ((hp2len 4).trans (hp2len 0).symm)
    ((hp2len 5).trans (hp2len 0).symm) ((hp2len 6).trans (hp2len 0).symm) ((hp2len 7).trans (hp2len 0).symm) ((hp2len 8).trans (hp2len 0).symm)
    ((hp2len 9).trans (hp2len 0).symm) ((hp2len 10).trans (hp2len 0).symm) ((hp2len 11).trans (hp2len 0).symm)
  set pAT := transpose12 (pADir a0.val n0) (pADir a0.val n1) (pADir a0.val n2) (pADir a0.val n3)
    (pADir a0.val n4) (pADir a0.val n5) (pADir a0.val n6) (pADir a0.val n7) (pADir a0.val n8) (pADir a0.val n9) (pADir a0.val n10) (pADir a0.val n11)
  set p0RT := transpose12 (pawVecR a0.val a2.val n0) (pawVecR a0.val a2.val n1) (pawVecR a0.val a2.val n2) (pawVecR a0.val a2.val n3)
    (pawVecR a0.val a2.val n4) (pawVecR a0.val a2.val n5) (pawVecR a0.val a2.val n6) (pawVecR a0.val a2.val n7)
    (pawVecR a0.val a2.val n8) (pawVecR a0.val a2.val n9) (pawVecR a0.val a2.val n10) (pawVecR a0.val a2.val n11)
  set p2RT := transpose12 (pawVecR a2.val a0.val n0) (pawVecR a2.val a0.val n1) (pawVecR a2.val a0.val n2) (pawVecR a2.val a0.val n3)
    (pawVecR a2.val a0.val n4) (pawVecR a2.val a0.val n5) (pawVecR a2.val a0.val n6) (pawVecR a2.val a0.val n7)
    (pawVecR a2.val a0.val n8) (pawVecR a2.val a0.val n9) (pawVecR a2.val a0.val n10) (pawVecR a2.val a0.val n11)
  have hz2 := zip2M_spec (W_q a2.val) p2RT ((W_q_spec a2.val a2.isLt).1.trans (ht2.1.trans (hp2len 0)).symm)
  rcases split5M2_40 _ (by rw [hz2.1, (W_q_spec a2.val a2.isLt).1]) with
    ⟨t0, t1, t2, t3, t4, t5, t6, t7, hsp5, hts0, hts1, hts2, hts3, hts4, hts5, hts6, hts7⟩
  rw [hsp5]; dsimp only
  set Z := zip2M (W_q a2.val) p2RT
  have htsL : ∀ j < 20, (((t0 ++ t1) ++ (t2 ++ t3))[j]!) = Z[j]! := by
    intro j hj; rw [hts0, hts1, hts2, hts3]
    have : ∀ k : Fin 20, ([Z[0]!, Z[1]!, Z[2]!, Z[3]!, Z[4]!] ++ [Z[5]!, Z[6]!, Z[7]!, Z[8]!, Z[9]!] ++
        ([Z[10]!, Z[11]!, Z[12]!, Z[13]!, Z[14]!] ++ [Z[15]!, Z[16]!, Z[17]!, Z[18]!, Z[19]!]))[k.val]! = Z[k.val]! := by
      intro k; fin_cases k <;> rfl
    exact this ⟨j, hj⟩
  have htsH : ∀ j < 20, (((t4 ++ t5) ++ (t6 ++ t7))[j]!) = Z[20 + j]! := by
    intro j hj; rw [hts4, hts5, hts6, hts7]
    have : ∀ k : Fin 20, ([Z[20]!, Z[21]!, Z[22]!, Z[23]!, Z[24]!] ++ [Z[25]!, Z[26]!, Z[27]!, Z[28]!, Z[29]!] ++
        ([Z[30]!, Z[31]!, Z[32]!, Z[33]!, Z[34]!] ++ [Z[35]!, Z[36]!, Z[37]!, Z[38]!, Z[39]!]))[k.val]! = Z[20 + k.val]! := by
      intro k; fin_cases k <;> rfl
    exact this ⟨j, hj⟩
  set mkB := ordL.map (fun a1 => countCommon3B false a0.val a1 a2.val)
  set mkR := ordL.map (fun a1 => countCommon3B true a0.val a1 a2.val)
  let CA : Fin 12 → ℕ := fun i => (group20_40 (pCDir (fOf i).val a2.val)).1
  let CB : Fin 12 → ℕ := fun i => (group20_40 (pCDir (fOf i).val a2.val)).2
  let Bv (s u : Fin 40) (i : Fin 12) : ℕ := bMatSum w89a Fb89a a0 (fOf i) a2 s u
  let rowT (s : Fin 40) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (∑ u : Fin 40, w89a a0 s * eg12T1 mkB (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u),
     ∑ u : Fin 40, w89a a0 s * eg12T2 (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u),
     ∑ u : Fin 40, w89a a0 s * eg12T3 mkR (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u),
     ∑ u : Fin 40, w89a a0 s * eg12T4 (p0RT[s.val]!) (p2RT[u.val]!) (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u),
     ∑ u : Fin 40, w89a a0 s * eg12T5 (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u),
     ∑ u : Fin 40, w89a a0 s * eg12T6 (inCoverRedp a0.val a2.val) (w89a a2 u) (Bv s u))
  have hrows : ∀ (m off : ℕ) (ws : List ℕ) (lsps lrs lp0R : List (List ℕ)) (k1 k2 k3 k4 k5 k6 : ℕ),
      off + m = 40 → ws.length = m → lsps.length = m → lrs.length = m → lp0R.length = m →
      (∀ j < m, ws[j]! = (W_q a0.val)[off + j]!) →
      (∀ j < m, lsps[j]! = (spBlock e)[off + j]!) →
      (∀ j < m, lrs[j]! = pAT[off + j]!) →
      (∀ j < m, lp0R[j]! = p0RT[off + j]!) →
      eg12RowsCPS (inCoverRedp a0.val a2.val) mkB mkR t0 t1 t2 t3 t4 t5 t6 t7
        (CA 0) (CA 1) (CA 2) (CA 3) (CA 4) (CA 5) (CA 6) (CA 7) (CA 8) (CA 9) (CA 10) (CA 11)
        (CB 0) (CB 1) (CB 2) (CB 3) (CB 4) (CB 5) (CB 6) (CB 7) (CB 8) (CB 9) (CB 10) (CB 11)
        ws lsps lrs lp0R k1 k2 k3 k4 k5 k6 =
      (k1 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).1 else 0,
       k2 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.1 else 0,
       k3 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.1 else 0,
       k4 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.2.1 else 0,
       k5 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.2.2.1 else 0,
       k6 + ∑ j ∈ Finset.range m, if hj : off + j < 40 then (rowT ⟨off + j, hj⟩).2.2.2.2.2 else 0) := by
    intro m; induction m with
    | zero =>
      intro off ws _ _ _ k1 k2 k3 k4 k5 k6 _ hw _ _ _ _ _ _ _
      rcases ws with _ | _
      · simp [eg12RowsCPS]
      · simp at hw
    | succ m ih =>
      intro off ws lsps lrs lp0R k1 k2 k3 k4 k5 k6 hom hw hs hr h0r gw gs gr g0r
      rcases ws with _ | ⟨w, ws'⟩
      · simp at hw
      rcases lsps with _ | ⟨sp, lsps'⟩
      · simp at hs
      rcases lrs with _ | ⟨rs, lrs'⟩
      · simp at hr
      rcases lp0R with _ | ⟨p0R_s, lp0R'⟩
      · simp at h0r
      have hoff : off < 40 := by omega
      let sf : Fin 40 := ⟨off, hoff⟩
      have hw0 : w = (W_q a0.val)[off]! := by simpa using gw 0 (by omega)
      have hsp0 : sp = (spBlock e)[off]! := by simpa using gs 0 (by omega)
      have hrs0 : rs = pAT[off]! := by simpa using gr 0 (by omega)
      have hp00 : p0R_s = p0RT[off]! := by simpa using g0r 0 (by omega)
      have hv0 : spRowValid 0 sp = true := hsp0 ▸ hsp_cert.2.2.2.2.2.2.2.1 off hoff
      have hd20 := dropLt_valid 0 20 sp (by omega) hv0
      let R : Fin 12 → ℕ := fun i => (pADir a0.val (fOf i).val)[off]!
      have hrs_eq : rs = [R 0, R 1, R 2, R 3, R 4, R 5, R 6, R 7, R 8, R 9, R 10, R 11] := by
        rw [hrs0]; exact htA.2 off (by rw [show (pADir a0.val n0).length = 40 from hpAlen 0]; exact hoff)
      unfold eg12RowsCPS
      simp only [unconsL]
      rw [hrs_eq]; dsimp only
      rw [eg12_20C_spec (inCoverRedp a0.val a2.val) mkB mkR p0R_s 0 t0 t1 t2 t3
            (by rw [hts0]; rfl) (by rw [hts1]; rfl) (by rw [hts2]; rfl) (by rw [hts3]; rfl) R CA sp hv0,
          eg12_20C_spec (inCoverRedp a0.val a2.val) mkB mkR p0R_s 20 t4 t5 t6 t7
            (by rw [hts4]; rfl) (by rw [hts5]; rfl) (by rw [hts6]; rfl) (by rw [hts7]; rfl) R CB _ hd20.1]
      simp only [force6_eq, nat_add_eq, nat_mul_eq, zero_add]
      rw [ih (off + 1) ws' lsps' lrs' lp0R' _ _ _ _ _ _ (by omega)
            (by simpa using hw) (by simpa using hs) (by simpa using hr) (by simpa using h0r)
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using gw (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using gs (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using gr (j + 1) (by omega))
            (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using g0r (j + 1) (by omega))]
      have hcomb40 : ∀ (F : ℕ → List ℕ → ℕ → (Fin 12 → ℕ) → ℕ),
          w * ((∑ j ∈ Finset.range 20, F (((t0 ++ t1) ++ (t2 ++ t3))[j]!).1 (((t0 ++ t1) ++ (t2 ++ t3))[j]!).2
                (spLookup sp j) (fun i => (((R i * CA i) / S39_71) / S40_71 ^ j) % B71)) +
               ∑ j ∈ Finset.range 20, F (((t4 ++ t5) ++ (t6 ++ t7))[j]!).1 (((t4 ++ t5) ++ (t6 ++ t7))[j]!).2
                (spLookup (dropLt 20 sp) (20 + j)) (fun i => (((R i * CB i) / S39_71) / S40_71 ^ j) % B71)) =
          ∑ u : Fin 40, w89a a0 sf * F (w89a a2 u) (p2RT[u.val]!) (Fb89a a0 a2 sf u) (Bv sf u) := by
        intro F
        have hsum_u : (∑ u : Fin 40, w89a a0 sf * F (w89a a2 u) (p2RT[u.val]!) (Fb89a a0 a2 sf u) (Bv sf u)) =
            ∑ u ∈ Finset.range 40, if hu : u < 40 then w89a a0 sf *
              F (w89a a2 ⟨u, hu⟩) (p2RT[u]!) (Fb89a a0 a2 sf ⟨u, hu⟩) (Bv sf ⟨u, hu⟩) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun u _ => by simp [u.isLt]
        have h40 : Finset.range 40 = Finset.range (20 + 20) := rfl
        rw [hsum_u, h40, Finset.sum_range_add, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          let uf : Fin 40 := ⟨j, by omega⟩
          have hfn : (fun i : Fin 12 => (((R i * CA i) / S39_71) / S40_71 ^ j) % B71) = Bv sf uf := by
            funext i; have hks := hk_slot i sf uf
            simp only [show uf.val < 20 from hj', ite_true] at hks; exact hks
          have hzj := hz2.2 j (by rw [(W_q_spec a2.val a2.isLt).1]; omega)
          rw [htsL j hj', hzj, hsp0, hF02 sf uf, hfn, hw0]
          simp [uf.isLt, w89a, sf, uf]
        · apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          let uf : Fin 40 := ⟨20 + j, by omega⟩
          have hfn : (fun i : Fin 12 => (((R i * CB i) / S39_71) / S40_71 ^ j) % B71) = Bv sf uf := by
            funext i; have hks := hk_slot i sf uf
            simp only [show ¬ (uf.val < 20) by simp [uf], ite_false, show uf.val - 20 = j by simp [uf]] at hks; exact hks
          have hzj := hz2.2 (20 + j) (by rw [(W_q_spec a2.val a2.isLt).1]; omega)
          rw [htsH j hj', hzj, hd20.2 (20 + j) (by omega), hsp0, hF02 sf uf, hfn, hw0]
          simp [uf.isLt, w89a, sf, uf]
      have hsh : ∀ G : ℕ → ℕ, (∑ j ∈ Finset.range m, G (off + 1 + j)) = ∑ j ∈ Finset.range m, G (off + (j + 1)) :=
        fun G => Finset.sum_congr rfl fun j _ => by rw [show off + 1 + j = off + (j + 1) by omega]
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ f v => eg12T1 mkB wu f v)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ f v => eg12T2 wu f v)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ f v => eg12T3 mkR wu f v)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu qR f v => eg12T4 p0R_s qR wu f v)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT, hp00]; ring
      apply Prod.ext
      · dsimp only; rw [hcomb40 (fun wu _ f v => eg12T5 wu f v)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.2.2.1 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT]; ring
      · dsimp only; rw [hcomb40 (fun wu _ _ v => eg12T6 (inCoverRedp a0.val a2.val) wu v)]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [hsh (fun k => if hk : k < 40 then (rowT ⟨k, hk⟩).2.2.2.2.2 else 0)]
        simp only [Nat.add_zero, hoff, dite_true, rowT]; ring
  change eg12RowsCPS (inCoverRedp a0.val a2.val) mkB mkR t0 t1 t2 t3 t4 t5 t6 t7
    (CA 0) (CA 1) (CA 2) (CA 3) (CA 4) (CA 5) (CA 6) (CA 7) (CA 8) (CA 9) (CA 10) (CA 11)
    (CB 0) (CB 1) (CB 2) (CB 3) (CB 4) (CB 5) (CB 6) (CB 7) (CB 8) (CB 9) (CB 10) (CB 11)
    (W_q a0.val) (spBlock e) pAT p0RT 0 0 0 0 0 0 = _
  rw [hrows 40 0 (W_q a0.val) (spBlock e) pAT p0RT 0 0 0 0 0 0 rfl
        (W_q_spec a0.val a0.isLt).1 hsp_cert.1 (htA.1.trans (hpAlen 0)) (ht0.1.trans (hp0len 0))
        (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)]
  have hev : (evalEGEdgeById e).1 = k3EdgeSum false a0 a2 ∧
      (evalEGEdgeById e).2.1 = pawEdgeSum false a0 a2 + pawEdgeSum false a2 a0 ∧
      (evalEGEdgeById e).2.2.1 = diamEdgeSum false a0 a2 ∧
      (evalEGEdgeById e).2.2.2.1 = k3EdgeSum true a0 a2 ∧
      (evalEGEdgeById e).2.2.2.2.1 = pawEdgeSum true a0 a2 + pawEdgeSum true a2 a0 ∧
      (evalEGEdgeById e).2.2.2.2.2.1 = diamEdgeSum true a0 a2 ∧
      (evalEGEdgeById e).2.2.2.2.2.2 =
        if inCoverRedp a0.val a2.val then
          ∑ a1 : Fin 192, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3),
            C_redp89a a1 a3 * c4PairSum a0 a2 a1 a3
        else 0 := evalEGEdgeById_spec e he
  dsimp only [eg6Of7] at hev ⊢
  have hr40 : ∀ G : Fin 40 → ℕ, (∑ j ∈ Finset.range 40, if hj : j < 40 then G ⟨j, hj⟩ else 0) = ∑ s : Fin 40, G s := by
    intro G; rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s _; simp [s.isLt]
  have hmkB_get : ∀ i : Fin 12, mkB[i.val]! = countCommon3B false a0.val (fOf i).val a2.val := fun i => by
    have hi : i.val < ordL.length := by rw [hordL_len]; exact i.isLt
    simp only [mkB, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have hmkR_get : ∀ i : Fin 12, mkR[i.val]! = countCommon3B true a0.val (fOf i).val a2.val := fun i => by
    have hi : i.val < ordL.length := by rw [hordL_len]; exact i.isLt
    simp only [mkR, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have hp0RT_spec : ∀ s : Fin 40, (p0RT[s.val]!).length = 12 ∧
      ∀ i : Fin 12, (p0RT[s.val]!)[i.val]! = (pawVec true a0.val a2.val (fOf i).val)[s.val]! := by
    intro s
    have hs := ht0.2 s.val (by rw [show (pawVecR a0.val a2.val n0).length = 40 from hp0len 0]; exact s.isLt)
    rw [hs]
    refine ⟨rfl, fun i => ?_⟩
    rw [← pawVecR_eq_pawVec a0 a2 (fOf i)]
    fin_cases i <;> rfl
  have hp2RT_spec : ∀ u : Fin 40, (p2RT[u.val]!).length = 12 ∧
      ∀ i : Fin 12, (p2RT[u.val]!)[i.val]! = (pawVec true a2.val a0.val (fOf i).val)[u.val]! := by
    intro u
    have hu := ht2.2 u.val (by rw [show (pawVecR a2.val a0.val n0).length = 40 from hp2len 0]; exact u.isLt)
    rw [hu]
    refine ⟨rfl, fun i => ?_⟩
    rw [← pawVecR_eq_pawVec a2 a0 (fOf i)]
    fin_cases i <;> rfl
  have hbz : ∀ a1 : Fin 192, (isFrac a0.val a1.val = false ∨ isFrac a2.val a1.val = false) →
      ∀ s u : Fin 40, bMatSum w89a Fb89a a0 a1 a2 s u = 0 := fun a1 h s u => by
    rcases h with hf | hf
    · exact bMatSum_eq_zero_of_not_frac_left _ _ _ _ _ hf
    · exact bMatSum_eq_zero_of_not_frac_right _ _ _ _ _ hf
  simp only [zero_add]
  rw [hr40 (fun s => (rowT s).1), hr40 (fun s => (rowT s).2.1), hr40 (fun s => (rowT s).2.2.1),
      hr40 (fun s => (rowT s).2.2.2.1), hr40 (fun s => (rowT s).2.2.2.2.1), hr40 (fun s => (rowT s).2.2.2.2.2)]
  dsimp only [rowT]
  rw [hev.1, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2.1, hev.2.2.2.2.2.1, hev.2.2.2.2.2.2]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold k3EdgeSum
    rw [← hsum12 _ (fun a1 h => by simp [hbz a1 h])]
    have hsw : ∑ s : Fin 40, ∑ u : Fin 40, w89a a0 s * eg12T1 mkB (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u) =
        ∑ s : Fin 40, ∑ u : Fin 40, ∑ i : Fin 12,
          w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * Bv s u i * mkB[i.val]! := by
      apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
      unfold eg12T1; rw [dot12_spec (Bv s u) mkB (by simp [mkB, ordL]), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsw]; conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [hmkB_get i, countCommon3B_spec false a0 (fOf i) a2]
  · unfold diamEdgeSum
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
    unfold eg12T2; rw [(eg12Quad_spec (Bv s u)).1]
    have h1 : ∑ i : Fin 12, ∑ j : Fin 12, eg12ExpB i.val j.val * (Bv s u i * Bv s u j) =
        ∑ a1 : Fin 192, ∑ a3 : Fin 192, C_of_bool false a1 a3 *
          bMatSum w89a Fb89a a0 a1 a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u := by
      rw [← hsum12 (fun a1 => ∑ a3 : Fin 192, C_of_bool false a1 a3 * bMatSum w89a Fb89a a0 a1 a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u)
            (fun a1 h => by simp [hbz a1 h])]
      apply Finset.sum_congr rfl; intro i _
      rw [← hsum12 (fun a3 => C_of_bool false (fOf i) a3 * bMatSum w89a Fb89a a0 (fOf i) a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u)
            (fun a3 h => by simp [hbz a3 h])]
      apply Finset.sum_congr rfl; intro j _
      have hm := (hfOf_mat i j).1; simp only [C_of_bool, Bool.false_eq_true, ite_false, hm, Bv]; ring
    rw [h1]; ring
  · unfold k3EdgeSum
    rw [← hsum12 _ (fun a1 h => by simp [hbz a1 h])]
    have hsw : ∑ s : Fin 40, ∑ u : Fin 40, w89a a0 s * eg12T3 mkR (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u) =
        ∑ s : Fin 40, ∑ u : Fin 40, ∑ i : Fin 12,
          w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * Bv s u i * mkR[i.val]! := by
      apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
      unfold eg12T3; rw [dot12_spec (Bv s u) mkR (by simp [mkR, ordL]), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsw]; conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [hmkR_get i, countCommon3B_spec true a0 (fOf i) a2]
  · unfold pawEdgeSum
    rw [← hsum12 _ (fun a1 h => by simp [hbz a1 h]),
        ← hsum12 (fun a1 => ∑ s0 : Fin 40, ∑ s2 : Fin 40, w89a a2 s0 * w89a a0 s2 * Fb89a a2 a0 s0 s2 *
            bMatSum w89a Fb89a a2 a1 a0 s0 s2 * ∑ a3 : Fin 192, C_of_bool true a2 a3 * C_of_bool true a1 a3 * fwSum w89a Fb89a a0 a3 s2)
          (fun a1 h => by
            apply Finset.sum_eq_zero; intro s0 _; apply Finset.sum_eq_zero; intro s2 _
            rw [bMatSum_symm_ends, hbz a1 h s2 s0]; simp)]
    have hsw : ∑ s : Fin 40, ∑ u : Fin 40, w89a a0 s * eg12T4 (p0RT[s.val]!) (p2RT[u.val]!) (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u) =
        ∑ i : Fin 12, ∑ s : Fin 40, ∑ u : Fin 40,
          w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * Bv s u i *
            ((pawVec true a0.val a2.val (fOf i).val)[s.val]! + (pawVec true a2.val a0.val (fOf i).val)[u.val]!) := by
      have h1 : ∀ s u : Fin 40,
          w89a a0 s * eg12T4 (p0RT[s.val]!) (p2RT[u.val]!) (w89a a2 u) (Fb89a a0 a2 s u) (Bv s u) =
          ∑ i : Fin 12, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * Bv s u i *
            ((pawVec true a0.val a2.val (fOf i).val)[s.val]! + (pawVec true a2.val a0.val (fOf i).val)[u.val]!) := by
        intro s u; unfold eg12T4
        rw [dot12Add_spec (Bv s u) _ _ (hp0RT_spec s).1 (hp2RT_spec u).1, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [(hp0RT_spec s).2 i, (hp2RT_spec u).2 i]; ring
      simp_rw [h1]; conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have h2 : ∑ s0 : Fin 40, ∑ s2 : Fin 40, w89a a2 s0 * w89a a0 s2 * Fb89a a2 a0 s0 s2 *
          bMatSum w89a Fb89a a2 (fOf i) a0 s0 s2 *
          ∑ a3 : Fin 192, C_of_bool true a2 a3 * C_of_bool true (fOf i) a3 * fwSum w89a Fb89a a0 a3 s2 =
        ∑ s : Fin 40, ∑ u : Fin 40, w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * Bv s u i *
          (pawVec true a0.val a2.val (fOf i).val)[s.val]! := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
      rw [Fb89a_symm a2 a0 u s, ← bMatSum_symm_ends a2 (fOf i) a0 u s, (pawVec_spec true a0 a2 (fOf i)).2 s]; dsimp only [Bv]; ring
    rw [h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [(pawVec_spec true a2 a0 (fOf i)).2 u]; dsimp only [Bv]; ring
  · unfold diamEdgeSum
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro u _
    unfold eg12T5; rw [(eg12Quad_spec (Bv s u)).2.2]
    have h1 : ∑ i : Fin 12, ∑ j : Fin 12, eg12ExpR i.val j.val * (Bv s u i * Bv s u j) =
        ∑ a1 : Fin 192, ∑ a3 : Fin 192, C_of_bool true a1 a3 *
          bMatSum w89a Fb89a a0 a1 a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u := by
      rw [← hsum12 (fun a1 => ∑ a3 : Fin 192, C_of_bool true a1 a3 * bMatSum w89a Fb89a a0 a1 a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u)
            (fun a1 h => by simp [hbz a1 h])]
      apply Finset.sum_congr rfl; intro i _
      rw [← hsum12 (fun a3 => C_of_bool true (fOf i) a3 * bMatSum w89a Fb89a a0 (fOf i) a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u)
            (fun a3 h => by simp [hbz a3 h])]
      apply Finset.sum_congr rfl; intro j _
      have hm := (hfOf_mat i j).2; simp only [C_of_bool, ite_true, hm, Bv]; ring
    rw [h1]; ring
  · by_cases hcov : inCoverRedp a0.val a2.val = true
    · unfold eg12T6
      simp only [hcov, ite_true]
      have hcell : ∀ s u : Fin 40,
          w89a a0 s * (w89a a2 u * (eg12Quad (Bv s u 0) (Bv s u 1) (Bv s u 2) (Bv s u 3) (Bv s u 4) (Bv s u 5)
            (Bv s u 6) (Bv s u 7) (Bv s u 8) (Bv s u 9) (Bv s u 10) (Bv s u 11)).2) =
          ∑ a1 : Fin 192, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3),
            C_redp89a a1 a3 * (w89a a0 s * w89a a2 u * bMatSum w89a Fb89a a0 a1 a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u) := by
        intro s u
        let F (a1 a3 : Fin 192) : ℕ :=
          C_redp89a a1 a3 * (w89a a0 s * w89a a2 u * bMatSum w89a Fb89a a0 a1 a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u)
        have hFsym : ∀ a1 a3, F a1 a3 = F a3 a1 := fun a1 a3 => by
          dsimp only [F, C_redp89a]; rw [C_redp_symm a1.val a3.val a1.isLt a3.isLt]; ring
        have hFirr : ∀ a1, F a1 a1 = 0 := fun a1 => by
          have hm := (macro_graph_props a1.val a1.val a1.isLt a1.isLt).2.2.1 rfl
          simp [F, C_redp89a, C_redp, hm.1, hm.2]
        have hdbl : 2 * (w89a a0 s * (w89a a2 u * (eg12Quad (Bv s u 0) (Bv s u 1) (Bv s u 2) (Bv s u 3) (Bv s u 4) (Bv s u 5)
              (Bv s u 6) (Bv s u 7) (Bv s u 8) (Bv s u 9) (Bv s u 10) (Bv s u 11)).2)) =
            2 * ∑ a1 : Fin 192, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3), F a1 a3 := by
          rw [← sum_fin2_irrefl_symm F hFsym hFirr]
          rw [show 2 * (w89a a0 s * (w89a a2 u * (eg12Quad (Bv s u 0) (Bv s u 1) (Bv s u 2) (Bv s u 3) (Bv s u 4) (Bv s u 5)
              (Bv s u 6) (Bv s u 7) (Bv s u 8) (Bv s u 9) (Bv s u 10) (Bv s u 11)).2)) =
              w89a a0 s * w89a a2 u * (2 * (eg12Quad (Bv s u 0) (Bv s u 1) (Bv s u 2) (Bv s u 3) (Bv s u 4) (Bv s u 5)
              (Bv s u 6) (Bv s u 7) (Bv s u 8) (Bv s u 9) (Bv s u 10) (Bv s u 11)).2) by ring,
              (eg12Quad_spec (Bv s u)).2.2,
              ← hsum12 (fun a1 => ∑ a3 : Fin 192, F a1 a3) (fun a1 h => by simp [F, hbz a1 h])]
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, ← hsum12 (fun a3 => F (fOf i) a3) (fun a3 h => by simp [F, hbz a3 h])]
          apply Finset.sum_congr rfl; intro j _
          have hm := (hfOf_mat i j).2; simp only [F, hm, Bv]; ring
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hdbl
      simp_rw [hcell]
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a1 _
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a3 _
      unfold c4PairSum; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]
    · unfold eg12T6; simp only [hcov, Bool.false_eq_true, ite_false, mul_zero, Finset.sum_const_zero]

lemma add6F_spec (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    add6F a b = (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
                 a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2) := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  simp [add6F, force6_eq]

lemma evalEG2List_spec :
    ∀ (es : List ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      evalEG2List es acc =
        (acc.1 + (es.map (fun e => (evalEG2CPS e).1)).sum,
         acc.2.1 + (es.map (fun e => (evalEG2CPS e).2.1)).sum,
         acc.2.2.1 + (es.map (fun e => (evalEG2CPS e).2.2.1)).sum,
         acc.2.2.2.1 + (es.map (fun e => (evalEG2CPS e).2.2.2.1)).sum,
         acc.2.2.2.2.1 + (es.map (fun e => (evalEG2CPS e).2.2.2.2.1)).sum,
         acc.2.2.2.2.2 + (es.map (fun e => (evalEG2CPS e).2.2.2.2.2)).sum)
  | [], (a1, a2, a3, a4, a5, a6) => by simp [evalEG2List]
  | e :: es, acc => by
    simp only [evalEG2List, add6F_spec, List.map_cons, List.sum_cons]
    rw [evalEG2List_spec es]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem list_sum_eq_range_of_mergeSort (n : ℕ) (es : List ℕ) (f : ℕ → ℕ)
    (hsort : es.mergeSort (· ≤ ·) = List.range n) :
    (es.map f).sum = ((List.range n).map f).sum := by
  have hperm : es.Perm (List.range n) := hsort ▸ (List.mergeSort_perm es (· ≤ ·)).symm
  exact (hperm.map f).sum_eq

end RamseyK4Certs
