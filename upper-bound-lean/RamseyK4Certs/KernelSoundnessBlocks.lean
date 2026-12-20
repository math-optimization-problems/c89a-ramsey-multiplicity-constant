module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.KroneckerMul


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators


lemma B71_eq : B71 = 2 ^ 71 := by decide
lemma B96_eq : B96 = 2 ^ 96 := by decide
lemma D_DEN_eq : D_DEN = 2 ^ 24 := by decide

lemma nat_beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  induction a generalizing b with
  | zero => cases b <;> simp [Nat.beq]
  | succ a ih => cases b with
    | zero => simp [Nat.beq]
    | succ b => simp [Nat.beq, ih]

lemma nat_ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => cases b <;> simp [Nat.ble]
  | succ a ih => cases b with
    | zero => simp [Nat.ble]
    | succ b => simp [Nat.ble, ih]

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma nat_shl_mul (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma nat_shr_div (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
lemma nat_land_mod (a k : ℕ) : Nat.land a (2 ^ k - 1) = a % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod a k
lemma nat_land_63 (a : ℕ) : Nat.land a 63 = a % 64 := Nat.and_two_pow_sub_one_eq_mod a 6

lemma shl_mul71_eq (v t : ℕ) : Nat.shiftLeft v (t * 71) = v * B71 ^ t := by
  rw [nat_shl_mul, B71_eq, ← pow_mul, mul_comm 71 t]

private def checkPow71 : Nat → Bool
  | 0 => Nat.beq (pow71 0) 1
  | k + 1 => Nat.beq (pow71 (k + 1)) (Nat.mul (pow71 k) B71) && checkPow71 k

private lemma thm_checkPow71 : checkPow71 39 = true := by decide +kernel

private def checkPow96 : Nat → Bool
  | 0 => Nat.beq (pow96 0) 1
  | k + 1 => Nat.beq (pow96 (k + 1)) (Nat.mul (pow96 k) B96) && checkPow96 k

private lemma thm_checkPow96 : checkPow96 39 = true := by decide +kernel

private lemma S80_71_mul : S80_71 = (pow71 39 * B71) * (pow71 39 * B71) := by decide +kernel

private lemma checkPow71_spec : ∀ k, checkPow71 k = true → ∀ i ≤ k, pow71 i = B71 ^ i
  | 0, h, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; simpa [checkPow71, nat_beq_iff] using h
  | k + 1, h, i, hi => by
    simp only [checkPow71, Bool.and_eq_true, nat_beq_iff, nat_mul_eq] at h
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [h.1, checkPow71_spec k h.2 k le_rfl, pow_succ]
    · exact checkPow71_spec k h.2 i (by omega)

private lemma checkPow96_spec : ∀ k, checkPow96 k = true → ∀ i ≤ k, pow96 i = B96 ^ i
  | 0, h, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; simpa [checkPow96, nat_beq_iff] using h
  | k + 1, h, i, hi => by
    simp only [checkPow96, Bool.and_eq_true, nat_beq_iff, nat_mul_eq] at h
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [h.1, checkPow96_spec k h.2 k le_rfl, pow_succ]
    · exact checkPow96_spec k h.2 i (by omega)

lemma pow71_eq {i : ℕ} (hi : i < 40) : pow71 i = B71 ^ i :=
  checkPow71_spec 39 thm_checkPow71 i (by omega)

lemma pow71r_eq {i : ℕ} (hi : i < 40) : pow71r i = B71 ^ (39 - i) := by
  unfold pow71r; rw [nat_sub_eq]
  exact pow71_eq (by omega)

lemma pow96_eq {i : ℕ} (hi : i < 40) : pow96 i = B96 ^ i :=
  checkPow96_spec 39 thm_checkPow96 i (by omega)

lemma pow96r_eq {i : ℕ} (hi : i < 40) : pow96r i = B96 ^ (39 - i) := by
  unfold pow96r; rw [nat_sub_eq]
  exact pow96_eq (by omega)

lemma S80_71_eq : S80_71 = B71 ^ 80 := by
  rw [S80_71_mul, pow71_eq (by omega)]; ring

lemma forceNat_eq {α : Type} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

lemma forceListHead_eq {α : Type} (xs : List ℕ) (k : List ℕ → α) : forceListHead xs k = k xs := by
  cases xs <;> rfl

lemma forceNatList_eq {α : Type} : ∀ (xs : List ℕ) (k : List ℕ → α), forceNatList xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by simp only [forceNatList, forceNat_eq, forceNatList_eq]

lemma forceVecList_eq {α : Type} : ∀ (vs : List (List ℕ)) (k : List (List ℕ) → α), forceVecList vs k = k vs
  | [], _ => rfl
  | v :: vs, k => by simp only [forceVecList, forceNatList_eq, forceVecList_eq]

lemma forceList10_eq {α : Type} (xs : List ℕ) (k : List ℕ → α) : forceList10 xs k = k xs := by
  match xs with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] =>
    simp only [forceList10, forceNat_eq]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rfl

lemma forceChunkLists_eq {α : Type} :
    ∀ (chs : List (List ℕ)) (k : List (List ℕ) → α), forceChunkLists chs k = k chs
  | [], _ => rfl
  | ch :: chs, k => by
    simp only [forceChunkLists, forceList10_eq, forceChunkLists_eq]


lemma spRowValid_mono :
    ∀ {row : List ℕ} {p1 p2 : ℕ}, p1 ≤ p2 → spRowValid p2 row = true → spRowValid p1 row = true
  | [], _, _, _, _ => rfl
  | x :: xs, p1, p2, hle, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv ⊢
    exact ⟨⟨⟨⟨le_trans hle hv.1.1.1.1, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩

lemma spLookup_eq_zero_of_lt :
    ∀ {row : List ℕ} {prev t : ℕ}, spRowValid prev row = true → t < prev → spLookup row t = 0
  | [], _, _, _, _ => rfl
  | x :: xs, prev, t, hv, hlt => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    have hne : Nat.beq (x % 64) t = false := by
      cases h : Nat.beq (x % 64) t
      · rfl
      · have := (nat_beq_iff _ _).mp h; omega
    simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ite_false]
    exact spLookup_eq_zero_of_lt hv.2 (by omega)

lemma spLookup_le_D :
    ∀ {row : List ℕ} {prev : ℕ}, spRowValid prev row = true → ∀ t, spLookup row t ≤ D_DEN
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, prev, hv, t => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    unfold spLookup
    split_ifs
    · exact hv.1.2
    · exact spLookup_le_D hv.2 t

lemma spLookup_eq_zero_of_ge40 :
    ∀ {row : List ℕ} {prev t : ℕ}, spRowValid prev row = true → 40 ≤ t → spLookup row t = 0
  | [], _, _, _, _ => rfl
  | x :: xs, prev, t, hv, hge => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    have hne : Nat.beq (x % 64) t = false := by
      cases h : Nat.beq (x % 64) t
      · rfl
      · have := (nat_beq_iff _ _).mp h; omega
    simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ite_false]
    exact spLookup_eq_zero_of_ge40 hv.2 hge

lemma spRowValid_length_le :
    ∀ {row : List ℕ} {prev : ℕ}, prev ≤ 40 → spRowValid prev row = true → row.length + prev ≤ 40
  | [], prev, hprev, _ => by simp; omega
  | x :: xs, prev, _, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    have ih := spRowValid_length_le (by omega) hv.2
    simp only [List.length_cons]
    omega


private lemma rowPassAccum_spec (wbFull : List ℕ) :
    ∀ (ws : List ℕ) (cur : ℕ) (row : List ℕ) (accA accC accFW : ℕ),
      cur + ws.length = 40 →
      spRowValid cur row = true →
      (rowPassAccum wbFull cur row ws accA accC accFW).1 =
        accA + ∑ j ∈ Finset.range ws.length, spLookup row (cur + j) * B71 ^ (cur + j) ∧
      (rowPassAccum wbFull cur row ws accA accC accFW).2.1 =
        accC + ∑ j ∈ Finset.range ws.length,
          ws[j]! * spLookup row (cur + j) * B71 ^ (39 - (cur + j)) ∧
      (rowPassAccum wbFull cur row ws accA accC accFW).2.2 =
        accFW + ∑ j ∈ Finset.range ws.length, ws[j]! * spLookup row (cur + j)
  | [], cur, row, accA, accC, accFW, hlen, _ => by
    cases row <;> simp [rowPassAccum]
  | w :: ws, cur, [], accA, accC, accFW, hlen, _ => by
    simp [rowPassAccum, spLookup]
  | w :: ws, cur, x :: xs, accA, accC, accFW, hlen, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    have hcur_lt : cur < 40 := by simp at hlen; omega
    by_cases hct : cur = x % 64
    · have hbeq : Nat.beq cur (x % 64) = true := (nat_beq_iff _ _).mpr hct
      have hbeq' : Nat.beq (x % 64) cur = true := (nat_beq_iff _ _).mpr hct.symm
      have hv_next : spRowValid (cur + 1) xs = true := by rw [← hct] at hv; exact hv.2
      have hlen' : (cur + 1) + ws.length = 40 := by simp at hlen; omega
      have ih := rowPassAccum_spec wbFull ws (cur + 1) xs
        (accA + (x >>> 6) * B71 ^ cur)
        (accC + (w * (x >>> 6)) * B71 ^ (39 - cur))
        (accFW + w * (x >>> 6)) hlen' hv_next
      have hstep : rowPassAccum wbFull cur (x :: xs) (w :: ws) accA accC accFW =
          rowPassAccum wbFull (cur + 1) xs ws
            (accA + (x >>> 6) * B71 ^ cur)
            (accC + (w * (x >>> 6)) * B71 ^ (39 - cur))
            (accFW + w * (x >>> 6)) := by
        conv_lhs => unfold rowPassAccum
        simp only [nat_land_63, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, hbeq, shl_mul71_eq]
        rw [← hct]
      have hsp0 : spLookup (x :: xs) cur = x >>> 6 := by
        simp only [spLookup, nat_mod_eq, nat_shr_eq, hbeq', ite_true]
      have hsps : ∀ j : ℕ, spLookup (x :: xs) (cur + (j + 1)) = spLookup xs ((cur + 1) + j) := by
        intro j
        have hne : Nat.beq (x % 64) (cur + (j + 1)) = false := by
          cases h : Nat.beq (x % 64) (cur + (j + 1))
          · rfl
          · have := (nat_beq_iff _ _).mp h; omega
        conv_lhs => unfold spLookup
        rw [nat_mod_eq]
        split_ifs with h
        · rw [hne] at h; exact absurd h (by decide)
        · rw [show cur + (j + 1) = (cur + 1) + j by omega]
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1, List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [hsp0]
        have hcong : ∑ j ∈ Finset.range ws.length, spLookup (x :: xs) (cur + (j + 1)) * B71 ^ (cur + (j + 1)) =
            ∑ j ∈ Finset.range ws.length, spLookup xs ((cur + 1) + j) * B71 ^ ((cur + 1) + j) := by
          apply Finset.sum_congr rfl; intro j _
          rw [hsps j, show cur + (j + 1) = (cur + 1) + j by omega]
        rw [hcong]; ring
      · rw [ih.2.1, List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [hsp0]
        have hcong : ∑ j ∈ Finset.range ws.length,
              (w :: ws)[j + 1]! * spLookup (x :: xs) (cur + (j + 1)) * B71 ^ (39 - (cur + (j + 1))) =
            ∑ j ∈ Finset.range ws.length,
              ws[j]! * spLookup xs ((cur + 1) + j) * B71 ^ (39 - ((cur + 1) + j)) := by
          apply Finset.sum_congr rfl; intro j _
          rw [hsps j, show cur + (j + 1) = (cur + 1) + j by omega]; rfl
        rw [hcong]
        simp only [List.getElem!_cons_zero]
        ring
      · rw [ih.2.2, List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [hsp0]
        have hcong : ∑ j ∈ Finset.range ws.length, (w :: ws)[j + 1]! * spLookup (x :: xs) (cur + (j + 1)) =
            ∑ j ∈ Finset.range ws.length, ws[j]! * spLookup xs ((cur + 1) + j) := by
          apply Finset.sum_congr rfl; intro j _
          rw [hsps j]; rfl
        rw [hcong]
        simp only [List.getElem!_cons_zero]
        ring
    · have hbeq : Nat.beq cur (x % 64) = false := by
        cases h : Nat.beq cur (x % 64)
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hct
      have hbeq' : Nat.beq (x % 64) cur = false := by
        cases h : Nat.beq (x % 64) cur
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h).symm hct
      have hcur_lt_t : cur + 1 ≤ x % 64 := by omega
      have hv_next : spRowValid (cur + 1) (x :: xs) = true := by
        simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
        exact ⟨⟨⟨⟨hcur_lt_t, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
      have hlen' : (cur + 1) + ws.length = 40 := by simp at hlen; omega
      have ih := rowPassAccum_spec wbFull ws (cur + 1) (x :: xs) accA accC accFW hlen' hv_next
      have hstep : rowPassAccum wbFull cur (x :: xs) (w :: ws) accA accC accFW =
          rowPassAccum wbFull (cur + 1) (x :: xs) ws accA accC accFW := by
        simp only [rowPassAccum, nat_land_63, nat_add_eq, hbeq]
      have hsp0 : spLookup (x :: xs) cur = 0 := by
        simp only [spLookup, nat_mod_eq, hbeq', Bool.false_eq_true, ite_false]
        exact spLookup_eq_zero_of_lt hv.2 (by omega)
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1, List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, hsp0, zero_mul]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [show cur + (j + 1) = (cur + 1) + j by omega]
      · rw [ih.2.1, List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, hsp0, mul_zero, zero_mul]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [show cur + (j + 1) = (cur + 1) + j by omega]; rfl
      · rw [ih.2.2, List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, hsp0, mul_zero]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [show cur + (j + 1) = (cur + 1) + j by omega]; rfl

theorem checkRowPass_spec (wb : List ℕ) (hwb : wb.length = 40) :
    ∀ (sp : List (List ℕ)) (pAf pCr fwF : List ℕ),
      checkRowPass wb sp pAf pCr fwF = true →
      pAf.length = sp.length ∧ pCr.length = sp.length ∧ fwF.length = sp.length ∧
      ∀ s < sp.length,
        spRowValid 0 (sp[s]!) = true ∧
        pAf[s]! = polyEval B71 40 (fun t => spLookup (sp[s]!) t) ∧
        pCr[s]! = polyEval B71 40 (fun j => wb[39 - j]! * spLookup (sp[s]!) (39 - j)) ∧
        fwF[s]! = ∑ t ∈ Finset.range 40, wb[t]! * spLookup (sp[s]!) t
  | [], [], [], [], _ => ⟨rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | r :: rs, pa :: pas, pc :: pcs, fw :: fws, hchk => by
    unfold checkRowPass at hchk
    by_cases hv : spRowValid 0 r = true
    · simp only [hv] at hchk
      cases h1 : Nat.beq (rowPassAccum wb 0 r wb 0 0 0).1 pa <;> rw [h1] at hchk
      · cases hchk
      cases h2 : Nat.beq (rowPassAccum wb 0 r wb 0 0 0).2.1 pc <;> rw [h2] at hchk
      · cases hchk
      cases h3 : Nat.beq (rowPassAccum wb 0 r wb 0 0 0).2.2 fw <;> rw [h3] at hchk
      · cases hchk
      have hpa := (nat_beq_iff _ _).mp h1
      have hpc := (nat_beq_iff _ _).mp h2
      have hfw := (nat_beq_iff _ _).mp h3
      have hrest := hchk
      have ih := checkRowPass_spec wb hwb rs pas pcs fws hrest
      have hrp := rowPassAccum_spec wb wb 0 r 0 0 0 (by omega) hv
      simp only [zero_add, hwb] at hrp
      refine ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2.1], fun s hs => ?_⟩
      cases s with
      | zero =>
        refine ⟨hv, ?_, ?_, ?_⟩
        · simp only [List.getElem!_cons_zero]
          rw [← hpa, hrp.1]; rfl
        · simp only [List.getElem!_cons_zero]
          rw [← hpc, hrp.2.1]
          unfold polyEval
          refine Finset.sum_bij (fun t _ => 39 - t) ?_ ?_ ?_ ?_
          · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
          · intro a ha b hb h
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨39 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t ht
            have ht' := Finset.mem_range.mp ht
            dsimp only
            rw [show 39 - (39 - t) = t by omega]
        · simp only [List.getElem!_cons_zero]
          rw [← hfw, hrp.2.2]
      | succ s' =>
        simp only [List.length_cons] at hs
        simpa only [List.getElem!_cons_succ] using ih.2.2.2 s' (Nat.lt_of_succ_lt_succ hs)
    · have hvf : spRowValid 0 r = false := Bool.eq_false_iff.mpr hv
      simp [hvf] at hchk
  | [], _ :: _, _, _, hchk | [], _, _ :: _, _, hchk | [], _, _, _ :: _, hchk
  | _ :: _, [], _, _, hchk | _ :: _, _, [], _, hchk | _ :: _, _, _, [], hchk => by
    simp [checkRowPass] at hchk


private lemma peelColStep_spec (t : ℕ) (ht : t < 40) :
    ∀ (ws : List ℕ) (rows : List (List ℕ)) (s accA accC accFW : ℕ) (rem : List (List ℕ)),
      ws.length = rows.length →
      s + rows.length = 40 →
      (∀ i < rows.length, spRowValid t (rows[i]!) = true) →
      let res := peelColStep t s ws rows accA accC accFW rem
      res.1 = accA + ∑ i ∈ Finset.range rows.length, spLookup (rows[i]!) t * B71 ^ (s + i) ∧
      res.2.1 = accC + ∑ i ∈ Finset.range rows.length,
        ws[i]! * spLookup (rows[i]!) t * B71 ^ (39 - (s + i)) ∧
      res.2.2.1 = accFW + ∑ i ∈ Finset.range rows.length, ws[i]! * spLookup (rows[i]!) t ∧
      res.2.2.2.length = rem.length + rows.length ∧
      (∀ k < rem.length, res.2.2.2[k]! = rem[rem.length - 1 - k]!) ∧
      (∀ i < rows.length,
        spRowValid (t + 1) (res.2.2.2[rem.length + i]!) = true ∧
        ∀ u, t + 1 ≤ u → spLookup (res.2.2.2[rem.length + i]!) u = spLookup (rows[i]!) u)
  | [], [], s, accA, accC, accFW, rem, _, _, _ => by
    refine ⟨by simp [peelColStep], by simp [peelColStep], by simp [peelColStep],
            by simp [peelColStep], fun k hk => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    simp only [peelColStep, List.getElem!_eq_getElem?_getD, List.getElem?_reverse hk,
               List.getElem?_eq_getElem (show rem.length - 1 - k < rem.length by omega)]
  | w :: ws, row :: rows, s, accA, accC, accFW, rem, hwl, hsl, hval => by
    have hs_lt : s < 40 := by simp at hsl; omega
    have hrow0 : spRowValid t row = true := hval 0 (by simp)
    have hrows : ∀ i < rows.length, spRowValid t (rows[i]!) = true := fun i hi =>
      hval (i + 1) (by simp; omega)
    have hwl' : ws.length = rows.length := by simpa using hwl
    have hsl' : (s + 1) + rows.length = 40 := by simp at hsl; omega
    cases row with
    | nil =>
      have ih := peelColStep_spec t ht ws rows (s + 1) accA accC accFW ([] :: rem) hwl' hsl' hrows
      have hstep : peelColStep t s (w :: ws) ([] :: rows) accA accC accFW rem =
          peelColStep t (s + 1) ws rows accA accC accFW ([] :: rem) := by
        simp only [peelColStep, nat_add_eq]
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
        simp only [List.getElem!_cons_zero, spLookup, zero_mul, add_zero]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [show s + (i + 1) = (s + 1) + i by omega]; rfl
      · rw [ih.2.1, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
        simp only [List.getElem!_cons_zero, spLookup, mul_zero, zero_mul, add_zero]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [show s + (i + 1) = (s + 1) + i by omega]; rfl
      · rw [ih.2.2.1, List.length_cons, Finset.sum_range_succ']
        simp only [List.getElem!_cons_zero, spLookup, mul_zero, add_zero]
        congr 1
      · rw [ih.2.2.2.1]; simp; omega
      · intro k hk
        have h1 := ih.2.2.2.2.1 k (by simp; omega)
        rw [h1]
        have hidx : ([] :: rem).length - 1 - k = (rem.length - 1 - k) + 1 := by simp; omega
        rw [hidx]; rfl
      · intro i hi
        cases i with
        | zero =>
          have h1 := ih.2.2.2.2.1 rem.length (by simp)
          have hidx : ([] :: rem).length - 1 - rem.length = 0 := by simp
          simp only [Nat.add_zero]
          rw [h1, hidx]
          exact ⟨rfl, fun _ _ => rfl⟩
        | succ i' =>
          simp only [List.length_cons] at hi
          have h1 := ih.2.2.2.2.2 i' (Nat.lt_of_succ_lt_succ hi)
          have hidx : rem.length + (i' + 1) = ([] :: rem).length + i' := by simp; omega
          rw [hidx]
          exact h1
    | cons x xs =>
      simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hrow0
      by_cases hxt : x % 64 = t
      · have hbeq : Nat.beq (x % 64) t = true := (nat_beq_iff _ _).mpr hxt
        have hv_xs : spRowValid (t + 1) xs = true := by rw [← hxt]; exact hrow0.2
        have ih := peelColStep_spec t ht ws rows (s + 1)
          (accA + (x >>> 6) * B71 ^ s)
          (accC + (w * (x >>> 6)) * B71 ^ (39 - s))
          (accFW + w * (x >>> 6)) (xs :: rem) hwl' hsl' hrows
        have hstep : peelColStep t s (w :: ws) ((x :: xs) :: rows) accA accC accFW rem =
            peelColStep t (s + 1) ws rows
              (accA + (x >>> 6) * B71 ^ s)
              (accC + (w * (x >>> 6)) * B71 ^ (39 - s))
              (accFW + w * (x >>> 6)) (xs :: rem) := by
          simp only [peelColStep, nat_land_63, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, hbeq, shl_mul71_eq]
        rw [hstep]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ih.1, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
          simp only [List.getElem!_cons_zero, spLookup, nat_mod_eq, nat_shr_eq, hbeq, ite_true]
          have hcong : ∑ i ∈ Finset.range rows.length, spLookup (((x :: xs) :: rows)[i + 1]!) t * B71 ^ (s + (i + 1)) =
              ∑ i ∈ Finset.range rows.length, spLookup (rows[i]!) t * B71 ^ ((s + 1) + i) := by
            apply Finset.sum_congr rfl; intro i _
            rw [show s + (i + 1) = (s + 1) + i by omega]; rfl
          rw [hcong]; ring
        · rw [ih.2.1, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
          simp only [List.getElem!_cons_zero, spLookup, nat_mod_eq, nat_shr_eq, hbeq, ite_true]
          have hcong : ∑ i ∈ Finset.range rows.length,
                (w :: ws)[i + 1]! * spLookup (((x :: xs) :: rows)[i + 1]!) t * B71 ^ (39 - (s + (i + 1))) =
              ∑ i ∈ Finset.range rows.length,
                ws[i]! * spLookup (rows[i]!) t * B71 ^ (39 - ((s + 1) + i)) := by
            apply Finset.sum_congr rfl; intro i _
            rw [show s + (i + 1) = (s + 1) + i by omega]; rfl
          rw [hcong]; ring
        · rw [ih.2.2.1, List.length_cons, Finset.sum_range_succ']
          simp only [List.getElem!_cons_zero, spLookup, nat_mod_eq, nat_shr_eq, hbeq, ite_true]
          have hcong : ∑ i ∈ Finset.range rows.length, (w :: ws)[i + 1]! * spLookup (((x :: xs) :: rows)[i + 1]!) t =
              ∑ i ∈ Finset.range rows.length, ws[i]! * spLookup (rows[i]!) t := by
            apply Finset.sum_congr rfl; intro i _; rfl
          rw [hcong]; ring
        · rw [ih.2.2.2.1]; simp; omega
        · intro k hk
          have h1 := ih.2.2.2.2.1 k (by simp; omega)
          rw [h1]
          have hidx : (xs :: rem).length - 1 - k = (rem.length - 1 - k) + 1 := by simp; omega
          rw [hidx]; rfl
        · intro i hi
          cases i with
          | zero =>
            have h1 := ih.2.2.2.2.1 rem.length (by simp)
            have hidx : (xs :: rem).length - 1 - rem.length = 0 := by simp
            simp only [Nat.add_zero]
            rw [h1, hidx]
            refine ⟨hv_xs, fun u hu => ?_⟩
            have hne : Nat.beq (x % 64) u = false := by
              cases h : Nat.beq (x % 64) u
              · rfl
              · have := (nat_beq_iff _ _).mp h; omega
            simp only [List.getElem!_cons_zero, spLookup, nat_mod_eq, hne, Bool.false_eq_true, ite_false]
          | succ i' =>
            simp only [List.length_cons] at hi
            have h1 := ih.2.2.2.2.2 i' (Nat.lt_of_succ_lt_succ hi)
            have hidx : rem.length + (i' + 1) = (xs :: rem).length + i' := by simp; omega
            rw [hidx]
            exact h1
      · have hbeq : Nat.beq (x % 64) t = false := by
          cases h : Nat.beq (x % 64) t
          · rfl
          · exact absurd ((nat_beq_iff _ _).mp h) hxt
        have hv_keep : spRowValid (t + 1) (x :: xs) = true := by
          simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
          exact ⟨⟨⟨⟨by omega, hrow0.1.1.1.2⟩, hrow0.1.1.2⟩, hrow0.1.2⟩, hrow0.2⟩
        have hsp0 : spLookup (x :: xs) t = 0 := by
          simp only [spLookup, nat_mod_eq, hbeq, Bool.false_eq_true, ite_false]
          exact spLookup_eq_zero_of_lt hrow0.2 (by omega)
        have ih := peelColStep_spec t ht ws rows (s + 1) accA accC accFW ((x :: xs) :: rem) hwl' hsl' hrows
        have hstep : peelColStep t s (w :: ws) ((x :: xs) :: rows) accA accC accFW rem =
            peelColStep t (s + 1) ws rows accA accC accFW ((x :: xs) :: rem) := by
          simp only [peelColStep, nat_land_63, nat_add_eq, hbeq]
        rw [hstep]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ih.1, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
          simp only [List.getElem!_cons_zero, hsp0, zero_mul, add_zero]
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [show s + (i + 1) = (s + 1) + i by omega]; rfl
        · rw [ih.2.1, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
          simp only [List.getElem!_cons_zero, hsp0, mul_zero, zero_mul, add_zero]
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [show s + (i + 1) = (s + 1) + i by omega]; rfl
        · rw [ih.2.2.1, List.length_cons, Finset.sum_range_succ']
          simp only [List.getElem!_cons_zero, hsp0, mul_zero, add_zero]
          congr 1
        · rw [ih.2.2.2.1]; simp; omega
        · intro k hk
          have h1 := ih.2.2.2.2.1 k (by simp; omega)
          rw [h1]
          have hidx : ((x :: xs) :: rem).length - 1 - k = (rem.length - 1 - k) + 1 := by simp; omega
          rw [hidx]; rfl
        · intro i hi
          cases i with
          | zero =>
            have h1 := ih.2.2.2.2.1 rem.length (by simp)
            have hidx : ((x :: xs) :: rem).length - 1 - rem.length = 0 := by simp
            simp only [Nat.add_zero]
            rw [h1, hidx]
            exact ⟨hv_keep, fun _ _ => rfl⟩
          | succ i' =>
            simp only [List.length_cons] at hi
            have h1 := ih.2.2.2.2.2 i' (Nat.lt_of_succ_lt_succ hi)
            have hidx : rem.length + (i' + 1) = ((x :: xs) :: rem).length + i' := by simp; omega
            rw [hidx]
            exact h1
  | [], _ :: _, _, _, _, _, _, hwl, _, _ | _ :: _, [], _, _, _, _, _, hwl, _, _ => by
    simp at hwl

private lemma checkPeelCols_spec_go (wa : List ℕ) (hwa : wa.length = 40)
    (spOrig : List (List ℕ)) (hspOrig : spOrig.length = 40) :
    ∀ (k t : ℕ) (rem : List (List ℕ)) (pAr pCf fwR : List ℕ),
      t + k = 40 →
      rem.length = 40 →
      (∀ s < 40, spRowValid t (rem[s]!) = true ∧
        ∀ u, t ≤ u → spLookup (rem[s]!) u = spLookup (spOrig[s]!) u) →
      checkPeelCols wa t rem pAr pCf fwR = true →
      pAr.length = k ∧ pCf.length = k ∧ fwR.length = k ∧
      ∀ j < k,
        pAr[j]! = polyEval B71 40 (fun s => spLookup (spOrig[s]!) (t + j)) ∧
        pCf[j]! = polyEval B71 40 (fun i => wa[39 - i]! * spLookup (spOrig[39 - i]!) (t + j)) ∧
        fwR[j]! = ∑ s ∈ Finset.range 40, wa[s]! * spLookup (spOrig[s]!) (t + j)
  | 0, t, rem, pAr, pCf, fwR, htk, _, _, hchk => by
    have ht40 : t = 40 := by omega
    subst ht40
    cases pAr with
    | nil =>
      cases pCf with
      | nil =>
        cases fwR with
        | nil => exact ⟨rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | cons _ _ => simp [checkPeelCols] at hchk
      | cons _ _ => simp [checkPeelCols] at hchk
    | cons _ _ =>
      cases pCf <;> cases fwR <;> simp [checkPeelCols] at hchk
  | k + 1, t, rem, pAr, pCf, fwR, htk, hreml, hinv, hchk => by
    have ht_lt : t < 40 := by omega
    have hble_f : Nat.ble 40 t = false := by
      cases h : Nat.ble 40 t
      · rfl
      · have := (nat_ble_iff _ _).mp h; omega
    cases pAr with
    | nil =>
      exfalso; unfold checkPeelCols at hchk; split at hchk <;> simp_all
    | cons pa pas =>
      cases pCf with
      | nil =>
        exfalso; unfold checkPeelCols at hchk; split at hchk <;> simp_all
      | cons pc pcs =>
        cases fwR with
        | nil =>
          exfalso; unfold checkPeelCols at hchk; split at hchk <;> simp_all
        | cons fw fws =>
          have hunf : checkPeelCols wa t rem (pa :: pas) (pc :: pcs) (fw :: fws) =
              (match peelColStep t 0 wa rem 0 0 0 [] with
               | (accA, accC, accFW, rem') =>
                 match Nat.beq accA pa with
                 | false => false
                 | true =>
                   match Nat.beq accC pc with
                   | false => false
                   | true =>
                     match Nat.beq accFW fw with
                     | false => false
                     | true => checkPeelCols wa (t + 1) rem' pas pcs fws) := by
            rw [checkPeelCols.eq_def]
            simp only [hble_f, nat_add_eq]
            rfl
          rw [hunf] at hchk
          dsimp only at hchk
          cases h1 : Nat.beq (peelColStep t 0 wa rem 0 0 0 []).1 pa <;> rw [h1] at hchk
          · cases hchk
          cases h2 : Nat.beq (peelColStep t 0 wa rem 0 0 0 []).2.1 pc <;> rw [h2] at hchk
          · cases hchk
          cases h3 : Nat.beq (peelColStep t 0 wa rem 0 0 0 []).2.2.1 fw <;> rw [h3] at hchk
          · cases hchk
          have hpa := (nat_beq_iff _ _).mp h1
          have hpc := (nat_beq_iff _ _).mp h2
          have hfw := (nat_beq_iff _ _).mp h3
          have hrest := hchk
          have hps := peelColStep_spec t ht_lt wa rem 0 0 0 0 []
            (by omega) (by omega) (fun i hi => (hinv i (by omega)).1)
          simp only [hreml, zero_add, List.length_nil] at hps
          have hinv' : ∀ s < 40, spRowValid (t + 1) ((peelColStep t 0 wa rem 0 0 0 []).2.2.2[s]!) = true ∧
              ∀ u, t + 1 ≤ u → spLookup ((peelColStep t 0 wa rem 0 0 0 []).2.2.2[s]!) u = spLookup (spOrig[s]!) u := by
            intro s hs
            have h1 := hps.2.2.2.2.2 s hs
            refine ⟨h1.1, fun u hu => ?_⟩
            rw [h1.2 u hu, (hinv s hs).2 u (by omega)]
          have ih := checkPeelCols_spec_go wa hwa spOrig hspOrig k (t + 1)
            (peelColStep t 0 wa rem 0 0 0 []).2.2.2 pas pcs fws
            (by omega) hps.2.2.2.1 hinv' hrest
          refine ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2.1], fun j hj => ?_⟩
          cases j with
          | zero =>
            simp only [List.getElem!_cons_zero, Nat.add_zero]
            refine ⟨?_, ?_, ?_⟩
            · rw [← hpa, hps.1]
              unfold polyEval
              apply Finset.sum_congr rfl; intro s hs
              rw [(hinv s (Finset.mem_range.mp hs)).2 t le_rfl]
            · rw [← hpc, hps.2.1]
              unfold polyEval
              refine Finset.sum_bij (fun s _ => 39 - s) ?_ ?_ ?_ ?_
              · intro s hs; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega)
              · intro a ha b hb h
                have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
              · intro i hi
                have hi' := Finset.mem_range.mp hi
                exact ⟨39 - i, Finset.mem_range.mpr (by omega), by omega⟩
              · intro s hs
                have hs' := Finset.mem_range.mp hs
                dsimp only
                rw [show 39 - (39 - s) = s by omega, (hinv s hs').2 t le_rfl]
            · rw [← hfw, hps.2.2.1]
              apply Finset.sum_congr rfl; intro s hs
              rw [(hinv s (Finset.mem_range.mp hs)).2 t le_rfl]
          | succ j' =>
            simp only [List.getElem!_cons_succ, show t + (j' + 1) = (t + 1) + j' by omega]
            exact ih.2.2.2 j' (Nat.lt_of_succ_lt_succ hj)

theorem certBlockFull_spec (wa wb : List ℕ) (hwa : wa.length = 40) (hwb : wb.length = 40)
    (sp : List (List ℕ)) (pAf pAr pCf pCr fwF fwR : List ℕ)
    (hcert : certBlockFull wa wb sp pAf pAr pCf pCr fwF fwR = true) :
    sp.length = 40 ∧ pAf.length = 40 ∧ pAr.length = 40 ∧
    pCf.length = 40 ∧ pCr.length = 40 ∧ fwF.length = 40 ∧ fwR.length = 40 ∧
    (∀ s < 40, spRowValid 0 (sp[s]!) = true) ∧
    (∀ s < 40, ∀ t, spLookup (sp[s]!) t ≤ D_DEN) ∧
    (∀ s < 40, pAf[s]! = polyEval B71 40 (fun t => spLookup (sp[s]!) t)) ∧
    (∀ t < 40, pAr[t]! = polyEval B71 40 (fun s => spLookup (sp[s]!) t)) ∧
    (∀ t < 40, pCf[t]! = polyEval B71 40 (fun j => wa[39 - j]! * spLookup (sp[39 - j]!) t)) ∧
    (∀ s < 40, pCr[s]! = polyEval B71 40 (fun j => wb[39 - j]! * spLookup (sp[s]!) (39 - j))) ∧
    (∀ s < 40, fwF[s]! = ∑ t ∈ Finset.range 40, wb[t]! * spLookup (sp[s]!) t) ∧
    (∀ t < 40, fwR[t]! = ∑ s ∈ Finset.range 40, wa[s]! * spLookup (sp[s]!) t) := by
  simp only [certBlockFull, forceListHead_eq] at hcert
  cases h1 : Nat.beq sp.length 40 <;> rw [h1] at hcert
  · cases hcert
  cases h2 : checkRowPass wb sp pAf pCr fwF <;> rw [h2] at hcert
  · cases hcert
  have hspl := (nat_beq_iff _ _).mp h1
  have hrow := h2
  have hpeel := hcert
  have hr := checkRowPass_spec wb hwb sp pAf pCr fwF hrow
  have hp := checkPeelCols_spec_go wa hwa sp hspl 40 0 sp pAr pCf fwR
    rfl hspl (fun s hs => ⟨(hr.2.2.2 s (by omega)).1, fun _ _ => rfl⟩) hpeel
  refine ⟨hspl, by omega, hp.1, hp.2.1, by omega, by omega, hp.2.2.1,
          fun s hs => (hr.2.2.2 s (by omega)).1,
          fun s hs t => spLookup_le_D (hr.2.2.2 s (by omega)).1 t,
          fun s hs => (hr.2.2.2 s (by omega)).2.1,
          fun t ht => by simpa using (hp.2.2.2 t ht).1,
          fun t ht => by simpa using (hp.2.2.2 t ht).2.1,
          fun s hs => (hr.2.2.2 s (by omega)).2.2.1,
          fun s hs => (hr.2.2.2 s (by omega)).2.2.2,
          fun t ht => by simpa using (hp.2.2.2 t ht).2.2⟩


private lemma packRow96Go_spec :
    ∀ (row : List ℕ) (prev acc : ℕ),
      spRowValid prev row = true →
      packRow96Go row acc =
        acc + ∑ t ∈ Finset.Ico prev 40, spLookup row t * B96 ^ t
  | [], prev, acc, _ => by
    simp [packRow96Go, spLookup]
  | x :: xs, prev, acc, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    have ht_lt : x % 64 < 40 := by omega
    have ih := packRow96Go_spec xs (x % 64 + 1) (acc + (x >>> 6) * pow96 (x % 64)) hv.2
    simp only [packRow96Go, nat_add_eq, nat_mul_eq, nat_shr_eq, nat_mod_eq]
    rw [ih, pow96_eq ht_lt]
    have hsplit : Finset.Ico prev 40 =
        Finset.Ico prev (x % 64) ∪ ({x % 64} ∪ Finset.Ico (x % 64 + 1) 40) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Ico prev (x % 64)) ({x % 64} ∪ Finset.Ico (x % 64 + 1) 40) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hu1 hu2; omega
    have hdisj2 : Disjoint ({x % 64} : Finset ℕ) (Finset.Ico (x % 64 + 1) 40) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_singleton, Finset.mem_Ico] at hu1 hu2; omega
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hzero : ∑ u ∈ Finset.Ico prev (x % 64), spLookup (x :: xs) u * B96 ^ u = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      have hu' := Finset.mem_Ico.mp hu
      have hne : Nat.beq (x % 64) u = false := by
        cases h : Nat.beq (x % 64) u
        · rfl
        · have := (nat_beq_iff _ _).mp h; omega
      simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ite_false]
      rw [spLookup_eq_zero_of_lt hv.2 (by omega), zero_mul]
    have hmid : spLookup (x :: xs) (x % 64) = x >>> 6 := by
      simp only [spLookup, nat_mod_eq, nat_shr_eq, (nat_beq_iff _ _).mpr rfl, ite_true]
    have htail : ∑ u ∈ Finset.Ico (x % 64 + 1) 40, spLookup (x :: xs) u * B96 ^ u =
        ∑ u ∈ Finset.Ico (x % 64 + 1) 40, spLookup xs u * B96 ^ u := by
      apply Finset.sum_congr rfl; intro u hu
      have hu' := Finset.mem_Ico.mp hu
      have hne : Nat.beq (x % 64) u = false := by
        cases h : Nat.beq (x % 64) u
        · rfl
        · have := (nat_beq_iff _ _).mp h; omega
      simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ite_false]
    rw [hzero, zero_add, hmid, htail]; ring

theorem checkFce96_spec :
    ∀ (sp : List (List ℕ)) (fce : List ℕ),
      (∀ s < sp.length, spRowValid 0 (sp[s]!) = true) →
      checkFce96 sp fce = true →
      fce.length = sp.length ∧
      ∀ s < sp.length, fce[s]! = polyEval B96 40 (fun t => spLookup (sp[s]!) t)
  | [], [], _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | r :: rs, p :: ps, hval, hchk => by
    simp only [checkFce96, Bool.and_eq_true, nat_beq_iff] at hchk
    have ih := checkFce96_spec rs ps (fun s hs => hval (s + 1) (by simp; omega)) hchk.2
    refine ⟨by simp [ih.1], fun s hs => ?_⟩
    cases s with
    | zero =>
      simp only [List.getElem!_cons_zero]
      have hp := packRow96Go_spec r 0 0 (hval 0 (by simp))
      rw [← hchk.1, hp, zero_add]
      unfold polyEval
      have hico : Finset.Ico 0 40 = Finset.range 40 := by ext t; simp
      rw [hico]
    | succ s' =>
      simp only [List.length_cons] at hs
      simpa only [List.getElem!_cons_succ] using ih.2 s' (Nat.lt_of_succ_lt_succ hs)
  | [], _ :: _, _, hchk | _ :: _, [], _, hchk => by simp [checkFce96] at hchk

private lemma checkSpWRow_spec :
    ∀ (ws : List ℕ) (cur : ℕ) (r rw : List ℕ),
      cur + ws.length = 40 →
      spRowValid cur r = true →
      checkSpWRow cur r rw ws = true →
      rw.length = r.length ∧
      (∀ y ∈ rw, cur ≤ y % 64 ∧ y % 64 < 40) ∧
      (∀ t, cur ≤ t → spLookup rw t = (if t < 40 then ws[t - cur]! * spLookup r t else 0)) ∧
      (∀ t < cur, spLookup rw t = 0) ∧
      (∀ i < rw.length, (rw[i]!) % 64 = (r[i]!) % 64)
  | ws, cur, [], [], _, _, _ => by
    refine ⟨rfl, fun _ h => absurd h (by simp), fun t _ => ?_, fun _ _ => rfl, fun _ h => absurd h (by simp)⟩
    simp [spLookup]
  | [], cur, _ :: _, _, hlen, hv, hchk => by
    simp [checkSpWRow] at hchk
  | w :: ws, cur, x :: xs, [], hlen, hv, hchk => by
    simp [checkSpWRow] at hchk
  | w :: ws, cur, [], _ :: _, hlen, hv, hchk => by
    simp [checkSpWRow] at hchk
  | w :: ws, cur, x :: xs, y :: ys, hlen, hv, hchk => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    have hcur_lt : cur < 40 := by simp at hlen; omega
    by_cases hct : cur = x % 64
    · have hbeq : Nat.beq cur (x % 64) = true := (nat_beq_iff _ _).mpr hct
      simp only [checkSpWRow, nat_mod_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, hbeq, ite_true, Bool.and_eq_true, nat_beq_iff] at hchk
      rcases hchk with ⟨⟨hyt, hyv⟩, hrest⟩
      have hv_xs : spRowValid (cur + 1) xs = true := by rw [← hct] at hv; exact hv.2
      have ih := checkSpWRow_spec ws (cur + 1) xs ys (by simp at hlen; omega) hv_xs hrest
      refine ⟨by simp [ih.1], ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · have := ih.2.1 z hz'; omega
      · intro t ht
        by_cases htc : t = cur
        · subst htc
          have h1 : Nat.beq (y % 64) t = true := (nat_beq_iff _ _).mpr (by omega)
          have h2 : Nat.beq (x % 64) t = true := (nat_beq_iff _ _).mpr hct.symm
          simp only [spLookup, nat_mod_eq, nat_shr_eq, h1, h2, ite_true, hyv, hcur_lt, Nat.sub_self, List.getElem!_cons_zero]
        · have h1 : Nat.beq (y % 64) t = false := by
            cases h : Nat.beq (y % 64) t
            · rfl
            · have := (nat_beq_iff _ _).mp h; omega
          have h2 : Nat.beq (x % 64) t = false := by
            cases h : Nat.beq (x % 64) t
            · rfl
            · have := (nat_beq_iff _ _).mp h; omega
          simp only [spLookup, nat_mod_eq, h1, h2, Bool.false_eq_true, ite_false]
          rw [ih.2.2.1 t (by omega)]
          split_ifs with ht40
          · have hsub : t - cur = (t - (cur + 1)) + 1 := by omega
            rw [hsub]; rfl
          · rfl
      · intro t ht
        have h1 : Nat.beq (y % 64) t = false := by
          cases h : Nat.beq (y % 64) t
          · rfl
          · have := (nat_beq_iff _ _).mp h; omega
        simp only [spLookup, nat_mod_eq, h1, Bool.false_eq_true, ite_false]
        exact ih.2.2.2.1 t (by omega)
      · intro i hi
        cases i with
        | zero => simp [hyt]
        | succ i' =>
          simp only [List.length_cons] at hi
          exact ih.2.2.2.2 i' (Nat.lt_of_succ_lt_succ hi)
    · have hbeq : Nat.beq cur (x % 64) = false := by
        cases h : Nat.beq cur (x % 64)
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hct
      simp only [checkSpWRow, nat_mod_eq, nat_add_eq, hbeq, Bool.false_eq_true, ite_false] at hchk
      have hv_next : spRowValid (cur + 1) (x :: xs) = true := by
        simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
        exact ⟨⟨⟨⟨by omega, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
      have ih := checkSpWRow_spec ws (cur + 1) (x :: xs) (y :: ys) (by simp at hlen; omega) hv_next hchk
      refine ⟨ih.1, fun z hz => by have := ih.2.1 z hz; omega, ?_, ?_, ih.2.2.2.2⟩
      · intro t ht
        by_cases htc : t = cur
        · subst htc
          rw [ih.2.2.2.1 t (by omega)]
          have hsp0 : spLookup (x :: xs) t = 0 := spLookup_eq_zero_of_lt hv_next (by omega)
          simp [hsp0, hcur_lt]
        · rw [ih.2.2.1 t (by omega)]
          split_ifs with ht40
          · have hsub : t - cur = (t - (cur + 1)) + 1 := by omega
            rw [hsub]; rfl
          · rfl
      · intro t ht
        exact ih.2.2.2.1 t (by omega)

def spRowColsSorted (prev : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => prev ≤ x % 64 ∧ x % 64 < 40 ∧ spRowColsSorted (x % 64 + 1) xs

lemma spRowColsSorted_of_valid :
    ∀ {row : List ℕ} {prev : ℕ}, spRowValid prev row = true → spRowColsSorted prev row
  | [], _, _ => trivial
  | x :: xs, prev, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    exact ⟨hv.1.1.1.1, by omega, spRowColsSorted_of_valid hv.2⟩

lemma spRowColsSorted_of_same_cols :
    ∀ {r rw : List ℕ} {prev : ℕ},
      rw.length = r.length →
      (∀ i < rw.length, (rw[i]!) % 64 = (r[i]!) % 64) →
      spRowColsSorted prev r →
      spRowColsSorted prev rw
  | [], [], _, _, _, _ => trivial
  | a :: as, b :: bs, prev, hlen, hcols, ⟨h1, h2, h3⟩ => by
    have h0 : b % 64 = a % 64 := hcols 0 (by simp)
    refine ⟨by omega, by omega, ?_⟩
    rw [h0]
    exact spRowColsSorted_of_same_cols (by simpa using hlen)
      (fun i hi => hcols (i + 1) (by simp; omega)) h3
  | [], _ :: _, _, hlen, _, _ | _ :: _, [], _, hlen, _, _ => by simp at hlen

theorem checkSpWMat_spec (wb : List ℕ) (hwb : wb.length = 40) :
    ∀ (sp spw : List (List ℕ)),
      (∀ s < sp.length, spRowValid 0 (sp[s]!) = true) →
      checkSpWMat wb sp spw = true →
      spw.length = sp.length ∧
      ∀ s < sp.length,
        spRowColsSorted 0 (spw[s]!) ∧
        (∀ t < 40, spLookup (spw[s]!) t = wb[t]! * spLookup (sp[s]!) t)
  | [], [], _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | r :: rs, rw :: rws, hval, hchk => by
    simp only [checkSpWMat, Bool.and_eq_true] at hchk
    have hr0 := checkSpWRow_spec wb 0 r rw (by omega) (hval 0 (by simp)) hchk.1
    have ih := checkSpWMat_spec wb hwb rs rws (fun s hs => hval (s + 1) (by simp; omega)) hchk.2
    refine ⟨by simp [ih.1], fun s hs => ?_⟩
    cases s with
    | zero =>
      simp only [List.getElem!_cons_zero]
      refine ⟨spRowColsSorted_of_same_cols hr0.1 hr0.2.2.2.2 (spRowColsSorted_of_valid (hval 0 (by simp))),
              fun t ht => ?_⟩
      simpa [ht] using hr0.2.2.1 t (Nat.zero_le t)
    | succ s' =>
      simp only [List.length_cons] at hs
      simpa only [List.getElem!_cons_succ] using ih.2 s' (Nat.lt_of_succ_lt_succ hs)
  | [], _ :: _, _, hchk | _ :: _, [], _, hchk => by simp [checkSpWMat] at hchk


private lemma dotListGo_spec :
    ∀ (xs ys : List ℕ) (acc : ℕ), xs.length = ys.length →
      dotListGo xs ys acc = acc + ∑ i ∈ Finset.range xs.length, xs[i]! * ys[i]!
  | [], [], acc, _ => by simp [dotListGo]
  | a :: xs, b :: ys, acc, hlen => by
    simp only [dotListGo, nat_add_eq, nat_mul_eq, List.length_cons, Finset.sum_range_succ']
    rw [dotListGo_spec xs ys (acc + a * b) (by simpa using hlen)]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen => by simp at hlen

theorem dotList_spec {xs ys : List ℕ} (hlen : xs.length = ys.length) :
    dotList xs ys = ∑ i ∈ Finset.range xs.length, xs[i]! * ys[i]! := by
  simpa [dotList] using dotListGo_spec xs ys 0 hlen

private lemma wDotListGo_spec :
    ∀ (ws xs ys : List ℕ) (acc : ℕ), ws.length = xs.length → xs.length = ys.length →
      wDotListGo ws xs ys acc = acc + ∑ i ∈ Finset.range ws.length, ws[i]! * xs[i]! * ys[i]!
  | [], [], [], acc, _, _ => by simp [wDotListGo]
  | w :: ws, a :: xs, b :: ys, acc, h1, h2 => by
    simp only [wDotListGo, nat_add_eq, nat_mul_eq, List.length_cons, Finset.sum_range_succ']
    rw [wDotListGo_spec ws xs ys (acc + w * a * b) (by simpa using h1) (by simpa using h2)]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
  | [], _ :: _, _, _, h1, _ | _ :: _, [], _, _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2 | [], [], _ :: _, _, _, h2 => by simp at h2

theorem wDotList_spec {ws xs ys : List ℕ} (h1 : ws.length = xs.length) (h2 : xs.length = ys.length) :
    wDotList ws xs ys = ∑ i ∈ Finset.range ws.length, ws[i]! * xs[i]! * ys[i]! := by
  simpa [wDotList] using wDotListGo_spec ws xs ys 0 h1 h2

theorem vecAdd_spec :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (vecAdd xs ys).length = xs.length ∧
      ∀ i < xs.length, (vecAdd xs ys)[i]! = xs[i]! + ys[i]!
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | a :: xs, b :: ys, hlen => by
    have ih := vecAdd_spec xs ys (by simpa using hlen)
    refine ⟨by simp [vecAdd, ih.1], fun i hi => ?_⟩
    cases i with
    | zero => simp [vecAdd]
    | succ i' =>
      simp only [List.length_cons] at hi
      simpa [vecAdd] using ih.2 i' (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, hlen | _ :: _, [], hlen => by simp at hlen

private lemma spRowDot_spec :
    ∀ (vs : List ℕ) (cur : ℕ) (row : List ℕ) (acc : ℕ),
      cur + vs.length = 40 →
      spRowValid cur row = true →
      spRowDot cur row vs acc =
        acc + ∑ j ∈ Finset.range vs.length, spLookup row (cur + j) * vs[j]!
  | [], cur, row, acc, _, _ => by cases row <;> simp [spRowDot]
  | v :: vs, cur, [], acc, _, _ => by simp [spRowDot, spLookup]
  | v :: vs, cur, x :: xs, acc, hlen, hv => by
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hv
    by_cases hct : cur = x % 64
    · have hbeq : Nat.beq cur (x % 64) = true := (nat_beq_iff _ _).mpr hct
      have hbeq' : Nat.beq (x % 64) cur = true := (nat_beq_iff _ _).mpr hct.symm
      have hv_xs : spRowValid (cur + 1) xs = true := by rw [← hct] at hv; exact hv.2
      have ih := spRowDot_spec vs (cur + 1) xs (acc + (x >>> 6) * v) (by simp at hlen; omega) hv_xs
      have hstep : spRowDot cur (x :: xs) (v :: vs) acc =
          spRowDot (cur + 1) xs vs (acc + (x >>> 6) * v) := by
        simp only [spRowDot, nat_mod_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, hbeq, ite_true]
      have hsp0 : spLookup (x :: xs) cur = x >>> 6 := by
        simp only [spLookup, nat_mod_eq, nat_shr_eq, hbeq', ite_true]
      rw [hstep, ih, List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero, List.getElem!_cons_zero]
      rw [hsp0]
      have hcong : ∑ j ∈ Finset.range vs.length, spLookup (x :: xs) (cur + (j + 1)) * (v :: vs)[j + 1]! =
          ∑ j ∈ Finset.range vs.length, spLookup xs ((cur + 1) + j) * vs[j]! := by
        apply Finset.sum_congr rfl; intro j _
        have hne : Nat.beq (x % 64) (cur + (j + 1)) = false := by
          cases h : Nat.beq (x % 64) (cur + (j + 1))
          · rfl
          · have := (nat_beq_iff _ _).mp h; omega
        have hlu : spLookup (x :: xs) (cur + (j + 1)) = spLookup xs ((cur + 1) + j) := by
          conv_lhs => unfold spLookup
          rw [nat_mod_eq]
          split_ifs with h
          · rw [hne] at h; exact absurd h (by decide)
          · rw [show cur + (j + 1) = (cur + 1) + j by omega]
        rw [hlu, List.getElem!_cons_succ]
      rw [hcong]; ring
    · have hbeq : Nat.beq cur (x % 64) = false := by
        cases h : Nat.beq cur (x % 64)
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hct
      have hv_next : spRowValid (cur + 1) (x :: xs) = true := by
        simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
        exact ⟨⟨⟨⟨by omega, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
      have ih := spRowDot_spec vs (cur + 1) (x :: xs) acc (by simp at hlen; omega) hv_next
      have hstep : spRowDot cur (x :: xs) (v :: vs) acc =
          spRowDot (cur + 1) (x :: xs) vs acc := by
        simp only [spRowDot, nat_mod_eq, nat_add_eq, hbeq, Bool.false_eq_true, ite_false]
      rw [hstep, ih, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      have hsp0 : spLookup (x :: xs) cur = 0 := spLookup_eq_zero_of_lt hv_next (by omega)
      simp only [List.getElem!_cons_zero, hsp0, zero_mul, add_zero]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show cur + (j + 1) = (cur + 1) + j by omega]; rfl

private lemma spBilinearGo_spec (rhs : List ℕ) (hrhs : rhs.length = 40) :
    ∀ (lhs : List ℕ) (sp : List (List ℕ)) (acc : ℕ),
      lhs.length = sp.length →
      (∀ s < sp.length, spRowValid 0 (sp[s]!) = true) →
      spBilinearGo rhs lhs sp acc =
        acc + ∑ s ∈ Finset.range sp.length,
          lhs[s]! * ∑ t ∈ Finset.range 40, spLookup (sp[s]!) t * rhs[t]!
  | [], [], acc, _, _ => by simp [spBilinearGo]
  | l :: ls, r :: rs, acc, hlen, hval => by
    have hr := spRowDot_spec rhs 0 r 0 (by omega) (hval 0 (by simp))
    simp only [zero_add, hrhs] at hr
    have ih := spBilinearGo_spec rhs hrhs ls rs (acc + l * spRowDot 0 r rhs 0)
      (by simpa using hlen) (fun s hs => hval (s + 1) (by simp; omega))
    have hstep : spBilinearGo rhs (l :: ls) (r :: rs) acc =
        spBilinearGo rhs ls rs (acc + l * spRowDot 0 r rhs 0) := rfl
    rw [hstep, ih, hr]
    conv_rhs => rw [List.length_cons, Finset.sum_range_succ']
    have h0 : (l :: ls)[0]! * ∑ t ∈ Finset.range 40, spLookup ((r :: rs)[0]!) t * rhs[t]! =
        l * ∑ t ∈ Finset.range 40, spLookup r t * rhs[t]! := rfl
    have hs : ∑ k ∈ Finset.range rs.length,
          (l :: ls)[k + 1]! * ∑ t ∈ Finset.range 40, spLookup ((r :: rs)[k + 1]!) t * rhs[t]! =
        ∑ k ∈ Finset.range rs.length,
          ls[k]! * ∑ t ∈ Finset.range 40, spLookup (rs[k]!) t * rhs[t]! := by
      apply Finset.sum_congr rfl; intro k _; rfl
    rw [h0, hs]; ring
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen

theorem spBilinear_spec {lhs rhs : List ℕ} {sp : List (List ℕ)}
    (hlhs : lhs.length = 40) (hrhs : rhs.length = 40) (hsp : sp.length = 40)
    (hval : ∀ s < 40, spRowValid 0 (sp[s]!) = true) :
    spBilinear lhs sp rhs =
      ∑ s ∈ Finset.range 40, ∑ t ∈ Finset.range 40,
        lhs[s]! * spLookup (sp[s]!) t * rhs[t]! := by
  have h := spBilinearGo_spec rhs hrhs lhs sp 0 (by omega) (fun s hs => hval s (by omega))
  simp only [spBilinear, forceNatList_eq, hsp, zero_add] at h ⊢
  rw [h]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  ring

end RamseyK4Certs
