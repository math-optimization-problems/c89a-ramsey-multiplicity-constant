module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import RamseyK4Certs.WitnessSpec


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators
open RamseyK4Certs.WitnessData
open RamseyK4Certs.Eval.LowerMacro


private def checkNbRow (a : Nat) : Nat → List Nat → Bool
  | 0, [] => true
  | j + 1, ys =>
    let b := Nat.sub 191 j
    if isFrac a b then
      match ys with
      | y :: ys' => Nat.beq y b && checkNbRow a j ys'
      | [] => false
    else checkNbRow a j ys
  | _, _ => false

private def checkNbAll : Nat → Bool
  | 0 => true
  | k + 1 => checkNbRow (Nat.sub 191 k) 192 (nb_list (Nat.sub 191 k)) && checkNbAll k

private theorem thm_checkNbAll : checkNbAll 192 = true := by decide +kernel

private lemma checkNbRow_spec (a : ℕ) :
    ∀ (k : ℕ) (xs : List ℕ), k ≤ 192 → checkNbRow a k xs = true →
      xs.Pairwise (· < ·) ∧
      (∀ b ∈ xs, 192 - k ≤ b ∧ b < 192) ∧
      (∀ b, 192 - k ≤ b → b < 192 → (b ∈ xs ↔ isFrac a b = true))
  | 0, [], _, _ => ⟨List.Pairwise.nil, fun _ h => absurd h (by simp), fun _ h1 h2 => by omega⟩
  | 0, _ :: _, _, h => by simp [checkNbRow] at h
  | k + 1, xs, hle, hchk => by
    simp only [checkNbRow] at hchk
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    rw [h192] at hchk
    by_cases hf : isFrac a (192 - (k + 1)) = true
    · simp only [hf, ↓reduceIte] at hchk
      rcases xs with _ | ⟨y, ys⟩
      · simp at hchk
      · simp only [Bool.and_eq_true, nat_beq_iff] at hchk
        rcases hchk with ⟨hy, hrest⟩
        subst hy
        have ih := checkNbRow_spec a k ys (by omega) hrest
        refine ⟨List.pairwise_cons.mpr ⟨fun z hz => by have := ih.2.1 z hz; omega, ih.1⟩, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := ih.2.1 b hb'; omega
        · intro b hlo hhi
          by_cases hbeq : b = 192 - (k + 1)
          · subst hbeq; exact ⟨fun _ => hf, fun _ => by simp⟩
          · simp only [List.mem_cons, hbeq, false_or]
            exact ih.2.2 b (by omega) hhi
    · have hff : isFrac a (192 - (k + 1)) = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_eq_true, ↓reduceIte] at hchk
      have ih := checkNbRow_spec a k xs (by omega) hchk
      refine ⟨ih.1, fun b hb => by have := ih.2.1 b hb; omega, fun b hlo hhi => ?_⟩
      by_cases hbeq : b = 192 - (k + 1)
      · subst hbeq
        constructor
        · intro hmem; have := ih.2.1 _ hmem; omega
        · intro htr; exact absurd htr hf
      · exact ih.2.2 b (by omega) hhi

private lemma checkNbAll_spec :
    ∀ k ≤ 192, checkNbAll k = true →
      ∀ i < k,
        let a := 192 - k + i
        (nb_list a).Pairwise (· < ·) ∧
        (∀ b ∈ nb_list a, b < 192) ∧
        (∀ b < 192, b ∈ nb_list a ↔ isFrac a b = true)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hle, hchk, i, hi => by
    simp only [checkNbAll, Bool.and_eq_true] at hchk
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    rw [h192] at hchk
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      have h := checkNbRow_spec (192 - (k + 1)) 192 (nb_list (192 - (k + 1))) le_rfl hchk.1
      exact ⟨h.1, fun b hb => (h.2.1 b hb).2, fun b hb => h.2.2 b (Nat.zero_le _) hb⟩
    | succ i' =>
      have hidx : 192 - (k + 1) + (i' + 1) = 192 - k + i' := by omega
      rw [hidx]
      exact checkNbAll_spec k (by omega) hchk.2 i' (Nat.lt_of_succ_lt_succ hi)

theorem nb_list_spec (a : ℕ) (ha : a < 192) :
    (nb_list a).Pairwise (· < ·) ∧
    (∀ b ∈ nb_list a, b < 192) ∧
    (∀ b < 192, b ∈ nb_list a ↔ isFrac a b = true) := by
  simpa using checkNbAll_spec 192 le_rfl thm_checkNbAll a ha


lemma fwDirLocal_eq_fwDir (a b : ℕ) : fwDirLocal a b = fwDir a b := rfl

lemma Fb89a_eq_zero_of_not_frac (a b : Fin 192) (s t : Fin 40) (hf : isFrac a.val b.val = false) :
    Fb89a a b s t = 0 := by
  simp [Fb89a, hf]

theorem directed_tables_spec (a b : Fin 192) (hf : isFrac a.val b.val = true) :
    (pADir a.val b.val).length = 40 ∧
    (pCDir a.val b.val).length = 40 ∧
    (fwDir a.val b.val).length = 40 ∧
    (∀ (s : ℕ) (hs : s < 40), (pADir a.val b.val)[s]! =
      polyEval B71 40 (fun t => if ht : t < 40 then Fb89a a b ⟨s, hs⟩ ⟨t, ht⟩ else 0)) ∧
    (∀ (u : ℕ) (hu : u < 40), (pCDir a.val b.val)[u]! =
      polyEval B71 40 (fun j =>
        if hj : 39 - j < 40 then w89a a ⟨39 - j, hj⟩ * Fb89a a b ⟨39 - j, hj⟩ ⟨u, hu⟩ else 0)) ∧
    (∀ s : Fin 40, (fwDir a.val b.val)[s.val]! = fwSum w89a Fb89a a b s) ∧
    s1Dir a.val b.val = s1Sum w89a Fb89a a b := by
  have hmg := macro_graph_props a.val b.val a.isLt b.isLt
  have hne : a.val ≠ b.val := by
    intro heq; have hd := hmg.2.2.1 heq; rw [hf] at hd; exact Bool.false_ne_true hd.1.symm
  by_cases hlt : a.val < b.val
  · have hble : Nat.ble (Nat.add a.val 1) b.val = true := (nat_ble_iff _ _).mpr hlt
    have he := hmg.2.2.2.2 hlt hf
    have hcert := all_blocks_certified (edgeId a.val b.val) he.1
    rw [he.2] at hcert; dsimp only at hcert
    have hsp := certBlockFull_spec (W_q a.val) (W_q b.val)
      (W_q_spec a.val a.isLt).1 (W_q_spec b.val b.isLt).1 _ _ _ _ _ _ _ hcert
    have hee := edgeEnds_spec (edgeId a.val b.val) he.1
    rw [he.2] at hee; dsimp only at hee
    simp only [pADir, pCDir, fwDir, s1Dir, hble, ite_true]
    have hF : ∀ (s t : Fin 40), Fb89a a b s t = spLookup ((spBlock (edgeId a.val b.val))[s.val]!) t.val := by
      intro s t; simp [Fb89a, hf, hlt]
    refine ⟨hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [hsp.2.2.2.2.2.2.2.2.2.1 s hs]
      unfold polyEval; apply Finset.sum_congr rfl; intro t ht
      have ht' := Finset.mem_range.mp ht
      simp only [ht', dite_true, hF ⟨s, hs⟩ ⟨t, ht'⟩]
    · intro u hu
      rw [hsp.2.2.2.2.2.2.2.2.2.2.2.1 u hu]
      unfold polyEval; apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      have hj40 : 39 - j < 40 := by omega
      simp only [hj40, dite_true, w89a, hF ⟨39 - j, hj40⟩ ⟨u, hu⟩]
    · intro s
      rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s.val s.isLt, ← Fin.sum_univ_eq_sum_range]
      unfold fwSum
      apply Finset.sum_congr rfl; intro t _
      simp only [w89a, hF s t]
    · rw [hee.2.2.2.2, dotList_spec (by rw [(W_q_spec a.val a.isLt).1, hsp.2.2.2.2.2.1]),
          (W_q_spec a.val a.isLt).1, ← Fin.sum_univ_eq_sum_range]
      unfold s1Sum
      apply Finset.sum_congr rfl; intro s _
      simp only [w89a]
      apply congrArg ((W_q a.val)[s.val]! * ·)
      rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s.val s.isLt, ← Fin.sum_univ_eq_sum_range]
      unfold fwSum
      apply Finset.sum_congr rfl; intro t _
      simp only [w89a, hF s t]
  · have hgt : b.val < a.val := by omega
    have hble : Nat.ble (Nat.add a.val 1) b.val = false := by
      cases h : Nat.ble (Nat.add a.val 1) b.val with
      | false => rfl
      | true => have h1 := (nat_ble_iff _ _).mp h; rw [nat_add_eq] at h1; omega
    have hf' : isFrac b.val a.val = true := by rw [← hmg.2.1]; exact hf
    have he := (macro_graph_props b.val a.val b.isLt a.isLt).2.2.2.2 hgt hf'
    have hcert := all_blocks_certified (edgeId b.val a.val) he.1
    rw [he.2] at hcert; dsimp only at hcert
    have hsp := certBlockFull_spec (W_q b.val) (W_q a.val)
      (W_q_spec b.val b.isLt).1 (W_q_spec a.val a.isLt).1 _ _ _ _ _ _ _ hcert
    have hee := edgeEnds_spec (edgeId b.val a.val) he.1
    rw [he.2] at hee; dsimp only at hee
    simp only [pADir, pCDir, fwDir, s1Dir, hble, Bool.false_eq_true, ite_false]
    have hF : ∀ (s t : Fin 40), Fb89a a b s t = spLookup ((spBlock (edgeId b.val a.val))[t.val]!) s.val := by
      intro s t; simp [Fb89a, hf, hlt]
    refine ⟨hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [hsp.2.2.2.2.2.2.2.2.2.2.1 s hs]
      unfold polyEval; apply Finset.sum_congr rfl; intro t ht
      have ht' := Finset.mem_range.mp ht
      simp only [ht', dite_true, hF ⟨s, hs⟩ ⟨t, ht'⟩]
    · intro u hu
      rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu]
      unfold polyEval; apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      have hj40 : 39 - j < 40 := by omega
      simp only [hj40, dite_true, w89a, hF ⟨39 - j, hj40⟩ ⟨u, hu⟩]
    · intro s
      rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s.val s.isLt, ← Fin.sum_univ_eq_sum_range]
      unfold fwSum
      apply Finset.sum_congr rfl; intro t _
      simp only [w89a, hF s t]
    · rw [hee.2.2.2.2, dotList_spec (by rw [(W_q_spec b.val b.isLt).1, hsp.2.2.2.2.2.1]),
          (W_q_spec b.val b.isLt).1, ← Fin.sum_univ_eq_sum_range]
      unfold s1Sum fwSum
      have hsym_s1 : ∑ s : Fin 40, w89a a s * ∑ t : Fin 40, w89a b t * Fb89a a b s t =
          ∑ t : Fin 40, w89a b t * ∑ s : Fin 40, w89a a s * Fb89a a b s t := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro s _; ring
      rw [hsym_s1]
      apply Finset.sum_congr rfl; intro t _
      simp only [w89a]
      apply congrArg ((W_q b.val)[t.val]! * ·)
      rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t.val t.isLt, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro s _
      simp only [hF s t]


def allCeEdges : List Nat :=
  BlockCert00.ceEdges ++ BlockCert01.ceEdges ++ BlockCert02.ceEdges ++ BlockCert03.ceEdges ++
  BlockCert04.ceEdges ++ BlockCert05.ceEdges ++ BlockCert06.ceEdges ++ BlockCert07.ceEdges ++
  BlockCert08.ceEdges ++ BlockCert09.ceEdges ++ BlockCert10.ceEdges ++ BlockCert11.ceEdges ++
  BlockCert12.ceEdges ++ BlockCert13.ceEdges ++ BlockCert14.ceEdges ++ BlockCert15.ceEdges

def allSpwEdges : List Nat :=
  BlockCert00.spwEdges ++ BlockCert01.spwEdges ++ BlockCert02.spwEdges ++ BlockCert03.spwEdges ++
  BlockCert04.spwEdges ++ BlockCert05.spwEdges ++ BlockCert06.spwEdges ++ BlockCert07.spwEdges ++
  BlockCert08.spwEdges ++ BlockCert09.spwEdges ++ BlockCert10.spwEdges ++ BlockCert11.spwEdges ++
  BlockCert12.spwEdges ++ BlockCert13.spwEdges ++ BlockCert14.spwEdges ++ BlockCert15.spwEdges

private lemma list_all_extract (f : ℕ → Bool) (g : List ℕ → Bool)
    (hstep : ∀ x xs, g (x :: xs) = (f x && g xs)) :
    ∀ xs : List ℕ, g xs = true → ∀ e ∈ xs, f e = true
  | [], _, _, h => absurd h (by simp)
  | x :: xs, hchk, e, hmem => by
    rw [hstep, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hchk.1
    · exact list_all_extract f g hstep xs hchk.2 e hmem'

private def checkInRange (lo hi : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun e => Nat.ble lo e && Nat.ble (Nat.add e 1) hi

private lemma checkInRange_spec {lo hi : ℕ} {xs : List ℕ} (h : checkInRange lo hi xs = true) :
    ∀ e ∈ xs, lo ≤ e ∧ e < hi := by
  intro e he
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, nat_ble_iff, nat_add_eq] at h1
  omega

private theorem thm_ce_ranges :
    checkInRange 0 78 BlockCert00.ceEdges && checkInRange 78 156 BlockCert01.ceEdges &&
    checkInRange 156 234 BlockCert02.ceEdges && checkInRange 234 312 BlockCert03.ceEdges &&
    checkInRange 312 390 BlockCert04.ceEdges && checkInRange 390 468 BlockCert05.ceEdges &&
    checkInRange 468 546 BlockCert06.ceEdges && checkInRange 546 624 BlockCert07.ceEdges &&
    checkInRange 624 702 BlockCert08.ceEdges && checkInRange 702 780 BlockCert09.ceEdges &&
    checkInRange 780 858 BlockCert10.ceEdges && checkInRange 858 936 BlockCert11.ceEdges &&
    checkInRange 936 1014 BlockCert12.ceEdges && checkInRange 1014 1092 BlockCert13.ceEdges &&
    checkInRange 1092 1170 BlockCert14.ceEdges && checkInRange 1170 1248 BlockCert15.ceEdges = true := by
  decide +kernel

private theorem thm_spw_ranges :
    checkInRange 0 78 BlockCert00.spwEdges && checkInRange 78 156 BlockCert01.spwEdges &&
    checkInRange 156 234 BlockCert02.spwEdges && checkInRange 234 312 BlockCert03.spwEdges &&
    checkInRange 312 390 BlockCert04.spwEdges && checkInRange 390 468 BlockCert05.spwEdges &&
    checkInRange 468 546 BlockCert06.spwEdges && checkInRange 546 624 BlockCert07.spwEdges &&
    checkInRange 624 702 BlockCert08.spwEdges && checkInRange 702 780 BlockCert09.spwEdges &&
    checkInRange 780 858 BlockCert10.spwEdges && checkInRange 858 936 BlockCert11.spwEdges &&
    checkInRange 936 1014 BlockCert12.spwEdges && checkInRange 1014 1092 BlockCert13.spwEdges &&
    checkInRange 1092 1170 BlockCert14.spwEdges && checkInRange 1170 1248 BlockCert15.spwEdges = true := by
  decide +kernel

theorem all_fce_certified (e : ℕ) (he : e ∈ allCeEdges) :
    e < 1248 ∧ checkFce96 (spBlock e) (fce96 e) = true := by
  have hble_t : ∀ a b : ℕ, a ≤ b → Nat.ble a b = true := fun a b h => (nat_ble_iff a b).mpr h
  have hble_f : ∀ a b : ℕ, b < a → Nat.ble a b = false := fun a b h => by
    cases h' : Nat.ble a b with
    | false => rfl
    | true => exact absurd ((nat_ble_iff a b).mp h') (by omega)
  have hr := thm_ce_ranges
  simp only [Bool.and_eq_true] at hr
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, r10⟩, r11⟩, r12⟩, r13⟩, r14⟩, r15⟩
  unfold allCeEdges at he
  simp only [List.mem_append] at he
  rcases he with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · have ⟨h1, h2⟩ := checkInRange_spec r0 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_t e 155 (by omega), hble_t e 77 (by omega)] using
      list_all_extract _ BlockCert00.certFceList (fun _ _ => rfl) BlockCert00.ceEdges BlockCert00.cert_fce_00 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r1 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_t e 155 (by omega), hble_f e 77 (by omega)] using
      list_all_extract _ BlockCert01.certFceList (fun _ _ => rfl) BlockCert01.ceEdges BlockCert01.cert_fce_01 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r2 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_f e 155 (by omega), hble_t e 233 (by omega)] using
      list_all_extract _ BlockCert02.certFceList (fun _ _ => rfl) BlockCert02.ceEdges BlockCert02.cert_fce_02 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r3 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_f e 155 (by omega), hble_f e 233 (by omega)] using
      list_all_extract _ BlockCert03.certFceList (fun _ _ => rfl) BlockCert03.ceEdges BlockCert03.cert_fce_03 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r4 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_t e 467 (by omega), hble_t e 389 (by omega)] using
      list_all_extract _ BlockCert04.certFceList (fun _ _ => rfl) BlockCert04.ceEdges BlockCert04.cert_fce_04 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r5 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_t e 467 (by omega), hble_f e 389 (by omega)] using
      list_all_extract _ BlockCert05.certFceList (fun _ _ => rfl) BlockCert05.ceEdges BlockCert05.cert_fce_05 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r6 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 (by omega)] using
      list_all_extract _ BlockCert06.certFceList (fun _ _ => rfl) BlockCert06.ceEdges BlockCert06.cert_fce_06 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r7 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)] using
      list_all_extract _ BlockCert07.certFceList (fun _ _ => rfl) BlockCert07.ceEdges BlockCert07.cert_fce_07 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r8 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_t e 779 (by omega), hble_t e 701 (by omega)] using
      list_all_extract _ BlockCert08.certFceList (fun _ _ => rfl) BlockCert08.ceEdges BlockCert08.cert_fce_08 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r9 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_t e 779 (by omega), hble_f e 701 (by omega)] using
      list_all_extract _ BlockCert09.certFceList (fun _ _ => rfl) BlockCert09.ceEdges BlockCert09.cert_fce_09 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r10 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_f e 779 (by omega), hble_t e 857 (by omega)] using
      list_all_extract _ BlockCert10.certFceList (fun _ _ => rfl) BlockCert10.ceEdges BlockCert10.cert_fce_10 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r11 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_f e 779 (by omega), hble_f e 857 (by omega)] using
      list_all_extract _ BlockCert11.certFceList (fun _ _ => rfl) BlockCert11.ceEdges BlockCert11.cert_fce_11 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r12 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 (by omega), hble_t e 1013 (by omega)] using
      list_all_extract _ BlockCert12.certFceList (fun _ _ => rfl) BlockCert12.ceEdges BlockCert12.cert_fce_12 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r13 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 (by omega), hble_f e 1013 (by omega)] using
      list_all_extract _ BlockCert13.certFceList (fun _ _ => rfl) BlockCert13.ceEdges BlockCert13.cert_fce_13 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r14 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 (by omega)] using
      list_all_extract _ BlockCert14.certFceList (fun _ _ => rfl) BlockCert14.ceEdges BlockCert14.cert_fce_14 e h
  · have ⟨h1, h2⟩ := checkInRange_spec r15 e h
    refine ⟨by omega, ?_⟩
    simpa [spBlock, fce96, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)] using
      list_all_extract _ BlockCert15.certFceList (fun _ _ => rfl) BlockCert15.ceEdges BlockCert15.cert_fce_15 e h

theorem all_spw_certified (e : ℕ) (he : e ∈ allSpwEdges) :
    e < 1248 ∧ checkSpWMat (W_q (edgeEnds e).2) (spBlock e) (spW e) = true := by
  have hble_t : ∀ a b : ℕ, a ≤ b → Nat.ble a b = true := fun a b h => (nat_ble_iff a b).mpr h
  have hble_f : ∀ a b : ℕ, b < a → Nat.ble a b = false := fun a b h => by
    cases h' : Nat.ble a b with
    | false => rfl
    | true => exact absurd ((nat_ble_iff a b).mp h') (by omega)
  have hfin : ∀ (spG : ℕ → List (List ℕ)) (swG : ℕ → List (List ℕ)),
      spBlock e = spG e → spW e = swG e →
      (match edgeEnds e with | (_, b) => checkSpWMat (W_q b) (spG e) (swG e)) = true →
      checkSpWMat (W_q (edgeEnds e).2) (spBlock e) (spW e) = true := by
    intro spG swG h1 h2 hm; rw [h1, h2]; rcases hp : edgeEnds e with ⟨a, b⟩; simpa [hp] using hm
  have hr := thm_spw_ranges
  simp only [Bool.and_eq_true] at hr
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, r10⟩, r11⟩, r12⟩, r13⟩, r14⟩, r15⟩
  unfold allSpwEdges at he
  simp only [List.mem_append] at he
  rcases he with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · have ⟨h1, h2⟩ := checkInRange_spec r0 e h
    exact ⟨by omega, hfin SpBlock00.get PackK4_00.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_t e 155 (by omega), hble_t e 77 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_t e 155 (by omega), hble_t e 77 (by omega)])
      (list_all_extract _ BlockCert00.certSpWList (fun _ _ => rfl) BlockCert00.spwEdges BlockCert00.cert_spw_00 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r1 e h
    exact ⟨by omega, hfin SpBlock01.get PackK4_01.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_t e 155 (by omega), hble_f e 77 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_t e 155 (by omega), hble_f e 77 (by omega)])
      (list_all_extract _ BlockCert01.certSpWList (fun _ _ => rfl) BlockCert01.spwEdges BlockCert01.cert_spw_01 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r2 e h
    exact ⟨by omega, hfin SpBlock02.get PackK4_02.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_f e 155 (by omega), hble_t e 233 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_f e 155 (by omega), hble_t e 233 (by omega)])
      (list_all_extract _ BlockCert02.certSpWList (fun _ _ => rfl) BlockCert02.spwEdges BlockCert02.cert_spw_02 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r3 e h
    exact ⟨by omega, hfin SpBlock03.get PackK4_03.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_f e 155 (by omega), hble_f e 233 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_t e 311 (by omega), hble_f e 155 (by omega), hble_f e 233 (by omega)])
      (list_all_extract _ BlockCert03.certSpWList (fun _ _ => rfl) BlockCert03.spwEdges BlockCert03.cert_spw_03 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r4 e h
    exact ⟨by omega, hfin SpBlock04.get PackK4_04.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_t e 467 (by omega), hble_t e 389 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_t e 467 (by omega), hble_t e 389 (by omega)])
      (list_all_extract _ BlockCert04.certSpWList (fun _ _ => rfl) BlockCert04.spwEdges BlockCert04.cert_spw_04 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r5 e h
    exact ⟨by omega, hfin SpBlock05.get PackK4_05.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_t e 467 (by omega), hble_f e 389 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_t e 467 (by omega), hble_f e 389 (by omega)])
      (list_all_extract _ BlockCert05.certSpWList (fun _ _ => rfl) BlockCert05.spwEdges BlockCert05.cert_spw_05 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r6 e h
    exact ⟨by omega, hfin SpBlock06.get PackK4_06.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 (by omega)])
      (list_all_extract _ BlockCert06.certSpWList (fun _ _ => rfl) BlockCert06.spwEdges BlockCert06.cert_spw_06 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r7 e h
    exact ⟨by omega, hfin SpBlock07.get PackK4_07.getSpW
      (by simp [spBlock, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)])
      (by simp [spW, hble_t e 623 (by omega), hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)])
      (list_all_extract _ BlockCert07.certSpWList (fun _ _ => rfl) BlockCert07.spwEdges BlockCert07.cert_spw_07 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r8 e h
    exact ⟨by omega, hfin SpBlock08.get PackK4_08.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_t e 779 (by omega), hble_t e 701 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_t e 779 (by omega), hble_t e 701 (by omega)])
      (list_all_extract _ BlockCert08.certSpWList (fun _ _ => rfl) BlockCert08.spwEdges BlockCert08.cert_spw_08 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r9 e h
    exact ⟨by omega, hfin SpBlock09.get PackK4_09.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_t e 779 (by omega), hble_f e 701 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_t e 779 (by omega), hble_f e 701 (by omega)])
      (list_all_extract _ BlockCert09.certSpWList (fun _ _ => rfl) BlockCert09.spwEdges BlockCert09.cert_spw_09 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r10 e h
    exact ⟨by omega, hfin SpBlock10.get PackK4_10.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_f e 779 (by omega), hble_t e 857 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_f e 779 (by omega), hble_t e 857 (by omega)])
      (list_all_extract _ BlockCert10.certSpWList (fun _ _ => rfl) BlockCert10.spwEdges BlockCert10.cert_spw_10 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r11 e h
    exact ⟨by omega, hfin SpBlock11.get PackK4_11.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_f e 779 (by omega), hble_f e 857 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_t e 935 (by omega), hble_f e 779 (by omega), hble_f e 857 (by omega)])
      (list_all_extract _ BlockCert11.certSpWList (fun _ _ => rfl) BlockCert11.spwEdges BlockCert11.cert_spw_11 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r12 e h
    exact ⟨by omega, hfin SpBlock12.get PackK4_12.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 (by omega), hble_t e 1013 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 (by omega), hble_t e 1013 (by omega)])
      (list_all_extract _ BlockCert12.certSpWList (fun _ _ => rfl) BlockCert12.spwEdges BlockCert12.cert_spw_12 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r13 e h
    exact ⟨by omega, hfin SpBlock13.get PackK4_13.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 (by omega), hble_f e 1013 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 (by omega), hble_f e 1013 (by omega)])
      (list_all_extract _ BlockCert13.certSpWList (fun _ _ => rfl) BlockCert13.spwEdges BlockCert13.cert_spw_13 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r14 e h
    exact ⟨by omega, hfin SpBlock14.get PackK4_14.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 (by omega)])
      (list_all_extract _ BlockCert14.certSpWList (fun _ _ => rfl) BlockCert14.spwEdges BlockCert14.cert_spw_14 e h)⟩
  · have ⟨h1, h2⟩ := checkInRange_spec r15 e h
    exact ⟨by omega, hfin SpBlock15.get PackK4_15.getSpW
      (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)])
      (by simp [spW, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)])
      (list_all_extract _ BlockCert15.certSpWList (fun _ _ => rfl) BlockCert15.spwEdges BlockCert15.cert_spw_15 e h)⟩

end RamseyK4Certs
