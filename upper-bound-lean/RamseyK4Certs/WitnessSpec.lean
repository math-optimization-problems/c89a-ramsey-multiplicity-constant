module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import RamseyK4Certs.WeightedGraphonDef
public import RamseyK4Certs.Subgraph11
public import RamseyK4Certs.MacroCombinatorics
public import RamseyK4Certs.KernelSoundnessBlocks
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.DataDispatch
public import RamseyK4Certs.WitnessData.BlockCert00
public import RamseyK4Certs.WitnessData.BlockCert01
public import RamseyK4Certs.WitnessData.BlockCert02
public import RamseyK4Certs.WitnessData.BlockCert03
public import RamseyK4Certs.WitnessData.BlockCert04
public import RamseyK4Certs.WitnessData.BlockCert05
public import RamseyK4Certs.WitnessData.BlockCert06
public import RamseyK4Certs.WitnessData.BlockCert07
public import RamseyK4Certs.WitnessData.BlockCert08
public import RamseyK4Certs.WitnessData.BlockCert09
public import RamseyK4Certs.WitnessData.BlockCert10
public import RamseyK4Certs.WitnessData.BlockCert11
public import RamseyK4Certs.WitnessData.BlockCert12
public import RamseyK4Certs.WitnessData.BlockCert13
public import RamseyK4Certs.WitnessData.BlockCert14
public import RamseyK4Certs.WitnessData.BlockCert15
public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.KernelSoundnessEGDiag


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators
open RamseyK4Certs.WitnessData
open RamseyK4Certs.Eval.LowerMacro


private lemma sumListNat_spec :
    ∀ (xs : List ℕ) (acc : ℕ),
      (sumListNat xs acc).2 = acc + ∑ i ∈ Finset.range xs.length, xs[i]! ∧
      ((sumListNat xs acc).1 = true ↔ ∀ i < xs.length, xs[i]! ≤ 100000)
  | [], acc => by simp [Eval.LowerChecks.sumListNat]
  | x :: xs, acc => by
    have ih := sumListNat_spec xs (Nat.add acc x)
    simp only [Eval.LowerChecks.sumListNat, Bool.and_eq_true, nat_ble_iff, List.length_cons, Finset.sum_range_succ']
    refine ⟨?_, ?_⟩
    · rw [ih.1]; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; change acc + x + _ = _; ring
    · rw [ih.2]
      constructor
      · rintro ⟨hrest, hx⟩ i hi
        cases i with
        | zero => simpa using hx
        | succ i' => exact hrest i' (Nat.lt_of_succ_lt_succ hi)
      · intro hall
        exact ⟨fun i hi => hall (i + 1) (Nat.succ_lt_succ hi), by simpa using hall 0 (Nat.zero_lt_succ _)⟩

private lemma checkWeights_spec :
    ∀ (k acc : ℕ), k ≤ 192 → checkWeights k acc = true →
      acc + ∑ i ∈ Finset.range k, W_macro (192 - k + i) = W_TOT ∧
      ∀ i < k, (W_q (192 - k + i)).length = 40 ∧
        W_macro (192 - k + i) = ∑ s ∈ Finset.range 40, (W_q (192 - k + i))[s]! ∧
        ∀ s < 40, (W_q (192 - k + i))[s]! ≤ 100000
  | 0, acc, _, h => by
    simp only [Eval.LowerChecks.checkWeights, nat_beq_iff] at h
    exact ⟨by simpa using h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, acc, hle, h => by
    simp only [Eval.LowerChecks.checkWeights, Bool.and_eq_true, nat_beq_iff] at h
    rcases h with ⟨⟨⟨hokB, hlen⟩, hsum⟩, hrest⟩
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    rw [h192] at hokB hlen hsum hrest
    have hsp := sumListNat_spec (W_q (192 - (k + 1))) 0
    have hval : (sumListNat (W_q (192 - (k + 1))) 0).2 =
        ∑ s ∈ Finset.range 40, (W_q (192 - (k + 1)))[s]! := by
      rw [hsp.1, hlen, zero_add]
    have hbnd : ∀ s < 40, (W_q (192 - (k + 1)))[s]! ≤ 100000 := by
      rw [← hlen]; exact hsp.2.mp hokB
    have ih := checkWeights_spec k (Nat.add acc (sumListNat (W_q (192 - (k + 1))) 0).2) (by omega) hrest
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Finset.sum_range_succ']
      simp only [add_zero]
      have hcong : ∑ i ∈ Finset.range k, W_macro (192 - (k + 1) + (i + 1)) =
          ∑ i ∈ Finset.range k, W_macro (192 - k + i) := by
        apply Finset.sum_congr rfl; intro i _; congr 1; omega
      rw [hcong, ← hsum]
      have := ih.1; change acc + (sumListNat (W_q (192 - (k + 1))) 0).2 + _ = W_TOT at this
      linarith
    · cases i with
      | zero =>
        simp only [Nat.add_zero]
        exact ⟨hlen, hsum.symm.trans hval, hbnd⟩
      | succ i' =>
        have hidx : 192 - (k + 1) + (i' + 1) = 192 - k + i' := by omega
        rw [hidx]
        exact ih.2 i' (Nat.lt_of_succ_lt_succ hi)

theorem W_q_spec (a : ℕ) (ha : a < 192) :
    (W_q a).length = 40 ∧
    W_macro a = ∑ s ∈ Finset.range 40, (W_q a)[s]! ∧
    ∀ s < 40, (W_q a)[s]! ≤ 100000 := by
  have h := (checkWeights_spec 192 0 le_rfl thm_checkWeights).2 a ha
  simpa using h

theorem sum_W_macro_eq_WTOT : ∑ a ∈ Finset.range 192, W_macro a = W_TOT := by
  have h := (checkWeights_spec 192 0 le_rfl thm_checkWeights).1
  simpa using h

private lemma checkWMList_spec :
    ∀ (i : ℕ) (xs : List ℕ), i + xs.length = 192 → checkWMList i xs = true →
      ∀ j < xs.length, xs[j]! = W_macro (i + j)
  | _, [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | i, w :: ws, hlen, hchk, j, hj => by
    simp only [Eval.LowerChecks.checkWMList, Bool.and_eq_true, nat_beq_iff] at hchk
    cases j with
    | zero => simpa using hchk.1
    | succ j' =>
      have ih := checkWMList_spec (i + 1) ws (by simp at hlen; omega) hchk.2 j' (by simp at hj; omega)
      simpa [show i + (j' + 1) = i + 1 + j' by omega] using ih

theorem W_macro_list_len : W_macro_list.length = 192 := by decide +kernel

theorem W_macro_list_spec (a : ℕ) (ha : a < 192) : W_macro_list[a]! = W_macro a := by
  have h := checkWMList_spec 0 W_macro_list (by rw [W_macro_list_len]) thm_checkWMList a (by rw [W_macro_list_len]; exact ha)
  simpa using h

private lemma checkMask4Row_spec (a b0 b1 b2 b3 r0 r1 r2 r3 : ℕ) :
    ∀ k ≤ 192, checkMask4Row a b0 b1 b2 b3 r0 r1 r2 r3 k = true →
      ∀ j < k, getBit4 b0 b1 b2 b3 (192 - k + j) = C_blue a (192 - k + j) ∧
               getBit4 r0 r1 r2 r3 (192 - k + j) = C_redp a (192 - k + j)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hle, hchk, j, hj => by
    simp only [Eval.LowerChecks.checkMask4Row, Bool.and_eq_true, nat_beq_iff] at hchk
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    rw [h192] at hchk
    cases j with
    | zero => simpa using hchk.1
    | succ j' =>
      have hidx : 192 - (k + 1) + (j' + 1) = 192 - k + j' := by omega
      rw [hidx]
      exact checkMask4Row_spec a b0 b1 b2 b3 r0 r1 r2 r3 k (by omega) hchk.2 j' (Nat.lt_of_succ_lt_succ hj)

private lemma checkMask4All_spec :
    ∀ k ≤ 192, checkMask4All k = true →
      ∀ i < k, ∀ b < 192,
        let (b0, b1, b2, b3) := mask4B (192 - k + i)
        let (r0, r1, r2, r3) := mask4R (192 - k + i)
        getBit4 b0 b1 b2 b3 b = C_blue (192 - k + i) b ∧
        getBit4 r0 r1 r2 r3 b = C_redp (192 - k + i) b
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hle, hchk, i, hi => by
    simp only [Eval.LowerChecks.checkMask4All, Bool.and_eq_true] at hchk
    have h192 : Nat.sub 191 k = 192 - (k + 1) := by change 191 - k = 192 - (k + 1); omega
    rw [h192] at hchk
    cases i with
    | zero =>
      intro b hb
      simp only [Nat.add_zero]
      have hrow := checkMask4Row_spec (192 - (k + 1))
        (mask4B (192 - (k + 1))).1 (mask4B (192 - (k + 1))).2.1
        (mask4B (192 - (k + 1))).2.2.1 (mask4B (192 - (k + 1))).2.2.2
        (mask4R (192 - (k + 1))).1 (mask4R (192 - (k + 1))).2.1
        (mask4R (192 - (k + 1))).2.2.1 (mask4R (192 - (k + 1))).2.2.2
        192 le_rfl hchk.1 b hb
      simpa using hrow
    | succ i' =>
      have hidx : 192 - (k + 1) + (i' + 1) = 192 - k + i' := by omega
      rw [hidx]
      exact checkMask4All_spec k (by omega) hchk.2 i' (Nat.lt_of_succ_lt_succ hi)

theorem mask4_spec (a b : ℕ) (ha : a < 192) (hb : b < 192) :
    getBit4 (mask4B a).1 (mask4B a).2.1 (mask4B a).2.2.1 (mask4B a).2.2.2 b = C_blue a b ∧
    getBit4 (mask4R a).1 (mask4R a).2.1 (mask4R a).2.2.1 (mask4R a).2.2.2 b = C_redp a b := by
  simpa using checkMask4All_spec 192 le_rfl thm_checkMask4 a ha b hb

def checkMacroExtraRow (a : Nat) : Nat → Bool
  | 0 => true
  | kb + 1 =>
    let b := Nat.sub 191 kb
    let okSym := Nat.beq (Cc_r a b) (Cc_r b a) && (isFrac a b == isFrac b a)
    let okDiag := if Nat.beq a b then (!isFrac a b) && Nat.beq (Cc_r a b) 0 else true
    let okDisj := if isFrac a b then Nat.beq (Cc_r a b) 0 else true
    let okEid :=
      if Nat.ble (Nat.add a 1) b && isFrac a b then
        let e := edgeId a b
        Nat.ble (Nat.add e 1) 1248 && Nat.beq (edgeEnds e).1 a && Nat.beq (edgeEnds e).2 b
      else true
    okSym && okDiag && okDisj && okEid && checkMacroExtraRow a kb

def checkMacroExtraGo : Nat → Bool
  | 0 => true
  | ka + 1 => checkMacroExtraRow (Nat.sub 191 ka) 192 && checkMacroExtraGo ka

def checkMacroExtra : Bool := checkMacroExtraGo 192

private theorem thm_checkMacroExtra : checkMacroExtra = true := by decide +kernel

private lemma checkMacroExtra_goB (a : ℕ) :
    ∀ kb ≤ 192, checkMacroExtraRow a kb = true →
      ∀ j < kb,
        let b := 192 - kb + j
        Cc_r a b = Cc_r b a ∧ isFrac a b = isFrac b a ∧
        (a = b → isFrac a b = false ∧ Cc_r a b = 0) ∧
        (isFrac a b = true → Cc_r a b = 0) ∧
        (a < b → isFrac a b = true → edgeId a b < 1248 ∧ edgeEnds (edgeId a b) = (a, b))
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | kb + 1, hle, hchk, j, hj => by
    simp only [checkMacroExtraRow, Bool.and_eq_true, nat_beq_iff, beq_iff_eq] at hchk
    have h192 : Nat.sub 191 kb = 192 - (kb + 1) := by change 191 - kb = 192 - (kb + 1); omega
    rw [h192] at hchk
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rcases hchk with ⟨⟨⟨⟨hSym, hDiag⟩, hDisj⟩, hEid⟩, _⟩
      refine ⟨hSym.1, hSym.2, ?_, ?_, ?_⟩
      · intro hab
        simp only [hab, ite_true, Bool.and_eq_true, Bool.not_eq_true', nat_beq_iff] at hDiag
        rw [hab]; exact hDiag
      · intro hf
        simp only [hf, ite_true, nat_beq_iff] at hDisj
        exact hDisj
      · intro hlt hf
        have hbl : Nat.ble (Nat.add a 1) (192 - (kb + 1)) = true := (nat_ble_iff _ _).mpr hlt
        simp only [hbl, hf, and_self, ite_true, Bool.and_eq_true, nat_ble_iff, nat_beq_iff, nat_add_eq] at hEid
        exact ⟨by omega, Prod.ext hEid.1.2 hEid.2⟩
    | succ j' =>
      have hidx : 192 - (kb + 1) + (j' + 1) = 192 - kb + j' := by omega
      rw [hidx]
      exact checkMacroExtra_goB a kb (by omega) hchk.2 j' (Nat.lt_of_succ_lt_succ hj)

private lemma checkMacroExtra_goA :
    ∀ ka ≤ 192, checkMacroExtraGo ka = true →
      ∀ i < ka, ∀ b < 192,
        let a := 192 - ka + i
        Cc_r a b = Cc_r b a ∧ isFrac a b = isFrac b a ∧
        (a = b → isFrac a b = false ∧ Cc_r a b = 0) ∧
        (isFrac a b = true → Cc_r a b = 0) ∧
        (a < b → isFrac a b = true → edgeId a b < 1248 ∧ edgeEnds (edgeId a b) = (a, b))
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | ka + 1, hle, hchk, i, hi => by
    intro b' hb'
    simp only [checkMacroExtraGo, Bool.and_eq_true] at hchk
    have h192 : Nat.sub 191 ka = 192 - (ka + 1) := by change 191 - ka = 192 - (ka + 1); omega
    rw [h192] at hchk
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      simpa using checkMacroExtra_goB (192 - (ka + 1)) 192 le_rfl hchk.1 b' hb'
    | succ i' =>
      have hidx : 192 - (ka + 1) + (i' + 1) = 192 - ka + i' := by omega
      rw [hidx]
      exact checkMacroExtra_goA ka (by omega) hchk.2 i' (Nat.lt_of_succ_lt_succ hi) b' hb'

theorem macro_graph_props (a b : ℕ) (ha : a < 192) (hb : b < 192) :
    Cc_r a b = Cc_r b a ∧ isFrac a b = isFrac b a ∧
    (a = b → isFrac a b = false ∧ Cc_r a b = 0) ∧
    (isFrac a b = true → Cc_r a b = 0) ∧
    (a < b → isFrac a b = true → edgeId a b < 1248 ∧ edgeEnds (edgeId a b) = (a, b)) := by
  simpa using checkMacroExtra_goA 192 le_rfl thm_checkMacroExtra a ha b hb

lemma Cc_r_le_one (a b : ℕ) : Cc_r a b ≤ 1 := by
  unfold Cc_r; change (Nat.shiftRight (Cc_r_row a) b) % 2 ≤ 1; omega

lemma C_blue_symm (a b : ℕ) (ha : a < 192) (hb : b < 192) : C_blue a b = C_blue b a := by
  have h := macro_graph_props a b ha hb
  unfold C_blue; rw [h.1, h.2.1]

lemma C_redp_symm (a b : ℕ) (ha : a < 192) (hb : b < 192) : C_redp a b = C_redp b a := by
  have h := macro_graph_props a b ha hb
  unfold C_redp; rw [h.1, h.2.1]

lemma C_blue_add_C_redp (a b : ℕ) : C_blue a b + C_redp a b = 1 := by
  unfold C_blue C_redp
  have hle := Cc_r_le_one a b
  cases isFrac a b
  · simp only [Bool.false_eq_true, ite_false]; change 1 - Cc_r a b + Cc_r a b = 1; omega
  · simp only [ite_true]

lemma C_blue_le_one (a b : ℕ) : C_blue a b ≤ 1 := by
  have := C_blue_add_C_redp a b; omega

lemma C_redp_le_one (a b : ℕ) : C_redp a b ≤ 1 := by
  have := C_blue_add_C_redp a b; omega

lemma C_redp_diag (a : ℕ) (ha : a < 192) : C_redp a a = 0 := by
  have h := (macro_graph_props a a ha ha).2.2.1 rfl
  simp [C_redp, h.1, h.2]

private lemma checkEdgeMap_spec :
    ∀ k ≤ 1248, checkEdgeMap k = true →
      ∀ i < k,
        let e := 1248 - k + i
        (edgeEnds e).1 < (edgeEnds e).2 ∧ (edgeEnds e).2 < 192 ∧
        isFrac (edgeEnds e).1 (edgeEnds e).2 = true ∧
        edgeId (edgeEnds e).1 (edgeEnds e).2 = e ∧
        s1_edge e = dotList (W_q (edgeEnds e).1) (fw_fwd e)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hle, hchk, i, hi => by
    simp only [Eval.LowerChecks.checkEdgeMap, Bool.and_eq_true, nat_ble_iff, nat_beq_iff, nat_add_eq] at hchk
    have h1248 : Nat.sub 1247 k = 1248 - (k + 1) := by change 1247 - k = 1248 - (k + 1); omega
    rw [h1248] at hchk
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rcases hchk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩
      exact ⟨by omega, by omega, h3, h4, h5⟩
    | succ i' =>
      have hidx : 1248 - (k + 1) + (i' + 1) = 1248 - k + i' := by omega
      rw [hidx]
      exact checkEdgeMap_spec k (by omega) hchk.2 i' (Nat.lt_of_succ_lt_succ hi)

theorem edgeEnds_spec (e : ℕ) (he : e < 1248) :
    (edgeEnds e).1 < (edgeEnds e).2 ∧ (edgeEnds e).2 < 192 ∧
    isFrac (edgeEnds e).1 (edgeEnds e).2 = true ∧
    edgeId (edgeEnds e).1 (edgeEnds e).2 = e ∧
    s1_edge e = dotList (W_q (edgeEnds e).1) (fw_fwd e) := by
  simpa using checkEdgeMap_spec 1248 le_rfl thm_checkEdgeMap e he


private lemma certRange_extract (f : ℕ → Bool) (g : ℕ → ℕ → Bool)
    (hstep : ∀ m e, g (m + 1) e = (f e && g m (Nat.add e 1))) :
    ∀ (k lo : ℕ), g k lo = true → ∀ e, lo ≤ e → e < lo + k → f e = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, hchk, e, h1, h2 => by
    rw [hstep, Bool.and_eq_true] at hchk
    by_cases he : e = lo
    · subst he; exact hchk.1
    · exact certRange_extract f g hstep m (lo + 1) hchk.2 e (by omega) (by omega)

theorem all_blocks_certified (e : ℕ) (he : e < 1248) :
    certBlockFull (W_q (edgeEnds e).1) (W_q (edgeEnds e).2) (spBlock e)
      (pA_fwd e) (pA_rev e) (pC_fwd e) (pC_rev e) (fw_fwd e) (fw_rev e) = true := by
  have hsh : ∀ (lo : ℕ) (g : ℕ → ℕ → Bool)
      (spG : ℕ → List (List ℕ)) (pAfG pArG pCfG pCrG fwFG fwRG : ℕ → List ℕ),
      (∀ m x, g (m + 1) x =
        ((match edgeEnds x with
          | (a, b) => certBlockFull (W_q a) (W_q b) (spG x) (pAfG x) (pArG x) (pCfG x) (pCrG x) (fwFG x) (fwRG x)) &&
         g m (Nat.add x 1))) →
      spBlock e = spG e → pA_fwd e = pAfG e → pA_rev e = pArG e →
      pC_fwd e = pCfG e → pC_rev e = pCrG e → fw_fwd e = fwFG e → fw_rev e = fwRG e →
      lo ≤ e → e < lo + 78 →
      g 39 lo = true → g 39 (lo + 39) = true →
      certBlockFull (W_q (edgeEnds e).1) (W_q (edgeEnds e).2) (spBlock e)
        (pA_fwd e) (pA_rev e) (pC_fwd e) (pC_rev e) (fw_fwd e) (fw_rev e) = true := by
    intro lo g spG pAfG pArG pCfG pCrG fwFG fwRG hstep hsp hpf hpr hcf hcr hff hfr hlo hhi ha hb
    rw [hsp, hpf, hpr, hcf, hcr, hff, hfr]
    have hex : (match edgeEnds e with
        | (a, b) => certBlockFull (W_q a) (W_q b) (spG e) (pAfG e) (pArG e) (pCfG e) (pCrG e) (fwFG e) (fwRG e)) = true := by
      by_cases hhalf : e < lo + 39
      · exact certRange_extract _ g hstep 39 lo ha e hlo hhalf
      · exact certRange_extract _ g hstep 39 (lo + 39) hb e (by omega) (by omega)
    rcases hp : edgeEnds e with ⟨a, b⟩
    simpa [hp] using hex
  have hble_t : ∀ a b : ℕ, a ≤ b → Nat.ble a b = true := fun a b h => (nat_ble_iff a b).mpr h
  have hble_f : ∀ a b : ℕ, b < a → Nat.ble a b = false := fun a b h => by
    cases h' : Nat.ble a b with
    | false => rfl
    | true => exact absurd ((nat_ble_iff a b).mp h') (by omega)
  by_cases h623 : e ≤ 623
  · by_cases h311 : e ≤ 311
    · by_cases h155 : e ≤ 155
      · by_cases h77 : e ≤ 77
        · exact hsh 0 BlockCert00.certRange SpBlock00.get PackFwd00.getPA PackRev00.getPA PackFwd00.getPC PackRev00.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_t e 77 h77])
            (by simp [pA_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_t e 77 h77])
            (by simp [pA_rev, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_t e 77 h77])
            (by simp [pC_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_t e 77 h77])
            (by simp [pC_rev, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_t e 77 h77])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert00.cert_blocks_00_a BlockCert00.cert_blocks_00_b
        · exact hsh 78 BlockCert01.certRange SpBlock01.get PackFwd01.getPA PackRev01.getPA PackFwd01.getPC PackRev01.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_f e 77 (by omega)])
            (by simp [pA_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_f e 77 (by omega)])
            (by simp [pA_rev, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_f e 77 (by omega)])
            (by simp [pC_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_f e 77 (by omega)])
            (by simp [pC_rev, hble_t e 623 h623, hble_t e 311 h311, hble_t e 155 h155, hble_f e 77 (by omega)])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert01.cert_blocks_01_a BlockCert01.cert_blocks_01_b
      · by_cases h233 : e ≤ 233
        · exact hsh 156 BlockCert02.certRange SpBlock02.get PackFwd02.getPA PackRev02.getPA PackFwd02.getPC PackRev02.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_t e 233 h233])
            (by simp [pA_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_t e 233 h233])
            (by simp [pA_rev, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_t e 233 h233])
            (by simp [pC_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_t e 233 h233])
            (by simp [pC_rev, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_t e 233 h233])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert02.cert_blocks_02_a BlockCert02.cert_blocks_02_b
        · exact hsh 234 BlockCert03.certRange SpBlock03.get PackFwd03.getPA PackRev03.getPA PackFwd03.getPC PackRev03.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_f e 233 (by omega)])
            (by simp [pA_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_f e 233 (by omega)])
            (by simp [pA_rev, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_f e 233 (by omega)])
            (by simp [pC_fwd, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_f e 233 (by omega)])
            (by simp [pC_rev, hble_t e 623 h623, hble_t e 311 h311, hble_f e 155 (by omega), hble_f e 233 (by omega)])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert03.cert_blocks_03_a BlockCert03.cert_blocks_03_b
    · by_cases h467 : e ≤ 467
      · by_cases h389 : e ≤ 389
        · exact hsh 312 BlockCert04.certRange SpBlock04.get PackFwd04.getPA PackRev04.getPA PackFwd04.getPC PackRev04.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_t e 389 h389])
            (by simp [pA_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_t e 389 h389])
            (by simp [pA_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_t e 389 h389])
            (by simp [pC_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_t e 389 h389])
            (by simp [pC_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_t e 389 h389])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert04.cert_blocks_04_a BlockCert04.cert_blocks_04_b
        · exact hsh 390 BlockCert05.certRange SpBlock05.get PackFwd05.getPA PackRev05.getPA PackFwd05.getPC PackRev05.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_f e 389 (by omega)])
            (by simp [pA_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_f e 389 (by omega)])
            (by simp [pA_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_f e 389 (by omega)])
            (by simp [pC_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_f e 389 (by omega)])
            (by simp [pC_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_t e 467 h467, hble_f e 389 (by omega)])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert05.cert_blocks_05_a BlockCert05.cert_blocks_05_b
      · by_cases h545 : e ≤ 545
        · exact hsh 468 BlockCert06.certRange SpBlock06.get PackFwd06.getPA PackRev06.getPA PackFwd06.getPC PackRev06.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 h545])
            (by simp [pA_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 h545])
            (by simp [pA_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 h545])
            (by simp [pC_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 h545])
            (by simp [pC_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_t e 545 h545])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert06.cert_blocks_06_a BlockCert06.cert_blocks_06_b
        · exact hsh 546 BlockCert07.certRange SpBlock07.get PackFwd07.getPA PackRev07.getPA PackFwd07.getPC PackRev07.getPC FWData0.getFwd FWData0.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)])
            (by simp [pA_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)])
            (by simp [pA_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)])
            (by simp [pC_fwd, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)])
            (by simp [pC_rev, hble_t e 623 h623, hble_f e 311 (by omega), hble_f e 467 (by omega), hble_f e 545 (by omega)])
            (by simp [fw_fwd, hble_t e 623 h623]) (by simp [fw_rev, hble_t e 623 h623])
            (by omega) (by omega) BlockCert07.cert_blocks_07_a BlockCert07.cert_blocks_07_b
  · by_cases h935 : e ≤ 935
    · by_cases h779 : e ≤ 779
      · by_cases h701 : e ≤ 701
        · exact hsh 624 BlockCert08.certRange SpBlock08.get PackFwd08.getPA PackRev08.getPA PackFwd08.getPC PackRev08.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_t e 701 h701])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_t e 701 h701])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_t e 701 h701])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_t e 701 h701])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_t e 701 h701])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert08.cert_blocks_08_a BlockCert08.cert_blocks_08_b
        · exact hsh 702 BlockCert09.certRange SpBlock09.get PackFwd09.getPA PackRev09.getPA PackFwd09.getPC PackRev09.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_f e 701 (by omega)])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_f e 701 (by omega)])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_f e 701 (by omega)])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_f e 701 (by omega)])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_t e 779 h779, hble_f e 701 (by omega)])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert09.cert_blocks_09_a BlockCert09.cert_blocks_09_b
      · by_cases h857 : e ≤ 857
        · exact hsh 780 BlockCert10.certRange SpBlock10.get PackFwd10.getPA PackRev10.getPA PackFwd10.getPC PackRev10.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_t e 857 h857])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_t e 857 h857])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_t e 857 h857])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_t e 857 h857])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_t e 857 h857])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert10.cert_blocks_10_a BlockCert10.cert_blocks_10_b
        · exact hsh 858 BlockCert11.certRange SpBlock11.get PackFwd11.getPA PackRev11.getPA PackFwd11.getPC PackRev11.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_f e 857 (by omega)])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_f e 857 (by omega)])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_f e 857 (by omega)])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_f e 857 (by omega)])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_t e 935 h935, hble_f e 779 (by omega), hble_f e 857 (by omega)])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert11.cert_blocks_11_a BlockCert11.cert_blocks_11_b
    · by_cases h1091 : e ≤ 1091
      · by_cases h1013 : e ≤ 1013
        · exact hsh 936 BlockCert12.certRange SpBlock12.get PackFwd12.getPA PackRev12.getPA PackFwd12.getPC PackRev12.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_t e 1013 h1013])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_t e 1013 h1013])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_t e 1013 h1013])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_t e 1013 h1013])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_t e 1013 h1013])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert12.cert_blocks_12_a BlockCert12.cert_blocks_12_b
        · exact hsh 1014 BlockCert13.certRange SpBlock13.get PackFwd13.getPA PackRev13.getPA PackFwd13.getPC PackRev13.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_f e 1013 (by omega)])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_f e 1013 (by omega)])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_f e 1013 (by omega)])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_f e 1013 (by omega)])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_t e 1091 h1091, hble_f e 1013 (by omega)])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert13.cert_blocks_13_a BlockCert13.cert_blocks_13_b
      · by_cases h1169 : e ≤ 1169
        · exact hsh 1092 BlockCert14.certRange SpBlock14.get PackFwd14.getPA PackRev14.getPA PackFwd14.getPC PackRev14.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 h1169])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 h1169])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 h1169])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 h1169])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_t e 1169 h1169])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert14.cert_blocks_14_a BlockCert14.cert_blocks_14_b
        · exact hsh 1170 BlockCert15.certRange SpBlock15.get PackFwd15.getPA PackRev15.getPA PackFwd15.getPC PackRev15.getPC FWData1.getFwd FWData1.getRev (fun _ _ => rfl)
            (by simp [spBlock, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)])
            (by simp [pA_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)])
            (by simp [pA_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)])
            (by simp [pC_fwd, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)])
            (by simp [pC_rev, hble_f e 623 (by omega), hble_f e 935 (by omega), hble_f e 1091 (by omega), hble_f e 1169 (by omega)])
            (by simp [fw_fwd, hble_f e 623 (by omega)]) (by simp [fw_rev, hble_f e 623 (by omega)])
            (by omega) (by omega) BlockCert15.cert_blocks_15_a BlockCert15.cert_blocks_15_b


def w89a (a : Fin 192) (s : Fin 40) : ℕ := (W_q a.val)[s.val]!

def w89aFlat (k : Fin (192 * 40)) : ℕ :=
  w89a (blockEquiv 192 40 (by decide) k).1 (blockEquiv 192 40 (by decide) k).2

def C_blue89a (a b : Fin 192) : ℕ := C_blue a.val b.val
def C_redp89a (a b : Fin 192) : ℕ := C_redp a.val b.val

def Fb89a (a b : Fin 192) (s t : Fin 40) : ℕ :=
  if isFrac a.val b.val then
    if a.val < b.val then spLookup ((spBlock (edgeId a.val b.val))[s.val]!) t.val
    else spLookup ((spBlock (edgeId b.val a.val))[t.val]!) s.val
  else 0

theorem Fb89a_symm (a b : Fin 192) (s t : Fin 40) : Fb89a a b s t = Fb89a b a t s := by
  have h := macro_graph_props a.val b.val a.isLt b.isLt
  unfold Fb89a
  rw [h.2.1]
  by_cases hf : isFrac b.val a.val = true
  · simp only [hf, ite_true]
    by_cases hlt : a.val < b.val
    · have hgt : ¬ (b.val < a.val) := by omega
      simp [hlt, hgt]
    · have hne : a.val ≠ b.val := by
        intro heq; have hd := h.2.2.1 heq; rw [h.2.1, hf] at hd; exact Bool.false_ne_true hd.1.symm
      have hgt : b.val < a.val := by omega
      simp [hlt, hgt]
  · simp [hf]

theorem Fb89a_le_D (a b : Fin 192) (s t : Fin 40) : Fb89a a b s t ≤ D_DEN := by
  unfold Fb89a
  split_ifs with hf hlt
  · have he := (macro_graph_props a.val b.val a.isLt b.isLt).2.2.2.2 hlt hf
    have hcert := all_blocks_certified (edgeId a.val b.val) he.1
    have hee := edgeEnds_spec (edgeId a.val b.val) he.1
    have hsp := certBlockFull_spec _ _ (W_q_spec _ (by omega)).1 (W_q_spec _ hee.2.1).1 _ _ _ _ _ _ _ hcert
    exact hsp.2.2.2.2.2.2.2.2.1 s.val s.isLt t.val
  · have h := macro_graph_props a.val b.val a.isLt b.isLt
    have hne : a.val ≠ b.val := by
      intro heq; have hd := h.2.2.1 heq; rw [hf] at hd; exact Bool.false_ne_true hd.1.symm
    have hgt : b.val < a.val := by omega
    have hf' : isFrac b.val a.val = true := by rw [← h.2.1]; exact hf
    have he := (macro_graph_props b.val a.val b.isLt a.isLt).2.2.2.2 hgt hf'
    have hcert := all_blocks_certified (edgeId b.val a.val) he.1
    have hee := edgeEnds_spec (edgeId b.val a.val) he.1
    have hsp := certBlockFull_spec _ _ (W_q_spec _ (by omega)).1 (W_q_spec _ hee.2.1).1 _ _ _ _ _ _ _ hcert
    exact hsp.2.2.2.2.2.2.2.2.1 t.val t.isLt s.val
  · exact Nat.zero_le _

def P_red89a (i j : Fin (192 * 40)) : ℤ :=
  let p := blockEquiv 192 40 (by decide) i
  let q := blockEquiv 192 40 (by decide) j
  (D_DEN : ℤ) * (C_redp89a p.1 q.1 : ℤ) + (-1 : ℤ) * (Fb89a p.1 q.1 p.2 q.2 : ℤ)

def P_blue89a (i j : Fin (192 * 40)) : ℤ :=
  let p := blockEquiv 192 40 (by decide) i
  let q := blockEquiv 192 40 (by decide) j
  (D_DEN : ℤ) * (C_blue89a p.1 q.1 : ℤ) + (1 : ℤ) * (Fb89a p.1 q.1 p.2 q.2 : ℤ)

lemma P_red89a_bounds (i j : Fin (192 * 40)) :
    0 ≤ P_red89a i j ∧ P_red89a i j ≤ (D_DEN : ℤ) ∧
    (D_DEN : ℤ) - P_red89a i j = P_blue89a i j := by
  let p := blockEquiv 192 40 (by decide) i
  let q := blockEquiv 192 40 (by decide) j
  have hleF : Fb89a p.1 q.1 p.2 q.2 ≤ D_DEN := Fb89a_le_D p.1 q.1 p.2 q.2
  have hsumC : C_blue p.1.val q.1.val + C_redp p.1.val q.1.val = 1 := C_blue_add_C_redp _ _
  have hCRle : C_redp p.1.val q.1.val ≤ 1 := C_redp_le_one _ _
  have hF0 : isFrac p.1.val q.1.val = false → Fb89a p.1 q.1 p.2 q.2 = 0 := by
    intro hf; simp [Fb89a, hf]
  have hCR1 : isFrac p.1.val q.1.val = true → C_redp p.1.val q.1.val = 1 := by
    intro hf; simp [C_redp, hf]
  refine ⟨?_, ?_, ?_⟩
  · unfold P_red89a C_redp89a; dsimp only
    cases hf : isFrac p.1.val q.1.val
    · rw [hF0 hf]; positivity
    · rw [hCR1 hf, Nat.cast_one]
      have hleZ : (Fb89a p.1 q.1 p.2 q.2 : ℤ) ≤ D_DEN := by exact_mod_cast hleF
      dsimp only [p, q] at hleZ
      linarith
  · unfold P_red89a C_redp89a; dsimp only
    have : (C_redp p.1.val q.1.val : ℤ) ≤ 1 := by exact_mod_cast hCRle
    have hD : (0 : ℤ) ≤ D_DEN := by positivity
    nlinarith
  · unfold P_red89a P_blue89a C_redp89a C_blue89a; dsimp only
    have hZ : (C_blue p.1.val q.1.val : ℤ) + (C_redp p.1.val q.1.val : ℤ) = 1 := by exact_mod_cast hsumC
    have hCeq : (C_blue p.1.val q.1.val : ℤ) = 1 - (C_redp p.1.val q.1.val : ℤ) := by omega
    rw [hCeq]; ring

theorem totalWeight_w89aFlat : totalWeight w89aFlat = W_TOT := by
  unfold totalWeight w89aFlat w89a
  rw [Fintype.sum_equiv (blockEquiv 192 40 (by decide))
      (fun k => (W_q (blockEquiv 192 40 (by decide) k).1.val)[(blockEquiv 192 40 (by decide) k).2.val]!)
      (fun p => (W_q p.1.val)[p.2.val]!) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 192, ∑ s : Fin 40, (W_q a.val)[s.val]! = W_macro a.val := by
    intro a
    rw [Fin.sum_univ_eq_sum_range (fun s => (W_q a.val)[s]!) 40]
    exact (W_q_spec a.val a.isLt).2.1.symm
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range W_macro 192]
  exact sum_W_macro_eq_WTOT

theorem ramseyMultiplicityK4_le_c89a_subgraphs :
    ramseyMultiplicityK4 ≤
      ((((D_DEN : ℤ) ^ 6 * (subgraphSum w89a C_redp89a Fb89a repEmpty : ℤ) +
         6 * (-1 : ℤ) * (D_DEN : ℤ) ^ 5 * (subgraphSum w89a C_redp89a Fb89a repK2 : ℤ) +
         3 * (-1 : ℤ) ^ 2 * (D_DEN : ℤ) ^ 4 * (subgraphSum w89a C_redp89a Fb89a rep2K2 : ℤ) +
         12 * (-1 : ℤ) ^ 2 * (D_DEN : ℤ) ^ 4 * (subgraphSum w89a C_redp89a Fb89a repP3 : ℤ) +
         4 * (-1 : ℤ) ^ 3 * (D_DEN : ℤ) ^ 3 * (subgraphSum w89a C_redp89a Fb89a repK13 : ℤ) +
         12 * (-1 : ℤ) ^ 3 * (D_DEN : ℤ) ^ 3 * (subgraphSum w89a C_redp89a Fb89a repP4 : ℤ) +
         4 * (-1 : ℤ) ^ 3 * (D_DEN : ℤ) ^ 3 * (subgraphSum w89a C_redp89a Fb89a repK3 : ℤ) +
         3 * (-1 : ℤ) ^ 4 * (D_DEN : ℤ) ^ 2 * (subgraphSum w89a C_redp89a Fb89a repC4 : ℤ) +
         12 * (-1 : ℤ) ^ 4 * (D_DEN : ℤ) ^ 2 * (subgraphSum w89a C_redp89a Fb89a repPaw : ℤ) +
         6 * (-1 : ℤ) ^ 5 * (D_DEN : ℤ) * (subgraphSum w89a C_redp89a Fb89a repDiam : ℤ) +
         (-1 : ℤ) ^ 6 * (subgraphSum w89a C_redp89a Fb89a repK4 : ℤ)) +
        ((D_DEN : ℤ) ^ 6 * (subgraphSum w89a C_blue89a Fb89a repEmpty : ℤ) +
         6 * (1 : ℤ) * (D_DEN : ℤ) ^ 5 * (subgraphSum w89a C_blue89a Fb89a repK2 : ℤ) +
         3 * (1 : ℤ) ^ 2 * (D_DEN : ℤ) ^ 4 * (subgraphSum w89a C_blue89a Fb89a rep2K2 : ℤ) +
         12 * (1 : ℤ) ^ 2 * (D_DEN : ℤ) ^ 4 * (subgraphSum w89a C_blue89a Fb89a repP3 : ℤ) +
         4 * (1 : ℤ) ^ 3 * (D_DEN : ℤ) ^ 3 * (subgraphSum w89a C_blue89a Fb89a repK13 : ℤ) +
         12 * (1 : ℤ) ^ 3 * (D_DEN : ℤ) ^ 3 * (subgraphSum w89a C_blue89a Fb89a repP4 : ℤ) +
         4 * (1 : ℤ) ^ 3 * (D_DEN : ℤ) ^ 3 * (subgraphSum w89a C_blue89a Fb89a repK3 : ℤ) +
         3 * (1 : ℤ) ^ 4 * (D_DEN : ℤ) ^ 2 * (subgraphSum w89a C_blue89a Fb89a repC4 : ℤ) +
         12 * (1 : ℤ) ^ 4 * (D_DEN : ℤ) ^ 2 * (subgraphSum w89a C_blue89a Fb89a repPaw : ℤ) +
         6 * (1 : ℤ) ^ 5 * (D_DEN : ℤ) * (subgraphSum w89a C_blue89a Fb89a repDiam : ℤ) +
         (1 : ℤ) ^ 6 * (subgraphSum w89a C_blue89a Fb89a repK4 : ℤ)) : ℤ) : ℝ) /
        ((W_TOT : ℝ) ^ 4 * (D_DEN : ℝ) ^ 6) := by
  have hDpos : 0 < D_DEN := by decide
  have hWpos : 0 < totalWeight w89aFlat := by rw [totalWeight_w89aFlat]; decide
  let W : Fin (192 * 40) → Fin (192 * 40) → ℚ := fun i j => (P_red89a i j : ℚ) / (D_DEN : ℚ)
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j => by
    apply div_nonneg
    · exact_mod_cast (P_red89a_bounds i j).1
    · positivity
  have hW1 : ∀ i j, W i j ≤ 1 := fun i j => by
    rw [div_le_one (by positivity : (0 : ℚ) < (D_DEN : ℚ))]
    exact_mod_cast (P_red89a_bounds i j).2.1
  have hle := ramseyMultiplicityK4_le_of_weighted_graphon w89aFlat hWpos W hW0 hW1
  have heq := weightedGraphonK4Density_eq_int_div w89aFlat D_DEN hDpos P_red89a
  have hcomp : (fun i j => (D_DEN : ℤ) - P_red89a i j) = P_blue89a := by
    funext i j; exact (P_red89a_bounds i j).2.2
  rw [hcomp, totalWeight_w89aFlat] at heq
  have hred := k4NumInt_block_expansion (by decide : 0 < 40) D_DEN (-1) w89a
    C_redp89a (fun a b => C_redp_symm a.val b.val a.isLt b.isLt) Fb89a Fb89a_symm
  have hblue := k4NumInt_block_expansion (by decide : 0 < 40) D_DEN 1 w89a
    C_blue89a (fun a b => C_blue_symm a.val b.val a.isLt b.isLt) Fb89a Fb89a_symm
  change k4NumInt w89aFlat P_red89a = _ at hred
  change k4NumInt w89aFlat P_blue89a = _ at hblue
  rw [hred, hblue] at heq
  rw [heq] at hle
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_natCast] at hle
  exact hle

end RamseyK4Certs
