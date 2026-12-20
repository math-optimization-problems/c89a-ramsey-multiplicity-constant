module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RamseyK4Certs.KernelSoundnessC4K4
public import RamseyK4Certs.KernelSoundnessEGDiag
public import RamseyK4Certs.Subgraph11BridgeLower
public import RamseyK4Certs.Eval.EGCommon
public import RamseyK4Certs.Eval.DiagCommon
public import RamseyK4Certs.Eval.C4Common
public import RamseyK4Certs.Eval.K4Common


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators
open RamseyK4Certs.WitnessData
open RamseyK4Certs.Eval.LowerMacro
open RamseyK4Certs.Eval.EGCommon
open RamseyK4Certs.Eval.DiagCommon
open RamseyK4Certs.Eval.C4Common
open RamseyK4Certs.Eval.K4Common


lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

private lemma ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp only [h, ↓reduceIte]

private lemma ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by simp only [h, ↓reduceIte]

lemma bit_add_two_pow {m j r : ℕ} (hm : m < 2 ^ j) :
    ((m + (1 <<< j)) >>> r) % 2 = if r = j then 1 else (m >>> r) % 2 := by
  have hshl : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
  rw [hshl, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases hrj : r = j
  · subst hrj
    simp only [ite_true]
    rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hm]
  · simp only [hrj, ite_false]
    rcases lt_or_gt_of_ne hrj with hlt | hgt
    · have hpow : 2 ^ j = 2 ^ r * 2 ^ (j - r) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      have hdiv : (m + 2 ^ j) / 2 ^ r = m / 2 ^ r + 2 ^ (j - r) := by
        rw [hpow, mul_comm (2 ^ r), Nat.add_mul_div_right _ _ (by positivity)]
      have heven : 2 ^ (j - r) % 2 = 0 := by
        have hpos : 1 ≤ j - r := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
        rw [hk, pow_succ]; omega
      rw [hdiv]; omega
    · have hlt1 : m + 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
      have hle2 : 2 ^ (j + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt2 : m + 2 ^ j < 2 ^ r := lt_of_lt_of_le hlt1 hle2
      have hltm : m < 2 ^ r := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (le_of_lt hgt))
      rw [Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hltm]

lemma bit_of_lt_pow {m j r : ℕ} (hm : m < 2 ^ j) (hge : j ≤ r) : (m >>> r) % 2 = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : m < 2 ^ r := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hge)
  rw [Nat.div_eq_of_lt hlt]

theorem commonNbs_spec (a0 a2 : Fin 192) :
    (commonNbs a0.val a2.val).Pairwise (· < ·) ∧
    (∀ x ∈ commonNbs a0.val a2.val, x < 192) ∧
    (∀ x : Fin 192, x.val ∈ commonNbs a0.val a2.val ↔
      isFrac a0.val x.val = true ∧ isFrac a2.val x.val = true) := by
  have hnb := nb_list_spec a0.val a0.isLt
  unfold commonNbs
  refine ⟨hnb.1.filter _, fun x hx => hnb.2.1 x (List.mem_filter.mp hx).1, fun x => ?_⟩
  rw [List.mem_filter, hnb.2.2 x.val x.isLt]

lemma bMatSum_symm_ends (a0 a1 a2 : Fin 192) (s0 s2 : Fin 40) :
    bMatSum w89a Fb89a a2 a1 a0 s2 s0 = bMatSum w89a Fb89a a0 a1 a2 s0 s2 := by
  unfold bMatSum
  apply Finset.sum_congr rfl; intro t _
  rw [Fb89a_symm a2 a1 s2 t, Fb89a_symm a1 a0 t s0]; ring

lemma bMatSum_eq_zero_of_not_frac_left (a0 a1 a2 : Fin 192) (s0 s2 : Fin 40)
    (hf : isFrac a0.val a1.val = false) : bMatSum w89a Fb89a a0 a1 a2 s0 s2 = 0 := by
  unfold bMatSum; simp [Fb89a_eq_zero_of_not_frac a0 a1 _ _ hf]

lemma bMatSum_eq_zero_of_not_frac_right (a0 a1 a2 : Fin 192) (s0 s2 : Fin 40)
    (hf : isFrac a2.val a1.val = false) : bMatSum w89a Fb89a a0 a1 a2 s0 s2 = 0 := by
  have hf' : isFrac a1.val a2.val = false := by
    rw [(macro_graph_props a1.val a2.val a1.isLt a2.isLt).2.1]; exact hf
  unfold bMatSum; simp [Fb89a_eq_zero_of_not_frac a1 a2 _ _ hf']

lemma pawVec_spec (useRed : Bool) (apex other a1 : Fin 192) :
    (pawVec useRed apex.val other.val a1.val).length = 40 ∧
    ∀ s : Fin 40, (pawVec useRed apex.val other.val a1.val)[s.val]! =
      ∑ a3 : Fin 192, C_of_bool useRed other a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a apex a3 s := by
  have hzero : Eval.EGCommon.zero40.length = 40 ∧ ∀ s < 40, Eval.EGCommon.zero40[s]! = 0 := by
    refine ⟨by simp only [Eval.EGCommon.zero40, List.length_replicate], fun s hs => ?_⟩
    rw [Eval.EGCommon.zero40, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp only [hs, ↓reduceIte, Option.getD_some]
  have hgo : ∀ (xs : List ℕ) (acc : List ℕ), acc.length = 40 →
      (∀ x ∈ xs, x < 192 ∧ isFrac apex.val x = true) →
      let res := Eval.EGCommon.pawVec.go apex.val
        (mask4C useRed other.val).1 (mask4C useRed other.val).2.1 (mask4C useRed other.val).2.2.1 (mask4C useRed other.val).2.2.2
        (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 xs acc
      res.length = 40 ∧
      ∀ s : Fin 40, res[s.val]! = acc[s.val]! +
        (xs.map (fun a3 => if h3 : a3 < 192 then
          C_of_bool useRed other ⟨a3, h3⟩ * C_of_bool useRed a1 ⟨a3, h3⟩ * fwSum w89a Fb89a apex ⟨a3, h3⟩ s else 0)).sum := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact ⟨hacc, fun _ => by simp [Eval.EGCommon.pawVec.go]⟩
    | cons a3 rest ih =>
      intro acc hacc hxs
      have h3 : a3 < 192 := (hxs a3 (by simp)).1
      have hf3 : isFrac apex.val a3 = true := (hxs a3 (by simp)).2
      have hd3 := directed_tables_spec apex ⟨a3, h3⟩ hf3
      have hmO := mask4C_spec useRed other.val a3 other.isLt h3
      have hm1 := mask4C_spec useRed a1.val a3 a1.isLt h3
      have hrest : ∀ x ∈ rest, x < 192 ∧ isFrac apex.val x = true := fun x hx => hxs x (by simp [hx])
      simp only [Eval.EGCommon.pawVec.go, List.map_cons, List.sum_cons, h3, dite_true]
      by_cases hok : C_of_bool useRed other ⟨a3, h3⟩ = 1 ∧ C_of_bool useRed a1 ⟨a3, h3⟩ = 1
      · have hc : (Nat.beq (getBit4 (mask4C useRed other.val).1 (mask4C useRed other.val).2.1 (mask4C useRed other.val).2.2.1 (mask4C useRed other.val).2.2.2 a3) 1 &&
            Nat.beq (getBit4 (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 a3) 1) = true := by
          rw [hmO, hm1, Bool.and_eq_true, nat_beq_iff, nat_beq_iff]; exact hok
        have hva := vecAdd_spec acc (fwDir apex.val a3) (by rw [hacc, hd3.2.2.1])
        have ih' := ih (vecAdd acc (fwDir apex.val a3)) (by rw [hva.1, hacc]) hrest
        simp only [hc, ↓reduceIte]
        refine ⟨ih'.1, fun s => ?_⟩
        rw [ih'.2 s, hva.2 s.val (by omega), hd3.2.2.2.2.2.1 s, hok.1, hok.2]; ring
      · have hc : (Nat.beq (getBit4 (mask4C useRed other.val).1 (mask4C useRed other.val).2.1 (mask4C useRed other.val).2.2.1 (mask4C useRed other.val).2.2.2 a3) 1 &&
            Nat.beq (getBit4 (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 a3) 1) = false := by
          cases h : (Nat.beq (getBit4 (mask4C useRed other.val).1 (mask4C useRed other.val).2.1 (mask4C useRed other.val).2.2.1 (mask4C useRed other.val).2.2.2 a3) 1 &&
              Nat.beq (getBit4 (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 a3) 1)
          · rfl
          · rw [hmO, hm1, Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at h; exact absurd h hok
        have hz : C_of_bool useRed other ⟨a3, h3⟩ = 0 ∨ C_of_bool useRed a1 ⟨a3, h3⟩ = 0 := by
          have := C_of_bool_le_one useRed other ⟨a3, h3⟩; have := C_of_bool_le_one useRed a1 ⟨a3, h3⟩; omega
        have ih' := ih acc hacc hrest
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ih'.1, fun s => ?_⟩
        rw [ih'.2 s]; rcases hz with h0 | h0 <;> simp [h0]
  unfold pawVec
  have hnb := nb_list_spec apex.val apex.isLt
  have h := hgo (nb_list apex.val) Eval.EGCommon.zero40 hzero.1
    (fun x hx => ⟨hnb.2.1 x hx, (hnb.2.2 x (hnb.2.1 x hx)).mp hx⟩)
  refine ⟨h.1, fun s => ?_⟩
  rw [h.2 s, hzero.2 s.val s.isLt, zero_add]
  exact sum_nb_list_eq_univ apex
    (fun a3 => C_of_bool useRed other a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a apex a3 s)
    (fun a3 hf => by
      have hz : fwSum w89a Fb89a apex a3 s = 0 :=
        Finset.sum_eq_zero (fun s2 _ => by rw [Fb89a_eq_zero_of_not_frac apex a3 s s2 hf]; ring)
      simp [hz])

private lemma EGCommon_countCommon3_spec (useRed : Bool) (a0 a1 a2 : Fin 192) :
    Eval.EGCommon.countCommon3 useRed a0.val a1.val a2.val =
      ∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
        C_of_bool useRed a2 a3 * macroWt w89a a3 := by
  have hgo : ∀ (k : ℕ) (ws : List ℕ) (acc : ℕ),
      k + ws.length = 192 → (∀ i < ws.length, ws[i]! = W_macro (k + i)) →
      Eval.EGCommon.countCommon3.go
        (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1 (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2
        (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2
        (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1 (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2
        k ws acc =
      acc + ∑ a3 ∈ (Finset.univ : Finset (Fin 192)).filter (fun a3 => k ≤ a3.val),
        C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * C_of_bool useRed a2 a3 * W_macro a3.val := by
    intro k ws; induction ws generalizing k with
    | nil =>
      intro acc hlen _
      have hk : k = 192 := by simp at hlen; omega
      have he : (Finset.univ : Finset (Fin 192)).filter (fun a3 => k ≤ a3.val) = ∅ := by ext x; simp; omega
      simp [Eval.EGCommon.countCommon3.go, he]
    | cons w ws' ih =>
      intro acc hlen hws
      have hk : k < 192 := by simp at hlen; omega
      have hw0 : w = W_macro k := by simpa using hws 0 (by simp)
      let x : Fin 192 := ⟨k, hk⟩
      have hsp : (Finset.univ : Finset (Fin 192)).filter (fun y => k ≤ y.val) =
          insert x ((Finset.univ : Finset (Fin 192)).filter (fun y => k + 1 ≤ y.val)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, x]; omega
      have hih := fun acc' => ih (k + 1) acc' (by simp at hlen; omega)
        (fun i hi => by simpa [show k + (i + 1) = k + 1 + i by omega] using hws (i + 1) (by simp; omega))
      simp only [Eval.EGCommon.countCommon3.go, mask4C_spec useRed a0.val k a0.isLt hk,
        mask4C_spec useRed a1.val k a1.isLt hk, mask4C_spec useRed a2.val k a2.isLt hk,
        show Nat.add k 1 = k + 1 from rfl]
      by_cases hok : C_of_bool useRed a0 ⟨k, hk⟩ = 1 ∧ C_of_bool useRed a1 ⟨k, hk⟩ = 1 ∧ C_of_bool useRed a2 ⟨k, hk⟩ = 1
      · have hc : (Nat.beq (C_of_bool useRed a0 ⟨k, hk⟩) 1 && Nat.beq (C_of_bool useRed a1 ⟨k, hk⟩) 1 &&
            Nat.beq (C_of_bool useRed a2 ⟨k, hk⟩) 1) = true := by
          rw [hok.1, hok.2.1, hok.2.2]; rfl
        rw [hc]; simp only [↓reduceIte, nat_add_eq]
        rw [hih, hsp, Finset.sum_insert (by simp [x]), hw0]
        change acc + W_macro k + _ = acc + (C_of_bool useRed a0 ⟨k, hk⟩ * C_of_bool useRed a1 ⟨k, hk⟩ *
          C_of_bool useRed a2 ⟨k, hk⟩ * W_macro k + _)
        rw [hok.1, hok.2.1, hok.2.2]; ring
      · have hc : (Nat.beq (C_of_bool useRed a0 ⟨k, hk⟩) 1 && Nat.beq (C_of_bool useRed a1 ⟨k, hk⟩) 1 &&
            Nat.beq (C_of_bool useRed a2 ⟨k, hk⟩) 1) = false := by
          cases h : (Nat.beq (C_of_bool useRed a0 ⟨k, hk⟩) 1 && Nat.beq (C_of_bool useRed a1 ⟨k, hk⟩) 1 &&
              Nat.beq (C_of_bool useRed a2 ⟨k, hk⟩) 1)
          · rfl
          · rw [Bool.and_eq_true, Bool.and_eq_true, nat_beq_iff, nat_beq_iff, nat_beq_iff] at h
            exact absurd ⟨h.1.1, h.1.2, h.2⟩ hok
        have hz : C_of_bool useRed a0 ⟨k, hk⟩ = 0 ∨ C_of_bool useRed a1 ⟨k, hk⟩ = 0 ∨ C_of_bool useRed a2 ⟨k, hk⟩ = 0 := by
          have := C_of_bool_le_one useRed a0 ⟨k, hk⟩; have := C_of_bool_le_one useRed a1 ⟨k, hk⟩; have := C_of_bool_le_one useRed a2 ⟨k, hk⟩; omega
        rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hih, hsp, Finset.sum_insert (by simp [x])]
        dsimp only [x]
        rcases hz with h0 | h0 | h0 <;> simp [h0]
  unfold Eval.EGCommon.countCommon3
  dsimp only
  have h := hgo 0 W_macro_list 0 (by rw [W_macro_list_len])
    (fun i hi => by simpa using W_macro_list_spec i (by rw [W_macro_list_len] at hi; exact hi))
  simp only [Nat.zero_le, Finset.filter_true, zero_add] at h
  rw [h]; apply Finset.sum_congr rfl; intro a3 _; simp [macroWt_w89a]

private lemma buildBitMasks_spec (useRed upperOnly : Bool) (cn : List ℕ)
    (hcn : ∀ x ∈ cn, x < 192) :
    (buildBitMasks useRed upperOnly cn).length = cn.length ∧
    ∀ i (hi : i < cn.length), ∀ j (hj : j < cn.length),
      (((buildBitMasks useRed upperOnly cn)[i]! >>> j) % 2 = 1) ↔
        ((if upperOnly then i < j else True) ∧
         C_of_bool useRed ⟨cn[i], hcn cn[i] (List.getElem_mem hi)⟩
                          ⟨cn[j], hcn cn[j] (List.getElem_mem hj)⟩ = 1) := by
  have hrow : ∀ (i : ℕ) (x : Fin 192) (j0 : ℕ) (ys : List ℕ) (m : ℕ),
      m < 2 ^ j0 → ∀ (hys : ∀ y ∈ ys, y < 192),
      let out := Eval.EGCommon.buildBitMasks.rowMask upperOnly i
        (mask4C useRed x.val).1 (mask4C useRed x.val).2.1 (mask4C useRed x.val).2.2.1 (mask4C useRed x.val).2.2.2 j0 ys m
      out < 2 ^ (j0 + ys.length) ∧
      (∀ r < j0, (out >>> r) % 2 = (m >>> r) % 2) ∧
      (∀ k (hk : k < ys.length), ((out >>> (j0 + k)) % 2 = 1) ↔
        ((if upperOnly then i < j0 + k else True) ∧
         C_of_bool useRed x ⟨ys[k], hys ys[k] (List.getElem_mem hk)⟩ = 1)) := by
    intro i x j0 ys
    induction ys generalizing j0 with
    | nil =>
      intro m hm _
      exact ⟨by simpa [Eval.EGCommon.buildBitMasks.rowMask] using hm, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons y ys' ih =>
      intro m hm hys
      have hy : y < 192 := hys y (by simp)
      have hys' : ∀ z ∈ ys', z < 192 := fun z hz => hys z (by simp [hz])
      have hmx := mask4C_spec useRed x.val y x.isLt hy
      let cond := (if upperOnly then Nat.ble (Nat.add i 1) j0 else true) &&
                  Nat.beq (getBit4 (mask4C useRed x.val).1 (mask4C useRed x.val).2.1
                    (mask4C useRed x.val).2.2.1 (mask4C useRed x.val).2.2.2 y) 1
      let m' := if cond then Nat.add m (Nat.shiftLeft 1 j0) else m
      have hm' : m' < 2 ^ (j0 + 1) := by
        dsimp only [m']; split_ifs
        · rw [nat_add_eq, nat_shl_eq, show 1 <<< j0 = 2 ^ j0 by simp [Nat.shiftLeft_eq], pow_succ]; omega
        · have : 2 ^ j0 ≤ 2 ^ (j0 + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j0); omega
      have hcond_iff : cond = true ↔ ((if upperOnly then i < j0 else True) ∧ C_of_bool useRed x ⟨y, hy⟩ = 1) := by
        dsimp only [cond]
        rw [Bool.and_eq_true, hmx, nat_beq_iff]
        cases upperOnly
        · simp
        · simp
      have ih' := ih (j0 + 1) m' hm' hys'
      simp only [Eval.EGCommon.buildBitMasks.rowMask] at ih' ⊢
      simp only [show Nat.add j0 1 = j0 + 1 from rfl, List.length_cons,
                 show j0 + (ys'.length + 1) = j0 + 1 + ys'.length by omega]
      refine ⟨ih'.1, fun r hr => ?_, fun k hk => ?_⟩
      · rw [ih'.2.1 r (by omega)]
        dsimp only [m']; split_ifs
        · rw [nat_add_eq, nat_shl_eq, bit_add_two_pow hm]; simp only [show r ≠ j0 by omega, ↓reduceIte]
        · rfl
      · cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [ih'.2.1 j0 (by omega)]
          dsimp only [m']; by_cases hc : cond = true
          · rw [ite_pos hc, nat_add_eq, nat_shl_eq, bit_add_two_pow hm, ite_pos rfl]
            exact ⟨fun _ => hcond_iff.mp hc, fun _ => rfl⟩
          · rw [ite_neg hc, bit_of_lt_pow hm le_rfl]
            exact ⟨fun h => by omega, fun h => absurd (hcond_iff.mpr h) hc⟩
        | succ k' =>
          have hk' : k' < ys'.length := Nat.lt_of_succ_lt_succ hk
          have hidx : j0 + (k' + 1) = j0 + 1 + k' := by omega
          simpa only [hidx, List.getElem_cons_succ] using ih'.2.2 k' hk'
  have hgo : ∀ (i0 : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < 192),
      let out := Eval.EGCommon.buildBitMasks.go useRed upperOnly cn i0 xs
      out.length = xs.length ∧
      ∀ k (hk : k < xs.length), ∀ j (hj : j < cn.length),
        ((out[k]! >>> j) % 2 = 1) ↔
          ((if upperOnly then i0 + k < j else True) ∧
           C_of_bool useRed ⟨xs[k], hxs xs[k] (List.getElem_mem hk)⟩
                            ⟨cn[j], hcn cn[j] (List.getElem_mem hj)⟩ = 1) := by
    intro i0 xs
    induction xs generalizing i0 with
    | nil => intro _; exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons x xs' ih =>
      intro hxs
      have hx : x < 192 := hxs x (by simp)
      have ih' := ih (i0 + 1) (fun z hz => hxs z (by simp [hz]))
      have hr := hrow i0 ⟨x, hx⟩ 0 cn 0 (by decide) hcn
      simp only [Eval.EGCommon.buildBitMasks.go, show Nat.add i0 1 = i0 + 1 from rfl] at ih' ⊢
      dsimp only at hr
      refine ⟨by simp [ih'.1], fun k hk j hj => ?_⟩
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem!_cons_zero, List.getElem_cons_zero]
        simpa using hr.2.2 j hj
      | succ k' =>
        have hk' : k' < xs'.length := Nat.lt_of_succ_lt_succ hk
        have hidx : i0 + (k' + 1) = i0 + 1 + k' := by omega
        simp only [List.getElem!_cons_succ, List.getElem_cons_succ, hidx]
        exact ih'.2 k' hk' j hj
  unfold buildBitMasks
  have hf := hgo 0 cn hcn
  exact ⟨hf.1, fun i hi j hj => by simpa using hf.2 i hi j hj⟩

private lemma buildDiagMasks_spec (nbs : List ℕ) (hnbs : ∀ x ∈ nbs, x < 192) :
    (buildDiagMasks nbs).1.length = nbs.length ∧
    (buildDiagMasks nbs).2.length = nbs.length ∧
    (∀ i (hi : i < nbs.length), ∀ j (hj : j < nbs.length),
      (((buildDiagMasks nbs).1[i]! >>> j) % 2 = 1) ↔
        (i = j ∧ C_blue89a ⟨nbs[i], hnbs nbs[i] (List.getElem_mem hi)⟩
                           ⟨nbs[j], hnbs nbs[j] (List.getElem_mem hj)⟩ = 1)) ∧
    (∀ i (hi : i < nbs.length), ∀ j (hj : j < nbs.length),
      (((buildDiagMasks nbs).2[i]! >>> j) % 2 = 1) ↔
        (i ≠ j ∧ C_blue89a ⟨nbs[i], hnbs nbs[i] (List.getElem_mem hi)⟩
                           ⟨nbs[j], hnbs nbs[j] (List.getElem_mem hj)⟩ = 1)) := by
  have hoff : ∀ (i : ℕ) (b1 : Fin 192) (j0 : ℕ) (ys : List ℕ) (m : ℕ),
      m < 2 ^ j0 → ∀ (hys : ∀ y ∈ ys, y < 192),
      let out := Eval.DiagCommon.buildDiagMasks.go.offGo i
        (mask4B b1.val).1 (mask4B b1.val).2.1 (mask4B b1.val).2.2.1 (mask4B b1.val).2.2.2 j0 ys m
      out < 2 ^ (j0 + ys.length) ∧
      (∀ r < j0, (out >>> r) % 2 = (m >>> r) % 2) ∧
      (∀ k (hk : k < ys.length), ((out >>> (j0 + k)) % 2 = 1) ↔
        (i ≠ j0 + k ∧ C_blue89a b1 ⟨ys[k], hys ys[k] (List.getElem_mem hk)⟩ = 1)) := by
    intro i b1 j0 ys
    induction ys generalizing j0 with
    | nil => intro m hm _; exact ⟨by simpa [Eval.DiagCommon.buildDiagMasks.go.offGo] using hm, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons b2 bs2 ih =>
      intro m hm hys
      have hb2 : b2 < 192 := hys b2 (by simp)
      have hmb := (mask4_spec b1.val b2 b1.isLt hb2).1
      let cond := (!Nat.beq i j0) && Nat.beq (getBit4 (mask4B b1.val).1 (mask4B b1.val).2.1
        (mask4B b1.val).2.2.1 (mask4B b1.val).2.2.2 b2) 1
      let m' := if cond then Nat.add m (Nat.shiftLeft 1 j0) else m
      have hm' : m' < 2 ^ (j0 + 1) := by
        dsimp only [m']; split_ifs
        · rw [nat_add_eq, nat_shl_eq, show 1 <<< j0 = 2 ^ j0 by simp [Nat.shiftLeft_eq], pow_succ]; omega
        · have : 2 ^ j0 ≤ 2 ^ (j0 + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j0); omega
      have hcond_iff : cond = true ↔ (i ≠ j0 ∧ C_blue89a b1 ⟨b2, hb2⟩ = 1) := by
        dsimp only [cond]
        rw [Bool.and_eq_true, Bool.not_eq_true', hmb, nat_beq_iff]
        have hne : Nat.beq i j0 = false ↔ i ≠ j0 := by
          constructor
          · intro hf heq; have := (nat_beq_iff i j0).mpr heq; rw [hf] at this; exact Bool.false_ne_true this
          · intro hne; exact nat_beq_false_of_ne hne
        rw [hne]; rfl
      have ih' := ih (j0 + 1) m' hm' (fun z hz => hys z (by simp [hz]))
      simp only [Eval.DiagCommon.buildDiagMasks.go.offGo] at ih' ⊢
      simp only [show Nat.add j0 1 = j0 + 1 from rfl, List.length_cons,
                 show j0 + (bs2.length + 1) = j0 + 1 + bs2.length by omega]
      refine ⟨ih'.1, fun r hr => ?_, fun k hk => ?_⟩
      · rw [ih'.2.1 r (by omega)]
        dsimp only [m']; split_ifs
        · rw [nat_add_eq, nat_shl_eq, bit_add_two_pow hm]; simp only [show r ≠ j0 by omega, ↓reduceIte]
        · rfl
      · cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [ih'.2.1 j0 (by omega)]
          dsimp only [m']; by_cases hc : cond = true
          · rw [ite_pos hc, nat_add_eq, nat_shl_eq, bit_add_two_pow hm, ite_pos rfl]
            exact ⟨fun _ => hcond_iff.mp hc, fun _ => rfl⟩
          · rw [ite_neg hc, bit_of_lt_pow hm le_rfl]
            exact ⟨fun h => by omega, fun h => absurd (hcond_iff.mpr h) hc⟩
        | succ k' =>
          have hk' : k' < bs2.length := Nat.lt_of_succ_lt_succ hk
          have hidx : j0 + (k' + 1) = j0 + 1 + k' := by omega
          simpa only [hidx, List.getElem_cons_succ] using ih'.2.2 k' hk'
  have hgo : ∀ (i0 : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < 192),
      let out := Eval.DiagCommon.buildDiagMasks.go nbs i0 xs
      out.1.length = xs.length ∧ out.2.length = xs.length ∧
      (∀ k (hk : k < xs.length), ∀ j (hj : j < nbs.length),
        ((out.1[k]! >>> j) % 2 = 1) ↔
          (i0 + k = j ∧ C_blue89a ⟨xs[k], hxs xs[k] (List.getElem_mem hk)⟩
                                  ⟨xs[k], hxs xs[k] (List.getElem_mem hk)⟩ = 1)) ∧
      (∀ k (hk : k < xs.length), ∀ j (hj : j < nbs.length),
        ((out.2[k]! >>> j) % 2 = 1) ↔
          (i0 + k ≠ j ∧ C_blue89a ⟨xs[k], hxs xs[k] (List.getElem_mem hk)⟩
                                  ⟨nbs[j], hnbs nbs[j] (List.getElem_mem hj)⟩ = 1)) := by
    intro i0 xs
    induction xs generalizing i0 with
    | nil => intro _; exact ⟨rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons b1 rest ih =>
      intro hxs
      have hb1 : b1 < 192 := hxs b1 (by simp)
      have ih' := ih (i0 + 1) (fun z hz => hxs z (by simp [hz]))
      have ho := hoff i0 ⟨b1, hb1⟩ 0 nbs 0 (by decide) hnbs
      have hmb := (mask4_spec b1 b1 hb1 hb1).1
      simp only [Eval.DiagCommon.buildDiagMasks.go, show Nat.add i0 1 = i0 + 1 from rfl] at ih' ⊢
      dsimp only at ho
      refine ⟨by simp [ih'.1], by simp [ih'.2.1], fun k hk j hj => ?_, fun k hk j hj => ?_⟩
      · cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem!_cons_zero, List.getElem_cons_zero]
          by_cases hc : C_blue89a ⟨b1, hb1⟩ ⟨b1, hb1⟩ = 1
          · have hbq : Nat.beq (getBit4 (mask4B b1).1 (mask4B b1).2.1 (mask4B b1).2.2.1 (mask4B b1).2.2.2 b1) 1 = true := by
              rw [hmb, nat_beq_iff]; exact hc
            simp only [hbq, ↓reduceIte, nat_shl_eq]
            have h0 := bit_add_two_pow (m := 0) (j := i0) (r := j) (by positivity)
            simp only [zero_add, Nat.zero_shiftRight, Nat.zero_mod] at h0
            rw [h0]; constructor
            · intro h
              by_cases hji : j = i0
              · exact ⟨hji.symm, hc⟩
              · rw [ite_neg hji] at h; omega
            · rintro ⟨rfl, _⟩; simp
          · have hbq : Nat.beq (getBit4 (mask4B b1).1 (mask4B b1).2.1 (mask4B b1).2.2.1 (mask4B b1).2.2.2 b1) 1 = false := by
              rw [hmb]; exact nat_beq_false_of_ne hc
            simp only [hbq, Bool.false_eq_true, ↓reduceIte]; simp [hc]
        | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have hidx : i0 + (k' + 1) = i0 + 1 + k' := by omega
          simp only [List.getElem!_cons_succ, List.getElem_cons_succ, hidx]
          exact ih'.2.2.1 k' hk' j hj
      · cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem!_cons_zero, List.getElem_cons_zero]
          simpa using ho.2.2 j hj
        | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have hidx : i0 + (k' + 1) = i0 + 1 + k' := by omega
          simp only [List.getElem!_cons_succ, List.getElem_cons_succ, hidx]
          exact ih'.2.2.2 k' hk' j hj
  unfold buildDiagMasks
  have hf := hgo 0 nbs hnbs
  refine ⟨hf.1, hf.2.1, fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · have h := hf.2.2.1 i hi j hj
    simp only [Nat.zero_add] at h
    rw [h]; constructor
    · rintro ⟨rfl, hc⟩; exact ⟨rfl, hc⟩
    · rintro ⟨rfl, hc⟩; exact ⟨rfl, hc⟩
  · simpa using hf.2.2.2 i hi j hj


def k3EdgeSum (useRed : Bool) (a0 a2 : Fin 192) : ℕ :=
  ∑ a1 : Fin 192,
    (∑ s0 : Fin 40, ∑ s2 : Fin 40,
      w89a a0 s0 * w89a a2 s2 * Fb89a a0 a2 s0 s2 * bMatSum w89a Fb89a a0 a1 a2 s0 s2) *
    (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
      C_of_bool useRed a2 a3 * macroWt w89a a3)

def pawEdgeSum (useRed : Bool) (a0 a2 : Fin 192) : ℕ :=
  ∑ a1 : Fin 192, ∑ s0 : Fin 40, ∑ s2 : Fin 40,
    w89a a0 s0 * w89a a2 s2 * Fb89a a0 a2 s0 s2 * bMatSum w89a Fb89a a0 a1 a2 s0 s2 *
    (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 s2)

def diamEdgeSum (useRed : Bool) (a0 a2 : Fin 192) : ℕ :=
  ∑ s0 : Fin 40, ∑ s2 : Fin 40,
    w89a a0 s0 * w89a a2 s2 * Fb89a a0 a2 s0 s2 *
    ∑ a1 : Fin 192, ∑ a3 : Fin 192, C_of_bool useRed a1 a3 *
      bMatSum w89a Fb89a a0 a1 a2 s0 s2 * bMatSum w89a Fb89a a0 a3 a2 s0 s2

def c4PairSum (a0 a2 a1 a3 : Fin 192) : ℕ :=
  ∑ s0 : Fin 40, ∑ s2 : Fin 40,
    w89a a0 s0 * w89a a2 s2 * bMatSum w89a Fb89a a0 a1 a2 s0 s2 * bMatSum w89a Fb89a a0 a3 a2 s0 s2

lemma c4PairSum_eq_zero_of_not_frac (a c b1 b2 : Fin 192)
    (h : isFrac a.val b1.val = false ∨ isFrac c.val b1.val = false ∨
         isFrac a.val b2.val = false ∨ isFrac c.val b2.val = false) :
    c4PairSum a c b1 b2 = 0 := by
  unfold c4PairSum
  apply Finset.sum_eq_zero; intro s0 _; apply Finset.sum_eq_zero; intro s2 _
  rcases h with h | h | h | h
  · rw [bMatSum_eq_zero_of_not_frac_left a b1 c s0 s2 h]; ring
  · rw [bMatSum_eq_zero_of_not_frac_right a b1 c s0 s2 h]; ring
  · rw [bMatSum_eq_zero_of_not_frac_left a b2 c s0 s2 h]; ring
  · rw [bMatSum_eq_zero_of_not_frac_right a b2 c s0 s2 h]; ring

theorem evalEGEdgeById_spec (e : ℕ) (he : e < 1248) :
    let p := edgeEnds e
    let h := edgeEnds_spec e he
    let a0 : Fin 192 := ⟨p.1, Nat.lt_trans h.1 h.2.1⟩
    let a2 : Fin 192 := ⟨p.2, h.2.1⟩
    let res := evalEGEdgeById e
    res.1 = k3EdgeSum false a0 a2 ∧
    res.2.1 = pawEdgeSum false a0 a2 + pawEdgeSum false a2 a0 ∧
    res.2.2.1 = diamEdgeSum false a0 a2 ∧
    res.2.2.2.1 = k3EdgeSum true a0 a2 ∧
    res.2.2.2.2.1 = pawEdgeSum true a0 a2 + pawEdgeSum true a2 a0 ∧
    res.2.2.2.2.2.1 = diamEdgeSum true a0 a2 ∧
    res.2.2.2.2.2.2 =
      if inCoverRedp a0.val a2.val then
        ∑ a1 : Fin 192, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3),
          C_redp89a a1 a3 * c4PairSum a0 a2 a1 a3
      else 0 := by
  have hee := edgeEnds_spec e he
  let a0 : Fin 192 := ⟨(edgeEnds e).1, Nat.lt_trans hee.1 hee.2.1⟩
  let a2 : Fin 192 := ⟨(edgeEnds e).2, hee.2.1⟩
  have hcn := commonNbs_spec a0 a2
  set cn := commonNbs a0.val a2.val
  set k := cn.length
  have hcert := all_blocks_certified e he
  have hsp := certBlockFull_spec _ _ (W_q_spec a0.val a0.isLt).1 (W_q_spec a2.val a2.isLt).1 _ _ _ _ _ _ _ hcert
  have hF02 : ∀ s u : Fin 40, spLookup ((spBlock e)[s.val]!) u.val = Fb89a a0 a2 s u := fun s u => by
    simp [Fb89a, a0, a2, hee.2.2.1, hee.1, hee.2.2.2.1]
  have hcn_mem : ∀ i (hi : i < k), cn[i] < 192 ∧ isFrac a0.val cn[i] = true ∧ isFrac a2.val cn[i] = true := by
    intro i hi
    have hm := List.getElem_mem hi
    have hlt := hcn.2.1 cn[i] hm
    exact ⟨hlt, (hcn.2.2 ⟨cn[i], hlt⟩).mp hm⟩
  have hcn_get : ∀ i (hi : i < k), cn[i]! = cn[i] := fun i hi => by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  let a1Of (i : ℕ) : Fin 192 := if hi : i < k then ⟨cn[i], (hcn_mem i hi).1⟩ else a0
  let A (i s t : ℕ) : ℕ :=
    if hs : s < 40 then if ht : t < 40 then Fb89a a0 (a1Of i) ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C (i u t : ℕ) : ℕ :=
    if hu : u < 40 then if ht : t < 40 then w89a (a1Of i) ⟨t, ht⟩ * Fb89a (a1Of i) a2 ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  have hB_eq : ∀ i (hi : i < k), ∀ s u : Fin 40,
      ∑ t ∈ Finset.range 40, A i s.val t * C i u.val t = bMatSum w89a Fb89a a0 (a1Of i) a2 s u := by
    intro i hi s u
    unfold bMatSum
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro t _
    simp only [A, C, s.isLt, u.isLt, t.isLt, dite_true]; ring
  have hlist_get : ∀ {α : Type} [Inhabited α] (f : ℕ → α) (i : ℕ) (hi : i < k),
      (cn.map f)[i]! = f cn[i] := fun f i hi => by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have hdir1 : ∀ i (hi : i < k), isFrac a0.val (a1Of i).val = true ∧ isFrac (a1Of i).val a2.val = true := by
    intro i hi
    have hm := hcn_mem i hi
    refine ⟨by simp [a1Of, hi, hm.2.1], ?_⟩
    rw [(macro_graph_props (a1Of i).val a2.val (a1Of i).isLt a2.isLt).2.1]
    simp [a1Of, hi, hm.2.2]
  have hdmB := buildBitMasks_spec false false cn hcn.2.1
  have hdmR := buildBitMasks_spec true false cn hcn.2.1
  have hc4R_spec : (if inCoverRedp a0.val a2.val then buildBitMasks true true cn else []) = [] ∨
      (if inCoverRedp a0.val a2.val then buildBitMasks true true cn else []).length = k := by
    split_ifs
    · right; exact (buildBitMasks_spec true true cn hcn.2.1).1
    · left; rfl
  have hev := evalEGEdgePre_spec k (W_q a0.val) (W_q a2.val) (spBlock e)
    (cn.map (fun a1 => pADir a0.val a1))
    (cn.map (fun a1 => pCDir a1 a2.val))
    (cn.map (fun a1 => pawVec false a0.val a2.val a1))
    (cn.map (fun a1 => pawVec true a0.val a2.val a1))
    (cn.map (fun a1 => pawVec false a2.val a0.val a1))
    (cn.map (fun a1 => pawVec true a2.val a0.val a1))
    (cn.map (fun a1 => Eval.EGCommon.countCommon3 false a0.val a1 a2.val))
    (cn.map (fun a1 => Eval.EGCommon.countCommon3 true a0.val a1 a2.val))
    (buildBitMasks false false cn) (buildBitMasks true false cn)
    (if inCoverRedp a0.val a2.val then buildBitMasks true true cn else [])
    A C
    (W_q_spec a0.val a0.isLt).1 (W_q_spec a2.val a2.isLt).1 hsp.1 hsp.2.2.2.2.2.2.2.1
    (by simp [k]) (by simp [k]) (by simp [k]) (by simp [k]) (by simp [k]) (by simp [k])
    (by simp [k]) (by simp [k]) hdmB.1 hdmR.1 hc4R_spec
    (fun i hi => by rw [hlist_get _ i hi]; exact (directed_tables_spec a0 (a1Of i) (hdir1 i hi).1).1 |> fun h => by simpa [a1Of, hi] using h)
    (fun i hi => by rw [hlist_get _ i hi]; exact (directed_tables_spec (a1Of i) a2 (hdir1 i hi).2).2.1 |> fun h => by simpa [a1Of, hi] using h)
    (fun i hi => by rw [hlist_get _ i hi]; exact (pawVec_spec false a0 a2 (a1Of i)).1 |> fun h => by simpa [a1Of, hi] using h)
    (fun i hi => by rw [hlist_get _ i hi]; exact (pawVec_spec true a0 a2 (a1Of i)).1 |> fun h => by simpa [a1Of, hi] using h)
    (fun i hi => by rw [hlist_get _ i hi]; exact (pawVec_spec false a2 a0 (a1Of i)).1 |> fun h => by simpa [a1Of, hi] using h)
    (fun i hi => by rw [hlist_get _ i hi]; exact (pawVec_spec true a2 a0 (a1Of i)).1 |> fun h => by simpa [a1Of, hi] using h)
    (fun i hi s hs t ht => by simp only [A, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
    (fun i hi u hu t ht => by
      simp only [C, hu, ht, dite_true]
      exact Nat.mul_le_mul ((W_q_spec (a1Of i).val (a1Of i).isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
    (fun i hi s hs => by
      rw [hlist_get _ i hi]
      have hd := (directed_tables_spec a0 (a1Of i) (hdir1 i hi).1).2.2.2.1 s hs
      simpa [a1Of, hi, A, hs] using hd)
    (fun i hi u hu => by
      rw [hlist_get _ i hi]
      have hd := (directed_tables_spec (a1Of i) a2 (hdir1 i hi).2).2.2.2.2.1 u hu
      simpa [a1Of, hi, C, hu] using hd)
  have hsum_cn : ∀ (F : Fin 192 → ℕ),
      (∀ a1 : Fin 192, (isFrac a0.val a1.val = false ∨ isFrac a2.val a1.val = false) → F a1 = 0) →
      ∑ i ∈ Finset.range k, F (a1Of i) = ∑ a1 : Fin 192, F a1 := by
    intro F hzero
    have hmap : ∑ i ∈ Finset.range k, F (a1Of i) =
        (cn.map (fun x => if hx : x < 192 then F ⟨x, hx⟩ else 0)).sum := by
      have hgen : ∀ (ls : List ℕ) (g : ℕ → ℕ),
          ∑ i ∈ Finset.range ls.length, g (ls[i]!) = (ls.map g).sum := by
        intro ls g; induction ls with
        | nil => simp
        | cons x xs ihl =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ihl]
          simp [add_comm]
      rw [← hgen cn (fun x => if hx : x < 192 then F ⟨x, hx⟩ else 0)]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [a1Of, hi', hcn_get i hi', (hcn_mem i hi').1]
    rw [hmap, list_sum_fin192_of_pairwise hcn.1 hcn.2.1
        (fun a1 => isFrac a0.val a1.val = true ∧ isFrac a2.val a1.val = true) hcn.2.2 F,
        Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a1 _
    cases hf0 : isFrac a0.val a1.val
    · simp [hzero a1 (Or.inl hf0)]
    · cases hf2 : isFrac a2.val a1.val
      · simp [hzero a1 (Or.inr hf2)]
      · simp
  have hsum_cn2 : ∀ (useRed : Bool) (F : Fin 192 → Fin 192 → ℕ),
      (∀ a1 a3, (isFrac a0.val a1.val = false ∨ isFrac a2.val a1.val = false) → F a1 a3 = 0) →
      (∀ a1 a3, (isFrac a0.val a3.val = false ∨ isFrac a2.val a3.val = false) → F a1 a3 = 0) →
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        (if ((buildBitMasks useRed false cn)[i]! >>> j) % 2 = 1 then F (a1Of i) (a1Of j) else 0) =
      ∑ a1 : Fin 192, ∑ a3 : Fin 192, C_of_bool useRed a1 a3 * F a1 a3 := by
    intro useRed F hz1 hz2
    have hbm := buildBitMasks_spec useRed false cn hcn.2.1
    have hinner : ∀ i ∈ Finset.range k,
        ∑ j ∈ Finset.range k,
          (if ((buildBitMasks useRed false cn)[i]! >>> j) % 2 = 1 then F (a1Of i) (a1Of j) else 0) =
        ∑ a3 : Fin 192, C_of_bool useRed (a1Of i) a3 * F (a1Of i) a3 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [← hsum_cn (fun a3 => C_of_bool useRed (a1Of i) a3 * F (a1Of i) a3)
          (fun a3 h => by rw [hz2 _ a3 h, mul_zero])]
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      have hiff := hbm.2 i hi' j hj'
      simp only [Bool.false_eq_true, ite_false, true_and] at hiff
      have h1 : (⟨cn[i], hcn.2.1 cn[i] (List.getElem_mem hi')⟩ : Fin 192) = a1Of i := by simp [a1Of, hi']
      have h2 : (⟨cn[j], hcn.2.1 cn[j] (List.getElem_mem hj')⟩ : Fin 192) = a1Of j := by simp [a1Of, hj']
      rw [h1, h2] at hiff
      by_cases hc : C_of_bool useRed (a1Of i) (a1Of j) = 1
      · simp only [hiff.mpr hc, ite_true, hc, one_mul]
      · have hc0 : C_of_bool useRed (a1Of i) (a1Of j) = 0 := by have := C_of_bool_le_one useRed (a1Of i) (a1Of j); omega
        simp only [show ¬(((buildBitMasks useRed false cn)[i]! >>> j) % 2 = 1) from fun h => hc (hiff.mp h),
          ite_false, hc0, zero_mul]
    rw [Finset.sum_congr rfl hinner]
    exact hsum_cn (fun a1 => ∑ a3 : Fin 192, C_of_bool useRed a1 a3 * F a1 a3)
      (fun a1 h => by apply Finset.sum_eq_zero; intro a3 _; rw [hz1 a1 a3 h, mul_zero])
  have hfin40_2 : ∀ G : Fin 40 → Fin 40 → ℕ,
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        (if hs : s < 40 then if hu : u < 40 then G ⟨s, hs⟩ ⟨u, hu⟩ else 0 else 0) =
      ∑ s : Fin 40, ∑ u : Fin 40, G s u := by
    intro G
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro s _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro u _
    simp [s.isLt, u.isLt]
  have hk3_slot : ∀ useRed : Bool,
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        (W_q a0.val)[s]! * (W_q a2.val)[u]! * spLookup ((spBlock e)[s]!) u *
        ∑ i ∈ Finset.range k, (∑ t ∈ Finset.range 40, A i s t * C i u t) *
          (cn.map (fun a1 => Eval.EGCommon.countCommon3 useRed a0.val a1 a2.val))[i]! =
      k3EdgeSum useRed a0 a2 := by
    intro useRed
    unfold k3EdgeSum
    have hstep : ∀ s (hs : s < 40), ∀ u (hu : u < 40),
        (W_q a0.val)[s]! * (W_q a2.val)[u]! * spLookup ((spBlock e)[s]!) u *
        ∑ i ∈ Finset.range k, (∑ t ∈ Finset.range 40, A i s t * C i u t) *
          (cn.map (fun a1 => Eval.EGCommon.countCommon3 useRed a0.val a1 a2.val))[i]! =
        ∑ a1 : Fin 192,
          w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
          bMatSum w89a Fb89a a0 a1 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
          (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
            C_of_bool useRed a2 a3 * macroWt w89a a3) := by
      intro s hs u hu
      rw [hF02 ⟨s, hs⟩ ⟨u, hu⟩, Finset.mul_sum]
      have hcongr : ∑ i ∈ Finset.range k,
            (W_q a0.val)[s]! * (W_q a2.val)[u]! * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
            ((∑ t ∈ Finset.range 40, A i s t * C i u t) *
              (cn.map (fun a1 => Eval.EGCommon.countCommon3 useRed a0.val a1 a2.val))[i]!) =
          ∑ i ∈ Finset.range k,
            w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
            bMatSum w89a Fb89a a0 (a1Of i) a2 ⟨s, hs⟩ ⟨u, hu⟩ *
            (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed (a1Of i) a3 *
              C_of_bool useRed a2 a3 * macroWt w89a a3) := by
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [hB_eq i hi' ⟨s, hs⟩ ⟨u, hu⟩, hlist_get _ i hi']
        have hcc : Eval.EGCommon.countCommon3 useRed a0.val cn[i] a2.val =
            ∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed (a1Of i) a3 *
              C_of_bool useRed a2 a3 * macroWt w89a a3 := by
          have := EGCommon_countCommon3_spec useRed a0 (a1Of i) a2
          simpa [a1Of, hi'] using this
        rw [hcc]; simp only [w89a]; ring
      rw [hcongr]
      exact hsum_cn
        (fun a1 => w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
          bMatSum w89a Fb89a a0 a1 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
          (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
            C_of_bool useRed a2 a3 * macroWt w89a a3))
        (fun a1 h => by
          rcases h with h0 | h2
          · rw [bMatSum_eq_zero_of_not_frac_left a0 a1 a2 _ _ h0]; ring
          · rw [bMatSum_eq_zero_of_not_frac_right a0 a1 a2 _ _ h2]; ring)
    have h1 : ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
          (W_q a0.val)[s]! * (W_q a2.val)[u]! * spLookup ((spBlock e)[s]!) u *
          ∑ i ∈ Finset.range k, (∑ t ∈ Finset.range 40, A i s t * C i u t) *
            (cn.map (fun a1 => Eval.EGCommon.countCommon3 useRed a0.val a1 a2.val))[i]! =
        ∑ s : Fin 40, ∑ u : Fin 40, ∑ a1 : Fin 192,
          w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * bMatSum w89a Fb89a a0 a1 a2 s u *
          (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 *
            C_of_bool useRed a2 a3 * macroWt w89a a3) := by
      rw [← hfin40_2]
      apply Finset.sum_congr rfl; intro s hs
      apply Finset.sum_congr rfl; intro u hu
      have hs' := Finset.mem_range.mp hs; have hu' := Finset.mem_range.mp hu
      simp only [hs', hu', dite_true]; exact hstep s hs' u hu'
    rw [h1]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a1 _
    simp_rw [← Finset.sum_mul]
  have hpaw_slot : ∀ useRed : Bool,
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        (W_q a0.val)[s]! * (W_q a2.val)[u]! * spLookup ((spBlock e)[s]!) u *
        ∑ i ∈ Finset.range k, (∑ t ∈ Finset.range 40, A i s t * C i u t) *
          (((cn.map (fun a1 => pawVec useRed a0.val a2.val a1))[i]!)[s]! +
           ((cn.map (fun a1 => pawVec useRed a2.val a0.val a1))[i]!)[u]!) =
      pawEdgeSum useRed a0 a2 + pawEdgeSum useRed a2 a0 := by
    intro useRed
    unfold pawEdgeSum
    have hstep : ∀ s (hs : s < 40), ∀ u (hu : u < 40),
        (W_q a0.val)[s]! * (W_q a2.val)[u]! * spLookup ((spBlock e)[s]!) u *
        ∑ i ∈ Finset.range k, (∑ t ∈ Finset.range 40, A i s t * C i u t) *
          (((cn.map (fun a1 => pawVec useRed a0.val a2.val a1))[i]!)[s]! +
           ((cn.map (fun a1 => pawVec useRed a2.val a0.val a1))[i]!)[u]!) =
        (∑ a1 : Fin 192,
          w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
          bMatSum w89a Fb89a a0 a1 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
          (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 ⟨u, hu⟩)) +
        (∑ a1 : Fin 192,
          w89a a2 ⟨u, hu⟩ * w89a a0 ⟨s, hs⟩ * Fb89a a2 a0 ⟨u, hu⟩ ⟨s, hs⟩ *
          bMatSum w89a Fb89a a2 a1 a0 ⟨u, hu⟩ ⟨s, hs⟩ *
          (∑ a3 : Fin 192, C_of_bool useRed a2 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a0 a3 ⟨s, hs⟩)) := by
      intro s hs u hu
      rw [hF02 ⟨s, hs⟩ ⟨u, hu⟩, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hcongr : ∑ i ∈ Finset.range k,
            (W_q a0.val)[s]! * (W_q a2.val)[u]! * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
            ((∑ t ∈ Finset.range 40, A i s t * C i u t) *
              (((cn.map (fun a1 => pawVec useRed a0.val a2.val a1))[i]!)[s]! +
               ((cn.map (fun a1 => pawVec useRed a2.val a0.val a1))[i]!)[u]!)) =
          ∑ i ∈ Finset.range k,
            (w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
              bMatSum w89a Fb89a a0 (a1Of i) a2 ⟨s, hs⟩ ⟨u, hu⟩ *
              (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed (a1Of i) a3 * fwSum w89a Fb89a a2 a3 ⟨u, hu⟩) +
             w89a a2 ⟨u, hu⟩ * w89a a0 ⟨s, hs⟩ * Fb89a a2 a0 ⟨u, hu⟩ ⟨s, hs⟩ *
              bMatSum w89a Fb89a a2 (a1Of i) a0 ⟨u, hu⟩ ⟨s, hs⟩ *
              (∑ a3 : Fin 192, C_of_bool useRed a2 a3 * C_of_bool useRed (a1Of i) a3 * fwSum w89a Fb89a a0 a3 ⟨s, hs⟩)) := by
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [hB_eq i hi' ⟨s, hs⟩ ⟨u, hu⟩, hlist_get _ i hi', hlist_get _ i hi']
        have hp0 := (pawVec_spec useRed a0 a2 (a1Of i)).2 ⟨s, hs⟩
        have hp2 := (pawVec_spec useRed a2 a0 (a1Of i)).2 ⟨u, hu⟩
        simp only [a1Of, hi', dite_true] at hp0 hp2
        rw [hp0, hp2, Fb89a_symm a2 a0 ⟨u, hu⟩ ⟨s, hs⟩, bMatSum_symm_ends a0 (a1Of i) a2 ⟨s, hs⟩ ⟨u, hu⟩]
        simp only [w89a, a1Of, hi', dite_true]; ring
      rw [hcongr]
      exact hsum_cn
        (fun a1 =>
          w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ * Fb89a a0 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
            bMatSum w89a Fb89a a0 a1 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
            (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 ⟨u, hu⟩) +
          w89a a2 ⟨u, hu⟩ * w89a a0 ⟨s, hs⟩ * Fb89a a2 a0 ⟨u, hu⟩ ⟨s, hs⟩ *
            bMatSum w89a Fb89a a2 a1 a0 ⟨u, hu⟩ ⟨s, hs⟩ *
            (∑ a3 : Fin 192, C_of_bool useRed a2 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a0 a3 ⟨s, hs⟩))
        (fun a1 h => by
          rcases h with h0 | h2
          · rw [bMatSum_eq_zero_of_not_frac_left a0 a1 a2 _ _ h0,
                bMatSum_eq_zero_of_not_frac_right a2 a1 a0 _ _ h0]; ring
          · rw [bMatSum_eq_zero_of_not_frac_right a0 a1 a2 _ _ h2,
                bMatSum_eq_zero_of_not_frac_left a2 a1 a0 _ _ h2]; ring)
    have h1 : ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
          (W_q a0.val)[s]! * (W_q a2.val)[u]! * spLookup ((spBlock e)[s]!) u *
          ∑ i ∈ Finset.range k, (∑ t ∈ Finset.range 40, A i s t * C i u t) *
            (((cn.map (fun a1 => pawVec useRed a0.val a2.val a1))[i]!)[s]! +
             ((cn.map (fun a1 => pawVec useRed a2.val a0.val a1))[i]!)[u]!) =
        (∑ s : Fin 40, ∑ u : Fin 40, ∑ a1 : Fin 192,
          w89a a0 s * w89a a2 u * Fb89a a0 a2 s u * bMatSum w89a Fb89a a0 a1 a2 s u *
          (∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 u)) +
        (∑ s : Fin 40, ∑ u : Fin 40, ∑ a1 : Fin 192,
          w89a a2 u * w89a a0 s * Fb89a a2 a0 u s * bMatSum w89a Fb89a a2 a1 a0 u s *
          (∑ a3 : Fin 192, C_of_bool useRed a2 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a0 a3 s)) := by
      rw [← Finset.sum_add_distrib]
      conv_rhs => arg 2; ext s; rw [← Finset.sum_add_distrib]
      rw [← hfin40_2]
      apply Finset.sum_congr rfl; intro s hs
      apply Finset.sum_congr rfl; intro u hu
      have hs' := Finset.mem_range.mp hs; have hu' := Finset.mem_range.mp hu
      simp only [hs', hu', dite_true]; exact hstep s hs' u hu'
    rw [h1]
    apply congrArg₂ (· + ·)
    · conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    · conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a1 _
      exact Finset.sum_comm
  have hdiam_slot : ∀ useRed : Bool,
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        (W_q a0.val)[s]! * (W_q a2.val)[u]! * spLookup ((spBlock e)[s]!) u *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (if ((buildBitMasks useRed false cn)[i]! >>> j) % 2 = 1 then
            (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
      diamEdgeSum useRed a0 a2 := by
    intro useRed
    unfold diamEdgeSum
    rw [← hfin40_2]
    apply Finset.sum_congr rfl; intro s hs
    apply Finset.sum_congr rfl; intro u hu
    have hs' := Finset.mem_range.mp hs; have hu' := Finset.mem_range.mp hu
    simp only [hs', hu', dite_true, hF02 ⟨s, hs'⟩ ⟨u, hu'⟩, w89a]
    refine congrArg₂ (· * ·) rfl ?_
    have hcongr : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (if ((buildBitMasks useRed false cn)[i]! >>> j) % 2 = 1 then
            (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (if ((buildBitMasks useRed false cn)[i]! >>> j) % 2 = 1 then
            bMatSum w89a Fb89a a0 (a1Of i) a2 ⟨s, hs'⟩ ⟨u, hu'⟩ *
            bMatSum w89a Fb89a a0 (a1Of j) a2 ⟨s, hs'⟩ ⟨u, hu'⟩ else 0) := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      rw [hB_eq i (Finset.mem_range.mp hi) ⟨s, hs'⟩ ⟨u, hu'⟩,
          hB_eq j (Finset.mem_range.mp hj) ⟨s, hs'⟩ ⟨u, hu'⟩]
    rw [hcongr]
    have h2 := hsum_cn2 useRed (fun a1 a3 => bMatSum w89a Fb89a a0 a1 a2 ⟨s, hs'⟩ ⟨u, hu'⟩ *
                                             bMatSum w89a Fb89a a0 a3 a2 ⟨s, hs'⟩ ⟨u, hu'⟩)
      (fun a1 a3 h => by
        rcases h with h0 | h2
        · rw [bMatSum_eq_zero_of_not_frac_left _ _ _ _ _ h0, zero_mul]
        · rw [bMatSum_eq_zero_of_not_frac_right _ _ _ _ _ h2, zero_mul])
      (fun a1 a3 h => by
        rcases h with h0 | h2
        · rw [bMatSum_eq_zero_of_not_frac_left _ _ _ _ _ h0, mul_zero]
        · rw [bMatSum_eq_zero_of_not_frac_right _ _ _ _ _ h2, mul_zero])
    rw [h2]
    apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a3 _; ring
  unfold evalEGEdgeById
  dsimp only at hev ⊢
  refine ⟨by rw [hev.1]; exact hk3_slot false,
          by rw [hev.2.1]; exact hpaw_slot false,
          by rw [hev.2.2.1]; exact hdiam_slot false,
          by rw [hev.2.2.2.1]; exact hk3_slot true,
          by rw [hev.2.2.2.2.1]; exact hpaw_slot true,
          by rw [hev.2.2.2.2.2.1]; exact hdiam_slot true, ?_⟩
  have hcov_a02 : inCoverRedp a0.val a2.val = inCoverRedp (edgeEnds e).1 (edgeEnds e).2 := rfl
  rw [hev.2.2.2.2.2.2, hcov_a02]
  by_cases hcov : inCoverRedp (edgeEnds e).1 (edgeEnds e).2 = true
  · rw [ite_pos hcov, ite_pos hcov]
    have hc4_bm := buildBitMasks_spec true true cn hcn.2.1
    by_cases hempty : (buildBitMasks true true cn).isEmpty = true
    · have hk0 : k = 0 := by
        have hnil := List.isEmpty_iff.mp hempty
        have := hc4_bm.1; rw [hnil] at this; exact this.symm
      rw [ite_pos hempty]; symm
      apply Finset.sum_eq_zero; intro a1 _
      apply Finset.sum_eq_zero; intro a3 _
      have hnot : isFrac a0.val a1.val = false ∨ isFrac a2.val a1.val = false := by
        cases h1 : isFrac a0.val a1.val
        · exact Or.inl rfl
        · cases h2 : isFrac a2.val a1.val
          · exact Or.inr rfl
          · have hmem := (hcn.2.2 a1).mpr ⟨h1, h2⟩
            rw [List.eq_nil_of_length_eq_zero hk0] at hmem; simp at hmem
      rcases hnot with h0 | h2
      · rw [c4PairSum_eq_zero_of_not_frac a0 a2 a1 a3 (Or.inl h0), mul_zero]
      · rw [c4PairSum_eq_zero_of_not_frac a0 a2 a1 a3 (Or.inr (Or.inl h2)), mul_zero]
    · rw [ite_neg hempty]
      have hord : ∀ i (hi : i < k), ∀ j (hj : j < k), i < j ↔ a1Of i < a1Of j := by
        intro i hi j hj
        have hpw := List.pairwise_iff_getElem.mp hcn.1
        simp only [a1Of, hi, hj, dite_true, Fin.lt_def]
        constructor
        · exact hpw i j hi hj
        · intro hlt
          rcases lt_trichotomy i j with h | rfl | h
          · exact h
          · exact absurd hlt (Nat.lt_irrefl _)
          · have := hpw j i hj hi h; omega
      have hinner : ∀ s (hs : s < 40), ∀ u (hu : u < 40),
          (W_q a0.val)[s]! * (W_q a2.val)[u]! *
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
            (if ((buildBitMasks true true cn)[i]! >>> j) % 2 = 1 then
              (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
          ∑ a1 : Fin 192, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3),
            C_redp89a a1 a3 * (w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ *
              bMatSum w89a Fb89a a0 a1 a2 ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a0 a3 a2 ⟨s, hs⟩ ⟨u, hu⟩) := by
        intro s hs u hu
        rw [Finset.mul_sum]
        have h1 : ∑ i ∈ Finset.range k, (W_q a0.val)[s]! * (W_q a2.val)[u]! *
              ∑ j ∈ Finset.range k, (if ((buildBitMasks true true cn)[i]! >>> j) % 2 = 1 then
                (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
            ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
              (if a1Of i < a1Of j then C_redp89a (a1Of i) (a1Of j) *
                (w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ *
                  bMatSum w89a Fb89a a0 (a1Of i) a2 ⟨s, hs⟩ ⟨u, hu⟩ *
                  bMatSum w89a Fb89a a0 (a1Of j) a2 ⟨s, hs⟩ ⟨u, hu⟩) else 0) := by
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hiff := hc4_bm.2 i hi' j hj'
          simp only [ite_true] at hiff
          have h1' : (⟨cn[i], hcn.2.1 cn[i] (List.getElem_mem hi')⟩ : Fin 192) = a1Of i := by simp [a1Of, hi']
          have h2' : (⟨cn[j], hcn.2.1 cn[j] (List.getElem_mem hj')⟩ : Fin 192) = a1Of j := by simp [a1Of, hj']
          rw [h1', h2', hord i hi' j hj'] at hiff
          rw [hB_eq i hi' ⟨s, hs⟩ ⟨u, hu⟩, hB_eq j hj' ⟨s, hs⟩ ⟨u, hu⟩]
          by_cases hlt : a1Of i < a1Of j
          · by_cases hc : C_redp89a (a1Of i) (a1Of j) = 1
            · simp only [hiff.mpr ⟨hlt, hc⟩, hlt, ite_true, hc, one_mul, w89a]; ring
            · have hc0 : C_redp89a (a1Of i) (a1Of j) = 0 := by have := C_redp_le_one (a1Of i).val (a1Of j).val; unfold C_redp89a at hc ⊢; omega
              simp only [show ¬(((buildBitMasks true true cn)[i]! >>> j) % 2 = 1) from fun h => hc (hiff.mp h).2,
                hlt, ite_false, ite_true, hc0, zero_mul, mul_zero]
          · simp only [show ¬(((buildBitMasks true true cn)[i]! >>> j) % 2 = 1) from fun h => hlt (hiff.mp h).1,
              hlt, ite_false, mul_zero]
        rw [h1]
        have h2 : ∀ i ∈ Finset.range k,
            ∑ j ∈ Finset.range k,
              (if a1Of i < a1Of j then C_redp89a (a1Of i) (a1Of j) *
                (w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ *
                  bMatSum w89a Fb89a a0 (a1Of i) a2 ⟨s, hs⟩ ⟨u, hu⟩ *
                  bMatSum w89a Fb89a a0 (a1Of j) a2 ⟨s, hs⟩ ⟨u, hu⟩) else 0) =
            ∑ a3 ∈ Finset.univ.filter (fun a3 => a1Of i < a3),
              C_redp89a (a1Of i) a3 *
                (w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ *
                  bMatSum w89a Fb89a a0 (a1Of i) a2 ⟨s, hs⟩ ⟨u, hu⟩ *
                  bMatSum w89a Fb89a a0 a3 a2 ⟨s, hs⟩ ⟨u, hu⟩) := by
          intro i _
          rw [Finset.sum_filter]
          exact hsum_cn
            (fun a3 => if a1Of i < a3 then C_redp89a (a1Of i) a3 *
              (w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ *
                bMatSum w89a Fb89a a0 (a1Of i) a2 ⟨s, hs⟩ ⟨u, hu⟩ *
                bMatSum w89a Fb89a a0 a3 a2 ⟨s, hs⟩ ⟨u, hu⟩) else 0)
            (fun a3 h => by
              split_ifs
              · rcases h with h0 | h2
                · rw [bMatSum_eq_zero_of_not_frac_left _ _ _ _ _ h0]; ring
                · rw [bMatSum_eq_zero_of_not_frac_right _ _ _ _ _ h2]; ring
              · rfl)
        rw [Finset.sum_congr rfl h2]
        exact hsum_cn
          (fun a1 => ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3),
            C_redp89a a1 a3 * (w89a a0 ⟨s, hs⟩ * w89a a2 ⟨u, hu⟩ *
              bMatSum w89a Fb89a a0 a1 a2 ⟨s, hs⟩ ⟨u, hu⟩ *
              bMatSum w89a Fb89a a0 a3 a2 ⟨s, hs⟩ ⟨u, hu⟩))
          (fun a1 h => by
            apply Finset.sum_eq_zero; intro a3 _
            rcases h with h0 | h2
            · rw [bMatSum_eq_zero_of_not_frac_left _ _ _ _ _ h0]; ring
            · rw [bMatSum_eq_zero_of_not_frac_right _ _ _ _ _ h2]; ring)
      have htot : ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
            (W_q a0.val)[s]! * (W_q a2.val)[u]! *
            ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
              (if ((buildBitMasks true true cn)[i]! >>> j) % 2 = 1 then
                (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
          ∑ s : Fin 40, ∑ u : Fin 40, ∑ a1 : Fin 192, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 < a3),
            C_redp89a a1 a3 * (w89a a0 s * w89a a2 u * bMatSum w89a Fb89a a0 a1 a2 s u * bMatSum w89a Fb89a a0 a3 a2 s u) := by
        rw [← hfin40_2]
        apply Finset.sum_congr rfl; intro s hs
        apply Finset.sum_congr rfl; intro u hu
        have hs' := Finset.mem_range.mp hs; have hu' := Finset.mem_range.mp hu
        simp only [hs', hu', dite_true]; exact hinner s hs' u hu'
      rw [htot]
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a1 _
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a3 _
      simp_rw [← Finset.mul_sum]; rfl
  · rw [ite_neg hcov, ite_neg hcov]; simp only [List.isEmpty_nil, ite_true]

lemma evalEGList_spec :
    ∀ (es : List ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      let res := evalEGList es acc
      res.1 = acc.1 + (es.map (fun e => (evalEGEdgeById e).1)).sum ∧
      res.2.1 = acc.2.1 + (es.map (fun e => (evalEGEdgeById e).2.1)).sum ∧
      res.2.2.1 = acc.2.2.1 + (es.map (fun e => (evalEGEdgeById e).2.2.1)).sum ∧
      res.2.2.2.1 = acc.2.2.2.1 + (es.map (fun e => (evalEGEdgeById e).2.2.2.1)).sum ∧
      res.2.2.2.2.1 = acc.2.2.2.2.1 + (es.map (fun e => (evalEGEdgeById e).2.2.2.2.1)).sum ∧
      res.2.2.2.2.2.1 = acc.2.2.2.2.2.1 + (es.map (fun e => (evalEGEdgeById e).2.2.2.2.2.1)).sum ∧
      res.2.2.2.2.2.2 = acc.2.2.2.2.2.2 + (es.map (fun e => (evalEGEdgeById e).2.2.2.2.2.2)).sum
  | [], (a1, a2, a3, a4, a5, a6, a7) => by simp [evalEGList]
  | e :: es, (a1, a2, a3, a4, a5, a6, a7) => by
    simp only [evalEGList, List.map_cons, List.sum_cons, nat_add_eq]
    have ih := evalEGList_spec es (a1 + (evalEGEdgeById e).1, a2 + (evalEGEdgeById e).2.1,
      a3 + (evalEGEdgeById e).2.2.1, a4 + (evalEGEdgeById e).2.2.2.1,
      a5 + (evalEGEdgeById e).2.2.2.2.1, a6 + (evalEGEdgeById e).2.2.2.2.2.1,
      a7 + (evalEGEdgeById e).2.2.2.2.2.2)
    refine ⟨by rw [ih.1]; ring, by rw [ih.2.1]; ring, by rw [ih.2.2.1]; ring,
            by rw [ih.2.2.2.1]; ring, by rw [ih.2.2.2.2.1]; ring,
            by rw [ih.2.2.2.2.2.1]; ring, by rw [ih.2.2.2.2.2.2]; ring⟩

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ e ∈ Finset.range n, f e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

theorem subgraphSum_repK3_eq_eg (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repK3 =
      2 * ((List.range 1248).map (fun e =>
        if useRed then (evalEGEdgeById e).2.2.2.1 else (evalEGEdgeById e).1)).sum := by
  rw [subgraphSum_repK3]
  have hsym : ∀ a0 a2, k3EdgeSum useRed a0 a2 = k3EdgeSum useRed a2 a0 := fun a0 a2 => by
    unfold k3EdgeSum
    apply Finset.sum_congr rfl; intro a1 _
    apply congrArg₂ (· * ·)
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s2 _; apply Finset.sum_congr rfl; intro s0 _
      rw [Fb89a_symm a0 a2 s0 s2, bMatSum_symm_ends a2 a1 a0 s2 s0]; ring
    · apply Finset.sum_congr rfl; intro a3 _; ring
  have hzero : ∀ a0 a2 : Fin 192, isFrac a0.val a2.val = false → k3EdgeSum useRed a0 a2 = 0 := fun a0 a2 hf => by
    have hz : ∀ s0 s2 : Fin 40, Fb89a a0 a2 s0 s2 = 0 := fun s0 s2 => Fb89a_eq_zero_of_not_frac a0 a2 s0 s2 hf
    simp only [k3EdgeSum, hz, mul_zero, zero_mul, Finset.sum_const_zero]
  have hirr : ∀ a, k3EdgeSum useRed a a = 0 := fun a =>
    hzero a a ((macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl).1
  change ∑ a0 : Fin 192, ∑ a2 : Fin 192, k3EdgeSum useRed a0 a2 = _
  rw [sum_fin2_irrefl_symm (k3EdgeSum useRed) hsym hirr,
      ← sum_edgeIds_eq_ordered_frac (k3EdgeSum useRed) hzero, list_range_map_sum]
  apply congrArg (2 * ·); apply Finset.sum_congr rfl; intro e he
  have hee := edgeEnds_spec e (Finset.mem_range.mp he)
  have h192 : (edgeEnds e).1 < 192 ∧ (edgeEnds e).2 < 192 := ⟨by omega, hee.2.1⟩
  have hev := evalEGEdgeById_spec e (Finset.mem_range.mp he)
  simp only [h192, and_self, dite_true]
  cases useRed
  · exact hev.1.symm
  · exact hev.2.2.2.1.symm

theorem subgraphSum_repPaw_eq_eg (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repPaw =
      ((List.range 1248).map (fun e =>
        if useRed then (evalEGEdgeById e).2.2.2.2.1 else (evalEGEdgeById e).2.1)).sum := by
  rw [subgraphSum_repPaw]
  let g (a0 a2 : Fin 192) : ℕ := pawEdgeSum useRed a0 a2 + pawEdgeSum useRed a2 a0
  have hgsym : ∀ a0 a2, g a0 a2 = g a2 a0 := fun a0 a2 => Nat.add_comm _ _
  have hzero : ∀ a0 a2 : Fin 192, isFrac a0.val a2.val = false → g a0 a2 = 0 := fun a0 a2 hf => by
    have hf' : isFrac a2.val a0.val = false := by
      rw [← (macro_graph_props a0.val a2.val a0.isLt a2.isLt).2.1]; exact hf
    have hz1 : ∀ s0 s2 : Fin 40, Fb89a a0 a2 s0 s2 = 0 := fun s0 s2 => Fb89a_eq_zero_of_not_frac a0 a2 s0 s2 hf
    have hz2 : ∀ s0 s2 : Fin 40, Fb89a a2 a0 s0 s2 = 0 := fun s0 s2 => Fb89a_eq_zero_of_not_frac a2 a0 s0 s2 hf'
    simp only [g, pawEdgeSum, hz1, hz2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hgirr : ∀ a, g a a = 0 := fun a =>
    hzero a a ((macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl).1
  have h1 : ∑ a0 : Fin 192, ∑ a2 : Fin 192, pawEdgeSum useRed a0 a2 =
      ∑ a0 : Fin 192, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 < a2), g a0 a2 := by
    have hd : 2 * ∑ a0 : Fin 192, ∑ a2 : Fin 192, pawEdgeSum useRed a0 a2 =
        ∑ a0 : Fin 192, ∑ a2 : Fin 192, g a0 a2 := by
      simp only [g, Finset.sum_add_distrib]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      ring
    have ho := sum_fin2_irrefl_symm g hgsym hgirr
    omega
  change ∑ a0 : Fin 192, ∑ a2 : Fin 192, pawEdgeSum useRed a0 a2 = _
  rw [h1, ← sum_edgeIds_eq_ordered_frac g hzero, list_range_map_sum]
  apply Finset.sum_congr rfl; intro e he
  have hee := edgeEnds_spec e (Finset.mem_range.mp he)
  have h192 : (edgeEnds e).1 < 192 ∧ (edgeEnds e).2 < 192 := ⟨by omega, hee.2.1⟩
  have hev := evalEGEdgeById_spec e (Finset.mem_range.mp he)
  simp only [h192, and_self, dite_true, g]
  cases useRed
  · exact hev.2.1.symm
  · exact hev.2.2.2.2.1.symm

theorem subgraphSum_repDiam_eq_eg (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repDiam =
      2 * ((List.range 1248).map (fun e =>
        if useRed then (evalEGEdgeById e).2.2.2.2.2.1 else (evalEGEdgeById e).2.2.1)).sum := by
  rw [subgraphSum_repDiam w89a (C_of_bool useRed) Fb89a Fb89a_symm]
  have hsym : ∀ a0 a2, diamEdgeSum useRed a0 a2 = diamEdgeSum useRed a2 a0 := fun a0 a2 => by
    unfold diamEdgeSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s2 _; apply Finset.sum_congr rfl; intro s0 _
    rw [Fb89a_symm a0 a2 s0 s2]
    have hmul : w89a a0 s0 * w89a a2 s2 * Fb89a a2 a0 s2 s0 = w89a a2 s2 * w89a a0 s0 * Fb89a a2 a0 s2 s0 := by ring
    rw [hmul]; refine congrArg₂ (· * ·) rfl ?_
    apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a3 _
    rw [bMatSum_symm_ends a2 a1 a0 s2 s0, bMatSum_symm_ends a2 a3 a0 s2 s0]
  have hzero : ∀ a0 a2 : Fin 192, isFrac a0.val a2.val = false → diamEdgeSum useRed a0 a2 = 0 := fun a0 a2 hf => by
    have hz : ∀ s0 s2 : Fin 40, Fb89a a0 a2 s0 s2 = 0 := fun s0 s2 => Fb89a_eq_zero_of_not_frac a0 a2 s0 s2 hf
    simp only [diamEdgeSum, hz, mul_zero, zero_mul, Finset.sum_const_zero]
  have hirr : ∀ a, diamEdgeSum useRed a a = 0 := fun a =>
    hzero a a ((macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl).1
  change ∑ a0 : Fin 192, ∑ a2 : Fin 192, diamEdgeSum useRed a0 a2 = _
  rw [sum_fin2_irrefl_symm (diamEdgeSum useRed) hsym hirr,
      ← sum_edgeIds_eq_ordered_frac (diamEdgeSum useRed) hzero, list_range_map_sum]
  apply congrArg (2 * ·); apply Finset.sum_congr rfl; intro e he
  have hee := edgeEnds_spec e (Finset.mem_range.mp he)
  have h192 : (edgeEnds e).1 < 192 ∧ (edgeEnds e).2 < 192 := ⟨by omega, hee.2.1⟩
  have hev := evalEGEdgeById_spec e (Finset.mem_range.mp he)
  simp only [h192, and_self, dite_true]
  cases useRed
  · exact hev.2.2.1.symm
  · exact hev.2.2.2.2.2.1.symm


theorem evalDiagNodeById_spec (a : Fin 192) :
    evalDiagNodeById a.val =
      C_blue89a a a *
        ((∑ b : Fin 192, C_blue89a b b * c4PairSum a a b b) +
         2 * ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
           C_blue89a b1 b2 * c4PairSum a a b1 b2) := by
  unfold evalDiagNodeById
  by_cases hca0 : C_blue a.val a.val = 0
  · simp only [(nat_beq_iff _ _).mpr hca0, ↓reduceIte]
    simp [C_blue89a, hca0]
  · have hca1 : C_blue a.val a.val = 1 := by have := C_blue_le_one a.val a.val; omega
    have hbq : Nat.beq (C_blue a.val a.val) 0 = false := nat_beq_false_of_ne hca0
    simp only [hbq, Bool.false_eq_true, ↓reduceIte]
    have hnb := nb_list_spec a.val a.isLt
    set nbs := nb_list a.val
    set k := nbs.length
    have hbm := buildDiagMasks_spec nbs hnb.2.1
    have hnbs_mem : ∀ i (hi : i < k), nbs[i] < 192 ∧ isFrac a.val nbs[i] = true := fun i hi =>
      ⟨hnb.2.1 nbs[i] (List.getElem_mem hi), (hnb.2.2 nbs[i] (hnb.2.1 nbs[i] (List.getElem_mem hi))).mp (List.getElem_mem hi)⟩
    let bOf (i : ℕ) : Fin 192 := if hi : i < k then ⟨nbs[i], (hnbs_mem i hi).1⟩ else a
    let A (i s t : ℕ) : ℕ :=
      if hs : s < 40 then if ht : t < 40 then Fb89a a (bOf i) ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
    let C (i u t : ℕ) : ℕ :=
      if hu : u < 40 then if ht : t < 40 then w89a (bOf i) ⟨t, ht⟩ * Fb89a (bOf i) a ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
    have hG_eq : ∀ i (hi : i < k), ∀ s u : Fin 40,
        ∑ t ∈ Finset.range 40, A i s.val t * C i u.val t = bMatSum w89a Fb89a a (bOf i) a s u := by
      intro i hi s u; unfold bMatSum
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro t _
      simp only [A, C, s.isLt, u.isLt, t.isLt, dite_true]; ring
    have hlist_get : ∀ {α : Type} [Inhabited α] (f : ℕ → α) (i : ℕ) (hi : i < k),
        (nbs.map f)[i]! = f nbs[i] := fun f i hi => by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    have hdir : ∀ i (hi : i < k), isFrac a.val (bOf i).val = true ∧ isFrac (bOf i).val a.val = true := by
      intro i hi
      have hm := hnbs_mem i hi
      refine ⟨by simp [bOf, hi, hm.2], ?_⟩
      rw [(macro_graph_props (bOf i).val a.val (bOf i).isLt a.isLt).2.1]
      simp [bOf, hi, hm.2]
    have hev := evalDiagNodePre_spec k (W_q a.val) (nbs.map (fun b => pADir a.val b))
      (nbs.map (fun b => pCDir b a.val)) (buildDiagMasks nbs).1 (buildDiagMasks nbs).2 A C
      (W_q_spec a.val a.isLt).1 (by simp [k]) (by simp [k]) hbm.1 hbm.2.1
      (fun i hi => by rw [hlist_get _ i hi]; simpa [bOf, hi] using (directed_tables_spec a (bOf i) (hdir i hi).1).1)
      (fun i hi => by rw [hlist_get _ i hi]; simpa [bOf, hi] using (directed_tables_spec (bOf i) a (hdir i hi).2).2.1)
      (fun i hi s hs t ht => by simp only [A, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
      (fun i hi u hu t ht => by simp only [C, hu, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec (bOf i).val (bOf i).isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
      (fun i hi s hs => by rw [hlist_get _ i hi]; simpa [bOf, hi, A, hs] using (directed_tables_spec a (bOf i) (hdir i hi).1).2.2.2.1 s hs)
      (fun i hi u hu => by rw [hlist_get _ i hi]; simpa [bOf, hi, C, hu] using (directed_tables_spec (bOf i) a (hdir i hi).2).2.2.2.2.1 u hu)
      (fun i hi s hs u hu => by
        rw [hG_eq i hi ⟨s, hs⟩ ⟨u, hu⟩, hG_eq i hi ⟨u, hu⟩ ⟨s, hs⟩]
        exact bMatSum_symm_diag w89a Fb89a Fb89a_symm a (bOf i) ⟨s, hs⟩ ⟨u, hu⟩)
    dsimp only at hev ⊢
    rw [hev]
    have hca_eq : C_blue89a a a = 1 := hca1
    rw [hca_eq, one_mul]
    have hsum_nb : ∀ (F : Fin 192 → ℕ), (∀ b : Fin 192, isFrac a.val b.val = false → F b = 0) →
        ∑ i ∈ Finset.range k, F (bOf i) = ∑ b : Fin 192, F b := by
      intro F hz
      have hgen : ∀ (ls : List ℕ) (g : ℕ → ℕ), ∑ i ∈ Finset.range ls.length, g (ls[i]!) = (ls.map g).sum := by
        intro ls g; induction ls with
        | nil => simp
        | cons x xs ihl => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ihl]; simp [add_comm]
      have hm : ∑ i ∈ Finset.range k, F (bOf i) = (nbs.map (fun x => if hx : x < 192 then F ⟨x, hx⟩ else 0)).sum := by
        rw [← hgen nbs (fun x => if hx : x < 192 then F ⟨x, hx⟩ else 0)]
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        have hget : nbs[i]! = nbs[i] := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
        simp [bOf, hi', hget, (hnbs_mem i hi').1]
      rw [hm]; exact sum_nb_list_eq_univ a F hz
    have hinj : ∀ i (hi : i < k), ∀ j (hj : j < k), i = j ↔ bOf i = bOf j := by
      intro i hi j hj
      have hpw := List.pairwise_iff_getElem.mp hnb.1
      simp only [bOf, hi, hj, dite_true, Fin.ext_iff]
      constructor
      · intro h; subst h; rfl
      · intro h
        rcases lt_trichotomy i j with hlt | heq | hgt
        · have := hpw i j hi hj hlt; omega
        · exact heq
        · have := hpw j i hj hi hgt; omega
    have hfin40 : ∀ s (hs : s < 40), ∀ u (hu : u < 40),
        (W_q a.val)[s]! * (W_q a.val)[u]! *
          ((∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
              if ((buildDiagMasks nbs).1[i]! >>> j) % 2 = 1 then
                (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) +
           2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
              if ((buildDiagMasks nbs).2[i]! >>> j) % 2 = 1 then
                (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
        (∑ b : Fin 192, C_blue89a b b * (w89a a ⟨s, hs⟩ * w89a a ⟨u, hu⟩ *
            bMatSum w89a Fb89a a b a ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a b a ⟨s, hs⟩ ⟨u, hu⟩)) +
        2 * ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
            C_blue89a b1 b2 * (w89a a ⟨s, hs⟩ * w89a a ⟨u, hu⟩ *
              bMatSum w89a Fb89a a b1 a ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a b2 a ⟨s, hs⟩ ⟨u, hu⟩) := by
      intro s hs u hu
      rw [Nat.mul_add]
      apply congrArg₂ (· + ·)
      · rw [Finset.mul_sum]
        have h1 : ∑ i ∈ Finset.range k, (W_q a.val)[s]! * (W_q a.val)[u]! *
              ∑ j ∈ Finset.range k, (if ((buildDiagMasks nbs).1[i]! >>> j) % 2 = 1 then
                (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
            ∑ i ∈ Finset.range k, C_blue89a (bOf i) (bOf i) * (w89a a ⟨s, hs⟩ * w89a a ⟨u, hu⟩ *
              bMatSum w89a Fb89a a (bOf i) a ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a (bOf i) a ⟨s, hs⟩ ⟨u, hu⟩) := by
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          have hsing : ∑ j ∈ Finset.range k,
                (if ((buildDiagMasks nbs).1[i]! >>> j) % 2 = 1 then
                  (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
              C_blue89a (bOf i) (bOf i) * (bMatSum w89a Fb89a a (bOf i) a ⟨s, hs⟩ ⟨u, hu⟩ *
                bMatSum w89a Fb89a a (bOf i) a ⟨s, hs⟩ ⟨u, hu⟩) := by
            rw [Finset.sum_eq_single i]
            · have hiff := hbm.2.2.1 i hi' i hi'
              have hb : (⟨nbs[i], hnb.2.1 nbs[i] (List.getElem_mem hi')⟩ : Fin 192) = bOf i := by simp [bOf, hi']
              rw [hb] at hiff
              rw [hG_eq i hi' ⟨s, hs⟩ ⟨u, hu⟩]
              by_cases hc : C_blue89a (bOf i) (bOf i) = 1
              · rw [ite_pos (hiff.mpr ⟨rfl, hc⟩), hc, one_mul]
              · have hc0 : C_blue89a (bOf i) (bOf i) = 0 := by have := C_blue_le_one (bOf i).val (bOf i).val; unfold C_blue89a at hc ⊢; omega
                rw [ite_neg (fun h => hc (hiff.mp h).2), hc0, zero_mul]
            · intro j hj hne
              have hj' := Finset.mem_range.mp hj
              have hiff := hbm.2.2.1 i hi' j hj'
              rw [ite_neg (fun h => hne (hiff.mp h).1.symm)]
            · intro hni; exact absurd hi hni
          rw [hsing]; simp only [w89a]; ring
        rw [h1]
        exact hsum_nb
          (fun b => C_blue89a b b * (w89a a ⟨s, hs⟩ * w89a a ⟨u, hu⟩ *
            bMatSum w89a Fb89a a b a ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a b a ⟨s, hs⟩ ⟨u, hu⟩))
          (fun b hf => by rw [bMatSum_eq_zero_of_not_frac_left a b a _ _ hf]; ring)
      · rw [← Nat.mul_assoc, Nat.mul_comm ((W_q a.val)[s]! * (W_q a.val)[u]!) 2, Nat.mul_assoc]
        apply congrArg (2 * ·); rw [Finset.mul_sum]
        have h1 : ∑ i ∈ Finset.range k, (W_q a.val)[s]! * (W_q a.val)[u]! *
              ∑ j ∈ Finset.range k, (if ((buildDiagMasks nbs).2[i]! >>> j) % 2 = 1 then
                (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
            ∑ i ∈ Finset.range k, ∑ b2 ∈ Finset.univ.filter (fun b2 => bOf i ≠ b2),
              C_blue89a (bOf i) b2 * (w89a a ⟨s, hs⟩ * w89a a ⟨u, hu⟩ *
                bMatSum w89a Fb89a a (bOf i) a ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a b2 a ⟨s, hs⟩ ⟨u, hu⟩) := by
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [Finset.mul_sum, Finset.sum_filter, ← hsum_nb
            (fun b2 => if bOf i ≠ b2 then C_blue89a (bOf i) b2 * (w89a a ⟨s, hs⟩ * w89a a ⟨u, hu⟩ *
              bMatSum w89a Fb89a a (bOf i) a ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a b2 a ⟨s, hs⟩ ⟨u, hu⟩) else 0)
            (fun b2 hf => by
              split_ifs
              · rw [bMatSum_eq_zero_of_not_frac_left a b2 a _ _ hf]; ring
              · rfl)]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hiff := hbm.2.2.2 i hi' j hj'
          have h1' : (⟨nbs[i], hnb.2.1 nbs[i] (List.getElem_mem hi')⟩ : Fin 192) = bOf i := by simp [bOf, hi']
          have h2' : (⟨nbs[j], hnb.2.1 nbs[j] (List.getElem_mem hj')⟩ : Fin 192) = bOf j := by simp [bOf, hj']
          rw [h1', h2'] at hiff
          rw [hG_eq i hi' ⟨s, hs⟩ ⟨u, hu⟩, hG_eq j hj' ⟨s, hs⟩ ⟨u, hu⟩]
          by_cases hne : bOf i ≠ bOf j
          · have hnij : i ≠ j := fun h => hne ((hinj i hi' j hj').mp h)
            by_cases hc : C_blue89a (bOf i) (bOf j) = 1
            · rw [ite_pos (hiff.mpr ⟨hnij, hc⟩), ite_pos hne, hc, one_mul]; simp only [w89a]; ring
            · have hc0 : C_blue89a (bOf i) (bOf j) = 0 := by have := C_blue_le_one (bOf i).val (bOf j).val; unfold C_blue89a at hc ⊢; omega
              rw [ite_neg (fun h => hc (hiff.mp h).2), ite_pos hne, hc0, zero_mul, mul_zero]
          · have heq : i = j := (hinj i hi' j hj').mpr (Classical.not_not.mp hne)
            rw [ite_neg (fun h => (hiff.mp h).1 heq), ite_neg hne, mul_zero]
        rw [h1]
        exact hsum_nb
          (fun b1 => ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
            C_blue89a b1 b2 * (w89a a ⟨s, hs⟩ * w89a a ⟨u, hu⟩ *
              bMatSum w89a Fb89a a b1 a ⟨s, hs⟩ ⟨u, hu⟩ * bMatSum w89a Fb89a a b2 a ⟨s, hs⟩ ⟨u, hu⟩))
          (fun b1 hf => by
            apply Finset.sum_eq_zero; intro b2 _
            rw [bMatSum_eq_zero_of_not_frac_left a b1 a _ _ hf]; ring)
    have hfin : ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
          (W_q a.val)[s]! * (W_q a.val)[u]! *
            ((∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
                if ((buildDiagMasks nbs).1[i]! >>> j) % 2 = 1 then
                  (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) +
             2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
                if ((buildDiagMasks nbs).2[i]! >>> j) % 2 = 1 then
                  (∑ t ∈ Finset.range 40, A i s t * C i u t) * (∑ t ∈ Finset.range 40, A j s t * C j u t) else 0) =
        (∑ s : Fin 40, ∑ u : Fin 40, ∑ b : Fin 192, C_blue89a b b * (w89a a s * w89a a u *
            bMatSum w89a Fb89a a b a s u * bMatSum w89a Fb89a a b a s u)) +
        2 * ∑ s : Fin 40, ∑ u : Fin 40, ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
            C_blue89a b1 b2 * (w89a a s * w89a a u * bMatSum w89a Fb89a a b1 a s u * bMatSum w89a Fb89a a b2 a s u) := by
      rw [Finset.mul_sum]
      conv_rhs => arg 2; arg 2; ext s; rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      conv_rhs => arg 2; ext s; rw [← Finset.sum_add_distrib]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro s _
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro u _
      exact hfin40 s.val s.isLt u.val u.isLt
    rw [hfin]
    apply congrArg₂ (· + ·)
    · conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      simp_rw [← Finset.mul_sum]; rfl
    · apply congrArg (2 * ·)
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b1 _
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b2 _
      simp_rw [← Finset.mul_sum]; rfl

lemma evalDiagList_spec :
    ∀ (ns : List ℕ) (acc : ℕ),
      evalDiagList ns acc = acc + (ns.map evalDiagNodeById).sum
  | [], acc => by simp [evalDiagList]
  | a :: ns, acc => by
    simp only [evalDiagList, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalDiagList_spec ns]; ring


lemma c4PairSum_symm_left (a c b1 b2 : Fin 192) : c4PairSum a c b1 b2 = c4PairSum c a b1 b2 := by
  unfold c4PairSum; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s2 _; apply Finset.sum_congr rfl; intro s0 _
  rw [bMatSum_symm_ends a b1 c s0 s2, bMatSum_symm_ends a b2 c s0 s2]; ring

lemma c4PairSum_symm_right (a c b1 b2 : Fin 192) : c4PairSum a c b1 b2 = c4PairSum a c b2 b1 := by
  unfold c4PairSum
  apply Finset.sum_congr rfl; intro s0 _; apply Finset.sum_congr rfl; intro s2 _; ring

lemma c4PairSum_swap_diags (a c b1 b2 : Fin 192) : c4PairSum a c b1 b2 = c4PairSum b1 b2 a c := by
  unfold c4PairSum bMatSum
  have hexp : ∀ x z y1 y2 : Fin 192,
      ∑ s0 : Fin 40, ∑ s2 : Fin 40, w89a x s0 * w89a z s2 *
        (∑ t : Fin 40, w89a y1 t * Fb89a x y1 s0 t * Fb89a y1 z t s2) *
        (∑ t : Fin 40, w89a y2 t * Fb89a x y2 s0 t * Fb89a y2 z t s2) =
      ∑ s0 : Fin 40, ∑ s1 : Fin 40, ∑ s2 : Fin 40, ∑ s3 : Fin 40,
        w89a x s0 * w89a y1 s1 * w89a z s2 * w89a y2 s3 *
        Fb89a x y1 s0 s1 * Fb89a y1 z s1 s2 * Fb89a z y2 s2 s3 * Fb89a y2 x s3 s0 := by
    intro x z y1 y2
    apply Finset.sum_congr rfl; intro s0 _
    have hstep : ∀ s2 : Fin 40,
        w89a x s0 * w89a z s2 *
          (∑ t : Fin 40, w89a y1 t * Fb89a x y1 s0 t * Fb89a y1 z t s2) *
          (∑ t : Fin 40, w89a y2 t * Fb89a x y2 s0 t * Fb89a y2 z t s2) =
        ∑ s1 : Fin 40, ∑ s3 : Fin 40,
          w89a x s0 * w89a y1 s1 * w89a z s2 * w89a y2 s3 *
          Fb89a x y1 s0 s1 * Fb89a y1 z s1 s2 * Fb89a z y2 s2 s3 * Fb89a y2 x s3 s0 := by
      intro s2
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro s1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s3 _
      rw [Fb89a_symm z y2 s2 s3, Fb89a_symm y2 x s3 s0]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
  rw [hexp a c b1 b2, hexp b1 b2 a c]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s1 _
  apply Finset.sum_congr rfl; intro s0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s3 _
  apply Finset.sum_congr rfl; intro s2 _
  rw [Fb89a_symm b1 a s1 s0, Fb89a_symm a b2 s0 s3, Fb89a_symm b2 c s3 s2, Fb89a_symm c b1 s2 s1]
  ring

private def checkPow2Loop (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, i, p => Nat.beq (f i) p && checkPow2Loop f k (i + 1) (2 * p)

private lemma checkPow2Loop_spec (f : ℕ → ℕ) :
    ∀ (k i p : ℕ), checkPow2Loop f k i p = true →
      ∀ j < k, f (i + j) = p * 2 ^ j
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, i, p, hchk, j, hj => by
    simp only [checkPow2Loop, Bool.and_eq_true, nat_beq_iff] at hchk
    cases j with
    | zero => simpa using hchk.1
    | succ j' =>
      have ih := checkPow2Loop_spec f k (i + 1) (2 * p) hchk.2 j' (Nat.lt_of_succ_lt_succ hj)
      rw [show i + (j' + 1) = (i + 1) + j' by omega, ih, pow_succ]; ring

private theorem thm_checkPow2_48 : checkPow2Loop Accel.pow2_48 48 0 1 = true := by decide +kernel
private theorem thm_checkPow2_192 : checkPow2Loop Accel.pow2_192 192 0 1 = true := by decide +kernel

lemma pow2_48_spec (i : ℕ) (hi : i < 48) : Accel.pow2_48 i = 2 ^ i := by
  simpa using checkPow2Loop_spec Accel.pow2_48 48 0 1 thm_checkPow2_48 i hi

lemma pow2_192_spec (i : ℕ) (hi : i < 192) : Accel.pow2_192 i = 2 ^ i := by
  simpa using checkPow2Loop_spec Accel.pow2_192 192 0 1 thm_checkPow2_192 i hi

lemma getBit4F_eq_getBit4 (w0 w1 w2 w3 j : ℕ) (_hj : j < 192) :
    Accel.getBit4F w0 w1 w2 w3 j = getBit4 w0 w1 w2 w3 j := by
  unfold Accel.getBit4F getBit4
  have hland1 : ∀ x : ℕ, Nat.land x 1 = x % 2 := fun x => Nat.and_two_pow_sub_one_eq_mod x 1
  simp only [nat_ble_iff, nat_mod_eq, hland1, nat_shr_eq, Nat.shiftRight_eq_div_pow]
  by_cases h1 : j ≤ 95
  · simp only [(nat_ble_iff j 95).mpr h1, h1, ite_true]
    by_cases h2 : j ≤ 47
    · simp only [(nat_ble_iff j 47).mpr h2, h2, ite_true]
    · have h2f : Nat.ble j 47 = false := by cases h : Nat.ble j 47; rfl; exact absurd ((nat_ble_iff _ _).mp h) h2
      simp only [h2f, h2, ite_false]
  · have h1f : Nat.ble j 95 = false := by cases h : Nat.ble j 95; rfl; exact absurd ((nat_ble_iff _ _).mp h) h1
    simp only [h1f, h1, ite_false]
    by_cases h3 : j ≤ 143
    · simp only [(nat_ble_iff j 143).mpr h3, h3, ite_true]
    · have h3f : Nat.ble j 143 = false := by cases h : Nat.ble j 143; rfl; exact absurd ((nat_ble_iff _ _).mp h) h3
      simp only [h3f, h3, ite_false]

lemma isFrac_bit_pow2 (x y : ℕ) (hy : y < 192) :
    Nat.beq (Nat.mod (Nat.div (isFrac_row x) (Accel.pow2_192 y)) 2) 1 = isFrac x y := by
  unfold isFrac
  have hdiv : Nat.div (isFrac_row x) (Accel.pow2_192 y) = isFrac_row x / 2 ^ y := by
    change isFrac_row x / Accel.pow2_192 y = _; rw [pow2_192_spec y hy]
  have hshr : Nat.shiftRight (isFrac_row x) y = isFrac_row x / 2 ^ y := by
    change isFrac_row x >>> y = _; exact Nat.shiftRight_eq_div_pow _ _
  rw [hdiv, hshr]

lemma coverRow_bit_pow2 (useRed : Bool) (x y : ℕ) (hy : y < 192) :
    Nat.beq (Nat.mod (Nat.div (if useRed then coverRedp_row x else coverBlue_row x) (Accel.pow2_192 y)) 2) 1 =
      (if useRed then inCoverRedp x y else inCoverBlue x y) := by
  have hdiv : ∀ n : ℕ, Nat.div n (Accel.pow2_192 y) = n / 2 ^ y := fun n => by
    change n / Accel.pow2_192 y = _; rw [pow2_192_spec y hy]
  have hshr : ∀ n : ℕ, Nat.shiftRight n y = n / 2 ^ y := fun n => by
    change n >>> y = _; exact Nat.shiftRight_eq_div_pow _ _
  cases useRed
  · simp only [Bool.false_eq_true, ite_false, inCoverBlue, hdiv, hshr]
  · simp only [ite_true, inCoverRedp, hdiv, hshr]

private lemma checkCoverValidF_spec (useRed : Bool)
    (hchk : Eval.LowerChecks.checkCoverValidF useRed = true) :
    ∀ a c b1 b2 : Fin 192,
      a < c → b1 < b2 →
      C_of_bool useRed a c = 1 → C_of_bool useRed b1 b2 = 1 →
      isFrac a.val b1.val = true → isFrac a.val b2.val = true →
      isFrac c.val b1.val = true → isFrac c.val b2.val = true →
      (if useRed then inCoverRedp a.val c.val else inCoverBlue a.val c.val) ≠
      (if useRed then inCoverRedp b1.val b2.val else inCoverBlue b1.val b2.val) := by
  let inCov (x y : ℕ) : Bool := if useRed then inCoverRedp x y else inCoverBlue x y
  let covRow (x : ℕ) : ℕ := if useRed then coverRedp_row x else coverBlue_row x
  have hgoC : ∀ (a b2 : Fin 192) (c2 : Bool) (cs : List ℕ),
      Eval.LowerChecks.checkCoverValidF.goA.goB1.goB2.goC a.val
        (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
        (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2
        (covRow a.val) c2 (isFrac_row b2.val) cs = true →
      ∀ c : Fin 192, c.val ∈ cs → a < c → isFrac b2.val c.val = true → C_of_bool useRed a c = 1 →
        inCov a.val c.val ≠ c2 := by
    intro a b2 c2 cs
    induction cs with
    | nil => intro _ _ h; simp at h
    | cons y ys ih =>
      intro h c hmem hac hf2c hac1
      simp only [Eval.LowerChecks.checkCoverValidF.goA.goB1.goB2.goC] at h
      rcases List.mem_cons.mp hmem with hcy | hys
      · have hy : y < 192 := by omega
        have hc_eq : (⟨y, hy⟩ : Fin 192) = c := Fin.ext hcy.symm
        have hcond : (Nat.ble (Nat.add a.val 1) y &&
            Nat.beq (Nat.mod (Nat.div (isFrac_row b2.val) (Accel.pow2_192 y)) 2) 1 &&
            Nat.beq (Accel.getBit4F (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
              (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 y) 1) = true := by
          rw [isFrac_bit_pow2 b2.val y hy, getBit4F_eq_getBit4 _ _ _ _ y hy,
              mask4C_spec useRed a.val y a.isLt hy, hc_eq, Bool.and_eq_true, Bool.and_eq_true,
              nat_ble_iff, nat_add_eq, nat_beq_iff]
          exact ⟨⟨by omega, by rw [← hcy]; exact hf2c⟩, hac1⟩
        simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
        have hne := bne_iff_ne.mp h.1
        rw [coverRow_bit_pow2 useRed a.val y hy, ← hcy] at hne
        exact hne
      · split_ifs at h
        · rw [Bool.and_eq_true] at h; exact ih h.2 c hys hac hf2c hac1
        · exact ih h c hys hac hf2c hac1
  have hgoB2 : ∀ (a b1 : Fin 192) (xs : List ℕ),
      Eval.LowerChecks.checkCoverValidF.goA.goB1.goB2 a.val
        (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
        (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 (covRow a.val)
        (mask4C useRed b1.val).1 (mask4C useRed b1.val).2.1
        (mask4C useRed b1.val).2.2.1 (mask4C useRed b1.val).2.2.2 (covRow b1.val)
        (nb_list b1.val) xs = true →
      ∀ b2 c : Fin 192, b2.val ∈ xs → a < c → C_of_bool useRed a c = 1 →
        C_of_bool useRed b1 b2 = 1 → isFrac b1.val c.val = true → isFrac b2.val c.val = true →
        inCov a.val c.val ≠ inCov b1.val b2.val := by
    intro a b1 xs
    induction xs with
    | nil => intro _ _ _ h; simp at h
    | cons y ys ih =>
      intro h b2 c hmem hac hac1 hb12 hf1c hf2c
      simp only [Eval.LowerChecks.checkCoverValidF.goA.goB1.goB2] at h
      rcases List.mem_cons.mp hmem with hby | hys
      · have hy : y < 192 := by omega
        have hb2_eq : (⟨y, hy⟩ : Fin 192) = b2 := Fin.ext hby.symm
        have hcond : Nat.beq (Accel.getBit4F (mask4C useRed b1.val).1 (mask4C useRed b1.val).2.1
            (mask4C useRed b1.val).2.2.1 (mask4C useRed b1.val).2.2.2 y) 1 = true := by
          rw [getBit4F_eq_getBit4 _ _ _ _ y hy, mask4C_spec useRed b1.val y b1.isLt hy,
              hb2_eq, nat_beq_iff]
          exact hb12
        simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
        have hnb1 := nb_list_spec b1.val b1.isLt
        have hcmem : c.val ∈ nb_list b1.val := (hnb1.2.2 c.val c.isLt).mpr hf1c
        have hc2_eq : Nat.beq (Nat.mod (Nat.div (covRow b1.val) (Accel.pow2_192 y)) 2) 1 = inCov b1.val b2.val := by
          rw [coverRow_bit_pow2 useRed b1.val y hy, ← hby]
        rw [← hc2_eq]
        exact hgoC a b2 _ (nb_list b1.val) (by rw [hby]; exact h.1) c hcmem hac hf2c hac1
      · split_ifs at h
        · rw [Bool.and_eq_true] at h; exact ih h.2 b2 c hys hac hac1 hb12 hf1c hf2c
        · exact ih h b2 c hys hac hac1 hb12 hf1c hf2c
  have hgoB1 : ∀ (a : Fin 192) (xs : List ℕ), xs.Pairwise (· < ·) →
      Eval.LowerChecks.checkCoverValidF.goA.goB1 useRed a.val
        (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
        (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 (covRow a.val) xs = true →
      ∀ b1 b2 c : Fin 192, b1 < b2 → b1.val ∈ xs → b2.val ∈ xs →
        a < c → C_of_bool useRed a c = 1 → C_of_bool useRed b1 b2 = 1 →
        isFrac b1.val c.val = true → isFrac b2.val c.val = true →
        inCov a.val c.val ≠ inCov b1.val b2.val := by
    intro a xs
    induction xs with
    | nil => intro _ _ _ _ _ _ h; simp at h
    | cons y ys ih =>
      intro hpw h b1 b2 c hlt hm1 hm2 hac hac1 hb12 hf1c hf2c
      rw [List.pairwise_cons] at hpw
      simp only [Eval.LowerChecks.checkCoverValidF.goA.goB1] at h
      rcases hmb : mask4C useRed y with ⟨mb0, mb1, mb2, mb3⟩
      rw [hmb] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm1 with h1y | h1ys
      · have h2ys : b2.val ∈ ys := by
          rcases List.mem_cons.mp hm2 with h2y | h2ys
          · have : b1.val = b2.val := by omega
            exact absurd (Fin.ext this) (ne_of_lt hlt)
          · exact h2ys
        have hb2_ok : Eval.LowerChecks.checkCoverValidF.goA.goB1.goB2 a.val
            (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
            (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 (covRow a.val)
            (mask4C useRed b1.val).1 (mask4C useRed b1.val).2.1
            (mask4C useRed b1.val).2.2.1 (mask4C useRed b1.val).2.2.2 (covRow b1.val)
            (nb_list b1.val) ys = true := by
          rw [h1y, hmb]; exact h.1
        exact hgoB2 a b1 ys hb2_ok b2 c h2ys hac hac1 hb12 hf1c hf2c
      · have h2ys : b2.val ∈ ys := by
          rcases List.mem_cons.mp hm2 with h2y | h2ys
          · have hlt1 : y < b1.val := hpw.1 b1.val h1ys
            have : b2.val < b1.val := by omega
            exact absurd (lt_trans hlt this) (lt_irrefl _)
          · exact h2ys
        exact ih hpw.2 h.2 b1 b2 c hlt h1ys h2ys hac hac1 hb12 hf1c hf2c
  have hgoA : ∀ ka ≤ 192,
      Eval.LowerChecks.checkCoverValidF.goA useRed ka = true →
      ∀ a c b1 b2 : Fin 192, 192 - ka ≤ a.val → a < c → b1 < b2 →
        C_of_bool useRed a c = 1 → C_of_bool useRed b1 b2 = 1 →
        isFrac a.val b1.val = true → isFrac a.val b2.val = true →
        isFrac c.val b1.val = true → isFrac c.val b2.val = true →
        inCov a.val c.val ≠ inCov b1.val b2.val := by
    intro ka
    induction ka with
    | zero => intro _ _ a; omega
    | succ ka ih =>
      intro hle h a c b1 b2 hge hac hltb hac1 hb12 hfa1 hfa2 hfc1 hfc2
      have h192 : Nat.sub 191 ka = 192 - (ka + 1) := by change 191 - ka = 192 - (ka + 1); omega
      simp only [Eval.LowerChecks.checkCoverValidF.goA, h192] at h
      rcases hma : mask4C useRed (192 - (ka + 1)) with ⟨ma0, ma1, ma2, ma3⟩
      rw [hma] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases haeq : a.val = 192 - (ka + 1)
      · have hnb := nb_list_spec a.val a.isLt
        have hf1c : isFrac b1.val c.val = true := by
          rw [(macro_graph_props b1.val c.val b1.isLt c.isLt).2.1]; exact hfc1
        have hf2c : isFrac b2.val c.val = true := by
          rw [(macro_graph_props b2.val c.val b2.isLt c.isLt).2.1]; exact hfc2
        have hb1_ok : Eval.LowerChecks.checkCoverValidF.goA.goB1 useRed a.val
            (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
            (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 (covRow a.val) (nb_list a.val) = true := by
          rw [haeq, hma]; exact h.1
        exact hgoB1 a (nb_list a.val) hnb.1 hb1_ok b1 b2 c hltb
          ((hnb.2.2 b1.val b1.isLt).mpr hfa1) ((hnb.2.2 b2.val b2.isLt).mpr hfa2)
          hac hac1 hb12 hf1c hf2c
      · exact ih (by omega) h.2 a c b1 b2 (by omega) hac hltb hac1 hb12 hfa1 hfa2 hfc1 hfc2
  intro a c b1 b2
  exact hgoA 192 le_rfl hchk a c b1 b2 (Nat.zero_le _)

private lemma sum_add_distrib_explicit {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    (∑ x ∈ s, (f x + g x)) = (∑ x ∈ s, f x) + (∑ x ∈ s, g x) :=
  Finset.sum_add_distrib

private lemma sum_split_bool {ι : Type*} (s : Finset ι) (p : ι → Bool) (f : ι → ℕ) :
    (∑ x ∈ s, f x) =
      (∑ x ∈ s, if p x = true then f x else 0) + (∑ x ∈ s, if p x = false then f x else 0) := by
  have h : (∑ x ∈ s, f x) =
      ∑ x ∈ s, ((if p x = true then f x else 0) + (if p x = false then f x else 0)) :=
    Finset.sum_congr rfl fun x _ => by cases p x <;> simp
  exact h.trans Finset.sum_add_distrib

private lemma sum2_split_bool {ι : Type*} (s : Finset ι) (t : ι → Finset ι) (p : ι → ι → Bool) (f : ι → ι → ℕ) :
    (∑ a ∈ s, ∑ c ∈ t a, f a c) =
      (∑ a ∈ s, ∑ c ∈ t a, if p a c = true then f a c else 0) +
      (∑ a ∈ s, ∑ c ∈ t a, if p a c = false then f a c else 0) := by
  have h1 : (∑ a ∈ s, ∑ c ∈ t a, f a c) =
      ∑ a ∈ s, ((∑ c ∈ t a, if p a c = true then f a c else 0) +
                (∑ c ∈ t a, if p a c = false then f a c else 0)) :=
    Finset.sum_congr rfl fun a _ => sum_split_bool (t a) (p a) (f a)
  exact h1.trans Finset.sum_add_distrib

def inCov_of_bool (useRed : Bool) (x y : ℕ) : Bool :=
  if useRed then inCoverRedp x y else inCoverBlue x y

private lemma c4_cover_decomp_generic {n : ℕ}
    (C : Fin n → Fin n → ℕ) (inCov : Fin n → Fin n → Bool)
    (P : Fin n → Fin n → Fin n → Fin n → ℕ)
    (hC_symm : ∀ x y, C x y = C y x)
    (hC_le1 : ∀ x y, C x y ≤ 1)
    (hP_left : ∀ a c b1 b2, P a c b1 b2 = P c a b1 b2)
    (hP_right : ∀ a c b1 b2, P a c b1 b2 = P a c b2 b1)
    (hP_swap : ∀ a c b1 b2, P a c b1 b2 = P b1 b2 a c)
    (h_xor : ∀ a c b1 b2 : Fin n, a < c → b1 < b2 → C a c = 1 → C b1 b2 = 1 →
      inCov a c = inCov b1 b2 → P a c b1 b2 = 0) :
    (∑ a0 : Fin n, ∑ a2 : Fin n, ∑ a1 : Fin n, ∑ a3 : Fin n, C a0 a2 * C a1 a3 * P a0 a2 a1 a3) =
      ((∑ a : Fin n, ∑ b : Fin n, C a a * C b b * P a a b b) +
        2 * (∑ a : Fin n, ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
          C a a * C b1 b2 * P a a b1 b2)) +
      8 * ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C a c = 1 ∧ inCov a c = true then
          ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C b1 b2 * P a c b1 b2
        else 0 := by
  let T (a0 a2 a1 a3 : Fin n) : ℕ := C a0 a2 * C a1 a3 * P a0 a2 a1 a3
  have h1 : ∀ f : Fin n → Fin n → ℕ,
      ∑ x : Fin n, ∑ y : Fin n, f x y =
      (∑ x : Fin n, f x x) + ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x ≠ y), f x y := by
    intro f; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    have hu : (Finset.univ : Finset (Fin n)) = insert x (Finset.univ.filter fun y => x ≠ y) := by
      ext y; by_cases h : x = y <;> simp [h, eq_comm]
    conv_lhs => rw [hu]
    rw [Finset.sum_insert (by simp)]
  have hsplit_all : ∑ a0 : Fin n, ∑ a2 : Fin n, ∑ a1 : Fin n, ∑ a3 : Fin n, T a0 a2 a1 a3 =
      ((∑ a : Fin n, ∑ b : Fin n, T a a b b) +
        2 * (∑ a : Fin n, ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2), T a a b1 b2)) +
      (∑ a0 : Fin n, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 ≠ a2),
        ∑ a1 : Fin n, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 ≠ a3), T a0 a2 a1 a3) := by
    rw [h1 (fun a0 a2 => ∑ a1 : Fin n, ∑ a3 : Fin n, T a0 a2 a1 a3)]
    have hdiag_a : ∑ a : Fin n, ∑ a1 : Fin n, ∑ a3 : Fin n, T a a a1 a3 =
        (∑ a : Fin n, ∑ b : Fin n, T a a b b) +
        ∑ a : Fin n, ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2), T a a b1 b2 := by
      simp_rw [h1 (fun a1 a3 => T _ _ a1 a3), Finset.sum_add_distrib]
    have hoff_a : ∑ a0 : Fin n, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 ≠ a2),
          ∑ a1 : Fin n, ∑ a3 : Fin n, T a0 a2 a1 a3 =
        (∑ a0 : Fin n, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 ≠ a2), ∑ b : Fin n, T a0 a2 b b) +
        (∑ a0 : Fin n, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 ≠ a2),
          ∑ a1 : Fin n, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 ≠ a3), T a0 a2 a1 a3) := by
      simp_rw [h1 (fun a1 a3 => T _ _ a1 a3), Finset.sum_add_distrib]
    have hswap_mid : ∑ a0 : Fin n, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 ≠ a2), ∑ b : Fin n, T a0 a2 b b =
        ∑ b : Fin n, ∑ a0 : Fin n, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 ≠ a2), T b b a0 a2 := by
      conv_lhs => arg 2; ext a0; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a0 _
      apply Finset.sum_congr rfl; intro a2 _
      dsimp only [T]; rw [hP_swap a0 a2 b b]; ring
    rw [hdiag_a, hoff_a, hswap_mid]
    have h2x : ∀ a b c : ℕ, (a + b) + (b + c) = (a + 2 * b) + c := fun _ _ _ => by ring
    exact h2x _ _ _
  refine hsplit_all.trans (congrArg _ ?_)
  have h2 : ∀ f : Fin n → Fin n → ℕ, (∀ x y, f x y = f y x) →
      ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x ≠ y), f x y =
      2 * ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x < y), f x y := by
    intro f hfs
    have hpart : ∀ x : Fin n, Finset.univ.filter (fun y => x ≠ y) =
        Finset.univ.filter (fun y => x < y) ∪ Finset.univ.filter (fun y => y < x) := fun x => by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : ∀ x : Fin n, Disjoint (Finset.univ.filter (fun y => x < y))
        (Finset.univ.filter (fun y => y < x)) := fun x => by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hsp : ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x ≠ y), f x y =
        (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x < y), f x y) +
        (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => y < x), f x y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [hpart x, Finset.sum_union (hdisj x)]
    have hgt : ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => y < x), f x y =
        ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x < y), f x y := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      by_cases h : x < y <;> simp [h, hfs]
    rw [hsp, hgt, two_mul]
  have hord4 : ∑ a0 : Fin n, ∑ a2 ∈ Finset.univ.filter (fun a2 => a0 ≠ a2),
        ∑ a1 : Fin n, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 ≠ a3), T a0 a2 a1 a3 =
      4 * ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), T a c b1 b2 := by
    rw [h2 (fun a0 a2 => ∑ a1 : Fin n, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 ≠ a3), T a0 a2 a1 a3)
        (fun a0 a2 => by
          apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a3 _
          dsimp only [T]; rw [hC_symm a0 a2, hP_left a0 a2 a1 a3])]
    have hinner : ∀ a c : Fin n,
        ∑ a1 : Fin n, ∑ a3 ∈ Finset.univ.filter (fun a3 => a1 ≠ a3), T a c a1 a3 =
        2 * ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), T a c b1 b2 := fun a c =>
      h2 (fun b1 b2 => T a c b1 b2) (fun b1 b2 => by
        dsimp only [T]; rw [hC_symm b1 b2, hP_right a c b1 b2])
    simp_rw [hinner, ← Finset.mul_sum]
    have h22 : ∀ x : ℕ, 2 * (2 * x) = 4 * x := fun _ => by ring
    exact h22 _
  refine hord4.trans ?_
  let ordPairs (a : Fin n) : Finset (Fin n) := Finset.univ.filter (fun c => a < c)
  let innerB (a c : Fin n) : ℕ := ∑ b1 : Fin n, ∑ b2 ∈ ordPairs b1, T a c b1 b2
  let S_cov := ∑ a : Fin n, ∑ c ∈ ordPairs a, if inCov a c = true then innerB a c else 0
  let S_uncov := ∑ a : Fin n, ∑ c ∈ ordPairs a, if inCov a c = false then innerB a c else 0
  have hsum_part : ∑ a : Fin n, ∑ c ∈ ordPairs a, innerB a c = S_cov + S_uncov :=
    sum2_split_bool Finset.univ ordPairs inCov innerB
  have hT_xor : ∀ a c b1 b2 : Fin n, a < c → b1 < b2 → inCov a c = inCov b1 b2 → T a c b1 b2 = 0 := by
    intro a c b1 b2 hlt1 hlt2 heq
    dsimp only [T]
    by_cases h1 : C a c = 1
    · by_cases h2 : C b1 b2 = 1
      · rw [h_xor a c b1 b2 hlt1 hlt2 h1 h2 heq, mul_zero]
      · have h0 : C b1 b2 = 0 := by have := hC_le1 b1 b2; omega
        simp [h0]
    · have h0 : C a c = 0 := by have := hC_le1 a c; omega
      simp [h0]
  have huncov_eq : S_uncov = S_cov := by
    dsimp only [S_uncov, S_cov, ordPairs, innerB]
    have hL : ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
          (if inCov a c = false then
            ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), T a c b1 b2 else 0) =
        ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
          ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            if inCov b1 b2 = true then T a c b1 b2 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c hc
      have hlt1 : a < c := (Finset.mem_filter.mp hc).2
      cases hca : inCov a c
      · simp only [ite_true]
        apply Finset.sum_congr rfl; intro b1 _
        apply Finset.sum_congr rfl; intro b2 hb2
        have hlt2 : b1 < b2 := (Finset.mem_filter.mp hb2).2
        cases hcb : inCov b1 b2
        · simp only [Bool.false_eq_true, ite_false]
          exact hT_xor a c b1 b2 hlt1 hlt2 (by rw [hca, hcb])
        · simp
      · simp only [Bool.true_eq_false, ite_false]; symm
        apply Finset.sum_eq_zero; intro b1 _
        apply Finset.sum_eq_zero; intro b2 hb2
        have hlt2 : b1 < b2 := (Finset.mem_filter.mp hb2).2
        cases hcb : inCov b1 b2
        · simp
        · simp only [ite_true]; exact hT_xor a c b1 b2 hlt1 hlt2 (by rw [hca, hcb])
    rw [hL]
    have hswap4 : ∀ (G : Fin n → Fin n → Fin n → Fin n → ℕ),
        (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
          ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), G a c b1 b2) =
        ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
          ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c), G a c b1 b2 := by
      intro G
      have hinner : ∀ a : Fin n,
          (∑ c ∈ Finset.univ.filter (fun c => a < c),
            ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), G a c b1 b2) =
          ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            ∑ c ∈ Finset.univ.filter (fun c => a < c), G a c b1 b2 := by
        intro a; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b1 _; rw [Finset.sum_comm]
      simp_rw [hinner]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b1 _; rw [Finset.sum_comm]
    rw [hswap4 (fun a c b1 b2 => if inCov b1 b2 = true then T a c b1 b2 else 0)]
    apply Finset.sum_congr rfl; intro b1 _
    apply Finset.sum_congr rfl; intro b2 _
    by_cases hcb : inCov b1 b2 = true
    · rw [ite_pos hcb]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _
      rw [ite_pos hcb]; dsimp only [T]; rw [hP_swap a c b1 b2]; ring
    · rw [ite_neg hcb]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro c _
      exact ite_neg hcb
  have hord_eq :
      (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), T a c b1 b2) =
      ∑ a : Fin n, ∑ c ∈ ordPairs a, innerB a c :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  refine (congrArg (4 * ·) (hord_eq.trans (hsum_part.trans (congrArg (S_cov + ·) huncov_eq)))).trans ?_
  have hcov_clean : S_cov =
      ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C a c = 1 ∧ inCov a c = true then
          ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C b1 b2 * P a c b1 b2
        else 0 := by
    dsimp only [S_cov, ordPairs, innerB]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    by_cases h1 : C a c = 1
    · by_cases h2 : inCov a c = true
      · rw [ite_pos h2, ite_pos ⟨h1, h2⟩]
        apply Finset.sum_congr rfl; intro b1 _
        apply Finset.sum_congr rfl; intro b2 _
        dsimp only [T]; rw [h1, one_mul]
      · rw [ite_neg h2, ite_neg (fun h => h2 h.2)]
    · have h0 : C a c = 0 := by have := hC_le1 a c; omega
      have hnot : ¬(C a c = 1 ∧ inCov a c = true) := fun h => h1 h.1
      rw [ite_neg hnot]
      have hzT : (∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), T a c b1 b2) = 0 := by
        apply Finset.sum_eq_zero; intro b1 _
        apply Finset.sum_eq_zero; intro b2 _
        dsimp only [T]; rw [h0, zero_mul, zero_mul]
      rw [hzT]
      by_cases h2 : inCov a c = true
      · exact ite_pos h2
      · exact ite_neg h2
  have h48 : ∀ x : ℕ, 4 * (x + x) = 8 * x := fun _ => by ring
  exact (h48 S_cov).trans (congrArg (8 * ·) hcov_clean)

private lemma hdeg_blue_generic {n : ℕ} (evalD : ℕ → ℕ)
    (C : Fin n → Fin n → ℕ) (P : Fin n → Fin n → Fin n → Fin n → ℕ)
    (heval : ∀ a : Fin n, evalD a.val =
      C a a * ((∑ b : Fin n, C b b * P a a b b) +
        2 * ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2), C b1 b2 * P a a b1 b2)) :
    (∑ a : Fin n, ∑ b : Fin n, C a a * C b b * P a a b b) +
      2 * (∑ a : Fin n, ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
        C a a * C b1 b2 * P a a b1 b2) =
      ((List.range n).map evalD).sum := by
  rw [list_range_map_sum, ← Fin.sum_univ_eq_sum_range]
  let f1 : Fin n → ℕ := fun a => C a a * ∑ b : Fin n, C b b * P a a b b
  let f2 : Fin n → ℕ := fun a => C a a * (2 * ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
    C b1 b2 * P a a b1 b2)
  have hstep : ∑ a : Fin n, evalD a.val = ∑ a : Fin n, (f1 a + f2 a) :=
    Finset.sum_congr rfl fun a _ => by rw [heval a, Nat.mul_add]
  have hrhs : ∑ a : Fin n, evalD a.val = (∑ a : Fin n, f1 a) + (∑ a : Fin n, f2 a) :=
    hstep.trans (sum_add_distrib_explicit Finset.univ f1 f2)
  refine Eq.trans ?_ hrhs.symm
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro a _; dsimp only [f1]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    exact mul_assoc _ _ _
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; dsimp only [f2]
    rw [Nat.mul_left_comm (C a a) 2]
    apply congrArg (2 * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b2 _
    exact mul_assoc _ _ _

private lemma hdeg_red_generic {n : ℕ}
    (C : Fin n → Fin n → ℕ) (P : Fin n → Fin n → Fin n → Fin n → ℕ)
    (hC0 : ∀ a : Fin n, C a a = 0) :
    (∑ a : Fin n, ∑ b : Fin n, C a a * C b b * P a a b b) +
      2 * (∑ a : Fin n, ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 ≠ b2),
        C a a * C b1 b2 * P a a b1 b2) = 0 := by
  simp only [hC0, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]

theorem subgraphSum_repC4_eq_deg_add_eight_cover (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repC4 =
      (if useRed then 0 else ((List.range 192).map evalDiagNodeById).sum) +
      8 * ∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C_of_bool useRed a c = 1 ∧ inCov_of_bool useRed a.val c.val = true then
          ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C_of_bool useRed b1 b2 * c4PairSum a c b1 b2
        else 0 := by
  have hcov_valid : ∀ a c b1 b2 : Fin 192, a < c → b1 < b2 →
      C_of_bool useRed a c = 1 → C_of_bool useRed b1 b2 = 1 →
      isFrac a.val b1.val = true → isFrac a.val b2.val = true →
      isFrac c.val b1.val = true → isFrac c.val b2.val = true →
      inCov_of_bool useRed a.val c.val ≠ inCov_of_bool useRed b1.val b2.val :=
    checkCoverValidF_spec useRed (by cases useRed; exact Eval.LowerChecks.thm_coverBlueValidF; exact Eval.LowerChecks.thm_coverRedpValidF)
  rw [subgraphSum_repC4 w89a (C_of_bool useRed) Fb89a Fb89a_symm]
  have hrew : ∑ a0 : Fin 192, ∑ a2 : Fin 192, C_of_bool useRed a0 a2 *
        ∑ a1 : Fin 192, ∑ a3 : Fin 192, C_of_bool useRed a1 a3 *
          ∑ s0 : Fin 40, ∑ s2 : Fin 40,
            w89a a0 s0 * w89a a2 s2 * bMatSum w89a Fb89a a0 a1 a2 s0 s2 * bMatSum w89a Fb89a a0 a3 a2 s0 s2 =
      ∑ a0 : Fin 192, ∑ a2 : Fin 192, ∑ a1 : Fin 192, ∑ a3 : Fin 192,
        C_of_bool useRed a0 a2 * C_of_bool useRed a1 a3 * c4PairSum a0 a2 a1 a3 := by
    apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a3 _
    unfold c4PairSum; ring
  rw [hrew]
  have hxor : ∀ a c b1 b2 : Fin 192, a < c → b1 < b2 →
      C_of_bool useRed a c = 1 → C_of_bool useRed b1 b2 = 1 →
      inCov_of_bool useRed a.val c.val = inCov_of_bool useRed b1.val b2.val →
      c4PairSum a c b1 b2 = 0 := by
    intro a c b1 b2 hlt1 hlt2 h1 h2 heq
    by_cases hf1 : isFrac a.val b1.val = true
    · by_cases hf2 : isFrac a.val b2.val = true
      · by_cases hf3 : isFrac c.val b1.val = true
        · by_cases hf4 : isFrac c.val b2.val = true
          · exact absurd heq (hcov_valid a c b1 b2 hlt1 hlt2 h1 h2 hf1 hf2 hf3 hf4)
          · exact c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inr (Or.inr (Or.inr (Bool.eq_false_iff.mpr hf4))))
        · exact c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inr (Or.inl (Bool.eq_false_iff.mpr hf3)))
      · exact c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr hf2))))
    · exact c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inl (Bool.eq_false_iff.mpr hf1))
  rw [c4_cover_decomp_generic (C_of_bool useRed) (fun a c => inCov_of_bool useRed a.val c.val) c4PairSum
        (C_of_bool_symm useRed) (C_of_bool_le_one useRed)
        c4PairSum_symm_left c4PairSum_symm_right c4PairSum_swap_diags hxor]
  refine congrArg₂ (· + ·) ?_
    (congrArg (8 * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by dsimp only))
  cases useRed
  · rw [ite_neg Bool.false_ne_true]
    exact hdeg_blue_generic evalDiagNodeById (C_of_bool false) c4PairSum fun a => by
      have hcf : ∀ x y : Fin 192, C_of_bool false x y = C_blue89a x y := fun _ _ => rfl
      simpa only [hcf] using evalDiagNodeById_spec a
  · rw [ite_pos rfl]
    exact hdeg_red_generic (C_of_bool true) c4PairSum fun a => by
      have hm := (macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl
      simp [C_of_bool, C_redp89a, C_redp, hm.1, hm.2]


lemma evalC4BlueTask_spec (a c b1 b2 b3 b4 : Fin 192)
    (h1 : isFrac a.val b1.val = true) (h2 : isFrac b1.val c.val = true)
    (h3 : isFrac a.val b2.val = true) (h4 : isFrac b2.val c.val = true)
    (h5 : isFrac a.val b3.val = true) (h6 : isFrac b3.val c.val = true)
    (h7 : isFrac a.val b4.val = true) (h8 : isFrac b4.val c.val = true) :
    evalC4BlueTask (a.val, c.val, b1.val, b2.val, b3.val, b4.val) =
      c4PairSum a c b1 b2 + c4PairSum a c b3 b4 := by
  have hpair : ∀ x y : Fin 192,
      isFrac a.val x.val = true → isFrac x.val c.val = true →
      isFrac a.val y.val = true → isFrac y.val c.val = true →
      evalC4PairPre (W_q a.val) (W_q c.val) (pADir a.val x.val) (pCDir x.val c.val)
        (pADir a.val y.val) (pCDir y.val c.val) = c4PairSum a c x y := by
    intro x y hax hxc hay hyc
    have dax := directed_tables_spec a x hax
    have dxc := directed_tables_spec x c hxc
    have day := directed_tables_spec a y hay
    have dyc := directed_tables_spec y c hyc
    let A1 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a x ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
    let C1 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a x ⟨t, ht⟩ * Fb89a x c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
    let A2 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a y ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
    let C2 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a y ⟨t, ht⟩ * Fb89a y c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
    have hev := evalC4PairPre_spec (W_q a.val) (W_q c.val) (pADir a.val x.val) (pCDir x.val c.val)
      (pADir a.val y.val) (pCDir y.val c.val) A1 C1 A2 C2
      (W_q_spec a.val a.isLt).1 (W_q_spec c.val c.isLt).1 dax.1 dxc.2.1 day.1 dyc.2.1
      (fun s hs t ht => by simp only [A1, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
      (fun s hs t ht => by simp only [A2, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
      (fun u hu t ht => by simp only [C1, hu, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec x.val x.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
      (fun u hu t ht => by simp only [C2, hu, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec y.val y.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
      (fun s hs => by simpa [A1, hs] using dax.2.2.2.1 s hs)
      (fun u hu => by simpa [C1, hu] using dxc.2.2.2.2.1 u hu)
      (fun s hs => by simpa [A2, hs] using day.2.2.2.1 s hs)
      (fun u hu => by simpa [C2, hu] using dyc.2.2.2.2.1 u hu)
    rw [hev]; unfold c4PairSum
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro s _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro u _
    have hB1 : ∑ t ∈ Finset.range 40, A1 s.val t * C1 u.val t = bMatSum w89a Fb89a a x c s u := by
      unfold bMatSum; rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro t _; simp only [A1, C1, s.isLt, u.isLt, t.isLt, dite_true]; ring
    have hB2 : ∑ t ∈ Finset.range 40, A2 s.val t * C2 u.val t = bMatSum w89a Fb89a a y c s u := by
      unfold bMatSum; rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro t _; simp only [A2, C2, s.isLt, u.isLt, t.isLt, dite_true]; ring
    rw [hB1, hB2]; rfl
  unfold evalC4BlueTask
  dsimp only
  rw [nat_add_eq, hpair b1 b2 h1 h2 h3 h4, hpair b3 b4 h5 h6 h7 h8]

private lemma evalC4BlueTask_spec_nat (a c : Fin 192) (cval b1 b2 b3 b4 : ℕ)
    (hcv : cval = c.val)
    (hb1 : b1 < 192) (hb2 : b2 < 192) (hb3 : b3 < 192) (hb4 : b4 < 192)
    (h1 : isFrac a.val b1 = true) (h2 : isFrac b1 c.val = true)
    (h3 : isFrac a.val b2 = true) (h4 : isFrac b2 c.val = true)
    (h5 : isFrac a.val b3 = true) (h6 : isFrac b3 c.val = true)
    (h7 : isFrac a.val b4 = true) (h8 : isFrac b4 c.val = true) :
    evalC4BlueTask (a.val, cval, b1, b2, b3, b4) =
      c4PairSum a c ⟨b1, hb1⟩ ⟨b2, hb2⟩ + c4PairSum a c ⟨b3, hb3⟩ ⟨b4, hb4⟩ := by
  have harg : (a.val, cval, b1, b2, b3, b4) =
      (a.val, c.val, (⟨b1, hb1⟩ : Fin 192).val, (⟨b2, hb2⟩ : Fin 192).val,
        (⟨b3, hb3⟩ : Fin 192).val, (⟨b4, hb4⟩ : Fin 192).val) := by
    rw [hcv]
  exact (congrArg evalC4BlueTask harg).trans
    (evalC4BlueTask_spec a c ⟨b1, hb1⟩ ⟨b2, hb2⟩ ⟨b3, hb3⟩ ⟨b4, hb4⟩ h1 h2 h3 h4 h5 h6 h7 h8)

lemma evalC4RedTask_spec (a c b1 b2 b3 b4 : Fin 192)
    (h1 : isFrac a.val b1.val = true) (h2 : isFrac b1.val c.val = true)
    (h3 : isFrac a.val b2.val = true) (h4 : isFrac b2.val c.val = true)
    (h5 : isFrac a.val b3.val = true) (h6 : isFrac b3.val c.val = true)
    (h7 : isFrac a.val b4.val = true) (h8 : isFrac b4.val c.val = true) :
    evalC4RedTask (a.val, c.val, b1.val, b2.val, b3.val, b4.val) =
      c4PairSum a c b1 b3 + c4PairSum a c b1 b4 + c4PairSum a c b2 b3 + c4PairSum a c b2 b4 := by
  have d1a := directed_tables_spec a b1 h1; have d1c := directed_tables_spec b1 c h2
  have d2a := directed_tables_spec a b2 h3; have d2c := directed_tables_spec b2 c h4
  have d3a := directed_tables_spec a b3 h5; have d3c := directed_tables_spec b3 c h6
  have d4a := directed_tables_spec a b4 h7; have d4c := directed_tables_spec b4 c h8
  let A1 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a b1 ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C1 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a b1 ⟨t, ht⟩ * Fb89a b1 c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  let A2 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a b2 ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C2 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a b2 ⟨t, ht⟩ * Fb89a b2 c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  let A3 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a b3 ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C3 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a b3 ⟨t, ht⟩ * Fb89a b3 c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  let A4 (s t : ℕ) := if hs : s < 40 then if ht : t < 40 then Fb89a a b4 ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0
  let C4 (u t : ℕ) := if hu : u < 40 then if ht : t < 40 then w89a b4 ⟨t, ht⟩ * Fb89a b4 c ⟨t, ht⟩ ⟨u, hu⟩ else 0 else 0
  unfold evalC4RedTask
  dsimp only
  rw [evalC4K22Pre_spec (W_q a.val) (W_q c.val)
      (pADir a.val b1.val) (pCDir b1.val c.val) (pADir a.val b2.val) (pCDir b2.val c.val)
      (pADir a.val b3.val) (pCDir b3.val c.val) (pADir a.val b4.val) (pCDir b4.val c.val)
      A1 C1 A2 C2 A3 C3 A4 C4
      (W_q_spec a.val a.isLt).1 (W_q_spec c.val c.isLt).1
      d1a.1 d1c.2.1 d2a.1 d2c.2.1 d3a.1 d3c.2.1 d4a.1 d4c.2.1
      (fun s hs t ht => by simp only [A1, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
      (fun s hs t ht => by simp only [A2, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
      (fun s hs t ht => by simp only [A3, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
      (fun s hs t ht => by simp only [A4, hs, ht, dite_true]; exact Fb89a_le_D _ _ _ _)
      (fun u hu t ht => by simp only [C1, hu, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec b1.val b1.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
      (fun u hu t ht => by simp only [C2, hu, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec b2.val b2.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
      (fun u hu t ht => by simp only [C3, hu, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec b3.val b3.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
      (fun u hu t ht => by simp only [C4, hu, ht, dite_true]; exact Nat.mul_le_mul ((W_q_spec b4.val b4.isLt).2.2 t ht) (Fb89a_le_D _ _ _ _))
      (fun s hs => by simpa [A1, hs] using d1a.2.2.2.1 s hs) (fun u hu => by simpa [C1, hu] using d1c.2.2.2.2.1 u hu)
      (fun s hs => by simpa [A2, hs] using d2a.2.2.2.1 s hs) (fun u hu => by simpa [C2, hu] using d2c.2.2.2.2.1 u hu)
      (fun s hs => by simpa [A3, hs] using d3a.2.2.2.1 s hs) (fun u hu => by simpa [C3, hu] using d3c.2.2.2.2.1 u hu)
      (fun s hs => by simpa [A4, hs] using d4a.2.2.2.1 s hs) (fun u hu => by simpa [C4, hu] using d4c.2.2.2.2.1 u hu)]
  unfold c4PairSum
  simp only [← Finset.sum_add_distrib]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro s _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro u _
  have hB : ∀ (x : Fin 192),
      ∑ t ∈ Finset.range 40,
        (if hs : s.val < 40 then if ht : t < 40 then Fb89a a x ⟨s.val, hs⟩ ⟨t, ht⟩ else 0 else 0) *
        (if hu : u.val < 40 then if ht : t < 40 then w89a x ⟨t, ht⟩ * Fb89a x c ⟨t, ht⟩ ⟨u.val, hu⟩ else 0 else 0) =
      bMatSum w89a Fb89a a x c s u := fun x => by
    unfold bMatSum; rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro t _; simp only [s.isLt, u.isLt, t.isLt, dite_true]; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  dsimp only [A1, C1, A2, C2, A3, C3, A4, C4]
  rw [hB b1, hB b2, hB b3, hB b4]
  simp only [w89a]; ring

private lemma evalC4RedTask_spec_nat (a c : Fin 192) (cval b1 b2 b3 b4 : ℕ)
    (hcv : cval = c.val)
    (hb1 : b1 < 192) (hb2 : b2 < 192) (hb3 : b3 < 192) (hb4 : b4 < 192)
    (h1 : isFrac a.val b1 = true) (h2 : isFrac b1 c.val = true)
    (h3 : isFrac a.val b2 = true) (h4 : isFrac b2 c.val = true)
    (h5 : isFrac a.val b3 = true) (h6 : isFrac b3 c.val = true)
    (h7 : isFrac a.val b4 = true) (h8 : isFrac b4 c.val = true) :
    evalC4RedTask (a.val, cval, b1, b2, b3, b4) =
      c4PairSum a c ⟨b1, hb1⟩ ⟨b3, hb3⟩ + c4PairSum a c ⟨b1, hb1⟩ ⟨b4, hb4⟩ +
      c4PairSum a c ⟨b2, hb2⟩ ⟨b3, hb3⟩ + c4PairSum a c ⟨b2, hb2⟩ ⟨b4, hb4⟩ := by
  have harg : (a.val, cval, b1, b2, b3, b4) =
      (a.val, c.val, (⟨b1, hb1⟩ : Fin 192).val, (⟨b2, hb2⟩ : Fin 192).val,
        (⟨b3, hb3⟩ : Fin 192).val, (⟨b4, hb4⟩ : Fin 192).val) := by
    rw [hcv]
  exact (congrArg evalC4RedTask harg).trans
    (evalC4RedTask_spec a c ⟨b1, hb1⟩ ⟨b2, hb2⟩ ⟨b3, hb3⟩ ⟨b4, hb4⟩ h1 h2 h3 h4 h5 h6 h7 h8)

lemma evalC4BlueList_spec :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      evalC4BlueList ts acc = acc + (ts.map evalC4BlueTask).sum
  | [], acc => by simp [evalC4BlueList]
  | t :: ts, acc => by
    simp only [evalC4BlueList, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalC4BlueList_spec ts]; ring

lemma evalC4RedList_spec :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      evalC4RedList ts acc = acc + (ts.map evalC4RedTask).sum
  | [], acc => by simp [evalC4RedList]
  | t :: ts, acc => by
    simp only [evalC4RedList, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalC4RedList_spec ts]; ring

def enumCommonPairsGo (useRed : Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | b1 :: rest =>
    match mask4C useRed b1 with
    | (m0, m1, m2, m3) =>
      let ps := (rest.filter (fun b2 => Nat.beq (getBit4 m0 m1 m2 m3 b2) 1)).map (fun b2 => (b1, b2))
      ps ++ enumCommonPairsGo useRed rest

def enumCommonPairs (useRed : Bool) (a c : Nat) : List (Nat × Nat) :=
  enumCommonPairsGo useRed (commonNbs a c)

private lemma enumCommonPairs_sum (useRed : Bool) (a c : Fin 192) :
    ((enumCommonPairs useRed a.val c.val).map (fun p =>
      if h : p.1 < 192 ∧ p.2 < 192 then c4PairSum a c ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)).sum =
    ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
      C_of_bool useRed b1 b2 * c4PairSum a c b1 b2 := by
  have hcn := commonNbs_spec a c
  have hgo : ∀ (xs : List ℕ), xs.Pairwise (· < ·) → (∀ x ∈ xs, x < 192) →
      ∀ (P : Fin 192 → Prop) [DecidablePred P], (∀ x : Fin 192, x.val ∈ xs ↔ P x) →
      ((enumCommonPairsGo useRed xs).map (fun p => if h : p.1 < 192 ∧ p.2 < 192 then c4PairSum a c ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)).sum =
      ∑ b1 ∈ Finset.univ.filter P, ∑ b2 ∈ Finset.univ.filter (fun b2 => P b2 ∧ b1 < b2),
        C_of_bool useRed b1 b2 * c4PairSum a c b1 b2 := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ P _ hmem
      have hempty : Finset.univ.filter P = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact absurd ((hmem x).mpr h) (by simp)
      simp [enumCommonPairsGo, hempty]
    | cons b1 rest ih =>
      intro hpw hxs P _ hmem
      have hb1 : b1 < 192 := hxs b1 (by simp)
      rw [List.pairwise_cons] at hpw
      have hP_rest : ∀ x : Fin 192, x.val ∈ rest ↔ (P x ∧ ⟨b1, hb1⟩ < x) := by
        intro x; constructor
        · intro hx; exact ⟨(hmem x).mp (by simp [hx]), hpw.1 x.val hx⟩
        · rintro ⟨hpx, hlt⟩
          have := (hmem x).mpr hpx
          rcases List.mem_cons.mp this with heq | hr
          · exact absurd heq (Nat.ne_of_gt hlt)
          · exact hr
      have hP_filt : ∀ x : Fin 192,
          x.val ∈ rest.filter (fun b2 => Nat.beq (getBit4 (mask4C useRed b1).1 (mask4C useRed b1).2.1
            (mask4C useRed b1).2.2.1 (mask4C useRed b1).2.2.2 b2) 1) ↔
          ((P x ∧ ⟨b1, hb1⟩ < x) ∧ C_of_bool useRed ⟨b1, hb1⟩ x = 1) := by
        intro x
        rw [List.mem_filter, hP_rest x, mask4C_spec useRed b1 x.val hb1 x.isLt, nat_beq_iff]
      have hps : (((rest.filter (fun b2 => Nat.beq (getBit4 (mask4C useRed b1).1 (mask4C useRed b1).2.1
            (mask4C useRed b1).2.2.1 (mask4C useRed b1).2.2.2 b2) 1)).map (fun b2 => (b1, b2))).map
            (fun p => if h : p.1 < 192 ∧ p.2 < 192 then c4PairSum a c ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)).sum =
          ∑ b2 ∈ Finset.univ.filter (fun b2 => P b2 ∧ ⟨b1, hb1⟩ < b2),
            C_of_bool useRed ⟨b1, hb1⟩ b2 * c4PairSum a c ⟨b1, hb1⟩ b2 := by
        have h1 := list_sum_fin192_of_pairwise (hpw.2.filter _)
          (fun x hx => hxs x (by simp [(List.mem_filter.mp hx).1]))
          (fun x => (P x ∧ ⟨b1, hb1⟩ < x) ∧ C_of_bool useRed ⟨b1, hb1⟩ x = 1) hP_filt
          (fun b2 => c4PairSum a c ⟨b1, hb1⟩ b2)
        let pred : ℕ → Bool := fun b2 => Nat.beq (getBit4 (mask4C useRed b1).1 (mask4C useRed b1).2.1
          (mask4C useRed b1).2.2.1 (mask4C useRed b1).2.2.2 b2) 1
        have hmap_eq : (((rest.filter pred).map (fun b2 => (b1, b2))).map
              (fun p => if h : p.1 < 192 ∧ p.2 < 192 then c4PairSum a c ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)) =
            ((rest.filter pred).map (fun x => if hx : x < 192 then c4PairSum a c ⟨b1, hb1⟩ ⟨x, hx⟩ else 0)) := by
          rw [List.map_map]; apply List.map_congr_left; intro x _; simp [hb1]
        dsimp only [pred] at hmap_eq
        rw [hmap_eq, h1, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b2 _
        by_cases hpb : P b2 ∧ ⟨b1, hb1⟩ < b2
        · by_cases hc : C_of_bool useRed ⟨b1, hb1⟩ b2 = 1
          · simp [hpb, hc]
          · have hc0 : C_of_bool useRed ⟨b1, hb1⟩ b2 = 0 := by have := C_of_bool_le_one useRed ⟨b1, hb1⟩ b2; omega
            simp [hpb, hc0]
        · simp [hpb]
      have hsp : Finset.univ.filter P = insert ⟨b1, hb1⟩ (Finset.univ.filter fun x => P x ∧ ⟨b1, hb1⟩ < x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hpx
          rcases List.mem_cons.mp ((hmem x).mpr hpx) with heq | hr
          · left; exact Fin.ext heq
          · right; exact ⟨hpx, hpw.1 x.val hr⟩
        · rintro (rfl | ⟨hpx, _⟩)
          · exact (hmem ⟨b1, hb1⟩).mp (by simp)
          · exact hpx
      have hih := ih hpw.2 (fun z hz => hxs z (by simp [hz])) (fun x => P x ∧ ⟨b1, hb1⟩ < x) hP_rest
      rcases hmb : mask4C useRed b1 with ⟨m0, m1, m2, m3⟩
      simp only [enumCommonPairsGo, hmb]
      rw [hmb] at hps
      dsimp only at hps
      rw [List.map_append, List.sum_append, hps, hih, hsp, Finset.sum_insert (by simp)]
      refine congrArg₂ (· + ·) rfl ?_; apply Finset.sum_congr rfl; intro x hx
      have hxlt : ⟨b1, hb1⟩ < x := (Finset.mem_filter.mp hx).2.2
      apply Finset.sum_congr
      · ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hpy, _⟩, hlt⟩; exact ⟨hpy, hlt⟩
        · rintro ⟨hpy, hlt⟩; exact ⟨⟨hpy, lt_trans hxlt hlt⟩, hlt⟩
      · intro _ _; rfl
  unfold enumCommonPairs
  rw [hgo (commonNbs a.val c.val) hcn.1 hcn.2.1
      (fun x => isFrac a.val x.val = true ∧ isFrac c.val x.val = true) hcn.2.2, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro b1 _
  by_cases h1 : isFrac a.val b1.val = true ∧ isFrac c.val b1.val = true
  · rw [ite_pos h1, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro b2 _
    by_cases hlt : b1 < b2
    · rw [ite_pos hlt]
      by_cases h2 : isFrac a.val b2.val = true ∧ isFrac c.val b2.val = true
      · rw [ite_pos ⟨h2, hlt⟩]
      · rw [ite_neg (fun h => h2 h.1)]; symm
        by_cases hfa : isFrac a.val b2.val = true
        · have hfc : isFrac c.val b2.val = false := Bool.eq_false_iff.mpr (fun h => h2 ⟨hfa, h⟩)
          rw [c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inr (Or.inr (Or.inr hfc))), mul_zero]
        · rw [c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr hfa)))), mul_zero]
    · rw [ite_neg hlt, ite_neg (fun h => hlt h.2)]
  · rw [ite_neg h1]; symm
    apply Finset.sum_eq_zero; intro b2 _
    by_cases hfa : isFrac a.val b1.val = true
    · have hfc : isFrac c.val b1.val = false := Bool.eq_false_iff.mpr (fun h => h1 ⟨hfa, h⟩)
      rw [c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inr (Or.inl hfc)), mul_zero]
    · rw [c4PairSum_eq_zero_of_not_frac a c b1 b2 (Or.inl (Bool.eq_false_iff.mpr hfa)), mul_zero]

def checkC4BlueGoC (a : Nat) : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat) → Option (List (Nat × Nat × Nat × Nat × Nat × Nat))
  | 0, ts => some ts
  | kc + 1, ts =>
    let c := Nat.sub 191 kc
    if Nat.ble (Nat.add a 1) c && Nat.beq (C_blue a c) 1 && inCoverBlue a c then
      match enumCommonPairs false a c with
      | [] => checkC4BlueGoC a kc ts
      | [(p1, p2), (p3, p4)] =>
        match ts with
        | (ta, tc, b1, b2, b3, b4) :: ts' =>
          if Nat.beq ta a && Nat.beq tc c &&
             Nat.beq b1 p1 && Nat.beq b2 p2 && Nat.beq b3 p3 && Nat.beq b4 p4 &&
             Nat.ble (Nat.add b1 1) 192 && Nat.ble (Nat.add b2 1) 192 &&
             Nat.ble (Nat.add b3 1) 192 && Nat.ble (Nat.add b4 1) 192 &&
             isFrac a b1 && isFrac b1 c && isFrac a b2 && isFrac b2 c &&
             isFrac a b3 && isFrac b3 c && isFrac a b4 && isFrac b4 c then
            checkC4BlueGoC a kc ts'
          else none
        | [] => none
      | _ => none
    else checkC4BlueGoC a kc ts

def checkC4BlueGoAN (nC : Nat) : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat) → Option (List (Nat × Nat × Nat × Nat × Nat × Nat))
  | 0, ts => some ts
  | ka + 1, ts =>
    let a := Nat.sub 191 ka
    match checkC4BlueGoC a nC ts with
    | some ts' => checkC4BlueGoAN nC ka ts'
    | none => none

def checkC4BlueGoA : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat) → Option (List (Nat × Nat × Nat × Nat × Nat × Nat)) :=
  checkC4BlueGoAN 192

def checkC4BlueTasksMatchN (nA nC : Nat) (tasks : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  match checkC4BlueGoAN nC nA tasks with
  | some [] => true
  | _ => false

def checkC4BlueTasksMatch (tasks : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  checkC4BlueTasksMatchN 192 192 tasks

private lemma list_sum_pair2_generic {n : ℕ} (P : Fin n → Fin n → ℕ)
    (b1 b2 b3 b4 : ℕ) (h1 : b1 < n) (h2 : b2 < n) (h3 : b3 < n) (h4 : b4 < n) :
    (([(b1, b2), (b3, b4)]).map (fun p =>
      if h : p.1 < n ∧ p.2 < n then P ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)).sum =
    P ⟨b1, h1⟩ ⟨b2, h2⟩ + P ⟨b3, h3⟩ ⟨b4, h4⟩ := by
  simp [h1, h2, h3, h4]

private lemma filter_sub_self_univ {n : ℕ} :
    Finset.univ.filter (fun a : Fin n => n - n ≤ a.val) = Finset.univ := by
  ext a; simp

private lemma filter_sub_self_and {n : ℕ} (a : Fin n) :
    Finset.univ.filter (fun c : Fin n => n - n ≤ c.val ∧ a < c) =
    Finset.univ.filter (fun c : Fin n => a < c) := by
  ext c; simp

private lemma sum2_congr_generic {n : ℕ} (F G : Fin n → Fin n → ℕ)
    (h : ∀ a c : Fin n, F a c = G a c) :
    (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c), F a c) =
    ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c), G a c :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => h a c

private def F_blue (a c : Fin 192) : ℕ :=
  if C_blue89a a c = 1 ∧ inCoverBlue a.val c.val = true then
    ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
      C_blue89a b1 b2 * c4PairSum a c b1 b2
  else 0

private lemma checkC4BlueGoC_spec : ∀ (a : Fin 192) (kc : ℕ) (ts tsOut : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)), kc ≤ 192 →
    checkC4BlueGoC a.val kc ts = some tsOut →
    (ts.map evalC4BlueTask).sum = (tsOut.map evalC4BlueTask).sum +
      ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 192 - kc ≤ c.val ∧ a < c), F_blue a c := by
  intro a kc
  induction kc with
  | zero =>
    intro ts tsOut _ h; simp only [checkC4BlueGoC] at h; injection h with h; subst h
    have he : Finset.univ.filter (fun c : Fin 192 => 192 - 0 ≤ c.val ∧ a < c) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    simp [he]
  | succ kc ih =>
    intro ts tsOut hle h
    have h192 : Nat.sub 191 kc = 192 - (kc + 1) := by change 191 - kc = 192 - (kc + 1); omega
    have hclt : 192 - (kc + 1) < 192 := by omega
    let c : Fin 192 := ⟨192 - (kc + 1), hclt⟩
    have hsp : Finset.univ.filter (fun x : Fin 192 => 192 - (kc + 1) ≤ x.val ∧ a < x) =
        (if a < c then {c} else ∅) ∪ Finset.univ.filter (fun x : Fin 192 => 192 - kc ≤ x.val ∧ a < x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hac
      · simp only [Finset.mem_singleton, Fin.ext_iff, c]; constructor
        · rintro ⟨h1, h2⟩
          by_cases hx : x.val = 192 - (kc + 1)
          · left; exact hx
          · right; exact ⟨by omega, h2⟩
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨by omega, show a.val < x.val by have : a.val < c.val := hac; dsimp only [c] at this; omega⟩
          · exact ⟨by omega, h2⟩
      · simp only [Finset.notMem_empty, false_or]; constructor
        · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
          by_contra hlt; have hx : x.val = 192 - (kc + 1) := by omega
          exact hac (show a.val < c.val by have : a.val < x.val := h2; dsimp only [c]; omega)
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have hd : Disjoint (if a < c then ({c} : Finset (Fin 192)) else ∅)
        (Finset.univ.filter (fun x : Fin 192 => 192 - kc ≤ x.val ∧ a < x)) := by
      split_ifs
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        subst h1; dsimp only [c] at h2; omega
      · exact Finset.disjoint_empty_left _
    simp only [checkC4BlueGoC, h192] at h
    by_cases hcond : a < c ∧ C_blue89a a c = 1 ∧ inCoverBlue a.val c.val = true
    · have hbt : (Nat.ble (Nat.add a.val 1) c.val && Nat.beq (C_blue a.val c.val) 1 && inCoverBlue a.val c.val) = true := by
        simp only [Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_beq_iff]
        exact ⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2⟩
      dsimp only [c] at hbt
      simp only [hbt, ↓reduceIte] at h
      have hps_sum := enumCommonPairs_sum false a c
      simp only [C_of_bool, Bool.false_eq_true, ite_false] at hps_sum
      cases hps : enumCommonPairs false a.val c.val with
      | nil =>
        rw [hps] at h hps_sum
        simp only [List.map_nil, List.sum_nil] at hps_sum
        have hFc : F_blue a c = 0 := by dsimp only [F_blue]; rw [ite_pos hcond.2, ← hps_sum]
        rw [ih ts tsOut (by omega) h, hsp, Finset.sum_union hd, ite_pos hcond.1, Finset.sum_singleton, hFc, zero_add]
      | cons q1 qs1 =>
        cases qs1 with
        | nil => rw [hps] at h; simp at h
        | cons q2 qs2 =>
          cases qs2 with
          | cons _ _ => rw [hps] at h; simp at h
          | nil =>
            rcases q1 with ⟨p1, p2⟩; rcases q2 with ⟨p3, p4⟩
            rw [hps] at h hps_sum
            cases ts with
            | nil => simp at h
            | cons hdT ts' =>
              rcases hdT with ⟨ta, tc, b1, b2, b3, b4⟩
              dsimp only at h
              split_ifs at h with hc_eq
              simp only [Bool.and_eq_true, nat_beq_iff, nat_ble_iff, nat_add_eq] at hc_eq
              rcases hc_eq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hta, htc⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩,
                hl1⟩, hl2⟩, hl3⟩, hl4⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩, hf6⟩, hf7⟩, hf8⟩
              subst hta htc hb1 hb2 hb3 hb4
              have hlt1 : b1 < 192 := by omega
              have hlt2 : b2 < 192 := by omega
              have hlt3 : b3 < 192 := by omega
              have hlt4 : b4 < 192 := by omega
              have hevt := evalC4BlueTask_spec_nat a c (192 - (kc + 1)) b1 b2 b3 b4 rfl
                hlt1 hlt2 hlt3 hlt4 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
              have hpair2 := list_sum_pair2_generic (c4PairSum a c) b1 b2 b3 b4 hlt1 hlt2 hlt3 hlt4
              have hFc : evalC4BlueTask (a.val, 192 - (kc + 1), b1, b2, b3, b4) = F_blue a c := by
                dsimp only [F_blue]; rw [ite_pos hcond.2]; exact (hevt.trans hpair2.symm).trans hps_sum
              rw [List.map_cons, List.sum_cons, ih ts' tsOut (by omega) h, hFc,
                  hsp, Finset.sum_union hd, ite_pos hcond.1, Finset.sum_singleton]
              exact Nat.add_left_comm _ _ _
    · have hbf : (Nat.ble (Nat.add a.val 1) c.val && Nat.beq (C_blue a.val c.val) 1 && inCoverBlue a.val c.val) = false := by
        cases h' : (Nat.ble (Nat.add a.val 1) c.val && Nat.beq (C_blue a.val c.val) 1 && inCoverBlue a.val c.val)
        · rfl
        · simp only [Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_beq_iff] at h'
          exact absurd ⟨h'.1.1, h'.1.2, h'.2⟩ hcond
      dsimp only [c] at hbf
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      rw [ih ts tsOut (by omega) h, hsp, Finset.sum_union hd]
      by_cases hac : a < c
      · rw [ite_pos hac, Finset.sum_singleton]
        have hFc : F_blue a c = 0 := by dsimp only [F_blue]; exact ite_neg (fun hc => hcond ⟨hac, hc⟩)
        rw [hFc, zero_add]
      · rw [ite_neg hac, Finset.sum_empty, zero_add]

private lemma checkC4BlueGoAN_spec (nC : ℕ) (hnC : nC = 192) :
    ∀ (ka : ℕ) (ts tsOut : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)), ka ≤ 192 →
    checkC4BlueGoAN nC ka ts = some tsOut →
    (ts.map evalC4BlueTask).sum = (tsOut.map evalC4BlueTask).sum +
      ∑ a ∈ Finset.univ.filter (fun a : Fin 192 => 192 - ka ≤ a.val),
        ∑ c ∈ Finset.univ.filter (fun c => a < c), F_blue a c := by
  intro ka
  induction ka with
  | zero =>
    intro ts tsOut _ h; simp only [checkC4BlueGoAN] at h; injection h with h; subst h
    have he : Finset.univ.filter (fun a : Fin 192 => 192 - 0 ≤ a.val) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    simp [he]
  | succ ka ih =>
    intro ts tsOut hle h
    have h192 : Nat.sub 191 ka = 192 - (ka + 1) := by change 191 - ka = 192 - (ka + 1); omega
    have halt : 192 - (ka + 1) < 192 := by omega
    let a : Fin 192 := ⟨192 - (ka + 1), halt⟩
    simp only [checkC4BlueGoAN, h192] at h
    cases hc : checkC4BlueGoC a.val nC ts with
    | none => rw [hc] at h; simp at h
    | some ts' =>
      rw [hc] at h
      have h1 := checkC4BlueGoC_spec a nC ts ts' (by omega) hc
      rw [hnC] at h1
      rw [filter_sub_self_and] at h1
      have h2 := ih ts' tsOut (by omega) h
      have hsp : Finset.univ.filter (fun x : Fin 192 => 192 - (ka + 1) ≤ x.val) =
          insert a (Finset.univ.filter fun x : Fin 192 => 192 - ka ≤ x.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, a]; omega
      rw [h1, h2, hsp, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]; omega)]
      have hadd3 : ∀ x y z : ℕ, (x + y) + z = x + (z + y) := fun _ _ _ => by ring
      exact hadd3 _ _ _

private lemma checkC4BlueTasksMatchN_spec (nA nC : ℕ) (hnA : nA = 192) (hnC : nC = 192)
    (tasks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hchk : checkC4BlueTasksMatchN nA nC tasks = true) :
    evalC4BlueList tasks 0 =
      ∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c), F_blue a c := by
  unfold checkC4BlueTasksMatchN at hchk
  cases h : checkC4BlueGoAN nC nA tasks with
  | none => rw [h] at hchk; simp at hchk
  | some rem =>
    rw [h] at hchk
    cases rem with
    | cons _ _ => simp at hchk
    | nil =>
      rw [evalC4BlueList_spec, zero_add]
      have hf := checkC4BlueGoAN_spec nC hnC nA tasks [] (by omega) h
      rw [hnA] at hf
      rw [filter_sub_self_univ] at hf
      have hnil : ([].map evalC4BlueTask).sum = 0 := rfl
      rw [hnil, Nat.zero_add] at hf
      exact hf

theorem checkC4BlueTasksMatch_spec (tasks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hchk : checkC4BlueTasksMatch tasks = true) :
    evalC4BlueList tasks 0 =
      ∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C_blue89a a c = 1 ∧ inCoverBlue a.val c.val = true then
          ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C_blue89a b1 b2 * c4PairSum a c b1 b2
        else 0 :=
  (checkC4BlueTasksMatchN_spec 192 192 rfl rfl tasks hchk).trans (sum2_congr_generic _ _ fun _ _ => rfl)

def norm2 (x y : Nat) : Nat × Nat := if Nat.ble x y then (x, y) else (y, x)

def pairEq (p q : Nat × Nat) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2 q.2

def matchK22Pairs (ps : List (Nat × Nat)) (b1 b2 b3 b4 : Nat) : Bool :=
  let q1 := norm2 b1 b3
  let q2 := norm2 b1 b4
  let q3 := norm2 b2 b3
  let q4 := norm2 b2 b4
  match ps with
  | [p1, p2, p3, p4] =>
    (!pairEq q1 q2) && (!pairEq q1 q3) && (!pairEq q1 q4) &&
    (!pairEq q2 q3) && (!pairEq q2 q4) && (!pairEq q3 q4) &&
    ([p1, p2, p3, p4].any (pairEq q1)) && ([p1, p2, p3, p4].any (pairEq q2)) &&
    ([p1, p2, p3, p4].any (pairEq q3)) && ([p1, p2, p3, p4].any (pairEq q4))
  | _ => false

private lemma list4_perm_of_distinct_subset {α : Type*} [DecidableEq α]
    (p1 p2 p3 p4 q1 q2 q3 q4 : α)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h14 : q1 ≠ q4) (h23 : q2 ≠ q3) (h24 : q2 ≠ q4) (h34 : q3 ≠ q4)
    (hm1 : q1 = p1 ∨ q1 = p2 ∨ q1 = p3 ∨ q1 = p4)
    (hm2 : q2 = p1 ∨ q2 = p2 ∨ q2 = p3 ∨ q2 = p4)
    (hm3 : q3 = p1 ∨ q3 = p2 ∨ q3 = p3 ∨ q3 = p4)
    (hm4 : q4 = p1 ∨ q4 = p2 ∨ q4 = p3 ∨ q4 = p4) :
    [p1, p2, p3, p4].Perm [q1, q2, q3, q4] := by
  have hsub : ({q1, q2, q3, q4} : Finset α) ⊆ {p1, p2, p3, p4} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
  have hcard_q : ({q1, q2, q3, q4} : Finset α).card = 4 := by
    simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  have hcard3 : ∀ a b c : α, ({a, b, c} : Finset α).card ≤ 3 := fun a b c =>
    le_trans (Finset.card_insert_le a {b, c}) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le b {c}) (by simp)))
  have hcard_p : ({p1, p2, p3, p4} : Finset α).card ≤ 4 :=
    le_trans (Finset.card_insert_le p1 {p2, p3, p4}) (Nat.succ_le_succ (hcard3 p2 p3 p4))
  have heq_s : ({q1, q2, q3, q4} : Finset α) = {p1, p2, p3, p4} :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hcard4 : ({p1, p2, p3, p4} : Finset α).card = 4 := by rw [← heq_s, hcard_q]
  have hne : ∀ a b c d : α, ({a, b, c, d} : Finset α) = {p1, p2, p3, p4} → a ≠ b := by
    intro a b c d hset hab; subst hab
    have hc : ({a, a, c, d} : Finset α).card = 4 := by rw [hset]; exact hcard4
    have hdup : ({a, a, c, d} : Finset α) = {a, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | h; exact Or.inl rfl; exact h, Or.inr⟩
    rw [hdup] at hc; have := hcard3 a c d; omega
  have hnd_p : [p1, p2, p3, p4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨hne p1 p2 p3 p4 rfl,
             hne p1 p3 p2 p4 (by rw [Finset.insert_comm p3 p2]),
             hne p1 p4 p2 p3 (by rw [Finset.insert_comm p4 p2, Finset.pair_comm p4 p3])⟩,
            ⟨hne p2 p3 p1 p4 (by rw [Finset.insert_comm p3 p1, Finset.insert_comm p2 p1]),
             hne p2 p4 p1 p3 (by rw [Finset.insert_comm p4 p1, Finset.pair_comm p4 p3, Finset.insert_comm p2 p1])⟩,
             ⟨hne p3 p4 p1 p2 (by rw [Finset.insert_comm p4 p1, Finset.pair_comm p4 p2, Finset.insert_comm p3 p1, Finset.insert_comm p3 p2]),
              not_false⟩⟩
  have hnd_q : [q1, q2, q3, q4].Nodup := by
    simp [List.nodup_cons, h12, h13, h14, h23, h24, h34]
  exact (List.perm_ext_iff_of_nodup hnd_p hnd_q).mpr (fun x => by
    have := Finset.ext_iff.mp heq_s x; simpa using this.symm)

private lemma matchK22Pairs_sum (a c b1 b2 b3 b4 : Fin 192) (ps : List (ℕ × ℕ))
    (h : matchK22Pairs ps b1.val b2.val b3.val b4.val = true) :
    (ps.map (fun p => if hp : p.1 < 192 ∧ p.2 < 192 then c4PairSum a c ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ else 0)).sum =
      c4PairSum a c b1 b3 + c4PairSum a c b1 b4 + c4PairSum a c b2 b3 + c4PairSum a c b2 b4 := by
  have hpeq : ∀ p q : ℕ × ℕ, pairEq p q = true ↔ p = q := fun p q => by
    unfold pairEq; rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff]
    exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun heq => heq ▸ ⟨rfl, rfl⟩⟩
  have hpne : ∀ p q : ℕ × ℕ, (!pairEq p q) = true ↔ p ≠ q := fun p q => by
    rw [Bool.not_eq_true']; constructor
    · intro hf heq; have := (hpeq p q).mpr heq; rw [hf] at this; exact Bool.false_ne_true this
    · intro hne
      cases hx : pairEq p q with
      | false => rfl
      | true => exact absurd ((hpeq p q).mp hx) hne
  have hnorm : ∀ x y : Fin 192,
      (let p := norm2 x.val y.val
       if hp : p.1 < 192 ∧ p.2 < 192 then c4PairSum a c ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ else 0) = c4PairSum a c x y := by
    intro x y; unfold norm2
    by_cases hle : x.val ≤ y.val
    · simp [(nat_ble_iff _ _).mpr hle, x.isLt, y.isLt]
    · have hf : Nat.ble x.val y.val = false := by
        cases hx : Nat.ble x.val y.val with
        | false => rfl
        | true => exact absurd ((nat_ble_iff _ _).mp hx) hle
      simp only [hf, Bool.false_eq_true, ↓reduceIte, x.isLt, y.isLt, and_self, dite_true]
      exact c4PairSum_symm_right a c y x
  unfold matchK22Pairs at h
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · set q1 := norm2 b1.val b3.val
    set q2 := norm2 b1.val b4.val
    set q3 := norm2 b2.val b3.val
    set q4 := norm2 b2.val b4.val
    simp only [Bool.and_eq_true, hpne, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, hpeq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩
    let F (p : ℕ × ℕ) : ℕ := if hp : p.1 < 192 ∧ p.2 < 192 then c4PairSum a c ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ else 0
    have hperm : [p1, p2, p3, p4].Perm [q1, q2, q3, q4] :=
      list4_perm_of_distinct_subset p1 p2 p3 p4 q1 q2 q3 q4 h12 h13 h14 h23 h24 h34 hm1 hm2 hm3 hm4
    have hsum_p : ([p1, p2, p3, p4].map F).sum = ([q1, q2, q3, q4].map F).sum :=
      (hperm.map F).sum_eq
    change ([p1, p2, p3, p4].map F).sum = _
    rw [hsum_p]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, F, q1, q2, q3, q4]
    rw [hnorm b1 b3, hnorm b1 b4, hnorm b2 b3, hnorm b2 b4]; ring
  · simp at h

def checkC4RedGoC (a : Nat) : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat) → Option (List (Nat × Nat × Nat × Nat × Nat × Nat))
  | 0, ts => some ts
  | kc + 1, ts =>
    let c := Nat.sub 191 kc
    if Nat.ble (Nat.add a 1) c && Nat.beq (C_redp a c) 1 && inCoverRedp a c && (!isFrac a c) then
      let ps := enumCommonPairs true a c
      match ps with
      | [] => checkC4RedGoC a kc ts
      | _ =>
        match ts with
        | (ta, tc, b1, b2, b3, b4) :: ts' =>
          if Nat.beq ta a && Nat.beq tc c &&
             Nat.ble (Nat.add b1 1) 192 && Nat.ble (Nat.add b2 1) 192 &&
             Nat.ble (Nat.add b3 1) 192 && Nat.ble (Nat.add b4 1) 192 &&
             isFrac a b1 && isFrac b1 c && isFrac a b2 && isFrac b2 c &&
             isFrac a b3 && isFrac b3 c && isFrac a b4 && isFrac b4 c &&
             matchK22Pairs ps b1 b2 b3 b4 then
            checkC4RedGoC a kc ts'
          else none
        | [] => none
    else checkC4RedGoC a kc ts

def checkC4RedGoAN (nC : Nat) : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat) → Option (List (Nat × Nat × Nat × Nat × Nat × Nat))
  | 0, ts => some ts
  | ka + 1, ts =>
    let a := Nat.sub 191 ka
    match checkC4RedGoC a nC ts with
    | some ts' => checkC4RedGoAN nC ka ts'
    | none => none

def checkC4RedGoA : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat) → Option (List (Nat × Nat × Nat × Nat × Nat × Nat)) :=
  checkC4RedGoAN 192

def checkC4RedTasksMatchN (nA nC : Nat) (tasks : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  match checkC4RedGoAN nC nA tasks with
  | some [] => true
  | _ => false

def checkC4RedTasksMatch (tasks : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  checkC4RedTasksMatchN 192 192 tasks

private def F_red (a c : Fin 192) : ℕ :=
  if C_redp89a a c = 1 ∧ inCoverRedp a.val c.val = true ∧ isFrac a.val c.val = false then
    ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
      C_redp89a b1 b2 * c4PairSum a c b1 b2
  else 0

private lemma checkC4RedGoC_spec : ∀ (a : Fin 192) (kc : ℕ) (ts tsOut : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)), kc ≤ 192 →
    checkC4RedGoC a.val kc ts = some tsOut →
    (ts.map evalC4RedTask).sum = (tsOut.map evalC4RedTask).sum +
      ∑ c ∈ Finset.univ.filter (fun c : Fin 192 => 192 - kc ≤ c.val ∧ a < c), F_red a c := by
  intro a kc
  induction kc with
  | zero =>
    intro ts tsOut _ h; simp only [checkC4RedGoC] at h; injection h with h; subst h
    have he : Finset.univ.filter (fun c : Fin 192 => 192 - 0 ≤ c.val ∧ a < c) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    simp [he]
  | succ kc ih =>
    intro ts tsOut hle h
    have h192 : Nat.sub 191 kc = 192 - (kc + 1) := by change 191 - kc = 192 - (kc + 1); omega
    have hclt : 192 - (kc + 1) < 192 := by omega
    let c : Fin 192 := ⟨192 - (kc + 1), hclt⟩
    have hsp : Finset.univ.filter (fun x : Fin 192 => 192 - (kc + 1) ≤ x.val ∧ a < x) =
        (if a < c then {c} else ∅) ∪ Finset.univ.filter (fun x : Fin 192 => 192 - kc ≤ x.val ∧ a < x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hac
      · simp only [Finset.mem_singleton, Fin.ext_iff, c]; constructor
        · rintro ⟨h1, h2⟩
          by_cases hx : x.val = 192 - (kc + 1)
          · left; exact hx
          · right; exact ⟨by omega, h2⟩
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨by omega, show a.val < x.val by have : a.val < c.val := hac; dsimp only [c] at this; omega⟩
          · exact ⟨by omega, h2⟩
      · simp only [Finset.notMem_empty, false_or]; constructor
        · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
          by_contra hlt; have hx : x.val = 192 - (kc + 1) := by omega
          exact hac (show a.val < c.val by have : a.val < x.val := h2; dsimp only [c]; omega)
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have hd : Disjoint (if a < c then ({c} : Finset (Fin 192)) else ∅)
        (Finset.univ.filter (fun x : Fin 192 => 192 - kc ≤ x.val ∧ a < x)) := by
      split_ifs
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        subst h1; dsimp only [c] at h2; omega
      · exact Finset.disjoint_empty_left _
    simp only [checkC4RedGoC, h192] at h
    by_cases hcond : a < c ∧ C_redp89a a c = 1 ∧ inCoverRedp a.val c.val = true ∧ isFrac a.val c.val = false
    · have hbt : (Nat.ble (Nat.add a.val 1) c.val && Nat.beq (C_redp a.val c.val) 1 && inCoverRedp a.val c.val && (!isFrac a.val c.val)) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff, nat_add_eq, nat_beq_iff]
        exact ⟨⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2.1⟩, hcond.2.2.2⟩
      dsimp only [c] at hbt
      simp only [hbt, ↓reduceIte] at h
      have hps_sum := enumCommonPairs_sum true a c
      simp only [C_of_bool, ite_true] at hps_sum
      cases hps : enumCommonPairs true a.val c.val with
      | nil =>
        rw [hps] at h hps_sum
        simp only [List.map_nil, List.sum_nil] at hps_sum
        have hFc : F_red a c = 0 := by dsimp only [F_red]; rw [ite_pos hcond.2, ← hps_sum]
        rw [ih ts tsOut (by omega) h, hsp, Finset.sum_union hd, ite_pos hcond.1, Finset.sum_singleton, hFc, zero_add]
      | cons q0 qs0 =>
        rw [hps] at h
        cases ts with
        | nil => simp at h
        | cons hdT ts' =>
          rcases hdT with ⟨ta, tc, b1, b2, b3, b4⟩
          dsimp only at h
          split_ifs at h with hc_eq
          simp only [Bool.and_eq_true, nat_beq_iff, nat_ble_iff, nat_add_eq] at hc_eq
          rcases hc_eq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hta, htc⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩,
            hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩, hf6⟩, hf7⟩, hf8⟩, hk22⟩
          subst hta htc
          have hlt1 : b1 < 192 := by omega
          have hlt2 : b2 < 192 := by omega
          have hlt3 : b3 < 192 := by omega
          have hlt4 : b4 < 192 := by omega
          have hevt := evalC4RedTask_spec_nat a c (192 - (kc + 1)) b1 b2 b3 b4 rfl
            hlt1 hlt2 hlt3 hlt4 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
          have hmk := matchK22Pairs_sum a c ⟨b1, hlt1⟩ ⟨b2, hlt2⟩ ⟨b3, hlt3⟩ ⟨b4, hlt4⟩
            (enumCommonPairs true a.val c.val) (by rw [hps]; exact hk22)
          have hFc : evalC4RedTask (a.val, 192 - (kc + 1), b1, b2, b3, b4) = F_red a c := by
            dsimp only [F_red]; rw [ite_pos hcond.2]; exact (hevt.trans hmk.symm).trans hps_sum
          rw [List.map_cons, List.sum_cons, ih ts' tsOut (by omega) h, hFc,
              hsp, Finset.sum_union hd, ite_pos hcond.1, Finset.sum_singleton]
          exact Nat.add_left_comm _ _ _
    · have hbf : (Nat.ble (Nat.add a.val 1) c.val && Nat.beq (C_redp a.val c.val) 1 && inCoverRedp a.val c.val && (!isFrac a.val c.val)) = false := by
        cases h' : (Nat.ble (Nat.add a.val 1) c.val && Nat.beq (C_redp a.val c.val) 1 && inCoverRedp a.val c.val && (!isFrac a.val c.val))
        · rfl
        · simp only [Bool.and_eq_true, Bool.not_eq_true', nat_ble_iff, nat_add_eq, nat_beq_iff] at h'
          exact absurd ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩ hcond
      dsimp only [c] at hbf
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      rw [ih ts tsOut (by omega) h, hsp, Finset.sum_union hd]
      by_cases hac : a < c
      · rw [ite_pos hac, Finset.sum_singleton]
        have hFc : F_red a c = 0 := by dsimp only [F_red]; exact ite_neg (fun hc => hcond ⟨hac, hc⟩)
        rw [hFc, zero_add]
      · rw [ite_neg hac, Finset.sum_empty, zero_add]

private lemma checkC4RedGoAN_spec (nC : ℕ) (hnC : nC = 192) :
    ∀ (ka : ℕ) (ts tsOut : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)), ka ≤ 192 →
    checkC4RedGoAN nC ka ts = some tsOut →
    (ts.map evalC4RedTask).sum = (tsOut.map evalC4RedTask).sum +
      ∑ a ∈ Finset.univ.filter (fun a : Fin 192 => 192 - ka ≤ a.val),
        ∑ c ∈ Finset.univ.filter (fun c => a < c), F_red a c := by
  intro ka
  induction ka with
  | zero =>
    intro ts tsOut _ h; simp only [checkC4RedGoAN] at h; injection h with h; subst h
    have he : Finset.univ.filter (fun a : Fin 192 => 192 - 0 ≤ a.val) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    simp [he]
  | succ ka ih =>
    intro ts tsOut hle h
    have h192 : Nat.sub 191 ka = 192 - (ka + 1) := by change 191 - ka = 192 - (ka + 1); omega
    have halt : 192 - (ka + 1) < 192 := by omega
    let a : Fin 192 := ⟨192 - (ka + 1), halt⟩
    simp only [checkC4RedGoAN, h192] at h
    cases hc : checkC4RedGoC a.val nC ts with
    | none => rw [hc] at h; simp at h
    | some ts' =>
      rw [hc] at h
      have h1 := checkC4RedGoC_spec a nC ts ts' (by omega) hc
      rw [hnC] at h1
      rw [filter_sub_self_and] at h1
      have h2 := ih ts' tsOut (by omega) h
      have hsp : Finset.univ.filter (fun x : Fin 192 => 192 - (ka + 1) ≤ x.val) =
          insert a (Finset.univ.filter fun x : Fin 192 => 192 - ka ≤ x.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, a]; omega
      rw [h1, h2, hsp, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]; omega)]
      have hadd3 : ∀ x y z : ℕ, (x + y) + z = x + (z + y) := fun _ _ _ => by ring
      exact hadd3 _ _ _

private lemma checkC4RedTasksMatchN_spec (nA nC : ℕ) (hnA : nA = 192) (hnC : nC = 192)
    (tasks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hchk : checkC4RedTasksMatchN nA nC tasks = true) :
    evalC4RedList tasks 0 =
      ∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c), F_red a c := by
  unfold checkC4RedTasksMatchN at hchk
  cases h : checkC4RedGoAN nC nA tasks with
  | none => rw [h] at hchk; simp at hchk
  | some rem =>
    rw [h] at hchk
    cases rem with
    | cons _ _ => simp at hchk
    | nil =>
      rw [evalC4RedList_spec, zero_add]
      have hf := checkC4RedGoAN_spec nC hnC nA tasks [] (by omega) h
      rw [hnA] at hf
      rw [filter_sub_self_univ] at hf
      have hnil : ([].map evalC4RedTask).sum = 0 := rfl
      rw [hnil, Nat.zero_add] at hf
      exact hf

theorem checkC4RedTasksMatch_spec (tasks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hchk : checkC4RedTasksMatch tasks = true) :
    evalC4RedList tasks 0 =
      ∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C_redp89a a c = 1 ∧ inCoverRedp a.val c.val = true ∧ isFrac a.val c.val = false then
          ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C_redp89a b1 b2 * c4PairSum a c b1 b2
        else 0 :=
  (checkC4RedTasksMatchN_spec 192 192 rfl rfl tasks hchk).trans (sum2_congr_generic _ _ fun _ _ => rfl)

private lemma sum_range_congr_lt (n : ℕ) (f g : ℕ → ℕ) (h : ∀ e, e < n → f e = g e) :
    (∑ e ∈ Finset.range n, f e) = ∑ e ∈ Finset.range n, g e :=
  Finset.sum_congr rfl fun e he => h e (Finset.mem_range.mp he)

private lemma list_range_map_sum_congr (n : ℕ) (evalE g : ℕ → ℕ)
    (h : ∀ e, e < n → evalE e = g e) :
    ((List.range n).map evalE).sum = ∑ e ∈ Finset.range n, g e :=
  (list_range_map_sum n evalE).trans (sum_range_congr_lt n evalE g h)

private lemma ite_true_add_eq (b x : ℕ) :
    (if (true : Bool) = true then 0 else b) + x = x := by
  simp

private lemma ite_false_add_eq (a b x : ℕ) :
    (if (false : Bool) = true then a else b) + x = b + x := by
  simp

private def G_red (a c : Fin 192) : ℕ :=
  if C_redp89a a c = 1 ∧ inCoverRedp a.val c.val = true ∧ isFrac a.val c.val = true then
    ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
      C_redp89a b1 b2 * c4PairSum a c b1 b2
  else 0

private lemma redp_eg_sum_spec :
    ((List.range 1248).map (fun e => (evalEGEdgeById e).2.2.2.2.2.2)).sum =
      ∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c), G_red a c := by
  refine (list_range_map_sum_congr 1248 (fun e => (evalEGEdgeById e).2.2.2.2.2.2) _ fun e he => ?_).trans
    (sum_edgeIds_eq_ordered_frac G_red (fun a c hf => by
      dsimp only [G_red]; exact ite_neg (fun h => Bool.false_ne_true (hf ▸ h.2.2))))
  have hee := edgeEnds_spec e he
  have h192 : (edgeEnds e).1 < 192 ∧ (edgeEnds e).2 < 192 := ⟨by omega, hee.2.1⟩
  have hev := (evalEGEdgeById_spec e he).2.2.2.2.2.2
  have hcr : C_redp89a ⟨(edgeEnds e).1, h192.1⟩ ⟨(edgeEnds e).2, h192.2⟩ = 1 := by
    simp [C_redp89a, C_redp, hee.2.2.1]
  dsimp only [G_red]
  rw [hev]
  simp only [h192, ↓reduceDIte, hcr, hee.2.2.1, true_and, and_true]

private lemma redp_split_generic {n : ℕ}
    (C : Fin n → Fin n → ℕ) (inCov isF : ℕ → ℕ → Bool)
    (P : Fin n → Fin n → Fin n → Fin n → ℕ) :
    (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
      if C a c = 1 ∧ inCov a.val c.val = true then
        ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), C b1 b2 * P a c b1 b2
      else 0) =
    (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
      if C a c = 1 ∧ inCov a.val c.val = true ∧ isF a.val c.val = true then
        ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), C b1 b2 * P a c b1 b2
      else 0) +
    (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
      if C a c = 1 ∧ inCov a.val c.val = true ∧ isF a.val c.val = false then
        ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), C b1 b2 * P a c b1 b2
      else 0) := by
  let term (a c : Fin n) : ℕ :=
    if C a c = 1 ∧ inCov a.val c.val = true then
      ∑ b1 : Fin n, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2), C b1 b2 * P a c b1 b2
    else 0
  have hsp := sum2_split_bool (Finset.univ : Finset (Fin n))
    (fun a => Finset.univ.filter (fun c => a < c)) (fun a c => isF a.val c.val) term
  refine hsp.trans (congrArg₂ (· + ·) ?_ ?_)
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    dsimp only [term]
    by_cases hf : isF a.val c.val = true
    · rw [ite_pos hf]
      by_cases hc : C a c = 1 ∧ inCov a.val c.val = true
      · rw [ite_pos hc, ite_pos ⟨hc.1, hc.2, hf⟩]
      · rw [ite_neg hc, ite_neg (fun h => hc ⟨h.1, h.2.1⟩)]
    · rw [ite_neg hf, ite_neg (fun h => hf h.2.2)]
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    dsimp only [term]
    by_cases hf : isF a.val c.val = false
    · rw [ite_pos hf]
      by_cases hc : C a c = 1 ∧ inCov a.val c.val = true
      · rw [ite_pos hc, ite_pos ⟨hc.1, hc.2, hf⟩]
      · rw [ite_neg hc, ite_neg (fun h => hc ⟨h.1, h.2.1⟩)]
    · rw [ite_neg hf, ite_neg (fun h => hf h.2.2)]

theorem subgraphSum_repC4_redp_eq (tasks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hchk : checkC4RedTasksMatch tasks = true) :
    subgraphSum w89a C_redp89a Fb89a repC4 =
      8 * (((List.range 1248).map (fun e => (evalEGEdgeById e).2.2.2.2.2.2)).sum + evalC4RedList tasks 0) := by
  have hdec := subgraphSum_repC4_eq_deg_add_eight_cover true
  have hct : C_of_bool true = C_redp89a := by funext a b; rfl
  have hict : inCov_of_bool true = inCoverRedp := by funext x y; rfl
  rw [← hct]
  refine hdec.trans ?_
  refine (ite_true_add_eq ((List.range 192).map evalDiagNodeById).sum _).trans (congrArg (8 * ·) ?_)
  have hterm :
      (∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C_of_bool true a c = 1 ∧ inCov_of_bool true a.val c.val = true then
          ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C_of_bool true b1 b2 * c4PairSum a c b1 b2
        else 0) =
      ∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C_redp89a a c = 1 ∧ inCoverRedp a.val c.val = true then
          ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C_redp89a b1 b2 * c4PairSum a c b1 b2
        else 0 :=
    sum2_congr_generic _ _ fun _ _ =>
      ite_congr (by rw [hct, hict]) (fun _ => sum2_congr_generic _ _ fun _ _ => by rw [hct]) (fun _ => rfl)
  have hsp := redp_split_generic C_redp89a inCoverRedp isFrac c4PairSum
  have heg :
      (∑ a : Fin 192, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        if C_redp89a a c = 1 ∧ inCoverRedp a.val c.val = true ∧ isFrac a.val c.val = true then
          ∑ b1 : Fin 192, ∑ b2 ∈ Finset.univ.filter (fun b2 => b1 < b2),
            C_redp89a b1 b2 * c4PairSum a c b1 b2
        else 0) =
      ((List.range 1248).map (fun e => (evalEGEdgeById e).2.2.2.2.2.2)).sum :=
    (sum2_congr_generic _ G_red fun _ _ => rfl).trans redp_eg_sum_spec.symm
  exact (hterm.trans hsp).trans (congrArg₂ (· + ·) heg (checkC4RedTasksMatch_spec tasks hchk).symm)

theorem subgraphSum_repC4_blue_eq (tasks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hchk : checkC4BlueTasksMatch tasks = true) :
    subgraphSum w89a C_blue89a Fb89a repC4 =
      ((List.range 192).map evalDiagNodeById).sum + 8 * evalC4BlueList tasks 0 := by
  have hdec := subgraphSum_repC4_eq_deg_add_eight_cover false
  have hcf : C_of_bool false = C_blue89a := by funext a b; rfl
  have hicf : inCov_of_bool false = inCoverBlue := by funext x y; rfl
  rw [← hcf]
  refine hdec.trans ?_
  refine (ite_false_add_eq 0 ((List.range 192).map evalDiagNodeById).sum _).trans ?_
  refine congrArg₂ (· + ·) rfl (congrArg (8 * ·) ?_)
  refine Eq.trans ?_ (checkC4BlueTasksMatch_spec tasks hchk).symm
  exact sum2_congr_generic _ _ fun _ _ =>
    ite_congr (by rw [hcf, hicf]) (fun _ => sum2_congr_generic _ _ fun _ _ => by rw [hcf]) (fun _ => rfl)


def k4MacroSum (a b c e : Fin 192) : ℕ :=
  ∑ s0 : Fin 40, ∑ s1 : Fin 40, ∑ s2 : Fin 40, ∑ s3 : Fin 40,
    w89a a s0 * w89a b s1 * w89a c s2 * w89a e s3 *
    Fb89a a b s0 s1 * Fb89a a c s0 s2 * Fb89a a e s0 s3 *
    Fb89a b c s1 s2 * Fb89a b e s1 s3 * Fb89a c e s2 s3

lemma k4MacroSum_eq_zero_of_not_frac (a b c e : Fin 192)
    (h : isFrac a.val b.val = false ∨ isFrac a.val c.val = false ∨ isFrac a.val e.val = false ∨
         isFrac b.val c.val = false ∨ isFrac b.val e.val = false ∨ isFrac c.val e.val = false) :
    k4MacroSum a b c e = 0 := by
  unfold k4MacroSum
  apply Finset.sum_eq_zero; intro s0 _; apply Finset.sum_eq_zero; intro s1 _
  apply Finset.sum_eq_zero; intro s2 _; apply Finset.sum_eq_zero; intro s3 _
  rcases h with h | h | h | h | h | h
  · rw [Fb89a_eq_zero_of_not_frac a b s0 s1 h]; ring
  · rw [Fb89a_eq_zero_of_not_frac a c s0 s2 h]; ring
  · rw [Fb89a_eq_zero_of_not_frac a e s0 s3 h]; ring
  · rw [Fb89a_eq_zero_of_not_frac b c s1 s2 h]; ring
  · rw [Fb89a_eq_zero_of_not_frac b e s1 s3 h]; ring
  · rw [Fb89a_eq_zero_of_not_frac c e s2 s3 h]; ring

lemma evalK4Task_spec (a b c e : Fin 192) (hab : a < b) (hbc : b < c) (hce : c < e)
    (hfab : isFrac a.val b.val = true) (hfac : isFrac a.val c.val = true) (hfae : isFrac a.val e.val = true)
    (hfbc : isFrac b.val c.val = true) (hfbe : isFrac b.val e.val = true) (hfce : isFrac c.val e.val = true)
    (hmem_ce : edgeId c.val e.val ∈ allCeEdges)
    (hmem_bc : edgeId b.val c.val ∈ allSpwEdges)
    (hmem_be : edgeId b.val e.val ∈ allSpwEdges) :
    evalK4Task (a.val, b.val, c.val, e.val) = k4MacroSum a b c e := by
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
  have hfc := all_fce_certified (edgeId c.val e.val) hmem_ce
  have hfce96 := checkFce96_spec (spBlock (edgeId c.val e.val)) (fce96 (edgeId c.val e.val))
    (fun s hs => sce.2.2.2.2.2.2.2.1 s (by omega)) hfc.2
  have hwc := all_spw_certified (edgeId b.val c.val) hmem_bc; rw [ebc.2] at hwc
  have hwe := all_spw_certified (edgeId b.val e.val) hmem_be; rw [ebe.2] at hwe
  have hspbc := checkSpWMat_spec (W_q c.val) (W_q_spec c.val c.isLt).1 (spBlock (edgeId b.val c.val))
    (spW (edgeId b.val c.val)) (fun s hs => sbc.2.2.2.2.2.2.2.1 s (by omega)) hwc.2
  have hspbe := checkSpWMat_spec (W_q e.val) (W_q_spec e.val e.isLt).1 (spBlock (edgeId b.val e.val))
    (spW (edgeId b.val e.val)) (fun s hs => sbe.2.2.2.2.2.2.2.1 s (by omega)) hwe.2
  let Fce (u v : ℕ) := spLookup ((spBlock (edgeId c.val e.val))[u]!) v
  unfold evalK4Task
  dsimp only
  rw [evalMacroK4Pre_spec (W_q a.val) (W_q b.val)
      (spBlock (edgeId a.val b.val)) (spBlock (edgeId a.val c.val)) (spBlock (edgeId a.val e.val))
      (spW (edgeId b.val c.val)) (spW (edgeId b.val e.val)) (fce96 (edgeId c.val e.val)) Fce
      (W_q_spec a.val a.isLt).1 (W_q_spec b.val b.isLt).1
      sab.1 sac.1 sae.1 (by omega) (by omega) (by omega)
      sab.2.2.2.2.2.2.2.1 sac.2.2.2.2.2.2.2.1 sae.2.2.2.2.2.2.2.1
      (fun t ht => (hspbc.2 t (by omega)).1) (fun t ht => (hspbe.2 t (by omega)).1)
      (fun t ht v hv => by
        rw [(hspbe.2 t (by omega)).2 v hv]
        exact Nat.mul_le_mul ((W_q_spec e.val e.isLt).2.2 v hv) (sbe.2.2.2.2.2.2.2.2.1 t ht v))
      (fun u hu v _ => sce.2.2.2.2.2.2.2.2.1 u hu v)
      (fun u hu => hfce96.2 u (by omega))]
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
  simp only [hf1, hf2, hf3, hf4, hf5, hf6, w89a, Fce]; ring

private lemma evalK4Task_spec_nat (a b : Fin 192) (c e : ℕ)
    (hc : c < 192) (he : e < 192)
    (hab : a < b) (hbc : b < ⟨c, hc⟩) (hce : (⟨c, hc⟩ : Fin 192) < ⟨e, he⟩)
    (hfab : isFrac a.val b.val = true) (hfac : isFrac a.val c = true) (hfae : isFrac a.val e = true)
    (hfbc : isFrac b.val c = true) (hfbe : isFrac b.val e = true) (hfce : isFrac c e = true)
    (hmem_ce : edgeId c e ∈ allCeEdges)
    (hmem_bc : edgeId b.val c ∈ allSpwEdges)
    (hmem_be : edgeId b.val e ∈ allSpwEdges) :
    evalK4Task (a.val, b.val, c, e) = k4MacroSum a b ⟨c, hc⟩ ⟨e, he⟩ := by
  have harg : (a.val, b.val, c, e) =
      (a.val, b.val, (⟨c, hc⟩ : Fin 192).val, (⟨e, he⟩ : Fin 192).val) := rfl
  exact (congrArg evalK4Task harg).trans
    (evalK4Task_spec a b ⟨c, hc⟩ ⟨e, he⟩ hab hbc hce hfab hfac hfae hfbc hfbe hfce hmem_ce hmem_bc hmem_be)

lemma evalK4List_spec :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      evalK4List ts acc = acc + (ts.map evalK4Task).sum
  | [], acc => by simp [evalK4List]
  | t :: ts, acc => by
    simp only [evalK4List, nat_add_eq, List.map_cons, List.sum_cons]
    rw [evalK4List_spec ts]; ring

def enumMacroK4GoC (a b : Nat) : List Nat → List (Nat × Nat × Nat × Nat)
  | [] => []
  | c :: cs => (cs.filter (fun e => isFrac c e)).map (fun e => (a, b, c, e)) ++ enumMacroK4GoC a b cs

def enumMacroK4GoB (a : Nat) : List Nat → List (Nat × Nat × Nat × Nat)
  | [] => []
  | b :: bs => enumMacroK4GoC a b (bs.filter (fun c => isFrac b c)) ++ enumMacroK4GoB a bs

def enumMacroK4GoA : Nat → List (Nat × Nat × Nat × Nat)
  | 0 => []
  | ka + 1 =>
    let a := Nat.sub 191 ka
    enumMacroK4GoB a ((nb_list a).filter (fun b => Nat.ble (Nat.add a 1) b)) ++ enumMacroK4GoA ka

def enumMacroK4 : List (Nat × Nat × Nat × Nat) :=
  enumMacroK4GoA 192

def checkK4AuxCovered (tasks : List (Nat × Nat × Nat × Nat)) : Bool :=
  tasks.all fun t =>
    match t with
    | (_, b, c, e) =>
      (allCeEdges.contains (edgeId c e)) &&
      (allSpwEdges.contains (edgeId b c)) &&
      (allSpwEdges.contains (edgeId b e))

theorem subgraphSum_repK4_eq_24_mul_evalK4 (C : Fin 192 → Fin 192 → ℕ)
    (tasks : List (ℕ × ℕ × ℕ × ℕ))
    (heq : tasks = enumMacroK4) (hcov : checkK4AuxCovered tasks = true) :
    subgraphSum w89a C Fb89a repK4 = 24 * evalK4List tasks 0 := by
  have hsym01 : ∀ a b c e, k4MacroSum a b c e = k4MacroSum b a c e := fun a b c e => by
    unfold k4MacroSum; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s1 _; apply Finset.sum_congr rfl; intro s0 _
    apply Finset.sum_congr rfl; intro s2 _; apply Finset.sum_congr rfl; intro s3 _
    rw [Fb89a_symm a b s0 s1]; ring
  have hsym12 : ∀ a b c e, k4MacroSum a b c e = k4MacroSum a c b e := fun a b c e => by
    unfold k4MacroSum; apply Finset.sum_congr rfl; intro s0 _; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s2 _; apply Finset.sum_congr rfl; intro s1 _
    apply Finset.sum_congr rfl; intro s3 _; rw [Fb89a_symm b c s1 s2]; ring
  have hsym23 : ∀ a b c e, k4MacroSum a b c e = k4MacroSum a b e c := fun a b c e => by
    unfold k4MacroSum; apply Finset.sum_congr rfl; intro s0 _; apply Finset.sum_congr rfl; intro s1 _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s3 _; apply Finset.sum_congr rfl; intro s2 _
    rw [Fb89a_symm c e s2 s3]; ring
  have hirr : ∀ a c e, k4MacroSum a a c e = 0 := fun a c e => by
    have hf := ((macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl).1
    have hz : ∀ s0 s1 : Fin 40, Fb89a a a s0 s1 = 0 := fun s0 s1 => Fb89a_eq_zero_of_not_frac a a s0 s1 hf
    simp only [k4MacroSum, hz, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [subgraphSum_repK4]
  change ∑ u : Fin 4 → Fin 192, k4MacroSum (u 0) (u 1) (u 2) (u 3) = _
  rw [sum_fin4_irrefl_symm k4MacroSum hsym01 hsym12 hsym23 hirr, evalK4List_spec, zero_add]
  apply congrArg (24 * ·)
  have hmem_cov : ∀ t ∈ enumMacroK4,
      edgeId t.2.2.1 t.2.2.2 ∈ allCeEdges ∧ edgeId t.2.1 t.2.2.1 ∈ allSpwEdges ∧ edgeId t.2.1 t.2.2.2 ∈ allSpwEdges := by
    intro t ht
    rw [← heq] at ht
    have h1 := List.all_eq_true.mp hcov t ht
    rcases t with ⟨a, b, c, e⟩
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hgoC : ∀ (a b : Fin 192) (hab : a < b) (hfab : isFrac a.val b.val = true)
      (nbsAB : List ℕ), nbsAB.Pairwise (· < ·) → (∀ x ∈ nbsAB, x < 192) →
      (∀ x : Fin 192, x.val ∈ nbsAB ↔ b < x ∧ isFrac a.val x.val = true ∧ isFrac b.val x.val = true) →
      (∀ t ∈ enumMacroK4GoC a.val b.val nbsAB,
          edgeId t.2.2.1 t.2.2.2 ∈ allCeEdges ∧ edgeId t.2.1 t.2.2.1 ∈ allSpwEdges ∧ edgeId t.2.1 t.2.2.2 ∈ allSpwEdges) →
      ((enumMacroK4GoC a.val b.val nbsAB).map evalK4Task).sum =
      ∑ c ∈ Finset.univ.filter (fun c => b < c), ∑ e ∈ Finset.univ.filter (fun e => c < e), k4MacroSum a b c e := by
    intro a b hab hfab nbsAB
    have hgen : ∀ (xs : List ℕ), xs.Pairwise (· < ·) → (∀ x ∈ xs, x < 192) →
        ∀ (P : Fin 192 → Prop) [DecidablePred P],
          (∀ x : Fin 192, x.val ∈ xs ↔ P x) →
          (∀ x : Fin 192, P x → b < x ∧ isFrac a.val x.val = true ∧ isFrac b.val x.val = true) →
          (∀ t ∈ enumMacroK4GoC a.val b.val xs,
              edgeId t.2.2.1 t.2.2.2 ∈ allCeEdges ∧ edgeId t.2.1 t.2.2.1 ∈ allSpwEdges ∧ edgeId t.2.1 t.2.2.2 ∈ allSpwEdges) →
          ((enumMacroK4GoC a.val b.val xs).map evalK4Task).sum =
          ∑ c ∈ Finset.univ.filter P, ∑ e ∈ Finset.univ.filter (fun e => P e ∧ c < e), k4MacroSum a b c e := by
      intro xs
      induction xs with
      | nil =>
        intro _ _ P _ hmem _ _
        have hempty : Finset.univ.filter P = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact absurd ((hmem x).mpr h) (by simp)
        simp [enumMacroK4GoC, hempty]
      | cons c cs ih =>
        intro hpw hxs P _ hmem hPsub hmc
        have hc : c < 192 := hxs c (by simp)
        have hPc : P ⟨c, hc⟩ := (hmem ⟨c, hc⟩).mp (by simp)
        have hcb : b < ⟨c, hc⟩ ∧ isFrac a.val c = true ∧ isFrac b.val c = true := hPsub ⟨c, hc⟩ hPc
        rw [List.pairwise_cons] at hpw
        have hP_cs : ∀ x : Fin 192, x.val ∈ cs ↔ (P x ∧ ⟨c, hc⟩ < x) := by
          intro x; constructor
          · intro hx; exact ⟨(hmem x).mp (by simp [hx]), hpw.1 x.val hx⟩
          · rintro ⟨hpx, hlt⟩
            rcases List.mem_cons.mp ((hmem x).mpr hpx) with heq | hr
            · exact absurd heq (Nat.ne_of_gt hlt)
            · exact hr
        have hP_es : ∀ x : Fin 192, x.val ∈ cs.filter (fun e => isFrac c e) ↔
            ((P x ∧ ⟨c, hc⟩ < x) ∧ isFrac c x.val = true) := fun x => by
          rw [List.mem_filter, hP_cs x]
        have hes_sum : (((cs.filter (fun e => isFrac c e)).map (fun e => (a.val, b.val, c, e))).map evalK4Task).sum =
            ∑ e ∈ Finset.univ.filter (fun e => P e ∧ ⟨c, hc⟩ < e), k4MacroSum a b ⟨c, hc⟩ e := by
          have hmap : (((cs.filter (fun e => isFrac c e)).map (fun e => (a.val, b.val, c, e))).map evalK4Task) =
              ((cs.filter (fun e => isFrac c e)).map (fun e => if he : e < 192 then k4MacroSum a b ⟨c, hc⟩ ⟨e, he⟩ else 0)) := by
            rw [List.map_map]; apply List.map_congr_left; intro e he
            have he192 : e < 192 := hxs e (by simp [(List.mem_filter.mp he).1])
            have hpe := (hP_es ⟨e, he192⟩).mp he
            have hbe := hPsub ⟨e, he192⟩ hpe.1.1
            have hcov_t := hmc (a.val, b.val, c, e) (by
              simp only [enumMacroK4GoC]; exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
            simp only [he192, dite_true]
            exact evalK4Task_spec_nat a b c e hc he192 hab hcb.1 hpe.1.2 hfab hcb.2.1 hbe.2.1
              hcb.2.2 hbe.2.2 hpe.2 hcov_t.1 hcov_t.2.1 hcov_t.2.2
          rw [hmap, list_sum_fin192_of_pairwise (hpw.2.filter _)
              (fun e he => hxs e (by simp [(List.mem_filter.mp he).1]))
              (fun e => (P e ∧ ⟨c, hc⟩ < e) ∧ isFrac c e.val = true) hP_es (k4MacroSum a b ⟨c, hc⟩),
              Finset.sum_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro e _
          by_cases hp : P e ∧ ⟨c, hc⟩ < e
          · cases hfc : isFrac c e.val
            · rw [ite_neg (fun h => Bool.false_ne_true h.2), ite_pos hp,
                  k4MacroSum_eq_zero_of_not_frac a b ⟨c, hc⟩ e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfc)))))]
            · rw [ite_pos ⟨hp, rfl⟩, ite_pos hp]
          · rw [ite_neg (fun h => hp h.1), ite_neg hp]
        have hih := ih hpw.2 (fun x hx => hxs x (by simp [hx])) (fun x => P x ∧ ⟨c, hc⟩ < x)
          hP_cs (fun x hx => hPsub x hx.1) (fun t ht => hmc t (by simp only [enumMacroK4GoC]; exact List.mem_append_right _ ht))
        have hsp : Finset.univ.filter P = insert ⟨c, hc⟩ (Finset.univ.filter fun x => P x ∧ ⟨c, hc⟩ < x) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hpx
            rcases List.mem_cons.mp ((hmem x).mpr hpx) with heq | hr
            · left; exact Fin.ext heq
            · right; exact ⟨hpx, hpw.1 x.val hr⟩
          · rintro (rfl | ⟨hpx, _⟩)
            · exact hPc
            · exact hpx
        simp only [enumMacroK4GoC]
        rw [List.map_append, List.sum_append, hes_sum, hih, hsp, Finset.sum_insert (by simp)]
        refine congrArg₂ (· + ·) rfl ?_; apply Finset.sum_congr rfl; intro x hx
        have hxlt : ⟨c, hc⟩ < x := (Finset.mem_filter.mp hx).2.2
        apply Finset.sum_congr
        · ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hpe, _⟩, hlt⟩; exact ⟨hpe, hlt⟩
          · rintro ⟨hpe, hlt⟩; exact ⟨⟨hpe, lt_trans hxlt hlt⟩, hlt⟩
        · intro _ _; rfl
    intro hpw hxs hmem hmc
    rw [hgen nbsAB hpw hxs (fun x => b < x ∧ isFrac a.val x.val = true ∧ isFrac b.val x.val = true) hmem (fun _ h => h) hmc]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro c _
    by_cases hbc : b < c
    · by_cases hfc : isFrac a.val c.val = true ∧ isFrac b.val c.val = true
      · rw [ite_pos ⟨hbc, hfc⟩, ite_pos hbc, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro e _
        by_cases hce : c < e
        · rw [ite_pos hce]
          have hbe : b < e := lt_trans hbc hce
          by_cases hfe : isFrac a.val e.val = true ∧ isFrac b.val e.val = true
          · rw [ite_pos ⟨⟨hbe, hfe⟩, hce⟩]
          · rw [ite_neg (fun h => hfe h.1.2)]; symm
            by_cases h1 : isFrac a.val e.val = true
            · exact k4MacroSum_eq_zero_of_not_frac a b c e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr (fun h => hfe ⟨h1, h⟩)))))))
            · exact k4MacroSum_eq_zero_of_not_frac a b c e (Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr h1))))
        · rw [ite_neg hce, ite_neg (fun h => hce h.2)]
      · rw [ite_neg (fun h => hfc h.2), ite_pos hbc]; symm
        apply Finset.sum_eq_zero; intro e _
        by_cases h1 : isFrac a.val c.val = true
        · exact k4MacroSum_eq_zero_of_not_frac a b c e (Or.inr (Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr (fun h => hfc ⟨h1, h⟩))))))
        · exact k4MacroSum_eq_zero_of_not_frac a b c e (Or.inr (Or.inl (Bool.eq_false_iff.mpr h1)))
    · rw [ite_neg (fun h => hbc h.1), ite_neg hbc]
  have hgoB : ∀ (a : Fin 192) (xs : List ℕ), xs.Pairwise (· < ·) → (∀ x ∈ xs, x < 192) →
      ∀ (P : Fin 192 → Prop) [DecidablePred P],
        (∀ x : Fin 192, x.val ∈ xs ↔ P x) →
        (∀ x : Fin 192, P x ↔ a < x ∧ isFrac a.val x.val = true) →
        (∀ t ∈ enumMacroK4GoB a.val xs,
            edgeId t.2.2.1 t.2.2.2 ∈ allCeEdges ∧ edgeId t.2.1 t.2.2.1 ∈ allSpwEdges ∧ edgeId t.2.1 t.2.2.2 ∈ allSpwEdges) →
        ((enumMacroK4GoB a.val xs).map evalK4Task).sum =
        ∑ b ∈ Finset.univ.filter (fun b => a < b),
          ∑ c ∈ Finset.univ.filter (fun c => b < c), ∑ e ∈ Finset.univ.filter (fun e => c < e), k4MacroSum a b c e := by
    intro a xs
    have hgen : ∀ (ys : List ℕ), ys.Pairwise (· < ·) → (∀ x ∈ ys, x < 192) →
        ∀ (Q : Fin 192 → Prop) [DecidablePred Q],
          (∀ x : Fin 192, x.val ∈ ys ↔ Q x) →
          (∀ x : Fin 192, Q x → a < x ∧ isFrac a.val x.val = true) →
          (∀ x y : Fin 192, Q x → x < y → isFrac a.val y.val = true → Q y) →
          (∀ t ∈ enumMacroK4GoB a.val ys,
              edgeId t.2.2.1 t.2.2.2 ∈ allCeEdges ∧ edgeId t.2.1 t.2.2.1 ∈ allSpwEdges ∧ edgeId t.2.1 t.2.2.2 ∈ allSpwEdges) →
          ((enumMacroK4GoB a.val ys).map evalK4Task).sum =
          ∑ b ∈ Finset.univ.filter Q,
            ∑ c ∈ Finset.univ.filter (fun c => b < c), ∑ e ∈ Finset.univ.filter (fun e => c < e), k4MacroSum a b c e := by
      intro ys
      induction ys with
      | nil =>
        intro _ _ Q _ hmem _ _ _
        have he : Finset.univ.filter Q = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact absurd ((hmem x).mpr h) (by simp)
        simp [enumMacroK4GoB, he]
      | cons b bs ih =>
        intro hpw hys Q _ hmem hQsub hQup hmc
        have hb : b < 192 := hys b (by simp)
        have hQb : Q ⟨b, hb⟩ := (hmem ⟨b, hb⟩).mp (by simp)
        have hab := hQsub ⟨b, hb⟩ hQb
        rw [List.pairwise_cons] at hpw
        have hQ_bs : ∀ x : Fin 192, x.val ∈ bs ↔ (Q x ∧ ⟨b, hb⟩ < x) := by
          intro x; constructor
          · intro hx; exact ⟨(hmem x).mp (by simp [hx]), hpw.1 x.val hx⟩
          · rintro ⟨hqx, hlt⟩
            rcases List.mem_cons.mp ((hmem x).mpr hqx) with heq | hr
            · exact absurd heq (Nat.ne_of_gt hlt)
            · exact hr
        have hnbsAB : ∀ x : Fin 192, x.val ∈ bs.filter (fun c => isFrac b c) ↔
            (⟨b, hb⟩ < x ∧ isFrac a.val x.val = true ∧ isFrac b x.val = true) := by
          intro x; rw [List.mem_filter, hQ_bs x]; constructor
          · rintro ⟨⟨hqx, hlt⟩, hfb⟩; exact ⟨hlt, (hQsub x hqx).2, hfb⟩
          · rintro ⟨hlt, hfa, hfb⟩; exact ⟨⟨hQup ⟨b, hb⟩ x hQb hlt hfa, hlt⟩, hfb⟩
        have hc_sum := hgoC a ⟨b, hb⟩ hab.1 hab.2 (bs.filter (fun c => isFrac b c))
          (hpw.2.filter _) (fun x hx => hys x (by simp [(List.mem_filter.mp hx).1])) hnbsAB
          (fun t ht => hmc t (by simp only [enumMacroK4GoB]; exact List.mem_append_left _ ht))
        have hih := ih hpw.2 (fun x hx => hys x (by simp [hx])) (fun x => Q x ∧ ⟨b, hb⟩ < x)
          hQ_bs (fun x hx => hQsub x hx.1) (fun x y hx hxy hfa => ⟨hQup x y hx.1 hxy hfa, lt_trans hx.2 hxy⟩)
          (fun t ht => hmc t (by simp only [enumMacroK4GoB]; exact List.mem_append_right _ ht))
        have hsp : Finset.univ.filter Q = insert ⟨b, hb⟩ (Finset.univ.filter fun x => Q x ∧ ⟨b, hb⟩ < x) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hqx
            rcases List.mem_cons.mp ((hmem x).mpr hqx) with heq | hr
            · left; exact Fin.ext heq
            · right; exact ⟨hqx, hpw.1 x.val hr⟩
          · rintro (rfl | ⟨hqx, _⟩)
            · exact hQb
            · exact hqx
        simp only [enumMacroK4GoB]
        rw [List.map_append, List.sum_append, hc_sum, hih, hsp, Finset.sum_insert (by simp)]
    intro hpw hxs P _ hmem hPiff hmc
    rw [hgen xs hpw hxs P hmem (fun x hx => (hPiff x).mp hx)
        (fun x y hx hxy hfa => (hPiff y).mpr ⟨lt_trans ((hPiff x).mp hx).1 hxy, hfa⟩) hmc,
        Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro b _
    by_cases hab : a < b
    · by_cases hfab : isFrac a.val b.val = true
      · rw [ite_pos ((hPiff b).mpr ⟨hab, hfab⟩), ite_pos hab]
      · rw [ite_neg (fun h => hfab ((hPiff b).mp h).2), ite_pos hab]; symm
        apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro e _
        exact k4MacroSum_eq_zero_of_not_frac a b c e (Or.inl (Bool.eq_false_iff.mpr hfab))
    · rw [ite_neg (fun h => hab ((hPiff b).mp h).1), ite_neg hab]
  have hgoA : ∀ ka ≤ 192,
      (∀ t ∈ enumMacroK4GoA ka,
          edgeId t.2.2.1 t.2.2.2 ∈ allCeEdges ∧ edgeId t.2.1 t.2.2.1 ∈ allSpwEdges ∧ edgeId t.2.1 t.2.2.2 ∈ allSpwEdges) →
      ((enumMacroK4GoA ka).map evalK4Task).sum =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 192 => 192 - ka ≤ a.val),
        ∑ b ∈ Finset.univ.filter (fun b => a < b),
          ∑ c ∈ Finset.univ.filter (fun c => b < c), ∑ e ∈ Finset.univ.filter (fun e => c < e), k4MacroSum a b c e := by
    intro ka
    induction ka with
    | zero =>
      intro _ _
      have he : Finset.univ.filter (fun a : Fin 192 => 192 - 0 ≤ a.val) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
      simp [enumMacroK4GoA, he]
    | succ ka ih =>
      intro hle hmc
      have h192 : Nat.sub 191 ka = 192 - (ka + 1) := by change 191 - ka = 192 - (ka + 1); omega
      have ha : 192 - (ka + 1) < 192 := by omega
      let a : Fin 192 := ⟨192 - (ka + 1), ha⟩
      have hnb := nb_list_spec a.val a.isLt
      have hnbsA_mem : ∀ x : Fin 192, x.val ∈ (nb_list a.val).filter (fun b => Nat.ble (Nat.add a.val 1) b) ↔
          (a < x ∧ isFrac a.val x.val = true) := fun x => by
        rw [List.mem_filter, hnb.2.2 x.val x.isLt, nat_ble_iff, nat_add_eq]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      have hb_sum := hgoB a ((nb_list a.val).filter (fun b => Nat.ble (Nat.add a.val 1) b))
        (hnb.1.filter _) (fun x hx => hnb.2.1 x (List.mem_filter.mp hx).1)
        (fun x => a < x ∧ isFrac a.val x.val = true) hnbsA_mem (fun _ => Iff.rfl)
        (fun t ht => hmc t (by simp only [enumMacroK4GoA, h192]; exact List.mem_append_left _ ht))
      have hih := ih (by omega) (fun t ht => hmc t (by simp only [enumMacroK4GoA, h192]; exact List.mem_append_right _ ht))
      have hsp : Finset.univ.filter (fun x : Fin 192 => 192 - (ka + 1) ≤ x.val) =
          insert a (Finset.univ.filter fun x : Fin 192 => 192 - ka ≤ x.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, a]; omega
      simp only [enumMacroK4GoA, h192]
      rw [List.map_append, List.sum_append, hb_sum, hih, hsp,
          Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]; omega)]
  rw [heq]
  have hf := hgoA 192 le_rfl hmem_cov
  unfold enumMacroK4
  rw [filter_sub_self_univ] at hf
  exact hf.symm

end RamseyK4Certs
