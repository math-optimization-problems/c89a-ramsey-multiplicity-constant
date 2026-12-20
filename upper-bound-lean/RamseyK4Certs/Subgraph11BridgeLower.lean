module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RamseyK4Certs.WitnessDirSpec
public import RamseyK4Certs.Eval.P4Common


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators
open RamseyK4Certs.WitnessData
open RamseyK4Certs.Eval.LowerMacro
open RamseyK4Certs.Eval.P4Common


def C_of_bool (useRed : Bool) (a b : Fin 192) : ℕ :=
  if useRed then C_redp89a a b else C_blue89a a b

lemma C_of_bool_symm (useRed : Bool) (a b : Fin 192) :
    C_of_bool useRed a b = C_of_bool useRed b a := by
  unfold C_of_bool
  cases useRed
  · exact C_blue_symm a.val b.val a.isLt b.isLt
  · exact C_redp_symm a.val b.val a.isLt b.isLt

lemma C_of_bool_le_one (useRed : Bool) (a b : Fin 192) :
    C_of_bool useRed a b ≤ 1 := by
  unfold C_of_bool C_redp89a C_blue89a
  cases useRed
  · exact C_blue_le_one a.val b.val
  · exact C_redp_le_one a.val b.val

lemma C_of_bool_eq_ite (useRed : Bool) (a b : Fin 192) :
    C_of_bool useRed a b = if C_of_bool useRed a b = 1 then 1 else 0 := by
  have h := C_of_bool_le_one useRed a b
  split_ifs with h1 <;> omega

lemma mask4C_spec (useRed : Bool) (a b : ℕ) (ha : a < 192) (hb : b < 192) :
    getBit4 (mask4C useRed a).1 (mask4C useRed a).2.1 (mask4C useRed a).2.2.1 (mask4C useRed a).2.2.2 b =
      C_of_bool useRed ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hm := mask4_spec a b ha hb
  cases useRed
  · exact hm.1
  · exact hm.2

lemma macroWt_w89a (a : Fin 192) : macroWt w89a a = W_macro a.val := by
  unfold macroWt w89a
  rw [Fin.sum_univ_eq_sum_range (fun s => (W_q a.val)[s]!) 40]
  exact (W_q_spec a.val a.isLt).2.1.symm

lemma vecMul_spec :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (vecMul xs ys).length = xs.length ∧
      ∀ i < xs.length, (vecMul xs ys)[i]! = xs[i]! * ys[i]!
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, y :: ys, hlen => by
    have ih := vecMul_spec xs ys (by simpa using hlen)
    refine ⟨by simp [vecMul, ih.1], fun i hi => ?_⟩
    cases i with
    | zero => simp [vecMul]
    | succ i' =>
      simp only [List.length_cons] at hi
      simpa [vecMul] using ih.2 i' (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, hlen | _ :: _, [], hlen => by simp at hlen

lemma list_sum_fin192_of_pairwise {xs : List ℕ} (hpw : xs.Pairwise (· < ·))
    (hbnd : ∀ x ∈ xs, x < 192) (P : Fin 192 → Prop) [DecidablePred P]
    (hmem : ∀ x : Fin 192, x.val ∈ xs ↔ P x) (f : Fin 192 → ℕ) :
    (xs.map (fun x => if hx : x < 192 then f ⟨x, hx⟩ else 0)).sum =
      ∑ x ∈ Finset.univ.filter P, f x := by
  have hnd : xs.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hto : (xs.map (fun x => if hx : x < 192 then f ⟨x, hx⟩ else 0)).sum =
      ∑ x ∈ xs.toFinset, (if hx : x < 192 then f ⟨x, hx⟩ else 0) := by
    clear hpw hbnd hmem
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
  rw [hto]
  symm
  refine Finset.sum_bij (fun (x : Fin 192) _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    exact List.mem_toFinset.mpr ((hmem x).mpr (Finset.mem_filter.mp hx).2)
  · intro x _ y _ hxy; exact Fin.ext hxy
  · intro y hy
    have hyl : y ∈ xs := List.mem_toFinset.mp hy
    have hy192 : y < 192 := hbnd y hyl
    exact ⟨⟨y, hy192⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem ⟨y, hy192⟩).mp hyl⟩, rfl⟩
  · intro x _
    simp [x.isLt]

lemma sum_nb_list_eq_univ (a : Fin 192) (f : Fin 192 → ℕ)
    (hzero : ∀ b : Fin 192, isFrac a.val b.val = false → f b = 0) :
    ((nb_list a.val).map (fun x => if hx : x < 192 then f ⟨x, hx⟩ else 0)).sum =
      ∑ b : Fin 192, f b := by
  have hnb := nb_list_spec a.val a.isLt
  rw [list_sum_fin192_of_pairwise hnb.1 hnb.2.1 (fun b => isFrac a.val b.val = true)
      (fun b => hnb.2.2 b.val b.isLt) f]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro b _
  cases hf : isFrac a.val b.val
  · simp [hzero b hf]
  · simp

lemma nat_beq_false_of_ne {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := by
  cases h' : Nat.beq x y with
  | false => rfl
  | true => exact absurd ((nat_beq_iff x y).mp h') h

private lemma sum_range_bij_prod {n m : ℕ} (U : Finset (Fin n)) (P : Fin n → Fin n → Prop)
    [∀ a, DecidablePred (P a)]
    (f : Fin n → Fin n → ℕ) (g : ℕ → ℕ)
    (idx : ∀ e, e < m → Fin n × Fin n)
    (hi : ∀ e (he : e < m), (idx e he).1 ∈ U ∧ (idx e he).2 ∈ U ∧ P (idx e he).1 (idx e he).2)
    (hinj : ∀ e1 he1 e2 he2, idx e1 he1 = idx e2 he2 → e1 = e2)
    (hsurj : ∀ a ∈ U, ∀ b ∈ U, P a b → ∃ e, ∃ he : e < m, idx e he = (a, b))
    (hval : ∀ e (he : e < m), g e = f (idx e he).1 (idx e he).2) :
    ∑ e ∈ Finset.range m, g e = ∑ a ∈ U, ∑ b ∈ U.filter (P a), f a b := by
  let S : Finset (Fin n × Fin n) := (U ×ˢ U).filter (fun p => P p.1 p.2)
  have hrhs : ∑ a ∈ U, ∑ b ∈ U.filter (P a), f a b = ∑ p ∈ S, f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_filter]
  rw [hrhs]
  refine Finset.sum_bij (fun e he => idx e (Finset.mem_range.mp he)) ?_ ?_ ?_ ?_
  · intro e he
    have h := hi e (Finset.mem_range.mp he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
  · intro e1 he1 e2 he2 heq
    exact hinj e1 (Finset.mem_range.mp he1) e2 (Finset.mem_range.mp he2) heq
  · intro ⟨a, b⟩ hab
    rcases Finset.mem_filter.mp hab with ⟨hprod, hP⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
    rcases hsurj a ha b hb hP with ⟨e, he, heq⟩
    exact ⟨e, Finset.mem_range.mpr he, heq⟩
  · intro e he
    exact hval e (Finset.mem_range.mp he)

lemma sum_edgeIds_eq_ordered_frac (f : Fin 192 → Fin 192 → ℕ)
    (hzero : ∀ a b : Fin 192, isFrac a.val b.val = false → f a b = 0) :
    ∑ e ∈ Finset.range 1248,
      (let p := edgeEnds e
       if h : p.1 < 192 ∧ p.2 < 192 then f ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0) =
    ∑ a : Fin 192, ∑ b ∈ Finset.univ.filter (fun b => a < b), f a b := by
  have hmain := sum_range_bij_prod (U := (Finset.univ : Finset (Fin 192)))
    (P := fun a b => a < b ∧ isFrac a.val b.val = true)
    (f := f)
    (g := fun e => let p := edgeEnds e; if h : p.1 < 192 ∧ p.2 < 192 then f ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)
    (idx := fun e he =>
      (⟨(edgeEnds e).1, Nat.lt_trans (edgeEnds_spec e he).1 (edgeEnds_spec e he).2.1⟩,
       ⟨(edgeEnds e).2, (edgeEnds_spec e he).2.1⟩))
    (hi := fun e he => by
      have hee := edgeEnds_spec e he
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, hee.1, hee.2.2.1⟩)
    (hinj := fun e1 he1 e2 he2 heq => by
      have h1 := edgeEnds_spec e1 he1
      have h2 := edgeEnds_spec e2 he2
      have hp1 : (edgeEnds e1).1 = (edgeEnds e2).1 := congrArg (fun p => p.1.val) heq
      have hp2 : (edgeEnds e1).2 = (edgeEnds e2).2 := congrArg (fun p => p.2.val) heq
      rw [← h1.2.2.2.1, ← h2.2.2.2.1, hp1, hp2])
    (hsurj := fun a _ b _ hP => by
      have hm := (macro_graph_props a.val b.val a.isLt b.isLt).2.2.2.2 hP.1 hP.2
      refine ⟨edgeId a.val b.val, hm.1, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> simp only [hm.2])
    (hval := fun e he => by
      have hee := edgeEnds_spec e he
      have h192 : (edgeEnds e).1 < 192 ∧ (edgeEnds e).2 < 192 := ⟨Nat.lt_trans hee.1 hee.2.1, hee.2.1⟩
      simp only [h192, and_self, dite_true])
  rw [hmain]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro b _
  by_cases hlt : a < b
  · cases hf : isFrac a.val b.val
    · simp [hlt, hzero a b hf]
    · simp [hlt]
  · simp [hlt]


private lemma buildComm_spec (useRed : Bool) (a b : Fin 192) :
    ∀ (c : ℕ) (ws : List ℕ), c + ws.length = 192 →
      (∀ i < ws.length, ws[i]! = W_macro (c + i)) →
      let comm := buildComm (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
        (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2
        (mask4C useRed b.val).1 (mask4C useRed b.val).2.1
        (mask4C useRed b.val).2.2.1 (mask4C useRed b.val).2.2.2 c ws
      (comm.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ comm, c ≤ p.1 ∧ p.1 < 192 ∧ p.2 = W_macro p.1) ∧
      (∀ x : Fin 192, c ≤ x.val → (x.val ∈ comm.map Prod.fst ↔ C_of_bool useRed a x = 1 ∧ C_of_bool useRed b x = 1))
  | _, [], hlen, _ =>
    ⟨List.Pairwise.nil, fun _ h => absurd h (by simp [buildComm]), fun x hx => by simp at hlen; have := x.isLt; omega⟩
  | c, w :: ws, hlen, hws => by
    have hc : c < 192 := by simp at hlen; omega
    have hw0 : w = W_macro c := by simpa using hws 0 (by simp)
    have ih := buildComm_spec useRed a b (c + 1) ws (by simp at hlen; omega)
      (fun i hi => by simpa [show c + (i + 1) = c + 1 + i by omega] using hws (i + 1) (by simp; omega))
    have hma := mask4C_spec useRed a.val c a.isLt hc
    have hmb := mask4C_spec useRed b.val c b.isLt hc
    dsimp only at ih ⊢
    by_cases hok : C_of_bool useRed a ⟨c, hc⟩ = 1 ∧ C_of_bool useRed b ⟨c, hc⟩ = 1
    · have hcond : (Nat.beq (getBit4 (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
          (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 c) 1 &&
          Nat.beq (getBit4 (mask4C useRed b.val).1 (mask4C useRed b.val).2.1
          (mask4C useRed b.val).2.2.1 (mask4C useRed b.val).2.2.2 c) 1) = true := by
        rw [hma, hmb, Bool.and_eq_true, nat_beq_iff, nat_beq_iff]; exact hok
      simp only [buildComm, hcond, ↓reduceIte, List.map_cons, show Nat.add c 1 = c + 1 from rfl]
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        have := ih.2.1 p hp; omega, ih.1⟩, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨le_rfl, hc, hw0⟩
        · have := ih.2.1 p hp'; exact ⟨by omega, this.2.1, this.2.2⟩
      · intro x hx
        by_cases hxc : x.val = c
        · have hxf : x = ⟨c, hc⟩ := Fin.ext hxc
          subst hxf; simp [hok]
        · simp only [List.mem_cons, hxc, false_or]
          exact ih.2.2 x (by omega)
    · have hcond : (Nat.beq (getBit4 (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
          (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 c) 1 &&
          Nat.beq (getBit4 (mask4C useRed b.val).1 (mask4C useRed b.val).2.1
          (mask4C useRed b.val).2.2.1 (mask4C useRed b.val).2.2.2 c) 1) = false := by
        cases h : (Nat.beq (getBit4 (mask4C useRed a.val).1 (mask4C useRed a.val).2.1
          (mask4C useRed a.val).2.2.1 (mask4C useRed a.val).2.2.2 c) 1 &&
          Nat.beq (getBit4 (mask4C useRed b.val).1 (mask4C useRed b.val).2.1
          (mask4C useRed b.val).2.2.1 (mask4C useRed b.val).2.2.2 c) 1) with
        | false => rfl
        | true =>
          rw [hma, hmb, Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at h
          exact absurd h hok
      simp only [buildComm, hcond, Bool.false_eq_true, ↓reduceIte, show Nat.add c 1 = c + 1 from rfl]
      refine ⟨ih.1, fun p hp => by have := ih.2.1 p hp; exact ⟨by omega, this.2.1, this.2.2⟩, fun x hx => ?_⟩
      by_cases hxc : x.val = c
      · have hxf : x = ⟨c, hc⟩ := Fin.ext hxc
        subst hxf
        constructor
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
          have := ih.2.1 p hp; omega
        · intro htr; exact absurd htr hok
      · exact ih.2.2 x (by omega)

private lemma sumMaskW_spec (useRed : Bool) (c : Fin 192) :
    ∀ (xs : List (ℕ × ℕ)) (acc : ℕ),
      (∀ p ∈ xs, p.1 < 192 ∧ p.2 = W_macro p.1) →
      sumMaskW (mask4C useRed c.val).1 (mask4C useRed c.val).2.1
        (mask4C useRed c.val).2.2.1 (mask4C useRed c.val).2.2.2 xs acc =
        acc + (xs.map (fun p => if hp : p.1 < 192 then C_of_bool useRed c ⟨p.1, hp⟩ * W_macro p.1 else 0)).sum
  | [], acc, _ => by simp [sumMaskW]
  | (e, we) :: rest, acc, hxs => by
    have he : e < 192 := (hxs (e, we) (by simp)).1
    have hwe : we = W_macro e := (hxs (e, we) (by simp)).2
    have hmc := mask4C_spec useRed c.val e c.isLt he
    have ih := fun a' => sumMaskW_spec useRed c rest a' (fun p hp => hxs p (by simp [hp]))
    simp only [sumMaskW, List.map_cons, List.sum_cons, he, dite_true]
    by_cases h1 : C_of_bool useRed c ⟨e, he⟩ = 1
    · have hbq : Nat.beq (getBit4 (mask4C useRed c.val).1 (mask4C useRed c.val).2.1
          (mask4C useRed c.val).2.2.1 (mask4C useRed c.val).2.2.2 e) 1 = true := by
        rw [hmc, nat_beq_iff]; exact h1
      simp only [hbq, ↓reduceIte]
      rw [ih, h1, one_mul, hwe]; change acc + W_macro e + _ = _; ring
    · have h0 : C_of_bool useRed c ⟨e, he⟩ = 0 := by have := C_of_bool_le_one useRed c ⟨e, he⟩; omega
      have hbq : Nat.beq (getBit4 (mask4C useRed c.val).1 (mask4C useRed c.val).2.1
          (mask4C useRed c.val).2.2.1 (mask4C useRed c.val).2.2.2 e) 1 = false := by
        rw [hmc]; exact nat_beq_false_of_ne h1
      simp only [hbq, Bool.false_eq_true, ↓reduceIte]
      rw [ih, h0, zero_mul, zero_add]

private lemma evalH0Comm_spec (useRed : Bool) (a b : Fin 192) :
    ∀ (comm : List (ℕ × ℕ)) (acc : ℕ),
      (comm.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ comm, p.1 < 192 ∧ p.2 = W_macro p.1) →
      evalH0Comm useRed a.val b.val comm acc =
        acc + (comm.tails.map (fun tl => match tl with
          | [] => 0
          | (c, _) :: rest =>
            if hc : c < 192 then
              mult4Nat a.val b.val c c * (W_macro c * W_macro c * C_of_bool useRed ⟨c, hc⟩ ⟨c, hc⟩) +
              (rest.map (fun p => if hp : p.1 < 192 then
                mult4Nat a.val b.val c p.1 * (W_macro c * W_macro p.1 * C_of_bool useRed ⟨c, hc⟩ ⟨p.1, hp⟩) else 0)).sum
            else 0)).sum
  | [], acc, _, _ => by simp [evalH0Comm]
  | (c, wc) :: rest, acc, hpw, hcomm => by
    have hc : c < 192 := (hcomm (c, wc) (by simp)).1
    have hwc : wc = W_macro c := (hcomm (c, wc) (by simp)).2
    rw [List.map_cons, List.pairwise_cons] at hpw
    have hrest_comm : ∀ p ∈ rest, p.1 < 192 ∧ p.2 = W_macro p.1 := fun p hp => hcomm p (by simp [hp])
    have ih := fun acc' => evalH0Comm_spec useRed a b rest acc' hpw.2 hrest_comm
    have hsum := sumMaskW_spec useRed ⟨c, hc⟩ rest 0 hrest_comm
    simp only [zero_add] at hsum
    have hdiag := mask4C_spec useRed c c hc hc
    have hmult_eq : (if Nat.beq a.val b.val then (if Nat.beq b.val c then 1 else 6)
                     else (if Nat.beq b.val c then 4 else 12)) = mult4Nat a.val b.val c c := by
      unfold mult4Nat
      by_cases hab : a.val = b.val <;> by_cases hbc : b.val = c
      · rw [hab, hbc]; simp only [Nat.beq_refl, ↓reduceIte]
      · rw [hab, nat_beq_false_of_ne hbc]; simp only [Nat.beq_refl, hbc, Bool.false_eq_true, ↓reduceIte]
      · rw [nat_beq_false_of_ne hab]; simp only [hab, Bool.false_eq_true, ↓reduceIte]
        rw [hbc]; simp only [Nat.beq_refl, ↓reduceIte]
      · rw [nat_beq_false_of_ne hab, nat_beq_false_of_ne hbc]
        simp only [hab, hbc, Bool.false_eq_true, ↓reduceIte]
    have hmult_gt : ∀ e, c < e →
        (if Nat.beq a.val b.val then (if Nat.beq b.val c then 4 else 12)
         else (if Nat.beq b.val c then 12 else 24)) = mult4Nat a.val b.val c e := by
      intro e hce
      have hne_ce : c ≠ e := Nat.ne_of_lt hce
      unfold mult4Nat
      by_cases hab : a.val = b.val <;> by_cases hbc : b.val = c
      · rw [hab, hbc]; simp only [hne_ce, Nat.beq_refl, ↓reduceIte]
      · rw [hab, nat_beq_false_of_ne hbc]; simp only [Nat.beq_refl, hbc, hne_ce, Bool.false_eq_true, ↓reduceIte]
      · rw [nat_beq_false_of_ne hab]; simp only [hab, hne_ce, Bool.false_eq_true, ↓reduceIte]
        rw [hbc]; simp only [Nat.beq_refl, ↓reduceIte]
      · rw [nat_beq_false_of_ne hab, nat_beq_false_of_ne hbc]
        simp only [hab, hbc, hne_ce, Bool.false_eq_true, ↓reduceIte]
    have hterm_diag :
        (if Nat.beq (getBit4 (mask4C useRed c).1 (mask4C useRed c).2.1 (mask4C useRed c).2.2.1 (mask4C useRed c).2.2.2 c) 1
         then mult4Nat a.val b.val c c * wc else 0) =
        mult4Nat a.val b.val c c * wc * C_of_bool useRed ⟨c, hc⟩ ⟨c, hc⟩ := by
      rw [hdiag]
      by_cases h1 : C_of_bool useRed ⟨c, hc⟩ ⟨c, hc⟩ = 1
      · rw [h1]; simp only [Nat.beq_refl, ↓reduceIte, mul_one]
      · have h0 : C_of_bool useRed ⟨c, hc⟩ ⟨c, hc⟩ = 0 := by have := C_of_bool_le_one useRed ⟨c, hc⟩ ⟨c, hc⟩; omega
        rw [nat_beq_false_of_ne h1, h0]; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    let wGt := if Nat.beq a.val b.val then (if Nat.beq b.val c then 4 else 12)
               else (if Nat.beq b.val c then 12 else 24)
    have hgt_sum : wc * (wGt * (rest.map (fun p => if hp : p.1 < 192 then C_of_bool useRed ⟨c, hc⟩ ⟨p.1, hp⟩ * W_macro p.1 else 0)).sum) =
        (rest.map (fun p => if hp : p.1 < 192 then
          mult4Nat a.val b.val c p.1 * (W_macro c * W_macro p.1 * C_of_bool useRed ⟨c, hc⟩ ⟨p.1, hp⟩) else 0)).sum := by
      have hmul_list : ∀ (k : ℕ) (ls : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
          k * (ls.map f).sum = (ls.map (fun p => k * f p)).sum := by
        intro k ls f; induction ls with
        | nil => simp
        | cons x xs ihl => simp [Nat.mul_add, ihl]
      rw [← Nat.mul_assoc, hmul_list]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hp1 : p.1 < 192 := (hrest_comm p hp).1
      have hclt : c < p.1 := hpw.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [hp1, dite_true, hwc, ← hmult_gt p.1 hclt]; ring
    simp only [evalH0Comm, List.tails_cons, List.map_cons, List.sum_cons, hc, dite_true]
    rw [ih, hsum]
    change acc + wc * ((if Nat.beq (getBit4 (mask4C useRed c).1 (mask4C useRed c).2.1 (mask4C useRed c).2.2.1 (mask4C useRed c).2.2.2 c) 1
        then (if Nat.beq a.val b.val then (if Nat.beq b.val c then 1 else 6) else (if Nat.beq b.val c then 4 else 12)) * wc else 0) +
        wGt * (rest.map (fun p => if hp : p.1 < 192 then C_of_bool useRed ⟨c, hc⟩ ⟨p.1, hp⟩ * W_macro p.1 else 0)).sum) + _ = _
    rw [hmult_eq, hterm_diag, Nat.mul_add, hgt_sum, hwc]
    ring

lemma tails_sum_eq_finset_ordered {comm : List (ℕ × ℕ)} (hpw : (comm.map Prod.fst).Pairwise (· < ·))
    (hbnd : ∀ p ∈ comm, p.1 < 192) (P : Fin 192 → Prop) [DecidablePred P]
    (hmem : ∀ x : Fin 192, x.val ∈ comm.map Prod.fst ↔ P x)
    (g : Fin 192 → Fin 192 → ℕ) :
    (comm.tails.map (fun tl => match tl with
      | [] => 0
      | (c, _) :: rest =>
        if hc : c < 192 then
          g ⟨c, hc⟩ ⟨c, hc⟩ +
          (rest.map (fun p => if hp : p.1 < 192 then g ⟨c, hc⟩ ⟨p.1, hp⟩ else 0)).sum
        else 0)).sum =
    ∑ c ∈ Finset.univ.filter P, ∑ e ∈ Finset.univ.filter (fun e => P e ∧ c ≤ e), g c e := by
  induction comm generalizing P with
  | nil =>
    have hempty : Finset.univ.filter P = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hp; have := (hmem x).mpr hp; simp at this
    simp [hempty]
  | cons hd rest ih =>
    rcases hd with ⟨c, wc⟩
    have hc : c < 192 := hbnd (c, wc) (by simp)
    rw [List.map_cons, List.pairwise_cons] at hpw
    have hP_rest : ∀ x : Fin 192, x.val ∈ rest.map Prod.fst ↔ (P x ∧ ⟨c, hc⟩ < x) := by
      intro x; constructor
      · intro hx
        have hlt : c < x.val := hpw.1 x.val hx
        have hmem_all : x.val ∈ ((c, wc) :: rest).map Prod.fst := by simp [hx]
        exact ⟨(hmem x).mp hmem_all, hlt⟩
      · rintro ⟨hpx, hlt⟩
        have hmem_all := (hmem x).mpr hpx
        simp only [List.map_cons, List.mem_cons] at hmem_all
        rcases hmem_all with heq | hrest
        · exact absurd heq (Nat.ne_of_gt hlt)
        · exact hrest
    have hrest_sum : (rest.map (fun p => if hp : p.1 < 192 then g ⟨c, hc⟩ ⟨p.1, hp⟩ else 0)).sum =
        ∑ e ∈ Finset.univ.filter (fun e => P e ∧ ⟨c, hc⟩ < e), g ⟨c, hc⟩ e := by
      have h1 := list_sum_fin192_of_pairwise hpw.2
        (fun x hx => by rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hbnd p (by simp [hp]))
        (fun e => P e ∧ ⟨c, hc⟩ < e) hP_rest (g ⟨c, hc⟩)
      rw [List.map_map] at h1
      exact h1
    have hPc : P ⟨c, hc⟩ := (hmem ⟨c, hc⟩).mp (by simp)
    have hfilt_split : Finset.univ.filter P =
        insert ⟨c, hc⟩ (Finset.univ.filter (fun x => P x ∧ ⟨c, hc⟩ < x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hpx
        have hm := (hmem x).mpr hpx
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with heq | hrest
        · left; exact Fin.ext heq
        · right; exact ⟨hpx, hpw.1 x.val hrest⟩
      · rintro (rfl | ⟨hpx, _⟩)
        · exact hPc
        · exact hpx
    have hnotmem : (⟨c, hc⟩ : Fin 192) ∉ Finset.univ.filter (fun x => P x ∧ ⟨c, hc⟩ < x) := by
      simp
    have hc_inner : ∑ e ∈ Finset.univ.filter (fun e => P e ∧ ⟨c, hc⟩ ≤ e), g ⟨c, hc⟩ e =
        g ⟨c, hc⟩ ⟨c, hc⟩ + ∑ e ∈ Finset.univ.filter (fun e => P e ∧ ⟨c, hc⟩ < e), g ⟨c, hc⟩ e := by
      have hsp : Finset.univ.filter (fun e => P e ∧ ⟨c, hc⟩ ≤ e) =
          insert ⟨c, hc⟩ (Finset.univ.filter (fun e => P e ∧ ⟨c, hc⟩ < e)) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hpe, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · right; exact ⟨hpe, hlt⟩
          · left; exact heq.symm
        · rintro (rfl | ⟨hpe, hlt⟩)
          · exact ⟨hPc, le_rfl⟩
          · exact ⟨hpe, le_of_lt hlt⟩
      rw [hsp, Finset.sum_insert hnotmem]
    have hih := ih hpw.2 (fun p hp => hbnd p (by simp [hp])) (fun x => P x ∧ ⟨c, hc⟩ < x) hP_rest
    simp only [List.tails_cons, List.map_cons, List.sum_cons, hc, dite_true]
    rw [hih, hrest_sum, hfilt_split, Finset.sum_insert hnotmem, hc_inner]
    congr 1
    apply Finset.sum_congr rfl; intro x hx
    have hxlt : ⟨c, hc⟩ < x := (Finset.mem_filter.mp hx).2.2
    apply Finset.sum_congr
    · ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hpe, _⟩, hle⟩; exact ⟨hpe, hle⟩
      · rintro ⟨hpe, hle⟩; exact ⟨⟨hpe, lt_of_lt_of_le hxlt hle⟩, hle⟩
    · intro _ _; rfl

lemma evalH0Slice_spec (useRed : Bool) :
    ∀ (count start : ℕ) (ws : List ℕ) (acc : ℕ),
      start + count ≤ 192 → ws.length = 192 - start →
      (∀ i < ws.length, ws[i]! = W_macro (start + i)) →
      evalH0Slice useRed count start ws acc =
        acc + ∑ a ∈ (Finset.univ : Finset (Fin 192)).filter (fun a => start ≤ a.val ∧ a.val < start + count),
          ∑ b ∈ Finset.univ.filter (fun b => a ≤ b),
            ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
              ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
                mult4Nat a.val b.val c.val e.val *
                  (W_macro a.val * W_macro b.val * W_macro c.val * W_macro e.val *
                    (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                     C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e))
  | 0, start, _, acc, _, _, _ => by
    simp [evalH0Slice]
  | count + 1, start, [], acc, hle, hlen, _ => by simp at hlen; omega
  | count + 1, start, wa :: was, acc, hle, hlen, hws => by
    have hst : start < 192 := by omega
    have hwa : wa = W_macro start := by simpa using hws 0 (by simp)
    have hwas_len : was.length = 192 - (start + 1) := by simp at hlen; omega
    have hwas : ∀ i < was.length, was[i]! = W_macro (start + 1 + i) := fun i hi => by
      simpa [show start + (i + 1) = start + 1 + i by omega] using hws (i + 1) (by simp; omega)
    let a : Fin 192 := ⟨start, hst⟩
    have hgoB : ∀ (b0 : ℕ) (wbs : List ℕ) (bAcc : ℕ),
        start ≤ b0 → b0 + wbs.length = 192 →
        (∀ i < wbs.length, wbs[i]! = W_macro (b0 + i)) →
        Eval.LowerMacro.evalH0Slice.goB useRed start
          (mask4C useRed start).1 (mask4C useRed start).2.1
          (mask4C useRed start).2.2.1 (mask4C useRed start).2.2.2 b0 wbs bAcc =
        bAcc + ∑ b ∈ (Finset.univ : Finset (Fin 192)).filter (fun b => b0 ≤ b.val),
          ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
            ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
              mult4Nat a.val b.val c.val e.val *
                (W_macro b.val * W_macro c.val * W_macro e.val *
                  (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                   C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) := by
      intro b0 wbs
      induction wbs generalizing b0 with
      | nil =>
        intro bAcc _ hbl _
        have hb192 : b0 = 192 := by simp at hbl; omega
        have he : (Finset.univ : Finset (Fin 192)).filter (fun b => b0 ≤ b.val) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
        simp [Eval.LowerMacro.evalH0Slice.goB, he]
      | cons wb wbs' ihb =>
        intro bAcc hge hbl hwb'
        have hb : b0 < 192 := by simp at hbl; omega
        have hwb0 : wb = W_macro b0 := by simpa using hwb' 0 (by simp)
        let b : Fin 192 := ⟨b0, hb⟩
        have hfilt : (Finset.univ : Finset (Fin 192)).filter (fun x => b0 ≤ x.val) =
            insert b ((Finset.univ : Finset (Fin 192)).filter (fun x => b0 + 1 ≤ x.val)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, b]; omega
        have hnm : b ∉ (Finset.univ : Finset (Fin 192)).filter (fun x => b0 + 1 ≤ x.val) := by
          simp [b]
        have hmb := mask4C_spec useRed start b0 hst hb
        have hihb := fun acc' => ihb (b0 + 1) acc' (by omega) (by simp at hbl; omega)
          (fun i hi => by simpa [show b0 + (i + 1) = b0 + 1 + i by omega] using hwb' (i + 1) (by simp; omega))
        by_cases hab1 : C_of_bool useRed a b = 1
        · have hbq : Nat.beq (getBit4 (mask4C useRed start).1 (mask4C useRed start).2.1
              (mask4C useRed start).2.2.1 (mask4C useRed start).2.2.2 b0) 1 = true := by
            rw [hmb, nat_beq_iff]; exact hab1
          simp only [Eval.LowerMacro.evalH0Slice.goB, hbq, ↓reduceIte, show Nat.add b0 1 = b0 + 1 from rfl]
          rw [hihb]
          have hbc := buildComm_spec useRed a b b0 (wb :: wbs') hbl hwb'
          dsimp only at hbc
          have hev := evalH0Comm_spec useRed a b _ 0 hbc.1 (fun p hp => ⟨(hbc.2.1 p hp).2.1, (hbc.2.1 p hp).2.2⟩)
          simp only [zero_add] at hev
          have hts := tails_sum_eq_finset_ordered hbc.1 (fun p hp => (hbc.2.1 p hp).2.1)
            (fun x => b ≤ x ∧ C_of_bool useRed a x = 1 ∧ C_of_bool useRed b x = 1)
            (fun x => by
              constructor
              · intro hx
                rcases List.mem_map.mp hx with ⟨p, hp, hpeq⟩
                have hp1 := hbc.2.1 p hp
                have hxge : b0 ≤ x.val := by omega
                exact ⟨hxge, (hbc.2.2 x hxge).mp hx⟩
              · rintro ⟨hxge, h1, h2⟩
                exact (hbc.2.2 x hxge).mpr ⟨h1, h2⟩)
            (fun c e => mult4Nat a.val b.val c.val e.val * (W_macro c.val * W_macro e.val * C_of_bool useRed c e))
          have hev_ts : evalH0Comm useRed start b0
              (buildComm (mask4C useRed start).1 (mask4C useRed start).2.1
                (mask4C useRed start).2.2.1 (mask4C useRed start).2.2.2
                (mask4C useRed b0).1 (mask4C useRed b0).2.1
                (mask4C useRed b0).2.2.1 (mask4C useRed b0).2.2.2 b0 (wb :: wbs')) 0 =
              ∑ c ∈ Finset.univ.filter (fun x => b ≤ x ∧ C_of_bool useRed a x = 1 ∧ C_of_bool useRed b x = 1),
                ∑ e ∈ Finset.univ.filter (fun e => (b ≤ e ∧ C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1) ∧ c ≤ e),
                  mult4Nat a.val b.val c.val e.val * (W_macro c.val * W_macro e.val * C_of_bool useRed c e) := by
            exact hev.trans hts
          rw [hev_ts, hfilt, Finset.sum_insert hnm, hwb0]
          simp only [nat_add_eq, nat_mul_eq]
          have hinner : W_macro b.val * ∑ c ∈ Finset.univ.filter (fun x => b ≤ x ∧ C_of_bool useRed a x = 1 ∧ C_of_bool useRed b x = 1),
                ∑ e ∈ Finset.univ.filter (fun e => (b ≤ e ∧ C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1) ∧ c ≤ e),
                  mult4Nat a.val b.val c.val e.val * (W_macro c.val * W_macro e.val * C_of_bool useRed c e) =
              ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
                ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
                  mult4Nat a.val b.val c.val e.val *
                    (W_macro b.val * W_macro c.val * W_macro e.val *
                      (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                       C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            conv_rhs => rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro c _
            by_cases hbc_le : b ≤ c
            · by_cases hc1 : C_of_bool useRed a c = 1 ∧ C_of_bool useRed b c = 1
              · simp only [hbc_le, hc1, and_self, ite_true, Finset.mul_sum, Finset.sum_filter]
                apply Finset.sum_congr rfl; intro e _
                by_cases hce : c ≤ e
                · have hbe : b ≤ e := le_trans hbc_le hce
                  by_cases he1 : C_of_bool useRed a e = 1 ∧ C_of_bool useRed b e = 1
                  · simp only [hbe, he1, hce, and_self, ite_true, hab1]; ring
                  · simp only [hbe, he1, hce, and_false, false_and, ite_false, ite_true]
                    have hzero : C_of_bool useRed a e = 0 ∨ C_of_bool useRed b e = 0 := by
                      have := C_of_bool_le_one useRed a e; have := C_of_bool_le_one useRed b e; omega
                    rcases hzero with h0 | h0 <;> simp [h0]
                · simp [hce]
              · simp only [hbc_le, hc1, and_false, ite_false, ite_true]
                symm; apply Finset.sum_eq_zero; intro e _
                have hzero : C_of_bool useRed a c = 0 ∨ C_of_bool useRed b c = 0 := by
                  have := C_of_bool_le_one useRed a c; have := C_of_bool_le_one useRed b c; omega
                rcases hzero with h0 | h0 <;> simp [h0]
            · simp [hbc_le]
          rw [hinner]; ring
        · have hab0 : C_of_bool useRed a b = 0 := by have := C_of_bool_le_one useRed a b; omega
          have hbq : Nat.beq (getBit4 (mask4C useRed start).1 (mask4C useRed start).2.1
              (mask4C useRed start).2.2.1 (mask4C useRed start).2.2.2 b0) 1 = false := by
            rw [hmb]; exact nat_beq_false_of_ne hab1
          simp only [Eval.LowerMacro.evalH0Slice.goB, hbq, Bool.false_eq_true, ↓reduceIte, show Nat.add b0 1 = b0 + 1 from rfl]
          rw [hihb, hfilt, Finset.sum_insert hnm]
          have hbz : ∑ c ∈ Finset.univ.filter (fun c => b ≤ c), ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
              mult4Nat a.val b.val c.val e.val * (W_macro b.val * W_macro c.val * W_macro e.val *
                (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
                 C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) = 0 := by
            simp [hab0]
          rw [hbz, zero_add]
    have hb_res := hgoB start (wa :: was) 0 le_rfl (by omega) hws
    simp only [zero_add] at hb_res
    have ih := fun acc' => evalH0Slice_spec useRed count (start + 1) was acc' (by omega) hwas_len hwas
    simp only [evalH0Slice, show Nat.add start 1 = start + 1 from rfl, nat_add_eq, nat_mul_eq]
    rw [ih, hb_res, hwa]
    have hsplit : (Finset.univ : Finset (Fin 192)).filter (fun x => start ≤ x.val ∧ x.val < start + (count + 1)) =
        insert a ((Finset.univ : Finset (Fin 192)).filter (fun x => start + 1 ≤ x.val ∧ x.val < start + 1 + count)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, a]; omega
    have hnm : a ∉ (Finset.univ : Finset (Fin 192)).filter (fun x => start + 1 ≤ x.val ∧ x.val < start + 1 + count) := by
      simp [a]
    rw [hsplit, Finset.sum_insert hnm]
    have hmul : W_macro a.val * ∑ b ∈ Finset.univ.filter (fun b : Fin 192 => start ≤ b.val),
          ∑ c ∈ Finset.univ.filter (fun c => b ≤ c), ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
            mult4Nat a.val b.val c.val e.val * (W_macro b.val * W_macro c.val * W_macro e.val *
              (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
               C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) =
        ∑ b ∈ Finset.univ.filter (fun b => a ≤ b),
          ∑ c ∈ Finset.univ.filter (fun c => b ≤ c), ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
            mult4Nat a.val b.val c.val e.val * (W_macro a.val * W_macro b.val * W_macro c.val * W_macro e.val *
              (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
               C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
    rw [hmul]; ring

theorem subgraphSum_repEmpty_eq_evalH0 (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repEmpty =
      evalH0Range useRed 0 18 + evalH0Range useRed 18 24 +
      evalH0Range useRed 42 34 + evalH0Range useRed 76 116 := by
  let f (a b c e : Fin 192) : ℕ :=
    W_macro a.val * W_macro b.val * W_macro c.val * W_macro e.val *
    (C_of_bool useRed a b * C_of_bool useRed a c * C_of_bool useRed a e *
     C_of_bool useRed b c * C_of_bool useRed b e * C_of_bool useRed c e)
  have hsym01 : ∀ a b c e, f a b c e = f b a c e := fun a b c e => by
    dsimp only [f]; rw [C_of_bool_symm useRed a b]; ring
  have hsym12 : ∀ a b c e, f a b c e = f a c b e := fun a b c e => by
    dsimp only [f]; rw [C_of_bool_symm useRed b c]; ring
  have hsym23 : ∀ a b c e, f a b c e = f a b e c := fun a b c e => by
    dsimp only [f]; rw [C_of_bool_symm useRed c e]; ring
  have hdrop : ∀ s ≤ 192, (W_macro_list.drop s).length = 192 - s ∧
      ∀ i < (W_macro_list.drop s).length, (W_macro_list.drop s)[i]! = W_macro (s + i) := by
    intro s hs
    have hl : (W_macro_list.drop s).length = 192 - s := by rw [List.length_drop, W_macro_list_len]
    refine ⟨hl, fun i hi => ?_⟩
    have hsi : s + i < 192 := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_eq_getElem (by rw [W_macro_list_len]; exact hsi)]
    have := W_macro_list_spec (s + i) hsi
    simpa [List.getElem!_eq_getElem?_getD, W_macro_list_len, hsi] using this
  have hr : ∀ s n, s + n ≤ 192 →
      evalH0Range useRed s n =
        ∑ a ∈ (Finset.univ : Finset (Fin 192)).filter (fun a => s ≤ a.val ∧ a.val < s + n),
          ∑ b ∈ Finset.univ.filter (fun b => a ≤ b),
            ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
              ∑ e ∈ Finset.univ.filter (fun e => c ≤ e),
                mult4Nat a.val b.val c.val e.val * f a b c e := fun s n hsn => by
    unfold evalH0Range
    have hd := hdrop s (by omega)
    simpa only [zero_add] using evalH0Slice_spec useRed n s (W_macro_list.drop s) 0 hsn hd.1 hd.2
  rw [hr 0 18 (by omega), hr 18 24 (by omega), hr 42 34 (by omega), hr 76 116 (by omega)]
  have hpart : (Finset.univ : Finset (Fin 192)) =
      ((Finset.univ.filter fun a : Fin 192 => 0 ≤ a.val ∧ a.val < 0 + 18) ∪
       (Finset.univ.filter fun a : Fin 192 => 18 ≤ a.val ∧ a.val < 18 + 24)) ∪
      ((Finset.univ.filter fun a : Fin 192 => 42 ≤ a.val ∧ a.val < 42 + 34) ∪
       (Finset.univ.filter fun a : Fin 192 => 76 ≤ a.val ∧ a.val < 76 + 116)) := by
    ext a; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
  rw [subgraphSum_repEmpty]
  have h1 : ∑ a0 : Fin 192, ∑ a1 : Fin 192, ∑ a2 : Fin 192, ∑ a3 : Fin 192,
      macroWt w89a a0 * macroWt w89a a1 * macroWt w89a a2 * macroWt w89a a3 *
      (C_of_bool useRed a0 a1 * C_of_bool useRed a0 a2 * C_of_bool useRed a0 a3 *
       C_of_bool useRed a1 a2 * C_of_bool useRed a1 a3 * C_of_bool useRed a2 a3) =
      ∑ u : Fin 4 → Fin 192, f (u 0) (u 1) (u 2) (u 3) := by
    rw [sum_fin4_eq]
    apply Finset.sum_congr rfl; intro a0 _
    apply Finset.sum_congr rfl; intro a1 _
    apply Finset.sum_congr rfl; intro a2 _
    apply Finset.sum_congr rfl; intro a3 _
    simp only [fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3, macroWt_w89a, f]
  rw [h1, sum_fin4_symm_eq_ordered f hsym01 hsym12 hsym23]
  have houter : ∀ g : Fin 192 → ℕ, ∑ a : Fin 192, g a =
      (∑ a ∈ Finset.univ.filter (fun a : Fin 192 => 0 ≤ a.val ∧ a.val < 0 + 18), g a) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin 192 => 18 ≤ a.val ∧ a.val < 18 + 24), g a) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin 192 => 42 ≤ a.val ∧ a.val < 42 + 34), g a) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin 192 => 76 ≤ a.val ∧ a.val < 76 + 116), g a) := by
    intro g
    conv_lhs => rw [hpart]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro a h1 h2; simp at h1 h2; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro a h1 h2; simp at h1 h2; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro a h1 h2; simp at h1 h2; omega)]
    ring
  rw [houter]


def p4DirSum (useRed : Bool) (a1 a2 : Fin 192) : ℕ :=
  ∑ a0 : Fin 192, C_of_bool useRed a0 a2 *
    ∑ s1 : Fin 40, ∑ s2 : Fin 40,
      (w89a a1 s1 * fwSum w89a Fb89a a1 a0 s1) * Fb89a a1 a2 s1 s2 *
      (w89a a2 s2 * ∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 s2)

private lemma sumFwP4_spec (useRed : Bool) (a2 a0 a1 : Fin 192) :
    ∀ (xs : List (ℕ × List ℕ)) (acc : List ℕ),
      acc.length = 40 →
      (∀ p ∈ xs, p.1 < 192 ∧ p.2.length = 40 ∧ ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a2 ⟨p.1, hp⟩ s) →
      (sumFwP4 (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1 (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2
               (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2
               xs acc).length = 40 ∧
      ∀ s : Fin 40,
        (sumFwP4 (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1 (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2
                 (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2
                 xs acc)[s.val]! =
          acc[s.val]! + (xs.map (fun p => if hp : p.1 < 192 then
            C_of_bool useRed a0 ⟨p.1, hp⟩ * C_of_bool useRed a1 ⟨p.1, hp⟩ * fwSum w89a Fb89a a2 ⟨p.1, hp⟩ s else 0)).sum
  | [], acc, hacc, _ => ⟨hacc, fun _ => by simp [sumFwP4]⟩
  | (a3, fw3) :: rest, acc, hacc, hxs => by
    have h3 : a3 < 192 := (hxs (a3, fw3) (by simp)).1
    have hfw3l : fw3.length = 40 := (hxs (a3, fw3) (by simp)).2.1
    have hfw3 : ∀ s : Fin 40, fw3[s.val]! = fwSum w89a Fb89a a2 ⟨a3, h3⟩ s := (hxs (a3, fw3) (by simp)).2.2 h3
    have hrest : ∀ p ∈ rest, p.1 < 192 ∧ p.2.length = 40 ∧ ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a2 ⟨p.1, hp⟩ s :=
      fun p hp => hxs p (by simp [hp])
    have hm0 := mask4C_spec useRed a0.val a3 a0.isLt h3
    have hm1 := mask4C_spec useRed a1.val a3 a1.isLt h3
    by_cases hok : C_of_bool useRed a0 ⟨a3, h3⟩ = 1 ∧ C_of_bool useRed a1 ⟨a3, h3⟩ = 1
    · have hc : (Nat.beq (getBit4 (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1 (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2 a3) 1 &&
          Nat.beq (getBit4 (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 a3) 1) = true := by
        rw [hm0, hm1, Bool.and_eq_true, nat_beq_iff, nat_beq_iff]; exact hok
      have hva := vecAdd_spec acc fw3 (by omega)
      have ih := sumFwP4_spec useRed a2 a0 a1 rest (vecAdd acc fw3) (by omega) hrest
      simp only [sumFwP4, hc, ↓reduceIte, List.map_cons, List.sum_cons, h3, dite_true]
      refine ⟨ih.1, fun s => ?_⟩
      rw [ih.2 s, hva.2 s.val (by omega), hfw3 s, hok.1, hok.2]; ring
    · have hc : (Nat.beq (getBit4 (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1 (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2 a3) 1 &&
          Nat.beq (getBit4 (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 a3) 1) = false := by
        cases h : (Nat.beq (getBit4 (mask4C useRed a0.val).1 (mask4C useRed a0.val).2.1 (mask4C useRed a0.val).2.2.1 (mask4C useRed a0.val).2.2.2 a3) 1 &&
            Nat.beq (getBit4 (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2 a3) 1) with
        | false => rfl
        | true => rw [hm0, hm1, Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at h; exact absurd h hok
      have hz : C_of_bool useRed a0 ⟨a3, h3⟩ = 0 ∨ C_of_bool useRed a1 ⟨a3, h3⟩ = 0 := by
        have := C_of_bool_le_one useRed a0 ⟨a3, h3⟩; have := C_of_bool_le_one useRed a1 ⟨a3, h3⟩; omega
      have ih := sumFwP4_spec useRed a2 a0 a1 rest acc hacc hrest
      simp only [sumFwP4, hc, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, h3, dite_true]
      refine ⟨ih.1, fun s => ?_⟩
      rw [ih.2 s]; rcases hz with h0 | h0 <;> simp [h0]

private lemma evalP4OneDir_spec (useRed swap : Bool) (a1 a2 : Fin 192) (spF : List (List ℕ))
    (hsp : spF.length = 40) (hvsp : ∀ s < 40, spRowValid 0 (spF[s]!) = true)
    (hF : ∀ s1 s2 : Fin 40,
      Fb89a a1 a2 s1 s2 = if swap then spLookup (spF[s2.val]!) s1.val else spLookup (spF[s1.val]!) s2.val) :
    evalP4OneDir useRed swap a1.val a2.val spF = p4DirSum useRed a1 a2 := by
  have hzero40 : Eval.P4Common.zero40.length = 40 ∧ ∀ s < 40, Eval.P4Common.zero40[s]! = 0 := by
    refine ⟨by simp only [Eval.P4Common.zero40, List.length_replicate], fun s hs => ?_⟩
    rw [Eval.P4Common.zero40, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp only [hs, ↓reduceIte, Option.getD_some]
  have hfwNbs2 : ∀ p ∈ (nb_list a2.val).map (fun a3 => (a3, fwDir a2.val a3)),
      p.1 < 192 ∧ p.2.length = 40 ∧ ∀ (hp : p.1 < 192) (s : Fin 40), p.2[s.val]! = fwSum w89a Fb89a a2 ⟨p.1, hp⟩ s := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    have hnb := nb_list_spec a2.val a2.isLt
    have hx192 := hnb.2.1 x hx
    have hd := directed_tables_spec a2 ⟨x, hx192⟩ ((hnb.2.2 x hx192).mp hx)
    exact ⟨hx192, hd.2.2.1, fun _ => hd.2.2.2.2.2.1⟩
  have hgo : ∀ (xs : List ℕ) (acc : ℕ),
      (∀ a0 ∈ xs, a0 < 192 ∧ isFrac a1.val a0 = true) →
      Eval.P4Common.evalP4OneDir.go useRed swap a1.val spF (W_q a1.val) (W_q a2.val)
        (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2
        (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1 (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2
        ((nb_list a2.val).map (fun a3 => (a3, fwDir a2.val a3))) xs acc =
      acc + (xs.map (fun a0 => if h0 : a0 < 192 then
        C_of_bool useRed ⟨a0, h0⟩ a2 *
          ∑ s1 : Fin 40, ∑ s2 : Fin 40,
            (w89a a1 s1 * fwSum w89a Fb89a a1 ⟨a0, h0⟩ s1) * Fb89a a1 a2 s1 s2 *
            (w89a a2 s2 * ∑ a3 : Fin 192, C_of_bool useRed ⟨a0, h0⟩ a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 s2) else 0)).sum := by
    intro xs
    induction xs with
    | nil => intro acc _; simp [Eval.P4Common.evalP4OneDir.go]
    | cons a0 rest ih =>
      intro acc hxs
      have h0 : a0 < 192 := (hxs a0 (by simp)).1
      have hf0 : isFrac a1.val a0 = true := (hxs a0 (by simp)).2
      have hih := fun acc' => ih acc' (fun x hx => hxs x (by simp [hx]))
      have hm2 := mask4C_spec useRed a2.val a0 a2.isLt h0
      rw [C_of_bool_symm useRed a2 ⟨a0, h0⟩] at hm2
      simp only [List.map_cons, List.sum_cons, h0, dite_true]
      by_cases hc1 : C_of_bool useRed ⟨a0, h0⟩ a2 = 1
      · have hbq : Nat.beq (getBit4 (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1
            (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2 a0) 1 = true := by
          rw [hm2, nat_beq_iff]; exact hc1
        simp only [Eval.P4Common.evalP4OneDir.go, hbq, ↓reduceIte]
        rw [hih]
        have hd0 := directed_tables_spec a1 ⟨a0, h0⟩ hf0
        have hwa1 := (W_q_spec a1.val a1.isLt).1
        have hwa2 := (W_q_spec a2.val a2.isLt).1
        set accR := sumFwP4 (mask4C useRed a0).1 (mask4C useRed a0).2.1 (mask4C useRed a0).2.2.1 (mask4C useRed a0).2.2.2
          (mask4C useRed a1.val).1 (mask4C useRed a1.val).2.1 (mask4C useRed a1.val).2.2.1 (mask4C useRed a1.val).2.2.2
          ((nb_list a2.val).map (fun a3 => (a3, fwDir a2.val a3))) Eval.P4Common.zero40
        have haR := sumFwP4_spec useRed a2 ⟨a0, h0⟩ a1 _ Eval.P4Common.zero40 hzero40.1 hfwNbs2
        have haccR_sum : ∀ s2 : Fin 40,
            accR[s2.val]! =
            ∑ a3 : Fin 192, C_of_bool useRed ⟨a0, h0⟩ a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 s2 := by
          intro s2
          rw [haR.2 s2, hzero40.2 s2.val s2.isLt, zero_add, List.map_map]
          exact sum_nb_list_eq_univ a2 (fun a3 => C_of_bool useRed ⟨a0, h0⟩ a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 s2)
            (fun a3 hf => by simp [fwSum, Fb89a_eq_zero_of_not_frac a2 a3 _ _ hf])
        have hlhs := vecMul_spec (W_q a1.val) (fwDir a1.val a0) (by rw [hwa1, hd0.2.2.1])
        have hrhs := vecMul_spec (W_q a2.val) accR (by rw [hwa2, haR.1])
        have hbil : (if swap then spBilinear (vecMul (W_q a2.val) accR) spF (vecMul (W_q a1.val) (fwDir a1.val a0))
                     else spBilinear (vecMul (W_q a1.val) (fwDir a1.val a0)) spF (vecMul (W_q a2.val) accR)) =
            ∑ s1 : Fin 40, ∑ s2 : Fin 40,
              (w89a a1 s1 * fwSum w89a Fb89a a1 ⟨a0, h0⟩ s1) * Fb89a a1 a2 s1 s2 *
              (w89a a2 s2 * ∑ a3 : Fin 192, C_of_bool useRed ⟨a0, h0⟩ a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 s2) := by
          cases swap
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [spBilinear_spec (by omega) (by omega) hsp hvsp, ← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro s1 _
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro s2 _
            have hF' := hF s1 s2
            simp only [Bool.false_eq_true, ↓reduceIte] at hF'
            simp only [hlhs.2 s1.val (by omega), hrhs.2 s2.val (by omega),
              w89a, hd0.2.2.2.2.2.1 s1, haccR_sum s2, hF']
          · simp only [↓reduceIte]
            rw [spBilinear_spec (by omega) (by omega) hsp hvsp, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro s1 _
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro s2 _
            have hF' := hF s1 s2
            simp only [↓reduceIte] at hF'
            simp only [hlhs.2 s1.val (by omega), hrhs.2 s2.val (by omega),
              w89a, hd0.2.2.2.2.2.1 s1, haccR_sum s2, hF']
            ring
        dsimp only [accR] at hbil
        rw [hbil, hc1, one_mul, nat_add_eq]; ring
      · have hc0 : C_of_bool useRed ⟨a0, h0⟩ a2 = 0 := by have := C_of_bool_le_one useRed ⟨a0, h0⟩ a2; omega
        have hbq : Nat.beq (getBit4 (mask4C useRed a2.val).1 (mask4C useRed a2.val).2.1
            (mask4C useRed a2.val).2.2.1 (mask4C useRed a2.val).2.2.2 a0) 1 = false := by
          rw [hm2]; exact nat_beq_false_of_ne hc1
        simp only [Eval.P4Common.evalP4OneDir.go, hbq, Bool.false_eq_true, ↓reduceIte]
        rw [hih]
        simp [hc0]
  unfold evalP4OneDir p4DirSum
  simp only [forceListHead_eq]
  have hnb := nb_list_spec a1.val a1.isLt
  have hg := hgo (nb_list a1.val) 0 (fun x hx => ⟨hnb.2.1 x hx, (hnb.2.2 x (hnb.2.1 x hx)).mp hx⟩)
  simp only [zero_add] at hg
  rw [hg]
  exact sum_nb_list_eq_univ a1
    (fun a0 => C_of_bool useRed a0 a2 *
      ∑ s1 : Fin 40, ∑ s2 : Fin 40,
        (w89a a1 s1 * fwSum w89a Fb89a a1 a0 s1) * Fb89a a1 a2 s1 s2 *
        (w89a a2 s2 * ∑ a3 : Fin 192, C_of_bool useRed a0 a3 * C_of_bool useRed a1 a3 * fwSum w89a Fb89a a2 a3 s2))
    (fun a0 hf => by
      have hz : ∀ s1 : Fin 40, fwSum w89a Fb89a a1 a0 s1 = 0 := fun s1 =>
        Finset.sum_eq_zero (fun s2 _ => by rw [Fb89a_eq_zero_of_not_frac a1 a0 s1 s2 hf]; ring)
      simp [hz])

theorem evalP4Edge_spec (e : ℕ) (he : e < 1248) :
    let p := edgeEnds e
    let h := edgeEnds_spec e he
    let a : Fin 192 := ⟨p.1, Nat.lt_trans h.1 h.2.1⟩
    let b : Fin 192 := ⟨p.2, h.2.1⟩
    evalP4Edge e = (p4DirSum false a b + p4DirSum false b a, p4DirSum true a b + p4DirSum true b a) := by
  have hee := edgeEnds_spec e he
  let a : Fin 192 := ⟨(edgeEnds e).1, Nat.lt_trans hee.1 hee.2.1⟩
  let b : Fin 192 := ⟨(edgeEnds e).2, hee.2.1⟩
  have hcert := all_blocks_certified e he
  have hsp := certBlockFull_spec _ _ (W_q_spec a.val a.isLt).1 (W_q_spec b.val b.isLt).1 _ _ _ _ _ _ _ hcert
  have hFfwd : ∀ s1 s2 : Fin 40, Fb89a a b s1 s2 = spLookup ((spBlock e)[s1.val]!) s2.val := fun s1 s2 => by
    simp [Fb89a, hee.2.2.1, hee.1, hee.2.2.2.1, a, b]
  have hFrev : ∀ s1 s2 : Fin 40, Fb89a b a s1 s2 = spLookup ((spBlock e)[s2.val]!) s1.val := fun s1 s2 => by
    rw [Fb89a_symm b a s1 s2, hFfwd s2 s1]
  unfold evalP4Edge
  dsimp only
  rw [evalP4OneDir_spec false false a b (spBlock e) hsp.1 hsp.2.2.2.2.2.2.2.1 (fun s1 s2 => by simpa using hFfwd s1 s2),
      evalP4OneDir_spec false true b a (spBlock e) hsp.1 hsp.2.2.2.2.2.2.2.1 (fun s1 s2 => by simpa using hFrev s1 s2),
      evalP4OneDir_spec true false a b (spBlock e) hsp.1 hsp.2.2.2.2.2.2.2.1 (fun s1 s2 => by simpa using hFfwd s1 s2),
      evalP4OneDir_spec true true b a (spBlock e) hsp.1 hsp.2.2.2.2.2.2.2.1 (fun s1 s2 => by simpa using hFrev s1 s2)]
  rfl

lemma evalP4List_spec :
    ∀ (es : List ℕ) (ab ar : ℕ),
      evalP4List es (ab, ar) =
        (ab + (es.map (fun e => (evalP4Edge e).1)).sum,
         ar + (es.map (fun e => (evalP4Edge e).2)).sum)
  | [], ab, ar => by simp [evalP4List]
  | e :: es, ab, ar => by
    simp only [evalP4List, List.map_cons, List.sum_cons, nat_add_eq]
    rw [evalP4List_spec es]
    apply Prod.ext <;> dsimp only <;> ring

theorem subgraphSum_repP4_eq_evalP4List (useRed : Bool) :
    subgraphSum w89a (C_of_bool useRed) Fb89a repP4 =
      ((List.range 1248).map (fun e => if useRed then (evalP4Edge e).2 else (evalP4Edge e).1)).sum := by
  rw [subgraphSum_repP4 w89a (C_of_bool useRed) Fb89a Fb89a_symm]
  have h1 : ∑ a1 : Fin 192, ∑ a2 : Fin 192, p4DirSum useRed a1 a2 =
      ∑ a1 : Fin 192, ∑ a2 ∈ Finset.univ.filter (fun a2 => a1 < a2),
        (p4DirSum useRed a1 a2 + p4DirSum useRed a2 a1) := by
    let g (a1 a2 : Fin 192) : ℕ := p4DirSum useRed a1 a2 + p4DirSum useRed a2 a1
    have hgsym : ∀ a1 a2, g a1 a2 = g a2 a1 := fun a1 a2 => Nat.add_comm _ _
    have hgirr : ∀ a, g a a = 0 := fun a => by
      have hf := ((macro_graph_props a.val a.val a.isLt a.isLt).2.2.1 rfl).1
      simp [g, p4DirSum, Fb89a_eq_zero_of_not_frac a a _ _ hf]
    have hdouble : 2 * ∑ a1 : Fin 192, ∑ a2 : Fin 192, p4DirSum useRed a1 a2 =
        ∑ a1 : Fin 192, ∑ a2 : Fin 192, g a1 a2 := by
      simp only [g, Finset.sum_add_distrib]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      ring
    have hord := sum_fin2_irrefl_symm g hgsym hgirr
    rw [hord] at hdouble
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hdouble
  change ∑ a1 : Fin 192, ∑ a2 : Fin 192, p4DirSum useRed a1 a2 = _
  rw [h1, ← sum_edgeIds_eq_ordered_frac (fun a1 a2 => p4DirSum useRed a1 a2 + p4DirSum useRed a2 a1)
      (fun a1 a2 hf => by
        have hf' : isFrac a2.val a1.val = false := by
          rw [← (macro_graph_props a1.val a2.val a1.isLt a2.isLt).2.1]; exact hf
        simp [p4DirSum, Fb89a_eq_zero_of_not_frac a1 a2 _ _ hf, Fb89a_eq_zero_of_not_frac a2 a1 _ _ hf'])]
  have hlist : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ e ∈ Finset.range n, f e := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hlist]
  apply Finset.sum_congr rfl; intro e he
  have hee := edgeEnds_spec e (Finset.mem_range.mp he)
  have h192 : (edgeEnds e).1 < 192 ∧ (edgeEnds e).2 < 192 := ⟨Nat.lt_trans hee.1 hee.2.1, hee.2.1⟩
  have hev := evalP4Edge_spec e (Finset.mem_range.mp he)
  simp only [h192, and_self, dite_true, hev]
  cases useRed <;> rfl

end RamseyK4Certs
