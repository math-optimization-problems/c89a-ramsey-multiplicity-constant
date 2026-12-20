module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
import RamseyK4Certs.Eval.C4RedShard02
import RamseyK4Certs.Eval.C4RedShard03
import RamseyK4Certs.Eval.C4RedShard04
import RamseyK4Certs.Eval.C4RedShard05


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators

def edgeFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

abbrev EdgeColoring (n : ℕ) := (Fin n × Fin n) → Bool

def isMonoRed (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = true

def isMonoBlue (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = false

instance instDecidableIsMonoRed (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) :
    Decidable (isMonoRed n c s) :=
  inferInstanceAs (Decidable (∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = true))

instance instDecidableIsMonoBlue (n : ℕ) (c : EdgeColoring n) (s : Finset (Fin n)) :
    Decidable (isMonoBlue n c s) :=
  inferInstanceAs (Decidable (∀ a ∈ s, ∀ b ∈ s, a < b → c (a, b) = false))

def monoK4Count (n : ℕ) (c : EdgeColoring n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard 4).sum fun s =>
    (if isMonoRed n c s then 1 else 0) + (if isMonoBlue n c s then 1 else 0)

noncomputable def minMonoK4 (n : ℕ) : ℕ :=
  sInf (Set.range (monoK4Count n))

noncomputable def ramseyMultiplicityK4 : ℝ :=
  Filter.limsup (fun n : ℕ => (minMonoK4 n : ℝ) / (Nat.choose n 4 : ℝ)) Filter.atTop

def totalWeight {M : ℕ} (w : Fin M → ℕ) : ℕ :=
  ∑ i : Fin M, w i

def weightedGraphonK4Density {M : ℕ} (w : Fin M → ℕ) (W : Fin M → Fin M → ℚ) : ℚ :=
  (∑ u : Fin 4 → Fin M,
      (∏ i : Fin 4, (w (u i) : ℚ)) *
      (((edgeFinset 4).prod fun e => W (u e.1) (u e.2)) +
       ((edgeFinset 4).prod fun e => 1 - W (u e.1) (u e.2)))) / (totalWeight w : ℚ) ^ 4

private def coloringWeight {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (f : Fin n → Fin M) (c : edgeFinset n → Bool) : ℚ :=
  ∏ e : edgeFinset n, if c e then W (f e.1.1) (f e.1.2) else (1 - W (f e.1.1) (f e.1.2))

private def assignWeight {M n : ℕ} (w : Fin M → ℕ) (f : Fin n → Fin M) : ℚ :=
  ∏ v : Fin n, (w (f v) : ℚ)

private lemma assignWeight_nonneg {M n : ℕ} (w : Fin M → ℕ) (f : Fin n → Fin M) :
    0 ≤ assignWeight w f := by
  apply Finset.prod_nonneg
  intro v _
  exact Nat.cast_nonneg _

private lemma sum_assignWeight {M n : ℕ} (w : Fin M → ℕ) :
    ∑ f : Fin n → Fin M, assignWeight w f = (totalWeight w : ℚ) ^ n := by
  unfold assignWeight totalWeight
  have h := (Fintype.prod_sum (fun (_ : Fin n) (i : Fin M) => (w i : ℚ))).symm
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_sum]

private lemma coloringWeight_nonneg {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x y, W x y ≤ 1)
    (f : Fin n → Fin M) (c : edgeFinset n → Bool) :
    0 ≤ coloringWeight W f c := by
  apply Finset.prod_nonneg
  intro e _
  by_cases hc : c e = true
  · simp [hc, hW0]
  · simp [hc]; linarith [hW1 (f e.1.1) (f e.1.2)]

private lemma sum_coloringWeight {M n : ℕ} (W : Fin M → Fin M → ℚ) (f : Fin n → Fin M) :
    ∑ c : (edgeFinset n → Bool), coloringWeight W f c = 1 := by
  unfold coloringWeight
  have h := (Fintype.prod_sum (fun (e : edgeFinset n) (b : Bool) =>
    if b then W (f e.1.1) (f e.1.2) else (1 - W (f e.1.1) (f e.1.2)))).symm
  rw [h]
  apply Finset.prod_eq_one
  intro e _
  simp

private def extendColoring {n : ℕ} (c : edgeFinset n → Bool) : EdgeColoring n :=
  fun p => if h : p ∈ edgeFinset n then c ⟨p, h⟩ else false

private lemma isMonoRed_extend_iff {n : ℕ} (c : edgeFinset n → Bool) (s : Finset (Fin n)) :
    isMonoRed n (extendColoring c) s ↔
      ∀ e : edgeFinset n, e.1.1 ∈ s → e.1.2 ∈ s → c e = true := by
  constructor
  · intro h e h1 h2
    have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have := h e.1.1 h1 e.1.2 h2 hlt
    simpa [extendColoring, e.2] using this
  · intro h a ha b hb hab
    have hmem : (a, b) ∈ edgeFinset n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    simpa [extendColoring, hmem] using h ⟨(a, b), hmem⟩ ha hb

private lemma isMonoBlue_extend_iff {n : ℕ} (c : edgeFinset n → Bool) (s : Finset (Fin n)) :
    isMonoBlue n (extendColoring c) s ↔
      ∀ e : edgeFinset n, e.1.1 ∈ s → e.1.2 ∈ s → c e = false := by
  constructor
  · intro h e h1 h2
    have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have := h e.1.1 h1 e.1.2 h2 hlt
    simpa [extendColoring, e.2] using this
  · intro h a ha b hb hab
    have hmem : (a, b) ∈ edgeFinset n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    simpa [extendColoring, hmem] using h ⟨(a, b), hmem⟩ ha hb

private lemma sum_coloringWeight_monoRed {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (f : Fin n → Fin M) (s : Finset (Fin n)) :
    ∑ c : (edgeFinset n → Bool),
        coloringWeight W f c * (if isMonoRed n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), W (f e.1) (f e.2) := by
  have hterm : ∀ c : (edgeFinset n → Bool),
      coloringWeight W f c * (if isMonoRed n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e : edgeFinset n,
        (if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if c e then W (f e.1.1) (f e.1.2) else 0)
         else (if c e then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) := by
    intro c
    by_cases hm : isMonoRed n (extendColoring c) s
    · rw [ite_eq_left hm, mul_one]
      unfold coloringWeight
      apply Finset.prod_congr rfl
      intro e _
      by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s
      · have ht : c e = true := (isMonoRed_extend_iff c s).mp hm e hs.1 hs.2
        simp [hs, ht]
      · simp [hs]
    · rw [ite_eq_right hm, mul_zero]
      rw [isMonoRed_extend_iff] at hm
      push Not at hm
      rcases hm with ⟨e0, h1, h2, hne⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e0)
      have hf : c e0 = false := Bool.eq_false_iff.mpr hne
      simp [h1, h2, hf]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (e : edgeFinset n) (b : Bool) =>
    if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then W (f e.1.1) (f e.1.2) else 0)
    else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2)))).symm
  rw [hps]
  have hfactor : ∀ e : edgeFinset n,
      (∑ b : Bool,
        if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then W (f e.1.1) (f e.1.2) else 0)
        else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) =
      if e.1.1 ∈ s ∧ e.1.2 ∈ s then W (f e.1.1) (f e.1.2) else 1 := by
    intro e
    by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s <;> simp [hs]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨⟨p, hp'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_coloringWeight_monoBlue {M n : ℕ} (W : Fin M → Fin M → ℚ)
    (f : Fin n → Fin M) (s : Finset (Fin n)) :
    ∑ c : (edgeFinset n → Bool),
        coloringWeight W f c * (if isMonoBlue n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), (1 - W (f e.1) (f e.2)) := by
  have hterm : ∀ c : (edgeFinset n → Bool),
      coloringWeight W f c * (if isMonoBlue n (extendColoring c) s then (1 : ℚ) else 0) =
      ∏ e : edgeFinset n,
        (if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if c e then 0 else 1 - W (f e.1.1) (f e.1.2))
         else (if c e then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) := by
    intro c
    by_cases hm : isMonoBlue n (extendColoring c) s
    · rw [ite_eq_left hm, mul_one]
      unfold coloringWeight
      apply Finset.prod_congr rfl
      intro e _
      by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s
      · have hf : c e = false := (isMonoBlue_extend_iff c s).mp hm e hs.1 hs.2
        simp [hs, hf]
      · simp [hs]
    · rw [ite_eq_right hm, mul_zero]
      rw [isMonoBlue_extend_iff] at hm
      push Not at hm
      rcases hm with ⟨e0, h1, h2, hne⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e0)
      have ht : c e0 = true := by cases h : c e0 <;> simp_all
      simp [h1, h2, ht]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (e : edgeFinset n) (b : Bool) =>
    if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then 0 else 1 - W (f e.1.1) (f e.1.2))
    else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2)))).symm
  rw [hps]
  have hfactor : ∀ e : edgeFinset n,
      (∑ b : Bool,
        if e.1.1 ∈ s ∧ e.1.2 ∈ s then (if b then 0 else 1 - W (f e.1.1) (f e.1.2))
        else (if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2))) =
      if e.1.1 ∈ s ∧ e.1.2 ∈ s then 1 - W (f e.1.1) (f e.1.2) else 1 := by
    intro e
    by_cases hs : e.1.1 ∈ s ∧ e.1.2 ∈ s <;> simp [hs]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨⟨p, hp'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_weighted_assignments_subset_prod {M n : ℕ}
    (w : Fin M → ℕ) (G : Fin M → Fin M → ℚ) (s : Finset (Fin n)) (hs : s.card = 4) :
    ∑ f : Fin n → Fin M,
        assignWeight w f *
        (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), G (f e.1) (f e.2)) =
      (totalWeight w : ℚ) ^ (n - 4) *
        ∑ u : Fin 4 → Fin M,
          (∏ i : Fin 4, (w (u i) : ℚ)) * (∏ e ∈ edgeFinset 4, G (u e.1) (u e.2)) := by
  let emb : Fin 4 ≃o s := s.orderIsoOfFin hs
  have hprod : ∀ f : Fin n → Fin M,
      (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), G (f e.1) (f e.2)) =
      ∏ e ∈ edgeFinset 4, G (f (emb e.1).1) (f (emb e.2).1) := by
    intro f
    symm
    refine Finset.prod_bij (fun e _ => ((emb e.1).1, (emb e.2).1)) ?_ ?_ ?_ ?_
    · intro e he
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      have hlt' : (emb e.1).1 < (emb e.2).1 := emb.strictMono hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩,
        (emb e.1).2, (emb e.2).2⟩
    · intro a _ b _ h
      have h1 : emb a.1 = emb b.1 := Subtype.ext (Prod.mk.inj h).1
      have h2 : emb a.2 = emb b.2 := Subtype.ext (Prod.mk.inj h).2
      exact Prod.ext (emb.injective h1) (emb.injective h2)
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp1.1).2
      let i1 := emb.symm ⟨p.1, hp1.2.1⟩
      let i2 := emb.symm ⟨p.2, hp1.2.2⟩
      have hi : i1 < i2 := emb.symm.strictMono hlt
      refine ⟨(i1, i2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
      ext <;> simp [i1, i2]
    · intro _ _; rfl
  have hwt : ∀ f : Fin n → Fin M,
      assignWeight w f =
        (∏ i : Fin 4, (w (f (emb i).1) : ℚ)) *
        (∏ x : {x : Fin n // x ∉ s}, (w (f x.1) : ℚ)) := by
    intro f
    unfold assignWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin n => v ∈ s)]
    congr 1
    · symm
      refine Finset.prod_bij (fun i _ => (emb i).1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (emb i).2⟩
      · intro i _ j _ h; exact emb.injective (Subtype.ext h)
      · intro v hv
        have hvs : v ∈ s := (Finset.mem_filter.mp hv).2
        refine ⟨emb.symm ⟨v, hvs⟩, Finset.mem_univ _, ?_⟩
        simp
      · intro _ _; rfl
    · symm
      refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv
        have hvn : v ∉ s := (Finset.mem_filter.mp hv).2
        exact ⟨⟨v, hvn⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
  let eSplit : (Fin n → Fin M) ≃ (Fin 4 → Fin M) × ({x : Fin n // x ∉ s} → Fin M) :=
    { toFun := fun f => (fun i => f (emb i).1, fun x => f x.1)
      invFun := fun p x => if hx : x ∈ s then p.1 (emb.symm ⟨x, hx⟩) else p.2 ⟨x, hx⟩
      left_inv := fun f => by
        funext x; by_cases hx : x ∈ s <;> simp [hx]
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [(emb i).2]
        · simp [i.2] }
  have hterm : ∀ f : Fin n → Fin M,
      assignWeight w f *
        (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), G (f e.1) (f e.2)) =
      ((∏ i : Fin 4, (w (f (emb i).1) : ℚ)) *
        (∏ e ∈ edgeFinset 4, G (f (emb e.1).1) (f (emb e.2).1))) *
      (∏ x : {x : Fin n // x ∉ s}, (w (f x.1) : ℚ)) := by
    intro f
    rw [hwt f, hprod f]
    ring
  simp_rw [hterm]
  have heq := Fintype.sum_equiv eSplit
      (fun f =>
        ((∏ i : Fin 4, (w (f (emb i).1) : ℚ)) *
          (∏ e ∈ edgeFinset 4, G (f (emb e.1).1) (f (emb e.2).1))) *
        (∏ x : {x : Fin n // x ∉ s}, (w (f x.1) : ℚ)))
      (fun p =>
        ((∏ i : Fin 4, (w (p.1 i) : ℚ)) *
          (∏ e ∈ edgeFinset 4, G (p.1 e.1) (p.1 e.2))) *
        (∏ x : {x : Fin n // x ∉ s}, (w (p.2 x) : ℚ)))
      (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have hrest :
      (∑ v : ({x : Fin n // x ∉ s} → Fin M), ∏ x : {x : Fin n // x ∉ s}, (w (v x) : ℚ)) =
        (totalWeight w : ℚ) ^ (n - 4) := by
    have hps := (Fintype.prod_sum (fun (_ : {x : Fin n // x ∉ s}) (i : Fin M) => (w i : ℚ))).symm
    rw [hps, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card {x : Fin n // x ∉ s} = n - 4 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hs, Fintype.card_fin]
    rw [hcard]
    unfold totalWeight
    rw [Nat.cast_sum]
  simp_rw [hrest, ← Finset.sum_mul, mul_comm]

theorem exists_coloring_le_weightedGraphonK4Density {M : ℕ}
    (w : Fin M → ℕ) (hw : 0 < totalWeight w)
    (W : Fin M → Fin M → ℚ)
    (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x y, W x y ≤ 1)
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ c : EdgeColoring n,
      (monoK4Count n c : ℚ) ≤ (Nat.choose n 4 : ℚ) * weightedGraphonK4Density w W := by
  have hWpos : (0 : ℚ) < (totalWeight w : ℚ) := Nat.cast_pos.mpr hw
  have hExp :
      ∑ f : Fin n → Fin M, ∑ c : (edgeFinset n → Bool),
          assignWeight w f * coloringWeight W f c * (monoK4Count n (extendColoring c) : ℚ) =
        (totalWeight w : ℚ) ^ n * ((Nat.choose n 4 : ℚ) * weightedGraphonK4Density w W) := by
    have h1 : ∀ f : Fin n → Fin M,
        ∑ c : (edgeFinset n → Bool),
            assignWeight w f * coloringWeight W f c * (monoK4Count n (extendColoring c) : ℚ) =
        assignWeight w f *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
          ((∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), W (f e.1) (f e.2)) +
           (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), (1 - W (f e.1) (f e.2)))) := by
      intro f
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      unfold monoK4Count
      simp_rw [Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
               Finset.mul_sum, mul_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_add_distrib, sum_coloringWeight_monoRed, sum_coloringWeight_monoBlue]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
        ∑ f : Fin n → Fin M,
          assignWeight w f *
          ((∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), W (f e.1) (f e.2)) +
           (∏ e ∈ (edgeFinset n).filter (fun p => p.1 ∈ s ∧ p.2 ∈ s), (1 - W (f e.1) (f e.2)))) =
        (totalWeight w : ℚ) ^ (n - 4) *
          (∑ u : Fin 4 → Fin M,
            (∏ i : Fin 4, (w (u i) : ℚ)) *
            (((edgeFinset 4).prod fun e => W (u e.1) (u e.2)) +
             ((edgeFinset 4).prod fun e => 1 - W (u e.1) (u e.2)))) := by
      intro s hs
      have hcard : s.card = 4 := (Finset.mem_powersetCard.mp hs).2
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,
          sum_weighted_assignments_subset_prod w W s hcard,
          sum_weighted_assignments_subset_prod w (fun x y => 1 - W x y) s hcard,
          ← mul_add, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    unfold weightedGraphonK4Density
    have hpow : (totalWeight w : ℚ) ^ n = (totalWeight w : ℚ) ^ (n - 4) * (totalWeight w : ℚ) ^ 4 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have hW4 : (totalWeight w : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hWpos)
    rw [hpow]
    field_simp [hW4]
  have hMass :
      ∑ f : Fin n → Fin M, ∑ c : (edgeFinset n → Bool),
          assignWeight w f * coloringWeight W f c = (totalWeight w : ℚ) ^ n := by
    simp_rw [← Finset.mul_sum, sum_coloringWeight, mul_one]
    exact sum_assignWeight w
  by_contra hAll
  push Not at hAll
  have hStrict :
      (totalWeight w : ℚ) ^ n * ((Nat.choose n 4 : ℚ) * weightedGraphonK4Density w W) <
      ∑ f : Fin n → Fin M, ∑ c : (edgeFinset n → Bool),
          assignWeight w f * coloringWeight W f c * (monoK4Count n (extendColoring c) : ℚ) := by
    rw [← hMass, Finset.sum_mul]
    have hle : ∀ f : Fin n → Fin M,
        (∑ c : (edgeFinset n → Bool), assignWeight w f * coloringWeight W f c) *
          ((Nat.choose n 4 : ℚ) * weightedGraphonK4Density w W) ≤
        ∑ c : (edgeFinset n → Bool),
          assignWeight w f * coloringWeight W f c * (monoK4Count n (extendColoring c) : ℚ) := by
      intro f
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hAll (extendColoring c)))
        (mul_nonneg (assignWeight_nonneg w f) (coloringWeight_nonneg W hW0 hW1 f c))
    have hf0_ex : ∃ f0 : Fin n → Fin M, 0 < assignWeight w f0 := by
      by_contra hno
      push Not at hno
      have hle0 : ∑ f : Fin n → Fin M, assignWeight w f ≤ 0 :=
        Finset.sum_nonpos (fun f _ => hno f)
      rw [sum_assignWeight] at hle0
      have hposn : (0 : ℚ) < (totalWeight w : ℚ) ^ n := pow_pos hWpos n
      linarith
    rcases hf0_ex with ⟨f0, hf0⟩
    apply Finset.sum_lt_sum (fun f _ => hle f)
    refine ⟨f0, Finset.mem_univ f0, ?_⟩
    rw [Finset.sum_mul]
    have hc0_ex : ∃ c0 : (edgeFinset n → Bool), 0 < coloringWeight W f0 c0 := by
      by_contra hno
      push Not at hno
      have hle0 : ∑ c : (edgeFinset n → Bool), coloringWeight W f0 c ≤ 0 :=
        Finset.sum_nonpos (fun c _ => hno c)
      rw [sum_coloringWeight] at hle0
      norm_num at hle0
    rcases hc0_ex with ⟨c0, hc0⟩
    apply Finset.sum_lt_sum
    · intro c _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hAll (extendColoring c)))
        (mul_nonneg (assignWeight_nonneg w f0) (coloringWeight_nonneg W hW0 hW1 f0 c))
    · exact ⟨c0, Finset.mem_univ c0,
        mul_lt_mul_of_pos_left (hAll (extendColoring c0)) (mul_pos hf0 hc0)⟩
  linarith

theorem ramseyMultiplicityK4_le_of_weighted_graphon {M : ℕ}
    (w : Fin M → ℕ) (hw : 0 < totalWeight w)
    (W : Fin M → Fin M → ℚ)
    (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x y, W x y ≤ 1) :
    ramseyMultiplicityK4 ≤ (weightedGraphonK4Density w W : ℝ) := by
  unfold ramseyMultiplicityK4
  apply Filter.limsup_le_of_le
  · refine ⟨0, fun a ha => ?_⟩
    rcases Filter.eventually_atTop.mp (Filter.eventually_map.mp ha) with ⟨N, hN⟩
    have h0 : (0 : ℝ) ≤ (minMonoK4 N : ℝ) / (Nat.choose N 4 : ℝ) := by positivity
    exact le_trans h0 (hN N le_rfl)
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn => ?_⟩
    rcases exists_coloring_le_weightedGraphonK4Density w hw W hW0 hW1 n hn with ⟨c, hc⟩
    have hmin : minMonoK4 n ≤ monoK4Count n c :=
      Nat.sInf_le ⟨c, rfl⟩
    have hch_pos : (0 : ℝ) < (Nat.choose n 4 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hmin_r : (minMonoK4 n : ℝ) ≤ (monoK4Count n c : ℝ) := Nat.cast_le.mpr hmin
    have hc_r : (monoK4Count n c : ℝ) ≤ (Nat.choose n 4 : ℝ) * (weightedGraphonK4Density w W : ℝ) := by
      exact_mod_cast hc
    rw [div_le_iff₀ hch_pos]
    linarith

def k4NumInt {M : ℕ} (w : Fin M → ℕ) (A : Fin M → Fin M → ℤ) : ℤ :=
  ∑ u : Fin 4 → Fin M,
    (∏ i : Fin 4, (w (u i) : ℤ)) * (∏ e ∈ edgeFinset 4, A (u e.1) (u e.2))

lemma edgeFinset4_card : (edgeFinset 4).card = 6 := by decide

theorem weightedGraphonK4Density_eq_int_div {M : ℕ}
    (w : Fin M → ℕ) (D : ℕ) (hD : 0 < D) (P : Fin M → Fin M → ℤ) :
    weightedGraphonK4Density w (fun i j => (P i j : ℚ) / (D : ℚ)) =
      ((k4NumInt w P + k4NumInt w (fun i j => (D : ℤ) - P i j) : ℤ) : ℚ) /
        ((totalWeight w : ℚ) ^ 4 * (D : ℚ) ^ 6) := by
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hD6 : (D : ℚ) ^ 6 ≠ 0 := pow_ne_zero 6 hDne
  have h1 : ∀ u : Fin 4 → Fin M,
      (∏ e ∈ edgeFinset 4, (P (u e.1) (u e.2) : ℚ) / (D : ℚ)) =
        ((∏ e ∈ edgeFinset 4, P (u e.1) (u e.2) : ℤ) : ℚ) / (D : ℚ) ^ 6 := by
    intro u
    rw [Finset.prod_div_distrib, Finset.prod_const, edgeFinset4_card, Int.cast_prod]
  have h2 : ∀ u : Fin 4 → Fin M,
      (∏ e ∈ edgeFinset 4, (1 - (P (u e.1) (u e.2) : ℚ) / (D : ℚ))) =
        ((∏ e ∈ edgeFinset 4, ((D : ℤ) - P (u e.1) (u e.2)) : ℤ) : ℚ) / (D : ℚ) ^ 6 := by
    intro u
    have hsub : ∀ e ∈ edgeFinset 4,
        1 - (P (u e.1) (u e.2) : ℚ) / (D : ℚ) =
          (((D : ℤ) - P (u e.1) (u e.2) : ℤ) : ℚ) / (D : ℚ) := by
      intro e _
      push_cast
      field_simp [hDne]
    rw [Finset.prod_congr rfl hsub, Finset.prod_div_distrib, Finset.prod_const,
        edgeFinset4_card, Int.cast_prod]
  unfold weightedGraphonK4Density k4NumInt
  simp_rw [h1, h2]
  have hsum :
      (∑ u : Fin 4 → Fin M,
        (∏ i : Fin 4, (w (u i) : ℚ)) *
        (((∏ e ∈ edgeFinset 4, P (u e.1) (u e.2) : ℤ) : ℚ) / (D : ℚ) ^ 6 +
         ((∏ e ∈ edgeFinset 4, ((D : ℤ) - P (u e.1) (u e.2)) : ℤ) : ℚ) / (D : ℚ) ^ 6)) =
      (((∑ u : Fin 4 → Fin M,
          (∏ i : Fin 4, (w (u i) : ℤ)) * (∏ e ∈ edgeFinset 4, P (u e.1) (u e.2))) +
        (∑ u : Fin 4 → Fin M,
          (∏ i : Fin 4, (w (u i) : ℤ)) *
            (∏ e ∈ edgeFinset 4, ((D : ℤ) - P (u e.1) (u e.2)))) : ℤ) : ℚ) / (D : ℚ) ^ 6 := by
    rw [Int.cast_add, Int.cast_sum, Int.cast_sum, ← Finset.sum_add_distrib,
        div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    push_cast
    ring
  rw [hsum, div_div, mul_comm ((D : ℚ) ^ 6)]

end RamseyK4Certs
