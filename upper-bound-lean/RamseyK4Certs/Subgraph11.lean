module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Ring
public import RamseyK4Certs.WeightedGraphonDef
import RamseyK4Certs.KernelSoundnessBlocks


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators

def blockEquiv (n q : ℕ) (hq : 0 < q) : Fin (n * q) ≃ Fin n × Fin q where
  toFun k := (⟨k.val / q, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm n q))⟩,
              ⟨k.val % q, Nat.mod_lt _ hq⟩)
  invFun p := ⟨p.1.val * q + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hmul : (p.1.val + 1) * q ≤ n * q := Nat.mul_le_mul_right q h1
    have hlin : p.1.val * q + q = (p.1.val + 1) * q := by ring
    omega⟩
  left_inv k := by
    ext
    simp only
    exact Nat.div_add_mod' k.val q
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨s, hs⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [mul_comm a q, Nat.mul_add_div hq, Nat.div_eq_of_lt hs, add_zero]
    · rw [mul_comm a q, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

def normEdge (i j : Fin 4) : Fin 4 × Fin 4 :=
  if i < j then (i, j) else (j, i)

def permEdge (π : Equiv.Perm (Fin 4)) (e : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  normEdge (π e.1) (π e.2)

private lemma permEdge_mem {π : Equiv.Perm (Fin 4)} {e : Fin 4 × Fin 4}
    (he : e ∈ edgeFinset 4) : permEdge π e ∈ edgeFinset 4 := by
  have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
  have hne : π e.1 ≠ π e.2 := fun h => ne_of_lt hlt (π.injective h)
  unfold permEdge normEdge
  split_ifs with h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  · have hlt' : π e.2 < π e.1 := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩

private lemma permEdge_injOn (π : Equiv.Perm (Fin 4)) :
    Set.InjOn (permEdge π) (edgeFinset 4 : Set (Fin 4 × Fin 4)) := by
  intro e1 he1 e2 he2 h
  have h1 : e1.1 < e1.2 := (Finset.mem_filter.mp he1).2
  have h2 : e2.1 < e2.2 := (Finset.mem_filter.mp he2).2
  unfold permEdge normEdge at h
  split_ifs at h with c1 c2 c2
  · exact Prod.ext (π.injective (Prod.mk.inj h).1) (π.injective (Prod.mk.inj h).2)
  · have ha : e1.1 = e2.2 := π.injective (Prod.mk.inj h).1
    have hb : e1.2 = e2.1 := π.injective (Prod.mk.inj h).2
    omega
  · have ha : e1.2 = e2.1 := π.injective (Prod.mk.inj h).1
    have hb : e1.1 = e2.2 := π.injective (Prod.mk.inj h).2
    omega
  · exact Prod.ext (π.injective (Prod.mk.inj h).2) (π.injective (Prod.mk.inj h).1)

private lemma permEdge_eval_symm {α : Type*} {G : α → α → ℕ}
    (hG : ∀ x y, G x y = G y x) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → α) (e : Fin 4 × Fin 4) :
    G (u (permEdge π e).1) (u (permEdge π e).2) = G (u (π e.1)) (u (π e.2)) := by
  unfold permEdge normEdge
  split_ifs
  · rfl
  · exact hG _ _

def subgraphSum {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (S : Finset (Fin 4 × Fin 4)) : ℕ :=
  ∑ a : Fin 4 → Fin n, ∑ s : Fin 4 → Fin q,
    (∏ i : Fin 4, w (a i) (s i)) *
    (∏ e ∈ edgeFinset 4 \ S, C (a e.1) (a e.2)) *
    (∏ e ∈ S, F (a e.1) (a e.2) (s e.1) (s e.2))

theorem subgraphSum_perm {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (hC : ∀ a b, C a b = C b a)
    (F : Fin n → Fin n → Fin q → Fin q → ℕ) (hF : ∀ a b s t, F a b s t = F b a t s)
    (S : Finset (Fin 4 × Fin 4)) (hS : S ⊆ edgeFinset 4) (π : Equiv.Perm (Fin 4)) :
    subgraphSum w C F (S.image (permEdge π)) = subgraphSum w C F S := by
  unfold subgraphSum
  let eA : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) := Equiv.arrowCongr π.symm (Equiv.refl _)
  let eS : (Fin 4 → Fin q) ≃ (Fin 4 → Fin q) := Equiv.arrowCongr π.symm (Equiv.refl _)
  refine Fintype.sum_equiv eA _ _ (fun a => ?_)
  refine Fintype.sum_equiv eS _ _ (fun s => ?_)
  have hEa : ∀ i : Fin 4, eA a i = a (π i) := fun _ => rfl
  have hEs : ∀ i : Fin 4, eS s i = s (π i) := fun _ => rfl
  have hwt : (∏ i : Fin 4, w (a i) (s i)) = ∏ i : Fin 4, w (a (π i)) (s (π i)) :=
    (Equiv.prod_comp π (fun i => w (a i) (s i))).symm
  have hFprod :
      (∏ e ∈ S.image (permEdge π), F (a e.1) (a e.2) (s e.1) (s e.2)) =
      ∏ e ∈ S, F (a (π e.1)) (a (π e.2)) (s (π e.1)) (s (π e.2)) := by
    rw [Finset.prod_image (fun x hx y hy hxy => permEdge_injOn π (hS hx) (hS hy) hxy)]
    apply Finset.prod_congr rfl
    intro e _
    unfold permEdge normEdge
    split_ifs
    · rfl
    · exact hF _ _ _ _
  have himg_all : (edgeFinset 4).image (permEdge π) = edgeFinset 4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      exact permEdge_mem he
    · rw [Finset.card_image_of_injOn (permEdge_injOn π)]
  have hdiff : edgeFinset 4 \ S.image (permEdge π) = (edgeFinset 4 \ S).image (permEdge π) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hnot⟩
      have hx' : x ∈ (edgeFinset 4).image (permEdge π) := by rw [himg_all]; exact hx
      rcases Finset.mem_image.mp hx' with ⟨e, he, rfl⟩
      refine ⟨e, ⟨he, fun heS => hnot ⟨e, heS, rfl⟩⟩, rfl⟩
    · rintro ⟨e, ⟨he, hnot⟩, rfl⟩
      refine ⟨permEdge_mem he, ?_⟩
      rintro ⟨e', he', heq⟩
      have : e' = e := permEdge_injOn π (hS he') he heq
      exact hnot (this ▸ he')
  have hCprod :
      (∏ e ∈ edgeFinset 4 \ S.image (permEdge π), C (a e.1) (a e.2)) =
      ∏ e ∈ edgeFinset 4 \ S, C (a (π e.1)) (a (π e.2)) := by
    rw [hdiff, Finset.prod_image (fun x hx y hy hxy =>
      permEdge_injOn π (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) hxy)]
    apply Finset.prod_congr rfl
    intro e _
    exact permEdge_eval_symm hC π a e
  simp only [hEa, hEs]
  rw [hwt, hCprod, hFprod]


def e01 : Fin 4 × Fin 4 := (0, 1)
def e02 : Fin 4 × Fin 4 := (0, 2)
def e03 : Fin 4 × Fin 4 := (0, 3)
def e12 : Fin 4 × Fin 4 := (1, 2)
def e13 : Fin 4 × Fin 4 := (1, 3)
def e23 : Fin 4 × Fin 4 := (2, 3)

def repEmpty : Finset (Fin 4 × Fin 4) := ∅
def repK2    : Finset (Fin 4 × Fin 4) := {e01}
def rep2K2   : Finset (Fin 4 × Fin 4) := {e01, e23}
def repP3    : Finset (Fin 4 × Fin 4) := {e01, e12}
def repK13   : Finset (Fin 4 × Fin 4) := {e01, e02, e03}
def repP4    : Finset (Fin 4 × Fin 4) := {e01, e12, e23}
def repK3    : Finset (Fin 4 × Fin 4) := {e01, e02, e12}
def repC4    : Finset (Fin 4 × Fin 4) := {e01, e12, e23, e03}
def repPaw   : Finset (Fin 4 × Fin 4) := {e01, e02, e12, e23}
def repDiam  : Finset (Fin 4 × Fin 4) := {e01, e02, e12, e03, e23}
def repK4    : Finset (Fin 4 × Fin 4) := {e01, e02, e03, e12, e13, e23}

def edgeBit (e : Fin 4 × Fin 4) : ℕ :=
  if e = e01 then 0 else if e = e02 then 1 else if e = e03 then 2
  else if e = e12 then 3 else if e = e13 then 4 else 5

def maskSet (m : Fin 64) : Finset (Fin 4 × Fin 4) :=
  (edgeFinset 4).filter fun e => ((m.val >>> edgeBit e) % 2) == 1

def setMask (S : Finset (Fin 4 × Fin 4)) : Fin 64 :=
  ⟨(if e01 ∈ S then 1 else 0) + (if e02 ∈ S then 2 else 0) +
   (if e03 ∈ S then 4 else 0) + (if e12 ∈ S then 8 else 0) +
   (if e13 ∈ S then 16 else 0) + (if e23 ∈ S then 32 else 0),
   by split_ifs <;> omega⟩

private lemma edgeFinset4_eq_list :
    edgeFinset 4 = {e01, e02, e03, e12, e13, e23} := by decide

private lemma maskSet_sub (m : Fin 64) : maskSet m ⊆ edgeFinset 4 :=
  Finset.filter_subset _ _

private lemma setMask_maskSet : ∀ m : Fin 64, setMask (maskSet m) = m := by
  decide

private lemma bit6_extract :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let v := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
               (if b2 then 4 else 0) + (if b3 then 8 else 0) +
               (if b4 then 16 else 0) + (if b5 then 32 else 0)
      (((v >>> 0) % 2 == 1) = b0) ∧
      (((v >>> 1) % 2 == 1) = b1) ∧
      (((v >>> 2) % 2 == 1) = b2) ∧
      (((v >>> 3) % 2 == 1) = b3) ∧
      (((v >>> 4) % 2 == 1) = b4) ∧
      (((v >>> 5) % 2 == 1) = b5) := by
  decide

private lemma maskSet_setMask (S : Finset (Fin 4 × Fin 4)) (hS : S ⊆ edgeFinset 4) :
    maskSet (setMask S) = S := by
  have hb := bit6_extract
    (decide (e01 ∈ S)) (decide (e02 ∈ S)) (decide (e03 ∈ S))
    (decide (e12 ∈ S)) (decide (e13 ∈ S)) (decide (e23 ∈ S))
  have hv : (setMask S).val =
      (if decide (e01 ∈ S) then 1 else 0) + (if decide (e02 ∈ S) then 2 else 0) +
      (if decide (e03 ∈ S) then 4 else 0) + (if decide (e12 ∈ S) then 8 else 0) +
      (if decide (e13 ∈ S) then 16 else 0) + (if decide (e23 ∈ S) then 32 else 0) := by
    simp [setMask]
  rcases hb with ⟨h0, h1, h2, h3, h4, h5⟩
  ext e
  constructor
  · intro he
    have heE : e ∈ edgeFinset 4 := (Finset.mem_filter.mp he).1
    have hbit : (((setMask S).val >>> edgeBit e) % 2 == 1) = true := (Finset.mem_filter.mp he).2
    rw [hv] at hbit
    rw [edgeFinset4_eq_list] at heE
    simp only [Finset.mem_insert, Finset.mem_singleton] at heE
    rcases heE with rfl | rfl | rfl | rfl | rfl | rfl
    · have : edgeBit e01 = 0 := by decide
      rw [this, h0] at hbit; exact of_decide_eq_true hbit
    · have : edgeBit e02 = 1 := by decide
      rw [this, h1] at hbit; exact of_decide_eq_true hbit
    · have : edgeBit e03 = 2 := by decide
      rw [this, h2] at hbit; exact of_decide_eq_true hbit
    · have : edgeBit e12 = 3 := by decide
      rw [this, h3] at hbit; exact of_decide_eq_true hbit
    · have : edgeBit e13 = 4 := by decide
      rw [this, h4] at hbit; exact of_decide_eq_true hbit
    · have : edgeBit e23 = 5 := by decide
      rw [this, h5] at hbit; exact of_decide_eq_true hbit
  · intro he
    have heE : e ∈ edgeFinset 4 := hS he
    refine Finset.mem_filter.mpr ⟨heE, ?_⟩
    rw [hv]
    rw [edgeFinset4_eq_list] at heE
    simp only [Finset.mem_insert, Finset.mem_singleton] at heE
    rcases heE with rfl | rfl | rfl | rfl | rfl | rfl
    · have : edgeBit e01 = 0 := by decide
      rw [this, h0]; exact decide_eq_true he
    · have : edgeBit e02 = 1 := by decide
      rw [this, h1]; exact decide_eq_true he
    · have : edgeBit e03 = 2 := by decide
      rw [this, h2]; exact decide_eq_true he
    · have : edgeBit e12 = 3 := by decide
      rw [this, h3]; exact decide_eq_true he
    · have : edgeBit e13 = 4 := by decide
      rw [this, h4]; exact decide_eq_true he
    · have : edgeBit e23 = 5 := by decide
      rw [this, h5]; exact decide_eq_true he

private def maskClass (m : Fin 64) : Fin 11 :=
  match m.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | 5 => 3
  | 6 => 3
  | 7 => 4
  | 8 => 1
  | 9 => 3
  | 10 => 3
  | 11 => 6
  | 12 => 2
  | 13 => 5
  | 14 => 5
  | 15 => 8
  | 16 => 1
  | 17 => 3
  | 18 => 2
  | 19 => 5
  | 20 => 3
  | 21 => 6
  | 22 => 5
  | 23 => 8
  | 24 => 3
  | 25 => 4
  | 26 => 5
  | 27 => 8
  | 28 => 5
  | 29 => 8
  | 30 => 7
  | 31 => 9
  | 32 => 1
  | 33 => 2
  | 34 => 3
  | 35 => 5
  | 36 => 3
  | 37 => 5
  | 38 => 6
  | 39 => 8
  | 40 => 3
  | 41 => 5
  | 42 => 4
  | 43 => 8
  | 44 => 5
  | 45 => 7
  | 46 => 8
  | 47 => 9
  | 48 => 3
  | 49 => 5
  | 50 => 5
  | 51 => 7
  | 52 => 4
  | 53 => 8
  | 54 => 8
  | 55 => 9
  | 56 => 6
  | 57 => 8
  | 58 => 8
  | 59 => 9
  | 60 => 8
  | 61 => 9
  | 62 => 9
  | 63 => 10
  | _ => 0

private def maskPermFn (m : Fin 64) (i : Fin 4) : Fin 4 :=
  match m.val with
  | 0 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 1 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 2 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 3 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 4 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 5 => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  | 6 => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  | 7 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 8 => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3
  | 9 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 10 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 11 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 12 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 13 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
  | 14 => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0
  | 15 => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3
  | 16 => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  | 17 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 18 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 19 => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  | 20 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 21 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 22 => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  | 23 => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  | 24 => match i.val with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2
  | 25 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 26 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 27 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 28 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 29 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 30 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 31 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 32 => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  | 33 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 34 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 35 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 36 => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  | 37 => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  | 38 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 39 => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  | 40 => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2
  | 41 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 42 => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  | 43 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 44 => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  | 45 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 46 => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  | 47 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 48 => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1
  | 49 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 50 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 51 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 52 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
  | 53 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 54 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 55 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 56 => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2
  | 57 => match i.val with | 0 => 3 | 1 => 2 | 2 => 0 | _ => 1
  | 58 => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1
  | 59 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 60 => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2
  | 61 => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  | 62 => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  | 63 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | _ => i

private def maskPermInv (m : Fin 64) (i : Fin 4) : Fin 4 :=
  match m.val with
  | 0 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 1 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 2 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 3 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 4 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 5 => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  | 6 => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  | 7 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 8 => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  | 9 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 10 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 11 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 12 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 13 => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2
  | 14 => match i.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1
  | 15 => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  | 16 => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  | 17 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 18 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 19 => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3
  | 20 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 21 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 22 => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  | 23 => match i.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  | 24 => match i.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 0
  | 25 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 26 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 27 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 28 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 29 => match i.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  | 30 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 31 => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  | 32 => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  | 33 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 34 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 35 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 36 => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  | 37 => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  | 38 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 39 => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  | 40 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
  | 41 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 42 => match i.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3
  | 43 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 44 => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  | 45 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 46 => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  | 47 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | 48 => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0
  | 49 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 50 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 51 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 52 => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2
  | 53 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 54 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | 55 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  | 56 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
  | 57 => match i.val with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0
  | 58 => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0
  | 59 => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  | 60 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0
  | 61 => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  | 62 => match i.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  | 63 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  | _ => i

private lemma maskPerm_left : ∀ m : Fin 64, ∀ i : Fin 4, maskPermInv m (maskPermFn m i) = i := by
  decide

private lemma maskPerm_right : ∀ m : Fin 64, ∀ i : Fin 4, maskPermFn m (maskPermInv m i) = i := by
  decide

private def maskPerm (m : Fin 64) : Equiv.Perm (Fin 4) where
  toFun := maskPermFn m
  invFun := maskPermInv m
  left_inv := maskPerm_left m
  right_inv := maskPerm_right m

private def canonRep : Fin 11 → Finset (Fin 4 × Fin 4)
  | 0 => repEmpty
  | 1 => repK2
  | 2 => rep2K2
  | 3 => repP3
  | 4 => repK13
  | 5 => repP4
  | 6 => repK3
  | 7 => repC4
  | 8 => repPaw
  | 9 => repDiam
  | 10 => repK4

private def canonMask : Fin 11 → Fin 64
  | 0 => 0
  | 1 => 1
  | 2 => 33
  | 3 => 9
  | 4 => 7
  | 5 => 41
  | 6 => 11
  | 7 => 45
  | 8 => 43
  | 9 => 47
  | 10 => 63

private lemma maskSet_canonMask : ∀ k : Fin 11, maskSet (canonMask k) = canonRep k := by
  decide

private lemma maskPerm_maps_to_canon (m : Fin 64) :
    (maskSet m).image (permEdge (maskPerm m)) = canonRep (maskClass m) := by
  have hsub : (maskSet m).image (permEdge (maskPerm m)) ⊆ edgeFinset 4 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact permEdge_mem (maskSet_sub m he)
  rw [← maskSet_setMask _ hsub, ← maskSet_canonMask (maskClass m)]
  congr 1
  have hcheck : ∀ m : Fin 64,
      ∀ e ∈ edgeFinset 4,
        (e ∈ (maskSet m).image (permEdge (maskPerm m))) ↔ (e ∈ maskSet (canonMask (maskClass m))) := by
    decide
  apply Fin.ext
  have h1 := hcheck m e01 (by decide)
  have h2 := hcheck m e02 (by decide)
  have h3 := hcheck m e03 (by decide)
  have h4 := hcheck m e12 (by decide)
  have h5 := hcheck m e13 (by decide)
  have h6 := hcheck m e23 (by decide)
  have heq : setMask ((maskSet m).image (permEdge (maskPerm m))) = setMask (maskSet (canonMask (maskClass m))) := by
    unfold setMask
    apply Fin.ext; dsimp only
    simp only [h1, h2, h3, h4, h5, h6]
  rw [setMask_maskSet] at heq
  exact congrArg Fin.val heq

private lemma maskClass_cards :
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 0).card = 1) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 1).card = 6) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 2).card = 3) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 3).card = 12) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 4).card = 4) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 5).card = 12) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 6).card = 4) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 7).card = 3) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 8).card = 12) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 9).card = 6) ∧
    ((Finset.univ.filter fun m : Fin 64 => maskClass m = 10).card = 1) := by
  decide

private lemma mask_card_eq_canon (m : Fin 64) :
    (maskSet m).card = (canonRep (maskClass m)).card := by
  rw [← maskPerm_maps_to_canon m]
  symm
  exact Finset.card_image_of_injOn (fun x hx y hy h => permEdge_injOn _ (maskSet_sub m hx) (maskSet_sub m hy) h)

private lemma canon_edge_cards :
    repEmpty.card = 0 ∧ repK2.card = 1 ∧ rep2K2.card = 2 ∧ repP3.card = 2 ∧
    repK13.card = 3 ∧ repP4.card = 3 ∧ repK3.card = 3 ∧ repC4.card = 4 ∧
    repPaw.card = 4 ∧ repDiam.card = 5 ∧ repK4.card = 6 := by
  decide

theorem k4NumInt_block_expansion {n q : ℕ} (hq : 0 < q) (D : ℕ) (σ : ℤ)
    (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (hC : ∀ a b, C a b = C b a)
    (F : Fin n → Fin n → Fin q → Fin q → ℕ) (hF : ∀ a b s t, F a b s t = F b a t s) :
    k4NumInt (fun k : Fin (n * q) => w (blockEquiv n q hq k).1 (blockEquiv n q hq k).2)
      (fun i j =>
        (D : ℤ) * (C (blockEquiv n q hq i).1 (blockEquiv n q hq j).1 : ℤ) +
        σ * (F (blockEquiv n q hq i).1 (blockEquiv n q hq j).1
               (blockEquiv n q hq i).2 (blockEquiv n q hq j).2 : ℤ)) =
      (D : ℤ) ^ 6 * (subgraphSum w C F repEmpty : ℤ) +
      6 * σ * (D : ℤ) ^ 5 * (subgraphSum w C F repK2 : ℤ) +
      3 * σ ^ 2 * (D : ℤ) ^ 4 * (subgraphSum w C F rep2K2 : ℤ) +
      12 * σ ^ 2 * (D : ℤ) ^ 4 * (subgraphSum w C F repP3 : ℤ) +
      4 * σ ^ 3 * (D : ℤ) ^ 3 * (subgraphSum w C F repK13 : ℤ) +
      12 * σ ^ 3 * (D : ℤ) ^ 3 * (subgraphSum w C F repP4 : ℤ) +
      4 * σ ^ 3 * (D : ℤ) ^ 3 * (subgraphSum w C F repK3 : ℤ) +
      3 * σ ^ 4 * (D : ℤ) ^ 2 * (subgraphSum w C F repC4 : ℤ) +
      12 * σ ^ 4 * (D : ℤ) ^ 2 * (subgraphSum w C F repPaw : ℤ) +
      6 * σ ^ 5 * (D : ℤ) * (subgraphSum w C F repDiam : ℤ) +
      σ ^ 6 * (subgraphSum w C F repK4 : ℤ) := by
  unfold k4NumInt
  let eBlock : (Fin 4 → Fin (n * q)) ≃ (Fin 4 → Fin n) × (Fin 4 → Fin q) :=
    (Equiv.arrowCongr (Equiv.refl (Fin 4)) (blockEquiv n q hq)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hreidx :
      (∑ u : Fin 4 → Fin (n * q),
        (∏ i : Fin 4, (w (blockEquiv n q hq (u i)).1 (blockEquiv n q hq (u i)).2 : ℤ)) *
        (∏ e ∈ edgeFinset 4,
          ((D : ℤ) * (C (blockEquiv n q hq (u e.1)).1 (blockEquiv n q hq (u e.2)).1 : ℤ) +
           σ * (F (blockEquiv n q hq (u e.1)).1 (blockEquiv n q hq (u e.2)).1
                  (blockEquiv n q hq (u e.1)).2 (blockEquiv n q hq (u e.2)).2 : ℤ)))) =
      ∑ a : Fin 4 → Fin n, ∑ s : Fin 4 → Fin q,
        (∏ i : Fin 4, (w (a i) (s i) : ℤ)) *
        (∏ e ∈ edgeFinset 4,
          (σ * (F (a e.1) (a e.2) (s e.1) (s e.2) : ℤ) +
           (D : ℤ) * (C (a e.1) (a e.2) : ℤ))) := by
    rw [Fintype.sum_equiv eBlock _ (fun p =>
      (∏ i : Fin 4, (w (p.1 i) (p.2 i) : ℤ)) *
      (∏ e ∈ edgeFinset 4,
        (σ * (F (p.1 e.1) (p.1 e.2) (p.2 e.1) (p.2 e.2) : ℤ) +
         (D : ℤ) * (C (p.1 e.1) (p.1 e.2) : ℤ))))]
    · exact Fintype.sum_prod_type _
    · intro u
      congr 1
      apply Finset.prod_congr rfl
      intro e _
      exact add_comm _ _
  rw [hreidx]
  have hexp : ∀ (a : Fin 4 → Fin n) (s : Fin 4 → Fin q),
      (∏ i : Fin 4, (w (a i) (s i) : ℤ)) *
      (∏ e ∈ edgeFinset 4,
        (σ * (F (a e.1) (a e.2) (s e.1) (s e.2) : ℤ) +
         (D : ℤ) * (C (a e.1) (a e.2) : ℤ))) =
      ∑ S ∈ (edgeFinset 4).powerset,
        σ ^ S.card * (D : ℤ) ^ (6 - S.card) *
        ((∏ i : Fin 4, (w (a i) (s i) : ℤ)) *
         (∏ e ∈ edgeFinset 4 \ S, (C (a e.1) (a e.2) : ℤ)) *
         (∏ e ∈ S, (F (a e.1) (a e.2) (s e.1) (s e.2) : ℤ))) := by
    intro a s
    rw [Finset.prod_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hSsub : S ⊆ edgeFinset 4 := Finset.mem_powerset.mp hS
    have hcard_sdiff : (edgeFinset 4 \ S).card = 6 - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, edgeFinset4_card]
    rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_mul_distrib, Finset.prod_const, hcard_sdiff]
    ring
  simp_rw [hexp]
  have hswap :
      (∑ a : Fin 4 → Fin n, ∑ s : Fin 4 → Fin q, ∑ S ∈ (edgeFinset 4).powerset,
        σ ^ S.card * (D : ℤ) ^ (6 - S.card) *
        ((∏ i : Fin 4, (w (a i) (s i) : ℤ)) *
         (∏ e ∈ edgeFinset 4 \ S, (C (a e.1) (a e.2) : ℤ)) *
         (∏ e ∈ S, (F (a e.1) (a e.2) (s e.1) (s e.2) : ℤ)))) =
      ∑ S ∈ (edgeFinset 4).powerset,
        σ ^ S.card * (D : ℤ) ^ (6 - S.card) * (subgraphSum w C F S : ℤ) := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4 → Fin q)))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    simp_rw [← Finset.mul_sum]
    congr 1
    unfold subgraphSum
    push_cast
    rfl
  rw [hswap]
  have hbij64 :
      (∑ S ∈ (edgeFinset 4).powerset,
        σ ^ S.card * (D : ℤ) ^ (6 - S.card) * (subgraphSum w C F S : ℤ)) =
      ∑ m : Fin 64,
        σ ^ (maskSet m).card * (D : ℤ) ^ (6 - (maskSet m).card) * (subgraphSum w C F (maskSet m) : ℤ) := by
    symm
    refine Finset.sum_bij (fun m _ => maskSet m) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_powerset.mpr (maskSet_sub m)
    · intro a _ b _ h
      have := congrArg setMask h
      simpa [setMask_maskSet] using this
    · intro S hS
      exact ⟨setMask S, Finset.mem_univ _, maskSet_setMask S (Finset.mem_powerset.mp hS)⟩
    · intro _ _; rfl
  rw [hbij64]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin 64))) (t := (Finset.univ : Finset (Fin 11)))
    (g := maskClass) (fun _ _ => Finset.mem_univ _)
    (fun m => σ ^ (maskSet m).card * (D : ℤ) ^ (6 - (maskSet m).card) * (subgraphSum w C F (maskSet m) : ℤ))).symm
  rw [hfib]
  have hclass : ∀ k : Fin 11,
      (∑ m ∈ Finset.univ with maskClass m = k,
        σ ^ (maskSet m).card * (D : ℤ) ^ (6 - (maskSet m).card) * (subgraphSum w C F (maskSet m) : ℤ)) =
      ((Finset.univ.filter fun m : Fin 64 => maskClass m = k).card : ℤ) *
        (σ ^ (canonRep k).card * (D : ℤ) ^ (6 - (canonRep k).card) * (subgraphSum w C F (canonRep k) : ℤ)) := by
    intro k
    have hconst : ∀ m ∈ Finset.univ.filter (fun m : Fin 64 => maskClass m = k),
        σ ^ (maskSet m).card * (D : ℤ) ^ (6 - (maskSet m).card) * (subgraphSum w C F (maskSet m) : ℤ) =
        σ ^ (canonRep k).card * (D : ℤ) ^ (6 - (canonRep k).card) * (subgraphSum w C F (canonRep k) : ℤ) := by
      intro m hm
      have hmk : maskClass m = k := (Finset.mem_filter.mp hm).2
      have hcard := mask_card_eq_canon m
      rw [hmk] at hcard
      have hsub := subgraphSum_perm w C hC F hF (maskSet m) (maskSet_sub m) (maskPerm m)
      rw [maskPerm_maps_to_canon m, hmk] at hsub
      rw [hcard, hsub]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hclass]
  have hsum11 : ∀ f : Fin 11 → ℤ,
      (∑ k : Fin 11, f k) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
    intro f
    have hu : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hu]
    simp [add_assoc]
  rw [hsum11]
  rcases maskClass_cards with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  rcases canon_edge_cards with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
  dsimp only [canonRep]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  push_cast
  ring

end RamseyK4Certs
