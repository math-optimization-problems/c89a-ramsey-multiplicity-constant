module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import RamseyK4Certs.Subgraph11
import RamseyK4Certs.KernelSoundnessC4K4


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators


theorem sum_fin2_symm_eq_ordered {n : ℕ} (f : Fin n → Fin n → ℕ)
    (hsym : ∀ x y, f x y = f y x) :
    ∑ x : Fin n, ∑ y : Fin n, f x y =
      ∑ x : Fin n, (f x x + 2 * ∑ y ∈ Finset.univ.filter (fun y => x < y), f x y) := by
  have hpart : ∀ x : Fin n,
      ∑ y : Fin n, f x y =
        (∑ y ∈ Finset.univ.filter (fun y => y < x), f x y) +
        f x x +
        (∑ y ∈ Finset.univ.filter (fun y => x < y), f x y) := by
    intro x
    have hu : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter fun y => y < x) ∪ ({x} ∪ (Finset.univ.filter fun y => x < y)) := by
      ext y; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and]
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · simp [hlt]
      · simp
      · simp [hgt]
    have hd1 : Disjoint (Finset.univ.filter fun y => y < x)
        ({x} ∪ (Finset.univ.filter fun y => x < y)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at h1 h2
      rcases h2 with rfl | h2
      · exact lt_irrefl _ h1.2
      · exact lt_asymm h1.2 h2.2
    have hd2 : Disjoint ({x} : Finset (Fin n)) (Finset.univ.filter fun y => x < y) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_singleton, Finset.mem_filter] at h1 h2
      subst h1; exact lt_irrefl _ h2.2
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    ring
  simp_rw [hpart]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap :
      (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => y < x), f x y) =
      ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x < y), f x y := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    split_ifs <;> [exact hsym y x; rfl]
  rw [hswap]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sum_fin2_irrefl_symm {n : ℕ} (f : Fin n → Fin n → ℕ)
    (hsym : ∀ x y, f x y = f y x) (hirr : ∀ x, f x x = 0) :
    ∑ x : Fin n, ∑ y : Fin n, f x y =
      2 * ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => x < y), f x y := by
  rw [sum_fin2_symm_eq_ordered f hsym]
  simp_rw [hirr, zero_add, ← Finset.mul_sum]

def mult4Nat (a b c e : ℕ) : ℕ :=
  if a = b then
    if b = c then (if c = e then 1 else 4)
    else (if c = e then 6 else 12)
  else
    if b = c then (if c = e then 4 else 12)
    else (if c = e then 12 else 24)

private def swap2 {n : ℕ} (x y : Fin n) : Fin n × Fin n :=
  if x ≤ y then (x, y) else (y, x)

private def sort4 {n : ℕ} (u : Fin 4 → Fin n) : Fin n × Fin n × Fin n × Fin n :=
  let (a1, b1) := swap2 (u 0) (u 1)
  let (c1, d1) := swap2 (u 2) (u 3)
  let (a2, c2) := swap2 a1 c1
  let (b2, d2) := swap2 b1 d1
  let (b3, c3) := swap2 b2 c2
  (a2, b3, c3, d2)

private lemma swap2_fst {n : ℕ} (x y : Fin n) : (swap2 x y).1 = min x y := by
  unfold swap2; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

private lemma swap2_snd {n : ℕ} (x y : Fin n) : (swap2 x y).2 = max x y := by
  unfold swap2; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

private lemma swap2_multiset {n : ℕ} (x y : Fin n) :
    ({(swap2 x y).1, (swap2 x y).2} : Multiset (Fin n)) = {x, y} := by
  unfold swap2; split_ifs
  · rfl
  · exact Multiset.pair_comm y x

private lemma sort4_sorted {n : ℕ} (u : Fin 4 → Fin n) :
    let t := sort4 u
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 := by
  dsimp only [sort4]
  simp only [swap2_fst, swap2_snd]
  have h1 : min (u 0) (u 1) ≤ max (u 0) (u 1) := le_trans (min_le_left _ _) (le_max_left _ _)
  have h2 : min (u 2) (u 3) ≤ max (u 2) (u 3) := le_trans (min_le_left _ _) (le_max_left _ _)
  refine ⟨le_min (le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) h2))
                 (le_trans (min_le_left _ _) (le_max_left _ _)),
          le_trans (min_le_left _ _) (le_max_left _ _),
          max_le (le_trans (min_le_left _ _) (le_max_left _ _))
                 (max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _)))⟩

private lemma sort4_multiset {n : ℕ} (u : Fin 4 → Fin n) :
    let t := sort4 u
    ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Multiset (Fin n)) = {u 0, u 1, u 2, u 3} := by
  have h4 : ∀ p q r s : Fin n,
      ({p, q, r, s} : Multiset (Fin n)) = ({p, q} : Multiset (Fin n)) + {r, s} := by
    intro p q r s; ext x
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    ring
  have h2comm : ∀ p q r s : Fin n,
      ({p, q} : Multiset (Fin n)) + {r, s} = ({p, r} : Multiset (Fin n)) + {q, s} := by
    intro p q r s; ext x
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    ring
  dsimp only [sort4]
  set p1 := swap2 (u 0) (u 1)
  set p2 := swap2 (u 2) (u 3)
  set p3 := swap2 p1.1 p2.1
  set p4 := swap2 p1.2 p2.2
  set p5 := swap2 p4.1 p3.2
  calc ({p3.1, p5.1, p5.2, p4.2} : Multiset (Fin n))
      = ({p3.1, p4.2} : Multiset (Fin n)) + {p5.1, p5.2} := by
        ext x
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
        ring
    _ = ({p3.1, p4.2} : Multiset (Fin n)) + {p4.1, p3.2} := by rw [swap2_multiset]
    _ = ({p3.1, p3.2} : Multiset (Fin n)) + {p4.1, p4.2} := by
        ext x
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
        ring
    _ = ({p1.1, p2.1} : Multiset (Fin n)) + {p1.2, p2.2} := by rw [swap2_multiset, swap2_multiset]
    _ = ({p1.1, p1.2} : Multiset (Fin n)) + {p2.1, p2.2} := h2comm _ _ _ _
    _ = ({u 0, u 1} : Multiset (Fin n)) + {u 2, u 3} := by rw [swap2_multiset, swap2_multiset]
    _ = {u 0, u 1, u 2, u 3} := (h4 _ _ _ _).symm

private lemma multiset_eq_of_sorted_eq {n : ℕ} {a b c d a' b' c' d' : Fin n}
    (h1 : a ≤ b ∧ b ≤ c ∧ c ≤ d) (h2 : a' ≤ b' ∧ b' ≤ c' ∧ c' ≤ d')
    (hm : ({a, b, c, d} : Multiset (Fin n)) = {a', b', c', d'}) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hL : [a, b, c, d].Pairwise (· ≤ ·) := by
    simp [List.pairwise_cons, h1.1, h1.2.1, h1.2.2,
          le_trans h1.1 h1.2.1, le_trans h1.2.1 h1.2.2, le_trans h1.1 (le_trans h1.2.1 h1.2.2)]
  have hR : [a', b', c', d'].Pairwise (· ≤ ·) := by
    simp [List.pairwise_cons, h2.1, h2.2.1, h2.2.2,
          le_trans h2.1 h2.2.1, le_trans h2.2.1 h2.2.2, le_trans h2.1 (le_trans h2.2.1 h2.2.2)]
  have hperm : [a, b, c, d].Perm [a', b', c', d'] := Multiset.coe_eq_coe.mp hm
  have heq : [a, b, c, d] = [a', b', c', d'] := List.Perm.eq_of_pairwise' hL hR hperm
  injection heq with ha t1
  injection t1 with hb t2
  injection t2 with hc t3
  injection t3 with hd _
  exact ⟨ha, hb, hc, hd⟩

private lemma sort4_eq_iff {n : ℕ} (u : Fin 4 → Fin n) (a b c d : Fin n)
    (hs : a ≤ b ∧ b ≤ c ∧ c ≤ d) :
    sort4 u = (a, b, c, d) ↔ ({u 0, u 1, u 2, u 3} : Multiset (Fin n)) = {a, b, c, d} := by
  constructor
  · intro h
    have hm := sort4_multiset u
    rw [h] at hm
    exact hm.symm
  · intro hm
    have hs' := sort4_sorted u
    have hm' := sort4_multiset u
    rw [hm] at hm'
    rcases multiset_eq_of_sorted_eq hs' hs hm' with ⟨h1, h2, h3, h4⟩
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private def sort4Tuple (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  let (a1, b1) := swap2 t.1 t.2.1
  let (c1, d1) := swap2 t.2.2.1 t.2.2.2
  let (a2, c2) := swap2 a1 c1
  let (b2, d2) := swap2 b1 d1
  let (b3, c3) := swap2 b2 c2
  (a2, b3, c3, d2)

private def countSort4 (tgt : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
  ((List.finRange 4).map fun a =>
    ((List.finRange 4).map fun b =>
      ((List.finRange 4).map fun c =>
        ((List.finRange 4).map fun d =>
          if sort4Tuple (a, b, c, d) = tgt then 1 else 0).sum).sum).sum).sum

private lemma card_sort4Tuple_eq_count (tgt : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 => sort4Tuple t = tgt).card =
      countSort4 tgt := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type]
  have hfin4 : ∀ f : Fin 4 → ℕ, ∑ x : Fin 4, f x = ((List.finRange 4).map f).sum := by
    intro f; rw [Fin.sum_univ_four]; simp [List.finRange]; ring
  simp_rw [hfin4]; rfl

private lemma countSort4_8patterns :
    countSort4 (0, 0, 0, 0) = 1 ∧ countSort4 (0, 0, 0, 3) = 4 ∧
    countSort4 (0, 0, 2, 2) = 6 ∧ countSort4 (0, 0, 2, 3) = 12 ∧
    countSort4 (0, 1, 1, 1) = 4 ∧ countSort4 (0, 1, 1, 3) = 12 ∧
    countSort4 (0, 1, 2, 2) = 12 ∧ countSort4 (0, 1, 2, 3) = 24 := by
  decide

private lemma fiber_card_fin4_of_count (i0 i1 i2 i3 : Fin 4)
    (hs : i0 ≤ i1 ∧ i1 ≤ i2 ∧ i2 ≤ i3) (hc : countSort4 (i0, i1, i2, i3) = mult4Nat i0.val i1.val i2.val i3.val) :
    (Finset.univ.filter fun u : Fin 4 → Fin 4 =>
      ({u 0, u 1, u 2, u 3} : Multiset (Fin 4)) = {i0, i1, i2, i3}).card =
      mult4Nat i0.val i1.val i2.val i3.val := by
  rw [← hc, ← card_sort4Tuple_eq_count]
  refine Finset.card_bij (fun (u : Fin 4 → Fin 4) _ => (u 0, u 1, u 2, u 3)) ?_ ?_ ?_
  · intro u hu
    have hm := (Finset.mem_filter.mp hu).2
    have hst := (sort4_eq_iff u i0 i1 i2 i3 hs).mpr hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
  · intro u1 _ u2 _ heq
    funext i; fin_cases i
    · exact congrArg Prod.fst heq
    · exact congrArg (fun t => t.2.1) heq
    · exact congrArg (fun t => t.2.2.1) heq
    · exact congrArg (fun t => t.2.2.2) heq
  · intro t ht
    let u : Fin 4 → Fin 4 := fun i =>
      match i.val with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2
    have hst : sort4 u = (i0, i1, i2, i3) := (Finset.mem_filter.mp ht).2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sort4_eq_iff u i0 i1 i2 i3 hs).mp hst⟩, rfl⟩

private lemma sort4_fiber_card_of_pattern {n : ℕ} (a b c d : Fin n)
    (hs : a ≤ b ∧ b ≤ c ∧ c ≤ d) (p0 p1 p2 p3 : Fin 4)
    (hp : p0 ≤ p1 ∧ p1 ≤ p2 ∧ p2 ≤ p3)
    (hcnt : countSort4 (p0, p1, p2, p3) = mult4Nat p0.val p1.val p2.val p3.val)
    (hmult : mult4Nat p0.val p1.val p2.val p3.val = mult4Nat a.val b.val c.val d.val)
    (valOf : Fin 4 → Fin n)
    (hv0 : valOf p0 = a) (hv1 : valOf p1 = b) (hv2 : valOf p2 = c) (hv3 : valOf p3 = d)
    (hinj : ∀ x ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)),
      ∀ y ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)), valOf x = valOf y → x = y) :
    (Finset.univ.filter fun u : Fin 4 → Fin n => sort4 u = (a, b, c, d)).card =
      mult4Nat a.val b.val c.val d.val := by
  rw [← hmult, ← fiber_card_fin4_of_count p0 p1 p2 p3 hp hcnt]
  symm
  refine Finset.card_bij (fun (u : Fin 4 → Fin 4) _ => fun i => valOf (u i)) ?_ ?_ ?_
  · intro u hu
    have hmu : ({u 0, u 1, u 2, u 3} : Multiset (Fin 4)) = {p0, p1, p2, p3} :=
      (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sort4_eq_iff _ a b c d hs).mpr ?_⟩
    have hmap := congrArg (Multiset.map valOf) hmu
    simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                hv0, hv1, hv2, hv3] using hmap
  · intro u1 hu1 u2 hu2 heq
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    funext i
    have hi1 : u1 i ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)) := by
      rw [← h1]; fin_cases i <;> simp
    have hi2 : u2 i ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)) := by
      rw [← h2]; fin_cases i <;> simp
    exact hinj (u1 i) hi1 (u2 i) hi2 (congrFun heq i)
  · intro v hv
    have hmv : ({v 0, v 1, v 2, v 3} : Multiset (Fin n)) = {a, b, c, d} :=
      (sort4_eq_iff v a b c d hs).mp (Finset.mem_filter.mp hv).2
    let inv (x : Fin n) : Fin 4 :=
      if x = a then p0 else if x = b then p1 else if x = c then p2 else p3
    have hinv_val : ∀ x : Fin n, x ∈ ({a, b, c, d} : Multiset (Fin n)) → valOf (inv x) = x := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      dsimp only [inv]
      rcases hx with hx | hx | hx | hx
      · rw [hx]; simp [hv0]
      · rw [hx]; by_cases h1 : b = a
        · simp [h1, hv0]
        · simp [h1, hv1]
      · rw [hx]; by_cases h1 : c = a
        · simp [h1, hv0]
        · by_cases h2 : c = b
          · simp only [h1, ite_false]; simp [h2, hv1]
          · simp [h1, h2, hv2]
      · rw [hx]; by_cases h1 : d = a
        · simp [h1, hv0]
        · by_cases h2 : d = b
          · simp only [h1, ite_false]; simp [h2, hv1]
          · by_cases h3 : d = c
            · simp only [h1, h2, ite_false]; simp [h3, hv2]
            · simp [h1, h2, h3, hv3]
    have hm0 : p0 ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)) := by simp
    have hm1 : p1 ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)) := by simp
    have hm2 : p2 ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)) := by simp
    have hm3 : p3 ∈ ({p0, p1, p2, p3} : Multiset (Fin 4)) := by simp
    have hi0 : inv a = p0 := by simp [inv]
    have hi1 : inv b = p1 := by
      dsimp only [inv]; by_cases h : b = a
      · simp only [h, ite_true]; exact hinj p0 hm0 p1 hm1 (by rw [hv0, hv1, h])
      · simp [h]
    have hi2 : inv c = p2 := by
      dsimp only [inv]; by_cases h1 : c = a
      · simp only [h1, ite_true]; exact hinj p0 hm0 p2 hm2 (by rw [hv0, hv2, h1])
      · by_cases h2 : c = b
        · simp only [h1, ite_false]; simp only [h2, ite_true]; exact hinj p1 hm1 p2 hm2 (by rw [hv1, hv2, h2])
        · simp [h1, h2]
    have hi3 : inv d = p3 := by
      dsimp only [inv]; by_cases h1 : d = a
      · simp only [h1, ite_true]; exact hinj p0 hm0 p3 hm3 (by rw [hv0, hv3, h1])
      · by_cases h2 : d = b
        · simp only [h1, ite_false]; simp only [h2, ite_true]; exact hinj p1 hm1 p3 hm3 (by rw [hv1, hv3, h2])
        · by_cases h3 : d = c
          · simp only [h1, h2, ite_false]; simp only [h3, ite_true]; exact hinj p2 hm2 p3 hm3 (by rw [hv2, hv3, h3])
          · simp [h1, h2, h3]
    refine ⟨fun i => inv (v i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hmap := congrArg (Multiset.map inv) hmv
      simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
                  hi0, hi1, hi2, hi3] using hmap
    · funext i
      have hmem : v i ∈ ({a, b, c, d} : Multiset (Fin n)) := by
        rw [← hmv]; fin_cases i <;> simp
      exact hinv_val (v i) hmem

private lemma sort4_fiber_card {n : ℕ} (a b c d : Fin n) (hs : a ≤ b ∧ b ≤ c ∧ c ≤ d) :
    (Finset.univ.filter fun u : Fin 4 → Fin n => sort4 u = (a, b, c, d)).card =
      mult4Nat a.val b.val c.val d.val := by
  let valOf : Fin 4 → Fin n := fun i =>
    match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  have hle1 : a.val ≤ b.val := hs.1
  have hle2 : b.val ≤ c.val := hs.2.1
  have hle3 : c.val ≤ d.val := hs.2.2
  have h8c := countSort4_8patterns
  by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hcd : c = d
  · subst hab; subst hbc; subst hcd
    exact sort4_fiber_card_of_pattern a a a a hs 0 0 0 0 (by decide) h8c.1
      (by simp [mult4Nat]) valOf rfl rfl rfl rfl (by
        intro x hx y hy _; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> rfl)
  · subst hab; subst hbc
    have had : a ≠ d := hcd
    have hadv : a.val ≠ d.val := fun h => had (Fin.ext h)
    exact sort4_fiber_card_of_pattern a a a d hs 0 0 0 3 (by decide) h8c.2.1
      (by simp [mult4Nat, hadv]) valOf rfl rfl rfl rfl (by
        intro x hx y hy hv; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv had | exact absurd hv.symm had)
  · subst hab; subst hcd
    have hac : a ≠ c := hbc
    have hacv : a.val ≠ c.val := fun h => hac (Fin.ext h)
    exact sort4_fiber_card_of_pattern a a c c hs 0 0 2 2 (by decide) h8c.2.2.1
      (by simp [mult4Nat, hacv]) valOf rfl rfl rfl rfl (by
        intro x hx y hy hv; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv hac | exact absurd hv.symm hac)
  · subst hab
    have hac : a ≠ c := hbc
    have had : a ≠ d := fun h => hbc (Fin.ext (by have := congrArg Fin.val h; omega))
    have hacv : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hcdv : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    exact sort4_fiber_card_of_pattern a a c d hs 0 0 2 3 (by decide) h8c.2.2.2.1
      (by simp [mult4Nat, hacv, hcdv]) valOf rfl rfl rfl rfl (by
        intro x hx y hy hv; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv hac | exact absurd hv.symm hac
                | exact absurd hv had | exact absurd hv.symm had
                | exact absurd hv hcd | exact absurd hv.symm hcd)
  · subst hbc; subst hcd
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    exact sort4_fiber_card_of_pattern a b b b hs 0 1 1 1 (by decide) h8c.2.2.2.2.1
      (by simp [mult4Nat, habv]) valOf rfl rfl rfl rfl (by
        intro x hx y hy hv; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv hab | exact absurd hv.symm hab)
  · subst hbc
    have had : a ≠ d := fun h => hab (Fin.ext (by have := congrArg Fin.val h; omega))
    have hbd : b ≠ d := hcd
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hbdv : b.val ≠ d.val := fun h => hbd (Fin.ext h)
    exact sort4_fiber_card_of_pattern a b b d hs 0 1 1 3 (by decide) h8c.2.2.2.2.2.1
      (by simp [mult4Nat, habv, hbdv]) valOf rfl rfl rfl rfl (by
        intro x hx y hy hv; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv hab | exact absurd hv.symm hab
                | exact absurd hv had | exact absurd hv.symm had
                | exact absurd hv hbd | exact absurd hv.symm hbd)
  · subst hcd
    have hac : a ≠ c := fun h => hab (Fin.ext (by have := congrArg Fin.val h; omega))
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hbcv : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    exact sort4_fiber_card_of_pattern a b c c hs 0 1 2 2 (by decide) h8c.2.2.2.2.2.2.1
      (by simp [mult4Nat, habv, hbcv]) valOf rfl rfl rfl rfl (by
        intro x hx y hy hv; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv hab | exact absurd hv.symm hab
                | exact absurd hv hac | exact absurd hv.symm hac
                | exact absurd hv hbc | exact absurd hv.symm hbc)
  · have hac : a ≠ c := fun h => hab (Fin.ext (by have := congrArg Fin.val h; omega))
    have had : a ≠ d := fun h => hab (Fin.ext (by have := congrArg Fin.val h; omega))
    have hbd : b ≠ d := fun h => hbc (Fin.ext (by have := congrArg Fin.val h; omega))
    have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hbcv : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have hcdv : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    exact sort4_fiber_card_of_pattern a b c d hs 0 1 2 3 (by decide) h8c.2.2.2.2.2.2.2
      (by simp [mult4Nat, habv, hbcv, hcdv]) valOf rfl rfl rfl rfl (by
        intro x hx y hy hv; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv hab | exact absurd hv.symm hab
                | exact absurd hv hac | exact absurd hv.symm hac
                | exact absurd hv had | exact absurd hv.symm had
                | exact absurd hv hbc | exact absurd hv.symm hbc
                | exact absurd hv hbd | exact absurd hv.symm hbd
                | exact absurd hv hcd | exact absurd hv.symm hcd)

theorem sum_fin4_symm_eq_ordered {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℕ)
    (hsym01 : ∀ a b c d, f a b c d = f b a c d)
    (hsym12 : ∀ a b c d, f a b c d = f a c b d)
    (hsym23 : ∀ a b c d, f a b c d = f a b d c) :
    ∑ u : Fin 4 → Fin n, f (u 0) (u 1) (u 2) (u 3) =
      ∑ a : Fin n,
        ∑ b ∈ Finset.univ.filter (fun b => a ≤ b),
          ∑ c ∈ Finset.univ.filter (fun c => b ≤ c),
            ∑ d ∈ Finset.univ.filter (fun d => c ≤ d),
              mult4Nat a.val b.val c.val d.val * f a b c d := by
  have h02 : ∀ a b c d, f a b c d = f c b a d := fun a b c d => by
    rw [hsym01, hsym12, hsym01]
  have h13 : ∀ a b c d, f a b c d = f a d c b := fun a b c d => by
    rw [hsym12, hsym23, hsym12]
  have hsw01 : ∀ a b c d, f (swap2 a b).1 (swap2 a b).2 c d = f a b c d := fun a b c d => by
    unfold swap2; by_cases h : a ≤ b
    · simp [h]
    · simp [h, hsym01 b a c d]
  have hsw23 : ∀ a b c d, f a b (swap2 c d).1 (swap2 c d).2 = f a b c d := fun a b c d => by
    unfold swap2; by_cases h : c ≤ d
    · simp [h]
    · simp [h, hsym23 a b d c]
  have hsw02 : ∀ a b c d, f (swap2 a c).1 b (swap2 a c).2 d = f a b c d := fun a b c d => by
    unfold swap2; by_cases h : a ≤ c
    · simp [h]
    · simp [h, h02 c b a d]
  have hsw13 : ∀ a b c d, f a (swap2 b d).1 c (swap2 b d).2 = f a b c d := fun a b c d => by
    unfold swap2; by_cases h : b ≤ d
    · simp [h]
    · simp [h, h13 a d c b]
  have hsw12 : ∀ a b c d, f a (swap2 b c).1 (swap2 b c).2 d = f a b c d := fun a b c d => by
    unfold swap2; by_cases h : b ≤ c
    · simp [h]
    · simp [h, hsym12 a c b d]
  have hfsort : ∀ u : Fin 4 → Fin n,
      f (u 0) (u 1) (u 2) (u 3) =
        let t := sort4 u; f t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    intro u
    unfold sort4; dsimp only
    rw [hsw12, hsw13, hsw02, hsw23, hsw01]
  let S : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin 4 → Fin n))) (t := S) (g := sort4)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, sort4_sorted u⟩)
    (fun u => f (u 0) (u 1) (u 2) (u 3))).symm
  rw [hfib]
  have hterm : ∀ t ∈ S,
      (∑ u ∈ Finset.univ.filter (fun u => sort4 u = t), f (u 0) (u 1) (u 2) (u 3)) =
        mult4Nat t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val * f t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    intro ⟨a, b, c, d⟩ ht
    have hs := (Finset.mem_filter.mp ht).2
    have hconst : ∀ u ∈ Finset.univ.filter (fun u => sort4 u = (a, b, c, d)),
        f (u 0) (u 1) (u 2) (u 3) = f a b c d := by
      intro u hu
      rw [hfsort u, (Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sort4_fiber_card a b c d hs]
  rw [Finset.sum_congr rfl hterm]
  simp only [S, Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hab : a ≤ b
  · simp only [hab, true_and, ite_true]
    apply Finset.sum_congr rfl; intro c _
    by_cases hbc : b ≤ c
    · simp only [hbc, true_and, ite_true]
    · simp only [hbc, false_and, ite_false, Finset.sum_const_zero]
  · simp only [hab, false_and, ite_false, Finset.sum_const_zero]

theorem sum_fin4_irrefl_symm {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℕ)
    (hsym01 : ∀ a b c d, f a b c d = f b a c d)
    (hsym12 : ∀ a b c d, f a b c d = f a c b d)
    (hsym23 : ∀ a b c d, f a b c d = f a b d c)
    (hirr01 : ∀ a c d, f a a c d = 0) :
    ∑ u : Fin 4 → Fin n, f (u 0) (u 1) (u 2) (u 3) =
      24 * ∑ a : Fin n,
        ∑ b ∈ Finset.univ.filter (fun b => a < b),
          ∑ c ∈ Finset.univ.filter (fun c => b < c),
            ∑ d ∈ Finset.univ.filter (fun d => c < d),
              f a b c d := by
  have hirr12 : ∀ a b d, f a b b d = 0 := fun a b d => by
    rw [hsym01, hsym12, hsym01, hirr01]
  have hirr23 : ∀ a b c, f a b c c = 0 := fun a b c => by
    rw [hsym12, hsym01, hsym12, hsym23, hsym12, hirr01]
  rw [sum_fin4_symm_eq_ordered f hsym01 hsym12 hsym23]
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hab : a < b
  · have hab_le : a ≤ b := le_of_lt hab
    have hab_ne : a.val ≠ b.val := ne_of_lt hab
    simp only [hab, hab_le, ite_true]
    apply Finset.sum_congr rfl; intro c _
    by_cases hbc : b < c
    · have hbc_le : b ≤ c := le_of_lt hbc
      have hbc_ne : b.val ≠ c.val := ne_of_lt hbc
      simp only [hbc, hbc_le, ite_true]
      apply Finset.sum_congr rfl; intro d _
      by_cases hcd : c < d
      · have hcd_le : c ≤ d := le_of_lt hcd
        have hcd_ne : c.val ≠ d.val := ne_of_lt hcd
        simp [hcd, hcd_le, mult4Nat, hab_ne, hbc_ne, hcd_ne]
      · simp only [hcd, ite_false]
        split_ifs with h3
        · have heq : c = d := le_antisymm h3 (not_lt.mp hcd)
          subst heq; rw [hirr23, mul_zero]
        · rfl
    · simp only [hbc, ite_false]
      split_ifs with h2
      · have heq : b = c := le_antisymm h2 (not_lt.mp hbc)
        subst heq
        apply Finset.sum_eq_zero; intro d _
        split_ifs
        · rw [hirr12, mul_zero]
        · rfl
      · rfl
  · simp only [hab, ite_false]
    split_ifs with h1
    · have heq : a = b := le_antisymm h1 (not_lt.mp hab)
      subst heq
      apply Finset.sum_eq_zero; intro c _
      split_ifs
      · apply Finset.sum_eq_zero; intro d _
        split_ifs
        · rw [hirr01, mul_zero]
        · rfl
      · rfl
    · rfl


def fin4Vec {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

@[simp] lemma fin4Vec_0 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 0 = a0 := rfl
@[simp] lemma fin4Vec_1 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 1 = a1 := rfl
@[simp] lemma fin4Vec_2 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 2 = a2 := rfl
@[simp] lemma fin4Vec_3 {α : Type*} (a0 a1 a2 a3 : α) : fin4Vec a0 a1 a2 a3 3 = a3 := rfl

def fin4Equiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α where
  toFun u := (u 0, u 1, u 2, u 3)
  invFun t := fin4Vec t.1 t.2.1 t.2.2.1 t.2.2.2
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

lemma sum_fin4_eq {α : Type*} [Fintype α] (g : (Fin 4 → α) → ℕ) :
    ∑ u : Fin 4 → α, g u =
      ∑ a0 : α, ∑ a1 : α, ∑ a2 : α, ∑ a3 : α, g (fin4Vec a0 a1 a2 a3) := by
  rw [Fintype.sum_equiv (fin4Equiv α) g (fun t => g (fin4Vec t.1 t.2.1 t.2.2.1 t.2.2.2))]
  · simp_rw [Fintype.sum_prod_type]
  · intro u; congr 1; funext i; fin_cases i <;> rfl

lemma prod_fin4_eq (g : Fin 4 → ℕ) :
    ∏ i : Fin 4, g i = g 0 * g 1 * g 2 * g 3 :=
  Fin.prod_univ_four g

private lemma sdiff_repEmpty : edgeFinset 4 \ repEmpty = {e01, e02, e03, e12, e13, e23} := by decide
private lemma sdiff_repK2 : edgeFinset 4 \ repK2 = {e02, e03, e12, e13, e23} := by decide
private lemma sdiff_rep2K2 : edgeFinset 4 \ rep2K2 = {e02, e03, e12, e13} := by decide
private lemma sdiff_repP3 : edgeFinset 4 \ repP3 = {e02, e03, e13, e23} := by decide
private lemma sdiff_repK13 : edgeFinset 4 \ repK13 = {e12, e13, e23} := by decide
private lemma sdiff_repP4 : edgeFinset 4 \ repP4 = {e02, e03, e13} := by decide
private lemma sdiff_repK3 : edgeFinset 4 \ repK3 = {e03, e13, e23} := by decide
private lemma sdiff_repC4 : edgeFinset 4 \ repC4 = {e02, e13} := by decide
private lemma sdiff_repPaw : edgeFinset 4 \ repPaw = {e03, e13} := by decide
private lemma sdiff_repDiam : edgeFinset 4 \ repDiam = {e13} := by decide
private lemma sdiff_repK4 : edgeFinset 4 \ repK4 = ∅ := by decide

def macroWt {n q : ℕ} (w : Fin n → Fin q → ℕ) (a : Fin n) : ℕ :=
  ∑ s : Fin q, w a s

def fwSum {n q : ℕ} (w : Fin n → Fin q → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (a b : Fin n) (s : Fin q) : ℕ :=
  ∑ t : Fin q, w b t * F a b s t

def s1Sum {n q : ℕ} (w : Fin n → Fin q → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (a b : Fin n) : ℕ :=
  ∑ s : Fin q, w a s * fwSum w F a b s

def bMatSum {n q : ℕ} (w : Fin n → Fin q → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (a b c : Fin n) (s u : Fin q) : ℕ :=
  ∑ t : Fin q, w b t * F a b s t * F b c t u

lemma bMatSum_symm_diag {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (F : Fin n → Fin n → Fin q → Fin q → ℕ) (hF : ∀ a b s t, F a b s t = F b a t s)
    (a b : Fin n) (s u : Fin q) :
    bMatSum w F a b a s u = bMatSum w F a b a u s := by
  unfold bMatSum
  apply Finset.sum_congr rfl; intro t _
  rw [hF b a t u, hF b a t s]; ring

theorem subgraphSum_repEmpty {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ) :
    subgraphSum w C F repEmpty =
      ∑ a0 : Fin n, ∑ a1 : Fin n, ∑ a2 : Fin n, ∑ a3 : Fin n,
        macroWt w a0 * macroWt w a1 * macroWt w a2 * macroWt w a3 *
        (C a0 a1 * C a0 a2 * C a0 a3 * C a1 a2 * C a1 a3 * C a2 a3) := by
  unfold subgraphSum macroWt
  rw [sdiff_repEmpty, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repEmpty, Finset.prod_empty, mul_one,
             Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             or_self, not_false_eq_true]
  simp only [mul_assoc]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem subgraphSum_repK2 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ) :
    subgraphSum w C F repK2 =
      ∑ a0 : Fin n, ∑ a1 : Fin n,
        s1Sum w F a0 a1 *
        ∑ a2 : Fin n, ∑ a3 : Fin n,
          macroWt w a2 * macroWt w a3 *
          (C a0 a2 * C a0 a3 * C a1 a2 * C a1 a3 * C a2 a3) := by
  unfold subgraphSum s1Sum fwSum macroWt
  rw [sdiff_repK2, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a2 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repK2, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             or_self, not_false_eq_true]
  conv_rhs => rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s0 _
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s1 _
  conv_rhs => simp only [mul_assoc]; rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s2 _
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s3 _; ring

theorem subgraphSum_rep2K2 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ) :
    subgraphSum w C F rep2K2 =
      ∑ a0 : Fin n, ∑ a1 : Fin n,
        s1Sum w F a0 a1 *
        ∑ a2 : Fin n, ∑ a3 : Fin n,
          s1Sum w F a2 a3 * (C a0 a2 * C a0 a3 * C a1 a2 * C a1 a3) := by
  unfold subgraphSum s1Sum fwSum
  rw [sdiff_rep2K2, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a2 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [rep2K2, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             or_self, not_false_eq_true]
  conv_rhs => rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s0 _
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s1 _
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s2 _
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s3 _; ring

theorem subgraphSum_repP3 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (hF : ∀ a b s t, F a b s t = F b a t s) :
    subgraphSum w C F repP3 =
      ∑ a1 : Fin n, ∑ a0 : Fin n, ∑ a2 : Fin n,
        C a0 a2 *
        (∑ s1 : Fin q, w a1 s1 * fwSum w F a1 a0 s1 * fwSum w F a1 a2 s1) *
        (∑ a3 : Fin n, C a0 a3 * C a1 a3 * C a2 a3 * macroWt w a3) := by
  unfold subgraphSum fwSum macroWt
  rw [sdiff_repP3, sum_fin4_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a2 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repP3, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             or_self, not_false_eq_true]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s1 _
  conv_rhs => simp only [mul_assoc]; rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s0 _
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s2 _
  conv_rhs => simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s3 _
  rw [hF a0 a1 s0 s1]; ring

theorem subgraphSum_repK13 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ) :
    subgraphSum w C F repK13 =
      ∑ a0 : Fin n, ∑ a1 : Fin n, ∑ a2 : Fin n,
        C a1 a2 *
        ∑ s0 : Fin q, w a0 s0 * fwSum w F a0 a1 s0 * fwSum w F a0 a2 s0 *
          ∑ a3 : Fin n, C a1 a3 * C a2 a3 * fwSum w F a0 a3 s0 := by
  unfold subgraphSum fwSum
  rw [sdiff_repK13, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  have hrhs :
      C a1 a2 * ∑ s0 : Fin q, w a0 s0 * (∑ t : Fin q, w a1 t * F a0 a1 s0 t) *
        (∑ t : Fin q, w a2 t * F a0 a2 s0 t) *
        ∑ a3 : Fin n, C a1 a3 * C a2 a3 * ∑ t : Fin q, w a3 t * F a0 a3 s0 t =
      ∑ a3 : Fin n, ∑ s0 : Fin q, ∑ s1 : Fin q, ∑ s2 : Fin q, ∑ s3 : Fin q,
        w a0 s0 * w a1 s1 * w a2 s2 * w a3 s3 *
        (C a1 a2 * (C a1 a3 * C a2 a3)) *
        (F a0 a1 s0 s1 * (F a0 a2 s0 s2 * F a0 a3 s0 s3)) := by
    simp only [mul_assoc]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext s0; arg 2; ext s1
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s0
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a3 _
    apply Finset.sum_congr rfl; intro s0 _
    apply Finset.sum_congr rfl; intro s1 _
    apply Finset.sum_congr rfl; intro s2 _
    apply Finset.sum_congr rfl; intro s3 _; ring
  rw [hrhs]
  apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repK13, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             or_self, not_false_eq_true]

theorem subgraphSum_repP4 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (hF : ∀ a b s t, F a b s t = F b a t s) :
    subgraphSum w C F repP4 =
      ∑ a1 : Fin n, ∑ a2 : Fin n, ∑ a0 : Fin n,
        C a0 a2 *
        ∑ s1 : Fin q, ∑ s2 : Fin q,
          (w a1 s1 * fwSum w F a1 a0 s1) * F a1 a2 s1 s2 *
          (w a2 s2 * ∑ a3 : Fin n, C a0 a3 * C a1 a3 * fwSum w F a2 a3 s2) := by
  unfold subgraphSum fwSum
  rw [sdiff_repP4, sum_fin4_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro a0 _
  have hrhs :
      C a0 a2 * ∑ s1 : Fin q, ∑ s2 : Fin q,
        w a1 s1 * (∑ t : Fin q, w a0 t * F a1 a0 s1 t) * F a1 a2 s1 s2 *
        (w a2 s2 * ∑ a3 : Fin n, C a0 a3 * C a1 a3 * ∑ t : Fin q, w a3 t * F a2 a3 s2 t) =
      ∑ a3 : Fin n, ∑ s0 : Fin q, ∑ s1 : Fin q, ∑ s2 : Fin q, ∑ s3 : Fin q,
        w a0 s0 * w a1 s1 * w a2 s2 * w a3 s3 *
        (C a0 a2 * (C a0 a3 * C a1 a3)) *
        (F a0 a1 s0 s1 * (F a1 a2 s1 s2 * F a2 a3 s2 s3)) := by
    simp only [mul_assoc]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext s1; arg 2; ext s2
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s1
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a3 _
    conv_lhs =>
      arg 2; ext s1
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s0 _
    apply Finset.sum_congr rfl; intro s1 _
    apply Finset.sum_congr rfl; intro s2 _
    apply Finset.sum_congr rfl; intro s3 _
    rw [hF a0 a1 s0 s1]; ring
  rw [hrhs]
  apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repP4, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             or_self, not_false_eq_true]

theorem subgraphSum_repK3 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ) :
    subgraphSum w C F repK3 =
      ∑ a0 : Fin n, ∑ a2 : Fin n, ∑ a1 : Fin n,
        (∑ s0 : Fin q, ∑ s2 : Fin q,
          w a0 s0 * w a2 s2 * F a0 a2 s0 s2 * bMatSum w F a0 a1 a2 s0 s2) *
        (∑ a3 : Fin n, C a0 a3 * C a1 a3 * C a2 a3 * macroWt w a3) := by
  unfold subgraphSum bMatSum macroWt
  rw [sdiff_repK3, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repK3, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             or_self, not_false_eq_true]
  conv_rhs => rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s0 _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s2 _
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s1 _
  conv_rhs => simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s3 _; ring

theorem subgraphSum_repPaw {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ) :
    subgraphSum w C F repPaw =
      ∑ a0 : Fin n, ∑ a2 : Fin n, ∑ a1 : Fin n,
        ∑ s0 : Fin q, ∑ s2 : Fin q,
          w a0 s0 * w a2 s2 * F a0 a2 s0 s2 * bMatSum w F a0 a1 a2 s0 s2 *
          (∑ a3 : Fin n, C a0 a3 * C a1 a3 * fwSum w F a2 a3 s2) := by
  unfold subgraphSum bMatSum fwSum
  rw [sdiff_repPaw, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro a1 _
  have hrhs :
      ∑ s0 : Fin q, ∑ s2 : Fin q,
        w a0 s0 * w a2 s2 * F a0 a2 s0 s2 * (∑ t : Fin q, w a1 t * F a0 a1 s0 t * F a1 a2 t s2) *
        ∑ a3 : Fin n, C a0 a3 * C a1 a3 * ∑ t : Fin q, w a3 t * F a2 a3 s2 t =
      ∑ a3 : Fin n, ∑ s0 : Fin q, ∑ s1 : Fin q, ∑ s2 : Fin q, ∑ s3 : Fin q,
        w a0 s0 * w a1 s1 * w a2 s2 * w a3 s3 *
        (C a0 a3 * C a1 a3) *
        (F a0 a1 s0 s1 * (F a0 a2 s0 s2 * (F a1 a2 s1 s2 * F a2 a3 s2 s3))) := by
    simp only [mul_assoc]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext s0; arg 2; ext s2
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s0
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a3 _
    apply Finset.sum_congr rfl; intro s0 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s1 _
    apply Finset.sum_congr rfl; intro s2 _
    apply Finset.sum_congr rfl; intro s3 _; ring
  rw [hrhs]
  apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repPaw, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             or_self, not_false_eq_true]

theorem subgraphSum_repDiam {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (hF : ∀ a b s t, F a b s t = F b a t s) :
    subgraphSum w C F repDiam =
      ∑ a0 : Fin n, ∑ a2 : Fin n, ∑ s0 : Fin q, ∑ s2 : Fin q,
        w a0 s0 * w a2 s2 * F a0 a2 s0 s2 *
        ∑ a1 : Fin n, ∑ a3 : Fin n, C a1 a3 *
          bMatSum w F a0 a1 a2 s0 s2 * bMatSum w F a0 a3 a2 s0 s2 := by
  unfold subgraphSum bMatSum
  rw [sdiff_repDiam, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a2 _
  have hrhs :
      ∑ s0 : Fin q, ∑ s2 : Fin q,
        w a0 s0 * w a2 s2 * F a0 a2 s0 s2 *
        ∑ a1 : Fin n, ∑ a3 : Fin n, C a1 a3 *
          (∑ t : Fin q, w a1 t * F a0 a1 s0 t * F a1 a2 t s2) *
          (∑ t : Fin q, w a3 t * F a0 a3 s0 t * F a3 a2 t s2) =
      ∑ a1 : Fin n, ∑ a3 : Fin n, ∑ s0 : Fin q, ∑ s1 : Fin q, ∑ s2 : Fin q, ∑ s3 : Fin q,
        w a0 s0 * w a1 s1 * w a2 s2 * w a3 s3 * C a1 a3 *
        (F a0 a1 s0 s1 * (F a0 a2 s0 s2 * (F a1 a2 s1 s2 * (F a0 a3 s0 s3 * F a2 a3 s2 s3)))) := by
    simp only [mul_assoc]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext s0
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a1 _
    conv_lhs =>
      arg 2; ext s0
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a3 _
    apply Finset.sum_congr rfl; intro s0 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s1 _
    apply Finset.sum_congr rfl; intro s2 _
    apply Finset.sum_congr rfl; intro s3 _
    rw [hF a3 a2 s3 s2]; ring
  rw [hrhs]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repDiam, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             or_self, not_false_eq_true]

theorem subgraphSum_repC4 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ)
    (hF : ∀ a b s t, F a b s t = F b a t s) :
    subgraphSum w C F repC4 =
      ∑ a0 : Fin n, ∑ a2 : Fin n, C a0 a2 *
        ∑ a1 : Fin n, ∑ a3 : Fin n, C a1 a3 *
          ∑ s0 : Fin q, ∑ s2 : Fin q,
            w a0 s0 * w a2 s2 * bMatSum w F a0 a1 a2 s0 s2 * bMatSum w F a0 a3 a2 s0 s2 := by
  unfold subgraphSum bMatSum
  rw [sdiff_repC4, sum_fin4_eq]
  apply Finset.sum_congr rfl; intro a0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a2 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a3 _
  rw [sum_fin4_eq]
  simp only [repC4, Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((2 : Fin 4), (3 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             or_self, not_false_eq_true]
  simp only [mul_assoc]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s2 _
  apply Finset.sum_congr rfl; intro s1 _
  apply Finset.sum_congr rfl; intro s3 _
  rw [hF a3 a2 s3 s2]; ring

theorem subgraphSum_repK4 {n q : ℕ} (w : Fin n → Fin q → ℕ)
    (C : Fin n → Fin n → ℕ) (F : Fin n → Fin n → Fin q → Fin q → ℕ) :
    subgraphSum w C F repK4 =
      ∑ a : Fin 4 → Fin n,
        ∑ s0 : Fin q, ∑ s1 : Fin q, ∑ s2 : Fin q, ∑ s3 : Fin q,
          w (a 0) s0 * w (a 1) s1 * w (a 2) s2 * w (a 3) s3 *
          F (a 0) (a 1) s0 s1 * F (a 0) (a 2) s0 s2 * F (a 0) (a 3) s0 s3 *
          F (a 1) (a 2) s1 s2 * F (a 1) (a 3) s1 s3 * F (a 2) (a 3) s2 s3 := by
  unfold subgraphSum
  rw [sdiff_repK4]
  apply Finset.sum_congr rfl; intro a _
  rw [sum_fin4_eq]
  apply Finset.sum_congr rfl; intro s0 _
  apply Finset.sum_congr rfl; intro s1 _
  apply Finset.sum_congr rfl; intro s2 _
  apply Finset.sum_congr rfl; intro s3 _
  simp only [repK4, Finset.prod_empty, mul_one,
             Finset.prod_insert, Finset.prod_singleton,
             Finset.mem_insert, Finset.mem_singleton,
             e01, e02, e03, e12, e13, e23, prod_fin4_eq,
             fin4Vec_0, fin4Vec_1, fin4Vec_2, fin4Vec_3,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (1 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (0, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 2) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (1, 3) by decide,
             show ¬((0 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (1, 3) by decide,
             show ¬((1 : Fin 4), (2 : Fin 4)) = (2, 3) by decide,
             show ¬((1 : Fin 4), (3 : Fin 4)) = (2, 3) by decide,
             or_self, not_false_eq_true]
  ring

end RamseyK4Certs
