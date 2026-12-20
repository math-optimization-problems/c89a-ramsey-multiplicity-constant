module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.KroneckerMul
public import RamseyK4Certs.KernelSoundnessBlocks
public import RamseyK4Certs.KernelSoundnessC4K4
public import RamseyK4Certs.MacroCombinatorics


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators


lemma peelHeadsTails_spec :
    ∀ (m : ℕ) (xs : List (List ℕ)),
      (∀ i < xs.length, (xs[i]!).length = m + 1) →
      let res := peelHeadsTails xs
      res.1.length = xs.length ∧
      res.2.length = xs.length ∧
      (∀ i < xs.length, res.1[i]! = (xs[i]!)[0]!) ∧
      (∀ i < xs.length, (res.2[i]!).length = m ∧ ∀ j < m, (res.2[i]!)[j]! = (xs[i]!)[j + 1]!)
  | _, [], _ => ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m, row :: rest, hlen => by
    have hr0 : row.length = m + 1 := hlen 0 (by simp)
    rcases row with _ | ⟨x, xs⟩
    · simp at hr0
    · have ih := peelHeadsTails_spec m rest (fun i hi => hlen (i + 1) (by simp; omega))
      simp only [peelHeadsTails]
      refine ⟨by simp [ih.1], by simp [ih.2.1], fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => simp
        | succ i' =>
          simp only [List.length_cons] at hi
          exact ih.2.2.1 i' (Nat.lt_of_succ_lt_succ hi)
      · cases i with
        | zero => exact ⟨by simpa using hr0, fun _ _ => rfl⟩
        | succ i' =>
          simp only [List.length_cons] at hi
          exact ih.2.2.2 i' (Nat.lt_of_succ_lt_succ hi)

lemma evalKColQuads_spec (f : ℕ → ℕ → ℕ) (g0 g1 g2 g3 : ℕ → ℕ → ℕ)
    (hf : ∀ i, ∀ t < 40, f i t ≤ D_DEN)
    (hg0 : ∀ i, ∀ t < 40, g0 i t ≤ 100000 * D_DEN)
    (hg1 : ∀ i, ∀ t < 40, g1 i t ≤ 100000 * D_DEN)
    (hg2 : ∀ i, ∀ t < 40, g2 i t ≤ 100000 * D_DEN)
    (hg3 : ∀ i, ∀ t < 40, g3 i t ≤ 100000 * D_DEN) :
    ∀ (off : ℕ) (rAs c4s : List ℕ),
      rAs.length = c4s.length →
      (∀ i < rAs.length, rAs[i]! = polyEval B71 40 (f (off + i))) →
      (∀ i < c4s.length, c4s[i]! = pack4ColsPoly B71 40 (g0 (off + i)) (g1 (off + i))
        (g2 (off + i)) (g3 (off + i))) →
      let res := evalKColQuads rAs c4s
      res.1.length = rAs.length ∧ res.2.1.length = rAs.length ∧
      res.2.2.1.length = rAs.length ∧ res.2.2.2.length = rAs.length ∧
      (∀ i < rAs.length, res.1[i]! = ∑ t ∈ Finset.range 40, f (off + i) t * g0 (off + i) t) ∧
      (∀ i < rAs.length, res.2.1[i]! = ∑ t ∈ Finset.range 40, f (off + i) t * g1 (off + i) t) ∧
      (∀ i < rAs.length, res.2.2.1[i]! = ∑ t ∈ Finset.range 40, f (off + i) t * g2 (off + i) t) ∧
      (∀ i < rAs.length, res.2.2.2[i]! = ∑ t ∈ Finset.range 40, f (off + i) t * g3 (off + i) t)
  | _, [], [], _, _, _ =>
    ⟨rfl, rfl, rfl, rfl,
     fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | off, rA :: rs, c4 :: cs, hlen, hrA, hc4 => by
    have h0r : rA = polyEval B71 40 (f off) := by simpa using hrA 0 (by simp)
    have h0c : c4 = pack4ColsPoly B71 40 (g0 off) (g1 off) (g2 off) (g3 off) := by simpa using hc4 0 (by simp)
    have hm := mulChunk4Tuple_spec (f off) (g0 off) (g1 off) (g2 off) (g3 off)
      (hf off) (hg0 off) (hg1 off) (hg2 off) (hg3 off)
    have ih := evalKColQuads_spec f g0 g1 g2 g3 hf hg0 hg1 hg2 hg3 (off + 1) rs cs
      (by simpa using hlen)
      (fun i hi => by
        have := hrA (i + 1) (by simp; omega)
        simpa only [List.getElem!_cons_succ, show off + (i + 1) = off + 1 + i by omega] using this)
      (fun i hi => by
        have := hc4 (i + 1) (by simp; omega)
        simpa only [List.getElem!_cons_succ, show off + (i + 1) = off + 1 + i by omega] using this)
    simp only [evalKColQuads, h0r, h0c, hm]
    refine ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2.1], by simp [ih.2.2.2.1],
            fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simp
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa only [List.getElem!_cons_succ, show off + (i' + 1) = off + 1 + i' by omega] using
          ih.2.2.2.2.1 i' (Nat.lt_of_succ_lt_succ hi)
    · cases i with
      | zero => simp
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa only [List.getElem!_cons_succ, show off + (i' + 1) = off + 1 + i' by omega] using
          ih.2.2.2.2.2.1 i' (Nat.lt_of_succ_lt_succ hi)
    · cases i with
      | zero => simp
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa only [List.getElem!_cons_succ, show off + (i' + 1) = off + 1 + i' by omega] using
          ih.2.2.2.2.2.2.1 i' (Nat.lt_of_succ_lt_succ hi)
    · cases i with
      | zero => simp
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa only [List.getElem!_cons_succ, show off + (i' + 1) = off + 1 + i' by omega] using
          ih.2.2.2.2.2.2.2 i' (Nat.lt_of_succ_lt_succ hi)
  | _, [], _ :: _, hlen, _, _ | _, _ :: _, [], hlen, _, _ => by simp at hlen

lemma spStep_spec (cur : ℕ) (sp : List ℕ) (hv : spRowValid cur sp = true) :
    let res := spStep cur sp
    res.1 = spLookup sp cur ∧
    spRowValid (cur + 1) res.2 = true ∧
    (∀ u, cur + 1 ≤ u → spLookup res.2 u = spLookup sp u) := by
  cases sp with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons x xs =>
    simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_mod_eq, nat_add_eq] at hv
    by_cases hxc : x % 64 = cur
    · have hbeq : Nat.beq (x % 64) cur = true := (nat_beq_iff _ _).mpr hxc
      dsimp only
      simp only [spStep, nat_mod_eq, hbeq, ite_true]
      refine ⟨by simp [spLookup, nat_mod_eq, hbeq], by rw [← hxc]; exact hv.2, fun u hu => ?_⟩
      have hne : Nat.beq (x % 64) u = false := by
        cases h : Nat.beq (x % 64) u
        · rfl
        · have := (nat_beq_iff _ _).mp h; omega
      simp [spLookup, nat_mod_eq, hne]
    · have hbeq : Nat.beq (x % 64) cur = false := by
        cases h : Nat.beq (x % 64) cur
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hxc
      have hv' : spRowValid (cur + 1) (x :: xs) = true := by
        simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_mod_eq, nat_add_eq]
        exact ⟨⟨⟨⟨by omega, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
      dsimp only
      simp only [spStep, nat_mod_eq, hbeq, Bool.false_eq_true, ite_false]
      exact ⟨(spLookup_eq_zero_of_lt hv' (Nat.lt_succ_self cur)).symm, hv', fun _ _ => trivial⟩


private lemma egAccumVec_spec (f02 : ℕ) :
    ∀ (bs mkB mkR p0B p0R p2B p2R : List ℕ) (a1 a2 a3 a4 : ℕ),
      mkB.length = bs.length → mkR.length = bs.length →
      p0B.length = bs.length → p0R.length = bs.length →
      p2B.length = bs.length → p2R.length = bs.length →
      let res := egAccumVec f02 bs mkB mkR p0B p0R p2B p2R a1 a2 a3 a4
      res.1 = a1 + ∑ i ∈ Finset.range bs.length, f02 * bs[i]! * mkB[i]! ∧
      res.2.1 = a2 + ∑ i ∈ Finset.range bs.length, f02 * bs[i]! * (p0B[i]! + p2B[i]!) ∧
      res.2.2.1 = a3 + ∑ i ∈ Finset.range bs.length, f02 * bs[i]! * mkR[i]! ∧
      res.2.2.2 = a4 + ∑ i ∈ Finset.range bs.length, f02 * bs[i]! * (p0R[i]! + p2R[i]!)
  | [], [], [], [], [], [], [], a1, a2, a3, a4, _, _, _, _, _, _ => by
    simp [egAccumVec]
  | b :: bs, mB :: mBs, mR :: mRs, q0B :: q0Bs, q0R :: q0Rs, q2B :: q2Bs, q2R :: q2Rs,
      a1, a2, a3, a4, h1, h2, h3, h4, h5, h6 => by
    have ih := egAccumVec_spec f02 bs mBs mRs q0Bs q0Rs q2Bs q2Rs
      (a1 + f02 * b * mB) (a2 + f02 * b * (q0B + q2B))
      (a3 + f02 * b * mR) (a4 + f02 * b * (q0R + q2R))
      (by simpa using h1) (by simpa using h2) (by simpa using h3)
      (by simpa using h4) (by simpa using h5) (by simpa using h6)
    simp only [egAccumVec, nat_add_eq, nat_mul_eq, List.length_cons, Finset.sum_range_succ']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ih.1]; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
    · rw [ih.2.1]; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
    · rw [ih.2.2.1]; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
    · rw [ih.2.2.2]; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | [], _, _ :: _, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | [], _, _, _ :: _, _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | [], _, _, _, _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp at h
  | [], _, _, _, _, _ :: _, _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | [], _, _, _, _, _, _ :: _, _, _, _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _, _, [], _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, _, _, _, [], _, _, _, _, _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, h => by simp at h

private lemma sum_range_40_chunks7 (F : ℕ → ℕ) :
    ∑ u ∈ Finset.range 40, F u =
      ∑ k ∈ Finset.range 10, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3)) := by
  have h4 : ∀ m : ℕ, ∑ u ∈ Finset.range (4 * m), F u =
      ∑ k ∈ Finset.range m, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 4 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]; ring
  exact h4 10

private def egDoCol (mkB mkR p0B_s p0R_s dmB dmR c4R : List ℕ)
    (wc_u f02 : ℕ) (vs p2b_u p2r_u : List ℕ)
    (a1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let c4add := if c4R.isEmpty then 0 else Nat.mul wc_u (quadFormBitmask vs vs c4R 0)
  if Nat.beq f02 0 then
    (a1, a2, a3, a4, a5, a6, Nat.add a7 c4add)
  else
    match egAccumVec f02 vs mkB mkR p0B_s p0R_s p2b_u p2r_u 0 0 0 0 with
    | (t1, t2, t3, t4) =>
      let wf := Nat.mul wc_u f02
      let dB := Nat.mul wf (quadFormBitmask vs vs dmB 0)
      let dR := Nat.mul wf (quadFormBitmask vs vs dmR 0)
      (Nat.add a1 (Nat.mul wc_u t1),
       Nat.add a2 (Nat.mul wc_u t2),
       Nat.add a3 dB,
       Nat.add a4 (Nat.mul wc_u t3),
       Nat.add a5 (Nat.mul wc_u t4),
       Nat.add a6 dR,
       Nat.add a7 c4add)

private lemma egRowChunks_step (mkB mkR p0B_s p0R_s dmB dmR c4R : List ℕ) (u : ℕ)
    (rAs : List ℕ) (w0 w1 w2 w3 : ℕ) (ws : List ℕ) (chs p2b_cur : List (List ℕ)) (spCur : List ℕ) (p2r_cur : List (List ℕ))
    (a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 d1 d2 d3 d4 d5 d6 d7 e1 e2 e3 e4 e5 e6 e7 : ℕ)
    (hb : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w0 (spStep u spCur).1
      (evalKColQuads rAs (peelHeadsTails chs).1).1 (peelHeadsTails p2b_cur).1 (peelHeadsTails p2r_cur).1
      a1 a2 a3 a4 a5 a6 a7 = (b1, b2, b3, b4, b5, b6, b7))
    (hc : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w1 (spStep (Nat.add u 1) (spStep u spCur).2).1
      (evalKColQuads rAs (peelHeadsTails chs).1).2.1 (peelHeadsTails (peelHeadsTails p2b_cur).2).1 (peelHeadsTails (peelHeadsTails p2r_cur).2).1
      b1 b2 b3 b4 b5 b6 b7 = (c1, c2, c3, c4, c5, c6, c7))
    (hd : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w2 (spStep (Nat.add u 2) (spStep (Nat.add u 1) (spStep u spCur).2).2).1
      (evalKColQuads rAs (peelHeadsTails chs).1).2.2.1 (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).1 (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).1
      c1 c2 c3 c4 c5 c6 c7 = (d1, d2, d3, d4, d5, d6, d7))
    (he : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w3 (spStep (Nat.add u 3) (spStep (Nat.add u 2) (spStep (Nat.add u 1) (spStep u spCur).2).2).2).1
      (evalKColQuads rAs (peelHeadsTails chs).1).2.2.2 (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2).1 (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2).1
      d1 d2 d3 d4 d5 d6 d7 = (e1, e2, e3, e4, e5, e6, e7)) :
    egRowChunks mkB mkR p0B_s p0R_s dmB dmR c4R u rAs (w0 :: w1 :: w2 :: w3 :: ws)
      chs p2b_cur spCur p2r_cur a1 a2 a3 a4 a5 a6 a7 =
    egRowChunks mkB mkR p0B_s p0R_s dmB dmR c4R (Nat.add u 4) rAs ws (peelHeadsTails chs).2
      (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2).2
      (spStep (Nat.add u 3) (spStep (Nat.add u 2) (spStep (Nat.add u 1) (spStep u spCur).2).2).2).2
      (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2).2
      e1 e2 e3 e4 e5 e6 e7 := by
  simp only [egRowChunks]
  change (match egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w0 (spStep u spCur).1
      (evalKColQuads rAs (peelHeadsTails chs).1).1 (peelHeadsTails p2b_cur).1 (peelHeadsTails p2r_cur).1
      a1 a2 a3 a4 a5 a6 a7 with
    | (b1, b2, b3, b4, b5, b6, b7) =>
      match egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w1 (spStep (Nat.add u 1) (spStep u spCur).2).1
          (evalKColQuads rAs (peelHeadsTails chs).1).2.1 (peelHeadsTails (peelHeadsTails p2b_cur).2).1 (peelHeadsTails (peelHeadsTails p2r_cur).2).1
          b1 b2 b3 b4 b5 b6 b7 with
      | (c1, c2, c3, c4, c5, c6, c7) =>
        match egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w2 (spStep (Nat.add u 2) (spStep (Nat.add u 1) (spStep u spCur).2).2).1
            (evalKColQuads rAs (peelHeadsTails chs).1).2.2.1 (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).1 (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).1
            c1 c2 c3 c4 c5 c6 c7 with
        | (d1, d2, d3, d4, d5, d6, d7) =>
          match egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R w3 (spStep (Nat.add u 3) (spStep (Nat.add u 2) (spStep (Nat.add u 1) (spStep u spCur).2).2).2).1
              (evalKColQuads rAs (peelHeadsTails chs).1).2.2.2 (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2).1 (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2).1
              d1 d2 d3 d4 d5 d6 d7 with
          | (e1, e2, e3, e4, e5, e6, e7) =>
            egRowChunks mkB mkR p0B_s p0R_s dmB dmR c4R (Nat.add u 4) rAs ws (peelHeadsTails chs).2
              (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2).2
              (spStep (Nat.add u 3) (spStep (Nat.add u 2) (spStep (Nat.add u 1) (spStep u spCur).2).2).2).2
              (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2).2
              e1 e2 e3 e4 e5 e6 e7) = _
  rw [hb]; dsimp only; rw [hc]; dsimp only; rw [hd]; dsimp only; rw [he]

private lemma egEdgeRows_spec (k : ℕ) (wa wc mkB mkR dmB dmR c4R : List ℕ)
    (chs p2Bs p2Rs : List (List ℕ)) (spF02 p0Bs p0Rs : List (List ℕ))
    (A : ℕ → ℕ → ℕ → ℕ)
    (G1 G2 G3 G4 G5 G6 G7 : ℕ → ℕ)
    (hrow : ∀ (s : ℕ), s < 40 → ∀ (rAs p0B_s p0R_s : List ℕ),
      rAs.length = k → p0B_s.length = k → p0R_s.length = k →
      (∀ i < k, rAs[i]! = polyEval B71 40 (A i s)) →
      (∀ i < k, p0B_s[i]! = (p0Bs[i]!)[s]!) →
      (∀ i < k, p0R_s[i]! = (p0Rs[i]!)[s]!) →
      let r := egRowChunks mkB mkR p0B_s p0R_s dmB dmR c4R 0 rAs wc chs p2Bs spF02[s]! p2Rs 0 0 0 0 0 0 0
      r.1 = G1 s ∧ r.2.1 = G2 s ∧ r.2.2.1 = G3 s ∧ r.2.2.2.1 = G4 s ∧
      r.2.2.2.2.1 = G5 s ∧ r.2.2.2.2.2.1 = G6 s ∧ r.2.2.2.2.2.2 = G7 s) :
    ∀ (m off : ℕ) (was : List ℕ) (spFs pAsC p0BC p0RC : List (List ℕ))
      (a1 a2 a3 a4 a5 a6 a7 : ℕ),
      off + m = 40 → was.length = m → spFs.length = m →
      pAsC.length = k → p0BC.length = k → p0RC.length = k →
      (∀ s < m, was[s]! = wa[off + s]!) →
      (∀ s < m, spFs[s]! = spF02[off + s]!) →
      (∀ i < k, (pAsC[i]!).length = m ∧ ∀ s < m, (pAsC[i]!)[s]! = polyEval B71 40 (A i (off + s))) →
      (∀ i < k, (p0BC[i]!).length = m ∧ ∀ s < m, (p0BC[i]!)[s]! = (p0Bs[i]!)[off + s]!) →
      (∀ i < k, (p0RC[i]!).length = m ∧ ∀ s < m, (p0RC[i]!)[s]! = (p0Rs[i]!)[off + s]!) →
      let res := egEdgeRows wc mkB mkR dmB dmR c4R chs p2Bs p2Rs
        was spFs pAsC p0BC p0RC a1 a2 a3 a4 a5 a6 a7
      res.1 = a1 + ∑ s ∈ Finset.range m, wa[off + s]! * G1 (off + s) ∧
      res.2.1 = a2 + ∑ s ∈ Finset.range m, wa[off + s]! * G2 (off + s) ∧
      res.2.2.1 = a3 + ∑ s ∈ Finset.range m, wa[off + s]! * G3 (off + s) ∧
      res.2.2.2.1 = a4 + ∑ s ∈ Finset.range m, wa[off + s]! * G4 (off + s) ∧
      res.2.2.2.2.1 = a5 + ∑ s ∈ Finset.range m, wa[off + s]! * G5 (off + s) ∧
      res.2.2.2.2.2.1 = a6 + ∑ s ∈ Finset.range m, wa[off + s]! * G6 (off + s) ∧
      res.2.2.2.2.2.2 = a7 + ∑ s ∈ Finset.range m, wa[off + s]! * G7 (off + s) := by
  intro m; induction m with
  | zero =>
    intro off was spFs _ _ _ a1 a2 a3 a4 a5 a6 a7 _ hwas hspFs _ _ _ _ _ _ _ _
    rcases was with _ | _
    · rcases spFs with _ | _
      · simp [egEdgeRows]
      · simp at hspFs
    · simp at hwas
  | succ m ih =>
    intro off was spFs pAsC p0BC p0RC a1 a2 a3 a4 a5 a6 a7
      hom hwas hspFs hpAC hp0BC hp0RC hwasE hspFE hpAE hp0BE hp0RE
    rcases was with _ | ⟨w, ws⟩; · simp at hwas
    rcases spFs with _ | ⟨spF, spFs⟩; · simp at hspFs
    have hw0 : w = wa[off]! := by simpa using hwasE 0 (by omega)
    have hsp0 : spF = spF02[off]! := by simpa using hspFE 0 (by omega)
    have hpA := peelHeadsTails_spec m pAsC (fun i hi => (hpAE i (by omega)).1)
    have hp0B' := peelHeadsTails_spec m p0BC (fun i hi => (hp0BE i (by omega)).1)
    have hp0R' := peelHeadsTails_spec m p0RC (fun i hi => (hp0RE i (by omega)).1)
    have hrc := hrow off (by omega) (peelHeadsTails pAsC).1 (peelHeadsTails p0BC).1 (peelHeadsTails p0RC).1
      (by omega) (by omega) (by omega)
      (fun i hi => by rw [hpA.2.2.1 i (by omega)]; simpa using (hpAE i hi).2 0 (by omega))
      (fun i hi => by rw [hp0B'.2.2.1 i (by omega)]; simpa using (hp0BE i hi).2 0 (by omega))
      (fun i hi => by rw [hp0R'.2.2.1 i (by omega)]; simpa using (hp0RE i hi).2 0 (by omega))
    rcases hr : egRowChunks mkB mkR (peelHeadsTails p0BC).1 (peelHeadsTails p0RC).1 dmB dmR c4R 0
      (peelHeadsTails pAsC).1 wc chs p2Bs spF02[off]! p2Rs 0 0 0 0 0 0 0 with ⟨r1, r2, r3, r4, r5, r6, r7⟩
    rw [hr] at hrc; dsimp only at hrc
    have ih' := ih (off + 1) ws spFs (peelHeadsTails pAsC).2 (peelHeadsTails p0BC).2 (peelHeadsTails p0RC).2
      (a1 + wa[off]! * r1) (a2 + wa[off]! * r2) (a3 + wa[off]! * r3) (a4 + wa[off]! * r4)
      (a5 + wa[off]! * r5) (a6 + wa[off]! * r6) (a7 + wa[off]! * r7)
      (by omega) (by simpa using hwas) (by simpa using hspFs)
      (by omega) (by omega) (by omega)
      (fun s hs => by simpa [show off + (s + 1) = off + 1 + s by omega] using hwasE (s + 1) (by omega))
      (fun s hs => by simpa [show off + (s + 1) = off + 1 + s by omega] using hspFE (s + 1) (by omega))
      (fun i hi => ⟨(hpA.2.2.2 i (by omega)).1, fun s hs => by
        rw [(hpA.2.2.2 i (by omega)).2 s hs, (hpAE i hi).2 (s + 1) (by omega), show off + (s + 1) = off + 1 + s by omega]⟩)
      (fun i hi => ⟨(hp0B'.2.2.2 i (by omega)).1, fun s hs => by
        rw [(hp0B'.2.2.2 i (by omega)).2 s hs, (hp0BE i hi).2 (s + 1) (by omega), show off + (s + 1) = off + 1 + s by omega]⟩)
      (fun i hi => ⟨(hp0R'.2.2.2 i (by omega)).1, fun s hs => by
        rw [(hp0R'.2.2.2 i (by omega)).2 s hs, (hp0RE i hi).2 (s + 1) (by omega), show off + (s + 1) = off + 1 + s by omega]⟩)
    have hstep : egEdgeRows wc mkB mkR dmB dmR c4R chs p2Bs p2Rs
        (w :: ws) (spF :: spFs) pAsC p0BC p0RC a1 a2 a3 a4 a5 a6 a7 =
        egEdgeRows wc mkB mkR dmB dmR c4R chs p2Bs p2Rs
          ws spFs (peelHeadsTails pAsC).2 (peelHeadsTails p0BC).2 (peelHeadsTails p0RC).2
          (a1 + wa[off]! * r1) (a2 + wa[off]! * r2) (a3 + wa[off]! * r3) (a4 + wa[off]! * r4)
          (a5 + wa[off]! * r5) (a6 + wa[off]! * r6) (a7 + wa[off]! * r7) := by
      simp only [egEdgeRows, hw0, hsp0, hr, nat_add_eq, nat_mul_eq]
    have hsum1 : ∀ G : ℕ → ℕ,
        ∑ s ∈ Finset.range (m + 1), wa[off + s]! * G (off + s) =
          wa[off]! * G off + ∑ s ∈ Finset.range m, wa[off + 1 + s]! * G (off + 1 + s) := by
      intro G
      rw [Finset.sum_range_succ']; simp only [Nat.add_zero]
      have hcg : ∑ s ∈ Finset.range m, wa[off + (s + 1)]! * G (off + (s + 1)) =
          ∑ s ∈ Finset.range m, wa[off + 1 + s]! * G (off + 1 + s) := by
        apply Finset.sum_congr rfl; intro s _; rw [show off + (s + 1) = off + 1 + s by omega]
      rw [hcg]; ring
    dsimp only; rw [hstep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ih'.1, hrc.1, hsum1 G1]; ring
    · rw [ih'.2.1, hrc.2.1, hsum1 G2]; ring
    · rw [ih'.2.2.1, hrc.2.2.1, hsum1 G3]; ring
    · rw [ih'.2.2.2.1, hrc.2.2.2.1, hsum1 G4]; ring
    · rw [ih'.2.2.2.2.1, hrc.2.2.2.2.1, hsum1 G5]; ring
    · rw [ih'.2.2.2.2.2.1, hrc.2.2.2.2.2.1, hsum1 G6]; ring
    · rw [ih'.2.2.2.2.2.2, hrc.2.2.2.2.2.2, hsum1 G7]; ring

theorem evalEGEdgePre_spec (k : ℕ) (wa wc : List ℕ) (spF02 : List (List ℕ))
    (pAs pCs p0Bs p0Rs p2Bs p2Rs : List (List ℕ))
    (mkB mkR dmB dmR c4R : List ℕ)
    (A C : ℕ → ℕ → ℕ → ℕ)
    (hwa : wa.length = 40) (hwc : wc.length = 40) (hsp : spF02.length = 40)
    (hvsp : ∀ s < 40, spRowValid 0 (spF02[s]!) = true)
    (hpAs : pAs.length = k) (hpCs : pCs.length = k)
    (hp0B : p0Bs.length = k) (hp0R : p0Rs.length = k)
    (hp2B : p2Bs.length = k) (hp2R : p2Rs.length = k)
    (hmkB : mkB.length = k) (hmkR : mkR.length = k)
    (hdmB : dmB.length = k) (hdmR : dmR.length = k)
    (hc4R : c4R = [] ∨ c4R.length = k)
    (hpAsL : ∀ i < k, (pAs[i]!).length = 40) (hpCsL : ∀ i < k, (pCs[i]!).length = 40)
    (hp0BL : ∀ i < k, (p0Bs[i]!).length = 40) (hp0RL : ∀ i < k, (p0Rs[i]!).length = 40)
    (hp2BL : ∀ i < k, (p2Bs[i]!).length = 40) (hp2RL : ∀ i < k, (p2Rs[i]!).length = 40)
    (hAb : ∀ i < k, ∀ s < 40, ∀ t < 40, A i s t ≤ D_DEN)
    (hCb : ∀ i < k, ∀ u < 40, ∀ t < 40, C i u t ≤ 100000 * D_DEN)
    (hA : ∀ i < k, ∀ s < 40, (pAs[i]!)[s]! = polyEval B71 40 (A i s))
    (hC : ∀ i < k, ∀ u < 40, (pCs[i]!)[u]! = polyEval B71 40 (fun j => C i u (39 - j))) :
    let B (i s u : ℕ) := ∑ t ∈ Finset.range 40, A i s t * C i u t
    let f02 (s u : ℕ) := spLookup (spF02[s]!) u
    let res := evalEGEdgePre wa wc spF02 pAs pCs p0Bs p0Rs p2Bs p2Rs mkB mkR dmB dmR c4R
    res.1 = ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkB[i]! ∧
    res.2.1 = ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Bs[i]!)[s]! + (p2Bs[i]!)[u]!) ∧
    res.2.2.1 = ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! * f02 s u *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (if (dmB[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0) ∧
    res.2.2.2.1 = ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkR[i]! ∧
    res.2.2.2.2.1 = ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Rs[i]!)[s]! + (p2Rs[i]!)[u]!) ∧
    res.2.2.2.2.2.1 = ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! * f02 s u *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (if (dmR[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0) ∧
    res.2.2.2.2.2.2 =
      if c4R.isEmpty then 0
      else ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (if (c4R[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0) := by
  dsimp only
  simp only [evalEGEdgePre, forceListHead_eq, forceNatList_eq, forceChunkLists_eq, forceVecList_eq]
  let B (i s u : ℕ) := ∑ t ∈ Finset.range 40, A i s t * C i u t
  let f02 (s u : ℕ) := spLookup (spF02[s]!) u
  have hchs_len : (pCs.map group4_71).length = k := by simp [hpCs]
  have hchs_spec : ∀ i < k, ((pCs.map group4_71)[i]!).length = 10 ∧
      ∀ c < 10, ((pCs.map group4_71)[i]!)[c]! =
        pack4ColsPoly B71 40 (C i (4 * c)) (C i (4 * c + 1)) (C i (4 * c + 2)) (C i (4 * c + 3)) := by
    intro i hi
    have hget : (pCs.map group4_71)[i]! = group4_71 (pCs[i]!) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : i < pCs.length)]
      simp [show i < pCs.length by omega]
    rw [hget]
    exact group4_71_spec (C i) (pCs[i]!) (hpCsL i hi) (hC i hi)
  have hdoCol : ∀ (s u : ℕ) (hs : s < 40) (hu : u < 40)
      (vs p0B_s p0R_s p2B_u p2R_u : List ℕ)
      (a1 a2 a3 a4 a5 a6 a7 : ℕ),
      vs.length = k → p0B_s.length = k → p0R_s.length = k → p2B_u.length = k → p2R_u.length = k →
      (∀ i < k, vs[i]! = B i s u) →
      (∀ i < k, p0B_s[i]! = (p0Bs[i]!)[s]!) → (∀ i < k, p0R_s[i]! = (p0Rs[i]!)[s]!) →
      (∀ i < k, p2B_u[i]! = (p2Bs[i]!)[u]!) → (∀ i < k, p2R_u[i]! = (p2Rs[i]!)[u]!) →
      let out := egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R wc[u]! (f02 s u) vs p2B_u p2R_u a1 a2 a3 a4 a5 a6 a7
      out.1 = a1 + wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkB[i]! ∧
      out.2.1 = a2 + wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Bs[i]!)[s]! + (p2Bs[i]!)[u]!) ∧
      out.2.2.1 = a3 + wc[u]! * f02 s u *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (if (dmB[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0) ∧
      out.2.2.2.1 = a4 + wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkR[i]! ∧
      out.2.2.2.2.1 = a5 + wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Rs[i]!)[s]! + (p2Rs[i]!)[u]!) ∧
      out.2.2.2.2.2.1 = a6 + wc[u]! * f02 s u *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (if (dmR[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0) ∧
      out.2.2.2.2.2.2 = a7 +
        (if c4R.isEmpty then 0 else wc[u]! *
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (if (c4R[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)) := by
    intro s u _ _ vs p0Bs_ p0Rs_ p2Bu p2Ru a1 a2 a3 a4 a5 a6 a7 hvs hp0b hp0r hp2b hp2r
      hvsE hp0bE hp0rE hp2bE hp2rE
    have hc4q : (if c4R.isEmpty then 0 else wc[u]! * quadFormBitmask vs vs c4R 0) =
        (if c4R.isEmpty then 0 else wc[u]! *
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (if (c4R[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)) := by
      rcases hc4R with hnil | hlen
      · simp [hnil]
      · split_ifs
        · rfl
        · rw [quadFormBitmask_spec (hvs.trans hlen.symm), hvs]
          apply congrArg (wc[u]! * ·)
          apply Finset.sum_congr rfl; intro i hi
          apply Finset.sum_congr rfl; intro j hj
          rw [hvsE i (Finset.mem_range.mp hi), hvsE j (Finset.mem_range.mp hj)]
    by_cases hf0 : f02 s u = 0
    · dsimp only [egDoCol]
      simp only [hf0, show Nat.beq 0 0 = true from rfl, ite_true, nat_add_eq, nat_mul_eq]
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by rw [hc4q]⟩
    · have hb : Nat.beq (f02 s u) 0 = false := by
        cases h : Nat.beq (f02 s u) 0
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hf0
      have hacc := egAccumVec_spec (f02 s u) vs mkB mkR p0Bs_ p0Rs_ p2Bu p2Ru 0 0 0 0
        (hmkB.trans hvs.symm) (hmkR.trans hvs.symm) (hp0b.trans hvs.symm)
        (hp0r.trans hvs.symm) (hp2b.trans hvs.symm) (hp2r.trans hvs.symm)
      simp only [zero_add, hvs] at hacc
      have hdmBq : quadFormBitmask vs vs dmB 0 =
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (if (dmB[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0) := by
        rw [quadFormBitmask_spec (hvs.trans hdmB.symm), hvs]
        apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
        rw [hvsE i (Finset.mem_range.mp hi), hvsE j (Finset.mem_range.mp hj)]
      have hdmRq : quadFormBitmask vs vs dmR 0 =
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (if (dmR[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0) := by
        rw [quadFormBitmask_spec (hvs.trans hdmR.symm), hvs]
        apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
        rw [hvsE i (Finset.mem_range.mp hi), hvsE j (Finset.mem_range.mp hj)]
      dsimp only [egDoCol]; simp only [hb, Bool.false_eq_true, ite_false, nat_add_eq, nat_mul_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [hc4q]⟩
      · rw [hacc.1, Finset.mul_sum, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro i hi; rw [hvsE i (Finset.mem_range.mp hi)]; ring
      · rw [hacc.2.1, Finset.mul_sum, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [hvsE i hi', hp0bE i hi', hp2bE i hi']; ring
      · rw [hdmBq]
      · rw [hacc.2.2.1, Finset.mul_sum, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro i hi; rw [hvsE i (Finset.mem_range.mp hi)]; ring
      · rw [hacc.2.2.2, Finset.mul_sum, Finset.mul_sum]; congr 1
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [hvsE i hi', hp0rE i hi', hp2rE i hi']; ring
      · rw [hdmRq]
  have hchunks : ∀ (s : ℕ) (hs : s < 40) (rAs p0B_s p0R_s : List ℕ),
      rAs.length = k → p0B_s.length = k → p0R_s.length = k →
      (∀ i < k, rAs[i]! = polyEval B71 40 (A i s)) →
      (∀ i < k, p0B_s[i]! = (p0Bs[i]!)[s]!) →
      (∀ i < k, p0R_s[i]! = (p0Rs[i]!)[s]!) →
      ∀ (m off : ℕ) (ws : List ℕ) (chs p2b_cur : List (List ℕ)) (spCur : List ℕ) (p2r_cur : List (List ℕ))
        (a1 a2 a3 a4 a5 a6 a7 : ℕ),
        off + m = 10 → ws.length = 4 * m →
        chs.length = k → p2b_cur.length = k → p2r_cur.length = k →
        (∀ j < 4 * m, ws[j]! = wc[4 * off + j]!) →
        (∀ i < k, (chs[i]!).length = m ∧ ∀ c < m, (chs[i]!)[c]! =
          pack4ColsPoly B71 40 (C i (4 * (off + c))) (C i (4 * (off + c) + 1))
            (C i (4 * (off + c) + 2)) (C i (4 * (off + c) + 3))) →
        (∀ i < k, (p2b_cur[i]!).length = 4 * m ∧ ∀ j < 4 * m, (p2b_cur[i]!)[j]! = (p2Bs[i]!)[4 * off + j]!) →
        (∀ i < k, (p2r_cur[i]!).length = 4 * m ∧ ∀ j < 4 * m, (p2r_cur[i]!)[j]! = (p2Rs[i]!)[4 * off + j]!) →
        spRowValid (4 * off) spCur = true →
        (∀ u, 4 * off ≤ u → spLookup spCur u = f02 s u) →
        let res := egRowChunks mkB mkR p0B_s p0R_s dmB dmR c4R (4 * off) rAs ws chs p2b_cur spCur p2r_cur
          a1 a2 a3 a4 a5 a6 a7
        res.1 = a1 + ∑ j ∈ Finset.range (4 * m),
          wc[4 * off + j]! * f02 s (4 * off + j) * ∑ i ∈ Finset.range k, B i s (4 * off + j) * mkB[i]! ∧
        res.2.1 = a2 + ∑ j ∈ Finset.range (4 * m),
          wc[4 * off + j]! * f02 s (4 * off + j) *
            ∑ i ∈ Finset.range k, B i s (4 * off + j) * ((p0Bs[i]!)[s]! + (p2Bs[i]!)[4 * off + j]!) ∧
        res.2.2.1 = a3 + ∑ j ∈ Finset.range (4 * m),
          wc[4 * off + j]! * f02 s (4 * off + j) *
            ∑ i ∈ Finset.range k, ∑ j' ∈ Finset.range k,
              (if (dmB[i]! >>> j') % 2 = 1 then B i s (4 * off + j) * B j' s (4 * off + j) else 0) ∧
        res.2.2.2.1 = a4 + ∑ j ∈ Finset.range (4 * m),
          wc[4 * off + j]! * f02 s (4 * off + j) * ∑ i ∈ Finset.range k, B i s (4 * off + j) * mkR[i]! ∧
        res.2.2.2.2.1 = a5 + ∑ j ∈ Finset.range (4 * m),
          wc[4 * off + j]! * f02 s (4 * off + j) *
            ∑ i ∈ Finset.range k, B i s (4 * off + j) * ((p0Rs[i]!)[s]! + (p2Rs[i]!)[4 * off + j]!) ∧
        res.2.2.2.2.2.1 = a6 + ∑ j ∈ Finset.range (4 * m),
          wc[4 * off + j]! * f02 s (4 * off + j) *
            ∑ i ∈ Finset.range k, ∑ j' ∈ Finset.range k,
              (if (dmR[i]! >>> j') % 2 = 1 then B i s (4 * off + j) * B j' s (4 * off + j) else 0) ∧
        res.2.2.2.2.2.2 = a7 + ∑ j ∈ Finset.range (4 * m),
          (if c4R.isEmpty then 0 else wc[4 * off + j]! *
            ∑ i ∈ Finset.range k, ∑ j' ∈ Finset.range k,
              (if (c4R[i]! >>> j') % 2 = 1 then B i s (4 * off + j) * B j' s (4 * off + j) else 0)) := by
    intro s hs rAs p0B_s p0R_s hrAs hp0b hp0r hrAsE hp0bE hp0rE m
    induction m with
    | zero =>
      intro off ws _ _ _ _ a1 a2 a3 a4 a5 a6 a7 _ hws _ _ _ _ _ _ _ _ _
      rcases ws with _ | _
      · simp [egRowChunks]
      · simp at hws
    | succ m ih =>
      intro off ws chs p2b_cur spCur p2r_cur a1 a2 a3 a4 a5 a6 a7
        hom hws hchs hp2b hp2r hwsE hchsE hp2bE hp2rE hvspC hspE
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, ws⟩⟩⟩⟩; · simp at hws
      · simp at hws; omega
      · simp at hws; omega
      · simp at hws; omega
      have hpc := peelHeadsTails_spec m chs (fun i hi => (hchsE i (hchs ▸ hi)).1)
      have hq := evalKColQuads_spec (fun i t => if i < k then A i s t else 0)
        (fun i t => if i < k then C i (4 * off) t else 0)
        (fun i t => if i < k then C i (4 * off + 1) t else 0)
        (fun i t => if i < k then C i (4 * off + 2) t else 0)
        (fun i t => if i < k then C i (4 * off + 3) t else 0)
        (fun i t ht => by
          split_ifs with h
          · exact hAb i h s hs t ht
          · exact Nat.zero_le _)
        (fun i t ht => by
          split_ifs with h
          · exact hCb i h (4 * off) (by omega) t ht
          · exact Nat.zero_le _)
        (fun i t ht => by
          split_ifs with h
          · exact hCb i h (4 * off + 1) (by omega) t ht
          · exact Nat.zero_le _)
        (fun i t ht => by
          split_ifs with h
          · exact hCb i h (4 * off + 2) (by omega) t ht
          · exact Nat.zero_le _)
        (fun i t ht => by
          split_ifs with h
          · exact hCb i h (4 * off + 3) (by omega) t ht
          · exact Nat.zero_le _)
        0 rAs (peelHeadsTails chs).1 (hrAs.trans (hpc.1.trans hchs).symm)
        (fun i hi => by
          have hi' : i < k := hrAs ▸ hi
          rw [hrAsE i hi', Nat.zero_add]
          unfold polyEval; apply Finset.sum_congr rfl; intro t _; simp [hi'])
        (fun i hi => by
          have hi' : i < k := (hpc.1.trans hchs) ▸ hi
          rw [hpc.2.2.1 i (hpc.1 ▸ hi), (hchsE i hi').2 0 (Nat.zero_lt_succ m), Nat.zero_add, Nat.add_zero]
          unfold pack4ColsPoly polyEval
          simp [hi'])
      have hsp0 := spStep_spec (4 * off) spCur hvspC
      have hsp1 := spStep_spec (4 * off + 1) (spStep (4 * off) spCur).2 hsp0.2.1
      have hsp2 := spStep_spec (4 * off + 2) (spStep (4 * off + 1) (spStep (4 * off) spCur).2).2 hsp1.2.1
      have hsp3 := spStep_spec (4 * off + 3) (spStep (4 * off + 2) (spStep (4 * off + 1) (spStep (4 * off) spCur).2).2).2 hsp2.2.1
      have hf0 : (spStep (4 * off) spCur).1 = f02 s (4 * off) := by rw [hsp0.1, hspE _ le_rfl]
      have hf1 : (spStep (4 * off + 1) (spStep (4 * off) spCur).2).1 = f02 s (4 * off + 1) := by
        rw [hsp1.1, hsp0.2.2 _ (by omega), hspE _ (by omega)]
      have hf2 : (spStep (4 * off + 2) (spStep (4 * off + 1) (spStep (4 * off) spCur).2).2).1 = f02 s (4 * off + 2) := by
        rw [hsp2.1, hsp1.2.2 _ (by omega), hsp0.2.2 _ (by omega), hspE _ (by omega)]
      have hf3 : (spStep (4 * off + 3) (spStep (4 * off + 2) (spStep (4 * off + 1) (spStep (4 * off) spCur).2).2).2).1 = f02 s (4 * off + 3) := by
        rw [hsp3.1, hsp2.2.2 _ (by omega), hsp1.2.2 _ (by omega), hsp0.2.2 _ (by omega), hspE _ (by omega)]
      have hB0 := peelHeadsTails_spec (4 * m + 3) p2b_cur (fun i hi => (hp2bE i (hp2b ▸ hi)).1)
      have hB1 := peelHeadsTails_spec (4 * m + 2) (peelHeadsTails p2b_cur).2 (fun i hi => (hB0.2.2.2 i (hB0.2.1 ▸ hi)).1)
      have hB2 := peelHeadsTails_spec (4 * m + 1) (peelHeadsTails (peelHeadsTails p2b_cur).2).2 (fun i hi => (hB1.2.2.2 i (hB1.2.1 ▸ hi)).1)
      have hB3 := peelHeadsTails_spec (4 * m) (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2 (fun i hi => (hB2.2.2.2 i (hB2.2.1 ▸ hi)).1)
      have hR0 := peelHeadsTails_spec (4 * m + 3) p2r_cur (fun i hi => (hp2rE i (hp2r ▸ hi)).1)
      have hR1 := peelHeadsTails_spec (4 * m + 2) (peelHeadsTails p2r_cur).2 (fun i hi => (hR0.2.2.2 i (hR0.2.1 ▸ hi)).1)
      have hR2 := peelHeadsTails_spec (4 * m + 1) (peelHeadsTails (peelHeadsTails p2r_cur).2).2 (fun i hi => (hR1.2.2.2 i (hR1.2.1 ▸ hi)).1)
      have hR3 := peelHeadsTails_spec (4 * m) (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2 (fun i hi => (hR2.2.2.2 i (hR2.2.1 ▸ hi)).1)
      have hw0 : w0 = wc[4 * off]! := by simpa using hwsE 0 (by omega)
      have hw1 : w1 = wc[4 * off + 1]! := by simpa using hwsE 1 (by omega)
      have hw2 : w2 = wc[4 * off + 2]! := by simpa using hwsE 2 (by omega)
      have hw3 : w3 = wc[4 * off + 3]! := by simpa using hwsE 3 (by omega)
      have hq0E : ∀ i < k, (evalKColQuads rAs (peelHeadsTails chs).1).1[i]! = B i s (4 * off) := fun i hi => by
        rw [hq.2.2.2.2.1 i (hrAs.symm ▸ hi)]; apply Finset.sum_congr rfl; intro t _; simp [hi]
      have hq1E : ∀ i < k, (evalKColQuads rAs (peelHeadsTails chs).1).2.1[i]! = B i s (4 * off + 1) := fun i hi => by
        rw [hq.2.2.2.2.2.1 i (hrAs.symm ▸ hi)]; apply Finset.sum_congr rfl; intro t _; simp [hi]
      have hq2E : ∀ i < k, (evalKColQuads rAs (peelHeadsTails chs).1).2.2.1[i]! = B i s (4 * off + 2) := fun i hi => by
        rw [hq.2.2.2.2.2.2.1 i (hrAs.symm ▸ hi)]; apply Finset.sum_congr rfl; intro t _; simp [hi]
      have hq3E : ∀ i < k, (evalKColQuads rAs (peelHeadsTails chs).1).2.2.2[i]! = B i s (4 * off + 3) := fun i hi => by
        rw [hq.2.2.2.2.2.2.2 i (hrAs.symm ▸ hi)]; apply Finset.sum_congr rfl; intro t _; simp [hi]
      have hc0 := hdoCol s (4 * off) hs (by omega) _ p0B_s p0R_s _ _ a1 a2 a3 a4 a5 a6 a7
        (hq.1.trans hrAs) hp0b hp0r (hB0.1.trans hp2b) (hR0.1.trans hp2r) hq0E hp0bE hp0rE
        (fun i hi => by rw [hB0.2.2.1 i (hp2b.symm ▸ hi)]; simpa using (hp2bE i hi).2 0 (Nat.zero_lt_succ _))
        (fun i hi => by rw [hR0.2.2.1 i (hp2r.symm ▸ hi)]; simpa using (hp2rE i hi).2 0 (Nat.zero_lt_succ _))
      rcases hst1 : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R wc[4 * off]! (f02 s (4 * off))
        (evalKColQuads rAs (peelHeadsTails chs).1).1 (peelHeadsTails p2b_cur).1 (peelHeadsTails p2r_cur).1
        a1 a2 a3 a4 a5 a6 a7 with ⟨b1, b2, b3, b4, b5, b6, b7⟩
      rw [hst1] at hc0; dsimp only at hc0
      have hc1 := hdoCol s (4 * off + 1) hs (by omega) _ p0B_s p0R_s _ _ b1 b2 b3 b4 b5 b6 b7
        (hq.2.1.trans hrAs) hp0b hp0r (hB1.1.trans (hB0.2.1.trans hp2b)) (hR1.1.trans (hR0.2.1.trans hp2r)) hq1E hp0bE hp0rE
        (fun i hi => by rw [hB1.2.2.1 i ((hB0.2.1.trans hp2b).symm ▸ hi), (hB0.2.2.2 i (hp2b.symm ▸ hi)).2 0 (Nat.zero_lt_succ _)]; simpa using (hp2bE i hi).2 1 (by omega))
        (fun i hi => by rw [hR1.2.2.1 i ((hR0.2.1.trans hp2r).symm ▸ hi), (hR0.2.2.2 i (hp2r.symm ▸ hi)).2 0 (Nat.zero_lt_succ _)]; simpa using (hp2rE i hi).2 1 (by omega))
      rcases hst2 : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R wc[4 * off + 1]! (f02 s (4 * off + 1))
        (evalKColQuads rAs (peelHeadsTails chs).1).2.1
        (peelHeadsTails (peelHeadsTails p2b_cur).2).1
        (peelHeadsTails (peelHeadsTails p2r_cur).2).1
        b1 b2 b3 b4 b5 b6 b7 with ⟨c1, c2, c3, c4, c5, c6, c7⟩
      rw [hst2] at hc1; dsimp only at hc1
      have hc2 := hdoCol s (4 * off + 2) hs (by omega) _ p0B_s p0R_s _ _ c1 c2 c3 c4 c5 c6 c7
        (hq.2.2.1.trans hrAs) hp0b hp0r (hB2.1.trans (hB1.2.1.trans (hB0.2.1.trans hp2b))) (hR2.1.trans (hR1.2.1.trans (hR0.2.1.trans hp2r))) hq2E hp0bE hp0rE
        (fun i hi => by rw [hB2.2.2.1 i ((hB1.2.1.trans (hB0.2.1.trans hp2b)).symm ▸ hi), (hB1.2.2.2 i ((hB0.2.1.trans hp2b).symm ▸ hi)).2 0 (Nat.zero_lt_succ _), (hB0.2.2.2 i (hp2b.symm ▸ hi)).2 1 (by omega)]; simpa using (hp2bE i hi).2 2 (by omega))
        (fun i hi => by rw [hR2.2.2.1 i ((hR1.2.1.trans (hR0.2.1.trans hp2r)).symm ▸ hi), (hR1.2.2.2 i ((hR0.2.1.trans hp2r).symm ▸ hi)).2 0 (Nat.zero_lt_succ _), (hR0.2.2.2 i (hp2r.symm ▸ hi)).2 1 (by omega)]; simpa using (hp2rE i hi).2 2 (by omega))
      rcases hst3 : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R wc[4 * off + 2]! (f02 s (4 * off + 2))
        (evalKColQuads rAs (peelHeadsTails chs).1).2.2.1
        (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).1
        (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).1
        c1 c2 c3 c4 c5 c6 c7 with ⟨d1, d2, d3, d4, d5, d6, d7⟩
      rw [hst3] at hc2; dsimp only at hc2
      have hc3 := hdoCol s (4 * off + 3) hs (by omega) _ p0B_s p0R_s _ _ d1 d2 d3 d4 d5 d6 d7
        (hq.2.2.2.1.trans hrAs) hp0b hp0r (hB3.1.trans (hB2.2.1.trans (hB1.2.1.trans (hB0.2.1.trans hp2b)))) (hR3.1.trans (hR2.2.1.trans (hR1.2.1.trans (hR0.2.1.trans hp2r)))) hq3E hp0bE hp0rE
        (fun i hi => by rw [hB3.2.2.1 i ((hB2.2.1.trans (hB1.2.1.trans (hB0.2.1.trans hp2b))).symm ▸ hi), (hB2.2.2.2 i ((hB1.2.1.trans (hB0.2.1.trans hp2b)).symm ▸ hi)).2 0 (Nat.zero_lt_succ _), (hB1.2.2.2 i ((hB0.2.1.trans hp2b).symm ▸ hi)).2 1 (by omega), (hB0.2.2.2 i (hp2b.symm ▸ hi)).2 2 (by omega)]; simpa using (hp2bE i hi).2 3 (by omega))
        (fun i hi => by rw [hR3.2.2.1 i ((hR2.2.1.trans (hR1.2.1.trans (hR0.2.1.trans hp2r))).symm ▸ hi), (hR2.2.2.2 i ((hR1.2.1.trans (hR0.2.1.trans hp2r)).symm ▸ hi)).2 0 (Nat.zero_lt_succ _), (hR1.2.2.2 i ((hR0.2.1.trans hp2r).symm ▸ hi)).2 1 (by omega), (hR0.2.2.2 i (hp2r.symm ▸ hi)).2 2 (by omega)]; simpa using (hp2rE i hi).2 3 (by omega))
      rcases hst4 : egDoCol mkB mkR p0B_s p0R_s dmB dmR c4R wc[4 * off + 3]! (f02 s (4 * off + 3))
        (evalKColQuads rAs (peelHeadsTails chs).1).2.2.2
        (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2).1
        (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2).1
        d1 d2 d3 d4 d5 d6 d7 with ⟨e1, e2, e3, e4, e5, e6, e7⟩
      rw [hst4] at hc3; dsimp only at hc3
      have hlenB1 : (peelHeadsTails p2b_cur).2.length = k := hB0.2.1.trans hp2b
      have hlenB2 : (peelHeadsTails (peelHeadsTails p2b_cur).2).2.length = k := hB1.2.1.trans hlenB1
      have hlenB3 : (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2.length = k := hB2.2.1.trans hlenB2
      have hlenR1 : (peelHeadsTails p2r_cur).2.length = k := hR0.2.1.trans hp2r
      have hlenR2 : (peelHeadsTails (peelHeadsTails p2r_cur).2).2.length = k := hR1.2.1.trans hlenR1
      have hlenR3 : (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2.length = k := hR2.2.1.trans hlenR2
      have hws' : ws.length = 4 * m := by simp at hws; omega
      have hom' : off + 1 + m = 10 := by omega
      have h4off : 4 * (off + 1) = 4 * off + 3 + 1 := by omega
      have ih' := ih (off + 1) ws (peelHeadsTails chs).2
        (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2).2
        (spStep (4 * off + 3) (spStep (4 * off + 2) (spStep (4 * off + 1) (spStep (4 * off) spCur).2).2).2).2
        (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2).2
        e1 e2 e3 e4 e5 e6 e7
        hom' hws' (hpc.2.1.trans hchs)
        (hB3.2.1.trans hlenB3)
        (hR3.2.1.trans hlenR3)
        (fun j hj => by
          have h1 := hwsE (j + 4) (Nat.lt_of_lt_of_eq (Nat.add_lt_add_right hj 4) (by ring))
          have h2 : 4 * off + (j + 4) = 4 * (off + 1) + j := by ring
          simpa only [List.getElem!_cons_succ, h2] using h1)
        (fun i hi => ⟨(hpc.2.2.2 i (hchs.symm ▸ hi)).1, fun c hc => by
          rw [(hpc.2.2.2 i (hchs.symm ▸ hi)).2 c hc,
              (hchsE i hi).2 (c + 1) (Nat.add_lt_add_right hc 1),
              show off + (c + 1) = off + 1 + c by ring]⟩)
        (fun i hi => ⟨(hB3.2.2.2 i (hlenB3.symm ▸ hi)).1, fun j hj => by
          rw [(hB3.2.2.2 i (hlenB3.symm ▸ hi)).2 j hj,
              (hB2.2.2.2 i (hlenB2.symm ▸ hi)).2 (j + 1) (Nat.add_lt_add_right hj 1),
              (hB1.2.2.2 i (hlenB1.symm ▸ hi)).2 (j + 2) (Nat.add_lt_add_right hj 2),
              (hB0.2.2.2 i (hp2b.symm ▸ hi)).2 (j + 3) (Nat.add_lt_add_right hj 3),
              (hp2bE i hi).2 (j + 4) (Nat.lt_of_lt_of_eq (Nat.add_lt_add_right hj 4) (by ring)),
              show 4 * off + (j + 4) = 4 * (off + 1) + j by ring]⟩)
        (fun i hi => ⟨(hR3.2.2.2 i (hlenR3.symm ▸ hi)).1, fun j hj => by
          rw [(hR3.2.2.2 i (hlenR3.symm ▸ hi)).2 j hj,
              (hR2.2.2.2 i (hlenR2.symm ▸ hi)).2 (j + 1) (Nat.add_lt_add_right hj 1),
              (hR1.2.2.2 i (hlenR1.symm ▸ hi)).2 (j + 2) (Nat.add_lt_add_right hj 2),
              (hR0.2.2.2 i (hp2r.symm ▸ hi)).2 (j + 3) (Nat.add_lt_add_right hj 3),
              (hp2rE i hi).2 (j + 4) (Nat.lt_of_lt_of_eq (Nat.add_lt_add_right hj 4) (by ring)),
              show 4 * off + (j + 4) = 4 * (off + 1) + j by ring]⟩)
        (h4off ▸ hsp3.2.1)
        (fun u hu => by
          have hu3 : 4 * off + 3 < u := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq (Nat.lt_succ_self (4 * off + 3)) h4off.symm) hu
          have hu2 : 4 * off + 2 < u := Nat.lt_trans (Nat.lt_succ_self _) hu3
          have hu1 : 4 * off + 1 < u := Nat.lt_trans (Nat.lt_succ_self _) hu2
          have hu0 : 4 * off < u := Nat.lt_trans (Nat.lt_succ_self _) hu1
          rw [hsp3.2.2 u hu3, hsp2.2.2 u hu2, hsp1.2.2 u hu1, hsp0.2.2 u hu0, hspE u (Nat.le_of_lt hu0)])
      have hstep : egRowChunks mkB mkR p0B_s p0R_s dmB dmR c4R (4 * off) rAs (w0 :: w1 :: w2 :: w3 :: ws)
          chs p2b_cur spCur p2r_cur a1 a2 a3 a4 a5 a6 a7 =
          egRowChunks mkB mkR p0B_s p0R_s dmB dmR c4R (4 * (off + 1)) rAs ws (peelHeadsTails chs).2
            (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2b_cur).2).2).2).2
            (spStep (4 * off + 3) (spStep (4 * off + 2) (spStep (4 * off + 1) (spStep (4 * off) spCur).2).2).2).2
            (peelHeadsTails (peelHeadsTails (peelHeadsTails (peelHeadsTails p2r_cur).2).2).2).2
            e1 e2 e3 e4 e5 e6 e7 := by
        have h := egRowChunks_step mkB mkR p0B_s p0R_s dmB dmR c4R (4 * off) rAs w0 w1 w2 w3 ws
          chs p2b_cur spCur p2r_cur a1 a2 a3 a4 a5 a6 a7
          b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 d1 d2 d3 d4 d5 d6 d7 e1 e2 e3 e4 e5 e6 e7
          (by simpa only [hw0, hf0] using hst1)
          (by simpa only [hw1, show Nat.add (4 * off) 1 = 4 * off + 1 from rfl, hf1] using hst2)
          (by simpa only [hw2, show Nat.add (4 * off) 2 = 4 * off + 2 from rfl, hf2] using hst3)
          (by simpa only [hw3, show Nat.add (4 * off) 3 = 4 * off + 3 from rfl, hf3] using hst4)
        simpa only [show Nat.add (4 * off) 1 = 4 * off + 1 from rfl,
          show Nat.add (4 * off) 2 = 4 * off + 2 from rfl,
          show Nat.add (4 * off) 3 = 4 * off + 3 from rfl,
          show Nat.add (4 * off) 4 = 4 * (off + 1) by omega] using h
      have hsum4 : ∀ G : ℕ → ℕ,
          ∑ j ∈ Finset.range (4 * (m + 1)), G (4 * off + j) =
            G (4 * off) + G (4 * off + 1) + G (4 * off + 2) + G (4 * off + 3) +
              ∑ j ∈ Finset.range (4 * m), G (4 * (off + 1) + j) := by
        intro G
        rw [show 4 * (m + 1) = 4 * m + 4 by omega]
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have hcg : ∑ j ∈ Finset.range (4 * m), G (4 * off + (j + 1 + 1 + 1 + 1)) =
            ∑ j ∈ Finset.range (4 * m), G (4 * (off + 1) + j) := by
          apply Finset.sum_congr rfl; intro j _; congr 1; omega
        rw [hcg]; simp only [Nat.add_zero]; ring
      dsimp only; rw [hstep]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih'.1, hc3.1, hc2.1, hc1.1, hc0.1,
            hsum4 (fun u => wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkB[i]!)]; ring
      · rw [ih'.2.1, hc3.2.1, hc2.2.1, hc1.2.1, hc0.2.1,
            hsum4 (fun u => wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Bs[i]!)[s]! + (p2Bs[i]!)[u]!))]; ring
      · rw [ih'.2.2.1, hc3.2.2.1, hc2.2.2.1, hc1.2.2.1, hc0.2.2.1,
            hsum4 (fun u => wc[u]! * f02 s u * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (dmB[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)]; ring
      · rw [ih'.2.2.2.1, hc3.2.2.2.1, hc2.2.2.2.1, hc1.2.2.2.1, hc0.2.2.2.1,
            hsum4 (fun u => wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkR[i]!)]; ring
      · rw [ih'.2.2.2.2.1, hc3.2.2.2.2.1, hc2.2.2.2.2.1, hc1.2.2.2.2.1, hc0.2.2.2.2.1,
            hsum4 (fun u => wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Rs[i]!)[s]! + (p2Rs[i]!)[u]!))]; ring
      · rw [ih'.2.2.2.2.2.1, hc3.2.2.2.2.2.1, hc2.2.2.2.2.2.1, hc1.2.2.2.2.2.1, hc0.2.2.2.2.2.1,
            hsum4 (fun u => wc[u]! * f02 s u * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (dmR[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)]; ring
      · rw [ih'.2.2.2.2.2.2, hc3.2.2.2.2.2.2, hc2.2.2.2.2.2.2, hc1.2.2.2.2.2.2, hc0.2.2.2.2.2.2,
            hsum4 (fun u => if c4R.isEmpty then 0 else wc[u]! * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (c4R[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)]; ring
  have hfin := egEdgeRows_spec k wa wc mkB mkR dmB dmR c4R (pCs.map group4_71) p2Bs p2Rs spF02 p0Bs p0Rs A
    (fun s => ∑ u ∈ Finset.range 40, wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkB[i]!)
    (fun s => ∑ u ∈ Finset.range 40, wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Bs[i]!)[s]! + (p2Bs[i]!)[u]!))
    (fun s => ∑ u ∈ Finset.range 40, wc[u]! * f02 s u * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (dmB[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)
    (fun s => ∑ u ∈ Finset.range 40, wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * mkR[i]!)
    (fun s => ∑ u ∈ Finset.range 40, wc[u]! * f02 s u * ∑ i ∈ Finset.range k, B i s u * ((p0Rs[i]!)[s]! + (p2Rs[i]!)[u]!))
    (fun s => ∑ u ∈ Finset.range 40, wc[u]! * f02 s u * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (dmR[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)
    (fun s => ∑ u ∈ Finset.range 40, if c4R.isEmpty then 0 else wc[u]! * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (c4R[i]! >>> j) % 2 = 1 then B i s u * B j s u else 0)
    (fun s hs rAs p0B_s p0R_s hrAs hp0B_s hp0R_s hrAsE hp0B_sE hp0R_sE => by
      have hrc := hchunks s hs rAs p0B_s p0R_s hrAs hp0B_s hp0R_s hrAsE hp0B_sE hp0R_sE
        10 0 wc (pCs.map group4_71) p2Bs spF02[s]! p2Rs 0 0 0 0 0 0 0
        rfl hwc hchs_len hp2B hp2R (fun j _ => by simp)
        (fun i hi => ⟨(hchs_spec i hi).1, fun c hc => by simpa using (hchs_spec i hi).2 c hc⟩)
        (fun i hi => ⟨hp2BL i hi, fun j _ => by simp⟩)
        (fun i hi => ⟨hp2RL i hi, fun j _ => by simp⟩)
        (hvsp s hs) (fun _ _ => rfl)
      simpa only [Nat.mul_zero, zero_add] using hrc)
    40 0 wa spF02 pAs p0Bs p0Rs 0 0 0 0 0 0 0 rfl hwa hsp hpAs hp0B hp0R
    (fun s _ => by simp) (fun s _ => by simp)
    (fun i hi => ⟨hpAsL i hi, fun s hs => by simpa using hA i hi s hs⟩)
    (fun i hi => ⟨hp0BL i hi, fun s _ => by simp⟩)
    (fun i hi => ⟨hp0RL i hi, fun s _ => by simp⟩)
  simp only [zero_add] at hfin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin.1]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  · rw [hfin.2.1]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  · rw [hfin.2.2.1]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  · rw [hfin.2.2.2.1]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  · rw [hfin.2.2.2.2.1]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  · rw [hfin.2.2.2.2.2.1]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  · rw [hfin.2.2.2.2.2.2]
    split_ifs with he
    · simp
    · apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring


private lemma diagRowChunks_spec (k s : ℕ) (hs : s < 40) (wa diagMask offMask : List ℕ)
    (A C : ℕ → ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ)
    (hAb : ∀ i < k, ∀ t < 40, A i s t ≤ D_DEN)
    (hCb : ∀ i < k, ∀ u < 40, ∀ t < 40, C i u t ≤ 100000 * D_DEN)
    (hQ : ∀ u < 40, ∀ vs : List ℕ, vs.length = k →
      (∀ i < k, vs[i]! = ∑ t ∈ Finset.range 40, A i s t * C i u t) →
      quadFormBitmask vs vs diagMask 0 + 2 * quadFormBitmask vs vs offMask 0 = Q s u)
    (rAs : List ℕ) (hrAs : rAs.length = k)
    (hrAsE : ∀ i < k, rAs[i]! = polyEval B71 40 (A i s)) :
    ∀ (m off : ℕ) (ws : List ℕ) (chs : List (List ℕ)) (acc : ℕ),
      off + m = 10 → ws.length = 4 * m → chs.length = k →
      (∀ j < 4 * m, ws[j]! = wa[4 * off + j]!) →
      (∀ i < k, (chs[i]!).length = m ∧ ∀ c < m, (chs[i]!)[c]! =
        pack4ColsPoly B71 40 (C i (4 * (off + c))) (C i (4 * (off + c) + 1))
          (C i (4 * (off + c) + 2)) (C i (4 * (off + c) + 3))) →
      diagRowChunks s diagMask offMask (4 * off) rAs ws chs acc =
        acc + ∑ j ∈ Finset.range (4 * m),
          if 4 * off + j < s then 0
          else (if 4 * off + j = s then 1 else 2) * wa[4 * off + j]! * Q s (4 * off + j) := by
  intro m
  induction m with
  | zero =>
    intro off ws _ acc _ hws _ _ _
    rcases ws with _ | _
    · simp [diagRowChunks]
    · simp at hws
  | succ m ih =>
    intro off ws chs acc hom hws hchs hwsE hchsE
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, ws⟩⟩⟩⟩; · simp at hws
    · simp at hws; omega
    · simp at hws; omega
    · simp at hws; omega
    have hpc := peelHeadsTails_spec m chs (fun i hi => (hchsE i (by omega)).1)
    have hih : ∀ acc', diagRowChunks s diagMask offMask (4 * (off + 1)) rAs ws (peelHeadsTails chs).2 acc' =
        acc' + ∑ j ∈ Finset.range (4 * m),
          if 4 * (off + 1) + j < s then 0
          else (if 4 * (off + 1) + j = s then 1 else 2) * wa[4 * (off + 1) + j]! * Q s (4 * (off + 1) + j) :=
      fun acc' => ih (off + 1) ws (peelHeadsTails chs).2 acc'
        (by omega) (by simp at hws; omega) (by omega)
        (fun j hj => by
          have := hwsE (j + 4) (by omega)
          simpa only [List.getElem!_cons_succ, show 4 * off + (j + 4) = 4 * (off + 1) + j by omega] using this)
        (fun i hi => ⟨(hpc.2.2.2 i (by omega)).1, fun c hc => by
          rw [(hpc.2.2.2 i (by omega)).2 c hc, (hchsE i hi).2 (c + 1) (by omega),
              show off + (c + 1) = off + 1 + c by omega]⟩)
    have hsum4 : ∀ F : ℕ → ℕ,
        ∑ j ∈ Finset.range (4 * (m + 1)), F (4 * off + j) =
          F (4 * off) + F (4 * off + 1) + F (4 * off + 2) + F (4 * off + 3) +
            ∑ j ∈ Finset.range (4 * m), F (4 * (off + 1) + j) := by
      intro F
      rw [show 4 * (m + 1) = 4 * m + 4 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have hcg : ∑ j ∈ Finset.range (4 * m), F (4 * off + (j + 1 + 1 + 1 + 1)) =
          ∑ j ∈ Finset.range (4 * m), F (4 * (off + 1) + j) := by
        apply Finset.sum_congr rfl; intro j _; congr 1; omega
      rw [hcg]; simp only [Nat.add_zero]; ring
    by_cases hskip : 4 * off + 4 ≤ s
    · have hble : Nat.ble (Nat.add (4 * off) 4) s = true := (nat_ble_iff _ _).mpr hskip
      simp only [diagRowChunks, hble, ite_true]
      rw [show Nat.add (4 * off) 4 = 4 * (off + 1) by rw [nat_add_eq]; omega]
      rw [hih, hsum4 (fun u => if u < s then 0 else (if u = s then 1 else 2) * wa[u]! * Q s u)]
      have h0 : 4 * off < s := by omega
      have h1 : 4 * off + 1 < s := by omega
      have h2 : 4 * off + 2 < s := by omega
      have h3 : 4 * off + 3 < s := by omega
      simp [h0, h1, h2, h3]
    · have hble : Nat.ble (Nat.add (4 * off) 4) s = false := by
        cases h : Nat.ble (Nat.add (4 * off) 4) s
        · rfl
        · exact absurd ((nat_ble_iff _ _).mp h) hskip
      have hq := evalKColQuads_spec (fun i t => if i < k then A i s t else 0)
        (fun i t => if i < k then C i (4 * off) t else 0)
        (fun i t => if i < k then C i (4 * off + 1) t else 0)
        (fun i t => if i < k then C i (4 * off + 2) t else 0)
        (fun i t => if i < k then C i (4 * off + 3) t else 0)
        (fun i t ht => by split_ifs with h; · exact hAb i h t ht
                          · exact Nat.zero_le _)
        (fun i t ht => by split_ifs with h; · exact hCb i h (4 * off) (by omega) t ht
                          · exact Nat.zero_le _)
        (fun i t ht => by split_ifs with h; · exact hCb i h (4 * off + 1) (by omega) t ht
                          · exact Nat.zero_le _)
        (fun i t ht => by split_ifs with h; · exact hCb i h (4 * off + 2) (by omega) t ht
                          · exact Nat.zero_le _)
        (fun i t ht => by split_ifs with h; · exact hCb i h (4 * off + 3) (by omega) t ht
                          · exact Nat.zero_le _)
        0 rAs (peelHeadsTails chs).1 (by omega)
        (fun i hi => by
          rw [hrAsE i (by omega), Nat.zero_add]
          unfold polyEval; apply Finset.sum_congr rfl; intro t _; simp [show i < k by omega])
        (fun i hi => by
          have hi' : i < k := by omega
          rw [hpc.2.2.1 i (by omega), (hchsE i hi').2 0 (by omega), Nat.zero_add, Nat.add_zero]
          unfold pack4ColsPoly polyEval; simp [hi'])
      have hcol : ∀ (colIdx wc_u : ℕ) (vs : List ℕ),
          colIdx < 40 → wc_u = wa[colIdx]! → vs.length = k →
          (∀ i < k, vs[i]! = ∑ t ∈ Finset.range 40, A i s t * C i colIdx t) →
          (if Nat.ble (colIdx + 1) s then 0
           else (if Nat.beq colIdx s then 1 else 2) * wc_u *
             (quadFormBitmask vs vs diagMask 0 + 2 * quadFormBitmask vs vs offMask 0)) =
          (if colIdx < s then 0 else (if colIdx = s then 1 else 2) * wa[colIdx]! * Q s colIdx) := by
        intro colIdx wc_u vs hcolLt hwc' hvs hvsE
        by_cases hlt : colIdx < s
        · have hb : Nat.ble (colIdx + 1) s = true := (nat_ble_iff _ _).mpr (by omega)
          simp [hb, hlt]
        · have hb : Nat.ble (colIdx + 1) s = false := by
            cases h : Nat.ble (colIdx + 1) s
            · rfl
            · have := (nat_ble_iff _ _).mp h; omega
          simp only [hb, Bool.false_eq_true, ite_false, hlt, hwc', hQ colIdx hcolLt vs hvs hvsE]
          by_cases heq : colIdx = s
          · subst heq
            have hb1 : Nat.beq colIdx colIdx = true := (nat_beq_iff _ _).mpr rfl
            simp only [hb1, ite_true]
          · have hne : Nat.beq colIdx s = false := by
              cases h : Nat.beq colIdx s
              · rfl
              · exact absurd ((nat_beq_iff _ _).mp h) heq
            simp only [hne, Bool.false_eq_true, ite_false, heq]
      have hw0 : w0 = wa[4 * off]! := by simpa using hwsE 0 (by omega)
      have hw1 : w1 = wa[4 * off + 1]! := by simpa using hwsE 1 (by omega)
      have hw2 : w2 = wa[4 * off + 2]! := by simpa using hwsE 2 (by omega)
      have hw3 : w3 = wa[4 * off + 3]! := by simpa using hwsE 3 (by omega)
      have hc0 := hcol (4 * off) w0 (evalKColQuads rAs (peelHeadsTails chs).1).1 (by omega) hw0 (by omega)
        (fun i hi => by rw [hq.2.2.2.2.1 i (by omega)]; apply Finset.sum_congr rfl; intro t _; simp [hi])
      have hc1 := hcol (4 * off + 1) w1 (evalKColQuads rAs (peelHeadsTails chs).1).2.1 (by omega) hw1 (by omega)
        (fun i hi => by rw [hq.2.2.2.2.2.1 i (by omega)]; apply Finset.sum_congr rfl; intro t _; simp [hi])
      have hc2 := hcol (4 * off + 2) w2 (evalKColQuads rAs (peelHeadsTails chs).1).2.2.1 (by omega) hw2 (by omega)
        (fun i hi => by rw [hq.2.2.2.2.2.2.1 i (by omega)]; apply Finset.sum_congr rfl; intro t _; simp [hi])
      have hc3 := hcol (4 * off + 3) w3 (evalKColQuads rAs (peelHeadsTails chs).1).2.2.2 (by omega) hw3 (by omega)
        (fun i hi => by rw [hq.2.2.2.2.2.2.2 i (by omega)]; apply Finset.sum_congr rfl; intro t _; simp [hi])
      have hble3 : Nat.ble (4 * off + 3 + 1) s = false := hble
      have hlt3 : ¬ (4 * off + 3 < s) := by omega
      simp only [hble3, Bool.false_eq_true, ite_false, hlt3] at hc3
      simp only [diagRowChunks, hble, Bool.false_eq_true, ite_false, nat_add_eq, nat_mul_eq]
      rw [show 4 * off + 4 = 4 * (off + 1) by omega]
      rw [hih, hc0, hc1, hc2, hc3, hsum4 (fun u => if u < s then 0 else (if u = s then 1 else 2) * wa[u]! * Q s u)]
      simp only [hlt3, ite_false]; ring

private lemma diagNodeRows_spec (k : ℕ) (wa diagMask offMask : List ℕ) (chs : List (List ℕ))
    (A : ℕ → ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ)
    (hrow : ∀ (s : ℕ), s < 40 → ∀ (rAs : List ℕ), rAs.length = k →
      (∀ i < k, rAs[i]! = polyEval B71 40 (A i s)) →
      diagRowChunks s diagMask offMask 0 rAs wa chs 0 =
        ∑ u ∈ Finset.range 40, if u < s then 0 else (if u = s then 1 else 2) * wa[u]! * Q s u) :
    ∀ (m off : ℕ) (was : List ℕ) (pAsC : List (List ℕ)) (acc : ℕ),
      off + m = 40 → was.length = m → pAsC.length = k →
      (∀ s < m, was[s]! = wa[off + s]!) →
      (∀ i < k, (pAsC[i]!).length = m ∧ ∀ s < m, (pAsC[i]!)[s]! = polyEval B71 40 (A i (off + s))) →
      diagNodeRows wa diagMask offMask chs off was pAsC acc =
        acc + ∑ s ∈ Finset.range m, wa[off + s]! * ∑ u ∈ Finset.range 40,
          if u < off + s then 0 else (if u = off + s then 1 else 2) * wa[u]! * Q (off + s) u := by
  intro m; induction m with
  | zero =>
    intro off was _ acc _ hwas _ _ _
    rcases was with _ | _
    · simp [diagNodeRows]
    · simp at hwas
  | succ m ih =>
    intro off was pAsC acc hom hwas hpAC hwasE hpAE
    rcases was with _ | ⟨w, ws⟩; · simp at hwas
    have hw0 : w = wa[off]! := by simpa using hwasE 0 (by omega)
    have hpA := peelHeadsTails_spec m pAsC (fun i hi => (hpAE i (by omega)).1)
    have hrc := hrow off (by omega) (peelHeadsTails pAsC).1 (by omega)
      (fun i hi => by rw [hpA.2.2.1 i (by omega)]; simpa using (hpAE i hi).2 0 (by omega))
    have ih' := ih (off + 1) ws (peelHeadsTails pAsC).2
      (acc + wa[off]! * diagRowChunks off diagMask offMask 0 (peelHeadsTails pAsC).1 wa chs 0)
      (by omega) (by simpa using hwas) (by omega)
      (fun s hs => by simpa [show off + (s + 1) = off + 1 + s by omega] using hwasE (s + 1) (by omega))
      (fun i hi => ⟨(hpA.2.2.2 i (by omega)).1, fun s hs => by
        rw [(hpA.2.2.2 i (by omega)).2 s hs, (hpAE i hi).2 (s + 1) (by omega), show off + (s + 1) = off + 1 + s by omega]⟩)
    simp only [diagNodeRows, hw0, show Nat.add off 1 = off + 1 from rfl, nat_add_eq, nat_mul_eq]
    rw [ih', hrc]
    conv_rhs => rw [Finset.sum_range_succ']
    have hcg : ∑ s ∈ Finset.range m, wa[off + (s + 1)]! * ∑ u ∈ Finset.range 40,
        (if u < off + (s + 1) then 0 else (if u = off + (s + 1) then 1 else 2) * wa[u]! * Q (off + (s + 1)) u) =
        ∑ s ∈ Finset.range m, wa[off + 1 + s]! * ∑ u ∈ Finset.range 40,
        (if u < off + 1 + s then 0 else (if u = off + 1 + s then 1 else 2) * wa[u]! * Q (off + 1 + s) u) := by
      apply Finset.sum_congr rfl; intro s _; rw [show off + (s + 1) = off + 1 + s by omega]
    rw [hcg]; simp only [Nat.add_zero]; ring

theorem evalDiagNodePre_spec (k : ℕ) (wa : List ℕ) (pAs pCs : List (List ℕ))
    (diagMask offMask : List ℕ)
    (A C : ℕ → ℕ → ℕ → ℕ)
    (hwa : wa.length = 40)
    (hpAs : pAs.length = k) (hpCs : pCs.length = k)
    (hdM : diagMask.length = k) (hoM : offMask.length = k)
    (hpAsL : ∀ i < k, (pAs[i]!).length = 40) (hpCsL : ∀ i < k, (pCs[i]!).length = 40)
    (hAb : ∀ i < k, ∀ s < 40, ∀ t < 40, A i s t ≤ D_DEN)
    (hCb : ∀ i < k, ∀ u < 40, ∀ t < 40, C i u t ≤ 100000 * D_DEN)
    (hA : ∀ i < k, ∀ s < 40, (pAs[i]!)[s]! = polyEval B71 40 (A i s))
    (hC : ∀ i < k, ∀ u < 40, (pCs[i]!)[u]! = polyEval B71 40 (fun j => C i u (39 - j)))
    (hBsym : ∀ i < k, ∀ s < 40, ∀ u < 40,
      (∑ t ∈ Finset.range 40, A i s t * C i u t) = ∑ t ∈ Finset.range 40, A i u t * C i s t) :
    let G (i s u : ℕ) := ∑ t ∈ Finset.range 40, A i s t * C i u t
    let Q (s u : ℕ) :=
      (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (diagMask[i]! >>> j) % 2 = 1 then G i s u * G j s u else 0) +
      2 * (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (offMask[i]! >>> j) % 2 = 1 then G i s u * G j s u else 0)
    evalDiagNodePre wa pAs pCs diagMask offMask =
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40, wa[s]! * wa[u]! * Q s u := by
  dsimp only
  simp only [evalDiagNodePre, forceListHead_eq, forceNatList_eq, forceChunkLists_eq]
  let G (i s u : ℕ) := ∑ t ∈ Finset.range 40, A i s t * C i u t
  let Q (s u : ℕ) :=
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (diagMask[i]! >>> j) % 2 = 1 then G i s u * G j s u else 0) +
    2 * (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if (offMask[i]! >>> j) % 2 = 1 then G i s u * G j s u else 0)
  have hchs_len : (pCs.map group4_71).length = k := by simp [hpCs]
  have hchs_spec : ∀ i < k, ((pCs.map group4_71)[i]!).length = 10 ∧
      ∀ c < 10, ((pCs.map group4_71)[i]!)[c]! =
        pack4ColsPoly B71 40 (C i (4 * c)) (C i (4 * c + 1)) (C i (4 * c + 2)) (C i (4 * c + 3)) := by
    intro i hi
    have hget : (pCs.map group4_71)[i]! = group4_71 (pCs[i]!) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : i < pCs.length)]
      simp [show i < pCs.length by omega]
    rw [hget]; exact group4_71_spec (C i) (pCs[i]!) (hpCsL i hi) (hC i hi)
  have hrow : ∀ s < 40, ∀ rAs : List ℕ, rAs.length = k →
      (∀ i < k, rAs[i]! = polyEval B71 40 (A i s)) →
      diagRowChunks s diagMask offMask 0 rAs wa (pCs.map group4_71) 0 =
        ∑ u ∈ Finset.range 40, if u < s then 0 else (if u = s then 1 else 2) * wa[u]! * Q s u := by
    intro s hs rAs hrAs hrAsE
    have hQ : ∀ u < 40, ∀ vs : List ℕ, vs.length = k →
        (∀ i < k, vs[i]! = ∑ t ∈ Finset.range 40, A i s t * C i u t) →
        quadFormBitmask vs vs diagMask 0 + 2 * quadFormBitmask vs vs offMask 0 = Q s u := by
      intro u _ vs hvs hvsE
      have hqD : quadFormBitmask vs vs diagMask 0 =
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
            if (diagMask[i]! >>> j) % 2 = 1 then G i s u * G j s u else 0 := by
        rw [quadFormBitmask_spec (hvs.trans hdM.symm), hvs]
        apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
        rw [hvsE i (Finset.mem_range.mp hi), hvsE j (Finset.mem_range.mp hj)]
      have hqO : quadFormBitmask vs vs offMask 0 =
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
            if (offMask[i]! >>> j) % 2 = 1 then G i s u * G j s u else 0 := by
        rw [quadFormBitmask_spec (hvs.trans hoM.symm), hvs]
        apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
        rw [hvsE i (Finset.mem_range.mp hi), hvsE j (Finset.mem_range.mp hj)]
      rw [hqD, hqO]
    have hrc := diagRowChunks_spec k s hs wa diagMask offMask A C Q
      (fun i hi t ht => hAb i hi s hs t ht) hCb hQ rAs hrAs hrAsE
      10 0 wa (pCs.map group4_71) 0 rfl hwa hchs_len (fun j _ => by simp)
      (fun i hi => ⟨(hchs_spec i hi).1, fun c hc => by simpa using (hchs_spec i hi).2 c hc⟩)
    simpa only [Nat.mul_zero, zero_add] using hrc
  have hfin := diagNodeRows_spec k wa diagMask offMask (pCs.map group4_71) A Q hrow
    40 0 wa pAs 0 rfl hwa hpAs (fun s _ => by simp)
    (fun i hi => ⟨hpAsL i hi, fun s hs => by simpa using hA i hi s hs⟩)
  simp only [zero_add] at hfin
  rw [hfin]
  let F (s u : Fin 40) : ℕ := wa[s.val]! * wa[u.val]! * Q s.val u.val
  have hFsym : ∀ s u : Fin 40, F s u = F u s := by
    intro s u
    have hQ : Q s.val u.val = Q u.val s.val := by
      dsimp only [Q, G]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
        rw [hBsym i (Finset.mem_range.mp hi) s.val s.isLt u.val u.isLt,
            hBsym j (Finset.mem_range.mp hj) s.val s.isLt u.val u.isLt]
      · apply congrArg (2 * ·)
        apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
        rw [hBsym i (Finset.mem_range.mp hi) s.val s.isLt u.val u.isLt,
            hBsym j (Finset.mem_range.mp hj) s.val s.isLt u.val u.isLt]
    dsimp only [F]; rw [hQ]; ring
  have hsym := sum_fin2_symm_eq_ordered F hFsym
  have hR : ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40, wa[s]! * wa[u]! * Q s u =
      ∑ s : Fin 40, ∑ u : Fin 40, F s u := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro s _
    exact (Fin.sum_univ_eq_sum_range (fun u => wa[s.val]! * wa[u]! * Q s.val u) 40).symm
  rw [hR, hsym, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  have hu_split : (Finset.univ : Finset (Fin 40)) =
      (Finset.univ.filter fun u : Fin 40 => u < s) ∪
      ({s} ∪ (Finset.univ.filter fun u : Fin 40 => s < u)) := by
    ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and]
    rcases lt_trichotomy u s with h | h | h <;> simp [h]
  have hd1 : Disjoint (Finset.univ.filter fun u : Fin 40 => u < s)
      ({s} ∪ (Finset.univ.filter fun u : Fin 40 => s < u)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_and] at h1 h2
    rcases h2 with rfl | h2 <;> [exact lt_irrefl _ h1; exact lt_asymm h1 h2]
  have hd2 : Disjoint ({s} : Finset (Fin 40)) (Finset.univ.filter fun u : Fin 40 => s < u) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    subst h1; exact lt_irrefl _ h2
  conv_lhs => rw [hu_split]
  rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hz : ∑ u ∈ Finset.univ.filter (fun u : Fin 40 => u < s),
      wa[s.val]! * (if u.val < s.val then 0 else (if u.val = s.val then 1 else 2) * wa[u.val]! * Q s.val u.val) = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    have hlt : u.val < s.val := (Finset.mem_filter.mp hu).2
    simp [hlt]
  have hdiag : wa[s.val]! * (if s.val < s.val then 0 else (if s.val = s.val then 1 else 2) * wa[s.val]! * Q s.val s.val) =
      F s s := by simp only [lt_self_iff_false, ite_false, ite_true, one_mul, F]; ring
  have hgt : ∑ u ∈ Finset.univ.filter (fun u : Fin 40 => s < u),
      wa[s.val]! * (if u.val < s.val then 0 else (if u.val = s.val then 1 else 2) * wa[u.val]! * Q s.val u.val) =
      2 * ∑ u ∈ Finset.univ.filter (fun u : Fin 40 => s < u), F s u := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    have hgt' : s.val < u.val := (Finset.mem_filter.mp hu).2
    have h1 : ¬ (u.val < s.val) := by omega
    have h2 : u.val ≠ s.val := by omega
    simp only [h1, h2, ite_false, F]; ring
  rw [hz, zero_add, hdiag, hgt]

end RamseyK4Certs
