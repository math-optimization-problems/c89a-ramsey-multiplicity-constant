module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.KroneckerMul
public import RamseyK4Certs.KernelSoundnessBlocks
import RamseyK4Certs.Subgraph11


@[expose] public section

namespace RamseyK4Certs

open Finset BigOperators


lemma b71_cap_single : 40 * (D_DEN * (100000 * D_DEN)) < 2 ^ 71 := by decide
lemma b71_cap_double : 2 * (40 * (D_DEN * (100000 * D_DEN))) < 2 ^ 71 := by decide
lemma b96_cap_k4 : 40 * (D_DEN * (D_DEN * (100000 * D_DEN))) < 2 ^ 96 := by decide

private lemma group4_71_spec_go :
    ∀ (m : ℕ) (xs : List ℕ), xs.length = 4 * m →
      (group4_71 xs).length = m ∧
      ∀ k < m,
        (group4_71 xs)[k]! =
          (((xs[4 * k + 3]! * S80_71 + xs[4 * k + 2]!) * S80_71 + xs[4 * k + 1]!) * S80_71 +
            xs[4 * k]!)
  | 0, [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | 0, _ :: _, hlen => by simp at hlen
  | m + 1, c0 :: c1 :: c2 :: c3 :: rest, hlen => by
    have hrest : rest.length = 4 * m := by simp at hlen; omega
    have ih := group4_71_spec_go m rest hrest
    refine ⟨by simp [group4_71, ih.1], fun k hk => ?_⟩
    cases k with
    | zero => simp [group4_71]
    | succ k' =>
      simp only [group4_71, nat_add_eq, nat_mul_eq, List.getElem!_cons_succ]
      have h1 := ih.2 k' (Nat.lt_of_succ_lt_succ hk)
      rw [h1, show 4 * (k' + 1) = 4 * k' + 4 by omega]; rfl
  | _ + 1, [], hlen => by simp at hlen
  | _ + 1, [_], hlen | _ + 1, [_, _], hlen | _ + 1, [_, _, _], hlen => by
    simp at hlen; omega

theorem group4_71_spec (g : ℕ → ℕ → ℕ) (pC : List ℕ) (hlen : pC.length = 40)
    (hpC : ∀ u < 40, pC[u]! = polyEval B71 40 (fun j => g u (39 - j))) :
    (group4_71 pC).length = 10 ∧
    ∀ k < 10,
      (group4_71 pC)[k]! =
        pack4ColsPoly B71 40 (g (4 * k)) (g (4 * k + 1)) (g (4 * k + 2)) (g (4 * k + 3)) := by
  have h := group4_71_spec_go 10 pC hlen
  refine ⟨h.1, fun k hk => ?_⟩
  rw [h.2 k hk, hpC (4 * k) (by omega), hpC (4 * k + 1) (by omega),
      hpC (4 * k + 2) (by omega), hpC (4 * k + 3) (by omega)]
  unfold pack4ColsPoly
  rw [S80_71_eq]

theorem mulChunk4Tuple_spec (f g0 g1 g2 g3 : ℕ → ℕ)
    (hf : ∀ t < 40, f t ≤ D_DEN)
    (hg0 : ∀ t < 40, g0 t ≤ 100000 * D_DEN)
    (hg1 : ∀ t < 40, g1 t ≤ 100000 * D_DEN)
    (hg2 : ∀ t < 40, g2 t ≤ 100000 * D_DEN)
    (hg3 : ∀ t < 40, g3 t ≤ 100000 * D_DEN) :
    mulChunk4Tuple (polyEval B71 40 f) (pack4ColsPoly B71 40 g0 g1 g2 g3) =
      (∑ t ∈ Finset.range 40, f t * g0 t,
       ∑ t ∈ Finset.range 40, f t * g1 t,
       ∑ t ∈ Finset.range 40, f t * g2 t,
       ∑ t ∈ Finset.range 40, f t * g3 t) := by
  have hk := kronecker_1x4_exact 71 40 (by decide) D_DEN (100000 * D_DEN) b71_cap_single
    f g0 g1 g2 g3 hf hg0 hg1 hg2 hg3
  simp only [mulChunk4Tuple, forceNat_eq, nat_mul_eq, nat_mod_eq, nat_shr_eq, B71_eq]
  rcases hk with ⟨h0, h1, h2, h3⟩
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

theorem kronecker_1x4_sum2_exact
    (f1 f2 g10 g11 g12 g13 g20 g21 g22 g23 : ℕ → ℕ)
    (hf1 : ∀ t < 40, f1 t ≤ D_DEN) (hf2 : ∀ t < 40, f2 t ≤ D_DEN)
    (hg10 : ∀ t < 40, g10 t ≤ 100000 * D_DEN) (hg11 : ∀ t < 40, g11 t ≤ 100000 * D_DEN)
    (hg12 : ∀ t < 40, g12 t ≤ 100000 * D_DEN) (hg13 : ∀ t < 40, g13 t ≤ 100000 * D_DEN)
    (hg20 : ∀ t < 40, g20 t ≤ 100000 * D_DEN) (hg21 : ∀ t < 40, g21 t ≤ 100000 * D_DEN)
    (hg22 : ∀ t < 40, g22 t ≤ 100000 * D_DEN) (hg23 : ∀ t < 40, g23 t ≤ 100000 * D_DEN) :
    let P := polyEval B71 40 f1 * pack4ColsPoly B71 40 g10 g11 g12 g13 +
             polyEval B71 40 f2 * pack4ColsPoly B71 40 g20 g21 g22 g23
    let x0 := P >>> 2769
    let x1 := x0 >>> 5680
    let x2 := x1 >>> 5680
    (x0 % B71 = (∑ t ∈ Finset.range 40, f1 t * g10 t) + (∑ t ∈ Finset.range 40, f2 t * g20 t)) ∧
    (x1 % B71 = (∑ t ∈ Finset.range 40, f1 t * g11 t) + (∑ t ∈ Finset.range 40, f2 t * g21 t)) ∧
    (x2 % B71 = (∑ t ∈ Finset.range 40, f1 t * g12 t) + (∑ t ∈ Finset.range 40, f2 t * g22 t)) ∧
    ((x2 >>> 5680) % B71 = (∑ t ∈ Finset.range 40, f1 t * g13 t) + (∑ t ∈ Finset.range 40, f2 t * g23 t)) := by
  dsimp only
  let G1 := pack4ColsCoeff 40 g10 g11 g12 g13
  let G2 := pack4ColsCoeff 40 g20 g21 g22 g23
  have hP : polyEval B71 40 f1 * pack4ColsPoly B71 40 g10 g11 g12 g13 +
            polyEval B71 40 f2 * pack4ColsPoly B71 40 g20 g21 g22 g23 =
            polyEval B71 360 (fun r => cauchyCoeff 40 320 f1 G1 r + cauchyCoeff 40 320 f2 G2 r) := by
    rw [pack4ColsPoly_eq_polyEval B71 40 g10 g11 g12 g13,
        pack4ColsPoly_eq_polyEval B71 40 g20 g21 g22 g23,
        polyEval_mul, polyEval_mul]
    unfold polyEval
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  have hG1 : ∀ j < 320, G1 j ≤ 100000 * D_DEN := by
    intro j hj; unfold G1 pack4ColsCoeff
    split_ifs <;> [exact hg10 _ (by omega); exact hg11 _ (by omega);
                   exact hg12 _ (by omega); exact hg13 _ (by omega); exact Nat.zero_le _]
  have hG2 : ∀ j < 320, G2 j ≤ 100000 * D_DEN := by
    intro j hj; unfold G2 pack4ColsCoeff
    split_ifs <;> [exact hg20 _ (by omega); exact hg21 _ (by omega);
                   exact hg22 _ (by omega); exact hg23 _ (by omega); exact Nat.zero_le _]
  have hbound : ∀ r < 360, cauchyCoeff 40 320 f1 G1 r + cauchyCoeff 40 320 f2 G2 r < B71 := by
    intro r _
    have hb1 : cauchyCoeff 40 320 f1 G1 r ≤ 40 * (D_DEN * (100000 * D_DEN)) := by
      unfold cauchyCoeff
      calc ∑ i ∈ Finset.range 40, (if i ≤ r ∧ r - i < 320 then f1 i * G1 (r - i) else 0)
          ≤ ∑ _i ∈ Finset.range 40, (D_DEN * (100000 * D_DEN)) := by
            apply Finset.sum_le_sum; intro i hi
            split_ifs with hc
            · exact Nat.mul_le_mul (hf1 i (Finset.mem_range.mp hi)) (hG1 (r - i) hc.2)
            · exact Nat.zero_le _
        _ = 40 * (D_DEN * (100000 * D_DEN)) := by simp
    have hb2 : cauchyCoeff 40 320 f2 G2 r ≤ 40 * (D_DEN * (100000 * D_DEN)) := by
      unfold cauchyCoeff
      calc ∑ i ∈ Finset.range 40, (if i ≤ r ∧ r - i < 320 then f2 i * G2 (r - i) else 0)
          ≤ ∑ _i ∈ Finset.range 40, (D_DEN * (100000 * D_DEN)) := by
            apply Finset.sum_le_sum; intro i hi
            split_ifs with hc
            · exact Nat.mul_le_mul (hf2 i (Finset.mem_range.mp hi)) (hG2 (r - i) hc.2)
            · exact Nat.zero_le _
        _ = 40 * (D_DEN * (100000 * D_DEN)) := by simp
    rw [B71_eq]; have := b71_cap_double; omega
  have hshr : ∀ (x a c : ℕ), (x >>> a) >>> c = x >>> (a + c) := by
    intro x a c
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
  have hslot : ∀ (slot : ℕ) (ga gb : ℕ → ℕ) (hslot : slot < 4)
      (hm1 : ∀ i < 40, G1 (80 * slot + (39 - i)) = ga i)
      (hm2 : ∀ i < 40, G2 (80 * slot + (39 - i)) = gb i),
      ((polyEval B71 360 (fun r => cauchyCoeff 40 320 f1 G1 r + cauchyCoeff 40 320 f2 G2 r)) >>>
        (71 * (80 * slot + 39))) % B71 =
        (∑ t ∈ Finset.range 40, f1 t * ga t) + (∑ t ∈ Finset.range 40, f2 t * gb t) := by
    intro slot ga gb hs hm1 hm2
    rw [Nat.shiftRight_eq_div_pow, pow_mul, ← B71_eq]
    rw [polyEval_digit B71 360 (80 * slot + 39) (by rw [B71_eq]; positivity) (by omega) _ hbound]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold cauchyCoeff; apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      split_ifs with h
      · rw [show 80 * slot + 39 - i = 80 * slot + (39 - i) by omega, hm1 i hi']
      · omega
    · unfold cauchyCoeff; apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      split_ifs with h
      · rw [show 80 * slot + 39 - i = 80 * slot + (39 - i) by omega, hm2 i hi']
      · omega
  rw [hP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hslot 0 g10 g20 (by omega)
      (fun i hi => by simp [G1, pack4ColsCoeff, show 39 - i < 40 by omega, show 39 - (39 - i) = i by omega])
      (fun i hi => by simp [G2, pack4ColsCoeff, show 39 - i < 40 by omega, show 39 - (39 - i) = i by omega])
  · rw [hshr]
    exact hslot 1 g11 g21 (by omega)
      (fun i hi => by
        unfold G1 pack4ColsCoeff
        have h1 : ¬ (80 + (39 - i) < 40) := by omega
        have h2 : 80 ≤ 80 + (39 - i) ∧ 80 + (39 - i) < 120 := by omega
        simp [h1, h2, show 119 - (80 + (39 - i)) = i by omega])
      (fun i hi => by
        unfold G2 pack4ColsCoeff
        have h1 : ¬ (80 + (39 - i) < 40) := by omega
        have h2 : 80 ≤ 80 + (39 - i) ∧ 80 + (39 - i) < 120 := by omega
        simp [h1, h2, show 119 - (80 + (39 - i)) = i by omega])
  · rw [hshr, hshr]
    exact hslot 2 g12 g22 (by omega)
      (fun i hi => by
        unfold G1 pack4ColsCoeff
        have h1 : ¬ (160 + (39 - i) < 40) := by omega
        have h2 : ¬ (80 ≤ 160 + (39 - i) ∧ 160 + (39 - i) < 120) := by omega
        have h3 : 160 ≤ 160 + (39 - i) ∧ 160 + (39 - i) < 200 := by omega
        simp [h1, h2, h3, show 199 - (160 + (39 - i)) = i by omega])
      (fun i hi => by
        unfold G2 pack4ColsCoeff
        have h1 : ¬ (160 + (39 - i) < 40) := by omega
        have h2 : ¬ (80 ≤ 160 + (39 - i) ∧ 160 + (39 - i) < 120) := by omega
        have h3 : 160 ≤ 160 + (39 - i) ∧ 160 + (39 - i) < 200 := by omega
        simp [h1, h2, h3, show 199 - (160 + (39 - i)) = i by omega])
  · rw [hshr, hshr, hshr]
    exact hslot 3 g13 g23 (by omega)
      (fun i hi => by
        unfold G1 pack4ColsCoeff
        have h1 : ¬ (240 + (39 - i) < 40) := by omega
        have h2 : ¬ (80 ≤ 240 + (39 - i) ∧ 240 + (39 - i) < 120) := by omega
        have h3 : ¬ (160 ≤ 240 + (39 - i) ∧ 240 + (39 - i) < 200) := by omega
        have h4 : 240 ≤ 240 + (39 - i) ∧ 240 + (39 - i) < 280 := by omega
        simp [h1, h2, h3, h4, show 279 - (240 + (39 - i)) = i by omega])
      (fun i hi => by
        unfold G2 pack4ColsCoeff
        have h1 : ¬ (240 + (39 - i) < 40) := by omega
        have h2 : ¬ (80 ≤ 240 + (39 - i) ∧ 240 + (39 - i) < 120) := by omega
        have h3 : ¬ (160 ≤ 240 + (39 - i) ∧ 240 + (39 - i) < 200) := by omega
        have h4 : 240 ≤ 240 + (39 - i) ∧ 240 + (39 - i) < 280 := by omega
        simp [h1, h2, h3, h4, show 279 - (240 + (39 - i)) = i by omega])


private lemma sum_range_40_chunks (F : ℕ → ℕ) :
    ∑ u ∈ Finset.range 40, F u =
      ∑ k ∈ Finset.range 10, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3)) := by
  have h4 : ∀ m : ℕ, ∑ u ∈ Finset.range (4 * m), F u =
      ∑ k ∈ Finset.range m, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 4 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
      ring
  exact h4 10

private lemma fusedPairChunks_spec (f1 f2 : ℕ → ℕ) (g1 g2 : ℕ → ℕ → ℕ)
    (hf1 : ∀ t < 40, f1 t ≤ D_DEN) (hf2 : ∀ t < 40, f2 t ≤ D_DEN)
    (hg1 : ∀ u < 40, ∀ t < 40, g1 u t ≤ 100000 * D_DEN)
    (hg2 : ∀ u < 40, ∀ t < 40, g2 u t ≤ 100000 * D_DEN) :
    ∀ (m off : ℕ) (ch1 ch2 ws : List ℕ) (acc : ℕ),
      off + m = 10 → ch1.length = m → ch2.length = m → ws.length = 4 * m →
      (∀ k < m, ch1[k]! = pack4ColsPoly B71 40 (g1 (4 * (off + k))) (g1 (4 * (off + k) + 1))
          (g1 (4 * (off + k) + 2)) (g1 (4 * (off + k) + 3))) →
      (∀ k < m, ch2[k]! = pack4ColsPoly B71 40 (g2 (4 * (off + k))) (g2 (4 * (off + k) + 1))
          (g2 (4 * (off + k) + 2)) (g2 (4 * (off + k) + 3))) →
      fusedPairChunks (polyEval B71 40 f1) (polyEval B71 40 f2) ch1 ch2 ws acc =
        acc + ∑ k ∈ Finset.range m,
          (ws[4 * k]! * (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + k)) t) *
              (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + k)) t) +
           ws[4 * k + 1]! * (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + k) + 1) t) *
              (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + k) + 1) t) +
           ws[4 * k + 2]! * (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + k) + 2) t) *
              (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + k) + 2) t) +
           ws[4 * k + 3]! * (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + k) + 3) t) *
              (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + k) + 3) t))
  | 0, _, [], [], [], acc, _, _, _, _, _, _ => by simp [fusedPairChunks]
  | m + 1, off, c1 :: cs1, c2 :: cs2, w0 :: w1 :: w2 :: w3 :: ws, acc, hom, h1, h2, hw, hc1, hc2 => by
    have hmc1 : c1 = pack4ColsPoly B71 40 (g1 (4 * off)) (g1 (4 * off + 1))
        (g1 (4 * off + 2)) (g1 (4 * off + 3)) := by simpa using hc1 0 (by omega)
    have hmc2 : c2 = pack4ColsPoly B71 40 (g2 (4 * off)) (g2 (4 * off + 1))
        (g2 (4 * off + 2)) (g2 (4 * off + 3)) := by simpa using hc2 0 (by omega)
    have hk1 := kronecker_1x4_exact 71 40 (by decide) D_DEN (100000 * D_DEN) b71_cap_single f1
      (g1 (4 * off)) (g1 (4 * off + 1)) (g1 (4 * off + 2)) (g1 (4 * off + 3))
      hf1 (hg1 _ (by omega)) (hg1 _ (by omega)) (hg1 _ (by omega)) (hg1 _ (by omega))
    have hk2 := kronecker_1x4_exact 71 40 (by decide) D_DEN (100000 * D_DEN) b71_cap_single f2
      (g2 (4 * off)) (g2 (4 * off + 1)) (g2 (4 * off + 2)) (g2 (4 * off + 3))
      hf2 (hg2 _ (by omega)) (hg2 _ (by omega)) (hg2 _ (by omega)) (hg2 _ (by omega))
    simp only [fusedPairChunks, forceNat_eq, nat_add_eq, nat_mul_eq, nat_mod_eq, nat_shr_eq, hmc1, hmc2, B71_eq]
    rw [hk1.1, hk1.2.1, hk1.2.2.1, hk1.2.2.2, hk2.1, hk2.2.1, hk2.2.2.1, hk2.2.2.2]
    simp only [← B71_eq]
    rw [fusedPairChunks_spec f1 f2 g1 g2 hf1 hf2 hg1 hg2 m (off + 1) cs1 cs2 ws _
      (by omega) (by simpa using h1) (by simpa using h2) (by simp at hw; omega)
      (fun k hk => by
        have := hc1 (k + 1) (by omega)
        simpa only [List.getElem!_cons_succ, show off + (k + 1) = (off + 1) + k by omega] using this)
      (fun k hk => by
        have := hc2 (k + 1) (by omega)
        simpa only [List.getElem!_cons_succ, show off + (k + 1) = (off + 1) + k by omega] using this)]
    conv_rhs => rw [Finset.sum_range_succ']
    have hcong : ∑ k ∈ Finset.range m,
        ((w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1)]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1))) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1))) t) +
         (w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1) + 1]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1)) + 1) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1)) + 1) t) +
         (w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1) + 2]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1)) + 2) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1)) + 2) t) +
         (w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1) + 3]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1)) + 3) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1)) + 3) t)) =
        ∑ k ∈ Finset.range m,
        (ws[4 * k]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k)) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k)) t) +
         ws[4 * k + 1]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k) + 1) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k) + 1) t) +
         ws[4 * k + 2]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k) + 2) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k) + 2) t) +
         ws[4 * k + 3]! *
            (∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k) + 3) t) *
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k) + 3) t)) := by
      apply Finset.sum_congr rfl; intro k _
      have hidx : off + (k + 1) = off + 1 + k := by omega
      have h0 : 4 * (k + 1) = 4 * k + 4 := by omega
      have h1' : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
      have h2' : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
      have h3' : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by omega
      rw [hidx, h3', h2', h1', h0]; rfl
    rw [hcong]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem!_cons_zero, List.getElem!_cons_succ]
    ring
  | 0, _, _ :: _, _, _, _, _, h, _, _, _, _ => by simp at h
  | 0, _, _, _ :: _, _, _, _, _, h, _, _, _ => by simp at h
  | 0, _, _, _, _ :: _, _, _, _, _, h, _, _ => by simp at h
  | _ + 1, _, [], _, _, _, _, h, _, _, _, _ => by simp at h
  | _ + 1, _, _, [], _, _, _, _, h, _, _, _ => by simp at h
  | _ + 1, _, _, _, [], _, _, _, _, h, _, _ => by simp at h
  | _ + 1, _, _, _, [_], _, _, _, _, h, _, _ => by simp at h; omega
  | _ + 1, _, _, _, [_, _], _, _, _, _, h, _, _ => by simp at h; omega
  | _ + 1, _, _, _, [_, _, _], _, _, _, _, h, _, _ => by simp at h; omega

theorem evalC4PairPre_spec (wa wc pA1 pC1 pA2 pC2 : List ℕ)
    (A1 C1 A2 C2 : ℕ → ℕ → ℕ)
    (hwa : wa.length = 40) (hwc : wc.length = 40)
    (hpA1 : pA1.length = 40) (hpC1 : pC1.length = 40)
    (hpA2 : pA2.length = 40) (hpC2 : pC2.length = 40)
    (hA1b : ∀ s < 40, ∀ t < 40, A1 s t ≤ D_DEN) (hA2b : ∀ s < 40, ∀ t < 40, A2 s t ≤ D_DEN)
    (hC1b : ∀ u < 40, ∀ t < 40, C1 u t ≤ 100000 * D_DEN) (hC2b : ∀ u < 40, ∀ t < 40, C2 u t ≤ 100000 * D_DEN)
    (hA1 : ∀ s < 40, pA1[s]! = polyEval B71 40 (A1 s))
    (hC1 : ∀ u < 40, pC1[u]! = polyEval B71 40 (fun j => C1 u (39 - j)))
    (hA2 : ∀ s < 40, pA2[s]! = polyEval B71 40 (A2 s))
    (hC2 : ∀ u < 40, pC2[u]! = polyEval B71 40 (fun j => C2 u (39 - j))) :
    evalC4PairPre wa wc pA1 pC1 pA2 pC2 =
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! *
          (∑ t ∈ Finset.range 40, A1 s t * C1 u t) *
          (∑ t ∈ Finset.range 40, A2 s t * C2 u t) := by
  have hg1 := group4_71_spec C1 pC1 hpC1 hC1
  have hg2 := group4_71_spec C2 pC2 hpC2 hC2
  simp only [evalC4PairPre, forceListHead_eq, forceList10_eq]
  have hrows : ∀ (m off : ℕ) (ws r1 r2 : List ℕ) (acc : ℕ),
      off + m = 40 → ws.length = m → r1.length = m → r2.length = m →
      (∀ s < m, r1[s]! = polyEval B71 40 (A1 (off + s))) →
      (∀ s < m, r2[s]! = polyEval B71 40 (A2 (off + s))) →
      fusedPairRows wc (group4_71 pC1) (group4_71 pC2) ws r1 r2 acc =
        acc + ∑ s ∈ Finset.range m, ws[s]! * ∑ u ∈ Finset.range 40,
          wc[u]! * (∑ t ∈ Finset.range 40, A1 (off + s) t * C1 u t) *
            (∑ t ∈ Finset.range 40, A2 (off + s) t * C2 u t) := by
    intro m; induction m with
    | zero =>
      intro off ws r1 r2 acc _ hw hr1 hr2 _ _
      cases ws <;> cases r1 <;> cases r2 <;> simp_all [fusedPairRows]
    | succ m ih =>
      intro off ws r1 r2 acc hom hw hr1 hr2 h1 h2
      rcases ws with _ | ⟨w, ws⟩; · simp at hw
      rcases r1 with _ | ⟨a1, as1⟩; · simp at hr1
      rcases r2 with _ | ⟨a2, as2⟩; · simp at hr2
      have ha1 : a1 = polyEval B71 40 (A1 off) := by simpa using h1 0 (by omega)
      have ha2 : a2 = polyEval B71 40 (A2 off) := by simpa using h2 0 (by omega)
      have hch := fusedPairChunks_spec (A1 off) (A2 off) C1 C2
        (hA1b off (by omega)) (hA2b off (by omega)) hC1b hC2b
        10 0 (group4_71 pC1) (group4_71 pC2) wc 0 rfl hg1.1 hg2.1 hwc
        (fun k hk => by simpa using hg1.2 k hk) (fun k hk => by simpa using hg2.2 k hk)
      simp only [zero_add] at hch
      rw [← sum_range_40_chunks (fun u => wc[u]! *
        (∑ t ∈ Finset.range 40, A1 off t * C1 u t) *
        (∑ t ∈ Finset.range 40, A2 off t * C2 u t))] at hch
      simp only [fusedPairRows, nat_add_eq, nat_mul_eq, ha1, ha2, hch]
      rw [ih (off + 1) ws as1 as2 _ (by omega) (by simpa using hw) (by simpa using hr1) (by simpa using hr2)
          (fun s hs => by
            have := h1 (s + 1) (by omega)
            simpa only [List.getElem!_cons_succ, show off + (s + 1) = off + 1 + s by omega] using this)
          (fun s hs => by
            have := h2 (s + 1) (by omega)
            simpa only [List.getElem!_cons_succ, show off + (s + 1) = off + 1 + s by omega] using this)]
      conv_rhs => rw [Finset.sum_range_succ']
      have hcong : ∑ s ∈ Finset.range m, (w :: ws)[s + 1]! * ∑ u ∈ Finset.range 40,
            wc[u]! * (∑ t ∈ Finset.range 40, A1 (off + (s + 1)) t * C1 u t) *
              (∑ t ∈ Finset.range 40, A2 (off + (s + 1)) t * C2 u t) =
          ∑ s ∈ Finset.range m, ws[s]! * ∑ u ∈ Finset.range 40,
            wc[u]! * (∑ t ∈ Finset.range 40, A1 (off + 1 + s) t * C1 u t) *
              (∑ t ∈ Finset.range 40, A2 (off + 1 + s) t * C2 u t) := by
        apply Finset.sum_congr rfl; intro s _
        rw [show off + (s + 1) = off + 1 + s by omega]; rfl
      rw [hcong]; simp only [Nat.add_zero, List.getElem!_cons_zero]; ring
  have hfin := hrows 40 0 wa pA1 pA2 0 rfl hwa hpA1 hpA2
    (fun s hs => by simpa using hA1 s hs) (fun s hs => by simpa using hA2 s hs)
  simp only [zero_add] at hfin
  rw [hfin]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma fusedK22Chunks_spec (f1 f2 f3 f4 : ℕ → ℕ) (g1 g2 g3 g4 : ℕ → ℕ → ℕ)
    (hf1 : ∀ t < 40, f1 t ≤ D_DEN) (hf2 : ∀ t < 40, f2 t ≤ D_DEN)
    (hf3 : ∀ t < 40, f3 t ≤ D_DEN) (hf4 : ∀ t < 40, f4 t ≤ D_DEN)
    (hg1 : ∀ u < 40, ∀ t < 40, g1 u t ≤ 100000 * D_DEN)
    (hg2 : ∀ u < 40, ∀ t < 40, g2 u t ≤ 100000 * D_DEN)
    (hg3 : ∀ u < 40, ∀ t < 40, g3 u t ≤ 100000 * D_DEN)
    (hg4 : ∀ u < 40, ∀ t < 40, g4 u t ≤ 100000 * D_DEN) :
    ∀ (m off : ℕ) (ch1 ch2 ch3 ch4 ws : List ℕ) (acc : ℕ),
      off + m = 10 → ch1.length = m → ch2.length = m → ch3.length = m → ch4.length = m → ws.length = 4 * m →
      (∀ k < m, ch1[k]! = pack4ColsPoly B71 40 (g1 (4 * (off + k))) (g1 (4 * (off + k) + 1))
          (g1 (4 * (off + k) + 2)) (g1 (4 * (off + k) + 3))) →
      (∀ k < m, ch2[k]! = pack4ColsPoly B71 40 (g2 (4 * (off + k))) (g2 (4 * (off + k) + 1))
          (g2 (4 * (off + k) + 2)) (g2 (4 * (off + k) + 3))) →
      (∀ k < m, ch3[k]! = pack4ColsPoly B71 40 (g3 (4 * (off + k))) (g3 (4 * (off + k) + 1))
          (g3 (4 * (off + k) + 2)) (g3 (4 * (off + k) + 3))) →
      (∀ k < m, ch4[k]! = pack4ColsPoly B71 40 (g4 (4 * (off + k))) (g4 (4 * (off + k) + 1))
          (g4 (4 * (off + k) + 2)) (g4 (4 * (off + k) + 3))) →
      fusedK22Chunks (polyEval B71 40 f1) (polyEval B71 40 f2) (polyEval B71 40 f3) (polyEval B71 40 f4)
        ch1 ch2 ch3 ch4 ws acc =
        acc + ∑ k ∈ Finset.range m,
          let term (u : ℕ) :=
            ((∑ t ∈ Finset.range 40, f1 t * g1 u t) + (∑ t ∈ Finset.range 40, f2 t * g2 u t)) *
            ((∑ t ∈ Finset.range 40, f3 t * g3 u t) + (∑ t ∈ Finset.range 40, f4 t * g4 u t))
          ws[4 * k]! * term (4 * (off + k)) +
          ws[4 * k + 1]! * term (4 * (off + k) + 1) +
          ws[4 * k + 2]! * term (4 * (off + k) + 2) +
          ws[4 * k + 3]! * term (4 * (off + k) + 3)
  | 0, _, [], [], [], [], [], acc, _, _, _, _, _, _, _, _, _, _ => by simp [fusedK22Chunks]
  | m + 1, off, c1 :: cs1, c2 :: cs2, c3 :: cs3, c4 :: cs4, w0 :: w1 :: w2 :: w3 :: ws, acc,
      hom, h1, h2, h3, h4, hw, hc1, hc2, hc3, hc4 => by
    have hmc1 : c1 = pack4ColsPoly B71 40 (g1 (4 * off)) (g1 (4 * off + 1))
        (g1 (4 * off + 2)) (g1 (4 * off + 3)) := by simpa using hc1 0 (by omega)
    have hmc2 : c2 = pack4ColsPoly B71 40 (g2 (4 * off)) (g2 (4 * off + 1))
        (g2 (4 * off + 2)) (g2 (4 * off + 3)) := by simpa using hc2 0 (by omega)
    have hmc3 : c3 = pack4ColsPoly B71 40 (g3 (4 * off)) (g3 (4 * off + 1))
        (g3 (4 * off + 2)) (g3 (4 * off + 3)) := by simpa using hc3 0 (by omega)
    have hmc4 : c4 = pack4ColsPoly B71 40 (g4 (4 * off)) (g4 (4 * off + 1))
        (g4 (4 * off + 2)) (g4 (4 * off + 3)) := by simpa using hc4 0 (by omega)
    have hL := kronecker_1x4_sum2_exact f1 f2
      (g1 (4 * off)) (g1 (4 * off + 1)) (g1 (4 * off + 2)) (g1 (4 * off + 3))
      (g2 (4 * off)) (g2 (4 * off + 1)) (g2 (4 * off + 2)) (g2 (4 * off + 3))
      hf1 hf2 (hg1 _ (by omega)) (hg1 _ (by omega)) (hg1 _ (by omega)) (hg1 _ (by omega))
      (hg2 _ (by omega)) (hg2 _ (by omega)) (hg2 _ (by omega)) (hg2 _ (by omega))
    have hR := kronecker_1x4_sum2_exact f3 f4
      (g3 (4 * off)) (g3 (4 * off + 1)) (g3 (4 * off + 2)) (g3 (4 * off + 3))
      (g4 (4 * off)) (g4 (4 * off + 1)) (g4 (4 * off + 2)) (g4 (4 * off + 3))
      hf3 hf4 (hg3 _ (by omega)) (hg3 _ (by omega)) (hg3 _ (by omega)) (hg3 _ (by omega))
      (hg4 _ (by omega)) (hg4 _ (by omega)) (hg4 _ (by omega)) (hg4 _ (by omega))
    simp only [fusedK22Chunks, forceNat_eq, nat_add_eq, nat_mul_eq, nat_mod_eq, nat_shr_eq, hmc1, hmc2, hmc3, hmc4]
    rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]
    rw [fusedK22Chunks_spec f1 f2 f3 f4 g1 g2 g3 g4 hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4
      m (off + 1) cs1 cs2 cs3 cs4 ws _
      (by omega) (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
      (by simp at hw; omega)
      (fun k hk => by simpa only [List.getElem!_cons_succ, show off + (k + 1) = off + 1 + k by omega] using hc1 (k + 1) (by omega))
      (fun k hk => by simpa only [List.getElem!_cons_succ, show off + (k + 1) = off + 1 + k by omega] using hc2 (k + 1) (by omega))
      (fun k hk => by simpa only [List.getElem!_cons_succ, show off + (k + 1) = off + 1 + k by omega] using hc3 (k + 1) (by omega))
      (fun k hk => by simpa only [List.getElem!_cons_succ, show off + (k + 1) = off + 1 + k by omega] using hc4 (k + 1) (by omega))]
    dsimp only
    conv_rhs => rw [Finset.sum_range_succ']
    have hcong : ∑ k ∈ Finset.range m,
        ((w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1)]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1))) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1))) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + (k + 1))) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + (k + 1))) t))) +
         (w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1) + 1]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1)) + 1) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1)) + 1) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + (k + 1)) + 1) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + (k + 1)) + 1) t))) +
         (w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1) + 2]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1)) + 2) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1)) + 2) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + (k + 1)) + 2) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + (k + 1)) + 2) t))) +
         (w0 :: w1 :: w2 :: w3 :: ws)[4 * (k + 1) + 3]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + (k + 1)) + 3) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + (k + 1)) + 3) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + (k + 1)) + 3) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + (k + 1)) + 3) t)))) =
        ∑ k ∈ Finset.range m,
        (ws[4 * k]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k)) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k)) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + 1 + k)) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + 1 + k)) t))) +
         ws[4 * k + 1]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k) + 1) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k) + 1) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + 1 + k) + 1) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + 1 + k) + 1) t))) +
         ws[4 * k + 2]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k) + 2) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k) + 2) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + 1 + k) + 2) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + 1 + k) + 2) t))) +
         ws[4 * k + 3]! *
          (((∑ t ∈ Finset.range 40, f1 t * g1 (4 * (off + 1 + k) + 3) t) +
            (∑ t ∈ Finset.range 40, f2 t * g2 (4 * (off + 1 + k) + 3) t)) *
           ((∑ t ∈ Finset.range 40, f3 t * g3 (4 * (off + 1 + k) + 3) t) +
            (∑ t ∈ Finset.range 40, f4 t * g4 (4 * (off + 1 + k) + 3) t)))) := by
      apply Finset.sum_congr rfl; intro k _
      have hidx : off + (k + 1) = off + 1 + k := by omega
      have h0 : 4 * (k + 1) = 4 * k + 4 := by omega
      have h1' : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
      have h2' : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
      have h3' : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by omega
      rw [hidx, h3', h2', h1', h0]; rfl
    rw [hcong]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem!_cons_zero, List.getElem!_cons_succ]
    ring
  | 0, _, _ :: _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp at h
  | 0, _, _, _ :: _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | 0, _, _, _, _ :: _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | 0, _, _, _, _, _ :: _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | 0, _, _, _, _, _, _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ + 1, _, [], _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp at h
  | _ + 1, _, _, [], _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | _ + 1, _, _, _, [], _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | _ + 1, _, _, _, _, [], _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ + 1, _, _, _, _, _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ + 1, _, _, _, _, _, [_], _, _, _, _, _, _, h, _, _, _, _ => by simp at h; omega
  | _ + 1, _, _, _, _, _, [_, _], _, _, _, _, _, _, h, _, _, _, _ => by simp at h; omega
  | _ + 1, _, _, _, _, _, [_, _, _], _, _, _, _, _, _, h, _, _, _, _ => by simp at h; omega

theorem evalC4K22Pre_spec (wa wc pA1 pC1 pA2 pC2 pA3 pC3 pA4 pC4 : List ℕ)
    (A1 C1 A2 C2 A3 C3 A4 C4 : ℕ → ℕ → ℕ)
    (hwa : wa.length = 40) (hwc : wc.length = 40)
    (hpA1 : pA1.length = 40) (hpC1 : pC1.length = 40)
    (hpA2 : pA2.length = 40) (hpC2 : pC2.length = 40)
    (hpA3 : pA3.length = 40) (hpC3 : pC3.length = 40)
    (hpA4 : pA4.length = 40) (hpC4 : pC4.length = 40)
    (hA1b : ∀ s < 40, ∀ t < 40, A1 s t ≤ D_DEN) (hA2b : ∀ s < 40, ∀ t < 40, A2 s t ≤ D_DEN)
    (hA3b : ∀ s < 40, ∀ t < 40, A3 s t ≤ D_DEN) (hA4b : ∀ s < 40, ∀ t < 40, A4 s t ≤ D_DEN)
    (hC1b : ∀ u < 40, ∀ t < 40, C1 u t ≤ 100000 * D_DEN) (hC2b : ∀ u < 40, ∀ t < 40, C2 u t ≤ 100000 * D_DEN)
    (hC3b : ∀ u < 40, ∀ t < 40, C3 u t ≤ 100000 * D_DEN) (hC4b : ∀ u < 40, ∀ t < 40, C4 u t ≤ 100000 * D_DEN)
    (hA1 : ∀ s < 40, pA1[s]! = polyEval B71 40 (A1 s)) (hC1 : ∀ u < 40, pC1[u]! = polyEval B71 40 (fun j => C1 u (39 - j)))
    (hA2 : ∀ s < 40, pA2[s]! = polyEval B71 40 (A2 s)) (hC2 : ∀ u < 40, pC2[u]! = polyEval B71 40 (fun j => C2 u (39 - j)))
    (hA3 : ∀ s < 40, pA3[s]! = polyEval B71 40 (A3 s)) (hC3 : ∀ u < 40, pC3[u]! = polyEval B71 40 (fun j => C3 u (39 - j)))
    (hA4 : ∀ s < 40, pA4[s]! = polyEval B71 40 (A4 s)) (hC4 : ∀ u < 40, pC4[u]! = polyEval B71 40 (fun j => C4 u (39 - j))) :
    evalC4K22Pre wa wc pA1 pC1 pA2 pC2 pA3 pC3 pA4 pC4 =
      ∑ s ∈ Finset.range 40, ∑ u ∈ Finset.range 40,
        wa[s]! * wc[u]! *
          ((∑ t ∈ Finset.range 40, A1 s t * C1 u t) + (∑ t ∈ Finset.range 40, A2 s t * C2 u t)) *
          ((∑ t ∈ Finset.range 40, A3 s t * C3 u t) + (∑ t ∈ Finset.range 40, A4 s t * C4 u t)) := by
  have hg1 := group4_71_spec C1 pC1 hpC1 hC1
  have hg2 := group4_71_spec C2 pC2 hpC2 hC2
  have hg3 := group4_71_spec C3 pC3 hpC3 hC3
  have hg4 := group4_71_spec C4 pC4 hpC4 hC4
  simp only [evalC4K22Pre, forceListHead_eq, forceList10_eq]
  have hrows : ∀ (m off : ℕ) (ws r1 r2 r3 r4 : List ℕ) (acc : ℕ),
      off + m = 40 → ws.length = m → r1.length = m → r2.length = m → r3.length = m → r4.length = m →
      (∀ s < m, r1[s]! = polyEval B71 40 (A1 (off + s))) →
      (∀ s < m, r2[s]! = polyEval B71 40 (A2 (off + s))) →
      (∀ s < m, r3[s]! = polyEval B71 40 (A3 (off + s))) →
      (∀ s < m, r4[s]! = polyEval B71 40 (A4 (off + s))) →
      fusedK22Rows wc (group4_71 pC1) (group4_71 pC2) (group4_71 pC3) (group4_71 pC4) ws r1 r2 r3 r4 acc =
        acc + ∑ s ∈ Finset.range m, ws[s]! * ∑ u ∈ Finset.range 40,
          wc[u]! *
            (((∑ t ∈ Finset.range 40, A1 (off + s) t * C1 u t) + (∑ t ∈ Finset.range 40, A2 (off + s) t * C2 u t)) *
             ((∑ t ∈ Finset.range 40, A3 (off + s) t * C3 u t) + (∑ t ∈ Finset.range 40, A4 (off + s) t * C4 u t))) := by
    intro m; induction m with
    | zero =>
      intro off ws r1 r2 r3 r4 acc _ hw hr1 hr2 hr3 hr4 _ _ _ _
      cases ws <;> cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> simp_all [fusedK22Rows]
    | succ m ih =>
      intro off ws r1 r2 r3 r4 acc hom hw hr1 hr2 hr3 hr4 h1 h2 h3 h4
      rcases ws with _ | ⟨w, ws⟩; · simp at hw
      rcases r1 with _ | ⟨a1, as1⟩; · simp at hr1
      rcases r2 with _ | ⟨a2, as2⟩; · simp at hr2
      rcases r3 with _ | ⟨a3, as3⟩; · simp at hr3
      rcases r4 with _ | ⟨a4, as4⟩; · simp at hr4
      have ha1 : a1 = polyEval B71 40 (A1 off) := by simpa using h1 0 (by omega)
      have ha2 : a2 = polyEval B71 40 (A2 off) := by simpa using h2 0 (by omega)
      have ha3 : a3 = polyEval B71 40 (A3 off) := by simpa using h3 0 (by omega)
      have ha4 : a4 = polyEval B71 40 (A4 off) := by simpa using h4 0 (by omega)
      have hch := fusedK22Chunks_spec (A1 off) (A2 off) (A3 off) (A4 off) C1 C2 C3 C4
        (hA1b off (by omega)) (hA2b off (by omega)) (hA3b off (by omega)) (hA4b off (by omega))
        hC1b hC2b hC3b hC4b
        10 0 (group4_71 pC1) (group4_71 pC2) (group4_71 pC3) (group4_71 pC4) wc 0 rfl
        hg1.1 hg2.1 hg3.1 hg4.1 hwc
        (fun k hk => by simpa using hg1.2 k hk) (fun k hk => by simpa using hg2.2 k hk)
        (fun k hk => by simpa using hg3.2 k hk) (fun k hk => by simpa using hg4.2 k hk)
      simp only [zero_add] at hch
      rw [← sum_range_40_chunks (fun u => wc[u]! *
        (((∑ t ∈ Finset.range 40, A1 off t * C1 u t) + (∑ t ∈ Finset.range 40, A2 off t * C2 u t)) *
         ((∑ t ∈ Finset.range 40, A3 off t * C3 u t) + (∑ t ∈ Finset.range 40, A4 off t * C4 u t))))] at hch
      simp only [fusedK22Rows, nat_add_eq, nat_mul_eq, ha1, ha2, ha3, ha4, hch]
      rw [ih (off + 1) ws as1 as2 as3 as4 _ (by omega) (by simpa using hw)
          (by simpa using hr1) (by simpa using hr2) (by simpa using hr3) (by simpa using hr4)
          (fun s hs => by simpa only [List.getElem!_cons_succ, show off + (s + 1) = off + 1 + s by omega] using h1 (s + 1) (by omega))
          (fun s hs => by simpa only [List.getElem!_cons_succ, show off + (s + 1) = off + 1 + s by omega] using h2 (s + 1) (by omega))
          (fun s hs => by simpa only [List.getElem!_cons_succ, show off + (s + 1) = off + 1 + s by omega] using h3 (s + 1) (by omega))
          (fun s hs => by simpa only [List.getElem!_cons_succ, show off + (s + 1) = off + 1 + s by omega] using h4 (s + 1) (by omega))]
      conv_rhs => rw [Finset.sum_range_succ']
      have hcong : ∑ s ∈ Finset.range m, (w :: ws)[s + 1]! * ∑ u ∈ Finset.range 40,
            wc[u]! * (((∑ t ∈ Finset.range 40, A1 (off + (s + 1)) t * C1 u t) +
                       (∑ t ∈ Finset.range 40, A2 (off + (s + 1)) t * C2 u t)) *
                      ((∑ t ∈ Finset.range 40, A3 (off + (s + 1)) t * C3 u t) +
                       (∑ t ∈ Finset.range 40, A4 (off + (s + 1)) t * C4 u t))) =
          ∑ s ∈ Finset.range m, ws[s]! * ∑ u ∈ Finset.range 40,
            wc[u]! * (((∑ t ∈ Finset.range 40, A1 (off + 1 + s) t * C1 u t) +
                       (∑ t ∈ Finset.range 40, A2 (off + 1 + s) t * C2 u t)) *
                      ((∑ t ∈ Finset.range 40, A3 (off + 1 + s) t * C3 u t) +
                       (∑ t ∈ Finset.range 40, A4 (off + 1 + s) t * C4 u t))) := by
        apply Finset.sum_congr rfl; intro s _
        rw [show off + (s + 1) = off + 1 + s by omega]; rfl
      rw [hcong]; simp only [Nat.add_zero, List.getElem!_cons_zero]; ring
  have hfin := hrows 40 0 wa pA1 pA2 pA3 pA4 0 rfl hwa hpA1 hpA2 hpA3 hpA4
    (fun s hs => by simpa using hA1 s hs) (fun s hs => by simpa using hA2 s hs)
    (fun s hs => by simpa using hA3 s hs) (fun s hs => by simpa using hA4 s hs)
  simp only [zero_add] at hfin
  rw [hfin]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; ring


private lemma maskedDotVec_spec (mask : ℕ) :
    ∀ (y : ℕ) (vs : List ℕ) (acc : ℕ),
      maskedDotVec mask y vs acc =
        acc + ∑ j ∈ Finset.range vs.length,
          if (mask >>> (y + j)) % 2 = 1 then vs[j]! else 0
  | _, [], acc => by simp [maskedDotVec]
  | y, v :: vs, acc => by
    conv_lhs => unfold maskedDotVec
    simp only [nat_mod_eq, nat_shr_eq, nat_add_eq]
    by_cases hb : (mask >>> y) % 2 = 1
    · have hbeq : Nat.beq ((mask >>> y) % 2) 1 = true := (nat_beq_iff _ _).mpr hb
      simp only [hbeq, ite_true]
      rw [maskedDotVec_spec mask (y + 1) vs (acc + v), List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero, hb, ite_true, List.getElem!_cons_zero]
      have hcong : ∑ j ∈ Finset.range vs.length,
            (if (mask >>> (y + (j + 1))) % 2 = 1 then (v :: vs)[j + 1]! else 0) =
          ∑ j ∈ Finset.range vs.length,
            (if (mask >>> ((y + 1) + j)) % 2 = 1 then vs[j]! else 0) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show y + (j + 1) = (y + 1) + j by omega]; rfl
      rw [hcong]; ring
    · have hbeq : Nat.beq ((mask >>> y) % 2) 1 = false := by
        cases h : Nat.beq ((mask >>> y) % 2) 1
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hb
      simp only [hbeq, Bool.false_eq_true, ite_false]
      rw [maskedDotVec_spec mask (y + 1) vs acc, List.length_cons, Finset.sum_range_succ']
      simp only [hb, ite_false, add_zero]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [show y + (j + 1) = (y + 1) + j by omega]; rfl

private lemma quadFormBitmask_spec_go (allV : List ℕ) :
    ∀ (vxs ms : List ℕ) (acc : ℕ), vxs.length = ms.length →
      quadFormBitmask allV vxs ms acc =
        acc + ∑ i ∈ Finset.range vxs.length, ∑ j ∈ Finset.range allV.length,
          if (ms[i]! >>> j) % 2 = 1 then vxs[i]! * allV[j]! else 0
  | [], [], acc, _ => by simp [quadFormBitmask]
  | vx :: vxs, m :: ms, acc, hlen => by
    conv_lhs => unfold quadFormBitmask
    simp only [nat_add_eq, nat_mul_eq]
    by_cases hm : m = 0
    · have hbeq : Nat.beq m 0 = true := (nat_beq_iff _ _).mpr hm
      simp only [hbeq, ite_true]
      rw [quadFormBitmask_spec_go allV vxs ms acc (by simpa using hlen),
          List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem!_cons_zero, hm, Nat.zero_shiftRight, Nat.zero_mod,
                 zero_ne_one, ite_false, Finset.sum_const_zero, add_zero]
      rfl
    · have hbeq : Nat.beq m 0 = false := by
        cases h : Nat.beq m 0
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hm
      simp only [hbeq, Bool.false_eq_true, ite_false]
      rw [quadFormBitmask_spec_go allV vxs ms _ (by simpa using hlen),
          maskedDotVec_spec m 0 allV 0, zero_add,
          List.length_cons, Finset.sum_range_succ']
      simp only [zero_add, List.getElem!_cons_zero]
      have hmul : vx * ∑ j ∈ Finset.range allV.length, (if (m >>> j) % 2 = 1 then allV[j]! else 0) =
          ∑ j ∈ Finset.range allV.length, if (m >>> j) % 2 = 1 then vx * allV[j]! else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [hmul]
      have hcong : ∑ i ∈ Finset.range vxs.length, ∑ j ∈ Finset.range allV.length,
            (if (m :: ms)[i + 1]! >>> j % 2 = 1 then (vx :: vxs)[i + 1]! * allV[j]! else 0) =
          ∑ i ∈ Finset.range vxs.length, ∑ j ∈ Finset.range allV.length,
            (if ms[i]! >>> j % 2 = 1 then vxs[i]! * allV[j]! else 0) := by
        apply Finset.sum_congr rfl; intro i _; rfl
      rw [hcong]; ring
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen => by simp at hlen

theorem quadFormBitmask_spec {allV masks : List ℕ} (hlen : allV.length = masks.length) :
    quadFormBitmask allV allV masks 0 =
      ∑ i ∈ Finset.range allV.length, ∑ j ∈ Finset.range allV.length,
        if (masks[i]! >>> j) % 2 = 1 then allV[i]! * allV[j]! else 0 := by
  simpa using quadFormBitmask_spec_go allV allV masks 0 hlen


private lemma spLookup_eq_zero_of_sorted_lt :
    ∀ {row : List ℕ} {prev t : ℕ}, spRowColsSorted prev row → t < prev → spLookup row t = 0
  | [], _, _, _, _ => rfl
  | x :: xs, prev, t, ⟨h1, _, h3⟩, hlt => by
    have hne : Nat.beq (x % 64) t = false := by
      cases h : Nat.beq (x % 64) t
      · rfl
      · have := (nat_beq_iff _ _).mp h; omega
    simp only [spLookup, nat_mod_eq, hne, Bool.false_eq_true, ite_false]
    exact spLookup_eq_zero_of_sorted_lt h3 (by omega)

private lemma spRowColsSorted_length_le :
    ∀ {row : List ℕ} {prev : ℕ}, prev ≤ 40 → spRowColsSorted prev row → row.length + prev ≤ 40
  | [], prev, hprev, _ => by simp; omega
  | x :: xs, prev, _, ⟨h1, h2, h3⟩ => by
    have ih := spRowColsSorted_length_le (by omega) h3
    simp only [List.length_cons]; omega

private lemma spRowColsSorted_mono :
    ∀ {row : List ℕ} {p1 p2 : ℕ}, p1 ≤ p2 → spRowColsSorted p2 row → spRowColsSorted p1 row
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, hle, ⟨h1, h2, h3⟩ => ⟨le_trans hle h1, h2, h3⟩

private lemma mergeVPack96_spec :
    ∀ (f prev : ℕ) (xs ys : List ℕ) (acc : ℕ),
      xs.length + ys.length ≤ f →
      spRowColsSorted prev xs → spRowColsSorted prev ys →
      mergeVPack96 f xs ys acc =
        acc + ∑ v ∈ Finset.Ico prev 40, spLookup xs v * spLookup ys v * B96 ^ (39 - v)
  | f, prev, [], ys, acc, _, _, _ => by
    cases f <;> simp [mergeVPack96, spLookup]
  | f, prev, x :: xs, [], acc, _, _, _ => by
    cases f <;> simp [mergeVPack96, spLookup]
  | 0, _, _ :: _, _ :: _, _, hf, _, _ => by simp at hf
  | f + 1, prev, x :: xs, y :: ys, acc, hf, ⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩ => by
    by_cases hxy : x % 64 = y % 64
    · have hbeq : Nat.beq (x % 64) (y % 64) = true := (nat_beq_iff _ _).mpr hxy
      have ih := mergeVPack96_spec f (x % 64 + 1) xs ys
        (acc + (x >>> 6) * (y >>> 6) * pow96r (x % 64))
        (by simp at hf; omega) hx3 (by rw [hxy]; exact hy3)
      simp only [mergeVPack96, nat_mod_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, hbeq, ite_true]
      rw [ih, pow96r_eq hx2]
      have hsplit : Finset.Ico prev 40 =
          Finset.Ico prev (x % 64) ∪ ({x % 64} ∪ Finset.Ico (x % 64 + 1) 40) := by
        ext v; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hd1 : Disjoint (Finset.Ico prev (x % 64)) ({x % 64} ∪ Finset.Ico (x % 64 + 1) 40) := by
        rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
      have hd2 : Disjoint ({x % 64} : Finset ℕ) (Finset.Ico (x % 64 + 1) 40) := by
        rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
      rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      have hz : ∑ v ∈ Finset.Ico prev (x % 64),
          spLookup (x :: xs) v * spLookup (y :: ys) v * B96 ^ (39 - v) = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        have hv' := Finset.mem_Ico.mp hv
        have hxs : spRowColsSorted (x % 64) (x :: xs) := ⟨le_rfl, hx2, hx3⟩
        rw [spLookup_eq_zero_of_sorted_lt hxs hv'.2, zero_mul, zero_mul]
      have hm1 : spLookup (x :: xs) (x % 64) = x >>> 6 := by
        simp [spLookup, nat_mod_eq]
      have hm2 : spLookup (y :: ys) (x % 64) = y >>> 6 := by
        simp [spLookup, nat_mod_eq, (nat_beq_iff _ _).mpr hxy.symm]
      have ht : ∑ v ∈ Finset.Ico (x % 64 + 1) 40,
            spLookup (x :: xs) v * spLookup (y :: ys) v * B96 ^ (39 - v) =
          ∑ v ∈ Finset.Ico (x % 64 + 1) 40, spLookup xs v * spLookup ys v * B96 ^ (39 - v) := by
        apply Finset.sum_congr rfl; intro v hv
        have hv' := Finset.mem_Ico.mp hv
        have h1 : Nat.beq (x % 64) v = false := by
          cases h : Nat.beq (x % 64) v
          · rfl
          · have := (nat_beq_iff _ _).mp h; omega
        have h2 : Nat.beq (y % 64) v = false := by
          cases h : Nat.beq (y % 64) v
          · rfl
          · have := (nat_beq_iff _ _).mp h; omega
        simp [spLookup, nat_mod_eq, h1, h2]
      rw [hz, zero_add, hm1, hm2, ht]; ring
    · have hbeq : Nat.beq (x % 64) (y % 64) = false := by
        cases h : Nat.beq (x % 64) (y % 64)
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hxy
      by_cases hlt : x % 64 + 1 ≤ y % 64
      · have hble : Nat.ble (x % 64 + 1) (y % 64) = true := (nat_ble_iff _ _).mpr hlt
        have ih := mergeVPack96_spec f (x % 64 + 1) xs (y :: ys) acc
          (by simp only [List.length_cons] at hf ⊢; omega) hx3 ⟨hlt, hy2, hy3⟩
        simp only [mergeVPack96, nat_mod_eq, nat_add_eq, hbeq, Bool.false_eq_true, ite_false, hble, ite_true]
        rw [ih]
        have hsplit : Finset.Ico prev 40 = Finset.Ico prev (x % 64 + 1) ∪ Finset.Ico (x % 64 + 1) 40 := by
          ext v; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Ico prev (x % 64 + 1)) (Finset.Ico (x % 64 + 1) 40) := by
          rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
        rw [hsplit, Finset.sum_union hd]
        have hz : ∑ v ∈ Finset.Ico prev (x % 64 + 1),
            spLookup (x :: xs) v * spLookup (y :: ys) v * B96 ^ (39 - v) = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          have hv' := Finset.mem_Ico.mp hv
          have hys : spRowColsSorted (y % 64) (y :: ys) := ⟨le_rfl, hy2, hy3⟩
          rw [spLookup_eq_zero_of_sorted_lt hys (by omega), mul_zero, zero_mul]
        have ht : ∑ v ∈ Finset.Ico (x % 64 + 1) 40,
              spLookup (x :: xs) v * spLookup (y :: ys) v * B96 ^ (39 - v) =
            ∑ v ∈ Finset.Ico (x % 64 + 1) 40, spLookup xs v * spLookup (y :: ys) v * B96 ^ (39 - v) := by
          apply Finset.sum_congr rfl; intro v hv
          have hv' := Finset.mem_Ico.mp hv
          have h1 : Nat.beq (x % 64) v = false := by
            cases h : Nat.beq (x % 64) v
            · rfl
            · have := (nat_beq_iff _ _).mp h; omega
          simp [spLookup, nat_mod_eq, h1]
        rw [hz, zero_add, ht]
      · have hble : Nat.ble (x % 64 + 1) (y % 64) = false := by
          cases h : Nat.ble (x % 64 + 1) (y % 64)
          · rfl
          · exact absurd ((nat_ble_iff _ _).mp h) hlt
        have ih := mergeVPack96_spec f (y % 64 + 1) (x :: xs) ys acc
          (by simp only [List.length_cons] at hf ⊢; omega) ⟨by omega, hx2, hx3⟩ hy3
        simp only [mergeVPack96, nat_mod_eq, nat_add_eq, hbeq, Bool.false_eq_true, ite_false, hble]
        rw [ih]
        have hsplit : Finset.Ico prev 40 = Finset.Ico prev (y % 64 + 1) ∪ Finset.Ico (y % 64 + 1) 40 := by
          ext v; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Ico prev (y % 64 + 1)) (Finset.Ico (y % 64 + 1) 40) := by
          rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
        rw [hsplit, Finset.sum_union hd]
        have hz : ∑ v ∈ Finset.Ico prev (y % 64 + 1),
            spLookup (x :: xs) v * spLookup (y :: ys) v * B96 ^ (39 - v) = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          have hv' := Finset.mem_Ico.mp hv
          have hxs : spRowColsSorted (x % 64) (x :: xs) := ⟨le_rfl, hx2, hx3⟩
          rw [spLookup_eq_zero_of_sorted_lt hxs (by omega), zero_mul, zero_mul]
        have ht : ∑ v ∈ Finset.Ico (y % 64 + 1) 40,
              spLookup (x :: xs) v * spLookup (y :: ys) v * B96 ^ (39 - v) =
            ∑ v ∈ Finset.Ico (y % 64 + 1) 40, spLookup (x :: xs) v * spLookup ys v * B96 ^ (39 - v) := by
          apply Finset.sum_congr rfl; intro v hv
          have hv' := Finset.mem_Ico.mp hv
          have h2 : Nat.beq (y % 64) v = false := by
            cases h : Nat.beq (y % 64) v
            · rfl
            · have := (nat_beq_iff _ _).mp h; omega
          simp [spLookup, nat_mod_eq, h2]
        rw [hz, zero_add, ht]

private lemma mergeUDot96_spec (vPack : ℕ) (Fce : ℕ → ℕ → ℕ) (vVec : ℕ → ℕ)
    (hvPack : vPack = polyEval B96 40 (fun j => vVec (39 - j)))
    (hFceB : ∀ u < 40, ∀ v < 40, Fce u v ≤ D_DEN)
    (hvVecB : ∀ v < 40, vVec v ≤ D_DEN * (100000 * D_DEN)) :
    ∀ (f cur : ℕ) (xs ys fRows : List ℕ) (acc : ℕ),
      xs.length + ys.length + fRows.length ≤ f →
      cur + fRows.length = 40 →
      spRowColsSorted cur xs → spRowColsSorted cur ys →
      (∀ j < fRows.length, fRows[j]! = polyEval B96 40 (Fce (cur + j))) →
      mergeUDot96 vPack f cur xs ys fRows acc =
        acc + ∑ u ∈ Finset.Ico cur 40,
          spLookup xs u * spLookup ys u * ∑ v ∈ Finset.range 40, Fce u v * vVec v
  | f, cur, [], ys, fRows, acc, _, _, _, _, _ => by
    cases f <;> simp [mergeUDot96, spLookup]
  | f, cur, x :: xs, [], fRows, acc, _, _, _, _, _ => by
    cases f <;> simp [mergeUDot96, spLookup]
  | f, cur, x :: xs, y :: ys, [], acc, _, hcl, _, _, _ => by
    have h40 : cur = 40 := by simp at hcl; omega
    subst h40; cases f <;> simp [mergeUDot96]
  | 0, _, _ :: _, _ :: _, _ :: _, _, hf, _, _, _, _ => by simp at hf
  | f + 1, cur, x :: xs, y :: ys, fRow :: fRows, acc, hf, hcl,
      ⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩, hfR => by
    have hcur_lt : cur < 40 := by simp at hcl; omega
    by_cases hxy : x % 64 = y % 64
    · have hbeq : Nat.beq (x % 64) (y % 64) = true := (nat_beq_iff _ _).mpr hxy
      by_cases hci : cur = x % 64
      · have hbc : Nat.beq cur (x % 64) = true := (nat_beq_iff _ _).mpr hci
        have hrow0 : fRow = polyEval B96 40 (Fce cur) := by simpa using hfR 0 (by simp)
        have hdot : ((fRow * vPack) >>> 3744) % B96 = ∑ v ∈ Finset.range 40, Fce cur v * vVec v := by
          rw [hrow0, hvPack, B96_eq]
          refine kronecker_dot_exact 96 40 (by decide) (Fce cur) vVec (fun r _ => ?_)
          unfold cauchyCoeff
          calc ∑ i ∈ Finset.range 40, (if i ≤ r ∧ r - i < 40 then Fce cur i * vVec (39 - (r - i)) else 0)
              ≤ ∑ _i ∈ Finset.range 40, (D_DEN * (D_DEN * (100000 * D_DEN))) := by
                apply Finset.sum_le_sum; intro i hi
                split_ifs with hc
                · exact Nat.mul_le_mul (hFceB cur hcur_lt i (Finset.mem_range.mp hi))
                    (hvVecB (39 - (r - i)) (by omega))
                · exact Nat.zero_le _
            _ = 40 * (D_DEN * (D_DEN * (100000 * D_DEN))) := by simp
            _ < 2 ^ 96 := b96_cap_k4
        have ih := mergeUDot96_spec vPack Fce vVec hvPack hFceB hvVecB
          f (cur + 1) xs ys fRows (acc + (x >>> 6) * (y >>> 6) * (((fRow * vPack) >>> 3744) % B96))
          (by simp at hf; omega) (by simp at hcl; omega)
          (by rw [← hci] at hx3; exact hx3) (by rw [← hxy, ← hci] at hy3; exact hy3)
          (fun j hj => by
            have := hfR (j + 1) (by simp; omega)
            simpa only [List.getElem!_cons_succ, show cur + (j + 1) = cur + 1 + j by omega] using this)
        simp only [mergeUDot96, nat_mod_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, hbeq, hbc, ite_true]
        rw [ih, hdot]
        have hsplit : Finset.Ico cur 40 = {cur} ∪ Finset.Ico (cur + 1) 40 := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hd : Disjoint ({cur} : Finset ℕ) (Finset.Ico (cur + 1) 40) := by
          rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
        rw [hsplit, Finset.sum_union hd, Finset.sum_singleton]
        have hm1 : spLookup (x :: xs) cur = x >>> 6 := by
          simp [spLookup, nat_mod_eq, (nat_beq_iff _ _).mpr hci.symm]
        have hye : y % 64 = cur := by rw [← hxy, ← hci]
        have hm2 : spLookup (y :: ys) cur = y >>> 6 := by
          simp [spLookup, nat_mod_eq, (nat_beq_iff _ _).mpr hye]
        have ht : ∑ u ∈ Finset.Ico (cur + 1) 40,
              spLookup (x :: xs) u * spLookup (y :: ys) u * ∑ v ∈ Finset.range 40, Fce u v * vVec v =
            ∑ u ∈ Finset.Ico (cur + 1) 40,
              spLookup xs u * spLookup ys u * ∑ v ∈ Finset.range 40, Fce u v * vVec v := by
          apply Finset.sum_congr rfl; intro u hu
          have hu' := Finset.mem_Ico.mp hu
          have h1 : Nat.beq (x % 64) u = false := by
            cases h : Nat.beq (x % 64) u
            · rfl
            · have := (nat_beq_iff _ _).mp h; omega
          have h2 : Nat.beq (y % 64) u = false := by
            cases h : Nat.beq (y % 64) u
            · rfl
            · have := (nat_beq_iff _ _).mp h; omega
          simp [spLookup, nat_mod_eq, h1, h2]
        rw [hm1, hm2, ht]; ring
      · have hbc : Nat.beq cur (x % 64) = false := by
          cases h : Nat.beq cur (x % 64)
          · rfl
          · exact absurd ((nat_beq_iff _ _).mp h) hci
        have ih := mergeUDot96_spec vPack Fce vVec hvPack hFceB hvVecB
          f (cur + 1) (x :: xs) (y :: ys) fRows acc
          (by simp only [List.length_cons] at hf ⊢; omega) (by simp at hcl; omega)
          ⟨by omega, hx2, hx3⟩ ⟨by omega, hy2, hy3⟩
          (fun j hj => by
            have := hfR (j + 1) (by simp; omega)
            simpa only [List.getElem!_cons_succ, show cur + (j + 1) = cur + 1 + j by omega] using this)
        simp only [mergeUDot96, nat_mod_eq, nat_add_eq, hbeq, ite_true, hbc, Bool.false_eq_true, ite_false]
        rw [ih]
        have hsplit : Finset.Ico cur 40 = {cur} ∪ Finset.Ico (cur + 1) 40 := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hd : Disjoint ({cur} : Finset ℕ) (Finset.Ico (cur + 1) 40) := by
          rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
        rw [hsplit, Finset.sum_union hd, Finset.sum_singleton]
        have hxs : spRowColsSorted (cur + 1) (x :: xs) := ⟨by omega, hx2, hx3⟩
        rw [spLookup_eq_zero_of_sorted_lt hxs (Nat.lt_succ_self cur),
            zero_mul, zero_mul, zero_add]
    · have hbeq : Nat.beq (x % 64) (y % 64) = false := by
        cases h : Nat.beq (x % 64) (y % 64)
        · rfl
        · exact absurd ((nat_beq_iff _ _).mp h) hxy
      by_cases hlt : x % 64 + 1 ≤ y % 64
      · have hble : Nat.ble (x % 64 + 1) (y % 64) = true := (nat_ble_iff _ _).mpr hlt
        have ih := mergeUDot96_spec vPack Fce vVec hvPack hFceB hvVecB
          f cur xs (y :: ys) (fRow :: fRows) acc
          (by simp only [List.length_cons] at hf ⊢; omega) hcl (spRowColsSorted_mono (by omega) hx3) ⟨hy1, hy2, hy3⟩ hfR
        simp only [mergeUDot96, nat_mod_eq, nat_add_eq, hbeq, Bool.false_eq_true, ite_false, hble, ite_true]
        rw [ih]; apply congrArg (acc + ·)
        apply Finset.sum_congr rfl; intro u hu
        have hu' := Finset.mem_Ico.mp hu
        by_cases hux : x % 64 = u
        · have hys : spRowColsSorted (y % 64) (y :: ys) := ⟨le_rfl, hy2, hy3⟩
          have h0 := spLookup_eq_zero_of_sorted_lt hys (show u < y % 64 by omega)
          simp [h0]
        · have h1 : Nat.beq (x % 64) u = false := by
            cases h : Nat.beq (x % 64) u
            · rfl
            · exact absurd ((nat_beq_iff _ _).mp h) hux
          simp [spLookup, nat_mod_eq, h1]
      · have hble : Nat.ble (x % 64 + 1) (y % 64) = false := by
          cases h : Nat.ble (x % 64 + 1) (y % 64)
          · rfl
          · exact absurd ((nat_ble_iff _ _).mp h) hlt
        have ih := mergeUDot96_spec vPack Fce vVec hvPack hFceB hvVecB
          f cur (x :: xs) ys (fRow :: fRows) acc
          (by simp only [List.length_cons] at hf ⊢; omega) hcl ⟨hx1, hx2, hx3⟩ (spRowColsSorted_mono (by omega) hy3) hfR
        simp only [mergeUDot96, nat_mod_eq, nat_add_eq, hbeq, Bool.false_eq_true, ite_false, hble]
        rw [ih]; apply congrArg (acc + ·)
        apply Finset.sum_congr rfl; intro u hu
        have hu' := Finset.mem_Ico.mp hu
        by_cases huy : y % 64 = u
        · have hxs : spRowColsSorted (x % 64) (x :: xs) := ⟨le_rfl, hx2, hx3⟩
          have h0 := spLookup_eq_zero_of_sorted_lt hxs (show u < x % 64 by omega)
          simp [h0]
        · have h2 : Nat.beq (y % 64) u = false := by
            cases h : Nat.beq (y % 64) u
            · rfl
            · exact absurd ((nat_beq_iff _ _).mp h) huy
          simp [spLookup, nat_mod_eq, h2]

private lemma polyEval_eq_zero_imp (B n : ℕ) (hB : 0 < B) (f : ℕ → ℕ)
    (h0 : polyEval B n f = 0) : ∀ j < n, f j = 0 := by
  intro j hj
  have hmem : j ∈ Finset.range n := Finset.mem_range.mpr hj
  have hle : f j * B ^ j ≤ polyEval B n f := by
    unfold polyEval
    exact Finset.single_le_sum (f := fun i => f i * B ^ i) (fun _ _ => Nat.zero_le _) hmem
  rw [h0] at hle
  have hprod : f j * B ^ j = 0 := Nat.le_zero.mp hle
  exact (Nat.mul_eq_zero.mp hprod).resolve_right (Nat.ne_of_gt (Nat.pow_pos hB))

private lemma B96_pos : 0 < B96 := by rw [B96_eq]; positivity

private lemma k4Inner96_cons (rac rae fce96 : List ℕ) (cur x : ℕ) (xs : List ℕ)
    (w : ℕ) (ws : List ℕ) (bc : List ℕ) (bcs : List (List ℕ))
    (be : List ℕ) (bes : List (List ℕ)) (acc : ℕ) :
    k4Inner96 rac rae fce96 cur (x :: xs) (w :: ws) (bc :: bcs) (be :: bes) acc =
      if Nat.beq cur (Nat.mod x 64) then
        forceNat (mergeVPack96 80 rae be 0) (fun vPack =>
          if Nat.beq vPack 0 then
            k4Inner96 rac rae fce96 (Nat.add cur 1) xs ws bcs bes acc
          else
            let qv := mergeUDot96 vPack 120 0 rac bc fce96 0
            k4Inner96 rac rae fce96 (Nat.add cur 1) xs ws bcs bes
              (Nat.add acc (Nat.mul (Nat.mul w (Nat.shiftRight x 6)) qv)))
      else
        k4Inner96 rac rae fce96 (Nat.add cur 1) (x :: xs) ws bcs bes acc := rfl

private lemma k4Inner96_cur_term (wb : List ℕ) (rac rae bc be fce96 : List ℕ)
    (Fce : ℕ → ℕ → ℕ) (cur x w : ℕ) (xs : List ℕ)
    (hfce : fce96.length = 40)
    (hvrac : spRowValid 0 rac = true) (hvrae : spRowValid 0 rae = true)
    (hvsbc : spRowColsSorted 0 bc) (hvsbe : spRowColsSorted 0 be)
    (hbSbe : ∀ v < 40, spLookup be v ≤ 100000 * D_DEN)
    (hFceB : ∀ u < 40, ∀ v < 40, Fce u v ≤ D_DEN)
    (hFceP : ∀ u < 40, fce96[u]! = polyEval B96 40 (Fce u))
    (hct : cur = x % 64) (hw0 : w = wb[cur]!) :
    (if Nat.beq (mergeVPack96 80 rae be 0) 0 then 0
     else w * (x >>> 6) * mergeUDot96 (mergeVPack96 80 rae be 0) 120 0 rac bc fce96 0) =
    wb[cur]! * spLookup (x :: xs) cur *
      ∑ u ∈ Finset.range 40, spLookup rac u * spLookup bc u *
        ∑ v ∈ Finset.range 40, Fce u v * (spLookup rae v * spLookup be v) := by
  have hvp : mergeVPack96 80 rae be 0 =
      polyEval B96 40 (fun j => spLookup rae (39 - j) * spLookup be (39 - j)) := by
    have h1 := mergeVPack96_spec 80 0 rae be 0
      (by
        have l1 := spRowValid_length_le (by omega) hvrae
        have l2 := spRowColsSorted_length_le (by omega) hvsbe
        omega)
      (spRowColsSorted_of_valid hvrae) hvsbe
    rw [h1, zero_add]
    unfold polyEval
    refine Finset.sum_bij (fun v _ => 39 - v) ?_ ?_ ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hv; omega)
    · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
    · intro j hj; have hj' := Finset.mem_range.mp hj
      exact ⟨39 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro v hv; have hv' := Finset.mem_Ico.mp hv
      dsimp only
      rw [show 39 - (39 - v) = v by omega]
  have hm1 : spLookup (x :: xs) cur = x >>> 6 := by
    simp [spLookup, nat_mod_eq, (nat_beq_iff _ _).mpr hct.symm]
  by_cases hvz : mergeVPack96 80 rae be 0 = 0
  · have hbz : Nat.beq (mergeVPack96 80 rae be 0) 0 = true := (nat_beq_iff _ _).mpr hvz
    simp only [hbz, ite_true]
    rw [hvp] at hvz
    have hall0 : ∀ v < 40, spLookup rae v * spLookup be v = 0 := by
      intro v hv
      have hzero := polyEval_eq_zero_imp B96 40 B96_pos
        (fun j => spLookup rae (39 - j) * spLookup be (39 - j)) hvz
        (39 - v) (by omega)
      simpa only [show 39 - (39 - v) = v by omega] using hzero
    symm; apply Nat.mul_eq_zero.mpr; right
    apply Finset.sum_eq_zero; intro u _
    apply Nat.mul_eq_zero.mpr; right
    apply Finset.sum_eq_zero; intro v hv
    rw [hall0 v (Finset.mem_range.mp hv), mul_zero]
  · have hbz : Nat.beq (mergeVPack96 80 rae be 0) 0 = false := by
      cases h : Nat.beq (mergeVPack96 80 rae be 0) 0
      · rfl
      · exact absurd ((nat_beq_iff _ _).mp h) hvz
    simp only [hbz, Bool.false_eq_true, ite_false]
    rw [hm1, hw0]
    apply congrArg (wb[cur]! * (x >>> 6) * ·)
    have hud := mergeUDot96_spec (mergeVPack96 80 rae be 0) Fce
      (fun v => spLookup rae v * spLookup be v) hvp hFceB
      (fun v hv => Nat.mul_le_mul (spLookup_le_D hvrae v) (hbSbe v hv))
      120 0 rac bc fce96 0
      (by
        have l1 := spRowValid_length_le (by omega) hvrac
        have l2 := spRowColsSorted_length_le (by omega) hvsbc
        omega)
      (by omega)
      (spRowColsSorted_of_valid hvrac) hvsbc
      (fun j hj => by simpa using hFceP j (by omega))
    rw [hud, zero_add, Nat.Ico_zero_eq_range]

private lemma k4Inner96_spec (wb : List ℕ)
    (sac sae sbcW sbeW : List (List ℕ)) (fce96 : List ℕ) (Fce : ℕ → ℕ → ℕ)
    (hfce : fce96.length = 40)
    (hvsac : ∀ s < 40, spRowValid 0 (sac[s]!) = true)
    (hvsae : ∀ s < 40, spRowValid 0 (sae[s]!) = true)
    (hvsbc : ∀ t < 40, spRowColsSorted 0 (sbcW[t]!))
    (hvsbe : ∀ t < 40, spRowColsSorted 0 (sbeW[t]!))
    (hbSbe : ∀ t < 40, ∀ v < 40, spLookup (sbeW[t]!) v ≤ 100000 * D_DEN)
    (hFceB : ∀ u < 40, ∀ v < 40, Fce u v ≤ D_DEN)
    (hFceP : ∀ u < 40, fce96[u]! = polyEval B96 40 (Fce u)) :
    ∀ (s : ℕ) (_hs : s < 40),
      ∀ (cur : ℕ) (rab wb' : List ℕ) (rbc rbe : List (List ℕ)) (acc : ℕ),
        cur + wb'.length = 40 → rbc.length = wb'.length → rbe.length = wb'.length →
        spRowValid cur rab = true →
        (∀ j < wb'.length, wb'[j]! = wb[cur + j]!) →
        (∀ j < wb'.length, rbc[j]! = sbcW[cur + j]!) →
        (∀ j < wb'.length, rbe[j]! = sbeW[cur + j]!) →
        k4Inner96 (sac[s]!) (sae[s]!) fce96 cur rab wb' rbc rbe acc =
          acc + ∑ t ∈ Finset.Ico cur 40,
            wb[t]! * spLookup rab t *
              ∑ u ∈ Finset.range 40, spLookup (sac[s]!) u * spLookup (sbcW[t]!) u *
                ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[s]!) v * spLookup (sbeW[t]!) v) := by
    intro s hs cur rab wb'
    induction wb' generalizing cur rab with
    | nil =>
      intro rbc rbe acc hlen _ _ _ _ _ _
      have h40 : cur = 40 := by simp at hlen; omega
      subst h40; cases rab <;> simp [k4Inner96]
    | cons w ws ih =>
      intro rbc rbe acc hlen hrbc hrbe hvr hw' hbc' hbe'
      rcases rbc with _ | ⟨bc, bcs⟩; · simp at hrbc
      rcases rbe with _ | ⟨be, bes⟩; · simp at hrbe
      cases rab with
      | nil =>
        simp only [k4Inner96]
        have hz : ∑ t ∈ Finset.Ico cur 40,
            wb[t]! * spLookup [] t *
              ∑ u ∈ Finset.range 40, spLookup (sac[s]!) u * spLookup (sbcW[t]!) u *
                ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[s]!) v * spLookup (sbeW[t]!) v) = 0 := by
          apply Finset.sum_eq_zero; intro t _; simp [spLookup]
        rw [hz, add_zero]
      | cons x xs =>
        have hcur_lt : cur < 40 := by simp at hlen; omega
        simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq] at hvr
        have hsplit : Finset.Ico cur 40 = {cur} ∪ Finset.Ico (cur + 1) 40 := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hd : Disjoint ({cur} : Finset ℕ) (Finset.Ico (cur + 1) 40) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; omega
        by_cases hct : cur = x % 64
        · have hbeq : Nat.beq cur (x % 64) = true := (nat_beq_iff _ _).mpr hct
          have hbc0 : bc = sbcW[cur]! := by simpa using hbc' 0 (by simp)
          have hbe0 : be = sbeW[cur]! := by simpa using hbe' 0 (by simp)
          have hw0 : w = wb[cur]! := by simpa using hw' 0 (by simp)
          have hcur_term :
              (if Nat.beq (mergeVPack96 80 (sae[s]!) be 0) 0 then 0
               else w * (x >>> 6) * mergeUDot96 (mergeVPack96 80 (sae[s]!) be 0) 120 0 (sac[s]!) bc fce96 0) =
              wb[cur]! * spLookup (x :: xs) cur *
                ∑ u ∈ Finset.range 40, spLookup (sac[s]!) u * spLookup (sbcW[cur]!) u *
                  ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[s]!) v * spLookup (sbeW[cur]!) v) := by
            rw [← hbc0, ← hbe0]
            exact k4Inner96_cur_term wb (sac[s]!) (sae[s]!) bc be fce96 Fce cur x w xs hfce
              (hvsac s hs) (hvsae s hs) (hbc0 ▸ hvsbc cur hcur_lt) (hbe0 ▸ hvsbe cur hcur_lt)
              (hbe0 ▸ hbSbe cur hcur_lt) hFceB hFceP hct hw0
          have hstep : k4Inner96 (sac[s]!) (sae[s]!) fce96 cur (x :: xs) (w :: ws) (bc :: bcs) (be :: bes) acc =
              k4Inner96 (sac[s]!) (sae[s]!) fce96 (cur + 1) xs ws bcs bes
                (acc + if Nat.beq (mergeVPack96 80 (sae[s]!) be 0) 0 then 0
                       else w * (x >>> 6) * mergeUDot96 (mergeVPack96 80 (sae[s]!) be 0) 120 0 (sac[s]!) bc fce96 0) := by
            rw [k4Inner96_cons]
            simp only [nat_mod_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, hbeq, ite_true, forceNat_eq]
            split_ifs
            · rw [Nat.add_zero]; rfl
            · rfl
          rw [hstep, ih (cur + 1) xs bcs bes _ (by simp at hlen; omega) (by simpa using hrbc) (by simpa using hrbe)
              (by rw [← hct] at hvr; exact hvr.2)
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hw' (j + 1) (by simp; omega))
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbc' (j + 1) (by simp; omega))
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbe' (j + 1) (by simp; omega))]
          rw [hcur_term, hsplit, Finset.sum_union hd, Finset.sum_singleton]
          have htail : ∑ t ∈ Finset.Ico (cur + 1) 40,
                wb[t]! * spLookup (x :: xs) t *
                  ∑ u ∈ Finset.range 40, spLookup (sac[s]!) u * spLookup (sbcW[t]!) u *
                    ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[s]!) v * spLookup (sbeW[t]!) v) =
              ∑ t ∈ Finset.Ico (cur + 1) 40,
                wb[t]! * spLookup xs t *
                  ∑ u ∈ Finset.range 40, spLookup (sac[s]!) u * spLookup (sbcW[t]!) u *
                    ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[s]!) v * spLookup (sbeW[t]!) v) := by
            apply Finset.sum_congr rfl; intro t ht
            have ht' := Finset.mem_Ico.mp ht
            have hne : Nat.beq (x % 64) t = false := by
              cases h : Nat.beq (x % 64) t
              · rfl
              · have := (nat_beq_iff _ _).mp h; omega
            simp [spLookup, nat_mod_eq, hne]
          rw [htail]; ring
        · have hbeq : Nat.beq cur (x % 64) = false := by
            cases h : Nat.beq cur (x % 64)
            · rfl
            · exact absurd ((nat_beq_iff _ _).mp h) hct
          have hv_next : spRowValid (cur + 1) (x :: xs) = true := by
            simp only [spRowValid, Bool.and_eq_true, nat_ble_iff, nat_add_eq, nat_mod_eq, nat_shr_eq]
            exact ⟨⟨⟨⟨by omega, hvr.1.1.1.2⟩, hvr.1.1.2⟩, hvr.1.2⟩, hvr.2⟩
          have hstep : k4Inner96 (sac[s]!) (sae[s]!) fce96 cur (x :: xs) (w :: ws) (bc :: bcs) (be :: bes) acc =
              k4Inner96 (sac[s]!) (sae[s]!) fce96 (cur + 1) (x :: xs) ws bcs bes acc := by
            rw [k4Inner96_cons]
            simp [nat_mod_eq, hbeq]
          rw [hstep, ih (cur + 1) (x :: xs) bcs bes acc (by simp at hlen; omega)
              (by simpa using hrbc) (by simpa using hrbe) hv_next
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hw' (j + 1) (by simp; omega))
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbc' (j + 1) (by simp; omega))
              (fun j hj => by simpa [show cur + (j + 1) = cur + 1 + j by omega] using hbe' (j + 1) (by simp; omega))]
          rw [hsplit, Finset.sum_union hd, Finset.sum_singleton,
              spLookup_eq_zero_of_lt hv_next (Nat.lt_succ_self cur), mul_zero, zero_mul, zero_add]
private lemma k4Outer96_cons (wb : List ℕ) (sbcW sbeW : List (List ℕ)) (fce96 : List ℕ)
    (w : ℕ) (ws : List ℕ) (ab : List ℕ) (abs : List (List ℕ))
    (ac : List ℕ) (acs : List (List ℕ)) (ae : List ℕ) (aes : List (List ℕ)) (acc : ℕ) :
    k4Outer96 wb sbcW sbeW fce96 (w :: ws) (ab :: abs) (ac :: acs) (ae :: aes) acc =
      k4Outer96 wb sbcW sbeW fce96 ws abs acs aes
        (Nat.add acc (Nat.mul w (k4Inner96 ac ae fce96 0 ab wb sbcW sbeW 0))) := rfl

theorem evalMacroK4Pre_spec (wa wb : List ℕ)
    (sab sac sae sbcW sbeW : List (List ℕ)) (fce96 : List ℕ)
    (Fce : ℕ → ℕ → ℕ)
    (hwa : wa.length = 40) (hwb : wb.length = 40)
    (hsab : sab.length = 40) (hsac : sac.length = 40) (hsae : sae.length = 40)
    (hsbc : sbcW.length = 40) (hsbe : sbeW.length = 40) (hfce : fce96.length = 40)
    (hvsab : ∀ s < 40, spRowValid 0 (sab[s]!) = true)
    (hvsac : ∀ s < 40, spRowValid 0 (sac[s]!) = true)
    (hvsae : ∀ s < 40, spRowValid 0 (sae[s]!) = true)
    (hvsbc : ∀ t < 40, spRowColsSorted 0 (sbcW[t]!))
    (hvsbe : ∀ t < 40, spRowColsSorted 0 (sbeW[t]!))
    (hbSbe : ∀ t < 40, ∀ v < 40, spLookup (sbeW[t]!) v ≤ 100000 * D_DEN)
    (hFceB : ∀ u < 40, ∀ v < 40, Fce u v ≤ D_DEN)
    (hFceP : ∀ u < 40, fce96[u]! = polyEval B96 40 (Fce u)) :
    evalMacroK4Pre wa wb sab sac sae sbcW sbeW fce96 =
      ∑ s ∈ Finset.range 40, ∑ t ∈ Finset.range 40, ∑ u ∈ Finset.range 40, ∑ v ∈ Finset.range 40,
        wa[s]! * wb[t]! * spLookup (sab[s]!) t *
          spLookup (sac[s]!) u * spLookup (sae[s]!) v *
          spLookup (sbcW[t]!) u * spLookup (sbeW[t]!) v * Fce u v := by
  have houter : ∀ (m off : ℕ) (was : List ℕ) (rabs racs raes : List (List ℕ)) (acc : ℕ),
      off + m = 40 → was.length = m → rabs.length = m → racs.length = m → raes.length = m →
      (∀ j < m, was[j]! = wa[off + j]!) →
      (∀ j < m, rabs[j]! = sab[off + j]!) →
      (∀ j < m, racs[j]! = sac[off + j]!) →
      (∀ j < m, raes[j]! = sae[off + j]!) →
      k4Outer96 wb sbcW sbeW fce96 was rabs racs raes acc =
        acc + ∑ j ∈ Finset.range m,
          wa[off + j]! * ∑ t ∈ Finset.range 40,
            wb[t]! * spLookup (sab[off + j]!) t *
              ∑ u ∈ Finset.range 40, spLookup (sac[off + j]!) u * spLookup (sbcW[t]!) u *
                ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[off + j]!) v * spLookup (sbeW[t]!) v) := by
    intro m; induction m with
    | zero =>
      intro off was rabs racs raes acc _ hw h1 h2 h3 _ _ _ _
      rcases was with _ | _
      · rcases rabs with _ | _
        · rcases racs with _ | _
          · rcases raes with _ | _
            · simp [k4Outer96]
            · simp at h3
          · simp at h2
        · simp at h1
      · simp at hw
    | succ m ih =>
      intro off was rabs racs raes acc hom hw h1 h2 h3 hwa' hab' hac' hae'
      rcases was with _ | ⟨w, ws⟩; · simp at hw
      rcases rabs with _ | ⟨ab, abs⟩; · simp at h1
      rcases racs with _ | ⟨ac, acs⟩; · simp at h2
      rcases raes with _ | ⟨ae, aes⟩; · simp at h3
      have hw0 : w = wa[off]! := by simpa using hwa' 0 (by omega)
      have hab0 : ab = sab[off]! := by simpa using hab' 0 (by omega)
      have hac0 : ac = sac[off]! := by simpa using hac' 0 (by omega)
      have hae0 : ae = sae[off]! := by simpa using hae' 0 (by omega)
      have hi := k4Inner96_spec wb sac sae sbcW sbeW fce96 Fce hfce hvsac hvsae hvsbc hvsbe hbSbe hFceB hFceP
        off (by omega) 0 (sab[off]!) wb sbcW sbeW 0 (by omega) (by omega) (by omega)
        (hvsab off (by omega)) (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)
      simp only [zero_add, Nat.Ico_zero_eq_range] at hi
      rw [k4Outer96_cons]
      simp only [nat_add_eq, nat_mul_eq, hw0, hac0, hae0, hab0, hi]
      rw [ih (off + 1) ws abs acs aes _ (by omega) (by simpa using hw)
          (by simpa using h1) (by simpa using h2) (by simpa using h3)
          (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hwa' (j + 1) (by omega))
          (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hab' (j + 1) (by omega))
          (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hac' (j + 1) (by omega))
          (fun j hj => by simpa [show off + (j + 1) = off + 1 + j by omega] using hae' (j + 1) (by omega))]
      conv_rhs => rw [Finset.sum_range_succ']
      have hcong : ∑ j ∈ Finset.range m,
            wa[off + (j + 1)]! * ∑ t ∈ Finset.range 40,
              wb[t]! * spLookup (sab[off + (j + 1)]!) t *
                ∑ u ∈ Finset.range 40, spLookup (sac[off + (j + 1)]!) u * spLookup (sbcW[t]!) u *
                  ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[off + (j + 1)]!) v * spLookup (sbeW[t]!) v) =
          ∑ j ∈ Finset.range m,
            wa[off + 1 + j]! * ∑ t ∈ Finset.range 40,
              wb[t]! * spLookup (sab[off + 1 + j]!) t *
                ∑ u ∈ Finset.range 40, spLookup (sac[off + 1 + j]!) u * spLookup (sbcW[t]!) u *
                  ∑ v ∈ Finset.range 40, Fce u v * (spLookup (sae[off + 1 + j]!) v * spLookup (sbeW[t]!) v) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show off + (j + 1) = off + 1 + j by omega]
      rw [hcong]; simp only [Nat.add_zero]; ring
  have hfin := houter 40 0 wa sab sac sae 0 rfl hwa hsab hsac hsae
    (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by simp)
  simp only [evalMacroK4Pre, forceListHead_eq, zero_add] at hfin ⊢
  rw [hfin]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
  rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
  rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
  ring

end RamseyK4Certs
