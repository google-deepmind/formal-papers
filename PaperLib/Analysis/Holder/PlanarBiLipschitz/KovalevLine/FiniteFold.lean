/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.Wirtinger

/-!
# Finite anti-periodization and strip energy

A finite folding argument gives the sharp Poincaré estimate and the squared-integral bound.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set MeasureTheory
open scoped BigOperators Interval

namespace PaperLib.EuclideanSpace.KovalevLine

private lemma sq_finsetSum_of_mul_eq_zero {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i * v j = 0) :
    (∑ i ∈ s, v i) ^ 2 = ∑ i ∈ s, v i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcross : v a * ∑ i ∈ s, v i = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i hi
      exact h a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun e ↦ ha (e.symm ▸ hi))
    have hsub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i * v j = 0 :=
      fun i hi j hj hij ↦ h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih hsub]
    nlinarith

private def alternatingFold (T a : ℝ) (N : ℕ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * v (x + a + (k : ℝ) * T)

private lemma alternatingFold_step (T a : ℝ) (v : ℝ → ℝ) (x : ℝ) (N : ℕ) :
    alternatingFold T a N v (x + T) + alternatingFold T a N v x =
      v (x + a) - (-1 : ℝ) ^ N * v (x + a + (N : ℝ) * T) := by
  induction N with
  | zero => simp [alternatingFold]
  | succ N ih =>
    simp only [alternatingFold, Finset.sum_range_succ, Nat.cast_succ, pow_succ] at ⊢
    have harg : x + T + a + (N : ℝ) * T = x + a + ((N : ℝ) + 1) * T := by ring
    rw [harg]
    simp only [alternatingFold] at ih
    linear_combination ih

private lemma alternatingFold_neg_translate {T a : ℝ} {N : ℕ} {v : ℝ → ℝ}
    (hstart : ∀ x ∈ Icc 0 T, v (x + a) = 0)
    (hend : ∀ x ∈ Icc 0 T, v (x + a + (N : ℝ) * T) = 0) :
    ∀ x ∈ Icc 0 T, alternatingFold T a N v (x + T) = -alternatingFold T a N v x := by
  intro x hx
  have h := alternatingFold_step T a v x N
  rw [hstart x hx, hend x hx, mul_zero, sub_self] at h
  linarith

private lemma alternatingFold_sq {T a : ℝ} {N : ℕ} {v : ℝ → ℝ} {x : ℝ}
    (h : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
        v (x + a + (i : ℝ) * T) * v (x + a + (j : ℝ) * T) = 0) :
    alternatingFold T a N v x ^ 2 =
      ∑ k ∈ Finset.range N, v (x + a + (k : ℝ) * T) ^ 2 := by
  unfold alternatingFold
  rw [sq_finsetSum_of_mul_eq_zero _ _ (fun i hi j hj hij ↦ ?_)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow]
    have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      calc
        ((-1 : ℝ) ^ k) ^ 2 = ((-1 : ℝ) ^ 2) ^ k := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
        _ = 1 := by norm_num
    rw [h1, one_mul]
  · calc
      ((-1 : ℝ) ^ i * v (x + a + (i : ℝ) * T)) *
          ((-1 : ℝ) ^ j * v (x + a + (j : ℝ) * T)) =
        ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j) *
          (v (x + a + (i : ℝ) * T) * v (x + a + (j : ℝ) * T)) := by ring
      _ = 0 := by rw [h i hi j hj hij, mul_zero]

private lemma continuous_alternatingFold {T a : ℝ} {N : ℕ} {v : ℝ → ℝ}
    (hv : Continuous v) : Continuous (alternatingFold T a N v) := by
  unfold alternatingFold
  fun_prop

private lemma alternatingFold_hasDerivAt {T a : ℝ} {N : ℕ} {v g : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (g x) x) (x : ℝ) :
    HasDerivAt (alternatingFold T a N v) (alternatingFold T a N g x) x := by
  unfold alternatingFold
  apply HasDerivAt.fun_sum
  intro k _
  have hinner : HasDerivAt (fun t : ℝ ↦ t + a + (k : ℝ) * T) 1 x :=
    ((hasDerivAt_id x).add_const a).add_const ((k : ℝ) * T)
  simpa only [Function.comp_apply, mul_one] using
    ((hv (x + a + (k : ℝ) * T)).comp x hinner).const_mul ((-1 : ℝ) ^ k)

private lemma integral_sq_alternatingFold {T a : ℝ} {N : ℕ} {v : ℝ → ℝ}
    (hT : 0 < T) (hv : Continuous v)
    (hdisj : ∀ x ∈ Icc 0 T, ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
      v (x + a + (i : ℝ) * T) * v (x + a + (j : ℝ) * T) = 0) :
    (∫ x in 0..T, alternatingFold T a N v x ^ 2) =
      ∫ x in a..a + (N : ℝ) * T, v x ^ 2 := by
  have hEq : EqOn (fun x ↦ alternatingFold T a N v x ^ 2)
      (fun x ↦ ∑ k ∈ Finset.range N, v (x + a + (k : ℝ) * T) ^ 2) (uIcc 0 T) := by
    intro x hx
    exact alternatingFold_sq (hdisj x (by simpa only [uIcc_of_le hT.le] using hx))
  rw [intervalIntegral.integral_congr hEq]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
    (f := fun (k : ℕ) (x : ℝ) ↦ v (x + a + (k : ℝ) * T) ^ 2) (fun k _ ↦
    (show Continuous (fun x : ℝ ↦ v (x + a + (k : ℝ) * T) ^ 2) by fun_prop).intervalIntegrable _ _)]
  let endpoints : ℕ → ℝ := fun k ↦ a + (k : ℝ) * T
  have heq : ∀ k : ℕ,
      (∫ x in 0..T, v (x + a + (k : ℝ) * T) ^ 2) =
        ∫ x in endpoints k..endpoints (k + 1), v x ^ 2 := by
    intro k
    calc
      (∫ x in 0..T, v (x + a + (k : ℝ) * T) ^ 2) =
          ∫ x in 0..T, (fun x : ℝ ↦ v x ^ 2) (x + (a + (k : ℝ) * T)) := by
            simp only [add_assoc]
      _ = ∫ x in 0 + (a + (k : ℝ) * T)..T + (a + (k : ℝ) * T), v x ^ 2 :=
        intervalIntegral.integral_comp_add_right (a := 0) (b := T)
          (fun x : ℝ ↦ v x ^ 2) (a + (k : ℝ) * T)
      _ = ∫ x in endpoints k..endpoints (k + 1), v x ^ 2 := by
        have hEndpoint : T + (a + (k : ℝ) * T) = a + ((k + 1 : ℕ) : ℝ) * T := by
          push_cast
          ring
        simp only [endpoints, zero_add, hEndpoint]
  simp_rw [heq]
  have hvSq : Continuous (fun x : ℝ ↦ v x ^ 2) := by fun_prop
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (a := endpoints) (n := N) (f := fun x : ℝ ↦ v x ^ 2)
    (fun k _ ↦ hvSq.intervalIntegrable _ _)]
  simp [endpoints]

private lemma integral_double_of_antitranslate {T : ℝ} {F : ℝ → ℝ} (hT : 0 < T)
    (hF : Continuous F) (hanti : ∀ x ∈ Icc 0 T, F (x + T) = -F x) :
    (∫ x in 0..2 * T, F x) = 0 ∧
      (∫ x in 0..2 * T, F x ^ 2) = 2 * ∫ x in 0..T, F x ^ 2 ∧
      F 0 = F (2 * T) := by
  have hshift : (∫ x in T..2 * T, F x) = ∫ x in 0..T, F (x + T) := by
    simpa only [zero_add, two_mul] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := T) F T).symm
  have hneg : (∫ x in 0..T, F (x + T)) = ∫ x in 0..T, -F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hanti x (by simpa only [uIcc_of_le hT.le] using hx)
  have hshiftSq : (∫ x in T..2 * T, F x ^ 2) = ∫ x in 0..T, F (x + T) ^ 2 := by
    simpa only [zero_add, two_mul] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := T)
        (fun x : ℝ ↦ F x ^ 2) T).symm
  have heqSq : (∫ x in 0..T, F (x + T) ^ 2) = ∫ x in 0..T, F x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change F (x + T) ^ 2 = F x ^ 2
    rw [hanti x (by simpa only [uIcc_of_le hT.le] using hx), neg_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 T) (hF.intervalIntegrable T (2 * T)), hshift, hneg,
      intervalIntegral.integral_neg, add_neg_cancel]
  · have hFs : Continuous (fun x : ℝ ↦ F x ^ 2) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hFs.intervalIntegrable 0 T) (hFs.intervalIntegrable T (2 * T)),
      hshiftSq, heqSq, two_mul]
  · have h0 := hanti 0 ⟨le_rfl, hT.le⟩
    have h1 := hanti T ⟨hT.le, le_rfl⟩
    rw [zero_add] at h0
    rw [two_mul, h1, h0, neg_neg]

/-- Finite-cylinder energy comparison with the sharp factor four, directly from the
periodic Wirtinger inequality on a smooth doubled loop. The genuine log-strip
application supplies endpoint vanishing and translate-disjointness by support. -/
theorem finite_fold_poincare {a : ℝ} {N : ℕ} {v g : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (g x) x) (hg : Continuous g)
    (hstart : ∀ x ∈ Icc 0 (2 * Real.pi), v (x + a) = 0)
    (hend : ∀ x ∈ Icc 0 (2 * Real.pi), v (x + a + (N : ℝ) * (2 * Real.pi)) = 0)
    (hgstart : ∀ x ∈ Icc 0 (2 * Real.pi), g (x + a) = 0)
    (hgend : ∀ x ∈ Icc 0 (2 * Real.pi), g (x + a + (N : ℝ) * (2 * Real.pi)) = 0)
    (hdisj : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ i ∈ Finset.range N,
      ∀ j ∈ Finset.range N, i ≠ j →
      v (x + a + (i : ℝ) * (2 * Real.pi)) * v (x + a + (j : ℝ) * (2 * Real.pi)) = 0)
    (hgdisj : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ i ∈ Finset.range N,
      ∀ j ∈ Finset.range N, i ≠ j →
      g (x + a + (i : ℝ) * (2 * Real.pi)) * g (x + a + (j : ℝ) * (2 * Real.pi)) = 0) :
    (∫ x in a..a + (N : ℝ) * (2 * Real.pi), v x ^ 2) ≤
      4 * ∫ x in a..a + (N : ℝ) * (2 * Real.pi), g x ^ 2 := by
  let T := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let P := alternatingFold T a N v
  let Q := alternatingFold T a N g
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x ↦ (hv x).continuousAt
  have hPc : Continuous P := continuous_alternatingFold hvc
  have hQc : Continuous Q := continuous_alternatingFold hg
  have hPanti : ∀ x ∈ Icc 0 T, P (x + T) = -P x :=
    alternatingFold_neg_translate hstart hend
  have hQanti : ∀ x ∈ Icc 0 T, Q (x + T) = -Q x :=
    alternatingFold_neg_translate hgstart hgend
  obtain ⟨hm, hPsq, hPperiod⟩ := integral_double_of_antitranslate hT hPc hPanti
  obtain ⟨_, hQsq, _⟩ := integral_double_of_antitranslate hT hQc hQanti
  have hPder : ∀ x, HasDerivAt P (Q x) x := alternatingFold_hasDerivAt hv
  have hW := TauCeti.integral_norm_sq_le_of_integral_eq_zero
    (a := 0) (b := 2 * T) (by positivity) hPder hQc hPperiod hm
  simp only [Real.norm_eq_abs, sq_abs, sub_zero] at hW
  have hconst : ((2 * T) / (2 * Real.pi)) ^ 2 = 4 := by
    dsimp [T]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hconst, hPsq, hQsq,
    integral_sq_alternatingFold hT hvc hdisj,
    integral_sq_alternatingFold hT hg hgdisj] at hW
  linarith

private lemma sq_sum_le_of_pairwise_mul_eq_zero {ι : Type*} {s : Finset ι}
    {v : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i ∈ s, |v i| ≤ M)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i * v j = 0) :
    (∑ i ∈ s, v i ^ 2) ≤ M ^ 2 := by
  classical
  by_cases hne : ∃ i ∈ s, v i ≠ 0
  · obtain ⟨i, hi, hi0⟩ := hne
    rw [Finset.sum_eq_single i]
    · have h := hv i hi
      calc
        v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ M ^ 2 := by nlinarith [abs_nonneg (v i)]
    · intro j hj hji
      have hzero := (mul_eq_zero.mp (hdisj i hi j hj hji.symm)).resolve_left hi0
      simp [hzero]
    · exact fun hni ↦ False.elim (hni hi)
  · push Not at hne
    rw [Finset.sum_eq_zero (fun i hi ↦ by simp [hne i hi])]
    exact sq_nonneg M

/-- Quantitative area control from one-to-one folding, independent of endpoint
vanishing. This is applied to both the weighted squared norm and cutoff error. -/
theorem finite_fold_bounded_integral {T a M : ℝ} {N : ℕ} {v : ℝ → ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hv : Continuous v)
    (hbound : ∀ t, |v t| ≤ M)
    (hdisj : ∀ x ∈ Icc 0 T, ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
      v (x + a + (i : ℝ) * T) * v (x + a + (j : ℝ) * T) = 0) :
    (∫ t in a..a + (N : ℝ) * T, v t ^ 2) ≤ T * M ^ 2 := by
  rw [← integral_sq_alternatingFold hT hv hdisj]
  calc
    (∫ x in 0..T, alternatingFold T a N v x ^ 2) ≤ ∫ _ in 0..T, M ^ 2 := by
      apply intervalIntegral.integral_mono_on hT.le
        ((continuous_alternatingFold hv).pow 2 |>.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x hx
      change alternatingFold T a N v x ^ 2 ≤ M ^ 2
      rw [alternatingFold_sq (hdisj x hx)]
      exact sq_sum_le_of_pairwise_mul_eq_zero hM (fun i _ ↦ hbound _) (hdisj x hx)
    _ = T * M ^ 2 := by simp [intervalIntegral.integral_const, smul_eq_mul]

end PaperLib.EuclideanSpace.KovalevLine
