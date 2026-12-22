/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit
import PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Kowalski–Słodkowski Theorem and Its Spherical Variant

This module proves the classical Kowalski–Słodkowski theorem characterizing multiplicative linear
functionals on complete unital normed complex algebras without linearity or continuity assumptions
(and without assuming `‖(1 : A)‖ = 1`), its single-condition additive spectral variant, its
spherical (unit-circle-rotated) variant for complex-homogeneous maps, and concrete sharpness
counterexamples on `ℂ` and `ℂ × ℂ`.

## Main declarations

* `NormedSpace.map_one_and_linear_and_mul_of_sub_mem_spectrum`
* `NormedSpace.exists_algHom_of_map_zero_of_sub_mem_spectrum`
* `NormedSpace.exists_algHom_iff_map_zero_and_sub_mem_spectrum`
* `NormedSpace.exists_algHom_of_add_mem_spectrum`
* `NormedSpace.exists_algHom_iff_add_mem_spectrum`
* `NormedSpace.exists_circle_algHom_of_map_smul_of_sub_mem_circleSpectrum`
* `NormedSpace.exists_circle_algHom_iff_map_smul_and_sub_mem_circleSpectrum`
* `NormedSpace.add_one_sub_mem_spectrum_and_not_exists_algHom`
* `NormedSpace.exists_rotated_character_not_algHom_prod_complex`
* `NormedSpace.star_mem_circleSpectrum_and_not_exists_circle_algHom`

## References

* Rudi Brits, Muhammad Hassen, Cheick Toure, *The Multiplicative Kowalski-Slodkowski Theorem for
  Hermitian Algebras*, arXiv:2509.03663 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Convolution ContDiff NNReal

namespace NormedSpace

section AlgebraicSpectralHelpers

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma nontrivial_of_mem_spectrum {z : ℂ} {a : A} (hz : z ∈ spectrum ℂ a) :
    Nontrivial A := by
  rw [spectrum.mem_iff] at hz
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hz (Subsingleton.elim (algebraMap ℂ A z - a) 1 ▸ isUnit_one)

private lemma mem_spectrum_algebraMap_iff [Nontrivial A] (c z : ℂ) :
    z ∈ spectrum ℂ (algebraMap ℂ A c) ↔ z = c := by
  rw [spectrum.mem_iff, ← map_sub]
  refine ⟨fun h ↦ by_contra fun hne ↦
    h ((IsUnit.mk0 (z - c) (sub_ne_zero.mpr hne)).map (algebraMap ℂ A)), ?_⟩
  rintro rfl; rw [sub_self, map_zero]; exact not_isUnit_zero

private lemma mem_spectrum_smul_iff {c : ℂ} (hc : c ≠ 0) (b : A) (w : ℂ) :
    w ∈ spectrum ℂ (c • b) ↔ c⁻¹ * w ∈ spectrum ℂ b := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have hu : IsUnit (algebraMap ℂ A c) := (IsUnit.mk0 c hc).map (algebraMap ℂ A)
  have hu_inv : IsUnit (algebraMap ℂ A c⁻¹) :=
    (IsUnit.mk0 c⁻¹ (inv_ne_zero hc)).map (algebraMap ℂ A)
  have heq : algebraMap ℂ A w - c • b = algebraMap ℂ A c * (algebraMap ℂ A (c⁻¹ * w) - b) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ hc, ← Algebra.smul_def]
  rw [heq]
  refine not_congr ⟨fun h ↦ ?_, hu.mul⟩
  have h1 := hu_inv.mul h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1

private lemma neg_one_notMem_spectrum_of_isUnit_one_add {b : A} (hu : IsUnit (1 + b)) :
    (-1 : ℂ) ∉ spectrum ℂ b := by
  rw [spectrum.mem_iff, map_neg, map_one]
  have heq : -(1 : A) - b = -(1 + b) := by abel
  rw [heq, IsUnit.neg_iff, not_not]; exact hu

end AlgebraicSpectralHelpers

section NormedSpectralHelpers

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma lipschitzWith_slice_of_isAdditiveSpectral {φ : A → ℂ}
    (hF : NormedAlgebra.IsAdditiveSpectral φ) (a₀ x : A) :
    LipschitzWith ‖x‖₊ (fun z₀ : ℂ ↦ φ (a₀ + z₀ • x)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := hF.norm_sub_le (a₀ + z₁ • x) (a₀ + z₂ • x)
  rw [add_sub_add_left_eq_sub, ← sub_smul] at h1
  exact h1.trans ((norm_smul_le (z₁ - z₂) x).trans (by rw [mul_comm]; rfl))

private lemma norm_exp_sub_sum_range_le {B : ℝ} {z : A} (hz : ‖z‖ ≤ B) {M : ℕ} (hM : 1 ≤ M) :
    ‖exp z - ∑ i ∈ Finset.range M, ((i.factorial : ℂ)⁻¹) • z ^ i‖ ≤
      ∑' k : ℕ, B ^ (k + M) / ((k + M).factorial : ℝ) := by
  let f : ℕ → ℝ := fun m ↦ B ^ m / (m.factorial : ℝ)
  have hfM : Summable (fun k : ℕ ↦ f (k + M)) :=
    (Real.summable_pow_div_factorial B).comp_injective (add_left_injective M)
  have hle : ∀ k : ℕ, ‖(((k + M).factorial : ℂ)⁻¹) • z ^ (k + M)‖ ≤ f (k + M) := fun k ↦ calc
    ‖(((k + M).factorial : ℂ)⁻¹) • z ^ (k + M)‖
      ≤ ‖(((k + M).factorial : ℂ)⁻¹)‖ * ‖z ^ (k + M)‖ := norm_smul_le _ _
    _ ≤ ((k + M).factorial : ℝ)⁻¹ * ‖z‖ ^ (k + M) := by
      rw [norm_inv, Complex.norm_natCast]; gcongr; exact norm_pow_le' z (by omega)
    _ ≤ ((k + M).factorial : ℝ)⁻¹ * B ^ (k + M) := by gcongr
    _ = f (k + M) := by dsimp [f]; ring
  have hz0 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • z ^ n)
      ((exp z - ∑ i ∈ Finset.range M, ((i.factorial : ℂ)⁻¹) • z ^ i) +
        ∑ i ∈ Finset.range M, ((i.factorial : ℂ)⁻¹) • z ^ i) := by
    simpa using exp_series_hasSum_exp' (𝕂 := ℂ) z
  have hzM := (hasSum_nat_add_iff M).mpr hz0
  have hzM_norm : Summable (fun k ↦ ‖(((k + M).factorial : ℂ)⁻¹) • z ^ (k + M)‖) :=
    hfM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [← hzM.tsum_eq]
  exact (norm_tsum_le_tsum_norm hzM_norm).trans (hzM_norm.tsum_le_tsum hle hfM)

private lemma exists_nat_forall_closedBall_isUnit_truncExp (x : A) (R : ℝ) (hR : 0 < R) :
    ∃ N : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      IsUnit ((1 : A) + ζ • x +
        ∑ k : Fin N, ((((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2)) •
          x ^ ((k : ℕ) + 2)) := by
  let B : ℝ := R * ‖x‖
  let f : ℕ → ℝ := fun m ↦ B ^ m / (m.factorial : ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial B
  have hf_nonneg : ∀ m, 0 ≤ f m := fun m ↦ by dsimp [f, B]; positivity
  let C : ℝ := ‖(1 : A)‖ + (∑' m, f m) + 1
  have hC_pos : 0 < C := by
    have htsum : 0 ≤ ∑' m, f m := tsum_nonneg hf_nonneg
    dsimp [C]; linarith [norm_nonneg (1 : A)]
  have htail_tendsto : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, f (k + (N + 2))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ∑' m, f m)).sub hf.hasSum.tendsto_sum_nat
    rw [sub_self] at h1
    have h2 : (fun M : ℕ ↦ ∑' k : ℕ, f (k + M)) =
        fun M : ℕ ↦ (∑' m, f m) - ∑ m ∈ Finset.range M, f m :=
      funext fun M ↦ by linarith [hf.sum_add_tsum_nat_add M]
    exact (h2 ▸ h1).comp (tendsto_add_atTop_nat 2)
  obtain ⟨N, hN⟩ := (htail_tendsto.eventually (gt_mem_nhds (inv_pos.mpr hC_pos))).exists
  refine ⟨N, fun ζ hζ ↦ ?_⟩
  have hζ_norm : ‖ζ‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hζ
  let y : A := ζ • x
  have hy_norm : ‖y‖ ≤ B := (norm_smul_le ζ x).trans (by dsimp [B]; gcongr)
  let S : A := ∑ m ∈ Finset.range (N + 2), ((m.factorial : ℂ)⁻¹) • y ^ m
  have hS_eq : S = (1 : A) + ζ • x +
      ∑ k : Fin N, ((((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2)) •
        x ^ ((k : ℕ) + 2) := by
    dsimp [S, y]
    rw [add_comm N 2, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, pow_one]
    congr 1; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 (k : ℕ), smul_pow, smul_smul]
  rw [← hS_eq]
  have hrad : ∀ z : A, z ∈ Metric.eball (0 : A) (expSeries ℂ A).radius := fun z ↦ by
    rw [expSeries_radius_eq_top ℂ A]; exact edist_lt_top z 0
  have hexp_neg_le : ‖exp (-y)‖ ≤ ‖(1 : A)‖ + ∑' m, f m := by
    have hsub1 : ‖exp (-y) - 1‖ ≤ ∑' k : ℕ, f (k + 1) := by
      simpa using norm_exp_sub_sum_range_le ((norm_neg y).trans_le hy_norm) (le_refl 1)
    have hsplit := hf.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    calc
      ‖exp (-y)‖ = ‖(1 : A) + (exp (-y) - 1)‖ := by abel_nf
      _ ≤ ‖(1 : A)‖ + ‖exp (-y) - 1‖ := norm_add_le _ _
      _ ≤ ‖(1 : A)‖ + ∑' m, f m := by linarith [hf_nonneg 0]
  have hdiff_le : ‖exp y - S‖ ≤ ∑' k : ℕ, f (k + (N + 2)) :=
    norm_exp_sub_sum_range_le hy_norm (by omega)
  have hrem_lt_one : ‖exp (-y) * (exp y - S)‖ < 1 := by
    have hC1 : ‖(1 : A)‖ + ∑' m, f m = C - 1 := by dsimp [C]; ring
    have hnonneg : 0 ≤ C - 1 := hC1 ▸ add_nonneg (norm_nonneg _) (tsum_nonneg hf_nonneg)
    calc
      ‖exp (-y) * (exp y - S)‖ ≤ ‖exp (-y)‖ * ‖exp y - S‖ := norm_mul_le _ _
      _ ≤ (C - 1) * ∑' k : ℕ, f (k + (N + 2)) := by rw [← hC1]; gcongr
      _ ≤ (C - 1) * C⁻¹ := mul_le_mul_of_nonneg_left hN.le hnonneg
      _ < C * C⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ hC_pos.ne'
  have hexp_mul : exp (-y) * exp y = 1 := by
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl y).neg_left (hrad (-y)) (hrad y),
      neg_add_cancel, exp_zero]
  have hu_prod : IsUnit (exp (-y) * S) := by
    have heq : exp (-y) * S = 1 - exp (-y) * (exp y - S) := by
      rw [mul_sub, hexp_mul, sub_sub_cancel]
    exact heq ▸ (Units.oneSub _ hrem_lt_one).isUnit
  have hS_recover : exp y * (exp (-y) * S) = S := by
    rw [← mul_assoc, ← exp_add_of_commute_of_mem_ball (Commute.refl y).neg_right (hrad y)
      (hrad (-y)), add_neg_cancel, exp_zero, one_mul]
  exact hS_recover ▸ (isUnit_exp_of_mem_ball (hrad y)).mul hu_prod

end NormedSpectralHelpers

section ComplexAnalyticHelpers

private noncomputable def wirtingerLinearMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] (M : E →ₗ[ℝ] ℂ) : E →ₗ[ℂ] ℂ where
  toFun v := (2⁻¹ : ℂ) * (M v - Complex.I * M (Complex.I • v))
  map_add' v₁ v₂ := by simp only [smul_add, map_add]; ring
  map_smul' c v := by
    have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
      rw [← algebraMap_smul ℂ c.re v, ← algebraMap_smul ℂ c.im (Complex.I • v),
        ← mul_smul, ← add_smul]
      exact congrArg (· • v) (Complex.re_add_im c).symm
    have hre : ∀ (r : ℝ) (w : E),
        (2⁻¹ : ℂ) * (M (r • w) - Complex.I * M (Complex.I • (r • w))) =
          (r : ℂ) * ((2⁻¹ : ℂ) * (M w - Complex.I * M (Complex.I • w))) := fun r w ↦ by
      have hcomm : Complex.I • (r • w) = r • (Complex.I • w) := by
        rw [← algebraMap_smul ℂ r w, ← algebraMap_smul ℂ r (Complex.I • w), smul_comm]
      rw [hcomm, M.map_smul, M.map_smul, Complex.real_smul, Complex.real_smul]; ring
    have hI : (2⁻¹ : ℂ) * (M (Complex.I • v) - Complex.I * M (Complex.I • (Complex.I • v))) =
        Complex.I * ((2⁻¹ : ℂ) * (M v - Complex.I * M (Complex.I • v))) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]; ring_nf; rw [Complex.I_sq]; ring
    simp only [RingHom.id_apply]
    rw [hc, smul_add, map_add, map_add]
    calc
      (2⁻¹ : ℂ) * (M (c.re • v) + M (c.im • (Complex.I • v)) -
          Complex.I * (M (Complex.I • (c.re • v)) + M (Complex.I • (c.im • (Complex.I • v)))))
        = (2⁻¹ : ℂ) * (M (c.re • v) - Complex.I * M (Complex.I • (c.re • v))) +
            (2⁻¹ : ℂ) * (M (c.im • (Complex.I • v)) -
              Complex.I * M (Complex.I • (c.im • (Complex.I • v)))) := by ring
      _ = (c.re : ℂ) * ((2⁻¹ : ℂ) * (M v - Complex.I * M (Complex.I • v))) +
            (c.im : ℂ) * (Complex.I * ((2⁻¹ : ℂ) * (M v - Complex.I * M (Complex.I • v)))) := by
        rw [hre c.re v, hre c.im (Complex.I • v), hI]
      _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
            ((2⁻¹ : ℂ) * (M v - Complex.I * M (Complex.I • v))) := by ring
      _ = c * ((2⁻¹ : ℂ) * (M v - Complex.I * M (Complex.I • v))) := by rw [Complex.re_add_im]

private lemma exists_ne_zero_conj_div_eq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ w : ℂ, w ≠ 0 ∧ conj w / w = u := by
  by_cases hu1 : u = -1
  · exact ⟨Complex.I, Complex.I_ne_zero,
      by rw [hu1, Complex.conj_I, neg_div, div_self Complex.I_ne_zero]⟩
  · have h0 : conj u + 1 ≠ 0 := fun h ↦
      hu1 (by simpa using congrArg conj (eq_neg_of_add_eq_zero_left h))
    refine ⟨conj u + 1, h0, ?_⟩
    rw [div_eq_iff h0, map_add, Complex.conj_conj, map_one, mul_add, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one, add_comm]

private lemma norm_deriv_zero_le_one_div_of_forall_unit_circle_ne_zero
    {p q : ℂ → ℂ} {b₁ : ℂ} {R : ℝ} (hR : 0 < R)
    (hp : Differentiable ℂ p) (hq : Differentiable ℂ q)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hq' : HasDerivAt q b₁ 0)
    (hne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ∀ u : ℂ, ‖u‖ = 1 →
      (1 + p ζ) + u * conj (q ζ) ≠ 0) :
    ‖b₁‖ ≤ 1 / R := by
  have hnorm_ne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖1 + p ζ‖ ≠ ‖q ζ‖ := by
    intro ζ hζ heq
    by_cases hqz : q ζ = 0
    · rw [hqz, norm_zero, norm_eq_zero] at heq
      exact hne ζ hζ 1 norm_one (by simp [heq, hqz])
    · have hsqz : conj (q ζ) ≠ 0 := star_ne_zero.mpr hqz
      have hu : ‖-(1 + p ζ) / conj (q ζ)‖ = 1 := by
        rw [norm_div, norm_neg, RCLike.norm_conj, heq, div_self (norm_ne_zero_iff.mpr hqz)]
      refine hne ζ hζ (-(1 + p ζ) / conj (q ζ)) hu ?_
      rw [div_mul_cancel₀ _ hsqz, add_neg_cancel]
  have hlt : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖q ζ‖ < ‖1 + p ζ‖ := by
    intro ζ hζ
    by_contra! hle
    have hlt' : ‖1 + p ζ‖ < ‖q ζ‖ := lt_of_le_of_ne hle (hnorm_ne ζ hζ)
    let gap : ℂ → ℝ := fun w ↦ ‖1 + p w‖ - ‖q w‖
    have hgap_cont : ContinuousOn gap (Metric.closedBall (0 : ℂ) R) :=
      (continuous_norm.comp_continuousOn
        (continuousOn_const.add hp.continuous.continuousOn)).sub
        (continuous_norm.comp_continuousOn hq.continuous.continuousOn)
    rcases (convex_closedBall (0 : ℂ) R).isPreconnected.intermediate_value
        hζ (mem_closedBall_self hR.le) hgap_cont
        ⟨sub_nonpos.mpr hlt'.le, by simp [gap, hp0, hq0]⟩ with ⟨w, hw, hw0⟩
    exact hnorm_ne w hw (sub_eq_zero.mp hw0)
  have h1p_ne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, 1 + p ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have := hlt ζ hζ; rw [h0, norm_zero] at this; exact (norm_nonneg (q ζ)).not_gt this
  let Q : ℂ → ℂ := fun ζ ↦ q ζ / (1 + p ζ)
  have hQ_diff : DiffContOnCl ℂ Q (Metric.ball (0 : ℂ) R) :=
    ⟨fun ζ hζ ↦ ((hq ζ).div ((differentiableAt_const 1).add (hp ζ))
      (h1p_ne ζ (ball_subset_closedBall hζ))).differentiableWithinAt,
     ContinuousOn.div hq.continuous.continuousOn
      (continuousOn_const.add hp.continuous.continuousOn)
      fun ζ hζ ↦ h1p_ne ζ (closure_ball_subset_closedBall hζ)⟩
  have hQ_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖Q ζ‖ ≤ 1 := fun ζ hζ ↦ by
    have hltζ := hlt ζ (sphere_subset_closedBall hζ)
    dsimp [Q]; rw [norm_div, div_le_one ((norm_nonneg _).trans_lt hltζ)]; exact hltζ.le
  have hQ_deriv0 : deriv Q 0 = b₁ := by
    have hp' : HasDerivAt (fun ζ ↦ 1 + p ζ) (0 + deriv p 0) 0 :=
      (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add (hp 0).hasDerivAt
    have hQ' : HasDerivAt Q ((b₁ * (1 + p 0) - q 0 * (0 + deriv p 0)) / (1 + p 0) ^ 2) 0 :=
      hq'.div hp' (by simp [hp0])
    simpa [hp0, hq0] using hQ'.deriv
  exact hQ_deriv0 ▸ Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hQ_diff hQ_sphere

private lemma hasDerivAt_complex_of_hasFDerivAt_real {h : ℂ → ℂ} {M : ℂ →L[ℝ] ℂ} {w : ℂ}
    (hM : HasFDerivAt h M w) (hCR : M 1 + Complex.I * M Complex.I = 0) :
    HasDerivAt h (M 1) w := by
  have hMI : M Complex.I = Complex.I * M 1 := calc
    M Complex.I = -Complex.I * (M 1 + Complex.I * M Complex.I) + Complex.I * M 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    _ = Complex.I * M 1 := by rw [hCR, mul_zero, zero_add]
  have hMu : ∀ u : ℂ, M u = u * M 1 := fun u ↦ by
    have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, hMI, Complex.real_smul, Complex.real_smul]
    rw [show (u.re : ℂ) * M 1 + (u.im : ℂ) * (Complex.I * M 1) =
      (u.re + u.im * Complex.I) * M 1 by ring, Complex.re_add_im]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  exact (hasFDerivAt_iff_isLittleO_nhds_zero.mp hM).congr_left fun u ↦ by rw [hMu u, smul_eq_mul]

private lemma affine_of_differentiable_of_bounded_sub {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {C : ℝ} (hbdd : ∀ s w : ℂ, ‖h (w + s) - h w‖ ≤ C * (1 + ‖s‖)) (w : ℂ) :
    h w = h 0 + (h 1 - h 0) * w := by
  let ψ : ℂ → ℂ := fun z ↦ h z - h 0
  have hψ0 : ψ 0 = 0 := sub_self (h 0)
  have hψ_add : ∀ z s : ℂ, ψ (z + s) = ψ z + ψ s := fun z s ↦ by
    have hd : Differentiable ℂ (fun u : ℂ ↦ h (u + s) - h u) :=
      (hh.comp (differentiable_id.add_const s)).sub hh
    have hb : IsBounded (Set.range fun u : ℂ ↦ h (u + s) - h u) :=
      isBounded_iff_forall_norm_le.mpr ⟨C * (1 + ‖s‖), by rintro _ ⟨u, rfl⟩; exact hbdd s u⟩
    have heq := hd.apply_eq_apply_of_bounded hb z 0
    dsimp [ψ]; rw [zero_add] at heq; linear_combination heq
  have hψ_nsmul : ∀ (n : ℕ) (z : ℂ), ψ ((n : ℂ) * z) = (n : ℂ) * ψ z := by
    intro n z
    induction n with
    | zero => simp [hψ0]
    | succ n ih => push_cast; rw [add_mul, one_mul, hψ_add, ih]; ring
  have hψ_diff : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hh.sub (differentiable_const (h 0))).differentiableAt.hasDerivAt
  have hψ_lin : ∀ z : ℂ, ψ z = deriv ψ 0 * z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz, hψ0]
    · let t : ℕ → ℂ := fun n ↦ z / ((n : ℂ) + 1)
      have ht_tendsto : Tendsto t atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ div_ne_zero hz (by exact_mod_cast n.succ_ne_zero)⟩
        have hreal : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa [t, div_eq_mul_inv] using (tendsto_const_nhds (x := z)).mul h1
      have hslope : Tendsto (fun n : ℕ ↦ (t n)⁻¹ * (ψ (t n) - ψ 0)) atTop (𝓝 (deriv ψ 0)) := by
        simpa [Function.comp_def, slope_def_field] using hψ_diff.tendsto_slope_zero.comp ht_tendsto
      have hconst : ∀ n : ℕ, (t n)⁻¹ * (ψ (t n) - ψ 0) = ψ z / z := fun n ↦ by
        have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
        have hψz : ψ z = ((n : ℂ) + 1) * ψ (t n) := by
          conv_lhs => rw [← mul_div_cancel₀ z hn0]
          simpa [Nat.cast_add, Nat.cast_one] using hψ_nsmul (n + 1) (t n)
        rw [hψ0, sub_zero, hψz]; dsimp [t]; field_simp [hz, hn0]
      simp_rw [hconst] at hslope
      exact (div_eq_iff hz).mp (tendsto_nhds_unique tendsto_const_nhds hslope)
  have hd1 : deriv ψ 0 = h 1 - h 0 := by simpa [ψ] using (hψ_lin 1).symm
  have hw := hψ_lin w
  rw [hd1] at hw; dsimp [ψ] at hw; linear_combination hw

private lemma integrable_mul_lineDeriv_of_contDiff {g : ℂ → ℂ} (hg : Continuous g)
    {η : ℂ → ℝ} (hη_smooth : ContDiff ℝ 1 η) (hη_comp : HasCompactSupport η)
    (c : ℂ) (v : ℂ) :
    Integrable (fun z₀ : ℂ ↦ g z₀ * (c * Complex.ofReal (lineDeriv ℝ η z₀ v))) volume := by
  have heq : ∀ z₀, lineDeriv ℝ η z₀ v = fderiv ℝ η z₀ v := fun z₀ ↦
    (hη_smooth.differentiable one_ne_zero).differentiableAt.lineDeriv_eq_fderiv
  simp_rw [heq]
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact hg.mul (continuous_const.mul (Complex.continuous_ofReal.comp
      ((hη_smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
  · exact ((hη_comp.fderiv ℝ).comp_left
      (g := fun f : ℂ →L[ℝ] ℝ ↦ c * Complex.ofReal (f v)) (by simp)).mul_left

private lemma integral_mul_dbar_eq_of_lipschitz {K : ℝ≥0} {gz : ℂ → ℂ}
    (hgz_lip : LipschitzWith K gz) {η : ℂ → ℝ} (hη_smooth : ContDiff ℝ 1 η)
    (hη_comp : HasCompactSupport η) :
    ∫ z₀ : ℂ, gz z₀ * (Complex.ofReal (lineDeriv ℝ η z₀ (-1)) +
        Complex.I * Complex.ofReal (lineDeriv ℝ η z₀ (-Complex.I))) =
      ∫ z₀ : ℂ, (((Complex.ofReal (lineDeriv ℝ (fun w ↦ (gz w).re) z₀ 1) +
          Complex.I * Complex.ofReal (lineDeriv ℝ (fun w ↦ (gz w).im) z₀ 1)) +
        Complex.I * (Complex.ofReal (lineDeriv ℝ (fun w ↦ (gz w).re) z₀ Complex.I) +
          Complex.I * Complex.ofReal (lineDeriv ℝ (fun w ↦ (gz w).im) z₀ Complex.I))) *
        Complex.ofReal (η z₀)) := by
  obtain ⟨Dη, hη_lip⟩ := hη_smooth.lipschitzWith_of_hasCompactSupport hη_comp one_ne_zero
  let gz_re : ℂ → ℝ := fun z₀ ↦ (gz z₀).re
  let gz_im : ℂ → ℝ := fun z₀ ↦ (gz z₀).im
  have hre_lip : LipschitzWith (‖Complex.reCLM‖₊ * K) gz_re :=
    Complex.reCLM.lipschitzWith.comp hgz_lip
  have him_lip : LipschitzWith (‖Complex.imCLM‖₊ * K) gz_im :=
    Complex.imCLM.lipschitzWith.comp hgz_lip
  have hη_diff : ∀ z₀ v, lineDeriv ℝ η z₀ v = fderiv ℝ η z₀ v := fun z₀ v ↦
    (hη_smooth.differentiable one_ne_zero).differentiableAt.lineDeriv_eq_fderiv
  have hint_ld_re : ∀ v : ℂ, Integrable (fun z₀ : ℂ ↦ lineDeriv ℝ gz_re z₀ v * η z₀) volume :=
    fun v ↦ ((hη_smooth.continuous.integrable_of_hasCompactSupport hη_comp).smul_of_top_left
      (hre_lip.memLp_lineDeriv v)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint_ld_im : ∀ v : ℂ, Integrable (fun z₀ : ℂ ↦ lineDeriv ℝ gz_im z₀ v * η z₀) volume :=
    fun v ↦ ((hη_smooth.continuous.integrable_of_hasCompactSupport hη_comp).smul_of_top_left
      (him_lip.memLp_lineDeriv v)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have h_ofR : ∀ {μ : Measure ℂ} (f : ℂ → ℝ),
      Complex.ofReal (∫ z₀ : ℂ, f z₀ ∂μ) = ∫ z₀ : ℂ, Complex.ofReal (f z₀) ∂μ :=
    fun f ↦ by simpa [RCLike.ofReal_eq_complex_ofReal] using (@integral_ofReal ℂ _ _ ℂ _ f).symm
  have hrhs : ∀ v : ℂ, ∫ z₀ : ℂ, gz z₀ * Complex.ofReal (lineDeriv ℝ η z₀ (-v)) =
      Complex.ofReal (∫ z₀ : ℂ, lineDeriv ℝ gz_re z₀ v * η z₀) +
        Complex.I * Complex.ofReal (∫ z₀ : ℂ, lineDeriv ℝ gz_im z₀ v * η z₀) := fun v ↦ by
    rw [hre_lip.integral_lineDeriv_mul_eq hη_lip hη_comp v,
      him_lip.integral_lineDeriv_mul_eq hη_lip hη_comp v]
    have hld_cont : Continuous (fun z₀ : ℂ ↦ lineDeriv ℝ η z₀ (-v)) := by
      simp_rw [hη_diff]; exact (hη_smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hld_comp : HasCompactSupport (fun z₀ : ℂ ↦ lineDeriv ℝ η z₀ (-v)) := by
      simp_rw [hη_diff]; exact (hη_comp.fderiv ℝ).comp_left (g := fun f : ℂ →L[ℝ] ℝ ↦ f (-v)) rfl
    have hre_int : Integrable (fun z₀ : ℂ ↦ lineDeriv ℝ η z₀ (-v) * gz_re z₀) volume :=
      (hld_cont.mul
        (Complex.continuous_re.comp hgz_lip.continuous)).integrable_of_hasCompactSupport
        hld_comp.mul_right
    have him_int : Integrable (fun z₀ : ℂ ↦ lineDeriv ℝ η z₀ (-v) * gz_im z₀) volume :=
      (hld_cont.mul
        (Complex.continuous_im.comp hgz_lip.continuous)).integrable_of_hasCompactSupport
        hld_comp.mul_right
    rw [h_ofR, h_ofR, ← integral_const_mul,
      ← integral_add hre_int.ofReal (him_int.ofReal.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z₀ ↦ ?_)
    push_cast; conv_lhs => rw [(Complex.re_add_im (gz z₀)).symm]
    dsimp [gz_re, gz_im]; ring
  have hint_gz1 : Integrable (fun z₀ : ℂ ↦ gz z₀ * Complex.ofReal (lineDeriv ℝ η z₀ (-1))) volume :=
    by simpa using integrable_mul_lineDeriv_of_contDiff hgz_lip.continuous hη_smooth hη_comp 1 (-1)
  have hint_gzI := integrable_mul_lineDeriv_of_contDiff hgz_lip.continuous hη_smooth hη_comp
    Complex.I (-Complex.I)
  have hsplit : ∫ z₀ : ℂ, gz z₀ * (Complex.ofReal (lineDeriv ℝ η z₀ (-1)) +
        Complex.I * Complex.ofReal (lineDeriv ℝ η z₀ (-Complex.I))) =
      (∫ z₀ : ℂ, gz z₀ * Complex.ofReal (lineDeriv ℝ η z₀ (-1))) +
        Complex.I * ∫ z₀ : ℂ, gz z₀ * Complex.ofReal (lineDeriv ℝ η z₀ (-Complex.I)) := by
    simp_rw [mul_add]; rw [integral_add hint_gz1 hint_gzI, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hsplit, hrhs 1, hrhs Complex.I, h_ofR, h_ofR, h_ofR, h_ofR,
    ← integral_const_mul, ← integral_add (hint_ld_re 1).ofReal ((hint_ld_im 1).ofReal.const_mul _),
    ← integral_const_mul Complex.I,
    ← integral_add (hint_ld_re Complex.I).ofReal ((hint_ld_im Complex.I).ofReal.const_mul _),
    ← integral_const_mul Complex.I,
    ← integral_add ((hint_ld_re 1).ofReal.add ((hint_ld_im 1).ofReal.const_mul _))
      (((hint_ld_re Complex.I).ofReal.add ((hint_ld_im Complex.I).ofReal.const_mul _)).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [gz_re, gz_im]; push_cast; ring)

private lemma affine_of_lipschitz_of_weak_dbar_zero
    {g₀ : ℂ → ℂ} {K : ℝ≥0} (hlip : LipschitzWith K g₀)
    (hdbar : ∀ η : ℂ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      ∫ z₀ : ℂ, g₀ z₀ * (Complex.ofReal (lineDeriv ℝ η z₀ (-1)) +
        Complex.I * Complex.ofReal (lineDeriv ℝ η z₀ (-Complex.I))) = 0)
    (w : ℂ) :
    g₀ w = g₀ 0 + (g₀ 1 - g₀ 0) * w := by
  suffices ∀ ε > (0 : ℝ), ‖g₀ w - (g₀ 0 + (g₀ 1 - g₀ 0) * w)‖ ≤
      ε * (K : ℝ) * (2 + 2 * ‖w‖) by
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_))
    rw [zero_add]
    let M : ℝ := (K : ℝ) * (2 + 2 * ‖w‖) + 1
    have hM : 0 < M := by dsimp [M]; positivity
    calc
      ‖g₀ w - (g₀ 0 + (g₀ 1 - g₀ 0) * w)‖
        ≤ (δ / M) * ((K : ℝ) * (2 + 2 * ‖w‖)) := by linarith [this (δ / M) (div_pos hδ hM)]
      _ ≤ (δ / M) * M := by gcongr; dsimp [M]; linarith
      _ = δ := div_mul_cancel₀ δ hM.ne'
  intro ε hε
  let b : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ρ : ℂ → ℝ := b.normed volume
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
  let h : ℂ → ℂ := g₀ ⋆[L, volume] ρ
  have hg₀_cont : Continuous g₀ := hlip.continuous
  have hg₀_loc : LocallyIntegrable g₀ volume := hg₀_cont.locallyIntegrable
  have h_dist : ∀ z : ℂ, ‖h z - g₀ z‖ ≤ ε * (K : ℝ) := fun z ↦ by
    have hflip : h z = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀) z :=
      congrFun (MeasureTheory.convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)) z
    rw [hflip, ← dist_eq_norm]
    refine b.dist_normed_convolution_le hg₀_cont.aestronglyMeasurable fun u hu ↦ ?_
    exact (hlip.dist_le_mul u z).trans (by rw [mul_comm]; gcongr; exact (mem_ball.mp hu).le)
  have hh_diff : Differentiable ℂ h := fun z ↦ by
    have hρ_comp : HasCompactSupport ρ := b.hasCompactSupport_normed
    have hρ_smooth : ContDiff ℝ 1 ρ := b.contDiff_normed
    have hfd : HasFDerivAt h ((g₀ ⋆[L.precompR ℂ, volume] fderiv ℝ ρ) z) z :=
      hρ_comp.hasFDerivAt_convolution_right L hg₀_loc hρ_smooth z
    have happly : ∀ v : ℂ, ((g₀ ⋆[L.precompR ℂ, volume] fderiv ℝ ρ) z) v =
        ∫ z₀ : ℂ, g₀ z₀ * Complex.ofReal (fderiv ℝ ρ (z - z₀) v) := fun v ↦ by
      rw [MeasureTheory.convolution_precompR_apply L hg₀_loc (hρ_comp.fderiv ℝ)
        (hρ_smooth.continuous_fderiv one_ne_zero) z v]
      simp only [MeasureTheory.convolution_def, L, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply, Complex.real_smul, mul_comm (g₀ _)]
    let η : ℂ → ℝ := fun z₀ ↦ ρ (z - z₀)
    have hη_smooth : ContDiff ℝ 1 η := hρ_smooth.comp (contDiff_const.sub contDiff_id)
    have hη_comp : HasCompactSupport η := hρ_comp.comp_homeomorph (Homeomorph.subLeft z)
    have hη_ld : ∀ (z₀ v : ℂ), lineDeriv ℝ η z₀ (-v) = fderiv ℝ ρ (z - z₀) v := fun z₀ v ↦ by
      have hsub_fd : HasFDerivAt (fun u : ℂ ↦ z - u) (0 - ContinuousLinearMap.id ℝ ℂ) z₀ :=
        (hasFDerivAt_const z z₀).fun_sub (hasFDerivAt_id z₀)
      have hη_fd : HasFDerivAt η
          ((fderiv ℝ ρ (z - z₀)).comp (0 - ContinuousLinearMap.id ℝ ℂ)) z₀ :=
        ((hρ_smooth.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp z₀ hsub_fd
      rw [(hη_fd.hasLineDerivAt (-v)).lineDeriv]; simp
    have h1_int : Integrable (fun z₀ : ℂ ↦ g₀ z₀ * Complex.ofReal (lineDeriv ℝ η z₀ (-1))) volume :=
      by simpa using integrable_mul_lineDeriv_of_contDiff hg₀_cont hη_smooth hη_comp 1 (-1)
    have hI_int := integrable_mul_lineDeriv_of_contDiff hg₀_cont hη_smooth hη_comp
      Complex.I (-Complex.I)
    have hCR : ((g₀ ⋆[L.precompR ℂ, volume] fderiv ℝ ρ) z) 1 +
        Complex.I * ((g₀ ⋆[L.precompR ℂ, volume] fderiv ℝ ρ) z) Complex.I = 0 := by
      rw [happly 1, happly Complex.I]
      simp_rw [← hη_ld, ← integral_const_mul, ← mul_assoc, mul_comm Complex.I (g₀ _), mul_assoc]
      rw [← integral_add h1_int hI_int]
      simpa [mul_add] using hdbar η hη_smooth hη_comp
    exact (hasDerivAt_complex_of_hasFDerivAt_real hfd hCR).differentiableAt
  have hh_bdd : ∀ s u : ℂ, ‖h (u + s) - h u‖ ≤ (2 * ε * (K : ℝ) + (K : ℝ) + 1) * (1 + ‖s‖) := by
    intro s u
    have h1 : ‖h (u + s) - h u‖ ≤ 2 * (ε * (K : ℝ)) + (K : ℝ) * ‖s‖ := calc
      ‖h (u + s) - h u‖
        = ‖(h (u + s) - g₀ (u + s)) + (g₀ (u + s) - g₀ u) - (h u - g₀ u)‖ := by abel_nf
      _ ≤ ‖(h (u + s) - g₀ (u + s)) + (g₀ (u + s) - g₀ u)‖ + ‖h u - g₀ u‖ := norm_sub_le _ _
      _ ≤ ‖h (u + s) - g₀ (u + s)‖ + ‖g₀ (u + s) - g₀ u‖ + ‖h u - g₀ u‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ε * (K : ℝ) + (K : ℝ) * ‖(u + s) - u‖ + ε * (K : ℝ) := by
        gcongr; exacts [h_dist (u + s), hlip.norm_sub_le (u + s) u, h_dist u]
      _ = 2 * (ε * (K : ℝ)) + (K : ℝ) * ‖s‖ := by simp; ring
    have hnonneg : 0 ≤ 2 * ε * (K : ℝ) * ‖s‖ := by positivity
    linarith [NNReal.coe_nonneg K, norm_nonneg s]
  have hh_aff : h w = h 0 + (h 1 - h 0) * w :=
    affine_of_differentiable_of_bounded_sub hh_diff hh_bdd w
  calc
    ‖g₀ w - (g₀ 0 + (g₀ 1 - g₀ 0) * w)‖
      = ‖(g₀ w - h w) + (h 0 - g₀ 0) + ((h 1 - g₀ 1) - (h 0 - g₀ 0)) * w‖ := by
        congr 1; rw [hh_aff]; ring
    _ ≤ ‖(g₀ w - h w) + (h 0 - g₀ 0)‖ + ‖((h 1 - g₀ 1) - (h 0 - g₀ 0)) * w‖ := norm_add_le _ _
    _ ≤ ‖g₀ w - h w‖ + ‖h 0 - g₀ 0‖ + (‖h 1 - g₀ 1‖ + ‖h 0 - g₀ 0‖) * ‖w‖ := by
      rw [norm_mul]; gcongr; exacts [norm_add_le _ _, norm_sub_le _ _]
    _ ≤ ε * (K : ℝ) + ε * (K : ℝ) + (ε * (K : ℝ) + ε * (K : ℝ)) * ‖w‖ := by
      rw [norm_sub_rev (g₀ w) (h w)]
      gcongr; exacts [h_dist w, h_dist 0, h_dist 1, h_dist 0]
    _ = ε * (K : ℝ) * (2 + 2 * ‖w‖) := by ring

end ComplexAnalyticHelpers

section ClassicalProof

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma dbar_bound_at_differentiableAt {φ : A → ℂ}
    (hF : NormedAlgebra.IsAdditiveSpectral φ)
    (a₀ x : A) {R : ℝ} (hR : 0 < R) {N : ℕ}
    (hN : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      IsUnit ((1 : A) + ζ • x +
        ∑ k : Fin N, ((((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2)) •
          x ^ ((k : ℕ) + 2)))
    (Λ : ((Fin N → ℂ) × ℂ) →L[ℂ] A)
    (hΛ : ∀ p : (Fin N → ℂ) × ℂ,
      Λ p = p.2 • x + ∑ k : Fin N, p.1 k • x ^ ((k : ℕ) + 2))
    {pt : (Fin N → ℂ) × ℂ}
    (hdiff : DifferentiableAt ℝ (fun p ↦ φ (a₀ + Λ p)) pt) :
    ‖fderiv ℝ (fun p ↦ φ (a₀ + Λ p)) pt (0, 1) +
      Complex.I * fderiv ℝ (fun p ↦ φ (a₀ + Λ p)) pt (0, Complex.I)‖ ≤ 2 / R := by
  let F : (Fin N → ℂ) × ℂ → ℂ := fun p ↦ φ (a₀ + Λ p)
  let D : (Fin N → ℂ) × ℂ →L[ℝ] ℂ := fderiv ℝ F pt
  have hD_spec : ∀ v : (Fin N → ℂ) × ℂ, D v ∈ spectrum ℂ (Λ v) := fun v ↦ by
    have hld : HasLineDerivAt ℝ F (D v) pt v := hdiff.hasFDerivAt.hasLineDerivAt v
    refine (spectrum.isClosed ℂ (Λ v)).mem_of_tendsto hld.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have heq : (a₀ + Λ (pt + t • v)) - (a₀ + Λ pt) = (t : ℂ) • Λ v := by
      rw [map_add, add_sub_add_left_eq_sub, add_sub_cancel_left]; exact Λ.map_smul (t : ℂ) v
    have hmem : F (pt + t • v) - F pt ∈ spectrum ℂ ((t : ℂ) • Λ v) := by
      simpa [F, heq] using hF.sub_mem_spectrum (a₀ + Λ (pt + t • v)) (a₀ + Λ pt)
    rw [mem_spectrum_smul_iff ht_ne] at hmem
    simpa [Complex.real_smul] using hmem
  let α : ((Fin N → ℂ) × ℂ) →ₗ[ℂ] ℂ := wirtingerLinearMap D.toLinearMap
  let β : ((Fin N → ℂ) × ℂ) →ₗ[ℂ] ℂ :=
    wirtingerLinearMap (Complex.conjCLE.toLinearMap.comp D.toLinearMap)
  have hconj2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hαβ_sum : ∀ v, α v + conj (β v) = D v := fun v ↦ by
    change (2⁻¹ : ℂ) * (D v - Complex.I * D (Complex.I • v)) +
      conj ((2⁻¹ : ℂ) * (conj (D v) - Complex.I * conj (D (Complex.I • v)))) = D v
    rw [map_mul, map_sub, Complex.conj_conj, map_mul, Complex.conj_conj, Complex.conj_inv,
      hconj2, Complex.conj_I]; ring
  have hspec_rot : ∀ v (u : ℂ), ‖u‖ = 1 → α v + u * conj (β v) ∈ spectrum ℂ (Λ v) := by
    intro v u hu
    obtain ⟨w, hw0, hwu⟩ := exists_ne_zero_conj_div_eq_of_norm_eq_one hu
    have hmem := hD_spec (w • v)
    rw [Λ.map_smul, mem_spectrum_smul_iff hw0] at hmem
    have hDw : w⁻¹ * D (w • v) = α v + u * conj (β v) := by
      rw [← hαβ_sum (w • v), α.map_smul, β.map_smul, smul_eq_mul, smul_eq_mul, map_mul, ← hwu]
      field_simp [hw0]
    rwa [hDw] at hmem
  let curve : ℂ → (Fin N → ℂ) × ℂ :=
    fun ζ ↦ (fun k : Fin N ↦ (((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2), ζ)
  have hcurve_decomp : ∀ ζ : ℂ, curve ζ = ζ • ((0 : Fin N → ℂ), (1 : ℂ)) +
      ∑ k : Fin N, ((((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2)) •
        (Pi.single k (1 : ℂ), (0 : ℂ)) := fun ζ ↦ by
    ext k
    · simp only [curve, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, Prod.fst_sum,
        Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [Pi.single_eq_of_ne hjk.symm, smul_zero])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp
    · simp [curve, Prod.snd_sum]
  let p : ℂ → ℂ := fun ζ ↦ α (curve ζ)
  let q : ℂ → ℂ := fun ζ ↦ β (curve ζ)
  have hp_poly : ∀ ζ : ℂ, p ζ = ζ * α (0, 1) +
      ∑ k : Fin N, ((((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2)) *
        α (Pi.single k 1, 0) := fun ζ ↦ by
    simp only [p, hcurve_decomp ζ, map_add, map_smul, map_sum, smul_eq_mul]
  have hq_poly : ∀ ζ : ℂ, q ζ = ζ * β (0, 1) +
      ∑ k : Fin N, ((((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2)) *
        β (Pi.single k 1, 0) := fun ζ ↦ by
    simp only [q, hcurve_decomp ζ, map_add, map_smul, map_sum, smul_eq_mul]
  have hp_diff : Differentiable ℂ p := by rw [funext hp_poly]; fun_prop
  have hq_diff : Differentiable ℂ q := by rw [funext hq_poly]; fun_prop
  have hc0 : curve 0 = 0 := by ext <;> simp [curve]
  have hq' : HasDerivAt q (β (0, 1)) 0 := by
    rw [funext hq_poly]
    have h2 : HasDerivAt (fun ζ : ℂ ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)),
        ((((k : ℕ) + 2).factorial : ℂ)⁻¹ * ζ ^ ((k : ℕ) + 2)) * β (Pi.single k 1, 0))
        (∑ _k ∈ (Finset.univ : Finset (Fin N)), (0 : ℂ)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ by
        have hk := hasDerivAt_pow ((k : ℕ) + 2) (0 : ℂ)
        rw [zero_pow (by omega), mul_zero] at hk
        simpa using (hk.const_mul _).mul_const _
    simpa using ((hasDerivAt_id 0).mul_const (β (0, 1))).fun_add h2
  have hne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ∀ u : ℂ, ‖u‖ = 1 →
      (1 + p ζ) + u * conj (q ζ) ≠ 0 := fun ζ hζ u hu h0 ↦ by
    have hmem : α (curve ζ) + u * conj (β (curve ζ)) = -1 := by
      dsimp [p, q] at h0; linear_combination h0
    have hu_unit : IsUnit ((1 : A) + Λ (curve ζ)) := by
      rw [hΛ (curve ζ)]; simpa [curve, add_assoc] using hN ζ hζ
    exact neg_one_notMem_spectrum_of_isUnit_one_add hu_unit (hmem ▸ hspec_rot (curve ζ) u hu)
  have hβ_le : ‖β (0, 1)‖ ≤ 1 / R :=
    norm_deriv_zero_le_one_div_of_forall_unit_circle_ne_zero hR hp_diff hq_diff
      (by simp [p, hc0]) (by simp [q, hc0]) hq' hne
  have hstarβ : D (0, 1) + Complex.I * D (0, Complex.I) = 2 * conj (β (0, 1)) := by
    have hsmulI : Complex.I • ((0 : Fin N → ℂ), (1 : ℂ)) = (0, Complex.I) := by simp
    change D (0, 1) + Complex.I * D (0, Complex.I) =
      2 * conj ((2⁻¹ : ℂ) * (conj (D (0, 1)) -
        Complex.I * conj (D (Complex.I • ((0 : Fin N → ℂ), (1 : ℂ))))))
    rw [hsmulI, map_mul, map_sub, Complex.conj_conj, map_mul, Complex.conj_conj,
      Complex.conj_inv, hconj2, Complex.conj_I]; ring
  change ‖D (0, 1) + Complex.I * D (0, Complex.I)‖ ≤ 2 / R
  calc
    ‖D (0, 1) + Complex.I * D (0, Complex.I)‖ = 2 * ‖β (0, 1)‖ := by
      rw [hstarβ, norm_mul, RCLike.norm_conj, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    _ ≤ 2 * (1 / R) := by gcongr
    _ = 2 / R := mul_one_div 2 R

private lemma integral_slice_dbar_eq_zero {φ : A → ℂ}
    (hF : NormedAlgebra.IsAdditiveSpectral φ)
    (a₀ x : A) (η : ℂ → ℝ) (hη_smooth : ContDiff ℝ 1 η) (hη_comp : HasCompactSupport η) :
    ∫ z₀ : ℂ, φ (a₀ + z₀ • x) * (Complex.ofReal (lineDeriv ℝ η z₀ (-1)) +
      Complex.I * Complex.ofReal (lineDeriv ℝ η z₀ (-Complex.I))) = 0 := by
  let g₀ : ℂ → ℂ := fun z₀ ↦ φ (a₀ + z₀ • x)
  let ψ : ℂ → ℂ := fun z₀ ↦
    Complex.ofReal (lineDeriv ℝ η z₀ (-1)) +
      Complex.I * Complex.ofReal (lineDeriv ℝ η z₀ (-Complex.I))
  have hη_diff : ∀ z₀ v, lineDeriv ℝ η z₀ v = fderiv ℝ η z₀ v := fun z₀ v ↦
    (hη_smooth.differentiable one_ne_zero).differentiableAt.lineDeriv_eq_fderiv
  have hψ_cont : Continuous ψ := by
    dsimp [ψ]; simp_rw [hη_diff]
    exact (Complex.continuous_ofReal.comp
      ((hη_smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((hη_smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
  have hψ_comp : HasCompactSupport ψ := by
    dsimp [ψ]; simp_rw [hη_diff]
    exact (hη_comp.fderiv ℝ).comp_left
      (g := fun f : ℂ →L[ℝ] ℝ ↦
        Complex.ofReal (f (-1)) + Complex.I * Complex.ofReal (f (-Complex.I))) (by simp)
  have hψ_int : Integrable (fun z₀ ↦ ‖ψ z₀‖) volume :=
    (continuous_norm.comp hψ_cont).integrable_of_hasCompactSupport (hψ_comp.comp_left norm_zero)
  have hη_abs_int : Integrable (fun z₀ ↦ |η z₀|) volume :=
    (continuous_abs.comp hη_smooth.continuous).integrable_of_hasCompactSupport
      (hη_comp.comp_left abs_zero)
  suffices ∀ R > (0 : ℝ), ‖∫ z₀ : ℂ, g₀ z₀ * ψ z₀‖ ≤
      ((∫ z₀ : ℂ, ‖ψ z₀‖) + 2 * ∫ z₀ : ℂ, |η z₀|) / R by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    rw [zero_add]
    let M : ℝ := (∫ z₀ : ℂ, ‖ψ z₀‖) + 2 * (∫ z₀ : ℂ, |η z₀|) + 1
    have hM : 0 < M := by
      have h1 : 0 ≤ ∫ z₀ : ℂ, ‖ψ z₀‖ := integral_nonneg fun _ ↦ norm_nonneg _
      have h2 : 0 ≤ ∫ z₀ : ℂ, |η z₀| := integral_nonneg fun _ ↦ abs_nonneg _
      dsimp [M]; linarith
    calc
      ‖∫ z₀ : ℂ, g₀ z₀ * ψ z₀‖
        ≤ ((∫ z₀ : ℂ, ‖ψ z₀‖) + 2 * ∫ z₀ : ℂ, |η z₀|) / (M / δ) := this (M / δ) (div_pos hM hδ)
      _ ≤ M / (M / δ) := by gcongr; dsimp [M]; linarith
      _ = δ := div_div_cancel₀ hM.ne'
  intro R hR
  obtain ⟨N, hN⟩ := exists_nat_forall_closedBall_isUnit_truncExp x R hR
  let Λ : ((Fin N → ℂ) × ℂ) →L[ℂ] A :=
    (ContinuousLinearMap.snd ℂ (Fin N → ℂ) ℂ).smulRight x +
      ∑ k : Fin N, ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.fst ℂ (Fin N → ℂ) ℂ)).smulRight (x ^ ((k : ℕ) + 2))
  have hΛ : ∀ p : (Fin N → ℂ) × ℂ,
      Λ p = p.2 • x + ∑ k : Fin N, p.1 k • x ^ ((k : ℕ) + 2) := fun p ↦ by simp [Λ]
  let F : (Fin N → ℂ) × ℂ → ℂ := fun p ↦ φ (a₀ + Λ p)
  have hF_lip : LipschitzWith ‖Λ‖₊ F := LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hF.norm_sub_le (a₀ + Λ p₁) (a₀ + Λ p₂)
    rw [add_sub_add_left_eq_sub, ← map_sub] at h1
    exact h1.trans (Λ.le_opNorm (p₁ - p₂))
  let μprod : Measure ((Fin N → ℂ) × ℂ) :=
    (volume : Measure (Fin N → ℂ)).prod (volume : Measure ℂ)
  have : Measure.IsAddHaarMeasure μprod :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin N → ℂ)) (volume : Measure ℂ)
  have hdense : Dense {z : Fin N → ℂ | ∀ᵐ z₀ : ℂ ∂volume, DifferentiableAt ℝ F (z, z₀)} :=
    Measure.dense_of_ae (Measure.ae_ae_of_ae_prod (hF_lip.ae_differentiableAt (μ := μprod)))
  let U : Set (Fin N → ℂ) := {z : Fin N → ℂ | ‖∑ k : Fin N, z k • x ^ ((k : ℕ) + 2)‖ < 1 / R}
  obtain ⟨z, hzU, hz_ae⟩ := hdense.inter_open_nonempty U
    (isOpen_lt (continuous_norm.comp (by fun_prop)) continuous_const) ⟨0, by simp [U, hR]⟩
  let gz : ℂ → ℂ := fun z₀ ↦ F (z, z₀)
  have hgz_eq_slice : ∀ z₀ : ℂ, gz z₀ =
      φ ((a₀ + ∑ k : Fin N, z k • x ^ ((k : ℕ) + 2)) + z₀ • x) := fun z₀ ↦ by
    dsimp [gz, F]; rw [hΛ]; congr 1; abel
  have hgz_lip : LipschitzWith ‖x‖₊ gz := by
    rw [funext hgz_eq_slice]; exact lipschitzWith_slice_of_isAdditiveSpectral hF _ x
  have hgz_g₀ : ∀ z₀ : ℂ, ‖g₀ z₀ - gz z₀‖ ≤ 1 / R := fun z₀ ↦ by
    have h1 := hF.norm_sub_le (a₀ + z₀ • x) (a₀ + Λ (z, z₀))
    have heq : (a₀ + z₀ • x) - (a₀ + Λ (z, z₀)) = -(∑ k : Fin N, z k • x ^ ((k : ℕ) + 2)) := by
      rw [hΛ]; abel
    rw [heq, norm_neg] at h1; exact h1.trans hzU.le
  have hlhs_bound : ‖∫ z₀ : ℂ, gz z₀ * ψ z₀‖ ≤ (2 / R) * ∫ z₀ : ℂ, |η z₀| := by
    rw [show ∫ z₀ : ℂ, gz z₀ * ψ z₀ = _ from
      integral_mul_dbar_eq_of_lipschitz hgz_lip hη_smooth hη_comp, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hη_abs_int.const_mul (2 / R)) ?_
    filter_upwards [hz_ae] with z₀ hz₀
    have hld_eq : ∀ v : ℂ,
        Complex.ofReal (lineDeriv ℝ (fun w ↦ (gz w).re) z₀ v) +
          Complex.I * Complex.ofReal (lineDeriv ℝ (fun w ↦ (gz w).im) z₀ v) =
          fderiv ℝ F (z, z₀) (0, v) := fun v ↦ by
      have hcomp : HasLineDerivAt ℝ gz (fderiv ℝ F (z, z₀) (0, v)) z₀ v := by
        rw [HasLineDerivAt]
        have hγ : HasDerivAt (fun t : ℝ ↦ ((z : Fin N → ℂ), z₀ + t • v)) (0, v) 0 := by
          simpa using ((hasFDerivAt_const z (0 : ℝ)).prodMk
            (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀).hasFDerivAt).hasDerivAt
        have hF' : HasFDerivAt F (fderiv ℝ F (z, z₀)) (z, z₀ + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using hz₀.hasFDerivAt
        exact hF'.comp_hasDerivAt (0 : ℝ) hγ
      have hre : HasLineDerivAt ℝ (fun w ↦ (gz w).re) ((fderiv ℝ F (z, z₀) (0, v)).re) z₀ v :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
      have him : HasLineDerivAt ℝ (fun w ↦ (gz w).im) ((fderiv ℝ F (z, z₀) (0, v)).im) z₀ v :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
      rw [hre.lineDeriv, him.lineDeriv, mul_comm Complex.I, Complex.re_add_im]
    rw [hld_eq 1, hld_eq Complex.I, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact dbar_bound_at_differentiableAt hF a₀ x hR hN Λ hΛ hz₀
  have hg₀_int : Integrable (fun z₀ : ℂ ↦ g₀ z₀ * ψ z₀) volume :=
    ((lipschitzWith_slice_of_isAdditiveSpectral hF a₀ x).continuous.mul
      hψ_cont).integrable_of_hasCompactSupport hψ_comp.mul_left
  have hgz_int : Integrable (fun z₀ : ℂ ↦ gz z₀ * ψ z₀) volume :=
    (hgz_lip.continuous.mul hψ_cont).integrable_of_hasCompactSupport hψ_comp.mul_left
  have hdiff_bound : ‖∫ z₀ : ℂ, (g₀ z₀ - gz z₀) * ψ z₀‖ ≤ (1 / R) * ∫ z₀ : ℂ, ‖ψ z₀‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hψ_int.const_mul (1 / R))
      (Eventually.of_forall fun z₀ ↦ ?_)
    rw [norm_mul]; gcongr; exact hgz_g₀ z₀
  calc
    ‖∫ z₀ : ℂ, g₀ z₀ * ψ z₀‖
      = ‖(∫ z₀ : ℂ, (g₀ z₀ - gz z₀) * ψ z₀) + ∫ z₀ : ℂ, gz z₀ * ψ z₀‖ := by
        have hsub_int : Integrable (fun z₀ : ℂ ↦ (g₀ z₀ - gz z₀) * ψ z₀) volume :=
          (hg₀_int.sub hgz_int).congr (Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)
        rw [← integral_add hsub_int hgz_int]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    _ ≤ ‖∫ z₀ : ℂ, (g₀ z₀ - gz z₀) * ψ z₀‖ + ‖∫ z₀ : ℂ, gz z₀ * ψ z₀‖ := norm_add_le _ _
    _ ≤ (1 / R) * (∫ z₀ : ℂ, ‖ψ z₀‖) + (2 / R) * (∫ z₀ : ℂ, |η z₀|) :=
      add_le_add hdiff_bound hlhs_bound
    _ = ((∫ z₀ : ℂ, ‖ψ z₀‖) + 2 * ∫ z₀ : ℂ, |η z₀|) / R := by ring

private lemma slice_affine_of_isAdditiveSpectral {φ : A → ℂ}
    (hF : NormedAlgebra.IsAdditiveSpectral φ) (a₀ x : A) (w : ℂ) :
    φ (a₀ + w • x) = φ a₀ + (φ (a₀ + x) - φ a₀) * w := by
  simpa using affine_of_lipschitz_of_weak_dbar_zero
    (lipschitzWith_slice_of_isAdditiveSpectral hF a₀ x)
    (integral_slice_dbar_eq_zero hF a₀ x) w

/-- **Kowalski–Słodkowski Theorem** (component form): on any complete unital normed complex algebra
`A` (without assuming `‖(1 : A)‖ = 1`), any map `φ : A → ℂ` satisfying `φ 0 = 0` and
`φ x - φ y ∈ spectrum ℂ (x - y)` for all `x, y : A` maps `1` to `1`, is `ℂ`-linear, and is
multiplicative. -/
theorem map_one_and_linear_and_mul_of_sub_mem_spectrum {φ : A → ℂ} (h0 : φ 0 = 0)
    (hsub : ∀ x y : A, φ x - φ y ∈ spectrum ℂ (x - y)) :
    φ 1 = 1 ∧ (∀ x y : A, φ (x + y) = φ x + φ y) ∧
      (∀ (c : ℂ) (x : A), φ (c • x) = c * φ x) ∧
      (∀ x y : A, φ (x * y) = φ x * φ y) := by
  have hF : NormedAlgebra.IsAdditiveSpectral φ := ⟨h0, hsub⟩
  have h1 : φ 1 = 1 := hF.map_one
  have hsmul : ∀ (c : ℂ) (x : A), φ (c • x) = c * φ x := fun c x ↦ by
    simpa [h0, mul_comm] using slice_affine_of_isAdditiveSpectral hF 0 x c
  have hadd : ∀ x y : A, φ (x + y) = φ x + φ y := fun x y ↦ by
    let c : ℂ := φ (x + y) - φ x
    have hbound : ∀ w : ℂ, ‖φ x + (c - φ y) * w‖ ≤ ‖x‖ := fun w ↦ by
      have hlip := hF.norm_sub_le (x + w • y) (w • y)
      rw [slice_affine_of_isAdditiveSpectral hF x y w, hsmul w y, mul_comm w (φ y),
        add_sub_cancel_right] at hlip
      rwa [show φ x + c * w - φ y * w = φ x + (c - φ y) * w by ring] at hlip
    have hc_eq : c = φ y := by
      by_contra hne
      have hpos : 0 < ‖c - φ y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let R : ℝ := (‖x‖ + ‖φ x‖ + 1) / ‖c - φ y‖
      have hR_pos : 0 < R := div_pos (by positivity) hpos
      have hle := hbound (R : ℂ)
      have htri : ‖(c - φ y) * (R : ℂ)‖ ≤ ‖φ x + (c - φ y) * (R : ℂ)‖ + ‖φ x‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (φ x + (c - φ y) * (R : ℂ)) (φ x)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        mul_div_cancel₀ _ hpos.ne'] at htri
      linarith
    exact eq_add_of_sub_eq' hc_eq
  let L : A →ₗ[ℂ] ℂ := ⟨⟨φ, hadd⟩, fun c x ↦ by simp [hsmul c x]⟩
  have hunit : ∀ u : A, IsUnit u → L u ≠ 0 := fun u hu hLu ↦ by
    have hmem : L u ∈ spectrum ℂ u := by simpa [L] using hF.mem_spectrum u
    rw [hLu, spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hmem
    exact hmem hu
  exact ⟨h1, hadd, hsmul, fun x y ↦ LinearMap.gleason_kahane_zelazko (φ := L) h1 hunit x y⟩

/-- **Kowalski–Słodkowski Theorem** (Kowalski–Słodkowski, *Studia Math.* **67** (1980), 215–223):
on any complete unital normed complex algebra `A` (without assuming `‖(1 : A)‖ = 1`), every map
`φ : A → ℂ` satisfying `φ 0 = 0` and `φ x - φ y ∈ spectrum ℂ (x - y)` for all `x, y : A` is a
unital `ℂ`-algebra homomorphism `A →ₐ[ℂ] ℂ`. -/
theorem exists_algHom_of_map_zero_of_sub_mem_spectrum {φ : A → ℂ} (h0 : φ 0 = 0)
    (hsub : ∀ x y : A, φ x - φ y ∈ spectrum ℂ (x - y)) :
    ∃ χ : A →ₐ[ℂ] ℂ, (χ : A → ℂ) = φ := by
  obtain ⟨h1, hadd, hsmul, hmul⟩ := map_one_and_linear_and_mul_of_sub_mem_spectrum h0 hsub
  refine ⟨{
    toFun := φ
    map_one' := h1
    map_mul' := hmul
    map_zero' := h0
    map_add' := hadd
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, hsmul c 1, h1, mul_one, Algebra.algebraMap_self,
        RingHom.id_apply] }, rfl⟩

/-- Bidirectional characterization in the **Kowalski–Słodkowski Theorem**: a map `φ : A → ℂ` on a
complete unital normed complex algebra `A` is a unital `ℂ`-algebra homomorphism if and only if
`φ 0 = 0` and `φ x - φ y ∈ spectrum ℂ (x - y)` for all `x, y : A`. -/
theorem exists_algHom_iff_map_zero_and_sub_mem_spectrum {φ : A → ℂ} :
    (∃ χ : A →ₐ[ℂ] ℂ, (χ : A → ℂ) = φ) ↔
      φ 0 = 0 ∧ ∀ x y : A, φ x - φ y ∈ spectrum ℂ (x - y) :=
  ⟨fun ⟨χ, hχ⟩ ↦ ⟨hχ ▸ map_zero χ, fun x y ↦ hχ ▸ map_sub χ x y ▸ AlgHom.apply_mem_spectrum χ _⟩,
   fun ⟨h0, hsub⟩ ↦ exists_algHom_of_map_zero_of_sub_mem_spectrum h0 hsub⟩

/-- Single-condition additive **Kowalski–Słodkowski Theorem**: on any complete unital normed complex
algebra `A`, every map `φ : A → ℂ` satisfying `φ x + φ y ∈ spectrum ℂ (x + y)` for all `x, y : A`
is a unital `ℂ`-algebra homomorphism. -/
theorem exists_algHom_of_add_mem_spectrum {φ : A → ℂ}
    (hadd : ∀ x y : A, φ x + φ y ∈ spectrum ℂ (x + y)) :
    ∃ χ : A →ₐ[ℂ] ℂ, (χ : A → ℂ) = φ := by
  have : Nontrivial A := nontrivial_of_mem_spectrum (hadd 0 0)
  have hspec0 : ∀ z : ℂ, z ∈ spectrum ℂ (0 : A) ↔ z = 0 := fun z ↦ by
    rw [← map_zero (algebraMap ℂ A), mem_spectrum_algebraMap_iff]
  have h0 : φ 0 = 0 := by
    have h00 := hadd 0 0; rw [add_zero, hspec0] at h00; linear_combination (1 / 2 : ℂ) * h00
  have hneg : ∀ y : A, φ (-y) = -φ y := fun y ↦ by
    have hy := hadd y (-y); rw [add_neg_cancel, hspec0] at hy; exact eq_neg_of_add_eq_zero_right hy
  exact exists_algHom_of_map_zero_of_sub_mem_spectrum h0 fun x y ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← hneg y]; exact hadd x (-y)

/-- Bidirectional additive **Kowalski–Słodkowski Characterization**: a map `φ : A → ℂ` on a complete
unital normed complex algebra `A` is a unital `ℂ`-algebra homomorphism if and only if
`φ x + φ y ∈ spectrum ℂ (x + y)` for all `x, y : A`. -/
theorem exists_algHom_iff_add_mem_spectrum {φ : A → ℂ} :
    (∃ χ : A →ₐ[ℂ] ℂ, (χ : A → ℂ) = φ) ↔ ∀ x y : A, φ x + φ y ∈ spectrum ℂ (x + y) :=
  ⟨fun ⟨χ, hχ⟩ x y ↦ hχ ▸ map_add χ x y ▸ AlgHom.apply_mem_spectrum χ (x + y),
   exists_algHom_of_add_mem_spectrum⟩

/-- **Spherical Kowalski–Słodkowski Theorem** (Li–Peralta–Wang–Wang, *Publ. Mat.* **63** (2019),
241–264): on any complete unital normed complex algebra `A` (without assuming `‖(1 : A)‖ = 1`), if
`φ : A → ℂ` is `ℂ`-homogeneous and satisfies `φ x - φ y ∈ Circle * spectrum ℂ (x - y)` for all
`x, y : A`, then there exist a unimodular constant `u : Circle` and a character `χ : A →ₐ[ℂ] ℂ`
such that `χ x = (u : ℂ) * φ x` for all `x : A`. -/
theorem exists_circle_algHom_of_map_smul_of_sub_mem_circleSpectrum {φ : A → ℂ}
    (hsmul : ∀ (c : ℂ) (x : A), φ (c • x) = c * φ x)
    (hsub : ∀ x y : A, ∃ u : Circle, ∃ z ∈ spectrum ℂ (x - y), φ x - φ y = (u : ℂ) * z) :
    ∃ u : Circle, ∃ χ : A →ₐ[ℂ] ℂ, ∀ x : A, χ x = (u : ℂ) * φ x := by
  obtain ⟨_, z₀, hz₀, -⟩ := hsub 0 0
  have : Nontrivial A := nontrivial_of_mem_spectrum hz₀
  have hφ0 : φ 0 = 0 := by simpa using hsmul 0 0
  obtain ⟨u₀, z₁, hz₁, hφ1⟩ := hsub 1 0
  rw [sub_zero, ← map_one (algebraMap ℂ A), mem_spectrum_algebraMap_iff] at hz₁
  subst hz₁; rw [hφ0, sub_zero, mul_one] at hφ1
  let u : Circle := u₀⁻¹
  let ψ : A → ℂ := fun x ↦ (u : ℂ) * φ x
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hψ1 : ψ 1 = 1 := by
    change (u : ℂ) * φ 1 = 1
    rw [Circle.coe_inv u₀, hφ1, inv_mul_cancel₀ (Circle.coe_ne_zero u₀)]
  have hψ_smul : ∀ (c : ℂ) (x : A), ψ (c • x) = c * ψ x := fun c x ↦ by
    dsimp [ψ]; rw [hsmul c x]; ring
  have hψ_sub : ∀ x y : A, ∃ v : Circle, ∃ z ∈ spectrum ℂ (x - y), ψ x - ψ y = (v : ℂ) * z := by
    intro x y
    obtain ⟨v, z, hz, hxy⟩ := hsub x y
    refine ⟨u * v, z, hz, ?_⟩
    change (u : ℂ) * φ x - (u : ℂ) * φ y = ((u * v : Circle) : ℂ) * z
    rw [Circle.coe_mul u v, ← mul_sub, hxy, mul_assoc]
  have hψ_lip : ∀ x y : A, ‖ψ x - ψ y‖ ≤ ‖x - y‖ := fun x y ↦ by
    obtain ⟨v, z, hz, hxy⟩ := hψ_sub x y
    rw [hxy, norm_mul, Circle.norm_coe, one_mul]
    exact NormedAlgebra.norm_le_norm_of_mem_spectrum hz
  have hψ_shift : ∀ (x : A) (α : ℂ), ψ (x + algebraMap ℂ A α) = ψ x + α := fun x α ↦ by
    let g : ℂ → ℂ := fun w ↦ ψ (x + algebraMap ℂ A w)
    let h : ℂ → ℂ := fun w ↦ g w - g 0
    have hh0 : h 0 = 0 := sub_self (g 0)
    have hh_iso : ∀ w₁ w₂ : ℂ, ‖h w₁ - h w₂‖ = ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
      obtain ⟨v, z, hz, hgw⟩ := hψ_sub (x + algebraMap ℂ A w₁) (x + algebraMap ℂ A w₂)
      have hdiff : (x + algebraMap ℂ A w₁) - (x + algebraMap ℂ A w₂) =
          algebraMap ℂ A (w₁ - w₂) := by rw [add_sub_add_left_eq_sub, ← map_sub]
      rw [hdiff, mem_spectrum_algebraMap_iff] at hz; subst hz
      dsimp [h, g]; rw [sub_sub_sub_cancel_right, hgw, norm_mul, Circle.norm_coe, one_mul]
    have hnsq : ∀ w : ℂ, Complex.normSq (h w) = Complex.normSq w := fun w ↦ by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        show ‖h w‖ = ‖w‖ by simpa [hh0] using hh_iso w 0]
    have hp_id : ∀ a b : ℂ,
        Complex.normSq (a - b) = Complex.normSq a + Complex.normSq b - 2 * (a * conj b).re :=
      fun a b ↦ by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]; ring
    have hpol : ∀ w₁ w₂ : ℂ, (h w₁ * conj (h w₂)).re = (w₁ * conj w₂).re := fun w₁ w₂ ↦ by
      have h1 : Complex.normSq (h w₁ - h w₂) = Complex.normSq (w₁ - w₂) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hh_iso w₁ w₂]
      rw [hp_id (h w₁) (h w₂), hp_id w₁ w₂, hnsq w₁, hnsq w₂] at h1; linarith
    have hh_real : ∀ (R : ℝ) (w : ℂ), h ((R : ℂ) * w) = (R : ℂ) * h w := fun R w ↦ by
      rw [← sub_eq_zero, ← Complex.normSq_eq_zero, hp_id]
      have h1 : Complex.normSq (h ((R : ℂ) * w)) = R ^ 2 * Complex.normSq w := by
        rw [hnsq, map_mul, Complex.normSq_ofReal]; ring
      have h2 : Complex.normSq ((R : ℂ) * h w) = R ^ 2 * Complex.normSq w := by
        rw [map_mul, hnsq, Complex.normSq_ofReal]; ring
      have h3 : (h ((R : ℂ) * w) * conj ((R : ℂ) * h w)).re = R ^ 2 * Complex.normSq w := by
        rw [show h ((R : ℂ) * w) * conj ((R : ℂ) * h w) =
          (R : ℂ) * (h ((R : ℂ) * w) * conj (h w)) by rw [map_mul, Complex.conj_ofReal]; ring,
          Complex.re_ofReal_mul, hpol]
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
      linarith
    have hg_bdd : ∀ w : ℂ, ‖g w - w‖ ≤ ‖x‖ := fun w ↦ by
      have hψw : ψ (algebraMap ℂ A w) = w := by
        rw [Algebra.algebraMap_eq_smul_one, hψ_smul, hψ1, mul_one]
      simpa [g, hψw] using hψ_lip (x + algebraMap ℂ A w) (algebraMap ℂ A w)
    have hh_id : h α = α := by
      by_contra hne
      have hpos : 0 < ‖h α - α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let R : ℝ := (‖x‖ + ‖g 0‖ + 1) / ‖h α - α‖
      have hR_pos : 0 < R := div_pos (by positivity) hpos
      have hb := hg_bdd ((R : ℂ) * α)
      have hgw : g ((R : ℂ) * α) - (R : ℂ) * α = (R : ℂ) * (h α - α) + g 0 := by
        have hr := hh_real R α; dsimp [h] at hr; linear_combination hr
      rw [hgw] at hb
      have htri : ‖(R : ℂ) * (h α - α)‖ ≤ ‖(R : ℂ) * (h α - α) + g 0‖ + ‖g 0‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le ((R : ℂ) * (h α - α) + g 0) (g 0)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        div_mul_cancel₀ _ hpos.ne'] at htri
      linarith
    dsimp [h, g] at hh_id; rw [map_zero, add_zero] at hh_id; exact eq_add_of_sub_eq' hh_id
  have hψ_spec : ∀ x y : A, ψ x - ψ y ∈ spectrum ℂ (x - y) := fun x y ↦ by
    let α : ℂ := -(ψ x - ψ y)
    obtain ⟨v, z, hz, hxy⟩ := hψ_sub (x + algebraMap ℂ A α) y
    have h0 : ψ (x + algebraMap ℂ A α) - ψ y = 0 := by rw [hψ_shift x α]; dsimp [α]; ring
    rw [h0] at hxy
    have hz0' : z = 0 := (mul_eq_zero.mp hxy.symm).resolve_left (Circle.coe_ne_zero v)
    subst hz0'
    rw [spectrum.mem_iff, map_zero, zero_sub] at hz
    rw [spectrum.mem_iff]; intro hu; refine hz ?_
    rwa [show -((x + algebraMap ℂ A α) - y) = algebraMap ℂ A (ψ x - ψ y) - (x - y) by
      dsimp [α]; rw [map_neg]; abel]
  obtain ⟨χ, hχ⟩ := exists_algHom_of_map_zero_of_sub_mem_spectrum hψ0 hψ_spec
  exact ⟨u, χ, fun x ↦ congrFun hχ x⟩

/-- Bidirectional **Spherical Kowalski–Słodkowski Characterization**: on a complete unital normed
complex algebra `A`, there exist `u : Circle` and a character `χ : A →ₐ[ℂ] ℂ` with
`χ x = (u : ℂ) * φ x` for all `x : A` if and only if `φ` is `ℂ`-homogeneous and satisfies
`φ x - φ y ∈ Circle * spectrum ℂ (x - y)` for all `x, y : A`. -/
theorem exists_circle_algHom_iff_map_smul_and_sub_mem_circleSpectrum {φ : A → ℂ} :
    (∃ u : Circle, ∃ χ : A →ₐ[ℂ] ℂ, ∀ x : A, χ x = (u : ℂ) * φ x) ↔
      (∀ (c : ℂ) (x : A), φ (c • x) = c * φ x) ∧
        ∀ x y : A, ∃ u : Circle, ∃ z ∈ spectrum ℂ (x - y), φ x - φ y = (u : ℂ) * z := by
  constructor
  · rintro ⟨u, χ, hχ⟩
    have hφ : ∀ x : A, φ x = ((u⁻¹ : Circle) : ℂ) * χ x := fun x ↦ by
      rw [hχ x, Circle.coe_inv, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero u), one_mul]
    refine ⟨fun c x ↦ by rw [hφ (c • x), map_smul, smul_eq_mul, hφ x]; ring, fun x y ↦ ?_⟩
    exact ⟨u⁻¹, χ (x - y), AlgHom.apply_mem_spectrum χ (x - y),
      by rw [hφ x, hφ y, map_sub, mul_sub]⟩
  · rintro ⟨hsmul, hsub⟩
    exact exists_circle_algHom_of_map_smul_of_sub_mem_circleSpectrum hsmul hsub

end ClassicalProof

section SharpnessWitnesses

/-- Sharpness of `φ 0 = 0` in the classical Kowalski–Słodkowski theorem: the translation
`φ z = z + 1` on `ℂ` satisfies `φ x - φ y ∈ spectrum ℂ (x - y)` for all `x, y : ℂ`, yet
`φ 0 = 1 ≠ 0` and `φ` is not a `ℂ`-algebra homomorphism. -/
theorem add_one_sub_mem_spectrum_and_not_exists_algHom :
    let φ : ℂ → ℂ := fun z ↦ z + 1
    (∀ x y : ℂ, φ x - φ y ∈ spectrum ℂ (x - y)) ∧
      φ 0 ≠ 0 ∧ ¬ ∃ χ : ℂ →ₐ[ℂ] ℂ, (χ : ℂ → ℂ) = φ := by
  intro φ
  refine ⟨fun x y ↦ ?_, by simp [φ], fun ⟨χ, hχ⟩ ↦ ?_⟩
  · rw [show φ x - φ y = x - y by dsimp [φ]; ring, spectrum.mem_iff, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
    exact not_isUnit_zero
  · have h0 : φ 0 = 0 := by rw [← hχ, map_zero]
    simp [φ] at h0

/-- Sharpness of the rotation factor `u : Circle` in the spherical Kowalski–Słodkowski theorem:
on the non-simple Banach algebra `ℂ × ℂ`, the map `φ (z₁, z₂) = Complex.I * z₁` is `ℂ`-homogeneous
and satisfies `φ x - φ y ∈ Circle * spectrum ℂ (x - y)` for all `x, y : ℂ × ℂ` (hence equals a
rotated character), yet `φ 1 = Complex.I ≠ 1` and `φ` itself is not a `ℂ`-algebra homomorphism. -/
theorem exists_rotated_character_not_algHom_prod_complex :
    let φ : ℂ × ℂ → ℂ := fun p ↦ Complex.I * p.1
    (∀ (c : ℂ) (p : ℂ × ℂ), φ (c • p) = c * φ p) ∧
      (∀ x y : ℂ × ℂ, ∃ u : Circle, ∃ z ∈ spectrum ℂ (x - y), φ x - φ y = (u : ℂ) * z) ∧
      φ 1 ≠ 1 ∧ ¬ ∃ χ : (ℂ × ℂ) →ₐ[ℂ] ℂ, (χ : (ℂ × ℂ) → ℂ) = φ := by
  intro φ
  let uI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  refine ⟨fun c p ↦ by dsimp [φ]; ring, fun x y ↦ ?_, ?_, fun ⟨χ, hχ⟩ ↦ ?_⟩
  · refine ⟨uI, (x - y).1, AlgHom.apply_mem_spectrum (AlgHom.fst ℂ ℂ ℂ) (x - y), ?_⟩
    change Complex.I * x.1 - Complex.I * y.1 = Complex.I * (x.1 - y.1); ring
  · intro h; have hre := congrArg Complex.re h; simp [φ] at hre
  · have h1 : φ 1 = 1 := by rw [← hχ, map_one]
    have hre := congrArg Complex.re h1; simp [φ] at hre

/-- Sharpness of `ℂ`-homogeneity in the spherical Kowalski–Słodkowski theorem: complex conjugation
`star : ℂ → ℂ` fixes `0` and `1` and satisfies `star x - star y ∈ Circle * spectrum ℂ (x - y)` for
all `x, y : ℂ`, yet fails `ℂ`-homogeneity and admits no unimodular rotation to a `ℂ`-algebra
homomorphism `ℂ →ₐ[ℂ] ℂ`. -/
theorem star_mem_circleSpectrum_and_not_exists_circle_algHom :
    (star (0 : ℂ) = 0) ∧ (star (1 : ℂ) = 1) ∧
      (∀ x y : ℂ, ∃ u : Circle, ∃ z ∈ spectrum ℂ (x - y), star x - star y = (u : ℂ) * z) ∧
      ¬ (∀ (c : ℂ) (x : ℂ), star (c • x) = c * star x) ∧
      ¬ (∃ u : Circle, ∃ χ : ℂ →ₐ[ℂ] ℂ, ∀ x : ℂ, χ x = (u : ℂ) * star x) := by
  refine ⟨star_zero ℂ, star_one ℂ, fun x y ↦ ?_, fun hsmul ↦ ?_, fun hex ↦ ?_⟩
  · have hz_mem : x - y ∈ spectrum ℂ (x - y) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      exact not_isUnit_zero
    by_cases hxy : x - y = 0
    · exact ⟨1, 0, by simp [hxy], by simp [sub_eq_zero.mp hxy]⟩
    · let v : Circle := ⟨star (x - y) / (x - y), by
        change star (x - y) / (x - y) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hxy)]⟩
      exact ⟨v, x - y, hz_mem, by
        change star x - star y = (star (x - y) / (x - y)) * (x - y)
        rw [div_mul_cancel₀ _ hxy, star_sub]⟩
  · have hI := hsmul Complex.I 1
    simp only [smul_eq_mul, mul_one, Complex.star_def, Complex.conj_I, star_one] at hI
    have him := congrArg Complex.im hI; norm_num at him
  · have hI := (exists_circle_algHom_iff_map_smul_and_sub_mem_circleSpectrum.mp hex).1 Complex.I 1
    simp only [smul_eq_mul, mul_one, Complex.star_def, Complex.conj_I, star_one] at hI
    have him := congrArg Complex.im hI; norm_num at him

end SharpnessWitnesses

end NormedSpace
