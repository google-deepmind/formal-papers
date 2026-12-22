/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.QuarticKhintchine
public import PaperLib.Analysis.GammaRadonifying.RealResolventKernel

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Real-Exponent Noncommutative Khintchine Inequalities for `p ≥ 2`

This module combines the Balakrishnan resolvent trace kernel bounds from
`PaperLib.Analysis.GammaRadonifying.RealResolventKernel` with Gaussian integration by parts from
`PaperLib.Analysis.GammaRadonifying.ResolventKhintchine`, even-integer noncommutative Khintchine
bounds from `PaperLib.Analysis.GammaRadonifying.EvenKhintchine`, and finite-rank Schatten
approximation on general complex Hilbert spaces `K` to establish the full two-sided real-exponent
(`2 ≤ p < ∞`) noncommutative Khintchine inequalities on `S^p(K)`.

Specifically:
1. On a finite-dimensional complex Hilbert space `V`, integrating the circular Gaussian resolvent
   integration-by-parts identity against `c_α⁻¹ s^{α - 1} ds` over `s ∈ (0, ∞)` via Fubini's
   theorem yields the fractional moment recurrence step `TauCeti.nck_frac_moment_step_finDim`, and
   Jensen's inequality closes the recurrence to give `TauCeti.nck_ge_two_rpow_upper_finDim`.
2. For finite-rank operators `x : ι → K →L[ℂ] K` on an arbitrary complete complex Hilbert space
   `K`, compressing to the finite-dimensional invariant subspace
   `U = (⨆ i, range(x_i)) ⊔ (⨆ i, range(x_i†))` preserves all singular values of `∑ γ_i x_i`,
   `colSquare x`, and `rowSquare x`, transferring the finite-dimensional upper bound without loss.
3. By finite-rank density in `SchattenEnd ℂ K p` together with the complex Gaussian Kahane
   inequality, the upper bound extends to arbitrary `x : ι → SchattenEnd ℂ K p` (`p ≥ 2`), yielding
   two-sided `L^p` and `L^2` (hence `γ(L^2(μ), S^p(K))`) equivalences with constants depending only
   on `p`.

## Main declarations

* `TauCeti.nck_frac_moment_step_finDim`: finite-dimensional fractional moment recurrence step
  `𝔼 ‖S‖_{S^p}^p ≤ (k + 2) * M^2 * 𝔼 ‖S‖_{S^p}^{p - 2}` for `p = 2 * (k + 1 + α)`, `α ∈ (0, 1)`.
* `TauCeti.nck_ge_two_rpow_upper_finDim`: finite-dimensional real-exponent (`2 ≤ p < ∞`) Gaussian
  `L^p(S^p)` upper bound with constant `√(⌊p / 2⌋₊ + 1)`.
* `TauCeti.nck_ge_two_rpow_upper`: general Hilbert-space real-exponent (`2 ≤ p < ∞`) Gaussian
  `L^p(S^p)` upper bound on `SchattenEnd ℂ K p`.
* `TauCeti.nck_ge_two_bounds`: full two-sided real-exponent (`2 ≤ p < ∞`) noncommutative Khintchine
  inequalities for both `(𝔼 ‖∑ i, γ_i x_i‖_{S^p}^p)^{1/p}` and `complexGaussianSecondMoment x`.
* `TauCeti.gammaNorm_eq_integralSquare_ge_two`: two-sided `γ(L^2(μ), S^p(K))` integral
  square-function equivalence for `2 ≤ p < ∞`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Finite-Dimensional Fractional Moment Step and Real-Exponent NCK Upper Bound -/

section FinDimRealNCK

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- Every circular complex Gaussian linear combination in a complex normed space belongs to `L^r`
for every finite `r < ∞`. -/
private lemma memLp_circGauss_sum {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (y : ι → X) (r : ℝ≥0∞) (hr : r ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ i : ι, circGauss g i • y i) r
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) :=
  memLp_finsetSum Finset.univ fun i _ ↦
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (y i)).comp_memLp' (memLp_circGauss i r hr)

/-- Integrability of `(g ↦ ‖∑ i, γ_i(g) • y_i‖ ^ r)` under `stdGaussian` for any real `r ≥ 0` and
finite family `y : ι → X` in a complex normed space `X`. -/
private lemma integrable_norm_rpow_circGauss_sum {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (y : ι → X) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ‖∑ i : ι, circGauss g i • y i‖ ^ r)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hmem := memLp_circGauss_sum y (ENNReal.ofReal r) ENNReal.ofReal_ne_top
    have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hr] at hint

private lemma gauge_schatten_congr_real' {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p = q) (T : K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge T =
      (OperatorIdealFamily.schatten ℂ q hq).gauge T := by
  subst h; rfl

private lemma toContinuousLinearMap_sum_circGauss {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] {p : ℝ} (hp1 : 1 ≤ p)
    (y : ι → SchattenEnd ℂ K p hp1) (g : EuclideanSpace ℝ (ι × Fin 2)) :
    (∑ i : ι, circGauss g i • y i).toContinuousLinearMap =
      ∑ i : ι, circGauss g i • (y i).toContinuousLinearMap := by
  let L := OperatorGauge.Carrier.toContinuousLinearMapL
    ((OperatorIdealFamily.schatten ℂ p hp1).operatorGauge K K)
  have h := map_sum L (fun i ↦ circGauss g i • y i) Finset.univ
  simpa only [L, OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    OperatorGauge.Carrier.toContinuousLinearMap_smul] using h

/-- **Finite-dimensional fractional moment recurrence step:**
for `k : ℕ`, `α ∈ (0, 1)`, `p = 2 * ((k : ℝ) + 1 + α)`, and `x : ι → V →L[ℂ] V` on a
finite-dimensional complex Hilbert space `V`,
`𝔼 ‖∑ i, γ_i x_i‖_{S^p}^p ≤ (k + 2) * M^2 * 𝔼 ‖∑ i, γ_i x_i‖_{S^p}^{p - 2}`,
where `M = max ‖colSquare x‖_{S^p} ‖rowSquare x‖_{S^p}`. -/
theorem nck_frac_moment_step_finDim {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (k : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let p : ℝ := 2 * ((k : ℝ) + 1 + α)
    let hp1 : 1 ≤ p := by
      have : 0 < α := hα.1
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    let M : ℝ := max ((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare x)).toReal
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare x)).toReal
    ∫ g, ((OperatorIdealFamily.schatten ℂ p hp1).gauge (∑ i, circGauss g i • x i)).toReal ^ p ∂μ ≤
      ((k : ℝ) + 2) * M ^ 2 *
        ∫ g, ((OperatorIdealFamily.schatten ℂ p hp1).gauge (∑ i, circGauss g i • x i)).toReal ^
          (p - 2) ∂μ := by
  intro μ p hp1 M
  have hα0 : 0 < α := hα.1
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp2_nn : 0 ≤ p - 2 := by dsimp [p]; linarith
  set ν_s : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let xS (i : ι) : SchattenEnd ℂ V p hp1 :=
    ⟨x i, mem_schatten_of_finiteRank p hp1 inferInstance⟩
  let S (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := ∑ i, circGauss g i • x i
  let A (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := (adjoint (S g)).comp (S g)
  let B (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := (S g).comp (adjoint (S g))
  have hS_norm (g : EuclideanSpace ℝ (ι × Fin 2)) :
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal =
        ‖∑ i, circGauss g i • xS i‖ := by
    rw [SchattenSpace.norm_def, toContinuousLinearMap_sum_circGauss hp1 xS g]
  have hint_Sp : Integrable
      (fun g ↦ ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ p) μ := by
    simp_rw [hS_norm]
    exact integrable_norm_rpow_circGauss_sum xS hp_pos.le
  have hint_Sp2 : Integrable
      (fun g ↦ ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ (p - 2)) μ := by
    simp_rw [hS_norm]
    exact integrable_norm_rpow_circGauss_sum xS hp2_nn
  -- Joint continuity on `(EuclideanSpace ℝ (ι × Fin 2)) ×ˢ Ioi 0` for Fubini measurability.
  let fL (z : EuclideanSpace ℝ (ι × Fin 2) × ℝ) : ℝ :=
    z.2 ^ (α - 1) * ((((A z.1) ^ (k + 2)).comp (posResolvent (A z.1) z.2)).operatorTrace).re
  let fR (z : EuclideanSpace ℝ (ι × Fin 2) × ℝ) : ℝ :=
    z.2 ^ (α - 1) * (resolventRHS x (S z.1) k z.2).operatorTrace.re
  have hcomp := (ContinuousLinearMap.compL ℂ V V V).continuous₂
  have hadj : Continuous (fun T : V →L[ℂ] V ↦ adjoint T) :=
    (ContinuousLinearMap.adjoint (E := V) (F := V)).continuous
  have hS_cont : Continuous S := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hc : Continuous (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g i) := by
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 2))).continuous
      have hp1_c := (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 2))).continuous
      have hc0 : Continuous (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g (i, 0) : ℂ)) :=
        Complex.continuous_ofReal.comp hp0
      have hc1 : Continuous (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g (i, 1) : ℂ)) :=
        Complex.continuous_ofReal.comp hp1_c
      have hdiv : Continuous (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
          ((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / (Real.sqrt 2 : ℂ)) :=
        (hc0.add (continuous_const.mul hc1)).div_const _
      simpa only [circGauss_def] using hdiv
    exact hc.smul continuous_const
  have hA_cont : Continuous A := hcomp.comp ((hadj.comp hS_cont).prodMk hS_cont)
  have hB_cont : Continuous B := hcomp.comp (hS_cont.prodMk (hadj.comp hS_cont))
  let bV : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  have htr_cont : Continuous (fun P : V →L[ℂ] V ↦ P.operatorTrace.re) := by
    simp_rw [operatorTrace_eq_sum_onb bV, Complex.re_sum]
    refine continuous_finsetSum _ fun a _ ↦ Complex.continuous_re.comp ?_
    exact (innerSL ℂ (bV a)).continuous.comp ((ContinuousLinearMap.apply ℂ V (bV a)).continuous)
  have hRA_joint : ContinuousOn
      (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦ posResolvent (A z.1) z.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    continuousOn_posResolvent_uncurry hA_cont (fun g ↦ isPositive_adjoint_comp_self (S g))
  have hRB_joint : ContinuousOn
      (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦ posResolvent (B z.1) z.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    continuousOn_posResolvent_uncurry hB_cont (fun g ↦ by
      simp [B])
  have hs_pow_cont : ContinuousOn (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦ z.2 ^ (α - 1))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ContinuousOn.rpow_const continuous_snd.continuousOn fun z hz ↦ Or.inl (hz.2 : 0 < z.2).ne'
  have hfL_contOn : ContinuousOn fL (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    have hop : ContinuousOn
        (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦
          ((A z.1) ^ (k + 2)).comp (posResolvent (A z.1) z.2))
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      hcomp.comp_continuousOn
        (((hA_cont.pow (k + 2)).comp continuous_fst).continuousOn.prodMk hRA_joint)
    exact hs_pow_cont.mul (htr_cont.comp_continuousOn hop)
  have hfR_contOn : ContinuousOn fR (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    have hc1 : ContinuousOn (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦
        ∑ r ∈ Finset.range (k + 1),
          (((A z.1) ^ (k - r)).comp
            (∑ j, ((adjoint (x j)).comp ((B z.1) ^ (r + 1))).comp (x j))).comp
              (posResolvent (A z.1) z.2)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      continuousOn_finsetSum _ fun r _ ↦ hcomp.comp_continuousOn
        ((hcomp.comp (((hA_cont.pow (k - r)).comp continuous_fst).prodMk
          (continuous_finsetSum _ fun j _ ↦ hcomp.comp
            ((hcomp.comp (continuous_const.prodMk ((hB_cont.pow (r + 1)).comp
              continuous_fst))).prodMk continuous_const)))).continuousOn.prodMk hRA_joint)
    have hc2 : ContinuousOn (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦
        ((((A z.1) ^ (k + 1)).comp (posResolvent (A z.1) z.2)).comp
          (∑ j, (adjoint (x j)).comp (x j)))) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      hcomp.comp_continuousOn ((hcomp.comp_continuousOn
        (((hA_cont.pow (k + 1)).comp continuous_fst).continuousOn.prodMk hRA_joint)).prodMk
          continuousOn_const)
    have hc3 : ContinuousOn (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦
        (posResolvent (A z.1) z.2).comp
          (∑ j, ((adjoint (x j)).comp (((B z.1) ^ (k + 2)).comp
            (posResolvent (B z.1) z.2))).comp (x j))) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      hcomp.comp_continuousOn (hRA_joint.prodMk (continuousOn_finsetSum _ fun j _ ↦
        hcomp.comp_continuousOn ((hcomp.comp_continuousOn (continuousOn_const.prodMk
          (hcomp.comp_continuousOn (((hB_cont.pow (k + 2)).comp
            continuous_fst).continuousOn.prodMk hRB_joint)))).prodMk continuousOn_const)))
    have hRHS_contOn : ContinuousOn (fun z : EuclideanSpace ℝ (ι × Fin 2) × ℝ ↦
        resolventRHS x (S z.1) k z.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      ((hc1.add hc2).sub hc3).congr fun z _ ↦ resolventRHS_def x (S z.1) k z.2
    exact hs_pow_cont.mul (htr_cont.comp_continuousOn hRHS_contOn)
  have hfL_aemeas : AEStronglyMeasurable fL (μ.prod ν_s) := by
    have h1 : AEStronglyMeasurable fL ((μ.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
      hfL_contOn.aestronglyMeasurable (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
  have hfR_aemeas : AEStronglyMeasurable fR (μ.prod ν_s) := by
    have h1 : AEStronglyMeasurable fR ((μ.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
      hfR_contOn.aestronglyMeasurable (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
  have hc_pos : 0 < balakrishnanConst α := balakrishnanConst_pos hα
  have hfL_prod_int : Integrable fL (μ.prod ν_s) := by
    rw [integrable_prod_iff hfL_aemeas]
    refine ⟨Eventually.of_forall fun g ↦
      (norm_schatten_rpow_eq_inv_balakrishnanConst_mul_integral (S g) k hα).2.1, ?_⟩
    have hnorm_int (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ∫ s, ‖fL (g, s)‖ ∂ν_s =
          balakrishnanConst α *
            ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ p := by
      obtain ⟨h0, _, hval⟩ :=
        norm_schatten_rpow_eq_inv_balakrishnanConst_mul_integral (S g) k hα
      have heq_ae : (fun s ↦ ‖fL (g, s)‖) =ᵐ[ν_s] fun s ↦ fL (g, s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (h0 s hs))
      rw [integral_congr_ae heq_ae, hval, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    simp_rw [hnorm_int]
    exact hint_Sp.const_mul _
  have hfR_prod_int : Integrable fR (μ.prod ν_s) := by
    rw [integrable_prod_iff hfR_aemeas]
    refine ⟨Eventually.of_forall fun g ↦
      (integrableOn_and_integral_resolventRHS_le x (S g) k hα).2.1, ?_⟩
    have hnorm_le (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ‖∫ s, ‖fR (g, s)‖ ∂ν_s‖ ≤
          balakrishnanConst α * (((k : ℝ) + 2) * M ^ 2) *
            ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ (p - 2) := by
      obtain ⟨h0, _, hle⟩ := integrableOn_and_integral_resolventRHS_le x (S g) k hα
      have heq_ae : (fun s ↦ ‖fR (g, s)‖) =ᵐ[ν_s] fun s ↦ fR (g, s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (h0 s hs))
      have hnn : 0 ≤ ∫ s, ‖fR (g, s)‖ ∂ν_s := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn, integral_congr_ae heq_ae]
      have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
      exact hmul.trans_eq (by ring)
    have hmeas_int : AEStronglyMeasurable
        (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∫ s, ‖fR (g, s)‖ ∂ν_s) μ :=
      hfR_aemeas.norm.integral_prod_right'
    exact (hint_Sp2.const_mul _).mono' hmeas_int (Eventually.of_forall hnorm_le)
  have hLHS_fubini :
      ∫ g, ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ p ∂μ =
        (balakrishnanConst α)⁻¹ * ∫ s, (∫ g, fL (g, s) ∂μ) ∂ν_s := by
    have hpt (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ p =
          (balakrishnanConst α)⁻¹ * ∫ s, fL (g, s) ∂ν_s :=
      (norm_schatten_rpow_eq_inv_balakrishnanConst_mul_integral (S g) k hα).2.2
    simp_rw [hpt]
    rw [integral_const_mul, ← integral_prod fL hfL_prod_int, integral_prod_symm fL hfL_prod_int]
  have hRHS_fubini :
      (balakrishnanConst α)⁻¹ * ∫ s, (∫ g, fR (g, s) ∂μ) ∂ν_s =
        ∫ g, (balakrishnanConst α)⁻¹ * (∫ s, fR (g, s) ∂ν_s) ∂μ := by
    rw [← integral_prod_symm fR hfR_prod_int, integral_prod fR hfR_prod_int, integral_const_mul]
  -- Helper: if `P₁, P₂` are self-adjoint on finite-dimensional `V`, `tr(P₁ ∘ P₂)` has zero `im`.
  have htr_im_zero {P₁ P₂ : V →L[ℂ] V} (hP₁ : adjoint P₁ = P₁) (hP₂ : adjoint P₂ = P₂) :
      ((P₁.comp P₂).operatorTrace).im = 0 := by
    have htc1 : IsSchatten 2 one_le_two P₁ :=
      mem_schatten_of_finiteRank 2 one_le_two inferInstance
    have htc2 : IsSchatten 2 one_le_two P₂ :=
      mem_schatten_of_finiteRank 2 one_le_two inferInstance
    have hcomm : (P₁.comp P₂).operatorTrace = (P₂.comp P₁).operatorTrace :=
      operatorTrace_comp_comm_of_holder one_le_two one_le_two (by norm_num) htc1 htc2
    have hadj_tr : conj ((P₁.comp P₂).operatorTrace) = (P₁.comp P₂).operatorTrace := by
      rw [operatorTrace_eq_sum_onb bV (P₁.comp P₂), map_sum]
      have h2 : ∑ a, conj ⟪bV a, (P₁.comp P₂) (bV a)⟫_ℂ =
          ∑ a, ⟪bV a, (P₂.comp P₁) (bV a)⟫_ℂ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [inner_conj_symm, ← adjoint_inner_right, adjoint_comp, hP₁, hP₂]
      rw [h2, ← operatorTrace_eq_sum_onb bV (P₂.comp P₁), ← hcomm,
        operatorTrace_eq_sum_onb bV (P₁.comp P₂)]
    exact Complex.conj_eq_iff_im.1 hadj_tr
  -- At almost every `s > 0`, both slices are integrable and Gaussian resolvent IBP applies.
  have hIBP_int :
      ∫ s, (∫ g, fL (g, s) ∂μ) ∂ν_s = ∫ s, (∫ g, fR (g, s) ∂μ) ∂ν_s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      hfL_prod_int.prod_left_ae, hfR_prod_int.prod_left_ae] with s (hs : 0 < s) hintL_s hintR_s
    have hs_pow_ne : s ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hintL_re : Integrable
        (fun g ↦ ((((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace).re) μ := by
      refine (hintL_s.const_mul ((s ^ (α - 1))⁻¹)).congr (Eventually.of_forall fun g ↦ ?_)
      dsimp only [fL]
      rw [← mul_assoc, inv_mul_cancel₀ hs_pow_ne, one_mul]
    have hintR_re : Integrable
        (fun g ↦ (resolventRHS x (S g) k s).operatorTrace.re) μ := by
      refine (hintR_s.const_mul ((s ^ (α - 1))⁻¹)).congr (Eventually.of_forall fun g ↦ ?_)
      dsimp only [fR]
      rw [← mul_assoc, inv_mul_cancel₀ hs_pow_ne, one_mul]
    have hLA_tr_real (g : EuclideanSpace ℝ (ι × Fin 2)) :
        (((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace =
          (((((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace).re : ℂ) := by
      have him := htr_im_zero (adjoint_pow_pos (isPositive_adjoint_comp_self (S g)) (k + 2))
        (adjoint_posResolvent (isPositive_adjoint_comp_self (S g)) hs)
      apply Complex.ext
      · simp
      · simpa only [Complex.ofReal_im] using him
    have hRA_tr_real (g : EuclideanSpace ℝ (ι × Fin 2)) :
        (resolventRHS x (S g) k s).operatorTrace =
          ((resolventRHS x (S g) k s).operatorTrace.re : ℂ) := by
      have hA_pos : (A g).IsPositive := isPositive_adjoint_comp_self (S g)
      have hB_pos : (B g).IsPositive := by
        simp [B]
      have hself_sum {M_op : V →L[ℂ] V} (hM : adjoint M_op = M_op) :
          adjoint (∑ j : ι, ((adjoint (x j)).comp M_op).comp (x j)) =
            ∑ j : ι, ((adjoint (x j)).comp M_op).comp (x j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [adjoint_comp, adjoint_comp, hM, adjoint_adjoint, comp_assoc]
      have hlin_im (P₁ P₂ : V →L[ℂ] V) :
          ((P₁ + P₂).operatorTrace).im = (P₁.operatorTrace).im + (P₂.operatorTrace).im ∧
          ((P₁ - P₂).operatorTrace).im = (P₁.operatorTrace).im - (P₂.operatorTrace).im := by
        simp [operatorTrace_eq_sum_onb bV, inner_add_right, inner_sub_right,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.im_sum]
      have hsum_im (n : ℕ) (fn : ℕ → V →L[ℂ] V) :
          ((∑ r ∈ Finset.range n, fn r).operatorTrace).im =
            ∑ r ∈ Finset.range n, ((fn r).operatorTrace).im := by
        induction n with
        | zero => simp [operatorTrace_eq_sum_onb bV]
        | succ n ih => rw [Finset.sum_range_succ, (hlin_im _ _).1, ih, Finset.sum_range_succ]
      have him0 : ((resolventRHS x (S g) k s).operatorTrace).im = 0 := by
        rw [resolventRHS_def, (hlin_im _ _).2, (hlin_im _ _).1, hsum_im]
        have hr0 : ∑ r ∈ Finset.range (k + 1),
            (((((A g) ^ (k - r)).comp
              (∑ j, ((adjoint (x j)).comp ((B g) ^ (r + 1))).comp (x j))).comp
                (posResolvent (A g) s)).operatorTrace).im = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [comp_assoc]
          have htc1 : IsSchatten 2 one_le_two ((A g) ^ (k - r)) :=
            mem_schatten_of_finiteRank 2 one_le_two inferInstance
          have htc2 : IsSchatten 2 one_le_two
              ((∑ j, ((adjoint (x j)).comp ((B g) ^ (r + 1))).comp (x j)).comp
                (posResolvent (A g) s)) :=
            mem_schatten_of_finiteRank 2 one_le_two inferInstance
          rw [operatorTrace_comp_comm_of_holder one_le_two one_le_two (by norm_num) htc1 htc2,
            comp_assoc]
          exact htr_im_zero (hself_sum (adjoint_pow_pos hB_pos _))
            (by rw [adjoint_comp, adjoint_pow_pos hA_pos, adjoint_posResolvent hA_pos hs,
                  posResolvent_comm_pow hA_pos hs])
        have hbdy0 :
            (((((A g) ^ (k + 1)).comp (posResolvent (A g) s)).comp
              (∑ j, (adjoint (x j)).comp (x j))).operatorTrace).im = 0 := by
          refine htr_im_zero
            (by rw [adjoint_comp, adjoint_posResolvent hA_pos hs, adjoint_pow_pos hA_pos,
                  posResolvent_comm_pow hA_pos hs]) ?_
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [adjoint_comp, adjoint_adjoint]
        have hneg0 :
            (((posResolvent (A g) s).comp
              (∑ j, ((adjoint (x j)).comp (((B g) ^ (k + 2)).comp
                (posResolvent (B g) s))).comp (x j))).operatorTrace).im = 0 :=
          htr_im_zero (adjoint_posResolvent hA_pos hs)
            (hself_sum (by rw [adjoint_comp, adjoint_posResolvent hB_pos hs,
              adjoint_pow_pos hB_pos, posResolvent_comm_pow hB_pos hs]))
        change (∑ r ∈ Finset.range (k + 1),
            (((((A g) ^ (k - r)).comp
              (∑ j, ((adjoint (x j)).comp ((B g) ^ (r + 1))).comp (x j))).comp
                (posResolvent (A g) s)).operatorTrace).im) +
          (((((A g) ^ (k + 1)).comp (posResolvent (A g) s)).comp
            (∑ j, (adjoint (x j)).comp (x j))).operatorTrace).im -
          (((posResolvent (A g) s).comp
            (∑ j, ((adjoint (x j)).comp (((B g) ^ (k + 2)).comp
              (posResolvent (B g) s))).comp (x j))).operatorTrace).im = 0
        rw [hr0, hbdy0, hneg0]; ring
      apply Complex.ext
      · simp
      · simpa only [Complex.ofReal_im] using him0
    have hintL_C : Integrable
        (fun g ↦ (((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace) μ :=
      (Complex.ofRealCLM.integrable_comp hintL_re).congr (Eventually.of_forall fun g ↦
        (hLA_tr_real g).symm)
    have hintR_C : Integrable
        (fun g ↦ (resolventRHS x (S g) k s).operatorTrace) μ :=
      (Complex.ofRealCLM.integrable_comp hintR_re).congr (Eventually.of_forall fun g ↦
        (hRA_tr_real g).symm)
    have htr_eq :
        ∫ g, (((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace ∂μ =
          ∫ g, (resolventRHS x (S g) k s).operatorTrace ∂μ := by
      have h := integral_resolvent_pow_trace_eq x k hs
      dsimp only at h
      exact h.trans (integral_congr_ae (Eventually.of_forall fun g ↦
        congrArg ContinuousLinearMap.operatorTrace (resolventRHS_def x (S g) k s).symm))
    have hreL := (Complex.reCLM.integral_comp_comm hintL_C).symm
    have hreR := (Complex.reCLM.integral_comp_comm hintR_C).symm
    simp only [Complex.reCLM_apply] at hreL hreR
    dsimp only [fL, fR]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    calc ∫ g, ((((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace).re ∂μ
        = (∫ g, (((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace ∂μ).re := hreL.symm
      _ = (∫ g, (resolventRHS x (S g) k s).operatorTrace ∂μ).re := congrArg Complex.re htr_eq
      _ = ∫ g, (resolventRHS x (S g) k s).operatorTrace.re ∂μ := hreR
  rw [hLHS_fubini, hIBP_int, hRHS_fubini]
  calc ∫ g, (balakrishnanConst α)⁻¹ * (∫ s, fR (g, s) ∂ν_s) ∂μ
      ≤ ∫ g, (((k : ℝ) + 2) *
          ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ (p - 2) * M ^ 2) ∂μ := by
        refine integral_mono (hfR_prod_int.integral_prod_left.const_mul _)
          ((hint_Sp2.const_mul ((k : ℝ) + 2)).mul_const (M ^ 2)) fun g ↦ ?_
        exact (integrableOn_and_integral_resolventRHS_le x (S g) k hα).2.2
    _ = ((k : ℝ) + 2) * M ^ 2 *
          ∫ g, ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ (p - 2) ∂μ := by
        have hrew (g : EuclideanSpace ℝ (ι × Fin 2)) :
            ((k : ℝ) + 2) *
              ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ (p - 2) * M ^ 2 =
            (((k : ℝ) + 2) * M ^ 2) *
              ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal ^ (p - 2) := by ring
        simp_rw [hrew]
        rw [integral_const_mul]

/-- **Finite-dimensional real-exponent (`2 ≤ p < ∞`) noncommutative Khintchine upper bound:**
for every `p ≥ 2` and every finite family `x : ι → V →L[ℂ] V` on a finite-dimensional complex
Hilbert space `V`,
`(𝔼 ‖∑ i, γ_i x_i‖_{S^p}^p)^{1/p} ≤ √(⌊p / 2⌋₊ + 1) * max ‖colSquare x‖_{S^p} ‖rowSquare x‖_{S^p}`.
-/
theorem nck_ge_two_rpow_upper_finDim {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    (x : ι → V →L[ℂ] V) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let hp1 : 1 ≤ p := by linarith
    (∫ g, ((OperatorIdealFamily.schatten ℂ p hp1).gauge (∑ i, circGauss g i • x i)).toReal ^ p
        ∂μ) ^ (1 / p) ≤
      √((Nat.floor (p / 2) : ℝ) + 1) *
        max ((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare x)).toReal
            ((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare x)).toReal := by
  intro μ hp1
  have hp_pos : 0 < p := by linarith
  set m : ℕ := Nat.floor (p / 2)
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by linarith)
  have hdiv_ge : (m : ℝ) ≤ p / 2 := Nat.floor_le (by positivity)
  have hdiv_lt : p / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (p / 2)
  set M : ℝ := max ((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare x)).toReal
    ((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare x)).toReal
  have hM_nn : 0 ≤ M := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  rcases eq_or_lt_of_le hdiv_ge with heven | hfrac
  · -- Case 1: `p = 2 * m` is an even integer; apply `TauCeti.nck_even_upper`.
    have hp_eq : p = ((2 * m : ℕ) : ℝ) := by push_cast; linarith
    let hm2 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    let xS (i : ι) : SchattenEnd ℂ V (2 * m : ℕ) hm2 :=
      ⟨x i, mem_schatten_of_finiteRank (2 * m : ℕ) hm2 inferInstance⟩
    have heven_bound := nck_even_upper m hm_ge1 xS
    have hx_clm : (fun i ↦ (xS i).toContinuousLinearMap) = x := rfl
    have hnorm_eq (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ((OperatorIdealFamily.schatten ℂ p hp1).gauge (∑ i, circGauss g i • x i)).toReal ^ p =
          ‖∑ i, circGauss g i • xS i‖ ^ (2 * m) := by
      rw [SchattenSpace.norm_def, toContinuousLinearMap_sum_circGauss hm2 xS g,
        gauge_schatten_congr_real' hp1 hm2 hp_eq, hp_eq, Real.rpow_natCast]
    have hM_eq :
        max ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
              (colSquare fun i ↦ (xS i).toContinuousLinearMap)).toReal
            ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge
              (rowSquare fun i ↦ (xS i).toContinuousLinearMap)).toReal = M := by
      dsimp only [M]
      rw [hx_clm, gauge_schatten_congr_real' hm2 hp1 hp_eq.symm,
        gauge_schatten_congr_real' hm2 hp1 hp_eq.symm]
    simp_rw [hnorm_eq]
    rw [hp_eq]
    calc (∫ g, ‖∑ i, circGauss g i • xS i‖ ^ (2 * m) ∂μ) ^ (1 / ((2 * m : ℕ) : ℝ))
        ≤ √(m : ℝ) * M := by simpa only [hM_eq] using heven_bound
      _ ≤ √((m : ℝ) + 1) * M :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hM_nn
  · -- Case 2: `p = 2 * ((m - 1) + 1 + α)` with `α = p / 2 - m ∈ (0, 1)`.
    set k : ℕ := m - 1
    set α : ℝ := p / 2 - (m : ℝ)
    have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
    have hp_eq : p = 2 * ((k : ℝ) + 1 + α) := by
      dsimp [k, α]; rw [Nat.cast_sub hm_ge1, Nat.cast_one]; ring
    have hk2_eq : (k : ℝ) + 2 = (m : ℝ) + 1 := by
      dsimp [k]; rw [Nat.cast_sub hm_ge1, Nat.cast_one]; ring
    let hp1' : 1 ≤ 2 * ((k : ℝ) + 1 + α) := by linarith
    let S (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := ∑ i, circGauss g i • x i
    let N (g : EuclideanSpace ℝ (ι × Fin 2)) : ℝ :=
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge (S g)).toReal
    have hN_nn (g) : 0 ≤ N g := ENNReal.toReal_nonneg
    let xS (i : ι) : SchattenEnd ℂ V p hp1 :=
      ⟨x i, mem_schatten_of_finiteRank p hp1 inferInstance⟩
    have hN_norm (g) : N g = ‖∑ i, circGauss g i • xS i‖ := by
      dsimp only [N, S]
      rw [SchattenSpace.norm_def, toContinuousLinearMap_sum_circGauss hp1 xS g]
    have hint_Np : Integrable (fun g ↦ N g ^ p) μ := by
      simp_rw [hN_norm]; exact integrable_norm_rpow_circGauss_sum xS hp_pos.le
    have hp2_pos : 0 < p - 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm_ge1
      linarith
    have hint_Np2 : Integrable (fun g ↦ N g ^ (p - 2)) μ := by
      simp_rw [hN_norm]; exact integrable_norm_rpow_circGauss_sum xS hp2_pos.le
    have hstep_raw := nck_frac_moment_step_finDim x k hα
    have hstep :
        ∫ g, N g ^ p ∂μ ≤ ((m : ℝ) + 1) * M ^ 2 * ∫ g, N g ^ (p - 2) ∂μ := by
      have hM_congr :
          max ((OperatorIdealFamily.schatten ℂ (2 * ((k : ℝ) + 1 + α)) hp1').gauge
                (colSquare x)).toReal
              ((OperatorIdealFamily.schatten ℂ (2 * ((k : ℝ) + 1 + α)) hp1').gauge
                (rowSquare x)).toReal = M := by
        dsimp only [M]
        rw [gauge_schatten_congr_real' hp1' hp1 hp_eq.symm,
          gauge_schatten_congr_real' hp1' hp1 hp_eq.symm]
      have hN_congr (g) :
          ((OperatorIdealFamily.schatten ℂ (2 * ((k : ℝ) + 1 + α)) hp1').gauge (S g)).toReal =
            N g := by
        dsimp only [N]
        rw [gauge_schatten_congr_real' hp1' hp1 hp_eq.symm]
      change ∫ g, ((OperatorIdealFamily.schatten ℂ (2 * ((k : ℝ) + 1 + α)) hp1').gauge
          (S g)).toReal ^ (2 * ((k : ℝ) + 1 + α)) ∂μ ≤
        ((k : ℝ) + 2) *
          (max ((OperatorIdealFamily.schatten ℂ (2 * ((k : ℝ) + 1 + α)) hp1').gauge
                (colSquare x)).toReal
              ((OperatorIdealFamily.schatten ℂ (2 * ((k : ℝ) + 1 + α)) hp1').gauge
                (rowSquare x)).toReal) ^ 2 *
          ∫ g, ((OperatorIdealFamily.schatten ℂ (2 * ((k : ℝ) + 1 + α)) hp1').gauge
            (S g)).toReal ^ (2 * ((k : ℝ) + 1 + α) - 2) ∂μ at hstep_raw
      simp_rw [hN_congr, hM_congr, ← hp_eq, hk2_eq] at hstep_raw
      exact hstep_raw
    set r_j : ℝ := p / (p - 2)
    have hr_j_gt1 : 1 < r_j := (one_lt_div hp2_pos).2 (by linarith)
    have hjensen_int :
        (∫ g, N g ^ (p - 2) ∂μ) ^ r_j ≤ ∫ g, N g ^ p ∂μ := by
      have hcomp_int : Integrable (fun g ↦ (N g ^ (p - 2)) ^ r_j) μ := by
        refine hint_Np.congr (Eventually.of_forall fun g ↦ ?_)
        dsimp only [r_j]
        rw [← Real.rpow_mul (hN_nn g), mul_div_cancel₀ _ hp2_pos.ne']
      have hj := (convexOn_rpow hr_j_gt1.le).map_integral_le
        (Real.continuous_rpow_const (by positivity)).continuousOn
        isClosed_Ici (Eventually.of_forall fun g ↦ Real.rpow_nonneg (hN_nn g) _)
        hint_Np2 hcomp_int
      refine hj.trans_eq (integral_congr_ae (Eventually.of_forall fun g ↦ ?_))
      dsimp only [r_j]
      rw [← Real.rpow_mul (hN_nn g), mul_div_cancel₀ _ hp2_pos.ne']
    set Ep : ℝ := ∫ g, N g ^ p ∂μ
    have hEp_nn : 0 ≤ Ep := integral_nonneg fun g ↦ Real.rpow_nonneg (hN_nn g) _
    have hEp2_nn : 0 ≤ ∫ g, N g ^ (p - 2) ∂μ :=
      integral_nonneg fun g ↦ Real.rpow_nonneg (hN_nn g) _
    have hEp2_le : ∫ g, N g ^ (p - 2) ∂μ ≤ Ep ^ ((p - 2) / p) := by
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hEp2_nn r_j) hjensen_int
        (div_nonneg hp2_pos.le hp_pos.le)
      rwa [← Real.rpow_mul hEp2_nn,
        show r_j * ((p - 2) / p) = 1 by dsimp [r_j]; field_simp [hp_pos.ne', hp2_pos.ne'],
        Real.rpow_one] at hrp
    have hEp_self : Ep ≤ ((m : ℝ) + 1) * M ^ 2 * Ep ^ ((p - 2) / p) :=
      hstep.trans (mul_le_mul_of_nonneg_left hEp2_le (by positivity))
    rcases eq_or_lt_of_le hEp_nn with hEp0 | hEp_pos
    · change Ep ^ (1 / p) ≤ _
      rw [← hEp0, Real.zero_rpow (one_div_pos.2 hp_pos).ne']
      positivity
    · have hpow_pos : 0 < Ep ^ ((p - 2) / p) := Real.rpow_pos_of_pos hEp_pos _
      have hdiv : Ep / Ep ^ ((p - 2) / p) ≤ ((m : ℝ) + 1) * M ^ 2 :=
        (div_le_iff₀ hpow_pos).2 hEp_self
      have hsub_exp : Ep / Ep ^ ((p - 2) / p) = Ep ^ (2 / p) := by
        have h1 : Ep ^ (1 - (p - 2) / p) = Ep / Ep ^ ((p - 2) / p) := by
          rw [Real.rpow_sub hEp_pos, Real.rpow_one]
        rw [← h1]
        congr 1; field_simp [hp_pos.ne']; ring
      rw [hsub_exp] at hdiv
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hEp_nn (2 / p)) hdiv
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hEp_nn, show (2 / p) * (1 / 2) = 1 / p by ring,
        Real.mul_rpow (by positivity) (sq_nonneg M), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow (M ^ 2), Real.sqrt_sq hM_nn] at hroot
      exact hroot

end FinDimRealNCK

/-! ### Section 2: General Hilbert-Space Real-Exponent NCK Upper Bound and Two-Sided Equivalence -/

section GeneralHilbertRealNCK

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- If `T : K →L[ℂ] K` vanishes on `Uᗮ` and has range contained in `U` (with `U` complete),
then `T = U.subtypeL ∘L (P_U ∘L T ∘L U.subtypeL) ∘L P_U` and `T` has the exact same Schatten `q`
gauge as its compression `P_U ∘L T ∘L U.subtypeL : U →L[ℂ] U`. -/
private lemma gauge_schatten_compression_eq (U : Submodule ℂ K) [CompleteSpace U]
    {T : K →L[ℂ] K} (hrange : LinearMap.range (T : K →ₗ[ℂ] K) ≤ U)
    (hker : ∀ v ∈ Uᗮ, T v = 0) (q : ℝ) (hq : 1 ≤ q) :
    (OperatorIdealFamily.schatten ℂ q hq).gauge
        (U.orthogonalProjectionOnto.comp (T.comp U.subtypeL)) =
      (OperatorIdealFamily.schatten ℂ q hq).gauge T := by
  set C : U →L[ℂ] U := U.orthogonalProjectionOnto.comp (T.comp U.subtypeL)
  have hfac : T = U.subtypeL.comp (C.comp U.orthogonalProjectionOnto) := by
    ext v
    have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := U) v
    have hv_orth : v - U.starProjection v ∈ Uᗮ := by
      have hm := (Uᗮ).starProjection_apply_mem v
      rwa [eq_sub_of_add_eq' hdecomp] at hm
    have hTv : T v = T (U.starProjection v) := by
      have hsub : T (v - U.starProjection v) = 0 := hker _ hv_orth
      rwa [map_sub, sub_eq_zero] at hsub
    have hmem : T (U.starProjection v) ∈ U := hrange ⟨U.starProjection v, rfl⟩
    simp only [C, comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hTv, Submodule.starProjection_eq_self_iff.2 hmem]
  have h1 : ‖U.orthogonalProjectionOnto‖₊ ≤ 1 := Submodule.orthogonalProjectionOnto_norm_le U
  have h2 : ‖U.subtypeL‖₊ ≤ 1 := U.norm_subtypeL_le
  have hsv (n : ℕ) : C.singularValue n = T.singularValue n := by
    apply le_antisymm
    · calc C.singularValue n
          ≤ ‖U.orthogonalProjectionOnto‖₊ * T.singularValue n * ‖U.subtypeL‖₊ :=
            ContinuousLinearMap.singularValue_comp_comp_le _ _ _ n
        _ ≤ 1 * T.singularValue n * 1 := by gcongr
        _ = T.singularValue n := by rw [one_mul, mul_one]
    · conv_lhs => rw [hfac]
      calc (U.subtypeL.comp (C.comp U.orthogonalProjectionOnto)).singularValue n
          ≤ ‖U.subtypeL‖₊ * C.singularValue n * ‖U.orthogonalProjectionOnto‖₊ :=
            ContinuousLinearMap.singularValue_comp_comp_le _ _ _ n
        _ ≤ 1 * C.singularValue n * 1 := by gcongr
        _ = C.singularValue n := by rw [one_mul, mul_one]
  simp only [OperatorIdealFamily.gauge_schatten, hsv]

/-- Finite-rank transfer of `nck_ge_two_rpow_upper_finDim` to an arbitrary complete complex
Hilbert space `K`. -/
private lemma nck_ge_two_rpow_upper_of_finiteRank {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    (y : ι → SchattenEnd ℂ K p (by linarith))
    (hy : ∀ i, Module.Finite ℂ (LinearMap.range ((y i).toContinuousLinearMap : K →ₗ[ℂ] K))) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let hp1 : 1 ≤ p := by linarith
    (∫ g, ‖∑ i, circGauss g i • y i‖ ^ p ∂μ) ^ (1 / p) ≤
      √((Nat.floor (p / 2) : ℝ) + 1) *
        max ((OperatorIdealFamily.schatten ℂ p hp1).gauge
              (colSquare fun i ↦ (y i).toContinuousLinearMap)).toReal
            ((OperatorIdealFamily.schatten ℂ p hp1).gauge
              (rowSquare fun i ↦ (y i).toContinuousLinearMap)).toReal := by
  classical
  intro μ hp1
  let T (i : ι) : K →L[ℂ] K := (y i).toContinuousLinearMap
  have hT_fin (i : ι) : FiniteDimensional ℂ (LinearMap.range (T i : K →ₗ[ℂ] K)) := hy i
  have hTadj_fin (i : ι) : FiniteDimensional ℂ (LinearMap.range (adjoint (T i) : K →ₗ[ℂ] K)) :=
    Module.rank_lt_aleph0_iff.1 (((ContinuousLinearMap.rank_adjoint_le_iff (T i)).2
      (le_of_eq (Module.finrank_eq_rank ℂ (LinearMap.range (T i : K →ₗ[ℂ] K))).symm)).trans_lt
        Cardinal.natCast_lt_aleph0)
  -- Build the joint finite-dimensional subspace `U = (⨆ i, range(T i)) ⊔ (⨆ i, range(T i†))`.
  let U : Submodule ℂ K :=
    (Finset.univ.sup fun i : ι ↦ LinearMap.range (T i : K →ₗ[ℂ] K)) ⊔
      (Finset.univ.sup fun i : ι ↦ LinearMap.range (adjoint (T i) : K →ₗ[ℂ] K))
  have : FiniteDimensional ℂ U := by
    have hsup_fin : ∀ (s : Finset ι) (f : ι → Submodule ℂ K),
        (∀ i ∈ s, Module.Finite ℂ (f i)) → Module.Finite ℂ ↥(s.sup f) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => intro _; rw [Finset.sup_empty]; infer_instance
      | insert a s _ ih =>
        intro hf
        rw [Finset.sup_insert]
        have : Module.Finite ℂ (f a) := hf a (Finset.mem_insert_self a s)
        have : Module.Finite ℂ ↥(s.sup f) :=
          ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        exact Submodule.finiteDimensional_sup (f a) (s.sup f)
    have : Module.Finite ℂ
        ↥(Finset.univ.sup fun i : ι ↦ LinearMap.range (T i : K →ₗ[ℂ] K)) :=
      hsup_fin Finset.univ _ fun i _ ↦ hT_fin i
    have : Module.Finite ℂ
        ↥(Finset.univ.sup fun i : ι ↦ LinearMap.range (adjoint (T i) : K →ₗ[ℂ] K)) :=
      hsup_fin Finset.univ _ fun i _ ↦ hTadj_fin i
    exact Submodule.finiteDimensional_sup _ _
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  have hTi_range (i : ι) : LinearMap.range (T i : K →ₗ[ℂ] K) ≤ U :=
    (Finset.le_sup (f := fun j : ι ↦ LinearMap.range (T j : K →ₗ[ℂ] K))
      (Finset.mem_univ i)).trans le_sup_left
  have hTi_adj_range (i : ι) : LinearMap.range (adjoint (T i) : K →ₗ[ℂ] K) ≤ U :=
    (Finset.le_sup (f := fun j : ι ↦ LinearMap.range (adjoint (T j) : K →ₗ[ℂ] K))
      (Finset.mem_univ i)).trans le_sup_right
  have hTi_ker (i : ι) : ∀ v ∈ Uᗮ, T i v = 0 := fun v hv ↦ by
    apply ext_inner_left ℂ fun w ↦ ?_
    rw [inner_zero_right, ← adjoint_inner_left]
    exact (Submodule.mem_orthogonal U v).1 hv _ (hTi_adj_range i ⟨w, rfl⟩)
  have hTi_adj_ker (i : ι) : ∀ v ∈ Uᗮ, adjoint (T i) v = 0 := fun v hv ↦ by
    apply ext_inner_left ℂ fun w ↦ ?_
    rw [inner_zero_right, adjoint_inner_right]
    exact (Submodule.mem_orthogonal U v).1 hv _ (hTi_range i ⟨w, rfl⟩)
  -- Define the compressions `z i : U →L[ℂ] U`.
  let z (i : ι) : U →L[ℂ] U := U.orthogonalProjectionOnto.comp ((T i).comp U.subtypeL)
  have hz_adj (i : ι) : adjoint (z i) =
      U.orthogonalProjectionOnto.comp ((adjoint (T i)).comp U.subtypeL) := by
    dsimp only [z]
    rw [adjoint_comp, adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto,
      Submodule.adjoint_subtypeL, comp_assoc]
  have hz_gram_col (i : ι) :
      (adjoint (z i)).comp (z i) =
        U.orthogonalProjectionOnto.comp (((adjoint (T i)).comp (T i)).comp U.subtypeL) := by
    rw [hz_adj i]
    ext u
    have hmem : T i (u : K) ∈ U := hTi_range i ⟨u, rfl⟩
    simp only [z, comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.2 hmem]
  have hz_gram_row (i : ι) :
      (z i).comp (adjoint (z i)) =
        U.orthogonalProjectionOnto.comp (((T i).comp (adjoint (T i))).comp U.subtypeL) := by
    rw [hz_adj i]
    ext u
    have hmem : adjoint (T i) (u : K) ∈ U := hTi_adj_range i ⟨u, rfl⟩
    simp only [z, comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.2 hmem]
  -- Equality of Schatten `p`-norms of `∑ γ_i z_i` and `∑ γ_i y_i`.
  have hS_gauge (g : EuclideanSpace ℝ (ι × Fin 2)) :
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge (∑ i, circGauss g i • z i)).toReal =
        ‖∑ i, circGauss g i • y i‖ := by
    have hcomp_sum :
        (∑ i, circGauss g i • z i) =
          U.orthogonalProjectionOnto.comp ((∑ i, circGauss g i • T i).comp U.subtypeL) := by
      ext u; simp [z, map_sum]
    have hr : LinearMap.range ((∑ i, circGauss g i • T i : K →L[ℂ] K) : K →ₗ[ℂ] K) ≤ U := by
      rintro _ ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply, smul_apply]
      exact Submodule.sum_mem U fun i _ ↦ Submodule.smul_mem U _ (hTi_range i ⟨v, rfl⟩)
    have hk : ∀ v ∈ Uᗮ, (∑ i, circGauss g i • T i) v = 0 := fun v hv ↦ by
      simp [hTi_ker _ v hv]
    rw [hcomp_sum, gauge_schatten_compression_eq U hr hk p hp1, SchattenSpace.norm_def,
      toContinuousLinearMap_sum_circGauss hp1 y g]
  -- Equality of Schatten `p`-gauges of `colSquare` and `rowSquare`.
  have hp2 : 1 ≤ p / 2 := by linarith
  have hcol_eq :
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare z)).toReal =
        ((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare T)).toReal := by
    have hsq_z := gauge_schatten_colSquare_sq hp z
    have hsq_T := gauge_schatten_colSquare_sq hp T
    have hsum_comp :
        (∑ i, (adjoint (z i)).comp (z i)) =
          U.orthogonalProjectionOnto.comp
            ((∑ i, (adjoint (T i)).comp (T i)).comp U.subtypeL) := by
      simp_rw [hz_gram_col]
      ext u; simp [map_sum]
    have hr : LinearMap.range ((∑ i, (adjoint (T i)).comp (T i) : K →L[ℂ] K) : K →ₗ[ℂ] K) ≤ U := by
      rintro _ ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply, comp_apply]
      exact Submodule.sum_mem U fun i _ ↦ hTi_adj_range i ⟨T i v, rfl⟩
    have hk : ∀ v ∈ Uᗮ, (∑ i, (adjoint (T i)).comp (T i)) v = 0 := fun v hv ↦ by
      simp [hTi_ker _ v hv]
    have hg_eq : (OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare z) ^ 2 =
        (OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare T) ^ 2 := by
      rw [hsq_z, hsq_T, hsum_comp, gauge_schatten_compression_eq U hr hk (p / 2) hp2]
    have htr : (((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare z)).toReal) ^ 2 =
        (((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare T)).toReal) ^ 2 := by
      rw [← ENNReal.toReal_pow, ← ENNReal.toReal_pow, hg_eq]
    exact (sq_eq_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 htr
  have hrow_eq :
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare z)).toReal =
        ((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare T)).toReal := by
    have hsq_z := gauge_schatten_rowSquare_sq hp z
    have hsq_T := gauge_schatten_rowSquare_sq hp T
    have hsum_comp :
        (∑ i, (z i).comp (adjoint (z i))) =
          U.orthogonalProjectionOnto.comp
            ((∑ i, (T i).comp (adjoint (T i))).comp U.subtypeL) := by
      simp_rw [hz_gram_row]
      ext u; simp [map_sum]
    have hr : LinearMap.range ((∑ i, (T i).comp (adjoint (T i)) : K →L[ℂ] K) : K →ₗ[ℂ] K) ≤ U := by
      rintro _ ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply, comp_apply]
      exact Submodule.sum_mem U fun i _ ↦ hTi_range i ⟨adjoint (T i) v, rfl⟩
    have hk : ∀ v ∈ Uᗮ, (∑ i, (T i).comp (adjoint (T i))) v = 0 := fun v hv ↦ by
      simp [hTi_adj_ker _ v hv]
    have hg_eq : (OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare z) ^ 2 =
        (OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare T) ^ 2 := by
      rw [hsq_z, hsq_T, hsum_comp, gauge_schatten_compression_eq U hr hk (p / 2) hp2]
    have htr : (((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare z)).toReal) ^ 2 =
        (((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare T)).toReal) ^ 2 := by
      rw [← ENNReal.toReal_pow, ← ENNReal.toReal_pow, hg_eq]
    exact (sq_eq_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 htr
  have hfin := nck_ge_two_rpow_upper_finDim hp z
  dsimp only at hfin
  simp_rw [hS_gauge, hcol_eq, hrow_eq] at hfin
  exact hfin

/-- **Real-exponent (`2 ≤ p < ∞`) noncommutative Khintchine `L^p` upper bound** on an arbitrary
complete complex Hilbert space `K`:
for every `p ≥ 2` and every finite family `x : ι → SchattenEnd ℂ K p`,
`(𝔼 ‖∑ i, γ_i x_i‖_{S^p}^p)^{1/p} ≤ √(⌊p / 2⌋₊ + 1) * max ‖colSquare x‖_{S^p} ‖rowSquare x‖_{S^p}`.
-/
theorem nck_ge_two_rpow_upper {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    (x : ι → SchattenEnd ℂ K p (by linarith)) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let hp1 : 1 ≤ p := by linarith
    (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p) ≤
      √((Nat.floor (p / 2) : ℝ) + 1) *
        max ((OperatorIdealFamily.schatten ℂ p hp1).gauge
              (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
            ((OperatorIdealFamily.schatten ℂ p hp1).gauge
              (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal := by
  classical
  intro μ hp1
  have hp_pos : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  set C_p : ℝ := √((Nat.floor (p / 2) : ℝ) + 1)
  have hCp_pos : 0 < C_p := Real.sqrt_pos.2 (by positivity)
  set M : ℝ := max
    ((OperatorIdealFamily.schatten ℂ p hp1).gauge
      (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
    ((OperatorIdealFamily.schatten ℂ p hp1).gauge
      (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
  have hM_nn : 0 ≤ M := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : (∫ g, ‖∑ i : ι, circGauss g i • x i‖ ^ p ∂μ) = 0 := by
      simp [Real.zero_rpow hp_pos.ne']
    rw [hzero, Real.zero_rpow (one_div_pos.2 hp_pos).ne']
    linarith [mul_nonneg hCp_pos.le hM_nn]
  -- Choose even integer `2 * m_k ≥ p` for Gaussian Kahane comparison of the approximation error.
  set m_k : ℕ := Nat.floor (p / 2) + 1
  have hm_k : 1 ≤ m_k := by omega
  have hp_le_2mk : p ≤ 2 * (m_k : ℝ) := by
    dsimp [m_k]; push_cast
    linarith [Nat.lt_floor_add_one (p / 2)]
  set C_k : ℝ := gaussianKahaneConst m_k
  have hCk_pos : 0 < C_k := gaussianKahaneConst_pos hm_k
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set Bsum : ℝ := ∑ i : ι, ‖x i‖
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set η : ℝ := ε / (2 * C_p)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  set δ : ℝ := min 1 (min (ε / (2 * C_k * n)) (η ^ 2 / (2 * Bsum + n + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min (div_pos hε (by positivity))
    (div_pos (sq_pos_of_pos hη_pos) (by positivity)))
  choose y hy_fin hy_dist using fun i : ι ↦ SchattenSpace.exists_finiteRank_norm_sub_lt (x i) hδ_pos
  -- Relate `(𝔼 ‖∑ γ_i z_i‖^p)^{1/p}` to `(eLpNorm _ (ENNReal.ofReal p) μ).toReal`.
  have heLp_eq (z : ι → SchattenEnd ℂ K p hp1) :
      (eLpNorm (fun g ↦ ∑ i, circGauss g i • z i) (ENNReal.ofReal p) μ).toReal =
        (∫ g, ‖∑ i, circGauss g i • z i‖ ^ p ∂μ) ^ (1 / p) := by
    have hmem := memLp_circGauss_sum z (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
      ENNReal.ofReal_ne_top hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
      one_div, ← ENNReal.toReal_rpow]
    congr 1
    rw [← integral_toReal (hmem.aestronglyMeasurable.eNorm.pow_const p)
      (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg hp_pos.le eNorm_ne_top)]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [← ENNReal.toReal_rpow, toReal_eNorm]
  -- Triangle inequality in `L^p(μ; S^p(K))`.
  have hLHS_diff :
      (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p) ≤
        (∫ g, ‖∑ i, circGauss g i • y i‖ ^ p ∂μ) ^ (1 / p) +
          (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ p ∂μ) ^ (1 / p) := by
    let fy (g : EuclideanSpace ℝ (ι × Fin 2)) := ∑ i, circGauss g i • y i
    let fd (g : EuclideanSpace ℝ (ι × Fin 2)) := ∑ i, circGauss g i • (x i - y i)
    have hfx_eq : (fun g ↦ ∑ i, circGauss g i • x i) = fy + fd := by
      ext g; simp only [fy, fd, Pi.add_apply, ← Finset.sum_add_distrib, ← smul_add, add_sub_cancel]
    have hmy := memLp_circGauss_sum y (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have hmd := memLp_circGauss_sum (fun i ↦ x i - y i) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have htri := eLpNorm_add_le (f := fy) (g := fd) (p := ENNReal.ofReal p) (μ := μ)
      (ENNReal.one_le_ofReal.2 hp1)
    rw [← heLp_eq x, ← heLp_eq y, ← heLp_eq (fun i ↦ x i - y i),
      ← ENNReal.toReal_add hmy.eLpNorm_ne_top hmd.eLpNorm_ne_top]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hmy.eLpNorm_ne_top, hmd.eLpNorm_ne_top⟩) ?_
    simpa only [hfx_eq, fy, fd] using htri
  -- Bound the remainder `(𝔼 ‖∑ γ_i (x_i - y_i)‖^p)^{1/p} ≤ ε / 2` via `L^p ≤ L^{2 m_k}` and Kahane.
  have hdiff_small :
      (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ p ∂μ) ^ (1 / p) ≤ ε / 2 := by
    let d : ι → SchattenEnd ℂ K p hp1 := fun i ↦ x i - y i
    have hmono_lp :
        eLpNorm (fun g ↦ ∑ i, circGauss g i • d i) (ENNReal.ofReal p) μ ≤
          eLpNorm (fun g ↦ ∑ i, circGauss g i • d i) (2 * m_k : ℕ) μ := by
      refine eLpNorm_le_eLpNorm_of_exponent_le ?_
      have hcast : ((2 * m_k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (m_k : ℝ)) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        push_cast; rfl
      rw [hcast]
      exact ENNReal.ofReal_le_ofReal hp_le_2mk
    have hm2k := memLp_circGauss_sum d (2 * m_k : ℕ) (ENNReal.natCast_ne_top _)
    have heLp_2mk :
        (eLpNorm (fun g ↦ ∑ i, circGauss g i • d i) (2 * m_k : ℕ) μ).toReal =
          (∫ g, ‖∑ i, circGauss g i • d i‖ ^ (2 * m_k) ∂μ) ^ (1 / (2 * (m_k : ℝ))) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast (by omega : 2 * m_k ≠ 0))
        (ENNReal.natCast_ne_top _) hm2k.aestronglyMeasurable]
      simp only [Nat.cast_mul, Nat.cast_ofNat, one_div]
      rw [← ENNReal.toReal_rpow]
      congr 1
      rw [← integral_toReal (hm2k.aestronglyMeasurable.eNorm.pow_const _)
        (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) eNorm_ne_top)]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← ENNReal.toReal_rpow, toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast, show (2 : ℝ) * (m_k : ℝ) = ((2 * m_k : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast]
    have hkah := (complexGaussian_kahane_even d hm_k).2
    have hL2_le : complexGaussianSecondMoment d ≤ ∑ i : ι, ‖d i‖ := by
      let f_i (i : ι) (g : EuclideanSpace ℝ (ι × Fin 2)) : SchattenEnd ℂ K p hp1 :=
        circGauss g i • d i
      have hf_i_mem (i : ι) : MemLp (f_i i) 2 μ :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (d i)).comp_memLp' (memLp_circGauss i 2 (by simp))
      have htri2 := eLpNorm_sum_le (s := Finset.univ) (f := f_i) (p := 2) (μ := μ) one_le_two
      have hsum_mem2 := memLp_finsetSum Finset.univ fun i _ ↦ hf_i_mem i
      have hsum_eq : (eLpNorm (fun g ↦ ∑ i, f_i i g) 2 μ).toReal =
          complexGaussianSecondMoment d := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hsum_mem2.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
        have hsq' := complexGaussianSecondMoment_sq d
        simp_rw [← circGauss_def] at hsq'
        rw [← Real.sqrt_sq (complexGaussianSecondMoment_nonneg _), hsq']
        congr 1
        rw [← integral_toReal (hsum_mem2.aestronglyMeasurable.eNorm.pow_const _)
          (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) eNorm_ne_top)]
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [← ENNReal.toReal_rpow, toReal_eNorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hterm_eq (i : ι) : (eLpNorm (f_i i) 2 μ).toReal = ‖d i‖ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (hf_i_mem i).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
        have hint_i : (∫⁻ g, ‖f_i i g‖ₑ ^ (2 : ℝ) ∂μ).toReal = ‖d i‖ ^ 2 := by
          rw [← integral_toReal ((hf_i_mem i).aestronglyMeasurable.eNorm.pow_const _)
            (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity)
              eNorm_ne_top)]
          have hpt (g : EuclideanSpace ℝ (ι × Fin 2)) :
              (‖f_i i g‖ₑ ^ (2 : ℝ)).toReal = ‖circGauss g i‖ ^ 2 * ‖d i‖ ^ 2 := by
            rw [← ENNReal.toReal_rpow, toReal_eNorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, norm_smul, mul_pow]
          simp_rw [hpt]
          rw [integral_mul_const]
          have h1 : ∫ g, ‖circGauss g i‖ ^ 2 ∂μ = 1 := by
            have hc := congrArg Complex.re (integral_conj_circGauss_mul i i)
            simp only [↓reduceIte, Complex.one_re] at hc
            have hint_c : Integrable (fun g ↦ conj (circGauss g i) * circGauss g i) μ :=
              (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
                (memLp_circGauss i 2 (by simp))).integrable_mul (memLp_circGauss i 2 (by simp))
            rw [show (∫ g, conj (circGauss g i) * circGauss g i ∂μ).re =
              ∫ g, (conj (circGauss g i) * circGauss g i).re ∂μ from by
                simpa only [Complex.reCLM_apply] using
                  (Complex.reCLM.integral_comp_comm hint_c).symm] at hc
            refine Eq.trans (integral_congr_ae (Eventually.of_forall fun g ↦ ?_)) hc
            dsimp only
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [h1, one_mul]
        rw [hint_i, Real.sqrt_sq (norm_nonneg _)]
      rw [← hsum_eq]
      have hfin : ∑ i : ι, eLpNorm (f_i i) 2 μ ≠ ∞ :=
        (ENNReal.sum_lt_top.2 fun i _ ↦ (hf_i_mem i).eLpNorm_lt_top).ne
      have hfn_sum : (fun g ↦ ∑ i, f_i i g) = ∑ i, f_i i := by ext g; simp
      calc (eLpNorm (fun g ↦ ∑ i, f_i i g) 2 μ).toReal
          ≤ (∑ i : ι, eLpNorm (f_i i) 2 μ).toReal := by
            rw [hfn_sum]; exact ENNReal.toReal_mono hfin htri2
        _ = ∑ i : ι, (eLpNorm (f_i i) 2 μ).toReal :=
            ENNReal.toReal_sum fun i _ ↦ (hf_i_mem i).eLpNorm_ne_top
        _ = ∑ i : ι, ‖d i‖ := Finset.sum_congr rfl fun i _ ↦ hterm_eq i
    have hsum_le : ∑ i : ι, ‖d i‖ ≤ n * δ := by
      calc ∑ i : ι, ‖d i‖ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ ↦ (hy_dist i).le
        _ = n * δ := by simp [n]
    calc (∫ g, ‖∑ i, circGauss g i • d i‖ ^ p ∂μ) ^ (1 / p)
        = (eLpNorm (fun g ↦ ∑ i, circGauss g i • d i) (ENNReal.ofReal p) μ).toReal :=
          (heLp_eq d).symm
      _ ≤ (eLpNorm (fun g ↦ ∑ i, circGauss g i • d i) (2 * m_k : ℕ) μ).toReal :=
          ENNReal.toReal_mono hm2k.eLpNorm_ne_top hmono_lp
      _ = (∫ g, ‖∑ i, circGauss g i • d i‖ ^ (2 * m_k) ∂μ) ^ (1 / (2 * (m_k : ℝ))) := heLp_2mk
      _ ≤ C_k * complexGaussianSecondMoment d := hkah
      _ ≤ C_k * (n * δ) := mul_le_mul_of_nonneg_left (hL2_le.trans hsum_le) hCk_pos.le
      _ ≤ C_k * (n * (ε / (2 * C_k * n))) := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = ε / 2 := by field_simp [hCk_pos.ne', hn_pos.ne']
  -- Perturbation of `colSquare` and `rowSquare` in `S^p` via `S^{p/2}` triangle inequality.
  have hsq_pert (u v : ι → SchattenEnd ℂ K p hp1)
      (huv : ∀ i, ‖v i - u i‖ < δ) (hsum_u : ∑ i, ‖u i‖ = Bsum) :
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (colSquare fun i ↦ (v i).toContinuousLinearMap)).toReal ≤
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (colSquare fun i ↦ (u i).toContinuousLinearMap)).toReal + η := by
    have hholder (U V : SchattenEnd ℂ K p hp1) :
        ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
          ((adjoint U.toContinuousLinearMap).comp V.toContinuousLinearMap)).toReal ≤ ‖U‖ * ‖V‖ := by
      have h := OperatorIdealFamily.gauge_schatten_comp_le (𝕜 := ℂ) hp1 hp1 hp2
        (by field_simp [hp_pos.ne']; ring)
        (adjoint U.toContinuousLinearMap) V.toContinuousLinearMap
      rw [gauge_schatten_adjoint] at h
      have hU : (OperatorIdealFamily.schatten ℂ p hp1).gauge U.toContinuousLinearMap < ∞ := by
        simpa [OperatorIdealFamily.operatorGauge_apply] using
          OperatorGauge.mem_finiteSubmodule.1 U.mem_finiteSubmodule
      have hV : (OperatorIdealFamily.schatten ℂ p hp1).gauge V.toContinuousLinearMap < ∞ := by
        simpa [OperatorIdealFamily.operatorGauge_apply] using
          OperatorGauge.mem_finiteSubmodule.1 V.mem_finiteSubmodule
      rw [SchattenSpace.norm_def, SchattenSpace.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hU.ne hV.ne) h
    have hmem_adj {q : ℝ} {hq1 : 1 ≤ q} {T : K →L[ℂ] K} (hT : IsSchatten q hq1 T) :
        IsSchatten q hq1 (adjoint T) := by
      refine OperatorGauge.mem_finiteSubmodule.2 ?_
      rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
      simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hT
    have hgauge_lt {q : ℝ} {hq1 : 1 ≤ q} {T : K →L[ℂ] K} (hT : IsSchatten q hq1 T) :
        (OperatorIdealFamily.schatten ℂ q hq1).gauge T < ∞ := by
      simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hT
    have hterm_mem (U V : SchattenEnd ℂ K p hp1) :
        (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
          ((adjoint U.toContinuousLinearMap).comp V.toContinuousLinearMap) ≠ ∞ :=
      (hgauge_lt (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp1 hp1 hp2
        (by field_simp [hp_pos.ne']; ring)
        (hmem_adj U.mem_finiteSubmodule) V.mem_finiteSubmodule)).ne
    have hsum_mem (z : ι → SchattenEnd ℂ K p hp1) :
        (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
          (∑ i, (adjoint (z i).toContinuousLinearMap).comp (z i).toContinuousLinearMap) ≠ ∞ :=
      (hgauge_lt (Submodule.sum_mem _ fun i _ ↦
        OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp1 hp1 hp2
          (by field_simp [hp_pos.ne']; ring)
          (hmem_adj (z i).mem_finiteSubmodule) (z i).mem_finiteSubmodule)).ne
    set Cv := ((OperatorIdealFamily.schatten ℂ p hp1).gauge
      (colSquare fun i ↦ (v i).toContinuousLinearMap)).toReal
    set Cu := ((OperatorIdealFamily.schatten ℂ p hp1).gauge
      (colSquare fun i ↦ (u i).toContinuousLinearMap)).toReal
    have hCu_nn : 0 ≤ Cu := ENNReal.toReal_nonneg
    have hdiff_sq : Cv ^ 2 ≤ Cu ^ 2 + η ^ 2 := by
      rw [show Cv ^ 2 = ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
          (∑ i, (adjoint (v i).toContinuousLinearMap).comp (v i).toContinuousLinearMap)).toReal
          from by rw [← ENNReal.toReal_pow, gauge_schatten_colSquare_sq hp],
        show Cu ^ 2 = ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge
          (∑ i, (adjoint (u i).toContinuousLinearMap).comp (u i).toContinuousLinearMap)).toReal
          from by rw [← ENNReal.toReal_pow, gauge_schatten_colSquare_sq hp]]
      have hsplit : (∑ i, (adjoint (v i).toContinuousLinearMap).comp (v i).toContinuousLinearMap) =
          (∑ i, (adjoint (u i).toContinuousLinearMap).comp (u i).toContinuousLinearMap) +
          ∑ i, ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
            (adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext w; simp [OperatorGauge.Carrier.toContinuousLinearMap_sub, map_sub]
      rw [hsplit]
      let rem (i : ι) : SchattenEnd ℂ K (p / 2) hp2 :=
        ⟨(adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
          (adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap,
          Submodule.add_mem _
            (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp1 hp1 hp2
              (by field_simp [hp_pos.ne']; ring)
              (hmem_adj (v i - u i).mem_finiteSubmodule) (v i).mem_finiteSubmodule)
            (OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp1 hp1 hp2
              (by field_simp [hp_pos.ne']; ring)
              (hmem_adj (u i).mem_finiteSubmodule) (v i - u i).mem_finiteSubmodule)⟩
      set S_u : K →L[ℂ] K :=
        ∑ i, (adjoint (u i).toContinuousLinearMap).comp (u i).toContinuousLinearMap
      set S_rem : K →L[ℂ] K :=
        ∑ i, ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap +
          (adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap)
      have hrem_clm : (∑ i, rem i).toContinuousLinearMap = S_rem := by
        let L := OperatorGauge.Carrier.toContinuousLinearMapL
          ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).operatorGauge K K)
        have h := map_sum L rem Finset.univ
        simpa only [L, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using h
      have hrem_ne : (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge S_rem ≠ ∞ := by
        rw [← hrem_clm]
        exact (hgauge_lt (∑ i, rem i).mem_finiteSubmodule).ne
      have htri1 := (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge_add_le S_u S_rem
      have hstep1 :
          ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge (S_u + S_rem)).toReal ≤
          ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge S_u).toReal +
          ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge S_rem).toReal := by
        rw [← ENNReal.toReal_add (hsum_mem u) hrem_ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hsum_mem u, hrem_ne⟩) htri1
      refine hstep1.trans (add_le_add le_rfl ?_)
      have hrem_norm :
          ((OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge S_rem).toReal = ‖∑ i, rem i‖ := by
        rw [SchattenSpace.norm_def, hrem_clm]
      rw [hrem_norm]
      calc ‖∑ i, rem i‖ ≤ ∑ i, ‖rem i‖ := norm_sum_le _ _
        _ ≤ ∑ i, (2 * ‖u i‖ + 1) * δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hrem_i : ‖rem i‖ ≤ ‖v i - u i‖ * ‖v i‖ + ‖u i‖ * ‖v i - u i‖ := by
              rw [SchattenSpace.norm_def]
              have ht := (OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge_add_le
                ((adjoint (v i - u i).toContinuousLinearMap).comp (v i).toContinuousLinearMap)
                ((adjoint (u i).toContinuousLinearMap).comp (v i - u i).toContinuousLinearMap)
              have hle := ENNReal.toReal_mono
                (ENNReal.add_ne_top.2
                  ⟨hterm_mem (v i - u i) (v i), hterm_mem (u i) (v i - u i)⟩) ht
              rw [ENNReal.toReal_add (hterm_mem (v i - u i) (v i))
                (hterm_mem (u i) (v i - u i))] at hle
              exact hle.trans (add_le_add (hholder _ _) (hholder _ _))
            have hvi : ‖v i‖ ≤ ‖u i‖ + 1 := by
              have := norm_add_le (v i - u i) (u i); rw [sub_add_cancel] at this
              linarith [(huv i).le.trans (min_le_left _ _)]
            nlinarith [(huv i).le, norm_nonneg (v i - u i), norm_nonneg (u i)]
        _ = (2 * Bsum + n) * δ := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u]
            simp [n]
        _ ≤ (2 * Bsum + n + 1) * (η ^ 2 / (2 * Bsum + n + 1)) := by
            refine mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
              hδ_pos.le (by positivity)
        _ = η ^ 2 := mul_div_cancel₀ _ (by positivity)
    nlinarith [sq_nonneg (Cu + η - Cv), mul_nonneg hCu_nn hη_pos.le]
  have hy_dist' (i : ι) : ‖y i - x i‖ < δ := by rw [norm_sub_rev]; exact hy_dist i
  have hcol_y := hsq_pert x y hy_dist' rfl
  have hrow_y :
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (rowSquare fun i ↦ (y i).toContinuousLinearMap)).toReal ≤
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal + η := by
    have hadj_dist (i : ι) : ‖(y i).adjoint - (x i).adjoint‖ < δ := by
      have hsub : (y i).adjoint - (x i).adjoint = (y i - x i).adjoint := by
        ext v; simp [SchattenSpace.toContinuousLinearMap_adjoint,
          OperatorGauge.Carrier.toContinuousLinearMap_sub, map_sub]
      rw [hsub, SchattenSpace.norm_adjoint]
      exact hy_dist' i
    have hsum_adj : ∑ i : ι, ‖(x i).adjoint‖ = Bsum :=
      Finset.sum_congr rfl fun i _ ↦ SchattenSpace.norm_adjoint (x i)
    have h := hsq_pert (fun i ↦ (x i).adjoint) (fun i ↦ (y i).adjoint) hadj_dist hsum_adj
    simp_rw [SchattenSpace.toContinuousLinearMap_adjoint, ← rowSquare_eq_colSquare_adjoint] at h
    exact h
  have hMy_le : max
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (colSquare fun i ↦ (y i).toContinuousLinearMap)).toReal
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (rowSquare fun i ↦ (y i).toContinuousLinearMap)).toReal ≤ M + η :=
    max_le (hcol_y.trans (add_le_add_left (le_max_left _ _) η))
      (hrow_y.trans (add_le_add_left (le_max_right _ _) η))
  calc (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p)
      ≤ (∫ g, ‖∑ i, circGauss g i • y i‖ ^ p ∂μ) ^ (1 / p) +
          (∫ g, ‖∑ i, circGauss g i • (x i - y i)‖ ^ p ∂μ) ^ (1 / p) := hLHS_diff
    _ ≤ C_p * (M + η) + ε / 2 :=
        add_le_add ((nck_ge_two_rpow_upper_of_finiteRank hp y hy_fin).trans
          (mul_le_mul_of_nonneg_left hMy_le hCp_pos.le)) hdiff_small
    _ = C_p * M + ε := by
        dsimp only [η]; field_simp [hCp_pos.ne']; ring

/-- **Two-sided real-exponent (`2 ≤ p < ∞`) noncommutative Khintchine inequalities
( (i)):**
for every `p ≥ 2` and every finite family `x: ι → SchattenEnd ℂ K p`, both
`(𝔼 ‖∑ i, γ_i x_i‖_{S^p}^p)^{1/p}` and `complexGaussianSecondMoment x` are bounded below by
`max ‖colSquare x‖_{S^p} ‖rowSquare x‖_{S^p}` and bounded above by `√(⌊p / 2⌋₊ + 1)` times the
same maximum. -/
theorem nck_ge_two_bounds {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    (x : ι → SchattenEnd ℂ K p (by linarith)) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let hp1 : 1 ≤ p := by linarith
    let M : ℝ := max
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge
        (rowSquare fun i ↦ (x i).toContinuousLinearMap)).toReal
    (M ≤ (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p) ∧
      (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p) ≤
        √((Nat.floor (p / 2) : ℝ) + 1) * M) ∧
    (M ≤ complexGaussianSecondMoment x ∧
      complexGaussianSecondMoment x ≤ √((Nat.floor (p / 2) : ℝ) + 1) * M) := by
  intro μ hp1 M
  have hp_pos : 0 < p := by linarith
  have hlow : M ≤ complexGaussianSecondMoment x := nck_ge_two_lower hp x
  have hup : (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p) ≤
      √((Nat.floor (p / 2) : ℝ) + 1) * M :=
    nck_ge_two_rpow_upper hp x
  -- Monotonicity of `L^q` norms on probability space `μ` from `2` to `p`:
  have hL2_le_Lp :
      complexGaussianSecondMoment x ≤ (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p) := by
    have hmem_p := memLp_circGauss_sum x (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have hmem_2 := memLp_circGauss_sum x 2 (by simp)
    have hmono : eLpNorm (fun g ↦ ∑ i, circGauss g i • x i) 2 μ ≤
        eLpNorm (fun g ↦ ∑ i, circGauss g i • x i) (ENNReal.ofReal p) μ := by
      refine eLpNorm_le_eLpNorm_of_exponent_le ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp
    have heLp2 : (eLpNorm (fun g ↦ ∑ i, circGauss g i • x i) 2 μ).toReal =
        complexGaussianSecondMoment x := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hmem_2.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
      have hsq := complexGaussianSecondMoment_sq x
      simp_rw [← circGauss_def] at hsq
      rw [← Real.sqrt_sq (complexGaussianSecondMoment_nonneg x), hsq]
      congr 1
      rw [← integral_toReal (hmem_2.aestronglyMeasurable.eNorm.pow_const _)
        (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) eNorm_ne_top)]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← ENNReal.toReal_rpow, toReal_eNorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have heLpp : (eLpNorm (fun g ↦ ∑ i, circGauss g i • x i) (ENNReal.ofReal p) μ).toReal =
        (∫ g, ‖∑ i, circGauss g i • x i‖ ^ p ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
        ENNReal.ofReal_ne_top hmem_p.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
        one_div, ← ENNReal.toReal_rpow]
      congr 1
      rw [← integral_toReal (hmem_p.aestronglyMeasurable.eNorm.pow_const p)
        (Eventually.of_forall fun g ↦ ENNReal.rpow_lt_top_of_nonneg hp_pos.le eNorm_ne_top)]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← ENNReal.toReal_rpow, toReal_eNorm]
    rw [← heLp2, ← heLpp]
    exact ENNReal.toReal_mono hmem_p.eLpNorm_ne_top hmono
  exact ⟨⟨hlow.trans hL2_le_Lp, hup⟩, ⟨hlow, hL2_le_Lp.trans hup⟩⟩

/-- **Integral `S^p` square-function equivalence (`2 ≤ p < ∞`)** for `γ(L²(μ), S^p(K))`:
for an orthonormal family `(h_i)` in `Lp ℂ 2 μ` and coefficients `x_i ∈ SchattenEnd ℂ K p`,
let `G(ξ) = ∑ i, h_i(ξ) • x_i`. Then `‖∑ i, rankOne (h_i) (x_i)‖_{γ(L²(μ), S^p(K))}` is bounded
below by `max ‖integralColSquare G μ‖_{S^p} ‖integralRowSquare G μ‖_{S^p}` and bounded above by
`√(⌊p / 2⌋₊ + 1)` times the same maximum. -/
theorem gammaNorm_eq_integralSquare_ge_two {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {p : ℝ} (hp : 2 ≤ p) {h : ι → Lp ℂ 2 μ} (hh : Orthonormal ℂ h)
    (x : ι → SchattenEnd ℂ K p (by linarith)) :
    let hp1 : 1 ≤ p := by linarith
    let G : α → K →L[ℂ] K :=
      fun ξ ↦ ∑ i : ι, (h i : α → ℂ) ξ • (x i).toContinuousLinearMap
    let T : GammaRadonifying (Lp ℂ 2 μ) (SchattenEnd ℂ K p hp1) :=
      ∑ i : ι, GammaRadonifying.rankOne (h i) (x i)
    max ((OperatorIdealFamily.schatten ℂ p hp1).gauge (integralColSquare G μ)).toReal
        ((OperatorIdealFamily.schatten ℂ p hp1).gauge (integralRowSquare G μ)).toReal ≤ ‖T‖ ∧
    ‖T‖ ≤ √((Nat.floor (p / 2) : ℝ) + 1) *
        max ((OperatorIdealFamily.schatten ℂ p hp1).gauge (integralColSquare G μ)).toReal
            ((OperatorIdealFamily.schatten ℂ p hp1).gauge (integralRowSquare G μ)).toReal := by
  intro hp1 G T
  have hT : ‖T‖ = complexGaussianSecondMoment x :=
    GammaRadonifying.norm_sum_rankOne_orthonormal hh x
  rw [hT, integralColSquare_sum_orthonormal hh, integralRowSquare_sum_orthonormal hh]
  exact (nck_ge_two_bounds hp x).2

end GeneralHilbertRealNCK

end TauCeti
