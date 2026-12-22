module

public import PaperLib.Analysis.Semigroups.GevreyClassExt

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Regularized Bromwich Inversion and Gevrey Contour Homotopy

This module develops the Laplace–Fourier Bromwich representation, curvilinear contour homotopy,
and parametric operator-norm derivative bounds underlying S. W. Taylor's (1989) resolvent decay
criterion for Gevrey semigroups on complex Banach spaces
(`PaperLib.Analysis.Semigroups.GevreyTaylor`).

## Main declarations

* `StronglyContinuousSemigroup.taylorRegOp`, `StronglyContinuousSemigroup.taylorRegOp_def`,
  `StronglyContinuousSemigroup.continuous_taylorRegOp`,
  `StronglyContinuousSemigroup.taylorRegOp_eq_vertical_integral`,
  `StronglyContinuousSemigroup.complexLinearOperator_eq_diff_taylorRegOp` — twice-regularized
  semigroup family, vertical Bromwich representation, and differential recovery identity.
* `StronglyContinuousSemigroup.resolvent_strip_of_imag_decay` — resolvent membership and uniform
  bound in the curvilinear strip `|τ| ≥ B₁`, `-c₀ |τ|^μ ≤ u ≤ p₀ + 1`.
* `StronglyContinuousSemigroup.contDiffOn_and_iteratedDeriv_bound_of_resolvent_imag_decay` —
  `C^∞` smoothness on `(0, ∞)` and compact-interval contour derivative bounds for `S_ℂ(t)`.

## References

* Matteo Caggio, Filippo Dell'Oro, *Gevrey regularity for the Euler-Bernoulli beam equation with
  localized structural damping*, arXiv:2212.07110 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Semigroups
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### 1. Complex Laplace Integrals and Regularized Fourier Inversion -/

section RegularizedFourierInversion

private lemma integral_Ioi_cexp_neg_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-(w * (τ : ℂ))) = w⁻¹ := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  let f : ℝ → ℂ := fun τ ↦ -w⁻¹ * Complex.exp (-(w * (τ : ℂ)))
  have hd : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivAt f (Complex.exp (-(w * (τ : ℂ)))) τ := fun τ _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(w * (s : ℂ))))
        (Complex.exp (-(w * (τ : ℂ))) * (-w)) τ :=
      (((hasDerivAt_id τ).ofReal_comp.const_mul w).neg).cexp.congr_deriv (by simp)
    exact (hexp.const_mul (-w⁻¹)).congr_deriv (by field_simp [hw_ne])
  have hint : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(w * (τ : ℂ)))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hw) 0).mono'
      ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (-(w * (τ : ℂ)))).continuousOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ _ ↦ by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [neg_mul]))
  have hlim : Tendsto (fun τ : ℝ ↦ ‖w⁻¹‖ * Real.exp (-w.re * τ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hw))).const_mul ‖w⁻¹‖
  refine (integral_Ioi_of_hasDerivAt_of_tendsto' hd hint (squeeze_zero_norm (fun τ ↦ ?_)
    hlim)).trans (by simp [f])
  dsimp only [f]; rw [norm_mul, norm_neg, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp [neg_mul])) (norm_nonneg _)

private lemma integral_Ioi_mul_cexp_neg_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ τ in Set.Ioi (0 : ℝ), (τ : ℂ) * Complex.exp (-(w * (τ : ℂ))) = (w ^ 2)⁻¹ := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  let f : ℝ → ℂ := fun τ ↦ -((τ : ℂ) * w⁻¹ + (w ^ 2)⁻¹) * Complex.exp (-(w * (τ : ℂ)))
  have hd : ∀ τ ∈ Set.Ici (0 : ℝ),
      HasDerivAt f ((τ : ℂ) * Complex.exp (-(w * (τ : ℂ)))) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * w⁻¹ + (w ^ 2)⁻¹)) (-w⁻¹) τ :=
      (((hasDerivAt_id τ).ofReal_comp.mul_const w⁻¹).add_const (w ^ 2)⁻¹).neg.congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(w * (s : ℂ))))
        (Complex.exp (-(w * (τ : ℂ))) * (-w)) τ :=
      (((hasDerivAt_id τ).ofReal_comp.const_mul w).neg).cexp.congr_deriv (by simp)
    exact (h1.mul h2).congr_deriv (by field_simp [hw_ne]; ring)
  have hint : IntegrableOn (fun τ : ℝ ↦ (τ : ℂ) * Complex.exp (-(w * (τ : ℂ)))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hw).mono'
      ((by fun_prop : Continuous fun τ : ℝ ↦
        (τ : ℂ) * Complex.exp (-(w * (τ : ℂ)))).continuousOn.aestronglyMeasurable
          measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, Complex.norm_exp, pow_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp)) hτ.le)
  have hhalf : 0 < w.re / 2 := half_pos hw
  set C_f : ℝ := ‖w⁻¹‖ / (w.re / 2) + ‖(w ^ 2)⁻¹‖
  have hlim : Tendsto (fun τ : ℝ ↦ C_f * Real.exp (-(w.re / 2 * τ))) atTop (𝓝 0) :=
    ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hhalf))).const_mul C_f).congr
      (fun τ ↦ by simp [Function.comp_apply, neg_mul]) |>.trans (by simp)
  refine (integral_Ioi_of_hasDerivAt_of_tendsto' hd hint (squeeze_zero_norm'
    (eventually_atTop.mpr ⟨0, fun τ (hτ : 0 ≤ τ) ↦ ?_⟩) hlim)).trans (by simp [f])
  dsimp only [f]
  rw [norm_mul, norm_neg, Complex.norm_exp, show (-(w * (τ : ℂ))).re = -(w.re * τ) by simp]
  have htau : τ * ‖w⁻¹‖ ≤ (‖w⁻¹‖ / (w.re / 2)) * Real.exp ((w.re / 2) * τ) :=
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hhalf).mpr
      (by linarith [Real.add_one_le_exp ((w.re / 2) * τ)] :
        τ * (w.re / 2) ≤ Real.exp ((w.re / 2) * τ))) (norm_nonneg w⁻¹)).trans_eq (by ring)
  have h1 := (norm_add_le ((τ : ℂ) * w⁻¹) (w ^ 2)⁻¹).trans_eq
    (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ])
  have h2 := le_mul_of_one_le_right (norm_nonneg (w ^ 2)⁻¹)
    (Real.one_le_exp (mul_nonneg hhalf.le hτ))
  exact (mul_le_mul_of_nonneg_right (by dsimp only [C_f]; linarith :
    ‖(τ : ℂ) * w⁻¹ + (w ^ 2)⁻¹‖ ≤ C_f * Real.exp ((w.re / 2) * τ)) (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma resolvent_twoStep_reg {A : X →ₗ.[ℂ] X} {z p₀ : ℂ}
    (hz : z ∈ A.continuousResolventSet) (hp₀ : p₀ ∈ A.continuousResolventSet) (hne : z ≠ p₀) :
    (A.resolvent z).comp ((A.resolvent p₀).comp (A.resolvent p₀)) -
        (z - p₀)⁻¹ • ((A.resolvent p₀).comp (A.resolvent p₀)) + ((z - p₀) ^ 2)⁻¹ • A.resolvent p₀ =
      ((z - p₀) ^ 2)⁻¹ • A.resolvent z := by
  have hstep1 : ∀ u : X, A.resolvent z (A.resolvent p₀ u) =
      (z - p₀)⁻¹ • A.resolvent p₀ u - (z - p₀)⁻¹ • A.resolvent z u := fun u ↦ by
    have hid := LinearPMap.resolvent_sub_resolvent_apply hz hp₀ u
    rw [show p₀ - z = -(z - p₀) by ring, neg_smul] at hid
    have hmul := congrArg (fun v : X ↦ -((z - p₀)⁻¹ • v)) hid
    rwa [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_sub,
      neg_sub, eq_comm] at hmul
  ext y; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  rw [hstep1 (A.resolvent p₀ y), hstep1 y, smul_sub, smul_smul, smul_smul,
    show (z - p₀)⁻¹ * (z - p₀)⁻¹ = ((z - p₀) ^ 2)⁻¹ by rw [sq, mul_inv_rev]]; abel

variable [CompleteSpace X]

private lemma continuous_complexLinearOperator_comp_resolvent (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {p₀ : ℂ}
    (hp₀ : p₀ ∈ (S.complexGenerator hS).continuousResolventSet) :
    Continuous (fun t : ℝ ↦ (S.complexLinearOperator hS t.toNNReal).comp
      (LinearPMap.resolvent (S.complexGenerator hS) p₀)) := by
  set A := S.complexGenerator hS; set R₀ : X →L[ℂ] X := A.resolvent p₀
  let G : ℝ → X →L[ℂ] X := fun t ↦ (S.complexLinearOperator hS t.toNNReal).comp R₀
  have hGn : ContinuousOn G (Set.Iic 0) := (continuousOn_const (c := R₀)).congr
    fun t (ht : t ≤ 0) ↦ by ext y; simp [G, Real.toNNReal_of_nonpos ht]
  have hGp : ContinuousOn G (Set.Ici 0) := by
    rcases S.existsGrowthBound with ⟨ω₁, M₁, hb⟩
    let Q : X →L[ℂ] X := p₀ • R₀ - ContinuousLinearMap.id ℂ X
    intro t₀ (ht₀ : 0 ≤ t₀); rw [Metric.continuousWithinAt_iff]; intro ε hε
    set K : ℝ := M₁ * Real.exp (max ω₁ 0 * (t₀ + 1)) * ‖Q‖
    have hK_nn : 0 ≤ K := by positivity [hb.one_le]
    refine ⟨min 1 (ε / (K + 1)), lt_min zero_lt_one (div_pos hε (by positivity)),
      fun {t} htn htd ↦ ?_⟩; rw [Real.dist_eq] at htd
    have hdiff : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ t₀ + 1 → ‖G v - G u‖ ≤ K * (v - u) :=
      fun u v hu huv hv ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_nn
        (sub_nonneg.mpr huv)) fun y ↦ by
        have hmem : R₀ y ∈ S.domain := by
          rw [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
          exact LinearPMap.resolvent_mem_domain hp₀ y
        let z : S.domain := ⟨R₀ y, hmem⟩
        have hgen_z :
            S.generator ⟨(z : X), by rw [S.generator_domain]; exact z.property⟩ = Q y := by
          have hc :=
            (S.complexGenerator_apply hS ⟨R₀ y, LinearPMap.resolvent_mem_domain hp₀ y⟩).symm
          dsimp only [A, z] at hc ⊢; rw [hc, LinearPMap.apply_resolvent hp₀ y]; rfl
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le huv
          ((S.realOperator_continuousOn_Ici z).mono fun r hr ↦ hu.trans hr.1)
          (fun r hr ↦ (S.realOperator_hasDerivWithinAt_map_generator z (hu.trans hr.1.le)).mono
            Set.Ioi_subset_Ici_self)
          ((S.continuous_realOperator_apply _).intervalIntegrable (μ := volume) u v)
        rw [hgen_z] at hftc
        rw [show (G v - G u) y = S.realOperator v (z : X) - S.realOperator u (z : X) by
          simp [G, z, S.realOperator_def], ← hftc]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := K * ‖y‖) fun τ hτ ↦ by
          rw [Set.uIoc_of_le huv] at hτ
          exact (((S.realOperator τ).le_opNorm _).trans (mul_le_mul
            (hb.norm_le_mul_exp_max_zero_mul_of_le (hu.trans hτ.1.le) (hτ.2.trans hv))
            (Q.le_opNorm y) (norm_nonneg _) (by positivity [hb.one_le]))).trans_eq
              (by dsimp only [K]; ring)
        rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hint; exact hint.trans_eq (by ring)
    rw [dist_eq_norm]
    have hop : ‖G t - G t₀‖ ≤ K * |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hdiff t₀ t ht₀ hle (by linarith [(abs_lt.mp (htd.trans_le (min_le_left _ _))).2])
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact hdiff t t₀ htn hle (by linarith)
    exact ((hop.trans (by gcongr; linarith : K * |t - t₀| ≤ (K + 1) * |t - t₀|)).trans_lt
      (mul_lt_mul_of_pos_left (htd.trans_le (min_le_right _ _)) (by positivity))).trans_eq
        (mul_div_cancel₀ ε (by positivity))
  rw [continuous_iff_continuousAt]; intro t; rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact hGn.continuousAt (Iic_mem_nhds ht)
  · exact (continuousWithinAt_univ G 0).mp ((Set.Iic_union_Ici (a := (0 : ℝ))) ▸
      (hGn 0 (by simp)).union (hGp 0 (by simp)))
  · exact hGp.continuousAt (Ici_mem_nhds ht)

/-- Twice-regularized semigroup operator family
`F(t) = S_ℂ(t) R(p₀, A)² - e^{p₀ t} R(p₀, A)² + t e^{p₀ t} R(p₀, A)` for regularized
Laplace–Fourier Bromwich inversion. -/
def taylorRegOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (p₀ : ℝ) (t : ℝ) : X →L[ℂ] X :=
  let R₀ : X →L[ℂ] X := LinearPMap.resolvent (S.complexGenerator hS) (p₀ : ℂ)
  (S.complexLinearOperator hS t.toNNReal).comp (R₀.comp R₀) -
    Real.exp (p₀ * t) • (R₀.comp R₀) + (t * Real.exp (p₀ * t)) • R₀

omit [CompleteSpace X] in
/-- Definitional unfolding of `StronglyContinuousSemigroup.taylorRegOp`. -/
theorem taylorRegOp_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (p₀ t : ℝ) :
    S.taylorRegOp hS p₀ t =
      let R₀ : X →L[ℂ] X := LinearPMap.resolvent (S.complexGenerator hS) (p₀ : ℂ)
      (S.complexLinearOperator hS t.toNNReal).comp (R₀.comp R₀) -
        Real.exp (p₀ * t) • (R₀.comp R₀) + (t * Real.exp (p₀ * t)) • R₀ := by
  rfl

/-- Operator-norm continuity of `taylorRegOp S hS p₀` on `ℝ`. -/
theorem continuous_taylorRegOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {p₀ : ℝ} (hp₀ : (p₀ : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) :
    Continuous (S.taylorRegOp hS p₀) := by
  let R₀ : X →L[ℂ] X := LinearPMap.resolvent (S.complexGenerator hS) (p₀ : ℂ)
  let Rc : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) := (ContinuousLinearMap.compL ℂ X X X).flip R₀
  exact (((Rc.continuous.comp (S.continuous_complexLinearOperator_comp_resolvent hS hp₀)).congr
    fun _ ↦ rfl).sub ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (p₀ * t)).smul
      continuous_const)).add
        ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (p₀ * t)).smul continuous_const)

/-- Vertical Bromwich integral representation of `taylorRegOp S hS p₀ t` for `t > 0`. -/
theorem taylorRegOp_eq_vertical_integral (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {ω₁ M₁ p₀ : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hp₀_gt : ω₁ < p₀)
    {t : ℝ} (ht : 0 < t) :
    S.taylorRegOp hS p₀ t = ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ s : ℝ,
      Complex.exp ((((p₀ + 1 : ℝ) : ℂ) + (s : ℂ) * Complex.I) * (t : ℂ)) •
        (((((p₀ + 1 : ℝ) : ℂ) + (s : ℂ) * Complex.I - (p₀ : ℂ)) ^ 2)⁻¹ •
          LinearPMap.resolvent (S.complexGenerator hS)
            (((p₀ + 1 : ℝ) : ℂ) + (s : ℂ) * Complex.I)) := by
  set A := S.complexGenerator hS; set b : ℝ := p₀ + 1
  have hb_gt : ω₁ < b := by dsimp only [b]; linarith
  have hp₀_mem : (p₀ : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp [hp₀_gt])
  set R₀ : X →L[ℂ] X := A.resolvent (p₀ : ℂ); let F : ℝ → X →L[ℂ] X := S.taylorRegOp hS p₀
  let zF : ℝ → ℂ := fun v ↦ (b : ℂ) + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I
  have hSc_cont : Continuous (fun τ : ℝ ↦
      (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀)) :=
    (((ContinuousLinearMap.compL ℂ X X X).flip R₀).continuous.comp
      (S.continuous_complexLinearOperator_comp_resolvent hS hp₀_mem)).congr fun _ ↦ rfl
  have hSc_norm : ∀ τ : ℝ, 0 < τ → ‖(S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀)‖ ≤
      M₁ * Real.exp (ω₁ * τ) * ‖R₀.comp R₀‖ := fun τ hτ ↦ by
    have h1 := ContinuousLinearMap.opNorm_comp_le (S.complexLinearOperator hS τ.toNNReal)
      (R₀.comp R₀)
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (S.complexLinearOperator hS _),
      S.complexLinearOperator_restrictScalars, ← S.realOperator_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hb.bound τ hτ.le) (norm_nonneg _))
  have hi1_op : ∀ z : ℂ, z.re = b → IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(z * (τ : ℂ))) •
      (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀)) (Set.Ioi 0) := fun z hz ↦
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr hb_gt)) 0).const_mul
      (M₁ * ‖R₀.comp R₀‖)).mono'
      ((((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-(z * (τ : ℂ)))).smul
        hSc_cont).continuousOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ by
        rw [norm_smul, Complex.norm_exp, show (-(z * (τ : ℂ))).re = -(b * τ) by simp [hz]]
        exact (mul_le_mul_of_nonneg_left (hSc_norm τ hτ) (Real.exp_nonneg _)).trans_eq
          (by rw [show -(b - ω₁) * τ = -(b * τ) + ω₁ * τ by ring, Real.exp_add]; ring))
  have hi2_op : ∀ z : ℂ, z.re = b → IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-((z - (p₀ : ℂ)) * (τ : ℂ))) • (R₀.comp R₀)) (Set.Ioi 0) := fun z hz ↦
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
      ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (-((z - (p₀ : ℂ)) * (τ : ℂ)))).continuousOn.aestronglyMeasurable
          measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ _ ↦ by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp [hz, b]))).smul_const _
  have hi3_op : ∀ z : ℂ, z.re = b → IntegrableOn (fun τ : ℝ ↦
      ((τ : ℂ) * Complex.exp (-((z - (p₀ : ℂ)) * (τ : ℂ)))) • R₀) (Set.Ioi 0) := fun z hz ↦
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one).mono'
      ((by fun_prop : Continuous fun τ : ℝ ↦
        (τ : ℂ) * Complex.exp (-((z - (p₀ : ℂ)) * (τ : ℂ)))).continuousOn.aestronglyMeasurable
          measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, Complex.norm_exp, pow_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp [hz, b])) hτ.le)).smul_const _
  have hF_decomp : ∀ (z : ℂ) (τ : ℝ), Complex.exp (-(z * (τ : ℂ))) • F τ =
      Complex.exp (-(z * (τ : ℂ))) • (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀) -
        Complex.exp (-((z - (p₀ : ℂ)) * (τ : ℂ))) • (R₀.comp R₀) +
        ((τ : ℂ) * Complex.exp (-((z - (p₀ : ℂ)) * (τ : ℂ)))) • R₀ := fun z τ ↦ by
    dsimp only [F, taylorRegOp]; rw [smul_add, smul_sub]; congr 1
    · congr 1; rw [← Complex.coe_smul (Real.exp (p₀ * τ)), Complex.ofReal_exp, smul_smul,
        ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [← Complex.coe_smul (τ * Real.exp (p₀ * τ)), Complex.ofReal_mul, Complex.ofReal_exp,
        smul_smul, mul_left_comm, ← Complex.exp_add]; congr 3; push_cast; ring
  let Ψ : ℝ → X →L[ℂ] X :=
    Set.indicator (Set.Ioi (0 : ℝ)) (fun τ ↦ Complex.exp (-((b : ℂ) * (τ : ℂ))) • F τ)
  have hΨ_int : Integrable Ψ := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((((hi1_op (b : ℂ) (by simp)).sub (hi2_op (b : ℂ) (by simp))).add
      (hi3_op (b : ℂ) (by simp))).congr_fun (fun τ _ ↦ (hF_decomp (b : ℂ) τ).symm)
        measurableSet_Ioi)
  have hFΨ_eq : ∀ v : ℝ, 𝓕 Ψ v = (((zF v - (p₀ : ℂ)) ^ 2)⁻¹ • A.resolvent (zF v)) := fun v ↦ by
    have hz_re : (zF v).re = b := by simp [zF]
    have hz_mem : zF v ∈ A.continuousResolventSet :=
      S.mem_continuousResolventSet_complexGenerator hS hb (by rw [hz_re]; exact hb_gt)
    have hz_ne : zF v ≠ (p₀ : ℂ) := fun heq ↦ by
      have := congrArg Complex.re heq; simp [zF, b] at this
    have hw_re : 0 < (zF v - (p₀ : ℂ)).re := by simp [zF, b]
    have hstep1 : 𝓕 Ψ v = ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-(zF v * (τ : ℂ))) • F τ := by
      rw [Real.fourier_eq', ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun τ ↦ ?_); by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
      · simp only [Ψ, Set.indicator_of_mem hτ, RCLike.inner_apply, conj_trivial, smul_smul,
          ← Complex.exp_add]; congr 2; dsimp only [zF]; push_cast; ring
      · simp [Ψ, hτ]
    have hi12 : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(zF v * (τ : ℂ))) •
          (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀) -
        Complex.exp (-((zF v - (p₀ : ℂ)) * (τ : ℂ))) • (R₀.comp R₀)) (Set.Ioi (0 : ℝ)) :=
      (hi1_op (zF v) hz_re).sub (hi2_op (zF v) hz_re)
    have hadd_eq : ∫ τ in Set.Ioi (0 : ℝ), (Complex.exp (-(zF v * (τ : ℂ))) •
          (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀) -
          Complex.exp (-((zF v - (p₀ : ℂ)) * (τ : ℂ))) • (R₀.comp R₀) +
          ((τ : ℂ) * Complex.exp (-((zF v - (p₀ : ℂ)) * (τ : ℂ)))) • R₀) =
        (∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-(zF v * (τ : ℂ))) •
          (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀) -
          Complex.exp (-((zF v - (p₀ : ℂ)) * (τ : ℂ))) • (R₀.comp R₀)) +
        (∫ τ in Set.Ioi (0 : ℝ),
          ((τ : ℂ) * Complex.exp (-((zF v - (p₀ : ℂ)) * (τ : ℂ)))) • R₀) :=
      MeasureTheory.integral_add hi12 (hi3_op (zF v) hz_re)
    have hsub_eq : ∫ τ in Set.Ioi (0 : ℝ), (Complex.exp (-(zF v * (τ : ℂ))) •
          (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀) -
          Complex.exp (-((zF v - (p₀ : ℂ)) * (τ : ℂ))) • (R₀.comp R₀)) =
        (∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-(zF v * (τ : ℂ))) •
          (S.complexLinearOperator hS τ.toNNReal).comp (R₀.comp R₀)) -
        (∫ τ in Set.Ioi (0 : ℝ),
          Complex.exp (-((zF v - (p₀ : ℂ)) * (τ : ℂ))) • (R₀.comp R₀)) :=
      MeasureTheory.integral_sub (hi1_op (zF v) hz_re) (hi2_op (zF v) hz_re)
    rw [hstep1, ← resolvent_twoStep_reg hz_mem hp₀_mem hz_ne,
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ hF_decomp (zF v) τ,
      hadd_eq, hsub_eq, integral_smul_const, integral_smul_const,
      integral_Ioi_cexp_neg_mul hw_re, integral_Ioi_mul_cexp_neg_mul hw_re]
    congr 2; ext y
    rw [ContinuousLinearMap.integral_apply (hi1_op (zF v) hz_re) y, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      S.resolvent_complexGenerator_apply hS hb (by rw [hz_re]; exact hb_gt) (R₀ (R₀ y))]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      simp [S.complexLinearOperator_apply hS, S.realOperator_def]
  have hFΨ_int : Integrable (𝓕 Ψ) := by
    have hcF : Continuous (fun v : ℝ ↦ ((zF v - (p₀ : ℂ)) ^ 2)⁻¹) :=
      Continuous.inv₀ (f := fun v : ℝ ↦ (zF v - (p₀ : ℂ)) ^ 2) (by fun_prop) fun v ↦
        pow_ne_zero 2 fun heq ↦ by have := congrArg Complex.re heq; simp [zF, b] at this
    have hAF : Continuous (fun v : ℝ ↦ A.resolvent (zF v)) := continuousOn_univ.mp
      ((LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp
        (by fun_prop : Continuous zF).continuousOn fun v _ ↦
          S.mem_continuousResolventSet_complexGenerator hS hb (by simp [zF, hb_gt]))
    refine ((integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0))
        |>.const_mul (M₁ / (b - ω₁))).mono'
        ((hcF.smul hAF).congr fun v ↦ (hFΨ_eq v).symm).aestronglyMeasurable (.of_forall fun v ↦ ?_)
    rw [hFΨ_eq v, norm_smul, norm_inv, norm_pow,
      show zF v - (p₀ : ℂ) = 1 + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I by
        dsimp only [zF, b]; push_cast; ring,
      show ‖(1 : ℂ) + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 + (2 * Real.pi * v) ^ 2 by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
    have hres_le :=
      S.norm_resolvent_complexGenerator_le hS hb (lambda := zF v) (by simp [zF, hb_gt])
    simp only [zF, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at hres_le
    exact (mul_le_mul_of_nonneg_left hres_le (by positivity)).trans_eq (mul_comm _ _)
  have hinv := hΨ_int.fourierInv_fourier_eq hFΨ_int
    ((((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-((b : ℂ) * (τ : ℂ)))).smul
      (S.continuous_taylorRegOp hS hp₀_mem)).continuousAt).congr
        (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; simp [Ψ, F, hτ]))
  rw [show Ψ t = Complex.exp (-((b : ℂ) * (t : ℂ))) • F t by simp [Ψ, ht],
    Real.fourierInv_eq'] at hinv
  let g_vert : ℝ → X →L[ℂ] X := fun s ↦ Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I) •
    ((((b : ℂ) + (s : ℂ) * Complex.I - (p₀ : ℂ)) ^ 2)⁻¹ •
      A.resolvent ((b : ℂ) + (s : ℂ) * Complex.I))
  have hscaled : ∫ v : ℝ,
      Complex.exp (((2 * Real.pi * ⟪v, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 Ψ v =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ s : ℝ, g_vert s := by
    have hfun : (fun v : ℝ ↦
        Complex.exp (((2 * Real.pi * ⟪v, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 Ψ v) =
        fun v : ℝ ↦ g_vert (2 * Real.pi * v) := by
      ext v : 1; dsimp only [g_vert, zF]; rw [hFΨ_eq v, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    rw [hfun, Measure.integral_comp_mul_left g_vert (2 * Real.pi),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)), ← Complex.coe_smul,
      Complex.ofReal_inv]
  rw [hscaled] at hinv; have hmul := congrArg (Complex.exp ((b : ℂ) * (t : ℂ)) • ·) hinv.symm
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul,
    smul_comm (Complex.exp ((b : ℂ) * (t : ℂ))), ← MeasureTheory.integral_smul] at hmul
  exact hmul.trans (congrArg _ (integral_congr_ae (.of_forall fun s ↦ by
    dsimp only [g_vert]; rw [smul_smul, ← Complex.exp_add]; congr 2; ring)))

end RegularizedFourierInversion

/-! ### 3. Fubini–FTC Homotopy, Parametric Differentiation, and Recovery of `S(t)` -/

section HomotopyAndDifferentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma iteratedDeriv_and_contDiffOn_of_hasDerivAt {J : ℕ → ℝ → E}
    (hderiv : ∀ n : ℕ, ∀ t > (0 : ℝ), HasDerivAt (J n) (J (n + 1) t) t) :
    (∀ n : ℕ, ∀ t > (0 : ℝ), iteratedDeriv n (J 0) t = J n t) ∧
      ContDiffOn ℝ ∞ (J 0) (Set.Ioi 0) := by
  refine ⟨fun n ↦ ?_, contDiffOn_infty.mpr fun m ↦ ?_⟩
  · induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht; have hev : iteratedDeriv n (J 0) =ᶠ[𝓝 t] J n := by
        filter_upwards [Ioi_mem_nhds ht] with u hu; exact ih u hu
      rw [iteratedDeriv_succ, hev.deriv_eq, (hderiv n t ht).deriv]
  · suffices ∀ n : ℕ, ContDiffOn ℝ m (J n) (Set.Ioi 0) from this 0
    induction m with
    | zero =>
      intro n; rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht ↦ (hderiv n t ht).continuousAt.continuousWithinAt
    | succ m ihm =>
      intro n; rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun t ht ↦ (hderiv n t ht).differentiableAt.differentiableWithinAt, by simp,
        (ihm (n + 1)).congr fun t ht ↦ (hderiv n t ht).deriv⟩

private lemma integrableOn_exp_neg_rpow_Ioi {μ a B₁ : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hB₁ : 0 ≤ B₁) : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a * s ^ μ))) (Set.Ioi B₁) :=
  ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := μ) (s := 0) (b := a) (by norm_num) hμ ha).congr_fun
    (fun s _ ↦ by simp [neg_mul]) measurableSet_Ioi).mono_set (Set.Ioi_subset_Ioi hB₁)

private lemma norm_intervalIntegral_cexp_smul_le {z : ℝ → ℂ} {W : ℝ → E}
    {a b Z M_r R_m t t_max : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) (ht_le : t ≤ t_max) (hR : 0 ≤ R_m)
    (hz_norm : ∀ s ∈ Set.Icc a b, ‖z s‖ ≤ Z) (hre_le : ∀ s ∈ Set.Icc a b, (z s).re ≤ R_m)
    (hW_norm : ∀ s ∈ Set.Icc a b, ‖W s‖ ≤ M_r) (n : ℕ) :
    ‖∫ s in a..b, ((z s) ^ n * Complex.exp (z s * (t : ℂ))) • W s‖ ≤
      Real.exp (R_m * t_max) * M_r * (b - a) * Z ^ n := by
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ ((z s) ^ n * Complex.exp (z s * (t : ℂ))) • W s) (a := a) (b := b)
    (C := Real.exp (R_m * t_max) * M_r * Z ^ n) fun s hs ↦ by
      rw [Set.uIoc_of_le hab] at hs; have hcc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs
      have hZn : 0 ≤ Z := (norm_nonneg _).trans (hz_norm s hcc)
      rw [norm_smul, norm_mul, norm_pow, Complex.norm_exp,
        show (z s * (t : ℂ)).re = (z s).re * t by simp]
      exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz_norm s hcc) n)
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (hre_le s hcc) ht).trans
          (mul_le_mul_of_nonneg_left ht_le hR)))
        (Real.exp_nonneg _) (pow_nonneg hZn n)) (hW_norm s hcc) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hZn n) (Real.exp_nonneg _))).trans_eq (by ring)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hint; exact hint.trans_eq (by ring)

private lemma cauchy_homotopy_rpow_band [CompleteSpace E] {g : ℂ → E} {μ c₀ b B₁ R σ : ℝ}
    (hB₁ : 0 < B₁) (hBR : B₁ ≤ R)
    (hg : ∀ τ ∈ Set.Icc B₁ R, ∀ θ ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ g
      ((((1 - θ) * (-(c₀ * τ ^ μ)) + θ * b : ℝ) : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I)) :
    (∫ τ in B₁..R, ((σ : ℂ) * Complex.I) • g ((b : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I)) -
        (∫ τ in B₁..R, (((-(c₀ * μ * τ ^ (μ - 1)) : ℝ) : ℂ) + (σ : ℂ) * Complex.I) •
          g (((-(c₀ * τ ^ μ) : ℝ) : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I)) =
      (∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (-(c₀ * B₁ ^ μ))..b, g ((u : ℂ) + ((σ * B₁ : ℝ) : ℂ) * Complex.I)) := by
  let Φ : ℝ → ℝ → ℂ := fun θ τ ↦
    (((1 - θ) * (-(c₀ * τ ^ μ)) + θ * b : ℝ) : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I
  let Φθ : ℝ → ℂ := fun τ ↦ ((b + c₀ * τ ^ μ : ℝ) : ℂ)
  let Φτ : ℝ → ℝ → ℂ := fun θ τ ↦
    ((((1 - θ) * (-(c₀ * μ * τ ^ (μ - 1))) : ℝ) : ℂ) + (σ : ℂ) * Complex.I)
  let H : ℝ → ℝ → E := fun θ τ ↦
    (Φθ τ * Φτ θ τ) • deriv g (Φ θ τ) + ((c₀ * μ * τ ^ (μ - 1) : ℝ) : ℂ) • g (Φ θ τ)
  let S₀ : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc B₁ R
  have hp_rpow : ∀ α : ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ α) S₀ := fun α ↦
    ContinuousOn.rpow_const continuousOn_snd fun p hp ↦ Or.inl (hB₁.trans_le hp.2.1).ne'
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) S₀ :=
    (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.sub continuousOn_fst).mul
      ((continuousOn_const.mul (hp_rpow μ)).neg)).add
        (continuousOn_fst.mul continuousOn_const))).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul continuousOn_snd)).mul continuousOn_const)
  have hΦτ_cont : ContinuousOn (Function.uncurry Φτ) S₀ :=
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).mul
      ((continuousOn_const.mul (hp_rpow (μ - 1))).neg))).add continuousOn_const
  have hΦθ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φθ p.2) S₀ :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.add (continuousOn_const.mul (hp_rpow μ)))
  have hg_an : ∀ p ∈ S₀, AnalyticAt ℂ g (Φ p.1 p.2) := fun p hp ↦ hg p.2 hp.2 p.1 hp.1
  have hgΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g (Φ p.1 p.2)) S₀ := fun p hp ↦
    (hg_an p hp).continuousAt.comp_continuousWithinAt (f := Function.uncurry Φ) (hΦ_cont p hp)
  have hdgΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv g (Φ p.1 p.2)) S₀ := fun p hp ↦
    (hg_an p hp).deriv.continuousAt.comp_continuousWithinAt (f := Function.uncurry Φ)
      (hΦ_cont p hp)
  have hH_cont : ContinuousOn (Function.uncurry H) S₀ :=
    ((hΦθ_cont.mul hΦτ_cont).smul hdgΦ_cont).add ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (hp_rpow (μ - 1)))).smul hgΦ_cont)
  have hH_int : Integrable (Function.uncurry H)
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc B₁ R))) := by
    rw [Measure.prod_restrict]; exact (hH_cont.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
        Set.Ioc_subset_Icc_self)
  have hrow : ∀ τ ∈ Set.Icc B₁ R, ∫ θ in Set.Ioc (0 : ℝ) 1, H θ τ =
      ((σ : ℂ) * Complex.I) • g ((b : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I) -
        (((-(c₀ * μ * τ ^ (μ - 1)) : ℝ) : ℂ) + (σ : ℂ) * Complex.I) •
          g (((-(c₀ * τ ^ μ) : ℝ) : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I) := fun τ hτ ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Φτ s τ • g (Φ s τ)) (H θ τ) θ := fun θ hθ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hθ
      have h1m : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) θ :=
        ((hasDerivAt_id θ).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ Φτ s τ) (((c₀ * μ * τ ^ (μ - 1) : ℝ) : ℂ)) θ :=
        (((h1m.mul_const (-(c₀ * μ * τ ^ (μ - 1)))).congr_deriv
          (by ring : -1 * -(c₀ * μ * τ ^ (μ - 1)) = c₀ * μ * τ ^ (μ - 1))).ofReal_comp.add_const
          ((σ : ℂ) * Complex.I)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
      have hdΦ : HasDerivAt (fun s : ℝ ↦ Φ s τ) (Φθ τ) θ := by
        have h := ((h1m.mul_const (-(c₀ * τ ^ μ))).add
          ((hasDerivAt_id θ).mul_const b)).ofReal_comp.add_const (((σ * τ : ℝ) : ℂ) * Complex.I)
        refine (h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
        dsimp only [Φθ]; push_cast; ring
      refine (hd1.smul (((hg_an (θ, τ) ⟨hθ, hτ⟩).differentiableAt.hasDerivAt.scomp θ
        hdΦ))).congr_deriv ?_
      dsimp only [H, Function.comp_apply]; rw [smul_smul, mul_comm (Φτ θ τ) (Φθ τ), add_comm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun θ hθ ↦ ⟨hθ, hτ⟩).intervalIntegrable_of_Icc zero_le_one)]; simp [Φ, Φτ]
  have hcol : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∫ τ in Set.Ioc B₁ R, H θ τ = Φθ R • g (Φ θ R) - Φθ B₁ • g (Φ θ B₁) := fun θ hθ ↦ by
    rw [← intervalIntegral.integral_of_le hBR]
    have hd : ∀ τ ∈ Set.uIcc B₁ R,
        HasDerivAt (fun s : ℝ ↦ Φθ s • g (Φ θ s)) (H θ τ) τ := fun τ hτ ↦ by
      rw [Set.uIcc_of_le hBR] at hτ
      have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ μ) (μ * τ ^ (μ - 1)) τ := by
        simpa using Real.hasDerivAt_rpow_const (p := μ) (x := τ) (Or.inl (hB₁.trans_le hτ.1).ne')
      have hd1 : HasDerivAt (fun s : ℝ ↦ Φθ s) (((c₀ * μ * τ ^ (μ - 1) : ℝ) : ℂ)) τ := by
        simpa [Φθ, mul_assoc] using ((hrpow.const_mul c₀).const_add b).ofReal_comp
      have hdΦ : HasDerivAt (fun s : ℝ ↦ Φ θ s) (Φτ θ τ) τ :=
        ((((((hrpow.const_mul c₀).neg.const_mul (1 - θ)).add_const (θ * b)).congr_deriv
          (by ring : (1 - θ) * -(c₀ * (μ * τ ^ (μ - 1))) =
            (1 - θ) * -(c₀ * μ * τ ^ (μ - 1)))).ofReal_comp).add
          (by simpa using ((hasDerivAt_id τ).const_mul σ).ofReal_comp.mul_const Complex.I :
            HasDerivAt (fun s : ℝ ↦ ((σ * s : ℝ) : ℂ) * Complex.I)
              ((σ : ℂ) * Complex.I) τ)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
                dsimp only [Φ]; rfl)
      refine (hd1.smul (((hg_an (θ, τ) ⟨hθ, hτ⟩).differentiableAt.hasDerivAt.scomp τ
        hdΦ))).congr_deriv ?_; dsimp only [H, Function.comp_apply]; rw [smul_smul, add_comm]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hθ, hτ⟩).intervalIntegrable_of_Icc hBR)
  have hlhs : ∫ τ in Set.Ioc B₁ R, ∫ θ in Set.Ioc (0 : ℝ) 1, H θ τ =
      (∫ τ in B₁..R, ((σ : ℂ) * Complex.I) • g ((b : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I)) -
        (∫ τ in B₁..R, (((-(c₀ * μ * τ ^ (μ - 1)) : ℝ) : ℂ) + (σ : ℂ) * Complex.I) •
          g (((-(c₀ * τ ^ μ) : ℝ) : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ hrow τ (Set.Ioc_subset_Icc_self hτ),
      ← intervalIntegral.integral_of_le hBR, intervalIntegral.integral_sub]
    · exact ((continuousOn_const (c := (σ : ℂ) * Complex.I)).smul
        (hgΦ_cont.comp ((continuous_const (y := (1 : ℝ))).prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨⟨zero_le_one, le_rfl⟩, hτ⟩)).congr (fun τ _ ↦ by simp [Φ])
        |>.intervalIntegrable_of_Icc hBR
    · exact ((hΦτ_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩).smul
        (hgΦ_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩)).congr (fun τ _ ↦ by simp [Φ, Φτ])
        |>.intervalIntegrable_of_Icc hBR
  have hrhs_aff : ∀ τ ∈ Set.Icc B₁ R, ∫ θ in (0 : ℝ)..1, Φθ τ • g (Φ θ τ) =
      ∫ u in (-(c₀ * τ ^ μ))..b, g ((u : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I) := fun τ _ ↦ by
    rcases eq_or_ne (b + c₀ * τ ^ μ) 0 with hzero | hne
    · simp [Φθ, show b = -(c₀ * τ ^ μ) by linarith]
    · have hrew : (fun θ : ℝ ↦ Φθ τ • g (Φ θ τ)) = fun θ : ℝ ↦ (b + c₀ * τ ^ μ) •
          (fun u : ℝ ↦ g ((u : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I))
            ((b + c₀ * τ ^ μ) * θ + (-(c₀ * τ ^ μ))) := by
        ext θ; dsimp only [Φ, Φθ]; rw [Complex.coe_smul]; congr 2; push_cast; ring
      rw [hrew, intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_add
        (f := fun u : ℝ ↦ g ((u : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I)) hne]
      simp [smul_smul, mul_inv_cancel₀ hne]
  have hrhs : ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ τ in Set.Ioc B₁ R, H θ τ =
      (∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (-(c₀ * B₁ ^ μ))..b, g ((u : ℂ) + ((σ * B₁ : ℝ) : ℂ) * Complex.I)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ hcol θ (Set.Ioc_subset_Icc_self hθ),
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub,
      hrhs_aff R ⟨hBR, le_rfl⟩, hrhs_aff B₁ ⟨le_rfl, hBR⟩]
    · exact (continuousOn_const.smul
        (hgΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun θ hθ ↦ ⟨hθ, ⟨hBR, le_rfl⟩⟩)).intervalIntegrable_of_Icc zero_le_one
    · exact (continuousOn_const.smul
        (hgΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun θ hθ ↦ ⟨hθ, ⟨le_rfl, hBR⟩⟩)).intervalIntegrable_of_Icc zero_le_one
  exact hlhs.symm.trans ((MeasureTheory.integral_integral_swap hH_int).symm.trans hrhs)

private lemma pow_mul_exp_neg_two_mul_rpow_le {μ a s : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hs : 1 ≤ s) (n : ℕ) :
    s ^ n * Real.exp (-2 * a * s ^ μ) ≤
      (((Nat.floor ((n : ℝ) / μ) + 1).factorial : ℝ) / a ^ (Nat.floor ((n : ℝ) / μ) + 1)) *
        Real.exp (-a * s ^ μ) := by
  set k : ℕ := Nat.floor ((n : ℝ) / μ) + 1; have hsp : 0 < s := zero_lt_one.trans_le hs
  have hpow : s ^ n ≤ (s ^ μ) ^ k := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_natCast (s ^ μ) k, ← Real.rpow_mul hsp.le]
    exact Real.rpow_le_rpow_of_exponent_le hs
      (by linarith [(div_lt_iff₀ hμ).mp (by exact_mod_cast Nat.lt_floor_add_one ((n : ℝ) / μ))])
  have hexp := Real.pow_div_factorial_le_exp (x := a * s ^ μ)
    (mul_nonneg ha.le (Real.rpow_nonneg hsp.le μ)) k; rw [mul_pow] at hexp
  have hsmu : (s ^ μ) ^ k ≤ ((k.factorial : ℝ) / a ^ k) * Real.exp (a * s ^ μ) :=
    ((le_div_iff₀' (pow_pos ha k)).mpr
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (hpow.trans hsmu) (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma norm_cexp_smul_le_Ioi {z : ℝ → ℂ} {W : ℝ → E} {μ c₀ B₁ K t₀ t s : ℝ} (hμ : 0 < μ)
    (hc₀ : 0 < c₀) (hB₁ : 1 ≤ B₁) (hK : 0 ≤ K) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hs : B₁ < s)
    (hz_re : (z s).re ≤ -(c₀ * s ^ μ)) (hz_norm : ‖z s‖ ≤ K * s) (hW_norm : ‖W s‖ ≤ K) (n : ℕ) :
    ‖((z s) ^ n * Complex.exp (z s * (t : ℂ))) • W s‖ ≤ (K * (K ^ n *
      (((Nat.floor ((n : ℝ) / μ) + 1).factorial : ℝ) / ((c₀ * t₀) / 2) ^
        (Nat.floor ((n : ℝ) / μ) + 1)))) * Real.exp (-(((c₀ * t₀) / 2) * s ^ μ)) := by
  set a : ℝ := (c₀ * t₀) / 2; have hs1 : 1 ≤ s := hB₁.trans hs.le
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_exp]
  have hre : (z s * (t : ℂ)).re ≤ -2 * a * s ^ μ := by
    have hneg : (z s).re ≤ 0 := hz_re.trans (neg_nonpos.mpr
      (mul_nonneg hc₀.le (Real.rpow_nonneg (zero_le_one.trans hs1) μ)))
    rw [show (z s * (t : ℂ)).re = (z s).re * t by simp]; dsimp only [a]; nlinarith
  have hzn : ‖z s‖ ^ n ≤ K ^ n * s ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz_norm n
  exact ((mul_le_mul (mul_le_mul hzn (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _)
    (by positivity)) hW_norm (norm_nonneg _) (by positivity)).trans_eq (by ring :
      (K ^ n * s ^ n) * Real.exp (-2 * a * s ^ μ) * K =
        K * K ^ n * (s ^ n * Real.exp (-2 * a * s ^ μ)))).trans
    ((mul_le_mul_of_nonneg_left (pow_mul_exp_neg_two_mul_rpow_le hμ (by positivity) hs1 n)
      (by positivity)).trans_eq (by rw [neg_mul]; ring))

private lemma hasDerivAt_setIntegral_cexp_smul {z : ℝ → ℂ} {W : ℝ → E} {S_set : Set ℝ}
    (hS_m : MeasurableSet S_set) (hzm : AEStronglyMeasurable z (volume.restrict S_set))
    (hWm : AEStronglyMeasurable W (volume.restrict S_set))
    (hint₀ : ∀ n : ℕ, ∀ t > (0 : ℝ),
      IntegrableOn (fun s ↦ ((z s) ^ n * Complex.exp (z s * (t : ℂ))) • W s) S_set)
    (hbdd : ∀ n : ℕ, ∀ t > (0 : ℝ), ∃ S₀ ∈ 𝓝 t, ∃ bound : ℝ → ℝ, IntegrableOn bound S_set ∧
      ∀ᵐ s ∂volume.restrict S_set, ∀ u ∈ S₀,
        ‖((z s) ^ (n + 1) * Complex.exp (z s * (u : ℂ))) • W s‖ ≤ bound s) :
    ∀ n : ℕ, ∀ t > (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ ∫ s in S_set, ((z s) ^ n * Complex.exp (z s * (u : ℂ))) • W s)
        (∫ s in S_set, ((z s) ^ (n + 1) * Complex.exp (z s * (t : ℂ))) • W s) t := by
  intro n t ht; obtain ⟨S₀, hS₀, bound, hbi, hble⟩ := hbdd n t ht
  have hmeas : ∀ (k : ℕ) (u : ℝ),
      AEStronglyMeasurable (fun s ↦ ((z s) ^ k * Complex.exp (z s * (u : ℂ))) • W s)
        (volume.restrict S_set) := fun k u ↦
    ((hzm.pow k).mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (hzm.mul_const (u : ℂ)))).smul hWm
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (x₀ := t)
    (μ := volume.restrict S_set) (F := fun u s ↦ ((z s) ^ n * Complex.exp (z s * (u : ℂ))) • W s)
    (F' := fun u s ↦ ((z s) ^ (n + 1) * Complex.exp (z s * (u : ℂ))) • W s)
    hS₀ (.of_forall (hmeas n)) (hint₀ n t ht) (hmeas (n + 1) t) hble hbi
    ((ae_restrict_mem hS_m).mono fun s _ u _ ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (z s * (r : ℂ)))
          (Complex.exp (z s * (u : ℂ)) * z s) u :=
        (((hasDerivAt_id u).ofReal_comp.const_mul (z s)).cexp).congr_deriv (by simp)
      refine ((hexp.const_mul ((z s) ^ n)).smul_const (W s)).congr_deriv ?_
      rw [pow_succ]; congr 1; ring)).2

private lemma integrableOn_and_norm_le_Ioi_cexp_smul {z : ℝ → ℂ} {W : ℝ → E}
    {μ c₀ B₁ K t₀ t : ℝ} (hμ : 0 < μ) (hc₀ : 0 < c₀) (hB₁ : 1 ≤ B₁) (hK : 0 ≤ K)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hz_cont : ContinuousOn z (Set.Ioi B₁))
    (hW_cont : ContinuousOn W (Set.Ioi B₁)) (hz_re : ∀ s ∈ Set.Ioi B₁, (z s).re ≤ -(c₀ * s ^ μ))
    (hz_norm : ∀ s ∈ Set.Ioi B₁, ‖z s‖ ≤ K * s) (hW_norm : ∀ s ∈ Set.Ioi B₁, ‖W s‖ ≤ K) (n : ℕ) :
    IntegrableOn (fun s ↦ ((z s) ^ n * Complex.exp (z s * (t : ℂ))) • W s) (Set.Ioi B₁) ∧
      ‖∫ s in Set.Ioi B₁, ((z s) ^ n * Complex.exp (z s * (t : ℂ))) • W s‖ ≤
        K * (∫ s in Set.Ioi B₁, Real.exp (-(((c₀ * t₀) / 2) * s ^ μ))) *
          (K ^ n * (((Nat.floor ((n : ℝ) / μ) + 1).factorial : ℝ) /
            ((c₀ * t₀) / 2) ^ (Nat.floor ((n : ℝ) / μ) + 1))) := by
  set a : ℝ := (c₀ * t₀) / 2; set k : ℕ := Nat.floor ((n : ℝ) / μ) + 1
  have hexp := integrableOn_exp_neg_rpow_Ioi hμ (by positivity : 0 < a) (zero_le_one.trans hB₁)
  have hpt : ∀ s ∈ Set.Ioi B₁, ‖((z s) ^ n * Complex.exp (z s * (t : ℂ))) • W s‖ ≤
      (K * (K ^ n * ((k.factorial : ℝ) / a ^ k))) * Real.exp (-(a * s ^ μ)) := fun s hs ↦
    norm_cexp_smul_le_Ioi hμ hc₀ hB₁ hK ht₀ ht hs (hz_re s hs) (hz_norm s hs) (hW_norm s hs) n
  refine ⟨(hexp.const_mul _).mono' ((((hz_cont.pow n).mul
    (Complex.continuous_exp.comp_continuousOn (hz_cont.mul continuousOn_const))).smul
      hW_cont).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono hpt), ?_⟩
  have hn := MeasureTheory.norm_integral_le_of_norm_le (hexp.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono hpt)
  rw [MeasureTheory.integral_const_mul] at hn; exact hn.trans_eq (by ring)

private lemma hasDerivAt_integral_Ioi_cexp_smul {z : ℝ → ℂ} {W : ℝ → E}
    {μ c₀ B₁ K : ℝ} (hμ : 0 < μ) (hc₀ : 0 < c₀) (hB₁ : 1 ≤ B₁) (hK : 0 ≤ K)
    (hz_cont : ContinuousOn z (Set.Ioi B₁)) (hW_cont : ContinuousOn W (Set.Ioi B₁))
    (hz_re : ∀ s ∈ Set.Ioi B₁, (z s).re ≤ -(c₀ * s ^ μ))
    (hz_norm : ∀ s ∈ Set.Ioi B₁, ‖z s‖ ≤ K * s) (hW_norm : ∀ s ∈ Set.Ioi B₁, ‖W s‖ ≤ K) :
    ∀ n : ℕ, ∀ t > (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ ∫ s in Set.Ioi B₁, ((z s) ^ n * Complex.exp (z s * (u : ℂ))) • W s)
        (∫ s in Set.Ioi B₁, ((z s) ^ (n + 1) * Complex.exp (z s * (t : ℂ))) • W s) t :=
  hasDerivAt_setIntegral_cexp_smul measurableSet_Ioi
    (hz_cont.aestronglyMeasurable measurableSet_Ioi)
    (hW_cont.aestronglyMeasurable measurableSet_Ioi)
    (fun n t ht ↦ (integrableOn_and_norm_le_Ioi_cexp_smul hμ hc₀ hB₁ hK ht le_rfl hz_cont hW_cont
      hz_re hz_norm hW_norm n).1)
    fun n t ht ↦ ⟨Set.Ioi (t / 2), Ioi_mem_nhds (half_lt_self ht), _,
      (integrableOn_exp_neg_rpow_Ioi hμ (by positivity) (zero_le_one.trans hB₁)).const_mul _,
      (ae_restrict_mem measurableSet_Ioi).mono fun s hs _ hu ↦
        norm_cexp_smul_le_Ioi hμ hc₀ hB₁ hK (half_pos ht) hu.le hs (hz_re s hs) (hz_norm s hs)
          (hW_norm s hs) (n + 1)⟩

private lemma hasDerivAt_intervalIntegral_cexp_smul {z : ℝ → ℂ} {W : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hz_cont : ContinuousOn z (Set.Icc a b))
    (hW_cont : ContinuousOn W (Set.Icc a b)) :
    ∀ n : ℕ, ∀ t > (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ ∫ s in a..b, ((z s) ^ n * Complex.exp (z s * (u : ℂ))) • W s)
        (∫ s in a..b, ((z s) ^ (n + 1) * Complex.exp (z s * (t : ℂ))) • W s) t := by
  obtain ⟨Z₀, hZ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont
  set Z : ℝ := max Z₀ 0; set Wb : ℝ := max W₀ 0; simp_rw [intervalIntegral.integral_of_le hab]
  exact hasDerivAt_setIntegral_cexp_smul measurableSet_Ioc
    ((hz_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hW_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun n t _ ↦ ((((hz_cont.pow n).mul (Complex.continuous_exp.comp_continuousOn
      (hz_cont.mul continuousOn_const))).smul hW_cont).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self)
    fun n t _ ↦ ⟨Metric.ball t 1, Metric.ball_mem_nhds t zero_lt_one,
      fun _ ↦ Z ^ (n + 1) * Real.exp (Z * (|t| + 1)) * Wb,
      integrableOn_const (hs := measure_Ioc_lt_top.ne),
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs u hu ↦ by
        have hcc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs
        have hzl : ‖z s‖ ≤ Z := (hZ₀ s hcc).trans (le_max_left _ _)
        have hu_le : |u| ≤ |t| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hu; linarith [abs_sub_abs_le_abs_sub u t]
        have hre : (z s * (u : ℂ)).re ≤ Z * (|t| + 1) := (Complex.re_le_norm _).trans
          (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul hzl hu_le (abs_nonneg _) (le_max_right _ _))
        rw [norm_smul, norm_mul, norm_pow, Complex.norm_exp]
        exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzl (n + 1))
          (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity))
          ((hW₀ s hcc).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Second-order differential recovery identity
`p₀² F(t) - 2 p₀ F'(t) + F''(t) = S_ℂ(t)` for `taylorRegOp`. -/
theorem complexLinearOperator_eq_diff_taylorRegOp (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {p₀ t : ℝ}
    (hp₀ : (p₀ : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    (ht : 0 < t) (hF1 : ∀ u > (0 : ℝ), DifferentiableAt ℝ (S.taylorRegOp hS p₀) u)
    (hF2 : DifferentiableAt ℝ (deriv (S.taylorRegOp hS p₀)) t) :
    (p₀ ^ 2 : ℝ) • S.taylorRegOp hS p₀ t - (2 * p₀ : ℝ) • deriv (S.taylorRegOp hS p₀) t +
        iteratedDeriv 2 (S.taylorRegOp hS p₀) t = S.complexLinearOperator hS t.toNNReal := by
  set A := S.complexGenerator hS; set R₀ : X →L[ℂ] X := A.resolvent (p₀ : ℂ)
  let F : ℝ → X →L[ℂ] X := S.taylorRegOp hS p₀; ext y
  have hd_orb : ∀ v : X, ∀ u > (0 : ℝ), HasDerivAt (fun s : ℝ ↦ S.realOperator s (R₀ v))
      (p₀ • S.realOperator u (R₀ v) - S.realOperator u v) u := fun v u hu ↦ by
    have hmem : R₀ v ∈ S.domain := by
      rw [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact LinearPMap.resolvent_mem_domain hp₀ v
    have hAR : S.generator ⟨R₀ v, by rw [S.generator_domain]; exact hmem⟩ = p₀ • R₀ v - v := by
      have h1 := (S.complexGenerator_apply hS ⟨R₀ v, LinearPMap.resolvent_mem_domain hp₀ v⟩).symm
      dsimp only [A] at h1 ⊢; rw [h1, LinearPMap.apply_resolvent hp₀ v, Complex.coe_smul]
    have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨R₀ v, hmem⟩ hu.le).hasDerivAt (Ici_mem_nhds hu)
    rwa [S.realOperator_generator_map ⟨R₀ v, hmem⟩, hAR, map_sub, map_smul] at h1
  have hFy_eq : ∀ u : ℝ, F u y = S.realOperator u (R₀ (R₀ y)) - Real.exp (p₀ * u) • R₀ (R₀ y) +
      (u * Real.exp (p₀ * u)) • R₀ y := fun u ↦ by
    simp only [F, taylorRegOp, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      S.complexLinearOperator_apply hS, ← S.realOperator_def]; rfl
  have hd_exp : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (p₀ * s)) (p₀ * Real.exp (p₀ * u)) u :=
    fun u ↦ by simpa [mul_comm] using ((hasDerivAt_id u).const_mul p₀).exp
  have hF1_apply : ∀ u > (0 : ℝ), deriv F u y = p₀ • S.realOperator u (R₀ (R₀ y)) -
      S.realOperator u (R₀ y) - (p₀ * Real.exp (p₀ * u)) • R₀ (R₀ y) +
      (Real.exp (p₀ * u) + u * (p₀ * Real.exp (p₀ * u))) • R₀ y := fun u hu ↦
    ((((ContinuousLinearMap.apply ℂ X y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
      (hF1 u hu).hasDerivAt).congr_of_eventuallyEq (.of_forall fun s ↦ (hFy_eq s).symm)).unique
      (((hd_orb (R₀ y) u hu).sub ((hd_exp u).smul_const (R₀ (R₀ y)))).add
        (by simpa using ((hasDerivAt_id u).mul (hd_exp u)).smul_const (R₀ y)))
  have hF2_apply : iteratedDeriv 2 F t y =
      p₀ • (p₀ • S.realOperator t (R₀ (R₀ y)) - S.realOperator t (R₀ y)) -
        (p₀ • S.realOperator t (R₀ y) - S.realOperator t y) -
        (p₀ * (p₀ * Real.exp (p₀ * t))) • R₀ (R₀ y) + (p₀ * Real.exp (p₀ * t) +
          (p₀ * Real.exp (p₀ * t) + t * (p₀ * (p₀ * Real.exp (p₀ * t))))) • R₀ y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((((ContinuousLinearMap.apply ℂ X y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        hF2.hasDerivAt).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hF1_apply s hs).symm)).unique
      (((((hd_orb (R₀ y) t ht).const_smul p₀).sub (hd_orb y t ht)).sub
        (((hd_exp t).const_mul p₀).smul_const (R₀ (R₀ y)))).add (by simpa using ((hd_exp t).add
          ((hasDerivAt_id t).mul ((hd_exp t).const_mul p₀))).smul_const (R₀ y)))
  simp only [add_apply, sub_apply, smul_apply]
  rw [hFy_eq t, hF1_apply t ht, hF2_apply, S.complexLinearOperator_apply hS, ← S.realOperator_def]
  module

end HomotopyAndDifferentiation

/-! ### 4. S. W. Taylor's Gevrey Semigroup Criterion on Complex Banach Spaces -/

section TaylorGevreyCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma p0_cancel_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : ℝ → ℂ} {W : ℝ → E} {S_set : Set ℝ} {p₀ t : ℝ} (hS_m : MeasurableSet S_set)
    (hint : ∀ k : ℕ, IntegrableOn
      (fun s ↦ ((z s) ^ k * Complex.exp (z s * (t : ℂ))) • (((z s - (p₀ : ℂ)) ^ 2)⁻¹ • W s))
      S_set) (hne : ∀ s ∈ S_set, z s ≠ (p₀ : ℂ)) :
    (p₀ ^ 2 : ℝ) • (∫ s in S_set,
        ((z s) ^ 0 * Complex.exp (z s * (t : ℂ))) • (((z s - (p₀ : ℂ)) ^ 2)⁻¹ • W s)) -
      (2 * p₀ : ℝ) • (∫ s in S_set,
        ((z s) ^ 1 * Complex.exp (z s * (t : ℂ))) • (((z s - (p₀ : ℂ)) ^ 2)⁻¹ • W s)) +
      (∫ s in S_set,
        ((z s) ^ 2 * Complex.exp (z s * (t : ℂ))) • (((z s - (p₀ : ℂ)) ^ 2)⁻¹ • W s)) =
    ∫ s in S_set, ((z s) ^ 0 * Complex.exp (z s * (t : ℂ))) • W s := by
  let f₀ : ℝ → E :=
    fun s ↦ ((z s) ^ 0 * Complex.exp (z s * (t : ℂ))) • (((z s - (p₀ : ℂ)) ^ 2)⁻¹ • W s)
  let f₁ : ℝ → E :=
    fun s ↦ ((z s) ^ 1 * Complex.exp (z s * (t : ℂ))) • (((z s - (p₀ : ℂ)) ^ 2)⁻¹ • W s)
  let f₂ : ℝ → E :=
    fun s ↦ ((z s) ^ 2 * Complex.exp (z s * (t : ℂ))) • (((z s - (p₀ : ℂ)) ^ 2)⁻¹ • W s)
  have hs0 : (p₀ ^ 2 : ℝ) • (∫ s in S_set, f₀ s) = ∫ s in S_set, (p₀ ^ 2 : ℝ) • f₀ s :=
    (MeasureTheory.integral_smul (p₀ ^ 2 : ℝ) f₀).symm
  have hs1 : (2 * p₀ : ℝ) • (∫ s in S_set, f₁ s) = ∫ s in S_set, (2 * p₀ : ℝ) • f₁ s :=
    (MeasureTheory.integral_smul (2 * p₀ : ℝ) f₁).symm
  have hi0 := MeasureTheory.Integrable.smul (p₀ ^ 2 : ℝ) (hint 0)
  have hi1 := MeasureTheory.Integrable.smul (2 * p₀ : ℝ) (hint 1)
  have hsub_int : (∫ s in S_set, (p₀ ^ 2 : ℝ) • f₀ s) - (∫ s in S_set, (2 * p₀ : ℝ) • f₁ s) =
      ∫ s in S_set, ((p₀ ^ 2 : ℝ) • f₀ s - (2 * p₀ : ℝ) • f₁ s) :=
    (MeasureTheory.integral_sub hi0 hi1).symm
  have hadd_int : (∫ s in S_set, ((p₀ ^ 2 : ℝ) • f₀ s - (2 * p₀ : ℝ) • f₁ s)) +
        (∫ s in S_set, f₂ s) =
      ∫ s in S_set, (((p₀ ^ 2 : ℝ) • f₀ s - (2 * p₀ : ℝ) • f₁ s) + f₂ s) :=
    (MeasureTheory.integral_add (hi0.sub hi1) (hint 2)).symm
  change (p₀ ^ 2 : ℝ) • (∫ s in S_set, f₀ s) - (2 * p₀ : ℝ) • (∫ s in S_set, f₁ s) +
      (∫ s in S_set, f₂ s) = _
  rw [hs0, hs1, hsub_int, hadd_int]; refine setIntegral_congr_fun hS_m fun s hs ↦ ?_
  have hsub : (z s - (p₀ : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (hne s hs))
  dsimp only [f₀, f₁, f₂]; rw [← Complex.coe_smul (p₀ ^ 2), ← Complex.coe_smul (2 * p₀)]
  simp only [smul_smul, ← sub_smul, ← add_smul]; congr 1; push_cast; rw [pow_zero, pow_one]
  calc (p₀ : ℂ) ^ 2 * (1 * Complex.exp (z s * (t : ℂ)) * ((z s - (p₀ : ℂ)) ^ 2)⁻¹) -
      2 * (p₀ : ℂ) * (z s * Complex.exp (z s * (t : ℂ)) * ((z s - (p₀ : ℂ)) ^ 2)⁻¹) +
      z s ^ 2 * Complex.exp (z s * (t : ℂ)) * ((z s - (p₀ : ℂ)) ^ 2)⁻¹
    = ((z s - (p₀ : ℂ)) ^ 2 * ((z s - (p₀ : ℂ)) ^ 2)⁻¹) * Complex.exp (z s * (t : ℂ)) := by ring
  _ = 1 * Complex.exp (z s * (t : ℂ)) := by rw [mul_inv_cancel₀ hsub]

/-- Resolvent membership and uniform norm bound in the curvilinear strip
`|τ| ≥ max B₀ ((2 p₀ C₀)^{1/μ} + 1)`, `-1 / (2 C₀) * |τ|^μ ≤ u ≤ p₀ + 1`. -/
theorem resolvent_strip_of_imag_decay (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {ω₁ M₁ p₀ μ B₀ C₀ : ℝ} (hb : S.HasGrowthBound ω₁ M₁)
    (hp₀_ge : ω₁ + 1 ≤ p₀) (hp₀_ge1 : 1 ≤ p₀) (hμ₀ : 0 < μ) (hB₀_ge : 1 ≤ B₀) (hC₀_pos : 0 < C₀)
    (hres_im : ∀ τ : ℝ, B₀ ≤ |τ| →
      (τ : ℂ) * Complex.I ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((τ : ℂ) * Complex.I)‖ ≤ C₀ / |τ| ^ μ) :
    ∀ u τ : ℝ, max B₀ ((2 * p₀ * C₀) ^ (1 / μ) + 1) ≤ |τ| →
      -((1 / (2 * C₀)) * |τ| ^ μ) ≤ u → u ≤ p₀ + 1 →
      (u : ℂ) + (τ : ℂ) * Complex.I ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
          max (2 * C₀) M₁ := by
  set c₀ : ℝ := 1 / (2 * C₀); set B₁ : ℝ := max B₀ ((2 * p₀ * C₀) ^ (1 / μ) + 1)
  intro u τ hτ hu_lo _
  have hB₁_ge_B₀ : B₀ ≤ B₁ := le_max_left _ _; have hB₁_ge1 : 1 ≤ B₁ := hB₀_ge.trans hB₁_ge_B₀
  rcases le_or_gt u p₀ with hup | hup
  · have him := hres_im τ (hB₁_ge_B₀.trans hτ)
    have hτμp : 0 < |τ| ^ μ := Real.rpow_pos_of_pos ((zero_lt_one.trans_le hB₁_ge1).trans_le hτ) μ
    have hp₀_small : p₀ * (C₀ / |τ| ^ μ) ≤ 1 / 2 := by
      have h1 : (2 * p₀ * C₀) ^ (1 / μ) ≤ |τ| :=
        (by linarith [le_max_right B₀ ((2 * p₀ * C₀) ^ (1 / μ) + 1)] :
          (2 * p₀ * C₀) ^ (1 / μ) ≤ B₁).trans hτ
      have h2 := Real.rpow_le_rpow (by positivity) h1 hμ₀.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hμ₀.ne', Real.rpow_one] at h2
      rw [mul_div_assoc', div_le_div_iff₀ hτμp (by norm_num : (0 : ℝ) < 2)]; linarith
    have hprod : ‖((u : ℂ) + (τ : ℂ) * Complex.I) - (τ : ℂ) * Complex.I‖ *
        ‖(S.complexGenerator hS).resolvent ((τ : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
        exact (mul_le_mul hup him.2 (norm_nonneg _) (zero_le_one.trans hp₀_ge1)).trans hp₀_small
      · rw [abs_of_nonpos hu0]
        exact (mul_le_mul (by linarith : -u ≤ c₀ * |τ| ^ μ) him.2 (norm_nonneg _)
          (by positivity)).trans_eq (by
            have h1 := hC₀_pos.ne'; have h2 := hτμp.ne'; dsimp only [c₀]; field_simp)
    have hlt1 := hprod.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    have hneum := LinearPMap.norm_resolvent_sub_sum_le him.1 hlt1 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hneum
    have hnorm : ‖(S.complexGenerator hS).resolvent ((u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ 2 * C₀ :=
      (hneum.trans (div_le_div₀ (by positivity) him.2 (by norm_num) (by linarith))).trans
        ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 2)).mpr
          (div_le_self hC₀_pos.le (Real.one_le_rpow (hB₁_ge1.trans hτ) hμ₀.le)) |>.trans_eq
            (by ring))
    exact ⟨TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one him.1 hlt1,
      hnorm.trans (le_max_left _ _)⟩
  · have hu_gt : ω₁ < u := by linarith
    have hle := S.norm_resolvent_complexGenerator_le hS hb
      (lambda := (u : ℂ) + (τ : ℂ) * Complex.I) (by simp [hu_gt])
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at hle
    exact ⟨S.mem_continuousResolventSet_complexGenerator hS hb (by simp [hu_gt]),
      (hle.trans (div_le_self (zero_le_one.trans hb.one_le) (by linarith))).trans
        (le_max_right _ _)⟩


/-- **Curvilinear contour representation and derivative growth bounds**: for a complex-linear
`C₀`-semigroup `S` on a complex Banach space `X` whose generator satisfies
`‖R(i b, A)‖ ≤ C₀ / |b| ^ μ` (`0 < μ < 1`, `B₀ ≤ |b|`), the operator family
`t ↦ S.complexLinearOperator hS t.toNNReal` is `C^∞` in operator norm on `(0, ∞)` and on any
interval `[t_min, t_max] ⊂ (0, ∞)` obeys the contour-integral derivative estimate
`‖S_ℂ^{(n)}(t)‖ ≤ C_comp * Z₀ ^ n + C_tail * K_tail ^ n * ((⌊n / μ⌋ + 1)! / a ^ (⌊n / μ⌋ + 1))`.
-/
theorem contDiffOn_and_iteratedDeriv_bound_of_resolvent_imag_decay
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {μ : ℝ} (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) {B₀ C₀ : ℝ} (hB₀_ge : 1 ≤ B₀) (hC₀_pos : 0 < C₀)
    (hres_im : ∀ b : ℝ, B₀ ≤ |b| →
      (b : ℂ) * Complex.I ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((b : ℂ) * Complex.I)‖ ≤ C₀ / |b| ^ μ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal) (Set.Ioi 0) ∧
      ∀ {t_min t_max : ℝ}, 0 < t_min → t_min ≤ t_max →
        ∃ C_comp C_tail Z₀ K_tail a : ℝ,
          0 ≤ C_comp ∧ 0 ≤ C_tail ∧ 0 < Z₀ ∧ 0 < K_tail ∧ 0 < a ∧
          ∀ t ∈ Set.Icc t_min t_max, ∀ n : ℕ,
            ‖iteratedDeriv n (fun s : ℝ ↦ S.complexLinearOperator hS s.toNNReal) t‖ ≤
              C_comp * Z₀ ^ n + C_tail * K_tail ^ n *
                (((Nat.floor ((n : ℝ) / μ) + 1).factorial : ℝ) /
                  a ^ (Nat.floor ((n : ℝ) / μ) + 1)) := by
  set A := S.complexGenerator hS
  rcases S.existsGrowthBound with ⟨ω₁, M₁, hb⟩
  set p₀ : ℝ := max ω₁ 0 + 1; set b : ℝ := p₀ + 1
  have hp₀_ge : ω₁ + 1 ≤ p₀ := by dsimp only [p₀]; linarith [le_max_left ω₁ 0]
  have hp₀_gt : ω₁ < p₀ := by linarith
  have hp₀_ge1 : 1 ≤ p₀ := by dsimp only [p₀]; linarith [le_max_right ω₁ 0]
  have hb_gt : ω₁ < b := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hp₀_mem : (p₀ : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp [hp₀_gt])
  set c₀ : ℝ := 1 / (2 * C₀); have hc₀_pos : 0 < c₀ := by positivity
  set B₁ : ℝ := max B₀ ((2 * p₀ * C₀) ^ (1 / μ) + 1)
  have hB₁_ge1 : 1 ≤ B₁ := hB₀_ge.trans (le_max_left _ _); have hB₁_pos : 0 < B₁ := by positivity
  set M_res : ℝ := max (2 * C₀) M₁; have hM_res_pos : 0 < M_res := lt_max_of_lt_left (by positivity)
  have hstrip_mem := S.resolvent_strip_of_imag_decay hS hb hp₀_ge hp₀_ge1 hμ₀ hB₀_ge hC₀_pos hres_im
  let γ : ℝ → ℝ → ℂ := fun σ s ↦ ((-(c₀ * s ^ μ) : ℝ) : ℂ) + ((σ * s : ℝ) : ℂ) * Complex.I
  let γ' : ℝ → ℝ → ℂ := fun σ s ↦ ((-(c₀ * μ * s ^ (μ - 1)) : ℝ) : ℂ) + (σ : ℂ) * Complex.I
  let zMid : ℝ → ℂ := fun s ↦ (b : ℂ) + (s : ℂ) * Complex.I
  let zHor : ℝ → ℝ → ℂ := fun σ u ↦ (u : ℂ) + ((σ * B₁ : ℝ) : ℂ) * Complex.I
  let regK : ℂ → X →L[ℂ] X := fun z ↦ (((z - (p₀ : ℂ)) ^ 2)⁻¹) • A.resolvent z
  let cInv : ℂ := ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (-Complex.I)
  have hMid_le : -B₁ ≤ B₁ := by linarith
  have hHor_le : -(c₀ * B₁ ^ μ) ≤ b := by
    linarith [mul_nonneg hc₀_pos.le (Real.rpow_nonneg hB₁_pos.le μ)]
  have hsub_ne_im : ∀ u τ : ℝ, τ ≠ 0 → (u : ℂ) + (τ : ℂ) * Complex.I - (p₀ : ℂ) ≠ 0 :=
    fun u τ hτ heq ↦ by have := congrArg Complex.im heq; simp [hτ] at this
  have hsub_norm_ge : ∀ u τ : ℝ, |τ| ≤ ‖(u : ℂ) + (τ : ℂ) * Complex.I - (p₀ : ℂ)‖ := fun u τ ↦ by
    simpa using Complex.abs_im_le_norm ((u : ℂ) + (τ : ℂ) * Complex.I - (p₀ : ℂ))
  have hzMid_cont : Continuous zMid := by fun_prop
  have hzHor_cont : ∀ σ : ℝ, Continuous (zHor σ) := fun _ ↦ by fun_prop
  have hγ_cont : ∀ σ : ℝ, ContinuousOn (γ σ) (Set.Ioi B₁) := fun σ ↦
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (hB₁_pos.trans hs).ne')).neg)).add
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
        continuousOn_const)
  have hγ'_cont : ∀ σ : ℝ, ContinuousOn (γ' σ) (Set.Ioi B₁) := fun σ ↦
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (hB₁_pos.trans hs).ne')).neg)).add
      continuousOn_const
  have hγ_mem : ∀ σ : ℝ, |σ| = 1 → ∀ s ∈ Set.Ioi B₁,
      γ σ s ∈ A.continuousResolventSet ∧ ‖A.resolvent (γ σ s)‖ ≤ M_res :=
    fun σ hσ s (hs : B₁ < s) ↦ by
      have hsp : 0 < s := hB₁_pos.trans hs
      have habs : |σ * s| = s := by rw [abs_mul, hσ, one_mul, abs_of_pos hsp]
      exact hstrip_mem (-(c₀ * s ^ μ)) (σ * s) (by rw [habs]; exact hs.le) (by rw [habs])
        (by linarith [mul_nonneg hc₀_pos.le (Real.rpow_nonneg hsp.le μ)])
  set K_tail : ℝ := max (c₀ + 1) ((c₀ * μ + 1) * M_res)
  have hK_tail_pos : 0 < K_tail := lt_max_of_lt_left (by positivity)
  have hγ_norm : ∀ σ : ℝ, |σ| = 1 → ∀ s ∈ Set.Ioi B₁, ‖γ σ s‖ ≤ K_tail * s :=
    fun σ hσ s (hs : B₁ < s) ↦ by
      have hs1 : 1 ≤ s := hB₁_ge1.trans hs.le; have hsp : 0 < s := zero_lt_one.trans_le hs1
      have hsmu : s ^ μ ≤ s := by simpa using Real.rpow_le_rpow_of_exponent_le hs1 hμ₁.le
      refine ((norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hsp.le μ)), norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hsp,
          Complex.norm_I, mul_one]; nlinarith [hc₀_pos])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsp.le)
  have hγ'_norm : ∀ σ : ℝ, |σ| = 1 → ∀ s ∈ Set.Ioi B₁, ‖γ' σ s‖ ≤ c₀ * μ + 1 :=
    fun σ hσ s (hs : B₁ < s) ↦ by
      have hsp : 0 < s := hB₁_pos.trans hs
      have hsmu1 : s ^ (μ - 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (hB₁_ge1.trans hs.le) (sub_nonpos.mpr hμ₁.le)
      have hnn : 0 ≤ c₀ * μ * s ^ (μ - 1) := by positivity
      exact (norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, hσ, Complex.norm_I, mul_one]
        nlinarith [mul_nonneg hc₀_pos.le hμ₀.le])
  let JMid : (ℂ → X →L[ℂ] X) → ℕ → ℝ → X →L[ℂ] X := fun K_op n t ↦
    ∫ s in (-B₁)..B₁, ((zMid s) ^ n * Complex.exp (zMid s * (t : ℂ))) • (Complex.I • K_op (zMid s))
  let JHor : (ℂ → X →L[ℂ] X) → ℝ → ℕ → ℝ → X →L[ℂ] X := fun K_op σ n t ↦
    ∫ u in (-(c₀ * B₁ ^ μ))..b, ((zHor σ u) ^ n * Complex.exp (zHor σ u * (t : ℂ))) •
      K_op (zHor σ u)
  let JTail : (ℂ → X →L[ℂ] X) → ℝ → ℕ → ℝ → X →L[ℂ] X := fun K_op σ n t ↦
    ∫ s in Set.Ioi B₁, ((γ σ s) ^ n * Complex.exp (γ σ s * (t : ℂ))) • (γ' σ s • K_op (γ σ s))
  let contourOp : (ℂ → X →L[ℂ] X) → ℕ → ℝ → X →L[ℂ] X := fun K_op n t ↦
    cInv • (JMid K_op n t - JHor K_op 1 n t + JHor K_op (-1) n t +
      JTail K_op 1 n t - JTail K_op (-1) n t)
  have hcontour_diff : ∀ K_op : ℂ → X →L[ℂ] X,
      ContinuousOn (fun s ↦ K_op (zMid s)) (Set.Icc (-B₁) B₁) →
      (∀ σ : ℝ, |σ| = 1 → ContinuousOn (fun u ↦ K_op (zHor σ u)) (Set.Icc (-(c₀ * B₁ ^ μ)) b)) →
      (∀ σ : ℝ, |σ| = 1 → ContinuousOn (fun s ↦ K_op (γ σ s)) (Set.Ioi B₁)) →
      (∀ σ : ℝ, |σ| = 1 → ∀ s ∈ Set.Ioi B₁, ‖K_op (γ σ s)‖ ≤ M_res) →
      (∀ n : ℕ, ∀ t > (0 : ℝ), HasDerivAt (contourOp K_op n) (contourOp K_op (n + 1) t) t) ∧
      (∀ n : ℕ, ∀ t > (0 : ℝ), iteratedDeriv n (contourOp K_op 0) t = contourOp K_op n t) ∧
      ContDiffOn ℝ ∞ (contourOp K_op 0) (Set.Ioi 0) := fun K_op hMidC hHorC hTailC hTailN ↦ by
    have hd_mid := hasDerivAt_intervalIntegral_cexp_smul (z := zMid)
      (W := fun s ↦ Complex.I • K_op (zMid s)) hMid_le hzMid_cont.continuousOn
      (hMidC.const_smul Complex.I)
    have hd_hor : ∀ σ : ℝ, |σ| = 1 → ∀ n : ℕ, ∀ t > (0 : ℝ),
        HasDerivAt (JHor K_op σ n) (JHor K_op σ (n + 1) t) t := fun σ hσ ↦
      hasDerivAt_intervalIntegral_cexp_smul (z := zHor σ) (W := fun u ↦ K_op (zHor σ u)) hHor_le
        (hzHor_cont σ).continuousOn (hHorC σ hσ)
    have hd_tail : ∀ σ : ℝ, |σ| = 1 → ∀ n : ℕ, ∀ t > (0 : ℝ),
        HasDerivAt (JTail K_op σ n) (JTail K_op σ (n + 1) t) t := fun σ hσ ↦
      hasDerivAt_integral_Ioi_cexp_smul (z := γ σ) (W := fun s ↦ γ' σ s • K_op (γ σ s)) hμ₀ hc₀_pos
        hB₁_ge1 hK_tail_pos.le (hγ_cont σ) ((hγ'_cont σ).smul (hTailC σ hσ))
        (fun s _ ↦ by simp [γ]) (hγ_norm σ hσ) (fun s hs ↦ by
          rw [norm_smul]; exact (mul_le_mul (hγ'_norm σ hσ s hs) (hTailN σ hσ s hs)
            (norm_nonneg _) (by positivity)).trans (le_max_right _ _))
    have hderiv : ∀ n : ℕ, ∀ t > (0 : ℝ),
        HasDerivAt (contourOp K_op n) (contourOp K_op (n + 1) t) t := fun n t ht ↦
      ((((((hd_mid n t ht).sub (hd_hor 1 (by norm_num) n t ht)).add
        (hd_hor (-1) (by norm_num) n t ht)).add (hd_tail 1 (by norm_num) n t ht)).sub
        (hd_tail (-1) (by norm_num) n t ht)).const_smul cInv).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)
    exact ⟨hderiv, iteratedDeriv_and_contDiffOn_of_hasDerivAt hderiv⟩
  have hA_Mid : Continuous (fun s ↦ A.resolvent (zMid s)) := continuousOn_univ.mp
    ((LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp hzMid_cont.continuousOn fun s _ ↦
      S.mem_continuousResolventSet_complexGenerator hS hb (by simp [zMid, hb_gt]))
  have hA_HorC : ∀ σ : ℝ, |σ| = 1 →
      ContinuousOn (fun u ↦ A.resolvent (zHor σ u)) (Set.Icc (-(c₀ * B₁ ^ μ)) b) := fun σ hσ ↦
    (LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp (hzHor_cont σ).continuousOn
      fun u hu ↦ by
        have habs : |σ * B₁| = B₁ := by rw [abs_mul, hσ, one_mul, abs_of_pos hB₁_pos]
        exact (hstrip_mem u (σ * B₁) (by rw [habs]) (by simpa only [habs] using hu.1) hu.2).1
  have hA_TailC : ∀ σ : ℝ, |σ| = 1 → ContinuousOn (fun s ↦ A.resolvent (γ σ s)) (Set.Ioi B₁) :=
    fun σ hσ ↦ (LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp (hγ_cont σ)
      fun s hs ↦ (hγ_mem σ hσ s hs).1
  have hreg_Mid : Continuous (fun s ↦ regK (zMid s)) :=
    (Continuous.inv₀ (f := fun s : ℝ ↦ (zMid s - (p₀ : ℂ)) ^ 2) (by fun_prop) fun s ↦
      pow_ne_zero 2 fun heq ↦ by
        have := congrArg Complex.re (sub_eq_zero.mp heq); simp [zMid, b] at this).smul hA_Mid
  have hreg_HorC : ∀ σ : ℝ, |σ| = 1 →
      ContinuousOn (fun u ↦ regK (zHor σ u)) (Set.Icc (-(c₀ * B₁ ^ μ)) b) := fun σ hσ ↦
    (ContinuousOn.inv₀ (f := fun u : ℝ ↦ (zHor σ u - (p₀ : ℂ)) ^ 2) (by fun_prop) fun u _ ↦
      pow_ne_zero 2 (hsub_ne_im u (σ * B₁)
        (mul_ne_zero (by intro h; simp [h] at hσ) hB₁_pos.ne'))).smul (hA_HorC σ hσ)
  have hreg_TailC : ∀ σ : ℝ, |σ| = 1 → ContinuousOn (fun s ↦ regK (γ σ s)) (Set.Ioi B₁) :=
    fun σ hσ ↦ (ContinuousOn.inv₀ (((hγ_cont σ).sub continuousOn_const).pow 2) fun s hs ↦
      pow_ne_zero 2 (hsub_ne_im _ _ (mul_ne_zero (by intro h; simp [h] at hσ)
        (hB₁_pos.trans hs).ne'))).smul (hA_TailC σ hσ)
  have hreg_TailN : ∀ σ : ℝ, |σ| = 1 → ∀ s ∈ Set.Ioi B₁, ‖regK (γ σ s)‖ ≤ M_res :=
    fun σ hσ s (hs : B₁ < s) ↦ by
      have hs1 : 1 ≤ s := hB₁_ge1.trans hs.le
      have h1 : 1 ≤ ‖γ σ s - (p₀ : ℂ)‖ := hs1.trans (by
        have h := hsub_norm_ge (-(c₀ * s ^ μ)) (σ * s)
        rwa [abs_mul, hσ, one_mul, abs_of_pos (zero_lt_one.trans_le hs1)] at h)
      rw [norm_smul, norm_inv, norm_pow]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (hγ_mem σ hσ s hs).2
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hreg_TailInt : ∀ (t : ℝ), 0 < t → ∀ (σ : ℝ), |σ| = 1 → ∀ (k : ℕ),
      IntegrableOn (fun s ↦ ((γ σ s) ^ k * Complex.exp (γ σ s * (t : ℂ))) •
        (γ' σ s • regK (γ σ s))) (Set.Ioi B₁) := fun t ht σ hσ k ↦
    (integrableOn_and_norm_le_Ioi_cexp_smul (W := fun s ↦ γ' σ s • regK (γ σ s)) hμ₀ hc₀_pos
      hB₁_ge1 hK_tail_pos.le ht le_rfl (hγ_cont σ) ((hγ'_cont σ).smul (hreg_TailC σ hσ))
      (fun s _ ↦ by simp [γ]) (hγ_norm σ hσ) (fun s hs ↦ by
        rw [norm_smul]; exact (mul_le_mul (hγ'_norm σ hσ s hs) (hreg_TailN σ hσ s hs)
          (norm_nonneg _) (by positivity)).trans (le_max_right _ _)) k).1
  have hG_pack := hcontour_diff regK hreg_Mid.continuousOn hreg_HorC hreg_TailC hreg_TailN
  have hH_pack := hcontour_diff A.resolvent hA_Mid.continuousOn hA_HorC hA_TailC
    (fun σ hσ s hs ↦ (hγ_mem σ hσ s hs).2)
  have hF_eq_G0 : ∀ t > (0 : ℝ), S.taylorRegOp hS p₀ t = contourOp regK 0 t := by
    intro t ht; rw [S.taylorRegOp_eq_vertical_integral hS hb hp₀_gt ht]
    let g : ℂ → X →L[ℂ] X := fun z ↦ Complex.exp (z * (t : ℂ)) • regK z
    have hg_an : ∀ u τ : ℝ, B₁ ≤ |τ| → -(c₀ * |τ| ^ μ) ≤ u → u ≤ b →
        AnalyticAt ℂ g ((u : ℂ) + (τ : ℂ) * Complex.I) := fun u τ hτ hu_lo hu_hi ↦
      (analyticAt_id.mul analyticAt_const).cexp.smul
        ((((analyticAt_id.sub analyticAt_const).pow 2).inv (pow_ne_zero 2
          (hsub_ne_im u τ fun h ↦ by rw [h, abs_zero] at hτ; linarith))).smul
            (LinearPMap.analyticOnNhd_resolvent A _ (hstrip_mem u τ hτ hu_lo hu_hi).1))
    have hvert_int : Integrable (fun s : ℝ ↦ Complex.I • g (zMid s)) := by
      refine (integrable_inv_one_add_sq.const_mul (Real.exp (b * t) * (M₁ / (b - ω₁)))).mono'
        (((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (zMid s * (t : ℂ))).smul
          hreg_Mid).const_smul Complex.I).aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Complex.norm_exp,
        show (zMid s * (t : ℂ)).re = b * t by simp [zMid], norm_smul, norm_inv, norm_pow,
        show zMid s - (p₀ : ℂ) = 1 + (s : ℂ) * Complex.I by dsimp only [zMid, b]; push_cast; ring,
        show ‖(1 : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 = 1 + s ^ 2 by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
      have hres := S.norm_resolvent_complexGenerator_le hS hb (lambda := zMid s)
        (by simp [zMid, hb_gt])
      simp only [zMid, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hres
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres (by positivity))
        (Real.exp_nonneg _)).trans_eq (by ring)
    have hcap_tend : ∀ σ : ℝ, |σ| = 1 → Tendsto (fun R : ℝ ↦
        ∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) :=
      fun σ hσ ↦ by
        have ht0 : Tendsto (fun R : ℝ ↦ (Real.exp (b * t) * M_res * (b + c₀)) * R ^ (-1 : ℝ))
            atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul
            (Real.exp (b * t) * M_res * (b + c₀))
        refine squeeze_zero_norm' (eventually_atTop.mpr ⟨B₁, fun R (hR : B₁ ≤ R) ↦ ?_⟩) ht0
        have hR1 : 1 ≤ R := hB₁_ge1.trans hR; have hRp : 0 < R := zero_lt_one.trans_le hR1
        have hle_int : -(c₀ * R ^ μ) ≤ b := by
          linarith [mul_nonneg hc₀_pos.le (Real.rpow_nonneg hRp.le μ)]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u : ℝ ↦ g ((u : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I))
          (a := -(c₀ * R ^ μ)) (b := b) (C := Real.exp (b * t) * M_res / R ^ 2) fun u hu ↦ by
            rw [Set.uIoc_of_le hle_int] at hu
            have hσR : |σ * R| = R := by rw [abs_mul, hσ, one_mul, abs_of_pos hRp]
            have hm := hstrip_mem u (σ * R) (by rw [hσR]; exact hR)
              (by simpa only [hσR] using hu.1.le) hu.2
            dsimp only [g, regK]; rw [norm_smul, Complex.norm_exp,
              show (((u : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) * (t : ℂ)).re = u * t by simp,
              norm_smul, norm_inv, norm_pow]
            have hinv := inv_anti₀ (by positivity : (0 : ℝ) < R ^ 2) (pow_le_pow_left₀ hRp.le
              (by simpa only [hσR] using hsub_norm_ge u (σ * R)) 2)
            exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2 ht.le))
              (mul_le_mul hinv hm.2 (norm_nonneg _) (by positivity))
              (by positivity) (Real.exp_nonneg _)).trans_eq (by rw [div_eq_mul_inv]; ring)
        rw [sub_neg_eq_add, abs_of_nonneg (by positivity)] at hint
        have hRmu_le : R ^ μ ≤ R := by simpa using Real.rpow_le_rpow_of_exponent_le hR1 hμ₁.le
        have hlen_le : b + c₀ * R ^ μ ≤ (b + c₀) * R := by nlinarith [hb_pos, hc₀_pos]
        exact (hint.trans (mul_le_mul_of_nonneg_left hlen_le (by positivity))).trans_eq (by
          have hRp_ne := hRp.ne'; rw [Real.rpow_neg_one]; field_simp)
    have hsplit : ∀ R : ℝ, B₁ ≤ R → ∫ s in (-R)..R, Complex.I • g (zMid s) =
        (JMid regK 0 t - JHor regK 1 0 t + JHor regK (-1) 0 t) +
          (∫ s in B₁..R, γ' 1 s • g (γ 1 s)) - (∫ s in B₁..R, γ' (-1) s • g (γ (-1) s)) +
          (∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + ((1 * R : ℝ) : ℂ) * Complex.I)) -
          (∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + (((-1) * R : ℝ) : ℂ) * Complex.I)) := by
      intro R hR
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hvert_int.intervalIntegrable (a := -R) (b := B₁))
        (hvert_int.intervalIntegrable (a := B₁) (b := R))).symm.trans
        (congrArg (· + _) (intervalIntegral.integral_add_adjacent_intervals
          (hvert_int.intervalIntegrable (a := -R) (b := -B₁))
          (hvert_int.intervalIntegrable (a := -B₁) (b := B₁))).symm)
      have hhom : ∀ σ : ℝ, |σ| = 1 →
          (∫ τ in B₁..R, ((σ : ℂ) * Complex.I) • g ((b : ℂ) + ((σ * τ : ℝ) : ℂ) * Complex.I)) -
              (∫ s in B₁..R, γ' σ s • g (γ σ s)) =
            (∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) -
              JHor regK σ 0 t := fun σ hσ ↦
        (cauchy_homotopy_rpow_band hB₁_pos hR fun τ hτ θ hθ ↦ by
          have hτp : 0 < τ := hB₁_pos.trans_le hτ.1
          have habs : |σ * τ| = τ := by rw [abs_mul, hσ, one_mul, abs_of_pos hτp]
          have hle : -(c₀ * τ ^ μ) ≤ b := by
            linarith [mul_nonneg hc₀_pos.le (Real.rpow_nonneg hτp.le μ)]
          exact hg_an ((1 - θ) * (-(c₀ * τ ^ μ)) + θ * b) (σ * τ) (by rw [habs]; exact hτ.1)
            (by simpa only [habs] using (by nlinarith [hθ.1, hθ.2] :
              -(c₀ * τ ^ μ) ≤ (1 - θ) * (-(c₀ * τ ^ μ)) + θ * b)) (by nlinarith [hθ.1, hθ.2])).trans
          (congrArg _ (intervalIntegral.integral_congr fun u _ ↦ by
            dsimp only [g, zHor]; rw [pow_zero, one_mul]))
      have hup_eq : ∫ s in B₁..R, Complex.I • g (zMid s) = (∫ s in B₁..R, γ' 1 s • g (γ 1 s)) +
          (∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + ((1 * R : ℝ) : ℂ) * Complex.I)) -
          JHor regK 1 0 t := by
        have hp := hhom 1 (by norm_num)
        rw [show (∫ τ in B₁..R, (((1 : ℝ) : ℂ) * Complex.I) •
            g ((b : ℂ) + ((1 * τ : ℝ) : ℂ) * Complex.I)) =
            ∫ s in B₁..R, Complex.I • g (zMid s) from
              intervalIntegral.integral_congr fun s _ ↦ by simp [zMid]] at hp
        rw [eq_add_of_sub_eq hp]; abel
      have hlo_eq : ∫ s in (-R)..(-B₁), Complex.I • g (zMid s) =
          -(∫ s in B₁..R, γ' (-1) s • g (γ (-1) s)) -
            (∫ u in (-(c₀ * R ^ μ))..b, g ((u : ℂ) + (((-1) * R : ℝ) : ℂ) * Complex.I)) +
            JHor regK (-1) 0 t := by
        have hneg : ∫ s in (-R)..(-B₁), Complex.I • g (zMid s) =
            -(∫ τ in B₁..R, (((-1 : ℝ) : ℂ) * Complex.I) •
              g ((b : ℂ) + (((-1) * τ : ℝ) : ℂ) * Complex.I)) := by
          rw [← intervalIntegral.integral_comp_neg (a := B₁) (b := R),
            ← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun τ _ ↦ by simp [zMid, neg_smul]
        rw [hneg, eq_add_of_sub_eq (hhom (-1) (by norm_num))]; abel
      have hmid_eq : ∫ s in (-B₁)..B₁, Complex.I • g (zMid s) = JMid regK 0 t :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [g]; rw [pow_zero, one_mul, smul_comm]
      rw [h1, hup_eq, hlo_eq, hmid_eq]; abel
    have htail_g : ∀ σ : ℝ, |σ| = 1 → IntegrableOn (fun s ↦ γ' σ s • g (γ σ s)) (Set.Ioi B₁) :=
      fun σ hσ ↦ (hreg_TailInt t ht σ hσ 0).congr_fun
        (fun s _ ↦ by dsimp only [g]; rw [pow_zero, one_mul, smul_comm]) measurableSet_Ioi
    have hlim := tendsto_nhds_unique
      (MeasureTheory.intervalIntegral_tendsto_integral hvert_int tendsto_neg_atTop_atBot tendsto_id)
      (((((tendsto_const_nhds (x := JMid regK 0 t - JHor regK 1 0 t + JHor regK (-1) 0 t)).add
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi B₁ (htail_g 1 (by norm_num))
          tendsto_id)).sub
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi B₁ (htail_g (-1) (by norm_num))
          tendsto_id)).add (hcap_tend 1 (by norm_num))).sub (hcap_tend (-1) (by norm_num))
        |>.congr' (eventually_atTop.mpr ⟨B₁, fun R hR ↦ (hsplit R hR).symm⟩))
    simp only [add_zero, sub_zero] at hlim
    have htail_eq : ∀ σ : ℝ, ∫ s in Set.Ioi B₁, γ' σ s • g (γ σ s) = JTail regK σ 0 t :=
      fun σ ↦ setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        dsimp only [g]; rw [pow_zero, one_mul, smul_comm]
    rw [htail_eq 1, htail_eq (-1)] at hlim; dsimp only [contourOp, cInv]
    rw [← hlim, MeasureTheory.integral_smul, smul_smul, mul_assoc, neg_mul, Complex.I_mul_I,
      neg_neg, mul_one]
  let Fc : ℝ → X →L[ℂ] X := fun t ↦ S.complexLinearOperator hS t.toNNReal
  have hFc_eq_H0 : ∀ t > (0 : ℝ), Fc t = contourOp A.resolvent 0 t := by
    intro t ht
    have hF1_at : ∀ u > (0 : ℝ), DifferentiableAt ℝ (S.taylorRegOp hS p₀) u := fun u hu ↦
      (hG_pack.1 0 u hu).differentiableAt.congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hu] with r hr; exact hF_eq_G0 r hr)
    have hev_d : deriv (S.taylorRegOp hS p₀) =ᶠ[𝓝 t] contourOp regK 1 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have hev_u : S.taylorRegOp hS p₀ =ᶠ[𝓝 u] contourOp regK 0 := by
        filter_upwards [Ioi_mem_nhds hu] with r hr; exact hF_eq_G0 r hr
      rw [hev_u.deriv_eq, (hG_pack.1 0 u hu).deriv]
    have hF2_at : DifferentiableAt ℝ (deriv (S.taylorRegOp hS p₀)) t :=
      (hG_pack.1 1 t ht).differentiableAt.congr_of_eventuallyEq hev_d
    have hrec := (S.complexLinearOperator_eq_diff_taylorRegOp hS hp₀_mem ht hF1_at hF2_at).symm
    have hd2 : iteratedDeriv 2 (S.taylorRegOp hS p₀) t = contourOp regK 2 t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq, (hG_pack.1 1 t ht).deriv]
    rw [hF_eq_G0 t ht, hev_d.eq_of_nhds, hd2] at hrec
    have hMid_comb : (p₀ ^ 2 : ℝ) • JMid regK 0 t - (2 * p₀ : ℝ) • JMid regK 1 t +
        JMid regK 2 t = JMid A.resolvent 0 t := by
      simp_rw [JMid, intervalIntegral.integral_of_le hMid_le,
        show ∀ k s, ((zMid s) ^ k * Complex.exp (zMid s * (t : ℂ))) • (Complex.I • regK (zMid s)) =
          ((zMid s) ^ k * Complex.exp (zMid s * (t : ℂ))) •
            (((zMid s - (p₀ : ℂ)) ^ 2)⁻¹ • (Complex.I • A.resolvent (zMid s))) from
          fun k s ↦ by dsimp only [regK]; rw [smul_comm Complex.I]]
      have hInvMid : Continuous (fun s : ℝ ↦ ((zMid s - (p₀ : ℂ)) ^ 2)⁻¹) :=
        Continuous.inv₀ (f := fun s : ℝ ↦ (zMid s - (p₀ : ℂ)) ^ 2) (by fun_prop) fun s ↦
          pow_ne_zero 2 fun heq ↦ by
            have := congrArg Complex.re (sub_eq_zero.mp heq); simp [zMid, b] at this
      exact p0_cancel_setIntegral (z := zMid) (W := fun s ↦ Complex.I • A.resolvent (zMid s))
        measurableSet_Ioc (fun k ↦ ((by fun_prop : Continuous fun s : ℝ ↦
          ((zMid s) ^ k * Complex.exp (zMid s * (t : ℂ))) •
            (((zMid s - (p₀ : ℂ)) ^ 2)⁻¹ • (Complex.I • A.resolvent (zMid s)))).intervalIntegrable
              (-B₁) B₁).1)
        fun s _ h ↦ by have := congrArg Complex.re h; simp [zMid, b] at this
    have hHor_comb : ∀ σ : ℝ, |σ| = 1 → (p₀ ^ 2 : ℝ) • JHor regK σ 0 t -
        (2 * p₀ : ℝ) • JHor regK σ 1 t + JHor regK σ 2 t = JHor A.resolvent σ 0 t :=
      fun σ hσ ↦ by
        simp_rw [JHor, intervalIntegral.integral_of_le hHor_le]
        exact p0_cancel_setIntegral (z := zHor σ) (W := fun u ↦ A.resolvent (zHor σ u))
          measurableSet_Ioc (fun k ↦ (((((hzHor_cont σ).continuousOn.pow k).mul
            (Complex.continuous_exp.comp_continuousOn ((hzHor_cont σ).continuousOn.mul
              continuousOn_const))).smul (hreg_HorC σ hσ)).intervalIntegrable_of_Icc hHor_le).1)
          (fun u _ ↦ sub_ne_zero.mp (hsub_ne_im u (σ * B₁)
            (mul_ne_zero (by intro h; simp [h] at hσ) hB₁_pos.ne')))
    have hTail_comb : ∀ σ : ℝ, |σ| = 1 → (p₀ ^ 2 : ℝ) • JTail regK σ 0 t -
        (2 * p₀ : ℝ) • JTail regK σ 1 t + JTail regK σ 2 t = JTail A.resolvent σ 0 t :=
      fun σ hσ ↦ by
        simp_rw [JTail, show ∀ k s, ((γ σ s) ^ k * Complex.exp (γ σ s * (t : ℂ))) •
            (γ' σ s • regK (γ σ s)) = ((γ σ s) ^ k * Complex.exp (γ σ s * (t : ℂ))) •
              (((γ σ s - (p₀ : ℂ)) ^ 2)⁻¹ • (γ' σ s • A.resolvent (γ σ s))) from
          fun k s ↦ by dsimp only [regK]; rw [smul_comm (γ' σ s)]]
        exact p0_cancel_setIntegral (z := γ σ) (W := fun s ↦ γ' σ s • A.resolvent (γ σ s))
          measurableSet_Ioi (fun k ↦ (hreg_TailInt t ht σ hσ k).congr_fun
            (fun s _ ↦ by dsimp only [regK]; rw [smul_comm (γ' σ s)]) measurableSet_Ioi)
          (fun s hs ↦ sub_ne_zero.mp (hsub_ne_im _ _
            (mul_ne_zero (by intro h; simp [h] at hσ) (hB₁_pos.trans hs).ne')))
    refine hrec.trans ?_; dsimp only [contourOp]
    rw [smul_comm (p₀ ^ 2 : ℝ) cInv, smul_comm (2 * p₀ : ℝ) cInv, ← smul_sub, ← smul_add]
    congr 1; rw [← hMid_comb, ← hHor_comb 1 (by norm_num), ← hHor_comb (-1) (by norm_num),
      ← hTail_comb 1 (by norm_num), ← hTail_comb (-1) (by norm_num)]
    simp only [smul_add, smul_sub]; abel
  refine ⟨hH_pack.2.2.congr fun t ht ↦ hFc_eq_H0 t ht, fun {t_min t_max} ht_min_pos ht_min_max ↦ ?_⟩
  set a : ℝ := (c₀ * t_min) / 2
  set Z₀ : ℝ := max (b + B₁ + 1) (c₀ * B₁ ^ μ + B₁ + 1)
  obtain ⟨C₀_m, hC₀_m⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_Mid.continuousOn
  set C_m : ℝ := max C₀_m 0
  set I_exp : ℝ := ∫ s in Set.Ioi B₁, Real.exp (-(a * s ^ μ))
  set C_comp : ℝ := Real.exp (b * t_max) * (C_m * (2 * B₁) + 2 * M_res * (b + c₀ * B₁ ^ μ))
  have hC_comp_nn : 0 ≤ C_comp := mul_nonneg (Real.exp_nonneg _) (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (by linarith)))
  set C_tail : ℝ := 2 * K_tail * I_exp
  have hC_tail_nn : 0 ≤ C_tail := by
    have : 0 ≤ I_exp := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.exp_nonneg _
    positivity
  refine ⟨‖cInv‖ * C_comp, ‖cInv‖ * C_tail, Z₀, K_tail, a,
    mul_nonneg (norm_nonneg _) hC_comp_nn, mul_nonneg (norm_nonneg _) hC_tail_nn,
    lt_max_of_lt_left (by positivity), hK_tail_pos, by positivity, fun t ht n ↦ ?_⟩
  have ht_min_le : t_min ≤ t := ht.1
  have ht_pos : 0 < t := ht_min_pos.trans_le ht_min_le
  have ht_le : t ≤ t_max := ht.2
  have hev_Fc : Fc =ᶠ[𝓝 t] contourOp A.resolvent 0 := by
    filter_upwards [Ioi_mem_nhds ht_pos] with u hu; exact hFc_eq_H0 u hu
  change ‖iteratedDeriv n Fc t‖ ≤ _
  rw [hev_Fc.iteratedDeriv_eq n, hH_pack.2.1 n t ht_pos]
  have hAMid_le : ‖JMid A.resolvent n t‖ ≤ Real.exp (b * t_max) * C_m * (2 * B₁) * Z₀ ^ n := by
    refine (norm_intervalIntegral_cexp_smul_le (Z := Z₀) (M_r := C_m) (R_m := b) hMid_le
      ht_pos.le ht_le hb_pos.le (fun s hcc ↦ ?_) (fun s _ ↦ by simp [zMid]) (fun s hcc ↦ by
        rw [norm_smul, Complex.norm_I, one_mul]; exact (hC₀_m s hcc).trans (le_max_left _ _))
      n).trans_eq (by ring)
    have h1 : ‖zMid s‖ ≤ b + |s| := (norm_add_le _ _).trans_eq (by
      rw [Complex.norm_real, Real.norm_of_nonneg hb_pos.le, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one])
    exact (by linarith [abs_le.mpr hcc] : ‖zMid s‖ ≤ b + B₁ + 1).trans (le_max_left _ _)
  have hAHor_le : ∀ σ : ℝ, |σ| = 1 →
      ‖JHor A.resolvent σ n t‖ ≤ Real.exp (b * t_max) * M_res * (b + c₀ * B₁ ^ μ) * Z₀ ^ n :=
    fun σ hσ ↦ by
      have habs : |σ * B₁| = B₁ := by rw [abs_mul, hσ, one_mul, abs_of_pos hB₁_pos]
      refine (norm_intervalIntegral_cexp_smul_le (Z := Z₀) (M_r := M_res) (R_m := b) hHor_le
        ht_pos.le ht_le hb_pos.le (fun u hcc ↦ ?_) (fun u hcc ↦ by simpa [zHor] using hcc.2)
        (fun u hcc ↦
          (hstrip_mem u (σ * B₁) (by rw [habs]) (by simpa only [habs] using hcc.1) hcc.2).2)
        n).trans_eq (by rw [sub_neg_eq_add])
      have h1 : ‖zHor σ u‖ ≤ |u| + B₁ := (norm_add_le _ _).trans_eq (by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, habs, Complex.norm_I, mul_one])
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0] at h1
        exact (by linarith [hcc.2] : ‖zHor σ u‖ ≤ b + B₁ + 1).trans (le_max_left _ _)
      · rw [abs_of_nonpos hu0] at h1
        exact (by linarith [hcc.1] : ‖zHor σ u‖ ≤ c₀ * B₁ ^ μ + B₁ + 1).trans (le_max_right _ _)
  set k : ℕ := Nat.floor ((n : ℝ) / μ) + 1
  have hATail_le : ∀ σ : ℝ, |σ| = 1 →
      ‖JTail A.resolvent σ n t‖ ≤ K_tail * I_exp * (K_tail ^ n * ((k.factorial : ℝ) / a ^ k)) :=
    fun σ hσ ↦ (integrableOn_and_norm_le_Ioi_cexp_smul
      (W := fun s ↦ γ' σ s • A.resolvent (γ σ s)) hμ₀ hc₀_pos hB₁_ge1 hK_tail_pos.le
      ht_min_pos ht_min_le (hγ_cont σ) ((hγ'_cont σ).smul (hA_TailC σ hσ))
      (fun s _ ↦ by simp [γ]) (hγ_norm σ hσ) (fun s hs ↦ by
        rw [norm_smul]; exact (mul_le_mul (hγ'_norm σ hσ s hs) (hγ_mem σ hσ s hs).2
          (norm_nonneg _) (by positivity)).trans (le_max_right _ _)) n).2
  have hsum_le : ‖JMid A.resolvent n t - JHor A.resolvent 1 n t + JHor A.resolvent (-1) n t +
      JTail A.resolvent 1 n t - JTail A.resolvent (-1) n t‖ ≤
      C_comp * Z₀ ^ n + C_tail * K_tail ^ n * ((k.factorial : ℝ) / a ^ k) := by
    have h1 := norm_sub_le (JMid A.resolvent n t - JHor A.resolvent 1 n t +
      JHor A.resolvent (-1) n t + JTail A.resolvent 1 n t) (JTail A.resolvent (-1) n t)
    have h2 := norm_add_le (JMid A.resolvent n t - JHor A.resolvent 1 n t +
      JHor A.resolvent (-1) n t) (JTail A.resolvent 1 n t)
    have h3 := norm_add_le (JMid A.resolvent n t - JHor A.resolvent 1 n t)
      (JHor A.resolvent (-1) n t)
    have h4 := norm_sub_le (JMid A.resolvent n t) (JHor A.resolvent 1 n t)
    have hpH := hAHor_le 1 (by norm_num); have hmH := hAHor_le (-1) (by norm_num)
    have hpT := hATail_le 1 (by norm_num); have hmT := hATail_le (-1) (by norm_num)
    dsimp only [C_comp, C_tail]; linarith
  dsimp only [contourOp]; rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)).trans_eq (by ring)

end TaylorGevreyCriterion

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
