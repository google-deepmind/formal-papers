/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import PaperLib.Analysis.Complex.HalfPlaneRigidity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.PhaseGroup

/-!
# Hegerfeldt Analyticity, Instantaneous Spatial Spreading, and Single-Time Anti-Localization

Upper-half-plane continuation and instantaneous spatial spreading for positive-frequency
relativistic evolutions on $L^2(\mathbb{R}^d, \mathbb{C})$, spacetime non-vanishing, and
single-time spatial anti-localization for finite-component eigenstates of affine matrix symbols
with relativistic dispersion, proved under standard Lean axioms.

## Main declarations
* `MeasureTheory.relativisticDispersion`, `MeasureTheory.posFreqMultiplier`,
  `MeasureTheory.posFreqEvolution`, `MeasureTheory.posFreqMatrixElement`.
* `MeasureTheory.posFreqEvolution_ae_zero_on_of_Ioo`,
  `MeasureTheory.eq_zero_of_posFreqEvolution_ae_zero_on_spacetimeOpen`,
  `MeasureTheory.eq_zero_of_hasCompactSupport_of_negDispersionEigenstate`,
  `MeasureTheory.eq_zero_of_hasCompactSupport_of_posDispersionEigenstate`.

## References

* Patrick Fischer, Claudio F. Paganini, *Causal Fermion Systems: Spacetime as the web of
  correlations of a many-body quantum system*, arXiv:2504.19272 (2025) (source licensed under CC
  BY 4.0).
-/

public section
open Filter Set Complex Matrix
open scoped ENNReal FourierTransform InnerProductSpace Topology
namespace MeasureTheory
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Relativistic dispersion and positive-frequency evolution -/

/-- The relativistic dispersion relation $\omega_m(\xi) = \sqrt{\|\xi\|^2 + m^2}$. -/
noncomputable def relativisticDispersion (d : ℕ) (m : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)

/-- Definitional formula for `MeasureTheory.relativisticDispersion`. -/
@[simp, grind =] theorem relativisticDispersion_def (d : ℕ) (m : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    relativisticDispersion d m ξ = Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := by rw [relativisticDispersion]

/-- `relativisticDispersion` is nonnegative everywhere. -/
theorem relativisticDispersion_nonneg (d : ℕ) (m : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ relativisticDispersion d m ξ := Real.sqrt_nonneg _

/-- Squaring `relativisticDispersion d m ξ` recovers `‖ξ‖ ^ 2 + m ^ 2`. -/
theorem sq_relativisticDispersion (d : ℕ) (m : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    relativisticDispersion d m ξ ^ 2 = ‖ξ‖ ^ 2 + m ^ 2 := by
  rw [relativisticDispersion_def]; exact Real.sq_sqrt (by positivity)

/-- For `0 < m`, `relativisticDispersion d m ξ` is strictly positive at every momentum `ξ`. -/
theorem relativisticDispersion_pos {d : ℕ} {m : ℝ} (hm : 0 < m) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < relativisticDispersion d m ξ := by
  rw [relativisticDispersion_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- The mass gap lower bound `|m| ≤ relativisticDispersion d m ξ`. -/
theorem le_relativisticDispersion (d : ℕ) (m : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    |m| ≤ relativisticDispersion d m ξ := by
  rw [relativisticDispersion_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])

/-- The light-cone lower bound `‖ξ‖ ≤ relativisticDispersion d m ξ`. -/
theorem norm_le_relativisticDispersion (d : ℕ) (m : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ≤ relativisticDispersion d m ξ := by
  rw [relativisticDispersion_def]; conv_lhs => rw [← Real.sqrt_sq (norm_nonneg ξ)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])

/-- `relativisticDispersion d m` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_relativisticDispersion (d : ℕ) (m : ℝ) :
    Continuous (relativisticDispersion d m) := by
  rw [funext (relativisticDispersion_def d m)]; fun_prop

/-- `relativisticDispersion d m` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_relativisticDispersion (d : ℕ) (m : ℝ) :
    Measurable (relativisticDispersion d m) := (continuous_relativisticDispersion d m).measurable

private noncomputable def dispersionCMap (d : ℕ) (m : ℝ) : C(Euc d, ℝ) :=
  ⟨relativisticDispersion d m, continuous_relativisticDispersion d m⟩

/-- Isometric momentum-space multiplier by `exp (I * relativisticDispersion d m ξ * t)`. -/
noncomputable def posFreqMultiplier (d : ℕ) (m : ℝ) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toLinearMap := {
    toFun := fun φ ↦ Lp.fourierTransformₗᵢ (Euc d) ℂ (TauCeti.phasePropagator ℂ
      (dispersionCMap d m) t ((Lp.fourierTransformₗᵢ (Euc d) ℂ).symm φ))
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp }
  norm_map' φ := by
    change ‖𝓕 (TauCeti.phasePropagator ℂ (dispersionCMap d m) t _)‖ = ‖φ‖
    rw [Lp.norm_fourier_eq, TauCeti.norm_phasePropagator_apply, LinearIsometryEquiv.norm_map]

/-- Pointwise almost-everywhere action of `posFreqMultiplier d m t`. -/
theorem coeFn_posFreqMultiplier (d : ℕ) (m : ℝ) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(posFreqMultiplier d m t φ) =ᵐ[volume] fun ξ ↦
      Complex.exp (Complex.I * (relativisticDispersion d m ξ : ℂ) * (t : ℂ)) * φ ξ := by
  let ℱ := Lp.fourierTransformₗᵢ (Euc d) ℂ
  have hsymm : (𝓕 (ℱ.symm φ) : Lp ℂ 2 volume) = φ := ℱ.apply_symm_apply φ
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (dispersionCMap d m) t (ℱ.symm φ)] with ξ hξ
  change (𝓕 (TauCeti.phasePropagator ℂ (dispersionCMap d m) t (ℱ.symm φ)) : Lp ℂ 2 volume) ξ = _
  rw [hξ, hsymm, TauCeti.phaseSymbol_apply, smul_eq_mul]
  congr 2; change (((t * relativisticDispersion d m ξ : ℝ) : ℂ) * Complex.I) = _; push_cast; ring

/-- At time `0`, `posFreqMultiplier d m 0` is the identity on $L^2$. -/
@[simp] theorem posFreqMultiplier_zero (d : ℕ) (m : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : posFreqMultiplier d m 0 φ = φ := by
  change Lp.fourierTransformₗᵢ (Euc d) ℂ (TauCeti.phasePropagator ℂ
    (dispersionCMap d m) 0 ((Lp.fourierTransformₗᵢ (Euc d) ℂ).symm φ)) = φ; simp

/-- Additive group law for `posFreqMultiplier` on momentum space. -/
theorem posFreqMultiplier_add (d : ℕ) (m : ℝ) (s t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    posFreqMultiplier d m (s + t) φ = posFreqMultiplier d m s (posFreqMultiplier d m t φ) := by
  let ℱ := Lp.fourierTransformₗᵢ (Euc d) ℂ
  change ℱ (TauCeti.phasePropagator ℂ (dispersionCMap d m) (s + t) (ℱ.symm φ)) = ℱ
    (TauCeti.phasePropagator ℂ (dispersionCMap d m) s
      (ℱ.symm (ℱ (TauCeti.phasePropagator ℂ (dispersionCMap d m) t (ℱ.symm φ)))))
  rw [ℱ.symm_apply_apply, TauCeti.phasePropagator_add_apply]

/-- Strong continuity of `t ↦ posFreqMultiplier d m t φ` in $L^2$. -/
theorem continuous_posFreqMultiplier (d : ℕ) (m : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous fun t ↦ posFreqMultiplier d m t φ := (Lp.fourierTransformₗᵢ _ ℂ).continuous.comp
  (TauCeti.continuous_phasePropagator_apply (dispersionCMap d m) _)

/-- Position-space positive-frequency evolution `U_m(t) φ = ℱ⁻¹ (posFreqMultiplier d m t φ)`. -/
noncomputable def posFreqEvolution (d : ℕ) (m : ℝ) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (posFreqMultiplier d m t φ)

/-- Definitional formula for `MeasureTheory.posFreqEvolution`. -/
theorem posFreqEvolution_def (d : ℕ) (m : ℝ) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : posFreqEvolution d m t φ =
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (posFreqMultiplier d m t φ) := by
  rw [posFreqEvolution]

/-- The $L^2$ Fourier transform of `posFreqEvolution d m t φ` is `posFreqMultiplier d m t φ`. -/
@[simp] theorem fourier_posFreqEvolution (d : ℕ) (m : ℝ) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (posFreqEvolution d m t φ) =
      posFreqMultiplier d m t φ := by
  rw [posFreqEvolution_def]; exact (Lp.fourierTransformₗᵢ _ ℂ).apply_symm_apply _

/-- At time `0`, `posFreqEvolution d m 0 φ` is the inverse $L^2$ Fourier transform of `φ`. -/
@[simp] theorem posFreqEvolution_zero (d : ℕ) (m : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : posFreqEvolution d m 0 φ =
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm φ := by
  rw [posFreqEvolution_def, posFreqMultiplier_zero]

/-- Time-addition law `posFreqEvolution d m (s + t) φ = posFreqEvolution d m s (M_m(t) φ)`. -/
theorem posFreqEvolution_add (d : ℕ) (m : ℝ) (s t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    posFreqEvolution d m (s + t) φ = posFreqEvolution d m s (posFreqMultiplier d m t φ) := by
  rw [posFreqEvolution_def, posFreqEvolution_def, posFreqMultiplier_add]

/-- Conservation of the $L^2$ norm under `posFreqEvolution`. -/
@[simp] theorem norm_posFreqEvolution (d : ℕ) (m : ℝ) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖posFreqEvolution d m t φ‖ = ‖φ‖ := by
  rw [posFreqEvolution_def, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

/-- Conservation of the $L^2$ inner product under `posFreqEvolution`. -/
@[simp] theorem inner_posFreqEvolution (d : ℕ) (m : ℝ) (t : ℝ)
    (φ ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪posFreqEvolution d m t φ, posFreqEvolution d m t ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [posFreqEvolution_def, posFreqEvolution_def, LinearIsometryEquiv.inner_map_map,
    LinearIsometry.inner_map_map]

/-- Strong continuity of `t ↦ posFreqEvolution d m t φ` in $L^2(\mathbb{R}^d, \mathbb{C})$. -/
theorem continuous_posFreqEvolution (d : ℕ) (m : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous fun t ↦ posFreqEvolution d m t φ :=
  (Lp.fourierTransformₗᵢ _ ℂ).symm.continuous.comp (continuous_posFreqMultiplier d m φ)

/-! ### Private analytic and measure-theoretic helpers -/

private lemma differentiableAt_integral_cexp_mul {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {a b : X → ℂ} (ha : Continuous a)
    (hb : Continuous b) {g : X → ℂ} (hg : AEStronglyMeasurable g μ) {K : X → ℝ}
    (hK : Integrable K μ) {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hdom : ∀ z ∈ Metric.ball z₀ r, ∀ x : X,
      (1 + ‖b x‖) * ‖Complex.exp (a x + b x * z)‖ * ‖g x‖ ≤ K x) :
    DifferentiableAt ℂ (fun z ↦ ∫ x, Complex.exp (a x + b x * z) * g x ∂μ) z₀ := by
  let F : ℂ → X → ℂ := fun z x ↦ Complex.exp (a x + b x * z) * g x
  let F' : ℂ → X → ℂ := fun z x ↦ (Complex.exp (a x + b x * z) * b x) * g x
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦
    ((Complex.continuous_exp.comp (ha.add (hb.mul continuous_const))).aestronglyMeasurable).mul hg
  have hF_int : Integrable (F z₀) μ := hK.mono' (hmeas_F z₀) (Eventually.of_forall fun x ↦ by
    dsimp [F]; rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))) (norm_nonneg _)).trans
      (hdom z₀ (Metric.mem_ball_self hr) x))
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := (((Complex.continuous_exp.comp
    (ha.add (hb.mul continuous_const))).mul hb).aestronglyMeasurable).mul hg
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖F' z x‖ ≤ K x := Eventually.of_forall
    fun x z hz ↦ by
      rw [show ‖F' z x‖ = ‖b x‖ * ‖Complex.exp (a x + b x * z)‖ * ‖g x‖ by
        simp only [F', norm_mul]; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : ‖b x‖ ≤ 1 + ‖b x‖) (norm_nonneg _)) (norm_nonneg _)).trans (hdom z hz x)
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · x) (F' z x) z :=
    Eventually.of_forall fun x z _ ↦ ((show HasDerivAt (fun w ↦ a x + b x * w) (b x) z by
      simpa using ((hasDerivAt_id z).const_mul (b x)).const_add (a x)).cexp.mul_const (g x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (Eventually.of_forall hmeas_F) hF_int hF'_meas h_bound hK h_diff).2.differentiableAt

private lemma differentiable_integral_cexp_ofReal_I_add_mul {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {α : X → ℝ} (hα : Continuous α)
    {b : X → ℂ} (hb : Continuous b) {g : X → ℂ} (hg : AEStronglyMeasurable g μ)
    (hdom : ∀ R : ℝ, 0 ≤ R → ∃ K : X → ℝ, Integrable K μ ∧
      ∀ x : X, (1 + ‖b x‖) * Real.exp (‖b x‖ * R) * ‖g x‖ ≤ K x) :
    Differentiable ℂ fun z ↦ ∫ x, Complex.exp ((α x : ℂ) * I + b x * z) * g x ∂μ := fun z₀ ↦ by
  obtain ⟨K, hK, hKdom⟩ := hdom (‖z₀‖ + 1) (by positivity)
  refine differentiableAt_integral_cexp_mul ((Complex.continuous_ofReal.comp hα).mul
    continuous_const) hb hg hK zero_lt_one fun z hz x ↦ ?_
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by linarith [norm_sub_norm_le z z₀,
    (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz : ‖z - z₀‖ < 1)]
  have hexp : ‖Complex.exp ((α x : ℂ) * I + b x * z)‖ ≤ Real.exp (‖b x‖ * (‖z₀‖ + 1)) := by
    rw [Complex.norm_exp, Complex.add_re, show ((α x : ℂ) * I).re = 0 by simp, zero_add]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
    (norm_nonneg _)).trans (hKdom x)

private lemma tendsto_add_inv_mul_nhdsWithin_ne (z₀ : ℂ) {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun n : ℕ ↦ z₀ + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * w) atTop (𝓝[≠] z₀) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by
      push_cast; ring
  have htend : Tendsto (fun n : ℕ ↦ z₀ + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * w) atTop (𝓝 z₀) := by
    simpa using tendsto_const_nhds.add
      (((Complex.continuous_ofReal.tendsto 0).comp hinv).mul_const w)
  refine tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun n ↦ ?_⟩
  rw [mem_compl_singleton_iff]; intro heq; exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity)) hw
    (by linear_combination heq : ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * w = 0)

private lemma eqOn_zero_of_ray {f : ℂ → ℂ} {Ω : Set ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (hΩ : IsPreconnected Ω) {z₀ w : ℂ} (hz₀ : z₀ ∈ Ω) (hw : w ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hray : ∀ t ∈ Set.Ioo 0 δ, f (z₀ + (t : ℂ) * w) = 0) : EqOn f 0 Ω := by
  refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hΩ hz₀
    ((tendsto_add_inv_mul_nhdsWithin_ne z₀
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') hw)).frequently
      (Frequently.of_forall fun n ↦ ?_))
  let tn : ℝ := 1 / ((n : ℝ) + 2) * δ
  rw [show z₀ + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ((δ : ℂ) * w) = z₀ + (tn : ℂ) * w by
    dsimp [tn]; push_cast; ring]
  have hlt : (1 / ((n : ℝ) + 2) : ℝ) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact hray tn ⟨by dsimp [tn]; positivity,
    by dsimp [tn]; nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩

private lemma eq_zero_on_open_of_ae_zero {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Measure.IsOpenPosMeasure μ] [TopologicalSpace Y] [T2Space Y] [Zero Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : Continuous f)
    (hae : ∀ᵐ x ∂μ, x ∈ U → f x = 0) : ∀ x ∈ U, f x = 0 := by
  have hsub : U ∩ {x | f x ≠ 0} ⊆ {x | ¬(x ∈ U → f x = 0)} := fun _ hx h ↦ hx.2 (h hx.1)
  have hVempty := ((hU.inter (isOpen_ne_fun hf continuous_const)).measure_eq_zero_iff (μ := μ)).mp
    (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (mem_ae_iff.mp hae).le))
  intro x hxU; by_contra hne; exact Set.notMem_empty x (hVempty ▸ ⟨hxU, hne⟩)

/-! ### Section 2: Upper-half-plane continuation and Hegerfeldt spreading -/

/-- Complex-time positive-frequency matrix element. -/
noncomputable def posFreqMatrixElement (d : ℕ) (m : ℝ)
    (χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (z : ℂ) : ℂ :=
  ∫ ξ, Complex.exp (Complex.I * (relativisticDispersion d m ξ : ℂ) * z) *
    (star (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ χ ξ) * φ ξ)

/-- Definitional formula for `MeasureTheory.posFreqMatrixElement`. -/
theorem posFreqMatrixElement_def (d : ℕ) (m : ℝ)
    (χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (z : ℂ) :
    posFreqMatrixElement d m χ φ z = ∫ ξ, Complex.exp (I * (relativisticDispersion d m ξ : ℂ) * z) *
      (star (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ χ ξ) * φ ξ) := by
  rw [posFreqMatrixElement]

private lemma integrable_star_fourier_mul {d : ℕ} (χ φ : Lp ℂ 2 (volume : Measure (Euc d))) :
    Integrable (fun ξ ↦ star (Lp.fourierTransformₗᵢ (Euc d) ℂ χ ξ) * φ ξ) volume := by
  simpa only [RCLike.inner_apply', starRingEnd_apply] using
    L2.integrable_inner (𝕜 := ℂ) (Lp.fourierTransformₗᵢ (Euc d) ℂ χ) φ

private lemma norm_cexp_I_dispersion_le_one {d : ℕ} {m : ℝ} (ξ : Euc d) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖Complex.exp (Complex.I * (relativisticDispersion d m ξ : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, show (Complex.I * (relativisticDispersion d m ξ : ℂ) * z).re =
    -relativisticDispersion d m ξ * z.im by simp [mul_assoc, Complex.mul_re], Real.exp_le_one_iff]
  nlinarith [relativisticDispersion_nonneg d m ξ]

/-- On the real axis `z = t`, `posFreqMatrixElement` equals `⟪χ, posFreqEvolution d m t φ⟫_ℂ`. -/
@[simp] theorem posFreqMatrixElement_ofReal (d : ℕ) (m : ℝ)
    (χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (t : ℝ) :
    posFreqMatrixElement d m χ φ (t : ℂ) = ⟪χ, posFreqEvolution d m t φ⟫_ℂ := by
  let ℱ := Lp.fourierTransformₗᵢ (Euc d) ℂ
  rw [posFreqEvolution_def, ← ℱ.inner_map_map, ℱ.apply_symm_apply, L2.inner_def,
    posFreqMatrixElement_def]
  refine integral_congr_ae ((coeFn_posFreqMultiplier d m t φ).mono fun ξ hξ ↦ ?_)
  dsimp only at hξ ⊢; rw [RCLike.inner_apply', hξ, starRingEnd_apply]; ring

/-- Uniform $L^1$ bound on `posFreqMatrixElement` across `{z : ℂ | 0 ≤ z.im}`. -/
theorem norm_posFreqMatrixElement_le {d : ℕ} {m : ℝ}
    (χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖posFreqMatrixElement d m χ φ z‖ ≤
      ∫ ξ, ‖star (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ χ ξ) * φ ξ‖ := by
  rw [posFreqMatrixElement_def]; refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_star_fourier_mul χ φ).norm (Eventually.of_forall fun ξ ↦ ?_))
  dsimp only; rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_I_dispersion_le_one ξ hz)

/-- `posFreqMatrixElement d m χ φ` is continuous on `{z : ℂ | 0 ≤ z.im}`. -/
theorem continuousOn_posFreqMatrixElement (d : ℕ) (m : ℝ)
    (χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ContinuousOn (posFreqMatrixElement d m χ φ) {z : ℂ | 0 ≤ z.im} := by
  have hw_int := integrable_star_fourier_mul χ φ; intro z₀ _
  rw [ContinuousWithinAt, posFreqMatrixElement_def]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun _ ↦
    (((Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_relativisticDispersion d m))).mul continuous_const)).aestronglyMeasurable).mul
      hw_int.aestronglyMeasurable)) ?_ hw_int.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz; exact Eventually.of_forall fun ξ ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_cexp_I_dispersion_le_one ξ hz)
  · exact Eventually.of_forall fun ξ ↦ (by fun_prop : Continuous fun z : ℂ ↦
      Complex.exp (Complex.I * (relativisticDispersion d m ξ : ℂ) * z) * _).continuousWithinAt

/-- `posFreqMatrixElement d m χ φ` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_posFreqMatrixElement (d : ℕ) (m : ℝ)
    (χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    DifferentiableOn ℂ (posFreqMatrixElement d m χ φ) {z : ℂ | 0 < z.im} :=
  fun z₀ (hy₀ : 0 < z₀.im) ↦ by
  let w : Euc d → ℂ := fun ξ ↦ star (Lp.fourierTransformₗᵢ (Euc d) ℂ χ ξ) * φ ξ
  have hw_int : Integrable w volume := integrable_star_fourier_mul χ φ
  let b_disp : Euc d → ℂ := fun ξ ↦ I * (relativisticDispersion d m ξ : ℂ)
  have hdiff : DifferentiableAt ℂ (fun z ↦ ∫ ξ, Complex.exp (0 + b_disp ξ * z) * w ξ) z₀ := by
    refine differentiableAt_integral_cexp_mul (a := fun _ ↦ 0) (b := b_disp) continuous_const
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_relativisticDispersion d m)))
      hw_int.aestronglyMeasurable (hw_int.norm.const_mul (1 + 2 / z₀.im)) (half_pos hy₀)
      fun z hz ξ ↦ ?_
    have hzim : z₀.im / 2 ≤ z.im := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      linarith [abs_lt.mp (h1.trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz))]
    have hω := relativisticDispersion_nonneg d m ξ
    have hexp_le1 : ‖Complex.exp (0 + b_disp ξ * z)‖ ≤ 1 := by
      rw [zero_add]; exact norm_cexp_I_dispersion_le_one ξ (by linarith)
    let u := relativisticDispersion d m ξ * (z₀.im / 2)
    have hu : u * Real.exp (-relativisticDispersion d m ξ * z.im) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [show u = relativisticDispersion d m ξ * (z₀.im / 2) from rfl] : _ ≤ -u))
        (by positivity)).trans ((mul_le_mul_of_nonneg_right
          ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u)) (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
    have hcoef : relativisticDispersion d m ξ * ‖Complex.exp (0 + b_disp ξ * z)‖ ≤ 2 / z₀.im := by
      rw [Complex.norm_exp, show (0 + b_disp ξ * z).re = -relativisticDispersion d m ξ * z.im by
        simp [b_disp, mul_assoc, Complex.mul_re], show relativisticDispersion d m ξ *
          Real.exp (-relativisticDispersion d m ξ * z.im) =
          (2 / z₀.im) * (u * Real.exp (-relativisticDispersion d m ξ * z.im)) by
        dsimp [u]; field_simp]
      exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (mul_one _)
    rw [show ‖b_disp ξ‖ = relativisticDispersion d m ξ by simp [b_disp], add_mul, one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have heq : posFreqMatrixElement d m χ φ = fun z ↦ ∫ ξ, Complex.exp (0 + b_disp ξ * z) * w ξ := by
    ext z; rw [posFreqMatrixElement_def]; simp only [zero_add, b_disp, w]
  rw [heq]; exact hdiff.differentiableWithinAt

/-- Rigidity: vanishing on `Set.Ioo a b` (`a < b`) forces vanishing on `{z : ℂ | 0 ≤ z.im}`. -/
theorem posFreqMatrixElement_eq_zero_of_eqOn_Ioo {d : ℕ} {m : ℝ}
    {χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, posFreqMatrixElement d m χ φ (t : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.im → posFreqMatrixElement d m χ φ z = 0 := by
  let f := posFreqMatrixElement d m χ φ; let c : ℝ := (a + b) / 2; let r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let Ω : Set ℂ := Metric.ball (c : ℂ) r
  have hΩsymm : MapsTo (Complex.conjShift 0) Ω Ω := fun z hz ↦ by
    rw [Metric.mem_ball, Complex.conjShift_zero, dist_eq_norm,
      show starRingEnd ℂ z - (c : ℂ) = starRingEnd ℂ (z - (c : ℂ)) by simp, Complex.norm_conj]
    simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  have hbdy : ∀ z ∈ Ω, z.im = 0 → (f z).im = 0 := fun z hz hzim ↦ by
    have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have h1 : ‖z - (c : ℂ)‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    rw [hzre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    rcases abs_lt.mp h1 with ⟨hl, hu⟩; dsimp [f]
    rw [hzre, hzero z.re ⟨by dsimp [c, r] at hl; linarith, by dsimp [c, r] at hu; linarith⟩,
      Complex.zero_im]
  have hg_zero : EqOn (Complex.schwarzReflectionShift 0 0 f) 0 Ω :=
    eqOn_zero_of_ray ((Complex.differentiableOn_schwarzReflectionShift_of_symmetric
      Metric.isOpen_ball hΩsymm
      ((continuousOn_posFreqMatrixElement d m χ φ).mono inter_subset_right)
      ((differentiableOn_posFreqMatrixElement d m χ φ).mono inter_subset_right) hbdy).analyticOnNhd
      Metric.isOpen_ball) (convex_ball (c : ℂ) r).isPreconnected (Metric.mem_ball_self hr)
      one_ne_zero hr fun t ht ↦ by
        have htr : t < (b - a) / 2 := ht.2
        rw [mul_one, ← Complex.ofReal_add, Complex.schwarzReflectionShift_of_le_im (by simp)]
        exact hzero (c + t) ⟨by dsimp [c]; linarith [ht.1, hab], by dsimp [c]; linarith⟩
  let Upos : Set ℂ := Complex.imCLM ⁻¹' Set.Ioi 0
  have hUpos_open : IsOpen Upos := isOpen_Ioi.preimage Complex.imCLM.continuous
  let z₁ : ℂ := (c : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
  have hz₁_Upos : z₁ ∈ Upos := by simp [Upos, z₁, half_pos hr]
  have hz₁_Ω : z₁ ∈ Ω := by
    rw [Metric.mem_ball, dist_eq_norm, show z₁ - (c : ℂ) = ((r / 2 : ℝ) : ℂ) * I by
      dsimp [z₁]; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]; linarith
  have hf_ev : f =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [(Metric.isOpen_ball.inter hUpos_open).mem_nhds ⟨hz₁_Ω, hz₁_Upos⟩] with w hw
    have hshift : Complex.schwarzReflectionShift 0 0 f w = f w :=
      Complex.schwarzReflectionShift_of_le_im (le_of_lt hw.2)
    rw [Pi.zero_apply, ← hshift]; exact hg_zero hw.1
  have hf_Upos : EqOn f 0 Upos := ((differentiableOn_posFreqMatrixElement d m χ φ).analyticOnNhd
    hUpos_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected hz₁_Upos hf_ev
  intro z hz; let seq : ℕ → ℂ := fun n ↦ z + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I
  have him (n : ℕ) : 0 < (seq n).im := by
    have h : (seq n).im = z.im + 1 / ((n : ℝ) + 2) := by
      dsimp [seq]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hseq : Tendsto seq atTop (𝓝[{w : ℂ | 0 ≤ w.im}] z) := tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_nhdsWithin_iff.mp (tendsto_add_inv_mul_nhdsWithin_ne z Complex.I_ne_zero)).1,
      Eventually.of_forall fun n ↦ (him n).le⟩
  exact tendsto_nhds_unique (((continuousOn_posFreqMatrixElement d m χ φ z hz).tendsto.comp
    hseq).congr fun n ↦ hf_Upos (him n)) tendsto_const_nhds

/-- If `⟪χ, posFreqEvolution d m t φ⟫_ℂ = 0` on `Set.Ioo a b` (`a < b`), it vanishes on `ℝ`. -/
theorem inner_posFreqEvolution_eq_zero_of_eqOn_Ioo {d : ℕ} {m : ℝ}
    {χ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ⟪χ, posFreqEvolution d m t φ⟫_ℂ = 0) (t : ℝ) :
    ⟪χ, posFreqEvolution d m t φ⟫_ℂ = 0 := by
  rw [← posFreqMatrixElement_ofReal]; exact posFreqMatrixElement_eq_zero_of_eqOn_Ioo hab
    (fun s hs ↦ by rw [posFreqMatrixElement_ofReal, hzero s hs]) (t : ℂ) (by simp)

private lemma inner_indicator_toLp_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) (u w : Lp ℂ 2 μ) (hw : ∀ᵐ x ∂μ, x ∈ S → w x = 0) :
    ⟪(MemLp.indicator hS.nullMeasurableSet (Lp.memLp u)).toLp (S.indicator ⇑u), w⟫_ℂ = 0 := by
  have hχ_mem : MemLp (S.indicator ⇑u) 2 μ := MemLp.indicator hS.nullMeasurableSet (Lp.memLp u)
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hχ_mem.coeFn_toLp, hw] with x hxχ hxw
  by_cases hxS : x ∈ S <;> simp [hxS, hxχ, hxw]

private lemma ae_zero_on_of_inner_indicator_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) {u : Lp ℂ 2 μ}
    (hinner : ⟪(MemLp.indicator hS.nullMeasurableSet (Lp.memLp u)).toLp (S.indicator ⇑u), u⟫_ℂ =
      0) : ∀ᵐ x ∂μ, x ∈ S → u x = 0 := by
  have hχ_mem : MemLp (S.indicator ⇑u) 2 μ := MemLp.indicator hS.nullMeasurableSet (Lp.memLp u)
  let χ : Lp ℂ 2 μ := hχ_mem.toLp (S.indicator ⇑u); change ⟪χ, u⟫_ℂ = 0 at hinner
  have hdiff : ⟪χ, χ - u⟫_ℂ = 0 := inner_indicator_toLp_eq_zero hS u (χ - u) <| by
    filter_upwards [Lp.coeFn_sub χ u, hχ_mem.coeFn_toLp] with x hsub hxχ hxS
    rw [hsub, Pi.sub_apply, hxχ, Set.indicator_of_mem hxS, sub_self]
  have hχ_zero : χ = 0 := inner_self_eq_zero.mp
    (by rw [inner_sub_right, hinner, sub_zero] at hdiff; exact hdiff)
  filter_upwards [hχ_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x hxχ hx0 hxS
  have h1 : χ x = 0 := by rw [hχ_zero]; exact hx0
  rwa [hxχ, Set.indicator_of_mem hxS] at h1

/-- **Hegerfeldt's instantaneous spatial spreading theorem (a.e. form)**: vanishing a.e. on `S`
for a.e. `t ∈ Set.Ioo a b` (`a < b`) forces vanishing a.e. on `S` at every real time `t : ℝ`. -/
theorem posFreqEvolution_ae_zero_on_of_ae_Ioo {d : ℕ} {m : ℝ}
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) {a b : ℝ} (hab : a < b)
    (hzero : ∀ᵐ t ∂volume, t ∈ Set.Ioo a b →
      ∀ᵐ x ∂volume, x ∈ S → posFreqEvolution d m t φ x = 0) (t : ℝ) :
    ∀ᵐ x ∂volume, x ∈ S → posFreqEvolution d m t φ x = 0 :=
  ae_zero_on_of_inner_indicator_eq_zero hS (inner_posFreqEvolution_eq_zero_of_eqOn_Ioo hab
    (eq_zero_on_open_of_ae_zero (μ := volume) isOpen_Ioo
      (continuous_const.inner (continuous_posFreqEvolution d m φ)) (hzero.mono fun _ hs hs_mem ↦
        inner_indicator_toLp_eq_zero hS (posFreqEvolution d m t φ) _ (hs hs_mem))) t)

/-- **Hegerfeldt's instantaneous spatial spreading theorem**: vanishing a.e. on `S` across
`Set.Ioo a b` (`a < b`) forces vanishing a.e. on `S` at **every** real time `t : ℝ`. -/
theorem posFreqEvolution_ae_zero_on_of_Ioo {d : ℕ} {m : ℝ}
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂volume, x ∈ S → posFreqEvolution d m t φ x = 0)
    (t : ℝ) : ∀ᵐ x ∂volume, x ∈ S → posFreqEvolution d m t φ x = 0 :=
  posFreqEvolution_ae_zero_on_of_ae_Ioo hS hab (Eventually.of_forall hzero) t

/-! ### Section 3: Spacetime open-set non-vanishing -/

private lemma coeFn_fourierInv_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑((Lp.fourierTransformₗᵢ E ℂ).symm (hf₂.toLp f)) =ᵐ[volume] 𝓕⁻ f := by
  change ⇑(𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_; rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

private lemma memLp_two_rexp_neg_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    MemLp (fun ξ : Euc d ↦ (Real.exp (-c * ‖ξ‖ ^ 2) : ℂ)) 2 volume := by
  have hb_re : 0 < (2 * (c : ℂ)).re := by
    rw [show 2 * (c : ℂ) = ((2 * c : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity
  have hint_c : Integrable (fun ξ : Euc d ↦
      Complex.exp (-(2 * c : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (⟪(0 : Euc d), ξ⟫_ℝ : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb_re 0 0
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    (hint_c.norm.congr (Eventually.of_forall fun ξ ↦ ?_))
  simp only [zero_mul, add_zero, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  congr 1; rw [show -(2 * (c : ℂ)) * (‖ξ‖ : ℂ) ^ 2 = ((-(2 * c) * ‖ξ‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_re]; ring

/-- **Spacetime open-set non-vanishing (cylinder form)**: if `U` is nonempty and open, `a < b`, and
`posFreqEvolution d m t φ` vanishes a.e. on `U` for all `t ∈ Set.Ioo a b`, then `φ = 0`. -/
theorem eq_zero_of_posFreqEvolution_ae_zero_on_open {d : ℕ} {m : ℝ}
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUopen : IsOpen U) (hUne : U.Nonempty) {a b : ℝ}
    (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂volume, x ∈ U → posFreqEvolution d m t φ x = 0) : φ = 0 := by
  let ℱ := Lp.fourierTransformₗᵢ (Euc d) ℂ
  have hzero_all := posFreqEvolution_ae_zero_on_of_Ioo hUopen.measurableSet hab hzero
  let damp : Euc d → ℂ := fun ξ ↦ (Real.exp (-(relativisticDispersion d m ξ ^ 2) / 4) : ℂ)
  let g : Euc d → ℂ := fun ξ ↦ damp ξ * φ ξ
  have hdamp_meas : AEStronglyMeasurable damp volume := (by
    dsimp [damp]; have := continuous_relativisticDispersion d m; fun_prop :
      Continuous damp).aestronglyMeasurable
  have hdamp_le_one : ∀ ξ : Euc d, ‖damp ξ‖ ≤ 1 := fun ξ ↦ by
    simp only [damp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]; linarith [sq_nonneg (relativisticDispersion d m ξ)]
  have hdamp_L2 : MemLp damp 2 volume := (memLp_two_rexp_neg_mul_norm_sq (d := d) (c := 1 / 4)
    (by norm_num)).norm.mono' hdamp_meas (Eventually.of_forall fun ξ ↦ by
      simp only [damp, sq_relativisticDispersion, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg m]))
  have hg₂ : MemLp g 2 volume := (Lp.memLp φ).norm.mono'
    (hdamp_meas.mul (Lp.memLp φ).aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ by
      simpa [g, norm_mul] using mul_le_of_le_one_left (norm_nonneg (φ ξ)) (hdamp_le_one ξ))
  have hg₁ : Integrable g volume := hdamp_L2.integrable_mul (Lp.memLp φ)
  let g_Lp : Lp ℂ 2 (volume : Measure (Euc d)) := hg₂.toLp g
  let G_Lp : Lp ℂ 2 (volume : Measure (Euc d)) := ℱ.symm g_Lp
  let χ : Lp ℂ 2 (volume : Measure (Euc d)) := (MemLp.indicator
    hUopen.measurableSet.nullMeasurableSet (Lp.memLp G_Lp)).toLp (U.indicator ⇑G_Lp)
  have hmat_zero : ∀ t : ℝ, posFreqMatrixElement d m χ φ (t : ℂ) = 0 := fun t ↦ by
    rw [posFreqMatrixElement_ofReal]; exact inner_indicator_toLp_eq_zero hUopen.measurableSet G_Lp _
      (hzero_all t)
  let w : Euc d → ℂ := fun ξ ↦ star (ℱ χ ξ) * φ ξ
  have hw_int : Integrable w volume := integrable_star_fourier_mul χ φ
  have ht_int : Integrable (fun t : ℝ ↦ (Real.exp (-t ^ 2) : ℂ)) volume := by
    simpa using integrable_cexp_quadratic (b := 1) (by simp) 0 0
  have hprod_int : Integrable (fun p : ℝ × Euc d ↦ (Real.exp (-p.1 ^ 2) : ℂ) *
      (Complex.exp (I * (relativisticDispersion d m p.2 : ℂ) * (p.1 : ℂ)) * w p.2))
      (volume.prod volume) := by
    refine (ht_int.norm.mul_prod hw_int.norm).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hdisp := continuous_relativisticDispersion d m
      exact (by fun_prop : Continuous fun p : ℝ × Euc d ↦ (Real.exp (-p.1 ^ 2) : ℂ))
        |>.aestronglyMeasurable.mul ((by fun_prop : Continuous fun p : ℝ × Euc d ↦
          Complex.exp (Complex.I * (relativisticDispersion d m p.2 : ℂ) * (p.1 : ℂ)))
          |>.aestronglyMeasurable.mul hw_int.aestronglyMeasurable.comp_snd)
    · rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (norm_nonneg _) (norm_cexp_I_dispersion_le_one p.2 (by simp))) (norm_nonneg _)
  have hgauss : ∀ ξ : Euc d, (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) *
      Complex.exp (Complex.I * (relativisticDispersion d m ξ : ℂ) * (t : ℂ))) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * damp ξ := fun ξ ↦ by
    have hfg := fourierIntegral_gaussian (b := 1) (by simp) (relativisticDispersion d m ξ : ℂ)
    rw [show (fun t : ℝ ↦ (Real.exp (-t ^ 2) : ℂ) *
        Complex.exp (I * (relativisticDispersion d m ξ : ℂ) * (t : ℂ))) = fun t : ℝ ↦
        Complex.exp (I * (relativisticDispersion d m ξ : ℂ) * (t : ℂ)) *
          Complex.exp (-(1 : ℂ) * (t : ℂ) ^ 2) by
      ext t; rw [Complex.ofReal_exp, mul_comm]; congr 2; push_cast; ring, hfg]
    simp only [div_one, mul_one, damp, Complex.ofReal_exp]; congr 2; push_cast; ring
  have hswap : (0 : ℂ) = ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * ∫ ξ : Euc d, damp ξ * w ξ := by
    rw [show (0 : ℂ) = ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * posFreqMatrixElement d m χ φ (t : ℂ) by
      simp [hmat_zero]]; simp_rw [posFreqMatrixElement_def, ← integral_const_mul]
    rw [integral_integral_swap hprod_int]; refine integral_congr_ae
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; simp_rw [← mul_assoc, integral_mul_const]; rw [hgauss ξ, mul_assoc]
  have hinner_G : ⟪χ, G_Lp⟫_ℂ = 0 := by
    have hpi_ne : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow Real.pi_pos.le]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    rw [show ⟪χ, G_Lp⟫_ℂ = ⟪ℱ χ, g_Lp⟫_ℂ by rw [← ℱ.inner_map_map, ℱ.apply_symm_apply],
      L2.inner_def, ← (mul_eq_zero.mp hswap.symm).resolve_left hpi_ne]
    refine integral_congr_ae (hg₂.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢; rw [RCLike.inner_apply', hξ, starRingEnd_apply]; dsimp [g, w]; ring
  have hfinv_U := eq_zero_on_open_of_ae_zero (μ := volume) hUopen hg₁.continuous_fourierInv <| by
    filter_upwards [coeFn_fourierInv_toLp hg₁ hg₂,
      ae_zero_on_of_inner_indicator_eq_zero hUopen.measurableSet hinner_G] with x hfinv hxG hxU
    rw [← hfinv, hxG hxU]
  obtain ⟨x₀, hx₀⟩ := hUne; obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUopen x₀ hx₀
  have hfinv_all : ∀ x : Euc d, 𝓕⁻ g x = 0 := fun x ↦ by
    let v : Euc d := x - x₀; let α : Euc d → ℝ := fun ξ ↦ 2 * Real.pi * ⟪ξ, x₀⟫_ℝ
    let b_lin : Euc d → ℂ := fun ξ ↦ 2 * Real.pi * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)
    let h_line : ℂ → ℂ := fun z ↦ ∫ ξ : Euc d, Complex.exp ((α ξ : ℂ) * I + b_lin ξ * z) * g ξ
    have hh_real : ∀ t : ℝ, h_line (t : ℂ) = 𝓕⁻ g (x₀ + t • v) := fun t ↦ by
      rw [Real.fourierInv_eq']; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [α, b_lin]; rw [smul_eq_mul, inner_add_right, real_inner_smul_right]
      congr 2; push_cast; ring
    have hh_diff : Differentiable ℂ h_line :=
      differentiable_integral_cexp_ofReal_I_add_mul (by dsimp [α]; fun_prop)
        (by dsimp [b_lin]; fun_prop) hg₁.aestronglyMeasurable fun R hR ↦ by
          let A : ℝ := 2 * Real.pi * ‖v‖ * (R + 1)
          refine ⟨fun ξ ↦ Real.exp (2 * A ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖ξ‖ ^ 2) * ‖φ ξ‖, ?_,
            fun ξ ↦ ?_⟩
          · have hmul := (memLp_two_rexp_neg_mul_norm_sq (d := d) (c := 1 / 8) (by norm_num)).norm
              |>.integrable_mul (Lp.memLp φ).norm
            simpa only [Pi.mul_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
              (Real.exp_pos _), norm_norm, mul_assoc] using hmul.const_mul (Real.exp (2 * A ^ 2))
          · have hb : ‖b_lin ξ‖ ≤ 2 * Real.pi * ‖v‖ * ‖ξ‖ := by
              rw [show ‖b_lin ξ‖ = 2 * Real.pi * |⟪ξ, v⟫_ℝ| by simp [b_lin, abs_of_pos Real.pi_pos]]
              nlinarith [Real.pi_pos, abs_real_inner_le_norm ξ v]
            have h1 : 1 + ‖b_lin ξ‖ ≤ Real.exp ‖b_lin ξ‖ := by
              linarith [Real.add_one_le_exp ‖b_lin ξ‖]
            have h3 : Real.exp ‖b_lin ξ‖ * Real.exp (‖b_lin ξ‖ * R) * ‖damp ξ‖ ≤
                Real.exp (2 * A ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖ξ‖ ^ 2) := by
              simp only [damp, sq_relativisticDispersion, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.exp_pos _), ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have hbR : ‖b_lin ξ‖ * R ≤ 2 * Real.pi * ‖v‖ * R * ‖ξ‖ := by
                have hm := mul_le_mul_of_nonneg_right hb hR
                linarith [show 2 * Real.pi * ‖v‖ * ‖ξ‖ * R = 2 * Real.pi * ‖v‖ * R * ‖ξ‖ by ring]
              have hA : 2 * Real.pi * ‖v‖ * ‖ξ‖ + 2 * Real.pi * ‖v‖ * R * ‖ξ‖ = A * ‖ξ‖ := by
                dsimp [A]; ring
              nlinarith [sq_nonneg (‖ξ‖ - 4 * A), sq_nonneg m]
            rw [show (1 + ‖b_lin ξ‖) * Real.exp (‖b_lin ξ‖ * R) * ‖g ξ‖ =
              ((1 + ‖b_lin ξ‖) * Real.exp (‖b_lin ξ‖ * R) * ‖damp ξ‖) * ‖φ ξ‖ by
                simp only [g, norm_mul]; ring]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) (norm_nonneg _))
              (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have h1 := eqOn_zero_of_ray (hh_diff.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ 0) one_ne_zero (by positivity : 0 < δ / (‖v‖ + 1))
      (fun t ht ↦ by
        rw [zero_add, mul_one, hh_real t]; refine hfinv_U _ (hball_sub ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht.1]
        have hlt := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht.2
        nlinarith [ht.1, norm_nonneg v]) (mem_univ (1 : ℂ))
    rwa [Pi.zero_apply, ← Complex.ofReal_one, hh_real 1, one_smul, add_sub_cancel] at h1
  have hG_zero : G_Lp = 0 := Lp.ext <| by
    filter_upwards [coeFn_fourierInv_toLp hg₁ hg₂, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))]
      with x h1 h2; rw [h1, h2, Pi.zero_apply, hfinv_all x]
  have hg_Lp_zero : g_Lp = 0 := ℱ.symm.injective (by simpa [G_Lp] using hG_zero)
  apply Lp.ext; filter_upwards [hg₂.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))]
    with ξ hgξ h0; rw [h0, Pi.zero_apply]
  have hg0 : damp ξ * φ ξ = 0 := by
    change g_Lp ξ = damp ξ * φ ξ at hgξ; rw [← hgξ, hg_Lp_zero]; exact h0
  exact (mul_eq_zero.mp hg0).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

/-- **Spacetime open-set non-vanishing (general spacetime domain)**: if `W` is nonempty and open
in `ℝ × EuclideanSpace ℝ (Fin d)` and `posFreqEvolution d m p.1 φ p.2 = 0` a.e. on `W`, `φ = 0`. -/
theorem eq_zero_of_posFreqEvolution_ae_zero_on_spacetimeOpen {d : ℕ} {m : ℝ}
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hWopen : IsOpen W) (hWne : W.Nonempty)
    (hzero : ∀ᵐ p ∂(volume.prod volume), p ∈ W → posFreqEvolution d m p.1 φ p.2 = 0) : φ = 0 := by
  obtain ⟨⟨t₀, x₀⟩, hp₀⟩ := hWne
  obtain ⟨V, U, hVopen, hUopen, ht₀, hx₀, hprod_sub⟩ := isOpen_prod_iff.mp hWopen t₀ x₀ hp₀
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hVopen t₀ ht₀
  have hIoo_sub : Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ V := by rwa [Real.ball_eq_Ioo] at hball_sub
  have hab : t₀ - ε < t₀ + ε := by linarith
  have hae_slice : ∀ᵐ t ∂volume, t ∈ Set.Ioo (t₀ - ε) (t₀ + ε) →
      ∀ᵐ x ∂volume, x ∈ U → posFreqEvolution d m t φ x = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with t ht htIoo
    filter_upwards [ht] with x hx hxU using hx (hprod_sub ⟨hIoo_sub htIoo, hxU⟩)
  have hall_t := posFreqEvolution_ae_zero_on_of_ae_Ioo hUopen.measurableSet hab hae_slice
  exact eq_zero_of_posFreqEvolution_ae_zero_on_open hUopen ⟨x₀, hx₀⟩ hab (fun t _ ↦ hall_t t)

/-! ### Section 4: Single-time anti-localization for affine matrix dispersion eigenstates -/

private lemma isPreconnected_slitStrip {a : ℝ} (ha : 0 < a) :
    IsPreconnected {z : ℂ | z.re ≠ 0 ∨ |z.im| < a} := by
  let U_pos : Set ℂ := Complex.reCLM ⁻¹' Set.Ioi 0; let U_neg : Set ℂ := Complex.reCLM ⁻¹' Set.Iio 0
  let U_mid : Set ℂ := Complex.imCLM ⁻¹' Set.Ioo (-a) a
  have hpos : IsPreconnected U_pos :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hneg : IsPreconnected U_neg :=
    ((convex_Iio (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hmid : IsPreconnected U_mid :=
    ((convex_Ioo (-a) a).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have h12 := IsPreconnected.union (1 : ℂ) (by simp [U_pos]) (by simp [U_mid, ha]) hpos hmid
  have h123 := IsPreconnected.union (-1 : ℂ) (Or.inr (by simp [U_mid, ha])) (by simp [U_neg])
    h12 hneg
  have heq : {z : ℂ | z.re ≠ 0 ∨ |z.im| < a} = (U_pos ∪ U_mid) ∪ U_neg := by
    ext z; change (z.re ≠ 0 ∨ |z.im| < a) ↔ (0 < z.re ∨ -a < z.im ∧ z.im < a) ∨ z.re < 0
    rw [abs_lt, ne_iff_lt_or_gt]; tauto
  rwa [heq]

/-- **Single-time compact-support impossibility (negative-energy dispersion)**: for `d ≥ 1` and
`0 < m`, no nonzero state supported in `Metric.ball 0 R` solves `(H₀ + ∑ ξⱼ Hⱼ) 𝓕ψ = -ωₘ 𝓕ψ`. -/
theorem eq_zero_of_hasCompactSupport_of_negDispersionEigenstate {d k : ℕ} [NeZero d] {m R : ℝ}
    (hm : 0 < m) (H₀ : Matrix (Fin k) (Fin k) ℂ) (H_dir : Fin d → Matrix (Fin k) (Fin k) ℂ)
    {ψ : Fin k → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hsupp : ∀ b : Fin k, ∀ᵐ x ∂volume, x ∉ Metric.ball 0 R → ψ b x = 0)
    (heig : ∀ᵐ ξ ∂volume, (H₀ + ∑ j : Fin d, (ξ j : ℂ) • H_dir j) *ᵥ
        (fun b ↦ Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (ψ b) ξ) =
      -(relativisticDispersion d m ξ : ℂ) •
        (fun b ↦ Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (ψ b) ξ)) : ψ = 0 := by
  let B : Set (Euc d) := Metric.ball 0 R; let u : Fin k → Euc d → ℂ := fun b ↦ B.indicator ⇑(ψ b)
  have hu_ae : ∀ b : Fin k, u b =ᵐ[volume] ⇑(ψ b) := fun b ↦ by
    filter_upwards [hsupp b] with x hx
    by_cases hxB : x ∈ B; · simp [u, Set.indicator_of_mem hxB]
    · simp [u, Set.indicator_of_notMem hxB, hx hxB]
  have hu₂ : ∀ b : Fin k, MemLp (u b) 2 volume := fun b ↦ (Lp.memLp (ψ b)).ae_eq (hu_ae b).symm
  have hu₁ : ∀ b : Fin k, Integrable (u b) volume := fun b ↦
    memLp_one_iff_integrable.mp ((hu₂ b).mono_exponent_of_measure_support_ne_top
      (fun _ hx ↦ Set.indicator_of_notMem hx _) measure_ball_lt_top.ne (by norm_num))
  have hfour_ae : ∀ b : Fin k, ⇑(Lp.fourierTransformₗᵢ (Euc d) ℂ (ψ b)) =ᵐ[volume] 𝓕 (u b) :=
    fun b ↦ by
      rw [← Lp.ext ((hu₂ b).coeFn_toLp.trans (hu_ae b))]; exact (hu₁ b).coeFn_fourier_toLp (hu₂ b)
  have hcoord : ∀ j : Fin d, Continuous fun ζ : Euc d ↦ ζ.ofLp j :=
    fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
  have hfu : ∀ c : Fin k, Continuous (𝓕 (u c)) := fun c ↦ (hu₁ c).continuous_fourier
  have hdisp := continuous_relativisticDispersion d m
  have heig_all : ∀ ξ : Euc d, (H₀ + ∑ j : Fin d, (ξ j : ℂ) • H_dir j) *ᵥ (fun b ↦ 𝓕 (u b) ξ) =
      -(relativisticDispersion d m ξ : ℂ) • (fun b ↦ 𝓕 (u b) ξ) := congrFun <|
    ((by dsimp [mulVec, dotProduct]; fun_prop : Continuous fun ξ : Euc d ↦
      (H₀ + ∑ j : Fin d, (ξ j : ℂ) • H_dir j) *ᵥ (fun b ↦ 𝓕 (u b) ξ)).ae_eq_iff_eq volume
      (by fun_prop : Continuous fun ξ : Euc d ↦
        -(relativisticDispersion d m ξ : ℂ) • (fun b ↦ 𝓕 (u b) ξ))).mp <| by
      filter_upwards [heig, ae_all_iff.mpr hfour_ae] with ξ hξ hfour; rwa [funext hfour] at hξ
  let i₀ : Fin d := 0
  have hfour_zero : ∀ ξ : Euc d, ∀ b : Fin k, 𝓕 (u b) ξ = 0 := fun ξ₀ ↦ by
    let η : Euc d := WithLp.toLp 2 (Function.update ξ₀.ofLp i₀ 0)
    let slice : ℝ → Euc d := fun t ↦ WithLp.toLp 2 (Function.update η.ofLp i₀ t)
    let a : ℝ := Real.sqrt ((∑ j ∈ Finset.univ.erase i₀, η j ^ 2) + m ^ 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : a ^ 2 = (∑ j ∈ Finset.univ.erase i₀, η j ^ 2) + m ^ 2 :=
      Real.sq_sqrt (by positivity)
    let α : Euc d → ℝ := fun x ↦ -2 * Real.pi * ∑ j ∈ Finset.univ.erase i₀, x j * η j
    let b_lin : Euc d → ℂ := fun x ↦ -2 * Real.pi * Complex.I * (x i₀ : ℂ)
    let f : Fin k → ℂ → ℂ := fun b z ↦ ∫ x, Complex.exp ((α x : ℂ) * I + b_lin x * z) * u b x
    have hf_real : ∀ b : Fin k, ∀ t : ℝ, f b (t : ℂ) = 𝓕 (u b) (slice t) := fun b t ↦ by
      rw [Real.fourier_eq']; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [α, b_lin]; rw [smul_eq_mul]; congr 2
      have hinner : ⟪x, slice t⟫_ℝ = x i₀ * t + ∑ j ∈ Finset.univ.erase i₀, x j * η j := by
        rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp only [RCLike.inner_apply, conj_trivial]; congr 1; · simp [slice, mul_comm]
        · exact Finset.sum_congr rfl fun j hj ↦ by simp [slice, Finset.ne_of_mem_erase hj, mul_comm]
      rw [hinner]; push_cast; ring
    have hf_diff : ∀ b : Fin k, Differentiable ℂ (f b) := fun b ↦ by
      refine differentiable_integral_cexp_ofReal_I_add_mul (by dsimp [α]; fun_prop)
        (by dsimp [b_lin]; fun_prop) (hu₁ b).aestronglyMeasurable fun R₀ hR₀ ↦ ?_
      let M : ℝ := max R 0; let C : ℝ := (1 + 2 * Real.pi * M) * Real.exp (2 * Real.pi * M * R₀)
      refine ⟨fun x ↦ C * ‖u b x‖, (hu₁ b).norm.const_mul C, fun x ↦ ?_⟩; by_cases hxB : x ∈ B
      · have hxi₀ : |x i₀| ≤ M := (PiLp.norm_apply_le x i₀).trans
          ((show ‖x‖ < R by simpa [B, Metric.mem_ball] using hxB).le.trans (le_max_left R 0))
        have hnorm_b : ‖b_lin x‖ ≤ 2 * Real.pi * M := by
          rw [show ‖b_lin x‖ = 2 * Real.pi * |x i₀| by simp [b_lin, abs_of_pos Real.pi_pos]]
          nlinarith [Real.pi_pos]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnorm_b hR₀))
          (Real.exp_nonneg _) (by positivity)) (norm_nonneg _)
      · simp [u, Set.indicator_of_notMem hxB]
    let H_perp : Matrix (Fin k) (Fin k) ℂ := H₀ + ∑ j ∈ Finset.univ.erase i₀, (η j : ℂ) • H_dir j
    let L : Fin k → ℂ → ℂ := fun b z ↦ ((H_perp + z • H_dir i₀) *ᵥ (fun c ↦ f c z)) b
    have hL_diff : ∀ b : Fin k, Differentiable ℂ (L b) := fun b ↦ by
      dsimp [L, mulVec, dotProduct]; fun_prop
    let s : ℂ → ℂ := fun z ↦ ((a : ℂ) ^ 2 + z ^ 2) ^ (1 / 2 : ℂ)
    let Ω : Set ℂ := {z : ℂ | z.re ≠ 0 ∨ |z.im| < a}
    have hΩopen : IsOpen Ω := (isOpen_ne_fun Complex.continuous_re continuous_const).union
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hslit : ∀ z ∈ Ω, (a : ℂ) ^ 2 + z ^ 2 ∈ Complex.slitPlane := fun z hz ↦ by
      rw [Complex.mem_slitPlane_iff]
      have hre : ((a : ℂ) ^ 2 + z ^ 2).re = a ^ 2 + z.re ^ 2 - z.im ^ 2 := by
        simp [sq, Complex.mul_re]; ring
      have him : ((a : ℂ) ^ 2 + z ^ 2).im = 2 * z.re * z.im := by simp [sq, Complex.mul_im]; ring
      rcases hz with hzre | hzim
      · by_cases hzim0 : z.im = 0
        · left; rw [hre, hzim0]; nlinarith [sq_pos_of_pos ha_pos, sq_nonneg z.re]
        · right; rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero hzre) hzim0
      · left; rw [hre]; nlinarith [sq_lt_sq.mpr (by rwa [abs_of_pos ha_pos] : |z.im| < |a|),
          sq_nonneg z.re]
    have hD_zero : ∀ b : Fin k, ∀ z ∈ Ω, L b z + s z * f b z = 0 := fun b ↦ by
      let D : ℂ → ℂ := fun z ↦ L b z + s z * f b z
      have hD_ana : AnalyticOnNhd ℂ D Ω := ((hL_diff b).differentiableOn.analyticOnNhd hΩopen).add
        (((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).cpow analyticOnNhd_const hslit).mul
          ((hf_diff b).differentiableOn.analyticOnNhd hΩopen))
      have hD_real : ∀ t : ℝ, D (t : ℂ) = 0 := fun t ↦ by
        have heq_t := congrFun (heig_all (slice t)) b
        have hH_slice : H₀ + ∑ j : Fin d, ((slice t) j : ℂ) • H_dir j =
            H_perp + (t : ℂ) • H_dir i₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            show (slice t) i₀ = t by simp [slice]]
          have hsum : ∑ j ∈ Finset.univ.erase i₀, ((slice t) j : ℂ) • H_dir j =
              ∑ j ∈ Finset.univ.erase i₀, (η j : ℂ) • H_dir j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [slice, Finset.ne_of_mem_erase hj]
          rw [hsum]; dsimp [H_perp]; abel
        have hnorm_slice : ‖slice t‖ ^ 2 + m ^ 2 = a ^ 2 + t ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            show ‖(slice t) i₀‖ ^ 2 = t ^ 2 by simp [slice]]
          have hsum : ∑ j ∈ Finset.univ.erase i₀, ‖(slice t) j‖ ^ 2 =
              ∑ j ∈ Finset.univ.erase i₀, η j ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ by simp [slice, Finset.ne_of_mem_erase hj]
          rw [hsum, ha_sq]; ring
        have hs_real : s (t : ℂ) = (relativisticDispersion d m (slice t) : ℂ) := by
          dsimp [s]; rw [show (a : ℂ) ^ 2 + (t : ℂ) ^ 2 = ((a ^ 2 + t ^ 2 : ℝ) : ℂ) by
            push_cast; ring, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
            ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
            relativisticDispersion_def, hnorm_slice]
        change ((H_perp + (t : ℂ) • H_dir i₀) *ᵥ (fun c ↦ f c (t : ℂ))) b +
          s (t : ℂ) * f b (t : ℂ) = 0
        simp_rw [hf_real _ t]; rw [← hH_slice, heq_t, hs_real]
        simp only [Pi.smul_apply, smul_eq_mul, neg_mul, neg_add_cancel]
      exact eqOn_zero_of_ray hD_ana (isPreconnected_slitStrip ha_pos) (Or.inr (by simp [ha_pos]) :
        (0 : ℂ) ∈ Ω) one_ne_zero zero_lt_one fun t _ ↦ by rw [zero_add, mul_one]; exact hD_real t
    have hf_imag : ∀ b : Fin k, ∀ y : ℝ, a < y → f b ((y : ℂ) * Complex.I) = 0 := fun b y hy ↦ by
      let z₀ : ℂ := (y : ℂ) * Complex.I; by_contra hfb_ne; let q : ℂ → ℂ := fun z ↦ -L b z / f b z
      have hq_cont : ContinuousAt q z₀ :=
        ((hL_diff b).continuous.continuousAt.neg).div (hf_diff b).continuous.continuousAt hfb_ne
      have hz_tendsto (σ : ℝ) :
          Tendsto (fun x : ℝ ↦ ((σ * x : ℝ) : ℂ) + z₀) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
        simpa using (((Complex.continuous_ofReal.comp (continuous_const.mul
          continuous_id)).tendsto 0).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
      have hs_lim (σ : ℝ) (hσ : σ ≠ 0) :
          Tendsto (fun x : ℝ ↦ s (((σ * x : ℝ) : ℂ) + z₀)) (𝓝[>] (0 : ℝ)) (𝓝 (q z₀)) := by
        refine (hq_cont.tendsto.comp (hz_tendsto σ)).congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          (((hf_diff b).continuous.continuousAt.tendsto.comp (hz_tendsto σ)).eventually_ne hfb_ne)]
          with x hx_pos hfx_ne; dsimp only [Function.comp_apply] at hfx_ne ⊢
        have hD := hD_zero b (((σ * x : ℝ) : ℂ) + z₀)
          (Or.inl (by simp [z₀, mul_ne_zero hσ hx_pos.ne']))
        dsimp [q]; rw [div_eq_iff hfx_ne]; linear_combination -hD
      let z_pos : ℝ → ℂ := fun x ↦ ((1 * x : ℝ) : ℂ) + z₀
      let z_neg : ℝ → ℂ := fun x ↦ (((-1 : ℝ) * x : ℝ) : ℂ) + z₀
      have hs_pos_lim := hs_lim 1 one_ne_zero; have hs_neg_lim := hs_lim (-1) (by norm_num)
      have hy_pos : 0 < y := ha_pos.trans hy
      have hw_im_pos : ∀ {x : ℝ}, 0 < x → 0 < ((a : ℂ) ^ 2 + (z_pos x) ^ 2).im := fun {x} hx ↦ by
        rw [show ((a : ℂ) ^ 2 + (z_pos x) ^ 2).im = 2 * x * y by
          simp [z_pos, z₀, sq, Complex.mul_im]; ring]; positivity
      have hconj_ev : (fun x : ℝ ↦ s (z_neg x)) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun x : ℝ ↦ starRingEnd ℂ (s (z_pos x))) := by
        filter_upwards [self_mem_nhdsWithin] with x hx_pos; let w : ℂ := (a : ℂ) ^ 2 + (z_pos x) ^ 2
        have hw_conj : (a : ℂ) ^ 2 + (z_neg x) ^ 2 = starRingEnd ℂ w := by
          apply Complex.ext <;> simp [w, z_pos, z_neg, z₀, sq]
        have hw_arg : w.arg ≠ Real.pi := fun hpi ↦
          (hw_im_pos hx_pos).ne' (Complex.arg_eq_pi_iff.mp hpi).2
        change ((a : ℂ) ^ 2 + (z_neg x) ^ 2) ^ (1 / 2 : ℂ) = starRingEnd ℂ (w ^ (1 / 2 : ℂ))
        rw [hw_conj, Complex.conj_cpow w (1 / 2 : ℂ) hw_arg]; simp [one_div, map_ofNat]
      have hq_conj : q z₀ = starRingEnd ℂ (q z₀) := tendsto_nhds_unique hs_neg_lim
        (((Complex.continuous_conj.tendsto (q z₀)).comp hs_pos_lim).congr' hconj_ev.symm)
      have hq_im : (q z₀).im = 0 := by have := congrArg Complex.im hq_conj; simp at this; linarith
      have hsq_ev : (fun x : ℝ ↦ s (z_pos x) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun x : ℝ ↦ (a : ℂ) ^ 2 + (z_pos x) ^ 2) := by
        filter_upwards [self_mem_nhdsWithin] with x hx_pos; let w : ℂ := (a : ℂ) ^ 2 + (z_pos x) ^ 2
        have hw_ne : w ≠ 0 := fun h0 ↦ by have := hw_im_pos hx_pos; simp [w, h0] at this
        change (w ^ (1 / 2 : ℂ)) ^ 2 = w; rw [sq, ← Complex.cpow_add _ _ hw_ne]; norm_num
      have hre_eq := congrArg Complex.re (tendsto_nhds_unique (hs_pos_lim.pow 2)
        ((tendsto_const_nhds.add ((hz_tendsto 1).pow 2)).congr' hsq_ev.symm))
      rw [show ((q z₀) ^ 2).re = (q z₀).re ^ 2 by simp [sq, Complex.mul_re, hq_im],
        show ((a : ℂ) ^ 2 + z₀ ^ 2).re = a ^ 2 - y ^ 2 by simp [z₀, sq, Complex.mul_re]; ring]
        at hre_eq; nlinarith [sq_nonneg (q z₀).re,
          sq_lt_sq.mpr (by rw [abs_of_pos ha_pos, abs_of_pos hy_pos]; exact hy : |a| < |y|)]
    intro b; have hf_zero := eqOn_zero_of_ray ((hf_diff b).differentiableOn.analyticOnNhd
      isOpen_univ) isPreconnected_univ (mem_univ (((2 * a : ℝ) : ℂ) * Complex.I)) Complex.I_ne_zero
      zero_lt_one fun t ht ↦ by
        rw [← add_mul, ← Complex.ofReal_add]; exact hf_imag b (2 * a + t) (by linarith [ht.1])
    have hslice_eq : slice (ξ₀ i₀) = ξ₀ := by
      ext j; by_cases hj : j = i₀; · subst hj; simp [slice]
      · simp [slice, η, hj]
    rw [← hslice_eq, ← hf_real b (ξ₀ i₀)]; exact hf_zero (mem_univ _)
  funext b; have hℱ_zero : Lp.fourierTransformₗᵢ (Euc d) ℂ (ψ b) = 0 := Lp.ext <| by
    filter_upwards [hfour_ae b, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))] with ξ h1 h2
    rw [h1, h2, Pi.zero_apply, hfour_zero ξ b]
  exact (Lp.fourierTransformₗᵢ (Euc d) ℂ).injective (by simp [hℱ_zero])

/-- **Single-time compact-support impossibility (positive-energy dispersion)**: for `d ≥ 1` and
`0 < m`, no nonzero state supported in `Metric.ball 0 R` solves `(H₀ + ∑ ξⱼ Hⱼ) 𝓕ψ = ωₘ 𝓕ψ`. -/
theorem eq_zero_of_hasCompactSupport_of_posDispersionEigenstate {d k : ℕ} [NeZero d] {m R : ℝ}
    (hm : 0 < m) (H₀ : Matrix (Fin k) (Fin k) ℂ) (H_dir : Fin d → Matrix (Fin k) (Fin k) ℂ)
    {ψ : Fin k → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hsupp : ∀ b : Fin k, ∀ᵐ x ∂volume, x ∉ Metric.ball 0 R → ψ b x = 0)
    (heig : ∀ᵐ ξ ∂volume, (H₀ + ∑ j : Fin d, (ξ j : ℂ) • H_dir j) *ᵥ
        (fun b ↦ Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (ψ b) ξ) =
      (relativisticDispersion d m ξ : ℂ) •
        (fun b ↦ Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (ψ b) ξ)) : ψ = 0 := by
  refine eq_zero_of_hasCompactSupport_of_negDispersionEigenstate hm (-H₀) (fun j ↦ -H_dir j)
    hsupp <| heig.mono fun ξ hξ ↦ ?_
  rw [show (-H₀ + ∑ j : Fin d, (ξ j : ℂ) • -H_dir j) = -(H₀ + ∑ j : Fin d, (ξ j : ℂ) • H_dir j) by
    simp [Finset.sum_neg_distrib, neg_add_rev, add_comm], Matrix.neg_mulVec, hξ, neg_smul]

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

/-- **Non-vacuity witness**: some Gaussian `φ ≠ 0` satisfies `posFreqEvolution d m t φ ≠ 0`. -/
theorem exists_ne_zero_posFreqEvolution (d : ℕ) (m : ℝ) :
    ∃ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      φ ≠ 0 ∧ ∀ t : ℝ, posFreqEvolution d m t φ ≠ 0 := by
  have hmem := memLp_two_rexp_neg_mul_norm_sq (d := d) (c := 1 / 2) (by norm_num)
  let φ : Lp ℂ 2 (volume : Measure (Euc d)) :=
    hmem.toLp (fun ξ : Euc d ↦ (Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) : ℂ))
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hae : (fun ξ : Euc d ↦ (Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) : ℂ)) =ᵐ[volume] 0 := by
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))] with ξ h1 h2
      rw [← h1, show φ ξ = 0 by rw [h0]; exact h2]; rfl
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _) (congrFun
      (((by fun_prop : Continuous _).ae_eq_iff_eq volume continuous_const).mp hae) 0)
  refine ⟨φ, hφ_ne, fun t ht ↦ hφ_ne ?_⟩
  rw [← norm_eq_zero, ← norm_posFreqEvolution d m t φ, ht, norm_zero]

/-- **Sharpness witness**: some `ψ ≠ 0` in `Lp ℂ 2` vanishes a.e. outside `Metric.ball 0 1`. -/
theorem exists_ne_zero_supported_in_ball (d : ℕ) :
    ∃ ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ψ ≠ 0 ∧ ∀ᵐ x ∂volume, x ∉ Metric.ball 0 1 → ψ x = 0 := by
  let B : Set (Euc d) := Metric.ball (0 : Euc d) 1
  let ψ : Lp ℂ 2 (volume : Measure (Euc d)) := indicatorConstLp 2 Metric.isOpen_ball.measurableSet
    (measure_ball_lt_top (x := (0 : Euc d)) (r := 1)).ne (1 : ℂ)
  refine ⟨ψ, fun h0 ↦ ?_, indicatorConstLp_coeFn_notMem⟩
  have hnorm : ‖ψ‖ = ‖(1 : ℂ)‖ * (volume : Measure (Euc d)).real B ^ (1 / (2 : ℝ≥0∞).toReal) :=
    norm_indicatorConstLp (by norm_num) (by norm_num)
  rw [h0, norm_zero, norm_one, one_mul] at hnorm
  have hpos : 0 < (volume : Measure (Euc d)).real B := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; refine ⟨pos_iff_ne_zero.mpr fun hnull ↦
      Set.notMem_empty (0 : Euc d) (((Metric.isOpen_ball.measure_eq_zero_iff
        (μ := (volume : Measure (Euc d)))).mp hnull) ▸ Metric.mem_ball_self zero_lt_one),
      measure_ball_lt_top⟩
  linarith [Real.rpow_pos_of_pos hpos (1 / (2 : ℝ≥0∞).toReal)]
end MeasureTheory
