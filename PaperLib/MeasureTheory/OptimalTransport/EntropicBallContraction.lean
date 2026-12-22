/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.MeasureTheory.Integral.StrongLogConcave.Covariance
import PaperLib.MeasureTheory.OptimalTransport.EntropicSchrodinger
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Strong.Basic
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Entropic Schrödinger Potentials and Covariance Contraction on Closed Balls

This file proves the existence, `C^∞` regularity, marginal identities, gradient and Hessian
representations, and Chewi--Pooladian covariance contraction bound for the regularized entropic
Schrödinger potentials between a Gaussian-regularized measure
`μ_δ(dx) ∝ exp(-(V(x) + (δ / 2) ‖x‖²)) dx` (with `∇² V ≤ α I`) and a closed-ball-truncated
strongly log-concave measure `ν_R(dy) ∝ 1_{‖y‖ ≤ R} exp(-W(y)) dy` (with `∇² W ≥ β I`).

Existence of the Schrödinger potentials is established via the Schauder fixed-point theorem
(`TauCeti.schauderFixedPoint_closedConvex_continuousOn`) and Arzelà--Ascoli compactness
(`BoundedContinuousFunction.arzela_ascoli₂`) for the normalized Sinkhorn operator on continuous
functions on the closed ball `B̄(0, R)`, followed by Tonelli's theorem to identify the
normalization constant as zero. The sharp Hessian bound `∇²(ε φ) ≤ √((α + δ) / β) I` is proved
by bootstrapping the conditional Brascamp--Lieb variance upper bound
(`MeasureTheory.StrongConvexOn.condVariance_inner_le`) against the directional variance lower
bound (`PaperLib.MeasureTheory.variance_inner_ge_of_hessian_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.MeasureTheory.exists_schrodingerPotentials_ball_contraction`: existence, smoothness,
  marginal normalization, first- and second-moment formulas, convexity, and Chewi--Pooladian
  Hessian contraction bound for regularized entropic Schrödinger potentials.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient InnerProductSpace NNReal

universe u

namespace PaperLib.MeasureTheory

section BasicHelpers

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Addition rule for `HasGradientAt`. -/
private lemma hasGradientAt_add [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

/-- Subtraction rule for `HasGradientAt`. -/
private lemma hasGradientAt_sub [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z - g z) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

/-- Gradient of `x ↦ (c / 2) * ‖x‖ ^ 2` equals `c • x`. -/
private lemma hasGradientAt_half_mul_norm_sq [CompleteSpace E] (c : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • InnerProductSpace.toDual ℝ E x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hEq : (fun t : E ↦ ⟪id t, id t⟫_ℝ) = fun z : E ↦ ‖z‖ ^ 2 := by
      ext z; exact real_inner_self_eq_norm_sq z
    rw [hEq] at h
    convert h using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
  convert h1.const_mul (c / 2) using 1
  ext v
  simp only [smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
  ring

/-- `ContDiff ℝ ∞` of `x ↦ ‖x‖ ^ 2` on a real inner product space. -/
private lemma contDiff_norm_sq_infty : ContDiff ℝ ∞ (fun x : E ↦ ‖x‖ ^ 2) := by
  have hEq : (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫_ℝ := by
    ext x; exact (real_inner_self_eq_norm_sq x).symm
  rw [hEq]
  exact contDiff_id.inner ℝ contDiff_id

/-- `∇ (fun z ↦ c * f z) x = c • ∇ f x`. -/
private lemma gradient_const_mul [CompleteSpace E] {f : E → ℝ} (c : ℝ) {x : E}
    (hf : DifferentiableAt ℝ f x) :
    ∇ (fun z ↦ c * f z) x = c • ∇ f x := by
  have h : HasGradientAt (fun z ↦ c * f z) (c • ∇ f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hf.hasGradientAt.hasFDerivAt).const_mul c using 1
    ext v
    simp
  exact h.gradient

/-- `fderiv` of `∇ (fun z ↦ c * f z)` scales linearly by `c`. -/
private lemma fderiv_gradient_const_mul [CompleteSpace E] {f : E → ℝ} (c : ℝ)
    (hf : ContDiff ℝ 2 f) (x v : E) :
    fderiv ℝ (∇ (fun z ↦ c * f z)) x v = c • fderiv ℝ (∇ f) x v := by
  have hfun : ∇ (fun z ↦ c * f z) = fun z ↦ c • ∇ f z := by
    ext z
    exact gradient_const_mul c (hf.differentiable (by norm_num) z)
  rw [hfun]
  have hdiff : DifferentiableAt ℝ (∇ f) x := by
    have h1 : ContDiff ℝ 1 (∇ f) := by
      have hg : ∇ f = fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z) := by
        ext z; rfl
      rw [hg]
      exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num))
    exact h1.differentiable one_ne_zero x
  have hfd : HasFDerivAt (fun z ↦ c • ∇ f z) (c • fderiv ℝ (∇ f) x) x :=
    hdiff.hasFDerivAt.const_smul c
  rw [hfd.fderiv, smul_apply]

/-- `StrongConvexOn s κ f` follows from a global Hessian lower bound `∇² f ≥ κ I`. -/
private lemma strongConvexOn_of_hessian_ge [CompleteSpace E] {s : Set E} (hs : Convex ℝ s)
    {f : E → ℝ} {κ : ℝ} (hf : ContDiff ℝ 2 f)
    (hhess : ∀ y v : E, κ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) y v, v⟫_ℝ) :
    StrongConvexOn s κ f := by
  rw [strongConvexOn_iff_convex]
  let g : E → ℝ := fun y ↦ f y - (κ / 2) * ‖y‖ ^ 2
  have hgrad_g : ∀ y : E, HasGradientAt g (∇ f y - κ • y) y := fun y ↦
    hasGradientAt_sub (hf.differentiable (by norm_num) y).hasGradientAt
      (hasGradientAt_half_mul_norm_sq κ y)
  have hgrad_eq : ∇ g = fun y ↦ ∇ f y - κ • y := funext fun y ↦ (hgrad_g y).gradient
  have hgrad_f_diff : ∀ y : E, DifferentiableAt ℝ (∇ f) y := fun y ↦ by
    have h1 : ContDiff ℝ 1 (∇ f) := by
      have hg : ∇ f = fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z) := by
        ext z; rfl
      rw [hg]
      exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num))
    exact h1.differentiable one_ne_zero y
  have hH : ∀ y : E, HasFDerivAt (∇ g)
      (fderiv ℝ (∇ f) y - κ • ContinuousLinearMap.id ℝ E) y := fun y ↦ by
    rw [hgrad_eq]
    exact (hgrad_f_diff y).hasFDerivAt.sub ((hasFDerivAt_id y).const_smul κ)
  have hconv_univ : ConvexOn ℝ Set.univ g :=
    TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun y _ ↦ (hgrad_g y).differentiableAt)
      (fun y _ ↦ hH y)
      (fun y _ v ↦ by
        simp only [_root_.sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
          inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        linarith [hhess y v])
  exact hconv_univ.subset (subset_univ s) hs

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Pointwise integrability criterion against `ρ.withDensity (ENNReal.ofReal ∘ g)`. -/
private lemma integrable_withDensity_ofReal_iff [MeasurableSpace E] {ρ : Measure E}
    {g : E → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {f : E → ℝ} :
    Integrable f (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) ↔
      Integrable (fun x ↦ g x * f x) ρ := by
  rw [integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp hg_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  constructor <;> intro h <;> refine h.congr (ae_of_all _ fun x ↦ ?_)
  · dsimp only; rw [ENNReal.toReal_ofReal (hg_nn x), mul_comm]
  · dsimp only; rw [ENNReal.toReal_ofReal (hg_nn x), mul_comm]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Bochner integral against `ρ.withDensity (ENNReal.ofReal ∘ g)`. -/
private lemma integral_withDensity_ofReal [MeasurableSpace E] {ρ : Measure E}
    {g : E → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} :
    ∫ x, f x ∂(ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, g x • f x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp hg_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nn x)]

end BasicHelpers

section RegularizedMeasures

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Regularized Gaussian-tilted measure `μ_δ` is a probability measure with all
polynomial-exponential moments finite. -/
private lemma regularized_mu_props {V : E → ℝ} {μ : Measure E} {α δ : ℝ}
    [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hV_cd : ContDiff ℝ ∞ V) (hα : 0 < α) (hδ : 0 < δ)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2) :
    let Z_δ : ℝ := ∫ x : E, Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) ∂volume
    let μ_δ : Measure E :=
      volume.withDensity fun x ↦
        ENNReal.ofReal (Z_δ⁻¹ * Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)))
    0 < Z_δ ∧ IsProbabilityMeasure μ_δ ∧
    ∀ (M : ℝ) (n : ℕ), Integrable (fun x : E ↦ ‖x‖ ^ n * Real.exp (M * ‖x‖)) μ_δ := by
  intro Z_δ μ_δ
  obtain ⟨CV, hCV_pos, hCV⟩ :=
    exp_neg_le_of_hessian_le hμ (hV_cd.of_le (by simp)) hα hV_hess
  have hwt_cont : Continuous (fun x : E ↦ Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2))) := by
    have h1 : Continuous (fun x : E ↦ V x + (δ / 2) * ‖x‖ ^ 2) :=
      hV_cd.continuous.add (continuous_const.mul (continuous_norm.pow 2))
    exact Real.continuous_exp.comp h1.neg
  have hmom_vol : ∀ (M : ℝ) (n : ℕ),
      Integrable (fun x : E ↦
        Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) * (‖x‖ ^ n * Real.exp (M * ‖x‖))) volume := by
    intro M n
    have hcont : Continuous (fun x : E ↦
        Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) * (‖x‖ ^ n * Real.exp (M * ‖x‖))) :=
      hwt_cont.mul ((continuous_norm.pow n).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_norm)))
    refine ((integrable_norm_pow_mul_exp_gaussian hδ M n).const_mul CV).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsplit : Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) * Real.exp (M * ‖x‖) =
        Real.exp (-V x) * Real.exp (M * ‖x‖ - (δ / 2) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) * (‖x‖ ^ n * Real.exp (M * ‖x‖))
        = ‖x‖ ^ n * (Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) * Real.exp (M * ‖x‖)) := by ring
      _ = ‖x‖ ^ n * (Real.exp (-V x) * Real.exp (M * ‖x‖ - (δ / 2) * ‖x‖ ^ 2)) := by rw [hsplit]
      _ ≤ ‖x‖ ^ n * (CV * Real.exp (M * ‖x‖ - (δ / 2) * ‖x‖ ^ 2)) := by
          gcongr; exact hCV x
      _ = CV * (‖x‖ ^ n * Real.exp (M * ‖x‖ - (δ / 2) * ‖x‖ ^ 2)) := by ring
  have hwt_int : Integrable (fun x : E ↦ Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2))) volume := by
    simpa only [pow_zero, zero_mul, Real.exp_zero, mul_one] using hmom_vol 0 0
  have hZ_pos : 0 < Z_δ := by
    have hsupp : Function.support (fun x : E ↦ Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2))) =
        Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    have huniv : 0 < volume (Set.univ : Set E) :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) zero_lt_one)
        (measure_mono (subset_univ _))
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hwt_int).mpr
      (by rwa [hsupp])
  have hμ_prob : IsProbabilityMeasure μ_δ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hdens_int : Integrable
        (fun x : E ↦ Z_δ⁻¹ * Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2))) volume :=
      hwt_int.const_mul Z_δ⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hdens_int (ae_of_all _ fun _ ↦ by positivity)]
    rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
  have hmom_mu : ∀ (M : ℝ) (n : ℕ),
      Integrable (fun x : E ↦ ‖x‖ ^ n * Real.exp (M * ‖x‖)) μ_δ := fun M n ↦ by
    have hmeas_g : Measurable (fun x : E ↦ Z_δ⁻¹ * Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2))) :=
      (continuous_const.mul hwt_cont).measurable
    dsimp only [μ_δ]
    rw [integrable_withDensity_ofReal_iff hmeas_g (fun _ ↦ by positivity)]
    simpa only [mul_assoc] using (hmom_vol M n).const_mul Z_δ⁻¹
  exact ⟨hZ_pos, hμ_prob, hmom_mu⟩

/-- Ball-truncated measure `ν_R` is a probability measure supported on `closedBall 0 R`. -/
private lemma regularized_nu_props {W : E → ℝ} {R : ℝ}
    (hW_cd : ContDiff ℝ ∞ W) (hR : 0 < R) :
    let K : Set E := Metric.closedBall (0 : E) R
    let Z_R : ℝ := ∫ y in K, Real.exp (-W y) ∂volume
    let ν_R : Measure E :=
      (volume.restrict K).withDensity fun y ↦ ENNReal.ofReal (Z_R⁻¹ * Real.exp (-W y))
    0 < Z_R ∧ IsProbabilityMeasure ν_R ∧ ∀ᵐ y ∂ν_R, y ∈ K := by
  intro K Z_R ν_R
  have hcont : Continuous (fun y : E ↦ Real.exp (-W y)) :=
    Real.continuous_exp.comp hW_cd.continuous.neg
  have hint : Integrable (fun y : E ↦ Real.exp (-W y)) (volume.restrict K) :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)
  have hZ_pos : 0 < Z_R := by
    have hsupp : Function.support (fun y : E ↦ Real.exp (-W y)) = Set.univ := by
      ext y; simp [(Real.exp_pos _).ne']
    have hK_pos : 0 < (volume.restrict K) Set.univ := by
      rw [Measure.restrict_apply_univ]
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) hR)
        (measure_mono Metric.ball_subset_closedBall)
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint).mpr
      (by rwa [hsupp])
  have hν_prob : IsProbabilityMeasure ν_R := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hdens_int : Integrable (fun y : E ↦ Z_R⁻¹ * Real.exp (-W y)) (volume.restrict K) :=
      hint.const_mul Z_R⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hdens_int (ae_of_all _ fun _ ↦ by positivity)]
    rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
  have hae_K : ∀ᵐ y ∂ν_R, y ∈ K := by
    rw [ae_iff]
    change ν_R Kᶜ = 0
    rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
    have hzero : (volume.restrict K).restrict Kᶜ = 0 := by
      rw [Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet.compl,
        compl_inter_self, Measure.restrict_empty]
    rw [hzero, lintegral_zero_measure]
  exact ⟨hZ_pos, hν_prob, hae_K⟩

end RegularizedMeasures

section SchauderSinkhorn

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Extending a bounded continuous function on a closed set `K` by `0` outside `K` is measurable. -/
private lemma measurable_extClosed {K : Set E} [DecidablePred (· ∈ K)]
    (hK : IsClosed K) (f : K →ᵇ ℝ) :
    Measurable (fun y : E ↦ if hy : y ∈ K then f ⟨y, hy⟩ else 0) := by
  intro s hs
  classical
  have hpre : (fun y : E ↦ if hy : y ∈ K then f ⟨y, hy⟩ else 0) ⁻¹' s =
      (Subtype.val '' (f ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then Kᶜ else ∅) := by
    ext y
    by_cases hy : y ∈ K
    · simp [hy]
    · simp only [mem_preimage, hy, ↓reduceDIte, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      split_ifs with h0 <;> simp [h0, hy]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · have hmeas_sub : MeasurableSet (f ⁻¹' s) := f.continuous.measurable hs
    exact (MeasurableEmbedding.subtypeVal hK.measurableSet).measurableSet_image.mpr hmeas_sub
  · split_ifs
    · exact hK.measurableSet.compl
    · exact MeasurableSet.empty

/-- Existence of smooth Schrödinger potentials `(φ, ψ)` between a measure `μ_δ` with all
polynomial-exponential moments finite and a probability measure `ν_R` supported on
`closedBall 0 R`. -/
private lemma exists_schrodingerPotentials_of_ball_support
    {μ_δ ν_R : Measure E} {ε R : ℝ}
    [IsProbabilityMeasure μ_δ] [IsProbabilityMeasure ν_R]
    (hε : 0 < ε) (hR : 0 < R)
    (hμ_mom : ∀ (M : ℝ) (n : ℕ), Integrable (fun x : E ↦ ‖x‖ ^ n * Real.exp (M * ‖x‖)) μ_δ)
    (hν_supp : ∀ᵐ y ∂ν_R, y ∈ Metric.closedBall (0 : E) R) :
    ∃ φ ψ : E → ℝ,
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x : E, |φ x - φ 0| ≤ (R / ε) * ‖x‖) ∧
      (∀ x : E, φ x = Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ∂ν_R)) ∧
      (∀ y : E, ψ y = Real.log (∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x) ∂μ_δ)) ∧
      (∀ x : E, ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) ∂ν_R = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) ∂μ_δ = 1) ∧
      (∀ x : E, ∇ φ x = ε⁻¹ • ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) • y ∂ν_R) ∧
      (∀ x v : E,
        ⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ =
          ε⁻¹ ^ 2 * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) *
            ⟪y - ε • ∇ φ x, v⟫_ℝ ^ 2 ∂ν_R) ∧
      (∀ x v : E,
        ⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ =
          ε⁻¹ ^ 2 * ProbabilityTheory.variance (fun y : E ↦ ⟪y, v⟫_ℝ)
            (ν_R.withDensity fun y ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y)))) ∧
      (∀ y v : E,
        ⟪fderiv ℝ (∇ ψ) y v, v⟫_ℝ =
          ε⁻¹ ^ 2 * ProbabilityTheory.variance (fun x : E ↦ ⟪x, v⟫_ℝ)
            (μ_δ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y)))) := by
  classical
  let K : Set E := Metric.closedBall (0 : E) R
  have hK_closed : IsClosed K := Metric.isClosed_closedBall
  have hK_compact : IsCompact K := isCompact_closedBall (0 : E) R
  have hK_conv : Convex ℝ K := convex_closedBall (0 : E) R
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let y0 : K := ⟨0, Metric.mem_closedBall_self hR.le⟩
  let extK : (K →ᵇ ℝ) → E → ℝ := fun f y ↦ if hy : y ∈ K then f ⟨y, hy⟩ else 0
  have hextK_meas : ∀ f : K →ᵇ ℝ, Measurable (extK f) := fun f ↦ measurable_extClosed hK_closed f
  -- Moment bound against `ν_R` for any `f : K →ᵇ ℝ`.
  have hν_mom_ext : ∀ (f : K →ᵇ ℝ) (M : ℝ) (n : ℕ),
      Integrable (fun y : E ↦ ‖y‖ ^ n * Real.exp (M * ‖y‖ - extK f y)) ν_R := fun f M n ↦ by
    have hmeas : Measurable (fun y : E ↦ ‖y‖ ^ n * Real.exp (M * ‖y‖ - extK f y)) :=
      (continuous_norm.pow n).measurable.mul
        (Real.measurable_exp.comp
          ((continuous_const.mul continuous_norm).measurable.sub (hextK_meas f)))
    refine (integrable_const (R ^ n * Real.exp (|M| * R + ‖f‖))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hν_supp] with y hy
    have hy_norm : ‖y‖ ≤ R := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
    rw [Real.norm_of_nonneg (by positivity)]
    have hfy : -extK f y ≤ ‖f‖ := by
      have hyK : y ∈ K := hy
      rw [show extK f y = f ⟨y, hyK⟩ from by dsimp only [extK]; split_ifs; rfl]
      have hle := BoundedContinuousFunction.norm_coe_le_norm f ⟨y, hyK⟩
      rw [Real.norm_eq_abs] at hle
      linarith [neg_abs_le (f ⟨y, hyK⟩)]
    have hMy : M * ‖y‖ ≤ |M| * R := by
      calc M * ‖y‖ ≤ |M| * ‖y‖ := mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg y)
        _ ≤ |M| * R := mul_le_mul_of_nonneg_left hy_norm (abs_nonneg M)
    have hpow : ‖y‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg y) hy_norm n
    have hexp : Real.exp (M * ‖y‖ - extK f y) ≤ Real.exp (|M| * R + ‖f‖) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
  -- First Sinkhorn half-step `A f`.
  let ZA : (K →ᵇ ℝ) → E → ℝ := fun f x ↦ ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - extK f y) ∂ν_R
  let A : (K →ᵇ ℝ) → E → ℝ := fun f x ↦ Real.log (ZA f x)
  have hA_props : ∀ f : K →ᵇ ℝ,
      (∀ x : E, 0 < ZA f x) ∧
      (∀ x : E, ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - A f x - extK f y) ∂ν_R = 1) ∧
      ContDiff ℝ ∞ (A f) := fun f ↦ by
    have h := logIntegral_exp_properties hε (hextK_meas f) (hν_mom_ext f)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hA_int : ∀ (f : K →ᵇ ℝ) (x : E),
      Integrable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - extK f y)) ν_R := fun f x ↦ by
    have hmeas : Measurable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - extK f y)) :=
      Real.measurable_exp.comp
        (((continuous_const.inner continuous_id).measurable.div_const ε).sub (hextK_meas f))
    refine (hν_mom_ext f (‖x‖ / ε) 0).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
    refine Real.exp_le_exp.mpr ?_
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hdiv : ⟪x, y⟫_ℝ / ε ≤ (‖x‖ / ε) * ‖y‖ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hcs hε.le
    linarith
  -- Uniform oscillation bound `|A f x - A f 0| ≤ (R / ε) * ‖x‖`, independent of `f`.
  have hA_osc : ∀ (f : K →ᵇ ℝ) (x : E), |A f x - A f 0| ≤ (R / ε) * ‖x‖ := fun f x ↦ by
    have hZ0 : 0 < ZA f 0 := (hA_props f).1 0
    have hZx : 0 < ZA f x := (hA_props f).1 x
    have hup : ZA f x ≤ Real.exp ((R / ε) * ‖x‖) * ZA f 0 := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hA_int f x) ((hA_int f 0).const_mul _) ?_
      filter_upwards [hν_supp] with y hy
      have hy_norm : ‖y‖ ≤ R := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * R :=
        (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg x))
      have hdiv : ⟪x, y⟫_ℝ / ε ≤ (R / ε) * ‖x‖ := by
        rw [div_mul_eq_mul_div, mul_comm R ‖x‖]
        exact div_le_div_of_nonneg_right hcs hε.le
      simp only [inner_zero_left, zero_div, zero_sub]
      linarith
    have hlo : Real.exp (-((R / ε) * ‖x‖)) * ZA f 0 ≤ ZA f x := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hA_int f 0).const_mul _) (hA_int f x) ?_
      filter_upwards [hν_supp] with y hy
      have hy_norm : ‖y‖ ≤ R := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcs : -⟪x, y⟫_ℝ ≤ ‖x‖ * R := by
        calc -⟪x, y⟫_ℝ = ⟪-x, y⟫_ℝ := by rw [inner_neg_left]
          _ ≤ ‖-x‖ * ‖y‖ := real_inner_le_norm (-x) y
          _ = ‖x‖ * ‖y‖ := by rw [norm_neg]
          _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg x)
      have hdiv : -((R / ε) * ‖x‖) ≤ ⟪x, y⟫_ℝ / ε := by
        rw [div_mul_eq_mul_div, mul_comm R ‖x‖, ← neg_div]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
      simp only [inner_zero_left, zero_div, zero_sub]
      linarith
    have hlog_up : A f x - A f 0 ≤ (R / ε) * ‖x‖ := by
      have h1 := Real.log_le_log hZx hup
      rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at h1
      linarith
    have hlog_lo : -((R / ε) * ‖x‖) ≤ A f x - A f 0 := by
      have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ0) hlo
      rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at h1
      linarith
    exact abs_le.mpr ⟨hlog_lo, hlog_up⟩
  -- 1-Lipschitz contraction of `A` in `f`.
  have hA_lip : ∀ (f₁ f₂ : K →ᵇ ℝ) (x : E), |A f₁ x - A f₂ x| ≤ dist f₁ f₂ := fun f₁ f₂ x ↦ by
    have hone : ∀ (g₁ g₂ : K →ᵇ ℝ), A g₁ x - A g₂ x ≤ dist g₁ g₂ := fun g₁ g₂ ↦ by
      have hZ1 : 0 < ZA g₁ x := (hA_props g₁).1 x
      have hZ2 : 0 < ZA g₂ x := (hA_props g₂).1 x
      have hle : ZA g₁ x ≤ Real.exp (dist g₁ g₂) * ZA g₂ x := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hA_int g₁ x) ((hA_int g₂ x).const_mul _) ?_
        filter_upwards [hν_supp] with y hy
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hyK : y ∈ K := hy
        rw [show extK g₁ y = g₁ ⟨y, hyK⟩ from by dsimp only [extK]; split_ifs; rfl,
          show extK g₂ y = g₂ ⟨y, hyK⟩ from by dsimp only [extK]; split_ifs; rfl]
        have hd := BoundedContinuousFunction.dist_coe_le_dist (f := g₁) (g := g₂) ⟨y, hyK⟩
        rw [Real.dist_eq] at hd
        linarith [neg_abs_le (g₁ ⟨y, hyK⟩ - g₂ ⟨y, hyK⟩)]
      have hlog := Real.log_le_log hZ1 hle
      rw [Real.log_mul (Real.exp_pos _).ne' hZ2.ne', Real.log_exp] at hlog
      linarith
    exact abs_le.mpr ⟨by linarith [hone f₂ f₁, dist_comm f₁ f₂], hone f₁ f₂⟩
  -- Second Sinkhorn half-step `B g` for any measurable `g` with linear growth.
  let ZB : (E → ℝ) → E → ℝ := fun g y ↦ ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - g x) ∂μ_δ
  let B : (E → ℝ) → E → ℝ := fun g y ↦ Real.log (ZB g y)
  have hμ_mom_lin : ∀ {g : E → ℝ} {C₁ C₂ : ℝ}, Measurable g → (∀ x, |g x| ≤ C₁ + C₂ * ‖x‖) →
      ∀ (M : ℝ) (n : ℕ), Integrable (fun x : E ↦ ‖x‖ ^ n * Real.exp (M * ‖x‖ - g x)) μ_δ := by
    intro g C₁ C₂ hg_meas hg_bd M n
    have hmeas : Measurable (fun x : E ↦ ‖x‖ ^ n * Real.exp (M * ‖x‖ - g x)) :=
      (continuous_norm.pow n).measurable.mul
        (Real.measurable_exp.comp ((continuous_const.mul continuous_norm).measurable.sub hg_meas))
    refine ((hμ_mom (M + C₂) n).const_mul (Real.exp C₁)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hgx : -g x ≤ C₁ + C₂ * ‖x‖ := le_trans (neg_le_abs (g x)) (hg_bd x)
    calc ‖x‖ ^ n * Real.exp (M * ‖x‖ - g x)
        ≤ ‖x‖ ^ n * Real.exp (C₁ + (M + C₂) * ‖x‖) := by
          gcongr; linarith
      _ = Real.exp C₁ * (‖x‖ ^ n * Real.exp ((M + C₂) * ‖x‖)) := by
          rw [Real.exp_add]; ring
  have hB_props : ∀ {g : E → ℝ} {C₁ C₂ : ℝ}, Measurable g → (∀ x, |g x| ≤ C₁ + C₂ * ‖x‖) →
      (∀ y : E, 0 < ZB g y) ∧
      (∀ y : E, ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - g x - B g y) ∂μ_δ = 1) ∧
      ContDiff ℝ ∞ (B g) ∧
      (∀ y : E, ∇ (B g) y = ε⁻¹ • ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - B g y - g x) • x ∂μ_δ) ∧
      (∀ y v : E,
        ⟪fderiv ℝ (∇ (B g)) y v, v⟫_ℝ =
          ε⁻¹ ^ 2 * ProbabilityTheory.variance (fun x : E ↦ ⟪x, v⟫_ℝ)
            (μ_δ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - g x - B g y)))) := by
    intro g C₁ C₂ hg_meas hg_bd
    have h := logIntegral_exp_properties hε hg_meas (hμ_mom_lin hg_meas hg_bd)
    have hZ_eq : (fun y : E ↦ ∫ x : E, Real.exp (⟪y, x⟫_ℝ / ε - g x) ∂μ_δ) = ZB g := by
      ext y; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm])
    have hB_eq : (fun y : E ↦ Real.log (∫ x : E, Real.exp (⟪y, x⟫_ℝ / ε - g x) ∂μ_δ)) = B g := by
      ext y; simp [B, ZB, real_inner_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y; simpa only [← hZ_eq] using h.1 y
    · intro y
      have h1 := h.2.1 y
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).symm.trans h1
      dsimp only; congr 1; rw [real_inner_comm]; simp [B, ZB, real_inner_comm]; ring
    · simpa only [hB_eq] using h.2.2.1
    · intro y
      have h1 := h.2.2.2.1 y
      rw [hB_eq] at h1
      rw [h1]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [real_inner_comm]
    · intro y v
      have h1 := h.2.2.2.2.2 y v
      rw [hB_eq] at h1
      rw [h1]
      congr 2
      ext s _
      refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_) |> fun hme ↦ by rw [hme]
      congr 2; rw [real_inner_comm]; ring
  -- Uniform Lipschitz constant `M_lip` independent of `f`.
  let D₀ : ℝ := ∫ x : E, Real.exp (-(2 * R / ε) * ‖x‖) ∂μ_δ
  let N₀ : ℝ := ∫ x : E, ‖x‖ * Real.exp ((2 * R / ε) * ‖x‖) ∂μ_δ
  have hD₀_int : Integrable (fun x : E ↦ Real.exp (-(2 * R / ε) * ‖x‖)) μ_δ := by
    simpa only [pow_zero, one_mul] using hμ_mom (-(2 * R / ε)) 0
  have hD₀_pos : 0 < D₀ := by
    have hsupp : Function.support (fun x : E ↦ Real.exp (-(2 * R / ε) * ‖x‖)) = Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hD₀_int).mpr
      (by rw [hsupp, measure_univ]; exact zero_lt_one)
  have hN₀_int : Integrable (fun x : E ↦ ‖x‖ * Real.exp ((2 * R / ε) * ‖x‖)) μ_δ := by
    simpa only [pow_one] using hμ_mom (2 * R / ε) 1
  have hN₀_nn : 0 ≤ N₀ := integral_nonneg fun x ↦ by positivity
  let M_lip : ℝ := N₀ / (ε * D₀)
  have hM_lip_nn : 0 ≤ M_lip := div_nonneg hN₀_nn (mul_pos hε hD₀_pos).le
  -- Gradient bound on `B (fun x ↦ A f x - A f 0)` over `K`, giving uniform Lipschitzness of `S`.
  have hBA_lip_on_K : ∀ (f : K →ᵇ ℝ) (y₁ y₂ : K),
      |B (A f) y₁ - B (A f) y₂| ≤ M_lip * dist y₁ y₂ := by
    intro f y₁ y₂
    let g : E → ℝ := fun x ↦ A f x - A f 0
    have hg_meas : Measurable g := ((hA_props f).2.2.continuous.sub continuous_const).measurable
    have hg_bd : ∀ x, |g x| ≤ 0 + (R / ε) * ‖x‖ := fun x ↦ by
      rw [zero_add]; exact hA_osc f x
    have hBg := hB_props hg_meas hg_bd
    have hshift : ∀ y : E, B (A f) y = B g y - A f 0 := fun y ↦ by
      have hZshift : ZB (A f) y = Real.exp (-A f 0) * ZB g y := by
        dsimp only [ZB, g]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [← Real.exp_add]; congr 1; ring
      dsimp only [B]
      rw [hZshift, Real.log_mul (Real.exp_pos _).ne' (hBg.1 y).ne', Real.log_exp]
      ring
    rw [hshift y₁, hshift y₂, sub_sub_sub_cancel_right]
    have hfderiv_bd : ∀ y ∈ K, ‖fderiv ℝ (B g) y‖ ≤ M_lip := fun y hy ↦ by
      have hy_norm : ‖y‖ ≤ R := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
      have hfd_eq : ‖fderiv ℝ (B g) y‖ = ‖∇ (B g) y‖ := by
        have hdiff : DifferentiableAt ℝ (B g) y := hBg.2.2.1.differentiable (by simp) y
        rw [hdiff.hasGradientAt.hasFDerivAt.fderiv]
        exact (InnerProductSpace.toDual ℝ E).norm_map (∇ (B g) y)
      rw [hfd_eq, hBg.2.2.2.1 y, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
      have hfactor : ∀ x : E, Real.exp (⟪x, y⟫_ℝ / ε - B g y - g x) =
          (ZB g y)⁻¹ * Real.exp (⟪x, y⟫_ℝ / ε - g x) := fun x ↦ by
        rw [show ⟪x, y⟫_ℝ / ε - B g y - g x = -B g y + (⟪x, y⟫_ℝ / ε - g x) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log (hBg.1 y)]
      have hsmul : ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - B g y - g x) • x ∂μ_δ =
          (ZB g y)⁻¹ • ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - g x) • x ∂μ_δ := by
        simp_rw [hfactor, mul_smul]
        exact integral_smul (ZB g y)⁻¹ _
      rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hBg.1 y)).le]
      have hZ_ge : D₀ ≤ ZB g y := by
        have hint_y : Integrable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - g x)) μ_δ := by
          have hm : Measurable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - g x)) :=
            Real.measurable_exp.comp
              (((continuous_id.inner continuous_const).measurable.div_const ε).sub hg_meas)
          refine (hμ_mom_lin hg_meas hg_bd (‖y‖ / ε) 0).mono' hm.aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
          refine Real.exp_le_exp.mpr ?_
          have hcs : ⟪x, y⟫_ℝ / ε ≤ (‖y‖ / ε) * ‖x‖ := by
            rw [div_mul_eq_mul_div, mul_comm ‖y‖ ‖x‖]
            exact div_le_div_of_nonneg_right (real_inner_le_norm x y) hε.le
          linarith
        refine integral_mono hD₀_int hint_y fun x ↦ Real.exp_le_exp.mpr ?_
        have hcs : -⟪x, y⟫_ℝ ≤ ‖x‖ * R := by
          calc -⟪x, y⟫_ℝ = ⟪-x, y⟫_ℝ := by rw [inner_neg_left]
            _ ≤ ‖-x‖ * ‖y‖ := real_inner_le_norm (-x) y
            _ = ‖x‖ * ‖y‖ := by rw [norm_neg]
            _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg x)
        have hdiv : -((R / ε) * ‖x‖) ≤ ⟪x, y⟫_ℝ / ε := by
          rw [div_mul_eq_mul_div, mul_comm R ‖x‖, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hε.le
        have hgx : g x ≤ (R / ε) * ‖x‖ := (le_abs_self (g x)).trans (hA_osc f x)
        have h2R : -(2 * R / ε) * ‖x‖ = -((R / ε) * ‖x‖) - (R / ε) * ‖x‖ := by ring
        linarith
      have hnum_le : ‖∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - g x) • x ∂μ_δ‖ ≤ N₀ := by
        have hpt : ∀ x : E, ⟪x, y⟫_ℝ / ε - g x ≤ (2 * R / ε) * ‖x‖ := fun x ↦ by
          have hcs : ⟪x, y⟫_ℝ / ε ≤ (R / ε) * ‖x‖ := by
            rw [div_mul_eq_mul_div, mul_comm R ‖x‖]
            exact div_le_div_of_nonneg_right
              ((real_inner_le_norm x y).trans
                (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg x))) hε.le
          have hgx : -g x ≤ (R / ε) * ‖x‖ := (neg_le_abs (g x)).trans (hA_osc f x)
          have h2R : (2 * R / ε) * ‖x‖ = (R / ε) * ‖x‖ + (R / ε) * ‖x‖ := by ring
          linarith
        calc ‖∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - g x) • x ∂μ_δ‖
            ≤ ∫ x : E, ‖Real.exp (⟪x, y⟫_ℝ / ε - g x) • x‖ ∂μ_δ :=
              norm_integral_le_integral_norm _
          _ ≤ N₀ := by
              have hint_n : Integrable (fun x : E ↦ ‖Real.exp (⟪x, y⟫_ℝ / ε - g x) • x‖) μ_δ := by
                have hm : Measurable (fun x : E ↦ ‖Real.exp (⟪x, y⟫_ℝ / ε - g x) • x‖) :=
                  ((Real.measurable_exp.comp
                    (((continuous_id.inner continuous_const).measurable.div_const ε).sub
                      hg_meas)).smul measurable_id).norm
                refine hN₀_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
                rw [norm_norm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
                gcongr
                exact hpt x
              refine integral_mono hint_n hN₀_int fun x ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
              gcongr
              exact hpt x
      calc ε⁻¹ * ((ZB g y)⁻¹ * ‖∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - g x) • x ∂μ_δ‖)
          ≤ ε⁻¹ * (D₀⁻¹ * N₀) := by
            gcongr
        _ = M_lip := by
            dsimp only [M_lip]; field_simp
    have hmvt := hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hBg.2.2.1.differentiable (by simp) y) hfderiv_bd y₂.property y₁.property
    simpa only [Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using hmvt
  -- Normalized Sinkhorn operator `S : (K →ᵇ ℝ) → (K →ᵇ ℝ)`.
  let S : (K →ᵇ ℝ) → (K →ᵇ ℝ) := fun f ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y : K ↦ B (A f) y - B (A f) 0,
        have hB_cont := (hB_props (hA_props f).2.2.continuous.measurable (C₁ := |A f 0|)
          (C₂ := R / ε) (fun x ↦ by
            have h1 := hA_osc f x
            rw [abs_le] at h1 ⊢
            constructor <;> linarith [le_abs_self (A f 0), neg_abs_le (A f 0)])).2.2.1.continuous
        (hB_cont.comp continuous_subtypeVal).sub continuous_const⟩
  -- 2-Lipschitz continuity of `S`.
  have hS_lip : ∀ f₁ f₂ : K →ᵇ ℝ, dist (S f₁) (S f₂) ≤ 2 * dist f₁ f₂ := by
    intro f₁ f₂
    have hBA_diff : ∀ y : E, |B (A f₁) y - B (A f₂) y| ≤ dist f₁ f₂ := fun y ↦ by
      have hone : ∀ g₁ g₂ : K →ᵇ ℝ, B (A g₁) y - B (A g₂) y ≤ dist g₁ g₂ := fun g₁ g₂ ↦ by
        have hbd : ∀ g : K →ᵇ ℝ, ∀ x, |A g x| ≤ |A g 0| + (R / ε) * ‖x‖ := fun g x ↦ by
          have h1 := hA_osc g x
          rw [abs_le] at h1 ⊢
          constructor <;> linarith [le_abs_self (A g 0), neg_abs_le (A g 0)]
        have hZ1 : 0 < ZB (A g₁) y :=
          (hB_props (hA_props g₁).2.2.continuous.measurable (hbd g₁)).1 y
        have hZ2 : 0 < ZB (A g₂) y :=
          (hB_props (hA_props g₂).2.2.continuous.measurable (hbd g₂)).1 y
        have hint : ∀ g : K →ᵇ ℝ, Integrable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - A g x)) μ_δ :=
          fun g ↦ by
            have hm : Measurable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - A g x)) :=
              Real.measurable_exp.comp
                (((continuous_id.inner continuous_const).measurable.div_const ε).sub
                  (hA_props g).2.2.continuous.measurable)
            refine (hμ_mom_lin (hA_props g).2.2.continuous.measurable (hbd g) (‖y‖ / ε) 0).mono'
              hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
            refine Real.exp_le_exp.mpr ?_
            have hcs : ⟪x, y⟫_ℝ / ε ≤ (‖y‖ / ε) * ‖x‖ := by
              rw [div_mul_eq_mul_div, mul_comm ‖y‖ ‖x‖]
              exact div_le_div_of_nonneg_right (real_inner_le_norm x y) hε.le
            linarith
        have hle : ZB (A g₁) y ≤ Real.exp (dist g₁ g₂) * ZB (A g₂) y := by
          rw [← integral_const_mul]
          refine integral_mono (hint g₁) ((hint g₂).const_mul _) fun x ↦ ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 := hA_lip g₁ g₂ x
          linarith [neg_abs_le (A g₁ x - A g₂ x)]
        have hlog := Real.log_le_log hZ1 hle
        rw [Real.log_mul (Real.exp_pos _).ne' hZ2.ne', Real.log_exp] at hlog
        linarith
      exact abs_le.mpr ⟨by linarith [hone f₂ f₁, dist_comm f₁ f₂], hone f₁ f₂⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun y ↦ ?_
    rw [Real.dist_eq]
    have hEq : (S f₁) y - (S f₂) y = (B (A f₁) y - B (A f₂) y) - (B (A f₁) 0 - B (A f₂) 0) := by
      simp only [S, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      ring
    rw [hEq]
    calc |(B (A f₁) y - B (A f₂) y) - (B (A f₁) 0 - B (A f₂) 0)|
        ≤ |B (A f₁) y - B (A f₂) y| + |B (A f₁) 0 - B (A f₂) 0| := abs_sub _ _
      _ ≤ dist f₁ f₂ + dist f₁ f₂ := add_le_add (hBA_diff y) (hBA_diff 0)
      _ = 2 * dist f₁ f₂ := by ring
  have hS_cont : Continuous S :=
    (LipschitzWith.of_dist_le_mul (K := 2) (by simpa using hS_lip)).continuous
  -- Compact convex invariant set `C_set ⊆ (K →ᵇ ℝ)`.
  let C_set : Set (K →ᵇ ℝ) :=
    {f | f y0 = 0 ∧ ∀ y₁ y₂ : K, |f y₁ - f y₂| ≤ M_lip * dist y₁ y₂}
  have hC_ne : C_set.Nonempty := ⟨0, by simp, fun y₁ y₂ ↦ by
    simp only [FunLike.coe_zero, Pi.zero_apply, sub_self, abs_zero]
    exact mul_nonneg hM_lip_nn dist_nonneg⟩
  have hC_conv : Convex ℝ C_set := by
    intro f₁ hf₁ f₂ hf₂ a b ha hb hab
    refine ⟨?_, fun y₁ y₂ ↦ ?_⟩
    · simp [hf₁.1, hf₂.1]
    · simp only [FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hEq : (a * f₁ y₁ + b * f₂ y₁) - (a * f₁ y₂ + b * f₂ y₂) =
          a * (f₁ y₁ - f₁ y₂) + b * (f₂ y₁ - f₂ y₂) := by ring
      rw [hEq]
      calc |a * (f₁ y₁ - f₁ y₂) + b * (f₂ y₁ - f₂ y₂)|
          ≤ |a * (f₁ y₁ - f₁ y₂)| + |b * (f₂ y₁ - f₂ y₂)| := abs_add_le _ _
        _ = a * |f₁ y₁ - f₁ y₂| + b * |f₂ y₁ - f₂ y₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (M_lip * dist y₁ y₂) + b * (M_lip * dist y₁ y₂) :=
            add_le_add (mul_le_mul_of_nonneg_left (hf₁.2 y₁ y₂) ha)
              (mul_le_mul_of_nonneg_left (hf₂.2 y₁ y₂) hb)
        _ = M_lip * dist y₁ y₂ := by
            rw [← add_mul, hab, one_mul]
  have hC_closed : IsClosed C_set := by
    have heval_cont : ∀ y : K, Continuous (fun f : K →ᵇ ℝ ↦ f y) := fun y ↦
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
        simpa only [NNReal.coe_one, one_mul] using
          BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) y).continuous
    have h1 : IsClosed {f : K →ᵇ ℝ | f y0 = 0} :=
      isClosed_eq (heval_cont y0) continuous_const
    have h2 : IsClosed (⋂ y₁ : K, ⋂ y₂ : K,
        {f : K →ᵇ ℝ | |f y₁ - f y₂| ≤ M_lip * dist y₁ y₂}) :=
      isClosed_iInter fun y₁ ↦ isClosed_iInter fun y₂ ↦
        isClosed_le (((heval_cont y₁).sub (heval_cont y₂)).abs) continuous_const
    have hEq : C_set = {f : K →ᵇ ℝ | f y0 = 0} ∩
        ⋂ y₁ : K, ⋂ y₂ : K, {f : K →ᵇ ℝ | |f y₁ - f y₂| ≤ M_lip * dist y₁ y₂} := by
      ext f; simp [C_set]
    rw [hEq]
    exact h1.inter h2
  have hC_compact : IsCompact C_set := by
    refine BoundedContinuousFunction.arzela_ascoli₂
      (Set.Icc (-(M_lip * R)) (M_lip * R)) isCompact_Icc C_set hC_closed ?_ ?_
    · intro f y hf
      have hle : |f y| ≤ M_lip * R := by
        calc |f y| = |f y - f y0| := by rw [hf.1, sub_zero]
          _ ≤ M_lip * dist y y0 := hf.2 y y0
          _ ≤ M_lip * R := by
              gcongr
              have hyR : ‖(y : E)‖ ≤ R := by
                rw [← dist_zero_right]
                exact Metric.mem_closedBall.mp y.property
              simpa [y0, Subtype.dist_eq, dist_zero_right] using hyR
      exact abs_le.mp hle
    · intro y₁
      rw [Metric.equicontinuousAt_iff_right]
      intro η hη
      refine Metric.mem_nhds_iff.mpr ⟨η / (M_lip + 1), div_pos hη (by linarith),
        fun y₂ hy₂ ⟨f, hf⟩ ↦ ?_⟩
      rw [Metric.mem_ball] at hy₂
      rw [Real.dist_eq]
      calc |f y₁ - f y₂| ≤ M_lip * dist y₁ y₂ := hf.2 y₁ y₂
        _ = M_lip * dist y₂ y₁ := by rw [dist_comm]
        _ ≤ M_lip * (η / (M_lip + 1)) := mul_le_mul_of_nonneg_left hy₂.le hM_lip_nn
        _ < (M_lip + 1) * (η / (M_lip + 1)) := by
            have hpos : 0 < η / (M_lip + 1) := div_pos hη (by linarith)
            nlinarith
        _ = η := mul_div_cancel₀ η (by linarith)
  have hS_maps : MapsTo S C_set C_set := fun f _ ↦ by
    refine ⟨?_, fun y₁ y₂ ↦ ?_⟩
    · simp [S, y0]
    · simp only [S, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        sub_sub_sub_cancel_right]
      exact hBA_lip_on_K f y₁ y₂
  -- Apply Schauder's fixed-point theorem.
  have hK_img : IsCompact (closure (S '' C_set)) :=
    hC_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.2 hS_maps) hC_closed)
  obtain ⟨f_star, hf_star_mem, hf_star_fix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hC_closed hC_conv hC_ne
      hS_cont.continuousOn hS_maps hK_img
  -- Define `φ := A f_star`, `ψ_0 := extK f_star`, `c_star := B φ 0`, and prove `c_star = 0`.
  let φ : E → ℝ := A f_star
  let ψ_0 : E → ℝ := extK f_star
  let c_star : ℝ := B φ 0
  have hφ_cd : ContDiff ℝ ∞ φ := (hA_props f_star).2.2
  have hφ_osc : ∀ x : E, |φ x - φ 0| ≤ (R / ε) * ‖x‖ := hA_osc f_star
  have hφ_bd : ∀ x : E, |φ x| ≤ |φ 0| + (R / ε) * ‖x‖ := fun x ↦ by
    have h1 := hφ_osc x
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [le_abs_self (φ 0), neg_abs_le (φ 0)]
  have hBφ_props := hB_props hφ_cd.continuous.measurable hφ_bd
  have hBφ_eq_on_K : ∀ y ∈ K, B φ y = ψ_0 y + c_star := fun y hy ↦ by
    have hfix : S f_star ⟨y, hy⟩ = f_star ⟨y, hy⟩ := by rw [hf_star_fix]
    simp only [S, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at hfix
    simp only [ψ_0, extK, hy, ↓reduceDIte, c_star, φ]
    linarith
  -- Tonelli's theorem forces `c_star = 0`.
  have hc_star_zero : c_star = 0 := by
    let F : E → E → ℝ≥0∞ :=
      fun x y ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ_0 y))
    have hF_meas : Measurable (Function.uncurry F) := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      have h1 : Measurable (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ / ε) :=
        ((continuous_fst.inner continuous_snd).div_const ε).measurable
      have h2 : Measurable (fun p : E × E ↦ φ p.1) :=
        hφ_cd.continuous.measurable.comp measurable_fst
      have h3 : Measurable (fun p : E × E ↦ ψ_0 p.2) := (hextK_meas f_star).comp measurable_snd
      exact (h1.sub h2).sub h3
    have hswap := lintegral_lintegral_swap (μ := μ_δ) (ν := ν_R) (f := F) hF_meas.aemeasurable
    have hlhs : ∫⁻ x : E, ∫⁻ y : E, F x y ∂ν_R ∂μ_δ = 1 := by
      have hinner : ∀ x : E, ∫⁻ y : E, F x y ∂ν_R = 1 := fun x ↦ by
        have hint : Integrable (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ_0 y)) ν_R := by
          have hEq : (fun y : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ_0 y)) =
              fun y : E ↦ Real.exp (-φ x) * Real.exp (⟪x, y⟫_ℝ / ε - ψ_0 y) := by
            ext y; rw [← Real.exp_add]; congr 1; ring
          rw [hEq]
          exact (hA_int f_star x).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          (hA_props f_star).2.1 x, ENNReal.ofReal_one]
      simp_rw [hinner]
      rw [lintegral_const, one_mul, measure_univ]
    have hrhs : ∫⁻ y : E, ∫⁻ x : E, F x y ∂μ_δ ∂ν_R = ENNReal.ofReal (Real.exp c_star) := by
      have hinner : ∀ᵐ y ∂ν_R, ∫⁻ x : E, F x y ∂μ_δ = ENNReal.ofReal (Real.exp c_star) := by
        filter_upwards [hν_supp] with y hy
        have hint : Integrable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ_0 y)) μ_δ := by
          have hEq : (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ_0 y)) =
              fun x : E ↦ Real.exp (-ψ_0 y) * Real.exp (⟪x, y⟫_ℝ / ε - φ x) := by
            ext x; rw [← Real.exp_add]; congr 1; ring
          rw [hEq]
          have hm : Measurable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x)) :=
            Real.measurable_exp.comp
              (((continuous_id.inner continuous_const).measurable.div_const ε).sub
                hφ_cd.continuous.measurable)
          refine ((hμ_mom_lin hφ_cd.continuous.measurable hφ_bd (‖y‖ / ε) 0).mono'
            hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).const_mul _
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
          refine Real.exp_le_exp.mpr ?_
          have hcs : ⟪x, y⟫_ℝ / ε ≤ (‖y‖ / ε) * ‖x‖ := by
            rw [div_mul_eq_mul_div, mul_comm ‖y‖ ‖x‖]
            exact div_le_div_of_nonneg_right (real_inner_le_norm x y) hε.le
          linarith
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        have hval : ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ_0 y) ∂μ_δ = Real.exp c_star := by
          have h1 := hBφ_props.2.1 y
          have hEq : ∀ x : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ_0 y) =
              Real.exp c_star * Real.exp (⟪x, y⟫_ℝ / ε - φ x - B φ y) := fun x ↦ by
            rw [← Real.exp_add, hBφ_eq_on_K y hy]; congr 1; ring
          simp_rw [hEq]
          rw [integral_const_mul, h1, mul_one]
        rw [hval]
      rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]
    have heq : ENNReal.ofReal (Real.exp c_star) = ENNReal.ofReal 1 := by
      rw [← hrhs, ← hswap, hlhs, ENNReal.ofReal_one]
    have hexp : Real.exp c_star = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le zero_le_one).mp heq
    rw [← Real.exp_zero] at hexp
    exact Real.exp_injective hexp
  -- Set `ψ := B φ` on all of `E`; `ψ = ψ_0` a.e. under `ν_R`.
  let ψ : E → ℝ := B φ
  have hψ_ae : ψ =ᵐ[ν_R] ψ_0 := by
    filter_upwards [hν_supp] with y hy
    simpa only [hc_star_zero, add_zero] using hBφ_eq_on_K y hy
  have hφ_eq_ψ : ∀ x : E, φ x = Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ∂ν_R) :=
    fun x ↦ by
      dsimp only [φ, A, ZA]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hψ_ae] with y hy
      rw [hy]
  have hν_mom_ψ : ∀ (M : ℝ) (n : ℕ),
      Integrable (fun y : E ↦ ‖y‖ ^ n * Real.exp (M * ‖y‖ - ψ y)) ν_R := fun M n ↦ by
    refine (hν_mom_ext f_star M n).congr ?_
    filter_upwards [hψ_ae] with y hy
    rw [hy]
  have hφ_full := logIntegral_exp_properties hε hBφ_props.2.2.1.continuous.measurable hν_mom_ψ
  have hφ_fun_eq : (fun x : E ↦ Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - B φ y) ∂ν_R)) = φ :=
    funext fun x ↦ (hφ_eq_ψ x).symm
  refine ⟨φ, ψ, hφ_cd, hBφ_props.2.2.1, hφ_osc, hφ_eq_ψ, fun _ ↦ rfl, ?_, hBφ_props.2.1, ?_,
    ?_, ?_, hBφ_props.2.2.2.2⟩
  · intro x
    have h1 := hφ_full.2.1 x
    dsimp only at h1
    rwa [show Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - B φ y) ∂ν_R) = φ x from
      (hφ_eq_ψ x).symm] at h1
  · intro x
    have h1 := hφ_full.2.2.2.1 x
    dsimp only at h1
    rwa [hφ_fun_eq, show Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - B φ y) ∂ν_R) = φ x from
      (hφ_eq_ψ x).symm] at h1
  · intro x v
    have h1 := hφ_full.2.2.2.2.1 x v
    dsimp only at h1
    rwa [hφ_fun_eq, show Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - B φ y) ∂ν_R) = φ x from
      (hφ_eq_ψ x).symm] at h1
  · intro x v
    have h1 := hφ_full.2.2.2.2.2 x v
    dsimp only at h1
    rwa [hφ_fun_eq, show Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - B φ y) ∂ν_R) = φ x from
      (hφ_eq_ψ x).symm] at h1

end SchauderSinkhorn

section CovarianceBootstrap

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Connecting the conditional law `π_Y(· | x)` against `ν_R` with `logConcaveMeasure` restricted
to `Metric.closedBall 0 R` yields `⟪fderiv ℝ (∇ (ε * φ)) x v, v⟫ ≤ (ε * κ)⁻¹ * ‖v‖²` whenever
`∇² (W + ψ) ≥ κ I`. -/
private lemma hessian_eps_phi_le_of_strongConvex {W φ ψ : E → ℝ} {ε R κ : ℝ}
    (hW_cd : ContDiff ℝ ∞ W) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hε : 0 < ε) (hR : 0 < R) (hκ : 0 < κ)
    (hWψ_hess : ∀ y v : E, κ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ (fun z ↦ W z + ψ z)) y v, v⟫_ℝ)
    (hZ_R_pos : 0 < ∫ y in Metric.closedBall (0 : E) R, Real.exp (-W y) ∂volume)
    (hφ_eq : ∀ x : E, φ x = Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ∂
      ((volume.restrict (Metric.closedBall (0 : E) R)).withDensity fun y ↦
        ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) R, Real.exp (-W z) ∂volume)⁻¹ *
          Real.exp (-W y)))))
    (hφ_var : ∀ x v : E,
      ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ =
        ε⁻¹ * ProbabilityTheory.variance (fun y : E ↦ ⟪y, v⟫_ℝ)
          (((volume.restrict (Metric.closedBall (0 : E) R)).withDensity fun y ↦
            ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) R, Real.exp (-W z) ∂volume)⁻¹ *
              Real.exp (-W y))).withDensity fun y ↦
                ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y)))) :
    ∀ x v : E, ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ ≤ (ε * κ)⁻¹ * ‖v‖ ^ 2 := by
  let K : Set E := Metric.closedBall (0 : E) R
  let Z_R : ℝ := ∫ y in K, Real.exp (-W y) ∂volume
  let ν_R : Measure E :=
    (volume.restrict K).withDensity fun y ↦ ENNReal.ofReal (Z_R⁻¹ * Real.exp (-W y))
  intro x v
  let u_x : E → ℝ := fun y ↦ W y + ψ y - ⟪x, y⟫_ℝ / ε
  have hu_cd : ContDiff ℝ ∞ u_x :=
    (hW_cd.add hψ_cd).sub ((contDiff_const.inner ℝ contDiff_id).div_const ε)
  have hu_hess : ∀ y w : E, κ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u_x) y w, w⟫_ℝ := fun y w ↦ by
    have hgrad_lin : ∀ z : E, HasGradientAt (fun t : E ↦ ⟪x, t⟫_ℝ / ε) (ε⁻¹ • x) z := fun z ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun t : E ↦ ⟪x, t⟫_ℝ) (InnerProductSpace.toDual ℝ E x) z := by
        have hEq : (fun t : E ↦ ⟪x, t⟫_ℝ) = fun t : E ↦ InnerProductSpace.toDual ℝ E x t := by
          ext t; simp [InnerProductSpace.toDual_apply_apply]
        rw [hEq]
        exact (InnerProductSpace.toDual ℝ E x).hasFDerivAt
      have h2 : HasFDerivAt (fun t : E ↦ ε⁻¹ * ⟪x, t⟫_ℝ)
          (ε⁻¹ • InnerProductSpace.toDual ℝ E x) z := h1.const_mul ε⁻¹
      convert h2 using 1
      · ext t; rw [div_eq_inv_mul]
      · ext t; simp [InnerProductSpace.toDual_apply_apply]
    have hgrad_eq : ∇ u_x = fun z ↦ ∇ (fun t ↦ W t + ψ t) z - ε⁻¹ • x := funext fun z ↦
      (hasGradientAt_sub ((hW_cd.add hψ_cd).differentiable (by simp) z).hasGradientAt
        (hgrad_lin z)).gradient
    have hfd_eq : fderiv ℝ (∇ u_x) y = fderiv ℝ (∇ (fun t ↦ W t + ψ t)) y := by
      rw [hgrad_eq]
      exact fderiv_sub_const (ε⁻¹ • x)
    rw [hfd_eq]
    exact hWψ_hess y w
  have hu_sc : StrongConvexOn Set.univ κ u_x :=
    strongConvexOn_of_hessian_ge convex_univ (hu_cd.of_le (by simp)) hu_hess
  let ρ : Measure E := logConcaveMeasure u_x
  have hρ_prob : IsProbabilityMeasure ρ := hu_sc.isProbabilityMeasure_logConcaveMeasure hκ
  have hρ_openPos : Measure.IsOpenPosMeasure ρ := hu_sc.isOpenPosMeasure_logConcaveMeasure hκ
  have hZ_u_pos : 0 < logConcavePartition u_x := hu_sc.logConcavePartition_pos hκ
  have hρK_pos : 0 < ρ K :=
    lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos ρ ⟨0, Metric.mem_ball_self hR⟩)
      (measure_mono Metric.ball_subset_closedBall)
  have hρK_ne_top : ρ K ≠ ⊤ := measure_ne_top ρ K
  have hρK_toReal_pos : 0 < (ρ K).toReal := ENNReal.toReal_pos hρK_pos.ne' hρK_ne_top
  have hexp_eq : ∀ y : E, Real.exp (-u_x y) =
      Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * Real.exp (-W y) := fun y ↦ by
    rw [← Real.exp_add]
    congr 1; dsimp only [u_x]; ring
  have hρK_toReal_eq : (ρ K).toReal =
      (logConcavePartition u_x)⁻¹ *
        ∫ y in K, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * Real.exp (-W y) ∂volume := by
    have hd_int : IntegrableOn (logConcaveDensity u_x) K volume :=
      (hu_sc.integrable_logConcaveDensity hκ).integrableOn
    have hd_nn : ∀ y : E, 0 ≤ logConcaveDensity u_x y := fun y ↦
      (hu_sc.logConcaveDensity_pos hκ y).le
    have hρK_ofReal : ρ K = ENNReal.ofReal (∫ y in K, logConcaveDensity u_x y ∂volume) := by
      rw [show ρ = logConcaveMeasure u_x from rfl, logConcaveMeasure_def,
        withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
        ← ofReal_integral_eq_lintegral_ofReal hd_int (ae_of_all _ hd_nn)]
    rw [hρK_ofReal, ENNReal.toReal_ofReal (integral_nonneg hd_nn)]
    have hcongr : (fun y : E ↦ logConcaveDensity u_x y) =
        fun y ↦ (logConcavePartition u_x)⁻¹ *
          (Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * Real.exp (-W y)) := by
      ext y; rw [logConcaveDensity_apply, hexp_eq]
    rw [hcongr, integral_const_mul]
  have hpart_eq : (ρ K).toReal * logConcavePartition u_x = Z_R * Real.exp (φ x) := by
    have hI_eq : ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ∂ν_R =
        Z_R⁻¹ * ((ρ K).toReal * logConcavePartition u_x) := by
      have hg_meas : Measurable (fun y : E ↦ Z_R⁻¹ * Real.exp (-W y)) :=
        (continuous_const.mul (Real.continuous_exp.comp hW_cd.continuous.neg)).measurable
      rw [integral_withDensity_ofReal hg_meas (fun _ ↦ by positivity)]
      simp only [smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hρK_toReal_eq,
        show (logConcavePartition u_x)⁻¹ *
            (∫ y in K, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * Real.exp (-W y) ∂volume) *
            logConcavePartition u_x =
          ∫ y in K, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) * Real.exp (-W y) ∂volume by
          rw [mul_right_comm, inv_mul_cancel₀ hZ_u_pos.ne', one_mul]]
      congr 1
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun y _ ↦ ?_
      ring
    have hI_pos : 0 < ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ∂ν_R := by
      rw [hI_eq]; positivity
    rw [hφ_eq x, Real.exp_log hI_pos, hI_eq, ← mul_assoc, mul_inv_cancel₀ hZ_R_pos.ne', one_mul]
  -- Identify `(ρ K)⁻¹ • ρ.restrict K` with the conditional law `π_Y(· | x)`.
  have hmeas_eq : (ρ K)⁻¹ • ρ.restrict K =
      ν_R.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y))) := by
    have hW_meas : Measurable (fun y : E ↦ ENNReal.ofReal (Z_R⁻¹ * Real.exp (-W y))) :=
      ENNReal.measurable_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp hW_cd.continuous.neg)).measurable
    have hP_meas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp
          (((continuous_const.inner continuous_id).div_const ε).sub continuous_const |>.sub
            hψ_cd.continuous)).measurable
    have hinv_eq : (ρ K)⁻¹ = ENNReal.ofReal (ρ K).toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hρK_toReal_pos, ENNReal.ofReal_toReal hρK_ne_top]
    ext s hs
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    rw [show ρ (s ∩ K) = ∫⁻ y in s ∩ K, ENNReal.ofReal (logConcaveDensity u_x y) ∂volume by
          rw [show ρ = logConcaveMeasure u_x from rfl, logConcaveMeasure_def,
            withDensity_apply _ (hs.inter Metric.isClosed_closedBall.measurableSet)],
      withDensity_apply _ hs,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hW_meas hP_meas hs,
      Measure.restrict_restrict hs, hinv_eq,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (hs.inter Metric.isClosed_closedBall.measurableSet) fun y _ ↦ ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρK_toReal_pos.le),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [logConcaveDensity_apply, hexp_eq, ← mul_assoc, ← mul_inv, hpart_eq, mul_inv,
      show Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) =
        (Real.exp (φ x))⁻¹ * Real.exp (⟪x, y⟫_ℝ / ε - ψ y) by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
    ring
  rw [hφ_var x v, ← hmeas_eq]
  have hinner_meas : Measurable (fun y : E ↦ ⟪y, v⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hvar_eq : variance (fun y : E ↦ ⟪y, v⟫_ℝ) ((ρ K)⁻¹ • ρ.restrict K) =
      (ρ K).toReal⁻¹ *
        ∫ y in K, ⟪y - (ρ K).toReal⁻¹ • ∫ z in K, z ∂ρ, v⟫_ℝ ^ 2 ∂ρ := by
    rw [variance_eq_integral hinner_meas.aemeasurable]
    have hint_id : Integrable (id : E → E) (ρ.restrict K) :=
      ((hu_sc.memLp_id_two_logConcaveMeasure hκ).integrable one_le_two).restrict
    have hmean : ∫ y : E, ⟪y, v⟫_ℝ ∂((ρ K)⁻¹ • ρ.restrict K) =
        ⟪(ρ K).toReal⁻¹ • ∫ z in K, z ∂ρ, v⟫_ℝ := by
      simp only [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      have hcomm : ∫ y in K, ⟪y, v⟫_ℝ ∂ρ = ⟪∫ z in K, z ∂ρ, v⟫_ℝ := by
        have h := (innerSL ℝ v).integral_comp_comm hint_id
        simp only [innerSL_apply_apply, id_eq] at h
        simpa only [real_inner_comm] using h
      rw [hcomm, inner_smul_left, RCLike.conj_to_real]
    rw [hmean]
    simp only [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inner_sub_left]
  have hvar : variance (fun y : E ↦ ⟪y, v⟫_ℝ) ((ρ K)⁻¹ • ρ.restrict K) ≤ ‖v‖ ^ 2 / κ := by
    rw [hvar_eq]
    exact hu_sc.condVariance_inner_le hκ Metric.isClosed_closedBall.measurableSet
      (convex_closedBall (0 : E) R) hρK_pos v
  calc ε⁻¹ * variance (fun y : E ↦ ⟪y, v⟫_ℝ) ((ρ K)⁻¹ • ρ.restrict K)
      ≤ ε⁻¹ * (‖v‖ ^ 2 / κ) := mul_le_mul_of_nonneg_left hvar (inv_pos.mpr hε).le
    _ = (ε * κ)⁻¹ * ‖v‖ ^ 2 := by field_simp

/-- Lower bound on `∇² ψ` from an upper Hessian bound `∇² (ε * φ) ≤ M * I` via
`variance_inner_ge_of_hessian_le`. -/
private lemma hessian_psi_ge_of_hessian_eps_phi_le {V φ ψ : E → ℝ} {α ε δ R M : ℝ}
    (hV_cd : ContDiff ℝ ∞ V) (hφ_cd : ContDiff ℝ ∞ φ)
    (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ) (hM_nn : 0 ≤ M)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2)
    (hφ_osc : ∀ x : E, |φ x - φ 0| ≤ (R / ε) * ‖x‖)
    (hφ_hess : ∀ x v : E, ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hZ_δ_pos : 0 < ∫ x : E, Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) ∂volume)
    (hμ_mom : ∀ (C : ℝ) (n : ℕ),
      Integrable (fun x : E ↦ ‖x‖ ^ n * Real.exp (C * ‖x‖))
        (volume.withDensity fun x ↦ ENNReal.ofReal
          ((∫ z : E, Real.exp (-(V z + (δ / 2) * ‖z‖ ^ 2)) ∂volume)⁻¹ *
            Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)))))
    (hψ_norm : ∀ y : E,
      ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) ∂
        (volume.withDensity fun x ↦ ENNReal.ofReal
          ((∫ z : E, Real.exp (-(V z + (δ / 2) * ‖z‖ ^ 2)) ∂volume)⁻¹ *
            Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)))) = 1)
    (hψ_var : ∀ y v : E,
      ⟪fderiv ℝ (∇ ψ) y v, v⟫_ℝ =
        ε⁻¹ ^ 2 * ProbabilityTheory.variance (fun x : E ↦ ⟪x, v⟫_ℝ)
          ((volume.withDensity fun x ↦ ENNReal.ofReal
            ((∫ z : E, Real.exp (-(V z + (δ / 2) * ‖z‖ ^ 2)) ∂volume)⁻¹ *
              Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)))).withDensity fun x ↦
                ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y)))) :
    ∀ y v : E, (ε * M + ε ^ 2 * (α + δ))⁻¹ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ψ) y v, v⟫_ℝ := by
  let Z_δ : ℝ := ∫ x : E, Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) ∂volume
  let μ_δ : Measure E :=
    volume.withDensity fun x ↦ ENNReal.ofReal (Z_δ⁻¹ * Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)))
  intro y v
  let π_y : Measure E :=
    μ_δ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y))
  let U_y : E → ℝ :=
    fun x ↦ V x + (δ / 2) * ‖x‖ ^ 2 + φ x - ⟪x, y⟫_ℝ / ε + ψ y + Real.log Z_δ
  have hU_cd : ContDiff ℝ 2 U_y := by
    have h1 : ContDiff ℝ ∞ U_y :=
      ((((hV_cd.add (contDiff_const.mul contDiff_norm_sq_infty)).add hφ_cd).sub
        ((contDiff_id.inner ℝ contDiff_const).div_const ε)).add contDiff_const).add contDiff_const
    exact h1.of_le (by simp)
  have hπ_eq : π_y = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U_y x)) := by
    have hg_meas : Measurable (fun x : E ↦
        ENNReal.ofReal (Z_δ⁻¹ * Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)))) :=
      ENNReal.measurable_ofReal.comp
        (continuous_const.mul
          (Real.continuous_exp.comp
            (hV_cd.continuous.add (continuous_const.mul (continuous_norm.pow 2))).neg)).measurable
    have hp_meas : Measurable (fun x : E ↦
        ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp
          (((continuous_id.inner continuous_const).div_const ε).sub hφ_cd.continuous |>.sub
            continuous_const)).measurable
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas hp_meas hs]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hZinv : Z_δ⁻¹ = Real.exp (-Real.log Z_δ) := by
      rw [Real.exp_neg, Real.exp_log hZ_δ_pos]
    rw [hZinv, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp only [U_y]; ring
  have hφ_bd : ∀ x : E, |φ x| ≤ |φ 0| + (R / ε) * ‖x‖ := fun x ↦ by
    have h1 := hφ_osc x
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [le_abs_self (φ 0), neg_abs_le (φ 0)]
  have hdens_int : Integrable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y)) μ_δ := by
    have hm : Measurable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y)) :=
      Real.measurable_exp.comp
        (((continuous_id.inner continuous_const).div_const ε).sub hφ_cd.continuous |>.sub
          continuous_const).measurable
    refine ((hμ_mom (‖y‖ / ε + R / ε) 0).const_mul (Real.exp (|φ 0| - ψ y))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcs : ⟪x, y⟫_ℝ / ε ≤ (‖y‖ / ε) * ‖x‖ := by
      rw [div_mul_eq_mul_div, mul_comm ‖y‖ ‖x‖]
      exact div_le_div_of_nonneg_right (real_inner_le_norm x y) hε.le
    have hφx : -φ x ≤ |φ 0| + (R / ε) * ‖x‖ := (neg_le_abs (φ x)).trans (hφ_bd x)
    linarith
  have : IsProbabilityMeasure π_y := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdens_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hψ_norm y, ENNReal.ofReal_one]
  -- Finite second moment of `π_y`.
  have hπ_memLp : MemLp (id : E → E) 2 π_y := by
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
    have hg_meas : Measurable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y)) :=
      Real.measurable_exp.comp
        (((continuous_id.inner continuous_const).div_const ε).sub hφ_cd.continuous |>.sub
          continuous_const).measurable
    dsimp only [π_y]
    rw [integrable_withDensity_ofReal_iff hg_meas (fun _ ↦ (Real.exp_pos _).le)]
    have hm : Measurable (fun x : E ↦ Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) • ‖x‖ ^ 2) :=
      hg_meas.smul (continuous_norm.pow 2).measurable
    refine ((hμ_mom (‖y‖ / ε + R / ε) 2).const_mul (Real.exp (|φ 0| - ψ y))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [id_eq]
    rw [Real.norm_of_nonneg (by positivity)]
    have hcs : ⟪x, y⟫_ℝ / ε ≤ (‖y‖ / ε) * ‖x‖ := by
      rw [div_mul_eq_mul_div, mul_comm ‖y‖ ‖x‖]
      exact div_le_div_of_nonneg_right (real_inner_le_norm x y) hε.le
    have hφx : -φ x ≤ |φ 0| + (R / ε) * ‖x‖ := (neg_le_abs (φ x)).trans (hφ_bd x)
    calc Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) * ‖x‖ ^ 2
        ≤ Real.exp ((|φ 0| - ψ y) + (‖y‖ / ε + R / ε) * ‖x‖) * ‖x‖ ^ 2 := by
          gcongr; linarith
      _ = Real.exp (|φ 0| - ψ y) * (‖x‖ ^ 2 * Real.exp ((‖y‖ / ε + R / ε) * ‖x‖)) := by
          rw [Real.exp_add]; ring
  -- Upper Hessian bound on `U_y`.
  let L : ℝ := ε⁻¹ * M + α + δ
  have hL_pos : 0 < L := by
    have : 0 ≤ ε⁻¹ * M := mul_nonneg (inv_pos.mpr hε).le hM_nn
    linarith
  have hU_hess : ∀ x w : E, ⟪fderiv ℝ (∇ U_y) x w, w⟫_ℝ ≤ L * ‖w‖ ^ 2 := fun x w ↦ by
    have hgrad_lin : ∀ z : E, HasGradientAt (fun t : E ↦ ⟪t, y⟫_ℝ / ε) (ε⁻¹ • y) z := fun z ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun t : E ↦ ⟪t, y⟫_ℝ) (InnerProductSpace.toDual ℝ E y) z := by
        have hEq : (fun t : E ↦ ⟪t, y⟫_ℝ) = fun t : E ↦ InnerProductSpace.toDual ℝ E y t := by
          ext t; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
        rw [hEq]
        exact (InnerProductSpace.toDual ℝ E y).hasFDerivAt
      have h2 : HasFDerivAt (fun t : E ↦ ε⁻¹ * ⟪t, y⟫_ℝ)
          (ε⁻¹ • InnerProductSpace.toDual ℝ E y) z := h1.const_mul ε⁻¹
      convert h2 using 1
      · ext t; rw [div_eq_inv_mul]
      · ext t; simp [InnerProductSpace.toDual_apply_apply]
    have hgrad_const : ∀ (c : ℝ) (z : E), HasGradientAt (fun _ : E ↦ c) 0 z := fun c z ↦ by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact hasFDerivAt_const c z
    have hgrad_U : ∇ U_y = fun z ↦ (∇ V z + δ • z + ∇ φ z) - ε⁻¹ • y := funext fun z ↦ by
      have h1 : HasGradientAt (fun t ↦ V t + (δ / 2) * ‖t‖ ^ 2 + φ t - ⟪t, y⟫_ℝ / ε)
          ((∇ V z + δ • z + ∇ φ z) - ε⁻¹ • y) z :=
        hasGradientAt_sub
          (hasGradientAt_add
            (hasGradientAt_add (hV_cd.differentiable (by simp) z).hasGradientAt
              (hasGradientAt_half_mul_norm_sq δ z))
            (hφ_cd.differentiable (by simp) z).hasGradientAt)
          (hgrad_lin z)
      have h2 : HasGradientAt U_y ((∇ V z + δ • z + ∇ φ z) - ε⁻¹ • y) z := by
        have hadd := hasGradientAt_add (hasGradientAt_add h1 (hgrad_const (ψ y) z))
          (hgrad_const (Real.log Z_δ) z)
        simpa only [add_zero] using hadd
      exact h2.gradient
    have hgrad_diff : ∀ {f : E → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ (∇ f) x := fun {f} hf ↦ by
      have h1 : ContDiff ℝ 1 (∇ f) := by
        have hg : ∇ f = fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z) := by
          ext z; rfl
        rw [hg]
        exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by simp))
      exact h1.differentiable one_ne_zero x
    have hfd_U : HasFDerivAt (∇ U_y)
        (fderiv ℝ (∇ V) x + δ • ContinuousLinearMap.id ℝ E + fderiv ℝ (∇ φ) x) x := by
      rw [hgrad_U]
      have h1 := (((hgrad_diff hV_cd).hasFDerivAt.fun_add
        ((hasFDerivAt_id x).const_smul δ)).fun_add
        (hgrad_diff hφ_cd).hasFDerivAt).fun_sub (hasFDerivAt_const (ε⁻¹ • y) x)
      simpa only [Pi.smul_apply, id_eq, sub_zero] using h1
    rw [hfd_U.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hφ_scale : ⟪fderiv ℝ (∇ φ) x w, w⟫_ℝ ≤ (ε⁻¹ * M) * ‖w‖ ^ 2 := by
      have h1 := hφ_hess x w
      rw [fderiv_gradient_const_mul ε (hφ_cd.of_le (by simp)) x w, inner_smul_left,
        RCLike.conj_to_real] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hε).le
      have hsimp : ε⁻¹ * (ε * ⟪fderiv ℝ (∇ φ) x w, w⟫_ℝ) = ⟪fderiv ℝ (∇ φ) x w, w⟫_ℝ := by
        field_simp
      linarith
    have hV_le := hV_hess x w
    dsimp only [L]
    linarith
  -- Apply `variance_inner_ge_of_hessian_le`.
  have hvar := variance_inner_ge_of_hessian_le hπ_eq hU_cd hL_pos hU_hess hπ_memLp v
  rw [hψ_var y v]
  have hden : 0 < ε * M + ε ^ 2 * (α + δ) := by
    have : 0 ≤ ε * M := mul_nonneg hε.le hM_nn
    have : 0 < ε ^ 2 * (α + δ) := mul_pos (sq_pos_of_pos hε) (add_pos hα hδ)
    linarith
  have hEq : (ε * M + ε ^ 2 * (α + δ))⁻¹ * ‖v‖ ^ 2 = ε⁻¹ ^ 2 * (‖v‖ ^ 2 / L) := by
    dsimp only [L]
    field_simp [hε.ne', hL_pos.ne', hden.ne']
    ring
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hvar (sq_nonneg _)

end CovarianceBootstrap

/-- **Regularized entropic Schrödinger potentials and Chewi--Pooladian covariance contraction**:
for a smooth probability measure `μ(dx) = e^{-V(x)} dx` (`∇² V ≤ α I`, `0 < α`), a smooth strongly
convex potential `W : E → ℝ` (`∇² W ≥ β I`, `0 < β`) on a finite-dimensional real inner product
space `E`, and regularization parameters `ε, δ, R > 0`, let
`μ_δ(dx) ∝ exp(-(V(x) + (δ / 2) ‖x‖²)) dx` and
`ν_R(dy) ∝ 1_{‖y‖ ≤ R} exp(-W(y)) dy`. Then `μ_δ` and `ν_R` are well-defined probability measures
with positive normalizing constants `Z_δ, Z_R > 0`, and there exist `C^∞` Schrödinger potentials
`φ, ψ : E → ℝ` solving the Schrödinger system between `μ_δ` and `ν_R` such that the scaled potential
`ε φ` satisfies the conditional-mean gradient formula, the conditional-variance Hessian identity,
convexity `∇² (ε φ) ≥ 0`, and the Chewi--Pooladian contraction bound
`∇² (ε φ) ≤ √((α + δ) / β) I`. -/
theorem exists_schrodingerPotentials_ball_contraction {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ : Measure E} {α β ε δ R : ℝ}
    [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hδ : 0 < δ) (hR : 0 < R)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫_ℝ) :
    let Z_δ : ℝ := ∫ x : E, Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)) ∂volume
    let μ_δ : Measure E :=
      volume.withDensity fun x ↦
        ENNReal.ofReal (Z_δ⁻¹ * Real.exp (-(V x + (δ / 2) * ‖x‖ ^ 2)))
    let Z_R : ℝ := ∫ y in Metric.closedBall (0 : E) R, Real.exp (-W y) ∂volume
    let ν_R : Measure E :=
      (volume.restrict (Metric.closedBall (0 : E) R)).withDensity fun y ↦
        ENNReal.ofReal (Z_R⁻¹ * Real.exp (-W y))
    0 < Z_δ ∧ 0 < Z_R ∧ IsProbabilityMeasure μ_δ ∧ IsProbabilityMeasure ν_R ∧
    ∃ φ ψ : E → ℝ,
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x : E, φ x = Real.log (∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - ψ y) ∂ν_R)) ∧
      (∀ y : E, ψ y = Real.log (∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x) ∂μ_δ)) ∧
      (∀ x : E, ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) ∂ν_R = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) ∂μ_δ = 1) ∧
      (∀ x : E, ∇ (fun z ↦ ε * φ z) x =
        ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) • y ∂ν_R) ∧
      (∀ x v : E,
        ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ =
          ε⁻¹ * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) *
            ⟪y - ∇ (fun z ↦ ε * φ z) x, v⟫_ℝ ^ 2 ∂ν_R) ∧
      (∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ) ∧
      (∀ x v : E,
        ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ ≤
          Real.sqrt ((α + δ) / β) * ‖v‖ ^ 2) := by
  intro Z_δ μ_δ Z_R ν_R
  obtain ⟨hZ_δ_pos, hμ_δ_prob, hμ_mom⟩ := regularized_mu_props hμ hV_cd hα hδ hV_hess
  obtain ⟨hZ_R_pos, hν_R_prob, hν_supp⟩ := regularized_nu_props hW_cd hR
  obtain ⟨φ, ψ, hφ_cd, hψ_cd, hφ_osc, hφ_eq, hψ_eq, hφ_norm, hψ_norm, hφ_grad, hφ_hess_int,
      hφ_var, hψ_var⟩ :=
    exists_schrodingerPotentials_of_ball_support hε hR hμ_mom hν_supp
  -- Scale gradient and Hessian formulas from `φ` to `ε * φ`.
  have hεφ_grad : ∀ x : E, ∇ (fun z ↦ ε * φ z) x =
      ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) • y ∂ν_R := fun x ↦ by
    rw [gradient_const_mul ε (hφ_cd.differentiable (by simp) x), hφ_grad x, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul]
  have hεφ_hess_int : ∀ x v : E,
      ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ =
        ε⁻¹ * ∫ y : E, Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y) *
          ⟪y - ∇ (fun z ↦ ε * φ z) x, v⟫_ℝ ^ 2 ∂ν_R := fun x v ↦ by
    rw [fderiv_gradient_const_mul ε (hφ_cd.of_le (by simp)) x v, inner_smul_left,
      RCLike.conj_to_real, hφ_hess_int x v,
      gradient_const_mul ε (hφ_cd.differentiable (by simp) x)]
    have hpow : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    rw [← mul_assoc, hpow]
  have hεφ_var : ∀ x v : E,
      ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ =
        ε⁻¹ * ProbabilityTheory.variance (fun y : E ↦ ⟪y, v⟫_ℝ)
          (ν_R.withDensity fun y ↦ ENNReal.ofReal (Real.exp (⟪x, y⟫_ℝ / ε - φ x - ψ y))) :=
    fun x v ↦ by
      rw [fderiv_gradient_const_mul ε (hφ_cd.of_le (by simp)) x v, inner_smul_left,
        RCLike.conj_to_real, hφ_var x v, ← mul_assoc, show ε * ε⁻¹ ^ 2 = ε⁻¹ by field_simp]
  have hεφ_nonneg : ∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ := fun x v ↦ by
    rw [hεφ_hess_int x v]
    exact mul_nonneg (inv_pos.mpr hε).le (integral_nonneg fun y ↦ by positivity)
  -- Helper: Hessian of `W + ψ` equals Hessian of `W` plus Hessian of `ψ`.
  have hWψ_hess_add : ∀ y v : E,
      ⟪fderiv ℝ (∇ (fun z ↦ W z + ψ z)) y v, v⟫_ℝ =
        ⟪fderiv ℝ (∇ W) y v, v⟫_ℝ + ⟪fderiv ℝ (∇ ψ) y v, v⟫_ℝ := fun y v ↦ by
    have hgrad_add : ∇ (fun z ↦ W z + ψ z) = fun z ↦ ∇ W z + ∇ ψ z := funext fun z ↦
      (hasGradientAt_add (hW_cd.differentiable (by simp) z).hasGradientAt
        (hψ_cd.differentiable (by simp) z).hasGradientAt).gradient
    have hgrad_diff : ∀ {f : E → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ (∇ f) y := fun {f} hf ↦ by
      have h1 : ContDiff ℝ 1 (∇ f) := by
        have hg : ∇ f = fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z) := by
          ext z; rfl
        rw [hg]
        exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by simp))
      exact h1.differentiable one_ne_zero y
    rw [hgrad_add, ((hgrad_diff hW_cd).hasFDerivAt.fun_add (hgrad_diff hψ_cd).hasFDerivAt).fderiv,
      add_apply, inner_add_left]
  -- Chewi--Pooladian covariance bootstrap for the sharp upper Hessian bound.
  have hεφ_upper : ∀ x v : E,
      ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ ≤ Real.sqrt ((α + δ) / β) * ‖v‖ ^ 2 := by
    by_cases hnt : Nontrivial E
    · -- First pass: `∇² ψ ≥ 0` implies `∇² (W + ψ) ≥ β I`, so `∇² (ε φ) ≤ (ε β)⁻¹ I`.
      have hψ_nonneg : ∀ y v : E, 0 ≤ ⟪fderiv ℝ (∇ ψ) y v, v⟫_ℝ := fun y v ↦ by
        rw [hψ_var y v]
        exact mul_nonneg (sq_nonneg _) (ProbabilityTheory.variance_nonneg _ _)
      have hεφ_init : ∀ x v : E,
          ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ ≤ (ε * β)⁻¹ * ‖v‖ ^ 2 :=
        hessian_eps_phi_le_of_strongConvex hW_cd hψ_cd hε hR hβ
          (fun y v ↦ by rw [hWψ_hess_add y v]; linarith [hW_hess y v, hψ_nonneg y v])
          hZ_R_pos hφ_eq hεφ_var
      -- Define `M := sup {⟪∇² (ε φ)(x) v, v⟫ : x ∈ E, ‖v‖ = 1}`.
      let S_vals : Set ℝ :=
        {t : ℝ | ∃ (x v : E), ‖v‖ = 1 ∧ t = ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ}
      have hS_ne : S_vals.Nonempty := by
        obtain ⟨u, hu⟩ := exists_ne (0 : E)
        let v₀ : E := ‖u‖⁻¹ • u
        have hv₀ : ‖v₀‖ = 1 := by
          simp only [v₀, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)
        exact ⟨_, 0, v₀, hv₀, rfl⟩
      have hS_bdd : BddAbove S_vals := by
        refine ⟨(ε * β)⁻¹, ?_⟩
        rintro t ⟨x, v, hv, rfl⟩
        simpa only [hv, one_pow, mul_one] using hεφ_init x v
      let M : ℝ := sSup S_vals
      have hM_nn : 0 ≤ M := by
        obtain ⟨t, ht⟩ := hS_ne
        obtain ⟨x, v, hv, rfl⟩ := ht
        exact (hεφ_nonneg x v).trans (le_csSup hS_bdd ⟨x, v, hv, rfl⟩)
      have hεφ_le_M : ∀ x v : E,
          ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := fun x v ↦ by
        by_cases hv : v = 0
        · subst hv; simp
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let w : E := ‖v‖⁻¹ • v
        have hw : ‖w‖ = 1 := by
          simp only [w, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hv_pos.ne'
        have hw_le : ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x w, w⟫_ℝ ≤ M :=
          le_csSup hS_bdd ⟨x, w, hw, rfl⟩
        have hscale : ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ =
            ‖v‖ ^ 2 * ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x w, w⟫_ℝ := by
          have hv_eq : v = ‖v‖ • w := by
            simp only [w, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
          conv_lhs => rw [hv_eq]
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          ring
        rw [hscale]
        nlinarith [sq_nonneg ‖v‖]
      -- Lower bound on `∇² ψ` from `∇² (ε φ) ≤ M I`.
      have hψ_ge : ∀ y v : E,
          (ε * M + ε ^ 2 * (α + δ))⁻¹ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ψ) y v, v⟫_ℝ :=
        hessian_psi_ge_of_hessian_eps_phi_le hV_cd hφ_cd hα hε hδ hM_nn hV_hess hφ_osc hεφ_le_M
          hZ_δ_pos hμ_mom hψ_norm hψ_var
      -- Second pass with improved strong convexity modulus `κ₁ = β + (ε M + ε² (α + δ))⁻¹`.
      let κ₁ : ℝ := β + (ε * M + ε ^ 2 * (α + δ))⁻¹
      have hD_pos : 0 < ε * M + ε ^ 2 * (α + δ) := by
        have : 0 ≤ ε * M := mul_nonneg hε.le hM_nn
        have : 0 < ε ^ 2 * (α + δ) := mul_pos (sq_pos_of_pos hε) (add_pos hα hδ)
        linarith
      have hκ₁_pos : 0 < κ₁ := add_pos hβ (inv_pos.mpr hD_pos)
      have hεφ_boot : ∀ x v : E,
          ⟪fderiv ℝ (∇ (fun z ↦ ε * φ z)) x v, v⟫_ℝ ≤ (ε * κ₁)⁻¹ * ‖v‖ ^ 2 :=
        hessian_eps_phi_le_of_strongConvex hW_cd hψ_cd hε hR hκ₁_pos
          (fun y v ↦ by
            rw [hWψ_hess_add y v]
            have h1 := hW_hess y v
            have h2 := hψ_ge y v
            dsimp only [κ₁]
            linarith)
          hZ_R_pos hφ_eq hεφ_var
      have hM_boot : M ≤ (ε * κ₁)⁻¹ := by
        refine csSup_le hS_ne ?_
        rintro t ⟨x, v, hv, rfl⟩
        simpa only [hv, one_pow, mul_one] using hεφ_boot x v
      -- Algebraic bootstrap inequality: `M ≤ (ε κ₁)⁻¹` implies `M ≤ √((α + δ) / β)`.
      have hM_le_sqrt : M ≤ Real.sqrt ((α + δ) / β) := by
        have hmul1 : M * (ε * κ₁) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_right hM_boot (mul_pos hε hκ₁_pos).le
          rwa [inv_mul_cancel₀ (mul_pos hε hκ₁_pos).ne'] at h1
        have hmul2 : M * (ε * κ₁) * (ε * M + ε ^ 2 * (α + δ)) ≤ ε * M + ε ^ 2 * (α + δ) := by
          nlinarith
        have hsimp : M * (ε * κ₁) * (ε * M + ε ^ 2 * (α + δ)) =
            ε ^ 2 * β * M ^ 2 + ε ^ 3 * β * (α + δ) * M + ε * M := by
          dsimp only [κ₁]
          field_simp [hD_pos.ne']
        rw [hsimp] at hmul2
        have hnonneg_mid : 0 ≤ ε ^ 3 * β * (α + δ) * M := by positivity
        have hsq_eps : ε ^ 2 * (β * M ^ 2) ≤ ε ^ 2 * (α + δ) := by nlinarith
        have hsq_beta : β * M ^ 2 ≤ α + δ :=
          le_of_mul_le_mul_left hsq_eps (sq_pos_of_pos hε)
        have hsq : M ^ 2 ≤ (α + δ) / β := (le_div_iff₀ hβ).mpr (by linarith)
        exact Real.le_sqrt_of_sq_le hsq
      intro x v
      exact (hεφ_le_M x v).trans (mul_le_mul_of_nonneg_right hM_le_sqrt (sq_nonneg _))
    · rw [not_nontrivial_iff_subsingleton] at hnt
      intro x v
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv
      simp
  exact ⟨hZ_δ_pos, hZ_R_pos, hμ_δ_prob, hν_R_prob, φ, ψ, hφ_cd, hψ_cd, hφ_eq, hψ_eq,
    hφ_norm, hψ_norm, hεφ_grad, hεφ_hess_int, hεφ_nonneg, hεφ_upper⟩

end PaperLib.MeasureTheory

end
