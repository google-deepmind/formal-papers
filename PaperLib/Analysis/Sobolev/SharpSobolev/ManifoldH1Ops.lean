/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Localization and Compactness on `H¹` of a Closed Riemannian Manifold

Reusable linear localization and compactness toolkit on `TauCeti.Manifold.SobolevH1 I M`
for a compact smooth Riemannian manifold `(M, g)` without boundary:

1. Weak gradient norm `gradNorm : SobolevH1 I M → Lp ℝ 2 dV` and gradient energy measure
   `gradEnergyMeasure u = |∇u|² dV`.
2. Smooth multiplication `mulSmooth φ : SobolevH1 I M →L[ℝ] SobolevH1 I M`, pointwise gradient
   comparison, quantitative energy localization, and the localization limit along `H¹`-bounded
   sequences vanishing in `L²`.
3. Constancy from vanishing Dirichlet energy on closed connected manifolds with a `C¹` metric.
4. Weak sequential compactness, weak lower semicontinuity of `dirichletForm`, and weak `H¹` /
   strong `L²` / a.e. subsequence extraction (`exists_subseq_tendsto_weak_and_toLp_of_bounded`),
   building on Rellich–Kondrachov compactness (`TauCeti.Manifold.SobolevH1.isCompactOperator_toLp`).

Nonlinear Lipschitz composition, positive/negative parts, and Moser truncated power test functions
are developed in the companion module
`PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Nonlinear`.

## Main declarations

* `TauCeti.Manifold.SobolevH1.gradNorm`, `TauCeti.Manifold.SobolevH1.gradEnergyMeasure`
* `TauCeti.Manifold.SobolevH1.mulSmooth`,
  `TauCeti.Manifold.SobolevH1.abs_gradNorm_mulSmooth_sub_ae`,
  `TauCeti.Manifold.SobolevH1.gradNorm_mulSmooth_le_ae`,
  `TauCeti.Manifold.SobolevH1.abs_dirichletForm_mulSmooth_sub_integral_le`,
  `TauCeti.Manifold.SobolevH1.tendsto_dirichletForm_mulSmooth_sub_integral`
* `TauCeti.Manifold.SobolevH1.exists_eq_ofSmooth_const_of_dirichletForm_eq_zero`,
  `TauCeti.Manifold.SobolevH1.exists_toLp_ae_eq_const_of_dirichletForm_eq_zero`
* `TauCeti.Manifold.SobolevH1.exists_subseq_tendsto_weak_of_bounded`,
  `TauCeti.Manifold.SobolevH1.dirichletForm_le_sqrt_mul_sqrt`,
  `TauCeti.Manifold.SobolevH1.dirichletForm_le_of_tendsto_weak`,
  `TauCeti.Manifold.SobolevH1.exists_subseq_tendsto_weak_and_toLp_of_bounded`

## References

* Juncheng Wei, Zetian Yan, Zikai Ye, *Sharp improved Sobolev inequalities on $\mathbb{S}^n$*,
  arXiv:2610.23069 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### Weak gradient norm `gradNorm` and energy measure `gradEnergyMeasure` -/

private def mgradientNormC (u : C^∞⟮I, M; ℝ⟯) : C(M, ℝ) :=
  ⟨fun x ↦ ‖mgradient I u x‖, continuous_norm_mgradient (u.contMDiff.of_le (by simp))⟩

private def preGradNorm (u : PreSobolevH1 I M) : Lp ℝ 2 (riemannianVolume I M) :=
  ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (mgradientNormC (PreSobolevH1.ofPreSobolevH1 u))

private theorem preGradNorm_toPreSobolevH1 (u : C^∞⟮I, M; ℝ⟯) :
    preGradNorm (PreSobolevH1.toPreSobolevH1 u) =
      ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (mgradientNormC u) := by
  simp only [preGradNorm, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem mgradient_sub_apply (u v : C^∞⟮I, M; ℝ⟯) (x : M) :
    mgradient I (u - v) x = mgradient I u x - mgradient I v x := by
  have hu1 := (u.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero
  have hv1 := (v.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero
  have h1 : (⇑(u - v) : M → ℝ) = ⇑u + (-1 : ℝ) • ⇑v := by ext y; simp [sub_eq_add_neg]
  rw [h1, mgradient_add hu1 (hv1.const_smul (-1)), mgradient_smul]; simp [sub_eq_add_neg]

private theorem dist_preGradNorm_le (u v : PreSobolevH1 I M) :
    dist (preGradNorm u) (preGradNorm v) ≤ dist u v := by
  obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
  obtain ⟨v, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective v
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : ‖preGradNorm (PreSobolevH1.toPreSobolevH1 u) -
      preGradNorm (PreSobolevH1.toPreSobolevH1 v)‖ ≤
      ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (mgradientNormC (u - v))‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (preGradNorm (PreSobolevH1.toPreSobolevH1 u))
        (preGradNorm (PreSobolevH1.toPreSobolevH1 v)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) (mgradientNormC u),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) (mgradientNormC v),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M)
        (mgradientNormC (u - v))] with x hsub hu hv huv
    rw [hsub, Pi.sub_apply, preGradNorm_toPreSobolevH1, preGradNorm_toPreSobolevH1, hu, hv, huv]
    simp only [mgradientNormC, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_norm,
      mgradient_sub_apply]
    exact abs_norm_sub_norm_le _ _
  refine hsub.trans ?_
  have hle := norm_toLp_norm_mgradient_le (I := I) (M := M) (u - v)
  rwa [ofSmooth_apply, UniformSpace.Completion.norm_coe, map_sub] at hle

private theorem uniformContinuous_preGradNorm :
    UniformContinuous (preGradNorm (I := I) (M := M)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    simpa only [NNReal.coe_one, one_mul] using dist_preGradNorm_le u v).uniformContinuous

/-- The **weak gradient norm** `|∇u| ∈ L²(M)` of `u ∈ H¹(M)`: the 1-Lipschitz extension of
`u ↦ ‖mgradient I u‖` from smooth functions to `SobolevH1 I M`. -/
def gradNorm (u : SobolevH1 I M) : Lp ℝ 2 (riemannianVolume I M) :=
  UniformSpace.Completion.extension (preGradNorm (I := I) (M := M)) u

/-- `gradNorm` is continuous from `H¹(M)` to `L²(M)`. -/
@[fun_prop]
theorem continuous_gradNorm : Continuous (gradNorm (I := I) (M := M)) :=
  UniformSpace.Completion.continuous_extension

/-- On a smooth function `u`, `gradNorm (ofSmooth u)` is the `L²` class of `‖∇u‖`. -/
@[simp]
theorem gradNorm_ofSmooth (u : C^∞⟮I, M; ℝ⟯) :
    gradNorm (ofSmooth u) = ContinuousMap.toLp 2 (riemannianVolume I M) ℝ
      ⟨fun x ↦ ‖mgradient I u x‖,
        continuous_norm_mgradient (u.contMDiff.of_le (by simp))⟩ := by
  rw [gradNorm, ofSmooth_apply, UniformSpace.Completion.extension_coe uniformContinuous_preGradNorm,
    preGradNorm_toPreSobolevH1, mgradientNormC]

/-- On a smooth function `u`, `gradNorm (ofSmooth u)` agrees a.e. with `‖∇u‖`. -/
theorem gradNorm_ofSmooth_ae_eq (u : C^∞⟮I, M; ℝ⟯) :
    gradNorm (ofSmooth u) =ᵐ[riemannianVolume I M] fun x ↦ ‖mgradient I u x‖ := by
  rw [gradNorm_ofSmooth]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) (mgradientNormC u)

/-- The weak gradient norm of `0` is `0`. -/
@[simp]
theorem gradNorm_zero : gradNorm (0 : SobolevH1 I M) = 0 := by
  rw [show (0 : SobolevH1 I M) = ofSmooth 0 from (map_zero _).symm]; apply Lp.ext
  filter_upwards [gradNorm_ofSmooth_ae_eq (I := I) (M := M) 0,
    Lp.coeFn_zero ℝ 2 (riemannianVolume I M)] with x hx h0x
  rw [hx, h0x]; change ‖mgradient I (fun _ : M ↦ (0 : ℝ)) x‖ = 0; rw [mgradient_const]; simp

/-- The weak gradient norm is nonnegative almost everywhere. -/
theorem gradNorm_nonneg_ae (u : SobolevH1 I M) : 0 ≤ᵐ[riemannianVolume I M] gradNorm u := by
  refine (Lp.coeFn_nonneg (gradNorm u)).2 ?_
  induction u using induction_on with
  | hp => exact isClosed_le continuous_const continuous_gradNorm
  | h u =>
    rw [← Lp.coeFn_nonneg]
    filter_upwards [gradNorm_ofSmooth_ae_eq u] with x hu
    rw [hu]; exact norm_nonneg _

/-- The squared `L²` norm of `gradNorm u` equals `dirichletForm u u`. -/
@[simp]
theorem norm_gradNorm_sq (u : SobolevH1 I M) : ‖gradNorm u‖ ^ 2 = dirichletForm u u := by
  induction u using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    rw [dirichletForm_ofSmooth, gradNorm_ofSmooth, ← real_inner_self_eq_norm_sq,
      ContinuousMap.inner_toLp]
    simp only [ContinuousMap.coe_mk, conj_trivial, real_inner_self_eq_norm_sq, sq]

/-- The integral of `(gradNorm u)²` equals `dirichletForm u u`. -/
theorem integral_gradNorm_sq (u : SobolevH1 I M) :
    ∫ x, (gradNorm u x) ^ 2 ∂riemannianVolume I M = dirichletForm u u := by
  rw [← norm_gradNorm_sq u, ← Lp.integral_norm_sq_eq_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Reverse triangle inequality: `‖gradNorm u - gradNorm v‖² ≤ D(u - v, u - v)`. -/
theorem norm_gradNorm_sub_sq_le (u v : SobolevH1 I M) :
    ‖gradNorm u - gradNorm v‖ ^ 2 ≤ dirichletForm (u - v) (u - v) := by
  have h1 : ∀ u : SobolevH1 I M,
      ‖gradNorm u - gradNorm v‖ ^ 2 ≤ dirichletForm (u - v) (u - v) := by
    induction v using induction_on with
    | hp =>
      have hset : {v : SobolevH1 I M | ∀ u : SobolevH1 I M,
          ‖gradNorm u - gradNorm v‖ ^ 2 ≤ dirichletForm (u - v) (u - v)} =
          ⋂ u : SobolevH1 I M, {v : SobolevH1 I M |
            ‖gradNorm u - gradNorm v‖ ^ 2 ≤ dirichletForm (u - v) (u - v)} := by ext v; simp
      rw [hset]
      refine isClosed_iInter fun u ↦ isClosed_le (by fun_prop)
        (dirichletForm.continuous₂.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_const.sub continuous_id)))
    | h v =>
      intro u; induction u using induction_on with
      | hp =>
        exact isClosed_le (by fun_prop) (dirichletForm.continuous₂.comp
          ((continuous_id.sub continuous_const).prodMk (continuous_id.sub continuous_const)))
      | h u =>
        rw [← map_sub, ← norm_gradNorm_sq (ofSmooth (u - v))]
        refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) 2
        filter_upwards [Lp.coeFn_sub (gradNorm (ofSmooth u)) (gradNorm (ofSmooth v)),
          gradNorm_ofSmooth_ae_eq u, gradNorm_ofSmooth_ae_eq v,
          gradNorm_ofSmooth_ae_eq (u - v)] with x hsub hu hv huv
        rw [hsub, Pi.sub_apply, hu, hv, huv, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
          mgradient_sub_apply]
        exact abs_norm_sub_norm_le _ _
  exact h1 u

/-- `gradNorm` is 1-Lipschitz with respect to the Dirichlet seminorm. -/
theorem norm_gradNorm_sub_le_sqrt_dirichletForm (u v : SobolevH1 I M) :
    ‖gradNorm u - gradNorm v‖ ≤ Real.sqrt (dirichletForm (u - v) (u - v)) :=
  Real.le_sqrt_of_sq_le (norm_gradNorm_sub_sq_le u v)

/-- Homogeneity of `gradNorm`: `gradNorm (c • u) = |c| • gradNorm u`. -/
theorem gradNorm_smul (c : ℝ) (u : SobolevH1 I M) : gradNorm (c • u) = |c| • gradNorm u := by
  induction u using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    rw [← map_smul]; apply Lp.ext
    filter_upwards [gradNorm_ofSmooth_ae_eq (c • u), Lp.coeFn_smul |c| (gradNorm (ofSmooth u)),
      gradNorm_ofSmooth_ae_eq u] with x hcu hsm hu
    rw [hcu, hsm, Pi.smul_apply, hu, smul_eq_mul, ContMDiffMap.coe_smul, mgradient_smul,
      Pi.smul_apply, norm_smul, Real.norm_eq_abs]

/-- The **gradient energy measure** `|∇u|² dV` of `u ∈ H¹(M)` on `M`. -/
def gradEnergyMeasure (u : SobolevH1 I M) : Measure M :=
  (riemannianVolume I M).withDensity fun x ↦ ENNReal.ofReal ((gradNorm u x) ^ 2)

/-- Unfolding lemma for `gradEnergyMeasure`. -/
theorem gradEnergyMeasure_def (u : SobolevH1 I M) :
    gradEnergyMeasure u =
      (riemannianVolume I M).withDensity fun x ↦ ENNReal.ofReal ((gradNorm u x) ^ 2) := by
  unfold gradEnergyMeasure; rfl

/-- The total mass of `gradEnergyMeasure u` is `ENNReal.ofReal (dirichletForm u u)`. -/
theorem gradEnergyMeasure_univ (u : SobolevH1 I M) :
    gradEnergyMeasure u univ = ENNReal.ofReal (dirichletForm u u) := by
  rw [gradEnergyMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← integral_gradNorm_sq u, ← ofReal_integral_eq_lintegral_ofReal
      (Lp.memLp (gradNorm u)).integrable_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- `gradEnergyMeasure u` is a finite measure on `M`. -/
instance isFiniteMeasure_gradEnergyMeasure (u : SobolevH1 I M) :
    IsFiniteMeasure (gradEnergyMeasure u) :=
  ⟨by rw [gradEnergyMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Integrating `f` against `gradEnergyMeasure u` equals `∫ (gradNorm u x)² * f(x) dV`. -/
theorem integral_gradEnergyMeasure (u : SobolevH1 I M) (f : M → ℝ) :
    ∫ x, f x ∂gradEnergyMeasure u =
      ∫ x, (gradNorm u x) ^ 2 * f x ∂riemannianVolume I M := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal ((gradNorm u x) ^ 2)) (riemannianVolume I M) :=
    ((Lp.aestronglyMeasurable (gradNorm u)).aemeasurable.pow_const 2).ennreal_ofReal
  rw [gradEnergyMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul])

/-! ### Multiplication by smooth functions (`mulSmooth`) -/

omit [MeasurableSpace M] [BorelSpace M] in
private theorem exists_bound_continuous (f : M → ℝ) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, |f x| ≤ C := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨0, le_rfl, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
    exact ⟨|f x₀|, abs_nonneg _, fun x ↦ hx₀ (Set.mem_univ x)⟩

private theorem exists_mulOp_L2 (f : M → ℝ) (hf : Continuous f) :
    ∃ T : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M),
      ∀ g, T g =ᵐ[riemannianVolume I M] fun x ↦ f x * g x := by
  obtain ⟨A, -, hA⟩ := exists_bound_continuous f hf
  have hmem : MemLp f ∞ (riemannianVolume I M) := memLp_top_of_bound hf.aestronglyMeasurable A
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hA x)
  refine ⟨(ContinuousLinearMap.mul ℝ ℝ).holderL (riemannianVolume I M) ∞ 2 2 (hmem.toLp _),
    fun g ↦ ?_⟩
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hmem.toLp _) g,
    hmem.coeFn_toLp] with x hhold hfx
  change (ContinuousLinearMap.mul ℝ ℝ).holder 2 (hmem.toLp _) g x = _
  rw [hhold, ContinuousLinearMap.mul_apply', hfx]

private def preMulSmoothLinear (φ : C^∞⟮I, M; ℝ⟯) :
    PreSobolevH1 I M →ₗ[ℝ] PreSobolevH1 I M where
  toFun u := PreSobolevH1.toPreSobolevH1 (φ * PreSobolevH1.ofPreSobolevH1 u)
  map_add' _ _ := by rw [map_add, mul_add, map_add]
  map_smul' _ _ := by rw [map_smul, mul_smul_comm, map_smul, RingHom.id_apply]

private theorem integrable_inner_mgradient_self (u : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun x ↦ ⟪mgradient I u x, mgradient I u x⟫_ℝ) (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (u.contMDiff.of_le (by simp))).integrable_of_compactSpace

private theorem preMulSmoothLinear_bound (φ : C^∞⟮I, M; ℝ⟯) {A B : ℝ}
    (hφ : ∀ x, |φ x| ≤ A) (hgrad : ∀ x, ‖mgradient I φ x‖ ≤ B)
    (u : PreSobolevH1 I M) :
    ‖preMulSmoothLinear φ u‖ ≤ Real.sqrt (3 * A ^ 2 + 2 * B ^ 2) * ‖u‖ := by
  obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
  set K := 3 * A ^ 2 + 2 * B ^ 2
  have hval : preMulSmoothLinear φ (PreSobolevH1.toPreSobolevH1 u) =
      PreSobolevH1.toPreSobolevH1 (φ * u) := by
    simp only [preMulSmoothLinear, LinearMap.coe_mk, AddHom.coe_mk,
      PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
  rw [hval, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, PreSobolevH1.inner_toPreSobolevH1,
    PreSobolevH1.inner_toPreSobolevH1]
  have hφ1 := (φ.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero
  have hu1 := (u.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero
  have h1 : Integrable (fun x ↦ (φ * u) x * (φ * u) x) (riemannianVolume I M) :=
    ((map_continuous (φ * u)).mul (map_continuous (φ * u))).integrable_of_compactSpace
  have h3 : Integrable (fun x ↦ u x * u x) (riemannianVolume I M) :=
    ((map_continuous u).mul (map_continuous u)).integrable_of_compactSpace
  rw [← integral_add h1 (integrable_inner_mgradient_self _),
    ← integral_add h3 (integrable_inner_mgradient_self _), ← integral_const_mul]
  refine integral_mono (h1.add (integrable_inner_mgradient_self _))
    ((h3.add (integrable_inner_mgradient_self _)).const_mul K) fun x ↦ ?_
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, real_inner_self_eq_norm_sq]
  rw [mgradient_mul hφ1 hu1]
  have hφx : φ x ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs (φ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ x) 2
  have hgx : ‖mgradient I φ x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2
  have hnorm : ‖φ x • mgradient I u x + u x • mgradient I φ x‖ ≤
      |φ x| * ‖mgradient I u x‖ + |u x| * ‖mgradient I φ x‖ :=
    (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs, le_rfl])
  have htr : ‖φ x • mgradient I u x + u x • mgradient I φ x‖ ^ 2 ≤
      2 * (φ x ^ 2 * ‖mgradient I u x‖ ^ 2) + 2 * (u x ^ 2 * ‖mgradient I φ x‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
      nlinarith [sq_nonneg (|φ x| * ‖mgradient I u x‖ - |u x| * ‖mgradient I φ x‖),
        sq_abs (φ x), sq_abs (u x)])
  have ha : φ x * u x * (φ x * u x) ≤ A ^ 2 * (u x * u x) := by
    nlinarith [mul_le_mul_of_nonneg_right hφx (mul_self_nonneg (u x))]
  have hb := mul_le_mul_of_nonneg_right hφx (sq_nonneg ‖mgradient I u x‖)
  have hc : u x ^ 2 * ‖mgradient I φ x‖ ^ 2 ≤ B ^ 2 * (u x * u x) := by
    rw [sq, mul_comm (B ^ 2)]; exact mul_le_mul_of_nonneg_left hgx (mul_self_nonneg _)
  dsimp only [K]
  nlinarith [mul_nonneg (sq_nonneg A) (mul_self_nonneg (u x)),
    mul_nonneg (sq_nonneg B) (sq_nonneg ‖mgradient I u x‖),
    mul_nonneg (sq_nonneg A) (sq_nonneg ‖mgradient I u x‖)]

private def preMulSmooth (φ : C^∞⟮I, M; ℝ⟯) :
    PreSobolevH1 I M →L[ℝ] PreSobolevH1 I M :=
  let hA := exists_bound_continuous φ (map_continuous φ)
  let hB := exists_bound_continuous (fun x ↦ ‖mgradient I φ x‖)
    (continuous_norm_mgradient (φ.contMDiff.of_le (by simp)))
  (preMulSmoothLinear φ).mkContinuous (Real.sqrt (3 * hA.choose ^ 2 + 2 * hB.choose ^ 2))
    (preMulSmoothLinear_bound φ hA.choose_spec.2 fun x ↦ by
      simpa only [abs_norm] using hB.choose_spec.2 x)

/-- **Multiplication by a smooth function on `H¹(M)`.** Continuous linear operator extending
`ofSmooth u ↦ ofSmooth (φ * u)`. -/
def mulSmooth (φ : C^∞⟮I, M; ℝ⟯) : SobolevH1 I M →L[ℝ] SobolevH1 I M :=
  (UniformSpace.Completion.toComplL.comp (preMulSmooth φ)).fromCompletion

/-- `mulSmooth φ` acts on smooth functions by pointwise multiplication. -/
@[simp]
theorem mulSmooth_ofSmooth (φ u : C^∞⟮I, M; ℝ⟯) :
    mulSmooth φ (ofSmooth u) = ofSmooth (φ * u) := by
  rw [mulSmooth, ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    ContinuousLinearMap.comp_apply, ofSmooth_apply]
  simp only [preMulSmooth, LinearMap.mkContinuous_apply, preMulSmoothLinear, LinearMap.coe_mk,
    AddHom.coe_mk, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]; rfl

/-- `mulSmooth 1` is the identity operator on `H¹(M)`. -/
@[simp]
theorem mulSmooth_one : mulSmooth (1 : C^∞⟮I, M; ℝ⟯) = ContinuousLinearMap.id ℝ _ := by
  ext1 u; induction u using induction_on with
  | hp => exact isClosed_eq (mulSmooth 1).continuous continuous_id
  | h u => simp

/-- `mulSmooth 0` is the zero operator on `H¹(M)`. -/
@[simp]
theorem mulSmooth_zero : mulSmooth (0 : C^∞⟮I, M; ℝ⟯) = 0 := by
  ext1 u; induction u using induction_on with
  | hp => exact isClosed_eq (mulSmooth 0).continuous continuous_const
  | h u => simp

/-- Composition of smooth multiplications corresponds to multiplication of smooth functions. -/
theorem mulSmooth_comp (φ ψ : C^∞⟮I, M; ℝ⟯) :
    (mulSmooth φ).comp (mulSmooth ψ) = mulSmooth (φ * ψ) := by
  ext1 u; induction u using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u => simp [mul_assoc]

/-- The `L²` value of `mulSmooth φ u` is `φ * toLp u` almost everywhere. -/
theorem toLp_mulSmooth_ae (φ : C^∞⟮I, M; ℝ⟯) (u : SobolevH1 I M) :
    toLp (mulSmooth φ u) =ᵐ[riemannianVolume I M] fun x ↦ φ x * toLp u x := by
  obtain ⟨Mφ, hMφ⟩ := exists_mulOp_L2 (I := I) (M := M) φ (map_continuous φ)
  have heq : toLp.comp (mulSmooth φ) = Mφ.comp toLp := by
    ext1 v; induction v using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h v =>
      simp only [ContinuousLinearMap.comp_apply, mulSmooth_ofSmooth]; apply Lp.ext
      filter_upwards [toLp_ofSmooth_ae_eq (φ * v), toLp_ofSmooth_ae_eq v,
        hMφ (toLp (ofSmooth v))] with x hφv hv hM
      rw [hφv, hM, hv]; rfl
  rw [show toLp (mulSmooth φ u) = Mφ (toLp u) from
    by simpa only [ContinuousLinearMap.comp_apply] using congr($heq u)]
  exact hMφ (toLp u)

/-- Pointwise a.e. comparison for the gradient norm of `mulSmooth φ u`:
`|gradNorm (mulSmooth φ u) - |φ| * gradNorm u| ≤ᵐ ‖∇φ‖ * |toLp u|`. -/
theorem abs_gradNorm_mulSmooth_sub_ae (φ : C^∞⟮I, M; ℝ⟯) (u : SobolevH1 I M) :
    ∀ᵐ x ∂riemannianVolume I M,
      |gradNorm (mulSmooth φ u) x - |φ x| * gradNorm u x| ≤
        ‖mgradient I φ x‖ * |toLp u x| := by
  obtain ⟨Mφ, hMφ⟩ :=
    exists_mulOp_L2 (I := I) (M := M) (fun x ↦ |φ x|) (map_continuous φ).abs
  obtain ⟨Mgrad, hMgrad⟩ := exists_mulOp_L2 (I := I) (M := M) (fun x ↦ ‖mgradient I φ x‖)
    (continuous_norm_mgradient (φ.contMDiff.of_le (by simp)))
  have hcontAbs : Continuous (fun f : Lp ℝ 2 (riemannianVolume I M) ↦ |f|) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub |f| |g|, Lp.coeFn_abs f, Lp.coeFn_abs g,
        Lp.coeFn_sub f g] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_abs_sub_abs_le (f x) (g x)).continuous
  have hle : |gradNorm (mulSmooth φ u) - Mφ (gradNorm u)| ≤ Mgrad |toLp u| := by
    induction u using induction_on with
    | hp =>
      exact isClosed_le (hcontAbs.comp ((continuous_gradNorm.comp (mulSmooth φ).continuous).sub
        (Mφ.continuous.comp continuous_gradNorm)))
        (Mgrad.continuous.comp (hcontAbs.comp toLp.continuous))
    | h u =>
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_abs (gradNorm (mulSmooth φ (ofSmooth u)) -
          Mφ (gradNorm (ofSmooth u))),
        Lp.coeFn_sub (gradNorm (mulSmooth φ (ofSmooth u))) (Mφ (gradNorm (ofSmooth u))),
        gradNorm_ofSmooth_ae_eq (φ * u), gradNorm_ofSmooth_ae_eq u, toLp_ofSmooth_ae_eq u,
        hMφ (gradNorm (ofSmooth u)), hMgrad |toLp (ofSmooth u)|,
        Lp.coeFn_abs (toLp (ofSmooth u))]
        with x habs hsub hφu hgu hu hMφx hMgradx habsu
      rw [habs, hsub, Pi.sub_apply, mulSmooth_ofSmooth, hφu, hMφx, hgu, hMgradx, habsu, hu]
      have hφ1 := (φ.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero
      have hu1 := (u.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero
      change |‖mgradient I (φ * u) x‖ - |φ x| * ‖mgradient I u x‖| ≤
        ‖mgradient I φ x‖ * |u x|
      rw [ContMDiffMap.coe_mul, mgradient_mul hφ1 hu1]
      simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm] using
        abs_norm_sub_norm_le
          (φ x • mgradient I u x + u x • mgradient I φ x) (φ x • mgradient I u x)
  filter_upwards [(Lp.coeFn_le _ _).2 hle,
    Lp.coeFn_abs (gradNorm (mulSmooth φ u) - Mφ (gradNorm u)),
    Lp.coeFn_sub (gradNorm (mulSmooth φ u)) (Mφ (gradNorm u)),
    hMφ (gradNorm u), hMgrad |toLp u|, Lp.coeFn_abs (toLp u)]
    with x hlex habs hsub hMφx hMgradx habsu
  rwa [habs, hsub, Pi.sub_apply, hMφx, hMgradx, habsu] at hlex

/-- Pointwise a.e. upper bound for `gradNorm (mulSmooth φ u)`. -/
theorem gradNorm_mulSmooth_le_ae (φ : C^∞⟮I, M; ℝ⟯) (u : SobolevH1 I M) :
    ∀ᵐ x ∂riemannianVolume I M, gradNorm (mulSmooth φ u) x ≤
      |φ x| * gradNorm u x + ‖mgradient I φ x‖ * |toLp u x| := by
  filter_upwards [abs_gradNorm_mulSmooth_sub_ae φ u] with x hx; linarith [(abs_le.1 hx).2]

/-- Quantitative localization error for `dirichletForm (mulSmooth φ u) (mulSmooth φ u)`. -/
theorem abs_dirichletForm_mulSmooth_sub_integral_le (φ : C^∞⟮I, M; ℝ⟯) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hφ : ∀ x, |φ x| ≤ A) (hgrad : ∀ x, ‖mgradient I φ x‖ ≤ B) (u : SobolevH1 I M) :
    |dirichletForm (mulSmooth φ u) (mulSmooth φ u) -
      ∫ x, φ x ^ 2 * (gradNorm u x) ^ 2 ∂riemannianVolume I M| ≤
      2 * A * B * ‖gradNorm u‖ * ‖toLp u‖ + B ^ 2 * ‖toLp u‖ ^ 2 := by
  set μ := riemannianVolume I M
  rw [← integral_gradNorm_sq (mulSmooth φ u)]
  have hint1 : Integrable (fun x ↦ (gradNorm (mulSmooth φ u) x) ^ 2) μ :=
    (Lp.memLp (gradNorm (mulSmooth φ u))).integrable_sq
  have hint2 : Integrable (fun x ↦ φ x ^ 2 * (gradNorm u x) ^ 2) μ := by
    refine ((Lp.memLp (gradNorm u)).integrable_sq.const_mul (A ^ 2)).mono'
      (((map_continuous φ).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (gradNorm u)).pow 2)) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs (φ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ x) 2) (sq_nonneg _)
  rw [← integral_sub hint1 hint2]
  have hint_prod : Integrable (fun x ↦ |gradNorm u x| * |toLp u x|) μ :=
    (Lp.memLp (gradNorm u)).abs.integrable_mul (Lp.memLp (toLp u)).abs
  have hint_rhs : Integrable (fun x ↦ 2 * A * B * (|gradNorm u x| * |toLp u x|) +
      B ^ 2 * (toLp u x) ^ 2) μ :=
    (hint_prod.const_mul (2 * A * B)).add ((Lp.memLp (toLp u)).integrable_sq.const_mul (B ^ 2))
  have hpt : ∀ᵐ x ∂μ, |(gradNorm (mulSmooth φ u) x) ^ 2 - φ x ^ 2 * (gradNorm u x) ^ 2| ≤
      2 * A * B * (|gradNorm u x| * |toLp u x|) + B ^ 2 * (toLp u x) ^ 2 := by
    filter_upwards [abs_gradNorm_mulSmooth_sub_ae φ u, gradNorm_nonneg_ae u] with x hx hg
    set a := gradNorm (mulSmooth φ u) x
    set b := |φ x| * gradNorm u x
    set r := ‖mgradient I φ x‖ * |toLp u x|
    have hb0 : 0 ≤ b := mul_nonneg (abs_nonneg _) hg
    have hr0 : 0 ≤ r := mul_nonneg (norm_nonneg _) (abs_nonneg _)
    rw [show φ x ^ 2 * (gradNorm u x) ^ 2 = b ^ 2 by simp only [b, mul_pow, sq_abs]]
    have hsq : |a ^ 2 - b ^ 2| ≤ 2 * b * r + r ^ 2 := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (2 * b + (a - b)) by ring, abs_mul]
      have h1 : |2 * b + (a - b)| ≤ 2 * b + r := (abs_add_le _ _).trans (by
        rw [abs_of_nonneg (by linarith)]; linarith [hx])
      linarith [mul_le_mul hx h1 (abs_nonneg _) hr0]
    have hbr : b * r ≤ A * B * (|gradNorm u x| * |toLp u x|) := by
      rw [abs_of_nonneg hg, show b * r = (|φ x| * ‖mgradient I φ x‖) *
        (gradNorm u x * |toLp u x|) by dsimp [b, r]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hφ x) (hgrad x) (norm_nonneg _) hA)
        (mul_nonneg hg (abs_nonneg _))
    have hr2 : r ^ 2 ≤ B ^ 2 * (toLp u x) ^ 2 := by
      dsimp [r]; rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2) (sq_nonneg _)
    linarith
  have hcs : ∫ x, |gradNorm u x| * |toLp u x| ∂μ ≤ ‖gradNorm u‖ * ‖toLp u‖ := by
    have hnorm_abs (f : Lp ℝ 2 μ) : ‖|f|‖ = ‖f‖ := by
      have h1 : ‖|f|‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs f] with x hx
        rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      exact le_antisymm (le_of_sq_le_sq h1.le (norm_nonneg _))
        (le_of_sq_le_sq h1.ge (norm_nonneg _))
    have h := real_inner_le_norm (|gradNorm u|) (|toLp u|)
    rw [L2.inner_def, hnorm_abs, hnorm_abs] at h
    refine (integral_congr_ae ?_).trans_le h
    filter_upwards [Lp.coeFn_abs (gradNorm u), Lp.coeFn_abs (toLp u)] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hl2 : ∫ x, (toLp u x) ^ 2 ∂μ = ‖toLp u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  calc |∫ x, ((gradNorm (mulSmooth φ u) x) ^ 2 - φ x ^ 2 * (gradNorm u x) ^ 2) ∂μ|
      ≤ ∫ x, |(gradNorm (mulSmooth φ u) x) ^ 2 - φ x ^ 2 * (gradNorm u x) ^ 2| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (2 * A * B * (|gradNorm u x| * |toLp u x|) + B ^ 2 * (toLp u x) ^ 2) ∂μ :=
        integral_mono_ae (hint1.sub hint2).abs hint_rhs hpt
    _ = 2 * A * B * (∫ x, |gradNorm u x| * |toLp u x| ∂μ) +
        B ^ 2 * (∫ x, (toLp u x) ^ 2 ∂μ) := by
        rw [integral_add (hint_prod.const_mul _) ((Lp.memLp (toLp u)).integrable_sq.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * A * B * (‖gradNorm u‖ * ‖toLp u‖) + B ^ 2 * ‖toLp u‖ ^ 2 := by
        rw [hl2]; gcongr
    _ = 2 * A * B * ‖gradNorm u‖ * ‖toLp u‖ + B ^ 2 * ‖toLp u‖ ^ 2 := by ring

/-- **Localization of Dirichlet energy along sequences vanishing in `L²`.** -/
theorem tendsto_dirichletForm_mulSmooth_sub_integral (φ : C^∞⟮I, M; ℝ⟯)
    {v : ℕ → SobolevH1 I M} {C : ℝ} (hbdd : ∀ j, ‖v j‖ ≤ C)
    (hL2 : Tendsto (fun j ↦ toLp (v j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ dirichletForm (mulSmooth φ (v j)) (mulSmooth φ (v j)) -
        ∫ x, φ x ^ 2 * (gradNorm (v j) x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) := by
  obtain ⟨A, hA, hφ⟩ := exists_bound_continuous φ (map_continuous φ)
  obtain ⟨B, hB, hgrad⟩ := exists_bound_continuous (fun x ↦ ‖mgradient I φ x‖)
    (continuous_norm_mgradient (φ.contMDiff.of_le (by simp)))
  have hgrad' : ∀ x, ‖mgradient I φ x‖ ≤ B := fun x ↦ by
    simpa only [abs_norm] using hgrad x
  have hnorm0 : Tendsto (fun j ↦ ‖toLp (v j)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hL2.norm
  refine squeeze_zero_norm (fun j ↦ ?_) (by simpa using
    (hnorm0.const_mul (2 * A * B * max C 0)).add ((hnorm0.pow 2).const_mul (B ^ 2)))
  rw [Real.norm_eq_abs]
  refine (abs_dirichletForm_mulSmooth_sub_integral_le φ hA hB hφ hgrad' (v j)).trans ?_
  have hgj : ‖gradNorm (v j)‖ ≤ max C 0 := by
    have hsq : ‖gradNorm (v j)‖ ^ 2 ≤ ‖v j‖ ^ 2 := by
      rw [norm_gradNorm_sq, norm_sq_eq_dirichletForm_add]; linarith [sq_nonneg ‖toLp (v j)‖]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans ((hbdd j).trans (le_max_left C 0))
  gcongr

/-! ### Constancy from vanishing Dirichlet energy -/

/-- **Zero Dirichlet energy implies constancy.** On a compact connected manifold without boundary
carrying a `C¹` Riemannian metric, `dirichletForm w w = 0` implies `w` is a constant function. -/
theorem exists_eq_ofSmooth_const_of_dirichletForm_eq_zero [I.Boundaryless] [PreconnectedSpace M]
    [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {w : SobolevH1 I M} (hw : dirichletForm w w = 0) :
    ∃ c : ℝ, w = ofSmooth (ContMDiffMap.const c) := by
  obtain ⟨C, -, hPW⟩ := exists_norm_toLp_sq_le (I := I) (M := M)
  set μ := riemannianVolume I M
  set V := μ.real univ
  rcases eq_or_ne V 0 with hV0 | hV0
  · refine ⟨0, toLp_injective ?_⟩
    have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff (measure_ne_top _ univ)).1 hV0
    apply Lp.ext; rw [Filter.EventuallyEq, ae_eq_bot.2 hμ0]; exact Filter.eventually_bot
  · set c : ℝ := V⁻¹ * ∫ x, toLp w x ∂μ
    refine ⟨c, ?_⟩
    let cc : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const c
    have hconst : ofSmooth cc = c • ofSmooth (1 : C^∞⟮I, M; ℝ⟯) := by
      rw [← map_smul]; congr 1; ext x; change c = c * 1; ring
    set w₀ : SobolevH1 I M := w - ofSmooth cc
    have hD₀ : dirichletForm w₀ w₀ = 0 := by
      have h1 : dirichletForm w (ofSmooth cc) = 0 := by
        rw [hconst, map_smul, dirichletForm_ofSmooth_one, smul_zero]
      have h2 : dirichletForm (ofSmooth cc) w = 0 := by rw [dirichletForm_comm, h1]
      have h3 : dirichletForm (ofSmooth cc) (ofSmooth cc) = 0 := by
        rw [hconst, map_smul, dirichletForm_ofSmooth_one, smul_zero]
      simp [w₀, map_sub, hw, h1, h2, h3]
    have hint₀ : ∫ x, toLp w₀ x ∂μ = 0 := by
      have hsub : toLp w₀ =ᵐ[μ] fun x ↦ toLp w x - c := by
        rw [show w₀ = w - ofSmooth cc from rfl, map_sub]
        filter_upwards [Lp.coeFn_sub (toLp w) (toLp (ofSmooth cc)),
          toLp_ofSmooth_ae_eq cc] with x hs hc
        rw [hs, Pi.sub_apply, hc]; rfl
      rw [integral_congr_ae hsub, integral_sub ((Lp.memLp (toLp w)).integrable one_le_two)
        (integrable_const c)]
      simp only [integral_const, smul_eq_mul, c, V]
      rw [← mul_assoc, mul_inv_cancel₀ hV0, one_mul, sub_self]
    have hnorm0 : ‖toLp w₀‖ ^ 2 ≤ 0 := by
      have := hPW w₀; rw [hD₀, hint₀] at this; simpa using this
    exact sub_eq_zero.1 (toLp_injective (by
      rw [map_zero]; exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm0 (sq_nonneg _)))))

/-- On a closed connected manifold with a `C¹` metric, `dirichletForm w w = 0` implies `toLp w`
is almost everywhere equal to a constant. -/
theorem exists_toLp_ae_eq_const_of_dirichletForm_eq_zero [I.Boundaryless] [PreconnectedSpace M]
    [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {w : SobolevH1 I M} (hw : dirichletForm w w = 0) :
    ∃ c : ℝ, toLp w =ᵐ[riemannianVolume I M] fun _ ↦ c := by
  obtain ⟨c, rfl⟩ := exists_eq_ofSmooth_const_of_dirichletForm_eq_zero hw
  exact ⟨c, toLp_ofSmooth_ae_eq (ContMDiffMap.const (I := I) (M := M) c)⟩

/-! ### Weak sequential compactness and Rellich–Kondrachov compactness -/

/-- **Weak sequential compactness in `H¹(M)`.** Every bounded sequence in `SobolevH1 I M` has a
weakly convergent subsequence. -/
theorem exists_subseq_tendsto_weak_of_bounded {u : ℕ → SobolevH1 I M} {C : ℝ}
    (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (w : SobolevH1 I M) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (SobolevH1 I M) w)) := by
  have hK : IsCompact (toWeakSpace ℝ (SobolevH1 I M) '' closedBall 0 (max C 0)) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 (max C 0)
  have hKc : IsCompact (closure (toWeakSpace ℝ (SobolevH1 I M) '' closedBall 0 (max C 0))) := by
    rwa [hK.isClosed.closure_eq]
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hKc (u := u) fun n ↦
    mem_closedBall_zero_iff.2 ((hbdd n).trans (le_max_left C 0))

/-- **Weak lower semicontinuity of the `H¹` norm squared.** -/
theorem norm_sq_le_of_tendsto_weak {u : ℕ → SobolevH1 I M} {w : SobolevH1 I M}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (SobolevH1 I M) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) w)))
    {B : ℝ} (hB : ∀ n, ‖u n‖ ^ 2 ≤ B) : ‖w‖ ^ 2 ≤ B := by
  have hinner : Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 ⟪w, w⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw) (innerSL ℝ w)
  have hlim : ‖w‖ ^ 2 ≤ ‖w‖ * Real.sqrt B := by
    rw [← real_inner_self_eq_norm_sq]
    exact le_of_tendsto hinner (Filter.Eventually.of_forall fun n ↦
      (real_inner_le_norm w (u n)).trans
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hB n)) (norm_nonneg w)))
  have hB0 : 0 ≤ B := (sq_nonneg ‖u 0‖).trans (hB 0)
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hB0
  · exact (pow_le_pow_left₀ (norm_nonneg w) (by nlinarith : ‖w‖ ≤ Real.sqrt B) 2).trans_eq
      (Real.sq_sqrt hB0)

/-- Cauchy–Schwarz inequality for `dirichletForm`. -/
theorem dirichletForm_le_sqrt_mul_sqrt (a b : SobolevH1 I M) :
    dirichletForm a b ≤ Real.sqrt (dirichletForm a a) * Real.sqrt (dirichletForm b b) := by
  have hDa := dirichletForm_self_nonneg a
  have hDb := dirichletForm_self_nonneg b
  have hsq : (dirichletForm a b) ^ 2 ≤ dirichletForm a a * dirichletForm b b := by
    by_cases h0 : dirichletForm b b = 0
    · have hlin (t : ℝ) : 0 ≤ dirichletForm a a + 2 * t * dirichletForm a b := by
        have := dirichletForm_self_nonneg (a + t • b)
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          dirichletForm_comm b a, h0, mul_zero, add_zero] at this
        linarith
      have hab0 : dirichletForm a b = 0 := by
        by_contra hne
        have := hlin (-(dirichletForm a a + 1) / (2 * dirichletForm a b))
        have : 2 * (-(dirichletForm a a + 1) / (2 * dirichletForm a b)) *
            dirichletForm a b = -(dirichletForm a a + 1) := by field_simp
        linarith
      rw [hab0, h0]; norm_num
    · have hpos : 0 < dirichletForm b b := lt_of_le_of_ne hDb (Ne.symm h0)
      have h := dirichletForm_self_nonneg (dirichletForm b b • a - dirichletForm a b • b)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        dirichletForm_comm b a] at h
      nlinarith
  have h1 := Real.le_sqrt_of_sq_le hsq; rwa [Real.sqrt_mul hDa] at h1

/-- **Weak lower semicontinuity of the Dirichlet energy.** -/
theorem dirichletForm_le_of_tendsto_weak {u : ℕ → SobolevH1 I M} {w : SobolevH1 I M}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (SobolevH1 I M) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) w)))
    {B : ℝ} (hB : ∀ n, dirichletForm (u n) (u n) ≤ B) : dirichletForm w w ≤ B := by
  have hD : Tendsto (fun n ↦ dirichletForm w (u n)) atTop (𝓝 (dirichletForm w w)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) (dirichletForm w)
  have hB0 : 0 ≤ B := (dirichletForm_self_nonneg (u 0)).trans (hB 0)
  have hlim : dirichletForm w w ≤ Real.sqrt (dirichletForm w w) * Real.sqrt B :=
    le_of_tendsto hD (Filter.Eventually.of_forall fun n ↦
      (dirichletForm_le_sqrt_mul_sqrt w (u n)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB n)) (Real.sqrt_nonneg _)))
  have hDw := dirichletForm_self_nonneg w
  rcases hDw.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hB0
  · have hsq := Real.sq_sqrt hDw
    have hsqrt_pos : 0 < Real.sqrt (dirichletForm w w) := Real.sqrt_pos.2 hpos
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by nlinarith : Real.sqrt (dirichletForm w w) ≤ Real.sqrt B) 2
    rwa [hsq, Real.sq_sqrt hB0] at h2

section Rellich

variable [I.Boundaryless]

/-- **Rellich–Kondrachov sequential compactness on closed manifolds.** Every bounded sequence
`(u n)` in `H¹(M)` admits a subsequence converging weakly in `H¹(M)`, strongly in `L²(M)`, and
almost everywhere to `toLp w`. -/
theorem exists_subseq_tendsto_weak_and_toLp_of_bounded {u : ℕ → SobolevH1 I M} {C : ℝ}
    (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (w : SobolevH1 I M) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (SobolevH1 I M) w)) ∧
      Tendsto (fun k ↦ toLp (u (φ k))) atTop (𝓝 (toLp w)) ∧
      ∀ᵐ x ∂riemannianVolume I M,
        Tendsto (fun k ↦ toLp (u (φ k)) x) atTop (𝓝 (toLp w x)) := by
  obtain ⟨w, φ₁, hφ₁, hweak₁⟩ := exists_subseq_tendsto_weak_of_bounded hbdd
  obtain ⟨y, φ₂, hφ₂, hL2₂⟩ :=
    (isCompactOperator_toLp (I := I) (M := M)).exists_subseq_tendsto (u := fun k ↦ u (φ₁ k))
      (fun k ↦ hbdd (φ₁ k))
  have hyw : y = toLp w := by
    apply ext_inner_left ℝ; intro g
    have h1 : Tendsto (fun k ↦ ⟪g, toLp (u (φ₁ (φ₂ k)))⟫_ℝ)
        atTop (𝓝 ⟪g, y⟫_ℝ) :=
      ((innerSL ℝ g).continuous.tendsto y).comp hL2₂
    have h2 : Tendsto (fun k ↦ ⟪g, toLp (u (φ₁ (φ₂ k)))⟫_ℝ)
        atTop (𝓝 ⟪g, toLp w⟫_ℝ) := by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1
          (hweak₁.comp hφ₂.tendsto_atTop)) ((innerSL ℝ g).comp toLp)
    exact tendsto_nhds_unique h1 h2
  rw [hyw] at hL2₂
  obtain ⟨φ₃, hφ₃, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2₂).exists_seq_tendsto_ae
  exact ⟨w, φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃),
    hweak₁.comp (hφ₂.comp hφ₃).tendsto_atTop, hL2₂.comp hφ₃.tendsto_atTop, hae⟩

end Rellich

end TauCeti.Manifold.SobolevH1

end
