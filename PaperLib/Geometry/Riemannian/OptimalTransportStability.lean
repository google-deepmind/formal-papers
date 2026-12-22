/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Poisson

import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Smooth Log-Densities, Normal-Chart Volume Distortion, and Weighted Sobolev Solvability

This module develops four reusable Riemannian-analytic primitives on finite-dimensional smooth
Riemannian manifolds `(M, g)`, formulated directly on `TauCeti.Manifold` carriers under standard
Lean axioms:

1. **Smooth `C²`-bounded log-density measures**: Borel measures `μ = exp(f) dVol_g` with smooth
   log-density `f` satisfying pointwise `C⁰`, gradient, and Hessian bounds by `C_bar`, together with
   basic examples and non-examples (Riemannian volume vs. zero and Dirac measures) and
   convex-mixture stability `(1 - t) μ + t ν` with explicit bound `C_bar + C_bar ^ 2`.
2. **McCann exponential transport maps**: `x ↦ exp_x (-∇u(x))` and its smoothness on domains
   inside the exponential domain (unconditionally on compact boundaryless Hausdorff manifolds).
3. **Uniform normal-chart metric equivalence and volume lower bounds**: on compact Hausdorff
   boundaryless manifolds, for any `0 < c < 1 < C`, a uniform normal radius `r₀ > 0` on which the
   pullback normal-coordinate metric is uniformly `(c, C)`-equivalent to the Euclidean metric, and
   the resulting Loewner–determinant Jacobian lower bound `C ^ (-n / 2)` for normal-chart volume.
4. **Weighted Dirichlet forms and weak solvability on `SobolevH1`**: the continuous symmetric
   bilinear form `(u, v) ↦ ∫ ⟪∇u, ∇v⟫ ρ dVol_g` for essentially bounded measurable weights `ρ`, its
   coercivity comparison with `dirichletForm`, and unique zero-`ρ`-mean weak solvability via the
   Lax–Milgram theorem and the Poincaré–Wirtinger inequality.

## Main declarations

- `PaperLib.Geometry.Riemannian.HasBoundedC2LogDensity`,
  `PaperLib.Geometry.Riemannian.hasBoundedC2LogDensity_iff`
- `PaperLib.Geometry.Riemannian.hasBoundedC2LogDensity_riemannianVolume`,
  `PaperLib.Geometry.Riemannian.not_hasBoundedC2LogDensity_zero`,
  `PaperLib.Geometry.Riemannian.not_hasBoundedC2LogDensity_dirac`,
  `PaperLib.Geometry.Riemannian.HasBoundedC2LogDensity.convexComb`
- `PaperLib.Geometry.Riemannian.mcCannMap`, `PaperLib.Geometry.Riemannian.contMDiff_mcCannMap`
- `PaperLib.Geometry.Riemannian.exists_pos_normal_chart_metric_equiv_of_compactSpace`,
  `PaperLib.Geometry.Riemannian.normal_chart_volume_lower_bound_of_metric_equiv`
- `PaperLib.Geometry.Riemannian.weightedDirichletForm`,
  `PaperLib.Geometry.Riemannian.weightedDirichletForm_ofSmooth`,
  `PaperLib.Geometry.Riemannian.mul_dirichletForm_le_weightedDirichletForm`,
  `PaperLib.Geometry.Riemannian.existsUnique_weighted_dirichlet_weak_solution`

## References

- R. J. McCann, *Polar factorization of maps on Riemannian manifolds*, Geometric and Functional
  Analysis **11** (2001), 589–608, DOI: `10.1007/pl00001679`.
- E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, American Mathematical Society, 2000, DOI: `10.1090/cln/005`.
* Micah Warren, *A quantitative stability result for regularity of optimal transport on compact
  manifolds*, arXiv:2507.09035 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixOrder NNReal Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian

section LogDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A Borel measure `μ` on a smooth Riemannian manifold `(M, g)` has a **`C²`-bounded smooth
log-density** with constant `C_bar` if `μ = exp(f) dVol_g` for a smooth function `f : M → ℝ` whose
pointwise value, Riemannian gradient norm, and Riemannian Hessian norm are bounded by `C_bar`. -/
def HasBoundedC2LogDensity (μ : Measure M) (C_bar : ℝ) : Prop :=
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
    μ = (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))) ∧
    ∀ x : M, |f x| ≤ C_bar ∧ ‖mgradient I f x‖ ≤ C_bar ∧
      ∀ v w : TangentSpace I x, |hessian I f x v w| ≤ C_bar * ‖v‖ * ‖w‖

variable (I) in
/-- Characterization of `PaperLib.Geometry.Riemannian.HasBoundedC2LogDensity`. -/
theorem hasBoundedC2LogDensity_iff (μ : Measure M) (C_bar : ℝ) :
    HasBoundedC2LogDensity I μ C_bar ↔
      (have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
        μ = (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))) ∧
        ∀ x : M, |f x| ≤ C_bar ∧ ‖mgradient I f x‖ ≤ C_bar ∧
          ∀ v w : TangentSpace I x, |hessian I f x v w| ≤ C_bar * ‖v‖ * ‖w‖) :=
  Iff.rfl

/-- On a nonempty manifold, any `C²` log-density bound `C_bar` is nonnegative. -/
theorem HasBoundedC2LogDensity.nonneg [Nonempty M] {μ : Measure M} {C_bar : ℝ}
    (h : HasBoundedC2LogDensity I μ C_bar) : 0 ≤ C_bar := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨f, -, -, hf⟩ := hasBoundedC2LogDensity_iff I μ C_bar |>.mp h
  exact (abs_nonneg (f x)).trans (hf x).1

/-- Monotonicity of `HasBoundedC2LogDensity` in the `C²` bound `C_bar`. -/
theorem HasBoundedC2LogDensity.mono {μ : Measure M} {C₁ C₂ : ℝ}
    (h : HasBoundedC2LogDensity I μ C₁) (hC : C₁ ≤ C₂) :
    HasBoundedC2LogDensity I μ C₂ := by
  rw [hasBoundedC2LogDensity_iff] at h ⊢
  obtain ⟨f, hf, hμ, hbound⟩ := h
  refine ⟨f, hf, hμ, fun x ↦ ?_⟩
  obtain ⟨hf0, hf1, hf2⟩ := hbound x
  refine ⟨hf0.trans hC, hf1.trans hC, fun v w ↦ (hf2 v w).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hC (mul_nonneg (norm_nonneg v) (norm_nonneg w))]

/-- The Riemannian volume measure itself has `0`-bounded smooth log-density (`f = 0`). -/
theorem hasBoundedC2LogDensity_riemannianVolume :
    have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    HasBoundedC2LogDensity I (riemannianVolume I M) 0 := by
  rw [hasBoundedC2LogDensity_iff]
  exact ⟨fun _ ↦ 0, contMDiff_const, by simp, fun _ ↦ ⟨by simp, by simp, fun _ _ ↦ by simp⟩⟩

/-- Any measure with a `C²`-bounded smooth log-density assigns strictly positive mass to every
nonempty open set. -/
theorem HasBoundedC2LogDensity.measure_pos_of_isOpen {μ : Measure M} {C_bar : ℝ}
    (h : HasBoundedC2LogDensity I μ C_bar) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < μ U := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨f, -, rfl, hbound⟩ := hasBoundedC2LogDensity_iff I μ C_bar |>.mp h
  rw [withDensity_apply _ hU.measurableSet]
  have hvol_pos : 0 < riemannianVolume I M U := hU.measure_pos (riemannianVolume I M) hne
  have hexp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-C_bar)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hlb : ENNReal.ofReal (Real.exp (-C_bar)) * riemannianVolume I M U ≤
      ∫⁻ x in U, ENNReal.ofReal (Real.exp (f x)) ∂riemannianVolume I M := by
    rw [show ENNReal.ofReal (Real.exp (-C_bar)) * riemannianVolume I M U =
        ∫⁻ _ in U, ENNReal.ofReal (Real.exp (-C_bar)) ∂riemannianVolume I M by
      rw [setLIntegral_const, mul_comm]]
    exact setLIntegral_mono' hU.measurableSet fun x _ ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hbound x).1).1)
  exact (ENNReal.mul_pos hexp_pos.ne' hvol_pos.ne').trans_le hlb

/-- On a nonempty smooth Lindelöf Riemannian manifold, the zero measure never admits a
`C²`-bounded smooth log-density. -/
theorem not_hasBoundedC2LogDensity_zero [Nonempty M] (C_bar : ℝ) :
    ¬ HasBoundedC2LogDensity I (0 : Measure M) C_bar := fun h ↦ by
  simpa using h.measure_pos_of_isOpen isOpen_univ univ_nonempty

/-- On a nontrivial `T1` smooth Lindelöf Riemannian manifold, no Dirac probability measure admits a
`C²`-bounded smooth log-density. -/
theorem not_hasBoundedC2LogDensity_dirac [Nontrivial M] [T1Space M] (x₀ : M) (C_bar : ℝ) :
    ¬ HasBoundedC2LogDensity I (Measure.dirac x₀) C_bar := fun h ↦ by
  obtain ⟨x₁, hx₁⟩ := exists_ne x₀
  have hpos := h.measure_pos_of_isOpen isOpen_compl_singleton ⟨x₁, hx₁⟩
  simp at hpos

/-- On a nonempty manifold, no measure admits a `C²`-bounded smooth log-density with negative
bound `C_bar < 0`. -/
theorem not_hasBoundedC2LogDensity_of_neg [Nonempty M] {μ : Measure M} {C_bar : ℝ}
    (hC : C_bar < 0) : ¬ HasBoundedC2LogDensity I μ C_bar :=
  fun h ↦ not_lt_of_ge h.nonneg hC

/-- Any measure with a `C²`-bounded log-density is absolutely continuous with respect to
`riemannianVolume I M`. -/
theorem HasBoundedC2LogDensity.absolutelyContinuous {μ : Measure M} {C_bar : ℝ}
    (h : HasBoundedC2LogDensity I μ C_bar) :
    have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    μ ≪ riemannianVolume I M := by
  obtain ⟨f, -, rfl, -⟩ := hasBoundedC2LogDensity_iff I μ C_bar |>.mp h
  exact withDensity_absolutelyContinuous _ _

/-- Pointwise positive density bounds `exp(-C_bar) ≤ w x ≤ exp(C_bar)` extracted from
`HasBoundedC2LogDensity`. -/
theorem HasBoundedC2LogDensity.exists_density_bounds {μ : Measure M} {C_bar : ℝ}
    (h : HasBoundedC2LogDensity I μ C_bar) :
    have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧
      μ = (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (w x)) ∧
      ∀ x : M, Real.exp (-C_bar) ≤ w x ∧ w x ≤ Real.exp C_bar := by
  obtain ⟨f, hf, rfl, hbound⟩ := hasBoundedC2LogDensity_iff I μ C_bar |>.mp h
  refine ⟨Real.exp ∘ f, Real.contDiff_exp.contMDiff.comp hf, rfl, fun x ↦ ?_⟩
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp (hbound x).1).1,
    Real.exp_le_exp.mpr (abs_le.mp (hbound x).1).2⟩

/-- **Convex-mixture stability of `C²`-bounded log-densities.**
If `μ` and `ν` both satisfy `HasBoundedC2LogDensity` with constant `C_bar` and `t ∈ [0, 1]`, then
the linear interpolation `(1 - t) μ + t ν` satisfies `HasBoundedC2LogDensity` with constant
`C_bar + C_bar ^ 2`. -/
theorem HasBoundedC2LogDensity.convexComb {μ ν : Measure M} {C_bar t : ℝ}
    (hμ : HasBoundedC2LogDensity I μ C_bar) (hν : HasBoundedC2LogDensity I ν C_bar)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasBoundedC2LogDensity I (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν)
      (C_bar + C_bar ^ 2) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [hasBoundedC2LogDensity_iff] at hμ hν ⊢
  obtain ⟨f, hf, rfl, hfb⟩ := hμ; obtain ⟨g, hg, rfl, hgb⟩ := hν
  have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hexpf_smooth : ContMDiff I 𝓘(ℝ) ∞ (Real.exp ∘ f) := Real.contDiff_exp.contMDiff.comp hf
  have hexpg_smooth : ContMDiff I 𝓘(ℝ) ∞ (Real.exp ∘ g) := Real.contDiff_exp.contMDiff.comp hg
  set ρ : M → ℝ := fun x ↦ (1 - t) * Real.exp (f x) + t * Real.exp (g x)
  have hρ_pos : ∀ x : M, 0 < ρ x := fun x ↦ by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [ρ, Real.exp_pos]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (Real.exp_pos _).le)
        (mul_pos ht_pos (Real.exp_pos _))
  have hρ_smooth : ContMDiff I 𝓘(ℝ) ∞ ρ :=
    (contMDiff_const.mul hexpf_smooth).add (contMDiff_const.mul hexpg_smooth)
  set k : M → ℝ := fun x ↦ Real.log (ρ x)
  have hk_smooth : ContMDiff I 𝓘(ℝ) ∞ k := hρ_smooth.log fun x ↦ (hρ_pos x).ne'
  have hmeas : ENNReal.ofReal (1 - t) •
        (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))) +
      ENNReal.ofReal t •
        (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x))) =
      (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (k x))) := by
    have hmf : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (f x))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hf.continuous.measurable)
    have hmg : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (g x))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hg.continuous.measurable)
    rw [← withDensity_smul _ hmf, ← withDensity_smul _ hmg,
      ← withDensity_add_left (hmf.const_smul (ENNReal.ofReal (1 - t)))]
    refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
    rw [Real.exp_log (hρ_pos x), ← ENNReal.ofReal_mul ht1, ← ENNReal.ofReal_mul ht0,
      ← ENNReal.ofReal_add (mul_nonneg ht1 (Real.exp_pos _).le)
        (mul_nonneg ht0 (Real.exp_pos _).le)]
  refine ⟨k, hk_smooth, hmeas, fun x ↦ ?_⟩
  have hC0 : 0 ≤ C_bar := (abs_nonneg (f x)).trans (hfb x).1
  have hfx := abs_le.mp (hfb x).1; have hgx := abs_le.mp (hgb x).1
  have hρ_lo : Real.exp (-C_bar) ≤ ρ x :=
    (show Real.exp (-C_bar) = (1 - t) * Real.exp (-C_bar) + t * Real.exp (-C_bar) by ring).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfx.1) ht1)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgx.1) ht0))
  have hρ_hi : ρ x ≤ Real.exp C_bar :=
    (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfx.2) ht1)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgx.2) ht0)).trans_eq (by ring)
  have hk0 : |k x| ≤ C_bar + C_bar ^ 2 := by
    have hk_abs : |k x| ≤ C_bar := abs_le.mpr
      ⟨by simpa [k] using Real.log_le_log (Real.exp_pos _) hρ_lo,
       by simpa [k] using Real.log_le_log (hρ_pos x) hρ_hi⟩
    linarith [sq_nonneg C_bar]
  set θ : ℝ := (1 - t) * Real.exp (f x) / ρ x
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg ht1 (Real.exp_pos _).le) (hρ_pos x).le
  have h1θ : 1 - θ = t * Real.exp (g x) / ρ x := by
    have hsum : (1 - t) * Real.exp (f x) + t * Real.exp (g x) = ρ x := rfl
    dsimp only [θ]; rw [one_sub_div (hρ_pos x).ne']; congr 1; linarith
  have h1θ0 : 0 ≤ 1 - θ := h1θ ▸ div_nonneg (mul_nonneg ht0 (Real.exp_pos _).le) (hρ_pos x).le
  have hf_diff := hf.mdifferentiable (by simp); have hg_diff := hg.mdifferentiable (by simp)
  have hgrad_ρ : mgradient I ρ x = ((1 - t) * Real.exp (f x)) • mgradient I f x +
      (t * Real.exp (g x)) • mgradient I g x := by
    have hρ_eq : ρ = (1 - t) • (Real.exp ∘ f) + t • (Real.exp ∘ g) := rfl
    have h1_diff : MDifferentiable I 𝓘(ℝ) ((1 - t) • (Real.exp ∘ f)) :=
      ((contMDiff_const (c := 1 - t)).mul hexpf_smooth).mdifferentiable (by simp)
    have h2_diff : MDifferentiable I 𝓘(ℝ) (t • (Real.exp ∘ g)) :=
      ((contMDiff_const (c := t)).mul hexpg_smooth).mdifferentiable (by simp)
    rw [hρ_eq, mgradient_add h1_diff h2_diff]
    simp only [Pi.add_apply, mgradient_smul, Pi.smul_apply]
    rw [mgradient_comp_deriv Real.differentiableAt_exp (hf_diff x),
      mgradient_comp_deriv Real.differentiableAt_exp (hg_diff x),
      Real.deriv_exp, smul_smul, smul_smul]
  have hgrad_k : mgradient I k x = θ • mgradient I f x + (1 - θ) • mgradient I g x := by
    rw [show k = Real.log ∘ ρ from rfl,
      mgradient_comp_deriv (Real.differentiableAt_log (hρ_pos x).ne')
        (hρ_smooth.mdifferentiable (by simp) x), Real.deriv_log, hgrad_ρ, smul_add,
      smul_smul, smul_smul, h1θ]
    simp [θ, div_eq_inv_mul, mul_comm]
  have hk1 : ‖mgradient I k x‖ ≤ C_bar + C_bar ^ 2 := by
    rw [hgrad_k]
    have h1 := (norm_add_le (θ • mgradient I f x) ((1 - θ) • mgradient I g x)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg h1θ0])
    linarith [h1, mul_le_mul_of_nonneg_left (hfb x).2.1 hθ0,
      mul_le_mul_of_nonneg_left (hgb x).2.1 h1θ0, sq_nonneg C_bar]
  refine ⟨hk0, hk1, fun v w ↦ ?_⟩
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  have hg2 : ContMDiff I 𝓘(ℝ) 2 g := hg.of_le (by simp)
  have hexpf2 : ContMDiff I 𝓘(ℝ) 2 (Real.exp ∘ f) := hexpf_smooth.of_le (by simp)
  have hexpg2 : ContMDiff I 𝓘(ℝ) 2 (Real.exp ∘ g) := hexpg_smooth.of_le (by simp)
  have hhess_exp : ∀ (u : M → ℝ), ContMDiff I 𝓘(ℝ) 2 u → hessian I (Real.exp ∘ u) x v w =
      Real.exp (u x) * (hessian I u x v w + mvfderiv I u x v * mvfderiv I u x w) := fun u hu ↦ by
    rw [hessian_comp Real.contDiff_exp.contDiffAt hu.contMDiffAt v w, Real.deriv_exp,
      Real.deriv_exp]
    ring
  have hhess_ρ : hessian I ρ x v w =
      (1 - t) * Real.exp (f x) * (hessian I f x v w + mvfderiv I f x v * mvfderiv I f x w) +
        t * Real.exp (g x) * (hessian I g x v w + mvfderiv I g x v * mvfderiv I g x w) := by
    have hρ_eq : ρ = (1 - t) • (Real.exp ∘ f) + t • (Real.exp ∘ g) := rfl
    have h1_c2 : ContMDiff I 𝓘(ℝ) 2 ((1 - t) • (Real.exp ∘ f)) :=
      (contMDiff_const (c := 1 - t)).mul hexpf2
    have h2_c2 : ContMDiff I 𝓘(ℝ) 2 (t • (Real.exp ∘ g)) :=
      (contMDiff_const (c := t)).mul hexpg2
    rw [hρ_eq, hessian_add I h1_c2 h2_c2 x v w,
      hessian_smul I (1 - t) hexpf2 x v w, hessian_smul I t hexpg2 x v w,
      hhess_exp f hf2, hhess_exp g hg2]
    ring
  have hdρ_apply : ∀ z : TangentSpace I x, mvfderiv I ρ x z =
      (1 - t) * Real.exp (f x) * mvfderiv I f x z + t * Real.exp (g x) * mvfderiv I g x z :=
    fun z ↦ by rw [← inner_mgradient, hgrad_ρ, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_mgradient, inner_mgradient]
  have hhess_k : hessian I k x v w = θ * hessian I f x v w + (1 - θ) * hessian I g x v w +
      θ * (1 - θ) * (mvfderiv I f x v - mvfderiv I g x v) *
        (mvfderiv I f x w - mvfderiv I g x w) := by
    have hdd_log : deriv (deriv Real.log) (ρ x) = -((ρ x) ^ 2)⁻¹ := by
      rw [Real.deriv_log', deriv_inv]
    rw [show k = Real.log ∘ ρ from rfl, hessian_comp (Real.contDiffAt_log.mpr (hρ_pos x).ne')
      (hρ_smooth.of_le (by simp)).contMDiffAt v w, Real.deriv_log, hdd_log,
      hhess_ρ, hdρ_apply v, hdρ_apply w, h1θ]
    have hne := (hρ_pos x).ne'
    have hρ_def : (1 - t) * Real.exp (f x) + t * Real.exp (g x) = ρ x := rfl
    dsimp only [θ]; field_simp [hne]
    linear_combination ((1 - t) * Real.exp (f x) * hessian I f x v w +
      t * Real.exp (g x) * hessian I g x v w) * hρ_def
  have hθ_prod : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have hdf_le : ∀ z : TangentSpace I x,
      |mvfderiv I f x z - mvfderiv I g x z| ≤ 2 * C_bar * ‖z‖ := fun z ↦ by
    rw [← inner_mgradient, ← inner_mgradient, ← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
    linarith [norm_sub_le (mgradient I f x) (mgradient I g x), (hfb x).2.1, (hgb x).2.1]
  rw [hhess_k]
  have hterm1 : |θ * hessian I f x v w + (1 - θ) * hessian I g x v w| ≤ C_bar * ‖v‖ * ‖w‖ := by
    have h1 := (abs_add_le (θ * hessian I f x v w) ((1 - θ) * hessian I g x v w)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg h1θ0])
    linarith [h1, mul_le_mul_of_nonneg_left ((hfb x).2.2 v w) hθ0,
      mul_le_mul_of_nonneg_left ((hgb x).2.2 v w) h1θ0]
  have hterm2 : |θ * (1 - θ) * (mvfderiv I f x v - mvfderiv I g x v) *
      (mvfderiv I f x w - mvfderiv I g x w)| ≤ C_bar ^ 2 * ‖v‖ * ‖w‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg h1θ0]
    have hprod_df := mul_le_mul (hdf_le v) (hdf_le w) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hθ_prod hprod_df (by positivity) (by positivity)
    linarith
  linarith [abs_add_le (θ * hessian I f x v w + (1 - θ) * hessian I g x v w)
    (θ * (1 - θ) * (mvfderiv I f x v - mvfderiv I g x v) *
      (mvfderiv I f x w - mvfderiv I g x w)), hterm1, hterm2]

end LogDensity

/-! ### McCann Exponential Transport Map -/

section McCannMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **McCann's exponential transport map** `x ↦ exp_x (-∇u(x))` generated by a scalar Kantorovich
potential `u : M → ℝ` on a Riemannian manifold `(M, g)`. -/
def mcCannMap (u : M → ℝ) (x : M) : M :=
  riemannianExp I M x (-mgradient I u x)

/-- Definitional unfolding of `PaperLib.Geometry.Riemannian.mcCannMap`. -/
theorem mcCannMap_def (u : M → ℝ) (x : M) :
    mcCannMap I M u x = riemannianExp I M x (-mgradient I u x) := by
  rw [mcCannMap]

@[simp]
theorem mcCannMap_const [I.Boundaryless] [T2Space M] (c : ℝ) (x : M) :
    mcCannMap I M (fun _ ↦ c) x = x := by simp [mcCannMap]

@[simp]
theorem mcCannMap_zero [I.Boundaryless] [T2Space M] :
    mcCannMap I M (0 : M → ℝ) = id := funext (mcCannMap_const 0)

/-- On a boundaryless Hausdorff smooth Riemannian manifold, `mcCannMap I M u` is smooth whenever
`u` is smooth and `-∇u(x) ∈ expDomain I M x` everywhere. -/
theorem contMDiff_mcCannMap_of_mem_expDomain [I.Boundaryless] [T2Space M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hexp : ∀ x : M, -mgradient I u x ∈ expDomain I M x) :
    ContMDiff I I ∞ (mcCannMap I M u) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact contMDiffOn_riemannianExp_tangentBundle.comp_contMDiff
    (contMDiff_neg_mgradient (n := ∞) (by simpa using hu)) hexp

/-- On a compact boundaryless Hausdorff smooth Riemannian manifold, `mcCannMap I M u` is smooth
for every smooth scalar potential `u : M → ℝ`. -/
theorem contMDiff_mcCannMap [I.Boundaryless] [T2Space M] [CompactSpace M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) : ContMDiff I I ∞ (mcCannMap I M u) :=
  contMDiff_mcCannMap_of_mem_expDomain hu fun _ ↦ by simp

end McCannMap

/-! ### Uniform Normal-Chart Metric Equivalence on Compact Manifolds -/

section NormalChartMetricEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma exists_nhds_normal_chart_metric_equiv [CompactSpace M]
    {c C : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hC1 : 1 < C) (p₀ : M) :
    ∃ r > 0, ∃ U ∈ 𝓝 p₀, ∀ p ∈ U,
      ∀ (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
        (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))), v ∈ ball 0 r →
        ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          c * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
            (fun w ↦ riemannianExp I M p (e w)) v ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 ∧
          ‖ξ‖ ^ 2 ≤ C * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
            (fun w ↦ riemannianExp I M p (e w)) v ξ‖ ^ 2 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨U₀, hU₀_open, hp₀U₀, frame, hframe_smooth, hframe_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) p₀
  let n := Module.finrank ℝ E
  let Φ (p : M) (w : EuclideanSpace ℝ (Fin n)) : TangentSpace I p := ∑ i : Fin n, w i • frame i p
  have hΦ_lin : ∀ p : M, IsLinearMap ℝ (Φ p) := fun p ↦
    { map_add := fun x y ↦ by simp only [Φ, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul := fun c x ↦ by
        simp only [Φ, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] }
  have hΦ_isom : ∀ p ∈ U₀, ∀ w : EuclideanSpace ℝ (Fin n), ‖Φ p w‖ = ‖w‖ := fun p hp w ↦ by
    let b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p) :=
      OrthonormalBasis.mk (hframe_ortho p hp) (hframe_smooth.generating hp)
    rw [show Φ p w = b.repr.symm w by rw [← b.sum_repr_symm w]; simp [Φ, b],
      LinearIsometryEquiv.norm_map]
  let Ψ : M × EuclideanSpace ℝ (Fin n) → TangentBundle I M :=
    fun q ↦ TotalSpace.mk' E q.1 (Φ q.1 q.2)
  have hΨ_smooth : ContMDiffOn (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞ Ψ
      (U₀ ×ˢ univ) := by
    have hproj : ContMDiffOn (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I ∞ Prod.fst
        (U₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := contMDiff_fst.contMDiffOn
    have hsec : ∀ i : Fin n, ContMDiffOn (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
        (fun q : M × EuclideanSpace ℝ (Fin n) ↦ TotalSpace.mk' E q.1 (frame i q.1))
        (U₀ ×ˢ univ) := fun i ↦ (hframe_smooth.contMDiffOn i).comp hproj fun _ hq ↦ hq.1
    have hcoord : ∀ i : Fin n, ContMDiffOn (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ) ∞
        (fun q : M × EuclideanSpace ℝ (Fin n) ↦ q.2 i) (U₀ ×ˢ univ) := fun i ↦
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).contMDiff.comp
        contMDiff_snd).contMDiffOn
    exact ContMDiffOn.sum_sectionAlong (V := TangentSpace I) Finset.univ
      (fun i (q : M × EuclideanSpace ℝ (Fin n)) ↦ q.2 i • frame i q.1) hproj fun i _ ↦
        (hcoord i).smul_totalSpace (hsec i)
  let G : M × EuclideanSpace ℝ (Fin n) → M := fun q ↦ riemannianExp I M q.1 (Φ q.1 q.2)
  have hG_smooth : ContMDiffOn (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I ∞ G (U₀ ×ˢ univ) :=
    contMDiffOn_riemannianExp_tangentBundle.comp hΨ_smooth fun _ _ ↦ by simp
  let W_dom : Set ((M × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
    (U₀ ×ˢ univ) ×ˢ univ
  have hW_open : IsOpen W_dom := (hU₀_open.prod isOpen_univ).prod isOpen_univ
  let L_vec : (M × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      TangentBundle (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M × EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ equivTangentBundleProd I M 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) |>.symm
      (TotalSpace.mk' E z.1.1 0,
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
          (E := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) z.1.2 z.2)
  have hL_smooth : ContMDiff
      ((I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).tangent ∞ L_vec := by
    have hz1 : ContMDiff
        ((I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        I.tangent ∞
        (fun z : (M × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
          TotalSpace.mk' E z.1.1 0) :=
      contMDiff_tangentBundle_mk_zero (contMDiff_fst.comp contMDiff_fst)
    have hz2 : ContMDiff
        ((I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞
        (fun z : (M × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
          TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
            (E := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) z.1.2 z.2) := fun z ↦ by
      rw [Bundle.contMDiffAt_totalSpace_iff]
      exact ⟨(contMDiff_snd.comp contMDiff_fst).contMDiffAt,
        by simpa [trivializationAt_model_space_apply] using contMDiff_snd.contMDiffAt (x := z)⟩
    exact contMDiff_equivTangentBundleProd_symm.comp (hz1.prodMk hz2)
  let N_fn : (M × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ ‖(tangentMapWithin (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I G (U₀ ×ˢ univ)
      (L_vec z)).snd‖ ^ 2
  have hN_cont : ContinuousOn N_fn W_dom := by
    have htm := (hG_smooth.contMDiffOn_tangentMapWithin (m := 0) (by simp)
      (hU₀_open.prod isOpen_univ).uniqueMDiffOn).continuousOn
    have hcomp : ContinuousOn
        (fun z ↦ tangentMapWithin (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I G (U₀ ×ˢ univ)
          (L_vec z)) W_dom :=
      htm.comp hL_smooth.continuous.continuousOn fun _ hz ↦ hz.1
    exact ((TauCeti.continuous_norm_bundle E (TangentSpace I)).comp_continuousOn hcomp).pow 2
  have hN_eval : ∀ p ∈ U₀, ∀ v u : EuclideanSpace ℝ (Fin n), N_fn ((p, v), u) =
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (Φ p v) (Φ p u)‖ ^ 2 := by
    intro p hp v u
    have hmem : (p, v) ∈ U₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) := ⟨hp, mem_univ v⟩
    have hopen_uv : IsOpen (U₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
      hU₀_open.prod isOpen_univ
    have hN1 : N_fn ((p, v), u) = ‖mfderiv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I G (p, v)
        ((L_vec ((p, v), u)).snd)‖ ^ 2 := by
      simp only [N_fn, tangentMapWithin]
      rw [show (L_vec ((p, v), u)).proj = (p, v) from rfl, mfderivWithin_of_isOpen hopen_uv hmem]
      rfl
    rw [hN1]; congr 2
    let ι_p : EuclideanSpace ℝ (Fin n) → M × EuclideanSpace ℝ (Fin n) := fun w ↦ (p, w)
    have hι_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ι_p v :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hG_diff : MDifferentiableAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I G (p, v) :=
      ((hG_smooth (p, v) hmem).contMDiffAt (hopen_uv.mem_nhds hmem)).mdifferentiableAt (by simp)
    let u_tv : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) v := u
    have hL_snd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ι_p v u_tv = (L_vec ((p, v), u)).snd := by
      have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ι_p v =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun _ ↦ p) v).prod
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id v) :=
        mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id
      rw [h1, mfderiv_const, mfderiv_id]
      rfl
    rw [← hL_snd, ← mfderiv_comp_apply v hG_diff hι_diff]
    let LΦ : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I p :=
      LinearMap.toContinuousLinearMap (hΦ_lin p).mk'
    have hcomp_Φ := mfderiv_comp_apply v
      ((contMDiffAt_riemannianExp (by simp)).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (LΦ v))
      LΦ.mdifferentiableAt u_tv
    rwa [LΦ.mfderiv_eq] at hcomp_Φ
  have hunit : ∀ᶠ q : M × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, 0),
      ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        C⁻¹ < N_fn (q, u) ∧ N_fn (q, u) < c⁻¹ := by
    apply (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).eventually_forall_of_forall_eventually
    intro u hu
    refine (hN_cont.continuousAt
      (hW_open.mem_nhds ⟨⟨hp₀U₀, mem_univ 0⟩, mem_univ u⟩)).eventually
      (p := fun y ↦ C⁻¹ < y ∧ y < c⁻¹) ?_
    rw [hN_eval p₀ hp₀U₀ 0 u, (hΦ_lin p₀).map_zero]
    simp only [mfderiv_riemannianExp_apply_zero]
    rw [riemannianExp_zero, hΦ_isom p₀ hp₀U₀ u, show ‖u‖ = 1 by simpa using hu, one_pow]
    exact Ioo_mem_nhds (inv_lt_one_of_one_lt₀ hC1) (one_lt_inv₀ hc0 |>.mpr hc1)
  rw [nhds_prod_eq] at hunit
  obtain ⟨U₁, hU₁_nhds, V₁, hV₁_nhds, hUV⟩ := Filter.eventually_prod_iff.mp hunit
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hV₁_nhds
  refine ⟨r, hr_pos, U₀ ∩ {x | U₁ x}, inter_mem (hU₀_open.mem_nhds hp₀U₀) hU₁_nhds, ?_⟩
  intro p ⟨hpU₀, hpU₁⟩ e v hv ξ
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p) :=
    OrthonormalBasis.mk (hframe_ortho p hpU₀) (hframe_smooth.generating hpU₀)
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := e.trans b.repr
  have he_eq : ∀ w : EuclideanSpace ℝ (Fin n), e w = Φ p (R w) := fun w ↦ by
    rw [show Φ p (R w) = b.repr.symm (R w) by rw [← b.sum_repr_symm (R w)]; simp [Φ, b]]
    simp [R]
  have hRv : R v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    simpa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using hv
  have hchain_e : ∀ w : EuclideanSpace ℝ (Fin n),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun z ↦ riemannianExp I M p (e z)) v w =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e v) (e w) := fun w ↦ by
    let Le : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I p := e.toContinuousLinearEquiv
    let w_tv : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) v := w
    have hcomp_e := mfderiv_comp_apply v
      ((contMDiffAt_riemannianExp (by simp)).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (Le v))
      Le.mdifferentiableAt w_tv
    rwa [Le.mfderiv_eq] at hcomp_e
  rw [hchain_e ξ, he_eq v, he_eq ξ]
  let A : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (Φ p (R v))) :=
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (Φ p (R v))).comp
      (NormedSpace.fromTangentSpace (Φ p (R v))).symm.toContinuousLinearMap
  have hA : ∀ z : TangentSpace I p,
      A z = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (Φ p (R v)) z := fun z ↦ by
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_symm_apply]
  rw [← hA]
  by_cases hξ : ξ = 0
  · subst hξ; rw [map_zero, (hΦ_lin p).map_zero, map_zero]; simp
  have hRξ_pos : 0 < ‖R ξ‖ := by rw [LinearIsometryEquiv.norm_map]; exact norm_pos_iff.mpr hξ
  let u : EuclideanSpace ℝ (Fin n) := ‖R ξ‖⁻¹ • R ξ
  have hu_sphere : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRξ_pos.le),
      inv_mul_cancel₀ hRξ_pos.ne']
  have hbounds := hUV hpU₁ (hr_ball hRv) u hu_sphere
  rw [hN_eval p hpU₀ (R v) u, ← hA] at hbounds
  have hΦ_scale : Φ p (R ξ) = ‖ξ‖ • Φ p u := by
    rw [show R ξ = ‖ξ‖ • u by
      rw [show ‖ξ‖ = ‖R ξ‖ from (LinearIsometryEquiv.norm_map R ξ).symm]
      exact (smul_inv_smul₀ hRξ_pos.ne' (R ξ)).symm, (hΦ_lin p).map_smul]
  rw [hΦ_scale, A.map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg ξ), mul_pow]
  have hC0 : 0 < C := zero_lt_one.trans hC1
  have hlo : c * (‖ξ‖ ^ 2 * ‖A (Φ p u)‖ ^ 2) ≤ ‖ξ‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbounds.2.le hc0.le
    rw [mul_inv_cancel₀ hc0.ne'] at hmul
    nlinarith [sq_nonneg ‖ξ‖]
  have hhi : ‖ξ‖ ^ 2 ≤ C * (‖ξ‖ ^ 2 * ‖A (Φ p u)‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hbounds.1.le hC0.le
    rw [mul_inv_cancel₀ hC0.ne'] at hmul
    nlinarith [sq_nonneg ‖ξ‖]
  exact ⟨hlo, hhi⟩

/-- **Uniform normal-chart metric equivalence on closed Riemannian manifolds.**
On a compact Hausdorff boundaryless smooth Riemannian manifold `(M, g)`, for any constants
`0 < c < 1 < C`, there exists a uniform radius `r₀ > 0` such that at every base point `p : M`,
`Metric.ball (0 : TangentSpace I p) r₀` is a normal domain and, for every linear isometry
`e : ℝⁿ ≃ₗᵢ[ℝ] TangentSpace I p` (`n = finrank ℝ E`), every `v ∈ ball 0 r₀`, and every tangent
vector `ξ ∈ ℝⁿ`, the normal-coordinate pullback metric satisfies
`c * ‖d(exp_p ∘ e)_v ξ‖² ≤ ‖ξ‖² ≤ C * ‖d(exp_p ∘ e)_v ξ‖²`. -/
theorem exists_pos_normal_chart_metric_equiv_of_compactSpace [CompactSpace M]
    {c C : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hC1 : 1 < C) :
    ∃ r₀ > 0, ∀ p : M, IsNormalDomain I M p (ball 0 r₀) ∧
      ∀ (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
        (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))), v ∈ ball 0 r₀ →
        ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          c * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
            (fun w ↦ riemannianExp I M p (e w)) v ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 ∧
          ‖ξ‖ ^ 2 ≤ C * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
            (fun w ↦ riemannianExp I M p (e w)) v ξ‖ ^ 2 := by
  obtain ⟨r_norm, hr_norm, _, -, hU_univ, hnormal⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  choose! R hR U hU hRU using
    exists_nhds_normal_chart_metric_equiv (I := I) (M := M) hc0 hc1 hC1
  obtain ⟨t, -, hcov⟩ := isCompact_univ.elim_nhds_subcover U fun p _ ↦ hU p
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine ⟨r_norm, hr_norm, fun p ↦ False.elim ?_⟩
    simpa using hcov (mem_univ p)
  let r₀ := min r_norm (t.inf' ht R)
  have hr₀ : 0 < r₀ := lt_min hr_norm ((Finset.lt_inf'_iff ht).mpr fun q _ ↦ hR q)
  refine ⟨r₀, hr₀, fun p ↦
    ⟨(hnormal p (hU_univ (mem_univ p))).ball (ball_subset_ball (min_le_left _ _)) hr₀,
      fun e v hv ξ ↦ ?_⟩⟩
  obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.mp (hcov (mem_univ p))
  exact hRU q p hpq e v (ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le R hqt)) hv) ξ

end NormalChartMetricEquiv

section NormalChartVolumeLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Normal-chart Riemannian volume lower bound from metric equivalence.**
Under the normal-chart metric bound `‖ξ‖² ≤ C * ‖d(exp_p ∘ e)_v ξ‖²` on `ball 0 r₀` for `C > 0`,
the pushforward to normal coordinates of `(riemannianVolume I M).restrict (exp_p '' ball 0 r₀)`
dominates `C ^ (-(n : ℝ) / 2) • volume` on every measurable subset `s ⊆ ball 0 r₀`
(`n = finrank ℝ E`), and equals `(riemannianVolume I M) ((exp_p ∘ e) '' s)`. -/
theorem normal_chart_volume_lower_bound_of_metric_equiv {r₀ C : ℝ} (hC : 0 < C) {p : M}
    (hnorm : IsNormalDomain I M p (ball 0 r₀))
    (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
    (hmet : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀,
      ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        ‖ξ‖ ^ 2 ≤ C * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
          (fun w ↦ riemannianExp I M p (e w)) v ξ‖ ^ 2) :
    ∀ s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      MeasurableSet s → s ⊆ ball 0 r₀ →
        ENNReal.ofReal (C ^ (-(Module.finrank ℝ E : ℝ) / 2)) * volume s ≤
          (((riemannianVolume I M).restrict (riemannianExp I M p '' ball 0 r₀)).map
            (fun q ↦ e.symm (riemannianLog I M p (ball 0 r₀) q))) s ∧
          (((riemannianVolume I M).restrict (riemannianExp I M p '' ball 0 r₀)).map
            (fun q ↦ e.symm (riemannianLog I M p (ball 0 r₀) q))) s =
            (riemannianVolume I M) ((fun w ↦ riemannianExp I M p (e w)) '' s) := by
  let n := Module.finrank ℝ E
  have hmaps : MapsTo e.toContinuousLinearEquiv (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)
      (ball (0 : TangentSpace I p) r₀) := fun v hv ↦ by simpa [mem_ball_zero_iff] using hv
  obtain ⟨Φ, hΦ_src, hΦ_coe⟩ :=
    hnorm.exists_partialDiffeomorph_riemannianExp_comp e.toContinuousLinearEquiv isOpen_ball hmaps
  let Φ1 : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (EuclideanSpace ℝ (Fin n)) M 1 :=
    Φ.ofLE (by simp)
  have hΦ1_src : Φ1.source = ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    simpa [Φ1, PartialDiffeomorph.ofLE_toPartialEquiv] using hΦ_src
  have hΦ1_coe : ⇑Φ1 = fun w ↦ riemannianExp I M p (e w) := by
    ext w; simpa [Φ1, PartialDiffeomorph.ofLE_toPartialEquiv, Function.comp_apply] using
      congrFun hΦ_coe w
  have hΦ1_tgt : Φ1.target = riemannianExp I M p '' ball 0 r₀ := by
    rw [← Φ1.toPartialEquiv.image_source_eq_target, hΦ1_src, hΦ1_coe]
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨e w, by simpa [mem_ball_zero_iff] using hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨e.symm z, by simpa [mem_ball_zero_iff] using hz, by simp⟩
  let b₀ : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hb₀_haar : b₀.toBasis.addHaar = volume := b₀.addHaar_eq_volume
  have hjac_lb : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
      C ^ (-(n : ℝ) / 2) ≤ riemannianJacobian (I := I) b₀.toBasis Φ1 v := by
    intro v hv
    let D : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (Φ1 v) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Φ1 v
    let G_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ (fun i ↦ D (b₀ i))
    have hloew : (C⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ G_mat := by
      rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((Matrix.posSemidef_gram ℝ (fun i ↦ D (b₀ i))).isHermitian.sub
          (Matrix.PosSemidef.one.smul (inv_nonneg.mpr hC.le)).isHermitian) fun x ↦ ?_
      let ξ : EuclideanSpace ℝ (Fin n) := ∑ i, x i • b₀ i
      have hξ_norm : ‖ξ‖ ^ 2 = ∑ i, (x i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_inner]
        have hterm : ∀ j : Fin n, ⟪x j • b₀ j, x i • b₀ i⟫_ℝ = if j = i then (x i) ^ 2 else 0 :=
          fun j ↦ by
            rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b₀.orthonormal]
            simp only [conj_trivial]; split_ifs with hji <;> [subst hji; skip] <;> ring
        simp [hterm]
      have hDξ_norm : ‖D ξ‖ ^ 2 = star x ⬝ᵥ G_mat.mulVec x := by
        rw [← real_inner_self_eq_norm_sq, show D ξ = ∑ i, x i • D (b₀ i) by
          simp [ξ, map_sum, map_smul], sum_inner]
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial,
          G_mat, Matrix.gram_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
      have h1x : star x ⬝ᵥ ((C⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x) =
          C⁻¹ * ∑ i, (x i) ^ 2 := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.star_apply,
          RCLike.star_def, conj_trivial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hm := hmet v hv ξ
      have hD_norm : ‖D ξ‖ ^ 2 = ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (fun w ↦ riemannianExp I M p (e w)) v ξ‖ ^ 2 := by simp only [D]; rw [hΦ1_coe]; rfl
      have hCinv : C⁻¹ * ‖ξ‖ ^ 2 ≤ ‖D ξ‖ ^ 2 := by
        rw [hD_norm]
        have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hC.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hmul
      rw [Matrix.sub_mulVec, dotProduct_sub, ← hDξ_norm, h1x, ← hξ_norm]; linarith
    have hdet_le : (C⁻¹ ^ n) ≤ G_mat.det := by
      simpa [Matrix.det_smul, Fintype.card_fin] using
        (Matrix.PosSemidef.one.smul (inv_nonneg.mpr hC.le)).det_le_det hloew
    have hpow_sqrt : Real.sqrt (C⁻¹ ^ n) = C ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast C⁻¹ n,
        ← Real.rpow_mul (inv_nonneg.mpr hC.le), Real.inv_rpow hC.le, ← Real.rpow_neg hC.le]
      congr 1; ring
    rw [riemannianJacobian_eq_sqrt_det_gram, OrthonormalBasis.coe_toBasis, ← hpow_sqrt]
    exact Real.sqrt_le_sqrt hdet_le
  intro s hs hs_sub
  have hs_src : s ⊆ Φ1.source := by rwa [hΦ1_src]
  let logMap : M → EuclideanSpace ℝ (Fin n) := fun q ↦ e.symm (riemannianLog I M p (ball 0 r₀) q)
  have hlog_meas : AEMeasurable logMap
      ((riemannianVolume I M).restrict (riemannianExp I M p '' ball 0 r₀)) :=
    (e.symm.continuous.comp_continuousOn hnorm.continuousOn_riemannianLog).aemeasurable
      hnorm.isOpen_image.measurableSet
  have hΦs_meas : MeasurableSet ((fun w ↦ riemannianExp I M p (e w)) '' s) := by
    have hsub_emb : MeasurableEmbedding (Φ1.source.domRestrict Φ1) :=
      (MeasurableEmbedding.subtypeVal Φ1.open_target.measurableSet).comp
        Φ1.toOpenPartialHomeomorph.toHomeomorphSourceTarget.measurableEmbedding
    rw [show (fun w ↦ riemannianExp I M p (e w)) '' s =
        Φ1.source.domRestrict Φ1 '' (Subtype.val ⁻¹' s) by
      rw [Set.image_domRestrict, inter_eq_left.mpr hs_src, hΦ1_coe]]
    exact hsub_emb.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  have hpre_inter : logMap ⁻¹' s ∩ riemannianExp I M p '' ball 0 r₀ =
      (fun w ↦ riemannianExp I M p (e w)) '' s := by
    ext q; constructor
    · rintro ⟨hq_pre, z, hz, rfl⟩
      exact ⟨e.symm z, (show logMap (riemannianExp I M p z) = e.symm z by
        simp [logMap, hnorm.riemannianLog_riemannianExp hz]) ▸ hq_pre, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      have hew : e w ∈ ball (0 : TangentSpace I p) r₀ := by
        simpa [mem_ball_zero_iff] using hs_sub hw
      exact ⟨by simp [logMap, hnorm.riemannianLog_riemannianExp hew, hw], e w, hew, rfl⟩
  have hmap_eq :
      (((riemannianVolume I M).restrict (riemannianExp I M p '' ball 0 r₀)).map logMap) s =
        (riemannianVolume I M) ((fun w ↦ riemannianExp I M p (e w)) '' s) := by
    rw [Measure.map_apply_of_aemeasurable hlog_meas hs,
      Measure.restrict_apply' hnorm.isOpen_image.measurableSet, hpre_inter]
  refine ⟨?_, hmap_eq⟩; rw [hmap_eq]
  have himg_sub : (fun w ↦ riemannianExp I M p (e w)) '' s ⊆ Φ1.target := by
    rw [hΦ1_tgt]; rintro _ ⟨w, hw, rfl⟩
    exact ⟨e w, by simpa [mem_ball_zero_iff] using hs_sub hw, rfl⟩
  let T := (fun w ↦ riemannianExp I M p (e w)) '' s
  have hcov := Φ1.setLIntegral_riemannianVolume_eq one_ne_zero b₀.toBasis
    (T.indicator (fun _ ↦ (1 : ℝ≥0∞)))
  have hlhs : ∫⁻ y in Φ1.target, T.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂riemannianVolume I M =
      (riemannianVolume I M) T := by
    rw [lintegral_indicator hΦs_meas, lintegral_const, one_mul, Measure.restrict_apply_univ,
      Measure.restrict_apply hΦs_meas, inter_eq_left.mpr himg_sub]
  have hpre_T : Φ1.source ∩ Φ1 ⁻¹' T = s := by
    ext x; constructor
    · rintro ⟨hx_src, w, hw, hwx⟩
      exact (Φ1.toPartialEquiv.injOn hx_src (hs_src hw) (by rw [← hwx, hΦ1_coe])).symm ▸ hw
    · exact fun hx ↦ ⟨hs_src hx, x, hx, by rw [hΦ1_coe]⟩
  have hind_comp : ∀ x ∈ Φ1.source,
      ENNReal.ofReal (riemannianJacobian (I := I) b₀.toBasis Φ1 x) *
          T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ1 x) =
        s.indicator (fun y ↦ ENNReal.ofReal (riemannianJacobian (I := I) b₀.toBasis Φ1 y)) x := by
    intro x hx; by_cases hxs : x ∈ s
    · simp [hxs, show Φ1 x ∈ T from ⟨x, hxs, by rw [hΦ1_coe]⟩]
    · simp [hxs, show Φ1 x ∉ T from fun h ↦ hxs (hpre_T.subset ⟨hx, h⟩)]
  rw [hlhs, setLIntegral_congr_fun Φ1.open_source.measurableSet hind_comp,
    lintegral_indicator hs, Measure.restrict_restrict hs, inter_eq_left.mpr hs_src, hb₀_haar]
    at hcov
  rw [hcov, show ENNReal.ofReal (C ^ (-(n : ℝ) / 2)) * volume s =
      ∫⁻ _ in s, ENNReal.ofReal (C ^ (-(n : ℝ) / 2)) ∂volume by
        rw [setLIntegral_const, mul_comm]]
  exact setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal (hjac_lb x (hs_sub hx))

end NormalChartVolumeLowerBound

/-! ### Weighted Dirichlet Forms and Linearized Weak Solvability on `SobolevH1` -/

section WeightedSobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

open SobolevH1

private lemma integrable_inner_mgradient_mul_of_bound {ρ : M → ℝ} {C : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ (riemannianVolume I M))
    (hρ_bd : ∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C) (u v : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun x ↦ ⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x) (riemannianVolume I M) := by
  have hu := u.contMDiff.of_le (n := ∞) (m := 1) (by simp)
  have hv := v.contMDiff.of_le (n := ∞) (m := 1) (by simp)
  exact Integrable.mul_bdd (c := C) (continuous_inner_mgradient hu hv).integrable_of_compactSpace
    hρ_meas (hρ_bd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

private lemma abs_integral_inner_mgradient_mul_le {ρ : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hρ_bd : ∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C) (u v : C^∞⟮I, M; ℝ⟯) :
    |∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x ∂riemannianVolume I M| ≤
      C * ‖ofSmooth u‖ * ‖ofSmooth v‖ := by
  have hu := u.contMDiff.of_le (n := ∞) (m := 1) (by simp)
  have hv := v.contMDiff.of_le (n := ∞) (m := 1) (by simp)
  have hint_norm : Integrable (fun x ↦ C * (‖mgradient I u x‖ * ‖mgradient I v x‖))
      (riemannianVolume I M) :=
    ((continuous_norm_mgradient hu).mul (continuous_norm_mgradient hv)).integrable_of_compactSpace
      |>.const_mul C
  have hpw : ∀ᵐ x ∂riemannianVolume I M,
      ‖⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x‖ ≤
        C * (‖mgradient I u x‖ * ‖mgradient I v x‖) := by
    filter_upwards [hρ_bd] with x hx
    rw [norm_mul, Real.norm_eq_abs (ρ x), mul_comm C]
    exact mul_le_mul (norm_inner_le_norm _ _) hx (abs_nonneg _) (by positivity)
  let gu : C(M, ℝ) := ⟨fun x ↦ ‖mgradient I u x‖, continuous_norm_mgradient hu⟩
  let gv : C(M, ℝ) := ⟨fun x ↦ ‖mgradient I v x‖, continuous_norm_mgradient hv⟩
  have hcs : ∫ x, ‖mgradient I u x‖ * ‖mgradient I v x‖ ∂riemannianVolume I M ≤
      ‖ofSmooth u‖ * ‖ofSmooth v‖ := by
    have hinner : ∫ x, ‖mgradient I u x‖ * ‖mgradient I v x‖ ∂riemannianVolume I M =
        ⟪ContinuousMap.toLp 2 (riemannianVolume I M) ℝ gu,
          ContinuousMap.toLp 2 (riemannianVolume I M) ℝ gv⟫_ℝ := by
      rw [ContinuousMap.inner_toLp]; simp [gu, gv, mul_comm]
    exact hinner ▸ (real_inner_le_norm _ _).trans
      (mul_le_mul (norm_toLp_norm_mgradient_le u) (norm_toLp_norm_mgradient_le v)
        (norm_nonneg _) (norm_nonneg _))
  calc |∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x ∂riemannianVolume I M|
      ≤ ∫ x, C * (‖mgradient I u x‖ * ‖mgradient I v x‖) ∂riemannianVolume I M := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le hint_norm hpw
    _ = C * ∫ x, ‖mgradient I u x‖ * ‖mgradient I v x‖ ∂riemannianVolume I M :=
        integral_const_mul C _
    _ ≤ C * ‖ofSmooth u‖ * ‖ofSmooth v‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs hC

private def preWeightedDirichletRight (ρ : M → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hρ_meas : AEStronglyMeasurable ρ (riemannianVolume I M))
    (hρ_bd : ∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C)
    (u : C^∞⟮I, M; ℝ⟯) : PreSobolevH1 I M →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun v := ∫ x, ⟪mgradient I u x, mgradient I (PreSobolevH1.ofPreSobolevH1 v) x⟫_ℝ * ρ x
        ∂riemannianVolume I M
      map_add' v₁ v₂ := by
        obtain ⟨v₁, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective v₁
        obtain ⟨v₂, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective v₂
        have hv₁ := v₁.contMDiff.of_le (n := ∞) (m := 1) (by simp)
        have hv₂ := v₂.contMDiff.of_le (n := ∞) (m := 1) (by simp)
        simp only [map_add, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, ContMDiffMap.coe_add,
          mgradient_add (hv₁.mdifferentiable one_ne_zero) (hv₂.mdifferentiable one_ne_zero),
          Pi.add_apply, inner_add_right, add_mul]
        exact integral_add (integrable_inner_mgradient_mul_of_bound hρ_meas hρ_bd u v₁)
          (integrable_inner_mgradient_mul_of_bound hρ_meas hρ_bd u v₂)
      map_smul' r v := by
        obtain ⟨v, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective v
        simp only [map_smul, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, ContMDiffMap.coe_smul,
          mgradient_smul, Pi.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        rw [show (fun x ↦ r * ⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x) =
            fun x ↦ r * (⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x) from funext fun _ ↦ by ring,
          integral_const_mul] }
    (C * ‖ofSmooth u‖) fun v ↦ by
      obtain ⟨v, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective v
      have hnv : ‖PreSobolevH1.toPreSobolevH1 v‖ = ‖ofSmooth v‖ := by
        rw [ofSmooth_apply, UniformSpace.Completion.norm_coe]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1,
        Real.norm_eq_abs, hnv]
      exact abs_integral_inner_mgradient_mul_le hC hρ_bd u v

private def preWeightedDirichletBilin (ρ : M → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hρ_meas : AEStronglyMeasurable ρ (riemannianVolume I M))
    (hρ_bd : ∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C) :
    PreSobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun u := (preWeightedDirichletRight ρ C hC hρ_meas hρ_bd
        (PreSobolevH1.ofPreSobolevH1 u)).fromCompletion
      map_add' u₁ u₂ := by
        obtain ⟨u₁, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u₁
        obtain ⟨u₂, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u₂
        ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
        have hu₁ := u₁.contMDiff.of_le (n := ∞) (m := 1) (by simp)
        have hu₂ := u₂.contMDiff.of_le (n := ∞) (m := 1) (by simp)
        simp only [map_add, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, add_apply,
          ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe, preWeightedDirichletRight,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_add,
          mgradient_add (hu₁.mdifferentiable one_ne_zero) (hu₂.mdifferentiable one_ne_zero),
          Pi.add_apply, inner_add_left, add_mul]
        exact integral_add (integrable_inner_mgradient_mul_of_bound hρ_meas hρ_bd u₁ v)
          (integrable_inner_mgradient_mul_of_bound hρ_meas hρ_bd u₂ v)
      map_smul' r u := by
        obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
        ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
        simp only [map_smul, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, smul_apply, ofSmooth_apply,
          ContinuousLinearMap.fromCompletion_apply_coe, preWeightedDirichletRight,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_smul,
          mgradient_smul, Pi.smul_apply, inner_smul_left, conj_trivial, RingHom.id_apply,
          smul_eq_mul]
        rw [show (fun x ↦ r * ⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x) =
            fun x ↦ r * (⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x) from funext fun _ ↦ by ring,
          integral_const_mul] }
    C fun u ↦ by
      obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
      have hnu : ‖PreSobolevH1.toPreSobolevH1 u‖ = ‖ofSmooth u‖ := by
        rw [ofSmooth_apply, UniformSpace.Completion.norm_coe]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, hnu]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun w ↦ ?_
      refine induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun v ↦ ?_
      simp only [ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe,
        preWeightedDirichletRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, Real.norm_eq_abs]
      simpa [ofSmooth_apply] using abs_integral_inner_mgradient_mul_le hC hρ_bd u v

/-- The **weighted Dirichlet form** on `SobolevH1 I M` with bounded measurable weight `ρ : M → ℝ`,
extending `(u, v) ↦ ∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x ∂riemannianVolume I M` from
smooth functions by `H¹` continuity (`weightedDirichletForm_ofSmooth`). When `ρ` is not essentially
bounded and measurable, `weightedDirichletForm` defaults to `0`. -/
def weightedDirichletForm (ρ : M → ℝ) : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ := by
  classical
  exact if h : ∃ C : ℝ, 0 ≤ C ∧ AEStronglyMeasurable ρ (riemannianVolume I M) ∧
      (∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C) then
    (preWeightedDirichletBilin ρ h.choose h.choose_spec.1 h.choose_spec.2.1
      h.choose_spec.2.2).fromCompletion
  else
    0

/-- On smooth functions, `weightedDirichletForm ρ` evaluates to `∫ ⟪∇u, ∇v⟫ ρ dV` for every
essentially bounded measurable weight `ρ`. -/
theorem weightedDirichletForm_ofSmooth {ρ : M → ℝ} {C : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ (riemannianVolume I M))
    (hρ_bd : ∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C) (u v : C^∞⟮I, M; ℝ⟯) :
    weightedDirichletForm ρ (ofSmooth u) (ofSmooth v) =
      ∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ * ρ x ∂riemannianVolume I M := by
  have hex : ∃ C' : ℝ, 0 ≤ C' ∧ AEStronglyMeasurable ρ (riemannianVolume I M) ∧
      (∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C') :=
    ⟨max 0 C, le_max_left 0 C, hρ_meas, hρ_bd.mono fun _ hx ↦ hx.trans (le_max_right 0 C)⟩
  simp only [weightedDirichletForm, dite_eq_left_of_eq_true (eq_true hex), ofSmooth_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, preWeightedDirichletBilin,
    preWeightedDirichletRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]

/-- The weighted Dirichlet form is symmetric on `SobolevH1 I M`. -/
theorem weightedDirichletForm_comm (ρ : M → ℝ) (w v : SobolevH1 I M) :
    weightedDirichletForm ρ w v = weightedDirichletForm ρ v w := by
  by_cases hex : ∃ C : ℝ, 0 ≤ C ∧ AEStronglyMeasurable ρ (riemannianVolume I M) ∧
      (∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C)
  · obtain ⟨C, _, hρ_meas, hρ_bd⟩ := hex
    refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u₁ ↦ ?_
    refine induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun u₂ ↦ ?_
    rw [weightedDirichletForm_ofSmooth hρ_meas hρ_bd, weightedDirichletForm_ofSmooth hρ_meas hρ_bd]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [real_inner_comm])
  · simp [weightedDirichletForm, dite_eq_right_of_eq_false (eq_false hex)]

/-- The weighted Dirichlet form vanishes against the constant function `1`. -/
@[simp]
theorem weightedDirichletForm_ofSmooth_one (ρ : M → ℝ) (w : SobolevH1 I M) :
    weightedDirichletForm ρ w (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) = 0 := by
  by_cases hex : ∃ C : ℝ, 0 ≤ C ∧ AEStronglyMeasurable ρ (riemannianVolume I M) ∧
      (∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ C)
  · obtain ⟨C, _, hρ_meas, hρ_bd⟩ := hex
    refine induction_on w (isClosed_eq (by fun_prop) continuous_const) fun u ↦ ?_
    rw [weightedDirichletForm_ofSmooth hρ_meas hρ_bd, ContMDiffMap.coe_one, Pi.one_def,
      mgradient_const]; simp
  · simp [weightedDirichletForm, dite_eq_right_of_eq_false (eq_false hex)]

/-- For the constant weight `1`, `weightedDirichletForm` coincides with `dirichletForm`. -/
theorem weightedDirichletForm_const_one :
    weightedDirichletForm (I := I) (M := M) (fun _ ↦ (1 : ℝ)) = dirichletForm := by
  ext w v
  refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u₁ ↦ ?_
  refine induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun u₂ ↦ ?_
  rw [weightedDirichletForm_ofSmooth aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun _ ↦ by norm_num : ∀ᵐ _ ∂riemannianVolume I M, |(1 : ℝ)| ≤ 1),
    dirichletForm_ofSmooth]
  simp only [mul_one]

/-- If `m₀ ≤ ρ ≤ M₀` almost everywhere, `m₀ * dirichletForm w w ≤ weightedDirichletForm ρ w w`. -/
theorem mul_dirichletForm_le_weightedDirichletForm {ρ : M → ℝ} {m₀ M₀ : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ (riemannianVolume I M))
    (hρ_lo : ∀ᵐ x ∂riemannianVolume I M, m₀ ≤ ρ x)
    (hρ_hi : ∀ᵐ x ∂riemannianVolume I M, ρ x ≤ M₀) (w : SobolevH1 I M) :
    m₀ * dirichletForm w w ≤ weightedDirichletForm ρ w w := by
  have hbd : ∀ᵐ x ∂riemannianVolume I M, |ρ x| ≤ max |m₀| |M₀| := by
    filter_upwards [hρ_lo, hρ_hi] with x hlo hhi
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left |m₀| |M₀|)).trans ((neg_abs_le m₀).trans hlo),
      hhi.trans ((le_abs_self M₀).trans (le_max_right |m₀| |M₀|))⟩
  refine induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [dirichletForm_ofSmooth, weightedDirichletForm_ofSmooth hρ_meas hbd, ← integral_const_mul]
  have hu := u.contMDiff.of_le (n := ∞) (m := 1) (by simp)
  refine integral_mono_ae
    ((continuous_inner_mgradient hu hu).integrable_of_compactSpace.const_mul m₀)
    (integrable_inner_mgradient_mul_of_bound hρ_meas hbd u u) ?_
  filter_upwards [hρ_lo] with x hlo
  nlinarith [real_inner_self_nonneg (x := mgradient I u x)]

/-- **Weighted Lax–Milgram solvability on `SobolevH1 I M`.**
On a compact boundaryless preconnected `C¹` Riemannian manifold `(M, g)`, let `ρ_μ : M → ℝ` be an
a.e. strongly measurable density satisfying `0 < m₀ ≤ ρ_μ x ≤ M₀` everywhere, and let `h : M → ℝ`
satisfy `MemLp h 2 (riemannianVolume I M)` and the weighted compatibility condition
`∫ x, h x * ρ_μ x ∂riemannianVolume I M = 0`. Then there exists a unique `z : SobolevH1 I M` with
`∫ x, toLp z x * ρ_μ x ∂riemannianVolume I M = 0` solving
`∀ η : SobolevH1 I M, -weightedDirichletForm ρ_μ z η = ∫ x, toLp η x * h x * ρ_μ x ∂Vol_g`. -/
theorem existsUnique_weighted_dirichlet_weak_solution [I.Boundaryless] [PreconnectedSpace M]
    {ρ_μ : M → ℝ} {m₀ M₀ : ℝ} (hm₀ : 0 < m₀)
    (hρ_meas : AEStronglyMeasurable ρ_μ (riemannianVolume I M))
    (hρ_bounds : ∀ x : M, m₀ ≤ ρ_μ x ∧ ρ_μ x ≤ M₀)
    {h : M → ℝ} (hh_lp : MemLp h 2 (riemannianVolume I M))
    (hh_zero : ∫ x, h x * ρ_μ x ∂riemannianVolume I M = 0) :
    ∃! z : SobolevH1 I M,
      ∫ x, toLp z x * ρ_μ x ∂riemannianVolume I M = 0 ∧
      ∀ η : SobolevH1 I M,
        -weightedDirichletForm ρ_μ z η =
          ∫ x, toLp η x * h x * ρ_μ x ∂riemannianVolume I M := by
  set μ := riemannianVolume I M
  by_cases hne : Nonempty M
  · have : Nonempty M := hne
    have hM₀ : 0 < M₀ := hm₀.trans_le ((hρ_bounds (Classical.arbitrary M)).1.trans
      (hρ_bounds (Classical.arbitrary M)).2)
    have hρ_abs : ∀ᵐ x ∂μ, |ρ_μ x| ≤ M₀ := Filter.Eventually.of_forall fun x ↦
      abs_le.mpr ⟨by linarith [hm₀, (hρ_bounds x).1], (hρ_bounds x).2⟩
    have hρ_lp2 : MemLp ρ_μ 2 μ :=
      MemLp.of_bound hρ_meas M₀ (hρ_abs.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
    set ρLp : Lp ℝ 2 μ := hρ_lp2.toLp ρ_μ
    set J : StrongDual ℝ (SobolevH1 I M) := (innerSL ℝ ρLp).comp toLp
    have hJ (w : SobolevH1 I M) : J w = ∫ x, toLp w x * ρ_μ x ∂μ := by
      simp only [J, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae (hρ_lp2.coeFn_toLp.mono fun x hx ↦ ?_)
      simp [ρLp, hx, mul_comm]
    set I_clm : StrongDual ℝ (SobolevH1 I M) :=
      (innerSL ℝ (toLp (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)))).comp toLp
    have hI_clm (w : SobolevH1 I M) : I_clm w = ∫ x, toLp w x ∂μ := by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm,
        inner_toLp_ofSmooth_right]; simp [μ]
    set B : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
      weightedDirichletForm ρ_μ + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp J J
    have hB_apply (w v : SobolevH1 I M) :
        B w v = weightedDirichletForm ρ_μ w v + J w * J v := rfl
    have hV_tot : 0 < μ.real univ := by
      rw [← riemannianTotalVolume_def (E := E) (I := I) (M := M)]
      exact riemannianTotalVolume_pos (I := I) (M := M)
    have hB_coercive : IsCoercive B := by
      obtain ⟨C_P, hCP_nn, hCP⟩ := exists_norm_toLp_sq_le (I := I) (M := M)
      set V := μ.real univ; have hV_pos : 0 < V := hV_tot
      have hint_ρ : Integrable ρ_μ μ := hρ_lp2.integrable one_le_two
      set I_ρ := ∫ x, ρ_μ x ∂μ
      have hI_ρ_lb : m₀ * V ≤ I_ρ := by
        rw [show m₀ * V = ∫ _ : M, m₀ ∂μ by simp [V, mul_comm]]
        exact integral_mono_ae (integrable_const m₀) hint_ρ
          (Filter.Eventually.of_forall fun x ↦ (hρ_bounds x).1)
      have hI_ρ_pos : 0 < I_ρ := (mul_pos hm₀ hV_pos).trans_le hI_ρ_lb
      have hmean_bound : ∀ w : SobolevH1 I M, (∫ x, toLp w x ∂μ) ^ 2 ≤
          (2 * V ^ 2 / I_ρ ^ 2) * (J w) ^ 2 +
            (2 * M₀ ^ 2 * V ^ 3 / I_ρ ^ 2) * C_P * dirichletForm w w := by
        intro w; simp only [← hI_clm]
        refine induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ ?_
        have hu_int : Integrable u μ := (map_continuous u).integrable_of_compactSpace
        set u_bar := (∫ x, u x ∂μ) / V
        have hdecomp : ∫ x, u x * ρ_μ x ∂μ - u_bar * I_ρ = ∫ x, (u x - u_bar) * ρ_μ x ∂μ := by
          rw [show (fun x ↦ (u x - u_bar) * ρ_μ x) = fun x ↦ u x * ρ_μ x - u_bar * ρ_μ x from
              funext fun _ ↦ sub_mul _ _ _,
            integral_sub (Integrable.mul_bdd (c := M₀) hu_int hρ_meas
              (hρ_abs.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])) (hint_ρ.const_mul u_bar),
            integral_const_mul]
        have hcs_u : (∫ x, (u x - u_bar) * ρ_μ x ∂μ) ^ 2 ≤
            M₀ ^ 2 * V * ∫ x, (u x - u_bar) ^ 2 ∂μ := by
          let gu : C(M, ℝ) :=
            ⟨fun x ↦ |u x - u_bar|, (map_continuous u).sub continuous_const |>.abs⟩
          let g1 : C(M, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
          have h1 : |∫ x, (u x - u_bar) * ρ_μ x ∂μ| ≤ M₀ * ∫ x, |u x - u_bar| ∂μ := by
            have hpw : ∀ᵐ x ∂μ, ‖(u x - u_bar) * ρ_μ x‖ ≤ M₀ * |u x - u_bar| := by
              filter_upwards [hρ_abs] with x hx
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M₀]
              exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
            rw [← Real.norm_eq_abs, ← integral_const_mul]
            exact norm_integral_le_of_norm_le
              ((map_continuous gu).integrable_of_compactSpace.const_mul M₀) hpw
          have h2 : (∫ x, |u x - u_bar| ∂μ) ^ 2 ≤ V * ∫ x, (u x - u_bar) ^ 2 ∂μ := by
            have hin : ∫ x, |u x - u_bar| ∂μ =
                ⟪ContinuousMap.toLp 2 μ ℝ gu, ContinuousMap.toLp 2 μ ℝ g1⟫_ℝ := by
              rw [ContinuousMap.inner_toLp]; simp [gu, g1]
            have hgu_sq : ‖ContinuousMap.toLp 2 μ ℝ gu‖ ^ 2 = ∫ x, (u x - u_bar) ^ 2 ∂μ := by
              rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]; simp [gu, ← sq, sq_abs]
            have hg1_sq : ‖ContinuousMap.toLp 2 μ ℝ g1‖ ^ 2 = V := by
              rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]; simp [g1, V]
            have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
              (hin ▸ real_inner_le_norm (ContinuousMap.toLp 2 μ ℝ gu) (ContinuousMap.toLp 2 μ ℝ g1))
              2
            rwa [mul_pow, hgu_sq, hg1_sq, mul_comm] at hsq
          have hsq1 : (∫ x, (u x - u_bar) * ρ_μ x ∂μ) ^ 2 ≤
              M₀ ^ 2 * (∫ x, |u x - u_bar| ∂μ) ^ 2 := by
            rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          exact hsq1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg M₀)).trans_eq
            (mul_assoc _ _ _).symm)
        have hpoinc_u :
            ∫ x, (u x - u_bar) ^ 2 ∂μ ≤ C_P * dirichletForm (ofSmooth u) (ofSmooth u) := by
          have hu2 : Integrable (fun x ↦ u x ^ 2) μ :=
            ((map_continuous u).pow 2).integrable_of_compactSpace
          have hsplit := TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
            (μ := μ) (s := univ) (f := u) (measure_ne_top μ univ)
            hu_int.integrableOn (c := 0) (by simpa using hu2)
          simp only [Measure.restrict_univ, sub_zero, Real.norm_eq_abs, sq_abs] at hsplit
          rw [show (⨍ y, u y ∂μ) = u_bar by rw [average_eq, smul_eq_mul]; dsimp [u_bar, V]; ring]
            at hsplit
          have hnorm_u := hCP (ofSmooth u)
          rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth,
            integral_congr_ae (toLp_ofSmooth_ae_eq u)] at hnorm_u
          simp only [← sq] at hnorm_u
          linarith [show V * u_bar ^ 2 = V⁻¹ * (∫ x, u x ∂μ) ^ 2 by
            dsimp only [u_bar]; field_simp [hV_pos.ne']]
        rw [(hI_clm _).trans (integral_congr_ae (toLp_ofSmooth_ae_eq u)),
          (hJ _).trans (integral_congr_ae ((toLp_ofSmooth_ae_eq u).mono fun x hx ↦
            congrArg (· * ρ_μ x) hx)),
          show (∫ x, u x ∂μ) ^ 2 = (V ^ 2 / I_ρ ^ 2) * (u_bar * I_ρ) ^ 2 by
            dsimp only [u_bar]; field_simp [hV_pos.ne', hI_ρ_pos.ne']]
        have hcomb : (u_bar * I_ρ) ^ 2 ≤ 2 * (∫ x, u x * ρ_μ x ∂μ) ^ 2 +
            2 * M₀ ^ 2 * V * C_P * dirichletForm (ofSmooth u) (ofSmooth u) := by
          have h_elem : (u_bar * I_ρ) ^ 2 ≤
              2 * (∫ x, u x * ρ_μ x ∂μ) ^ 2 + 2 * (∫ x, (u x - u_bar) * ρ_μ x ∂μ) ^ 2 := by
            rw [show u_bar * I_ρ = ∫ x, u x * ρ_μ x ∂μ - ∫ x, (u x - u_bar) * ρ_μ x ∂μ by linarith]
            nlinarith [sq_nonneg (∫ x, u x * ρ_μ x ∂μ + ∫ x, (u x - u_bar) * ρ_μ x ∂μ)]
          nlinarith [h_elem, hcs_u, mul_le_mul_of_nonneg_left hpoinc_u
            (by positivity : 0 ≤ 2 * M₀ ^ 2 * V)]
        linarith [mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ V ^ 2 / I_ρ ^ 2),
          show (V ^ 2 / I_ρ ^ 2) * (2 * (∫ x, u x * ρ_μ x ∂μ) ^ 2 +
              2 * M₀ ^ 2 * V * C_P * dirichletForm (ofSmooth u) (ofSmooth u)) =
            (2 * V ^ 2 / I_ρ ^ 2) * (∫ x, u x * ρ_μ x ∂μ) ^ 2 +
              (2 * M₀ ^ 2 * V ^ 3 / I_ρ ^ 2) * C_P * dirichletForm (ofSmooth u) (ofSmooth u) by
            ring]
      let K_D : ℝ := (1 + C_P + (2 * M₀ ^ 2 * V ^ 2 / I_ρ ^ 2) * C_P) / m₀
      let K_J : ℝ := 2 * V / I_ρ ^ 2
      let K_max : ℝ := max K_D K_J + 1
      have hK_pos : 0 < K_max := by
        linarith [le_trans (by positivity : 0 ≤ K_J) (le_max_right K_D K_J)]
      refine ⟨K_max⁻¹, inv_pos.mpr hK_pos, fun w ↦ ?_⟩
      have hD_nn := dirichletForm_self_nonneg w
      have hw_wD := mul_dirichletForm_le_weightedDirichletForm hρ_meas
        (Filter.Eventually.of_forall fun x ↦ (hρ_bounds x).1)
        (Filter.Eventually.of_forall fun x ↦ (hρ_bounds x).2) w
      have hD_le : dirichletForm w w ≤ m₀⁻¹ * weightedDirichletForm ρ_μ w w :=
        (le_inv_mul_iff₀ hm₀).mpr (by linarith)
      have hV_inv_mean : V⁻¹ * (∫ x, toLp w x ∂μ) ^ 2 ≤
          K_J * (J w) ^ 2 + (2 * M₀ ^ 2 * V ^ 2 / I_ρ ^ 2) * C_P * dirichletForm w w := by
        linarith [mul_le_mul_of_nonneg_left (hmean_bound w) (inv_nonneg.mpr hV_pos.le),
          show V⁻¹ * ((2 * V ^ 2 / I_ρ ^ 2) * (J w) ^ 2 +
              (2 * M₀ ^ 2 * V ^ 3 / I_ρ ^ 2) * C_P * dirichletForm w w) =
            K_J * (J w) ^ 2 + (2 * M₀ ^ 2 * V ^ 2 / I_ρ ^ 2) * C_P * dirichletForm w w by
            dsimp only [K_J]; field_simp [hV_pos.ne', hI_ρ_pos.ne']]
      have htot_D : ‖w‖ ^ 2 ≤ K_D * weightedDirichletForm ρ_μ w w + K_J * (J w) ^ 2 := by
        have h1 : ‖w‖ ^ 2 ≤
            (1 + C_P + (2 * M₀ ^ 2 * V ^ 2 / I_ρ ^ 2) * C_P) * dirichletForm w w +
              K_J * (J w) ^ 2 := by linarith [norm_sq_eq_dirichletForm_add w, hCP w, hV_inv_mean]
        linarith [mul_le_mul_of_nonneg_left hD_le
          (by positivity : 0 ≤ 1 + C_P + (2 * M₀ ^ 2 * V ^ 2 / I_ρ ^ 2) * C_P),
          show (1 + C_P + (2 * M₀ ^ 2 * V ^ 2 / I_ρ ^ 2) * C_P) *
              (m₀⁻¹ * weightedDirichletForm ρ_μ w w) =
            K_D * weightedDirichletForm ρ_μ w w by dsimp only [K_D]; ring]
      have hwD_nn : 0 ≤ weightedDirichletForm ρ_μ w w := by
        linarith [mul_nonneg hm₀.le hD_nn, hw_wD]
      have hKD_le : K_D ≤ K_max := (le_max_left K_D K_J).trans (by dsimp [K_max]; linarith)
      have hKJ_le : K_J ≤ K_max := (le_max_right K_D K_J).trans (by dsimp [K_max]; linarith)
      rw [mul_assoc, ← sq, inv_mul_le_iff₀ hK_pos, hB_apply, ← sq]
      nlinarith [htot_D, mul_le_mul_of_nonneg_right hKD_le hwD_nn,
        mul_le_mul_of_nonneg_right hKJ_le (sq_nonneg (J w))]
    have hhρ_lp2 : MemLp (fun x ↦ h x * ρ_μ x) 2 μ := by
      refine MemLp.of_le (hh_lp.const_mul M₀) (hh_lp.aestronglyMeasurable.mul hρ_meas) ?_
      filter_upwards [hρ_abs] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos hM₀, mul_comm M₀]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    set gLp : Lp ℝ 2 μ := hhρ_lp2.toLp (fun x ↦ h x * ρ_μ x)
    set ℓ : StrongDual ℝ (SobolevH1 I M) := -((innerSL ℝ gLp).comp toLp)
    have hℓ (η : SobolevH1 I M) : ℓ η = -∫ x, toLp η x * h x * ρ_μ x ∂μ := by
      simp only [ℓ, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def,
        neg_inj]
      refine integral_congr_ae (hhρ_lp2.coeFn_toLp.mono fun x hx ↦ ?_)
      simp only [gLp, hx, RCLike.inner_apply, conj_trivial]; ring
    obtain ⟨z, hz, huniq⟩ := hB_coercive.existsUnique_forall_eq ℓ
    have hJ1_pos : 0 < J (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) := by
      rw [hJ, integral_congr_ae ((toLp_ofSmooth_ae_eq 1).mono fun x hx ↦ congrArg (· * ρ_μ x) hx)]
      simp only [ContMDiffMap.coe_one, Pi.one_apply, one_mul]
      refine (mul_pos hm₀ hV_tot).trans_le ?_
      rw [show m₀ * μ.real univ = ∫ _ : M, m₀ ∂μ by simp [mul_comm]]
      exact integral_mono_ae (integrable_const m₀) (hρ_lp2.integrable one_le_two)
        (Filter.Eventually.of_forall fun x ↦ (hρ_bounds x).1)
    have hz0 : J z = 0 := by
      have htest := hz (ofSmooth 1)
      have h1_int : ∫ x, toLp (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) x * h x * ρ_μ x ∂μ =
          ∫ x, h x * ρ_μ x ∂μ :=
        integral_congr_ae ((toLp_ofSmooth_ae_eq 1).mono fun x hx ↦ by
          dsimp only; rw [hx, ContMDiffMap.coe_one, Pi.one_apply, one_mul])
      rw [hB_apply, weightedDirichletForm_ofSmooth_one, zero_add, hℓ, h1_int, hh_zero, neg_zero]
        at htest
      exact (mul_eq_zero.mp htest).resolve_right hJ1_pos.ne'
    refine ⟨z, ⟨by rwa [← hJ], fun η ↦ ?_⟩, fun z' ⟨hz'0, hz'⟩ ↦ huniq z' fun η ↦ ?_⟩
    · have hη := hz η; rw [hB_apply, hz0, zero_mul, add_zero, hℓ] at hη; linarith
    · rw [hB_apply, hJ z', hz'0, zero_mul, add_zero, hℓ]; linarith [hz' η]
  · have : IsEmpty M := not_nonempty_iff.mp hne
    have hμ0 : riemannianVolume I M = 0 := Measure.eq_zero_of_isEmpty _
    refine ⟨0, ⟨by simp [hμ0], fun η ↦ by
        have hη0 : η = 0 := denseRange_ofSmooth.eq_zero_of_inner_left ℝ fun u ↦ by
          have hu0 : u = 0 := by ext x; exact False.elim (IsEmpty.false x)
          rw [hu0, map_zero, inner_zero_right]
        simp [hη0, hμ0]⟩, fun z' _ ↦ ?_⟩
    refine denseRange_ofSmooth.eq_zero_of_inner_left ℝ fun u ↦ ?_
    have hu0 : u = 0 := by ext x; exact False.elim (IsEmpty.false x)
    rw [hu0, map_zero, inner_zero_right]

end WeightedSobolevH1

end PaperLib.Geometry.Riemannian

end
