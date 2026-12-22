module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Generalized $\ell$-Smooth and $(L_0, L_1)$-Smooth Convex Functions

Coordinate-free theory of generalized $\ell$-smooth and affine $(L_0, L_1)$-smooth convex
functions on real Hilbert spaces `E` (Zhang–He–Sra–Jadbabaie; Li–Qian–Tian–Rakhlin–Jadbabaie;
Gorbunov et al.; Rudomanov–Fomin–Gasnikov–Stonyakin):

- Core definitions `Optimization.IsGenSmooth` and `Optimization.IsL0L1Smooth` over `gradient`,
  `ConvexOn ℝ Set.univ`, `Differentiable ℝ`, and `segment ℝ`, with continuity of `gradient` for
  convex differentiable functions, segment-supremum non-degeneracy, monotonicity, invariance under
  linear isometries, translations, and constants, and the Lipschitz-gradient specialization.
- Line-restriction characterization (finite-dimensional local absolute continuity and a.e.
  derivative bound) and Hessian characterizations for twice differentiable and `C²` functions on
  arbitrary real Hilbert spaces.
- Grönwall consequences for $(L_0, L_1)$-smooth functions: local smoothness growth, gradient
  increments, Bregman divergence bounds, and the local quadratic descent inequality.
- The safe local-smoothness gradient step `Optimization.safeStep` with function-value and
  squared-distance decrease.
- Radial growth bounds around a global minimizer and the tight exponential witness
  `Optimization.radialExpFun`.
- The conjugate potential `Optimization.l0l1Phi`, its derivatives and convexity, and the anchored
  minimizer inequality, together with `[Nontrivial E]` positive and negative witnesses.

## Main declarations

- **Core definitions & invariances**: `Optimization.IsGenSmooth`, `Optimization.isGenSmooth_def`,
  `Optimization.isGenSmooth_iff`, `Optimization.IsL0L1Smooth`, `Optimization.isL0L1Smooth_def`,
  `Optimization.isL0L1Smooth_iff`, `Optimization.continuous_gradient_of_convexOn`,
  `Optimization.nonempty_norm_gradient_segment`, `Optimization.bddAbove_norm_gradient_segment`,
  `Optimization.sSup_norm_gradient_segment_nonneg`, `Optimization.IsGenSmooth.convexOn`,
  `Optimization.IsGenSmooth.differentiable`, `Optimization.IsGenSmooth.norm_gradient_sub_le`,
  `Optimization.IsGenSmooth.continuous_gradient`, `Optimization.IsGenSmooth.continuous`,
  `Optimization.IsGenSmooth.mono`, `Optimization.IsGenSmooth.comp_linearIsometryEquiv`,
  `Optimization.IsGenSmooth.comp_add_right`, `Optimization.IsGenSmooth.add_const`,
  `Optimization.IsL0L1Smooth.convexOn`, `Optimization.IsL0L1Smooth.differentiable`,
  `Optimization.IsL0L1Smooth.norm_gradient_sub_le`, `Optimization.IsL0L1Smooth.mono`,
  `Optimization.isL0L1Smooth_of_lipschitz_grad`.
- **Line & Hessian characterizations**:
  `Optimization.IsGenSmooth.absolutelyContinuousOnInterval_gradient_line`,
  `Optimization.isGenSmooth_iff_line_deriv`, `Optimization.isGenSmooth_of_hasFDerivAt_gradient`,
  `Optimization.isGenSmooth_iff_hessian_bounds`,
  `Optimization.isGenSmooth_iff_norm_fderiv_gradient_le`.
- **Grönwall consequences & safe step**:
  `Optimization.IsL0L1Smooth.localSmoothness_le_mul_exp`,
  `Optimization.IsL0L1Smooth.norm_gradient_sub_le_exp`,
  `Optimization.IsL0L1Smooth.bregman_nonneg`, `Optimization.IsL0L1Smooth.bregman_le_exp`,
  `Optimization.IsL0L1Smooth.apply_le_local_descent`, `Optimization.safeStep`,
  `Optimization.safeStep_def`, `Optimization.IsL0L1Smooth.apply_safeStep_le`,
  `Optimization.IsL0L1Smooth.norm_safeStep_sub_sq_le`,
  `Optimization.IsL0L1Smooth.norm_safeStep_sub_le`.
- **Minimizer growth, conjugate potential & witnesses**:
  `Optimization.gradient_eq_zero_of_isMinOn`,
  `Optimization.IsL0L1Smooth.norm_gradient_le_of_isMinOn`,
  `Optimization.IsL0L1Smooth.sub_le_of_isMinOn`,
  `Optimization.IsL0L1Smooth.sub_le_of_isMinOn_of_norm_sub_le`, `Optimization.radialExpFun`,
  `Optimization.radialExpFun_def`, `Optimization.radialExpFun_zero`,
  `Optimization.radialExpFun_nonneg`, `Optimization.isMinOn_radialExpFun_zero`,
  `Optimization.hasGradientAt_radialExpFun`, `Optimization.gradient_radialExpFun`,
  `Optimization.norm_gradient_radialExpFun`, `Optimization.isL0L1Smooth_radialExpFun`,
  `Optimization.radialExpFun_tightness`, `Optimization.l0l1Phi`, `Optimization.l0l1Phi_def`,
  `Optimization.l0l1Phi_zero`, `Optimization.l0l1Phi_nonneg`, `Optimization.hasDerivAt_l0l1Phi`,
  `Optimization.hasDerivAt_l0l1Phi_deriv`, `Optimization.monotoneOn_l0l1Phi_deriv`,
  `Optimization.convexOn_l0l1Phi`, `Optimization.IsL0L1Smooth.add_inner_add_l0l1Phi_le_of_isMinOn`,
  `Optimization.isL0L1Smooth_half_mul_norm_sq`,
  `Optimization.exists_radialExpFun_tightness_witness`,
  `Optimization.not_isL0L1Smooth_exp_norm_sq`.

## References

* Mikhail Rudomanov, Ivan Fomin, Alexander V. Gasnikov, Fedor S. Stonyakin, *Descending Everest,
  Part I: Oracle Complexity of Convex Optimization under $(L_0,L_1)$-Smoothness*,
  arXiv:2610.21461 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Gradient RealInnerProductSpace Topology

namespace Optimization

/-! ### Auxiliary scalar exponential inequalities -/

private theorem exp_sub_one_sub_le_half_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x / 2 := by
  let u : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp t / 2 - (Real.exp t - 1 - t)
  let u' : ℝ → ℝ := fun t ↦ (t ^ 2 / 2 + t - 1) * Real.exp t + 1
  have hu' : ∀ t, HasDerivAt u (u' t) t := fun t ↦ by
    have h1 := (((hasDerivAt_pow 2 t).fun_mul (Real.hasDerivAt_exp t)).div_const 2)
    have h2 := ((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id t)
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [u']; ring
  have hu'' : ∀ t, HasDerivAt u' ((t ^ 2 / 2 + 2 * t) * Real.exp t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + s - 1) (t + 1) t :=
      (hp.fun_add (hasDerivAt_id t)).sub_const 1
    convert (h1.fun_mul (Real.hasDerivAt_exp t)).add_const 1 using 1; ring
  have hmono' : MonotoneOn u' (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hu'' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hu'' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hu'' t).deriv]
        have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le; positivity
  have hmono : MonotoneOn u (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hu' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hu' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hu' t).deriv]
        have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
        have h0 : u' 0 = 0 := by simp [u']
        rw [← h0]
        exact hmono' (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht0 ht0
  have hle : u 0 ≤ u x := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  dsimp only [u] at hle
  norm_num at hle
  linarith

private theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.exp_neg x ▸ Real.add_one_le_exp (-x))
    (Real.exp_pos x).le
  rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h
  linarith

private theorem exp_sub_one_sub_nonneg {x : ℝ} : 0 ≤ Real.exp x - 1 - x := by
  linarith [Real.add_one_le_exp x]

private theorem exp_sub_one_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
  have hg : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp s - 1 - s) (Real.exp t - 1) t := fun t ↦ by
    simpa using ((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id t)
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [(hg t).deriv]
      linarith [Real.one_le_exp (interior_Ici (a := (0 : ℝ)) ▸ ht).le]) ha (ha.trans hab) hab

/-! ### Core definitions, regularity, and invariances -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Generalized $\ell$-smoothness.** A function `f : E → ℝ` on a real Hilbert space is
`ℓ`-smooth if it is convex on `Set.univ`, everywhere Fréchet differentiable, and satisfies
`‖∇ f x - ∇ f y‖ ≤ ℓ (sup_{u ∈ [x, y]} ‖∇ f u‖) * ‖x - y‖` for all `x, y ∈ E`. -/
def IsGenSmooth (ℓ : ℝ → ℝ) (f : E → ℝ) : Prop :=
  ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧
    ∀ x y : E,
      ‖gradient f x - gradient f y‖ ≤
        ℓ (sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y)) * ‖x - y‖

/-- Definitional unfolding of `IsGenSmooth`. -/
theorem isGenSmooth_def (ℓ : ℝ → ℝ) (f : E → ℝ) :
    IsGenSmooth ℓ f =
      (ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧
        ∀ x y : E,
          ‖gradient f x - gradient f y‖ ≤
            ℓ (sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y)) * ‖x - y‖) := rfl

@[simp, grind =]
theorem isGenSmooth_iff (ℓ : ℝ → ℝ) (f : E → ℝ) :
    IsGenSmooth ℓ f ↔
      ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧
        ∀ x y : E,
          ‖gradient f x - gradient f y‖ ≤
            ℓ (sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y)) * ‖x - y‖ := Iff.rfl

/-- **Affine $(L_0, L_1)$-smoothness.** Specialization of `IsGenSmooth` to the affine modulus
`s ↦ L₀ + L₁ * s`. -/
def IsL0L1Smooth (L₀ L₁ : ℝ) (f : E → ℝ) : Prop :=
  IsGenSmooth (fun s ↦ L₀ + L₁ * s) f

/-- Definitional unfolding of `IsL0L1Smooth`. -/
theorem isL0L1Smooth_def (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsL0L1Smooth L₀ L₁ f = IsGenSmooth (fun s ↦ L₀ + L₁ * s) f := rfl

@[simp, grind =]
theorem isL0L1Smooth_iff (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsL0L1Smooth L₀ L₁ f ↔ IsGenSmooth (fun s ↦ L₀ + L₁ * s) f := Iff.rfl

/-- The gradient of an everywhere differentiable convex function on a real Hilbert space is
continuous. -/
theorem continuous_gradient_of_convexOn {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) : Continuous (gradient f) := by
  have hepi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv
  have hmem : ∀ z : E,
      gradient f z ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (f w : EReal)) z := fun z ↦ by
    have hgrad := TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun w ↦ EReal.coe_ne_bot (f w)) (EReal.coe_ne_top (f z))
      (by simpa only [EReal.toReal_coe] using hdiff z)
    simpa only [EReal.toReal_coe] using hgrad
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  have htend := TauCeti.tendsto_snd_subdifferentialNhds
    (f := fun w ↦ (f w : EReal)) (x := x) (y := gradient f x)
    (Eventually.of_forall fun w ↦ EReal.coe_ne_top (f w))
    (by simpa only [EReal.toReal_coe] using (hdiff x).hasGradientAt)
  filter_upwards [TauCeti.mem_subdifferentialNhds_iff.mp (htend hs)] with y hy
  exact hy (gradient f y) (hmem y)

/-- The image of a line segment under `u ↦ ‖gradient f u‖` is nonempty. -/
theorem nonempty_norm_gradient_segment (f : E → ℝ) (x y : E) :
    ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y).Nonempty :=
  ⟨‖gradient f x‖, x, left_mem_segment ℝ x y, rfl⟩

/-- For a convex differentiable function on a real Hilbert space, `u ↦ ‖gradient f u‖` is bounded
above on every line segment `[x, y]`. -/
theorem bddAbove_norm_gradient_segment {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (x y : E) :
    BddAbove ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y) := by
  have hcomp : IsCompact (segment ℝ x y) :=
    segment_eq_image_lineMap ℝ x y ▸ isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  exact (hcomp.image (continuous_gradient_of_convexOn hconv hdiff).norm).bddAbove

/-- The supremum of `‖gradient f u‖` over a line segment is nonnegative for convex differentiable
`f`. -/
theorem sSup_norm_gradient_segment_nonneg {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (x y : E) :
    0 ≤ sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y) :=
  (norm_nonneg (gradient f x)).trans
    (le_csSup (bddAbove_norm_gradient_segment hconv hdiff x y) ⟨x, left_mem_segment ℝ x y, rfl⟩)

private theorem tendsto_sSup_norm_gradient_segment {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (x v : E) (t : ℝ) :
    Tendsto
      (fun h : ℝ ↦ sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ (x + (t + h) • v) (x + t • v)))
      (𝓝[>] 0) (𝓝 ‖gradient f (x + t • v)‖) := by
  have hcont := (continuous_gradient_of_convexOn hconv hdiff).norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.1 (hcont.continuousAt (x := x + t • v)) (ε / 2) (half_pos hε)
  have htend : Tendsto (fun h : ℝ ↦ h * ‖v‖) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, htend.eventually (gt_mem_nhds hδ)] with h hh0 hhδ
  have hhpos : 0 < h := hh0
  set z := x + t • v
  set w := x + (t + h) • v
  have hlo : ‖gradient f z‖ ≤ sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ w z) :=
    le_csSup (bddAbove_norm_gradient_segment hconv hdiff w z) ⟨z, right_mem_segment ℝ w z, rfl⟩
  have hhi : sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ w z) ≤ ‖gradient f z‖ + ε / 2 := by
    refine csSup_le (nonempty_norm_gradient_segment f w z) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [segment_eq_image'] at hu
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hu
    have hdist : dist (w + s • (z - w)) z < δ := by
      rw [dist_eq_norm, show w + s • (z - w) - z = ((1 - s) * h) • v by simp only [w, z]; module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hs1) hhpos.le)]
      have h1s : (1 - s) * h ≤ h := mul_le_of_le_one_left hhpos.le (by linarith)
      calc (1 - s) * h * ‖v‖ ≤ h * ‖v‖ := mul_le_mul_of_nonneg_right h1s (norm_nonneg v)
        _ < δ := hhδ
    linarith [(abs_lt.1 (Real.dist_eq _ _ ▸ hball hdist)).2]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlo)]
  linarith

namespace IsGenSmooth

/-- A generalized `ℓ`-smooth function is convex on `Set.univ`. -/
theorem convexOn {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) : ConvexOn ℝ univ f := h.1

/-- A generalized `ℓ`-smooth function is everywhere Fréchet differentiable. -/
theorem differentiable {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) : Differentiable ℝ f := h.2.1

/-- Segment-supremum gradient Lipschitz bound of `IsGenSmooth`. -/
theorem norm_gradient_sub_le {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤
      ℓ (sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y)) * ‖x - y‖ := h.2.2 x y

/-- The gradient of a generalized `ℓ`-smooth function is continuous. -/
theorem continuous_gradient {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) :
    Continuous (gradient f) :=
  continuous_gradient_of_convexOn h.convexOn h.differentiable

/-- A generalized `ℓ`-smooth function is continuous. -/
theorem continuous {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) : Continuous f :=
  h.differentiable.continuous

/-- Monotonicity of `IsGenSmooth` in the modulus `ℓ` on `[0, ∞)`. -/
theorem mono {ℓ ℓ' : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) (hℓ : ∀ s ≥ 0, ℓ s ≤ ℓ' s) :
    IsGenSmooth ℓ' f :=
  ⟨h.convexOn, h.differentiable, fun x y ↦ (h.norm_gradient_sub_le x y).trans <|
    mul_le_mul_of_nonneg_right
      (hℓ _ (sSup_norm_gradient_segment_nonneg h.convexOn h.differentiable x y)) (norm_nonneg _)⟩

/-- Orthogonal / linear-isometry invariance of `IsGenSmooth`. -/
theorem comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) (e : F ≃ₗᵢ[ℝ] E) :
    IsGenSmooth ℓ (f ∘ e) := by
  refine ⟨h.convexOn.comp_linearMap e.toLinearMap,
    h.differentiable.comp e.toContinuousLinearEquiv.differentiable, fun x y ↦ ?_⟩
  have hgrad : ∀ u : F, gradient (f ∘ e) u = e.symm (gradient f (e u)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right e f
  have himg : (fun u ↦ ‖gradient (f ∘ e) u‖) '' segment ℝ x y =
      (fun u ↦ ‖gradient f u‖) '' segment ℝ (e x) (e y) := by
    ext r
    simp only [mem_image, segment_eq_image']
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨e x + t • (e y - e x), ⟨t, ht, rfl⟩, by
        rw [hgrad, LinearIsometryEquiv.norm_map, map_add, map_smul, map_sub]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨x + t • (y - x), ⟨t, ht, rfl⟩, by
        rw [hgrad, LinearIsometryEquiv.norm_map, map_add, map_smul, map_sub]⟩
  rw [hgrad x, hgrad y, ← map_sub, LinearIsometryEquiv.norm_map, himg, ← e.norm_map (x - y),
    map_sub]
  exact h.norm_gradient_sub_le (e x) (e y)

/-- Translation invariance of `IsGenSmooth`. -/
theorem comp_add_right {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) (a : E) :
    IsGenSmooth ℓ (fun x ↦ f (x + a)) := by
  have hconv : ConvexOn ℝ univ (fun x ↦ f (x + a)) :=
    ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ by
      have hadd : s • x + t • y + a = s • (x + a) + t • (y + a) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul]
      simpa only [hadd] using h.convexOn.2 (mem_univ (x + a)) (mem_univ (y + a)) hs ht hst⟩
  have hgrad : ∀ u : E, gradient (fun x ↦ f (x + a)) u = gradient f (u + a) := fun u ↦ by
    have hfd := ((h.differentiable (u + a)).hasGradientAt.hasFDerivAt).comp u
      ((hasFDerivAt_id u).add_const a)
    exact (hasGradientAt_iff_hasFDerivAt.2 (by simpa [Function.comp_def] using hfd)).gradient
  refine ⟨hconv, h.differentiable.comp (differentiable_id.add_const a), fun x y ↦ ?_⟩
  have himg : (fun u ↦ ‖gradient (fun z ↦ f (z + a)) u‖) '' segment ℝ x y =
      (fun u ↦ ‖gradient f u‖) '' segment ℝ (x + a) (y + a) := by
    ext r
    simp only [mem_image, segment_eq_image']
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨(x + a) + t • ((y + a) - (x + a)), ⟨t, ht, rfl⟩, by
        rw [hgrad, show x + t • (y - x) + a = (x + a) + t • ((y + a) - (x + a)) by abel_nf]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨x + t • (y - x), ⟨t, ht, rfl⟩, by
        rw [hgrad, show x + t • (y - x) + a = (x + a) + t • ((y + a) - (x + a)) by abel_nf]⟩
  rw [hgrad x, hgrad y, himg, show x - y = (x + a) - (y + a) by abel]
  exact h.norm_gradient_sub_le (x + a) (y + a)

/-- Constant-addition invariance of `IsGenSmooth`. -/
theorem add_const {ℓ : ℝ → ℝ} {f : E → ℝ} (h : IsGenSmooth ℓ f) (c : ℝ) :
    IsGenSmooth ℓ (fun x ↦ f x + c) := by
  have hgrad : ∀ u : E, gradient (fun x ↦ f x + c) u = gradient f u := fun u ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((h.differentiable u).hasGradientAt.hasFDerivAt.add_const c)).gradient
  refine ⟨h.convexOn.add (convexOn_const c convex_univ), h.differentiable.add_const c, fun x y ↦ ?_⟩
  simpa only [hgrad] using h.norm_gradient_sub_le x y

end IsGenSmooth

namespace IsL0L1Smooth

/-- An `(L₀, L₁)`-smooth function is convex on `Set.univ`. -/
theorem convexOn {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsL0L1Smooth L₀ L₁ f) : ConvexOn ℝ univ f := h.1

/-- An `(L₀, L₁)`-smooth function is everywhere differentiable. -/
theorem differentiable {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsL0L1Smooth L₀ L₁ f) :
    Differentiable ℝ f := h.2.1

/-- Segment-supremum gradient Lipschitz bound for `IsL0L1Smooth`. -/
theorem norm_gradient_sub_le {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsL0L1Smooth L₀ L₁ f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤
      (L₀ + L₁ * sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y)) * ‖x - y‖ := h.2.2 x y

/-- Monotonicity of `IsL0L1Smooth` in the parameters `L₀ ≤ L₀'` and `L₁ ≤ L₁'`. -/
theorem mono {L₀ L₁ L₀' L₁' : ℝ} {f : E → ℝ} (h : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') : IsL0L1Smooth L₀' L₁' f :=
  IsGenSmooth.mono h fun s hs ↦ by nlinarith

end IsL0L1Smooth

/-- A convex differentiable function with globally `L₀`-Lipschitz gradient is `(L₀, L₁)`-smooth
for every `L₁ ≥ 0`. -/
theorem isL0L1Smooth_of_lipschitz_grad {L₀ L₁ : ℝ} {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L₀ * ‖x - y‖)
    (hL₁ : 0 ≤ L₁) : IsL0L1Smooth L₀ L₁ f := by
  refine ⟨hconv, hdiff, fun x y ↦ (hlip x y).trans ?_⟩
  have hs := sSup_norm_gradient_segment_nonneg hconv hdiff x y
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

end CoreDefinitions

/-! ### Line and Hessian characterizations -/

section Characterizations

section LineCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a generalized `ℓ`-smooth function with `ℓ` nondecreasing and nonnegative on `[0, ∞)`,
the restriction of `gradient f` to any affine line `t ↦ x + t • v` is absolutely continuous on
every compact interval `uIcc a b`. -/
theorem IsGenSmooth.absolutelyContinuousOnInterval_gradient_line {ℓ : ℝ → ℝ} {f : E → ℝ}
    (h : IsGenSmooth ℓ f) (hℓ_mono : MonotoneOn ℓ (Ici 0)) (hℓ_nonneg : ∀ s ≥ 0, 0 ≤ ℓ s)
    (x v : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ gradient f (x + t • v)) a b := by
  let γ : ℝ → E := fun t ↦ x + t • v
  have hseg_sub : ∀ s ∈ uIcc a b, γ s ∈ segment ℝ (γ a) (γ b) := fun s hs ↦ by
    rcases eq_or_ne a b with rfl | hab
    · simp [show s = a by simpa using hs]
    · have hmem : s ∈ segment ℝ a b := segment_eq_uIcc a b ▸ hs
      rw [segment_eq_image'] at hmem ⊢
      obtain ⟨θ, hθ, rfl⟩ := hmem
      exact ⟨θ, hθ, by simp only [γ]; module⟩
  set M := sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ (γ a) (γ b))
  have hM0 : 0 ≤ M := sSup_norm_gradient_segment_nonneg h.convexOn h.differentiable (γ a) (γ b)
  have hK0 : 0 ≤ ℓ M * ‖v‖ := mul_nonneg (hℓ_nonneg M hM0) (norm_nonneg v)
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal (ℓ M * ‖v‖)) <|
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, Real.dist_eq]
  have hsSup_le : sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ (γ s) (γ t)) ≤ M :=
    csSup_le_csSup (bddAbove_norm_gradient_segment h.convexOn h.differentiable (γ a) (γ b))
      (nonempty_norm_gradient_segment f (γ s) (γ t))
      (image_mono ((convex_segment (γ a) (γ b)).segment_subset (hseg_sub s hs) (hseg_sub t ht)))
  have hℓle := hℓ_mono (sSup_norm_gradient_segment_nonneg h.convexOn h.differentiable (γ s) (γ t))
    hM0 hsSup_le
  have hdiff_eq : ‖γ s - γ t‖ = |s - t| * ‖v‖ := by
    rw [show γ s - γ t = (s - t) • v by simp only [γ]; module, norm_smul, Real.norm_eq_abs]
  calc ‖gradient f (γ s) - gradient f (γ t)‖
      ≤ ℓ (sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ (γ s) (γ t))) * ‖γ s - γ t‖ :=
        h.norm_gradient_sub_le (γ s) (γ t)
    _ ≤ ℓ M * (|s - t| * ‖v‖) := by
        rw [hdiff_eq]; exact mul_le_mul_of_nonneg_right hℓle (by positivity)
    _ = ℓ M * ‖v‖ * |s - t| := by ring

/-- Pointwise right-slope derivative bound along a line for `IsGenSmooth`. -/
private theorem norm_deriv_line_le_of_isGenSmooth {ℓ : ℝ → ℝ} {f : E → ℝ} (hf : IsGenSmooth ℓ f)
    (hℓ_cont : ContinuousOn ℓ (Ici 0)) (x v : E) {t : ℝ} {d : E}
    (hd : HasDerivAt (fun s : ℝ ↦ gradient f (x + s • v)) d t) :
    ‖d‖ ≤ ℓ ‖gradient f (x + t • v)‖ * ‖v‖ := by
  have hlhs : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (gradient f (x + (t + h) • v) - gradient f (x + t • v))‖)
      (𝓝[>] 0) (𝓝 ‖d‖) :=
    (continuous_norm.tendsto d).comp hd.tendsto_slope_zero_right
  have htendS := tendsto_sSup_norm_gradient_segment hf.convexOn hf.differentiable x v t
  have hmem0 : ∀ᶠ h : ℝ in 𝓝[>] 0,
      sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ (x + (t + h) • v) (x + t • v)) ∈ Ici 0 :=
    Eventually.of_forall fun h ↦
      sSup_norm_gradient_segment_nonneg hf.convexOn hf.differentiable _ _
  have hrhs := ((hℓ_cont ‖gradient f (x + t • v)‖ (norm_nonneg _)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htendS hmem0)).mul_const ‖v‖
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hsub := hf.norm_gradient_sub_le (x + (t + h) • v) (x + t • v)
  rw [show x + (t + h) • v - (x + t • v) = h • v by module, norm_smul, Real.norm_eq_abs,
    abs_of_pos hh] at hsub
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)]
  calc h⁻¹ * ‖gradient f (x + (t + h) • v) - gradient f (x + t • v)‖
      ≤ h⁻¹ * (ℓ (sSup ((fun u ↦ ‖gradient f u‖) ''
          segment ℝ (x + (t + h) • v) (x + t • v))) * (h * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hh.le)
    _ = ℓ (sSup ((fun u ↦ ‖gradient f u‖) ''
          segment ℝ (x + (t + h) • v) (x + t • v))) * ‖v‖ := by field_simp [hh.ne']

end LineCharacterization

section FiniteDimLineCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Characterization of generalized $\ell$-smoothness along lines.** In finite dimension, for a
convex differentiable `f : E → ℝ` and a continuous nondecreasing nonnegative modulus `ℓ` on
`[0, ∞)`, `IsGenSmooth ℓ f` holds if and only if along every affine line `g(t) = ∇ f (x + t • v)`
is locally absolutely continuous (satisfying the fundamental theorem of calculus on every `[a, b]`)
and obeys `‖g'(t)‖ ≤ ℓ ‖g(t)‖ * ‖v‖` almost everywhere. -/
theorem isGenSmooth_iff_line_deriv {ℓ : ℝ → ℝ} {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hℓ_cont : ContinuousOn ℓ (Ici 0))
    (hℓ_mono : MonotoneOn ℓ (Ici 0)) (hℓ_nonneg : ∀ s ≥ 0, 0 ≤ ℓ s) :
    IsGenSmooth ℓ f ↔
      ∀ x v : E,
        let g : ℝ → E := fun t ↦ gradient f (x + t • v)
        (∀ a b : ℝ, a ≤ b →
          IntervalIntegrable (deriv g) volume a b ∧ g b - g a = ∫ t in a..b, deriv g t) ∧
        (∀ᵐ t : ℝ, ‖deriv g t‖ ≤ ℓ ‖g t‖ * ‖v‖) := by
  constructor
  · intro hf x v
    dsimp only
    let g : ℝ → E := fun t ↦ gradient f (x + t • v)
    have hac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b :=
      hf.absolutelyContinuousOnInterval_gradient_line hℓ_mono hℓ_nonneg x v
    refine ⟨fun a b _ ↦ ⟨(hac a b).intervalIntegrable_deriv_of_finiteDimensional,
      (hac a b).integral_deriv_eq_sub_of_finiteDimensional.symm⟩, ?_⟩
    have hae_diff : ∀ᵐ t : ℝ, DifferentiableAt ℝ g t := by
      filter_upwards [ae_all_iff.2 fun n : ℕ ↦
        (hac (-(n : ℝ)) (n : ℝ)).boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact ht n (by rw [uIcc_of_le (by linarith [abs_nonneg t])]; exact abs_le.1 hn)
    filter_upwards [hae_diff] with t hdt
    exact norm_deriv_line_le_of_isGenSmooth hf hℓ_cont x v hdt.hasDerivAt
  · intro hline
    refine ⟨hconv, hdiff, fun x y ↦ ?_⟩
    obtain ⟨hftc, hae⟩ := hline x (y - x)
    dsimp only at hftc hae
    let g : ℝ → E := fun t ↦ gradient f (x + t • (y - x))
    obtain ⟨hint, heq⟩ := hftc 0 1 zero_le_one
    set M := sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y)
    have hM0 : 0 ≤ M := sSup_norm_gradient_segment_nonneg hconv hdiff x y
    have hmono_int : ∫ t in (0 : ℝ)..1, ‖deriv g t‖ ≤ ∫ _ in (0 : ℝ)..1, ℓ M * ‖y - x‖ := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint.norm
        intervalIntegrable_const ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae] with t ht htI
      have hmem : x + t • (y - x) ∈ segment ℝ x y := by
        rw [segment_eq_image']
        exact ⟨t, htI, rfl⟩
      have hgle : ‖g t‖ ≤ M :=
        le_csSup (bddAbove_norm_gradient_segment hconv hdiff x y) ⟨x + t • (y - x), hmem, rfl⟩
      exact ht.trans (mul_le_mul_of_nonneg_right (hℓ_mono (norm_nonneg _) hM0 hgle) (norm_nonneg _))
    rw [norm_sub_rev, show gradient f y - gradient f x = g 1 - g 0 by simp [g], heq,
      norm_sub_rev x y]
    exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (hmono_int.trans (by simp))

end FiniteDimLineCharacterization

section HessianCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Operator-norm bound for a symmetric positive operator bounded above in quadratic form. -/
private theorem opNorm_le_of_isPositive_of_inner_le {H : E →L[ℝ] E}
    (hpos : (H : E →ₗ[ℝ] E).IsPositive) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ v : E, ⟪H v, v⟫ ≤ M * ‖v‖ ^ 2) : ‖H‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound H hM fun u ↦ ?_
  have hcs : ∀ v : E, ⟪H u, v⟫ ^ 2 ≤ ⟪H u, u⟫ * ⟪H v, v⟫ := fun v ↦ by
    have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪H u, u⟫ + 2 * t * ⟪H u, v⟫ + ⟪H v, v⟫ := fun t ↦ by
      have hsym : ⟪H v, u⟫ = ⟪H u, v⟫ := by
        simpa [real_inner_comm] using hpos.1 v u
      have hexp : ⟪H (t • u + v), t • u + v⟫ =
          t ^ 2 * ⟪H u, u⟫ + 2 * t * ⟪H u, v⟫ + ⟪H v, v⟫ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, hsym]; ring
      rw [← hexp]; exact hpos.2 (t • u + v)
    rcases eq_or_lt_of_le (show 0 ≤ ⟪H u, u⟫ from hpos.2 u) with h0 | hposu
    · have huv0 : ⟪H u, v⟫ = 0 := by
        by_contra hne
        have h1 := hq (-(⟪H v, v⟫ + 1) / (2 * ⟪H u, v⟫))
        rw [← h0, mul_zero, zero_add] at h1
        have h2 : 2 * (-(⟪H v, v⟫ + 1) / (2 * ⟪H u, v⟫)) * ⟪H u, v⟫ = -(⟪H v, v⟫ + 1) := by
          field_simp
        linarith
      rw [huv0, ← h0]; simp
    · have h1 := mul_nonneg hposu.le (hq (-(⟪H u, v⟫ / ⟪H u, u⟫)))
      have h2 : ⟪H u, u⟫ * ((-(⟪H u, v⟫ / ⟪H u, u⟫)) ^ 2 * ⟪H u, u⟫ +
          2 * (-(⟪H u, v⟫ / ⟪H u, u⟫)) * ⟪H u, v⟫ + ⟪H v, v⟫) =
          ⟪H u, u⟫ * ⟪H v, v⟫ - ⟪H u, v⟫ ^ 2 := by field_simp; ring
      linarith
  rcases eq_or_ne (H u) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · have h1 := hcs (H u)
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 := mul_le_mul (hle u) (hle (H u)) (hpos.2 (H u)) (by positivity)
    have hsq : ‖H u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
      have hpos2 : 0 < ‖H u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
      exact le_of_mul_le_mul_right (by nlinarith [h1, h2]) hpos2
    nlinarith [norm_nonneg (H u), mul_nonneg hM (norm_nonneg u)]

/-- **Sufficient Hessian condition for generalized $\ell$-smoothness** (requiring only existence of
the Fréchet derivative of `gradient f`, without continuity of the Hessian or finite
dimensionality). -/
theorem isGenSmooth_of_hasFDerivAt_gradient {ℓ : ℝ → ℝ} {f : E → ℝ} {H : E → E →L[ℝ] E}
    (hdiff : Differentiable ℝ f) (hH : ∀ x : E, HasFDerivAt (gradient f) (H x) x)
    (hℓ_mono : MonotoneOn ℓ (Ici 0)) (hℓ_nonneg : ∀ s ≥ 0, 0 ≤ ℓ s)
    (hbound : ∀ x v : E, 0 ≤ ⟪H x v, v⟫ ∧ ⟪H x v, v⟫ ≤ ℓ ‖gradient f x‖ * ‖v‖ ^ 2) :
    IsGenSmooth ℓ f := by
  have hconv : ConvexOn ℝ univ f :=
    TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun x _ ↦ hdiff x) (fun x _ ↦ hH x) (fun x _ v ↦ (hbound x v).1)
  have hnormH : ∀ x : E, ‖H x‖ ≤ ℓ ‖gradient f x‖ := fun x ↦
    opNorm_le_of_isPositive_of_inner_le
      (hconv.isPositive_of_hasFDerivAt_gradient (isOpen_univ.mem_nhds (mem_univ x))
        (Eventually.of_forall hdiff) (hH x))
      (hℓ_nonneg _ (norm_nonneg _)) (fun v ↦ (hbound x v).2)
  refine ⟨hconv, hdiff, fun x y ↦ ?_⟩
  set M := sSup ((fun u ↦ ‖gradient f u‖) '' segment ℝ x y)
  have hbound_seg : ∀ u ∈ segment ℝ x y, ‖H u‖ ≤ ℓ M := fun u hu ↦
    (hnormH u).trans (hℓ_mono (norm_nonneg _)
      (sSup_norm_gradient_segment_nonneg hconv hdiff x y)
      (le_csSup (bddAbove_norm_gradient_segment hconv hdiff x y) ⟨u, hu, rfl⟩))
  simpa only [norm_sub_rev (gradient f x) (gradient f y), norm_sub_rev x y] using
    (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ ↦ (hH u).hasFDerivWithinAt) hbound_seg
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- **Second-order Hessian characterization of generalized $\ell$-smoothness.** For a `C²`
function `f : E → ℝ` on a real Hilbert space and a continuous nondecreasing nonnegative modulus
`ℓ` on `[0, ∞)`, `IsGenSmooth ℓ f` holds if and only if
`0 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫ ≤ ℓ ‖gradient f x‖ * ‖v‖ ^ 2` for all `x, v ∈ E`. -/
theorem isGenSmooth_iff_hessian_bounds {ℓ : ℝ → ℝ} {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hℓ_cont : ContinuousOn ℓ (Ici 0)) (hℓ_mono : MonotoneOn ℓ (Ici 0))
    (hℓ_nonneg : ∀ s ≥ 0, 0 ≤ ℓ s) :
    IsGenSmooth ℓ f ↔
      ∀ x v : E,
        0 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫ ∧
        ⟪fderiv ℝ (gradient f) x v, v⟫ ≤ ℓ ‖gradient f x‖ * ‖v‖ ^ 2 := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdiffG : Differentiable ℝ (gradient f) :=
    (hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  constructor
  · intro hsm x v
    have hpos := hsm.convexOn.isPositive_of_hasFDerivAt_gradient
      (isOpen_univ.mem_nhds (mem_univ x)) (Eventually.of_forall hdiff) (hdiffG x).hasFDerivAt
    refine ⟨hpos.2 v, ?_⟩
    have hline : HasDerivAt (fun h : ℝ ↦ gradient f (x + h • v))
        (fderiv ℝ (gradient f) x v) 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ x + h • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      simpa [Function.comp_def] using (hdiffG x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have hnorm_le : ‖fderiv ℝ (gradient f) x v‖ ≤ ℓ ‖gradient f x‖ * ‖v‖ := by
      simpa only [zero_smul, add_zero] using norm_deriv_line_le_of_isGenSmooth hsm hℓ_cont x v hline
    calc ⟪fderiv ℝ (gradient f) x v, v⟫
        ≤ ‖fderiv ℝ (gradient f) x v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (ℓ ‖gradient f x‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v)
      _ = ℓ ‖gradient f x‖ * ‖v‖ ^ 2 := by ring
  · exact isGenSmooth_of_hasFDerivAt_gradient hdiff (fun x ↦ (hdiffG x).hasFDerivAt)
      hℓ_mono hℓ_nonneg

/-- For a convex `C²` function `f : E → ℝ` on a real Hilbert space, `IsGenSmooth ℓ f` is
equivalent to the operator-norm Hessian bound `‖fderiv ℝ (gradient f) x‖ ≤ ℓ ‖gradient f x‖`. -/
theorem isGenSmooth_iff_norm_fderiv_gradient_le {ℓ : ℝ → ℝ} {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ univ f) (hℓ_cont : ContinuousOn ℓ (Ici 0))
    (hℓ_mono : MonotoneOn ℓ (Ici 0)) (hℓ_nonneg : ∀ s ≥ 0, 0 ≤ ℓ s) :
    IsGenSmooth ℓ f ↔ ∀ x : E, ‖fderiv ℝ (gradient f) x‖ ≤ ℓ ‖gradient f x‖ := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdiffG : Differentiable ℝ (gradient f) :=
    (hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hpos : ∀ x : E, (fderiv ℝ (gradient f) x : E →ₗ[ℝ] E).IsPositive := fun x ↦
    hconv.isPositive_of_hasFDerivAt_gradient (isOpen_univ.mem_nhds (mem_univ x))
      (Eventually.of_forall hdiff) (hdiffG x).hasFDerivAt
  rw [isGenSmooth_iff_hessian_bounds hf hℓ_cont hℓ_mono hℓ_nonneg]
  refine ⟨fun h x ↦ opNorm_le_of_isPositive_of_inner_le (hpos x) (hℓ_nonneg _ (norm_nonneg _))
      (fun v ↦ (h x v).2), fun h x v ↦ ⟨(hpos x).2 v, ?_⟩⟩
  calc ⟪fderiv ℝ (gradient f) x v, v⟫
      ≤ ‖fderiv ℝ (gradient f) x v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ (gradient f) x‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
    _ ≤ (ℓ ‖gradient f x‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h x) (norm_nonneg v))
          (norm_nonneg v)
    _ = ℓ ‖gradient f x‖ * ‖v‖ ^ 2 := by ring

end HessianCharacterization

end Characterizations

/-! ### Grönwall consequences and local quadratic descent -/

section GronwallConsequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Shared right-slope derivative bound for scalar Lipschitz functions of `gradient f` along a
segment under `IsL0L1Smooth`. -/
private theorem deriv_scalar_le_of_isL0L1Smooth {L₀ L₁ c : ℝ} {f : E → ℝ} {κ : ℝ → ℝ}
    (hf : IsL0L1Smooth L₀ L₁ f) (hc : 0 ≤ c) (y z : E) {s : ℝ}
    (hd : DifferentiableAt ℝ κ s)
    (hstep : ∀ h > 0,
      κ (s + h) - κ s ≤ c * ‖gradient f (y + (s + h) • (z - y)) - gradient f (y + s • (z - y))‖) :
    deriv κ s ≤ c * ‖z - y‖ * (L₀ + L₁ * ‖gradient f (y + s • (z - y))‖) := by
  have hlhs : Tendsto (fun h : ℝ ↦ h⁻¹ * (κ (s + h) - κ s)) (𝓝[>] 0) (𝓝 (deriv κ s)) := by
    simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
  have htendS := tendsto_sSup_norm_gradient_segment hf.convexOn hf.differentiable y (z - y) s
  have hrhs := (((htendS.const_mul L₁).const_add L₀).const_mul (c * ‖z - y‖))
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hsub := hf.norm_gradient_sub_le (y + (s + h) • (z - y)) (y + s • (z - y))
  rw [show y + (s + h) • (z - y) - (y + s • (z - y)) = h • (z - y) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hsub
  calc h⁻¹ * (κ (s + h) - κ s)
      ≤ h⁻¹ * (c * ((L₀ + L₁ * sSup ((fun u ↦ ‖gradient f u‖) ''
          segment ℝ (y + (s + h) • (z - y)) (y + s • (z - y)))) * (h * ‖z - y‖))) := by
        gcongr
        exact (hstep h hh).trans (mul_le_mul_of_nonneg_left hsub hc)
    _ = c * ‖z - y‖ * (L₀ + L₁ * sSup ((fun u ↦ ‖gradient f u‖) ''
          segment ℝ (y + (s + h) • (z - y)) (y + s • (z - y)))) := by field_simp [hh.ne']

namespace IsL0L1Smooth

/-- **Grönwall bound on local smoothness.** For an `(L₀, L₁)`-smooth function with `L₀, L₁ > 0`
on a real Hilbert space, `L₀ + L₁ * ‖∇ f z‖ ≤ (L₀ + L₁ * ‖∇ f y‖) * exp (L₁ * ‖z - y‖)`. -/
theorem localSmoothness_le_mul_exp {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (y z : E) :
    L₀ + L₁ * ‖gradient f z‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * Real.exp (L₁ * ‖z - y‖) := by
  let g : ℝ → E := fun t ↦ gradient f (y + t • (z - y))
  let φ : ℝ → ℝ := fun t ↦ L₀ + L₁ * ‖g t‖
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    IsGenSmooth.absolutelyContinuousOnInterval_gradient_line hf
      (fun _ _ _ _ h ↦ by nlinarith) (fun s hs ↦ by nlinarith) y (z - y) 0 1
  have hφ_lip : LipschitzWith (Real.toNNReal L₁) (fun u : E ↦ L₀ + L₁ * ‖u‖) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal L₁ hL₁.le, Real.dist_eq, dist_eq_norm,
        show L₀ + L₁ * ‖u‖ - (L₀ + L₁ * ‖v‖) = L₁ * (‖u‖ - ‖v‖) by ring, abs_mul, abs_of_pos hL₁]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) hL₁.le
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
    hφ_lip.comp_absolutelyContinuousOnInterval hg_ac
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hφ_ac.continuousOn
  have hderiv_le : ∀ᵐ s : ℝ, s ∈ uIcc (0 : ℝ) 1 → deriv φ s ≤ L₁ * ‖z - y‖ * φ s := by
    filter_upwards [hφ_ac.ae_differentiableAt] with s hds hsI
    exact deriv_scalar_le_of_isL0L1Smooth hf hL₁.le y z (hds hsI) fun h _ ↦ by
      rw [show φ (s + h) - φ s = L₁ * (‖g (s + h)‖ - ‖g s‖) by simp only [φ]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le (g (s + h)) (g s)]) hL₁.le
  have hint_ineq : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ φ 0 + (L₁ * ‖z - y‖) * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
    have hle_int := intervalIntegral.integral_mono_ae_restrict (μ := volume) ht.1
      (hφ_ac.mono hsub).intervalIntegrable_deriv
      ((hφ_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1 |>.const_mul _)
      (by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hderiv_le] with s hs hsI
        exact hs (hsub (uIcc_of_le ht.1 ▸ hsI)))
    rw [(hφ_ac.mono hsub).integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hle_int
    linarith
  simpa [φ, g] using TauCeti.le_mul_exp_of_le_add_mul_integral
    hφ_cont.integrableOn_Icc (by positivity)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hint_ineq))
    (right_mem_Icc.2 zero_le_one) (hint_ineq 1 (right_mem_Icc.2 zero_le_one))

/-- **Grönwall bound on gradient increments.** For an `(L₀, L₁)`-smooth function with
`L₀, L₁ > 0`, `‖∇ f z - ∇ f y‖ ≤ (L₀ + L₁ * ‖∇ f y‖) * ((exp (L₁ * ‖z - y‖) - 1) / L₁)`. -/
theorem norm_gradient_sub_le_exp {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (y z : E) :
    ‖gradient f z - gradient f y‖ ≤
      (L₀ + L₁ * ‖gradient f y‖) * ((Real.exp (L₁ * ‖z - y‖) - 1) / L₁) := by
  rcases eq_or_ne z y with rfl | hzy
  · simp
  have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
  let g : ℝ → E := fun t ↦ gradient f (y + t • (z - y))
  let ψ : ℝ → ℝ := fun t ↦ ‖g t - g 0‖
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    IsGenSmooth.absolutelyContinuousOnInterval_gradient_line hf
      (fun _ _ _ _ h ↦ by nlinarith) (fun s hs ↦ by nlinarith) y (z - y) 0 1
  have hψ_lip : LipschitzWith 1 (fun u : E ↦ ‖u - g 0‖) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (u - g 0) (v - g 0)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 :=
    hψ_lip.comp_absolutelyContinuousOnInterval hg_ac
  have hmono : ∫ s in (0 : ℝ)..1, deriv ψ s ≤
      ∫ s in (0 : ℝ)..1, (L₀ + L₁ * ‖gradient f y‖) * ‖z - y‖ * Real.exp (L₁ * ‖z - y‖ * s) := by
    refine intervalIntegral.integral_mono_ae_restrict (μ := volume) zero_le_one
      hψ_ac.intervalIntegrable_deriv
      (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) (1 : ℝ)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hψ_ac.ae_differentiableAt] with s hds hsI
    have hstep1 := deriv_scalar_le_of_isL0L1Smooth hf zero_le_one y z
      (hds (by simpa only [uIcc_of_le zero_le_one] using hsI)) fun h _ ↦ by
        rw [one_mul]
        simpa only [ψ, sub_sub_sub_cancel_right] using
          norm_sub_norm_le (g (s + h) - g 0) (g s - g 0)
    rw [one_mul] at hstep1
    have hgron := hf.localSmoothness_le_mul_exp hL₀ hL₁ y (y + s • (z - y))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsI.1] at hgron
    have hmul : ‖z - y‖ * (L₀ + L₁ * ‖g s‖) ≤
        ‖z - y‖ * ((L₀ + L₁ * ‖gradient f y‖) * Real.exp (L₁ * (s * ‖z - y‖))) :=
      mul_le_mul_of_nonneg_left hgron (norm_nonneg _)
    calc deriv ψ s ≤ ‖z - y‖ * (L₀ + L₁ * ‖g s‖) := hstep1
      _ ≤ ‖z - y‖ * ((L₀ + L₁ * ‖gradient f y‖) * Real.exp (L₁ * (s * ‖z - y‖))) := hmul
      _ = (L₀ + L₁ * ‖gradient f y‖) * ‖z - y‖ * Real.exp (L₁ * ‖z - y‖ * s) := by
          rw [show L₁ * (s * ‖z - y‖) = L₁ * ‖z - y‖ * s by ring]; ring
  have hEval : ∫ s in (0 : ℝ)..1, Real.exp (L₁ * ‖z - y‖ * s) =
      (Real.exp (L₁ * ‖z - y‖) - 1) / (L₁ * ‖z - y‖) := by
    rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) (mul_pos hL₁ hzy_pos).ne',
      integral_exp]
    simp [div_eq_inv_mul]
  rw [hψ_ac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul, hEval] at hmono
  have hψ1 : ψ 1 - ψ 0 = ‖gradient f z - gradient f y‖ := by simp [ψ, g]
  rw [hψ1] at hmono
  exact hmono.trans_eq (by field_simp [hL₁.ne', hzy_pos.ne'])

/-- First-order convexity lower bound: `0 ≤ f z - f y - ⟪∇ f y, z - y⟫`. -/
theorem bregman_nonneg {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f) (y z : E) :
    0 ≤ f z - f y - ⟪gradient f y, z - y⟫ := by
  linarith [hf.convexOn.inner_gradient_sub_le (hf.differentiable y) z]

/-- **Exponential Bregman upper bound.** For an `(L₀, L₁)`-smooth function with `L₀, L₁ > 0`,
`f z - f y - ⟪∇ f y, z - y⟫ ≤
  (L₀ + L₁ * ‖∇ f y‖) * ((exp (L₁ * ‖z - y‖) - 1 - L₁ * ‖z - y‖) / L₁²)`. -/
theorem bregman_le_exp {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (y z : E) :
    f z - f y - ⟪gradient f y, z - y⟫ ≤
      (L₀ + L₁ * ‖gradient f y‖) *
        ((Real.exp (L₁ * ‖z - y‖) - 1 - L₁ * ‖z - y‖) / L₁ ^ 2) := by
  rcases eq_or_ne z y with rfl | hzy
  · simp
  have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
  let γ : ℝ → E := fun t ↦ y + t • (z - y)
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), z - y⟫ t := fun t ↦ by
    have hγ : HasDerivAt γ (z - y) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (z - y)).const_add y
    have hcomp := (hf.differentiable (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hcont_g : Continuous (fun t : ℝ ↦ gradient f (γ t)) :=
    hf.continuous_gradient.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hdiff_int : f z - f y - ⟪gradient f y, z - y⟫ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f y, z - y⟫ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub
        ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
        intervalIntegrable_const,
      hftc]
    simp [γ]
  rw [hdiff_int]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪gradient f (γ t) - gradient f y, z - y⟫ ≤
        (L₀ + L₁ * ‖gradient f y‖) * ‖z - y‖ * ((Real.exp (L₁ * ‖z - y‖ * t) - 1) / L₁) := by
    intro t ht
    have hgb := hf.norm_gradient_sub_le_exp hL₀ hL₁ y (γ t)
    rw [show γ t - y = t • (z - y) by simp [γ], norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      show L₁ * (t * ‖z - y‖) = L₁ * ‖z - y‖ * t by ring] at hgb
    calc ⟪gradient f (γ t) - gradient f y, z - y⟫
        ≤ ‖gradient f (γ t) - gradient f y‖ * ‖z - y‖ := real_inner_le_norm _ _
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hgb (norm_nonneg (z - y))]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (((hcont_g.sub continuous_const).inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
    (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) (1 : ℝ)) hpt
  refine hmono.trans_eq ?_
  have hEval : ∫ t in (0 : ℝ)..1, (Real.exp (L₁ * ‖z - y‖ * t) - 1) =
      (Real.exp (L₁ * ‖z - y‖) - 1) / (L₁ * ‖z - y‖) - 1 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) (1 : ℝ))
      intervalIntegrable_const,
      intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) (mul_pos hL₁ hzy_pos).ne',
      integral_exp]
    simp [div_eq_inv_mul]
  rw [intervalIntegral.integral_const_mul]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, hEval]
  field_simp [hL₁.ne', hzy_pos.ne']

/-- **Local quadratic descent inequality.** For an `(L₀, L₁)`-smooth function with `L₀, L₁ > 0`,
`f z ≤ f y + ⟪∇ f y, z - y⟫ +
  ((L₀ + L₁ * ‖∇ f y‖) * exp (L₁ * ‖z - y‖) / 2) * ‖z - y‖ ^ 2`. -/
theorem apply_le_local_descent {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (y z : E) :
    f z ≤ f y + ⟪gradient f y, z - y⟫ +
      ((L₀ + L₁ * ‖gradient f y‖) * Real.exp (L₁ * ‖z - y‖) / 2) * ‖z - y‖ ^ 2 := by
  have hb := hf.bregman_le_exp hL₀ hL₁ y z
  have hdiv : (Real.exp (L₁ * ‖z - y‖) - 1 - L₁ * ‖z - y‖) / L₁ ^ 2 ≤
      Real.exp (L₁ * ‖z - y‖) / 2 * ‖z - y‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hL₁)]
    have hexp := exp_sub_one_sub_le_half_sq_mul_exp (mul_nonneg hL₁.le (norm_nonneg (z - y)))
    linarith [show Real.exp (L₁ * ‖z - y‖) / 2 * ‖z - y‖ ^ 2 * L₁ ^ 2 =
      (L₁ * ‖z - y‖) ^ 2 * Real.exp (L₁ * ‖z - y‖) / 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ L₀ + L₁ * ‖gradient f y‖ by positivity)
  linarith [show (L₀ + L₁ * ‖gradient f y‖) * (Real.exp (L₁ * ‖z - y‖) / 2 * ‖z - y‖ ^ 2) =
    ((L₀ + L₁ * ‖gradient f y‖) * Real.exp (L₁ * ‖z - y‖) / 2) * ‖z - y‖ ^ 2 by ring]

end IsL0L1Smooth

end GronwallConsequences

/-! ### Safe local-smoothness gradient step -/

section SafeStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Safe local-smoothness gradient step** for an `(L₀, L₁)`-smooth objective:
`safeStep L₀ L₁ f y = y - (4 * (L₀ + L₁ * ‖∇ f y‖))⁻¹ • ∇ f y`. -/
noncomputable def safeStep (L₀ L₁ : ℝ) (f : E → ℝ) (y : E) : E :=
  y - (4 * (L₀ + L₁ * ‖gradient f y‖))⁻¹ • gradient f y

/-- Definitional unfolding of `safeStep`. -/
theorem safeStep_def (L₀ L₁ : ℝ) (f : E → ℝ) (y : E) :
    safeStep L₀ L₁ f y = y - (4 * (L₀ + L₁ * ‖gradient f y‖))⁻¹ • gradient f y := rfl

namespace IsL0L1Smooth

/-- **Function-value decrease of the safe local-smoothness gradient step.** -/
theorem apply_safeStep_le {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (y : E) :
    f (safeStep L₀ L₁ f y) ≤
      f y - 5 * ‖gradient f y‖ ^ 2 / (24 * (L₀ + L₁ * ‖gradient f y‖)) := by
  set M := L₀ + L₁ * ‖gradient f y‖
  have hM : 0 < M := by positivity
  set α := (4 * M)⁻¹
  have hα : 0 < α := by positivity
  have hdiff : safeStep L₀ L₁ f y - y = -(α • gradient f y) := by simp [safeStep_def, α, M]
  have hnorm : ‖safeStep L₀ L₁ f y - y‖ = α * ‖gradient f y‖ := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  have hexp_le : Real.exp (L₁ * ‖safeStep L₀ L₁ f y - y‖) ≤ 4 / 3 := by
    have hstep_le : L₁ * ‖safeStep L₀ L₁ f y - y‖ ≤ 1 / 4 := by
      rw [hnorm, show L₁ * (α * ‖gradient f y‖) = (L₁ * ‖gradient f y‖) / (4 * M) by
          simp only [α, div_eq_mul_inv]; ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hneg : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 4 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    exact (Real.exp_le_exp.2 hstep_le).trans (by linarith)
  have hdesc := hf.apply_le_local_descent hL₀ hL₁ y (safeStep L₀ L₁ f y)
  have hinner : ⟪gradient f y, safeStep L₀ L₁ f y - y⟫ = -(α * ‖gradient f y‖ ^ 2) := by
    rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  calc f (safeStep L₀ L₁ f y)
      ≤ f y + ⟪gradient f y, safeStep L₀ L₁ f y - y⟫ +
          (M * Real.exp (L₁ * ‖safeStep L₀ L₁ f y - y‖) / 2) *
            ‖safeStep L₀ L₁ f y - y‖ ^ 2 := hdesc
    _ ≤ f y - α * ‖gradient f y‖ ^ 2 + (M * (4 / 3) / 2) * (α * ‖gradient f y‖) ^ 2 := by
        rw [hinner, ← hnorm]
        have h1 : f y + -(α * ‖gradient f y‖ ^ 2) = f y - α * ‖gradient f y‖ ^ 2 := by ring
        rw [h1]
        gcongr
    _ = f y - 5 * ‖gradient f y‖ ^ 2 / (24 * M) := by
        simp only [α]; field_simp [hM.ne']; ring

/-- **Squared-distance decrease of `safeStep` toward any global minimizer.** -/
theorem norm_safeStep_sub_sq_le {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) {xStar : E} (hmin : IsMinOn f univ xStar) (y : E) :
    ‖safeStep L₀ L₁ f y - xStar‖ ^ 2 ≤
      ‖y - xStar‖ ^ 2 - ‖gradient f y‖ ^ 2 / (24 * (L₀ + L₁ * ‖gradient f y‖) ^ 2) := by
  set M := L₀ + L₁ * ‖gradient f y‖
  have hM : 0 < M := by positivity
  set α := (4 * M)⁻¹
  have hα : 0 < α := by positivity
  have hconv := hf.convexOn.inner_gradient_sub_le (hf.differentiable y) xStar
  rw [show xStar - y = -(y - xStar) by abel, inner_neg_right] at hconv
  have hf_min : f xStar ≤ f (safeStep L₀ L₁ f y) := hmin (mem_univ _)
  have hdec := hf.apply_safeStep_le hL₀ hL₁ y
  have hinner_ge : 5 * ‖gradient f y‖ ^ 2 / (24 * M) ≤ ⟪gradient f y, y - xStar⟫ := by
    linarith
  have hexpand : ‖safeStep L₀ L₁ f y - xStar‖ ^ 2 =
      ‖y - xStar‖ ^ 2 - 2 * α * ⟪gradient f y, y - xStar⟫ + α ^ 2 * ‖gradient f y‖ ^ 2 := by
    rw [show safeStep L₀ L₁ f y - xStar = (y - xStar) - α • gradient f y by
        simp only [safeStep_def, α, M]; abel,
      norm_sub_sq_real, inner_smul_right, real_inner_comm (y - xStar) (gradient f y),
      norm_smul, Real.norm_eq_abs, abs_of_pos hα]; ring
  calc ‖safeStep L₀ L₁ f y - xStar‖ ^ 2
      = ‖y - xStar‖ ^ 2 - 2 * α * ⟪gradient f y, y - xStar⟫ + α ^ 2 * ‖gradient f y‖ ^ 2 := hexpand
    _ ≤ ‖y - xStar‖ ^ 2 - 2 * α * (5 * ‖gradient f y‖ ^ 2 / (24 * M)) +
          α ^ 2 * ‖gradient f y‖ ^ 2 := by nlinarith
    _ = ‖y - xStar‖ ^ 2 - ‖gradient f y‖ ^ 2 / (24 * M ^ 2) := by
        simp only [α]; field_simp [hM.ne']; ring

/-- Nonexpansiveness of `safeStep` toward any global minimizer (`‖y⁺ - x*‖ ≤ ‖y - x*‖`). -/
theorem norm_safeStep_sub_le {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) {xStar : E} (hmin : IsMinOn f univ xStar) (y : E) :
    ‖safeStep L₀ L₁ f y - xStar‖ ≤ ‖y - xStar‖ := by
  have hsq := hf.norm_safeStep_sub_sq_le hL₀ hL₁ hmin y
  have hsub : 0 ≤ ‖gradient f y‖ ^ 2 / (24 * (L₀ + L₁ * ‖gradient f y‖) ^ 2) := by positivity
  nlinarith [norm_nonneg (safeStep L₀ L₁ f y - xStar), norm_nonneg (y - xStar)]

end IsL0L1Smooth

end SafeStep

/-! ### Growth around a minimizer and tightness witness `radialExpFun` -/

section RadialExpDef

variable {E : Type*} [NormedAddCommGroup E]

/-- **Tight radial exponential `(L₀, L₁)`-smooth function:**
`radialExpFun L₀ L₁ x = (L₀ / L₁²) * (exp (L₁ * ‖x‖) - 1 - L₁ * ‖x‖)`. -/
noncomputable def radialExpFun (L₀ L₁ : ℝ) (x : E) : ℝ :=
  (L₀ / L₁ ^ 2) * (Real.exp (L₁ * ‖x‖) - 1 - L₁ * ‖x‖)

/-- Definitional unfolding of `radialExpFun`. -/
theorem radialExpFun_def (L₀ L₁ : ℝ) (x : E) :
    radialExpFun L₀ L₁ x = (L₀ / L₁ ^ 2) * (Real.exp (L₁ * ‖x‖) - 1 - L₁ * ‖x‖) := rfl

/-- `radialExpFun` vanishes at the origin. -/
@[simp, grind =]
theorem radialExpFun_zero (L₀ L₁ : ℝ) : radialExpFun L₀ L₁ (0 : E) = 0 := by
  simp [radialExpFun_def]

/-- `radialExpFun L₀ L₁` is globally nonnegative when `0 ≤ L₀`. -/
theorem radialExpFun_nonneg {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (L₁ : ℝ) (x : E) :
    0 ≤ radialExpFun L₀ L₁ x :=
  mul_nonneg (div_nonneg hL₀ (sq_nonneg L₁)) exp_sub_one_sub_nonneg

/-- The origin `0` is a global minimizer of `radialExpFun L₀ L₁` when `0 ≤ L₀`. -/
theorem isMinOn_radialExpFun_zero {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (L₁ : ℝ) :
    IsMinOn (radialExpFun L₀ L₁) univ (0 : E) := fun x _ ↦ by
  change radialExpFun L₀ L₁ (0 : E) ≤ radialExpFun L₀ L₁ x
  rw [radialExpFun_zero]
  exact radialExpFun_nonneg hL₀ L₁ x

end RadialExpDef

section RadialGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fermat's stationarity theorem in gradient form: the gradient vanishes at every global
minimizer. -/
theorem gradient_eq_zero_of_isMinOn {f : E → ℝ} {xStar : E} (hmin : IsMinOn f univ xStar) :
    gradient f xStar = 0 := by
  have hloc : IsLocalMin f xStar := Eventually.of_forall fun y ↦ hmin (mem_univ y)
  rw [gradient, hloc.fderiv_eq_zero, map_zero]

namespace IsL0L1Smooth

/-- **Exponential gradient growth around a global minimizer.** -/
theorem norm_gradient_le_of_isMinOn {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    ‖gradient f x‖ ≤ (L₀ / L₁) * (Real.exp (L₁ * ‖x - xStar‖) - 1) := by
  have hb := hf.norm_gradient_sub_le_exp hL₀ hL₁ xStar x
  rw [gradient_eq_zero_of_isMinOn hmin, sub_zero, norm_zero, mul_zero, add_zero] at hb
  simpa [mul_div_assoc, div_mul_eq_mul_div] using hb

/-- **Exponential function-value growth around a global minimizer.** -/
theorem sub_le_of_isMinOn {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    f x - f xStar ≤
      (L₀ / L₁ ^ 2) * (Real.exp (L₁ * ‖x - xStar‖) - 1 - L₁ * ‖x - xStar‖) := by
  have hb := hf.bregman_le_exp hL₀ hL₁ xStar x
  rw [gradient_eq_zero_of_isMinOn hmin, inner_zero_left, sub_zero, norm_zero, mul_zero,
    add_zero] at hb
  simpa [mul_div_assoc, div_mul_eq_mul_div] using hb

/-- **Radius-bounded optimality gap.** If `‖x₀ - x*‖ ≤ R`, then
`f x₀ - f x* ≤ (L₀ / L₁²) * (exp (L₁ * R) - 1 - L₁ * R)`. -/
theorem sub_le_of_isMinOn_of_norm_sub_le {L₀ L₁ R : ℝ} {f : E → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) {xStar x₀ : E} (hmin : IsMinOn f univ xStar)
    (hR : ‖x₀ - xStar‖ ≤ R) :
    f x₀ - f xStar ≤ (L₀ / L₁ ^ 2) * (Real.exp (L₁ * R) - 1 - L₁ * R) :=
  (hf.sub_le_of_isMinOn hL₀ hL₁ hmin x₀).trans <|
    mul_le_mul_of_nonneg_left
      (exp_sub_one_sub_mono (mul_nonneg hL₁.le (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hR hL₁.le)) (by positivity)

end IsL0L1Smooth

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Helper `IsLittleO` bound for `O(‖y‖²)` near `0`. -/
private theorem isLittleO_of_norm_le_const_mul_sq {F : Type*} [NormedAddCommGroup F]
    {g : E → F} {C : ℝ} (hC : 0 < C) (hbound : ∀ y : E, ‖y‖ ≤ 1 → ‖g y‖ ≤ C * ‖y‖ ^ 2) :
    g =o[𝓝 (0 : E)] (fun y : E ↦ y) :=
  Asymptotics.IsLittleO.of_bound fun ε hε ↦ by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hε hC))] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 := hbound y (hy.trans_le (min_le_left _ _)).le
    have h2 : C * ‖y‖ ≤ ε := (le_div_iff₀' hC).1 (hy.trans_le (min_le_right _ _)).le
    calc ‖g y‖ ≤ C * ‖y‖ ^ 2 := h1
      _ = (C * ‖y‖) * ‖y‖ := by ring
      _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)

/-- Explicit gradient of `radialExpFun L₀ L₁` at every `x : E` (the totalized quotient
vanishes at `x = 0`, matching `∇ f 0 = 0`). -/
theorem hasGradientAt_radialExpFun {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (x : E) :
    HasGradientAt (radialExpFun L₀ L₁)
      (((L₀ / L₁) * (Real.exp (L₁ * ‖x‖) - 1) / ‖x‖) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero, mul_zero, Real.exp_zero, sub_self, div_zero, zero_smul, map_zero]
    refine HasFDerivAt.of_isLittleO ?_
    simpa only [sub_zero, radialExpFun_zero, zero_apply] using
      isLittleO_of_norm_le_const_mul_sq (E := E) (C := L₀ * Real.exp L₁ / 2) (by positivity)
        fun y hy1 ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (radialExpFun_nonneg hL₀.le L₁ y), radialExpFun_def]
          have h1 := exp_sub_one_sub_le_half_sq_mul_exp (mul_nonneg hL₁.le (norm_nonneg y))
          have h2 : Real.exp (L₁ * ‖y‖) ≤ Real.exp L₁ :=
            Real.exp_le_exp.2 (by nlinarith [norm_nonneg y])
          calc (L₀ / L₁ ^ 2) * (Real.exp (L₁ * ‖y‖) - 1 - L₁ * ‖y‖)
              ≤ (L₀ / L₁ ^ 2) * ((L₁ * ‖y‖) ^ 2 * Real.exp L₁ / 2) := by
                gcongr; exact h1.trans (by gcongr)
            _ = (L₀ * Real.exp L₁ / 2) * ‖y‖ ^ 2 := by field_simp [hL₁.ne']
  · have hψ : HasDerivAt (fun r : ℝ ↦ (L₀ / L₁ ^ 2) * (Real.exp (L₁ * r) - 1 - L₁ * r))
        ((L₀ / L₁) * (Real.exp (L₁ * ‖x‖) - 1)) ‖x‖ := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (L₁ * r)) (L₁ * Real.exp (L₁ * ‖x‖)) ‖x‖ := by
        simpa [mul_comm, Function.comp_def] using
          (Real.hasDerivAt_exp (L₁ * ‖x‖)).comp ‖x‖ ((hasDerivAt_id ‖x‖).const_mul L₁)
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (L₁ * r) - 1 - L₁ * r)
          (L₁ * Real.exp (L₁ * ‖x‖) - L₁) ‖x‖ := by
        simpa using (h1.sub_const 1).fun_sub ((hasDerivAt_id ‖x‖).const_mul L₁)
      have h3 := h2.const_mul (L₀ / L₁ ^ 2)
      refine h3.congr_deriv ?_
      field_simp [hL₁.ne']
    refine (hψ.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring

/-- Explicit formula for `gradient (radialExpFun L₀ L₁)`. -/
theorem gradient_radialExpFun {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (x : E) :
    gradient (radialExpFun L₀ L₁) x =
      ((L₀ / L₁) * (Real.exp (L₁ * ‖x‖) - 1) / ‖x‖) • x :=
  (hasGradientAt_radialExpFun hL₀ hL₁ x).gradient

/-- Exact gradient norm of `radialExpFun L₀ L₁` at every point `x : E`. -/
theorem norm_gradient_radialExpFun {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (x : E) :
    ‖gradient (radialExpFun L₀ L₁) x‖ = (L₀ / L₁) * (Real.exp (L₁ * ‖x‖) - 1) := by
  rw [gradient_radialExpFun hL₀ hL₁ x]
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hexp : 0 ≤ Real.exp (L₁ * ‖x‖) - 1 := by
      linarith [Real.one_le_exp (mul_nonneg hL₁.le hxpos.le)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hxpos.ne']

/-- `radialExpFun L₀ L₁` is `(L₀, L₁)`-smooth for all `L₀, L₁ > 0` on any real Hilbert space. -/
theorem isL0L1Smooth_radialExpFun {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    IsL0L1Smooth L₀ L₁ (radialExpFun (E := E) L₀ L₁) := by
  classical
  have hdiff : Differentiable ℝ (radialExpFun (E := E) L₀ L₁) :=
    fun x ↦ (hasGradientAt_radialExpFun hL₀ hL₁ x).differentiableAt
  let φ : ℝ → ℝ := fun r ↦ (L₀ / L₁) * (Real.exp (L₁ * r) - 1) / r
  let H : E → E →L[ℝ] E := fun x ↦
    if x = 0 then L₀ • ContinuousLinearMap.id ℝ E
    else ((L₀ * Real.exp (L₁ * ‖x‖) - φ ‖x‖) / ‖x‖ ^ 2) •
        ((innerSL ℝ x).smulRight x) + φ ‖x‖ • ContinuousLinearMap.id ℝ E
  have hH : ∀ x : E, HasFDerivAt (gradient (radialExpFun L₀ L₁)) (H x) x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      simp only [H, ite_true]
      refine HasFDerivAt.of_isLittleO ?_
      simpa only [sub_zero, gradient_radialExpFun hL₀ hL₁ (0 : E), norm_zero, mul_zero,
        Real.exp_zero, sub_self, div_zero, zero_smul, smul_apply,
        ContinuousLinearMap.id_apply] using
        isLittleO_of_norm_le_const_mul_sq (E := E) (C := L₀ * L₁ * Real.exp L₁ / 2) (by positivity)
          fun y hy1 ↦ by
            by_cases hy0 : y = 0
            · subst hy0; simp [gradient_radialExpFun hL₀ hL₁]
            · have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
              rw [gradient_radialExpFun hL₀ hL₁ y, ← sub_smul,
                show (L₀ / L₁) * (Real.exp (L₁ * ‖y‖) - 1) / ‖y‖ - L₀ =
                  L₀ * (Real.exp (L₁ * ‖y‖) - 1 - L₁ * ‖y‖) / (L₁ * ‖y‖) by
                  field_simp [hL₁.ne', hypos.ne'],
                norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg (mul_nonneg hL₀.le exp_sub_one_sub_nonneg)
                  (mul_nonneg hL₁.le hypos.le))]
              have h1 := exp_sub_one_sub_le_half_sq_mul_exp (mul_nonneg hL₁.le hypos.le)
              have h2 : Real.exp (L₁ * ‖y‖) ≤ Real.exp L₁ := Real.exp_le_exp.2 (by nlinarith)
              calc L₀ * (Real.exp (L₁ * ‖y‖) - 1 - L₁ * ‖y‖) / (L₁ * ‖y‖) * ‖y‖
                  ≤ L₀ * ((L₁ * ‖y‖) ^ 2 * Real.exp L₁ / 2) / (L₁ * ‖y‖) * ‖y‖ := by
                    gcongr; exact h1.trans (by gcongr)
                _ = (L₀ * L₁ * Real.exp L₁ / 2) * ‖y‖ ^ 2 := by field_simp [hL₁.ne', hypos.ne']
    · simp only [H, hx, ite_false]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hφ_deriv : HasDerivAt φ ((L₀ * Real.exp (L₁ * ‖x‖) - φ ‖x‖) / ‖x‖) ‖x‖ := by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (L₁ * r) - 1)
            (L₁ * Real.exp (L₁ * ‖x‖)) ‖x‖ := by
          simpa [mul_comm, Function.comp_def] using
            ((Real.hasDerivAt_exp (L₁ * ‖x‖)).comp ‖x‖
              ((hasDerivAt_id ‖x‖).const_mul L₁)).sub_const 1
        have hdiv := (h1.const_mul (L₀ / L₁)).fun_div (hasDerivAt_id ‖x‖) hxpos.ne'
        refine hdiv.congr_deriv ?_
        simp only [φ, id_eq]; field_simp [hL₁.ne', hxpos.ne']
      have hsmul := (hφ_deriv.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).smul
        (hasFDerivAt_id x)
      have heq : gradient (radialExpFun (E := E) L₀ L₁) = fun y ↦ φ ‖y‖ • y :=
        funext (gradient_radialExpFun (E := E) hL₀ hL₁)
      refine (hsmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        congrFun heq y)).congr_fderiv ?_
      ext v
      simp only [Function.comp_apply, id_eq, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        smul_eq_mul, smul_smul]
      rw [add_comm (φ ‖x‖ • v)]
      congr 2; field_simp [hxpos.ne']
  refine isGenSmooth_of_hasFDerivAt_gradient hdiff hH
    (fun _ _ _ _ h ↦ by nlinarith) (fun s hs ↦ by nlinarith) fun x v ↦ ?_
  rw [norm_gradient_radialExpFun hL₀ hL₁ x,
    show L₀ + L₁ * ((L₀ / L₁) * (Real.exp (L₁ * ‖x‖) - 1)) = L₀ * Real.exp (L₁ * ‖x‖) by
      field_simp [hL₁.ne']; ring]
  by_cases hx : x = 0
  · subst hx
    simp only [H, ite_true, norm_zero, mul_zero, Real.exp_zero, mul_one,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact ⟨by positivity, le_rfl⟩
  · simp only [H, hx, ite_false, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hφ_nonneg : 0 ≤ φ ‖x‖ := by
      have : 0 ≤ Real.exp (L₁ * ‖x‖) - 1 := by
        linarith [Real.one_le_exp (mul_nonneg hL₁.le hxpos.le)]
      simp only [φ]; positivity
    have hφ_le : φ ‖x‖ ≤ L₀ * Real.exp (L₁ * ‖x‖) := by
      simp only [φ]; rw [div_le_iff₀ hxpos]
      have h1 := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp (L₁ * ‖x‖))
        (div_nonneg hL₀.le hL₁.le)
      exact h1.trans_eq (by field_simp [hL₁.ne'])
    have hcs : ⟪x, v⟫ ^ 2 / ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hxpos), ← sq_abs ⟪x, v⟫, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm x v).trans_eq (mul_comm ‖x‖ ‖v‖)) 2
    have hq_eq : (L₀ * Real.exp (L₁ * ‖x‖) - φ ‖x‖) / ‖x‖ ^ 2 * (⟪x, v⟫ * ⟪x, v⟫) +
        φ ‖x‖ * ‖v‖ ^ 2 =
        L₀ * Real.exp (L₁ * ‖x‖) * (⟪x, v⟫ ^ 2 / ‖x‖ ^ 2) +
          φ ‖x‖ * (‖v‖ ^ 2 - ⟪x, v⟫ ^ 2 / ‖x‖ ^ 2) := by field_simp [hxpos.ne']; ring
    rw [hq_eq]
    have hperp : 0 ≤ ‖v‖ ^ 2 - ⟪x, v⟫ ^ 2 / ‖x‖ ^ 2 := sub_nonneg.2 hcs
    exact ⟨add_nonneg (by positivity) (mul_nonneg hφ_nonneg hperp), by nlinarith⟩

/-- Exact tightness of `radialExpFun`: at any `x` with `‖x‖ = R`, both the function-value growth
and gradient-norm growth bounds around the global minimizer `0` hold with equality. -/
theorem radialExpFun_tightness {L₀ L₁ R : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) {x : E}
    (hx : ‖x‖ = R) :
    radialExpFun L₀ L₁ x - radialExpFun L₀ L₁ (0 : E) =
        (L₀ / L₁ ^ 2) * (Real.exp (L₁ * R) - 1 - L₁ * R) ∧
      ‖gradient (radialExpFun L₀ L₁) x‖ = (L₀ / L₁) * (Real.exp (L₁ * R) - 1) := by
  rw [radialExpFun_zero, sub_zero, radialExpFun_def, norm_gradient_radialExpFun hL₀ hL₁, hx]
  exact ⟨rfl, rfl⟩

end RadialGrowth

/-! ### Conjugate potential `l0l1Phi` and anchored minimizer inequality -/

section AnchoredInequality

/-- **Conjugate potential $\Phi$ for $(L_0, L_1)$-smoothness:**
`l0l1Phi L₀ L₁ G = (L₀ / L₁²) * ((1 + L₁ * G / L₀) * log (1 + L₁ * G / L₀) - L₁ * G / L₀)`. -/
noncomputable def l0l1Phi (L₀ L₁ G : ℝ) : ℝ :=
  (L₀ / L₁ ^ 2) * ((1 + L₁ * G / L₀) * Real.log (1 + L₁ * G / L₀) - L₁ * G / L₀)

/-- Definitional unfolding of `l0l1Phi`. -/
theorem l0l1Phi_def (L₀ L₁ G : ℝ) :
    l0l1Phi L₀ L₁ G =
      (L₀ / L₁ ^ 2) * ((1 + L₁ * G / L₀) * Real.log (1 + L₁ * G / L₀) - L₁ * G / L₀) := rfl

/-- `l0l1Phi` vanishes at zero gradient norm. -/
@[simp, grind =]
theorem l0l1Phi_zero (L₀ L₁ : ℝ) : l0l1Phi L₀ L₁ 0 = 0 := by
  simp [l0l1Phi_def]

/-- First derivative of `l0l1Phi L₀ L₁`:
`Φ'(G) = log (1 + L₁ * G / L₀) / L₁` whenever `0 < L₀`, `0 < L₁`, and `0 ≤ G`. -/
theorem hasDerivAt_l0l1Phi {L₀ L₁ G : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hG : 0 ≤ G) :
    HasDerivAt (l0l1Phi L₀ L₁) (Real.log (1 + L₁ * G / L₀) / L₁) G := by
  have hu_pos : 0 < 1 + L₁ * G / L₀ := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ L₁ * s / L₀) (L₁ / L₀) G := by
    simpa using ((hasDerivAt_id G).const_mul L₁).div_const L₀
  have hu : HasDerivAt (fun s : ℝ ↦ 1 + L₁ * s / L₀) (L₁ / L₀) G := hlin.const_add 1
  have hsub := ((hu.fun_mul (hu.log hu_pos.ne')).fun_sub hlin).const_mul (L₀ / L₁ ^ 2)
  refine hsub.congr_deriv ?_
  field_simp [hL₀.ne', hL₁.ne', hu_pos.ne']
  ring

/-- Second derivative of `l0l1Phi L₀ L₁`:
`Φ''(G) = (L₀ + L₁ * G)⁻¹` whenever `0 < L₀`, `0 < L₁`, and `0 ≤ G`. -/
theorem hasDerivAt_l0l1Phi_deriv {L₀ L₁ G : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hG : 0 ≤ G) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + L₁ * s / L₀) / L₁) (L₀ + L₁ * G)⁻¹ G := by
  have hu_pos : 0 < 1 + L₁ * G / L₀ := by positivity
  have hM_pos : 0 < L₀ + L₁ * G := by positivity
  have hu : HasDerivAt (fun s : ℝ ↦ 1 + L₁ * s / L₀) (L₁ / L₀) G := by
    simpa using (((hasDerivAt_id G).const_mul L₁).div_const L₀).const_add 1
  convert (hu.log hu_pos.ne').div_const L₁ using 1
  field_simp [hL₀.ne', hL₁.ne', hu_pos.ne', hM_pos.ne']

/-- The first derivative of `l0l1Phi L₀ L₁` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_l0l1Phi_deriv {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    MonotoneOn (fun G : ℝ ↦ Real.log (1 + L₁ * G / L₀) / L₁) (Ici 0) := fun x hx y _ hxy ↦
  div_le_div_of_nonneg_right
    (Real.log_le_log (by have hx0 : (0 : ℝ) ≤ x := hx; positivity) (by gcongr)) hL₁.le

/-- `l0l1Phi L₀ L₁` is nonnegative on `[0, ∞)`. -/
theorem l0l1Phi_nonneg {L₀ L₁ G : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hG : 0 ≤ G) :
    0 ≤ l0l1Phi L₀ L₁ G := by
  have hmono : MonotoneOn (l0l1Phi L₀ L₁) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hasDerivAt_l0l1Phi hL₀ hL₁ ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_l0l1Phi hL₀ hL₁
        (interior_Ici (a := (0 : ℝ)) ▸ ht).le).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
        rw [(hasDerivAt_l0l1Phi hL₀ hL₁ ht0).deriv]
        exact div_nonneg (Real.log_nonneg (by linarith [show 0 ≤ L₁ * t / L₀ by positivity])) hL₁.le
  simpa only [l0l1Phi_zero] using hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hG hG

/-- `l0l1Phi L₀ L₁` is convex on `[0, ∞)`. -/
theorem convexOn_l0l1Phi {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    ConvexOn ℝ (Ici 0) (l0l1Phi L₀ L₁) :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (fun t ht ↦ (hasDerivAt_l0l1Phi hL₀ hL₁ ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_l0l1Phi hL₀ hL₁
      (interior_Ici (a := (0 : ℝ)) ▸ ht).le).hasDerivWithinAt)
    (fun t ht ↦ (hasDerivAt_l0l1Phi_deriv hL₀ hL₁
      (interior_Ici (a := (0 : ℝ)) ▸ ht).le).hasDerivWithinAt)
    fun t ht ↦ by have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le; positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Anchored inequality at a global minimizer.** For an `(L₀, L₁)`-smooth function with
`L₀, L₁ > 0` and global minimizer `xStar`,
`f y + ⟪∇ f y, xStar - y⟫ + l0l1Phi L₀ L₁ ‖∇ f y‖ ≤ f xStar` for every `y ∈ E`. -/
theorem IsL0L1Smooth.add_inner_add_l0l1Phi_le_of_isMinOn {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsL0L1Smooth L₀ L₁ f) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    {xStar : E} (hmin : IsMinOn f univ xStar) (y : E) :
    f y + ⟪gradient f y, xStar - y⟫ + l0l1Phi L₀ L₁ ‖gradient f y‖ ≤ f xStar := by
  by_cases hg : gradient f y = 0
  · simp only [hg, inner_zero_left, add_zero, norm_zero, l0l1Phi_zero]
    linarith [hf.convexOn.inner_gradient_sub_le (hf.differentiable y) xStar,
      show ⟪gradient f y, xStar - y⟫ = 0 by simp [hg]]
  · have hg_pos : 0 < ‖gradient f y‖ := norm_pos_iff.2 hg
    set G := ‖gradient f y‖
    set t := Real.log (1 + L₁ * G / L₀) / L₁
    have hu_pos : 0 < 1 + L₁ * G / L₀ := by positivity
    have ht_nonneg : 0 ≤ t :=
      div_nonneg (Real.log_nonneg (by linarith [show 0 ≤ L₁ * G / L₀ by positivity])) hL₁.le
    set z := xStar + (t / G) • gradient f y
    have hnorm_z : ‖z - xStar‖ = t := by
      simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg ht_nonneg hg_pos.le)]
      exact div_mul_cancel₀ t hg_pos.ne'
    have hinner_z : ⟪gradient f y, z - xStar⟫ = t * G := by
      simp only [z, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, G]
      field_simp [hg_pos.ne']
    have hrad := hf.sub_le_of_isMinOn hL₀ hL₁ hmin z
    rw [hnorm_z] at hrad
    have hsplit : ⟪gradient f y, z - y⟫ =
        ⟪gradient f y, xStar - y⟫ + ⟪gradient f y, z - xStar⟫ := by
      rw [← inner_add_right, show xStar - y + (z - xStar) = z - y by abel]
    have hexp_t : Real.exp (L₁ * t) = 1 + L₁ * G / L₀ := by
      rw [show L₁ * t = Real.log (1 + L₁ * G / L₀) from mul_div_cancel₀ _ hL₁.ne',
        Real.exp_log hu_pos]
    have hphi_eq : t * G - (L₀ / L₁ ^ 2) * (Real.exp (L₁ * t) - 1 - L₁ * t) =
        l0l1Phi L₀ L₁ G := by
      rw [hexp_t, l0l1Phi_def]; simp only [t]; field_simp [hL₀.ne', hL₁.ne']; ring
    linarith [hf.convexOn.inner_gradient_sub_le (hf.differentiable y) z, hrad, hsplit, hinner_z,
      hphi_eq]

end AnchoredInequality

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Positive quadratic witness:** `x ↦ (L₀ / 2) * ‖x‖ ^ 2` is `(L₀, L₁)`-smooth for all
`L₀, L₁ ≥ 0` on any real Hilbert space. -/
theorem isL0L1Smooth_half_mul_norm_sq {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsL0L1Smooth L₀ L₁ (fun x : E ↦ (L₀ / 2) * ‖x‖ ^ 2) := by
  have hconv : ConvexOn ℝ univ (fun x : E ↦ (L₀ / 2) * ‖x‖ ^ 2) :=
    ((convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2).smul
      (div_nonneg hL₀ zero_le_two)
  have hgrad : ∀ x : E, HasGradientAt (fun y : E ↦ (L₀ / 2) * ‖y‖ ^ 2) (L₀ • x) x := fun x ↦ by
    simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add (a := L₀) (c := 0) x
  refine isL0L1Smooth_of_lipschitz_grad hconv (fun x ↦ (hgrad x).differentiableAt)
    (fun x y ↦ ?_) hL₁
  rw [(hgrad x).gradient, (hgrad y).gradient, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hL₀]

/-- **Nontrivial radial tightness witness:** on any nontrivial real Hilbert space `E`, for every
`L₀, L₁ > 0` and `R ≥ 0`, `radialExpFun L₀ L₁` is `(L₀, L₁)`-smooth with global minimizer `0` and
attains exact equality in both radial growth bounds at a point `x₀` with `‖x₀‖ = R`. -/
theorem exists_radialExpFun_tightness_witness [Nontrivial E] {L₀ L₁ R : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hR : 0 ≤ R) :
    ∃ x₀ : E,
      IsL0L1Smooth L₀ L₁ (radialExpFun (E := E) L₀ L₁) ∧
      IsMinOn (radialExpFun (E := E) L₀ L₁) univ (0 : E) ∧
      ‖x₀‖ = R ∧
      radialExpFun L₀ L₁ x₀ - radialExpFun L₀ L₁ (0 : E) =
        (L₀ / L₁ ^ 2) * (Real.exp (L₁ * R) - 1 - L₁ * R) ∧
      ‖gradient (radialExpFun (E := E) L₀ L₁) x₀‖ = (L₀ / L₁) * (Real.exp (L₁ * R) - 1) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let x₀ : E := (R / ‖u‖) • u
  have hx₀ : ‖x₀‖ = R := by
    simp only [x₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR (norm_nonneg u))]
    exact div_mul_cancel₀ R (norm_ne_zero_iff.2 hu)
  have htight := radialExpFun_tightness (E := E) hL₀ hL₁ hx₀
  exact ⟨x₀, isL0L1Smooth_radialExpFun hL₀ hL₁, isMinOn_radialExpFun_zero hL₀.le L₁,
    hx₀, htight.1, htight.2⟩

/-- **Negative witness on any nontrivial real Hilbert space:** the smooth convex function
`x ↦ exp (‖x‖ ^ 2)` is not `(L₀, L₁)`-smooth for any `L₀, L₁ ∈ ℝ`. -/
theorem not_isL0L1Smooth_exp_norm_sq [Nontrivial E] (L₀ L₁ : ℝ) :
    ¬ IsL0L1Smooth L₀ L₁ (fun x : E ↦ Real.exp (‖x‖ ^ 2)) := by
  intro hf
  let L₀' : ℝ := max L₀ 1
  let L₁' : ℝ := max L₁ 1
  have hL₀' : 0 < L₀' := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
  have hL₁' : 0 < L₁' := lt_of_lt_of_le zero_lt_one (le_max_right L₁ 1)
  have hf' : IsL0L1Smooth L₀' L₁' (fun x : E ↦ Real.exp (‖x‖ ^ 2)) :=
    hf.mono (le_max_left L₀ 1) (le_max_left L₁ 1)
  have hmin : IsMinOn (fun x : E ↦ Real.exp (‖x‖ ^ 2)) univ (0 : E) := fun x _ ↦ by
    change Real.exp (‖(0 : E)‖ ^ 2) ≤ Real.exp (‖x‖ ^ 2)
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.exp_zero] using Real.one_le_exp (sq_nonneg ‖x‖)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  set C := L₀' / L₁' ^ 2 + 1
  set t := max (L₁' + 1) (Real.log C + 1)
  have ht0 : 0 ≤ t := (show (0 : ℝ) < L₁' + 1 by linarith).le.trans (le_max_left _ _)
  have ht1 : L₁' + 1 ≤ t := le_max_left _ _
  have ht2 : Real.log C + 1 ≤ t := le_max_right _ _
  let x : E := (t / ‖u‖) • u
  have hx : ‖x‖ = t := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 (norm_nonneg u))]
    exact div_mul_cancel₀ t (norm_ne_zero_iff.2 hu)
  have hrad := hf'.sub_le_of_isMinOn hL₀' hL₁' hmin x
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.exp_zero, hx] at hrad
  have hbound : Real.exp (t ^ 2) - 1 ≤ (L₀' / L₁' ^ 2) * Real.exp (L₁' * t) :=
    hrad.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have htsq : L₁' * t + Real.log C < t ^ 2 := by nlinarith
  have hCpos : 0 < C := by positivity
  have hexp_lt : C * Real.exp (L₁' * t) < Real.exp (t ^ 2) := by
    rw [show C * Real.exp (L₁' * t) = Real.exp (L₁' * t + Real.log C) by
      rw [Real.exp_add, Real.exp_log hCpos, mul_comm]]
    exact Real.exp_lt_exp.2 htsq
  have h1le : 1 ≤ Real.exp (L₁' * t) := Real.one_le_exp (mul_nonneg hL₁'.le ht0)
  nlinarith [show C = L₀' / L₁' ^ 2 + 1 from rfl]

end Witnesses

end Optimization
