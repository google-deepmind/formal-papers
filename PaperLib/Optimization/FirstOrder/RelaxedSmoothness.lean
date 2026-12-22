module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonconvex Local $(L_0, L_1)$-Smoothness and Descent Under Gradient Dissimilarity

Coordinate-free theory of nonconvex local $(L_0, L_1)$-smooth functions on arbitrary real Hilbert
spaces `E`, without convexity or finite-dimensionality assumptions:

- Core definition `Optimization.IsLocalL0L1Smooth` encoding `0 ≤ L₀`, `0 ≤ L₁`, everywhere
  Fréchet differentiability, and `‖∇ f x - ∇ f y‖ ≤ (L₀ + L₁ * ‖∇ f x‖) * ‖x - y‖` whenever
  `L₁ * ‖x - y‖ ≤ 1` (unifying `‖x - y‖ ≤ 1 / L₁` for `L₁ > 0` and global smoothness for `L₁ = 0`
  without division-by-zero artifacts).
- Complete API, continuity of `f` and `gradient f` on arbitrary real Hilbert spaces, parameter
  monotonicity, invariances under constant shifts, translations, and linear isometry equivalences,
  and the global Lipschitz-gradient specialization.
- Two-sided local quadratic Taylor sandwich and local quadratic descent inequality on the trust
  region `L₁ * ‖y - x‖ ≤ 1` via path integration along the segment `[x, y]`.
- Finite-mean gradient formula and bounded-dissimilarity composition: if each component `f i` of a
  nonempty finite mean is locally `(L₀, L₁)`-smooth and satisfies `‖∇ f_i x - ∇ F x‖ ≤ ζ`, then
  the mean `F` is locally `(L₀ + L₁ * ζ, L₁)`-smooth.
- Concrete positive and negative separation witnesses: nonconvex negative quadratics separating
  `IsLocalL0L1Smooth` from convex `(L₀, L₁)`-smoothness; scalar exponentials `exp (L * x)` and
  `exp (-L * x)` that are locally `(0, L / log 2)`-smooth while their average `cosh (L * x)` fails
  to be locally `(0, L / log 2)`-smooth due to unbounded gradient dissimilarity; and
  `x ↦ exp (‖x‖ ^ 2)` failing local `(L₀, L₁)`-smoothness for all `L₀, L₁`.

## Main declarations

- **Core definition & invariances**: `Optimization.IsLocalL0L1Smooth`,
  `Optimization.isLocalL0L1Smooth_def`, `Optimization.isLocalL0L1Smooth_iff`,
  `Optimization.IsLocalL0L1Smooth.nonneg_left`, `Optimization.IsLocalL0L1Smooth.nonneg_right`,
  `Optimization.IsLocalL0L1Smooth.differentiable`,
  `Optimization.IsLocalL0L1Smooth.norm_gradient_sub_le`,
  `Optimization.IsLocalL0L1Smooth.norm_gradient_sub_le_of_le_div`,
  `Optimization.IsLocalL0L1Smooth.norm_gradient_sub_le_right`,
  `Optimization.IsLocalL0L1Smooth.continuous`,
  `Optimization.IsLocalL0L1Smooth.continuous_gradient`, `Optimization.IsLocalL0L1Smooth.mono`,
  `Optimization.IsLocalL0L1Smooth.add_const`, `Optimization.IsLocalL0L1Smooth.comp_add_right`,
  `Optimization.IsLocalL0L1Smooth.comp_linearIsometryEquiv`,
  `Optimization.isLocalL0L1Smooth_of_lipschitz_grad`.
- **Local quadratic descent**: `Optimization.IsLocalL0L1Smooth.abs_sub_sub_inner_le`,
  `Optimization.IsLocalL0L1Smooth.apply_le_add_inner_add_div_norm_sq`.
- **Finite-mean bounded dissimilarity**: `Optimization.hasGradientAt_finiteMean`,
  `Optimization.gradient_finiteMean`, `Optimization.isLocalL0L1Smooth_finiteMean`.
- **Witnesses & separation**: `Optimization.isLocalL0L1Smooth_neg_half_mul_norm_sq`,
  `Optimization.not_convexOn_neg_half_mul_norm_sq`, `Optimization.isLocalL0L1Smooth_exp_mul`,
  `Optimization.isLocalL0L1Smooth_exp_neg_mul`, `Optimization.not_isLocalL0L1Smooth_cosh_mul`,
  `Optimization.not_isLocalL0L1Smooth_exp_norm_sq`.

## References

* Luo Luo, Xue Cui, Tingkai Jia, Cheng Chen, *Decentralized Stochastic Nonconvex Optimization
  under the $(L_0,L_1)$-Smoothness*, arXiv:2509.08726 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace Topology

namespace Optimization

/-! ### Core definition, regularity, and invariances -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Nonconvex local $(L_0, L_1)$-smoothness.** A function `f : E → ℝ` on a real Hilbert space
is locally `(L₀, L₁)`-smooth if `0 ≤ L₀`, `0 ≤ L₁`, `f` is everywhere Fréchet differentiable, and
`‖∇ f x - ∇ f y‖ ≤ (L₀ + L₁ * ‖∇ f x‖) * ‖x - y‖` whenever `L₁ * ‖x - y‖ ≤ 1`. Using
`L₁ * ‖x - y‖ ≤ 1` unifies the trust-region condition `‖x - y‖ ≤ 1 / L₁` for `L₁ > 0` with
global `L₀`-Lipschitz gradient smoothness when `L₁ = 0`. -/
def IsLocalL0L1Smooth (L₀ L₁ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
    ∀ x y : E, L₁ * ‖x - y‖ ≤ 1 →
      ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖

/-- Definitional unfolding of `Optimization.IsLocalL0L1Smooth`. -/
theorem isLocalL0L1Smooth_def (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsLocalL0L1Smooth L₀ L₁ f =
      (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
        ∀ x y : E, L₁ * ‖x - y‖ ≤ 1 →
          ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖) := rfl

@[simp, grind =]
theorem isLocalL0L1Smooth_iff (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsLocalL0L1Smooth L₀ L₁ f ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
        ∀ x y : E, L₁ * ‖x - y‖ ≤ 1 →
          ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ := Iff.rfl

namespace IsLocalL0L1Smooth

variable {L₀ L₁ L₀' L₁' : ℝ} {f : E → ℝ}

/-- The additive smoothness parameter `L₀` is nonnegative. -/
theorem nonneg_left (h : IsLocalL0L1Smooth L₀ L₁ f) : 0 ≤ L₀ := h.1

/-- The multiplicative smoothness parameter `L₁` is nonnegative. -/
theorem nonneg_right (h : IsLocalL0L1Smooth L₀ L₁ f) : 0 ≤ L₁ := h.2.1

/-- A locally `(L₀, L₁)`-smooth function is everywhere Fréchet differentiable. -/
theorem differentiable (h : IsLocalL0L1Smooth L₀ L₁ f) : Differentiable ℝ f := h.2.2.1

/-- Local gradient Lipschitz bound anchored at `x` under `L₁ * ‖x - y‖ ≤ 1`. -/
theorem norm_gradient_sub_le (h : IsLocalL0L1Smooth L₀ L₁ f) {x y : E}
    (hxy : L₁ * ‖x - y‖ ≤ 1) :
    ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ :=
  h.2.2.2 x y hxy

/-- Local gradient Lipschitz bound in quotient radius form `‖x - y‖ ≤ 1 / L₁` when `0 < L₁`. -/
theorem norm_gradient_sub_le_of_le_div (h : IsLocalL0L1Smooth L₀ L₁ f) (hL₁ : 0 < L₁)
    {x y : E} (hxy : ‖x - y‖ ≤ 1 / L₁) :
    ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ :=
  h.norm_gradient_sub_le ((le_div_iff₀' hL₁).1 hxy)

/-- Local gradient Lipschitz bound anchored at the right endpoint `y` under `L₁ * ‖x - y‖ ≤ 1`. -/
theorem norm_gradient_sub_le_right (h : IsLocalL0L1Smooth L₀ L₁ f) {x y : E}
    (hxy : L₁ * ‖x - y‖ ≤ 1) :
    ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * ‖x - y‖ := by
  rw [norm_sub_rev (gradient f x) (gradient f y), norm_sub_rev x y]
  exact h.norm_gradient_sub_le (by rwa [norm_sub_rev])

/-- A locally `(L₀, L₁)`-smooth function is continuous. -/
theorem continuous (h : IsLocalL0L1Smooth L₀ L₁ f) : Continuous f :=
  h.differentiable.continuous

/-- The gradient of a locally `(L₀, L₁)`-smooth function on any real Hilbert space is continuous,
without assuming convexity or finite dimensionality. -/
theorem continuous_gradient (h : IsLocalL0L1Smooth L₀ L₁ f) : Continuous (gradient f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := L₀ + L₁ * ‖gradient f x‖ + 1
  have hL₁ : 0 ≤ L₁ := h.nonneg_right
  have hM : 0 < M := by
    have hL₀ : 0 ≤ L₀ := h.nonneg_left
    positivity
  have hL₁1 : 0 < L₁ + 1 := by linarith
  refine ⟨min (L₁ + 1)⁻¹ (ε / M), lt_min (inv_pos.2 hL₁1) (div_pos hε hM), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hy ⊢
  have hball₁ : ‖x - y‖ ≤ (L₁ + 1)⁻¹ := hy.le.trans (min_le_left _ _)
  have hrad : L₁ * ‖x - y‖ ≤ 1 := by
    calc L₁ * ‖x - y‖ ≤ (L₁ + 1) * ‖x - y‖ := by
          gcongr; linarith
      _ ≤ (L₁ + 1) * (L₁ + 1)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hL₁1.ne'
  have hlip := h.norm_gradient_sub_le hrad
  have hleM : L₀ + L₁ * ‖gradient f x‖ ≤ M := by simp [M]
  calc ‖gradient f x - gradient f y‖
      ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ := hlip
    _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right hleM (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Monotonicity of `IsLocalL0L1Smooth` in the parameters `L₀ ≤ L₀'` and `L₁ ≤ L₁'`. -/
theorem mono (h : IsLocalL0L1Smooth L₀ L₁ f) (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') :
    IsLocalL0L1Smooth L₀' L₁' f := by
  refine ⟨h.nonneg_left.trans hL₀, h.nonneg_right.trans hL₁, h.differentiable, fun x y hxy ↦ ?_⟩
  have hrad : L₁ * ‖x - y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _)).trans hxy
  exact (h.norm_gradient_sub_le hrad).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))

/-- Constant-shift invariance of `IsLocalL0L1Smooth`. -/
theorem add_const (h : IsLocalL0L1Smooth L₀ L₁ f) (c : ℝ) :
    IsLocalL0L1Smooth L₀ L₁ (fun x ↦ f x + c) := by
  have hgrad : ∀ u : E, gradient (fun x ↦ f x + c) u = gradient f u := fun u ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((h.differentiable u).hasGradientAt.hasFDerivAt.add_const c)).gradient
  refine ⟨h.nonneg_left, h.nonneg_right, h.differentiable.add_const c, fun x y hxy ↦ ?_⟩
  simpa only [hgrad] using h.norm_gradient_sub_le hxy

/-- Translation invariance of `IsLocalL0L1Smooth`. -/
theorem comp_add_right (h : IsLocalL0L1Smooth L₀ L₁ f) (a : E) :
    IsLocalL0L1Smooth L₀ L₁ (fun x ↦ f (x + a)) := by
  have hgrad : ∀ u : E, gradient (fun x ↦ f (x + a)) u = gradient f (u + a) := fun u ↦ by
    have hfd := ((h.differentiable (u + a)).hasGradientAt.hasFDerivAt).comp u
      ((hasFDerivAt_id u).add_const a)
    exact (hasGradientAt_iff_hasFDerivAt.2 (by simpa [Function.comp_def] using hfd)).gradient
  refine ⟨h.nonneg_left, h.nonneg_right, h.differentiable.comp (differentiable_id.add_const a),
    fun x y hxy ↦ ?_⟩
  rw [hgrad x, hgrad y]
  rw [show x - y = (x + a) - (y + a) by abel] at hxy ⊢
  exact h.norm_gradient_sub_le hxy

/-- Linear-isometry invariance of `IsLocalL0L1Smooth`. -/
theorem comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (h : IsLocalL0L1Smooth L₀ L₁ f) (e : F ≃ₗᵢ[ℝ] E) :
    IsLocalL0L1Smooth L₀ L₁ (f ∘ e) := by
  refine ⟨h.nonneg_left, h.nonneg_right,
    h.differentiable.comp e.toContinuousLinearEquiv.differentiable, fun x y hxy ↦ ?_⟩
  have hgrad : ∀ u : F, gradient (f ∘ e) u = e.symm (gradient f (e u)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right e f
  rw [hgrad x, hgrad y, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  rw [← e.norm_map (x - y), map_sub] at hxy ⊢
  exact h.norm_gradient_sub_le hxy

end IsLocalL0L1Smooth

/-- Every everywhere differentiable function with globally `L₀`-Lipschitz gradient (`0 ≤ L₀`) is
locally `(L₀, L₁)`-smooth for every `L₁ ≥ 0`. -/
theorem isLocalL0L1Smooth_of_lipschitz_grad {L₀ L₁ : ℝ} {f : E → ℝ} (hL₀ : 0 ≤ L₀)
    (hL₁ : 0 ≤ L₁) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L₀ * ‖x - y‖) :
    IsLocalL0L1Smooth L₀ L₁ f :=
  ⟨hL₀, hL₁, hdiff, fun x y _ ↦ (hlip x y).trans <|
    mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hL₁ (norm_nonneg (gradient f x))])
      (norm_nonneg _)⟩

end CoreDefinitions

/-! ### Local quadratic descent -/

section LocalDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsLocalL0L1Smooth

variable {L₀ L₁ : ℝ} {f : E → ℝ}

/-- **Two-sided local quadratic Taylor bound:** for a locally `(L₀, L₁)`-smooth function `f` and
points `x, y` in the trust region `L₁ * ‖y - x‖ ≤ 1`,
`|f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤ ((L₀ + L₁ * ‖∇ f x‖) / 2) * ‖y - x‖ ^ 2`. -/
theorem abs_sub_sub_inner_le (h : IsLocalL0L1Smooth L₀ L₁ f) {x y : E}
    (hxy : L₁ * ‖y - x‖ ≤ 1) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤
      ((L₀ + L₁ * ‖gradient f x‖) / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫_ℝ t := fun t ↦ by
    have hγ : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := (h.differentiable (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hcont_g : Continuous (fun t : ℝ ↦ gradient f (γ t)) :=
    h.continuous_gradient.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (γ t), y - x⟫_ℝ) volume 0 1 :=
    (hcont_g.inner continuous_const).intervalIntegrable 0 1
  have hftc : f y - f x - ⟪gradient f x, y - x⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_g
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const, hsub]
    simp [γ]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ‖ ≤
        ((L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ ^ 2) * t := fun t ht ↦ by
    have hseg_diff : x - γ t = -(t • (y - x)) := by simp only [γ]; abel
    have hnorm_seg : ‖x - γ t‖ = t * ‖y - x‖ := by
      rw [hseg_diff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hrad_t : L₁ * ‖x - γ t‖ ≤ 1 := by
      rw [hnorm_seg]
      calc L₁ * (t * ‖y - x‖) = t * (L₁ * ‖y - x‖) := by ring
        _ ≤ 1 * 1 := mul_le_mul ht.2 hxy (mul_nonneg h.nonneg_right (norm_nonneg _)) zero_le_one
        _ = 1 := one_mul 1
    have hgrad_t := h.norm_gradient_sub_le hrad_t
    rw [norm_sub_rev (gradient f x) (gradient f (γ t)), hnorm_seg] at hgrad_t
    rw [Real.norm_eq_abs]
    calc |⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ|
        ≤ ‖gradient f (γ t) - gradient f x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L₀ + L₁ * ‖gradient f x‖) * (t * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hgrad_t (norm_nonneg _)
      _ = ((L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ ^ 2) * t := by ring
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ ‖⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ‖) volume 0 1 :=
    ((hcont_g.sub continuous_const).inner continuous_const).norm.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ ((L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_diff hint_rhs hpt
  rw [intervalIntegral.integral_const_mul, integral_id] at hmono
  have hrhs_eq :
      ((L₀ + L₁ * ‖gradient f x‖) * ‖y - x‖ ^ 2) * ((1 ^ 2 - 0 ^ 2) / 2) =
        ((L₀ + L₁ * ‖gradient f x‖) / 2) * ‖y - x‖ ^ 2 := by ring
  rw [hrhs_eq] at hmono
  rw [← Real.norm_eq_abs, hftc]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans hmono

/-- **Local quadratic descent inequality:** for a locally `(L₀, L₁)`-smooth function `f` and
points `x, y` in the trust region `L₁ * ‖y - x‖ ≤ 1`,
`f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + ((L₀ + L₁ * ‖∇ f x‖) / 2) * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_div_norm_sq (h : IsLocalL0L1Smooth L₀ L₁ f) {x y : E}
    (hxy : L₁ * ‖y - x‖ ≤ 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + ((L₀ + L₁ * ‖gradient f x‖) / 2) * ‖y - x‖ ^ 2 := by
  linarith [(abs_le.1 (h.abs_sub_sub_inner_le hxy)).2]

end IsLocalL0L1Smooth

end LocalDescent

/-! ### Finite-mean gradient and bounded-dissimilarity composition -/

section FiniteMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The finite mean of pointwise-differentiable functions `f i : E → ℝ` has gradient equal to the
finite mean of their gradients at `x`. -/
theorem hasGradientAt_finiteMean {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    HasGradientAt (fun y ↦ TauCeti.finiteMean ℝ (fun j ↦ f j y))
      (TauCeti.finiteMean ℝ (fun i ↦ gradient (f i) x)) x := by
  have hfun : (fun y ↦ TauCeti.finiteMean ℝ (fun j ↦ f j y)) =
      fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j, f j y := by
    funext y
    rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun y ↦ ∑ j : ι, f j y)
      (∑ j : ι, InnerProductSpace.toDual ℝ E (gradient (f j) x)) x :=
    HasFDerivAt.fun_sum fun j _ ↦ (hf j).hasGradientAt.hasFDerivAt
  have hsmul := hsum.const_mul (Fintype.card ι : ℝ)⁻¹
  refine hsmul.congr_fderiv ?_
  rw [TauCeti.finiteMean_eq_inv_smul_sum, map_smul, map_sum]

/-- Exact gradient formula for a finite mean of differentiable functions. -/
theorem gradient_finiteMean {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ TauCeti.finiteMean ℝ (fun j ↦ f j y)) x =
      TauCeti.finiteMean ℝ (fun i ↦ gradient (f i) x) :=
  (hasGradientAt_finiteMean hf).gradient

/-- **Finite-mean bounded-dissimilarity theorem:** if `{f i}` is a nonempty finite family of
locally `(L₀, L₁)`-smooth functions whose gradients differ from the gradient of their mean `F` by
at most `ζ` everywhere, then `F` is locally `(L₀ + L₁ * ζ, L₁)`-smooth. -/
theorem isLocalL0L1Smooth_finiteMean {ι : Type*} [Fintype ι] [Nonempty ι] {L₀ L₁ ζ : ℝ}
    {f : ι → E → ℝ} (hf : ∀ i, IsLocalL0L1Smooth L₀ L₁ (f i))
    (hζ : ∀ i x,
      ‖gradient (f i) x - gradient (fun y ↦ TauCeti.finiteMean ℝ (fun j ↦ f j y)) x‖ ≤ ζ) :
    IsLocalL0L1Smooth (L₀ + L₁ * ζ) L₁ (fun y ↦ TauCeti.finiteMean ℝ (fun j ↦ f j y)) := by
  let i₀ : ι := Classical.arbitrary ι
  have hL₀ : 0 ≤ L₀ := (hf i₀).nonneg_left
  have hL₁ : 0 ≤ L₁ := (hf i₀).nonneg_right
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans (hζ i₀ 0)
  have hdiff_all : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hf i).differentiable
  have hdiff_mean : Differentiable ℝ (fun y ↦ TauCeti.finiteMean ℝ (fun j ↦ f j y)) := fun x ↦
    (hasGradientAt_finiteMean fun i ↦ hdiff_all i x).differentiableAt
  refine ⟨by positivity, hL₁, hdiff_mean, fun x y hxy ↦ ?_⟩
  have hLHS :
      gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x -
        gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) y =
        (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (gradient (f i) x - gradient (f i) y) := by
    rw [gradient_finiteMean fun i ↦ hdiff_all i x, gradient_finiteMean fun i ↦ hdiff_all i y,
      TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, ← smul_sub,
      ← Finset.sum_sub_distrib]
  rw [hLHS, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hgrad_x : ∀ i, ‖gradient (f i) x‖ ≤
      ζ + ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖ := fun i ↦ by
    calc ‖gradient (f i) x‖
        = ‖(gradient (f i) x - gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x) +
            gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖ := by rw [sub_add_cancel]
      _ ≤ ‖gradient (f i) x - gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖ +
            ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖ := norm_add_le _ _
      _ ≤ ζ + ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖ := by
          gcongr
          exact hζ i x
  have hterm : ∀ i, ‖gradient (f i) x - gradient (f i) y‖ ≤
      ((L₀ + L₁ * ζ) +
        L₁ * ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖) * ‖x - y‖ :=
    fun i ↦ by
      have hloc := (hf i).norm_gradient_sub_le hxy
      have hmul : L₀ + L₁ * ‖gradient (f i) x‖ ≤
          (L₀ + L₁ * ζ) +
            L₁ * ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖ := by
        calc L₀ + L₁ * ‖gradient (f i) x‖
            ≤ L₀ + L₁ *
                (ζ + ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖) := by
              gcongr
              exact hgrad_x i
          _ = (L₀ + L₁ * ζ) +
              L₁ * ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖ := by ring
      exact hloc.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, (gradient (f i) x - gradient (f i) y)‖
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gradient (f i) x - gradient (f i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι,
          (((L₀ + L₁ * ζ) +
            L₁ * ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = ((L₀ + L₁ * ζ) +
          L₁ * ‖gradient (fun z ↦ TauCeti.finiteMean ℝ (fun j ↦ f j z)) x‖) * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard, one_mul]

end FiniteMean

/-! ### Witnesses and separation -/

section Witnesses

section NonconvexQuadratic

/-- **Nonconvex smooth witness:** `x ↦ -(L₀ / 2) * ‖x‖ ^ 2` is locally `(L₀, L₁)`-smooth for all
`L₀, L₁ ≥ 0` on any real Hilbert space. -/
theorem isLocalL0L1Smooth_neg_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsLocalL0L1Smooth L₀ L₁ (fun x : E ↦ -(L₀ / 2) * ‖x‖ ^ 2) := by
  have hgrad : ∀ x : E,
      HasGradientAt (fun y : E ↦ -(L₀ / 2) * ‖y‖ ^ 2) ((-L₀) • x) x := fun x ↦ by
    simpa only [neg_div, add_zero] using
      TauCeti.hasGradientAt_mul_norm_sq_add (a := -L₀) (c := 0) x
  refine isLocalL0L1Smooth_of_lipschitz_grad hL₀ hL₁ (fun x ↦ (hgrad x).differentiableAt)
    fun x y ↦ ?_
  rw [(hgrad x).gradient, (hgrad y).gradient, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hL₀]

/-- On any nontrivial real normed space, `x ↦ -(L₀ / 2) * ‖x‖ ^ 2` is nonconvex for `L₀ > 0`. -/
theorem not_convexOn_neg_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ¬ ConvexOn ℝ univ (fun x : E ↦ -(L₀ / 2) * ‖x‖ ^ 2) := by
  intro hconv
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hmid := hconv.2 (mem_univ u) (mem_univ (-u))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by simp [smul_neg]
  dsimp only at hmid
  rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero, norm_neg, smul_eq_mul] at hmid
  have hsq : 0 < (L₀ / 2) * ‖u‖ ^ 2 := by positivity
  linarith

end NonconvexQuadratic

section ScalarExponential

private lemma abs_exp_sub_one_le_div_log_two {u : ℝ} (hu : |u| ≤ Real.log 2) :
    |Real.exp u - 1| ≤ |u| / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two hexp1
  rcases le_or_gt 0 u with hu0 | hu0
  · have hle : u ≤ Real.log 2 := (abs_of_nonneg hu0) ▸ hu
    have hexp_ge : 1 ≤ Real.exp u := Real.one_le_exp hu0
    rw [abs_of_nonneg (sub_nonneg.2 hexp_ge), abs_of_nonneg hu0]
    set t : ℝ := u / Real.log 2
    have ht0 : 0 ≤ t := div_nonneg hu0 hlog2_pos.le
    have ht1 : t ≤ 1 := (div_le_one hlog2_pos).2 hle
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.2 ht1
    have hcomb : (1 - t) * (0 : ℝ) + t * Real.log 2 = u := by
      simp only [t, mul_zero, zero_add]
      exact div_mul_cancel₀ u hlog2_pos.ne'
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Real.log 2)) h1t0 ht0 (by ring)
    simp only [smul_eq_mul, hcomb, Real.exp_zero, Real.exp_log zero_lt_two, mul_one] at hconv
    linarith
  · have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 hu0.le
    rw [abs_of_nonpos (sub_nonpos.2 hexp_le), abs_of_neg hu0, neg_sub]
    have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    have h2 : -u ≤ (-u) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).2 (mul_le_of_le_one_right (neg_nonneg.2 hu0.le) hlog2_lt_one.le)
    exact h1.trans h2

/-- **Positive $(0, L_1)$-smooth exponential witness:** `x ↦ exp (L * x)` on `ℝ` is locally
`(0, L / log 2)`-smooth for every `L > 0`. -/
theorem isLocalL0L1Smooth_exp_mul {L : ℝ} (hL : 0 < L) :
    IsLocalL0L1Smooth 0 (L / Real.log 2) (fun x : ℝ ↦ Real.exp (L * x)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL₁ : 0 ≤ L / Real.log 2 := (div_pos hL hlog2_pos).le
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (L * t)) (L * Real.exp (L * x)) x :=
    fun x ↦ by
      have hmul : HasDerivAt (fun t : ℝ ↦ L * t) L x := by
        simpa using (hasDerivAt_id x).const_mul L
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (L * x)).comp x hmul
  have hgrad : ∀ x : ℝ, gradient (fun t : ℝ ↦ Real.exp (L * t)) x = L * Real.exp (L * x) :=
    fun x ↦ by rw [gradient_eq_deriv', (hderiv x).deriv]
  refine ⟨le_rfl, hL₁, fun x ↦ (hderiv x).differentiableAt, fun x y hxy ↦ ?_⟩
  rw [Real.norm_eq_abs] at hxy ⊢
  rw [hgrad x, hgrad y, zero_add, Real.norm_eq_abs, abs_of_pos (mul_pos hL (Real.exp_pos _))]
  have hdiff : L * Real.exp (L * x) - L * Real.exp (L * y) =
      L * Real.exp (L * x) * (1 - Real.exp (L * (y - x))) := by
    rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
    ring_nf
  have hrad : |L * (y - x)| ≤ Real.log 2 := by
    rw [abs_mul, abs_of_pos hL, abs_sub_comm]
    calc L * |x - y| = (L / Real.log 2 * |x - y|) * Real.log 2 := by
          field_simp [hlog2_pos.ne']
      _ ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hxy hlog2_pos.le
      _ = Real.log 2 := one_mul _
  have hexp_bd := abs_exp_sub_one_le_div_log_two hrad
  rw [hdiff, abs_mul, abs_of_pos (mul_pos hL (Real.exp_pos _)), abs_sub_comm 1]
  rw [abs_mul, abs_of_pos hL, abs_sub_comm y x] at hexp_bd
  calc L * Real.exp (L * x) * |Real.exp (L * (y - x)) - 1|
      ≤ L * Real.exp (L * x) * (L * |x - y| / Real.log 2) :=
        mul_le_mul_of_nonneg_left hexp_bd (mul_pos hL (Real.exp_pos _)).le
    _ = L / Real.log 2 * (L * Real.exp (L * x)) * |x - y| := by ring

/-- **Reflected exponential witness:** `x ↦ exp (-L * x)` on `ℝ` is locally
`(0, L / log 2)`-smooth for every `L > 0`. -/
theorem isLocalL0L1Smooth_exp_neg_mul {L : ℝ} (hL : 0 < L) :
    IsLocalL0L1Smooth 0 (L / Real.log 2) (fun x : ℝ ↦ Real.exp (-L * x)) := by
  simpa [Function.comp_def, mul_neg, neg_mul] using
    (isLocalL0L1Smooth_exp_mul hL).comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)

/-- **Counterexample to $(0, L_1)$-closure under averaging:** although `x ↦ exp (L * x)` and
`x ↦ exp (-L * x)` are both locally `(0, L / log 2)`-smooth on `ℝ`, their mean
`x ↦ (exp (L * x) + exp (-L * x)) / 2` is not locally `(0, L / log 2)`-smooth because their
gradient dissimilarity is unbounded and `∇ f 0 = 0` while `∇ f (log 2 / L) ≠ 0`. -/
theorem not_isLocalL0L1Smooth_cosh_mul {L : ℝ} (hL : 0 < L) :
    ¬ IsLocalL0L1Smooth 0 (L / Real.log 2)
      (fun x : ℝ ↦ (Real.exp (L * x) + Real.exp (-L * x)) / 2) := by
  intro hf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let g : ℝ → ℝ := fun x ↦ (Real.exp (L * x) + Real.exp (-L * x)) / 2
  have hg_deriv : ∀ x : ℝ,
      HasDerivAt g ((L * Real.exp (L * x) - L * Real.exp (-L * x)) / 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (L * t)) (L * Real.exp (L * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (L * x)).comp x ((hasDerivAt_id x).const_mul L)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-L * t)) (-L * Real.exp (-L * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-L * x)).comp x ((hasDerivAt_id x).const_mul (-L))
    simpa [g, sub_eq_add_neg, neg_mul] using (h1.fun_add h2).div_const 2
  have hg_grad : ∀ x : ℝ, gradient g x = (L * Real.exp (L * x) - L * Real.exp (-L * x)) / 2 :=
    fun x ↦ by rw [gradient_eq_deriv', (hg_deriv x).deriv]
  set y : ℝ := Real.log 2 / L
  have hy_pos : 0 < y := div_pos hlog2_pos hL
  have hrad : (L / Real.log 2) * ‖(0 : ℝ) - y‖ ≤ 1 := by
    rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hy_pos]
    simp only [y]
    field_simp [hL.ne', hlog2_pos.ne']
    exact le_rfl
  have hbd := hf.norm_gradient_sub_le hrad
  have hg0 : gradient g 0 = 0 := by simp [hg_grad]
  have hgy : gradient g y = 3 * L / 4 := by
    rw [hg_grad, show L * y = Real.log 2 by simp [y, mul_div_cancel₀ _ hL.ne'],
      show -L * y = -Real.log 2 by simp [y, neg_mul, mul_div_cancel₀ _ hL.ne'],
      Real.exp_log zero_lt_two, Real.exp_neg, Real.exp_log zero_lt_two]
    ring
  rw [hg0, norm_zero, mul_zero, zero_add, zero_mul, zero_sub, norm_neg, hgy, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hbd
  linarith

end ScalarExponential

section SuperExponential

/-- **Negative super-exponential witness:** on any nontrivial real Hilbert space `E`,
`x ↦ exp (‖x‖ ^ 2)` is not locally `(L₀, L₁)`-smooth for any `L₀, L₁ ∈ ℝ`. -/
theorem not_isLocalL0L1Smooth_exp_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] (L₀ L₁ : ℝ) :
    ¬ IsLocalL0L1Smooth L₀ L₁ (fun x : E ↦ Real.exp (‖x‖ ^ 2)) := by
  intro hf
  let L₀' : ℝ := max L₀ 1
  let L₁' : ℝ := max L₁ 1
  have hL₀' : 0 < L₀' := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
  have hL₁' : 0 < L₁' := lt_of_lt_of_le zero_lt_one (le_max_right L₁ 1)
  have hf' : IsLocalL0L1Smooth L₀' L₁' (fun x : E ↦ Real.exp (‖x‖ ^ 2)) :=
    hf.mono (le_max_left L₀ 1) (le_max_left L₁ 1)
  have hgrad : ∀ x : E,
      HasGradientAt (fun z : E ↦ Real.exp (‖z‖ ^ 2)) ((2 * Real.exp (‖x‖ ^ 2)) • x) x :=
    fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have h2 := (Real.hasDerivAt_exp (‖x‖ ^ 2)).comp_hasFDerivAt x h1
      refine h2.congr_fderiv ?_
      ext v
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
        innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  set h : ℝ := 1 / L₁'
  have hh_pos : 0 < h := one_div_pos.2 hL₁'
  set r : ℝ := max 1 (L₁' * (L₀' * h + 4) / 2)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr2 : L₁' * (L₀' * h + 4) / 2 ≤ r := le_max_right _ _
  let x : E := r • e
  let y : E := (r + h) • e
  have hxnorm : ‖x‖ = r := by simp [x, norm_smul, abs_of_pos hr_pos, he]
  have hynorm : ‖y‖ = r + h := by simp [y, norm_smul, abs_of_pos (add_pos hr_pos hh_pos), he]
  have hxy_diff : x - y = (-h) • e := by
    simp only [x, y, ← sub_smul]
    congr 1
    ring
  have hxy_norm : ‖x - y‖ = h := by
    rw [hxy_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos, he, mul_one]
  have hrad : L₁' * ‖x - y‖ ≤ 1 := by
    rw [hxy_norm]
    simp only [h, mul_one_div, div_self hL₁'.ne', le_rfl]
  have hbd := hf'.norm_gradient_sub_le hrad
  have hgx_norm : ‖gradient (fun z : E ↦ Real.exp (‖z‖ ^ 2)) x‖ = 2 * r * Real.exp (r ^ 2) := by
    rw [(hgrad x).gradient, hxnorm, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos two_pos (Real.exp_pos _)), abs_of_pos hr_pos, he, mul_one]
    ring
  have hsub_norm :
      ‖gradient (fun z : E ↦ Real.exp (‖z‖ ^ 2)) x -
        gradient (fun z : E ↦ Real.exp (‖z‖ ^ 2)) y‖ =
        2 * (r + h) * Real.exp ((r + h) ^ 2) - 2 * r * Real.exp (r ^ 2) := by
    rw [(hgrad x).gradient, (hgrad y).gradient, hxnorm, hynorm]
    have hvec :
        (2 * Real.exp (r ^ 2)) • (r • e) - (2 * Real.exp ((r + h) ^ 2)) • ((r + h) • e) =
          (-(2 * (r + h) * Real.exp ((r + h) ^ 2) - 2 * r * Real.exp (r ^ 2))) • e := by
      simp only [smul_smul, ← sub_smul]
      congr 1
      ring
    have hexp_lt : r * Real.exp (r ^ 2) < (r + h) * Real.exp ((r + h) ^ 2) := by
      have hsq_lt : r ^ 2 < (r + h) ^ 2 := by nlinarith
      exact mul_lt_mul (by linarith) (Real.exp_le_exp.2 hsq_lt.le)
        (Real.exp_pos (r ^ 2)) (by positivity)
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith), he, mul_one]
  rw [hsub_norm, hgx_norm, hxy_norm] at hbd
  have hL₁h : L₁' * h = 1 := mul_one_div_cancel hL₁'.ne'
  have hbd_rhs : (L₀' + L₁' * (2 * r * Real.exp (r ^ 2))) * h =
      L₀' * h + 2 * (L₁' * h) * (r * Real.exp (r ^ 2)) := by ring
  rw [hbd_rhs, hL₁h, mul_one] at hbd
  have hupper : 2 * (r + h) * Real.exp ((r + h) ^ 2) ≤ L₀' * h + 4 * r * Real.exp (r ^ 2) := by
    linarith
  have hL₀h_le : L₀' * h ≤ L₀' * h * (r * Real.exp (r ^ 2)) := by
    have hrexp : 1 ≤ r * Real.exp (r ^ 2) :=
      one_le_mul_of_one_le_of_one_le hr1 (Real.one_le_exp (sq_nonneg r))
    exact le_mul_of_one_le_right (by positivity) hrexp
  have h2rh : L₀' * h + 4 ≤ 2 * r * h := by
    have hmul := mul_le_mul_of_nonneg_right hr2 hh_pos.le
    calc L₀' * h + 4 = (L₁' * h) * (L₀' * h + 4) := by rw [hL₁h, one_mul]
      _ = 2 * (L₁' * (L₀' * h + 4) / 2 * h) := by ring
      _ ≤ 2 * (r * h) := by linarith
      _ = 2 * r * h := by ring
  have hexp_2rh : L₀' * h + 4 < Real.exp (2 * r * h) := by
    linarith [Real.add_one_le_exp (2 * r * h)]
  have hlower : (L₀' * h + 4) * (r * Real.exp (r ^ 2)) <
      2 * (r + h) * Real.exp ((r + h) ^ 2) := by
    have hexp_split : Real.exp (r ^ 2) * Real.exp (2 * r * h) ≤ Real.exp ((r + h) ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg h])
    have hr_exp_pos : 0 < r * Real.exp (r ^ 2) := mul_pos hr_pos (Real.exp_pos _)
    calc (L₀' * h + 4) * (r * Real.exp (r ^ 2))
        < Real.exp (2 * r * h) * (r * Real.exp (r ^ 2)) :=
          mul_lt_mul_of_pos_right hexp_2rh hr_exp_pos
      _ = r * (Real.exp (r ^ 2) * Real.exp (2 * r * h)) := by ring
      _ ≤ r * Real.exp ((r + h) ^ 2) := mul_le_mul_of_nonneg_left hexp_split hr_pos.le
      _ ≤ 2 * (r + h) * Real.exp ((r + h) ^ 2) := by
          have : r ≤ 2 * (r + h) := by linarith
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  linarith

end SuperExponential

end Witnesses

end Optimization
