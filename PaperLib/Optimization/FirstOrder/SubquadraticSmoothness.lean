module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Optimization.FirstOrder.RelaxedSmoothness
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Analysis.Variational.MoreauDecomposition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.Calculus.Gradient

/-!
# Generalized Ball-Smoothness, Subquadratic Moduli, and Convex Cocoercivity

Coordinate-free Hilbert-space theory of generalized $\ell$-smoothness (`IsBallLSmooth`),
subquadratic growth moduli (`IsSubquadraticModulus`), gradient self-bounding, and local-to-global
convex cocoercivity, without finite-dimensionality assumptions:

- Core predicate `Optimization.IsBallLSmooth ℓ f` requiring `ℓ` to be continuous, monotone, and
  strictly positive on `[0, ∞)`, `f` to be everywhere Fréchet differentiable, and `∇ f` to be
  `ℓ (‖∇ f w‖ + C)`-Lipschitz on `Metric.closedBall w (C / ℓ (‖∇ f w‖ + C))` for every `w` and
  `C > 0`.
- Complete API, continuity of `f` and `∇ f`, parameter monotonicity, invariances under constant
  shifts, translations, and linear isometry equivalences, and equivalence with the open-ball
  formulation (`Optimization.isBallLSmooth_iff_openBall`).
- Local smoothness and quadratic descent on `G`-balls (`IsBallLSmooth.lipschitz_on_closedBall`,
  `IsBallLSmooth.apply_le_add_inner_add_div_norm_sq`), and the self-bounding gradient inequality
  `‖∇ f w‖ ^ 2 ≤ 2 * ℓ (2 * ‖∇ f w‖) * (f w - fStar)`.
- Subquadratic growth moduli `Optimization.IsSubquadraticModulus ℓ` (`ℓ u / u ^ 2 → 0`) and the
  bounded gradient sublevel supremum `Optimization.gradSublevelSup ℓ H`.
- Bridges from global Lipschitz-gradient smoothness (`TauCeti.HasLipschitzGrad`) and nonconvex
  local `(L₀, L₁)`-smoothness (`Optimization.IsLocalL0L1Smooth`) to `Optimization.IsBallLSmooth`.
- Convexity bridges: global Lipschitz gradient on bounded-gradient convex sets
  (`IsBallLSmooth.lipschitz_on_convex`) and generalized Bregman cocoercivity
  (`IsBallLSmooth.bregman_cocoercive_of_convex`) via Moreau–Yosida regularization and Dini's
  theorem on `[0, 1]`.
- Concrete non-vacuity and sharpness witnesses.

## Main declarations

- **Core definition & open-ball equivalence**: `Optimization.IsBallLSmooth`,
  `Optimization.isBallLSmooth_def`, `Optimization.isBallLSmooth_iff`,
  `Optimization.isBallLSmooth_iff_openBall`.
- **Local descent & self-bounding**: `Optimization.IsBallLSmooth.lipschitz_on_closedBall`,
  `Optimization.IsBallLSmooth.apply_le_add_inner_add_div_norm_sq`,
  `Optimization.IsBallLSmooth.norm_gradient_sq_le_two_mul_sub`.
- **Subquadratic moduli**: `Optimization.IsSubquadraticModulus`,
  `Optimization.isSubquadraticModulus_def`, `Optimization.isSubquadraticModulus_iff`,
  `Optimization.IsSubquadraticModulus.bddAbove_gradSublevel`, `Optimization.gradSublevelSup`,
  `Optimization.gradSublevelSup_nonneg`, `Optimization.le_gradSublevelSup`.
- **Smoothness bridges**: `Optimization.isBallLSmooth_const_of_hasLipschitzGrad`,
  `Optimization.isBallLSmooth_of_hasLipschitzGrad`,
  `Optimization.IsLocalL0L1Smooth.isBallLSmooth_affine`,
  `Optimization.IsLocalL0L1Smooth.isBallLSmooth`.
- **Convexity bridges**: `Optimization.IsBallLSmooth.lipschitz_on_convex`,
  `Optimization.IsBallLSmooth.bregman_cocoercive_of_convex`.
- **Witnesses**: `Optimization.isBallLSmooth_half_norm_sq`,
  `Optimization.isSubquadraticModulus_affine`, `Optimization.not_isSubquadraticModulus_sq`.

## References

* Qi He, Peiran Yu, Ziyi Chen, Heng Huang, *Revisiting Convergence: Shuffling Complexity Beyond
  Lipschitz Smoothness*, arXiv:2507.08913 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace Topology

namespace Optimization

/-! ### Core definition, open-ball equivalence, regularity, and invariances -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Generalized $\ell$-smoothness (`IsBallLSmooth`).** A function `f : E → ℝ` on a real Hilbert
space is `ℓ`-smooth if `ℓ` is continuous, monotone, and strictly positive on `[0, ∞)`, `f` is
everywhere Fréchet differentiable, and for every `w : E` and `C > 0`, `∇ f` is
`ℓ (‖∇ f w‖ + C)`-Lipschitz on `Metric.closedBall w (C / ℓ (‖∇ f w‖ + C))`. -/
def IsBallLSmooth (ℓ : ℝ → ℝ) (f : E → ℝ) : Prop :=
  ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
    Differentiable ℝ f ∧
    ∀ w : E, ∀ C > 0,
      ∀ w₁ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)),
      ∀ w₂ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)),
      ‖gradient f w₁ - gradient f w₂‖ ≤ ℓ (‖gradient f w‖ + C) * ‖w₁ - w₂‖

/-- Definitional unfolding of `Optimization.IsBallLSmooth`. -/
theorem isBallLSmooth_def (ℓ : ℝ → ℝ) (f : E → ℝ) :
    IsBallLSmooth ℓ f =
      (ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
        Differentiable ℝ f ∧
        ∀ w : E, ∀ C > 0,
          ∀ w₁ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)),
          ∀ w₂ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)),
          ‖gradient f w₁ - gradient f w₂‖ ≤ ℓ (‖gradient f w‖ + C) * ‖w₁ - w₂‖) := by rfl

/-- Characterization of `Optimization.IsBallLSmooth`. -/
@[simp, grind =]
theorem isBallLSmooth_iff (ℓ : ℝ → ℝ) (f : E → ℝ) :
    IsBallLSmooth ℓ f ↔
      ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
        Differentiable ℝ f ∧
        ∀ w : E, ∀ C > 0,
          ∀ w₁ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)),
          ∀ w₂ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)),
          ‖gradient f w₁ - gradient f w₂‖ ≤ ℓ (‖gradient f w‖ + C) * ‖w₁ - w₂‖ := Iff.rfl

namespace IsBallLSmooth

variable {ℓ ℓ' : ℝ → ℝ} {f : E → ℝ}

/-- Continuity of the smoothness modulus `ℓ` on `[0, ∞)`. -/
theorem continuousOn (h : IsBallLSmooth ℓ f) : ContinuousOn ℓ (Set.Ici 0) :=
  (isBallLSmooth_iff ℓ f).1 h |>.1

/-- Monotonicity of the smoothness modulus `ℓ` on `[0, ∞)`. -/
theorem monotoneOn (h : IsBallLSmooth ℓ f) : MonotoneOn ℓ (Set.Ici 0) :=
  (isBallLSmooth_iff ℓ f).1 h |>.2.1

/-- Strict positivity of the smoothness modulus `ℓ` on `[0, ∞)`. -/
theorem pos (h : IsBallLSmooth ℓ f) {u : ℝ} (hu : 0 ≤ u) : 0 < ℓ u :=
  (isBallLSmooth_iff ℓ f).1 h |>.2.2.1 u hu

/-- Everywhere Fréchet differentiability of `f`. -/
theorem differentiable (h : IsBallLSmooth ℓ f) : Differentiable ℝ f :=
  (isBallLSmooth_iff ℓ f).1 h |>.2.2.2.1

/-- Local Lipschitz gradient bound on `Metric.closedBall w (C / ℓ (‖∇ f w‖ + C))`. -/
theorem lipschitz_closedBall (h : IsBallLSmooth ℓ f) (w : E) {C : ℝ} (hC : 0 < C)
    {w₁ w₂ : E}
    (hw₁ : w₁ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)))
    (hw₂ : w₂ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C))) :
    ‖gradient f w₁ - gradient f w₂‖ ≤ ℓ (‖gradient f w‖ + C) * ‖w₁ - w₂‖ :=
  ((isBallLSmooth_iff ℓ f).1 h).2.2.2.2 w C hC w₁ hw₁ w₂ hw₂

/-- Every `ℓ`-smooth function is continuous. -/
theorem continuous (h : IsBallLSmooth ℓ f) : Continuous f :=
  h.differentiable.continuous

/-- The gradient of an `ℓ`-smooth function on any real Hilbert space is continuous. -/
theorem continuous_gradient (h : IsBallLSmooth ℓ f) : Continuous (gradient f) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  set L : ℝ := ℓ (‖gradient f w‖ + 1)
  have hL : 0 < L := h.pos (by positivity)
  have hr : 0 < 1 / L := one_div_pos.2 hL
  refine ⟨min (1 / L) (ε / L), lt_min hr (div_pos hε hL), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy_ball : y ∈ Metric.closedBall w (1 / L) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy.le.trans (min_le_left _ _)
  have hw_ball : w ∈ Metric.closedBall w (1 / L) :=
    Metric.mem_closedBall_self hr.le
  have hlip := h.lipschitz_closedBall w zero_lt_one hy_ball hw_ball
  calc ‖gradient f y - gradient f w‖
      ≤ L * ‖y - w‖ := hlip
    _ < L * (ε / L) := mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Monotonicity of `IsBallLSmooth` under pointwise domination `ℓ ≤ ℓ'` on `[0, ∞)`. -/
theorem mono (h : IsBallLSmooth ℓ f) (hcont : ContinuousOn ℓ' (Set.Ici 0))
    (hmono : MonotoneOn ℓ' (Set.Ici 0)) (hle : ∀ u, 0 ≤ u → ℓ u ≤ ℓ' u) :
    IsBallLSmooth ℓ' f := by
  rw [isBallLSmooth_iff]
  refine ⟨hcont, hmono, fun u hu ↦ (h.pos hu).trans_le (hle u hu), h.differentiable,
    fun w C hC w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hu : 0 ≤ ‖gradient f w‖ + C := by positivity
  have hℓpos : 0 < ℓ (‖gradient f w‖ + C) := h.pos hu
  have hℓle : ℓ (‖gradient f w‖ + C) ≤ ℓ' (‖gradient f w‖ + C) := hle _ hu
  have hrad : C / ℓ' (‖gradient f w‖ + C) ≤ C / ℓ (‖gradient f w‖ + C) :=
    div_le_div_of_nonneg_left hC.le hℓpos hℓle
  have hw₁' : w₁ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)) :=
    Metric.closedBall_subset_closedBall hrad hw₁
  have hw₂' : w₂ ∈ Metric.closedBall w (C / ℓ (‖gradient f w‖ + C)) :=
    Metric.closedBall_subset_closedBall hrad hw₂
  exact (h.lipschitz_closedBall w hC hw₁' hw₂').trans
    (mul_le_mul_of_nonneg_right hℓle (norm_nonneg _))

/-- Constant-shift invariance of `IsBallLSmooth`. -/
theorem add_const (h : IsBallLSmooth ℓ f) (c : ℝ) :
    IsBallLSmooth ℓ (fun x ↦ f x + c) := by
  have hgrad : ∀ u : E, gradient (fun x ↦ f x + c) u = gradient f u := fun u ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((h.differentiable u).hasGradientAt.hasFDerivAt.add_const c)).gradient
  rw [isBallLSmooth_iff]
  refine ⟨h.continuousOn, h.monotoneOn, fun _ hu ↦ h.pos hu, h.differentiable.add_const c,
    fun w C hC w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  simp only [hgrad] at hw₁ hw₂ ⊢
  exact h.lipschitz_closedBall w hC hw₁ hw₂

/-- Translation invariance of `IsBallLSmooth`. -/
theorem comp_add_right (h : IsBallLSmooth ℓ f) (a : E) :
    IsBallLSmooth ℓ (fun x ↦ f (x + a)) := by
  have hgrad : ∀ u : E, gradient (fun x ↦ f (x + a)) u = gradient f (u + a) := fun u ↦ by
    have hfd := ((h.differentiable (u + a)).hasGradientAt.hasFDerivAt).comp u
      ((hasFDerivAt_id u).add_const a)
    exact (hasGradientAt_iff_hasFDerivAt.2 (by simpa [Function.comp_def] using hfd)).gradient
  rw [isBallLSmooth_iff]
  refine ⟨h.continuousOn, h.monotoneOn, fun _ hu ↦ h.pos hu,
    h.differentiable.comp (differentiable_id.add_const a), fun w C hC w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  simp only [hgrad] at hw₁ hw₂ ⊢
  have hw₁' : w₁ + a ∈ Metric.closedBall (w + a) (C / ℓ (‖gradient f (w + a)‖ + C)) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub] using hw₁
  have hw₂' : w₂ + a ∈ Metric.closedBall (w + a) (C / ℓ (‖gradient f (w + a)‖ + C)) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub] using hw₂
  have hres := h.lipschitz_closedBall (w + a) hC hw₁' hw₂'
  simpa only [add_sub_add_right_eq_sub] using hres

/-- Linear-isometry invariance of `IsBallLSmooth`. -/
theorem comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (h : IsBallLSmooth ℓ f) (e : F ≃ₗᵢ[ℝ] E) :
    IsBallLSmooth ℓ (f ∘ e) := by
  have hgrad : ∀ u : F, gradient (f ∘ e) u = e.symm (gradient f (e u)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right e f
  rw [isBallLSmooth_iff]
  refine ⟨h.continuousOn, h.monotoneOn, fun _ hu ↦ h.pos hu,
    h.differentiable.comp e.toContinuousLinearEquiv.differentiable,
    fun w C hC w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  simp only [hgrad, LinearIsometryEquiv.norm_map] at hw₁ hw₂ ⊢
  have hw₁' : e w₁ ∈ Metric.closedBall (e w) (C / ℓ (‖gradient f (e w)‖ + C)) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, e.norm_map] using hw₁
  have hw₂' : e w₂ ∈ Metric.closedBall (e w) (C / ℓ (‖gradient f (e w)‖ + C)) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, e.norm_map] using hw₂
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hres := h.lipschitz_closedBall (e w) hC hw₁' hw₂'
  simpa only [← map_sub, e.norm_map] using hres

end IsBallLSmooth

/-- Equivalence between `Optimization.IsBallLSmooth` and its open-ball (`Metric.ball`)
formulation. -/
theorem isBallLSmooth_iff_openBall (ℓ : ℝ → ℝ) (f : E → ℝ) :
    IsBallLSmooth ℓ f ↔
      ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
        Differentiable ℝ f ∧
        ∀ w : E, ∀ C > 0,
          ∀ w₁ ∈ Metric.ball w (C / ℓ (‖gradient f w‖ + C)),
          ∀ w₂ ∈ Metric.ball w (C / ℓ (‖gradient f w‖ + C)),
          ‖gradient f w₁ - gradient f w₂‖ ≤ ℓ (‖gradient f w‖ + C) * ‖w₁ - w₂‖ := by
  rw [isBallLSmooth_iff]
  refine ⟨fun ⟨hc, hm, hp, hd, hcb⟩ ↦
      ⟨hc, hm, hp, hd, fun w C hC w₁ hw₁ w₂ hw₂ ↦
        hcb w C hC w₁ (Metric.ball_subset_closedBall hw₁) w₂ (Metric.ball_subset_closedBall hw₂)⟩,
    fun ⟨hc, hm, hp, hd, hb⟩ ↦ ⟨hc, hm, hp, hd, fun w C hC w₁ hw₁ w₂ hw₂ ↦ ?_⟩⟩
  have hcont : Continuous (gradient f) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    set L : ℝ := ℓ (‖gradient f x‖ + 1)
    have hL : 0 < L := hp _ (by positivity)
    have hr : 0 < 1 / L := one_div_pos.2 hL
    refine ⟨min (1 / L) (ε / L), lt_min hr (div_pos hε hL), fun {y} hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hy_ball : y ∈ Metric.ball x (1 / L) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hy.trans_le (min_le_left _ _)
    have hx_ball : x ∈ Metric.ball x (1 / L) := Metric.mem_ball_self hr
    have hlip := hb x 1 zero_lt_one y hy_ball x hx_ball
    calc ‖gradient f y - gradient f x‖
        ≤ L * ‖y - x‖ := hlip
      _ < L * (ε / L) := mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  set L : ℝ := ℓ (‖gradient f w‖ + C)
  have hL : 0 < L := hp _ (by positivity)
  have hr : 0 < C / L := div_pos hC hL
  let γ₁ : ℝ → E := fun t ↦ w + t • (w₁ - w)
  let γ₂ : ℝ → E := fun t ↦ w + t • (w₂ - w)
  have hmem₁ : ∀ t ∈ Ioo (0 : ℝ) 1, γ₁ t ∈ Metric.ball w (C / L) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [γ₁, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw₁
    calc t * ‖w₁ - w‖ ≤ t * (C / L) := mul_le_mul_of_nonneg_left hw₁ ht.1.le
      _ < 1 * (C / L) := mul_lt_mul_of_pos_right ht.2 hr
      _ = C / L := one_mul _
  have hmem₂ : ∀ t ∈ Ioo (0 : ℝ) 1, γ₂ t ∈ Metric.ball w (C / L) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [γ₂, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw₂
    calc t * ‖w₂ - w‖ ≤ t * (C / L) := mul_le_mul_of_nonneg_left hw₂ ht.1.le
      _ < 1 * (C / L) := mul_lt_mul_of_pos_right ht.2 hr
      _ = C / L := one_mul _
  have hγ₁_cont : Continuous γ₁ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ₂_cont : Continuous γ₂ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ₁_lim : Tendsto γ₁ (𝓝[<] (1 : ℝ)) (𝓝 w₁) := by
    have h1 : γ₁ 1 = w₁ := by simp [γ₁]
    simpa [h1] using (hγ₁_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hγ₂_lim : Tendsto γ₂ (𝓝[<] (1 : ℝ)) (𝓝 w₂) := by
    have h1 : γ₂ 1 = w₂ := by simp [γ₂]
    simpa [h1] using (hγ₂_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hLHS : Tendsto (fun t ↦ ‖gradient f (γ₁ t) - gradient f (γ₂ t)‖) (𝓝[<] (1 : ℝ))
      (𝓝 ‖gradient f w₁ - gradient f w₂‖) :=
    ((hcont.tendsto w₁).comp hγ₁_lim).sub ((hcont.tendsto w₂).comp hγ₂_lim) |>.norm
  have hRHS : Tendsto (fun t ↦ L * ‖γ₁ t - γ₂ t‖) (𝓝[<] (1 : ℝ)) (𝓝 (L * ‖w₁ - w₂‖)) :=
    tendsto_const_nhds.mul (hγ₁_lim.sub hγ₂_lim).norm
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      ‖gradient f (γ₁ t) - gradient f (γ₂ t)‖ ≤ L * ‖γ₁ t - γ₂ t‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact hb w C hC (γ₁ t) (hmem₁ t ht) (γ₂ t) (hmem₂ t ht)
  exact le_of_tendsto_of_tendsto hLHS hRHS hev

end CoreDefinitions

/-! ### Local smoothness, quadratic descent on `G`-balls, and self-bounding -/

section LocalDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsBallLSmooth

variable {ℓ : ℝ → ℝ} {f : E → ℝ}

/-- Local gradient Lipschitz bound on the `G`-ball `Metric.closedBall w (G / ℓ (2 * G))` whenever
`‖∇ f w‖ ≤ G` (valid for all `G ≥ 0`, including `G = 0`). -/
theorem lipschitz_on_closedBall (h : IsBallLSmooth ℓ f) {w : E} {G : ℝ}
    (hw : ‖gradient f w‖ ≤ G) {w₁ w₂ : E}
    (hw₁ : w₁ ∈ Metric.closedBall w (G / ℓ (2 * G)))
    (hw₂ : w₂ ∈ Metric.closedBall w (G / ℓ (2 * G))) :
    ‖gradient f w₁ - gradient f w₂‖ ≤ ℓ (2 * G) * ‖w₁ - w₂‖ := by
  have hG : 0 ≤ G := (norm_nonneg _).trans hw
  rcases hG.eq_or_lt with rfl | hG_pos
  · simp only [mul_zero, zero_div, Metric.mem_closedBall, dist_eq_norm] at hw₁ hw₂
    have h1 : w₁ = w := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hw₁ (norm_nonneg _)))
    have h2 : w₂ = w := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hw₂ (norm_nonneg _)))
    simp [h1, h2]
  · have hu : ‖gradient f w‖ + G ≤ 2 * G := by linarith
    have hmono : ℓ (‖gradient f w‖ + G) ≤ ℓ (2 * G) :=
      h.monotoneOn (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) hu
    have hpos : 0 < ℓ (‖gradient f w‖ + G) := h.pos (by positivity)
    have hrad : G / ℓ (2 * G) ≤ G / ℓ (‖gradient f w‖ + G) :=
      div_le_div_of_nonneg_left hG hpos hmono
    have hlip := h.lipschitz_closedBall w hG_pos
      (Metric.closedBall_subset_closedBall hrad hw₁)
      (Metric.closedBall_subset_closedBall hrad hw₂)
    exact hlip.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))

private lemma abs_sub_sub_inner_le_of_lipschitz_ball {f : E → ℝ} (hdiff : Differentiable ℝ f)
    (hcont_g : Continuous (gradient f)) {w : E} {r L : ℝ}
    (hlip : ∀ u ∈ Metric.closedBall w r, ∀ v ∈ Metric.closedBall w r,
      ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    {w₁ w₂ : E} (hw₁ : w₁ ∈ Metric.closedBall w r) (hw₂ : w₂ ∈ Metric.closedBall w r) :
    |f w₁ - f w₂ - ⟪gradient f w₂, w₁ - w₂⟫_ℝ| ≤ L / 2 * ‖w₁ - w₂‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ w₂ + t • (w₁ - w₂)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), w₁ - w₂⟫_ℝ t :=
    fun t ↦ by
      have hγ : HasDerivAt γ (w₁ - w₂) t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const (w₁ - w₂)).const_add w₂
      have hcomp := (hdiff (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hcont_γ : Continuous (fun t : ℝ ↦ gradient f (γ t)) :=
    hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (γ t), w₁ - w₂⟫_ℝ) volume 0 1 :=
    (hcont_γ.inner continuous_const).intervalIntegrable 0 1
  have hftc : f w₁ - f w₂ - ⟪gradient f w₂, w₁ - w₂⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f w₂, w₁ - w₂⟫_ℝ := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_g
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const, hsub]
    simp [γ]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖⟪gradient f (γ t) - gradient f w₂, w₁ - w₂⟫_ℝ‖ ≤ (L * ‖w₁ - w₂‖ ^ 2) * t :=
    fun t ht ↦ by
      have hmem_t : γ t ∈ Metric.closedBall w r := by
        have heq : γ t = (1 - t) • w₂ + t • w₁ := by simp only [γ]; module
        rw [heq]
        exact (convex_closedBall w r) hw₂ hw₁ (sub_nonneg.2 ht.2) ht.1 (by ring)
      have hgrad_t := hlip (γ t) hmem_t w₂ hw₂
      have hnorm_seg : ‖γ t - w₂‖ = t * ‖w₁ - w₂‖ := by
        simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [hnorm_seg] at hgrad_t
      rw [Real.norm_eq_abs]
      calc |⟪gradient f (γ t) - gradient f w₂, w₁ - w₂⟫_ℝ|
          ≤ ‖gradient f (γ t) - gradient f w₂‖ * ‖w₁ - w₂‖ := abs_real_inner_le_norm _ _
        _ ≤ (L * (t * ‖w₁ - w₂‖)) * ‖w₁ - w₂‖ :=
            mul_le_mul_of_nonneg_right hgrad_t (norm_nonneg _)
        _ = (L * ‖w₁ - w₂‖ ^ 2) * t := by ring
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ ‖⟪gradient f (γ t) - gradient f w₂, w₁ - w₂⟫_ℝ‖) volume 0 1 :=
    ((hcont_γ.sub continuous_const).inner continuous_const).norm.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (L * ‖w₁ - w₂‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_diff hint_rhs hpt
  rw [intervalIntegral.integral_const_mul, integral_id] at hmono
  have hrhs_eq :
      (L * ‖w₁ - w₂‖ ^ 2) * ((1 ^ 2 - 0 ^ 2) / 2) = L / 2 * ‖w₁ - w₂‖ ^ 2 := by ring
  rw [hrhs_eq] at hmono
  rw [← Real.norm_eq_abs, hftc]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans hmono

/-- Two-sided local quadratic Taylor bound on `Metric.closedBall w (G / ℓ (2 * G))` whenever
`‖∇ f w‖ ≤ G`. -/
theorem abs_sub_sub_inner_le (h : IsBallLSmooth ℓ f) {w : E} {G : ℝ}
    (hw : ‖gradient f w‖ ≤ G) {w₁ w₂ : E}
    (hw₁ : w₁ ∈ Metric.closedBall w (G / ℓ (2 * G)))
    (hw₂ : w₂ ∈ Metric.closedBall w (G / ℓ (2 * G))) :
    |f w₁ - f w₂ - ⟪gradient f w₂, w₁ - w₂⟫_ℝ| ≤ ℓ (2 * G) / 2 * ‖w₁ - w₂‖ ^ 2 :=
  abs_sub_sub_inner_le_of_lipschitz_ball h.differentiable h.continuous_gradient
    (fun _ hu _ hv ↦ h.lipschitz_on_closedBall hw hu hv) hw₁ hw₂

/-- Local quadratic descent inequality on `Metric.closedBall w (G / ℓ (2 * G))` whenever
`‖∇ f w‖ ≤ G`. -/
theorem apply_le_add_inner_add_div_norm_sq (h : IsBallLSmooth ℓ f) {w : E} {G : ℝ}
    (hw : ‖gradient f w‖ ≤ G) {w₁ w₂ : E}
    (hw₁ : w₁ ∈ Metric.closedBall w (G / ℓ (2 * G)))
    (hw₂ : w₂ ∈ Metric.closedBall w (G / ℓ (2 * G))) :
    f w₁ ≤ f w₂ + ⟪gradient f w₂, w₁ - w₂⟫_ℝ + ℓ (2 * G) / 2 * ‖w₁ - w₂‖ ^ 2 := by
  linarith [(abs_le.1 (h.abs_sub_sub_inner_le hw hw₁ hw₂)).2]

/-- **Self-bounding gradient inequality:** if `f` is `ℓ`-smooth and bounded below by `fStar`, then
`‖∇ f w‖ ^ 2 ≤ 2 * ℓ (2 * ‖∇ f w‖) * (f w - fStar)` for every `w : E`. -/
theorem norm_gradient_sq_le_two_mul_sub (h : IsBallLSmooth ℓ f) {fStar : ℝ}
    (hlow : ∀ x : E, fStar ≤ f x) (w : E) :
    ‖gradient f w‖ ^ 2 ≤ 2 * ℓ (2 * ‖gradient f w‖) * (f w - fStar) := by
  set G : ℝ := ‖gradient f w‖
  set L : ℝ := ℓ (2 * G)
  have hG : 0 ≤ G := norm_nonneg _
  have hL : 0 < L := h.pos (by positivity)
  set w' : E := w - L⁻¹ • gradient f w
  have hw'_mem : w' ∈ Metric.closedBall w (G / L) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : w' - w = -(L⁻¹ • gradient f w) := by simp [w']
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), inv_mul_eq_div]
  have hw_mem : w ∈ Metric.closedBall w (G / L) :=
    Metric.mem_closedBall_self (div_nonneg hG hL.le)
  have hdesc := h.apply_le_add_inner_add_div_norm_sq (G := G) le_rfl hw'_mem hw_mem
  have hlow' := hlow w'
  have hsub : w' - w = -(L⁻¹ • gradient f w) := by simp [w']
  have hinner : ⟪gradient f w, w' - w⟫_ℝ = -(L⁻¹ * G ^ 2) := by
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_sq : ‖w' - w‖ ^ 2 = (L⁻¹) ^ 2 * G ^ 2 := by
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow]
  rw [hinner, hnorm_sq] at hdesc
  have hmul := mul_le_mul_of_nonneg_left (hlow'.trans hdesc) (by positivity : 0 ≤ 2 * L)
  have hL_ne : L ≠ 0 := hL.ne'
  have halg : 2 * L * (f w + -(L⁻¹ * G ^ 2) + L / 2 * ((L⁻¹) ^ 2 * G ^ 2)) =
      2 * L * f w - G ^ 2 := by
    field_simp
    ring
  rw [halg] at hmul
  linarith

end IsBallLSmooth

end LocalDescent

/-! ### Subquadratic growth moduli and gradient sublevel bounds -/

section SubquadraticModuli

/-- **Subquadratic growth modulus.** A function `ℓ : ℝ → ℝ` is a subquadratic modulus if it is
continuous, monotone, and strictly positive on `[0, ∞)` and satisfies `ℓ u / u ^ 2 → 0` as
`u → ∞`. -/
def IsSubquadraticModulus (ℓ : ℝ → ℝ) : Prop :=
  ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
    Filter.Tendsto (fun u ↦ ℓ u / u ^ 2) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `Optimization.IsSubquadraticModulus`. -/
theorem isSubquadraticModulus_def (ℓ : ℝ → ℝ) :
    IsSubquadraticModulus ℓ =
      (ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
        Filter.Tendsto (fun u ↦ ℓ u / u ^ 2) Filter.atTop (𝓝 0)) := by rfl

/-- Characterization of `Optimization.IsSubquadraticModulus`. -/
@[simp, grind =]
theorem isSubquadraticModulus_iff (ℓ : ℝ → ℝ) :
    IsSubquadraticModulus ℓ ↔
      ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
        Filter.Tendsto (fun u ↦ ℓ u / u ^ 2) Filter.atTop (𝓝 0) := Iff.rfl

namespace IsSubquadraticModulus

variable {ℓ : ℝ → ℝ}

/-- Continuity of a subquadratic modulus on `[0, ∞)`. -/
theorem continuousOn (h : IsSubquadraticModulus ℓ) : ContinuousOn ℓ (Set.Ici 0) :=
  (isSubquadraticModulus_iff ℓ).1 h |>.1

/-- Monotonicity of a subquadratic modulus on `[0, ∞)`. -/
theorem monotoneOn (h : IsSubquadraticModulus ℓ) : MonotoneOn ℓ (Set.Ici 0) :=
  (isSubquadraticModulus_iff ℓ).1 h |>.2.1

/-- Strict positivity of a subquadratic modulus on `[0, ∞)`. -/
theorem pos (h : IsSubquadraticModulus ℓ) {u : ℝ} (hu : 0 ≤ u) : 0 < ℓ u :=
  (isSubquadraticModulus_iff ℓ).1 h |>.2.2.1 u hu

/-- Subquadratic asymptotic decay `ℓ u / u ^ 2 → 0` as `u → ∞`. -/
theorem tendsto_div_sq (h : IsSubquadraticModulus ℓ) :
    Filter.Tendsto (fun u ↦ ℓ u / u ^ 2) Filter.atTop (𝓝 0) :=
  (isSubquadraticModulus_iff ℓ).1 h |>.2.2.2

/-- For any subquadratic modulus `ℓ` and any gap `H : ℝ`, the gradient-sublevel set
`{u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * ℓ (2 * u) * H}` is bounded above. -/
theorem bddAbove_gradSublevel (h : IsSubquadraticModulus ℓ) (H : ℝ) :
    BddAbove {u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * ℓ (2 * u) * H} := by
  by_cases hH : H ≤ 0
  · refine ⟨0, fun u hu ↦ ?_⟩
    have hpos : 0 < ℓ (2 * u) := h.pos (by linarith [hu.1])
    have hrhs : 2 * ℓ (2 * u) * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hH
    have hsq : u ^ 2 ≤ 0 := hu.2.trans hrhs
    have hu0 : u = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg u))
    exact hu0.le
  · push Not at hH
    have heps : 0 < 1 / (8 * H) := by positivity
    have htend : Filter.Tendsto (fun u : ℝ ↦ ℓ (2 * u) / (2 * u) ^ 2) Filter.atTop (𝓝 0) :=
      h.tendsto_div_sq.comp (Filter.tendsto_id.const_mul_atTop zero_lt_two)
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 (htend.eventually (Iio_mem_nhds heps))
    refine ⟨max 1 R, fun u hu ↦ ?_⟩
    by_contra! hgt
    have hRu : R ≤ u := (le_max_right 1 R).trans hgt.le
    have hu_pos : 0 < u := (zero_lt_one.trans_le (le_max_left 1 R)).trans hgt
    have hlt := hR u hRu
    have h2u_pos : 0 < (2 * u) ^ 2 := by positivity
    have hdiv : ℓ (2 * u) < 1 / (8 * H) * (2 * u) ^ 2 := (div_lt_iff₀ h2u_pos).1 hlt
    have hmul : 2 * ℓ (2 * u) * H < 2 * (1 / (8 * H) * (2 * u) ^ 2) * H := by
      gcongr
    have halg : 2 * (1 / (8 * H) * (2 * u) ^ 2) * H = u ^ 2 := by
      have hH_ne : H ≠ 0 := hH.ne'
      field_simp
      ring
    linarith [hu.2, hmul, halg]

end IsSubquadraticModulus

/-- Supremum of the gradient-sublevel set `{u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * ℓ (2 * u) * H}`
induced by the self-bounding inequality at suboptimality gap `H`. -/
noncomputable def gradSublevelSup (ℓ : ℝ → ℝ) (H : ℝ) : ℝ :=
  sSup {u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * ℓ (2 * u) * H}

/-- Definitional unfolding of `Optimization.gradSublevelSup`. -/
theorem gradSublevelSup_def (ℓ : ℝ → ℝ) (H : ℝ) :
    gradSublevelSup ℓ H = sSup {u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * ℓ (2 * u) * H} := by rfl

/-- The gradient-sublevel supremum `gradSublevelSup ℓ H` is always nonnegative. -/
theorem gradSublevelSup_nonneg (ℓ : ℝ → ℝ) (H : ℝ) : 0 ≤ gradSublevelSup ℓ H := by
  rw [gradSublevelSup_def]
  set S : Set ℝ := {u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * ℓ (2 * u) * H}
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · obtain ⟨u, hu⟩ := hne
      exact hu.1.trans (le_csSup hbdd hu)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

/-- Every nonnegative `u` satisfying `u ^ 2 ≤ 2 * ℓ (2 * u) * H` is bounded above by
`gradSublevelSup ℓ H` when `ℓ` is a subquadratic modulus. -/
theorem le_gradSublevelSup {ℓ : ℝ → ℝ} (h : IsSubquadraticModulus ℓ) {H u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ^ 2 ≤ 2 * ℓ (2 * u) * H) :
    u ≤ gradSublevelSup ℓ H :=
  le_csSup (h.bddAbove_gradSublevel H) ⟨hu0, hu⟩

/-- Monotonicity of `gradSublevelSup ℓ H` in `H` when `ℓ` is a subquadratic modulus and
`0 ≤ H₁ ≤ H₂`. -/
theorem gradSublevelSup_mono {ℓ : ℝ → ℝ} (h : IsSubquadraticModulus ℓ) {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁)
    (hH : H₁ ≤ H₂) :
    gradSublevelSup ℓ H₁ ≤ gradSublevelSup ℓ H₂ := by
  refine csSup_le
    ⟨0, le_rfl, by simpa using mul_nonneg (mul_nonneg zero_le_two (h.pos le_rfl).le) hH₁⟩
    fun u hu ↦ ?_
  have hpos : 0 < ℓ (2 * u) := h.pos (by linarith [hu.1])
  exact le_gradSublevelSup h hu.1 (hu.2.trans (by gcongr))

/-- **Sublevel gradient bound:** if `f` is `ℓ`-smooth with a subquadratic modulus `ℓ` and
`∀ x, fStar ≤ f x`, then `‖∇ f w‖ ≤ gradSublevelSup ℓ (f w - fStar)` for every `w : E`. -/
theorem IsBallLSmooth.norm_gradient_le_gradSublevelSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ℓ : ℝ → ℝ} {f : E → ℝ}
    (h : IsBallLSmooth ℓ f) (hsub : IsSubquadraticModulus ℓ) {fStar : ℝ}
    (hlow : ∀ x : E, fStar ≤ f x) (w : E) :
    ‖gradient f w‖ ≤ gradSublevelSup ℓ (f w - fStar) :=
  le_gradSublevelSup hsub (norm_nonneg _) (h.norm_gradient_sq_le_two_mul_sub hlow w)

end SubquadraticModuli

/-! ### Bridges from `HasLipschitzGrad` and `IsLocalL0L1Smooth` -/

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_eq_of_hasFDerivAt_innerSL {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    gradient f x = g x := by
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ E (g x)) x := by
    convert hd x using 1
    ext v
    simp
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

/-- Every `L`-smooth function (`TauCeti.HasLipschitzGrad L f g`) with `0 < L` is `ℓ`-smooth with
the constant modulus `fun _ ↦ L`. -/
theorem isBallLSmooth_const_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsBallLSmooth (fun _ ↦ L) f := by
  have hgrad : ∀ x : E, gradient f x = g x :=
    gradient_eq_of_hasFDerivAt_innerSL hsmooth.hasFDerivAt
  rw [isBallLSmooth_iff]
  refine ⟨continuousOn_const, monotoneOn_const, fun _ _ ↦ hL,
    fun x ↦ (hsmooth.hasFDerivAt x).differentiableAt, fun w C hC w₁ _ w₂ _ ↦ ?_⟩
  rw [hgrad w₁, hgrad w₂]
  exact hsmooth.lipschitz w₁ w₂

/-- Every `L`-smooth function (`TauCeti.HasLipschitzGrad L f g`, including `L = 0`) is `ℓ`-smooth
with the constant modulus `fun _ ↦ max L 1`. -/
theorem isBallLSmooth_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsBallLSmooth (fun _ ↦ max L 1) f :=
  isBallLSmooth_const_of_hasLipschitzGrad (lt_of_lt_of_le zero_lt_one (le_max_right L 1))
    (hsmooth.mono (le_max_left L 1))

/-- Every locally `(L₀, L₁)`-smooth function (`Optimization.IsLocalL0L1Smooth L₀ L₁ f`) is
`ℓ`-smooth with the affine modulus `u ↦ A + 2 * L₁ * u` for any `A > 0` satisfying
`3 / 2 * L₀ ≤ A`. -/
theorem IsLocalL0L1Smooth.isBallLSmooth_affine {L₀ L₁ A : ℝ} {f : E → ℝ}
    (h : IsLocalL0L1Smooth L₀ L₁ f) (hA_pos : 0 < A) (hA_ge : 3 / 2 * L₀ ≤ A) :
    IsBallLSmooth (fun u ↦ A + 2 * L₁ * u) f := by
  have hL₀ : 0 ≤ L₀ := h.nonneg_left
  have hL₁ : 0 ≤ L₁ := h.nonneg_right
  have hcont : ContinuousOn (fun u : ℝ ↦ A + 2 * L₁ * u) (Set.Ici 0) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hmono : MonotoneOn (fun u : ℝ ↦ A + 2 * L₁ * u) (Set.Ici 0) := fun u _ v _ huv ↦ by
    have h2L₁ : 0 ≤ 2 * L₁ := by positivity
    linarith [mul_le_mul_of_nonneg_left huv h2L₁]
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < A + 2 * L₁ * u := fun u hu ↦ by
    have hmul : 0 ≤ 2 * L₁ * u := by positivity
    linarith
  rw [isBallLSmooth_iff]
  refine ⟨hcont, hmono, hpos, h.differentiable, fun w C hC w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  set L : ℝ := A + 2 * L₁ * (‖gradient f w‖ + C)
  have hL_pos : 0 < L := hpos _ (by positivity)
  set r : ℝ := C / L
  have h2L₁r : 2 * L₁ * r ≤ 1 := by
    have hle : 2 * L₁ * C ≤ L := by
      have h1 : 0 ≤ A + 2 * L₁ * ‖gradient f w‖ := by positivity
      linarith
    calc 2 * L₁ * (C / L) = (2 * L₁ * C) / L := by ring
      _ ≤ L / L := div_le_div_of_nonneg_right hle hL_pos.le
      _ = 1 := div_self hL_pos.ne'
  have hL₁r : L₁ * r ≤ 1 / 2 := by linarith
  rw [Metric.mem_closedBall, dist_eq_norm] at hw₁ hw₂
  have hw₁_rad : L₁ * ‖w - w₁‖ ≤ 1 := by
    rw [norm_sub_rev]
    calc L₁ * ‖w₁ - w‖ ≤ L₁ * r := mul_le_mul_of_nonneg_left hw₁ hL₁
      _ ≤ 1 / 2 := hL₁r
      _ ≤ 1 := by norm_num
  have hw₁₂_rad : L₁ * ‖w₁ - w₂‖ ≤ 1 := by
    have htri : ‖w₁ - w₂‖ ≤ ‖w₁ - w‖ + ‖w₂ - w‖ := by
      simpa only [sub_add_sub_cancel, norm_sub_rev w₂ w] using norm_add_le (w₁ - w) (w - w₂)
    calc L₁ * ‖w₁ - w₂‖ ≤ L₁ * (r + r) := mul_le_mul_of_nonneg_left (by linarith) hL₁
      _ = 2 * L₁ * r := by ring
      _ ≤ 1 := h2L₁r
  have hgrad_w₁ := h.norm_gradient_sub_le hw₁_rad
  have hnorm_w₁ : ‖gradient f w₁‖ ≤ ‖gradient f w‖ + (L₀ + L₁ * ‖gradient f w‖) * r := by
    have htri : ‖gradient f w₁‖ ≤ ‖gradient f w‖ + ‖gradient f w - gradient f w₁‖ := by
      calc ‖gradient f w₁‖ = ‖gradient f w - (gradient f w - gradient f w₁)‖ := by
            congr 1; abel
        _ ≤ ‖gradient f w‖ + ‖gradient f w - gradient f w₁‖ := norm_sub_le _ _
    have hsub : ‖gradient f w - gradient f w₁‖ ≤ (L₀ + L₁ * ‖gradient f w‖) * r := by
      rw [norm_sub_rev w w₁] at hgrad_w₁
      exact hgrad_w₁.trans (mul_le_mul_of_nonneg_left hw₁ (by positivity))
    linarith
  have hcoef : L₀ + L₁ * ‖gradient f w₁‖ ≤ L := by
    have h1 : L₀ + L₁ * ‖gradient f w₁‖ ≤
        (L₀ + L₁ * ‖gradient f w‖) * (1 + L₁ * r) := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_w₁ hL₁
      linarith
    have h2 : (L₀ + L₁ * ‖gradient f w‖) * (1 + L₁ * r) ≤
        (L₀ + L₁ * ‖gradient f w‖) * (3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (L₀ + L₁ * ‖gradient f w‖) * (3 / 2) ≤ L := by
      have hL₁_le : 3 / 2 * L₁ * ‖gradient f w‖ ≤ 2 * L₁ * ‖gradient f w‖ := by
        gcongr; norm_num
      have h2L₁C : 0 ≤ 2 * L₁ * C := by positivity
      dsimp only [L]
      linarith
    exact h1.trans (h2.trans h3)
  exact (h.norm_gradient_sub_le hw₁₂_rad).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

/-- If `0 < L₀`, then every locally `(L₀, L₁)`-smooth function is `ℓ`-smooth with the affine
modulus `u ↦ 2 * L₀ + 2 * L₁ * u`. -/
theorem IsLocalL0L1Smooth.isBallLSmooth_of_pos {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsLocalL0L1Smooth L₀ L₁ f) (hL₀ : 0 < L₀) :
    IsBallLSmooth (fun u ↦ 2 * L₀ + 2 * L₁ * u) f :=
  h.isBallLSmooth_affine (by positivity) (by linarith)

/-- Every locally `(L₀, L₁)`-smooth function is `ℓ`-smooth with the affine modulus
`u ↦ (2 * L₀ + 1) + 2 * L₁ * u`. -/
theorem IsLocalL0L1Smooth.isBallLSmooth {L₀ L₁ : ℝ} {f : E → ℝ}
    (h : IsLocalL0L1Smooth L₀ L₁ f) :
    IsBallLSmooth (fun u ↦ (2 * L₀ + 1) + 2 * L₁ * u) f :=
  h.isBallLSmooth_affine (by linarith [h.nonneg_left]) (by linarith [h.nonneg_left])

end Bridges

/-! ### Convexity bridges: global Lipschitz on bounded-gradient convex sets and cocoercivity -/

section ConvexBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hconv := hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma convexOn_add_inner_le {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (x w : E) :
    f x + ⟪gradient f x, w - x⟫_ℝ ≤ f w := by
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
    convert (hd x).hasGradientAt.hasFDerivAt using 1
    ext v; simp
  exact hf.add_inner_le_of_hasFDerivAt hfd w

private lemma eq_gradient_of_mem_subdifferential {f : E → ℝ} {z v : E}
    (hdiff : DifferentiableAt ℝ f z)
    (hv : v ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (f w : EReal)) z) :
    v = gradient f z := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hv
  have hneg_eq := TauCeti.eq_gradient_of_forall_le (u := -f) (p := -v) Filter.univ_mem
    hdiff.neg fun w _ ↦ by
      have hw := hsub w
      rw [innerₗ_apply_apply] at hw
      simp only [Pi.neg_apply, inner_neg_left]
      linarith [real_inner_comm (w - z) v]
  rw [TauCeti.gradient_neg] at hneg_eq
  exact neg_inj.1 hneg_eq

omit [CompleteSpace E] in
private lemma moreau_args {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsProper (fun w ↦ (f w : EReal)) ∧
      Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun w ↦ (f w : EReal)) ∧
      0 < Real.toNNReal ε⁻¹ ∧
      (Real.toNNReal ε⁻¹ : ℝ) = ε⁻¹ :=
  ⟨TauCeti.isProper_coe f, convex_epigraph_coe_of_convexOn hf,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    Real.toNNReal_pos.2 (inv_pos.2 hε), Real.coe_toNNReal _ (inv_nonneg.2 hε.le)⟩

private noncomputable def regProx (f : E → ℝ) (y : E) (ε : ℝ) (u : E) : E :=
  TauCeti.proximalMap (fun w ↦ (f w : EReal)) (Real.toNNReal ε⁻¹) (y + ε⁻¹ • u)

private noncomputable def regConj (f : E → ℝ) (y : E) (ε : ℝ) (u : E) : ℝ :=
  ⟪u, y⟫_ℝ + (2 * ε)⁻¹ * ‖u‖ ^ 2 -
    TauCeti.moreauEnvelope (fun w ↦ (f w : EReal)) (Real.toNNReal ε⁻¹) (y + ε⁻¹ • u)

private lemma continuous_regProx {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (y : E) {ε : ℝ} (hε : 0 < ε) : Continuous (regProx f y ε) := by
  obtain ⟨hφ, hc, hlsc, hτ, _⟩ := moreau_args hf hcont hε
  exact (TauCeti.lipschitzWith_proximalMap hφ hc hlsc hτ).continuous.comp
    (continuous_const.add (continuous_const.smul continuous_id))

private lemma gradient_add_smul_regProx_eq {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (y : E) {ε : ℝ} (hε : 0 < ε) (u : E) :
    gradient f (regProx f y ε u) + ε • (regProx f y ε u - y) = u := by
  obtain ⟨hφ, hc, hlsc, hτ, hτ_coe⟩ := moreau_args hf hdiff.continuous hε
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hc hlsc hτ (y + ε⁻¹ • u)
  have hgrad := eq_gradient_of_mem_subdifferential (hdiff _) hsub
  rw [hτ_coe, inv_inv, ← regProx] at hgrad
  rw [← hgrad, ← smul_add]
  have hsum : (y + ε⁻¹ • u - regProx f y ε u) + (regProx f y ε u - y) = ε⁻¹ • u := by abel
  rw [hsum, smul_inv_smul₀ hε.ne']

private lemma hasGradientAt_regConj {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (y : E) {ε : ℝ} (hε : 0 < ε) (u : E) :
    HasGradientAt (regConj f y ε) (regProx f y ε u) u := by
  obtain ⟨hφ, hc, hlsc, hτ, hτ_coe⟩ := moreau_args hf hcont hε
  have h1 : HasFDerivAt (fun v : E ↦ ⟪v, y⟫_ℝ) (innerSL ℝ y) u :=
    ((innerSL ℝ y).hasFDerivAt (x := u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by rw [innerSL_apply_apply, real_inner_comm])
  have h2 : HasFDerivAt (fun v : E ↦ (2 * ε)⁻¹ * ‖v‖ ^ 2) (innerSL ℝ (ε⁻¹ • u)) u := by
    have hg := TauCeti.hasGradientAt_mul_norm_sq_add ε⁻¹ 0 u
    have heq : (fun v : E ↦ ε⁻¹ / 2 * ‖v‖ ^ 2 + 0) = fun v : E ↦ (2 * ε)⁻¹ * ‖v‖ ^ 2 := by
      ext v; ring_nf
    rw [heq, hasGradientAt_iff_hasFDerivAt] at hg
    convert hg using 1; ext v; simp
  have h3_env := (TauCeti.hasGradientAt_moreauEnvelope hφ hc hlsc hτ (y + ε⁻¹ • u)).hasFDerivAt
  have h3_arg : HasFDerivAt (fun v : E ↦ y + ε⁻¹ • v)
      (ε⁻¹ • ContinuousLinearMap.id ℝ E) u := by
    simpa using (hasFDerivAt_id u).const_smul ε⁻¹ |>.const_add y
  have hcomb := (h1.add h2).sub (h3_env.comp u h3_arg)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomb.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    hτ_coe, inv_inv]
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, ← regProx,
    inner_sub_left, inner_add_left, real_inner_smul_left]
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp; ring

omit [CompleteSpace E] in
private lemma norm_add_inv_smul_sub_sq {y u w : E} {ε : ℝ} (hε : 0 < ε) :
    ‖y + ε⁻¹ • u - w‖ ^ 2 =
      ‖w - y‖ ^ 2 - 2 * ε⁻¹ * ⟪u, w - y⟫_ℝ + (ε⁻¹) ^ 2 * ‖u‖ ^ 2 := by
  rw [show y + ε⁻¹ • u - w = ε⁻¹ • u - (w - y) by abel, norm_sub_sq_real, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hε.le), mul_pow, real_inner_smul_left]
  ring

private lemma regConj_eq {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (y : E) {ε : ℝ} (hε : 0 < ε) (u : E) :
    regConj f y ε u =
      ⟪u, regProx f y ε u⟫_ℝ - f (regProx f y ε u) - ε / 2 * ‖regProx f y ε u - y‖ ^ 2 := by
  obtain ⟨hφ, hc, hlsc, hτ, hτ_coe⟩ := moreau_args hf hcont hε
  have he := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hc hlsc hτ (y + ε⁻¹ • u)
  rw [EReal.toReal_coe, ← regProx, hτ_coe] at he
  rw [regConj, he, norm_add_inv_smul_sub_sq hε, inner_sub_right]
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp; ring

private lemma le_regConj {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (y : E) {ε : ℝ} (hε : 0 < ε) (u w : E) :
    ⟪u, w⟫_ℝ - f w - ε / 2 * ‖w - y‖ ^ 2 ≤ regConj f y ε u := by
  obtain ⟨hφ, hc, hlsc, hτ, hτ_coe⟩ := moreau_args hf hcont hε
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div hφ hc hlsc hτ (y + ε⁻¹ • u)
    (EReal.coe_ne_top (f w))
  rw [EReal.toReal_coe, hτ_coe, norm_add_inv_smul_sub_sq hε, inner_sub_right] at hle
  rw [regConj]
  have hε0 : ε ≠ 0 := hε.ne'
  have hid : ⟪u, y⟫_ℝ + (2 * ε)⁻¹ * ‖u‖ ^ 2 -
      (f w + (‖w - y‖ ^ 2 - 2 * ε⁻¹ * (⟪u, w⟫_ℝ - ⟪u, y⟫_ℝ) + (ε⁻¹) ^ 2 * ‖u‖ ^ 2) /
        (2 * ε⁻¹)) =
      ⟪u, w⟫_ℝ - f w - ε / 2 * ‖w - y‖ ^ 2 := by
    field_simp; ring
  linarith

private lemma regConj_at_grad_self {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (y : E) {ε : ℝ} (hε : 0 < ε) :
    regConj f y ε (gradient f y) = ⟪gradient f y, y⟫_ℝ - f y ∧
      regProx f y ε (gradient f y) = y := by
  have hlower := le_regConj hf hdiff.continuous y hε (gradient f y) y
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hlower
  have hupper := regConj_eq hf hdiff.continuous y hε (gradient f y)
  have hconv := convexOn_add_inner_le hf hdiff y (regProx f y ε (gradient f y))
  rw [inner_sub_right] at hconv
  have hsq_nonpos : ε / 2 * ‖regProx f y ε (gradient f y) - y‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero : ‖regProx f y ε (gradient f y) - y‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos (half_pos hε)) (sq_nonneg _)
  have hprox_eq : regProx f y ε (gradient f y) = y :=
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero))
  rw [hprox_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hupper
  exact ⟨hupper, hprox_eq⟩

private lemma regConj_at_grad_le {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (x y : E) {ε : ℝ} (hε : 0 < ε) :
    regConj f y ε (gradient f x) ≤ ⟪gradient f x, x⟫_ℝ - f x := by
  have htan := convexOn_add_inner_le hf hdiff x (regProx f y ε (gradient f x))
  rw [inner_sub_right] at htan
  rw [regConj_eq hf hdiff.continuous y hε]
  have hsq : 0 ≤ ε / 2 * ‖regProx f y ε (gradient f x) - y‖ ^ 2 := by positivity
  linarith

private lemma mul_norm_regProx_sub_mono {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (y u : E) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    ε₁ * ‖regProx f y ε₁ u - y‖ ≤ ε₂ * ‖regProx f y ε₂ u - y‖ := by
  rcases hε.eq_or_lt with rfl | hε_lt
  · exact le_rfl
  have hε₂ : 0 < ε₂ := hε₁.trans hε_lt
  set w₁ := regProx f y ε₁ u
  set w₂ := regProx f y ε₂ u
  have h1 := le_regConj hf hdiff.continuous y hε₁ u w₂
  have h2 := le_regConj hf hdiff.continuous y hε₂ u w₁
  rw [regConj_eq hf hdiff.continuous y hε₁ u] at h1
  rw [regConj_eq hf hdiff.continuous y hε₂ u] at h2
  have hnorm_le : ‖w₂ - y‖ ≤ ‖w₁ - y‖ := by
    have hdiff_sq : (ε₂ - ε₁) / 2 * ‖w₂ - y‖ ^ 2 ≤ (ε₂ - ε₁) / 2 * ‖w₁ - y‖ ^ 2 := by linarith
    have hsq := le_of_mul_le_mul_left hdiff_sq (half_pos (sub_pos.2 hε_lt))
    nlinarith [norm_nonneg (w₁ - y), norm_nonneg (w₂ - y)]
  have hmono : 0 ≤ ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫_ℝ := by
    have htw₁ := convexOn_add_inner_le hf hdiff w₁ w₂
    have htw₂ := convexOn_add_inner_le hf hdiff w₂ w₁
    rw [show w₂ - w₁ = -(w₁ - w₂) by abel, inner_neg_right] at htw₁
    rw [inner_sub_left]
    linarith
  have hg₁ := gradient_add_smul_regProx_eq hf hdiff y hε₁ u
  have hg₂ := gradient_add_smul_regProx_eq hf hdiff y hε₂ u
  set a : E := w₁ - y
  set b : E := w₂ - y
  have hg_diff : gradient f w₁ - gradient f w₂ = ε₂ • b - ε₁ • a := by
    have h1' : gradient f w₁ = u - ε₁ • a := eq_sub_of_add_eq hg₁
    have h2' : gradient f w₂ = u - ε₂ • b := eq_sub_of_add_eq hg₂
    rw [h1', h2']; abel
  have hab : w₁ - w₂ = a - b := by simp only [a, b]; abel
  have hmono_ab : 0 ≤ (ε₁ + ε₂) * ⟪a, b⟫_ℝ - ε₁ * ‖a‖ ^ 2 - ε₂ * ‖b‖ ^ 2 := by
    rw [hg_diff, hab] at hmono
    have hcomm : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
    have h1 : ⟪ε₂ • b - ε₁ • a, a - b⟫_ℝ =
        (ε₁ + ε₂) * ⟪a, b⟫_ℝ - ε₁ * ‖a‖ ^ 2 - ε₂ * ‖b‖ ^ 2 := by
      rw [inner_sub_left (ε₂ • b) (ε₁ • a) (a - b),
        inner_sub_right (ε₂ • b) a b, inner_sub_right (ε₁ • a) a b,
        real_inner_smul_left b a ε₂, real_inner_smul_left b b ε₂,
        real_inner_smul_left a a ε₁, real_inner_smul_left a b ε₁,
        hcomm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hcs := real_inner_le_norm a b
  have hfac : 0 ≤ (‖a‖ - ‖b‖) * (ε₂ * ‖b‖ - ε₁ * ‖a‖) := by
    have hle : ε₂ * ‖b‖ * ‖a‖ - ε₂ * ‖b‖ ^ 2 - ε₁ * ‖a‖ ^ 2 + ε₁ * ‖a‖ * ‖b‖ =
        (‖a‖ - ‖b‖) * (ε₂ * ‖b‖ - ε₁ * ‖a‖) := by ring
    have hin : (ε₁ + ε₂) * ⟪a, b⟫_ℝ ≤ (ε₁ + ε₂) * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith
  rcases hnorm_le.eq_or_lt with heq | hlt
  · rw [← heq]; exact mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  · exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hfac (sub_pos.2 hlt))

private lemma tendsto_mul_norm_regProx_sub {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (y u : E) {B : ℝ} (hB : ∀ w : E, ⟪u, w⟫_ℝ - f w ≤ B) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖regProx f y (1 / ((n : ℝ) + 1)) u - y‖)
      Filter.atTop (𝓝 0) := by
  let S : Set ℝ := Set.range fun w : E ↦ ⟪u, w⟫_ℝ - f w
  have hSne : S.Nonempty := ⟨⟪u, y⟫_ℝ - f y, y, rfl⟩
  have hSbdd : BddAbove S := ⟨B, by rintro _ ⟨w, rfl⟩; exact hB w⟩
  set s : ℝ := sSup S
  rw [Metric.tendsto_atTop]
  intro ρ hρ
  obtain ⟨z_val, ⟨z, rfl⟩, hz⟩ :=
    exists_lt_of_lt_csSup hSne (sub_lt_self s (by positivity : 0 < ρ ^ 2 / 4))
  obtain ⟨N, hN⟩ := exists_nat_gt ((ρ ^ 2 / 2 + ‖z - y‖ ^ 2) / ρ ^ 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hε_lt : ε * (ρ ^ 2 / 2 + ‖z - y‖ ^ 2) < ρ ^ 2 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : (ρ ^ 2 / 2 + ‖z - y‖ ^ 2) / ((N : ℝ) + 1) < ρ ^ 2 := by
      rw [div_lt_iff₀ hN_pos]
      have hN' : ρ ^ 2 / 2 + ‖z - y‖ ^ 2 < (N : ℝ) * ρ ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hρ)).1 hN
      nlinarith [sq_pos_of_pos hρ]
    calc ε * (ρ ^ 2 / 2 + ‖z - y‖ ^ 2)
        ≤ (1 / ((N : ℝ) + 1)) * (ρ ^ 2 / 2 + ‖z - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hε_le (by positivity)
      _ = (ρ ^ 2 / 2 + ‖z - y‖ ^ 2) / ((N : ℝ) + 1) := by ring
      _ < ρ ^ 2 := h1
  have hsup_w : ⟪u, regProx f y ε u⟫_ℝ - f (regProx f y ε u) ≤ s :=
    le_csSup hSbdd ⟨regProx f y ε u, rfl⟩
  have hlow_z := le_regConj hf hcont y hε_pos u z
  rw [regConj_eq hf hcont y hε_pos u] at hlow_z
  have hsq1 : ε / 2 * ‖regProx f y ε u - y‖ ^ 2 ≤ ρ ^ 2 / 4 + ε / 2 * ‖z - y‖ ^ 2 := by linarith
  have hsq2 : (ε * ‖regProx f y ε u - y‖) ^ 2 ≤ ε * (ρ ^ 2 / 2 + ε * ‖z - y‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ 2 * ε)
    nlinarith [sq_nonneg (ε * ‖regProx f y ε u - y‖)]
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]; rw [one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsq3 : (ε * ‖regProx f y ε u - y‖) ^ 2 < ρ ^ 2 := by
    calc (ε * ‖regProx f y ε u - y‖) ^ 2
        ≤ ε * (ρ ^ 2 / 2 + ε * ‖z - y‖ ^ 2) := hsq2
      _ ≤ ε * (ρ ^ 2 / 2 + 1 * ‖z - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by gcongr) hε_pos.le
      _ = ε * (ρ ^ 2 / 2 + ‖z - y‖ ^ 2) := by rw [one_mul]
      _ < ρ ^ 2 := hε_lt
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg hε_pos.le (norm_nonneg _))]
  by_contra! hge
  nlinarith [mul_nonneg hε_pos.le (norm_nonneg (regProx f y ε u - y))]

namespace IsBallLSmooth

variable {ℓ : ℝ → ℝ} {f : E → ℝ}

/-- **Convex Lipschitz gradient on bounded-gradient convex sets:** if `K` is convex and
`‖∇ f w‖ ≤ G` for all `w ∈ K`, then `∇ f` is `ℓ (2 * G)`-Lipschitz on `K`. -/
theorem lipschitz_on_convex (h : IsBallLSmooth ℓ f) {K : Set E} (hK : Convex ℝ K) {G : ℝ}
    (hgrad : ∀ w ∈ K, ‖gradient f w‖ ≤ G) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖gradient f x - gradient f y‖ ≤ ℓ (2 * G) * ‖x - y‖ := by
  have hG : 0 ≤ G := (norm_nonneg _).trans (hgrad x hx)
  rcases hG.eq_or_lt with rfl | hG_pos
  · have hgx : gradient f x = 0 :=
      norm_eq_zero.1 (le_antisymm (hgrad x hx) (norm_nonneg _))
    have hgy : gradient f y = 0 :=
      norm_eq_zero.1 (le_antisymm (hgrad y hy) (norm_nonneg _))
    simp only [hgx, hgy, sub_self, norm_zero]
    exact mul_nonneg (h.pos (by positivity)).le (norm_nonneg _)
  · set r : ℝ := G / ℓ (2 * G)
    have hr : 0 < r := div_pos hG_pos (h.pos (by positivity))
    obtain ⟨N, hN⟩ := exists_nat_gt (‖y - x‖ / r)
    let n : ℕ := N + 1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hstep : ‖y - x‖ / n ≤ r := by
      have h1 : ‖y - x‖ / r < n := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
      rw [div_lt_iff₀ hr] at h1
      rw [div_le_iff₀ hn_pos]
      linarith
    let z : ℕ → E := fun k ↦ x + ((k : ℝ) / n) • (y - x)
    have hz_mem : ∀ k ≤ n, z k ∈ K := fun k hk ↦ by
      refine hK.add_smul_sub_mem hx hy ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, ?_⟩
      exact (div_le_one hn_pos).2 (by exact_mod_cast hk)
    have hseg : ∀ k < n, ‖gradient f (z (k + 1)) - gradient f (z k)‖ ≤
        ℓ (2 * G) * (‖y - x‖ / n) := fun k hk ↦ by
      have hzk : z k ∈ K := hz_mem k hk.le
      have hdiff_z : z (k + 1) - z k = ((1 : ℝ) / n) • (y - x) := by
        simp only [z, Nat.cast_add, Nat.cast_one]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      have hnorm_z : ‖z (k + 1) - z k‖ = ‖y - x‖ / n := by
        rw [hdiff_z, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      have hz0_ball : z k ∈ Metric.closedBall (z k) r := Metric.mem_closedBall_self hr.le
      have hz1_ball : z (k + 1) ∈ Metric.closedBall (z k) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm_z]
        exact hstep
      have hlip := h.lipschitz_on_closedBall (hgrad (z k) hzk) hz1_ball hz0_ball
      rwa [hnorm_z] at hlip
    have hz0 : z 0 = x := by simp [z]
    have hzn : z n = y := by simp [z]
    have htel : gradient f y - gradient f x =
        ∑ k ∈ Finset.range n, (gradient f (z (k + 1)) - gradient f (z k)) := by
      rw [Finset.sum_range_sub (fun k ↦ gradient f (z k)) n, hzn, hz0]
    rw [norm_sub_rev (gradient f x) (gradient f y), htel]
    calc ‖∑ k ∈ Finset.range n, (gradient f (z (k + 1)) - gradient f (z k))‖
        ≤ ∑ k ∈ Finset.range n, ‖gradient f (z (k + 1)) - gradient f (z k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, (ℓ (2 * G) * (‖y - x‖ / n)) :=
          Finset.sum_le_sum fun k hk ↦ hseg k (Finset.mem_range.1 hk)
      _ = ℓ (2 * G) * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_sub_rev x y]
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp

/-- **Generalized Bregman cocoercivity for convex `ℓ`-smooth functions:** if `f` is convex on
`Set.univ`, `IsBallLSmooth ℓ f`, and `‖∇ f x‖ ≤ M`, `‖∇ f y‖ ≤ M`, then
`(2 * ℓ M)⁻¹ * ‖∇ f x - ∇ f y‖ ^ 2 ≤ f y - f x - ⟪∇ f x, y - x⟫_ℝ`. -/
theorem bregman_cocoercive_of_convex (h : IsBallLSmooth ℓ f) (hf : ConvexOn ℝ Set.univ f)
    {M : ℝ} {x y : E} (hx : ‖gradient f x‖ ≤ M) (hy : ‖gradient f y‖ ≤ M) :
    (2 * ℓ M)⁻¹ * ‖gradient f x - gradient f y‖ ^ 2 ≤
      f y - f x - ⟪gradient f x, y - x⟫_ℝ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  have hℓM : 0 < ℓ M := h.pos hM
  set p : E := gradient f x
  set q : E := gradient f y
  rcases eq_or_ne p q with hpq | hpq
  · rw [hpq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    have htan : f x + ⟪q, y - x⟫_ℝ ≤ f y :=
      hpq ▸ convexOn_add_inner_le hf h.differentiable x y
    linarith
  have hnorm_pq : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  suffices hδ : ∀ δ : ℝ, 0 < δ →
      (2 * (ℓ M + δ))⁻¹ * ‖p - q‖ ^ 2 ≤ f y - f x - ⟪p, y - x⟫_ℝ by
    have hcont : ContinuousAt (fun δ : ℝ ↦ (2 * (ℓ M + δ))⁻¹ * ‖p - q‖ ^ 2) 0 :=
      (((continuous_const.mul (continuous_const.add continuous_id)).continuousAt.inv₀
        (by simp [hℓM.ne'])).mul continuousAt_const)
    have htend : Filter.Tendsto (fun δ : ℝ ↦ (2 * (ℓ M + δ))⁻¹ * ‖p - q‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((2 * (ℓ M + 0))⁻¹ * ‖p - q‖ ^ 2)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (2 * (ℓ M + δ))⁻¹ * ‖p - q‖ ^ 2 ≤ f y - f x - ⟪p, y - x⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with δ hmem
      exact hδ δ hmem
    simpa only [add_zero] using le_of_tendsto htend hev
  intro δ hδ
  have hcont_ℓ : ContinuousWithinAt ℓ (Set.Ici 0) M := h.continuousOn M (Set.mem_Ici.2 hM)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.1 hcont_ℓ (δ / 2) (half_pos hδ)
  have hℓ_eta : ℓ (M + η / 2) < ℓ M + δ / 2 := by
    have hmem : M + η / 2 ∈ Set.Ici 0 := Set.mem_Ici.2 (by linarith)
    have hdist : dist (M + η / 2) M < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη_pos)]
      exact half_lt_self hη_pos
    have hres := hη hmem hdist
    rw [Real.dist_eq] at hres
    linarith [(abs_lt.1 hres).2]
  set C : ℝ := η / 4
  have hC : 0 < C := by positivity
  let u : ℝ → E := fun t ↦ (1 - t) • q + t • p
  have hu_cont : Continuous u :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have htan_x : ∀ w : E, f x + ⟪p, w - x⟫_ℝ ≤ f w :=
    convexOn_add_inner_le hf h.differentiable x
  have htan_y : ∀ w : E, f y + ⟪q, w - y⟫_ℝ ≤ f w :=
    convexOn_add_inner_le hf h.differentiable y
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (1 / ((n : ℝ) + 1)) * ‖regProx f y (1 / ((n : ℝ) + 1)) (u t) - y‖
  have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Icc 0 1) := fun n ↦ by
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hc_prox : Continuous (fun t ↦ regProx f y (1 / ((n : ℝ) + 1)) (u t)) :=
      (continuous_regProx hf h.continuous y hε).comp hu_cont
    exact (continuous_const.mul (hc_prox.sub continuous_const).norm).continuousOn
  have hF_anti : ∀ t ∈ Icc (0 : ℝ) 1, Antitone (fun n ↦ F n t) := fun t _ m n hmn ↦ by
    have hε_pos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hε_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact mul_norm_regProx_sub_mono hf h.differentiable y (u t) hε_pos hε_le
  have hF_lim : ∀ t ∈ Icc (0 : ℝ) 1, Filter.Tendsto (fun n ↦ F n t) Filter.atTop (𝓝 0) :=
    fun t ht ↦ by
      refine tendsto_mul_norm_regProx_sub hf h.continuous y (u t)
        (B := -((1 - t) * (f y - ⟪q, y⟫_ℝ) + t * (f x - ⟪p, x⟫_ℝ))) fun w ↦ ?_
      have hx' := htan_x w
      have hy' := htan_y w
      rw [inner_sub_right] at hx' hy'
      have hcomb : (1 - t) * (f y + (⟪q, w⟫_ℝ - ⟪q, y⟫_ℝ)) +
          t * (f x + (⟪p, w⟫_ℝ - ⟪p, x⟫_ℝ)) ≤ (1 - t) * f w + t * f w :=
        add_le_add (mul_le_mul_of_nonneg_left hy' (sub_nonneg.2 ht.2))
          (mul_le_mul_of_nonneg_left hx' ht.1)
      have huw : ⟪u t, w⟫_ℝ = (1 - t) * ⟪q, w⟫_ℝ + t * ⟪p, w⟫_ℝ := by
        simp only [u, inner_add_left, real_inner_smul_left]
      linarith
  have hdini := Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hF_cont hF_anti
    continuousOn_const hF_lim
  rw [Metric.tendstoUniformlyOn_iff] at hdini
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hdini (η / 4) (by positivity))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / min (δ / 2) (η / 4))
  set n : ℕ := max N₁ N₂
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_min : ε ≤ min (δ / 2) (η / 4) := by
    have hmin_pos : 0 < min (δ / 2) (η / 4) := lt_min (half_pos hδ) (by positivity)
    have h1 : 1 / min (δ / 2) (η / 4) < (n : ℝ) + 1 := by
      have hN₂_le : (N₂ : ℝ) ≤ n := by exact_mod_cast le_max_right N₁ N₂
      linarith
    have h2 : 1 / min (δ / 2) (η / 4) * min (δ / 2) (η / 4) = 1 :=
      one_div_mul_cancel hmin_pos.ne'
    dsimp only [ε]; rw [one_div]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (by nlinarith)
  have hε_δ : ε ≤ δ / 2 := hε_min.trans (min_le_left _ _)
  have hF_bd : ∀ t ∈ Icc (0 : ℝ) 1, ε * ‖regProx f y ε (u t) - y‖ < η / 4 := fun t ht ↦ by
    have hN₁_le : N₁ ≤ n := le_max_left N₁ N₂
    have hdist := hN₁ n hN₁_le t ht
    rw [dist_zero_left, Real.norm_of_nonneg (mul_nonneg hε_pos.le (norm_nonneg _))] at hdist
    exact hdist
  set L_tot : ℝ := ℓ M + δ
  have hL_tot : 0 < L_tot := by positivity
  have hL₀_le : ∀ t ∈ Icc (0 : ℝ) 1,
      ℓ (‖gradient f (regProx f y ε (u t))‖ + C) + ε ≤ L_tot := fun t ht ↦ by
    set w := regProx f y ε (u t)
    have hgrad_eq : gradient f w = u t - ε • (w - y) :=
      eq_sub_of_add_eq (gradient_add_smul_regProx_eq hf h.differentiable y hε_pos (u t))
    have hu_norm : ‖u t‖ ≤ M := by
      calc ‖(1 - t) • q + t • p‖
          ≤ ‖(1 - t) • q‖ + ‖t • p‖ := norm_add_le _ _
        _ = (1 - t) * ‖q‖ + t * ‖p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
              Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * M + t * M := add_le_add
            (mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ht.2))
            (mul_le_mul_of_nonneg_left hx ht.1)
        _ = M := by ring
    have hgw_norm : ‖gradient f w‖ ≤ M + η / 4 := by
      have hsub := hF_bd t ht
      calc ‖gradient f w‖
          = ‖u t - ε • (w - y)‖ := by rw [hgrad_eq]
        _ ≤ ‖u t‖ + ‖ε • (w - y)‖ := norm_sub_le _ _
        _ = ‖u t‖ + ε * ‖w - y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        _ ≤ M + η / 4 := by linarith
    have hmono : ℓ (‖gradient f w‖ + C) ≤ ℓ (M + η / 2) :=
      h.monotoneOn (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by linarith))
        (by dsimp only [C]; linarith)
    linarith [hmono, hℓ_eta, hε_δ]
  let φ : ℝ → ℝ := fun t ↦ regConj f y ε (u t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪regProx f y ε (u t), p - q⟫_ℝ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hu_deriv : HasDerivAt u (p - q) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • q) ((-1 : ℝ) • q) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const q
      have h2 : HasDerivAt (fun s : ℝ ↦ s • p) ((1 : ℝ) • p) t := by
        simpa using (hasDerivAt_id t).smul_const p
      convert h1.add h2 using 1
      simp only [neg_smul, one_smul]; abel
    have hgrad_c := (hasGradientAt_regConj hf h.continuous y hε_pos (u t)).hasFDerivAt
    have hcomp := hgrad_c.comp_hasDerivAt t hu_deriv
    simpa [φ, φ', Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hloc_quad : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1,
      |t₁ - t₀| * ‖p - q‖ ≤ C →
      φ t₁ ≥ φ t₀ + φ' t₀ * (t₁ - t₀) +
        ‖p - q‖ ^ 2 / (2 * L_tot) * (t₁ - t₀) ^ 2 := fun t₀ ht₀ t₁ ht₁ hdist ↦ by
    set w₀ := regProx f y ε (u t₀)
    set L₀ := ℓ (‖gradient f w₀‖ + C)
    have hL₀ : 0 < L₀ := h.pos (by positivity)
    have hL₀ε : 0 < L₀ + ε := add_pos hL₀ hε_pos
    set z : E := w₀ + (L₀ + ε)⁻¹ • (u t₁ - u t₀)
    have hz_diff : z - w₀ = (L₀ + ε)⁻¹ • (u t₁ - u t₀) := by simp [z]
    have hu_diff : u t₁ - u t₀ = (t₁ - t₀) • (p - q) := by simp only [u]; module
    have hu_diff_norm : ‖u t₁ - u t₀‖ ≤ C := by
      rw [hu_diff, norm_smul, Real.norm_eq_abs]; exact hdist
    have hz_ball : z ∈ Metric.closedBall w₀ (C / L₀) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz_diff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hL₀ε.le)]
      calc (L₀ + ε)⁻¹ * ‖u t₁ - u t₀‖
          ≤ L₀⁻¹ * C := mul_le_mul ((inv_le_inv₀ hL₀ε hL₀).2 (by linarith)) hu_diff_norm
            (norm_nonneg _) (inv_nonneg.2 hL₀.le)
        _ = C / L₀ := by ring
    have hw₀_ball : w₀ ∈ Metric.closedBall w₀ (C / L₀) :=
      Metric.mem_closedBall_self (div_nonneg hC.le hL₀.le)
    have hdesc_f : f z ≤ f w₀ + ⟪gradient f w₀, z - w₀⟫_ℝ + L₀ / 2 * ‖z - w₀‖ ^ 2 := by
      have habs := abs_sub_sub_inner_le_of_lipschitz_ball h.differentiable h.continuous_gradient
        (fun a ha b hb ↦ h.lipschitz_closedBall w₀ hC ha hb) hz_ball hw₀_ball
      linarith [(abs_le.1 habs).2]
    have hquad_y : ε / 2 * ‖z - y‖ ^ 2 =
        ε / 2 * ‖w₀ - y‖ ^ 2 + ⟪ε • (w₀ - y), z - w₀⟫_ℝ + ε / 2 * ‖z - w₀‖ ^ 2 := by
      rw [show z - y = (w₀ - y) + (z - w₀) by abel, norm_add_sq_real, real_inner_smul_left]
      ring
    have hgrad_u₀ : gradient f w₀ + ε • (w₀ - y) = u t₀ :=
      gradient_add_smul_regProx_eq hf h.differentiable y hε_pos (u t₀)
    have hinner_u₀ : ⟪gradient f w₀, z - w₀⟫_ℝ + ⟪ε • (w₀ - y), z - w₀⟫_ℝ =
        ⟪u t₀, z - w₀⟫_ℝ := by
      rw [← inner_add_left, hgrad_u₀]
    have hle_z := le_regConj hf h.continuous y hε_pos (u t₁) z
    have heq_w₀ := regConj_eq hf h.continuous y hε_pos (u t₀)
    have halg : ⟪u t₁, z⟫_ℝ - (⟪u t₀, w₀⟫_ℝ + ⟪u t₀, z - w₀⟫_ℝ) =
        ⟪w₀, u t₁ - u t₀⟫_ℝ + ⟪u t₁ - u t₀, z - w₀⟫_ℝ := by
      have hz_eq : ⟪u t₁, z⟫_ℝ = ⟪u t₁, w₀⟫_ℝ + ⟪u t₁, z - w₀⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have hcomm₁ : ⟪u t₁, w₀⟫_ℝ = ⟪w₀, u t₁⟫_ℝ := real_inner_comm _ _
      have hcomm₀ : ⟪u t₀, w₀⟫_ℝ = ⟪w₀, u t₀⟫_ℝ := real_inner_comm _ _
      rw [hz_eq, hcomm₁, hcomm₀, inner_sub_right w₀ (u t₁) (u t₀),
        inner_sub_left (u t₁) (u t₀) (z - w₀)]
      ring
    have hstep1 : ⟪u t₁ - u t₀, z - w₀⟫_ℝ = (L₀ + ε)⁻¹ * ‖u t₁ - u t₀‖ ^ 2 := by
      rw [hz_diff, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hstep2 : (L₀ + ε) / 2 * ‖z - w₀‖ ^ 2 = ((L₀ + ε)⁻¹ / 2) * ‖u t₁ - u t₀‖ ^ 2 := by
      rw [hz_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL₀ε.le), mul_pow]
      have hne : L₀ + ε ≠ 0 := hL₀ε.ne'
      field_simp
    have hlow_eps : φ t₁ ≥ φ t₀ + ⟪w₀, u t₁ - u t₀⟫_ℝ +
        ((2 * (L₀ + ε))⁻¹) * ‖u t₁ - u t₀‖ ^ 2 := by
      have hle_z' : ⟪u t₁, z⟫_ℝ - f z - ε / 2 * ‖z - y‖ ^ 2 ≤ φ t₁ := hle_z
      have heq_w₀' : φ t₀ = ⟪u t₀, w₀⟫_ℝ - f w₀ - ε / 2 * ‖w₀ - y‖ ^ 2 := heq_w₀
      have hcombine : L₀ / 2 * ‖z - w₀‖ ^ 2 + ε / 2 * ‖z - w₀‖ ^ 2 =
          (L₀ + ε) / 2 * ‖z - w₀‖ ^ 2 := by ring
      have hdiv_eq : (L₀ + ε)⁻¹ * ‖u t₁ - u t₀‖ ^ 2 - ((L₀ + ε)⁻¹ / 2) * ‖u t₁ - u t₀‖ ^ 2 =
          (2 * (L₀ + ε))⁻¹ * ‖u t₁ - u t₀‖ ^ 2 := by
        have hne : L₀ + ε ≠ 0 := hL₀ε.ne'
        field_simp; ring
      linarith [hle_z', heq_w₀', hdesc_f, hquad_y, hinner_u₀, halg, hstep1, hstep2, hcombine,
        hdiv_eq]
    have hcoef_le : (2 * L_tot)⁻¹ ≤ (2 * (L₀ + ε))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      have htot := hL₀_le t₀ ht₀
      linarith
    have hnorm_u : ‖u t₁ - u t₀‖ ^ 2 = ‖p - q‖ ^ 2 * (t₁ - t₀) ^ 2 := by
      rw [hu_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hinner_t : ⟪w₀, u t₁ - u t₀⟫_ℝ = φ' t₀ * (t₁ - t₀) := by
      rw [hu_diff, real_inner_smul_right]; simp only [φ', w₀]; ring
    calc φ t₁
        ≥ φ t₀ + ⟪w₀, u t₁ - u t₀⟫_ℝ + (2 * (L₀ + ε))⁻¹ * ‖u t₁ - u t₀‖ ^ 2 := hlow_eps
      _ ≥ φ t₀ + ⟪w₀, u t₁ - u t₀⟫_ℝ + (2 * L_tot)⁻¹ * ‖u t₁ - u t₀‖ ^ 2 := by gcongr
      _ = φ t₀ + φ' t₀ * (t₁ - t₀) + ‖p - q‖ ^ 2 / (2 * L_tot) * (t₁ - t₀) ^ 2 := by
          rw [hinner_t, hnorm_u]; ring
  set μ : ℝ := ‖p - q‖ ^ 2 / L_tot
  have hμ_pos : 0 < μ := div_pos (sq_pos_of_pos hnorm_pq) hL_tot
  have hderiv_step : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1,
      t₀ ≤ t₁ → (t₁ - t₀) * ‖p - q‖ ≤ C → μ * (t₁ - t₀) ≤ φ' t₁ - φ' t₀ := by
    intro t₀ ht₀ t₁ ht₁ h01 hstep
    rcases h01.eq_or_lt with rfl | hlt
    · simp
    have hd1 : |t₁ - t₀| * ‖p - q‖ ≤ C := by rwa [abs_of_pos (sub_pos.2 hlt)]
    have hd2 : |t₀ - t₁| * ‖p - q‖ ≤ C := by rwa [abs_sub_comm]
    have hq1 := hloc_quad t₀ ht₀ t₁ ht₁ hd1
    have hq2 := hloc_quad t₁ ht₁ t₀ ht₀ hd2
    have hsum : (t₁ - t₀) * (μ * (t₁ - t₀)) ≤ (t₁ - t₀) * (φ' t₁ - φ' t₀) := by
      have hL0 : L_tot ≠ 0 := hL_tot.ne'
      have heq1 : ‖p - q‖ ^ 2 / (2 * L_tot) * (t₁ - t₀) ^ 2 = μ / 2 * (t₁ - t₀) ^ 2 := by
        simp only [μ]; field_simp
      have heq2 : ‖p - q‖ ^ 2 / (2 * L_tot) * (t₀ - t₁) ^ 2 = μ / 2 * (t₁ - t₀) ^ 2 := by
        simp only [μ]; field_simp; ring
      linarith
    exact le_of_mul_le_mul_left hsum (sub_pos.2 hlt)
  obtain ⟨K0, hK0⟩ := exists_nat_gt (‖p - q‖ / C)
  let K : ℕ := K0 + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK_step : ‖p - q‖ / K ≤ C := by
    have h1 : ‖p - q‖ / C < K := hK0.trans (by exact_mod_cast Nat.lt_succ_self K0)
    rw [div_lt_iff₀ hC] at h1
    rw [div_le_iff₀ hK_pos]
    linarith
  have hderiv_global : ∀ t ∈ Icc (0 : ℝ) 1, μ * t ≤ φ' t - φ' 0 := fun t ht ↦ by
    let s : ℕ → ℝ := fun k ↦ ((k : ℝ) / K) * t
    have hs_mem : ∀ k ≤ K, s k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
      refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg k) hK_pos.le) ht.1, ?_⟩
      have hdiv : (k : ℝ) / K ≤ 1 := (div_le_one hK_pos).2 (by exact_mod_cast hk)
      nlinarith [ht.1, ht.2]
    have hsum_step : ∀ k < K, μ * (s (k + 1) - s k) ≤ φ' (s (k + 1)) - φ' (s k) :=
      fun k hk ↦ by
        have hdiff_s : s (k + 1) - s k = t / K := by
          simp only [s, Nat.cast_add, Nat.cast_one]; ring
        have hle_s : s k ≤ s (k + 1) := by
          rw [← sub_nonneg, hdiff_s]; exact div_nonneg ht.1 hK_pos.le
        have hstep_s : (s (k + 1) - s k) * ‖p - q‖ ≤ C := by
          rw [hdiff_s]
          calc (t / K) * ‖p - q‖ = t * (‖p - q‖ / K) := by ring
            _ ≤ 1 * C := mul_le_mul ht.2 hK_step (by positivity) zero_le_one
            _ = C := one_mul C
        exact hderiv_step (s k) (hs_mem k hk.le) (s (k + 1)) (hs_mem (k + 1) hk) hle_s hstep_s
    have htel_lhs : ∑ k ∈ Finset.range K, μ * (s (k + 1) - s k) = μ * t := by
      rw [← Finset.mul_sum, Finset.sum_range_sub s K]; simp [s]
    have htel_rhs : ∑ k ∈ Finset.range K, (φ' (s (k + 1)) - φ' (s k)) = φ' t - φ' 0 := by
      rw [Finset.sum_range_sub (fun k ↦ φ' (s k)) K]; simp [s]
    rw [← htel_lhs, ← htel_rhs]
    exact Finset.sum_le_sum fun k hk ↦ hsum_step k (Finset.mem_range.1 hk)
  let ψ : ℝ → ℝ := fun t ↦ φ t - φ' 0 * t - (μ / 2) * t ^ 2
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (φ' t - φ' 0 - μ * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ s - φ' 0 * s) (φ' t - φ' 0) t := by
      simpa only [mul_one] using (hφ_deriv t).fun_sub ((hasDerivAt_id' t).const_mul (φ' 0))
    have h2 : HasDerivAt (fun s : ℝ ↦ (μ / 2) * s ^ 2) (μ * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (μ / 2) using 1
      ring
    exact h1.fun_sub h2
  have hψ_mono : MonotoneOn ψ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hψ_deriv t).deriv]
    exact sub_nonneg.2 (hderiv_global t (interior_subset ht))
  have hψ01 : ψ 0 ≤ ψ 1 := hψ_mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  have hψ0 : ψ 0 = φ 0 := by simp [ψ]
  have hψ1 : ψ 1 = φ 1 - φ' 0 - μ / 2 := by simp [ψ]
  rw [hψ0, hψ1] at hψ01
  obtain ⟨hq_conj, hq_prox⟩ := regConj_at_grad_self hf h.differentiable y hε_pos
  have hp_conj := regConj_at_grad_le hf h.differentiable x y hε_pos
  have hφ0_eq : φ 0 = ⟪q, y⟫_ℝ - f y := by
    dsimp only [φ]; rw [show u 0 = q by simp [u]]; exact hq_conj
  have hφ'0_eq : φ' 0 = ⟪y, p - q⟫_ℝ := by
    dsimp only [φ']; rw [show u 0 = q by simp [u]]; dsimp only [q]; rw [hq_prox]
  have hφ1_le : φ 1 ≤ ⟪p, x⟫_ℝ - f x := by
    dsimp only [φ]; rw [show u 1 = p by simp [u]]; exact hp_conj
  have hμ_half : μ / 2 = (2 * (ℓ M + δ))⁻¹ * ‖p - q‖ ^ 2 := by
    have hL0 : ℓ M + δ ≠ 0 := hL_tot.ne'
    simp only [μ, L_tot]; field_simp
  have hupper_rhs : φ 1 - φ 0 - φ' 0 ≤ f y - f x - ⟪p, y - x⟫_ℝ := by
    rw [hφ0_eq, hφ'0_eq, inner_sub_right, inner_sub_right, real_inner_comm y p,
      real_inner_comm y q] at *
    linarith
  linarith

/-- **Symmetric cocoercivity for convex `ℓ`-smooth functions:** under `ConvexOn ℝ Set.univ f`,
`IsBallLSmooth ℓ f`, `‖∇ f x‖ ≤ M`, and `‖∇ f y‖ ≤ M`,
`‖∇ f x - ∇ f y‖ ^ 2 ≤ ℓ M * ⟪∇ f x - ∇ f y, x - y⟫_ℝ`. -/
theorem cocoercive_of_convex (h : IsBallLSmooth ℓ f) (hf : ConvexOn ℝ Set.univ f)
    {M : ℝ} {x y : E} (hx : ‖gradient f x‖ ≤ M) (hy : ‖gradient f y‖ ≤ M) :
    ‖gradient f x - gradient f y‖ ^ 2 ≤ ℓ M * ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  have hℓM : 0 < ℓ M := h.pos hM
  have h1 := h.bregman_cocoercive_of_convex hf hx hy
  have h2 := h.bregman_cocoercive_of_convex hf hy hx
  rw [norm_sub_rev (gradient f y) (gradient f x)] at h2
  have hsum : (ℓ M)⁻¹ * ‖gradient f x - gradient f y‖ ^ 2 ≤
      ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
    have hin : -⟪gradient f x, y - x⟫_ℝ - ⟪gradient f y, x - y⟫_ℝ =
        ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
      rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
      ring
    have hcoeff : (2 * ℓ M)⁻¹ * ‖gradient f x - gradient f y‖ ^ 2 +
        (2 * ℓ M)⁻¹ * ‖gradient f x - gradient f y‖ ^ 2 =
        (ℓ M)⁻¹ * ‖gradient f x - gradient f y‖ ^ 2 := by
      have hne : ℓ M ≠ 0 := hℓM.ne'
      field_simp
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hℓM.le
  rwa [← mul_assoc, mul_inv_cancel₀ hℓM.ne', one_mul] at hmul

end IsBallLSmooth

end ConvexBridges

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Quadratic witness:** `x ↦ ‖x‖ ^ 2 / 2` on any real Hilbert space is `ℓ`-smooth with the
constant modulus `fun _ ↦ 1`. -/
theorem isBallLSmooth_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    IsBallLSmooth (fun _ ↦ 1) (fun x : E ↦ ‖x‖ ^ 2 / 2) :=
  isBallLSmooth_const_of_hasLipschitzGrad zero_lt_one TauCeti.hasLipschitzGrad_half_norm_sq

/-- Every strictly positive constant is a subquadratic modulus. -/
theorem isSubquadraticModulus_const {L : ℝ} (hL : 0 < L) :
    IsSubquadraticModulus (fun _ ↦ L) := by
  rw [isSubquadraticModulus_iff]
  refine ⟨continuousOn_const, monotoneOn_const, fun _ _ ↦ hL, ?_⟩
  have hsq : Filter.Tendsto (fun u : ℝ ↦ u ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop hsq

/-- **Affine subquadratic witness:** `u ↦ L₀ + L₁ * u` is a subquadratic modulus for any `0 < L₀`
and `0 ≤ L₁`. -/
theorem isSubquadraticModulus_affine {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) :
    IsSubquadraticModulus (fun u ↦ L₀ + L₁ * u) := by
  rw [isSubquadraticModulus_iff]
  refine ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
    fun u _ v _ huv ↦ by linarith [mul_le_mul_of_nonneg_left huv hL₁],
    fun u hu ↦ by linarith [mul_nonneg hL₁ hu], ?_⟩
  have hrew : (fun u : ℝ ↦ (L₀ + L₁ * u) / u ^ 2) =ᶠ[Filter.atTop]
      fun u : ℝ ↦ L₀ / u ^ 2 + L₁ / u := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    field_simp
  rw [Filter.tendsto_congr' hrew]
  have h1 : Filter.Tendsto (fun u : ℝ ↦ L₀ / u ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num))
  have h2 : Filter.Tendsto (fun u : ℝ ↦ L₁ / u) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  simpa using h1.add h2

/-- **Sharpness witness (quadratic growth fails subquadratic condition):** `u ↦ 1 + u ^ 2` is not
a subquadratic modulus. -/
theorem not_isSubquadraticModulus_sq :
    ¬ IsSubquadraticModulus (fun u ↦ 1 + u ^ 2) := by
  intro h
  have htend := h.tendsto_div_sq
  have hrew : (fun u : ℝ ↦ (1 + u ^ 2) / u ^ 2) =ᶠ[Filter.atTop]
      fun u : ℝ ↦ 1 / u ^ 2 + 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    field_simp
  have htend1 : Filter.Tendsto (fun u : ℝ ↦ (1 + u ^ 2) / u ^ 2) Filter.atTop (𝓝 1) := by
    rw [Filter.tendsto_congr' hrew]
    have h0 : Filter.Tendsto (fun u : ℝ ↦ 1 / u ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num))
    simpa using h0.add tendsto_const_nhds
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend htend1
  norm_num at h01

/-- **Sharpness witness for sublevel boundedness:** for `ℓ u = 1 + u ^ 2` and `H = 1`, the
gradient-sublevel set `{u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * ℓ (2 * u) * H}` is unbounded above. -/
theorem not_bddAbove_gradSublevel_sq :
    ¬ BddAbove {u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * (1 + (2 * u) ^ 2) * 1} := by
  rintro ⟨B, hB⟩
  set u : ℝ := max B 0 + 1
  have hu_mem : u ∈ {u : ℝ | 0 ≤ u ∧ u ^ 2 ≤ 2 * (1 + (2 * u) ^ 2) * 1} :=
    ⟨by linarith [le_max_right B 0], by nlinarith⟩
  linarith [hB hu_mem, le_max_left B 0]

/-- **Scalar exponential witness:** for every `L > 0`, `x ↦ Real.exp (L * x)` is `ℓ`-smooth on `ℝ`
with the affine subquadratic modulus `u ↦ 1 + 2 * (L / Real.log 2) * u`. -/
theorem isBallLSmooth_exp_mul {L : ℝ} (hL : 0 < L) :
    IsBallLSmooth (fun u ↦ 1 + 2 * (L / Real.log 2) * u) (fun x : ℝ ↦ Real.exp (L * x)) :=
  (isLocalL0L1Smooth_exp_mul hL).isBallLSmooth_affine zero_lt_one (by norm_num)

end Witnesses

end Optimization
