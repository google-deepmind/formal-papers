module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Strongly Convex Prox-Functions, Smooth Convexity, and Approximate Gradient Oracles

Foundational definitions and first-order variational inequalities for smooth convex optimization on
real normed spaces with $\delta$-approximate gradient oracles and strongly convex prox-functions:

- `PaperLib.Optimization.HasConvexLipschitzGradOn`: convex functions on `Q` with `L`-Lipschitz
  Fréchet derivative within `Q`, first-order lower bound, quadratic descent upper bound, and
  global converse Baillon–Haddad Lipschitz characterization.
- `PaperLib.Optimization.IsApproxGradAt`, `PaperLib.Optimization.IsApproxGradOracleOn`:
  $\delta$-inexact first-order oracles satisfying $|(g - f'(x))(y - z)| \le \delta$ across `Q`,
  including bounded-domain dual norm criteria.
- `PaperLib.Optimization.IsProxFunctionOn`, `PaperLib.Optimization.euclideanProx`:
  $\sigma$-strongly convex prox-functions centered at $x_0 \in Q$, quadratic growth bounds, and
  unique minimizers.
- `PaperLib.Optimization.proxGradObj`, `PaperLib.Optimization.IsApproxProxStep`: approximate
  proximal gradient steps on compact convex sets and their $+\delta$ descent inequality.

## Main declarations

- `PaperLib.Optimization.HasConvexLipschitzGradOn`,
  `PaperLib.Optimization.HasConvexLipschitzGradOn.apply_le_add_deriv_add_quad`,
  `PaperLib.Optimization.norm_fderiv_sub_le_of_quad_upper`.
- `PaperLib.Optimization.IsApproxGradAt`, `PaperLib.Optimization.IsApproxGradOracleOn`,
  `PaperLib.Optimization.isApproxGradAt_of_norm_sub_mul_diam_le`.
- `PaperLib.Optimization.IsProxFunctionOn`,
  `PaperLib.Optimization.IsProxFunctionOn.half_mul_norm_sq_le`,
  `PaperLib.Optimization.euclideanProx`.
- `PaperLib.Optimization.proxGradObj`, `PaperLib.Optimization.IsApproxProxStep`,
  `PaperLib.Optimization.exists_isApproxProxStep`,
  `PaperLib.Optimization.IsApproxProxStep.apply_le_add_proxGradObj_add_delta`,
  `PaperLib.Optimization.IsApproxProxStep.apply_le_and_comparison`.

## References

* Jaewook J. Suh, Shiqian Ma, *An Adaptive and Parameter-Free Nesterov's Accelerated Gradient
  Method for Convex Optimization*, arXiv:2505.11670 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Optimization

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Smooth Convex Objectives and Descent Inequality Eq. `(2.2)` -/

/-- A function `f : E → ℝ` has a convex $L$-Lipschitz Fréchet gradient `f' : E → (E →L[ℝ] ℝ)` on
`Q ⊆ E` (measured in the dual operator norm on `E →L[ℝ] ℝ`). -/
def HasConvexLipschitzGradOn (Q : Set E) (L : ℝ) (f : E → ℝ) (f' : E → E →L[ℝ] ℝ) : Prop :=
  ConvexOn ℝ Q f ∧ 0 < L ∧ (∀ x ∈ Q, HasFDerivWithinAt f (f' x) Q x) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, ‖f' x - f' y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `HasConvexLipschitzGradOn`. -/
lemma hasConvexLipschitzGradOn_def (Q : Set E) (L : ℝ) (f : E → ℝ) (f' : E → E →L[ℝ] ℝ) :
    HasConvexLipschitzGradOn Q L f f' =
      (ConvexOn ℝ Q f ∧ 0 < L ∧ (∀ x ∈ Q, HasFDerivWithinAt f (f' x) Q x) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ‖f' x - f' y‖ ≤ L * ‖x - y‖) := by
  rw [HasConvexLipschitzGradOn]

/-- Equivalence characterization of `HasConvexLipschitzGradOn`. -/
lemma hasConvexLipschitzGradOn_iff {Q : Set E} {L : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} :
    HasConvexLipschitzGradOn Q L f f' ↔
      ConvexOn ℝ Q f ∧ 0 < L ∧ (∀ x ∈ Q, HasFDerivWithinAt f (f' x) Q x) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ‖f' x - f' y‖ ≤ L * ‖x - y‖ := by
  rw [HasConvexLipschitzGradOn]

/-- Convexity of `f` on `Q` extracted from `HasConvexLipschitzGradOn`. -/
lemma HasConvexLipschitzGradOn.convexOn {Q : Set E} {L : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : HasConvexLipschitzGradOn Q L f f') : ConvexOn ℝ Q f :=
  hf.1

/-- Positivity `0 < L` of the Lipschitz constant extracted from `HasConvexLipschitzGradOn`. -/
lemma HasConvexLipschitzGradOn.lip_pos {Q : Set E} {L : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : HasConvexLipschitzGradOn Q L f f') : 0 < L :=
  hf.2.1

/-- Within-set Fréchet differentiability on `Q` extracted from `HasConvexLipschitzGradOn`. -/
lemma HasConvexLipschitzGradOn.hasFDerivWithinAt {Q : Set E} {L : ℝ} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f') :
    ∀ x ∈ Q, HasFDerivWithinAt f (f' x) Q x :=
  hf.2.2.1

/-- Dual-norm $L$-Lipschitz continuity of `f'` on `Q` extracted from `HasConvexLipschitzGradOn`. -/
lemma HasConvexLipschitzGradOn.lipschitz_grad {Q : Set E} {L : ℝ} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f') :
    ∀ x ∈ Q, ∀ y ∈ Q, ‖f' x - f' y‖ ≤ L * ‖x - y‖ :=
  hf.2.2.2

/-- Constructor for `HasConvexLipschitzGradOn` from global `HasFDerivAt` derivatives. -/
lemma HasConvexLipschitzGradOn.of_hasFDerivAt {Q : Set E} {L : ℝ} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hconv : ConvexOn ℝ Q f) (hL : 0 < L)
    (hf' : ∀ x ∈ Q, HasFDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Q, ∀ y ∈ Q, ‖f' x - f' y‖ ≤ L * ‖x - y‖) :
    HasConvexLipschitzGradOn Q L f f' :=
  ⟨hconv, hL, fun x hx ↦ (hf' x hx).hasFDerivWithinAt, hlip⟩

/-- Convexity of the domain `Q` from `HasConvexLipschitzGradOn`. -/
lemma HasConvexLipschitzGradOn.convex {Q : Set E} {L : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : HasConvexLipschitzGradOn Q L f f') : Convex ℝ Q :=
  hf.convexOn.1

/-- Continuity of `f` on `Q` from `HasConvexLipschitzGradOn`. -/
lemma HasConvexLipschitzGradOn.continuousOn {Q : Set E} {L : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : HasConvexLipschitzGradOn Q L f f') : ContinuousOn f Q :=
  fun x hx ↦ (hf.hasFDerivWithinAt x hx).continuousWithinAt

/-- Directional derivative along the segment `t ↦ x + t • (y - x)` within `[0, 1]`. -/
private lemma hasDerivWithinAt_lineSegment {Q : Set E} (hQ : Convex ℝ Q) {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf' : ∀ z ∈ Q, HasFDerivWithinAt f (f' z) Q z)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ f (x + s • (y - x)))
      (f' (x + t • (y - x)) (y - x)) (Icc 0 1) t := by
  have hmem : MapsTo (fun s : ℝ ↦ x + s • (y - x)) (Icc 0 1) Q := by
    intro s hs
    have hcomb : (1 - s) • x + s • y = x + s • (y - x) := by module
    dsimp only
    rw [← hcomb]
    exact hQ hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hseg : HasDerivWithinAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) (Icc 0 1) t := by
    simpa [one_smul] using ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).smul_const (y - x)).const_add x
  exact HasFDerivWithinAt.comp_hasDerivWithinAt t (hf' _ (hmem ht)) hseg hmem

/-- Supporting-hyperplane inequality `f x + fx' (y - x) ≤ f y` for any convex function `f` on `Q`
with within-set Fréchet derivative `fx'` at `x ∈ Q`. -/
theorem convexOn_apply_add_deriv_le {Q : Set E} {f : E → ℝ} (hconv : ConvexOn ℝ Q f)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) {fx' : E →L[ℝ] ℝ}
    (hfx' : HasFDerivWithinAt f fx' Q x) :
    f x + fx' (y - x) ≤ f y := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ γ) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro s hs t ht a b ha hb hab
    have hsQ : γ s ∈ Q := by
      have hc : (1 - s) • x + s • y = γ s := by dsimp [γ]; module
      rw [← hc]
      exact hconv.1 hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have htQ : γ t ∈ Q := by
      have hc : (1 - t) • x + t • y = γ t := by dsimp [γ]; module
      rw [← hc]
      exact hconv.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hlin : γ (a * s + b * t) = a • γ s + b • γ t := by
      dsimp [γ]
      calc
        x + (a * s + b * t) • (y - x)
            = (a + b) • x + (a * s + b * t) • (y - x) := by rw [hab, one_smul]
        _ = a • (x + s • (y - x)) + b • (x + t • (y - x)) := by module
    change f (γ (a * s + b * t)) ≤ a • f (γ s) + b • f (γ t)
    rw [hlin]
    exact hconv.2 hsQ htQ ha hb hab
  have hmem : MapsTo γ (Icc 0 1) Q := by
    intro s hs
    have hcomb : (1 - s) • x + s • y = γ s := by dsimp [γ]; module
    rw [← hcomb]
    exact hconv.1 hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hseg0 : HasDerivWithinAt γ (y - x) (Icc 0 1) 0 := by
    simpa [γ, one_smul] using
      ((hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1)).smul_const (y - x)).const_add x
  have hd0 : HasDerivWithinAt (f ∘ γ) (fx' (y - x)) (Icc 0 1) 0 := by
    have hfx0 : HasFDerivWithinAt f fx' Q (γ 0) := by simpa [γ] using hfx'
    exact HasFDerivWithinAt.comp_hasDerivWithinAt 0 hfx0 hseg0 hmem
  have hslope := hγ_conv.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hd0
  have hγ0 : (f ∘ γ) 0 = f x := by simp [γ]
  have hγ1 : (f ∘ γ) 1 = f y := by simp [γ]
  rw [slope_def_field, hγ1, hγ0, sub_zero, div_one] at hslope
  linarith

/-- **First-order convexity inequality**: for any `x, y ∈ Q`, `f x + f' x (y - x) ≤ f y`. -/
theorem HasConvexLipschitzGradOn.apply_add_deriv_le {Q : Set E} {L : ℝ} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f')
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    f x + f' x (y - x) ≤ f y :=
  convexOn_apply_add_deriv_le hf.convexOn hx hy (hf.hasFDerivWithinAt x hx)

/-- **Fundamental smooth descent inequality**:
if `f` has an $L$-Lipschitz gradient `f'` on convex `Q`, then for all `x, y ∈ Q`,
`f y ≤ f x + f' x (y - x) + (1 / 2) * L * ‖y - x‖ ^ 2`. -/
theorem HasConvexLipschitzGradOn.apply_le_add_deriv_add_quad {Q : Set E} {L : ℝ} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f')
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    f y ≤ f x + f' x (y - x) + (1 / 2) * L * ‖y - x‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  let B : ℝ → ℝ := fun t ↦ f x + t * f' x (y - x) + (1 / 2) * L * ‖y - x‖ ^ 2 * t ^ 2
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    intro t ht
    exact (hasDerivWithinAt_lineSegment hf.convex hf.hasFDerivWithinAt hx hy ht).continuousWithinAt
  have hg_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt g (f' (x + t • (y - x)) (y - x)) (Ici t) t := by
    intro t ht
    exact (hasDerivWithinAt_lineSegment hf.convex hf.hasFDerivWithinAt hx hy
      (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hB_cont : ContinuousOn B (Icc 0 1) := by
    fun_prop
  have hB_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt B (f' x (y - x) + L * ‖y - x‖ ^ 2 * t) (Ici t) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ f x + s * f' x (y - x)) (f' x (y - x)) t := by
      simpa using ((hasDerivAt_id t).mul_const (f' x (y - x))).const_add (f x)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * L * ‖y - x‖ ^ 2 * s ^ 2)
        (L * ‖y - x‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa only [sq, Pi.mul_def, one_mul, mul_one, two_mul] using
          (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      convert hp.const_mul ((1 / 2) * L * ‖y - x‖ ^ 2) using 1
      ring
    exact (hd1.add hd2).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      f' (x + t • (y - x)) (y - x) ≤ f' x (y - x) + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hxt : x + t • (y - x) ∈ Q := by
      have hc : (1 - t) • x + t • y = x + t • (y - x) := by module
      rw [← hc]
      exact hf.convex hx hy (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
    have hsub : f' (x + t • (y - x)) (y - x) - f' x (y - x) ≤ L * ‖y - x‖ ^ 2 * t := by
      calc
        f' (x + t • (y - x)) (y - x) - f' x (y - x)
            = (f' (x + t • (y - x)) - f' x) (y - x) := rfl
        _ ≤ ‖f' (x + t • (y - x)) - f' x‖ * ‖y - x‖ :=
            (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
              ((f' (x + t • (y - x)) - f' x).le_opNorm (y - x)))
        _ ≤ (L * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ := by
            gcongr
            exact hf.lipschitz_grad _ hxt x hx
        _ = L * ‖y - x‖ ^ 2 * t := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
            ring
    linarith
  have h0 : g 0 ≤ B 0 := by simp [g, B]
  have h1 := image_le_of_deriv_right_le_deriv_boundary hg_cont hg_deriv h0 hB_cont hB_deriv hbound
    (right_mem_Icc.mpr zero_le_one)
  simpa [g, B] using h1

/-! ### 2. Approximate Gradient Oracle Condition Eq. `(2.3)` -/

/-- Pointwise approximate gradient condition on `Q`:
`|(g - f' x) (y - z)| ≤ δ` for all `y, z ∈ Q`. -/
def IsApproxGradAt (Q : Set E) (δ : ℝ) (f' : E → E →L[ℝ] ℝ) (x : E) (g : E →L[ℝ] ℝ) : Prop :=
  ∀ y ∈ Q, ∀ z ∈ Q, |(g - f' x) (y - z)| ≤ δ

/-- Definitional equivalence for `IsApproxGradAt`. -/
lemma isApproxGradAt_def (Q : Set E) (δ : ℝ) (f' : E → E →L[ℝ] ℝ) (x : E) (g : E →L[ℝ] ℝ) :
    IsApproxGradAt Q δ f' x g ↔ ∀ y ∈ Q, ∀ z ∈ Q, |(g - f' x) (y - z)| ≤ δ := by
  rw [IsApproxGradAt]

/-- Uniform approximate gradient oracle map `gtilde : E → (E →L[ℝ] ℝ)` on `Q` with precision `δ`. -/
def IsApproxGradOracleOn (Q : Set E) (δ : ℝ) (f' gtilde : E → E →L[ℝ] ℝ) : Prop :=
  ∀ x ∈ Q, IsApproxGradAt Q δ f' x (gtilde x)

/-- Definitional equivalence for `IsApproxGradOracleOn`. -/
lemma isApproxGradOracleOn_def (Q : Set E) (δ : ℝ) (f' gtilde : E → E →L[ℝ] ℝ) :
    IsApproxGradOracleOn Q δ f' gtilde ↔ ∀ x ∈ Q, IsApproxGradAt Q δ f' x (gtilde x) := by
  rw [IsApproxGradOracleOn]

/-- Nonnegativity `0 ≤ δ` whenever `IsApproxGradAt Q δ f' x g` holds on nonempty `Q`. -/
lemma IsApproxGradAt.nonneg {Q : Set E} {δ : ℝ} {f' : E → E →L[ℝ] ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hg : IsApproxGradAt Q δ f' x g) (hQ : Q.Nonempty) : 0 ≤ δ := by
  obtain ⟨y, hy⟩ := hQ
  have h0 := hg y hy y hy
  simpa using h0

/-- Upper pairing error bound `g (y - z) - f' x (y - z) ≤ δ` on `Q`. -/
lemma IsApproxGradAt.sub_le {Q : Set E} {δ : ℝ} {f' : E → E →L[ℝ] ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hg : IsApproxGradAt Q δ f' x g) {y z : E} (hy : y ∈ Q) (hz : z ∈ Q) :
    g (y - z) - f' x (y - z) ≤ δ :=
  (le_abs_self _).trans (hg y hy z hz)

/-- Reverse pairing error bound `f' x (y - z) - g (y - z) ≤ δ` on `Q`. -/
lemma IsApproxGradAt.neg_sub_le {Q : Set E} {δ : ℝ} {f' : E → E →L[ℝ] ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hg : IsApproxGradAt Q δ f' x g) {y z : E} (hy : y ∈ Q) (hz : z ∈ Q) :
    f' x (y - z) - g (y - z) ≤ δ := by
  have h := (neg_le_abs _).trans (hg y hy z hz)
  have heq : -((g - f' x) (y - z)) = f' x (y - z) - g (y - z) := by
    simp
  rwa [heq] at h

/-- Nonnegative scalar rescaling bound for approximate gradients along `τ • (y - z)`. -/
lemma IsApproxGradAt.smul_sub_le {Q : Set E} {δ : ℝ} {f' : E → E →L[ℝ] ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hg : IsApproxGradAt Q δ f' x g) {τ : ℝ} (hτ : 0 ≤ τ) {y z : E} (hy : y ∈ Q) (hz : z ∈ Q) :
    |(g - f' x) (τ • (y - z))| ≤ τ * δ := by
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hτ]
  exact mul_le_mul_of_nonneg_left (hg y hy z hz) hτ

/-- Exact gradients satisfy `IsApproxGradAt` for every `δ ≥ 0`. -/
lemma isApproxGradAt_exact {Q : Set E} {δ : ℝ} (hδ : 0 ≤ δ) (f' : E → E →L[ℝ] ℝ) (x : E) :
    IsApproxGradAt Q δ f' x (f' x) := by
  intro y _ z _
  simpa using hδ

/-- Dual-norm diameter sufficiency criterion: if `Q` is bounded and
`‖g - f' x‖ * Metric.diam Q ≤ δ`, then `IsApproxGradAt Q δ f' x g` holds. -/
theorem isApproxGradAt_of_norm_sub_mul_diam_le {Q : Set E} (hQb : Bornology.IsBounded Q) {δ : ℝ}
    {f' : E → E →L[ℝ] ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hbound : ‖g - f' x‖ * Metric.diam Q ≤ δ) :
    IsApproxGradAt Q δ f' x g := by
  intro y hy z hz
  calc
    |(g - f' x) (y - z)| = ‖(g - f' x) (y - z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g - f' x‖ * ‖y - z‖ := (g - f' x).le_opNorm (y - z)
    _ = ‖g - f' x‖ * dist y z := by rw [dist_eq_norm]
    _ ≤ ‖g - f' x‖ * Metric.diam Q := by
        gcongr
        exact Metric.dist_le_diam_of_mem hQb hy hz
    _ ≤ δ := hbound

/-! ### 3. Strongly Convex Prox-Functions and Quadratic Growth Eq. `(2.4)` -/

/-- **First-order-free quadratic growth for strongly convex functions**: if `Φ : E → ℝ` satisfies
`StrongConvexOn Q m Φ` and `z₀ ∈ Q` minimizes `Φ` on `Q`, then
`Φ z₀ + (1 / 2) * m * ‖x - z₀‖ ^ 2 ≤ Φ x` for every `x ∈ Q` (no differentiability of `Φ` needed). -/
theorem add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn {Q : Set E} {m : ℝ} {Φ : E → ℝ}
    (hΦ : StrongConvexOn Q m Φ) {z₀ : E} (hz₀ : z₀ ∈ Q) (hmin : IsMinOn Φ Q z₀)
    {x : E} (hx : x ∈ Q) :
    Φ z₀ + (1 / 2) * m * ‖x - z₀‖ ^ 2 ≤ Φ x := by
  have hineq : ∀ t ∈ Ioo (0 : ℝ) 1, Φ z₀ + (1 / 2) * m * (1 - t) * ‖x - z₀‖ ^ 2 ≤ Φ x := by
    intro t ht
    have ha : 0 ≤ t := ht.1.le
    have hb : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hab : t + (1 - t) = 1 := add_sub_cancel t 1
    have hcomb_mem : t • x + (1 - t) • z₀ ∈ Q := hΦ.1 hx hz₀ ha hb hab
    have hmin_comb : Φ z₀ ≤ Φ (t • x + (1 - t) • z₀) := hmin hcomb_mem
    have hsc := hΦ.2 hx hz₀ ha hb hab
    dsimp only at hsc
    rw [smul_eq_mul, smul_eq_mul] at hsc
    have hstep : Φ z₀ ≤ t * Φ x + (1 - t) * Φ z₀ - t * (1 - t) * (m / 2 * ‖x - z₀‖ ^ 2) :=
      hmin_comb.trans hsc
    have ht_pos : 0 < t := ht.1
    have hdiv : t * (Φ z₀ + (1 / 2) * m * (1 - t) * ‖x - z₀‖ ^ 2) ≤ t * Φ x := by
      linarith
    exact le_of_mul_le_mul_left hdiv ht_pos
  have htend : Tendsto (fun t : ℝ ↦ Φ z₀ + (1 / 2) * m * (1 - t) * ‖x - z₀‖ ^ 2)
      (𝓝[>] 0) (𝓝 (Φ z₀ + (1 / 2) * m * ‖x - z₀‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ Φ z₀ + (1 / 2) * m * (1 - t) * ‖x - z₀‖ ^ 2) := by
      fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Φ z₀ + (1 / 2) * m * (1 - t) * ‖x - z₀‖ ^ 2 ≤ Φ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hineq t ht
  exact le_of_tendsto htend hev

/-- Uniqueness of constrained minimizer on `Q` for any `m`-strongly convex function with `0 < m`. -/
theorem eq_of_isMinOn_strongConvexOn {Q : Set E} {m : ℝ} {Φ : E → ℝ}
    (hΦ : StrongConvexOn Q m Φ) (hm : 0 < m) {z₁ z₂ : E}
    (hz₁ : z₁ ∈ Q) (hmin₁ : IsMinOn Φ Q z₁) (hz₂ : z₂ ∈ Q) (hmin₂ : IsMinOn Φ Q z₂) :
    z₁ = z₂ := by
  have h1 := add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn hΦ hz₁ hmin₁ hz₂
  have h2 := add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn hΦ hz₂ hmin₂ hz₁
  rw [norm_sub_rev z₁ z₂] at h2
  have hsq : (1 / 2) * m * ‖z₂ - z₁‖ ^ 2 ≤ 0 := by linarith
  have hnonneg : 0 ≤ (1 / 2) * m * ‖z₂ - z₁‖ ^ 2 := by positivity
  have hzero : (1 / 2) * m * ‖z₂ - z₁‖ ^ 2 = 0 := le_antisymm hsq hnonneg
  have hm_ne : (1 / 2 : ℝ) * m ≠ 0 := by positivity
  have hn0 : ‖z₂ - z₁‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hm_ne
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0))).symm

/-- Scaling `StrongConvexOn` by a nonnegative constant `c ≥ 0`. -/
lemma strongConvexOn_const_mul {Q : Set E} {m c : ℝ} {d : E → ℝ}
    (hc : 0 ≤ c) (hd : StrongConvexOn Q m d) :
    StrongConvexOn Q (c * m) (fun x ↦ c * d x) := by
  refine ⟨hd.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hd.2 hx hy ha hb hab) hc
  dsimp only at h ⊢
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- Adding an affine function `x ↦ c₀ + ℓ x` preserves `StrongConvexOn Q m`. -/
lemma strongConvexOn_add_affine {Q : Set E} {m : ℝ} {Φ : E → ℝ}
    (hΦ : StrongConvexOn Q m Φ) (c₀ : ℝ) (ℓ : E →L[ℝ] ℝ) :
    StrongConvexOn Q m (fun x ↦ Φ x + (c₀ + ℓ x)) := by
  refine ⟨hΦ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hΦ.2 hx hy ha hb hab
  dsimp only at h ⊢
  simp only [map_add, map_smul, smul_eq_mul] at h ⊢
  have hc : c₀ = (a + b) * c₀ := by rw [hab, one_mul]
  linarith


/-- **Normed-space Baillon--Haddad Lipschitz-gradient bound**: if `f : E → ℝ` is convex on `univ`
with Fréchet derivative `f'` everywhere and satisfies the quadratic upper bound
`f (x + h) ≤ f x + f' x h + (1 / 2) * L * ‖h‖ ^ 2` for all `x, h : E` (`0 ≤ L`), then `f'` is
$L$-Lipschitz in the dual operator norm on `E`: `‖f' x - f' y‖ ≤ L * ‖x - y‖`. -/
theorem norm_fderiv_sub_le_of_quad_upper {L : ℝ} (hL : 0 ≤ L) {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hconv : ConvexOn ℝ univ f) (hf' : ∀ x, HasFDerivAt f (f' x) x)
    (hquad : ∀ x h, f (x + h) ≤ f x + f' x h + (1 / 2) * L * ‖h‖ ^ 2) (x y : E) :
    ‖f' x - f' y‖ ≤ L * ‖x - y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  · have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hdir : ∀ v : E, v ≠ 0 → (f' x - f' y) v ≤ L * ‖x - y‖ * ‖v‖ := by
      intro v hv
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t : ℝ := ‖x - y‖ / ‖v‖
      have ht_pos : 0 < t := div_pos hxy_pos hv_pos
      let w : E := -(t • v)
      have hw_norm : ‖w‖ = ‖x - y‖ := by
        dsimp [w, t]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hv_pos.ne']
      have hsupp : f y + f' y ((x + w) - y) ≤ f (x + w) :=
        convexOn_apply_add_deriv_le hconv (mem_univ y) (mem_univ (x + w))
          (hf' y).hasFDerivWithinAt
      have hq_xw := hquad x w
      have hq_yx : f x ≤ f y + f' y (x - y) + (1 / 2) * L * ‖x - y‖ ^ 2 := by
        simpa only [add_sub_cancel] using hquad y (x - y)
      have hsplit : (x + w) - y = (x - y) + w := by abel
      rw [hsplit, map_add] at hsupp
      rw [hw_norm] at hq_xw
      have hcomb : -(f' x w - f' y w) ≤ L * ‖x - y‖ ^ 2 := by linarith
      have hw_eval : -(f' x w - f' y w) = t * ((f' x - f' y) v) := by
        dsimp [w]
        simp only [map_neg, map_smul, smul_eq_mul, sub_apply]
        ring
      rw [hw_eval] at hcomb
      have hmul := mul_le_mul_of_nonneg_right hcomb hv_pos.le
      have ht_mul : t * ((f' x - f' y) v) * ‖v‖ = ‖x - y‖ * ((f' x - f' y) v) := by
        dsimp [t]
        calc
          (‖x - y‖ / ‖v‖) * ((f' x - f' y) v) * ‖v‖
              = (‖x - y‖ / ‖v‖ * ‖v‖) * ((f' x - f' y) v) := by ring
          _ = ‖x - y‖ * ((f' x - f' y) v) := by rw [div_mul_cancel₀ _ hv_pos.ne']
      rw [ht_mul] at hmul
      have hrhs : L * ‖x - y‖ ^ 2 * ‖v‖ = ‖x - y‖ * (L * ‖x - y‖ * ‖v‖) := by ring
      rw [hrhs] at hmul
      exact le_of_mul_le_mul_left hmul hxy_pos
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg _)) fun h ↦ ?_
    by_cases hh : h = 0
    · simp [hh]
    · rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, hdir h hh⟩
      have hneg := hdir (-h) (neg_ne_zero.mpr hh)
      rw [map_neg, norm_neg] at hneg
      linarith

/-- Constructor for `HasConvexLipschitzGradOn Q L f f'` on any convex set `Q ⊆ E` from global
convexity, Fréchet differentiability, and the quadratic upper bound
`f (x + h) ≤ f x + f' x h + (1 / 2) * L * ‖h‖ ^ 2` (`0 < L`). -/
theorem HasConvexLipschitzGradOn.of_univ_hasFDerivAt_quad_upper {Q : Set E} (hQ : Convex ℝ Q)
    {L : ℝ} (hL : 0 < L) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hconv : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasFDerivAt f (f' x) x)
    (hquad : ∀ x h, f (x + h) ≤ f x + f' x h + (1 / 2) * L * ‖h‖ ^ 2) :
    HasConvexLipschitzGradOn Q L f f' :=
  HasConvexLipschitzGradOn.of_hasFDerivAt (hconv.subset (subset_univ Q) hQ) hL
    (fun x _ ↦ hf' x) (fun x _ y _ ↦ norm_fderiv_sub_le_of_quad_upper hL.le hconv hf' hquad x y)

/-- Non-vacuity witness on any nontrivial real normed space: the strictly concave quadratic
`x ↦ -‖x‖ ^ 2` does not satisfy `HasConvexLipschitzGradOn univ 1` for any `f'`. -/
theorem exists_not_hasConvexLipschitzGradOn [Nontrivial E] :
    ∃ (Q : Set E) (L : ℝ) (f : E → ℝ) (f' : E → E →L[ℝ] ℝ),
      Convex ℝ Q ∧ Q.Nonempty ∧ 0 < L ∧ ¬ HasConvexLipschitzGradOn Q L f f' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨univ, 1, fun x ↦ -‖x‖ ^ 2, 0, convex_univ, univ_nonempty, one_pos, fun hf ↦ ?_⟩
  have hmid := hf.convexOn.2 (mem_univ v) (mem_univ (-v))
    (show (0 : ℝ) ≤ 1 / 2 by positivity) (show (0 : ℝ) ≤ 1 / 2 by positivity) (by norm_num)
  dsimp only at hmid
  have hzero : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by module
  rw [hzero] at hmid
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    norm_neg, smul_eq_mul] at hmid
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  linarith

/-- A strongly convex prox-function `d : E → ℝ` on `Q` with parameter `σ > 0` and prox-center
`x₀ ∈ Q` normalized by `d x₀ = 0`. -/
def IsProxFunctionOn (Q : Set E) (σ : ℝ) (d : E → ℝ) (x₀ : E) : Prop :=
  StrongConvexOn Q σ d ∧ 0 < σ ∧ ContinuousOn d Q ∧ x₀ ∈ Q ∧ IsMinOn d Q x₀ ∧ d x₀ = 0

/-- Definitional unfolding of `IsProxFunctionOn`. -/
lemma isProxFunctionOn_def (Q : Set E) (σ : ℝ) (d : E → ℝ) (x₀ : E) :
    IsProxFunctionOn Q σ d x₀ =
      (StrongConvexOn Q σ d ∧ 0 < σ ∧ ContinuousOn d Q ∧ x₀ ∈ Q ∧ IsMinOn d Q x₀ ∧ d x₀ = 0) := by
  rw [IsProxFunctionOn]

/-- Equivalence characterization of `IsProxFunctionOn`. -/
lemma isProxFunctionOn_iff {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E} :
    IsProxFunctionOn Q σ d x₀ ↔
      StrongConvexOn Q σ d ∧ 0 < σ ∧ ContinuousOn d Q ∧ x₀ ∈ Q ∧ IsMinOn d Q x₀ ∧ d x₀ = 0 := by
  rw [IsProxFunctionOn]

/-- Strong convexity `StrongConvexOn Q σ d` extracted from `IsProxFunctionOn`. -/
lemma IsProxFunctionOn.strongConvexOn {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) : StrongConvexOn Q σ d :=
  hd.1

/-- Positivity `0 < σ` of the strong-convexity parameter extracted from `IsProxFunctionOn`. -/
lemma IsProxFunctionOn.sigma_pos {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) : 0 < σ :=
  hd.2.1

/-- Continuity of `d` on `Q` extracted from `IsProxFunctionOn`. -/
lemma IsProxFunctionOn.continuousOn {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) : ContinuousOn d Q :=
  hd.2.2.1

/-- Membership `x₀ ∈ Q` of the prox-center extracted from `IsProxFunctionOn`. -/
lemma IsProxFunctionOn.center_mem {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) : x₀ ∈ Q :=
  hd.2.2.2.1

/-- Constrained minimality `IsMinOn d Q x₀` extracted from `IsProxFunctionOn`. -/
lemma IsProxFunctionOn.isMinOn_center {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) : IsMinOn d Q x₀ :=
  hd.2.2.2.2.1

/-- Normalization `d x₀ = 0` at the prox-center extracted from `IsProxFunctionOn`. -/
lemma IsProxFunctionOn.eval_center {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) : d x₀ = 0 :=
  hd.2.2.2.2.2

/-- Convexity of the domain `Q` from `IsProxFunctionOn`. -/
lemma IsProxFunctionOn.convex {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) : Convex ℝ Q :=
  hd.strongConvexOn.1

/-- **Prox-function quadratic lower bound**:
`d x ≥ (1 / 2) * σ * ‖x - x₀‖ ^ 2` for every `x ∈ Q`. -/
theorem IsProxFunctionOn.half_mul_norm_sq_le {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) {x : E} (hx : x ∈ Q) :
    (1 / 2) * σ * ‖x - x₀‖ ^ 2 ≤ d x := by
  have h := add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn hd.strongConvexOn hd.center_mem
    hd.isMinOn_center hx
  rwa [hd.eval_center, zero_add] at h

/-- Nonnegativity `0 ≤ d x` on `Q` for any prox-function `d`. -/
theorem IsProxFunctionOn.nonneg {Q : Set E} {σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) {x : E} (hx : x ∈ Q) : 0 ≤ d x := by
  have h0 : 0 ≤ (1 / 2) * σ * ‖x - x₀‖ ^ 2 := by
    have hσ := hd.sigma_pos.le
    positivity
  exact h0.trans (hd.half_mul_norm_sq_le hx)

/-- Non-vacuity witness on any nontrivial real normed space: the constant zero function satisfies
convexity, continuity, and `d 0 = 0`, yet fails `IsProxFunctionOn univ 1` because it lacks strong
convexity. -/
theorem exists_not_isProxFunctionOn [Nontrivial E] :
    ∃ (Q : Set E) (σ : ℝ) (d : E → ℝ) (x₀ : E),
      ConvexOn ℝ Q d ∧ 0 < σ ∧ ContinuousOn d Q ∧ x₀ ∈ Q ∧ IsMinOn d Q x₀ ∧ d x₀ = 0 ∧
        ¬ IsProxFunctionOn Q σ d x₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨univ, 1, fun _ ↦ 0, 0, convexOn_const 0 convex_univ, one_pos, continuousOn_const,
    mem_univ 0, fun _ _ ↦ le_rfl, rfl, fun hd ↦ ?_⟩
  have hlow := hd.half_mul_norm_sq_le (mem_univ v)
  rw [sub_zero] at hlow
  have hv_pos : 0 < (1 / 2 : ℝ) * 1 * ‖v‖ ^ 2 := by
    have hn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    linarith
  linarith

/-! ### 4. Approximate Proximal-Gradient Subproblem Eq. `(2.5)` -/

/-- Quadratic proximal-gradient model objective `y ↦ g (y - x) + (1 / 2) * L * ‖y - x‖ ^ 2`. -/
def proxGradObj (L : ℝ) (x : E) (g : E →L[ℝ] ℝ) (y : E) : ℝ :=
  g (y - x) + (1 / 2) * L * ‖y - x‖ ^ 2

/-- Definitional unfolding of `proxGradObj`. -/
lemma proxGradObj_def (L : ℝ) (x : E) (g : E →L[ℝ] ℝ) (y : E) :
    proxGradObj L x g y = g (y - x) + (1 / 2) * L * ‖y - x‖ ^ 2 := by
  rw [proxGradObj]

/-- At `z = x`, `proxGradObj L x g x = 0`. -/
@[simp]
lemma proxGradObj_self (L : ℝ) (x : E) (g : E →L[ℝ] ℝ) :
    proxGradObj L x g x = 0 := by
  simp [proxGradObj]

/-- Continuity of `proxGradObj L x g`. -/
lemma continuous_proxGradObj (L : ℝ) (x : E) (g : E →L[ℝ] ℝ) :
    Continuous (proxGradObj L x g) := by
  unfold proxGradObj
  fun_prop

/-- `y ∈ Q` minimizes `proxGradObj L x g` over `Q`. -/
def IsApproxProxStep (Q : Set E) (L : ℝ) (x : E) (g : E →L[ℝ] ℝ) (y : E) : Prop :=
  y ∈ Q ∧ IsMinOn (proxGradObj L x g) Q y

/-- Definitional equivalence for `IsApproxProxStep`. -/
lemma isApproxProxStep_def (Q : Set E) (L : ℝ) (x : E) (g : E →L[ℝ] ℝ) (y : E) :
    IsApproxProxStep Q L x g y ↔ y ∈ Q ∧ IsMinOn (proxGradObj L x g) Q y := by
  rw [IsApproxProxStep]

/-- Feasibility `y ∈ Q` of any approximate proximal-gradient step. -/
lemma IsApproxProxStep.mem {Q : Set E} {L : ℝ} {x : E} {g : E →L[ℝ] ℝ} {y : E}
    (hy : IsApproxProxStep Q L x g y) : y ∈ Q :=
  hy.1

/-- Optimality `proxGradObj L x g y ≤ proxGradObj L x g z` for all `z ∈ Q`. -/
lemma IsApproxProxStep.le_of_mem {Q : Set E} {L : ℝ} {x : E} {g : E →L[ℝ] ℝ} {y : E}
    (hy : IsApproxProxStep Q L x g y) {z : E} (hz : z ∈ Q) :
    proxGradObj L x g y ≤ proxGradObj L x g z :=
  hy.2 hz

/-- Existence of a constrained minimizer of `proxGradObj L x g` on any nonempty compact `Q ⊆ E`. -/
theorem exists_isApproxProxStep {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (L : ℝ) (x : E) (g : E →L[ℝ] ℝ) :
    ∃ y, IsApproxProxStep Q L x g y := by
  have hcont : ContinuousOn (proxGradObj L x g) Q := by
    unfold proxGradObj
    fun_prop
  obtain ⟨y, hy, hmin⟩ := hQ_comp.exists_isMinOn hQ_ne hcont
  exact ⟨y, hy, hmin⟩

/-- One-step proximal model bound: if `IsApproxProxStep Q L x g y` holds with `x ∈ Q` and
`IsApproxGradAt Q δ f' x g`, then `f y ≤ f x + proxGradObj L x g z + δ` for every `z ∈ Q`. -/
theorem IsApproxProxStep.apply_le_add_proxGradObj_add_delta {Q : Set E} {L δ : ℝ} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f')
    {x y : E} (hx : x ∈ Q) {g : E →L[ℝ] ℝ} (hg : IsApproxGradAt Q δ f' x g)
    (hy : IsApproxProxStep Q L x g y) {z : E} (hz : z ∈ Q) :
    f y ≤ f x + proxGradObj L x g z + δ := by
  have hdesc := hf.apply_le_add_deriv_add_quad hx hy.1
  have herr_yx := hg.neg_sub_le hy.1 hx
  have hprox_le : proxGradObj L x g y ≤ proxGradObj L x g z := hy.2 hz
  rw [proxGradObj_def, proxGradObj_def] at hprox_le
  rw [proxGradObj_def]
  linarith

/-- Direct one-step functional bound: if `IsApproxProxStep Q L x g y` holds with `x ∈ Q` and
`IsApproxGradAt Q δ f' x g`, then `f y ≤ f x + δ` and
`f y ≤ f z + (1 / 2) * L * ‖z - x‖ ^ 2 + 2 * δ` for every `z ∈ Q`. -/
theorem IsApproxProxStep.apply_le_and_comparison {Q : Set E} {L δ : ℝ} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f')
    {x y : E} (hx : x ∈ Q) {g : E →L[ℝ] ℝ} (hg : IsApproxGradAt Q δ f' x g)
    (hy : IsApproxProxStep Q L x g y) :
    f y ≤ f x + δ ∧ ∀ z ∈ Q, f y ≤ f z + (1 / 2) * L * ‖z - x‖ ^ 2 + 2 * δ := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have h0 := hy.apply_le_add_proxGradObj_add_delta hf hx hg hx
    rw [proxGradObj_self] at h0
    linarith
  · have hz_cmp := hy.apply_le_add_proxGradObj_add_delta hf hx hg hz
    unfold proxGradObj at hz_cmp
    have herr_zx := hg.sub_le hz hx
    have hconv_xz := hf.apply_add_deriv_le hx hz
    linarith

end NormedSpace

/-! ### 5. Canonical Hilbert-Space Squared-Norm Prox-Function -/

section InnerProductSpace

/-- Canonical `1`-strongly convex Hilbert-space prox-function `d(x) = (1 / 2) * ‖x - x₀‖ ^ 2`
centered at `x₀`. -/
def euclideanProx {H : Type*} [NormedAddCommGroup H] (x₀ x : H) : ℝ :=
  (1 / 2) * ‖x - x₀‖ ^ 2

/-- Definitional unfolding of `euclideanProx`. -/
lemma euclideanProx_def {H : Type*} [NormedAddCommGroup H] (x₀ x : H) :
    euclideanProx x₀ x = (1 / 2) * ‖x - x₀‖ ^ 2 := by
  rw [euclideanProx]

/-- Zero value `euclideanProx x₀ x₀ = 0` at the prox-center `x₀`. -/
@[simp]
lemma euclideanProx_self {H : Type*} [NormedAddCommGroup H] (x₀ : H) :
    euclideanProx x₀ x₀ = 0 := by
  simp [euclideanProx]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `euclideanProx x₀` is `1`-strongly convex on any convex set `Q`. -/
theorem strongConvexOn_euclideanProx {Q : Set H} (hQ : Convex ℝ Q) (x₀ : H) :
    StrongConvexOn Q 1 (euclideanProx x₀) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨hQ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  unfold euclideanProx
  simp only [smul_eq_mul, norm_sub_sq_real, inner_add_left, real_inner_smul_left]
  have hc : ‖x₀‖ ^ 2 = (a + b) * ‖x₀‖ ^ 2 := by rw [hab, one_mul]
  linarith

/-- `euclideanProx x₀` is a `1`-strongly convex prox-function on `Q` when `x₀ ∈ Q`. -/
theorem isProxFunctionOn_euclideanProx {Q : Set H} (hQ : Convex ℝ Q) {x₀ : H} (hx₀ : x₀ ∈ Q) :
    IsProxFunctionOn Q 1 (euclideanProx x₀) x₀ := by
  refine ⟨strongConvexOn_euclideanProx hQ x₀, one_pos, ?_, hx₀, ?_, euclideanProx_self x₀⟩
  · unfold euclideanProx
    fun_prop
  · intro x _
    change euclideanProx x₀ x₀ ≤ euclideanProx x₀ x
    rw [euclideanProx_self]
    unfold euclideanProx
    positivity

/-- Uniqueness of the proximal-gradient step on any convex subset `Q` of a real inner product
space when `0 < L`. -/
theorem eq_of_isApproxProxStep_inner {Q : Set H} (hQ : Convex ℝ Q) {L : ℝ} (hL : 0 < L)
    {x : H} {g : H →L[ℝ] ℝ} {y₁ y₂ : H}
    (hy₁ : IsApproxProxStep Q L x g y₁) (hy₂ : IsApproxProxStep Q L x g y₂) :
    y₁ = y₂ := by
  have hsc : StrongConvexOn Q L (proxGradObj L x g) := by
    have h1 : StrongConvexOn Q L (fun z ↦ L * euclideanProx x z) := by
      simpa using strongConvexOn_const_mul hL.le (strongConvexOn_euclideanProx hQ x)
    have heq : proxGradObj L x g = fun z ↦ L * euclideanProx x z + (-g x + g z) := by
      funext z
      unfold proxGradObj euclideanProx
      rw [map_sub]
      ring
    rw [heq]
    exact strongConvexOn_add_affine h1 (-g x) g
  exact eq_of_isMinOn_strongConvexOn hsc hL hy₁.1 hy₁.2 hy₂.1 hy₂.2

end InnerProductSpace

end PaperLib.Optimization
