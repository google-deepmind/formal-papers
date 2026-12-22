module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact $\ell_1$ Merit Function, Descent Remainders, and Armijo Backtracking

Smoothness descent remainders on real normed and Hilbert spaces, exact $\ell_1$ constraint
violation and directional-derivative calculus, exact and inexact-gradient $\ell_1$ merit-function
descent bounds, safeguarded geometric Armijo backtracking with accepted-step lower bounds, and
concrete `EuclideanSpace ℝ (Fin 2)` witnesses:

1. **Smoothness and Taylor remainders**: segment-based and convex-set descent lemmas for
   Fréchet-differentiable maps with Lipschitz derivative, $C^2$ second-derivative corollaries, and
   Hilbert-space Riesz-gradient descent lemmas.
2. **Exact $\ell_1$ constraint violation and directional derivatives**: `l1Violation`,
   `absDirDeriv`, `posPartDirDeriv`, `l1ViolationDirDeriv`, right-hand derivative theorems,
   unconditional linearized and quadratic-correction directional bounds, non-crossing local
   remainders, and uniform-step `[0, 1]` convexity remainders.
3. **Exact $\ell_1$ merit function and Armijo backtracking**: `l1Merit`, `l1MeritDirModel`,
   exact and inexact-gradient merit remainders, and geometric Armijo backtracking
   (`backtrackArmijoExp`) with finite termination and accepted-step lower bounds.
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: strict-descent unit-step witness,
   zero-crossing counterexample, and ascent counterexample.

## Main declarations

- **Smoothness and descent remainders**: `Optimization.abs_sub_fderiv_le_of_fderiv_bound_segment`,
  `Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment`,
  `Optimization.abs_sub_fderiv_le_of_lipschitzOnWith_fderiv`,
  `Optimization.abs_sub_fderiv_le_of_norm_second_fderiv_le`,
  `Optimization.abs_sub_fderiv_le_of_contDiffAt`,
  `Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment`,
  `Optimization.descent_lemma_of_gradient_lipschitzOn_segment`,
  `Optimization.descent_lemma_of_lipschitzOnWith_gradient`.
- **Exact $\ell_1$ constraint violation and directional derivatives**: `Optimization.l1Violation`,
  `Optimization.l1Violation_nonneg`, `Optimization.l1Violation_eq_zero_iff`,
  `Optimization.continuousAt_l1Violation`, `Optimization.continuousOn_l1Violation`,
  `Optimization.continuous_l1Violation`, `Optimization.absDirDeriv`,
  `Optimization.posPartDirDeriv`, `Optimization.l1ViolationDirDeriv`,
  `Optimization.hasDerivWithinAt_abs_line`, `Optimization.hasDerivWithinAt_posPart_line`,
  `Optimization.hasDerivWithinAt_l1Violation_line`, `Optimization.absDirDeriv_le_abs_add_sub`,
  `Optimization.posPartDirDeriv_le_max_add_sub`, `Optimization.l1ViolationDirDeriv_le_linearized`,
  `Optimization.l1ViolationDirDeriv_le_neg_l1Violation`,
  `Optimization.l1ViolationDirDeriv_le_of_quad_feasible`,
  `Optimization.l1ViolationDirDeriv_le_of_quad_feasible_abs`,
  `Optimization.l1Violation_add_smul_le_of_noncrossing`,
  `Optimization.exists_noncrossing_threshold`,
  `Optimization.exists_l1Violation_add_smul_le_of_fderiv_lipschitzOn`,
  `Optimization.l1Violation_add_smul_le_convex`,
  `Optimization.l1Violation_add_smul_le_of_linearized_feasible`,
  `Optimization.l1Violation_add_smul_le_of_quad_feasible`.
- **Exact $\ell_1$ merit function and Armijo backtracking**: `Optimization.l1Merit`,
  `Optimization.l1Merit_eq_obj_of_feasible`, `Optimization.l1Merit_mono_rho`,
  `Optimization.continuousAt_l1Merit`, `Optimization.continuousOn_l1Merit`,
  `Optimization.continuous_l1Merit`, `Optimization.l1MeritDirModel`,
  `Optimization.hasDerivWithinAt_l1Merit_line`,
  `Optimization.l1Merit_sub_le_of_noncrossing_inexact`,
  `Optimization.l1Merit_sub_le_of_noncrossing`,
  `Optimization.exists_l1Merit_sub_le_of_fderiv_lipschitzOn`,
  `Optimization.l1Merit_sub_le_of_linearized_feasible`,
  `Optimization.l1Merit_sub_le_of_quad_feasible`, `Optimization.backtrackArmijoExp`,
  `Optimization.backtrackArmijoExp_spec`, `Optimization.backtrackArmijoExp_min`,
  `Optimization.backtrackArmijoExp_eq_zero`,
  `Optimization.exists_armijo_backtrack_of_hasDerivWithinAt`, `Optimization.armijo_of_quad_bound`,
  `Optimization.exists_armijo_backtrack_of_quad_bound`,
  `Optimization.min_one_mul_le_pow_backtrackArmijoExp`,
  `Optimization.mul_le_pow_backtrackArmijoExp`, `Optimization.exists_armijo_backtrack_l1Merit`,
  `Optimization.mul_le_pow_backtrackArmijoExp_l1Merit_of_quad_bound`.
- **Concrete `Fin 2` witnesses**: `Optimization.exists_l1Merit_descent_witness_fin2`,
  `Optimization.exists_l1Violation_crossing_counterexample_fin2`,
  `Optimization.exists_not_armijo_of_ascent_l1Merit_fin2`.

## References

* Wanyu Bian, Yunmei Chen, Xiaojing Ye, Qingchao Zhang, *An Optimization-Based Meta-Learning
  Model for MRI Reconstruction with Diverse Dataset*, arXiv:2110.00715 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient RealInnerProductSpace NNReal

namespace Optimization

/-! ### 1. Smoothness, Descent Lemma, and Second-Order Taylor Remainder -/

section SmoothDescentNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_line {f : E → ℝ} {x d : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • d)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (fderiv ℝ f (x + t • d) d) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const d).const_add x)

/-- **Segment-based smoothness descent remainder**: if `f : E → ℝ` is Fréchet differentiable along
`x + [0, α] • d` (`α ≥ 0`) and `‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ ≤ L * t * ‖d‖` on `[0, α]`,
then `|f (x + α • d) - f x - α * fderiv ℝ f x d| ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2`. -/
theorem abs_sub_fderiv_le_of_fderiv_bound_segment {f : E → ℝ} {x d : E} {α L : ℝ}
    (hα : 0 ≤ α) (hdiff : ∀ t ∈ Icc 0 α, DifferentiableAt ℝ f (x + t • d))
    (hbound : ∀ t ∈ Icc 0 α, ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ ≤ L * t * ‖d‖) :
    |f (x + α • d) - f x - α * fderiv ℝ f x d| ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d) - f x - t * fderiv ℝ f x d
  let B : ℝ → ℝ := fun t ↦ (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hφ_deriv : ∀ t ∈ Icc 0 α,
      HasDerivAt φ (fderiv ℝ f (x + t • d) d - fderiv ℝ f x d) t := fun t ht ↦
    ((hasDerivAt_line (hdiff t ht)).sub_const (f x)).sub
      (by simpa using (hasDerivAt_id t).mul_const (fderiv ℝ f x d))
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (L * t * ‖d‖ ^ 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (by ring : (L / 2) * (2 * t) * ‖d‖ ^ 2 = L * t * ‖d‖ ^ 2) ▸
      (hsq.const_mul (L / 2)).mul_const (‖d‖ ^ 2)
  have habs_deriv : ∀ t ∈ Icc 0 α,
      |fderiv ℝ f (x + t • d) d - fderiv ℝ f x d| ≤ L * t * ‖d‖ ^ 2 := fun t ht ↦
    calc |fderiv ℝ f (x + t • d) d - fderiv ℝ f x d|
        = ‖(fderiv ℝ f (x + t • d) - fderiv ℝ f x) d‖ := by simp
      _ ≤ ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * t * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg d)
      _ = L * t * ‖d‖ ^ 2 := by ring
  have hmono_sub : MonotoneOn (fun t ↦ B t - φ t) (Icc 0 α) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
      (fun t ht ↦ ((hB_deriv t).fun_sub (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).fun_sub
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [((hB_deriv t).fun_sub (hφ_deriv t (interior_subset ht))).deriv]
        linarith [(abs_le.mp (habs_deriv t (interior_subset ht))).2]
  have hmono_add : MonotoneOn (fun t ↦ B t + φ t) (Icc 0 α) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 α)
      (fun t ht ↦ ((hB_deriv t).fun_add (hφ_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hB_deriv t).fun_add
        (hφ_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [((hB_deriv t).fun_add (hφ_deriv t (interior_subset ht))).deriv]
        linarith [(abs_le.mp (habs_deriv t (interior_subset ht))).1]
  have hle1 := hmono_sub (left_mem_Icc.mpr hα) (right_mem_Icc.mpr hα) hα
  have hle2 := hmono_add (left_mem_Icc.mpr hα) (right_mem_Icc.mpr hα) hα
  simp only [φ, B, zero_smul, add_zero, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hle1 hle2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Smoothness descent remainder from Lipschitz Fréchet derivative on a set containing the
segment**: if `x + [0, α] • d ⊆ S` (`α ≥ 0`), `f` is Fréchet differentiable on `S`, and
`‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L * ‖y - z‖` for all `y, z ∈ S`, then
`|f (x + α • d) - f x - α * fderiv ℝ f x d| ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2`. -/
theorem abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment {f : E → ℝ} {S : Set E} {x d : E} {α L : ℝ}
    (hα : 0 ≤ α) (hseg : ∀ t ∈ Icc 0 α, x + t • d ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L * ‖y - z‖) :
    |f (x + α • d) - f x - α * fderiv ℝ f x d| ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hxS : x ∈ S := by simpa using hseg 0 (left_mem_Icc.mpr hα)
  refine abs_sub_fderiv_le_of_fderiv_bound_segment hα (fun t ht ↦ hdiff _ (hseg t ht)) fun t ht ↦ ?_
  have hnorm : ‖(x + t • d) - x‖ = t * ‖d‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [hnorm, mul_assoc] using hlip (x + t • d) (hseg t ht) x hxS

private lemma segment_subset_of_convex {S : Set E} {x d : E} {α : ℝ}
    (hS : Convex ℝ S) (hα : 0 ≤ α) (hx : x ∈ S) (hxα : x + α • d ∈ S) :
    ∀ t ∈ Icc 0 α, x + t • d ∈ S := fun t ht ↦ by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simpa [le_antisymm ht.2 ht.1] using hx
  · have hmem : (1 - t / α) • x + (t / α) • (x + α • d) ∈ S :=
      hS hx hxα (sub_nonneg.mpr ((div_le_one hα_pos).mpr ht.2))
        (div_nonneg ht.1 hα_pos.le) (sub_add_cancel _ _)
    have heq : (1 - t / α) • x + (t / α) • (x + α • d) = x + t • d := by
      rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hα_pos.ne']; abel
    rwa [heq] at hmem

/-- **Convex-set descent remainder** for `LipschitzOnWith L (fderiv ℝ f) S`. -/
theorem abs_sub_fderiv_le_of_lipschitzOnWith_fderiv {f : E → ℝ} {S : Set E} {x d : E}
    {α : ℝ} {L : ℝ≥0} (hS : Convex ℝ S) (hα : 0 ≤ α) (hx : x ∈ S) (hxα : x + α • d ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z) (hlip : LipschitzOnWith L (fderiv ℝ f) S) :
    |f (x + α • d) - f x - α * fderiv ℝ f x d| ≤ ((L : ℝ) / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα (segment_subset_of_convex hS hα hx hxα) hdiff
    fun y hy z hz ↦ by simpa only [dist_eq_norm] using hlip.dist_le_mul y hy z hz

/-- **Second-order Taylor remainder from a uniform second-derivative bound** on convex `S`. -/
theorem abs_sub_fderiv_le_of_norm_second_fderiv_le {f : E → ℝ} {S : Set E} {x d : E} {α M : ℝ}
    (hS : Convex ℝ S) (hα : 0 ≤ α) (hx : x ∈ S) (hxα : x + α • d ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hdiff2 : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hM : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) :
    |f (x + α • d) - f x - α * fderiv ℝ f x d| ≤ (M / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα (segment_subset_of_convex hS hα hx hxα) hdiff
    fun _ hy _ hz ↦ hS.norm_image_sub_le_of_norm_fderiv_le hdiff2 hM hz hy

/-- **$C^2$ second-order Taylor remainder** on a convex set `S`. -/
theorem abs_sub_fderiv_le_of_contDiffAt {f : E → ℝ} {S : Set E} {x d : E} {α M : ℝ}
    (hS : Convex ℝ S) (hα : 0 ≤ α) (hx : x ∈ S) (hxα : x + α • d ∈ S)
    (hc2 : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    (hM : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) :
    |f (x + α • d) - f x - α * fderiv ℝ f x d| ≤ (M / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  abs_sub_fderiv_le_of_norm_second_fderiv_le hS hα hx hxα
    (fun z hz ↦ (hc2 z hz).differentiableAt (by norm_num))
    (fun z hz ↦ ((hc2 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hM

end SmoothDescentNormed

section SmoothDescentHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma norm_fderiv_sub_eq_norm_gradient_sub {f : E → ℝ} {y z : E}
    (hy : DifferentiableAt ℝ f y) (hz : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ f y - fderiv ℝ f z‖ = ‖∇ f y - ∇ f z‖ := by
  have hy_eq : fderiv ℝ f y = InnerProductSpace.toDual ℝ E (∇ f y) := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, hy.hasGradientAt.hasFDerivAt.fderiv]; simp
  have hz_eq : fderiv ℝ f z = InnerProductSpace.toDual ℝ E (∇ f z) := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, hz.hasGradientAt.hasFDerivAt.fderiv]; simp
  rw [hy_eq, hz_eq, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **Hilbert-space two-sided smoothness remainder**: if `x + [0, α] • d ⊆ S` (`α ≥ 0`), `f` is
differentiable on `S`, and `‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖` on `S`, then
`|f (x + α • d) - f x - α * ⟪∇ f x, d⟫_ℝ| ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2`. -/
theorem abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment {f : E → ℝ} {S : Set E}
    {x d : E} {α L : ℝ} (hα : 0 ≤ α) (hseg : ∀ t ∈ Icc 0 α, x + t • d ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) :
    |f (x + α • d) - f x - α * ⟪∇ f x, d⟫| ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hxS : x ∈ S := by simpa using hseg 0 (left_mem_Icc.mpr hα)
  have hinner : fderiv ℝ f x d = ⟪∇ f x, d⟫ := by
    rw [(hdiff x hxS).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  rw [← hinner]
  refine abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα hseg hdiff fun y hy z hz ↦ ?_
  rw [norm_fderiv_sub_eq_norm_gradient_sub (hdiff y hy) (hdiff z hz)]
  exact hlip y hy z hz

/-- **Hilbert-space descent lemma (segment form)**: if `x + [0, α] • d ⊆ S` (`α ≥ 0`), `f` is
differentiable on `S`, and `∇ f` is `L`-Lipschitz on `S`, then
`f (x + α • d) ≤ f x + α * ⟪∇ f x, d⟫_ℝ + (L / 2) * α ^ 2 * ‖d‖ ^ 2`. -/
theorem descent_lemma_of_gradient_lipschitzOn_segment {f : E → ℝ} {S : Set E}
    {x d : E} {α L : ℝ} (hα : 0 ≤ α) (hseg : ∀ t ∈ Icc 0 α, x + t • d ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) :
    f (x + α • d) ≤ f x + α * ⟪∇ f x, d⟫ + (L / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  linarith [(abs_le.mp
    (abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment hα hseg hdiff hlip)).2]

/-- **Hilbert-space descent lemma (convex-set `LipschitzOnWith` form)**. -/
theorem descent_lemma_of_lipschitzOnWith_gradient {f : E → ℝ} {S : Set E}
    {x d : E} {α : ℝ} {L : ℝ≥0} (hS : Convex ℝ S) (hα : 0 ≤ α) (hx : x ∈ S)
    (hxα : x + α • d ∈ S) (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : LipschitzOnWith L (∇ f) S) :
    f (x + α • d) ≤ f x + α * ⟪∇ f x, d⟫ + ((L : ℝ) / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  descent_lemma_of_gradient_lipschitzOn_segment hα (segment_subset_of_convex hS hα hx hxα) hdiff
    fun y hy z hz ↦ by simpa only [dist_eq_norm] using hlip.dist_le_mul y hy z hz

end SmoothDescentHilbert

/-! ### 2. Exact $\ell_1$ Constraint Violation and Directional Derivatives -/

section L1ViolationBasic

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Exact $\ell_1$ constraint violation
$\sum_i |h_i(x)| + \sum_j \max(c_j(x), 0)$ for $h_i(x) = 0$ and $c_j(x) \le 0$. -/
def l1Violation (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x : E) : ℝ :=
  (∑ i, |h i x|) + ∑ j, max (c j x) 0

theorem l1Violation_def (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) :
    l1Violation h c = fun x ↦ (∑ i, |h i x|) + ∑ j, max (c j x) 0 := rfl

@[simp, grind =]
theorem l1Violation_apply (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x : E) :
    l1Violation h c x = (∑ i, |h i x|) + ∑ j, max (c j x) 0 := rfl

/-- The exact $\ell_1$ constraint violation is everywhere nonnegative. -/
theorem l1Violation_nonneg (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x : E) :
    0 ≤ l1Violation h c x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- `l1Violation h c x = 0` iff all equalities vanish and all inequalities satisfy `c j x ≤ 0`. -/
theorem l1Violation_eq_zero_iff (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x : E) :
    l1Violation h c x = 0 ↔ (∀ i, h i x = 0) ∧ (∀ j, c j x ≤ 0) := by
  rw [l1Violation_apply, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_right _ _)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, max_eq_right_iff]

/-- Pointwise continuity of `Optimization.l1Violation`. -/
theorem continuousAt_l1Violation [TopologicalSpace E] {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {x : E} (hh : ∀ i, ContinuousAt (h i) x) (hc : ∀ j, ContinuousAt (c j) x) :
    ContinuousAt (l1Violation h c) x := by unfold l1Violation; fun_prop

/-- Continuity of `Optimization.l1Violation` on a set `S`. -/
theorem continuousOn_l1Violation [TopologicalSpace E] {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {S : Set E} (hh : ∀ i, ContinuousOn (h i) S) (hc : ∀ j, ContinuousOn (c j) S) :
    ContinuousOn (l1Violation h c) S := by unfold l1Violation; fun_prop

/-- Global continuity of `Optimization.l1Violation`. -/
theorem continuous_l1Violation [TopologicalSpace E] {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    (hh : ∀ i, Continuous (h i)) (hc : ∀ j, Continuous (c j)) :
    Continuous (l1Violation h c) := by unfold l1Violation; fun_prop

end L1ViolationBasic

section ScalarDirDeriv

/-- Exact right-hand directional derivative of `t ↦ |v + t * dv|` at `t = 0`. -/
noncomputable def absDirDeriv (v dv : ℝ) : ℝ :=
  if 0 < v then dv else if v < 0 then -dv else |dv|

theorem absDirDeriv_def (v dv : ℝ) :
    absDirDeriv v dv = if 0 < v then dv else if v < 0 then -dv else |dv| := rfl

@[simp, grind =] theorem absDirDeriv_of_pos {v : ℝ} (hv : 0 < v) (dv : ℝ) :
    absDirDeriv v dv = dv := by simp [absDirDeriv_def, hv]

@[simp, grind =] theorem absDirDeriv_of_neg {v : ℝ} (hv : v < 0) (dv : ℝ) :
    absDirDeriv v dv = -dv := by simp [absDirDeriv_def, hv, not_lt.mpr hv.le]

@[simp, grind =] theorem absDirDeriv_zero (dv : ℝ) : absDirDeriv 0 dv = |dv| := by
  simp [absDirDeriv_def]

@[simp, grind =] theorem absDirDeriv_zero_right (v : ℝ) : absDirDeriv v 0 = 0 := by
  simp [absDirDeriv_def]

/-- Positive homogeneity of `Optimization.absDirDeriv` in the direction `dv`. -/
theorem absDirDeriv_mul_nonneg (v dv : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    absDirDeriv v (t * dv) = t * absDirDeriv v dv := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · simp [hv, mul_neg]
  · simp [abs_mul, abs_of_nonneg ht]
  · simp [hv]

/-- Unconditional magnitude bound `|absDirDeriv v dv| ≤ |dv|`. -/
theorem abs_absDirDeriv_le (v dv : ℝ) : |absDirDeriv v dv| ≤ |dv| := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · simp [hv]
  · simp
  · simp [hv]

/-- Unconditional convexity upper bound `absDirDeriv v dv ≤ |v + dv| - |v|`. -/
theorem absDirDeriv_le_abs_add_sub (v dv : ℝ) : absDirDeriv v dv ≤ |v + dv| - |v| := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [absDirDeriv_of_neg hv, abs_of_neg hv]; linarith [neg_le_abs (v + dv)]
  · simp
  · rw [absDirDeriv_of_pos hv, abs_of_pos hv]; linarith [le_abs_self (v + dv)]

/-- Under exact linearization `v + dv = 0`, `absDirDeriv v dv = -|v|`. -/
theorem absDirDeriv_of_add_eq_zero {v dv : ℝ} (h : v + dv = 0) :
    absDirDeriv v dv = -|v| := by
  have hdv : dv = -v := eq_neg_of_add_eq_zero_right h
  subst hdv
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [absDirDeriv_of_neg hv, abs_of_neg hv]
  · simp
  · rw [absDirDeriv_of_pos hv, abs_of_pos hv]

/-- Exact linear-step identity for `|v + α * dv|` under `v ≠ 0 → α * |dv| ≤ |v|`. -/
theorem abs_add_mul_eq_add_mul_absDirDeriv {v dv α : ℝ} (hα : 0 ≤ α)
    (hnc : v ≠ 0 → α * |dv| ≤ |v|) :
    |v + α * dv| = |v| + α * absDirDeriv v dv := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hbound : α * |dv| ≤ -v := by simpa [abs_of_neg hv] using hnc hv.ne
    have hnonpos : v + α * dv ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (le_abs_self dv) hα; linarith
    rw [abs_of_nonpos hnonpos, abs_of_neg hv, absDirDeriv_of_neg hv]; ring
  · rw [zero_add, abs_zero, zero_add, absDirDeriv_zero, abs_mul, abs_of_nonneg hα]
  · have hbound : α * |dv| ≤ v := by simpa [abs_of_pos hv] using hnc hv.ne'
    have hnonneg : 0 ≤ v + α * dv := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le dv) hα; linarith
    rw [abs_of_nonneg hnonneg, abs_of_pos hv, absDirDeriv_of_pos hv]

/-- Convexity bound `|v + α * dv| ≤ (1 - α) * |v| + α * |v + dv|` for `α ∈ [0, 1]`. -/
theorem abs_add_mul_le_convex (v dv : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |v + α * dv| ≤ (1 - α) * |v| + α * |v + dv| := by
  rw [show v + α * dv = (1 - α) * v + α * (v + dv) by ring]
  exact (abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])

/-- Exact right-hand directional derivative of `t ↦ max (v + t * dv) 0` at `t = 0`. -/
noncomputable def posPartDirDeriv (v dv : ℝ) : ℝ :=
  if 0 < v then dv else if v < 0 then 0 else max dv 0

theorem posPartDirDeriv_def (v dv : ℝ) :
    posPartDirDeriv v dv = if 0 < v then dv else if v < 0 then 0 else max dv 0 := rfl

@[simp, grind =] theorem posPartDirDeriv_of_pos {v : ℝ} (hv : 0 < v) (dv : ℝ) :
    posPartDirDeriv v dv = dv := by simp [posPartDirDeriv_def, hv]

@[simp, grind =] theorem posPartDirDeriv_of_neg {v : ℝ} (hv : v < 0) (dv : ℝ) :
    posPartDirDeriv v dv = 0 := by simp [posPartDirDeriv_def, hv, not_lt.mpr hv.le]

@[simp, grind =] theorem posPartDirDeriv_zero (dv : ℝ) : posPartDirDeriv 0 dv = max dv 0 := by
  simp [posPartDirDeriv_def]

@[simp, grind =] theorem posPartDirDeriv_zero_right (v : ℝ) : posPartDirDeriv v 0 = 0 := by
  simp [posPartDirDeriv_def]

/-- Positive homogeneity of `Optimization.posPartDirDeriv` in the direction `dv`. -/
theorem posPartDirDeriv_mul_nonneg (v dv : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    posPartDirDeriv v (t * dv) = t * posPartDirDeriv v dv := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · simp [hv]
  · simp [mul_max_of_nonneg _ _ ht]
  · simp [hv]

/-- Unconditional magnitude bound `|posPartDirDeriv v dv| ≤ |dv|`. -/
theorem abs_posPartDirDeriv_le (v dv : ℝ) : |posPartDirDeriv v dv| ≤ |dv| := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · simp [hv]
  · rw [posPartDirDeriv_zero, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self dv) (abs_nonneg dv)
  · simp [hv]

/-- Unconditional convexity upper bound `posPartDirDeriv v dv ≤ max (v + dv) 0 - max v 0`. -/
theorem posPartDirDeriv_le_max_add_sub (v dv : ℝ) :
    posPartDirDeriv v dv ≤ max (v + dv) 0 - max v 0 := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [posPartDirDeriv_of_neg hv, max_eq_right hv.le, sub_zero]; exact le_max_right _ _
  · simp
  · rw [posPartDirDeriv_of_pos hv, max_eq_left hv.le]; linarith [le_max_left (v + dv) 0]

/-- Under linearized inequality feasibility `v + dv ≤ 0`, `posPartDirDeriv v dv ≤ -max v 0`. -/
theorem posPartDirDeriv_le_neg_max_of_add_nonpos {v dv : ℝ} (h : v + dv ≤ 0) :
    posPartDirDeriv v dv ≤ -max v 0 := by
  have hle := posPartDirDeriv_le_max_add_sub v dv
  rwa [max_eq_right h, zero_sub] at hle

/-- Exact linear-step identity for `max (v + α * dv) 0` under `v ≠ 0 → α * |dv| ≤ |v|`. -/
theorem max_add_mul_zero_eq_add_mul_posPartDirDeriv {v dv α : ℝ} (hα : 0 ≤ α)
    (hnc : v ≠ 0 → α * |dv| ≤ |v|) :
    max (v + α * dv) 0 = max v 0 + α * posPartDirDeriv v dv := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hbound : α * |dv| ≤ -v := by simpa [abs_of_neg hv] using hnc hv.ne
    have hnonpos : v + α * dv ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (le_abs_self dv) hα; linarith
    rw [max_eq_right hnonpos, max_eq_right hv.le, posPartDirDeriv_of_neg hv, mul_zero, add_zero]
  · rw [zero_add, max_self, zero_add, posPartDirDeriv_zero, mul_max_of_nonneg _ _ hα, mul_zero]
  · have hbound : α * |dv| ≤ v := by simpa [abs_of_pos hv] using hnc hv.ne'
    have hnonneg : 0 ≤ v + α * dv := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le dv) hα; linarith
    rw [max_eq_left hnonneg, max_eq_left hv.le, posPartDirDeriv_of_pos hv]

/-- Convexity bound `max (v + α * dv) 0 ≤ (1 - α) * max v 0 + α * max (v + dv) 0` on `[0, 1]`. -/
theorem max_add_mul_zero_le_convex (v dv : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    max (v + α * dv) 0 ≤ (1 - α) * max v 0 + α * max (v + dv) 0 := by
  rw [show v + α * dv = (1 - α) * v + α * (v + dv) by ring]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hα1))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hα0))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (le_max_right _ _))
      (mul_nonneg hα0 (le_max_right _ _)))

/-- Perturbation bound `max (a + b) 0 ≤ max a 0 + |b|`. -/
theorem max_add_zero_le (a b : ℝ) : max (a + b) 0 ≤ max a 0 + |b| :=
  max_le (add_le_add (le_max_left a 0) (le_abs_self b))
    (add_nonneg (le_max_right a 0) (abs_nonneg b))

end ScalarDirDeriv

section L1ViolationCalculus

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact right-hand directional derivative of `t ↦ |r (x + t • d)|` at `t = 0`. -/
theorem hasDerivWithinAt_abs_line {r : E → ℝ} {x d : E} (hr : DifferentiableAt ℝ r x) :
    HasDerivWithinAt (fun t : ℝ ↦ |r (x + t • d)|)
      (absDirDeriv (r x) (fderiv ℝ r x d)) (Ici 0) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ r (x + t • d)) (fderiv ℝ r x d) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_line (f := r) (x := x) (d := d) (t := (0 : ℝ))
      (by simpa only [zero_smul, add_zero] using hr)
  rcases lt_trichotomy (r x) 0 with hneg | hzero | hpos
  · rw [absDirDeriv_of_neg hneg]
    have hcomp : HasDerivAt (fun t : ℝ ↦ |r (x + t • d)|) (-fderiv ℝ r x d) 0 := by
      simpa only [Function.comp_def, neg_one_mul] using
        (hasDerivAt_abs_neg (x := r (x + (0 : ℝ) • d)) (by simpa using hneg)).comp 0 hγ
    exact hcomp.hasDerivWithinAt
  · rw [hzero, absDirDeriv_zero, hasDerivWithinAt_iff_tendsto_slope,
      show Ici (0 : ℝ) \ {0} = Ioi 0 by ext t; simp [lt_iff_le_and_ne, ne_comm]]
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (r (x + t • d) - r x)) (𝓝[>] 0) (𝓝 (fderiv ℝ r x d)) := by
      simpa [zero_add, zero_smul, add_zero, smul_eq_mul] using hγ.tendsto_slope_zero_right
    have h2 : Tendsto (fun t : ℝ ↦ |t⁻¹ * (r (x + t • d) - r x)|) (𝓝[>] 0)
        (𝓝 |fderiv ℝ r x d|) := (continuous_abs.tendsto _).comp h1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, hzero, abs_zero, abs_mul,
      abs_inv, abs_of_pos ht, div_eq_inv_mul]
  · rw [absDirDeriv_of_pos hpos]
    have hcomp : HasDerivAt (fun t : ℝ ↦ |r (x + t • d)|) (fderiv ℝ r x d) 0 := by
      simpa only [Function.comp_def, one_mul] using
        (hasDerivAt_abs_pos (x := r (x + (0 : ℝ) • d)) (by simpa using hpos)).comp 0 hγ
    exact hcomp.hasDerivWithinAt

/-- Exact right-hand directional derivative of `t ↦ max (r (x + t • d)) 0` at `t = 0`. -/
theorem hasDerivWithinAt_posPart_line {r : E → ℝ} {x d : E} (hr : DifferentiableAt ℝ r x) :
    HasDerivWithinAt (fun t : ℝ ↦ max (r (x + t • d)) 0)
      (posPartDirDeriv (r x) (fderiv ℝ r x d)) (Ici 0) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ r (x + t • d)) (fderiv ℝ r x d) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_line (f := r) (x := x) (d := d) (t := (0 : ℝ))
      (by simpa only [zero_smul, add_zero] using hr)
  rcases lt_trichotomy (r x) 0 with hneg | hzero | hpos
  · rw [posPartDirDeriv_of_neg hneg]
    have hev := hγ.continuousAt.eventually (Iio_mem_nhds (by simpa using hneg))
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun _ ht ↦ max_eq_right ht.le)).hasDerivWithinAt
  · rw [hzero, posPartDirDeriv_zero, hasDerivWithinAt_iff_tendsto_slope,
      show Ici (0 : ℝ) \ {0} = Ioi 0 by ext t; simp [lt_iff_le_and_ne, ne_comm]]
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (r (x + t • d) - r x)) (𝓝[>] 0) (𝓝 (fderiv ℝ r x d)) := by
      simpa [zero_add, zero_smul, add_zero, smul_eq_mul] using hγ.tendsto_slope_zero_right
    have h2 : Tendsto (fun t : ℝ ↦ max (t⁻¹ * (r (x + t • d) - r x)) 0) (𝓝[>] 0)
        (𝓝 (max (fderiv ℝ r x d) 0)) :=
      ((continuous_id.max continuous_const).tendsto _).comp h1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, hzero, max_self, div_eq_inv_mul,
      mul_max_of_nonneg _ _ (inv_nonneg.mpr ht.le), mul_zero]
  · rw [posPartDirDeriv_of_pos hpos]
    have hev := hγ.continuousAt.eventually (Ioi_mem_nhds (by simpa using hpos))
    exact (hγ.congr_of_eventuallyEq (hev.mono fun _ ht ↦ max_eq_left ht.le)).hasDerivWithinAt

/-- Existence of a positive non-crossing step-length threshold `αBar ∈ (0, αMax]` for finitely many
constraints at `(x, d)`. -/
theorem exists_noncrossing_threshold [Finite ιEq] [Finite ιIneq] (h : ιEq → E → ℝ)
    (c : ιIneq → E → ℝ) (x d : E) {αMax : ℝ} (hαMax : 0 < αMax) :
    ∃ αBar : ℝ, 0 < αBar ∧ αBar ≤ αMax ∧
      ∀ α ∈ Icc 0 αBar,
        (∀ i, h i x ≠ 0 → α * |fderiv ℝ (h i) x d| ≤ |h i x|) ∧
        (∀ j, c j x ≠ 0 → α * |fderiv ℝ (c j) x d| ≤ |c j x|) := by
  classical
  let _ : Fintype ιEq := Fintype.ofFinite ιEq
  let _ : Fintype ιIneq := Fintype.ofFinite ιIneq
  let sEq : Finset ℝ :=
    Finset.univ.image fun i ↦ if h i x = 0 then αMax else |h i x| / (|fderiv ℝ (h i) x d| + 1)
  let sIneq : Finset ℝ :=
    Finset.univ.image fun j ↦ if c j x = 0 then αMax else |c j x| / (|fderiv ℝ (c j) x d| + 1)
  let S : Finset ℝ := insert αMax (sEq ∪ sIneq)
  have hSne : S.Nonempty := ⟨αMax, Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hSne, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _),
    fun α hα ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
  · rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hαMax
    · rcases Finset.mem_union.mp hr' with hEq | hIneq
      · rcases Finset.mem_image.mp hEq with ⟨i, _, rfl⟩
        split_ifs with hi
        · exact hαMax
        · exact div_pos (abs_pos.mpr hi) (by positivity)
      · rcases Finset.mem_image.mp hIneq with ⟨j, _, rfl⟩
        split_ifs with hj
        · exact hαMax
        · exact div_pos (abs_pos.mpr hj) (by positivity)
  · have hmem : |h i x| / (|fderiv ℝ (h i) x d| + 1) ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩))
    have hα_le := hα.2.trans (Finset.min'_le _ _ hmem)
    exact (mul_le_mul_of_nonneg_left (by linarith) hα.1).trans
      ((le_div_iff₀ (by positivity : 0 < |fderiv ℝ (h i) x d| + 1)).mp hα_le)
  · have hmem : |c j x| / (|fderiv ℝ (c j) x d| + 1) ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩))
    have hα_le := hα.2.trans (Finset.min'_le _ _ hmem)
    exact (mul_le_mul_of_nonneg_left (by linarith) hα.1).trans
      ((le_div_iff₀ (by positivity : 0 < |fderiv ℝ (c j) x d| + 1)).mp hα_le)

variable [Fintype ιEq] [Fintype ιIneq]

/-- Exact right-hand directional derivative of `Optimization.l1Violation` at `x` along `d`. -/
noncomputable def l1ViolationDirDeriv (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x d : E) : ℝ :=
  (∑ i, absDirDeriv (h i x) (fderiv ℝ (h i) x d)) +
    ∑ j, posPartDirDeriv (c j x) (fderiv ℝ (c j) x d)

theorem l1ViolationDirDeriv_def (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x d : E) :
    l1ViolationDirDeriv h c x d =
      (∑ i, absDirDeriv (h i x) (fderiv ℝ (h i) x d)) +
        ∑ j, posPartDirDeriv (c j x) (fderiv ℝ (c j) x d) := rfl

@[simp, grind =] theorem l1ViolationDirDeriv_zero_dir (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ)
    (x : E) : l1ViolationDirDeriv h c x 0 = 0 := by simp [l1ViolationDirDeriv_def]

/-- Positive homogeneity of `Optimization.l1ViolationDirDeriv` in the direction `d`. -/
theorem l1ViolationDirDeriv_smul_nonneg (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x d : E)
    {t : ℝ} (ht : 0 ≤ t) :
    l1ViolationDirDeriv h c x (t • d) = t * l1ViolationDirDeriv h c x d := by
  simp only [l1ViolationDirDeriv_def, map_smul, smul_eq_mul, absDirDeriv_mul_nonneg _ _ ht,
    posPartDirDeriv_mul_nonneg _ _ ht, ← Finset.mul_sum, ← mul_add]

/-- Exact right-hand derivative of `t ↦ l1Violation h c (x + t • d)` at `t = 0`. -/
theorem hasDerivWithinAt_l1Violation_line {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ} {x d : E}
    (hh : ∀ i, DifferentiableAt ℝ (h i) x) (hc : ∀ j, DifferentiableAt ℝ (c j) x) :
    HasDerivWithinAt (fun t : ℝ ↦ l1Violation h c (x + t • d))
      (l1ViolationDirDeriv h c x d) (Ici 0) 0 :=
  (HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_abs_line (hh i)).add
    (HasDerivWithinAt.fun_sum fun j _ ↦ hasDerivWithinAt_posPart_line (hc j))

/-- Unconditional upper bound on `Optimization.l1ViolationDirDeriv` by the linearized constraint
violation minus the current $\ell_1$ violation. -/
theorem l1ViolationDirDeriv_le_linearized (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (x d : E) :
    l1ViolationDirDeriv h c x d ≤
      -l1Violation h c x + (∑ i, |h i x + fderiv ℝ (h i) x d|) +
        ∑ j, max (c j x + fderiv ℝ (c j) x d) 0 := by
  have hEq : ∑ i, absDirDeriv (h i x) (fderiv ℝ (h i) x d) ≤
      (∑ i, |h i x + fderiv ℝ (h i) x d|) - ∑ i, |h i x| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ absDirDeriv_le_abs_add_sub _ _
  have hIneq : ∑ j, posPartDirDeriv (c j x) (fderiv ℝ (c j) x d) ≤
      (∑ j, max (c j x + fderiv ℝ (c j) x d) 0) - ∑ j, max (c j x) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ posPartDirDeriv_le_max_add_sub _ _
  rw [l1ViolationDirDeriv_def, l1Violation_apply]; linarith

/-- Under SQP linearized feasibility (`h i x + D h_i(x) d = 0` and `c j x + D c_j(x) d ≤ 0`),
`l1ViolationDirDeriv h c x d ≤ -l1Violation h c x`. -/
theorem l1ViolationDirDeriv_le_neg_l1Violation {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ} {x d : E}
    (hEq : ∀ i, h i x + fderiv ℝ (h i) x d = 0)
    (hIneq : ∀ j, c j x + fderiv ℝ (c j) x d ≤ 0) :
    l1ViolationDirDeriv h c x d ≤ -l1Violation h c x := by
  have hlin := l1ViolationDirDeriv_le_linearized h c x d
  have hsum1 : ∑ i, |h i x + fderiv ℝ (h i) x d| = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hEq i, abs_zero]
  have hsum2 : ∑ j, max (c j x + fderiv ℝ (c j) x d) 0 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ max_eq_right (hIneq j)
  linarith

/-- Under quadratically corrected feasibility (`h i x + D h_i(x) d + qh i = 0` and
`c j x + D c_j(x) d + qc j ≤ 0`), `l1ViolationDirDeriv` is bounded by
`-l1Violation h c x + (∑ i, |qh i|) + ∑ j, max (-qc j) 0`. -/
theorem l1ViolationDirDeriv_le_of_quad_feasible {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {qh : ιEq → ℝ} {qc : ιIneq → ℝ} {x d : E}
    (hEq : ∀ i, h i x + fderiv ℝ (h i) x d + qh i = 0)
    (hIneq : ∀ j, c j x + fderiv ℝ (c j) x d + qc j ≤ 0) :
    l1ViolationDirDeriv h c x d ≤
      -l1Violation h c x + (∑ i, |qh i|) + ∑ j, max (-qc j) 0 := by
  have hlin := l1ViolationDirDeriv_le_linearized h c x d
  have hsum1 : ∑ i, |h i x + fderiv ℝ (h i) x d| = ∑ i, |qh i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [eq_neg_of_add_eq_zero_left (hEq i), abs_neg]
  have hsum2 : ∑ j, max (c j x + fderiv ℝ (c j) x d) 0 ≤ ∑ j, max (-qc j) 0 :=
    Finset.sum_le_sum fun j _ ↦ max_le_max_right 0 (by linarith [hIneq j])
  linarith

/-- Absolute-value corollary of `Optimization.l1ViolationDirDeriv_le_of_quad_feasible`. -/
theorem l1ViolationDirDeriv_le_of_quad_feasible_abs {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {qh : ιEq → ℝ} {qc : ιIneq → ℝ} {x d : E}
    (hEq : ∀ i, h i x + fderiv ℝ (h i) x d + qh i = 0)
    (hIneq : ∀ j, c j x + fderiv ℝ (c j) x d + qc j ≤ 0) :
    l1ViolationDirDeriv h c x d ≤ -l1Violation h c x + (∑ i, |qh i|) + ∑ j, |qc j| := by
  have hq := l1ViolationDirDeriv_le_of_quad_feasible hEq hIneq
  have hsum : ∑ j, max (-qc j) 0 ≤ ∑ j, |qc j| :=
    Finset.sum_le_sum fun j _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
  linarith

/-- **Exact non-crossing $\ell_1$ violation remainder**: whenever `α ≥ 0` satisfies the
non-crossing condition for each nonzero constraint value and each constraint admits a quadratic
Taylor remainder at step `α`, the $\ell_1$ violation obeys the directional-derivative bound. -/
theorem l1Violation_add_smul_le_of_noncrossing {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {x d : E} {α : ℝ} (hα : 0 ≤ α)
    (hncEq : ∀ i, h i x ≠ 0 → α * |fderiv ℝ (h i) x d| ≤ |h i x|)
    (hncIneq : ∀ j, c j x ≠ 0 → α * |fderiv ℝ (c j) x d| ≤ |c j x|)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Violation h c (x + α • d) ≤
      l1Violation h c x + α * l1ViolationDirDeriv h c x d +
        (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hEq : ∑ i, |h i (x + α • d)| ≤
      (∑ i, |h i x|) + α * (∑ i, absDirDeriv (h i x) (fderiv ℝ (h i) x d)) +
        ((∑ i, Mh i) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    have hterm : ∀ i, |h i (x + α • d)| ≤
        |h i x| + α * absDirDeriv (h i x) (fderiv ℝ (h i) x d) +
          (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2 := fun i ↦ by
      have h1 : |h i (x + α • d)| ≤ |h i x + α * fderiv ℝ (h i) x d| +
          |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| := by
        conv_lhs => rw [show h i (x + α • d) = (h i x + α * fderiv ℝ (h i) x d) +
          (h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d) by ring]
        exact abs_add_le _ _
      rw [abs_add_mul_eq_add_mul_absDirDeriv hα (hncEq i)] at h1; linarith [hremEq i]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  have hIneq : ∑ j, max (c j (x + α • d)) 0 ≤
      (∑ j, max (c j x) 0) + α * (∑ j, posPartDirDeriv (c j x) (fderiv ℝ (c j) x d)) +
        ((∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    have hterm : ∀ j, max (c j (x + α • d)) 0 ≤
        max (c j x) 0 + α * posPartDirDeriv (c j x) (fderiv ℝ (c j) x d) +
          (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2 := fun j ↦ by
      have h1 : max (c j (x + α • d)) 0 ≤ max (c j x + α * fderiv ℝ (c j) x d) 0 +
          |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| := by
        conv_lhs => rw [show c j (x + α • d) = (c j x + α * fderiv ℝ (c j) x d) +
          (c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d) by ring]
        exact max_add_zero_le _ _
      rw [max_add_mul_zero_eq_add_mul_posPartDirDeriv hα (hncIneq j)] at h1; linarith [hremIneq j]
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  rw [l1Violation_apply, l1Violation_apply, l1ViolationDirDeriv_def]; linarith

/-- **Local exact directional-derivative remainder for `Optimization.l1Violation`** under Lipschitz
Fréchet derivatives on a set containing `x + [0, αMax] • d` (`αMax > 0`). -/
theorem exists_l1Violation_add_smul_le_of_fderiv_lipschitzOn {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {S : Set E} {x d : E} {αMax : ℝ} (hαMax : 0 < αMax)
    (hseg : ∀ t ∈ Icc 0 αMax, x + t • d ∈ S)
    (hdiffEq : ∀ i, ∀ z ∈ S, DifferentiableAt ℝ (h i) z)
    (hdiffIneq : ∀ j, ∀ z ∈ S, DifferentiableAt ℝ (c j) z)
    (hlipEq : ∀ i, ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ (h i) y - fderiv ℝ (h i) z‖ ≤ Mh i * ‖y - z‖)
    (hlipIneq : ∀ j, ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ (c j) y - fderiv ℝ (c j) z‖ ≤ Mc j * ‖y - z‖) :
    ∃ αBar : ℝ, 0 < αBar ∧ αBar ≤ αMax ∧
      ∀ α ∈ Icc 0 αBar,
        l1Violation h c (x + α • d) ≤
          l1Violation h c x + α * l1ViolationDirDeriv h c x d +
            (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  obtain ⟨αBar, hαBar_pos, hαBar_le, hnc⟩ := exists_noncrossing_threshold h c x d hαMax
  refine ⟨αBar, hαBar_pos, hαBar_le, fun α hα ↦ ?_⟩
  have hseg_α : ∀ t ∈ Icc 0 α, x + t • d ∈ S := fun t ht ↦
    hseg t ⟨ht.1, ht.2.trans (hα.2.trans hαBar_le)⟩
  exact l1Violation_add_smul_le_of_noncrossing hα.1 (hnc α hα).1 (hnc α hα).2
    (fun i ↦ abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα.1 hseg_α (hdiffEq i) (hlipEq i))
    (fun j ↦ abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα.1 hseg_α (hdiffIneq j)
      (hlipIneq j))

/-- **Uniform-step convexity remainder for `Optimization.l1Violation` on `[0, 1]`**: valid for
every `α ∈ [0, 1]` without any non-crossing threshold. -/
theorem l1Violation_add_smul_le_convex {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {x d : E} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Violation h c (x + α • d) ≤
      (1 - α) * l1Violation h c x +
        α * ((∑ i, |h i x + fderiv ℝ (h i) x d|) + ∑ j, max (c j x + fderiv ℝ (c j) x d) 0) +
        (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hEq : ∑ i, |h i (x + α • d)| ≤
      (1 - α) * (∑ i, |h i x|) + α * (∑ i, |h i x + fderiv ℝ (h i) x d|) +
        ((∑ i, Mh i) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    have hterm : ∀ i, |h i (x + α • d)| ≤ (1 - α) * |h i x| + α * |h i x + fderiv ℝ (h i) x d| +
        (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2 := fun i ↦ by
      have h1 : |h i (x + α • d)| ≤ |h i x + α * fderiv ℝ (h i) x d| +
          |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| := by
        conv_lhs => rw [show h i (x + α • d) = (h i x + α * fderiv ℝ (h i) x d) +
          (h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d) by ring]
        exact abs_add_le _ _
      linarith [abs_add_mul_le_convex (h i x) (fderiv ℝ (h i) x d) hα0 hα1, hremEq i]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  have hIneq : ∑ j, max (c j (x + α • d)) 0 ≤
      (1 - α) * (∑ j, max (c j x) 0) + α * (∑ j, max (c j x + fderiv ℝ (c j) x d) 0) +
        ((∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    have hterm : ∀ j, max (c j (x + α • d)) 0 ≤ (1 - α) * max (c j x) 0 +
        α * max (c j x + fderiv ℝ (c j) x d) 0 + (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2 := fun j ↦ by
      have h1 : max (c j (x + α • d)) 0 ≤ max (c j x + α * fderiv ℝ (c j) x d) 0 +
          |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| := by
        conv_lhs => rw [show c j (x + α • d) = (c j x + α * fderiv ℝ (c j) x d) +
          (c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d) by ring]
        exact max_add_zero_le _ _
      linarith [max_add_mul_zero_le_convex (c j x) (fderiv ℝ (c j) x d) hα0 hα1, hremIneq j]
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  rw [l1Violation_apply, l1Violation_apply]; linarith

/-- Uniform-step $\ell_1$ violation decrease on `[0, 1]` under linearized constraint feasibility. -/
theorem l1Violation_add_smul_le_of_linearized_feasible {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {x d : E} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hEq : ∀ i, h i x + fderiv ℝ (h i) x d = 0)
    (hIneq : ∀ j, c j x + fderiv ℝ (c j) x d ≤ 0)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Violation h c (x + α • d) ≤
      (1 - α) * l1Violation h c x + (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hconv := l1Violation_add_smul_le_convex hα0 hα1 hremEq hremIneq
  have hsum1 : ∑ i, |h i x + fderiv ℝ (h i) x d| = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hEq i, abs_zero]
  have hsum2 : ∑ j, max (c j x + fderiv ℝ (c j) x d) 0 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ max_eq_right (hIneq j)
  rwa [hsum1, hsum2, add_zero, mul_zero, add_zero] at hconv

/-- Uniform-step $\ell_1$ violation bound on `[0, 1]` under quadratically corrected feasibility. -/
theorem l1Violation_add_smul_le_of_quad_feasible {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {qh : ιEq → ℝ} {qc : ιIneq → ℝ} {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {x d : E} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hEq : ∀ i, h i x + fderiv ℝ (h i) x d + qh i = 0)
    (hIneq : ∀ j, c j x + fderiv ℝ (c j) x d + qc j ≤ 0)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Violation h c (x + α • d) ≤
      (1 - α) * l1Violation h c x + α * ((∑ i, |qh i|) + ∑ j, max (-qc j) 0) +
        (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hconv := l1Violation_add_smul_le_convex hα0 hα1 hremEq hremIneq
  have hsum1 : ∑ i, |h i x + fderiv ℝ (h i) x d| = ∑ i, |qh i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [eq_neg_of_add_eq_zero_left (hEq i), abs_neg]
  have hsum2 : ∑ j, max (c j x + fderiv ℝ (c j) x d) 0 ≤ ∑ j, max (-qc j) 0 :=
    Finset.sum_le_sum fun j _ ↦ max_le_max_right 0 (by linarith [hIneq j])
  have hmul : α * ((∑ i, |h i x + fderiv ℝ (h i) x d|) + ∑ j, max (c j x + fderiv ℝ (c j) x d) 0) ≤
      α * ((∑ i, |qh i|) + ∑ j, max (-qc j) 0) := mul_le_mul_of_nonneg_left (by linarith) hα0
  linarith

end L1ViolationCalculus

/-! ### 3. Exact $\ell_1$ Merit Function and Armijo Backtracking -/

section L1MeritBasic

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Exact $\ell_1$ merit function $\Phi_\rho(x) = F(x) + \rho\, V(x)$. -/
def l1Merit (F : E → ℝ) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (ρ : ℝ) (x : E) : ℝ :=
  F x + ρ * l1Violation h c x

theorem l1Merit_def (F : E → ℝ) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (ρ : ℝ) :
    l1Merit F h c ρ = fun x ↦ F x + ρ * l1Violation h c x := rfl

@[simp, grind =] theorem l1Merit_apply (F : E → ℝ) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (ρ : ℝ)
    (x : E) : l1Merit F h c ρ x = F x + ρ * l1Violation h c x := rfl

/-- At a feasible point, `Optimization.l1Merit` coincides with `F x`. -/
theorem l1Merit_eq_obj_of_feasible (F : E → ℝ) {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ} (ρ : ℝ)
    {x : E} (hEq : ∀ i, h i x = 0) (hIneq : ∀ j, c j x ≤ 0) :
    l1Merit F h c ρ x = F x := by
  rw [l1Merit_apply, (l1Violation_eq_zero_iff h c x).mpr ⟨hEq, hIneq⟩, mul_zero, add_zero]

/-- Monotonicity of `Optimization.l1Merit` with respect to the penalty parameter `ρ`. -/
theorem l1Merit_mono_rho (F : E → ℝ) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (x : E) : l1Merit F h c ρ₁ x ≤ l1Merit F h c ρ₂ x := by
  rw [l1Merit_apply, l1Merit_apply]; gcongr; exact l1Violation_nonneg h c x

/-- Pointwise continuity of `Optimization.l1Merit`. -/
theorem continuousAt_l1Merit [TopologicalSpace E] {F : E → ℝ} {h : ιEq → E → ℝ}
    {c : ιIneq → E → ℝ} (ρ : ℝ) {x : E} (hF : ContinuousAt F x)
    (hh : ∀ i, ContinuousAt (h i) x) (hc : ∀ j, ContinuousAt (c j) x) :
    ContinuousAt (l1Merit F h c ρ) x :=
  hF.add (continuousAt_const.mul (continuousAt_l1Violation hh hc))

/-- Continuity of `Optimization.l1Merit` on a set `S`. -/
theorem continuousOn_l1Merit [TopologicalSpace E] {F : E → ℝ} {h : ιEq → E → ℝ}
    {c : ιIneq → E → ℝ} (ρ : ℝ) {S : Set E} (hF : ContinuousOn F S)
    (hh : ∀ i, ContinuousOn (h i) S) (hc : ∀ j, ContinuousOn (c j) S) :
    ContinuousOn (l1Merit F h c ρ) S :=
  hF.add (continuousOn_const.mul (continuousOn_l1Violation hh hc))

/-- Global continuity of `Optimization.l1Merit`. -/
theorem continuous_l1Merit [TopologicalSpace E] {F : E → ℝ} {h : ιEq → E → ℝ}
    {c : ιIneq → E → ℝ} (ρ : ℝ) (hF : Continuous F) (hh : ∀ i, Continuous (h i))
    (hc : ∀ j, Continuous (c j)) : Continuous (l1Merit F h c ρ) :=
  hF.add (continuous_const.mul (continuous_l1Violation hh hc))

end L1MeritBasic

section L1MeritDirectional

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Directional derivative model `⟪g, d⟫_ℝ + ρ * l1ViolationDirDeriv h c x d` of `l1Merit`. -/
noncomputable def l1MeritDirModel (g : E) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (ρ : ℝ)
    (x d : E) : ℝ :=
  ⟪g, d⟫ + ρ * l1ViolationDirDeriv h c x d

theorem l1MeritDirModel_def (g : E) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (ρ : ℝ) (x d : E) :
    l1MeritDirModel g h c ρ x d = ⟪g, d⟫ + ρ * l1ViolationDirDeriv h c x d := rfl

@[simp, grind =] theorem l1MeritDirModel_zero_dir (g : E) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ)
    (ρ : ℝ) (x : E) : l1MeritDirModel g h c ρ x 0 = 0 := by simp [l1MeritDirModel_def]

/-- Positive homogeneity of `Optimization.l1MeritDirModel` in the direction `d`. -/
theorem l1MeritDirModel_smul_nonneg (g : E) (h : ιEq → E → ℝ) (c : ιIneq → E → ℝ) (ρ : ℝ)
    (x d : E) {t : ℝ} (ht : 0 ≤ t) :
    l1MeritDirModel g h c ρ x (t • d) = t * l1MeritDirModel g h c ρ x d := by
  rw [l1MeritDirModel_def, l1MeritDirModel_def, inner_smul_right,
    l1ViolationDirDeriv_smul_nonneg _ _ _ _ ht]; ring

variable [CompleteSpace E]

/-- Exact right-hand directional derivative of `t ↦ l1Merit F h c ρ (x + t • d)` at `t = 0`. -/
theorem hasDerivWithinAt_l1Merit_line {F : E → ℝ} {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    (ρ : ℝ) {x d : E} (hF : DifferentiableAt ℝ F x) (hh : ∀ i, DifferentiableAt ℝ (h i) x)
    (hc : ∀ j, DifferentiableAt ℝ (c j) x) :
    HasDerivWithinAt (fun t : ℝ ↦ l1Merit F h c ρ (x + t • d))
      (l1MeritDirModel (∇ F x) h c ρ x d) (Ici 0) 0 := by
  have h1 := hasDerivAt_line (f := F) (x := x) (d := d) (t := (0 : ℝ))
    (by simpa only [zero_smul, add_zero] using hF)
  have hinner : fderiv ℝ F x d = ⟪∇ F x, d⟫ := by
    rw [hF.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  have hF_line : HasDerivWithinAt (fun t : ℝ ↦ F (x + t • d)) ⟪∇ F x, d⟫ (Ici 0) 0 := by
    simpa only [zero_smul, add_zero, hinner] using h1.hasDerivWithinAt (s := Ici 0)
  exact hF_line.add ((hasDerivWithinAt_l1Violation_line hh hc).const_mul ρ)

/-- **Inexact-gradient exact $\ell_1$ merit-function remainder** under non-crossing constraints. -/
theorem l1Merit_sub_le_of_noncrossing_inexact {F : E → ℝ} {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {LF : ℝ} {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {g x d : E} {ρ α : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (hremF : |F (x + α • d) - F x - α * ⟪∇ F x, d⟫| ≤ (LF / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hncEq : ∀ i, h i x ≠ 0 → α * |fderiv ℝ (h i) x d| ≤ |h i x|)
    (hncIneq : ∀ j, c j x ≠ 0 → α * |fderiv ℝ (c j) x d| ≤ |c j x|)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Merit F h c ρ (x + α • d) - l1Merit F h c ρ x ≤
      α * l1MeritDirModel g h c ρ x d + α * ⟪∇ F x - g, d⟫ +
        ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hF_up : F (x + α • d) - F x ≤ α * ⟪∇ F x, d⟫ + (LF / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    linarith [(abs_le.mp hremF).2]
  have hV_up := mul_le_mul_of_nonneg_left
    (l1Violation_add_smul_le_of_noncrossing hα hncEq hncIneq hremEq hremIneq) hρ
  have hgrad_split : ⟪∇ F x, d⟫ = ⟪g, d⟫ + ⟪∇ F x - g, d⟫ := by rw [inner_sub_left]; ring
  rw [l1Merit_apply, l1Merit_apply, l1MeritDirModel_def]
  have hrhs : α * (⟪g, d⟫ + ρ * l1ViolationDirDeriv h c x d) + α * ⟪∇ F x - g, d⟫ +
      ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 =
      (α * ⟪∇ F x, d⟫ + (LF / 2) * α ^ 2 * ‖d‖ ^ 2) +
        (ρ * (l1Violation h c x + α * l1ViolationDirDeriv h c x d +
          (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2) - ρ * l1Violation h c x) := by
    rw [hgrad_split]; ring
  linarith

/-- **Exact-gradient $\ell_1$ merit-function remainder** under non-crossing constraints. -/
theorem l1Merit_sub_le_of_noncrossing {F : E → ℝ} {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {LF : ℝ} {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {x d : E} {ρ α : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (hremF : |F (x + α • d) - F x - α * ⟪∇ F x, d⟫| ≤ (LF / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hncEq : ∀ i, h i x ≠ 0 → α * |fderiv ℝ (h i) x d| ≤ |h i x|)
    (hncIneq : ∀ j, c j x ≠ 0 → α * |fderiv ℝ (c j) x d| ≤ |c j x|)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Merit F h c ρ (x + α • d) - l1Merit F h c ρ x ≤
      α * l1MeritDirModel (∇ F x) h c ρ x d +
        ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  simpa using l1Merit_sub_le_of_noncrossing_inexact (g := ∇ F x) hρ hα hremF hncEq hncIneq
    hremEq hremIneq

/-- **Local exact $\ell_1$ merit-function remainder with Lipschitz derivatives** on a set `S`
containing `x + [0, αMax] • d` (`αMax > 0`). -/
theorem exists_l1Merit_sub_le_of_fderiv_lipschitzOn {F : E → ℝ} {h : ιEq → E → ℝ}
    {c : ιIneq → E → ℝ} {LF : ℝ} {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {S : Set E} {x d : E}
    {ρ αMax : ℝ} (hρ : 0 ≤ ρ) (hαMax : 0 < αMax)
    (hseg : ∀ t ∈ Icc 0 αMax, x + t • d ∈ S)
    (hdiffF : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hlipF : ∀ y ∈ S, ∀ z ∈ S, ‖∇ F y - ∇ F z‖ ≤ LF * ‖y - z‖)
    (hdiffEq : ∀ i, ∀ z ∈ S, DifferentiableAt ℝ (h i) z)
    (hdiffIneq : ∀ j, ∀ z ∈ S, DifferentiableAt ℝ (c j) z)
    (hlipEq : ∀ i, ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ (h i) y - fderiv ℝ (h i) z‖ ≤ Mh i * ‖y - z‖)
    (hlipIneq : ∀ j, ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ (c j) y - fderiv ℝ (c j) z‖ ≤ Mc j * ‖y - z‖) :
    ∃ αBar : ℝ, 0 < αBar ∧ αBar ≤ αMax ∧
      ∀ (g : E), ∀ α ∈ Icc 0 αBar,
        l1Merit F h c ρ (x + α • d) - l1Merit F h c ρ x ≤
          α * l1MeritDirModel g h c ρ x d + α * ⟪∇ F x - g, d⟫ +
            ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  obtain ⟨αBar, hαBar_pos, hαBar_le, hnc⟩ := exists_noncrossing_threshold h c x d hαMax
  refine ⟨αBar, hαBar_pos, hαBar_le, fun g α hα ↦ ?_⟩
  have hseg_α : ∀ t ∈ Icc 0 α, x + t • d ∈ S := fun t ht ↦
    hseg t ⟨ht.1, ht.2.trans (hα.2.trans hαBar_le)⟩
  exact l1Merit_sub_le_of_noncrossing_inexact hρ hα.1
    (abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment hα.1 hseg_α hdiffF hlipF)
    (hnc α hα).1 (hnc α hα).2
    (fun i ↦ abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα.1 hseg_α (hdiffEq i) (hlipEq i))
    (fun j ↦ abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα.1 hseg_α (hdiffIneq j)
      (hlipIneq j))

/-- **Uniform-step `[0, 1]` merit-function remainder under linearized constraint feasibility**. -/
theorem l1Merit_sub_le_of_linearized_feasible {F : E → ℝ} {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {LF : ℝ} {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {g x d : E} {ρ α : ℝ}
    (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hremF : |F (x + α • d) - F x - α * ⟪∇ F x, d⟫| ≤ (LF / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hEq : ∀ i, h i x + fderiv ℝ (h i) x d = 0)
    (hIneq : ∀ j, c j x + fderiv ℝ (c j) x d ≤ 0)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Merit F h c ρ (x + α • d) - l1Merit F h c ρ x ≤
      α * (⟪g, d⟫ - ρ * l1Violation h c x) + α * ⟪∇ F x - g, d⟫ +
        ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hF_up : F (x + α • d) - F x ≤ α * ⟪∇ F x, d⟫ + (LF / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    linarith [(abs_le.mp hremF).2]
  have hV_up := mul_le_mul_of_nonneg_left
    (l1Violation_add_smul_le_of_linearized_feasible hα0 hα1 hEq hIneq hremEq hremIneq) hρ
  have hgrad_split : ⟪∇ F x, d⟫ = ⟪g, d⟫ + ⟪∇ F x - g, d⟫ := by rw [inner_sub_left]; ring
  rw [l1Merit_apply, l1Merit_apply]
  have hrhs : α * (⟪g, d⟫ - ρ * l1Violation h c x) + α * ⟪∇ F x - g, d⟫ +
      ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 =
      (α * ⟪∇ F x, d⟫ + (LF / 2) * α ^ 2 * ‖d‖ ^ 2) +
        (ρ * ((1 - α) * l1Violation h c x +
          (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2) - ρ * l1Violation h c x) := by
    rw [hgrad_split]; ring
  linarith

/-- **Uniform-step `[0, 1]` merit-function remainder under quadratically corrected feasibility**. -/
theorem l1Merit_sub_le_of_quad_feasible {F : E → ℝ} {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ}
    {qh : ιEq → ℝ} {qc : ιIneq → ℝ} {LF : ℝ} {Mh : ιEq → ℝ} {Mc : ιIneq → ℝ} {g x d : E}
    {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hremF : |F (x + α • d) - F x - α * ⟪∇ F x, d⟫| ≤ (LF / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hEq : ∀ i, h i x + fderiv ℝ (h i) x d + qh i = 0)
    (hIneq : ∀ j, c j x + fderiv ℝ (c j) x d + qc j ≤ 0)
    (hremEq : ∀ i, |h i (x + α • d) - h i x - α * fderiv ℝ (h i) x d| ≤
      (Mh i / 2) * α ^ 2 * ‖d‖ ^ 2)
    (hremIneq : ∀ j, |c j (x + α • d) - c j x - α * fderiv ℝ (c j) x d| ≤
      (Mc j / 2) * α ^ 2 * ‖d‖ ^ 2) :
    l1Merit F h c ρ (x + α • d) - l1Merit F h c ρ x ≤
      α * (⟪g, d⟫ - ρ * l1Violation h c x + ρ * ((∑ i, |qh i|) + ∑ j, max (-qc j) 0)) +
        α * ⟪∇ F x - g, d⟫ +
        ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hF_up : F (x + α • d) - F x ≤ α * ⟪∇ F x, d⟫ + (LF / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    linarith [(abs_le.mp hremF).2]
  have hV_up := mul_le_mul_of_nonneg_left
    (l1Violation_add_smul_le_of_quad_feasible hα0 hα1 hEq hIneq hremEq hremIneq) hρ
  have hgrad_split : ⟪∇ F x, d⟫ = ⟪g, d⟫ + ⟪∇ F x - g, d⟫ := by rw [inner_sub_left]; ring
  rw [l1Merit_apply, l1Merit_apply]
  have hrhs : α * (⟪g, d⟫ - ρ * l1Violation h c x + ρ * ((∑ i, |qh i|) + ∑ j, max (-qc j) 0)) +
      α * ⟪∇ F x - g, d⟫ +
      ((LF + ρ * ((∑ i, Mh i) + ∑ j, Mc j)) / 2) * α ^ 2 * ‖d‖ ^ 2 =
      (α * ⟪∇ F x, d⟫ + (LF / 2) * α ^ 2 * ‖d‖ ^ 2) +
        (ρ * ((1 - α) * l1Violation h c x + α * ((∑ i, |qh i|) + ∑ j, max (-qc j) 0) +
          (((∑ i, Mh i) + ∑ j, Mc j) / 2) * α ^ 2 * ‖d‖ ^ 2) - ρ * l1Violation h c x) := by
    rw [hgrad_split]; ring
  linarith

end L1MeritDirectional

section ArmijoBacktracking

/-- Smallest nonnegative backtracking exponent `ℓ` satisfying `φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D`
(defaulting to `0` if none exists). -/
noncomputable def backtrackArmijoExp (φ : ℝ → ℝ) (β σ D : ℝ) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D then Nat.find h else 0

theorem backtrackArmijoExp_def (φ : ℝ → ℝ) (β σ D : ℝ) :
    backtrackArmijoExp φ β σ D = by
      classical
      exact if h : ∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D then Nat.find h else 0 := rfl

/-- Acceptance specification for `Optimization.backtrackArmijoExp`. -/
theorem backtrackArmijoExp_spec {φ : ℝ → ℝ} {β σ D : ℝ}
    (h : ∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D) :
    φ (β ^ backtrackArmijoExp φ β σ D) ≤ φ 0 + σ * β ^ backtrackArmijoExp φ β σ D * D := by
  classical simp only [backtrackArmijoExp_def, h, ↓reduceDIte]; exact Nat.find_spec h

/-- Minimality of `Optimization.backtrackArmijoExp`: every smaller exponent fails Armijo. -/
theorem backtrackArmijoExp_min {φ : ℝ → ℝ} {β σ D : ℝ} {k : ℕ}
    (hk : k < backtrackArmijoExp φ β σ D) :
    φ 0 + σ * β ^ k * D < φ (β ^ k) := by
  classical
  by_cases h : ∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D
  · simp only [backtrackArmijoExp_def, h, ↓reduceDIte] at hk; exact not_le.mp (Nat.find_min h hk)
  · simp only [backtrackArmijoExp_def, h, ↓reduceDIte] at hk; exact absurd hk (Nat.not_lt_zero k)

/-- If the unit step `α = 1` satisfies Armijo, then `backtrackArmijoExp φ β σ D = 0`. -/
theorem backtrackArmijoExp_eq_zero {φ : ℝ → ℝ} {β σ D : ℝ}
    (h0 : φ 1 ≤ φ 0 + σ * D) : backtrackArmijoExp φ β σ D = 0 := by
  classical
  have hex : ∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D := ⟨0, by simpa using h0⟩
  simp only [backtrackArmijoExp_def, hex, ↓reduceDIte, Nat.find_eq_zero, pow_zero, mul_one]
  exact h0

/-- **Armijo backtracking termination from right-hand derivative**: if `φ` has right-hand derivative
`D < 0` at `0`, `σ < 1`, and `0 < β < 1`, then geometric backtracking terminates. -/
theorem exists_armijo_backtrack_of_hasDerivWithinAt {φ : ℝ → ℝ} {β σ D : ℝ}
    (hderiv : HasDerivWithinAt φ D (Ici 0) 0) (hD : D < 0) (hσ : σ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D := by
  have hsdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 D) := by
    rwa [hasDerivWithinAt_iff_tendsto_slope, hsdiff] at hderiv
  have hpow : Tendsto (fun ℓ : ℕ ↦ β ^ ℓ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1,
      .of_forall fun ℓ ↦ pow_pos hβ0 ℓ⟩
  obtain ⟨ℓ, hℓ⟩ := ((hslope.comp hpow).eventually (Iio_mem_nhds (by nlinarith : D < σ * D))).exists
  refine ⟨ℓ, ?_⟩
  change slope φ 0 (β ^ ℓ) < σ * D at hℓ
  rw [slope_def_field, sub_zero, div_lt_iff₀ (pow_pos hβ0 ℓ)] at hℓ
  linarith

/-- Sufficient decrease from `φ α ≤ φ 0 + α * D + C * α ^ 2` when `0 < α` and
`C * α ≤ (1 - σ) * (-D)`. -/
theorem armijo_of_quad_bound {φ : ℝ → ℝ} {α σ D C : ℝ}
    (hα : 0 < α) (hquad : φ α ≤ φ 0 + α * D + C * α ^ 2)
    (hstep : C * α ≤ (1 - σ) * (-D)) : φ α ≤ φ 0 + σ * α * D := by nlinarith

/-- **Geometric Armijo backtracking existence and accepted-step lower bound**: if every
`α ∈ (0, αStar]` satisfies Armijo (`αStar > 0`, `0 < β < 1`), then backtracking terminates and
`min 1 (β * αStar) ≤ β ^ backtrackArmijoExp φ β σ D`. -/
theorem min_one_mul_le_pow_backtrackArmijoExp {φ : ℝ → ℝ} {β σ D αStar : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαStar : 0 < αStar)
    (harm : ∀ α ∈ Ioc 0 αStar, φ α ≤ φ 0 + σ * α * D) :
    (∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D) ∧
      min 1 (β * αStar) ≤ β ^ backtrackArmijoExp φ β σ D := by
  obtain ⟨ℓ₀, hℓ₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).eventually
    (Iio_mem_nhds hαStar)).exists
  refine ⟨⟨ℓ₀, harm (β ^ ℓ₀) ⟨pow_pos hβ0 ℓ₀, hℓ₀.le⟩⟩, ?_⟩
  cases hℓ : backtrackArmijoExp φ β σ D with
  | zero => rw [pow_zero]; exact min_le_left _ _
  | succ k =>
    have hlt : k < backtrackArmijoExp φ β σ D := by omega
    have hfail := backtrackArmijoExp_min hlt
    have hgt : αStar < β ^ k := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (harm (β ^ k) ⟨pow_pos hβ0 k, hle⟩) hfail
    exact (min_le_right _ _).trans
      ((mul_lt_mul_of_pos_left hgt hβ0).le.trans_eq (pow_succ' β k).symm)

/-- Accepted-step lower bound `β * αStar ≤ β ^ backtrackArmijoExp φ β σ D` when `0 < αStar ≤ 1`
and `0 < β < 1`. -/
theorem mul_le_pow_backtrackArmijoExp {φ : ℝ → ℝ} {β σ D αStar : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαStar0 : 0 < αStar) (hαStar1 : αStar ≤ 1)
    (harm : ∀ α ∈ Ioc 0 αStar, φ α ≤ φ 0 + σ * α * D) :
    β * αStar ≤ β ^ backtrackArmijoExp φ β σ D := by
  have h := (min_one_mul_le_pow_backtrackArmijoExp hβ0 hβ1 hαStar0 harm).2
  rwa [min_eq_right (by nlinarith : β * αStar ≤ 1)] at h

/-- **Armijo backtracking termination from a quadratic remainder on `(0, αBar]`**. -/
theorem exists_armijo_backtrack_of_quad_bound {φ : ℝ → ℝ} {β σ D αBar C : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : σ < 1) (hD : D < 0) (hαBar : 0 < αBar) (hC : 0 ≤ C)
    (hquad : ∀ α ∈ Ioc 0 αBar, φ α ≤ φ 0 + α * D + C * α ^ 2) :
    ∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D := by
  let αStar : ℝ := min αBar ((1 - σ) * (-D) / (C + 1))
  have hαStar_pos : 0 < αStar :=
    lt_min hαBar (div_pos (mul_pos (sub_pos.mpr hσ) (neg_pos.mpr hD)) (by linarith))
  refine (min_one_mul_le_pow_backtrackArmijoExp hβ0 hβ1 hαStar_pos fun α hα ↦ ?_).1
  refine armijo_of_quad_bound (C := C) hα.1 (hquad α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩) ?_
  have hα_div : α ≤ (1 - σ) * (-D) / (C + 1) := hα.2.trans (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hα.1.le).trans
    (by rwa [mul_comm, ← le_div_iff₀ (by linarith : 0 < C + 1)])

/-- **Armijo backtracking termination for `Optimization.l1Merit`** along a descent direction. -/
theorem exists_armijo_backtrack_l1Merit {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq]
    {F : E → ℝ} {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ} {ρ β σ : ℝ} {x d : E}
    (hF : DifferentiableAt ℝ F x) (hh : ∀ i, DifferentiableAt ℝ (h i) x)
    (hc : ∀ j, DifferentiableAt ℝ (c j) x) (hdesc : l1MeritDirModel (∇ F x) h c ρ x d < 0)
    (hσ : σ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ ℓ : ℕ, l1Merit F h c ρ (x + β ^ ℓ • d) ≤
      l1Merit F h c ρ x + σ * β ^ ℓ * l1MeritDirModel (∇ F x) h c ρ x d := by
  simpa using exists_armijo_backtrack_of_hasDerivWithinAt
    (hasDerivWithinAt_l1Merit_line ρ hF hh hc) hdesc hσ hβ0 hβ1

/-- **Accepted-step lower bound for `Optimization.l1Merit` from a quadratic remainder** on
`(0, αBar]` (`0 < αBar ≤ 1`, `0 < C`, `D < 0`). -/
theorem mul_le_pow_backtrackArmijoExp_l1Merit_of_quad_bound {E ιEq ιIneq : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {F : E → ℝ} {h : ιEq → E → ℝ} {c : ιIneq → E → ℝ} {ρ β σ D αBar C : ℝ} {x d : E}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : σ < 1) (hD : D < 0)
    (hαBar0 : 0 < αBar) (hαBar1 : αBar ≤ 1) (hC : 0 < C)
    (hquad : ∀ α ∈ Ioc 0 αBar,
      l1Merit F h c ρ (x + α • d) ≤ l1Merit F h c ρ x + α * D + C * α ^ 2) :
    let φ := fun α : ℝ ↦ l1Merit F h c ρ (x + α • d)
    let αStar := min αBar ((1 - σ) * (-D) / C)
    (∃ ℓ : ℕ, φ (β ^ ℓ) ≤ φ 0 + σ * β ^ ℓ * D) ∧
      β * αStar ≤ β ^ backtrackArmijoExp φ β σ D := by
  intro φ αStar
  have hαStar0 : 0 < αStar :=
    lt_min hαBar0 (div_pos (mul_pos (sub_pos.mpr hσ) (neg_pos.mpr hD)) hC)
  have harm : ∀ α ∈ Ioc 0 αStar, φ α ≤ φ 0 + σ * α * D := fun α hα ↦
    armijo_of_quad_bound (C := C) hα.1
      (by simpa [φ] using hquad α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩)
      (by have := hα.2.trans (min_le_right _ _); rwa [mul_comm, ← le_div_iff₀ hC])
  exact ⟨(min_one_mul_le_pow_backtrackArmijoExp hβ0 hβ1 hαStar0 harm).1,
    mul_le_pow_backtrackArmijoExp hβ0 hβ1 hαStar0 ((min_le_left _ _).trans hαBar1) harm⟩

end ArmijoBacktracking

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private lemma hasFDerivAt_proj_fin2 (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y k)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).hasFDerivAt

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: strict $\ell_1$-merit descent, unit-step Armijo
acceptance (`backtrackArmijoExp = 0`), and attainment of feasibility. -/
theorem exists_l1Merit_descent_witness_fin2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (h c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x d : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      0 < ρ ∧ 0 < l1Violation h c x ∧
      l1ViolationDirDeriv h c x d = -l1Violation h c x ∧
      l1MeritDirModel (∇ F x) h c ρ x d < 0 ∧
      backtrackArmijoExp (fun α : ℝ ↦ l1Merit F h c ρ (x + α • d))
        (1 / 2) (1 / 2) (l1MeritDirModel (∇ F x) h c ρ x d) = 0 ∧
      l1Violation h c (x + d) = 0 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2)
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0 + y 1 - 1
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ -y 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hF0 : HasFDerivAt F (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x := by
      simpa [x] using (hasFDerivAt_proj_fin2 0 x).pow 2
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x := by
      simpa [x] using (hasFDerivAt_proj_fin2 1 x).pow 2
    simpa [F] using (h0.fun_add h1).const_mul (1 / 2 : ℝ)
  have hgradF : ∇ F x = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hF0)).gradient
  have hh0 : fderiv ℝ (h 0) x = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :=
    (((hasFDerivAt_proj_fin2 0 x).add (hasFDerivAt_proj_fin2 1 x)).sub_const 1).fderiv
  have hc0 : fderiv ℝ (c 0) x = -EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :=
    (hasFDerivAt_proj_fin2 0 x).neg.fderiv
  have hV_x : l1Violation h c x = 1 := by simp [l1Violation_apply, h, c, x]
  have hDV : l1ViolationDirDeriv h c x d = -1 := by
    rw [l1ViolationDirDeriv_def]; simp [hh0, hc0, h, c, x, d]
  have hD : l1MeritDirModel (∇ F x) h c 2 x d = -2 := by
    rw [l1MeritDirModel_def, hgradF, inner_zero_left, hDV]; norm_num
  have hV_xd : l1Violation h c (x + d) = 0 := by simp [l1Violation_apply, h, c, x, d]
  have hM_x : l1Merit F h c 2 x = 2 := by rw [l1Merit_apply, hV_x]; simp [F, x]
  have hM_xd : l1Merit F h c 2 (x + d) = 1 / 2 := by rw [l1Merit_apply, hV_xd]; simp [F, x, d]
  refine ⟨F, h, c, x, d, 2, by norm_num, by linarith, by linarith, by linarith,
    backtrackArmijoExp_eq_zero ?_, hV_xd⟩
  simp only [one_smul, zero_smul, add_zero, hM_xd, hM_x, hD]; norm_num

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: even for an affine equality constraint with
$0$-Lipschitz Fréchet derivative, the directional-derivative remainder fails when crossing zero. -/
theorem exists_l1Violation_crossing_counterexample_fin2 :
    ∃ (h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (c : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x d : EuclideanSpace ℝ (Fin 2)),
      (∀ i y z, ‖fderiv ℝ (h i) y - fderiv ℝ (h i) z‖ ≤ 0 * ‖y - z‖) ∧
      l1Violation h c x + 1 * l1ViolationDirDeriv h c x d < l1Violation h c (x + (1 : ℝ) • d) := by
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0 + 1
  let c : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j ↦ j.elim0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-2 : ℝ) else 0)
  have hfd : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (h 0) z = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := fun z ↦
    ((hasFDerivAt_proj_fin2 0 z).add_const 1).fderiv
  refine ⟨h, c, x, d, fun i y z ↦ by fin_cases i; simp [hfd], ?_⟩
  have hVx : l1Violation h c x = 1 := by simp [l1Violation_apply, h, x]
  have hVxd : l1Violation h c (x + (1 : ℝ) • d) = 1 := by
    simp [l1Violation_apply, h, x, d]; norm_num
  have hDV : l1ViolationDirDeriv h c x d = -2 := by
    rw [l1ViolationDirDeriv_def]; simp [hfd, h, x, d]
  linarith

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: when `l1MeritDirModel (∇ F x) h c ρ x d > 0`
at a feasible point `x = (0, 0)`, no positive step size achieves merit decrease. -/
theorem exists_not_armijo_of_ascent_l1Merit_fin2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (h c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x d : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      0 < ρ ∧ l1Violation h c x = 0 ∧ 0 < l1MeritDirModel (∇ F x) h c ρ x d ∧
      ∀ α : ℝ, 0 < α → l1Merit F h c ρ x < l1Merit F h c ρ (x + α • d) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 1
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hF0 : HasFDerivAt F (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x := by
      simpa [x] using (hasFDerivAt_proj_fin2 0 x).pow 2
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x := by
      simpa [x] using (hasFDerivAt_proj_fin2 1 x).pow 2
    simpa [F] using h0.fun_add h1
  have hgradF : ∇ F x = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hF0)).gradient
  have hh0 : fderiv ℝ (h 0) x = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :=
    (hasFDerivAt_proj_fin2 0 x).fderiv
  have hc0 : fderiv ℝ (c 0) x = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :=
    (hasFDerivAt_proj_fin2 1 x).fderiv
  have hVx : l1Violation h c x = 0 := by simp [l1Violation_apply, h, c, x]
  have hD : l1MeritDirModel (∇ F x) h c 1 x d = 1 := by
    rw [l1MeritDirModel_def, l1ViolationDirDeriv_def, hgradF, inner_zero_left]
    simp [hh0, hc0, h, c, x, d]
  refine ⟨F, h, c, x, d, 1, by norm_num, hVx, by linarith, fun α hα ↦ ?_⟩
  have hMx : l1Merit F h c 1 x = 0 := by rw [l1Merit_apply, hVx]; simp [F, x]
  have hMα : l1Merit F h c 1 (x + α • d) = α ^ 2 + α := by
    simp [l1Merit_apply, l1Violation_apply, F, h, c, x, d, abs_of_pos hα]
  rw [hMx, hMα]; nlinarith

end Witnesses

end Optimization
