module

public import PaperLib.Analysis.FixedPoint.SimplexMixing
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor Affine-Defect Bounds and Smooth-Plus-Nonsmooth Anderson(1) R-Linear Convergence

This module establishes second-order Fréchet Taylor affine interpolation defect bounds and local
monotone R-linear residual contraction for undamped ($\beta = 1$) depth-one Anderson acceleration
(Anderson(1)) and simplex-constrained EDIIS(1) on decomposed contractions $G = G_S + G_N$:

- `affine_defect_eq_combo_taylor_remainder`, `affine_defect_eq_sub_taylor_at_left`,
  `norm_fderiv_sub_apply_le_of_lipschitzOnWith`, `norm_sub_fderiv_le_of_norm_fderiv_sub_le`,
  `norm_sub_fderiv_le_of_lipschitzOnWith`,
  `norm_affine_defect_le_of_lipschitzOnWith_fderiv_left`,
  `norm_affine_defect_le_of_lipschitzOnWith_fderiv`, `norm_affine_defect_le_of_lipschitzOn`:
  exact first-order cancellation identities, mean-value quadratic Taylor defect bounds, and
  two-point affine interpolation defects for maps with Lipschitz Fréchet derivative ($G_S$) and
  Lipschitz maps ($G_N$).
- `andersonOne_step_residual_le_of_decomposition`, `IsDepthOneContractiveWeight`,
  `andersonOne_rLinear_prefix_bounds`, `exists_ball_andersonOne_rLinear_contraction`,
  `exists_ball_andersonTrajectory_depth_one_rLinear`,
  `exists_ball_simplexAndersonTrajectory_depth_one_rLinear`: local monotone R-linear residual
  contraction for depth-one Anderson acceleration and EDIIS(1) on $G = G_S + G_N$ whenever
  $c + \frac{2 c_N}{1 - c} < \hat{c} < 1$.

## Main declarations

- `norm_sub_fderiv_le_of_norm_fderiv_sub_le`, `norm_sub_fderiv_le_of_lipschitzOnWith`,
  `norm_affine_defect_le_of_lipschitzOnWith_fderiv_left`,
  `norm_affine_defect_le_of_lipschitzOnWith_fderiv`, `norm_affine_defect_le_of_lipschitzOn`
- `IsDepthOneContractiveWeight`, `andersonOne_step_residual_le_of_decomposition`,
  `andersonOne_rLinear_prefix_bounds`, `exists_ball_andersonOne_rLinear_contraction`,
  `exists_ball_andersonTrajectory_depth_one_rLinear`,
  `exists_ball_simplexAndersonTrajectory_depth_one_rLinear`
-/

@[expose] public section

section AlgebraicAffineDefect

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Exact algebraic decomposition of the two-point affine interpolation defect around a weighted
average $z = \alpha_0 x_0 + \alpha_1 x_1$ ($\alpha_0 + \alpha_1 = 1$) for any linear operator
$A : E \to_{\mathbb{R}} F$: since $\alpha_0 (x_0 - z) + \alpha_1 (x_1 - z) = 0$, the first-order
linear terms cancel identically. -/
lemma affine_defect_eq_combo_taylor_remainder (G : E → F) (A : E →ₗ[ℝ] F) (x₀ x₁ : E)
    {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    (α₀ • G x₀ + α₁ • G x₁) - G (α₀ • x₀ + α₁ • x₁) =
      α₀ • (G x₀ - G (α₀ • x₀ + α₁ • x₁) - A (x₀ - (α₀ • x₀ + α₁ • x₁))) +
        α₁ • (G x₁ - G (α₀ • x₀ + α₁ • x₁) - A (x₁ - (α₀ • x₀ + α₁ • x₁))) := by
  set z := α₀ • x₀ + α₁ • x₁
  have hlin : α₀ • A (x₀ - z) + α₁ • A (x₁ - z) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add]
    have hzero : α₀ • (x₀ - z) + α₁ • (x₁ - z) = 0 := by
      dsimp only [z]; rw [show α₀ = 1 - α₁ by linarith]
      simp only [sub_smul, one_smul, smul_add, smul_sub, smul_smul]; module
    rw [hzero, map_zero]
  have hsum_smul : α₀ • G z + α₁ • G z = G z := by rw [← add_smul, hα, one_smul]
  calc
    (α₀ • G x₀ + α₁ • G x₁) - G z
      = (α₀ • G x₀ + α₁ • G x₁) - (α₀ • G z + α₁ • G z) -
          (α₀ • A (x₀ - z) + α₁ • A (x₁ - z)) := by rw [hsum_smul, hlin, sub_zero]
    _ = α₀ • (G x₀ - G z - A (x₀ - z)) + α₁ • (G x₁ - G z - A (x₁ - z)) := by
      simp only [smul_sub]; abel

private lemma affine_combo_sub_left (x₀ x₁ : E) {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    (α₀ • x₀ + α₁ • x₁) - x₀ = α₁ • (x₁ - x₀) := by
  rw [show α₀ = 1 - α₁ by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel

/-- Exact algebraic expansion of the two-point affine interpolation defect at $x_0$: for any
linear operator $A : E \to_{\mathbb{R}} F$ and weights $\alpha_0 + \alpha_1 = 1$ with
$z = \alpha_0 x_0 + \alpha_1 x_1$, since $z - x_0 = \alpha_1 (x_1 - x_0)$,
$(\alpha_0 G(x_0) + \alpha_1 G(x_1)) - G(z) =
\alpha_1 (G(x_1) - G(x_0) - A(x_1 - x_0)) - (G(z) - G(x_0) - A(z - x_0))$. -/
lemma affine_defect_eq_sub_taylor_at_left (G : E → F) (A : E →ₗ[ℝ] F) (x₀ x₁ : E)
    {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    (α₀ • G x₀ + α₁ • G x₁) - G (α₀ • x₀ + α₁ • x₁) =
      α₁ • (G x₁ - G x₀ - A (x₁ - x₀)) -
        (G (α₀ • x₀ + α₁ • x₁) - G x₀ - A ((α₀ • x₀ + α₁ • x₁) - x₀)) := by
  have hzx := affine_combo_sub_left x₀ x₁ hα
  rw [show A ((α₀ • x₀ + α₁ • x₁) - x₀) = α₁ • A (x₁ - x₀) by rw [hzx, map_smul],
    show α₀ = 1 - α₁ by linarith]
  simp only [sub_smul, one_smul, smul_sub]; abel

end AlgebraicAffineDefect

section TaylorAffineDefect

open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise evaluation bound on a Lipschitz Fréchet derivative difference: if `fderiv` is
$L$-`LipschitzOnWith` on $U$ and $x, y \in U$, then
$\|(D G(x) - D G(y)) v\| \le L \|x - y\| \|v\|$ for all $v \in E$. -/
lemma norm_fderiv_sub_apply_le_of_lipschitzOnWith {G : E → F} {U : Set E} {L : ℝ≥0}
    (hLip : LipschitzOnWith L (fderiv ℝ G) U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) (v : E) :
    ‖(fderiv ℝ G x - fderiv ℝ G y) v‖ ≤ (L : ℝ) * ‖x - y‖ * ‖v‖ := by
  have hop : ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
  exact ((fderiv ℝ G x - fderiv ℝ G y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg v))

/-- Quadratic first-order Taylor remainder bound on a convex set $U \subseteq E$: if $G : E \to F$
is differentiable on $U$, $a \ge 0$, and $\|D G(x) - D G(y)\| \le a \|x - y\|$ on $U$, then
$\|G(y) - G(x) - D G(x)(y - x)\| \le \frac{a}{2} \|y - x\|^2$ for all $x, y \in U$. -/
theorem norm_sub_fderiv_le_of_norm_fderiv_sub_le {G : E → F} {U : Set E} (hU : Convex ℝ U)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ G z) {a : ℝ} (ha : 0 ≤ a)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖G y - G x - fderiv ℝ G x (y - x)‖ ≤ a / 2 * ‖y - x‖ ^ 2 := by
  let v : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    rw [show γ t = (1 - t) • x + t • y by simp only [γ, v, smul_sub, sub_smul, one_smul]; abel]
    exact hU hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  let φ : ℝ → F := fun t ↦ G (γ t) - G x - t • fderiv ℝ G x v
  let φ' : ℝ → F := fun t ↦ (fderiv ℝ G (γ t) - fderiv ℝ G x) v
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have h1 := (hDiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ G x v) (fderiv ℝ G x v) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ G x v)
    exact (h1.sub_const (G x)).sub h2
  let Bnd : ℝ → ℝ := fun t ↦ a / 2 * ‖v‖ ^ 2 * t ^ 2
  let Bnd' : ℝ → ℝ := fun t ↦ a * ‖v‖ ^ 2 * t
  have hBnd : ∀ t : ℝ, HasDerivAt Bnd (Bnd' t) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert ht2.const_mul (a / 2 * ‖v‖ ^ 2) using 1
    dsimp only [Bnd']; ring
  let L : ℝ≥0 := ⟨a, ha⟩
  have hL : (L : ℝ) = a := rfl
  have hLip' : LipschitzOnWith L (fderiv ℝ G) U :=
    LipschitzOnWith.of_dist_le_mul fun u hu w hw ↦ by
      simpa [dist_eq_norm, hL] using hLip u hu w hw
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ Bnd' t := fun t ht ↦ by
    have hlip_t := norm_fderiv_sub_apply_le_of_lipschitzOnWith hLip'
      (hγ_mem t (Set.Ico_subset_Icc_self ht)) hx v
    rw [show ‖γ t - x‖ = t * ‖v‖ by simp [γ, norm_smul, abs_of_nonneg ht.1]] at hlip_t
    exact hlip_t.trans_eq (by dsimp only [Bnd']; rw [hL]; ring)
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, γ, Bnd]) hBnd hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa [φ, γ, v, Bnd] using h1

/-- Quadratic first-order Taylor remainder bound on a convex set: if $U \subseteq E$ is convex,
$G : E \to F$ is differentiable at every point of $U$, and `fderiv` is $L$-`LipschitzOnWith`
on $U$, then $\|G(y) - G(x) - D G(x)(y - x)\| \le \frac{L}{2} \|y - x\|^2$ for all $x, y \in U$. -/
theorem norm_sub_fderiv_le_of_lipschitzOnWith {G : E → F} {U : Set E} (hU : Convex ℝ U)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ G z) {L : ℝ≥0}
    (hLip : LipschitzOnWith L (fderiv ℝ G) U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖G y - G x - fderiv ℝ G x (y - x)‖ ≤ (L : ℝ) / 2 * ‖y - x‖ ^ 2 :=
  norm_sub_fderiv_le_of_norm_fderiv_sub_le hU hDiff L.coe_nonneg
    (fun u hu v hv ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul u hu v hv) hx hy

/-- Smooth two-point affine interpolation defect bound via expansion at $x_0$: if $U \subseteq E$
is convex, $G : E \to F$ is differentiable on $U$ with $L$-`LipschitzOnWith` derivative `fderiv`
on $U$, $\alpha_0 + \alpha_1 = 1$, and $x_0, x_1, \alpha_0 x_0 + \alpha_1 x_1 \in U$, then
$\|(\alpha_0 G(x_0) + \alpha_1 G(x_1)) - G(\alpha_0 x_0 + \alpha_1 x_1)\| \le
\frac{L}{2} |\alpha_1| (1 + |\alpha_1|) \|x_0 - x_1\|^2$. -/
theorem norm_affine_defect_le_of_lipschitzOnWith_fderiv_left {G : E → F} {U : Set E}
    (hU : Convex ℝ U) (hDiff : ∀ z ∈ U, DifferentiableAt ℝ G z) {L : ℝ≥0}
    (hLip : LipschitzOnWith L (fderiv ℝ G) U) {x₀ x₁ : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) (hz : α₀ • x₀ + α₁ • x₁ ∈ U) :
    ‖(α₀ • G x₀ + α₁ • G x₁) - G (α₀ • x₀ + α₁ • x₁)‖ ≤
      (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖x₀ - x₁‖ ^ 2 := by
  rw [affine_defect_eq_sub_taylor_at_left G (fderiv ℝ G x₀).toLinearMap x₀ x₁ hα]
  set z := α₀ • x₀ + α₁ • x₁
  have hzx := affine_combo_sub_left x₀ x₁ hα
  have hr₁ : ‖G x₁ - G x₀ - fderiv ℝ G x₀ (x₁ - x₀)‖ ≤ (L : ℝ) / 2 * ‖x₀ - x₁‖ ^ 2 := by
    simpa [norm_sub_rev] using norm_sub_fderiv_le_of_lipschitzOnWith hU hDiff hLip hx₀ hx₁
  have hrz : ‖G z - G x₀ - fderiv ℝ G x₀ (z - x₀)‖ ≤
      (L : ℝ) / 2 * |α₁| ^ 2 * ‖x₀ - x₁‖ ^ 2 := by
    refine (norm_sub_fderiv_le_of_lipschitzOnWith hU hDiff hLip hx₀ hz).trans_eq ?_
    rw [hzx, norm_smul, Real.norm_eq_abs, norm_sub_rev x₁ x₀, mul_pow]; ring
  calc
    ‖α₁ • (G x₁ - G x₀ - (fderiv ℝ G x₀).toLinearMap (x₁ - x₀)) -
        (G z - G x₀ - (fderiv ℝ G x₀).toLinearMap (z - x₀))‖
      ≤ ‖α₁ • (G x₁ - G x₀ - fderiv ℝ G x₀ (x₁ - x₀))‖ +
          ‖G z - G x₀ - fderiv ℝ G x₀ (z - x₀)‖ := norm_sub_le _ _
    _ = |α₁| * ‖G x₁ - G x₀ - fderiv ℝ G x₀ (x₁ - x₀)‖ +
          ‖G z - G x₀ - fderiv ℝ G x₀ (z - x₀)‖ := by simp [norm_smul]
    _ ≤ |α₁| * ((L : ℝ) / 2 * ‖x₀ - x₁‖ ^ 2) + (L : ℝ) / 2 * |α₁| ^ 2 * ‖x₀ - x₁‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hr₁ (abs_nonneg _)) hrz
    _ = (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖x₀ - x₁‖ ^ 2 := by ring

/-- Symmetric smooth two-point affine interpolation defect bound via expansion at the weighted
average $z = \alpha_0 x_0 + \alpha_1 x_1$: if $U \subseteq E$ is convex, $G : E \to F$ is
differentiable on $U$ with $L$-`LipschitzOnWith` derivative `fderiv` on $U$,
$\alpha_0 + \alpha_1 = 1$, and $x_0, x_1, \alpha_0 x_0 + \alpha_1 x_1 \in U$, then
$\|(\alpha_0 G(x_0) + \alpha_1 G(x_1)) - G(\alpha_0 x_0 + \alpha_1 x_1)\| \le
\frac{L}{2} |\alpha_0| |\alpha_1| (|\alpha_0| + |\alpha_1|) \|x_0 - x_1\|^2$ (reducing to
$\frac{L}{2} \alpha_0 \alpha_1 \|x_0 - x_1\|^2$ when $\alpha \in \Delta_1$). -/
theorem norm_affine_defect_le_of_lipschitzOnWith_fderiv {G : E → F} {U : Set E} (hU : Convex ℝ U)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ G z) {L : ℝ≥0}
    (hLip : LipschitzOnWith L (fderiv ℝ G) U) {x₀ x₁ : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) (hz : α₀ • x₀ + α₁ • x₁ ∈ U) :
    ‖(α₀ • G x₀ + α₁ • G x₁) - G (α₀ • x₀ + α₁ • x₁)‖ ≤
      (L : ℝ) / 2 * |α₀| * |α₁| * (|α₀| + |α₁|) * ‖x₀ - x₁‖ ^ 2 := by
  rw [affine_defect_eq_combo_taylor_remainder G
    (fderiv ℝ G (α₀ • x₀ + α₁ • x₁)).toLinearMap x₀ x₁ hα]
  set z := α₀ • x₀ + α₁ • x₁
  have hx₀z : x₀ - z = α₁ • (x₀ - x₁) := by
    dsimp only [z]; rw [show α₀ = 1 - α₁ by linarith]
    simp only [sub_smul, one_smul, smul_sub]; abel
  have hx₁z : x₁ - z = (-α₀) • (x₀ - x₁) := by
    dsimp only [z]; rw [show α₁ = 1 - α₀ by linarith]
    simp only [sub_smul, one_smul, neg_smul, smul_sub]; abel
  have hr₀ : ‖G x₀ - G z - fderiv ℝ G z (x₀ - z)‖ ≤ (L : ℝ) / 2 * |α₁| ^ 2 * ‖x₀ - x₁‖ ^ 2 :=
    (norm_sub_fderiv_le_of_lipschitzOnWith hU hDiff hLip hz hx₀).trans_eq <| by
      rw [hx₀z, norm_smul, Real.norm_eq_abs, mul_pow]; ring
  have hr₁ : ‖G x₁ - G z - fderiv ℝ G z (x₁ - z)‖ ≤ (L : ℝ) / 2 * |α₀| ^ 2 * ‖x₀ - x₁‖ ^ 2 :=
    (norm_sub_fderiv_le_of_lipschitzOnWith hU hDiff hLip hz hx₁).trans_eq <| by
      rw [hx₁z, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow]; ring
  calc
    ‖α₀ • (G x₀ - G z - (fderiv ℝ G z).toLinearMap (x₀ - z)) +
        α₁ • (G x₁ - G z - (fderiv ℝ G z).toLinearMap (x₁ - z))‖
      ≤ ‖α₀ • (G x₀ - G z - fderiv ℝ G z (x₀ - z))‖ +
          ‖α₁ • (G x₁ - G z - fderiv ℝ G z (x₁ - z))‖ := norm_add_le _ _
    _ = |α₀| * ‖G x₀ - G z - fderiv ℝ G z (x₀ - z)‖ +
          |α₁| * ‖G x₁ - G z - fderiv ℝ G z (x₁ - z)‖ := by simp [norm_smul]
    _ ≤ |α₀| * ((L : ℝ) / 2 * |α₁| ^ 2 * ‖x₀ - x₁‖ ^ 2) +
          |α₁| * ((L : ℝ) / 2 * |α₀| ^ 2 * ‖x₀ - x₁‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hr₀ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hr₁ (abs_nonneg _))
    _ = (L : ℝ) / 2 * |α₀| * |α₁| * (|α₀| + |α₁|) * ‖x₀ - x₁‖ ^ 2 := by ring

/-- Nonsmooth Lipschitz two-point affine interpolation defect bound via expansion at $x_0$: if
$G_N : E \to F$ satisfies $\|G_N(x) - G_N(y)\| \le c_N \|x - y\|$ on $U$, $\alpha_0 + \alpha_1 = 1$,
and $x_0, x_1, \alpha_0 x_0 + \alpha_1 x_1 \in U$, then
$\|(\alpha_0 G_N(x_0) + \alpha_1 G_N(x_1)) - G_N(\alpha_0 x_0 + \alpha_1 x_1)\| \le
2 c_N |\alpha_1| \|x_0 - x_1\|$. -/
theorem norm_affine_defect_le_of_lipschitzOn {Gₙ : E → F} {U : Set E} {cₙ : ℝ}
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖Gₙ x - Gₙ y‖ ≤ cₙ * ‖x - y‖)
    {x₀ x₁ : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) (hz : α₀ • x₀ + α₁ • x₁ ∈ U) :
    ‖(α₀ • Gₙ x₀ + α₁ • Gₙ x₁) - Gₙ (α₀ • x₀ + α₁ • x₁)‖ ≤
      2 * cₙ * |α₁| * ‖x₀ - x₁‖ := by
  rw [affine_defect_eq_sub_taylor_at_left Gₙ 0 x₀ x₁ hα]
  set z := α₀ • x₀ + α₁ • x₁
  simp only [LinearMap.zero_apply, sub_zero]
  have hzx := affine_combo_sub_left x₀ x₁ hα
  have hb₁ : ‖Gₙ x₁ - Gₙ x₀‖ ≤ cₙ * ‖x₀ - x₁‖ := by simpa [norm_sub_rev] using hLip x₁ hx₁ x₀ hx₀
  have hbz : ‖Gₙ z - Gₙ x₀‖ ≤ cₙ * (|α₁| * ‖x₀ - x₁‖) := by
    have h := hLip z hz x₀ hx₀
    rwa [hzx, norm_smul, Real.norm_eq_abs, norm_sub_rev x₁ x₀] at h
  calc
    ‖α₁ • (Gₙ x₁ - Gₙ x₀) - (Gₙ z - Gₙ x₀)‖
      ≤ ‖α₁ • (Gₙ x₁ - Gₙ x₀)‖ + ‖Gₙ z - Gₙ x₀‖ := norm_sub_le _ _
    _ = |α₁| * ‖Gₙ x₁ - Gₙ x₀‖ + ‖Gₙ z - Gₙ x₀‖ := by simp [norm_smul]
    _ ≤ |α₁| * (cₙ * ‖x₀ - x₁‖) + cₙ * (|α₁| * ‖x₀ - x₁‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _)) hbz
    _ = 2 * cₙ * |α₁| * ‖x₀ - x₁‖ := by ring

end TaylorAffineDefect

section SmoothPlusNonsmoothContraction

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fundamental one-step residual bound for undamped ($\beta = 1$) depth-one Anderson or EDIIS
updates on a smooth-plus-nonsmooth decomposition $G = G_S + G_N$ over a convex set
$U \subseteq E$: if $G$ is $c$-Lipschitz on $U$, $G_S$ has $L$-Lipschitz Fréchet derivative on
$U$, $G_N$ is $c_N$-Lipschitz on $U$, $\alpha_0 + \alpha_1 = 1$, and $u_k, u_{k-1}, z_k =
\alpha_0 u_k + \alpha_1 u_{k-1}, u_{k+1} = \alpha_0 G(u_k) + \alpha_1 G(u_{k-1}) \in U$, then
$\|w(u_{k+1})\| \le c \|\alpha_0 w(u_k) + \alpha_1 w(u_{k-1})\| + \frac{L}{2} |\alpha_1|
(1 + |\alpha_1|) \|u_k - u_{k-1}\|^2 + 2 c_N |\alpha_1| \|u_k - u_{k-1}\|$. -/
theorem andersonOne_step_residual_le_of_decomposition {G Gₛ Gₙ : E → E} {U : Set E}
    (hU : Convex ℝ U) (hDecomp : ∀ x ∈ U, G x = Gₛ x + Gₙ x)
    {c cₙ : ℝ} (hLipG : ∀ x ∈ U, ∀ y ∈ U, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffS : ∀ z ∈ U, DifferentiableAt ℝ Gₛ z) {L : ℝ≥0}
    (hLipS : LipschitzOnWith L (fderiv ℝ Gₛ) U)
    (hLipN : ∀ x ∈ U, ∀ y ∈ U, ‖Gₙ x - Gₙ y‖ ≤ cₙ * ‖x - y‖)
    {uₖ uₚ : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (huₖ : uₖ ∈ U) (huₚ : uₚ ∈ U)
    (hz : α₀ • uₖ + α₁ • uₚ ∈ U)
    (hu_next : andersonStep G ![uₖ, uₚ] ![α₀, α₁] 1 ∈ U) :
    ‖andersonResidual G (andersonStep G ![uₖ, uₚ] ![α₀, α₁] 1)‖ ≤
      c * ‖α₀ • andersonResidual G uₖ + α₁ • andersonResidual G uₚ‖ +
        (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖uₖ - uₚ‖ ^ 2 +
          2 * cₙ * |α₁| * ‖uₖ - uₚ‖ := by
  set uNext := andersonStep G ![uₖ, uₚ] ![α₀, α₁] 1
  set z := α₀ • uₖ + α₁ • uₚ
  set δ := (α₀ • G uₖ + α₁ • G uₚ) - G z
  have huNext_eq : uNext = α₀ • G uₖ + α₁ • G uₚ := by
    simp [uNext, andersonStep_one, Fin.sum_univ_two]
  have hres_exact : andersonResidual G uNext = (G uNext - G z) - δ := by
    rw [andersonResidual_apply, huNext_eq]; dsimp only [δ]; abel
  have huNext_sub_z : uNext - z = α₀ • andersonResidual G uₖ + α₁ • andersonResidual G uₚ := by
    rw [huNext_eq, andersonResidual_apply, andersonResidual_apply]; dsimp only [z]
    simp only [smul_sub]; abel
  have hG_diff :
      ‖G uNext - G z‖ ≤ c * ‖α₀ • andersonResidual G uₖ + α₁ • andersonResidual G uₚ‖ := by
    have h := hLipG uNext hu_next z hz; rwa [huNext_sub_z] at h
  have hδ_split : δ = ((α₀ • Gₛ uₖ + α₁ • Gₛ uₚ) - Gₛ z) +
      ((α₀ • Gₙ uₖ + α₁ • Gₙ uₚ) - Gₙ z) := by
    dsimp only [δ]; rw [hDecomp uₖ huₖ, hDecomp uₚ huₚ, hDecomp z hz]; simp only [smul_add]; abel
  have hδS := norm_affine_defect_le_of_lipschitzOnWith_fderiv_left hU hDiffS hLipS hα huₖ huₚ hz
  have hδN := norm_affine_defect_le_of_lipschitzOn hLipN hα huₖ huₚ hz
  have hδ_le : ‖δ‖ ≤ (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖uₖ - uₚ‖ ^ 2 +
      2 * cₙ * |α₁| * ‖uₖ - uₚ‖ := by
    rw [hδ_split]; exact (norm_add_le _ _).trans (add_le_add hδS hδN)
  calc
    ‖andersonResidual G uNext‖ = ‖(G uNext - G z) - δ‖ := by rw [hres_exact]
    _ ≤ ‖G uNext - G z‖ + ‖δ‖ := norm_sub_le _ _
    _ ≤ c * ‖α₀ • andersonResidual G uₖ + α₁ • andersonResidual G uₚ‖ +
          ((L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖uₖ - uₚ‖ ^ 2 +
            2 * cₙ * |α₁| * ‖uₖ - uₚ‖) := add_le_add hG_diff hδ_le
    _ = c * ‖α₀ • andersonResidual G uₖ + α₁ • andersonResidual G uₚ‖ +
          (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖uₖ - uₚ‖ ^ 2 +
            2 * cₙ * |α₁| * ‖uₖ - uₚ‖ := by ring

end SmoothPlusNonsmoothContraction

section DepthOneContractiveWeights

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let $H$ be a real inner-product space. Depth-one contractive weight predicate for vectors
$w_0, w_1 \in H$ and weights $\alpha_0, \alpha_1 \in \mathbb{R}$, satisfied simultaneously by
unconstrained `IsAndersonMinimizer` and simplex-constrained `IsSimplexAndersonMinimizer` with
`innerₗ`: unit sum $\alpha_0 + \alpha_1 = 1$, combination norm $\|\alpha_0 w_0 + \alpha_1 w_1\| \le
\|w_0\|$, and Cauchy–Schwarz product bound $|\alpha_1| \|w_0 - w_1\| \le \|w_0\|$. -/
def IsDepthOneContractiveWeight (w₀ w₁ : H) (α₀ α₁ : ℝ) : Prop :=
  α₀ + α₁ = 1 ∧
    ‖α₀ • w₀ + α₁ • w₁‖ ≤ ‖w₀‖ ∧
    |α₁| * ‖w₀ - w₁‖ ≤ ‖w₀‖

/-- Unfolding equivalence for `IsDepthOneContractiveWeight` into unit sum, combination norm
contraction, and Cauchy–Schwarz product bound. -/
@[simp, grind =]
lemma isDepthOneContractiveWeight_iff {w₀ w₁ : H} {α₀ α₁ : ℝ} :
    IsDepthOneContractiveWeight w₀ w₁ α₀ α₁ ↔
      α₀ + α₁ = 1 ∧
        ‖α₀ • w₀ + α₁ • w₁‖ ≤ ‖w₀‖ ∧
        |α₁| * ‖w₀ - w₁‖ ≤ ‖w₀‖ :=
  Iff.rfl

/-- Unconstrained depth-one Anderson minimizers satisfy `IsDepthOneContractiveWeight`. -/
lemma IsAndersonMinimizer.isDepthOneContractiveWeight {w₀ w₁ : H} {α₀ α₁ : ℝ}
    (hα : IsAndersonMinimizer (innerₗ H) ![w₀, w₁] ![α₀, α₁]) :
    IsDepthOneContractiveWeight w₀ w₁ α₀ α₁ := by
  have hB := isInnerProductForm_innerₗ H
  refine ⟨hα.add_eq_one_of_fin_two, ?_, by simpa using hα.abs_mul_formNorm_sub_le hB⟩
  simpa [affineComb_def, Fin.sum_univ_two] using hα.formNorm_affineComb_le_zero

/-- Simplex-constrained depth-one EDIIS minimizers satisfy `IsDepthOneContractiveWeight`. -/
lemma IsSimplexAndersonMinimizer.isDepthOneContractiveWeight {w₀ w₁ : H} {α₀ α₁ : ℝ}
    (hα : IsSimplexAndersonMinimizer (innerₗ H) ![w₀, w₁] ![α₀, α₁]) :
    IsDepthOneContractiveWeight w₀ w₁ α₀ α₁ := by
  have hB := isInnerProductForm_innerₗ H
  refine ⟨by simpa [Fin.sum_univ_two] using hα.isProbDist.sum_eq_one,
    by simpa [affineComb_def, Fin.sum_univ_two] using hα.formNorm_affineComb_le_zero, ?_⟩
  by_cases hne : w₀ = w₁
  · subst hne; simp
  · rw [eq_ediisOneWeight_of_isSimplexAndersonMinimizer hB hne hα]
    simpa using abs_ediisOneWeight_mul_formNorm_sub_le hB w₀ w₁

/-- The Picard weight $(1, 0)$ satisfies `IsDepthOneContractiveWeight` for all $w_0, w_1 \in H$. -/
lemma isDepthOneContractiveWeight_one_zero (w₀ w₁ : H) :
    IsDepthOneContractiveWeight w₀ w₁ 1 0 := by
  simp [IsDepthOneContractiveWeight]

/-- Positive non-vacuity witness for `IsDepthOneContractiveWeight` on $\mathbb{R}$ with distinct
residuals $w_0 \ne w_1$ and a nontrivial tail weight $\alpha_1 = 1$. -/
lemma exists_isDepthOneContractiveWeight :
    ∃ (w₀ w₁ α₀ α₁ : ℝ), w₀ ≠ w₁ ∧ IsDepthOneContractiveWeight w₀ w₁ α₀ α₁ :=
  ⟨1, 0, 0, 1, one_ne_zero, by norm_num [IsDepthOneContractiveWeight]⟩

/-- The zero weight $(0, 0)$ fails `IsDepthOneContractiveWeight` for all $w_0, w_1 \in H$. -/
lemma not_isDepthOneContractiveWeight_zero_zero (w₀ w₁ : H) :
    ¬ IsDepthOneContractiveWeight w₀ w₁ 0 0 := by
  simp [IsDepthOneContractiveWeight]

/-- On any nontrivial real inner-product space $H$, there exist distinct vectors $w_0 \ne w_1$ and
weights $(\alpha_0, \alpha_1)$ failing `IsDepthOneContractiveWeight`. -/
lemma exists_not_isDepthOneContractiveWeight [Nontrivial H] :
    ∃ (w₀ w₁ : H) (α₀ α₁ : ℝ), w₀ ≠ w₁ ∧ ¬ IsDepthOneContractiveWeight w₀ w₁ α₀ α₁ := by
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : H)
  exact ⟨w₀, 0, 0, 0, hw₀, not_isDepthOneContractiveWeight_zero_zero w₀ 0⟩

end DepthOneContractiveWeights

section InnerProductRLinearPrefix

open scoped NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma andersonOne_rLinear_one_step {G Gₛ Gₙ : H → H} {uStar : H}
    (hFix : G uStar = uStar) {r δ c cₙ cHat : ℝ} (hδ_pos : 0 < δ) (h2δ_le_r : 2 * δ ≤ r)
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) (hcₙ_nonneg : 0 ≤ cₙ) (hcHat_lt_one : cHat < 1)
    (hDecomp : ∀ x ∈ Metric.closedBall uStar r, G x = Gₛ x + Gₙ x)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffS : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ Gₛ z) {L : ℝ≥0}
    (hLipS : LipschitzOnWith L (fderiv ℝ Gₛ) (Metric.closedBall uStar r))
    (hLipN : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖Gₙ x - Gₙ y‖ ≤ cₙ * ‖x - y‖)
    (hδ_rate : c + (2 * cₙ + 3 / 2 * (L : ℝ) * δ) / (1 - c) ≤ cHat)
    {uₖ uₚ uNext : H} {α₀ α₁ : ℝ}
    (hwt : IsDepthOneContractiveWeight (andersonResidual G uₖ) (andersonResidual G uₚ) α₀ α₁)
    (huNext_eq : uNext = andersonStep G ![uₖ, uₚ] ![α₀, α₁] 1)
    (huₖ_δ : uₖ ∈ Metric.closedBall uStar δ) (huₚ_δ : uₚ ∈ Metric.closedBall uStar δ)
    (hwₖ_le_δ : ‖andersonResidual G uₖ‖ ≤ (1 - c) * δ) :
    uNext ∈ Metric.closedBall uStar δ ∧
      ‖andersonResidual G uNext‖ ≤ cHat * ‖andersonResidual G uₖ‖ := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt_one
  have hδ_le_r : δ ≤ r := by linarith
  obtain ⟨hα_sum, hcomb_le, hα1_prod⟩ := hwt
  set wₖ := andersonResidual G uₖ
  set wₚ := andersonResidual G uₚ
  have huₖ_r : uₖ ∈ Metric.closedBall uStar r :=
    Metric.closedBall_subset_closedBall hδ_le_r huₖ_δ
  have huₚ_r : uₚ ∈ Metric.closedBall uStar r :=
    Metric.closedBall_subset_closedBall hδ_le_r huₚ_δ
  have hdiff_le_wsub : (1 - c) * ‖uₖ - uₚ‖ ≤ ‖wₖ - wₚ‖ := by
    have h := one_sub_mul_formNorm_sub_le_andersonResidual_sub (isInnerProductForm_innerₗ H)
      (G := G) (x := uₚ) (y := uₖ) (by simpa using hLipG uₖ huₖ_r uₚ huₚ_r)
    simpa [wₖ, wₚ] using h
  have hα1_step : |α₁| * ‖uₖ - uₚ‖ ≤ ‖wₖ‖ / (1 - c) := by
    rw [le_div_iff₀ h1mc]
    calc
      |α₁| * ‖uₖ - uₚ‖ * (1 - c) = |α₁| * ((1 - c) * ‖uₖ - uₚ‖) := by ring
      _ ≤ |α₁| * ‖wₖ - wₚ‖ := mul_le_mul_of_nonneg_left hdiff_le_wsub (abs_nonneg _)
      _ ≤ ‖wₖ‖ := hα1_prod
  have hα1_step_δ : |α₁| * ‖uₖ - uₚ‖ ≤ δ :=
    hα1_step.trans ((div_le_iff₀' h1mc).mpr hwₖ_le_δ)
  have hstep_2δ : ‖uₖ - uₚ‖ ≤ 2 * δ := by
    have hk_d : ‖uₖ - uStar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using huₖ_δ
    have hp_d : ‖uₚ - uStar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using huₚ_δ
    have htri := norm_sub_le_norm_sub_add_norm_sub uₖ uStar uₚ
    rw [norm_sub_rev uStar uₚ] at htri; linarith
  have hz_mem : α₀ • uₖ + α₁ • uₚ ∈ Metric.closedBall uStar r := by
    have hz_eq : (α₀ • uₖ + α₁ • uₚ) - uStar = (uₖ - uStar) - α₁ • (uₖ - uₚ) := by
      rw [show α₀ = 1 - α₁ by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [Metric.mem_closedBall, dist_eq_norm, hz_eq]
    have hk_d : ‖uₖ - uStar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using huₖ_δ
    have hα1_norm : ‖α₁ • (uₖ - uₚ)‖ ≤ δ := by rwa [norm_smul, Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith)
  have hu_next_r : andersonStep G ![uₖ, uₚ] ![α₀, α₁] 1 ∈ Metric.closedBall uStar r := by
    have hstep_eq : andersonStep G ![uₖ, uₚ] ![α₀, α₁] 1 - uStar =
        (G uₖ - G uStar) - α₁ • (G uₖ - G uₚ) := by
      rw [andersonStep_one, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hFix, show α₀ = 1 - α₁ by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [Metric.mem_closedBall, dist_eq_norm, hstep_eq]
    have hk_d : ‖uₖ - uStar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using huₖ_δ
    have hG1 : ‖G uₖ - G uStar‖ ≤ c * δ :=
      (hLipG uₖ huₖ_r uStar (Metric.mem_closedBall_self (hδ_pos.le.trans hδ_le_r))).trans
        (mul_le_mul_of_nonneg_left hk_d hc_nonneg)
    have hG2 : ‖α₁ • (G uₖ - G uₚ)‖ ≤ c * δ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |α₁| * ‖G uₖ - G uₚ‖ ≤ |α₁| * (c * ‖uₖ - uₚ‖) :=
            mul_le_mul_of_nonneg_left (hLipG uₖ huₖ_r uₚ huₚ_r) (abs_nonneg _)
        _ = c * (|α₁| * ‖uₖ - uₚ‖) := by ring
        _ ≤ c * δ := mul_le_mul_of_nonneg_left hα1_step_δ hc_nonneg
    exact (norm_sub_le _ _).trans (by nlinarith)
  have hstep_res := andersonOne_step_residual_le_of_decomposition
    (convex_closedBall uStar r) hDecomp hLipG hDiffS hLipS hLipN hα_sum
    huₖ_r huₚ_r hz_mem hu_next_r
  rw [← huNext_eq] at hstep_res hu_next_r
  have hquad_term :
      (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖uₖ - uₚ‖ ^ 2 ≤
        3 / 2 * (L : ℝ) * δ / (1 - c) * ‖wₖ‖ := by
    have hd_prod : (1 + |α₁|) * ‖uₖ - uₚ‖ ≤ 3 * δ := by
      linarith [show (1 + |α₁|) * ‖uₖ - uₚ‖ = ‖uₖ - uₚ‖ + |α₁| * ‖uₖ - uₚ‖ by ring]
    calc
      (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖uₖ - uₚ‖ ^ 2
        = (L : ℝ) / 2 * (|α₁| * ‖uₖ - uₚ‖) * ((1 + |α₁|) * ‖uₖ - uₚ‖) := by ring
      _ ≤ (L : ℝ) / 2 * (‖wₖ‖ / (1 - c)) * (3 * δ) := by
          have hL2 : 0 ≤ (L : ℝ) / 2 := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hα1_step hL2) hd_prod
            (mul_nonneg (by positivity) (norm_nonneg _))
            (mul_nonneg hL2 (div_nonneg (norm_nonneg _) h1mc.le))
      _ = 3 / 2 * (L : ℝ) * δ / (1 - c) * ‖wₖ‖ := by ring
  have hlin_term : 2 * cₙ * |α₁| * ‖uₖ - uₚ‖ ≤ 2 * cₙ / (1 - c) * ‖wₖ‖ := by
    calc
      2 * cₙ * |α₁| * ‖uₖ - uₚ‖ = 2 * cₙ * (|α₁| * ‖uₖ - uₚ‖) := by ring
      _ ≤ 2 * cₙ * (‖wₖ‖ / (1 - c)) := mul_le_mul_of_nonneg_left hα1_step (by positivity)
      _ = 2 * cₙ / (1 - c) * ‖wₖ‖ := by ring
  have hw_next : ‖andersonResidual G uNext‖ ≤ cHat * ‖wₖ‖ := by
    calc
      ‖andersonResidual G uNext‖
        ≤ c * ‖α₀ • wₖ + α₁ • wₚ‖ +
            (L : ℝ) / 2 * |α₁| * (1 + |α₁|) * ‖uₖ - uₚ‖ ^ 2 +
            2 * cₙ * |α₁| * ‖uₖ - uₚ‖ := hstep_res
      _ ≤ c * ‖wₖ‖ + 3 / 2 * (L : ℝ) * δ / (1 - c) * ‖wₖ‖ + 2 * cₙ / (1 - c) * ‖wₖ‖ := by gcongr
      _ = (c + (2 * cₙ + 3 / 2 * (L : ℝ) * δ) / (1 - c)) * ‖wₖ‖ := by ring
      _ ≤ cHat * ‖wₖ‖ := mul_le_mul_of_nonneg_right hδ_rate (norm_nonneg _)
  have hw_next_δ : ‖andersonResidual G uNext‖ ≤ (1 - c) * δ :=
    hw_next.trans ((mul_le_mul hcHat_lt_one.le hwₖ_le_δ (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hlipx := hLipG uNext hu_next_r uStar (Metric.mem_closedBall_self (hδ_pos.le.trans hδ_le_r))
  have hdist := formNorm_sub_fixedPt_le_div_one_sub (isInnerProductForm_innerₗ H) hFix
    hc_lt_one (by simpa using hlipx)
  simp only [formNorm_innerₗ] at hdist
  refine ⟨?_, hw_next⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hdist.trans ((div_le_iff₀' h1mc).mpr hw_next_δ)

/-- Quantitative local monotone residual contraction for undamped ($\beta = 1$) depth-one Anderson
acceleration and EDIIS(1) on $G = G_S + G_N$: if $\delta > 0$, $2 \delta \le r$, $G(u^*) = u^*$,
$G$ is $c$-contractive ($0 \le c < 1$) on $\overline{B}(u^*, r)$, $G_S$ has $L$-Lipschitz
derivative on $\overline{B}(u^*, r)$, $G_N$ is $c_N$-Lipschitz ($c_N \ge 0$) on
$\overline{B}(u^*, r)$, and $c + \frac{2 c_N + 3 L \delta / 2}{1 - c} \le \hat{c} < 1$, then for
every sequence starting within $\|u_0 - u^*\| \le \frac{1 - c}{1 + c} \delta$ with $u_1 = G(u_0)$
and stepwise `IsDepthOneContractiveWeight` updates, every iterate remains in
$\overline{B}(u^*, \delta)$ and satisfies $\|w(u_{k+1})\| \le \hat{c} \|w(u_k)\|$ and
$\|w(u_k)\| \le \hat{c}^k \|w(u_0)\|$. -/
theorem andersonOne_rLinear_prefix_bounds {G Gₛ Gₙ : H → H} {uStar : H}
    (hFix : G uStar = uStar) {r δ c cₙ cHat : ℝ} (hδ_pos : 0 < δ) (h2δ_le_r : 2 * δ ≤ r)
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) (hcₙ_nonneg : 0 ≤ cₙ) (hcHat_lt_one : cHat < 1)
    (hDecomp : ∀ x ∈ Metric.closedBall uStar r, G x = Gₛ x + Gₙ x)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffS : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ Gₛ z) {L : ℝ≥0}
    (hLipS : LipschitzOnWith L (fderiv ℝ Gₛ) (Metric.closedBall uStar r))
    (hLipN : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖Gₙ x - Gₙ y‖ ≤ cₙ * ‖x - y‖)
    (hδ_rate : c + (2 * cₙ + 3 / 2 * (L : ℝ) * δ) / (1 - c) ≤ cHat)
    {u : ℕ → H} {α : ℕ → Fin 2 → ℝ}
    (hu0_dist : ‖u 0 - uStar‖ ≤ (1 - c) / (1 + c) * δ)
    (hu1 : u 1 = G (u 0))
    (hStep : ∀ k : ℕ, 1 ≤ k →
      IsDepthOneContractiveWeight (andersonResidual G (u k)) (andersonResidual G (u (k - 1)))
          (α k 0) (α k 1) ∧
        u (k + 1) = andersonStep G ![u k, u (k - 1)] ![α k 0, α k 1] 1) :
    ∀ n : ℕ,
      u n ∈ Metric.closedBall uStar δ ∧
      ‖andersonResidual G (u n)‖ ≤ cHat ^ n * ‖andersonResidual G (u 0)‖ ∧
      ‖andersonResidual G (u (n + 1))‖ ≤ cHat * ‖andersonResidual G (u n)‖ := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt_one
  have h1pc : 0 < 1 + c := by linarith
  have hδ_le_r : δ ≤ r := by linarith
  have hc_le_cHat : c ≤ cHat := by
    have hdiv : 0 ≤ (2 * cₙ + 3 / 2 * (L : ℝ) * δ) / (1 - c) :=
      div_nonneg (by positivity) h1mc.le
    linarith
  have hcHat_nonneg : 0 ≤ cHat := hc_nonneg.trans hc_le_cHat
  have hu0_ball_δ : u 0 ∈ Metric.closedBall uStar δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [(div_le_one h1pc).mpr (by linarith : 1 - c ≤ 1 + c)]
  have hu0_ball_r : u 0 ∈ Metric.closedBall uStar r :=
    Metric.closedBall_subset_closedBall hδ_le_r hu0_ball_δ
  have hw0_le : ‖andersonResidual G (u 0)‖ ≤ (1 - c) * δ := by
    have hlip0 := hLipG (u 0) hu0_ball_r uStar
      (Metric.mem_closedBall_self (hδ_pos.le.trans hδ_le_r))
    have hres := formNorm_andersonResidual_le_one_add_mul (isInnerProductForm_innerₗ H) hFix
      (by simpa using hlip0)
    simp only [formNorm_innerₗ] at hres
    calc
      ‖andersonResidual G (u 0)‖ ≤ (1 + c) * ‖u 0 - uStar‖ := hres
      _ ≤ (1 + c) * ((1 - c) / (1 + c) * δ) := mul_le_mul_of_nonneg_left hu0_dist h1pc.le
      _ = (1 - c) * δ := by field_simp [h1pc.ne']
  have hu1_ball_δ : u 1 ∈ Metric.closedBall uStar δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hu1, ← hFix]
    have hlip0 := hLipG (u 0) hu0_ball_r uStar
      (Metric.mem_closedBall_self (hδ_pos.le.trans hδ_le_r))
    have hu0_norm : ‖u 0 - uStar‖ ≤ δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu0_ball_δ
    exact hlip0.trans ((mul_le_mul hc_lt_one.le hu0_norm (norm_nonneg _) zero_le_one).trans_eq
      (one_mul δ))
  have hw1_step : ‖andersonResidual G (u 1)‖ ≤ cHat * ‖andersonResidual G (u 0)‖ := by
    have hu1_ball_r := Metric.closedBall_subset_closedBall hδ_le_r hu1_ball_δ
    rw [show andersonResidual G (u 1) = G (u 1) - G (u 0) by rw [andersonResidual_apply, hu1]]
    calc
      ‖G (u 1) - G (u 0)‖ ≤ c * ‖u 1 - u 0‖ := hLipG (u 1) hu1_ball_r (u 0) hu0_ball_r
      _ = c * ‖andersonResidual G (u 0)‖ := by rw [hu1, ← andersonResidual_apply]
      _ ≤ cHat * ‖andersonResidual G (u 0)‖ :=
          mul_le_mul_of_nonneg_right hc_le_cHat (norm_nonneg _)
  suffices hPair : ∀ n : ℕ,
      u n ∈ Metric.closedBall uStar δ ∧
      u (n + 1) ∈ Metric.closedBall uStar δ ∧
      ‖andersonResidual G (u n)‖ ≤ cHat ^ n * ‖andersonResidual G (u 0)‖ ∧
      ‖andersonResidual G (u (n + 1))‖ ≤ cHat * ‖andersonResidual G (u n)‖ by
    intro n; obtain ⟨h1, _, h3, h4⟩ := hPair n; exact ⟨h1, h3, h4⟩
  intro n
  induction n with
  | zero => exact ⟨hu0_ball_δ, hu1_ball_δ, by simp, hw1_step⟩
  | succ m ih =>
    obtain ⟨hum_δ, hum1_δ, hwm_pow, hwm1_step⟩ := ih
    have hwm1_pow : ‖andersonResidual G (u (m + 1))‖ ≤
        cHat ^ (m + 1) * ‖andersonResidual G (u 0)‖ := by
      calc
        ‖andersonResidual G (u (m + 1))‖ ≤ cHat * ‖andersonResidual G (u m)‖ := hwm1_step
        _ ≤ cHat * (cHat ^ m * ‖andersonResidual G (u 0)‖) :=
            mul_le_mul_of_nonneg_left hwm_pow hcHat_nonneg
        _ = cHat ^ (m + 1) * ‖andersonResidual G (u 0)‖ := by rw [pow_succ']; ring
    have hwm1_δ : ‖andersonResidual G (u (m + 1))‖ ≤ (1 - c) * δ :=
      hwm1_pow.trans ((mul_le_mul (pow_le_one₀ hcHat_nonneg hcHat_lt_one.le) hw0_le
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    obtain ⟨hwt_m, hstep_m⟩ := hStep (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    rw [Nat.succ_sub_one m] at hwt_m hstep_m
    obtain ⟨hum2_δ, hwm2_step⟩ := andersonOne_rLinear_one_step hFix hδ_pos h2δ_le_r
      hc_nonneg hc_lt_one hcₙ_nonneg hcHat_lt_one hDecomp hLipG hDiffS hLipS hLipN hδ_rate
      hwt_m hstep_m hum1_δ hum_δ hwm1_δ
    exact ⟨hum1_δ, hum2_δ, hwm1_pow, hwm2_step⟩

end InnerProductRLinearPrefix

section InnerProductRLinearNeighborhood

open scoped NNReal
open ProbabilityTheory (IsProbDist isProbDist_comp_equiv_iff)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local neighborhood existence theorem for monotone R-linear residual contraction of undamped
($\beta = 1$) depth-one Anderson acceleration and EDIIS(1) on $G = G_S + G_N$: if $r > 0$,
$0 \le c < 1$, $c_N \ge 0$, and $c + \frac{2 c_N}{1 - c} < \hat{c} < 1$, then there exists an
initial radius $\delta_0 > 0$ such that every iterate sequence starting in
$\overline{B}(u^*, \delta_0)$ with $u_1 = G(u_0)$ and `IsDepthOneContractiveWeight` updates stays
in $\overline{B}(u^*, r)$ and satisfies $\|w(u_{k+1})\| \le \hat{c} \|w(u_k)\|$ and
$\|w(u_k)\| \le \hat{c}^k \|w(u_0)\|$ for all $k \in \mathbb{N}$. -/
theorem exists_ball_andersonOne_rLinear_contraction {G Gₛ Gₙ : H → H} {uStar : H}
    (hFix : G uStar = uStar) {r c cₙ cHat : ℝ} (hr_pos : 0 < r)
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) (hcₙ_nonneg : 0 ≤ cₙ)
    (hcHat_gt : c + 2 * cₙ / (1 - c) < cHat) (hcHat_lt_one : cHat < 1)
    (hDecomp : ∀ x ∈ Metric.closedBall uStar r, G x = Gₛ x + Gₙ x)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffS : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ Gₛ z) {L : ℝ≥0}
    (hLipS : LipschitzOnWith L (fderiv ℝ Gₛ) (Metric.closedBall uStar r))
    (hLipN : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖Gₙ x - Gₙ y‖ ≤ cₙ * ‖x - y‖) :
    ∃ δ₀ > 0, ∀ (u : ℕ → H) (α : ℕ → Fin 2 → ℝ),
      u 0 ∈ Metric.closedBall uStar δ₀ →
      u 1 = G (u 0) →
      (∀ k : ℕ, 1 ≤ k →
        IsDepthOneContractiveWeight (andersonResidual G (u k)) (andersonResidual G (u (k - 1)))
            (α k 0) (α k 1) ∧
          u (k + 1) = andersonStep G ![u k, u (k - 1)] ![α k 0, α k 1] 1) →
      ∀ n : ℕ,
        u n ∈ Metric.closedBall uStar r ∧
        ‖andersonResidual G (u n)‖ ≤ cHat ^ n * ‖andersonResidual G (u 0)‖ ∧
        ‖andersonResidual G (u (n + 1))‖ ≤ cHat * ‖andersonResidual G (u n)‖ := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt_one
  have h1pc : 0 < 1 + c := by linarith
  let denom : ℝ := 3 / 2 * (L : ℝ) + 1
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let δ : ℝ := min (r / 2) ((cHat - (c + 2 * cₙ / (1 - c))) * (1 - c) / denom)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos)
    (div_pos (mul_pos (sub_pos.mpr hcHat_gt) h1mc) hdenom_pos)
  have h2δ_le_r : 2 * δ ≤ r := by
    have hle : δ ≤ r / 2 := min_le_left _ _
    linarith
  have hδ_le_r : δ ≤ r := by linarith
  have hδ_rate : c + (2 * cₙ + 3 / 2 * (L : ℝ) * δ) / (1 - c) ≤ cHat := by
    have hmul : δ * denom ≤ (cHat - (c + 2 * cₙ / (1 - c))) * (1 - c) :=
      (le_div_iff₀ hdenom_pos).mp (min_le_right _ _)
    have hLδ : 3 / 2 * (L : ℝ) * δ ≤ (cHat - (c + 2 * cₙ / (1 - c))) * (1 - c) :=
      (by dsimp only [denom]; linarith : 3 / 2 * (L : ℝ) * δ ≤ δ * denom).trans hmul
    rw [show c + (2 * cₙ + 3 / 2 * (L : ℝ) * δ) / (1 - c) =
      (c + 2 * cₙ / (1 - c)) + (3 / 2 * (L : ℝ) * δ) / (1 - c) by ring]
    linarith [(div_le_iff₀ h1mc).mpr hLδ]
  refine ⟨(1 - c) / (1 + c) * δ, mul_pos (div_pos h1mc h1pc) hδ_pos, fun u α hu0 hu1 hStep n ↦ ?_⟩
  obtain ⟨hmem_δ, hpow, hmono⟩ := andersonOne_rLinear_prefix_bounds hFix hδ_pos h2δ_le_r
    hc_nonneg hc_lt_one hcₙ_nonneg hcHat_lt_one hDecomp hLipG hDiffS hLipS hLipN hδ_rate
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu0) hu1 hStep n
  exact ⟨Metric.closedBall_subset_closedBall hδ_le_r hmem_δ, hpow, hmono⟩

private lemma depthOne_window_eval {α : Type*} (u : ℕ → α) {k : ℕ} (hm : 2 = min k 1 + 1) :
    andersonWindow u 1 k (finCongr hm 0) = u k ∧
      andersonWindow u 1 k (finCongr hm 1) = u (k - 1) := by
  refine ⟨by simp [andersonWindow_apply], ?_⟩
  have hval : (finCongr hm 1 : Fin (min k 1 + 1)).val = 1 := rfl
  rw [andersonWindow_apply, hval]

private lemma depthOne_window_step_eq (G : H → H) (u : ℕ → H) {k : ℕ} (hm : 2 = min k 1 + 1)
    (αk : Fin (min k 1 + 1) → ℝ) :
    andersonStep G (andersonWindow u 1 k) αk 1 =
      andersonStep G ![u k, u (k - 1)] ![αk (finCongr hm 0), αk (finCongr hm 1)] 1 := by
  obtain ⟨hwin0, hwin1⟩ := depthOne_window_eval u hm
  rw [andersonStep_one, ← (finCongr hm).sum_comp, Fin.sum_univ_two,
    hwin0, hwin1, andersonStep_one, Fin.sum_univ_two]
  rfl

private lemma depthOne_window_affineComb_eq (G : H → H) (u : ℕ → H) {k : ℕ}
    (hm : 2 = min k 1 + 1) (β : Fin (min k 1 + 1) → ℝ) :
    affineComb (fun j ↦ andersonResidual G (andersonWindow u 1 k j)) β =
      affineComb ![andersonResidual G (u k), andersonResidual G (u (k - 1))]
        ![β (finCongr hm 0), β (finCongr hm 1)] := by
  obtain ⟨hwin0, hwin1⟩ := depthOne_window_eval u hm
  rw [affineComb_def, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hwin0, hwin1,
    affineComb_def, Fin.sum_univ_two]
  rfl

private lemma exists_depthOne_contractiveWeight_seq_of_window_minimizer
    {P : ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → Prop}
    (hP_congr : ∀ {n₁ n₂ : ℕ} (h : n₁ + 1 = n₂ + 1) (β : Fin (n₂ + 1) → ℝ),
      P (β ∘ finCongr h) ↔ P β)
    (hContr : ∀ (w₀ w₁ : H) (α₀ α₁ : ℝ),
      P ![α₀, α₁] →
      (∀ α' : Fin 2 → ℝ, P α' →
        formNorm (innerₗ H) (affineComb ![w₀, w₁] ![α₀, α₁]) ≤
          formNorm (innerₗ H) (affineComb ![w₀, w₁] α')) →
      IsDepthOneContractiveWeight w₀ w₁ α₀ α₁)
    {G : H → H} {u : ℕ → H} {α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ}
    (hStepTraj : ∀ k : ℕ, 1 ≤ k →
      (P (α k) ∧
        ∀ α' : Fin (min k 1 + 1) → ℝ, P α' →
          formNorm (innerₗ H)
              (affineComb (fun j ↦ andersonResidual G (andersonWindow u 1 k j)) (α k)) ≤
            formNorm (innerₗ H)
              (affineComb (fun j ↦ andersonResidual G (andersonWindow u 1 k j)) α')) ∧
        u (k + 1) = andersonStep G (andersonWindow u 1 k) (α k) 1) :
    ∃ α2 : ℕ → Fin 2 → ℝ,
      ∀ k : ℕ, 1 ≤ k →
        IsDepthOneContractiveWeight (andersonResidual G (u k)) (andersonResidual G (u (k - 1)))
            (α2 k 0) (α2 k 1) ∧
          u (k + 1) = andersonStep G ![u k, u (k - 1)] ![α2 k 0, α2 k 1] 1 := by
  refine ⟨fun k ↦ if hk : 1 ≤ k then α k ∘ finCongr (by omega : 2 = min k 1 + 1) else ![1, 0],
    fun k hk ↦ ?_⟩
  obtain ⟨⟨hP_k, hopt_k⟩, hstep_k⟩ := hStepTraj k hk
  have hm : 1 + 1 = min k 1 + 1 := by omega
  have hpair_eta :
      ![α k (finCongr hm 0), α k (finCongr hm 1)] = α k ∘ finCongr hm := by
    ext i; fin_cases i <;> rfl
  simp only [hk, ↓reduceDIte, Function.comp_apply]
  refine ⟨hContr _ _ _ _ (by rw [hpair_eta]; exact (hP_congr hm (α k)).mpr hP_k)
    fun α' hα' ↦ ?_, ?_⟩
  · let α'' : Fin (min k 1 + 1) → ℝ := α' ∘ (finCongr hm).symm
    have hα'' : P α'' := (hP_congr hm.symm α').mpr hα'
    have hle := hopt_k α'' hα''
    have hα'_eta : ![α' 0, α' 1] = α' := by ext i; fin_cases i <;> rfl
    rw [depthOne_window_affineComb_eq G u hm (α k),
      depthOne_window_affineComb_eq G u hm α''] at hle
    simpa [α'', hα'_eta] using hle
  · rw [hstep_k, depthOne_window_step_eq G u hm (α k)]

/-- Specialization of `exists_ball_andersonOne_rLinear_contraction` to full depth-$1$
unconstrained Anderson trajectories `IsAndersonTrajectory` at depth $1$ with `innerₗ`. -/
theorem exists_ball_andersonTrajectory_depth_one_rLinear {G Gₛ Gₙ : H → H} {uStar : H}
    (hFix : G uStar = uStar) {r c cₙ cHat : ℝ} (hr_pos : 0 < r)
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) (hcₙ_nonneg : 0 ≤ cₙ)
    (hcHat_gt : c + 2 * cₙ / (1 - c) < cHat) (hcHat_lt_one : cHat < 1)
    (hDecomp : ∀ x ∈ Metric.closedBall uStar r, G x = Gₛ x + Gₙ x)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffS : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ Gₛ z) {L : ℝ≥0}
    (hLipS : LipschitzOnWith L (fderiv ℝ Gₛ) (Metric.closedBall uStar r))
    (hLipN : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖Gₙ x - Gₙ y‖ ≤ cₙ * ‖x - y‖) :
    ∃ δ₀ > 0, ∀ (u : ℕ → H) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      u 0 ∈ Metric.closedBall uStar δ₀ →
      IsAndersonTrajectory (innerₗ H) G 1 (fun _ ↦ 1) u α →
      ∀ n : ℕ,
        u n ∈ Metric.closedBall uStar r ∧
        ‖andersonResidual G (u n)‖ ≤ cHat ^ n * ‖andersonResidual G (u 0)‖ ∧
        ‖andersonResidual G (u (n + 1))‖ ≤ cHat * ‖andersonResidual G (u n)‖ := by
  obtain ⟨δ₀, hδ₀, hMain⟩ := exists_ball_andersonOne_rLinear_contraction hFix hr_pos
    hc_nonneg hc_lt_one hcₙ_nonneg hcHat_gt hcHat_lt_one hDecomp hLipG hDiffS hLipS hLipN
  refine ⟨δ₀, hδ₀, fun u α hu0 hTraj ↦ ?_⟩
  obtain ⟨hu1, hStepTraj⟩ := isAndersonTrajectory_iff.mp hTraj
  obtain ⟨α2, hα2⟩ := exists_depthOne_contractiveWeight_seq_of_window_minimizer
    (P := @IsAffineWeight)
    (fun h β ↦ by simp only [isAffineWeight_iff, Function.comp_apply, (finCongr h).sum_comp])
    (fun _ _ _ _ hP hopt ↦
      (isAndersonMinimizer_iff.mpr ⟨hP, hopt⟩).isDepthOneContractiveWeight)
    fun k hk ↦ ⟨isAndersonMinimizer_iff.mp (hStepTraj k hk).1, (hStepTraj k hk).2⟩
  exact hMain u α2 hu0 hu1 hα2

/-- Specialization of `exists_ball_andersonOne_rLinear_contraction` to full depth-$1$
simplex-constrained EDIIS trajectories
`IsSimplexAndersonTrajectory` at depth $1$ with `innerₗ`. -/
theorem exists_ball_simplexAndersonTrajectory_depth_one_rLinear {G Gₛ Gₙ : H → H} {uStar : H}
    (hFix : G uStar = uStar) {r c cₙ cHat : ℝ} (hr_pos : 0 < r)
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) (hcₙ_nonneg : 0 ≤ cₙ)
    (hcHat_gt : c + 2 * cₙ / (1 - c) < cHat) (hcHat_lt_one : cHat < 1)
    (hDecomp : ∀ x ∈ Metric.closedBall uStar r, G x = Gₛ x + Gₙ x)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffS : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ Gₛ z) {L : ℝ≥0}
    (hLipS : LipschitzOnWith L (fderiv ℝ Gₛ) (Metric.closedBall uStar r))
    (hLipN : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖Gₙ x - Gₙ y‖ ≤ cₙ * ‖x - y‖) :
    ∃ δ₀ > 0, ∀ (u : ℕ → H) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      u 0 ∈ Metric.closedBall uStar δ₀ →
      IsSimplexAndersonTrajectory (innerₗ H) G 1 (fun _ ↦ 1) u α →
      ∀ n : ℕ,
        u n ∈ Metric.closedBall uStar r ∧
        ‖andersonResidual G (u n)‖ ≤ cHat ^ n * ‖andersonResidual G (u 0)‖ ∧
        ‖andersonResidual G (u (n + 1))‖ ≤ cHat * ‖andersonResidual G (u n)‖ := by
  obtain ⟨δ₀, hδ₀, hMain⟩ := exists_ball_andersonOne_rLinear_contraction hFix hr_pos
    hc_nonneg hc_lt_one hcₙ_nonneg hcHat_gt hcHat_lt_one hDecomp hLipG hDiffS hLipS hLipN
  refine ⟨δ₀, hδ₀, fun u α hu0 hTraj ↦ ?_⟩
  obtain ⟨hu1, hStepTraj⟩ := isSimplexAndersonTrajectory_iff.mp hTraj
  obtain ⟨α2, hα2⟩ := exists_depthOne_contractiveWeight_seq_of_window_minimizer
    (P := fun β ↦ IsProbDist β)
    (fun h _ ↦ isProbDist_comp_equiv_iff (finCongr h))
    (fun _ _ _ _ hP hopt ↦
      (isSimplexAndersonMinimizer_iff.mpr ⟨hP, hopt⟩).isDepthOneContractiveWeight)
    fun k hk ↦ ⟨isSimplexAndersonMinimizer_iff.mp (hStepTraj k hk).1, (hStepTraj k hk).2⟩
  exact hMain u α2 hu0 hu1 hα2

end InnerProductRLinearNeighborhood
