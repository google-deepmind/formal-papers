/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FixedPoint.SimplexMixing
public import PaperLib.Analysis.FixedPoint.Decomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Depth-One Anderson Acceleration Gain Identity and Residual Bounds

Sharp collinear-secant two-point affine interpolation defect bounds, Pythagorean optimization-gain
identities, step-difference bounds under residual nondegeneracy, and damped depth-one Anderson
acceleration one-step and two-step residual estimates on real vector spaces equipped with
inner-product forms and on real inner-product spaces.

## Main declarations

- **Collinear-secant affine defect bounds**:
  `AndersonAcceleration.norm_affine_defect_le_of_norm_fderiv_sub_le`,
  `AndersonAcceleration.norm_affine_defect_le_of_lipschitzOnWith_fderiv`,
  `AndersonAcceleration.norm_affine_defect_le_of_norm_fderiv_sub_le_univ`.
- **Depth-one gain identity and step bounds**:
  `AndersonAcceleration.affineComb_fin_two`,
  `AndersonAcceleration.one_sub_andersonGain_sq_nonneg`,
  `AndersonAcceleration.abs_mul_formNorm_sub_eq_sqrt_one_sub_andersonGain_sq`,
  `AndersonAcceleration.formNorm_affineComb_sub_left_le`,
  `AndersonAcceleration.formNorm_andersonStep_sub_left_le`.
- **Damped depth-one residual bounds**:
  `AndersonAcceleration.depthOneGainBound`,
  `AndersonAcceleration.andersonResidual_andersonStep_fin_two_eq`,
  `AndersonAcceleration.formNorm_andersonResidual_andersonStep_le_half`,
  `AndersonAcceleration.formNorm_andersonResidual_andersonStep_le`,
  `AndersonAcceleration.formNorm_andersonResidual_andersonStep_two_step_le`,
  `AndersonAcceleration.formNorm_andersonResidual_andersonStep_le_of_contractive`,
  `AndersonAcceleration.norm_andersonResidual_andersonStep_le_half_of_lipschitz_fderiv`,
  `AndersonAcceleration.norm_andersonResidual_andersonStep_le_of_lipschitz_fderiv`,
  `AndersonAcceleration.norm_andersonResidual_andersonStep_le_of_contractive`.
- **Non-degenerate benchmarks**:
  `AndersonAcceleration.andersonResidual_affine_contraction_eq_zero`,
  `AndersonAcceleration.andersonGain_euclid_pair_strict_between`,
  `AndersonAcceleration.depthOneGainBound_pos`.

## References

* Sara Pollock, Leo Rebholz, Xuemin Tu, Mengying Xiao, *Analysis of the Picard-Newton iteration
  for the Navier-Stokes equations: global stability and quadratic convergence*, arXiv:2402.12304
  (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace AndersonAcceleration

open scoped NNReal

/-! ### Collinear-Secant Two-Point Affine Interpolation Defect Bounds -/

section CollinearAffineDefect

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sharp collinear-secant two-point affine interpolation defect bound on a convex set
$U \subseteq E$: if $g \colon E \to F$ is differentiable on $U$ with
$\|D g(x) - D g(y)\| \le \hat\kappa \|x - y\|$ on $U$, $\alpha_0 + \alpha_1 = 1$,
and $x_0, x_1, \alpha_0 x_0 + \alpha_1 x_1 \in U$, then
$\|(\alpha_0 g(x_0) + \alpha_1 g(x_1)) - g(\alpha_0 x_0 + \alpha_1 x_1)\| \le
\frac{\hat\kappa}{2} |\alpha_0| |\alpha_1| \|x_0 - x_1\|^2$ without any $(|\alpha_0| + |\alpha_1|)$
factor. -/
theorem norm_affine_defect_le_of_norm_fderiv_sub_le {g : E → F} {U : Set E} (hU : Convex ℝ U)
    (hDiff : ∀ w ∈ U, DifferentiableAt ℝ g w) {κHat : ℝ}
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat * ‖x - y‖)
    {x₀ x₁ : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) (hz : α₀ • x₀ + α₁ • x₁ ∈ U) :
    ‖(α₀ • g x₀ + α₁ • g x₁) - g (α₀ • x₀ + α₁ • x₁)‖ ≤
      (κHat / 2) * |α₀| * |α₁| * ‖x₀ - x₁‖ ^ 2 := by
  set z : E := α₀ • x₀ + α₁ • x₁
  set d : E := x₀ - x₁
  have hx₀z : x₀ - z = α₁ • d := by
    dsimp only [z, d]; rw [show α₀ = 1 - α₁ by linarith]
    simp only [sub_smul, one_smul, smul_sub]; abel
  have hx₁z : x₁ - z = (-α₀) • d := by
    dsimp only [z, d]; rw [show α₁ = 1 - α₀ by linarith]
    simp only [sub_smul, one_smul, neg_smul, smul_sub]; abel
  let p : ℝ → E := fun t ↦ z + t • (x₀ - z)
  let q : ℝ → E := fun t ↦ z + t • (x₁ - z)
  have hp_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ U := fun t ht ↦ by
    rw [show p t = (1 - t) • z + t • x₀ by simp only [p, smul_sub, sub_smul, one_smul]; abel]
    exact hU hz hx₀ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hq_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ U := fun t ht ↦ by
    rw [show q t = (1 - t) • z + t • x₁ by simp only [q, smul_sub, sub_smul, one_smul]; abel]
    exact hU hz hx₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (x₀ - z) t := fun t ↦ by
    simpa [p] using ((hasDerivAt_id t).smul_const (x₀ - z)).const_add z
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (x₁ - z) t := fun t ↦ by
    simpa [q] using ((hasDerivAt_id t).smul_const (x₁ - z)).const_add z
  let u : E := (α₀ * α₁) • d
  let φ : ℝ → F := fun t ↦ α₀ • (g (p t) - g z) + α₁ • (g (q t) - g z)
  let φ' : ℝ → F := fun t ↦ (fderiv ℝ g (p t) - fderiv ℝ g (q t)) u
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have h1 := (((hDiff (p t) (hp_mem t ht)).hasFDerivAt.comp_hasDerivAt t
      (hp_deriv t)).sub_const (g z)).const_smul α₀
    have h2 := (((hDiff (q t) (hq_mem t ht)).hasFDerivAt.comp_hasDerivAt t
      (hq_deriv t)).sub_const (g z)).const_smul α₁
    refine (h1.add h2).congr_deriv ?_
    dsimp only [φ', u]
    rw [sub_apply, hx₀z, hx₁z, ← map_smul, ← map_smul, smul_smul, smul_smul,
      show α₁ * -α₀ = -(α₀ * α₁) by ring, neg_smul, map_neg, sub_eq_add_neg]
  let Bnd : ℝ → ℝ := fun t ↦ (κHat / 2) * |α₀| * |α₁| * ‖d‖ ^ 2 * t ^ 2
  let Bnd' : ℝ → ℝ := fun t ↦ κHat * |α₀| * |α₁| * ‖d‖ ^ 2 * t
  have hBnd : ∀ t : ℝ, HasDerivAt Bnd (Bnd' t) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert ht2.const_mul ((κHat / 2) * |α₀| * |α₁| * ‖d‖ ^ 2) using 1
    dsimp only [Bnd']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ Bnd' t := fun t ht ↦ by
    have hsub : p t - q t = t • d := by
      dsimp only [p, q]
      rw [hx₀z, hx₁z, smul_smul, smul_smul, show t * -α₀ = -(t * α₀) by ring, neg_smul]
      calc
        z + (t * α₁) • d - (z + -((t * α₀) • d))
          = (t * α₀ + t * α₁) • d := by rw [add_smul]; abel
        _ = (t * (α₀ + α₁)) • d := by rw [mul_add]
        _ = t • d := by rw [hα, mul_one]
    have hlip := hLip (p t) (hp_mem t (Set.Ico_subset_Icc_self ht))
      (q t) (hq_mem t (Set.Ico_subset_Icc_self ht))
    have hop := ((fderiv ℝ g (p t) - fderiv ℝ g (q t)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg u))
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hop
    have hu_norm : ‖u‖ = |α₀| * |α₁| * ‖d‖ := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_mul]
    rw [hu_norm] at hop
    exact hop.trans_eq (by dsimp only [Bnd']; ring)
  have h0 : ‖φ 0‖ ≤ Bnd 0 := by simp [φ, p, q, Bnd]
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 hBnd hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = (α₀ • g x₀ + α₁ • g x₁) - g z := by
    have hp1 : p 1 = x₀ := by simp [p]
    have hq1 : q 1 = x₁ := by simp [q]
    have hgz : α₀ • g z + α₁ • g z = g z := by rw [← add_smul, hα, one_smul]
    dsimp only [φ]
    rw [hp1, hq1, smul_sub, smul_sub]
    calc
      α₀ • g x₀ - α₀ • g z + (α₁ • g x₁ - α₁ • g z) =
          (α₀ • g x₀ + α₁ • g x₁) - (α₀ • g z + α₁ • g z) := by abel
      _ = (α₀ • g x₀ + α₁ • g x₁) - g z := by rw [hgz]
  have hBnd1 : Bnd 1 = (κHat / 2) * |α₀| * |α₁| * ‖x₀ - x₁‖ ^ 2 := by
    dsimp only [Bnd, d]; ring
  rwa [hφ1, hBnd1] at h1

/-- `LipschitzOnWith` specialization of the collinear-secant two-point affine interpolation defect
bound on a convex set $U \subseteq E$. -/
theorem norm_affine_defect_le_of_lipschitzOnWith_fderiv {g : E → F} {U : Set E} (hU : Convex ℝ U)
    (hDiff : ∀ w ∈ U, DifferentiableAt ℝ g w) {L : ℝ≥0}
    (hLip : LipschitzOnWith L (fderiv ℝ g) U) {x₀ x₁ : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) (hz : α₀ • x₀ + α₁ • x₁ ∈ U) :
    ‖(α₀ • g x₀ + α₁ • g x₁) - g (α₀ • x₀ + α₁ • x₁)‖ ≤
      ((L : ℝ) / 2) * |α₀| * |α₁| * ‖x₀ - x₁‖ ^ 2 :=
  norm_affine_defect_le_of_norm_fderiv_sub_le hU hDiff
    (fun x hx y hy ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy) hα hx₀ hx₁ hz

/-- Global collinear-secant two-point affine interpolation defect bound for everywhere
differentiable maps $g \colon E \to F$ with $\hat\kappa$-Lipschitz Fréchet derivative. -/
theorem norm_affine_defect_le_of_norm_fderiv_sub_le_univ {g : E → F} (hDiff : Differentiable ℝ g)
    {κHat : ℝ} (hLip : ∀ x y : E, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat * ‖x - y‖)
    (x₀ x₁ : E) {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    ‖(α₀ • g x₀ + α₁ • g x₁) - g (α₀ • x₀ + α₁ • x₁)‖ ≤
      (κHat / 2) * |α₀| * |α₁| * ‖x₀ - x₁‖ ^ 2 :=
  norm_affine_defect_le_of_norm_fderiv_sub_le convex_univ (fun w _ ↦ hDiff w)
    (fun x _ y _ ↦ hLip x y) hα trivial trivial trivial

end CollinearAffineDefect

/-! ### Closed-Form Depth-One Weights, Gain Identity, and Step-Difference Bounds -/

section DepthOneClosedFormAndGain

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-point evaluation formula for `affineComb`:
$\mathrm{affineComb}((v_0, v_1), (\alpha_0, \alpha_1)) = \alpha_0 v_0 + \alpha_1 v_1$. -/
@[simp, grind =]
theorem affineComb_fin_two (v₀ v₁ : E) (α₀ α₁ : ℝ) :
    affineComb ![v₀, v₁] ![α₀, α₁] = α₀ • v₀ + α₁ • v₁ := by
  rw [affineComb_def, Fin.sum_univ_two]
  rfl

/-- For any Anderson minimizer $\alpha$, the optimization gain
$\theta = \mathrm{andersonGain}(B, w, \alpha)$ satisfies $0 \le 1 - \theta^2$. -/
theorem one_sub_andersonGain_sq_nonneg {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsAndersonMinimizer B w α) :
    0 ≤ 1 - andersonGain B w α ^ 2 := by
  have h0 : 0 ≤ andersonGain B w α := andersonGain_nonneg B w α
  have h1 : andersonGain B w α ≤ 1 := hα.andersonGain_le_one
  nlinarith

/-- Exact depth-one Pythagorean gain identity: for any inner-product form $B$ and Anderson
minimizer $(\alpha_0, \alpha_1)$ on $(w_k, w_{\mathrm{prev}})$ with gain
$\theta_k = \mathrm{andersonGain}(B, (w_k, w_{\mathrm{prev}}), (\alpha_0, \alpha_1))$,
$|\alpha_1| \|w_k - w_{\mathrm{prev}}\|_B = \sqrt{1 - \theta_k^2} \|w_k\|_B$ unconditionally
(including when $w_k = 0$ or $w_k = w_{\mathrm{prev}}$). -/
theorem abs_mul_formNorm_sub_eq_sqrt_one_sub_andersonGain_sq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {w_k w_prev : E} {α₀ α₁ : ℝ}
    (hα : IsAndersonMinimizer B ![w_k, w_prev] ![α₀, α₁]) :
    |α₁| * formNorm B (w_k - w_prev) =
      Real.sqrt (1 - andersonGain B ![w_k, w_prev] ![α₀, α₁] ^ 2) * formNorm B w_k := by
  set θ_k := andersonGain B ![w_k, w_prev] ![α₀, α₁]
  have hpyth := hα.formNorm_add_sq_add_mul_sq_eq hB
  have hgain : formNorm B (α₀ • w_k + α₁ • w_prev) = θ_k * formNorm B w_k := by
    simpa only [affineComb_fin_two, Matrix.cons_val_zero] using
      hα.formNorm_affineComb_eq_andersonGain_mul
  have h1mθ : 0 ≤ 1 - θ_k ^ 2 := one_sub_andersonGain_sq_nonneg hα
  have hsq_eq : (|α₁| * formNorm B (w_k - w_prev)) ^ 2 =
      (Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k) ^ 2 := by
    rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt h1mθ]
    rw [hgain] at hpyth
    linarith
  have hlhs : 0 ≤ |α₁| * formNorm B (w_k - w_prev) :=
    mul_nonneg (abs_nonneg _) (formNorm_nonneg B _)
  have hrhs : 0 ≤ Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k :=
    mul_nonneg (Real.sqrt_nonneg _) (formNorm_nonneg B _)
  nlinarith [sq_nonneg (|α₁| * formNorm B (w_k - w_prev) -
    Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k)]

/-- Distance from the two-point affine combination $\alpha_0 x_k + \alpha_1 x_{\mathrm{prev}}$ to
$x_k$ in `formNorm`: whenever $\alpha_0 + \alpha_1 = 1$,
$\|(\alpha_0 x_k + \alpha_1 x_{\mathrm{prev}}) - x_k\|_B =
|\alpha_1| \|x_k - x_{\mathrm{prev}}\|_B$. -/
theorem formNorm_affineComb_sub_left (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x_k x_prev : E) {α₀ α₁ : ℝ}
    (hα : α₀ + α₁ = 1) :
    formNorm B (affineComb ![x_k, x_prev] ![α₀, α₁] - x_k) =
      |α₁| * formNorm B (x_k - x_prev) := by
  have hsub : affineComb ![x_k, x_prev] ![α₀, α₁] - x_k = -(α₁ • (x_k - x_prev)) := by
    rw [affineComb_fin_two, show α₀ = 1 - α₁ by linarith, sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, formNorm_neg, formNorm_smul]

/-- Distance from the two-point affine combination $\alpha_0 x_k + \alpha_1 x_{\mathrm{prev}}$ to
$x_{\mathrm{prev}}$ in `formNorm`: whenever $\alpha_0 + \alpha_1 = 1$,
$\|(\alpha_0 x_k + \alpha_1 x_{\mathrm{prev}}) - x_{\mathrm{prev}}\|_B =
|\alpha_0| \|x_k - x_{\mathrm{prev}}\|_B$. -/
theorem formNorm_affineComb_sub_right (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x_k x_prev : E) {α₀ α₁ : ℝ}
    (hα : α₀ + α₁ = 1) :
    formNorm B (affineComb ![x_k, x_prev] ![α₀, α₁] - x_prev) =
      |α₀| * formNorm B (x_k - x_prev) := by
  have hsub : affineComb ![x_k, x_prev] ![α₀, α₁] - x_prev = α₀ • (x_k - x_prev) := by
    rw [affineComb_fin_two, show α₁ = 1 - α₀ by linarith, sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, formNorm_smul]

/-- Triangle-inequality bound relating $|\alpha_0| \|x_k - x_{\mathrm{prev}}\|_B$ to the anchored
extrapolation distance $\|(\alpha_0 x_k + \alpha_1 x_{\mathrm{prev}}) - x_k\|_B +
\|x_k - x_{\mathrm{prev}}\|_B$ whenever $\alpha_0 + \alpha_1 = 1$. -/
theorem abs_mul_formNorm_sub_right_le_add {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    (x_k x_prev : E) {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    |α₀| * formNorm B (x_k - x_prev) ≤
      formNorm B (affineComb ![x_k, x_prev] ![α₀, α₁] - x_k) + formNorm B (x_k - x_prev) := by
  rw [← formNorm_affineComb_sub_right B x_k x_prev hα]
  exact formNorm_sub_le hB (affineComb ![x_k, x_prev] ![α₀, α₁]) x_k x_prev

/-- Under residual-difference nondegeneracy
$\sigma \|x_k - x_{\mathrm{prev}}\|_B \le \|w_k - w_{\mathrm{prev}}\|_B$ ($\sigma > 0$), a
depth-one Anderson minimizer $(\alpha_0, \alpha_1)$ satisfies
$\|(\alpha_0 x_k + \alpha_1 x_{\mathrm{prev}}) - x_k\|_B \le
\sigma^{-1} \sqrt{1 - \theta_k^2} \|w_k\|_B$. -/
theorem formNorm_affineComb_sub_left_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {x_k x_prev w_k w_prev : E} {α₀ α₁ σ : ℝ} (hσ_pos : 0 < σ)
    (hσ : σ * formNorm B (x_k - x_prev) ≤ formNorm B (w_k - w_prev))
    (hα : IsAndersonMinimizer B ![w_k, w_prev] ![α₀, α₁]) :
    formNorm B (affineComb ![x_k, x_prev] ![α₀, α₁] - x_k) ≤
      σ⁻¹ * Real.sqrt (1 - andersonGain B ![w_k, w_prev] ![α₀, α₁] ^ 2) * formNorm B w_k := by
  rw [formNorm_affineComb_sub_left B x_k x_prev hα.add_eq_one_of_fin_two, mul_assoc,
    le_inv_mul_iff₀ hσ_pos]
  calc
    σ * (|α₁| * formNorm B (x_k - x_prev)) = |α₁| * (σ * formNorm B (x_k - x_prev)) := by ring
    _ ≤ |α₁| * formNorm B (w_k - w_prev) := mul_le_mul_of_nonneg_left hσ (abs_nonneg _)
    _ = Real.sqrt (1 - andersonGain B ![w_k, w_prev] ![α₀, α₁] ^ 2) * formNorm B w_k :=
        abs_mul_formNorm_sub_eq_sqrt_one_sub_andersonGain_sq hB hα

/-- Step-length bound for the damped depth-one Anderson update
$x_{\mathrm{next}} = \mathrm{andersonStep}(g, (x_k, x_{\mathrm{prev}}), (\alpha_0, \alpha_1),
\beta_k)$ with $\beta_k \ge 0$ and residual nondegeneracy $\sigma > 0$:
$\|x_{\mathrm{next}} - x_k\|_B \le
(\sigma^{-1} \sqrt{1 - \theta_k^2} + \beta_k \theta_k) \|w_k\|_B$. -/
theorem formNorm_andersonStep_sub_left_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {g : E → E} {x_k x_prev : E} {α₀ α₁ β_k σ : ℝ} (hβ_k : 0 ≤ β_k) (hσ_pos : 0 < σ)
    (hσ : σ * formNorm B (x_k - x_prev) ≤
      formNorm B (andersonResidual g x_k - andersonResidual g x_prev))
    (hα : IsAndersonMinimizer B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    formNorm B (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k - x_k) ≤
      (σ⁻¹ * Real.sqrt
        (1 - andersonGain B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁] ^ 2) +
          β_k * andersonGain B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) *
        formNorm B (andersonResidual g x_k) := by
  set w_k := andersonResidual g x_k
  set w_prev := andersonResidual g x_prev
  set θ_k := andersonGain B ![w_k, w_prev] ![α₀, α₁]
  have hw_fun : (fun j : Fin 2 ↦ andersonResidual g (![x_k, x_prev] j)) = ![w_k, w_prev] := by
    ext j; fin_cases j <;> rfl
  have hstep : andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k - x_k =
      (affineComb ![x_k, x_prev] ![α₀, α₁] - x_k) +
        β_k • affineComb ![w_k, w_prev] ![α₀, α₁] := by
    rw [andersonStep_eq_add_smul_residual, hw_fun]
    abel
  have h1 := formNorm_affineComb_sub_left_le hB hσ_pos hσ hα
  have h2 : formNorm B (β_k • affineComb ![w_k, w_prev] ![α₀, α₁]) =
      β_k * (θ_k * formNorm B w_k) := by
    rw [formNorm_smul, abs_of_nonneg hβ_k]
    exact congrArg (β_k * ·) hα.formNorm_affineComb_eq_andersonGain_mul
  calc
    formNorm B (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k - x_k)
      ≤ formNorm B (affineComb ![x_k, x_prev] ![α₀, α₁] - x_k) +
          formNorm B (β_k • affineComb ![w_k, w_prev] ![α₀, α₁]) := by
            rw [hstep]; exact formNorm_add_le hB _ _
    _ ≤ σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k + β_k * (θ_k * formNorm B w_k) := by
          rw [h2]; exact add_le_add_left h1 _
    _ = (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) * formNorm B w_k := by ring

end DepthOneClosedFormAndGain

/-! ### Damped Depth-One Anderson Residual Bound on Inner-Product Forms -/

section DepthOneResidualBound

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Scalar upper-bound functional for the damped depth-one Anderson residual norm:
$\|w_k\| \bigl(\theta_k ((1 - \beta_k) + \kappa_g \beta_k) + \hat\kappa_g \sigma^{-1}
\sqrt{1 - \theta_k^2} \bigl(\|w_k\| (\sigma^{-1} \sqrt{1 - \theta_k^2} + \beta_k \theta_k) +
\|w_{\mathrm{prev}}\| (\sigma^{-1} \sqrt{1 - \theta_{\mathrm{prev}}^2} +
\beta_{\mathrm{prev}} \theta_{\mathrm{prev}})\bigr)\bigr)$. -/
def depthOneGainBound (θ_k θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm : ℝ) : ℝ :=
  w_k_norm * (θ_k * ((1 - β_k) + κ_g * β_k) +
    κHat_g * σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) *
      (w_k_norm * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
        w_prev_norm * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev)))

/-- Definitional formula unfolding `depthOneGainBound`. -/
theorem depthOneGainBound_def (θ_k θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm : ℝ) :
    depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm =
      w_k_norm * (θ_k * ((1 - β_k) + κ_g * β_k) +
        κHat_g * σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) *
          (w_k_norm * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
            w_prev_norm * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev))) := by rfl

/-- `depthOneGainBound` vanishes when the current residual norm is zero. -/
@[simp, grind =]
theorem depthOneGainBound_zero_curr (θ_k θ_prev β_k β_prev κ_g κHat_g σ w_prev_norm : ℝ) :
    depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat_g σ 0 w_prev_norm = 0 := by
  simp [depthOneGainBound_def]

/-- `depthOneGainBound` vanishes when both the current gain and derivative-Lipschitz constant
are zero. -/
@[simp, grind =]
theorem depthOneGainBound_zero_gain_zero_lip (θ_prev β_k β_prev κ_g σ w_k_norm w_prev_norm : ℝ) :
    depthOneGainBound 0 θ_prev β_k β_prev κ_g 0 σ w_k_norm w_prev_norm = 0 := by
  simp [depthOneGainBound_def]

/-- When the current gain is `1`, `depthOneGainBound` reduces to the linear damping factor. -/
@[simp, grind =]
theorem depthOneGainBound_one_gain (θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm : ℝ) :
    depthOneGainBound 1 θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm =
      w_k_norm * ((1 - β_k) + κ_g * β_k) := by
  simp [depthOneGainBound_def]

/-- Nonnegativity of `depthOneGainBound` for nonnegative norms, gains, damping parameters
$\beta_k \in [0, 1]$, Lipschitz constants, and nondegeneracy parameter $\sigma \ge 0$. -/
theorem depthOneGainBound_nonneg {θ_k θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm : ℝ}
    (hθ_k : 0 ≤ θ_k) (hθ_prev : 0 ≤ θ_prev) (hβ_k : 0 ≤ β_k) (hβ_k_le : β_k ≤ 1)
    (hβ_prev : 0 ≤ β_prev) (hκ : 0 ≤ κ_g) (hκHat : 0 ≤ κHat_g) (hσ : 0 ≤ σ)
    (hw_k : 0 ≤ w_k_norm) (hw_prev : 0 ≤ w_prev_norm) :
    0 ≤ depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm := by
  rw [depthOneGainBound_def]
  have h1mβ : 0 ≤ 1 - β_k := sub_nonneg.mpr hβ_k_le
  positivity

private theorem depthOneGainBound_mono_kappaHat_of_prev_nonneg
    {θ_k θ_prev β_k β_prev κ_g κHat₁ κHat₂ σ w_k_norm w_prev_norm : ℝ}
    (hθ_k : 0 ≤ θ_k) (hβ_k : 0 ≤ β_k) (hσ : 0 ≤ σ) (hw_k : 0 ≤ w_k_norm)
    (hprev_nonneg : 0 ≤ w_prev_norm * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev))
    (hκHat : κHat₁ ≤ κHat₂) :
    depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat₁ σ w_k_norm w_prev_norm ≤
      depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat₂ σ w_k_norm w_prev_norm := by
  rw [depthOneGainBound_def, depthOneGainBound_def]
  have hcurr : 0 ≤ w_k_norm * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) := by positivity
  have hsum : 0 ≤ w_k_norm * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
      w_prev_norm * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) :=
    add_nonneg hcurr hprev_nonneg
  have hfac : 0 ≤ σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) *
      (w_k_norm * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
        w_prev_norm * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev)) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hσ) (Real.sqrt_nonneg _)) hsum
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hκHat hfac) _) hw_k

/-- Monotonicity of `depthOneGainBound` in the derivative-Lipschitz constant $\hat\kappa_g$. -/
theorem depthOneGainBound_mono_kappaHat
    {θ_k θ_prev β_k β_prev κ_g κHat₁ κHat₂ σ w_k_norm w_prev_norm : ℝ}
    (hθ_k : 0 ≤ θ_k) (hθ_prev : 0 ≤ θ_prev) (hβ_k : 0 ≤ β_k) (hβ_prev : 0 ≤ β_prev)
    (hσ : 0 ≤ σ) (hw_k : 0 ≤ w_k_norm) (hw_prev : 0 ≤ w_prev_norm) (hκHat : κHat₁ ≤ κHat₂) :
    depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat₁ σ w_k_norm w_prev_norm ≤
      depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat₂ σ w_k_norm w_prev_norm :=
  depthOneGainBound_mono_kappaHat_of_prev_nonneg hθ_k hβ_k hσ hw_k (by positivity) hκHat

/-- Exact three-term residual decomposition for a damped depth-one Anderson step: setting
$\bar x_k = \alpha_0 x_k + \alpha_1 x_{\mathrm{prev}}$ and
$\bar w_k = \alpha_0 w_k + \alpha_1 w_{\mathrm{prev}}$,
$w(x_{\mathrm{next}}) = (g(x_{\mathrm{next}}) - g(\bar x_k)) -
((\alpha_0 g(x_k) + \alpha_1 g(x_{\mathrm{prev}})) - g(\bar x_k)) + (1 - \beta_k) \bar w_k$. -/
theorem andersonResidual_andersonStep_fin_two_eq (g : E → E) (x_k x_prev : E)
    (α₀ α₁ β_k : ℝ) :
    andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k) =
      (g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k) -
          g (affineComb ![x_k, x_prev] ![α₀, α₁])) -
        ((α₀ • g x_k + α₁ • g x_prev) - g (affineComb ![x_k, x_prev] ![α₀, α₁])) +
      (1 - β_k) • affineComb ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁] := by
  set x_next := andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k
  have hw_fun : (fun j : Fin 2 ↦ andersonResidual g (![x_k, x_prev] j)) =
      ![andersonResidual g x_k, andersonResidual g x_prev] := by
    ext j; fin_cases j <;> rfl
  have hx_next : x_next = affineComb ![x_k, x_prev] ![α₀, α₁] +
      β_k • affineComb ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁] := by
    dsimp only [x_next]; rw [andersonStep_eq_add_smul_residual, hw_fun]
  have hsum_g : α₀ • g x_k + α₁ • g x_prev = affineComb ![x_k, x_prev] ![α₀, α₁] +
      affineComb ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁] := by
    rw [affineComb_fin_two, affineComb_fin_two, andersonResidual_apply, andersonResidual_apply,
      smul_sub, smul_sub]
    abel
  rw [andersonResidual_apply, hx_next, hsum_g, sub_smul, one_smul]
  abel

/-- Sharp damped depth-one Anderson residual bound with factor $\hat\kappa_g / 2$ on an
inner-product form $B$. -/
theorem formNorm_andersonResidual_andersonStep_le_half {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {g : E → E} {x_k x_prev : E}
    {α₀ α₁ θ_prev β_k β_prev κ_g κHat_g σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hκHat : 0 ≤ κHat_g) (hσ_pos : 0 < σ)
    (hLip : formNorm B (g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k) -
        g (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      κ_g * formNorm B (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k -
        affineComb ![x_k, x_prev] ![α₀, α₁]))
    (hDefect : formNorm B ((α₀ • g x_k + α₁ • g x_prev) -
        g (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      (κHat_g / 2) * |α₀| * |α₁| * formNorm B (x_k - x_prev) ^ 2)
    (hσ : σ * formNorm B (x_k - x_prev) ≤
      formNorm B (andersonResidual g x_k - andersonResidual g x_prev))
    (hPrev : formNorm B (x_k - x_prev) ≤
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) *
        formNorm B (andersonResidual g x_prev))
    (hα : IsAndersonMinimizer B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    formNorm B (andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound
        (andersonGain B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁])
        θ_prev β_k β_prev κ_g (κHat_g / 2) σ
        (formNorm B (andersonResidual g x_k)) (formNorm B (andersonResidual g x_prev)) := by
  set w_k := andersonResidual g x_k
  set w_prev := andersonResidual g x_prev
  set θ_k := andersonGain B ![w_k, w_prev] ![α₀, α₁]
  set xBar := affineComb ![x_k, x_prev] ![α₀, α₁]
  set wBar := affineComb ![w_k, w_prev] ![α₀, α₁]
  set x_next := andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k
  have hα_sum : α₀ + α₁ = 1 := hα.add_eq_one_of_fin_two
  have hθ_k_nonneg : 0 ≤ θ_k := andersonGain_nonneg B _ _
  have hwBar_norm : formNorm B wBar = θ_k * formNorm B w_k :=
    hα.formNorm_affineComb_eq_andersonGain_mul
  have hx_sub_xBar : x_next - xBar = β_k • wBar := by
    have hw_fun : (fun j : Fin 2 ↦ andersonResidual g (![x_k, x_prev] j)) = ![w_k, w_prev] := by
      ext j; fin_cases j <;> rfl
    dsimp only [x_next, xBar, wBar]
    rw [andersonStep_eq_add_smul_residual, hw_fun, add_sub_cancel_left]
  have hterm1 : formNorm B (g x_next - g xBar) ≤ κ_g * β_k * θ_k * formNorm B w_k := by
    calc
      formNorm B (g x_next - g xBar) ≤ κ_g * formNorm B (x_next - xBar) := hLip
      _ = κ_g * (β_k * (θ_k * formNorm B w_k)) := by
            rw [hx_sub_xBar, formNorm_smul, abs_of_nonneg hβ_k_pos.le, hwBar_norm]
      _ = κ_g * β_k * θ_k * formNorm B w_k := by ring
  have hterm3 : formNorm B ((1 - β_k) • wBar) = (1 - β_k) * θ_k * formNorm B w_k := by
    rw [formNorm_smul, abs_of_nonneg (sub_nonneg.mpr hβ_k_le), hwBar_norm, mul_assoc]
  have hα₁_step : |α₁| * formNorm B (x_k - x_prev) ≤
      σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k := by
    rw [← formNorm_affineComb_sub_left B x_k x_prev hα_sum]
    exact formNorm_affineComb_sub_left_le hB hσ_pos hσ hα
  have hα₀_step : |α₀| * formNorm B (x_k - x_prev) ≤
      formNorm B w_k * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
        formNorm B w_prev * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) := by
    have h1 := abs_mul_formNorm_sub_right_le_add hB x_k x_prev hα_sum
    have h2 := formNorm_affineComb_sub_left_le hB hσ_pos hσ hα
    have hextra : 0 ≤ β_k * θ_k * formNorm B w_k :=
      mul_nonneg (mul_nonneg hβ_k_pos.le hθ_k_nonneg) (formNorm_nonneg B w_k)
    linarith
  have hterm2 : formNorm B ((α₀ • g x_k + α₁ • g x_prev) - g xBar) ≤
      (κHat_g / 2) * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k) *
        (formNorm B w_k * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
          formNorm B w_prev * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev)) := by
    have hrew : (κHat_g / 2) * |α₀| * |α₁| * formNorm B (x_k - x_prev) ^ 2 =
        (κHat_g / 2) * ((|α₁| * formNorm B (x_k - x_prev)) *
          (|α₀| * formNorm B (x_k - x_prev))) := by ring
    refine hDefect.trans ?_
    rw [hrew, mul_assoc (κHat_g / 2) (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hκHat zero_le_two)
    exact mul_le_mul hα₁_step hα₀_step
      (mul_nonneg (abs_nonneg _) (formNorm_nonneg B _))
      ((mul_nonneg (abs_nonneg _) (formNorm_nonneg B _)).trans hα₁_step)
  rw [andersonResidual_andersonStep_fin_two_eq g x_k x_prev α₀ α₁ β_k, depthOneGainBound_def]
  have htri₁ := formNorm_add_le hB
    ((g x_next - g xBar) - ((α₀ • g x_k + α₁ • g x_prev) - g xBar)) ((1 - β_k) • wBar)
  have htri₂ : formNorm B ((g x_next - g xBar) - ((α₀ • g x_k + α₁ • g x_prev) - g xBar)) ≤
      formNorm B (g x_next - g xBar) + formNorm B ((α₀ • g x_k + α₁ • g x_prev) - g xBar) := by
    simpa only [sub_eq_add_neg, formNorm_neg] using
      formNorm_add_le hB (g x_next - g xBar) (-((α₀ • g x_k + α₁ • g x_prev) - g xBar))
  calc
    formNorm B (((g x_next - g xBar) - ((α₀ • g x_k + α₁ • g x_prev) - g xBar)) +
        (1 - β_k) • wBar)
      ≤ formNorm B (g x_next - g xBar) +
          formNorm B ((α₀ • g x_k + α₁ • g x_prev) - g xBar) +
          formNorm B ((1 - β_k) • wBar) := htri₁.trans (add_le_add_left htri₂ _)
    _ ≤ κ_g * β_k * θ_k * formNorm B w_k +
          (κHat_g / 2) * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) * formNorm B w_k) *
            (formNorm B w_k * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
              formNorm B w_prev * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev)) +
          (1 - β_k) * θ_k * formNorm B w_k := by
            rw [hterm3]; exact add_le_add_left (add_le_add hterm1 hterm2) _
    _ = formNorm B w_k * (θ_k * ((1 - β_k) + κ_g * β_k) +
          (κHat_g / 2) * σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) *
            (formNorm B w_k * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
              formNorm B w_prev * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev))) := by ring

/-- Damped depth-one Anderson residual bound (`depthOneGainBound` form) on an inner-product
form $B$. -/
theorem formNorm_andersonResidual_andersonStep_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {g : E → E} {x_k x_prev : E}
    {α₀ α₁ θ_prev β_k β_prev κ_g κHat_g σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hκHat : 0 ≤ κHat_g) (hσ_pos : 0 < σ)
    (hLip : formNorm B (g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k) -
        g (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      κ_g * formNorm B (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k -
        affineComb ![x_k, x_prev] ![α₀, α₁]))
    (hDefect : formNorm B ((α₀ • g x_k + α₁ • g x_prev) -
        g (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      (κHat_g / 2) * |α₀| * |α₁| * formNorm B (x_k - x_prev) ^ 2)
    (hσ : σ * formNorm B (x_k - x_prev) ≤
      formNorm B (andersonResidual g x_k - andersonResidual g x_prev))
    (hPrev : formNorm B (x_k - x_prev) ≤
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) *
        formNorm B (andersonResidual g x_prev))
    (hα : IsAndersonMinimizer B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    formNorm B (andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound
        (andersonGain B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁])
        θ_prev β_k β_prev κ_g κHat_g σ
        (formNorm B (andersonResidual g x_k)) (formNorm B (andersonResidual g x_prev)) := by
  have hprev_nonneg : 0 ≤ formNorm B (andersonResidual g x_prev) *
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) := by
    rw [mul_comm]
    exact (formNorm_nonneg B (x_k - x_prev)).trans hPrev
  exact (formNorm_andersonResidual_andersonStep_le_half hB hβ_k_pos hβ_k_le hκHat hσ_pos
    hLip hDefect hσ hPrev hα).trans
    (depthOneGainBound_mono_kappaHat_of_prev_nonneg (andersonGain_nonneg B _ _)
      hβ_k_pos.le hσ_pos.le (formNorm_nonneg B _) hprev_nonneg (by linarith))

/-- Two-step damped depth-one Anderson residual bound: when $x_k$ is itself generated from
$(x_{\mathrm{prev}}, x_{\mathrm{prev2}})$ by a damped depth-one Anderson step with minimizer
$(\gamma_0, \gamma_1)$ and damping $\beta_{\mathrm{prev}} \ge 0$, the previous-step bound holds
automatically with $\theta_{\mathrm{prev}} = \mathrm{andersonGain}(B, (w_{\mathrm{prev}},
w_{\mathrm{prev2}}), (\gamma_0, \gamma_1)) \in [0, 1]$. -/
theorem formNorm_andersonResidual_andersonStep_two_step_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {g : E → E} {x_k x_prev x_prev2 : E}
    {α₀ α₁ γ₀ γ₁ β_k β_prev κ_g κHat_g σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hβ_prev : 0 ≤ β_prev)
    (hκHat : 0 ≤ κHat_g) (hσ_pos : 0 < σ)
    (hx_k : x_k = andersonStep g ![x_prev, x_prev2] ![γ₀, γ₁] β_prev)
    (hLip : formNorm B (g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k) -
        g (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      κ_g * formNorm B (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k -
        affineComb ![x_k, x_prev] ![α₀, α₁]))
    (hDefect : formNorm B ((α₀ • g x_k + α₁ • g x_prev) -
        g (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      (κHat_g / 2) * |α₀| * |α₁| * formNorm B (x_k - x_prev) ^ 2)
    (hσ : σ * formNorm B (x_k - x_prev) ≤
      formNorm B (andersonResidual g x_k - andersonResidual g x_prev))
    (hσ_prev : σ * formNorm B (x_prev - x_prev2) ≤
      formNorm B (andersonResidual g x_prev - andersonResidual g x_prev2))
    (hγ : IsAndersonMinimizer B
      ![andersonResidual g x_prev, andersonResidual g x_prev2] ![γ₀, γ₁])
    (hα : IsAndersonMinimizer B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    formNorm B (andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound
        (andersonGain B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁])
        (andersonGain B ![andersonResidual g x_prev, andersonResidual g x_prev2] ![γ₀, γ₁])
        β_k β_prev κ_g κHat_g σ
        (formNorm B (andersonResidual g x_k)) (formNorm B (andersonResidual g x_prev)) := by
  have hPrev : formNorm B (x_k - x_prev) ≤
      (σ⁻¹ * Real.sqrt (1 - andersonGain B
          ![andersonResidual g x_prev, andersonResidual g x_prev2] ![γ₀, γ₁] ^ 2) +
        β_prev * andersonGain B
          ![andersonResidual g x_prev, andersonResidual g x_prev2] ![γ₀, γ₁]) *
        formNorm B (andersonResidual g x_prev) := by
    rw [hx_k]
    exact formNorm_andersonStep_sub_left_le hB hβ_prev hσ_pos hσ_prev hγ
  exact formNorm_andersonResidual_andersonStep_le hB hβ_k_pos hβ_k_le hκHat hσ_pos
    hLip hDefect hσ hPrev hα

/-- Contractive specialization on an inner-product form $B$: when $\kappa_g < 1$ and $g$ is
$\kappa_g$-Lipschitz in `formNorm B`, residual nondegeneracy holds automatically with
$\sigma = 1 - \kappa_g > 0$. -/
theorem formNorm_andersonResidual_andersonStep_le_of_contractive {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {g : E → E} {x_k x_prev : E}
    {α₀ α₁ θ_prev β_k β_prev κ_g κHat_g : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hκ_lt : κ_g < 1) (hκHat : 0 ≤ κHat_g)
    (hLip : ∀ x y : E, formNorm B (g x - g y) ≤ κ_g * formNorm B (x - y))
    (hDefect : formNorm B ((α₀ • g x_k + α₁ • g x_prev) -
        g (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      (κHat_g / 2) * |α₀| * |α₁| * formNorm B (x_k - x_prev) ^ 2)
    (hPrev : formNorm B (x_k - x_prev) ≤
      ((1 - κ_g)⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) *
        formNorm B (andersonResidual g x_prev))
    (hα : IsAndersonMinimizer B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    formNorm B (andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound
        (andersonGain B ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁])
        θ_prev β_k β_prev κ_g κHat_g (1 - κ_g)
        (formNorm B (andersonResidual g x_k)) (formNorm B (andersonResidual g x_prev)) :=
  formNorm_andersonResidual_andersonStep_le hB hβ_k_pos hβ_k_le hκHat (sub_pos.mpr hκ_lt)
    (hLip _ _) hDefect
    (one_sub_mul_formNorm_sub_le_andersonResidual_sub hB (hLip x_k x_prev)) hPrev hα

end DepthOneResidualBound

/-! ### Real Inner-Product Space Specializations and Concrete Benchmarks -/

section HilbertDepthOneResidualBound

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Sharp $\hat\kappa_g / 2$ damped depth-one Anderson residual bound on a real inner-product space
$X$ for a $\kappa_g$-Lipschitz differentiable operator $g \colon X \to X$ with
$\hat\kappa_g$-Lipschitz Fréchet derivative. -/
theorem norm_andersonResidual_andersonStep_le_half_of_lipschitz_fderiv {g : X → X}
    (hDiff : Differentiable ℝ g) {x_k x_prev : X} {α₀ α₁ θ_prev β_k β_prev κ_g κHat_g σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hκHat : 0 ≤ κHat_g) (hσ_pos : 0 < σ)
    (hLipG : ∀ x y : X, ‖g x - g y‖ ≤ κ_g * ‖x - y‖)
    (hLipDG : ∀ x y : X, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat_g * ‖x - y‖)
    (hσ : σ * ‖x_k - x_prev‖ ≤ ‖andersonResidual g x_k - andersonResidual g x_prev‖)
    (hPrev : ‖x_k - x_prev‖ ≤
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) * ‖andersonResidual g x_prev‖)
    (hα : IsAndersonMinimizer (innerₗ X)
      ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    ‖andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k)‖ ≤
      depthOneGainBound
        (andersonGain (innerₗ X) ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁])
        θ_prev β_k β_prev κ_g (κHat_g / 2) σ
        ‖andersonResidual g x_k‖ ‖andersonResidual g x_prev‖ := by
  have hB := isInnerProductForm_innerₗ X
  have hdef : ‖(α₀ • g x_k + α₁ • g x_prev) - g (affineComb ![x_k, x_prev] ![α₀, α₁])‖ ≤
      (κHat_g / 2) * |α₀| * |α₁| * ‖x_k - x_prev‖ ^ 2 := by
    rw [affineComb_fin_two]
    exact norm_affine_defect_le_of_norm_fderiv_sub_le_univ hDiff hLipDG x_k x_prev
      hα.add_eq_one_of_fin_two
  simpa only [formNorm_innerₗ] using
    formNorm_andersonResidual_andersonStep_le_half hB hβ_k_pos hβ_k_le hκHat hσ_pos
      (by simpa only [formNorm_innerₗ] using hLipG _ _)
      (by simpa only [formNorm_innerₗ] using hdef)
      (by simpa only [formNorm_innerₗ] using hσ)
      (by simpa only [formNorm_innerₗ] using hPrev) hα

/-- Damped depth-one Anderson residual bound on a real inner-product space $X$ for a
$\kappa_g$-Lipschitz differentiable operator $g \colon X \to X$ with $\hat\kappa_g$-Lipschitz
Fréchet derivative. -/
theorem norm_andersonResidual_andersonStep_le_of_lipschitz_fderiv {g : X → X}
    (hDiff : Differentiable ℝ g) {x_k x_prev : X} {α₀ α₁ θ_prev β_k β_prev κ_g κHat_g σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hκHat : 0 ≤ κHat_g) (hσ_pos : 0 < σ)
    (hLipG : ∀ x y : X, ‖g x - g y‖ ≤ κ_g * ‖x - y‖)
    (hLipDG : ∀ x y : X, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat_g * ‖x - y‖)
    (hσ : σ * ‖x_k - x_prev‖ ≤ ‖andersonResidual g x_k - andersonResidual g x_prev‖)
    (hPrev : ‖x_k - x_prev‖ ≤
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) * ‖andersonResidual g x_prev‖)
    (hα : IsAndersonMinimizer (innerₗ X)
      ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    ‖andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k)‖ ≤
      depthOneGainBound
        (andersonGain (innerₗ X) ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁])
        θ_prev β_k β_prev κ_g κHat_g σ
        ‖andersonResidual g x_k‖ ‖andersonResidual g x_prev‖ := by
  have hprev_nonneg : 0 ≤ ‖andersonResidual g x_prev‖ *
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) := by
    rw [mul_comm]; exact (norm_nonneg (x_k - x_prev)).trans hPrev
  exact (norm_andersonResidual_andersonStep_le_half_of_lipschitz_fderiv hDiff hβ_k_pos hβ_k_le
    hκHat hσ_pos hLipG hLipDG hσ hPrev hα).trans
    (depthOneGainBound_mono_kappaHat_of_prev_nonneg (andersonGain_nonneg _ _ _)
      hβ_k_pos.le hσ_pos.le (norm_nonneg _) hprev_nonneg (by linarith))

/-- Contractive specialization on a real inner-product space $X$: when $\kappa_g < 1$,
$\sigma = 1 - \kappa_g > 0$ holds automatically without any separate residual-difference lower
bound hypothesis. -/
theorem norm_andersonResidual_andersonStep_le_of_contractive {g : X → X}
    (hDiff : Differentiable ℝ g) {x_k x_prev : X} {α₀ α₁ θ_prev β_k β_prev κ_g κHat_g : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hκ_lt : κ_g < 1) (hκHat : 0 ≤ κHat_g)
    (hLipG : ∀ x y : X, ‖g x - g y‖ ≤ κ_g * ‖x - y‖)
    (hLipDG : ∀ x y : X, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ κHat_g * ‖x - y‖)
    (hPrev : ‖x_k - x_prev‖ ≤
      ((1 - κ_g)⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) * ‖andersonResidual g x_prev‖)
    (hα : IsAndersonMinimizer (innerₗ X)
      ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁]) :
    ‖andersonResidual g (andersonStep g ![x_k, x_prev] ![α₀, α₁] β_k)‖ ≤
      depthOneGainBound
        (andersonGain (innerₗ X) ![andersonResidual g x_k, andersonResidual g x_prev] ![α₀, α₁])
        θ_prev β_k β_prev κ_g κHat_g (1 - κ_g)
        ‖andersonResidual g x_k‖ ‖andersonResidual g x_prev‖ := by
  have hB := isInnerProductForm_innerₗ X
  have hσ : (1 - κ_g) * ‖x_k - x_prev‖ ≤ ‖andersonResidual g x_k - andersonResidual g x_prev‖ := by
    simpa only [formNorm_innerₗ] using
      one_sub_mul_formNorm_sub_le_andersonResidual_sub hB
        (x := x_prev) (y := x_k) (by simpa only [formNorm_innerₗ] using hLipG x_k x_prev)
  exact norm_andersonResidual_andersonStep_le_of_lipschitz_fderiv hDiff hβ_k_pos hβ_k_le
    hκHat (sub_pos.mpr hκ_lt) hLipG hLipDG hσ hPrev hα

end HilbertDepthOneResidualBound

section Benchmarks

/-- Non-degenerate benchmark on $\mathbb{R}$: for the affine contraction $g(x) = x / 2 + 1$
($\kappa_g = 1 / 2$, $\hat\kappa_g = 0$, fixed point $x^* = 2$) initialized at $x_0 = 0$ and
$x_1 = g(0) = 1$, `formNorm_andersonResidual_andersonStep_le_of_contractive` certifies zero
residual ($\theta_1 = 0$) at the undamped depth-one step $x_2 = 2$. -/
theorem andersonResidual_affine_contraction_eq_zero :
    let g : ℝ → ℝ := fun x ↦ x / 2 + 1
    let α₁ := andersonOneWeight (LinearMap.mul ℝ ℝ) (andersonResidual g 1) (andersonResidual g 0)
    andersonGain (LinearMap.mul ℝ ℝ)
        ![andersonResidual g 1, andersonResidual g 0] ![1 - α₁, α₁] = 0 ∧
      andersonResidual g (andersonStep g ![1, 0] ![1 - α₁, α₁] 1) = 0 := by
  intro g α₁
  let B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
  have hB : IsInnerProductForm B := isInnerProductForm_mul_real
  have hnorm : ∀ x : ℝ, formNorm B x = |x| := fun x ↦ by
    rw [formNorm_def]
    change Real.sqrt (x * x) = |x|
    exact Real.sqrt_mul_self_eq_abs x
  have hLip : ∀ x y : ℝ, formNorm B (g x - g y) ≤ (1 / 2 : ℝ) * formNorm B (x - y) := fun x y ↦ by
    rw [hnorm, hnorm, show g x - g y = (1 / 2 : ℝ) * (x - y) by dsimp only [g]; ring, abs_mul]
    norm_num
  have hDefect : formNorm B (((1 - α₁) • g 1 + α₁ • g 0) -
      g (affineComb ![1, 0] ![1 - α₁, α₁])) ≤
      ((0 : ℝ) / 2) * |1 - α₁| * |α₁| * formNorm B ((1 : ℝ) - 0) ^ 2 := by
    rw [affineComb_fin_two, hnorm]
    have hlin : ((1 - α₁) • g 1 + α₁ • g 0) - g ((1 - α₁) • (1 : ℝ) + α₁ • (0 : ℝ)) = 0 := by
      dsimp only [g]; simp only [smul_eq_mul]; ring
    rw [hlin, abs_zero]; norm_num
  have hw1 : andersonResidual g 1 = (1 / 2 : ℝ) := by
    rw [andersonResidual_apply]; dsimp only [g]; norm_num
  have hw0 : andersonResidual g 0 = 1 := by
    rw [andersonResidual_apply]; dsimp only [g]; norm_num
  have hα₁ : α₁ = -1 := by
    dsimp only [α₁]
    rw [andersonOneWeight_def, hw1, hw0, hnorm]
    change (1 / 2 : ℝ) * (1 / 2 - 1) / |1 / 2 - 1| ^ 2 = -1
    norm_num
  have hgain : andersonGain B ![andersonResidual g 1, andersonResidual g 0] ![1 - α₁, α₁] = 0 := by
    rw [andersonGain_def, affineComb_fin_two, hw1, hw0, hα₁, hnorm]
    simp only [Matrix.cons_val_zero, smul_eq_mul]
    norm_num
  have hmin :=
    isAndersonMinimizer_andersonOneWeight hB (andersonResidual g 1) (andersonResidual g 0)
  have hprev : formNorm B ((1 : ℝ) - 0) ≤
      ((1 - (1 / 2 : ℝ))⁻¹ * Real.sqrt (1 - (1 : ℝ) ^ 2) + (1 : ℝ) * 1) *
        formNorm B (andersonResidual g 0) := by
    rw [hw0, hnorm, hnorm]; norm_num
  have hbd := formNorm_andersonResidual_andersonStep_le_of_contractive hB
    (β_k := 1) (β_prev := 1) (θ_prev := 1) (κ_g := 1 / 2) (κHat_g := 0)
    zero_lt_one (le_refl (1 : ℝ)) (by norm_num) (le_refl (0 : ℝ)) hLip hDefect hprev hmin
  rw [hgain, depthOneGainBound_zero_gain_zero_lip, hnorm] at hbd
  exact ⟨hgain, abs_nonpos_iff.mp hbd⟩

/-- Two-dimensional non-collinear benchmark on $\mathbb{R}^2$: for $w_k = (1, 1)$ and
$w_{\mathrm{prev}} = (1, -1)$ under the Euclidean coordinate form, the optimal depth-one weight is
$(1 / 2, 1 / 2)$ and the optimization gain satisfies $0 < \theta_k < 1$ strictly. -/
theorem andersonGain_euclid_pair_strict_between :
    let B := euclidCoordForm (Pi.basisFun ℝ (Fin 2))
    let w_k : Fin 2 → ℝ := ![1, 1]
    let w_prev : Fin 2 → ℝ := ![1, -1]
    let α₁ := andersonOneWeight B w_k w_prev
    α₁ = 1 / 2 ∧
      0 < andersonGain B ![w_k, w_prev] ![1 - α₁, α₁] ∧
      andersonGain B ![w_k, w_prev] ![1 - α₁, α₁] < 1 := by
  intro B w_k w_prev α₁
  have hBw : B w_k (w_k - w_prev) = 2 := by
    simp [B, w_k, w_prev, euclidCoordForm_apply, dotProduct, Fin.sum_univ_two]
    norm_num
  have hdiff_sq : formNorm B (w_k - w_prev) ^ 2 = 4 := by
    rw [formNorm_euclidCoordForm_sq]
    simp [w_k, w_prev, Fin.sum_univ_two]
    norm_num
  have hα₁ : α₁ = 1 / 2 := by
    dsimp only [α₁]; rw [andersonOneWeight_def, hBw, hdiff_sq]; norm_num
  have hcomb_eq : affineComb ![w_k, w_prev] ![1 - α₁, α₁] = ![1, 0] := by
    rw [affineComb_fin_two, hα₁]
    ext i; fin_cases i <;> norm_num [w_k, w_prev]
  have hcomb_sq : formNorm B (affineComb ![w_k, w_prev] ![1 - α₁, α₁]) ^ 2 = 1 := by
    rw [hcomb_eq, formNorm_euclidCoordForm_sq]
    simp [Fin.sum_univ_two]
  have hwk_sq : formNorm B w_k ^ 2 = 2 := by
    rw [formNorm_euclidCoordForm_sq]; simp [w_k, Fin.sum_univ_two]; norm_num
  have hcomb_pos : 0 < formNorm B (affineComb ![w_k, w_prev] ![1 - α₁, α₁]) := by
    by_contra hle; push Not at hle
    have h0 : formNorm B (affineComb ![w_k, w_prev] ![1 - α₁, α₁]) = 0 :=
      le_antisymm hle (formNorm_nonneg B _)
    rw [h0] at hcomb_sq; norm_num at hcomb_sq
  have hwk_pos : 0 < formNorm B w_k := by
    by_contra hle; push Not at hle
    have h0 : formNorm B w_k = 0 := le_antisymm hle (formNorm_nonneg B _)
    rw [h0] at hwk_sq; norm_num at hwk_sq
  have hcomb_lt : formNorm B (affineComb ![w_k, w_prev] ![1 - α₁, α₁]) < formNorm B w_k := by
    nlinarith
  have hw0_eq : (![w_k, w_prev] 0 : Fin 2 → ℝ) = w_k := rfl
  refine ⟨hα₁, ?_, ?_⟩
  · rw [andersonGain_def, hw0_eq]; exact div_pos hcomb_pos hwk_pos
  · rw [andersonGain_def, hw0_eq, div_lt_one hwk_pos]; exact hcomb_lt

/-- Strict positivity of `depthOneGainBound` when $\|w_k\| > 0$, $\theta_k > 0$,
$\beta_k \in (0, 1]$, and $\kappa_g > 0$. -/
theorem depthOneGainBound_pos {θ_k θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm : ℝ}
    (hθ_k : 0 < θ_k) (hθ_prev : 0 ≤ θ_prev) (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1)
    (hβ_prev : 0 ≤ β_prev) (hκ : 0 < κ_g) (hκHat : 0 ≤ κHat_g) (hσ : 0 ≤ σ)
    (hw_k : 0 < w_k_norm) (hw_prev : 0 ≤ w_prev_norm) :
    0 < depthOneGainBound θ_k θ_prev β_k β_prev κ_g κHat_g σ w_k_norm w_prev_norm := by
  rw [depthOneGainBound_def]
  have h1mβ : 0 ≤ 1 - β_k := sub_nonneg.mpr hβ_k_le
  have hlin : 0 < θ_k * ((1 - β_k) + κ_g * β_k) :=
    mul_pos hθ_k (add_pos_of_nonneg_of_pos h1mβ (mul_pos hκ hβ_k_pos))
  have hquad : 0 ≤ κHat_g * σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) *
      (w_k_norm * (σ⁻¹ * Real.sqrt (1 - θ_k ^ 2) + β_k * θ_k) +
        w_prev_norm * (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev)) := by positivity
  exact mul_pos hw_k (add_pos_of_pos_of_nonneg hlin hquad)

end Benchmarks

end AndersonAcceleration
