module

public import PaperLib.Probability.ConvexOrder.Coupling
public import PaperLib.Probability.Independence.InfiniteConvolution.ThreeSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Second-Order Zolotarev Distance and $C^{1,1}$ Potentials

This module develops $1$-Lipschitz-gradient $C^{1,1}$ potentials (`MeasureTheory.HasOneLipGrad`)
and the second-order Zolotarev distance $Z_2(\mu, \nu)$ (`MeasureTheory.zolotarev2EDist`,
`MeasureTheory.zolotarev2Dist`) on finite-dimensional real inner product spaces $E$: origin
normalization (`MeasureTheory.normalizeOneLipGrad`), quadratic Taylor bounds, Le Gruyer's
three-point inequality, convexity-semiconcavity equivalence, Zolotarev-2 pseudometric, translation
invariance, quadratic scaling, finiteness for equal-mean second-moment measures, convex-order
variance lower bound, Arzelà–Ascoli attainment of optimal $C^{1,1}$ potentials, and nontrivial
positive and infinite witnesses.

## Main declarations

* `MeasureTheory.HasOneLipGrad`, `MeasureTheory.hasOneLipGrad_iff_fderiv`,
  `MeasureTheory.normalizeOneLipGrad`, `MeasureTheory.hasOneLipGrad_iff_threePoint`,
  `MeasureTheory.hasOneLipGrad_iff_convexOn`: $C^{1,1}$ potentials, origin normalization,
  Le Gruyer's three-point inequality, and convexity-semiconcavity equivalence.
* `MeasureTheory.zolotarev2EDist`, `MeasureTheory.zolotarev2Dist`,
  `MeasureTheory.zolotarev2EDist_triangle`, `MeasureTheory.zolotarev2Dist_triangle`,
  `MeasureTheory.zolotarev2EDist_map_add_const`, `MeasureTheory.zolotarev2EDist_map_smul`,
  `MeasureTheory.zolotarev2EDist_eq_top_of_measureMean_ne`,
  `MeasureTheory.zolotarev2EDist_ne_top_of_measureMean_eq`: extended and real-valued second-order
  Zolotarev distances, pseudometric laws, affine scaling, and finiteness/infiniteness criteria.
* `MeasureTheory.zolotarev2Dist_ge_half_variance_sub_of_convexOrder`,
  `MeasureTheory.exists_hasOneLipGrad_zolotarev2Dist_eq`: variance lower bound under convex order
  and Arzelà–Ascoli attainment of optimal $C^{1,1}$ potentials.
* `MeasureTheory.exists_nonconst_hasOneLipGrad`, `MeasureTheory.not_hasOneLipGrad_norm_sq`,
  `MeasureTheory.exists_ne_zolotarev2Dist_pos`, `MeasureTheory.zolotarev2EDist_dirac_ne_eq_top`:
  non-vacuity and sharpness witnesses on nontrivial spaces.

## References

* Bihan Chatterjee, Siva Theja Maguluri, Debankur Mukherjee, *Higher-Order Approximations of
  Sojourn Times in M/G/1 Queues via Stein's Method*, arXiv:2601.12197 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set InnerProductSpace
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace BoundedContinuousFunction

namespace MeasureTheory

/-! ### 1-Lipschitz-gradient $C^{1,1}$ potentials (`HasOneLipGrad`) -/

section HasOneLipGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A potential $u : E \to \mathbb{R}$ has a **$1$-Lipschitz gradient** if $u$ is $C^1$ and
`gradient u` is $1$-Lipschitz. -/
def HasOneLipGrad (u : E → ℝ) : Prop := ContDiff ℝ 1 u ∧ LipschitzWith 1 (gradient u)

/-- Definitional unfolding of `MeasureTheory.HasOneLipGrad`. -/
lemma hasOneLipGrad_def (u : E → ℝ) :
    HasOneLipGrad u = (ContDiff ℝ 1 u ∧ LipschitzWith 1 (gradient u)) := by rfl

/-- Logical characterization of `MeasureTheory.HasOneLipGrad`. -/
@[simp, grind =] lemma hasOneLipGrad_iff {u : E → ℝ} :
    HasOneLipGrad u ↔ ContDiff ℝ 1 u ∧ LipschitzWith 1 (gradient u) := by rfl

private lemma HasOneLipGrad.differentiable {u : E → ℝ} (hu : HasOneLipGrad u) :
    Differentiable ℝ u := hu.1.differentiable one_ne_zero

/-- Equivalence of `HasOneLipGrad` with differentiability and $1$-Lipschitz `fderiv ℝ u`. -/
theorem hasOneLipGrad_iff_fderiv {u : E → ℝ} :
    HasOneLipGrad u ↔ Differentiable ℝ u ∧ LipschitzWith 1 (fderiv ℝ u) := by
  have hlip : LipschitzWith 1 (fderiv ℝ u) ↔ LipschitzWith 1 (gradient u) := by
    rw [← toDual_comp_gradient]
    exact (toDual ℝ E).isometry.lipschitzWith_iff 1
  rw [hasOneLipGrad_iff, contDiff_one_iff_fderiv, hlip]
  exact ⟨fun ⟨⟨hd, _⟩, hl⟩ ↦ ⟨hd, hl⟩, fun ⟨hd, hl⟩ ↦ ⟨⟨hd, (hlip.mpr hl).continuous⟩, hl⟩⟩

/-- Constant functions satisfy `MeasureTheory.HasOneLipGrad`. -/
theorem hasOneLipGrad_const (c : ℝ) : HasOneLipGrad (fun _ : E ↦ c) :=
  ⟨contDiff_const, by
    rw [gradient_fun_const']
    exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩

/-- Negating a potential preserves `MeasureTheory.HasOneLipGrad`. -/
theorem HasOneLipGrad.neg {u : E → ℝ} (hu : HasOneLipGrad u) : HasOneLipGrad (fun x ↦ -u x) := by
  rw [hasOneLipGrad_iff_fderiv] at hu ⊢
  refine ⟨hu.1.neg, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(show fderiv ℝ (fun z ↦ -u z) x = -fderiv ℝ u x from fderiv_neg),
    (show fderiv ℝ (fun z ↦ -u z) y = -fderiv ℝ u y from fderiv_neg), dist_neg_neg]
  exact hu.2.dist_le_mul x y

/-- Negation invariance of `MeasureTheory.HasOneLipGrad`. -/
theorem hasOneLipGrad_neg {u : E → ℝ} : HasOneLipGrad (fun x ↦ -u x) ↔ HasOneLipGrad u :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasOneLipGrad.neg⟩

/-- Adding an affine functional $x \mapsto \langle a, x \rangle + c$ preserves `HasOneLipGrad`. -/
theorem hasOneLipGrad_add_affine {u : E → ℝ} (hu : HasOneLipGrad u) (a : E) (c : ℝ) :
    HasOneLipGrad (fun x ↦ u x + ⟪a, x⟫ + c) := by
  rw [hasOneLipGrad_iff_fderiv] at hu ⊢
  have haff : ∀ x : E, HasFDerivAt (fun z ↦ u z + ⟪a, z⟫ + c) (fderiv ℝ u x + toDual ℝ E a) x :=
    fun x ↦ ((hu.1 x).hasFDerivAt.add ((toDual ℝ E a).hasFDerivAt)).add_const c
  refine ⟨fun x ↦ (haff x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(haff x).fderiv, (haff y).fderiv, dist_add_right]
  exact hu.2.dist_le_mul x y

/-- Precomposing with a translation $x \mapsto x + a$ preserves `MeasureTheory.HasOneLipGrad`. -/
theorem HasOneLipGrad.comp_add_const {u : E → ℝ} (hu : HasOneLipGrad u) (a : E) :
    HasOneLipGrad (fun x ↦ u (x + a)) := by
  rw [hasOneLipGrad_iff_fderiv] at hu ⊢
  have hcomp : ∀ x : E, HasFDerivAt (fun z ↦ u (z + a)) (fderiv ℝ u (x + a)) x := fun x ↦ by
    simpa [Function.comp_def] using
      (hu.1 (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  refine ⟨fun x ↦ (hcomp x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(hcomp x).fderiv, (hcomp y).fderiv]
  simpa only [dist_add_right] using hu.2.dist_le_mul (x + a) (y + a)

private lemma hasGradientAt_half_norm_sq (x : E) : HasGradientAt (fun z : E ↦ ‖z‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos two_pos hc)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hid : ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - ⟪x, h⟫ = ‖h‖ ^ 2 / 2 := by rw [norm_add_sq_real]; ring
  rw [hid, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

/-- The half-squared-norm potential $u(x) = \frac{1}{2}\|x\|^2$ satisfies `HasOneLipGrad`. -/
theorem hasOneLipGrad_half_norm_sq : HasOneLipGrad (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  rw [hasOneLipGrad_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_half_norm_sq x).differentiableAt, ?_⟩
  rw [← toDual_comp_gradient, gradient_eq hasGradientAt_half_norm_sq,
    (toDual ℝ E).isometry.lipschitzWith_iff 1]
  exact LipschitzWith.id

/-- Parabolic rescaling $u_\lambda(x) = \lambda^2 u(\lambda^{-1} x)$ preserves `HasOneLipGrad`. -/
theorem HasOneLipGrad.mul_sq_inv_smul {u : E → ℝ} (hu : HasOneLipGrad u) (lam : ℝ) :
    HasOneLipGrad (fun x ↦ lam ^ 2 * u (lam⁻¹ • x)) := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa using hasOneLipGrad_const (E := E) 0
  · rw [hasOneLipGrad_iff_fderiv] at hu ⊢
    let S : E →L[ℝ] E := lam⁻¹ • ContinuousLinearMap.id ℝ E
    have hfd : ∀ x : E, HasFDerivAt (fun z ↦ lam ^ 2 * u (lam⁻¹ • z))
        (lam • fderiv ℝ u (lam⁻¹ • x)) x := fun x ↦ by
      refine (((hu.1 (S x)).hasFDerivAt.comp x S.hasFDerivAt).const_mul (lam ^ 2)).congr_fderiv ?_
      ext v
      simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      field_simp [hlam]
    refine ⟨fun x ↦ (hfd x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [(hfd x).fderiv, (hfd y).fderiv, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have hlip := hu.2.dist_le_mul (lam⁻¹ • x) (lam⁻¹ • y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_inv] at hlip
    calc |lam| * ‖fderiv ℝ u (lam⁻¹ • x) - fderiv ℝ u (lam⁻¹ • y)‖
        ≤ |lam| * (|lam|⁻¹ * ‖x - y‖) := mul_le_mul_of_nonneg_left hlip (abs_nonneg lam)
      _ = ↑(1 : ℝ≥0) * dist x y := by
          rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hlam), one_mul]
          simp [dist_eq_norm]

/-- Gradient Lipschitz bound $\|\nabla u(x) - \nabla u(y)\| \le \|x - y\|$. -/
lemma HasOneLipGrad.norm_gradient_sub_le {u : E → ℝ} (hu : HasOneLipGrad u) (x y : E) :
    ‖gradient u x - gradient u y‖ ≤ ‖x - y‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hu.2.dist_le_mul x y

/-- Quadratic Taylor bound
$|u(y) - u(x) - \langle \nabla u(x), y - x \rangle| \le \|y - x\|^2 / 2$. -/
theorem HasOneLipGrad.abs_sub_gradient_le {u : E → ℝ} (hu : HasOneLipGrad u) (x y : E) :
    |u y - u x - ⟪gradient u x, y - x⟫| ≤ ‖y - x‖ ^ 2 / 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient u (γ t) - gradient u x, y - x⟫
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ u (γ s) - u x - s * ⟪gradient u x, y - x⟫) (g' t) t := fun t _ ↦ by
    have hγ0 : HasDerivAt (fun s : ℝ ↦ s • (y - x)) (y - x) t := by
      simpa using (hasDerivAt_id t).smul_const (y - x)
    have huγ : HasDerivAt (fun s ↦ u (γ s)) ⟪gradient u (γ t), y - x⟫ t := by
      rw [inner_gradient_left]
      exact (hu.differentiable (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ0.const_add x)
    have hlin0 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient u x, y - x⟫) ⟪gradient u x, y - x⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient u x, y - x⟫
    have hsub := (huγ.sub_const (u x)).sub hlin0
    rwa [← inner_sub_left] at hsub
  have hg'_cont : Continuous g' :=
    ((hu.2.continuous.comp (by fun_prop)).sub continuous_const).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, g' t = u y - u x - ⟪gradient u x, y - x⟫ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable _ _)).trans
      (by simp [γ])
  rw [← hftc, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one (hg'_cont.norm.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ t * ‖y - x‖ ^ 2).intervalIntegrable _ _) fun t ht ↦
      ?_).trans_eq (by rw [intervalIntegral.integral_mul_const, integral_id]; ring)
  rw [Real.norm_eq_abs]
  calc |⟪gradient u (γ t) - gradient u x, y - x⟫|
      ≤ ‖gradient u (γ t) - gradient u x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖γ t - x‖ * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (hu.norm_gradient_sub_le _ _) (norm_nonneg _)
    _ = t * ‖y - x‖ ^ 2 := by
        simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        ring

/-- Origin Taylor bound $|u(x) - u(0) - \langle \nabla u(0), x \rangle| \le \frac{1}{2}\|x\|^2$. -/
theorem HasOneLipGrad.abs_sub_taylor_le {u : E → ℝ} (hu : HasOneLipGrad u) (x : E) :
    |u x - u 0 - ⟪gradient u 0, x⟫| ≤ ‖x‖ ^ 2 / 2 := by
  simpa only [sub_zero] using hu.abs_sub_gradient_le 0 x

/-- Origin-normalized potential $x \mapsto u(x) - u(0) - \langle \nabla u(0), x \rangle$. -/
noncomputable def normalizeOneLipGrad (u : E → ℝ) (x : E) : ℝ := u x - u 0 - ⟪gradient u 0, x⟫

/-- Definitional unfolding of `MeasureTheory.normalizeOneLipGrad`. -/
lemma normalizeOneLipGrad_def (u : E → ℝ) :
    normalizeOneLipGrad u = fun x ↦ u x - u 0 - ⟪gradient u 0, x⟫ := by rfl

/-- Pointwise evaluation of `MeasureTheory.normalizeOneLipGrad`. -/
@[simp, grind =] lemma normalizeOneLipGrad_apply (u : E → ℝ) (x : E) :
    normalizeOneLipGrad u x = u x - u 0 - ⟪gradient u 0, x⟫ := by rfl

/-- Origin normalization preserves `MeasureTheory.HasOneLipGrad`. -/
theorem HasOneLipGrad.normalizeOneLipGrad {u : E → ℝ} (hu : HasOneLipGrad u) :
    HasOneLipGrad (MeasureTheory.normalizeOneLipGrad u) := by
  have heq : MeasureTheory.normalizeOneLipGrad u = fun x ↦ u x + ⟪-gradient u 0, x⟫ + (-u 0) := by
    ext x
    simp only [normalizeOneLipGrad_apply, inner_neg_left]
    ring
  rw [heq]
  exact hasOneLipGrad_add_affine hu (-gradient u 0) (-u 0)

private lemma gradient_normalizeOneLipGrad_zero {u : E → ℝ} (hu : Differentiable ℝ u) :
    gradient (normalizeOneLipGrad u) 0 = 0 := by
  refine (HasGradientAt.gradient ?_).trans (sub_self (gradient u 0))
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  have h1 : HasFDerivAt (fun z ↦ u z - u 0) (toDual ℝ E (gradient u 0)) 0 := by
    simpa [toDual_gradient] using (hu 0).hasFDerivAt.sub_const (u 0)
  exact h1.sub (toDual ℝ E (gradient u 0)).hasFDerivAt

/-- **Le Gruyer's three-point characterization**: a differentiable potential $u : E \to \mathbb{R}$
satisfies `MeasureTheory.HasOneLipGrad` iff $(u(y) + \langle \nabla u(y), z - y \rangle) -
(u(x) + \langle \nabla u(x), z - x \rangle) \le (\|z - x\|^2 + \|z - y\|^2)/2$ for all $x,y,z$. -/
theorem hasOneLipGrad_iff_threePoint {u : E → ℝ} (hu : Differentiable ℝ u) :
    HasOneLipGrad u ↔ ∀ x y z : E,
      (u y + ⟪gradient u y, z - y⟫) - (u x + ⟪gradient u x, z - x⟫) ≤
        (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) / 2 := by
  refine ⟨fun h x y z ↦ by
    linarith [(abs_le.mp (h.abs_sub_gradient_le x z)).2,
      (abs_le.mp (h.abs_sub_gradient_le y z)).1], fun h3 ↦ ?_⟩
  rw [hasOneLipGrad_iff_fderiv]
  refine ⟨hu, ?_⟩
  rw [← toDual_comp_gradient, (toDual ℝ E).isometry.lipschitzWith_iff 1]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  let m : E := (2 : ℝ)⁻¹ • (x + y)
  let d : E := (2 : ℝ)⁻¹ • (y - x)
  let g : E := (2 : ℝ)⁻¹ • (gradient u y - gradient u x)
  have hzw : (m + g) - (m - g) = gradient u y - gradient u x := by
    rw [add_sub_sub_cancel, ← add_smul]
    norm_num
  have hzx : m + g - x = g + d := by simp only [m, d, smul_add, smul_sub]; module
  have hzy : m + g - y = g - d := by simp only [m, d, smul_add, smul_sub]; module
  have hwx : m - g - x = d - g := by simp only [m, d, smul_add, smul_sub]; module
  have hwy : m - g - y = -(g + d) := by simp only [m, d, smul_add, smul_sub]; module
  have hlhs : ((u y + ⟪gradient u y, m + g - y⟫) - (u x + ⟪gradient u x, m + g - x⟫)) +
      ((u x + ⟪gradient u x, m - g - x⟫) - (u y + ⟪gradient u y, m - g - y⟫)) =
      ‖gradient u y - gradient u x‖ ^ 2 := by
    have h1 : ((u y + ⟪gradient u y, m + g - y⟫) - (u x + ⟪gradient u x, m + g - x⟫)) +
        ((u x + ⟪gradient u x, m - g - x⟫) - (u y + ⟪gradient u y, m - g - y⟫)) =
        ⟪gradient u y, (m + g - y) - (m - g - y)⟫ - ⟪gradient u x, (m + g - x) - (m - g - x)⟫ := by
      simp only [inner_sub_right]
      ring
    rw [h1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← inner_sub_left, hzw,
      real_inner_self_eq_norm_sq]
  have hrhs : (‖m + g - x‖ ^ 2 + ‖m + g - y‖ ^ 2) / 2 + (‖m - g - y‖ ^ 2 + ‖m - g - x‖ ^ 2) / 2 =
      (‖gradient u y - gradient u x‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
    rw [hzx, hzy, hwx, hwy, norm_neg, show ‖d - g‖ = ‖g - d‖ from norm_sub_rev d g]
    have hpar : ‖g + d‖ ^ 2 + ‖g - d‖ ^ 2 = 2 * ‖g‖ ^ 2 + 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    have hg_sq : ‖g‖ ^ 2 = ‖gradient u y - gradient u x‖ ^ 2 / 4 := by
      simp only [g, norm_smul, Real.norm_eq_abs]
      ring
    have hd_sq : ‖d‖ ^ 2 = ‖x - y‖ ^ 2 / 4 := by
      rw [show ‖x - y‖ = ‖y - x‖ from norm_sub_rev x y]
      simp only [d, norm_smul, Real.norm_eq_abs]
      ring
    linarith
  have hsum := add_le_add (h3 x y (m + g)) (h3 y x (m - g))
  rw [hlhs, hrhs] at hsum
  rw [norm_sub_rev (gradient u x) (gradient u y)]
  nlinarith [norm_nonneg (gradient u y - gradient u x), norm_nonneg (x - y)]

private lemma exists_subgradient_of_convexOn_univ {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x₀ : E) : ∃ l : E →L[ℝ] ℝ, ∀ x : E, φ x₀ + l (x - x₀) ≤ φ x := by
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  let U : Set (E × ℝ) := {p | φ p.1 < p.2}
  have hU_conv : Convex ℝ U := by simpa only [U, true_and, mem_univ] using hφ.convex_strict_epigraph
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hU_conv
    (isOpen_lt (hφ_cont.comp continuous_fst) continuous_snd)
    (show (x₀, φ x₀) ∉ U from lt_irrefl (φ x₀))
  have h01_lt : L (0, 1) < 0 := by
    have hlt := hL (x₀, φ x₀ + 1) (lt_add_one (φ x₀))
    rw [show (x₀, φ x₀ + 1) = (x₀, φ x₀) + (0, 1) by ext <;> simp, map_add] at hlt
    linarith
  have hc_pos : 0 < -L (0, 1) := neg_pos.mpr h01_lt
  refine ⟨(-L (0, 1))⁻¹ • L.comp (ContinuousLinearMap.inl ℝ E ℝ), fun x ↦ ?_⟩
  have hle : L (x, φ x) ≤ L (x₀, φ x₀) := le_of_forall_pos_lt_add fun δ hδ ↦ by
    have hlt := hL (x, φ x + δ / (-L (0, 1))) (lt_add_of_pos_right (φ x) (div_pos hδ hc_pos))
    rw [show (x, φ x + δ / (-L (0, 1))) = (x, φ x) + (δ / (-L (0, 1))) • ((0 : E), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, smul_eq_mul] at hlt
    have hmul : δ / (-L (0, 1)) * L (0, 1) = -δ := by field_simp [h01_lt.ne]
    linarith
  have hsub : L ((x - x₀, (0 : ℝ)) + (φ x - φ x₀) • ((0 : E), (1 : ℝ))) ≤ 0 := by
    rw [show (x - x₀, (0 : ℝ)) + (φ x - φ x₀) • ((0 : E), (1 : ℝ)) = (x, φ x) - (x₀, φ x₀) by
      ext <;> simp, map_sub]
    linarith
  rw [map_add, map_smul, smul_eq_mul] at hsub
  have hmul : (-L (0, 1))⁻¹ * L (x - x₀, 0) ≤ φ x - φ x₀ := by
    rw [inv_mul_le_iff₀ hc_pos]
    linarith
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, smul_eq_mul] using add_le_of_le_sub_left hmul

private lemma convexOn_half_norm_sq_sub_of_hasOneLipGrad {u : E → ℝ} (hu : HasOneLipGrad u) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 / 2 - u x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let w : E := a • x + b • y
  have hquad_id : ∀ z : E, ‖z‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2 - ⟪w, z - w⟫ = ‖z - w‖ ^ 2 / 2 := fun z ↦ by
    rw [show ‖z‖ ^ 2 = ‖w + (z - w)‖ ^ 2 by rw [add_sub_cancel], norm_add_sq_real]
    ring
  have hsubx : ⟪w - gradient u w, x - w⟫ ≤ (‖x‖ ^ 2 / 2 - u x) - (‖w‖ ^ 2 / 2 - u w) := by
    rw [inner_sub_left]
    linarith [(abs_le.mp (hu.abs_sub_gradient_le w x)).2, hquad_id x]
  have hsuby : ⟪w - gradient u w, y - w⟫ ≤ (‖y‖ ^ 2 / 2 - u y) - (‖w‖ ^ 2 / 2 - u w) := by
    rw [inner_sub_left]
    linarith [(abs_le.mp (hu.abs_sub_gradient_le w y)).2, hquad_id y]
  have hzero : a • (x - w) + b • (y - w) = 0 := by
    rw [smul_sub, smul_sub, show a • x - a • w + (b • y - b • w) =
      (a • x + b • y) - (a + b) • w by rw [add_smul]; abel]
    simp [w, hab]
  have hcomb : a * ⟪w - gradient u w, x - w⟫ + b * ⟪w - gradient u w, y - w⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
      inner_zero_right]
  simp only [smul_eq_mul]
  have hw_eq : (a + b) * (‖w‖ ^ 2 / 2 - u w) = ‖w‖ ^ 2 / 2 - u w := by rw [hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsubx ha, mul_le_mul_of_nonneg_left hsuby hb]

/-- **Convexity-semiconcavity characterization**: $u : E \to \mathbb{R}$ satisfies `HasOneLipGrad`
iff both $x \mapsto \|x\|^2/2 - u(x)$ and $x \mapsto \|x\|^2/2 + u(x)$ are convex on `Set.univ`. -/
theorem hasOneLipGrad_iff_convexOn {u : E → ℝ} :
    HasOneLipGrad u ↔ ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 / 2 - u x) ∧
      ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 / 2 + u x) := by
  refine ⟨fun hu ↦ ⟨convexOn_half_norm_sq_sub_of_hasOneLipGrad hu,
    by simpa only [sub_neg_eq_add] using convexOn_half_norm_sq_sub_of_hasOneLipGrad hu.neg⟩, ?_⟩
  rintro ⟨hsub, hadd⟩
  have hhas : ∀ x₀ : E, ∃ α : E →L[ℝ] ℝ, HasFDerivAt u α x₀ ∧
      ∀ h : E, |u (x₀ + h) - u x₀ - α h| ≤ ‖h‖ ^ 2 / 2 := fun x₀ ↦ by
    obtain ⟨l₁, hl₁⟩ := exists_subgradient_of_convexOn_univ hsub x₀
    obtain ⟨l₂, hl₂⟩ := exists_subgradient_of_convexOn_univ hadd x₀
    let α : E →L[ℝ] ℝ := l₂ - toDual ℝ E x₀
    let β : E →L[ℝ] ℝ := toDual ℝ E x₀ - l₁
    have hquad : ∀ h : E, ‖x₀ + h‖ ^ 2 / 2 - ‖x₀‖ ^ 2 / 2 = ⟪x₀, h⟫ + ‖h‖ ^ 2 / 2 := fun h ↦ by
      rw [norm_add_sq_real]
      ring
    have hup : ∀ h : E, u (x₀ + h) - u x₀ ≤ β h + ‖h‖ ^ 2 / 2 := fun h ↦ by
      have h1 := hl₁ (x₀ + h)
      rw [add_sub_cancel_left] at h1
      have hβ : β h = ⟪x₀, h⟫ - l₁ h := rfl
      linarith [hquad h]
    have hlo : ∀ h : E, α h - ‖h‖ ^ 2 / 2 ≤ u (x₀ + h) - u x₀ := fun h ↦ by
      have h2 := hl₂ (x₀ + h)
      rw [add_sub_cancel_left] at h2
      have hα : α h = l₂ h - ⟪x₀, h⟫ := rfl
      linarith [hquad h]
    have hle_lin : ∀ v : E, (α - β) v ≤ 0 := fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · by_contra! hpos
        have hnv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
        let t : ℝ := (α - β) v / (2 * ‖v‖ ^ 2)
        have ht_pos : 0 < t := div_pos hpos (by positivity)
        have hdiff : (α - β) (t • v) ≤ ‖t • v‖ ^ 2 := by
          change α (t • v) - β (t • v) ≤ ‖t • v‖ ^ 2
          linarith [hlo (t • v), hup (t • v)]
        rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow] at hdiff
        have hdiv : (α - β) v ≤ t * ‖v‖ ^ 2 :=
          le_of_mul_le_mul_left (by linarith : t * (α - β) v ≤ t * (t * ‖v‖ ^ 2)) ht_pos
        have ht_val : t * ‖v‖ ^ 2 = (α - β) v / 2 := by dsimp only [t]; field_simp [hnv.ne']
        linarith
    have hαβ : α = β := by
      ext v
      have h1 : α v - β v ≤ 0 := hle_lin v
      have h2 : -(α v - β v) ≤ 0 := by
        simpa only [sub_apply, map_neg] using hle_lin (-v)
      linarith
    have habs : ∀ h : E, |u (x₀ + h) - u x₀ - α h| ≤ ‖h‖ ^ 2 / 2 := fun h ↦
      abs_le.mpr ⟨by linarith [hlo h], by rw [hαβ]; linarith [hup h]⟩
    refine ⟨α, hasFDerivAt_iff_isLittleO_nhds_zero.mpr <|
      Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_, habs⟩
    filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos two_pos hc)] with h hh
    rw [mem_ball_zero_iff] at hh
    rw [Real.norm_eq_abs]
    nlinarith [habs h, norm_nonneg h]
  choose α hα using hhas
  refine (hasOneLipGrad_iff_threePoint (fun x ↦ (hα x).1.differentiableAt)).mpr fun x y z ↦ ?_
  have hgx : ⟪gradient u x, z - x⟫ = α x (z - x) := by rw [inner_gradient_left, (hα x).1.fderiv]
  have hgy : ⟪gradient u y, z - y⟫ = α y (z - y) := by rw [inner_gradient_left, (hα y).1.fderiv]
  have hxz := (abs_le.mp ((hα x).2 (z - x))).2
  have hyz := (abs_le.mp ((hα y).2 (z - y))).1
  rw [add_sub_cancel] at hxz hyz
  linarith

/-- Non-vacuity witness: $x \mapsto \|x\|^2/2$ is nonconstant and satisfies `HasOneLipGrad`. -/
theorem exists_nonconst_hasOneLipGrad [Nontrivial E] :
    ∃ u : E → ℝ, (∃ x y : E, u x ≠ u y) ∧ HasOneLipGrad u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ ‖x‖ ^ 2 / 2, ⟨0, v, ?_⟩, hasOneLipGrad_half_norm_sq⟩
  simp [(div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) two_pos).ne]

/-- Non-tautology witness: $x \mapsto \|x\|^2$ fails `HasOneLipGrad` on any nontrivial space $E$. -/
theorem not_hasOneLipGrad_norm_sq [Nontrivial E] : ¬ HasOneLipGrad (fun x : E ↦ ‖x‖ ^ 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  intro h
  have hgrad : ∀ z : E, gradient (fun x : E ↦ ‖x‖ ^ 2) z = (2 : ℝ) • z := fun z ↦ by
    refine HasGradientAt.gradient ?_
    rw [(show (fun x : E ↦ ‖x‖ ^ 2) = fun x ↦ 2 * (‖x‖ ^ 2 / 2) by ext x; ring),
      hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_half_norm_sq z).hasFDerivAt.const_mul 2
  have hle := h.norm_gradient_sub_le v 0
  rw [hgrad v, hgrad 0, smul_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos two_pos] at hle
  linarith [norm_pos_iff.mpr hv]

end HasOneLipGrad

/-! ### Second-order Zolotarev distance (`zolotarev2EDist`, `zolotarev2Dist`) -/

section Zolotarev2DistBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Extended second-order Zolotarev distance $Z_2(\mu, \nu) \in [0, \infty]$. -/
noncomputable def zolotarev2EDist (μ ν : Measure E) : ℝ≥0∞ :=
  ⨆ (u : E → ℝ) (_ : HasOneLipGrad u), ENNReal.ofReal ((∫ x, u x ∂ν) - (∫ x, u x ∂μ))

/-- Definitional unfolding of `MeasureTheory.zolotarev2EDist`. -/
lemma zolotarev2EDist_def (μ ν : Measure E) : zolotarev2EDist μ ν =
    ⨆ (u : E → ℝ) (_ : HasOneLipGrad u), ENNReal.ofReal ((∫ x, u x ∂ν) - (∫ x, u x ∂μ)) := by rfl

/-- Real-valued second-order Zolotarev distance `(zolotarev2EDist μ ν).toReal`. -/
noncomputable def zolotarev2Dist (μ ν : Measure E) : ℝ := (zolotarev2EDist μ ν).toReal

/-- Definitional unfolding of `MeasureTheory.zolotarev2Dist`. -/
lemma zolotarev2Dist_def (μ ν : Measure E) : zolotarev2Dist μ ν = (zolotarev2EDist μ ν).toReal :=
  by rfl

/-- Nonnegativity of `MeasureTheory.zolotarev2Dist`. -/
theorem zolotarev2Dist_nonneg (μ ν : Measure E) : 0 ≤ zolotarev2Dist μ ν := ENNReal.toReal_nonneg

/-- Every `HasOneLipGrad` potential bounds `MeasureTheory.zolotarev2EDist` from below. -/
theorem le_zolotarev2EDist_of_hasOneLipGrad {u : E → ℝ} (hu : HasOneLipGrad u) {μ ν : Measure E} :
    ENNReal.ofReal ((∫ x, u x ∂ν) - (∫ x, u x ∂μ)) ≤ zolotarev2EDist μ ν :=
  le_iSup₂ (f := fun (v : E → ℝ) (_ : HasOneLipGrad v) ↦
    ENNReal.ofReal ((∫ x, v x ∂ν) - (∫ x, v x ∂μ))) u hu

/-- When `zolotarev2EDist μ ν ≠ ⊤`, every `HasOneLipGrad` potential satisfies
$\int u\,\mathrm{d}\nu - \int u\,\mathrm{d}\mu \le Z_2(\mu, \nu)$. -/
theorem integral_sub_le_zolotarev2Dist {u : E → ℝ} (hu : HasOneLipGrad u) {μ ν : Measure E}
    (hfin : zolotarev2EDist μ ν ≠ ⊤) : (∫ x, u x ∂ν) - (∫ x, u x ∂μ) ≤ zolotarev2Dist μ ν := by
  by_cases hd : (∫ x, u x ∂ν) - (∫ x, u x ∂μ) ≤ 0
  · exact hd.trans (zolotarev2Dist_nonneg μ ν)
  · rw [← ENNReal.toReal_ofReal (le_of_not_ge hd), zolotarev2Dist_def]
    exact ENNReal.toReal_mono hfin (le_zolotarev2EDist_of_hasOneLipGrad hu)

/-- `MeasureTheory.zolotarev2EDist` vanishes on the diagonal. -/
@[simp] theorem zolotarev2EDist_self (μ : Measure E) : zolotarev2EDist μ μ = 0 := by
  simp [zolotarev2EDist]

/-- `MeasureTheory.zolotarev2Dist` vanishes on the diagonal. -/
@[simp] theorem zolotarev2Dist_self (μ : Measure E) : zolotarev2Dist μ μ = 0 := by
  rw [zolotarev2Dist_def, zolotarev2EDist_self, ENNReal.toReal_zero]

/-- Symmetry of `MeasureTheory.zolotarev2EDist`. -/
theorem zolotarev2EDist_comm (μ ν : Measure E) : zolotarev2EDist μ ν = zolotarev2EDist ν μ := by
  have hle : ∀ α β : Measure E, zolotarev2EDist α β ≤ zolotarev2EDist β α := fun α β ↦
    iSup₂_le fun u hu ↦ by
      rw [show (∫ x, u x ∂β) - (∫ x, u x ∂α) = (∫ x, (-u x) ∂α) - (∫ x, (-u x) ∂β) by
        rw [integral_neg, integral_neg]; ring]
      exact le_zolotarev2EDist_of_hasOneLipGrad hu.neg
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- Symmetry of `MeasureTheory.zolotarev2Dist`. -/
theorem zolotarev2Dist_comm (μ ν : Measure E) : zolotarev2Dist μ ν = zolotarev2Dist ν μ := by
  rw [zolotarev2Dist_def, zolotarev2EDist_comm, ← zolotarev2Dist_def]

/-- Triangle inequality for `MeasureTheory.zolotarev2EDist`. -/
theorem zolotarev2EDist_triangle (μ ν ρ : Measure E) :
    zolotarev2EDist μ ρ ≤ zolotarev2EDist μ ν + zolotarev2EDist ν ρ :=
  iSup₂_le fun u hu ↦ by
    rw [show (∫ x, u x ∂ρ) - (∫ x, u x ∂μ) =
      ((∫ x, u x ∂ν) - (∫ x, u x ∂μ)) + ((∫ x, u x ∂ρ) - (∫ x, u x ∂ν)) by ring]
    exact ENNReal.ofReal_add_le.trans (add_le_add (le_zolotarev2EDist_of_hasOneLipGrad hu)
      (le_zolotarev2EDist_of_hasOneLipGrad hu))

/-- Triangle inequality for `MeasureTheory.zolotarev2Dist` when both `zolotarev2EDist μ ν` and
`zolotarev2EDist ν ρ` are finite. -/
theorem zolotarev2Dist_triangle {μ ν ρ : Measure E}
    (hμν : zolotarev2EDist μ ν ≠ ⊤) (hνρ : zolotarev2EDist ν ρ ≠ ⊤) :
    zolotarev2Dist μ ρ ≤ zolotarev2Dist μ ν + zolotarev2Dist ν ρ := by
  rw [zolotarev2Dist_def, zolotarev2Dist_def, zolotarev2Dist_def, ← ENNReal.toReal_add hμν hνρ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμν, hνρ⟩) (zolotarev2EDist_triangle μ ν ρ)

/-- When $\mu$ and $\nu$ have integrable identities and `measureMean μ ≠ measureMean ν`,
`zolotarev2EDist μ ν = ⊤`. -/
theorem zolotarev2EDist_eq_top_of_measureMean_ne {μ ν : Measure E}
    (hμ : Integrable (id : E → E) μ) (hν : Integrable (id : E → E) ν)
    (hne : measureMean μ ≠ measureMean ν) : zolotarev2EDist μ ν = ⊤ := by
  by_contra hfin
  let d : E := measureMean ν - measureMean μ
  have hd_ne : ‖measureMean ν - measureMean μ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  let t : ℝ := (zolotarev2Dist μ ν + 1) / ‖d‖ ^ 2
  let u : E → ℝ := fun x ↦ ⟪t • d, x⟫
  have hu : HasOneLipGrad u := by
    simpa [u] using hasOneLipGrad_add_affine (hasOneLipGrad_const (E := E) 0) (t • d) 0
  have hint : ∀ {η : Measure E}, Integrable (id : E → E) η → ∫ x, u x ∂η = ⟪t • d, measureMean η⟫ :=
    fun hη ↦ by
      simpa only [u, toDual_apply_apply, id_eq, measureMean_def] using
        (toDual ℝ E (t • d)).integral_comp_comm hη
  have hval : (∫ x, u x ∂ν) - (∫ x, u x ∂μ) = zolotarev2Dist μ ν + 1 := by
    rw [hint hν, hint hμ, ← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp only [t, d]
    field_simp [hd_ne]
  linarith [integral_sub_le_zolotarev2Dist hu hfin]

end Zolotarev2DistBasic

section Zolotarev2DistBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every `HasOneLipGrad` potential is integrable under any finite Borel measure with
`MemLp id 2`. -/
theorem HasOneLipGrad.integrable {u : E → ℝ} {μ : Measure E} [IsFiniteMeasure μ]
    (hu : HasOneLipGrad u) (hμ : MemLp id 2 μ) : Integrable u μ := by
  have hid : Integrable (id : E → E) μ := hμ.integrable one_le_two
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := hμ.integrable_norm_pow (by norm_num)
  refine (((integrable_const |u 0|).add (hid.norm.const_mul ‖gradient u 0‖)).add
    (hsq.div_const 2)).mono' hu.1.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
  simp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
  rw [show u x = u 0 + ⟪gradient u 0, x⟫ + (u x - u 0 - ⟪gradient u 0, x⟫) by ring]
  linarith [hu.abs_sub_taylor_le x, abs_real_inner_le_norm (gradient u 0) x,
    abs_add_le (u 0 + ⟪gradient u 0, x⟫) (u x - u 0 - ⟪gradient u 0, x⟫),
    abs_add_le (u 0) ⟪gradient u 0, x⟫]

/-- Translation invariance of `MeasureTheory.zolotarev2EDist` under $x \mapsto x + c$. -/
theorem zolotarev2EDist_map_add_const (μ ν : Measure E) (c : E) :
    zolotarev2EDist (μ.map fun x ↦ x + c) (ν.map fun x ↦ x + c) = zolotarev2EDist μ ν := by
  have hle : ∀ (α β : Measure E) (a : E),
      zolotarev2EDist (α.map fun x ↦ x + a) (β.map fun x ↦ x + a) ≤ zolotarev2EDist α β :=
    fun α β a ↦ iSup₂_le fun u hu ↦ by
      rw [integral_map (measurable_add_const a).aemeasurable hu.1.continuous.aestronglyMeasurable,
        integral_map (measurable_add_const a).aemeasurable hu.1.continuous.aestronglyMeasurable]
      exact le_zolotarev2EDist_of_hasOneLipGrad (hu.comp_add_const a)
  refine le_antisymm (hle μ ν c) ?_
  have hcancel : ∀ η : Measure E, (η.map fun x ↦ x + c).map (fun x ↦ x + (-c)) = η := fun η ↦ by
    rw [Measure.map_map (measurable_add_const (-c)) (measurable_add_const c)]
    simp [Function.comp_def]
  simpa only [hcancel μ, hcancel ν] using hle (μ.map fun x ↦ x + c) (ν.map fun x ↦ x + c) (-c)

/-- Translation invariance of `MeasureTheory.zolotarev2Dist` under $x \mapsto x + c$. -/
theorem zolotarev2Dist_map_add_const (μ ν : Measure E) (c : E) :
    zolotarev2Dist (μ.map fun x ↦ x + c) (ν.map fun x ↦ x + c) = zolotarev2Dist μ ν := by
  rw [zolotarev2Dist_def, zolotarev2EDist_map_add_const, ← zolotarev2Dist_def]

private lemma zolotarev2EDist_map_smul_le_of_ne_zero (μ ν : Measure E) {c : ℝ} (hc : c ≠ 0) :
    zolotarev2EDist (μ.map fun x ↦ c • x) (ν.map fun x ↦ c • x) ≤
      ENNReal.ofReal (c ^ 2) * zolotarev2EDist μ ν := by
  refine iSup₂_le fun u hu ↦ ?_
  let v : E → ℝ := fun x ↦ (c⁻¹) ^ 2 * u ((c⁻¹)⁻¹ • x)
  have huv : ∀ x : E, u (c • x) = c ^ 2 * v x := fun x ↦ by simp only [v, inv_inv]; field_simp [hc]
  have hm : Measurable (fun x : E ↦ c • x) := measurable_const_smul c
  rw [integral_map hm.aemeasurable hu.1.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable hu.1.continuous.aestronglyMeasurable]
  simp_rw [huv, integral_const_mul, ← mul_sub]
  rw [ENNReal.ofReal_mul (sq_nonneg c)]
  gcongr
  exact le_zolotarev2EDist_of_hasOneLipGrad (hu.mul_sq_inv_smul c⁻¹)

/-- Quadratic homogeneity of `zolotarev2EDist` under scalar dilation $x \mapsto c x$. -/
theorem zolotarev2EDist_map_smul (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) :
    zolotarev2EDist (μ.map fun x ↦ c • x) (ν.map fun x ↦ c • x) =
      ENNReal.ofReal (c ^ 2) * zolotarev2EDist μ ν := by
  by_cases hc : c = 0
  · subst hc
    have hmap : ∀ (η : Measure E) [IsProbabilityMeasure η],
        (η.map fun x : E ↦ (0 : ℝ) • x) = Measure.dirac (0 : E) := fun η _ ↦ by
      simp [zero_smul, Measure.map_const]
    rw [hmap μ, hmap ν, zolotarev2EDist_self]
    simp
  · refine le_antisymm (zolotarev2EDist_map_smul_le_of_ne_zero μ ν hc) ?_
    have hcancel : ∀ η : Measure E, (η.map fun x ↦ c • x).map (fun x ↦ c⁻¹ • x) = η := fun η ↦ by
      rw [Measure.map_map (measurable_const_smul c⁻¹) (measurable_const_smul c),
        show ((fun x : E ↦ c⁻¹ • x) ∘ fun x : E ↦ c • x) = id by
          ext x; simp [smul_smul, inv_mul_cancel₀ hc], Measure.map_id]
    have hrev := zolotarev2EDist_map_smul_le_of_ne_zero
      (μ.map fun x ↦ c • x) (ν.map fun x ↦ c • x) (inv_ne_zero hc)
    rw [hcancel μ, hcancel ν] at hrev
    calc ENNReal.ofReal (c ^ 2) * zolotarev2EDist μ ν
        ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal ((c⁻¹) ^ 2) *
            zolotarev2EDist (μ.map fun x ↦ c • x) (ν.map fun x ↦ c • x)) := by gcongr
      _ = zolotarev2EDist (μ.map fun x ↦ c • x) (ν.map fun x ↦ c • x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg c),
            show c ^ 2 * (c⁻¹) ^ 2 = 1 by field_simp [hc], ENNReal.ofReal_one, one_mul]

/-- Quadratic homogeneity of `zolotarev2Dist` under scalar dilation $x \mapsto c x$. -/
theorem zolotarev2Dist_map_smul (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) :
    zolotarev2Dist (μ.map fun x ↦ c • x) (ν.map fun x ↦ c • x) =
      c ^ 2 * zolotarev2Dist μ ν := by
  rw [zolotarev2Dist_def, zolotarev2EDist_map_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg c), ← zolotarev2Dist_def]

private lemma integral_normalizeOneLipGrad_sub_eq {u : E → ℝ} (hu : HasOneLipGrad u)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hmean : measureMean μ = measureMean ν) :
    (∫ x, normalizeOneLipGrad u x ∂ν) - (∫ x, normalizeOneLipGrad u x ∂μ) =
      (∫ x, u x ∂ν) - (∫ x, u x ∂μ) := by
  have h_aff : ∀ (η : Measure E) [IsProbabilityMeasure η], MemLp id 2 η →
      ∫ x, normalizeOneLipGrad u x ∂η =
        (∫ x, u x ∂η) - u 0 - ⟪gradient u 0, measureMean η⟫ := fun η _ hη ↦ by
    have h_id : Integrable (id : E → E) η := hη.integrable one_le_two
    have hu_int : Integrable u η := hu.integrable hη
    have hcomm : ∫ x, ⟪gradient u 0, x⟫ ∂η = ⟪gradient u 0, measureMean η⟫ := by
      simpa only [toDual_apply_apply, id_eq, measureMean_def] using
        (toDual ℝ E (gradient u 0)).integral_comp_comm h_id
    simp only [normalizeOneLipGrad_apply]
    rw [integral_sub (f := fun x ↦ u x - u 0) (g := fun x ↦ ⟪gradient u 0, x⟫)
        (hu_int.sub (integrable_const _)) ((toDual ℝ E (gradient u 0)).integrable_comp h_id),
      integral_sub (f := u) (g := fun _ ↦ u 0) hu_int (integrable_const _), hcomm]
    simp [integral_const]
  rw [h_aff ν hν, h_aff μ hμ, hmean]
  ring

/-- Equal-mean second-moment probability measures have finite `zolotarev2EDist`. -/
theorem zolotarev2EDist_ne_top_of_measureMean_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hmean : measureMean μ = measureMean ν) : zolotarev2EDist μ ν ≠ ⊤ := by
  refine ((iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ?_ : zolotarev2EDist μ ν ≤
      ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 / 2 ∂ν) + (∫ x, ‖x‖ ^ 2 / 2 ∂μ))).trans_lt
    ENNReal.ofReal_lt_top).ne
  rw [← integral_normalizeOneLipGrad_sub_eq hu hμ hν hmean]
  have hbound : ∀ (η : Measure E) [IsProbabilityMeasure η], MemLp id 2 η →
      |∫ x, normalizeOneLipGrad u x ∂η| ≤ ∫ x, ‖x‖ ^ 2 / 2 ∂η := fun η _ hη ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans <|
      integral_mono (hu.normalizeOneLipGrad.integrable hη).norm
        ((hη.integrable_norm_pow (by norm_num)).div_const 2) fun x ↦ by
          rw [Real.norm_eq_abs]
          exact hu.abs_sub_taylor_le x
  linarith [le_abs_self (∫ x, normalizeOneLipGrad u x ∂ν),
    neg_le_abs (∫ x, normalizeOneLipGrad u x ∂μ), hbound ν hν, hbound μ hμ]

/-- Triangle inequality for `MeasureTheory.zolotarev2Dist` on equal-mean second-moment
probability measures. -/
theorem zolotarev2Dist_triangle_of_measureMean_eq {μ ν ρ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hρ : MemLp id 2 ρ)
    (hμν : measureMean μ = measureMean ν) (hνρ : measureMean ν = measureMean ρ) :
    zolotarev2Dist μ ρ ≤ zolotarev2Dist μ ν + zolotarev2Dist ν ρ :=
  zolotarev2Dist_triangle (zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hμν)
    (zolotarev2EDist_ne_top_of_measureMean_eq hν hρ hνρ)

/-- Under `ConvexOrder μ ν` in $\mathcal{P}_2(E)$,
$(\mathrm{Var}(\nu) - \mathrm{Var}(\mu))/2 \le \mathrm{zolotarev2Dist}(\mu, \nu)$. -/
theorem zolotarev2Dist_ge_half_variance_sub_of_convexOrder {μ ν : Measure E}
    (hcx : ProbabilityTheory.ConvexOrder μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (measureVariance ν - measureVariance μ) / 2 ≤ zolotarev2Dist μ ν := by
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean : measureMean μ = measureMean ν := by
    rw [measureMean_def, measureMean_def]
    exact hcx.integral_id_eq
  have hle := integral_sub_le_zolotarev2Dist (E := E) hasOneLipGrad_half_norm_sq
    (zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hmean)
  have hvar_μ := measureVariance_eq_integral_norm_sq_sub μ hμ
  have hvar_ν := measureVariance_eq_integral_norm_sq_sub ν hν
  rw [integral_div, integral_div] at hle
  rw [hmean] at hvar_μ
  linarith

/-- **Attainment of an optimal $C^{1,1}$ Zolotarev potential**: for $\mu, \nu \in \mathcal{P}_2(E)$
with `measureMean μ = measureMean ν`, some `HasOneLipGrad` potential attains `zolotarev2Dist`. -/
theorem exists_hasOneLipGrad_zolotarev2Dist_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ u : E → ℝ, HasOneLipGrad u ∧ (∫ x, u x ∂ν) - (∫ x, u x ∂μ) = zolotarev2Dist μ ν := by
  let Z : ℝ := zolotarev2Dist μ ν
  have hfin : zolotarev2EDist μ ν ≠ ⊤ := zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hmean
  by_cases hZ0 : Z = 0
  · exact ⟨fun _ ↦ 0, hasOneLipGrad_const 0, by simp [Z, hZ0]⟩
  have hZ_pos : 0 < Z := lt_of_le_of_ne (zolotarev2Dist_nonneg μ ν) (Ne.symm hZ0)
  have hex_seq : ∀ n : ℕ, ∃ u : E → ℝ, HasOneLipGrad u ∧ u 0 = 0 ∧ gradient u 0 = 0 ∧
      Z - min (Z / 2) (((n : ℝ) + 1)⁻¹) < (∫ x, u x ∂ν) - (∫ x, u x ∂μ) := fun n ↦ by
    have hlt_edist : ENNReal.ofReal (Z - min (Z / 2) (((n : ℝ) + 1)⁻¹)) < zolotarev2EDist μ ν := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hZ_pos).mpr
        (sub_lt_self Z (lt_min (half_pos hZ_pos) (by positivity)))
    rw [zolotarev2EDist_def, lt_iSup_iff] at hlt_edist
    obtain ⟨v, hv_lt⟩ := hlt_edist
    rw [lt_iSup_iff] at hv_lt
    obtain ⟨hv, hv_val⟩ := hv_lt
    refine ⟨normalizeOneLipGrad v, hv.normalizeOneLipGrad, by simp [normalizeOneLipGrad],
      gradient_normalizeOneLipGrad_zero hv.differentiable, ?_⟩
    rw [integral_normalizeOneLipGrad_sub_eq hv hμ hν hmean]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by linarith [min_le_left (Z / 2) (((n : ℝ) + 1)⁻¹)])).mp hv_val
  choose u hu_all using hex_seq
  have hu : ∀ n, HasOneLipGrad (u n) := fun n ↦ (hu_all n).1
  have hu_abs : ∀ n x, |u n x| ≤ ‖x‖ ^ 2 / 2 := fun n x ↦ by
    simpa [(hu_all n).2.1, (hu_all n).2.2.1] using (hu n).abs_sub_taylor_le x
  have hgu_norm : ∀ n x, ‖gradient (u n) x‖ ≤ ‖x‖ := fun n x ↦ by
    simpa [(hu_all n).2.2.1] using (hu n).norm_gradient_sub_le x 0
  let K : ℕ → Set E := fun k ↦ Metric.closedBall (0 : E) ((k : ℝ) + 1)
  have : ∀ k, CompactSpace (K k) := fun k ↦
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) ((k : ℝ) + 1))
  let fu : ∀ k : ℕ, ℕ → (K k →ᵇ ℝ) := fun k n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K k ↦ u n x.val, (hu n).1.continuous.comp continuous_subtypeVal⟩
  let fg : ∀ k : ℕ, ℕ → (K k →ᵇ E) := fun k n ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K k ↦ gradient (u n) x.val, (hu n).2.continuous.comp continuous_subtypeVal⟩
  have hmem_K : ∀ {k : ℕ} (x : K k), ‖x.val‖ ≤ (k : ℝ) + 1 := fun x ↦ by
    have hx := x.property
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hAu_comp : ∀ k, IsCompact (closure (Set.range (fu k))) := fun k ↦ by
    let R : ℝ := (k : ℝ) + 1
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) (R ^ 2 / 2))
      (isCompact_closedBall (0 : ℝ) (R ^ 2 / 2)) _ ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (hu_abs n x.val).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmem_K x) 2) two_pos.le)
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ 2 * R * t)
        (by simpa using (by fun_prop : Continuous fun t : ℝ ↦ 2 * R * t).tendsto (0 : ℝ)) _
        fun x y ⟨f, n, hf⟩ ↦ ?_
      subst hf
      change dist (u n x.val) (u n y.val) ≤ 2 * R * dist x y
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hxy : ‖x.val - y.val‖ ≤ 2 * R :=
          (norm_sub_le _ _).trans (by linarith [hmem_K x, hmem_K y])
      have hin : |⟪gradient (u n) y.val, x.val - y.val⟫| ≤ R * ‖x.val - y.val‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hgu_norm n y.val).trans (hmem_K y)) (norm_nonneg _))
      have hsq : ‖x.val - y.val‖ ^ 2 / 2 ≤ R * ‖x.val - y.val‖ := by
          nlinarith [norm_nonneg (x.val - y.val)]
      rw [show u n x.val - u n y.val = ⟪gradient (u n) y.val, x.val - y.val⟫ +
        (u n x.val - u n y.val - ⟪gradient (u n) y.val, x.val - y.val⟫) by ring]
      exact (abs_add_le _ _).trans (by linarith [(hu n).abs_sub_gradient_le y.val x.val])
  have hAg_comp : ∀ k, IsCompact (closure (Set.range (fg k))) := fun k ↦ by
    let R : ℝ := (k : ℝ) + 1
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) R)
      (isCompact_closedBall (0 : E) R) _
      (by
        rintro _ x ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hgu_norm n x.val).trans (hmem_K x))
      (Metric.equicontinuous_of_continuity_modulus id (continuous_id.tendsto (0 : ℝ)) _
        fun x y ⟨f, n, hf⟩ ↦ by
          subst hf
          change dist (gradient (u n) x.val) (gradient (u n) y.val) ≤ dist x y
          rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
          exact (hu n).norm_gradient_sub_le x.val y.val)
  let CU : ℕ → Type _ := fun k ↦ ↥(closure (Set.range (fu k)))
  let CG : ℕ → Type _ := fun k ↦ ↥(closure (Set.range (fg k)))
  have : ∀ k, CompactSpace (CU k) := fun k ↦ isCompact_iff_compactSpace.mp (hAu_comp k)
  have : ∀ k, CompactSpace (CG k) := fun k ↦ isCompact_iff_compactSpace.mp (hAg_comp k)
  obtain ⟨⟨U_lim, G_lim⟩, φ, hφ_mono, hφ_tend⟩ := CompactSpace.tendsto_subseq
    (fun n : ℕ ↦ (fun k ↦ (⟨fu k n, subset_closure ⟨n, rfl⟩⟩ : CU k),
      fun k ↦ (⟨fg k n, subset_closure ⟨n, rfl⟩⟩ : CG k)))
  have hfu_tend : ∀ k, Tendsto (fun m ↦ fu k (φ m)) atTop (𝓝 (U_lim k).val) := fun k ↦
    (((continuous_subtypeVal.comp ((continuous_apply k).comp continuous_fst) :
      Continuous fun p : (∀ j, CU j) × (∀ j, CG j) ↦ (p.1 k).val).tendsto
        (U_lim, G_lim)).comp hφ_tend).congr fun _ ↦ rfl
  have hfg_tend : ∀ k, Tendsto (fun m ↦ fg k (φ m)) atTop (𝓝 (G_lim k).val) := fun k ↦
    (((continuous_subtypeVal.comp ((continuous_apply k).comp continuous_snd) :
      Continuous fun p : (∀ j, CU j) × (∀ j, CG j) ↦ (p.2 k).val).tendsto
        (U_lim, G_lim)).comp hφ_tend).congr fun _ ↦ rfl
  have hmem_floor : ∀ x : E, x ∈ K ⌊‖x‖⌋₊ := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.lt_floor_add_one ‖x‖).le
  let u_bar : E → ℝ := fun x ↦ (U_lim ⌊‖x‖⌋₊).val ⟨x, hmem_floor x⟩
  let g_bar : E → E := fun x ↦ (G_lim ⌊‖x‖⌋₊).val ⟨x, hmem_floor x⟩
  have hg_pt : ∀ k (x : K k), Tendsto (fun m ↦ gradient (u (φ m)) x.val) atTop (𝓝
      ((G_lim k).val x)) :=
    fun k x ↦ (((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto (G_lim k).val).comp
      (hfg_tend k)).congr fun _ ↦ rfl
  have hu_bar_pt : ∀ x : E, Tendsto (fun m ↦ u (φ m) x) atTop (𝓝 (u_bar x)) := fun x ↦
    (((BoundedContinuousFunction.evalCLM ℝ (⟨x, hmem_floor x⟩ : K ⌊‖x‖⌋₊)).continuous.tendsto
      (U_lim ⌊‖x‖⌋₊).val).comp (hfu_tend ⌊‖x‖⌋₊)).congr fun _ ↦ rfl
  have hg_bar_pt : ∀ x : E, Tendsto (fun m ↦ gradient (u (φ m)) x) atTop (𝓝 (g_bar x)) :=
    fun x ↦ hg_pt ⌊‖x‖⌋₊ ⟨x, hmem_floor x⟩
  have hfderiv_loc : TendstoLocallyUniformlyOn (fun m x ↦ fderiv ℝ (u (φ m)) x)
      (fun x ↦ toDual ℝ E (g_bar x)) atTop Set.univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x₀ _
    let k : ℕ := ⌊‖x₀‖⌋₊
    refine ⟨Metric.ball (0 : E) ((k : ℝ) + 1), ?_, ?_⟩
    · rw [nhdsWithin_univ]
      exact Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x₀‖)
    · filter_upwards [(Metric.tendsto_nhds.mp (hfg_tend k)) ε hε] with m hm x hx
      let xK : K k := ⟨x, Metric.ball_subset_closedBall hx⟩
      rw [← toDual_gradient, (toDual ℝ E).isometry.dist_eq,
        ← tendsto_nhds_unique (hg_pt k xK) (hg_bar_pt x), dist_comm]
      exact lt_of_le_of_lt
        (BoundedContinuousFunction.dist_coe_le_dist (f := fg k (φ m)) (g := (G_lim k).val) xK) hm
  have hhas_fd : ∀ x : E, HasFDerivAt u_bar (toDual ℝ E (g_bar x)) x := fun x ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hfderiv_loc
      (fun m z _ ↦ ((hu (φ m)).differentiable z).hasFDerivAt) (fun z _ ↦ hu_bar_pt z) (mem_univ x)
  have hu_bar_lip : HasOneLipGrad u_bar := by
    rw [hasOneLipGrad_iff_fderiv]
    refine ⟨fun x ↦ (hhas_fd x).differentiableAt, ?_⟩
    rw [← toDual_comp_gradient, gradient_eq fun x ↦ hasGradientAt_iff_hasFDerivAt.mpr (hhas_fd x),
      (toDual ℝ E).isometry.lipschitzWith_iff 1]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact le_of_tendsto (((hg_bar_pt x).sub (hg_bar_pt y)).norm)
      (Eventually.of_forall fun m ↦ (hu (φ m)).norm_gradient_sub_le x y)
  have hint_tend : ∀ {η : Measure E} [IsProbabilityMeasure η], MemLp id 2 η →
      Tendsto (fun m ↦ ∫ x, u (φ m) x ∂η) atTop (𝓝 (∫ x, u_bar x ∂η)) := fun {η} _ hη ↦
    tendsto_integral_of_dominated_convergence (fun x : E ↦ ‖x‖ ^ 2 / 2)
      (fun m ↦ (hu (φ m)).1.continuous.aestronglyMeasurable)
      ((hη.integrable_norm_pow (by norm_num)).div_const 2)
      (fun m ↦ ae_of_all η fun x ↦ by rw [Real.norm_eq_abs]; exact hu_abs (φ m) x)
      (ae_of_all η hu_bar_pt)
  have hlo_tend : Tendsto (fun m : ℕ ↦ Z - min (Z / 2) (((φ m : ℝ) + 1)⁻¹)) atTop (𝓝 Z) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hsub : Tendsto (fun m : ℕ ↦ Z - min (Z / 2) (((φ m : ℝ) + 1)⁻¹)) atTop (𝓝 (Z - 0)) :=
      (tendsto_const_nhds (x := Z)).sub
        (by simpa [min_eq_right (half_pos hZ_pos).le] using
          (tendsto_const_nhds (x := Z / 2)).min hinv)
    rwa [sub_zero] at hsub
  exact ⟨u_bar, hu_bar_lip, tendsto_nhds_unique ((hint_tend hν).sub (hint_tend hμ))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend tendsto_const_nhds
      (fun m ↦ ((hu_all (φ m)).2.2.2).le)
      (fun m ↦ integral_sub_le_zolotarev2Dist (hu (φ m)) hfin))⟩

/-- Sharpness witness: distinct Dirac measures have infinite `zolotarev2EDist`. -/
theorem zolotarev2EDist_dirac_ne_eq_top {x y : E} (hxy : x ≠ y) :
    zolotarev2EDist (Measure.dirac x) (Measure.dirac y) = ⊤ := by
  refine zolotarev2EDist_eq_top_of_measureMean_ne (integrable_dirac (by simp))
    (integrable_dirac (by simp)) ?_
  simpa [measureMean_dirac] using hxy

/-- Positive non-vacuity witness: on any nontrivial finite-dimensional real inner product space,
there exist distinct equal-mean probability measures with finite, strictly positive
`zolotarev2Dist`. -/
theorem exists_ne_zolotarev2Dist_pos [Nontrivial E] :
    ∃ μ ν : Measure E, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      measureMean μ = measureMean ν ∧ zolotarev2EDist μ ν ≠ ⊤ ∧ 0 < zolotarev2Dist μ ν := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let μ : Measure E := Measure.dirac 0
  let ν : Measure E := (2 : ℝ≥0∞)⁻¹ • Measure.dirac v + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hmem_dirac : ∀ a : E, MemLp (id : E → E) 2 (Measure.dirac a) := fun a ↦
    MemLp.of_bound measurable_id.aestronglyMeasurable ‖a‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  have hμ_lp : MemLp (id : E → E) 2 μ := hmem_dirac 0
  have hν_lp : MemLp (id : E → E) 2 ν :=
    ((hmem_dirac v).smul_measure (by simp)).add_measure ((hmem_dirac (-v)).smul_measure (by simp))
  have hν_int : Integrable (id : E → E) ν := hν_lp.integrable one_le_two
  have hν_mean : measureMean ν = 0 := by
    rw [measureMean_def,
      integral_add_measure ((integrable_dirac (f := fun x : E ↦ x) (by simp)).smul_measure
        (by simp))
        ((integrable_dirac (f := fun x : E ↦ x) (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, smul_neg]
  have hmean : measureMean μ = measureMean ν := by rw [measureMean_dirac, hν_mean]
  have hcx : ProbabilityTheory.ConvexOrder μ ν :=
    ProbabilityTheory.convexOrder_dirac_of_integral_id_eq
      (ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_int⟩)
      (by simpa [measureMean_def] using hν_mean)
  have hvar_μ : measureVariance μ = 0 := measureVariance_dirac 0
  have hvar_ν : measureVariance ν = ‖v‖ ^ 2 := by
    rw [measureVariance_def, hν_mean]
    simp_rw [sub_zero]
    rw [integral_add_measure ((integrable_dirac (f := fun x : E ↦ ‖x‖ ^ 2) (by simp)).smul_measure
          (by simp))
        ((integrable_dirac (f := fun x : E ↦ ‖x‖ ^ 2) (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      norm_neg, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hge := zolotarev2Dist_ge_half_variance_sub_of_convexOrder hcx hμ_lp hν_lp
  rw [hvar_μ, hvar_ν, sub_zero] at hge
  have hpos : 0 < zolotarev2Dist μ ν :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) two_pos) hge
  have hne : μ ≠ ν := fun heq ↦ by
    have hval := congrArg (fun η : Measure E ↦ η ({0} : Set E)) heq
    simp only [μ, ν, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : E)), smul_eq_mul] at hval
    rw [Set.indicator_of_mem (Set.mem_singleton (0 : E)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hv),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦ hv (neg_eq_zero.mp h))]
      at hval
    simp at hval
  exact ⟨μ, ν, inferInstance, hν_prob, hne, hmean,
    zolotarev2EDist_ne_top_of_measureMean_eq hμ_lp hν_lp hmean, hpos⟩

end Zolotarev2DistBorel

end MeasureTheory
