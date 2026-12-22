module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import PaperLib.Analysis.Asymptotics.GevreyBorel.DirectionalBorel
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Borel Discs, Ray Tubes, Directional Laplace Transforms, and Uniform Gevrey-1 Expansions

This module develops the complex geometric domains, directional Laplace transform, and uniform
Gevrey-$1$ asymptotic expansion framework underlying the complex Nevanlinna--Sokal theory in
Banach spaces:

1. **Complex Borel discs and ray tubes**: `Asymptotics.borelDisc` and `Asymptotics.rayTube`, with
   membership characterizations, rotation invariance, openness, convexity, preconnectedness,
   monotonicity, norm bounds, and inclusions relative to `Asymptotics.laplaceHalfPlane` and
   `Asymptotics.borelStrip`.
2. **Directional Laplace transform**: `Asymptotics.laplaceTransformDir` with evaluation,
   rotation covariance, linearity, integrability, holomorphy
   (`Asymptotics.differentiableOn_laplaceTransformDir`),
   joint parametric holomorphy (`Asymptotics.differentiableOn_laplaceTransformDir_prod`),
   parametric differentiation (`Asymptotics.hasDerivAt_laplaceTransformDir_param`), and
   integration by parts (`Asymptotics.laplaceTransformDir_deriv`).
3. **Uniform complex Gevrey-$1$ asymptotic expansions**: `Asymptotics.HasUniformGevrey1On` and
   `Asymptotics.HasUniformGevrey1BoundOn`, with monotonicity, linear closure, shift-by-$z$,
   continuous linear operator pushforward, rotation invariance, coefficient uniqueness on sets
   accumulating at $0$, and sharp factorial coefficient bounds on `Asymptotics.borelDisc`.

## Main declarations

- `Asymptotics.borelDisc`, `Asymptotics.borelDisc_def`, `Asymptotics.mem_borelDisc_iff`,
  `Asymptotics.isOpen_borelDisc`, `Asymptotics.isPreconnected_borelDisc`,
  `Asymptotics.borelDisc_zero_eq_ball`, `Asymptotics.borelDisc_eq_ball`,
  `Asymptotics.re_mul_exp_neg_pos_of_mem_borelDisc`, `Asymptotics.re_pos_of_mem_borelDisc_zero`,
  `Asymptotics.ofReal_mem_borelDisc_zero`, `Asymptotics.norm_lt_of_mem_borelDisc`.
- `Asymptotics.rayTube`, `Asymptotics.rayTube_def`, `Asymptotics.mem_rayTube_iff`,
  `Asymptotics.rayTube_eq_iUnion_ball`, `Asymptotics.isOpen_rayTube`, `Asymptotics.convex_rayTube`,
  `Asymptotics.ball_ray_subset_rayTube`, `Asymptotics.closedBall_subset_rayTube_of_mem`,
  `Asymptotics.halfStrip_subset_rayTube_zero`, `Asymptotics.borelStrip_subset_rayTube_zero`,
  `Asymptotics.mem_rayTube_zero_iff_norm_sub_proj_lt`,
  `Asymptotics.norm_sub_proj_lt_of_mem_rayTube_zero`.
- `Asymptotics.laplaceTransformDir`, `Asymptotics.laplaceTransformDir_def`,
  `Asymptotics.laplaceTransformDir_apply`, `Asymptotics.integrableOn_laplaceTransformDir`,
  `Asymptotics.differentiableOn_laplaceTransformDir`,
  `Asymptotics.differentiableOn_laplaceTransformDir_prod`,
  `Asymptotics.hasDerivAt_laplaceTransformDir_param`, `Asymptotics.laplaceTransformDir_deriv`.
- `Asymptotics.HasUniformGevrey1On`, `Asymptotics.hasUniformGevrey1On_def`,
  `Asymptotics.hasUniformGevrey1On_iff`, `Asymptotics.HasUniformGevrey1On.unique_coeff`,
  `Asymptotics.HasUniformGevrey1On.of_ge_order`, `Asymptotics.HasUniformGevrey1BoundOn`,
  `Asymptotics.hasUniformGevrey1BoundOn_def`, `Asymptotics.hasUniformGevrey1BoundOn_iff`,
  `Asymptotics.hasUniformGevrey1On_iff_exists_bound`,
  `Asymptotics.HasUniformGevrey1BoundOn.hasUniformGevrey1On`,
  `Asymptotics.HasUniformGevrey1BoundOn.norm_coeff_le_of_borelDisc`.

## References

* É. Borel, *Mémoire sur les séries divergentes*, Ann. Sci. Éc. Norm. Supér. (3) **16** (1899),
  DOI `10.24033/asens.463`.
* G. N. Watson, *A theory of asymptotic series*, Philos. Trans. R. Soc. Lond. Ser. A **211**
  (1912), DOI `10.1098/rsta.1912.0007`.
* A. D. Sokal, *An improvement of Watson's theorem on Borel summability*, J. Math. Phys. **21**
  (1980), DOI `10.1063/1.524408`.
* W. Balser, *From Divergent Power Series to Analytic Functions*, Springer, 1994,
  DOI `10.1007/bfb0073564`.
* O. Costin, *Asymptotics and Borel Summability*, Chapman & Hall/CRC, 2008,
  DOI `10.1201/9781420070323`.
-/

public section

open Filter Finset MeasureTheory Metric Set Real
open scoped Topology BigOperators

namespace Asymptotics

/-! ### Complex Borel Discs and Ray Tubes -/

section GeometricDomains

/-- The complex Borel disc of direction $\theta$ and diameter $R$,
$\{z \in \mathbb{C} \mid z \neq 0 \text{ and } R^{-1} < \mathrm{Re}(e^{i\theta} / z)\}$. -/
def borelDisc (θ R : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ (1 / R) < (Complex.exp ((θ : ℂ) * Complex.I) / z).re}

/-- Definitional unfolding of `borelDisc`. -/
lemma borelDisc_def :
    borelDisc = fun θ R : ℝ ↦
      {z : ℂ | z ≠ 0 ∧ (1 / R) < (Complex.exp ((θ : ℂ) * Complex.I) / z).re} := by
  rfl

/-- Membership characterization for `borelDisc θ R`. -/
@[simp, grind =]
lemma mem_borelDisc_iff {θ R : ℝ} {z : ℂ} :
    z ∈ borelDisc θ R ↔ z ≠ 0 ∧ (1 / R) < (Complex.exp ((θ : ℂ) * Complex.I) / z).re := by
  rfl

/-- At angle $\theta = 0$, `borelDisc 0 R` coincides with `laplaceHalfPlane (1 / R)`. -/
lemma borelDisc_zero_eq_laplaceHalfPlane (R : ℝ) :
    borelDisc 0 R = laplaceHalfPlane (1 / R) := by
  ext z; simp [one_div]

/-- Rotation invariance of `borelDisc`: $z \in \mathrm{borelDisc}\,\theta\,R$ iff
$e^{-i\theta} z \in \mathrm{borelDisc}\,0\,R$. -/
lemma mem_borelDisc_rotate_iff {θ R : ℝ} {z : ℂ} :
    z ∈ borelDisc θ R ↔ Complex.exp (-((θ : ℂ) * Complex.I)) * z ∈ borelDisc 0 R := by
  have h : (1 : ℂ) / (Complex.exp (-((θ : ℂ) * Complex.I)) * z) =
      Complex.exp ((θ : ℂ) * Complex.I) / z := by
    rw [div_mul_eq_div_div, one_div, Complex.exp_neg, inv_inv, div_eq_mul_inv]
  simp only [mem_borelDisc_iff, Complex.ofReal_zero, zero_mul, Complex.exp_zero, h,
    mul_ne_zero_iff]
  exact ⟨fun ⟨hz, hre⟩ ↦ ⟨⟨Complex.exp_ne_zero _, hz⟩, hre⟩, fun ⟨⟨_, hz⟩, hre⟩ ↦ ⟨hz, hre⟩⟩

/-- `borelDisc θ R` is open in $\mathbb{C}$. -/
theorem isOpen_borelDisc (θ R : ℝ) : IsOpen (borelDisc θ R) := by
  have hEq : borelDisc θ R =
      (fun z : ℂ ↦ Complex.exp (-((θ : ℂ) * Complex.I)) * z) ⁻¹' laplaceHalfPlane (1 / R) := by
    ext z; rw [Set.mem_preimage, ← borelDisc_zero_eq_laplaceHalfPlane, mem_borelDisc_rotate_iff]
  rw [hEq]
  exact (isOpen_laplaceHalfPlane (1 / R)).preimage (continuous_const.mul continuous_id)

/-- `borelDisc θ R` is preconnected. -/
theorem isPreconnected_borelDisc (θ R : ℝ) : IsPreconnected (borelDisc θ R) := by
  have himg : (fun w : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * w) '' laplaceHalfPlane (1 / R) =
      borelDisc θ R := by
    ext z
    simp only [mem_image, ← borelDisc_zero_eq_laplaceHalfPlane]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_borelDisc_rotate_iff, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul]
      exact hw
    · intro hz
      refine ⟨Complex.exp (-((θ : ℂ) * Complex.I)) * z, mem_borelDisc_rotate_iff.mp hz, ?_⟩
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [← himg]
  exact (isPreconnected_laplaceHalfPlane (1 / R)).image _
    (continuous_const.mul continuous_id).continuousOn

/-- Monotonicity of `borelDisc` in the diameter $R > 0$. -/
lemma borelDisc_mono {θ R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (h : R₁ ≤ R₂) :
    borelDisc θ R₁ ⊆ borelDisc θ R₂ := fun _ hz ↦
  ⟨hz.1, (one_div_le_one_div_of_le hR₁ h).trans_lt hz.2⟩

/-- For $0 < r < R$, the ray point $r e^{i\theta}$ belongs to `borelDisc θ R`. -/
lemma ofReal_mul_exp_mem_borelDisc {θ R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ borelDisc θ R := by
  rw [mem_borelDisc_rotate_iff, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, mem_borelDisc_iff]
  refine ⟨Complex.ofReal_ne_zero.mpr hr.ne', ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_div, ← Complex.ofReal_inv,
    Complex.ofReal_re]
  exact inv_strictAnti₀ hr hrR

/-- Every point $z \in \mathrm{borelDisc}\,\theta\,R$ (with $R > 0$) satisfies $\|z\| < R$. -/
lemma norm_lt_of_mem_borelDisc {θ R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ borelDisc θ R) :
    ‖z‖ < R := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have hre_le : (Complex.exp ((θ : ℂ) * Complex.I) / z).re ≤ ‖z‖⁻¹ := by
    calc (Complex.exp ((θ : ℂ) * Complex.I) / z).re
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) / z‖ := Complex.re_le_norm _
      _ = ‖Complex.exp ((θ : ℂ) * Complex.I)‖ / ‖z‖ := norm_div _ _
      _ = ‖z‖⁻¹ := by rw [Complex.norm_exp_ofReal_mul_I, one_div]
  have hinv_lt : R⁻¹ < ‖z‖⁻¹ := by simpa [one_div] using hz.2.trans_le hre_le
  exact inv_lt_inv₀ hR hz0 |>.mp hinv_lt

/-- At angle $\theta = 0$ and diameter $R > 0$, `borelDisc 0 R` equals the open Euclidean disc
$B(R / 2, R / 2)$. -/
theorem borelDisc_zero_eq_ball {R : ℝ} (hR : 0 < R) :
    borelDisc 0 R = Metric.ball ((R / 2 : ℝ) : ℂ) (R / 2) := by
  ext z; rw [borelDisc_zero_eq_laplaceHalfPlane, mem_laplaceHalfPlane_iff, Metric.mem_ball,
    Complex.dist_eq, one_div]
  have hsq : ‖z - ((R / 2 : ℝ) : ℂ)‖ < R / 2 ↔ ‖z - ((R / 2 : ℝ) : ℂ)‖ ^ 2 < (R / 2) ^ 2 :=
    ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h ↦ by nlinarith [norm_nonneg (z - ((R / 2 : ℝ) : ℂ)), half_pos hR]⟩
  rw [hsq, Complex.sq_norm, show Complex.normSq (z - ((R / 2 : ℝ) : ℂ)) =
      Complex.normSq z - R * z.re + (R / 2) ^ 2 by simp [Complex.normSq_apply]; ring]
  exact ⟨fun ⟨hz0, hre⟩ ↦ by
      rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr hz0), inv_mul_lt_iff₀' hR] at hre
      linarith,
    fun hlt ↦ let hz0 : z ≠ 0 := fun h0 ↦ by subst h0; simp at hlt
      ⟨hz0, by rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr hz0),
        inv_mul_lt_iff₀' hR]; linarith⟩⟩

/-- For $R > 0$, `borelDisc θ R` coincides with $B(\frac{R}{2} e^{i\theta}, \frac{R}{2})$. -/
theorem borelDisc_eq_ball {θ R : ℝ} (hR : 0 < R) :
    borelDisc θ R = Metric.ball ((R / 2 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) (R / 2) := by
  ext z; rw [mem_borelDisc_rotate_iff, borelDisc_zero_eq_ball hR, Metric.mem_ball,
    Metric.mem_ball, Complex.dist_eq, Complex.dist_eq]
  have hdiff : Complex.exp (-((θ : ℂ) * Complex.I)) * z - ((R / 2 : ℝ) : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) *
        (z - (R / 2 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [mul_sub, mul_left_comm _ ((R / 2 : ℝ) : ℂ), ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  have hnorm : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hdiff, norm_mul, hnorm, one_mul]

/-- Every $z \in \mathrm{borelDisc}\,\theta\,R$ ($R > 0$) satisfies
$\mathrm{Re}(e^{-i\theta} z) > 0$. -/
lemma re_mul_exp_neg_pos_of_mem_borelDisc {θ R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ borelDisc θ R) : 0 < (Complex.exp (-((θ : ℂ) * Complex.I)) * z).re := by
  have hw := borelDisc_zero_eq_laplaceHalfPlane R ▸ mem_borelDisc_rotate_iff.mp hz
  have hp : 0 < ((Complex.exp (-((θ : ℂ) * Complex.I)) * z)⁻¹).re := (one_div_pos.mpr hR).trans hw.2
  rw [Complex.inv_re] at hp; exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hw.1)).mp hp

/-- Every point $z \in \mathrm{borelDisc}\,0\,R$ ($R > 0$) has strictly positive real part. -/
lemma re_pos_of_mem_borelDisc_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ borelDisc 0 R) :
    0 < z.re := by
  simpa using re_mul_exp_neg_pos_of_mem_borelDisc (θ := 0) hR hz

/-- Every real $x \in (0, R)$ belongs to `borelDisc 0 R`. -/
lemma ofReal_mem_borelDisc_zero {R x : ℝ} (hx0 : 0 < x) (hxR : x < R) :
    (x : ℂ) ∈ borelDisc 0 R := by
  simpa using ofReal_mul_exp_mem_borelDisc (θ := 0) hx0 hxR

/-- For $R > 0$, `borelDisc θ R` is contained in `Metric.ball 0 R`. -/
lemma borelDisc_subset_ball {θ R : ℝ} (hR : 0 < R) :
    borelDisc θ R ⊆ Metric.ball (0 : ℂ) R := fun _ hz ↦ by
  simpa [Metric.mem_ball, dist_zero_right] using norm_lt_of_mem_borelDisc hR hz

/-- For $R > 0$, $0$ lies in the closure of `borelDisc θ R`. -/
lemma zero_mem_closure_borelDisc {θ R : ℝ} (hR : 0 < R) :
    (0 : ℂ) ∈ closure (borelDisc θ R) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r : ℝ := min (ε / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  refine ⟨(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), ofReal_mul_exp_mem_borelDisc hr hrR, ?_⟩
  rw [dist_zero_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- The open $\varepsilon$-tube around the directional ray $\{t e^{i\theta} : t \ge 0\}$. -/
def rayTube (θ ε : ℝ) : Set ℂ :=
  {ξ : ℂ | ∃ t : ℝ, 0 ≤ t ∧ ‖ξ - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < ε}

/-- Definitional unfolding of `rayTube`. -/
lemma rayTube_def :
    rayTube = fun θ ε : ℝ ↦
      {ξ : ℂ | ∃ t : ℝ, 0 ≤ t ∧ ‖ξ - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < ε} := by
  rfl

/-- Membership characterization for `rayTube θ ε`. -/
@[simp, grind =]
lemma mem_rayTube_iff {θ ε : ℝ} {ξ : ℂ} :
    ξ ∈ rayTube θ ε ↔
      ∃ t : ℝ, 0 ≤ t ∧ ‖ξ - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < ε := by
  rfl

/-- Representation of `rayTube θ ε` as the union of open disks $B(t e^{i\theta}, \varepsilon)$
over $t \in [0, \infty)$. -/
theorem rayTube_eq_iUnion_ball (θ ε : ℝ) :
    rayTube θ ε =
      ⋃ t ∈ Ici (0 : ℝ), Metric.ball ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ε := by
  ext ξ; simp [mem_rayTube_iff, Metric.mem_ball, dist_eq_norm]

/-- Rotation invariance of `rayTube`: $\xi \in \mathrm{rayTube}\,\theta\,\varepsilon$ iff
$e^{-i\theta}\xi \in \mathrm{rayTube}\,0\,\varepsilon$. -/
lemma mem_rayTube_rotate_iff {θ ε : ℝ} {ξ : ℂ} :
    ξ ∈ rayTube θ ε ↔ Complex.exp (-((θ : ℂ) * Complex.I)) * ξ ∈ rayTube 0 ε := by
  simp only [mem_rayTube_iff, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have h1 : Complex.exp (-((θ : ℂ) * Complex.I)) * ξ - (t : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) *
        (ξ - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [mul_sub, mul_left_comm (Complex.exp (-((θ : ℂ) * Complex.I))) (t : ℂ),
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hnorm : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [h1, norm_mul, hnorm, one_mul]

/-- `rayTube θ ε` is open in $\mathbb{C}$ as a union of open balls. -/
theorem isOpen_rayTube (θ ε : ℝ) : IsOpen (rayTube θ ε) := by
  rw [rayTube_eq_iUnion_ball]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- `rayTube θ ε` is real-convex. -/
theorem convex_rayTube (θ ε : ℝ) : Convex ℝ (rayTube θ ε) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  obtain ⟨t₁, ht₁, h₁⟩ := hξ₁
  obtain ⟨t₂, ht₂, h₂⟩ := hξ₂
  refine ⟨a * t₁ + b * t₂, by positivity, ?_⟩
  have hsplit : (a • ξ₁ + b • ξ₂) - ((a * t₁ + b * t₂ : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I) =
      a • (ξ₁ - (t₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      b • (ξ₂ - (t₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hsplit]
  calc ‖a • (ξ₁ - (t₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          b • (ξ₂ - (t₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ ‖a • (ξ₁ - (t₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
          ‖b • (ξ₂ - (t₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = a * ‖ξ₁ - (t₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ +
          b * ‖ξ₂ - (t₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * ε + b * ε := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; linarith
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; linarith
          · exact add_lt_add (mul_lt_mul_of_pos_left h₁ ha') (mul_lt_mul_of_pos_left h₂ hb')
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- `rayTube θ ε` is preconnected. -/
theorem isPreconnected_rayTube (θ ε : ℝ) : IsPreconnected (rayTube θ ε) :=
  (convex_rayTube θ ε).isPreconnected

/-- Every disk $B(t e^{i\theta}, \varepsilon)$ centered on the ray ($t \ge 0$) lies in
`rayTube θ ε`. -/
lemma ball_ray_subset_rayTube {θ ε t : ℝ} (ht : 0 ≤ t) :
    Metric.ball ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ε ⊆ rayTube θ ε :=
  fun _ hξ ↦ ⟨t, ht, by simpa [Metric.mem_ball, dist_eq_norm] using hξ⟩

/-- The origin belongs to `rayTube θ ε` whenever $\varepsilon > 0$. -/
lemma zero_mem_rayTube {θ ε : ℝ} (hε : 0 < ε) : (0 : ℂ) ∈ rayTube θ ε :=
  ⟨0, le_rfl, by simpa using hε⟩

/-- Every ray point $t e^{i\theta}$ ($t \ge 0$) belongs to `rayTube θ ε` whenever
$\varepsilon > 0$. -/
lemma ray_mem_rayTube {θ ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ rayTube θ ε :=
  ⟨t, ht, by simpa using hε⟩

/-- The open ball $B(0, \varepsilon)$ is contained in `rayTube θ ε`. -/
lemma ball_subset_rayTube (θ ε : ℝ) : Metric.ball (0 : ℂ) ε ⊆ rayTube θ ε := by
  intro ξ hξ
  exact ⟨0, le_rfl, by simpa [Metric.mem_ball, dist_eq_norm] using hξ⟩

/-- Monotonicity of `rayTube` in $\varepsilon$. -/
lemma rayTube_mono {θ ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : rayTube θ ε₁ ⊆ rayTube θ ε₂ :=
  fun _ ⟨t, ht, hlt⟩ ↦ ⟨t, ht, hlt.trans_le h⟩

/-- If $\xi \in \mathrm{rayTube}\,\theta\,\varepsilon'$, then the closed disk
$\overline{B}(\xi, \varepsilon - \varepsilon')$ is contained in `rayTube θ ε`. -/
lemma closedBall_subset_rayTube_of_mem {θ ε' ε : ℝ} {ξ : ℂ} (hξ : ξ ∈ rayTube θ ε') :
    Metric.closedBall ξ (ε - ε') ⊆ rayTube θ ε := by
  rcases hξ with ⟨t, ht, hξt⟩; intro u hu; rw [Metric.mem_closedBall, dist_eq_norm] at hu
  refine ⟨t, ht, ?_⟩
  calc ‖u - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      = ‖(u - ξ) + (ξ - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by abel_nf
    _ ≤ ‖u - ξ‖ + ‖ξ - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ < (ε - ε') + ε' := add_lt_add_of_le_of_lt hu hξt
    _ = ε := sub_add_cancel ε ε'

/-- Sum of points in two ray tubes lies in the summed-radius ray tube. -/
lemma add_mem_rayTube_of_mem_rayTube {θ r₁ r₂ : ℝ} {ξ ζ : ℂ}
    (hξ : ξ ∈ rayTube θ r₁) (hζ : ζ ∈ rayTube θ r₂) :
    ξ + ζ ∈ rayTube θ (r₁ + r₂) := by
  obtain ⟨t₁, ht₁, h₁⟩ := hξ
  obtain ⟨t₂, ht₂, h₂⟩ := hζ
  refine ⟨t₁ + t₂, by positivity, ?_⟩
  have hsplit : (ξ + ζ) - ((t₁ + t₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (ξ - (t₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      (ζ - (t₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    push_cast; ring
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)

/-- Scaling a point in `rayTube θ ε` by $c \in [0, 1]$ remains in `rayTube θ ε`. -/
lemma smul_mem_rayTube {θ ε c : ℝ} (hε : 0 < ε) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ξ : ℂ}
    (hξ : ξ ∈ rayTube θ ε) : (c : ℂ) * ξ ∈ rayTube θ ε := by
  have h := (convex_rayTube θ ε) (zero_mem_rayTube hε) hξ (sub_nonneg.mpr hc₁) hc₀ (by ring)
  simpa [Complex.real_smul] using h

/-- The zero-angle ray tube `rayTube 0 ε` is contained in `borelStrip ε`. -/
lemma rayTube_zero_subset_borelStrip (ε : ℝ) : rayTube 0 ε ⊆ borelStrip ε := by
  rintro ξ ⟨t, ht, hlt⟩
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hlt
  have hre : |ξ.re - t| < ε := by
    simpa using (Complex.abs_re_le_norm (ξ - (t : ℂ))).trans_lt hlt
  have him : |ξ.im| < ε := by
    simpa using (Complex.abs_im_le_norm (ξ - (t : ℂ))).trans_lt hlt
  exact ⟨by linarith [(abs_lt.mp hre).1], him⟩

/-- The half-width Borel strip `borelStrip (ε / 2)` is contained in `rayTube 0 ε`. -/
lemma borelStrip_half_subset_rayTube_zero (ε : ℝ) : borelStrip (ε / 2) ⊆ rayTube 0 ε := by
  intro ξ hξ
  refine ⟨max ξ.re 0, le_max_right _ _, ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hre_bound : |ξ.re - max ξ.re 0| < ε / 2 := by
    rcases le_total ξ.re 0 with h | h
    · rw [max_eq_right h, sub_zero, abs_of_nonpos h]
      linarith [hξ.1]
    · rw [max_eq_left h, sub_self, abs_zero]
      linarith [abs_nonneg ξ.im, hξ.2]
  have hsum : ‖ξ - ((max ξ.re 0 : ℝ) : ℂ)‖ ≤ |ξ.re - max ξ.re 0| + |ξ.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (ξ - ((max ξ.re 0 : ℝ) : ℂ))
    simpa using h1
  linarith [hξ.2]

/-- The right half-strip $\{t \in \mathbb{C} \mid 0 \le \mathrm{Re}\, t \text{ and }
|\mathrm{Im}\, t| < \varepsilon\}$ is contained in `rayTube 0 ε`. -/
theorem halfStrip_subset_rayTube_zero (ε : ℝ) :
    {t : ℂ | 0 ≤ t.re ∧ |t.im| < ε} ⊆ rayTube 0 ε := fun t ⟨hre, him⟩ ↦ ⟨t.re, hre, by
  simpa [show t - (t.re : ℂ) = (t.im : ℂ) * Complex.I by apply Complex.ext <;> simp] using him⟩

/-- For $0 < \delta$ and $\sqrt{2}\,\delta \le \varepsilon$, `borelStrip δ ⊆ rayTube 0 ε`. -/
theorem borelStrip_subset_rayTube_zero {δ ε : ℝ} (hδ0 : 0 < δ) (h : Real.sqrt 2 * δ ≤ ε) :
    borelStrip δ ⊆ rayTube 0 ε := by
  intro t ht; rw [mem_borelStrip_iff] at ht
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  rcases le_or_gt 0 t.re with hre | hre
  · exact halfStrip_subset_rayTube_zero ε ⟨hre, ht.2.trans (by nlinarith)⟩
  · refine ⟨0, le_rfl, ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero]
    have : t.re ^ 2 < δ ^ 2 := by nlinarith [ht.1]
    have : t.im ^ 2 < δ ^ 2 := by nlinarith [abs_lt.mp ht.2]
    have : 2 * δ ^ 2 ≤ ε ^ 2 := by
      simpa [mul_pow, Real.sq_sqrt zero_le_two] using pow_le_pow_left₀ (by positivity) h 2
    have : ‖t‖ ^ 2 < ε ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; linarith
    nlinarith [norm_nonneg t, show 0 < ε by nlinarith]

private lemma norm_sub_max_re_zero_le (ξ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖ξ - ((max ξ.re 0 : ℝ) : ℂ)‖ ≤ ‖ξ - (t : ℂ)‖ := by
  have hsq : ‖ξ - ((max ξ.re 0 : ℝ) : ℂ)‖ ^ 2 ≤ ‖ξ - (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rcases le_total ξ.re 0 with h | h
    · rw [max_eq_right h, sub_zero]; nlinarith
    · rw [max_eq_left h, sub_self, zero_mul, zero_add]; nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Closest-point characterization of `rayTube 0 ε`: $\xi \in \mathrm{rayTube}\,0\,\varepsilon$
iff $\|\xi - \max(\mathrm{Re}\,\xi, 0)\| < \varepsilon$. -/
theorem mem_rayTube_zero_iff_norm_sub_proj_lt {ε : ℝ} {ξ : ℂ} :
    ξ ∈ rayTube 0 ε ↔ ‖ξ - ((max ξ.re 0 : ℝ) : ℂ)‖ < ε :=
  ⟨fun ⟨_, ht, hlt⟩ ↦ (norm_sub_max_re_zero_le ξ ht).trans_lt (by simpa using hlt),
    fun h ↦ ⟨max ξ.re 0, le_max_right _ _, by simpa using h⟩⟩

/-- Orthogonal projection $\max(\mathrm{Re}\,\xi, 0)$ realizes minimal distance from $\xi$ to
$[0, \infty)$; in particular any $\xi \in \mathrm{rayTube}\,0\,\varepsilon$ has distance
$< \varepsilon$ to $\max(\mathrm{Re}\,\xi, 0)$. -/
lemma norm_sub_proj_lt_of_mem_rayTube_zero {ε : ℝ} {ξ : ℂ} (hξ : ξ ∈ rayTube 0 ε) :
    ‖ξ - ((max ξ.re 0 : ℝ) : ℂ)‖ < ε :=
  mem_rayTube_zero_iff_norm_sub_proj_lt.mp hξ

end GeometricDomains

/-! ### Directional Laplace Transform -/

section DirectionalLaplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The directional Laplace transform along angle $\theta$,
$(\mathcal{L}_\theta \varphi)(z) = e^{i\theta} \int_0^\infty
e^{-t e^{i\theta} / z}\,\varphi(t e^{i\theta})\,dt$. -/
noncomputable def laplaceTransformDir (θ : ℝ) (φ : ℂ → E) (z : ℂ) : E :=
  Complex.exp ((θ : ℂ) * Complex.I) •
    ∫ t in Ioi (0 : ℝ),
      Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
        φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `laplaceTransformDir`. -/
lemma laplaceTransformDir_def :
    laplaceTransformDir (E := E) = fun (θ : ℝ) (φ : ℂ → E) (z : ℂ) ↦
      Complex.exp ((θ : ℂ) * Complex.I) •
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
            φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rfl

/-- Evaluation formula for `laplaceTransformDir θ φ z`. -/
@[simp, grind =]
lemma laplaceTransformDir_apply (θ : ℝ) (φ : ℂ → E) (z : ℂ) :
    laplaceTransformDir θ φ z =
      Complex.exp ((θ : ℂ) * Complex.I) •
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
            φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rfl

/-- At angle $\theta = 0$, `laplaceTransformDir` reduces to the positive-real Laplace integral. -/
lemma laplaceTransformDir_zero (φ : ℂ → E) (z : ℂ) :
    laplaceTransformDir 0 φ z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) / z)) • φ (t : ℂ) := by
  simp [laplaceTransformDir_apply]

/-- Relation between `laplaceTransformDir` and `directionalBorelSum`: for $z \neq 0$,
`laplaceTransformDir θ φ z = z • directionalBorelSum φ θ z`. -/
lemma laplaceTransformDir_eq_smul_directionalBorelSum (θ : ℝ) (φ : ℂ → E) {z : ℂ} (hz : z ≠ 0) :
    laplaceTransformDir θ φ z = z • directionalBorelSum φ θ z := by
  rw [laplaceTransformDir_apply, directionalBorelSum_apply, smul_smul, mul_div_cancel₀ _ hz]

/-- Rotation formula for `laplaceTransformDir`: rotating the angle $\theta$ reduces to $\theta = 0$
on the rotated function $w \mapsto e^{i\theta} \varphi(e^{i\theta} w)$ at $e^{-i\theta} z$. -/
lemma laplaceTransformDir_rotate (θ : ℝ) (φ : ℂ → E) (z : ℂ) :
    laplaceTransformDir θ φ z =
      laplaceTransformDir 0
        (fun w ↦ Complex.exp ((θ : ℂ) * Complex.I) • φ (Complex.exp ((θ : ℂ) * Complex.I) * w))
        (Complex.exp (-((θ : ℂ) * Complex.I)) * z) := by
  rw [laplaceTransformDir_apply, laplaceTransformDir_zero, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)) (t : ℂ),
    mul_comm (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp _)]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h1 : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z =
      (t : ℂ) / (Complex.exp (-((θ : ℂ) * Complex.I)) * z) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (t : ℂ), Complex.exp_neg, inv_inv,
      mul_div_right_comm]
  rw [h1]

/-- Integrability of the directional Laplace integrand on $(0, \infty)$ when
$L < \mathrm{Re}(e^{i\theta}/z)$. -/
lemma integrableOn_laplaceTransformDir {θ M L : ℝ} {φ : ℂ → E} {z : ℂ}
    (hφ_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (volume.restrict (Ioi 0)))
    (hφ_exp : ∀ t : ℝ, 0 ≤ t →
      ‖φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (L * t))
    (hzL : L < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
        φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Ioi 0) := by
  simpa using integrableOn_directionalBorelSum_integrand hφ_meas hφ_exp hzL

/-- Holomorphy of `laplaceTransformDir θ φ` on `borelDisc θ R` whenever $\varphi$ is measurable
along the ray $t e^{i\theta}$ and bounded by $M e^{L t}$ with $L \le 1 / R$. -/
theorem differentiableOn_laplaceTransformDir {θ R M L : ℝ} {φ : ℂ → E}
    (hφ_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (volume.restrict (Ioi 0)))
    (hφ_exp : ∀ t : ℝ, 0 ≤ t →
      ‖φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (L * t))
    (hLR : L ≤ 1 / R) :
    DifferentiableOn ℂ (laplaceTransformDir θ φ) (borelDisc θ R) := by
  have hsub : borelDisc θ R ⊆
      {z : ℂ | z ≠ 0 ∧ L < (Complex.exp ((θ : ℂ) * Complex.I) / z).re} :=
    fun _ hz ↦ ⟨hz.1, hLR.trans_lt hz.2⟩
  have hd : DifferentiableOn ℂ (fun z ↦ z • directionalBorelSum φ θ z) (borelDisc θ R) :=
    differentiableOn_id.smul
      ((differentiableOn_directionalBorelSum hφ_meas hφ_exp).mono hsub)
  exact hd.congr fun z hz ↦ laplaceTransformDir_eq_smul_directionalBorelSum θ φ hz.1

/-- Joint complex holomorphy of the parametric directional Laplace transform
$(x, z) \mapsto \mathcal{L}_\theta[\varphi(x, \cdot)](z)$ on
$U \times \mathrm{borelDisc}\,\theta\,R$. -/
theorem differentiableOn_laplaceTransformDir_prod [CompleteSpace E]
    {U : Set ℂ} (hU : IsOpen U) {θ R ε M L : ℝ} (hε : 0 < ε) (hLR : L ≤ 1 / R)
    {φ : ℂ × ℂ → E} (hφ : DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε))
    (hφ_exp : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t →
      ‖φ (x, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (L * t)) :
    DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ laplaceTransformDir θ (fun ξ ↦ φ (p.1, ξ)) p.2)
      (U ×ˢ borelDisc θ R) := by
  intro ⟨x₀, z₀⟩ ⟨hx₀, hz₀⟩
  have hz₀0 : z₀ ≠ 0 := hz₀.1
  have hz₀_re : 1 / R < (Complex.exp ((θ : ℂ) * Complex.I) / z₀).re := hz₀.2
  have hM_nonneg : 0 ≤ M := by
    have h0 := (norm_nonneg _).trans (hφ_exp x₀ hx₀ 0 le_rfl)
    simpa using h0
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let uθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let σ : ℝ := (uθ / z₀).re
  let α : ℝ := (σ + 1 / R) / 2
  let rate : ℝ := α - 1 / R
  have hα_gt : 1 / R < α := by dsimp [α]; linarith [hz₀_re]
  have hrate : 0 < rate := sub_pos.mpr hα_gt
  have hL_lt_α : L < α := hLR.trans_lt hα_gt
  have hdecay_pos : 0 < α - L := sub_pos.mpr hL_lt_α
  have hcont_re : ContinuousAt (fun z : ℂ ↦ (uθ / z).re) z₀ :=
    Complex.continuous_re.continuousAt.comp ((continuousAt_const.div continuousAt_id hz₀0))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hcont_re.eventually (Ioi_mem_nhds (show α < σ by dsimp [α]; linarith [hz₀_re])))
  let δ : ℝ := min (δ₁ / 2) (min δ₂ (‖z₀‖ / 2))
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (lt_min hδ₂ (half_pos (norm_pos_iff.mpr hz₀0)))
  have hball₁_sub : ∀ x ∈ Metric.ball x₀ δ, Metric.ball x (δ₁ / 2) ⊆ U := fun x hx y hy ↦
    hball₁ (by
      rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
      calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ < δ₁ / 2 + δ := add_lt_add hy hx
        _ ≤ δ₁ / 2 + δ₁ / 2 := add_le_add_right (min_le_left (δ₁ / 2) _) (δ₁ / 2)
        _ = δ₁ := add_halves δ₁)
  have hball₂_info : ∀ z ∈ Metric.ball z₀ δ,
      z ≠ 0 ∧ ‖z₀‖ / 2 ≤ ‖z‖ ∧ α < (uθ / z).re := by
    intro z hz
    have hz_norm : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzhalf : ‖z - z₀‖ < ‖z₀‖ / 2 :=
      hz_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hz_ge : ‖z₀‖ / 2 ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le z₀ z
      rw [norm_sub_rev] at h1
      linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_pos_iff.mpr hz₀0])
    have hz_mem₂ : z ∈ Metric.ball z₀ δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hz_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨hz0, hz_ge, hball₂ hz_mem₂⟩
  -- Define the integrand `G (x, z) t` and its Fréchet derivative `G' (x, z) t`.
  let e : ℝ → ℂ := fun t ↦ (t : ℂ) * uθ
  let G : (ℂ × ℂ) → ℝ → E := fun p t ↦
    Complex.exp (-(e t / p.2)) • φ (p.1, e t)
  let dxφ : ℂ → ℝ → E := fun x t ↦ fderiv ℂ (fun u ↦ φ (u, e t)) x 1
  let G' : (ℂ × ℂ) → ℝ → ((ℂ × ℂ) →L[ℂ] E) := fun p t ↦
    let Eexp : ℂ := Complex.exp (-(e t / p.2))
    let D₁ : ℂ →L[ℂ] E := Eexp • ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dxφ p.1 t)
    let D₂ : ℂ →L[ℂ] E :=
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((e t / (p.2 ^ 2) * Eexp) • φ (p.1, e t))
    D₁.comp (ContinuousLinearMap.fst ℂ ℂ ℂ) + D₂.comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have he_tube : ∀ t : ℝ, 0 ≤ t → e t ∈ rayTube θ ε := fun t ht ↦ ray_mem_rayTube hε ht
  have hφ_x_diff : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun u ↦ φ (u, e t)) U := by
    intro t ht
    exact hφ.comp (differentiableOn_id.prodMk (differentiableOn_const (e t)))
      fun u hu ↦ ⟨hu, he_tube t ht⟩
  have hdx_bound : ∀ x ∈ Metric.ball x₀ δ, ∀ t : ℝ, 0 ≤ t →
      ‖dxφ x t‖ ≤ (4 * M / δ₁) * Real.exp (L * t) := by
    intro x hx t ht
    have hbd : ∀ y ∈ Metric.ball x (δ₁ / 2), ‖φ (y, e t)‖ ≤ M * Real.exp (L * t) :=
      fun y hy ↦ hφ_exp y (hball₁_sub x hx hy) t ht
    have hfc := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      ((hφ_x_diff t ht).mono (hball₁_sub x hx)) (half_pos hδ₁) hbd
    have h1 : ‖dxφ x t‖ ≤ ‖fderiv ℂ (fun u ↦ φ (u, e t)) x‖ * ‖(1 : ℂ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    simp only [norm_one, mul_one] at h1
    refine h1.trans (hfc.trans_eq ?_)
    ring
  have hG_meas : ∀ᶠ p in 𝓝 (x₀, z₀), AEStronglyMeasurable (G p) (volume.restrict (Ioi 0)) := by
    refine Eventually.mono (Metric.ball_mem_nhds (x₀, z₀) hδ) fun p hp ↦ ?_
    have hp_norm : ‖p - (x₀, z₀)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hp1 : p.1 ∈ U := by
      have hp1_ball : p.1 ∈ Metric.ball x₀ δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using (norm_fst_le (p - (x₀, z₀))).trans_lt hp_norm
      exact hball₁_sub p.1 hp1_ball (Metric.mem_ball_self (half_pos hδ₁))
    have hcont1 : ContinuousOn (fun t : ℝ ↦ Complex.exp (-(e t / p.2))) (Ioi 0) := by
      dsimp [e]; fun_prop
    have hcont2 : ContinuousOn (fun t : ℝ ↦ φ (p.1, e t)) (Ioi 0) :=
      hφ.continuousOn.comp
        ((continuous_const.prodMk
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        fun t ht ↦ ⟨hp1, he_tube t (le_of_lt ht)⟩
    exact (hcont1.smul hcont2).aestronglyMeasurable measurableSet_Ioi
  have hG_int : Integrable (G (x₀, z₀)) (volume.restrict (Ioi 0)) := by
    have hφ_cont : ContinuousOn (fun t : ℝ ↦ φ (x₀, e t)) (Ioi 0) :=
      hφ.continuousOn.comp
        ((continuous_const.prodMk
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        fun t ht ↦ ⟨hx₀, he_tube t (le_of_lt ht)⟩
    exact integrableOn_laplaceTransformDir (φ := fun ξ ↦ φ (x₀, ξ))
      (hφ_cont.aestronglyMeasurable measurableSet_Ioi)
      (hφ_exp x₀ hx₀) (hLR.trans_lt hz₀_re)
  let K_bd : ℝ := (4 * M / δ₁) + (4 / ‖z₀‖ ^ 2) * M
  have hK_bd : 0 ≤ K_bd := by positivity
  let bound : ℝ → ℝ := fun t ↦ K_bd * (1 + t) * Real.exp (-(α - L) * t)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ K_bd * Real.exp (-(α - L) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hdecay_pos) 0).const_mul K_bd
    have h2 : IntegrableOn (fun t : ℝ ↦ K_bd * (t * Real.exp (-(α - L) * t))) (Ioi 0) := by
      have hts := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := α - L)
        zero_lt_two hdecay_pos
      refine IntegrableOn.congr_fun (hts.const_mul K_bd) (fun t _ ↦ ?_) measurableSet_Ioi
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]
    exact IntegrableOn.congr_fun (h1.add h2) (fun t _ ↦ by dsimp [bound]; ring) measurableSet_Ioi
  have hG'_meas : AEStronglyMeasurable (G' (x₀, z₀)) (volume.restrict (Ioi 0)) := by
    have hcont_φ : ContinuousOn (fun t : ℝ ↦ φ (x₀, e t)) (Ioi 0) :=
      hφ.continuousOn.comp
        ((continuous_const.prodMk
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        fun t ht ↦ ⟨hx₀, he_tube t (le_of_lt ht)⟩
    have hcont_dx : ContinuousOn (fun t : ℝ ↦ dxφ x₀ t) (Ioi 0) := by
      let H : ℂ × ℂ → E := fun q ↦ fderiv ℂ φ (q.1, q.2) (1, 0)
      have hH_cont : ContinuousOn H (U ×ˢ rayTube θ ε) := by
        have hφ_an : AnalyticOnNhd ℂ φ (U ×ˢ rayTube θ ε) :=
          hφ.analyticOnNhd_of_finiteDimensional (hU.prod (isOpen_rayTube θ ε))
        have hfderiv_cont : ContinuousOn (fun q : ℂ × ℂ ↦ fderiv ℂ φ q) (U ×ˢ rayTube θ ε) :=
          fun q hq ↦ (hφ_an q hq).fderiv.continuousAt.continuousWithinAt
        exact hfderiv_cont.clm_apply continuousOn_const
      have hcont_H_ray : ContinuousOn (fun t : ℝ ↦ H (x₀, e t)) (Ioi 0) :=
        hH_cont.comp
          ((continuous_const.prodMk
            (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
          fun t ht ↦ ⟨hx₀, he_tube t (le_of_lt ht)⟩
      refine hcont_H_ray.congr fun t ht ↦ ?_
      have hdiff_φ : DifferentiableAt ℂ φ (x₀, e t) :=
        hφ.differentiableAt
          ((hU.prod (isOpen_rayTube θ ε)).mem_nhds ⟨hx₀, he_tube t (le_of_lt ht)⟩)
      have hcomp : HasFDerivAt (fun u : ℂ ↦ φ (u, e t))
          (fderiv ℂ φ (x₀, e t) ∘L ContinuousLinearMap.inl ℂ ℂ ℂ) x₀ :=
        hdiff_φ.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left (𝕜 := ℂ) x₀ (e t))
      dsimp [dxφ, H]
      rw [hcomp.fderiv]
      simp
    have hcont_e : Continuous (fun t : ℝ ↦ Complex.exp (-(e t / z₀))) := by
      dsimp [e]; fun_prop
    have hcont_c : Continuous (fun t : ℝ ↦ (e t / z₀ ^ 2) * Complex.exp (-(e t / z₀))) :=
      ((Complex.continuous_ofReal.mul continuous_const).div_const (z₀ ^ 2)).mul hcont_e
    let L₁ : E →L[ℂ] ((ℂ × ℂ) →L[ℂ] E) :=
      (ContinuousLinearMap.compL ℂ (ℂ × ℂ) ℂ E).flip (ContinuousLinearMap.fst ℂ ℂ ℂ) ∘L
        ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ E) (1 : ℂ →L[ℂ] ℂ))
    let L₂ : E →L[ℂ] ((ℂ × ℂ) →L[ℂ] E) :=
      (ContinuousLinearMap.compL ℂ (ℂ × ℂ) ℂ E).flip (ContinuousLinearMap.snd ℂ ℂ ℂ) ∘L
        ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ E) (1 : ℂ →L[ℂ] ℂ))
    have hG'_eq : G' (x₀, z₀) = fun t : ℝ ↦
        Complex.exp (-(e t / z₀)) • L₁ (dxφ x₀ t) +
          L₂ ((e t / z₀ ^ 2 * Complex.exp (-(e t / z₀))) • φ (x₀, e t)) := by
      refine funext fun t ↦ ContinuousLinearMap.ext fun v ↦ ?_
      simp [G', L₁, L₂, smul_smul]
      congr 1; ring
    rw [hG'_eq]
    exact ((hcont_e.continuousOn.smul (L₁.continuous.comp_continuousOn hcont_dx)).add
      (L₂.continuous.comp_continuousOn (hcont_c.continuousOn.smul hcont_φ))).aestronglyMeasurable
        measurableSet_Ioi
  have hG'_bound : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ p ∈ Metric.ball (x₀, z₀) δ,
      ‖G' p t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) p hp
    have hp_norm : ‖p - (x₀, z₀)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hp1 : p.1 ∈ Metric.ball x₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using (norm_fst_le (p - (x₀, z₀))).trans_lt hp_norm
    have hp2 : p.2 ∈ Metric.ball z₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using (norm_snd_le (p - (x₀, z₀))).trans_lt hp_norm
    obtain ⟨hp20, hznorm, hzre⟩ := hball₂_info p.2 hp2
    have hxU : p.1 ∈ U := hball₁_sub p.1 hp1 (Metric.mem_ball_self (half_pos hδ₁))
    have he_norm : ‖e t‖ = t := by
      dsimp [e, uθ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    have hexp_norm : ‖Complex.exp (-(e t / p.2))‖ ≤ Real.exp (-α * t) := by
      have hre : (-(e t / p.2)).re = -(uθ / p.2).re * t := by
        dsimp [e]
        rw [show (t : ℂ) * uθ / p.2 = (uθ / p.2) * (t : ℂ) by ring, Complex.re_mul_ofReal]
        ring
      rw [Complex.norm_exp, hre]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.le, hzre])
    have hD₁ : ‖(Complex.exp (-(e t / p.2)) •
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dxφ p.1 t)).comp
        (ContinuousLinearMap.fst ℂ ℂ ℂ)‖ ≤ (4 * M / δ₁) * Real.exp (-(α - L) * t) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        smul_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      have h1 : ‖Complex.exp (-(e t / p.2)) • v.1 • dxφ p.1 t‖ ≤
          Real.exp (-α * t) * ‖v.1‖ * ((4 * M / δ₁) * Real.exp (L * t)) := by
        rw [norm_smul, norm_smul, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hexp_norm (norm_nonneg _))
          (hdx_bound p.1 hp1 t ht.le) (norm_nonneg _) (by positivity)
      calc ‖Complex.exp (-(e t / p.2)) • v.1 • dxφ p.1 t‖
          ≤ Real.exp (-α * t) * ‖v.1‖ * ((4 * M / δ₁) * Real.exp (L * t)) := h1
        _ = (4 * M / δ₁) * (Real.exp (-α * t) * Real.exp (L * t)) * ‖v.1‖ := by ring
        _ = (4 * M / δ₁) * Real.exp (-(α - L) * t) * ‖v.1‖ := by
            rw [← Real.exp_add, show -α * t + L * t = -(α - L) * t by ring]
        _ ≤ (4 * M / δ₁) * Real.exp (-(α - L) * t) * ‖v‖ :=
            mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity)
    have hD₂ : ‖(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((e t / p.2 ^ 2 * Complex.exp (-(e t / p.2))) • φ (p.1, e t))).comp
        (ContinuousLinearMap.snd ℂ ℂ ℂ)‖ ≤
        ((4 / ‖z₀‖ ^ 2) * M) * t * Real.exp (-(α - L) * t) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      have hzsq : ‖z₀‖ ^ 2 / 4 ≤ ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg z₀, norm_nonneg p.2]
      have hinv_le : (‖p.2‖ ^ 2)⁻¹ ≤ 4 / ‖z₀‖ ^ 2 := by
        have hz0pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
        have hp2pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp20
        calc (‖p.2‖ ^ 2)⁻¹ ≤ (‖z₀‖ ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hzsq
          _ = 4 / ‖z₀‖ ^ 2 := by field_simp
      have hterm : ‖e t / p.2 ^ 2 * Complex.exp (-(e t / p.2))‖ ≤
          t * (4 / ‖z₀‖ ^ 2) * Real.exp (-α * t) := by
        rw [norm_mul, norm_div, norm_pow, he_norm, div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_le ht.le) hexp_norm (norm_nonneg _)
          (by positivity)
      calc ‖v.2 • (e t / p.2 ^ 2 * Complex.exp (-(e t / p.2))) • φ (p.1, e t)‖
          = ‖v.2‖ * (‖e t / p.2 ^ 2 * Complex.exp (-(e t / p.2))‖ * ‖φ (p.1, e t)‖) := by
            rw [norm_smul, norm_smul]
        _ ≤ ‖v.2‖ * ((t * (4 / ‖z₀‖ ^ 2) * Real.exp (-α * t)) * (M * Real.exp (L * t))) := by
            gcongr
            exact hφ_exp p.1 hxU t ht.le
        _ = ((4 / ‖z₀‖ ^ 2) * M) * t * Real.exp (-(α - L) * t) * ‖v.2‖ := by
            rw [mul_assoc _ (Real.exp (-α * t)), mul_left_comm (Real.exp (-α * t)) M,
              ← Real.exp_add]
            have hexp_eq : -α * t + L * t = -(α - L) * t := by ring
            rw [hexp_eq]; ring
        _ ≤ ((4 / ‖z₀‖ ^ 2) * M) * t * Real.exp (-(α - L) * t) * ‖v‖ :=
            mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity)
    calc ‖G' p t‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (4 * M / δ₁) * Real.exp (-(α - L) * t) +
            ((4 / ‖z₀‖ ^ 2) * M) * t * Real.exp (-(α - L) * t) := add_le_add hD₁ hD₂
      _ ≤ K_bd * (1 + t) * Real.exp (-(α - L) * t) := by
          have hepos : 0 ≤ Real.exp (-(α - L) * t) := (Real.exp_pos _).le
          have h1 : 4 * M / δ₁ ≤ K_bd := by
            dsimp [K_bd]; linarith [show 0 ≤ 4 / ‖z₀‖ ^ 2 * M by positivity]
          have h2 : 4 / ‖z₀‖ ^ 2 * M ≤ K_bd := by
            dsimp [K_bd]; linarith [show 0 ≤ 4 * M / δ₁ by positivity]
          have ha : (4 * M / δ₁) * Real.exp (-(α - L) * t) ≤
              K_bd * 1 * Real.exp (-(α - L) * t) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right h1 hepos
          have hb : (4 / ‖z₀‖ ^ 2 * M) * t * Real.exp (-(α - L) * t) ≤
              K_bd * t * Real.exp (-(α - L) * t) := by
            gcongr
          calc (4 * M / δ₁) * Real.exp (-(α - L) * t) +
                  4 / ‖z₀‖ ^ 2 * M * t * Real.exp (-(α - L) * t)
              ≤ K_bd * 1 * Real.exp (-(α - L) * t) + K_bd * t * Real.exp (-(α - L) * t) :=
                add_le_add ha hb
            _ = K_bd * (1 + t) * Real.exp (-(α - L) * t) := by ring
  have hG_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ p ∈ Metric.ball (x₀, z₀) δ,
      HasFDerivAt (G · t) (G' p t) p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) p hp
    have hp_norm : ‖p - (x₀, z₀)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hp1 : p.1 ∈ Metric.ball x₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using (norm_fst_le (p - (x₀, z₀))).trans_lt hp_norm
    have hp2 : p.2 ∈ Metric.ball z₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using (norm_snd_le (p - (x₀, z₀))).trans_lt hp_norm
    obtain ⟨hp20, _, _⟩ := hball₂_info p.2 hp2
    have hxU : p.1 ∈ U := hball₁_sub p.1 hp1 (Metric.mem_ball_self (half_pos hδ₁))
    have hdiff_exp : HasFDerivAt (fun q : ℂ × ℂ ↦ Complex.exp (-(e t / q.2)))
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (e t / p.2 ^ 2 * Complex.exp (-(e t / p.2))) |>.comp
            (ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
      have hdiv : HasDerivAt (fun z : ℂ ↦ -(e t / z)) (e t / p.2 ^ 2) p.2 := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_inv hp20).const_mul (-(e t)))
      have hexp := hdiv.cexp.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℂ) (p := p))
      exact hexp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [mul_comm])
    have hdiff_phi : HasFDerivAt (fun q : ℂ × ℂ ↦ φ (q.1, e t))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dxφ p.1 t)).comp
          (ContinuousLinearMap.fst ℂ ℂ ℂ)) p := by
      have hdiff_x : DifferentiableAt ℂ (fun u ↦ φ (u, e t)) p.1 :=
        (hφ_x_diff t ht.le).differentiableAt (hU.mem_nhds hxU)
      have hfx : HasFDerivAt (fun u ↦ φ (u, e t))
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dxφ p.1 t)) p.1 := by
        convert hdiff_x.hasFDerivAt using 1
        refine ContinuousLinearMap.ext fun c ↦ ?_
        simp [dxφ]
      exact hfx.comp p (hasFDerivAt_fst (𝕜 := ℂ) (p := p))
    convert hdiff_exp.smul hdiff_phi using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [G', smul_smul, mul_comm, add_comm]
  have hint_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds (x₀, z₀) hδ) hG_meas hG_int hG'_meas hG'_bound hbound_int hG_diff
  have hfull := ((uθ • ContinuousLinearMap.id ℂ E).hasFDerivAt).comp (x₀, z₀) hint_fderiv
  exact (hfull.differentiableAt.differentiableWithinAt).congr
    (fun p _ ↦ by simp [laplaceTransformDir_apply, G, e, uθ])
    (by simp [laplaceTransformDir_apply, G, e, uθ])

/-- Parametric differentiation of the directional Laplace transform with respect to $x$:
`deriv (fun x ↦ laplaceTransformDir θ (fun ξ ↦ φ (x, ξ)) z) x₀ =
laplaceTransformDir θ (fun ξ ↦ deriv (fun u ↦ φ (u, ξ)) x₀) z`. -/
theorem hasDerivAt_laplaceTransformDir_param [CompleteSpace E]
    {U : Set ℂ} (hU : IsOpen U) {θ R ε M L : ℝ} (hε : 0 < ε) (hLR : L ≤ 1 / R)
    {φ : ℂ × ℂ → E} (hφ : DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε))
    (hφ_exp : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t →
      ‖φ (x, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (L * t))
    {x₀ z : ℂ} (hx₀ : x₀ ∈ U) (hz : z ∈ borelDisc θ R) :
    HasDerivAt (fun x ↦ laplaceTransformDir θ (fun ξ ↦ φ (x, ξ)) z)
      (laplaceTransformDir θ (fun ξ ↦ deriv (fun u ↦ φ (u, ξ)) x₀) z) x₀ := by
  have hz0 : z ≠ 0 := hz.1
  have hz_re : 1 / R < (Complex.exp ((θ : ℂ) * Complex.I) / z).re := hz.2
  have hM_nonneg : 0 ≤ M := by
    have h0 := (norm_nonneg _).trans (hφ_exp x₀ hx₀ 0 le_rfl)
    simpa using h0
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let uθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let e : ℝ → ℂ := fun t ↦ (t : ℂ) * uθ
  let α : ℝ := (uθ / z).re
  have hrate : 0 < α - L := sub_pos.mpr (hLR.trans_lt hz_re)
  let G : ℂ → ℝ → E := fun x t ↦ Complex.exp (-(e t / z)) • φ (x, e t)
  let G' : ℂ → ℝ → E := fun x t ↦
    Complex.exp (-(e t / z)) • deriv (fun u ↦ φ (u, e t)) x
  have hball₁_sub : ∀ x ∈ Metric.ball x₀ (δ₁ / 2), Metric.ball x (δ₁ / 2) ⊆ U :=
    fun x hx y hy ↦ hball₁ (by
      rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
      calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add hy hx
        _ = δ₁ := add_halves δ₁)
  have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) (volume.restrict (Ioi 0)) := by
    refine Eventually.mono (Metric.ball_mem_nhds x₀ (half_pos hδ₁)) fun x hx ↦ ?_
    have hxU : x ∈ U := hball₁ (by simp only [Metric.mem_ball] at hx ⊢; linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ φ (x, e t)) (Ioi 0) :=
      hφ.continuousOn.comp
        ((continuous_const.prodMk
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        fun t ht ↦ ⟨hxU, ray_mem_rayTube hε (le_of_lt ht)⟩
    have hcexp : Continuous fun t : ℝ ↦ Complex.exp (-(e t / z)) := by
      dsimp [e]; fun_prop
    exact (hcexp.continuousOn.smul hcont).aestronglyMeasurable measurableSet_Ioi
  have hG_int : Integrable (G x₀) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ φ (x₀, e t)) (Ioi 0) :=
      hφ.continuousOn.comp
        ((continuous_const.prodMk
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        fun t ht ↦ ⟨hx₀, ray_mem_rayTube hε (le_of_lt ht)⟩
    exact integrableOn_laplaceTransformDir (φ := fun ξ ↦ φ (x₀, ξ))
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      (hφ_exp x₀ hx₀) (hLR.trans_lt hz_re)
  have hG'_meas : AEStronglyMeasurable (G' x₀) (volume.restrict (Ioi 0)) := by
    have hφ_an : AnalyticOnNhd ℂ φ (U ×ˢ rayTube θ ε) :=
      hφ.analyticOnNhd_of_finiteDimensional (hU.prod (isOpen_rayTube θ ε))
    have hcont_dx : ContinuousOn (fun t : ℝ ↦ deriv (fun u ↦ φ (u, e t)) x₀) (Ioi 0) := by
      have hfderiv_cont : ContinuousOn (fun q : ℂ × ℂ ↦ fderiv ℂ φ q) (U ×ˢ rayTube θ ε) :=
        fun q hq ↦ (hφ_an q hq).fderiv.continuousAt.continuousWithinAt
      have hH_cont : ContinuousOn (fun q : ℂ × ℂ ↦ fderiv ℂ φ q (1, 0)) (U ×ˢ rayTube θ ε) :=
        hfderiv_cont.clm_apply continuousOn_const
      refine (hH_cont.comp
        ((continuous_const.prodMk
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        fun t ht ↦ ⟨hx₀, ray_mem_rayTube hε (le_of_lt ht)⟩).congr fun t ht ↦ ?_
      have hdiff_φ : DifferentiableAt ℂ φ (x₀, e t) :=
        hφ.differentiableAt ((hU.prod (isOpen_rayTube θ ε)).mem_nhds
          ⟨hx₀, ray_mem_rayTube hε (le_of_lt ht)⟩)
      have hcomp : HasFDerivAt (fun u : ℂ ↦ φ (u, e t))
          (fderiv ℂ φ (x₀, e t) ∘L ContinuousLinearMap.inl ℂ ℂ ℂ) x₀ :=
        hdiff_φ.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left (𝕜 := ℂ) x₀ (e t))
      rw [hcomp.hasDerivAt.deriv]
      simp [e, uθ]
    have hcexp : Continuous fun t : ℝ ↦ Complex.exp (-(e t / z)) := by
      dsimp [e]; fun_prop
    exact (hcexp.continuousOn.smul hcont_dx).aestronglyMeasurable measurableSet_Ioi
  let bound : ℝ → ℝ := fun t ↦ (4 * M / δ₁) * Real.exp (-(α - L) * t)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hrate) 0).const_mul (4 * M / δ₁)
  have hG'_bound : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x ∈ Metric.ball x₀ (δ₁ / 2),
      ‖G' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x hx
    have hdiff_x : DifferentiableOn ℂ (fun u ↦ φ (u, e t)) (Metric.ball x (δ₁ / 2)) :=
      hφ.comp (differentiableOn_id.prodMk (differentiableOn_const (e t)))
        fun u hu ↦ ⟨hball₁_sub x hx hu, ray_mem_rayTube hε ht.le⟩
    have hbd_ball : ∀ u ∈ Metric.ball x (δ₁ / 2), ‖φ (u, e t)‖ ≤ M * Real.exp (L * t) :=
      fun u hu ↦ hφ_exp u (hball₁_sub x hx hu) t ht.le
    have hdx_norm : ‖deriv (fun u ↦ φ (u, e t)) x‖ ≤ (4 * M / δ₁) * Real.exp (L * t) := by
      have hfc :=
        TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hdiff_x (half_pos hδ₁) hbd_ball
      rw [← norm_deriv_eq_norm_fderiv] at hfc
      exact hfc.trans_eq (by ring)
    have hexp_re : (-(e t / z)).re = -α * t := by
      dsimp [e, α]
      rw [show (t : ℂ) * uθ / z = (uθ / z) * (t : ℂ) by ring, Complex.re_mul_ofReal]
      ring
    rw [norm_smul, Complex.norm_exp, hexp_re]
    calc Real.exp (-α * t) * ‖deriv (fun u ↦ φ (u, e t)) x‖
        ≤ Real.exp (-α * t) * ((4 * M / δ₁) * Real.exp (L * t)) :=
          mul_le_mul_of_nonneg_left hdx_norm (Real.exp_pos _).le
      _ = (4 * M / δ₁) * Real.exp (-(α - L) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hG_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x ∈ Metric.ball x₀ (δ₁ / 2),
      HasDerivAt (G · t) (G' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x hx
    have hxU : x ∈ U := hball₁_sub x hx (Metric.mem_ball_self (half_pos hδ₁))
    have hdiff_x : DifferentiableAt ℂ (fun u ↦ φ (u, e t)) x :=
      (hφ.comp (differentiableOn_id.prodMk (differentiableOn_const (e t)))
        fun u hu ↦ ⟨hu, ray_mem_rayTube hε ht.le⟩).differentiableAt (hU.mem_nhds hxU)
    exact hdiff_x.hasDerivAt.const_smul (Complex.exp (-(e t / z)))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ (half_pos hδ₁)) hG_meas hG_int hG'_meas hG'_bound hbound_int hG_diff).2
  have heq : (fun x ↦ laplaceTransformDir θ (fun ξ ↦ φ (x, ξ)) z) =
      fun x ↦ uθ • ∫ t in Ioi (0 : ℝ), G x t := by
    ext x; simp [laplaceTransformDir_apply, G, e, uθ]
  rw [heq]
  convert hderiv.const_smul uθ using 1
  simp [laplaceTransformDir_apply, G', e, uθ]

/-- Integration by parts for `laplaceTransformDir`:
$\mathcal{L}_\theta[\varphi'](z) = z^{-1} \mathcal{L}_\theta[\varphi](z) - \varphi(0)$. -/
theorem laplaceTransformDir_deriv [CompleteSpace E] {θ R ε M M' L : ℝ}
    (hε : 0 < ε) (hLR : L ≤ 1 / R) {φ : ℂ → E}
    (hφ_diff : DifferentiableOn ℂ φ (rayTube θ ε))
    (hφ_exp : ∀ t : ℝ, 0 ≤ t →
      ‖φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (L * t))
    (hφ'_exp : ∀ t : ℝ, 0 ≤ t →
      ‖deriv φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M' * Real.exp (L * t))
    {z : ℂ} (hz : z ∈ borelDisc θ R) :
    laplaceTransformDir θ (deriv φ) z = z⁻¹ • laplaceTransformDir θ φ z - φ 0 := by
  have hz0 : z ≠ 0 := hz.1
  have hz_re : L < (Complex.exp ((θ : ℂ) * Complex.I) / z).re := hLR.trans_lt hz.2
  let uθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let α : ℂ := uθ / z
  have hα_re : L < α.re := hz_re
  let H : ℝ → E := fun t ↦ Complex.exp (-(α * (t : ℂ))) • φ ((t : ℂ) * uθ)
  let H' : ℝ → E := fun t ↦
    (-α * Complex.exp (-(α * (t : ℂ)))) • φ ((t : ℂ) * uθ) +
      (uθ * Complex.exp (-(α * (t : ℂ)))) • deriv φ ((t : ℂ) * uθ)
  have hH_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt H (H' t) t := by
    intro t ht
    have hmem : (t : ℂ) * uθ ∈ rayTube θ ε := ray_mem_rayTube hε ht
    have hd_φ : DifferentiableAt ℂ φ ((t : ℂ) * uθ) :=
      hφ_diff.differentiableAt ((isOpen_rayTube θ ε).mem_nhds hmem)
    have hray : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * uθ) uθ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const uθ
    have hφ_real :
        HasDerivAt (fun s : ℝ ↦ φ ((s : ℂ) * uθ)) (uθ • deriv φ ((t : ℂ) * uθ)) t := by
      simpa [Function.comp_def] using
        (hd_φ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hray
    have hexp_real : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(α * (s : ℂ))))
        (-α * Complex.exp (-(α * (t : ℂ)))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(α * (s : ℂ))) (-α) t := by
        simpa [Pi.neg_def] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).neg
      convert h1.cexp using 1; ring
    convert hexp_real.smul hφ_real using 1
    dsimp [H']
    rw [smul_smul, mul_comm (Complex.exp (-(α * (t : ℂ)))) uθ, add_comm]
  have hφ_cont : ContinuousOn (fun t : ℝ ↦ φ ((t : ℂ) * uθ)) (Ici 0) :=
    hφ_diff.continuousOn.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      fun t ht ↦ ray_mem_rayTube hε ht
  have hφ'_cont : ContinuousOn (fun t : ℝ ↦ deriv φ ((t : ℂ) * uθ)) (Ici 0) :=
    ((hφ_diff.analyticOnNhd (isOpen_rayTube θ ε)).deriv.differentiableOn).continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      fun t ht ↦ ray_mem_rayTube hε ht
  have hint_1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(α * (t : ℂ))) • φ ((t : ℂ) * uθ))
      (Ioi 0) := by
    have h := integrableOn_laplaceTransformDir
      ((hφ_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      hφ_exp hz_re
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    rw [show -(α * (t : ℂ)) = -((t : ℂ) * uθ / z) by dsimp [α]; ring]
  have hint_2 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(α * (t : ℂ))) • deriv φ ((t : ℂ) * uθ)) (Ioi 0) := by
    have h := integrableOn_laplaceTransformDir
      ((hφ'_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      hφ'_exp hz_re
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    rw [show -(α * (t : ℂ)) = -((t : ℂ) * uθ / z) by dsimp [α]; ring]
  have hH'_int : IntegrableOn H' (Ioi 0) := by
    have heq : H' = fun t : ℝ ↦ (-α) • (Complex.exp (-(α * (t : ℂ))) • φ ((t : ℂ) * uθ)) +
        uθ • (Complex.exp (-(α * (t : ℂ))) • deriv φ ((t : ℂ) * uθ)) := by
      ext t; dsimp [H']; rw [smul_smul, smul_smul]
    rw [heq]
    exact (hint_1.smul (-α)).add (hint_2.smul uθ)
  have hH_tend : Tendsto H atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrate : 0 < α.re - L := sub_pos.mpr hα_re
    have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (by simpa using hφ_exp 0 le_rfl)
    have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-(α.re - L) * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))).const_mul M
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    have hre : (-(α * (t : ℂ))).re = -α.re * t := by
      rw [show -(α * (t : ℂ)) = (-α) * (t : ℂ) by ring, Complex.re_mul_ofReal, Complex.neg_re]
    rw [norm_smul, Complex.norm_exp, hre]
    calc Real.exp (-α.re * t) * ‖φ ((t : ℂ) * uθ)‖
        ≤ Real.exp (-α.re * t) * (M * Real.exp (L * t)) :=
          mul_le_mul_of_nonneg_left (hφ_exp t ht) (Real.exp_pos _).le
      _ = M * Real.exp (-(α.re - L) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH'_int hH_tend
  have hH0 : 0 - H 0 = -φ 0 := by simp [H]
  have hsplit : ∫ t in Ioi (0 : ℝ), H' t =
      (-α) • (∫ t in Ioi (0 : ℝ), Complex.exp (-(α * (t : ℂ))) • φ ((t : ℂ) * uθ)) +
        uθ • ∫ t in Ioi (0 : ℝ), Complex.exp (-(α * (t : ℂ))) • deriv φ ((t : ℂ) * uθ) := by
    have hadd : ∫ t in Ioi (0 : ℝ), H' t =
        ∫ t in Ioi (0 : ℝ),
          ((-α) • (Complex.exp (-(α * (t : ℂ))) • φ ((t : ℂ) * uθ)) +
            uθ • (Complex.exp (-(α * (t : ℂ))) • deriv φ ((t : ℂ) * uθ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [H']; rw [smul_smul, smul_smul]
    rw [hadd, integral_add (f := fun t : ℝ ↦ (-α) • (Complex.exp (-(α * (t : ℂ))) •
      φ ((t : ℂ) * uθ))) (g := fun t : ℝ ↦ uθ • (Complex.exp (-(α * (t : ℂ))) •
      deriv φ ((t : ℂ) * uθ))) (hint_1.smul (-α)) (hint_2.smul uθ),
      integral_smul, integral_smul]
  rw [hH0, hsplit] at hftc
  have hLφ : laplaceTransformDir θ φ z =
      uθ • ∫ t in Ioi (0 : ℝ), Complex.exp (-(α * (t : ℂ))) • φ ((t : ℂ) * uθ) := by
    rw [laplaceTransformDir_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 1; rw [show -(α * (t : ℂ)) = -((t : ℂ) * uθ / z) by dsimp [α]; ring]
  have hLφ' : laplaceTransformDir θ (deriv φ) z =
      uθ • ∫ t in Ioi (0 : ℝ), Complex.exp (-(α * (t : ℂ))) • deriv φ ((t : ℂ) * uθ) := by
    rw [laplaceTransformDir_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 1; rw [show -(α * (t : ℂ)) = -((t : ℂ) * uθ / z) by dsimp [α]; ring]
  rw [← hLφ'] at hftc
  have halph : (-α) • ∫ t in Ioi (0 : ℝ), Complex.exp (-(α * (t : ℂ))) • φ ((t : ℂ) * uθ) =
      -(z⁻¹ • laplaceTransformDir θ φ z) := by
    rw [hLφ, smul_smul, neg_smul]
    congr 2
    dsimp [α]; ring
  rw [halph] at hftc
  calc laplaceTransformDir θ (deriv φ) z
      = (-(z⁻¹ • laplaceTransformDir θ φ z) + laplaceTransformDir θ (deriv φ) z) +
          z⁻¹ • laplaceTransformDir θ φ z := by abel
    _ = -φ 0 + z⁻¹ • laplaceTransformDir θ φ z := by rw [hftc]
    _ = z⁻¹ • laplaceTransformDir θ φ z - φ 0 := by abel

/-- Additivity of `laplaceTransformDir` under integrability of both summands. -/
lemma laplaceTransformDir_add {θ : ℝ} {φ ψ : ℂ → E} {z : ℂ}
    (hφ : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
        φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Ioi 0))
    (hψ : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
        ψ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Ioi 0)) :
    laplaceTransformDir θ (fun w ↦ φ w + ψ w) z =
      laplaceTransformDir θ φ z + laplaceTransformDir θ ψ z := by
  simp only [laplaceTransformDir_apply, smul_add]
  rw [integral_add hφ hψ, smul_add]

/-- Complex scalar homogeneity of `laplaceTransformDir`. -/
lemma laplaceTransformDir_smul (θ : ℝ) (c : ℂ) (φ : ℂ → E) (z : ℂ) :
    laplaceTransformDir θ (fun w ↦ c • φ w) z = c • laplaceTransformDir θ φ z := by
  simp only [laplaceTransformDir_apply]
  have h : (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
      (c • φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
      fun t : ℝ ↦ c • (Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
        φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    ext t; rw [smul_comm]
  rw [h, integral_smul, smul_comm]

/-- For a constant function $\varphi \equiv v$ and $z$ with $\mathrm{Re}(e^{i\theta}/z) > 0$,
the directional Laplace transform evaluates to $z \cdot v$. -/
lemma laplaceTransformDir_const [CompleteSpace E] {θ : ℝ} (v : E) {z : ℂ}
    (hz : 0 < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    laplaceTransformDir θ (fun _ ↦ v) z = z • v := by
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, div_zero, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  set α : ℂ := Complex.exp ((θ : ℂ) * Complex.I) / z
  have hα0 : α ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hz0
  have hint_scalar : ∫ t in Ioi (0 : ℝ), Complex.exp (-(α * (t : ℂ))) = α⁻¹ := by
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -α⁻¹ * Complex.exp (-(α * (s : ℂ))))
          (Complex.exp (-(α * (t : ℂ)))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ -(α * (s : ℂ))) (-α) t := by
        simpa [Pi.neg_def] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).neg
      convert h1.cexp.const_mul (-α⁻¹) using 1
      field_simp [hα0]
    have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(α * (t : ℂ)))) (Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).mono'
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-(α * (t : ℂ)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Complex.norm_exp, show -(α * (t : ℂ)) = (-α) * (t : ℂ) by ring,
        Complex.re_mul_ofReal, Complex.neg_re]
    have htend : Tendsto (fun t : ℝ ↦ -α⁻¹ * Complex.exp (-(α * (t : ℂ)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : ∀ t : ℝ, ‖-α⁻¹ * Complex.exp (-(α * (t : ℂ)))‖ =
          ‖α⁻¹‖ * Real.exp (-α.re * t) := fun t ↦ by
        rw [norm_mul, norm_neg, Complex.norm_exp,
          show -(α * (t : ℂ)) = (-α) * (t : ℂ) by ring, Complex.re_mul_ofReal, Complex.neg_re]
      simp_rw [hre]
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).const_mul ‖α⁻¹‖
    simpa [mul_zero, neg_zero, Complex.exp_zero] using
      integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
  rw [laplaceTransformDir_apply]
  have heq : (∫ t in Ioi (0 : ℝ),
      Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) • v) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(α * (t : ℂ)))) • v := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 2; dsimp [α]; ring
  rw [heq, hint_scalar, smul_smul]
  congr 1
  dsimp [α]
  field_simp [Complex.exp_ne_zero, hz0]

end DirectionalLaplace

/-! ### Uniform Complex Gevrey-1 Asymptotic Expansions -/

section UniformGevrey1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function $f : \mathbb{C} \to E$ has a *uniform Gevrey-$1$ asymptotic expansion*
$\sum_{k=0}^\infty c_k z^k$ on $S \subseteq \mathbb{C}$ if there exist $C > 0$ and $M > 0$ such
that $\|f(z) - \sum_{k < n} c_k z^k\| \le C M^n n! \|z\|^n$ for every $n \in \mathbb{N}$ and
$z \in S$. -/
def HasUniformGevrey1On (S : Set ℂ) (f : ℂ → E) (c : ℕ → E) : Prop :=
  ∃ C > 0, ∃ M > 0, ∀ n : ℕ, ∀ z ∈ S,
    ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n

/-- Definitional unfolding of `HasUniformGevrey1On`. -/
lemma hasUniformGevrey1On_def :
    HasUniformGevrey1On (E := E) = fun S f c ↦
      ∃ C > 0, ∃ M > 0, ∀ n : ℕ, ∀ z ∈ S,
        ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by
  rfl

/-- Unfolding equivalence for `HasUniformGevrey1On`. -/
@[simp, grind =]
lemma hasUniformGevrey1On_iff {S : Set ℂ} {f : ℂ → E} {c : ℕ → E} :
    HasUniformGevrey1On S f c ↔
      ∃ C > 0, ∃ M > 0, ∀ n : ℕ, ∀ z ∈ S,
        ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by
  rfl

/-- Restricting a uniform Gevrey-$1$ expansion to a subset. -/
lemma HasUniformGevrey1On.mono_set {S T : Set ℂ} {f : ℂ → E} {c : ℕ → E}
    (hf : HasUniformGevrey1On S f c) (hTS : T ⊆ S) : HasUniformGevrey1On T f c := by
  obtain ⟨C, hC, M, hM, hbound⟩ := hf
  exact ⟨C, hC, M, hM, fun n z hz ↦ hbound n z (hTS hz)⟩

/-- The zero function has the zero uniform Gevrey-$1$ expansion on any set. -/
lemma HasUniformGevrey1On.zero (S : Set ℂ) : HasUniformGevrey1On S (0 : ℂ → E) 0 :=
  ⟨1, one_pos, 1, one_pos, fun n z _ ↦ by
    simp only [Pi.zero_apply, smul_zero, sum_const_zero, sub_self, norm_zero, one_pow, mul_one,
      one_mul]
    positivity⟩

/-- A constant function $z \mapsto v$ has the uniform Gevrey-$1$ expansion with $c_0 = v$ and
$c_{k+1} = 0$ on any set. -/
lemma HasUniformGevrey1On.const (S : Set ℂ) (v : E) :
    HasUniformGevrey1On S (fun _ ↦ v) (fun k ↦ if k = 0 then v else 0) := by
  refine ⟨‖v‖ + 1, by positivity, 1, one_pos, fun n z _ ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m =>
    have hsum : (∑ k ∈ Finset.range (m + 1), z ^ k • (if k = 0 then v else 0)) = v := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsum, sub_self, norm_zero]
    positivity

/-- Sum of two uniform Gevrey-$1$ expansions on $S$. -/
lemma HasUniformGevrey1On.add {S : Set ℂ} {f g : ℂ → E} {c d : ℕ → E}
    (hf : HasUniformGevrey1On S f c) (hg : HasUniformGevrey1On S g d) :
    HasUniformGevrey1On S (fun z ↦ f z + g z) (fun k ↦ c k + d k) := by
  obtain ⟨C₁, hC₁, M₁, hM₁, hb₁⟩ := hf
  obtain ⟨C₂, hC₂, M₂, hM₂, hb₂⟩ := hg
  refine ⟨C₁ + C₂, by positivity, max M₁ M₂, lt_max_of_lt_left hM₁, fun n z hz ↦ ?_⟩
  have hsplit : f z + g z - ∑ k ∈ Finset.range n, z ^ k • (c k + d k) =
      (f z - ∑ k ∈ Finset.range n, z ^ k • c k) + (g z - ∑ k ∈ Finset.range n, z ^ k • d k) := by
    simp only [smul_add, Finset.sum_add_distrib]; abel
  rw [hsplit]
  calc ‖(f z - ∑ k ∈ Finset.range n, z ^ k • c k) +
          (g z - ∑ k ∈ Finset.range n, z ^ k • d k)‖
      ≤ ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ +
          ‖g z - ∑ k ∈ Finset.range n, z ^ k • d k‖ := norm_add_le _ _
    _ ≤ C₁ * M₁ ^ n * (n.factorial : ℝ) * ‖z‖ ^ n +
          C₂ * M₂ ^ n * (n.factorial : ℝ) * ‖z‖ ^ n :=
        add_le_add (hb₁ n z hz) (hb₂ n z hz)
    _ ≤ C₁ * (max M₁ M₂) ^ n * (n.factorial : ℝ) * ‖z‖ ^ n +
          C₂ * (max M₁ M₂) ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = (C₁ + C₂) * (max M₁ M₂) ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by ring

/-- Scalar multiple of a uniform Gevrey-$1$ expansion on $S$. -/
lemma HasUniformGevrey1On.smul {S : Set ℂ} {f : ℂ → E} {c : ℕ → E} (a : ℂ)
    (hf : HasUniformGevrey1On S f c) :
    HasUniformGevrey1On S (fun z ↦ a • f z) (fun k ↦ a • c k) := by
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨(‖a‖ + 1) * C, by positivity, M, hM, fun n z hz ↦ ?_⟩
  have hsplit : a • f z - ∑ k ∈ Finset.range n, z ^ k • (a • c k) =
      a • (f z - ∑ k ∈ Finset.range n, z ^ k • c k) := by
    rw [smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  rw [hsplit, norm_smul]
  calc ‖a‖ * ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖
      ≤ (‖a‖ + 1) * (C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n) :=
        mul_le_mul (by linarith) (hb n z hz) (norm_nonneg _) (by positivity)
    _ = (‖a‖ + 1) * C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by ring

/-- Difference of two uniform Gevrey-$1$ expansions on $S$. -/
lemma HasUniformGevrey1On.sub {S : Set ℂ} {f g : ℂ → E} {c d : ℕ → E}
    (hf : HasUniformGevrey1On S f c) (hg : HasUniformGevrey1On S g d) :
    HasUniformGevrey1On S (fun z ↦ f z - g z) (fun k ↦ c k - d k) := by
  have hneg : HasUniformGevrey1On S (fun z ↦ (-1 : ℂ) • g z) (fun k ↦ (-1 : ℂ) • d k) :=
    hg.smul (-1)
  simpa [sub_eq_add_neg] using hf.add hneg

/-- Multiplying a function with uniform Gevrey-$1$ expansion $\sum c_k z^k$ on a bounded set
$S$ ($\|z\| \le R$ on $S$) by $z$ shifts coefficients by $1$. -/
lemma HasUniformGevrey1On.id_smul_of_norm_le {S : Set ℂ} {f : ℂ → E} {c : ℕ → E} {R : ℝ}
    (hR : ∀ z ∈ S, ‖z‖ ≤ R) (hf : HasUniformGevrey1On S f c) :
    HasUniformGevrey1On S (fun z ↦ z • f z) (fun k ↦ if k = 0 then 0 else c (k - 1)) := by
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨C * max R 0 + C / M + 1, by positivity, M, hM, fun n z hz ↦ ?_⟩
  cases n with
  | zero =>
    have h0 := hb 0 z hz
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one] at h0 ⊢
    rw [norm_smul]
    calc ‖z‖ * ‖f z‖ ≤ (max R 0) * C :=
          mul_le_mul ((hR z hz).trans (le_max_left _ _)) h0 (norm_nonneg _) (le_max_right _ _)
      _ = C * max R 0 := mul_comm _ _
      _ ≤ C * max R 0 + C / M + 1 := by linarith [div_pos hC hM]
  | succ m =>
    have hsum : ∑ k ∈ Finset.range (m + 1), z ^ k • (if k = 0 then (0 : E) else c (k - 1)) =
        z • ∑ j ∈ Finset.range m, z ^ j • c j := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, smul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, pow_succ']
    have hdiff : z • f z -
        ∑ k ∈ Finset.range (m + 1), z ^ k • (if k = 0 then (0 : E) else c (k - 1)) =
        z • (f z - ∑ j ∈ Finset.range m, z ^ j • c j) := by
      rw [hsum, smul_sub]
    rw [hdiff, norm_smul]
    have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hcm : C / M ≤ C * max R 0 + C / M + 1 := by
      have : 0 ≤ C * max R 0 := mul_nonneg hC.le (le_max_right _ _)
      linarith
    calc ‖z‖ * ‖f z - ∑ j ∈ Finset.range m, z ^ j • c j‖
        ≤ ‖z‖ * (C * M ^ m * (m.factorial : ℝ) * ‖z‖ ^ m) :=
          mul_le_mul_of_nonneg_left (hb m z hz) (norm_nonneg _)
      _ = (C / M) * M ^ (m + 1) * (m.factorial : ℝ) * ‖z‖ ^ (m + 1) := by
          rw [pow_succ M, pow_succ ‖z‖]; field_simp [hM.ne']
      _ ≤ (C * max R 0 + C / M + 1) * M ^ (m + 1) * ((m + 1).factorial : ℝ) *
            ‖z‖ ^ (m + 1) := by gcongr

/-- Specialization of `HasUniformGevrey1On.id_smul_of_norm_le` to `borelDisc θ R`. -/
lemma HasUniformGevrey1On.id_smul_borelDisc {θ R : ℝ} (hR : 0 < R) {f : ℂ → E} {c : ℕ → E}
    (hf : HasUniformGevrey1On (borelDisc θ R) f c) :
    HasUniformGevrey1On (borelDisc θ R) (fun z ↦ z • f z)
      (fun k ↦ if k = 0 then 0 else c (k - 1)) :=
  hf.id_smul_of_norm_le fun _ hz ↦ (norm_lt_of_mem_borelDisc hR hz).le

/-- Applying a bounded $\mathbb{C}$-linear map $T : E \to_L F$ preserves uniform Gevrey-$1$
expansions. -/
lemma HasUniformGevrey1On.continuousLinearMap_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {S : Set ℂ} {f : ℂ → E} {c : ℕ → E}
    (T : E →L[ℂ] F) (hf : HasUniformGevrey1On S f c) :
    HasUniformGevrey1On S (fun z ↦ T (f z)) (fun k ↦ T (c k)) := by
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨(‖T‖ + 1) * C, by positivity, M, hM, fun n z hz ↦ ?_⟩
  have hsplit : T (f z) - ∑ k ∈ Finset.range n, z ^ k • T (c k) =
      T (f z - ∑ k ∈ Finset.range n, z ^ k • c k) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ (T.map_smul (z ^ k) (c k)).symm
  rw [hsplit]
  calc ‖T (f z - ∑ k ∈ Finset.range n, z ^ k • c k)‖
      ≤ ‖T‖ * ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * (C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n) :=
        mul_le_mul (by linarith) (hb n z hz) (norm_nonneg _) (by positivity)
    _ = (‖T‖ + 1) * C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by ring

/-- Rotation invariance of `HasUniformGevrey1On`: rotating $z \mapsto e^{i\theta} z$ multiplies the
$k$-th coefficient by $e^{i k \theta}$. -/
lemma HasUniformGevrey1On.rotate {S : Set ℂ} {f : ℂ → E} {c : ℕ → E} (θ : ℝ)
    (hf : HasUniformGevrey1On S f c) :
    HasUniformGevrey1On ((fun z ↦ Complex.exp ((θ : ℂ) * Complex.I) * z) ⁻¹' S)
      (fun z ↦ f (Complex.exp ((θ : ℂ) * Complex.I) * z))
      (fun k ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ k • c k) := by
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨C, hC, M, hM, fun n z hz ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range n, z ^ k • ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k • c k) =
      ∑ k ∈ Finset.range n, (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ k • c k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_pow, mul_comm (z ^ k)]
  rw [hsum]
  have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I) * z‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [hnorm] using hb n _ hz

/-- Uniqueness of uniform Gevrey-$1$ coefficients whenever $0 \in \overline{S \setminus \{0\}}$. -/
lemma HasUniformGevrey1On.unique_coeff {S : Set ℂ} {f : ℂ → E} {c d : ℕ → E}
    (hS : (0 : ℂ) ∈ closure (S \ {0}))
    (hc : HasUniformGevrey1On S f c) (hd : HasUniformGevrey1On S f d) :
    c = d := by
  have hsub : HasUniformGevrey1On S (0 : ℂ → E) (fun k ↦ c k - d k) := by
    simpa [sub_self] using hc.sub hd
  obtain ⟨C, hC, M, hM, hb⟩ := hsub
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hle : ∀ z ∈ S,
        ‖z ^ n • (c n - d n)‖ ≤ C * M ^ (n + 1) * ((n + 1).factorial : ℝ) * ‖z‖ ^ (n + 1) := by
      intro z hz
      have hbd := hb (n + 1) z hz
      have hprev : ∑ k ∈ Finset.range (n + 1), z ^ k • (c k - d k) = z ^ n • (c n - d n) := by
        rw [Finset.sum_range_succ]
        have h0 : ∑ k ∈ Finset.range n, z ^ k • (c k - d k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), sub_self, smul_zero]
        rw [h0, zero_add]
      simpa [hprev] using hbd
    have hnorm0 : ‖c n - d n‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      push Not at hpos
      let K : ℝ := C * M ^ (n + 1) * ((n + 1).factorial : ℝ)
      have hK : 0 < K := by positivity
      obtain ⟨z, hzS, hzne⟩ :=
        Metric.mem_closure_iff.mp hS (‖c n - d n‖ / (2 * K)) (by positivity)
      rw [dist_zero_left] at hzne
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzS.2
      have hbd := hle z hzS.1
      rw [norm_smul, norm_pow, pow_succ] at hbd
      have hcancel : ‖c n - d n‖ ≤ K * ‖z‖ :=
        le_of_mul_le_mul_left (hbd.trans_eq (by dsimp [K]; ring)) (pow_pos hzpos n)
      have hlt : K * ‖z‖ < ‖c n - d n‖ / 2 := by
        have := mul_lt_mul_of_pos_left hzne hK
        have heq : K * (‖c n - d n‖ / (2 * K)) = ‖c n - d n‖ / 2 := by field_simp [hK.ne']
        exact heq ▸ this
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Explicit-constant, explicit-order uniform Gevrey-$1$ remainder bound on
$S \subseteq \mathbb{C}$. -/
def HasUniformGevrey1BoundOn (S : Set ℂ) (f : ℂ → E) (c : ℕ → E) (C M : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ z ∈ S,
    ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n

/-- Definitional unfolding of `HasUniformGevrey1BoundOn`. -/
lemma hasUniformGevrey1BoundOn_def :
    HasUniformGevrey1BoundOn (E := E) = fun S f c C M n₀ ↦ ∀ n ≥ n₀, ∀ z ∈ S,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤
        C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by
  rfl

/-- Unfolding equivalence for `HasUniformGevrey1BoundOn`. -/
@[simp, grind =]
lemma hasUniformGevrey1BoundOn_iff {S : Set ℂ} {f : ℂ → E} {c : ℕ → E} {C M : ℝ} {n₀ : ℕ} :
    HasUniformGevrey1BoundOn S f c C M n₀ ↔ ∀ n ≥ n₀, ∀ z ∈ S,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤
        C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n := by
  rfl

/-- `HasUniformGevrey1On` holds iff `HasUniformGevrey1BoundOn ... 0` holds for some $C, M > 0$. -/
lemma hasUniformGevrey1On_iff_exists_bound {S : Set ℂ} {f : ℂ → E} {c : ℕ → E} :
    HasUniformGevrey1On S f c ↔ ∃ C > 0, ∃ M > 0, HasUniformGevrey1BoundOn S f c C M 0 := by
  simp [hasUniformGevrey1On_iff, hasUniformGevrey1BoundOn_iff]

/-- Any `HasUniformGevrey1BoundOn S f c C M 0` with $M > 0$ implies `HasUniformGevrey1On S f c`. -/
lemma HasUniformGevrey1BoundOn.hasUniformGevrey1On {S : Set ℂ} {f : ℂ → E} {c : ℕ → E}
    {C M : ℝ} (hM : 0 < M) (hf : HasUniformGevrey1BoundOn S f c C M 0) :
    HasUniformGevrey1On S f c :=
  ⟨max C 1, by positivity, M, hM, fun n z hz ↦
    (hf n (Nat.zero_le n) z hz).trans (by gcongr; exact le_max_left _ _)⟩

/-- Sharp coefficient bound $\|c_n\| \le C M^n n!$ ($n \ge n_0$) on `borelDisc θ R`. -/
theorem HasUniformGevrey1BoundOn.norm_coeff_le_of_borelDisc {θ R C M : ℝ} {n₀ : ℕ}
    {f : ℂ → E} {c : ℕ → E} (hR : 0 < R) (hC : 0 ≤ C) (hM : 0 < M)
    (hf : HasUniformGevrey1BoundOn (borelDisc θ R) f c C M n₀)
    {n : ℕ} (hn : n₀ ≤ n) : ‖c n‖ ≤ C * M ^ n * (n.factorial : ℝ) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let A : ℝ := C * M ^ (n + 1) * ((n + 1).factorial : ℝ)
  let x : ℝ := min (R / 2) (ε / (2 * (A + 1)))
  have hx0 : 0 < x := lt_min (half_pos hR) (by positivity)
  let z : ℂ := (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : z ∈ borelDisc θ R :=
    ofReal_mul_exp_mem_borelDisc hx0 ((min_le_left _ _).trans_lt (half_lt_self hR))
  have hnz : ‖z‖ = x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 := hf n hn z hz; have h2 := hf (n + 1) (hn.trans (Nat.le_succ n)) z hz; rw [hnz] at h1 h2
  have hmul : ‖c n‖ * x ^ n ≤ (C * M ^ n * (n.factorial : ℝ) + A * x) * x ^ n := by
    have hid : z ^ n • c n = (f z - ∑ k ∈ Finset.range n, z ^ k • c k) -
        (f z - ∑ k ∈ Finset.range (n + 1), z ^ k • c k) := by rw [Finset.sum_range_succ]; abel
    rw [show ‖c n‖ * x ^ n = ‖z ^ n • c n‖ by rw [norm_smul, norm_pow, hnz, mul_comm]]
    exact (hid ▸ norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by
      dsimp [A]; rw [pow_succ x n]; ring))
  have hAx : A * x < ε := (mul_le_mul (by linarith) (min_le_right _ _) hx0.le
    (by positivity)).trans_lt ((by field_simp [show (A + 1 : ℝ) ≠ 0 by positivity] :
      (A + 1) * (ε / (2 * (A + 1))) = ε / 2).trans_lt (half_lt_self hε))
  linarith [le_of_mul_le_mul_right hmul (pow_pos hx0 n)]

/-- Promoting an eventual-order Gevrey-$1$ remainder bound holding for all $n \ge n_0$ on
`borelDisc θ R` ($R > 0$) to `HasUniformGevrey1On (borelDisc θ R) f c` (starting at $n = 0$). -/
theorem HasUniformGevrey1On.of_ge_order {θ R : ℝ} (hR : 0 < R) {f : ℂ → E} {c : ℕ → E}
    {n₀ : ℕ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hf : ∀ n ≥ n₀, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n) :
    HasUniformGevrey1On (borelDisc θ R) f c := by
  induction n₀ generalizing C with
  | zero => exact ⟨max C 1, by positivity, M, hM, fun n z hz ↦
      (hf n (Nat.zero_le n) z hz).trans (by gcongr; exact le_max_left _ _)⟩
  | succ n₀ ih =>
    let C' : ℝ := max C (C * M * R * ((n₀ + 1 : ℕ) : ℝ) + ‖c n₀‖ / M ^ n₀)
    refine ih (C := C') (le_max_of_le_left hC) fun n hn z hz ↦ ?_
    rcases hn.lt_or_eq with hn' | rfl
    · exact (hf n hn' z hz).trans (by gcongr; exact le_max_left _ _)
    · have hzR : ‖z‖ < R := norm_lt_of_mem_borelDisc hR hz
      have hfac : (1 : ℝ) ≤ (n₀.factorial : ℝ) := by exact_mod_cast n₀.factorial_pos
      have h1 := hf (n₀ + 1) le_rfl z hz
      have h2 : ‖z ^ n₀ • c n₀‖ ≤ (‖c n₀‖ / M ^ n₀) * M ^ n₀ * (n₀.factorial : ℝ) * ‖z‖ ^ n₀ := by
        rw [norm_smul, norm_pow, div_mul_cancel₀ _ (pow_ne_zero n₀ hM.ne')]
        calc ‖z‖ ^ n₀ * ‖c n₀‖ = ‖c n₀‖ * 1 * ‖z‖ ^ n₀ := by ring
          _ ≤ ‖c n₀‖ * (n₀.factorial : ℝ) * ‖z‖ ^ n₀ := by gcongr
      have h3 : C * M ^ (n₀ + 1) * ((n₀ + 1).factorial : ℝ) * ‖z‖ ^ (n₀ + 1) ≤
          (C * M * R * ((n₀ + 1 : ℕ) : ℝ)) * M ^ n₀ * (n₀.factorial : ℝ) * ‖z‖ ^ n₀ := by
        rw [pow_succ M n₀, pow_succ ‖z‖ n₀, Nat.factorial_succ, Nat.cast_mul]
        calc C * (M ^ n₀ * M) * (((n₀ + 1 : ℕ) : ℝ) * (n₀.factorial : ℝ)) * (‖z‖ ^ n₀ * ‖z‖)
            = (C * M * ‖z‖ * ((n₀ + 1 : ℕ) : ℝ)) * M ^ n₀ * (n₀.factorial : ℝ) * ‖z‖ ^ n₀ := by
              ring
          _ ≤ (C * M * R * ((n₀ + 1 : ℕ) : ℝ)) * M ^ n₀ * (n₀.factorial : ℝ) * ‖z‖ ^ n₀ := by
              gcongr
      have hsplit : f z - ∑ k ∈ Finset.range n₀, z ^ k • c k =
          (f z - ∑ k ∈ Finset.range (n₀ + 1), z ^ k • c k) + z ^ n₀ • c n₀ := by
        rw [Finset.sum_range_succ]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans ((add_le_add (h1.trans h3) h2).trans (by
        rw [← add_mul, ← add_mul, ← add_mul]
        gcongr; exact le_max_right _ _))

end UniformGevrey1

end Asymptotics
