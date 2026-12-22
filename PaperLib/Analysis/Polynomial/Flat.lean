module

public import PaperLib.Analysis.Polynomial.Norm

/-!
# Unit-Circle $L^\alpha$ Polynomial Norms, $L^2$ Bernstein–Zygmund Bounds, and Flat Polynomials

This module develops the unit-circle $L^\alpha$ norm hierarchy, the exact $L^2$ Bernstein–Zygmund
derivative inequality, flat and ultraflat polynomial sequences, the Fejér-dip separation family,
and the canonical Erdős–Newman ultraflatness conjecture for Littlewood polynomials:
(1) the unit-circle $L^\alpha$ norm `Polynomial.circleLpNorm`, its monotonicity in $\alpha$, the
reverse interpolation inequality $\|p\|_2^2 \le \|p\|_{\mathbb{T}}^{2 - \alpha} \|p\|_\alpha^\alpha$
for $0 < \alpha \le 2$, and partial-sum polynomials `Polynomial.partialSumPoly`;
(2) the exact $L^2$ Bernstein–Zygmund derivative formula
$\|p'\|_2^2 = \sum_k k^2 |a_k|^2$, the inequality $\|p'\|_2 \le n \|p\|_2$ for $\deg p \le n$, and
its monomial equality characterization;
(3) uniform flatness `Polynomial.IsUltraflat`, $L^\alpha$-flatness `Polynomial.IsLpFlat`, the
implication from $\|P_n\|_{\mathbb{T}} / \|P_n\|_2 \to 1$ to both $L^2$-concentration around $1$
and $L^\alpha$-flatness for all $\alpha > 0$, uniform-monomial ultraflatness, Littlewood
polynomials `Polynomial.IsLittlewoodPoly`, and the open `Prop` statement
`Polynomial.ErdosNewmanUltraflatConjecture`; and
(4) the explicit Fejér-dip polynomial family `Polynomial.fejerDipPoly`, proving that
$L^\alpha$-flatness for all $\alpha > 0$ (and even $\|P_m\|_{\mathbb{T}} / \|P_m\|_2 \to 1$) is
strictly weaker than ultraflatness.

## Main declarations

- `Polynomial.circleLpNorm`, `Polynomial.circleLpNorm_def`, `Polynomial.circleLpNorm_nonneg`,
  `Polynomial.circleLpNorm_zero`, `Polynomial.circleLpNorm_C`, `Polynomial.circleLpNorm_monomial`,
  `Polynomial.circleLpNorm_X_pow`, `Polynomial.circleLpNorm_smul`, `Polynomial.circleLpNorm_two`,
  `Polynomial.circleLpNorm_le_circleSupNorm`, `Polynomial.le_circleLpNorm_of_le_norm_eval`,
  `Polynomial.circleLpNorm_mono`,
  `Polynomial.l2Norm_sq_le_circleSupNorm_rpow_mul_circleLpNorm_rpow`.
- `Polynomial.partialSumPoly`, `Polynomial.partialSumPoly_def`, `Polynomial.partialSumPoly_zero`,
  `Polynomial.coeff_partialSumPoly`, `Polynomial.eval_partialSumPoly`,
  `Polynomial.natDegree_partialSumPoly_le`, `Polynomial.sq_l2Norm_partialSumPoly`,
  `Polynomial.l1Norm_partialSumPoly`, `Polynomial.derivative_partialSumPoly`,
  `Polynomial.sq_l2Norm_derivative_partialSumPoly`.
- `Polynomial.sq_l2Norm_derivative`, `Polynomial.l2Norm_derivative_le_of_natDegree_le`,
  `Polynomial.l2Norm_derivative_le`, `Polynomial.l2Norm_derivative_eq_iff`,
  `Polynomial.l2Norm_derivative_monomial`.
- `Polynomial.circleFlatDeviation`, `Polynomial.circleFlatDeviation_def`,
  `Polynomial.circleFlatDeviation_nonneg`, `Polynomial.circleFlatDeviation_le_iff`,
  `Polynomial.abs_norm_eval_div_l2Norm_sub_one_le`, `Polynomial.IsUltraflat`,
  `Polynomial.isUltraflat_def`, `Polynomial.isUltraflat_iff`, `Polynomial.IsLpFlat`,
  `Polynomial.isLpFlat_def`, `Polynomial.isLpFlat_iff`,
  `Polynomial.IsUltraflat.tendsto_circleSupNorm_div_l2Norm`, `Polynomial.IsUltraflat.isLpFlat`,
  `Polynomial.tendsto_circleAverage_sq_sub_one_of_tendsto_circleSupNorm`,
  `Polynomial.isLpFlat_of_tendsto_circleSupNorm`,
  `Polynomial.isUltraflat_of_tendsto_uniform_monomial`, `Polynomial.isUltraflat_X_pow`,
  `Polynomial.not_isUltraflat_const_one_add_X`.
- `Polynomial.IsLittlewoodPoly`, `Polynomial.isLittlewoodPoly_def`,
  `Polynomial.isLittlewoodPoly_iff`, `Polynomial.IsLittlewoodPoly.l2Norm_eq_sqrt`,
  `Polynomial.IsLittlewoodPoly.ne_zero`, `Polynomial.IsLittlewoodPoly.sqrt_le_circleSupNorm`,
  `Polynomial.isLittlewoodPoly_partialSumPoly_one`, `Polynomial.not_isLittlewoodPoly_one_one`,
  `Polynomial.ErdosNewmanUltraflatConjecture`, `Polynomial.erdosNewmanUltraflatConjecture_def`,
  `Polynomial.erdosNewmanUltraflatConjecture_iff`,
  `Polynomial.not_isUltraflat_of_erdosNewmanUltraflatConjecture`.
- `Polynomial.IsUnimodularPoly`, `Polynomial.isUnimodularPoly_def`,
  `Polynomial.isUnimodularPoly_iff`, `Polynomial.isUnimodularPoly_iff_exists_coeff`,
  `Polynomial.IsUnimodularPoly.ne_zero`, `Polynomial.IsUnimodularPoly.natDegree_eq`,
  `Polynomial.IsUnimodularPoly.degree_eq`, `Polynomial.IsUnimodularPoly.support_eq`,
  `Polynomial.IsUnimodularPoly.sq_l2Norm_eq`, `Polynomial.IsUnimodularPoly.l2Norm_eq_sqrt`,
  `Polynomial.IsUnimodularPoly.circleLpNorm_two_eq_sqrt`,
  `Polynomial.IsUnimodularPoly.mahlerMeasure_le_sqrt`,
  `Polynomial.IsUnimodularPoly.circleAverage_norm_eval_sq`,
  `Polynomial.IsUnimodularPoly.integral_norm_eval_exp_sq`,
  `Polynomial.IsUnimodularPoly.sqrt_le_circleSupNorm`,
  `Polynomial.IsUnimodularPoly.sInf_norm_eval_sphere_le_sqrt`,
  `Polynomial.isLittlewoodPoly_X_mul_iff`,
  `Polynomial.isUnimodularPoly_of_isLittlewoodPoly_X_mul`,
  `Polynomial.IsLittlewoodPoly.isUnimodularPoly_divX`,
  `Polynomial.isUnimodularPoly_one_add_X`, `Polynomial.isUnimodularPoly_sum_X_pow`,
  `Polynomial.not_isUnimodularPoly_zero`, `Polynomial.not_isUnimodularPoly_one_X`.
- `Polynomial.fejerDipPoly`, `Polynomial.fejerDipPoly_def`,
  `Polynomial.norm_eval_fejerDipPoly_eq`, `Polynomial.half_le_norm_eval_fejerDipPoly`,
  `Polynomial.norm_eval_fejerDipPoly_le_one`, `Polynomial.norm_eval_fejerDipPoly_one`,
  `Polynomial.one_sub_inv_two_mul_le_l2Norm_fejerDipPoly`, `Polynomial.l2Norm_fejerDipPoly_le_one`,
  `Polynomial.tendsto_circleSupNorm_div_l2Norm_fejerDipPoly`, `Polynomial.isLpFlat_fejerDipPoly`,
  `Polynomial.not_isUltraflat_fejerDipPoly`.
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

/-! ### Unit-Circle $L^\alpha$ Norm -/

section CircleLpNorm

/-- The unit-circle $L^\alpha$ norm
$\|p\|_\alpha = \bigl(\frac{1}{2\pi}\int_0^{2\pi} |p(e^{i\theta})|^\alpha\,d\theta\bigr)^{1/\alpha}$
of a complex polynomial. -/
@[expose] def circleLpNorm (p : ℂ[X]) (α : ℝ) : ℝ :=
  (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1) ^ α⁻¹

/-- Unfolding equation for `Polynomial.circleLpNorm`. -/
theorem circleLpNorm_def (p : ℂ[X]) (α : ℝ) :
    p.circleLpNorm α = (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1) ^ α⁻¹ := rfl

private lemma circleIntegrable_of_continuous {f : ℂ → ℝ}
    (hf : Continuous fun θ : ℝ ↦ f (circleMap 0 1 θ)) : CircleIntegrable f 0 1 :=
  (circleIntegrable_def f 0 1).mpr (hf.intervalIntegrable 0 (2 * π))

private lemma circleIntegrable_norm_eval_rpow (p : ℂ[X]) {α : ℝ} (hα : 0 < α) :
    CircleIntegrable (fun z : ℂ ↦ ‖p.eval z‖ ^ α) 0 1 :=
  circleIntegrable_of_continuous
    ((Real.continuous_rpow_const hα.le).comp (p.continuous.norm.comp (continuous_circleMap 0 1)))

private lemma circleAverage_norm_eval_rpow_nonneg (p : ℂ[X]) (α : ℝ) :
    0 ≤ Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1 :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The unit-circle $L^\alpha$ norm is nonnegative for every exponent $\alpha \in \mathbb{R}$. -/
theorem circleLpNorm_nonneg (p : ℂ[X]) (α : ℝ) : 0 ≤ p.circleLpNorm α :=
  Real.rpow_nonneg (circleAverage_norm_eval_rpow_nonneg p α) _

/-- For $\alpha > 0$, raising `p.circleLpNorm α` to the $\alpha$-th power recovers the unit-circle
average of $|p(z)|^\alpha$. -/
theorem circleLpNorm_rpow (p : ℂ[X]) {α : ℝ} (hα : 0 < α) :
    p.circleLpNorm α ^ α = Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1 :=
  Real.rpow_inv_rpow (circleAverage_norm_eval_rpow_nonneg p α) hα.ne'

/-- For $\alpha > 0$, the zero polynomial has unit-circle $L^\alpha$ norm zero. -/
@[simp, grind =] theorem circleLpNorm_zero {α : ℝ} (hα : 0 < α) :
    (0 : ℂ[X]).circleLpNorm α = 0 := by
  simp [circleLpNorm_def, Real.zero_rpow hα.ne', Real.circleAverage_const,
    Real.zero_rpow (inv_ne_zero hα.ne')]

/-- Negating a polynomial preserves its unit-circle $L^\alpha$ norm. -/
@[simp, grind =] theorem circleLpNorm_neg (p : ℂ[X]) (α : ℝ) :
    (-p).circleLpNorm α = p.circleLpNorm α := by
  simp [circleLpNorm_def]

/-- For $\alpha > 0$, the unit-circle $L^\alpha$ norm of a constant polynomial equals the modulus
of its constant. -/
@[simp, grind =] theorem circleLpNorm_C (c : ℂ) {α : ℝ} (hα : 0 < α) :
    (C c).circleLpNorm α = ‖c‖ := by
  rw [circleLpNorm_def]
  simp only [eval_C, Real.circleAverage_const]
  exact Real.rpow_rpow_inv (norm_nonneg c) hα.ne'

/-- For $\alpha > 0$, the unit-circle $L^\alpha$ norm of a monomial equals the modulus of its
coefficient. -/
@[simp, grind =] theorem circleLpNorm_monomial (n : ℕ) (c : ℂ) {α : ℝ} (hα : 0 < α) :
    (monomial n c).circleLpNorm α = ‖c‖ := by
  rw [circleLpNorm_def, Real.circleAverage_const_on_circle (a := ‖c‖ ^ α)]
  · exact Real.rpow_rpow_inv (norm_nonneg c) hα.ne'
  · intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    simp [eval_monomial, hz1]

/-- For $\alpha > 0$, every monomial power $X^n \in \mathbb{C}[X]$ has unit-circle $L^\alpha$ norm
equal to $1$. -/
@[simp, grind =] theorem circleLpNorm_X_pow (n : ℕ) {α : ℝ} (hα : 0 < α) :
    (X ^ n : ℂ[X]).circleLpNorm α = 1 := by
  rw [← monomial_one_right_eq_X_pow, circleLpNorm_monomial n 1 hα, norm_one]

/-- For $\alpha > 0$, the constant polynomial $1 \in \mathbb{C}[X]$ has unit-circle $L^\alpha$ norm
equal to $1$. -/
@[simp, grind =] theorem circleLpNorm_one {α : ℝ} (hα : 0 < α) :
    (1 : ℂ[X]).circleLpNorm α = 1 := by
  rw [← C_1, circleLpNorm_C 1 hα, norm_one]

/-- For $\alpha > 0$, the indeterminate $X \in \mathbb{C}[X]$ has unit-circle $L^\alpha$ norm
equal to $1$. -/
@[simp, grind =] theorem circleLpNorm_X {α : ℝ} (hα : 0 < α) :
    (X : ℂ[X]).circleLpNorm α = 1 := by
  rw [← monomial_one_one_eq_X, circleLpNorm_monomial 1 1 hα, norm_one]

/-- Scalar homogeneity of `Polynomial.circleLpNorm` for $\alpha > 0$ over any normed scalar field
acting on $\mathbb{C}$. -/
theorem circleLpNorm_smul {K : Type*} [NormedField K] [NormedAlgebra K ℂ] (c : K) (p : ℂ[X])
    {α : ℝ} (hα : 0 < α) : (c • p).circleLpNorm α = ‖c‖ * p.circleLpNorm α := by
  rw [circleLpNorm_def, circleLpNorm_def]
  have hfun : (fun z : ℂ ↦ ‖(c • p).eval z‖ ^ α) =
      fun z : ℂ ↦ (‖c‖ ^ α) • (‖p.eval z‖ ^ α) := by
    ext z
    rw [eval_smul, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), smul_eq_mul]
  rw [hfun, Real.circleAverage_fun_smul, smul_eq_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) α) (circleAverage_norm_eval_rpow_nonneg p α),
    Real.rpow_rpow_inv (norm_nonneg c) hα.ne']

/-- Left multiplication by a constant polynomial scales `circleLpNorm` by the modulus of the
constant for $\alpha > 0$. -/
@[simp, grind =] theorem circleLpNorm_C_mul (c : ℂ) (p : ℂ[X]) {α : ℝ} (hα : 0 < α) :
    (C c * p).circleLpNorm α = ‖c‖ * p.circleLpNorm α := by
  rw [← smul_eq_C_mul, circleLpNorm_smul c p hα]

/-- At exponent $\alpha = 1$, `p.circleLpNorm 1` equals the unit-circle average of $|p(z)|$. -/
theorem circleLpNorm_one_eq_circleAverage (p : ℂ[X]) :
    p.circleLpNorm 1 = Real.circleAverage (fun z ↦ ‖p.eval z‖) 0 1 := by
  simp [circleLpNorm_def]

/-- By Parseval's identity, the unit-circle $L^2$ norm coincides with `Polynomial.l2Norm`. -/
@[simp, grind =] theorem circleLpNorm_two (p : ℂ[X]) : p.circleLpNorm 2 = p.l2Norm := by
  rw [circleLpNorm_def]
  have hsq : (fun z : ℂ ↦ ‖p.eval z‖ ^ (2 : ℝ)) = fun z : ℂ ↦ ‖p.eval z‖ ^ 2 := by
    ext z; exact Real.rpow_two _
  rw [hsq, ← sq_l2Norm_eq_circleAverage, ← Real.rpow_two,
    Real.rpow_rpow_inv p.l2Norm_nonneg two_ne_zero]

/-- For every $\alpha > 0$, the unit-circle $L^\alpha$ norm is bounded above by the unit-circle
supremum norm. -/
theorem circleLpNorm_le_circleSupNorm (p : ℂ[X]) {α : ℝ} (hα : 0 < α) :
    p.circleLpNorm α ≤ p.circleSupNorm := by
  rw [circleLpNorm_def]
  have havg : Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1 ≤ p.circleSupNorm ^ α :=
    Real.circleAverage_mono_on_of_le_circle (circleIntegrable_norm_eval_rpow p hα) fun z hz ↦
      Real.rpow_le_rpow (norm_nonneg _) (norm_eval_le_circleSupNorm (by simpa using hz)) hα.le
  calc
    (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1) ^ α⁻¹
      ≤ (p.circleSupNorm ^ α) ^ α⁻¹ :=
        Real.rpow_le_rpow (circleAverage_norm_eval_rpow_nonneg p α) havg (inv_nonneg.mpr hα.le)
    _ = p.circleSupNorm := Real.rpow_rpow_inv p.circleSupNorm_nonneg hα.ne'

/-- If $|p(z)| \ge m \ge 0$ everywhere on the unit circle, then $m \le \|p\|_\alpha$ for every
$\alpha > 0$. -/
theorem le_circleLpNorm_of_le_norm_eval {p : ℂ[X]} {α m : ℝ} (hα : 0 < α) (hm : 0 ≤ m)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, m ≤ ‖p.eval z‖) : m ≤ p.circleLpNorm α := by
  rw [circleLpNorm_def]
  have havg : m ^ α ≤ Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1 := by
    rw [← Real.circleAverage_const (m ^ α) 0 1]
    refine Real.circleAverage_mono (circleIntegrable_const _ 0 1)
      (circleIntegrable_norm_eval_rpow p hα) fun z hz ↦ ?_
    exact Real.rpow_le_rpow hm (h z (by simpa using hz)) hα.le
  calc
    m = (m ^ α) ^ α⁻¹ := (Real.rpow_rpow_inv hm hα.ne').symm
    _ ≤ (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1) ^ α⁻¹ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hm α) havg (inv_nonneg.mpr hα.le)

/-- Monotonicity of unit-circle $L^\alpha$ norms in the exponent: if $0 < \alpha \le \beta$, then
$\|p\|_\alpha \le \|p\|_\beta$. -/
theorem circleLpNorm_mono (p : ℂ[X]) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    p.circleLpNorm α ≤ p.circleLpNorm β := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact le_rfl
  have hβ : 0 < β := hα.trans hlt
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hc_pos : 0 < c := lt_of_le_of_lt (p.circleLpNorm_nonneg β) hc
  have havgβ : Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ β) 0 1 ≤ c ^ β := by
    rw [← p.circleLpNorm_rpow hβ]
    exact Real.rpow_le_rpow (p.circleLpNorm_nonneg β) hc.le hβ.le
  have hw₁ : 0 ≤ α / β := div_nonneg hα.le hβ.le
  have hw₂ : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) |1|,
      (c ^ α)⁻¹ * ‖p.eval z‖ ^ α ≤ (α / β) * ((c ^ β)⁻¹ * ‖p.eval z‖ ^ β) + (1 - α / β) := by
    intro z _
    have hu : 0 ≤ (‖p.eval z‖ / c) ^ β := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hc_pos.le) β
    have hy := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hu zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hc_pos.le),
      mul_div_cancel₀ α hβ.ne', Real.div_rpow (norm_nonneg _) hc_pos.le,
      Real.div_rpow (norm_nonneg _) hc_pos.le] at hy
    simpa only [div_eq_inv_mul] using hy
  have hcontα : Continuous fun θ : ℝ ↦ ‖p.eval (circleMap 0 1 θ)‖ ^ α :=
    (Real.continuous_rpow_const hα.le).comp (p.continuous.norm.comp (continuous_circleMap 0 1))
  have hcontβ : Continuous fun θ : ℝ ↦ ‖p.eval (circleMap 0 1 θ)‖ ^ β :=
    (Real.continuous_rpow_const hβ.le).comp (p.continuous.norm.comp (continuous_circleMap 0 1))
  have hintL : CircleIntegrable (fun z : ℂ ↦ (c ^ α)⁻¹ * ‖p.eval z‖ ^ α) 0 1 :=
    circleIntegrable_of_continuous (continuous_const.mul hcontα)
  have hintR1 : CircleIntegrable (fun z : ℂ ↦ (α / β) * ((c ^ β)⁻¹ * ‖p.eval z‖ ^ β)) 0 1 :=
    circleIntegrable_of_continuous (continuous_const.mul (continuous_const.mul hcontβ))
  have hintR : CircleIntegrable
      (fun z : ℂ ↦ (α / β) * ((c ^ β)⁻¹ * ‖p.eval z‖ ^ β) + (1 - α / β)) 0 1 :=
    circleIntegrable_of_continuous
      ((continuous_const.mul (continuous_const.mul hcontβ)).add continuous_const)
  have hmono := Real.circleAverage_mono hintL hintR hpt
  rw [show (fun z : ℂ ↦ (c ^ α)⁻¹ * ‖p.eval z‖ ^ α) =
      fun z : ℂ ↦ (c ^ α)⁻¹ • (‖p.eval z‖ ^ α) by rfl,
    Real.circleAverage_fun_smul, smul_eq_mul,
    Real.circleAverage_fun_add hintR1 (circleIntegrable_const _ 0 1),
    Real.circleAverage_const,
    show (fun z : ℂ ↦ (α / β) * ((c ^ β)⁻¹ * ‖p.eval z‖ ^ β)) =
      fun z : ℂ ↦ ((α / β) * (c ^ β)⁻¹) • (‖p.eval z‖ ^ β) by ext z; simp [mul_assoc],
    Real.circleAverage_fun_smul, smul_eq_mul] at hmono
  have havg_div : (c ^ β)⁻¹ * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ β) 0 1 ≤ 1 := by
    rw [← div_eq_inv_mul]
    exact (div_le_one (Real.rpow_pos_of_pos hc_pos β)).mpr havgβ
  have havgα_div : (c ^ α)⁻¹ * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1 ≤ 1 := by
    have hstep : (α / β) * (c ^ β)⁻¹ * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ β) 0 1 ≤ α / β := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left havg_div hw₁).trans_eq (mul_one _)
    linarith
  have havgα : Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1 ≤ c ^ α := by
    rw [← div_eq_inv_mul] at havgα_div
    exact (div_le_one (Real.rpow_pos_of_pos hc_pos α)).mp havgα_div
  calc
    p.circleLpNorm α = (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ α) 0 1) ^ α⁻¹ := rfl
    _ ≤ (c ^ α) ^ α⁻¹ :=
      Real.rpow_le_rpow (circleAverage_norm_eval_rpow_nonneg p α) havgα (inv_nonneg.mpr hα.le)
    _ = c := Real.rpow_rpow_inv hc_pos.le hα.ne'

/-- Reverse $L^2$–$L^\alpha$–$L^\infty$ interpolation on the unit circle: for $0 < \alpha \le 2$,
$\|p\|_2^2 \le \|p\|_{\mathbb{T}}^{2 - \alpha} \|p\|_\alpha^\alpha$. -/
theorem l2Norm_sq_le_circleSupNorm_rpow_mul_circleLpNorm_rpow (p : ℂ[X]) {α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2) : p.l2Norm ^ 2 ≤ p.circleSupNorm ^ (2 - α) * p.circleLpNorm α ^ α := by
  rw [sq_l2Norm_eq_circleAverage, p.circleLpNorm_rpow hα]
  have hint2 : CircleIntegrable (fun z : ℂ ↦ ‖p.eval z‖ ^ 2) 0 1 :=
    circleIntegrable_of_continuous (by fun_prop)
  have hcontα : Continuous fun θ : ℝ ↦ ‖p.eval (circleMap 0 1 θ)‖ ^ α :=
    (Real.continuous_rpow_const hα.le).comp (p.continuous.norm.comp (continuous_circleMap 0 1))
  have hintR : CircleIntegrable (fun z : ℂ ↦ (p.circleSupNorm ^ (2 - α)) • (‖p.eval z‖ ^ α)) 0 1 :=
    circleIntegrable_of_continuous (by simp only [smul_eq_mul]; exact continuous_const.mul hcontα)
  rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
  refine Real.circleAverage_mono hint2 hintR fun z hz ↦ ?_
  rw [smul_eq_mul]
  by_cases hpz : ‖p.eval z‖ = 0
  · rw [hpz, sq, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg p.circleSupNorm_nonneg _)
      (Real.rpow_nonneg (le_refl 0) _)
  · have hpos : 0 < ‖p.eval z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpz)
    have hsplit : ‖p.eval z‖ ^ 2 = ‖p.eval z‖ ^ (2 - α) * ‖p.eval z‖ ^ α := by
      rw [← Real.rpow_two, ← Real.rpow_add hpos, sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (norm_eval_le_circleSupNorm (by simpa using hz))
        (sub_nonneg.mpr hα2))
      (Real.rpow_nonneg (norm_nonneg _) α)

end CircleLpNorm

/-! ### Partial-Sum Polynomials -/

section PartialSumPoly

/-- The $n$-th partial-sum polynomial $\sum_{m = 1}^n a_m X^m$ associated with a coefficient
sequence `a : ℕ → R`. -/
@[expose] def partialSumPoly {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) : R[X] :=
  ∑ m ∈ Finset.Icc 1 n, monomial m (a m)

/-- Unfolding equation for `Polynomial.partialSumPoly`. -/
theorem partialSumPoly_def {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    partialSumPoly a n = ∑ m ∈ Finset.Icc 1 n, monomial m (a m) := rfl

/-- The zeroth partial-sum polynomial is zero. -/
@[simp, grind =] theorem partialSumPoly_zero {R : Type*} [Semiring R] (a : ℕ → R) :
    partialSumPoly a 0 = 0 := by
  simp [partialSumPoly_def]

/-- Successor recurrence for `Polynomial.partialSumPoly`. -/
theorem partialSumPoly_succ {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    partialSumPoly a (n + 1) = partialSumPoly a n + monomial (n + 1) (a (n + 1)) := by
  rw [partialSumPoly_def, partialSumPoly_def,
    show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm]

/-- Coefficients of `Polynomial.partialSumPoly`. -/
@[simp, grind =] theorem coeff_partialSumPoly {R : Type*} [Semiring R] (a : ℕ → R) (n k : ℕ) :
    (partialSumPoly a n).coeff k = if 1 ≤ k ∧ k ≤ n then a k else 0 := by
  rw [partialSumPoly_def, finsetSum_coeff]
  simp_rw [coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  simp

/-- Evaluation of `Polynomial.partialSumPoly`. -/
@[simp, grind =] theorem eval_partialSumPoly {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) (z : R) :
    (partialSumPoly a n).eval z = ∑ m ∈ Finset.Icc 1 n, a m * z ^ m := by
  rw [partialSumPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun m _ ↦ eval_monomial

/-- Support inclusion for `Polynomial.partialSumPoly`. -/
theorem support_partialSumPoly_subset {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    (partialSumPoly a n).support ⊆ Finset.Icc 1 n := by
  intro k hk
  rw [mem_support_iff, coeff_partialSumPoly] at hk
  by_contra hnot
  rw [Finset.mem_Icc] at hnot
  simp [hnot] at hk

/-- Degree bound for `Polynomial.partialSumPoly`. -/
theorem natDegree_partialSumPoly_le {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    (partialSumPoly a n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_partialSumPoly]
    split_ifs with h
    · omega
    · rfl

/-- Squared coefficient $\ell^2$ seminorm of `Polynomial.partialSumPoly`. -/
@[simp, grind =] theorem sq_l2Norm_partialSumPoly {A : Type*} [SeminormedRing A] (a : ℕ → A)
    (n : ℕ) : (partialSumPoly a n).l2Norm ^ 2 = ∑ m ∈ Finset.Icc 1 n, ‖a m‖ ^ 2 := by
  rw [sq_l2Norm_eq_sum_of_support_subset _ (support_partialSumPoly_subset a n)]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [coeff_partialSumPoly, ite_eq_left (Finset.mem_Icc.mp hm)]

/-- Coefficient $\ell^1$ seminorm of `Polynomial.partialSumPoly`. -/
@[simp, grind =] theorem l1Norm_partialSumPoly {A : Type*} [SeminormedRing A] (a : ℕ → A) (n : ℕ) :
    (partialSumPoly a n).l1Norm = ∑ m ∈ Finset.Icc 1 n, ‖a m‖ := by
  rw [l1Norm_eq_sum_of_support_subset _ (support_partialSumPoly_subset a n)]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [coeff_partialSumPoly, ite_eq_left (Finset.mem_Icc.mp hm)]

/-- Formal derivative of `Polynomial.partialSumPoly`. -/
@[simp, grind =] theorem derivative_partialSumPoly {R : Type*} [CommSemiring R] (a : ℕ → R)
    (n : ℕ) : (partialSumPoly a n).derivative =
      ∑ m ∈ Finset.Icc 1 n, monomial (m - 1) ((m : R) * a m) := by
  rw [partialSumPoly_def, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [derivative_monomial, mul_comm]

end PartialSumPoly

/-! ### Exact $L^2$ Bernstein–Zygmund Derivative Inequality -/

section L2BernsteinZygmund

/-- **Exact $L^2$ derivative formula**:
$\|p'\|_2^2 = \sum_{k \in \mathrm{supp}(p)} k^2 |a_k|^2$ for every $p \in \mathbb{C}[X]$. -/
theorem sq_l2Norm_derivative (p : ℂ[X]) :
    p.derivative.l2Norm ^ 2 = ∑ k ∈ p.support, (k : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2 := by
  have hsub_deriv : p.derivative.support ⊆ Finset.range (p.natDegree + 1) := by
    intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact ((le_natDegree_of_mem_supp j hj).trans (natDegree_derivative_le p)).trans (Nat.sub_le _ _)
  have hsub_p : p.support ⊆ Finset.range (p.natDegree + 2) := by
    intro k hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_succ_of_le (le_natDegree_of_mem_supp k hk))
  rw [sq_l2Norm_eq_sum_of_support_subset _ hsub_deriv]
  calc
    ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.derivative.coeff j‖ ^ 2
      = ∑ j ∈ Finset.range (p.natDegree + 1), ((j + 1 : ℕ) : ℝ) ^ 2 * ‖p.coeff (j + 1)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_derivative, norm_mul, mul_pow, ← Nat.cast_succ, Complex.norm_natCast, mul_comm]
    _ = ∑ k ∈ Finset.range (p.natDegree + 2), (k : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2 := by
        symm
        rw [Finset.sum_range_succ' (fun k ↦ (k : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2),
          Nat.cast_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    _ = ∑ k ∈ p.support, (k : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2 := by
        symm
        refine Finset.sum_subset hsub_p fun k _ hk ↦ ?_
        rw [notMem_support_iff.mp hk, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Squared coefficient $\ell^2$ norm of the derivative of `Polynomial.partialSumPoly`. -/
@[grind =] theorem sq_l2Norm_derivative_partialSumPoly (a : ℕ → ℂ) (n : ℕ) :
    (partialSumPoly a n).derivative.l2Norm ^ 2 =
      ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * ‖a m‖ ^ 2 := by
  rw [sq_l2Norm_derivative]
  calc
    ∑ m ∈ (partialSumPoly a n).support, (m : ℝ) ^ 2 * ‖(partialSumPoly a n).coeff m‖ ^ 2
      = ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * ‖(partialSumPoly a n).coeff m‖ ^ 2 :=
        Finset.sum_subset (support_partialSumPoly_subset a n) fun m _ hm ↦ by
          rw [notMem_support_iff.mp hm, norm_zero, zero_pow two_ne_zero, mul_zero]
    _ = ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * ‖a m‖ ^ 2 :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [coeff_partialSumPoly, ite_eq_left (Finset.mem_Icc.mp hm)]

/-- **$L^2$ Bernstein–Zygmund inequality** (degree-bounded form): if $\deg p \le n$, then
$\|p'\|_2 \le n \|p\|_2$. -/
theorem l2Norm_derivative_le_of_natDegree_le {p : ℂ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    p.derivative.l2Norm ≤ (n : ℝ) * p.l2Norm := by
  rw [← sq_le_sq₀ p.derivative.l2Norm_nonneg (mul_nonneg (Nat.cast_nonneg n) p.l2Norm_nonneg),
    sq_l2Norm_derivative, mul_pow, sq_l2Norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr ((le_natDegree_of_mem_supp k hk).trans h)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2) (sq_nonneg _)

/-- **$L^2$ Bernstein–Zygmund inequality**: $\|p'\|_2 \le (\deg p) \|p\|_2$ for every
$p \in \mathbb{C}[X]$. -/
theorem l2Norm_derivative_le (p : ℂ[X]) : p.derivative.l2Norm ≤ (p.natDegree : ℝ) * p.l2Norm :=
  l2Norm_derivative_le_of_natDegree_le le_rfl

/-- **Equality characterization in the $L^2$ Bernstein–Zygmund inequality**: for $\deg p \le n$,
$\|p'\|_2 = n \|p\|_2$ holds if and only if $p$ has no terms of degree strictly less than $n$. -/
theorem l2Norm_derivative_eq_iff {p : ℂ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    p.derivative.l2Norm = (n : ℝ) * p.l2Norm ↔ ∀ k < n, p.coeff k = 0 := by
  rw [← sq_eq_sq₀ p.derivative.l2Norm_nonneg (mul_nonneg (Nat.cast_nonneg n) p.l2Norm_nonneg),
    sq_l2Norm_derivative, mul_pow, sq_l2Norm, Finset.mul_sum, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ p.support,
      0 ≤ (n : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2 - (k : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2 := fun k hk ↦ by
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr ((le_natDegree_of_mem_supp k hk).trans h)
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2)) (sq_nonneg _)
  have hsymm :
      (∑ k ∈ p.support, ((k : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2 - (n : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2)) = 0 ↔
      (∑ k ∈ p.support, ((n : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2 - (k : ℝ) ^ 2 * ‖p.coeff k‖ ^ 2)) = 0 := by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    simp_rw [neg_sub]
  rw [hsymm, Finset.sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro hall k hkn
    by_contra hne
    have hzero := hall k (mem_support_iff.mpr hne)
    rw [← sub_mul, mul_eq_zero] at hzero
    rcases hzero with hsq | hcoeff
    · have hkn_lt : (k : ℝ) < n := Nat.cast_lt.mpr hkn
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hcoeff))
  · intro hzero k hk
    have hle : k ≤ n := (le_natDegree_of_mem_supp k hk).trans h
    have hkeq : k = n := by
      by_contra hne
      exact mem_support_iff.mp hk (hzero k (lt_of_le_of_ne hle hne))
    subst hkeq
    ring

/-- Monomial sharpness of the $L^2$ Bernstein–Zygmund inequality. -/
@[simp, grind =] theorem l2Norm_derivative_monomial (n : ℕ) (c : ℂ) :
    (monomial n c).derivative.l2Norm = (n : ℝ) * (monomial n c).l2Norm :=
  (l2Norm_derivative_eq_iff (natDegree_monomial_le c)).mpr fun k hkn ↦ by
    rw [coeff_monomial_apply, ite_eq_right hkn.ne]

end L2BernsteinZygmund

/-! ### Ultraflatness, $L^\alpha$-Flatness, and Littlewood Polynomials -/

section Flatness

private lemma sphere_zero_one_nonempty : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩

/-- The unit-circle flatness deviation $\sup_{|z|=1} \bigl| |p(z)| / \|p\|_2 - 1 \bigr|$. -/
@[expose] def circleFlatDeviation (p : ℂ[X]) : ℝ :=
  sSup ((fun z : ℂ ↦ |‖p.eval z‖ / p.l2Norm - 1|) '' Metric.sphere 0 1)

/-- Unfolding equation for `Polynomial.circleFlatDeviation`. -/
theorem circleFlatDeviation_def (p : ℂ[X]) :
    p.circleFlatDeviation =
      sSup ((fun z : ℂ ↦ |‖p.eval z‖ / p.l2Norm - 1|) '' Metric.sphere 0 1) := rfl

/-- On the compact unit circle, `|‖p.eval z‖ / p.l2Norm - 1|` attains `p.circleFlatDeviation` as a
greatest element. -/
theorem isGreatest_circleFlatDeviation (p : ℂ[X]) :
    IsGreatest ((fun z : ℂ ↦ |‖p.eval z‖ / p.l2Norm - 1|) '' Metric.sphere 0 1)
      p.circleFlatDeviation := by
  have hcont : Continuous fun z : ℂ ↦ |‖p.eval z‖ / p.l2Norm - 1| := by fun_prop
  have hcomp : IsCompact ((fun z : ℂ ↦ |‖p.eval z‖ / p.l2Norm - 1|) '' Metric.sphere 0 1) :=
    (isCompact_sphere (0 : ℂ) 1).image hcont
  exact ⟨hcomp.sSup_mem (sphere_zero_one_nonempty.image _), fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Pointwise bound on the unit circle by `Polynomial.circleFlatDeviation`. -/
theorem abs_norm_eval_div_l2Norm_sub_one_le {p : ℂ[X]} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    |‖p.eval z‖ / p.l2Norm - 1| ≤ p.circleFlatDeviation :=
  p.isGreatest_circleFlatDeviation.2 ⟨z, hz, rfl⟩

/-- The unit-circle flatness deviation is nonnegative. -/
theorem circleFlatDeviation_nonneg (p : ℂ[X]) : 0 ≤ p.circleFlatDeviation :=
  (abs_nonneg _).trans (abs_norm_eval_div_l2Norm_sub_one_le (z := 1) (by simp))

/-- Upper-bound characterization of `Polynomial.circleFlatDeviation`. -/
theorem circleFlatDeviation_le_iff {p : ℂ[X]} {M : ℝ} :
    p.circleFlatDeviation ≤ M ↔ ∀ z ∈ Metric.sphere (0 : ℂ) 1, |‖p.eval z‖ / p.l2Norm - 1| ≤ M := by
  refine ⟨fun h z hz ↦ (abs_norm_eval_div_l2Norm_sub_one_le hz).trans h, fun h ↦ ?_⟩
  refine csSup_le (sphere_zero_one_nonempty.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- Every monomial power $X^n \in \mathbb{C}[X]$ has zero flatness deviation. -/
@[simp, grind =] theorem circleFlatDeviation_X_pow (n : ℕ) :
    (X ^ n : ℂ[X]).circleFlatDeviation = 0 := by
  refine le_antisymm (circleFlatDeviation_le_iff.mpr fun z hz ↦ ?_) (circleFlatDeviation_nonneg _)
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  simp [hz1]

/-- A sequence `P : ℕ → ℂ[X]` is **ultraflat** if $P_n \ne 0$ eventually and
$\sup_{|z|=1} \bigl| |P_n(z)| / \|P_n\|_2 - 1 \bigr| \to 0$ as $n \to \infty$. -/
@[expose] def IsUltraflat (P : ℕ → ℂ[X]) : Prop :=
  (∀ᶠ n in Filter.atTop, P n ≠ 0) ∧
    Filter.Tendsto (fun n ↦ (P n).circleFlatDeviation) Filter.atTop (nhds 0)

/-- Unfolding equation for `Polynomial.IsUltraflat`. -/
theorem isUltraflat_def (P : ℕ → ℂ[X]) :
    IsUltraflat P ↔
      (∀ᶠ n in Filter.atTop, P n ≠ 0) ∧
        Filter.Tendsto (fun n ↦ (P n).circleFlatDeviation) Filter.atTop (nhds 0) := Iff.rfl

/-- Epsilon-characterization of ultraflatness on the unit circle. -/
theorem isUltraflat_iff (P : ℕ → ℂ[X]) :
    IsUltraflat P ↔
      (∀ᶠ n in Filter.atTop, P n ≠ 0) ∧
        ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
          |‖(P n).eval z‖ / (P n).l2Norm - 1| ≤ ε := by
  rw [isUltraflat_def]
  refine and_congr_right fun _ ↦ ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro ht ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ circleFlatDeviation_le_iff.mp
      (by
        have h := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (P n).circleFlatDeviation_nonneg] at h
        exact h.le)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (P n).circleFlatDeviation_nonneg]
    exact lt_of_le_of_lt (circleFlatDeviation_le_iff.mpr (hN n hn)) (half_lt_self hε)

/-- A sequence `P : ℕ → ℂ[X]` is **$L^\alpha$-flat** if $P_n \ne 0$ eventually and
$\|P_n\|_\alpha / \|P_n\|_2 \to 1$ as $n \to \infty$. -/
@[expose] def IsLpFlat (α : ℝ) (P : ℕ → ℂ[X]) : Prop :=
  (∀ᶠ n in Filter.atTop, P n ≠ 0) ∧
    Filter.Tendsto (fun n ↦ (P n).circleLpNorm α / (P n).l2Norm) Filter.atTop (nhds 1)

/-- Unfolding equation for `Polynomial.IsLpFlat`. -/
theorem isLpFlat_def (α : ℝ) (P : ℕ → ℂ[X]) :
    IsLpFlat α P ↔
      (∀ᶠ n in Filter.atTop, P n ≠ 0) ∧
        Filter.Tendsto (fun n ↦ (P n).circleLpNorm α / (P n).l2Norm) Filter.atTop (nhds 1) :=
  Iff.rfl

/-- Epsilon-characterization of $L^\alpha$-flatness. -/
theorem isLpFlat_iff (α : ℝ) (P : ℕ → ℂ[X]) :
    IsLpFlat α P ↔
      (∀ᶠ n in Filter.atTop, P n ≠ 0) ∧
        ∀ ε > 0, ∀ᶠ n in Filter.atTop, |(P n).circleLpNorm α / (P n).l2Norm - 1| ≤ ε := by
  rw [isLpFlat_def]
  refine and_congr_right fun _ ↦ ?_
  rw [Metric.tendsto_atTop]
  constructor
  · intro ht ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have h := hN n hn
      rw [Real.dist_eq] at h
      exact h.le⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN n hn) (half_lt_self hε)

/-- Every ultraflat sequence satisfies $\|P_n\|_{\mathbb{T}} / \|P_n\|_2 \to 1$. -/
theorem IsUltraflat.tendsto_circleSupNorm_div_l2Norm {P : ℕ → ℂ[X]} (hP : IsUltraflat P) :
    Filter.Tendsto (fun n ↦ (P n).circleSupNorm / (P n).l2Norm) Filter.atTop (nhds 1) := by
  have hupper : Filter.Tendsto (fun n ↦ 1 + (P n).circleFlatDeviation) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hP.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hP.1] with n hn
    have hpos : 0 < (P n).l2Norm := l2Norm_pos_iff.mpr hn
    exact (one_le_div hpos).mpr (P n).l2Norm_le_circleSupNorm
  · filter_upwards [hP.1] with n hn
    have hpos : 0 < (P n).l2Norm := l2Norm_pos_iff.mpr hn
    rw [div_le_iff₀ hpos]
    refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    have hdev := abs_norm_eval_div_l2Norm_sub_one_le (p := P n) (mem_sphere_zero_iff_norm.mpr hz)
    have hle : ‖(P n).eval z‖ / (P n).l2Norm ≤ 1 + (P n).circleFlatDeviation := by
      linarith [(abs_le.mp hdev).2]
    exact (div_le_iff₀ hpos).mp hle

/-- If $P_n \ne 0$ eventually and $\|P_n\|_{\mathbb{T}} / \|P_n\|_2 \to 1$, then $P$ is
$L^\alpha$-flat for every $\alpha > 0$. -/
theorem isLpFlat_of_tendsto_circleSupNorm {P : ℕ → ℂ[X]}
    (hne : ∀ᶠ n in Filter.atTop, P n ≠ 0) {α : ℝ} (hα : 0 < α)
    (ht : Filter.Tendsto (fun n ↦ (P n).circleSupNorm / (P n).l2Norm) Filter.atTop (nhds 1)) :
    IsLpFlat α P := by
  refine ⟨hne, ?_⟩
  rcases le_or_gt α 2 with hα2 | h2α
  · have hlower :
        Filter.Tendsto (fun n ↦ ((P n).circleSupNorm / (P n).l2Norm) ^ (-(2 - α) / α))
          Filter.atTop (nhds 1) := by
      have h1 : (1 : ℝ) ^ (-(2 - α) / α) = 1 := Real.one_rpow _
      rw [← h1]
      exact ht.rpow_const (Or.inl one_ne_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [hne] with n hn
      have hpos : 0 < (P n).l2Norm := l2Norm_pos_iff.mpr hn
      have hsup_pos : 0 < (P n).circleSupNorm := circleSupNorm_pos_iff.mpr hn
      have hint := l2Norm_sq_le_circleSupNorm_rpow_mul_circleLpNorm_rpow (P n) hα hα2
      have hdiv_pos : 0 < (P n).circleSupNorm / (P n).l2Norm := div_pos hsup_pos hpos
      have hprod :
          1 ≤ ((P n).circleSupNorm / (P n).l2Norm) ^ (2 - α) *
            ((P n).circleLpNorm α / (P n).l2Norm) ^ α := by
        rw [Real.div_rpow (P n).circleSupNorm_nonneg hpos.le,
          Real.div_rpow ((P n).circleLpNorm_nonneg α) hpos.le, div_mul_div_comm,
          ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_two]
        exact (one_le_div (sq_pos_of_pos hpos)).mpr hint
      have hpow :
          ((P n).circleSupNorm / (P n).l2Norm) ^ (-(2 - α)) ≤
            ((P n).circleLpNorm α / (P n).l2Norm) ^ α := by
        rw [Real.rpow_neg hdiv_pos.le, inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hdiv_pos _)]
        exact hprod
      have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_pos.le _) hpow (inv_nonneg.mpr hα.le)
      rw [← Real.rpow_mul hdiv_pos.le, ← div_eq_mul_inv,
        Real.rpow_rpow_inv (div_nonneg ((P n).circleLpNorm_nonneg α) hpos.le) hα.ne'] at hfin
      exact hfin
    · filter_upwards [hne] with n hn
      have hpos : 0 < (P n).l2Norm := l2Norm_pos_iff.mpr hn
      have hle : (P n).circleLpNorm α ≤ (P n).l2Norm := by
        simpa only [circleLpNorm_two] using circleLpNorm_mono (P n) hα hα2
      exact (div_le_one hpos).mpr hle
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hne] with n hn
      have hpos : 0 < (P n).l2Norm := l2Norm_pos_iff.mpr hn
      have hge : (P n).l2Norm ≤ (P n).circleLpNorm α := by
        simpa only [circleLpNorm_two] using circleLpNorm_mono (P n) two_pos h2α.le
      exact (one_le_div hpos).mpr hge
    · filter_upwards [hne] with n hn
      have hpos : 0 < (P n).l2Norm := l2Norm_pos_iff.mpr hn
      exact div_le_div_of_nonneg_right (circleLpNorm_le_circleSupNorm (P n) hα) hpos.le

/-- Every ultraflat polynomial sequence is $L^\alpha$-flat for every $\alpha > 0$. -/
theorem IsUltraflat.isLpFlat {P : ℕ → ℂ[X]} (hP : IsUltraflat P) {α : ℝ} (hα : 0 < α) :
    IsLpFlat α P :=
  isLpFlat_of_tendsto_circleSupNorm hP.1 hα hP.tendsto_circleSupNorm_div_l2Norm

/-- Exact $L^2$ deviation identity on the unit circle for a nonzero polynomial:
$\frac{1}{2\pi}\int_0^{2\pi} (|p(e^{i\theta})| / \|p\|_2 - 1)^2\,d\theta
= 2\bigl(1 - \|p\|_1 / \|p\|_2\bigr)$. -/
theorem circleAverage_sq_norm_eval_div_l2Norm_sub_one {p : ℂ[X]} (hp : p ≠ 0) :
    Real.circleAverage (fun z ↦ (‖p.eval z‖ / p.l2Norm - 1) ^ 2) 0 1 =
      2 * (1 - p.circleLpNorm 1 / p.l2Norm) := by
  have hpos : 0 < p.l2Norm := l2Norm_pos_iff.mpr hp
  have hint2 : CircleIntegrable (fun z : ℂ ↦ (p.l2Norm ^ 2)⁻¹ • (‖p.eval z‖ ^ 2)) 0 1 :=
    circleIntegrable_of_continuous (by fun_prop)
  have hint1 : CircleIntegrable (fun z : ℂ ↦ (2 / p.l2Norm) • ‖p.eval z‖) 0 1 :=
    circleIntegrable_of_continuous (by fun_prop)
  have hint12 : CircleIntegrable
      (fun z : ℂ ↦ (p.l2Norm ^ 2)⁻¹ • (‖p.eval z‖ ^ 2) - (2 / p.l2Norm) • ‖p.eval z‖) 0 1 :=
    circleIntegrable_of_continuous (by fun_prop)
  have hexp : (fun z : ℂ ↦ (‖p.eval z‖ / p.l2Norm - 1) ^ 2) =
      fun z : ℂ ↦ ((p.l2Norm ^ 2)⁻¹ • (‖p.eval z‖ ^ 2) - (2 / p.l2Norm) • ‖p.eval z‖) + 1 := by
    ext z
    simp only [smul_eq_mul]
    field_simp [hpos.ne']
    ring
  rw [hexp, Real.circleAverage_fun_add hint12 (circleIntegrable_const _ 0 1),
    Real.circleAverage_fun_sub hint2 hint1, Real.circleAverage_fun_smul,
    Real.circleAverage_fun_smul, Real.circleAverage_const, smul_eq_mul, smul_eq_mul,
    ← sq_l2Norm_eq_circleAverage, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'),
    ← circleLpNorm_one_eq_circleAverage]
  ring

/-- If $P_n \ne 0$ eventually and $\|P_n\|_{\mathbb{T}} / \|P_n\|_2 \to 1$, then the unit-circle
mean-square deviation of $|P_n(z)| / \|P_n\|_2$ from $1$ tends to $0$. -/
theorem tendsto_circleAverage_sq_sub_one_of_tendsto_circleSupNorm {P : ℕ → ℂ[X]}
    (hne : ∀ᶠ n in Filter.atTop, P n ≠ 0)
    (ht : Filter.Tendsto (fun n ↦ (P n).circleSupNorm / (P n).l2Norm) Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n ↦ Real.circleAverage (fun z ↦ (‖(P n).eval z‖ / (P n).l2Norm - 1) ^ 2) 0 1)
      Filter.atTop (nhds 0) := by
  have hl1 : Filter.Tendsto (fun n ↦ (P n).circleLpNorm 1 / (P n).l2Norm) Filter.atTop (nhds 1) :=
    (isLpFlat_of_tendsto_circleSupNorm hne zero_lt_one ht).2
  have htarget :
      Filter.Tendsto (fun n ↦ 2 * (1 - (P n).circleLpNorm 1 / (P n).l2Norm))
        Filter.atTop (nhds 0) := by
    simpa only [sub_self, mul_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub hl1).const_mul 2
  refine htarget.congr' ?_
  filter_upwards [hne] with n hn
  exact (circleAverage_sq_norm_eval_div_l2Norm_sub_one hn).symm

/-- Uniform approximation of $P_n(z) / \|P_n\|_2$ on the unit circle by unimodular-modulus
monomials $c_n z^{d_n}$ ($|c_n| \to 1$) implies ultraflatness of $P$. -/
theorem isUltraflat_of_tendsto_uniform_monomial {P : ℕ → ℂ[X]}
    (hne : ∀ᶠ n in Filter.atTop, P n ≠ 0) (c : ℕ → ℂ) (d : ℕ → ℕ)
    (hc : Filter.Tendsto (fun n ↦ ‖c n‖) Filter.atTop (nhds 1))
    (hunif : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖(P n).eval z / ((P n).l2Norm : ℂ) - c n * z ^ (d n)‖ ≤ ε) :
    IsUltraflat P := by
  rw [isUltraflat_iff]
  refine ⟨hne, fun ε hε ↦ ?_⟩
  have hc_ev : ∀ᶠ n in Filter.atTop, |‖c n‖ - 1| ≤ ε / 2 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have h := hN n hn
      rw [Real.dist_eq] at h
      exact h.le⟩
  filter_upwards [hc_ev, hunif (ε / 2) (half_pos hε)] with n hcn hzn z hz
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hmon : ‖c n * z ^ (d n)‖ = ‖c n‖ := by simp [hz1]
  have hdiv : ‖(P n).eval z / ((P n).l2Norm : ℂ)‖ = ‖(P n).eval z‖ / (P n).l2Norm := by
    rw [norm_div, Complex.norm_of_nonneg (P n).l2Norm_nonneg]
  have h1 : |‖(P n).eval z‖ / (P n).l2Norm - ‖c n‖| ≤ ε / 2 := by
    rw [← hdiv, ← hmon]
    exact (abs_norm_sub_norm_le _ _).trans (hzn z hz)
  calc
    |‖(P n).eval z‖ / (P n).l2Norm - 1|
      = |(‖(P n).eval z‖ / (P n).l2Norm - ‖c n‖) + (‖c n‖ - 1)| := by ring_nf
    _ ≤ |‖(P n).eval z‖ / (P n).l2Norm - ‖c n‖| + |‖c n‖ - 1| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 hcn
    _ = ε := add_halves ε

/-- Positive non-vacuity witness: the monomial sequence $X^n$ is ultraflat. -/
theorem isUltraflat_X_pow : IsUltraflat (fun n ↦ (X : ℂ[X]) ^ n) := by
  refine ⟨Filter.Eventually.of_forall fun n ↦ pow_ne_zero n X_ne_zero, ?_⟩
  simpa only [circleFlatDeviation_X_pow] using tendsto_const_nhds

/-- Negative witness: the constant sequence $1 + X$ is not ultraflat. -/
theorem not_isUltraflat_const_one_add_X : ¬ IsUltraflat (fun _ ↦ (1 + X : ℂ[X])) := by
  intro h
  have h1 : (1 : ℝ) ≤ (1 + X : ℂ[X]).circleFlatDeviation := by
    have hpt := abs_norm_eval_div_l2Norm_sub_one_le (p := (1 + X : ℂ[X])) (z := -1) (by simp)
    simpa using hpt
  have h0 : (1 + X : ℂ[X]).circleFlatDeviation = 0 :=
    tendsto_nhds_unique tendsto_const_nhds h.2
  linarith

/-- Negative witness for $L^\alpha$-flatness: the constant sequence $1 + X$ is not $L^4$-flat. -/
theorem not_isLpFlat_four_const_one_add_X : ¬ IsLpFlat 4 (fun _ ↦ (1 + X : ℂ[X])) := by
  intro h
  have hdeg1 : (1 + X : ℂ[X]).natDegree = 1 := by
    rw [add_comm, ← C_1]; exact natDegree_X_add_C 1
  have hp : (1 + X : ℂ[X]).l2Norm ^ 2 = 2 := by
    rw [sq_l2Norm_eq_sum_range, hdeg1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_one]
    norm_num
  have hp2 : ((1 + X : ℂ[X]) ^ 2).l2Norm ^ 2 = 6 := by
    have hsq : (1 + X : ℂ[X]) ^ 2 = 1 + C 2 * X + X ^ 2 := by
      simp only [map_ofNat]; ring
    have hsub : ((1 + X : ℂ[X]) ^ 2).support ⊆ Finset.range 3 := by
      intro k hk
      rw [Finset.mem_range]
      have hle := le_natDegree_of_mem_supp k hk
      have hdeg : ((1 + X : ℂ[X]) ^ 2).natDegree ≤ 2 :=
        natDegree_pow_le.trans (by rw [hdeg1])
      omega
    rw [sq_l2Norm_eq_sum_of_support_subset _ hsub, hsq, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_one, coeff_X, coeff_X_pow]
    norm_num
  have h4 : (1 + X : ℂ[X]).circleLpNorm 4 ^ (4 : ℝ) = 6 := by
    rw [circleLpNorm_rpow _ (by norm_num : (0 : ℝ) < 4)]
    have hfun : (fun z : ℂ ↦ ‖(1 + X : ℂ[X]).eval z‖ ^ (4 : ℝ)) =
        fun z : ℂ ↦ ‖((1 + X : ℂ[X]) ^ 2).eval z‖ ^ 2 := by
      ext z
      rw [eval_pow, norm_pow, ← pow_mul, ← Real.rpow_natCast]
      norm_num
    rw [hfun, ← sq_l2Norm_eq_circleAverage, hp2]
  have hrat : (1 + X : ℂ[X]).circleLpNorm 4 / (1 + X : ℂ[X]).l2Norm = 1 :=
    tendsto_nhds_unique tendsto_const_nhds h.2
  have hl2_pos : 0 < (1 + X : ℂ[X]).l2Norm := by
    by_contra hle
    push Not at hle
    have hzero : (1 + X : ℂ[X]).l2Norm = 0 := le_antisymm hle (1 + X : ℂ[X]).l2Norm_nonneg
    rw [hzero, zero_pow two_ne_zero] at hp
    norm_num at hp
  have heq : (1 + X : ℂ[X]).circleLpNorm 4 = (1 + X : ℂ[X]).l2Norm :=
    (div_eq_one_iff_eq hl2_pos.ne').mp hrat
  rw [heq, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (1 + X : ℂ[X]).l2Norm ^ 4 = ((1 + X : ℂ[X]).l2Norm ^ 2) ^ 2 by ring, hp] at h4
  norm_num at h4

end Flatness

/-! ### Littlewood Polynomials and the Erdős–Newman Ultraflat Conjecture -/

section Littlewood

/-- A polynomial $p \in \mathbb{C}[X]$ is a **Littlewood polynomial** of degree $n$ (in the
$1$-indexed convention $\sum_{k=1}^n \varepsilon_k X^k$, $\varepsilon_k \in \{1, -1\}$) if its
coefficients on $\{1, \dots, n\}$ lie in $\{1, -1\}$ and all other coefficients vanish. -/
@[expose] def IsLittlewoodPoly (n : ℕ) (p : ℂ[X]) : Prop :=
  (∀ k ∈ Finset.Icc 1 n, p.coeff k = 1 ∨ p.coeff k = -1) ∧
    (∀ k ∉ Finset.Icc 1 n, p.coeff k = 0)

/-- Unfolding equation for `Polynomial.IsLittlewoodPoly`. -/
theorem isLittlewoodPoly_def (n : ℕ) (p : ℂ[X]) :
    IsLittlewoodPoly n p ↔
      (∀ k ∈ Finset.Icc 1 n, p.coeff k = 1 ∨ p.coeff k = -1) ∧
        (∀ k ∉ Finset.Icc 1 n, p.coeff k = 0) := Iff.rfl

/-- Explicit index characterization of `Polynomial.IsLittlewoodPoly`. -/
theorem isLittlewoodPoly_iff (n : ℕ) (p : ℂ[X]) :
    IsLittlewoodPoly n p ↔
      (∀ k, 1 ≤ k ∧ k ≤ n → p.coeff k = 1 ∨ p.coeff k = -1) ∧
        (∀ k, ¬(1 ≤ k ∧ k ≤ n) → p.coeff k = 0) := by
  simp only [isLittlewoodPoly_def, Finset.mem_Icc]

/-- Every Littlewood polynomial of degree $n$ has coefficient $\ell^2$ norm $\sqrt{n}$. -/
theorem IsLittlewoodPoly.l2Norm_eq_sqrt {n : ℕ} {p : ℂ[X]} (hp : IsLittlewoodPoly n p) :
    p.l2Norm = √(n : ℝ) := by
  have hsub : p.support ⊆ Finset.Icc 1 n := fun k hk ↦ by
    by_contra hnot
    exact mem_support_iff.mp hk (hp.2 k hnot)
  have hsq : p.l2Norm ^ 2 = (n : ℝ) := by
    rw [sq_l2Norm_eq_sum_of_support_subset _ hsub]
    calc
      ∑ k ∈ Finset.Icc 1 n, ‖p.coeff k‖ ^ 2 = ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rcases hp.1 k hk with h1 | h1 <;> simp [h1]
      _ = (n : ℝ) := by simp
  rw [← Real.sqrt_sq p.l2Norm_nonneg, hsq]

/-- Every Littlewood polynomial of degree $n \ge 1$ is nonzero. -/
theorem IsLittlewoodPoly.ne_zero {n : ℕ} {p : ℂ[X]} (hp : IsLittlewoodPoly n p) (hn : 1 ≤ n) :
    p ≠ 0 := by
  intro h0
  rcases hp.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) with h1 | h1
  · rw [h0, coeff_zero] at h1; exact zero_ne_one h1
  · rw [h0, coeff_zero] at h1; norm_num at h1

/-- Every Littlewood polynomial of degree $n$ satisfies $\sqrt{n} \le \|p\|_{\mathbb{T}}$. -/
theorem IsLittlewoodPoly.sqrt_le_circleSupNorm {n : ℕ} {p : ℂ[X]} (hp : IsLittlewoodPoly n p) :
    √(n : ℝ) ≤ p.circleSupNorm :=
  hp.l2Norm_eq_sqrt ▸ p.l2Norm_le_circleSupNorm

/-- Positive witness: the all-ones partial-sum polynomial $\sum_{k=1}^n X^k$ is a Littlewood
polynomial of degree $n$. -/
theorem isLittlewoodPoly_partialSumPoly_one (n : ℕ) :
    IsLittlewoodPoly n (partialSumPoly (fun _ ↦ (1 : ℂ)) n) := by
  rw [isLittlewoodPoly_iff]
  exact ⟨fun k hk ↦ Or.inl (by rw [coeff_partialSumPoly, ite_eq_left hk]),
    fun k hk ↦ by rw [coeff_partialSumPoly, ite_eq_right hk]⟩

/-- Negative witness: the constant polynomial $1$ is not a Littlewood polynomial of degree $1$. -/
theorem not_isLittlewoodPoly_one_one : ¬ IsLittlewoodPoly 1 (1 : ℂ[X]) := by
  intro h
  have h0 := h.2 0 (by simp)
  simp at h0

/-- **Erdős–Newman ultraflatness conjecture** (open problem; canonical (under standard Lean axioms)
`Prop`):
there exists a uniform constant $c > 0$ such that every Littlewood polynomial $p$ of degree
$n \ge 2$ satisfies $\|p\|_{\mathbb{T}} > (1 + c)\sqrt{n}$. -/
@[expose] def ErdosNewmanUltraflatConjecture : Prop :=
  ∃ c > 0, ∀ n ≥ 2, ∀ p : ℂ[X], IsLittlewoodPoly n p → (1 + c) * √(n : ℝ) < p.circleSupNorm

/-- Unfolding equation for `Polynomial.ErdosNewmanUltraflatConjecture`. -/
theorem erdosNewmanUltraflatConjecture_def :
    ErdosNewmanUltraflatConjecture ↔
      ∃ c > 0, ∀ n ≥ 2, ∀ p : ℂ[X], IsLittlewoodPoly n p →
        (1 + c) * √(n : ℝ) < p.circleSupNorm := Iff.rfl

/-- Normalized ratio form of `Polynomial.ErdosNewmanUltraflatConjecture`. -/
theorem erdosNewmanUltraflatConjecture_iff :
    ErdosNewmanUltraflatConjecture ↔
      ∃ c > 0, ∀ n ≥ 2, ∀ p : ℂ[X], IsLittlewoodPoly n p →
        1 + c < p.circleSupNorm / p.l2Norm := by
  rw [erdosNewmanUltraflatConjecture_def]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦
    forall₂_congr fun n hn ↦ forall₂_congr fun p hp ↦ ?_
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [hp.l2Norm_eq_sqrt, lt_div_iff₀ hpos]

/-- Conditional consequence of `Polynomial.ErdosNewmanUltraflatConjecture`: no sequence of
Littlewood polynomials of degrees $d_n \ge 2$ can be ultraflat. -/
theorem not_isUltraflat_of_erdosNewmanUltraflatConjecture
    (hEN : ErdosNewmanUltraflatConjecture) {P : ℕ → ℂ[X]} {d : ℕ → ℕ}
    (hd : ∀ᶠ n in Filter.atTop, 2 ≤ d n)
    (hL : ∀ᶠ n in Filter.atTop, IsLittlewoodPoly (d n) (P n)) : ¬ IsUltraflat P := by
  intro hU
  obtain ⟨c, hc, hbound⟩ := erdosNewmanUltraflatConjecture_iff.mp hEN
  have ht := hU.tendsto_circleSupNorm_div_l2Norm
  have hlt : ∀ᶠ n in Filter.atTop, (P n).circleSupNorm / (P n).l2Norm < 1 + c :=
    ht.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + c))
  have hcontra : ∀ᶠ (n : ℕ) in Filter.atTop, False := by
    filter_upwards [hd, hL, hlt] with n hdn hLn hltn
    exact not_lt_of_gt (hbound (d n) hdn (P n) hLn) hltn
  obtain ⟨n, hn⟩ := hcontra.exists
  exact hn

end Littlewood

/-! ### Unimodular Polynomials and Littlewood Shifts -/

section UnimodularPoly

/-- A polynomial $p \in \mathbb{C}[X]$ is **unimodular** of degree $n$ ($p \in \mathcal{K}_n$) if
$|p_k| = 1$ for all $0 \le k \le n$ and $p_k = 0$ for all $k > n$. -/
@[expose] def IsUnimodularPoly (n : ℕ) (p : ℂ[X]) : Prop :=
  (∀ k ≤ n, ‖p.coeff k‖ = 1) ∧ ∀ k > n, p.coeff k = 0

/-- Unfolding equation for `Polynomial.IsUnimodularPoly`. -/
theorem isUnimodularPoly_def (n : ℕ) (p : ℂ[X]) :
    IsUnimodularPoly n p ↔ p.natDegree ≤ n ∧ ∀ k ≤ n, ‖p.coeff k‖ = 1 := by
  rw [IsUnimodularPoly, natDegree_le_iff_coeff_eq_zero, and_comm]

/-- Coefficient characterization of `Polynomial.IsUnimodularPoly`. -/
@[grind =] theorem isUnimodularPoly_iff (n : ℕ) (p : ℂ[X]) :
    IsUnimodularPoly n p ↔ (∀ k ≤ n, ‖p.coeff k‖ = 1) ∧ ∀ k > n, p.coeff k = 0 := Iff.rfl

/-- Characterization of `Polynomial.IsUnimodularPoly` by existence of unimodular coefficients
$a_0, \dots, a_n \in \mathbb{C}$ with $p = \sum_{k=0}^n a_k X^k$. -/
theorem isUnimodularPoly_iff_exists_coeff {n : ℕ} {p : ℂ[X]} :
    IsUnimodularPoly n p ↔
      ∃ a : ℕ → ℂ, (∀ k ≤ n, ‖a k‖ = 1) ∧ p = ∑ k ∈ Finset.range (n + 1), C (a k) * X ^ k := by
  rw [isUnimodularPoly_iff]
  constructor
  · rintro ⟨hnorm, hzero⟩
    exact ⟨p.coeff, hnorm, p.as_sum_range_C_mul_X_pow'
      (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hzero))⟩
  · rintro ⟨a, ha, rfl⟩
    have hcoeff : ∀ k : ℕ,
        (∑ j ∈ Finset.range (n + 1), C (a j) * X ^ j).coeff k =
          if k ≤ n then a k else 0 := fun k ↦ by
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp
    exact ⟨fun k hk ↦ by rw [hcoeff k, ite_eq_left hk]; exact ha k hk,
      fun k hk ↦ by rw [hcoeff k, ite_eq_right (not_le_of_gt hk)]⟩

/-- Every unimodular polynomial is nonzero. -/
theorem IsUnimodularPoly.ne_zero {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) : p ≠ 0 :=
  fun h0 ↦ (zero_ne_one : (0 : ℝ) ≠ 1) <| by simpa [h0] using hp.1 0 (Nat.zero_le n)

/-- Every unimodular polynomial of parameter $n$ has exact natural degree $n$. -/
theorem IsUnimodularPoly.natDegree_eq {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    p.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hp.2) fun hn0 ↦
    (zero_ne_one : (0 : ℝ) ≠ 1) <| by simpa [hn0] using hp.1 n le_rfl

/-- Every unimodular polynomial of parameter $n$ has exact algebraic degree $n$. -/
theorem IsUnimodularPoly.degree_eq {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    p.degree = n := by
  rw [degree_eq_natDegree hp.ne_zero, hp.natDegree_eq]

/-- The support of any unimodular polynomial $p \in \mathcal{K}_n$ is `{0, 1, ..., n}`. -/
theorem IsUnimodularPoly.support_eq {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    p.support = Finset.range (n + 1) := by
  ext k
  rw [mem_support_iff, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨fun hk ↦ ?_, fun hk h0 ↦ ?_⟩
  · by_contra! hgt; exact hk (hp.2 k hgt)
  · have h1 := hp.1 k hk; simp [h0] at h1

/-- Every unimodular polynomial of degree $n$ has squared $\ell^2$ norm $n + 1$. -/
theorem IsUnimodularPoly.sq_l2Norm_eq {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    p.l2Norm ^ 2 = (n : ℝ) + 1 := by
  rw [p.sq_l2Norm_eq_sum_range, hp.natDegree_eq]
  exact (Finset.sum_congr rfl fun k hk ↦ by
    rw [hp.1 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), one_pow]).trans (by simp)

/-- Every unimodular polynomial of degree $n$ has coefficient $\ell^2$ norm $\sqrt{n + 1}$. -/
theorem IsUnimodularPoly.l2Norm_eq_sqrt {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    p.l2Norm = √((n : ℝ) + 1) := by
  rw [← Real.sqrt_sq p.l2Norm_nonneg, hp.sq_l2Norm_eq]

/-- Every unimodular polynomial of degree $n$ has unit-circle $L^2$ norm $\sqrt{n + 1}$. -/
theorem IsUnimodularPoly.circleLpNorm_two_eq_sqrt {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    p.circleLpNorm 2 = √((n : ℝ) + 1) := by
  rw [circleLpNorm_two, hp.l2Norm_eq_sqrt]

/-- Every unimodular polynomial of degree $n$ satisfies Landau's bound $M(p) \le \sqrt{n + 1}$. -/
theorem IsUnimodularPoly.mahlerMeasure_le_sqrt {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    p.mahlerMeasure ≤ √((n : ℝ) + 1) :=
  hp.l2Norm_eq_sqrt ▸ p.mahlerMeasure_le_l2Norm

/-- Parseval circle-average formula $\frac{1}{2\pi}\int_0^{2\pi} |p(e^{it})|^2\,\mathrm{d}t = n + 1$
for $p \in \mathcal{K}_n$. -/
theorem IsUnimodularPoly.circleAverage_norm_eval_sq {n : ℕ} {p : ℂ[X]}
    (hp : IsUnimodularPoly n p) :
    Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 = (n : ℝ) + 1 := by
  rw [← p.sq_l2Norm_eq_circleAverage, hp.sq_l2Norm_eq]

/-- Parseval integral formula $\int_0^{2\pi} |p(e^{it})|^2\,\mathrm{d}t = 2\pi(n + 1)$ for
$p \in \mathcal{K}_n$. -/
theorem IsUnimodularPoly.integral_norm_eval_exp_sq {n : ℕ} {p : ℂ[X]}
    (hp : IsUnimodularPoly n p) :
    ∫ t in (0 : ℝ)..(2 * π), ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 =
      2 * π * ((n : ℝ) + 1) := by
  have havg := hp.circleAverage_norm_eval_sq
  rw [Real.circleAverage_def, smul_eq_mul] at havg
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * π), ‖p.eval (circleMap 0 1 θ)‖ ^ 2) =
        ∫ t in (0 : ℝ)..(2 * π), ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [circleMap_zero, mul_comm]
  rw [hcongr, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at havg
  exact havg

/-- Lower bound $\sqrt{n + 1} \le \|p\|_{\mathbb{T}}$ on the unit-circle maximum of any
unimodular polynomial $p \in \mathcal{K}_n$. -/
theorem IsUnimodularPoly.sqrt_le_circleSupNorm {n : ℕ} {p : ℂ[X]} (hp : IsUnimodularPoly n p) :
    √((n : ℝ) + 1) ≤ p.circleSupNorm :=
  hp.l2Norm_eq_sqrt ▸ p.l2Norm_le_circleSupNorm

/-- Upper bound $\inf_{|z|=1} |p(z)| \le \sqrt{n + 1}$ on the unit-circle minimum of any
unimodular polynomial $p \in \mathcal{K}_n$. -/
theorem IsUnimodularPoly.sInf_norm_eval_sphere_le_sqrt {n : ℕ} {p : ℂ[X]}
    (hp : IsUnimodularPoly n p) :
    sInf ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1) ≤ √((n : ℝ) + 1) := by
  set S : Set ℝ := (fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1
  have hne : S.Nonempty := ⟨‖p.eval 1‖, 1, by simp, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
  have hm_nonneg : 0 ≤ sInf S := le_csInf hne (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)
  have hle : sInf S ≤ p.circleLpNorm 2 :=
    le_circleLpNorm_of_le_norm_eval two_pos hm_nonneg fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩
  rwa [p.circleLpNorm_two, hp.l2Norm_eq_sqrt] at hle

/-- Shifting $p$ by $X$ gives a $1$-indexed Littlewood polynomial iff $\deg p \le n$ and
$p_0, \dots, p_n \in \{1, -1\}$. -/
theorem isLittlewoodPoly_X_mul_iff (n : ℕ) (p : ℂ[X]) :
    IsLittlewoodPoly (n + 1) (X * p) ↔
      p.natDegree ≤ n ∧ ∀ k ≤ n, p.coeff k = 1 ∨ p.coeff k = -1 := by
  rw [isLittlewoodPoly_iff, natDegree_le_iff_coeff_eq_zero]
  refine ⟨fun ⟨hmem, hzero⟩ ↦
      ⟨fun k hk ↦ by simpa only [coeff_X_mul] using hzero (k + 1) (by omega),
       fun k hk ↦ by simpa only [coeff_X_mul] using hmem (k + 1) ⟨by omega, by omega⟩⟩,
    fun ⟨hzero, hmem⟩ ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa only [coeff_X_mul] using hmem m (by omega)
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simpa only [coeff_X_mul] using hzero m (by omega)

/-- If $X p$ is a $1$-indexed Littlewood polynomial of degree $n + 1$, then $p$ is unimodular. -/
theorem isUnimodularPoly_of_isLittlewoodPoly_X_mul {n : ℕ} {p : ℂ[X]}
    (hp : IsLittlewoodPoly (n + 1) (X * p)) : IsUnimodularPoly n p := by
  obtain ⟨hdeg, hcoeff⟩ := (isLittlewoodPoly_X_mul_iff n p).mp hp
  rw [isUnimodularPoly_def]
  exact ⟨hdeg, fun k hk ↦ by rcases hcoeff k hk with h1 | h1 <;> simp [h1]⟩

/-- Dividing a $1$-indexed Littlewood polynomial of degree $n + 1$ by $X$ gives a polynomial in
$\mathcal{K}_n$. -/
theorem IsLittlewoodPoly.isUnimodularPoly_divX {n : ℕ} {p : ℂ[X]}
    (hp : IsLittlewoodPoly (n + 1) p) : IsUnimodularPoly n p.divX := by
  rw [isLittlewoodPoly_iff] at hp; rw [isUnimodularPoly_iff]
  exact ⟨fun k hk ↦ by
      rw [coeff_divX]; rcases hp.1 (k + 1) ⟨by omega, by omega⟩ with h1 | h1 <;> simp [h1],
    fun k hk ↦ by rw [coeff_divX]; exact hp.2 (k + 1) (by omega)⟩

/-- Concrete membership witness: $1 + X$ is a unimodular polynomial of degree $1$. -/
theorem isUnimodularPoly_one_add_X : IsUnimodularPoly 1 (1 + X : ℂ[X]) := by
  rw [isUnimodularPoly_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp
    · simp [coeff_one, coeff_X]
  · rw [coeff_add, coeff_one, coeff_X]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega]

/-- Positive witness: the Dirichlet geometric polynomial $\sum_{k=0}^n X^k$ is unimodular of
degree $n$. -/
theorem isUnimodularPoly_sum_X_pow (n : ℕ) :
    IsUnimodularPoly n (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k) := by
  have hcoeff : ∀ j : ℕ,
      (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).coeff j = if j ≤ n then 1 else 0 := fun j ↦ by
    rw [finsetSum_coeff]; simp_rw [coeff_X_pow]; rw [Finset.sum_ite_eq]; simp
  exact ⟨fun j hj ↦ by rw [hcoeff j, ite_eq_left hj, norm_one],
    fun j hj ↦ by rw [hcoeff j, ite_eq_right (not_le_of_gt hj)]⟩

/-- Non-membership witness: the zero polynomial is never unimodular. -/
theorem not_isUnimodularPoly_zero (n : ℕ) : ¬ IsUnimodularPoly n (0 : ℂ[X]) :=
  fun h ↦ h.ne_zero rfl

/-- Nonzero non-membership witness: $X$ is not unimodular of degree $1$. -/
theorem not_isUnimodularPoly_one_X : ¬ IsUnimodularPoly 1 (X : ℂ[X]) :=
  fun h ↦ by simpa using h.1 0 (Nat.zero_le 1)

end UnimodularPoly

/-! ### Fejér-Dip Separation Family -/

section FejerDip

/-- The $m$-th **Fejér-dip polynomial**
$Q_m(X) = X^{m - 1} - \frac{1}{2 m^2}\bigl(\sum_{k=0}^{m-1} X^k\bigr)^2 \in \mathbb{C}[X]$,
which separates $L^\alpha$-flatness (for all $\alpha > 0$) and $\|Q_m\|_{\mathbb{T}} / \|Q_m\|_2
\to 1$ from ultraflatness. -/
@[expose] def fejerDipPoly (m : ℕ) : ℂ[X] :=
  X ^ (m - 1) - C ((1 / (2 * (m : ℝ) ^ 2) : ℝ) : ℂ) * (∑ k ∈ Finset.range m, X ^ k) ^ 2

/-- Unfolding equation for `Polynomial.fejerDipPoly`. -/
theorem fejerDipPoly_def (m : ℕ) :
    fejerDipPoly m =
      X ^ (m - 1) - C ((1 / (2 * (m : ℝ) ^ 2) : ℝ) : ℂ) * (∑ k ∈ Finset.range m, X ^ k) ^ 2 := rfl

private lemma sum_range_pow_sq_eq_pow_mul_norm_sq {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ k ∈ Finset.range m, z ^ k) ^ 2 =
      z ^ (m - 1) * ((‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : starRingEnd ℂ (∑ k ∈ Finset.range m, z ^ k) * z ^ (m - 1) =
      ∑ k ∈ Finset.range m, z ^ k := by
    have hz_mul : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    rw [map_sum, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range m, (starRingEnd ℂ (z ^ k)) * z ^ (m - 1) = z ^ (m - 1 - k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hadd : k + (m - 1 - k) = m - 1 := by omega
      conv_lhs => rw [← hadd]
      rw [map_pow, pow_add, ← mul_assoc, ← mul_pow, hz_mul, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_range_reflect (fun k ↦ z ^ k) m
  have hnorm : ((‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 : ℝ) : ℂ) =
      (∑ k ∈ Finset.range m, z ^ k) * starRingEnd ℂ (∑ k ∈ Finset.range m, z ^ k) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  calc
    (∑ k ∈ Finset.range m, z ^ k) ^ 2
      = (∑ k ∈ Finset.range m, z ^ k) *
          (starRingEnd ℂ (∑ k ∈ Finset.range m, z ^ k) * z ^ (m - 1)) := by
        rw [hconj, sq]
    _ = z ^ (m - 1) * ((‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 : ℝ) : ℂ) := by
        rw [hnorm]; ring

private lemma norm_sum_range_pow_le {m : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ k ∈ Finset.range m, z ^ k‖ ≤ m := by
  calc
    ‖∑ k ∈ Finset.range m, z ^ k‖ ≤ ∑ k ∈ Finset.range m, ‖z ^ k‖ := norm_sum_le _ _
    _ = (m : ℝ) := by simp [hz]

private lemma one_sub_inv_two_mul_pos {m : ℕ} (hm : 1 ≤ m) :
    (0 : ℝ) < 1 - 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hle : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  linarith

/-- Exact unit-circle modulus formula for `Polynomial.fejerDipPoly`: for $m \ge 1$ and $|z| = 1$,
$|Q_m(z)| = 1 - \bigl|\sum_{k=0}^{m-1} z^k\bigr|^2 / (2 m^2)$. -/
theorem norm_eval_fejerDipPoly_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(fejerDipPoly m).eval z‖ = 1 - ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
  have heval : (fejerDipPoly m).eval z =
      z ^ (m - 1) * (((1 - ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 / (2 * (m : ℝ) ^ 2) : ℝ) : ℂ)) := by
    rw [fejerDipPoly_def, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_finsetSum]
    simp_rw [eval_pow, eval_X]
    rw [sum_range_pow_sq_eq_pow_mul_norm_sq hm hz]
    push_cast
    ring
  have hnonneg : 0 ≤ 1 - ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hle : ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_range_pow_le hz) 2
    have hdiv : ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 / (2 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  rw [heval, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_of_nonneg hnonneg]

/-- Lower bound $1/2 \le |Q_m(z)|$ on the unit circle for $m \ge 1$. -/
theorem half_le_norm_eval_fejerDipPoly {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    1 / 2 ≤ ‖(fejerDipPoly m).eval z‖ := by
  rw [norm_eval_fejerDipPoly_eq hm hz]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hle : ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 ≤ (m : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_range_pow_le hz) 2
  have hdiv : ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 / (2 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  linarith

/-- Upper bound $|Q_m(z)| \le 1$ on the unit circle for $m \ge 1$. -/
theorem norm_eval_fejerDipPoly_le_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(fejerDipPoly m).eval z‖ ≤ 1 := by
  rw [norm_eval_fejerDipPoly_eq hm hz]
  have hnonneg : 0 ≤ ‖∑ k ∈ Finset.range m, z ^ k‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by positivity
  linarith

/-- The Fejér dip at $z = 1$: $|Q_m(1)| = 1/2$ for every $m \ge 1$. -/
theorem norm_eval_fejerDipPoly_one {m : ℕ} (hm : 1 ≤ m) :
    ‖(fejerDipPoly m).eval 1‖ = 1 / 2 := by
  rw [norm_eval_fejerDipPoly_eq hm norm_one]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  field_simp [hm0]
  ring

/-- Unit-circle supremum upper bound $\|Q_m\|_{\mathbb{T}} \le 1$ for $m \ge 1$. -/
theorem circleSupNorm_fejerDipPoly_le_one {m : ℕ} (hm : 1 ≤ m) :
    (fejerDipPoly m).circleSupNorm ≤ 1 :=
  circleSupNorm_le_iff.mpr fun _ hz ↦ norm_eval_fejerDipPoly_le_one hm hz

/-- Upper bound $\|Q_m\|_2 \le 1$ for $m \ge 1$. -/
theorem l2Norm_fejerDipPoly_le_one {m : ℕ} (hm : 1 ≤ m) : (fejerDipPoly m).l2Norm ≤ 1 :=
  (fejerDipPoly m).l2Norm_le_circleSupNorm.trans (circleSupNorm_fejerDipPoly_le_one hm)

/-- Lower bound $1 - \frac{1}{2m} \le \|Q_m\|_2$ for $m \ge 1$, obtained via
$\|Q_m\|_1 = 1 - \frac{1}{2m}$ and Parseval's identity for $\sum_{k=0}^{m-1} X^k$. -/
theorem one_sub_inv_two_mul_le_l2Norm_fejerDipPoly {m : ℕ} (hm : 1 ≤ m) :
    1 - 1 / (2 * (m : ℝ)) ≤ (fejerDipPoly m).l2Norm := by
  let D : ℂ[X] := ∑ k ∈ Finset.range m, X ^ k
  have hD_l2 : D.l2Norm ^ 2 = (m : ℝ) := by
    have hsub : D.support ⊆ Finset.range m := fun k hk ↦ by
      rw [mem_support_iff, finsetSum_coeff] at hk
      by_contra hnot
      refine hk (Finset.sum_eq_zero fun j hj ↦ ?_)
      rw [coeff_X_pow, ite_eq_right (fun hjk : k = j ↦ hnot (hjk ▸ hj))]
    rw [sq_l2Norm_eq_sum_of_support_subset _ hsub]
    calc
      ∑ k ∈ Finset.range m, ‖D.coeff k‖ ^ 2 = ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hcoeff : D.coeff k = 1 := by
            simp only [D, finsetSum_coeff, coeff_X_pow]
            rw [Finset.sum_ite_eq _ k (fun _ ↦ (1 : ℂ)), ite_eq_left hk]
          simp [hcoeff]
      _ = (m : ℝ) := by simp
  have hD_avg : Real.circleAverage (fun z ↦ ‖D.eval z‖ ^ 2) 0 1 = (m : ℝ) := by
    rw [← sq_l2Norm_eq_circleAverage, hD_l2]
  have hD_int : CircleIntegrable (fun z : ℂ ↦ (2 * (m : ℝ) ^ 2)⁻¹ • (‖D.eval z‖ ^ 2)) 0 1 :=
    circleIntegrable_of_continuous (by fun_prop)
  have hcongr : Real.circleAverage (fun z ↦ ‖(fejerDipPoly m).eval z‖) 0 1 =
      Real.circleAverage (fun z ↦ 1 - (2 * (m : ℝ) ^ 2)⁻¹ • (‖D.eval z‖ ^ 2)) 0 1 := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    rw [norm_eval_fejerDipPoly_eq hm hz1, smul_eq_mul, ← div_eq_inv_mul]
    have hDeval : D.eval z = ∑ k ∈ Finset.range m, z ^ k := by
      simp [D, eval_finsetSum]
    rw [hDeval]
  have hl1 : (fejerDipPoly m).circleLpNorm 1 = 1 - 1 / (2 * (m : ℝ)) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [circleLpNorm_one_eq_circleAverage, hcongr,
      Real.circleAverage_fun_sub (circleIntegrable_const _ 0 1) hD_int,
      Real.circleAverage_const, Real.circleAverage_fun_smul, smul_eq_mul, hD_avg]
    field_simp [hm0]
  have hmono : (fejerDipPoly m).circleLpNorm 1 ≤ (fejerDipPoly m).l2Norm := by
    simpa only [circleLpNorm_two] using
      circleLpNorm_mono (fejerDipPoly m) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  exact hl1 ▸ hmono

/-- The Fejér-dip family satisfies $\|Q_m\|_{\mathbb{T}} / \|Q_m\|_2 \to 1$ as $m \to \infty$. -/
theorem tendsto_circleSupNorm_div_l2Norm_fejerDipPoly :
    Filter.Tendsto (fun m ↦ (fejerDipPoly m).circleSupNorm / (fejerDipPoly m).l2Norm)
      Filter.atTop (nhds 1) := by
  have hden : Filter.Tendsto (fun m : ℕ ↦ 1 - 1 / (2 * (m : ℝ))) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * (m : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hupper : Filter.Tendsto (fun m : ℕ ↦ 1 / (1 - 1 / (2 * (m : ℝ)))) Filter.atTop (nhds 1) := by
    simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hpos : 0 < (fejerDipPoly m).l2Norm :=
      lt_of_lt_of_le (one_sub_inv_two_mul_pos hm) (one_sub_inv_two_mul_le_l2Norm_fejerDipPoly hm)
    exact (one_le_div hpos).mpr (fejerDipPoly m).l2Norm_le_circleSupNorm
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    calc
      (fejerDipPoly m).circleSupNorm / (fejerDipPoly m).l2Norm
        ≤ 1 / (fejerDipPoly m).l2Norm :=
          div_le_div_of_nonneg_right (circleSupNorm_fejerDipPoly_le_one hm)
            (fejerDipPoly m).l2Norm_nonneg
      _ ≤ 1 / (1 - 1 / (2 * (m : ℝ))) :=
          one_div_le_one_div_of_le (one_sub_inv_two_mul_pos hm)
            (one_sub_inv_two_mul_le_l2Norm_fejerDipPoly hm)

/-- The Fejér-dip family is $L^\alpha$-flat for every $\alpha > 0$. -/
theorem isLpFlat_fejerDipPoly {α : ℝ} (hα : 0 < α) : IsLpFlat α fejerDipPoly := by
  have hne : ∀ᶠ m in Filter.atTop, fejerDipPoly m ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    rw [← l2Norm_pos_iff]
    exact lt_of_lt_of_le (one_sub_inv_two_mul_pos hm)
      (one_sub_inv_two_mul_le_l2Norm_fejerDipPoly hm)
  exact isLpFlat_of_tendsto_circleSupNorm hne hα tendsto_circleSupNorm_div_l2Norm_fejerDipPoly

/-- **Fejér-dip separation**: the Fejér-dip family is not ultraflat, even though it is
$L^\alpha$-flat for every $\alpha > 0$ and satisfies $\|Q_m\|_{\mathbb{T}} / \|Q_m\|_2 \to 1$. -/
theorem not_isUltraflat_fejerDipPoly : ¬ IsUltraflat fejerDipPoly := by
  intro hU
  have hlt : ∀ᶠ m in Filter.atTop, (fejerDipPoly m).circleFlatDeviation < 1 / 3 :=
    hU.2.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨m, hm2, hm_lt⟩ := (Filter.eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩).and hlt |>.exists
  have hm1 : 1 ≤ m := by omega
  have h34 : (3 : ℝ) / 4 ≤ (fejerDipPoly m).l2Norm := by
    have hinv : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    linarith [one_sub_inv_two_mul_le_l2Norm_fejerDipPoly hm1]
  have hdiv : (1 / 2 : ℝ) / (fejerDipPoly m).l2Norm ≤ 2 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hdev : (1 / 3 : ℝ) ≤ (fejerDipPoly m).circleFlatDeviation := by
    have hpt := abs_norm_eval_div_l2Norm_sub_one_le (p := fejerDipPoly m) (z := 1) (by simp)
    rw [norm_eval_fejerDipPoly_one hm1] at hpt
    have hneg : 1 / 3 ≤ 1 - (1 / 2 : ℝ) / (fejerDipPoly m).l2Norm := by linarith
    have habs : 1 - (1 / 2 : ℝ) / (fejerDipPoly m).l2Norm ≤
        |(1 / 2 : ℝ) / (fejerDipPoly m).l2Norm - 1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact (hneg.trans habs).trans hpt
  linarith

end FejerDip

end Polynomial
