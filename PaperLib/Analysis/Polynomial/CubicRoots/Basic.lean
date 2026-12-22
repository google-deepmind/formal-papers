module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Vieta Trigonometric Roots and Parametric Continuity for Real Cubics

This module extends Mathlib's `Cubic ℝ` (`Mathlib.Algebra.CubicDiscriminant`) with Vieta's
trigonometric parametrization of the three ordered real roots of a real cubic polynomial
$P(X) = a X^3 + b X^2 + c X + d$, together with algebraic syzygies, ordering and double-root
degenerations, complete polynomial factorization, nodal sign intervals, uniqueness of the ordered
real root triple, parametric continuity across arbitrary topological spaces, and explicit
benchmark and hypothesis-sharpness witnesses:

1. **Depressed cubic covariants and discriminant syzygy**: `Cubic.deltaZero`, `Cubic.deltaOne`,
   `Cubic.twentySeven_mul_sq_mul_discr`, `Cubic.deltaZero_nonneg_of_discr_nonneg`,
   `Cubic.deltaZero_pos_of_discr_pos`, and
   `Cubic.deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero`.
2. **Vieta's trigonometric angle and ordered real root functions**: `Cubic.vietaRatio`,
   `Cubic.vietaAngle`, `Cubic.realRoot1`, `Cubic.realRoot2`, `Cubic.realRoot3`, and range bounds
   `Cubic.vietaRatio_mem_Icc`, `Cubic.vietaRatio_mem_Ioo_of_discr_pos`,
   `Cubic.vietaAngle_mem_Icc`, `Cubic.vietaAngle_mem_Ioo_of_discr_pos`, and
   `Cubic.cos_three_mul_vietaAngle`.
3. **Ordering and double-root coalescence**: `Cubic.realRoot1_le_realRoot2`,
   `Cubic.realRoot2_le_realRoot3`, `Cubic.realRoot1_lt_realRoot2_of_discr_pos`,
   `Cubic.realRoot2_lt_realRoot3_of_discr_pos`, boundary double-root formulas for `P.discr = 0`
   (`Cubic.realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos`,
   `Cubic.realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg`), and the simple-root criterion
   `Cubic.realRoot1_lt_realRoot2_and_lt_realRoot3_iff`.
4. **Trigonometric symmetric identities and cubic factorization**:
   `Real.cos_add_two_pi_div_three_sum`, `Real.cos_add_two_pi_div_three_mul_sum`,
   `Real.cos_add_two_pi_div_three_prod`, Vieta root relations `Cubic.sum_realRoots`,
   `Cubic.mul_add_mul_realRoots`, `Cubic.prod_realRoots`, polynomial factorization
   `Cubic.toPoly_eq_mul_realRoots`, and evaluation formula `Cubic.eval_toPoly_eq_mul_realRoots`.
5. **Root characterization, sign intervals, and ordered uniqueness**:
   `Cubic.eval_toPoly_eq_zero_iff`, open-interval sign lemmas, `Cubic.eval_toPoly_neg_iff`,
   `Cubic.eval_toPoly_pos_iff`, `Cubic.eq_realRoots_of_toPoly_eq`, and
   `Cubic.eq_realRoots_of_lt_of_eval_eq_zero`.
6. **Parametric continuity and benchmark witnesses**: `Cubic.continuousOn_realRoot1`,
   `Cubic.continuousOn_realRoot2`, `Cubic.continuousOn_realRoot3`, together with the split
   rational witness `Cubic.splitRationalWitness_spec`, casus-irreducibilis witness
   `Cubic.casusIrreducibilisWitness_spec`, boundary double-root witness
   `Cubic.boundaryDoubleRootWitness_spec`, and negative-discriminant sharpness witness
   `Cubic.negDiscrWitness_spec`.

## Main declarations

- `Cubic.deltaZero`, `Cubic.deltaOne`, `Cubic.twentySeven_mul_sq_mul_discr`,
  `Cubic.deltaZero_pos_of_discr_pos`.
- `Cubic.vietaRatio`, `Cubic.vietaAngle`, `Cubic.realRoot1`, `Cubic.realRoot2`, `Cubic.realRoot3`.
- `Cubic.vietaRatio_mem_Icc`, `Cubic.vietaRatio_mem_Ioo_of_discr_pos`,
  `Cubic.vietaAngle_mem_Icc`, `Cubic.vietaAngle_mem_Ioo_of_discr_pos`.
- `Cubic.realRoot1_le_realRoot2`, `Cubic.realRoot2_le_realRoot3`,
  `Cubic.realRoot1_lt_realRoot2_of_discr_pos`, `Cubic.realRoot2_lt_realRoot3_of_discr_pos`,
  `Cubic.realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos`,
  `Cubic.realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg`,
  `Cubic.realRoot1_lt_realRoot2_and_lt_realRoot3_iff`.
- `Real.cos_add_two_pi_div_three_sum`, `Real.cos_add_two_pi_div_three_mul_sum`,
  `Real.cos_add_two_pi_div_three_prod`, `Cubic.toPoly_eq_mul_realRoots`,
  `Cubic.eval_toPoly_eq_mul_realRoots`.
- `Cubic.eval_toPoly_eq_zero_iff`, `Cubic.eval_toPoly_neg_iff`, `Cubic.eval_toPoly_pos_iff`,
  `Cubic.eq_realRoots_of_toPoly_eq`, `Cubic.eq_realRoots_of_lt_of_eval_eq_zero`.
- `Cubic.continuousOn_realRoot1`, `Cubic.continuousOn_realRoot2`, `Cubic.continuousOn_realRoot3`.
- `Cubic.splitRationalWitness_spec`, `Cubic.casusIrreducibilisWitness_spec`,
  `Cubic.boundaryDoubleRootWitness_spec`, `Cubic.negDiscrWitness_spec`.

## References

* Valentin Pellhammer, *Oscillating Shock Profiles in Relativistic Fluid Dynamics*,
  arXiv:2301.11743 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial

/-! ### Elementary Symmetric Identities for Phase-Shifted Cosines -/

namespace Real

private lemma cos_two_pi_div_three : cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : sin (2 * Real.pi / 3) = sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, sin_pi_sub, sin_pi_div_three]

private lemma cos_four_pi_div_three : cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, cos_add_pi, cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : sin (4 * Real.pi / 3) = -(sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, sin_add_pi, sin_pi_div_three]

/-- First Vieta trigonometric identity: the sum of $\cos(\theta + 2\pi/3)$, $\cos(\theta + 4\pi/3)$,
and $\cos\theta$ vanishes identically for every $\theta \in \mathbb{R}$. -/
theorem cos_add_two_pi_div_three_sum (θ : ℝ) :
    cos (θ + 2 * Real.pi / 3) + cos (θ + 4 * Real.pi / 3) + cos θ = 0 := by
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  ring

/-- Second Vieta trigonometric identity: the pairwise product sum of $\cos(\theta + 2\pi/3)$,
$\cos(\theta + 4\pi/3)$, and $\cos\theta$ equals $-3/4$ for every $\theta \in \mathbb{R}$. -/
theorem cos_add_two_pi_div_three_mul_sum (θ : ℝ) :
    cos (θ + 2 * Real.pi / 3) * cos (θ + 4 * Real.pi / 3) +
      cos (θ + 2 * Real.pi / 3) * cos θ + cos (θ + 4 * Real.pi / 3) * cos θ = -3 / 4 := by
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hcs : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  linear_combination -(1 / 4) * sin θ ^ 2 * h3 - (3 / 4) * hcs

/-- Third Vieta trigonometric identity: the product of $\cos(\theta + 2\pi/3)$,
$\cos(\theta + 4\pi/3)$, and $\cos\theta$ equals $\frac{1}{4}\cos(3\theta)$ for every
$\theta \in \mathbb{R}$. -/
theorem cos_add_two_pi_div_three_prod (θ : ℝ) :
    cos (θ + 2 * Real.pi / 3) * cos (θ + 4 * Real.pi / 3) * cos θ = (1 / 4) * cos (3 * θ) := by
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three, cos_three_mul]
  have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hcs : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  linear_combination -(1 / 4) * sin θ ^ 2 * cos θ * h3 - (3 / 4) * cos θ * hcs

end Real

namespace Cubic

open Polynomial

/-! ### Depressed Cubic Covariants and Discriminant Syzygy -/

/-- The weight-$2$ depressed cubic covariant $\Delta_0(P) = b^2 - 3 a c$ of a real cubic
$P(X) = a X^3 + b X^2 + c X + d$. -/
def deltaZero (P : Cubic ℝ) : ℝ :=
  P.b ^ 2 - 3 * P.a * P.c

/-- Definitional unfolding of `Cubic.deltaZero`. -/
theorem deltaZero_def (P : Cubic ℝ) : P.deltaZero = P.b ^ 2 - 3 * P.a * P.c :=
  rfl

@[simp, grind =]
theorem deltaZero_mk (a b c d : ℝ) : (⟨a, b, c, d⟩ : Cubic ℝ).deltaZero = b ^ 2 - 3 * a * c :=
  rfl

@[simp, grind =]
theorem deltaZero_zero : (0 : Cubic ℝ).deltaZero = 0 := by
  change (⟨0, 0, 0, 0⟩ : Cubic ℝ).deltaZero = 0
  simp

/-- The weight-$3$ depressed cubic covariant $\Delta_1(P) = 2 b^3 - 9 a b c + 27 a^2 d$ of a real
cubic $P(X) = a X^3 + b X^2 + c X + d$. -/
def deltaOne (P : Cubic ℝ) : ℝ :=
  2 * P.b ^ 3 - 9 * P.a * P.b * P.c + 27 * P.a ^ 2 * P.d

/-- Definitional unfolding of `Cubic.deltaOne`. -/
theorem deltaOne_def (P : Cubic ℝ) :
    P.deltaOne = 2 * P.b ^ 3 - 9 * P.a * P.b * P.c + 27 * P.a ^ 2 * P.d :=
  rfl

@[simp, grind =]
theorem deltaOne_mk (a b c d : ℝ) :
    (⟨a, b, c, d⟩ : Cubic ℝ).deltaOne = 2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d :=
  rfl

@[simp, grind =]
theorem deltaOne_zero : (0 : Cubic ℝ).deltaOne = 0 := by
  change (⟨0, 0, 0, 0⟩ : Cubic ℝ).deltaOne = 0
  simp

@[simp, grind =]
theorem discr_mk (a b c d : ℝ) :
    (⟨a, b, c, d⟩ : Cubic ℝ).discr =
      b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d :=
  rfl

@[simp, grind =]
theorem eval_toPoly (P : Cubic ℝ) (z : ℝ) :
    P.toPoly.eval z = P.a * z ^ 3 + P.b * z ^ 2 + P.c * z + P.d := by
  simp [Cubic.toPoly]

/-- Universal algebraic syzygy relating `Cubic.discr` to the depressed covariants `Cubic.deltaZero`
and `Cubic.deltaOne`: $27 a^2 \,\mathrm{disc}(P) = 4 \Delta_0(P)^3 - \Delta_1(P)^2$. -/
theorem twentySeven_mul_sq_mul_discr (P : Cubic ℝ) :
    27 * P.a ^ 2 * P.discr = 4 * P.deltaZero ^ 3 - P.deltaOne ^ 2 := by
  simp only [discr, deltaZero, deltaOne]
  ring

/-- Nonnegativity of $\Delta_0(P)$ whenever $\mathrm{disc}(P) \ge 0$. -/
theorem deltaZero_nonneg_of_discr_nonneg {P : Cubic ℝ} (hdisc : 0 ≤ P.discr) :
    0 ≤ P.deltaZero := by
  have h1 : 0 ≤ 27 * P.a ^ 2 * P.discr := mul_nonneg (by positivity) hdisc
  have h2 : 0 ≤ P.deltaZero ^ 3 := by
    have hsyz := twentySeven_mul_sq_mul_discr P
    have hsq : 0 ≤ P.deltaOne ^ 2 := sq_nonneg P.deltaOne
    linarith
  by_contra! hneg
  have hcube : P.deltaZero ^ 3 < 0 := Odd.pow_neg (by decide) hneg
  linarith

/-- Strict positivity of $\Delta_0(P)$ whenever $a \neq 0$ and $\mathrm{disc}(P) > 0$. -/
theorem deltaZero_pos_of_discr_pos {P : Cubic ℝ} (ha : P.a ≠ 0) (hdisc : 0 < P.discr) :
    0 < P.deltaZero := by
  have h1 : 0 < 27 * P.a ^ 2 * P.discr := by positivity
  have h2 : 0 < P.deltaZero ^ 3 := by
    have hsyz := twentySeven_mul_sq_mul_discr P
    have hsq : 0 ≤ P.deltaOne ^ 2 := sq_nonneg P.deltaOne
    linarith
  by_contra! hle
  have hcube : P.deltaZero ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
  linarith

/-- Strict positivity of $\Delta_0(P)$ on the simple-plus-double-root boundary where
$\mathrm{disc}(P) = 0$ and $\Delta_1(P) \neq 0$. -/
theorem deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero {P : Cubic ℝ}
    (hdisc : P.discr = 0) (hΔ₁ : P.deltaOne ≠ 0) : 0 < P.deltaZero := by
  have hsyz := twentySeven_mul_sq_mul_discr P
  rw [hdisc, mul_zero] at hsyz
  have hsq : 0 < P.deltaOne ^ 2 := sq_pos_of_ne_zero hΔ₁
  have hcube : 0 < P.deltaZero ^ 3 := by linarith
  by_contra! hle
  have hle3 : P.deltaZero ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
  linarith

private lemma sq_two_mul_sqrt_deltaZero_cube {P : Cubic ℝ} (hΔ₀ : 0 ≤ P.deltaZero) :
    (2 * Real.sqrt P.deltaZero ^ 3) ^ 2 = 4 * P.deltaZero ^ 3 :=
  calc
    (2 * Real.sqrt P.deltaZero ^ 3) ^ 2 = 4 * (Real.sqrt P.deltaZero ^ 2) ^ 3 := by ring
    _ = 4 * P.deltaZero ^ 3 := by rw [Real.sq_sqrt hΔ₀]

/-! ### Vieta's Trigonometric Angle and Ordered Real Root Functions -/

/-- Vieta's normalized cubic ratio $\rho(P) = -\Delta_1(P) / (2 (\sqrt{\Delta_0(P)})^3)$. -/
def vietaRatio (P : Cubic ℝ) : ℝ :=
  -P.deltaOne / (2 * Real.sqrt P.deltaZero ^ 3)

/-- Definitional unfolding of `Cubic.vietaRatio`. -/
theorem vietaRatio_def (P : Cubic ℝ) :
    P.vietaRatio = -P.deltaOne / (2 * Real.sqrt P.deltaZero ^ 3) :=
  rfl

@[simp, grind =]
theorem vietaRatio_zero : (0 : Cubic ℝ).vietaRatio = 0 := by
  simp [vietaRatio]

/-- Vieta's trisection angle $\theta(P) = \frac{1}{3}\arccos(\rho(P)) \in [0, \pi/3]$. -/
def vietaAngle (P : Cubic ℝ) : ℝ :=
  Real.arccos P.vietaRatio / 3

/-- Definitional unfolding of `Cubic.vietaAngle`. -/
theorem vietaAngle_def (P : Cubic ℝ) : P.vietaAngle = Real.arccos P.vietaRatio / 3 :=
  rfl

@[simp, grind =]
theorem vietaAngle_zero : (0 : Cubic ℝ).vietaAngle = Real.pi / 6 := by
  rw [vietaAngle, vietaRatio_zero, Real.arccos_zero]
  ring

/-- The smallest real root $w_1(P) = (-b + 2\sqrt{\Delta_0(P)}\cos(\theta(P) + 2\pi/3)) / (3a)$ of
a real cubic $P$ with $a > 0$, $\mathrm{disc}(P) \ge 0$, and $\Delta_0(P) > 0$. -/
def realRoot1 (P : Cubic ℝ) : ℝ :=
  (-P.b + 2 * Real.sqrt P.deltaZero * Real.cos (P.vietaAngle + 2 * Real.pi / 3)) / (3 * P.a)

/-- Definitional unfolding of `Cubic.realRoot1`. -/
theorem realRoot1_def (P : Cubic ℝ) :
    P.realRoot1 =
      (-P.b + 2 * Real.sqrt P.deltaZero * Real.cos (P.vietaAngle + 2 * Real.pi / 3)) /
        (3 * P.a) :=
  rfl

/-- The middle real root $w_2(P) = (-b + 2\sqrt{\Delta_0(P)}\cos(\theta(P) + 4\pi/3)) / (3a)$ of a
real cubic $P$ with $a > 0$, $\mathrm{disc}(P) \ge 0$, and $\Delta_0(P) > 0$. -/
def realRoot2 (P : Cubic ℝ) : ℝ :=
  (-P.b + 2 * Real.sqrt P.deltaZero * Real.cos (P.vietaAngle + 4 * Real.pi / 3)) / (3 * P.a)

/-- Definitional unfolding of `Cubic.realRoot2`. -/
theorem realRoot2_def (P : Cubic ℝ) :
    P.realRoot2 =
      (-P.b + 2 * Real.sqrt P.deltaZero * Real.cos (P.vietaAngle + 4 * Real.pi / 3)) /
        (3 * P.a) :=
  rfl

/-- The largest real root $w_3(P) = (-b + 2\sqrt{\Delta_0(P)}\cos(\theta(P))) / (3a)$ of a real
cubic $P$ with $a > 0$, $\mathrm{disc}(P) \ge 0$, and $\Delta_0(P) > 0$. -/
def realRoot3 (P : Cubic ℝ) : ℝ :=
  (-P.b + 2 * Real.sqrt P.deltaZero * Real.cos P.vietaAngle) / (3 * P.a)

/-- Definitional unfolding of `Cubic.realRoot3`. -/
theorem realRoot3_def (P : Cubic ℝ) :
    P.realRoot3 = (-P.b + 2 * Real.sqrt P.deltaZero * Real.cos P.vietaAngle) / (3 * P.a) :=
  rfl

/-- Whenever $\mathrm{disc}(P) \ge 0$ and $\Delta_0(P) > 0$, Vieta's ratio lies in $[-1, 1]$. -/
theorem vietaRatio_mem_Icc {P : Cubic ℝ} (hdisc : 0 ≤ P.discr) (hΔ₀ : 0 < P.deltaZero) :
    P.vietaRatio ∈ Set.Icc (-1) 1 := by
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hD : 0 < 2 * Real.sqrt P.deltaZero ^ 3 := by positivity
  have hsq : (-P.deltaOne) ^ 2 ≤ (2 * Real.sqrt P.deltaZero ^ 3) ^ 2 := by
    rw [sq_two_mul_sqrt_deltaZero_cube hΔ₀.le]
    have hsyz := twentySeven_mul_sq_mul_discr P
    have hnn : 0 ≤ 27 * P.a ^ 2 * P.discr := mul_nonneg (by positivity) hdisc
    linarith
  have habs := abs_le_of_sq_le_sq' hsq hD.le
  rw [vietaRatio, Set.mem_Icc, le_div_iff₀ hD, div_le_iff₀ hD]
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Whenever $a \neq 0$ and $\mathrm{disc}(P) > 0$, Vieta's ratio lies strictly in $(-1, 1)$. -/
theorem vietaRatio_mem_Ioo_of_discr_pos {P : Cubic ℝ} (ha : P.a ≠ 0) (hdisc : 0 < P.discr) :
    P.vietaRatio ∈ Set.Ioo (-1) 1 := by
  have hΔ₀ : 0 < P.deltaZero := deltaZero_pos_of_discr_pos ha hdisc
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hD : 0 < 2 * Real.sqrt P.deltaZero ^ 3 := by positivity
  have hsq : (-P.deltaOne) ^ 2 < (2 * Real.sqrt P.deltaZero ^ 3) ^ 2 := by
    rw [sq_two_mul_sqrt_deltaZero_cube hΔ₀.le]
    have hsyz := twentySeven_mul_sq_mul_discr P
    have hpos : 0 < 27 * P.a ^ 2 * P.discr := by positivity
    linarith
  have habs := abs_lt_of_sq_lt_sq' hsq hD.le
  rw [vietaRatio, Set.mem_Ioo, lt_div_iff₀ hD, div_lt_iff₀ hD]
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Whenever $\mathrm{disc}(P) \ge 0$ and $\Delta_0(P) > 0$, Vieta's angle lies in
$[0, \pi / 3]$. -/
theorem vietaAngle_mem_Icc {P : Cubic ℝ} (hdisc : 0 ≤ P.discr) (hΔ₀ : 0 < P.deltaZero) :
    P.vietaAngle ∈ Set.Icc 0 (Real.pi / 3) := by
  have hr := vietaRatio_mem_Icc hdisc hΔ₀
  have hlo : 0 ≤ Real.arccos P.vietaRatio := by
    simpa only [Real.arccos_one] using Real.arccos_le_arccos hr.2
  have hhi : Real.arccos P.vietaRatio ≤ Real.pi := by
    simpa only [Real.arccos_neg_one] using Real.arccos_le_arccos hr.1
  rw [vietaAngle, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Whenever $a \neq 0$ and $\mathrm{disc}(P) > 0$, Vieta's angle lies strictly in
$(0, \pi / 3)$. -/
theorem vietaAngle_mem_Ioo_of_discr_pos {P : Cubic ℝ} (ha : P.a ≠ 0) (hdisc : 0 < P.discr) :
    P.vietaAngle ∈ Set.Ioo 0 (Real.pi / 3) := by
  have hr := vietaRatio_mem_Ioo_of_discr_pos ha hdisc
  have hlo : 0 < Real.arccos P.vietaRatio := Real.arccos_pos.mpr hr.2
  have hhi : Real.arccos P.vietaRatio < Real.pi := Real.arccos_lt_pi.mpr hr.1
  rw [vietaAngle, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- Under $\mathrm{disc}(P) \ge 0$ and $\Delta_0(P) > 0$, $\cos(3 \theta(P)) = \rho(P)$. -/
theorem cos_three_mul_vietaAngle {P : Cubic ℝ} (hdisc : 0 ≤ P.discr) (hΔ₀ : 0 < P.deltaZero) :
    Real.cos (3 * P.vietaAngle) = P.vietaRatio := by
  have hr := vietaRatio_mem_Icc hdisc hΔ₀
  rw [vietaAngle, show 3 * (Real.arccos P.vietaRatio / 3) = Real.arccos P.vietaRatio by ring]
  exact Real.cos_arccos hr.1 hr.2

/-! ### Ordering of Real Roots and Boundary Double-Root Degenerations -/

private lemma cos_add_four_pi_div_three_eq (θ : ℝ) :
    Real.cos (θ + 4 * Real.pi / 3) = Real.cos (2 * Real.pi / 3 - θ) := by
  rw [show θ + 4 * Real.pi / 3 = 2 * Real.pi - (2 * Real.pi / 3 - θ) by ring,
    Real.cos_two_pi_sub]

private lemma cos_vieta_le_12 {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 3)) :
    Real.cos (θ + 2 * Real.pi / 3) ≤ Real.cos (θ + 4 * Real.pi / 3) := by
  rw [cos_add_four_pi_div_three_eq]
  refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ (by linarith [hθ.1])
  · exact ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
  · exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private lemma cos_vieta_le_23 {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 3)) :
    Real.cos (θ + 4 * Real.pi / 3) ≤ Real.cos θ := by
  rw [cos_add_four_pi_div_three_eq]
  refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ (by linarith [hθ.2])
  · exact ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  · exact ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩

private lemma cos_vieta_lt_12 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi / 3) :
    Real.cos (θ + 2 * Real.pi / 3) < Real.cos (θ + 4 * Real.pi / 3) := by
  rw [cos_add_four_pi_div_three_eq]
  refine Real.strictAntiOn_cos ?_ ?_ (by linarith)
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith⟩

private lemma cos_vieta_lt_23 {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < Real.pi / 3) :
    Real.cos (θ + 4 * Real.pi / 3) < Real.cos θ := by
  rw [cos_add_four_pi_div_three_eq]
  refine Real.strictAntiOn_cos ?_ ?_ (by linarith)
  · exact ⟨hθ₀, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Nondecreasing order $w_1(P) \le w_2(P)$ for $a > 0$, $\mathrm{disc}(P) \ge 0$, and
$\Delta_0(P) > 0$. -/
theorem realRoot1_le_realRoot2 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) : P.realRoot1 ≤ P.realRoot2 := by
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hc := cos_vieta_le_12 (vietaAngle_mem_Icc hdisc hΔ₀)
  rw [realRoot1, realRoot2, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Nondecreasing order $w_2(P) \le w_3(P)$ for $a > 0$, $\mathrm{disc}(P) \ge 0$, and
$\Delta_0(P) > 0$. -/
theorem realRoot2_le_realRoot3 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) : P.realRoot2 ≤ P.realRoot3 := by
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hc := cos_vieta_le_23 (vietaAngle_mem_Icc hdisc hΔ₀)
  rw [realRoot2, realRoot3, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Transitive order $w_1(P) \le w_3(P)$ for $a > 0$, $\mathrm{disc}(P) \ge 0$, and
$\Delta_0(P) > 0$. -/
theorem realRoot1_le_realRoot3 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) : P.realRoot1 ≤ P.realRoot3 :=
  (realRoot1_le_realRoot2 ha hdisc hΔ₀).trans (realRoot2_le_realRoot3 ha hdisc hΔ₀)

/-- Strict inequality $w_1(P) < w_2(P)$ whenever $a > 0$ and $\mathrm{disc}(P) > 0$. -/
theorem realRoot1_lt_realRoot2_of_discr_pos {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 < P.discr) : P.realRoot1 < P.realRoot2 := by
  have hΔ₀ : 0 < P.deltaZero := deltaZero_pos_of_discr_pos ha.ne' hdisc
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hθ := vietaAngle_mem_Ioo_of_discr_pos ha.ne' hdisc
  have hc := cos_vieta_lt_12 hθ.1 hθ.2.le
  rw [realRoot1, realRoot2, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Strict inequality $w_2(P) < w_3(P)$ whenever $a > 0$ and $\mathrm{disc}(P) > 0$. -/
theorem realRoot2_lt_realRoot3_of_discr_pos {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 < P.discr) : P.realRoot2 < P.realRoot3 := by
  have hΔ₀ : 0 < P.deltaZero := deltaZero_pos_of_discr_pos ha.ne' hdisc
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hθ := vietaAngle_mem_Ioo_of_discr_pos ha.ne' hdisc
  have hc := cos_vieta_lt_23 hθ.1.le hθ.2
  rw [realRoot2, realRoot3, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Strict inequality $w_1(P) < w_3(P)$ whenever $a > 0$ and $\mathrm{disc}(P) > 0$. -/
theorem realRoot1_lt_realRoot3_of_discr_pos {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 < P.discr) : P.realRoot1 < P.realRoot3 :=
  (realRoot1_lt_realRoot2_of_discr_pos ha hdisc).trans
    (realRoot2_lt_realRoot3_of_discr_pos ha hdisc)

/-- On the upper double-root stratum $\mathrm{disc}(P) = 0$ with $\Delta_1(P) > 0$, Vieta's ratio
equals $-1$. -/
theorem vietaRatio_of_discr_eq_zero_of_deltaOne_pos {P : Cubic ℝ} (hdisc : P.discr = 0)
    (hΔ₁ : 0 < P.deltaOne) : P.vietaRatio = -1 := by
  have hΔ₀ : 0 < P.deltaZero :=
    deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne'
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hD : 0 < 2 * Real.sqrt P.deltaZero ^ 3 := by positivity
  have hsyz := twentySeven_mul_sq_mul_discr P
  rw [hdisc, mul_zero] at hsyz
  have hsq : (2 * Real.sqrt P.deltaZero ^ 3) ^ 2 = P.deltaOne ^ 2 := by
    rw [sq_two_mul_sqrt_deltaZero_cube hΔ₀.le]
    linarith
  have heq : 2 * Real.sqrt P.deltaZero ^ 3 = P.deltaOne := by
    nlinarith [sq_nonneg (2 * Real.sqrt P.deltaZero ^ 3 - P.deltaOne)]
  rw [vietaRatio, heq, neg_div_self hΔ₁.ne']

/-- On the upper double-root stratum $\mathrm{disc}(P) = 0$ with $\Delta_1(P) > 0$, Vieta's angle
equals $\pi / 3$. -/
theorem vietaAngle_of_discr_eq_zero_of_deltaOne_pos {P : Cubic ℝ} (hdisc : P.discr = 0)
    (hΔ₁ : 0 < P.deltaOne) : P.vietaAngle = Real.pi / 3 := by
  rw [vietaAngle, vietaRatio_of_discr_eq_zero_of_deltaOne_pos hdisc hΔ₁, Real.arccos_neg_one]

/-- Upper boundary double-root coalescence: when $a > 0$, $\mathrm{disc}(P) = 0$, and
$\Delta_1(P) > 0$, the roots satisfy $w_1(P) < w_2(P)$ and $w_2(P) = w_3(P)$. -/
theorem realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : P.discr = 0) (hΔ₁ : 0 < P.deltaOne) :
    P.realRoot1 < P.realRoot2 ∧ P.realRoot2 = P.realRoot3 := by
  have hΔ₀ : 0 < P.deltaZero :=
    deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne'
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hθ : P.vietaAngle = Real.pi / 3 :=
    vietaAngle_of_discr_eq_zero_of_deltaOne_pos hdisc hΔ₁
  constructor
  · have hc := cos_vieta_lt_12 (θ := P.vietaAngle) (by rw [hθ]; positivity) (by rw [hθ])
    rw [realRoot1, realRoot2, div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith
  · rw [realRoot2, realRoot3, cos_add_four_pi_div_three_eq, hθ,
      show 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring]

/-- On the lower double-root stratum $\mathrm{disc}(P) = 0$ with $\Delta_1(P) < 0$, Vieta's ratio
equals $1$. -/
theorem vietaRatio_of_discr_eq_zero_of_deltaOne_neg {P : Cubic ℝ} (hdisc : P.discr = 0)
    (hΔ₁ : P.deltaOne < 0) : P.vietaRatio = 1 := by
  have hΔ₀ : 0 < P.deltaZero :=
    deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hD : 0 < 2 * Real.sqrt P.deltaZero ^ 3 := by positivity
  have hsyz := twentySeven_mul_sq_mul_discr P
  rw [hdisc, mul_zero] at hsyz
  have hsq : (2 * Real.sqrt P.deltaZero ^ 3) ^ 2 = (-P.deltaOne) ^ 2 := by
    rw [sq_two_mul_sqrt_deltaZero_cube hΔ₀.le]
    linarith
  have heq : 2 * Real.sqrt P.deltaZero ^ 3 = -P.deltaOne := by
    nlinarith [sq_nonneg (2 * Real.sqrt P.deltaZero ^ 3 + P.deltaOne)]
  rw [vietaRatio, ← heq, div_self hD.ne']

/-- On the lower double-root stratum $\mathrm{disc}(P) = 0$ with $\Delta_1(P) < 0$, Vieta's angle
equals $0$. -/
theorem vietaAngle_of_discr_eq_zero_of_deltaOne_neg {P : Cubic ℝ} (hdisc : P.discr = 0)
    (hΔ₁ : P.deltaOne < 0) : P.vietaAngle = 0 := by
  rw [vietaAngle, vietaRatio_of_discr_eq_zero_of_deltaOne_neg hdisc hΔ₁, Real.arccos_one,
    zero_div]

/-- Lower boundary double-root coalescence: when $a > 0$, $\mathrm{disc}(P) = 0$, and
$\Delta_1(P) < 0$, the roots satisfy $w_1(P) = w_2(P)$ and $w_2(P) < w_3(P)$. -/
theorem realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : P.discr = 0) (hΔ₁ : P.deltaOne < 0) :
    P.realRoot1 = P.realRoot2 ∧ P.realRoot2 < P.realRoot3 := by
  have hΔ₀ : 0 < P.deltaZero :=
    deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne
  have hs : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hθ : P.vietaAngle = 0 :=
    vietaAngle_of_discr_eq_zero_of_deltaOne_neg hdisc hΔ₁
  constructor
  · rw [realRoot1, realRoot2, cos_add_four_pi_div_three_eq, hθ, zero_add, sub_zero]
  · have hc := cos_vieta_lt_23 (θ := P.vietaAngle) (by rw [hθ]) (by rw [hθ]; positivity)
    rw [realRoot2, realRoot3, div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith

/-- Simple-root discriminant criterion: for $a > 0$, $\mathrm{disc}(P) \ge 0$, and
$\Delta_0(P) > 0$, all three Vieta roots are strictly separated ($w_1(P) < w_2(P) < w_3(P)$) if and
only if $\mathrm{disc}(P) > 0$. -/
theorem realRoot1_lt_realRoot2_and_lt_realRoot3_iff {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 ≤ P.discr) (hΔ₀ : 0 < P.deltaZero) :
    P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ↔ 0 < P.discr := by
  refine ⟨fun ⟨h12, h23⟩ ↦ ?_, fun hpos ↦
    ⟨realRoot1_lt_realRoot2_of_discr_pos ha hpos,
      realRoot2_lt_realRoot3_of_discr_pos ha hpos⟩⟩
  rcases hdisc.eq_or_lt with h0 | hpos
  · exfalso
    have hsyz := twentySeven_mul_sq_mul_discr P
    rw [← h0, mul_zero] at hsyz
    have hcube : 0 < 4 * P.deltaZero ^ 3 := by positivity
    have hne : P.deltaOne ≠ 0 := by
      intro hz
      rw [hz] at hsyz
      linarith
    rcases hne.lt_or_gt with hneg | hgt
    · exact h12.ne (realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg ha h0.symm hneg).1
    · exact h23.ne (realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos ha h0.symm hgt).2
  · exact hpos

/-! ### Exact Cubic Evaluation and Complete Polynomial Factorization -/

/-- Vieta's first symmetric relation for the three real roots:
$w_1(P) + w_2(P) + w_3(P) = -b / a$. -/
theorem sum_realRoots {P : Cubic ℝ} (ha : 0 < P.a) :
    P.realRoot1 + P.realRoot2 + P.realRoot3 = -P.b / P.a := by
  have ha' : P.a ≠ 0 := ha.ne'
  have hc1 := Real.cos_add_two_pi_div_three_sum P.vietaAngle
  rw [realRoot1, realRoot2, realRoot3]
  set c₁ := Real.cos (P.vietaAngle + 2 * Real.pi / 3)
  set c₂ := Real.cos (P.vietaAngle + 4 * Real.pi / 3)
  set c₃ := Real.cos P.vietaAngle
  field_simp [ha']
  linear_combination 2 * Real.sqrt P.deltaZero * hc1

/-- Vieta's second symmetric relation for the three real roots:
$w_1(P) w_2(P) + w_1(P) w_3(P) + w_2(P) w_3(P) = c / a$ when $\Delta_0(P) > 0$. -/
theorem mul_add_mul_realRoots {P : Cubic ℝ} (ha : 0 < P.a) (hΔ₀ : 0 < P.deltaZero) :
    P.realRoot1 * P.realRoot2 + P.realRoot1 * P.realRoot3 + P.realRoot2 * P.realRoot3 =
      P.c / P.a := by
  have ha' : P.a ≠ 0 := ha.ne'
  have hc1 := Real.cos_add_two_pi_div_three_sum P.vietaAngle
  have hc2 := Real.cos_add_two_pi_div_three_mul_sum P.vietaAngle
  have hs : Real.sqrt P.deltaZero ^ 2 = P.b ^ 2 - 3 * P.a * P.c := Real.sq_sqrt hΔ₀.le
  rw [realRoot1, realRoot2, realRoot3]
  set c₁ := Real.cos (P.vietaAngle + 2 * Real.pi / 3)
  set c₂ := Real.cos (P.vietaAngle + 4 * Real.pi / 3)
  set c₃ := Real.cos P.vietaAngle
  set s := Real.sqrt P.deltaZero
  field_simp [ha']
  linear_combination -4 * P.b * s * hc1 + 4 * s ^ 2 * hc2 - 3 * hs

/-- Vieta's third symmetric relation for the three real roots:
$w_1(P) w_2(P) w_3(P) = -d / a$ when $a > 0$, $\mathrm{disc}(P) \ge 0$, and $\Delta_0(P) > 0$. -/
theorem prod_realRoots {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) :
    P.realRoot1 * P.realRoot2 * P.realRoot3 = -P.d / P.a := by
  have ha' : P.a ≠ 0 := ha.ne'
  have hs_pos : 0 < Real.sqrt P.deltaZero := Real.sqrt_pos.mpr hΔ₀
  have hD_ne : 2 * Real.sqrt P.deltaZero ^ 3 ≠ 0 := by positivity
  have hc1 := Real.cos_add_two_pi_div_three_sum P.vietaAngle
  have hc2 := Real.cos_add_two_pi_div_three_mul_sum P.vietaAngle
  have hc3 := Real.cos_add_two_pi_div_three_prod P.vietaAngle
  have hs : Real.sqrt P.deltaZero ^ 2 = P.b ^ 2 - 3 * P.a * P.c := Real.sq_sqrt hΔ₀.le
  have hcos3 : 2 * Real.sqrt P.deltaZero ^ 3 * Real.cos (3 * P.vietaAngle) =
      -(2 * P.b ^ 3 - 9 * P.a * P.b * P.c + 27 * P.a ^ 2 * P.d) := by
    rw [cos_three_mul_vietaAngle hdisc hΔ₀, vietaRatio, mul_div_cancel₀ _ hD_ne, deltaOne]
  rw [realRoot1, realRoot2, realRoot3]
  set c₁ := Real.cos (P.vietaAngle + 2 * Real.pi / 3)
  set c₂ := Real.cos (P.vietaAngle + 4 * Real.pi / 3)
  set c₃ := Real.cos P.vietaAngle
  set c3 := Real.cos (3 * P.vietaAngle)
  set s := Real.sqrt P.deltaZero
  field_simp [ha']
  linear_combination
    2 * P.b ^ 2 * s * hc1 - 4 * P.b * s ^ 2 * hc2 + 8 * s ^ 3 * hc3 + 3 * P.b * hs + hcos3

/-- Complete linear factorization of `P.toPoly` over `ℝ[X]` in terms of the ordered Vieta roots
$w_1(P), w_2(P), w_3(P)$ whenever $a > 0$, $\mathrm{disc}(P) \ge 0$, and $\Delta_0(P) > 0$. -/
theorem toPoly_eq_mul_realRoots {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) :
    P.toPoly =
      C P.a * (X - C P.realRoot1) * (X - C P.realRoot2) * (X - C P.realRoot3) := by
  have ha' : P.a ≠ 0 := ha.ne'
  rw [Cubic.C_mul_prod_X_sub_C_eq]
  congr 1
  ext
  · rfl
  · rw [sum_realRoots ha]
    field_simp [ha']
  · rw [mul_add_mul_realRoots ha hΔ₀]
    field_simp [ha']
  · rw [prod_realRoots ha hdisc hΔ₀]
    field_simp [ha']

/-- Pointwise real evaluation of `P.toPoly` as $a (z - w_1(P))(z - w_2(P))(z - w_3(P))$ whenever
$a > 0$, $\mathrm{disc}(P) \ge 0$, and $\Delta_0(P) > 0$. -/
theorem eval_toPoly_eq_mul_realRoots {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) (z : ℝ) :
    P.toPoly.eval z = P.a * (z - P.realRoot1) * (z - P.realRoot2) * (z - P.realRoot3) := by
  have h := congr_arg (Polynomial.eval z) (toPoly_eq_mul_realRoots ha hdisc hΔ₀)
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    using h

/-! ### Root Characterization and Nodal Sign Intervals -/

/-- Under $a > 0$, $\mathrm{disc}(P) \ge 0$, and $\Delta_0(P) > 0$, a real number $z$ is a root of
`P.toPoly` if and only if $z \in \{w_1(P), w_2(P), w_3(P)\}$. -/
theorem eval_toPoly_eq_zero_iff {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) {z : ℝ} :
    P.toPoly.eval z = 0 ↔ z = P.realRoot1 ∨ z = P.realRoot2 ∨ z = P.realRoot3 := by
  rw [eval_toPoly_eq_mul_realRoots ha hdisc hΔ₀]
  simp only [mul_eq_zero, sub_eq_zero, ha.ne', false_or, or_assoc]

/-- `Cubic.realRoot1` is a root of `P.toPoly` whenever $a > 0$, $\mathrm{disc}(P) \ge 0$, and
$\Delta_0(P) > 0$. -/
theorem eval_toPoly_realRoot1 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) : P.toPoly.eval P.realRoot1 = 0 :=
  (eval_toPoly_eq_zero_iff ha hdisc hΔ₀).mpr (Or.inl rfl)

/-- `Cubic.realRoot2` is a root of `P.toPoly` whenever $a > 0$, $\mathrm{disc}(P) \ge 0$, and
$\Delta_0(P) > 0$. -/
theorem eval_toPoly_realRoot2 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) : P.toPoly.eval P.realRoot2 = 0 :=
  (eval_toPoly_eq_zero_iff ha hdisc hΔ₀).mpr (Or.inr (Or.inl rfl))

/-- `Cubic.realRoot3` is a root of `P.toPoly` whenever $a > 0$, $\mathrm{disc}(P) \ge 0$, and
$\Delta_0(P) > 0$. -/
theorem eval_toPoly_realRoot3 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) : P.toPoly.eval P.realRoot3 = 0 :=
  (eval_toPoly_eq_zero_iff ha hdisc hΔ₀).mpr (Or.inr (Or.inr rfl))

/-- Strict negativity $P(z) < 0$ on $(-\infty, w_1(P))$. -/
theorem eval_toPoly_neg_of_lt_realRoot1 {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) {z : ℝ} (hz : z < P.realRoot1) :
    P.toPoly.eval z < 0 := by
  have h12 := realRoot1_le_realRoot2 ha hdisc hΔ₀
  have h23 := realRoot2_le_realRoot3 ha hdisc hΔ₀
  rw [eval_toPoly_eq_mul_realRoots ha hdisc hΔ₀]
  have hf1 : z - P.realRoot1 < 0 := sub_neg.mpr hz
  have hf2 : z - P.realRoot2 < 0 := sub_neg.mpr (hz.trans_le h12)
  have hf3 : z - P.realRoot3 < 0 := sub_neg.mpr ((hz.trans_le h12).trans_le h23)
  have hp12 : 0 < (z - P.realRoot1) * (z - P.realRoot2) := mul_pos_of_neg_of_neg hf1 hf2
  rw [mul_assoc P.a]
  exact mul_neg_of_pos_of_neg (mul_pos ha hp12) hf3

/-- Strict positivity $P(z) > 0$ on $(w_1(P), w_2(P))$. -/
theorem eval_toPoly_pos_of_mem_Ioo_realRoot1_realRoot2 {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 ≤ P.discr) (hΔ₀ : 0 < P.deltaZero) {z : ℝ}
    (hz : z ∈ Set.Ioo P.realRoot1 P.realRoot2) :
    0 < P.toPoly.eval z := by
  have h23 := realRoot2_le_realRoot3 ha hdisc hΔ₀
  rw [eval_toPoly_eq_mul_realRoots ha hdisc hΔ₀]
  have hf1 : 0 < z - P.realRoot1 := sub_pos.mpr hz.1
  have hf2 : z - P.realRoot2 < 0 := sub_neg.mpr hz.2
  have hf3 : z - P.realRoot3 < 0 := sub_neg.mpr (hz.2.trans_le h23)
  rw [mul_assoc (P.a * (z - P.realRoot1))]
  exact mul_pos (mul_pos ha hf1) (mul_pos_of_neg_of_neg hf2 hf3)

/-- Strict negativity $P(z) < 0$ on $(w_2(P), w_3(P))$. -/
theorem eval_toPoly_neg_of_mem_Ioo_realRoot2_realRoot3 {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 ≤ P.discr) (hΔ₀ : 0 < P.deltaZero) {z : ℝ}
    (hz : z ∈ Set.Ioo P.realRoot2 P.realRoot3) :
    P.toPoly.eval z < 0 := by
  have h12 := realRoot1_le_realRoot2 ha hdisc hΔ₀
  rw [eval_toPoly_eq_mul_realRoots ha hdisc hΔ₀]
  have hf1 : 0 < z - P.realRoot1 := sub_pos.mpr (h12.trans_lt hz.1)
  have hf2 : 0 < z - P.realRoot2 := sub_pos.mpr hz.1
  have hf3 : z - P.realRoot3 < 0 := sub_neg.mpr hz.2
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos ha hf1) hf2) hf3

/-- Strict positivity $P(z) > 0$ on $(w_3(P), +\infty)$. -/
theorem eval_toPoly_pos_of_realRoot3_lt {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 ≤ P.discr)
    (hΔ₀ : 0 < P.deltaZero) {z : ℝ} (hz : P.realRoot3 < z) :
    0 < P.toPoly.eval z := by
  have h12 := realRoot1_le_realRoot2 ha hdisc hΔ₀
  have h23 := realRoot2_le_realRoot3 ha hdisc hΔ₀
  rw [eval_toPoly_eq_mul_realRoots ha hdisc hΔ₀]
  have hf1 : 0 < z - P.realRoot1 := sub_pos.mpr ((h12.trans h23).trans_lt hz)
  have hf2 : 0 < z - P.realRoot2 := sub_pos.mpr (h23.trans_lt hz)
  have hf3 : 0 < z - P.realRoot3 := sub_pos.mpr hz
  exact mul_pos (mul_pos (mul_pos ha hf1) hf2) hf3

/-- For $a > 0$ and $\mathrm{disc}(P) > 0$, $P(z) < 0$ holds if and only if $z < w_1(P)$ or
$z \in (w_2(P), w_3(P))$. -/
theorem eval_toPoly_neg_iff {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 < P.discr) {z : ℝ} :
    P.toPoly.eval z < 0 ↔ z < P.realRoot1 ∨ z ∈ Set.Ioo P.realRoot2 P.realRoot3 := by
  have hΔ₀ : 0 < P.deltaZero := deltaZero_pos_of_discr_pos ha.ne' hdisc
  refine ⟨fun hneg ↦ ?_, fun h ↦ h.elim
    (eval_toPoly_neg_of_lt_realRoot1 ha hdisc.le hΔ₀)
    (eval_toPoly_neg_of_mem_Ioo_realRoot2_realRoot3 ha hdisc.le hΔ₀)⟩
  rcases lt_trichotomy z P.realRoot1 with hz1 | rfl | hz1
  · exact Or.inl hz1
  · exact absurd (eval_toPoly_realRoot1 ha hdisc.le hΔ₀) hneg.ne
  · rcases lt_trichotomy z P.realRoot2 with hz2 | rfl | hz2
    · exact absurd (eval_toPoly_pos_of_mem_Ioo_realRoot1_realRoot2 ha hdisc.le hΔ₀ ⟨hz1, hz2⟩)
        (not_lt_of_gt hneg)
    · exact absurd (eval_toPoly_realRoot2 ha hdisc.le hΔ₀) hneg.ne
    · rcases lt_trichotomy z P.realRoot3 with hz3 | rfl | hz3
      · exact Or.inr ⟨hz2, hz3⟩
      · exact absurd (eval_toPoly_realRoot3 ha hdisc.le hΔ₀) hneg.ne
      · exact absurd (eval_toPoly_pos_of_realRoot3_lt ha hdisc.le hΔ₀ hz3) (not_lt_of_gt hneg)

/-- For $a > 0$ and $\mathrm{disc}(P) > 0$, $P(z) > 0$ holds if and only if
$z \in (w_1(P), w_2(P))$ or $w_3(P) < z$. -/
theorem eval_toPoly_pos_iff {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : 0 < P.discr) {z : ℝ} :
    0 < P.toPoly.eval z ↔ z ∈ Set.Ioo P.realRoot1 P.realRoot2 ∨ P.realRoot3 < z := by
  have hΔ₀ : 0 < P.deltaZero := deltaZero_pos_of_discr_pos ha.ne' hdisc
  refine ⟨fun hpos ↦ ?_, fun h ↦ h.elim
    (eval_toPoly_pos_of_mem_Ioo_realRoot1_realRoot2 ha hdisc.le hΔ₀)
    (eval_toPoly_pos_of_realRoot3_lt ha hdisc.le hΔ₀)⟩
  rcases lt_trichotomy z P.realRoot1 with hz1 | rfl | hz1
  · exact absurd (eval_toPoly_neg_of_lt_realRoot1 ha hdisc.le hΔ₀ hz1) (not_lt_of_gt hpos)
  · exact absurd (eval_toPoly_realRoot1 ha hdisc.le hΔ₀).symm hpos.ne
  · rcases lt_trichotomy z P.realRoot2 with hz2 | rfl | hz2
    · exact Or.inl ⟨hz1, hz2⟩
    · exact absurd (eval_toPoly_realRoot2 ha hdisc.le hΔ₀).symm hpos.ne
    · rcases lt_trichotomy z P.realRoot3 with hz3 | rfl | hz3
      · exact absurd (eval_toPoly_neg_of_mem_Ioo_realRoot2_realRoot3 ha hdisc.le hΔ₀ ⟨hz2, hz3⟩)
          (not_lt_of_gt hpos)
      · exact absurd (eval_toPoly_realRoot3 ha hdisc.le hΔ₀).symm hpos.ne
      · exact Or.inr hz3

/-! ### Uniqueness of the Ordered Real Root Triple -/

/-- Uniqueness of the ordered real root triple: if $a > 0$, $r_1 \le r_2 \le r_3$, and
`P.toPoly = C P.a * (X - C r₁) * (X - C r₂) * (X - C r₃)`, then
$(r_1, r_2, r_3) = (w_1(P), w_2(P), w_3(P))$. -/
theorem eq_realRoots_of_toPoly_eq {P : Cubic ℝ} (ha : 0 < P.a) {r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃)
    (hP : P.toPoly = C P.a * (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    r₁ = P.realRoot1 ∧ r₂ = P.realRoot2 ∧ r₃ = P.realRoot3 := by
  have ha' : P.a ≠ 0 := ha.ne'
  have hQ : P = ⟨P.a, P.a * -(r₁ + r₂ + r₃), P.a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃),
      P.a * -(r₁ * r₂ * r₃)⟩ := by
    apply (Cubic.toPoly_injective _ _).mp
    rwa [← Cubic.C_mul_prod_X_sub_C_eq]
  have hb : P.b = P.a * -(r₁ + r₂ + r₃) := congr_arg Cubic.b hQ
  have hc : P.c = P.a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := congr_arg Cubic.c hQ
  have hd : P.d = P.a * -(r₁ * r₂ * r₃) := congr_arg Cubic.d hQ
  rcases (hr₁₂.trans hr₂₃).eq_or_lt with h13_eq | h13_lt
  · have hr12_eq : r₁ = r₂ := le_antisymm hr₁₂ (h13_eq ▸ hr₂₃)
    have hΔ₀ : P.deltaZero = 0 := by
      rw [deltaZero, hb, hc, ← hr12_eq, ← h13_eq]
      ring
    have hb' : P.b = -3 * P.a * r₁ := by
      rw [hb, ← hr12_eq, ← h13_eq]
      ring
    have hw1 : P.realRoot1 = r₁ := by
      rw [realRoot1, hΔ₀, Real.sqrt_zero, hb']
      field_simp [ha']
      ring
    have hw2 : P.realRoot2 = r₁ := by
      rw [realRoot2, hΔ₀, Real.sqrt_zero, hb']
      field_simp [ha']
      ring
    have hw3 : P.realRoot3 = r₁ := by
      rw [realRoot3, hΔ₀, Real.sqrt_zero, hb']
      field_simp [ha']
      ring
    exact ⟨hw1.symm, hr12_eq.symm.trans hw2.symm, h13_eq.symm.trans hw3.symm⟩
  · have hdisc : 0 ≤ P.discr := by
      have hdisc_eq : P.discr = (P.a ^ 2 * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
        rw [discr, hb, hc, hd]
        ring
      rw [hdisc_eq]
      exact sq_nonneg _
    have hΔ₀ : 0 < P.deltaZero := by
      have hΔ₀_eq :
          2 * P.deltaZero = P.a ^ 2 * ((r₁ - r₂) ^ 2 + (r₁ - r₃) ^ 2 + (r₂ - r₃) ^ 2) := by
        rw [deltaZero, hb, hc]
        ring
      have hsub : 0 < (r₁ - r₃) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h13_lt.ne)
      have hpos2 : 0 < 2 * P.deltaZero := by
        rw [hΔ₀_eq]
        exact mul_pos (sq_pos_of_pos ha) (by positivity)
      linarith
    have hw12 := realRoot1_le_realRoot2 ha hdisc hΔ₀
    have hw23 := realRoot2_le_realRoot3 ha hdisc hΔ₀
    have heval_r : ∀ z : ℝ, P.toPoly.eval z = P.a * (z - r₁) * (z - r₂) * (z - r₃) := by
      intro z
      have hz := congr_arg (Polynomial.eval z) hP
      simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        using hz
    have hr1_root : P.toPoly.eval r₁ = 0 := by rw [heval_r r₁]; ring
    have hr3_root : P.toPoly.eval r₃ = 0 := by rw [heval_r r₃]; ring
    have hw1_le_r1 : P.realRoot1 ≤ r₁ := by
      rcases (eval_toPoly_eq_zero_iff ha hdisc hΔ₀).mp hr1_root with h | h | h <;> linarith
    have hr1_le_w1 : r₁ ≤ P.realRoot1 := by
      have hw1 := eval_toPoly_realRoot1 ha hdisc hΔ₀
      rw [heval_r] at hw1
      simp only [mul_eq_zero, sub_eq_zero, ha', false_or] at hw1
      rcases hw1 with (h | h) | h <;> linarith
    have h1 : r₁ = P.realRoot1 := le_antisymm hr1_le_w1 hw1_le_r1
    have hr3_le_w3 : r₃ ≤ P.realRoot3 := by
      rcases (eval_toPoly_eq_zero_iff ha hdisc hΔ₀).mp hr3_root with h | h | h <;> linarith
    have hw3_le_r3 : P.realRoot3 ≤ r₃ := by
      have hw3 := eval_toPoly_realRoot3 ha hdisc hΔ₀
      rw [heval_r] at hw3
      simp only [mul_eq_zero, sub_eq_zero, ha', false_or] at hw3
      rcases hw3 with (h | h) | h <;> linarith
    have h3 : r₃ = P.realRoot3 := le_antisymm hr3_le_w3 hw3_le_r3
    have hsum : r₁ + r₂ + r₃ = P.realRoot1 + P.realRoot2 + P.realRoot3 := by
      have hs := sum_realRoots ha
      rw [hb] at hs
      field_simp [ha'] at hs
      exact hs.symm
    exact ⟨h1, by linarith, h3⟩

/-- Pointwise uniqueness of strictly ordered real roots: if $a > 0$, $r_1 < r_2 < r_3$, and
`P.toPoly` vanishes at $r_1, r_2, r_3$, then $(r_1, r_2, r_3) = (w_1(P), w_2(P), w_3(P))$. -/
theorem eq_realRoots_of_lt_of_eval_eq_zero {P : Cubic ℝ} (ha : 0 < P.a) {r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (h₁ : P.toPoly.eval r₁ = 0) (h₂ : P.toPoly.eval r₂ = 0) (h₃ : P.toPoly.eval r₃ = 0) :
    r₁ = P.realRoot1 ∧ r₂ = P.realRoot2 ∧ r₃ = P.realRoot3 := by
  let R : Cubic ℝ :=
    ⟨P.a, P.a * -(r₁ + r₂ + r₃), P.a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃), P.a * -(r₁ * r₂ * r₃)⟩
  have hR_poly : C P.a * (X - C r₁) * (X - C r₂) * (X - C r₃) = R.toPoly :=
    Cubic.C_mul_prod_X_sub_C_eq
  set u := P.b - R.b
  set v := P.c - R.c
  set m := P.d - R.d
  have hdiff : ∀ z : ℝ, u * z ^ 2 + v * z + m = P.toPoly.eval z - R.toPoly.eval z := by
    intro z
    simp only [u, v, m, R, eval_toPoly]
    ring
  have hR₁ : R.toPoly.eval r₁ = 0 := by rw [← hR_poly]; simp
  have hR₂ : R.toPoly.eval r₂ = 0 := by rw [← hR_poly]; simp
  have hR₃ : R.toPoly.eval r₃ = 0 := by rw [← hR_poly]; simp
  have hq₁ : u * r₁ ^ 2 + v * r₁ + m = 0 := by rw [hdiff, h₁, hR₁, sub_self]
  have hq₂ : u * r₂ ^ 2 + v * r₂ + m = 0 := by rw [hdiff, h₂, hR₂, sub_self]
  have hq₃ : u * r₃ ^ 2 + v * r₃ + m = 0 := by rw [hdiff, h₃, hR₃, sub_self]
  have h12_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr₁₂.ne
  have h23_ne : r₂ - r₃ ≠ 0 := sub_ne_zero.mpr hr₂₃.ne
  have h13_ne : r₁ - r₃ ≠ 0 := sub_ne_zero.mpr (hr₁₂.trans hr₂₃).ne
  have hl12 : u * (r₁ + r₂) + v = 0 :=
    mul_left_cancel₀ h12_ne (by linear_combination hq₁ - hq₂)
  have hl23 : u * (r₂ + r₃) + v = 0 :=
    mul_left_cancel₀ h23_ne (by linear_combination hq₂ - hq₃)
  have hu : u = 0 :=
    mul_left_cancel₀ h13_ne (by linear_combination hl12 - hl23)
  have hv : v = 0 := by linear_combination hl12 - (r₁ + r₂) * hu
  have hm : m = 0 := by linear_combination hq₁ - r₁ ^ 2 * hu - r₁ * hv
  have hPR : P = R := by
    ext
    · rfl
    · exact sub_eq_zero.mp hu
    · exact sub_eq_zero.mp hv
    · exact sub_eq_zero.mp hm
  refine eq_realRoots_of_toPoly_eq ha hr₁₂.le hr₂₃.le ?_
  rw [hPR, ← hR_poly]

/-! ### Parametric Continuity Across Arbitrary Topological Spaces -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {F : X → Cubic ℝ} {s : Set X}

/-- Parametric continuity of `Cubic.deltaZero` along a family `F : X → Cubic ℝ`. -/
theorem continuousOn_deltaZero (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s) :
    ContinuousOn (fun x ↦ (F x).deltaZero) s := by
  simp only [deltaZero_def]
  exact (hb.pow 2).sub ((continuousOn_const.mul ha).mul hc)

/-- Parametric continuity of `Cubic.deltaOne` along a family `F : X → Cubic ℝ`. -/
theorem continuousOn_deltaOne (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s)
    (hd : ContinuousOn (fun x ↦ (F x).d) s) :
    ContinuousOn (fun x ↦ (F x).deltaOne) s := by
  simp only [deltaOne_def]
  exact ((continuousOn_const.mul (hb.pow 3)).sub
    (((continuousOn_const.mul ha).mul hb).mul hc)).add
    ((continuousOn_const.mul (ha.pow 2)).mul hd)

/-- Parametric continuity of `Cubic.vietaRatio` along a family `F : X → Cubic ℝ` with
$\Delta_0(F(x)) > 0$ on $s$. -/
theorem continuousOn_vietaRatio (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s)
    (hd : ContinuousOn (fun x ↦ (F x).d) s) (hΔ₀ : ∀ x ∈ s, 0 < (F x).deltaZero) :
    ContinuousOn (fun x ↦ (F x).vietaRatio) s := by
  simp only [vietaRatio_def]
  have hnum : ContinuousOn (fun x ↦ -(F x).deltaOne) s :=
    (continuousOn_deltaOne ha hb hc hd).neg
  have hden : ContinuousOn (fun x ↦ 2 * Real.sqrt (F x).deltaZero ^ 3) s :=
    continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn
      (continuousOn_deltaZero ha hb hc)).pow 3)
  refine hnum.div hden fun x hx ↦ ?_
  have hs : 0 < Real.sqrt (F x).deltaZero := Real.sqrt_pos.mpr (hΔ₀ x hx)
  positivity

/-- Parametric continuity of `Cubic.vietaAngle` along a family `F : X → Cubic ℝ` with
$\Delta_0(F(x)) > 0$ on $s$. -/
theorem continuousOn_vietaAngle (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s)
    (hd : ContinuousOn (fun x ↦ (F x).d) s) (hΔ₀ : ∀ x ∈ s, 0 < (F x).deltaZero) :
    ContinuousOn (fun x ↦ (F x).vietaAngle) s := by
  simp only [vietaAngle_def]
  exact (continuousOn_vietaRatio ha hb hc hd hΔ₀).arccos.div_const 3

private lemma continuousOn_shiftedRoot (φ : ℝ) (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s)
    (hd : ContinuousOn (fun x ↦ (F x).d) s)
    (hpos : ∀ x ∈ s, 0 < (F x).a ∧ 0 < (F x).deltaZero) :
    ContinuousOn
      (fun x ↦
        (-(F x).b + 2 * Real.sqrt (F x).deltaZero * Real.cos ((F x).vietaAngle + φ)) /
          (3 * (F x).a)) s := by
  have hsqrt : ContinuousOn (fun x ↦ Real.sqrt (F x).deltaZero) s :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_deltaZero ha hb hc)
  have hcos : ContinuousOn (fun x ↦ Real.cos ((F x).vietaAngle + φ)) s :=
    Real.continuous_cos.comp_continuousOn
      ((continuousOn_vietaAngle ha hb hc hd fun x hx ↦ (hpos x hx).2).add continuousOn_const)
  refine (hb.neg.add ((continuousOn_const.mul hsqrt).mul hcos)).div
    (continuousOn_const.mul ha) fun x hx ↦ ?_
  have ha_pos := (hpos x hx).1
  positivity

/-- Parametric continuity of the smallest real root `Cubic.realRoot1` on any subset `s` where the
coefficients are continuous and satisfy `0 < (F x).a` and `0 < (F x).deltaZero`. -/
theorem continuousOn_realRoot1 (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s)
    (hd : ContinuousOn (fun x ↦ (F x).d) s)
    (hpos : ∀ x ∈ s, 0 < (F x).a ∧ 0 < (F x).deltaZero) :
    ContinuousOn (fun x ↦ (F x).realRoot1) s :=
  continuousOn_shiftedRoot (2 * Real.pi / 3) ha hb hc hd hpos

/-- Parametric continuity of the middle real root `Cubic.realRoot2` on any subset `s` where the
coefficients are continuous and satisfy `0 < (F x).a` and `0 < (F x).deltaZero`. -/
theorem continuousOn_realRoot2 (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s)
    (hd : ContinuousOn (fun x ↦ (F x).d) s)
    (hpos : ∀ x ∈ s, 0 < (F x).a ∧ 0 < (F x).deltaZero) :
    ContinuousOn (fun x ↦ (F x).realRoot2) s :=
  continuousOn_shiftedRoot (4 * Real.pi / 3) ha hb hc hd hpos

/-- Parametric continuity of the largest real root `Cubic.realRoot3` on any subset `s` where the
coefficients are continuous and satisfy `0 < (F x).a` and `0 < (F x).deltaZero`. -/
theorem continuousOn_realRoot3 (ha : ContinuousOn (fun x ↦ (F x).a) s)
    (hb : ContinuousOn (fun x ↦ (F x).b) s) (hc : ContinuousOn (fun x ↦ (F x).c) s)
    (hd : ContinuousOn (fun x ↦ (F x).d) s)
    (hpos : ∀ x ∈ s, 0 < (F x).a ∧ 0 < (F x).deltaZero) :
    ContinuousOn (fun x ↦ (F x).realRoot3) s := by
  simp only [realRoot3_def]
  simpa only [add_zero] using continuousOn_shiftedRoot 0 ha hb hc hd hpos

end Continuity

/-! ### Benchmark Examples and Hypothesis-Sharpness Witnesses -/

/-- Split rational benchmark `⟨1, 0, -1, 0⟩` ($X^3 - X$): positive discriminant $\mathrm{disc} = 4$,
$\Delta_0 = 3$, $\theta = \pi / 6$, and ordered real roots $(-1, 0, 1)$. -/
theorem splitRationalWitness_spec :
    let P : Cubic ℝ := ⟨1, 0, -1, 0⟩
    P.discr = 4 ∧ P.deltaZero = 3 ∧ P.vietaAngle = Real.pi / 6 ∧
      P.realRoot1 = -1 ∧ P.realRoot2 = 0 ∧ P.realRoot3 = 1 := by
  dsimp only
  have hdisc : (⟨1, 0, -1, 0⟩ : Cubic ℝ).discr = 4 := by norm_num [discr_mk]
  have hΔ₀ : (⟨1, 0, -1, 0⟩ : Cubic ℝ).deltaZero = 3 := by norm_num [deltaZero_mk]
  have hθ : (⟨1, 0, -1, 0⟩ : Cubic ℝ).vietaAngle = Real.pi / 6 := by
    have hρ : (⟨1, 0, -1, 0⟩ : Cubic ℝ).vietaRatio = 0 := by
      rw [vietaRatio, deltaOne_mk]
      norm_num
    rw [vietaAngle, hρ, Real.arccos_zero]
    ring
  have hroots : (-1 : ℝ) = (⟨1, 0, -1, 0⟩ : Cubic ℝ).realRoot1 ∧
      (0 : ℝ) = (⟨1, 0, -1, 0⟩ : Cubic ℝ).realRoot2 ∧
      (1 : ℝ) = (⟨1, 0, -1, 0⟩ : Cubic ℝ).realRoot3 := by
    refine eq_realRoots_of_toPoly_eq (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Cubic.toPoly, C_1, C_0, C_neg]
    ring
  exact ⟨hdisc, hΔ₀, hθ, hroots.1.symm, hroots.2.1.symm, hroots.2.2.symm⟩

/-- Casus-irreducibilis benchmark `⟨1, 0, -3, 1⟩` ($X^3 - 3X + 1$): $\mathrm{disc} = 81 > 0$,
$\Delta_0 = 9 > 0$, $\theta = 2\pi / 9$, three strictly ordered real roots
$2\cos(8\pi/9) < 2\cos(14\pi/9) < 2\cos(2\pi/9)$, and zero rational roots in $\mathbb{Q}$. -/
theorem casusIrreducibilisWitness_spec :
    let P : Cubic ℝ := ⟨1, 0, -3, 1⟩
    P.discr = 81 ∧ P.deltaZero = 9 ∧ P.vietaAngle = 2 * Real.pi / 9 ∧
      P.realRoot1 = 2 * Real.cos (8 * Real.pi / 9) ∧
      P.realRoot2 = 2 * Real.cos (14 * Real.pi / 9) ∧
      P.realRoot3 = 2 * Real.cos (2 * Real.pi / 9) ∧
      P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      ∀ q : ℚ, P.toPoly.eval (q : ℝ) ≠ 0 := by
  dsimp only
  have hdisc : (⟨1, 0, -3, 1⟩ : Cubic ℝ).discr = 81 := by norm_num [discr_mk]
  have hΔ₀ : (⟨1, 0, -3, 1⟩ : Cubic ℝ).deltaZero = 9 := by norm_num [deltaZero_mk]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hθ : (⟨1, 0, -3, 1⟩ : Cubic ℝ).vietaAngle = 2 * Real.pi / 9 := by
    have hρ : (⟨1, 0, -3, 1⟩ : Cubic ℝ).vietaRatio = -1 / 2 := by
      rw [vietaRatio, deltaOne_mk, hΔ₀, hsqrt9]
      norm_num
    have harc : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
      refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    rw [vietaAngle, hρ, harc]
    ring
  have hw1 : (⟨1, 0, -3, 1⟩ : Cubic ℝ).realRoot1 = 2 * Real.cos (8 * Real.pi / 9) := by
    rw [realRoot1, hΔ₀, hsqrt9, hθ,
      show 2 * Real.pi / 9 + 2 * Real.pi / 3 = 8 * Real.pi / 9 by ring]
    ring
  have hw2 : (⟨1, 0, -3, 1⟩ : Cubic ℝ).realRoot2 = 2 * Real.cos (14 * Real.pi / 9) := by
    rw [realRoot2, hΔ₀, hsqrt9, hθ,
      show 2 * Real.pi / 9 + 4 * Real.pi / 3 = 14 * Real.pi / 9 by ring]
    ring
  have hw3 : (⟨1, 0, -3, 1⟩ : Cubic ℝ).realRoot3 = 2 * Real.cos (2 * Real.pi / 9) := by
    rw [realRoot3, hΔ₀, hsqrt9, hθ]
    ring
  have hlt12 : (⟨1, 0, -3, 1⟩ : Cubic ℝ).realRoot1 < (⟨1, 0, -3, 1⟩ : Cubic ℝ).realRoot2 :=
    realRoot1_lt_realRoot2_of_discr_pos (by norm_num) (by rw [hdisc]; norm_num)
  have hlt23 : (⟨1, 0, -3, 1⟩ : Cubic ℝ).realRoot2 < (⟨1, 0, -3, 1⟩ : Cubic ℝ).realRoot3 :=
    realRoot2_lt_realRoot3_of_discr_pos (by norm_num) (by rw [hdisc]; norm_num)
  refine ⟨hdisc, hΔ₀, hθ, hw1, hw2, hw3, hlt12, hlt23, fun q hq ↦ ?_⟩
  rw [eval_toPoly] at hq
  have hq_rat : q ^ 3 - 3 * q + 1 = 0 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_den : (q.num : ℚ) ^ 3 - 3 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3 = 0 := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at hq_rat
    field_simp [hden_ne] at hq_rat
    linarith
  have hZ : q.num ^ 3 - 3 * q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hnum_den
  set m : ℤ := q.num
  set n : ℤ := (q.den : ℤ)
  have hsq2 : ∀ k : ℤ, k ^ 2 % 2 = k % 2 := fun k ↦ by
    rw [sq, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> rw [hk] <;> norm_num
  have hmod : (m ^ 3 - 3 * m * n ^ 2 + n ^ 3) % 2 = 0 := by rw [hZ]; rfl
  rw [Int.add_emod, Int.sub_emod, show m ^ 3 = m * m ^ 2 by ring,
    show n ^ 3 = n * n ^ 2 by ring, Int.mul_emod m, Int.mul_emod n,
    Int.mul_emod (3 * m), Int.mul_emod 3, hsq2 m, hsq2 n] at hmod
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · have hm2 : 2 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hm)
    have hn2 : 2 ∣ q.den := Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hn)
    have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hm2 hn2
    rw [q.reduced] at hgcd
    omega
  · rw [hm, hn] at hmod; norm_num at hmod
  · rw [hm, hn] at hmod; norm_num at hmod
  · rw [hm, hn] at hmod; norm_num at hmod

/-- Boundary double-root benchmark `⟨64, -64, 16, 0⟩` ($16 X (2X - 1)^2$): $\mathrm{disc} = 0$,
$\Delta_0 = 1024 > 0$, $\Delta_1 = 65536 > 0$, and ordered roots $0 < 1/2 = 1/2$. -/
theorem boundaryDoubleRootWitness_spec :
    let P : Cubic ℝ := ⟨64, -64, 16, 0⟩
    P.discr = 0 ∧ P.deltaZero = 1024 ∧ P.deltaOne = 65536 ∧
      P.realRoot1 = 0 ∧ P.realRoot2 = 1 / 2 ∧ P.realRoot3 = 1 / 2 := by
  dsimp only
  have hdisc : (⟨64, -64, 16, 0⟩ : Cubic ℝ).discr = 0 := by norm_num [discr_mk]
  have hΔ₀ : (⟨64, -64, 16, 0⟩ : Cubic ℝ).deltaZero = 1024 := by norm_num [deltaZero_mk]
  have hΔ₁ : (⟨64, -64, 16, 0⟩ : Cubic ℝ).deltaOne = 65536 := by norm_num [deltaOne_mk]
  have hroots : (0 : ℝ) = (⟨64, -64, 16, 0⟩ : Cubic ℝ).realRoot1 ∧
      (1 / 2 : ℝ) = (⟨64, -64, 16, 0⟩ : Cubic ℝ).realRoot2 ∧
      (1 / 2 : ℝ) = (⟨64, -64, 16, 0⟩ : Cubic ℝ).realRoot3 := by
    refine eq_realRoots_of_toPoly_eq (by norm_num) (by norm_num) (by norm_num) ?_
    rw [Cubic.C_mul_prod_X_sub_C_eq]
    congr 1
    ext <;> norm_num
  exact ⟨hdisc, hΔ₀, hΔ₁, hroots.1.symm, hroots.2.1.symm, hroots.2.2.symm⟩

/-- Negative-discriminant sharpness witness `⟨1, 0, 1, 0⟩` ($X^3 + X$): $\mathrm{disc} = -4 < 0$,
$\Delta_0 = -3 < 0$, unique real root $0$, and failure of complete real linear factorization. -/
theorem negDiscrWitness_spec :
    let P : Cubic ℝ := ⟨1, 0, 1, 0⟩
    P.discr = -4 ∧ P.deltaZero = -3 ∧
      (∀ z : ℝ, P.toPoly.eval z = 0 ↔ z = 0) ∧
      ¬ ∃ r₁ r₂ r₃ : ℝ,
        P.toPoly = C P.a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  dsimp only
  refine ⟨by norm_num [discr_mk], by norm_num [deltaZero_mk], fun z ↦ ?_, ?_⟩
  · rw [eval_toPoly]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; ring⟩
    have hfac : z * (z ^ 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hz0 | hsq
    · exact hz0
    · nlinarith [sq_nonneg z]
  · rintro ⟨r₁, r₂, r₃, hfac⟩
    have hev : ∀ z : ℝ, (⟨1, 0, 1, 0⟩ : Cubic ℝ).toPoly.eval z =
        (z - r₁) * (z - r₂) * (z - r₃) := by
      intro z
      have hz := congr_arg (Polynomial.eval z) hfac
      simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, one_mul] using hz
    have hr0 : ∀ r : ℝ, (⟨1, 0, 1, 0⟩ : Cubic ℝ).toPoly.eval r = 0 → r = 0 := by
      intro r hr
      rw [eval_toPoly] at hr
      have hrf : r * (r ^ 2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hrf with h0 | hsq
      · exact h0
      · nlinarith [sq_nonneg r]
    have h1 : r₁ = 0 := hr0 r₁ (by rw [hev r₁]; ring)
    have h2 : r₂ = 0 := hr0 r₂ (by rw [hev r₂]; ring)
    have h3 : r₃ = 0 := hr0 r₃ (by rw [hev r₃]; ring)
    have hev1 := hev 1
    rw [eval_toPoly, h1, h2, h3] at hev1
    norm_num at hev1

end Cubic
