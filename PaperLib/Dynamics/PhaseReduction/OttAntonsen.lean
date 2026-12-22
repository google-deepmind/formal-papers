module

public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Ott--Antonsen Manifold Fixed Points and Lorentzian Self-Consistency

This module develops foundational analytical and algebraic infrastructure for Ott--Antonsen
mean-field reductions of coupled phase-oscillator populations with Lorentzian (Cauchy)
natural-frequency distributions:

1. **Canonical Ott--Antonsen root map (`ottAntonsenRoot`)**: the continuous closed-unit-disk
   solution branch $\alpha(z)$ of the Riccati equilibrium equation
   $\alpha^2 + 2 i z \alpha - 1 = 0$ (equivalently $-i \nu \alpha + \frac{M}{2}(1 - \alpha^2) = 0$
   for $z = \nu / M$), piecewise formulas across locked ($|z| \le 1$) and unlocked ($|z| > 1$)
   detuning regimes, conjugation symmetry (`ottAntonsenRoot_neg`), unit-circle and strict-disk
   norm characterizations, uniqueness in the closed unit disk for unlocked frequencies and in the
   right half-plane for locked frequencies, and global continuity.
2. **Exact Lorentzian / Cauchy expectation identity (`lorentzianOrderMap`)**: the order-parameter
   response function $\gamma \mapsto \sqrt{1 + \gamma^2} - \gamma$ on $\mathbb{R}$ with
   positivity, unit bound, and global strict antitonicity, together with integrability and exact
   Bochner integral evaluations of $\overline{\alpha(x)}$ and $\alpha(x)$ against Mathlib's
   centred Cauchy density `ProbabilityTheory.cauchyPDFReal 0 γ` (as well as `cauchyMeasure 0 γ`
   and rescaled frequencies $x / M$) proved via an elementary arctangent antiderivative and the
   fundamental theorem of calculus.
3. **Lorentzian self-consistency and rational higher-order bifurcation calculus**: the exact
   quadratic equivalence $S = \sqrt{1 + (c/S)^2} - c/S \iff S^2 = 1 - 2c$ and a complete
   classification of positive solutions to the higher-order rational self-consistency equation
   $x = \alpha - \beta / (p + q x)$ with $x > 0$ and $p + q x > 0$, including factored and
   expanded quadratic reductions, nonexistence for $\alpha \le 0$ and Vieta root-pair obstruction
   for $\alpha < 0$, explicit branch formulas `rationalSelfConsistentRootMinus` and
   `rationalSelfConsistentRootPlus`, the sharp two-branch coexistence interval
   $-\alpha q + 2\sqrt{q\beta} < p < \beta / \alpha$ for $q > \beta / \alpha^2$, supercritical
   uniqueness for $p > \beta / \alpha$, and non-coexistence for $0 < q \le \beta / \alpha^2$.

## Main declarations

- `Dynamics.ottAntonsenRoot`, `Dynamics.ottAntonsenRoot_def`,
  `Dynamics.ottAntonsenRoot_of_abs_le_one`, `Dynamics.ottAntonsenRoot_of_one_lt`,
  `Dynamics.ottAntonsenRoot_of_lt_neg_one`, `Dynamics.re_ottAntonsenRoot`,
  `Dynamics.im_ottAntonsenRoot`, `Dynamics.ottAntonsenRoot_neg`,
  `Dynamics.ottAntonsenRoot_quadratic`, `Dynamics.riccati_eq_zero_iff_quadratic`,
  `Dynamics.ottAntonsenRoot_riccati`, `Dynamics.norm_ottAntonsenRoot_of_abs_le_one`,
  `Dynamics.norm_ottAntonsenRoot_lt_one_of_one_lt_abs`, `Dynamics.norm_ottAntonsenRoot_le_one`,
  `Dynamics.norm_ottAntonsenRoot_eq_one_iff`,
  `Dynamics.eq_ottAntonsenRoot_of_quadratic_of_norm_le_one`,
  `Dynamics.eq_ottAntonsenRoot_of_quadratic_of_re_nonneg`, `Dynamics.continuous_ottAntonsenRoot`.
- `Dynamics.lorentzianOrderMap`, `Dynamics.lorentzianOrderMap_def`,
  `Dynamics.lorentzianOrderMap_zero`, `Dynamics.lorentzianOrderMap_pos`,
  `Dynamics.lorentzianOrderMap_le_one_of_nonneg`, `Dynamics.strictAnti_lorentzianOrderMap`,
  `Dynamics.integrable_star_ottAntonsenRoot_mul_cauchyPDFReal`,
  `Dynamics.integrable_ottAntonsenRoot_mul_cauchyPDFReal`,
  `Dynamics.integral_star_ottAntonsenRoot_mul_cauchyPDFReal`,
  `Dynamics.integral_ottAntonsenRoot_mul_cauchyPDFReal`,
  `Dynamics.integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal`,
  `Dynamics.integral_ottAntonsenRoot_div_mul_cauchyPDFReal`,
  `Dynamics.integral_star_ottAntonsenRoot_mul_lorentzian`,
  `Dynamics.integral_star_ottAntonsenRoot_div_mul_lorentzian`,
  `Dynamics.integral_star_ottAntonsenRoot_cauchyMeasure`.
- `Dynamics.eq_lorentzianOrderMap_div_iff`, `Dynamics.rationalSelfConsistent_iff_factored`,
  `Dynamics.factored_eq_iff_quadratic`, `Dynamics.rationalSelfConsistent_iff_quadratic`,
  `Dynamics.not_rationalSelfConsistent_of_nonpos`,
  `Dynamics.not_exists_two_pos_roots_quadratic_of_neg`,
  `Dynamics.rationalSelfConsistentRootMinus`, `Dynamics.rationalSelfConsistentRootPlus`,
  `Dynamics.rationalSelfConsistent_two_branch_iff`,
  `Dynamics.existsUnique_rationalSelfConsistent_of_div_lt`,
  `Dynamics.not_exists_two_rationalSelfConsistent_of_le_div_sq`,
  `Dynamics.not_rationalSelfConsistent_of_lt_saddleNode`.

## References

* Md Sayeed Anwar, Gourab Kumar Sar, Timoteo Carletti, Dibakar Ghosh, *A two-dimensional
  swarmalator model with higher-order interactions*, arXiv:2504.16599 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace Dynamics

/-! ### Canonical Ott--Antonsen root map -/

section OttAntonsenRoot

/-- The canonical closed-unit-disk root branch $\alpha(z)$ of the Ott--Antonsen Riccati
equilibrium equation $\alpha^2 + 2 i z \alpha - 1 = 0$ for dimensionless frequency detuning
$z \in \mathbb{R}$. -/
noncomputable def ottAntonsenRoot (z : ℝ) : ℂ :=
  if |z| ≤ 1 then
    (Real.sqrt (1 - z ^ 2) : ℂ) - Complex.I * (z : ℂ)
  else if 1 < z then
    -Complex.I * ((z - Real.sqrt (z ^ 2 - 1) : ℝ) : ℂ)
  else
    -Complex.I * ((z + Real.sqrt (z ^ 2 - 1) : ℝ) : ℂ)

theorem ottAntonsenRoot_def (z : ℝ) :
    ottAntonsenRoot z =
      if |z| ≤ 1 then
        (Real.sqrt (1 - z ^ 2) : ℂ) - Complex.I * (z : ℂ)
      else if 1 < z then
        -Complex.I * ((z - Real.sqrt (z ^ 2 - 1) : ℝ) : ℂ)
      else
        -Complex.I * ((z + Real.sqrt (z ^ 2 - 1) : ℝ) : ℂ) :=
  rfl

theorem ottAntonsenRoot_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) :
    ottAntonsenRoot z = (Real.sqrt (1 - z ^ 2) : ℂ) - Complex.I * (z : ℂ) := by
  simp [ottAntonsenRoot_def, hz]

theorem ottAntonsenRoot_of_one_lt {z : ℝ} (hz : 1 < z) :
    ottAntonsenRoot z = -Complex.I * ((z - Real.sqrt (z ^ 2 - 1) : ℝ) : ℂ) := by
  have hnot : ¬ |z| ≤ 1 := by linarith [le_abs_self z]
  simp [ottAntonsenRoot_def, hnot, hz]

theorem ottAntonsenRoot_of_lt_neg_one {z : ℝ} (hz : z < -1) :
    ottAntonsenRoot z = -Complex.I * ((z + Real.sqrt (z ^ 2 - 1) : ℝ) : ℂ) := by
  have hnot : ¬ |z| ≤ 1 := fun h ↦ by linarith [(abs_le.mp h).1]
  have hnot_gt : ¬ 1 < z := by linarith
  simp [ottAntonsenRoot_def, hnot, hnot_gt]

@[simp]
theorem ottAntonsenRoot_zero : ottAntonsenRoot 0 = 1 := by
  rw [ottAntonsenRoot_of_abs_le_one (by norm_num)]
  simp

@[simp]
theorem ottAntonsenRoot_one : ottAntonsenRoot 1 = -Complex.I := by
  rw [ottAntonsenRoot_of_abs_le_one (by norm_num)]
  simp

@[simp]
theorem ottAntonsenRoot_neg_one : ottAntonsenRoot (-1) = Complex.I := by
  rw [ottAntonsenRoot_of_abs_le_one (by norm_num)]
  simp

theorem re_ottAntonsenRoot (z : ℝ) :
    (ottAntonsenRoot z).re = if |z| ≤ 1 then Real.sqrt (1 - z ^ 2) else 0 := by
  by_cases hz : |z| ≤ 1
  · simp [ottAntonsenRoot_of_abs_le_one hz, hz]
  · rcases lt_abs.mp (lt_of_not_ge hz) with hz1 | hz1
    · simp [hz, ottAntonsenRoot_of_one_lt hz1]
    · simp [hz, ottAntonsenRoot_of_lt_neg_one (by linarith)]

theorem re_ottAntonsenRoot_eq_sqrt (z : ℝ) :
    (ottAntonsenRoot z).re = Real.sqrt (1 - z ^ 2) := by
  rw [re_ottAntonsenRoot]
  split_ifs with hz
  · rfl
  · have hlt : 1 < |z| := lt_of_not_ge hz
    have hsq : 1 < z ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z]
    exact (Real.sqrt_eq_zero_of_nonpos (by linarith)).symm

theorem re_ottAntonsenRoot_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) :
    (ottAntonsenRoot z).re = Real.sqrt (1 - z ^ 2) := by
  simp [re_ottAntonsenRoot, hz]

theorem re_ottAntonsenRoot_of_one_lt_abs {z : ℝ} (hz : 1 < |z|) :
    (ottAntonsenRoot z).re = 0 := by
  simp [re_ottAntonsenRoot, not_le.mpr hz]

theorem re_ottAntonsenRoot_nonneg (z : ℝ) : 0 ≤ (ottAntonsenRoot z).re := by
  rw [re_ottAntonsenRoot_eq_sqrt]
  exact Real.sqrt_nonneg _

theorem re_ottAntonsenRoot_neg (z : ℝ) :
    (ottAntonsenRoot (-z)).re = (ottAntonsenRoot z).re := by
  simp [re_ottAntonsenRoot_eq_sqrt]

theorem im_ottAntonsenRoot (z : ℝ) :
    (ottAntonsenRoot z).im =
      if |z| ≤ 1 then -z
      else if 1 < z then -(z - Real.sqrt (z ^ 2 - 1))
      else -(z + Real.sqrt (z ^ 2 - 1)) := by
  by_cases hz : |z| ≤ 1
  · simp [ottAntonsenRoot_of_abs_le_one hz, hz]
  · rcases lt_abs.mp (lt_of_not_ge hz) with hz1 | hz1
    · simp [hz, hz1, ottAntonsenRoot_of_one_lt hz1]
    · have hzn : z < -1 := by linarith
      have hnot_gt : ¬ 1 < z := by linarith
      simp [hz, hnot_gt, ottAntonsenRoot_of_lt_neg_one hzn]

theorem im_ottAntonsenRoot_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) :
    (ottAntonsenRoot z).im = -z := by
  simp [im_ottAntonsenRoot, hz]

theorem im_ottAntonsenRoot_of_one_lt {z : ℝ} (hz : 1 < z) :
    (ottAntonsenRoot z).im = -(z - Real.sqrt (z ^ 2 - 1)) := by
  have hnot : ¬ |z| ≤ 1 := by linarith [le_abs_self z]
  simp [im_ottAntonsenRoot, hnot, hz]

theorem im_ottAntonsenRoot_of_lt_neg_one {z : ℝ} (hz : z < -1) :
    (ottAntonsenRoot z).im = -(z + Real.sqrt (z ^ 2 - 1)) := by
  have hnot : ¬ |z| ≤ 1 := fun h ↦ by linarith [(abs_le.mp h).1]
  have hnot_gt : ¬ 1 < z := by linarith
  simp [im_ottAntonsenRoot, hnot, hnot_gt]

theorem im_ottAntonsenRoot_neg (z : ℝ) :
    (ottAntonsenRoot (-z)).im = -(ottAntonsenRoot z).im := by
  by_cases hz : |z| ≤ 1
  · have hneg : |-z| ≤ 1 := by simpa [abs_neg] using hz
    rw [im_ottAntonsenRoot_of_abs_le_one hneg, im_ottAntonsenRoot_of_abs_le_one hz, neg_neg]
  · rcases lt_abs.mp (lt_of_not_ge hz) with hz1 | hz1
    · rw [im_ottAntonsenRoot_of_lt_neg_one (by linarith), im_ottAntonsenRoot_of_one_lt hz1,
        neg_sq]
      ring
    · rw [im_ottAntonsenRoot_of_one_lt (by linarith),
        im_ottAntonsenRoot_of_lt_neg_one (by linarith), neg_sq]
      ring

/-- Negating the frequency ratio $z$ conjugates the Ott--Antonsen root:
$\alpha(-z) = \overline{\alpha(z)}$. -/
theorem ottAntonsenRoot_neg (z : ℝ) :
    ottAntonsenRoot (-z) = star (ottAntonsenRoot z) := by
  apply Complex.ext
  · simpa using re_ottAntonsenRoot_neg z
  · simpa using im_ottAntonsenRoot_neg z

private lemma quadratic_neg_I_mul_real (z y : ℝ) (hy : y ^ 2 = z ^ 2 - 1) :
    (-Complex.I * ((z + y : ℝ) : ℂ)) ^ 2 +
        2 * Complex.I * (z : ℂ) * (-Complex.I * ((z + y : ℝ) : ℂ)) - 1 = 0 := by
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
  · have hre :
        ((-Complex.I * ((z + y : ℝ) : ℂ)) ^ 2 +
            2 * Complex.I * (z : ℂ) * (-Complex.I * ((z + y : ℝ) : ℂ)) - 1).re =
          z ^ 2 - y ^ 2 - 1 := by
      simp [sq]
      ring
    rw [hre, hy]
    ring
  · simp [sq]

/-- For every real $z$, `Dynamics.ottAntonsenRoot z` solves the Ott--Antonsen quadratic
$\alpha^2 + 2 i z \alpha - 1 = 0$. -/
theorem ottAntonsenRoot_quadratic (z : ℝ) :
    ottAntonsenRoot z ^ 2 + 2 * Complex.I * (z : ℂ) * ottAntonsenRoot z - 1 = 0 := by
  by_cases hz : |z| ≤ 1
  · have hsq_nonneg : 0 ≤ 1 - z ^ 2 := by
      have : z ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
      linarith
    rw [ottAntonsenRoot_of_abs_le_one hz]
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
    · have hre :
          (((Real.sqrt (1 - z ^ 2) : ℂ) - Complex.I * (z : ℂ)) ^ 2 +
              2 * Complex.I * (z : ℂ) *
                ((Real.sqrt (1 - z ^ 2) : ℂ) - Complex.I * (z : ℂ)) - 1).re =
            Real.sqrt (1 - z ^ 2) ^ 2 + z ^ 2 - 1 := by
        simp [sq]
        ring
      rw [hre, Real.sq_sqrt hsq_nonneg]
      ring
    · simp [sq]
      ring
  · have hgt : 1 < |z| := lt_of_not_ge hz
    have hsq_nonneg : 0 ≤ z ^ 2 - 1 := by
      have : 1 < z ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
      linarith
    rcases lt_abs.mp hgt with hz1 | hz1
    · rw [ottAntonsenRoot_of_one_lt hz1, sub_eq_add_neg]
      exact quadratic_neg_I_mul_real z (-Real.sqrt (z ^ 2 - 1))
        (by rw [neg_sq, Real.sq_sqrt hsq_nonneg])
    · rw [ottAntonsenRoot_of_lt_neg_one (by linarith)]
      exact quadratic_neg_I_mul_real z (Real.sqrt (z ^ 2 - 1)) (Real.sq_sqrt hsq_nonneg)

/-- For nonzero coupling $M \neq 0$, the Ott--Antonsen Riccati equilibrium equation
$-i\nu\alpha + \frac{M}{2}(1 - \alpha^2) = 0$ is equivalent to the normalized quadratic
$\alpha^2 + 2 i (\nu / M) \alpha - 1 = 0$. -/
theorem riccati_eq_zero_iff_quadratic {ν M : ℝ} (hM : M ≠ 0) (α : ℂ) :
    -Complex.I * (ν : ℂ) * α + ((M : ℂ) / 2) * (1 - α ^ 2) = 0 ↔
      α ^ 2 + 2 * Complex.I * ((ν / M : ℝ) : ℂ) * α - 1 = 0 := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hid :
      -Complex.I * (ν : ℂ) * α + ((M : ℂ) / 2) * (1 - α ^ 2) =
        -((M : ℂ) / 2) * (α ^ 2 + 2 * Complex.I * ((ν / M : ℝ) : ℂ) * α - 1) := by
    push_cast
    field_simp [hMC]
    ring
  rw [hid, mul_eq_zero]
  have hcoeff : -((M : ℂ) / 2) ≠ 0 := by simp [hMC]
  simp [hcoeff]

/-- For nonzero coupling $M \neq 0$, `Dynamics.ottAntonsenRoot (ν / M)` is an equilibrium of the
Ott--Antonsen Riccati equation $-i\nu\alpha + \frac{M}{2}(1 - \alpha^2) = 0$. -/
theorem ottAntonsenRoot_riccati {ν M : ℝ} (hM : M ≠ 0) :
    -Complex.I * (ν : ℂ) * ottAntonsenRoot (ν / M) +
      ((M : ℂ) / 2) * (1 - ottAntonsenRoot (ν / M) ^ 2) = 0 :=
  (riccati_eq_zero_iff_quadratic hM _).mpr (ottAntonsenRoot_quadratic (ν / M))

/-- On the locked detuning range $|z| \le 1$, `Dynamics.ottAntonsenRoot z` lies on the unit
circle. -/
theorem norm_ottAntonsenRoot_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) :
    ‖ottAntonsenRoot z‖ = 1 := by
  have hsq_nonneg : 0 ≤ 1 - z ^ 2 := by
    have : z ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    linarith
  have hnsq : ‖ottAntonsenRoot z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_ottAntonsenRoot_of_abs_le_one hz,
      im_ottAntonsenRoot_of_abs_le_one hz, ← sq, ← sq, Real.sq_sqrt hsq_nonneg]
    ring
  nlinarith [norm_nonneg (ottAntonsenRoot z)]

private lemma sub_sqrt_sq_sub_one_mem_Ioo {w : ℝ} (hw : 1 < w) :
    0 ≤ w - Real.sqrt (w ^ 2 - 1) ∧ w - Real.sqrt (w ^ 2 - 1) < 1 := by
  have hpos : 0 < w ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr hpos
  have hsqrt_lt : Real.sqrt (w ^ 2 - 1) < w := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hsum_gt : 1 < w + Real.sqrt (w ^ 2 - 1) := by linarith
  have hprod : (w - Real.sqrt (w ^ 2 - 1)) * (w + Real.sqrt (w ^ 2 - 1)) = 1 := by
    calc
      (w - Real.sqrt (w ^ 2 - 1)) * (w + Real.sqrt (w ^ 2 - 1))
          = w ^ 2 - Real.sqrt (w ^ 2 - 1) ^ 2 := by ring
      _ = w ^ 2 - (w ^ 2 - 1) := by rw [Real.sq_sqrt hpos.le]
      _ = 1 := by ring
  exact ⟨by linarith, by nlinarith⟩

/-- On the unlocked detuning range $1 < |z|$, `Dynamics.ottAntonsenRoot z` lies strictly inside the
open unit disk. -/
theorem norm_ottAntonsenRoot_lt_one_of_one_lt_abs {z : ℝ} (hz : 1 < |z|) :
    ‖ottAntonsenRoot z‖ < 1 := by
  rcases lt_abs.mp hz with hz1 | hz1
  · obtain ⟨h0, h1⟩ := sub_sqrt_sq_sub_one_mem_Ioo hz1
    rw [ottAntonsenRoot_of_one_lt hz1, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  · have hzn : z < -1 := by linarith
    obtain ⟨h0, h1⟩ := sub_sqrt_sq_sub_one_mem_Ioo (by linarith : 1 < -z)
    rw [ottAntonsenRoot_of_lt_neg_one hzn, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have habs : |z + Real.sqrt (z ^ 2 - 1)| = (-z) - Real.sqrt ((-z) ^ 2 - 1) := by
      have hsq : z ^ 2 - 1 = (-z) ^ 2 - 1 := by ring
      rw [hsq, abs_of_nonpos (by linarith)]
      ring
    rwa [habs]

/-- For every real $z$, `Dynamics.ottAntonsenRoot z` lies in the closed unit disk. -/
theorem norm_ottAntonsenRoot_le_one (z : ℝ) : ‖ottAntonsenRoot z‖ ≤ 1 := by
  by_cases hz : |z| ≤ 1
  · exact (norm_ottAntonsenRoot_of_abs_le_one hz).le
  · exact (norm_ottAntonsenRoot_lt_one_of_one_lt_abs (lt_of_not_ge hz)).le

/-- `Dynamics.ottAntonsenRoot z` lies on the unit circle if and only if $|z| \le 1$. -/
theorem norm_ottAntonsenRoot_eq_one_iff {z : ℝ} :
    ‖ottAntonsenRoot z‖ = 1 ↔ |z| ≤ 1 := by
  refine ⟨fun h ↦ ?_, norm_ottAntonsenRoot_of_abs_le_one⟩
  by_contra hz
  linarith [norm_ottAntonsenRoot_lt_one_of_one_lt_abs (lt_of_not_ge hz)]

/-- Uniqueness in the closed unit disk for unlocked frequencies ($1 < |z|$): any solution
$\alpha \in \mathbb{C}$ of $\alpha^2 + 2 i z \alpha - 1 = 0$ with $\|\alpha\| \le 1$ equals
`Dynamics.ottAntonsenRoot z`. -/
theorem eq_ottAntonsenRoot_of_quadratic_of_norm_le_one {z : ℝ} {α : ℂ}
    (hz : 1 < |z|) (hq : α ^ 2 + 2 * Complex.I * (z : ℂ) * α - 1 = 0) (hα : ‖α‖ ≤ 1) :
    α = ottAntonsenRoot z := by
  by_contra hne
  set α₀ := ottAntonsenRoot z
  have hq₀ : α₀ ^ 2 + 2 * Complex.I * (z : ℂ) * α₀ - 1 = 0 := ottAntonsenRoot_quadratic z
  have hfac : (α - α₀) * (α + α₀ + 2 * Complex.I * (z : ℂ)) = 0 := by
    linear_combination hq - hq₀
  have hsum : α + α₀ + 2 * Complex.I * (z : ℂ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hα_eq : α = -(α₀ + 2 * Complex.I * (z : ℂ)) := by linear_combination hsum
  have hprod : α * α₀ = -1 := by linear_combination α₀ * hα_eq - hq₀
  have hnorm_prod : ‖α‖ * ‖α₀‖ = 1 := by
    rw [← norm_mul, hprod, norm_neg, norm_one]
  have hlt : ‖α₀‖ < 1 := norm_ottAntonsenRoot_lt_one_of_one_lt_abs hz
  nlinarith [norm_nonneg α, norm_nonneg α₀]

/-- Uniqueness of the stable root branch for locked frequencies ($|z| \le 1$): any solution
$\alpha \in \mathbb{C}$ of $\alpha^2 + 2 i z \alpha - 1 = 0$ with $\mathrm{Re}(\alpha) \ge 0$
equals `Dynamics.ottAntonsenRoot z`. -/
theorem eq_ottAntonsenRoot_of_quadratic_of_re_nonneg {z : ℝ} {α : ℂ}
    (hz : |z| ≤ 1) (hq : α ^ 2 + 2 * Complex.I * (z : ℂ) * α - 1 = 0) (hre : 0 ≤ α.re) :
    α = ottAntonsenRoot z := by
  by_cases heq : α = ottAntonsenRoot z
  · exact heq
  · set α₀ := ottAntonsenRoot z
    have hq₀ : α₀ ^ 2 + 2 * Complex.I * (z : ℂ) * α₀ - 1 = 0 := ottAntonsenRoot_quadratic z
    have hfac : (α - α₀) * (α + α₀ + 2 * Complex.I * (z : ℂ)) = 0 := by
      linear_combination hq - hq₀
    have hsum : α + α₀ + 2 * Complex.I * (z : ℂ) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr heq)
    have hre_add : α.re + α₀.re = 0 := by
      simpa using congrArg Complex.re hsum
    have him_add : α.im + α₀.im + 2 * z = 0 := by
      simpa using congrArg Complex.im hsum
    have hα₀_re : 0 ≤ α₀.re := re_ottAntonsenRoot_nonneg z
    have him₀ : α₀.im = -z := im_ottAntonsenRoot_of_abs_le_one hz
    apply Complex.ext <;> linarith

/-- The canonical Ott--Antonsen root map `Dynamics.ottAntonsenRoot` is globally continuous on
$\mathbb{R}$. -/
theorem continuous_ottAntonsenRoot : Continuous ottAntonsenRoot := by
  have hre_cont : Continuous (fun z : ℝ ↦ (ottAntonsenRoot z).re) := by
    have hre : (fun z : ℝ ↦ (ottAntonsenRoot z).re) = fun z ↦ Real.sqrt (1 - z ^ 2) :=
      funext re_ottAntonsenRoot_eq_sqrt
    rw [hre]
    fun_prop
  let imLeft : ℝ → ℝ := fun z ↦ if z ≤ -1 then -(z + Real.sqrt (z ^ 2 - 1)) else -z
  have himLeft : Continuous imLeft :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun z hz ↦ by
      rw [hz]; norm_num
  let imAll : ℝ → ℝ := fun z ↦ if 1 ≤ z then -(z - Real.sqrt (z ^ 2 - 1)) else imLeft z
  have himAll : Continuous imAll :=
    Continuous.if_le (by fun_prop) himLeft continuous_const continuous_id fun z hz ↦ by
      have hz' : z = 1 := hz.symm
      rw [hz']
      simp [imLeft]
  have him_eq : (fun z : ℝ ↦ (ottAntonsenRoot z).im) = imAll := by
    funext z
    by_cases hz : |z| ≤ 1
    · rw [im_ottAntonsenRoot_of_abs_le_one hz]
      rcases eq_or_lt_of_le (abs_le.mp hz).2 with h1 | h1
      · subst h1; simp [imAll]
      · rcases eq_or_lt_of_le (abs_le.mp hz).1 with hneg1 | hneg1
        · have : z = -1 := hneg1.symm; subst this; simp [imAll, imLeft]
        · simp [imAll, imLeft, not_le.mpr h1, not_le.mpr hneg1]
    · rcases lt_abs.mp (lt_of_not_ge hz) with hz1 | hz1
      · rw [im_ottAntonsenRoot_of_one_lt hz1]; simp [imAll, hz1.le]
      · have hzn : z < -1 := by linarith
        rw [im_ottAntonsenRoot_of_lt_neg_one hzn]
        simp [imAll, imLeft, (by linarith : ¬ 1 ≤ z), hzn.le]
  have him_cont : Continuous (fun z : ℝ ↦ (ottAntonsenRoot z).im) := by rwa [him_eq]
  have hdecomp :
      ottAntonsenRoot =
        fun z : ℝ ↦ ((ottAntonsenRoot z).re : ℂ) + ((ottAntonsenRoot z).im : ℂ) * Complex.I :=
    funext fun z ↦ (Complex.re_add_im (ottAntonsenRoot z)).symm
  rw [hdecomp]
  exact (Complex.continuous_ofReal.comp hre_cont).add
    ((Complex.continuous_ofReal.comp him_cont).mul continuous_const)

end OttAntonsenRoot

/-! ### Lorentzian order-parameter response map and Cauchy expectation -/

section LorentzianIntegral

/-- The Lorentzian Ott--Antonsen order-parameter map $\gamma \mapsto \sqrt{1 + \gamma^2} - \gamma$
giving the real expectation of $\overline{\alpha(x)}$ under a centred Cauchy distribution of
dimensionless half-width $\gamma$. -/
noncomputable def lorentzianOrderMap (γ : ℝ) : ℝ :=
  Real.sqrt (1 + γ ^ 2) - γ

theorem lorentzianOrderMap_def (γ : ℝ) :
    lorentzianOrderMap γ = Real.sqrt (1 + γ ^ 2) - γ :=
  rfl

@[simp]
theorem lorentzianOrderMap_zero : lorentzianOrderMap 0 = 1 := by
  simp [lorentzianOrderMap_def]

theorem lorentzianOrderMap_mul_add_sqrt (γ : ℝ) :
    lorentzianOrderMap γ * (Real.sqrt (1 + γ ^ 2) + γ) = 1 := by
  rw [lorentzianOrderMap_def]
  calc
    (Real.sqrt (1 + γ ^ 2) - γ) * (Real.sqrt (1 + γ ^ 2) + γ)
        = Real.sqrt (1 + γ ^ 2) ^ 2 - γ ^ 2 := by ring
    _ = (1 + γ ^ 2) - γ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = 1 := by ring

/-- `Dynamics.lorentzianOrderMap γ` is strictly positive for all $\gamma \in \mathbb{R}$. -/
theorem lorentzianOrderMap_pos (γ : ℝ) : 0 < lorentzianOrderMap γ := by
  rw [lorentzianOrderMap_def]
  have hlt : γ < Real.sqrt (1 + γ ^ 2) := by
    by_cases hγ : 0 ≤ γ
    · rw [Real.lt_sqrt (by positivity)]; linarith
    · exact lt_of_lt_of_le (not_le.mp hγ) (Real.sqrt_nonneg _)
  linarith

/-- For every $\gamma \ge 0$, `Dynamics.lorentzianOrderMap γ ≤ 1`. -/
theorem lorentzianOrderMap_le_one_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    lorentzianOrderMap γ ≤ 1 := by
  rw [lorentzianOrderMap_def]
  have hle : Real.sqrt (1 + γ ^ 2) ≤ 1 + γ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  linarith

/-- `Dynamics.lorentzianOrderMap` is strictly decreasing on all of $\mathbb{R}$. -/
theorem strictAnti_lorentzianOrderMap : StrictAnti lorentzianOrderMap := by
  intro a b hab
  rw [lorentzianOrderMap_def, lorentzianOrderMap_def]
  have ha : a < Real.sqrt (1 + a ^ 2) := by
    have := lorentzianOrderMap_pos a; rw [lorentzianOrderMap_def] at this; linarith
  have hb : b < Real.sqrt (1 + b ^ 2) := by
    have := lorentzianOrderMap_pos b; rw [lorentzianOrderMap_def] at this; linarith
  have hsum_pos : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by positivity
  have h1 : b ^ 2 - a ^ 2 < (b - a) * (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) := by
    calc
      b ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
      _ < (b - a) * (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) :=
        mul_lt_mul_of_pos_left (add_lt_add ha hb) (sub_pos.mpr hab)
  have h2 :
      (Real.sqrt (1 + b ^ 2) - Real.sqrt (1 + a ^ 2)) *
          (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = b ^ 2 - a ^ 2 := by
    calc
      (Real.sqrt (1 + b ^ 2) - Real.sqrt (1 + a ^ 2)) *
          (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2))
          = Real.sqrt (1 + b ^ 2) ^ 2 - Real.sqrt (1 + a ^ 2) ^ 2 := by ring
      _ = (1 + b ^ 2) - (1 + a ^ 2) := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = b ^ 2 - a ^ 2 := by ring
  nlinarith

private lemma integrable_ottAntonsenRoot_helper (x₀ : ℝ) (γ : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) (g : ℂ → ℂ) (hg_meas : Continuous g) (hg_norm : ∀ z : ℂ, ‖g z‖ = ‖z‖) :
    Integrable (fun x : ℝ ↦
      g (ottAntonsenRoot (f x)) * (ProbabilityTheory.cauchyPDFReal x₀ γ x : ℂ)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ g (ottAntonsenRoot (f x)) * (ProbabilityTheory.cauchyPDFReal x₀ γ x : ℂ))
      volume :=
    ((hg_meas.measurable.comp (continuous_ottAntonsenRoot.measurable.comp hf)).mul
      (Complex.continuous_ofReal.measurable.comp
        (ProbabilityTheory.measurable_cauchyPDFReal x₀ γ))).aestronglyMeasurable
  refine (ProbabilityTheory.integrable_cauchyPDFReal x₀ (γ := γ)).mono' hmeas
    (.of_forall fun x ↦ ?_)
  have hpdf_nonneg : 0 ≤ ProbabilityTheory.cauchyPDFReal x₀ γ x := by
    rw [ProbabilityTheory.cauchyPDFReal_def]; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpdf_nonneg, hg_norm]
  exact mul_le_of_le_one_left hpdf_nonneg (norm_ottAntonsenRoot_le_one (f x))

/-- For every location $x_0 \in \mathbb{R}$, scale $\gamma \in \mathbb{R}_{\ge 0}$, and measurable
frequency map $f : \mathbb{R} \to \mathbb{R}$, the complex product
$\overline{\alpha(f(x))} \cdot p_{x_0, \gamma}(x)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_star_ottAntonsenRoot_mul_cauchyPDFReal (x₀ : ℝ) (γ : ℝ≥0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x : ℝ ↦
      star (ottAntonsenRoot (f x)) * (ProbabilityTheory.cauchyPDFReal x₀ γ x : ℂ)) :=
  integrable_ottAntonsenRoot_helper x₀ γ hf star continuous_star norm_star

/-- For every location $x_0 \in \mathbb{R}$, scale $\gamma \in \mathbb{R}_{\ge 0}$, and measurable
frequency map $f : \mathbb{R} \to \mathbb{R}$, the complex product
$\alpha(f(x)) \cdot p_{x_0, \gamma}(x)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_ottAntonsenRoot_mul_cauchyPDFReal (x₀ : ℝ) (γ : ℝ≥0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x : ℝ ↦
      ottAntonsenRoot (f x) * (ProbabilityTheory.cauchyPDFReal x₀ γ x : ℂ)) :=
  integrable_ottAntonsenRoot_helper x₀ γ hf id continuous_id fun _ ↦ rfl

private lemma intervalIntegral_sqrt_one_sub_sq_mul_cauchyPDFReal {γ : ℝ≥0} (hγ : 0 < γ) :
    ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * ProbabilityTheory.cauchyPDFReal 0 γ x =
      lorentzianOrderMap (γ : ℝ) := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hγne : (γ : ℝ) ≠ 0 := hγpos.ne'
  set g : ℝ → ℝ := fun x ↦ Real.sqrt (1 - x ^ 2) * ProbabilityTheory.cauchyPDFReal 0 γ x
  have hpdf_cont : Continuous (ProbabilityTheory.cauchyPDFReal 0 γ) := by
    have hfun : ProbabilityTheory.cauchyPDFReal 0 γ =
        fun x ↦ Real.pi⁻¹ * (γ : ℝ) * ((x - 0) ^ 2 + (γ : ℝ) ^ 2)⁻¹ :=
      funext (ProbabilityTheory.cauchyPDFReal_def 0 γ)
    rw [hfun]
    exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x ↦ by positivity)
  have hg_cont : Continuous g := (Real.continuous_sqrt.comp (by fun_prop)).mul hpdf_cont
  have hsub :
      (∫ θ in -(Real.pi / 2)..(Real.pi / 2), g (Real.sin θ) * Real.cos θ) =
        ∫ x in Real.sin (-(Real.pi / 2))..Real.sin (Real.pi / 2), g x :=
    intervalIntegral.integral_comp_mul_deriv
      (fun θ _ ↦ Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn hg_cont
  have hsin_endpoints :
      (∫ x in Real.sin (-(Real.pi / 2))..Real.sin (Real.pi / 2), g x) =
        ∫ x in (-1 : ℝ)..1, g x := by
    simp [Real.sin_neg, Real.sin_pi_div_two]
  rw [← hsin_endpoints, ← hsub]
  have hintegrand_eq :
      EqOn (fun θ ↦ g (Real.sin θ) * Real.cos θ)
        (fun θ ↦ (γ : ℝ) * Real.cos θ ^ 2 / (Real.pi * (Real.sin θ ^ 2 + (γ : ℝ) ^ 2)))
        (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro θ hθ
    have hsqrt : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
      rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc hθ)]
    dsimp [g]
    rw [hsqrt, ProbabilityTheory.cauchyPDFReal_def, sub_zero]
    field_simp [Real.pi_ne_zero]
  have hint_rhs : IntervalIntegrable
      (fun θ ↦ (γ : ℝ) * Real.cos θ ^ 2 / (Real.pi * (Real.sin θ ^ 2 + (γ : ℝ) ^ 2)))
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    ((continuous_const.mul (Real.continuous_cos.pow 2)).div
      (continuous_const.mul ((Real.continuous_sin.pow 2).add continuous_const))
      fun θ ↦ ne_of_gt (mul_pos Real.pi_pos
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hγpos)))).intervalIntegrable _ _
  have hcongr :
      (∫ θ in -(Real.pi / 2)..(Real.pi / 2), g (Real.sin θ) * Real.cos θ) =
        ∫ θ in -(Real.pi / 2)..(Real.pi / 2),
          (γ : ℝ) * Real.cos θ ^ 2 / (Real.pi * (Real.sin θ ^ 2 + (γ : ℝ) ^ 2)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    exact hintegrand_eq (Set.Ioc_subset_Icc_self hθ)
  rw [hcongr]
  let r : ℝ := Real.sqrt (1 + (γ : ℝ) ^ 2)
  have hr_sq : r ^ 2 = 1 + (γ : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let F : ℝ → ℝ :=
    fun θ ↦ (r * Real.arctan ((r / (γ : ℝ)) * Real.tan θ) - (γ : ℝ) * θ) / Real.pi
  have hderiv : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F
        ((γ : ℝ) * Real.cos θ ^ 2 / (Real.pi * (Real.sin θ ^ 2 + (γ : ℝ) ^ 2))) θ := by
    intro θ hθ
    have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
    have hu := (Real.hasDerivAt_tan_of_mem_Ioo hθ).const_mul (r / (γ : ℝ))
    have harc := (Real.hasDerivAt_arctan ((r / (γ : ℝ)) * Real.tan θ)).comp θ hu
    have hlin : HasDerivAt (fun s : ℝ ↦ (γ : ℝ) * s) (γ : ℝ) θ := by
      simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (γ : ℝ)
    refine (((harc.const_mul r).sub hlin).div_const Real.pi).congr_deriv ?_
    have hden1 : 1 + ((r / (γ : ℝ)) * Real.tan θ) ^ 2 ≠ 0 := by positivity
    have hden2 : Real.sin θ ^ 2 + (γ : ℝ) ^ 2 ≠ 0 := by positivity
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne, hγne, Real.pi_ne_zero, hden1, hden2]
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hr_sq, hcos2]
    ring
  have hlim_bot : Tendsto F (𝓝[>] (-(Real.pi / 2))) (𝓝 (-(r - (γ : ℝ)) / 2)) := by
    have harc_bot := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_tan_neg_pi_div_two.const_mul_atBot (div_pos hr_pos hγpos))
    have hF_bot := ((harc_bot.const_mul r).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (γ : ℝ))).div_const Real.pi
    have hval : (r * -(Real.pi / 2) - (γ : ℝ) * -(Real.pi / 2)) / Real.pi = -(r - (γ : ℝ)) / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rwa [hval] at hF_bot
  have hlim_top : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 ((r - (γ : ℝ)) / 2)) := by
    have harc_top := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_tan_pi_div_two.const_mul_atTop (div_pos hr_pos hγpos))
    have hF_top := ((harc_top.const_mul r).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (γ : ℝ))).div_const Real.pi
    have hval : (r * (Real.pi / 2) - (γ : ℝ) * (Real.pi / 2)) / Real.pi = (r - (γ : ℝ)) / 2 := by
      field_simp [Real.pi_ne_zero]
    rwa [hval] at hF_top
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by linarith [Real.pi_pos]) hderiv hint_rhs hlim_bot hlim_top, lorentzianOrderMap_def]
  change (r - (γ : ℝ)) / 2 - -(r - (γ : ℝ)) / 2 = r - (γ : ℝ)
  ring

/-- **Exact Lorentzian / Cauchy expectation identity** for the conjugated Ott--Antonsen root:
for $\gamma > 0$,
$$\int_{\mathbb{R}} \overline{\alpha(x)} \, \frac{\gamma}{\pi (x^2 + \gamma^2)}\,dx
  = \sqrt{1 + \gamma^2} - \gamma.$$ -/
theorem integral_star_ottAntonsenRoot_mul_cauchyPDFReal {γ : ℝ≥0} (hγ : 0 < γ) :
    ∫ x : ℝ, star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ) =
      (lorentzianOrderMap (γ : ℝ) : ℂ) := by
  have hint := integrable_star_ottAntonsenRoot_mul_cauchyPDFReal 0 γ measurable_id
  have him_eq :
      (fun x : ℝ ↦
          (star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)).im) =
        fun x : ℝ ↦ -(ottAntonsenRoot x).im * ProbabilityTheory.cauchyPDFReal 0 γ x := by
    funext x; simp
  have him_odd :
      ∀ x : ℝ, -(ottAntonsenRoot (-x)).im * ProbabilityTheory.cauchyPDFReal 0 γ (-x) =
        -(-(ottAntonsenRoot x).im * ProbabilityTheory.cauchyPDFReal 0 γ x) := fun x ↦ by
    have hpdf :
        ProbabilityTheory.cauchyPDFReal 0 γ (-x) = ProbabilityTheory.cauchyPDFReal 0 γ x := by
      simp [ProbabilityTheory.cauchyPDFReal_def]
    rw [hpdf, im_ottAntonsenRoot_neg]
    ring
  have him_int :
      (∫ x : ℝ,
          (star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)).im) = 0 := by
    rw [him_eq]
    have hneg :
        (∫ x : ℝ, -(ottAntonsenRoot (-x)).im * ProbabilityTheory.cauchyPDFReal 0 γ (-x)) =
          ∫ x : ℝ, -(ottAntonsenRoot x).im * ProbabilityTheory.cauchyPDFReal 0 γ x := by
      simpa using Measure.integral_comp_mul_left
        (fun x : ℝ ↦ -(ottAntonsenRoot x).im * ProbabilityTheory.cauchyPDFReal 0 γ x) (-1)
    have hneg2 :
        (∫ x : ℝ, -(ottAntonsenRoot (-x)).im * ProbabilityTheory.cauchyPDFReal 0 γ (-x)) =
          -∫ x : ℝ, -(ottAntonsenRoot x).im * ProbabilityTheory.cauchyPDFReal 0 γ x := by
      simp_rw [him_odd]; exact integral_neg _
    linarith
  have hre_eq :
      (fun x : ℝ ↦
          (star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)).re) =
        fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * ProbabilityTheory.cauchyPDFReal 0 γ x := by
    funext x; simp [re_ottAntonsenRoot_eq_sqrt]
  have hsupp :
      ∀ x : ℝ, x ∉ Set.Ioc (-1 : ℝ) 1 →
        Real.sqrt (1 - x ^ 2) * ProbabilityTheory.cauchyPDFReal 0 γ x = 0 := fun x hx ↦ by
    have hnonpos : 1 - x ^ 2 ≤ 0 := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx <;> nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hnonpos, zero_mul]
  have hre_int :
      (∫ x : ℝ,
          (star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)).re) =
        lorentzianOrderMap (γ : ℝ) := by
    rw [hre_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral_sqrt_one_sub_sq_mul_cauchyPDFReal hγ
  have hint' :
      Integrable (fun x : ℝ ↦
        star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) := hint
  have hre_rclike :
      (∫ x : ℝ, star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)).re =
        RCLike.re (∫ x : ℝ, star (ottAntonsenRoot x) *
          (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) := rfl
  have him_rclike :
      (∫ x : ℝ, star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)).im =
        RCLike.im (∫ x : ℝ, star (ottAntonsenRoot x) *
          (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) := rfl
  apply Complex.ext
  · rw [hre_rclike, ← integral_re hint']; simpa using hre_int
  · rw [him_rclike, ← integral_im hint']; simpa using him_int

/-- **Exact Lorentzian / Cauchy expectation identity** for `Dynamics.ottAntonsenRoot`:
for $\gamma > 0$,
$$\int_{\mathbb{R}} \alpha(x) \, \frac{\gamma}{\pi (x^2 + \gamma^2)}\,dx
  = \sqrt{1 + \gamma^2} - \gamma.$$ -/
theorem integral_ottAntonsenRoot_mul_cauchyPDFReal {γ : ℝ≥0} (hγ : 0 < γ) :
    ∫ x : ℝ, ottAntonsenRoot x * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ) =
      (lorentzianOrderMap (γ : ℝ) : ℂ) := by
  have hconj :
      (∫ x : ℝ, ottAntonsenRoot x * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) =
        starRingEnd ℂ
          (∫ x : ℝ, star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Complex.conj_ofReal]
  rw [hconj, integral_star_ottAntonsenRoot_mul_cauchyPDFReal hγ]
  simp

/-- Rescaled Lorentzian / Cauchy expectation identity for $M > 0$ and $\delta > 0$:
$$\int_{\mathbb{R}} \overline{\alpha(x / M)} \, \frac{\delta}{\pi (x^2 + \delta^2)}\,dx
  = \sqrt{1 + (\delta / M)^2} - \delta / M.$$ -/
theorem integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal {M : ℝ} {δ : ℝ≥0}
    (hM : 0 < M) (hδ : 0 < δ) :
    ∫ x : ℝ, star (ottAntonsenRoot (x / M)) * (ProbabilityTheory.cauchyPDFReal 0 δ x : ℂ) =
      (lorentzianOrderMap ((δ : ℝ) / M) : ℂ) := by
  let γ : ℝ≥0 := ⟨(δ : ℝ) / M, div_nonneg δ.coe_nonneg hM.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp (div_pos (NNReal.coe_pos.mpr hδ) hM)
  have hscale :
      (fun x : ℝ ↦ star (ottAntonsenRoot (x / M)) * (ProbabilityTheory.cauchyPDFReal 0 δ x : ℂ)) =
        fun x : ℝ ↦ (M⁻¹ : ℂ) *
          (star (ottAntonsenRoot (x / M)) * (ProbabilityTheory.cauchyPDFReal 0 γ (x / M) : ℂ)) := by
    funext x
    have hpdf : ProbabilityTheory.cauchyPDFReal 0 δ x =
        M⁻¹ * ProbabilityTheory.cauchyPDFReal 0 γ (x / M) := by
      rw [ProbabilityTheory.cauchyPDFReal_def, ProbabilityTheory.cauchyPDFReal_def]
      have hγr : (γ : ℝ) = (δ : ℝ) / M := rfl
      rw [hγr, sub_zero, sub_zero]
      field_simp [hM.ne', Real.pi_ne_zero]
    rw [hpdf, Complex.ofReal_mul]
    push_cast
    ring
  rw [hscale, integral_const_mul,
    Measure.integral_comp_div
      (fun u : ℝ ↦ star (ottAntonsenRoot u) * (ProbabilityTheory.cauchyPDFReal 0 γ u : ℂ)) M,
    Complex.real_smul, abs_of_pos hM, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hM.ne', Complex.ofReal_one, one_mul,
    integral_star_ottAntonsenRoot_mul_cauchyPDFReal hγ]
  rfl

/-- Rescaled Lorentzian / Cauchy expectation identity for `Dynamics.ottAntonsenRoot`:
for $M > 0$ and $\delta > 0$,
$$\int_{\mathbb{R}} \alpha(x / M) \, \frac{\delta}{\pi (x^2 + \delta^2)}\,dx
  = \sqrt{1 + (\delta / M)^2} - \delta / M.$$ -/
theorem integral_ottAntonsenRoot_div_mul_cauchyPDFReal {M : ℝ} {δ : ℝ≥0}
    (hM : 0 < M) (hδ : 0 < δ) :
    ∫ x : ℝ, ottAntonsenRoot (x / M) * (ProbabilityTheory.cauchyPDFReal 0 δ x : ℂ) =
      (lorentzianOrderMap ((δ : ℝ) / M) : ℂ) := by
  have hconj :
      (∫ x : ℝ, ottAntonsenRoot (x / M) * (ProbabilityTheory.cauchyPDFReal 0 δ x : ℂ)) =
        starRingEnd ℂ (∫ x : ℝ,
          star (ottAntonsenRoot (x / M)) * (ProbabilityTheory.cauchyPDFReal 0 δ x : ℂ)) := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Complex.conj_ofReal]
  rw [hconj, integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal hM hδ]
  simp

/-- Real-parameter (`Real.toNNReal`) version of
`Dynamics.integral_star_ottAntonsenRoot_mul_cauchyPDFReal`. -/
theorem integral_star_ottAntonsenRoot_mul_cauchyPDFReal_toNNReal {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, star (ottAntonsenRoot x) *
        (ProbabilityTheory.cauchyPDFReal 0 γ.toNNReal x : ℂ) =
      (lorentzianOrderMap γ : ℂ) := by
  simpa [Real.coe_toNNReal γ hγ.le] using
    integral_star_ottAntonsenRoot_mul_cauchyPDFReal (Real.toNNReal_pos.mpr hγ)

/-- Real-parameter (`Real.toNNReal`) version of
`Dynamics.integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal`. -/
theorem integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal_toNNReal {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) :
    ∫ x : ℝ, star (ottAntonsenRoot (x / M)) *
        (ProbabilityTheory.cauchyPDFReal 0 δ.toNNReal x : ℂ) =
      (lorentzianOrderMap (δ / M) : ℂ) := by
  simpa [Real.coe_toNNReal δ hδ.le] using
    integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal hM (Real.toNNReal_pos.mpr hδ)

/-- Raw Lorentzian-density form of `Dynamics.integral_star_ottAntonsenRoot_mul_cauchyPDFReal`
for $\gamma > 0$. -/
theorem integral_star_ottAntonsenRoot_mul_lorentzian {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, star (ottAntonsenRoot x) * ((γ / (Real.pi * (x ^ 2 + γ ^ 2)) : ℝ) : ℂ) =
      (lorentzianOrderMap γ : ℂ) := by
  have hfun :
      (fun x : ℝ ↦ star (ottAntonsenRoot x) * ((γ / (Real.pi * (x ^ 2 + γ ^ 2)) : ℝ) : ℂ)) =
        fun x : ℝ ↦
          star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ.toNNReal x : ℂ) := by
    funext x
    congr 2
    rw [ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal γ hγ.le, sub_zero]
    field_simp [Real.pi_ne_zero]
  rw [hfun]
  exact integral_star_ottAntonsenRoot_mul_cauchyPDFReal_toNNReal hγ

/-- Raw Lorentzian-density form of `Dynamics.integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal`
for $M > 0$ and $\delta > 0$. -/
theorem integral_star_ottAntonsenRoot_div_mul_lorentzian {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∫ x : ℝ,
        star (ottAntonsenRoot (x / M)) * ((δ / (Real.pi * (x ^ 2 + δ ^ 2)) : ℝ) : ℂ) =
      (lorentzianOrderMap (δ / M) : ℂ) := by
  have hfun :
      (fun x : ℝ ↦
          star (ottAntonsenRoot (x / M)) * ((δ / (Real.pi * (x ^ 2 + δ ^ 2)) : ℝ) : ℂ)) =
        fun x : ℝ ↦ star (ottAntonsenRoot (x / M)) *
          (ProbabilityTheory.cauchyPDFReal 0 δ.toNNReal x : ℂ) := by
    funext x
    congr 2
    rw [ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal δ hδ.le, sub_zero]
    field_simp [Real.pi_ne_zero]
  rw [hfun]
  exact integral_star_ottAntonsenRoot_div_mul_cauchyPDFReal_toNNReal hM hδ

/-- Expectation of $\overline{\alpha(x)}$ under Mathlib's Cauchy measure
`ProbabilityTheory.cauchyMeasure 0 γ` for every scale $\gamma \in \mathbb{R}_{\ge 0}$,
including the zero-scale Dirac boundary $\gamma = 0$. -/
theorem integral_star_ottAntonsenRoot_cauchyMeasure (γ : ℝ≥0) :
    ∫ x : ℝ, star (ottAntonsenRoot x) ∂(ProbabilityTheory.cauchyMeasure 0 γ) =
      (lorentzianOrderMap (γ : ℝ) : ℂ) := by
  by_cases hγ : γ = 0
  · subst hγ
    simp [ProbabilityTheory.cauchyMeasure_zero_scale]
  · have hpos : 0 < γ := pos_iff_ne_zero.mpr hγ
    rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hγ,
      integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_cauchyPDF 0 γ)
        (.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
    have heq :
        (fun x : ℝ ↦ (ProbabilityTheory.cauchyPDF 0 γ x).toReal • star (ottAntonsenRoot x)) =
          fun x : ℝ ↦ star (ottAntonsenRoot x) * (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ) := by
      funext x
      have hpdf_nonneg : 0 ≤ ProbabilityTheory.cauchyPDFReal 0 γ x := by
        rw [ProbabilityTheory.cauchyPDFReal_def]; positivity
      rw [ProbabilityTheory.cauchyPDF_def, ENNReal.toReal_ofReal hpdf_nonneg,
        Complex.real_smul, mul_comm]
    rw [heq]
    exact integral_star_ottAntonsenRoot_mul_cauchyPDFReal hpos

end LorentzianIntegral

/-! ### Lorentzian self-consistency and rational higher-order bifurcation calculus -/

section SelfConsistency

/-- Lorentzian Ott--Antonsen self-consistency equivalence for $S > 0$ and $c \ge 0$:
$$S = \sqrt{1 + (c / S)^2} - c / S \iff S^2 = 1 - 2 c.$$ -/
theorem eq_lorentzianOrderMap_div_iff {S c : ℝ} (hS : 0 < S) (hc : 0 ≤ c) :
    S = lorentzianOrderMap (c / S) ↔ S ^ 2 = 1 - 2 * c := by
  rw [lorentzianOrderMap_def]
  have hsum_nonneg : 0 ≤ S + c / S := by positivity
  have hrad_nonneg : 0 ≤ 1 + (c / S) ^ 2 := by positivity
  constructor
  · intro h
    have hsqrt : Real.sqrt (1 + (c / S) ^ 2) = S + c / S := by linarith
    have hsq : 1 + (c / S) ^ 2 = (S + c / S) ^ 2 := by
      rw [← hsqrt, Real.sq_sqrt hrad_nonneg]
    have hmul : (S + c / S) ^ 2 = S ^ 2 + 2 * c + (c / S) ^ 2 := by
      field_simp [hS.ne']; ring
    linarith
  · intro h
    have hsq : (S + c / S) ^ 2 = 1 + (c / S) ^ 2 := by
      have hmul : (S + c / S) ^ 2 = S ^ 2 + 2 * c + (c / S) ^ 2 := by
        field_simp [hS.ne']; ring
      linarith
    have hsqrt : Real.sqrt (1 + (c / S) ^ 2) = S + c / S := by
      rw [← hsq, Real.sqrt_sq hsum_nonneg]
    linarith

/-- Reduction of the rational self-consistency system $x > 0$, $p + q x > 0$,
$x = \alpha - \beta / (p + q x)$ (for $\beta > 0$) to the factored polynomial system
$0 < x < \alpha$ and $(p + q x)(\alpha - x) = \beta$. -/
theorem rationalSelfConsistent_iff_factored {x α β p q : ℝ} (hβ : 0 < β) :
    (0 < x ∧ 0 < p + q * x ∧ x = α - β / (p + q * x)) ↔
      (0 < x ∧ x < α ∧ (p + q * x) * (α - x) = β) := by
  constructor
  · rintro ⟨hx, hden, heq⟩
    have hsub : α - x = β / (p + q * x) := by linarith
    have hfrac_pos : 0 < β / (p + q * x) := div_pos hβ hden
    have hfac : (p + q * x) * (α - x) = β := by
      rw [hsub]; field_simp [hden.ne']
    exact ⟨hx, by linarith, hfac⟩
  · rintro ⟨hx, hxlt, hfac⟩
    have hden : 0 < p + q * x := by
      by_contra hle
      have hnonpos : (p + q * x) * (α - x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (sub_pos.mpr hxlt).le
      linarith
    have hdiv : α - x = β / (p + q * x) := (eq_div_iff hden.ne').mpr (by rw [mul_comm]; exact hfac)
    exact ⟨hx, hden, by linarith⟩

/-- Equivalence between the factored rational equation $(p + q x)(\alpha - x) = \beta$ and the
expanded quadratic $q x^2 + (p - \alpha q) x + (\beta - \alpha p) = 0$. -/
theorem factored_eq_iff_quadratic (x α β p q : ℝ) :
    (p + q * x) * (α - x) = β ↔ q * x ^ 2 + (p - α * q) * x + (β - α * p) = 0 := by
  have hid :
      (p + q * x) * (α - x) - β = -(q * x ^ 2 + (p - α * q) * x + (β - α * p)) := by ring
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between the rational self-consistency system and the positive-bounded quadratic
system $0 < x < \alpha$, $q x^2 + (p - \alpha q) x + (\beta - \alpha p) = 0$. -/
theorem rationalSelfConsistent_iff_quadratic {x α β p q : ℝ} (hβ : 0 < β) :
    (0 < x ∧ 0 < p + q * x ∧ x = α - β / (p + q * x)) ↔
      (0 < x ∧ x < α ∧ q * x ^ 2 + (p - α * q) * x + (β - α * p) = 0) := by
  rw [rationalSelfConsistent_iff_factored hβ, factored_eq_iff_quadratic]

/-- When $\alpha \le 0$ and $\beta > 0$, the rational self-consistency equation
$x = \alpha - \beta / (p + q x)$ admits no solution with $x > 0$ and $p + q x > 0$. -/
theorem not_rationalSelfConsistent_of_nonpos {x α β p q : ℝ} (hα : α ≤ 0) (hβ : 0 < β) :
    ¬ (0 < x ∧ 0 < p + q * x ∧ x = α - β / (p + q * x)) := by
  rw [rationalSelfConsistent_iff_factored hβ]
  rintro ⟨hx, hxlt, _⟩
  linarith

/-- When $\alpha < 0$, $\beta > 0$, and $q \ge \beta / \alpha^2$, for every $p \in \mathbb{R}$
the cleared quadratic $q x^2 + (p - \alpha q) x + (\beta - \alpha p) = 0$ cannot admit two
distinct positive roots $x_1 \neq x_2$ (by Vieta sum and product signs). -/
theorem not_exists_two_pos_roots_quadratic_of_neg {α β p q : ℝ}
    (hα : α < 0) (hβ : 0 < β) (hq : β / α ^ 2 ≤ q) :
    ¬ ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ ≠ x₂ ∧
      q * x₁ ^ 2 + (p - α * q) * x₁ + (β - α * p) = 0 ∧
      q * x₂ ^ 2 + (p - α * q) * x₂ + (β - α * p) = 0 := by
  rintro ⟨x₁, x₂, hx₁, hx₂, hne, hq₁, hq₂⟩
  have hαsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα.ne
  have hq_pos : 0 < q := lt_of_lt_of_le (div_pos hβ hαsq) hq
  have hdiff : (x₁ - x₂) * (q * (x₁ + x₂) + (p - α * q)) = 0 := by
    linear_combination hq₁ - hq₂
  have hsum : p - α * q = -q * (x₁ + x₂) := by
    have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hconst : β - α * p = q * x₁ * x₂ := by linear_combination hq₁ - x₁ * hsum
  have hp_lt : p < α * q := by nlinarith
  have hαp : α ^ 2 * q < α * p := by nlinarith
  have hprod : 0 < q * x₁ * x₂ := mul_pos (mul_pos hq_pos hx₁) hx₂
  have hβ_le : β ≤ α ^ 2 * q := by linarith [(div_le_iff₀ hαsq).mp hq]
  linarith

/-- Even including repeated positive roots, when $\alpha < 0$, $\beta > 0$, and
$q \ge \beta / \alpha^2$, for every $p \in \mathbb{R}$ the cleared quadratic never factors over two
positive roots $x_1, x_2 > 0$. -/
theorem not_exists_pos_factorization_quadratic_of_neg {α β p q : ℝ}
    (hα : α < 0) (hβ : 0 < β) (hq : β / α ^ 2 ≤ q) :
    ¬ ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧
      ∀ x : ℝ, q * x ^ 2 + (p - α * q) * x + (β - α * p) = q * (x - x₁) * (x - x₂) := by
  rintro ⟨x₁, x₂, hx₁, hx₂, hfac⟩
  have hαsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα.ne
  have hq_pos : 0 < q := lt_of_lt_of_le (div_pos hβ hαsq) hq
  have h0 := hfac 0
  have h1 := hfac 1
  have hm1 := hfac (-1)
  have hconst : β - α * p = q * x₁ * x₂ := by linarith
  have hsum : p - α * q = -q * (x₁ + x₂) := by linarith
  have hp_lt : p < α * q := by nlinarith
  have hαp : α ^ 2 * q < α * p := by nlinarith
  have hprod : 0 < q * x₁ * x₂ := mul_pos (mul_pos hq_pos hx₁) hx₂
  have hβ_le : β ≤ α ^ 2 * q := by linarith [(div_le_iff₀ hαsq).mp hq]
  linarith

/-- The lower positive-branch root
$x_- = (\alpha q - p - \sqrt{(p + \alpha q)^2 - 4 q \beta}) / (2 q)$
of the rational self-consistency quadratic. -/
noncomputable def rationalSelfConsistentRootMinus (α β p q : ℝ) : ℝ :=
  (α * q - p - Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q)

/-- The upper positive-branch root
$x_+ = (\alpha q - p + \sqrt{(p + \alpha q)^2 - 4 q \beta}) / (2 q)$
of the rational self-consistency quadratic. -/
noncomputable def rationalSelfConsistentRootPlus (α β p q : ℝ) : ℝ :=
  (α * q - p + Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q)

theorem rationalSelfConsistentRootMinus_def (α β p q : ℝ) :
    rationalSelfConsistentRootMinus α β p q =
      (α * q - p - Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q) :=
  rfl

theorem rationalSelfConsistentRootPlus_def (α β p q : ℝ) :
    rationalSelfConsistentRootPlus α β p q =
      (α * q - p + Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q) :=
  rfl

theorem rationalSelfConsistentRootMinus_le_plus {α β p q : ℝ} (hq : 0 < q) :
    rationalSelfConsistentRootMinus α β p q ≤ rationalSelfConsistentRootPlus α β p q := by
  rw [rationalSelfConsistentRootMinus_def, rationalSelfConsistentRootPlus_def]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg ((p + α * q) ^ 2 - 4 * q * β)])
    (by positivity)

theorem rationalSelfConsistentRootMinus_lt_plus_iff {α β p q : ℝ} (hq : 0 < q) :
    rationalSelfConsistentRootMinus α β p q < rationalSelfConsistentRootPlus α β p q ↔
      4 * q * β < (p + α * q) ^ 2 := by
  rw [rationalSelfConsistentRootMinus_def, rationalSelfConsistentRootPlus_def,
    div_lt_div_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    have hdisc_pos := Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt ((p + α * q) ^ 2 - 4 * q * β))
    linarith
  · intro h
    have hsqrt_pos := Real.sqrt_pos.mpr (sub_pos.mpr h)
    linarith

private lemma quadratic_of_eq_pm_sqrt {x α β p q : ℝ} (hq : q ≠ 0)
    (hsq : (2 * q * x + (p - α * q)) ^ 2 = (p + α * q) ^ 2 - 4 * q * β) :
    q * x ^ 2 + (p - α * q) * x + (β - α * p) = 0 := by
  have hid :
      (2 * q * x + (p - α * q)) ^ 2 - ((p + α * q) ^ 2 - 4 * q * β) =
        4 * q * (q * x ^ 2 + (p - α * q) * x + (β - α * p)) := by ring
  have hmul : 4 * q * (q * x ^ 2 + (p - α * q) * x + (β - α * p)) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hq)

theorem quadratic_rationalSelfConsistentRootMinus {α β p q : ℝ}
    (hq : q ≠ 0) (hdisc : 4 * q * β ≤ (p + α * q) ^ 2) :
    q * rationalSelfConsistentRootMinus α β p q ^ 2 +
        (p - α * q) * rationalSelfConsistentRootMinus α β p q + (β - α * p) = 0 := by
  refine quadratic_of_eq_pm_sqrt hq ?_
  rw [rationalSelfConsistentRootMinus_def]
  have hlin :
      2 * q * ((α * q - p - Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q)) + (p - α * q) =
        -Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) := by
    field_simp [hq]; ring
  rw [hlin, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hdisc)]

theorem quadratic_rationalSelfConsistentRootPlus {α β p q : ℝ}
    (hq : q ≠ 0) (hdisc : 4 * q * β ≤ (p + α * q) ^ 2) :
    q * rationalSelfConsistentRootPlus α β p q ^ 2 +
        (p - α * q) * rationalSelfConsistentRootPlus α β p q + (β - α * p) = 0 := by
  refine quadratic_of_eq_pm_sqrt hq ?_
  rw [rationalSelfConsistentRootPlus_def]
  have hlin :
      2 * q * ((α * q - p + Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q)) + (p - α * q) =
        Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) := by
    field_simp [hq]; ring
  rw [hlin, Real.sq_sqrt (sub_nonneg.mpr hdisc)]

theorem eq_rootMinus_or_rootPlus_of_quadratic {x α β p q : ℝ} (hq : q ≠ 0)
    (hquad : q * x ^ 2 + (p - α * q) * x + (β - α * p) = 0) :
    x = rationalSelfConsistentRootMinus α β p q ∨
      x = rationalSelfConsistentRootPlus α β p q := by
  have hsq : (2 * q * x + (p - α * q)) ^ 2 = (p + α * q) ^ 2 - 4 * q * β := by
    linear_combination 4 * q * hquad
  have hdisc : 0 ≤ (p + α * q) ^ 2 - 4 * q * β := by rw [← hsq]; exact sq_nonneg _
  have hsq' :
      (2 * q * x + (p - α * q)) ^ 2 = Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) ^ 2 := by
    rw [Real.sq_sqrt hdisc, hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
  · right
    rw [rationalSelfConsistentRootPlus_def, eq_div_iff (mul_ne_zero (by norm_num) hq)]
    linear_combination hpos
  · left
    rw [rationalSelfConsistentRootMinus_def, eq_div_iff (mul_ne_zero (by norm_num) hq)]
    linear_combination hneg

private lemma rootPlus_lt_alpha_of_pos {α β p q : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (hp : 0 < p + α * q) :
    rationalSelfConsistentRootPlus α β p q < α := by
  have hsqrt_lt : Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) < p + α * q := by
    rw [Real.sqrt_lt' hp]; nlinarith
  rw [rationalSelfConsistentRootPlus_def, div_lt_iff₀ (by positivity)]
  linarith

/-- **Sharp two-branch coexistence characterization**: for $\alpha > 0$, $\beta > 0$, and
$q > \beta / \alpha^2$, the rational self-consistency equation $x = \alpha - \beta / (p + q x)$
admits two strictly ordered branches $0 < x_- < x_+ < \alpha$ if and only if $p$ lies in the
open coexistence window $(-\alpha q + 2\sqrt{q\beta},\, \beta / \alpha)$. -/
theorem rationalSelfConsistent_two_branch_iff {α β p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : β / α ^ 2 < q) :
    (0 < rationalSelfConsistentRootMinus α β p q ∧
        rationalSelfConsistentRootMinus α β p q < rationalSelfConsistentRootPlus α β p q ∧
        rationalSelfConsistentRootPlus α β p q < α) ↔
      (-α * q + 2 * Real.sqrt (q * β) < p ∧ p < β / α) := by
  have hαsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα.ne'
  have hq_pos : 0 < q := lt_trans (div_pos hβ hαsq) hq
  have h2q : 0 < 2 * q := by positivity
  constructor
  · rintro ⟨hx_pos, hx_lt, hx_upper⟩
    have hdisc : 4 * q * β < (p + α * q) ^ 2 :=
      (rationalSelfConsistentRootMinus_lt_plus_iff hq_pos).mp hx_lt
    have hs_nonneg : 0 ≤ Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) := Real.sqrt_nonneg _
    have hupper_num :
        α * q - p + Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) < α * (2 * q) := by
      rwa [rationalSelfConsistentRootPlus_def, div_lt_iff₀ h2q] at hx_upper
    have hp_sum_pos : 0 < p + α * q := by linarith
    have hsq_rad : (2 * Real.sqrt (q * β)) ^ 2 < (p + α * q) ^ 2 := by
      calc
        (2 * Real.sqrt (q * β)) ^ 2 = 4 * Real.sqrt (q * β) ^ 2 := by ring
        _ = 4 * (q * β) := by rw [Real.sq_sqrt (by positivity)]
        _ < (p + α * q) ^ 2 := by linarith
    have hlow : 2 * Real.sqrt (q * β) < p + α * q := by
      nlinarith [Real.sqrt_nonneg (q * β)]
    have hprod_pos :
        0 < rationalSelfConsistentRootMinus α β p q * rationalSelfConsistentRootPlus α β p q :=
      mul_pos hx_pos (lt_trans hx_pos hx_lt)
    have hprod_eq :
        rationalSelfConsistentRootMinus α β p q * rationalSelfConsistentRootPlus α β p q =
          (β - α * p) / q := by
      rw [rationalSelfConsistentRootMinus_def, rationalSelfConsistentRootPlus_def]
      have hsq :
          Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) ^ 2 = (p + α * q) ^ 2 - 4 * q * β :=
        Real.sq_sqrt (by linarith)
      calc
        ((α * q - p - Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q)) *
            ((α * q - p + Real.sqrt ((p + α * q) ^ 2 - 4 * q * β)) / (2 * q))
            = ((α * q - p) ^ 2 - Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) ^ 2) / (4 * q ^ 2) := by
              ring
        _ = ((α * q - p) ^ 2 - ((p + α * q) ^ 2 - 4 * q * β)) / (4 * q ^ 2) := by rw [hsq]
        _ = (4 * q * (β - α * p)) / (4 * q ^ 2) := by ring
        _ = (β - α * p) / q := by field_simp [hq_pos.ne']
    rw [hprod_eq, lt_div_iff₀ hq_pos, zero_mul] at hprod_pos
    exact ⟨by linarith, (lt_div_iff₀ hα).mpr (by linarith)⟩
  · rintro ⟨hp_low, hp_high⟩
    have hp_sum_pos : 0 < p + α * q := by linarith [Real.sqrt_nonneg (q * β)]
    have hdisc : 4 * q * β < (p + α * q) ^ 2 := by
      have hsq_rad : Real.sqrt (q * β) ^ 2 = q * β := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (q * β)]
    have hlt_branch := (rationalSelfConsistentRootMinus_lt_plus_iff hq_pos).mpr hdisc
    have hupper := rootPlus_lt_alpha_of_pos hβ hq_pos hp_sum_pos
    have hαp_lt : α * p < β := by linarith [(lt_div_iff₀ hα).mp hp_high]
    have hβ_lt_qαsq : β < α ^ 2 * q := by linarith [(div_lt_iff₀ hαsq).mp hq]
    have hnum_pos : 0 < α * q - p := by nlinarith
    have hs_lt : Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) < α * q - p := by
      rw [Real.sqrt_lt' hnum_pos]; nlinarith
    exact ⟨div_pos (sub_pos.mpr hs_lt) h2q, hlt_branch, hupper⟩

/-- Inside the sharp coexistence window $-\alpha q + 2\sqrt{q\beta} < p < \beta / \alpha$ (for
$\alpha, \beta > 0$ and $q > \beta / \alpha^2$), both `Dynamics.rationalSelfConsistentRootMinus` and
`Dynamics.rationalSelfConsistentRootPlus` solve the rational self-consistency system, and any
solution equals one of them. -/
theorem rationalSelfConsistent_of_two_branch {α β p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : β / α ^ 2 < q)
    (hp₁ : -α * q + 2 * Real.sqrt (q * β) < p) (hp₂ : p < β / α) :
    (0 < rationalSelfConsistentRootMinus α β p q ∧
        0 < p + q * rationalSelfConsistentRootMinus α β p q ∧
        rationalSelfConsistentRootMinus α β p q =
          α - β / (p + q * rationalSelfConsistentRootMinus α β p q)) ∧
      (0 < rationalSelfConsistentRootPlus α β p q ∧
        0 < p + q * rationalSelfConsistentRootPlus α β p q ∧
        rationalSelfConsistentRootPlus α β p q =
          α - β / (p + q * rationalSelfConsistentRootPlus α β p q)) := by
  have hq_pos : 0 < q := lt_trans (div_pos hβ (sq_pos_of_ne_zero hα.ne')) hq
  obtain ⟨hx_pos, hx_lt, hx_upper⟩ :=
    (rationalSelfConsistent_two_branch_iff hα hβ hq).mpr ⟨hp₁, hp₂⟩
  have hdisc : 4 * q * β ≤ (p + α * q) ^ 2 :=
    ((rationalSelfConsistentRootMinus_lt_plus_iff hq_pos).mp hx_lt).le
  constructor
  · rw [rationalSelfConsistent_iff_quadratic hβ]
    exact ⟨hx_pos, lt_trans hx_lt hx_upper,
      quadratic_rationalSelfConsistentRootMinus hq_pos.ne' hdisc⟩
  · rw [rationalSelfConsistent_iff_quadratic hβ]
    exact ⟨lt_trans hx_pos hx_lt, hx_upper,
      quadratic_rationalSelfConsistentRootPlus hq_pos.ne' hdisc⟩

/-- **Supercritical single-branch existence and uniqueness**: for all $\alpha, \beta, q > 0$ and
$p > \beta / \alpha$, `Dynamics.rationalSelfConsistentRootPlus α β p q` solves the rational
self-consistency system. -/
theorem rationalSelfConsistent_rootPlus_of_div_lt {α β p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hp : β / α < p) :
    0 < rationalSelfConsistentRootPlus α β p q ∧
      0 < p + q * rationalSelfConsistentRootPlus α β p q ∧
      rationalSelfConsistentRootPlus α β p q =
        α - β / (p + q * rationalSelfConsistentRootPlus α β p q) := by
  have hαp : β < α * p := by linarith [(div_lt_iff₀ hα).mp hp]
  have hdisc_strict : (α * q - p) ^ 2 < (p + α * q) ^ 2 - 4 * q * β := by nlinarith
  have hdisc : 4 * q * β ≤ (p + α * q) ^ 2 := by nlinarith [sq_nonneg (α * q - p)]
  have hp_pos : 0 < p := lt_trans (div_pos hβ hα) hp
  have hupper : rationalSelfConsistentRootPlus α β p q < α :=
    rootPlus_lt_alpha_of_pos hβ hq (by positivity)
  have hsqrt_gt : |α * q - p| < Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; exact hdisc_strict
  have hpos : 0 < rationalSelfConsistentRootPlus α β p q := by
    rw [rationalSelfConsistentRootPlus_def]
    exact div_pos (by linarith [neg_abs_le (α * q - p)]) (by positivity)
  rw [rationalSelfConsistent_iff_quadratic hβ]
  exact ⟨hpos, hupper, quadratic_rationalSelfConsistentRootPlus hq.ne' hdisc⟩

/-- **Supercritical uniqueness**: for all $\alpha, \beta, q > 0$ and $p > \beta / \alpha$, every
solution of the rational self-consistency system equals
`Dynamics.rationalSelfConsistentRootPlus α β p q`. -/
theorem eq_rationalSelfConsistentRootPlus_of_div_lt {x α β p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hp : β / α < p)
    (hx : 0 < x ∧ 0 < p + q * x ∧ x = α - β / (p + q * x)) :
    x = rationalSelfConsistentRootPlus α β p q := by
  have hαp : β < α * p := by linarith [(div_lt_iff₀ hα).mp hp]
  have hdisc_strict : (α * q - p) ^ 2 < (p + α * q) ^ 2 - 4 * q * β := by nlinarith
  have hsqrt_gt : α * q - p < Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) := by
    have h1 : |α * q - p| < Real.sqrt ((p + α * q) ^ 2 - 4 * q * β) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; exact hdisc_strict
    linarith [le_abs_self (α * q - p)]
  have hminus_neg : rationalSelfConsistentRootMinus α β p q < 0 := by
    rw [rationalSelfConsistentRootMinus_def]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hsqrt_gt) (by positivity)
  rcases eq_rootMinus_or_rootPlus_of_quadratic hq.ne'
      ((rationalSelfConsistent_iff_quadratic hβ).mp hx).2.2 with hmin | hplus
  · exfalso; linarith [hx.1]
  · exact hplus

/-- **Supercritical unique existence**: for all $\alpha, \beta, q > 0$ and $p > \beta / \alpha$,
there exists a unique $x \in \mathbb{R}$ solving $x > 0$, $p + q x > 0$, and
$x = \alpha - \beta / (p + q x)$. -/
theorem existsUnique_rationalSelfConsistent_of_div_lt {α β p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hp : β / α < p) :
    ∃! x : ℝ, 0 < x ∧ 0 < p + q * x ∧ x = α - β / (p + q * x) :=
  ⟨rationalSelfConsistentRootPlus α β p q,
    rationalSelfConsistent_rootPlus_of_div_lt hα hβ hq hp,
    fun _ hx ↦ eq_rationalSelfConsistentRootPlus_of_div_lt hα hβ hq hp hx⟩

/-- **Non-coexistence below the critical slope**: when $\alpha, \beta > 0$ and
$0 < q \le \beta / \alpha^2$, no parameter $p \in \mathbb{R}$ admits two distinct solutions in
$(0, \alpha)$ to the rational self-consistency equation. -/
theorem not_exists_two_rationalSelfConsistent_of_le_div_sq {α β p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hqpos : 0 < q) (hq : q ≤ β / α ^ 2) :
    ¬ ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧
      (0 < x₁ ∧ 0 < p + q * x₁ ∧ x₁ = α - β / (p + q * x₁)) ∧
      (0 < x₂ ∧ 0 < p + q * x₂ ∧ x₂ = α - β / (p + q * x₂)) := by
  rintro ⟨x₁, x₂, hne, hx₁, hx₂⟩
  obtain ⟨_, hx₁_lt, hfac₁⟩ := (rationalSelfConsistent_iff_factored hβ).mp hx₁
  obtain ⟨_, hx₂_lt, hfac₂⟩ := (rationalSelfConsistent_iff_factored hβ).mp hx₂
  set u₁ := α - x₁
  set u₂ := α - x₂
  have hu₁_eq : (p + α * q - q * u₁) * u₁ = β := by convert hfac₁ using 1; dsimp [u₁]; ring
  have hu₂_eq : (p + α * q - q * u₂) * u₂ = β := by convert hfac₂ using 1; dsimp [u₂]; ring
  have hdiff : (u₁ - u₂) * (p + α * q - q * (u₁ + u₂)) = 0 := by
    linear_combination hu₁_eq - hu₂_eq
  have hsum : p + α * q = q * (u₁ + u₂) := by
    have := (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr fun h ↦ hne (by dsimp [u₁, u₂] at h; linarith))
    linarith
  have hprod : q * u₁ * u₂ = β := by linear_combination hu₁_eq - u₁ * hsum
  have hu_prod_lt : u₁ * u₂ < α ^ 2 := by
    calc
      u₁ * u₂ < α * α := mul_lt_mul (by dsimp [u₁]; linarith) (by dsimp [u₂]; linarith)
        (sub_pos.mpr hx₂_lt) hα.le
      _ = α ^ 2 := by ring
  have hβ_lt : β < q * α ^ 2 := by
    calc
      β = q * (u₁ * u₂) := by linarith
      _ < q * α ^ 2 := mul_lt_mul_of_pos_left hu_prod_lt hqpos
  have hq_gt : β / α ^ 2 < q := (div_lt_iff₀ (sq_pos_of_ne_zero hα.ne')).mpr (by linarith)
  linarith

/-- Below the saddle-node threshold $p < -\alpha q + 2\sqrt{q\beta}$ (for $\beta, q > 0$), the
rational self-consistency equation admits no positive solution. -/
theorem not_rationalSelfConsistent_of_lt_saddleNode {x α β p q : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (hp : p < -α * q + 2 * Real.sqrt (q * β)) :
    ¬ (0 < x ∧ 0 < p + q * x ∧ x = α - β / (p + q * x)) := by
  intro hx
  obtain ⟨_, hx_lt, hfac⟩ := (rationalSelfConsistent_iff_factored hβ).mp hx
  have hquad := (factored_eq_iff_quadratic x α β p q).mp hfac
  have hsq : (2 * q * x + (p - α * q)) ^ 2 = (p + α * q) ^ 2 - 4 * q * β := by
    linear_combination 4 * q * hquad
  have hdisc : 4 * q * β ≤ (p + α * q) ^ 2 := by linarith [sq_nonneg (2 * q * x + (p - α * q))]
  have hp_sum_pos : 0 < p + α * q := by
    have h1 : 0 < p + q * x := hx.2.1
    have h2 : 0 < q * (α - x) := mul_pos hq (sub_pos.mpr hx_lt)
    linarith
  have hle : 2 * Real.sqrt (q * β) ≤ p + α * q := by
    rw [← Real.sqrt_sq hp_sum_pos.le]
    have hsqrt_le := Real.sqrt_le_sqrt hdisc
    have h4 : Real.sqrt (4 * q * β) = 2 * Real.sqrt (q * β) := by
      calc
        Real.sqrt (4 * q * β) = Real.sqrt (2 ^ 2 * (q * β)) := by ring_nf
        _ = Real.sqrt (2 ^ 2) * Real.sqrt (q * β) := Real.sqrt_mul (by norm_num) (q * β)
        _ = 2 * Real.sqrt (q * β) := by rw [Real.sqrt_sq (by norm_num)]
    linarith
  linarith

/-! ### Concrete witnesses -/

/-- Witness of a locked Ott--Antonsen root on the unit circle and an unlocked root strictly inside
the open unit disk. -/
theorem exists_ottAntonsenRoot_norm_witnesses :
    (∃ z : ℝ, ‖ottAntonsenRoot z‖ = 1) ∧ (∃ z : ℝ, ‖ottAntonsenRoot z‖ < 1) :=
  ⟨⟨0, by simp⟩, ⟨2, norm_ottAntonsenRoot_lt_one_of_one_lt_abs (by norm_num)⟩⟩

/-- Concrete Lorentzian order-parameter witness at half-width $\gamma = 3/4$, where
$\sqrt{1 + (3/4)^2} - 3/4 = 1/2$. -/
theorem lorentzianOrderMap_three_fourths : lorentzianOrderMap (3 / 4 : ℝ) = 1 / 2 := by
  rw [lorentzianOrderMap_def]
  have hsq : (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete coexistence witness for the rational self-consistency equation at
$(\alpha, \beta, p, q) = (1, 1, 1/2, 4)$, where two distinct positive branches coexist in $(0, 1)$,
together with a non-coexistence witness at $(\alpha, \beta, p, q) = (1, 1, 2, 1)$. -/
theorem exists_rationalSelfConsistent_coexistence_and_unique_witnesses :
    (∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧
      (0 < x₁ ∧ 0 < (1 / 2 : ℝ) + 4 * x₁ ∧ x₁ = 1 - 1 / ((1 / 2 : ℝ) + 4 * x₁)) ∧
      (0 < x₂ ∧ 0 < (1 / 2 : ℝ) + 4 * x₂ ∧ x₂ = 1 - 1 / ((1 / 2 : ℝ) + 4 * x₂))) ∧
      (∃! x : ℝ, 0 < x ∧ 0 < (2 : ℝ) + 1 * x ∧ x = 1 - 1 / ((2 : ℝ) + 1 * x)) := by
  refine ⟨?_, existsUnique_rationalSelfConsistent_of_div_lt one_pos one_pos one_pos (by norm_num)⟩
  have hp₁ : -(1 : ℝ) * 4 + 2 * Real.sqrt (4 * 1) < (1 / 2 : ℝ) := by
    rw [show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hp₂ : (1 / 2 : ℝ) < (1 : ℝ) / 1 := by norm_num
  have hq : (1 : ℝ) / 1 ^ 2 < 4 := by norm_num
  obtain ⟨hm, hp⟩ := rationalSelfConsistent_of_two_branch one_pos one_pos hq hp₁ hp₂
  obtain ⟨_, hlt, _⟩ := (rationalSelfConsistent_two_branch_iff one_pos one_pos hq).mpr ⟨hp₁, hp₂⟩
  exact ⟨rationalSelfConsistentRootMinus 1 1 (1 / 2) 4,
    rationalSelfConsistentRootPlus 1 1 (1 / 2) 4, hlt.ne, hm, hp⟩

end SelfConsistency

end Dynamics
