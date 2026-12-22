module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Axisymmetric Magnetostatic Ring Kernels and Logarithmic Reduction

Real-analytic theory of the three-dimensional Euclidean chord distance and Biot--Savart /
vector-potential integrands for a circular current turn of rectangular meridian cross section
$[R_1, R_2] \times [Z_1, Z_2]$, together with periodic azimuthal integration by parts and exact
double fundamental-theorem-of-calculus reduction to one-dimensional logarithmic azimuthal kernels.

## Main declarations

* `PaperLib.Magnetostatics.chordDist`, `PaperLib.Magnetostatics.radialLogArg`,
  `PaperLib.Magnetostatics.axialLogArg`: Euclidean chord distance between source and observation
  points in cylindrical coordinates and the radial and axial logarithmic arguments, with positivity
  bounds (`chordDist_pos`, `radialLogArg_pos`, `axialLogArg_pos`) and boundary sharpness
  (`radialLogArg_zero_of_le`, `axialLogArg_zero_of_eq_of_nonpos`).
* `PaperLib.Magnetostatics.radialIntegrand`, `PaperLib.Magnetostatics.axialPotentialIntegrand`,
  `PaperLib.Magnetostatics.axialBiotSavartIntegrand`: radial and axial flux-density integrands and
  exact periodic azimuthal equivalence (`hasDerivAt_sin_div_chordDist`,
  `integral_axialPotentialIntegrand_eq_mul_biotSavart`,
  `one_div_mul_integral_axialPotentialIntegrand_eq`).
* `PaperLib.Magnetostatics.radialLogIntegrand`, `PaperLib.Magnetostatics.axialLogIntegrand`,
  `PaperLib.Magnetostatics.radialLogKernel`, `PaperLib.Magnetostatics.axialLogKernel`,
  `PaperLib.Magnetostatics.cornerAlternatingSum`: semi-analytical logarithmic kernels, corner
  alternating sums, antiderivative identities, and triple-integral reductions
  (`triple_integral_radialIntegrand_eq`, `triple_integral_axialBiotSavartIntegrand_eq`,
  `triple_integral_axialPotentialIntegrand_eq`).
* `PaperLib.Magnetostatics.contDiff_radialLogIntegrand`,
  `PaperLib.Magnetostatics.contDiff_axialLogIntegrand`,
  `PaperLib.Magnetostatics.continuousOn_radialLogKernel`,
  `PaperLib.Magnetostatics.continuousOn_axialLogKernel`,
  `PaperLib.Magnetostatics.radialLogKernel_neg_zeta`,
  `PaperLib.Magnetostatics.cornerAlternatingSum_radialLogKernel_reflect`,
  `PaperLib.Magnetostatics.cornerAlternatingSum_axialLogKernel_reflect`,
  `PaperLib.Magnetostatics.radialLogKernel_zero_obs`,
  `PaperLib.Magnetostatics.axialLogKernel_zero_obs`,
  `PaperLib.Magnetostatics.cornerAlternatingSum_axialLogKernel_zero_pos`: smoothness, joint
  continuity, axial reflection symmetries, on-axis closed forms, and strict on-axis positivity.

## References

* Pavel Karban, David Pánek, Tamás Orosz, Ivo Doležel, *Semi-Analytical Solution for a
  Multi-Objective TEAM Benchmark Problem*, arXiv:2008.06954 (2020) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set
open scoped Interval

namespace PaperLib.Magnetostatics

/-! ### 1. Chord Distance, Logarithmic Arguments, and Positivity Bounds -/

/-- Three-dimensional Euclidean distance $\sqrt{r^2 + R^2 - 2 r R \cos\varphi + \zeta^2}$ between a
source point at cylindrical radius $r$ and an observation point at cylindrical radius $R$ separated
by azimuthal angle $\varphi$ and axial offset $\zeta$. -/
@[expose] noncomputable def chordDist (r R φ ζ : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2)

theorem chordDist_def (r R φ ζ : ℝ) :
    chordDist r R φ ζ = Real.sqrt (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2) :=
  rfl

/-- Sum-of-squares decomposition of the squared chord distance in Cartesian coordinates. -/
theorem chordDist_sq_eq_sum_sq (r R φ ζ : ℝ) :
    r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 =
      (r - R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2 + ζ ^ 2 := by
  have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linear_combination -R ^ 2 * hsc

private lemma chordDist_radicand_nonneg (r R φ ζ : ℝ) :
    0 ≤ r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 := by
  rw [chordDist_sq_eq_sum_sq]
  positivity

/-- The chord distance is always nonnegative. -/
theorem chordDist_nonneg (r R φ ζ : ℝ) : 0 ≤ chordDist r R φ ζ :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem chordDist_neg_zeta (r R φ ζ : ℝ) :
    chordDist r R φ (-ζ) = chordDist r R φ ζ := by
  simp only [chordDist, neg_sq]

theorem chordDist_sub_comm (r R φ z Z : ℝ) :
    chordDist r R φ (z - Z) = chordDist r R φ (Z - z) := by
  rw [← neg_sub Z z, chordDist_neg_zeta]

@[simp, grind =]
theorem chordDist_add_two_pi (r R φ ζ : ℝ) :
    chordDist r R (φ + 2 * Real.pi) ζ = chordDist r R φ ζ := by
  simp only [chordDist, Real.cos_add_two_pi]

@[simp, grind =]
theorem chordDist_zero_obs (r φ ζ : ℝ) :
    chordDist r 0 φ ζ = Real.sqrt (r ^ 2 + ζ ^ 2) := by
  simp [chordDist]

/-- Exact square of the chord distance, eliminating the outer square root via nonnegativity of the
Cartesian sum of squares. -/
@[simp, grind =]
theorem chordDist_sq (r R φ ζ : ℝ) :
    chordDist r R φ ζ ^ 2 = r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 :=
  Real.sq_sqrt (chordDist_radicand_nonneg r R φ ζ)

/-- Meridian lower bound $(r - R)^2 + \zeta^2 \le d(r, R, \varphi, \zeta)^2$ for nonnegative radii
$r, R \ge 0$. -/
theorem chordDist_sq_ge_sub_sq {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (φ ζ : ℝ) :
    (r - R) ^ 2 + ζ ^ 2 ≤ chordDist r R φ ζ ^ 2 := by
  rw [chordDist_sq]
  have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hmul : 0 ≤ 2 * r * R * (1 - Real.cos φ) := by
    have : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr hcos
    positivity
  linarith

private lemma chordDist_radicand_ge_abs_sub_sq (r R φ ζ : ℝ) :
    (|r| - |R|) ^ 2 + ζ ^ 2 ≤ r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 := by
  have hcos : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have prod_le : r * R * Real.cos φ ≤ |r| * |R| := by
    calc
      r * R * Real.cos φ ≤ |r * R * Real.cos φ| := le_abs_self _
      _ = |r| * |R| * |Real.cos φ| := by rw [abs_mul, abs_mul]
      _ ≤ |r| * |R| * 1 := by gcongr
      _ = |r| * |R| := mul_one _
  have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
  have hR2 : |R| ^ 2 = R ^ 2 := sq_abs R
  nlinarith

private lemma chordDist_radicand_pos_of_abs_lt {r R : ℝ} (h : |R| < r) (φ ζ : ℝ) :
    0 < r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 := by
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg R) h
  have hdiff : 0 < |r| - |R| := by
    rw [abs_of_pos hr_pos]
    linarith
  have hsq : 0 < (|r| - |R|) ^ 2 + ζ ^ 2 := by positivity
  exact lt_of_lt_of_le hsq (chordDist_radicand_ge_abs_sub_sq r R φ ζ)

private lemma chordDist_pos_of_abs_lt {r R : ℝ} (h : |R| < r) (φ ζ : ℝ) :
    0 < chordDist r R φ ζ :=
  Real.sqrt_pos.mpr (chordDist_radicand_pos_of_abs_lt h φ ζ)

private lemma chordDist_radicand_pos {r R φ ζ : ℝ}
    (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ ζ ≠ 0) :
    0 < r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 := by
  rcases h with ⟨hr, hR, hne⟩ | hζ
  · have : r - R ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (r - R) ^ 2 + ζ ^ 2 := by positivity
    have hle := chordDist_sq_ge_sub_sq hr hR φ ζ
    rw [chordDist_sq] at hle
    exact lt_of_lt_of_le hpos hle
  · rw [chordDist_sq_eq_sum_sq]
    have : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
    positivity

/-- Strict positivity of the chord distance whenever the nonnegative radii are distinct or the axial
offset is nonzero. -/
theorem chordDist_pos {r R φ ζ : ℝ} (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ ζ ≠ 0) :
    0 < chordDist r R φ ζ :=
  Real.sqrt_pos.mpr (chordDist_radicand_pos h)

/-- Identification of $\sqrt{(r^2 + R^2 - 2 r R \cos\varphi + \zeta^2)^3}$ with the cube of
`chordDist`. -/
theorem sqrt_cube_eq_chordDist_pow_three (r R φ ζ : ℝ) :
    Real.sqrt ((r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2) ^ 3) =
      chordDist r R φ ζ ^ 3 := by
  set u := r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2
  have hu : 0 ≤ u := chordDist_radicand_nonneg r R φ ζ
  rw [pow_three, Real.sqrt_mul hu, Real.sqrt_mul hu, chordDist_def, pow_three]

/-- Radial logarithmic kernel argument $r - R \cos\varphi + d(r, R, \varphi, \zeta)$. -/
noncomputable def radialLogArg (r R ζ φ : ℝ) : ℝ :=
  r - R * Real.cos φ + chordDist r R φ ζ

theorem radialLogArg_def (r R ζ φ : ℝ) :
    radialLogArg r R ζ φ = r - R * Real.cos φ + chordDist r R φ ζ := by
  rfl

@[simp, grind =]
theorem radialLogArg_neg_zeta (r R ζ φ : ℝ) :
    radialLogArg r R (-ζ) φ = radialLogArg r R ζ φ := by
  simp only [radialLogArg, chordDist_neg_zeta]

@[simp, grind =]
theorem radialLogArg_zero_obs (r ζ φ : ℝ) :
    radialLogArg r 0 ζ φ = r + Real.sqrt (r ^ 2 + ζ ^ 2) := by
  simp [radialLogArg]

/-- Axial logarithmic kernel argument $\zeta + d(r, R, \varphi, \zeta)$. -/
noncomputable def axialLogArg (r R ζ φ : ℝ) : ℝ :=
  ζ + chordDist r R φ ζ

theorem axialLogArg_def (r R ζ φ : ℝ) :
    axialLogArg r R ζ φ = ζ + chordDist r R φ ζ := by
  rfl

@[simp, grind =]
theorem axialLogArg_zero_obs (r ζ φ : ℝ) :
    axialLogArg r 0 ζ φ = ζ + Real.sqrt (r ^ 2 + ζ ^ 2) := by
  simp [axialLogArg]

private lemma radialLogArg_pos_of_abs_lt {r R : ℝ} (h : |R| < r) (ζ φ : ℝ) :
    0 < radialLogArg r R ζ φ := by
  have hcos : R * Real.cos φ ≤ |R| := by
    calc
      R * Real.cos φ ≤ |R * Real.cos φ| := le_abs_self _
      _ = |R| * |Real.cos φ| := abs_mul R (Real.cos φ)
      _ ≤ |R| * 1 := by gcongr; exact Real.abs_cos_le_one φ
      _ = |R| := mul_one _
  have hd : 0 ≤ chordDist r R φ ζ := chordDist_nonneg r R φ ζ
  rw [radialLogArg_def]
  linarith

private lemma axialLogArg_pos_of_abs_lt {r R : ℝ} (h : |R| < r) (ζ φ : ℝ) :
    0 < axialLogArg r R ζ φ := by
  rw [axialLogArg_def]
  rcases lt_or_ge 0 ζ with hζ | hζ
  · linarith [chordDist_nonneg r R φ ζ]
  · have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg R) h
    have hdiff : 0 < |r| - |R| := by
      rw [abs_of_pos hr_pos]
      linarith
    have hlt : (-ζ) ^ 2 < chordDist r R φ ζ ^ 2 := by
      rw [chordDist_sq, neg_sq]
      have h1 : 0 < (|r| - |R|) ^ 2 := sq_pos_of_pos hdiff
      linarith [chordDist_radicand_ge_abs_sub_sq r R φ ζ]
    have hsqrt : -ζ < chordDist r R φ ζ := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg (-ζ)) hlt
      rwa [Real.sqrt_sq (neg_nonneg.mpr hζ), Real.sqrt_sq (chordDist_nonneg r R φ ζ)] at h1
    linarith

/-- Strict positivity of the radial logarithmic argument when either $0 \le R < r$ or
$\zeta \ne 0$. -/
theorem radialLogArg_pos {r R ζ φ : ℝ} (h : (0 ≤ R ∧ R < r) ∨ ζ ≠ 0) :
    0 < radialLogArg r R ζ φ := by
  rcases h with ⟨hR, hr⟩ | hζ
  · exact radialLogArg_pos_of_abs_lt (by rwa [abs_of_nonneg hR]) ζ φ
  · rw [radialLogArg_def]
    set a := r - R * Real.cos φ
    rcases lt_or_ge 0 a with ha | ha
    · linarith [chordDist_nonneg r R φ ζ]
    · have hlt : (-a) ^ 2 < chordDist r R φ ζ ^ 2 := by
        rw [chordDist_sq, chordDist_sq_eq_sum_sq, neg_sq]
        have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
        have hsin2 : 0 ≤ (R * Real.sin φ) ^ 2 := sq_nonneg _
        linarith
      have hsqrt : -a < chordDist r R φ ζ := by
        have h1 := Real.sqrt_lt_sqrt (sq_nonneg (-a)) hlt
        rwa [Real.sqrt_sq (neg_nonneg.mpr ha), Real.sqrt_sq (chordDist_nonneg r R φ ζ)] at h1
      linarith

/-- Strict positivity of the axial logarithmic argument when either $r, R \ge 0$ with $r \ne R$,
or $\zeta > 0$. -/
theorem axialLogArg_pos {r R ζ φ : ℝ} (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ 0 < ζ) :
    0 < axialLogArg r R ζ φ := by
  rw [axialLogArg_def]
  rcases h with ⟨hr, hR, hne⟩ | hζ
  · rcases lt_or_ge 0 ζ with hζ | hζ
    · linarith [chordDist_nonneg r R φ ζ]
    · have hsub : r - R ≠ 0 := sub_ne_zero.mpr hne
      have hlt : (-ζ) ^ 2 < chordDist r R φ ζ ^ 2 := by
        have h1 : 0 < (r - R) ^ 2 := sq_pos_of_ne_zero hsub
        have h2 := chordDist_sq_ge_sub_sq hr hR φ ζ
        rw [neg_sq]
        linarith
      have hsqrt : -ζ < chordDist r R φ ζ := by
        have h1 := Real.sqrt_lt_sqrt (sq_nonneg (-ζ)) hlt
        rwa [Real.sqrt_sq (neg_nonneg.mpr hζ), Real.sqrt_sq (chordDist_nonneg r R φ ζ)] at h1
      linarith
  · linarith [chordDist_nonneg r R φ ζ]

/-- Boundary sharpness for `radialLogArg_pos`: when $r \le R$, $\zeta = 0$, and $\varphi = 0$, the
radial logarithmic argument vanishes. -/
theorem radialLogArg_zero_of_le {r R : ℝ} (h : r ≤ R) :
    radialLogArg r R 0 0 = 0 := by
  rw [radialLogArg_def, chordDist_def, Real.cos_zero]
  have hrad : r ^ 2 + R ^ 2 - 2 * r * R * 1 + 0 ^ 2 = (R - r) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (sub_nonneg.mpr h)]
  ring

/-- Boundary sharpness for `axialLogArg_pos`: when $r = R$, $\zeta \le 0$, and $\varphi = 0$, the
axial logarithmic argument vanishes. -/
theorem axialLogArg_zero_of_eq_of_nonpos {R ζ : ℝ} (hζ : ζ ≤ 0) :
    axialLogArg R R ζ 0 = 0 := by
  rw [axialLogArg_def, chordDist_def, Real.cos_zero]
  have hrad : R ^ 2 + R ^ 2 - 2 * R * R * 1 + ζ ^ 2 = (-ζ) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (neg_nonneg.mpr hζ)]
  ring

/-! ### 2. Integrand Definitions and Periodic Azimuthal Integration by Parts -/

/-- Radial magnetic flux density integrand
$(Z - z) \cos\varphi / \sqrt{(r^2 + R^2 - 2 r R \cos\varphi + (Z - z)^2)^3}$. -/
noncomputable def radialIntegrand (r R φ z Z : ℝ) : ℝ :=
  (Z - z) * Real.cos φ /
    Real.sqrt ((r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2) ^ 3)

theorem radialIntegrand_def (r R φ z Z : ℝ) :
    radialIntegrand r R φ z Z =
      (Z - z) * Real.cos φ /
        Real.sqrt ((r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2) ^ 3) := by
  rfl

/-- Rewriting `radialIntegrand` with denominator `chordDist r R φ (Z - z) ^ 3`. -/
theorem radialIntegrand_eq_div_chordDist_cube (r R φ z Z : ℝ) :
    radialIntegrand r R φ z Z = (Z - z) * Real.cos φ / chordDist r R φ (Z - z) ^ 3 := by
  rw [radialIntegrand_def, sqrt_cube_eq_chordDist_pow_three]

/-- Axial magnetic flux density integrand arising from $\frac{1}{R}\partial_R(R A_\varphi)$:
$\bigl(r(r - R\cos\varphi) + (Z - z)^2\bigr)\cos\varphi /
\sqrt{(r^2 + R^2 - 2 r R \cos\varphi + (Z - z)^2)^3}$. -/
noncomputable def axialPotentialIntegrand (r R φ z Z : ℝ) : ℝ :=
  (r * (r - R * Real.cos φ) + (Z - z) ^ 2) * Real.cos φ /
    Real.sqrt ((r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2) ^ 3)

theorem axialPotentialIntegrand_def (r R φ z Z : ℝ) :
    axialPotentialIntegrand r R φ z Z =
      (r * (r - R * Real.cos φ) + (Z - z) ^ 2) * Real.cos φ /
        Real.sqrt ((r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + (Z - z) ^ 2) ^ 3) := by
  rfl

/-- Rewriting `axialPotentialIntegrand` with denominator `chordDist r R φ (Z - z) ^ 3`. -/
theorem axialPotentialIntegrand_eq_div_chordDist_cube (r R φ z Z : ℝ) :
    axialPotentialIntegrand r R φ z Z =
      (r * (r - R * Real.cos φ) + (Z - z) ^ 2) * Real.cos φ / chordDist r R φ (Z - z) ^ 3 := by
  rw [axialPotentialIntegrand_def, sqrt_cube_eq_chordDist_pow_three]

/-- Direct Biot--Savart axial integrand $(r - R \cos\varphi) / d(r, R, \varphi, Z - z)^3$. -/
noncomputable def axialBiotSavartIntegrand (r R φ z Z : ℝ) : ℝ :=
  (r - R * Real.cos φ) / chordDist r R φ (Z - z) ^ 3

theorem axialBiotSavartIntegrand_def (r R φ z Z : ℝ) :
    axialBiotSavartIntegrand r R φ z Z =
      (r - R * Real.cos φ) / chordDist r R φ (Z - z) ^ 3 := by
  rfl

private lemma continuous_chordDist_uncurry :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ chordDist p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold chordDist
  fun_prop

private lemma continuous_chordDist_comp {X : Type*} [TopologicalSpace X]
    {fr fR fφ fζ : X → ℝ} (hr : Continuous fr) (hR : Continuous fR)
    (hφ : Continuous fφ) (hζ : Continuous fζ) :
    Continuous (fun x ↦ chordDist (fr x) (fR x) (fφ x) (fζ x)) :=
  continuous_chordDist_uncurry.comp (hr.prodMk (hR.prodMk (hφ.prodMk hζ)))

private lemma hasDerivAt_chordDist_phi {r R ζ : ℝ} (φ : ℝ)
    (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ ζ ≠ 0) :
    HasDerivAt (fun ψ ↦ chordDist r R ψ ζ)
      (r * R * Real.sin φ / chordDist r R φ ζ) φ := by
  have hrad_ne : r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 ≠ 0 :=
    (chordDist_radicand_pos h).ne'
  have hc : HasDerivAt (fun ψ ↦ 2 * r * R * Real.cos ψ) (2 * r * R * -Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_mul (2 * r * R)
  have hu : HasDerivAt (fun ψ ↦ r ^ 2 + R ^ 2 - 2 * r * R * Real.cos ψ + ζ ^ 2)
      (2 * r * R * Real.sin φ) φ :=
    (((hasDerivAt_const φ (r ^ 2 + R ^ 2)).sub hc).add (hasDerivAt_const φ (ζ ^ 2))).congr_deriv
      (by ring)
  exact (hu.sqrt hrad_ne).congr_deriv (by rw [chordDist_def]; ring)

/-- Pointwise azimuthal derivative identity relating `axialPotentialIntegrand` and
`R * axialBiotSavartIntegrand` by the exact $\varphi$-derivative of $\sin\varphi / d$. -/
theorem hasDerivAt_sin_div_chordDist {r R z Z : ℝ}
    (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ Z ≠ z) (φ : ℝ) :
    HasDerivAt (fun ψ ↦ Real.sin ψ / chordDist r R ψ (Z - z))
      (axialPotentialIntegrand r R φ z Z - R * axialBiotSavartIntegrand r R φ z Z) φ := by
  have hζ : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ Z - z ≠ 0 := h.imp_right sub_ne_zero.mpr
  have hd_ne : chordDist r R φ (Z - z) ≠ 0 := (chordDist_pos hζ).ne'
  refine ((Real.hasDerivAt_sin φ).div (hasDerivAt_chordDist_phi φ hζ) hd_ne).congr_deriv ?_
  symm
  calc
    axialPotentialIntegrand r R φ z Z - R * axialBiotSavartIntegrand r R φ z Z
      = ((r * (r - R * Real.cos φ) + (Z - z) ^ 2) * Real.cos φ -
          R * (r - R * Real.cos φ)) / chordDist r R φ (Z - z) ^ 3 := by
        rw [axialPotentialIntegrand_eq_div_chordDist_cube, axialBiotSavartIntegrand_def]
        ring
    _ = (Real.cos φ * chordDist r R φ (Z - z) ^ 2 - r * R * Real.sin φ ^ 2) /
          chordDist r R φ (Z - z) ^ 3 := by
        congr 1
        rw [chordDist_sq]
        linear_combination r * R * Real.cos_sq_add_sin_sq φ
    _ = (Real.cos φ * chordDist r R φ (Z - z) -
          Real.sin φ * (r * R * Real.sin φ / chordDist r R φ (Z - z))) /
          chordDist r R φ (Z - z) ^ 2 := by
        field_simp [hd_ne]

private lemma continuous_chordDist_phi (r R ζ : ℝ) :
    Continuous (fun φ ↦ chordDist r R φ ζ) :=
  continuous_chordDist_comp continuous_const continuous_const continuous_id continuous_const

/-- Periodic azimuthal equivalence of the vector-potential and Biot--Savart axial integrands over
$[0, 2\pi]$. -/
theorem integral_axialPotentialIntegrand_eq_mul_biotSavart {r R z Z : ℝ}
    (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ Z ≠ z) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), axialPotentialIntegrand r R φ z Z) =
      R * ∫ φ in (0 : ℝ)..(2 * Real.pi), axialBiotSavartIntegrand r R φ z Z := by
  have hζ : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ Z - z ≠ 0 := h.imp_right sub_ne_zero.mpr
  have hd_ne : ∀ φ, chordDist r R φ (Z - z) ^ 3 ≠ 0 := fun φ ↦
    pow_ne_zero 3 (chordDist_pos hζ).ne'
  have hcont_pot : Continuous (fun φ ↦ axialPotentialIntegrand r R φ z Z) := by
    simp_rw [axialPotentialIntegrand_eq_div_chordDist_cube]
    refine Continuous.div ?_ ?_ hd_ne
    · fun_prop
    · exact (continuous_chordDist_phi r R (Z - z)).pow 3
  have hcont_bs : Continuous (fun φ ↦ axialBiotSavartIntegrand r R φ z Z) := by
    simp_rw [axialBiotSavartIntegrand_def]
    refine Continuous.div ?_ ?_ hd_ne
    · fun_prop
    · exact (continuous_chordDist_phi r R (Z - z)).pow 3
  have hint_pot : IntervalIntegrable (fun φ ↦ axialPotentialIntegrand r R φ z Z)
      volume 0 (2 * Real.pi) :=
    hcont_pot.intervalIntegrable 0 (2 * Real.pi)
  have hint_bs : IntervalIntegrable (fun φ ↦ axialBiotSavartIntegrand r R φ z Z)
      volume 0 (2 * Real.pi) :=
    hcont_bs.intervalIntegrable 0 (2 * Real.pi)
  have hint_sub : IntervalIntegrable
      (fun φ ↦ axialPotentialIntegrand r R φ z Z - R * axialBiotSavartIntegrand r R φ z Z)
      volume 0 (2 * Real.pi) :=
    hint_pot.sub (hint_bs.const_mul R)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hasDerivAt_sin_div_chordDist h φ) hint_sub
  rw [Real.sin_two_pi, Real.sin_zero, zero_div, zero_div, sub_zero] at hftc
  rw [intervalIntegral.integral_sub hint_pot (hint_bs.const_mul R),
    intervalIntegral.integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

/-- Off-axis ($R \ne 0$) division form of periodic azimuthal equivalence for the axial integrand. -/
theorem one_div_mul_integral_axialPotentialIntegrand_eq {r R z Z : ℝ} (hR : R ≠ 0)
    (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ Z ≠ z) :
    (1 / R) * (∫ φ in (0 : ℝ)..(2 * Real.pi), axialPotentialIntegrand r R φ z Z) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), axialBiotSavartIntegrand r R φ z Z := by
  rw [integral_axialPotentialIntegrand_eq_mul_biotSavart h, ← mul_assoc,
    one_div_mul_cancel hR, one_mul]

/-! ### 3. Logarithmic Semi-Analytical Kernels and Double-FTC Reduction -/

/-- Radial logarithmic kernel integrand $\ln\bigl(r - R\cos\varphi + d(r, R, \varphi, \zeta)\bigr)
\cos\varphi$. -/
noncomputable def radialLogIntegrand (r R ζ φ : ℝ) : ℝ :=
  Real.log (radialLogArg r R ζ φ) * Real.cos φ

theorem radialLogIntegrand_def (r R ζ φ : ℝ) :
    radialLogIntegrand r R ζ φ = Real.log (radialLogArg r R ζ φ) * Real.cos φ := by
  rfl

@[simp, grind =]
theorem radialLogIntegrand_neg_zeta (r R ζ φ : ℝ) :
    radialLogIntegrand r R (-ζ) φ = radialLogIntegrand r R ζ φ := by
  simp only [radialLogIntegrand, radialLogArg_neg_zeta]

/-- Axial logarithmic kernel integrand $-\ln\bigl(\zeta + d(r, R, \varphi, \zeta)\bigr)$. -/
noncomputable def axialLogIntegrand (r R ζ φ : ℝ) : ℝ :=
  -Real.log (axialLogArg r R ζ φ)

theorem axialLogIntegrand_def (r R ζ φ : ℝ) :
    axialLogIntegrand r R ζ φ = -Real.log (axialLogArg r R ζ φ) := by
  rfl

/-- Semi-analytical radial logarithmic kernel
$g(r, R, \zeta) = \int_0^{2\pi} \ln(r - R\cos\varphi + d)\cos\varphi\,\mathrm{d}\varphi$. -/
noncomputable def radialLogKernel (r R ζ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), radialLogIntegrand r R ζ φ

theorem radialLogKernel_def (r R ζ : ℝ) :
    radialLogKernel r R ζ = ∫ φ in (0 : ℝ)..(2 * Real.pi), radialLogIntegrand r R ζ φ := by
  rfl

/-- Semi-analytical axial logarithmic kernel
$h(r, R, \zeta) = -\int_0^{2\pi} \ln(\zeta + d)\,\mathrm{d}\varphi$. -/
noncomputable def axialLogKernel (r R ζ : ℝ) : ℝ :=
  -∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (axialLogArg r R ζ φ)

theorem axialLogKernel_def (r R ζ : ℝ) :
    axialLogKernel r R ζ = -∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (axialLogArg r R ζ φ) := by
  rfl

/-- Representation of `axialLogKernel` as the $[0, 2\pi]$ integral of `axialLogIntegrand`. -/
theorem axialLogKernel_eq_integral_axialLogIntegrand (r R ζ : ℝ) :
    axialLogKernel r R ζ = ∫ φ in (0 : ℝ)..(2 * Real.pi), axialLogIntegrand r R ζ φ := by
  simp only [axialLogKernel, axialLogIntegrand, intervalIntegral.integral_neg]

/-- Four-corner alternating sum $K(R_2, Z_2 - Z) - K(R_2, Z_1 - Z) - K(R_1, Z_2 - Z) +
K(R_1, Z_1 - Z)$ arising from double fundamental-theorem-of-calculus evaluation over
$[R_1, R_2] \times [Z_1, Z_2]$. -/
@[expose] def cornerAlternatingSum (K : ℝ → ℝ → ℝ) (R₁ R₂ Z₁ Z₂ Z : ℝ) : ℝ :=
  K R₂ (Z₂ - Z) - K R₂ (Z₁ - Z) - K R₁ (Z₂ - Z) + K R₁ (Z₁ - Z)

theorem cornerAlternatingSum_def (K : ℝ → ℝ → ℝ) (R₁ R₂ Z₁ Z₂ Z : ℝ) :
    cornerAlternatingSum K R₁ R₂ Z₁ Z₂ Z =
      K R₂ (Z₂ - Z) - K R₂ (Z₁ - Z) - K R₁ (Z₂ - Z) + K R₁ (Z₁ - Z) :=
  rfl

@[grind =]
theorem cornerAlternatingSum_apply (K : ℝ → ℝ → ℝ) (R₁ R₂ Z₁ Z₂ Z : ℝ) :
    cornerAlternatingSum K R₁ R₂ Z₁ Z₂ Z =
      K R₂ (Z₂ - Z) - K R₂ (Z₁ - Z) - K R₁ (Z₂ - Z) + K R₁ (Z₁ - Z) :=
  rfl

private lemma hasDerivAt_chordDist_r {r R ζ : ℝ} (φ : ℝ)
    (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ ζ ≠ 0) :
    HasDerivAt (fun ρ ↦ chordDist ρ R φ ζ)
      ((r - R * Real.cos φ) / chordDist r R φ ζ) r := by
  have hrad_ne : r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 ≠ 0 :=
    (chordDist_radicand_pos h).ne'
  have h1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r) r :=
    (hasDerivAt_pow 2 r).congr_deriv (by ring)
  have h2 : HasDerivAt (fun ρ : ℝ ↦ 2 * ρ * R * Real.cos φ) (2 * R * Real.cos φ) r := by
    have hid : HasDerivAt (fun ρ : ℝ ↦ ρ * (2 * R * Real.cos φ))
        (1 * (2 * R * Real.cos φ)) r :=
      (hasDerivAt_id' r).mul_const (2 * R * Real.cos φ)
    have hfun : (fun ρ : ℝ ↦ 2 * ρ * R * Real.cos φ) =
        fun ρ : ℝ ↦ ρ * (2 * R * Real.cos φ) := by
      ext ρ; ring
    rw [hfun]
    exact hid.congr_deriv (by ring)
  have hu : HasDerivAt (fun ρ ↦ ρ ^ 2 + R ^ 2 - 2 * ρ * R * Real.cos φ + ζ ^ 2)
      (2 * r - 2 * R * Real.cos φ) r :=
    (((h1.add (hasDerivAt_const r (R ^ 2))).sub h2).add
      (hasDerivAt_const r (ζ ^ 2))).congr_deriv (by ring)
  exact (hu.sqrt hrad_ne).congr_deriv (by rw [chordDist_def]; ring)

private lemma hasDerivAt_chordDist_zeta {r R ζ : ℝ} (φ : ℝ)
    (h : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ ζ ≠ 0) :
    HasDerivAt (fun τ ↦ chordDist r R φ τ)
      (ζ / chordDist r R φ ζ) ζ := by
  have hrad_ne : r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + ζ ^ 2 ≠ 0 :=
    (chordDist_radicand_pos h).ne'
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * ζ) ζ :=
    (hasDerivAt_pow 2 ζ).congr_deriv (by ring)
  have hu : HasDerivAt (fun τ ↦ r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ + τ ^ 2)
      (2 * ζ) ζ :=
    ((hasDerivAt_const ζ (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ)).add h1).congr_deriv (by ring)
  exact (hu.sqrt hrad_ne).congr_deriv (by rw [chordDist_def]; ring)

private lemma chordDist_cond_of_radial_cond {r R ζ : ℝ}
    (h : (0 ≤ R ∧ R < r) ∨ ζ ≠ 0) :
    (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ ζ ≠ 0 :=
  h.imp_left fun ⟨hR, hr⟩ ↦ ⟨le_trans hR hr.le, hR, hr.ne'⟩

private lemma hasDerivAt_log_radialLogArg_zeta {r R ζ : ℝ}
    (h : (0 ≤ R ∧ R < r) ∨ ζ ≠ 0) (φ : ℝ) :
    HasDerivAt (fun ρ ↦ Real.log (radialLogArg ρ R ζ φ))
      (1 / chordDist r R φ ζ) r := by
  have hcd := chordDist_cond_of_radial_cond h
  have hd_ne : chordDist r R φ ζ ≠ 0 := (chordDist_pos hcd).ne'
  have harg_ne : radialLogArg r R ζ φ ≠ 0 := (radialLogArg_pos h).ne'
  have hlin : HasDerivAt (fun ρ ↦ ρ - R * Real.cos φ) 1 r :=
    (hasDerivAt_id' r).sub_const (R * Real.cos φ)
  have harg : HasDerivAt (fun ρ ↦ radialLogArg ρ R ζ φ)
      (1 + (r - R * Real.cos φ) / chordDist r R φ ζ) r :=
    hlin.add (hasDerivAt_chordDist_r φ hcd)
  refine (harg.log harg_ne).congr_deriv ?_
  rw [radialLogArg_def] at harg_ne ⊢
  field_simp [hd_ne, harg_ne]
  ring

/-- Radial antiderivative identity: $\partial_\rho \ln\bigl(\rho - R\cos\varphi +
d(\rho, R, \varphi, z - Z)\bigr) = 1 / d(r, R, \varphi, Z - z)$. -/
theorem hasDerivAt_log_radialLogArg {r R z Z : ℝ}
    (h : (0 ≤ R ∧ R < r) ∨ z ≠ Z) (φ : ℝ) :
    HasDerivAt (fun ρ ↦ Real.log (radialLogArg ρ R (z - Z) φ))
      (1 / chordDist r R φ (Z - z)) r := by
  have hζ : (0 ≤ R ∧ R < r) ∨ z - Z ≠ 0 := h.imp_right sub_ne_zero.mpr
  rw [← chordDist_sub_comm]
  exact hasDerivAt_log_radialLogArg_zeta hζ φ

private lemma hasDerivAt_radialLogIntegrand_zeta {r R ζ : ℝ}
    (h : (0 ≤ R ∧ R < r) ∨ ζ ≠ 0) (φ : ℝ) :
    HasDerivAt (fun ρ ↦ radialLogIntegrand ρ R ζ φ)
      (Real.cos φ / chordDist r R φ ζ) r :=
  ((hasDerivAt_log_radialLogArg_zeta h φ).mul_const (Real.cos φ)).congr_deriv (by ring)

/-- Radial antiderivative identity for `radialLogIntegrand` with respect to source radius $\rho$. -/
theorem hasDerivAt_radialLogIntegrand {r R z Z : ℝ}
    (h : (0 ≤ R ∧ R < r) ∨ z ≠ Z) (φ : ℝ) :
    HasDerivAt (fun ρ ↦ radialLogIntegrand ρ R (z - Z) φ)
      (Real.cos φ / chordDist r R φ (Z - z)) r := by
  have hζ : (0 ≤ R ∧ R < r) ∨ z - Z ≠ 0 := h.imp_right sub_ne_zero.mpr
  rw [← chordDist_sub_comm]
  exact hasDerivAt_radialLogIntegrand_zeta hζ φ

/-- Axial antiderivative identity for the inner $z$-integral of `radialIntegrand`:
$\partial_\zeta \bigl(\cos\varphi / d(r, R, \varphi, Z - \zeta)\bigr) =
I_1(r, R, \varphi, z, Z)$. -/
theorem hasDerivAt_cos_div_chordDist {r R z Z : ℝ}
    (h : (0 ≤ R ∧ R < r) ∨ z ≠ Z) (φ : ℝ) :
    HasDerivAt (fun ζ ↦ Real.cos φ / chordDist r R φ (Z - ζ))
      (radialIntegrand r R φ z Z) z := by
  have hζ : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ Z - z ≠ 0 := by
    rcases h with ⟨hR, hr⟩ | hne
    · exact .inl ⟨le_trans hR hr.le, hR, hr.ne'⟩
    · exact .inr (sub_ne_zero.mpr hne.symm)
  have hd_ne : chordDist r R φ (Z - z) ≠ 0 := (chordDist_pos hζ).ne'
  have hsub : HasDerivAt (fun ζ : ℝ ↦ Z - ζ) (-1) z :=
    ((hasDerivAt_const z Z).sub (hasDerivAt_id' z)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun ζ ↦ chordDist r R φ (Z - ζ))
      ((Z - z) / chordDist r R φ (Z - z) * -1) z :=
    (hasDerivAt_chordDist_zeta φ hζ).comp z hsub
  refine ((hasDerivAt_const z (Real.cos φ)).div hcomp hd_ne).congr_deriv ?_
  rw [radialIntegrand_eq_div_chordDist_cube]
  field_simp [hd_ne]
  ring

/-- Axial antiderivative identity for `axialLogIntegrand` with respect to source height $\zeta$. -/
theorem hasDerivAt_axialLogIntegrand {r R : ℝ}
    (h : 0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) (z Z φ : ℝ) :
    HasDerivAt (fun ζ ↦ axialLogIntegrand r R (ζ - Z) φ)
      (-1 / chordDist r R φ (Z - z)) z := by
  have hcd : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ z - Z ≠ 0 := .inl h
  have hd_ne : chordDist r R φ (z - Z) ≠ 0 := (chordDist_pos hcd).ne'
  have harg_ne : axialLogArg r R (z - Z) φ ≠ 0 := (axialLogArg_pos (.inl h)).ne'
  have hsub : HasDerivAt (fun ζ : ℝ ↦ ζ - Z) 1 z := (hasDerivAt_id' z).sub_const Z
  have hcomp := HasDerivAt.comp z (hasDerivAt_chordDist_zeta φ hcd) hsub
  have harg : HasDerivAt (fun ζ ↦ axialLogArg r R (ζ - Z) φ)
      (1 + (z - Z) / chordDist r R φ (z - Z) * 1) z :=
    hsub.add hcomp
  refine ((harg.log harg_ne).neg).congr_deriv ?_
  rw [← chordDist_sub_comm r R φ z Z]
  rw [axialLogArg_def] at harg_ne ⊢
  field_simp [hd_ne, harg_ne]
  ring

/-- Radial antiderivative identity for the inner $r$-integral of `axialBiotSavartIntegrand`:
$\partial_\rho \bigl(-1 / d(\rho, R, \varphi, Z - z)\bigr) =
(r - R\cos\varphi) / d(r, R, \varphi, Z - z)^3$. -/
theorem hasDerivAt_neg_one_div_chordDist {r R : ℝ}
    (h : 0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) (z Z φ : ℝ) :
    HasDerivAt (fun ρ ↦ -1 / chordDist ρ R φ (Z - z))
      (axialBiotSavartIntegrand r R φ z Z) r := by
  have hcd : (0 ≤ r ∧ 0 ≤ R ∧ r ≠ R) ∨ Z - z ≠ 0 := .inl h
  have hd_ne : chordDist r R φ (Z - z) ≠ 0 := (chordDist_pos hcd).ne'
  refine ((hasDerivAt_const r (-1 : ℝ)).div (hasDerivAt_chordDist_r φ hcd) hd_ne).congr_deriv ?_
  rw [axialBiotSavartIntegrand_def]
  field_simp [hd_ne]
  ring

/-! ### Smoothness Helpers Used in Fubini Swaps and Section 4 -/

private def kernelParamOpenSet : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | |p.2.1| < p.1}

private lemma isOpen_kernelParamOpenSet : IsOpen kernelParamOpenSet :=
  isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_fst

private lemma contDiffOn_chordDist_param :
    ContDiffOn ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ chordDist q.1.1 q.1.2.1 q.2 q.1.2.2)
      (kernelParamOpenSet ×ˢ univ) := by
  have hrad : ContDiff ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        q.1.1 ^ 2 + q.1.2.1 ^ 2 - 2 * q.1.1 * q.1.2.1 * Real.cos q.2 + q.1.2.2 ^ 2) := by
    fun_prop
  refine hrad.contDiffOn.sqrt fun q hq ↦ ?_
  exact (chordDist_radicand_pos_of_abs_lt hq.1 q.2 q.1.2.2).ne'

private lemma contDiffOn_radialLogIntegrand_param :
    ContDiffOn ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ radialLogIntegrand q.1.1 q.1.2.1 q.1.2.2 q.2)
      (kernelParamOpenSet ×ˢ univ) := by
  have hlin : ContDiffOn ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.1 - q.1.2.1 * Real.cos q.2)
      (kernelParamOpenSet ×ˢ univ) := by
    fun_prop
  have harg : ContDiffOn ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ radialLogArg q.1.1 q.1.2.1 q.1.2.2 q.2)
      (kernelParamOpenSet ×ˢ univ) :=
    hlin.add contDiffOn_chordDist_param
  have hlog : ContDiffOn ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ Real.log (radialLogArg q.1.1 q.1.2.1 q.1.2.2 q.2))
      (kernelParamOpenSet ×ˢ univ) :=
    harg.log fun q hq ↦ (radialLogArg_pos_of_abs_lt hq.1 q.1.2.2 q.2).ne'
  have hcos : ContDiffOn ℝ ⊤ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ Real.cos q.2)
      (kernelParamOpenSet ×ˢ univ) := by
    fun_prop
  exact hlog.mul hcos

private lemma contDiffOn_axialLogIntegrand_param :
    ContDiffOn ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ axialLogIntegrand q.1.1 q.1.2.1 q.1.2.2 q.2)
      (kernelParamOpenSet ×ˢ univ) := by
  have hz : ContDiffOn ℝ ⊤ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.2.2)
      (kernelParamOpenSet ×ˢ univ) := by
    fun_prop
  have harg : ContDiffOn ℝ ⊤
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ axialLogArg q.1.1 q.1.2.1 q.1.2.2 q.2)
      (kernelParamOpenSet ×ˢ univ) :=
    hz.add contDiffOn_chordDist_param
  exact (harg.log fun q hq ↦ (axialLogArg_pos_of_abs_lt hq.1 q.1.2.2 q.2).ne').neg

/-- Smoothness ($C^\infty$) of `radialLogIntegrand r R ζ` in the azimuthal angle $\varphi$ when
$0 \le R < r$. -/
theorem contDiff_radialLogIntegrand {r R : ℝ} (hR : 0 ≤ R) (hr : R < r) (ζ : ℝ) :
    ContDiff ℝ ⊤ (radialLogIntegrand r R ζ) := by
  have hp : (r, R, ζ) ∈ kernelParamOpenSet := by
    change |R| < r
    rwa [abs_of_nonneg hR]
  have hmap : ContDiff ℝ ⊤ (fun φ : ℝ ↦ ((r, R, ζ), φ)) := by fun_prop
  exact contDiffOn_radialLogIntegrand_param.comp_contDiff hmap fun φ ↦ ⟨hp, trivial⟩

/-- Smoothness ($C^\infty$) of `axialLogIntegrand r R ζ` in the azimuthal angle $\varphi$ when
$0 \le R < r$. -/
theorem contDiff_axialLogIntegrand {r R : ℝ} (hR : 0 ≤ R) (hr : R < r) (ζ : ℝ) :
    ContDiff ℝ ⊤ (axialLogIntegrand r R ζ) := by
  have hp : (r, R, ζ) ∈ kernelParamOpenSet := by
    change |R| < r
    rwa [abs_of_nonneg hR]
  have hmap : ContDiff ℝ ⊤ (fun φ : ℝ ↦ ((r, R, ζ), φ)) := by fun_prop
  exact contDiffOn_axialLogIntegrand_param.comp_contDiff hmap fun φ ↦ ⟨hp, trivial⟩

private lemma integrableOn_uIoc_prod_of_continuousOn {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcont : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) :
    IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d) := by
  have hcpt : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  refine (hcont.integrableOn_compact hcpt).mono_set ?_
  rw [uIoc_of_le hab, uIoc_of_le hcd]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private lemma eval_cornerAlternatingSum_integral (K : ℝ → ℝ → ℝ → ℝ) {R₁ R₂ Z₁ Z₂ Z : ℝ}
    (h11 : IntervalIntegrable (K R₁ (Z₁ - Z)) volume 0 (2 * Real.pi))
    (h12 : IntervalIntegrable (K R₁ (Z₂ - Z)) volume 0 (2 * Real.pi))
    (h21 : IntervalIntegrable (K R₂ (Z₁ - Z)) volume 0 (2 * Real.pi))
    (h22 : IntervalIntegrable (K R₂ (Z₂ - Z)) volume 0 (2 * Real.pi)) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (K R₂ (Z₂ - Z) φ - K R₂ (Z₁ - Z) φ - K R₁ (Z₂ - Z) φ + K R₁ (Z₁ - Z) φ)) =
      cornerAlternatingSum (fun r ζ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), K r ζ φ) R₁ R₂ Z₁ Z₂ Z := by
  rw [intervalIntegral.integral_add ((h22.sub h21).sub h12) h11,
    intervalIntegral.integral_sub (h22.sub h21) h12,
    intervalIntegral.integral_sub h22 h21, cornerAlternatingSum_def]

/-- Exact double-FTC reduction of the triple integral of `radialIntegrand` over
$[0, 2\pi] \times [R_1, R_2] \times [Z_1, Z_2]$ to the four-corner alternating sum of
`radialLogKernel`. -/
theorem triple_integral_radialIntegrand_eq {R R₁ R₂ Z₁ Z₂ : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < R₁) (hR₁₂ : R₁ ≤ R₂) (hZ₁₂ : Z₁ ≤ Z₂) (Z : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, radialIntegrand r R φ z Z) =
      cornerAlternatingSum (fun r ζ ↦ radialLogKernel r R ζ) R₁ R₂ Z₁ Z₂ Z := by
  have h_inner_r : ∀ φ : ℝ,
      (∫ r in R₁..R₂, ∫ z in Z₁..Z₂, radialIntegrand r R φ z Z) =
        radialLogIntegrand R₂ R (Z₂ - Z) φ - radialLogIntegrand R₂ R (Z₁ - Z) φ -
          radialLogIntegrand R₁ R (Z₂ - Z) φ + radialLogIntegrand R₁ R (Z₁ - Z) φ := by
    intro φ
    have hcongr : (∫ r in R₁..R₂, ∫ z in Z₁..Z₂, radialIntegrand r R φ z Z) =
        ∫ r in R₁..R₂,
          (Real.cos φ / chordDist r R φ (Z₂ - Z) - Real.cos φ / chordDist r R φ (Z₁ - Z)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR₁₂] at hr
      have hRr : R < r := lt_of_lt_of_le hR₁ hr.1
      have hcd : ∀ z, chordDist r R φ (Z - z) ≠ 0 := fun z ↦
        (chordDist_pos (.inl ⟨le_trans hR hRr.le, hR, hRr.ne'⟩)).ne'
      have hcont_cd : Continuous (fun ζ ↦ chordDist r R φ (Z - ζ)) :=
        continuous_chordDist_comp continuous_const continuous_const continuous_const
          (continuous_const.sub continuous_id)
      have hcontF : Continuous (fun ζ ↦ Real.cos φ / chordDist r R φ (Z - ζ)) :=
        continuous_const.div hcont_cd hcd
      have hcontf : Continuous (fun z ↦ radialIntegrand r R φ z Z) := by
        simp_rw [radialIntegrand_eq_div_chordDist_cube]
        exact ((continuous_const.sub continuous_id).mul continuous_const).div
          (hcont_cd.pow 3) fun z ↦ pow_ne_zero 3 (hcd z)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hZ₁₂
        hcontF.continuousOn
        (fun z _ ↦ hasDerivAt_cos_div_chordDist (.inl ⟨hR, hRr⟩) φ)
        (hcontf.intervalIntegrable Z₁ Z₂)
      rw [hftc, chordDist_sub_comm r R φ Z₂ Z, chordDist_sub_comm r R φ Z₁ Z]
    rw [hcongr]
    have hr_int : ∀ ζ : ℝ,
        IntervalIntegrable (fun r ↦ Real.cos φ / chordDist r R φ ζ) volume R₁ R₂ ∧
          (∫ r in R₁..R₂, Real.cos φ / chordDist r R φ ζ) =
            radialLogIntegrand R₂ R ζ φ - radialLogIntegrand R₁ R ζ φ := by
      intro ζ
      have hcont_cd : Continuous (fun r ↦ chordDist r R φ ζ) :=
        continuous_chordDist_comp continuous_id continuous_const continuous_const continuous_const
      have hcontf : ContinuousOn (fun r ↦ Real.cos φ / chordDist r R φ ζ) (Icc R₁ R₂) := by
        refine ContinuousOn.div continuousOn_const hcont_cd.continuousOn fun r hr ↦ ?_
        have hRr : R < r := lt_of_lt_of_le hR₁ hr.1
        exact (chordDist_pos (.inl ⟨le_trans hR hRr.le, hR, hRr.ne'⟩)).ne'
      have hintf : IntervalIntegrable (fun r ↦ Real.cos φ / chordDist r R φ ζ) volume R₁ R₂ :=
        hcontf.intervalIntegrable_of_Icc hR₁₂
      have hcontF : ContinuousOn (fun ρ ↦ radialLogIntegrand ρ R ζ φ) (Icc R₁ R₂) :=
        fun r hr ↦ (hasDerivAt_radialLogIntegrand_zeta
          (.inl ⟨hR, lt_of_lt_of_le hR₁ hr.1⟩) φ).continuousAt.continuousWithinAt
      refine ⟨hintf, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁₂ hcontF
        (fun r hr ↦ hasDerivAt_radialLogIntegrand_zeta (.inl ⟨hR, lt_of_lt_of_le hR₁ hr.1.le⟩) φ)
        hintf⟩
    rw [intervalIntegral.integral_sub (hr_int (Z₂ - Z)).1 (hr_int (Z₁ - Z)).1,
      (hr_int (Z₂ - Z)).2, (hr_int (Z₁ - Z)).2]
    ring
  simp_rw [h_inner_r]
  have hR₂ : R < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  exact eval_cornerAlternatingSum_integral (fun r ζ φ ↦ radialLogIntegrand r R ζ φ)
    ((contDiff_radialLogIntegrand hR hR₁ (Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))
    ((contDiff_radialLogIntegrand hR hR₁ (Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))
    ((contDiff_radialLogIntegrand hR hR₂ (Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))
    ((contDiff_radialLogIntegrand hR hR₂ (Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))

/-- Exact double-FTC reduction of the triple integral of `axialBiotSavartIntegrand` over
$[0, 2\pi] \times [R_1, R_2] \times [Z_1, Z_2]$ to the four-corner alternating sum of
`axialLogKernel`. -/
theorem triple_integral_axialBiotSavartIntegrand_eq {R R₁ R₂ Z₁ Z₂ : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < R₁) (hR₁₂ : R₁ ≤ R₂) (hZ₁₂ : Z₁ ≤ Z₂) (Z : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, axialBiotSavartIntegrand r R φ z Z) =
      cornerAlternatingSum (fun r ζ ↦ axialLogKernel r R ζ) R₁ R₂ Z₁ Z₂ Z := by
  have hR₂ : R < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  have h_inner : ∀ φ : ℝ,
      (∫ r in R₁..R₂, ∫ z in Z₁..Z₂, axialBiotSavartIntegrand r R φ z Z) =
        axialLogIntegrand R₂ R (Z₂ - Z) φ - axialLogIntegrand R₂ R (Z₁ - Z) φ -
          axialLogIntegrand R₁ R (Z₂ - Z) φ + axialLogIntegrand R₁ R (Z₁ - Z) φ := by
    intro φ
    have hcont2d : ContinuousOn
        (Function.uncurry fun r z ↦ axialBiotSavartIntegrand r R φ z Z)
        (Icc R₁ R₂ ×ˢ Icc Z₁ Z₂) := by
      have hcd2d : Continuous (fun p : ℝ × ℝ ↦ chordDist p.1 R φ (Z - p.2)) :=
        continuous_chordDist_comp continuous_fst continuous_const continuous_const
          (continuous_const.sub continuous_snd)
      change ContinuousOn
        (fun p : ℝ × ℝ ↦ (p.1 - R * Real.cos φ) / chordDist p.1 R φ (Z - p.2) ^ 3)
        (Icc R₁ R₂ ×ˢ Icc Z₁ Z₂)
      refine ContinuousOn.div (continuous_fst.sub continuous_const).continuousOn
        (hcd2d.pow 3).continuousOn fun p hp ↦ ?_
      have hRr : R < p.1 := lt_of_lt_of_le hR₁ hp.1.1
      exact pow_ne_zero 3 (chordDist_pos (.inl ⟨le_trans hR hRr.le, hR, hRr.ne'⟩)).ne'
    rw [intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_prod_of_continuousOn hR₁₂ hZ₁₂ hcont2d)]
    have hcongr : (∫ z in Z₁..Z₂, ∫ r in R₁..R₂, axialBiotSavartIntegrand r R φ z Z) =
        ∫ z in Z₁..Z₂, (-1 / chordDist R₂ R φ (Z - z) - (-1 / chordDist R₁ R φ (Z - z))) := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have hcd_r : Continuous (fun ρ ↦ chordDist ρ R φ (Z - z)) :=
        continuous_chordDist_comp continuous_id continuous_const continuous_const continuous_const
      have hcontF : ContinuousOn (fun ρ ↦ -1 / chordDist ρ R φ (Z - z)) (Icc R₁ R₂) := by
        refine ContinuousOn.div continuousOn_const hcd_r.continuousOn fun r hr ↦ ?_
        have hRr : R < r := lt_of_lt_of_le hR₁ hr.1
        exact (chordDist_pos (.inl ⟨le_trans hR hRr.le, hR, hRr.ne'⟩)).ne'
      have hcontf : ContinuousOn (fun r ↦ axialBiotSavartIntegrand r R φ z Z) (Icc R₁ R₂) := by
        refine ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
          (hcd_r.pow 3).continuousOn fun r hr ↦ ?_
        have hRr : R < r := lt_of_lt_of_le hR₁ hr.1
        exact pow_ne_zero 3 (chordDist_pos (.inl ⟨le_trans hR hRr.le, hR, hRr.ne'⟩)).ne'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁₂ hcontF
        (fun r hr ↦ by
          have hRr : R < r := lt_of_lt_of_le hR₁ hr.1.le
          exact hasDerivAt_neg_one_div_chordDist ⟨le_trans hR hRr.le, hR, hRr.ne'⟩ z Z φ)
        (hcontf.intervalIntegrable_of_Icc hR₁₂)
    rw [hcongr]
    have hz_int : ∀ ρ : ℝ, R < ρ →
        IntervalIntegrable (fun z ↦ -1 / chordDist ρ R φ (Z - z)) volume Z₁ Z₂ ∧
          (∫ z in Z₁..Z₂, -1 / chordDist ρ R φ (Z - z)) =
            axialLogIntegrand ρ R (Z₂ - Z) φ - axialLogIntegrand ρ R (Z₁ - Z) φ := by
      intro ρ hRρ
      have hcond : 0 ≤ ρ ∧ 0 ≤ R ∧ ρ ≠ R := ⟨le_trans hR hRρ.le, hR, hRρ.ne'⟩
      have hcd_z : Continuous (fun z ↦ chordDist ρ R φ (Z - z)) :=
        continuous_chordDist_comp continuous_const continuous_const continuous_const
          (continuous_const.sub continuous_id)
      have hcontf : Continuous (fun z ↦ -1 / chordDist ρ R φ (Z - z)) :=
        continuous_const.div hcd_z fun _ ↦ (chordDist_pos (.inl hcond)).ne'
      have hintf : IntervalIntegrable (fun z ↦ -1 / chordDist ρ R φ (Z - z)) volume Z₁ Z₂ :=
        hcontf.intervalIntegrable Z₁ Z₂
      have hcontF : Continuous (fun ζ ↦ axialLogIntegrand ρ R (ζ - Z) φ) :=
        continuous_iff_continuousAt.mpr fun z ↦
          (hasDerivAt_axialLogIntegrand hcond z Z φ).continuousAt
      refine ⟨hintf, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hZ₁₂
        hcontF.continuousOn (fun z _ ↦ hasDerivAt_axialLogIntegrand hcond z Z φ) hintf⟩
    rw [intervalIntegral.integral_sub (hz_int R₂ hR₂).1 (hz_int R₁ hR₁).1,
      (hz_int R₂ hR₂).2, (hz_int R₁ hR₁).2]
    ring
  simp_rw [h_inner]
  rw [eval_cornerAlternatingSum_integral (fun r ζ φ ↦ axialLogIntegrand r R ζ φ)
    ((contDiff_axialLogIntegrand hR hR₁ (Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))
    ((contDiff_axialLogIntegrand hR hR₁ (Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))
    ((contDiff_axialLogIntegrand hR hR₂ (Z₁ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))
    ((contDiff_axialLogIntegrand hR hR₂ (Z₂ - Z)).continuous.intervalIntegrable 0 (2 * Real.pi))]
  simp only [cornerAlternatingSum_def, axialLogKernel_eq_integral_axialLogIntegrand]

private lemma swap_phi_triple_integral {R R₁ R₂ Z₁ Z₂ : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < R₁) (hR₁₂ : R₁ ≤ R₂) (hZ₁₂ : Z₁ ≤ Z₂)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦ F p.1 p.2 z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]])) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, F φ r z) =
      ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), F φ r z := by
  have hopen : IsOpen {p : ℝ × ℝ | |R| < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hsub_r : ∀ r ∈ Icc R₁ R₂, |R| < r := fun r hr ↦ by
    rw [abs_of_nonneg hR]
    exact lt_of_lt_of_le hR₁ hr.1
  have hparam : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ ∫ z in Z₁..Z₂, F p.1 p.2 z) {p : ℝ × ℝ | |R| < p.2} :=
    hF.parametric_intervalIntegral (μ := volume) (n := 1) hopen
  have hcont_outer : ContinuousOn
      (Function.uncurry fun φ r ↦ ∫ z in Z₁..Z₂, F φ r z)
      (Icc 0 (2 * Real.pi) ×ˢ Icc R₁ R₂) :=
    hparam.continuousOn.mono fun p hp ↦ hsub_r p.2 hp.2
  rw [intervalIntegral_intervalIntegral_swap
    (integrableOn_uIoc_prod_of_continuousOn Real.two_pi_pos.le hR₁₂ hcont_outer)]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hR₁₂] at hr
  have hRr : |R| < r := hsub_r r hr
  have hcont_inner : ContinuousOn (Function.uncurry fun φ z ↦ F φ r z)
      (Icc 0 (2 * Real.pi) ×ˢ Icc Z₁ Z₂) := by
    have hmap : Continuous (fun q : ℝ × ℝ ↦ ((q.1, r), q.2)) := by fun_prop
    refine hF.continuousOn.comp hmap.continuousOn fun q hq ↦ ⟨hRr, ?_⟩
    rw [uIcc_of_le hZ₁₂]
    exact hq.2
  exact intervalIntegral_intervalIntegral_swap
    (integrableOn_uIoc_prod_of_continuousOn Real.two_pi_pos.le hZ₁₂ hcont_inner)

private lemma contDiffOn_chordDist_cube_box (R Z₁ Z₂ Z : ℝ) :
    ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ chordDist q.1.2 R q.1.1 (Z - q.2) ^ 3)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]]) := by
  have hrad : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦
        q.1.2 ^ 2 + R ^ 2 - 2 * q.1.2 * R * Real.cos q.1.1 + (Z - q.2) ^ 2) := by
    fun_prop
  refine (hrad.contDiffOn.sqrt fun q hq ↦ ?_).pow 3
  exact (chordDist_radicand_pos_of_abs_lt hq.1 q.1.1 (Z - q.2)).ne'

/-- Exact reduction of the off-axis ($R > 0$) vector-potential axial triple integral
$\frac{1}{R}\int_0^{2\pi}\int_{R_1}^{R_2}\int_{Z_1}^{Z_2} I_2\,
\mathrm{d}z\,\mathrm{d}r\,\mathrm{d}\varphi$
to the four-corner alternating sum of `axialLogKernel`, combining Fubini swapping, periodic
azimuthal integration by parts, and double-FTC evaluation. -/
theorem triple_integral_axialPotentialIntegrand_eq {R R₁ R₂ Z₁ Z₂ : ℝ}
    (hR : 0 < R) (hR₁ : R < R₁) (hR₁₂ : R₁ ≤ R₂) (hZ₁₂ : Z₁ ≤ Z₂) (Z : ℝ) :
    (1 / R) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, axialPotentialIntegrand r R φ z Z) =
      cornerAlternatingSum (fun r ζ ↦ axialLogKernel r R ζ) R₁ R₂ Z₁ Z₂ Z := by
  have hpot_smooth : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦ axialPotentialIntegrand p.2 R p.1 z Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]]) := by
    change ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ axialPotentialIntegrand q.1.2 R q.1.1 q.2 Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]])
    simp_rw [axialPotentialIntegrand_eq_div_chordDist_cube]
    refine ContDiffOn.div (by fun_prop) (contDiffOn_chordDist_cube_box R Z₁ Z₂ Z) fun q hq ↦ ?_
    exact pow_ne_zero 3 (chordDist_pos_of_abs_lt hq.1 q.1.1 (Z - q.2)).ne'
  have hbs_smooth : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦ axialBiotSavartIntegrand p.2 R p.1 z Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]]) := by
    change ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ axialBiotSavartIntegrand q.1.2 R q.1.1 q.2 Z)
      ({p : ℝ × ℝ | |R| < p.2} ×ˢ [[Z₁, Z₂]])
    simp_rw [axialBiotSavartIntegrand_def]
    refine ContDiffOn.div (by fun_prop) (contDiffOn_chordDist_cube_box R Z₁ Z₂ Z) fun q hq ↦ ?_
    exact pow_ne_zero 3 (chordDist_pos_of_abs_lt hq.1 q.1.1 (Z - q.2)).ne'
  rw [swap_phi_triple_integral hR.le hR₁ hR₁₂ hZ₁₂ hpot_smooth]
  have hcongr :
      (∫ r in R₁..R₂, ∫ z in Z₁..Z₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          axialPotentialIntegrand r R φ z Z) =
        R * ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          axialBiotSavartIntegrand r R φ z Z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁₂] at hr
    have hRr : R < r := lt_of_lt_of_le hR₁ hr.1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    exact integral_axialPotentialIntegrand_eq_mul_biotSavart
      (.inl ⟨le_trans hR.le hRr.le, hR.le, hRr.ne'⟩)
  rw [hcongr, ← swap_phi_triple_integral hR.le hR₁ hR₁₂ hZ₁₂ hbs_smooth, ← mul_assoc,
    one_div_mul_cancel hR.ne', one_mul,
    triple_integral_axialBiotSavartIntegrand_eq hR.le hR₁ hR₁₂ hZ₁₂ Z]

/-! ### 4. Joint Continuity, Reflection Symmetries, and On-Axis Closed Forms -/

/-- Joint continuity of `radialLogKernel` on $\{(r, R, \zeta) \mid 0 \le R < r\}$, including the
symmetry axis $R = 0$. -/
theorem continuousOn_radialLogKernel :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ radialLogKernel p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 < p.1} := by
  have hsub : kernelParamOpenSet ×ˢ [[(0 : ℝ), 2 * Real.pi]] ⊆ kernelParamOpenSet ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have h1 : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × ℝ × ℝ) (φ : ℝ) ↦ radialLogIntegrand p.1 p.2.1 p.2.2 φ)
      (kernelParamOpenSet ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
    (contDiffOn_radialLogIntegrand_param.mono hsub).of_le le_top
  have hcd : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ radialLogKernel p.1 p.2.1 p.2.2) kernelParamOpenSet :=
    h1.parametric_intervalIntegral (μ := volume) (n := 1) isOpen_kernelParamOpenSet
  refine hcd.continuousOn.mono fun p hp ↦ ?_
  change |p.2.1| < p.1
  rw [abs_of_nonneg hp.1]
  exact hp.2

/-- Joint continuity of `axialLogKernel` on $\{(r, R, \zeta) \mid 0 \le R < r\}$, including the
symmetry axis $R = 0$. -/
theorem continuousOn_axialLogKernel :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ axialLogKernel p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 < p.1} := by
  have hsub : kernelParamOpenSet ×ˢ [[(0 : ℝ), 2 * Real.pi]] ⊆ kernelParamOpenSet ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have h1 : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × ℝ × ℝ) (φ : ℝ) ↦ axialLogIntegrand p.1 p.2.1 p.2.2 φ)
      (kernelParamOpenSet ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
    (contDiffOn_axialLogIntegrand_param.mono hsub).of_le le_top
  have hcd : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ axialLogKernel p.1 p.2.1 p.2.2) kernelParamOpenSet := by
    simp_rw [axialLogKernel_eq_integral_axialLogIntegrand]
    exact h1.parametric_intervalIntegral (μ := volume) (n := 1) isOpen_kernelParamOpenSet
  refine hcd.continuousOn.mono fun p hp ↦ ?_
  change |p.2.1| < p.1
  rw [abs_of_nonneg hp.1]
  exact hp.2

/-- Evenness of `radialLogKernel` in the axial offset $\zeta$. -/
@[simp, grind =]
theorem radialLogKernel_neg_zeta (r R ζ : ℝ) :
    radialLogKernel r R (-ζ) = radialLogKernel r R ζ := by
  simp only [radialLogKernel, radialLogIntegrand_neg_zeta]

/-- Odd reflection symmetry of the four-corner alternating sum of `radialLogKernel` under midplane
reflection $[Z_1, Z_2] \mapsto [-Z_2, -Z_1]$, $Z \mapsto -Z$. -/
theorem cornerAlternatingSum_radialLogKernel_reflect (R R₁ R₂ Z₁ Z₂ Z : ℝ) :
    cornerAlternatingSum (fun r ζ ↦ radialLogKernel r R ζ) R₁ R₂ (-Z₂) (-Z₁) (-Z) =
      -cornerAlternatingSum (fun r ζ ↦ radialLogKernel r R ζ) R₁ R₂ Z₁ Z₂ Z := by
  have h1 : -Z₁ - -Z = -(Z₁ - Z) := by ring
  have h2 : -Z₂ - -Z = -(Z₂ - Z) := by ring
  simp only [cornerAlternatingSum_def, h1, h2, radialLogKernel_neg_zeta]
  ring

private lemma axialLogArg_neg_mul (r R ζ φ : ℝ) :
    axialLogArg r R (-ζ) φ * axialLogArg r R ζ φ = chordDist r R φ 0 ^ 2 := by
  rw [axialLogArg_def, axialLogArg_def, chordDist_neg_zeta]
  calc
    (-ζ + chordDist r R φ ζ) * (ζ + chordDist r R φ ζ)
      = chordDist r R φ ζ ^ 2 - ζ ^ 2 := by ring
    _ = r ^ 2 + R ^ 2 - 2 * r * R * Real.cos φ := by
      rw [chordDist_sq]
      ring
    _ = chordDist r R φ 0 ^ 2 := by
      rw [chordDist_sq]
      ring

private lemma axialLogIntegrand_neg_add {r R : ℝ} (hR : 0 ≤ R) (hr : R < r) (ζ φ : ℝ) :
    axialLogIntegrand r R (-ζ) φ + axialLogIntegrand r R ζ φ =
      2 * axialLogIntegrand r R 0 φ := by
  have hcond : 0 ≤ r ∧ 0 ≤ R ∧ r ≠ R := ⟨le_trans hR hr.le, hR, hr.ne'⟩
  have hpos_neg : 0 < axialLogArg r R (-ζ) φ := axialLogArg_pos (.inl hcond)
  have hpos_pos : 0 < axialLogArg r R ζ φ := axialLogArg_pos (.inl hcond)
  rw [axialLogIntegrand_def, axialLogIntegrand_def, axialLogIntegrand_def]
  have hsum : -Real.log (axialLogArg r R (-ζ) φ) + -Real.log (axialLogArg r R ζ φ) =
      -Real.log (axialLogArg r R (-ζ) φ * axialLogArg r R ζ φ) := by
    rw [Real.log_mul hpos_neg.ne' hpos_pos.ne']
    ring
  rw [hsum, axialLogArg_neg_mul, axialLogArg_def, zero_add, Real.log_pow]
  push_cast
  ring

private lemma axialLogKernel_neg_eq {r R : ℝ} (hR : 0 ≤ R) (hr : R < r) (ζ : ℝ) :
    axialLogKernel r R (-ζ) = 2 * axialLogKernel r R 0 - axialLogKernel r R ζ := by
  have hint_neg : IntervalIntegrable (axialLogIntegrand r R (-ζ)) volume 0 (2 * Real.pi) :=
    (contDiff_axialLogIntegrand hR hr (-ζ)).continuous.intervalIntegrable 0 (2 * Real.pi)
  have hint_pos : IntervalIntegrable (axialLogIntegrand r R ζ) volume 0 (2 * Real.pi) :=
    (contDiff_axialLogIntegrand hR hr ζ).continuous.intervalIntegrable 0 (2 * Real.pi)
  have hsum : axialLogKernel r R (-ζ) + axialLogKernel r R ζ = 2 * axialLogKernel r R 0 := by
    rw [axialLogKernel_eq_integral_axialLogIntegrand,
      axialLogKernel_eq_integral_axialLogIntegrand,
      axialLogKernel_eq_integral_axialLogIntegrand,
      ← intervalIntegral.integral_add hint_neg hint_pos,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ axialLogIntegrand_neg_add hR hr ζ φ
  linarith

/-- Even reflection symmetry of the four-corner alternating sum of `axialLogKernel` under midplane
reflection $[Z_1, Z_2] \mapsto [-Z_2, -Z_1]$, $Z \mapsto -Z$ for $0 \le R < R_1 \le R_2$. -/
theorem cornerAlternatingSum_axialLogKernel_reflect {R R₁ R₂ : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < R₁) (hR₁₂ : R₁ ≤ R₂) (Z₁ Z₂ Z : ℝ) :
    cornerAlternatingSum (fun r ζ ↦ axialLogKernel r R ζ) R₁ R₂ (-Z₂) (-Z₁) (-Z) =
      cornerAlternatingSum (fun r ζ ↦ axialLogKernel r R ζ) R₁ R₂ Z₁ Z₂ Z := by
  have hR₂ : R < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  have h1 : -Z₁ - -Z = -(Z₁ - Z) := by ring
  have h2 : -Z₂ - -Z = -(Z₂ - Z) := by ring
  simp only [cornerAlternatingSum_def, h1, h2,
    axialLogKernel_neg_eq hR hR₁, axialLogKernel_neg_eq hR hR₂]
  ring

/-- On-axis ($R = 0$) factorization of `radialLogIntegrand` as a $\varphi$-independent amplitude
times $\cos\varphi$. -/
theorem radialLogIntegrand_zero_obs (r ζ φ : ℝ) :
    radialLogIntegrand r 0 ζ φ = radialLogIntegrand r 0 ζ 0 * Real.cos φ := by
  simp only [radialLogIntegrand_def, radialLogArg_zero_obs, Real.cos_zero, mul_one]

/-- Identical vanishing of `radialLogKernel` on the symmetry axis $R = 0$. -/
@[simp, grind =]
theorem radialLogKernel_zero_obs (r ζ : ℝ) :
    radialLogKernel r 0 ζ = 0 := by
  have hcos : (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun φ _ ↦ Real.hasDerivAt_sin φ)
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
    rw [Real.sin_two_pi, Real.sin_zero, sub_self] at hftc
    exact hftc
  rw [radialLogKernel_def,
    intervalIntegral.integral_congr fun φ _ ↦ radialLogIntegrand_zero_obs r ζ φ,
    intervalIntegral.integral_const_mul, hcos, mul_zero]

/-- Azimuthal constancy of `axialLogIntegrand` on the symmetry axis $R = 0$. -/
theorem axialLogIntegrand_zero_obs (r ζ φ : ℝ) :
    axialLogIntegrand r 0 ζ φ = axialLogIntegrand r 0 ζ 0 := by
  simp only [axialLogIntegrand_def, axialLogArg_zero_obs]

/-- Closed-form evaluation of `axialLogKernel` on the symmetry axis $R = 0$ as $2\pi$ times its
constant integrand value at $\varphi = 0$. -/
theorem axialLogKernel_zero_obs (r ζ : ℝ) :
    axialLogKernel r 0 ζ = 2 * Real.pi * axialLogIntegrand r 0 ζ 0 := by
  rw [axialLogKernel_eq_integral_axialLogIntegrand]
  simp_rw [axialLogIntegrand_zero_obs, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Strict positivity of the on-axis ($R = 0$) four-corner alternating sum of `axialLogKernel` for
any non-degenerate turn cross section $0 < R_1 < R_2$, $Z_1 < Z_2$ and any axial height $Z$. -/
theorem cornerAlternatingSum_axialLogKernel_zero_pos {R₁ R₂ Z₁ Z₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hZ₁₂ : Z₁ < Z₂) (Z : ℝ) :
    0 < cornerAlternatingSum (fun r ζ ↦ axialLogKernel r 0 ζ) R₁ R₂ Z₁ Z₂ Z := by
  rw [← triple_integral_axialBiotSavartIntegrand_eq le_rfl hR₁ hR₁₂.le hZ₁₂.le Z]
  have hbs_smooth : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦ axialBiotSavartIntegrand p.2 0 p.1 z Z)
      ({p : ℝ × ℝ | |(0 : ℝ)| < p.2} ×ˢ [[Z₁, Z₂]]) := by
    change ContDiffOn ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦ axialBiotSavartIntegrand q.1.2 0 q.1.1 q.2 Z)
      ({p : ℝ × ℝ | |(0 : ℝ)| < p.2} ×ˢ [[Z₁, Z₂]])
    simp_rw [axialBiotSavartIntegrand_def]
    refine ContDiffOn.div (by fun_prop) (contDiffOn_chordDist_cube_box 0 Z₁ Z₂ Z) fun q hq ↦ ?_
    exact pow_ne_zero 3 (chordDist_pos_of_abs_lt hq.1 q.1.1 (Z - q.2)).ne'
  have hopen : IsOpen {p : ℝ × ℝ | |(0 : ℝ)| < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hparam_z : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ ∫ z in Z₁..Z₂, axialBiotSavartIntegrand p.2 0 p.1 z Z)
      {p : ℝ × ℝ | |(0 : ℝ)| < p.2} :=
    hbs_smooth.parametric_intervalIntegral (μ := volume) (n := 1) hopen
  have hparam_rz : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun φ : ℝ ↦ ∫ r in R₁..R₂, ∫ z in Z₁..Z₂, axialBiotSavartIntegrand r 0 φ z Z) := by
    have hsub : (univ : Set ℝ) ×ˢ [[R₁, R₂]] ⊆ {p : ℝ × ℝ | |(0 : ℝ)| < p.2} := by
      intro p hp
      rw [uIcc_of_le hR₁₂.le] at hp
      simpa using lt_of_lt_of_le hR₁ hp.2.1
    have h1 : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
        (Function.uncurry fun (φ : ℝ) (r : ℝ) ↦
          ∫ z in Z₁..Z₂, axialBiotSavartIntegrand r 0 φ z Z)
        ((univ : Set ℝ) ×ˢ [[R₁, R₂]]) :=
      hparam_z.mono hsub
    exact contDiffOn_univ.mp <|
      h1.parametric_intervalIntegral (μ := volume) (n := 1) isOpen_univ
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hparam_rz.continuous.intervalIntegrable 0 (2 * Real.pi)) (fun φ _ ↦ ?_) Real.two_pi_pos
  have hcont_r : ContinuousOn
      (fun r : ℝ ↦ ∫ z in Z₁..Z₂, axialBiotSavartIntegrand r 0 φ z Z) (Icc R₁ R₂) := by
    have hmap : Continuous (fun r : ℝ ↦ (φ, r)) := by fun_prop
    refine hparam_z.continuousOn.comp hmap.continuousOn fun r hr ↦ ?_
    simpa using lt_of_lt_of_le hR₁ hr.1
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hcont_r.intervalIntegrable_of_Icc hR₁₂.le) (fun r hr ↦ ?_) hR₁₂
  have hr_pos : 0 < r := lt_trans hR₁ hr.1
  have hcd_z : Continuous (fun z : ℝ ↦ chordDist r 0 φ (Z - z)) :=
    continuous_chordDist_comp continuous_const continuous_const continuous_const
      (continuous_const.sub continuous_id)
  have hcont_z : Continuous (fun z : ℝ ↦ axialBiotSavartIntegrand r 0 φ z Z) := by
    simp_rw [axialBiotSavartIntegrand_def]
    exact continuous_const.div (hcd_z.pow 3) fun _ ↦
      pow_ne_zero 3 (chordDist_pos (.inl ⟨hr_pos.le, le_rfl, hr_pos.ne'⟩)).ne'
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hcont_z.intervalIntegrable Z₁ Z₂) (fun z _ ↦ ?_) hZ₁₂
  rw [axialBiotSavartIntegrand_def, zero_mul, sub_zero]
  exact div_pos hr_pos (pow_pos (chordDist_pos (.inl ⟨hr_pos.le, le_rfl, hr_pos.ne'⟩)) 3)

end PaperLib.Magnetostatics
