module

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.NumericalAnalysis.LinearAlgebra.ScheduledJacobi
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Manteuffel Shifted Complex Ellipses and Chebyshev-Ellipse Polynomials

General theory of shifted elliptical spectral regions in `ℂ` and Manteuffel's (1977) shifted
Chebyshev-ellipse residual/amplification polynomials for nonsymmetric iterative linear solvers,
proved under standard Lean axioms:

1. **Shifted elliptical domains**: `Complex.shiftedClosedEllipse`, `Complex.shiftedOpenEllipse`,
   and `Complex.shiftedEllipseBoundary` defined without division-by-zero degeneracies at minor
   axis `b = 0`, together with quadratic inequalities for `a, b > 0`, relation to
   `Complex.bernsteinEllipse`, compactness, openness, closure, frontier inclusion, and
   trigonometric boundary parametrization.
2. **Manteuffel shifted Chebyshev-ellipse polynomials**: `Polynomial.manteuffelFocalDist`,
   `Polynomial.manteuffelEllipsePoly`, and `Polynomial.manteuffelWeight` parameterized by any
   ellipse center `x₀ : ℝ` and semi-axes `0 ≤ b < a` with `x₀ + a < 1`, establishing
   `P_M(1) = 1`, the unconditional maximum-modulus contraction bound
   `‖P_M(z)‖ ≤ T_M(a / f) / T_M((1 - x₀) / f) < 1` over `shiftedClosedEllipse x₀ a b` (and across
   the real interval `[x₀ - a, 1)`), and exact factorization into `M` positive nodal SRJ weights.

## Main declarations

- `Complex.shiftedClosedEllipse`, `Complex.shiftedOpenEllipse`, `Complex.shiftedEllipseBoundary`,
  `Complex.mem_shiftedClosedEllipse_iff_sq`, `Complex.mem_shiftedClosedEllipse_zero_minor`,
  `Complex.isCompact_shiftedClosedEllipse`, `Complex.isOpen_shiftedOpenEllipse`,
  `Complex.closure_shiftedOpenEllipse`, `Complex.frontier_shiftedOpenEllipse_subset`.
- `Polynomial.manteuffelFocalDist`, `Polynomial.manteuffelEllipsePoly`,
  `Polynomial.manteuffelEllipsePoly_eval_one`, `Polynomial.norm_eval_manteuffelEllipsePoly_le`,
  `Polynomial.manteuffel_ellipse_ratio_lt_one`,
  `Polynomial.norm_eval_manteuffelEllipsePoly_lt_one`,
  `Polynomial.abs_eval_manteuffelEllipsePoly_lt_one_of_mem_Ico`,
  `Polynomial.manteuffelWeight`, `Polynomial.manteuffelWeight_pos`,
  `Polynomial.manteuffelEllipsePoly_eq_srjAmplificationPoly`.
- `Polynomial.manteuffel_deg_one_witness`, `Polynomial.manteuffel_deg_two_witness`.

## References

* Mohammad Shafaet Islam, Qiqi Wang, *Scheduled Relaxation Jacobi schemes for non-elliptic
  partial differential equations*, arXiv:2112.06854 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial
open scoped Topology

/-! ### 1. Shifted Complex Elliptical Domains -/

namespace Complex

/-- Closed shifted elliptical domain centered at `(x₀, 0)` with horizontal semi-axis `a` and
vertical semi-axis `b`, defined without division by `b` so the degenerate interval `b = 0` is
handled seamlessly. -/
def shiftedClosedEllipse (x₀ a b : ℝ) : Set ℂ :=
  {z | ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v}

/-- Definitional expansion of `Complex.shiftedClosedEllipse`. -/
theorem shiftedClosedEllipse_def (x₀ a b : ℝ) :
    shiftedClosedEllipse x₀ a b =
      {z | ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v} := by rfl

@[simp, grind =]
theorem mem_shiftedClosedEllipse (x₀ a b : ℝ) (z : ℂ) :
    z ∈ shiftedClosedEllipse x₀ a b ↔
      ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v := by rfl

/-- Open shifted elliptical domain centered at `(x₀, 0)` with semi-axes `a, b`. -/
def shiftedOpenEllipse (x₀ a b : ℝ) : Set ℂ :=
  {z | ∃ u v : ℝ, u ^ 2 + v ^ 2 < 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v}

/-- Definitional expansion of `Complex.shiftedOpenEllipse`. -/
theorem shiftedOpenEllipse_def (x₀ a b : ℝ) :
    shiftedOpenEllipse x₀ a b =
      {z | ∃ u v : ℝ, u ^ 2 + v ^ 2 < 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v} := by rfl

@[simp, grind =]
theorem mem_shiftedOpenEllipse (x₀ a b : ℝ) (z : ℂ) :
    z ∈ shiftedOpenEllipse x₀ a b ↔
      ∃ u v : ℝ, u ^ 2 + v ^ 2 < 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v := by rfl

/-- Boundary of the shifted elliptical domain centered at `(x₀, 0)` with semi-axes `a, b`. -/
def shiftedEllipseBoundary (x₀ a b : ℝ) : Set ℂ :=
  {z | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v}

/-- Definitional expansion of `Complex.shiftedEllipseBoundary`. -/
theorem shiftedEllipseBoundary_def (x₀ a b : ℝ) :
    shiftedEllipseBoundary x₀ a b =
      {z | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v} := by rfl

@[simp, grind =]
theorem mem_shiftedEllipseBoundary (x₀ a b : ℝ) (z : ℂ) :
    z ∈ shiftedEllipseBoundary x₀ a b ↔
      ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ z.re = x₀ + a * u ∧ z.im = b * v := by rfl

/-- Standard quadratic characterization of `shiftedClosedEllipse` when `a > 0` and `b > 0`. -/
theorem mem_shiftedClosedEllipse_iff_sq {x₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    z ∈ shiftedClosedEllipse x₀ a b ↔ (z.re - x₀) ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨u, v, huv, hre, him⟩
    have hre' : z.re - x₀ = a * u := by linarith
    rw [hre', him, mul_pow, mul_pow, mul_div_cancel_left₀ _ (sq_pos_of_pos ha).ne',
      mul_div_cancel_left₀ _ (sq_pos_of_pos hb).ne']
    exact huv
  · intro hsq
    refine ⟨(z.re - x₀) / a, z.im / b, ?_, ?_, ?_⟩
    · rwa [div_pow, div_pow]
    · field_simp [ha.ne']; ring
    · field_simp [hb.ne']

/-- Standard quadratic characterization of `shiftedOpenEllipse` when `a > 0` and `b > 0`. -/
theorem mem_shiftedOpenEllipse_iff_sq {x₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    z ∈ shiftedOpenEllipse x₀ a b ↔ (z.re - x₀) ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 < 1 := by
  constructor
  · rintro ⟨u, v, huv, hre, him⟩
    have hre' : z.re - x₀ = a * u := by linarith
    rw [hre', him, mul_pow, mul_pow, mul_div_cancel_left₀ _ (sq_pos_of_pos ha).ne',
      mul_div_cancel_left₀ _ (sq_pos_of_pos hb).ne']
    exact huv
  · intro hsq
    refine ⟨(z.re - x₀) / a, z.im / b, ?_, ?_, ?_⟩
    · rwa [div_pow, div_pow]
    · field_simp [ha.ne']; ring
    · field_simp [hb.ne']

/-- Degenerate `b = 0` characterization: `shiftedClosedEllipse x₀ a 0` is the real interval
`[x₀ - a, x₀ + a]`. -/
theorem mem_shiftedClosedEllipse_zero_minor {x₀ a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    z ∈ shiftedClosedEllipse x₀ a 0 ↔ z.im = 0 ∧ |z.re - x₀| ≤ a := by
  constructor
  · rintro ⟨u, v, huv, hre, him⟩
    refine ⟨by simpa using him, ?_⟩
    have hu2 : u ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg v]
    have hu_abs : |u| ≤ 1 := (sq_le_sq.mp hu2).trans_eq (abs_of_nonneg zero_le_one)
    rw [show z.re - x₀ = a * u by linarith, abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha hu_abs
  · rintro ⟨him, hre⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · refine ⟨0, 0, by norm_num, ?_, by simpa using him⟩
      have : z.re - x₀ = 0 := abs_nonpos_iff.mp hre
      linarith
    · refine ⟨(z.re - x₀) / a, 0, ?_, ?_, by simpa using him⟩
      · rw [zero_pow two_ne_zero, add_zero, div_pow, div_le_one (sq_pos_of_pos ha_pos)]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      · field_simp [ha_pos.ne']; ring

/-- Connection to `Complex.bernsteinEllipse ρ` for `ρ > 1`. -/
theorem shiftedOpenEllipse_zero_eq_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    shiftedOpenEllipse 0 (bernsteinSemiMajor ρ) (bernsteinSemiMinor ρ) = bernsteinEllipse ρ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < ρ := (inv_lt_iff_one_lt_mul₀ hρ_pos).mpr (by nlinarith)
  ext z
  rw [mem_shiftedOpenEllipse_iff_sq (bernsteinSemiMajor_pos hρ_pos)
    (by rw [bernsteinSemiMinor_def]; linarith),
    mem_bernsteinEllipse_iff hρ, sub_zero, div_pow, div_pow]

/-- `shiftedOpenEllipse x₀ a b` is contained in `shiftedClosedEllipse x₀ a b`. -/
theorem shiftedOpenEllipse_subset_shiftedClosedEllipse (x₀ a b : ℝ) :
    shiftedOpenEllipse x₀ a b ⊆ shiftedClosedEllipse x₀ a b := by
  rintro z ⟨u, v, huv, hre, him⟩
  exact ⟨u, v, huv.le, hre, him⟩

/-- `shiftedEllipseBoundary x₀ a b` is contained in `shiftedClosedEllipse x₀ a b`. -/
theorem shiftedEllipseBoundary_subset_shiftedClosedEllipse (x₀ a b : ℝ) :
    shiftedEllipseBoundary x₀ a b ⊆ shiftedClosedEllipse x₀ a b := by
  rintro z ⟨u, v, huv, hre, him⟩
  exact ⟨u, v, huv.le, hre, him⟩

/-- Every `shiftedClosedEllipse x₀ a b` with `0 < a` and `0 < b` is closed. -/
theorem isClosed_shiftedClosedEllipse {x₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsClosed (shiftedClosedEllipse x₀ a b) := by
  have hEq : shiftedClosedEllipse x₀ a b =
      {z : ℂ | (z.re - x₀) ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 ≤ 1} :=
    Set.ext (mem_shiftedClosedEllipse_iff_sq ha hb)
  rw [hEq]
  exact isClosed_le (by fun_prop) continuous_const

/-- Every `shiftedOpenEllipse x₀ a b` is open when `a > 0` and `b > 0`. -/
theorem isOpen_shiftedOpenEllipse {x₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpen (shiftedOpenEllipse x₀ a b) := by
  have hEq : shiftedOpenEllipse x₀ a b =
      {z : ℂ | (z.re - x₀) ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 < 1} :=
    Set.ext (mem_shiftedOpenEllipse_iff_sq ha hb)
  rw [hEq]
  exact isOpen_lt (by fun_prop) continuous_const

/-- Every `shiftedClosedEllipse x₀ a b` with `0 ≤ a, 0 ≤ b` lies in `closedBall x₀ (a + b)`. -/
theorem shiftedClosedEllipse_subset_closedBall {x₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    shiftedClosedEllipse x₀ a b ⊆ Metric.closedBall (x₀ : ℂ) (a + b) := by
  rintro z ⟨u, v, huv, hre, him⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hu : |u| ≤ 1 :=
    (sq_le_sq.mp (show u ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg v])).trans_eq
      (abs_of_nonneg zero_le_one)
  have hv : |v| ≤ 1 :=
    (sq_le_sq.mp (show v ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg u])).trans_eq
      (abs_of_nonneg zero_le_one)
  have hdiff : z - (x₀ : ℂ) = ⟨a * u, b * v⟩ := Complex.ext (by simp; linarith) (by simp; linarith)
  calc
    ‖z - (x₀ : ℂ)‖ ≤ |(z - (x₀ : ℂ)).re| + |(z - (x₀ : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |a * u| + |b * v| := by rw [hdiff]
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = a + b := by ring

/-- Every `shiftedClosedEllipse x₀ a b` with `0 < a` and `0 < b` is compact. -/
theorem isCompact_shiftedClosedEllipse {x₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCompact (shiftedClosedEllipse x₀ a b) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (x₀ : ℂ) (a + b))
    (isClosed_shiftedClosedEllipse ha hb) (shiftedClosedEllipse_subset_closedBall ha.le hb.le)

/-- Closure of `shiftedOpenEllipse x₀ a b` equals `shiftedClosedEllipse x₀ a b`. -/
theorem closure_shiftedOpenEllipse {x₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    closure (shiftedOpenEllipse x₀ a b) = shiftedClosedEllipse x₀ a b := by
  refine Set.Subset.antisymm
    (closure_minimal (shiftedOpenEllipse_subset_shiftedClosedEllipse x₀ a b)
      (isClosed_shiftedClosedEllipse ha hb)) ?_
  intro z hz
  rw [mem_closure_iff_nhds]
  intro U hU
  have hlim : Tendsto (fun t : ℝ ↦ (x₀ : ℂ) + t • (z - (x₀ : ℂ))) (𝓝[<] (1 : ℝ))
      (𝓝 ((x₀ : ℂ) + (1 : ℝ) • (z - (x₀ : ℂ)))) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rw [one_smul, add_sub_cancel] at hlim
  obtain ⟨t, htU, ht0, ht1⟩ := ((hlim.eventually hU).and (Ico_mem_nhdsLT zero_lt_one)).exists
  refine ⟨(x₀ : ℂ) + t • (z - (x₀ : ℂ)), htU, ?_⟩
  rw [mem_shiftedOpenEllipse_iff_sq ha hb]
  have hsq : (z.re - x₀) ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 ≤ 1 :=
    (mem_shiftedClosedEllipse_iff_sq ha hb z).mp hz
  have hre : ((x₀ : ℂ) + t • (z - (x₀ : ℂ))).re - x₀ = t * (z.re - x₀) := by simp
  have him : ((x₀ : ℂ) + t • (z - (x₀ : ℂ))).im = t * z.im := by simp
  rw [hre, him, mul_pow, mul_pow, mul_div_assoc, mul_div_assoc, ← mul_add]
  exact (mul_le_of_le_one_right (sq_nonneg t) hsq).trans_lt (by nlinarith)

/-- Frontier of `shiftedOpenEllipse x₀ a b` lies inside `shiftedEllipseBoundary x₀ a b`. -/
theorem frontier_shiftedOpenEllipse_subset {x₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    frontier (shiftedOpenEllipse x₀ a b) ⊆ shiftedEllipseBoundary x₀ a b := by
  intro z hz
  rw [frontier, (isOpen_shiftedOpenEllipse ha hb).interior_eq, closure_shiftedOpenEllipse ha hb]
    at hz
  have hle := (mem_shiftedClosedEllipse_iff_sq ha hb z).mp hz.1
  have hnot := mt (mem_shiftedOpenEllipse_iff_sq ha hb z).mpr hz.2
  have heq : (z.re - x₀) ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 = 1 := le_antisymm hle (not_lt.mp hnot)
  refine ⟨(z.re - x₀) / a, z.im / b, ?_, ?_, ?_⟩
  · rwa [div_pow, div_pow]
  · field_simp [ha.ne']; ring
  · field_simp [hb.ne']

/-- Trigonometric parametrization of `shiftedEllipseBoundary x₀ a b`. -/
theorem exists_cos_sin_of_mem_shiftedEllipseBoundary {x₀ a b : ℝ} {z : ℂ}
    (hz : z ∈ shiftedEllipseBoundary x₀ a b) :
    ∃ θ : ℝ, z.re = x₀ + a * Real.cos θ ∧ z.im = b * Real.sin θ := by
  rcases hz with ⟨u, v, huv, hre, him⟩
  let w : ℂ := ⟨u, v⟩
  have hwn : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [w, sq] using huv
    exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp hsq
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; exact one_ne_zero)
  refine ⟨Complex.arg w, ?_, ?_⟩
  · rw [Complex.cos_arg hw0, hwn, div_one]; exact hre
  · rw [Complex.sin_arg, hwn, div_one]; exact him

end Complex

/-! ### 2. Manteuffel Shifted Chebyshev-Ellipse Polynomials and Nodal SRJ Weights -/

namespace Polynomial

section ManteuffelEllipse

/-- Focal half-distance $f(a, b) = \sqrt{a^2 - b^2}$ of an ellipse with semi-axes $a, b$. -/
noncomputable def manteuffelFocalDist (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 - b ^ 2)

/-- Definitional expansion of `Polynomial.manteuffelFocalDist`. -/
theorem manteuffelFocalDist_def (a b : ℝ) :
    manteuffelFocalDist a b = Real.sqrt (a ^ 2 - b ^ 2) := by rfl

@[simp, grind =]
theorem manteuffelFocalDist_zero_right {a : ℝ} (ha : 0 ≤ a) :
    manteuffelFocalDist a 0 = a := by
  simp [manteuffelFocalDist_def, Real.sqrt_sq ha]

/-- When `0 ≤ b` and `b < a`, the focal half-distance `manteuffelFocalDist a b` is strictly
positive and at most `a`. -/
theorem manteuffelFocalDist_pos {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    0 < manteuffelFocalDist a b :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem manteuffelFocalDist_le {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    manteuffelFocalDist a b ≤ a :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg b]⟩

/-- Manteuffel's (1977) shifted Chebyshev-ellipse polynomial
$P_M(X; x_0, a, b) = T_M((X - x_0)/f) / T_M((1 - x_0)/f)$ where $f = \sqrt{a^2 - b^2}$, normalized
so that $P_M(1; x_0, a, b) = 1$. -/
noncomputable def manteuffelEllipsePoly (M : ℕ) (x₀ a b : ℝ) : Polynomial ℝ :=
  let f := manteuffelFocalDist a b
  C (((Chebyshev.T ℝ M).eval ((1 - x₀) / f))⁻¹) *
    (Chebyshev.T ℝ M).comp (C f⁻¹ * (X - C x₀))

/-- Definitional expansion of `Polynomial.manteuffelEllipsePoly`. -/
theorem manteuffelEllipsePoly_def (M : ℕ) (x₀ a b : ℝ) :
    manteuffelEllipsePoly M x₀ a b =
      C (((Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b))⁻¹) *
        (Chebyshev.T ℝ M).comp (C (manteuffelFocalDist a b)⁻¹ * (X - C x₀)) := by rfl

private lemma one_le_semiMajor_div_focal {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    1 ≤ a / manteuffelFocalDist a b :=
  (one_le_div (manteuffelFocalDist_pos hb hba)).mpr (manteuffelFocalDist_le hb hba)

private lemma semiMajor_div_focal_lt_norm_arg {x₀ a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hx1 : x₀ + a < 1) :
    a / manteuffelFocalDist a b < (1 - x₀) / manteuffelFocalDist a b :=
  div_lt_div_of_pos_right (by linarith) (manteuffelFocalDist_pos hb hba)

/-- When `1 ≤ M`, `0 ≤ b < a`, and `x₀ + a < 1`, the normalization denominator
`T_M((1 - x₀) / f)` strictly exceeds `1`. -/
theorem one_lt_eval_T_manteuffel_arg {M : ℕ} (hM : 1 ≤ M) {x₀ a b : ℝ} (hb : 0 ≤ b)
    (hba : b < a) (hx1 : x₀ + a < 1) :
    1 < (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) :=
  Chebyshev.one_lt_eval_T_real (by omega : (M : ℤ) ≠ 0)
    ((one_le_semiMajor_div_focal hb hba).trans_lt (semiMajor_div_focal_lt_norm_arg hb hba hx1))

/-- Consistency normalization $P_M(1; x_0, a, b) = 1$. -/
@[simp, grind =]
theorem manteuffelEllipsePoly_eval_one {M : ℕ} (hM : 1 ≤ M) {x₀ a b : ℝ} (hb : 0 ≤ b)
    (hba : b < a) (hx1 : x₀ + a < 1) :
    (manteuffelEllipsePoly M x₀ a b).eval 1 = 1 := by
  have hT_pos : 0 < (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) :=
    lt_trans zero_lt_one (one_lt_eval_T_manteuffel_arg hM hb hba hx1)
  have harg_eq : (manteuffelFocalDist a b)⁻¹ * (1 - x₀) =
      (1 - x₀) / manteuffelFocalDist a b := by ring
  rw [manteuffelEllipsePoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_sub, eval_X,
    eval_C, harg_eq]
  exact inv_mul_cancel₀ hT_pos.ne'

private lemma sqrt_axes_add_sub {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (Real.sqrt ((a + b) / (a - b)) + (Real.sqrt ((a + b) / (a - b)))⁻¹) / 2 =
        a / manteuffelFocalDist a b ∧
      (Real.sqrt ((a + b) / (a - b)) - (Real.sqrt ((a + b) / (a - b)))⁻¹) / 2 =
        b / manteuffelFocalDist a b := by
  have hsub_pos : 0 < a - b := sub_pos.mpr hba
  have hadd_pos : 0 < a + b := by linarith
  have hs1 : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.mpr hadd_pos).ne'
  have hs2 : Real.sqrt (a - b) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hρ_div : Real.sqrt ((a + b) / (a - b)) = Real.sqrt (a + b) / Real.sqrt (a - b) :=
    Real.sqrt_div hadd_pos.le (a - b)
  have hprod : manteuffelFocalDist a b = Real.sqrt (a + b) * Real.sqrt (a - b) := by
    rw [manteuffelFocalDist_def, show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring,
      Real.sqrt_mul hadd_pos.le]
  constructor
  · rw [hρ_div, inv_div, hprod]
    field_simp [hs1, hs2]
    rw [Real.sq_sqrt hadd_pos.le, Real.sq_sqrt hsub_pos.le]; ring
  · rw [hρ_div, inv_div, hprod]
    field_simp [hs1, hs2]
    rw [Real.sq_sqrt hadd_pos.le, Real.sq_sqrt hsub_pos.le]; ring

private lemma joukowsky_manteuffel_param (x₀ : ℝ) {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (θ : ℝ) :
    let ρ := Real.sqrt ((a + b) / (a - b))
    (((x₀ : ℂ) +
      (manteuffelFocalDist a b : ℂ) * Complex.joukowsky ((ρ : ℂ) * Complex.exp (θ * Complex.I)))).re
        = x₀ + a * Real.cos θ ∧
    (((x₀ : ℂ) +
      (manteuffelFocalDist a b : ℂ) * Complex.joukowsky ((ρ : ℂ) * Complex.exp (θ * Complex.I)))).im
        = b * Real.sin θ := by
  intro ρ
  obtain ⟨hsum, hdiff⟩ := sqrt_axes_add_sub hb hba
  have hf_ne : manteuffelFocalDist a b ≠ 0 := (manteuffelFocalDist_pos hb.le hba).ne'
  let z := (ρ : ℂ) * Complex.exp (θ * Complex.I)
  have hj_eq : Complex.joukowsky z =
      (((ρ + ρ⁻¹) / 2 * Real.cos θ : ℝ) : ℂ) +
        (((ρ - ρ⁻¹) / 2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.joukowsky_def]
    have hinv_z : z⁻¹ = ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) := by
      dsimp [z]; rw [mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]
    have hexp1 : Complex.exp (θ * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp2 : Complex.exp (-(θ * Complex.I)) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      ring
    rw [hinv_z]; dsimp [z]; rw [hexp1, hexp2]; push_cast; ring
  have hre_j : (Complex.joukowsky z).re = (a / manteuffelFocalDist a b) * Real.cos θ := by
    rw [hj_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    dsimp [ρ]; rw [hsum]
  have him_j : (Complex.joukowsky z).im = (b / manteuffelFocalDist a b) * Real.sin θ := by
    rw [hj_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    dsimp [ρ]; rw [hdiff]
  constructor
  · change ((x₀ : ℂ) + (manteuffelFocalDist a b : ℂ) * Complex.joukowsky z).re = _
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, hre_j]
    field_simp [hf_ne]
  · change ((x₀ : ℂ) + (manteuffelFocalDist a b : ℂ) * Complex.joukowsky z).im = _
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, him_j]
    field_simp [hf_ne]

/-- **Manteuffel's complex Chebyshev-ellipse bound**: for `M ≥ 1`, `0 ≤ b < a`, `x₀ + a < 1`, and
every `z ∈ Complex.shiftedClosedEllipse x₀ a b`,
`‖P_M(z; x₀, a, b)‖ ≤ T_M(a / f) / T_M((1 - x₀) / f)`. -/
theorem norm_eval_manteuffelEllipsePoly_le {M : ℕ} (hM : 1 ≤ M) {x₀ a b : ℝ} (hb : 0 ≤ b)
    (hba : b < a) (hx1 : x₀ + a < 1) {z : ℂ}
    (hz : z ∈ Complex.shiftedClosedEllipse x₀ a b) :
    ‖((manteuffelEllipsePoly M x₀ a b).map Complex.ofRealHom).eval z‖ ≤
      (Chebyshev.T ℝ M).eval (a / manteuffelFocalDist a b) /
        (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hb hba
  have hT_den_pos : 0 < (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) :=
    lt_trans zero_lt_one (one_lt_eval_T_manteuffel_arg hM hb hba hx1)
  let P : Polynomial ℂ := (manteuffelEllipsePoly M x₀ a b).map Complex.ofRealHom
  have hP_eval : ∀ w : ℂ, P.eval w =
      ((((Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b))⁻¹ : ℝ) : ℂ) *
        (Chebyshev.T ℂ M).eval ((w - (x₀ : ℂ)) / (manteuffelFocalDist a b : ℂ)) := by
    intro w
    dsimp [P]
    rw [manteuffelEllipsePoly_def, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Chebyshev.map_T, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_sub,
      eval_X, eval_C]
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_inv]
    congr 2; ring
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [Complex.mem_shiftedClosedEllipse_zero_minor ha_pos.le] at hz
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl hz.1
    have hf_eq : manteuffelFocalDist a 0 = a := manteuffelFocalDist_zero_right ha_pos.le
    have harg_le : |(z.re - x₀) / manteuffelFocalDist a 0| ≤ 1 := by
      rw [hf_eq, abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
      exact hz.2
    have hT_le : |(Chebyshev.T ℝ M).eval ((z.re - x₀) / manteuffelFocalDist a 0)| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one M harg_le
    have hargC : (z - (x₀ : ℂ)) / (manteuffelFocalDist a 0 : ℂ) =
        (((z.re - x₀) / manteuffelFocalDist a 0 : ℝ) : ℂ) := by
      rw [hz_real]; push_cast; rfl
    rw [show P.eval z = _ from hP_eval z, hargC]
    have hTC : (Chebyshev.T ℂ M).eval (((z.re - x₀) / manteuffelFocalDist a 0 : ℝ) : ℂ) =
        (((Chebyshev.T ℝ M).eval ((z.re - x₀) / manteuffelFocalDist a 0) : ℝ) : ℂ) := by
      rw [← Chebyshev.map_T Complex.ofRealHom, ← Complex.ofRealHom_eq_coe,
        Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
    rw [hTC, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (inv_pos.mpr hT_den_pos)]
    have hnum0 : (Chebyshev.T ℝ M).eval (a / manteuffelFocalDist a 0) = 1 := by
      rw [hf_eq, div_self ha_pos.ne']; simp
    rw [hnum0]
    simpa [one_div] using mul_le_mul_of_nonneg_left hT_le (inv_nonneg.mpr hT_den_pos.le)
  · have hbound_frontier : ∀ w ∈ frontier (Complex.shiftedOpenEllipse x₀ a b),
        ‖P.eval w‖ ≤ (Chebyshev.T ℝ M).eval (a / manteuffelFocalDist a b) /
          (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) := by
      intro w hw
      obtain ⟨θ, hre, him⟩ := Complex.exists_cos_sin_of_mem_shiftedEllipseBoundary
        (Complex.frontier_shiftedOpenEllipse_subset ha_pos hb_pos hw)
      let ρ := Real.sqrt ((a + b) / (a - b))
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      let ζ : ℂ := (ρ : ℂ) * Complex.exp (θ * Complex.I)
      have hζ_ne : ζ ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (Complex.exp_ne_zero _)
      have hζ_norm : ‖ζ‖ = ρ := by simp [ζ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
      have hparam := joukowsky_manteuffel_param x₀ hb_pos hba θ
      have hw_eq : w = (x₀ : ℂ) + (manteuffelFocalDist a b : ℂ) * Complex.joukowsky ζ :=
        Complex.ext (hre.trans hparam.1.symm) (him.trans hparam.2.symm)
      have hf_ne : (manteuffelFocalDist a b : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (manteuffelFocalDist_pos hb_pos.le hba).ne'
      have harg_w : (w - (x₀ : ℂ)) / (manteuffelFocalDist a b : ℂ) = Complex.joukowsky ζ := by
        rw [hw_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ hf_ne]
      rw [hP_eval w, harg_w, Complex.eval_chebyshevT_joukowsky hζ_ne (M : ℤ)]
      have hnorm_sum : ‖(ζ ^ (M : ℤ) + ζ ^ (-(M : ℤ))) / 2‖ ≤
          (ρ ^ (M : ℤ) + ρ ^ (-(M : ℤ))) / 2 := by
        rw [Complex.norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) zero_le_two
        rw [norm_zpow, norm_zpow, hζ_norm]
      have hT_num_eq : (Chebyshev.T ℝ M).eval (a / manteuffelFocalDist a b) =
          (ρ ^ (M : ℤ) + ρ ^ (-(M : ℤ))) / 2 := by
        obtain ⟨hsum, _⟩ := sqrt_axes_add_sub hb_pos hba
        have hρ_re : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
        have hJC : Complex.joukowsky (ρ : ℂ) =
            Complex.ofRealHom (a / manteuffelFocalDist a b) := by
          rw [Complex.joukowsky_def, Complex.ofRealHom_eq_coe]
          dsimp [ρ]; rw [← hsum]; push_cast; rfl
        have heval := Complex.eval_chebyshevT_joukowsky hρ_re (M : ℤ)
        rw [hJC, ← Chebyshev.map_T Complex.ofRealHom, Polynomial.eval_map_apply,
          Complex.ofRealHom_eq_coe] at heval
        have hrhs : ((ρ : ℂ) ^ (M : ℤ) + (ρ : ℂ) ^ (-(M : ℤ))) / 2 =
            (((ρ ^ (M : ℤ) + ρ ^ (-(M : ℤ))) / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hrhs] at heval
        exact Complex.ofReal_injective heval
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_den_pos),
        hT_num_eq, div_eq_inv_mul ((ρ ^ (M : ℤ) + ρ ^ (-(M : ℤ))) / 2)]
      exact mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hT_den_pos.le)
    rw [← Complex.closure_shiftedOpenEllipse ha_pos hb_pos] at hz
    have hK_bdd : Bornology.IsBounded (Complex.shiftedOpenEllipse x₀ a b) :=
      (Complex.isCompact_shiftedClosedEllipse ha_pos hb_pos).isBounded.subset
        (Complex.shiftedOpenEllipse_subset_shiftedClosedEllipse _ _ _)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hK_bdd P.differentiable.diffContOnCl
      hbound_frontier hz

/-- **Strict contraction `< 1` of Manteuffel's Chebyshev-ellipse bound** whenever `1 ≤ M`,
`0 ≤ b < a`, and `x₀ + a < 1`. -/
theorem manteuffel_ellipse_ratio_lt_one {M : ℕ} (hM : 1 ≤ M) {x₀ a b : ℝ} (hb : 0 ≤ b)
    (hba : b < a) (hx1 : x₀ + a < 1) :
    (Chebyshev.T ℝ M).eval (a / manteuffelFocalDist a b) /
      (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) < 1 := by
  have h1 : 1 ≤ a / manteuffelFocalDist a b := one_le_semiMajor_div_focal hb hba
  have h2 : a / manteuffelFocalDist a b < (1 - x₀) / manteuffelFocalDist a b :=
    semiMajor_div_focal_lt_norm_arg hb hba hx1
  have hden_pos : 0 < (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) :=
    lt_trans zero_lt_one (one_lt_eval_T_manteuffel_arg hM hb hba hx1)
  rw [div_lt_one hden_pos]
  let α := Real.arcosh (a / manteuffelFocalDist a b)
  let β := Real.arcosh ((1 - x₀) / manteuffelFocalDist a b)
  have hα_nn : 0 ≤ α := Real.arcosh_nonneg h1
  have hα_lt_β : α < β :=
    (Real.arcosh_lt_arcosh (zero_lt_one.trans_le h1) (zero_lt_one.trans_le (h1.trans h2.le))).mpr h2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMa_nn : 0 ≤ (M : ℝ) * α := mul_nonneg hM_pos.le hα_nn
  have hMa_lt : (M : ℝ) * α < (M : ℝ) * β := mul_lt_mul_of_pos_left hα_lt_β hM_pos
  calc
    (Chebyshev.T ℝ M).eval (a / manteuffelFocalDist a b)
      = Real.cosh ((M : ℝ) * α) := by
          rw [← Real.cosh_arcosh h1, Chebyshev.T_real_cosh, Int.cast_natCast]
    _ < Real.cosh ((M : ℝ) * β) := Real.cosh_strictMonoOn hMa_nn (hMa_nn.trans hMa_lt.le) hMa_lt
    _ = (Chebyshev.T ℝ M).eval ((1 - x₀) / manteuffelFocalDist a b) := by
          rw [← Real.cosh_arcosh (h1.trans h2.le), Chebyshev.T_real_cosh, Int.cast_natCast]

/-- Strict `< 1` attenuation of `manteuffelEllipsePoly M x₀ a b` on `shiftedClosedEllipse x₀ a b`.
-/
theorem norm_eval_manteuffelEllipsePoly_lt_one {M : ℕ} (hM : 1 ≤ M) {x₀ a b : ℝ} (hb : 0 ≤ b)
    (hba : b < a) (hx1 : x₀ + a < 1) {z : ℂ}
    (hz : z ∈ Complex.shiftedClosedEllipse x₀ a b) :
    ‖((manteuffelEllipsePoly M x₀ a b).map Complex.ofRealHom).eval z‖ < 1 :=
  (norm_eval_manteuffelEllipsePoly_le hM hb hba hx1 hz).trans_lt
    (manteuffel_ellipse_ratio_lt_one hM hb hba hx1)

/-- Extended real contraction bound: `|(manteuffelEllipsePoly M x₀ a b).eval x| < 1` across the
entire half-open interval `[x₀ - a, 1)`, including `[x₀ + a, 1)` between the right ellipse vertex
and `1`. -/
theorem abs_eval_manteuffelEllipsePoly_lt_one_of_mem_Ico {M : ℕ} (hM : 1 ≤ M) {x₀ a b x : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (hx1 : x₀ + a < 1) (hx_lo : x₀ - a ≤ x) (hx_hi : x < 1) :
    |(manteuffelEllipsePoly M x₀ a b).eval x| < 1 := by
  have ha_pos : 0 < a := lt_of_le_of_lt hb hba
  by_cases hle : x ≤ x₀ + a
  · have hz : (x : ℂ) ∈ Complex.shiftedClosedEllipse x₀ a b := by
      refine ⟨(x - x₀) / a, 0, ?_, ?_, by simp⟩
      · rw [zero_pow two_ne_zero, add_zero, div_pow, div_le_one (sq_pos_of_pos ha_pos)]
        have habs : |x - x₀| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      · simp only [Complex.ofReal_re]; field_simp [ha_pos.ne']; ring
    have hnorm := norm_eval_manteuffelEllipsePoly_lt_one hM hb hba hx1 hz
    have hmap : ((manteuffelEllipsePoly M x₀ a b).map Complex.ofRealHom).eval (x : ℂ) =
        (((manteuffelEllipsePoly M x₀ a b).eval x : ℝ) : ℂ) := by
      rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
    rwa [hmap, Complex.norm_real, Real.norm_eq_abs] at hnorm
  · push Not at hle
    let f := manteuffelFocalDist a b
    have hf_pos : 0 < f := manteuffelFocalDist_pos hb hba
    have h1_lt_arg : 1 < (x - x₀) / f :=
      lt_of_le_of_lt (one_le_semiMajor_div_focal hb hba)
        (div_lt_div_of_pos_right (by linarith) hf_pos)
    have harg_lt : (x - x₀) / f < (1 - x₀) / f :=
      div_lt_div_of_pos_right (by linarith) hf_pos
    have hT_num_pos : 0 < (Chebyshev.T ℝ M).eval ((x - x₀) / f) :=
      lt_trans zero_lt_one (Chebyshev.one_lt_eval_T_real (by omega : (M : ℤ) ≠ 0) h1_lt_arg)
    have hT_den_pos : 0 < (Chebyshev.T ℝ M).eval ((1 - x₀) / f) :=
      lt_trans zero_lt_one (one_lt_eval_T_manteuffel_arg hM hb hba hx1)
    let α := Real.arcosh ((x - x₀) / f)
    let β := Real.arcosh ((1 - x₀) / f)
    have hα_lt : α < β :=
      (Real.arcosh_lt_arcosh (zero_lt_one.trans h1_lt_arg)
        (zero_lt_one.trans (h1_lt_arg.trans harg_lt))).mpr harg_lt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hT_lt : (Chebyshev.T ℝ M).eval ((x - x₀) / f) <
        (Chebyshev.T ℝ M).eval ((1 - x₀) / f) := by
      calc
        (Chebyshev.T ℝ M).eval ((x - x₀) / f)
          = Real.cosh ((M : ℝ) * α) := by
              rw [← Real.cosh_arcosh h1_lt_arg.le, Chebyshev.T_real_cosh, Int.cast_natCast]
        _ < Real.cosh ((M : ℝ) * β) :=
              Real.cosh_strictMonoOn (mul_nonneg hM_pos.le (Real.arcosh_nonneg h1_lt_arg.le))
                (mul_nonneg hM_pos.le (Real.arcosh_nonneg (h1_lt_arg.trans harg_lt).le))
                (mul_lt_mul_of_pos_left hα_lt hM_pos)
        _ = (Chebyshev.T ℝ M).eval ((1 - x₀) / f) := by
              rw [← Real.cosh_arcosh (h1_lt_arg.trans harg_lt).le, Chebyshev.T_real_cosh,
                Int.cast_natCast]
    have heval : (manteuffelEllipsePoly M x₀ a b).eval x =
        (Chebyshev.T ℝ M).eval ((x - x₀) / f) / (Chebyshev.T ℝ M).eval ((1 - x₀) / f) := by
      dsimp [f]
      rw [manteuffelEllipsePoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_sub,
        eval_X, eval_C, show (manteuffelFocalDist a b)⁻¹ * (x - x₀) =
          (x - x₀) / manteuffelFocalDist a b by ring]
      ring
    rw [heval, abs_div, abs_of_pos hT_num_pos, abs_of_pos hT_den_pos, div_lt_one hT_den_pos]
    exact hT_lt

/-- Manteuffel's $k$-th nodal SRJ relaxation weight
$\omega_k = (1 - (x_0 + \sqrt{a^2 - b^2} \cos((2k+1)\pi / (2M))))^{-1}$. -/
noncomputable def manteuffelWeight (M : ℕ) (x₀ a b : ℝ) (k : ℕ) : ℝ :=
  (1 - (x₀ +
    manteuffelFocalDist a b * Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))))⁻¹

/-- Definitional expansion of `Polynomial.manteuffelWeight`. -/
theorem manteuffelWeight_def (M : ℕ) (x₀ a b : ℝ) (k : ℕ) :
    manteuffelWeight M x₀ a b k =
      (1 - (x₀ +
        manteuffelFocalDist a b * Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))))⁻¹ := by
  rfl

/-- Every Manteuffel nodal weight is strictly positive, and exceeds `1 / 2` whenever `k < M` and
`-1 ≤ x₀ - a`. -/
theorem manteuffelWeight_pos (M : ℕ) {x₀ a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hx1 : x₀ + a < 1) (k : ℕ) :
    0 < manteuffelWeight M x₀ a b k := by
  let θ := (2 * (k : ℝ) + 1) * Real.pi / (2 * (M : ℝ))
  have hf_pos : 0 < manteuffelFocalDist a b := manteuffelFocalDist_pos hb hba
  have hf_le : manteuffelFocalDist a b ≤ a := manteuffelFocalDist_le hb hba
  have hprod : manteuffelFocalDist a b * Real.cos θ ≤ a :=
    (mul_le_of_le_one_right hf_pos.le (Real.cos_le_one θ)).trans hf_le
  rw [manteuffelWeight_def]
  exact inv_pos.mpr (by linarith)

theorem half_lt_manteuffelWeight {M : ℕ} (hM : 1 ≤ M) {x₀ a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hx_lo : -1 ≤ x₀ - a) (hx1 : x₀ + a < 1) {k : ℕ} (hk : k < M) :
    1 / 2 < manteuffelWeight M x₀ a b k := by
  let θ := (2 * (k : ℝ) + 1) * Real.pi / (2 * (M : ℝ))
  let r := x₀ + manteuffelFocalDist a b * Real.cos θ
  have hf_pos : 0 < manteuffelFocalDist a b := manteuffelFocalDist_pos hb hba
  have hf_le : manteuffelFocalDist a b ≤ a := manteuffelFocalDist_le hb hba
  have hr_lt_one : r < 1 := by
    have hprod : manteuffelFocalDist a b * Real.cos θ ≤ a :=
      (mul_le_of_le_one_right hf_pos.le (Real.cos_le_one θ)).trans hf_le
    dsimp [r]; linarith
  have hθ_pos : 0 < θ :=
    div_pos (mul_pos (by positivity) Real.pi_pos) (mul_pos two_pos (Nat.cast_pos.mpr hM))
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (mul_pos two_pos (Nat.cast_pos.mpr hM))]
    have hk1 : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    nlinarith [Real.pi_pos]
  have hcos_gt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hθ_pos.le, hθ_lt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hθ_lt_pi
  have hr_gt : -1 < r := by
    have hprod1 : -manteuffelFocalDist a b < manteuffelFocalDist a b * Real.cos θ := by
      have := mul_lt_mul_of_pos_left hcos_gt hf_pos; linarith
    dsimp [r]; linarith
  rw [manteuffelWeight_def, one_div]
  change (2 : ℝ)⁻¹ < (1 - r)⁻¹
  exact inv_strictAnti₀ (by linarith) (by linarith)

/-- Exact nodal product factorization: `manteuffelEllipsePoly M x₀ a b` equals the SRJ
amplification polynomial of `List.ofFn (fun k : Fin M ↦ manteuffelWeight M x₀ a b k.1)`. -/
theorem manteuffelEllipsePoly_eq_srjAmplificationPoly {M : ℕ} (hM : 1 ≤ M) {x₀ a b : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (hx1 : x₀ + a < 1) :
    manteuffelEllipsePoly M x₀ a b =
      srjAmplificationPoly (List.ofFn fun k : Fin M ↦ manteuffelWeight M x₀ a b k.val) := by
  let f := manteuffelFocalDist a b
  let P : Polynomial ℝ := manteuffelEllipsePoly M x₀ a b
  let ws : List ℝ := List.ofFn fun k : Fin M ↦ manteuffelWeight M x₀ a b k.val
  let Q : Polynomial ℝ := srjAmplificationPoly ws
  have hT_pos : 0 < (Chebyshev.T ℝ M).eval ((1 - x₀) / f) :=
    lt_trans zero_lt_one (one_lt_eval_T_manteuffel_arg hM hb hba hx1)
  have hf_pos : 0 < f := manteuffelFocalDist_pos hb hba
  have hP_deg : P.natDegree = M := by
    have hlin : (C f⁻¹ * (X - C x₀)).natDegree = 1 := by
      rw [natDegree_C_mul (inv_ne_zero hf_pos.ne'), natDegree_sub_C, natDegree_X]
    dsimp [P]
    rw [manteuffelEllipsePoly_def, natDegree_C_mul (inv_ne_zero hT_pos.ne'), natDegree_comp,
      Chebyshev.natDegree_T ℝ M, Int.natAbs_natCast, hlin, mul_one]
  have hQ_deg : Q.natDegree ≤ M := by simpa [Q, ws] using natDegree_srjAmplificationPoly_le ws
  have hdiff_deg : (P - Q).natDegree ≤ M := (natDegree_sub_le P Q).trans (max_le hP_deg.le hQ_deg)
  have hdiff_one : (P - Q).eval 1 = 0 := by
    rw [eval_sub, manteuffelEllipsePoly_eval_one hM hb hba hx1, srjAmplificationPoly_eval_one ws,
      sub_self]
  let z : Fin M → ℝ := fun k ↦
    x₀ + f * Real.cos ((2 * (k.val : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))
  have hP_root : ∀ k : Fin M, P.eval (z k) = 0 := fun k ↦ by
    dsimp [P]
    rw [manteuffelEllipsePoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_sub, eval_X,
      eval_C]
    have harg : (manteuffelFocalDist a b)⁻¹ * (z k - x₀) =
        Real.cos ((2 * (k.val : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) := by
      dsimp [z, f]; rw [add_sub_cancel_left, inv_mul_cancel_left₀ hf_pos.ne']
    rw [harg, Chebyshev.T_real_cos]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((M : ℤ) : ℝ) * ((2 * (k.val : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) =
        (k.val : ℝ) * Real.pi + Real.pi / 2 := by push_cast; field_simp [hM_ne]
    rw [hmul, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]
  have hQ_root : ∀ k : Fin M, Q.eval (z k) = 0 := fun k ↦ by
    dsimp [Q]; rw [srjAmplificationPoly_eval]
    refine List.prod_eq_zero (List.mem_map.mpr ⟨manteuffelWeight M x₀ a b k.val, ?_, ?_⟩)
    · simp only [ws, List.mem_ofFn]; exact ⟨k, rfl⟩
    · have hw_pos : 0 < manteuffelWeight M x₀ a b k.val :=
        manteuffelWeight_pos M hb hba hx1 k.val
      have hden_ne : 1 - z k ≠ 0 := fun h0 ↦ by
        have hw0 : manteuffelWeight M x₀ a b k.val = 0 := by
            change (1 - z k)⁻¹ = 0; rw [h0, inv_zero]
        linarith
      change (1 - (1 - z k)⁻¹) + (1 - z k)⁻¹ * z k = 0
      field_simp [hden_ne]; ring
  have hz_inj : Function.Injective z := by
    have hnodup := (Finset.range M).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup M)
    intro k l hkl
    have hcos : Real.cos ((2 * (k.val : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) =
        Real.cos ((2 * (l.val : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) :=
      mul_left_cancel₀ hf_pos.ne' (by dsimp [z] at hkl; linarith)
    exact Fin.ext (hnodup (Finset.mem_range.mpr k.isLt) (Finset.mem_range.mpr l.isLt) hcos)
  have hz_lt_one : ∀ k : Fin M, z k < 1 := fun k ↦ by
    have hw := manteuffelWeight_pos M hb hba hx1 k.val
    change (1 - z k)⁻¹ > 0 at hw
    linarith [inv_pos.mp hw]
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := insert 1 (Finset.univ.image z)
  have h1_not_mem : (1 : ℝ) ∉ Finset.univ.image z := by
    rintro hmem; rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩; linarith [hz_lt_one k]
  have hS_card : S.card = M + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_mem, Finset.card_image_of_injective _ hz_inj,
      Finset.card_fin]
  have hS_sub : S.val ⊆ (P - Q).roots := fun r hr ↦ by
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot]
    rcases Finset.mem_insert.mp (Finset.mem_val.mp hr) with rfl | hr_img
    · exact hdiff_one
    · rcases Finset.mem_image.mp hr_img with ⟨k, _, rfl⟩
      rw [eval_sub, hP_root k, hQ_root k, sub_self]
  have hle := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
  have : M + 1 ≤ M :=
    hS_card.symm.le.trans (hle.trans ((Polynomial.card_roots' (P - Q)).trans hdiff_deg))
  omega

end ManteuffelEllipse

/-! ### 3. Concrete Base-Case and Sharpness Witnesses -/

/-- Degree-1 witness on `shiftedClosedEllipse 0 (1 / 2) (3 / 10)`: `manteuffelEllipsePoly 1` is
independent of `b` (`X` itself, weight `1`), bounded by `1 / 2 < 1` across the ellipse, whereas at
the boundary point `1` (`x₀ + a = 1` violated) `P_1(1) = 1`. -/
theorem manteuffel_deg_one_witness :
    manteuffelWeight 1 0 (1 / 2) (3 / 10) 0 = 1 ∧
      (∀ z ∈ Complex.shiftedClosedEllipse 0 (1 / 2) (3 / 10),
        ‖((manteuffelEllipsePoly 1 0 (1 / 2) (3 / 10)).map Complex.ofRealHom).eval z‖ ≤ 1 / 2) ∧
      (manteuffelEllipsePoly 1 0 (1 / 2) (3 / 10)).eval 1 = 1 := by
  refine ⟨?_, ?_, manteuffelEllipsePoly_eval_one le_rfl (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [manteuffelWeight_def]
    push_cast
    have hcos : Real.cos ((2 * 0 + 1) * Real.pi / (2 * 1)) = 0 := by
      rw [show (2 * 0 + 1) * Real.pi / (2 * 1) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    rw [hcos]; norm_num
  · intro z hz
    have hle := norm_eval_manteuffelEllipsePoly_le (M := 1) le_rfl (by norm_num) (by norm_num)
      (by norm_num) hz
    have hT1 : Chebyshev.T ℝ ((1 : ℕ) : ℤ) = X := Chebyshev.T_one ℝ
    have hf : manteuffelFocalDist (1 / 2) (3 / 10) = 2 / 5 := by
      rw [manteuffelFocalDist_def, show (1 / 2 : ℝ) ^ 2 - (3 / 10) ^ 2 = (2 / 5 : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    rw [hT1, eval_X, eval_X, hf] at hle
    exact hle.trans_eq (by norm_num)

/-- Degree-2 non-degenerate complex ellipse witness on `shiftedClosedEllipse 0 (5 / 8) (3 / 8)`
(`f = 1 / 2`): every point in the closed complex ellipse is attenuated by at most `17 / 56 < 1`. -/
theorem manteuffel_deg_two_witness :
    manteuffelFocalDist (5 / 8) (3 / 8) = 1 / 2 ∧
      ∀ z ∈ Complex.shiftedClosedEllipse 0 (5 / 8) (3 / 8),
        ‖((manteuffelEllipsePoly 2 0 (5 / 8) (3 / 8)).map Complex.ofRealHom).eval z‖ ≤ 17 / 56 := by
  have hf : manteuffelFocalDist (5 / 8) (3 / 8) = 1 / 2 := by
    rw [manteuffelFocalDist_def, show (5 / 8 : ℝ) ^ 2 - (3 / 8) ^ 2 = (1 / 2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hf, fun z hz ↦ ?_⟩
  have hle := norm_eval_manteuffelEllipsePoly_le (M := 2) (by decide) (by norm_num) (by norm_num)
    (by norm_num) hz
  have hT2 : Chebyshev.T ℝ ((2 : ℕ) : ℤ) = Chebyshev.T ℝ 2 := rfl
  rw [hT2, Chebyshev.T_two, hf] at hle
  refine hle.trans_eq ?_
  simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]
  norm_num

end Polynomial

end
