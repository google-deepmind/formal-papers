/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HolomorphicSemigroup.KoenigsClassification
public import PaperLib.Dynamics.HolomorphicSemigroup.SectorArguments
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Density
public import TauCeti.Analysis.Complex.Pick.Nevanlinna

/-!
# Horodisks and Semigroups of Finite Shift

This module develops the theory of horodisks in the unit disk, semigroups of finite and infinite
shift, basepoint invariance, the parabolic positive-hyperbolic-step consequence, and full-angle
inscribed sectors. The logarithmic total speed theorem and concrete witnesses are proved in
`PaperLib.Dynamics.HolomorphicSemigroup.FiniteShiftSpeed`.

## Main definitions

* `Complex.horodisk τ R`: the open horodisk
  `{z ∈ Metric.ball (0 : ℂ) 1 | ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R}` tangent to the unit circle at
  `τ`.
* `Complex.IsFiniteShiftSemigroup φ`: `φ` is a non-elliptic holomorphic semigroup for which some
  orbit `t ↦ φ t z` (`t ≥ 0`) never intersects some horodisk `horodisk (denjoyWolffPt φ) R`
  (`R > 0`).
* `Complex.IsInfiniteShiftSemigroup φ`: `φ` is a non-elliptic holomorphic semigroup for which every
  orbit intersects every horodisk centered at `denjoyWolffPt φ`.

## Main theorems

* `Complex.IsFiniteShiftSemigroup.forall_exists_horodisk_disjoint`: basepoint invariance of finite
  shift.
* `Complex.IsFiniteShiftSemigroup.isParabolicPHS`: every finite-shift semigroup is parabolic of
  positive hyperbolic step.
* `Complex.IsFiniteShiftSemigroup.exists_translate_openAngleSector_subset_of_bddBelow`,
  `Complex.IsFiniteShiftSemigroup.innerArg_eq_pi`, and
  `Complex.IsFiniteShiftSemigroup.outerArg_eq_pi`: if `φ` is of finite shift with
  `BddBelow (koenigsImRange (koenigsDomain φ))`, then `koenigsDomain φ` contains translates of
  every sector `openAngleSector 0 θ` (`θ ∈ (0, π)`), and `innerArg = outerArg = π`.

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Rates of convergence for
  holomorphic semigroups of finite shift*, arXiv:2403.06883 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology Complex MeasureTheory

namespace Complex

/-! ### Section 1: Horodisks and Finite / Infinite Shift -/

section HorodiskAndShift

/-- The open **horodisk** `horodisk τ R` centered at `τ ∈ ℂ` (typically `‖τ‖ = 1`) of Euclidean
parameter `R > 0`, defined by the Julia quotient `‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R` inside the
unit disk `Metric.ball (0 : ℂ) 1`. -/
@[expose] def horodisk (τ : ℂ) (R : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R}

/-- Definitional formula for `Complex.horodisk`. -/
theorem horodisk_def (τ : ℂ) (R : ℝ) :
    horodisk τ R = {z ∈ ball (0 : ℂ) 1 | ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R} := rfl

/-- Membership characterization for `Complex.horodisk`. -/
@[simp, grind =]
theorem mem_horodisk_iff {τ z : ℂ} {R : ℝ} :
    z ∈ horodisk τ R ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R := Iff.rfl

/-- Every horodisk is a subset of the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem horodisk_subset_ball (τ : ℂ) (R : ℝ) : horodisk τ R ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

/-- Monotonicity of `Complex.horodisk` in its parameter `R`. -/
theorem horodisk_mono {τ : ℂ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    horodisk τ R₁ ⊆ horodisk τ R₂ := fun _ hz ↦
  ⟨hz.1, hz.2.trans_le hR⟩

/-- **Cayley half-plane characterization of horodisks**: for `‖τ‖ = 1` and `z ∈ ball 0 1`,
`((τ + z) / (τ - z)).re = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2`. -/
theorem re_cayley_eq_div_norm_sq {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ((τ + z) / (τ - z)).re = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, hτ] at hz_lt; exact lt_irrefl 1 hz_lt
  have hns_pos : 0 < Complex.normSq (τ - z) := Complex.normSq_pos.mpr hden
  have hmul : ((τ + z) / (τ - z)).re * Complex.normSq (τ - z) = 1 - ‖z‖ ^ 2 := by
    have h1 : (τ + z) / (τ - z) * (Complex.normSq (τ - z) : ℂ) =
        (τ + z) * starRingEnd ℂ (τ - z) := by
      rw [← Complex.mul_conj (τ - z), ← mul_assoc]; field_simp [hden]
    have hre1 := congrArg Complex.re h1
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre1
    rw [hre1]
    have hτ2 : τ.re * τ.re + τ.im * τ.im = 1 := by
      have := congrArg (· ^ 2) hτ
      simpa [Complex.sq_norm, normSq_apply] using this
    rw [Complex.sq_norm]
    simp only [add_re, add_im, map_sub, conj_re, conj_im, sub_re, sub_im, normSq_apply]
    nlinarith [hτ2]
  have hmul' : ((τ + z) / (τ - z)).re * ‖τ - z‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
    rwa [← Complex.normSq_eq_norm_sq]
  have hden2 : ‖τ - z‖ ^ 2 ≠ 0 := by
    rw [← Complex.normSq_eq_norm_sq]; exact hns_pos.ne'
  exact eq_div_of_mul_eq hden2 hmul'

/-- For `‖τ‖ = 1`, `R > 0`, and `z ∈ ball 0 1`, `z ∈ horodisk τ R` if and only if
`R⁻¹ < ((τ + z) / (τ - z)).re`. -/
theorem mem_horodisk_iff_inv_lt_re_cayley {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ ball (0 : ℂ) 1)
    {R : ℝ} (hR : 0 < R) :
    z ∈ horodisk τ R ↔ R⁻¹ < ((τ + z) / (τ - z)).re := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hτz : 0 < ‖τ - z‖ ^ 2 := by
    have hne : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, hτ] at hz_lt; exact lt_irrefl 1 hz_lt
    positivity
  rw [mem_horodisk_iff, re_cayley_eq_div_norm_sq hτ hz, and_iff_right hz,
    div_lt_iff₀ h1z, lt_div_iff₀ hτz, inv_mul_lt_iff₀ hR, mul_comm R]

/-- Negated form of `mem_horodisk_iff_inv_lt_re_cayley`. -/
theorem notMem_horodisk_iff_re_cayley_le {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ ball (0 : ℂ) 1)
    {R : ℝ} (hR : 0 < R) :
    z ∉ horodisk τ R ↔ ((τ + z) / (τ - z)).re ≤ R⁻¹ := by
  rw [mem_horodisk_iff_inv_lt_re_cayley hτ hz hR, not_lt]

/-- Cayley formula for `Real.cosh (2 * hyperbolicDist z w)`. -/
theorem cosh_two_mul_hyperbolicDist_eq_cayley {τ z w : ℂ} (hτ : ‖τ‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Real.cosh (2 * TauCeti.hyperbolicDist z w) =
      1 + ‖(τ + w) / (τ - w) - (τ + z) / (τ - z)‖ ^ 2 /
        (2 * (((τ + z) / (τ - z)).re * ((τ + w) / (τ - w)).re)) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hτz : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, hτ] at hz_lt; exact lt_irrefl 1 hz_lt
  have hτw : τ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, hτ] at hw_lt; exact lt_irrefl 1 hw_lt
  set u : ℂ := (τ + z) / (τ - z)
  set v : ℂ := (τ + w) / (τ - w)
  have huv_sub : v - u = 2 * τ * (w - z) / ((τ - w) * (τ - z)) := by
    dsimp [u, v]; field_simp [hτw, hτz]; ring
  have hnorm_uv : ‖v - u‖ ^ 2 = 4 * ‖w - z‖ ^ 2 / (‖τ - w‖ ^ 2 * ‖τ - z‖ ^ 2) := by
    rw [huv_sub, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hτ, mul_one]
    ring
  have hprod_re : u.re * v.re = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / (‖τ - z‖ ^ 2 * ‖τ - w‖ ^ 2) := by
    rw [re_cayley_eq_div_norm_sq hτ hz, re_cayley_eq_div_norm_sq hτ hw]
    ring
  have hratio : ‖v - u‖ ^ 2 / (2 * (u.re * v.re)) =
      2 * ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
    have hzw : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
    have hden_ne : ‖τ - w‖ ^ 2 * ‖τ - z‖ ^ 2 ≠ 0 := by positivity
    rw [hnorm_uv, hprod_re, hzw]
    field_simp [hden_ne, h1z.ne', h1w.ne']
    ring
  rw [hratio, Real.cosh_two_mul, Real.cosh_sq, TauCeti.sinh_hyperbolicDist hz_lt hw_lt,
    div_pow, Real.sq_sqrt (mul_pos h1z h1w).le]
  ring

/-- **Hyperbolic Harnack inequality for the Cayley real part**: for `‖τ‖ = 1` and
`z, w ∈ ball 0 1`,
`((τ + w) / (τ - w)).re ≤ exp (2 * hyperbolicDist z w) * ((τ + z) / (τ - z)).re`. -/
theorem re_cayley_le_exp_two_mul_hyperbolicDist {τ z w : ℂ} (hτ : ‖τ‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ((τ + w) / (τ - w)).re ≤
      Real.exp (2 * TauCeti.hyperbolicDist z w) * ((τ + z) / (τ - z)).re := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hτz : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, hτ] at hz_lt; exact lt_irrefl 1 hz_lt
  have hτw : τ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, hτ] at hw_lt; exact lt_irrefl 1 hw_lt
  set u : ℂ := (τ + z) / (τ - z)
  set v : ℂ := (τ + w) / (τ - w)
  have hu_re : 0 < u.re := by rw [re_cayley_eq_div_norm_sq hτ hz]; positivity
  have hv_re : 0 < v.re := by rw [re_cayley_eq_div_norm_sq hτ hw]; positivity
  have hcosh := cosh_two_mul_hyperbolicDist_eq_cayley hτ hz hw
  have hre_sq : (v.re - u.re) ^ 2 ≤ ‖v - u‖ ^ 2 := by
    have h1 : |v.re - u.re| ≤ ‖v - u‖ := by
      simpa only [sub_re] using Complex.abs_re_le_norm (v - u)
    nlinarith [sq_abs (v.re - u.re), abs_nonneg (v.re - u.re), norm_nonneg (v - u)]
  have hhalf : (v.re / u.re + u.re / v.re) / 2 ≤ Real.cosh (2 * TauCeti.hyperbolicDist z w) := by
    rw [hcosh]
    have hdiff : (v.re / u.re + u.re / v.re) / 2 = 1 + (v.re - u.re) ^ 2 / (2 * (u.re * v.re)) := by
      field_simp [hu_re.ne', hv_re.ne']; ring
    rw [hdiff]
    gcongr
  set E := Real.exp (2 * TauCeti.hyperbolicDist z w)
  have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg z w))
  have hE_pos : 0 < E := Real.exp_pos _
  have hcosh_E : Real.cosh (2 * TauCeti.hyperbolicDist z w) = (E + E⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  rw [hcosh_E] at hhalf
  set r := v.re / u.re
  have hr_pos : 0 < r := div_pos hv_re hu_re
  have hr_inv : u.re / v.re = r⁻¹ := by dsimp [r]; rw [inv_div]
  have hquad : r + r⁻¹ ≤ E + E⁻¹ := by linarith
  have hfac : (r - E) * (r - E⁻¹) ≤ 0 := by
    have h1 : (r - E) * (r - E⁻¹) = r * (r + r⁻¹ - (E + E⁻¹)) := by
      field_simp [hr_pos.ne', hE_pos.ne']; ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos hr_pos.le (by linarith)
  have hr_le : r ≤ E := by
    by_contra hgt; push Not at hgt
    have h1 : 0 < r - E := by linarith
    have h2 : E⁻¹ ≤ E := by rw [inv_le_iff_one_le_mul₀ hE_pos]; nlinarith
    have h3 : 0 < r - E⁻¹ := by linarith
    nlinarith [mul_pos h1 h3]
  exact (div_le_iff₀ hu_re).mp hr_le

/-- A non-elliptic holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1` is of **finite shift**
(`IsFiniteShiftSemigroup φ`) if some orbit `t ↦ φ t z` (`t ≥ 0`) avoids some horodisk
`horodisk (denjoyWolffPt φ) R` (`R > 0`). -/
@[expose] def IsFiniteShiftSemigroup (φ : ℝ → ℂ → ℂ) : Prop :=
  IsNonEllipticSemigroup φ ∧
    ∃ z ∈ ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 ≤ t → φ t z ∉ horodisk (denjoyWolffPt φ) R

/-- Definitional formula for `Complex.IsFiniteShiftSemigroup`. -/
theorem isFiniteShiftSemigroup_def (φ : ℝ → ℂ → ℂ) :
    IsFiniteShiftSemigroup φ ↔
      IsNonEllipticSemigroup φ ∧
        ∃ z ∈ ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧
          ∀ t : ℝ, 0 ≤ t → φ t z ∉ horodisk (denjoyWolffPt φ) R := Iff.rfl

/-- Characterization of `Complex.IsFiniteShiftSemigroup`. -/
@[simp, grind =]
theorem isFiniteShiftSemigroup_iff {φ : ℝ → ℂ → ℂ} :
    IsFiniteShiftSemigroup φ ↔
      IsNonEllipticSemigroup φ ∧
        ∃ z ∈ ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧
          ∀ t : ℝ, 0 ≤ t → φ t z ∉ horodisk (denjoyWolffPt φ) R := Iff.rfl

/-- A non-elliptic holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1` is of **infinite shift**
(`IsInfiniteShiftSemigroup φ`) if every orbit intersects every horodisk centered at
`denjoyWolffPt φ`. -/
@[expose] def IsInfiniteShiftSemigroup (φ : ℝ → ℂ → ℂ) : Prop :=
  IsNonEllipticSemigroup φ ∧
    ∀ z ∈ ball (0 : ℂ) 1, ∀ R : ℝ, 0 < R → ∃ t : ℝ, 0 ≤ t ∧ φ t z ∈ horodisk (denjoyWolffPt φ) R

/-- Definitional formula for `Complex.IsInfiniteShiftSemigroup`. -/
theorem isInfiniteShiftSemigroup_def (φ : ℝ → ℂ → ℂ) :
    IsInfiniteShiftSemigroup φ ↔
      IsNonEllipticSemigroup φ ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ R : ℝ, 0 < R →
          ∃ t : ℝ, 0 ≤ t ∧ φ t z ∈ horodisk (denjoyWolffPt φ) R := Iff.rfl

/-- Characterization of `Complex.IsInfiniteShiftSemigroup`. -/
@[simp, grind =]
theorem isInfiniteShiftSemigroup_iff {φ : ℝ → ℂ → ℂ} :
    IsInfiniteShiftSemigroup φ ↔
      IsNonEllipticSemigroup φ ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ R : ℝ, 0 < R →
          ∃ t : ℝ, 0 ≤ t ∧ φ t z ∈ horodisk (denjoyWolffPt φ) R := Iff.rfl

/-- Every non-elliptic semigroup is either of finite shift or of infinite shift, and never both. -/
theorem IsNonEllipticSemigroup.finiteShift_or_infiniteShift {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    (IsFiniteShiftSemigroup φ ∨ IsInfiniteShiftSemigroup φ) ∧
      ¬ (IsFiniteShiftSemigroup φ ∧ IsInfiniteShiftSemigroup φ) := by
  by_cases h : ∃ z ∈ ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧
      ∀ t : ℝ, 0 ≤ t → φ t z ∉ horodisk (denjoyWolffPt φ) R
  · refine ⟨Or.inl ⟨hφ, h⟩, fun ⟨_, _, hinf⟩ ↦ ?_⟩
    obtain ⟨z, hz, R, hR, havoid⟩ := h
    obtain ⟨t, ht, hmem⟩ := hinf z hz R hR
    exact havoid t ht hmem
  · push Not at h
    refine ⟨Or.inr ⟨hφ, h⟩, fun ⟨⟨_, z, hz, R, hR, havoid⟩, _⟩ ↦ ?_⟩
    obtain ⟨t, ht, hmem⟩ := h z hz R hR
    exact havoid t ht hmem

/-- **Basepoint invariance of finite shift**: if `φ` is of finite shift, then for every
`z ∈ ball 0 1`, there exists `R > 0` such that `φ t z ∉ horodisk (denjoyWolffPt φ) R`
for all `t ≥ 0`. -/
theorem IsFiniteShiftSemigroup.forall_exists_horodisk_disjoint {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 ≤ t → φ t z ∉ horodisk (denjoyWolffPt φ) R := by
  obtain ⟨hne, z₀, hz₀, R₀, hR₀, havoid⟩ := hφ
  have hsemi := hne.isHolomorphicSemigroup
  obtain ⟨hτ, _, _, _⟩ := hne.denjoyWolffPt_spec
  set C := Real.exp (2 * TauCeti.hyperbolicDist z₀ z)
  have hC_pos : 0 < C := Real.exp_pos _
  refine ⟨R₀ / C, div_pos hR₀ hC_pos, fun t ht ↦ ?_⟩
  rw [notMem_horodisk_iff_re_cayley_le hτ (hsemi.mapsTo ht hz) (div_pos hR₀ hC_pos)]
  have hle0 : ((denjoyWolffPt φ + φ t z₀) / (denjoyWolffPt φ - φ t z₀)).re ≤ R₀⁻¹ :=
    (notMem_horodisk_iff_re_cayley_le hτ (hsemi.mapsTo ht hz₀) hR₀).mp (havoid t ht)
  have hharn := re_cayley_le_exp_two_mul_hyperbolicDist hτ
    (hsemi.mapsTo ht hz₀) (hsemi.mapsTo ht hz)
  have hsp : TauCeti.hyperbolicDist (φ t z₀) (φ t z) ≤ TauCeti.hyperbolicDist z₀ z :=
    TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn ht) (hsemi.mapsTo ht) hz₀ hz
  have hexp_le : Real.exp (2 * TauCeti.hyperbolicDist (φ t z₀) (φ t z)) ≤ C :=
    Real.exp_le_exp.mpr (by linarith)
  have hpos0 : 0 ≤ ((denjoyWolffPt φ + φ t z₀) / (denjoyWolffPt φ - φ t z₀)).re := by
    rw [re_cayley_eq_div_norm_sq hτ (hsemi.mapsTo ht hz₀)]
    have hlt := mem_ball_zero_iff.mp (hsemi.mapsTo ht hz₀)
    have h1 : 0 ≤ 1 - ‖φ t z₀‖ ^ 2 := by nlinarith [norm_nonneg (φ t z₀)]
    positivity
  calc ((denjoyWolffPt φ + φ t z) / (denjoyWolffPt φ - φ t z)).re
      ≤ Real.exp (2 * TauCeti.hyperbolicDist (φ t z₀) (φ t z)) *
          ((denjoyWolffPt φ + φ t z₀) / (denjoyWolffPt φ - φ t z₀)).re := hharn
    _ ≤ C * R₀⁻¹ := mul_le_mul hexp_le hle0 hpos0 hC_pos.le
    _ = (R₀ / C)⁻¹ := by field_simp [hR₀.ne', hC_pos.ne']

/-- Every finite-shift semigroup has bounded Cayley real part along every orbit. -/
theorem IsFiniteShiftSemigroup.bddAbove_re_cayley_orbit {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
      ((denjoyWolffPt φ + φ t z) / (denjoyWolffPt φ - φ t z)).re ≤ M := by
  obtain ⟨R, hR, havoid⟩ := hφ.forall_exists_horodisk_disjoint hz
  obtain ⟨hτ, _, _, _⟩ := hφ.1.denjoyWolffPt_spec
  exact ⟨R⁻¹, inv_pos.mpr hR, fun t ht ↦
    (notMem_horodisk_iff_re_cayley_le hτ (hφ.1.isHolomorphicSemigroup.mapsTo ht hz) hR).mp
      (havoid t ht)⟩

/-- Every finite-shift semigroup is parabolic (`spectralValue φ = 0`). -/
theorem IsFiniteShiftSemigroup.isParabolicSemigroup {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) : IsParabolicSemigroup φ := by
  refine ⟨hφ.1, ?_⟩
  have hsemi := hφ.1.isHolomorphicSemigroup
  obtain ⟨hτ, _, _, _⟩ := hφ.1.denjoyWolffPt_spec
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨M, hM, hbd⟩ := hφ.bddAbove_re_cayley_orbit h0_ball
  by_contra hne0
  have hμ_pos : 0 < spectralValue φ := lt_of_le_of_ne (spectralValue_nonneg φ) (Ne.symm hne0)
  set t : ℝ := (Real.log (M + 1)) / spectralValue φ + 1
  have ht_pos : 0 < t := by
    have hlog : 0 < Real.log (M + 1) := Real.log_pos (by linarith)
    positivity
  obtain ⟨hang, _⟩ := hφ.1.hasAngularDerivAt_denjoyWolffPt ht_pos.le
  have hj := julia_lemma_of_hasAngularDerivAt (hsemi.differentiableOn ht_pos.le)
    (hsemi.mapsTo ht_pos.le) hang 0 h0_ball
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), sub_zero, hτ, norm_zero] at hj
  simp only [one_pow, zero_pow two_ne_zero, sub_zero, div_one, mul_one] at hj
  have hre_ge : Real.exp (spectralValue φ * t) ≤
      ((denjoyWolffPt φ + φ t 0) / (denjoyWolffPt φ - φ t 0)).re := by
    rw [re_cayley_eq_div_norm_sq hτ (hsemi.mapsTo ht_pos.le h0_ball)]
    have hlt := mem_ball_zero_iff.mp (hsemi.mapsTo ht_pos.le h0_ball)
    have h1 : 0 < 1 - ‖φ t 0‖ ^ 2 := by nlinarith [norm_nonneg (φ t 0)]
    have hden : 0 < ‖denjoyWolffPt φ - φ t 0‖ ^ 2 := by
      have hne : denjoyWolffPt φ - φ t 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [← h, hτ] at hlt; exact lt_irrefl 1 hlt
      positivity
    rw [le_div_iff₀ hden]
    have hj' := (div_le_iff₀ h1).mp hj
    have hexp : Real.exp (spectralValue φ * t) * Real.exp (-spectralValue φ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (spectralValue φ * t) * ‖denjoyWolffPt φ - φ t 0‖ ^ 2
        ≤ Real.exp (spectralValue φ * t) *
            (Real.exp (-spectralValue φ * t) * (1 - ‖φ t 0‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hj' (Real.exp_nonneg _)
      _ = 1 - ‖φ t 0‖ ^ 2 := by rw [← mul_assoc, hexp, one_mul]
  have hbig : M + 1 < Real.exp (spectralValue φ * t) := by
    have hmul : spectralValue φ * t = Real.log (M + 1) + spectralValue φ := by
      dsimp [t]; field_simp [hμ_pos.ne']
    rw [hmul, Real.exp_add, Real.exp_log (by linarith)]
    have h1 : 1 < Real.exp (spectralValue φ) := Real.one_lt_exp_iff.mpr hμ_pos
    nlinarith
  linarith [hbd t ht_pos.le]

end HorodiskAndShift

/-! ### Section 2: Asymptotic Horocycle Function, PHS, and Full Inner Argument -/

section FiniteShiftGeometry

private lemma max_principle_circleAverage_im {u v : ℝ} (huv : u < v) {d : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Icc u v)) (hdu : d u = 0) (hdv : d v = 0)
    (hd_mean : ∀ y ∈ Ioo u v, ∀ r : ℝ, 0 < r → Icc (y - r) (y + r) ⊆ Icc u v →
      Real.circleAverage (fun ζ : ℂ ↦ d ζ.im) ((y : ℂ) * I) r = d y) :
    ∀ y ∈ Icc u v, d y ≤ 0 := by
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv.le) hd_cont
  by_contra hnot; push Not at hnot; obtain ⟨y₁, hy₁, hy₁_pos⟩ := hnot
  have hM_pos : 0 < d y₀ := hy₁_pos.trans_le (hmax hy₁)
  set M := d y₀
  let S : Set ℝ := {y ∈ Icc u v | d y = M}
  have hS_ne : S.Nonempty := ⟨y₀, hy₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨v, fun y hy ↦ hy.1.2⟩
  set yStar := sSup S
  have hS_closed : IsClosed S := by
    have hcl : IsClosed {y : Icc u v | d y = M} :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hd_cont) continuous_const
    have hS_eq : S = Subtype.val '' {y : Icc u v | d y = M} := by ext y; simp [S, and_comm]
    rw [hS_eq]
    have : CompactSpace (Icc u v) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (hcl.isCompact.image continuous_subtypeVal).isClosed
  have hyStar_mem : yStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hyStar_ne_u : yStar ≠ u := fun h ↦ by have := hyStar_mem.2; rw [h, hdu] at this; linarith
  have hyStar_ne_v : yStar ≠ v := fun h ↦ by have := hyStar_mem.2; rw [h, hdv] at this; linarith
  have hyStar_Ioo : yStar ∈ Ioo u v :=
    ⟨lt_of_le_of_ne hyStar_mem.1.1 hyStar_ne_u.symm, lt_of_le_of_ne hyStar_mem.1.2 hyStar_ne_v⟩
  set r : ℝ := min (yStar - u) (v - yStar) / 2
  have hr_pos : 0 < r := by dsimp [r]; have := hyStar_Ioo.1; have := hyStar_Ioo.2; positivity
  have hr_sub : Icc (yStar - r) (yStar + r) ⊆ Icc u v := fun y hy ↦ by
    have h1 : yStar - r ≤ y := hy.1; have h2 : y ≤ yStar + r := hy.2
    have hmin1 : min (yStar - u) (v - yStar) ≤ yStar - u := min_le_left _ _
    have hmin2 : min (yStar - u) (v - yStar) ≤ v - yStar := min_le_right _ _
    have hr_def : r = min (yStar - u) (v - yStar) / 2 := rfl
    have hu_lt : u < yStar := hyStar_Ioo.1; have hv_gt : yStar < v := hyStar_Ioo.2
    exact ⟨by linarith, by linarith⟩
  have havg := hd_mean yStar hyStar_Ioo r hr_pos hr_sub
  rw [hyStar_mem.2] at havg
  have hstrict : d (yStar + r * Real.sin (Real.pi / 2)) < M := by
    have hpt : yStar + r * Real.sin (Real.pi / 2) ∈ Icc u v :=
      hr_sub ⟨by rw [Real.sin_pi_div_two]; linarith, by rw [Real.sin_pi_div_two]; linarith⟩
    have hle := hmax hpt
    have hne : d (yStar + r * Real.sin (Real.pi / 2)) ≠ M := fun heq ↦ by
      have hle_sup := le_csSup hS_bdd ⟨hpt, heq⟩
      rw [Real.sin_pi_div_two, mul_one] at hle_sup; linarith
    exact lt_of_le_of_ne hle hne
  let hfun : ℝ → ℝ := fun θ ↦ M - d (yStar + r * Real.sin θ)
  have hhfun_cont : ContinuousOn hfun (Icc 0 (2 * Real.pi)) :=
    continuousOn_const.sub (hd_cont.comp
      (continuous_const.add (continuous_const.mul Real.continuous_sin)).continuousOn
      fun θ _ ↦ hr_sub ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩)
  have hhfun_nn : ∀ θ ∈ Ioc 0 (2 * Real.pi), 0 ≤ hfun θ := fun θ _ ↦ by
    have hpt : yStar + r * Real.sin θ ∈ Icc u v := hr_sub
      ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩
    exact sub_nonneg.mpr (hmax hpt)
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), hfun θ := by
    refine intervalIntegral.integral_pos (by positivity) hhfun_cont hhfun_nn
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    dsimp [hfun]; linarith
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), hfun θ = 0 := by
    have hrew : (fun θ : ℝ ↦ d (circleMap ((yStar : ℂ) * I) r θ).im) =
        fun θ : ℝ ↦ d (yStar + r * Real.sin θ) := by
      ext θ; congr 1
      simp only [circleMap, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; ring
    rw [Real.circleAverage_def, hrew] at havg
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    have hint_d : ∫ θ in (0 : ℝ)..(2 * Real.pi), d (yStar + r * Real.sin θ) =
        2 * Real.pi * M := by rw [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h2pi] at havg; linarith
    have hd_sin_cont : ContinuousOn (fun θ : ℝ ↦ d (yStar + r * Real.sin θ))
        (Icc 0 (2 * Real.pi)) :=
      hd_cont.comp (continuous_const.add (continuous_const.mul Real.continuous_sin)).continuousOn
        fun θ _ ↦ hr_sub ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩
    have hint_sub : ∫ θ in (0 : ℝ)..(2 * Real.pi), hfun θ =
        (∫ _ in (0 : ℝ)..(2 * Real.pi), M) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), d (yStar + r * Real.sin θ) :=
      intervalIntegral.integral_sub intervalIntegrable_const
        (hd_sin_cont.intervalIntegrable_of_Icc (by positivity))
    rw [hint_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint_d, sub_self]
  linarith

/-- **Harmonic affine rigidity**: if `g : ℝ → ℝ` is continuous on an open preconnected set
`Iset ⊆ ℝ` and `ζ ↦ g ζ.im` satisfies the circle-mean-value property on every closed disk
projected inside `Iset`, then `g` is affine on `Iset`. -/
private lemma affine_of_circleAverage_eq_of_depends_on_im {g : ℝ → ℝ} {Iset : Set ℝ}
    (hIo : IsOpen Iset) (hIconn : IsPreconnected Iset) (hg_cont : ContinuousOn g Iset)
    (hmean : ∀ y ∈ Iset, ∀ r : ℝ, 0 < r → Icc (y - r) (y + r) ⊆ Iset →
      Real.circleAverage (fun ζ : ℂ ↦ g ζ.im) ((y : ℂ) * I) r = g y) :
    ∃ a b : ℝ, ∀ y ∈ Iset, g y = a * y + b := by
  have hloc : ∀ {u v : ℝ}, u < v → Icc u v ⊆ Iset →
      ∀ y ∈ Icc u v, g y = g u + (g v - g u) / (v - u) * (y - u) := by
    intro u v huv huv_sub
    let ℓ : ℝ → ℝ := fun y ↦ g u + (g v - g u) / (v - u) * (y - u)
    have hℓ_mean : ∀ y r : ℝ, Real.circleAverage (fun ζ : ℂ ↦ ℓ ζ.im) ((y : ℂ) * I) r = ℓ y := by
      intro y r
      have h1 : (fun θ : ℝ ↦ ℓ (circleMap ((y : ℂ) * I) r θ).im) =
          fun θ : ℝ ↦ ℓ y + ((g v - g u) / (v - u) * r) * Real.sin θ := by
        ext θ
        simp only [ℓ, circleMap, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
          exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        ring
      rw [Real.circleAverage_def, h1]
      have hint1 : IntervalIntegrable (fun _ : ℝ ↦ ℓ y) volume 0 (2 * Real.pi) :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun θ : ℝ ↦ ((g v - g u) / (v - u) * r) * Real.sin θ)
          volume 0 (2 * Real.pi) :=
        (Real.continuous_sin.const_mul _).intervalIntegrable _ _
      have hsin_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun t : ℝ ↦ -(Real.cos t)) (Real.sin x) x := fun x _ ↦ by
          have h1 := (Real.hasDerivAt_cos x).neg; rw [neg_neg] at h1; exact h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Real.continuous_sin.intervalIntegrable _ _)]
        simp [Real.cos_two_pi, Real.cos_zero]
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        hsin_int, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        smul_eq_mul]
      have h2pi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [h2pi]
    have hmean_sub : ∀ y ∈ Ioo u v, ∀ r : ℝ, 0 < r → Icc (y - r) (y + r) ⊆ Icc u v →
        Real.circleAverage (fun ζ : ℂ ↦ g ζ.im - ℓ ζ.im) ((y : ℂ) * I) r = g y - ℓ y := by
      intro y hy r hr hsub
      have hint_g : CircleIntegrable (fun ζ : ℂ ↦ g ζ.im) ((y : ℂ) * I) r := by
        refine (hg_cont.comp Complex.continuous_im.continuousOn fun ζ hζ ↦ ?_).circleIntegrable
          hr.le
        refine huv_sub (hsub ?_)
        rw [Metric.mem_sphere, dist_eq_norm] at hζ
        have hre_le := Complex.abs_im_le_norm (ζ - (y : ℂ) * I)
        simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
          add_zero] at hre_le
        rw [hζ, abs_le] at hre_le
        exact ⟨by linarith, by linarith⟩
      have hint_ℓ : CircleIntegrable (fun ζ : ℂ ↦ ℓ ζ.im) ((y : ℂ) * I) r := by
        have hcont : Continuous (fun ζ : ℂ ↦ ℓ ζ.im) :=
          (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).comp
            Complex.continuous_im
        exact hcont.continuousOn.circleIntegrable hr.le
      have hsub_eq :
          (fun ζ : ℂ ↦ g ζ.im - ℓ ζ.im) = (fun ζ ↦ g ζ.im) - (fun ζ ↦ ℓ ζ.im) := rfl
      rw [hsub_eq, Real.circleAverage_sub hint_g hint_ℓ, hmean y (huv_sub ⟨hy.1.le, hy.2.le⟩) r hr
        (hsub.trans huv_sub), hℓ_mean y r]
    have hcont_ℓ : ContinuousOn ℓ (Icc u v) :=
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hle : ∀ y ∈ Icc u v, g y - ℓ y ≤ 0 :=
      max_principle_circleAverage_im huv ((hg_cont.mono huv_sub).sub hcont_ℓ)
        (by dsimp [ℓ]; ring)
        (by dsimp [ℓ]; field_simp [sub_ne_zero.mpr huv.ne']; ring)
        hmean_sub
    have hge : ∀ y ∈ Icc u v, ℓ y - g y ≤ 0 :=
      max_principle_circleAverage_im huv (hcont_ℓ.sub (hg_cont.mono huv_sub))
        (by dsimp [ℓ]; ring)
        (by dsimp [ℓ]; field_simp [sub_ne_zero.mpr huv.ne']; ring)
        (fun y hy r hr hsub ↦ by
          have h1 := hmean_sub y hy r hr hsub
          have h2 : Real.circleAverage (fun ζ : ℂ ↦ ℓ ζ.im - g ζ.im) ((y : ℂ) * I) r =
              -Real.circleAverage (fun ζ : ℂ ↦ g ζ.im - ℓ ζ.im) ((y : ℂ) * I) r := by
            simp only [Real.circleAverage_def, ← intervalIntegral.integral_neg, ← smul_neg]
            congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
          rw [h2, h1]; ring)
    intro y hy
    linarith [hle y hy, hge y hy]
  by_cases hne : Iset.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIo y₀ hy₀
    have hIcc0 : Icc (y₀ - δ / 2) (y₀ + δ / 2) ⊆ Iset := fun y hy ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    set u₀ := y₀ - δ / 2
    set v₀ := y₀ + δ / 2
    have huv₀ : u₀ < v₀ := by dsimp [u₀, v₀]; linarith
    set a := (g v₀ - g u₀) / (v₀ - u₀)
    set b := g u₀ - a * u₀
    refine ⟨a, b, fun y hy ↦ ?_⟩
    have hord : Iset.OrdConnected := hIconn.ordConnected
    set u := min u₀ y
    set v := max v₀ y
    have huv : u < v := (min_le_left u₀ y).trans_lt (huv₀.trans_le (le_max_left v₀ y))
    have hu_mem : u ∈ Iset := by
      dsimp [u]
      rcases min_cases u₀ y with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hIcc0 ⟨le_rfl, huv₀.le⟩
      · rw [heq]; exact hy
    have hv_mem : v ∈ Iset := by
      dsimp [v]
      rcases max_cases v₀ y with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hIcc0 ⟨huv₀.le, le_rfl⟩
      · rw [heq]; exact hy
    have hsub : Icc u v ⊆ Iset := hord.out hu_mem hv_mem
    have haff := hloc huv hsub
    have hu₀_in : u₀ ∈ Icc u v := ⟨min_le_left u₀ y, huv₀.le.trans (le_max_left v₀ y)⟩
    have hv₀_in : v₀ ∈ Icc u v := ⟨(min_le_left u₀ y).trans huv₀.le, le_max_left v₀ y⟩
    have hy_in : y ∈ Icc u v := ⟨min_le_right u₀ y, le_max_right v₀ y⟩
    have h1 := haff u₀ hu₀_in
    have h2 := haff v₀ hv₀_in
    have h3 := haff y hy_in
    have ha_eq : a = (g v - g u) / (v - u) := by
      dsimp [a]
      have hdiff : g v₀ - g u₀ = (g v - g u) / (v - u) * (v₀ - u₀) := by linarith
      rw [hdiff, mul_div_cancel_right₀ _ (sub_ne_zero.mpr huv₀.ne')]
    have hb_eq : b = g u - (g v - g u) / (v - u) * u := by
      dsimp [b]; rw [ha_eq]; linarith
    rw [h3, ha_eq, hb_eq]; ring
  · refine ⟨0, 0, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩

private noncomputable def horocycleCayley (φ : ℝ → ℂ → ℂ) (ζ : ℂ) : ℝ :=
  ((denjoyWolffPt φ + Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) ζ) /
    (denjoyWolffPt φ - Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) ζ)).re

private noncomputable def horocycleLimit (φ : ℝ → ℂ → ℂ) (ζ : ℂ) : ℝ :=
  ⨆ n : ℕ, horocycleCayley φ (ζ + (n : ℂ))

private lemma invFunOn_koenigsMap_mem {φ : ℝ → ℂ → ℂ} (hφ : IsNonEllipticSemigroup φ)
    {ζ : ℂ} (hζ : ζ ∈ koenigsDomain φ) :
    Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) ζ ∈ ball (0 : ℂ) 1 := by
  obtain ⟨z, hz, rfl⟩ := hζ
  rwa [(isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1).2.1.leftInvOn_invFunOn hz]

private lemma invFunOn_koenigsMap_shift {φ : ℝ → ℂ → ℂ} (hφ : IsNonEllipticSemigroup φ)
    {ζ : ℂ} (hζ : ζ ∈ koenigsDomain φ) {t : ℝ} (ht : 0 ≤ t) :
    Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) (ζ + (t : ℂ)) =
      φ t (Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) ζ) := by
  obtain ⟨_, hh_inj, hh_conj⟩ := isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1
  obtain ⟨z, hz, rfl⟩ := hζ
  rw [hh_inj.leftInvOn_invFunOn hz, ← hh_conj t ht z hz,
    hh_inj.leftInvOn_invFunOn (hφ.isHolomorphicSemigroup.mapsTo ht hz)]

private lemma horocycleLimit_tendsto {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    {ζ : ℂ} (hζ : ζ ∈ koenigsDomain φ) :
    Tendsto (fun t : ℝ ↦ horocycleCayley φ (ζ + (t : ℂ))) atTop (𝓝 (horocycleLimit φ ζ)) := by
  have hne := hφ.1
  let hinv := Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1)
  have hU_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      horocycleCayley φ (ζ + s) ≤ horocycleCayley φ (ζ + t) := fun {s t} hs hst ↦ by
    dsimp [horocycleCayley]
    rw [invFunOn_koenigsMap_shift hne hζ hs, invFunOn_koenigsMap_shift hne hζ (hs.trans hst)]
    exact hne.re_cayley_denjoyWolffPt_mono (invFunOn_koenigsMap_mem hne hζ) hs hst
  have hU_nat_bdd : BddAbove (range fun n : ℕ ↦ horocycleCayley φ (ζ + (n : ℂ))) := by
    obtain ⟨M, _, hM⟩ := hφ.bddAbove_re_cayley_orbit (invFunOn_koenigsMap_mem hne hζ)
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [horocycleCayley]
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, invFunOn_koenigsMap_shift hne hζ (Nat.cast_nonneg n)]
    exact hM n (Nat.cast_nonneg n)
  have hnat_mono : Monotone (fun n : ℕ ↦ horocycleCayley φ (ζ + (n : ℂ))) := fun m n hmn ↦ by
    simpa using hU_mono (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)
  have hnat_lim := tendsto_atTop_ciSup hnat_mono hU_nat_bdd
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hnat_lim ε hε).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
  have hfloor_ge : N ≤ Nat.floor t := Nat.le_floor ht
  have hlo : horocycleCayley φ (ζ + ((Nat.floor t : ℕ) : ℂ)) ≤
      horocycleCayley φ (ζ + (t : ℂ)) := by
    simpa using hU_mono (Nat.cast_nonneg _)
      (Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have hhi : horocycleCayley φ (ζ + (t : ℂ)) ≤
      horocycleCayley φ (ζ + (((Nat.floor t + 1 : ℕ) : ℂ))) := by
    simpa using hU_mono (by linarith [Nat.cast_nonneg (α := ℝ) N]) (Nat.lt_floor_add_one t).le
  have hN1 := hN (Nat.floor t) hfloor_ge
  have hN2 := hN (Nat.floor t + 1) (hfloor_ge.trans (Nat.le_succ _))
  dsimp only [horocycleLimit] at hN1 hN2 ⊢
  rw [Real.dist_eq, abs_lt] at hN1 hN2 ⊢
  constructor <;> linarith

private lemma horocycleCayley_le_horocycleLimit {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    {ζ : ℂ} (hζ : ζ ∈ koenigsDomain φ) :
    horocycleCayley φ ζ ≤ horocycleLimit φ ζ := by
  have hbdd : BddAbove (range fun n : ℕ ↦ horocycleCayley φ (ζ + (n : ℂ))) := by
    obtain ⟨M, _, hM⟩ := hφ.bddAbove_re_cayley_orbit (invFunOn_koenigsMap_mem hφ.1 hζ)
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [horocycleCayley]
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
      invFunOn_koenigsMap_shift hφ.1 hζ (Nat.cast_nonneg n)]
    exact hM n (Nat.cast_nonneg n)
  dsimp only [horocycleLimit]
  simpa using le_ciSup hbdd 0

private lemma horocycleLimit_pos {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    {ζ : ℂ} (hζ : ζ ∈ koenigsDomain φ) : 0 < horocycleLimit φ ζ := by
  obtain ⟨hτ, _, _, _⟩ := hφ.1.denjoyWolffPt_spec
  have hmem := invFunOn_koenigsMap_mem hφ.1 hζ
  have hlt := mem_ball_zero_iff.mp hmem
  have h1 : 0 < 1 - ‖Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) ζ‖ ^ 2 := by
    nlinarith [norm_nonneg (Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) ζ)]
  have hne0 : denjoyWolffPt φ - Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1) ζ ≠ 0 :=
    sub_ne_zero.mpr fun h0 ↦ by rw [← h0, hτ] at hlt; exact lt_irrefl 1 hlt
  have hU_pos : 0 < horocycleCayley φ ζ := by
    dsimp [horocycleCayley]; rw [re_cayley_eq_div_norm_sq hτ hmem]; positivity
  exact hU_pos.trans_le (horocycleCayley_le_horocycleLimit hφ hζ)

private lemma horocycleLimit_im_eq {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ koenigsDomain φ) (hζ₂ : ζ₂ ∈ koenigsDomain φ)
    (him : ζ₁.im = ζ₂.im) : horocycleLimit φ ζ₁ = horocycleLimit φ ζ₂ := by
  obtain ⟨_, _, _, _, hΩ_star⟩ := isKoenigsDomain_iff.mp hφ.1.isKoenigsDomain_koenigsDomain.1
  have hshift : ∀ {ζ : ℂ}, ζ ∈ koenigsDomain φ → ∀ {s : ℝ}, 0 ≤ s →
      horocycleLimit φ (ζ + (s : ℂ)) = horocycleLimit φ ζ := fun {ζ} hζ {s} hs ↦ by
    have h1 := horocycleLimit_tendsto hφ (hΩ_star ζ hζ s hs)
    have h2 := (horocycleLimit_tendsto hφ hζ).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := s)))
    have h1' : Tendsto (fun t : ℝ ↦ horocycleCayley φ (ζ + ((t + s : ℝ) : ℂ)))
        atTop (𝓝 (horocycleLimit φ (ζ + (s : ℂ)))) :=
      h1.congr fun t ↦ by congr 1; push_cast; ring
    exact tendsto_nhds_unique h1' h2
  rcases le_total ζ₁.re ζ₂.re with hle | hle
  · have heq : ζ₂ = ζ₁ + ((ζ₂.re - ζ₁.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [heq, hshift hζ₁ (sub_nonneg.mpr hle)]
  · have heq : ζ₁ = ζ₂ + ((ζ₁.re - ζ₂.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [heq, hshift hζ₂ (sub_nonneg.mpr hle)]

private lemma continuousOn_horocycleLimit {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ) :
    ContinuousOn (horocycleLimit φ) (koenigsDomain φ) := by
  have hne := hφ.1
  have hsemi := hne.isHolomorphicSemigroup
  obtain ⟨hτ, _, _, _⟩ := hne.denjoyWolffPt_spec
  obtain ⟨hh_diff, hh_inj, _⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
  let hinv := Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1)
  have hinv_diff : DifferentiableOn ℂ hinv (koenigsDomain φ) :=
    hh_diff.invFunOn isOpen_ball hh_inj
  have hL_harnack : ∀ {ζ₁ ζ₂ : ℂ}, ζ₁ ∈ koenigsDomain φ → ζ₂ ∈ koenigsDomain φ →
      horocycleLimit φ ζ₂ ≤
        Real.exp (2 * TauCeti.hyperbolicDist (hinv ζ₁) (hinv ζ₂)) * horocycleLimit φ ζ₁ := by
    intro ζ₁ ζ₂ hζ₁ hζ₂
    refine le_of_tendsto_of_tendsto (horocycleLimit_tendsto hφ hζ₂)
      ((horocycleLimit_tendsto hφ hζ₁).const_mul _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [horocycleCayley]
    rw [invFunOn_koenigsMap_shift hne hζ₁ ht, invFunOn_koenigsMap_shift hne hζ₂ ht]
    have hharn := re_cayley_le_exp_two_mul_hyperbolicDist hτ
      (hsemi.mapsTo ht (invFunOn_koenigsMap_mem hne hζ₁))
      (hsemi.mapsTo ht (invFunOn_koenigsMap_mem hne hζ₂))
    have hsp := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn ht) (hsemi.mapsTo ht)
      (invFunOn_koenigsMap_mem hne hζ₁) (invFunOn_koenigsMap_mem hne hζ₂)
    have hnn : 0 ≤ ((denjoyWolffPt φ + φ t (hinv ζ₁)) /
        (denjoyWolffPt φ - φ t (hinv ζ₁))).re := by
      rw [re_cayley_eq_div_norm_sq hτ (hsemi.mapsTo ht (invFunOn_koenigsMap_mem hne hζ₁))]
      have hlt := mem_ball_zero_iff.mp (hsemi.mapsTo ht (invFunOn_koenigsMap_mem hne hζ₁))
      have h1 : 0 ≤ 1 - ‖φ t (hinv ζ₁)‖ ^ 2 := by nlinarith [norm_nonneg (φ t (hinv ζ₁))]
      positivity
    exact hharn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hnn)
  intro ζ₀ hζ₀
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  have hL0_pos : 0 < horocycleLimit φ ζ₀ := horocycleLimit_pos hφ hζ₀
  have hdist_lim :
      Tendsto (fun ζ ↦ TauCeti.hyperbolicDist (hinv ζ₀) (hinv ζ))
        (𝓝[koenigsDomain φ] ζ₀) (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ TauCeti.hyperbolicDist (hinv ζ₀) z) (𝓝 (hinv ζ₀)) (𝓝 0) := by
      have hlim := TauCeti.tendsto_hyperbolicDist_div_norm_sub
        (mem_ball_zero_iff.mp (invFunOn_koenigsMap_mem hne hζ₀))
      have hsub_lim : Tendsto (fun z : ℂ ↦ ‖z - hinv ζ₀‖) (𝓝[≠] (hinv ζ₀)) (𝓝 0) := by
        have h0 : Tendsto (fun z : ℂ ↦ ‖z - hinv ζ₀‖) (𝓝 (hinv ζ₀)) (𝓝 ‖hinv ζ₀ - hinv ζ₀‖) :=
          (continuous_norm.comp (continuous_id.sub continuous_const)).tendsto (hinv ζ₀)
        rw [sub_self, norm_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hmul := hlim.mul hsub_lim
      rw [mul_zero] at hmul
      rw [Metric.tendsto_nhds]
      intro η hη
      have hev := Metric.tendsto_nhds.mp hmul η hη
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with z hz
      by_cases heq : z = hinv ζ₀
      · subst heq; simp [TauCeti.hyperbolicDist_self, hη]
      · have hne' : ‖z - hinv ζ₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
        have h := hz heq
        rw [div_mul_cancel₀ _ hne'] at h
        simpa [TauCeti.hyperbolicDist_comm] using h
    exact h1.comp (hinv_diff.continuousOn ζ₀ hζ₀)
  have hexp_lim : Tendsto (fun ζ ↦ Real.exp (2 * TauCeti.hyperbolicDist (hinv ζ₀) (hinv ζ)))
      (𝓝[koenigsDomain φ] ζ₀) (𝓝 1) := by
    have h2 := hdist_lim.const_mul 2
    rw [mul_zero] at h2
    have h3 := (Real.continuous_exp.tendsto 0).comp h2
    rwa [Real.exp_zero] at h3
  have hδ_pos : 0 < min (ε / (2 * horocycleLimit φ ζ₀)) (1 / 2) := by positivity
  have hev := Metric.tendsto_nhds.mp hexp_lim (min (ε / (2 * horocycleLimit φ ζ₀)) (1 / 2)) hδ_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun ζ hζ hdist ↦ ?_⟩
  have hE := hball hdist hζ
  rw [Real.dist_eq, abs_lt] at hE
  set E := Real.exp (2 * TauCeti.hyperbolicDist (hinv ζ₀) (hinv ζ))
  have hE_ge : 1 ≤ E :=
    Real.one_le_exp (mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg _ _))
  have hE_lt : E - 1 < ε / (2 * horocycleLimit φ ζ₀) := lt_of_lt_of_le hE.2 (min_le_left _ _)
  have hE_lt2 : E - 1 < 1 / 2 := lt_of_lt_of_le hE.2 (min_le_right _ _)
  have hhi : horocycleLimit φ ζ ≤ E * horocycleLimit φ ζ₀ := hL_harnack hζ₀ hζ
  have hlo : horocycleLimit φ ζ₀ ≤ E * horocycleLimit φ ζ := by
    simpa [TauCeti.hyperbolicDist_comm] using hL_harnack hζ hζ₀
  have hdiff1 : horocycleLimit φ ζ - horocycleLimit φ ζ₀ < ε := by
    have h1 : (E - 1) * horocycleLimit φ ζ₀ < ε / 2 := by
      calc (E - 1) * horocycleLimit φ ζ₀
          < (ε / (2 * horocycleLimit φ ζ₀)) * horocycleLimit φ ζ₀ :=
            mul_lt_mul_of_pos_right hE_lt hL0_pos
        _ = ε / 2 := by field_simp [hL0_pos.ne']
    linarith
  have hdiff2 : horocycleLimit φ ζ₀ - horocycleLimit φ ζ < ε := by
    have h1 : (E - 1) * horocycleLimit φ ζ ≤ (E - 1) * (E * horocycleLimit φ ζ₀) :=
      mul_le_mul_of_nonneg_left hhi (by linarith)
    have h2 : (E - 1) * (E * horocycleLimit φ ζ₀) <
        (ε / (2 * horocycleLimit φ ζ₀)) * (2 * horocycleLimit φ ζ₀) := by
      calc (E - 1) * (E * horocycleLimit φ ζ₀) ≤ (E - 1) * (2 * horocycleLimit φ ζ₀) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        _ < (ε / (2 * horocycleLimit φ ζ₀)) * (2 * horocycleLimit φ ζ₀) :=
            mul_lt_mul_of_pos_right hE_lt (by positivity)
    have h3 : (ε / (2 * horocycleLimit φ ζ₀)) * (2 * horocycleLimit φ ζ₀) = ε :=
      div_mul_cancel₀ ε (by positivity)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, hdiff1⟩

private lemma circleAverage_horocycleLimit_eq {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    {g : ℝ → ℝ} (hg_eq : ∀ {ζ : ℂ}, ζ ∈ koenigsDomain φ → g ζ.im = horocycleLimit φ ζ)
    (hL_cont : ContinuousOn (horocycleLimit φ) (koenigsDomain φ))
    {y : ℝ} {r : ℝ} (hr : 0 < r) (hsub : Icc (y - r) (y + r) ⊆ koenigsImRange (koenigsDomain φ)) :
    Real.circleAverage (fun ζ : ℂ ↦ g ζ.im) ((y : ℂ) * I) r = g y := by
  have hne := hφ.1
  obtain ⟨hτ, _, _, _⟩ := hne.denjoyWolffPt_spec
  obtain ⟨hh_diff, hh_inj, _⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
  have hΩ_k := hne.isKoenigsDomain_koenigsDomain.1
  obtain ⟨_, _, _, _, hΩ_star⟩ := isKoenigsDomain_iff.mp hΩ_k
  obtain ⟨hIo, _, _⟩ := hΩ_k.isOpen_and_ordConnected_koenigsImRange
  let hinv := Function.invFunOn (koenigsMap φ) (ball (0 : ℂ) 1)
  have hinv_diff : DifferentiableOn ℂ hinv (koenigsDomain φ) :=
    hh_diff.invFunOn isOpen_ball hh_inj
  let Ψ : ℂ → ℂ := fun z ↦ (denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)
  have hΨ_diff : DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) :=
    (differentiableOn_id.const_add _).div (differentiableOn_id.const_sub _) fun z hz h0 ↦ by
      have hz_lt := mem_ball_zero_iff.mp hz
      rw [← sub_eq_zero.mp h0, hτ] at hz_lt; exact lt_irrefl 1 hz_lt
  have hU_hol : DifferentiableOn ℂ (fun ζ ↦ Ψ (hinv ζ)) (koenigsDomain φ) :=
    hΨ_diff.comp hinv_diff (fun _ hζ ↦ invFunOn_koenigsMap_mem hne hζ)
  have hU_nat_bdd : ∀ {ζ : ℂ}, ζ ∈ koenigsDomain φ →
      BddAbove (range fun n : ℕ ↦ horocycleCayley φ (ζ + (n : ℂ))) := fun {ζ} hζ ↦ by
    obtain ⟨M, _, hM⟩ := hφ.bddAbove_re_cayley_orbit (invFunOn_koenigsMap_mem hne hζ)
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [horocycleCayley]
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, invFunOn_koenigsMap_shift hne hζ (Nat.cast_nonneg n)]
    exact hM n (Nat.cast_nonneg n)
  have husc := hΩ_k.upperSemicontinuousOn_definingFun
  have hbdd_M :
      ∃ M : ℝ, ∀ t ∈ Icc (y - r) (y + r), definingFun (koenigsDomain φ) t < (M : EReal) := by
    have hcov : Icc (y - r) (y + r) ⊆ ⋃ n : ℕ,
        koenigsImRange (koenigsDomain φ) ∩
          {t : ℝ | definingFun (koenigsDomain φ) t < ((n : ℝ) : EReal)} := by
      intro t ht
      have htI := hsub ht
      have hlt : definingFun (koenigsDomain φ) t < ⊤ := definingFun_lt_top_iff.mpr htI
      obtain ⟨n, hn⟩ := exists_nat_gt (definingFun (koenigsDomain φ) t).toReal
      refine mem_iUnion.mpr ⟨n, htI, ?_⟩
      change definingFun (koenigsDomain φ) t < ((n : ℝ) : EReal)
      cases hval : definingFun (koenigsDomain φ) t with
      | bot => exact EReal.bot_lt_coe _
      | top => rw [hval] at hlt; exact (lt_irrefl _ hlt).elim
      | coe x => rw [hval, EReal.toReal_coe] at hn; exact EReal.coe_lt_coe_iff.mpr hn
    have hopen : ∀ n : ℕ,
        IsOpen (koenigsImRange (koenigsDomain φ) ∩
          {t : ℝ | definingFun (koenigsDomain φ) t < ((n : ℝ) : EReal)}) := fun n ↦ by
      rw [isOpen_iff_forall_mem_open]
      intro t ⟨htI, ht_lt⟩
      have hnhds := husc t htI _ ht_lt
      rw [nhdsWithin_eq_nhds.mpr (hIo.mem_nhds htI)] at hnhds
      obtain ⟨V, hV_sub, hV_open, htV⟩ := _root_.mem_nhds_iff.mp hnhds
      exact ⟨koenigsImRange (koenigsDomain φ) ∩ V, fun x ⟨hxI, hxV⟩ ↦ ⟨hxI, hV_sub hxV⟩,
        hIo.inter hV_open, ⟨htI, htV⟩⟩
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover _ hopen hcov
    refine ⟨((s.sup id : ℕ) : ℝ), fun t ht ↦ ?_⟩
    obtain ⟨n, hn_s, _, hn_lt⟩ := mem_iUnion₂.mp (hs ht)
    exact hn_lt.trans_le
      (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (Finset.le_sup (f := id) hn_s)))
  obtain ⟨M, hM⟩ := hbdd_M
  set c : ℂ := ((M + r + 1 : ℝ) : ℂ) + (y : ℂ) * I
  have hcb_sub : closedBall c |r| ⊆ koenigsDomain φ := fun ζ hζ ↦ by
    rw [abs_of_pos hr, Metric.mem_closedBall, dist_eq_norm] at hζ
    have hre_d := Complex.abs_re_le_norm (ζ - c)
    have him_d := Complex.abs_im_le_norm (ζ - c)
    simp only [sub_re, sub_im, c, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, add_zero] at hre_d him_d
    have him_in : ζ.im ∈ Icc (y - r) (y + r) := by
      rw [abs_le] at him_d; exact ⟨by linarith, by linarith⟩
    have hre_gt : M < ζ.re := by rw [abs_le] at hre_d; linarith
    exact hΩ_k.mem_iff_definingFun_lt.mpr
      ⟨hsub him_in, (hM ζ.im him_in).trans (EReal.coe_lt_coe_iff.mpr hre_gt)⟩
  have hmean_n : ∀ n : ℕ,
      Real.circleAverage (fun ζ : ℂ ↦ horocycleCayley φ (ζ + (n : ℂ))) c r =
        horocycleCayley φ (c + (n : ℂ)) := fun n ↦ by
    let F : ℂ → ℂ := fun w ↦ Ψ (hinv (w + (n : ℂ)))
    have hF_diff : DifferentiableOn ℂ F (closedBall c |r|) :=
      hU_hol.comp (differentiableOn_id.add (differentiableOn_const _)) fun w hw ↦ by
        simpa using hΩ_star w (hcb_sub hw) (n : ℝ) (Nat.cast_nonneg n)
    have hF_int : CircleIntegrable F c r :=
      (hF_diff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'
    have havg_F : Real.circleAverage F c r = F c :=
      (hF_diff.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleAverage
    exact (Complex.reCLM.circleAverage_comp_comm hF_int).trans (congrArg Complex.re havg_F)
  obtain ⟨ζ_max, _, hmax⟩ := (isCompact_closedBall c |r|).exists_isMaxOn
    ⟨c, mem_closedBall_self (abs_nonneg r)⟩ (hL_cont.mono hcb_sub)
  set K := horocycleLimit φ ζ_max
  have havg_tendsto : Tendsto (fun n : ℕ ↦
      Real.circleAverage (fun ζ : ℂ ↦ horocycleCayley φ (ζ + (n : ℂ))) c r)
      atTop (𝓝 (Real.circleAverage (horocycleLimit φ) c r)) := by
    simp only [Real.circleAverage_def]
    refine Tendsto.const_smul ?_ _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have h1 : ContinuousOn (fun ζ : ℂ ↦ (Ψ (hinv (ζ + (n : ℂ)))).re) (closedBall c |r|) :=
        Complex.continuous_re.comp_continuousOn <|
          hU_hol.continuousOn.comp (continuous_id.add continuous_const).continuousOn
            (fun ζ hζ ↦ by simpa using hΩ_star ζ (hcb_sub hζ) (n : ℝ) (Nat.cast_nonneg n))
      exact (h1.comp_continuous (continuous_circleMap c r) fun θ ↦
        Metric.sphere_subset_closedBall (circleMap_mem_sphere' c r θ)).aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun θ _ ↦ ?_
      have hmem : circleMap c r θ ∈ closedBall c |r| :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere' c r θ)
      have hmem_n : circleMap c r θ + (n : ℂ) ∈ koenigsDomain φ := by
        simpa using hΩ_star _ (hcb_sub hmem) (n : ℝ) (Nat.cast_nonneg n)
      have hnn : 0 ≤ horocycleCayley φ (circleMap c r θ + (n : ℂ)) := by
        dsimp [horocycleCayley]
        rw [re_cayley_eq_div_norm_sq hτ (invFunOn_koenigsMap_mem hne hmem_n)]
        have hlt := mem_ball_zero_iff.mp (invFunOn_koenigsMap_mem hne hmem_n)
        have h1 : 0 ≤ 1 - ‖hinv (circleMap c r θ + (n : ℂ))‖ ^ 2 := by
          nlinarith [norm_nonneg (hinv (circleMap c r θ + (n : ℂ)))]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (le_ciSup (hU_nat_bdd (hcb_sub hmem)) n).trans (hmax hmem)
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hmem := hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere' c r θ))
      exact ((horocycleLimit_tendsto hφ hmem).comp tendsto_natCast_atTop_atTop).congr
        fun n ↦ by simp
  have hrhs_tendsto : Tendsto (fun n : ℕ ↦ horocycleCayley φ (c + (n : ℂ)))
      atTop (𝓝 (horocycleLimit φ c)) :=
    ((horocycleLimit_tendsto hφ (hcb_sub (mem_closedBall_self (abs_nonneg r)))).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  have hmean_L : Real.circleAverage (horocycleLimit φ) c r = horocycleLimit φ c :=
    tendsto_nhds_unique (havg_tendsto.congr fun n ↦ hmean_n n) hrhs_tendsto
  have hc_im : c.im = y := by simp [c]
  have hL_c_eq : horocycleLimit φ c = g y := by
    rw [← hc_im, hg_eq (hcb_sub (mem_closedBall_self (abs_nonneg r)))]
  have havg_eq : Real.circleAverage (horocycleLimit φ) c r =
      Real.circleAverage (fun ζ : ℂ ↦ g ζ.im) ((y : ℂ) * I) r := by
    simp only [Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hmem : circleMap c r θ ∈ koenigsDomain φ :=
      hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere' c r θ))
    rw [← hg_eq hmem]
    congr 1
    simp only [circleMap, c, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  linarith

/-- **Asymptotic horocycle limit function for finite-shift semigroups**: if `φ` is of finite shift,
then the monotone limit `L(ζ) = lim_{t → ∞} ((τ + h⁻¹(ζ + t)) / (τ - h⁻¹(ζ + t))).re` exists,
is positive and finite on `koenigsDomain φ`, is horizontally invariant, and equals an affine
function `a * ζ.im + b` with `a ≠ 0`. -/
private lemma exists_affine_horocycle_bound_of_finiteShift {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) :
    ∃ a b : ℝ, a ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)).re ≤ a * (koenigsMap φ z).im + b) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun t : ℝ ↦ ((denjoyWolffPt φ + φ t z) / (denjoyWolffPt φ - φ t z)).re)
          atTop (𝓝 (a * (koenigsMap φ z).im + b))) := by
  classical
  have hne := hφ.1
  obtain ⟨hτ, _, _, _⟩ := hne.denjoyWolffPt_spec
  set h := koenigsMap φ
  set Ω := koenigsDomain φ
  obtain ⟨_, hh_inj, _⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
  have hΩ_k := hne.isKoenigsDomain_koenigsDomain.1
  obtain ⟨hΩ_open, _, _, _, _⟩ := isKoenigsDomain_iff.mp hΩ_k
  have hL_cont := continuousOn_horocycleLimit hφ
  let g : ℝ → ℝ := fun y ↦
    if hy : y ∈ koenigsImRange Ω then horocycleLimit φ (Classical.choose hy) else 0
  have hg_eq : ∀ {ζ : ℂ}, ζ ∈ Ω → g ζ.im = horocycleLimit φ ζ := fun {ζ} hζ ↦ by
    have hy : ζ.im ∈ koenigsImRange Ω := ⟨ζ, hζ, rfl⟩
    dsimp [g]
    rw [dite_eq_left_of_eq_true (eq_true hy)]
    obtain ⟨hmem, him⟩ := Classical.choose_spec hy
    exact horocycleLimit_im_eq hφ hmem hζ him
  obtain ⟨hIo, _, hIord⟩ := hΩ_k.isOpen_and_ordConnected_koenigsImRange
  have hg_cont : ContinuousOn g (koenigsImRange Ω) := by
    rintro y ⟨ζ₀, hζ₀, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ_open ζ₀ hζ₀
    have hcont_L : ContinuousAt (horocycleLimit φ) ζ₀ := hL_cont.continuousAt (hΩ_open.mem_nhds hζ₀)
    have hcomp : ContinuousAt (fun t : ℝ ↦ horocycleLimit φ ((ζ₀.re : ℂ) + (t : ℂ) * I)) ζ₀.im :=
      ContinuousAt.comp (g := horocycleLimit φ) (f := fun t : ℝ ↦ (ζ₀.re : ℂ) + (t : ℂ) * I)
        (by rwa [Complex.re_add_im ζ₀]) (by fun_prop)
    refine (hcomp.congr ?_).continuousWithinAt
    filter_upwards [Metric.ball_mem_nhds ζ₀.im hδ] with t ht
    have hmem : (ζ₀.re : ℂ) + (t : ℂ) * I ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_eq_norm,
        show (ζ₀.re : ℂ) + (t : ℂ) * I - ζ₀ = ((t - ζ₀.im : ℝ) : ℂ) * I from
          Complex.ext (by simp) (by simp),
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have him : ((ζ₀.re : ℂ) + (t : ℂ) * I).im = t := by simp
    simpa [him] using (hg_eq hmem).symm
  obtain ⟨a, b, hgab⟩ := affine_of_circleAverage_eq_of_depends_on_im hIo hIord.isPreconnected
    hg_cont (fun _ _ _ hr hsub ↦ circleAverage_horocycleLimit_eq hφ hg_eq hL_cont hr hsub)
  have ha_ne : a ≠ 0 := by
    intro ha0
    set u₀ : ℂ := ((max b 0 + 1 : ℝ) : ℂ)
    have hu₀_re : 0 < u₀.re := by
      have h1 : u₀.re = max b 0 + 1 := Complex.ofReal_re _
      linarith [le_max_right b 0]
    set z₀ : ℂ := denjoyWolffPt φ * ((u₀ - 1) / (u₀ + 1))
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have hadd_ne : u₀ + 1 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [hu₀_re]
      have hnorm_lt : ‖u₀ - 1‖ < ‖u₀ + 1‖ := by
        rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        simp only [normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im]; nlinarith [hu₀_re]
      dsimp [z₀]; rw [norm_mul, hτ, one_mul, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hadd_ne)).mpr hnorm_lt
    have hΨz₀ : (denjoyWolffPt φ + z₀) / (denjoyWolffPt φ - z₀) = u₀ := by
      have hadd_ne : u₀ + 1 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [hu₀_re]
      have hτ_ne : denjoyWolffPt φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
      dsimp [z₀]; field_simp [hadd_ne, hτ_ne]; ring
    have hmem : h z₀ ∈ Ω := ⟨z₀, hz₀_ball, rfl⟩
    have hle := horocycleCayley_le_horocycleLimit hφ hmem
    have hU_eq : horocycleCayley φ (h z₀) = u₀.re := by
      dsimp [horocycleCayley]; rw [hh_inj.leftInvOn_invFunOn hz₀_ball, hΨz₀]
    have hL_eq : horocycleLimit φ (h z₀) = b := by
      rw [← hg_eq hmem, hgab (h z₀).im ⟨h z₀, hmem, rfl⟩, ha0, zero_mul, zero_add]
    have hu₀_re_eq : u₀.re = max b 0 + 1 := Complex.ofReal_re _
    linarith [le_max_left b 0]
  refine ⟨a, b, ha_ne, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hmem : h z ∈ Ω := ⟨z, hz, rfl⟩
    have hle := horocycleCayley_le_horocycleLimit hφ hmem
    have hU_eq : horocycleCayley φ (h z) =
        ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)).re := by
      dsimp [horocycleCayley]; rw [hh_inj.leftInvOn_invFunOn hz]
    have hL_eq : horocycleLimit φ (h z) = a * (h z).im + b := by
      rw [← hg_eq hmem, hgab (h z).im ⟨h z, hmem, rfl⟩]
    linarith
  · have hmem : h z ∈ Ω := ⟨z, hz, rfl⟩
    have hL_eq : horocycleLimit φ (h z) = a * (h z).im + b := by
      rw [← hg_eq hmem, hgab (h z).im ⟨h z, hmem, rfl⟩]
    rw [← hL_eq]
    refine (horocycleLimit_tendsto hφ hmem).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [horocycleCayley]
    rw [invFunOn_koenigsMap_shift hne hmem ht, hh_inj.leftInvOn_invFunOn hz]

/-- **Finite-shift semigroups are parabolic of positive hyperbolic step**. -/
theorem IsFiniteShiftSemigroup.isParabolicPHS {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ) :
    IsParabolicPHS φ := by
  refine ⟨hφ.isParabolicSemigroup, ?_⟩
  obtain ⟨a, b, ha_ne, hle, _⟩ := exists_affine_horocycle_bound_of_finiteShift hφ
  obtain ⟨hτ, _, _, _⟩ := hφ.1.denjoyWolffPt_spec
  have hpos : ∀ y ∈ koenigsImRange (koenigsDomain φ), 0 < a * y + b := by
    rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hre : 0 < ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)).re := by
      rw [re_cayley_eq_div_norm_sq hτ hz]
      have hlt := mem_ball_zero_iff.mp hz
      have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hne0 : denjoyWolffPt φ - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
        rw [← h0, hτ] at hlt; exact lt_irrefl 1 hlt
      positivity
    linarith [hle z hz]
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · right
    refine ⟨-b / a, fun y hy ↦ ?_⟩
    have h1 := hpos y hy
    rw [le_div_iff_of_neg ha_neg]; linarith
  · left
    refine ⟨-b / a, fun y hy ↦ ?_⟩
    have h1 := hpos y hy
    rw [div_le_iff₀ ha_pos]; linarith

private lemma nevanlinna_linear_growth_zero_of_finiteShift {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) {a b : ℝ}
    (hle_aff : ∀ z ∈ ball (0 : ℂ) 1,
      ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)).re ≤ a * (koenigsMap φ z).im + b)
    (hlim_aff : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun t : ℝ ↦ ((denjoyWolffPt φ + φ t z) / (denjoyWolffPt φ - φ t z)).re)
        atTop (𝓝 (a * (koenigsMap φ z).im + b)))
    {rho : Measure ℝ} (hrho_fin : IsFiniteMeasure rho) {c₀ : ℝ} (hc₀_nn : 0 ≤ c₀)
    (hΦ_rep : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
      (a : ℂ) * koenigsMap φ (denjoyWolffPt φ * ((-I * w - 1) / (-I * w + 1))) + (b : ℂ) * I - w =
        c₀ * w + (∫ x, TauCeti.nevanlinnaKernel w x ∂rho) +
          (((a : ℂ) * koenigsMap φ (denjoyWolffPt φ * ((-I * I - 1) / (-I * I + 1))) +
            (b : ℂ) * I - I).re : ℂ)) :
    c₀ = 0 := by
  let _ := hrho_fin
  have hne := hφ.1
  obtain ⟨hτ, _, _, _⟩ := hne.denjoyWolffPt_spec
  obtain ⟨_, _, hh_conj⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
  by_contra hc₀_ne
  have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀_nn (Ne.symm hc₀_ne)
  have hlin_z : ∀ z ∈ ball (0 : ℂ) 1,
      (1 + c₀) * ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)).re ≤
        a * (koenigsMap φ z).im + b := fun z hz ↦ by
    set w : ℂ := I * ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z))
    have hw_im : w.im = ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)).re := by simp [w]
    have hw_mem : w ∈ UpperHalfPlane.upperHalfPlaneSet := by
      rw [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq, hw_im, re_cayley_eq_div_norm_sq hτ hz]
      have hlt := mem_ball_zero_iff.mp hz
      have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hne0 : denjoyWolffPt φ - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
        rw [← h0, hτ] at hlt; exact lt_irrefl 1 hlt
      positivity
    have hC_eq : denjoyWolffPt φ * ((-I * w - 1) / (-I * w + 1)) = z := by
      rw [show -I * w = (denjoyWolffPt φ + z) / (denjoyWolffPt φ - z) by
        dsimp [w]; rw [← mul_assoc]; simp]
      have hlt := mem_ball_zero_iff.mp hz
      have hden : denjoyWolffPt φ - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
        rw [← h0, hτ] at hlt; exact lt_irrefl 1 hlt
      have hτ_ne : denjoyWolffPt φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
      field_simp [hden, hτ_ne]; ring
    have him_int : 0 ≤ (∫ x, TauCeti.nevanlinnaKernel w x ∂rho).im := by
      have him_comm : (∫ x, TauCeti.nevanlinnaKernel w x ∂rho).im =
          ∫ x, (TauCeti.nevanlinnaKernel w x).im ∂rho :=
        (Complex.imCLM.integral_comp_comm (TauCeti.integrable_nevanlinnaKernel hw_mem rho)).symm
      rw [him_comm]
      refine MeasureTheory.integral_nonneg fun x ↦ ?_
      rw [TauCeti.nevanlinnaKernel_im]
      have hw_pos : 0 < w.im := hw_mem
      have hden : 0 < Complex.normSq ((x : ℂ) - w) := Complex.normSq_pos.mpr fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
      have h1x : 0 < 1 + x ^ 2 := by positivity
      positivity
    have him_eq := congrArg Complex.im (hΦ_rep w hw_mem)
    simp only [hC_eq, sub_im, add_im, im_ofReal_mul, ofReal_im, I_im, mul_one,
      add_zero] at him_eq
    rw [hw_im] at him_eq
    linarith
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hle_lim : (1 + c₀) * (a * (koenigsMap φ 0).im + b) ≤ a * (koenigsMap φ 0).im + b := by
    refine le_of_tendsto ((hlim_aff 0 h0_ball).const_mul (1 + c₀)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := hlin_z (φ t 0) (hne.isHolomorphicSemigroup.mapsTo ht h0_ball)
    have him_t : (koenigsMap φ (φ t 0)).im = (koenigsMap φ 0).im := by
      rw [hh_conj t ht 0 h0_ball]; simp
    rwa [him_t] at h1
  have hpos0 : 0 < a * (koenigsMap φ 0).im + b := by
    have h1 := hle_aff 0 h0_ball
    have hτ_ne : denjoyWolffPt φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
    have hdiv : (denjoyWolffPt φ + 0) / (denjoyWolffPt φ - 0) = 1 := by
      rw [add_zero, sub_zero, div_self hτ_ne]
    rw [hdiv, one_re] at h1
    linarith
  nlinarith

private lemma exists_nevanlinna_koenigs_rep_of_finiteShift {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) (hbb : BddBelow (koenigsImRange (koenigsDomain φ))) :
    ∃ a b : ℝ, 0 < a ∧ ∃ rho : Measure ℝ, IsFiniteMeasure rho ∧
      (∀ w : ℂ, 0 < w.im →
        denjoyWolffPt φ * ((-I * w - 1) / (-I * w + 1)) ∈ ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ (fun w ↦ koenigsMap φ (denjoyWolffPt φ * ((-I * w - 1) / (-I * w + 1))))
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
        (a : ℂ) * koenigsMap φ (denjoyWolffPt φ * ((-I * w - 1) / (-I * w + 1))) + (b : ℂ) * I - w =
          (∫ x, TauCeti.nevanlinnaKernel w x ∂rho) +
            (((a : ℂ) * koenigsMap φ (denjoyWolffPt φ * ((-I * I - 1) / (-I * I + 1))) +
              (b : ℂ) * I - I).re : ℂ) := by
  have hne := hφ.1
  have hpara := hφ.isParabolicSemigroup
  obtain ⟨hτ, _, _, _⟩ := hne.denjoyWolffPt_spec
  obtain ⟨hh_diff, _, _⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
  obtain ⟨a, b, ha_ne, hle_aff, hlim_aff⟩ := exists_affine_horocycle_bound_of_finiteShift hφ
  have ha_pos : 0 < a := by
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · exfalso
      have hnot_ba : ¬ BddAbove (koenigsImRange (koenigsDomain φ)) := fun hba ↦
        ((hne.isHyperbolic_iff_bdd_koenigsImRange).mpr ⟨hbb, hba⟩).2.ne' hpara.2
      apply hnot_ba
      refine ⟨-b / a, ?_⟩
      rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hre : 0 < ((denjoyWolffPt φ + z) / (denjoyWolffPt φ - z)).re := by
        rw [re_cayley_eq_div_norm_sq hτ hz]
        have hlt := mem_ball_zero_iff.mp hz
        have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have hne0 : denjoyWolffPt φ - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
          rw [← h0, hτ] at hlt; exact lt_irrefl 1 hlt
        positivity
      rw [le_div_iff_of_neg ha_neg]; linarith [hle_aff z hz]
    · exact ha_pos
  let Cinv : ℂ → ℂ := fun u ↦ denjoyWolffPt φ * ((u - 1) / (u + 1))
  let H : ℂ → ℂ := fun w ↦ koenigsMap φ (Cinv (-I * w))
  have hCinv_mem : ∀ w : ℂ, 0 < w.im → Cinv (-I * w) ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have hu_re : 0 < (-I * w).re := by simpa using hw
    have hadd_ne : -I * w + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hnorm_lt : ‖-I * w - 1‖ < ‖-I * w + 1‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im]; nlinarith
    dsimp [Cinv]; rw [norm_mul, hτ, one_mul, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hadd_ne)).mpr hnorm_lt
  have hΨ_Cinv : ∀ {w : ℂ}, 0 < w.im →
      (denjoyWolffPt φ + Cinv (-I * w)) / (denjoyWolffPt φ - Cinv (-I * w)) = -I * w :=
    fun {w} hw ↦ by
    set u := -I * w
    have hu_re : 0 < u.re := by dsimp [u]; simpa using hw
    have hadd_ne : u + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hτ_ne : denjoyWolffPt φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
    have hden_ne : denjoyWolffPt φ - denjoyWolffPt φ * ((u - 1) / (u + 1)) ≠ 0 := by
      rw [show denjoyWolffPt φ - denjoyWolffPt φ * ((u - 1) / (u + 1)) =
        2 * denjoyWolffPt φ / (u + 1) by field_simp [hadd_ne]; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero hτ_ne) hadd_ne
    dsimp [Cinv]; rw [div_eq_iff hden_ne]; field_simp [hadd_ne]; ring
  have hH_diff : DifferentiableOn ℂ H UpperHalfPlane.upperHalfPlaneSet := by
    have hC_diff : DifferentiableOn ℂ (fun w ↦ Cinv (-I * w)) UpperHalfPlane.upperHalfPlaneSet := by
      refine (((differentiableOn_id.const_mul (-I)).sub (differentiableOn_const 1)).div
        ((differentiableOn_id.const_mul (-I)).add (differentiableOn_const 1)) fun w hw h0 ↦
          ?_).const_mul _
      have h1 : (-I * w + 1).re = 0 := by simpa using congrArg Complex.re h0
      simp only [add_re, neg_mul, neg_re, I_mul_re, neg_neg, one_re] at h1
      have hw_pos : 0 < w.im := hw
      linarith
    exact hh_diff.comp hC_diff fun w hw ↦ hCinv_mem w hw
  let Φ : ℂ → ℂ := fun w ↦ (a : ℂ) * H w + (b : ℂ) * I - w
  have hΦ_diff : DifferentiableOn ℂ Φ UpperHalfPlane.upperHalfPlaneSet :=
    ((hH_diff.const_mul (a : ℂ)).add (differentiableOn_const _)).sub differentiableOn_id
  have hΦ_im_nn : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (Φ w).im := fun w hw ↦ by
    have h1 := hle_aff (Cinv (-I * w)) (hCinv_mem w hw)
    rw [hΨ_Cinv hw, show (-I * w).re = w.im by simp] at h1
    have hΦ_im : (Φ w).im = a * (H w).im + b - w.im := by dsimp [Φ]; simp
    rw [hΦ_im]
    change 0 ≤ a * (koenigsMap φ (Cinv (-I * w))).im + b - w.im
    linarith
  obtain ⟨rho, c₀, hrho_fin, hc₀_nn, hΦ_rep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hΦ_diff hΦ_im_nn
  have hc₀_zero : c₀ = 0 :=
    nevanlinna_linear_growth_zero_of_finiteShift hφ hle_aff hlim_aff hrho_fin hc₀_nn hΦ_rep
  refine ⟨a, b, ha_pos, rho, hrho_fin, hCinv_mem, hH_diff, fun w hw ↦ ?_⟩
  simpa [Φ, H, Cinv, hc₀_zero] using hΦ_rep w hw

private lemma tendsto_nevanlinnaKernel_div_ray_zero (rho : Measure ℝ) [IsFiniteMeasure rho]
    {u : ℂ} (hu_im : 0 < u.im) (hu_norm : ‖u‖ = 1) :
    Tendsto (fun r : ℝ ↦ (∫ x, TauCeti.nevanlinnaKernel ((r : ℂ) * u) x ∂rho) / (r : ℂ))
      atTop (𝓝 0) := by
  have hrew : ∀ᶠ r : ℝ in atTop,
      (∫ x, TauCeti.nevanlinnaKernel ((r : ℂ) * u) x ∂rho) / (r : ℂ) =
      ∫ x, TauCeti.nevanlinnaKernel ((r : ℂ) * u) x / (r : ℂ) ∂rho := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _; rw [MeasureTheory.integral_div]
  refine Filter.Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
  rw [show (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) ∂rho by simp]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (1 + 1 / u.im) + 1 / u.im) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hru_im : ((r : ℂ) * u).im ≠ 0 := by
      rw [im_ofReal_mul]; exact (mul_pos (by linarith) hu_im).ne'
    exact ((TauCeti.continuous_nevanlinnaKernel hru_im).div_const _).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    refine Eventually.of_forall fun x ↦ ?_
    have hr_pos : 0 < r := by linarith
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hu_norm
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
      norm_num at h1; nlinarith
    have hden_sq : ‖(x : ℂ) - (r : ℂ) * u‖ ^ 2 = (x - r * u.re) ^ 2 + (r * u.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, normSq_apply]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, zero_sub]
      ring
    have hden_ge1 : r * u.im ≤ ‖(x : ℂ) - (r : ℂ) * u‖ := by
      have h1 : (r * u.im) ^ 2 ≤ ‖(x : ℂ) - (r : ℂ) * u‖ ^ 2 := by
        rw [hden_sq]; nlinarith [sq_nonneg (x - r * u.re)]
      nlinarith [norm_nonneg ((x : ℂ) - (r : ℂ) * u), mul_pos hr_pos hu_im]
    have hden_ge2 : |x| * u.im ≤ ‖(x : ℂ) - (r : ℂ) * u‖ := by
      have h1 : (|x| * u.im) ^ 2 ≤ ‖(x : ℂ) - (r : ℂ) * u‖ ^ 2 := by
        rw [hden_sq, mul_pow, sq_abs]
        have hident : (x - r * u.re) ^ 2 + (r * u.im) ^ 2 - x ^ 2 * u.im ^ 2 =
            (x * u.re - r) ^ 2 + (x ^ 2 - r ^ 2) * (1 - u.re ^ 2 - u.im ^ 2) := by ring
        rw [show (1 - u.re ^ 2 - u.im ^ 2 : ℝ) = 0 by linarith, mul_zero, add_zero] at hident
        nlinarith [sq_nonneg (x * u.re - r)]
      nlinarith [norm_nonneg ((x : ℂ) - (r : ℂ) * u), mul_nonneg (abs_nonneg x) hu_im.le]
    have hden_pos : 0 < ‖(x : ℂ) - (r : ℂ) * u‖ := lt_of_lt_of_le (mul_pos hr_pos hu_im) hden_ge1
    rw [TauCeti.nevanlinnaKernel_def, div_div, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    have hnum_le : ‖(1 : ℂ) + (x : ℂ) * ((r : ℂ) * u)‖ ≤ 1 + |x| * r :=
      (norm_add_le _ _).trans_eq <| by
        rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
    have h1_le : 1 / (‖(x : ℂ) - (r : ℂ) * u‖ * r) ≤ 1 / u.im := by
      rw [div_le_div_iff₀ (mul_pos hden_pos hr_pos) hu_im]; nlinarith [hden_ge1, hr]
    have h2_le : (|x| * r) / (‖(x : ℂ) - (r : ℂ) * u‖ * r) ≤ 1 / u.im := by
      rw [mul_div_mul_right _ _ hr_pos.ne', div_le_div_iff₀ hden_pos hu_im]; linarith [hden_ge2]
    calc ‖(1 : ℂ) + (x : ℂ) * ((r : ℂ) * u)‖ / (‖(x : ℂ) - (r : ℂ) * u‖ * r)
        ≤ (1 + |x| * r) / (‖(x : ℂ) - (r : ℂ) * u‖ * r) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hden_pos hr_pos).le
      _ = 1 / (‖(x : ℂ) - (r : ℂ) * u‖ * r) + (|x| * r) / (‖(x : ℂ) - (r : ℂ) * u‖ * r) :=
          add_div _ _ _
      _ ≤ 1 / u.im + 1 / u.im := add_le_add h1_le h2_le
      _ ≤ (1 + 1 / u.im) + 1 / u.im := by linarith
  · refine Eventually.of_forall fun x ↦ ?_
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_nhds.div_atTop tendsto_id :
          Tendsto (fun r : ℝ ↦ ((1 + |x|) / u.im) / r) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := by linarith
    have hden_ge : r * u.im ≤ ‖(x : ℂ) - (r : ℂ) * u‖ := by
      have h1 : r * u.im = |((x : ℂ) - (r : ℂ) * u).im| := by
        simp only [sub_im, ofReal_im, im_ofReal_mul, zero_sub, abs_neg,
          abs_of_pos (mul_pos hr_pos hu_im)]
      rw [h1]; exact Complex.abs_im_le_norm _
    rw [TauCeti.nevanlinnaKernel_def, div_div, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    have hnum : ‖(1 : ℂ) + (x : ℂ) * ((r : ℂ) * u)‖ ≤ (1 + |x|) * r :=
      ((norm_add_le _ _).trans_eq (by
        rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one])).trans
        (by nlinarith)
    calc ‖(1 : ℂ) + (x : ℂ) * ((r : ℂ) * u)‖ / (‖(x : ℂ) - (r : ℂ) * u‖ * r)
        ≤ ((1 + |x|) * r) / ((r * u.im) * r) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_right hden_ge hr_pos.le)
      _ = (1 + |x|) / u.im / r := by field_simp [hr_pos.ne', hu_im.ne']

/-- **Inscribed upper sectors of arbitrary angle `< π` for finite-shift semigroups**: if `φ` is of
finite shift and `BddBelow (koenigsImRange (koenigsDomain φ))` (i.e., `koenigsDomain φ` is contained
in an upper half-plane `{w | c < w.im}`), then for every `θ ∈ Ioo 0 π`, there exists `q : ℂ` such
that `(q + ·) '' openAngleSector 0 θ ⊆ koenigsDomain φ`. -/
theorem IsFiniteShiftSemigroup.exists_translate_openAngleSector_subset_of_bddBelow
    {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    (hbb : BddBelow (koenigsImRange (koenigsDomain φ)))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ koenigsDomain φ := by
  obtain ⟨a, b, ha_pos, rho, hrho_fin, hCinv_mem, hH_diff, hΦ_rep⟩ :=
    exists_nevanlinna_koenigs_rep_of_finiteShift hφ hbb
  let _ := hrho_fin
  obtain ⟨_, _, _, _, hΩ_star⟩ := isKoenigsDomain_iff.mp hφ.1.isKoenigsDomain_koenigsDomain.1
  let Cinv : ℂ → ℂ := fun u ↦ denjoyWolffPt φ * ((u - 1) / (u + 1))
  let H : ℂ → ℂ := fun w ↦ koenigsMap φ (Cinv (-I * w))
  let Φ : ℂ → ℂ := fun w ↦ (a : ℂ) * H w + (b : ℂ) * I - w
  set α : ℝ := (θ + Real.pi) / 2
  have hα_gt : θ < α := by dsimp [α]; linarith [hθ.2]
  have hα_lt : α < Real.pi := by dsimp [α]; linarith [hθ.2]
  set u : ℂ := Complex.exp ((α : ℂ) * I)
  have hu_im : 0 < u.im := by
    dsimp [u]; rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (hθ.1.trans hα_gt) hα_lt
  have hPhi_div_tendsto : Tendsto (fun r : ℝ ↦ Φ ((r : ℂ) * u) / (r : ℂ)) atTop (𝓝 0) := by
    have hconst_tendsto : Tendsto (fun r : ℝ ↦ ((Φ I).re : ℂ) / (r : ℂ)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)
    have hsum := (tendsto_nevanlinnaKernel_div_ray_zero rho hu_im
      (Complex.norm_exp_ofReal_mul_I α)).add hconst_tendsto
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hru_mem : (r : ℂ) * u ∈ UpperHalfPlane.upperHalfPlaneSet := by
      rw [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq, im_ofReal_mul]; exact mul_pos hr hu_im
    have heq := congrArg (· / (r : ℂ)) (hΦ_rep ((r : ℂ) * u) hru_mem)
    simpa [Φ, H, Cinv, add_div] using heq.symm
  have hH_div_tendsto :
      Tendsto (fun r : ℝ ↦ H ((r : ℂ) * u) / (r : ℂ)) atTop (𝓝 ((a⁻¹ : ℝ) * u)) := by
    have h1 : Tendsto (fun r : ℝ ↦
        (u + Φ ((r : ℂ) * u) / (r : ℂ) - ((b : ℂ) * I) / (r : ℂ)) / (a : ℂ))
        atTop (𝓝 ((u + 0 - 0) / (a : ℂ))) := by
      refine ((tendsto_const_nhds.add hPhi_div_tendsto).sub ?_).div_const (a : ℂ)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)
    rw [show (u + 0 - 0) / (a : ℂ) = (a⁻¹ : ℝ) * u by
      rw [add_zero, sub_zero, div_eq_inv_mul, ofReal_inv]] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have ha_ne_c : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha_pos.ne'
    dsimp [Φ]; field_simp [hr_ne, ha_ne_c]; ring
  have hsin_diff_neg : Real.sin (θ - α) < 0 := by
    rw [show θ - α = -(α - θ) by ring, Real.sin_neg]
    have hpos_sin : 0 < Real.sin (α - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1])
    linarith
  have hlim_im : Tendsto (fun r : ℝ ↦ (H ((r : ℂ) * u)).im / r) atTop (𝓝 (a⁻¹ * u.im)) := by
    have h1 := Complex.continuous_im.tendsto _ |>.comp hH_div_tendsto
    rw [show ((a⁻¹ : ℝ) * u).im = a⁻¹ * u.im by simp] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
    dsimp only [Function.comp_apply]; rw [div_ofReal_im]
  have hlim_slope : Tendsto (fun r : ℝ ↦
      ((H ((r : ℂ) * u)).re * Real.sin θ - (H ((r : ℂ) * u)).im * Real.cos θ) / r)
      atTop (𝓝 (a⁻¹ * Real.sin (θ - α))) := by
    have hre := Complex.continuous_re.tendsto _ |>.comp hH_div_tendsto
    rw [show ((a⁻¹ : ℝ) * u).re = a⁻¹ * u.re by simp] at hre
    have hcomb := (hre.mul_const (Real.sin θ)).sub (hlim_im.mul_const (Real.cos θ))
    have htrig : a⁻¹ * u.re * Real.sin θ - a⁻¹ * u.im * Real.cos θ = a⁻¹ * Real.sin (θ - α) := by
      rw [show u.re = Real.cos α from Complex.exp_ofReal_mul_I_re α,
        show u.im = Real.sin α from Complex.exp_ofReal_mul_I_im α, Real.sin_sub]; ring
    rw [htrig] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
    dsimp only [Function.comp_apply]; rw [div_ofReal_re]; ring
  have hev1 := hlim_im.eventually (Ioi_mem_nhds (show (a⁻¹ * u.im) / 2 < a⁻¹ * u.im by
    have : 0 < a⁻¹ * u.im := by positivity
    linarith))
  have hev2 := hlim_slope.eventually (Iio_mem_nhds (show a⁻¹ * Real.sin (θ - α) < 0 from
    mul_neg_of_pos_of_neg (inv_pos.mpr ha_pos) hsin_diff_neg))
  obtain ⟨R, hR⟩ := ((hev1.and hev2).and (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
  have hR_pos : 0 < R := (hR R le_rfl).2
  set y₀ : ℝ := (H ((R : ℂ) * u)).im
  set x₀ : ℝ := max (y₀ * Real.cos θ / Real.sin θ) 0 + 1
  set q₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  refine ⟨q₀, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hv_im : 0 < v.im :=
    mem_openAngleSector_zero_pi_iff.mp (openAngleSector_mono le_rfl hθ.2.le hv)
  have hv_slope : v.im * Real.cos θ < v.re * Real.sin θ := by
    have hv_mem := mem_openAngleSector_iff.mp hv
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_mem.1
    have hdiff : v.re * Real.sin θ - v.im * Real.cos θ = ‖v‖ * Real.sin (θ - v.arg) := by
      rw [show v.re = ‖v‖ * Real.cos v.arg by
          rw [Complex.cos_arg hv_mem.1]; field_simp [hnorm_pos.ne'],
        show v.im = ‖v‖ * Real.sin v.arg by rw [Complex.sin_arg]; field_simp [hnorm_pos.ne'],
        Real.sin_sub]; ring
    have hsin_pos : 0 < Real.sin (θ - v.arg) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hv_mem.2.2]) (by linarith [hv_mem.2.1, hθ.2])
    linarith [mul_pos hnorm_pos hsin_pos]
  have hγ_cont : ContinuousOn (fun r : ℝ ↦ (H ((r : ℂ) * u)).im) (Ici R) := by
    refine Complex.continuous_im.comp_continuousOn (hH_diff.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun r hr ↦ ?_)
    rw [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq, im_ofReal_mul]
    exact mul_pos (hR_pos.trans_le hr) hu_im
  set R' : ℝ := max R (2 * (y₀ + v.im) / (a⁻¹ * u.im) + 1)
  have hRR' : R ≤ R' := le_max_left _ _
  have hR'_gt : y₀ + v.im < (H ((R' : ℂ) * u)).im := by
    have hmul := (lt_div_iff₀ (hR_pos.trans_le hRR')).mp (hR R' hRR').1.1
    have h2 : 2 * (y₀ + v.im) / (a⁻¹ * u.im) < R' := by
      linarith [le_max_right R (2 * (y₀ + v.im) / (a⁻¹ * u.im) + 1)]
    have h3 : 2 * (y₀ + v.im) < R' * (a⁻¹ * u.im) := by rwa [div_lt_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨r, hr_Icc, hr_im⟩ := intermediate_value_Icc hRR' (hγ_cont.mono Icc_subset_Ici_self)
    ⟨by dsimp [y₀]; linarith, hR'_gt.le⟩
  have hr_ge : R ≤ r := hr_Icc.1
  have hr_slope : (H ((r : ℂ) * u)).re * Real.sin θ - (H ((r : ℂ) * u)).im * Real.cos θ < 0 :=
    (div_neg_iff.mp (hR r hr_ge).1.2).elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.1)
  have hre_lt : (H ((r : ℂ) * u)).re < (q₀ + v).re := by
    have hx₀_ge : y₀ * Real.cos θ < x₀ * Real.sin θ := by
      rw [← div_lt_iff₀ hsin_θ]; dsimp [x₀]; linarith [le_max_left (y₀ * Real.cos θ / Real.sin θ) 0]
    have hsum_gt : (y₀ + v.im) * Real.cos θ < (x₀ + v.re) * Real.sin θ := by linarith
    rw [← hr_im] at hsum_gt
    have hprod_lt : (H ((r : ℂ) * u)).re * Real.sin θ < (q₀ + v).re * Real.sin θ := by
      rw [show (q₀ + v).re = x₀ + v.re by simp [q₀]]; linarith
    exact lt_of_mul_lt_mul_right hprod_lt hsin_θ.le
  have hmem_r : H ((r : ℂ) * u) ∈ koenigsDomain φ :=
    ⟨Cinv (-I * ((r : ℂ) * u)),
      hCinv_mem _ (by rw [im_ofReal_mul]; exact mul_pos (hR_pos.trans_le hr_ge) hu_im), rfl⟩
  have hshift := hΩ_star _ hmem_r ((q₀ + v).re - (H ((r : ℂ) * u)).re) (by linarith)
  rwa [show H ((r : ℂ) * u) + (((q₀ + v).re - (H ((r : ℂ) * u)).re : ℝ) : ℂ) = q₀ + v from
    Complex.ext (by simp) (by simp [q₀, hr_im])] at hshift

/-- **Inner argument of a finite-shift semigroup**: if `φ` is of finite shift with
`BddBelow (koenigsImRange (koenigsDomain φ))`, then `innerArg (koenigsDomain φ) = π`. -/
theorem IsFiniteShiftSemigroup.innerArg_eq_pi {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    (hbb : BddBelow (koenigsImRange (koenigsDomain φ))) :
    innerArg (koenigsDomain φ) = Real.pi := by
  apply le_antisymm (innerArg_le_pi _)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set θ := max (Real.pi / 2) (Real.pi - ε / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (half_pos Real.pi_pos) (le_max_left _ _)
  have hθ_lt : θ < Real.pi := max_lt (by linarith [Real.pi_pos]) (by linarith)
  obtain ⟨q, hq⟩ := hφ.exists_translate_openAngleSector_subset_of_bddBelow hbb ⟨hθ_pos, hθ_lt⟩
  have hle : θ ≤ innerArg (koenigsDomain φ) := by
    rw [innerArg_def]
    refine le_csSup ⟨Real.pi, by rintro α (rfl | ⟨hα, _⟩); exacts [Real.pi_pos.le, hα.2]⟩
      (Or.inr ⟨⟨hθ_pos, hθ_lt.le⟩, q, hq⟩)
  linarith [le_max_right (Real.pi / 2) (Real.pi - ε / 2)]

/-- **Outer argument of a finite-shift semigroup**: if `φ` is of finite shift with
`BddBelow (koenigsImRange (koenigsDomain φ))`, then `outerArg (koenigsDomain φ) = π`. -/
theorem IsFiniteShiftSemigroup.outerArg_eq_pi {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ)
    (hbb : BddBelow (koenigsImRange (koenigsDomain φ))) :
    outerArg (koenigsDomain φ) = Real.pi := by
  obtain ⟨c, hc⟩ := hbb
  have hsub_uhp : koenigsDomain φ ⊆ (((c - 1 : ℝ) : ℂ) * I + ·) '' openAngleSector 0 Real.pi := by
    intro w hw
    refine ⟨w - ((c - 1 : ℝ) : ℂ) * I, mem_openAngleSector_zero_pi_iff.mpr ?_, by ring⟩
    have hle : c ≤ w.im := hc ⟨w, hw, rfl⟩
    simp; linarith
  apply le_antisymm (outerArg_le_pi_of_subset_uhp hsub_uhp)
  rw [← hφ.innerArg_eq_pi ⟨c, hc⟩]
  exact innerArg_le_outerArg_of_subset_uhp hsub_uhp

end FiniteShiftGeometry

end Complex
