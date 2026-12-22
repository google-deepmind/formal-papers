/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Bohr Majorant, Subdisk Area Functional, and Wiener's Coefficient Inequality

Foundational complex-analytic API on `Metric.ball (0 : ℂ) 1` for Bohr's power-series inequality
and its geometric area refinements: Maclaurin coefficients `Complex.taylorCoeffAtZero`, unit-disc
self-maps `Complex.IsUnitDiscSelfMap` and `Complex.IsBoundedByOneOnDisc` (with maximum-modulus
dichotomy), the Bohr majorant `Complex.bohrMajorant` and multiplicity-counted subdisk area
`Complex.discSubdiskArea` (with exact Parseval series formula), Schwarz–Pick / $H^2$ Parseval /
Wiener coefficient bounds, and the extremal Möbius maps `Complex.bohrExtremal`.

## Main declarations

* `Complex.taylorCoeffAtZero`, `Complex.hasSum_taylorCoeffAtZero_mul_pow`,
  `Complex.summable_norm_taylorCoeffAtZero_mul_pow`,
  `Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow`,
  `Complex.summable_mul_norm_taylorCoeffAtZero_sq_mul_pow`: Maclaurin coefficients and radial
  summability on `Metric.ball (0 : ℂ) 1`.
* `Complex.IsUnitDiscSelfMap`, `Complex.IsBoundedByOneOnDisc`,
  `Complex.IsBoundedByOneOnDisc.isUnitDiscSelfMap_or_eqOn_const`,
  `Complex.IsBoundedByOneOnDisc.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one`: unit-disc self-maps
  and maximum-modulus dichotomy.
* `Complex.bohrMajorant`, `Complex.norm_apply_le_bohrMajorant`, `Complex.discSubdiskArea`,
  `Complex.discSubdiskArea_div_pi_eq_tsum`, `Complex.discSubdiskArea_div_pi_eq_tsum_succ`:
  Bohr majorant, subdisk area functional, and exact Parseval series formula.
* `Complex.IsBoundedByOneOnDisc.norm_apply_le`,
  `Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_sq_le_one`,
  `Complex.IsBoundedByOneOnDisc.norm_taylorCoeffAtZero_le`,
  `Complex.IsBoundedByOneOnDisc.discSubdiskArea_div_pi_le`: Schwarz–Pick origin bound, $H^2$
  Parseval bound, Wiener's coefficient inequality, and subdisk area upper bound.
* `Complex.bohrExtremal`, `Complex.isUnitDiscSelfMap_bohrExtremal`,
  `Complex.taylorCoeffAtZero_bohrExtremal_succ`, `Complex.bohrMajorant_bohrExtremal`,
  `Complex.discSubdiskArea_bohrExtremal_div_pi`: extremal Möbius automorphisms.

## References

* Goutam Haldar, Rakesh Sarkar, Sujoy Majumder, Abhijit Banerjee, *Bohr type inequalities with
  one parameter for the class of self analytic maps on unit disc*, arXiv:2608.09172 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

/-! ### Section 1: Maclaurin Coefficients on the Unit Disc -/

section TaylorCoeff

/-- The $k$-th Maclaurin (Taylor at `0`) coefficient $(k!)^{-1} f^{(k)}(0)$ of `f : ℂ → ℂ`. -/
noncomputable def taylorCoeffAtZero (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

/-- Definitional expansion of `Complex.taylorCoeffAtZero`. -/
theorem taylorCoeffAtZero_def (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeffAtZero f k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := rfl

/-- The `0`-th Maclaurin coefficient of `f` is `f 0`. -/
@[simp, grind =]
theorem taylorCoeffAtZero_zero (f : ℂ → ℂ) : taylorCoeffAtZero f 0 = f 0 := by
  simp [taylorCoeffAtZero]

/-- The `1`-st Maclaurin coefficient of `f` is `deriv f 0`. -/
@[simp, grind =]
theorem taylorCoeffAtZero_one (f : ℂ → ℂ) : taylorCoeffAtZero f 1 = deriv f 0 := by
  simp [taylorCoeffAtZero]

/-- Functions agreeing on `Metric.ball (0 : ℂ) 1` have identical Maclaurin coefficients. -/
theorem taylorCoeffAtZero_congr {f₁ f₂ : ℂ → ℂ} (h : EqOn f₁ f₂ (ball 0 1)) (k : ℕ) :
    taylorCoeffAtZero f₁ k = taylorCoeffAtZero f₂ k := by
  have hev : f₁ =ᶠ[𝓝 0] f₂ := eventuallyEq_of_mem (ball_mem_nhds 0 zero_lt_one) h
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def, (hev.iteratedDeriv k).eq_of_nhds]

/-- Maclaurin coefficients of a constant function `fun _ ↦ c`. -/
@[simp]
theorem taylorCoeffAtZero_const (c : ℂ) (k : ℕ) :
    taylorCoeffAtZero (fun _ ↦ c) k = if k = 0 then c else 0 := by
  rw [taylorCoeffAtZero_def, iteratedDeriv_const]; split_ifs with hk <;> simp [hk]

/-- Maclaurin coefficients of `id : ℂ → ℂ`. -/
@[simp, grind =]
theorem taylorCoeffAtZero_id (k : ℕ) :
    taylorCoeffAtZero id k = if k = 1 then 1 else 0 := by
  rw [taylorCoeffAtZero_def, ← iteratedDerivWithin_univ,
    iteratedDerivWithin_id (mem_univ 0) uniqueDiffOn_univ]
  rcases k with _ | _ | k <;> simp

/-- Maclaurin coefficients of `fun z : ℂ ↦ z`. -/
@[simp, grind =]
theorem taylorCoeffAtZero_fun_id (k : ℕ) :
    taylorCoeffAtZero (fun z ↦ z) k = if k = 1 then 1 else 0 := taylorCoeffAtZero_id k

/-- Maclaurin expansion of a function holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffAtZero_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball 0 1) :
    HasSum (fun k : ℕ ↦ taylorCoeffAtZero f k * z ^ k) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun k ↦ by
    simp only [taylorCoeffAtZero_def, sub_zero, smul_eq_mul]; ring

private lemma taylorCoeffAtZero_eq_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) (k : ℕ) :
    taylorCoeffAtZero f k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <| h.mono fun z hz ↦ by
    rw [zero_add]; exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

/-- Precomposing a holomorphic function on `Metric.ball (0 : ℂ) 1` with `z ↦ u * z` (`‖u‖ ≤ 1`)
multiplies the $k$-th Maclaurin coefficient by `u ^ k`. -/
theorem taylorCoeffAtZero_comp_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {u : ℂ} (hu : ‖u‖ ≤ 1) (k : ℕ) :
    taylorCoeffAtZero (fun z ↦ f (u * z)) k = u ^ k * taylorCoeffAtZero f k := by
  refine taylorCoeffAtZero_eq_of_hasSum (f := fun z ↦ f (u * z))
    (c := fun n ↦ u ^ n * taylorCoeffAtZero f n) ?_ k
  filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have huz : u * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt (mem_ball_zero_iff.mp hz)
  exact (hasSum_taylorCoeffAtZero_mul_pow hf huz).congr_fun fun n ↦ by rw [mul_pow]; ring

/-- Maclaurin coefficients of `deriv f` for a function holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffAtZero_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (k : ℕ) :
    taylorCoeffAtZero (deriv f) k = (k + 1 : ℂ) * taylorCoeffAtZero f (k + 1) := by
  have hdf : EqOn (derivWithin f (ball 0 1)) (deriv f) (ball 0 1) := fun z hz ↦
    ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasDerivWithinAt).derivWithin
      (isOpen_ball.uniqueDiffWithinAt hz)
  have hit : iteratedDeriv k (deriv f) 0 = iteratedDeriv (k + 1) f 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    rw [← iteratedDerivWithin_of_isOpen isOpen_ball h0, ← iteratedDerivWithin_congr hdf h0,
      ← iteratedDerivWithin_succ', iteratedDerivWithin_of_isOpen isOpen_ball h0]
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def, hit, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0)]

private lemma exists_norm_taylorCoeffAtZero_mul_pow_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖taylorCoeffAtZero f k‖ * ρ ^ k ≤ C := by
  have hmem : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0.le]; exact hρ1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_norm_zero.comp
    (hasSum_taylorCoeffAtZero_mul_pow hf hmem).summable.tendsto_atTop_zero) 1 zero_lt_one
  let S : Finset ℕ := insert 0 (Finset.range N)
  refine ⟨max 1 (S.sup' ⟨0, by simp [S]⟩ fun k ↦ ‖taylorCoeffAtZero f k‖ * ρ ^ k),
    zero_le_one.trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact (Finset.le_sup' (fun j ↦ ‖taylorCoeffAtZero f j‖ * ρ ^ j)
      (Finset.mem_insert_of_mem (Finset.mem_range.mpr hk))).trans (le_max_right _ _)
  · have hlt := hN k (not_lt.mp hk)
    rw [Function.comp_apply, Real.dist_0_eq_abs, abs_norm, norm_mul, norm_pow,
      Complex.norm_of_nonneg hρ0.le] at hlt
    exact hlt.le.trans (le_max_left _ _)

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `|r| < 1`, the radial majorant series
`∑' k, ‖taylorCoeffAtZero f k‖ * r ^ k` is summable. -/
theorem summable_norm_taylorCoeffAtZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * r ^ k := by
  obtain ⟨ρ, hρr, hρ1⟩ := exists_between hr
  have hρ0 : 0 < ρ := (abs_nonneg r).trans_lt hρr
  have hq0 : 0 ≤ |r| / ρ := div_nonneg (abs_nonneg r) hρ0.le
  obtain ⟨C, _, hC⟩ := exists_norm_taylorCoeffAtZero_mul_pow_le hf hρ0 hρ1
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hq0 ((div_lt_one hρ0).mpr hρr)).mul_left C) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_pow,
    show ‖taylorCoeffAtZero f k‖ * |r| ^ k = (‖taylorCoeffAtZero f k‖ * ρ ^ k) * (|r| / ρ) ^ k by
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hρ0.ne')]]
  exact mul_le_mul_of_nonneg_right (hC k) (pow_nonneg hq0 k)

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `|r| < 1`, the squared radial series
`∑' k, ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k)` is summable. -/
theorem summable_norm_taylorCoeffAtZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) := by
  have hs := summable_norm_taylorCoeffAtZero_mul_pow hf (r := |r|) (by rwa [abs_abs])
  have hu : ∀ k : ℕ, 0 ≤ ‖taylorCoeffAtZero f k‖ * |r| ^ k := fun k ↦ by positivity
  refine Summable.of_nonneg_of_le (fun k ↦ by rw [pow_mul]; positivity)
    (fun k ↦ ?_) (hs.mul_left (∑' j : ℕ, ‖taylorCoeffAtZero f j‖ * |r| ^ j))
  rw [show ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) = (‖taylorCoeffAtZero f k‖ * |r| ^ k) ^ 2 by
    rw [pow_mul r, ← sq_abs r, ← pow_mul |r|, mul_comm 2 k, pow_mul |r| k 2, ← mul_pow]]
  simpa [sq] using mul_le_mul_of_nonneg_right (hs.le_tsum k fun j _ ↦ hu j) (hu k)

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `|r| < 1`, the area-weighted radial series
`∑' k, (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k)` is summable. -/
theorem summable_mul_norm_taylorCoeffAtZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) := by
  obtain ⟨ρ, hρr, hρ1⟩ := exists_between hr
  have hρ0 : 0 < ρ := (abs_nonneg r).trans_lt hρr
  have hq0 : 0 ≤ (|r| / ρ) ^ 2 := sq_nonneg _
  have hq1 : ‖(|r| / ρ) ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    exact pow_lt_one₀ (div_nonneg (abs_nonneg r) hρ0.le) ((div_lt_one hρ0).mpr hρr) two_ne_zero
  obtain ⟨C, _, hC⟩ := exists_norm_taylorCoeffAtZero_mul_pow_le hf hρ0 hρ1
  refine Summable.of_norm_bounded
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq1).mul_left (C ^ 2)) fun k ↦ ?_
  rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity),
    show (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) =
      (‖taylorCoeffAtZero f k‖ * ρ ^ k) ^ 2 * ((k : ℝ) ^ 1 * ((|r| / ρ) ^ 2) ^ k) by
      have hne : (ρ ^ 2) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero 2 hρ0.ne')
      rw [pow_one, pow_mul r, ← sq_abs r, div_pow, div_pow, mul_pow, ← pow_mul ρ, mul_comm k 2,
        pow_mul ρ]; field_simp [hne]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hC k) 2) (by positivity)

/-- Shifted (`k + 1`) form of `summable_mul_norm_taylorCoeffAtZero_sq_mul_pow`. -/
theorem summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) :=
  ((summable_nat_add_iff 1).mpr
    (summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hf hr)).congr fun k ↦ by push_cast; rfl
end TaylorCoeff

/-! ### Section 2: Unit-Disc Self-Map Classes and Maximum-Modulus Dichotomy -/

section SelfMaps

/-- Predicate stating that `f : ℂ → ℂ` is a holomorphic self-map of `Metric.ball (0 : ℂ) 1`. -/
def IsUnitDiscSelfMap (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1)

/-- Definitional expansion of `Complex.IsUnitDiscSelfMap`. -/
theorem isUnitDiscSelfMap_def (f : ℂ → ℂ) :
    IsUnitDiscSelfMap f = (DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1)) := rfl

@[simp, grind =]
theorem isUnitDiscSelfMap_iff {f : ℂ → ℂ} :
    IsUnitDiscSelfMap f ↔ DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) :=
  Iff.rfl

/-- Predicate stating that `f : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` and maps
`Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`. -/
def IsBoundedByOneOnDisc (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (closedBall 0 1)

/-- Definitional expansion of `Complex.IsBoundedByOneOnDisc`. -/
theorem isBoundedByOneOnDisc_def (f : ℂ → ℂ) :
    IsBoundedByOneOnDisc f =
      (DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (closedBall 0 1)) := rfl

@[simp, grind =]
theorem isBoundedByOneOnDisc_iff {f : ℂ → ℂ} :
    IsBoundedByOneOnDisc f ↔
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (closedBall 0 1) := Iff.rfl

/-- A unit-disc self-map is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscSelfMap.differentiableOn {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) :
    DifferentiableOn ℂ f (ball 0 1) := hf.1

/-- A unit-disc self-map sends `Metric.ball (0 : ℂ) 1` into itself. -/
theorem IsUnitDiscSelfMap.mapsTo {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) :
    MapsTo f (ball 0 1) (ball 0 1) := hf.2

/-- Pointwise strict modulus bound `‖f z‖ < 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscSelfMap.norm_lt_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf.2 hz)

/-- Pointwise weak modulus bound `‖f z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscSelfMap.norm_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ ≤ 1 := (hf.norm_lt_one hz).le

/-- At the origin, a unit-disc self-map satisfies `‖f 0‖ < 1`. -/
theorem IsUnitDiscSelfMap.norm_apply_zero_lt_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) :
    ‖f 0‖ < 1 := hf.norm_lt_one (mem_ball_self zero_lt_one)

/-- At the origin, a unit-disc self-map satisfies `‖f 0‖ ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_apply_zero_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) :
    ‖f 0‖ ≤ 1 := hf.norm_apply_zero_lt_one.le

/-- Every open unit-disc self-map is bounded by `1` on the unit disc. -/
theorem IsUnitDiscSelfMap.isBoundedByOneOnDisc {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) :
    IsBoundedByOneOnDisc f := ⟨hf.1, fun _ hz ↦ ball_subset_closedBall (hf.2 hz)⟩

/-- Congruence of `IsUnitDiscSelfMap` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscSelfMap.congr {f g : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    (hfg : EqOn f g (ball 0 1)) : IsUnitDiscSelfMap g := ⟨hf.1.congr hfg.symm, hf.2.congr hfg⟩

private lemma mapsTo_ball_const_mul {u : ℂ} (hu : ‖u‖ ≤ 1) :
    MapsTo (fun z : ℂ ↦ u * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt (mem_ball_zero_iff.mp hz)

private lemma mapsTo_ball_pow {n : ℕ} (hn : 1 ≤ n) :
    MapsTo (fun z : ℂ ↦ z ^ n) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)

/-- Precomposing a unit-disc self-map with `z ↦ u * z` (`‖u‖ ≤ 1`) yields a unit-disc self-map. -/
theorem IsUnitDiscSelfMap.comp_mul {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : IsUnitDiscSelfMap (fun z ↦ f (u * z)) :=
  ⟨hf.1.comp (differentiable_id.const_mul u).differentiableOn (mapsTo_ball_const_mul hu),
    hf.2.comp (mapsTo_ball_const_mul hu)⟩

/-- Precomposing a unit-disc self-map with `z ↦ z ^ n` (`1 ≤ n`) yields a unit-disc self-map. -/
theorem IsUnitDiscSelfMap.comp_pow {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {n : ℕ}
    (hn : 1 ≤ n) : IsUnitDiscSelfMap (fun z ↦ f (z ^ n)) :=
  ⟨hf.1.comp (differentiable_id.pow n).differentiableOn (mapsTo_ball_pow hn),
    hf.2.comp (mapsTo_ball_pow hn)⟩

/-- A function in `IsBoundedByOneOnDisc` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedByOneOnDisc.differentiableOn {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) :
    DifferentiableOn ℂ f (ball 0 1) := hf.1

/-- A function in `IsBoundedByOneOnDisc` maps `Metric.ball (0 : ℂ) 1` into `closedBall 0 1`. -/
theorem IsBoundedByOneOnDisc.mapsTo {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) :
    MapsTo f (ball 0 1) (closedBall 0 1) := hf.2

/-- Pointwise modulus bound `‖f z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedByOneOnDisc.norm_le_one {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hf.2 hz)

/-- At the origin, `IsBoundedByOneOnDisc f` implies `‖f 0‖ ≤ 1`. -/
theorem IsBoundedByOneOnDisc.norm_apply_zero_le_one {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) :
    ‖f 0‖ ≤ 1 := hf.norm_le_one (mem_ball_self zero_lt_one)

/-- Congruence of `IsBoundedByOneOnDisc` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedByOneOnDisc.congr {f g : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    (hfg : EqOn f g (ball 0 1)) : IsBoundedByOneOnDisc g := ⟨hf.1.congr hfg.symm, hf.2.congr hfg⟩

/-- Precomposing `f` with `z ↦ u * z` (`‖u‖ ≤ 1`) preserves `IsBoundedByOneOnDisc`. -/
theorem IsBoundedByOneOnDisc.comp_mul {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : IsBoundedByOneOnDisc (fun z ↦ f (u * z)) :=
  ⟨hf.1.comp (differentiable_id.const_mul u).differentiableOn (mapsTo_ball_const_mul hu),
    hf.2.comp (mapsTo_ball_const_mul hu)⟩

/-- Precomposing `f` with `z ↦ z ^ n` (`1 ≤ n`) preserves `IsBoundedByOneOnDisc`. -/
theorem IsBoundedByOneOnDisc.comp_pow {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {n : ℕ}
    (hn : 1 ≤ n) : IsBoundedByOneOnDisc (fun z ↦ f (z ^ n)) :=
  ⟨hf.1.comp (differentiable_id.pow n).differentiableOn (mapsTo_ball_pow hn),
    hf.2.comp (mapsTo_ball_pow hn)⟩

/-- The identity map is a holomorphic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem isUnitDiscSelfMap_id : IsUnitDiscSelfMap id := ⟨differentiableOn_id, mapsTo_id _⟩

/-- The zero map is a holomorphic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem isUnitDiscSelfMap_zero : IsUnitDiscSelfMap 0 :=
  ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩

/-- The constant map `2` is not bounded by `1` on the unit disc. -/
theorem not_isBoundedByOneOnDisc_const_two : ¬ IsBoundedByOneOnDisc (fun _ ↦ (2 : ℂ)) := fun h ↦ by
  have hle := h.norm_apply_zero_le_one; norm_num at hle

/-- Non-vacuity witness: `IsUnitDiscSelfMap` is inhabited. -/
theorem exists_isUnitDiscSelfMap : ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f := ⟨id, isUnitDiscSelfMap_id⟩

/-- Non-triviality witness: not every function `ℂ → ℂ` satisfies `IsUnitDiscSelfMap`. -/
theorem exists_not_isUnitDiscSelfMap : ∃ f : ℂ → ℂ, ¬ IsUnitDiscSelfMap f :=
  ⟨fun _ ↦ 2, fun h ↦ not_isBoundedByOneOnDisc_const_two h.isBoundedByOneOnDisc⟩

/-- **Maximum-modulus dichotomy** on the open unit disc: if `f` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1`, then either `IsUnitDiscSelfMap f`, or `f` is a unimodular
constant on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedByOneOnDisc.isUnitDiscSelfMap_or_eqOn_const {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) :
    IsUnitDiscSelfMap f ∨ ‖f 0‖ = 1 ∧ EqOn f (Function.const ℂ (f 0)) (ball 0 1) := by
  by_cases hself : IsUnitDiscSelfMap f
  · exact Or.inl hself
  · right
    have hnot : ¬ MapsTo f (ball 0 1) (ball 0 1) := fun hm ↦ hself ⟨hf.1, hm⟩
    rw [MapsTo] at hnot
    push Not at hnot
    obtain ⟨v, hv, hfv⟩ := hnot
    have hfv_eq : ‖f v‖ = 1 :=
      le_antisymm (hf.norm_le_one hv) (not_lt.mp (mem_ball_zero_iff.not.mp hfv))
    have hmax : IsMaxOn (norm ∘ f) (ball 0 1) v := fun z hz ↦ by
      simp only [Function.comp_apply, hfv_eq]; exact hf.norm_le_one hz
    have heq := Complex.eq_const_of_exists_max hf.1 hv hmax
    have hf0 : f 0 = f v := heq (mem_ball_self zero_lt_one)
    exact ⟨hf0.symm ▸ hfv_eq, hf0.symm ▸ heq⟩

/-- If `f` is bounded by `1` on `Metric.ball (0 : ℂ) 1` and `‖f 0‖ = 1`, then all higher
Maclaurin coefficients `taylorCoeffAtZero f k` (`1 ≤ k`) vanish. -/
theorem IsBoundedByOneOnDisc.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) (h0 : ‖f 0‖ = 1) {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffAtZero f k = 0 := by
  rcases hf.isUnitDiscSelfMap_or_eqOn_const with hself | ⟨_, heq⟩
  · exact absurd h0 hself.norm_apply_zero_lt_one.ne
  · rw [taylorCoeffAtZero_congr heq k]
    change taylorCoeffAtZero (fun _ ↦ f 0) k = 0
    simp [show k ≠ 0 by omega]

end SelfMaps

/-! ### Section 3: Bohr Majorant and Multiplicity-Counted Subdisk Area -/

section MajorantAndArea

/-- The Bohr majorant series $M_f(r) = \sum_{k=0}^\infty |a_k| r^k$ of `f : ℂ → ℂ` at radius `r`. -/
noncomputable def bohrMajorant (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, ‖taylorCoeffAtZero f k‖ * r ^ k

/-- Definitional expansion of `Complex.bohrMajorant`. -/
theorem bohrMajorant_def (f : ℂ → ℂ) (r : ℝ) :
    bohrMajorant f r = ∑' k : ℕ, ‖taylorCoeffAtZero f k‖ * r ^ k := rfl

/-- At radius `0`, `bohrMajorant f 0 = ‖f 0‖`. -/
@[simp, grind =]
theorem bohrMajorant_zero (f : ℂ → ℂ) : bohrMajorant f 0 = ‖f 0‖ := by
  rw [bohrMajorant_def, show (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * (0 : ℝ) ^ k) =
    fun k : ℕ ↦ if k = 0 then ‖f 0‖ else 0 from funext fun k ↦ by cases k <;> simp, tsum_ite_eq]

/-- For `0 ≤ r`, `bohrMajorant f r` is nonnegative. -/
theorem bohrMajorant_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ bohrMajorant f r :=
  tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr k)

/-- Congruence of `bohrMajorant` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem bohrMajorant_congr {f₁ f₂ : ℂ → ℂ} (h : EqOn f₁ f₂ (ball 0 1)) (r : ℝ) :
    bohrMajorant f₁ r = bohrMajorant f₂ r := by
  simp_rw [bohrMajorant_def, taylorCoeffAtZero_congr h]

/-- Monotonicity of `bohrMajorant f` on `[0, 1)` for `f` holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem bohrMajorant_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    bohrMajorant f r₁ ≤ bohrMajorant f r₂ :=
  (summable_norm_taylorCoeffAtZero_mul_pow hf (by rw [abs_of_nonneg hr₁]; linarith)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr₁₂ k) (norm_nonneg _))
    (summable_norm_taylorCoeffAtZero_mul_pow hf (by rw [abs_of_nonneg (hr₁.trans hr₁₂)]; exact hr₂))

/-- Splitting off the constant term of `bohrMajorant f r` for `|r| < 1`. -/
theorem bohrMajorant_eq_norm_zero_add_tsum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr : |r| < 1) :
    bohrMajorant f r = ‖f 0‖ + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) := by
  rw [bohrMajorant_def, (summable_norm_taylorCoeffAtZero_mul_pow hf hr).tsum_eq_zero_add]; simp

/-- Pointwise triangle inequality `‖f z‖ ≤ bohrMajorant f ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_bohrMajorant {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ ≤ bohrMajorant f ‖z‖ := by
  have hz1 : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hs : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f k * z ^ k‖ :=
    (summable_norm_taylorCoeffAtZero_mul_pow hf hz1).congr fun k ↦ by rw [norm_mul, norm_pow]
  rw [← (hasSum_taylorCoeffAtZero_mul_pow hf hz).tsum_eq, bohrMajorant_def]
  exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr fun k ↦ by rw [norm_mul, norm_pow])

/-- Pointwise bound `‖f z - f 0‖ ≤ ∑' k, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem norm_sub_apply_zero_le_tsum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball 0 1) :
    ‖f z - f 0‖ ≤ ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1) := by
  have hz1 : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hsub : HasSum (fun k : ℕ ↦ taylorCoeffAtZero f (k + 1) * z ^ (k + 1)) (f z - f 0) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffAtZero_mul_pow hf hz)
  have hs : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1) * z ^ (k + 1)‖ :=
    ((summable_nat_add_iff 1).mpr (summable_norm_taylorCoeffAtZero_mul_pow hf hz1)).congr
      fun k ↦ by rw [norm_mul, norm_pow]
  rw [← hsub.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr fun k ↦ by rw [norm_mul, norm_pow])

/-- The multiplicity-counted subdisk area functional
$A_f(r) = \int_{|z| < r} |f'(z)|^2\,\mathrm{d}A(z)$ with respect to planar Lebesgue measure. -/
noncomputable def discSubdiskArea (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2

/-- Definitional expansion of `Complex.discSubdiskArea`. -/
theorem discSubdiskArea_def (f : ℂ → ℂ) (r : ℝ) :
    discSubdiskArea f r = ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 := rfl

/-- For `r ≤ 0`, `discSubdiskArea f r = 0`. -/
@[simp]
theorem discSubdiskArea_of_nonpos (f : ℂ → ℂ) {r : ℝ} (hr : r ≤ 0) :
    discSubdiskArea f r = 0 := by
  rw [discSubdiskArea_def, ball_eq_empty.mpr hr, setIntegral_empty]

/-- `discSubdiskArea f r` is always nonnegative. -/
theorem discSubdiskArea_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ discSubdiskArea f r :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Congruence of `discSubdiskArea` under equality on `Metric.ball (0 : ℂ) 1` for `r ≤ 1`. -/
theorem discSubdiskArea_congr {f₁ f₂ : ℂ → ℂ} (h : EqOn f₁ f₂ (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    discSubdiskArea f₁ r = discSubdiskArea f₂ r :=
  setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds (ball_subset_ball hr hz)) h).deriv_eq]

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `r < 1`, `z ↦ ‖deriv f z‖ ^ 2` is
Lebesgue-integrable on `Metric.ball (0 : ℂ) r`. -/
theorem integrableOn_norm_deriv_sq_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr : r < 1) : IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) (ball 0 r) := by
  by_cases hr0 : r ≤ 0
  · rw [ball_eq_empty.mpr hr0]; exact integrableOn_empty
  · exact ((((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
      (closedBall_subset_ball hr)).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

/-- Monotonicity of `discSubdiskArea f` in the radius on `(-∞, 1)`. -/
theorem discSubdiskArea_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {r₁ r₂ : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) : discSubdiskArea f r₁ ≤ discSubdiskArea f r₂ :=
  setIntegral_mono_set (integrableOn_norm_deriv_sq_ball hf hr₂)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (ball_subset_ball hr₁₂))

private lemma summable_bergman_coeff {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖taylorCoeffAtZero g k‖ ^ 2 * r ^ (2 * k + 2) / (k + 1 : ℝ) :=
  Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)) (by positivity))
    (fun k ↦ by rw [pow_add, mul_assoc]; exact div_le_self (by positivity) (by linarith))
    ((summable_norm_taylorCoeffAtZero_sq_mul_pow hg (by rwa [abs_of_nonneg hr0])).mul_right (r ^ 2))

private lemma setIntegral_ball_norm_sq_diskAreaMeasure_eq_tsum {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ z in ball (0 : ℂ) r, ‖g z‖ ^ 2 ∂diskAreaMeasure =
      ∑' k : ℕ, ‖taylorCoeffAtZero g k‖ ^ 2 * r ^ (2 * k + 2) / (k + 1 : ℝ) := by
  let c : ℕ → ℂ := taylorCoeffAtZero g
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ k ∈ Finset.range N, c k * z ^ k
  have hsum_r : Summable fun k : ℕ ↦ ‖c k‖ * r ^ k :=
    summable_norm_taylorCoeffAtZero_mul_pow hg (by rwa [abs_of_nonneg hr0])
  set M : ℝ := ∑' k : ℕ, ‖c k‖ * r ^ k
  have hS_bound : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) r, ‖S N z‖ ^ 2 ≤ M ^ 2 := fun N z hz ↦ by
    have hle : ‖S N z‖ ≤ M := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le k) (norm_nonneg _)).trans
      (hsum_r.sum_le_tsum (Finset.range N) fun k _ ↦
        mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ z in ball (0 : ℂ) r, ‖S N z‖ ^ 2 ∂diskAreaMeasure)
      atTop (𝓝 (∫ z in ball (0 : ℂ) r, ‖g z‖ ^ 2 ∂diskAreaMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const (M ^ 2))
      (fun N ↦ (ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_bound N z hz)
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦
        ((hasSum_taylorCoeffAtZero_mul_pow hg
          (ball_subset_ball hr1.le hz)).tendsto_sum_nat.norm).pow 2)
  have hint_mon : ∀ m n : ℕ,
      IntegrableOn (fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n))
        (ball 0 r) diskAreaMeasure := fun m n ↦ by
    have hc_cont : Continuous fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n) := by fun_prop
    exact (hc_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hint_S : ∀ N : ℕ, ∫ z in ball (0 : ℂ) r, ‖S N z‖ ^ 2 ∂diskAreaMeasure =
      ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * r ^ (2 * k + 2) / (k + 1 : ℝ) := fun N ↦ by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have hpt : ∀ z : ℂ, Complex.ofReal (‖S N z‖ ^ 2) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (star (c m) * c n) * (star (z ^ m) * z ^ n) := fun z ↦ by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
      simp only [S, star_sum, star_mul', star_pow]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint_mon m n]
    have hinner : ∀ m ∈ Finset.range N,
        (∫ z in ball (0 : ℂ) r, ∑ n ∈ Finset.range N,
          (star (c m) * c n) * (star (z ^ m) * z ^ n) ∂diskAreaMeasure) =
          Complex.ofReal (‖c m‖ ^ 2 * r ^ (2 * m + 2) / (m + 1 : ℝ)) := fun m hm ↦ by
      rw [integral_finsetSum _ fun n _ ↦ hint_mon m n]
      simp_rw [integral_const_mul, setIntegral_star_pow_mul_pow_diskAreaMeasure hr0 hr1.le,
        mul_ite, mul_zero, Finset.sum_ite_eq, hm]
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  simp_rw [hint_S] at hlim_int
  exact tendsto_nhds_unique hlim_int (summable_bergman_coeff hg hr0 hr1).hasSum.tendsto_sum_nat

/-- **Exact Parseval series formula for `discSubdiskArea` (`k + 1` indexing)**: for `f` holomorphic
on `Metric.ball (0 : ℂ) 1` and `0 ≤ r < 1`,
`discSubdiskArea f r / Real.pi = ∑' k, (k + 1) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2(k+1))`.
-/
theorem discSubdiskArea_div_pi_eq_tsum_succ {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discSubdiskArea f r / Real.pi =
      ∑' k : ℕ, (k + 1 : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := by
  have harea : ∫ z in ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂diskAreaMeasure =
      discSubdiskArea f r / Real.pi := by
    rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
      inter_eq_left.mpr (ball_subset_ball hr1.le), smul_eq_mul, inv_mul_eq_div, discSubdiskArea_def]
  rw [← harea, setIntegral_ball_norm_sq_diskAreaMeasure_eq_tsum
    (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn hr0 hr1]
  refine tsum_congr fun k ↦ ?_
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [taylorCoeffAtZero_deriv hf k, norm_mul, mul_pow,
    show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg hk1_pos.le, show 2 * k + 2 = 2 * (k + 1) by ring]
  field_simp [hk1_pos.ne']

/-- **Exact Parseval series formula for `discSubdiskArea`**: for `f` holomorphic on
`Metric.ball (0 : ℂ) 1` and `0 ≤ r < 1`,
`discSubdiskArea f r / Real.pi = ∑' k, k * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k)`. -/
theorem discSubdiskArea_div_pi_eq_tsum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discSubdiskArea f r / Real.pi =
      ∑' k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) := by
  rw [discSubdiskArea_div_pi_eq_tsum_succ hf hr0 hr1,
    (summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hf
      (by rwa [abs_of_nonneg hr0])).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]; exact tsum_congr fun k ↦ by push_cast; rfl

end MajorantAndArea

/-! ### Section 4: Schwarz–Pick Origin Bound, $H^2$ Parseval Bound, and Wiener's Inequality -/

section SchwarzPickAndWiener

private lemma norm_moebius_inv_le {ξ a : ℂ} (hξ : ‖ξ‖ < 1) (ha : ‖a‖ < 1) :
    ‖(ξ + a) / (1 + conj a * ξ)‖ ≤ (‖ξ‖ + ‖a‖) / (1 + ‖ξ‖ * ‖a‖) := by
  have hden1 : 0 < ‖1 + conj a * ξ‖ := by
    simpa [map_neg, neg_mul, sub_neg_eq_add] using
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hξ.le (w := -a)
        (by simpa using ha)
  rw [norm_div, div_le_div_iff₀ hden1 (by positivity),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow]
  set t : ℝ := (conj a * ξ).re
  have ht : t ≤ ‖a‖ * ‖ξ‖ :=
    (Complex.re_le_norm (conj a * ξ)).trans_eq (by rw [norm_mul, norm_conj])
  have hsq1 : ‖ξ + a‖ ^ 2 = ‖ξ‖ ^ 2 + ‖a‖ ^ 2 + 2 * t := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      t, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hsq2 : ‖1 + conj a * ξ‖ ^ 2 = 1 + ‖a‖ ^ 2 * ‖ξ‖ ^ 2 + 2 * t := by
    rw [show ‖a‖ ^ 2 * ‖ξ‖ ^ 2 = ‖conj a * ξ‖ ^ 2 by rw [norm_mul, norm_conj, mul_pow]]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, t]; ring
  rw [hsq1, hsq2]
  have hpos : 0 ≤ 2 * (‖a‖ * ‖ξ‖ - t) * (1 - ‖a‖ ^ 2) * (1 - ‖ξ‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht))
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hξ).le
  linarith [show (‖ξ‖ + ‖a‖) ^ 2 * (1 + ‖a‖ ^ 2 * ‖ξ‖ ^ 2 + 2 * t) -
    (‖ξ‖ ^ 2 + ‖a‖ ^ 2 + 2 * t) * (1 + ‖ξ‖ * ‖a‖) ^ 2 =
      2 * (‖a‖ * ‖ξ‖ - t) * (1 - ‖a‖ ^ 2) * (1 - ‖ξ‖ ^ 2) by ring]

/-- **Schwarz–Pick origin bound** for holomorphic unit-disc self-maps:
`‖f z‖ ≤ (‖z‖ + ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscSelfMap.norm_apply_le {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖z‖ + ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖) := by
  have ha : ‖f 0‖ < 1 := hf.norm_apply_zero_lt_one
  let ξ : ℂ := (f z - f 0) / (1 - conj (f 0) * f z)
  have hξ_le : ‖ξ‖ ≤ ‖z‖ := by
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hf.1 hf.2 hz (mem_ball_self zero_lt_one)
    rwa [TauCeti.pseudoHyperbolicExpr_zero_right, TauCeti.pseudoHyperbolicExpr_def] at hsp
  have hinv : (ξ + f 0) / (1 + conj (f 0) * ξ) = f z := by
    simpa [ξ, map_neg, neg_mul, sub_neg_eq_add] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (hf.mapsTo hz)
  rw [← hinv]
  refine (norm_moebius_inv_le (hξ_le.trans_lt (mem_ball_zero_iff.mp hz)) ha).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (‖z‖ - ‖ξ‖) * (1 - ‖f 0‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hξ_le) (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le
  nlinarith

/-- **Schwarz–Pick origin bound** for functions in `IsBoundedByOneOnDisc`:
`‖f z‖ ≤ (‖z‖ + ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedByOneOnDisc.norm_apply_le {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖z‖ + ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖) := by
  rcases hf.isUnitDiscSelfMap_or_eqOn_const with hself | ⟨hf0, heq⟩
  · exact hself.norm_apply_le hz
  · rw [heq hz, Function.const_apply, hf0, mul_one, add_comm 1 ‖z‖,
      div_self (by positivity : ‖z‖ + 1 ≠ 0)]

private lemma sum_norm_taylorCoeffAtZero_sq_le_one {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    (s : Finset ℕ) : ∑ k ∈ s, ‖taylorCoeffAtZero f k‖ ^ 2 ≤ 1 := by
  have hann : ∀ R ∈ Ioo (0 : ℝ) 1,
      ∑ k ∈ s, (‖taylorCoeffAtZero f k‖ ^ 2 / (k + 1 : ℝ)) *
        (∑ i ∈ Finset.range (k + 1), (R ^ 2) ^ i * (R ^ 4) ^ (k - i)) ≤ 1 := by
    rintro R ⟨hR0, hR1⟩
    set r : ℝ := R ^ 2
    have hr0 : 0 ≤ r := sq_nonneg R
    have hrR : r < R := by nlinarith
    have hdiff_pos : 0 < R ^ 2 - r ^ 2 :=
      sub_pos.mpr (pow_lt_pow_left₀ hrR hr0 two_ne_zero)
    have hint_R : IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ 2) (ball 0 R) diskAreaMeasure :=
      (((hf.1.continuousOn.mono (closedBall_subset_ball hR1)).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hone : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        ∫ _ in ball (0 : ℂ) ρ, (1 : ℝ) ∂diskAreaMeasure = ρ ^ 2 := fun ρ hρ0 hρ1 ↦ by
      have h := congrArg Complex.re (setIntegral_star_pow_mul_pow_diskAreaMeasure hρ0 hρ1 0 0)
      simpa [← Complex.ofReal_pow] using h
    have hint_diff : ∫ z in ball (0 : ℂ) R, ‖f z‖ ^ 2 ∂diskAreaMeasure -
        ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure ≤ R ^ 2 - r ^ 2 := by
      have hunion : ∀ g : ℂ → ℝ, IntegrableOn g (ball 0 R) diskAreaMeasure →
          ∫ z in ball (0 : ℂ) R, g z ∂diskAreaMeasure =
            ∫ z in ball (0 : ℂ) R \ ball (0 : ℂ) r, g z ∂diskAreaMeasure +
              ∫ z in ball (0 : ℂ) r, g z ∂diskAreaMeasure := fun g hg ↦ by
        rw [← setIntegral_union disjoint_sdiff_left isOpen_ball.measurableSet
          (hg.mono_set sdiff_subset) (hg.mono_set (ball_subset_ball hrR.le)),
          sdiff_union_of_subset (ball_subset_ball hrR.le)]
      have hf_sp := hunion (fun z ↦ ‖f z‖ ^ 2) hint_R
      have h1_sp := hunion (fun _ ↦ 1) (integrableOn_const (by simp))
      have hmono : ∫ z in ball (0 : ℂ) R \ ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure ≤
          ∫ z in ball (0 : ℂ) R \ ball (0 : ℂ) r, (1 : ℝ) ∂diskAreaMeasure :=
        setIntegral_mono_on (hint_R.mono_set sdiff_subset) (integrableOn_const (by simp))
          (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) fun z hz ↦ by
            have hfz := hf.norm_le_one (ball_subset_ball hR1.le hz.1)
            nlinarith [norm_nonneg (f z)]
      rw [hone R hR0.le hR1.le, hone r hr0 (hrR.trans hR1).le] at h1_sp
      linarith
    have hsum_R := summable_bergman_coeff hf.1 hR0.le hR1
    have hsum_r := summable_bergman_coeff hf.1 hr0 (hrR.trans hR1)
    rw [setIntegral_ball_norm_sq_diskAreaMeasure_eq_tsum hf.1 hR0.le hR1,
      setIntegral_ball_norm_sq_diskAreaMeasure_eq_tsum hf.1 hr0 (hrR.trans hR1),
      ← hsum_R.tsum_sub hsum_r] at hint_diff
    have hfin : (∑ k ∈ s, (‖taylorCoeffAtZero f k‖ ^ 2 * R ^ (2 * k + 2) / (k + 1 : ℝ) -
        ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k + 2) / (k + 1 : ℝ))) / (R ^ 2 - r ^ 2) ≤ 1 :=
      (div_le_one hdiff_pos).mpr <|
        ((hsum_R.sub hsum_r).sum_le_tsum s fun k _ ↦ sub_nonneg.mpr <|
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR.le _) (sq_nonneg _))
            (by positivity)).trans hint_diff
    refine (le_of_eq ?_).trans hfin
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgeom := geom_sum₂_mul (R ^ 2) (r ^ 2) (k + 1)
    have hpowR : (R ^ 2) ^ (k + 1) = R ^ (2 * k + 2) := by rw [← pow_mul, mul_add, mul_one]
    have hpowr : (r ^ 2) ^ (k + 1) = r ^ (2 * k + 2) := by rw [← pow_mul, mul_add, mul_one]
    simp only [Nat.add_sub_cancel, hpowR, hpowr] at hgeom
    have hr4 : R ^ 4 = r ^ 2 := by simp only [r]; ring
    simp_rw [hr4]
    rw [eq_div_iff hdiff_pos.ne']
    calc (‖taylorCoeffAtZero f k‖ ^ 2 / (k + 1 : ℝ) *
          ∑ i ∈ Finset.range (k + 1), (R ^ 2) ^ i * (r ^ 2) ^ (k - i)) * (R ^ 2 - r ^ 2)
        = (‖taylorCoeffAtZero f k‖ ^ 2 / (k + 1 : ℝ)) *
            ((∑ i ∈ Finset.range (k + 1), (R ^ 2) ^ i * (r ^ 2) ^ (k - i)) * (R ^ 2 - r ^ 2)) := by
            ring
      _ = (‖taylorCoeffAtZero f k‖ ^ 2 / (k + 1 : ℝ)) * (R ^ (2 * k + 2) - r ^ (2 * k + 2)) := by
            rw [hgeom]
      _ = ‖taylorCoeffAtZero f k‖ ^ 2 * R ^ (2 * k + 2) / (k + 1 : ℝ) -
            ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k + 2) / (k + 1 : ℝ) := by ring
  have hcont : Continuous fun R : ℝ ↦
      ∑ k ∈ s, (‖taylorCoeffAtZero f k‖ ^ 2 / (k + 1 : ℝ)) *
        (∑ i ∈ Finset.range (k + 1), (R ^ 2) ^ i * (R ^ 4) ^ (k - i)) := by fun_prop
  have hval : (∑ k ∈ s, (‖taylorCoeffAtZero f k‖ ^ 2 / (k + 1 : ℝ)) *
      (∑ i ∈ Finset.range (k + 1), ((1 : ℝ) ^ 2) ^ i * ((1 : ℝ) ^ 4) ^ (k - i))) =
        ∑ k ∈ s, ‖taylorCoeffAtZero f k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [div_mul_cancel₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hneBot : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  exact le_of_tendsto (hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hann)

/-- **$H^2$ summability of Maclaurin coefficients** for `IsBoundedByOneOnDisc`:
`∑' k, ‖taylorCoeffAtZero f k‖ ^ 2` is summable. -/
theorem IsBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_sq {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ ^ 2 :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_taylorCoeffAtZero_sq_le_one hf)

/-- **$H^2$ Parseval inequality** for `IsBoundedByOneOnDisc`:
`∑' k, ‖taylorCoeffAtZero f k‖ ^ 2 ≤ 1`. -/
theorem IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_sq_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) : ∑' k : ℕ, ‖taylorCoeffAtZero f k‖ ^ 2 ≤ 1 :=
  hf.summable_norm_taylorCoeffAtZero_sq.tsum_le_of_sum_le (sum_norm_taylorCoeffAtZero_sq_le_one hf)

/-- **Shifted $H^2$ Parseval inequality** for `IsBoundedByOneOnDisc`:
`∑' k, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_le {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 ≤ 1 - ‖f 0‖ ^ 2 := by
  have h := hf.tsum_norm_taylorCoeffAtZero_sq_le_one
  rw [hf.summable_norm_taylorCoeffAtZero_sq.tsum_eq_zero_add, taylorCoeffAtZero_zero] at h
  linarith

/-- **$H^2$ summability of Maclaurin coefficients** for `IsUnitDiscSelfMap`. -/
theorem IsUnitDiscSelfMap.summable_norm_taylorCoeffAtZero_sq {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ ^ 2 :=
  hf.isBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_sq

/-- **$H^2$ Parseval inequality** for `IsUnitDiscSelfMap`:
`∑' k, ‖taylorCoeffAtZero f k‖ ^ 2 ≤ 1`. -/
theorem IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_sq_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) : ∑' k : ℕ, ‖taylorCoeffAtZero f k‖ ^ 2 ≤ 1 :=
  hf.isBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_sq_le_one

/-- **Shifted $H^2$ Parseval inequality** for `IsUnitDiscSelfMap`:
`∑' k, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_sq_le {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 ≤ 1 - ‖f 0‖ ^ 2 :=
  hf.isBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_le

private lemma rootOfUnity_filter_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
    (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, (ω ^ n) ^ j = if k ∣ n then 1 else 0 := by
  intro ω
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωk : ω ^ k = 1 := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hk_ne, Complex.exp_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [pow_mul, hωk, one_pow]; simp [hk_ne]
  · have hωn_ne : ω ^ n ≠ 1 := fun h1 ↦ by
      rw [← exp_natCast_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      have heq_c : (n : ℂ) = (m : ℂ) * (k : ℂ) := mul_right_cancel₀ h2pi <| by
        calc (n : ℂ) * (2 * Real.pi * Complex.I)
            = ((n : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ))) * (k : ℂ) := by field_simp [hk_ne]
          _ = (m * (2 * Real.pi * Complex.I)) * (k : ℂ) := by rw [hm]
          _ = (m : ℂ) * (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      have heq_z : (n : ℤ) = m * (k : ℤ) := by exact_mod_cast heq_c
      exact hdvd (Int.ofNat_dvd.mp ⟨m, by linarith⟩)
    have hgeom := geom_sum_mul (ω ^ n) k
    rw [← pow_mul, mul_comm n k, pow_mul, hωk, one_pow, sub_self] at hgeom
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωn_ne), mul_zero]

/-- **Wiener's coefficient inequality** for holomorphic unit-disc self-maps:
`‖taylorCoeffAtZero f k‖ ≤ 1 - ‖f 0‖ ^ 2` for every `k ≥ 1`. -/
theorem IsUnitDiscSelfMap.norm_taylorCoeffAtZero_le {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeffAtZero f k‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have hk_pos : 0 < k := hk
  have hc_le : ∀ m : ℕ, ‖taylorCoeffAtZero f (k * m)‖ ≤ 1 := fun m ↦ by
    have hsq := (hf.summable_norm_taylorCoeffAtZero_sq.le_tsum (k * m)
      fun _ _ ↦ sq_nonneg _).trans hf.tsum_norm_taylorCoeffAtZero_sq_le_one
    nlinarith [norm_nonneg (taylorCoeffAtZero f (k * m))]
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun m ↦ taylorCoeffAtZero f (k * m)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    exact_mod_cast p.le_radius_of_bound 1 (r := 1) fun m ↦ by simp [p, hc_le m]
  have hp : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have heball : Metric.eball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext w
    rw [Metric.mem_eball, edist_dist, dist_zero_right, mem_ball_zero_iff,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have hp_diff : DifferentiableOn ℂ p.sum (ball 0 1) :=
    heball ▸ hp.analyticOnNhd.differentiableOn
  have hp_hasSum : ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ taylorCoeffAtZero f (k * m) * w ^ m) (p.sum w) := fun w hw ↦ by
    simpa [p, zero_add, smul_eq_mul, mul_comm] using hp.hasSum (heball.symm ▸ hw)
  have hp_zero : p.sum 0 = f 0 :=
    ((hp_hasSum 0 (mem_ball_self zero_lt_one)).congr_fun fun m ↦ by cases m <;> simp).unique
      (hasSum_ite_eq 0 (f 0))
  have hp_deriv : deriv p.sum 0 = taylorCoeffAtZero f k := by
    simpa [mul_one] using taylorCoeffAtZero_eq_of_hasSum
      (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hp_hasSum) 1
  have hp_maps : MapsTo p.sum (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    by_cases hw0 : w = 0
    · rw [hw0, hp_zero]; exact hf.norm_apply_zero_lt_one
    · have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      have hk_cne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      let z : ℂ := Complex.exp (Complex.log w / (k : ℂ))
      have hzk : z ^ k = w := by
        rw [← exp_natCast_mul, mul_div_cancel₀ _ hk_cne, Complex.exp_log hw0]
      have hz_lt : ‖z‖ < 1 := by
        rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.log_re,
          Real.exp_lt_one_iff]
        exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr hw0) hw_lt) hk_rpos
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
      have hω_norm : ‖ω‖ = 1 := by
        rw [Complex.norm_exp, show (2 * Real.pi * Complex.I / (k : ℂ)).re = 0 by
          rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; simp, Real.exp_zero]
      have hωz_mem : ∀ j : ℕ, ω ^ j * z ∈ ball (0 : ℂ) 1 := fun j ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]; exact hz_lt
      have havg_sum : HasSum (fun n : ℕ ↦ if k ∣ n then taylorCoeffAtZero f n * z ^ n else 0)
          ((k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, f (ω ^ j * z)) := by
        refine ((hasSum_sum fun j _ ↦ hasSum_taylorCoeffAtZero_mul_pow hf.1 (hωz_mem j)
          ).mul_left (k : ℂ)⁻¹).congr_fun fun n ↦ ?_
        have hrew : (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, taylorCoeffAtZero f n * (ω ^ j * z) ^ n =
            taylorCoeffAtZero f n * z ^ n * ((k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, (ω ^ n) ^ j) := by
          rw [← mul_assoc _ ((k : ℂ)⁻¹), mul_comm (taylorCoeffAtZero f n * z ^ n) ((k : ℂ)⁻¹),
            mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul]; ring
        rw [hrew, rootOfUnity_filter_sum hk n]; split_ifs <;> ring
      have hsub_sum : HasSum (fun m : ℕ ↦ taylorCoeffAtZero f (k * m) * w ^ m)
          ((k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, f (ω ^ j * z)) :=
        ((mul_right_injective₀ hk_pos.ne').hasSum_iff fun n hn ↦ by
          have hndvd : ¬ (k ∣ n) := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
          simp [hndvd]).mpr havg_sum |>.congr_fun fun m ↦ by simp [pow_mul, hzk]
      rw [(hp_hasSum w hw).unique hsub_sum, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_lt : ∑ j ∈ Finset.range k, ‖f (ω ^ j * z)‖ < k :=
        (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk_pos.ne')
          fun j _ ↦ hf.norm_lt_one (hωz_mem j)).trans_eq (by simp)
      calc (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.range k, f (ω ^ j * z)‖
          ≤ (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ‖f (ω ^ j * z)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_rpos.le)
        _ < (k : ℝ)⁻¹ * k := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hk_rpos)
        _ = 1 := inv_mul_cancel₀ hk_rpos.ne'
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hp_diff hp_maps
    (mem_ball_self zero_lt_one)
  rwa [hp_deriv, hp_zero, norm_zero, zero_pow two_ne_zero, sub_zero, div_one,
    div_le_one (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hf.norm_apply_zero_lt_one)] at hsp

/-- **Wiener's coefficient inequality** for functions in `IsBoundedByOneOnDisc`:
`‖taylorCoeffAtZero f k‖ ≤ 1 - ‖f 0‖ ^ 2` for every `k ≥ 1`. -/
theorem IsBoundedByOneOnDisc.norm_taylorCoeffAtZero_le {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    {k : ℕ} (hk : 1 ≤ k) : ‖taylorCoeffAtZero f k‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  rcases hf.isUnitDiscSelfMap_or_eqOn_const with hself | ⟨hf0, _⟩
  · exact hself.norm_taylorCoeffAtZero_le hk
  · rw [hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hf0 hk, hf0, norm_zero, one_pow, sub_self]

/-- **Subdisk area upper bound** for `IsBoundedByOneOnDisc`: for `0 ≤ r < 1`,
`discSubdiskArea f r / Real.pi ≤ (1 - ‖f 0‖ ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2`. -/
theorem IsBoundedByOneOnDisc.discSubdiskArea_div_pi_le {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discSubdiskArea f r / Real.pi ≤ (1 - ‖f 0‖ ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 := by
  have hr2_lt : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr0 hr1 two_ne_zero
  rw [discSubdiskArea_div_pi_eq_tsum_succ hf.1 hr0 hr1]
  refine ((summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hf.1
      (by rwa [abs_of_nonneg hr0])).tsum_le_tsum (fun k ↦ ?_)
      ((summable_choose_mul_geometric_of_norm_lt_one 1 hr2_lt).mul_left
        ((1 - ‖f 0‖ ^ 2) ^ 2 * r ^ 2))).trans_eq
    (by rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 1 hr2_lt, mul_one_div])
  have hw_sq : ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 ≤ (1 - ‖f 0‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hf.norm_taylorCoeffAtZero_le (by omega)) 2
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  rw [show (k + 1 : ℝ) * ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) =
      ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (r ^ 2 * ((k + 1 : ℝ) * (r ^ 2) ^ k)) by
      rw [mul_add, mul_one, pow_add, pow_mul]; ring,
    show ((1 - ‖f 0‖ ^ 2) ^ 2 * r ^ 2) * (((k : ℝ) + 1) * (r ^ 2) ^ k) =
      (1 - ‖f 0‖ ^ 2) ^ 2 * (r ^ 2 * (((k : ℝ) + 1) * (r ^ 2) ^ k)) by ring]
  exact mul_le_mul_of_nonneg_right hw_sq (by positivity)

/-- **Subdisk area upper bound** for `IsUnitDiscSelfMap`: for `0 ≤ r < 1`,
`discSubdiskArea f r / Real.pi ≤ (1 - ‖f 0‖ ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2`. -/
theorem IsUnitDiscSelfMap.discSubdiskArea_div_pi_le {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discSubdiskArea f r / Real.pi ≤ (1 - ‖f 0‖ ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 :=
  hf.isBoundedByOneOnDisc.discSubdiskArea_div_pi_le hr0 hr1

end SchwarzPickAndWiener

/-! ### Section 5: Extremal Möbius Automorphisms -/

section BohrExtremal

/-- The extremal real-centered Möbius map $\varphi_a(z) = (a - z) / (1 - a z)$. -/
noncomputable def bohrExtremal (a : ℝ) (z : ℂ) : ℂ := ((a : ℂ) - z) / (1 - (a : ℂ) * z)

/-- Definitional expansion of `Complex.bohrExtremal`. -/
theorem bohrExtremal_def (a : ℝ) :
    bohrExtremal a = fun z : ℂ ↦ ((a : ℂ) - z) / (1 - (a : ℂ) * z) := rfl

@[simp, grind =]
theorem bohrExtremal_apply (a : ℝ) (z : ℂ) :
    bohrExtremal a z = ((a : ℂ) - z) / (1 - (a : ℂ) * z) := rfl

/-- Evaluating `bohrExtremal a` at the origin yields `a`. -/
theorem bohrExtremal_apply_zero (a : ℝ) : bohrExtremal a 0 = a := by simp

/-- For `|a| < 1`, `bohrExtremal a` is a holomorphic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem isUnitDiscSelfMap_bohrExtremal {a : ℝ} (ha : |a| < 1) :
    IsUnitDiscSelfMap (bohrExtremal a) := by
  have ha_norm : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [show bohrExtremal a = fun z : ℂ ↦ -((z - (a : ℂ)) / (1 - conj (a : ℂ) * z)) from
    funext fun z ↦ by rw [bohrExtremal_apply, Complex.conj_ofReal]; ring]
  refine ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_norm).neg,
    fun z hz ↦ ?_⟩
  have hm := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_norm hz
  rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]

/-- For `|a| ≤ 1`, `bohrExtremal a` belongs to `IsBoundedByOneOnDisc`. -/
theorem isBoundedByOneOnDisc_bohrExtremal {a : ℝ} (ha : |a| ≤ 1) :
    IsBoundedByOneOnDisc (bohrExtremal a) := by
  rcases lt_or_eq_of_le ha with hlt | heq
  · exact (isUnitDiscSelfMap_bohrExtremal hlt).isBoundedByOneOnDisc
  · rcases abs_eq (zero_le_one' ℝ) |>.mp heq with rfl | rfl
    · refine IsBoundedByOneOnDisc.congr ⟨differentiableOn_const 1, fun _ _ ↦ by simp⟩ fun z hz ↦ ?_
      have hne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        subst h; simpa using mem_ball_zero_iff.mp hz
      rw [bohrExtremal_apply, Complex.ofReal_one, one_mul, div_self hne]
    · refine IsBoundedByOneOnDisc.congr ⟨differentiableOn_const (-1), fun _ _ ↦ by simp⟩
        fun z hz ↦ ?_
      have hne : 1 + z ≠ 0 := fun h ↦ by
        have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right h
        subst hz_eq; simpa using mem_ball_zero_iff.mp hz
      rw [bohrExtremal_apply]; push_cast
      rw [show (-1 : ℂ) - z = -(1 + z) by ring, show 1 - (-1 : ℂ) * z = 1 + z by ring,
        neg_div, div_self hne]

/-- The `0`-th Maclaurin coefficient of `bohrExtremal a` is `a`. -/
theorem taylorCoeffAtZero_bohrExtremal_zero (a : ℝ) :
    taylorCoeffAtZero (bohrExtremal a) 0 = a := by simp

/-- For `|a| < 1` and `k : ℕ`, the `(k + 1)`-st Maclaurin coefficient of `bohrExtremal a` is
`-(1 - a ^ 2) * a ^ k`. -/
theorem taylorCoeffAtZero_bohrExtremal_succ {a : ℝ} (ha : |a| < 1) (k : ℕ) :
    taylorCoeffAtZero (bohrExtremal a) (k + 1) = -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ k := by
  let c : ℕ → ℂ := fun n ↦ match n with
    | 0 => (a : ℂ) | m + 1 => -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ m
  refine taylorCoeffAtZero_eq_of_hasSum (c := c) ?_ (k + 1)
  filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have haz_lt : ‖(a : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg a) (mem_ball_zero_iff.mp hz).le).trans_lt ha
  have hden_ne : 1 - (a : ℂ) * z ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at haz_lt
  have hval : (-((1 - a ^ 2 : ℝ) : ℂ) * z) * (1 - (a : ℂ) * z)⁻¹ = bohrExtremal a z - a := by
    rw [bohrExtremal_apply, inv_eq_one_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]; field_simp [hden_ne]; ring
  have hshift : HasSum (fun m : ℕ ↦ c (m + 1) * z ^ (m + 1)) (bohrExtremal a z - a) :=
    hval ▸ (((hasSum_geometric_of_norm_lt_one haz_lt).mul_left
      (-((1 - a ^ 2 : ℝ) : ℂ) * z)).congr_fun fun m ↦ by
        dsimp only [c]; rw [mul_pow, pow_succ]; ring)
  exact (hasSum_nat_add_iff' (f := fun n ↦ c n * z ^ n) 1).mp
    (by simpa [c, Finset.sum_range_one] using hshift)

/-- For `a ∈ [0, 1)`, `‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ = (1 - a ^ 2) * a ^ k`. -/
theorem norm_taylorCoeffAtZero_bohrExtremal_succ {a : ℝ} (ha : a ∈ Ico 0 1) (k : ℕ) :
    ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ = (1 - a ^ 2) * a ^ k := by
  rw [taylorCoeffAtZero_bohrExtremal_succ (by rw [abs_of_nonneg ha.1]; exact ha.2) k, norm_mul,
    norm_neg, norm_pow, Complex.norm_of_nonneg (by nlinarith [ha.1, ha.2]),
    Complex.norm_of_nonneg ha.1]

/-- Explicit closed form of the Bohr majorant of `bohrExtremal a` for `a ∈ [0, 1)` and
`0 ≤ r < 1`: `bohrMajorant (bohrExtremal a) r = a + (1 - a ^ 2) * r / (1 - a * r)`. -/
theorem bohrMajorant_bohrExtremal {a : ℝ} (ha : a ∈ Ico 0 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrMajorant (bohrExtremal a) r = a + (1 - a ^ 2) * r / (1 - a * r) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  rw [bohrMajorant_eq_norm_zero_add_tsum (isUnitDiscSelfMap_bohrExtremal ha_abs).1
      (by rwa [abs_of_nonneg hr0]), bohrExtremal_apply_zero, Complex.norm_of_nonneg ha.1]
  congr 1
  rw [show (fun k : ℕ ↦ ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ * r ^ (k + 1)) =
      fun k : ℕ ↦ ((1 - a ^ 2) * r) * (a * r) ^ k from funext fun k ↦ by
        rw [norm_taylorCoeffAtZero_bohrExtremal_succ ha k, mul_pow, pow_succ]; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha.1 hr0)
      ((mul_le_of_le_one_right ha.1 hr1.le).trans_lt ha.2), div_eq_mul_inv]

/-- Explicit closed form of `discSubdiskArea (bohrExtremal a) r / Real.pi` for `|a| < 1` and
`0 ≤ r < 1`. -/
theorem discSubdiskArea_bohrExtremal_div_pi {a : ℝ} (ha : |a| < 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discSubdiskArea (bohrExtremal a) r / Real.pi =
      r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 := by
  have har2_lt : ‖a ^ 2 * r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (sq_nonneg a) (pow_lt_one₀ hr0 hr1 two_ne_zero).le).trans_lt
      (by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg a) ha two_ne_zero)
  rw [discSubdiskArea_div_pi_eq_tsum_succ (isUnitDiscSelfMap_bohrExtremal ha).1 hr0 hr1,
    show (fun k : ℕ ↦
      (k + 1 : ℝ) * ‖taylorCoeffAtZero (bohrExtremal a) (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) =
      fun k : ℕ ↦ (r ^ 2 * (1 - a ^ 2) ^ 2) * ((k + 1).choose 1 * (a ^ 2 * r ^ 2) ^ k) from
      funext fun k ↦ by
        rw [taylorCoeffAtZero_bohrExtremal_succ ha k, norm_mul, norm_neg, norm_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, sq_abs, ← pow_mul |a|, mul_comm k 2, pow_mul |a| 2 k, sq_abs,
          Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_pow (a ^ 2),
          mul_add 2 k 1, mul_one, pow_add r, pow_mul r 2 k]; ring,
    tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 1 har2_lt, mul_one_div]
end BohrExtremal
end Complex
