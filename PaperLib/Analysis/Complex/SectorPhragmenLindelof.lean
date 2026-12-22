/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.Complex.FiniteOrder

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Phragmén–Lindelöf Principle on Complex Sectors and Sector-Splitting Rigidity

This module develops arbitrary-angle polar rays and sectors in `ℂ` (allowing sectors to straddle
the principal-argument branch cut at `±π`), proves bounded-boundary and polynomial-growth
Phragmén–Lindelöf theorems on sectors via exponential strip pullbacks, and deduces entire-function
rigidity theorems from exterior boundedness and polynomial growth along splitting rays.

## Main declarations

* `Complex.polarRay`, `Complex.openPolarSector`, `Complex.closedPolarSector`: polar ray
  `{r * exp (θ * I) | 0 ≤ r}`, open polar sector `{r * exp (θ * I) | 0 < r, θ ∈ (a, b)}`, and
  closed polar sector `insert 0 {r * exp (θ * I) | 0 < r, θ ∈ [a, b]}`, together with membership,
  rotation, union, complement, connectedness, closure, and principal-argument characterizations.
* `Complex.add_exp_midpoint_mem_slitPlane_of_mem_closedPolarSector`,
  `Complex.cos_quarter_mul_one_add_norm_le_norm_add_exp_midpoint`: slit-plane inclusion and
  uniform lower bound `cos ((b - a) / 4) * (1 + ‖z‖) ≤ ‖1 + exp (-((a + b) / 2) * I) * z‖` on
  `closedPolarSector a b` for `0 ≤ b - a < 2 * π`.
* `Complex.norm_le_of_phragmenLindelof_polarSector`,
  `Complex.eq_zero_on_closedPolarSector_of_phragmenLindelof`,
  `Complex.norm_le_of_phragmenLindelof_polarSector_of_orderLE`: bounded-boundary Phragmén–Lindelöf
  principles on arbitrary sectors `openPolarSector a b` (`a < b`), for Banach-valued holomorphic
  functions and for scalar functions of `TauCeti.OrderLE f ρ` (`ρ < π / (b - a)`).
* `Complex.exists_bound_rpow_of_phragmenLindelof_polarSector`,
  `Complex.exists_bound_pow_of_phragmenLindelof_polarSector`,
  `Complex.isBigO_rpow_of_phragmenLindelof_polarSector`,
  `Complex.exists_bound_rpow_of_phragmenLindelof_polarSector_of_orderLE`,
  `Complex.exists_bound_pow_of_phragmenLindelof_polarSector_of_orderLE`,
  `Complex.isBigO_rpow_of_phragmenLindelof_polarSector_of_orderLE`: polynomial-growth
  Phragmén–Lindelöf principles on sectors of opening `b - a < 2 * π`.
* `Complex.isConst_of_orderLE_of_bounded_outside_polarSector_of_ray_poly`,
  `Complex.isConst_of_orderLE_of_bounded_outside_polarSector_of_ray_isBigO`,
  `Complex.isConst_of_orderLE_of_bounded_outside_small_polarSector`,
  `Complex.isConst_of_orderLE_of_bounded_on_closedPolarSector_compl`: entire constancy rigidity
  under boundedness outside a sector and polynomial growth on an interior splitting ray.
* `Complex.exp_neg_phragmenLindelof_polarSector_witness`,
  `Complex.add_exp_neg_poly_phragmenLindelof_polarSector_witness`,
  `Complex.exp_unbounded_on_rightHalfPlane_polarSector`,
  `Complex.exp_sq_unbounded_on_quarterPlane_polarSector`,
  `Complex.exp_bounded_outside_rightHalfPlane_not_isConst`,
  `Complex.id_bounded_outside_overwide_polarSector_not_isConst`: non-vacuity and sharpness
  witnesses.

## References

* Sergey Tumanov, *Completeness theorem for the system of eigenfunctions of the complex
  Schr\"odinger operator $\mathscr{L}_c=-d^2/dx^2+cx^\alpha$*, arXiv:2101.01680 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Bornology Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### Private Polar Geometry Helpers -/

private lemma exp_add_int_mul_two_pi_mul_I (θ : ℝ) (k : ℤ) :
    Complex.exp (((θ + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [ofReal_add, add_mul, exp_add]
  have hper : exp ((k : ℂ) * (2 * (Real.pi : ℂ)) * I) = 1 := by
    rw [mul_assoc, exp_int_mul_two_pi_mul_I]
  push_cast
  rw [hper, mul_one]

private lemma exp_add_two_pi_mul_I (θ : ℝ) :
    Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  simpa using exp_add_int_mul_two_pi_mul_I θ 1

private lemma norm_ofReal_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_exp_ofReal_mul_I, mul_one]

private lemma re_ofReal_mul_exp (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
  rw [Complex.exp_ofReal_mul_I]
  simp only [mul_add, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma im_ofReal_mul_exp (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.exp_ofReal_mul_I]
  simp only [mul_add, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma sub_eq_zero_of_exp_eq_exp_of_sub_lt {α β : ℝ}
    (h1 : α ≤ β) (h2 : β - α < 2 * Real.pi)
    (h : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) : α = β := by
  rw [exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have hI : ((((α - β - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * I) = 0 := by
    push_cast
    linear_combination hk
  have hreal : α - β - (k : ℝ) * (2 * Real.pi) = 0 :=
    ofReal_eq_zero.mp ((mul_eq_zero.mp hI).resolve_right I_ne_zero)
  have hk_eq : β - α = (-k : ℤ) * (2 * Real.pi) := by push_cast; linarith
  rcases lt_trichotomy (-k) 0 with hm | hm | hm
  · have hm1 : ((-k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have : ((-k : ℤ) : ℝ) * (2 * Real.pi) < 0 := by nlinarith [Real.pi_pos]
    linarith
  · rw [hm, Int.cast_zero, zero_mul] at hk_eq
    linarith
  · have hm1 : (1 : ℝ) ≤ ((-k : ℤ) : ℝ) := by exact_mod_cast hm
    have : 2 * Real.pi ≤ ((-k : ℤ) : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
    linarith

private lemma polarRay_disjoint_of_sub_lt {a b θ : ℝ} (hθ : θ = a ∨ θ = b)
    (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi) :
    Disjoint {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}
      {z : ℂ | ∃ (r' : ℝ) (θ' : ℝ), 0 < r' ∧ θ' ∈ Set.Ioo a b ∧
        z = (r' : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)} := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, rfl⟩ ⟨r', θ', hr', hθ', hz⟩
  have hnorm : r = r' := by
    have hn := congrArg norm hz
    rw [norm_ofReal_mul_exp hr θ, norm_ofReal_mul_exp hr'.le θ'] at hn
    exact hn
  subst hnorm
  have hexp : exp ((θ : ℂ) * I) = exp ((θ' : ℂ) * I) :=
    mul_left_cancel₀ (ofReal_ne_zero.mpr hr'.ne') hz
  rcases hθ with rfl | rfl
  · exact hθ'.1.ne (sub_eq_zero_of_exp_eq_exp_of_sub_lt hθ'.1.le (by linarith [hθ'.2, hba]) hexp)
  · exact hθ'.2.ne
      (sub_eq_zero_of_exp_eq_exp_of_sub_lt hθ'.2.le (by linarith [hθ'.1, hba]) hexp.symm)

/-! ### 1. Polar Rays and Arbitrary-Angle Polar Sectors -/

section PolarSectors

/-- The closed ray in `ℂ` starting at the origin in direction `θ : ℝ`, defined as
`{z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}`. -/
noncomputable def polarRay (θ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

/-- Definitional formula for `Complex.polarRay`. -/
theorem polarRay_def (θ : ℝ) :
    polarRay θ = {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} :=
  rfl

/-- Membership characterization for `Complex.polarRay`. -/
@[simp, grind =]
theorem mem_polarRay_iff {θ : ℝ} {z : ℂ} :
    z ∈ polarRay θ ↔ ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- The origin belongs to every `Complex.polarRay θ`. -/
theorem zero_mem_polarRay (θ : ℝ) : (0 : ℂ) ∈ polarRay θ :=
  ⟨0, le_rfl, by simp⟩

/-- Every nonnegative real multiple of `exp (θ * I)` belongs to `Complex.polarRay θ`. -/
theorem ofReal_mul_exp_mem_polarRay {θ r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ polarRay θ :=
  ⟨r, hr, rfl⟩

/-- `Complex.polarRay` is `2 * π`-periodic in the angle parameter. -/
theorem polarRay_add_two_pi (θ : ℝ) : polarRay (θ + 2 * π) = polarRay θ := by
  ext z
  simp only [mem_polarRay_iff, exp_add_two_pi_mul_I]

/-- `Complex.polarRay` is invariant under shifting the angle by `k * (2 * π)` for `k : ℤ`. -/
theorem polarRay_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    polarRay (θ + k * (2 * π)) = polarRay θ := by
  ext z
  simp only [mem_polarRay_iff, exp_add_int_mul_two_pi_mul_I]

/-- Image characterization of `Complex.polarRay θ`. -/
theorem polarRay_eq_image (θ : ℝ) :
    polarRay θ = (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Ici 0 := by
  ext z
  simp [mem_polarRay_iff, eq_comm]

/-- Rotation invariance of `Complex.polarRay`. -/
theorem mul_exp_mem_polarRay_iff (φ θ : ℝ) (z : ℂ) :
    z * Complex.exp ((φ : ℂ) * Complex.I) ∈ polarRay θ ↔ z ∈ polarRay (θ - φ) := by
  constructor
  · rintro ⟨r, hr, hz⟩
    refine ⟨r, hr, ?_⟩
    have hz' := congrArg (· * exp (-((φ : ℂ) * I))) hz
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hz'
    rw [hz', mul_assoc, ← exp_add, ofReal_sub, sub_eq_add_neg, add_mul, neg_mul]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [mul_assoc, ← exp_add, ofReal_sub, ← add_mul, sub_add_cancel]

/-- Every ray `r ↦ (r : ℂ) * exp (θ * I)` tends to `cobounded ℂ` as `r → +∞`. -/
theorem tendsto_polarRay_cobounded (θ : ℝ) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [eventually_ge_atTop (max B 0)] with r hr
  rw [norm_ofReal_mul_exp ((le_max_right B 0).trans hr)]
  exact (le_max_left B 0).trans hr

/-- Every polar ray `Complex.polarRay θ` is closed in `ℂ`. -/
theorem isClosed_polarRay (θ : ℝ) : IsClosed (polarRay θ) := by
  have heq : polarRay θ = (fun z : ℂ ↦ z * exp (-((θ : ℂ) * I))) ⁻¹'
      {w : ℂ | 0 ≤ w.re ∧ w.im = 0} := by
    ext z
    simp only [mem_polarRay_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hmul : (r : ℂ) * exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I)) = r := by
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      rw [hmul]
      exact ⟨by simpa using hr, by simp⟩
    · rintro ⟨hre, him⟩
      refine ⟨(z * exp (-((θ : ℂ) * I))).re, hre, ?_⟩
      have hreal : ((z * exp (-((θ : ℂ) * I))).re : ℂ) = z * exp (-((θ : ℂ) * I)) :=
        Complex.ext rfl him.symm
      rw [hreal, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [heq]
  have hcont : Continuous (fun z : ℂ ↦ z * exp (-((θ : ℂ) * I))) :=
    continuous_id.mul continuous_const
  exact ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)).preimage hcont

/-- The open polar sector in `ℂ` spanning angles `θ ∈ (a, b)`:
`{z : ℂ | ∃ (r : ℝ) (θ : ℝ), 0 < r ∧ θ ∈ Set.Ioo a b ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * I)}`.
-/
noncomputable def openPolarSector (a b : ℝ) : Set ℂ :=
  {z : ℂ | ∃ (r : ℝ) (θ : ℝ),
    0 < r ∧ θ ∈ Set.Ioo a b ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

/-- Definitional formula for `Complex.openPolarSector`. -/
theorem openPolarSector_def (a b : ℝ) :
    openPolarSector a b = {z : ℂ | ∃ (r : ℝ) (θ : ℝ),
      0 < r ∧ θ ∈ Set.Ioo a b ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} :=
  rfl

/-- Membership characterization for `Complex.openPolarSector`. -/
@[simp, grind =]
theorem mem_openPolarSector_iff {a b : ℝ} {z : ℂ} :
    z ∈ openPolarSector a b ↔
      ∃ (r : ℝ) (θ : ℝ),
        0 < r ∧ θ ∈ Set.Ioo a b ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- Points in polar coordinates `(r, θ)` with `r > 0` and `θ ∈ (a, b)` lie in
`Complex.openPolarSector a b`. -/
theorem ofReal_mul_exp_mem_openPolarSector {a b r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo a b) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ openPolarSector a b :=
  ⟨r, θ, hr, hθ, rfl⟩

/-- The origin never lies in `Complex.openPolarSector a b`. -/
theorem zero_notMem_openPolarSector (a b : ℝ) : (0 : ℂ) ∉ openPolarSector a b := by
  rintro ⟨r, θ, hr, _, h0⟩
  exact mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _) h0.symm

/-- When `b ≤ a`, `Complex.openPolarSector a b` is empty. -/
theorem openPolarSector_eq_empty_of_le {a b : ℝ} (h : b ≤ a) : openPolarSector a b = ∅ := by
  ext z
  simp only [mem_openPolarSector_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro r θ _ hθ
  exact (not_lt_of_ge h (hθ.1.trans hθ.2)).elim

/-- Monotonicity of `Complex.openPolarSector` in the angle bounds. -/
theorem openPolarSector_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    openPolarSector a b ⊆ openPolarSector a' b' := by
  rintro z ⟨r, θ, hr, hθ, rfl⟩
  exact ⟨r, θ, hr, ⟨ha.trans_lt hθ.1, hθ.2.trans_le hb⟩, rfl⟩

/-- Whenever `a < b`, `Complex.openPolarSector a b` is nonempty. -/
theorem openPolarSector_nonempty {a b : ℝ} (hab : a < b) : (openPolarSector a b).Nonempty :=
  ⟨exp ((((a + b) / 2 : ℝ) : ℂ) * I), 1, (a + b) / 2, zero_lt_one, ⟨by linarith, by linarith⟩,
    by simp⟩

/-- `Complex.openPolarSector a b` is the image of `{w : ℂ | w.im ∈ (a, b)}` under `Complex.exp`. -/
theorem openPolarSector_eq_image_exp (a b : ℝ) :
    openPolarSector a b = Complex.exp '' {w : ℂ | w.im ∈ Set.Ioo a b} := by
  ext z
  constructor
  · rintro ⟨r, θ, hr, hθ, rfl⟩
    refine ⟨(Real.log r : ℂ) + (θ : ℂ) * I, ?_, ?_⟩
    · simpa using hθ
    · rw [exp_add, ← ofReal_exp, Real.exp_log hr]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Real.exp w.re, w.im, Real.exp_pos _, hw, ?_⟩
    conv_lhs => rw [← re_add_im w, exp_add, ← ofReal_exp]

/-- Every `Complex.openPolarSector a b` is open in `ℂ`. -/
theorem isOpen_openPolarSector (a b : ℝ) : IsOpen (openPolarSector a b) := by
  rw [openPolarSector_eq_image_exp]
  exact Complex.isOpenMap_exp _ (isOpen_Ioo.preimage Complex.continuous_im)

/-- Whenever `a < b`, `Complex.openPolarSector a b` is connected. -/
theorem isConnected_openPolarSector {a b : ℝ} (hab : a < b) :
    IsConnected (openPolarSector a b) := by
  rw [openPolarSector_eq_image_exp]
  have hconv : Convex ℝ {w : ℂ | w.im ∈ Set.Ioo a b} :=
    (convex_Ioo a b).linear_preimage Complex.imLm
  have hne : ({w : ℂ | w.im ∈ Set.Ioo a b}).Nonempty :=
    ⟨(((a + b) / 2 : ℝ) : ℂ) * I, by simp; constructor <;> linarith⟩
  exact (hconv.isConnected hne).image Complex.exp Complex.continuous_exp.continuousOn

/-- Rotation invariance of `Complex.openPolarSector`. -/
theorem mul_exp_mem_openPolarSector_iff (φ a b : ℝ) (z : ℂ) :
    z * Complex.exp ((φ : ℂ) * Complex.I) ∈ openPolarSector a b ↔
      z ∈ openPolarSector (a - φ) (b - φ) := by
  constructor
  · rintro ⟨r, θ, hr, hθ, hz⟩
    refine ⟨r, θ - φ, hr, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    have hz' := congrArg (· * exp (-((φ : ℂ) * I))) hz
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hz'
    rw [hz', mul_assoc, ← exp_add, ofReal_sub, sub_eq_add_neg, add_mul, neg_mul]
  · rintro ⟨r, θ, hr, hθ, rfl⟩
    refine ⟨r, θ + φ, hr, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rw [mul_assoc, ← exp_add, ofReal_add, ← add_mul]

/-- `2 * π`-periodicity of `Complex.openPolarSector`. -/
theorem openPolarSector_add_two_pi (a b : ℝ) :
    openPolarSector (a + 2 * π) (b + 2 * π) = openPolarSector a b := by
  ext z
  constructor
  · rintro ⟨r, θ, hr, hθ, rfl⟩
    refine ⟨r, θ - 2 * π, hr, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    have hexp := exp_add_two_pi_mul_I (θ - 2 * π)
    rw [sub_add_cancel] at hexp
    rw [← hexp]
  · rintro ⟨r, θ, hr, hθ, rfl⟩
    exact ⟨r, θ + 2 * π, hr, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      congrArg ((r : ℂ) * ·) (exp_add_two_pi_mul_I θ).symm⟩

/-- Principal-argument characterization of `Complex.openPolarSector a b` when `-π ≤ a` and
`b ≤ π`. -/
theorem mem_openPolarSector_iff_arg {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) {z : ℂ} :
    z ∈ openPolarSector a b ↔ z ≠ 0 ∧ z.arg ∈ Set.Ioo a b := by
  constructor
  · rintro ⟨r, θ, hr, hθ, rfl⟩
    have hne : (r : ℂ) * exp ((θ : ℂ) * I) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
    have hIoc : θ ∈ Set.Ioc (-π) π := ⟨ha.trans_lt hθ.1, hθ.2.le.trans hb⟩
    have harg : ((r : ℂ) * exp ((θ : ℂ) * I)).arg = θ := by
      rw [exp_mul_I]
      exact arg_mul_cos_add_sin_mul_I hr hIoc
    exact ⟨hne, by rwa [harg]⟩
  · rintro ⟨hz, harg⟩
    exact ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, harg, (norm_mul_exp_arg_mul_I z).symm⟩

/-- When `a ≤ b` and `b - a ≤ 2 * π`, the left boundary ray `Complex.polarRay a` is disjoint
from `Complex.openPolarSector a b`. -/
theorem polarRay_disjoint_openPolarSector_left {a b : ℝ} (hab : a ≤ b)
    (hba : b - a ≤ 2 * Real.pi) : Disjoint (polarRay a) (openPolarSector a b) :=
  polarRay_disjoint_of_sub_lt (Or.inl rfl) hab hba

/-- When `a ≤ b` and `b - a ≤ 2 * π`, the right boundary ray `Complex.polarRay b` is disjoint
from `Complex.openPolarSector a b`. -/
theorem polarRay_disjoint_openPolarSector_right {a b : ℝ} (hab : a ≤ b)
    (hba : b - a ≤ 2 * Real.pi) : Disjoint (polarRay b) (openPolarSector a b) :=
  polarRay_disjoint_of_sub_lt (Or.inr rfl) hab hba

/-- The closed polar sector in `ℂ` spanning angles `θ ∈ [a, b]`:
`insert 0 {z : ℂ | ∃ (r : ℝ) (θ : ℝ), 0 < r ∧ θ ∈ Set.Icc a b ∧ z = (r : ℂ) * exp (θ * I)}`. -/
noncomputable def closedPolarSector (a b : ℝ) : Set ℂ :=
  insert (0 : ℂ)
    {z : ℂ | ∃ (r : ℝ) (θ : ℝ),
      0 < r ∧ θ ∈ Set.Icc a b ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

/-- Definitional formula for `Complex.closedPolarSector`. -/
theorem closedPolarSector_def (a b : ℝ) :
    closedPolarSector a b = insert (0 : ℂ)
      {z : ℂ | ∃ (r : ℝ) (θ : ℝ),
        0 < r ∧ θ ∈ Set.Icc a b ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} :=
  rfl

/-- Membership characterization for `Complex.closedPolarSector`. -/
@[simp, grind =]
theorem mem_closedPolarSector_iff {a b : ℝ} {z : ℂ} :
    z ∈ closedPolarSector a b ↔
      z = 0 ∨ ∃ (r : ℝ) (θ : ℝ),
        0 < r ∧ θ ∈ Set.Icc a b ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- The origin belongs to every `Complex.closedPolarSector a b`. -/
theorem zero_mem_closedPolarSector (a b : ℝ) : (0 : ℂ) ∈ closedPolarSector a b :=
  Or.inl rfl

/-- Points in polar coordinates `(r, θ)` with `0 ≤ r` and `θ ∈ [a, b]` lie in
`Complex.closedPolarSector a b`. -/
theorem ofReal_mul_exp_mem_closedPolarSector {a b r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Set.Icc a b) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedPolarSector a b := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · exact Or.inr ⟨r, θ, hr_pos, hθ, rfl⟩

/-- Any boundary or interior ray with `θ ∈ [a, b]` is contained in `Complex.closedPolarSector a b`.
-/
theorem polarRay_subset_closedPolarSector {a b θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    polarRay θ ⊆ closedPolarSector a b := by
  rintro z ⟨r, hr, rfl⟩
  exact ofReal_mul_exp_mem_closedPolarSector hr hθ

/-- Every `Complex.openPolarSector a b` is contained in `Complex.closedPolarSector a b`. -/
theorem openPolarSector_subset_closedPolarSector (a b : ℝ) :
    openPolarSector a b ⊆ closedPolarSector a b := by
  rintro z ⟨r, θ, hr, hθ, rfl⟩
  exact Or.inr ⟨r, θ, hr, Ioo_subset_Icc_self hθ, rfl⟩

/-- Monotonicity of `Complex.closedPolarSector` in the angle bounds. -/
theorem closedPolarSector_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    closedPolarSector a b ⊆ closedPolarSector a' b' := by
  rintro z (rfl | ⟨r, θ, hr, hθ, rfl⟩)
  · exact zero_mem_closedPolarSector _ _
  · exact Or.inr ⟨r, θ, hr, ⟨ha.trans hθ.1, hθ.2.trans hb⟩, rfl⟩

/-- Every `Complex.closedPolarSector a b` is closed in `ℂ`. -/
theorem isClosed_closedPolarSector (a b : ℝ) : IsClosed (closedPolarSector a b) := by
  by_cases hab : a ≤ b
  · refine IsSeqClosed.isClosed fun u z hu hlim ↦ ?_
    by_cases hz : z = 0
    · exact hz ▸ zero_mem_closedPolarSector a b
    · classical
      let θ : ℕ → ℝ := fun n ↦
        if h : ∃ t ∈ Set.Icc a b, u n = (‖u n‖ : ℂ) * exp ((t : ℂ) * I) then h.choose else a
      have hθ_mem : ∀ n, θ n ∈ Set.Icc a b := fun n ↦ by
        dsimp only [θ]
        split_ifs with h
        · exact h.choose_spec.1
        · exact ⟨le_rfl, hab⟩
      have hθ_eq : ∀ᶠ n in atTop, u n = (‖u n‖ : ℂ) * exp ((θ n : ℂ) * I) := by
        filter_upwards [hlim.eventually_ne hz, Eventually.of_forall hu] with n hne hun
        rcases mem_closedPolarSector_iff.mp hun with h0 | ⟨r, t, hr, ht, hreq⟩
        · exact (hne h0).elim
        · have hnr : ‖u n‖ = r := by rw [hreq, norm_ofReal_mul_exp hr.le t]
          have hex : ∃ s ∈ Set.Icc a b, u n = (‖u n‖ : ℂ) * exp ((s : ℂ) * I) :=
            ⟨t, ht, by rw [hnr, hreq]⟩
          by_cases h_pos : ∃ s ∈ Set.Icc a b, u n = (‖u n‖ : ℂ) * exp ((s : ℂ) * I)
          · dsimp only [θ]
            rw [dite_eq_left]
            exact h_pos.choose_spec.2
          · exact (h_pos hex).elim
      obtain ⟨θ₀, hθ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
        isCompact_Icc.tendsto_subseq (fun n ↦ hθ_mem n)
      have hlim1 : Tendsto (u ∘ φ) atTop (𝓝 z) := hlim.comp hφ_mono.tendsto_atTop
      have hlim2 : Tendsto (fun k ↦ (‖u (φ k)‖ : ℂ) * exp ((θ (φ k) : ℂ) * I)) atTop
          (𝓝 ((‖z‖ : ℂ) * exp ((θ₀ : ℂ) * I))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (continuous_norm.continuousAt.tendsto.comp hlim1)).mul
          (Complex.continuous_exp.continuousAt.tendsto.comp
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hφ_lim).mul_const I))
      have hev_eq : (u ∘ φ) =ᶠ[atTop] (fun k ↦ (‖u (φ k)‖ : ℂ) * exp ((θ (φ k) : ℂ) * I)) :=
        hφ_mono.tendsto_atTop.eventually hθ_eq
      exact Or.inr ⟨‖z‖, θ₀, norm_pos_iff.mpr hz, hθ₀_mem,
        tendsto_nhds_unique hlim1 (hlim2.congr' hev_eq.symm)⟩
  · have heq : closedPolarSector a b = {0} := by
      ext z
      simp only [mem_closedPolarSector_iff, mem_singleton_iff, or_iff_left_iff_imp]
      rintro ⟨r, θ, _, hθ, _⟩
      exact (hab (hθ.1.trans hθ.2)).elim
    rw [heq]
    exact isClosed_singleton

/-- Whenever `a < b`, the closure of `Complex.openPolarSector a b` equals
`Complex.closedPolarSector a b`. -/
theorem closure_openPolarSector {a b : ℝ} (hab : a < b) :
    closure (openPolarSector a b) = closedPolarSector a b := by
  refine Subset.antisymm
    (closure_minimal (openPolarSector_subset_closedPolarSector a b)
      (isClosed_closedPolarSector a b)) ?_
  rintro z (rfl | ⟨r, θ, hr, hθ, rfl⟩)
  · let u : ℕ → ℂ := fun n ↦
      ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * exp ((((a + b) / 2 : ℝ) : ℂ) * I)
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u] using h0.mul_const (exp ((((a + b) / 2 : ℝ) : ℂ) * I))
    exact mem_closure_of_tendsto hu_lim (Eventually.of_forall fun _ ↦
      ofReal_mul_exp_mem_openPolarSector (by positivity) ⟨by linarith, by linarith⟩)
  · have hmem : θ ∈ closure (Set.Ioo a b) := by rwa [closure_Ioo hab.ne]
    obtain ⟨t, ht_mem, ht_lim⟩ := mem_closure_iff_seq_limit.mp hmem
    have hu_lim : Tendsto (fun n ↦ (r : ℂ) * exp ((t n : ℂ) * I)) atTop
        (𝓝 ((r : ℂ) * exp ((θ : ℂ) * I))) :=
      (Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_lim).mul_const I)).const_mul _
    exact mem_closure_of_tendsto hu_lim
      (Eventually.of_forall fun n ↦ ofReal_mul_exp_mem_openPolarSector hr (ht_mem n))

/-- Rotation invariance of `Complex.closedPolarSector`. -/
theorem mul_exp_mem_closedPolarSector_iff (φ a b : ℝ) (z : ℂ) :
    z * Complex.exp ((φ : ℂ) * Complex.I) ∈ closedPolarSector a b ↔
      z ∈ closedPolarSector (a - φ) (b - φ) := by
  constructor
  · rintro (hz | ⟨r, θ, hr, hθ, hz⟩)
    · exact ((mul_eq_zero.mp hz).resolve_right (exp_ne_zero _)) ▸ zero_mem_closedPolarSector _ _
    · refine Or.inr ⟨r, θ - φ, hr, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      have hz' := congrArg (· * exp (-((φ : ℂ) * I))) hz
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hz'
      rw [hz', mul_assoc, ← exp_add, ofReal_sub, sub_eq_add_neg, add_mul, neg_mul]
  · rintro (rfl | ⟨r, θ, hr, hθ, rfl⟩)
    · simp
    · refine Or.inr ⟨r, θ + φ, hr, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      rw [mul_assoc, ← exp_add, ofReal_add, ← add_mul]

/-- Principal-argument characterization of `Complex.closedPolarSector a b` when `-π < a` and
`b ≤ π`. (The strict bound `-π < a` is needed because `Complex.arg (-1) = π`.) -/
theorem mem_closedPolarSector_iff_arg {a b : ℝ} (ha : -Real.pi < a) (hb : b ≤ Real.pi) {z : ℂ} :
    z ∈ closedPolarSector a b ↔ z = 0 ∨ z.arg ∈ Set.Icc a b := by
  constructor
  · rintro (rfl | ⟨r, θ, hr, hθ, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hIoc : θ ∈ Set.Ioc (-π) π := ⟨ha.trans_le hθ.1, hθ.2.trans hb⟩
      have harg : ((r : ℂ) * exp ((θ : ℂ) * I)).arg = θ := by
        rw [exp_mul_I]
        exact arg_mul_cos_add_sin_mul_I hr hIoc
      rwa [harg]
  · rintro (rfl | harg)
    · exact zero_mem_closedPolarSector _ _
    · by_cases hz : z = 0
      · exact hz ▸ zero_mem_closedPolarSector _ _
      · exact Or.inr ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, harg, (norm_mul_exp_arg_mul_I z).symm⟩

/-- Splitting a closed polar sector along an intermediate angle `φ ∈ [a, b]`. -/
theorem closedPolarSector_union {a φ b : ℝ} (ha : a ≤ φ) (hb : φ ≤ b) :
    closedPolarSector a φ ∪ closedPolarSector φ b = closedPolarSector a b := by
  refine Subset.antisymm (Set.union_subset (closedPolarSector_mono le_rfl hb)
    (closedPolarSector_mono ha le_rfl)) ?_
  rintro z (rfl | ⟨r, θ, hr, hθ, rfl⟩)
  · exact Or.inl (zero_mem_closedPolarSector a φ)
  · rcases le_total θ φ with hle | hge
    · exact Or.inl (Or.inr ⟨r, θ, hr, ⟨hθ.1, hle⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨r, θ, hr, ⟨hge, hθ.2⟩, rfl⟩)

/-- For `b - a ≤ 2 * π`, the complement of `Complex.openPolarSector a b` is the
complementary closed polar sector `Complex.closedPolarSector b (a + 2 * π)`. -/
theorem compl_openPolarSector {a b : ℝ} (hba : b - a ≤ 2 * Real.pi) :
    (openPolarSector a b)ᶜ = closedPolarSector b (a + 2 * Real.pi) := by
  ext z
  rw [mem_compl_iff]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact hz0 ▸ zero_mem_closedPolarSector _ _
    · obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.arg a
      set θ : ℝ := z.arg + (k : ℤ) • (2 * π)
      have hθ_Ico : θ ∈ Set.Ico a (a + 2 * π) := hk.1
      have hz_eq : z = (‖z‖ : ℂ) * exp ((θ : ℂ) * I) := by
        have hexp : exp ((θ : ℂ) * I) = exp ((z.arg : ℂ) * I) := by
          dsimp only [θ]
          rw [zsmul_eq_mul]
          exact exp_add_int_mul_two_pi_mul_I z.arg k
        rw [hexp, norm_mul_exp_arg_mul_I]
      by_cases hθ_lt : θ < b
      · have hθ_eq_a : θ = a := by
          refine le_antisymm ?_ hθ_Ico.1
          by_contra! hlt
          exact hz ⟨‖z‖, θ, norm_pos_iff.mpr hz0, ⟨hlt, hθ_lt⟩, hz_eq⟩
        refine Or.inr ⟨‖z‖, a + 2 * π, norm_pos_iff.mpr hz0, ⟨by linarith, le_rfl⟩, ?_⟩
        rw [exp_add_two_pi_mul_I, ← hθ_eq_a]
        exact hz_eq
      · exact Or.inr ⟨‖z‖, θ, norm_pos_iff.mpr hz0, ⟨le_of_not_gt hθ_lt, hθ_Ico.2.le⟩, hz_eq⟩
  · rintro (rfl | ⟨r, ψ, hr, hψ, rfl⟩)
    · exact zero_notMem_openPolarSector a b
    · rintro ⟨r', θ', hr', hθ', hz⟩
      have hnorm : r = r' := by
        have hn := congrArg norm hz
        rw [norm_ofReal_mul_exp hr.le ψ, norm_ofReal_mul_exp hr'.le θ'] at hn
        exact hn
      subst hnorm
      have hexp : exp ((ψ : ℂ) * I) = exp ((θ' : ℂ) * I) :=
        mul_left_cancel₀ (ofReal_ne_zero.mpr hr'.ne') hz
      exact (by linarith [hψ.1, hθ'.2] : θ' ≠ ψ)
        (sub_eq_zero_of_exp_eq_exp_of_sub_lt (by linarith [hψ.1, hθ'.2])
          (by linarith [hψ.2, hθ'.1]) hexp.symm)

end PolarSectors

/-! ### 2. Slit-Plane Inclusion and Midpoint-Rotation Lower Bounds -/

section GeometricEstimates

/-- For `b - a < 2 * π` and `z ∈ closedPolarSector a b`, the midpoint-rotated shift
`1 + exp (-((a + b) / 2) * I) * z` lies in `Complex.slitPlane`. -/
theorem add_exp_midpoint_mem_slitPlane_of_mem_closedPolarSector {a b : ℝ}
    (hba : b - a < 2 * Real.pi) {z : ℂ} (hz : z ∈ closedPolarSector a b) :
    1 + Complex.exp (-((((a + b) / 2 : ℝ) : ℂ) * Complex.I)) * z ∈ Complex.slitPlane := by
  rcases mem_closedPolarSector_iff.mp hz with rfl | ⟨r, θ, hr, hθ, rfl⟩
  · simp [Complex.mem_slitPlane_iff]
  · set μ : ℝ := (a + b) / 2
    set ψ : ℝ := θ - μ
    have hrot : exp (-((μ : ℂ) * I)) * ((r : ℂ) * exp ((θ : ℂ) * I)) =
        (r : ℂ) * exp ((ψ : ℂ) * I) := by
      rw [mul_left_comm, ← exp_add, ← neg_mul, ← add_mul, ofReal_sub]
      congr 2
      ring
    rw [hrot]
    have hψ_abs : |ψ| < π := by
      dsimp only [ψ, μ]
      rw [abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, hba]
    rcases lt_trichotomy ψ 0 with hψ_neg | hψ0 | hψ_pos
    · refine Or.inr ?_
      have hsin : Real.sin ψ < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hψ_neg (abs_lt.mp hψ_abs).1
      rw [add_im, one_im, zero_add, im_ofReal_mul_exp]
      exact (mul_neg_of_pos_of_neg hr hsin).ne
    · refine Or.inl ?_
      rw [add_re, one_re, re_ofReal_mul_exp, hψ0, Real.cos_zero, mul_one]
      linarith
    · refine Or.inr ?_
      have hsin : 0 < Real.sin ψ :=
        Real.sin_pos_of_pos_of_lt_pi hψ_pos (abs_lt.mp hψ_abs).2
      rw [add_im, one_im, zero_add, im_ofReal_mul_exp]
      exact (mul_pos hr hsin).ne'

/-- On `closedPolarSector a b` with `0 ≤ b - a < 2 * π`, the midpoint-rotated shift satisfies
`Real.cos ((b - a) / 4) * (1 + ‖z‖) ≤ ‖1 + exp (-((a + b) / 2) * I) * z‖`. -/
theorem cos_quarter_mul_one_add_norm_le_norm_add_exp_midpoint {a b : ℝ}
    (hab : a ≤ b) (hba : b - a < 2 * Real.pi) {z : ℂ} (hz : z ∈ closedPolarSector a b) :
    Real.cos ((b - a) / 4) * (1 + ‖z‖) ≤
      ‖1 + Complex.exp (-((((a + b) / 2 : ℝ) : ℂ) * Complex.I)) * z‖ := by
  have hcos_pos : 0 < Real.cos ((b - a) / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rcases mem_closedPolarSector_iff.mp hz with rfl | ⟨r, θ, hr, hθ, rfl⟩
  · simp only [mul_zero, add_zero, norm_one, norm_zero, mul_one]
    exact Real.cos_le_one _
  · set μ : ℝ := (a + b) / 2
    set δ : ℝ := (b - a) / 2
    set ψ : ℝ := θ - μ
    have hδπ : δ < π := by dsimp only [δ]; linarith
    have hψ_le : |ψ| ≤ δ := by
      dsimp only [ψ, μ, δ]
      exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hrot : exp (-((μ : ℂ) * I)) * ((r : ℂ) * exp ((θ : ℂ) * I)) =
        (r : ℂ) * exp ((ψ : ℂ) * I) := by
      rw [mul_left_comm, ← exp_add, ← neg_mul, ← add_mul, ofReal_sub]
      congr 2
      ring
    rw [hrot, norm_ofReal_mul_exp hr.le θ]
    have hcos_le : Real.cos δ ≤ Real.cos ψ := by
      rw [← Real.cos_abs ψ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ) hδπ.le hψ_le
    have hhalf : Real.cos ((b - a) / 4) ^ 2 = (1 + Real.cos δ) / 2 := by
      have h := Real.cos_two_mul ((b - a) / 4)
      have harg : 2 * ((b - a) / 4) = δ := by dsimp only [δ]; ring
      rw [harg] at h
      linarith
    have hnorm_sq : ‖1 + (r : ℂ) * exp ((ψ : ℂ) * I)‖ ^ 2 = 1 + 2 * r * Real.cos ψ + r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im, zero_add,
        re_ofReal_mul_exp, im_ofReal_mul_exp]
      nlinarith [Real.sin_sq_add_cos_sq ψ]
    have hsq : (Real.cos ((b - a) / 4) * (1 + r)) ^ 2 ≤
        ‖1 + (r : ℂ) * exp ((ψ : ℂ) * I)‖ ^ 2 := by
      rw [mul_pow, hhalf, hnorm_sq]
      have h1 : 0 ≤ 2 * r * (Real.cos ψ - Real.cos δ) :=
        mul_nonneg (mul_nonneg (by norm_num) hr.le) (sub_nonneg.mpr hcos_le)
      have h2 : 0 ≤ (1 - Real.cos δ) / 2 * (1 - r) ^ 2 :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one δ)) (by norm_num)) (sq_nonneg _)
      nlinarith
    have hnonneg : 0 ≤ Real.cos ((b - a) / 4) * (1 + r) := mul_nonneg hcos_pos.le (by linarith)
    nlinarith [norm_nonneg (1 + (r : ℂ) * exp ((ψ : ℂ) * I))]

end GeometricEstimates

/-! ### 3. Bounded-Boundary Phragmén–Lindelöf Principle on Sectors -/

section BoundedBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Phragmén–Lindelöf principle on a sector**: if `f : ℂ → E` is complex-differentiable on
`openPolarSector a b`, continuous on `closedPolarSector a b`, satisfies
`f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c)` for some
`c < π / (b - a)` and `B : ℝ`, and is bounded in norm by `C` on both boundary rays `polarRay a`
and `polarRay b`, then `‖f z‖ ≤ C` on all of `closedPolarSector a b`. -/
theorem norm_le_of_phragmenLindelof_polarSector {a b C : ℝ} {f : ℂ → E}
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (hgrowth : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (ha : ∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ C)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ C)
    {z : ℂ} (hz : z ∈ closedPolarSector a b) : ‖f z‖ ≤ C := by
  rcases mem_closedPolarSector_iff.mp hz with rfl | ⟨r, θ, hr, hθ, rfl⟩
  · simpa using ha 0 le_rfl
  · let S : Set ℂ := Complex.im ⁻¹' Set.Ioo a b
    have hmaps_open : MapsTo Complex.exp S (openPolarSector a b) := fun w hw ↦ by
      rw [openPolarSector_eq_image_exp]
      exact ⟨w, hw, rfl⟩
    have hmaps_closed : MapsTo Complex.exp (Complex.im ⁻¹' Set.Icc a b) (closedPolarSector a b) :=
      fun w hw ↦ by
        have hexp : Complex.exp w =
            (Real.exp w.re : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
          conv_lhs => rw [← Complex.re_add_im w, Complex.exp_add, ← Complex.ofReal_exp]
        rw [hexp]
        exact ofReal_mul_exp_mem_closedPolarSector (Real.exp_pos _).le hw
    have hdiff : DiffContOnCl ℂ (f ∘ Complex.exp) (Complex.im ⁻¹' Set.Ioo a b) := by
      refine ⟨hd.comp Complex.differentiable_exp.differentiableOn hmaps_open, ?_⟩
      have hcl : closure (Complex.im ⁻¹' Set.Ioo a b) ⊆ Complex.im ⁻¹' Set.Icc a b :=
        closure_minimal (preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_im)
      exact (hc.comp Complex.continuous_exp.continuousOn hmaps_closed).mono hcl
    have hstrip : ∃ c < π / (b - a), ∃ B : ℝ,
        (f ∘ Complex.exp) =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 S]
          fun w ↦ Real.exp (B * Real.exp (c * |w.re|)) := by
      rcases hgrowth with ⟨c, hc_lt, B, hO⟩
      refine ⟨c, hc_lt, max B 0, ?_⟩
      rw [← comap_comap, comap_abs_atTop, comap_sup, inf_sup_right]
      refine IsBigO.sup ?_ ?_
      · have hexp_bot : Tendsto Complex.exp (comap Complex.re atBot ⊓ 𝓟 S)
            (𝓝[closedPolarSector a b] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · rw [tendsto_zero_iff_norm_tendsto_zero]
            have hnorm : (fun w : ℂ ↦ ‖Complex.exp w‖) = fun w : ℂ ↦ Real.exp w.re :=
              funext Complex.norm_exp
            rw [hnorm]
            exact Real.tendsto_exp_atBot.comp (tendsto_comap.mono_left inf_le_left)
          · filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun w hw ↦
              openPolarSector_subset_closedPolarSector a b (hmaps_open hw))] with w hw
            exact hw
        have hf0 : Tendsto f (𝓝[closedPolarSector a b] 0) (𝓝 (f 0)) :=
          (hc.continuousWithinAt (zero_mem_closedPolarSector a b)).tendsto
        refine ((hf0.comp hexp_bot).isBigO_one ℝ).trans (isBigO_of_le _ fun w ↦ ?_)
        rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_le_exp_iff]
        exact mul_nonneg (le_max_right B 0) (Real.exp_pos _).le
      · have hexp_top : Tendsto Complex.exp (comap Complex.re atTop ⊓ 𝓟 S)
            (cobounded ℂ ⊓ 𝓟 (openPolarSector a b)) := by
          refine tendsto_inf.mpr ⟨?_, hmaps_open.tendsto.mono_left inf_le_right⟩
          rw [← tendsto_norm_atTop_iff_cobounded]
          have hnorm : (fun w : ℂ ↦ ‖Complex.exp w‖) = fun w : ℂ ↦ Real.exp w.re :=
            funext Complex.norm_exp
          rw [hnorm]
          exact Real.tendsto_exp_atTop.comp (tendsto_comap.mono_left inf_le_left)
        refine (hO.comp_tendsto hexp_top).trans (.of_norm_eventuallyLE ?_)
        simp only [EventuallyLE, eventually_inf_principal, eventually_comap, Function.comp_apply,
          Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, ← Real.exp_mul,
          Real.exp_le_exp]
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx w hre _
        rw [hre, abs_of_nonneg hx, mul_comm x c]
        exact mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos _).le
    have hle_ray : ∀ (γ : ℝ), (∀ r : ℝ, 0 ≤ r →
        ‖f ((r : ℂ) * Complex.exp ((γ : ℂ) * Complex.I))‖ ≤ C) →
        ∀ w : ℂ, w.im = γ → ‖(f ∘ Complex.exp) w‖ ≤ C := fun γ hγ w hw ↦ by
      have hexp : Complex.exp w = (Real.exp w.re : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) := by
        conv_lhs => rw [← Complex.re_add_im w, hw, Complex.exp_add, ← Complex.ofReal_exp]
      rw [Function.comp_apply, hexp]
      exact hγ (Real.exp w.re) (Real.exp_pos _).le
    let w₀ : ℂ := (Real.log r : ℂ) + (θ : ℂ) * Complex.I
    have hw₀_exp : Complex.exp w₀ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [w₀]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    have hw₀_im : w₀.im = θ := by simp [w₀]
    rw [← hw₀_exp]
    change ‖(f ∘ Complex.exp) w₀‖ ≤ C
    exact _root_.PhragmenLindelof.horizontal_strip hdiff hstrip (hle_ray a ha) (hle_ray b hb)
      (hw₀_im ▸ hθ.1) (hw₀_im ▸ hθ.2)

/-- Zero-boundary Phragmén–Lindelöf uniqueness on a sector. -/
theorem eq_zero_on_closedPolarSector_of_phragmenLindelof {a b : ℝ} {f : ℂ → E}
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (hgrowth : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (ha : ∀ r : ℝ, 0 ≤ r → f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) = 0)
    (hb : ∀ r : ℝ, 0 ≤ r → f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I)) = 0) :
    EqOn f 0 (closedPolarSector a b) := fun _ hz ↦
  norm_le_zero_iff.mp <| norm_le_of_phragmenLindelof_polarSector hd hc hgrowth
    (fun r hr ↦ by rw [ha r hr, norm_zero]) (fun r hr ↦ by rw [hb r hr, norm_zero]) hz

private lemma isBigO_exp_of_orderLE {a b ρ : ℝ} {f : ℂ → ℂ} (horder : TauCeti.OrderLE f ρ)
    (hρ : ρ < Real.pi / (b - a)) :
    ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c) := by
  let c := (ρ + Real.pi / (b - a)) / 2
  have hc1 : ρ < c := by dsimp only [c]; linarith
  have hc2 : c < Real.pi / (b - a) := by dsimp only [c]; linarith
  refine ⟨c, hc2, 1, ?_⟩
  simpa only [one_mul] using (horder.isBigO hc1).mono inf_le_left

/-- **Phragmén–Lindelöf principle on a sector for functions of finite order**: if `f : ℂ → ℂ` is
complex-differentiable on `openPolarSector a b`, continuous on `closedPolarSector a b`, has growth
order at most `ρ < π / (b - a)` (`TauCeti.OrderLE f ρ`), and satisfies `‖f z‖ ≤ C` on both
boundary rays `polarRay a` and `polarRay b`, then `‖f z‖ ≤ C` on `closedPolarSector a b`. -/
theorem norm_le_of_phragmenLindelof_polarSector_of_orderLE {a b C ρ : ℝ} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (horder : TauCeti.OrderLE f ρ) (hρ : ρ < Real.pi / (b - a))
    (ha : ∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ C)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ C)
    {z : ℂ} (hz : z ∈ closedPolarSector a b) : ‖f z‖ ≤ C :=
  norm_le_of_phragmenLindelof_polarSector hd hc (isBigO_exp_of_orderLE horder hρ) ha hb hz

end BoundedBoundary

/-! ### 4. Polynomial-Growth Phragmén–Lindelöf Principle on Sectors -/

section PolynomialGrowth

/-- **Polynomial-growth Phragmén–Lindelöf principle on a sector (real exponent)**: if `a < b`
with `b - a < 2 * π`, `α ≥ 0`, `f : ℂ → E` is holomorphic on `openPolarSector a b`, continuous on
`closedPolarSector a b`, satisfies `f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] exp (B * ‖z‖ ^ c)`
for some `c < π / (b - a)`, and satisfies `‖f (r * exp (a * I))‖ ≤ C_a * (1 + r) ^ α` and
`‖f (r * exp (b * I))‖ ≤ C_b * (1 + r) ^ α` for all `r ≥ 0`, then there exists `C₁ > 0` such that
`‖f z‖ ≤ C₁ * (1 + ‖z‖) ^ α` for all `z ∈ closedPolarSector a b`. -/
theorem exists_bound_rpow_of_phragmenLindelof_polarSector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b α : ℝ} {f : ℂ → E}
    (hab : a < b) (hba : b - a < 2 * Real.pi) (hα : 0 ≤ α)
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (hgrowth : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (ha : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ α)
    (hb : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ α) :
    ∃ C₁ > 0, ∀ z ∈ closedPolarSector a b, ‖f z‖ ≤ C₁ * (1 + ‖z‖) ^ α := by
  rcases ha with ⟨Ca, hCa, ha_bd⟩
  rcases hb with ⟨Cb, hCb, hb_bd⟩
  let C₀ := max Ca Cb
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hCa (le_max_left Ca Cb)
  let u₀_inv : ℂ := Complex.exp (-((((a + b) / 2 : ℝ) : ℂ) * Complex.I))
  let w : ℂ → ℂ := fun z ↦ 1 + u₀_inv * z
  let κ : ℝ := Real.cos ((b - a) / 4)
  have hκ_pos : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hw_slit : ∀ z ∈ closedPolarSector a b, w z ∈ Complex.slitPlane := fun z hz ↦
    add_exp_midpoint_mem_slitPlane_of_mem_closedPolarSector hba hz
  have hw_lower : ∀ z ∈ closedPolarSector a b, κ * (1 + ‖z‖) ≤ ‖w z‖ := fun z hz ↦
    cos_quarter_mul_one_add_norm_le_norm_add_exp_midpoint hab.le hba hz
  have hw_upper : ∀ z : ℂ, ‖w z‖ ≤ 1 + ‖z‖ := fun z ↦ by
    have hu : ‖u₀_inv‖ = 1 := by
      dsimp only [u₀_inv]
      rw [← neg_mul, ← Complex.ofReal_neg, norm_exp_ofReal_mul_I]
    calc ‖1 + u₀_inv * z‖ ≤ ‖(1 : ℂ)‖ + ‖u₀_inv * z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [norm_one, norm_mul, hu, one_mul]
  let g : ℂ → E := fun z ↦ (w z) ^ (-(α : ℂ)) • f z
  have hw_diff : Differentiable ℂ w :=
    (differentiable_const 1).add ((differentiable_const u₀_inv).mul differentiable_id)
  have hg_diff : DifferentiableOn ℂ g (openPolarSector a b) :=
    (hw_diff.differentiableOn.cpow_const fun z hz ↦
      hw_slit z (openPolarSector_subset_closedPolarSector a b hz)).smul hd
  have hg_cont : ContinuousOn g (closedPolarSector a b) :=
    (hw_diff.continuous.continuousOn.cpow_const fun z hz ↦ hw_slit z hz).smul hc
  have hw_pow_norm_le : ∀ z ∈ closedPolarSector a b,
      ‖(w z) ^ (-(α : ℂ))‖ ≤ κ ^ (-α) * (1 + ‖z‖) ^ (-α) := fun z hz ↦ by
    rw [← Complex.ofReal_neg α, Complex.norm_cpow_real, ← Real.mul_rpow hκ_pos.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hκ_pos (by positivity))
      (hw_lower z hz) (neg_nonpos.mpr hα)
  have hg_norm_le_const : ∀ z ∈ closedPolarSector a b, ‖g z‖ ≤ κ ^ (-α) * ‖f z‖ := by
    intro z hz
    rw [norm_smul]
    have h1 : (1 + ‖z‖) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (neg_nonpos.mpr hα)
    have h2 : ‖(w z) ^ (-(α : ℂ))‖ ≤ κ ^ (-α) :=
      (hw_pow_norm_le z hz).trans (mul_le_of_le_one_right (Real.rpow_nonneg hκ_pos.le _) h1)
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hg_growth : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      g =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c) := by
    rcases hgrowth with ⟨c, hc_lt, B, hO⟩
    refine ⟨c, hc_lt, B, .trans (.of_bound (κ ^ (-α)) ?_) hO⟩
    filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦
      hg_norm_le_const z (openPolarSector_subset_closedPolarSector a b hz))] with z hz
    exact hz
  let M : ℝ := C₀ * κ ^ (-α)
  have hM_pos : 0 < M := mul_pos hC₀ (Real.rpow_pos_of_pos hκ_pos _)
  have hg_ray_bound : ∀ {θ Cθ : ℝ}, θ ∈ Set.Icc a b → 0 < Cθ → Cθ ≤ C₀ →
      (∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Cθ * (1 + r) ^ α) →
      ∀ r : ℝ, 0 ≤ r → ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M := by
    intro θ Cθ hθ _ hCθ hf_bd r hr
    let z : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)
    have h1r : 0 < 1 + r := by linarith
    calc ‖g z‖ = ‖(w z) ^ (-(α : ℂ))‖ * ‖f z‖ := norm_smul _ _
      _ ≤ (κ ^ (-α) * (1 + ‖z‖) ^ (-α)) * (Cθ * (1 + r) ^ α) :=
          mul_le_mul (hw_pow_norm_le z (ofReal_mul_exp_mem_closedPolarSector hr hθ))
            (hf_bd r hr) (norm_nonneg _) (by positivity)
      _ ≤ (κ ^ (-α) * (1 + r) ^ (-α)) * (C₀ * (1 + r) ^ α) := by
          rw [norm_ofReal_mul_exp hr θ]; gcongr
      _ = C₀ * κ ^ (-α) * ((1 + r) ^ (-α) * (1 + r) ^ α) := by ring
      _ = M := by rw [← Real.rpow_add h1r, neg_add_cancel, Real.rpow_zero, mul_one]
  have hg_le : ∀ z ∈ closedPolarSector a b, ‖g z‖ ≤ M := fun z hz ↦
    norm_le_of_phragmenLindelof_polarSector hg_diff hg_cont hg_growth
      (hg_ray_bound (left_mem_Icc.mpr hab.le) hCa (le_max_left Ca Cb) ha_bd)
      (hg_ray_bound (right_mem_Icc.mpr hab.le) hCb (le_max_right Ca Cb) hb_bd) hz
  refine ⟨M, hM_pos, fun z hz ↦ ?_⟩
  have hw_ne : w z ≠ 0 := slitPlane_ne_zero (hw_slit z hz)
  have hrec : f z = (w z) ^ (α : ℂ) • g z := by
    dsimp only [g]
    rw [smul_smul, ← Complex.cpow_add _ _ hw_ne, add_neg_cancel, Complex.cpow_zero, one_smul]
  rw [hrec, norm_smul, Complex.norm_cpow_real]
  calc ‖w z‖ ^ α * ‖g z‖
      ≤ (1 + ‖z‖) ^ α * M :=
        mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hw_upper z) hα) (hg_le z hz)
          (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
    _ = M * (1 + ‖z‖) ^ α := mul_comm _ _

/-- **Polynomial-growth Phragmén–Lindelöf principle on a sector (natural exponent)** -/
theorem exists_bound_pow_of_phragmenLindelof_polarSector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : ℝ} {m : ℕ} {f : ℂ → E}
    (hab : a < b) (hba : b - a < 2 * Real.pi)
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (hgrowth : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (ha : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m)
    (hb : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m) :
    ∃ C₁ > 0, ∀ z ∈ closedPolarSector a b, ‖f z‖ ≤ C₁ * (1 + ‖z‖) ^ m := by
  simpa only [Real.rpow_natCast] using
    exists_bound_rpow_of_phragmenLindelof_polarSector hab hba (Nat.cast_nonneg m) hd hc hgrowth
      (by simpa only [Real.rpow_natCast] using ha)
      (by simpa only [Real.rpow_natCast] using hb)

private lemma exists_ray_bound_of_isBigO {E : Type*} [NormedAddCommGroup E]
    {a b α θ : ℝ} {f : ℂ → E} (hα : 0 ≤ α) (hθ : θ ∈ Set.Icc a b)
    (hc : ContinuousOn f (closedPolarSector a b))
    (hO : (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =O[atTop]
      fun r : ℝ ↦ r ^ α) :
    ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ α := by
  obtain ⟨M, hM_pos, hM⟩ := hO.exists_pos
  have hM_ev := hM.bound
  rw [eventually_atTop] at hM_ev
  obtain ⟨R₀, hR₀⟩ := hM_ev
  let R := max R₀ 1
  have hR_pos : 0 ≤ R := zero_le_one.trans (le_max_right R₀ 1)
  let φ : ℝ → ℂ := fun r ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hfφ_cont : ContinuousOn (fun r ↦ ‖f (φ r)‖) (Set.Icc 0 R) :=
    (hc.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      (fun _ (hr : _ ∈ Set.Icc (0 : ℝ) R) ↦ ofReal_mul_exp_mem_closedPolarSector hr.1 hθ)).norm
  obtain ⟨r₀, _, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR_pos⟩ hfφ_cont
  let C₀ := max M (max ‖f (φ r₀)‖ 1)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hM_pos (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun r hr ↦ ?_⟩
  rcases le_or_gt r R with hrR | hrR
  · have h1 : ‖f (φ r)‖ ≤ C₀ :=
      (hr₀_max ⟨hr, hrR⟩).trans ((le_max_left _ 1).trans (le_max_right M _))
    have h2 : 1 ≤ (1 + r) ^ α := Real.one_le_rpow (by linarith) hα
    calc ‖f (φ r)‖ ≤ C₀ * 1 := by linarith
      _ ≤ C₀ * (1 + r) ^ α := mul_le_mul_of_nonneg_left h2 hC₀_pos.le
  · have hr_pos : 0 < r := (zero_lt_one.trans_le (le_max_right R₀ 1)).trans hrR
    have hbd := hR₀ r ((le_max_left R₀ 1).trans hrR.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le α)] at hbd
    have hpow : r ^ α ≤ (1 + r) ^ α := Real.rpow_le_rpow hr_pos.le (by linarith) hα
    calc ‖f (φ r)‖ ≤ M * r ^ α := hbd
      _ ≤ C₀ * (1 + r) ^ α :=
          mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg hr_pos.le α) hC₀_pos.le

/-- **Asymptotic polynomial-growth Phragmén–Lindelöf principle on a sector**: if `a < b` with
`b - a < 2 * π`, `0 ≤ α`, `f : ℂ → E` is holomorphic on `openPolarSector a b`, continuous on
`closedPolarSector a b`, has growth `O(exp (B * ‖z‖ ^ c))` (`c < π / (b - a)`), and is
`O(r ^ α)` along both boundary rays as `r → +∞`, then `f =O[cobounded ℂ ⊓ 𝓟 (closedPolarSector a b)]
fun z ↦ ‖z‖ ^ α`. -/
theorem isBigO_rpow_of_phragmenLindelof_polarSector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b α : ℝ} {f : ℂ → E}
    (hab : a < b) (hba : b - a < 2 * Real.pi) (hα : 0 ≤ α)
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (hgrowth : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (openPolarSector a b)] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (ha : (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))) =O[atTop]
      fun r : ℝ ↦ r ^ α)
    (hb : (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))) =O[atTop]
      fun r : ℝ ↦ r ^ α) :
    f =O[cobounded ℂ ⊓ 𝓟 (closedPolarSector a b)] fun z ↦ ‖z‖ ^ α := by
  obtain ⟨C₁, hC₁, hbd⟩ :=
    exists_bound_rpow_of_phragmenLindelof_polarSector hab hba hα hd hc hgrowth
      (exists_ray_bound_of_isBigO hα (left_mem_Icc.mpr hab.le) hc ha)
      (exists_ray_bound_of_isBigO hα (right_mem_Icc.mpr hab.le) hc hb)
  refine IsBigO.of_bound (C₁ * 2 ^ α) ?_
  filter_upwards [(eventually_cobounded_le_norm 1).filter_mono inf_le_left,
    (eventually_mem_principal (closedPolarSector a b)).filter_mono inf_le_right] with z hz1 hz_mem
  have hpow : (1 + ‖z‖) ^ α ≤ 2 ^ α * ‖z‖ ^ α := by
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg z)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hα
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) α)]
  calc ‖f z‖ ≤ C₁ * (1 + ‖z‖) ^ α := hbd z hz_mem
    _ ≤ C₁ * (2 ^ α * ‖z‖ ^ α) := mul_le_mul_of_nonneg_left hpow hC₁.le
    _ = C₁ * 2 ^ α * ‖z‖ ^ α := (mul_assoc _ _ _).symm

/-- **Finite-order polynomial-growth Phragmén–Lindelöf principle on a sector (real exponent)**:
for `f : ℂ → ℂ` with `TauCeti.OrderLE f ρ` (`ρ < π / (b - a)`) on a sector of opening
`0 < b - a < 2 * π`, `O((1 + r) ^ α)` bounds (`α ≥ 0`) on both boundary rays extend to all of
`closedPolarSector a b`. -/
theorem exists_bound_rpow_of_phragmenLindelof_polarSector_of_orderLE
    {a b α ρ : ℝ} {f : ℂ → ℂ}
    (hab : a < b) (hba : b - a < 2 * Real.pi) (hα : 0 ≤ α)
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (horder : TauCeti.OrderLE f ρ) (hρ : ρ < Real.pi / (b - a))
    (ha : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ α)
    (hb : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ α) :
    ∃ C₁ > 0, ∀ z ∈ closedPolarSector a b, ‖f z‖ ≤ C₁ * (1 + ‖z‖) ^ α :=
  exists_bound_rpow_of_phragmenLindelof_polarSector hab hba hα hd hc
    (isBigO_exp_of_orderLE horder hρ) ha hb

/-- **Finite-order polynomial-growth Phragmén–Lindelöf principle on a sector (natural exponent)** -/
theorem exists_bound_pow_of_phragmenLindelof_polarSector_of_orderLE
    {a b ρ : ℝ} {m : ℕ} {f : ℂ → ℂ}
    (hab : a < b) (hba : b - a < 2 * Real.pi)
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (horder : TauCeti.OrderLE f ρ) (hρ : ρ < Real.pi / (b - a))
    (ha : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m)
    (hb : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m) :
    ∃ C₁ > 0, ∀ z ∈ closedPolarSector a b, ‖f z‖ ≤ C₁ * (1 + ‖z‖) ^ m := by
  simpa only [Real.rpow_natCast] using
    exists_bound_rpow_of_phragmenLindelof_polarSector_of_orderLE hab hba (Nat.cast_nonneg m)
      hd hc horder hρ (by simpa only [Real.rpow_natCast] using ha)
      (by simpa only [Real.rpow_natCast] using hb)

/-- **Asymptotic finite-order polynomial-growth Phragmén–Lindelöf principle on a sector** -/
theorem isBigO_rpow_of_phragmenLindelof_polarSector_of_orderLE
    {a b α ρ : ℝ} {f : ℂ → ℂ}
    (hab : a < b) (hba : b - a < 2 * Real.pi) (hα : 0 ≤ α)
    (hd : DifferentiableOn ℂ f (openPolarSector a b))
    (hc : ContinuousOn f (closedPolarSector a b))
    (horder : TauCeti.OrderLE f ρ) (hρ : ρ < Real.pi / (b - a))
    (ha : (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))) =O[atTop]
      fun r : ℝ ↦ r ^ α)
    (hb : (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))) =O[atTop]
      fun r : ℝ ↦ r ^ α) :
    f =O[cobounded ℂ ⊓ 𝓟 (closedPolarSector a b)] fun z ↦ ‖z‖ ^ α :=
  isBigO_rpow_of_phragmenLindelof_polarSector hab hba hα hd hc
    (isBigO_exp_of_orderLE horder hρ) ha hb

end PolynomialGrowth

/-! ### 5. Entire Rigidity from Ray Bounds and Sector Splitting -/

section SectorSplittingRigidity

private lemma order_lt_pi_div_of_cond {ρ d : ℝ} (hρ0 : 0 ≤ ρ) (hd : 0 < d)
    (hcond : 0 < ρ → d < Real.pi / ρ) : ρ < Real.pi / d := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · exact div_pos Real.pi_pos hd
  · exact (lt_div_iff₀ hd).mpr ((lt_div_iff₀' hρ_pos).mp (hcond hρ_pos))

private lemma ray_poly_bound_of_bounded {f : ℂ → ℂ} {θ₁ θ₂ θ M : ℝ} (m : ℕ)
    (hdisj : Disjoint (polarRay θ) (openPolarSector θ₁ θ₂))
    (hbd : ∀ z ∉ openPolarSector θ₁ θ₂, ‖f z‖ ≤ M) :
    ∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ max M 1 * (1 + r) ^ m :=
  fun r hr ↦ by
    have hnot : (r : ℂ) * exp ((θ : ℂ) * I) ∉ openPolarSector θ₁ θ₂ :=
      Set.disjoint_left.mp hdisj (ofReal_mul_exp_mem_polarRay hr)
    have h1 : (1 : ℝ) ≤ (1 + r) ^ m := one_le_pow₀ (by linarith)
    calc ‖f ((r : ℂ) * exp ((θ : ℂ) * I))‖ ≤ M := hbd _ hnot
      _ ≤ max M 1 * 1 := by linarith [le_max_left M 1]
      _ ≤ max M 1 * (1 + r) ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma poly_bound_subsector_of_orderLE {f : ℂ → ℂ} {ρ a b M : ℝ} {m : ℕ}
    (hf : Differentiable ℂ f) (horder : TauCeti.OrderLE f ρ) (hρ : 0 ≤ ρ)
    (hab : a ≤ b) (hba : b - a < 2 * Real.pi) (hcond : 0 < ρ → b - a < Real.pi / ρ)
    (h0 : ‖f 0‖ ≤ max M 1)
    (ha : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m)
    (hb : ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m) :
    ∃ C₁ > 0, ∀ z ∈ closedPolarSector a b, ‖f z‖ ≤ C₁ * (1 + ‖z‖) ^ m := by
  rcases hab.eq_or_lt with rfl | h_lt
  · rcases ha with ⟨Ca, hCa, ha_bd⟩
    refine ⟨max Ca (max M 1), lt_of_lt_of_le hCa (le_max_left _ _), fun z hz ↦ ?_⟩
    rcases mem_closedPolarSector_iff.mp hz with rfl | ⟨r, θ, hr, hθ, rfl⟩
    · simpa using h0.trans (le_max_right Ca _)
    · have hθ_eq : θ = a := le_antisymm hθ.2 hθ.1
      subst hθ_eq
      rw [norm_ofReal_mul_exp hr.le θ]
      exact (ha_bd r hr.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact exists_bound_pow_of_phragmenLindelof_polarSector_of_orderLE h_lt hba
      hf.differentiableOn hf.continuous.continuousOn horder
      (order_lt_pi_div_of_cond hρ (sub_pos.mpr h_lt) hcond) ha hb

private lemma isConst_of_polynomial_bounded_on_polarRay {p : Polynomial ℂ} {θ M : ℝ}
    (hbd : ∀ r : ℝ, 0 ≤ r → ‖p.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M) :
    p.eval.IsConst := by
  by_cases hdeg : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    intro x y
    simp
  · exfalso
    have hdeg_pos : 0 < p.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have hnorm : Tendsto (fun r : ℝ ↦ ‖(r : ℂ) * exp ((θ : ℂ) * I)‖) atTop atTop :=
      (tendsto_norm_atTop_iff_cobounded.mpr (tendsto_polarRay_cobounded θ))
    have hcomp := Polynomial.tendsto_norm_atTop p hdeg_pos hnorm
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hcomp (M + 1))
    linarith [hR (max R 0) (le_max_left R 0), hbd (max R 0) (le_max_right R 0)]

/-- **Entire constancy rigidity from exterior boundedness and ray polynomial growth**:
if `f : ℂ → ℂ` is entire of finite growth order `TauCeti.OrderLE f ρ` (`0 ≤ ρ`), bounded by `M`
outside `openPolarSector θ₁ θ₂` (`0 ≤ θ₂ - θ₁ < 2 * π`), and grows at most polynomially on an
interior splitting ray `polarRay φ` (`φ ∈ [θ₁, θ₂]`) satisfying `φ - θ₁ < π / ρ` and
`θ₂ - φ < π / ρ` (when `0 < ρ`), then `f` is constant. -/
theorem isConst_of_orderLE_of_bounded_outside_polarSector_of_ray_poly
    {f : ℂ → ℂ} {ρ θ₁ θ₂ φ M : ℝ}
    (hf : Differentiable ℂ f) (horder : TauCeti.OrderLE f ρ) (hρ : 0 ≤ ρ)
    (hθ : θ₁ ≤ θ₂) (hθ_lt : θ₂ - θ₁ < 2 * Real.pi)
    (hbd : ∀ z ∉ openPolarSector θ₁ θ₂, ‖f z‖ ≤ M)
    (hφ : φ ∈ Set.Icc θ₁ θ₂)
    (hφ₁ : 0 < ρ → φ - θ₁ < Real.pi / ρ)
    (hφ₂ : 0 < ρ → θ₂ - φ < Real.pi / ρ)
    (hray : ∃ (m : ℕ) (C₀ : ℝ), 0 < C₀ ∧
      ∀ r : ℝ, 0 ≤ r →
        ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m) :
    f.IsConst := by
  rcases hray with ⟨m, C₀, hC₀, hray_bd⟩
  have hdisj₁ : Disjoint (polarRay θ₁) (openPolarSector θ₁ θ₂) :=
    polarRay_disjoint_openPolarSector_left hθ hθ_lt.le
  have hdisj₂ : Disjoint (polarRay θ₂) (openPolarSector θ₁ θ₂) :=
    polarRay_disjoint_openPolarSector_right hθ hθ_lt.le
  have h0 : ‖f 0‖ ≤ max M 1 := (hbd 0 (zero_notMem_openPolarSector θ₁ θ₂)).trans (le_max_left M 1)
  have hray₁ : ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * exp ((θ₁ : ℂ) * I))‖ ≤ max M 1 * (1 + r) ^ m :=
    ray_poly_bound_of_bounded m hdisj₁ hbd
  have hray₂ : ∀ r : ℝ, 0 ≤ r →
      ‖f ((r : ℂ) * exp ((θ₂ : ℂ) * I))‖ ≤ max M 1 * (1 + r) ^ m :=
    ray_poly_bound_of_bounded m hdisj₂ hbd
  obtain ⟨C₁, hC₁, hbd₁⟩ := poly_bound_subsector_of_orderLE hf horder hρ hφ.1
    (by linarith [hφ.2, hθ_lt]) hφ₁ h0 ⟨max M 1, by positivity, hray₁⟩ ⟨C₀, hC₀, hray_bd⟩
  obtain ⟨C₂, hC₂, hbd₂⟩ := poly_bound_subsector_of_orderLE hf horder hρ hφ.2
    (by linarith [hφ.1, hθ_lt]) hφ₂ h0 ⟨C₀, hC₀, hray_bd⟩ ⟨max M 1, by positivity, hray₂⟩
  let C₃ := max (max C₁ C₂) (max M 1)
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hglobal : ∀ z : ℂ, ‖f z‖ ≤ C₃ * (1 + ‖z‖) ^ m := fun z ↦ by
    by_cases hz : z ∈ openPolarSector θ₁ θ₂
    · have hz_cl : z ∈ closedPolarSector θ₁ φ ∪ closedPolarSector φ θ₂ := by
        rw [closedPolarSector_union hφ.1 hφ.2]
        exact openPolarSector_subset_closedPolarSector θ₁ θ₂ hz
      rcases hz_cl with hz₁ | hz₂
      · exact (hbd₁ z hz₁).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (pow_nonneg (by positivity) _))
      · exact (hbd₂ z hz₂).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (pow_nonneg (by positivity) _))
    · have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg z])
      calc ‖f z‖ ≤ M := hbd z hz
        _ ≤ C₃ * 1 := by linarith [(le_max_left M 1).trans (le_max_right (max C₁ C₂) _)]
        _ ≤ C₃ * (1 + ‖z‖) ^ m := mul_le_mul_of_nonneg_left h1 hC₃_pos.le
  have hf_bigO : f =O[cobounded ℂ] (· ^ m) := by
    refine IsBigO.of_bound (C₃ * 2 ^ m) ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz1
    have hpow : (1 + ‖z‖) ^ m ≤ 2 ^ m * ‖z‖ ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    rw [norm_pow]
    calc ‖f z‖ ≤ C₃ * (1 + ‖z‖) ^ m := hglobal z
      _ ≤ C₃ * (2 ^ m * ‖z‖ ^ m) := mul_le_mul_of_nonneg_left hpow hC₃_pos.le
      _ = C₃ * 2 ^ m * ‖z‖ ^ m := (mul_assoc _ _ _).symm
  obtain ⟨p, _, rfl⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow hf_bigO
  exact isConst_of_polynomial_bounded_on_polarRay fun r hr ↦
    hbd _ (Set.disjoint_left.mp hdisj₁ (ofReal_mul_exp_mem_polarRay hr))

/-- **Asymptotic ray-growth version of entire sector-splitting rigidity** -/
theorem isConst_of_orderLE_of_bounded_outside_polarSector_of_ray_isBigO
    {f : ℂ → ℂ} {ρ θ₁ θ₂ φ α : ℝ}
    (hf : Differentiable ℂ f) (horder : TauCeti.OrderLE f ρ) (hρ : 0 ≤ ρ)
    (hθ : θ₁ ≤ θ₂) (hθ_lt : θ₂ - θ₁ < 2 * Real.pi)
    (hbd : Bornology.IsBounded (f '' (openPolarSector θ₁ θ₂)ᶜ))
    (hφ : φ ∈ Set.Icc θ₁ θ₂)
    (hφ₁ : 0 < ρ → φ - θ₁ < Real.pi / ρ)
    (hφ₂ : 0 < ρ → θ₂ - φ < Real.pi / ρ)
    (hα : 0 ≤ α)
    (hray : (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =O[atTop]
      fun r : ℝ ↦ r ^ α) :
    f.IsConst := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbd
  obtain ⟨C₀, hC₀, hray_bd⟩ := exists_ray_bound_of_isBigO hα hφ hf.continuous.continuousOn hray
  let m : ℕ := Nat.ceil α
  refine isConst_of_orderLE_of_bounded_outside_polarSector_of_ray_poly hf horder hρ hθ hθ_lt
    (fun z hz ↦ hM _ (mem_image_of_mem f hz)) hφ hφ₁ hφ₂ ⟨m, C₀, hC₀, fun r hr ↦ ?_⟩
  have hpow : (1 + r) ^ α ≤ (1 + r) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil α)
  exact (hray_bd r hr).trans (mul_le_mul_of_nonneg_left hpow hC₀.le)

/-- **Entire constancy rigidity from boundedness outside a small sector**:
if `f : ℂ → ℂ` is entire of finite order `TauCeti.OrderLE f ρ` (`0 ≤ ρ`), bounded outside a
sector `openPolarSector θ₁ θ₂` of opening `0 ≤ θ₂ - θ₁ < 2 * π` satisfying `θ₂ - θ₁ < π / ρ`
(when `0 < ρ`), then `f` is constant. -/
theorem isConst_of_orderLE_of_bounded_outside_small_polarSector
    {f : ℂ → ℂ} {ρ θ₁ θ₂ M : ℝ}
    (hf : Differentiable ℂ f) (horder : TauCeti.OrderLE f ρ) (hρ : 0 ≤ ρ)
    (hθ : θ₁ ≤ θ₂) (hθ_lt : θ₂ - θ₁ < 2 * Real.pi)
    (hsmall : 0 < ρ → θ₂ - θ₁ < Real.pi / ρ)
    (hbd : ∀ z ∉ openPolarSector θ₁ θ₂, ‖f z‖ ≤ M) :
    f.IsConst := by
  have hdisj : Disjoint (polarRay θ₁) (openPolarSector θ₁ θ₂) :=
    polarRay_disjoint_openPolarSector_left hθ hθ_lt.le
  refine isConst_of_orderLE_of_bounded_outside_polarSector_of_ray_poly hf horder hρ hθ hθ_lt hbd
    (left_mem_Icc.mpr hθ) (fun hρ_pos ↦ by rw [sub_self]; exact div_pos Real.pi_pos hρ_pos)
    hsmall ⟨0, max M 1, by positivity, fun r hr ↦ ?_⟩
  have hnot : (r : ℂ) * exp ((θ₁ : ℂ) * I) ∉ openPolarSector θ₁ θ₂ :=
    Set.disjoint_left.mp hdisj (ofReal_mul_exp_mem_polarRay hr)
  simpa using (hbd _ hnot).trans (le_max_left M 1)

/-- **Closed-sector complement formulation of entire sector-splitting rigidity**:
if `f : ℂ → ℂ` is bounded on the complementary closed sector `closedPolarSector θ₂ (θ₁ + 2 * π)`
(`0 ≤ θ₂ - θ₁ < 2 * π`) and grows at most polynomially on an interior ray `φ ∈ [θ₁, θ₂]` with
`φ - θ₁ < π / ρ` and `θ₂ - φ < π / ρ` (for `0 < ρ`), then `f` is constant. -/
theorem isConst_of_orderLE_of_bounded_on_closedPolarSector_compl
    {f : ℂ → ℂ} {ρ θ₁ θ₂ φ M : ℝ}
    (hf : Differentiable ℂ f) (horder : TauCeti.OrderLE f ρ) (hρ : 0 ≤ ρ)
    (hθ : θ₁ ≤ θ₂) (hθ_lt : θ₂ - θ₁ < 2 * Real.pi)
    (hbd : ∀ z ∈ closedPolarSector θ₂ (θ₁ + 2 * Real.pi), ‖f z‖ ≤ M)
    (hφ : φ ∈ Set.Icc θ₁ θ₂)
    (hφ₁ : 0 < ρ → φ - θ₁ < Real.pi / ρ)
    (hφ₂ : 0 < ρ → θ₂ - φ < Real.pi / ρ)
    (hray : ∃ (m : ℕ) (C₀ : ℝ), 0 < C₀ ∧
      ∀ r : ℝ, 0 ≤ r →
        ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ≤ C₀ * (1 + r) ^ m) :
    f.IsConst := by
  refine isConst_of_orderLE_of_bounded_outside_polarSector_of_ray_poly hf horder hρ hθ hθ_lt
    (fun z hz ↦ hbd z ?_) hφ hφ₁ hφ₂ hray
  rwa [← compl_openPolarSector hθ_lt.le]

end SectorSplittingRigidity

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma norm_exp_neg_ofReal_mul_exp_le_one {θ r : ℝ} (hcos : Real.cos θ = 1 / 2)
    (hr : 0 ≤ r) :
    ‖Complex.exp (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤ 1 := by
  rw [norm_exp, neg_re, re_ofReal_mul_exp, hcos, Real.exp_le_one_iff]
  nlinarith

private lemma one_lt_pi_div_two_pi_div_three :
    (1 : ℝ) < Real.pi / (Real.pi / 3 - -(Real.pi / 3)) := by
  have hpos : 0 < 2 * Real.pi / 3 := by positivity
  rw [show Real.pi / 3 - -(Real.pi / 3) = 2 * Real.pi / 3 by ring, lt_div_iff₀ hpos]
  linarith [Real.pi_pos]

/-- **Positive non-vacuity witness for bounded-boundary sector Phragmén–Lindelöf**:
the non-constant entire function `z ↦ Complex.exp (-z)` has growth order `≤ 1 < 3 / 2 = π / (2π/3)`,
is bounded by `1` on the boundary rays `±π/3` (since `cos (±π/3) = 1/2 > 0`), and satisfies
`‖Complex.exp (-z)‖ ≤ 1` on the closed sector `closedPolarSector (-π/3) (π/3)`. -/
theorem exp_neg_phragmenLindelof_polarSector_witness :
    ¬ (fun z : ℂ ↦ Complex.exp (-z)).IsConst ∧
      ∀ z ∈ closedPolarSector (-(Real.pi / 3)) (Real.pi / 3), ‖Complex.exp (-z)‖ ≤ 1 := by
  refine ⟨fun hc ↦ ?_, fun z hz ↦ ?_⟩
  · have h := congrArg norm (hc 0 (-1))
    simp only [neg_zero, exp_zero, norm_one, neg_neg, norm_exp, one_re] at h
    linarith [Real.one_lt_exp_iff.mpr one_pos]
  · have horder : TauCeti.OrderLE (fun w : ℂ ↦ Complex.exp (-w)) 1 := by
      simpa using TauCeti.orderLE_cexp_mul (-1)
    exact norm_le_of_phragmenLindelof_polarSector_of_orderLE
      (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
      (Complex.differentiable_exp.comp differentiable_neg).continuous.continuousOn
      horder one_lt_pi_div_two_pi_div_three
      (fun _ hr ↦ norm_exp_neg_ofReal_mul_exp_le_one
        (by rw [Real.cos_neg, Real.cos_pi_div_three]) hr)
      (fun _ hr ↦ norm_exp_neg_ofReal_mul_exp_le_one Real.cos_pi_div_three hr) hz

/-- **Positive non-vacuity witness for polynomial-growth sector Phragmén–Lindelöf**:
the non-polynomial entire function `z ↦ z + Complex.exp (-z)` has growth order `≤ 1 < 3 / 2`,
grows at most linearly on both boundary rays `±π/3`, and admits a uniform linear bound on
`closedPolarSector (-π/3) (π/3)`. -/
theorem add_exp_neg_poly_phragmenLindelof_polarSector_witness :
    (∃ C₁ > 0, ∀ z ∈ closedPolarSector (-(Real.pi / 3)) (Real.pi / 3),
      ‖z + Complex.exp (-z)‖ ≤ C₁ * (1 + ‖z‖) ^ (1 : ℕ)) ∧
      ¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, z + Complex.exp (-z) = p.eval z := by
  constructor
  · have hdiff : Differentiable ℂ (fun w : ℂ ↦ w + Complex.exp (-w)) :=
      differentiable_id.add (Complex.differentiable_exp.comp differentiable_neg)
    have horder : TauCeti.OrderLE (fun w : ℂ ↦ w + Complex.exp (-w)) 1 := by
      have hid : TauCeti.OrderLE (fun w : ℂ ↦ w) 1 := by
        simpa using (Polynomial.X (R := ℂ)).orderLE_eval.mono zero_le_one
      exact hid.add (by simpa using TauCeti.orderLE_cexp_mul (-1))
    have hray : ∀ θ : ℝ, Real.cos θ = 1 / 2 → ∃ C₀ > 0, ∀ r : ℝ, 0 ≤ r →
        ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤
          C₀ * (1 + r) ^ (1 : ℕ) := fun θ hcos ↦ ⟨1, zero_lt_one, fun r hr ↦ by
      calc ‖(r : ℂ) * exp ((θ : ℂ) * I) + exp (-((r : ℂ) * exp ((θ : ℂ) * I)))‖
          ≤ ‖(r : ℂ) * exp ((θ : ℂ) * I)‖ + ‖exp (-((r : ℂ) * exp ((θ : ℂ) * I)))‖ :=
            norm_add_le _ _
        _ ≤ r + 1 := add_le_add (norm_ofReal_mul_exp hr θ).le
            (norm_exp_neg_ofReal_mul_exp_le_one hcos hr)
        _ = 1 * (1 + r) ^ (1 : ℕ) := by ring⟩
    exact exists_bound_pow_of_phragmenLindelof_polarSector_of_orderLE
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hdiff.differentiableOn
      hdiff.continuous.continuousOn horder one_lt_pi_div_two_pi_div_three
      (hray (-(Real.pi / 3)) (by rw [Real.cos_neg, Real.cos_pi_div_three]))
      (hray (Real.pi / 3) Real.cos_pi_div_three)
  · rintro ⟨p, hp⟩
    have hexp : ∀ z : ℂ, Complex.exp (-z) = (p - Polynomial.X).eval z := fun z ↦ by
      have h := hp z
      simp only [Polynomial.eval_sub, Polynomial.eval_X]
      linear_combination h
    have horder0 : TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (-z)) 0 := by
      rw [show (fun z : ℂ ↦ Complex.exp (-z)) = (p - Polynomial.X).eval from funext hexp]
      exact (p - Polynomial.X).orderLE_eval
    have hcomp : TauCeti.OrderLE Complex.exp 0 := by
      simpa using horder0.comp_mul_add (-1) 0
    linarith [TauCeti.orderLE_cexp_iff.mp hcomp]

/-- **Critical-exponent sharpness witness (`c = 1` on `(-π/2, π/2)`)**:
`Complex.exp` is entire of order `1 = π / (π/2 - (-π/2))`, is bounded by `1` on both boundary
rays `±π/2`, yet is unbounded on `closedPolarSector (-π/2) (π/2)`. -/
theorem exp_unbounded_on_rightHalfPlane_polarSector :
    TauCeti.OrderLE Complex.exp 1 ∧
      (∀ r : ℝ, 0 ≤ r →
        ‖Complex.exp ((r : ℂ) * Complex.exp ((-(Real.pi / 2) : ℂ) * Complex.I))‖ = 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ‖Complex.exp ((r : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I))‖ = 1) ∧
      ¬ ∃ C : ℝ, ∀ z ∈ closedPolarSector (-(Real.pi / 2)) (Real.pi / 2),
        ‖Complex.exp z‖ ≤ C := by
  refine ⟨TauCeti.orderLE_cexp_iff.mpr le_rfl, ?_, ?_, ?_⟩
  · intro r _
    rw [norm_exp, show (-(Real.pi / 2 : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) by push_cast; rfl,
      re_ofReal_mul_exp, Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.exp_zero]
  · intro r _
    rw [norm_exp, re_ofReal_mul_exp, Real.cos_pi_div_two, mul_zero, Real.exp_zero]
  · rintro ⟨C, hC⟩
    obtain ⟨x, hx⟩ := exists_nat_gt (max C 0)
    have hmemx : (x : ℂ) ∈ closedPolarSector (-(Real.pi / 2)) (Real.pi / 2) := by
      have h := ofReal_mul_exp_mem_closedPolarSector (a := -(Real.pi / 2)) (b := Real.pi / 2)
        (r := (x : ℝ)) (θ := 0) (Nat.cast_nonneg x)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      simpa using h
    have hle := hC (x : ℂ) hmemx
    rw [Complex.norm_exp, ← ofReal_natCast, ofReal_re] at hle
    have hx_lt : (x : ℝ) < Real.exp (x : ℝ) := by linarith [Real.add_one_le_exp (x : ℝ)]
    linarith [le_max_left C 0]

/-- **Critical-exponent sharpness witness (`c = 2` on `(-π/4, π/4)`)**:
`z ↦ Complex.exp (z ^ 2)` is entire of order `2 = π / (π/4 - (-π/4))`, has norm identically `1`
on both boundary rays `±π/4` (where `(r * exp (±π/4 * I)) ^ 2 = ±r ^ 2 * I`), yet is unbounded on
`closedPolarSector (-π/4) (π/4)`. -/
theorem exp_sq_unbounded_on_quarterPlane_polarSector :
    TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (z ^ 2)) 2 ∧
      (∀ r : ℝ, 0 ≤ r →
        ‖Complex.exp (((r : ℂ) * Complex.exp ((-(Real.pi / 4) : ℂ) * Complex.I)) ^ 2)‖ = 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ‖Complex.exp (((r : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ^ 2)‖ = 1) ∧
      ¬ ∃ C : ℝ, ∀ z ∈ closedPolarSector (-(Real.pi / 4)) (Real.pi / 4),
        ‖Complex.exp (z ^ 2)‖ ≤ C := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r _
    have hpow : ((r : ℂ) * exp ((-(Real.pi / 4 : ℝ) : ℂ) * I)) ^ 2 =
        ((r ^ 2 : ℝ) : ℂ) * exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) := by
      rw [mul_pow, ← exp_natCast_mul, Nat.cast_ofNat, ← ofReal_pow]
      congr 2
      push_cast
      ring
    rw [norm_exp, show ((-(Real.pi / 4) : ℂ) * I) = ((-(Real.pi / 4 : ℝ) : ℂ) * I) by
        push_cast; rfl,
      hpow, re_ofReal_mul_exp, Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.exp_zero]
  · intro r _
    have hpow : ((r : ℂ) * exp (((Real.pi / 4 : ℝ) : ℂ) * I)) ^ 2 =
        ((r ^ 2 : ℝ) : ℂ) * exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
      rw [mul_pow, ← exp_natCast_mul, Nat.cast_ofNat, ← ofReal_pow]
      congr 2
      push_cast
      ring
    rw [norm_exp, hpow, re_ofReal_mul_exp, Real.cos_pi_div_two, mul_zero, Real.exp_zero]
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
    have hn1 : (1 : ℝ) < (n : ℝ) := (le_max_right C 1).trans_lt hn
    have hmemn : (n : ℂ) ∈ closedPolarSector (-(Real.pi / 4)) (Real.pi / 4) := by
      have h := ofReal_mul_exp_mem_closedPolarSector (a := -(Real.pi / 4)) (b := Real.pi / 4)
        (r := (n : ℝ)) (θ := 0) (Nat.cast_nonneg n)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      simpa using h
    have hle := hC (n : ℂ) hmemn
    rw [Complex.norm_exp, ← ofReal_natCast, ← ofReal_pow, ofReal_re] at hle
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hexp : (n : ℝ) ^ 2 < Real.exp ((n : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp ((n : ℝ) ^ 2)]
    linarith [le_max_left C 1]

/-- **Sharpness of `< π / ρ` and interior-ray growth in sector-splitting rigidity**:
`Complex.exp` is entire of order `1`, is bounded by `1` everywhere outside
`openPolarSector (-π/2) (π/2)` (whose opening is `π = π / 1`), yet is not constant. -/
theorem exp_bounded_outside_rightHalfPlane_not_isConst :
    Differentiable ℂ Complex.exp ∧
      TauCeti.OrderLE Complex.exp 1 ∧
      (∀ z ∉ openPolarSector (-(Real.pi / 2)) (Real.pi / 2), ‖Complex.exp z‖ ≤ 1) ∧
      ¬ Complex.exp.IsConst := by
  refine ⟨Complex.differentiable_exp, TauCeti.orderLE_cexp_iff.mpr le_rfl, ?_, fun hc ↦ ?_⟩
  · intro z hz
    change z ∈ (openPolarSector (-(Real.pi / 2)) (Real.pi / 2))ᶜ at hz
    rw [compl_openPolarSector (by linarith [Real.pi_pos])] at hz
    rcases mem_closedPolarSector_iff.mp hz with rfl | ⟨r, θ, hr, hθ, rfl⟩
    · simp
    · rw [norm_exp, re_ofReal_mul_exp, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le
        (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  · have h := congrArg norm (hc 0 1)
    simp only [exp_zero, norm_one, norm_exp, one_re] at h
    linarith [Real.one_lt_exp_iff.mpr one_pos]

/-- **Sharpness of `θ₂ - θ₁ < 2 * π` in sector-splitting rigidity**:
`id : ℂ → ℂ` is entire of order `0`, vanishes (hence is bounded) everywhere outside the overwide
sector `openPolarSector 0 (3 * π)`, yet is not constant. -/
theorem id_bounded_outside_overwide_polarSector_not_isConst :
    Differentiable ℂ (id : ℂ → ℂ) ∧
      TauCeti.OrderLE (id : ℂ → ℂ) 0 ∧
      (∀ z ∉ openPolarSector 0 (3 * Real.pi), ‖(id : ℂ → ℂ) z‖ ≤ 0) ∧
      ¬ (id : ℂ → ℂ).IsConst := by
  have hord : TauCeti.OrderLE (id : ℂ → ℂ) 0 := by
    rw [show (id : ℂ → ℂ) = fun x ↦ Polynomial.eval x Polynomial.X from
      funext fun _ ↦ Polynomial.eval_X.symm]
    exact (Polynomial.X (R := ℂ)).orderLE_eval
  refine ⟨differentiable_id, hord, ?_, fun hc ↦ ?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · exfalso
      apply hz
      obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.arg 0
      let θ : ℝ := z.arg + (k : ℤ) * (2 * π)
      have hθ0 : 0 ≤ θ := by
        have h1 : z.arg + (k : ℤ) • (2 * π) ∈ Set.Ico 0 (0 + 2 * π) := hk.1
        simpa [θ] using h1.1
      have hθ2π : θ < 2 * π := by
        have h1 : z.arg + (k : ℤ) • (2 * π) ∈ Set.Ico 0 (0 + 2 * π) := hk.1
        simpa [θ, zero_add] using h1.2
      by_cases hθπ : θ < π
      · have hθ' : θ + 2 * π ∈ Set.Ioo 0 (3 * π) :=
          ⟨by linarith [hθ0, Real.pi_pos], by linarith [hθπ, Real.pi_pos]⟩
        refine ⟨‖z‖, θ + 2 * π, norm_pos_iff.mpr hz0, hθ', ?_⟩
        have hexp : exp (((θ + 2 * π : ℝ) : ℂ) * I) = exp ((z.arg : ℂ) * I) := by
          rw [exp_add_two_pi_mul_I]
          exact exp_add_int_mul_two_pi_mul_I z.arg k
        rw [hexp, norm_mul_exp_arg_mul_I]
      · have hθ' : θ ∈ Set.Ioo 0 (3 * π) :=
          ⟨by linarith [hθπ, Real.pi_pos], by linarith [hθ2π, Real.pi_pos]⟩
        refine ⟨‖z‖, θ, norm_pos_iff.mpr hz0, hθ', ?_⟩
        rw [exp_add_int_mul_two_pi_mul_I, norm_mul_exp_arg_mul_I]
  · have h := hc 0 1
    norm_num at h

end Witnesses

end Complex
