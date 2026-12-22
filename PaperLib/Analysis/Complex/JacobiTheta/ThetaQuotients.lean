/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.JacobiTheta.ThetaZeros
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Argument.Rectangle.Divisor

/-!
# Theta Quotients and Elliptic Function Factorization

This module establishes the factorization and uniqueness theory for meromorphic doubly periodic
(elliptic) functions with respect to the lattice `ℤ + τ ℤ` (`τ` in the upper half-plane) in terms
of finite quotients of translated Jacobi theta functions `PaperLib.Complex.thetaQuotient`:

1. **Theta quotients**: `PaperLib.Complex.thetaQuotient N x y τ z` defines the ratio
   `(∏ i : Fin N, translatedJacobiTheta (x i) z τ)` divided by
   `∏ j : Fin N, translatedJacobiTheta (y j) z τ`,
   which is meromorphic on `ℂ` with an explicit pointwise order formula, satisfies `1`-periodicity,
   and transforms under `z ↦ z + τ` by `exp (2πi (∑ x - ∑ y))`.
2. **Liouville theorem for doubly periodic entire functions**: every entire `(1, τ)`-periodic
   function is constant (`PaperLib.Complex.eq_const_of_differentiable_doublyPeriodic`).
3. **Uniqueness up to a constant**: if `g` is meromorphic and `(1, τ)`-periodic codiscretely (or
   pointwise) and has order at least that of a doubly periodic `thetaQuotient N x y τ` everywhere,
   then `g` agrees with a constant multiple of `thetaQuotient N x y τ`
   (`PaperLib.Complex.thetaQuotient_unique_up_to_const`).
4. **Existence of theta-quotient representation**: every meromorphic `(1, τ)`-periodic function on
   `ℂ` is represented, away from its discrete pole set and at all points of analyticity, as
   `c₀ * thetaQuotient N x y τ` with `∑ x - ∑ y ∈ ℤ` and disjoint numerator/denominator lattices
   (`PaperLib.Complex.exists_thetaQuotient_of_meromorphic_doublyPeriodic`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.thetaQuotient`: quotient of equal-length products of translated Jacobi theta
  functions.

## Main results

* `PaperLib.Complex.meromorphicOn_thetaQuotient`,
  `PaperLib.Complex.meromorphicOrderAt_thetaQuotient`,
  `PaperLib.Complex.meromorphicOrderAt_thetaQuotient_ne_top`: meromorphicity and exact order of a
  theta quotient.
* `PaperLib.Complex.thetaQuotient_add_one`, `PaperLib.Complex.thetaQuotient_add_tau`,
  `PaperLib.Complex.thetaQuotient_doublyPeriodic_iff`: period transformation laws.
* `PaperLib.Complex.eq_const_of_differentiable_doublyPeriodic`: Liouville theorem for entire
  elliptic functions.
* `PaperLib.Complex.thetaQuotient_unique_up_to_const`,
  `PaperLib.Complex.thetaQuotient_unique_up_to_const_of_periodic`: uniqueness of elliptic functions
  with prescribed poles and zeros.
* `PaperLib.Complex.exists_thetaQuotient_of_meromorphic_doublyPeriodic`,
  `PaperLib.Complex.exists_thetaQuotient_of_meromorphic_periodic`: representation of arbitrary
  meromorphic elliptic functions as theta quotients.

## References

* [E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*][WW21] (2021), Cambridge
  University Press, Ch. XX--XXI, §§20.53, 21.43, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9,
  Zbl 1468.30001.
* Bruno Mera, Tomoki Ozawa, *Engineering geometrically flat Chern bands with Fubini-Study Kähler
  structure*, arXiv:2107.09039 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Complex

noncomputable section

open scoped Topology UpperHalfPlane

/-! ### 1. Definition, Order Formula, and Periodicity of `thetaQuotient` -/

/-- Ratio of `N`-fold products of translated Jacobi theta functions with numerator parameters `x`
and denominator parameters `y`. -/
def thetaQuotient (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) : ℂ :=
  (∏ i : Fin N, translatedJacobiTheta (x i) z τ) /
    (∏ j : Fin N, translatedJacobiTheta (y j) z τ)

/-- Pointwise evaluation formula for `thetaQuotient`. -/
theorem thetaQuotient_apply (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    thetaQuotient N x y τ z =
      (∏ i : Fin N, translatedJacobiTheta (x i) z τ) /
        (∏ j : Fin N, translatedJacobiTheta (y j) z τ) := by
  unfold thetaQuotient; rfl

private lemma analyticAt_translatedJacobiTheta (x z : ℂ) (τ : UpperHalfPlane) :
    AnalyticAt ℂ (fun w ↦ translatedJacobiTheta x w τ) z :=
  (_root_.Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    (differentiable_translatedJacobiTheta x τ).differentiableOn z (Set.mem_univ z)

private lemma meromorphicAt_translatedJacobiTheta (x z : ℂ) (τ : UpperHalfPlane) :
    MeromorphicAt (fun w ↦ translatedJacobiTheta x w τ) z :=
  (analyticAt_translatedJacobiTheta x z τ).meromorphicAt

private lemma translatedJacobiTheta_eq_zero_iff (x z : ℂ) (τ : UpperHalfPlane) :
    translatedJacobiTheta x z τ = 0 ↔
      ∃ m n : ℤ, z = x + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by
  rw [translatedJacobiTheta_apply, jacobiTheta₂_eq_zero_iff]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m + 1, n + 1, ?_⟩
    have hz : z = (z - (1 + (τ : ℂ)) / 2 - x) + (1 + (τ : ℂ)) / 2 + x := by ring
    rw [hz, h]; push_cast; ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨m - 1, n - 1, ?_⟩
    push_cast; ring

/-- Every `thetaQuotient N x y τ` is meromorphic on `ℂ`. -/
theorem meromorphicOn_thetaQuotient (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) :
    MeromorphicOn (thetaQuotient N x y τ) Set.univ := by
  have hnum : MeromorphicOn (fun w ↦ ∏ i : Fin N, translatedJacobiTheta (x i) w τ) Set.univ :=
    MeromorphicOn.fun_prod fun i _ z _ ↦ meromorphicAt_translatedJacobiTheta (x i) z τ
  have hden : MeromorphicOn (fun w ↦ ∏ j : Fin N, translatedJacobiTheta (y j) w τ) Set.univ :=
    MeromorphicOn.fun_prod fun j _ z _ ↦ meromorphicAt_translatedJacobiTheta (y j) z τ
  simpa only [show thetaQuotient N x y τ =
      (fun w ↦ ∏ i : Fin N, translatedJacobiTheta (x i) w τ) /
        (fun w ↦ ∏ j : Fin N, translatedJacobiTheta (y j) w τ) by
      ext w; exact thetaQuotient_apply N x y τ w] using hnum.div hden

/-- Exact pointwise meromorphic order of `thetaQuotient N x y τ` at `z`, given by the number of
numerator parameters `x i` minus the number of denominator parameters `y j` congruent to `z` modulo
the lattice `ℤ + τ ℤ`. -/
theorem meromorphicOrderAt_thetaQuotient (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane)
    (z : ℂ) :
    meromorphicOrderAt (thetaQuotient N x y τ) z =
      (((∑ i : Fin N,
          @ite ℤ (∃ m n : ℤ, z = x i + (m : ℂ) + (n : ℂ) * (τ : ℂ))
            (Classical.propDecidable _) 1 0) -
        (∑ j : Fin N,
          @ite ℤ (∃ m n : ℤ, z = y j + (m : ℂ) + (n : ℂ) * (τ : ℂ))
            (Classical.propDecidable _) 1 0) : ℤ) :
        WithTop ℤ) := by
  classical
  have hfun : thetaQuotient N x y τ =
      (fun w ↦ ∏ i : Fin N, translatedJacobiTheta (x i) w τ) /
        (fun w ↦ ∏ j : Fin N, translatedJacobiTheta (y j) w τ) := by
    ext w; exact thetaQuotient_apply N x y τ w
  rw [hfun,
    meromorphicOrderAt_div
      (MeromorphicAt.fun_prod fun i _ ↦ meromorphicAt_translatedJacobiTheta (x i) z τ)
      (MeromorphicAt.fun_prod fun j _ ↦ meromorphicAt_translatedJacobiTheta (y j) z τ),
    meromorphicOrderAt_fun_prod (fun i _ ↦ meromorphicAt_translatedJacobiTheta (x i) z τ),
    meromorphicOrderAt_fun_prod (fun j _ ↦ meromorphicAt_translatedJacobiTheta (y j) z τ)]
  simp_rw [meromorphicOrderAt_translatedJacobiTheta]
  have hcast : ∀ a : ℂ,
      @ite (WithTop ℤ) (∃ m n : ℤ, z = a + (m : ℂ) + (n : ℂ) * (τ : ℂ))
          (Classical.propDecidable _) (1 : WithTop ℤ) (0 : WithTop ℤ) =
        ((@ite ℤ (∃ m n : ℤ, z = a + (m : ℂ) + (n : ℂ) * (τ : ℂ))
          (Classical.propDecidable _) (1 : ℤ) (0 : ℤ) : ℤ) : WithTop ℤ) := fun a ↦ by
    split_ifs <;> rfl
  simp_rw [hcast]
  push_cast
  rfl

/-- Every `thetaQuotient N x y τ` has finite meromorphic order at every point `z : ℂ`. -/
theorem meromorphicOrderAt_thetaQuotient_ne_top (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane)
    (z : ℂ) :
    meromorphicOrderAt (thetaQuotient N x y τ) z ≠ ⊤ := by
  rw [meromorphicOrderAt_thetaQuotient]
  exact WithTop.coe_ne_top

/-- Unit real periodicity of `thetaQuotient N x y τ` under `z ↦ z + 1`. -/
theorem thetaQuotient_add_one (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    thetaQuotient N x y τ (z + 1) = thetaQuotient N x y τ z := by
  simp only [thetaQuotient_apply, translatedJacobiTheta_add_one]

private lemma prod_translatedJacobiTheta_add_tau (N : ℕ) (a : Fin N → ℂ)
    (τ : UpperHalfPlane) (z : ℂ) :
    (∏ i : Fin N, translatedJacobiTheta (a i) (z + (τ : ℂ)) τ) =
      _root_.Complex.exp
          ((N : ℂ) * (-Real.pi * _root_.Complex.I * (τ : ℂ) -
            2 * Real.pi * _root_.Complex.I * (z - (1 + (τ : ℂ)) / 2))) *
        _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * ∑ i : Fin N, a i) *
        ∏ i : Fin N, translatedJacobiTheta (a i) z τ := by
  simp_rw [translatedJacobiTheta_add_tau, Finset.prod_mul_distrib, ← _root_.Complex.exp_sum]
  have hsum :
      ∑ i : Fin N, (-Real.pi * _root_.Complex.I * (τ : ℂ) -
          2 * Real.pi * _root_.Complex.I * (z - (1 + (τ : ℂ)) / 2 - a i)) =
        (N : ℂ) * (-Real.pi * _root_.Complex.I * (τ : ℂ) -
            2 * Real.pi * _root_.Complex.I * (z - (1 + (τ : ℂ)) / 2)) +
          2 * Real.pi * _root_.Complex.I * ∑ i : Fin N, a i := by
    have hterm : ∀ i : Fin N,
        -Real.pi * _root_.Complex.I * (τ : ℂ) -
            2 * Real.pi * _root_.Complex.I * (z - (1 + (τ : ℂ)) / 2 - a i) =
          (-Real.pi * _root_.Complex.I * (τ : ℂ) -
            2 * Real.pi * _root_.Complex.I * (z - (1 + (τ : ℂ)) / 2)) +
            2 * Real.pi * _root_.Complex.I * a i := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, _root_.Complex.exp_add]

/-- Quasi-periodicity of `thetaQuotient N x y τ` under `z ↦ z + τ`. -/
theorem thetaQuotient_add_tau (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    thetaQuotient N x y τ (z + (τ : ℂ)) =
      _root_.Complex.exp
          (2 * Real.pi * _root_.Complex.I * (∑ i : Fin N, x i - ∑ j : Fin N, y j)) *
        thetaQuotient N x y τ z := by
  rw [thetaQuotient_apply, thetaQuotient_apply,
    prod_translatedJacobiTheta_add_tau N x τ z,
    prod_translatedJacobiTheta_add_tau N y τ z]
  let c : ℂ := _root_.Complex.exp
    ((N : ℂ) * (-Real.pi * _root_.Complex.I * (τ : ℂ) -
      2 * Real.pi * _root_.Complex.I * (z - (1 + (τ : ℂ)) / 2)))
  have hc : c ≠ 0 := _root_.Complex.exp_ne_zero _
  change (c * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * ∑ i : Fin N, x i) *
      ∏ i : Fin N, translatedJacobiTheta (x i) z τ) /
    (c * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * ∑ j : Fin N, y j) *
      ∏ j : Fin N, translatedJacobiTheta (y j) z τ) = _
  rw [mul_assoc c, mul_assoc c, mul_div_mul_left _ _ hc, ← div_mul_div_comm,
    ← _root_.Complex.exp_sub]
  congr 2; ring

/-- At any nonvanishing point `z`, `thetaQuotient N x y τ` is `τ`-periodic if and only if
`∑ x - ∑ y ∈ ℤ`. -/
theorem thetaQuotient_doublyPeriodic_iff (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane)
    {z : ℂ} (hz : thetaQuotient N x y τ z ≠ 0) :
    thetaQuotient N x y τ (z + (τ : ℂ)) = thetaQuotient N x y τ z ↔
      ∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ) := by
  rw [thetaQuotient_add_tau, mul_eq_right₀ hz, _root_.Complex.exp_eq_one_iff]
  have h2piI : (2 * Real.pi * _root_.Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, _root_.Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ h2piI ?_⟩
    simpa [mul_comm] using hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]; ring

/-! ### 2. Liouville Theorem and Uniqueness for Meromorphic Elliptic Functions -/

private lemma eq_of_add_int {f : ℂ → ℂ} (h1 : ∀ z : ℂ, f (z + 1) = f z) (z : ℂ) (m : ℤ) :
    f (z + (m : ℂ)) = f z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h1, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have hsub : ∀ u : ℂ, f (u - 1) = f u := fun u ↦ by
      have h := h1 (u - 1)
      rw [sub_add_cancel] at h
      exact h.symm
    rw [← add_sub_assoc, hsub, ih]

private lemma eq_of_add_int_add_int_mul_tau {f : ℂ → ℂ} (τ : UpperHalfPlane)
    (h1 : ∀ z : ℂ, f (z + 1) = f z) (h2 : ∀ z : ℂ, f (z + (τ : ℂ)) = f z)
    (z : ℂ) (m n : ℤ) :
    f (z + (m : ℂ) + (n : ℂ) * (τ : ℂ)) = f z := by
  induction n using Int.induction_on with
  | zero => simp [eq_of_add_int h1]
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + (m : ℂ) + ((k : ℂ) + 1) * (τ : ℂ) =
      (z + (m : ℂ) + (k : ℂ) * (τ : ℂ)) + (τ : ℂ) by ring, h2, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have hsub : ∀ u : ℂ, f (u - (τ : ℂ)) = f u := fun u ↦ by
      have h := h2 (u - (τ : ℂ))
      rw [sub_add_cancel] at h
      exact h.symm
    rw [show z + (m : ℂ) + (-(k : ℂ) - 1) * (τ : ℂ) =
      (z + (m : ℂ) + -(k : ℂ) * (τ : ℂ)) - (τ : ℂ) by ring, hsub, ih]

private lemma exists_fundamental_rep (τ : UpperHalfPlane) (a₀ b₀ : ℝ) (w : ℂ) :
    ∃ (m n : ℤ) (r : ℂ),
      w = r + (m : ℂ) + (n : ℂ) * (τ : ℂ) ∧
        a₀ ≤ r.re ∧ r.re < a₀ + 1 ∧ b₀ ≤ r.im ∧ r.im < b₀ + τ.im := by
  have him : 0 < τ.im := τ.im_pos
  let t : ℝ := (w.im - b₀) / τ.im
  let n : ℤ := ⌊t⌋
  let w₁ : ℂ := w - (n : ℂ) * (τ : ℂ)
  have hw₁_im : w₁.im = w.im - (n : ℝ) * τ.im := by
    simp [w₁, UpperHalfPlane.coe_im]
  have hb_lo : b₀ ≤ w₁.im := by
    have hle : (n : ℝ) ≤ t := Int.floor_le t
    have hmul : (n : ℝ) * τ.im ≤ t * τ.im := mul_le_mul_of_nonneg_right hle him.le
    have ht : t * τ.im = w.im - b₀ := div_mul_cancel₀ (w.im - b₀) him.ne'
    linarith
  have hb_hi : w₁.im < b₀ + τ.im := by
    have hlt : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
    have hmul : t * τ.im < ((n : ℝ) + 1) * τ.im := mul_lt_mul_of_pos_right hlt him
    have ht : t * τ.im = w.im - b₀ := div_mul_cancel₀ (w.im - b₀) him.ne'
    linarith
  let m : ℤ := ⌊w₁.re - a₀⌋
  let r : ℂ := w₁ - (m : ℂ)
  have hr_re : r.re = w₁.re - (m : ℝ) := by simp [r]
  have hr_im : r.im = w₁.im := by simp [r]
  have ha_lo : a₀ ≤ r.re := by linarith [Int.floor_le (w₁.re - a₀)]
  have ha_hi : r.re < a₀ + 1 := by linarith [Int.lt_floor_add_one (w₁.re - a₀)]
  refine ⟨m, n, r, ?_, ha_lo, ha_hi, hr_im.symm ▸ hb_lo, hr_im.symm ▸ hb_hi⟩
  dsimp only [r, w₁]; ring

private lemma eq_of_sub_eq_lattice_of_mem_Ico (τ : UpperHalfPlane) (a₀ b₀ : ℝ) {r₁ r₂ : ℂ}
    (hr₁ : a₀ ≤ r₁.re ∧ r₁.re < a₀ + 1 ∧ b₀ ≤ r₁.im ∧ r₁.im < b₀ + τ.im)
    (hr₂ : a₀ ≤ r₂.re ∧ r₂.re < a₀ + 1 ∧ b₀ ≤ r₂.im ∧ r₂.im < b₀ + τ.im)
    {m n : ℤ} (h : r₁ - r₂ = (m : ℂ) + (n : ℂ) * (τ : ℂ)) :
    r₁ = r₂ := by
  have him : r₁.im - r₂.im = (n : ℝ) * τ.im := by
    simpa [UpperHalfPlane.coe_im] using congrArg _root_.Complex.im h
  have hn_zero : n = 0 := by
    have hlt1 : -τ.im < (n : ℝ) * τ.im := by linarith [hr₁.2.2.1, hr₂.2.2.2]
    have hlt2 : (n : ℝ) * τ.im < τ.im := by linarith [hr₁.2.2.2, hr₂.2.2.1]
    have h1 : (-1 : ℝ) < (n : ℝ) := by nlinarith [τ.im_pos]
    have h2 : (n : ℝ) < 1 := by nlinarith [τ.im_pos]
    have hn1 : (-1 : ℤ) < n := by exact_mod_cast h1
    have hn2 : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hre : r₁.re - r₂.re = (m : ℝ) := by
    have h' := congrArg _root_.Complex.re h
    simp only [hn_zero, Int.cast_zero, zero_mul, add_zero, _root_.Complex.sub_re,
      _root_.Complex.intCast_re] at h'
    exact h'
  have hm_zero : m = 0 := by
    have h1 : (-1 : ℝ) < (m : ℝ) := by linarith [hr₁.1, hr₂.2.1]
    have h2 : (m : ℝ) < 1 := by linarith [hr₁.2.1, hr₂.1]
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast h1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hn_zero, hm_zero, Int.cast_zero, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

/-- Liouville's theorem for doubly periodic entire functions: every complex-differentiable
function `c : ℂ → ℂ` periodic with respect to `1` and `τ` is constant. -/
theorem eq_const_of_differentiable_doublyPeriodic {c : ℂ → ℂ} (τ : UpperHalfPlane)
    (hc : Differentiable ℂ c) (h1 : ∀ z : ℂ, c (z + 1) = c z)
    (h2 : ∀ z : ℂ, c (z + (τ : ℂ)) = c z) (z w : ℂ) :
    c z = c w := by
  let K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) τ.im
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hbdd : Bornology.IsBounded (Set.range c) := by
    refine (hK.image hc.continuous).isBounded.subset ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨m, n, r, hu, hr1, hr2, hr3, hr4⟩ := exists_fundamental_rep τ 0 0 u
    refine ⟨r, ⟨⟨hr1, by linarith⟩, ⟨hr3, by linarith⟩⟩, ?_⟩
    rw [hu, eq_of_add_int_add_int_mul_tau τ h1 h2 r m n]
  exact hc.apply_eq_apply_of_bounded hbdd z w

private lemma eventuallyEq_nhdsNE_of_codiscreteWithin_univ {f g : ℂ → ℂ}
    (h : f =ᶠ[Filter.codiscreteWithin Set.univ] g) (z : ℂ) :
    f =ᶠ[𝓝[≠] z] g :=
  (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp h z (Set.mem_univ z)).mono
    fun _ hy ↦ hy (Set.mem_univ _)

private lemma eventuallyEq_nhdsNE_comp_add_const {f g : ℂ → ℂ} {z c : ℂ}
    (h : f =ᶠ[𝓝[≠] (z + c)] g) :
    (fun w ↦ f (w + c)) =ᶠ[𝓝[≠] z] fun w ↦ g (w + c) := by
  have ht : Filter.Tendsto (fun w : ℂ ↦ w + c) (𝓝[≠] z) (𝓝[≠] (z + c)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuousAt_id.add continuousAt_const).continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hw
  exact h.comp_tendsto ht

private lemma thetaQuotient_add_tau_of_sum_int (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane)
    (hcond : ∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ)) (z : ℂ) :
    thetaQuotient N x y τ (z + (τ : ℂ)) = thetaQuotient N x y τ z := by
  obtain ⟨k, hk⟩ := hcond
  rw [thetaQuotient_add_tau, hk,
    show 2 * Real.pi * _root_.Complex.I * (k : ℂ) =
      (k : ℂ) * (2 * Real.pi * _root_.Complex.I) by ring,
    _root_.Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Uniqueness up to a scalar constant: if `g` is meromorphic on `ℂ`, codiscretely `(1, τ)`-periodic
and satisfies `meromorphicOrderAt (thetaQuotient N x y τ) z ≤ meromorphicOrderAt g z` everywhere
for a doubly periodic `thetaQuotient N x y τ`, then `g` equals `c₀ * thetaQuotient N x y τ` locally
off the discrete singular locus and at every point of mutual analyticity. -/
theorem thetaQuotient_unique_up_to_const {g : ℂ → ℂ} (N : ℕ) (x y : Fin N → ℂ)
    (τ : UpperHalfPlane) (hg_mero : MeromorphicOn g Set.univ)
    (hg1 : (fun z ↦ g (z + 1)) =ᶠ[Filter.codiscreteWithin Set.univ] g)
    (hg2 : (fun z ↦ g (z + (τ : ℂ))) =ᶠ[Filter.codiscreteWithin Set.univ] g)
    (hcond : ∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ))
    (hord : ∀ z : ℂ, meromorphicOrderAt (thetaQuotient N x y τ) z ≤ meromorphicOrderAt g z) :
    ∃ c₀ : ℂ,
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaQuotient N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → AnalyticAt ℂ (thetaQuotient N x y τ) z →
        g z = c₀ * thetaQuotient N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → (∏ j : Fin N, translatedJacobiTheta (y j) z τ) ≠ 0 →
        g z = c₀ * thetaQuotient N x y τ z) := by
  let Q : ℂ → ℂ := thetaQuotient N x y τ
  have hQ_mero : MeromorphicOn Q Set.univ := meromorphicOn_thetaQuotient N x y τ
  let q : ℂ → ℂ := g / Q
  have hq_mero : MeromorphicOn q Set.univ := hg_mero.div hQ_mero
  let c : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hc_nf : MeromorphicNFOn c Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hc_an : ∀ z : ℂ, AnalyticAt ℂ c z := by
    intro z
    refine (hc_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hq_mero (Set.mem_univ z)]
    rw [meromorphicOrderAt_div (hg_mero z (Set.mem_univ z)) (hQ_mero z (Set.mem_univ z))]
    have hQ_fin := meromorphicOrderAt_thetaQuotient_ne_top N x y τ z
    have hle := hord z
    rcases eq_or_ne (meromorphicOrderAt g z) ⊤ with hgtop | hgfin
    · lift meromorphicOrderAt Q z to ℤ using hQ_fin with m hm
      rw [hgtop]
      simp
    · lift meromorphicOrderAt Q z to ℤ using hQ_fin with m hm
      lift meromorphicOrderAt g z to ℤ using hgfin with n hn
      rw [← hm] at hle
      have hmn : m ≤ n := WithTop.coe_le_coe.mp hle
      rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
      exact WithTop.coe_nonneg.mpr (sub_nonneg.mpr hmn)
  have hc_diff : Differentiable ℂ c := fun z ↦ (hc_an z).differentiableAt
  have hc_per : ∀ a : ℂ, (fun z ↦ g (z + a)) =ᶠ[Filter.codiscreteWithin Set.univ] g →
      (∀ z : ℂ, Q (z + a) = Q z) → ∀ z : ℂ, c (z + a) = c z := by
    intro a hga hQa z
    have h1 : (fun w ↦ c (w + a)) =ᶠ[𝓝[≠] z] fun w ↦ q (w + a) :=
      eventuallyEq_nhdsNE_comp_add_const (hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE
        (Set.mem_univ (z + a)))
    have h2 : (fun w ↦ q (w + a)) =ᶠ[𝓝[≠] z] q := by
      filter_upwards [eventuallyEq_nhdsNE_of_codiscreteWithin_univ hga z] with w hw
      change g (w + a) / Q (w + a) = g w / Q w
      rw [hw, hQa w]
    have h3 : q =ᶠ[𝓝[≠] z] c := (hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm
    have hne : (fun w ↦ c (w + a)) =ᶠ[𝓝[≠] z] c := h1.trans (h2.trans h3)
    have hcont1 : ContinuousAt (fun w ↦ c (w + a)) z :=
      ContinuousAt.comp (f := fun w : ℂ ↦ w + a) (hc_an (z + a)).continuousAt
        (continuousAt_id.add_const a)
    exact ((hcont1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hc_an z).continuousAt).mp hne).eq_of_nhds
  have hc1 : ∀ z : ℂ, c (z + 1) = c z :=
    hc_per 1 hg1 (thetaQuotient_add_one N x y τ)
  have hc2 : ∀ z : ℂ, c (z + (τ : ℂ)) = c z :=
    hc_per (τ : ℂ) hg2 (thetaQuotient_add_tau_of_sum_int N x y τ hcond)
  have hfg_eq : ∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c 0 * Q z := by
    intro z₀
    have hcq : c =ᶠ[𝓝[≠] z₀] q := hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z₀)
    have hQne : ∀ᶠ z in 𝓝[≠] z₀, Q z ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hQ_mero z₀ (Set.mem_univ z₀))).mp
        (meromorphicOrderAt_thetaQuotient_ne_top N x y τ z₀)
    filter_upwards [hcq, hQne] with z hcz hQz
    have hconst : c z = c 0 := eq_const_of_differentiable_doublyPeriodic τ hc_diff hc1 hc2 z 0
    have hdiv : g z / Q z = c 0 := hcz.symm.trans hconst
    exact (div_eq_iff hQz).mp hdiv
  refine ⟨c 0, hfg_eq, ?_, ?_⟩
  · intro z hgz hQz
    have hcont : ContinuousAt (fun w ↦ c 0 * Q w) z :=
      continuousAt_const.mul hQz.continuousAt
    exact ((hgz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp
      (hfg_eq z)).eq_of_nhds
  · intro z hgz hden
    have hnum_an : AnalyticAt ℂ (fun w ↦ ∏ i : Fin N, translatedJacobiTheta (x i) w τ) z :=
      Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ analyticAt_translatedJacobiTheta (x i) z τ
    have hden_an : AnalyticAt ℂ (fun w ↦ ∏ j : Fin N, translatedJacobiTheta (y j) w τ) z :=
      Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ analyticAt_translatedJacobiTheta (y j) z τ
    have hQ_an : AnalyticAt ℂ Q z := by
      refine (hnum_an.div hden_an hden).congr (Filter.Eventually.of_forall fun w ↦ ?_)
      exact (thetaQuotient_apply N x y τ w).symm
    have hcont : ContinuousAt (fun w ↦ c 0 * Q w) z :=
      continuousAt_const.mul hQ_an.continuousAt
    exact ((hgz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp
      (hfg_eq z)).eq_of_nhds

/-- Pointwise-periodicity variant of `thetaQuotient_unique_up_to_const`. -/
theorem thetaQuotient_unique_up_to_const_of_periodic {g : ℂ → ℂ} (N : ℕ) (x y : Fin N → ℂ)
    (τ : UpperHalfPlane) (hg_mero : MeromorphicOn g Set.univ)
    (h1 : ∀ z : ℂ, g (z + 1) = g z) (h2 : ∀ z : ℂ, g (z + (τ : ℂ)) = g z)
    (hcond : ∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ))
    (hord : ∀ z : ℂ, meromorphicOrderAt (thetaQuotient N x y τ) z ≤ meromorphicOrderAt g z) :
    ∃ c₀ : ℂ,
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaQuotient N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → AnalyticAt ℂ (thetaQuotient N x y τ) z →
        g z = c₀ * thetaQuotient N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → (∏ j : Fin N, translatedJacobiTheta (y j) z τ) ≠ 0 →
        g z = c₀ * thetaQuotient N x y τ z) :=
  thetaQuotient_unique_up_to_const N x y τ hg_mero
    (Filter.Eventually.of_forall h1) (Filter.Eventually.of_forall h2) hcond hord

/-! ### 3. Existence of Theta-Quotient Representation for Elliptic Functions -/

private lemma meromorphicNFOn_strict_periodic {g : ℂ → ℂ} (τ : UpperHalfPlane)
    (hg_mero : MeromorphicOn g Set.univ)
    (hg1 : (fun z ↦ g (z + 1)) =ᶠ[Filter.codiscreteWithin Set.univ] g)
    (hg2 : (fun z ↦ g (z + (τ : ℂ))) =ᶠ[Filter.codiscreteWithin Set.univ] g) :
    (∀ z : ℂ, toMeromorphicNFOn g Set.univ (z + 1) = toMeromorphicNFOn g Set.univ z) ∧
      (∀ z : ℂ, toMeromorphicNFOn g Set.univ (z + (τ : ℂ)) = toMeromorphicNFOn g Set.univ z) := by
  let F := toMeromorphicNFOn g Set.univ
  have hF_nf : MeromorphicNFOn F Set.univ := meromorphicNFOn_toMeromorphicNFOn g Set.univ
  have hper : ∀ a : ℂ, (fun z ↦ g (z + a)) =ᶠ[Filter.codiscreteWithin Set.univ] g →
      ∀ z : ℂ, F (z + a) = F z := by
    intro a hga z
    have hnf_shift : MeromorphicNFAt (F ∘ (· + a)) z :=
      meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.mpr (hF_nf (Set.mem_univ (z + a)))
    have hne : (F ∘ (· + a)) =ᶠ[𝓝[≠] z] F := by
      have h1 : (fun w ↦ F (w + a)) =ᶠ[𝓝[≠] z] fun w ↦ g (w + a) :=
        eventuallyEq_nhdsNE_comp_add_const
          (hg_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (z + a)))
      have h2 := eventuallyEq_nhdsNE_of_codiscreteWithin_univ hga z
      have h3 := (hg_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm
      exact h1.trans (h2.trans h3)
    exact ((hnf_shift.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hF_nf (Set.mem_univ z))).mp hne).eq_of_nhds
  exact ⟨hper 1 hg1, hper (τ : ℂ) hg2⟩

private lemma exists_rect_avoiding_divisor {F : ℂ → ℂ} (τ : UpperHalfPlane)
    (hF_mero : MeromorphicOn F Set.univ) (hF_fin : ∀ u : ℂ, meromorphicOrderAt F u ≠ ⊤)
    (hF1 : ∀ z : ℂ, F (z + 1) = F z) (hF2 : ∀ z : ℂ, F (z + (τ : ℂ)) = F z) :
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧ 0 < b₀ ∧ b₀ < τ.im ∧
      ∀ x ∈ frontier (_root_.Complex.Rectangle
        ((a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
        (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)),
        meromorphicOrderAt F x = 0 := by
  let K_box : Set ℂ :=
    Set.Icc (-1 - |τ.re|) (3 + |τ.re|) ×ℂ Set.Icc (-1) (2 * τ.im + 1)
  have hK_fin : (K_box ∩ Function.support (MeromorphicOn.divisor F Set.univ)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact
      (isCompact_Icc.reProdIm isCompact_Icc) (Set.subset_univ _) Set.Subset.rfl
  obtain ⟨a₀, ha₀_mem, ha₀_av⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff (hK_fin.image _root_.Complex.re)).nonempty
  obtain ⟨b₀, hb₀_mem, hb₀_av⟩ :=
    ((Set.Ioo_infinite τ.im_pos).sdiff (hK_fin.image _root_.Complex.im)).nonempty
  rw [Set.mem_Ioo] at ha₀_mem hb₀_mem
  let z₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I
  let w_rect : ℂ := ((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I
  have hz_re : z₀.re = a₀ := by dsimp only [z₀]; simp
  have hz_im : z₀.im = b₀ := by dsimp only [z₀]; simp
  have hw_re : w_rect.re = a₀ + 1 := by dsimp only [w_rect]; simp
  have hw_im : w_rect.im = b₀ + τ.im := by dsimp only [w_rect]; simp
  have hord_add_one : ∀ u : ℂ, meromorphicOrderAt F (u + 1) = meromorphicOrderAt F u := by
    intro u
    rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := F) (c := 1),
      show F ∘ (· + 1) = F from funext hF1]
  have hord_add_tau : ∀ u : ℂ, meromorphicOrderAt F (u + (τ : ℂ)) = meromorphicOrderAt F u := by
    intro u
    rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := F) (c := (τ : ℂ)),
      show F ∘ (· + (τ : ℂ)) = F from funext hF2]
  have hmem_supp : ∀ u : ℂ, meromorphicOrderAt F u ≠ 0 →
      u ∈ Function.support (MeromorphicOn.divisor F Set.univ) := by
    intro u hu
    rw [Function.mem_support, hF_mero.divisor_apply (Set.mem_univ u), ne_eq,
      WithTop.untop₀_eq_zero]
    exact not_or.mpr ⟨hu, hF_fin u⟩
  refine ⟨a₀, b₀, ha₀_mem.1, ha₀_mem.2, hb₀_mem.1, hb₀_mem.2, fun x hx ↦ ?_⟩
  by_contra hx0
  have hx_rect : (a₀ ≤ x.re ∧ x.re ≤ a₀ + 1) ∧ (b₀ ≤ x.im ∧ x.im ≤ b₀ + τ.im) := by
    simpa [_root_.Complex.Rectangle, _root_.Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im,
      Set.uIcc_of_le (by linarith : a₀ ≤ a₀ + 1),
      Set.uIcc_of_le (by linarith [τ.im_pos] : b₀ ≤ b₀ + τ.im)] using
      (_root_.Complex.isClosed_rectangle z₀ w_rect).frontier_subset hx
  have hxK : x ∈ K_box := by
    rw [_root_.Complex.mem_reProdIm]
    exact ⟨⟨by linarith [hx_rect.1.1, ha₀_mem.1, abs_nonneg τ.re],
        by linarith [hx_rect.1.2, ha₀_mem.2, abs_nonneg τ.re]⟩,
      ⟨by linarith [hx_rect.2.1, hb₀_mem.1],
        by linarith [hx_rect.2.2, hb₀_mem.2]⟩⟩
  rw [_root_.Complex.frontier_rectangle] at hx
  rcases hx with hx | hx
  · rw [_root_.Complex.mem_reProdIm, hz_im, hw_im] at hx
    rcases hx.2 with h | h
    · exact hb₀_av ⟨x, ⟨hxK, hmem_supp x hx0⟩, h⟩
    · have him_top : x.im = b₀ + τ.im := Set.mem_singleton_iff.mp h
      let x' : ℂ := x - (τ : ℂ)
      have hx'0 : meromorphicOrderAt F x' ≠ 0 := by
        dsimp only [x']
        rwa [← hord_add_tau (x - (τ : ℂ)), sub_add_cancel]
      have hx'K : x' ∈ K_box := by
        rw [_root_.Complex.mem_reProdIm]
        have hre_eq : x'.re = x.re - τ.re := by simp [x', UpperHalfPlane.coe_re]
        have him_eq : x'.im = b₀ := by simp [x', him_top, UpperHalfPlane.coe_im]
        exact ⟨⟨by linarith [hx_rect.1.1, ha₀_mem.1, le_abs_self τ.re],
            by linarith [hx_rect.1.2, ha₀_mem.2, neg_abs_le τ.re]⟩,
          ⟨by linarith [hb₀_mem.1], by linarith [hb₀_mem.2]⟩⟩
      exact hb₀_av ⟨x', ⟨hx'K, hmem_supp x' hx'0⟩, by simp [x', him_top, UpperHalfPlane.coe_im]⟩
  · rw [_root_.Complex.mem_reProdIm, hz_re, hw_re] at hx
    rcases hx.1 with h | h
    · exact ha₀_av ⟨x, ⟨hxK, hmem_supp x hx0⟩, h⟩
    · have hre_right : x.re = a₀ + 1 := Set.mem_singleton_iff.mp h
      let x' : ℂ := x - 1
      have hx'0 : meromorphicOrderAt F x' ≠ 0 := by
        dsimp only [x']
        rwa [← hord_add_one (x - 1), sub_add_cancel]
      have hx'K : x' ∈ K_box := by
        rw [_root_.Complex.mem_reProdIm]
        have hre_eq : x'.re = a₀ := by simp [x', hre_right]
        have him_eq : x'.im = x.im := by simp [x']
        exact ⟨⟨by linarith [ha₀_mem.1, abs_nonneg τ.re],
            by linarith [ha₀_mem.2, abs_nonneg τ.re]⟩,
          ⟨by linarith [hx_rect.2.1, hb₀_mem.1],
            by linarith [hx_rect.2.2, hb₀_mem.2]⟩⟩
      exact ha₀_av ⟨x', ⟨hx'K, hmem_supp x' hx'0⟩, by simp [x', hre_right]⟩

private lemma logDeriv_eq_of_periodic {F : ℂ → ℂ} {c : ℂ} (hper : ∀ z : ℂ, F (z + c) = F z)
    (z : ℂ) :
    logDeriv F (z + c) = logDeriv F z := by
  rw [logDeriv_apply, logDeriv_apply, ← deriv_comp_add_const F c z,
    show (fun w ↦ F (w + c)) = F from funext hper, hper z]

private lemma divisorCount_rect_eq_zero_of_doublyPeriodic {F : ℂ → ℂ} (τ : UpperHalfPlane)
    (hF_nf : MeromorphicNFOn F Set.univ)
    (hF1 : ∀ z : ℂ, F (z + 1) = F z) (hF2 : ∀ z : ℂ, F (z + (τ : ℂ)) = F z)
    (a₀ b₀ : ℝ)
    (hfr : ∀ x ∈ frontier (_root_.Complex.Rectangle
      ((a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
      (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)),
      meromorphicOrderAt F x = 0) :
    TauCeti.divisorCount F Set.univ (_root_.Complex.Rectangle
      ((a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
      (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)) = 0 := by
  let z₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I
  let w_rect : ℂ := ((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I
  have hz_re : z₀.re = a₀ := by dsimp only [z₀]; simp
  have hz_im : z₀.im = b₀ := by dsimp only [z₀]; simp
  have hw_re : w_rect.re = a₀ + 1 := by dsimp only [w_rect]; simp
  have hw_im : w_rect.im = b₀ + τ.im := by dsimp only [w_rect]; simp
  have hfr_an_ne : ∀ x ∈ frontier (_root_.Complex.Rectangle z₀ w_rect),
      AnalyticAt ℂ F x ∧ F x ≠ 0 := fun x hx ↦
    ⟨(hF_nf (Set.mem_univ x)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (le_of_eq (hfr x hx).symm),
      (hF_nf (Set.mem_univ x)).meromorphicOrderAt_eq_zero_iff.mp (hfr x hx)⟩
  have hcont : ContinuousOn (logDeriv F) (frontier (_root_.Complex.Rectangle z₀ w_rect)) := by
    have hcf : ContinuousOn (fun z ↦ deriv F z / F z)
        (frontier (_root_.Complex.Rectangle z₀ w_rect)) := fun x hx ↦
      ((hfr_an_ne x hx).1.deriv.continuousAt.div
        (hfr_an_ne x hx).1.continuousAt (hfr_an_ne x hx).2).continuousWithinAt
    convert hcf using 1; exact funext (logDeriv_apply F)
  have hint_zero :
      ∫ t in (0 : ℝ)..4, deriv (_root_.Complex.rectBoundary z₀ w_rect) t •
          logDeriv F (_root_.Complex.rectBoundary z₀ w_rect t) = 0 := by
    rw [_root_.Complex.integral_rectBoundary hcont, hz_re, hz_im, hw_re, hw_im]
    have hvert :
        (∫ y : ℝ in b₀..(b₀ + τ.im), logDeriv F ((a₀ + 1 : ℝ) + y * _root_.Complex.I)) =
          ∫ y : ℝ in b₀..(b₀ + τ.im), logDeriv F ((a₀ : ℂ) + y * _root_.Complex.I) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [show ((a₀ + 1 : ℝ) : ℂ) + (y : ℂ) * _root_.Complex.I =
          ((a₀ : ℂ) + (y : ℂ) * _root_.Complex.I) + 1 by push_cast; ring,
          logDeriv_eq_of_periodic hF1]
    have htop_pt : ∀ x ∈ Set.uIcc a₀ (a₀ + 1),
        logDeriv F ((x : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I) =
          logDeriv F (((x - τ.re : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I) := fun x _ ↦ by
      rw [show (x : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I =
        (((x - τ.re : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I) + (τ : ℂ) by
          apply _root_.Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im],
        logDeriv_eq_of_periodic hF2]
    let g_bot : ℝ → ℂ := fun t ↦ logDeriv F ((t : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
    have hg_per : Function.Periodic g_bot 1 := fun t ↦ by
      dsimp only [g_bot]
      rw [show ((t + 1 : ℝ) : ℂ) + (b₀ : ℂ) * _root_.Complex.I =
        ((t : ℂ) + (b₀ : ℂ) * _root_.Complex.I) + 1 by push_cast; ring,
        logDeriv_eq_of_periodic hF1]
    have htop :
        (∫ x : ℝ in a₀..(a₀ + 1),
            logDeriv F ((x : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)) =
          ∫ x : ℝ in a₀..(a₀ + 1), logDeriv F ((x : ℂ) + (b₀ : ℂ) * _root_.Complex.I) := by
      rw [intervalIntegral.integral_congr htop_pt,
        intervalIntegral.integral_comp_sub_right g_bot τ.re,
        show a₀ + 1 - τ.re = a₀ - τ.re + 1 by ring]
      exact hg_per.intervalIntegral_add_eq (a₀ - τ.re) a₀
    rw [hvert, htop]; ring
  have harg := TauCeti.Contour.argumentPrinciple_rectBoundary_divisor
    (by linarith : z₀.re ≤ w_rect.re) (by linarith [τ.im_pos] : z₀.im ≤ w_rect.im)
    (Set.subset_univ _) hF_nf.meromorphicOn hfr
  rw [hint_zero] at harg
  have h2piI : (2 * Real.pi * _root_.Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, _root_.Complex.I_ne_zero]
  exact Int.cast_eq_zero.mp (mul_left_cancel₀ h2piI (by rw [mul_zero]; exact harg.symm))

private lemma length_flatMap_replicate (L : List ℂ) (k : ℂ → ℕ) :
    (L.flatMap (fun s ↦ List.replicate (k s) s)).length = (L.map k).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma mem_flatMap_replicate {L : List ℂ} {k : ℂ → ℕ} {u : ℂ}
    (hu : u ∈ L.flatMap (fun s ↦ List.replicate (k s) s)) : u ∈ L ∧ 0 < k u := by
  induction L with
  | nil => simp at hu
  | cons a as ih =>
    simp only [List.flatMap_cons, List.mem_append, List.mem_replicate] at hu
    rcases hu with ⟨hne, rfl⟩ | h
    · exact ⟨List.mem_cons_self, Nat.pos_of_ne_zero hne⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private lemma count_flatMap_replicate_of_nodup {L : List ℂ} (hL : L.Nodup) (k : ℂ → ℕ) (r : ℂ) :
    (L.flatMap (fun s ↦ List.replicate (k s) s)).count r = if r ∈ L then k r else 0 := by
  classical
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hL.2,
      List.mem_cons]
    by_cases hr : r = a
    · subst hr
      simp [hL.1]
    · simp [Ne.symm hr, hr]

private lemma intCast_list_sum_map (L : List ℂ) (k : ℂ → ℕ) :
    ((L.map k).sum : ℤ) = (L.map (fun s ↦ (k s : ℤ))).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma sum_fin_eq_list_count (L : List ℂ) (r : ℂ) :
    (∑ i : Fin L.length, if L[i] = r then (1 : ℤ) else 0) = (L.count r : ℤ) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    change (∑ i : Fin (as.length + 1), if (a :: as)[i] = r then (1 : ℤ) else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, List.count_cons]
    have ih' : (∑ i : Fin as.length, if as[i.val] = r then (1 : ℤ) else 0) = (as.count r : ℤ) :=
      ih
    rw [ih']
    split_ifs with h <;> simp [h, add_comm]

private lemma exists_lists_matching_divisor {F : ℂ → ℂ} (τ : UpperHalfPlane)
    (hF_mero : MeromorphicOn F Set.univ) (hF_fin : ∀ u : ℂ, meromorphicOrderAt F u ≠ ⊤)
    (hF1 : ∀ z : ℂ, F (z + 1) = F z) (hF2 : ∀ z : ℂ, F (z + (τ : ℂ)) = F z)
    (a₀ b₀ : ℝ)
    (hfr : ∀ x ∈ frontier (_root_.Complex.Rectangle
      ((a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
      (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)),
      meromorphicOrderAt F x = 0)
    (hcount : TauCeti.divisorCount F Set.univ (_root_.Complex.Rectangle
      ((a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I)
      (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I)) = 0) :
    ∃ (N : ℕ) (x y : Fin N → ℂ),
      (∀ i j : Fin N, ∀ m n : ℤ, x i - y j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) ∧
      (∀ w : ℂ, meromorphicOrderAt (thetaQuotient N x y τ) w = meromorphicOrderAt F w) := by
  classical
  let z₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * _root_.Complex.I
  let w_rect : ℂ := ((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ.im : ℝ) : ℂ) * _root_.Complex.I
  let R : Set ℂ := _root_.Complex.Rectangle z₀ w_rect
  let D := MeromorphicOn.divisor F Set.univ
  have hz_re : z₀.re = a₀ := by dsimp only [z₀]; simp
  have hz_im : z₀.im = b₀ := by dsimp only [z₀]; simp
  have hw_re : w_rect.re = a₀ + 1 := by dsimp only [w_rect]; simp
  have hw_im : w_rect.im = b₀ + τ.im := by dsimp only [w_rect]; simp
  have hR_fin : (R ∩ Function.support D).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact
      (_root_.Complex.isCompact_rectangle z₀ w_rect) (Set.subset_univ _) Set.Subset.rfl
  let S_R : Finset ℂ := hR_fin.toFinset
  have hsum_D : ∑ s ∈ S_R, D s = 0 := by
    rwa [TauCeti.divisorCount_def, finsum_mem_eq_sum _ hR_fin] at hcount
  have hD_split : ∀ s : ℂ, ((D s).toNat : ℤ) - ((-D s).toNat : ℤ) = D s := fun s ↦ by omega
  let xList : List ℂ := S_R.toList.flatMap (fun s ↦ List.replicate (D s).toNat s)
  let yList : List ℂ := S_R.toList.flatMap (fun s ↦ List.replicate (-D s).toNat s)
  have hx_len : (xList.length : ℤ) = ∑ s ∈ S_R, ((D s).toNat : ℤ) := by
    rw [length_flatMap_replicate, intCast_list_sum_map,
      Finset.sum_map_toList S_R (fun s ↦ ((D s).toNat : ℤ))]
  have hy_len : (yList.length : ℤ) = ∑ s ∈ S_R, ((-D s).toNat : ℤ) := by
    rw [length_flatMap_replicate, intCast_list_sum_map,
      Finset.sum_map_toList S_R (fun s ↦ ((-D s).toNat : ℤ))]
  have hlen : xList.length = yList.length := by
    have hdiff : (xList.length : ℤ) - (yList.length : ℤ) = 0 := by
      rw [hx_len, hy_len, ← Finset.sum_sub_distrib]
      simp_rw [hD_split]
      exact hsum_D
    exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hdiff)
  let N : ℕ := xList.length
  let x : Fin N → ℂ := fun i ↦ xList[i]
  let y : Fin N → ℂ := fun j ↦ yList[(j.cast hlen)]
  have hx_mem_all : ∀ i : Fin N, x i ∈ S_R ∧ 0 < (D (x i)).toNat := fun i ↦ by
    have hin : x i ∈ S_R.toList.flatMap (fun s ↦ List.replicate (D s).toNat s) :=
      List.getElem_mem i.isLt
    have hm := mem_flatMap_replicate hin
    exact ⟨Finset.mem_toList.mp hm.1, hm.2⟩
  have hy_mem_all : ∀ j : Fin N, y j ∈ S_R ∧ 0 < (-D (y j)).toNat := fun j ↦ by
    have hjn : y j ∈ S_R.toList.flatMap (fun s ↦ List.replicate (-D s).toNat s) :=
      List.getElem_mem (j.cast hlen).isLt
    have hm := mem_flatMap_replicate hjn
    exact ⟨Finset.mem_toList.mp hm.1, hm.2⟩
  have hSR_Ioo : ∀ s ∈ S_R, s ∈ Set.Ioo a₀ (a₀ + 1) ×ℂ Set.Ioo b₀ (b₀ + τ.im) := by
    intro s hs
    have hs_mem : s ∈ R ∧ D s ≠ 0 := by simpa [S_R] using hs
    have hs_nfr : s ∉ frontier R := fun hfr_s ↦ by
      have h0 : D s = 0 := by
        simp [D, hF_mero.divisor_apply (Set.mem_univ s), hfr s hfr_s]
      exact hs_mem.2 h0
    simpa [hz_re, hz_im, hw_re, hw_im] using
      _root_.Complex.mem_Ioo_reProdIm_of_mem_rectangle
        (by linarith : z₀.re ≤ w_rect.re) (by linarith [τ.im_pos] : z₀.im ≤ w_rect.im)
        hs_mem.1 hs_nfr
  have hdisj : ∀ i j : Fin N, ∀ m n : ℤ, x i - y j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ) := by
    intro i j m n hdiff
    have hx_mem := hx_mem_all i
    have hy_mem := hy_mem_all j
    have hxi_Ioo := hSR_Ioo (x i) hx_mem.1
    have hyj_Ioo := hSR_Ioo (y j) hy_mem.1
    have heq : x i = y j := eq_of_sub_eq_lattice_of_mem_Ico τ a₀ b₀
      ⟨hxi_Ioo.1.1.le, hxi_Ioo.1.2, hxi_Ioo.2.1.le, hxi_Ioo.2.2⟩
      ⟨hyj_Ioo.1.1.le, hyj_Ioo.1.2, hyj_Ioo.2.1.le, hyj_Ioo.2.2⟩ hdiff
    rw [heq] at hx_mem
    omega
  refine ⟨N, x, y, hdisj, fun w ↦ ?_⟩
  obtain ⟨m₀, n₀, r, hw, hr1, hr2, hr3, hr4⟩ := exists_fundamental_rep τ a₀ b₀ w
  have hrR : r ∈ R := by
    rw [_root_.Complex.mem_rectangle_iff (by linarith : z₀.re ≤ w_rect.re)
      (by linarith [τ.im_pos] : z₀.im ≤ w_rect.im), hz_re, hz_im, hw_re, hw_im]
    exact ⟨⟨hr1, hr2.le⟩, ⟨hr3, hr4.le⟩⟩
  have hF_w : meromorphicOrderAt F w = meromorphicOrderAt F r := by
    have hcomp : meromorphicOrderAt F (r + ((m₀ : ℂ) + (n₀ : ℂ) * (τ : ℂ))) =
        meromorphicOrderAt F r := by
      rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := F)
        (c := (m₀ : ℂ) + (n₀ : ℂ) * (τ : ℂ))]
      congr 1
      ext u
      simpa [add_assoc] using eq_of_add_int_add_int_mul_tau τ hF1 hF2 u m₀ n₀
    simpa [hw, add_assoc] using hcomp
  have hlattice_eq : ∀ s ∈ S_R,
      (∃ m n : ℤ, w = s + (m : ℂ) + (n : ℂ) * (τ : ℂ)) ↔ s = r := by
    intro s hs
    have hs_Ioo := hSR_Ioo s hs
    constructor
    · rintro ⟨m, n, hwm⟩
      have hsr : s - r = ((m₀ - m : ℤ) : ℂ) + ((n₀ - n : ℤ) : ℂ) * (τ : ℂ) := by
        rw [hw] at hwm
        have h1 : s - r = (m₀ : ℂ) - (m : ℂ) + ((n₀ : ℂ) - (n : ℂ)) * (τ : ℂ) := by
          linear_combination -hwm
        push_cast; exact h1
      exact eq_of_sub_eq_lattice_of_mem_Ico τ a₀ b₀
        ⟨hs_Ioo.1.1.le, hs_Ioo.1.2, hs_Ioo.2.1.le, hs_Ioo.2.2⟩ ⟨hr1, hr2, hr3, hr4⟩ hsr
    · rintro rfl
      exact ⟨m₀, n₀, hw⟩
  have hx_sum :
      (∑ i : Fin N, if ∃ m n : ℤ, w = x i + (m : ℂ) + (n : ℂ) * (τ : ℂ) then (1 : ℤ) else 0) =
        (xList.count r : ℤ) := by
    have hcongr : ∀ i : Fin N,
        (if ∃ m n : ℤ, w = x i + (m : ℂ) + (n : ℂ) * (τ : ℂ) then (1 : ℤ) else 0) =
          if x i = r then (1 : ℤ) else 0 := fun i ↦ by
      simp only [hlattice_eq (x i) (hx_mem_all i).1]
    simp_rw [hcongr]
    exact sum_fin_eq_list_count xList r
  have hy_sum :
      (∑ j : Fin N, if ∃ m n : ℤ, w = y j + (m : ℂ) + (n : ℂ) * (τ : ℂ) then (1 : ℤ) else 0) =
        (yList.count r : ℤ) := by
    have hcongr : ∀ j : Fin N,
        (if ∃ m n : ℤ, w = y j + (m : ℂ) + (n : ℂ) * (τ : ℂ) then (1 : ℤ) else 0) =
          if y j = r then (1 : ℤ) else 0 := fun j ↦ by
      simp only [hlattice_eq (y j) (hy_mem_all j).1]
    simp_rw [hcongr]
    have hy_fin : (∑ j : Fin N, if y j = r then (1 : ℤ) else 0) =
        ∑ j : Fin yList.length, if yList[j] = r then (1 : ℤ) else 0 := by
      refine Finset.sum_bij (fun j _ ↦ j.cast hlen) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun b _ ↦ ⟨b.cast hlen.symm, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    rw [hy_fin, sum_fin_eq_list_count yList r]
  rw [meromorphicOrderAt_thetaQuotient, hx_sum, hy_sum, hF_w,
    count_flatMap_replicate_of_nodup (Finset.nodup_toList S_R) (fun s ↦ (D s).toNat) r,
    count_flatMap_replicate_of_nodup (Finset.nodup_toList S_R) (fun s ↦ (-D s).toNat) r]
  by_cases hrS : r ∈ S_R
  · have hr_list : r ∈ S_R.toList := Finset.mem_toList.mpr hrS
    simp only [hr_list, ↓reduceIte, hD_split r]
    rw [hF_mero.divisor_apply (Set.mem_univ r), WithTop.coe_untop₀_of_ne_top (hF_fin r)]
  · have hr_nlist : r ∉ S_R.toList := by simp [hrS]
    have hDr0 : D r = 0 := by
      by_contra hne
      exact hrS (hR_fin.mem_toFinset.mpr ⟨hrR, hne⟩)
    simp only [hr_nlist, ↓reduceIte, Nat.cast_zero, sub_self, WithTop.coe_zero]
    rw [hF_mero.divisor_apply (Set.mem_univ r), WithTop.untop₀_eq_zero] at hDr0
    exact (hDr0.resolve_right (hF_fin r)).symm

private lemma exp_linear_of_logDeriv_periodic (τ : UpperHalfPlane) {h : ℂ → ℂ}
    (hh_diff : Differentiable ℂ h) (hh_ne : ∀ z : ℂ, h z ≠ 0)
    (hh1 : ∀ z : ℂ, h (z + 1) = h z)
    {S : ℂ} (hh2 : ∀ z : ℂ, h (z + (τ : ℂ)) =
      _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * h z) :
    ∃ k : ℤ, ∀ z : ℂ, h z =
      h 0 * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * z) := by
  let L : ℂ → ℂ := logDeriv h
  have hL_diff : Differentiable ℂ L := by
    have han : AnalyticOnNhd ℂ h Set.univ :=
      (_root_.Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hh_diff.differentiableOn
    intro z
    exact ((han.deriv z (Set.mem_univ z)).differentiableAt.div (hh_diff z) (hh_ne z))
  have hL1 : ∀ z : ℂ, L (z + 1) = L z := logDeriv_eq_of_periodic hh1
  have hL2 : ∀ z : ℂ, L (z + (τ : ℂ)) = L z := fun z ↦ by
    have hcomp := logDeriv_comp (f := h) (g := fun w : ℂ ↦ w + (τ : ℂ)) (x := z)
      (hh_diff (z + (τ : ℂ))) (differentiableAt_id.add_const _)
    have hder : deriv (fun w : ℂ ↦ w + (τ : ℂ)) z = 1 := by simp
    rw [hder, mul_one] at hcomp
    dsimp only [L]
    rw [← hcomp]
    have hfun : h ∘ (fun w : ℂ ↦ w + (τ : ℂ)) =
        fun w ↦ _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * h w :=
      funext hh2
    rw [hfun]
    exact logDeriv_const_mul z _ (_root_.Complex.exp_ne_zero _)
  let A : ℂ := L 0
  have hL_const : ∀ z : ℂ, L z = A := fun z ↦
    eq_const_of_differentiable_doublyPeriodic τ hL_diff hL1 hL2 z 0
  let φ : ℂ → ℂ := fun z ↦ h z * _root_.Complex.exp (-A * z)
  have hφ_deriv : ∀ z : ℂ, deriv φ z = 0 := fun z ↦ by
    have hd1 : HasDerivAt h (deriv h z) z := (hh_diff z).hasDerivAt
    have hd2 : HasDerivAt (fun w ↦ _root_.Complex.exp (-A * w))
        (_root_.Complex.exp (-A * z) * (-A)) z := by
      simpa using (((hasDerivAt_id z).const_mul (-A)).cexp)
    have hmul := hd1.fun_mul hd2
    have hLA : deriv h z = A * h z := by
      have hLz := hL_const z
      dsimp only [L] at hLz
      rw [logDeriv_apply] at hLz
      exact (div_eq_iff (hh_ne z)).mp hLz
    rw [show φ = fun w ↦ h w * _root_.Complex.exp (-A * w) from rfl, hmul.deriv, hLA]
    ring
  have hφ_const : ∀ z : ℂ, φ z = h 0 := fun z ↦ by
    have hdiff_φ : Differentiable ℂ φ :=
      hh_diff.mul ((differentiable_id.const_mul (-A)).cexp)
    simpa [φ] using is_const_of_deriv_eq_zero hdiff_φ hφ_deriv z 0
  have hh_exp : ∀ z : ℂ, h z = h 0 * _root_.Complex.exp (A * z) := fun z ↦ by
    have hz := hφ_const z
    calc
      h z = φ z * _root_.Complex.exp (A * z) := by
        dsimp only [φ]
        rw [mul_assoc, ← _root_.Complex.exp_add, show -A * z + A * z = 0 by ring,
          _root_.Complex.exp_zero, mul_one]
      _ = h 0 * _root_.Complex.exp (A * z) := by rw [hz]
  have h1_val := hh1 0
  rw [zero_add, hh_exp 1, mul_one] at h1_val
  have hexpA : _root_.Complex.exp A = 1 :=
    mul_left_cancel₀ (hh_ne 0) (by rw [mul_one]; exact h1_val)
  obtain ⟨k, hk⟩ := _root_.Complex.exp_eq_one_iff.mp hexpA
  refine ⟨k, fun z ↦ ?_⟩
  rw [hh_exp z, hk]
  congr 2; ring

private lemma nonvanishing_den_of_analytic_and_order_eq {N : ℕ} {x y : Fin N → ℂ}
    {τ : UpperHalfPlane} {g : ℂ → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hdisj : ∀ i j : Fin N, ∀ m n : ℤ, x i - y j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ))
    (hord : ∀ z : ℂ, meromorphicOrderAt g z =
      meromorphicOrderAt (fun w ↦ c₀ * thetaQuotient N x y τ w) z)
    {z : ℂ} (hgz : AnalyticAt ℂ g z) :
    (∏ j : Fin N, translatedJacobiTheta (y j) z τ) ≠ 0 := by
  classical
  intro hprod0
  rw [Finset.prod_eq_zero_iff] at hprod0
  obtain ⟨j₀, -, hj₀⟩ := hprod0
  rw [translatedJacobiTheta_eq_zero_iff] at hj₀
  obtain ⟨m₀, n₀, hzy⟩ := hj₀
  have hnum0 : ∀ i : Fin N, ¬ ∃ m n : ℤ, z = x i + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by
    rintro i ⟨m, n, hzx⟩
    refine hdisj i j₀ (m₀ - m) (n₀ - n) ?_
    have hdiff : x i - y j₀ = (m₀ : ℂ) - (m : ℂ) + ((n₀ : ℂ) - (n : ℂ)) * (τ : ℂ) := by
      linear_combination hzy - hzx
    push_cast; exact hdiff
  have hnum_sum :
      (∑ i : Fin N,
        @ite ℤ (∃ m n : ℤ, z = x i + (m : ℂ) + (n : ℂ) * (τ : ℂ))
          (Classical.propDecidable _) 1 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [hnum0 i]
  have hden_pos :
      (1 : ℤ) ≤ ∑ j : Fin N,
        @ite ℤ (∃ m n : ℤ, z = y j + (m : ℂ) + (n : ℂ) * (τ : ℂ))
          (Classical.propDecidable _) 1 0 := by
    have hj₀_term :
        @ite ℤ (∃ m n : ℤ, z = y j₀ + (m : ℂ) + (n : ℂ) * (τ : ℂ))
          (Classical.propDecidable _) 1 0 = 1 := by
      simp [show ∃ m n : ℤ, z = y j₀ + (m : ℂ) + (n : ℂ) * (τ : ℂ) from ⟨m₀, n₀, hzy⟩]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        (0 : ℤ) ≤ @ite ℤ (∃ m n : ℤ, z = y j + (m : ℂ) + (n : ℂ) * (τ : ℂ))
          (Classical.propDecidable _) 1 0 := fun j _ ↦ by
      split_ifs <;> omega
    calc
      (1 : ℤ) = @ite ℤ (∃ m n : ℤ, z = y j₀ + (m : ℂ) + (n : ℂ) * (τ : ℂ))
          (Classical.propDecidable _) 1 0 := hj₀_term.symm
      _ ≤ ∑ j : Fin N,
          @ite ℤ (∃ m n : ℤ, z = y j + (m : ℂ) + (n : ℂ) * (τ : ℂ))
            (Classical.propDecidable _) 1 0 :=
        Finset.single_le_sum hnonneg (Finset.mem_univ j₀)
  have hord_neg : meromorphicOrderAt (thetaQuotient N x y τ) z < 0 := by
    rw [meromorphicOrderAt_thetaQuotient, hnum_sum, zero_sub]
    exact WithTop.coe_lt_zero.mpr (by omega)
  have hord_g : meromorphicOrderAt g z < 0 := by
    rw [hord z, show (fun w ↦ c₀ * thetaQuotient N x y τ w) = c₀ • thetaQuotient N x y τ from rfl,
      meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc₀]
    exact hord_neg
  exact not_lt_of_ge hgz.meromorphicOrderAt_nonneg hord_g

private lemma quotient_nf_exp_factor {F : ℂ → ℂ} (τ : UpperHalfPlane)
    (hF_mero : MeromorphicOn F Set.univ) (hF_fin : ∀ u : ℂ, meromorphicOrderAt F u ≠ ⊤)
    (hF1 : ∀ z : ℂ, F (z + 1) = F z) (hF2 : ∀ z : ℂ, F (z + (τ : ℂ)) = F z)
    {N : ℕ} {x y : Fin N → ℂ}
    (hord_eq : ∀ w : ℂ, meromorphicOrderAt (thetaQuotient N x y τ) w = meromorphicOrderAt F w) :
    ∃ (k m : ℤ) (ch : ℂ),
      ch ≠ 0 ∧
      (∑ i : Fin N, x i - ∑ j : Fin N, y j) + (k : ℂ) * (τ : ℂ) = (m : ℂ) ∧
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀,
        F z = ch * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * z) *
          thetaQuotient N x y τ z) := by
  let Q : ℂ → ℂ := thetaQuotient N x y τ
  have hQ_mero : MeromorphicOn Q Set.univ := meromorphicOn_thetaQuotient N x y τ
  let q : ℂ → ℂ := F / Q
  have hq_mero : MeromorphicOn q Set.univ := hF_mero.div hQ_mero
  let h : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hh_nf : MeromorphicNFOn h Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hh_ord0 : ∀ z : ℂ, meromorphicOrderAt h z = 0 := fun z ↦ by
    rw [meromorphicOrderAt_toMeromorphicNFOn hq_mero (Set.mem_univ z),
      meromorphicOrderAt_div (hF_mero z (Set.mem_univ z)) (hQ_mero z (Set.mem_univ z)),
      hord_eq z]
    lift meromorphicOrderAt F z to ℤ using hF_fin z with n hn
    simp
  have hh_an : ∀ z : ℂ, AnalyticAt ℂ h z := fun z ↦
    (hh_nf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (le_of_eq (hh_ord0 z).symm)
  have hh_ne : ∀ z : ℂ, h z ≠ 0 := fun z ↦
    (hh_nf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hh_ord0 z)
  let S : ℂ := ∑ i : Fin N, x i - ∑ j : Fin N, y j
  have hh1 : ∀ z : ℂ, h (z + 1) = h z := fun z ↦ by
    have h1 : (fun w ↦ h (w + 1)) =ᶠ[𝓝[≠] z] fun w ↦ q (w + 1) :=
      eventuallyEq_nhdsNE_comp_add_const
        (hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (z + 1)))
    have h2 : (fun w ↦ q (w + 1)) =ᶠ[𝓝[≠] z] q :=
      Filter.Eventually.of_forall fun w ↦ by
        change F (w + 1) / Q (w + 1) = F w / Q w
        dsimp only [Q]
        rw [hF1 w, thetaQuotient_add_one]
    have h3 := (hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm
    have hcont1 : ContinuousAt (fun w ↦ h (w + 1)) z :=
      ContinuousAt.comp (f := fun w : ℂ ↦ w + 1) (hh_an (z + 1)).continuousAt
        (continuousAt_id.add_const 1)
    exact ((hcont1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hh_an z).continuousAt).mp (h1.trans (h2.trans h3))).eq_of_nhds
  have hh2 : ∀ z : ℂ,
      h (z + (τ : ℂ)) = _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * h z := by
    intro z
    have h1 : (fun w ↦ h (w + (τ : ℂ))) =ᶠ[𝓝[≠] z] fun w ↦ q (w + (τ : ℂ)) :=
      eventuallyEq_nhdsNE_comp_add_const
        (hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (z + (τ : ℂ))))
    have h2 : (fun w ↦ q (w + (τ : ℂ))) =ᶠ[𝓝[≠] z]
        fun w ↦ _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * q w :=
      Filter.Eventually.of_forall fun w ↦ by
        change F (w + (τ : ℂ)) / Q (w + (τ : ℂ)) =
          _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * (F w / Q w)
        dsimp only [Q]
        rw [hF2 w, thetaQuotient_add_tau,
          show _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) =
            (_root_.Complex.exp (2 * Real.pi * _root_.Complex.I * S))⁻¹ by
            rw [← _root_.Complex.exp_neg]; congr 1; ring]
        ring
    have h3 : (fun w ↦ _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * q w) =ᶠ[𝓝[≠] z]
        fun w ↦ _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * h w := by
      filter_upwards [(hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE
        (Set.mem_univ z)).symm] with w hw
      rw [hw]
    have hcont1 : ContinuousAt (fun w ↦ h (w + (τ : ℂ))) z :=
      ContinuousAt.comp (f := fun w : ℂ ↦ w + (τ : ℂ)) (hh_an (z + (τ : ℂ))).continuousAt
        (continuousAt_id.add_const (τ : ℂ))
    have hcont2 : ContinuousAt
        (fun w ↦ _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) * h w) z :=
      continuousAt_const.mul (hh_an z).continuousAt
    exact ((hcont1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont2).mp
      (h1.trans (h2.trans h3))).eq_of_nhds
  obtain ⟨k, hh_exp⟩ :=
    exp_linear_of_logDeriv_periodic τ (fun z ↦ (hh_an z).differentiableAt) hh_ne hh1 hh2
  have h2piI : (2 * Real.pi * _root_.Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, _root_.Complex.I_ne_zero]
  have htau_eq := hh2 0
  rw [zero_add, hh_exp (τ : ℂ), mul_comm _ (h 0)] at htau_eq
  have hexp_sum : _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (S + (k : ℂ) * (τ : ℂ))) =
      1 := by
    have hmul := mul_left_cancel₀ (hh_ne 0) htau_eq
    calc
      _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (S + (k : ℂ) * (τ : ℂ)))
          = _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * S) *
            _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * (τ : ℂ)) := by
            rw [← _root_.Complex.exp_add]; congr 1; ring
      _ = _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * S) *
            _root_.Complex.exp (-2 * Real.pi * _root_.Complex.I * S) := by rw [hmul]
      _ = 1 := by
        rw [← _root_.Complex.exp_add,
          show 2 * Real.pi * _root_.Complex.I * S + -2 * Real.pi * _root_.Complex.I * S = 0 by
            ring,
          _root_.Complex.exp_zero]
  obtain ⟨m, hm⟩ := _root_.Complex.exp_eq_one_iff.mp hexp_sum
  have hSk_eq : S + (k : ℂ) * (τ : ℂ) = (m : ℂ) := by
    refine mul_left_cancel₀ h2piI ?_
    simpa [mul_comm] using hm
  refine ⟨k, m, h 0, hh_ne 0, hSk_eq, fun z₀ ↦ ?_⟩
  have hhq := hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z₀)
  have hQne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (hQ_mero z₀ (Set.mem_univ z₀))).mp (meromorphicOrderAt_thetaQuotient_ne_top N x y τ z₀)
  filter_upwards [hhq, hQne] with z hhqz hQz
  exact (div_eq_iff hQz).mp (hhqz.symm.trans (hh_exp z))

private lemma shift_first_param_thetaQuotient {N : ℕ} (hN : 0 < N) (x y : Fin N → ℂ)
    (τ : UpperHalfPlane) (k : ℤ) :
    ∃ (x' : Fin N → ℂ) (C₀ : ℂ),
      C₀ ≠ 0 ∧
      (∑ i : Fin N, x' i - ∑ j : Fin N, y j =
        (∑ i : Fin N, x i - ∑ j : Fin N, y j) + (k : ℂ) * (τ : ℂ)) ∧
      (∀ i j : Fin N, ∀ m' n' : ℤ,
        x' i - y j = (m' : ℂ) + (n' : ℂ) * (τ : ℂ) →
        ∃ m n : ℤ, x i - y j = (m : ℂ) + (n : ℂ) * (τ : ℂ)) ∧
      (∀ z : ℂ, thetaQuotient N x' y τ z =
        C₀ * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * z) *
          thetaQuotient N x y τ z) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let x' : Fin N → ℂ := Function.update x i₀ (x i₀ + (k : ℂ) * (τ : ℂ))
  let C₀ : ℂ := _root_.Complex.exp
    (-Real.pi * _root_.Complex.I * (τ : ℂ) * ((-k : ℤ) : ℂ) ^ 2 -
      2 * Real.pi * _root_.Complex.I * ((-k : ℤ) : ℂ) *
        (-(1 + (τ : ℂ)) / 2 - x i₀))
  refine ⟨x', C₀, _root_.Complex.exp_ne_zero _, ?_, ?_, ?_⟩
  · have hupd : ∑ i : Fin N, x' i = ∑ i : Fin N, x i + (k : ℂ) * (τ : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ x' (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
      have her : Finset.sum (Finset.univ.erase i₀) x' = Finset.sum (Finset.univ.erase i₀) x :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [x', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [her]; simp only [x', Function.update_self]; ring
    rw [hupd]; ring
  · intro i j m' n' hdiff
    by_cases hi : i = i₀
    · subst hi
      simp only [x', Function.update_self] at hdiff
      refine ⟨m', n' - k, ?_⟩
      have h1 : x i₀ - y j = (m' : ℂ) + ((n' : ℂ) - (k : ℂ)) * (τ : ℂ) := by
        linear_combination hdiff
      push_cast; exact h1
    · simp only [x', Function.update_of_ne hi] at hdiff
      exact ⟨m', n', hdiff⟩
  · intro z
    have hratio : translatedJacobiTheta (x' i₀) z τ =
        C₀ * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * z) *
          translatedJacobiTheta (x i₀) z τ := by
      simp only [x', Function.update_self]
      have harg : translatedJacobiTheta (x i₀ + (k : ℂ) * (τ : ℂ)) z τ =
          translatedJacobiTheta (x i₀) (z + (0 : ℤ) + ((-k : ℤ) : ℂ) * (τ : ℂ)) τ := by
        simp only [translatedJacobiTheta_apply, Int.cast_zero, add_zero, Int.cast_neg]
        congr 1; ring
      rw [harg, translatedJacobiTheta_quasiPeriodic, mul_assoc]
      congr 1; rw [← _root_.Complex.exp_add]; congr 1; simp only [Int.cast_neg]; ring
    rw [thetaQuotient_apply, thetaQuotient_apply,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ translatedJacobiTheta (x' i) z τ)
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ translatedJacobiTheta (x i) z τ)
        (Finset.mem_univ i₀)]
    have her :
        (∏ i ∈ Finset.univ.erase i₀, translatedJacobiTheta (x' i) z τ) =
          ∏ i ∈ Finset.univ.erase i₀, translatedJacobiTheta (x i) z τ :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [x', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [her, hratio]; ring

/-- Every meromorphic function on `ℂ` that is codiscretely `(1, τ)`-periodic can be represented
as `c₀ * thetaQuotient N x y τ` for some `N`, parameters `x, y : Fin N → ℂ` with `∑ x - ∑ y ∈ ℤ`
and disjoint modulo-lattice supports, and scalar `c₀ : ℂ`. -/
theorem exists_thetaQuotient_of_meromorphic_doublyPeriodic {g : ℂ → ℂ} (τ : UpperHalfPlane)
    (hg_mero : MeromorphicOn g Set.univ)
    (hg1 : (fun z ↦ g (z + 1)) =ᶠ[Filter.codiscreteWithin Set.univ] g)
    (hg2 : (fun z ↦ g (z + (τ : ℂ))) =ᶠ[Filter.codiscreteWithin Set.univ] g) :
    ∃ (N : ℕ) (x y : Fin N → ℂ) (c₀ : ℂ),
      (∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ)) ∧
      (∀ i j : Fin N, ∀ m n : ℤ, x i - y j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) ∧
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaQuotient N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → g z = c₀ * thetaQuotient N x y τ z) ∧
      (c₀ ≠ 0 → ∀ z : ℂ, AnalyticAt ℂ g z →
        (∏ j : Fin N, translatedJacobiTheta (y j) z τ) ≠ 0) ∧
      (∀ z : ℂ, meromorphicOrderAt g z =
        meromorphicOrderAt (fun w ↦ c₀ * thetaQuotient N x y τ w) z) := by
  let F : ℂ → ℂ := toMeromorphicNFOn g Set.univ
  have hF_nf : MeromorphicNFOn F Set.univ := meromorphicNFOn_toMeromorphicNFOn g Set.univ
  have hF_mero : MeromorphicOn F Set.univ := hF_nf.meromorphicOn
  obtain ⟨hF1, hF2⟩ := meromorphicNFOn_strict_periodic τ hg_mero hg1 hg2
  change ∀ z : ℂ, F (z + 1) = F z at hF1
  change ∀ z : ℂ, F (z + (τ : ℂ)) = F z at hF2
  by_cases htop : ∃ u : ℂ, meromorphicOrderAt F u = ⊤
  · obtain ⟨u, hu⟩ := htop
    have hg_all_top : ∀ z : ℂ, meromorphicOrderAt g z = ⊤ := fun z ↦ by
      rw [← meromorphicOrderAt_toMeromorphicNFOn hg_mero (Set.mem_univ z)]
      exact hF_mero.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
        (Set.mem_univ u) (Set.mem_univ z) hu
    refine ⟨0, Fin.elim0, Fin.elim0, 0, ⟨0, by simp⟩, fun i ↦ Fin.elim0 i, ?_, ?_, ?_, ?_⟩
    · intro z₀
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp (hg_all_top z₀)] with z hz
      simp [hz]
    · intro z hgz
      have hne := meromorphicOrderAt_eq_top_iff.mp (hg_all_top z)
      simp [((hgz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        continuousAt_const).mp hne).eq_of_nhds]
    · intro h0; exact False.elim (h0 rfl)
    · intro z; rw [hg_all_top z]; simp [meromorphicOrderAt_const]
  · push Not at htop
    obtain ⟨a₀, b₀, _, _, _, _, hfr⟩ := exists_rect_avoiding_divisor τ hF_mero htop hF1 hF2
    have hcount := divisorCount_rect_eq_zero_of_doublyPeriodic τ hF_nf hF1 hF2 a₀ b₀ hfr
    obtain ⟨N, x, y, hdisj, hord_eq⟩ :=
      exists_lists_matching_divisor τ hF_mero htop hF1 hF2 a₀ b₀ hfr hcount
    obtain ⟨k, m, ch, hch_ne, hSk_eq, hF_rep⟩ :=
      quotient_nf_exp_factor τ hF_mero htop hF1 hF2 hord_eq
    by_cases hN : N = 0
    · subst hN
      have hk0 : k = 0 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, zero_add] at hSk_eq
        have him := congrArg _root_.Complex.im hSk_eq
        simp only [_root_.Complex.mul_im, _root_.Complex.intCast_re, _root_.Complex.intCast_im,
          UpperHalfPlane.coe_im, zero_mul, add_zero, UpperHalfPlane.coe_re] at him
        exact Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right τ.im_pos.ne')
      have hfg_nhdsNE : ∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = ch * thetaQuotient 0 x y τ z := by
        intro z₀
        have hFg := (hg_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z₀)).symm
        change g =ᶠ[𝓝[≠] z₀] F at hFg
        filter_upwards [hFg, hF_rep z₀] with z hFgz hFz
        simpa [hk0] using hFgz.trans hFz
      have hord_fin : ∀ z : ℂ,
          meromorphicOrderAt g z = meromorphicOrderAt (fun w ↦ ch * thetaQuotient 0 x y τ w) z := by
        intro z
        rw [← meromorphicOrderAt_toMeromorphicNFOn hg_mero (Set.mem_univ z), ← hord_eq z,
          show (fun w ↦ ch * thetaQuotient 0 x y τ w) = ch • thetaQuotient 0 x y τ from rfl,
          meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hch_ne]
      refine ⟨0, x, y, ch, ⟨0, by simp⟩, hdisj, hfg_nhdsNE, ?_, fun _ _ _ ↦ by simp, hord_fin⟩
      intro z hgz
      have hQ_an : AnalyticAt ℂ (thetaQuotient 0 x y τ) z := by
        have : thetaQuotient 0 x y τ = fun _ ↦ (1 : ℂ) := by ext w; simp [thetaQuotient_apply]
        rw [this]; exact analyticAt_const
      exact ((hgz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        (continuousAt_const.mul hQ_an.continuousAt)).mp (hfg_nhdsNE z)).eq_of_nhds
    · obtain ⟨x', C₀, hC₀_ne, hsum_upd, hdisj_imp, hQ_rel⟩ :=
        shift_first_param_thetaQuotient (Nat.pos_of_ne_zero hN) x y τ k
      have hsum_x' : ∑ i : Fin N, x' i - ∑ j : Fin N, y j = (m : ℂ) := hsum_upd.trans hSk_eq
      have hdisj' : ∀ i j : Fin N, ∀ m' n' : ℤ,
          x' i - y j ≠ (m' : ℂ) + (n' : ℂ) * (τ : ℂ) := fun i j m' n' hdiff ↦ by
        obtain ⟨m₁, n₁, h⟩ := hdisj_imp i j m' n' hdiff
        exact hdisj i j m₁ n₁ h
      let c₀ : ℂ := ch * C₀⁻¹
      have hc₀_ne : c₀ ≠ 0 := mul_ne_zero hch_ne (inv_ne_zero hC₀_ne)
      have hfg_nhdsNE : ∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaQuotient N x' y τ z := by
        intro z₀
        have hFg := (hg_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z₀)).symm
        change g =ᶠ[𝓝[≠] z₀] F at hFg
        filter_upwards [hFg, hF_rep z₀] with z hFgz hFz
        rw [hFgz, hFz, hQ_rel z]
        dsimp only [c₀]
        rw [show ch * C₀⁻¹ * (C₀ * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I *
              (k : ℂ) * z) * thetaQuotient N x y τ z) =
            (C₀⁻¹ * C₀) * (ch * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I *
              (k : ℂ) * z) * thetaQuotient N x y τ z) by ring,
          inv_mul_cancel₀ hC₀_ne, one_mul]
      have hord_fin : ∀ z : ℂ,
          meromorphicOrderAt g z =
            meromorphicOrderAt (fun w ↦ c₀ * thetaQuotient N x' y τ w) z := by
        intro z
        have hQ'_rel : thetaQuotient N x' y τ =
            (fun w ↦ C₀ * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * w)) *
              thetaQuotient N x y τ := funext hQ_rel
        have hexp_an : AnalyticAt ℂ
            (fun w ↦ C₀ * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * w)) z :=
          analyticAt_const.mul (by fun_prop)
        have hexp_ne :
            C₀ * _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * (k : ℂ) * z) ≠ 0 :=
          mul_ne_zero hC₀_ne (_root_.Complex.exp_ne_zero _)
        rw [← meromorphicOrderAt_toMeromorphicNFOn hg_mero (Set.mem_univ z), ← hord_eq z,
          show (fun w ↦ c₀ * thetaQuotient N x' y τ w) = c₀ • thetaQuotient N x' y τ from rfl,
          meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc₀_ne, hQ'_rel,
          meromorphicOrderAt_mul_of_ne_zero hexp_an hexp_ne]
      have hden_ne : c₀ ≠ 0 → ∀ z : ℂ, AnalyticAt ℂ g z →
          (∏ j : Fin N, translatedJacobiTheta (y j) z τ) ≠ 0 := fun hc₀' _ hgz ↦
        nonvanishing_den_of_analytic_and_order_eq hc₀' hdisj' hord_fin hgz
      refine ⟨N, x', y, c₀, ⟨m, hsum_x'⟩, hdisj', hfg_nhdsNE, ?_, hden_ne, hord_fin⟩
      intro z hgz
      have hden0 := hden_ne hc₀_ne z hgz
      have hnum_an : AnalyticAt ℂ (fun w ↦ ∏ i : Fin N, translatedJacobiTheta (x' i) w τ) z :=
        Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ analyticAt_translatedJacobiTheta (x' i) z τ
      have hden_an : AnalyticAt ℂ (fun w ↦ ∏ j : Fin N, translatedJacobiTheta (y j) w τ) z :=
        Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ analyticAt_translatedJacobiTheta (y j) z τ
      have hQ'_an : AnalyticAt ℂ (thetaQuotient N x' y τ) z := by
        refine (hnum_an.div hden_an hden0).congr (Filter.Eventually.of_forall fun w ↦ ?_)
        exact (thetaQuotient_apply N x' y τ w).symm
      exact ((hgz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        (continuousAt_const.mul hQ'_an.continuousAt)).mp (hfg_nhdsNE z)).eq_of_nhds

/-- Pointwise-periodicity variant of `exists_thetaQuotient_of_meromorphic_doublyPeriodic`. -/
theorem exists_thetaQuotient_of_meromorphic_periodic {g : ℂ → ℂ} (τ : UpperHalfPlane)
    (hg_mero : MeromorphicOn g Set.univ)
    (h1 : ∀ z : ℂ, g (z + 1) = g z) (h2 : ∀ z : ℂ, g (z + (τ : ℂ)) = g z) :
    ∃ (N : ℕ) (x y : Fin N → ℂ) (c₀ : ℂ),
      (∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ)) ∧
      (∀ i j : Fin N, ∀ m n : ℤ, x i - y j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) ∧
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaQuotient N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → g z = c₀ * thetaQuotient N x y τ z) ∧
      (c₀ ≠ 0 → ∀ z : ℂ, AnalyticAt ℂ g z →
        (∏ j : Fin N, translatedJacobiTheta (y j) z τ) ≠ 0) ∧
      (∀ z : ℂ, meromorphicOrderAt g z =
        meromorphicOrderAt (fun w ↦ c₀ * thetaQuotient N x y τ w) z) :=
  exists_thetaQuotient_of_meromorphic_doublyPeriodic τ hg_mero
    (Filter.Eventually.of_forall h1) (Filter.Eventually.of_forall h2)

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

private lemma translatedJacobiTheta_I_one_eighth_ne_zero {a : ℝ}
    (ha0 : a = 0 ∨ a = 1 / 2 ∨ a = 1 / 4) :
    translatedJacobiTheta (a : ℂ) (1 / 8) ⟨_root_.Complex.I, by simp⟩ ≠ 0 := by
  intro hz
  rw [translatedJacobiTheta_eq_zero_iff] at hz
  obtain ⟨m, n, hmn⟩ := hz
  have him_val : (1 / 8 : ℂ).im = 0 := by norm_num
  have hre_val : (1 / 8 : ℂ).re = 1 / 8 := by norm_num
  have him := congrArg _root_.Complex.im hmn
  simp only [him_val, _root_.Complex.add_im, _root_.Complex.ofReal_im, _root_.Complex.intCast_im,
    _root_.Complex.mul_im, _root_.Complex.intCast_re, _root_.Complex.I_re,
    _root_.Complex.I_im] at him
  have hn0 : n = 0 := by
    have hnr : (n : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp hnr
  have hre := congrArg _root_.Complex.re hmn
  simp only [hre_val, hn0, Int.cast_zero, zero_mul, add_zero, _root_.Complex.add_re,
    _root_.Complex.ofReal_re, _root_.Complex.intCast_re] at hre
  rcases ha0 with rfl | rfl | rfl
  · have h1 : (0 : ℝ) < (m : ℝ) := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have hm1 : (0 : ℤ) < m := by exact_mod_cast h1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  · have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
    have h2 : (m : ℝ) < 0 := by linarith
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast h1
    have hm2 : m < (0 : ℤ) := by exact_mod_cast h2
    omega
  · have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
    have h2 : (m : ℝ) < 0 := by linarith
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast h1
    have hm2 : m < (0 : ℤ) := by exact_mod_cast h2
    omega

example :
    let τ : UpperHalfPlane := ⟨_root_.Complex.I, by simp⟩
    let x : Fin 2 → ℂ := ![0, 1 / 2]
    let y : Fin 2 → ℂ := ![1 / 4, 1 / 4]
    let g : ℂ → ℂ := fun z ↦ (3 : ℂ) * thetaQuotient 2 x y τ z
    (thetaQuotient 2 x y τ (1 / 8) ≠ 0) ∧
    (thetaQuotient 2 x y τ ((1 / 8 : ℂ) + (τ : ℂ)) = thetaQuotient 2 x y τ (1 / 8)) ∧
    (∀ z : ℂ, g (z + 1) = g z) ∧
    (∀ z : ℂ, g (z + (τ : ℂ)) = g z) := by
  let τ : UpperHalfPlane := ⟨_root_.Complex.I, by simp⟩
  let x : Fin 2 → ℂ := ![0, 1 / 2]
  let y : Fin 2 → ℂ := ![1 / 4, 1 / 4]
  let g : ℂ → ℂ := fun z ↦ (3 : ℂ) * thetaQuotient 2 x y τ z
  have hq_ne : thetaQuotient 2 x y τ (1 / 8) ≠ 0 := by
    rw [thetaQuotient_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
    · simpa [x, τ] using translatedJacobiTheta_I_one_eighth_ne_zero (a := 0) (Or.inl rfl)
    · simpa [x, τ] using
        translatedJacobiTheta_I_one_eighth_ne_zero (a := 1 / 2) (Or.inr (Or.inl rfl))
    · simpa [y, τ] using
        translatedJacobiTheta_I_one_eighth_ne_zero (a := 1 / 4) (Or.inr (Or.inr rfl))
    · simpa [y, τ] using
        translatedJacobiTheta_I_one_eighth_ne_zero (a := 1 / 4) (Or.inr (Or.inr rfl))
  have hcond : ∃ k : ℤ, ∑ i : Fin 2, x i - ∑ j : Fin 2, y j = (k : ℂ) := by
    refine ⟨0, ?_⟩
    simp [x, y, Fin.sum_univ_two]
    ring
  have hq_tau : ∀ z : ℂ, thetaQuotient 2 x y τ (z + (τ : ℂ)) = thetaQuotient 2 x y τ z :=
    thetaQuotient_add_tau_of_sum_int 2 x y τ hcond
  refine ⟨hq_ne, hq_tau (1 / 8), ?_, ?_⟩
  · intro z; dsimp only [g]; rw [thetaQuotient_add_one]
  · intro z; dsimp only [g]; rw [hq_tau z]

example :
    let τ : UpperHalfPlane := ⟨_root_.Complex.I, by simp⟩
    let x : Fin 1 → ℂ := ![0]
    let y : Fin 1 → ℂ := ![1 / 2]
    thetaQuotient 1 x y τ (1 / 8) ≠ 0 ∧
      thetaQuotient 1 x y τ ((1 / 8 : ℂ) + (τ : ℂ)) ≠ thetaQuotient 1 x y τ (1 / 8) := by
  let τ : UpperHalfPlane := ⟨_root_.Complex.I, by simp⟩
  let x : Fin 1 → ℂ := ![0]
  let y : Fin 1 → ℂ := ![1 / 2]
  have hq_ne : thetaQuotient 1 x y τ (1 / 8) ≠ 0 := by
    rw [thetaQuotient_apply, Fin.prod_univ_one, Fin.prod_univ_one]
    exact div_ne_zero
      (by simpa [x, τ] using translatedJacobiTheta_I_one_eighth_ne_zero (a := 0) (Or.inl rfl))
      (by simpa [y, τ] using
        translatedJacobiTheta_I_one_eighth_ne_zero (a := 1 / 2) (Or.inr (Or.inl rfl)))
  refine ⟨hq_ne, ?_⟩
  change thetaQuotient 1 x y τ ((1 / 8 : ℂ) + (τ : ℂ)) ≠ thetaQuotient 1 x y τ (1 / 8)
  intro hper
  rw [thetaQuotient_doublyPeriodic_iff 1 x y τ hq_ne] at hper
  obtain ⟨k, hk⟩ := hper
  simp only [x, y, Fin.sum_univ_one, Matrix.cons_val_zero] at hk
  have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hre := congrArg _root_.Complex.re hk
  simp only [_root_.Complex.sub_re, _root_.Complex.zero_re, hhalf_re, _root_.Complex.intCast_re]
    at hre
  have h1 : (-1 : ℝ) < (k : ℝ) := by linarith
  have h2 : (k : ℝ) < 0 := by linarith
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < (0 : ℤ) := by exact_mod_cast h2
  omega

end

end Complex

end PaperLib
