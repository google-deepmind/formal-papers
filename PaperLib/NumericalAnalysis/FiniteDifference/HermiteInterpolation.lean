module

public import PaperLib.Analysis.Spectral.HermiteCalculus.Interpolation
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbalanced Two-Set Hermite Polynomial Interpolation and Integer Stencil Derivatives

This module develops unbalanced (two-set) univariate Hermite polynomial interpolation over `ℝ`
together with explicit closed-form second-derivative formulas at the origin on integer grid
stencils:

1. **Unbalanced two-set Hermite interpolation**: given an injective node map `x : ι → ℝ` and
   nested finite index sets `S₂ ⊆ S₁`, uniqueness `eq_of_unbalancedHermite_eval_eq` for
   polynomials of degree strictly less than `S₁.card + S₂.card`, fundamental value polynomials
   `unbalancedHermiteFirst`, fundamental derivative polynomials `unbalancedHermiteSecond`, degree
   bounds, all Kronecker-delta conditions for nodal values on `S₁` and nodal first derivatives on
   `S₂`, the polynomial reproduction identity `unbalancedHermite_interp_eq`, the partition of
   unity `sum_unbalancedHermiteFirst_eq_one`, and the bridge
   `hermiteInterpolant_eq_sum_unbalancedHermite` to `PaperLib.Polynomial.hermiteInterpolant`.
2. **Grid stencil binomial ratios, harmonic differences, and second derivatives at zero**:
   `stencilBinomRatio`, `stencilHarmonicDiff`, and exact closed-form evaluations of
   `(unbalancedHermiteSecond Int.cast S₁ S₂ k).derivative.derivative.eval 0` and
   `(unbalancedHermiteFirst Int.cast S₁ S₂ k).derivative.derivative.eval 0` on nested integer
   intervals `S₁ = Finset.Icc (-(l : ℤ)) r` and `S₂ = Finset.Icc (-(l' : ℤ)) r'` (`l' ≤ l`,
   `r' ≤ r`).

## Main declarations

* `NumericalAnalysis.eq_of_unbalancedHermite_eval_eq`,
  `NumericalAnalysis.unbalancedHermiteFirst`,
  `NumericalAnalysis.unbalancedHermiteSecond`,
  `NumericalAnalysis.natDegree_unbalancedHermiteFirst_lt`,
  `NumericalAnalysis.natDegree_unbalancedHermiteSecond_lt`,
  `NumericalAnalysis.unbalancedHermite_interp_eq`,
  `NumericalAnalysis.sum_unbalancedHermiteFirst_eq_one`,
  `NumericalAnalysis.hermiteInterpolant_eq_sum_unbalancedHermite`.
* `NumericalAnalysis.stencilBinomRatio`,
  `NumericalAnalysis.stencilHarmonicDiff`,
  `NumericalAnalysis.secondDeriv_eval_zero_unbalancedHermiteSecond_zero`,
  `NumericalAnalysis.secondDeriv_eval_zero_unbalancedHermiteSecond_ne`,
  `NumericalAnalysis.secondDeriv_eval_zero_unbalancedHermiteFirst_ne`,
  `NumericalAnalysis.secondDeriv_eval_zero_unbalancedHermiteFirst_neg_left`,
  `NumericalAnalysis.secondDeriv_eval_zero_unbalancedHermiteFirst_right`.

## References

* Xianyi Zeng, *On the Stability Barrier of Hermite Type Discretizations of Advection
  Equations*, arXiv:2505.05792 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Unbalanced Two-Set Hermite Polynomial Interpolation -/

section UnbalancedHermite

private theorem prod_X_sub_C_dvd_of_eval_eq_zero {ι : Type*} {x : ι → ℝ}
    (hx : Function.Injective x) (S : Finset ι) {p : Polynomial ℝ}
    (hp : ∀ i ∈ S, p.eval (x i) = 0) :
    (∏ i ∈ S, (X - C (x i))) ∣ p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨q, rfl⟩ := ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    have hprod_ne : (∏ j ∈ S, (X - C (x j))).eval (x i) ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro j hj
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun hEq ↦ hi (hx hEq ▸ hj)
    have hqi : q.eval (x i) = 0 := by
      have hi_eval := hp i (Finset.mem_insert_self i S)
      rw [eval_mul] at hi_eval
      exact (mul_eq_zero.mp hi_eval).resolve_left hprod_ne
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr hqi
    refine ⟨r, ?_⟩
    rw [Finset.prod_insert hi]
    ring

private theorem monic_prod_X_sub_C {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ S, (X - C (x i))).Monic :=
  monic_prod_of_monic S (fun i ↦ X - C (x i)) fun i _ ↦ monic_X_sub_C (x i)

private theorem natDegree_prod_X_sub_C {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ S, (X - C (x i))).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,
      natDegree_mul' (by simp [(monic_prod_X_sub_C S x).leadingCoeff]),
      natDegree_X_sub_C, ih, Finset.card_insert_of_notMem hi, add_comm]

private theorem natDegree_sum_lt_of_forall {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    {n : ℕ} (hn : 0 < n) (hf : ∀ i ∈ s, (f i).natDegree < n) :
    (∑ i ∈ s, f i).natDegree < n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Uniqueness for unbalanced two-set Hermite interpolation over `ℝ`: if `S₂ ⊆ S₁`, `x : ι → ℝ`
is injective, `p` vanishes on `x '' S₁` and `p.derivative` vanishes on `x '' S₂`, and
`p.natDegree < S₁.card + S₂.card` (or `p = 0`), then `p = 0`. -/
theorem eq_of_unbalancedHermite_eval_eq {ι : Type*} {x : ι → ℝ} (hx : Function.Injective x)
    {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁) {p : Polynomial ℝ}
    (hp : p.natDegree < S₁.card + S₂.card ∨ p = 0)
    (h1 : ∀ i ∈ S₁, p.eval (x i) = 0)
    (h2 : ∀ i ∈ S₂, p.derivative.eval (x i) = 0) :
    p = 0 := by
  classical
  rcases hp with hp_deg | hp0
  · by_contra hp_ne
    obtain ⟨q, hq⟩ := prod_X_sub_C_dvd_of_eval_eq_zero hx S₁ h1
    set L₁ : Polynomial ℝ := ∏ i ∈ S₁, (X - C (x i))
    have hq_eval : ∀ i ∈ S₂, q.eval (x i) = 0 := by
      intro i hi
      have hi1 : i ∈ S₁ := hS hi
      have hL₁_eq : L₁ = (X - C (x i)) * ∏ j ∈ S₁.erase i, (X - C (x j)) :=
        (Finset.mul_prod_erase S₁ (fun j ↦ X - C (x j)) hi1).symm
      have hL₁_eval : L₁.eval (x i) = 0 := by
        rw [hL₁_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
      have hL₁_deriv_ne : L₁.derivative.eval (x i) ≠ 0 := by
        rw [hL₁_eq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
          eval_prod, Finset.prod_ne_zero_iff]
        intro j hj
        simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
        exact fun hEq ↦ (Finset.mem_erase.mp hj).1 (hx hEq.symm)
      have hp_deriv := h2 i hi
      rw [hq, derivative_mul, eval_add, eval_mul, eval_mul] at hp_deriv
      rw [hL₁_eval, zero_mul, add_zero] at hp_deriv
      exact (mul_eq_zero.mp hp_deriv).resolve_left hL₁_deriv_ne
    obtain ⟨r, hr⟩ := prod_X_sub_C_dvd_of_eval_eq_zero hx S₂ hq_eval
    set L₂ : Polynomial ℝ := ∏ i ∈ S₂, (X - C (x i))
    have hdeg_le : (L₁ * L₂).natDegree ≤ p.natDegree := by
      refine natDegree_le_of_dvd ⟨r, ?_⟩ hp_ne
      rw [hq, hr, mul_assoc]
    have hdeg12 : (L₁ * L₂).natDegree = S₁.card + S₂.card := by
      rw [natDegree_mul (monic_prod_X_sub_C S₁ x).ne_zero (monic_prod_X_sub_C S₂ x).ne_zero,
        natDegree_prod_X_sub_C, natDegree_prod_X_sub_C]
    omega
  · exact hp0

/-- Fundamental value basis polynomial `H₁(k)` for unbalanced two-set Hermite interpolation on
nested sets `S₂ ⊆ S₁`: equals `1` at `x k`, `0` at `x j` for `j ∈ S₁ \ {k}`, and has zero
derivative at `x j` for all `j ∈ S₂`. -/
noncomputable def unbalancedHermiteFirst {ι : Type*}
    (x : ι → ℝ) (S₁ S₂ : Finset ι) (k : ι) : Polynomial ℝ := by
  classical
  let ℓ₁ := ∏ i ∈ S₁.erase k, (X - C (x i)) / C (x k - x i)
  let ℓ₂ := ∏ i ∈ S₂.erase k, (X - C (x i)) / C (x k - x i)
  let L₂ := ∏ i ∈ S₂, (X - C (x i))
  exact
    if k ∈ S₂ then
      (1 - C (ℓ₁.derivative.eval (x k) + ℓ₂.derivative.eval (x k)) * (X - C (x k))) * ℓ₁ * ℓ₂
    else if k ∈ S₁ then
      ℓ₁ * (L₂ / C (L₂.eval (x k)))
    else 0

/-- Definitional unfolding of `NumericalAnalysis.unbalancedHermiteFirst`. -/
theorem unbalancedHermiteFirst_def {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (S₁ S₂ : Finset ι) (k : ι) :
    unbalancedHermiteFirst x S₁ S₂ k =
      let ℓ₁ := ∏ i ∈ S₁.erase k, (X - C (x i)) / C (x k - x i)
      let ℓ₂ := ∏ i ∈ S₂.erase k, (X - C (x i)) / C (x k - x i)
      let L₂ := ∏ i ∈ S₂, (X - C (x i))
      if k ∈ S₂ then
        (1 - C (ℓ₁.derivative.eval (x k) + ℓ₂.derivative.eval (x k)) * (X - C (x k))) * ℓ₁ * ℓ₂
      else if k ∈ S₁ then
        ℓ₁ * (L₂ / C (L₂.eval (x k)))
      else 0 := by
  unfold unbalancedHermiteFirst
  dsimp only
  congr!

/-- Fundamental derivative basis polynomial `H₂(k)` for unbalanced two-set Hermite interpolation on
nested sets `S₂ ⊆ S₁`: vanishes on `x '' S₁` and has derivative `δ_{j,k}` at `x j` for
`j ∈ S₂`. -/
noncomputable def unbalancedHermiteSecond {ι : Type*}
    (x : ι → ℝ) (S₁ S₂ : Finset ι) (k : ι) : Polynomial ℝ := by
  classical
  exact
    if k ∈ S₂ then
      (X - C (x k)) * (∏ i ∈ S₁.erase k, (X - C (x i)) / C (x k - x i)) *
        (∏ i ∈ S₂.erase k, (X - C (x i)) / C (x k - x i))
    else 0

/-- Definitional unfolding of `NumericalAnalysis.unbalancedHermiteSecond`. -/
theorem unbalancedHermiteSecond_def {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (S₁ S₂ : Finset ι) (k : ι) :
    unbalancedHermiteSecond x S₁ S₂ k =
      if k ∈ S₂ then
        (X - C (x k)) * (∏ i ∈ S₁.erase k, (X - C (x i)) / C (x k - x i)) *
          (∏ i ∈ S₂.erase k, (X - C (x i)) / C (x k - x i))
      else 0 := by
  unfold unbalancedHermiteSecond
  congr!

@[simp]
theorem unbalancedHermiteFirst_notMem {ι : Type*}
    (x : ι → ℝ) {S₁ S₂ : Finset ι} {k : ι} (hk1 : k ∉ S₁) (hk2 : k ∉ S₂) :
    unbalancedHermiteFirst x S₁ S₂ k = 0 := by
  classical
  rw [unbalancedHermiteFirst_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]

@[simp]
theorem unbalancedHermiteSecond_notMem {ι : Type*}
    (x : ι → ℝ) (S₁ : Finset ι) {S₂ : Finset ι} {k : ι} (hk2 : k ∉ S₂) :
    unbalancedHermiteSecond x S₁ S₂ k = 0 := by
  classical
  rw [unbalancedHermiteSecond_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)]

private theorem lagrangeProd_eq_basis {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (S : Finset ι) (k : ι) :
    (∏ i ∈ S.erase k, (X - C (x i)) / C (x k - x i)) = Lagrange.basis S x k := by
  rw [Lagrange.basis]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.div_C, mul_comm]

private theorem natDegree_lagrangeProd_le {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (S : Finset ι) (k : ι) :
    (∏ i ∈ S.erase k, (X - C (x i)) / C (x k - x i)).natDegree ≤ (S.erase k).card := by
  refine (natDegree_prod_le _ _).trans ?_
  have hterm : ∀ i ∈ S.erase k, ((X - C (x i)) / C (x k - x i)).natDegree ≤ 1 := fun i _ ↦ by
    rw [Polynomial.div_C]
    exact (natDegree_mul_C_le _ _).trans (by simp)
  exact (Finset.sum_le_sum hterm).trans (by simp)

/-- Degree bound `natDegree < S₁.card + S₂.card` for `unbalancedHermiteFirst`. -/
theorem natDegree_unbalancedHermiteFirst_lt {ι : Type*}
    {x : ι → ℝ} {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁) (hS₁ : S₁.Nonempty) (k : ι) :
    (unbalancedHermiteFirst x S₁ S₂ k).natDegree < S₁.card + S₂.card := by
  classical
  rw [unbalancedHermiteFirst_def]
  split_ifs with hk2 hk1
  · have h1 : (S₁.erase k).card = S₁.card - 1 := Finset.card_erase_of_mem (hS hk2)
    have h2 : (S₂.erase k).card = S₂.card - 1 := Finset.card_erase_of_mem hk2
    have hpos1 : 1 ≤ S₁.card := Finset.one_le_card.mpr hS₁
    have hpos2 : 1 ≤ S₂.card := Finset.one_le_card.mpr ⟨k, hk2⟩
    have hd_lin :
        ((1 : Polynomial ℝ) -
          C ((∏ i ∈ S₁.erase k, (X - C (x i)) / C (x k - x i)).derivative.eval (x k) +
          (∏ i ∈ S₂.erase k, (X - C (x i)) / C (x k - x i)).derivative.eval (x k)) *
          (X - C (x k))).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
    have hd1 := (natDegree_lagrangeProd_le x S₁ k).trans h1.le
    have hd2 := (natDegree_lagrangeProd_le x S₂ k).trans h2.le
    exact (natDegree_mul_le).trans_lt
      (lt_of_le_of_lt (add_le_add ((natDegree_mul_le).trans (add_le_add hd_lin hd1)) hd2)
        (by omega))
  · have h1 : (S₁.erase k).card = S₁.card - 1 := Finset.card_erase_of_mem hk1
    have hpos1 : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨k, hk1⟩
    have hd1 := (natDegree_lagrangeProd_le x S₁ k).trans h1.le
    have hd2 : ((∏ i ∈ S₂, (X - C (x i))) /
        C ((∏ i ∈ S₂, (X - C (x i))).eval (x k))).natDegree ≤ S₂.card := by
      rw [Polynomial.div_C]
      exact (natDegree_mul_C_le _ _).trans (natDegree_prod_X_sub_C S₂ x).le
    exact (natDegree_mul_le).trans_lt (lt_of_le_of_lt (add_le_add hd1 hd2) (by omega))
  · simp [Finset.Nonempty.card_pos hS₁]

/-- Degree bound `natDegree < S₁.card + S₂.card` for `unbalancedHermiteSecond`. -/
theorem natDegree_unbalancedHermiteSecond_lt {ι : Type*}
    {x : ι → ℝ} {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁) (hS₁ : S₁.Nonempty) (k : ι) :
    (unbalancedHermiteSecond x S₁ S₂ k).natDegree < S₁.card + S₂.card := by
  classical
  rw [unbalancedHermiteSecond_def]
  split_ifs with hk2
  · have h1 : (S₁.erase k).card = S₁.card - 1 := Finset.card_erase_of_mem (hS hk2)
    have h2 : (S₂.erase k).card = S₂.card - 1 := Finset.card_erase_of_mem hk2
    have hpos1 : 1 ≤ S₁.card := Finset.one_le_card.mpr hS₁
    have hpos2 : 1 ≤ S₂.card := Finset.one_le_card.mpr ⟨k, hk2⟩
    have hd_lin : (X - C (x k)).natDegree ≤ 1 := (natDegree_X_sub_C _).le
    have hd1 := (natDegree_lagrangeProd_le x S₁ k).trans h1.le
    have hd2 := (natDegree_lagrangeProd_le x S₂ k).trans h2.le
    exact (natDegree_mul_le).trans_lt
      (lt_of_le_of_lt (add_le_add ((natDegree_mul_le).trans (add_le_add hd_lin hd1)) hd2)
        (by omega))
  · simp [Finset.Nonempty.card_pos hS₁]

/-- Evaluation of `unbalancedHermiteFirst x S₁ S₂ k` at `x j` for `j ∈ S₁` equals `δ_{k, j}`. -/
theorem eval_unbalancedHermiteFirst {ι : Type*} [DecidableEq ι]
    {x : ι → ℝ} (hx : Function.Injective x) {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁)
    (k : ι) {j : ι} (hj : j ∈ S₁) :
    (unbalancedHermiteFirst x S₁ S₂ k).eval (x j) = if k = j then 1 else 0 := by
  rw [unbalancedHermiteFirst_def]
  simp only [lagrangeProd_eq_basis]
  by_cases hk2 : k ∈ S₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h)]
    by_cases hkj : k = j
    · subst hkj
      simp [Lagrange.eval_basis_self hx.injOn (hS hk2), Lagrange.eval_basis_self hx.injOn hk2]
    · simp [hkj, Lagrange.eval_basis_of_ne hkj hj]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)]
    by_cases hkj : k = j
    · subst hkj
      by_cases hk1 : k ∈ S₁
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
        have hL₂_ne : (∏ i ∈ S₂, (x k - x i)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro i hi
          exact sub_ne_zero.mpr fun hEq ↦ hk2 (hx hEq ▸ hi)
        rw [Polynomial.div_C]
        simp only [↓reduceIte, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
          Lagrange.eval_basis_self hx.injOn hk1, one_mul]
        exact mul_inv_cancel₀ hL₂_ne
      · exact absurd hj hk1
    · by_cases hk1 : k ∈ S₁
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
        simp [hkj, Lagrange.eval_basis_of_ne hkj hj]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), eval_zero]
        simp [hkj]

/-- Evaluation of `(unbalancedHermiteFirst x S₁ S₂ k).derivative` at `x j` vanishes for all
`j ∈ S₂`. -/
theorem eval_derivative_unbalancedHermiteFirst {ι : Type*}
    {x : ι → ℝ} (hx : Function.Injective x) {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁)
    (k : ι) {j : ι} (hj : j ∈ S₂) :
    (unbalancedHermiteFirst x S₁ S₂ k).derivative.eval (x j) = 0 := by
  classical
  rw [unbalancedHermiteFirst_def]
  simp only [lagrangeProd_eq_basis]
  split_ifs with hk2 hk1
  · set ℓ₁ := Lagrange.basis S₁ x k
    set ℓ₂ := Lagrange.basis S₂ x k
    set c := ℓ₁.derivative.eval (x k) + ℓ₂.derivative.eval (x k)
    have hderiv :
        ((1 - C c * (X - C (x k))) * ℓ₁ * ℓ₂).derivative =
          (-C c * ℓ₁ * ℓ₂) +
            (1 - C c * (X - C (x k))) * (ℓ₁.derivative * ℓ₂ + ℓ₁ * ℓ₂.derivative) := by
      rw [derivative_mul, derivative_mul, derivative_sub, derivative_one, zero_sub,
        derivative_C_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
      ring
    rw [hderiv]
    by_cases hkj : k = j
    · subst hkj
      have h1 : ℓ₁.eval (x k) = 1 := Lagrange.eval_basis_self hx.injOn (hS hk2)
      have h2 : ℓ₂.eval (x k) = 1 := Lagrange.eval_basis_self hx.injOn hk2
      simp [c, h1, h2]
    · have h1 : ℓ₁.eval (x j) = 0 := Lagrange.eval_basis_of_ne hkj (hS hj)
      have h2 : ℓ₂.eval (x j) = 0 := Lagrange.eval_basis_of_ne hkj hj
      simp [h1, h2]
  · set ℓ₁ := Lagrange.basis S₁ x k
    set L₂ : Polynomial ℝ := ∏ i ∈ S₂, (X - C (x i))
    have hkj : k ≠ j := fun hEq ↦ hk2 (hEq ▸ hj)
    have h1 : ℓ₁.eval (x j) = 0 := Lagrange.eval_basis_of_ne hkj (hS hj)
    have hL₂_eq : L₂ = (X - C (x j)) * ∏ i ∈ S₂.erase j, (X - C (x i)) :=
      (Finset.mul_prod_erase S₂ (fun i ↦ X - C (x i)) hj).symm
    have h2 : L₂.eval (x j) = 0 := by
      rw [hL₂_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    rw [Polynomial.div_C, ← mul_assoc, derivative_mul, derivative_C, mul_zero, add_zero,
      derivative_mul]
    simp [h1, h2]
  · simp

/-- Evaluation of `unbalancedHermiteSecond x S₁ S₂ k` at `x j` vanishes for all `j ∈ S₁`. -/
theorem eval_unbalancedHermiteSecond {ι : Type*}
    (x : ι → ℝ) {S₁ S₂ : Finset ι} (k : ι) {j : ι} (hj : j ∈ S₁) :
    (unbalancedHermiteSecond x S₁ S₂ k).eval (x j) = 0 := by
  classical
  rw [unbalancedHermiteSecond_def]
  simp only [lagrangeProd_eq_basis]
  split_ifs with hk2
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp [Lagrange.eval_basis_of_ne hkj hj]
  · simp

/-- Evaluation of `(unbalancedHermiteSecond x S₁ S₂ k).derivative` at `x j` for `j ∈ S₂` equals
`δ_{k, j}`. -/
theorem eval_derivative_unbalancedHermiteSecond {ι : Type*} [DecidableEq ι]
    {x : ι → ℝ} (hx : Function.Injective x) {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁)
    (k : ι) {j : ι} (hj : j ∈ S₂) :
    (unbalancedHermiteSecond x S₁ S₂ k).derivative.eval (x j) = if k = j then 1 else 0 := by
  rw [unbalancedHermiteSecond_def]
  simp only [lagrangeProd_eq_basis]
  by_cases hk2 : k ∈ S₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h)]
    set ℓ₁ := Lagrange.basis S₁ x k
    set ℓ₂ := Lagrange.basis S₂ x k
    have hderiv :
        ((X - C (x k)) * ℓ₁ * ℓ₂).derivative =
          ℓ₁ * ℓ₂ + (X - C (x k)) * (ℓ₁.derivative * ℓ₂ + ℓ₁ * ℓ₂.derivative) := by
      rw [derivative_mul, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul]
      ring
    rw [hderiv]
    by_cases hkj : k = j
    · subst hkj
      have h1 : ℓ₁.eval (x k) = 1 := Lagrange.eval_basis_self hx.injOn (hS hk2)
      have h2 : ℓ₂.eval (x k) = 1 := Lagrange.eval_basis_self hx.injOn hk2
      simp [h1, h2]
    · have h1 : ℓ₁.eval (x j) = 0 := Lagrange.eval_basis_of_ne hkj (hS hj)
      have h2 : ℓ₂.eval (x j) = 0 := Lagrange.eval_basis_of_ne hkj hj
      simp [hkj, h1, h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)]
    have hkj : k ≠ j := fun hEq ↦ hk2 (hEq ▸ hj)
    simp [hkj]

/-- Unbalanced two-set Hermite polynomial reproduction: every polynomial `p` with
`p.natDegree < S₁.card + S₂.card` (or `p = 0`) equals the linear combination of
`unbalancedHermiteFirst x S₁ S₂ k` (`k ∈ S₁`) and `unbalancedHermiteSecond x S₁ S₂ k` (`k ∈ S₂`)
weighted by `p.eval (x k)` and `p.derivative.eval (x k)`. -/
theorem unbalancedHermite_interp_eq {ι : Type*}
    {x : ι → ℝ} (hx : Function.Injective x) {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁)
    {p : Polynomial ℝ} (hp : p.natDegree < S₁.card + S₂.card ∨ p = 0) :
    p = ∑ k ∈ S₁, C (p.eval (x k)) * unbalancedHermiteFirst x S₁ S₂ k +
      ∑ k ∈ S₂, C (p.derivative.eval (x k)) * unbalancedHermiteSecond x S₁ S₂ k := by
  classical
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁
  · have hS₂ : S₂ = ∅ := Finset.subset_empty.mp hS
    subst hS₂
    rcases hp with hp_deg | rfl
    · simp at hp_deg
    · simp
  · set H : Polynomial ℝ :=
      ∑ k ∈ S₁, C (p.eval (x k)) * unbalancedHermiteFirst x S₁ S₂ k +
        ∑ k ∈ S₂, C (p.derivative.eval (x k)) * unbalancedHermiteSecond x S₁ S₂ k
    have hcard_pos : 0 < S₁.card + S₂.card := Nat.add_pos_left (Finset.Nonempty.card_pos hS₁) _
    have hH_deg : H.natDegree < S₁.card + S₂.card := by
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine natDegree_sum_lt_of_forall S₁ _ hcard_pos fun k _ ↦ ?_
        exact (natDegree_C_mul_le _ _).trans_lt (natDegree_unbalancedHermiteFirst_lt hS hS₁ k)
      · refine natDegree_sum_lt_of_forall S₂ _ hcard_pos fun k _ ↦ ?_
        exact (natDegree_C_mul_le _ _).trans_lt (natDegree_unbalancedHermiteSecond_lt hS hS₁ k)
    have hsub_deg : (p - H).natDegree < S₁.card + S₂.card ∨ p - H = 0 := by
      rcases hp with hp_deg | rfl
      · exact Or.inl ((natDegree_sub_le _ _).trans_lt (max_lt hp_deg hH_deg))
      · rw [zero_sub, natDegree_neg]
        exact Or.inl hH_deg
    rw [← sub_eq_zero]
    refine eq_of_unbalancedHermite_eval_eq hx hS hsub_deg (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [eval_sub, sub_eq_zero]
      simp only [H, eval_add, eval_finsetSum, eval_mul, eval_C,
        eval_unbalancedHermiteFirst hx hS _ hj, eval_unbalancedHermiteSecond x _ hj,
        mul_zero, Finset.sum_const_zero, add_zero]
      rw [← Finset.add_sum_erase S₁ _ hj]
      simp only [ite_true, mul_one]
      have hrest : ∑ k ∈ S₁.erase j,
          p.eval (x k) * (if k = j then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          split_ifs with hkj
          · exact absurd hkj (Finset.mem_erase.mp hk).1
          · simp
      rw [hrest, add_zero]
    · rw [derivative_sub, eval_sub, sub_eq_zero]
      simp only [H, derivative_add, derivative_sum, derivative_C_mul, eval_add, eval_finsetSum,
        eval_mul, eval_C, eval_derivative_unbalancedHermiteFirst hx hS _ hj, mul_zero,
        Finset.sum_const_zero, zero_add, eval_derivative_unbalancedHermiteSecond hx hS _ hj]
      rw [← Finset.add_sum_erase S₂ _ hj]
      simp only [ite_true, mul_one]
      have hrest : ∑ k ∈ S₂.erase j,
          p.derivative.eval (x k) * (if k = j then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          split_ifs with hkj
          · exact absurd hkj (Finset.mem_erase.mp hk).1
          · simp
      rw [hrest, add_zero]

/-- Partition of unity for unbalanced two-set Hermite interpolation: when `S₁` is nonempty and
`S₂ ⊆ S₁`, the fundamental value polynomials `unbalancedHermiteFirst x S₁ S₂ k` (`k ∈ S₁`) sum
to `1`. -/
theorem sum_unbalancedHermiteFirst_eq_one {ι : Type*}
    {x : ι → ℝ} (hx : Function.Injective x) {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁)
    (hS₁ : S₁.Nonempty) :
    ∑ k ∈ S₁, unbalancedHermiteFirst x S₁ S₂ k = 1 := by
  have h1 := unbalancedHermite_interp_eq hx hS (p := (1 : Polynomial ℝ))
    (Or.inl (by simp [Finset.Nonempty.card_pos hS₁]))
  simpa using h1.symm

/-- Bridge between `PaperLib.Polynomial.hermiteInterpolant`
(`PaperLib.Analysis.Spectral.HermiteCalculus`) and the unbalanced two-set cardinal basis
expansion in terms of `unbalancedHermiteFirst` and `unbalancedHermiteSecond`. -/
theorem hermiteInterpolant_eq_sum_unbalancedHermite {ι : Type*}
    {x : ι → ℝ} (hx : Function.Injective x) {S₁ S₂ : Finset ι} (hS : S₂ ⊆ S₁)
    (d : ℝ → ℕ → ℝ) :
    PaperLib.Polynomial.hermiteInterpolant
      ((∏ i ∈ S₁, (X - C (x i))) * (∏ i ∈ S₂, (X - C (x i)))) d =
      ∑ k ∈ S₁, C (d (x k) 0) * unbalancedHermiteFirst x S₁ S₂ k +
      ∑ k ∈ S₂, C (d (x k) 1) * unbalancedHermiteSecond x S₁ S₂ k := by
  classical
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁
  · have hS₂ : S₂ = ∅ := Finset.subset_empty.mp hS
    subst hS₂; simp
  · set L₁ : Polynomial ℝ := ∏ i ∈ S₁, (X - C (x i))
    set L₂ : Polynomial ℝ := ∏ i ∈ S₂, (X - C (x i))
    set m : Polynomial ℝ := L₁ * L₂
    have hm_monic : m.Monic := (monic_prod_X_sub_C S₁ x).mul (monic_prod_X_sub_C S₂ x)
    have hm_deg : m.natDegree = S₁.card + S₂.card := by
      rw [natDegree_mul (monic_prod_X_sub_C S₁ x).ne_zero (monic_prod_X_sub_C S₂ x).ne_zero,
        natDegree_prod_X_sub_C, natDegree_prod_X_sub_C]
    have hdeg_pos : 0 < m.natDegree := by
      rw [hm_deg]; exact Nat.add_pos_left (Finset.Nonempty.card_pos hS₁) _
    set p := PaperLib.Polynomial.hermiteInterpolant m d
    have hp_lt : p.natDegree < S₁.card + S₂.card :=
      hm_deg ▸ PaperLib.Polynomial.natDegree_hermiteInterpolant_lt hm_monic hdeg_pos d
    have hp_eq := unbalancedHermite_interp_eq hx hS (p := p) (Or.inl hp_lt)
    rw [hp_eq]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdvd : (X - C (x k)) ^ 1 ∣ m := by
        rw [pow_one]
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hk) L₂
      have hrm : 0 < m.rootMultiplicity (x k) := by
        by_contra! hle
        exact (Polynomial.rootMultiplicity_le_iff hm_monic.ne_zero (x k) 0).mp
          (Nat.le_zero.mpr (Nat.eq_zero_of_le_zero hle)) hdvd
      have hev := PaperLib.Polynomial.eval_iterate_derivative_hermiteInterpolant hm_monic d hrm
      simp only [Function.iterate_zero, id_eq] at hev
      rw [show p = PaperLib.Polynomial.hermiteInterpolant m d from rfl, hev]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdvd : (X - C (x k)) ^ 2 ∣ m := by
        rw [sq]
        exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (hS hk)) (Finset.dvd_prod_of_mem _ hk)
      have hrm : 1 < m.rootMultiplicity (x k) := by
        by_contra! hle
        exact (Polynomial.rootMultiplicity_le_iff hm_monic.ne_zero (x k) 1).mp hle hdvd
      have hev := PaperLib.Polynomial.eval_iterate_derivative_hermiteInterpolant hm_monic d hrm
      simp only [Function.iterate_one] at hev
      rw [show p = PaperLib.Polynomial.hermiteInterpolant m d from rfl, hev]

end UnbalancedHermite

/-! ### 2. Grid Stencil Binomial Ratios, Harmonic Differences, and Second Derivatives at Zero -/

section IntegerStencilDerivatives

/-- Normalized stencil factorial ratio
`(m! * n!) / ((m + k)! * (n - k)!)` for `-m ≤ k ≤ n`, and `0` outside `[-m, n]`. -/
noncomputable def stencilBinomRatio (m n : ℕ) (k : ℤ) : ℝ :=
  if -(m : ℤ) ≤ k ∧ k ≤ (n : ℤ) then
    ((m.factorial * n.factorial : ℕ) : ℝ) /
      (((m + k).toNat.factorial * (n - k).toNat.factorial : ℕ) : ℝ)
  else 0

/-- Definitional unfolding of `NumericalAnalysis.stencilBinomRatio`. -/
theorem stencilBinomRatio_def (m n : ℕ) (k : ℤ) :
    stencilBinomRatio m n k =
      if -(m : ℤ) ≤ k ∧ k ≤ (n : ℤ) then
        ((m.factorial * n.factorial : ℕ) : ℝ) /
          (((m + k).toNat.factorial * (n - k).toNat.factorial : ℕ) : ℝ)
      else 0 := rfl

@[simp, grind =]
theorem stencilBinomRatio_zero (m n : ℕ) : stencilBinomRatio m n 0 = 1 := by
  rw [stencilBinomRatio_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  have h1 : ((m : ℤ) + 0).toNat = m := rfl
  have h2 : ((n : ℤ) - 0).toNat = n := rfl
  rw [h1, h2]
  exact div_self (by positivity)

@[simp]
theorem stencilBinomRatio_eq_zero_of_lt {m n : ℕ} {k : ℤ} (hk : k < -(m : ℤ)) :
    stencilBinomRatio m n k = 0 := by
  rw [stencilBinomRatio_def]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hk))

@[simp]
theorem stencilBinomRatio_eq_zero_of_gt {m n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) :
    stencilBinomRatio m n k = 0 := by
  rw [stencilBinomRatio_def]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hk))

/-- Stencil harmonic number difference `H_{m + k} - H_{n - k}` for `-m ≤ k ≤ n`, and `0`
outside `[-m, n]`. -/
noncomputable def stencilHarmonicDiff (m n : ℕ) (k : ℤ) : ℝ :=
  if -(m : ℤ) ≤ k ∧ k ≤ (n : ℤ) then
    (harmonic (m + k).toNat : ℝ) - (harmonic (n - k).toNat : ℝ)
  else 0

/-- Definitional unfolding of `NumericalAnalysis.stencilHarmonicDiff`. -/
theorem stencilHarmonicDiff_def (m n : ℕ) (k : ℤ) :
    stencilHarmonicDiff m n k =
      if -(m : ℤ) ≤ k ∧ k ≤ (n : ℤ) then
        (harmonic (m + k).toNat : ℝ) - (harmonic (n - k).toNat : ℝ)
      else 0 := rfl

@[simp]
theorem stencilHarmonicDiff_self (m : ℕ) : stencilHarmonicDiff m m 0 = 0 := by
  rw [stencilHarmonicDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  simp

@[simp]
theorem stencilHarmonicDiff_eq_zero_of_lt {m n : ℕ} {k : ℤ} (hk : k < -(m : ℤ)) :
    stencilHarmonicDiff m n k = 0 := by
  rw [stencilHarmonicDiff_def]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hk))

@[simp]
theorem stencilHarmonicDiff_eq_zero_of_gt {m n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) :
    stencilHarmonicDiff m n k = 0 := by
  rw [stencilHarmonicDiff_def]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hk))

private theorem sum_harmonic_range (a : ℕ) :
    ∑ j ∈ Finset.range a, (1 / ((j : ℝ) + 1)) = (harmonic a : ℝ) := by
  simp [harmonic]

private theorem sum_sub_inv_Ico_left (m : ℕ) (k : ℤ) (hk : -(m : ℤ) ≤ k) :
    ∑ i ∈ Finset.Ico (-(m : ℤ)) k, (1 / ((k : ℝ) - (i : ℝ))) =
      (harmonic (m + k).toNat : ℝ) := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (m : ℤ) + k)
  have ha_nat : (m + k).toNat = a := by omega
  rw [ha_nat, ← sum_harmonic_range a]
  refine (Finset.sum_nbij (fun j : ℕ ↦ k - 1 - (j : ℤ))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp only [Finset.mem_range] at hj
    exact Finset.mem_Ico.mpr (by omega)
  · dsimp at hEq; omega
  · simp only [Finset.mem_coe, Finset.mem_Ico] at hi
    refine ⟨(k - 1 - i).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp; omega
  · push_cast
    ring

private theorem sum_sub_inv_Icc_right (n : ℕ) (k : ℤ) (hk : k ≤ (n : ℤ)) :
    ∑ i ∈ Finset.Icc (k + 1) (n : ℤ), (1 / ((k : ℝ) - (i : ℝ))) =
      -(harmonic (n - k).toNat : ℝ) := by
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n : ℤ) - k)
  have hb_nat : (n - k).toNat = b := by omega
  rw [hb_nat, ← sum_harmonic_range b, ← Finset.sum_neg_distrib]
  refine (Finset.sum_nbij (fun j : ℕ ↦ k + 1 + (j : ℤ))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp only [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr (by omega)
  · dsimp at hEq; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    refine ⟨(i - k - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp; omega
  · push_cast
    have hden : (k : ℝ) - ((k : ℝ) + 1 + (j : ℝ)) = -((j : ℝ) + 1) := by ring
    rw [hden, div_neg]

private theorem derivative_prod_eval {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℝ) (a : ℝ) :
    (∏ i ∈ s, f i).derivative.eval a =
      ∑ i ∈ s, (f i).derivative.eval a * ∏ j ∈ s.erase i, (f j).eval a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, derivative_mul, eval_add, eval_mul, eval_mul, eval_prod, ih,
      Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := fun hEq ↦ hi (hEq ▸ hj)
    have hi_erase : i ∉ s.erase j := fun h ↦ hi (Finset.erase_subset j s h)
    rw [Finset.erase_insert_of_ne hij, Finset.prod_insert hi_erase]
    ring

private theorem intLagrange_eval_zero (m n : ℕ) {k : ℤ}
    (hmk : -(m : ℤ) ≤ k) (hkn : k ≤ (n : ℤ)) :
    (∏ i ∈ (Finset.Icc (-(m : ℤ)) n).erase k,
      (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))).eval 0 =
      if k = 0 then 1 else 0 := by
  rw [eval_prod]
  split_ifs with hk0
  · subst hk0
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi0 : (i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_erase.mp hi).1
    rw [Polynomial.div_C]
    simp only [Int.cast_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub]
    exact mul_inv_cancel₀ (neg_ne_zero.mpr hi0)
  · refine Finset.prod_eq_zero (Finset.mem_erase.mpr
      ⟨Ne.symm hk0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) ?_
    rw [Polynomial.div_C]
    simp

private theorem intLagrange_derivative_eval_self (m n : ℕ) {k : ℤ}
    (hmk : -(m : ℤ) ≤ k) (hkn : k ≤ (n : ℤ)) :
    (∏ i ∈ (Finset.Icc (-(m : ℤ)) n).erase k,
      (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))).derivative.eval (k : ℝ) =
      stencilHarmonicDiff m n k := by
  rw [derivative_prod_eval]
  have hterm : ∀ i ∈ (Finset.Icc (-(m : ℤ)) n).erase k,
      ((X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))).derivative.eval (k : ℝ) *
        ∏ j ∈ ((Finset.Icc (-(m : ℤ)) n).erase k).erase i,
          ((X - C (j : ℝ)) / C ((k : ℝ) - (j : ℝ))).eval (k : ℝ) =
      1 / ((k : ℝ) - (i : ℝ)) := by
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hki : (k : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik.symm)
    have hprod1 :
        ∏ j ∈ ((Finset.Icc (-(m : ℤ)) n).erase k).erase i,
          ((X - C (j : ℝ)) / C ((k : ℝ) - (j : ℝ))).eval (k : ℝ) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hkj : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.symm)
      rw [Polynomial.div_C]
      simp [mul_inv_cancel₀ hkj]
    have hd : ((X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))).derivative =
        C ((k : ℝ) - (i : ℝ))⁻¹ := by
      rw [Polynomial.div_C, derivative_mul, derivative_C, mul_zero, add_zero,
        derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hprod1, mul_one, hd, eval_C, one_div]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : (Finset.Icc (-(m : ℤ)) n).erase k =
      Finset.Ico (-(m : ℤ)) k ∪ Finset.Icc (k + 1) (n : ℤ) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico (-(m : ℤ)) k) (Finset.Icc (k + 1) (n : ℤ)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
      omega
  rw [hsplit, Finset.sum_union hdisj, sum_sub_inv_Ico_left m k hmk, sum_sub_inv_Icc_right n k hkn,
    stencilHarmonicDiff_def]
  split_ifs with h
  · ring
  · exact absurd ⟨hmk, hkn⟩ h

private theorem prod_range_succ_cast (a : ℕ) :
    ∏ j ∈ Finset.range a, ((j : ℝ) + 1) = (a.factorial : ℝ) := by
  induction a with
  | zero => simp
  | @succ a ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem prod_neg_cast_Ico_left (m : ℕ) :
    ∏ i ∈ Finset.Ico (-(m : ℤ)) 0, -(i : ℝ) = (m.factorial : ℝ) := by
  rw [← prod_range_succ_cast m]
  refine (Finset.prod_nbij (fun j : ℕ ↦ -1 - (j : ℤ))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp only [Finset.mem_range] at hj
    exact Finset.mem_Ico.mpr (by omega)
  · dsimp at hEq; omega
  · simp only [Finset.mem_coe, Finset.mem_Ico] at hi
    refine ⟨(-1 - i).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp; omega
  · push_cast; ring

private theorem prod_neg_cast_Icc_right (n : ℕ) :
    ∏ i ∈ Finset.Icc (1 : ℤ) n, -(i : ℝ) = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
  have h1 : ∏ i ∈ Finset.Icc (1 : ℤ) n, -(i : ℝ) =
      ∏ i ∈ Finset.Icc (1 : ℤ) n, ((-1 : ℝ) * (i : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : (Finset.Icc (1 : ℤ) n).card = n := by
    rw [Int.card_Icc]
    omega
  rw [hcard]
  congr 1
  rw [← prod_range_succ_cast n]
  refine (Finset.prod_nbij (fun j : ℕ ↦ (j : ℤ) + 1)
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp only [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr (by omega)
  · dsimp at hEq; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    refine ⟨(i - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp; omega
  · push_cast; rfl

private theorem prod_sub_cast_Ico_left (m : ℕ) (k : ℤ) (hk : -(m : ℤ) ≤ k) :
    ∏ i ∈ Finset.Ico (-(m : ℤ)) k, ((k : ℝ) - (i : ℝ)) =
      ((m + k).toNat.factorial : ℝ) := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (m : ℤ) + k)
  have ha_nat : (m + k).toNat = a := by omega
  rw [ha_nat, ← prod_range_succ_cast a]
  refine (Finset.prod_nbij (fun j : ℕ ↦ k - 1 - (j : ℤ))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp only [Finset.mem_range] at hj
    exact Finset.mem_Ico.mpr (by omega)
  · dsimp at hEq; omega
  · simp only [Finset.mem_coe, Finset.mem_Ico] at hi
    refine ⟨(k - 1 - i).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp; omega
  · push_cast; ring

private theorem prod_sub_cast_Icc_right (n : ℕ) (k : ℤ) (hk : k ≤ (n : ℤ)) :
    ∏ i ∈ Finset.Icc (k + 1) (n : ℤ), ((k : ℝ) - (i : ℝ)) =
      (-1 : ℝ) ^ (n - k).toNat * ((n - k).toNat.factorial : ℝ) := by
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n : ℤ) - k)
  have hb_nat : (n - k).toNat = b := by omega
  rw [hb_nat]
  have h1 : ∏ i ∈ Finset.Icc (k + 1) (n : ℤ), ((k : ℝ) - (i : ℝ)) =
      ∏ i ∈ Finset.Icc (k + 1) (n : ℤ), ((-1 : ℝ) * ((i : ℝ) - (k : ℝ))) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : (Finset.Icc (k + 1) (n : ℤ)).card = b := by
    rw [Int.card_Icc]
    omega
  rw [hcard]
  congr 1
  rw [← prod_range_succ_cast b]
  refine (Finset.prod_nbij (fun j : ℕ ↦ k + 1 + (j : ℤ))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)).symm
  · simp only [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr (by omega)
  · dsimp at hEq; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    refine ⟨(i - k - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp; omega
  · push_cast; ring

private theorem neg_one_pow_natAbs_eq (m n : ℕ) {k : ℤ}
    (hmk : -(m : ℤ) ≤ k) (hkn : k ≤ (n : ℤ)) :
    (-1 : ℝ) ^ n / (-1 : ℝ) ^ (n - k).toNat = (-1 : ℝ) ^ k.natAbs := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (m : ℤ) + k)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n : ℤ) - k)
  have hb_nat : (n - k).toNat = b := by omega
  rw [hb_nat]
  have hsq : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hdiv : (-1 : ℝ) ^ n / (-1 : ℝ) ^ b = (-1 : ℝ) ^ (n + b) := by
    rw [div_eq_iff (pow_ne_zero b (by norm_num)), pow_add, mul_assoc, hsq, mul_one]
  rw [hdiv, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k.natAbs)]
  have hmod : (n + b) % 2 = k.natAbs % 2 := by omega
  rw [hmod]

private theorem intLagrange_derivative_eval_zero_ne (m n : ℕ) {k : ℤ}
    (hmk : -(m : ℤ) ≤ k) (hkn : k ≤ (n : ℤ)) (hk0 : k ≠ 0) :
    (∏ i ∈ (Finset.Icc (-(m : ℤ)) n).erase k,
      (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))).derivative.eval 0 =
      -((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio m n k := by
  set S : Finset ℤ := Finset.Icc (-(m : ℤ)) n
  rw [derivative_prod_eval]
  have h0_mem : (0 : ℤ) ∈ S.erase k :=
    Finset.mem_erase.mpr ⟨Ne.symm hk0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [Finset.sum_eq_single (0 : ℤ) (fun i hi hi0 ↦ ?_) (fun h ↦ absurd h0_mem h)]
  · have hd0 : ((X - C ((0 : ℤ) : ℝ)) / C ((k : ℝ) - ((0 : ℤ) : ℝ))).derivative.eval 0 =
        1 / (k : ℝ) := by
      have hd : ((X - C ((0 : ℤ) : ℝ)) / C ((k : ℝ) - ((0 : ℤ) : ℝ))).derivative =
          C (k : ℝ)⁻¹ := by
        rw [Polynomial.div_C, derivative_mul, derivative_C, mul_zero, add_zero,
          derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
        simp
      rw [hd, eval_C, one_div]
    have herase_comm : (S.erase k).erase 0 = (S.erase 0).erase k := by
      ext x; simp only [Finset.mem_erase]; tauto
    have hprod_split :
        ∏ j ∈ (S.erase k).erase 0,
          (((X - C (j : ℝ)) / C ((k : ℝ) - (j : ℝ))).eval 0) =
        (∏ j ∈ (S.erase 0).erase k, -(j : ℝ)) /
          (∏ j ∈ (S.erase k).erase 0, ((k : ℝ) - (j : ℝ))) := by
      have hterm_eq : ∀ j ∈ (S.erase k).erase 0,
          ((X - C (j : ℝ)) / C ((k : ℝ) - (j : ℝ))).eval 0 = -(j : ℝ) / ((k : ℝ) - (j : ℝ)) := by
        intro j _
        rw [Polynomial.div_C]
        simp [div_eq_mul_inv]
      rw [Finset.prod_congr rfl hterm_eq, Finset.prod_div_distrib, herase_comm]
    have hS0 : S.erase 0 = Finset.Ico (-(m : ℤ)) 0 ∪ Finset.Icc 1 (n : ℤ) := by
      ext i; simp only [S, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hS0_disj : Disjoint (Finset.Ico (-(m : ℤ)) 0) (Finset.Icc 1 (n : ℤ)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hkS0 : k ∈ S.erase 0 :=
      Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr ⟨hmk, hkn⟩⟩
    have hnum_mul :
        (∏ j ∈ (S.erase 0).erase k, -(j : ℝ)) * (-(k : ℝ)) =
          (-1 : ℝ) ^ n * ((m.factorial * n.factorial : ℕ) : ℝ) := by
      rw [mul_comm, Finset.mul_prod_erase (S.erase 0) (fun j : ℤ ↦ -(j : ℝ)) hkS0,
        hS0, Finset.prod_union hS0_disj, prod_neg_cast_Ico_left m, prod_neg_cast_Icc_right n]
      push_cast; ring
    have hSk : S.erase k = Finset.Ico (-(m : ℤ)) k ∪ Finset.Icc (k + 1) (n : ℤ) := by
      ext i; simp only [S, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hSk_disj : Disjoint (Finset.Ico (-(m : ℤ)) k) (Finset.Icc (k + 1) (n : ℤ)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hden_mul :
        (∏ j ∈ (S.erase k).erase 0, ((k : ℝ) - (j : ℝ))) * (k : ℝ) =
          (-1 : ℝ) ^ (n - k).toNat *
            (((m + k).toNat.factorial * (n - k).toNat.factorial : ℕ) : ℝ) := by
      have h0_sub : (k : ℝ) = (k : ℝ) - ((0 : ℤ) : ℝ) := by simp
      rw [mul_comm]
      conv_lhs => lhs; rw [h0_sub]
      rw [Finset.mul_prod_erase (S.erase k) (fun j : ℤ ↦ (k : ℝ) - (j : ℝ)) h0_mem,
        hSk, Finset.prod_union hSk_disj, prod_sub_cast_Ico_left m k hmk,
        prod_sub_cast_Icc_right n k hkn]
      push_cast; ring
    have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hnum : ∏ j ∈ (S.erase 0).erase k, -(j : ℝ) =
        (-1 : ℝ) ^ n * ((m.factorial * n.factorial : ℕ) : ℝ) / (-(k : ℝ)) :=
      eq_div_of_mul_eq (neg_ne_zero.mpr hk_real) hnum_mul
    have hden : ∏ j ∈ (S.erase k).erase 0, ((k : ℝ) - (j : ℝ)) =
        (-1 : ℝ) ^ (n - k).toNat *
          (((m + k).toNat.factorial * (n - k).toNat.factorial : ℕ) : ℝ) / (k : ℝ) :=
      eq_div_of_mul_eq hk_real hden_mul
    rw [hd0, hprod_split, hnum, hden, stencilBinomRatio_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hmk, hkn⟩ h)]
    have hpow := neg_one_pow_natAbs_eq m n hmk hkn
    have hpow' : (-1 : ℝ) ^ k.natAbs = (-1 : ℝ) ^ n / (-1 : ℝ) ^ (n - k).toNat := hpow.symm
    rw [hpow']
    field_simp [hk_real]
  · have h0_mem' : (0 : ℤ) ∈ (S.erase k).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hi0, h0_mem⟩
    have hzero : ∏ j ∈ (S.erase k).erase i,
        ((X - C (j : ℝ)) / C ((k : ℝ) - (j : ℝ))).eval 0 = 0 :=
      Finset.prod_eq_zero h0_mem' (by rw [Polynomial.div_C]; simp)
    rw [hzero, mul_zero]

private theorem secondDeriv_mul3_eval (A B C_poly : Polynomial ℝ) (a : ℝ) :
    (A * B * C_poly).derivative.derivative.eval a =
      A.derivative.derivative.eval a * B.eval a * C_poly.eval a +
      A.eval a * B.derivative.derivative.eval a * C_poly.eval a +
      A.eval a * B.eval a * C_poly.derivative.derivative.eval a +
      2 * (A.derivative.eval a * B.derivative.eval a * C_poly.eval a +
           A.derivative.eval a * B.eval a * C_poly.derivative.eval a +
           A.eval a * B.derivative.eval a * C_poly.derivative.eval a) := by
  have h1 : (A * B * C_poly).derivative.derivative =
      A.derivative.derivative * B * C_poly + A * B.derivative.derivative * C_poly +
      A * B * C_poly.derivative.derivative +
      (2 : Polynomial ℝ) *
        (A.derivative * B.derivative * C_poly + A.derivative * B * C_poly.derivative +
          A * B.derivative * C_poly.derivative) := by
    simp only [derivative_mul, derivative_add]
    ring
  rw [h1]
  simp only [eval_add, eval_mul, eval_ofNat]

private theorem secondDeriv_mul2_eval (B C_poly : Polynomial ℝ) (a : ℝ) :
    (B * C_poly).derivative.derivative.eval a =
      B.derivative.derivative.eval a * C_poly.eval a +
      2 * B.derivative.eval a * C_poly.derivative.eval a +
      B.eval a * C_poly.derivative.derivative.eval a := by
  have h1 : (B * C_poly).derivative.derivative =
      B.derivative.derivative * C_poly +
      (2 : Polynomial ℝ) * (B.derivative * C_poly.derivative) +
      B * C_poly.derivative.derivative := by
    simp only [derivative_mul, derivative_add]
    ring
  rw [h1]
  simp only [eval_add, eval_mul, eval_ofNat]
  ring

/-- Second derivative at `0` of the central derivative basis polynomial
`unbalancedHermiteSecond Int.cast (Icc (-l) r) (Icc (-l') r') 0`: equals
`2 * (stencilHarmonicDiff l r 0 + stencilHarmonicDiff l' r' 0)`. -/
theorem secondDeriv_eval_zero_unbalancedHermiteSecond_zero (l r l' r' : ℕ) :
    (unbalancedHermiteSecond Int.cast
      (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r') 0).derivative.derivative.eval 0 =
      2 * (stencilHarmonicDiff l r 0 + stencilHarmonicDiff l' r' 0) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(l' : ℤ)) r' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [unbalancedHermiteSecond_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0_mem h)]
  set B := ∏ i ∈ (Finset.Icc (-(l : ℤ)) r).erase 0,
    (X - C (i : ℝ)) / C ((0 : ℝ) - (i : ℝ))
  set D := ∏ i ∈ (Finset.Icc (-(l' : ℤ)) r').erase 0,
    (X - C (i : ℝ)) / C ((0 : ℝ) - (i : ℝ))
  have hB0 : B.eval 0 = 1 := by
    have hB := intLagrange_eval_zero l r (k := 0) (by omega) (by omega)
    rw [Int.cast_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hB
    exact hB
  have hD0 : D.eval 0 = 1 := by
    have hD := intLagrange_eval_zero l' r' (k := 0) (by omega) (by omega)
    rw [Int.cast_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hD
    exact hD
  have hBd0 : B.derivative.eval 0 = stencilHarmonicDiff l r 0 := by
    have h := intLagrange_derivative_eval_self l r (k := 0) (by omega) (by omega)
    rw [Int.cast_zero] at h
    exact h
  have hDd0 : D.derivative.eval 0 = stencilHarmonicDiff l' r' 0 := by
    have h := intLagrange_derivative_eval_self l' r' (k := 0) (by omega) (by omega)
    rw [Int.cast_zero] at h
    exact h
  have hA0 : (X - C ((0 : ℤ) : ℝ)).eval 0 = 0 := by simp
  have hAd0 : (X - C ((0 : ℤ) : ℝ)).derivative.eval 0 = 1 := by simp
  have hAdd0 : (X - C ((0 : ℤ) : ℝ)).derivative.derivative.eval 0 = 0 := by simp
  have hprod_eq :
      ((X - C ((0 : ℤ) : ℝ)) *
        (∏ i ∈ (Finset.Icc (-(l : ℤ)) r).erase 0,
          (X - C (i : ℝ)) / C (((0 : ℤ) : ℝ) - (i : ℝ))) *
        (∏ i ∈ (Finset.Icc (-(l' : ℤ)) r').erase 0,
          (X - C (i : ℝ)) / C (((0 : ℤ) : ℝ) - (i : ℝ)))) =
      (X - C ((0 : ℤ) : ℝ)) * B * D := by
    simp [B, D]
  rw [hprod_eq, secondDeriv_mul3_eval (X - C ((0 : ℤ) : ℝ)) B D 0,
    hA0, hAd0, hAdd0, hB0, hD0, hBd0, hDd0]
  ring

/-- Second derivative at `0` of `unbalancedHermiteSecond Int.cast (Icc (-l) r) (Icc (-l') r') k`
for `k ∈ Icc (-l') r'` with `k ≠ 0` (`l' ≤ l`, `r' ≤ r`): equals
`-(2 / k) * stencilBinomRatio l r k * stencilBinomRatio l' r' k`. -/
theorem secondDeriv_eval_zero_unbalancedHermiteSecond_ne {l r l' r' : ℕ}
    (hl : l' ≤ l) (hr : r' ≤ r) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(l' : ℤ)) r') (hk0 : k ≠ 0) :
    (unbalancedHermiteSecond Int.cast
      (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r') k).derivative.derivative.eval 0 =
      -(2 / (k : ℝ)) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
  have hk' := Finset.mem_Icc.mp hk
  have hlk : -(l : ℤ) ≤ k := by linarith [hk'.1, show (l' : ℤ) ≤ l from Int.ofNat_le.mpr hl]
  have hkr : k ≤ (r : ℤ) := by linarith [hk'.2, show (r' : ℤ) ≤ r from Int.ofNat_le.mpr hr]
  rw [unbalancedHermiteSecond_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  set B := ∏ i ∈ (Finset.Icc (-(l : ℤ)) r).erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))
  set D := ∏ i ∈ (Finset.Icc (-(l' : ℤ)) r').erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))
  have hB0 : B.eval 0 = 0 := by
    have hB := intLagrange_eval_zero l r hlk hkr
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hB
    exact hB
  have hD0 : D.eval 0 = 0 := by
    have hD := intLagrange_eval_zero l' r' hk'.1 hk'.2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hD
    exact hD
  have hBd0 : B.derivative.eval 0 =
      -((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l r k :=
    intLagrange_derivative_eval_zero_ne l r hlk hkr hk0
  have hDd0 : D.derivative.eval 0 =
      -((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l' r' k :=
    intLagrange_derivative_eval_zero_ne l' r' hk'.1 hk'.2 hk0
  rw [secondDeriv_mul3_eval (X - C (k : ℝ)) B D 0, hB0, hD0, hBd0, hDd0]
  have hA0 : (X - C (k : ℝ)).eval 0 = -(k : ℝ) := by simp
  have hAd0 : (X - C (k : ℝ)).derivative.eval 0 = 1 := by simp
  have hAdd0 : (X - C (k : ℝ)).derivative.derivative.eval 0 = 0 := by simp
  rw [hA0, hAd0, hAdd0]
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hsq : ((-1 : ℝ) ^ k.natAbs) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  calc
    0 * 0 * 0 + -(k : ℝ) * B.derivative.derivative.eval 0 * 0 +
        -(k : ℝ) * 0 * D.derivative.derivative.eval 0 +
        2 * (1 * (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l r k) * 0 +
          1 * 0 * (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l' r' k) +
          -(k : ℝ) * (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l r k) *
            (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l' r' k))
        = -(2 / (k : ℝ)) * (((-1 : ℝ) ^ k.natAbs) ^ 2) *
            stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
          field_simp [hk_real]
          ring
  _ = -(2 / (k : ℝ)) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
          rw [hsq, mul_one]

/-- Second derivative at `0` of `unbalancedHermiteFirst Int.cast (Icc (-l) r) (Icc (-l') r') k`
for `k ∈ Icc (-l') r'` with `k ≠ 0` (`l' ≤ l`, `r' ≤ r`): equals
`(2 * (1 + k * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) / k ^ 2) *
stencilBinomRatio l r k * stencilBinomRatio l' r' k`. -/
theorem secondDeriv_eval_zero_unbalancedHermiteFirst_ne {l r l' r' : ℕ}
    (hl : l' ≤ l) (hr : r' ≤ r) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(l' : ℤ)) r') (hk0 : k ≠ 0) :
    (unbalancedHermiteFirst Int.cast
      (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r') k).derivative.derivative.eval 0 =
      (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
        (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
  have hk' := Finset.mem_Icc.mp hk
  have hlk : -(l : ℤ) ≤ k := by linarith [hk'.1, show (l' : ℤ) ≤ l from Int.ofNat_le.mpr hl]
  have hkr : k ≤ (r : ℤ) := by linarith [hk'.2, show (r' : ℤ) ≤ r from Int.ofNat_le.mpr hr]
  rw [unbalancedHermiteFirst_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  set B := ∏ i ∈ (Finset.Icc (-(l : ℤ)) r).erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))
  set D := ∏ i ∈ (Finset.Icc (-(l' : ℤ)) r').erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))
  have hBk : B.derivative.eval (k : ℝ) = stencilHarmonicDiff l r k :=
    intLagrange_derivative_eval_self l r hlk hkr
  have hDk : D.derivative.eval (k : ℝ) = stencilHarmonicDiff l' r' k :=
    intLagrange_derivative_eval_self l' r' hk'.1 hk'.2
  have hB0 : B.eval 0 = 0 := by
    have hB := intLagrange_eval_zero l r hlk hkr
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hB
    exact hB
  have hD0 : D.eval 0 = 0 := by
    have hD := intLagrange_eval_zero l' r' hk'.1 hk'.2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hD
    exact hD
  have hBd0 : B.derivative.eval 0 =
      -((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l r k :=
    intLagrange_derivative_eval_zero_ne l r hlk hkr hk0
  have hDd0 : D.derivative.eval 0 =
      -((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l' r' k :=
    intLagrange_derivative_eval_zero_ne l' r' hk'.1 hk'.2 hk0
  set A : Polynomial ℝ :=
    1 - C (B.derivative.eval (k : ℝ) + D.derivative.eval (k : ℝ)) * (X - C (k : ℝ))
  rw [secondDeriv_mul3_eval A B D 0, hB0, hD0, hBd0, hDd0]
  have hA0 : A.eval 0 =
      1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k) := by
    simp [A, hBk, hDk]
    ring
  rw [hA0]
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hsq : ((-1 : ℝ) ^ k.natAbs) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  calc
    A.derivative.derivative.eval 0 * 0 * 0 +
        (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) *
          B.derivative.derivative.eval 0 * 0 +
        (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) * 0 *
          D.derivative.derivative.eval 0 +
        2 * (A.derivative.eval 0 * (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) *
          stencilBinomRatio l r k) * 0 +
          A.derivative.eval 0 * 0 * (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) *
          stencilBinomRatio l' r' k) +
          (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) *
            (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l r k) *
            (-((-1 : ℝ) ^ k.natAbs / (k : ℝ)) * stencilBinomRatio l' r' k))
        = (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
            (k : ℝ) ^ 2) * (((-1 : ℝ) ^ k.natAbs) ^ 2) *
            stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
          field_simp [hk_real]
          ring
  _ = (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
          (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
          rw [hsq, mul_one]

/-- Second derivative at `0` of the left extra value basis polynomial
`unbalancedHermiteFirst Int.cast (Icc (-l) r) (Icc (-l') r') (-l)` when `l = l' + 1`: equals
`(2 / l ^ 2) * stencilBinomRatio l r (-l) * stencilBinomRatio l r' (-l)`. -/
theorem secondDeriv_eval_zero_unbalancedHermiteFirst_neg_left {l r l' r' : ℕ}
    (hl_succ : l = l' + 1) :
    (unbalancedHermiteFirst Int.cast
      (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r')
      (-(l : ℤ))).derivative.derivative.eval 0 =
      (2 / (l : ℝ) ^ 2) * stencilBinomRatio l r (-(l : ℤ)) *
        stencilBinomRatio l r' (-(l : ℤ)) := by
  have hk_not_mem2 : -(l : ℤ) ∉ Finset.Icc (-(l' : ℤ)) r' := by
    simp only [Finset.mem_Icc]
    omega
  have hk_mem1 : -(l : ℤ) ∈ Finset.Icc (-(l : ℤ)) r := by
    simp only [Finset.mem_Icc]
    omega
  rw [unbalancedHermiteFirst_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not_mem2),
    ite_eq_left_iff.mpr (fun h ↦ absurd hk_mem1 h)]
  set B := ∏ i ∈ (Finset.Icc (-(l : ℤ)) r).erase (-(l : ℤ)),
    (X - C (i : ℝ)) / C (Int.cast (-(l : ℤ)) - (i : ℝ))
  have hL₂_eq : (∏ i ∈ Finset.Icc (-(l' : ℤ)) r', (X - C (i : ℝ))) /
      C ((∏ i ∈ Finset.Icc (-(l' : ℤ)) r', (X - C (i : ℝ))).eval (Int.cast (-(l : ℤ)))) =
      ∏ i ∈ (Finset.Icc (-(l : ℤ)) r').erase (-(l : ℤ)),
        (X - C (i : ℝ)) / C (Int.cast (-(l : ℤ)) - (i : ℝ)) := by
    have hset : Finset.Icc (-(l' : ℤ)) r' = (Finset.Icc (-(l : ℤ)) r').erase (-(l : ℤ)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_erase]
      omega
    rw [hset, eval_prod, Polynomial.div_C, ← Finset.prod_inv_distrib, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.div_C]
    simp
  rw [hL₂_eq]
  set D := ∏ i ∈ (Finset.Icc (-(l : ℤ)) r').erase (-(l : ℤ)),
    (X - C (i : ℝ)) / C (Int.cast (-(l : ℤ)) - (i : ℝ))
  have hk0 : -(l : ℤ) ≠ 0 := by omega
  have hB0 : B.eval 0 = 0 := by
    have hB := intLagrange_eval_zero l r (k := -(l : ℤ)) (by omega) (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hB
    exact hB
  have hD0 : D.eval 0 = 0 := by
    have hD := intLagrange_eval_zero l r' (k := -(l : ℤ)) (by omega) (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hD
    exact hD
  have hBd0 : B.derivative.eval 0 =
      -((-1 : ℝ) ^ (-(l : ℤ)).natAbs / (Int.cast (-(l : ℤ)))) *
        stencilBinomRatio l r (-(l : ℤ)) :=
    intLagrange_derivative_eval_zero_ne l r (k := -(l : ℤ)) (by omega) (by omega) hk0
  have hDd0 : D.derivative.eval 0 =
      -((-1 : ℝ) ^ (-(l : ℤ)).natAbs / (Int.cast (-(l : ℤ)))) *
        stencilBinomRatio l r' (-(l : ℤ)) :=
    intLagrange_derivative_eval_zero_ne l r' (k := -(l : ℤ)) (by omega) (by omega) hk0
  rw [secondDeriv_mul2_eval B D 0, hB0, hD0, hBd0, hDd0]
  have hl_real : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ((-1 : ℝ) ^ (-(l : ℤ)).natAbs) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  calc
    B.derivative.derivative.eval 0 * 0 +
        2 * (-((-1 : ℝ) ^ (-(l : ℤ)).natAbs / (Int.cast (-(l : ℤ)))) *
          stencilBinomRatio l r (-(l : ℤ))) *
          (-((-1 : ℝ) ^ (-(l : ℤ)).natAbs / (Int.cast (-(l : ℤ)))) *
          stencilBinomRatio l r' (-(l : ℤ))) +
        0 * D.derivative.derivative.eval 0
        = (2 / (l : ℝ) ^ 2) * (((-1 : ℝ) ^ (-(l : ℤ)).natAbs) ^ 2) *
            stencilBinomRatio l r (-(l : ℤ)) * stencilBinomRatio l r' (-(l : ℤ)) := by
          push_cast
          field_simp [hl_real]
          ring
  _ = (2 / (l : ℝ) ^ 2) * stencilBinomRatio l r (-(l : ℤ)) *
          stencilBinomRatio l r' (-(l : ℤ)) := by
          rw [hsq, mul_one]

/-- Second derivative at `0` of the right extra value basis polynomial
`unbalancedHermiteFirst Int.cast (Icc (-l) r) (Icc (-l') r') r` when `r = r' + 1`: equals
`(2 / r ^ 2) * stencilBinomRatio l r r * stencilBinomRatio l' r r`. -/
theorem secondDeriv_eval_zero_unbalancedHermiteFirst_right {l r l' r' : ℕ}
    (hr_succ : r = r' + 1) :
    (unbalancedHermiteFirst Int.cast
      (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r')
      (r : ℤ)).derivative.derivative.eval 0 =
      (2 / (r : ℝ) ^ 2) * stencilBinomRatio l r (r : ℤ) *
        stencilBinomRatio l' r (r : ℤ) := by
  have hk_not_mem2 : (r : ℤ) ∉ Finset.Icc (-(l' : ℤ)) r' := by
    simp only [Finset.mem_Icc]
    omega
  have hk_mem1 : (r : ℤ) ∈ Finset.Icc (-(l : ℤ)) r := by
    simp only [Finset.mem_Icc]
    omega
  rw [unbalancedHermiteFirst_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not_mem2),
    ite_eq_left_iff.mpr (fun h ↦ absurd hk_mem1 h)]
  set B := ∏ i ∈ (Finset.Icc (-(l : ℤ)) r).erase (r : ℤ),
    (X - C (i : ℝ)) / C (Int.cast (r : ℤ) - (i : ℝ))
  have hL₂_eq : (∏ i ∈ Finset.Icc (-(l' : ℤ)) r', (X - C (i : ℝ))) /
      C ((∏ i ∈ Finset.Icc (-(l' : ℤ)) r', (X - C (i : ℝ))).eval (Int.cast (r : ℤ))) =
      ∏ i ∈ (Finset.Icc (-(l' : ℤ)) r).erase (r : ℤ),
        (X - C (i : ℝ)) / C (Int.cast (r : ℤ) - (i : ℝ)) := by
    have hset : Finset.Icc (-(l' : ℤ)) r' = (Finset.Icc (-(l' : ℤ)) r).erase (r : ℤ) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_erase]
      omega
    rw [hset, eval_prod, Polynomial.div_C, ← Finset.prod_inv_distrib, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.div_C]
    simp
  rw [hL₂_eq]
  set D := ∏ i ∈ (Finset.Icc (-(l' : ℤ)) r).erase (r : ℤ),
    (X - C (i : ℝ)) / C (Int.cast (r : ℤ) - (i : ℝ))
  have hk0 : (r : ℤ) ≠ 0 := by omega
  have hB0 : B.eval 0 = 0 := by
    have hB := intLagrange_eval_zero l r (k := (r : ℤ)) (by omega) (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hB
    exact hB
  have hD0 : D.eval 0 = 0 := by
    have hD := intLagrange_eval_zero l' r (k := (r : ℤ)) (by omega) (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hD
    exact hD
  have hBd0 : B.derivative.eval 0 =
      -((-1 : ℝ) ^ (r : ℤ).natAbs / (r : ℝ)) * stencilBinomRatio l r (r : ℤ) :=
    intLagrange_derivative_eval_zero_ne l r (k := (r : ℤ)) (by omega) (by omega) hk0
  have hDd0 : D.derivative.eval 0 =
      -((-1 : ℝ) ^ (r : ℤ).natAbs / (r : ℝ)) * stencilBinomRatio l' r (r : ℤ) :=
    intLagrange_derivative_eval_zero_ne l' r (k := (r : ℤ)) (by omega) (by omega) hk0
  rw [secondDeriv_mul2_eval B D 0, hB0, hD0, hBd0, hDd0]
  have hr_real : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ((-1 : ℝ) ^ (r : ℤ).natAbs) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  calc
    B.derivative.derivative.eval 0 * 0 +
        2 * (-((-1 : ℝ) ^ (r : ℤ).natAbs / (r : ℝ)) *
          stencilBinomRatio l r (r : ℤ)) *
          (-((-1 : ℝ) ^ (r : ℤ).natAbs / (r : ℝ)) *
          stencilBinomRatio l' r (r : ℤ)) +
        0 * D.derivative.derivative.eval 0
        = (2 / (r : ℝ) ^ 2) * (((-1 : ℝ) ^ (r : ℤ).natAbs) ^ 2) *
            stencilBinomRatio l r (r : ℤ) * stencilBinomRatio l' r (r : ℤ) := by
          field_simp [hr_real]
          ring
  _ = (2 / (r : ℝ) ^ 2) * stencilBinomRatio l r (r : ℤ) *
          stencilBinomRatio l' r (r : ℤ) := by
          rw [hsq, mul_one]

end IntegerStencilDerivatives

end NumericalAnalysis
