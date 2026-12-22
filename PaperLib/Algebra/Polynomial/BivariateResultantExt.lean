module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Bivariate Degrees, Resultant Bounds, Gauss's Lemma, and Hasse Multiplicity

This module develops paper-independent, universe-polymorphic algebraic infrastructure on iterated
bivariate polynomial rings `R[X][Y]` over commutative semirings, commutative rings, integral
domains, and fields, building on `Mathlib.Algebra.Polynomial.Bivariate` and
`PaperLib.Algebra.Polynomial.BivariateShift`:

1. **Bivariate degree notions (`degX`, `totDeg`, `weightedDeg`)**: partial `X`-degree, total
   degree, and `(a, b)`-weighted degree on `R[X][Y]`, together with swap identities, subadditivity
   under addition, subtraction, and multiplication, divisibility monotonicity over domains, and
   specialization bounds `(P.eval f).natDegree ≤ weightedDeg 1 b P`.
2. **Sylvester resultant degree bounds and Gauss's lemma bridge**: direct determinant degree bound
   `(Polynomial.resultant g h d₁ d₂).natDegree ≤ d₂ * e₁ + d₁ * e₂`, weighted Bézout bound
   `b * (Polynomial.resultant g h).natDegree ≤ weightedDeg 1 b g * weightedDeg 1 b h`, Bézout
   polynomial identity over `R[X][Y]`, and Gauss's lemma bridges characterizing vanishing of
   `Polynomial.resultant` over `F[X][Y]` via non-coprimality in `(RatFunc F)[Y]`, common divisors
   of positive `Y`-degree in `F[X][Y]`, and `1 ≤ (gcd A B).natDegree`.
3. **Bivariate Hasse--Schmidt derivatives, Taylor shifts, and vanishing with multiplicity**:
   `bivarHasseDeriv e₁ e₂ : R[X][Y] →ₗ[R] R[X][Y]`, compatibility with `MvPolynomial.hasseDeriv`
   under `equivMvPolynomial`, bivariate Taylor shift `bivarTaylor`, weighted-degree drop bounds,
   jet vanishing `VanishesWithMult Q α β m`, the characteristic-free multiplicity divisibility
   theorem `(X - C α) ^ m ∣ Q.eval f`, and root-counting factorization `Y - C f ∣ Q`.
4. **Sharpness and positive-characteristic witnesses**: explicit witnesses attaining equality in
   `natDegree_resultant_le` and demonstrating `VanishesWithMult` and its sharpness over `ZMod 2`.

## Main declarations

* `Polynomial.Bivariate.weightedDeg`, `Polynomial.Bivariate.degX`,
  `Polynomial.Bivariate.totDeg`: weighted, inner-`X`, and total degrees on `R[X][Y]`.
* `Polynomial.Bivariate.natDegree_resultant_le`,
  `Polynomial.Bivariate.natDegree_resultant_degX_le`,
  `Polynomial.Bivariate.mul_natDegree_resultant_le_weightedDeg`,
  `Polynomial.Bivariate.natDegree_resultant_le_totDeg_mul`: degree bounds for bivariate resultants.
* `Polynomial.Bivariate.exists_mul_add_mul_eq_C_resultant_bivar`,
  `Polynomial.Bivariate.resultant_eq_zero_iff_not_isCoprime_ratFunc`,
  `Polynomial.Bivariate.not_isCoprime_ratFunc_iff_exists_common_dvd_pos_natDegree`,
  `Polynomial.Bivariate.one_le_natDegree_gcd_of_resultant_eq_zero`: Bézout resultant combination
  and Gauss's lemma bridges between `F[X][Y]` and `(RatFunc F)[Y]`.
* `Polynomial.Bivariate.bivarHasseDeriv`, `Polynomial.Bivariate.bivarTaylor`,
  `Polynomial.Bivariate.VanishesWithMult`,
  `Polynomial.Bivariate.X_sub_C_pow_dvd_eval_of_vanishesWithMult`,
  `Polynomial.Bivariate.Y_sub_C_dvd_of_sum_vanishesWithMult_gt_weightedDeg`: bivariate Hasse
  derivatives, Taylor shift jet formula, multiplicity vanishing, and Guruswami--Sudan polynomial
  divisibility in arbitrary characteristic.

## References

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, arXiv:2511.05176 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Polynomial Polynomial.Bivariate

namespace Polynomial.Bivariate

section Degrees

/-- The `(a, b)`-weighted degree `sup_{j ∈ P.support} (a * (P.coeff j).natDegree + b * j)` of a
bivariate polynomial `P : R[X][Y]`, with convention `weightedDeg a b 0 = 0`. -/
def weightedDeg {R : Type*} [Semiring R] (a b : ℕ) (P : R[X][Y]) : ℕ :=
  P.support.sup fun j ↦ a * (P.coeff j).natDegree + b * j

/-- Unapplied unfolding equation for `Polynomial.Bivariate.weightedDeg`. -/
theorem weightedDeg_def {R : Type*} [Semiring R] (a b : ℕ) :
    weightedDeg (R := R) a b = fun P ↦ P.support.sup fun j ↦ a * (P.coeff j).natDegree + b * j := by
  rfl

/-- Explicit support-supremum formula for `Polynomial.Bivariate.weightedDeg`. -/
theorem weightedDeg_apply {R : Type*} [Semiring R] (a b : ℕ) (P : R[X][Y]) :
    weightedDeg a b P = P.support.sup fun j ↦ a * (P.coeff j).natDegree + b * j := by
  rfl

/-- Characterization of upper bounds on `Polynomial.Bivariate.weightedDeg`. -/
theorem weightedDeg_le_iff {R : Type*} [Semiring R] {a b d : ℕ} {P : R[X][Y]} :
    weightedDeg a b P ≤ d ↔ ∀ j ∈ P.support, a * (P.coeff j).natDegree + b * j ≤ d := by
  rw [weightedDeg_apply, Finset.sup_le_iff]

/-- Every nonzero outer term `j ∈ P.support` satisfies
`a * (P.coeff j).natDegree + b * j ≤ weightedDeg a b P`. -/
theorem le_weightedDeg_of_mem_support {R : Type*} [Semiring R] (a b : ℕ) {P : R[X][Y]} {j : ℕ}
    (hj : j ∈ P.support) :
    a * (P.coeff j).natDegree + b * j ≤ weightedDeg a b P := by
  rw [weightedDeg_apply]
  exact Finset.le_sup (f := fun k ↦ a * (P.coeff k).natDegree + b * k) hj

/-- For every `j ∈ P.support`, `b * j ≤ weightedDeg a b P`. -/
theorem mul_le_weightedDeg_of_mem_support {R : Type*} [Semiring R] (a b : ℕ) {P : R[X][Y]}
    {j : ℕ} (hj : j ∈ P.support) :
    b * j ≤ weightedDeg a b P :=
  (Nat.le_add_left _ _).trans (le_weightedDeg_of_mem_support a b hj)

/-- For every bivariate polynomial `P : R[X][Y]`, `b * P.natDegree ≤ weightedDeg a b P`. -/
theorem mul_natDegree_le_weightedDeg {R : Type*} [Semiring R] (a b : ℕ) (P : R[X][Y]) :
    b * P.natDegree ≤ weightedDeg a b P := by
  by_cases hP : P = 0
  · simp [hP, weightedDeg_apply]
  · exact mul_le_weightedDeg_of_mem_support a b (Polynomial.natDegree_mem_support_of_ne_zero hP)

@[simp, grind =]
theorem weightedDeg_zero {R : Type*} [Semiring R] (a b : ℕ) :
    weightedDeg a b (0 : R[X][Y]) = 0 := by
  simp [weightedDeg_apply]

@[simp, grind =]
theorem weightedDeg_C {R : Type*} [Semiring R] (a b : ℕ) (f : R[X]) :
    weightedDeg a b (C f) = a * f.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [weightedDeg_apply, Polynomial.support_C hf, Finset.sup_singleton, Polynomial.coeff_C_zero,
      mul_zero, add_zero]

@[simp, grind =]
theorem weightedDeg_one {R : Type*} [Semiring R] (a b : ℕ) :
    weightedDeg a b (1 : R[X][Y]) = 0 := by
  rw [← Polynomial.C_1, weightedDeg_C, Polynomial.natDegree_one, mul_zero]

private lemma exists_mem_ne_zero_and_natDegree_le_of_sum_ne_zero {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → R[X]) (hsum : ∑ x ∈ s, f x ≠ 0) :
    ∃ x ∈ s, f x ≠ 0 ∧ (∑ x ∈ s, f x).natDegree ≤ (f x).natDegree := by
  set d := (∑ x ∈ s, f x).natDegree
  have hcd : (∑ x ∈ s, f x).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsum
  rw [Polynomial.finsetSum_coeff] at hcd
  obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcd
  exact ⟨x, hx, fun h0 ↦ hfx (by simp [h0]), Polynomial.le_natDegree_of_ne_zero hfx⟩

/-- Subadditivity of `Polynomial.Bivariate.weightedDeg` under addition (`max` bound). -/
theorem weightedDeg_add_le {R : Type*} [Semiring R] (a b : ℕ) (P Q : R[X][Y]) :
    weightedDeg a b (P + Q) ≤ max (weightedDeg a b P) (weightedDeg a b Q) := by
  rw [weightedDeg_le_iff]
  intro j hj
  have hne : (P + Q).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  set d := ((P + Q).coeff j).natDegree
  have hcd : ((P + Q).coeff j).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.coeff_add, Polynomial.coeff_add] at hcd
  by_cases hp : (P.coeff j).coeff d = 0
  · rw [hp, zero_add] at hcd
    have hjq : j ∈ Q.support := Polynomial.mem_support_iff.mpr fun h0 ↦ hcd (by simp [h0])
    have hd : d ≤ (Q.coeff j).natDegree := Polynomial.le_natDegree_of_ne_zero hcd
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left a hd) (b * j)).trans
      ((le_weightedDeg_of_mem_support a b hjq).trans (le_max_right _ _))
  · have hjp : j ∈ P.support := Polynomial.mem_support_iff.mpr fun h0 ↦ hp (by simp [h0])
    have hd : d ≤ (P.coeff j).natDegree := Polynomial.le_natDegree_of_ne_zero hp
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left a hd) (b * j)).trans
      ((le_weightedDeg_of_mem_support a b hjp).trans (le_max_left _ _))

@[simp, grind =]
theorem weightedDeg_neg {R : Type*} [Ring R] (a b : ℕ) (P : R[X][Y]) :
    weightedDeg a b (-P) = weightedDeg a b P := by
  simp [weightedDeg_apply]

/-- Subadditivity of `Polynomial.Bivariate.weightedDeg` under subtraction. -/
theorem weightedDeg_sub_le {R : Type*} [Ring R] (a b : ℕ) (P Q : R[X][Y]) :
    weightedDeg a b (P - Q) ≤ max (weightedDeg a b P) (weightedDeg a b Q) := by
  rw [sub_eq_add_neg, ← weightedDeg_neg a b Q]
  exact weightedDeg_add_le a b P (-Q)

/-- Subadditivity of `Polynomial.Bivariate.weightedDeg` under multiplication. -/
theorem weightedDeg_mul_le {R : Type*} [Semiring R] (a b : ℕ) (P Q : R[X][Y]) :
    weightedDeg a b (P * Q) ≤ weightedDeg a b P + weightedDeg a b Q := by
  rw [weightedDeg_le_iff]
  intro j hj
  have hne : (P * Q).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  rw [Polynomial.coeff_mul] at hne
  obtain ⟨kl, hkl, hmul_ne, hdeg_le⟩ :=
    exists_mem_ne_zero_and_natDegree_le_of_sum_ne_zero (Finset.antidiagonal j)
      (fun kl ↦ P.coeff kl.1 * Q.coeff kl.2) hne
  have hdeg_mul : ((P * Q).coeff j).natDegree ≤
      (P.coeff kl.1).natDegree + (Q.coeff kl.2).natDegree := by
    rw [Polynomial.coeff_mul]
    exact hdeg_le.trans Polynomial.natDegree_mul_le
  have h1 := le_weightedDeg_of_mem_support a b
    (Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne))
  have h2 := le_weightedDeg_of_mem_support a b
    (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne))
  calc
    a * ((P * Q).coeff j).natDegree + b * j
        ≤ a * ((P.coeff kl.1).natDegree + (Q.coeff kl.2).natDegree) + b * (kl.1 + kl.2) := by
          rw [Finset.mem_antidiagonal.mp hkl]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left a hdeg_mul) _
    _ = (a * (P.coeff kl.1).natDegree + b * kl.1) +
          (a * (Q.coeff kl.2).natDegree + b * kl.2) := by ring
    _ ≤ weightedDeg a b P + weightedDeg a b Q := Nat.add_le_add h1 h2

/-- Evaluating `P : R[X][Y]` at `f : R[X]` with `f.natDegree ≤ b` produces a univariate
polynomial of natural degree at most `weightedDeg 1 b P`. -/
theorem natDegree_eval_le_weightedDeg {R : Type*} [CommSemiring R] (P : R[X][Y]) {f : R[X]}
    {b : ℕ} (hf : f.natDegree ≤ b) :
    (P.eval f).natDegree ≤ weightedDeg 1 b P := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  by_cases hsum : ∑ j ∈ P.support, P.coeff j * f ^ j = 0
  · simp [hsum]
  · obtain ⟨j, hj, _, hdeg⟩ :=
      exists_mem_ne_zero_and_natDegree_le_of_sum_ne_zero P.support
        (fun j ↦ P.coeff j * f ^ j) hsum
    calc
      (∑ k ∈ P.support, P.coeff k * f ^ k).natDegree
          ≤ (P.coeff j * f ^ j).natDegree := hdeg
      _ ≤ (P.coeff j).natDegree + (f ^ j).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (P.coeff j).natDegree + j * f.natDegree :=
        Nat.add_le_add_left Polynomial.natDegree_pow_le _
      _ ≤ 1 * (P.coeff j).natDegree + b * j := by
        rw [one_mul, mul_comm b j]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left j hf) _
      _ ≤ weightedDeg 1 b P := le_weightedDeg_of_mem_support 1 b hj

/-- The inner `X`-degree `sup_{j ∈ P.support} (P.coeff j).natDegree` of `P : R[X][Y]`. -/
def degX {R : Type*} [Semiring R] (P : R[X][Y]) : ℕ :=
  P.support.sup fun j ↦ (P.coeff j).natDegree

/-- Unapplied unfolding equation for `Polynomial.Bivariate.degX`. -/
theorem degX_def {R : Type*} [Semiring R] :
    degX (R := R) = fun P ↦ P.support.sup fun j ↦ (P.coeff j).natDegree := by
  rfl

/-- Explicit support-supremum formula for `Polynomial.Bivariate.degX`. -/
theorem degX_apply {R : Type*} [Semiring R] (P : R[X][Y]) :
    degX P = P.support.sup fun j ↦ (P.coeff j).natDegree := by
  rfl

@[simp, grind =]
theorem weightedDeg_one_zero_eq_degX {R : Type*} [Semiring R] (P : R[X][Y]) :
    weightedDeg 1 0 P = degX P := by
  simp [weightedDeg_apply, degX_apply]

/-- Every outer coefficient `P.coeff j` has `natDegree ≤ degX P`. -/
theorem coeff_natDegree_le_degX {R : Type*} [Semiring R] (P : R[X][Y]) (j : ℕ) :
    (P.coeff j).natDegree ≤ degX P := by
  by_cases hj : P.coeff j = 0
  · simp [hj]
  · rw [degX_apply]
    exact Finset.le_sup (f := fun k ↦ (P.coeff k).natDegree) (Polynomial.mem_support_iff.mpr hj)

/-- Upper-bound characterization of `Polynomial.Bivariate.degX`. -/
theorem degX_le_iff {R : Type*} [Semiring R] {P : R[X][Y]} {d : ℕ} :
    degX P ≤ d ↔ ∀ j : ℕ, (P.coeff j).natDegree ≤ d := by
  refine ⟨fun h j ↦ (coeff_natDegree_le_degX P j).trans h, fun h ↦ ?_⟩
  rw [degX_apply, Finset.sup_le_iff]
  exact fun j _ ↦ h j

@[simp, grind =]
theorem degX_zero {R : Type*} [Semiring R] : degX (0 : R[X][Y]) = 0 := by
  simp [degX_apply]

@[simp, grind =]
theorem degX_C {R : Type*} [Semiring R] (f : R[X]) : degX (C f) = f.natDegree := by
  rw [← weightedDeg_one_zero_eq_degX, weightedDeg_C, one_mul]

@[simp, grind =]
theorem degX_one {R : Type*} [Semiring R] : degX (1 : R[X][Y]) = 0 := by
  rw [← Polynomial.C_1, degX_C, Polynomial.natDegree_one]

@[simp, grind =]
theorem degX_monomial {R : Type*} [Semiring R] (j : ℕ) (f : R[X]) :
    degX (monomial j f) = f.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [degX_apply, Polynomial.support_monomial j hf, Finset.sup_singleton,
      Polynomial.coeff_monomial_same]

/-- Monomial upper bound `degX (monomial j f) ≤ f.natDegree`. -/
theorem degX_monomial_le {R : Type*} [Semiring R] (j : ℕ) (f : R[X]) :
    degX (monomial j f) ≤ f.natDegree :=
  (degX_monomial j f).le

@[simp, grind =]
theorem degX_Y {R : Type*} [Semiring R] : degX (Y : R[X][Y]) = 0 := by
  rw [← Polynomial.monomial_one_one_eq_X, degX_monomial, Polynomial.natDegree_one]

@[simp, grind =]
theorem degX_embedY {R : Type*} [CommSemiring R] (g : R[X]) : degX (embedY g) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degX_le_iff]
  intro j
  rw [coeff_embedY, Polynomial.natDegree_C]

@[simp, grind =]
theorem degX_bivarX {R : Type*} [CommSemiring R] [Nontrivial R] :
    degX (bivarX : R[X][Y]) = 1 := by
  rw [bivarX_def, degX_C, Polynomial.natDegree_X]

/-- Subadditivity of `Polynomial.Bivariate.degX` under addition. -/
theorem degX_add_le {R : Type*} [Semiring R] (P Q : R[X][Y]) :
    degX (P + Q) ≤ max (degX P) (degX Q) := by
  simpa only [weightedDeg_one_zero_eq_degX] using weightedDeg_add_le 1 0 P Q

@[simp, grind =]
theorem degX_neg {R : Type*} [Ring R] (P : R[X][Y]) : degX (-P) = degX P := by
  simpa only [weightedDeg_one_zero_eq_degX] using weightedDeg_neg 1 0 P

/-- Subadditivity of `Polynomial.Bivariate.degX` under subtraction. -/
theorem degX_sub_le {R : Type*} [Ring R] (P Q : R[X][Y]) :
    degX (P - Q) ≤ max (degX P) (degX Q) := by
  simpa only [weightedDeg_one_zero_eq_degX] using weightedDeg_sub_le 1 0 P Q

/-- Subadditivity of `Polynomial.Bivariate.degX` under multiplication. -/
theorem degX_mul_le {R : Type*} [Semiring R] (P Q : R[X][Y]) :
    degX (P * Q) ≤ degX P + degX Q := by
  simpa only [weightedDeg_one_zero_eq_degX] using weightedDeg_mul_le 1 0 P Q

private lemma coeff_coeff_swap {R : Type*} [CommSemiring R] (P : R[X][Y]) (i j : ℕ) :
    ((swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.coeff_add, hp₁, hp₂]
    | monomial m r =>
      rw [swap_monomial_monomial]
      by_cases hm : m = i <;> by_cases hn : n = j <;> simp [Polynomial.coeff_monomial, hm, hn]

/-- Swapping indeterminates converts the outer `Y`-degree `(swap P).natDegree` into `degX P`. -/
@[simp, grind =]
theorem natDegree_swap {R : Type*} [CommSemiring R] (P : R[X][Y]) :
    (swap P).natDegree = degX P := by
  apply le_antisymm
  · by_cases hswap : swap P = 0
    · simp [hswap]
    · set d := (swap P).natDegree
      have hcd : (swap P).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hswap
      obtain ⟨j, hj⟩ : ∃ j, ((swap P).coeff d).coeff j ≠ 0 := by
        by_contra! hall
        exact hcd (AddMonoidAlgebra.ext (Finsupp.ext hall))
      rw [coeff_coeff_swap] at hj
      exact (Polynomial.le_natDegree_of_ne_zero hj).trans (coeff_natDegree_le_degX P j)
  · rw [degX_le_iff]
    intro j
    by_cases hcj : P.coeff j = 0
    · simp [hcj]
    · set d := (P.coeff j).natDegree
      have hcd : (P.coeff j).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hcj
      rw [← coeff_coeff_swap] at hcd
      exact Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hcd (by simp [h0])

/-- Over a commutative semiring without zero divisors, `degX` is monotone under divisibility into
nonzero bivariate polynomials. -/
theorem degX_of_dvd {R : Type*} [CommSemiring R] [NoZeroDivisors R] {P Q : R[X][Y]}
    (hdvd : P ∣ Q) (hQ : Q ≠ 0) :
    degX P ≤ degX Q := by
  rw [← natDegree_swap P, ← natDegree_swap Q]
  rcases hdvd with ⟨K, rfl⟩
  exact Polynomial.natDegree_le_of_dvd ⟨swap K, map_mul swap P K⟩
    ((map_ne_zero_iff swap swap.injective).mpr hQ)

/-- The total degree `sup_{j ∈ P.support} ((P.coeff j).natDegree + j)` of `P : R[X][Y]`. -/
def totDeg {R : Type*} [Semiring R] (P : R[X][Y]) : ℕ :=
  P.support.sup fun j ↦ (P.coeff j).natDegree + j

/-- Unapplied unfolding equation for `Polynomial.Bivariate.totDeg`. -/
theorem totDeg_def {R : Type*} [Semiring R] :
    totDeg (R := R) = fun P ↦ P.support.sup fun j ↦ (P.coeff j).natDegree + j := by
  rfl

/-- Explicit support-supremum formula for `Polynomial.Bivariate.totDeg`. -/
theorem totDeg_apply {R : Type*} [Semiring R] (P : R[X][Y]) :
    totDeg P = P.support.sup fun j ↦ (P.coeff j).natDegree + j := by
  rfl

@[simp, grind =]
theorem weightedDeg_one_one_eq_totDeg {R : Type*} [Semiring R] (P : R[X][Y]) :
    weightedDeg 1 1 P = totDeg P := by
  simp [weightedDeg_apply, totDeg_apply]

/-- Upper-bound characterization of `Polynomial.Bivariate.totDeg`. -/
theorem totDeg_le_iff {R : Type*} [Semiring R] {P : R[X][Y]} {d : ℕ} :
    totDeg P ≤ d ↔ ∀ j ∈ P.support, (P.coeff j).natDegree + j ≤ d := by
  rw [totDeg_apply, Finset.sup_le_iff]

@[simp, grind =]
theorem totDeg_zero {R : Type*} [Semiring R] : totDeg (0 : R[X][Y]) = 0 := by simp [totDeg_apply]

@[simp, grind =]
theorem totDeg_C {R : Type*} [Semiring R] (f : R[X]) : totDeg (C f) = f.natDegree := by
  rw [← weightedDeg_one_one_eq_totDeg, weightedDeg_C, one_mul]

@[simp, grind =]
theorem totDeg_one {R : Type*} [Semiring R] : totDeg (1 : R[X][Y]) = 0 := by
  rw [← Polynomial.C_1, totDeg_C, Polynomial.natDegree_one]

@[simp, grind =]
theorem totDeg_embedY {R : Type*} [CommSemiring R] (g : R[X]) :
    totDeg (embedY g) = g.natDegree := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim g 0]; simp
  · by_cases hg : g = 0
    · simp [hg]
    · have hsupp : (embedY g).support = g.support := by
        rw [embedY_apply]
        exact Polynomial.support_map_of_injective g Polynomial.C_injective
      rw [totDeg_apply, hsupp]
      apply le_antisymm
      · refine Finset.sup_le fun j hj ↦ ?_
        rw [coeff_embedY, Polynomial.natDegree_C, zero_add]
        exact Polynomial.le_natDegree_of_mem_supp j hj
      · have hm := Polynomial.natDegree_mem_support_of_ne_zero hg
        exact (Nat.le_add_left _ _).trans
          (Finset.le_sup (f := fun j ↦ ((embedY g).coeff j).natDegree + j) hm)

@[simp, grind =]
theorem totDeg_bivarX {R : Type*} [CommSemiring R] [Nontrivial R] :
    totDeg (bivarX : R[X][Y]) = 1 := by
  rw [bivarX_def, totDeg_C, Polynomial.natDegree_X]

@[simp, grind =]
theorem totDeg_Y {R : Type*} [Semiring R] [Nontrivial R] :
    totDeg (Y : R[X][Y]) = 1 := by
  have h1 : (1 : R[X]) ≠ 0 := one_ne_zero
  rw [← Polynomial.monomial_one_one_eq_X, totDeg_apply, Polynomial.support_monomial 1 h1,
    Finset.sup_singleton, Polynomial.coeff_monomial_same, Polynomial.natDegree_one, zero_add]

/-- The inner `X`-degree is bounded above by the total degree. -/
theorem degX_le_totDeg {R : Type*} [Semiring R] (P : R[X][Y]) :
    degX P ≤ totDeg P := by
  rw [degX_apply, totDeg_apply]
  exact Finset.sup_mono_fun fun j _ ↦ Nat.le_add_right _ _

/-- The outer `Y`-degree `P.natDegree` is bounded above by the total degree `totDeg P`. -/
theorem natDegree_le_totDeg {R : Type*} [Semiring R] (P : R[X][Y]) :
    P.natDegree ≤ totDeg P := by
  simpa only [weightedDeg_one_one_eq_totDeg, one_mul] using mul_natDegree_le_weightedDeg 1 1 P

/-- The total degree is bounded above by `degX P + P.natDegree`. -/
theorem totDeg_le_degX_add_natDegree {R : Type*} [Semiring R] (P : R[X][Y]) :
    totDeg P ≤ degX P + P.natDegree := by
  rw [totDeg_le_iff]
  exact fun j hj ↦ Nat.add_le_add (coeff_natDegree_le_degX P j)
    (Polynomial.le_natDegree_of_mem_supp j hj)

/-- Subadditivity of `Polynomial.Bivariate.totDeg` under addition. -/
theorem totDeg_add_le {R : Type*} [Semiring R] (P Q : R[X][Y]) :
    totDeg (P + Q) ≤ max (totDeg P) (totDeg Q) := by
  simpa only [weightedDeg_one_one_eq_totDeg] using weightedDeg_add_le 1 1 P Q

@[simp, grind =]
theorem totDeg_neg {R : Type*} [Ring R] (P : R[X][Y]) : totDeg (-P) = totDeg P := by
  simpa only [weightedDeg_one_one_eq_totDeg] using weightedDeg_neg 1 1 P

/-- Subadditivity of `Polynomial.Bivariate.totDeg` under subtraction. -/
theorem totDeg_sub_le {R : Type*} [Ring R] (P Q : R[X][Y]) :
    totDeg (P - Q) ≤ max (totDeg P) (totDeg Q) := by
  simpa only [weightedDeg_one_one_eq_totDeg] using weightedDeg_sub_le 1 1 P Q

/-- Subadditivity of `Polynomial.Bivariate.totDeg` under multiplication. -/
theorem totDeg_mul_le {R : Type*} [Semiring R] (P Q : R[X][Y]) :
    totDeg (P * Q) ≤ totDeg P + totDeg Q := by
  simpa only [weightedDeg_one_one_eq_totDeg] using weightedDeg_mul_le 1 1 P Q

/-- Partial `X`-specialization `evalBivarXRingHom x P` has `natDegree` at most `totDeg P`. -/
theorem totDeg_evalBivarX_le {R : Type*} [CommSemiring R] (x : R) (P : R[X][Y]) :
    (evalBivarXRingHom x P).natDegree ≤ totDeg P :=
  Polynomial.natDegree_map_le.trans (natDegree_le_totDeg P)

/-- Partial `Y`-specialization `evalBivarYRingHom y P` has `natDegree` at most `degX P`. -/
theorem natDegree_evalBivarY_le_degX {R : Type*} [CommSemiring R] (y : R) (P : R[X][Y]) :
    (evalBivarYRingHom y P).natDegree ≤ degX P := by
  rw [evalBivarYRingHom_apply, ← weightedDeg_one_zero_eq_degX]
  exact natDegree_eval_le_weightedDeg P (by simp)

/-- Diagonal specialization `diagPoly P` has `natDegree` at most `totDeg P`. -/
theorem natDegree_diagPoly_le_totDeg {R : Type*} [CommSemiring R] (P : R[X][Y]) :
    (diagPoly P).natDegree ≤ totDeg P := by
  rw [diagPoly_apply, ← weightedDeg_one_one_eq_totDeg]
  exact natDegree_eval_le_weightedDeg P Polynomial.natDegree_X_le

end Degrees

section ResultantAndGauss

private lemma natDegree_zsmul_unit_le {R : Type*} [CommRing R] (u : ℤˣ) (p : R[X]) :
    (u • p).natDegree ≤ p.natDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Direct Sylvester determinant degree bound for bivariate polynomials `g, h : R[X][Y]`: if the
relevant outer coefficients `g.coeff i` (`i ≤ d₁`) have `X`-degree `≤ e₁` and `h.coeff j`
(`j ≤ d₂`) have `X`-degree `≤ e₂`, then
`(Polynomial.resultant g h d₁ d₂).natDegree ≤ d₂ * e₁ + d₁ * e₂`. -/
theorem natDegree_resultant_le {R : Type*} [CommRing R] (g h : R[X][Y]) (d₁ d₂ e₁ e₂ : ℕ)
    (hge : ∀ i ≤ d₁, (g.coeff i).natDegree ≤ e₁)
    (hhe : ∀ j ≤ d₂, (h.coeff j).natDegree ≤ e₂) :
    (Polynomial.resultant g h d₁ d₂).natDegree ≤ d₂ * e₁ + d₁ * e₂ := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (natDegree_zsmul_unit_le (Equiv.Perm.sign σ) _).trans ?_
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  rw [Fin.sum_univ_add]
  have hleft : ∑ j₁ : Fin d₁,
      (Polynomial.sylvester g h d₁ d₂ (σ (Fin.castAdd d₂ j₁)) (Fin.castAdd d₂ j₁)).natDegree ≤
        d₁ * e₂ := by
    calc
      ∑ j₁ : Fin d₁,
          (Polynomial.sylvester g h d₁ d₂ (σ (Fin.castAdd d₂ j₁)) (Fin.castAdd d₂ j₁)).natDegree
          ≤ ∑ _ : Fin d₁, e₂ := Finset.sum_le_sum fun j₁ _ ↦ by
            simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
            split_ifs with hmem
            · exact hhe _ (by omega)
            · exact Nat.zero_le e₂
      _ = d₁ * e₂ := by simp
  have hright : ∑ j₂ : Fin d₂,
      (Polynomial.sylvester g h d₁ d₂ (σ (Fin.natAdd d₁ j₂)) (Fin.natAdd d₁ j₂)).natDegree ≤
        d₂ * e₁ := by
    calc
      ∑ j₂ : Fin d₂,
          (Polynomial.sylvester g h d₁ d₂ (σ (Fin.natAdd d₁ j₂)) (Fin.natAdd d₁ j₂)).natDegree
          ≤ ∑ _ : Fin d₂, e₁ := Finset.sum_le_sum fun j₂ _ ↦ by
            simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
            split_ifs with hmem
            · exact hge _ (by omega)
            · exact Nat.zero_le e₁
      _ = d₂ * e₁ := by simp
  linarith

/-- Corollary of `natDegree_resultant_le` under global `degX` bounds `degX g ≤ e₁` and
`degX h ≤ e₂`. -/
theorem natDegree_resultant_le_of_degX_le {R : Type*} [CommRing R] (g h : R[X][Y])
    (d₁ d₂ e₁ e₂ : ℕ) (hge : degX g ≤ e₁) (hhe : degX h ≤ e₂) :
    (Polynomial.resultant g h d₁ d₂).natDegree ≤ d₂ * e₁ + d₁ * e₂ :=
  natDegree_resultant_le g h d₁ d₂ e₁ e₂
    (fun i _ ↦ (coeff_natDegree_le_degX g i).trans hge)
    (fun j _ ↦ (coeff_natDegree_le_degX h j).trans hhe)

/-- Bidegree resultant bound at canonical degrees:
`(Polynomial.resultant g h).natDegree ≤ h.natDegree * degX g + g.natDegree * degX h`. -/
theorem natDegree_resultant_degX_le {R : Type*} [CommRing R] (g h : R[X][Y]) :
    (Polynomial.resultant g h).natDegree ≤ h.natDegree * degX g + g.natDegree * degX h :=
  natDegree_resultant_le_of_degX_le g h g.natDegree h.natDegree (degX g) (degX h) le_rfl le_rfl

/-- Bidegree resultant bound at canonical degrees under upper bounds `g.natDegree ≤ d₁`,
`h.natDegree ≤ d₂`, `degX g ≤ e₁`, and `degX h ≤ e₂`. -/
theorem natDegree_resultant_le_of_natDegree_le {R : Type*} [CommRing R] {g h : R[X][Y]}
    {d₁ d₂ e₁ e₂ : ℕ} (hg : g.natDegree ≤ d₁) (hh : h.natDegree ≤ d₂)
    (hge : degX g ≤ e₁) (hhe : degX h ≤ e₂) :
    (Polynomial.resultant g h).natDegree ≤ d₂ * e₁ + d₁ * e₂ :=
  (natDegree_resultant_degX_le g h).trans
    (Nat.add_le_add (Nat.mul_le_mul hh hge) (Nat.mul_le_mul hg hhe))

/-- Weighted Bézout degree bound for the bivariate resultant: for every weight `b : ℕ` and
`g, h : R[X][Y]`,
`b * (Polynomial.resultant g h).natDegree ≤ weightedDeg 1 b g * weightedDeg 1 b h`. -/
theorem mul_natDegree_resultant_le_weightedDeg {R : Type*} [CommRing R] (b : ℕ) (g h : R[X][Y]) :
    b * (Polynomial.resultant g h).natDegree ≤ weightedDeg 1 b g * weightedDeg 1 b h := by
  classical
  by_cases hres : Polynomial.resultant g h = 0
  · simp [hres]
  set d₁ := g.natDegree
  set d₂ := h.natDegree
  rw [Polynomial.resultant, Matrix.det_apply] at hres ⊢
  obtain ⟨σ, _, hσ_ne, hσ_deg⟩ :=
    exists_mem_ne_zero_and_natDegree_le_of_sum_ne_zero Finset.univ
      (fun σ : Equiv.Perm (Fin (d₁ + d₂)) ↦
        Equiv.Perm.sign σ • ∏ j : Fin (d₁ + d₂), Polynomial.sylvester g h d₁ d₂ (σ j) j) hres
  have hprod_ne : ∏ j : Fin (d₁ + d₂), Polynomial.sylvester g h d₁ d₂ (σ j) j ≠ 0 :=
    fun hp0 ↦ hσ_ne (by simp [hp0])
  have hentry_ne : ∀ j : Fin (d₁ + d₂), Polynomial.sylvester g h d₁ d₂ (σ j) j ≠ 0 :=
    fun j hj0 ↦ hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
  have hdeg_prod : (Equiv.Perm.sign σ •
      ∏ j : Fin (d₁ + d₂), Polynomial.sylvester g h d₁ d₂ (σ j) j).natDegree ≤
      ∑ j : Fin (d₁ + d₂), (Polynomial.sylvester g h d₁ d₂ (σ j) j).natDegree :=
    (natDegree_zsmul_unit_le _ _).trans (Polynomial.natDegree_prod_le Finset.univ _)
  have hleft : ∀ j₁ : Fin d₁,
      (Polynomial.sylvester g h d₁ d₂ (σ (Fin.castAdd d₂ j₁)) (Fin.castAdd d₂ j₁)).natDegree +
        b * (σ (Fin.castAdd d₂ j₁) : ℕ) ≤ weightedDeg 1 b h + b * (j₁ : ℕ) := by
    intro j₁
    have hne := hentry_ne (Fin.castAdd d₂ j₁)
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
    split_ifs at hne ⊢ with hmem
    · have hw := le_weightedDeg_of_mem_support 1 b (Polynomial.mem_support_iff.mpr hne)
      have hmul : b * ((σ (Fin.castAdd d₂ j₁) : ℕ) - (j₁ : ℕ)) + b * (j₁ : ℕ) =
          b * (σ (Fin.castAdd d₂ j₁) : ℕ) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hmem.1]
      linarith
    · exact absurd rfl hne
  have hright : ∀ j₂ : Fin d₂,
      (Polynomial.sylvester g h d₁ d₂ (σ (Fin.natAdd d₁ j₂)) (Fin.natAdd d₁ j₂)).natDegree +
        b * (σ (Fin.natAdd d₁ j₂) : ℕ) ≤ weightedDeg 1 b g + b * (j₂ : ℕ) := by
    intro j₂
    have hne := hentry_ne (Fin.natAdd d₁ j₂)
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
    split_ifs at hne ⊢ with hmem
    · have hw := le_weightedDeg_of_mem_support 1 b (Polynomial.mem_support_iff.mpr hne)
      have hmul : b * ((σ (Fin.natAdd d₁ j₂) : ℕ) - (j₂ : ℕ)) + b * (j₂ : ℕ) =
          b * (σ (Fin.natAdd d₁ j₂) : ℕ) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hmem.1]
      linarith
    · exact absurd rfl hne
  have hsum_perm : ∑ j : Fin (d₁ + d₂), b * (σ j : ℕ) = ∑ j : Fin (d₁ + d₂), b * (j : ℕ) :=
    Equiv.sum_comp σ fun i : Fin (d₁ + d₂) ↦ b * (i : ℕ)
  have hsum_split : ∑ j : Fin (d₁ + d₂), b * (j : ℕ) =
      (∑ j₁ : Fin d₁, b * (j₁ : ℕ)) + (b * (d₁ * d₂) + ∑ j₂ : Fin d₂, b * (j₂ : ℕ)) := by
    rw [Fin.sum_univ_add]
    congr 1
    have hnat : ∀ j₂ : Fin d₂, b * (Fin.natAdd d₁ j₂ : ℕ) = b * d₁ + b * (j₂ : ℕ) :=
      fun j₂ ↦ by simp [Nat.left_distrib]
    simp_rw [hnat]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    ring
  have hsum_tot :
      (∑ j : Fin (d₁ + d₂), (Polynomial.sylvester g h d₁ d₂ (σ j) j).natDegree) +
        ∑ j : Fin (d₁ + d₂), b * (σ j : ℕ) ≤
        (d₁ * weightedDeg 1 b h + ∑ j₁ : Fin d₁, b * (j₁ : ℕ)) +
          (d₂ * weightedDeg 1 b g + ∑ j₂ : Fin d₂, b * (j₂ : ℕ)) := by
    rw [← Finset.sum_add_distrib, Fin.sum_univ_add]
    refine Nat.add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun j₁ _ ↦ hleft j₁).trans ?_
      rw [Finset.sum_add_distrib]
      simp
    · refine (Finset.sum_le_sum fun j₂ _ ↦ hright j₂).trans ?_
      rw [Finset.sum_add_distrib]
      simp
  rw [hsum_perm, hsum_split] at hsum_tot
  have hd_bound : (∑ j : Fin (d₁ + d₂),
      (Polynomial.sylvester g h d₁ d₂ (σ j) j).natDegree) + b * (d₁ * d₂) ≤
      d₁ * weightedDeg 1 b h + d₂ * weightedDeg 1 b g := by
    linarith
  have hw_g : b * d₁ ≤ weightedDeg 1 b g := mul_natDegree_le_weightedDeg 1 b g
  have hw_h : b * d₂ ≤ weightedDeg 1 b h := mul_natDegree_le_weightedDeg 1 b h
  have hdiff : (weightedDeg 1 b g - b * d₁) * (weightedDeg 1 b h - b * d₂) +
      ((b * d₁) * weightedDeg 1 b h + (b * d₂) * weightedDeg 1 b g) =
      weightedDeg 1 b g * weightedDeg 1 b h + (b * d₁) * (b * d₂) := by
    zify [hw_g, hw_h]
    ring
  have hdeg_le := hσ_deg.trans hdeg_prod
  have hmul_b := Nat.mul_le_mul_left b hd_bound
  nlinarith

/-- Total-degree Bézout bound for the bivariate resultant:
`(Polynomial.resultant g h).natDegree ≤ totDeg g * totDeg h`. -/
theorem natDegree_resultant_le_totDeg_mul {R : Type*} [CommRing R] (g h : R[X][Y]) :
    (Polynomial.resultant g h).natDegree ≤ totDeg g * totDeg h := by
  simpa only [one_mul, weightedDeg_one_one_eq_totDeg] using
    mul_natDegree_resultant_le_weightedDeg 1 g h

/-- Bivariate Bézout resultant combination: for `g, h : R[X][Y]` with `g.natDegree ≤ d₁`,
`h.natDegree ≤ d₂`, and `d₁ ≠ 0 ∨ d₂ ≠ 0`, there exist `p, q : R[X][Y]` of `Y`-degrees `< d₂`
and `< d₁` satisfying `g * p + h * q = C (Polynomial.resultant g h d₁ d₂)` and
`degX (g * p + h * q) ≤ d₂ * degX g + d₁ * degX h`. -/
theorem exists_mul_add_mul_eq_C_resultant_bivar {R : Type*} [CommRing R] (g h : R[X][Y])
    {d₁ d₂ : ℕ} (hg : g.natDegree ≤ d₁) (hh : h.natDegree ≤ d₂) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    ∃ p q : R[X][Y], p.degree < ↑d₂ ∧ q.degree < ↑d₁ ∧
      g * p + h * q = C (Polynomial.resultant g h d₁ d₂) ∧
      degX (g * p + h * q) ≤ d₂ * degX g + d₁ * degX h := by
  obtain ⟨p, q, hp, hq, heq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant g h hg hh hd
  refine ⟨p, q, hp, hq, heq, ?_⟩
  rw [heq, degX_C]
  exact natDegree_resultant_le_of_degX_le g h d₁ d₂ (degX g) (degX h) le_rfl le_rfl

/-- Any univariate polynomial `u : R[X]` dividing both `g.eval f` and `h.eval f` divides
`Polynomial.resultant g h d₁ d₂` whenever `g.natDegree ≤ d₁`, `h.natDegree ≤ d₂`, and
`d₁ ≠ 0 ∨ d₂ ≠ 0`. -/
theorem dvd_resultant_of_dvd_eval {R : Type*} [CommRing R] {g h : R[X][Y]} {f u : R[X]}
    {d₁ d₂ : ℕ} (hg : g.natDegree ≤ d₁) (hh : h.natDegree ≤ d₂) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0)
    (hug : u ∣ g.eval f) (huh : u ∣ h.eval f) :
    u ∣ Polynomial.resultant g h d₁ d₂ := by
  obtain ⟨p, q, _, _, heq, _⟩ := exists_mul_add_mul_eq_C_resultant_bivar g h hg hh hd
  have heval := congr_arg (Polynomial.eval f) heq
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C] at heval
  rw [← heval]
  exact dvd_add (dvd_mul_of_dvd_left hug _) (dvd_mul_of_dvd_left huh _)

/-- Unconditional characterization of `Polynomial.resultant g h = 0` for `g, h : F[X][Y]` over a
field `F` in terms of non-coprimality over `RatFunc F`. -/
theorem resultant_eq_zero_iff_ratFunc {F : Type*} [Field F] {g h : F[X][Y]} :
    Polynomial.resultant g h = 0 ↔
      (g ≠ 0 ∨ h ≠ 0) ∧
        ¬ IsCoprime (g.map (algebraMap F[X] (RatFunc F)))
          (h.map (algebraMap F[X] (RatFunc F))) := by
  let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] (RatFunc F)
  have hdeg_g : (g.map φ).natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hinj g
  have hdeg_h : (h.map φ).natDegree = h.natDegree := Polynomial.natDegree_map_eq_of_injective hinj h
  have hres_map : Polynomial.resultant (g.map φ) (h.map φ) = φ (Polynomial.resultant g h) := by
    change Polynomial.resultant (g.map φ) (h.map φ) (g.map φ).natDegree (h.map φ).natDegree =
      φ (Polynomial.resultant g h g.natDegree h.natDegree)
    rw [hdeg_g, hdeg_h, Polynomial.resultant_map_map]
  have hres_zero : Polynomial.resultant g h = 0 ↔
      Polynomial.resultant (g.map φ) (h.map φ) = 0 := by
    rw [hres_map, map_eq_zero_iff φ hinj]
  rw [hres_zero, Polynomial.resultant_eq_zero_iff, Polynomial.map_ne_zero_iff hinj,
    Polynomial.map_ne_zero_iff hinj]

/-- When `g ≠ 0 ∨ h ≠ 0` (in particular whenever `1 ≤ g.natDegree` or `1 ≤ h.natDegree`),
`Polynomial.resultant g h = 0` holds if and only if `g` and `h` fail to be coprime in
`(RatFunc F)[Y]`. -/
theorem resultant_eq_zero_iff_not_isCoprime_ratFunc {F : Type*} [Field F] {g h : F[X][Y]}
    (hgh : g ≠ 0 ∨ h ≠ 0) :
    Polynomial.resultant g h = 0 ↔
      ¬ IsCoprime (g.map (algebraMap F[X] (RatFunc F)))
        (h.map (algebraMap F[X] (RatFunc F))) := by
  rw [resultant_eq_zero_iff_ratFunc, and_iff_right hgh]

/-- Gauss's lemma bridge between `(RatFunc F)[Y]` and `F[X][Y]`: two bivariate polynomials
`A, B : F[X][Y]` fail to be coprime over `RatFunc F` if and only if they share a common divisor
`D : F[X][Y]` of outer `Y`-degree `1 ≤ D.natDegree`. -/
theorem not_isCoprime_ratFunc_iff_exists_common_dvd_pos_natDegree {F : Type*} [Field F]
    {A B : F[X][Y]} :
    ¬ IsCoprime (A.map (algebraMap F[X] (RatFunc F)))
        (B.map (algebraMap F[X] (RatFunc F))) ↔
      ∃ D : F[X][Y], 1 ≤ D.natDegree ∧ D ∣ A ∧ D ∣ B := by
  classical
  let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] (RatFunc F)
  constructor
  · intro hncop
    by_cases hAB0 : A.map φ = 0 ∧ B.map φ = 0
    · have hA0 : A = 0 := (Polynomial.map_eq_zero_iff hinj).mp hAB0.1
      have hB0 : B = 0 := (Polynomial.map_eq_zero_iff hinj).mp hAB0.2
      exact ⟨Y, by simp, hA0 ▸ dvd_zero Y, hB0 ▸ dvd_zero Y⟩
    · set G : (RatFunc F)[X] := EuclideanDomain.gcd (A.map φ) (B.map φ)
      have hG_ne : G ≠ 0 := fun hG0 ↦ hAB0 (EuclideanDomain.gcd_eq_zero_iff.mp hG0)
      have hG_not_unit : ¬ IsUnit G := by
        intro hu
        rcases hu.exists_right_inv with ⟨w, hw⟩
        refine hncop ⟨EuclideanDomain.gcdA (A.map φ) (B.map φ) * w,
          EuclideanDomain.gcdB (A.map φ) (B.map φ) * w, ?_⟩
        calc
          EuclideanDomain.gcdA (A.map φ) (B.map φ) * w * A.map φ +
              EuclideanDomain.gcdB (A.map φ) (B.map φ) * w * B.map φ
              = (A.map φ * EuclideanDomain.gcdA (A.map φ) (B.map φ) +
                  B.map φ * EuclideanDomain.gcdB (A.map φ) (B.map φ)) * w := by ring
          _ = G * w := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
          _ = 1 := hw
      have hG_deg : 1 ≤ G.natDegree := by
        by_contra! hdeg0
        have hdeg_eq : G.natDegree = 0 := Nat.lt_one_iff.mp hdeg0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_eq] at hG_ne hG_not_unit
        have hc0 : G.coeff 0 ≠ 0 := fun hc ↦ hG_ne (by simp [hc])
        exact hG_not_unit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      set N : F[X][Y] := IsLocalization.integerNormalization (nonZeroDivisors F[X]) G
      set D : F[X][Y] := N.primPart
      obtain ⟨b, hb_mem, hb_eq⟩ :=
        IsLocalization.integerNormalization_spec (nonZeroDivisors F[X]) G
      have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
      have hφb_ne : φ b ≠ 0 := (map_ne_zero_iff φ hinj).mpr hb_ne
      have hN_map : N.map φ = C (φ b) * G := by
        simpa [N, φ, Algebra.smul_def, Polynomial.algebraMap_apply] using hb_eq
      have hN_deg : N.natDegree = G.natDegree := by
        rw [← Polynomial.natDegree_map_eq_of_injective hinj N, hN_map,
          Polynomial.natDegree_C_mul hφb_ne]
      have hD_deg : 1 ≤ D.natDegree := by
        rw [Polynomial.natDegree_primPart, hN_deg]
        exact hG_deg
      have hN_ne : N ≠ 0 := fun hN0 ↦
        mul_ne_zero (Polynomial.C_ne_zero.mpr hφb_ne) hG_ne (by simpa [hN0] using hN_map.symm)
      have hcont_ne : N.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hN_ne
      have hD_dvd_G : D.map φ ∣ G := by
        refine ⟨C (φ N.content) * C (φ b)⁻¹, ?_⟩
        have hfac : C (φ N.content) * D.map φ = C (φ b) * G := by
          have h1 := congr_arg (Polynomial.map φ) N.eq_C_content_mul_primPart
          simpa [Polynomial.map_mul, Polynomial.map_C, D, hN_map] using h1.symm
        calc
          G = C (φ b)⁻¹ * (C (φ b) * G) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hφb_ne, Polynomial.C_1, one_mul]
          _ = C (φ b)⁻¹ * (C (φ N.content) * D.map φ) := by rw [hfac]
          _ = D.map φ * (C (φ N.content) * C (φ b)⁻¹) := by ring
      have hD_prim : D.IsPrimitive := Polynomial.isPrimitive_primPart N
      have hD_dvd_A : D ∣ A :=
        (hD_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc F)).mpr
          (hD_dvd_G.trans (EuclideanDomain.gcd_dvd_left (A.map φ) (B.map φ)))
      have hD_dvd_B : D ∣ B :=
        (hD_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc F)).mpr
          (hD_dvd_G.trans (EuclideanDomain.gcd_dvd_right (A.map φ) (B.map φ)))
      exact ⟨D, hD_deg, hD_dvd_A, hD_dvd_B⟩
  · rintro ⟨D, hD_deg, hDA, hDB⟩ ⟨u, v, huv⟩
    have hD'_deg : 1 ≤ (D.map φ).natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective hinj D]
    have hd1 : D.map φ ∣ u * A.map φ := dvd_mul_of_dvd_right (Polynomial.map_dvd φ hDA) u
    have hd2 : D.map φ ∣ v * B.map φ := dvd_mul_of_dvd_right (Polynomial.map_dvd φ hDB) v
    have hD'_unit : IsUnit (D.map φ) := isUnit_of_dvd_one (huv ▸ dvd_add hd1 hd2)
    have hdeg0 : (D.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hD'_unit
    omega

/-- Over a field `F`, when `A ≠ 0 ∨ B ≠ 0`, `Polynomial.resultant A B = 0` holds if and only if
`A` and `B` share a common factor `D : F[X][Y]` of `Y`-degree `1 ≤ D.natDegree`. -/
theorem resultant_eq_zero_iff_exists_common_dvd_pos_natDegree {F : Type*} [Field F]
    {A B : F[X][Y]} (hAB : A ≠ 0 ∨ B ≠ 0) :
    Polynomial.resultant A B = 0 ↔
      ∃ D : F[X][Y], 1 ≤ D.natDegree ∧ D ∣ A ∧ D ∣ B := by
  rw [resultant_eq_zero_iff_not_isCoprime_ratFunc hAB,
    not_isCoprime_ratFunc_iff_exists_common_dvd_pos_natDegree]

/-- Over a field `F`, if `Polynomial.resultant A B = 0` for `A, B : F[X][Y]`, then the normalized
greatest common divisor `gcd A B : F[X][Y]` satisfies `1 ≤ (gcd A B).natDegree`. -/
theorem one_le_natDegree_gcd_of_resultant_eq_zero {F : Type*} [Field F] [DecidableEq F]
    {A B : F[X][Y]} (hres : Polynomial.resultant A B = 0) :
    1 ≤ (gcd A B).natDegree := by
  obtain ⟨hAB, hncop⟩ := resultant_eq_zero_iff_ratFunc.mp hres
  obtain ⟨D, hD_deg, hDA, hDB⟩ :=
    not_isCoprime_ratFunc_iff_exists_common_dvd_pos_natDegree.mp hncop
  have hgcd_ne : gcd A B ≠ 0 := by
    intro h0
    have hA0 : A = 0 := zero_dvd_iff.mp (h0 ▸ gcd_dvd_left A B)
    have hB0 : B = 0 := zero_dvd_iff.mp (h0 ▸ gcd_dvd_right A B)
    exact hAB.elim (fun h ↦ h hA0) (fun h ↦ h hB0)
  exact hD_deg.trans (Polynomial.natDegree_le_of_dvd (dvd_gcd hDA hDB) hgcd_ne)

end ResultantAndGauss

section HasseDerivAndMultiplicity

/-- The `(e₁, e₂)`-th bivariate Hasse--Schmidt derivative on `R[X][Y]` as an `R`-linear map,
applying `Polynomial.hasseDeriv e₂` in the outer indeterminate `Y` and `Polynomial.hasseDeriv e₁`
coefficientwise in the inner indeterminate `X`. -/
def bivarHasseDeriv {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) : R[X][Y] →ₗ[R] R[X][Y] :=
  (Polynomial.lsum fun j ↦
    ((Polynomial.monomial j).restrictScalars R).comp (Polynomial.hasseDeriv e₁)).comp
    ((Polynomial.hasseDeriv e₂).restrictScalars R)

/-- Unapplied unfolding equation for `Polynomial.Bivariate.bivarHasseDeriv`. -/
theorem bivarHasseDeriv_def {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) :
    bivarHasseDeriv (R := R) e₁ e₂ =
      (Polynomial.lsum fun j ↦
        ((Polynomial.monomial j).restrictScalars R).comp (Polynomial.hasseDeriv e₁)).comp
        ((Polynomial.hasseDeriv e₂).restrictScalars R) := by
  rfl

/-- Outer coefficient formula for `Polynomial.Bivariate.bivarHasseDeriv` in terms of
`Polynomial.hasseDeriv`. -/
@[simp, grind =]
theorem coeff_bivarHasseDeriv {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) (Q : R[X][Y]) (j : ℕ) :
    (bivarHasseDeriv e₁ e₂ Q).coeff j =
      Polynomial.hasseDeriv e₁ ((Polynomial.hasseDeriv e₂ Q).coeff j) := by
  set P := Polynomial.hasseDeriv e₂ Q
  change (P.sum fun k c ↦ monomial k (Polynomial.hasseDeriv e₁ c)).coeff j =
    Polynomial.hasseDeriv e₁ (P.coeff j)
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Polynomial.coeff_monomial, hkj]
    · exact fun hnot ↦ absurd hj hnot
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hj, map_zero]
    intro k hk
    have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
    simp [Polynomial.coeff_monomial, hkj]

/-- Full bivariate coefficient formula for `Polynomial.Bivariate.bivarHasseDeriv`. -/
theorem coeff_coeff_bivarHasseDeriv {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) (Q : R[X][Y])
    (j i : ℕ) :
    ((bivarHasseDeriv e₁ e₂ Q).coeff j).coeff i =
      ((i + e₁).choose e₁ : R) *
        (((j + e₂).choose e₂ : R) * (Q.coeff (j + e₂)).coeff (i + e₁)) := by
  rw [coeff_bivarHasseDeriv, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff]
  have hsmul : ((j + e₂).choose e₂ : R[X]) * Q.coeff (j + e₂) =
      (j + e₂).choose e₂ • Q.coeff (j + e₂) := by
    rw [nsmul_eq_mul]
  rw [hsmul, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]

@[simp, grind =]
theorem bivarHasseDeriv_zero_left {R : Type*} [CommSemiring R] (e₂ : ℕ) (Q : R[X][Y]) :
    bivarHasseDeriv 0 e₂ Q = Polynomial.hasseDeriv e₂ Q := by
  ext j i
  rw [coeff_bivarHasseDeriv, Polynomial.hasseDeriv_zero']

/-- The `(0, 0)`-th bivariate Hasse derivative is the identity on `R[X][Y]`. -/
@[grind =] theorem bivarHasseDeriv_zero_zero {R : Type*} [CommSemiring R] (Q : R[X][Y]) :
    bivarHasseDeriv 0 0 Q = Q := by
  rw [bivarHasseDeriv_zero_left, Polynomial.hasseDeriv_zero']

/-- Swapping indeterminates conjugates `bivarHasseDeriv e₁ e₂` to `bivarHasseDeriv e₂ e₁`. -/
theorem swap_bivarHasseDeriv {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) (Q : R[X][Y]) :
    swap (bivarHasseDeriv e₁ e₂ Q) = bivarHasseDeriv e₂ e₁ (swap Q) := by
  ext j i
  rw [coeff_coeff_swap, coeff_coeff_bivarHasseDeriv, coeff_coeff_bivarHasseDeriv,
    coeff_coeff_swap]
  ring

/-- Differentiating purely in `X` (`e₂ = 0`) equals `swap (Polynomial.hasseDeriv e₁ (swap Q))`. -/
theorem bivarHasseDeriv_zero_right {R : Type*} [CommSemiring R] (e₁ : ℕ) (Q : R[X][Y]) :
    bivarHasseDeriv e₁ 0 Q = swap (Polynomial.hasseDeriv e₁ (swap Q)) := by
  rw [← bivarHasseDeriv_zero_left e₁ (swap Q), ← swap_bivarHasseDeriv, swap_swap_apply]

/-- The `(0, 1)`-st bivariate Hasse derivative equals outer `Y`-derivation `derivative`. -/
@[grind =] theorem bivarHasseDeriv_zero_one_eq_derivative {R : Type*} [CommSemiring R]
    (Q : R[X][Y]) : bivarHasseDeriv 0 1 Q = Polynomial.derivative Q := by
  rw [bivarHasseDeriv_zero_left, Polynomial.hasseDeriv_one']

@[simp, grind =]
theorem bivarHasseDeriv_monomial {R : Type*} [CommSemiring R] (e₁ e₂ j : ℕ) (f : R[X]) :
    bivarHasseDeriv e₁ e₂ (monomial j f) =
      monomial (j - e₂) ((j.choose e₂ : R[X]) * Polynomial.hasseDeriv e₁ f) := by
  ext k i
  rw [coeff_bivarHasseDeriv, Polynomial.hasseDeriv_monomial]
  have hlin : Polynomial.hasseDeriv e₁ ((j.choose e₂ : R[X]) * f) =
      (j.choose e₂ : R[X]) * Polynomial.hasseDeriv e₁ f := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  simp only [Polynomial.coeff_monomial_apply]
  split_ifs with hk
  · rw [hlin]
  · simp

@[simp, grind =]
theorem bivarHasseDeriv_C {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) (f : R[X]) :
    bivarHasseDeriv e₁ e₂ (C f) =
      if e₂ = 0 then C (Polynomial.hasseDeriv e₁ f) else 0 := by
  rw [← Polynomial.monomial_zero_left, bivarHasseDeriv_monomial, Nat.zero_sub]
  rcases eq_or_ne e₂ 0 with rfl | he₂
  · simp [Polynomial.monomial_zero_left]
  · simp [he₂, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero he₂)]

/-- Compatibility of `Polynomial.Bivariate.bivarHasseDeriv` with `MvPolynomial.hasseDeriv` along
`Polynomial.Bivariate.equivMvPolynomial`. -/
theorem bivarHasseDeriv_comm {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) (Q : R[X][Y]) :
    equivMvPolynomial R (bivarHasseDeriv e₁ e₂ Q) =
      MvPolynomial.hasseDeriv (Finsupp.single 0 e₁ + Finsupp.single 1 e₂)
        (equivMvPolynomial R Q) := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial j f =>
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      simp only [map_add, hf₁, hf₂]
    | monomial i r =>
      have hmv : ∀ (b a : ℕ) (c : R),
          equivMvPolynomial R (monomial b (monomial a c)) =
            MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
        intro b a c
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, equivMvPolynomial_C_C, equivMvPolynomial_C_X,
          equivMvPolynomial_X]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
      rw [bivarHasseDeriv_monomial, Polynomial.hasseDeriv_monomial, ← C_eq_natCast,
        Polynomial.C_mul_monomial, hmv, hmv, MvPolynomial.hasseDeriv_monomial]
      set d : Fin 2 →₀ ℕ := Finsupp.single 0 e₁ + Finsupp.single 1 e₂
      set m : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
      have hsub : m - d = Finsupp.single 0 (i - e₁) + Finsupp.single 1 (j - e₂) := by
        ext k
        fin_cases k <;> simp [m, d]
      have hprod : (d.prod fun k c ↦ (m k).choose c) = i.choose e₁ * j.choose e₂ := by
        rw [Finsupp.prod_fintype d _ (fun k ↦ Nat.choose_zero_right (m k)), Fin.prod_univ_two]
        simp [m, d]
      rw [hsub, hprod]
      push_cast
      ring_nf

/-- Outer `Y`-degree bound `(bivarHasseDeriv e₁ e₂ Q).natDegree ≤ Q.natDegree - e₂`. -/
theorem natDegree_bivarHasseDeriv_le {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) (Q : R[X][Y]) :
    (bivarHasseDeriv e₁ e₂ Q).natDegree ≤ Q.natDegree - e₂ := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_bivarHasseDeriv]
  have hn' : (Polynomial.hasseDeriv e₂ Q).natDegree < n :=
    lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le Q e₂) hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn', map_zero]

/-- Outer `Y`-degree bound `(bivarHasseDeriv 0 e₂ Q).natDegree ≤ Q.natDegree - e₂`. -/
theorem natDegree_bivarHasseDeriv_zero_left_le {R : Type*} [CommSemiring R] (e₂ : ℕ)
    (Q : R[X][Y]) :
    (bivarHasseDeriv 0 e₂ Q).natDegree ≤ Q.natDegree - e₂ :=
  natDegree_bivarHasseDeriv_le 0 e₂ Q

/-- Inner `X`-degree bound `degX (bivarHasseDeriv e₁ e₂ Q) ≤ degX Q - e₁`. -/
theorem degX_bivarHasseDeriv_le {R : Type*} [CommSemiring R] (e₁ e₂ : ℕ) (Q : R[X][Y]) :
    degX (bivarHasseDeriv e₁ e₂ Q) ≤ degX Q - e₁ := by
  rw [← natDegree_swap, swap_bivarHasseDeriv, ← natDegree_swap Q]
  exact natDegree_bivarHasseDeriv_le e₂ e₁ (swap Q)

/-- Sharp weighted-degree drop: whenever `bivarHasseDeriv e₁ e₂ Q ≠ 0`,
`weightedDeg a b (bivarHasseDeriv e₁ e₂ Q) + (a * e₁ + b * e₂) ≤ weightedDeg a b Q`. -/
theorem weightedDeg_bivarHasseDeriv_add_le {R : Type*} [CommSemiring R] (a b e₁ e₂ : ℕ)
    {Q : R[X][Y]} (hne : bivarHasseDeriv e₁ e₂ Q ≠ 0) :
    weightedDeg a b (bivarHasseDeriv e₁ e₂ Q) + (a * e₁ + b * e₂) ≤ weightedDeg a b Q := by
  obtain ⟨j, hj, hsup⟩ :=
    Finset.exists_mem_eq_sup (bivarHasseDeriv e₁ e₂ Q).support
      (Polynomial.support_nonempty.mpr hne)
      (fun k ↦ a * ((bivarHasseDeriv e₁ e₂ Q).coeff k).natDegree + b * k)
  rw [weightedDeg_apply, hsup]
  have hcj_ne : (bivarHasseDeriv e₁ e₂ Q).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  rw [coeff_bivarHasseDeriv, Polynomial.hasseDeriv_coeff] at hcj_ne
  have hlin : Polynomial.hasseDeriv e₁ (((j + e₂).choose e₂ : R[X]) * Q.coeff (j + e₂)) =
      (j + e₂).choose e₂ • Polynomial.hasseDeriv e₁ (Q.coeff (j + e₂)) := by
    rw [← nsmul_eq_mul, map_nsmul]
  rw [hlin] at hcj_ne
  have hhd_ne : Polynomial.hasseDeriv e₁ (Q.coeff (j + e₂)) ≠ 0 := fun h0 ↦ hcj_ne (by simp [h0])
  have hQ_ne : Q.coeff (j + e₂) ≠ 0 := fun h0 ↦ hhd_ne (by simp [h0])
  have he₁_le : e₁ ≤ (Q.coeff (j + e₂)).natDegree := by
    by_contra! hlt
    exact hhd_ne (Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt)
  have hdeg_cj : ((bivarHasseDeriv e₁ e₂ Q).coeff j).natDegree ≤
      (Q.coeff (j + e₂)).natDegree - e₁ := by
    rw [coeff_bivarHasseDeriv, Polynomial.hasseDeriv_coeff, hlin]
    exact (Polynomial.natDegree_smul_le _ _).trans
      (Polynomial.natDegree_hasseDeriv_le (Q.coeff (j + e₂)) e₁)
  have hdeg_add : ((bivarHasseDeriv e₁ e₂ Q).coeff j).natDegree + e₁ ≤
      (Q.coeff (j + e₂)).natDegree := by omega
  calc
    a * ((bivarHasseDeriv e₁ e₂ Q).coeff j).natDegree + b * j + (a * e₁ + b * e₂)
        = a * (((bivarHasseDeriv e₁ e₂ Q).coeff j).natDegree + e₁) + b * (j + e₂) := by ring
    _ ≤ a * (Q.coeff (j + e₂)).natDegree + b * (j + e₂) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left a hdeg_add) _
    _ ≤ weightedDeg a b Q :=
      le_weightedDeg_of_mem_support a b (Polynomial.mem_support_iff.mpr hQ_ne)

/-- Sharp `(1, b)`-weighted degree drop for `Y`-Hasse derivatives: when
`bivarHasseDeriv 0 e₂ Q ≠ 0`,
`weightedDeg 1 b (bivarHasseDeriv 0 e₂ Q) + b * e₂ ≤ weightedDeg 1 b Q`. -/
theorem weightedDeg_bivarHasseDeriv_zero_left_add_le {R : Type*} [CommSemiring R] (b e₂ : ℕ)
    {Q : R[X][Y]} (hne : bivarHasseDeriv 0 e₂ Q ≠ 0) :
    weightedDeg 1 b (bivarHasseDeriv 0 e₂ Q) + b * e₂ ≤ weightedDeg 1 b Q := by
  simpa using weightedDeg_bivarHasseDeriv_add_le 1 b 0 e₂ hne

/-- Unconditional weighted-degree monotonicity under `bivarHasseDeriv`:
`weightedDeg a b (bivarHasseDeriv e₁ e₂ Q) ≤ weightedDeg a b Q`. -/
theorem bivarHasseDeriv_weightedDeg_le {R : Type*} [CommSemiring R] (a b e₁ e₂ : ℕ)
    (Q : R[X][Y]) :
    weightedDeg a b (bivarHasseDeriv e₁ e₂ Q) ≤ weightedDeg a b Q := by
  by_cases hne : bivarHasseDeriv e₁ e₂ Q = 0
  · simp [hne]
  · exact (Nat.le_add_right _ _).trans (weightedDeg_bivarHasseDeriv_add_le a b e₁ e₂ hne)

/-- Bivariate Taylor shift `R`-algebra homomorphism sending `Q(X, Y)` to `Q(X + α, Y + β)`. -/
def bivarTaylor {R : Type*} [CommSemiring R] (α β : R) : R[X][Y] →ₐ[R] R[X][Y] :=
  ((Polynomial.taylorAlgHom (C β : R[X])).restrictScalars R).comp
    (Polynomial.mapAlgHom (Polynomial.taylorAlgHom α))

/-- Unapplied unfolding equation for `Polynomial.Bivariate.bivarTaylor`. -/
theorem bivarTaylor_def {R : Type*} [CommSemiring R] (α β : R) :
    bivarTaylor α β =
      ((Polynomial.taylorAlgHom (C β : R[X])).restrictScalars R).comp
        (Polynomial.mapAlgHom (Polynomial.taylorAlgHom α)) := by
  rfl

/-- Applying `Polynomial.Bivariate.bivarTaylor α β` shifts coefficients in `X` by `α` and shifts
`Y` by `C β`. -/
theorem bivarTaylor_apply {R : Type*} [CommSemiring R] (α β : R) (Q : R[X][Y]) :
    bivarTaylor α β Q =
      Polynomial.taylor (C β) (Q.map (Polynomial.taylorAlgHom α).toRingHom) := by
  rfl

/-- Evaluating `bivarTaylor α β Q` at `(x, y)` equals `Q.evalEval (x + α) (y + β)`. -/
@[simp, grind =]
theorem evalEval_bivarTaylor {R : Type*} [CommSemiring R] (α β x y : R) (Q : R[X][Y]) :
    (bivarTaylor α β Q).evalEval x y = Q.evalEval (x + α) (y + β) := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ =>
    simp only [map_add, Polynomial.evalEval_add, h₁, h₂]
  | monomial j f =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : bivarTaylor α β (C f) = C (Polynomial.taylor α f) := by
      rw [bivarTaylor_apply, Polynomial.map_C, Polynomial.taylor_C]
      rfl
    have hY : bivarTaylor α β Y = Y + C (C β) := by
      rw [bivarTaylor_apply, Polynomial.map_X, Polynomial.taylor_X]
    rw [hC, hY, Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.taylor_eval,
      Polynomial.evalEval_pow, Polynomial.evalEval_add, Polynomial.evalEval_X,
      Polynomial.evalEval_C, Polynomial.eval_C, Polynomial.evalEval_mul, Polynomial.evalEval_C,
      Polynomial.evalEval_pow, Polynomial.evalEval_X]

/-- Taylor shift jet characterization: the `(e₁, e₂)`-coefficient of `bivarTaylor α β Q` equals
`(bivarHasseDeriv e₁ e₂ Q).evalEval α β`. -/
@[simp, grind =]
theorem coeff_coeff_bivarTaylor {R : Type*} [CommSemiring R] (α β : R) (Q : R[X][Y])
    (e₁ e₂ : ℕ) :
    ((bivarTaylor α β Q).coeff e₂).coeff e₁ =
      (bivarHasseDeriv e₁ e₂ Q).evalEval α β := by
  rw [bivarTaylor_apply, Polynomial.taylor_coeff, Polynomial.hasseDeriv_map]
  have hrew : bivarHasseDeriv e₁ e₂ Q = bivarHasseDeriv e₁ 0 (Polynomial.hasseDeriv e₂ Q) := by
    ext k i
    simp
  rw [hrew]
  have haux : ∀ P : R[X][Y],
      (((P.map (Polynomial.taylorAlgHom α).toRingHom).eval (C β)).coeff e₁) =
        (bivarHasseDeriv e₁ 0 P).evalEval α β := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.coeff_add, map_add,
        Polynomial.evalEval_add, h₁, h₂]
    | monomial j p =>
      rw [Polynomial.map_monomial, Polynomial.eval_monomial, ← Polynomial.C_pow,
        Polynomial.coeff_mul_C, bivarHasseDeriv_monomial, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
      have h1 : ((Polynomial.taylorAlgHom α).toRingHom p).coeff e₁ =
          (Polynomial.hasseDeriv e₁ p).eval α :=
        Polynomial.taylor_coeff α p e₁
      rw [h1, Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
        Polynomial.evalEval_X]
  exact haux (Polynomial.hasseDeriv e₂ Q)

/-- Vanishing of `Q : R[X][Y]` at `(α, β) : R × R` with Hasse--Schmidt multiplicity at least `m`:
all bivariate Hasse derivatives of total order `e₁ + e₂ < m` vanish at `(α, β)`. -/
def VanishesWithMult {R : Type*} [CommSemiring R] (Q : R[X][Y]) (α β : R) (m : ℕ) : Prop :=
  ∀ e₁ e₂ : ℕ, e₁ + e₂ < m → (bivarHasseDeriv e₁ e₂ Q).evalEval α β = 0

/-- Unapplied unfolding equation for `Polynomial.Bivariate.VanishesWithMult`. -/
theorem vanishesWithMult_def {R : Type*} [CommSemiring R] :
    VanishesWithMult (R := R) =
      fun Q α β m ↦ ∀ e₁ e₂ : ℕ, e₁ + e₂ < m → (bivarHasseDeriv e₁ e₂ Q).evalEval α β = 0 := by
  rfl

/-- Unfolding characterization of `Polynomial.Bivariate.VanishesWithMult`. -/
theorem vanishesWithMult_iff {R : Type*} [CommSemiring R] {Q : R[X][Y]} {α β : R} {m : ℕ} :
    VanishesWithMult Q α β m ↔
      ∀ e₁ e₂ : ℕ, e₁ + e₂ < m → (bivarHasseDeriv e₁ e₂ Q).evalEval α β = 0 := by
  rfl

/-- Taylor-shift reformulation of `VanishesWithMult`: `Q` vanishes at `(α, β)` with multiplicity
at least `m` iff every coefficient `(e₁, e₂)` of `bivarTaylor α β Q` with `e₁ + e₂ < m` is `0`. -/
theorem vanishesWithMult_iff_bivarTaylor {R : Type*} [CommSemiring R] {Q : R[X][Y]} {α β : R}
    {m : ℕ} :
    VanishesWithMult Q α β m ↔
      ∀ e₁ e₂ : ℕ, e₁ + e₂ < m → ((bivarTaylor α β Q).coeff e₂).coeff e₁ = 0 := by
  rw [vanishesWithMult_iff]
  simp_rw [coeff_coeff_bivarTaylor]

@[simp]
theorem vanishesWithMult_zero {R : Type*} [CommSemiring R] (Q : R[X][Y]) (α β : R) :
    VanishesWithMult Q α β 0 := by
  rw [vanishesWithMult_iff]
  exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)

@[simp]
theorem zero_vanishesWithMult {R : Type*} [CommSemiring R] (α β : R) (m : ℕ) :
    VanishesWithMult (0 : R[X][Y]) α β m := by
  rw [vanishesWithMult_iff]; intro e₁ e₂ _; simp

@[simp]
theorem vanishesWithMult_one_iff {R : Type*} [CommSemiring R] {Q : R[X][Y]} {α β : R} :
    VanishesWithMult Q α β 1 ↔ Q.evalEval α β = 0 := by
  rw [vanishesWithMult_iff]
  refine ⟨fun h ↦ by simpa using h 0 0 Nat.zero_lt_one, fun h e₁ e₂ hlt ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ : e₁ = 0 ∧ e₂ = 0 := by omega
  simpa using h

/-- Monotonicity of `VanishesWithMult` in the multiplicity parameter. -/
theorem vanishesWithMult_mono {R : Type*} [CommSemiring R] {Q : R[X][Y]} {α β : R} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hQ : VanishesWithMult Q α β m₂) :
    VanishesWithMult Q α β m₁ := by
  rw [vanishesWithMult_iff] at hQ ⊢
  exact fun e₁ e₂ hlt ↦ hQ e₁ e₂ (lt_of_lt_of_le hlt hm)

/-- Vanishing with multiplicity `1 ≤ m` implies `Q.evalEval α β = 0`. -/
theorem VanishesWithMult.evalEval_eq_zero {R : Type*} [CommSemiring R] {Q : R[X][Y]} {α β : R}
    {m : ℕ} (hQ : VanishesWithMult Q α β m) (hm : 1 ≤ m) :
    Q.evalEval α β = 0 :=
  vanishesWithMult_one_iff.mp (vanishesWithMult_mono hm hQ)

/-- Closure of `VanishesWithMult` under addition. -/
theorem vanishesWithMult_add {R : Type*} [CommSemiring R] {Q₁ Q₂ : R[X][Y]} {α β : R} {m : ℕ}
    (h₁ : VanishesWithMult Q₁ α β m) (h₂ : VanishesWithMult Q₂ α β m) :
    VanishesWithMult (Q₁ + Q₂) α β m := by
  rw [vanishesWithMult_iff] at h₁ h₂ ⊢
  intro e₁ e₂ hlt
  rw [map_add, Polynomial.evalEval_add, h₁ e₁ e₂ hlt, h₂ e₁ e₂ hlt, add_zero]

/-- Closure of `VanishesWithMult` under scalar multiplication. -/
theorem vanishesWithMult_smul {R : Type*} [CommSemiring R] {Q : R[X][Y]} {α β : R} {m : ℕ}
    (c : R) (hQ : VanishesWithMult Q α β m) :
    VanishesWithMult (c • Q) α β m := by
  rw [vanishesWithMult_iff] at hQ ⊢
  intro e₁ e₂ hlt
  rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R R[X] R[X][Y],
    Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, Polynomial.evalEval_mul,
    Polynomial.evalEval_C, Polynomial.eval_C, hQ e₁ e₂ hlt, mul_zero]

/-- Closure of `VanishesWithMult` under negation over a commutative ring. -/
theorem vanishesWithMult_neg {R : Type*} [CommRing R] {Q : R[X][Y]} {α β : R} {m : ℕ}
    (hQ : VanishesWithMult Q α β m) :
    VanishesWithMult (-Q) α β m := by
  simpa using vanishesWithMult_smul (-1 : R) hQ

/-- Closure of `VanishesWithMult` under subtraction over a commutative ring. -/
theorem vanishesWithMult_sub {R : Type*} [CommRing R] {Q₁ Q₂ : R[X][Y]} {α β : R} {m : ℕ}
    (h₁ : VanishesWithMult Q₁ α β m) (h₂ : VanishesWithMult Q₂ α β m) :
    VanishesWithMult (Q₁ - Q₂) α β m := by
  rw [sub_eq_add_neg]
  exact vanishesWithMult_add h₁ (vanishesWithMult_neg h₂)

/-- Superadditivity of vanishing multiplicity under multiplication: if `Q₁` vanishes at `(α, β)`
with multiplicity `m₁` and `Q₂` vanishes at `(α, β)` with multiplicity `m₂`, then `Q₁ * Q₂`
vanishes at `(α, β)` with multiplicity `m₁ + m₂`. -/
theorem vanishesWithMult_mul {R : Type*} [CommSemiring R] {Q₁ Q₂ : R[X][Y]} {α β : R}
    {m₁ m₂ : ℕ} (h₁ : VanishesWithMult Q₁ α β m₁) (h₂ : VanishesWithMult Q₂ α β m₂) :
    VanishesWithMult (Q₁ * Q₂) α β (m₁ + m₂) := by
  rw [vanishesWithMult_iff_bivarTaylor] at h₁ h₂ ⊢
  intro e₁ e₂ hlt
  rw [map_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun jj hjj ↦ ?_
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ii hii ↦ ?_
  have hj_sum : jj.1 + jj.2 = e₂ := Finset.mem_antidiagonal.mp hjj
  have hi_sum : ii.1 + ii.2 = e₁ := Finset.mem_antidiagonal.mp hii
  by_cases hleft : ii.1 + jj.1 < m₁
  · rw [h₁ ii.1 jj.1 hleft, zero_mul]
  · rw [h₂ ii.2 jj.2 (by omega), mul_zero]

/-- Characteristic-free Guruswami--Sudan multiplicity divisibility lemma: over any commutative
ring `R`, if `Q : R[X][Y]` vanishes at `(α, f.eval α)` with Hasse multiplicity `m`, then
`(X - C α) ^ m` divides `Q.eval f` in `R[X]`. -/
theorem X_sub_C_pow_dvd_eval_of_vanishesWithMult {R : Type*} [CommRing R] {Q : R[X][Y]}
    {f : R[X]} {α : R} {m : ℕ} (hQ : VanishesWithMult Q α (f.eval α) m) :
    (Polynomial.X - Polynomial.C α) ^ m ∣ Q.eval f := by
  let φ : R[X] →+* R[X] := (Polynomial.taylorAlgHom α).toRingHom
  have hφ_eval_all : ∀ P : R[X][Y], φ (P.eval f) = (P.map φ).eval (φ f) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ => simp only [Polynomial.eval_add, Polynomial.map_add, map_add, h₁, h₂]
    | monomial j p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
        map_pow]
  have hcoeff0 : (f.taylor α - C (f.eval α)).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.taylor_coeff_zero, Polynomial.coeff_C_zero, sub_self]
  obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
  have hφf : φ f = X * g + C (f.eval α) :=
    sub_eq_iff_eq_add.mp hg
  have htaylor_eq : (Q.eval f).taylor α = (bivarTaylor α (f.eval α) Q).eval (X * g) := by
    change φ (Q.eval f) = _
    rw [hφ_eval_all Q, hφf, bivarTaylor_apply, Polynomial.taylor_eval]
  set T : R[X][Y] := bivarTaylor α (f.eval α) Q
  have hT_zero : ∀ e₁ e₂ : ℕ, e₁ + e₂ < m → (T.coeff e₂).coeff e₁ = 0 :=
    vanishesWithMult_iff_bivarTaylor.mp hQ
  have hdvd_shift : (X : R[X]) ^ m ∣ (Q.eval f).taylor α := by
    rw [htaylor_eq, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.dvd_sum fun e₂ _ ↦ ?_
    rw [← (T.coeff e₂).sum_monomial_eq, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.dvd_sum fun e₁ _ ↦ ?_
    by_cases hlt : e₁ + e₂ < m
    · rw [hT_zero e₁ e₂ hlt, Polynomial.monomial_zero_right, zero_mul]
      exact dvd_zero _
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow]
      have hrew : C ((T.coeff e₂).coeff e₁) * X ^ e₁ * (X ^ e₂ * g ^ e₂) =
          X ^ (e₁ + e₂) * (C ((T.coeff e₂).coeff e₁) * g ^ e₂) := by
        rw [pow_add]; ring
      rw [hrew]
      exact (pow_dvd_pow X (Nat.not_lt.mp hlt)).trans (dvd_mul_right _ _)
  rcases hdvd_shift with ⟨q, hq⟩
  refine ⟨Polynomial.taylor (-α) q, ?_⟩
  have hinv := congr_arg (Polynomial.taylor (-α)) hq
  rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero, Polynomial.taylor_mul,
    Polynomial.taylor_X_pow, Polynomial.C_neg, ← sub_eq_add_neg] at hinv
  exact hinv

/-- Over a field `F`, if `Q : F[X][Y]` vanishes at `(α, f.eval α)` with multiplicity `m α` for
every `α` in a finite set `S : Finset F`, `f.natDegree ≤ b`, and
`weightedDeg 1 b Q < ∑ α ∈ S, m α`, then `Q.eval f = 0`. -/
theorem eval_eq_zero_of_sum_vanishesWithMult_gt_weightedDeg {F : Type*} [Field F] {Q : F[X][Y]}
    {f : F[X]} {b : ℕ} (S : Finset F) (m : F → ℕ) (hf : f.natDegree ≤ b)
    (hmult : ∀ α ∈ S, VanishesWithMult Q α (f.eval α) (m α))
    (hdeg : weightedDeg 1 b Q < ∑ α ∈ S, m α) :
    Q.eval f = 0 := by
  have hcop : Set.Pairwise (S : Set F)
      fun α₁ α₂ ↦ IsCoprime ((X - C α₁ : F[X]) ^ m α₁) ((X - C α₂ : F[X]) ^ m α₂) :=
    fun α₁ _ α₂ _ hne ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
  have hprod_dvd : (∏ α ∈ S, (X - C α : F[X]) ^ m α) ∣ Q.eval f :=
    Finset.prod_dvd_of_coprime hcop fun α hα ↦
      X_sub_C_pow_dvd_eval_of_vanishesWithMult (hmult α hα)
  have hprod_deg : (∏ α ∈ S, (X - C α : F[X]) ^ m α).natDegree = ∑ α ∈ S, m α := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ ↦ (Polynomial.monic_X_sub_C α).pow (m α))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hlc : (X - C α : F[X]).leadingCoeff ^ m α ≠ 0 := by
      rw [(Polynomial.monic_X_sub_C α).leadingCoeff, one_pow]
      exact one_ne_zero
    rw [Polynomial.natDegree_pow' hlc, Polynomial.natDegree_X_sub_C, mul_one]
  by_contra hne0
  have hle1 : ∑ α ∈ S, m α ≤ (Q.eval f).natDegree :=
    hprod_deg ▸ Polynomial.natDegree_le_of_dvd hprod_dvd hne0
  have hle2 : (Q.eval f).natDegree ≤ weightedDeg 1 b Q := natDegree_eval_le_weightedDeg Q hf
  omega

/-- Guruswami--Sudan interpolation-to-factorization theorem over any field `F`: if `Q : F[X][Y]`
vanishes at `(α, f.eval α)` with multiplicity `m α` across `S : Finset F`, `f.natDegree ≤ b`, and
`weightedDeg 1 b Q < ∑ α ∈ S, m α`, then the linear factor `Y - C f` divides `Q` in `F[X][Y]`. -/
theorem Y_sub_C_dvd_of_sum_vanishesWithMult_gt_weightedDeg {F : Type*} [Field F] {Q : F[X][Y]}
    {f : F[X]} {b : ℕ} (S : Finset F) (m : F → ℕ) (hf : f.natDegree ≤ b)
    (hmult : ∀ α ∈ S, VanishesWithMult Q α (f.eval α) (m α))
    (hdeg : weightedDeg 1 b Q < ∑ α ∈ S, m α) :
    Y - C f ∣ Q :=
  Polynomial.dvd_iff_isRoot.mpr
    (eval_eq_zero_of_sum_vanishesWithMult_gt_weightedDeg S m hf hmult hdeg)

end HasseDerivAndMultiplicity

section Witnesses

/-- Explicit sharpness witness for `natDegree_resultant_le` and `natDegree_resultant_degX_le` over
any nontrivial commutative ring `R`: for `g = bivarX * Y ^ 2 + 1` (`d₁ = 2`, `e₁ = 1`) and
`h = Y - bivarX` (`d₂ = 1`, `e₂ = 1`), `Polynomial.resultant g h = X ^ 3 + 1` attains the upper
bound `d₂ * e₁ + d₁ * e₂ = 3` with equality. -/
theorem natDegree_resultant_sharp_witness {R : Type*} [CommRing R] [Nontrivial R] :
    let g : R[X][Y] := bivarX * Y ^ 2 + 1
    let h : R[X][Y] := Y - bivarX
    g.natDegree = 2 ∧ degX g = 1 ∧ h.natDegree = 1 ∧ degX h = 1 ∧
      (Polynomial.resultant g h).natDegree = h.natDegree * degX g + g.natDegree * degX h ∧
      (Polynomial.resultant g h).natDegree = 3 := by
  dsimp only
  set g : R[X][Y] := bivarX * Y ^ 2 + 1
  set h : R[X][Y] := Y - bivarX
  have hg_eq : g = C X * Y ^ 2 + C 1 := by simp [g, bivarX_def]
  have hh_eq : h = Y - C X := by simp [h, bivarX_def]
  have hg_deg : g.natDegree = 2 := by
    rw [hg_eq, Polynomial.C_mul_X_pow_eq_monomial]
    have hm_deg : (monomial 2 (X : R[X])).natDegree = 2 :=
      Polynomial.natDegree_monomial_eq 2 Polynomial.X_ne_zero
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hm_deg
    · simp [hm_deg]
  have hh_deg : h.natDegree = 1 := hh_eq ▸ Polynomial.natDegree_X_sub_C X
  have hg_degX : degX g = 1 := by
    apply le_antisymm
    · rw [hg_eq]
      refine (degX_add_le _ _).trans ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial, degX_monomial, degX_C, Polynomial.natDegree_X,
        Polynomial.natDegree_one]
      omega
    · have hc2 : g.coeff 2 = X := by
        rw [hg_eq, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_add,
          Polynomial.coeff_monomial_same, Polynomial.coeff_C_of_ne_zero (by decide), add_zero]
      have hle := coeff_natDegree_le_degX g 2
      rwa [hc2, Polynomial.natDegree_X] at hle
  have hh_degX : degX h = 1 := by
    apply le_antisymm
    · rw [hh_eq]
      refine (degX_sub_le _ _).trans ?_
      rw [degX_Y, degX_C, Polynomial.natDegree_X]
      omega
    · have hc0 : h.coeff 0 = -X := by
        rw [hh_eq, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
      have hle := coeff_natDegree_le_degX h 0
      rwa [hc0, Polynomial.natDegree_neg, Polynomial.natDegree_X] at hle
  have hres_eq : Polynomial.resultant g h = X ^ 3 + 1 := by
    change Polynomial.resultant g h g.natDegree h.natDegree = X ^ 3 + 1
    rw [hh_deg, hh_eq, Polynomial.resultant_X_sub_C_right g g.natDegree X le_rfl, hg_deg, hg_eq]
    simp only [even_two, Even.neg_one_pow, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hres_deg : (X ^ 3 + 1 : R[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; decide
  refine ⟨hg_deg, hg_degX, hh_deg, hh_degX, ?_, ?_⟩
  · rw [hres_eq, hres_deg, hg_deg, hg_degX, hh_deg, hh_degX]
  · rw [hres_eq, hres_deg]

/-- Concrete instantiation of `natDegree_resultant_sharp_witness` over `ZMod 2`. -/
theorem natDegree_resultant_sharp_zmod2 :
    let g : (ZMod 2)[X][Y] := bivarX * Y ^ 2 + 1
    let h : (ZMod 2)[X][Y] := Y - bivarX
    (Polynomial.resultant g h).natDegree = 3 ∧
      (Polynomial.resultant g h).natDegree = h.natDegree * degX g + g.natDegree * degX h := by
  obtain ⟨_, _, _, _, heq, h3⟩ := natDegree_resultant_sharp_witness (R := ZMod 2)
  exact ⟨h3, heq⟩

/-- Positive-characteristic (`ZMod 2`) non-vacuity witness for `VanishesWithMult` and
`X_sub_C_pow_dvd_eval_of_vanishesWithMult`: `Q = (bivarX - 1) ^ 2 + (Y - 1) ^ 2` vanishes at
`(1, 1)` with multiplicity `2`, and evaluating along `f = X ^ 2 : (ZMod 2)[X]` yields a nonzero
polynomial divisible by `(X - 1) ^ 2`. -/
theorem vanishesWithMult_zmod2_witness :
    let Q : (ZMod 2)[X][Y] := (bivarX - 1) ^ 2 + (Y - 1) ^ 2
    let f : (ZMod 2)[X] := X ^ 2
    VanishesWithMult Q 1 (f.eval 1) 2 ∧
      (X - C (1 : ZMod 2)) ^ 2 ∣ Q.eval f ∧
      Q.eval f ≠ 0 := by
  dsimp only
  set Q : (ZMod 2)[X][Y] := (bivarX - 1) ^ 2 + (Y - 1) ^ 2
  set f : (ZMod 2)[X] := X ^ 2
  have hf1 : f.eval 1 = 1 := by simp [f]
  have hbX : VanishesWithMult (bivarX - 1 : (ZMod 2)[X][Y]) 1 1 1 := by simp
  have hY : VanishesWithMult (Y - 1 : (ZMod 2)[X][Y]) 1 1 1 := by simp
  have hQ_mult : VanishesWithMult Q 1 (f.eval 1) 2 := by
    rw [hf1]
    have h1 : VanishesWithMult ((bivarX - 1 : (ZMod 2)[X][Y]) ^ 2) 1 1 (1 + 1) := by
      simpa only [sq] using vanishesWithMult_mul hbX hbX
    have h2 : VanishesWithMult ((Y - 1 : (ZMod 2)[X][Y]) ^ 2) 1 1 (1 + 1) := by
      simpa only [sq] using vanishesWithMult_mul hY hY
    exact vanishesWithMult_add h1 h2
  refine ⟨hQ_mult, X_sub_C_pow_dvd_eval_of_vanishesWithMult hQ_mult, ?_⟩
  intro hzero
  have htwo0 : (2 : (ZMod 2)[X]) = 0 := by
    change ((2 : ℕ) : (ZMod 2)[X]) = 0
    rw [← Polynomial.C_eq_natCast, ZMod.natCast_self 2, map_zero]
  have hc4 : (Q.eval f).coeff 4 = 1 := by
    have heval : Q.eval f = X ^ 4 + X ^ 2 := by
      have h1 : Q.eval f = (X - 1) ^ 2 + (X ^ 2 - 1) ^ 2 := by simp [Q, f, bivarX_def]
      have h2 : ((X : (ZMod 2)[X]) - 1) ^ 2 + (X ^ 2 - 1) ^ 2 =
          X ^ 4 + X ^ 2 - 2 * X ^ 2 - 2 * X + 2 * 1 := by ring
      rw [h1, h2, htwo0]; ring
    rw [heval, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]; decide
  rw [hzero, Polynomial.coeff_zero] at hc4
  exact zero_ne_one hc4

/-- Positive-characteristic (`ZMod 2`) sharpness witness: `P = Y ^ 2 : (ZMod 2)[X][Y]` has
identically zero first formal partial derivative `Polynomial.derivative P = 0` and satisfies
`VanishesWithMult P 0 0 2`, yet fails `VanishesWithMult P 0 0 3` because
`bivarHasseDeriv 0 2 P = 1`, and `(X - 0) ^ 3` does not divide `P.eval X = X ^ 2`. -/
theorem vanishesWithMult_zmod2_sharp_witness :
    let P : (ZMod 2)[X][Y] := Y ^ 2
    Polynomial.derivative P = 0 ∧
      VanishesWithMult P 0 0 2 ∧
      ¬ VanishesWithMult P 0 0 3 ∧
      ¬ ((X - C (0 : ZMod 2)) ^ 3 ∣ P.eval X) := by
  dsimp only
  set P : (ZMod 2)[X][Y] := Y ^ 2
  have hderiv : Polynomial.derivative P = 0 := by
    change Polynomial.derivative (Y ^ 2 : (ZMod 2)[X][Y]) = 0
    rw [Polynomial.derivative_X_pow]
    have h2 : C ((2 : ℕ) : (ZMod 2)[X]) = (0 : (ZMod 2)[X][Y]) := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self 2, map_zero, map_zero]
    rw [h2, zero_mul]
  have hY0 : VanishesWithMult (Y : (ZMod 2)[X][Y]) 0 0 1 := by simp
  have hmult2 : VanishesWithMult P 0 0 2 := by
    simpa only [P, sq] using vanishesWithMult_mul hY0 hY0
  have hnot3 : ¬ VanishesWithMult P 0 0 3 := by
    intro h3
    have h02 := (vanishesWithMult_iff.mp h3) 0 2 (by decide)
    rw [bivarHasseDeriv_zero_left] at h02
    have hhasse : Polynomial.hasseDeriv 2 P = 1 := by
      change Polynomial.hasseDeriv 2 (Y ^ 2 : (ZMod 2)[X][Y]) = 1
      rw [← one_mul (Y ^ 2 : (ZMod 2)[X][Y]), ← Polynomial.C_1, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.hasseDeriv_monomial]
      simp
    rw [hhasse, Polynomial.evalEval_one] at h02
    exact one_ne_zero h02
  have hnot_dvd : ¬ ((X - C (0 : ZMod 2)) ^ 3 ∣ P.eval X) := by
    rintro ⟨q, hq⟩
    simp only [P, map_zero, sub_zero, Polynomial.eval_pow, Polynomial.eval_X] at hq
    have hc2 := congr_arg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hq
    rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_mul] at hc2
    have hsum0 : ∑ x ∈ Finset.antidiagonal 2,
        ((X : (ZMod 2)[X]) ^ 3).coeff x.1 * q.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x.1 ≠ 3 := by have := Finset.mem_antidiagonal.mp hx; omega
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hx1, zero_mul]
    rw [hsum0] at hc2
    exact one_ne_zero hc2
  exact ⟨hderiv, hmult2, hnot3, hnot_dvd⟩

end Witnesses

end Polynomial.Bivariate

end
