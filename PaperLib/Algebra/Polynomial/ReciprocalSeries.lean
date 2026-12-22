module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.RingTheory.PowerSeries.Basic

import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst

/-!
# Fixed-Degree Reciprocal Polynomials, Graded Reciprocity, and Nilpotent Perturbation Series

This module develops fixed-degree palindromic polynomials `Polynomial.IsReciprocalAt`,
graded-reciprocal bivariate polynomials `Polynomial.IsGradedReciprocal`, and the
nilpotent-perturbation denominator-clearing polynomial `Polynomial.nilpotentNum` for power
series `∑_{n ≥ 1} [s^g](h(s)^n) t^n`.

## Main declarations

* `Polynomial.IsReciprocalAt`: fixed-degree palindromic predicate
  `f.natDegree ≤ d ∧ ∀ k ≤ d, f.coeff k = f.coeff (d - k)`, with `_def`, `_iff`,
  `isReciprocalAt_iff_reflect`, `isReciprocalAt_iff_coeff_eq_ite`, bridge to
  `Polynomial.IsSelfReciprocal`, algebraic closure under `+`, `-`, `•`, `*`, `^`, `∏`, `map`,
  monomial shifts, `divX`, and functional equations on units and semifields.
* `Polynomial.IsGradedReciprocal`: graded-reciprocal predicate on `(Polynomial R)[X]` of weight
  `w : ℕ` (`∀ j, (P.coeff j).IsReciprocalAt (w * j)`), closed under ring operations, powers,
  finite products, and `divX` extraction.
* `Polynomial.nilpotentNum`: explicit numerator polynomial of degree `≤ g - 1` clearing the
  denominator `(1 - χ t)^(g + 1)` of `∑_{n ≥ 1} [s^g](h(s)^n) t^n` for `1 ≤ g`, via
  `Polynomial.one_sub_const_mul_X_pow_mul_powCoeffSeries`.
* `Polynomial.isReciprocalAt_coeff_nilpotentNum`: graded reciprocity preservation through
  `Polynomial.nilpotentNum` over `PowerSeries R[X]`.
* Non-vacuity, non-tautology, and sharpness witnesses over nontrivial semirings, rings, and `ℤ`.
-/

@[expose] public section

namespace Polynomial

section IsReciprocalAtSemiring

variable {R : Type*} [Semiring R] {f g : R[X]} {d d₁ d₂ : ℕ}

/-- A polynomial `f : R[X]` is *reciprocal at degree `d`* (palindromic of formal degree `d`) if
`f.natDegree ≤ d` and `f.coeff k = f.coeff (d - k)` for every `k ≤ d`. Unlike
`Polynomial.IsSelfReciprocal`, this allows `f.coeff 0 = 0` and `f.natDegree < d`. -/
def IsReciprocalAt (f : R[X]) (d : ℕ) : Prop :=
  f.natDegree ≤ d ∧ ∀ k ≤ d, f.coeff k = f.coeff (d - k)

/-- Unapplied definitional unfolding of `Polynomial.IsReciprocalAt`. -/
theorem isReciprocalAt_def :
    IsReciprocalAt (R := R) = fun f d ↦ f.natDegree ≤ d ∧ ∀ k ≤ d, f.coeff k = f.coeff (d - k) :=
  rfl

/-- Characterization of `Polynomial.IsReciprocalAt` by degree bound and coefficient symmetry. -/
@[grind =]
theorem isReciprocalAt_iff :
    f.IsReciprocalAt d ↔ f.natDegree ≤ d ∧ ∀ k ≤ d, f.coeff k = f.coeff (d - k) := Iff.rfl

/-- A polynomial satisfying `f.IsReciprocalAt d` has natural degree at most `d`. -/
theorem IsReciprocalAt.natDegree_le (hf : f.IsReciprocalAt d) : f.natDegree ≤ d := hf.1

/-- For `f.IsReciprocalAt d` and `k ≤ d`, the `k`-th and `(d - k)`-th coefficients agree. -/
theorem IsReciprocalAt.coeff_sub (hf : f.IsReciprocalAt d) {k : ℕ} (hk : k ≤ d) :
    f.coeff k = f.coeff (d - k) := hf.2 k hk

/-- For `f.IsReciprocalAt d`, the formal top coefficient `f.coeff d` equals `f.coeff 0`. -/
theorem IsReciprocalAt.coeff_top_eq_coeff_zero (hf : f.IsReciprocalAt d) :
    f.coeff d = f.coeff 0 := by simpa using hf.coeff_sub le_rfl

/-- If `f.IsReciprocalAt d`, then `f` is fixed by `Polynomial.reflect d`. -/
theorem IsReciprocalAt.reflect_eq (hf : f.IsReciprocalAt d) : f.reflect d = f := by
  ext k; by_cases hk : k ≤ d
  · rw [coeff_reflect, revAt_le hk, ← hf.coeff_sub hk]
  · rw [coeff_reflect, revAt_eq_self_of_lt (not_le.mp hk)]

/-- Equivalence between `f.IsReciprocalAt d` and `f.natDegree ≤ d ∧ f.reflect d = f`. -/
theorem isReciprocalAt_iff_reflect : f.IsReciprocalAt d ↔ f.natDegree ≤ d ∧ f.reflect d = f := by
  refine ⟨fun hf ↦ ⟨hf.natDegree_le, hf.reflect_eq⟩, fun ⟨hdeg, href⟩ ↦ ⟨hdeg, fun k hk ↦ ?_⟩⟩
  conv_lhs => rw [← href]
  rw [coeff_reflect, revAt_le hk]

/-- Piecewise coefficient characterization of `Polynomial.IsReciprocalAt`. -/
theorem isReciprocalAt_iff_coeff_eq_ite :
    f.IsReciprocalAt d ↔ ∀ k, f.coeff k = if k ≤ d then f.coeff (d - k) else 0 := by
  refine ⟨fun hf k ↦ ?_, fun h ↦ ?_⟩
  · split_ifs with hk
    · exact hf.coeff_sub hk
    · exact coeff_eq_zero_of_natDegree_lt (hf.natDegree_le.trans_lt (not_le.mp hk))
  · refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [h k, ite_eq_right (not_le.mpr hk)]
    · rw [h k, ite_eq_left hk]

/-- Every self-reciprocal polynomial `f : R[X]` is reciprocal at its own `natDegree`. -/
theorem IsSelfReciprocal.isReciprocalAt (hp : f.IsSelfReciprocal) :
    f.IsReciprocalAt f.natDegree := ⟨le_rfl, fun _ hk ↦ hp.coeff_natDegree_sub hk⟩

/-- When `f.natDegree = d`, `f.IsReciprocalAt d` coincides with `f.IsSelfReciprocal`. -/
theorem isReciprocalAt_iff_isSelfReciprocal (hd : f.natDegree = d) :
    f.IsReciprocalAt d ↔ f.IsSelfReciprocal := by
  rw [isReciprocalAt_iff, isSelfReciprocal_iff_coeff, hd]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩

/-- If `f.IsReciprocalAt d` and `f.coeff 0 ≠ 0`, then `f.natDegree = d`. -/
theorem IsReciprocalAt.natDegree_eq_of_coeff_zero_ne_zero (hf : f.IsReciprocalAt d)
    (h0 : f.coeff 0 ≠ 0) : f.natDegree = d :=
  le_antisymm hf.natDegree_le (le_natDegree_of_ne_zero (by rwa [hf.coeff_top_eq_coeff_zero]))

/-- If `f.IsReciprocalAt d` and `f.coeff 0 ≠ 0`, then `f.IsSelfReciprocal`. -/
theorem IsReciprocalAt.isSelfReciprocal_of_coeff_zero_ne_zero (hf : f.IsReciprocalAt d)
    (h0 : f.coeff 0 ≠ 0) : f.IsSelfReciprocal :=
  (isReciprocalAt_iff_isSelfReciprocal (hf.natDegree_eq_of_coeff_zero_ne_zero h0)).mp hf

/-- The zero polynomial is reciprocal at every formal degree `d : ℕ`. -/
@[simp] theorem isReciprocalAt_zero : (0 : R[X]).IsReciprocalAt d :=
  ⟨Nat.zero_le d, fun _ _ ↦ by simp⟩

/-- Every constant polynomial `C a : R[X]` is reciprocal at formal degree `0`. -/
@[simp] theorem isReciprocalAt_C_zero (a : R) : (C a).IsReciprocalAt 0 :=
  ⟨(natDegree_C a).le, fun k hk ↦ by obtain rfl := Nat.le_zero.mp hk; rfl⟩

/-- The unit polynomial `1 : R[X]` is reciprocal at formal degree `0`. -/
@[simp] theorem isReciprocalAt_one_zero : (1 : R[X]).IsReciprocalAt 0 := by
  rw [← C_1]; exact isReciprocalAt_C_zero 1

/-- Every monomial `X ^ a : R[X]` is reciprocal at formal degree `2 * a`. -/
theorem isReciprocalAt_X_pow_two_mul (a : ℕ) : (X ^ a : R[X]).IsReciprocalAt (2 * a) := by
  refine ⟨(natDegree_X_pow_le a).trans (by omega), fun k hk ↦ ?_⟩
  rw [coeff_X_pow, coeff_X_pow]; simp [show k = a ↔ 2 * a - k = a by omega]

/-- The linear polynomial `X + 1 : R[X]` is reciprocal at formal degree `1`. -/
theorem isReciprocalAt_X_add_one : (X + 1 : R[X]).IsReciprocalAt 1 := by
  refine ⟨(natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp)), fun k hk ↦ ?_⟩
  rcases k with _ | _ | k <;> first | omega | simp [coeff_one]

/-- The quadratic polynomial `X ^ 2 + 1 : R[X]` is reciprocal at formal degree `2`. -/
theorem isReciprocalAt_X_sq_add_one : (X ^ 2 + 1 : R[X]).IsReciprocalAt 2 := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le 2) (by simp)), fun k hk ↦ ?_⟩
  rcases k with _ | _ | _ | k <;> first | omega | simp [coeff_one]

/-- Sum of two polynomials reciprocal at the same formal degree `d`. -/
theorem IsReciprocalAt.add (hf : f.IsReciprocalAt d) (hg : g.IsReciprocalAt d) :
    (f + g).IsReciprocalAt d :=
  ⟨(natDegree_add_le _ _).trans (max_le hf.natDegree_le hg.natDegree_le),
    fun k hk ↦ by rw [coeff_add, coeff_add, hf.coeff_sub hk, hg.coeff_sub hk]⟩

/-- Scalar multiplication preserves `Polynomial.IsReciprocalAt d` for any `SMulZeroClass S R`. -/
theorem IsReciprocalAt.smul {S : Type*} [SMulZeroClass S R] (s : S) (hf : f.IsReciprocalAt d) :
    (s • f).IsReciprocalAt d := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [AddMonoidAlgebra.coeff_smul_apply,
      coeff_eq_zero_of_natDegree_lt (hf.natDegree_le.trans_lt hk), smul_zero]
  · rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, hf.coeff_sub hk]

/-- Finite sum of polynomials reciprocal at the same formal degree `d`. -/
theorem IsReciprocalAt.sum {ι : Type*} (s : Finset ι) (F : ι → R[X])
    (h : ∀ i ∈ s, (F i).IsReciprocalAt d) : (∑ i ∈ s, F i).IsReciprocalAt d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isReciprocalAt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Coefficient ring homomorphisms preserve `Polynomial.IsReciprocalAt d`. -/
theorem IsReciprocalAt.map {S : Type*} [Semiring S] (φ : R →+* S) (hf : f.IsReciprocalAt d) :
    (f.map φ).IsReciprocalAt d :=
  ⟨natDegree_map_le.trans hf.natDegree_le, fun k hk ↦ by
    rw [coeff_map, coeff_map, hf.coeff_sub hk]⟩

/-- Over any semiring `R`, the product of `f` (reciprocal at `d₁`) and `g` (reciprocal at `d₂`) is
reciprocal at `d₁ + d₂`. -/
theorem IsReciprocalAt.mul (hf : f.IsReciprocalAt d₁) (hg : g.IsReciprocalAt d₂) :
    (f * g).IsReciprocalAt (d₁ + d₂) := by
  rw [isReciprocalAt_iff_reflect]
  exact ⟨natDegree_mul_le.trans (add_le_add hf.natDegree_le hg.natDegree_le), by
    rw [reflect_mul f g hf.natDegree_le hg.natDegree_le, hf.reflect_eq, hg.reflect_eq]⟩

/-- Over any semiring `R`, `f ^ n` is reciprocal at `n * d` whenever `f.IsReciprocalAt d`. -/
theorem IsReciprocalAt.pow (hf : f.IsReciprocalAt d) (n : ℕ) : (f ^ n).IsReciprocalAt (n * d) := by
  induction n with
  | zero => rw [pow_zero, zero_mul]; exact isReciprocalAt_one_zero
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hf

/-- Over any semiring `R`, left multiplication by `X ^ a` shifts formal degree by `2 * a`. -/
theorem IsReciprocalAt.X_pow_mul (a : ℕ) (hf : f.IsReciprocalAt d) :
    (X ^ a * f).IsReciprocalAt (2 * a + d) := (isReciprocalAt_X_pow_two_mul a).mul hf

/-- Over any semiring `R`, right multiplication by `X ^ a` shifts formal degree by `2 * a`. -/
theorem IsReciprocalAt.mul_X_pow (a : ℕ) (hf : f.IsReciprocalAt d) :
    (f * X ^ a).IsReciprocalAt (d + 2 * a) := hf.mul (isReciprocalAt_X_pow_two_mul a)

/-- If `f` is reciprocal at formal degree `d ≥ 2` and `f.coeff 0 = 0`, then `f.divX` is reciprocal
at formal degree `d - 2`. -/
theorem IsReciprocalAt.divX_of_two_le (hf : f.IsReciprocalAt d) (hd : 2 ≤ d)
    (h0 : f.coeff 0 = 0) : f.divX.IsReciprocalAt (d - 2) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [coeff_divX]
    by_cases hkd : k + 1 = d
    · rw [hkd, hf.coeff_top_eq_coeff_zero, h0]
    · exact coeff_eq_zero_of_natDegree_lt (hf.natDegree_le.trans_lt (by omega))
  · rw [coeff_divX, coeff_divX, hf.coeff_sub (by omega : k + 1 ≤ d)]; congr 1; omega

/-- Non-vacuity witness: over any nontrivial semiring `R`, there exists a positive-degree
polynomial satisfying `IsReciprocalAt · 1`. -/
theorem exists_isReciprocalAt_of_nontrivial [Nontrivial R] :
    ∃ p : R[X], 0 < p.natDegree ∧ p.IsReciprocalAt 1 :=
  ⟨X + 1, by rw [← C_1, natDegree_X_add_C]; exact Nat.zero_lt_one, isReciprocalAt_X_add_one⟩

/-- Non-tautology witness: over any nontrivial semiring `R`, `X` is not reciprocal at degree `1`. -/
theorem not_isReciprocalAt_X_one [Nontrivial R] : ¬ (X : R[X]).IsReciprocalAt 1 := fun h ↦ by
  have hc := h.coeff_sub (k := 0) (Nat.zero_le 1); simp at hc

/-- Over any nontrivial semiring `R`, there exists a polynomial not reciprocal at degree `1`. -/
theorem exists_not_isReciprocalAt_of_nontrivial [Nontrivial R] :
    ∃ p : R[X], ¬ p.IsReciprocalAt 1 := ⟨X, not_isReciprocalAt_X_one⟩

/-- Over any semiring `R`, `X * (X + 1) ^ 2` is reciprocal at formal degree `4`. -/
theorem isReciprocalAt_X_mul_X_add_one_sq : (X * (X + 1) ^ 2 : R[X]).IsReciprocalAt 4 := by
  have h2 : ((X + 1 : R[X]) ^ 2).IsReciprocalAt 2 := by simpa using isReciprocalAt_X_add_one.pow 2
  simpa using h2.X_pow_mul 1

/-- Sharpness witness distinguishing `IsReciprocalAt` from `IsSelfReciprocal`: over any nontrivial
semiring `R`, `X * (X + 1) ^ 2` is not self-reciprocal. -/
theorem not_isSelfReciprocal_X_mul_X_add_one_sq [Nontrivial R] :
    ¬ (X * (X + 1) ^ 2 : R[X]).IsSelfReciprocal := fun h ↦ by
  have hne : (X * (X + 1) ^ 2 : R[X]) ≠ 0 := fun h0 ↦ by
    have h1 : (X * (X + 1) ^ 2 : R[X]).coeff 1 = 1 := by
      rw [coeff_X_mul, sq, coeff_mul]; simp [coeff_one]
    rw [h0, coeff_zero] at h1; exact zero_ne_one h1
  exact h.coeff_zero_ne_zero hne (coeff_X_mul_zero _)

/-- Sharpness witness for `IsReciprocalAt.divX_of_two_le`: dropping `f.coeff 0 = 0` breaks the
conclusion, since `(X ^ 2 + 1).IsReciprocalAt 2` yet `(X ^ 2 + 1).divX = X` is not reciprocal at
degree `0` over any nontrivial semiring `R`. -/
theorem not_isReciprocalAt_divX_X_sq_add_one [Nontrivial R] :
    ¬ (X ^ 2 + 1 : R[X]).divX.IsReciprocalAt 0 := fun h ↦ by
  have hdiv : (X ^ 2 + 1 : R[X]).divX = X := by
    ext k; rw [coeff_divX, coeff_add, coeff_X_pow, coeff_one, coeff_X]
    rcases k with _ | _ | k <;> simp
  rw [hdiv] at h; have hdeg := h.natDegree_le; rw [natDegree_X] at hdeg; omega

end IsReciprocalAtSemiring

section IsReciprocalAtRing

variable {R : Type*} [Ring R] {f g : R[X]} {d : ℕ}

/-- Negation preserves `Polynomial.IsReciprocalAt d`. -/
theorem IsReciprocalAt.neg (hf : f.IsReciprocalAt d) : (-f).IsReciprocalAt d :=
  ⟨(natDegree_neg f).le.trans hf.natDegree_le, fun k hk ↦ by
    rw [coeff_neg, coeff_neg, hf.coeff_sub hk]⟩

/-- Subtraction preserves `Polynomial.IsReciprocalAt d`. -/
theorem IsReciprocalAt.sub (hf : f.IsReciprocalAt d) (hg : g.IsReciprocalAt d) :
    (f - g).IsReciprocalAt d := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Over any ring `R`, `(1 - X) ^ 2` is reciprocal at formal degree `2`. -/
theorem isReciprocalAt_one_sub_X_sq : ((1 - X : R[X]) ^ 2).IsReciprocalAt 2 := by
  have hsq : (1 - X : R[X]) ^ 2 = (X ^ 2 + 1) - (X + X) := by
    rw [sq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, ← sq]; abel
  have hX : (X : R[X]).IsReciprocalAt 2 := by simpa using isReciprocalAt_X_pow_two_mul (R := R) 1
  rw [hsq]; exact isReciprocalAt_X_sq_add_one.sub (hX.add hX)

/-- Sharpness witness over `ℤ`: `X * (X + 1) ^ 2 : ℤ[X]` is reciprocal at degree `4` without being
self-reciprocal. -/
theorem exists_isReciprocalAt_not_isSelfReciprocal_int :
    ∃ p : ℤ[X], p.IsReciprocalAt 4 ∧ ¬ p.IsSelfReciprocal :=
  ⟨X * (X + 1) ^ 2, isReciprocalAt_X_mul_X_add_one_sq, not_isSelfReciprocal_X_mul_X_add_one_sq⟩

end IsReciprocalAtRing

section IsReciprocalAtCommSemiring

variable {R : Type*} [CommSemiring R] {f : R[X]} {d : ℕ}

/-- Finite product of polynomials reciprocal at degrees `D i` is reciprocal at `∑ i ∈ s, D i`. -/
theorem IsReciprocalAt.prod {ι : Type*} (s : Finset ι) (F : ι → R[X]) (D : ι → ℕ)
    (h : ∀ i ∈ s, (F i).IsReciprocalAt (D i)) :
    (∏ i ∈ s, F i).IsReciprocalAt (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact isReciprocalAt_one_zero
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Reciprocal functional equation at units over any commutative semiring `R`. -/
theorem IsReciprocalAt.pow_mul_eval_unit_inv (hf : f.IsReciprocalAt d) (u : Rˣ) :
    (u : R) ^ d * f.eval ((u⁻¹ : Rˣ) : R) = f.eval (u : R) := by
  let : Invertible (u : R) := u.invertible
  have h := eval₂_reflect_mul_pow' f (RingHom.id R) (u : R) hf.natDegree_le
  rw [eval₂_id, eval₂_id, hf.reflect_eq] at h
  have hinv : (⅟(u : R) : R) = ((u⁻¹ : Rˣ) : R) := rfl; rwa [hinv, mul_comm] at h

/-- Unit root duality for fixed-degree reciprocal polynomials over any commutative semiring `R`. -/
theorem IsReciprocalAt.eval_unit_eq_zero_iff (hf : f.IsReciprocalAt d) (u : Rˣ) :
    f.eval (u : R) = 0 ↔ f.eval ((u⁻¹ : Rˣ) : R) = 0 := by
  let : Invertible (u : R) := u.invertible
  have h := eval₂_reflect_eq_zero_iff' f (RingHom.id R) (u : R) hf.natDegree_le
  rw [eval₂_id, eval₂_id, hf.reflect_eq] at h
  have hinv : (⅟(u : R) : R) = ((u⁻¹ : Rˣ) : R) := rfl; rw [hinv] at h; exact h.symm

end IsReciprocalAtCommSemiring

section IsReciprocalAtSemifield

variable {K : Type*} [Semifield K] {f : K[X]} {d : ℕ}

/-- Reciprocal functional equation over a semifield (in particular, any field): if
`f.IsReciprocalAt d` and `x ≠ 0`, then `x ^ d * f.eval x⁻¹ = f.eval x`. -/
theorem IsReciprocalAt.pow_mul_eval_inv (hf : f.IsReciprocalAt d) {x : K} (hx : x ≠ 0) :
    x ^ d * f.eval x⁻¹ = f.eval x := by simpa using hf.pow_mul_eval_unit_inv (Units.mk0 x hx)

/-- Nonzero root duality for fixed-degree reciprocal polynomials over any semifield `K`. -/
theorem IsReciprocalAt.eval_inv_eq_zero_iff (hf : f.IsReciprocalAt d) {x : K} (hx : x ≠ 0) :
    f.eval x = 0 ↔ f.eval x⁻¹ = 0 := by simpa using hf.eval_unit_eq_zero_iff (Units.mk0 x hx)

end IsReciprocalAtSemifield

section IsGradedReciprocalSemiring

variable {R : Type*} [Semiring R] {P Q : (Polynomial R)[X]} {w : ℕ}

/-- A bivariate polynomial `P : (Polynomial R)[X]` is *graded-reciprocal of weight `w`* if its
`j`-th coefficient polynomial `P.coeff j : R[X]` satisfies `IsReciprocalAt (w * j)` for every
`j : ℕ`. -/
def IsGradedReciprocal (P : (Polynomial R)[X]) (w : ℕ) : Prop :=
  ∀ j : ℕ, (P.coeff j).IsReciprocalAt (w * j)

/-- Unapplied definitional unfolding of `Polynomial.IsGradedReciprocal`. -/
theorem isGradedReciprocal_def :
    IsGradedReciprocal (R := R) = fun P w ↦ ∀ j : ℕ, (P.coeff j).IsReciprocalAt (w * j) := rfl

/-- Characterization of `Polynomial.IsGradedReciprocal`. -/
@[grind =]
theorem isGradedReciprocal_iff :
    P.IsGradedReciprocal w ↔ ∀ j : ℕ, (P.coeff j).IsReciprocalAt (w * j) := Iff.rfl

/-- Extract the coefficient-wise fixed-degree reciprocity of a graded-reciprocal polynomial. -/
theorem IsGradedReciprocal.coeff (hP : P.IsGradedReciprocal w) (j : ℕ) :
    (P.coeff j).IsReciprocalAt (w * j) := hP j

/-- The zero bivariate polynomial is graded-reciprocal of every weight `w : ℕ`. -/
@[simp] theorem isGradedReciprocal_zero : (0 : (Polynomial R)[X]).IsGradedReciprocal w :=
  fun _ ↦ by rw [coeff_zero]; exact isReciprocalAt_zero

/-- The unit bivariate polynomial `1` is graded-reciprocal of every weight `w : ℕ`. -/
@[simp] theorem isGradedReciprocal_one : (1 : (Polynomial R)[X]).IsGradedReciprocal w :=
  fun j ↦ by rw [coeff_one]; split_ifs with hj <;> [subst hj; exact isReciprocalAt_zero]; simp

/-- A constant bivariate polynomial `C f` is graded-reciprocal of weight `w` iff
`f.IsReciprocalAt 0`. -/
@[simp, grind =] theorem isGradedReciprocal_C_iff {f : R[X]} :
    (C f).IsGradedReciprocal w ↔ f.IsReciprocalAt 0 := by
  refine ⟨fun h ↦ by simpa using h.coeff 0, fun hf j ↦ ?_⟩
  rw [coeff_C]; split_ifs with hj
  · subst hj; simpa using hf
  · exact isReciprocalAt_zero

/-- A monomial `C f * X ^ j` is graded-reciprocal of weight `w` iff
`f.IsReciprocalAt (w * j)`. -/
theorem isGradedReciprocal_C_mul_X_pow_iff {f : R[X]} {j : ℕ} :
    (C f * X ^ j).IsGradedReciprocal w ↔ f.IsReciprocalAt (w * j) := by
  refine ⟨fun h ↦ by simpa using h.coeff j, fun hf k ↦ ?_⟩
  rw [coeff_C_mul_X_pow]; split_ifs with hk
  · subst hk; exact hf
  · exact isReciprocalAt_zero

/-- If `f.IsReciprocalAt (w * j)`, then `C f * X ^ j` is graded-reciprocal of weight `w`. -/
theorem isGradedReciprocal_C_mul_X_pow {f : R[X]} {j : ℕ} (hf : f.IsReciprocalAt (w * j)) :
    (C f * X ^ j).IsGradedReciprocal w := isGradedReciprocal_C_mul_X_pow_iff.mpr hf

/-- Sum of two graded-reciprocal polynomials of the same weight `w`. -/
theorem IsGradedReciprocal.add (hP : P.IsGradedReciprocal w) (hQ : Q.IsGradedReciprocal w) :
    (P + Q).IsGradedReciprocal w := fun j ↦ by rw [coeff_add]; exact (hP.coeff j).add (hQ.coeff j)

private lemma coeff_finset_sum {A : Type*} [Semiring A] {ι : Type*} (s : Finset ι)
    (F : ι → A[X]) (j : ℕ) : (∑ i ∈ s, F i).coeff j = ∑ i ∈ s, (F i).coeff j := by
  rw [← lcoeff_apply, map_sum]; rfl

/-- Finite sum of graded-reciprocal polynomials of the same weight `w`. -/
theorem IsGradedReciprocal.sum {ι : Type*} (s : Finset ι) (F : ι → (Polynomial R)[X])
    (h : ∀ i ∈ s, (F i).IsGradedReciprocal w) : (∑ i ∈ s, F i).IsGradedReciprocal w := fun j ↦ by
  rw [coeff_finset_sum]
  exact IsReciprocalAt.sum s (fun i ↦ (F i).coeff j) fun i hi ↦ (h i hi).coeff j

/-- Scalar multiplication by `s` preserves `Polynomial.IsGradedReciprocal w` for any
`SMulZeroClass S R` (in particular, `r : R`). -/
theorem IsGradedReciprocal.smul {S : Type*} [SMulZeroClass S R] (s : S)
    (hP : P.IsGradedReciprocal w) : (s • P).IsGradedReciprocal w := fun j ↦ by
  rw [AddMonoidAlgebra.coeff_smul_apply]; exact (hP.coeff j).smul s

/-- Product of two graded-reciprocal polynomials of weight `w` over any semiring `R`. -/
theorem IsGradedReciprocal.mul (hP : P.IsGradedReciprocal w) (hQ : Q.IsGradedReciprocal w) :
    (P * Q).IsGradedReciprocal w := fun j ↦ by
  rw [coeff_mul]
  refine IsReciprocalAt.sum (Finset.antidiagonal j)
    (fun x ↦ P.coeff x.1 * Q.coeff x.2) fun x hx ↦ ?_
  rw [show w * j = w * x.1 + w * x.2 by rw [← mul_add, Finset.mem_antidiagonal.mp hx]]
  exact (hP.coeff x.1).mul (hQ.coeff x.2)

/-- Natural powers preserve `Polynomial.IsGradedReciprocal w` over any semiring `R`. -/
theorem IsGradedReciprocal.pow (hP : P.IsGradedReciprocal w) (n : ℕ) :
    (P ^ n).IsGradedReciprocal w := by
  induction n with
  | zero => rw [pow_zero]; exact isGradedReciprocal_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- Weight-`2` `divX` coefficient extraction: if `P.IsGradedReciprocal 2`, `1 ≤ g`, and
`(P.coeff g).coeff 0 = 0`, then `(P.coeff g).divX` is reciprocal at formal degree `2 * g - 2`. -/
theorem IsGradedReciprocal.divX_coeff (hP : P.IsGradedReciprocal 2) {g : ℕ} (hg : 1 ≤ g)
    (h0 : (P.coeff g).coeff 0 = 0) : (P.coeff g).divX.IsReciprocalAt (2 * g - 2) :=
  (hP.coeff g).divX_of_two_le (by omega) h0

/-- Non-vacuity witness: over any nontrivial semiring `R`, `C (X ^ 2 + 1) * X` has positive degree
and satisfies `IsGradedReciprocal · 2`. -/
theorem exists_isGradedReciprocal_of_nontrivial [Nontrivial R] :
    ∃ P : (Polynomial R)[X], 0 < P.natDegree ∧ P.IsGradedReciprocal 2 := by
  refine ⟨C (X ^ 2 + 1) * X, ?_, ?_⟩
  · have hne : (X ^ 2 + 1 : R[X]) ≠ 0 := fun h0 ↦ by
      have hc := congr_arg (fun p : R[X] ↦ p.coeff 0) h0; simp at hc
    rw [← pow_one (X : (Polynomial R)[X]), natDegree_C_mul_X_pow 1 _ hne]
    exact Nat.zero_lt_one
  · rw [← pow_one (X : (Polynomial R)[X])]
    exact isGradedReciprocal_C_mul_X_pow (by rw [mul_one]; exact isReciprocalAt_X_sq_add_one)

/-- Non-tautology witness: over any nontrivial semiring `R`, `X : (Polynomial R)[X]` does not
satisfy `IsGradedReciprocal · 2`. -/
theorem not_isGradedReciprocal_X_two [Nontrivial R] :
    ¬ (X : (Polynomial R)[X]).IsGradedReciprocal 2 := fun h ↦ by
  have h1 := h.coeff 1; rw [coeff_X_one] at h1
  have hc := h1.coeff_sub (k := 0) (by omega); simp [coeff_one] at hc

/-- Over any nontrivial semiring `R`, some polynomial fails `IsGradedReciprocal · 2`. -/
theorem exists_not_isGradedReciprocal_of_nontrivial [Nontrivial R] :
    ∃ P : (Polynomial R)[X], ¬ P.IsGradedReciprocal 2 :=
  ⟨X, not_isGradedReciprocal_X_two⟩

end IsGradedReciprocalSemiring

section IsGradedReciprocalRing

variable {R : Type*} [Ring R] {P Q : (Polynomial R)[X]} {w : ℕ}

/-- Negation preserves `Polynomial.IsGradedReciprocal w`. -/
theorem IsGradedReciprocal.neg (hP : P.IsGradedReciprocal w) : (-P).IsGradedReciprocal w :=
  fun j ↦ by rw [coeff_neg]; exact (hP.coeff j).neg

/-- Subtraction preserves `Polynomial.IsGradedReciprocal w`. -/
theorem IsGradedReciprocal.sub (hP : P.IsGradedReciprocal w) (hQ : Q.IsGradedReciprocal w) :
    (P - Q).IsGradedReciprocal w := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

end IsGradedReciprocalRing

section IsGradedReciprocalCommSemiring

variable {R : Type*} [CommSemiring R] {w : ℕ}

/-- Finite product of graded-reciprocal polynomials of weight `w` over a commutative semiring. -/
theorem IsGradedReciprocal.prod {ι : Type*} (s : Finset ι) (F : ι → (Polynomial R)[X])
    (h : ∀ i ∈ s, (F i).IsGradedReciprocal w) : (∏ i ∈ s, F i).IsGradedReciprocal w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isGradedReciprocal_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end IsGradedReciprocalCommSemiring

section GradedPowerSeriesSemiring

variable {R : Type*} [Semiring R]

/-- Product of two formal power series `f, g : PowerSeries R[X]` whose `j`-th coefficients satisfy
`IsReciprocalAt (w * j)` again satisfies `IsReciprocalAt (w * j)` at every `j`. -/
theorem isReciprocalAt_coeff_powerSeries_mul {w : ℕ} {f g : PowerSeries R[X]}
    (hf : ∀ j, (PowerSeries.coeff j f).IsReciprocalAt (w * j))
    (hg : ∀ j, (PowerSeries.coeff j g).IsReciprocalAt (w * j)) (j : ℕ) :
    (PowerSeries.coeff j (f * g)).IsReciprocalAt (w * j) := by
  rw [PowerSeries.coeff_mul]
  refine IsReciprocalAt.sum (Finset.antidiagonal j)
    (fun x ↦ PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) fun x hx ↦ ?_
  rw [show w * j = w * x.1 + w * x.2 by rw [← mul_add, Finset.mem_antidiagonal.mp hx]]
  exact (hf x.1).mul (hg x.2)

/-- Natural powers preserve graded fixed-degree reciprocity for `PowerSeries R[X]`. -/
theorem isReciprocalAt_coeff_powerSeries_pow {w : ℕ} {f : PowerSeries R[X]}
    (hf : ∀ j, (PowerSeries.coeff j f).IsReciprocalAt (w * j)) (n j : ℕ) :
    (PowerSeries.coeff j (f ^ n)).IsReciprocalAt (w * j) := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]; split_ifs with hj
    · subst hj; simp
    · exact isReciprocalAt_zero
  | succ n ih => rw [pow_succ]; exact isReciprocalAt_coeff_powerSeries_mul ih hf j

end GradedPowerSeriesSemiring

section NilpotentPerturbation

variable {R : Type*} [CommRing R]

/-- For `h : PowerSeries R` with constant coefficient `χ` and `g : ℕ`,
`Polynomial.nilpotentNum h g : R[X]` is the explicit polynomial numerator
`∑ n ∈ Finset.Icc 1 g, C ([s^g]((h - C χ) ^ n)) * X ^ (n - 1) * (1 - C χ * X) ^ (g - n)`
clearing the denominator `(1 - C χ * X) ^ (g + 1)` of `∑_{n ≥ 1} [s^g](h ^ n) t ^ n`
whenever `1 ≤ g`. -/
noncomputable def nilpotentNum (h : PowerSeries R) (g : ℕ) : R[X] :=
  ∑ n ∈ Finset.Icc 1 g,
    C (PowerSeries.coeff g ((h - PowerSeries.C (PowerSeries.constantCoeff h)) ^ n)) *
      X ^ (n - 1) * (1 - C (PowerSeries.constantCoeff h) * X) ^ (g - n)

/-- Definitional expansion of `Polynomial.nilpotentNum`. -/
theorem nilpotentNum_def (h : PowerSeries R) (g : ℕ) :
    nilpotentNum h g =
      ∑ n ∈ Finset.Icc 1 g,
        C (PowerSeries.coeff g ((h - PowerSeries.C (PowerSeries.constantCoeff h)) ^ n)) *
          X ^ (n - 1) * (1 - C (PowerSeries.constantCoeff h) * X) ^ (g - n) :=
  rfl

/-- At `g = 0`, `nilpotentNum h 0 = 0`. -/
@[simp, grind =] theorem nilpotentNum_zero (h : PowerSeries R) : nilpotentNum h 0 = 0 := by
  simp [nilpotentNum]

/-- At `g = 1`, `nilpotentNum h 1 = C (PowerSeries.coeff 1 h)`. -/
@[simp, grind =] theorem nilpotentNum_one (h : PowerSeries R) :
    nilpotentNum h 1 = C (PowerSeries.coeff 1 h) := by
  rw [nilpotentNum, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]; simp

/-- Explicit formula for `Polynomial.nilpotentNum` on a polynomial coerced to `PowerSeries R`. -/
theorem nilpotentNum_coe (p : R[X]) (g : ℕ) :
    nilpotentNum (p : PowerSeries R) g =
      ∑ n ∈ Finset.Icc 1 g,
        C (((p - C (p.coeff 0)) ^ n).coeff g) * X ^ (n - 1) *
          (1 - C (p.coeff 0) * X) ^ (g - n) := by
  rw [nilpotentNum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hc0 : PowerSeries.constantCoeff (p : PowerSeries R) = p.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]
  have hsub : (((p - C (p.coeff 0)) ^ n : R[X]) : PowerSeries R) =
      ((p : PowerSeries R) - PowerSeries.C (p.coeff 0)) ^ n := by
    rw [← coeToPowerSeries.ringHom_apply, map_pow, map_sub, coeToPowerSeries.ringHom_apply,
      coeToPowerSeries.ringHom_apply, coe_C]
  rw [hc0, ← hsub, coeff_coe]

/-- Degree bound: `(nilpotentNum h g).natDegree ≤ g - 1` for every `g : ℕ`. -/
theorem natDegree_nilpotentNum_le (h : PowerSeries R) (g : ℕ) :
    (nilpotentNum h g).natDegree ≤ g - 1 := by
  rw [nilpotentNum]; refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hlin : (1 - C (PowerSeries.constantCoeff h) * X : R[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  calc (C (PowerSeries.coeff g ((h - PowerSeries.C (PowerSeries.constantCoeff h)) ^ n)) *
        X ^ (n - 1) * (1 - C (PowerSeries.constantCoeff h) * X) ^ (g - n)).natDegree
      ≤ (C _ * X ^ (n - 1)).natDegree +
          ((1 - C (PowerSeries.constantCoeff h) * X) ^ (g - n)).natDegree := natDegree_mul_le
    _ ≤ (n - 1) + (g - n) * (1 - C (PowerSeries.constantCoeff h) * X : R[X]).natDegree :=
        add_le_add (natDegree_C_mul_X_pow_le _ _) natDegree_pow_le
    _ ≤ (n - 1) + (g - n) * 1 := add_le_add le_rfl (Nat.mul_le_mul_left _ hlin)
    _ = g - 1 := by omega

/-- For `1 ≤ g`, evaluating `nilpotentNum h g` at `0` yields `PowerSeries.coeff g h`. -/
theorem eval_zero_nilpotentNum (h : PowerSeries R) {g : ℕ} (hg : 1 ≤ g) :
    (nilpotentNum h g).eval 0 = PowerSeries.coeff g h := by
  rw [← coeff_zero_eq_eval_zero, nilpotentNum, coeff_finset_sum, Finset.sum_eq_single 1]
  · simp [coeff_zero_eq_eval_zero, PowerSeries.coeff_C_of_ne_zero (by omega : g ≠ 0)]
  · intro n hn hne; rw [Finset.mem_Icc] at hn
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_mul, eval_pow, eval_X,
      zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hg⟩)).elim

private lemma sum_range_pow_mul_sub {S : Type*} [CommRing S] (x y : S) (g : ℕ) :
    (∑ n ∈ Finset.range (g + 1), y ^ n * x ^ (g - n)) * (x - y) = x ^ (g + 1) - y ^ (g + 1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_mul]
    have hshift : ∑ n ∈ Finset.range (g + 1), y ^ n * x ^ (g + 1 - n) =
        (∑ n ∈ Finset.range (g + 1), y ^ n * x ^ (g - n)) * x := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : n ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [show g + 1 - n = (g - n) + 1 by omega, pow_succ, mul_assoc]
    rw [hshift, mul_right_comm, ih]; ring

private lemma coeff_pow_eq_zero_of_constantCoeff_eq_zero {δ : PowerSeries R}
    (hδ : PowerSeries.constantCoeff δ = 0) :
    ∀ {r k : ℕ}, k < r → PowerSeries.coeff k (δ ^ r) = 0 := by
  intro r; induction r with
  | zero => intro k hk; omega
  | succ r ih =>
    intro k hk; rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    rcases Nat.eq_zero_or_pos x.2 with h0 | hpos
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hδ, mul_zero]
    · rw [ih (by omega : x.1 < r), zero_mul]

private noncomputable def extractCoeffSeries (g : ℕ) (F : PowerSeries (PowerSeries R)) :
    PowerSeries R := PowerSeries.mk fun m ↦ PowerSeries.coeff g (PowerSeries.coeff m F)

private lemma coeff_extractCoeffSeries (g m : ℕ) (F : PowerSeries (PowerSeries R)) :
    PowerSeries.coeff m (extractCoeffSeries g F) = PowerSeries.coeff g (PowerSeries.coeff m F) :=
  PowerSeries.coeff_mk m _

private lemma extractCoeffSeries_add (g : ℕ) (F G : PowerSeries (PowerSeries R)) :
    extractCoeffSeries g (F + G) = extractCoeffSeries g F + extractCoeffSeries g G := by
  ext m; simp [coeff_extractCoeffSeries]

private lemma extractCoeffSeries_map_C_mul (g : ℕ) (P : PowerSeries R)
    (F : PowerSeries (PowerSeries R)) :
    extractCoeffSeries g (PowerSeries.map (PowerSeries.C (R := R)) P * F) =
      P * extractCoeffSeries g F := by
  ext m; rw [coeff_extractCoeffSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, coeff_extractCoeffSeries]

/-- **Nilpotent-Perturbation Denominator Clearing**: for any `h : PowerSeries R` over a
commutative ring `R` and any `1 ≤ g`, multiplying `∑_{n ≥ 1} [s^g](h ^ n) t ^ n` by
`(1 - χ t) ^ (g + 1)` (where `χ = constantCoeff h`) clears the denominator to the explicit
polynomial `t * nilpotentNum h g`. -/
theorem one_sub_const_mul_X_pow_mul_powCoeffSeries (h : PowerSeries R) {g : ℕ} (hg : 1 ≤ g) :
    (1 - PowerSeries.C (PowerSeries.constantCoeff h) * PowerSeries.X) ^ (g + 1) *
      PowerSeries.mk (fun n ↦ if n = 0 then 0 else PowerSeries.coeff g (h ^ n)) =
    PowerSeries.X * (nilpotentNum h g : PowerSeries R) := by
  set χ : R := PowerSeries.constantCoeff h
  set δ : PowerSeries R := h - PowerSeries.C χ
  set a : PowerSeries R := 1 - PowerSeries.C χ * PowerSeries.X
  set A : PowerSeries (PowerSeries R) := PowerSeries.map PowerSeries.C a
  set B : PowerSeries (PowerSeries R) := 1 - PowerSeries.C h * PowerSeries.X
  set D : PowerSeries (PowerSeries R) := PowerSeries.C δ * PowerSeries.X
  set S : PowerSeries (PowerSeries R) := PowerSeries.mk fun n ↦ h ^ n
  have hAB : A - D = B := by
    rw [show A = 1 - PowerSeries.C (PowerSeries.C χ) * PowerSeries.X by
      simp [A, a, PowerSeries.map_C, PowerSeries.map_X]]
    simp only [D, B, δ, map_sub, sub_mul]; ring
  have hSB : S * B = 1 := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one h
  have hmul : A ^ (g + 1) * S - D ^ (g + 1) * S =
      ∑ n ∈ Finset.range (g + 1), D ^ n * A ^ (g - n) := by
    have hgeom : (∑ n ∈ Finset.range (g + 1), D ^ n * A ^ (g - n)) * B =
        A ^ (g + 1) - D ^ (g + 1) := by rw [← hAB]; exact sum_range_pow_mul_sub A D g
    rw [← sub_mul, ← hgeom, mul_assoc, mul_comm B S, hSB, mul_one]
  have hsplit : ∑ n ∈ Finset.range (g + 1), D ^ n * A ^ (g - n) =
      A ^ g + ∑ n ∈ Finset.Icc 1 g, D ^ n * A ^ (g - n) := by
    have hset : Finset.range (g + 1) = insert 0 (Finset.Icc 1 g) := by ext n; simp; omega
    rw [hset, Finset.sum_insert (by simp), pow_zero, one_mul, Nat.sub_zero]
  have halg : A ^ (g + 1) * (S - 1) =
      (A ^ g - A ^ (g + 1)) +
        (∑ n ∈ Finset.Icc 1 g, D ^ n * A ^ (g - n)) + D ^ (g + 1) * S := by
    calc A ^ (g + 1) * (S - 1)
        = (A ^ (g + 1) * S - D ^ (g + 1) * S) + D ^ (g + 1) * S - A ^ (g + 1) := by ring
      _ = (A ^ g - A ^ (g + 1)) + (∑ n ∈ Finset.Icc 1 g, D ^ n * A ^ (g - n)) +
            D ^ (g + 1) * S := by rw [hmul, hsplit]; ring
  have hφ := congr_arg (extractCoeffSeries g) halg
  have hLHS : extractCoeffSeries g (A ^ (g + 1) * (S - 1)) =
      a ^ (g + 1) * PowerSeries.mk (fun n ↦ if n = 0 then 0 else PowerSeries.coeff g (h ^ n)) := by
    rw [show A ^ (g + 1) = PowerSeries.map PowerSeries.C (a ^ (g + 1)) by simp [A],
      extractCoeffSeries_map_C_mul]
    congr 1; ext m; rw [coeff_extractCoeffSeries, PowerSeries.coeff_mk]
    cases m with
    | zero => simp [S]
    | succ m => simp [S, PowerSeries.coeff_one]
  have hterm0 : extractCoeffSeries g (A ^ g - A ^ (g + 1)) = 0 := by
    rw [show A ^ g - A ^ (g + 1) = PowerSeries.map PowerSeries.C (a ^ g - a ^ (g + 1)) by simp [A]]
    ext m; rw [coeff_extractCoeffSeries, PowerSeries.coeff_map, PowerSeries.coeff_C,
      ite_eq_right (by omega : g ≠ 0), map_zero]
  have htail : extractCoeffSeries g (D ^ (g + 1) * S) = 0 := by
    have hδ0 : PowerSeries.constantCoeff δ = 0 := sub_self χ
    ext m; rw [coeff_extractCoeffSeries, map_zero,
      show D ^ (g + 1) = PowerSeries.C (δ ^ (g + 1)) * PowerSeries.X ^ (g + 1) by
        simp [D, mul_pow, map_pow],
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = g := Finset.mem_antidiagonal.mp hx
    rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hδ0 (by omega : x.1 < g + 1), zero_mul]
  have hmain : extractCoeffSeries g (∑ n ∈ Finset.Icc 1 g, D ^ n * A ^ (g - n)) =
      PowerSeries.X * (nilpotentNum h g : PowerSeries R) := by
    rw [show extractCoeffSeries g (∑ n ∈ Finset.Icc 1 g, D ^ n * A ^ (g - n)) =
          ∑ n ∈ Finset.Icc 1 g, extractCoeffSeries g (D ^ n * A ^ (g - n)) by
        ext m; simp [coeff_extractCoeffSeries, map_sum],
      nilpotentNum, ← coeToPowerSeries.ringHom_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ge : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hterm : D ^ n * A ^ (g - n) =
        PowerSeries.map PowerSeries.C (PowerSeries.X ^ n * a ^ (g - n)) *
          PowerSeries.C (δ ^ n) := by
      rw [show D ^ n = PowerSeries.C (δ ^ n) * PowerSeries.X ^ n by simp [D, mul_pow, map_pow]]
      simp only [A, map_mul, map_pow, PowerSeries.map_X]; ring
    have hCext : extractCoeffSeries g (PowerSeries.C (δ ^ n)) =
        PowerSeries.C (PowerSeries.coeff g (δ ^ n)) := by
      ext m; rw [coeff_extractCoeffSeries, PowerSeries.coeff_C, PowerSeries.coeff_C]
      split_ifs <;> simp
    have hXn : (PowerSeries.X : PowerSeries R) ^ n = PowerSeries.X * PowerSeries.X ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hcoe : coeToPowerSeries.ringHom
          (C (PowerSeries.coeff g (δ ^ n)) * X ^ (n - 1) * (1 - C χ * X) ^ (g - n)) =
        PowerSeries.C (PowerSeries.coeff g (δ ^ n)) * PowerSeries.X ^ (n - 1) * a ^ (g - n) := by
      have h1 : ((1 - C χ * X : R[X]) : PowerSeries R) = a := by
        rw [← coeToPowerSeries.ringHom_apply, map_sub, map_one, map_mul,
          coeToPowerSeries.ringHom_apply, coeToPowerSeries.ringHom_apply, coe_C, coe_X]
      rw [coeToPowerSeries.ringHom.map_mul, coeToPowerSeries.ringHom.map_mul,
        coeToPowerSeries.ringHom.map_pow, coeToPowerSeries.ringHom.map_pow,
        coeToPowerSeries.ringHom_apply, coeToPowerSeries.ringHom_apply,
        coeToPowerSeries.ringHom_apply, coe_C, coe_X, h1]
    rw [hterm, extractCoeffSeries_map_C_mul, hCext, hXn]
    change PowerSeries.X * PowerSeries.X ^ (n - 1) * a ^ (g - n) *
        PowerSeries.C (PowerSeries.coeff g (δ ^ n)) =
      PowerSeries.X * coeToPowerSeries.ringHom
        (C (PowerSeries.coeff g (δ ^ n)) * X ^ (n - 1) * (1 - C χ * X) ^ (g - n))
    rw [hcoe]; ring
  rw [hLHS, extractCoeffSeries_add, extractCoeffSeries_add, hterm0, htail, zero_add, add_zero,
    hmain] at hφ
  exact hφ

private lemma isReciprocalAt_coeff_mul_one_sub_C_mul_X_pow {d : ℕ} {χ : R[X]}
    (hχ : χ.IsReciprocalAt 0) {p : (Polynomial R)[X]}
    (hp : ∀ k, (p.coeff k).IsReciprocalAt d) (m k : ℕ) :
    ((p * (1 - C χ * X) ^ m).coeff k).IsReciprocalAt d := by
  induction m generalizing p k with
  | zero => rw [pow_zero, mul_one]; exact hp k
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, ← mul_assoc,
      mul_comm (p * (1 - C χ * X) ^ m) (C χ)]
    refine (ih hp k).sub ?_
    cases k with
    | zero => rw [coeff_mul_X_zero]; exact isReciprocalAt_zero
    | succ k =>
      rw [coeff_mul_X, coeff_C_mul]
      have hmul := hχ.mul (ih hp k)
      rwa [zero_add] at hmul

/-- If `h : PowerSeries R[X]` satisfies graded fixed-degree reciprocity of weight `w`, then every
coefficient of `nilpotentNum h g : (Polynomial R)[X]` is reciprocal at formal degree `w * g`. -/
theorem isReciprocalAt_coeff_nilpotentNum {w : ℕ} {h : PowerSeries R[X]}
    (hh : ∀ j, (PowerSeries.coeff j h).IsReciprocalAt (w * j)) (g k : ℕ) :
    ((nilpotentNum h g).coeff k).IsReciprocalAt (w * g) := by
  rw [nilpotentNum, coeff_finset_sum]; refine IsReciprocalAt.sum (Finset.Icc 1 g) _ fun n _ ↦ ?_
  set χ := PowerSeries.constantCoeff h
  have hχ : χ.IsReciprocalAt 0 := by
    have h0 := hh 0; rwa [mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  have hδ : ∀ j, (PowerSeries.coeff j (h - PowerSeries.C χ)).IsReciprocalAt (w * j) := fun j ↦ by
    cases j with
    | zero => simp [χ, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ j => simpa using hh (j + 1)
  have hpow := isReciprocalAt_coeff_powerSeries_pow hδ n g
  have hbase : ∀ m, ((C (PowerSeries.coeff g ((h - PowerSeries.C χ) ^ n)) *
      X ^ (n - 1)).coeff m).IsReciprocalAt (w * g) := fun m ↦ by
    rw [coeff_C_mul_X_pow]; split_ifs <;> [exact hpow; exact isReciprocalAt_zero]
  exact isReciprocalAt_coeff_mul_one_sub_C_mul_X_pow hχ hbase (g - n) k

/-- Sharpness witness for `hg : 1 ≤ g` in `one_sub_const_mul_X_pow_mul_powCoeffSeries`: at `g = 0`
and `h = 1 : PowerSeries R` over any nontrivial commutative ring `R`, the left-hand side has
coefficient `1` at `t ^ 1` while the right-hand side is `0`. -/
theorem one_sub_const_mul_X_pow_mul_powCoeffSeries_zero_ne [Nontrivial R] :
    (1 - PowerSeries.C (PowerSeries.constantCoeff (1 : PowerSeries R)) * PowerSeries.X) ^ 1 *
        PowerSeries.mk (fun n ↦ if n = 0 then 0 else PowerSeries.coeff 0 ((1 : PowerSeries R) ^ n))
      ≠ PowerSeries.X * (nilpotentNum (1 : PowerSeries R) 0 : PowerSeries R) := fun heq ↦ by
  have hc := congr_arg (PowerSeries.coeff 1) heq
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at hc

/-- Sharpness witness for `hg : 1 ≤ g` in `eval_zero_nilpotentNum`: at `g = 0` and
`h = 1 : PowerSeries R` over any nontrivial commutative ring `R`,
`(nilpotentNum 1 0).eval 0 = 0 ≠ 1 = PowerSeries.coeff 0 1`. -/
theorem eval_zero_nilpotentNum_zero_ne [Nontrivial R] :
    (nilpotentNum (1 : PowerSeries R) 0).eval 0 ≠ PowerSeries.coeff 0 (1 : PowerSeries R) := by simp

end NilpotentPerturbation

end Polynomial
