module

public import TauCeti.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Complex.Basic

/-!
# The Casas--Alvero Conjecture and Low-Degree Proofs

This module formalizes the Casas--Alvero conjecture for univariate complex polynomials and proves
the unconditional low-degree cases (`deg ≤ 4`) together with non-vacuity and sharpness witnesses:

1. **Canonical conjecture predicates (`Polynomial.IsCasasAlvero`, `Polynomial.CasasAlveroAt`,
   `Polynomial.CasasAlveroConjecture`)**: formulated on `ℂ[X]` following the Mathlib
   `RiemannHypothesis` pattern as `Prop`-valued definitions, with `_def` and `_iff`
   unfolding lemmas and conditional eliminators. Introduced by Eduardo Casas-Alvero (2001),
   *Higher order polar germs*, J. Algebra **240**(1), 326–337; see also Jan Draisma and
   Johan P. de Jong (2011), *On the Casas--Alvero conjecture*, Eur. Math. Soc. Newsl. **80**, 29–33.
2. **Taylor shift invariance and coefficient annihilation**: commutation of `Polynomial.taylor`
   with iterated formal derivatives, root-shift invariance, invariance of `Polynomial.IsCasasAlvero`
   under `Polynomial.taylor`, and extraction of `P.coeff k = 0` from `(derivative^[k] P).IsRoot 0`
   over characteristic-zero integral domains.
3. **Unconditional low-degree proofs (`deg ≤ 4`)**: `eq_X_sub_C_pow_of_natDegree_zero` through
   `eq_X_sub_C_pow_of_natDegree_four`, `casasAlvero_deg_zero` through `casasAlvero_deg_four`, and
   `casasAlvero_deg_le_four`.
4. **Non-vacuity and sharpness witnesses**: every shifted pure power `(X - C c) ^ n` satisfies
   `Polynomial.IsCasasAlvero` (`Polynomial.X_sub_C_pow_isCasasAlvero`), whereas dropping either
   the first-derivative condition (`X ^ 3 - X`) or the second-derivative condition
   (`X * (X - 1) ^ 2`) in degree `3` admits monic non-cube counterexamples.

## Main declarations

* `Polynomial.IsCasasAlvero`, `Polynomial.isCasasAlvero_def`, `Polynomial.isCasasAlvero_iff`,
  `Polynomial.IsCasasAlvero.monic`, `Polynomial.IsCasasAlvero.exists_isRoot_iterate_derivative`:
  the Casas--Alvero common-root condition on monic polynomials in `ℂ[X]`.
* `Polynomial.CasasAlveroAt`, `Polynomial.casasAlveroAt_def`, `Polynomial.casasAlveroAt_iff`,
  `Polynomial.casasAlveroAt_iff_isCasasAlvero`: fixed-degree Casas--Alvero assertion.
* `Polynomial.CasasAlveroConjecture`, `Polynomial.casasAlveroConjecture_def`,
  `Polynomial.casasAlveroConjecture_iff`, `Polynomial.casasAlveroConjecture_iff_one_le`,
  `Polynomial.casasAlveroConjecture_iff_isCasasAlvero`,
  `Polynomial.CasasAlveroConjecture.casasAlveroAt`,
  `Polynomial.CasasAlveroConjecture.eq_X_sub_C_pow`: canonical open-conjecture predicate and
  conditional eliminators.
* `Polynomial.iterate_derivative_taylor`, `Polynomial.isRoot_taylor_iff`,
  `Polynomial.monic_taylor_iff`, `Polynomial.coeff_eq_zero_of_isRoot_iterate_derivative_zero`,
  `Polynomial.isCasasAlvero_taylor_iff`: `Polynomial.taylor` shift invariance and coefficient
  elimination lemmas.
* `Polynomial.eq_X_sub_C_pow_of_natDegree_zero`, `Polynomial.eq_X_sub_C_pow_of_natDegree_one`,
  `Polynomial.eq_X_sub_C_pow_of_natDegree_two`, `Polynomial.eq_X_sub_C_pow_of_natDegree_three`,
  `Polynomial.eq_X_sub_C_pow_of_natDegree_four`, `Polynomial.casasAlvero_deg_zero`,
  `Polynomial.casasAlvero_deg_one`, `Polynomial.casasAlvero_deg_two`,
  `Polynomial.casasAlvero_deg_three`, `Polynomial.casasAlvero_deg_four`,
  `Polynomial.casasAlvero_deg_le_four`,
  `Polynomial.IsCasasAlvero.eq_X_sub_C_pow_of_natDegree_le_four`:
  unconditional proofs for degrees `0 ≤ n ≤ 4`.
* `Polynomial.X_sub_C_pow_isCasasAlvero`, `Polynomial.exists_monic_deg_three_root_deriv_not_cube`,
  `Polynomial.exists_monic_deg_three_root_secondDeriv_not_cube`,
  `Polynomial.not_isCasasAlvero_X_mul_X_sub_one_sq`,
  `Polynomial.not_isCasasAlvero_X_pow_three_sub_X`: non-vacuity and degree-`3` sharpness witnesses.

## References

* K. Mahesh Krishna, *C*-algebraic Casas-Alvero Conjecture*, arXiv:2206.09197 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### 1. Canonical Predicates and Unfolding API -/

section Definitions

/-- A monic complex polynomial `P : ℂ[X]` satisfies the **Casas--Alvero condition** if it shares
a complex root with every iterated formal derivative `derivative^[k] P` for
`1 ≤ k ≤ P.natDegree - 1`.

Introduced by Eduardo Casas-Alvero (2001), *Higher order polar germs*, J. Algebra **240**(1),
326–337; see also Jan Draisma and Johan P. de Jong (2011), *On the Casas--Alvero conjecture*,
Eur. Math. Soc. Newsl. **80**, 29–33. -/
@[expose]
def IsCasasAlvero (P : ℂ[X]) : Prop :=
  P.Monic ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ P.natDegree - 1 →
      ∃ z : ℂ, P.IsRoot z ∧ (derivative^[k] P).IsRoot z

/-- Definitional equality for `Polynomial.IsCasasAlvero`. -/
theorem isCasasAlvero_def (P : ℂ[X]) :
    IsCasasAlvero P =
      (P.Monic ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ P.natDegree - 1 →
          ∃ z : ℂ, P.IsRoot z ∧ (derivative^[k] P).IsRoot z) :=
  rfl

/-- Unfolding characterization of `Polynomial.IsCasasAlvero`. -/
theorem isCasasAlvero_iff (P : ℂ[X]) :
    IsCasasAlvero P ↔
      P.Monic ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ P.natDegree - 1 →
          ∃ z : ℂ, P.IsRoot z ∧ (derivative^[k] P).IsRoot z :=
  Iff.rfl

/-- Every polynomial satisfying `Polynomial.IsCasasAlvero` is monic. -/
theorem IsCasasAlvero.monic {P : ℂ[X]} (hP : IsCasasAlvero P) : P.Monic :=
  hP.1

/-- Eliminator for `Polynomial.IsCasasAlvero`: for each `1 ≤ k ≤ P.natDegree - 1`, `P` and
`derivative^[k] P` share a complex root. -/
theorem IsCasasAlvero.exists_isRoot_iterate_derivative {P : ℂ[X]} (hP : IsCasasAlvero P)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ P.natDegree - 1) :
    ∃ z : ℂ, P.IsRoot z ∧ (derivative^[k] P).IsRoot z :=
  hP.2 k hk1 hk2

/-- The **Casas--Alvero conjecture at degree `n`**: every monic polynomial `P : ℂ[X]` of natural
degree `n` sharing a complex root with `derivative^[k] P` for every `1 ≤ k ≤ n - 1` equals
`(X - C c) ^ n` for some `c : ℂ`. -/
@[expose]
def CasasAlveroAt (n : ℕ) : Prop :=
  ∀ P : ℂ[X], P.Monic → P.natDegree = n →
    (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∃ z : ℂ, P.IsRoot z ∧ (derivative^[k] P).IsRoot z) →
    ∃ c : ℂ, P = (X - C c) ^ n

/-- Definitional equality for `Polynomial.CasasAlveroAt`. -/
theorem casasAlveroAt_def (n : ℕ) :
    CasasAlveroAt n =
      (∀ P : ℂ[X], P.Monic → P.natDegree = n →
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∃ z : ℂ, P.IsRoot z ∧ (derivative^[k] P).IsRoot z) →
        ∃ c : ℂ, P = (X - C c) ^ n) :=
  rfl

/-- Unfolding characterization of `Polynomial.CasasAlveroAt`. -/
theorem casasAlveroAt_iff (n : ℕ) :
    CasasAlveroAt n ↔
      ∀ P : ℂ[X], P.Monic → P.natDegree = n →
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∃ z : ℂ, P.IsRoot z ∧ (derivative^[k] P).IsRoot z) →
        ∃ c : ℂ, P = (X - C c) ^ n :=
  Iff.rfl

/-- Reformulation of `Polynomial.CasasAlveroAt` in terms of `Polynomial.IsCasasAlvero`. -/
theorem casasAlveroAt_iff_isCasasAlvero (n : ℕ) :
    CasasAlveroAt n ↔
      ∀ P : ℂ[X], IsCasasAlvero P → P.natDegree = n → ∃ c : ℂ, P = (X - C c) ^ n := by
  refine ⟨fun h P hP hdeg ↦ ?_, fun h P hmon hdeg hroots ↦ ?_⟩
  · exact h P hP.monic hdeg (fun k hk1 hk2 ↦ hP.exists_isRoot_iterate_derivative hk1 (hdeg ▸ hk2))
  · exact h P ⟨hmon, fun k hk1 hk2 ↦ hroots k hk1 (hdeg ▸ hk2)⟩ hdeg

/-- **The Casas--Alvero Conjecture**: for every natural degree `n`, every monic polynomial
`P : ℂ[X]` of degree `n` sharing a complex root with each iterated derivative `derivative^[k] P`
(`1 ≤ k ≤ n - 1`) is of the form `(X - C c) ^ n` for some `c : ℂ`.

See Eduardo Casas-Alvero (2001), *Higher order polar germs*, J. Algebra **240**(1), 326–337,
and Jan Draisma and Johan P. de Jong (2011), *On the Casas--Alvero conjecture*,
Eur. Math. Soc. Newsl. **80**, 29–33. -/
@[expose]
def CasasAlveroConjecture : Prop :=
  ∀ n : ℕ, CasasAlveroAt n

/-- Definitional equality for `Polynomial.CasasAlveroConjecture`. -/
theorem casasAlveroConjecture_def :
    CasasAlveroConjecture = ∀ n : ℕ, CasasAlveroAt n :=
  rfl

/-- Unfolding characterization of `Polynomial.CasasAlveroConjecture`. -/
theorem casasAlveroConjecture_iff :
    CasasAlveroConjecture ↔ ∀ n : ℕ, CasasAlveroAt n :=
  Iff.rfl

/-- Reformulation of `Polynomial.CasasAlveroConjecture` in terms of `Polynomial.IsCasasAlvero`. -/
theorem casasAlveroConjecture_iff_isCasasAlvero :
    CasasAlveroConjecture ↔
      ∀ P : ℂ[X], IsCasasAlvero P → ∃ c : ℂ, P = (X - C c) ^ P.natDegree := by
  refine ⟨fun h P hP ↦ ?_, fun h n ↦ ?_⟩
  · exact (casasAlveroAt_iff_isCasasAlvero P.natDegree).mp (h P.natDegree) P hP rfl
  · exact (casasAlveroAt_iff_isCasasAlvero n).mpr fun P hP hdeg ↦ hdeg ▸ h P hP

/-- Conditional eliminator: assuming `Polynomial.CasasAlveroConjecture`,
`Polynomial.CasasAlveroAt n` holds for every `n : ℕ`. -/
theorem CasasAlveroConjecture.casasAlveroAt (h : CasasAlveroConjecture) (n : ℕ) :
    CasasAlveroAt n :=
  h n

/-- Conditional eliminator: assuming `Polynomial.CasasAlveroConjecture`, every `P : ℂ[X]`
satisfying `Polynomial.IsCasasAlvero P` has the form `(X - C c) ^ P.natDegree`. -/
theorem CasasAlveroConjecture.eq_X_sub_C_pow (h : CasasAlveroConjecture) {P : ℂ[X]}
    (hP : IsCasasAlvero P) : ∃ c : ℂ, P = (X - C c) ^ P.natDegree :=
  casasAlveroConjecture_iff_isCasasAlvero.mp h P hP

end Definitions

/-! ### 2. Taylor Shift Invariance and Coefficient Vanishing -/

section TaylorShift

section CommRing

variable {R : Type*} [CommRing R]

/-- Iterated formal derivatives commute with `Polynomial.taylor r`. -/
theorem iterate_derivative_taylor (r : R) (P : R[X]) (k : ℕ) :
    derivative^[k] (taylor r P) = taylor r (derivative^[k] P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, ← taylor_derivative]

/-- Root-shift invariance: `z` is a root of `taylor r P` iff `z + r` is a root of `P`. -/
theorem isRoot_taylor_iff (r : R) (P : R[X]) (z : R) :
    (taylor r P).IsRoot z ↔ P.IsRoot (z + r) := by
  rw [IsRoot, IsRoot, taylor_eval]

/-- `Polynomial.taylor r P` is monic iff `P` is monic. -/
theorem monic_taylor_iff (r : R) (P : R[X]) :
    (taylor r P).Monic ↔ P.Monic := by
  simp only [Monic, leadingCoeff_taylor]

/-- Recover `P = (X - C r) ^ n` from `taylor r P = X ^ n`. -/
private theorem eq_X_sub_C_pow_of_taylor_eq_X_pow {r : R} {P : R[X]} {n : ℕ}
    (hQ : taylor r P = X ^ n) : P = (X - C r) ^ n := by
  have h := congrArg (taylor (-r)) hQ
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_X_pow, C_neg, ← sub_eq_add_neg] at h
  exact h

end CommRing

section CharZeroDomain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Over a characteristic-zero integral domain, if `(derivative^[k] P).IsRoot 0`, then the `k`-th
coefficient of `P` vanishes. -/
theorem coeff_eq_zero_of_isRoot_iterate_derivative_zero {P : R[X]} {k : ℕ}
    (hroot : (derivative^[k] P).IsRoot 0) : P.coeff k = 0 := by
  rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

end CharZeroDomain

/-- `Polynomial.IsCasasAlvero` is invariant under Taylor shifts `Polynomial.taylor r`. -/
theorem isCasasAlvero_taylor_iff (r : ℂ) (P : ℂ[X]) :
    IsCasasAlvero (taylor r P) ↔ IsCasasAlvero P := by
  simp only [isCasasAlvero_iff, monic_taylor_iff, natDegree_taylor]
  refine and_congr_right fun _ ↦ forall₃_congr fun k _ _ ↦ ?_
  simp only [iterate_derivative_taylor, isRoot_taylor_iff]
  refine ⟨fun ⟨w, hw1, hw2⟩ ↦ ⟨w + r, hw1, hw2⟩, fun ⟨z, hz1, hz2⟩ ↦ ⟨z - r, ?_⟩⟩
  simpa only [sub_add_cancel] using ⟨hz1, hz2⟩

end TaylorShift

/-! ### 3. Unconditional Low-Degree Proofs (`deg ≤ 4`) -/

section LowDegree

/-- Every monic polynomial of natural degree `0` equals `(X - C c) ^ 0` (with `c = 0`). -/
theorem eq_X_sub_C_pow_of_natDegree_zero {R : Type*} [Ring R] {P : R[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 0) :
    ∃ c : R, P = (X - C c) ^ 0 := by
  refine ⟨0, ?_⟩
  have h0 : P.coeff 0 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_1, pow_zero]

/-- Unconditional Casas--Alvero property in degree `0`. -/
theorem casasAlvero_deg_zero : CasasAlveroAt 0 :=
  fun _ hmon hdeg _ ↦ eq_X_sub_C_pow_of_natDegree_zero hmon hdeg

/-- Equivalence showing `Polynomial.CasasAlveroConjecture` is unchanged by restricting to
`1 ≤ n`. -/
theorem casasAlveroConjecture_iff_one_le :
    CasasAlveroConjecture ↔ ∀ n : ℕ, 1 ≤ n → CasasAlveroAt n := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact casasAlvero_deg_zero
  · exact h n hn

/-- Every monic polynomial of natural degree `1` equals `(X - C c) ^ 1`. -/
theorem eq_X_sub_C_pow_of_natDegree_one {R : Type*} [Ring R] {P : R[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 1) :
    ∃ c : R, P = (X - C c) ^ 1 := by
  refine ⟨-P.coeff 0, ?_⟩
  have hP := eq_X_add_C_of_natDegree_le_one hdeg.le
  rw [show P.coeff 1 = 1 from by rw [← hdeg]; exact hmon.leadingCoeff] at hP
  simpa [sub_eq_add_neg, C_neg] using hP

/-- Unconditional Casas--Alvero property in degree `1`. -/
theorem casasAlvero_deg_one : CasasAlveroAt 1 :=
  fun _ hmon hdeg _ ↦ eq_X_sub_C_pow_of_natDegree_one hmon hdeg

/-- Over any commutative ring, a monic degree-`2` polynomial sharing a root with its first
derivative has the form `(X - C c) ^ 2`. -/
theorem eq_X_sub_C_pow_of_natDegree_two {R : Type*} [CommRing R] {P : R[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 2)
    (h1 : ∃ z : R, P.IsRoot z ∧ P.derivative.IsRoot z) :
    ∃ c : R, P = (X - C c) ^ 2 := by
  rcases h1 with ⟨z, hz0, hz1⟩
  let Q : R[X] := taylor z P
  have hQdeg : Q.natDegree = 2 := by rw [natDegree_taylor, hdeg]
  have hQ2 : Q.coeff 2 = 1 := by
    rw [← hQdeg, coeff_natDegree]
    exact (monic_taylor_iff z P).mpr hmon
  have hQ0 : Q.coeff 0 = 0 := by rw [taylor_coeff_zero]; exact hz0
  have hQ1 : Q.coeff 1 = 0 := by rw [taylor_coeff_one]; exact hz1
  have hQX : Q = X ^ 2 := by
    rw [Q.as_sum_range_C_mul_X_pow, hQdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hQ0, hQ1, hQ2]
    simp
  exact ⟨z, eq_X_sub_C_pow_of_taylor_eq_X_pow hQX⟩

/-- Unconditional Casas--Alvero property in degree `2`. -/
theorem casasAlvero_deg_two : CasasAlveroAt 2 := by
  intro P hmon hdeg hk
  exact eq_X_sub_C_pow_of_natDegree_two hmon hdeg (hk 1 le_rfl (by omega))

/-- Over any characteristic-zero integral domain, a monic degree-`3` polynomial sharing a root with
its first derivative and a root with its second derivative has the form `(X - C c) ^ 3`. -/
theorem eq_X_sub_C_pow_of_natDegree_three {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P : R[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3)
    (h1 : ∃ z : R, P.IsRoot z ∧ P.derivative.IsRoot z)
    (h2 : ∃ z : R, P.IsRoot z ∧ (derivative^[2] P).IsRoot z) :
    ∃ c : R, P = (X - C c) ^ 3 := by
  rcases h2 with ⟨z₂, hz₂_0, hz₂_2⟩
  let Q : R[X] := taylor z₂ P
  have hQdeg : Q.natDegree = 3 := by rw [natDegree_taylor, hdeg]
  have hQ3 : Q.coeff 3 = 1 := by
    rw [← hQdeg, coeff_natDegree]
    exact (monic_taylor_iff z₂ P).mpr hmon
  have hQ0 : Q.coeff 0 = 0 := by rw [taylor_coeff_zero]; exact hz₂_0
  have hQ2_root : (derivative^[2] Q).IsRoot 0 := by
    rw [iterate_derivative_taylor, isRoot_taylor_iff, zero_add]
    exact hz₂_2
  have hQ2 : Q.coeff 2 = 0 := coeff_eq_zero_of_isRoot_iterate_derivative_zero hQ2_root
  set b : R := Q.coeff 1
  have hQ_eq : Q = X ^ 3 + C b * X := by
    rw [Q.as_sum_range_C_mul_X_pow, hQdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hQ0, hQ2, hQ3]
    simp only [b, C_0, C_1, zero_mul, one_mul, pow_zero, pow_one, zero_add]
    ring
  rcases h1 with ⟨z₁, hz₁_0, hz₁_1⟩
  let w : R := z₁ - z₂
  have hw0 : Q.IsRoot w := by
    rw [isRoot_taylor_iff, sub_add_cancel]
    exact hz₁_0
  have hw1 : Q.derivative.IsRoot w := by
    rw [← taylor_derivative, isRoot_taylor_iff, sub_add_cancel]
    exact hz₁_1
  have hev0 : w ^ 3 + b * w = 0 := by
    simpa [IsRoot, hQ_eq] using hw0
  have hQd : Q.derivative = C 3 * X ^ 2 + C b := by
    rw [hQ_eq, derivative_add, derivative_X_pow, derivative_C_mul_X]
    simp
  have hev1 : 3 * w ^ 2 + b = 0 := by
    simpa [IsRoot, hQd] using hw1
  have hw_cube : (2 : R) * w ^ 3 = 0 := by
    calc (2 : R) * w ^ 3 = w * (3 * w ^ 2 + b) - (w ^ 3 + b * w) := by ring
      _ = 0 := by rw [hev1, hev0, mul_zero, sub_zero]
  have hw_zero : w = 0 := by
    have h2 : (2 : R) ≠ 0 := by norm_num
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hw_cube).resolve_left h2)
  have hb_zero : b = 0 := by
    rw [hw_zero] at hev1
    simpa using hev1
  have hQX : Q = X ^ 3 := by
    rw [hQ_eq, hb_zero, C_0, zero_mul, add_zero]
  exact ⟨z₂, eq_X_sub_C_pow_of_taylor_eq_X_pow hQX⟩

/-- Unconditional Casas--Alvero property in degree `3`. -/
theorem casasAlvero_deg_three : CasasAlveroAt 3 := by
  intro P hmon hdeg hk
  exact eq_X_sub_C_pow_of_natDegree_three hmon hdeg
    (hk 1 le_rfl (by omega)) (hk 2 (by omega) (by omega))

/-- Over any characteristic-zero integral domain, a monic degree-`4` polynomial sharing a root with
each of its first three formal derivatives has the form `(X - C c) ^ 4`. -/
theorem eq_X_sub_C_pow_of_natDegree_four {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P : R[X]} (hmon : P.Monic) (hdeg : P.natDegree = 4)
    (h1 : ∃ z : R, P.IsRoot z ∧ P.derivative.IsRoot z)
    (h2 : ∃ z : R, P.IsRoot z ∧ (derivative^[2] P).IsRoot z)
    (h3 : ∃ z : R, P.IsRoot z ∧ (derivative^[3] P).IsRoot z) :
    ∃ c : R, P = (X - C c) ^ 4 := by
  rcases h3 with ⟨z₃, hz₃_0, hz₃_3⟩
  let Q : R[X] := taylor z₃ P
  have hQdeg : Q.natDegree = 4 := by rw [natDegree_taylor, hdeg]
  have hQ4 : Q.coeff 4 = 1 := by
    rw [← hQdeg, coeff_natDegree]
    exact (monic_taylor_iff z₃ P).mpr hmon
  have hQ0 : Q.coeff 0 = 0 := by rw [taylor_coeff_zero]; exact hz₃_0
  have hQ3_root : (derivative^[3] Q).IsRoot 0 := by
    rw [iterate_derivative_taylor, isRoot_taylor_iff, zero_add]
    exact hz₃_3
  have hQ3 : Q.coeff 3 = 0 := coeff_eq_zero_of_isRoot_iterate_derivative_zero hQ3_root
  set a : R := Q.coeff 2
  set b : R := Q.coeff 1
  have hQ_eq : Q = X ^ 4 + C a * X ^ 2 + C b * X := by
    rw [Q.as_sum_range_C_mul_X_pow, hQdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hQ0, hQ3, hQ4]
    simp only [a, b, C_0, C_1, zero_mul, one_mul, pow_zero, pow_one, zero_add]
    ring
  have hQd : Q.derivative = C 4 * X ^ 3 + C (2 * a) * X + C b := by
    rw [hQ_eq, derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X_sq,
      derivative_C_mul_X]
    simp [mul_comm a 2]
  have hQdd : derivative^[2] Q = C 12 * X ^ 2 + C (2 * a) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hQd, derivative_add, derivative_add,
      derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C, add_zero]
    simp only [Nat.cast_ofNat]
    norm_num
  rcases h1 with ⟨z₁, hz₁_0, hz₁_1⟩
  rcases h2 with ⟨z₂, hz₂_0, hz₂_2⟩
  let w₁ : R := z₁ - z₃
  let w₂ : R := z₂ - z₃
  have hw₁_0 : w₁ ^ 4 + a * w₁ ^ 2 + b * w₁ = 0 := by
    have h : Q.IsRoot w₁ := by rw [isRoot_taylor_iff, sub_add_cancel]; exact hz₁_0
    simpa [IsRoot, hQ_eq] using h
  have hw₁_1 : 4 * w₁ ^ 3 + 2 * a * w₁ + b = 0 := by
    have h : Q.derivative.IsRoot w₁ := by
      rw [← taylor_derivative, isRoot_taylor_iff, sub_add_cancel]
      exact hz₁_1
    simpa [IsRoot, hQd] using h
  have hw₂_0 : w₂ ^ 4 + a * w₂ ^ 2 + b * w₂ = 0 := by
    have h : Q.IsRoot w₂ := by rw [isRoot_taylor_iff, sub_add_cancel]; exact hz₂_0
    simpa [IsRoot, hQ_eq] using h
  have hw₂_2 : 12 * w₂ ^ 2 + 2 * a = 0 := by
    have h : (derivative^[2] Q).IsRoot w₂ := by
      rw [iterate_derivative_taylor, isRoot_taylor_iff, sub_add_cancel]
      exact hz₂_2
    simpa [IsRoot, hQdd] using h
  have ha_eq : a = -6 * w₂ ^ 2 := by
    have h2a : (2 : R) * (a + 6 * w₂ ^ 2) = 0 := by
      calc (2 : R) * (a + 6 * w₂ ^ 2) = 12 * w₂ ^ 2 + 2 * a := by ring
        _ = 0 := hw₂_2
    have h2 : (2 : R) ≠ 0 := by norm_num
    have hsum := (mul_eq_zero.mp h2a).resolve_left h2
    calc a = a + 6 * w₂ ^ 2 - 6 * w₂ ^ 2 := by ring
      _ = -6 * w₂ ^ 2 := by rw [hsum]; ring
  have hw₂_zero : w₂ = 0 := by
    by_contra hw₂_ne
    have hwb : w₂ * (b - 5 * w₂ ^ 3) = 0 := by
      calc w₂ * (b - 5 * w₂ ^ 3) = (w₂ ^ 4 + a * w₂ ^ 2 + b * w₂) - w₂ ^ 2 * (a + 6 * w₂ ^ 2) :=
          by ring
        _ = 0 := by rw [hw₂_0, ha_eq]; ring
    have hb_eq : b = 5 * w₂ ^ 3 := by
      have hdiff := (mul_eq_zero.mp hwb).resolve_left hw₂_ne
      calc b = b - 5 * w₂ ^ 3 + 5 * w₂ ^ 3 := by ring
        _ = 5 * w₂ ^ 3 := by rw [hdiff, zero_add]
    have hrel : (3 : R) * w₂ ^ 2 * w₁ * (5 * w₂ - 4 * w₁) = 0 := by
      calc (3 : R) * w₂ ^ 2 * w₁ * (5 * w₂ - 4 * w₁)
          = 4 * (w₁ ^ 4 + a * w₁ ^ 2 + b * w₁) - w₁ * (4 * w₁ ^ 3 + 2 * a * w₁ + b)
            - 2 * w₁ ^ 2 * (a + 6 * w₂ ^ 2) - 3 * w₁ * (b - 5 * w₂ ^ 3) := by ring
        _ = 0 := by rw [hw₁_0, hw₁_1, ha_eq, hb_eq]; ring
    have h3 : (3 : R) ≠ 0 := by norm_num
    have h3w₂ : (3 : R) * w₂ ^ 2 ≠ 0 := mul_ne_zero h3 (pow_ne_zero 2 hw₂_ne)
    rcases mul_eq_zero.mp hrel with h3w₁ | hlin
    · have hw₁_zero : w₁ = 0 := (mul_eq_zero.mp h3w₁).resolve_left h3w₂
      rw [hw₁_zero, hb_eq] at hw₁_1
      have h5w₂ : (5 : R) * w₂ ^ 3 = 0 := by
        simpa using hw₁_1
      have h5 : (5 : R) ≠ 0 := by norm_num
      exact hw₂_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h5w₂).resolve_left h5))
    · have h140 : (-140 : R) * w₂ ^ 3 = 0 := by
        calc (-140 : R) * w₂ ^ 3
            = 64 * (4 * w₁ ^ 3 + 2 * a * w₁ + b)
              + (64 * w₁ ^ 2 + 80 * w₁ * w₂ - 92 * w₂ ^ 2) * (5 * w₂ - 4 * w₁)
              - 128 * w₁ * (a + 6 * w₂ ^ 2) - 64 * (b - 5 * w₂ ^ 3) := by ring
          _ = 0 := by rw [hw₁_1, hlin, ha_eq, hb_eq]; ring
      have h140_ne : (-140 : R) ≠ 0 := by norm_num
      exact hw₂_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h140).resolve_left h140_ne))
  have ha_zero : a = 0 := by rw [hw₂_zero] at ha_eq; simpa using ha_eq
  have hw₁_quartic : (3 : R) * w₁ ^ 4 = 0 := by
    calc (3 : R) * w₁ ^ 4
        = w₁ * (4 * w₁ ^ 3 + 2 * a * w₁ + b) - (w₁ ^ 4 + a * w₁ ^ 2 + b * w₁)
          - a * w₁ ^ 2 := by ring
      _ = 0 := by rw [hw₁_1, hw₁_0, ha_zero]; ring
  have hw₁_zero : w₁ = 0 := by
    have h3 : (3 : R) ≠ 0 := by norm_num
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hw₁_quartic).resolve_left h3)
  have hb_zero : b = 0 := by
    rw [hw₁_zero, ha_zero] at hw₁_1
    simpa using hw₁_1
  have hQX : Q = X ^ 4 := by
    rw [hQ_eq, ha_zero, hb_zero, C_0, zero_mul, zero_mul, add_zero, add_zero]
  exact ⟨z₃, eq_X_sub_C_pow_of_taylor_eq_X_pow hQX⟩

/-- Unconditional Casas--Alvero property in degree `4`. -/
theorem casasAlvero_deg_four : CasasAlveroAt 4 := by
  intro P hmon hdeg hk
  exact eq_X_sub_C_pow_of_natDegree_four hmon hdeg
    (hk 1 le_rfl (by omega)) (hk 2 (by omega) (by omega)) (hk 3 (by omega) (by omega))

/-- Unconditional Casas--Alvero theorem in all degrees `n ≤ 4`. -/
theorem casasAlvero_deg_le_four : ∀ n ≤ 4, CasasAlveroAt n := by
  intro n hn
  rcases n with _ | _ | _ | _ | _ | n
  · exact casasAlvero_deg_zero
  · exact casasAlvero_deg_one
  · exact casasAlvero_deg_two
  · exact casasAlvero_deg_three
  · exact casasAlvero_deg_four
  · omega

/-- Every polynomial `P : ℂ[X]` of degree `P.natDegree ≤ 4` satisfying
`Polynomial.IsCasasAlvero P` has the form `(X - C c) ^ P.natDegree`. -/
theorem IsCasasAlvero.eq_X_sub_C_pow_of_natDegree_le_four {P : ℂ[X]}
    (hP : IsCasasAlvero P) (hdeg : P.natDegree ≤ 4) :
    ∃ c : ℂ, P = (X - C c) ^ P.natDegree :=
  (casasAlveroAt_iff_isCasasAlvero P.natDegree).mp
    (casasAlvero_deg_le_four P.natDegree hdeg) P hP rfl

end LowDegree

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every shifted monomial `(X - C c) ^ n` over `ℂ` satisfies `Polynomial.IsCasasAlvero`. -/
theorem X_sub_C_pow_isCasasAlvero (c : ℂ) (n : ℕ) :
    IsCasasAlvero ((X - C c) ^ n) := by
  refine ⟨(monic_X_sub_C c).pow n, fun k hk1 hk2 ↦ ?_⟩
  have hdeg : ((X - C c) ^ n).natDegree = n := by simp
  rw [hdeg] at hk2
  have hn_pos : 0 < n := by omega
  have hnk_pos : 0 < n - k := by omega
  refine ⟨c, ?_, ?_⟩
  · simp [IsRoot, zero_pow hn_pos.ne']
  · rw [iterate_derivative_X_sub_pow]
    simp [IsRoot, zero_pow hnk_pos.ne']

/-- Helper: if `P : ℂ[X]` vanishes at both `0` and `1`, it cannot equal `(X - C c) ^ 3`. -/
private theorem not_exists_eq_X_sub_C_cube_of_isRoot_zero_one {P : ℂ[X]}
    (h0 : P.IsRoot 0) (h1 : P.IsRoot 1) : ¬ ∃ c : ℂ, P = (X - C c) ^ 3 := by
  rintro ⟨c, rfl⟩
  have hc0 : c = 0 := by
    rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C, zero_sub] at h0
    have hcube : (-c) ^ 3 = 0 := h0
    have hneg : -c = 0 := eq_zero_of_pow_eq_zero hcube
    exact neg_eq_zero.mp hneg
  rw [hc0, C_0, sub_zero] at h1
  simp [IsRoot] at h1

/-- Degree helper for the sharpness witness `X * (X - 1) ^ 2`. -/
private theorem natDegree_X_mul_X_sub_one_sq :
    (X * (X - 1 : ℂ[X]) ^ 2).natDegree = 3 := by
  have hlin : (X - 1 : ℂ[X]).Monic := by rw [← C_1]; exact monic_X_sub_C 1
  rw [monic_X.natDegree_mul' (hlin.pow 2).ne_zero, natDegree_X, hlin.natDegree_pow, ← C_1,
    natDegree_X_sub_C]

/-- Degree helper for the sharpness witness `X ^ 3 - X`. -/
private theorem natDegree_X_pow_three_sub_X :
    (X ^ 3 - X : ℂ[X]).natDegree = 3 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; norm_num),
    natDegree_X_pow]

/-- Sharpness witness for degree `3`: `P = X * (X - 1) ^ 2` is monic of degree `3`, shares the
root `1` with `P'`, yet is not of the form `(X - C c) ^ 3`. -/
theorem exists_monic_deg_three_root_deriv_not_cube :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = 3 ∧
      (∃ z : ℂ, P.IsRoot z ∧ P.derivative.IsRoot z) ∧
      ¬ ∃ c : ℂ, P = (X - C c) ^ 3 := by
  refine ⟨X * (X - 1) ^ 2, ?_, natDegree_X_mul_X_sub_one_sq, ?_, ?_⟩
  · exact monic_X.mul ((monic_X_sub_C 1).pow 2)
  · refine ⟨1, ?_, ?_⟩
    · simp [IsRoot]
    · simp [IsRoot, derivative_mul, derivative_pow]
  · exact not_exists_eq_X_sub_C_cube_of_isRoot_zero_one (by simp [IsRoot]) (by simp [IsRoot])

/-- The polynomial `X * (X - 1) ^ 2` does not satisfy `Polynomial.IsCasasAlvero`. -/
theorem not_isCasasAlvero_X_mul_X_sub_one_sq :
    ¬ IsCasasAlvero (X * (X - 1 : ℂ[X]) ^ 2) := by
  intro hP
  have hdeg : (X * (X - 1 : ℂ[X]) ^ 2).natDegree = 3 := natDegree_X_mul_X_sub_one_sq
  have hcube := hP.eq_X_sub_C_pow_of_natDegree_le_four (by omega)
  rw [hdeg] at hcube
  exact not_exists_eq_X_sub_C_cube_of_isRoot_zero_one (by simp [IsRoot]) (by simp [IsRoot]) hcube

/-- Sharpness witness for degree `3`: `P = X ^ 3 - X` is monic of degree `3`, shares the root `0`
with `derivative^[2] P`, yet is not of the form `(X - C c) ^ 3`. -/
theorem exists_monic_deg_three_root_secondDeriv_not_cube :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = 3 ∧
      (∃ z : ℂ, P.IsRoot z ∧ (derivative^[2] P).IsRoot z) ∧
      ¬ ∃ c : ℂ, P = (X - C c) ^ 3 := by
  refine ⟨X ^ 3 - X, ?_, natDegree_X_pow_three_sub_X, ?_, ?_⟩
  · exact monic_X_pow_sub (by simp)
  · refine ⟨0, ?_, ?_⟩
    · simp [IsRoot]
    · simp [IsRoot, Function.iterate_succ_apply']
  · exact not_exists_eq_X_sub_C_cube_of_isRoot_zero_one (by simp [IsRoot]) (by simp [IsRoot])

/-- The polynomial `X ^ 3 - X` does not satisfy `Polynomial.IsCasasAlvero`. -/
theorem not_isCasasAlvero_X_pow_three_sub_X :
    ¬ IsCasasAlvero (X ^ 3 - X : ℂ[X]) := by
  intro hP
  have hdeg : (X ^ 3 - X : ℂ[X]).natDegree = 3 := natDegree_X_pow_three_sub_X
  have hcube := hP.eq_X_sub_C_pow_of_natDegree_le_four (by omega)
  rw [hdeg] at hcube
  exact not_exists_eq_X_sub_C_cube_of_isRoot_zero_one (by simp [IsRoot]) (by simp [IsRoot]) hcube

end Witnesses

end Polynomial
