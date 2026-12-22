/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.ReesAlgebra

import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# The Extended Rees Algebra, Internal `ℤ`-Grading, and Ordinary Rees Embedding

For a commutative semiring (or commutative ring) `R` and an ideal `I : Ideal R`, adjoining the
inverse deformation parameter `u := T⁻¹` inside the Laurent polynomial algebra `R[T;T⁻¹]` cuts out
the `ℤ`-graded extended Rees algebra `extendedReesAlgebra I = R[I T, T⁻¹]`, whose degree-`n` piece
consists of the Laurent monomials `a Tⁿ` with `a ∈ I.extendedReesPiece n` (`I ^ n` for `n ≥ 0` and
`⊤` for `n < 0`). This module constructs `extendedReesAlgebra I`, equips it with its internal
`ℤ`-grading, proves algebra generation and finite-type / Noetherian permanence, and embeds the
ordinary Rees algebra `reesAlgebra I` onto the nonnegative-degree subalgebra.

## Main declarations

* `Ideal.extendedReesPiece`, `Ideal.extendedReesPiece_mul_le`,
  `Ideal.instGradedMonoidExtendedReesPiece`: the `ℤ`-indexed extended power ideals `I ^ n` (`n ≥ 0`)
  and `⊤` (`n < 0`) forming a multiplicative `ℤ`-graded family.
* `extendedReesAlgebra`, `mem_extendedReesAlgebra_iff`, `mem_extendedReesAlgebra_iff_nat`,
  `extendedReesAlgebra.algebraMap_apply`, `extendedReesAlgebra.invParam`,
  `extendedReesAlgebra.single`,
  `extendedReesAlgebra.monomialDegreeOne`: the extended Rees subalgebra of `R[T;T⁻¹]`, its inverse
  parameter `T⁻¹`, and its homogeneous Laurent monomials.
* `extendedReesAlgebra.grade`, `extendedReesAlgebra.isInternal_grade`,
  `extendedReesAlgebra.gradedAlgebra`: the internal `ℤ`-grading of `extendedReesAlgebra I`.
* `adjoin_invParam_union_eq_extendedReesAlgebra`,
  `adjoin_invParam_union_ideal_eq_extendedReesAlgebra`, `extendedReesAlgebra.fg`,
  `extendedReesAlgebra.finiteType_of_fg`, `reesAlgebra.toExtended`,
  `reesAlgebra.range_toExtended`, `reesAlgebra.equivNonnegExtended`: algebra generation, finite type
  and Noetherian permanence, the Rees embedding onto `extendedReesAlgebra.nonnegSubalgebra`,
  and concrete `ℤ` witnesses at `I = Ideal.span {(2 : ℤ)}`.
-/

public section

open Polynomial DirectSum
open scoped DirectSum LaurentPolynomial

noncomputable section

/-! ### Extended power ideals -/

section ExtendedReesPiece

namespace Ideal

variable {R : Type*} [CommSemiring R]

/-- For an ideal `I` of a commutative semiring `R` and `n : ℤ`, `I.extendedReesPiece n` is
`I ^ n.toNat` for `0 ≤ n` and `⊤` for `n < 0`. -/
def extendedReesPiece (I : Ideal R) (n : ℤ) : Ideal R := if 0 ≤ n then I ^ n.toNat else ⊤

/-- Definitional formula for `Ideal.extendedReesPiece`. -/
lemma extendedReesPiece_def (I : Ideal R) (n : ℤ) :
    I.extendedReesPiece n = if 0 ≤ n then I ^ n.toNat else ⊤ := (rfl)

@[simp, grind =]
theorem extendedReesPiece_natCast (I : Ideal R) (n : ℕ) :
    I.extendedReesPiece n = I ^ n := by simp [extendedReesPiece]

/-- For `0 ≤ n`, `I.extendedReesPiece n` equals `I ^ n.toNat`. -/
theorem extendedReesPiece_of_nonneg (I : Ideal R) {n : ℤ} (hn : 0 ≤ n) :
    I.extendedReesPiece n = I ^ n.toNat := by
  rw [extendedReesPiece_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

@[simp, grind =]
theorem extendedReesPiece_of_neg {I : Ideal R} {n : ℤ} (hn : n < 0) :
    I.extendedReesPiece n = ⊤ := by
  rw [extendedReesPiece_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hn)]

@[simp, grind =]
theorem extendedReesPiece_zero (I : Ideal R) : I.extendedReesPiece 0 = ⊤ := by
  simp [extendedReesPiece]

@[simp, grind =]
theorem extendedReesPiece_one (I : Ideal R) : I.extendedReesPiece 1 = I := by
  rw [← Nat.cast_one, I.extendedReesPiece_natCast, pow_one]

/-- Membership in `I ^ n` yields membership in `I.extendedReesPiece n`. -/
theorem mem_extendedReesPiece_natCast {I : Ideal R} {n : ℕ} {a : R} (ha : a ∈ I ^ n) :
    a ∈ I.extendedReesPiece n := (I.extendedReesPiece_natCast n).symm ▸ ha

/-- Membership in `I.extendedReesPiece n` (`n : ℕ`) yields membership in `I ^ n`. -/
theorem mem_pow_of_mem_extendedReesPiece_natCast {I : Ideal R} {n : ℕ} {a : R}
    (ha : a ∈ I.extendedReesPiece n) : a ∈ I ^ n := I.extendedReesPiece_natCast n ▸ ha

/-- The unit `1 : R` belongs to the degree-zero extended power piece `I.extendedReesPiece 0`. -/
theorem one_mem_extendedReesPiece_zero (I : Ideal R) : (1 : R) ∈ I.extendedReesPiece 0 := by simp

/-- The family `I.extendedReesPiece` is antitone with respect to the standard order on `ℤ`. -/
theorem extendedReesPiece_antitone (I : Ideal R) : Antitone I.extendedReesPiece := by
  intro m n hmn
  by_cases hm : 0 ≤ m
  · rw [I.extendedReesPiece_of_nonneg hm, I.extendedReesPiece_of_nonneg (hm.trans hmn)]
    exact Ideal.pow_le_pow_right (Int.toNat_le_toNat hmn)
  · rw [extendedReesPiece_of_neg (lt_of_not_ge hm)]
    exact le_top

/-- Multiplicativity of extended power ideals:
`I.extendedReesPiece m * I.extendedReesPiece n ≤ I.extendedReesPiece (m + n)`. -/
theorem extendedReesPiece_mul_le (I : Ideal R) (m n : ℤ) :
    I.extendedReesPiece m * I.extendedReesPiece n ≤ I.extendedReesPiece (m + n) := by
  by_cases hmn : 0 ≤ m + n
  · rw [I.extendedReesPiece_of_nonneg hmn]
    by_cases hm : 0 ≤ m
    · by_cases hn : 0 ≤ n
      · rw [I.extendedReesPiece_of_nonneg hm, I.extendedReesPiece_of_nonneg hn, ← pow_add,
          ← Int.toNat_add hm hn]
      · rw [I.extendedReesPiece_of_nonneg hm, extendedReesPiece_of_neg (lt_of_not_ge hn)]
        exact Ideal.mul_le_left.trans (Ideal.pow_le_pow_right (Int.toNat_le_toNat (by omega)))
    · have hn : 0 ≤ n := by omega
      rw [extendedReesPiece_of_neg (lt_of_not_ge hm), I.extendedReesPiece_of_nonneg hn]
      exact Ideal.mul_le_right.trans (Ideal.pow_le_pow_right (Int.toNat_le_toNat (by omega)))
  · rw [extendedReesPiece_of_neg (lt_of_not_ge hmn)]
    exact le_top

/-- The extended power ideals `I.extendedReesPiece` form a `ℤ`-graded multiplicative family. -/
instance instGradedMonoidExtendedReesPiece (I : Ideal R) :
    SetLike.GradedMonoid I.extendedReesPiece where
  one_mem := I.one_mem_extendedReesPiece_zero
  mul_mem m n _ _ hx hy := I.extendedReesPiece_mul_le m n (Ideal.mul_mem_mul hx hy)

end Ideal

end ExtendedReesPiece

/-! ### The extended Rees subalgebra and its internal `ℤ`-grading -/

section ExtendedReesSubalgebra

variable {R : Type*} [CommSemiring R]

/-- The extended Rees algebra `R[I T, T⁻¹]` of an ideal `I`, realized as the `R`-subalgebra of
`R[T;T⁻¹]` consisting of Laurent polynomials whose `n`-th coefficient lies in
`I.extendedReesPiece n` for every `n : ℤ`. -/
def extendedReesAlgebra (I : Ideal R) : Subalgebra R R[T;T⁻¹] where
  carrier := {f | ∀ n : ℤ, f.coeff n ∈ I.extendedReesPiece n}
  mul_mem' {f g} hf hg n := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hmul := SetLike.mul_mem_graded (hf i) (hg (-i + n))
    rwa [add_neg_cancel_left] at hmul
  one_mem' n := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    split_ifs with h
    · exact h ▸ I.one_mem_extendedReesPiece_zero
    · exact zero_mem _
  add_mem' {f g} hf hg n := by
    rw [AddMonoidAlgebra.coeff_add, _root_.add_apply]
    exact add_mem (hf n) (hg n)
  zero_mem' _ := zero_mem _
  algebraMap_mem' r n := by
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
    split_ifs with h
    · subst h; simp
    · exact zero_mem _

/-- Carrier characterization of `extendedReesAlgebra`. -/
lemma extendedReesAlgebra_def (I : Ideal R) :
    (extendedReesAlgebra I : Set R[T;T⁻¹]) = {f | ∀ n : ℤ, f.coeff n ∈ I.extendedReesPiece n} :=
  (rfl)

@[simp, grind =]
theorem mem_extendedReesAlgebra_iff {I : Ideal R} {f : R[T;T⁻¹]} :
    f ∈ extendedReesAlgebra I ↔ ∀ n : ℤ, f.coeff n ∈ I.extendedReesPiece n := Iff.rfl

/-- A Laurent polynomial `f ∈ R[T;T⁻¹]` lies in `extendedReesAlgebra I` if and only if its
nonnegative coefficients satisfy `f.coeff n ∈ I ^ n` for every `n : ℕ`. -/
theorem mem_extendedReesAlgebra_iff_nat {I : Ideal R} {f : R[T;T⁻¹]} :
    f ∈ extendedReesAlgebra I ↔ ∀ n : ℕ, f.coeff (n : ℤ) ∈ I ^ n := by
  rw [mem_extendedReesAlgebra_iff]
  refine ⟨fun h n ↦ by simpa using h n, fun h n ↦ ?_⟩
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    simpa using h n
  · simp [Ideal.extendedReesPiece_of_neg (lt_of_not_ge hn)]

/-- Support characterization of membership in `extendedReesAlgebra I`. -/
theorem mem_extendedReesAlgebra_iff_support {I : Ideal R} {f : R[T;T⁻¹]} :
    f ∈ extendedReesAlgebra I ↔ ∀ n ∈ f.coeff.support, f.coeff n ∈ I.extendedReesPiece n := by
  rw [mem_extendedReesAlgebra_iff]
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  by_cases hn : n ∈ f.coeff.support
  · exact h n hn
  · rw [Finsupp.notMem_support_iff.mp hn]
    exact zero_mem _

namespace extendedReesAlgebra

/-- The canonical `extendedReesAlgebra I`-algebra map into `R[T;T⁻¹]` is subtype coercion. -/
@[grind =]
theorem algebraMap_apply (I : Ideal R) (x : extendedReesAlgebra I) :
    algebraMap (extendedReesAlgebra I) R[T;T⁻¹] x = (x : R[T;T⁻¹]) := (rfl)

/-- Every Laurent coefficient `(f : R[T;T⁻¹]).coeff n` of `f : extendedReesAlgebra I` belongs to
`I.extendedReesPiece n`. -/
theorem coeff_mem {I : Ideal R} (f : extendedReesAlgebra I) (n : ℤ) :
    (f : R[T;T⁻¹]).coeff n ∈ I.extendedReesPiece n := mem_extendedReesAlgebra_iff.mp f.property n

/-- A Laurent monomial `C a * T n` belongs to `extendedReesAlgebra I` iff
`a ∈ I.extendedReesPiece n`. -/
@[grind =]
theorem C_mul_T_mem_iff {I : Ideal R} {n : ℤ} {a : R} :
    LaurentPolynomial.C a * LaurentPolynomial.T n ∈ extendedReesAlgebra I ↔
      a ∈ I.extendedReesPiece n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, mem_extendedReesAlgebra_iff]
  refine ⟨fun h ↦ ?_, fun ha m ↦ ?_⟩
  · have hn := h n
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hn
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ ha
    · exact zero_mem _

/-- Every nonpositive power `Tⁿ` (`n ≤ 0`) belongs to `extendedReesAlgebra I`. -/
theorem T_mem_of_nonpos (I : Ideal R) {n : ℤ} (hn : n ≤ 0) :
    LaurentPolynomial.T n ∈ extendedReesAlgebra I := by
  rw [← one_mul (LaurentPolynomial.T n), ← map_one LaurentPolynomial.C, C_mul_T_mem_iff]
  rcases hn.lt_or_eq with hlt | rfl <;> simp [*]

/-- The inverse deformation parameter `u := T⁻¹` inside `extendedReesAlgebra I`. -/
def invParam (I : Ideal R) : extendedReesAlgebra I :=
  ⟨LaurentPolynomial.T (-1), T_mem_of_nonpos I (by omega)⟩

/-- Definitional subtype representation of `extendedReesAlgebra.invParam`. -/
lemma invParam_def (I : Ideal R) :
    invParam I = ⟨LaurentPolynomial.T (-1), T_mem_of_nonpos I (by omega)⟩ := (rfl)

@[simp, grind =]
theorem coe_invParam (I : Ideal R) : (invParam I : R[T;T⁻¹]) = LaurentPolynomial.T (-1) := (rfl)

/-- Coercion of `invParam I ^ k` (`k : ℕ`) to `R[T;T⁻¹]` equals `T (-k)`. -/
@[grind =]
theorem coe_invParam_pow (I : Ideal R) (k : ℕ) :
    ((invParam I ^ k : extendedReesAlgebra I) : R[T;T⁻¹]) = LaurentPolynomial.T (-(k : ℤ)) := by
  rw [SubmonoidClass.coe_pow, coe_invParam, LaurentPolynomial.T_pow, mul_neg_one]

/-- The homogeneous Laurent monomial `a Tⁿ` in `extendedReesAlgebra I` for
`a ∈ I.extendedReesPiece n`. -/
def single {I : Ideal R} {n : ℤ} {a : R} (ha : a ∈ I.extendedReesPiece n) :
    extendedReesAlgebra I := ⟨LaurentPolynomial.C a * LaurentPolynomial.T n, C_mul_T_mem_iff.mpr ha⟩

/-- Definitional subtype representation of `extendedReesAlgebra.single`. -/
lemma single_def {I : Ideal R} {n : ℤ} {a : R} (ha : a ∈ I.extendedReesPiece n) :
    single ha = ⟨LaurentPolynomial.C a * LaurentPolynomial.T n, C_mul_T_mem_iff.mpr ha⟩ := (rfl)

@[simp, grind =]
theorem coe_single {I : Ideal R} {n : ℤ} {a : R} (ha : a ∈ I.extendedReesPiece n) :
    (single ha : R[T;T⁻¹]) = LaurentPolynomial.C a * LaurentPolynomial.T n := (rfl)

/-- Laurent coefficients of a homogeneous monomial `single ha` in `extendedReesAlgebra I`. -/
theorem coeff_single {I : Ideal R} {m n : ℤ} {a : R} (ha : a ∈ I.extendedReesPiece n) :
    (single ha : R[T;T⁻¹]).coeff m = if n = m then a else 0 := by
  rw [coe_single, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp]
theorem single_zero_eq_algebraMap {I : Ideal R} {a : R} (ha : a ∈ I.extendedReesPiece 0) :
    single ha = algebraMap R (extendedReesAlgebra I) a := by
  apply Subtype.ext
  rw [coe_single, LaurentPolynomial.T_zero, mul_one, LaurentPolynomial.C_eq_algebraMap,
    Subalgebra.coe_algebraMap]

/-- Product rule for homogeneous monomials in `extendedReesAlgebra I`. -/
theorem single_mul_single {I : Ideal R} {m n : ℤ} {a b : R}
    (ha : a ∈ I.extendedReesPiece m) (hb : b ∈ I.extendedReesPiece n) :
    single ha * single hb = single (SetLike.mul_mem_graded ha hb) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_single, coe_single, coe_single,
    ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single]

/-- Rewriting the degree along `m = n` preserves `extendedReesAlgebra.single`. -/
theorem single_congr {I : Ideal R} {m n : ℤ} (hmn : m = n) {a : R}
    (hm : a ∈ I.extendedReesPiece m) (hn : a ∈ I.extendedReesPiece n) :
    single hm = single hn := by
  subst hmn; rfl

/-- The degree-one monomial `a T` in `extendedReesAlgebra I` for `a ∈ I`. -/
def monomialDegreeOne {I : Ideal R} {a : R} (ha : a ∈ I) : extendedReesAlgebra I :=
  single (n := 1) (I.extendedReesPiece_one.symm ▸ ha)

/-- Definitional formula for `extendedReesAlgebra.monomialDegreeOne`. -/
lemma monomialDegreeOne_def {I : Ideal R} {a : R} (ha : a ∈ I) :
    monomialDegreeOne ha = single (n := 1) (I.extendedReesPiece_one.symm ▸ ha) := (rfl)

@[simp, grind =]
theorem coe_monomialDegreeOne {I : Ideal R} {a : R} (ha : a ∈ I) :
    (monomialDegreeOne ha : R[T;T⁻¹]) = LaurentPolynomial.C a * LaurentPolynomial.T 1 := (rfl)

/-- Every element of `extendedReesAlgebra I` decomposes over its finite Laurent support as the sum
of its homogeneous monomial terms `single (coeff_mem f n)`. -/
theorem as_sum_support {I : Ideal R} (f : extendedReesAlgebra I) :
    f = ∑ n ∈ (f : R[T;T⁻¹]).coeff.support, single (coeff_mem f n) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp_rw [coe_single, ← LaurentPolynomial.single_eq_C_mul_T]
  exact (AddMonoidAlgebra.sum_coeff_single (f : R[T;T⁻¹])).symm

/-- The homogeneous degree-`n` `R`-submodule `{a Tⁿ | a ∈ I.extendedReesPiece n}` of
`extendedReesAlgebra I`. -/
def grade (I : Ideal R) (n : ℤ) : Submodule R (extendedReesAlgebra I) :=
  Submodule.comap (extendedReesAlgebra I).val.toLinearMap
    (Submodule.map (AddMonoidAlgebra.lsingle (R := R) n) (I.extendedReesPiece n))

/-- Definitional formula for `extendedReesAlgebra.grade`. -/
lemma grade_def (I : Ideal R) (n : ℤ) :
    grade I n = Submodule.comap (extendedReesAlgebra I).val.toLinearMap
      (Submodule.map (AddMonoidAlgebra.lsingle (R := R) n) (I.extendedReesPiece n)) := (rfl)

/-- An element of `extendedReesAlgebra I` has homogeneous degree `n` iff it is of the form
`C a * T n` with `a ∈ I.extendedReesPiece n`. -/
theorem mem_grade_iff {I : Ideal R} {n : ℤ} {f : extendedReesAlgebra I} :
    f ∈ grade I n ↔
      ∃ a ∈ I.extendedReesPiece n, LaurentPolynomial.C a * LaurentPolynomial.T n = (f : R[T;T⁻¹]) :=
  by simp [grade]

/-- An element `f : extendedReesAlgebra I` lies in `grade I n` iff it equals the degree-`n`
monomial formed from its `n`-th coefficient. -/
theorem mem_grade_iff_single_coeff {I : Ideal R} {n : ℤ} {f : extendedReesAlgebra I} :
    f ∈ grade I n ↔ single (coeff_mem f n) = f := by
  rw [mem_grade_iff]
  refine ⟨?_, fun h ↦ ⟨(f : R[T;T⁻¹]).coeff n, coeff_mem f n, congrArg Subtype.val h⟩⟩
  rintro ⟨a, _, hfa⟩
  have hcoeff : (f : R[T;T⁻¹]).coeff n = a := by
    rw [← hfa, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  exact Subtype.ext (by rw [coe_single, hcoeff, hfa])

@[simp]
theorem single_mem_grade {I : Ideal R} {n : ℤ} {a : R} (ha : a ∈ I.extendedReesPiece n) :
    single ha ∈ grade I n := mem_grade_iff.mpr ⟨a, ha, rfl⟩

@[simp]
theorem invParam_mem_grade (I : Ideal R) : invParam I ∈ grade I (-1) :=
  mem_grade_iff.mpr ⟨1, by simp, by simp⟩

@[simp]
theorem monomialDegreeOne_mem_grade {I : Ideal R} {a : R} (ha : a ∈ I) :
    monomialDegreeOne ha ∈ grade I 1 := single_mem_grade _

/-- Away from degree `n`, all Laurent coefficients of an element of `grade I n` vanish. -/
theorem coeff_eq_zero_of_mem_grade {I : Ideal R} {m n : ℤ} {f : extendedReesAlgebra I}
    (hf : f ∈ grade I n) (hmn : m ≠ n) : (f : R[T;T⁻¹]).coeff m = 0 := by
  have heq := congrArg (fun g : extendedReesAlgebra I ↦ (g : R[T;T⁻¹]).coeff m)
    (mem_grade_iff_single_coeff.mp hf)
  rw [← heq, coeff_single, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmn]

/-- Homogeneous submodules `grade I` form a `ℤ`-graded multiplicative family. -/
instance instGradedMonoidGrade (I : Ideal R) : SetLike.GradedMonoid (grade I) where
  one_mem := mem_grade_iff.mpr ⟨1, I.one_mem_extendedReesPiece_zero, by simp⟩
  mul_mem m n f g hf hg := by
    obtain ⟨a, ha, hfa⟩ := mem_grade_iff.mp hf
    obtain ⟨b, hb, hgb⟩ := mem_grade_iff.mp hg
    refine mem_grade_iff.mpr ⟨a * b, SetLike.mul_mem_graded ha hb, ?_⟩
    rw [Subalgebra.coe_mul, ← hfa, ← hgb, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.single_mul_single]

private def gradeComponent (I : Ideal R) (n : ℤ) (f : extendedReesAlgebra I) : grade I n :=
  ⟨single (coeff_mem f n), single_mem_grade (coeff_mem f n)⟩

@[simp]
private lemma coe_coe_gradeComponent (I : Ideal R) (n : ℤ) (f : extendedReesAlgebra I) :
    ((gradeComponent I n f : extendedReesAlgebra I) : R[T;T⁻¹]) =
      LaurentPolynomial.C ((f : R[T;T⁻¹]).coeff n) * LaurentPolynomial.T n := rfl

private lemma gradeComponent_add (I : Ideal R) (n : ℤ) (f g : extendedReesAlgebra I) :
    gradeComponent I n (f + g) = gradeComponent I n f + gradeComponent I n g := by
  apply Subtype.ext; apply Subtype.ext
  rw [Submodule.coe_add, Subalgebra.coe_add, coe_coe_gradeComponent, coe_coe_gradeComponent,
    coe_coe_gradeComponent, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, _root_.add_apply,
    map_add, add_mul]

private lemma gradeComponent_of_mem {I : Ideal R} {m n : ℤ} {f : extendedReesAlgebra I}
    (hf : f ∈ grade I m) :
    gradeComponent I n f = if h : m = n then h ▸ ⟨f, hf⟩ else 0 := by
  split_ifs with h
  · subst h
    exact Subtype.ext (mem_grade_iff_single_coeff.mp hf)
  · apply Subtype.ext; apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, coe_coe_gradeComponent,
      coeff_eq_zero_of_mem_grade hf (Ne.symm h), map_zero, zero_mul]

private def decomposeAux (I : Ideal R) (f : extendedReesAlgebra I) : ⨁ n : ℤ, grade I n :=
  ∑ n ∈ (f : R[T;T⁻¹]).coeff.support, DirectSum.of (fun n ↦ grade I n) n (gradeComponent I n f)

private lemma decomposeAux_apply (I : Ideal R) (f : extendedReesAlgebra I) (n : ℤ) :
    decomposeAux I f n = gradeComponent I n f := by
  classical
  rw [decomposeAux, DFinsupp.finsetSum_apply]
  simp_rw [DirectSum.of_apply]
  rw [Finset.sum_dite_eq']
  split_ifs with h
  · rfl
  · apply Subtype.ext; apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, coe_coe_gradeComponent,
      Finsupp.notMem_support_iff.mp h, map_zero, zero_mul]

private lemma coe_decomposeAux (I : Ideal R) (f : extendedReesAlgebra I) :
    DirectSum.coeAddMonoidHom (grade I) (decomposeAux I f) = f := by
  rw [decomposeAux, map_sum]
  simp_rw [DirectSum.coeAddMonoidHom_of]
  exact (as_sum_support f).symm

private lemma decomposeAux_coe (I : Ideal R) (x : ⨁ n : ℤ, grade I n) :
    decomposeAux I (DirectSum.coeAddMonoidHom (grade I) x) = x := by
  ext n : 1
  rw [decomposeAux_apply]
  induction x using DirectSum.induction_on with
  | zero =>
    apply Subtype.ext; apply Subtype.ext
    simp [coe_coe_gradeComponent]
  | of m y => rw [DirectSum.coeAddMonoidHom_of, gradeComponent_of_mem y.property,
    DirectSum.of_apply]
  | add x y hx hy => rw [map_add, gradeComponent_add, hx, hy, DFinsupp.add_apply]

/-- The extended Rees algebra decomposes as the internal `ℤ`-graded direct sum of its homogeneous
pieces `grade I n`. -/
theorem isInternal_grade (I : Ideal R) : DirectSum.IsInternal (grade I) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨decomposeAux I, decomposeAux_coe I, coe_decomposeAux I⟩

/-- Internal `ℤ`-graded `R`-algebra structure on `extendedReesAlgebra I`. -/
instance gradedAlgebra (I : Ideal R) : GradedAlgebra (grade I) := (isInternal_grade I).gradedAlgebra

@[simp]
theorem coe_decompose_apply (I : Ideal R) (f : extendedReesAlgebra I) (n : ℤ) :
    ((DirectSum.decompose (grade I) f n : extendedReesAlgebra I) : R[T;T⁻¹]) =
      LaurentPolynomial.C ((f : R[T;T⁻¹]).coeff n) * LaurentPolynomial.T n := by
  have hdec : DirectSum.decompose (grade I) f = decomposeAux I f :=
    (isInternal_grade I).1 <| by
      rw [coe_decomposeAux]
      exact (DirectSum.decompose (grade I)).symm_apply_apply f
  rw [hdec, decomposeAux_apply, coe_coe_gradeComponent]

end extendedReesAlgebra

end ExtendedReesSubalgebra

/-! ### Algebra generation, finite type, Noetherianity, and the ordinary Rees embedding -/

section GenerationAndFiniteType

variable {R : Type*} [CommSemiring R]

private lemma C_mul_T_natCast_mem_adjoin {I : Ideal R} {s : Set R} (hs : Ideal.span s = I)
    {m : ℕ} {a : R} (ha : a ∈ I ^ m) :
    LaurentPolynomial.C a * LaurentPolynomial.T m ∈
      Algebra.adjoin R
        ({LaurentPolynomial.T (-1)} ∪
          (fun x : R ↦ LaurentPolynomial.C x * LaurentPolynomial.T 1) '' s) := by
  set A := Algebra.adjoin R
    ({LaurentPolynomial.T (-1)} ∪
      (fun x : R ↦ LaurentPolynomial.C x * LaurentPolynomial.T 1) '' s)
  have hone {x : R} (hx : x ∈ Ideal.span s) :
      LaurentPolynomial.C x * LaurentPolynomial.T 1 ∈ A := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact A.add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc, ← LaurentPolynomial.smul_eq_C_mul]
      exact A.smul_mem hx r
  induction m generalizing a with
  | zero =>
    rw [Nat.cast_zero, LaurentPolynomial.T_zero, mul_one, LaurentPolynomial.C_eq_algebraMap]
    exact A.algebraMap_mem a
  | succ m ih =>
    rw [pow_succ'] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      have hmul := A.mul_mem (hone (hs.symm ▸ hx)) (ih hy)
      have heq : (LaurentPolynomial.C x * LaurentPolynomial.T 1) *
          (LaurentPolynomial.C y * LaurentPolynomial.T m) =
            LaurentPolynomial.C (x * y) * LaurentPolynomial.T (m + 1 : ℕ) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single]
        push_cast
        rw [add_comm]
      rwa [heq] at hmul
    | add x _ y _ hx hy => rw [map_add, add_mul]; exact A.add_mem hx hy

/-- If an ideal `I` is generated by `s : Set R`, then `extendedReesAlgebra I` is generated as an
`R`-algebra by `T⁻¹` together with `{x T | x ∈ s}`. -/
theorem adjoin_invParam_union_eq_extendedReesAlgebra {I : Ideal R} {s : Set R}
    (hs : Ideal.span s = I) :
    Algebra.adjoin R
        ({LaurentPolynomial.T (-1)} ∪
          (fun x : R ↦ LaurentPolynomial.C x * LaurentPolynomial.T 1) '' s) =
      extendedReesAlgebra I := by
  set A := Algebra.adjoin R
    ({LaurentPolynomial.T (-1)} ∪
      (fun x : R ↦ LaurentPolynomial.C x * LaurentPolynomial.T 1) '' s)
  refine le_antisymm (Algebra.adjoin_le ?_) (fun f hf ↦ ?_)
  · rintro g (rfl | ⟨x, hx, rfl⟩)
    · exact extendedReesAlgebra.T_mem_of_nonpos I (by omega)
    · change LaurentPolynomial.C x * LaurentPolynomial.T 1 ∈ extendedReesAlgebra I
      rw [extendedReesAlgebra.C_mul_T_mem_iff, I.extendedReesPiece_one]
      exact hs ▸ Ideal.subset_span hx
  · have hsum : f =
        ∑ n ∈ f.coeff.support, LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n := by
      simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
      exact (AddMonoidAlgebra.sum_coeff_single f).symm
    rw [hsum]
    refine A.sum_mem fun n _ ↦ ?_
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      exact C_mul_T_natCast_mem_adjoin hs (mem_extendedReesAlgebra_iff_nat.mp hf n)
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hn)
      have hpow : LaurentPolynomial.T (-1) ^ k ∈ A :=
        A.pow_mem (Algebra.subset_adjoin (Or.inl rfl)) k
      rw [LaurentPolynomial.T_pow, mul_neg_one] at hpow
      rw [LaurentPolynomial.C_eq_algebraMap]
      exact A.mul_mem (A.algebraMap_mem _) hpow

/-- The extended Rees algebra `extendedReesAlgebra I` is generated as an `R`-algebra by `T⁻¹` and
`{a T | a ∈ I}`. -/
theorem adjoin_invParam_union_ideal_eq_extendedReesAlgebra (I : Ideal R) :
    Algebra.adjoin R
        ({LaurentPolynomial.T (-1)} ∪
          (fun x : R ↦ LaurentPolynomial.C x * LaurentPolynomial.T 1) '' (I : Set R)) =
      extendedReesAlgebra I := adjoin_invParam_union_eq_extendedReesAlgebra (Ideal.span_eq I)

namespace extendedReesAlgebra

/-- If `I : Ideal R` is finitely generated, then `extendedReesAlgebra I` is finitely generated as
an `R`-subalgebra of `R[T;T⁻¹]`. -/
theorem fg {I : Ideal R} (hI : I.FG) : (extendedReesAlgebra I).FG := by
  classical
  obtain ⟨s, hs⟩ := hI
  refine ⟨insert (LaurentPolynomial.T (-1))
    (s.image fun x : R ↦ LaurentPolynomial.C x * LaurentPolynomial.T 1), ?_⟩
  rw [Finset.coe_insert, Finset.coe_image, Set.insert_eq]
  exact adjoin_invParam_union_eq_extendedReesAlgebra hs

/-- If `I : Ideal R` is finitely generated, then `extendedReesAlgebra I` is a finitely generated
`R`-algebra. -/
theorem finiteType_of_fg {I : Ideal R} (hI : I.FG) :
    Algebra.FiniteType R (extendedReesAlgebra I) := ⟨(extendedReesAlgebra I).fg_top.mpr (fg hI)⟩

/-- Over a Noetherian commutative semiring `R`, `extendedReesAlgebra I` is of finite type over
`R`. -/
instance instFiniteType [IsNoetherianRing R] (I : Ideal R) :
    Algebra.FiniteType R (extendedReesAlgebra I) := finiteType_of_fg (IsNoetherian.noetherian I)

end extendedReesAlgebra

end GenerationAndFiniteType

section OrdinaryReesEmbedding

variable {R : Type*} [CommRing R]

namespace extendedReesAlgebra

/-- Over a Noetherian commutative ring `R`, `extendedReesAlgebra I` is a Noetherian ring. -/
instance instIsNoetherianRing [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (extendedReesAlgebra I) :=
  Algebra.FiniteType.isNoetherianRing R (extendedReesAlgebra I)

/-- The `R`-subalgebra of `extendedReesAlgebra I` consisting of elements supported on nonnegative
Laurent degrees (`coeff n = 0` for all `n < 0`). -/
def nonnegSubalgebra (I : Ideal R) : Subalgebra R (extendedReesAlgebra I) where
  carrier := {f | ∀ n : ℤ, n < 0 → (f : R[T;T⁻¹]).coeff n = 0}
  mul_mem' {f g} hf hg n hn := by
    rw [Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul_apply_left]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only
    by_cases hi : i < 0
    · rw [hf i hi, zero_mul]
    · rw [hg (-i + n) (by omega), mul_zero]
  one_mem' n hn := by
    rw [OneMemClass.coe_one, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  add_mem' {f g} hf hg n hn := by
    rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, hf n hn, hg n hn,
      add_zero]
  zero_mem' n _ := by simp
  algebraMap_mem' r n hn := by
    rw [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Definitional carrier formula for `extendedReesAlgebra.nonnegSubalgebra`. -/
lemma nonnegSubalgebra_def (I : Ideal R) :
    (nonnegSubalgebra I : Set (extendedReesAlgebra I)) =
      {f : extendedReesAlgebra I | ∀ n : ℤ, n < 0 → (f : R[T;T⁻¹]).coeff n = 0} := (rfl)

@[simp, grind =]
theorem mem_nonnegSubalgebra_iff {I : Ideal R} {f : extendedReesAlgebra I} :
    f ∈ nonnegSubalgebra I ↔ ∀ n : ℤ, n < 0 → (f : R[T;T⁻¹]).coeff n = 0 := Iff.rfl

end extendedReesAlgebra

namespace reesAlgebra

/-- For `f : reesAlgebra I`, `Polynomial.toLaurentAlg (f : R[X])` belongs to
`extendedReesAlgebra I`. -/
theorem toLaurentAlg_mem_extendedReesAlgebra (I : Ideal R) (f : reesAlgebra I) :
    Polynomial.toLaurentAlg (f : R[X]) ∈ extendedReesAlgebra I := by
  rw [mem_extendedReesAlgebra_iff_nat]
  intro n
  rw [Polynomial.toLaurentAlg_apply, ← LaurentPolynomial.coeff_trunc, Polynomial.trunc_toLaurent]
  exact (mem_reesAlgebra_iff I f).mp f.property n

/-- The canonical injective `R`-algebra homomorphism `reesAlgebra I →ₐ[R] extendedReesAlgebra I`
induced by `X ↦ T` (`Polynomial.toLaurentAlg`). -/
def toExtended (I : Ideal R) : reesAlgebra I →ₐ[R] extendedReesAlgebra I :=
  (Polynomial.toLaurentAlg.comp (reesAlgebra I).val).codRestrict (extendedReesAlgebra I)
    (toLaurentAlg_mem_extendedReesAlgebra I)

/-- Definitional formula for `reesAlgebra.toExtended`. -/
lemma toExtended_def (I : Ideal R) :
    toExtended I =
      (Polynomial.toLaurentAlg.comp (reesAlgebra I).val).codRestrict (extendedReesAlgebra I)
        (toLaurentAlg_mem_extendedReesAlgebra I) := (rfl)

@[simp, grind =]
theorem coe_toExtended_apply (I : Ideal R) (f : reesAlgebra I) :
    (toExtended I f : R[T;T⁻¹]) = Polynomial.toLaurent (f : R[X]) := (rfl)

/-- Nonnegative Laurent coefficients of `reesAlgebra.toExtended I f` match polynomial coefficients
of `f`. -/
theorem coeff_toExtended_natCast (I : Ideal R) (f : reesAlgebra I) (n : ℕ) :
    ((toExtended I f : extendedReesAlgebra I) : R[T;T⁻¹]).coeff (n : ℤ) = (f : R[X]).coeff n := by
  rw [coe_toExtended_apply, ← LaurentPolynomial.coeff_trunc, Polynomial.trunc_toLaurent]

/-- The embedding `reesAlgebra.toExtended I` is injective. -/
theorem toExtended_injective (I : Ideal R) : Function.Injective (toExtended I) :=
  fun _ _ hfg ↦ Subtype.ext (Polynomial.toLaurent_injective (congrArg Subtype.val hfg))

/-- An element `f : extendedReesAlgebra I` belongs to the image of `reesAlgebra.toExtended I` iff
all of its negative-degree Laurent coefficients vanish. -/
theorem range_toExtended (I : Ideal R) (f : extendedReesAlgebra I) :
    f ∈ (toExtended I).range ↔ ∀ n : ℤ, n < 0 → (f : R[T;T⁻¹]).coeff n = 0 := by
  refine ⟨fun ⟨p, hp⟩ n hn ↦ hp ▸ TauCeti.exists_toLaurent_eq_iff.mp ⟨(p : R[X]), rfl⟩ n hn,
    fun hf ↦ ?_⟩
  obtain ⟨q, hq⟩ := TauCeti.exists_toLaurent_eq_iff.mpr hf
  refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
  rw [mem_reesAlgebra_iff]
  intro n
  rw [← Polynomial.trunc_toLaurent q, LaurentPolynomial.coeff_trunc, hq]
  exact mem_extendedReesAlgebra_iff_nat.mp f.property n

/-- The range of `reesAlgebra.toExtended I` equals `extendedReesAlgebra.nonnegSubalgebra I`. -/
theorem range_toExtended_eq_nonnegSubalgebra (I : Ideal R) :
    (toExtended I).range = extendedReesAlgebra.nonnegSubalgebra I := by
  ext f; exact range_toExtended I f

/-- Explicit `R`-algebra isomorphism between the ordinary Rees algebra `reesAlgebra I` and the
nonnegative-degree subalgebra `extendedReesAlgebra.nonnegSubalgebra I`. -/
def equivNonnegExtended (I : Ideal R) :
    reesAlgebra I ≃ₐ[R] extendedReesAlgebra.nonnegSubalgebra I where
  toFun f := ⟨toExtended I f,
    fun n hn ↦ TauCeti.exists_toLaurent_eq_iff.mp ⟨(f : R[X]), rfl⟩ n hn⟩
  invFun g := ⟨LaurentPolynomial.trunc (g.val : R[T;T⁻¹]), by
    rw [mem_reesAlgebra_iff]
    intro n
    rw [LaurentPolynomial.coeff_trunc]
    exact mem_extendedReesAlgebra_iff_nat.mp g.val.property n⟩
  left_inv f := Subtype.ext (Polynomial.trunc_toLaurent (f : R[X]))
  right_inv g := Subtype.ext <| Subtype.ext <| by
    obtain ⟨q, hq⟩ := TauCeti.exists_toLaurent_eq_iff.mpr g.property
    change Polynomial.toLaurent (LaurentPolynomial.trunc (g.val : R[T;T⁻¹])) = (g.val : R[T;T⁻¹])
    rw [← hq, Polynomial.trunc_toLaurent]
  map_mul' f g := Subtype.ext (map_mul (toExtended I) f g)
  map_add' f g := Subtype.ext (map_add (toExtended I) f g)
  map_smul' r f := Subtype.ext (map_smul (toExtended I) r f)

@[simp]
theorem coe_equivNonnegExtended_apply (I : Ideal R) (f : reesAlgebra I) :
    (equivNonnegExtended I f : extendedReesAlgebra I) = toExtended I f := (rfl)

@[simp]
theorem coe_equivNonnegExtended_symm_apply (I : Ideal R)
    (g : extendedReesAlgebra.nonnegSubalgebra I) :
    ((equivNonnegExtended I).symm g : R[X]) = LaurentPolynomial.trunc (g.val : R[T;T⁻¹]) := (rfl)

end reesAlgebra

end OrdinaryReesEmbedding

/-! ### Concrete `[Nontrivial]` witnesses over `ℤ` at `I = Ideal.span {(2 : ℤ)}` -/

section ConcreteIntWitnesses

namespace extendedReesAlgebra

/-- Over `ℤ`, `T⁻¹ + 2 T` lies in `extendedReesAlgebra (Ideal.span {(2 : ℤ)})`, whereas `T` does
not. -/
theorem invParam_add_two_T_mem_and_T_one_notMem_span_two_int :
    (LaurentPolynomial.T (-1) + LaurentPolynomial.C (2 : ℤ) * LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ∈
        extendedReesAlgebra (Ideal.span {(2 : ℤ)}) ∧
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ∉ extendedReesAlgebra (Ideal.span {(2 : ℤ)}) := by
  refine ⟨add_mem (T_mem_of_nonpos _ (by omega)) ?_, fun h ↦ ?_⟩
  · rw [C_mul_T_mem_iff, Ideal.extendedReesPiece_one]
    exact Ideal.mem_span_singleton_self (2 : ℤ)
  · have h1 := mem_extendedReesAlgebra_iff_nat.mp h 1
    simp only [Nat.cast_one, LaurentPolynomial.T_apply, ↓reduceIte, pow_one,
      Ideal.mem_span_singleton] at h1
    omega

/-- Over `ℤ`, `monomialDegreeOne (2 ∈ (2))` lies in `(reesAlgebra.toExtended (2)).range`, whereas
`invParam` does not, and `extendedReesAlgebra (2)` is nontrivial and finitely generated. -/
theorem monomialDegreeOne_mem_and_invParam_notMem_range_toExtended_span_two_int :
    let I0 : Ideal ℤ := Ideal.span {(2 : ℤ)}
    Nontrivial (extendedReesAlgebra I0) ∧ (extendedReesAlgebra I0).FG ∧
      monomialDegreeOne (Ideal.mem_span_singleton_self (2 : ℤ)) ∈
        (reesAlgebra.toExtended I0).range ∧
      invParam I0 ∉ (reesAlgebra.toExtended I0).range := by
  intro I0
  refine ⟨inferInstance, fg ⟨{2}, by simp [I0]⟩, ?_, ?_⟩
  · rw [reesAlgebra.range_toExtended]
    intro n hn
    rw [coe_monomialDegreeOne, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · rw [reesAlgebra.range_toExtended]
    intro h
    have hm1 := h (-1) (by omega)
    simp only [coe_invParam, LaurentPolynomial.T_apply, ↓reduceIte, one_ne_zero] at hm1

end extendedReesAlgebra

end ConcreteIntWitnesses

end
