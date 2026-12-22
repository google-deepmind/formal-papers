/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.NumberField.IndexForm.FieldIndex
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor
public import TauCeti.NumberTheory.NumberField.Monogenic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Hensel's Criterion for Common Index Divisors and the Field Index

Compatibility interface delegating Hensel's 1894 common index divisor criterion and intrinsic field
index results to `PaperLib.NumberTheory.NumberField.IndexForm.FieldIndex`, and re-exporting the
`ZMod p` monic irreducible polynomial counts from `PaperLib.FieldTheory.Finite.IrreducibleCount`.

## Main results

* `NumberField.exists_integralPrimitiveElement`: every number field admits an integral primitive
  element.
* `NumberField.fieldIndex_dvd`: `PaperLib.NumberField.fieldIndex K` divides the index of every
  integral primitive element.
* `NumberField.dvd_fieldIndex_iff_isCommonIndexDivisor`: $p \mid i(K)$ if and only if $p$ is a
  common index divisor of $K$.
* `NumberField.fieldIndex_eq_one_iff`: $i(K) = 1$ if and only if no prime is a common index
  divisor of $K$.
* `NumberField.not_isCommonIndexDivisor_of_forall_ncard_le`: the sufficiency direction of Hensel's
  criterion.
* `NumberField.isCommonIndexDivisor_iff_exists_ncard_lt`: Hensel's criterion characterizing common
  index divisors.
* `NumberField.dvd_fieldIndex_iff_exists_ncard_lt`: Hensel's criterion stated in terms of the
  field index $i(K)$.

## References

* K. Hensel, *Arithmetische Untersuchungen über die gemeinsamen außerwesentlichen
  Discriminantentheiler einer Gattung*, J. Reine Angew. Math. 113 (1894), 128–160.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer, 2004,
  Ch. 4 §4.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace NumberField

/-! ### Existence of integral primitive elements and the field index -/

/-- Every number field admits an integral primitive element. -/
theorem exists_integralPrimitiveElement (K : Type*) [Field K] [NumberField K] :
    Nonempty (IntegralPrimitiveElement K) :=
  PaperLib.NumberField.nonempty_integralPrimitiveElement K

variable {K : Type*} [Field K] [NumberField K]

/-- The field index divides the index of every integral primitive element. -/
theorem fieldIndex_dvd (θ : IntegralPrimitiveElement K) :
    PaperLib.NumberField.fieldIndex K ∣ θ.index :=
  PaperLib.NumberField.fieldIndex_dvd_index θ

/-- A natural number `p` divides `PaperLib.NumberField.fieldIndex K` if and only if `p` is a
common index divisor of `K`. -/
theorem dvd_fieldIndex_iff_isCommonIndexDivisor {p : ℕ} :
    p ∣ PaperLib.NumberField.fieldIndex K ↔ IsCommonIndexDivisor p K :=
  PaperLib.NumberField.isCommonIndexDivisor_iff_dvd_fieldIndex.symm

/-- The field index equals `1` if and only if `K` has no prime common index divisor. -/
theorem fieldIndex_eq_one_iff :
    PaperLib.NumberField.fieldIndex K = 1 ↔ ∀ p : ℕ, p.Prime → ¬ IsCommonIndexDivisor p K :=
  PaperLib.NumberField.fieldIndex_eq_one_iff

/-! ### Hensel's criterion (1894) -/

/-- **Hensel's criterion (sufficiency direction).** If for every positive integer `d`, the number of
primes of `𝓞 K` above `p` of residue degree `d` is at most the number of monic irreducible
polynomials of degree `d` over `ZMod p`, then `p` is not a common index divisor of `K`. -/
theorem not_isCommonIndexDivisor_of_forall_ncard_le (p : ℕ) [Fact p.Prime]
    (h : ∀ d : ℕ, 0 < d →
      (primesOverOfInertiaDeg K p d).ncard ≤
        (monicIrreduciblesOfDegree (ZMod p) d).ncard) :
    ¬ IsCommonIndexDivisor p K :=
  PaperLib.NumberField.not_isCommonIndexDivisor_of_forall_ncard_le p K h

/-- **Hensel's criterion (1894).** A prime `p` is a common index divisor of a number field `K`
if and only if there exists a positive integer `d` such that `𝓞 K` has strictly more primes above
`p` of residue degree `d` than there are monic irreducible polynomials of degree `d` over
`ZMod p`. -/
theorem isCommonIndexDivisor_iff_exists_ncard_lt (p : ℕ) [Fact p.Prime] :
    IsCommonIndexDivisor p K ↔
      ∃ d : ℕ, 0 < d ∧
        (monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (primesOverOfInertiaDeg K p d).ncard :=
  PaperLib.NumberField.isCommonIndexDivisor_iff_exists_ncard_lt_ncard p K

/-- **Hensel's criterion for the field index.** A prime `p` divides
`PaperLib.NumberField.fieldIndex K` if and only if there exists a positive integer `d` such that
`𝓞 K` has strictly more primes above `p` of residue degree `d` than there are monic irreducible
polynomials of degree `d` over `ZMod p`. -/
theorem dvd_fieldIndex_iff_exists_ncard_lt (p : ℕ) [Fact p.Prime] :
    p ∣ PaperLib.NumberField.fieldIndex K ↔
      ∃ d : ℕ, 0 < d ∧
        (monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (primesOverOfInertiaDeg K p d).ncard :=
  PaperLib.NumberField.dvd_fieldIndex_iff_exists_ncard_lt p K

end NumberField
