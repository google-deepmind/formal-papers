/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import TauCeti.RingTheory.PowerSeries.Trunc

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Quotients and Cardinality of Formal Power Series Rings

This module establishes the canonical coefficient bijections for univariate formal power series
`R⟦X⟧`, the classification of finite-length quotients `R⟦X⟧ ⧸ Ideal.span {X ^ s}` as free
`R`-modules `Fin s → R`, and the resulting cardinalities over general rings, infinite rings,
continuum-cardinality rings, and `ℝ`.

## Main definitions

* `PowerSeries.coeffEquivFun`: canonical bijection `R⟦X⟧ ≃ (ℕ → R)` over a semiring.
* `PowerSeries.coeffLinearEquiv`: canonical `R`-linear equivalence `R⟦X⟧ ≃ₗ[R] (ℕ → R)` over a
  commutative semiring.
* `PowerSeries.quotientSpanXPowLinearEquiv`: `R`-linear equivalence
  `(R⟦X⟧ ⧸ Ideal.span {X ^ s}) ≃ₗ[R] (Fin s → R)` over a commutative ring.
* `PowerSeries.quotientSpanXLinearEquiv`: specialization
  `(R⟦X⟧ ⧸ Ideal.span {X}) ≃ₗ[R] R` at `s = 1`.

## Main results

* `PowerSeries.coeffEquivFun_apply`, `PowerSeries.coeffEquivFun_symm_apply`,
  `PowerSeries.coeffLinearEquiv_apply`, `PowerSeries.coeffLinearEquiv_symm_apply`: evaluation and
  inverse rules for coefficient bijections.
* `PowerSeries.card_eq_card_pow_aleph0`, `PowerSeries.card_continuum`,
  `PowerSeries.card_real_powerSeries`: cardinality formulas `#(R⟦X⟧) = #R ^ ℵ₀` and
  `#(ℝ⟦X⟧) = 2 ^ ℵ₀`.
* `PowerSeries.quotientSpanXPowLinearEquiv_mk`,
  `PowerSeries.quotientSpanXPowLinearEquiv_symm_apply`, `PowerSeries.quotientSpanXLinearEquiv_mk`,
  `PowerSeries.quotientSpanXLinearEquiv_symm_apply`: quotient evaluation and inverse rules.
* `PowerSeries.card_quotient_span_X_pow`, `PowerSeries.card_quotient_span_X_pow_zero`,
  `PowerSeries.card_quotient_span_X_pow_of_aleph0_le`,
  `PowerSeries.card_quotient_span_X_pow_of_continuum`,
  `PowerSeries.card_quotient_span_X_pow_real`: cardinalities of `R⟦X⟧ ⧸ Ideal.span {X ^ s}`.

## References

* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley,
  Reading, MA, 1969, ISBN 978-0-201-00361-1.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* Reza Nikandish, *Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals*,
  arXiv:2609.25157 (2026) (source licensed under CC BY 4.0).

## Tags

formal power series, quotient ring, truncation, cardinality, linear equivalence
-/

public section

open Cardinal

universe u

namespace PowerSeries

section CoeffEquiv

/-- Canonical bijection sending a univariate formal power series `f : R⟦X⟧` over a semiring `R`
to its coefficient sequence `fun n ↦ coeff n f`. -/
@[expose] noncomputable def coeffEquivFun (R : Type u) [Semiring R] : R⟦X⟧ ≃ (ℕ → R) where
  toFun f n := coeff n f
  invFun := mk
  left_inv _ := ext fun n ↦ coeff_mk n _
  right_inv a := funext fun n ↦ coeff_mk n a

/-- Definitional expansion of `PowerSeries.coeffEquivFun`. -/
theorem coeffEquivFun_def (R : Type u) [Semiring R] :
    coeffEquivFun R =
      { toFun := fun f n ↦ coeff n f
        invFun := mk
        left_inv := fun _ ↦ ext fun n ↦ coeff_mk n _
        right_inv := fun a ↦ funext fun n ↦ coeff_mk n a } :=
  rfl

/-- Applying `PowerSeries.coeffEquivFun R` to `f` returns its coefficient sequence
`fun n ↦ coeff n f`. -/
@[simp, grind =]
theorem coeffEquivFun_apply {R : Type u} [Semiring R] (f : R⟦X⟧) :
    coeffEquivFun R f = fun n ↦ coeff n f :=
  rfl

/-- Applying `(PowerSeries.coeffEquivFun R).symm` to a sequence `a : ℕ → R` yields `mk a`. -/
@[simp, grind =]
theorem coeffEquivFun_symm_apply {R : Type u} [Semiring R] (a : ℕ → R) :
    (coeffEquivFun R).symm a = mk a :=
  rfl

/-- Canonical `R`-linear isomorphism between univariate formal power series `R⟦X⟧` over a
commutative semiring `R` and coefficient sequences `ℕ → R`. -/
@[expose] noncomputable def coeffLinearEquiv (R : Type u) [CommSemiring R] :
    R⟦X⟧ ≃ₗ[R] (ℕ → R) where
  __ := coeffEquivFun R
  map_add' f g := funext fun n ↦ map_add (coeff n) f g
  map_smul' r f := funext fun n ↦ map_smul (coeff n) r f

/-- Definitional expansion of `PowerSeries.coeffLinearEquiv`. -/
theorem coeffLinearEquiv_def (R : Type u) [CommSemiring R] :
    coeffLinearEquiv R =
      { coeffEquivFun R with
        map_add' := fun f g ↦ funext fun n ↦ map_add (coeff n) f g
        map_smul' := fun r f ↦ funext fun n ↦ map_smul (coeff n) r f } :=
  rfl

/-- Applying `PowerSeries.coeffLinearEquiv R` to `f` returns its coefficient sequence
`fun n ↦ coeff n f`. -/
@[simp, grind =]
theorem coeffLinearEquiv_apply {R : Type u} [CommSemiring R] (f : R⟦X⟧) :
    coeffLinearEquiv R f = fun n ↦ coeff n f :=
  rfl

/-- Applying `(PowerSeries.coeffLinearEquiv R).symm` to a sequence `a : ℕ → R` yields `mk a`. -/
@[simp, grind =]
theorem coeffLinearEquiv_symm_apply {R : Type u} [CommSemiring R] (a : ℕ → R) :
    (coeffLinearEquiv R).symm a = mk a :=
  rfl

/-- Cardinality of the univariate formal power series semiring `R⟦X⟧` over a semiring `R`:
`#(R⟦X⟧) = #R ^ ℵ₀`. -/
theorem card_eq_card_pow_aleph0 (R : Type u) [Semiring R] : #(R⟦X⟧) = #R ^ ℵ₀ := by
  rw [Cardinal.mk_congr (coeffEquivFun R), Cardinal.mk_arrow, Cardinal.lift_uzero]
  rfl

/-- If `R` is a semiring of continuum cardinality `2 ^ ℵ₀`, then `R⟦X⟧` also has cardinality
`2 ^ ℵ₀`. -/
theorem card_continuum (R : Type u) [Semiring R] (hR : #R = 2 ^ ℵ₀) : #(R⟦X⟧) = 2 ^ ℵ₀ := by
  rw [card_eq_card_pow_aleph0, hR, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-- The real formal power series ring `ℝ⟦X⟧` has cardinality `2 ^ ℵ₀`. -/
theorem card_real_powerSeries : #(ℝ⟦X⟧) = 2 ^ ℵ₀ :=
  card_continuum ℝ (Cardinal.mk_real.trans Cardinal.two_power_aleph0.symm)

end CoeffEquiv

section QuotientEquiv

/-- Canonical `R`-linear equivalence `(R⟦X⟧ ⧸ Ideal.span {X ^ s}) ≃ₗ[R] (Fin s → R)` sending
the coset of `f` to `(coeff 0 f, ..., coeff (s - 1) f)`. -/
@[expose] noncomputable def quotientSpanXPowLinearEquiv (R : Type u) [CommRing R] (s : ℕ) :
    (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ s}) ≃ₗ[R] (Fin s → R) :=
  let φ : R⟦X⟧ →ₗ[R] (Fin s → R) :=
    { toFun := fun f i ↦ coeff (i : ℕ) f
      map_add' := fun f g ↦ funext fun i ↦ map_add (coeff (i : ℕ)) f g
      map_smul' := fun r f ↦ funext fun i ↦ map_smul (coeff (i : ℕ)) r f }
  ((Submodule.Quotient.restrictScalarsEquiv R
        (Ideal.span {(X : R⟦X⟧) ^ s})).symm.trans
      (Submodule.quotEquivOfEq
        ((Ideal.span {(X : R⟦X⟧) ^ s}).restrictScalars R)
        (LinearMap.ker φ)
        (by
          ext f
          simp only [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
            PowerSeries.X_pow_dvd_iff, LinearMap.mem_ker, φ, funext_iff,
            LinearMap.coe_mk, AddHom.coe_mk, Fin.forall_iff]
          rfl))).trans
    (LinearMap.quotKerEquivOfSurjective φ fun a ↦
      ⟨∑ i : Fin s, C (a i) * X ^ (i : ℕ), funext fun i ↦ by
        simpa [φ] using PowerSeries.coeff_sum_C_mul_X_pow a (i : ℕ)⟩)

/-- Definitional expansion of `PowerSeries.quotientSpanXPowLinearEquiv`. -/
theorem quotientSpanXPowLinearEquiv_def (R : Type u) [CommRing R] (s : ℕ) :
    quotientSpanXPowLinearEquiv R s =
      let φ : R⟦X⟧ →ₗ[R] (Fin s → R) :=
        { toFun := fun f i ↦ coeff (i : ℕ) f
          map_add' := fun f g ↦ funext fun i ↦ map_add (coeff (i : ℕ)) f g
          map_smul' := fun r f ↦ funext fun i ↦ map_smul (coeff (i : ℕ)) r f }
      ((Submodule.Quotient.restrictScalarsEquiv R
            (Ideal.span {(X : R⟦X⟧) ^ s})).symm.trans
          (Submodule.quotEquivOfEq
            ((Ideal.span {(X : R⟦X⟧) ^ s}).restrictScalars R)
            (LinearMap.ker φ)
            (by
              ext f
              simp only [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
                PowerSeries.X_pow_dvd_iff, LinearMap.mem_ker, φ, funext_iff,
                LinearMap.coe_mk, AddHom.coe_mk, Fin.forall_iff]
              rfl))).trans
        (LinearMap.quotKerEquivOfSurjective φ fun a ↦
          ⟨∑ i : Fin s, C (a i) * X ^ (i : ℕ), funext fun i ↦ by
            simpa [φ] using PowerSeries.coeff_sum_C_mul_X_pow a (i : ℕ)⟩) :=
  rfl

/-- Evaluating `PowerSeries.quotientSpanXPowLinearEquiv R s` on the quotient coset of `f` extracts
its first `s` coefficients `fun i : Fin s ↦ coeff (i : ℕ) f`. -/
@[simp, grind =]
theorem quotientSpanXPowLinearEquiv_mk {R : Type u} [CommRing R] (s : ℕ) (f : R⟦X⟧) :
    quotientSpanXPowLinearEquiv R s (Ideal.Quotient.mk (Ideal.span {X ^ s}) f) =
      fun i : Fin s ↦ coeff (i : ℕ) f :=
  rfl

/-- Evaluating `(PowerSeries.quotientSpanXPowLinearEquiv R s).symm` on `a : Fin s → R` returns the
quotient coset of `∑ i : Fin s, C (a i) * X ^ (i : ℕ)`. -/
@[simp, grind =]
theorem quotientSpanXPowLinearEquiv_symm_apply {R : Type u} [CommRing R] (s : ℕ)
    (a : Fin s → R) :
    (quotientSpanXPowLinearEquiv R s).symm a =
      Ideal.Quotient.mk (Ideal.span {X ^ s}) (∑ i : Fin s, C (a i) * X ^ (i : ℕ)) := by
  apply (quotientSpanXPowLinearEquiv R s).injective
  rw [LinearEquiv.apply_symm_apply, quotientSpanXPowLinearEquiv_mk]
  ext i
  simpa using (PowerSeries.coeff_sum_C_mul_X_pow a (i : ℕ)).symm

/-- Canonical `R`-linear equivalence `(R⟦X⟧ ⧸ Ideal.span {X}) ≃ₗ[R] R` sending the coset of `f`
to its constant coefficient `constantCoeff f`. -/
@[expose] noncomputable def quotientSpanXLinearEquiv (R : Type u) [CommRing R] :
    (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) ≃ₗ[R] R :=
  (((Submodule.quotEquivOfEq (Ideal.span {(X : R⟦X⟧)}) (Ideal.span {(X : R⟦X⟧) ^ 1})
        (by rw [pow_one])).restrictScalars R).trans
      (quotientSpanXPowLinearEquiv R 1)).trans
    (LinearEquiv.funUnique (Fin 1) R R)

/-- Definitional expansion of `PowerSeries.quotientSpanXLinearEquiv`. -/
theorem quotientSpanXLinearEquiv_def (R : Type u) [CommRing R] :
    quotientSpanXLinearEquiv R =
      (((Submodule.quotEquivOfEq (Ideal.span {(X : R⟦X⟧)}) (Ideal.span {(X : R⟦X⟧) ^ 1})
            (by rw [pow_one])).restrictScalars R).trans
          (quotientSpanXPowLinearEquiv R 1)).trans
        (LinearEquiv.funUnique (Fin 1) R R) :=
  rfl

/-- Evaluating `PowerSeries.quotientSpanXLinearEquiv R` on the quotient coset of `f` returns its
constant coefficient `constantCoeff f`. -/
@[simp, grind =]
theorem quotientSpanXLinearEquiv_mk {R : Type u} [CommRing R] (f : R⟦X⟧) :
    quotientSpanXLinearEquiv R (Ideal.Quotient.mk (Ideal.span {X}) f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  rfl

/-- Evaluating `(PowerSeries.quotientSpanXLinearEquiv R).symm` on `r : R` returns the quotient
coset of `C r`. -/
@[simp, grind =]
theorem quotientSpanXLinearEquiv_symm_apply {R : Type u} [CommRing R] (r : R) :
    (quotientSpanXLinearEquiv R).symm r = Ideal.Quotient.mk (Ideal.span {X}) (C r) := by
  apply (quotientSpanXLinearEquiv R).injective
  simp

end QuotientEquiv

section QuotientCard

/-- Cardinality of the finite-length quotient `R⟦X⟧ ⧸ Ideal.span {X ^ s}` over a commutative ring
`R`: `#(R⟦X⟧ ⧸ Ideal.span {X ^ s}) = #R ^ s`. -/
theorem card_quotient_span_X_pow (R : Type u) [CommRing R] (s : ℕ) :
    #(R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ s}) = #R ^ s := by
  rw [Cardinal.mk_congr (quotientSpanXPowLinearEquiv R s).toEquiv, Cardinal.mk_arrow,
    Cardinal.lift_uzero, Cardinal.lift_mk_fin, Cardinal.power_natCast]

/-- For `s = 0`, `Ideal.span {X ^ 0} = ⊤` and the quotient `R⟦X⟧ ⧸ Ideal.span {X ^ 0}` has
cardinality `1`. -/
theorem card_quotient_span_X_pow_zero (R : Type u) [CommRing R] :
    #(R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ 0}) = 1 := by
  rw [card_quotient_span_X_pow, pow_zero]

/-- If `R` is an infinite commutative ring (`ℵ₀ ≤ #R`), then for every positive integer `s > 0`,
the quotient `R⟦X⟧ ⧸ Ideal.span {X ^ s}` has cardinality `#R`. -/
theorem card_quotient_span_X_pow_of_aleph0_le (R : Type u) [CommRing R] (hR : ℵ₀ ≤ #R)
    {s : ℕ} (hs : 0 < s) : #(R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ s}) = #R := by
  rw [card_quotient_span_X_pow]
  exact Cardinal.power_nat_eq hR hs

/-- If `R` is a commutative ring of continuum cardinality `2 ^ ℵ₀`, then for every positive
integer `s > 0`, the quotient `R⟦X⟧ ⧸ Ideal.span {X ^ s}` has cardinality `2 ^ ℵ₀`. -/
theorem card_quotient_span_X_pow_of_continuum (R : Type u) [CommRing R] (hR : #R = 2 ^ ℵ₀)
    {s : ℕ} (hs : 0 < s) : #(R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ s}) = 2 ^ ℵ₀ := by
  have hinf : ℵ₀ ≤ #R := by
    rw [hR]
    exact Cardinal.two_power_aleph0 ▸ Cardinal.aleph0_le_continuum
  rw [card_quotient_span_X_pow_of_aleph0_le R hinf hs, hR]

/-- For every positive integer `s > 0`, the real quotient `ℝ⟦X⟧ ⧸ Ideal.span {X ^ s}` has
cardinality `2 ^ ℵ₀`. -/
theorem card_quotient_span_X_pow_real {s : ℕ} (hs : 0 < s) :
    #(ℝ⟦X⟧ ⧸ Ideal.span {(X : ℝ⟦X⟧) ^ s}) = 2 ^ ℵ₀ :=
  card_quotient_span_X_pow_of_continuum ℝ
    (Cardinal.mk_real.trans Cardinal.two_power_aleph0.symm) hs

end QuotientCard

end PowerSeries
