/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.LaurentSeries

import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Coefficientwise Derivations on Hahn Series, Formal Power Series, and Formal Laurent Series

Given a commutative semiring `R`, a commutative `R`-algebra `A`, and an `R`-derivation
`D : Derivation R A A`, applying `D` term-by-term to coefficients induces canonical `R`-derivations
under standard Lean axioms:

1. `HahnSeries.coeffDerivation D : Derivation R (HahnSeries Γ A) (HahnSeries Γ A)` for any
   partially ordered cancellative commutative additive monoid `Γ`;
2. `PowerSeries.coeffDerivation D : Derivation R A⟦X⟧ A⟦X⟧` on univariate formal power series;
3. `LaurentSeries.coeffDerivation D : Derivation R A⸨X⸩ A⸨X⸩` on formal Laurent series, respecting
   the `R`-algebra structure inherited from `A⟦X⟧` via `HahnSeries.ofPowerSeries`.

Over commutative rings `R` and `A`, each lift is `R`-linear and preserves the Lie commutator bracket
`⁅D₁, D₂⁆`, yielding `R`-Lie algebra homomorphisms `HahnSeries.coeffDerivationLieHom`,
`PowerSeries.coeffDerivationLieHom`, and `LaurentSeries.coeffDerivationLieHom`.

## Main definitions

* `HahnSeries.coeffDerivation`, `HahnSeries.coeffDerivationLieHom`: termwise derivation lift and
  induced `R`-Lie algebra homomorphism on `HahnSeries Γ A`.
* `PowerSeries.coeffDerivation`, `PowerSeries.coeffDerivationLieHom`: termwise derivation lift and
  induced `R`-Lie algebra homomorphism on `A⟦X⟧`.
* `LaurentSeries.coeffDerivation`, `LaurentSeries.coeffDerivationLieHom`: termwise derivation lift
  and induced `R`-Lie algebra homomorphism on `A⸨X⸩`.
* `LaurentSeries.instDerivationSMulCommClass`, `LaurentSeries.instDerivationBracket`,
  `LaurentSeries.instDerivationLieRing`, `LaurentSeries.instDerivationLieAlgebra`: scoped Lie
  algebra structure on `Derivation R A⸨X⸩ A⸨X⸩`.

## Main results

* `HahnSeries.coeff_coeffDerivation`, `HahnSeries.coeffDerivation_single`,
  `HahnSeries.coeffDerivation_C`, `HahnSeries.support_coeffDerivation_subset`,
  `HahnSeries.coeffDerivation_apply_eq_zero_iff`, `HahnSeries.coeffDerivation_eq_zero_iff`,
  `HahnSeries.coeffDerivation_commutator`: coefficient formulas, kernel characterization, and
  commutator preservation on Hahn series.
* `PowerSeries.coeff_coeffDerivation`, `PowerSeries.coeffDerivation_X`,
  `PowerSeries.coeffDerivation_C`, `PowerSeries.coeffDerivation_monomial`,
  `PowerSeries.coeffDerivation_apply_eq_zero_iff`, `PowerSeries.coeffDerivation_eq_zero_iff`,
  `PowerSeries.coeffDerivation_commutator`: coefficient formulas, kernel characterization, and
  commutator preservation on formal power series.
* `LaurentSeries.coeff_coeffDerivation`, `LaurentSeries.coeffDerivation_single`,
  `LaurentSeries.coeffDerivation_C`, `LaurentSeries.coeffDerivation_ofPowerSeries`,
  `LaurentSeries.coeffDerivation_apply_eq_zero_iff`, `LaurentSeries.coeffDerivation_eq_zero_iff`,
  `LaurentSeries.coeffDerivation_commutator`: coefficient formulas, compatibility with power series
  inclusion, kernel characterization, and commutator preservation on formal Laurent series.
* `LaurentSeries.coeffDerivation_pderiv_single_neg_one_one`,
  `LaurentSeries.coeffDerivation_pderiv_single_neg_one_X`,
  `LaurentSeries.coeffDerivation_pderiv_ne_zero`,
  `LaurentSeries.lie_coeffDerivation_pderiv_ne_zero`: concrete witnesses on `(MvPolynomial ℕ ℚ)⸨X⸩`.

## References

* A. Aparicio Monforte and M. Kauers, *Formal Laurent series in several variables*,
  Expositiones Mathematicae 31 (2013), no. 4, 350–367 (doi:10.1016/j.exmath.2013.01.004).
* N. Bourbaki, *Algebra II: Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin, 1990
  (ISBN 3-540-19375-8).
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987 (doi:10.1017/cbo9781139171762, ISBN 978-0-521-36764-6).
* E. Yu. Bunkova, *Polynomial vector fields in $\mathbb{C}^\infty$ determining differentiation
  of hyperelliptic functions of any genus*, arXiv:2512.14605 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace HahnSeries

section Semiring

variable {Γ R A : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommSemiring R] [CommSemiring A] [Algebra R A]

private lemma map_derivation_leibniz (D : Derivation R A A) (x y : HahnSeries Γ A) :
    (x * y).map D = x * y.map D + y * x.map D := by
  ext g
  simp only [coeff_add, map_coeff]
  rw [coeff_mul,
    coeff_mul_right' y.isPWO_support (fun a ha h0 ↦ ha (by simp [h0])),
    mul_comm y,
    coeff_mul_left' x.isPWO_support (fun a ha h0 ↦ ha (by simp [h0])),
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp [D.leibniz, smul_eq_mul, mul_comm]

/-- The coefficientwise `R`-derivation on `HahnSeries Γ A` induced by an `R`-derivation `D` on
`A`, applying `D` to each coefficient `x.coeff g`. -/
@[expose] def coeffDerivation (D : Derivation R A A) :
    Derivation R (HahnSeries Γ A) (HahnSeries Γ A) where
  toFun x := x.map D
  map_add' x y := by
    ext g
    simp
  map_smul' r x := by
    ext g
    simp
  map_one_eq_zero' := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_coeff]
    by_cases hg : g = 0 <;> simp [hg]
  leibniz' x y := by
    simpa [smul_eq_mul] using map_derivation_leibniz D x y

/-- Unfolding characterization of `HahnSeries.coeffDerivation` via `HahnSeries.map`. -/
theorem coeffDerivation_def (D : Derivation R A A) (x : HahnSeries Γ A) :
    coeffDerivation D x = x.map D :=
  rfl

/-- Coefficient formula for `HahnSeries.coeffDerivation`. -/
@[simp, grind =]
theorem coeff_coeffDerivation (D : Derivation R A A) (x : HahnSeries Γ A) (g : Γ) :
    (coeffDerivation D x).coeff g = D (x.coeff g) :=
  rfl

/-- `HahnSeries.coeffDerivation` maps `single g a` to `single g (D a)`. -/
@[simp]
theorem coeffDerivation_single (D : Derivation R A A) (g : Γ) (a : A) :
    coeffDerivation D (single g a) = single g (D a) := by
  ext h
  by_cases hh : h = g <;> simp [hh]

/-- `HahnSeries.coeffDerivation` maps constant Hahn series `C a` to `C (D a)`. -/
theorem coeffDerivation_C (D : Derivation R A A) (a : A) :
    coeffDerivation (Γ := Γ) D (C a) = C (D a) := by
  ext g
  by_cases hg : g = 0 <;> simp [hg]

/-- Support containment for `HahnSeries.coeffDerivation`. -/
theorem support_coeffDerivation_subset (D : Derivation R A A) (x : HahnSeries Γ A) :
    (coeffDerivation D x).support ⊆ x.support :=
  support_map_subset x (D : ZeroHom A A)

/-- A Hahn series is annihilated by `coeffDerivation D` if and only if `D` annihilates every
coefficient. -/
theorem coeffDerivation_apply_eq_zero_iff (D : Derivation R A A) (x : HahnSeries Γ A) :
    coeffDerivation D x = 0 ↔ ∀ g, D (x.coeff g) = 0 := by
  simp only [HahnSeries.ext_iff, funext_iff, coeff_coeffDerivation, coeff_zero]

/-- The coefficientwise derivation on `HahnSeries Γ A` vanishes identically if and only if the
underlying coefficient derivation `D` is zero. -/
theorem coeffDerivation_eq_zero_iff (D : Derivation R A A) :
    coeffDerivation (Γ := Γ) D = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ Derivation.ext fun a ↦ ?_, fun h ↦ by ext x g; simp [h]⟩
  have h0 := congrArg
    (fun δ : Derivation R (HahnSeries Γ A) (HahnSeries Γ A) ↦ (δ (single 0 a)).coeff 0) h
  simpa using h0

@[simp]
theorem coeffDerivation_zero :
    coeffDerivation (Γ := Γ) (0 : Derivation R A A) = 0 := by
  ext x g
  simp

@[simp]
theorem coeffDerivation_add (D₁ D₂ : Derivation R A A) :
    coeffDerivation (Γ := Γ) (D₁ + D₂) = coeffDerivation D₁ + coeffDerivation D₂ := by
  ext x g
  simp

@[simp]
theorem coeffDerivation_smul (r : R) (D : Derivation R A A) :
    coeffDerivation (Γ := Γ) (r • D) = r • coeffDerivation D := by
  ext x g
  simp

end Semiring

section Ring

variable {Γ R A : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R] [CommRing A] [Algebra R A]

@[simp]
theorem coeffDerivation_neg (D : Derivation R A A) :
    coeffDerivation (Γ := Γ) (-D) = -coeffDerivation (Γ := Γ) D := by
  ext x g
  simp

@[simp]
theorem coeffDerivation_sub (D₁ D₂ : Derivation R A A) :
    coeffDerivation (Γ := Γ) (D₁ - D₂) = coeffDerivation D₁ - coeffDerivation D₂ := by
  ext x g
  simp

/-- The commutator of two coefficientwise Hahn series derivations is the coefficientwise lift of
their commutator. -/
@[simp]
theorem coeffDerivation_commutator (D₁ D₂ : Derivation R A A) :
    ⁅coeffDerivation (Γ := Γ) D₁, coeffDerivation (Γ := Γ) D₂⁆ = coeffDerivation ⁅D₁, D₂⁆ := by
  ext x g
  simp [Derivation.commutator_apply]

/-- The `R`-Lie algebra homomorphism sending an `R`-derivation on `A` to its coefficientwise
derivation on `HahnSeries Γ A`. -/
@[expose] def coeffDerivationLieHom :
    Derivation R A A →ₗ⁅R⁆ Derivation R (HahnSeries Γ A) (HahnSeries Γ A) where
  toFun := coeffDerivation
  map_add' D₁ D₂ := coeffDerivation_add D₁ D₂
  map_smul' r D := coeffDerivation_smul r D
  map_lie' {D₁ D₂} := (coeffDerivation_commutator D₁ D₂).symm

@[simp]
theorem coeffDerivationLieHom_apply (D : Derivation R A A) :
    coeffDerivationLieHom (Γ := Γ) D = coeffDerivation D :=
  rfl

end Ring

end HahnSeries

namespace PowerSeries

section Semiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The coefficientwise `R`-derivation on formal power series `A⟦X⟧` induced by an
`R`-derivation `D` on `A`. -/
@[expose] def coeffDerivation (D : Derivation R A A) : Derivation R A⟦X⟧ A⟦X⟧ where
  toFun f := mk fun n ↦ D (coeff n f)
  map_add' f g := by
    ext n
    simp only [coeff_mk, map_add]
  map_smul' r f := by
    ext n
    simp only [RingHom.id_apply, coeff_mk, coeff_smul, D.map_smul]
  map_one_eq_zero' := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_one, map_zero]
    split_ifs <;> simp
  leibniz' f g := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_add, coeff_mk]
    rw [mul_comm g, coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [D.leibniz, mul_comm]

/-- Explicit unfolding of `PowerSeries.coeffDerivation` via `PowerSeries.mk`. -/
theorem coeffDerivation_def (D : Derivation R A A) (f : A⟦X⟧) :
    coeffDerivation D f = mk fun n ↦ D (coeff n f) :=
  rfl

/-- Coefficient formula for `PowerSeries.coeffDerivation`. -/
@[simp, grind =]
theorem coeff_coeffDerivation (D : Derivation R A A) (f : A⟦X⟧) (n : ℕ) :
    coeff n (coeffDerivation D f) = D (coeff n f) := by
  rw [coeffDerivation_def, coeff_mk]

/-- `PowerSeries.coeffDerivation` annihilates the indeterminate `X`. -/
@[simp]
theorem coeffDerivation_X (D : Derivation R A A) :
    coeffDerivation D (X : A⟦X⟧) = 0 := by
  ext n
  simp only [coeff_coeffDerivation, coeff_X, map_zero]
  split_ifs <;> simp

/-- `PowerSeries.coeffDerivation` maps constant power series `C a` to `C (D a)`. -/
@[simp]
theorem coeffDerivation_C (D : Derivation R A A) (a : A) :
    coeffDerivation D (C a) = C (D a) := by
  ext n
  simp only [coeff_coeffDerivation, coeff_C]
  split_ifs <;> simp

/-- `PowerSeries.coeffDerivation` maps `monomial n a` to `monomial n (D a)`. -/
@[simp]
theorem coeffDerivation_monomial (D : Derivation R A A) (n : ℕ) (a : A) :
    coeffDerivation D (monomial n a) = monomial n (D a) := by
  ext m
  simp only [coeff_coeffDerivation, coeff_monomial]
  split_ifs <;> simp

/-- A formal power series is annihilated by `coeffDerivation D` if and only if `D` annihilates
every coefficient. -/
theorem coeffDerivation_apply_eq_zero_iff (D : Derivation R A A) (f : A⟦X⟧) :
    coeffDerivation D f = 0 ↔ ∀ n, D (coeff n f) = 0 := by
  simp only [PowerSeries.ext_iff, coeff_coeffDerivation, map_zero]

/-- The coefficientwise derivation on `A⟦X⟧` vanishes identically if and only if `D = 0`. -/
theorem coeffDerivation_eq_zero_iff (D : Derivation R A A) :
    coeffDerivation D = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ Derivation.ext fun a ↦ ?_, fun h ↦ by ext f n; simp [h]⟩
  have h0 := congrArg (fun δ : Derivation R A⟦X⟧ A⟦X⟧ ↦ coeff 0 (δ (C a))) h
  simpa using h0

@[simp]
theorem coeffDerivation_zero :
    coeffDerivation (0 : Derivation R A A) = 0 := by
  ext f n
  simp

@[simp]
theorem coeffDerivation_add (D₁ D₂ : Derivation R A A) :
    coeffDerivation (D₁ + D₂) = coeffDerivation D₁ + coeffDerivation D₂ := by
  ext f n
  simp

@[simp]
theorem coeffDerivation_smul (r : R) (D : Derivation R A A) :
    coeffDerivation (r • D) = r • coeffDerivation D := by
  ext f n
  simp

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

@[simp]
theorem coeffDerivation_neg (D : Derivation R A A) :
    coeffDerivation (-D) = -coeffDerivation D := by
  ext f n
  simp

@[simp]
theorem coeffDerivation_sub (D₁ D₂ : Derivation R A A) :
    coeffDerivation (D₁ - D₂) = coeffDerivation D₁ - coeffDerivation D₂ := by
  ext f n
  simp

/-- The commutator of two coefficientwise power series derivations is the coefficientwise lift of
their commutator. -/
@[simp]
theorem coeffDerivation_commutator (D₁ D₂ : Derivation R A A) :
    ⁅coeffDerivation D₁, coeffDerivation D₂⁆ = coeffDerivation ⁅D₁, D₂⁆ := by
  ext f n
  simp [Derivation.commutator_apply]

/-- The `R`-Lie algebra homomorphism sending an `R`-derivation on `A` to its coefficientwise
derivation on `A⟦X⟧`. -/
@[expose] def coeffDerivationLieHom : Derivation R A A →ₗ⁅R⁆ Derivation R A⟦X⟧ A⟦X⟧ where
  toFun := coeffDerivation
  map_add' D₁ D₂ := coeffDerivation_add D₁ D₂
  map_smul' r D := coeffDerivation_smul r D
  map_lie' {D₁ D₂} := (coeffDerivation_commutator D₁ D₂).symm

@[simp]
theorem coeffDerivationLieHom_apply (D : Derivation R A A) :
    coeffDerivationLieHom D = coeffDerivation D :=
  rfl

end Ring

end PowerSeries

namespace LaurentSeries

open scoped PowerSeries

section LaurentSeriesLie

/-- Scalar multiplication by `R` on `A⸨X⸩` commutes with multiplication in `A⸨X⸩`. -/
scoped instance (priority := 90) instDerivationSMulCommClass
    {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] :
    SMulCommClass R A⸨X⸩ A⸨X⸩ where
  smul_comm r x y := by
    simp only [smul_eq_mul]
    rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
      ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, mul_left_comm]

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The commutator bracket on Laurent derivations `Derivation R A⸨X⸩ A⸨X⸩` over any commutative
`R`-algebra `A`. -/
scoped instance (priority := 90) instDerivationBracket :
    Bracket (Derivation R A⸨X⸩ A⸨X⸩) (Derivation R A⸨X⸩ A⸨X⸩) where
  bracket δ ε :=
    { toFun := fun f ↦ δ (ε f) - ε (δ f)
      map_add' := fun f g ↦ by simp only [map_add]; abel
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ε.map_smul, δ.map_smul,
          ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, ← Algebra.smul_def,
          ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, ← Algebra.smul_def,
          δ.map_smul, ε.map_smul, ← smul_sub]
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.map_one_eq_zero,
          Derivation.map_zero, sub_self]
      leibniz' := fun f g ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, Derivation.leibniz, smul_eq_mul]
        ring }

@[scoped simp]
theorem derivation_commutator_apply (δ ε : Derivation R A⸨X⸩ A⸨X⸩) (f : A⸨X⸩) :
    ⁅δ, ε⁆ f = δ (ε f) - ε (δ f) :=
  rfl

/-- The commutator Lie ring on Laurent derivations `Derivation R A⸨X⸩ A⸨X⸩` with coefficientwise
codomain scalars over any commutative `R`-algebra `A`. -/
scoped instance (priority := 90) instDerivationLieRing :
    LieRing (Derivation R A⸨X⸩ A⸨X⸩) where
  toAddCommGroup := inferInstance
  add_lie δ₁ δ₂ δ₃ := by
    ext f
    simp only [derivation_commutator_apply, add_apply, map_add, HahnSeries.coeff_sub,
      HahnSeries.coeff_add]
    ring
  lie_add δ₁ δ₂ δ₃ := by
    ext f
    simp only [derivation_commutator_apply, add_apply, map_add, HahnSeries.coeff_sub,
      HahnSeries.coeff_add]
    ring
  lie_self δ := by
    ext f
    simp
  leibniz_lie δ₁ δ₂ δ₃ := by
    ext f
    simp only [derivation_commutator_apply, add_apply, map_sub, HahnSeries.coeff_sub,
      HahnSeries.coeff_add]
    ring

/-- Laurent derivations `Derivation R A⸨X⸩ A⸨X⸩` form an `R`-Lie algebra, retaining the
coefficientwise scalar action on derivations. -/
scoped instance (priority := 90) instDerivationLieAlgebra :
    LieAlgebra R (Derivation R A⸨X⸩ A⸨X⸩) where
  toModule := inferInstance
  lie_smul r δ ε := by
    ext f
    simp only [derivation_commutator_apply, _root_.smul_apply, HahnSeries.coeff_sub,
      HahnSeries.coeff_smul]
    have h : (r • ε f : A⸨X⸩) = algebraMap R A⸨X⸩ r * ε f :=
      (TauCeti.laurentSeries_algebraMap_mul_eq_smul r (ε f)).symm
    rw [h, ← Algebra.smul_def, δ.map_smul, HahnSeries.coeff_smul, smul_sub]

end LaurentSeriesLie

section Semiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The coefficientwise `R`-derivation on formal Laurent series `A⸨X⸩` induced by an
`R`-derivation `D` on `A`, compatible with the `R`-algebra structure inherited from `A⟦X⟧`. -/
@[expose] def coeffDerivation (D : Derivation R A A) : Derivation R A⸨X⸩ A⸨X⸩ where
  toFun f := f.map D
  map_add' f g := by
    ext n
    simp
  map_smul' r f := by
    rw [RingHom.id_apply, Algebra.smul_def, TauCeti.laurentSeries_algebraMap_mul_eq_smul]
    ext n
    simp
  map_one_eq_zero' := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn]
  leibniz' f g := by
    simpa [smul_eq_mul] using HahnSeries.map_derivation_leibniz D f g

/-- Unfolding characterization of `LaurentSeries.coeffDerivation` via `HahnSeries.map`. -/
theorem coeffDerivation_def (D : Derivation R A A) (f : A⸨X⸩) :
    coeffDerivation D f = f.map D :=
  rfl

/-- Coefficient formula for `LaurentSeries.coeffDerivation`. -/
@[simp, grind =]
theorem coeff_coeffDerivation (D : Derivation R A A) (f : A⸨X⸩) (n : ℤ) :
    (coeffDerivation D f).coeff n = D (f.coeff n) :=
  rfl

/-- `LaurentSeries.coeffDerivation` maps `HahnSeries.single g a` to `HahnSeries.single g (D a)`. -/
@[simp]
theorem coeffDerivation_single (D : Derivation R A A) (g : ℤ) (a : A) :
    coeffDerivation D (HahnSeries.single g a) = HahnSeries.single g (D a) :=
  HahnSeries.coeffDerivation_single D g a

/-- `LaurentSeries.coeffDerivation` maps constant Laurent series `HahnSeries.C a` to
`HahnSeries.C (D a)`. -/
theorem coeffDerivation_C (D : Derivation R A A) (a : A) :
    coeffDerivation D (HahnSeries.C a) = HahnSeries.C (D a) :=
  HahnSeries.coeffDerivation_C D a

/-- `LaurentSeries.coeffDerivation` commutes with the canonical embedding of power series into
Laurent series. -/
@[simp]
theorem coeffDerivation_ofPowerSeries (D : Derivation R A A) (f : A⟦X⟧) :
    coeffDerivation D (HahnSeries.ofPowerSeries ℤ A f) =
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.coeffDerivation D f) := by
  ext n
  rw [coeff_coeffDerivation, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

/-- A formal Laurent series is annihilated by `coeffDerivation D` if and only if `D` annihilates
every coefficient. -/
theorem coeffDerivation_apply_eq_zero_iff (D : Derivation R A A) (f : A⸨X⸩) :
    coeffDerivation D f = 0 ↔ ∀ n, D (f.coeff n) = 0 := by
  simp only [HahnSeries.ext_iff, funext_iff, coeff_coeffDerivation, HahnSeries.coeff_zero]

/-- The coefficientwise derivation on `A⸨X⸩` vanishes identically if and only if `D = 0`. -/
theorem coeffDerivation_eq_zero_iff (D : Derivation R A A) :
    coeffDerivation D = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ Derivation.ext fun a ↦ ?_, fun h ↦ by ext f n; simp [h]⟩
  have h0 := congrArg
    (fun δ : Derivation R A⸨X⸩ A⸨X⸩ ↦ (δ (HahnSeries.single 0 a)).coeff 0) h
  simpa using h0

@[simp]
theorem coeffDerivation_zero :
    coeffDerivation (0 : Derivation R A A) = 0 := by
  ext f n
  simp

@[simp]
theorem coeffDerivation_add (D₁ D₂ : Derivation R A A) :
    coeffDerivation (D₁ + D₂) = coeffDerivation D₁ + coeffDerivation D₂ := by
  ext f n
  simp

@[simp]
theorem coeffDerivation_smul (r : R) (D : Derivation R A A) :
    coeffDerivation (r • D) = r • coeffDerivation D := by
  ext f n
  simp

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

@[simp]
theorem coeffDerivation_neg (D : Derivation R A A) :
    coeffDerivation (-D) = -coeffDerivation D := by
  ext f n
  simp

@[simp]
theorem coeffDerivation_sub (D₁ D₂ : Derivation R A A) :
    coeffDerivation (D₁ - D₂) = coeffDerivation D₁ - coeffDerivation D₂ := by
  ext f n
  simp

/-- The commutator of two coefficientwise Laurent series derivations is the coefficientwise lift of
their commutator. -/
@[simp]
theorem coeffDerivation_commutator (D₁ D₂ : Derivation R A A) :
    ⁅coeffDerivation D₁, coeffDerivation D₂⁆ = coeffDerivation ⁅D₁, D₂⁆ := by
  ext f n
  simp [Derivation.commutator_apply]

/-- The `R`-Lie algebra homomorphism sending an `R`-derivation on `A` to its coefficientwise
derivation on `A⸨X⸩`. -/
@[expose] def coeffDerivationLieHom : Derivation R A A →ₗ⁅R⁆ Derivation R A⸨X⸩ A⸨X⸩ where
  toFun := coeffDerivation
  map_add' D₁ D₂ := coeffDerivation_add D₁ D₂
  map_smul' r D := coeffDerivation_smul r D
  map_lie' {D₁ D₂} := (coeffDerivation_commutator D₁ D₂).symm

@[simp]
theorem coeffDerivationLieHom_apply (D : Derivation R A A) :
    coeffDerivationLieHom D = coeffDerivation D :=
  rfl

end Ring

section Witnesses

/-- Lifting `MvPolynomial.pderiv 0` to `(MvPolynomial ℕ ℚ)⸨X⸩` annihilates `X⁻¹` (i.e.
`HahnSeries.single (-1) 1`). -/
theorem coeffDerivation_pderiv_single_neg_one_one :
    coeffDerivation (R := ℚ) (MvPolynomial.pderiv (0 : ℕ))
      (HahnSeries.single (-1 : ℤ) (1 : MvPolynomial ℕ ℚ)) = 0 := by
  simp

/-- Lifting `MvPolynomial.pderiv 0` to `(MvPolynomial ℕ ℚ)⸨X⸩` maps `X₀ * X⁻¹` to `X⁻¹`. -/
theorem coeffDerivation_pderiv_single_neg_one_X :
    coeffDerivation (R := ℚ) (MvPolynomial.pderiv (0 : ℕ))
      (HahnSeries.single (-1 : ℤ) (MvPolynomial.X 0 : MvPolynomial ℕ ℚ)) =
      HahnSeries.single (-1 : ℤ) 1 := by
  simp

/-- The coefficientwise lift of `MvPolynomial.pderiv 0` to `(MvPolynomial ℕ ℚ)⸨X⸩` is nonzero. -/
theorem coeffDerivation_pderiv_ne_zero :
    coeffDerivation (R := ℚ) (MvPolynomial.pderiv (0 : ℕ)) ≠ 0 := by
  intro h
  have h1 := congrArg
    (fun δ : Derivation ℚ (MvPolynomial ℕ ℚ)⸨X⸩ (MvPolynomial ℕ ℚ)⸨X⸩ ↦
      (δ (HahnSeries.single (-1 : ℤ) (MvPolynomial.X 0))).coeff (-1)) h
  simp at h1

/-- The Lie algebra of `ℚ`-derivations on `(MvPolynomial ℕ ℚ)⸨X⸩` is non-abelian: lifting
`∂/∂X₀` and `X₀ • ∂/∂X₀` produces a nonzero commutator. -/
theorem lie_coeffDerivation_pderiv_ne_zero :
    ⁅coeffDerivation (R := ℚ) (MvPolynomial.pderiv (0 : ℕ)),
      coeffDerivation (R := ℚ)
        ((MvPolynomial.X (0 : ℕ) : MvPolynomial ℕ ℚ) • MvPolynomial.pderiv (0 : ℕ))⁆ ≠ 0 := by
  intro h
  have h1 := congrArg
    (fun δ : Derivation ℚ (MvPolynomial ℕ ℚ)⸨X⸩ (MvPolynomial ℕ ℚ)⸨X⸩ ↦
      (δ (HahnSeries.single (-1 : ℤ) (MvPolynomial.X 0))).coeff (-1)) h
  simp [Derivation.commutator_apply] at h1

end Witnesses

end LaurentSeries

end
