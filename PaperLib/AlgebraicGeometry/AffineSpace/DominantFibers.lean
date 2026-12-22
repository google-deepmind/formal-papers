/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.KrullDimension.Equidimensional
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.MvPolynomial.Dominant
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.Localization.Reduced

/-!
# Total Quotient Decomposition, Morphism Degree, and Dominant Fibers

This module develops the total-quotient-ring decomposition of reduced Noetherian rings,
the degree of componentwise-dominant morphisms from pure-dimensional affine varieties to affine
space, and Heintz's arbitrary-characteristic upper bound on the number of isolated fiber points
of a componentwise-dominant morphism. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.AlgebraicGeometry.AffineSpace.totalQuotientRingEquivPi`: canonical ring isomorphism
  `Localization (nonZeroDivisors A) ≃+* ∀ P : minimalPrimes A, FractionRing (A ⧸ P.1)` for a
  reduced Noetherian ring `A`.
* `PaperLib.AlgebraicGeometry.AffineSpace.totalQuotientAlgEquivPi`: `K`-algebra version of the
  total quotient ring decomposition.
* `PaperLib.AlgebraicGeometry.AffineSpace.IsComponentwiseDominant`: dominance of a morphism on
  every irreducible component.
* `PaperLib.AlgebraicGeometry.AffineSpace.morphismDegree`: degree of a componentwise-dominant
  morphism `φ : MvPolynomial (Fin r) K →ₐ[K] A` from a pure `r`-dimensional reduced affine algebra.
* `PaperLib.AlgebraicGeometry.AffineSpace.finiteDimensional_totalQuotient`,
  `PaperLib.AlgebraicGeometry.AffineSpace.morphismDegree_eq_sum_minimalPrimes`:
  finite-dimensionality of `Localization A⁰` over `K(Y)` and additivity of `morphismDegree` over
  minimal primes.
* `PaperLib.AlgebraicGeometry.AffineSpace.fiberSet`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isolatedFiberPoints`: point fibers and isolated fiber
  points.
* `PaperLib.AlgebraicGeometry.AffineSpace.isolatedFiberPoints_finite`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isolatedFiberPoints_ncard_le_morphismDegree`,
  `PaperLib.AlgebraicGeometry.AffineSpace.fiberSet_ncard_le_morphismDegree`: finiteness of isolated
  fiber points and the arbitrary-characteristic bound `#_isolated φ⁻¹(y) ≤ deg φ`.

## References

* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*,
  Theoret. Comput. Sci. 24(3) (1983), 239--277, doi:10.1016/0304-3975(83)90002-6.
* D. Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics 150, Springer (1995),
  doi:10.1007/978-1-4612-5350-1.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press (1987), doi:10.1017/cbo9781139171762.
-/

public section

open MvPolynomial Ideal
open scoped nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.AffineSpace

/-! ### Section 1: Total Quotient Ring Decomposition for Reduced Noetherian Rings -/

section TotalQuotient

variable {A : Type*} [CommRing A]

/-- In a reduced ring, an element is a nonzerodivisor if and only if it avoids every minimal
prime. -/
theorem mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes [IsReduced A] (a : A) :
    a ∈ A⁰ ↔ ∀ P ∈ minimalPrimes A, a ∉ P := by
  refine ⟨fun ha P hP haP ↦
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) haP ha,
    fun ha ↦ mem_nonZeroDivisors_iff_right.mpr fun b hba ↦ IsReduced.eq_zero b <|
      show b ∈ nilradical A by
        rw [nilradical, ← Ideal.sInf_minimalPrimes]
        exact Ideal.mem_sInf.mpr fun P hP ↦
          (hP.isPrime.mem_or_mem (by rw [hba]; exact P.zero_mem)).resolve_right (ha P hP)⟩

/-- The canonical ring homomorphism from a commutative ring `A` to the product of the
fraction fields of its minimal-prime quotients. -/
noncomputable def toPiFractionRing :
    A →+* ∀ P : minimalPrimes A, FractionRing (A ⧸ P.val) :=
  RingHom.pi fun P ↦
    have : P.val.IsPrime := P.property.isPrime
    (algebraMap (A ⧸ P.val) (FractionRing (A ⧸ P.val))).comp (Ideal.Quotient.mk P.val)

@[simp]
theorem toPiFractionRing_apply (a : A) (P : minimalPrimes A) :
    toPiFractionRing a P =
      algebraMap (A ⧸ P.val) (FractionRing (A ⧸ P.val)) (Ideal.Quotient.mk P.val a) := by
  rw [toPiFractionRing]; rfl

private theorem isUnit_toPiFractionRing_of_mem_nonZeroDivisors [IsReduced A] (s : A⁰) :
    IsUnit (toPiFractionRing s.val) := by
  rw [Pi.isUnit_iff]; intro P
  have : P.val.IsPrime := P.property.isPrime
  have hsP :=
    (mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes s.val).mp s.property P.val P.property
  have hne : Ideal.Quotient.mk P.val s.val ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (A ⧸ P.val) (FractionRing (A ⧸ P.val)))).mpr hne)

/-- The canonical ring homomorphism `Localization A⁰ →+* ∏ P, FractionRing (A ⧸ P)` for a
reduced ring `A`. -/
noncomputable def totalQuotientToPi [IsReduced A] :
    Localization A⁰ →+* ∀ P : minimalPrimes A, FractionRing (A ⧸ P.val) :=
  IsLocalization.lift (M := A⁰) (g := toPiFractionRing)
    isUnit_toPiFractionRing_of_mem_nonZeroDivisors

@[simp]
theorem totalQuotientToPi_algebraMap [IsReduced A] (a : A) (P : minimalPrimes A) :
    totalQuotientToPi (algebraMap A (Localization A⁰) a) P =
      algebraMap (A ⧸ P.val) (FractionRing (A ⧸ P.val)) (Ideal.Quotient.mk P.val a) := by
  rw [totalQuotientToPi, IsLocalization.lift_eq, toPiFractionRing_apply]

private theorem injective_totalQuotientToPi [IsReduced A] :
    Function.Injective (totalQuotientToPi (A := A)) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq A⁰ x
  have ha0 : toPiFractionRing a = 0 := by
    simpa using (IsLocalization.lift_mk'_spec (S := Localization A⁰)
      (hg := isUnit_toPiFractionRing_of_mem_nonZeroDivisors (A := A)) a 0 s).mp
      (RingHom.mem_ker.mp hx)
  have ha : a = 0 := Ideal.injective_pi_quotient_mk_minimalPrimes A <| funext fun P ↦ by
    have : P.val.IsPrime := P.property.isPrime
    have hP := congrFun ha0 P
    rw [toPiFractionRing_apply, Pi.zero_apply] at hP
    exact IsFractionRing.injective (A ⧸ P.val) (FractionRing (A ⧸ P.val)) (by simpa using hP)
  rw [ha, IsLocalization.mk'_zero]

private theorem surjective_totalQuotientToPi [IsNoetherianRing A] [IsReduced A] :
    Function.Surjective (totalQuotientToPi (A := A)) := by
  classical
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have : Fintype (minimalPrimes A) := hfin.fintype
  intro f
  have hexSep : ∀ P : minimalPrimes A,
      ∃ e : A, e ∉ P.val ∧ ∀ Q : minimalPrimes A, Q ≠ P → e ∈ Q.val := fun P ↦ by
    obtain ⟨g, hgP, hg⟩ :=
      Ideal.exists_notMem_forall_le_of_mem_minimalPrimes (⊥ : Ideal A) hfin P.property
    refine ⟨g, hgP, fun Q hQP ↦ by_contra fun hgQ ↦ ?_⟩
    have hPQ : P.val ≤ Q.val := hg Q.val Q.property.isPrime bot_le hgQ
    exact hQP (Subtype.ext (le_antisymm (Q.property.2 ⟨P.property.isPrime, bot_le⟩ hPQ) hPQ))
  choose e heP heQ using hexSep
  have hfrac : ∀ P : minimalPrimes A, ∃ a d : A, d ∉ P.val ∧
      algebraMap (A ⧸ P.val) (FractionRing (A ⧸ P.val)) (Ideal.Quotient.mk P.val d) * f P =
        algebraMap (A ⧸ P.val) (FractionRing (A ⧸ P.val)) (Ideal.Quotient.mk P.val a) := fun P ↦ by
    have : P.val.IsPrime := P.property.isPrime
    obtain ⟨num, den, hden⟩ := IsLocalization.exists_mk'_eq (A ⧸ P.val)⁰ (f P)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective den.val
    exact ⟨a, d, fun hdP ↦ nonZeroDivisors.coe_ne_zero den
      (hd ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hdP), by
      rw [← hden, mul_comm, hd, IsLocalization.mk'_spec]⟩
  choose a d hdP hfd using hfrac
  have hmod : ∀ (u : minimalPrimes A → A) (Q : minimalPrimes A),
      Ideal.Quotient.mk Q.val (∑ P : minimalPrimes A, e P * u P) =
        Ideal.Quotient.mk Q.val (e Q * u Q) := fun u Q ↦ by
    rw [map_sum, Finset.sum_eq_single Q]
    · intro P _ hPQ
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (heQ P Q hPQ.symm), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ Q) h
  let s : A := ∑ P : minimalPrimes A, e P * d P
  let t : A := ∑ P : minimalPrimes A, e P * a P
  have hs_nzd : s ∈ A⁰ := by
    rw [mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes]; intro Q hQ hsQ
    have h0 : Ideal.Quotient.mk Q s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsQ
    rw [hmod d ⟨Q, hQ⟩, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact (hQ.isPrime.mem_or_mem h0).elim (heP ⟨Q, hQ⟩) (hdP ⟨Q, hQ⟩)
  refine ⟨IsLocalization.mk' (Localization A⁰) t ⟨s, hs_nzd⟩, ?_⟩
  rw [totalQuotientToPi, IsLocalization.lift_mk'_spec]; funext Q
  have : Q.val.IsPrime := Q.property.isPrime
  simp only [Pi.mul_apply, toPiFractionRing_apply, s, t, hmod d Q, hmod a Q, map_mul]
  rw [mul_assoc, hfd Q]

/-- **Total Quotient Ring Decomposition (CRT)**: For a reduced Noetherian ring `A`, its total
quotient ring `Localization A⁰` is canonically ring-isomorphic to the finite product of the
fraction fields of its minimal-prime quotients. -/
noncomputable def totalQuotientRingEquivPi [IsNoetherianRing A] [IsReduced A] :
    Localization A⁰ ≃+* ∀ P : minimalPrimes A, FractionRing (A ⧸ P.val) :=
  RingEquiv.ofBijective totalQuotientToPi
    ⟨injective_totalQuotientToPi, surjective_totalQuotientToPi⟩

@[simp]
theorem totalQuotientRingEquivPi_algebraMap [IsNoetherianRing A] [IsReduced A]
    (a : A) (P : minimalPrimes A) :
    totalQuotientRingEquivPi (algebraMap A (Localization A⁰) a) P =
      algebraMap (A ⧸ P.val) (FractionRing (A ⧸ P.val)) (Ideal.Quotient.mk P.val a) :=
  totalQuotientToPi_algebraMap a P

/-- `K`-algebra isomorphism version of `totalQuotientRingEquivPi` when `A` is a `K`-algebra. -/
noncomputable def totalQuotientAlgEquivPi (K : Type*) [CommRing K] [Algebra K A]
    [IsNoetherianRing A] [IsReduced A] :
    Localization A⁰ ≃ₐ[K] ∀ P : minimalPrimes A, FractionRing (A ⧸ P.val) :=
  AlgEquiv.ofCommutes totalQuotientRingEquivPi fun c ↦ funext fun P ↦ by
    have : P.val.IsPrime := P.property.isPrime
    change totalQuotientRingEquivPi (algebraMap A (Localization A⁰) (algebraMap K A c)) P =
      algebraMap K (FractionRing (A ⧸ P.val)) c
    rw [totalQuotientRingEquivPi_algebraMap]; rfl

@[simp]
theorem totalQuotientAlgEquivPi_algebraMap (K : Type*) [CommRing K] [Algebra K A]
    [IsNoetherianRing A] [IsReduced A] (a : A) (P : minimalPrimes A) :
    totalQuotientAlgEquivPi K (algebraMap A (Localization A⁰) a) P =
      algebraMap (A ⧸ P.val) (FractionRing (A ⧸ P.val)) (Ideal.Quotient.mk P.val a) :=
  totalQuotientRingEquivPi_algebraMap a P

end TotalQuotient

/-! ### Section 2: Componentwise-Dominant Morphisms and Morphism Degree -/

section MorphismDegree

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]

/-- A `K`-algebra homomorphism `φ : MvPolynomial (Fin r) K →ₐ[K] A` is *componentwise dominant*
if its composition with the quotient map `A → A ⧸ P` is injective for every minimal prime `P` of
`A`. Geometrically, `Spec A → 𝔸^r` maps every irreducible component dominantly onto `𝔸^r`. -/
def IsComponentwiseDominant {r : ℕ} (φ : MvPolynomial (Fin r) K →ₐ[K] A) : Prop :=
  ∀ P ∈ minimalPrimes A, RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥

theorem isComponentwiseDominant_iff {r : ℕ} (φ : MvPolynomial (Fin r) K →ₐ[K] A) :
    IsComponentwiseDominant φ ↔
      ∀ P ∈ minimalPrimes A, Function.Injective ((Ideal.Quotient.mk P).comp φ.toRingHom) := by
  simp only [IsComponentwiseDominant, RingHom.injective_iff_ker_eq_bot]

/-- Componentwise dominance gives trivial kernel modulo every minimal prime. -/
theorem IsComponentwiseDominant.ker_eq_bot {r : ℕ} {φ : MvPolynomial (Fin r) K →ₐ[K] A}
    (hφ : IsComponentwiseDominant φ) {P : Ideal A} (hP : P ∈ minimalPrimes A) :
    RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥ :=
  hφ P hP

/-- A componentwise-dominant morphism sends every nonzero polynomial in `K[Y₁, ..., Y_r]` to a
nonzerodivisor in any reduced ring `A`. -/
theorem map_mem_nonZeroDivisors_of_isComponentwiseDominant [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ)
    {p : MvPolynomial (Fin r) K} (hp : p ≠ 0) :
    φ p ∈ A⁰ := by
  rw [mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes]
  intro P hP hpP
  exact hp ((isComponentwiseDominant_iff φ).mp hφ P hP
    (by simpa [Ideal.Quotient.eq_zero_iff_mem] using hpP))

/-- Under `IsComponentwiseDominant φ` on a reduced ring `A`, `φ` induces a canonical `K`-algebra
homomorphism `K(Y) →ₐ[K] Localization A⁰` into the total quotient ring of `A`. -/
noncomputable def fractionRingToTotalQuotient [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ) :
    FractionRing (MvPolynomial (Fin r) K) →ₐ[K] Localization A⁰ :=
  IsLocalization.liftAlgHom (M := (MvPolynomial (Fin r) K)⁰)
    (f := (IsScalarTower.toAlgHom K A (Localization A⁰)).comp φ)
    fun s ↦ IsLocalization.map_units (Localization A⁰)
      ⟨φ s.val,
        map_mem_nonZeroDivisors_of_isComponentwiseDominant hφ (nonZeroDivisors.coe_ne_zero s)⟩

@[simp]
theorem fractionRingToTotalQuotient_algebraMap [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ)
    (p : MvPolynomial (Fin r) K) :
    fractionRingToTotalQuotient hφ
        (algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K)) p) =
      algebraMap A (Localization A⁰) (φ p) :=
  IsLocalization.lift_eq _ p

private theorem fractionRingToTotalQuotient_mk'_mul [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ)
    (p : MvPolynomial (Fin r) K) (s : (MvPolynomial (Fin r) K)⁰) :
    fractionRingToTotalQuotient hφ
        (IsLocalization.mk' (FractionRing (MvPolynomial (Fin r) K)) p s) *
      algebraMap A (Localization A⁰) (φ s.val) =
    algebraMap A (Localization A⁰) (φ p) := by
  simpa [map_mul, mul_comm] using
    congrArg (fractionRingToTotalQuotient hφ)
      (IsLocalization.mk'_spec' (FractionRing (MvPolynomial (Fin r) K)) p s)

/-- For a prime `P` of `A` with `ker ((mk P) ∘ φ) = ⊥`, `φ` induces a canonical `K`-algebra
embedding `K(Y) →ₐ[K] FractionRing (A ⧸ P)`. -/
noncomputable def fractionRingToComponent {r : ℕ}
    (φ : MvPolynomial (Fin r) K →ₐ[K] A) (P : Ideal A) [P.IsPrime]
    (hP : RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥) :
    FractionRing (MvPolynomial (Fin r) K) →ₐ[K] FractionRing (A ⧸ P) :=
  IsLocalization.liftAlgHom (M := (MvPolynomial (Fin r) K)⁰)
    (f := (IsScalarTower.toAlgHom K (A ⧸ P) (FractionRing (A ⧸ P))).comp
      ((Ideal.Quotient.mkₐ K P).comp φ))
    fun s ↦ by
      have hinj := (RingHom.injective_iff_ker_eq_bot _).mpr hP
      have hne : Ideal.Quotient.mk P (φ s.val) ≠ 0 := fun h0 ↦
        nonZeroDivisors.coe_ne_zero s (hinj (by simpa using h0))
      exact isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P)))).mpr hne)

@[simp]
theorem fractionRingToComponent_algebraMap {r : ℕ}
    (φ : MvPolynomial (Fin r) K →ₐ[K] A) (P : Ideal A) [P.IsPrime]
    (hP : RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥)
    (p : MvPolynomial (Fin r) K) :
    fractionRingToComponent φ P hP
        (algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K)) p) =
      algebraMap (A ⧸ P) (FractionRing (A ⧸ P)) (Ideal.Quotient.mk P (φ p)) := by
  simp [fractionRingToComponent]

/-- If `A` is finitely generated over `K`, `P` is a prime of `A` with `dim (A ⧸ P) = r`, and
`φ : K[Y₁, ..., Y_r] → A ⧸ P` is injective, then `FractionRing (A ⧸ P)` is a finite field
extension of `FractionRing (MvPolynomial (Fin r) K)`. -/
theorem finiteDimensional_fractionRing_component [Algebra.FiniteType K A] {r : ℕ}
    (φ : MvPolynomial (Fin r) K →ₐ[K] A) (P : Ideal A) [P.IsPrime]
    (hP : RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥)
    (hdim : ringKrullDim (A ⧸ P) = r) :
    let : Algebra (FractionRing (MvPolynomial (Fin r) K)) (FractionRing (A ⧸ P)) :=
      (fractionRingToComponent φ P hP).toRingHom.toAlgebra
    Module.Finite (FractionRing (MvPolynomial (Fin r) K)) (FractionRing (A ⧸ P)) := by
  classical
  let F := FractionRing (MvPolynomial (Fin r) K)
  let L := FractionRing (A ⧸ P)
  let : Algebra F L := (fractionRingToComponent φ P hP).toRingHom.toAlgebra
  have hst : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K L c = (fractionRingToComponent φ P hP) (algebraMap K F c)
    rw [AlgHom.commutes]
  have htrdegF : Algebra.trdeg K F = (r : Cardinal) := by
    have h := lift_trdeg_add_eq K (MvPolynomial (Fin r) K) F
    have : Algebra.IsAlgebraic (MvPolynomial (Fin r) K) F :=
      IsLocalization.isAlgebraic F (MvPolynomial (Fin r) K)⁰
    rw [trdeg_eq_zero (R := MvPolynomial (Fin r) K) (A := F), Cardinal.lift_zero, add_zero,
      MvPolynomial.trdeg_of_isDomain] at h
    simpa [Cardinal.mk_fin] using h.symm
  have htrdegL_lt : Algebra.trdeg K L < Cardinal.aleph0 := by
    have h := lift_trdeg_add_eq K (A ⧸ P) L
    have : Algebra.IsAlgebraic (A ⧸ P) L := IsLocalization.isAlgebraic L (A ⧸ P)⁰
    rw [trdeg_eq_zero (R := A ⧸ P) (A := L), Cardinal.lift_zero, add_zero] at h
    exact (Cardinal.lift_inj.mp h.symm) ▸ trdeg_lt_aleph0_of_finiteType (R := K) (S := A ⧸ P)
  have htrdegL : Algebra.trdeg K L = (r : Cardinal) := by
    have hkrull := TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K (A ⧸ P) L
    rw [hdim] at hkrull
    have hnat : (Algebra.trdeg K L).toNat = r := by exact_mod_cast hkrull.symm
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp htrdegL_lt
    rw [hm, Cardinal.toNat_natCast] at hnat; rw [hm, hnat]
  have halg : Algebra.IsAlgebraic F L := by
    rw [← trdeg_eq_zero_iff]
    have hadd := lift_trdeg_add_eq K F L
    rw [htrdegF, htrdegL] at hadd; simp only [Cardinal.lift_natCast] at hadd
    have hlt : Algebra.trdeg F L < Cardinal.aleph0 := by_contra fun hge ↦
      (Cardinal.natCast_lt_aleph0 (n := r)).not_ge
        (hadd ▸ le_trans (Cardinal.aleph0_le_lift.mpr (not_lt.mp hge)) le_add_self)
    obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp hlt
    rw [hd] at hadd ⊢; simp only [Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_inj] at hadd
    have hd0 : d = 0 := by omega
    simp [hd0]
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := A ⧸ P)
  let t : Finset L := s.image (algebraMap (A ⧸ P) L)
  have htop : IntermediateField.adjoin F (t : Set L) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ P) x
    have hmem : ∀ u : A ⧸ P, algebraMap (A ⧸ P) L u ∈ IntermediateField.adjoin F (t : Set L) :=
      fun u ↦ Algebra.adjoin_induction
        (fun y hy ↦ IntermediateField.subset_adjoin F (t : Set L)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
        (fun c ↦ by
          rw [← IsScalarTower.algebraMap_apply K (A ⧸ P) L, IsScalarTower.algebraMap_apply K F L]
          exact IntermediateField.algebraMap_mem _ _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_mul]; exact mul_mem h₁ h₂)
        (hs.symm ▸ trivial : u ∈ Algebra.adjoin K (s : Set (A ⧸ P)))
    exact div_mem (hmem a) (hmem b)
  have : Module.Finite F (⊤ : IntermediateField F L) :=
    htop ▸ IntermediateField.finiteDimensional_adjoin fun x _ ↦ (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := F) (E := L)).toLinearEquiv

/-- The `FractionRing (MvPolynomial (Fin r) K)`-algebra structure on `Localization A⁰` induced
by a componentwise-dominant morphism `φ`. -/
@[instance_reducible]
noncomputable def totalQuotientAlgebraOfDominant [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ) :
    Algebra (FractionRing (MvPolynomial (Fin r) K)) (Localization A⁰) :=
  (fractionRingToTotalQuotient hφ).toRingHom.toAlgebra

/-- The degree of a componentwise-dominant morphism `φ : MvPolynomial (Fin r) K →ₐ[K] A`
from a reduced algebra `A`: the `K(Y)`-vector-space dimension of the total quotient ring
`Localization A⁰` via `fractionRingToTotalQuotient hφ`. -/
noncomputable def morphismDegree [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ) : ℕ :=
  @Module.finrank (FractionRing (MvPolynomial (Fin r) K)) (Localization A⁰) _ _
    (totalQuotientAlgebraOfDominant hφ).toModule

/-- Definitional unfolding of `morphismDegree`. -/
theorem morphismDegree_def [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ) :
    morphismDegree hφ =
      @Module.finrank (FractionRing (MvPolynomial (Fin r) K)) (Localization A⁰) _ _
        (totalQuotientAlgebraOfDominant hφ).toModule := by
  rw [morphismDegree]

/-- The degree of a morphism `φ : MvPolynomial (Fin r) K →ₐ[K] A` restricted to a dominant
prime component `P` of `A`: the field extension degree `[FractionRing (A ⧸ P) : K(Y)]`. -/
noncomputable def componentDegree {r : ℕ} (φ : MvPolynomial (Fin r) K →ₐ[K] A)
    (P : Ideal A) [P.IsPrime]
    (hP : RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥) : ℕ :=
  @Module.finrank (FractionRing (MvPolynomial (Fin r) K)) (FractionRing (A ⧸ P)) _ _
    ((fractionRingToComponent φ P hP).toRingHom.toAlgebra).toModule

/-- Definitional unfolding of `componentDegree`. -/
theorem componentDegree_def {r : ℕ} (φ : MvPolynomial (Fin r) K →ₐ[K] A)
    (P : Ideal A) [P.IsPrime]
    (hP : RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥) :
    componentDegree φ P hP =
      @Module.finrank (FractionRing (MvPolynomial (Fin r) K)) (FractionRing (A ⧸ P)) _ _
        ((fractionRingToComponent φ P hP).toRingHom.toAlgebra).toModule := by
  rw [componentDegree]

/-- Under `IsComponentwiseDominant φ` on a reduced Noetherian `K`-algebra `A`, the total quotient
ring decomposition `totalQuotientRingEquivPi` is an isomorphism of
`FractionRing (MvPolynomial (Fin r) K)`-algebras. -/
private noncomputable def totalQuotientAlgEquivPiOfDominant
    [IsNoetherianRing A] [IsReduced A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ) :
    let : Algebra (FractionRing (MvPolynomial (Fin r) K)) (Localization A⁰) :=
      totalQuotientAlgebraOfDominant hφ
    let : ∀ P : minimalPrimes A,
        Algebra (FractionRing (MvPolynomial (Fin r) K)) (FractionRing (A ⧸ P.val)) := fun P ↦
      have : P.val.IsPrime := P.property.isPrime
      (fractionRingToComponent φ P.val (hφ.ker_eq_bot P.property)).toRingHom.toAlgebra
    Localization A⁰ ≃ₐ[FractionRing (MvPolynomial (Fin r) K)]
      ∀ P : minimalPrimes A, FractionRing (A ⧸ P.val) :=
  let : Algebra (FractionRing (MvPolynomial (Fin r) K)) (Localization A⁰) :=
    totalQuotientAlgebraOfDominant hφ
  let : ∀ P : minimalPrimes A,
      Algebra (FractionRing (MvPolynomial (Fin r) K)) (FractionRing (A ⧸ P.val)) := fun P ↦
    have : P.val.IsPrime := P.property.isPrime
    (fractionRingToComponent φ P.val (hφ.ker_eq_bot P.property)).toRingHom.toAlgebra
  AlgEquiv.ofCommutes totalQuotientRingEquivPi fun x ↦ by
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (MvPolynomial (Fin r) K)⁰ x
    funext P
    have : P.val.IsPrime := P.property.isPrime
    have hspec2 := congrArg (fractionRingToComponent φ P.val (hφ.ker_eq_bot P.property))
      (IsLocalization.mk'_spec' (FractionRing (MvPolynomial (Fin r) K)) p s)
    rw [map_mul, fractionRingToComponent_algebraMap,
      fractionRingToComponent_algebraMap] at hspec2
    have hmap := congrFun
      (congrArg totalQuotientRingEquivPi (fractionRingToTotalQuotient_mk'_mul hφ p s)) P
    simp only [map_mul, Pi.mul_apply, totalQuotientRingEquivPi_algebraMap] at hmap
    have hne : Ideal.Quotient.mk P.val (φ s.val) ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero s
      ((isComponentwiseDominant_iff φ).mp hφ P.val P.property (by simpa using h0))
    exact mul_right_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hne)
      (hmap.trans (by rw [mul_comm]; exact hspec2.symm))

/-- Under `IsComponentwiseDominant φ` on a reduced finitely generated pure `r`-dimensional
`K`-algebra `A`, the total quotient ring `Localization A⁰` is finite-dimensional over `K(Y)`. -/
theorem finiteDimensional_totalQuotient
    [Algebra.FiniteType K A] [IsReduced A] {r : ℕ}
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum A))
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ) :
    let : Algebra (FractionRing (MvPolynomial (Fin r) K)) (Localization A⁰) :=
      totalQuotientAlgebraOfDominant hφ
    Module.Finite (FractionRing (MvPolynomial (Fin r) K)) (Localization A⁰) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  let F := FractionRing (MvPolynomial (Fin r) K)
  let : Algebra F (Localization A⁰) := totalQuotientAlgebraOfDominant hφ
  let : ∀ P : minimalPrimes A, Algebra F (FractionRing (A ⧸ P.val)) := fun P ↦
    have : P.val.IsPrime := P.property.isPrime
    (fractionRingToComponent φ P.val (hφ.ker_eq_bot P.property)).toRingHom.toAlgebra
  have hfinP : ∀ P : minimalPrimes A, Module.Finite F (FractionRing (A ⧸ P.val)) := fun P ↦ by
    have : P.val.IsPrime := P.property.isPrime
    exact finiteDimensional_fractionRing_component φ P.val (hφ.ker_eq_bot P.property)
      ((TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure) P.val P.property)
  have : Module.Finite F (∀ P : minimalPrimes A, FractionRing (A ⧸ P.val)) := Module.Finite.pi
  exact Module.Finite.equiv (totalQuotientAlgEquivPiOfDominant hφ).symm.toLinearEquiv

/-- Additivity of `morphismDegree` over minimal primes: under `IsComponentwiseDominant φ` on a
reduced finitely generated pure `r`-dimensional `K`-algebra `A`, `morphismDegree hφ` equals the sum
of the component extension degrees over all minimal primes of `A`. -/
theorem morphismDegree_eq_sum_minimalPrimes [Algebra.FiniteType K A] [IsReduced A] {r : ℕ}
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum A))
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ) :
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
    morphismDegree hφ =
      ∑ P : (minimalPrimes.finite_of_isNoetherianRing A).toFinset,
        have hP : P.val ∈ minimalPrimes A :=
          (minimalPrimes.finite_of_isNoetherianRing A).mem_toFinset.mp P.property
        have : P.val.IsPrime := hP.isPrime
        componentDegree φ P.val (hφ.ker_eq_bot hP) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have : Fintype (minimalPrimes A) := hfin.fintype
  let F := FractionRing (MvPolynomial (Fin r) K)
  let : Algebra F (Localization A⁰) := totalQuotientAlgebraOfDominant hφ
  let : ∀ P : minimalPrimes A, Algebra F (FractionRing (A ⧸ P.val)) := fun P ↦
    have : P.val.IsPrime := P.property.isPrime
    (fractionRingToComponent φ P.val (hφ.ker_eq_bot P.property)).toRingHom.toAlgebra
  have hfinP : ∀ P : minimalPrimes A, Module.Finite F (FractionRing (A ⧸ P.val)) := fun P ↦ by
    have : P.val.IsPrime := P.property.isPrime
    exact finiteDimensional_fractionRing_component φ P.val (hφ.ker_eq_bot P.property)
      ((TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure) P.val P.property)
  rw [morphismDegree_def,
    LinearEquiv.finrank_eq (totalQuotientAlgEquivPiOfDominant hφ).toLinearEquiv,
    Module.finrank_pi_fintype]
  refine Finset.sum_bij (fun (P : minimalPrimes A) _ ↦ (⟨P.val, hfin.mem_toFinset.mpr P.property⟩ :
      ↥hfin.toFinset)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun Q _ ↦ ⟨⟨Q.val, hfin.mem_toFinset.mp Q.property⟩, Finset.mem_univ _,
      Subtype.ext rfl⟩) fun P _ ↦ by
    have : P.val.IsPrime := P.property.isPrime; rw [componentDegree_def]

end MorphismDegree

/-- The identity morphism on `MvPolynomial (Fin r) K` is componentwise dominant. -/
theorem isComponentwiseDominant_id (K : Type*) [Field K] (r : ℕ) :
    IsComponentwiseDominant (AlgHom.id K (MvPolynomial (Fin r) K)) := fun P hP ↦ by
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hP
  subst hP; ext p; simp

/-- The identity morphism on `MvPolynomial (Fin r) K` has `morphismDegree = 1`. -/
theorem morphismDegree_id (K : Type*) [Field K] (r : ℕ) :
    morphismDegree (isComponentwiseDominant_id K r) = 1 := by
  let R := MvPolynomial (Fin r) K
  let F := FractionRing R
  let hφ := isComponentwiseDominant_id K r
  have hid : ∀ x : F, fractionRingToTotalQuotient hφ x = x := fun x ↦ by
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
    apply (IsLocalization.map_units (Localization R⁰) s).mul_right_cancel
    exact (fractionRingToTotalQuotient_mk'_mul hφ p s).trans
      (by simpa [mul_comm] using (IsLocalization.mk'_spec' F p s).symm)
  have hmod : (totalQuotientAlgebraOfDominant hφ).toModule =
      (inferInstance : Module F (Localization R⁰)) := by
    ext x y; change fractionRingToTotalQuotient hφ x * y = x * y; rw [hid x]
  rw [morphismDegree_def, hmod]
  exact Module.finrank_self F

/-- A constant morphism `K[X_0] →ₐ[K] K[X_0]` sending `X_0 ↦ 0` is not componentwise dominant. -/
theorem not_isComponentwiseDominant_const (K : Type*) [Field K] :
    ¬ IsComponentwiseDominant
        (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) K))) := by
  intro h
  have hbot : (⊥ : Ideal (MvPolynomial (Fin 1) K)) ∈ minimalPrimes (MvPolynomial (Fin 1) K) := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff]
  exact MvPolynomial.X_ne_zero (0 : Fin 1) ((isComponentwiseDominant_iff _).mp h ⊥ hbot (by simp))

/-! ### Section 3: Fibers, Isolated Fiber Points, and Cardinality Bounds -/

section Fibers

variable {K : Type*} [Field K]

/-- The vanishing ideal `𝔪_x = ker (aeval x)` of a point `x : σ → K` in `MvPolynomial σ K`. -/
noncomputable def pointVanishingIdeal {σ : Type*} (x : σ → K) : Ideal (MvPolynomial σ K) :=
  MvPolynomial.vanishingIdeal K {x}

@[simp]
theorem mem_pointVanishingIdeal_iff {σ : Type*} (x : σ → K) (p : MvPolynomial σ K) :
    p ∈ pointVanishingIdeal x ↔ eval x p = 0 := by
  simp [pointVanishingIdeal, MvPolynomial.aeval_eq_eval]

instance pointVanishingIdeal_isMaximal {σ : Type*} (x : σ → K) :
    (pointVanishingIdeal x).IsMaximal := by
  change (MvPolynomial.vanishingIdeal K {x}).IsMaximal; infer_instance

/-- The fiber of `φ : K[Y₁, ..., Y_r] →ₐ[K] K[X₁, ..., X_n] ⧸ I` over `y : Fin r → K`: points
`x ∈ V(I)` whose image under `Spec φ` is `y`, i.e., `eval x` factors through `I` and sends
`φ(Y_i)` to `y i` (equivalently, `𝔪_y` maps into `𝔪_x / I`). -/
def fiberSet {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I) (y : Fin r → K) :
    Set (Fin n → K) :=
  {x : Fin n → K | x ∈ MvPolynomial.zeroLocus K I ∧
    (pointVanishingIdeal y).map φ.toRingHom ≤
      (pointVanishingIdeal x).map (Ideal.Quotient.mk I)}

/-- Definitional unfolding of `fiberSet`. -/
theorem fiberSet_def {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I) (y : Fin r → K) :
    fiberSet I φ y = {x : Fin n → K | x ∈ MvPolynomial.zeroLocus K I ∧
      (pointVanishingIdeal y).map φ.toRingHom ≤
        (pointVanishingIdeal x).map (Ideal.Quotient.mk I)} := by
  rw [fiberSet]

theorem mem_fiberSet_iff {n r : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    {φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I} {y : Fin r → K}
    {x : Fin n → K} :
    x ∈ fiberSet I φ y ↔ x ∈ MvPolynomial.zeroLocus K I ∧
      (pointVanishingIdeal y).map φ.toRingHom ≤
        (pointVanishingIdeal x).map (Ideal.Quotient.mk I) :=
  Iff.rfl

/-- Evaluation at a point `x ∈ V(I)` induces a `K`-algebra homomorphism `K[X] ⧸ I →ₐ[K] K`. -/
noncomputable def evalQuot {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)} {x : Fin n → K}
    (hx : x ∈ MvPolynomial.zeroLocus K I) :
    (MvPolynomial (Fin n) K ⧸ I) →ₐ[K] K :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) fun p hp ↦ hx p hp

@[simp]
theorem evalQuot_mk {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)} {x : Fin n → K}
    (hx : x ∈ MvPolynomial.zeroLocus K I) (p : MvPolynomial (Fin n) K) :
    evalQuot hx (Ideal.Quotient.mk I p) = eval x p := by
  simp [evalQuot]

/-- For `x ∈ V(I)`, the ideal `(pointVanishingIdeal x).map (Ideal.Quotient.mk I)` is the kernel
of `evalQuot hx`. -/
theorem map_pointVanishingIdeal_eq_ker_evalQuot {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    {x : Fin n → K} (hx : x ∈ MvPolynomial.zeroLocus K I) :
    (pointVanishingIdeal x).map (Ideal.Quotient.mk I) =
      RingHom.ker (evalQuot hx).toRingHom := by
  have hIle : I ≤ pointVanishingIdeal x := fun p hp ↦
    (mem_pointVanishingIdeal_iff x p).mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx p hp)
  ext a; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalQuot_mk,
    ← Ideal.mem_comap, Ideal.comap_map_mk hIle, mem_pointVanishingIdeal_iff]

private theorem isMaximal_map_pointVanishingIdeal {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    {x : Fin n → K} (hx : x ∈ MvPolynomial.zeroLocus K I) :
    ((pointVanishingIdeal x).map (Ideal.Quotient.mk I)).IsMaximal := by
  rw [map_pointVanishingIdeal_eq_ker_evalQuot hx]
  exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨Ideal.Quotient.mk I (C c), by simp⟩

/-- A point `x ∈ V(I)` belongs to `fiberSet I φ y` if and only if `evalQuot hx (φ p) = eval y p`
for every polynomial `p : MvPolynomial (Fin r) K`. -/
theorem mem_fiberSet_iff_evalQuot {n r : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    {φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I} {y : Fin r → K}
    {x : Fin n → K} :
    x ∈ fiberSet I φ y ↔
      ∃ hx : x ∈ MvPolynomial.zeroLocus K I,
        ∀ p : MvPolynomial (Fin r) K, evalQuot hx (φ p) = eval y p := by
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, fun p ↦ ?_⟩
    have hmap : φ (p - C (eval y p)) ∈ RingHom.ker (evalQuot hx).toRingHom :=
      (map_pointVanishingIdeal_eq_ker_evalQuot hx) ▸ hle (Ideal.mem_map_of_mem _ (by
        rw [mem_pointVanishingIdeal_iff, map_sub, eval_C, sub_self]))
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub] at hmap
    have hC : evalQuot hx (φ (C (eval y p))) = eval y p := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    exact sub_eq_zero.mp (hC ▸ hmap)
  · rintro ⟨hx, hev⟩
    refine ⟨hx, ?_⟩
    rw [map_pointVanishingIdeal_eq_ker_evalQuot hx, Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hev p]
    exact (mem_pointVanishingIdeal_iff y p).mp hp

/-- The isolated points of the fiber `fiberSet I φ y`: points `x ∈ fiberSet I φ y` whose maximal
ideal `(pointVanishingIdeal x).map (Ideal.Quotient.mk I)` is a minimal prime over the fiber
ideal `(pointVanishingIdeal y).map φ.toRingHom` in `K[X] ⧸ I`. -/
def isolatedFiberPoints {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I) (y : Fin r → K) :
    Set (Fin n → K) :=
  {x : Fin n → K | x ∈ fiberSet I φ y ∧
    (pointVanishingIdeal x).map (Ideal.Quotient.mk I) ∈
      ((pointVanishingIdeal y).map φ.toRingHom).minimalPrimes}

/-- Definitional unfolding of `isolatedFiberPoints`. -/
theorem isolatedFiberPoints_def {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I) (y : Fin r → K) :
    isolatedFiberPoints I φ y = {x : Fin n → K | x ∈ fiberSet I φ y ∧
      (pointVanishingIdeal x).map (Ideal.Quotient.mk I) ∈
        ((pointVanishingIdeal y).map φ.toRingHom).minimalPrimes} := by
  rw [isolatedFiberPoints]

theorem mem_isolatedFiberPoints_iff {n r : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    {φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I} {y : Fin r → K}
    {x : Fin n → K} :
    x ∈ isolatedFiberPoints I φ y ↔ x ∈ fiberSet I φ y ∧
      (pointVanishingIdeal x).map (Ideal.Quotient.mk I) ∈
        ((pointVanishingIdeal y).map φ.toRingHom).minimalPrimes :=
  Iff.rfl

/-- Every isolated fiber point lies in the fiber. -/
theorem isolatedFiberPoints_subset_fiberSet {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I) (y : Fin r → K) :
    isolatedFiberPoints I φ y ⊆ fiberSet I φ y :=
  fun _ hx ↦ hx.1

private theorem injOn_map_pointVanishingIdeal {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    Set.InjOn (fun x : Fin n → K ↦ (pointVanishingIdeal x).map (Ideal.Quotient.mk I))
      (MvPolynomial.zeroLocus K I) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hle₁ : I ≤ pointVanishingIdeal x₁ := fun p hp ↦
    (mem_pointVanishingIdeal_iff x₁ p).mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx₁ p hp)
  have hle₂ : I ≤ pointVanishingIdeal x₂ := fun p hp ↦
    (mem_pointVanishingIdeal_iff x₂ p).mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx₂ p hp)
  have hcomap : pointVanishingIdeal x₁ = pointVanishingIdeal x₂ := by
    dsimp only at heq; rw [← Ideal.comap_map_mk hle₁, ← Ideal.comap_map_mk hle₂, heq]
  funext i
  have hmem : X i - C (x₁ i) ∈ pointVanishingIdeal x₁ := by
    rw [mem_pointVanishingIdeal_iff, map_sub, eval_X, eval_C, sub_self]
  rw [hcomap, mem_pointVanishingIdeal_iff, map_sub, eval_X, eval_C, sub_eq_zero] at hmem
  exact hmem.symm

/-- For every `y : Fin r → K`, the set of isolated fiber points is finite (since it embeds into
the finite set of minimal primes over the fiber ideal in the Noetherian ring `K[X] ⧸ I`). -/
theorem isolatedFiberPoints_finite {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I) (y : Fin r → K) :
    (isolatedFiberPoints I φ y).Finite := by
  have hfin := ((pointVanishingIdeal y).map φ.toRingHom).finite_minimalPrimes_of_isNoetherianRing
  exact Set.Finite.of_finite_image (f := fun x : Fin n → K ↦
      (pointVanishingIdeal x).map (Ideal.Quotient.mk I))
    (hfin.subset fun _ ⟨_, hx, h⟩ ↦ h ▸ hx.2)
    ((injOn_map_pointVanishingIdeal I).mono fun _ hx ↦ hx.1.1)

/-- Over an algebraically closed field, if `fiberSet I φ y` is finite, then every point of
`fiberSet I φ y` is isolated. -/
theorem isolatedFiberPoints_eq_fiberSet_of_finite [IsAlgClosed K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I) (y : Fin r → K)
    (hfin : (fiberSet I φ y).Finite) :
    isolatedFiberPoints I φ y = fiberSet I φ y := by
  refine Set.Subset.antisymm (isolatedFiberPoints_subset_fiberSet I φ y) fun x hx ↦ ⟨hx, ?_⟩
  have hIle : I ≤ pointVanishingIdeal x := fun p hp ↦
    (mem_pointVanishingIdeal_iff x p).mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx.1 p hp)
  refine ⟨⟨(isMaximal_map_pointVanishingIdeal hx.1).isPrime, hx.2⟩, fun Q ⟨hQprime, hJQ⟩ hQM ↦ ?_⟩
  let Q' := Q.comap (Ideal.Quotient.mk I)
  have hQ'prime : Q'.IsPrime := Ideal.comap_isPrime Q (Ideal.Quotient.mk I)
  have hIQ' : I ≤ Q' := fun p hp ↦ by
    change Ideal.Quotient.mk I p ∈ Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact Q.zero_mem
  have hVQ'_fin : (MvPolynomial.zeroLocus K Q').Finite := hfin.subset fun z hz ↦ by
    have hzI : z ∈ MvPolynomial.zeroLocus K I := MvPolynomial.zeroLocus_anti_mono hIQ' hz
    refine ⟨hzI, Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_⟩
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ p)
    have hqQ' : q ∈ Q' := by
      change Ideal.Quotient.mk I q ∈ Q; rw [hq]; exact hJQ (Ideal.mem_map_of_mem _ hp)
    rw [Ideal.mem_comap, map_pointVanishingIdeal_eq_ker_evalQuot hzI, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hq,
      evalQuot_mk]
    simpa [MvPolynomial.aeval_eq_eval] using hz q hqQ'
  have hQ'_le_M' : Q' ≤ pointVanishingIdeal x := fun p hp ↦ by
    have hMmem := hQM hp
    rw [map_pointVanishingIdeal_eq_ker_evalQuot hx.1, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, evalQuot_mk] at hMmem
    exact (mem_pointVanishingIdeal_iff x p).mpr hMmem
  let S : Finset (Fin n → K) := hVQ'_fin.toFinset
  have hQ'_eq : Q' = S.inf fun z ↦ pointVanishingIdeal z := by
    have hns : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K Q') = Q' :=
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q'
    rw [Finset.inf_eq_iInf]; ext p; rw [← hns]
    simp only [S, MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_iInf, Set.Finite.mem_toFinset,
      mem_pointVanishingIdeal_iff, MvPolynomial.aeval_eq_eval]
  obtain ⟨z, _, hzQ'⟩ := hQ'prime.inf_le'.mp (le_of_eq hQ'_eq.symm)
  have hQ'eq : Q' = pointVanishingIdeal x :=
    ((pointVanishingIdeal_isMaximal z).eq_of_le hQ'prime.ne_top hzQ').symm.trans
      ((pointVanishingIdeal_isMaximal z).eq_of_le (pointVanishingIdeal_isMaximal x).ne_top
        (hzQ'.trans hQ'_le_M'))
  intro a ha; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hpM : p ∈ pointVanishingIdeal x := by rw [← Ideal.comap_map_mk hIle]; exact ha
  rw [← hQ'eq] at hpM; exact hpM

/-! #### Shared Hyperplane-Slice Helpers for `MvPolynomial (Fin (r + 1)) K` -/

private noncomputable def evalZero {r : ℕ} (y₀ : K) :
    MvPolynomial (Fin (r + 1)) K →ₐ[K] MvPolynomial (Fin r) K :=
  MvPolynomial.aeval (R := K) (Fin.cases (C y₀) (fun j ↦ X j))

private theorem evalZero_C {r : ℕ} (y₀ a : K) :
    evalZero y₀ (C a : MvPolynomial (Fin (r + 1)) K) = C a := by simp [evalZero]

private theorem evalZero_X_zero {r : ℕ} (y₀ : K) : evalZero y₀ (X (0 : Fin (r + 1))) = C y₀ := by
  simp [evalZero]

private theorem evalZero_X_succ {r : ℕ} (y₀ : K) (j : Fin r) : evalZero y₀ (X j.succ) = X j := by
  simp [evalZero]

private theorem evalZero_rename_succ {r : ℕ} (y₀ : K) (q : MvPolynomial (Fin r) K) :
    evalZero y₀ (MvPolynomial.rename Fin.succ q) = q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.rename_C, evalZero_C]
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X f j hf => rw [map_mul, MvPolynomial.rename_X, map_mul, hf, evalZero_X_succ]

private theorem eval_evalZero {r : ℕ} (y : Fin (r + 1) → K) (p : MvPolynomial (Fin (r + 1)) K) :
    eval (fun j : Fin r ↦ y j.succ) (evalZero (y 0) p) = eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [evalZero_C, eval_C, eval_C]
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X f j hf =>
    cases j using Fin.cases with
    | zero => rw [map_mul, map_mul, eval_mul, hf, evalZero_X_zero, eval_C, eval_X]
    | succ j => rw [map_mul, map_mul, eval_mul, hf, evalZero_X_succ, eval_X, eval_X]

private theorem finSuccEquiv_C {r : ℕ} (a : K) :
    MvPolynomial.finSuccEquiv K r (C a) = Polynomial.C (C a) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl

private theorem finSuccEquiv_eval_eq_evalZero {r : ℕ} (y₀ : K) (p : MvPolynomial (Fin (r + 1)) K) :
    Polynomial.eval (C y₀) (MvPolynomial.finSuccEquiv K r p) = evalZero y₀ p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [finSuccEquiv_C, Polynomial.eval_C, evalZero_C]
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X f j hf =>
    cases j using Fin.cases with
    | zero =>
      rw [map_mul, Polynomial.eval_mul, hf, MvPolynomial.finSuccEquiv_X_zero,
        Polynomial.eval_X, map_mul, evalZero_X_zero]
    | succ j =>
      rw [map_mul, Polynomial.eval_mul, hf, MvPolynomial.finSuccEquiv_X_succ,
        Polynomial.eval_C, map_mul, evalZero_X_succ]

private theorem X_zero_sub_C_dvd_of_evalZero_eq_zero {r : ℕ} (y₀ : K)
    {q : MvPolynomial (Fin (r + 1)) K} (hq : evalZero y₀ q = 0) :
    (X (0 : Fin (r + 1)) - C y₀) ∣ q := by
  let e := MvPolynomial.finSuccEquiv K r
  have hroot : Polynomial.eval (C y₀) (e q) = 0 := by rw [finSuccEquiv_eval_eq_evalZero, hq]
  obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨e.symm w, e.injective ?_⟩
  rw [map_mul, map_sub, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_C,
    AlgEquiv.apply_symm_apply, hw]

private theorem X_zero_sub_C_ne_zero {r : ℕ} (y₀ : K) :
    (X (0 : Fin (r + 1)) - C y₀ : MvPolynomial (Fin (r + 1)) K) ≠ 0 := fun h0 ↦ by
  have := congrArg (MvPolynomial.eval (fun _ : Fin (r + 1) ↦ y₀ + 1)) h0; simp at this

/-- Clear denominators of a finite family in `Localization S⁰` simultaneously. -/
private theorem exists_common_den_localization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalization R⁰ S] {ι : Type*} [Finite ι] (v : ι → S) :
    ∃ (D : R⁰) (u : ι → R), ∀ i, algebraMap R S (u i) = algebraMap R S D.val * v i := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ i : ι, ∃ (c : R) (s : R⁰), algebraMap R S s.val * v i = algebraMap R S c := fun i ↦ by
    obtain ⟨c, s, h⟩ := IsLocalization.exists_mk'_eq R⁰ (v i)
    exact ⟨c, s, by rw [← h, mul_comm, IsLocalization.mk'_spec]⟩
  choose c s hcs using h1
  refine ⟨∏ i : ι, s i, fun i ↦ (∏ j ∈ Finset.univ.erase i, (s j).val) * c i, fun i ↦ ?_⟩
  have hprod : (∏ j : ι, s j : R⁰).val = (∏ j ∈ Finset.univ.erase i, (s j).val) * (s i).val := by
    have hcoe : (∏ j : ι, s j : R⁰).val = ∏ j : ι, (s j).val := by simp
    rw [hcoe, mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ (s j).val) (Finset.mem_univ i)]
  rw [hprod, map_mul, map_mul, mul_assoc, hcs i]

/-- Algebraic key step for Heintz's fiber bound: slicing a componentwise-dominant morphism
`φ : K[Y_0, ..., Y_r] →ₐ[K] A` by `Y_0 - y₀ = 0` cannot increase `morphismDegree`. -/
private theorem morphismDegree_quotient_slice_le {A : Type*} [CommRing A] [Algebra K A]
    [IsReduced A] {r : ℕ}
    (φ : MvPolynomial (Fin (r + 1)) K →ₐ[K] A) (hφ : IsComponentwiseDominant φ)
    (y₀ : K) (J : Ideal A) (hyJ : φ (X 0 - C y₀) ∈ J) [IsReduced (A ⧸ J)]
    (φ' : MvPolynomial (Fin r) K →ₐ[K] A ⧸ J)
    (hφ'comm : ∀ p : MvPolynomial (Fin r) K,
      φ' p = Ideal.Quotient.mk J (φ (MvPolynomial.rename Fin.succ p)))
    (hφ' : IsComponentwiseDominant φ')
    (hfin : @Module.Finite (FractionRing (MvPolynomial (Fin (r + 1)) K)) (Localization A⁰) _ _
      (totalQuotientAlgebraOfDominant hφ).toModule)
    (hfin' : @Module.Finite (FractionRing (MvPolynomial (Fin r) K)) (Localization (A ⧸ J)⁰) _ _
      (totalQuotientAlgebraOfDominant hφ').toModule) :
    morphismDegree hφ' ≤ morphismDegree hφ := by
  classical
  let R := MvPolynomial (Fin (r + 1)) K
  let R' := MvPolynomial (Fin r) K
  let F := FractionRing R
  let F' := FractionRing R'
  let : Algebra F (Localization A⁰) := totalQuotientAlgebraOfDominant hφ
  let : Algebra F' (Localization (A ⧸ J)⁰) := totalQuotientAlgebraOfDominant hφ'
  let d := morphismDegree hφ'
  let b : Module.Basis (Fin d) F' (Localization (A ⧸ J)⁰) :=
    (Module.finBasis F' (Localization (A ⧸ J)⁰)).reindex (finCongr rfl)
  obtain ⟨sProd, t, ht_eq⟩ := exists_common_den_localization (R := A ⧸ J) b
  have hsUnit := IsLocalization.map_units (Localization (A ⧸ J)⁰) sProd
  choose g hg using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (I := J) (t i)
  suffices hli : LinearIndependent F (fun i : Fin d ↦ algebraMap A (Localization A⁰) (g i)) by
    simpa [d, morphismDegree_def] using hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  by_contra hne; push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨D, p, hp_eq⟩ := exists_common_den_localization (R := R) coeff
  have hp_ne : ∃ i : Fin d, p i ≠ 0 := ⟨i₀, fun h0 ↦ hi₀ <|
    (mul_eq_zero.mp (by rw [← hp_eq i₀, h0, map_zero])).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero D))⟩
  have hsumA : ∑ i : Fin d, φ (p i) * g i = 0 := by
    apply IsLocalization.injective (Localization A⁰) (le_refl A⁰)
    rw [map_zero, map_sum]
    have h1 : (∑ i : Fin d, algebraMap A (Localization A⁰) (φ (p i) * g i)) =
        ∑ i : Fin d, algebraMap R F (p i) • algebraMap A (Localization A⁰) (g i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, Algebra.smul_def]
        change _ = fractionRingToTotalQuotient hφ (algebraMap R F (p i)) * _
        rw [fractionRingToTotalQuotient_algebraMap]
    rw [h1]; simp_rw [hp_eq, mul_smul, ← Finset.smul_sum, hsum, smul_zero]
  let L : R := X 0 - C y₀
  let e := MvPolynomial.finSuccEquiv K r
  have heL : e L = Polynomial.X - Polynomial.C (C y₀) := by
    rw [map_sub, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_C]
  have hmk_φ : ∀ q : R, Ideal.Quotient.mk J (φ q) = φ' (evalZero y₀ q) := fun q ↦ by
    obtain ⟨w, hw⟩ := X_zero_sub_C_dvd_of_evalZero_eq_zero y₀
      (q := q - MvPolynomial.rename Fin.succ (evalZero y₀ q))
      (by rw [map_sub, evalZero_rename_succ, sub_self])
    have hmemJ : φ q - φ (MvPolynomial.rename Fin.succ (evalZero y₀ q)) ∈ J := by
      rw [← map_sub, hw, map_mul]; exact J.mul_mem_right _ hyJ
    rw [hφ'comm]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmemJ)
  suffices hcontra : ∀ (N : ℕ) (q : Fin d → R),
      (∃ i : Fin d, q i ≠ 0 ∧ (e (q i)).natDegree ≤ N) →
      (∑ i : Fin d, φ (q i) * g i = 0) → False by
    obtain ⟨i₁, hi₁⟩ := hp_ne; exact hcontra (e (p i₁)).natDegree p ⟨i₁, hi₁, le_rfl⟩ hsumA
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro q ⟨i₁, hqi₁, hdeg⟩ hsumq
    by_cases hev_all : ∀ i : Fin d, evalZero y₀ (q i) = 0
    · choose q' hq' using fun i ↦ X_zero_sub_C_dvd_of_evalZero_eq_zero y₀ (hev_all i)
      have hsumq' : ∑ i : Fin d, φ (q' i) * g i = 0 :=
        (mem_nonZeroDivisors_iff_left.mp
          (map_mem_nonZeroDivisors_of_isComponentwiseDominant hφ (X_zero_sub_C_ne_zero y₀))) _ <|
            by rw [Finset.mul_sum]; convert hsumq using 2 with i; rw [hq' i, map_mul, mul_assoc]
      have hqi₁' : q' i₁ ≠ 0 := fun h0 ↦ hqi₁ (by rw [hq' i₁, h0, mul_zero])
      have hdeg_lt : (e (q' i₁)).natDegree < N := by
        have hmonic : (e L).Monic := heL ▸ Polynomial.monic_X_sub_C _
        have heq_ne : e (q' i₁) ≠ 0 := fun h0 ↦ hqi₁' (e.injective (by simpa using h0))
        have hnat : (e (q i₁)).natDegree = 1 + (e (q' i₁)).natDegree := by
          rw [hq' i₁, map_mul, hmonic.natDegree_mul' heq_ne, heL, Polynomial.natDegree_X_sub_C]
        omega
      exact ih _ hdeg_lt q' ⟨i₁, hqi₁', le_rfl⟩ hsumq'
    · push Not at hev_all; obtain ⟨j₀, hj₀⟩ := hev_all
      have hsumA' : ∑ i : Fin d, φ' (evalZero y₀ (q i)) * t i = 0 := by
        have h0 := congrArg (Ideal.Quotient.mk J) hsumq; rw [map_zero, map_sum] at h0
        convert h0 using 2 with i; rw [map_mul, hmk_φ, hg i]
      have hsumLoc : ∑ i : Fin d, algebraMap R' F' (evalZero y₀ (q i)) • (b i) = 0 :=
        hsUnit.mul_right_eq_zero.mp <| by
          rw [Finset.mul_sum]
          have h2 : (∑ i : Fin d, algebraMap (A ⧸ J) (Localization (A ⧸ J)⁰) sProd.val *
              (algebraMap R' F' (evalZero y₀ (q i)) • b i)) =
              algebraMap (A ⧸ J) (Localization (A ⧸ J)⁰)
                (∑ i : Fin d, φ' (evalZero y₀ (q i)) * t i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.smul_def, mul_left_comm, ← ht_eq i]
            change fractionRingToTotalQuotient hφ' (algebraMap R' F' (evalZero y₀ (q i))) *
                algebraMap (A ⧸ J) (Localization (A ⧸ J)⁰) (t i) = _
            rw [fractionRingToTotalQuotient_algebraMap, ← map_mul]
          rw [h2, hsumA', map_zero]
      exact hj₀ ((map_eq_zero_iff _ (IsFractionRing.injective R' F')).mp
        (Fintype.linearIndependent_iff.mp b.linearIndependent _ hsumLoc j₀))

private theorem morphismDegree_comp_algEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [IsReduced A] [IsReduced B] {r : ℕ}
    (e : A ≃ₐ[K] B) {φA : MvPolynomial (Fin r) K →ₐ[K] A}
    {φB : MvPolynomial (Fin r) K →ₐ[K] B} (hcomm : ∀ p, e (φA p) = φB p)
    (hφA : IsComponentwiseDominant φA) (hφB : IsComponentwiseDominant φB) :
    morphismDegree hφA = morphismDegree hφB := by
  let R := MvPolynomial (Fin r) K
  let F := FractionRing R
  let : Algebra F (Localization A⁰) := totalQuotientAlgebraOfDominant hφA
  let : Algebra F (Localization B⁰) := totalQuotientAlgebraOfDominant hφB
  let eLoc : Localization A⁰ ≃+* Localization B⁰ :=
    IsLocalization.ringEquivOfRingEquiv (M := A⁰) (T := B⁰)
      (Localization A⁰) (Localization B⁰) e.toRingEquiv (by
      ext a
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_right]
      constructor
      · rintro ⟨b, hb, rfl⟩ c hc
        have hc' : e.symm c * b = 0 :=
          e.injective (by rw [map_mul, map_zero, e.apply_symm_apply]; exact hc)
        simpa using congrArg e (hb (e.symm c) hc')
      · intro ha
        refine ⟨e.symm a, fun c hc ↦ e.injective ?_, e.apply_symm_apply a⟩
        rw [map_zero]
        exact ha (e c) (by rw [← e.apply_symm_apply a, ← map_mul, hc, map_zero]))
  let eAlg : Localization A⁰ ≃ₐ[F] Localization B⁰ :=
    AlgEquiv.ofCommutes eLoc fun x ↦ by
      obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ x
      have hsUnit : IsUnit (algebraMap B (Localization B⁰) (φB s.val)) :=
        IsLocalization.map_units _ ⟨φB s.val,
          map_mem_nonZeroDivisors_of_isComponentwiseDominant hφB (nonZeroDivisors.coe_ne_zero s)⟩
      apply hsUnit.mul_right_cancel
      have hmap := congrArg eLoc (fractionRingToTotalQuotient_mk'_mul hφA p s)
      rw [map_mul] at hmap
      have heLoc_alg : ∀ z, eLoc (algebraMap A (Localization A⁰) z) =
          algebraMap B (Localization B⁰) (e z) := fun z ↦ by simp [eLoc]
      rw [heLoc_alg, heLoc_alg, hcomm, hcomm] at hmap
      exact hmap.trans (fractionRingToTotalQuotient_mk'_mul hφB p s).symm
  rw [morphismDegree_def, morphismDegree_def]
  exact LinearEquiv.finrank_eq eAlg.toLinearEquiv

private theorem map_pointVanishingIdeal_le_of_slice {A : Type*} [CommRing A] [Algebra K A]
    {r : ℕ} (φ : MvPolynomial (Fin (r + 1)) K →ₐ[K] A) (y : Fin (r + 1) → K)
    {K₃ : Ideal A} (hL : φ (X 0 - C (y 0)) ∈ K₃)
    (hren : ∀ q ∈ pointVanishingIdeal (fun j : Fin r ↦ y j.succ),
      φ (MvPolynomial.rename Fin.succ q) ∈ K₃) :
    (pointVanishingIdeal y).map φ.toRingHom ≤ K₃ := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  obtain ⟨w, hw⟩ := X_zero_sub_C_dvd_of_evalZero_eq_zero (y 0)
    (q := p - MvPolynomial.rename Fin.succ (evalZero (y 0) p))
    (by rw [map_sub, evalZero_rename_succ, sub_self])
  have hevp : evalZero (y 0) p ∈ pointVanishingIdeal (fun j : Fin r ↦ y j.succ) := by
    rw [mem_pointVanishingIdeal_iff, eval_evalZero]; exact (mem_pointVanishingIdeal_iff y p).mp hp
  have hp_eq :
      φ p = φ (X 0 - C (y 0)) * φ w + φ (MvPolynomial.rename Fin.succ (evalZero (y 0) p)) := by
    conv_lhs => rw [eq_add_of_sub_eq hw]
    simp [map_add, map_mul]
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hp_eq]
  exact K₃.add_mem (K₃.mul_mem_right _ hL) (hren _ hevp)

private theorem ringKrullDim_quotient_eq_of_mem_minimalPrimes_span_nzd
    {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsReduced A] {r : ℕ}
    (hpure : TauCeti.IsPureDimensional (r + 1) (PrimeSpectrum A))
    {f : A} (hf : f ∈ A⁰) {Q : Ideal A} (hQ : Q ∈ (Ideal.span {f}).minimalPrimes) :
    ringKrullDim (A ⧸ Q) = r := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : Q.IsPrime := hQ.1.1
  have hfQ : f ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mp hQ.1.2
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
  have : P.IsPrime := hP.isPrime
  have hdimP : ringKrullDim (A ⧸ P) = (r + 1 : ℕ) :=
    TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P hP
  have hfP : f ∉ P := (mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes f).mp hf P hP
  let Qp : Ideal (A ⧸ P) := Q.map (Ideal.Quotient.mk P)
  have : Qp.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  have hQp_min : Qp ∈ (Ideal.span {Ideal.Quotient.mk P f}).minimalPrimes :=
    ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem Qp).mpr (Ideal.mem_map_of_mem _ hfQ)⟩,
      fun Q₁ ⟨hQ₁p, hQ₁mem⟩ hQ₁le ↦ Ideal.map_le_iff_le_comap.mpr <|
        hQ.2 ⟨Ideal.comap_isPrime Q₁ _, (Ideal.span_singleton_le_iff_mem _).mpr
          ((Ideal.span_singleton_le_iff_mem Q₁).mp hQ₁mem)⟩
          ((Ideal.comap_map_mk hPQ) ▸ Ideal.comap_mono hQ₁le)⟩
  have hht_ge : 1 ≤ Qp.height := Order.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hmin0 : Qp ∈ minimalPrimes (A ⧸ P) := Ideal.height_eq_zero_iff.mp h0
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmin0
    have hmem : Ideal.Quotient.mk P f ∈ Qp := Ideal.mem_map_of_mem _ hfQ
    rw [hmin0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
    exact hfP hmem
  have hdim_form := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Qp
  rw [le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Qp hQp_min) hht_ge,
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ), hdimP] at hdim_form
  have hfin_dim : ringKrullDim (A ⧸ Q) ≠ ⊥ ∧ ringKrullDim (A ⧸ Q) ≠ ⊤ := by
    have : Nontrivial (A ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr (hQ.1.1).ne_top
    exact finiteRingKrullDim_iff_ne_bot_and_top.mp
      (TauCeti.finiteRingKrullDim_of_finiteType K (A ⧸ Q))
  lift ringKrullDim (A ⧸ Q) to ℕ∞ using hfin_dim.1 with d
  lift d to ℕ using by simpa using hfin_dim.2
  norm_cast at hdim_form ⊢; omega

private theorem ker_comp_rename_eq_bot_of_isolated {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin (r + 1)) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I)
    (y : Fin (r + 1) → K) {x : Fin n → K} (hx : x ∈ isolatedFiberPoints I φ y)
    {Q : Ideal (MvPolynomial (Fin n) K ⧸ I)}
    (hQ : Q ∈ (Ideal.span {φ (X 0 - C (y 0))}).minimalPrimes)
    (hdimQ : ringKrullDim ((MvPolynomial (Fin n) K ⧸ I) ⧸ Q) = r)
    (hQx : Q ≤ (pointVanishingIdeal x).map (Ideal.Quotient.mk I)) :
    RingHom.ker ((Ideal.Quotient.mk Q).comp (φ.comp (MvPolynomial.rename Fin.succ)).toRingHom) =
      ⊥ := by
  by_contra hker
  let A := MvPolynomial (Fin n) K ⧸ I
  let R' := MvPolynomial (Fin r) K
  let y' : Fin r → K := fun j ↦ y j.succ
  let ψ : R' →ₐ[K] A := φ.comp (MvPolynomial.rename Fin.succ)
  have : Q.IsPrime := hQ.1.1
  let q : Ideal R' := RingHom.ker ((Ideal.Quotient.mk Q).comp ψ.toRingHom)
  have : q.IsPrime := RingHom.ker_isPrime _
  let B := R' ⧸ q
  let D := A ⧸ Q
  let f : B →ₐ[K] D := Ideal.Quotient.liftₐ q ((Ideal.Quotient.mkₐ K Q).comp ψ) fun _ hp ↦ hp
  let : Algebra B D := f.toRingHom.toAlgebra
  let mD : Ideal D := ((pointVanishingIdeal x).map (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk Q)
  have hmD_max : mD.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient mD).mpr <|
    (DoubleQuot.quotQuotEquivQuotOfLE hQx).toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
        (isMaximal_map_pointVanishingIdeal hx.1.1))
  have : mD.IsPrime := hmD_max.isPrime
  have hq_le_my' : q ≤ pointVanishingIdeal y' := fun p hp ↦ by
    have hψpM : ψ p ∈ (pointVanishingIdeal x).map (Ideal.Quotient.mk I) :=
      hQx (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    rw [map_pointVanishingIdeal_eq_ker_evalQuot hx.1.1, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hψpM
    rw [mem_pointVanishingIdeal_iff]
    exact (MvPolynomial.eval_rename Fin.succ y p).symm.trans
      (((mem_fiberSet_iff_evalQuot.mp hx.1).2 (MvPolynomial.rename Fin.succ p)).symm.trans hψpM)
  let mB : Ideal B := (pointVanishingIdeal y').map (Ideal.Quotient.mk q)
  have hmB_max : mB.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient mB).mpr <|
    (DoubleQuot.quotQuotEquivQuotOfLE hq_le_my').toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (pointVanishingIdeal y')).mp
        inferInstance)
  have : mB.IsPrime := hmB_max.isPrime
  have : mD.LiesOver mB := by
    rw [Ideal.liesOver_iff]
    refine hmB_max.eq_of_le (Ideal.comap_isPrime mD _).ne_top
      (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
    have hp_y : MvPolynomial.rename Fin.succ p ∈ pointVanishingIdeal y := by
      rw [mem_pointVanishingIdeal_iff, MvPolynomial.eval_rename]
      exact (mem_pointVanishingIdeal_iff y' p).mp hp
    exact Ideal.mem_map_of_mem _ (hx.1.2 (Ideal.mem_map_of_mem _ hp_y))
  have hht_ineq := Ideal.height_le_height_add_of_liesOver mB mD
  have hmD_fiber_ht : (mD.map (Ideal.Quotient.mk (mB.map (algebraMap B D)))).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    have hle_m : mB.map (algebraMap B D) ≤ mD :=
      Ideal.map_le_iff_le_comap.mpr (Ideal.over_def mD mB).le
    have : (mD.map (Ideal.Quotient.mk (mB.map (algebraMap B D)))).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hle_m
    refine ⟨⟨inferInstance, bot_le⟩, fun K₁ ⟨hK₁p, _⟩ hK₁le ↦ ?_⟩
    let K₂ : Ideal D := K₁.comap (Ideal.Quotient.mk (mB.map (algebraMap B D)))
    let K₃ : Ideal A := K₂.comap (Ideal.Quotient.mk Q)
    have hK₂p : K₂.IsPrime := Ideal.comap_isPrime K₁ _
    have hK₃le : K₃ ≤ (pointVanishingIdeal x).map (Ideal.Quotient.mk I) := by
      rw [← Ideal.comap_map_mk hQx]; refine Ideal.comap_mono ?_
      change K₂ ≤ mD; rw [← Ideal.comap_map_mk hle_m]; exact Ideal.comap_mono hK₁le
    have hmy_K₃ : (pointVanishingIdeal y).map φ.toRingHom ≤ K₃ :=
      map_pointVanishingIdeal_le_of_slice φ y (by
        change Ideal.Quotient.mk (mB.map (algebraMap B D)) (Ideal.Quotient.mk Q _) ∈ K₁
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem Q).mp hQ.1.2),
          map_zero]; exact K₁.zero_mem) fun p hp ↦ by
        change Ideal.Quotient.mk (mB.map (algebraMap B D)) (Ideal.Quotient.mk Q (ψ p)) ∈ K₁
        have hmem : Ideal.Quotient.mk Q (ψ p) ∈ mB.map (algebraMap B D) :=
          Ideal.mem_map_of_mem (algebraMap B D) (Ideal.mem_map_of_mem _ hp)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]; exact K₁.zero_mem
    have hMx_le_K₃ := hx.2.2 ⟨Ideal.comap_isPrime K₂ _, hmy_K₃⟩ hK₃le
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact hMx_le_K₃ (by
      rw [← Ideal.comap_map_mk hQx]; change Ideal.Quotient.mk Q a ∈ mD
      rw [← Ideal.comap_map_mk hle_m]; exact hz)
  rw [hmD_fiber_ht, add_zero] at hht_ineq
  have hmD_ht : (mD.height : WithBot ℕ∞) = r := by
    rw [TauCeti.height_eq_ringKrullDim_of_isMaximal K mD, hdimQ]
  have hmB_ht : (mB.height : WithBot ℕ∞) = ringKrullDim B :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal K mB
  have hdimB_lt : ringKrullDim B + 1 ≤ ringKrullDim R' := by
    have hbot_lt : (⊥ : Ideal R') < q := bot_lt_iff_ne_bot.mpr hker
    simpa [B, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R')] using
      TauCeti.ringKrullDim_quotient_add_one_le_of_lt hbot_lt
  have hcontr : (r : WithBot ℕ∞) + 1 ≤ r := calc
    (r : WithBot ℕ∞) + 1 ≤ ringKrullDim B + 1 :=
      add_le_add_left (by rw [← hmD_ht, ← hmB_ht]; exact WithBot.coe_le_coe.mpr hht_ineq) 1
    _ ≤ ringKrullDim R' := hdimB_lt
    _ = r := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_cast at hcontr; omega

private theorem comap_mem_minimalPrimes_of_algEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) {Q : Ideal A} (hQ : Q ∈ minimalPrimes A) :
    Q.comap e.symm.toRingHom ∈ minimalPrimes B := by
  have h := Ideal.comap_minimalPrimes_eq_of_surjective (f := e.symm.toRingHom) e.symm.surjective ⊥
  have hbot : (⊥ : Ideal A).comap e.symm.toRingHom = ⊥ :=
    Ideal.comap_bot_of_injective _ e.symm.injective
  rw [hbot] at h
  change _ ∈ (⊥ : Ideal B).minimalPrimes; rw [h]; exact Set.mem_image_of_mem _ hQ

private theorem isPureDimensional_of_algEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (e : A ≃ₐ[K] B)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum B)) :
    TauCeti.IsPureDimensional r (PrimeSpectrum A) :=
  TauCeti.isPureDimensional_primeSpectrum_iff.mpr fun Q hQ ↦ by
    rw [← (TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure) _
      (comap_mem_minimalPrimes_of_algEquiv e hQ)]
    refine ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv Q (Q.comap e.symm.toRingHom) e.toRingEquiv ?_)
    refine le_antisymm (fun b (hb : e.symm b ∈ Q) ↦ ?_)
      (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by simpa [Ideal.mem_comap] using ha)
    rw [← e.apply_symm_apply b]; exact Ideal.mem_map_of_mem (e.toRingEquiv : A →+* B) hb

private theorem isComponentwiseDominant_comp_algEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {r : ℕ} (e : A ≃ₐ[K] B)
    {φ : MvPolynomial (Fin r) K →ₐ[K] B} (hφ : IsComponentwiseDominant φ) :
    IsComponentwiseDominant (e.symm.toAlgHom.comp φ) := fun Q hQ ↦ by
  have hker := hφ _ (comap_mem_minimalPrimes_of_algEquiv e hQ)
  ext p
  simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
  rw [← Ideal.mem_bot, ← hker, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- **Heintz's Fiber Cardinality Upper Bound (arbitrary characteristic and field)**: for a radical
ideal `I` of `K[X₁, ..., X_n]` over a field `K` such that `K[X] ⧸ I` is pure-dimensional of
dimension `r` and `φ : K[Y₁, ..., Y_r] →ₐ[K] K[X] ⧸ I` is componentwise dominant, every fiber
`fiberSet I φ y` has at most `morphismDegree hφ` isolated points. -/
theorem isolatedFiberPoints_ncard_le_morphismDegree {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I)
    (hφ : IsComponentwiseDominant φ) (y : Fin r → K) :
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I) :=
      (Ideal.isRadical_iff_quotient_reduced I).mp hI
    (isolatedFiberPoints I φ y).ncard ≤ morphismDegree hφ := by
  classical
  induction r generalizing I with
  | zero =>
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
    have hfinMin : (minimalPrimes (MvPolynomial (Fin n) K ⧸ I)).Finite :=
      minimalPrimes.finite_of_isNoetherianRing _
    have hsub : (fun x : Fin n → K ↦ (pointVanishingIdeal x).map (Ideal.Quotient.mk I)) ''
        isolatedFiberPoints I φ y ⊆ minimalPrimes (MvPolynomial (Fin n) K ⧸ I) := by
      rintro _ ⟨x, hx, rfl⟩
      have hMmax := isMaximal_map_pointVanishingIdeal hx.1.1
      obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤
        (pointVanishingIdeal x).map (Ideal.Quotient.mk I))
      have : P.IsPrime := hP.isPrime
      have hnot_lt : ¬(P < (pointVanishingIdeal x).map (Ideal.Quotient.mk I)) := fun hlt ↦ by
        have h1 := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
        rw [show ringKrullDim ((MvPolynomial (Fin n) K ⧸ I) ⧸ P) = 0 by
          simpa using TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P hP] at h1
        have : Nontrivial ((MvPolynomial (Fin n) K ⧸ I) ⧸
            (pointVanishingIdeal x).map (Ideal.Quotient.mk I)) :=
          Ideal.Quotient.nontrivial_iff.mpr hMmax.isPrime.ne_top
        exact absurd (le_trans (add_le_add_left ringKrullDim_nonneg_of_nontrivial 1) h1) (by decide)
      simpa [← eq_of_le_of_not_lt hPM hnot_lt] using hP
    dsimp only
    rw [morphismDegree_eq_sum_minimalPrimes hpure hφ]
    have hinjIso : Set.InjOn
        (fun x : Fin n → K ↦ (pointVanishingIdeal x).map (Ideal.Quotient.mk I))
        (isolatedFiberPoints I φ y) := (injOn_map_pointVanishingIdeal I).mono fun _ hx ↦ hx.1.1
    calc (isolatedFiberPoints I φ y).ncard
        ≤ (minimalPrimes (MvPolynomial (Fin n) K ⧸ I)).ncard := by
          rw [← hinjIso.ncard_image]; exact Set.ncard_le_ncard hsub hfinMin
      _ = hfinMin.toFinset.card := Set.ncard_eq_toFinset_card _ hfinMin
      _ = ∑ _P : hfinMin.toFinset, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun P _ ↦ by
        have hP : P.val ∈ minimalPrimes (MvPolynomial (Fin n) K ⧸ I) :=
          hfinMin.mem_toFinset.mp P.property
        have : P.val.IsPrime := hP.isPrime
        rw [componentDegree_def]
        let F := FractionRing (MvPolynomial (Fin 0) K)
        let L := FractionRing ((MvPolynomial (Fin n) K ⧸ I) ⧸ P.val)
        let : Algebra F L :=
          (fractionRingToComponent φ P.val (hφ.ker_eq_bot hP)).toRingHom.toAlgebra
        have : Module.Finite F L := finiteDimensional_fractionRing_component φ P.val
          (hφ.ker_eq_bot hP) (TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P.val hP)
        exact Module.finrank_pos (R := F) (M := L)
  | succ r ih =>
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
    by_cases hempty : isolatedFiberPoints I φ y = ∅
    · simp [hempty]
    let A := MvPolynomial (Fin n) K ⧸ I
    let R' := MvPolynomial (Fin r) K
    let y₀ : K := y 0
    let y' : Fin r → K := fun j ↦ y j.succ
    let L : MvPolynomial (Fin (r + 1)) K := X 0 - C y₀
    have hφL_nzd : φ L ∈ A⁰ :=
      map_mem_nonZeroDivisors_of_isComponentwiseDominant hφ (X_zero_sub_C_ne_zero y₀)
    let S_slice : Ideal A := Ideal.span {φ L}
    have hfinSlice : S_slice.minimalPrimes.Finite :=
      S_slice.finite_minimalPrimes_of_isNoetherianRing
    have hdimSlice : ∀ Q ∈ S_slice.minimalPrimes, ringKrullDim (A ⧸ Q) = r := fun Q hQ ↦
      ringKrullDim_quotient_eq_of_mem_minimalPrimes_span_nzd (K := K) hpure hφL_nzd hQ
    let ψ : R' →ₐ[K] A := φ.comp (MvPolynomial.rename Fin.succ)
    let domPrimes : Finset (Ideal A) :=
      hfinSlice.toFinset.filter fun Q ↦ RingHom.ker ((Ideal.Quotient.mk Q).comp ψ.toRingHom) = ⊥
    let J_A : Ideal A := domPrimes.inf id
    let I' : Ideal (MvPolynomial (Fin n) K) := J_A.comap (Ideal.Quotient.mk I)
    have hII' : I ≤ I' := fun p hp ↦ by
      change Ideal.Quotient.mk I p ∈ J_A
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact J_A.zero_mem
    have hJA_rad : J_A.IsRadical := Ideal.radical_eq_iff.mp <| le_antisymm (fun a ⟨k, hk⟩ ↦ by
      change a ∈ domPrimes.inf id; rw [Finset.inf_eq_iInf]; simp only [Ideal.mem_iInf, id_eq]
      exact fun Q hQ ↦ (hfinSlice.mem_toFinset.mp (Finset.mem_filter.mp hQ).1).1.1.mem_of_pow_mem k
        (Finset.inf_le (f := id) hQ hk)) Ideal.le_radical
    let e_quot : (MvPolynomial (Fin n) K ⧸ I') ≃ₐ[K] (A ⧸ J_A) :=
      (DoubleQuot.quotQuotEquivQuotOfLEₐ K hII').symm.trans
        (Ideal.quotientEquivAlgOfEq K (Ideal.map_comap_of_surjective _
          Ideal.Quotient.mk_surjective J_A))
    have : IsReduced (A ⧸ J_A) := (Ideal.isRadical_iff_quotient_reduced J_A).mp hJA_rad
    have hI'_rad : I'.IsRadical :=
      (Ideal.isRadical_iff_quotient_reduced I').mpr (isReduced_of_injective e_quot e_quot.injective)
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I') :=
      (Ideal.isRadical_iff_quotient_reduced I').mp hI'_rad
    have hS_JA : S_slice ≤ J_A := Finset.le_inf_iff.mpr fun P hP ↦
      (hfinSlice.mem_toFinset.mp (Finset.mem_filter.mp hP).1).1.2
    have hminJA : J_A.minimalPrimes = (domPrimes : Set (Ideal A)) := by
      ext Q
      refine ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
      · obtain ⟨Q₀, hQ₀, hQ₀Q⟩ := hQ.1.1.inf_le'.mp hQ.1.2
        have hQ₀p : Q₀.IsPrime := (hfinSlice.mem_toFinset.mp (Finset.mem_filter.mp hQ₀).1).1.1
        exact (le_antisymm hQ₀Q (hQ.2 ⟨hQ₀p, Finset.inf_le hQ₀⟩ hQ₀Q)) ▸ hQ₀
      · have hQslice := hfinSlice.mem_toFinset.mp (Finset.mem_filter.mp hQ).1
        exact ⟨⟨hQslice.1.1, Finset.inf_le hQ⟩, fun Q₁ ⟨hQ₁p, hJAQ₁⟩ hQ₁Q ↦
          hQslice.2 ⟨hQ₁p, hS_JA.trans hJAQ₁⟩ hQ₁Q⟩
    let φ_A' : R' →ₐ[K] A ⧸ J_A := (Ideal.Quotient.mkₐ K J_A).comp ψ
    let φ' : R' →ₐ[K] MvPolynomial (Fin n) K ⧸ I' := e_quot.symm.toAlgHom.comp φ_A'
    have hcomap_min : ∀ Q ∈ minimalPrimes (A ⧸ J_A),
        Q.comap (Ideal.Quotient.mk J_A) ∈ (domPrimes : Set (Ideal A)) := fun Q hQ ↦ by
      rw [← hminJA, Ideal.minimalPrimes_eq_comap]; exact Set.mem_image_of_mem _ hQ
    have hpure_JA : TauCeti.IsPureDimensional r (PrimeSpectrum (A ⧸ J_A)) :=
      TauCeti.isPureDimensional_primeSpectrum_iff.mpr fun Q hQ ↦ by
        have hle : J_A ≤ Q.comap (Ideal.Quotient.mk J_A) := fun a ha ↦ by
          change Ideal.Quotient.mk J_A a ∈ Q
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Q.zero_mem
        rw [← hdimSlice _ (hfinSlice.mem_toFinset.mp (Finset.mem_filter.mp (hcomap_min Q hQ)).1)]
        exact ringKrullDim_eq_of_ringEquiv
          ((Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective _
            Ideal.Quotient.mk_surjective Q).symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hle))
    have hφ_A'_dom : IsComponentwiseDominant φ_A' := fun Q hQ ↦ by
      have hQker := (Finset.mem_filter.mp (hcomap_min Q hQ)).2
      ext p
      simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
      rw [← Ideal.mem_bot, ← hQker, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.Quotient.eq_zero_iff_mem]
      rfl
    have hφ'_dom : IsComponentwiseDominant φ' :=
      isComponentwiseDominant_comp_algEquiv e_quot hφ_A'_dom
    have hφL_JA : φ L ∈ J_A := hS_JA (Ideal.subset_span (Set.mem_singleton _))
    have hiso_sub : isolatedFiberPoints I φ y ⊆ isolatedFiberPoints I' φ' y' := by
      intro x hx
      have hφL_Mx : S_slice ≤ (pointVanishingIdeal x).map (Ideal.Quotient.mk I) :=
        (Ideal.span_singleton_le_iff_mem _).mpr <| hx.1.2 (Ideal.mem_map_of_mem _ (by
          rw [mem_pointVanishingIdeal_iff, map_sub, eval_X, eval_C, sub_self]))
      have : ((pointVanishingIdeal x).map (Ideal.Quotient.mk I)).IsPrime :=
        (isMaximal_map_pointVanishingIdeal hx.1.1).isPrime
      obtain ⟨Q, hQ, hQMx⟩ := Ideal.exists_minimalPrimes_le hφL_Mx
      have hJA_Mx : J_A ≤ (pointVanishingIdeal x).map (Ideal.Quotient.mk I) :=
        (Finset.inf_le (Finset.mem_filter.mpr ⟨hfinSlice.mem_toFinset.mpr hQ,
          ker_comp_rename_eq_bot_of_isolated I φ y hx hQ (hdimSlice Q hQ) hQMx⟩)).trans hQMx
      have hxI' : x ∈ MvPolynomial.zeroLocus K I' := fun p hp ↦ by
        have hmem := hJA_Mx hp
        rw [map_pointVanishingIdeal_eq_ker_evalQuot hx.1.1, RingHom.mem_ker,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalQuot_mk] at hmem
        simpa [MvPolynomial.aeval_eq_eval] using hmem
      have hmk_eq : ∀ p : MvPolynomial (Fin n) K,
          e_quot.symm (Ideal.Quotient.mk J_A (Ideal.Quotient.mk I p)) = Ideal.Quotient.mk I' p :=
        fun p ↦ e_quot.injective (by rw [AlgEquiv.apply_symm_apply]; rfl)
      have hx_fib' : x ∈ fiberSet I' φ' y' := mem_fiberSet_iff_evalQuot.mpr ⟨hxI', fun p ↦ by
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (ψ p)
        have hφ'p : φ' p = Ideal.Quotient.mk I' q := by
          change e_quot.symm (Ideal.Quotient.mk J_A (ψ p)) = _; rw [← hq, hmk_eq]
        rw [hφ'p, evalQuot_mk, ← evalQuot_mk hx.1.1, hq]
        exact ((mem_fiberSet_iff_evalQuot.mp hx.1).2 (MvPolynomial.rename Fin.succ p)).trans
          (MvPolynomial.eval_rename Fin.succ y p)⟩
      refine ⟨hx_fib', ⟨(isMaximal_map_pointVanishingIdeal hxI').isPrime, hx_fib'.2⟩,
        fun P₁ ⟨hP₁p, hmy'P₁⟩ hP₁le ↦ ?_⟩
      have hIle' : I' ≤ pointVanishingIdeal x := fun p hp ↦ (mem_pointVanishingIdeal_iff x p).mpr
        (by simpa [MvPolynomial.aeval_eq_eval] using hxI' p hp)
      let P₂ : Ideal (A ⧸ J_A) := P₁.comap e_quot.symm.toRingHom
      let P₃ : Ideal A := P₂.comap (Ideal.Quotient.mk J_A)
      have hP₂p : P₂.IsPrime := Ideal.comap_isPrime P₁ _
      have hP₃le : P₃ ≤ (pointVanishingIdeal x).map (Ideal.Quotient.mk I) := fun a ha ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact Ideal.mem_map_of_mem _ ((Ideal.comap_map_mk hIle') ▸ hP₁le (hmk_eq p ▸ ha))
      have hmy_P₃ : (pointVanishingIdeal y).map φ.toRingHom ≤ P₃ :=
        map_pointVanishingIdeal_le_of_slice φ y (by
          change e_quot.symm (Ideal.Quotient.mk J_A (φ L)) ∈ P₁
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hφL_JA, map_zero]; exact P₁.zero_mem)
          fun _ hq ↦ hmy'P₁ (Ideal.mem_map_of_mem _ hq)
      intro z hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact hmk_eq p ▸ hx.2.2 ⟨Ideal.comap_isPrime P₂ _, hmy_P₃⟩ hP₃le
        (Ideal.mem_map_of_mem _ ((Ideal.comap_map_mk hIle') ▸ hz))
    calc (isolatedFiberPoints I φ y).ncard
        ≤ (isolatedFiberPoints I' φ' y').ncard :=
          Set.ncard_le_ncard hiso_sub (isolatedFiberPoints_finite I' φ' y')
      _ ≤ morphismDegree hφ'_dom :=
          ih I' hI'_rad (isPureDimensional_of_algEquiv e_quot hpure_JA) φ' hφ'_dom y'
      _ = morphismDegree hφ_A'_dom :=
          morphismDegree_comp_algEquiv e_quot (fun u ↦ by simp [φ']) hφ'_dom hφ_A'_dom
      _ ≤ morphismDegree hφ :=
          morphismDegree_quotient_slice_le φ hφ y₀ J_A hφL_JA φ_A' (fun _ ↦ rfl) hφ_A'_dom
            (finiteDimensional_totalQuotient hpure hφ)
            (finiteDimensional_totalQuotient hpure_JA hφ_A'_dom)

/-- If `fiberSet I φ y` is finite, its cardinality is bounded above by `morphismDegree hφ`
(in arbitrary characteristic). -/
theorem fiberSet_ncard_le_morphismDegree [IsAlgClosed K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I)
    (hφ : IsComponentwiseDominant φ) (y : Fin r → K)
    (hfin : (fiberSet I φ y).Finite) :
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I) :=
      (Ideal.isRadical_iff_quotient_reduced I).mp hI
    (fiberSet I φ y).ncard ≤ morphismDegree hφ := by
  rw [← isolatedFiberPoints_eq_fiberSet_of_finite I φ y hfin]
  exact isolatedFiberPoints_ncard_le_morphismDegree I hI hpure φ hφ y

end Fibers

end PaperLib.AlgebraicGeometry.AffineSpace
