module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.Jacobson
public import TauCeti.RingTheory.PowerSeries.Jacobson

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.LocalRing.NonLocalRing
import TauCeti.Algebra.Group.Idempotent
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Jacobson Radicals, Idempotent Rigidity, Locality, and Clean Formal Power Series Rings

For an associative unital ring `R` (not assumed commutative) and an arbitrary index type `σ`, let
`MvPowerSeries σ R` and `R⟦X⟧` (`PowerSeries R`) denote the multivariate and univariate formal
power series rings with scalar embedding `C` and constant-coefficient retraction `constantCoeff`.
This module establishes four foundational results:

* **Jacobson radical and radical quotient**: `f ∈ Ring.jacobson (MvPowerSeries σ R)` iff
  `constantCoeff f ∈ Ring.jacobson R`, yielding `(MvPowerSeries σ R) ⧸ J ≃+* R ⧸ J(R)`
  (`MvPowerSeries.quotientJacobsonRingEquiv`) and `J = ⊥ ↔ IsEmpty σ ∧ J(R) = ⊥` over nontrivial
  rings, plus `Ring.jacobson R⟦X⟧ = (Ring.jacobson R).map C ⊔ Ideal.span {X}` over commutative `R`.
* **Idempotent rigidity vs. non-central conjugation**: when all idempotents of `R` are central
  (including reduced and commutative rings), every idempotent of `MvPowerSeries σ R` is `C e`
  (`MvPowerSeries.isIdempotentElem_iff_of_mem_center`, `MvPowerSeries.idempotentEquiv`), whereas
  `(1 + C E₂₁ X) C E₁₁ (1 - C E₂₁ X) = C E₁₁ + C E₂₁ X` is a non-constant idempotent in
  `(Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧` (`PowerSeries.matrixNonconstantIdempotent`).
* **Locality**: `IsLocalRing (MvPowerSeries σ R) ↔ IsLocalRing R` over any ring `R`.
* **Clean rings (Nicholson 1977; Han--Nicholson 2001)**: building on `Ring.IsCleanElem` and
  `Ring.IsCleanRing` (`PaperLib.RingTheory.Idempotents.CleanExchange`), two-way product
  equivalences (`Prod.isCleanRing_iff`, `Pi.isCleanRing_iff`), the formal power series equivalence
  `Ring.IsCleanRing (MvPowerSeries σ R) ↔ Ring.IsCleanRing R`, and witnesses on `ℚ × ℚ` and `ℤ`.

## Main declarations

* `PowerSeries.mem_jacobson_iff_constantCoeff`, `PowerSeries.jacobson_eq_map_C_sup_span_X`,
  `MvPowerSeries.quotientJacobsonRingEquiv`, `PowerSeries.quotientJacobsonRingEquiv`,
  `MvPowerSeries.jacobson_eq_bot_iff`, `PowerSeries.jacobson_ne_bot`: Jacobson radical, radical
  quotient, and semisimplicity criteria (re-exporting commutative `MvPowerSeries.mem_jacobson_iff`
  and `PowerSeries.mem_jacobson_iff` from `TauCeti`).
* `IsIdempotentElem.mem_center_of_isReduced`, `MvPowerSeries.isIdempotentElem_iff_of_mem_center`,
  `PowerSeries.isIdempotentElem_iff_of_mem_center`, `MvPowerSeries.isIdempotentElem_iff`,
  `MvPowerSeries.idempotentEquiv`, `PowerSeries.matrixNonconstantIdempotent`: idempotent rigidity
  and `2 × 2` integer matrix counterexample.
* `MvPowerSeries.instIsLocalRingOfRing`, `MvPowerSeries.isLocalRing_iff`,
  `PowerSeries.isLocalRing_iff`: noncommutative local-ring equivalence.
* `Ring.IsCleanElem.of_ringHomClass`, `Ring.IsCleanRing.of_ringHomClass_surjective`,
  `Prod.isCleanRing_iff`, `Pi.isCleanRing_iff`, `MvPowerSeries.isCleanElem_iff`,
  `MvPowerSeries.isCleanRing_iff`, `PowerSeries.isCleanElem_iff`, `PowerSeries.isCleanRing_iff`:
  clean rings and the Han--Nicholson theorem (re-exporting `Ring.IsCleanElem` and
  `Ring.IsCleanRing` from `PaperLib.RingTheory.Idempotents.CleanExchange`).
-/

public section

open scoped PowerSeries

/-! ### Jacobson radical and radical quotient of formal power series rings -/

namespace MvPowerSeries
section JacobsonRing
variable {σ R : Type*} [Ring R]

/-- Pushing forward `Ring.jacobson (MvPowerSeries σ R)` along `MvPowerSeries.constantCoeff`
recovers `Ring.jacobson R`. -/
@[simp] theorem map_constantCoeff_jacobson :
    (Ring.jacobson (MvPowerSeries σ R)).map (constantCoeff (σ := σ) (R := R)) =
      Ring.jacobson R := by
  rw [jacobson_eq_comap_constantCoeff,
    Ideal.map_comap_of_surjective constantCoeff fun r ↦ ⟨C r, constantCoeff_C r⟩]

/-- Contracting `Ring.jacobson (MvPowerSeries σ R)` along `MvPowerSeries.C` recovers
`Ring.jacobson R`. -/
@[simp] theorem comap_C_jacobson :
    (Ring.jacobson (MvPowerSeries σ R)).comap (C (σ := σ) (R := R)) = Ring.jacobson R := by
  ext r; simp [mem_jacobson_iff_constantCoeff]

/-- The composite `(Ideal.Quotient.mk (Ring.jacobson R)).comp MvPowerSeries.constantCoeff` is
surjective. -/
theorem quotientMk_jacobson_comp_constantCoeff_surjective :
    Function.Surjective
      ((Ideal.Quotient.mk (Ring.jacobson R)).comp (constantCoeff (σ := σ) (R := R))) :=
  Ideal.Quotient.mk_surjective.comp fun r ↦ ⟨C r, constantCoeff_C r⟩

/-- The kernel of `(Ideal.Quotient.mk (Ring.jacobson R)).comp MvPowerSeries.constantCoeff` equals
`Ring.jacobson (MvPowerSeries σ R)`. -/
@[simp] theorem ker_quotientMk_jacobson_comp_constantCoeff :
    RingHom.ker
        ((Ideal.Quotient.mk (Ring.jacobson R)).comp (constantCoeff (σ := σ) (R := R))) =
      Ring.jacobson (MvPowerSeries σ R) := by
  ext f; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, mem_jacobson_iff_constantCoeff]

variable (σ R) in
/-- Explicit ring isomorphism
`(MvPowerSeries σ R ⧸ Ring.jacobson (MvPowerSeries σ R)) ≃+* (R ⧸ Ring.jacobson R)` induced by
`MvPowerSeries.constantCoeff` with inverse induced by `MvPowerSeries.C`. -/
noncomputable def quotientJacobsonRingEquiv :
    (MvPowerSeries σ R ⧸ Ring.jacobson (MvPowerSeries σ R)) ≃+* (R ⧸ Ring.jacobson R) :=
  { Ideal.Quotient.lift (Ring.jacobson (MvPowerSeries σ R))
      ((Ideal.Quotient.mk (Ring.jacobson R)).comp constantCoeff)
      fun _ hf ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact mem_jacobson_iff_constantCoeff.mp hf with
    invFun := Ideal.Quotient.lift (Ring.jacobson R)
      ((Ideal.Quotient.mk (Ring.jacobson (MvPowerSeries σ R))).comp C)
      fun _ hr ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact mem_jacobson_iff_constantCoeff.mpr (by simpa using hr)
    left_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | _ f =>
      change Ideal.Quotient.mk (Ring.jacobson (MvPowerSeries σ R)) (C (constantCoeff f)) =
        Ideal.Quotient.mk (Ring.jacobson (MvPowerSeries σ R)) f
      exact Ideal.Quotient.eq.mpr (mem_jacobson_iff_constantCoeff.mpr (by simp))
    right_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on
      simp }

/-- Explicit `Ideal.Quotient.lift` formula for `MvPowerSeries.quotientJacobsonRingEquiv`. -/
theorem quotientJacobsonRingEquiv_def :
    (quotientJacobsonRingEquiv σ R).toRingHom =
      Ideal.Quotient.lift (Ring.jacobson (MvPowerSeries σ R))
        ((Ideal.Quotient.mk (Ring.jacobson R)).comp constantCoeff)
        (fun _ hf ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact mem_jacobson_iff_constantCoeff.mp hf) := by rfl

/-- Evaluating `MvPowerSeries.quotientJacobsonRingEquiv σ R` on a quotient class sends `f` to the
class of `constantCoeff f`. -/
@[simp, grind =] theorem quotientJacobsonRingEquiv_mk (f : MvPowerSeries σ R) :
    quotientJacobsonRingEquiv σ R (Ideal.Quotient.mk (Ring.jacobson (MvPowerSeries σ R)) f) =
      Ideal.Quotient.mk (Ring.jacobson R) (constantCoeff f) := by rfl

/-- Evaluating `(MvPowerSeries.quotientJacobsonRingEquiv σ R).symm` on a quotient class sends `r` to
the class of `C r`. -/
@[simp, grind =] theorem quotientJacobsonRingEquiv_symm_mk (r : R) :
    (quotientJacobsonRingEquiv σ R).symm (Ideal.Quotient.mk (Ring.jacobson R) r) =
      Ideal.Quotient.mk (Ring.jacobson (MvPowerSeries σ R)) (C r) := by rfl

/-- When `σ` is empty, `Ring.jacobson (MvPowerSeries σ R) = ⊥` holds iff `Ring.jacobson R = ⊥`. -/
@[simp] theorem jacobson_eq_bot_iff_of_isEmpty [IsEmpty σ] :
    Ring.jacobson (MvPowerSeries σ R) = ⊥ ↔ Ring.jacobson R = ⊥ := by
  simp only [Submodule.eq_bot_iff, mem_jacobson_iff_constantCoeff]
  refine ⟨fun h r hr ↦ C_injective (by simpa using h (C r) (by simpa using hr)), fun h f hf ↦ ?_⟩
  ext n
  rw [Subsingleton.elim n 0, coeff_zero_eq_constantCoeff_apply, coeff_zero]
  exact h (constantCoeff f) hf

/-- Over a nontrivial associative unital ring `R`, `Ring.jacobson (MvPowerSeries σ R) = ⊥` holds if
and only if `σ` is empty and `Ring.jacobson R = ⊥`. -/
theorem jacobson_eq_bot_iff [Nontrivial R] :
    Ring.jacobson (MvPowerSeries σ R) = ⊥ ↔ IsEmpty σ ∧ Ring.jacobson R = ⊥ := by
  refine ⟨fun hJ ↦ ?_, fun ⟨_, hR⟩ ↦ jacobson_eq_bot_iff_of_isEmpty.mpr hR⟩
  have hσ : IsEmpty σ := ⟨fun s ↦ by
    have hX : (X s : MvPowerSeries σ R) = 0 :=
      Ideal.mem_bot.mp (hJ ▸ mem_jacobson_iff_constantCoeff.mpr (by simp))
    have h1 : (1 : R) = 0 := by simpa using congrArg (coeff (Finsupp.single s 1)) hX
    exact one_ne_zero h1⟩
  exact ⟨hσ, jacobson_eq_bot_iff_of_isEmpty.mp hJ⟩
end JacobsonRing
end MvPowerSeries

namespace PowerSeries
section JacobsonRing
variable {R : Type*} [Ring R]

/-- Over any associative unital ring `R`, `f ∈ Ring.jacobson R⟦X⟧` iff
`constantCoeff f ∈ Ring.jacobson R`. -/
@[grind =] theorem mem_jacobson_iff_constantCoeff {f : R⟦X⟧} :
    f ∈ Ring.jacobson R⟦X⟧ ↔ constantCoeff f ∈ Ring.jacobson R :=
  MvPowerSeries.mem_jacobson_iff_constantCoeff

/-- `Ring.jacobson R⟦X⟧` equals `(Ring.jacobson R).comap PowerSeries.constantCoeff`. -/
theorem jacobson_eq_comap_constantCoeff :
    Ring.jacobson R⟦X⟧ = (Ring.jacobson R).comap (constantCoeff (R := R)) :=
  MvPowerSeries.jacobson_eq_comap_constantCoeff

/-- Pushing forward `Ring.jacobson R⟦X⟧` along `constantCoeff` recovers `Ring.jacobson R`. -/
theorem map_constantCoeff_jacobson :
    (Ring.jacobson R⟦X⟧).map (constantCoeff (R := R)) = Ring.jacobson R :=
  MvPowerSeries.map_constantCoeff_jacobson

/-- Contracting `Ring.jacobson R⟦X⟧` along `PowerSeries.C` recovers `Ring.jacobson R`. -/
theorem comap_C_jacobson :
    (Ring.jacobson R⟦X⟧).comap (C (R := R)) = Ring.jacobson R :=
  MvPowerSeries.comap_C_jacobson

variable (R) in
/-- Explicit ring isomorphism `(R⟦X⟧ ⧸ Ring.jacobson R⟦X⟧) ≃+* (R ⧸ Ring.jacobson R)` induced by
`PowerSeries.constantCoeff` with inverse induced by `PowerSeries.C`. -/
noncomputable def quotientJacobsonRingEquiv :
    (R⟦X⟧ ⧸ Ring.jacobson R⟦X⟧) ≃+* (R ⧸ Ring.jacobson R) :=
  MvPowerSeries.quotientJacobsonRingEquiv Unit R

/-- Explicit `Ideal.Quotient.lift` formula for `PowerSeries.quotientJacobsonRingEquiv`. -/
theorem quotientJacobsonRingEquiv_def :
    (quotientJacobsonRingEquiv R).toRingHom =
      Ideal.Quotient.lift (Ring.jacobson R⟦X⟧)
        ((Ideal.Quotient.mk (Ring.jacobson R)).comp constantCoeff)
        (fun _ hf ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact mem_jacobson_iff_constantCoeff.mp hf) := by rfl

/-- Evaluating `PowerSeries.quotientJacobsonRingEquiv R` on a quotient class sends `f` to the class
of `constantCoeff f`. -/
@[simp, grind =] theorem quotientJacobsonRingEquiv_mk (f : R⟦X⟧) :
    quotientJacobsonRingEquiv R (Ideal.Quotient.mk (Ring.jacobson R⟦X⟧) f) =
      Ideal.Quotient.mk (Ring.jacobson R) (constantCoeff f) := by rfl

/-- Evaluating `(PowerSeries.quotientJacobsonRingEquiv R).symm` on a quotient class sends `r` to the
class of `C r`. -/
@[simp, grind =] theorem quotientJacobsonRingEquiv_symm_mk (r : R) :
    (quotientJacobsonRingEquiv R).symm (Ideal.Quotient.mk (Ring.jacobson R) r) =
      Ideal.Quotient.mk (Ring.jacobson R⟦X⟧) (C r) := by rfl

/-- Over any nontrivial associative unital ring `R`, `Ring.jacobson R⟦X⟧` is nonzero. -/
@[simp] theorem jacobson_ne_bot [Nontrivial R] : Ring.jacobson R⟦X⟧ ≠ ⊥ := by
  rw [ne_eq, MvPowerSeries.jacobson_eq_bot_iff]
  exact fun ⟨h, _⟩ ↦ h.false ()
end JacobsonRing

section JacobsonCommRing
variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, `Ring.jacobson R⟦X⟧ = (Ring.jacobson R).map C ⊔ Ideal.span {X}`. -/
theorem jacobson_eq_map_C_sup_span_X :
    Ring.jacobson R⟦X⟧ = (Ring.jacobson R).map C ⊔ Ideal.span {(X : R⟦X⟧)} := by
  rw [jacobson_eq_comap_constantCoeff]
  refine le_antisymm (fun f hf ↦ ?_) (sup_le ?_ ?_)
  · rw [Ideal.mem_comap] at hf
    rw [f.eq_shift_mul_X_add_const, add_comm]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem C hf)
      (Submodule.mem_span_singleton.mpr ⟨mk fun p ↦ coeff (p + 1) f, rfl⟩)
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simpa using hr
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, constantCoeff_X]
    exact (Ring.jacobson R).zero_mem
end JacobsonCommRing
end PowerSeries

/-! ### Idempotent rigidity, non-central matrix counterexample, and locality equivalence -/

/-- In any reduced associative unital ring `R`, every idempotent lies in `Subring.center R`. -/
theorem IsIdempotentElem.mem_center_of_isReduced {R : Type*} [Ring R] [IsReduced R] {e : R}
    (he : IsIdempotentElem e) : e ∈ Subring.center R :=
  Ring.IsIdempotentCentral.mem_subring_center he

/-- For any idempotent `e` in an associative unital ring `R`, `2 * e - 1` squares to `1` and is
therefore a self-inverse two-sided unit. -/
theorem IsIdempotentElem.isUnit_two_mul_sub_one {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) : IsUnit (2 * e - 1) ∧ (2 * e - 1) ^ 2 = 1 :=
  ⟨⟨⟨2 * e - 1, 2 * e - 1, he.two_mul_sub_one_mul_self, he.two_mul_sub_one_mul_self⟩, rfl⟩,
    sq (2 * e - 1) ▸ he.two_mul_sub_one_mul_self⟩

namespace MvPowerSeries
section IdempotentSemiring
variable {σ R : Type*} [Semiring R]

/-- Over any semiring `R` and index type `σ`, `C r` is idempotent iff `r` is idempotent. -/
@[simp, grind =] theorem isIdempotentElem_C_iff {r : R} :
    IsIdempotentElem (C r : MvPowerSeries σ R) ↔ IsIdempotentElem r := by
  simp [IsIdempotentElem, ← map_mul]
end IdempotentSemiring

section IdempotentRing
variable {σ R : Type*} [Ring R]

/-- Over an associative unital ring `R` whose idempotents lie in `Subring.center R`, every
idempotent `f : MvPowerSeries σ R` equals the constant scalar `C (constantCoeff f)`. -/
theorem isIdempotentElem_iff_of_mem_center
    (hc : ∀ e : R, IsIdempotentElem e → e ∈ Subring.center R) {f : MvPowerSeries σ R} :
    IsIdempotentElem f ↔ IsIdempotentElem (constantCoeff f) ∧ f = C (constantCoeff f) := by
  refine ⟨fun hf ↦ ?_, fun ⟨he, hC⟩ ↦ hC ▸ he.map C⟩
  have he : IsIdempotentElem (constantCoeff f) := hf.map constantCoeff
  refine ⟨he, ?_⟩
  have hce : constantCoeff f ∈ Subring.center R := hc _ he
  have hcomm : Commute f (C (constantCoeff f)) := by
    rw [← monomial_zero_eq_C_apply, commute_monomial]
    exact fun m ↦ Subring.mem_center_iff.mp hce (coeff m f)
  set E : MvPowerSeries σ R := C (constantCoeff f)
  set h : MvPowerSeries σ R := f - E
  have hE : E * E = E := (he.map C).eq
  have hhE : h * E = E * h := (hcomm.sub_left (Commute.refl E)).eq
  have hmul : h * (1 - 2 * E - h) = 0 := by
    have hsq : (E + h) * (E + h) = E + h := by rw [add_sub_cancel]; exact hf.eq
    calc h * (1 - 2 * E - h)
        = (E - E * E) + (h - h * E - h * E - h * h) := by rw [hE, sub_self, zero_add]; noncomm_ring
      _ = (E - E * E) + (h - E * h - h * E - h * h) := by rw [hhE]
      _ = (E + h) - (E + h) * (E + h) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hsq.symm
  have hu0 : IsUnit (1 - 2 * constantCoeff f) :=
    neg_sub (2 * constantCoeff f) 1 ▸ he.isUnit_two_mul_sub_one.1.neg
  have hu : IsUnit (1 - 2 * E - h) :=
    isUnit_iff_constantCoeff.mpr (by simpa [E, h, map_ofNat] using hu0)
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp hmul)

/-- Over any reduced associative unital ring `R`, every idempotent of `MvPowerSeries σ R` is a
constant scalar `C (constantCoeff f)`. -/
theorem isIdempotentElem_iff_of_isReduced [IsReduced R] {f : MvPowerSeries σ R} :
    IsIdempotentElem f ↔ IsIdempotentElem (constantCoeff f) ∧ f = C (constantCoeff f) :=
  isIdempotentElem_iff_of_mem_center fun _ he ↦ he.mem_center_of_isReduced
end IdempotentRing

section IdempotentCommRing
variable {σ R : Type*} [CommRing R]

/-- Over any commutative ring `R` and variable index type `σ`, `f : MvPowerSeries σ R` is
idempotent iff `constantCoeff f` is idempotent in `R` and `f = C (constantCoeff f)`. -/
theorem isIdempotentElem_iff {f : MvPowerSeries σ R} :
    IsIdempotentElem f ↔ IsIdempotentElem (constantCoeff f) ∧ f = C (constantCoeff f) :=
  isIdempotentElem_iff_of_mem_center fun e _ ↦ Subring.mem_center_iff.mpr fun r ↦ mul_comm r e

variable (σ R) in
/-- Bijection `{e : R // IsIdempotentElem e} ≃ {f : MvPowerSeries σ R // IsIdempotentElem f}` over a
commutative ring `R`, sending `e` to `C e` with inverse `constantCoeff`. -/
noncomputable def idempotentEquiv :
    {e : R // IsIdempotentElem e} ≃ {f : MvPowerSeries σ R // IsIdempotentElem f} where
  toFun e := ⟨C e.val, e.property.map C⟩
  invFun f := ⟨constantCoeff f.val, f.property.map constantCoeff⟩
  left_inv e := Subtype.ext (constantCoeff_C e.val)
  right_inv f := Subtype.ext (isIdempotentElem_iff.mp f.property).2.symm

/-- Definitional formula for `MvPowerSeries.idempotentEquiv σ R`. -/
theorem idempotentEquiv_def (e : {e : R // IsIdempotentElem e}) :
    idempotentEquiv σ R e = ⟨C e.val, e.property.map C⟩ := by rfl

/-- The underlying power series of `MvPowerSeries.idempotentEquiv σ R e` is `C e`. -/
@[simp, grind =] theorem idempotentEquiv_apply_coe (e : {e : R // IsIdempotentElem e}) :
    (idempotentEquiv σ R e : MvPowerSeries σ R) = C (e : R) := by rfl

/-- The underlying scalar of `(MvPowerSeries.idempotentEquiv σ R).symm f` is `constantCoeff f`. -/
@[simp, grind =]
theorem idempotentEquiv_symm_apply_coe (f : {f : MvPowerSeries σ R // IsIdempotentElem f}) :
    ((idempotentEquiv σ R).symm f : R) = constantCoeff (f : MvPowerSeries σ R) := by rfl

/-- Over any commutative ring `R`, `MvPowerSeries σ R` has only trivial idempotents (`0` and `1`)
if and only if `R` has only trivial idempotents. -/
@[simp] theorem forall_isIdempotentElem_eq_zero_or_one_iff :
    (∀ f : MvPowerSeries σ R, IsIdempotentElem f → f = 0 ∨ f = 1) ↔
      ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  refine ⟨fun h e he ↦ ?_, fun h f hf ↦ ?_⟩
  · rcases h (C e) (he.map C) with h0 | h1
    · exact Or.inl (C_injective (by simpa using h0))
    · exact Or.inr (C_injective (by simpa using h1))
  · obtain ⟨he, hfC⟩ := isIdempotentElem_iff.mp hf
    rw [hfC]
    rcases h (constantCoeff f) he with h0 | h1
    · simp [h0]
    · simp [h1]
end IdempotentCommRing
end MvPowerSeries

namespace PowerSeries
section IdempotentSemiring
variable {R : Type*} [Semiring R]

/-- Over any semiring `R`, `C r : R⟦X⟧` is idempotent iff `r` is idempotent in `R`. -/
@[grind =] theorem isIdempotentElem_C_iff {r : R} :
    IsIdempotentElem (C r : R⟦X⟧) ↔ IsIdempotentElem r :=
  MvPowerSeries.isIdempotentElem_C_iff
end IdempotentSemiring

section IdempotentRing
variable {R : Type*} [Ring R]

/-- Over an associative unital ring `R` whose idempotents lie in `Subring.center R`, `f : R⟦X⟧` is
idempotent iff `constantCoeff f` is idempotent in `R` and `f = C (constantCoeff f)`. -/
theorem isIdempotentElem_iff_of_mem_center
    (hc : ∀ e : R, IsIdempotentElem e → e ∈ Subring.center R) {f : R⟦X⟧} :
    IsIdempotentElem f ↔ IsIdempotentElem (constantCoeff f) ∧ f = C (constantCoeff f) :=
  MvPowerSeries.isIdempotentElem_iff_of_mem_center hc

/-- Over any reduced associative unital ring `R`, `f : R⟦X⟧` is idempotent iff `constantCoeff f` is
idempotent in `R` and `f = C (constantCoeff f)`. -/
theorem isIdempotentElem_iff_of_isReduced [IsReduced R] {f : R⟦X⟧} :
    IsIdempotentElem f ↔ IsIdempotentElem (constantCoeff f) ∧ f = C (constantCoeff f) :=
  MvPowerSeries.isIdempotentElem_iff_of_isReduced
end IdempotentRing

section IdempotentCommRing
variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, `f : R⟦X⟧` is idempotent iff `constantCoeff f` is idempotent in
`R` and `f = C (constantCoeff f)`. -/
theorem isIdempotentElem_iff {f : R⟦X⟧} :
    IsIdempotentElem f ↔ IsIdempotentElem (constantCoeff f) ∧ f = C (constantCoeff f) :=
  MvPowerSeries.isIdempotentElem_iff

variable (R) in
/-- Bijection `{e : R // IsIdempotentElem e} ≃ {f : R⟦X⟧ // IsIdempotentElem f}` over a commutative
ring `R`. -/
noncomputable def idempotentEquiv :
    {e : R // IsIdempotentElem e} ≃ {f : R⟦X⟧ // IsIdempotentElem f} :=
  MvPowerSeries.idempotentEquiv Unit R

/-- Definitional formula for `PowerSeries.idempotentEquiv R`. -/
theorem idempotentEquiv_def (e : {e : R // IsIdempotentElem e}) :
    idempotentEquiv R e = ⟨C e.val, e.property.map C⟩ := by rfl

/-- The underlying power series of `PowerSeries.idempotentEquiv R e` is `C e`. -/
@[simp, grind =] theorem idempotentEquiv_apply_coe (e : {e : R // IsIdempotentElem e}) :
    (idempotentEquiv R e : R⟦X⟧) = C (e : R) := by rfl

/-- The underlying scalar of `(PowerSeries.idempotentEquiv R).symm f` is `constantCoeff f`. -/
@[simp, grind =] theorem idempotentEquiv_symm_apply_coe (f : {f : R⟦X⟧ // IsIdempotentElem f}) :
    ((idempotentEquiv R).symm f : R) = constantCoeff (f : R⟦X⟧) := by rfl

/-- Over any commutative ring `R`, `R⟦X⟧` has only trivial idempotents iff `R` does. -/
theorem forall_isIdempotentElem_eq_zero_or_one_iff :
    (∀ f : R⟦X⟧, IsIdempotentElem f → f = 0 ∨ f = 1) ↔
      ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  MvPowerSeries.forall_isIdempotentElem_eq_zero_or_one_iff
end IdempotentCommRing
end PowerSeries

/-! #### Non-central `2 × 2` integer matrix counterexample to idempotent rigidity -/

/-- In `Matrix (Fin 2) (Fin 2) ℤ`, `Matrix.single 0 0 1` is a non-central idempotent. -/
theorem Matrix.not_mem_center_single_zero_zero_int :
    IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) ∧
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) ∉
        Subring.center (Matrix (Fin 2) (Fin 2) ℤ) := by
  let E00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  refine ⟨by simp [IsIdempotentElem], fun hc ↦ ?_⟩
  have hcomm : E10 * E00 = E00 * E10 := Subring.mem_center_iff.mp hc E10
  have h1 : (E10 * E00) 1 0 = 1 := by simp [E10, E00]
  rw [hcomm] at h1
  simp [E10, E00] at h1

namespace PowerSeries
section MatrixCounterexample

/-- Right inverse identity `(1 + C E₂₁ X)(1 - C E₂₁ X) = 1` in `(Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧`. -/
theorem one_add_single_mul_X_mul_one_sub :
    (1 + C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) * X) *
      (1 - C (Matrix.single 1 0 1) * X) = 1 := by
  have hX := (commute_X (C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)))).symm
  have hsq : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 = 0 := by simp
  calc (1 + C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) * X) *
        (1 - C (Matrix.single 1 0 1) * X)
      = 1 - (C (Matrix.single 1 0 1) * X) * (C (Matrix.single 1 0 1) * X) := by noncomm_ring
    _ = 1 - (C (Matrix.single 1 0 1) * C (Matrix.single 1 0 1)) * (X * X) := by
        rw [hX.mul_mul_mul_comm]
    _ = 1 := by rw [← map_mul, hsq, map_zero, zero_mul, sub_zero]

/-- Left inverse identity `(1 - C E₂₁ X)(1 + C E₂₁ X) = 1` in `(Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧`. -/
theorem one_sub_single_mul_X_mul_one_add :
    (1 - C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) * X) *
      (1 + C (Matrix.single 1 0 1) * X) = 1 := by
  have hX := (commute_X (C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)))).symm
  have hsq : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 = 0 := by simp
  calc (1 - C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) * X) *
        (1 + C (Matrix.single 1 0 1) * X)
      = 1 - (C (Matrix.single 1 0 1) * X) * (C (Matrix.single 1 0 1) * X) := by noncomm_ring
    _ = 1 - (C (Matrix.single 1 0 1) * C (Matrix.single 1 0 1)) * (X * X) := by
        rw [hX.mul_mul_mul_comm]
    _ = 1 := by rw [← map_mul, hsq, map_zero, zero_mul, sub_zero]

/-- The unipotent shear series `1 + C (Matrix.single 1 0 1) * X` is a two-sided unit in
`(Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧`. -/
theorem isUnit_one_add_single_mul_X :
    IsUnit (1 + C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) * X) :=
  ⟨⟨1 + C (Matrix.single 1 0 1) * X, 1 - C (Matrix.single 1 0 1) * X,
    one_add_single_mul_X_mul_one_sub, one_sub_single_mul_X_mul_one_add⟩, rfl⟩

/-- Non-constant idempotent formal power series `C E₁₁ + C E₂₁ X` in
`(Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧`, witnessing sharpness of the central-idempotent hypothesis. -/
noncomputable def matrixNonconstantIdempotent : (Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧ :=
  C (Matrix.single 0 0 1) + C (Matrix.single 1 0 1) * X

/-- Unfolding equation for `PowerSeries.matrixNonconstantIdempotent`. -/
theorem matrixNonconstantIdempotent_def :
    matrixNonconstantIdempotent =
      C (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) + C (Matrix.single 1 0 1) * X := by rfl

/-- Conjugating `C (Matrix.single 0 0 1)` by the unit `1 + C (Matrix.single 1 0 1) * X` and its
inverse `1 - C (Matrix.single 1 0 1) * X` yields `PowerSeries.matrixNonconstantIdempotent`. -/
theorem matrixNonconstantIdempotent_eq_conj :
    (1 + C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) * X) *
        C (Matrix.single 0 0 1) * (1 - C (Matrix.single 1 0 1) * X) =
      matrixNonconstantIdempotent := by
  have hX0 := commute_X (C (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)))
  have hX1 := (commute_X (C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)))).symm
  have h10_00 : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 0 0 1 =
      Matrix.single 1 0 1 := by simp
  have h00_10 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 = 0 := by simp
  have h10_10 : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 = 0 := by simp
  have hleft :
      (1 + C (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) * X) * C (Matrix.single 0 0 1) =
        matrixNonconstantIdempotent := by
    rw [matrixNonconstantIdempotent_def, add_mul, one_mul, mul_assoc, ← hX0.eq, ← mul_assoc,
      ← map_mul, h10_00]
  rw [hleft, matrixNonconstantIdempotent_def, mul_sub, mul_one, add_mul,
    ← mul_assoc (C (Matrix.single 0 0 1)), ← map_mul, h00_10, map_zero, zero_mul, zero_add,
    hX1.mul_mul_mul_comm, ← map_mul, h10_10, map_zero, zero_mul, sub_zero]

/-- The series `PowerSeries.matrixNonconstantIdempotent` is an idempotent element of
`(Matrix (Fin 2) (Fin 2) ℤ)⟦X⟧`. -/
theorem isIdempotentElem_matrixNonconstantIdempotent :
    IsIdempotentElem matrixNonconstantIdempotent := by
  rw [← matrixNonconstantIdempotent_eq_conj]
  exact (Matrix.not_mem_center_single_zero_zero_int.1.map C).mul_mul_of_mul_eq_one
    one_sub_single_mul_X_mul_one_add

/-- The constant coefficient of `PowerSeries.matrixNonconstantIdempotent` is
`Matrix.single 0 0 1`. -/
@[simp] theorem constantCoeff_matrixNonconstantIdempotent :
    constantCoeff matrixNonconstantIdempotent = Matrix.single 0 0 1 := by
  simp [matrixNonconstantIdempotent_def]

/-- The degree-`1` coefficient of `PowerSeries.matrixNonconstantIdempotent` is
`Matrix.single 1 0 1`. -/
@[simp] theorem coeff_one_matrixNonconstantIdempotent :
    coeff 1 matrixNonconstantIdempotent = Matrix.single 1 0 1 := by
  simp [matrixNonconstantIdempotent_def]

/-- The degree-`1` coefficient of `PowerSeries.matrixNonconstantIdempotent` is nonzero. -/
theorem coeff_one_matrixNonconstantIdempotent_ne_zero :
    coeff 1 matrixNonconstantIdempotent ≠ 0 := by
  rw [coeff_one_matrixNonconstantIdempotent]
  intro h
  have h10 : (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) 1 0 = 0 := by rw [h]; rfl
  simp at h10

/-- `PowerSeries.matrixNonconstantIdempotent` is not a constant scalar series `C M`. -/
theorem not_exists_eq_C_matrixNonconstantIdempotent :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℤ, matrixNonconstantIdempotent = C M := by
  rintro ⟨M, hM⟩
  exact coeff_one_matrixNonconstantIdempotent_ne_zero (by rw [hM, coeff_succ_C])
end MatrixCounterexample
end PowerSeries

/-! #### Two-way noncommutative locality equivalence -/

namespace MvPowerSeries
section LocalRing
variable {σ R : Type*} [Ring R]

/-- Over any local associative unital ring `R` and variable index type `σ`, `MvPowerSeries σ R` is
a local ring. -/
instance instIsLocalRingOfRing [IsLocalRing R] : IsLocalRing (MvPowerSeries σ R) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (constantCoeff f) with hu | hu
    · exact Or.inl (isUnit_iff_constantCoeff.mpr hu)
    · exact Or.inr (isUnit_iff_constantCoeff.mpr (by simpa using hu))

/-- Over any associative unital ring `R` and variable index type `σ`, `MvPowerSeries σ R` is a
local ring if and only if `R` is a local ring. -/
@[simp] theorem isLocalRing_iff : IsLocalRing (MvPowerSeries σ R) ↔ IsLocalRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 ↦
    zero_ne_one (α := MvPowerSeries σ R) (by rw [← map_zero C, ← map_one C, h01])⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun r ↦ ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (C r : MvPowerSeries σ R) with hu | hu
  · exact Or.inl (by simpa using hu.map constantCoeff)
  · exact Or.inr (by simpa using hu.map constantCoeff)
end LocalRing
end MvPowerSeries

namespace PowerSeries

/-- Over any associative unital ring `R`, `R⟦X⟧` is a local ring iff `R` is a local ring. -/
theorem isLocalRing_iff {R : Type*} [Ring R] : IsLocalRing R⟦X⟧ ↔ IsLocalRing R :=
  MvPowerSeries.isLocalRing_iff
end PowerSeries

/-! ### Clean elements, clean rings, permanence, and the Han--Nicholson theorem -/

section CleanElementary
variable {R S : Type*} [Semiring R] [Semiring S]

/-- Every two-sided unit `u` in an associative unital semiring `R` is clean via `u = 0 + u`. -/
theorem IsUnit.isCleanElem {u : R} (hu : IsUnit u) : Ring.IsCleanElem u :=
  ⟨0, u, IsIdempotentElem.zero, hu, (zero_add u).symm⟩

/-- In any associative unital semiring `R`, `1 = 0 + 1` is clean. -/
theorem Ring.isCleanElem_one : Ring.IsCleanElem (1 : R) := isUnit_one.isCleanElem

/-- Any semiring homomorphism preserves clean elements. -/
theorem Ring.IsCleanElem.of_ringHomClass {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F)
    {x : R} (hx : Ring.IsCleanElem x) : Ring.IsCleanElem (φ x) := by
  obtain ⟨e, u, he, hu, rfl⟩ := hx
  exact ⟨φ e, φ u, he.map φ, hu.map φ, map_add φ e u⟩

/-- Semiring isomorphisms preserve and reflect clean elements. -/
@[grind =] theorem RingEquiv.isCleanElem_iff (φ : R ≃+* S) {x : R} :
    Ring.IsCleanElem (φ x) ↔ Ring.IsCleanElem x :=
  ⟨fun h ↦ by simpa using h.of_ringHomClass φ.symm, Ring.IsCleanElem.of_ringHomClass φ⟩

/-- Any surjective semiring homomorphism from a clean semiring `R` onto `S` makes `S` clean. -/
theorem Ring.IsCleanRing.of_ringHomClass_surjective {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (hφ : Function.Surjective φ) [Ring.IsCleanRing R] : Ring.IsCleanRing S where
  isCleanElem y := let ⟨x, hx⟩ := hφ y; hx ▸ (Ring.IsCleanRing.isCleanElem x).of_ringHomClass φ

/-- Semiring isomorphisms preserve and reflect `Ring.IsCleanRing`. -/
theorem RingEquiv.isCleanRing_iff (φ : R ≃+* S) : Ring.IsCleanRing R ↔ Ring.IsCleanRing S :=
  ⟨fun _ ↦ Ring.IsCleanRing.of_ringHomClass_surjective φ φ.surjective,
   fun _ ↦ Ring.IsCleanRing.of_ringHomClass_surjective φ.symm φ.symm.surjective⟩
end CleanElementary

section CleanElementaryRing
variable {R : Type*} [Ring R]

/-- In any associative unital ring `R`, `0 = 1 + (-1)` is clean. -/
theorem Ring.isCleanElem_zero : Ring.IsCleanElem (0 : R) :=
  Ring.isStronglyCleanElem_zero.isCleanElem

/-- Every idempotent `e` in an associative unital ring `R` is clean via `e = (1 - e) + (2 * e - 1)`,
where `(2 * e - 1) ^ 2 = 1`. -/
theorem IsIdempotentElem.isCleanElem {e : R} (he : IsIdempotentElem e) : Ring.IsCleanElem e :=
  he.isStronglyCleanElem.isCleanElem
end CleanElementaryRing

section CleanProductsAndClasses

/-- `(x₁, x₂) : R₁ × R₂` is clean if and only if both coordinates `x₁` and `x₂` are clean. -/
@[grind =]
theorem Prod.isCleanElem_iff {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {x : R₁ × R₂} :
    Ring.IsCleanElem x ↔ Ring.IsCleanElem x.1 ∧ Ring.IsCleanElem x.2 := by
  refine ⟨fun hx ↦ ⟨hx.of_ringHomClass (RingHom.fst R₁ R₂),
    hx.of_ringHomClass (RingHom.snd R₁ R₂)⟩, ?_⟩
  rintro ⟨⟨e₁, u₁, he₁, hu₁, hx₁⟩, ⟨e₂, u₂, he₂, hu₂, hx₂⟩⟩
  refine ⟨(e₁, e₂), (u₁, u₂), ?_, Prod.isUnit_iff.mpr ⟨hu₁, hu₂⟩, Prod.ext hx₁ hx₂⟩
  rw [IsIdempotentElem, Prod.mk_mul_mk, he₁.eq, he₂.eq]

/-- A binary product `R₁ × R₂` is clean if and only if both `R₁` and `R₂` are clean. -/
@[simp] theorem Prod.isCleanRing_iff {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] :
    Ring.IsCleanRing (R₁ × R₂) ↔ Ring.IsCleanRing R₁ ∧ Ring.IsCleanRing R₂ :=
  ⟨fun _ ↦ ⟨Ring.IsCleanRing.of_ringHomClass_surjective (RingHom.fst R₁ R₂) Prod.fst_surjective,
    Ring.IsCleanRing.of_ringHomClass_surjective (RingHom.snd R₁ R₂) Prod.snd_surjective⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- `x : ∀ i, A i` is clean if and only if every coordinate `x i` is clean in `A i`. -/
@[grind =]
theorem Pi.isCleanElem_iff {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)] {x : ∀ i, A i} :
    Ring.IsCleanElem x ↔ ∀ i, Ring.IsCleanElem (x i) := by
  refine ⟨fun hx i ↦ hx.of_ringHomClass (Pi.evalRingHom A i), fun h ↦ ?_⟩
  choose e u he hu hxu using h
  exact ⟨e, u, Pi.isIdempotentElem_iff.mpr he, Pi.isUnit_iff.mpr hu, funext hxu⟩

/-- An indexed direct product `∀ i, A i` of associative unital rings is clean if and only if every
factor `A i` is clean. -/
@[simp] theorem Pi.isCleanRing_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] :
    Ring.IsCleanRing (∀ i, A i) ↔ ∀ i, Ring.IsCleanRing (A i) := by
  refine ⟨fun h i ↦ ⟨fun y ↦ ?_⟩, fun _ ↦ inferInstance⟩
  classical
  simpa using Pi.isCleanElem_iff.mp (@Ring.IsCleanRing.isCleanElem (∀ j, A j) _ h (Pi.single i y)) i

namespace Ring

/-- Every subsingleton semiring is clean. -/
instance instIsCleanRingOfSubsingleton {R : Type*} [Semiring R] [Subsingleton R] :
    Ring.IsCleanRing R where
  isCleanElem x := Subsingleton.elim 1 x ▸ Ring.isCleanElem_one

end Ring
end CleanProductsAndClasses

/-! #### Formal power series characterization (Han--Nicholson theorem) -/

namespace MvPowerSeries
section CleanPowerSeries
variable {σ R : Type*} [Ring R]

/-- **Han--Nicholson elementwise theorem**: over any associative unital ring `R` and variable index
type `σ`, `f : MvPowerSeries σ R` is clean iff `constantCoeff f` is clean in `R`. -/
@[grind =] theorem isCleanElem_iff {f : MvPowerSeries σ R} :
    Ring.IsCleanElem f ↔ Ring.IsCleanElem (constantCoeff f) := by
  refine ⟨fun hf ↦ hf.map constantCoeff, fun ⟨e, u₀, he, hu₀, hf₀⟩ ↦ ?_⟩
  refine ⟨C e, f - C e, he.map C, ?_, (add_sub_cancel (C e) f).symm⟩
  rw [isUnit_iff_constantCoeff, map_sub, constantCoeff_C, hf₀, add_sub_cancel_left]
  exact hu₀

/-- Formal power series over a clean ring in arbitrarily many variables form a clean ring. -/
instance instIsCleanRing [Ring.IsCleanRing R] : Ring.IsCleanRing (MvPowerSeries σ R) where
  isCleanElem f := isCleanElem_iff.mpr (Ring.IsCleanRing.isCleanElem (constantCoeff f))

/-- **Han--Nicholson formal power series theorem**: over any associative unital ring `R` and
variable index type `σ`, `MvPowerSeries σ R` is a clean ring if and only if `R` is a clean ring. -/
@[simp] theorem isCleanRing_iff : Ring.IsCleanRing (MvPowerSeries σ R) ↔ Ring.IsCleanRing R :=
  ⟨fun _ ↦ Ring.IsCleanRing.of_ringHomClass_surjective
      (constantCoeff (σ := σ) (R := R)) fun r ↦ ⟨C r, constantCoeff_C r⟩,
   fun _ ↦ inferInstance⟩
end CleanPowerSeries
end MvPowerSeries

namespace PowerSeries
section CleanPowerSeries
variable {R : Type*} [Ring R]

/-- Over any associative unital ring `R`, `f : R⟦X⟧` is clean iff `constantCoeff f` is clean. -/
@[grind =] theorem isCleanElem_iff {f : R⟦X⟧} :
    Ring.IsCleanElem f ↔ Ring.IsCleanElem (constantCoeff f) :=
  MvPowerSeries.isCleanElem_iff

/-- Univariate formal power series over a clean ring form a clean ring. -/
instance instIsCleanRing [Ring.IsCleanRing R] : Ring.IsCleanRing R⟦X⟧ :=
  MvPowerSeries.instIsCleanRing

/-- Over any associative unital ring `R`, `R⟦X⟧` is a clean ring iff `R` is a clean ring. -/
theorem isCleanRing_iff : Ring.IsCleanRing R⟦X⟧ ↔ Ring.IsCleanRing R :=
  MvPowerSeries.isCleanRing_iff
end CleanPowerSeries
end PowerSeries

/-! ### Concrete nontrivial separation witnesses -/

section Witnesses

/-- For every variable index type `σ`, `MvPowerSeries σ (ℚ × ℚ)` is a nontrivial clean ring that is
not a local ring. -/
theorem MvPowerSeries.isCleanRing_and_not_isLocalRing_rat_prod_rat (σ : Type*) :
    Nontrivial (MvPowerSeries σ (ℚ × ℚ)) ∧
      Ring.IsCleanRing (MvPowerSeries σ (ℚ × ℚ)) ∧
      ¬ IsLocalRing (MvPowerSeries σ (ℚ × ℚ)) :=
  ⟨inferInstance, inferInstance,
    by simp [IsLocalRing.not_isLocalRing_of_prod_of_nontrivial ℚ ℚ]⟩

/-- The integer `3 : ℤ` is not clean in `ℤ`, since `3` is not an exchange element. -/
theorem Ring.not_isCleanElem_three_int : ¬ Ring.IsCleanElem (3 : ℤ) :=
  fun h ↦ Int.not_isExchangeElem_three h.isExchangeElem

/-- The univariate formal power series ring `ℤ⟦X⟧` is not a clean ring. -/
theorem PowerSeries.not_isCleanRing_int : ¬ Ring.IsCleanRing ℤ⟦X⟧ :=
  PowerSeries.isCleanRing_iff.not.mpr Int.not_isCleanRing

/-- For any variable index type `σ`, `MvPowerSeries σ ℤ` is not a clean ring. -/
theorem MvPowerSeries.not_isCleanRing_int (σ : Type*) : ¬ Ring.IsCleanRing (MvPowerSeries σ ℤ) :=
  MvPowerSeries.isCleanRing_iff.not.mpr Int.not_isCleanRing
end Witnesses
