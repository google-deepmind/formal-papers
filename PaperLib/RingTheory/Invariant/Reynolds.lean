/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.Invariant.Basic

import TauCeti.RingTheory.GradedAlgebra.FiniteType

/-!
# Reynolds Operators, Eakin–Fogarty Noetherian Descent, and Hilbert's Graded Finiteness Theorem

Let $A \to B$ be a homomorphism of commutative (semi)rings and let $G$ be a finite group acting on a
commutative ring $B$ by $A$-algebra automorphisms. This module develops:

1. **Reynolds projections and retractions**: unital idempotent additive endomorphisms satisfying
   $\mathcal{R}(x\,\mathcal{R}(y)) = \mathcal{R}(x)\,\mathcal{R}(y)$, their subsemiring and
   subalgebra images, their bijection with $A$-linear retractions $E : B \to A$ ($E(1) = 1$), and
   `[Nontrivial]` witnesses on polynomial algebras.
2. **Normalized group-averaging Reynolds retractions**: unit transfer $\lvert G \rvert \in A^\times
   \iff \lvert G \rvert \in B^\times$, normalized averaging
   $\rho_{A, B, G}(b) = \lvert G \rvert^{-1} \sum_{g \in G} g \cdot b$, linear splitting, cyclic
   purity, and fixed-ring specializations.
3. **Eakin–Fogarty Noetherian descent and Hilbert's graded finiteness**: Noetherian descent along
   cyclically pure ring homomorphisms without finite-generation or integrality assumptions, and
   graded algebra finite generation from homogeneous $B$-linear retractions.

## Main declarations

* `AddMonoidHom.IsReynoldsProjection`, `AddMonoidHom.reynoldsRangeSubsemiring`,
  `LinearMap.reynoldsRangeSubalgebra`, `AddMonoidHom.IsReynoldsProjection.reynoldsRetraction`,
  `LinearMap.reynoldsProjection`, `LinearMap.reynoldsRetractionEquiv`,
  `Polynomial.constantTermEndo`, `Polynomial.isReynoldsProjection_constantTermEndo`,
  `Polynomial.not_isReynoldsProjection_truncDegOne`
* `Algebra.IsInvariant.isUnit_natCard_iff`, `Algebra.IsInvariant.isUnit_card_iff`,
  `MulSemiringAction.reynoldsRetraction`, `Algebra.IsInvariant.isLinearlySplit_of_isUnit_natCard`,
  `Algebra.IsInvariant.isCyclicallyPure_algebraMap_of_isUnit_natCard`,
  `FixedPoints.reynoldsSubring`, `FixedPoints.reynoldsSubalgebra`
* `RingHom.IsCyclicallyPure.isNoetherianRing`, `Algebra.IsLinearlySplit.isNoetherianRing`,
  `Algebra.IsPure.isNoetherianRing`, `Algebra.IsInvariant.isNoetherianRing_of_isUnit_natCard`,
  `FixedPoints.isNoetherianRing_subring`, `FixedPoints.isNoetherianRing_subalgebra`,
  `Subalgebra.fg_of_retraction_mem_grade`, `Subalgebra.finiteType_of_retraction_mem_grade`,
  `FixedPoints.fg_subalgebra_of_mem_grade`, `FixedPoints.finiteType_subalgebra_of_mem_grade`
-/

@[expose] public section

universe u v w

/-! ### Reynolds projections and Reynolds retractions -/

namespace AddMonoidHom

section Semiring

variable {B : Type u} [Semiring B]

/-- An additive endomorphism `R : B →+ B` on a semiring `B` is a *Reynolds projection* if `R 1 = 1`,
`R (R x) = R x`, and `R (x * R y) = R x * R y` for all `x, y : B`. -/
def IsReynoldsProjection (R : B →+ B) : Prop :=
  R 1 = 1 ∧ (∀ x : B, R (R x) = R x) ∧ ∀ x y : B, R (x * R y) = R x * R y

/-- Explicit unfolding of `AddMonoidHom.IsReynoldsProjection`. -/
theorem isReynoldsProjection_def (R : B →+ B) :
    R.IsReynoldsProjection =
      (R 1 = 1 ∧ (∀ x : B, R (R x) = R x) ∧ ∀ x y : B, R (x * R y) = R x * R y) := rfl

/-- Characterization of `AddMonoidHom.IsReynoldsProjection` by unitality, idempotence, and the right
Reynolds identity. -/
@[simp, grind =]
theorem isReynoldsProjection_iff {R : B →+ B} :
    R.IsReynoldsProjection ↔
      R 1 = 1 ∧ (∀ x : B, R (R x) = R x) ∧ ∀ x y : B, R (x * R y) = R x * R y := Iff.rfl

/-- Normalization on the multiplicative identity `R 1 = 1` for a Reynolds projection. -/
theorem IsReynoldsProjection.map_one {R : B →+ B} (hR : R.IsReynoldsProjection) : R 1 = 1 := hR.1

/-- Idempotence `R (R x) = R x` for a Reynolds projection. -/
theorem IsReynoldsProjection.idempotent {R : B →+ B} (hR : R.IsReynoldsProjection) (x : B) :
    R (R x) = R x := hR.2.1 x

/-- Right Reynolds identity `R (x * R y) = R x * R y` for a Reynolds projection. -/
theorem IsReynoldsProjection.map_mul_apply {R : B →+ B} (hR : R.IsReynoldsProjection) (x y : B) :
    R (x * R y) = R x * R y := hR.2.2 x y

variable (B) in
/-- The identity additive endomorphism on any semiring is a Reynolds projection. -/
theorem isReynoldsProjection_id : (AddMonoidHom.id B).IsReynoldsProjection :=
  ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A Reynolds projection fixes an element `u : B` if and only if `u` lies in `Set.range R`. -/
theorem IsReynoldsProjection.apply_eq_self_iff_mem_range {R : B →+ B} (hR : R.IsReynoldsProjection)
    {u : B} : R u = u ↔ u ∈ Set.range R :=
  ⟨fun hu ↦ ⟨u, hu⟩, fun ⟨x, hx⟩ ↦ hx ▸ hR.idempotent x⟩

/-- The range of a Reynolds projection on a semiring is closed under multiplication. -/
theorem IsReynoldsProjection.mul_mem_range {R : B →+ B} (hR : R.IsReynoldsProjection) {u v : B}
    (hu : u ∈ Set.range R) (hv : v ∈ Set.range R) : u * v ∈ Set.range R := by
  obtain ⟨x, rfl⟩ := hu; obtain ⟨y, rfl⟩ := hv
  exact ⟨R x * R y, by rw [hR.map_mul_apply, hR.idempotent]⟩

/-- The image subsemiring `im(R) ⊆ B` of a Reynolds projection `R : B →+ B` on a semiring `B`. -/
def reynoldsRangeSubsemiring (R : B →+ B) (hR : R.IsReynoldsProjection) : Subsemiring B where
  carrier := Set.range R
  mul_mem' := hR.mul_mem_range
  one_mem' := ⟨1, hR.map_one⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add R x y⟩
  zero_mem' := ⟨0, map_zero R⟩

/-- Underlying carrier of `AddMonoidHom.reynoldsRangeSubsemiring`. -/
theorem reynoldsRangeSubsemiring_def (R : B →+ B) (hR : R.IsReynoldsProjection) :
    (R.reynoldsRangeSubsemiring hR : Set B) = Set.range R := rfl

/-- Membership in `R.reynoldsRangeSubsemiring hR` coincides with membership in `Set.range R`. -/
@[simp, grind =]
theorem mem_reynoldsRangeSubsemiring_iff {R : B →+ B} (hR : R.IsReynoldsProjection) {x : B} :
    x ∈ R.reynoldsRangeSubsemiring hR ↔ x ∈ Set.range R := Iff.rfl

/-- An element belongs to `R.reynoldsRangeSubsemiring hR` if and only if it is fixed by `R`. -/
theorem mem_reynoldsRangeSubsemiring_iff_apply_eq {R : B →+ B} (hR : R.IsReynoldsProjection)
    {x : B} : x ∈ R.reynoldsRangeSubsemiring hR ↔ R x = x :=
  hR.apply_eq_self_iff_mem_range.symm

end Semiring

section CommSemiring

variable {B : Type u} [CommSemiring B]

namespace IsReynoldsProjection

/-- On a commutative semiring `B`, any Reynolds projection satisfies `R (R x * y) = R x * R y`. -/
theorem map_apply_mul {R : B →+ B} (hR : R.IsReynoldsProjection) (x y : B) :
    R (R x * y) = R x * R y := by rw [mul_comm (R x) y, hR.map_mul_apply, mul_comm]

/-- On a commutative semiring `B`, a Reynolds projection restricts in codomain to an
`R.reynoldsRangeSubsemiring hR`-linear retraction. -/
def reynoldsRetraction {R : B →+ B} (hR : R.IsReynoldsProjection) :
    B →ₗ[R.reynoldsRangeSubsemiring hR] R.reynoldsRangeSubsemiring hR where
  toFun b := ⟨R b, ⟨b, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add R x y)
  map_smul' a x := Subtype.ext <| by
    obtain ⟨y, hy⟩ :=
        a.property; change R ((a : B) * x) = (a : B) * R x; rw [← hy, hR.map_apply_mul]

/-- Explicit unfolding of `AddMonoidHom.IsReynoldsProjection.reynoldsRetraction`. -/
theorem reynoldsRetraction_def {R : B →+ B} (hR : R.IsReynoldsProjection) (b : B) :
    (hR.reynoldsRetraction b : B) = R b := rfl

/-- Underlying value of `hR.reynoldsRetraction b` in `B`. -/
@[simp, grind =]
theorem coe_reynoldsRetraction {R : B →+ B} (hR : R.IsReynoldsProjection) (b : B) :
    (hR.reynoldsRetraction b : B) = R b := rfl

/-- `hR.reynoldsRetraction` is a left inverse to the inclusion of `R.reynoldsRangeSubsemiring hR`.
-/
@[simp, grind =]
theorem reynoldsRetraction_algebraMap {R : B →+ B} (hR : R.IsReynoldsProjection)
    (a : R.reynoldsRangeSubsemiring hR) :
    hR.reynoldsRetraction (algebraMap (R.reynoldsRangeSubsemiring hR) B a) = a :=
  Subtype.ext ((mem_reynoldsRangeSubsemiring_iff_apply_eq hR).mp a.property)

/-- `hR.reynoldsRetraction` preserves `1`. -/
@[simp, grind =]
theorem reynoldsRetraction_one {R : B →+ B} (hR : R.IsReynoldsProjection) :
    hR.reynoldsRetraction 1 = 1 := Subtype.ext hR.map_one

/-- Every Reynolds projection `R : B →+ B` on a commutative semiring `B` exhibits `B` as linearly
split over `R.reynoldsRangeSubsemiring hR`. -/
theorem isLinearlySplit_reynoldsRangeSubsemiring {R : B →+ B} (hR : R.IsReynoldsProjection) :
    Algebra.IsLinearlySplit (R.reynoldsRangeSubsemiring hR) B :=
  .of_retraction_one hR.reynoldsRetraction hR.reynoldsRetraction_one

end IsReynoldsProjection

end CommSemiring

end AddMonoidHom

namespace LinearMap

section Algebra

variable {k : Type u} {A : Type v} {B : Type w}

/-- The image `k`-subalgebra `im(R) ⊆ B` of a `k`-linear Reynolds projection `R : B →ₗ[k] B`. -/
def reynoldsRangeSubalgebra [CommSemiring k] [Semiring B] [Algebra k B]
    (R : B →ₗ[k] B) (hR : R.toAddMonoidHom.IsReynoldsProjection) : Subalgebra k B where
  toSubsemiring := R.toAddMonoidHom.reynoldsRangeSubsemiring hR
  algebraMap_mem' r := ⟨algebraMap k B r, by
    change R (algebraMap k B r) = algebraMap k B r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show R 1 = 1 from hR.map_one]⟩

/-- Underlying carrier of `LinearMap.reynoldsRangeSubalgebra`. -/
theorem reynoldsRangeSubalgebra_def [CommSemiring k] [Semiring B] [Algebra k B]
    (R : B →ₗ[k] B) (hR : R.toAddMonoidHom.IsReynoldsProjection) :
    (R.reynoldsRangeSubalgebra hR : Set B) = Set.range R := rfl

/-- Membership in `R.reynoldsRangeSubalgebra hR` coincides with membership in `Set.range R`. -/
@[simp, grind =]
theorem mem_reynoldsRangeSubalgebra_iff [CommSemiring k] [Semiring B] [Algebra k B]
    {R : B →ₗ[k] B} (hR : R.toAddMonoidHom.IsReynoldsProjection) {x : B} :
    x ∈ R.reynoldsRangeSubalgebra hR ↔ x ∈ Set.range R := Iff.rfl

/-- Given `E : B →ₗ[A] A`, `E ∘ₗ Algebra.linearMap A B = LinearMap.id` holds iff `E 1 = 1`. -/
theorem comp_algebraLinearMap_eq_id_iff [CommSemiring A] [Semiring B] [Algebra A B]
    (E : B →ₗ[A] A) : E.comp (Algebra.linearMap A B) = LinearMap.id ↔ E 1 = 1 := by
  refine ⟨fun h ↦ by simpa using DFunLike.congr_fun h 1, fun h1 ↦ LinearMap.ext fun a ↦ ?_⟩
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_coe, id_eq,
    Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]

/-- Characterization of `∀ a, E (algebraMap A B a) = a` by `E 1 = 1` for `E : B →ₗ[A] A`. -/
theorem forall_algebraMap_eq_iff_apply_one_eq_one [CommSemiring A] [Semiring B] [Algebra A B]
    (E : B →ₗ[A] A) : (∀ a : A, E (algebraMap A B a) = a) ↔ E 1 = 1 := by
  rw [← comp_algebraLinearMap_eq_id_iff, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_coe, id_eq]

/-- The *associated Reynolds projection* `R_E := ι_{A, B} ∘ E : B →ₗ[A] B` of `E : B →ₗ[A] A`. -/
def reynoldsProjection [CommSemiring A] [Semiring B] [Algebra A B] (E : B →ₗ[A] A) : B →ₗ[A] B :=
  (Algebra.linearMap A B).comp E

/-- Explicit unfolding of `LinearMap.reynoldsProjection`. -/
theorem reynoldsProjection_def [CommSemiring A] [Semiring B] [Algebra A B] (E : B →ₗ[A] A) :
    E.reynoldsProjection = (Algebra.linearMap A B).comp E := rfl

/-- Evaluation of `LinearMap.reynoldsProjection` at `b : B`. -/
@[simp, grind =]
theorem reynoldsProjection_apply [CommSemiring A] [Semiring B] [Algebra A B]
    (E : B →ₗ[A] A) (b : B) : E.reynoldsProjection b = algebraMap A B (E b) := rfl

/-- For any `A`-linear retraction `E : B →ₗ[A] A` (`E 1 = 1`) on a commutative `A`-algebra `B`,
`E.reynoldsProjection : B →ₗ[A] B` is a Reynolds projection. -/
theorem isReynoldsProjection_reynoldsProjection [CommSemiring A] [CommSemiring B] [Algebra A B]
    (E : B →ₗ[A] A) (hE : E 1 = 1) :
    E.reynoldsProjection.toAddMonoidHom.IsReynoldsProjection := by
  have halg := (forall_algebraMap_eq_iff_apply_one_eq_one E).mpr hE
  refine ⟨by change algebraMap A B (E 1) = 1; rw [hE, map_one], fun x ↦ ?_, fun x y ↦ ?_⟩
  · change algebraMap A B (E (algebraMap A B (E x))) = algebraMap A B (E x); rw [halg]
  · change algebraMap A B (E (x * algebraMap A B (E y))) =
      algebraMap A B (E x) * algebraMap A B (E y)
    rw [mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, mul_comm]

/-- For any `A`-linear retraction `E : B →ₗ[A] A` (`E 1 = 1`), the range of `E.reynoldsProjection`
equals `Set.range (algebraMap A B)`. -/
theorem range_reynoldsProjection [CommSemiring A] [Semiring B] [Algebra A B]
    (E : B →ₗ[A] A) (hE : E 1 = 1) :
    Set.range E.reynoldsProjection = Set.range (algebraMap A B) := by
  have halg := (forall_algebraMap_eq_iff_apply_one_eq_one E).mpr hE
  ext b; refine ⟨fun ⟨x, hx⟩ ↦ ⟨E x, hx⟩, fun ⟨a, ha⟩ ↦ ⟨algebraMap A B a, ?_⟩⟩
  rw [reynoldsProjection_apply, halg, ha]

private lemma apply_ofInjective_codRestrict [CommSemiring A] [CommSemiring B] [Algebra A B]
    [FaithfulSMul A B] (R : B →ₗ[A] B)
    (hmem : ∀ x : B, R x ∈ LinearMap.range (Algebra.linearMap A B)) (b : B) :
    algebraMap A B
      (((LinearEquiv.ofInjective (Algebra.linearMap A B)
        (FaithfulSMul.algebraMap_injective A B)).symm.toLinearMap.comp
          (R.codRestrict _ hmem)) b) = R b := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← Algebra.linearMap_apply,
    ← LinearEquiv.ofInjective_apply (h := FaithfulSMul.algebraMap_injective A B),
    LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply]

/-- When `FaithfulSMul A B` holds on a commutative `A`-algebra `B`, `A`-linear retractions
`{E : B →ₗ[A] A // E 1 = 1}` correspond bijectively via `reynoldsProjection` to `A`-linear Reynolds
projections onto `Set.range (algebraMap A B)`. -/
noncomputable def reynoldsRetractionEquiv [CommSemiring A] [CommSemiring B] [Algebra A B]
    [FaithfulSMul A B] :
    {E : B →ₗ[A] A // E 1 = 1} ≃
      {R : B →ₗ[A] B // R.toAddMonoidHom.IsReynoldsProjection ∧
        Set.range R = Set.range (algebraMap A B)} where
  toFun E := ⟨E.val.reynoldsProjection, isReynoldsProjection_reynoldsProjection E.val E.property,
    range_reynoldsProjection E.val E.property⟩
  invFun R :=
    let e := LinearEquiv.ofInjective (Algebra.linearMap A B) (FaithfulSMul.algebraMap_injective A B)
    ⟨e.symm.toLinearMap.comp (R.val.codRestrict (LinearMap.range (Algebra.linearMap A B)) fun b ↦
       LinearMap.mem_range.mpr (R.property.2.le ⟨b, rfl⟩)),
     FaithfulSMul.algebraMap_injective A B <| by
       rw [apply_ofInjective_codRestrict, map_one (algebraMap A B)]; exact R.property.1.map_one⟩
  left_inv E := by
    ext b; apply FaithfulSMul.algebraMap_injective A B
    exact apply_ofInjective_codRestrict E.val.reynoldsProjection _ b
  right_inv R := by ext b; exact apply_ofInjective_codRestrict R.val _ b

/-- Evaluation of the forward map of `LinearMap.reynoldsRetractionEquiv`. -/
@[simp, grind =]
theorem coe_reynoldsRetractionEquiv_apply [CommSemiring A] [CommSemiring B] [Algebra A B]
    [FaithfulSMul A B] (E : {E : B →ₗ[A] A // E 1 = 1}) (b : B) :
    (reynoldsRetractionEquiv E).val b = algebraMap A B (E.val b) := reynoldsProjection_apply E.val b

/-- Evaluation of `algebraMap A B` composed with the inverse of `LinearMap.reynoldsRetractionEquiv`.
-/
@[simp, grind =]
theorem algebraMap_reynoldsRetractionEquiv_symm_apply [CommSemiring A] [CommSemiring B]
    [Algebra A B] [FaithfulSMul A B]
    (R : {R : B →ₗ[A] B // R.toAddMonoidHom.IsReynoldsProjection ∧
      Set.range R = Set.range (algebraMap A B)}) (b : B) :
    algebraMap A B ((reynoldsRetractionEquiv.symm R).val b) = R.val b := by
  simpa only [coe_reynoldsRetractionEquiv_apply] using
    DFunLike.congr_fun (congrArg Subtype.val (reynoldsRetractionEquiv.apply_symm_apply R)) b

end Algebra

end LinearMap

/-! ### Positive and negative Reynolds projection witnesses on `[Nontrivial]` carriers -/

namespace Polynomial

open scoped Polynomial

/-- The constant-term endomorphism `f ↦ C (f.coeff 0)` on `R[X]`. -/
noncomputable def constantTermEndo (R : Type u) [CommSemiring R] : R[X] →ₗ[R] R[X] :=
  (Polynomial.lcoeff R 0).reynoldsProjection

/-- Explicit unfolding of `Polynomial.constantTermEndo`. -/
theorem constantTermEndo_def (R : Type u) [CommSemiring R] :
    constantTermEndo R = (Polynomial.lcoeff R 0).reynoldsProjection := rfl

/-- Evaluation of `Polynomial.constantTermEndo` on a polynomial `p : R[X]`. -/
@[simp, grind =]
theorem constantTermEndo_apply {R : Type u} [CommSemiring R] (p : R[X]) :
    constantTermEndo R p = C (p.coeff 0) := rfl

/-- Positive witness on `[Nontrivial]` carriers (such as `ℚ[X]`): `Polynomial.constantTermEndo R` is
a Reynolds projection with range `Set.range C`. -/
theorem isReynoldsProjection_constantTermEndo (R : Type u) [CommSemiring R] :
    (constantTermEndo R).toAddMonoidHom.IsReynoldsProjection :=
  LinearMap.isReynoldsProjection_reynoldsProjection (Polynomial.lcoeff R 0)
    (by simp only [lcoeff_apply, AddMonoidAlgebra.coeff_one_zero])

/-- Negative witness on any `[Nontrivial]` commutative semiring `R`: the `R`-linear degree-`≤ 1`
truncation `p ↦ C (p.coeff 0) + X * C (p.coeff 1)` on `R[X]` is idempotent and fixes `1`, yet is
not a Reynolds projection since `X * X` truncates to `0 ≠ X * X`. -/
theorem not_isReynoldsProjection_truncDegOne (R : Type u) [CommSemiring R] [Nontrivial R] :
    ¬ ((constantTermEndo R +
        (LinearMap.mulLeft R (X : R[X])).comp
          (Polynomial.lcoeff R 1).reynoldsProjection).toAddMonoidHom).IsReynoldsProjection := by
  intro hR
  let P : R[X] →ₗ[R] R[X] :=
    constantTermEndo R + (LinearMap.mulLeft R (X : R[X])).comp (lcoeff R 1).reynoldsProjection
  have hPX : P X = X := by simp [P, LinearMap.reynoldsProjection_apply]
  have hmul := hR.map_mul_apply X X
  change P (X * P X) = P X * P X at hmul; rw [hPX, ← sq] at hmul
  have h0 : (X ^ 2 : R[X]).coeff 0 = 0 := by rw [coeff_X_pow]; simp
  have h1 : (X ^ 2 : R[X]).coeff 1 = 0 := by rw [coeff_X_pow]; simp
  have hPXX : P (X ^ 2) = 0 := by simp [P, LinearMap.reynoldsProjection_apply, h0, h1]
  rw [hPXX] at hmul; have hc2 := congrArg (fun q : R[X] ↦ q.coeff 2) hmul
  rw [coeff_zero, coeff_X_pow_self] at hc2; exact zero_ne_one hc2

end Polynomial

/-! ### Normalized group-averaging Reynolds retractions -/

section GroupAveraging

namespace Algebra.IsInvariant

/-- Along an injective invariant extension `A → B` of commutative rings under a group `G`,
`Nat.card G` maps to a unit in `A` if and only if it maps to a unit in `B`. -/
theorem isUnit_natCard_iff {A : Type u} {B : Type v} (G : Type w) [CommRing A] [CommRing B]
    [Algebra A B] [Group G] [MulSemiringAction G B] [Algebra.IsInvariant A B G]
    [FaithfulSMul A B] : IsUnit (Nat.card G : A) ↔ IsUnit (Nat.card G : B) := by
  refine ⟨fun h ↦ by simpa only [map_natCast] using h.map (algebraMap A B), fun ⟨u, hu⟩ ↦ ?_⟩
  have hu_inv (g : G) : g • ((u⁻¹ : Bˣ) : B) = ((u⁻¹ : Bˣ) : B) := by
    apply (Units.mul_right_inj u).mp
    have hgu : g • (u : B) = (u : B) := by
      rw [hu]; exact map_natCast (MulSemiringAction.toRingHom G B g) (Nat.card G)
    calc (u : B) * (g • ((u⁻¹ : Bˣ) : B)) = g • ((u : B) * ((u⁻¹ : Bˣ) : B)) := by
          rw [smul_mul', hgu]
      _ = 1 := by rw [Units.mul_inv, smul_one]
      _ = (u : B) * ((u⁻¹ : Bˣ) : B) := (Units.mul_inv u).symm
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) ((u⁻¹ : Bˣ) : B) hu_inv
  refine IsUnit.of_mul_eq_one a (FaithfulSMul.algebraMap_injective A B ?_)
  rw [map_mul, map_natCast, ha, ← hu, Units.mul_inv, map_one]

/-- `Fintype.card` version of `Algebra.IsInvariant.isUnit_natCard_iff`. -/
theorem isUnit_card_iff {A : Type u} {B : Type v} (G : Type w) [CommRing A] [CommRing B]
    [Algebra A B] [Group G] [Fintype G] [MulSemiringAction G B] [Algebra.IsInvariant A B G]
    [FaithfulSMul A B] : IsUnit (Fintype.card G : A) ↔ IsUnit (Fintype.card G : B) := by
  simpa only [Nat.card_eq_fintype_card] using isUnit_natCard_iff (A := A) (B := B) G

end Algebra.IsInvariant

namespace MulSemiringAction

variable {A : Type u} {B : Type v} {G : Type w} [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  [FaithfulSMul A B]

/-- The *group-averaging Reynolds retraction* `ρ_{A, B, G} : B →ₗ[A] A` for a finite group `G`
acting on `B` by `A`-algebra automorphisms over an injective invariant base `A` with
`IsUnit (Nat.card G : B)`. -/
noncomputable def reynoldsRetraction (hG : IsUnit (Nat.card G : B)) : B →ₗ[A] A :=
  let _ : Fintype G := Fintype.ofFinite G
  ((((Algebra.IsInvariant.isUnit_natCard_iff (A := A) (B := B) G).mpr hG).unit⁻¹ : Aˣ) : A) •
    TauCeti.MulSemiringAction.traceCoord G (1 : B)

/-- Explicit unfolding of `MulSemiringAction.reynoldsRetraction`. -/
theorem reynoldsRetraction_def (hG : IsUnit (Nat.card G : B)) :
    let _ : Fintype G := Fintype.ofFinite G
    reynoldsRetraction (A := A) hG =
      ((((Algebra.IsInvariant.isUnit_natCard_iff (A := A) (B := B) G).mpr hG).unit⁻¹ : Aˣ) : A) •
        TauCeti.MulSemiringAction.traceCoord G (1 : B) := rfl

/-- Applying `algebraMap A B` to `MulSemiringAction.reynoldsRetraction hG b` computes the
normalized orbit average `|G|⁻¹ * ∑ g : G, g • b` in `B`. -/
theorem algebraMap_reynoldsRetraction (hG : IsUnit (Nat.card G : B)) (b : B) :
    let _ : Fintype G := Fintype.ofFinite G
    algebraMap A B (reynoldsRetraction (A := A) hG b) =
      ((hG.unit⁻¹ : Bˣ) : B) * ∑ g : G, g • b := by
  let _ : Fintype G := Fintype.ofFinite G
  let huA := (Algebra.IsInvariant.isUnit_natCard_iff (A := A) (B := B) G).mpr hG
  have hmap_inv : algebraMap A B ((huA.unit⁻¹ : Aˣ) : A) = ((hG.unit⁻¹ : Bˣ) : B) := by
    apply (Units.mul_right_inj hG.unit).mp
    have hspec : algebraMap A B (huA.unit : A) = (Nat.card G : B) := by
      rw [IsUnit.unit_spec, map_natCast]
    rw [Units.mul_inv, IsUnit.unit_spec, ← hspec, ← map_mul, Units.mul_inv, map_one]
  rw [reynoldsRetraction_def, LinearMap.smul_apply, smul_eq_mul, map_mul, hmap_inv,
    TauCeti.MulSemiringAction.algebraMap_traceCoord]
  simp only [one_mul]

/-- Uniqueness of the group-averaging Reynolds retraction via its image in `B`. -/
theorem eq_reynoldsRetraction_of_algebraMap_eq (hG : IsUnit (Nat.card G : B)) {f : B → A}
    (hf : let _ : Fintype G := Fintype.ofFinite G
      ∀ b : B, algebraMap A B (f b) = ((hG.unit⁻¹ : Bˣ) : B) * ∑ g : G, g • b) (b : B) :
    f b = reynoldsRetraction (A := A) hG b := by
  let _ : Fintype G := Fintype.ofFinite G
  exact FaithfulSMul.algebraMap_injective A B
    ((hf b).trans (algebraMap_reynoldsRetraction hG b).symm)

/-- The group-averaging Reynolds retraction fixes every element of the invariant base `A`. -/
@[simp, grind =]
theorem reynoldsRetraction_algebraMap (hG : IsUnit (Nat.card G : B)) (a : A) :
    reynoldsRetraction (A := A) hG (algebraMap A B a) = a := by
  let _ : Fintype G := Fintype.ofFinite G
  apply FaithfulSMul.algebraMap_injective A B; rw [algebraMap_reynoldsRetraction]
  have hfix (g : G) : g • algebraMap A B a = algebraMap A B a := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    ← mul_assoc]
  have hinv : ((hG.unit⁻¹ : Bˣ) : B) * (Nat.card G : B) = 1 := by
    simpa only [IsUnit.unit_spec] using Units.inv_mul hG.unit
  rw [hinv, one_mul]

/-- The group-averaging Reynolds retraction preserves `1`. -/
@[simp, grind =]
theorem reynoldsRetraction_one (hG : IsUnit (Nat.card G : B)) :
    reynoldsRetraction (A := A) hG 1 = 1 := by
  simpa only [map_one] using reynoldsRetraction_algebraMap (A := A) hG 1

/-- The group-averaging Reynolds retraction is invariant under the action of `G`. -/
@[simp, grind =]
theorem reynoldsRetraction_smul_group (hG : IsUnit (Nat.card G : B)) (g : G) (b : B) :
    reynoldsRetraction (A := A) hG (g • b) = reynoldsRetraction (A := A) hG b := by
  let _ : Fintype G := Fintype.ofFinite G
  apply FaithfulSMul.algebraMap_injective A B
  rw [algebraMap_reynoldsRetraction, algebraMap_reynoldsRetraction]
  congr 1; simp_rw [← mul_smul]; exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl

end MulSemiringAction

namespace Algebra.IsInvariant

variable (A : Type u) {B : Type v} (G : Type w) [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  [FaithfulSMul A B]

/-- Every injective finite-group invariant extension `A → B` with `IsUnit (Nat.card G : B)` is
`A`-linearly split via the group-averaging Reynolds retraction. -/
theorem isLinearlySplit_of_isUnit_natCard (hG : IsUnit (Nat.card G : B)) :
    Algebra.IsLinearlySplit A B :=
  .of_retraction_one (MulSemiringAction.reynoldsRetraction (A := A) (G := G) hG)
    (MulSemiringAction.reynoldsRetraction_one (A := A) (G := G) hG)

/-- Every injective finite-group invariant extension `A → B` with `IsUnit (Nat.card G : B)` has
cyclically pure structure homomorphism `algebraMap A B`. -/
theorem isCyclicallyPure_algebraMap_of_isUnit_natCard (hG : IsUnit (Nat.card G : B)) :
    (algebraMap A B).IsCyclicallyPure :=
  have := isLinearlySplit_of_isUnit_natCard A G hG
  Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap A B

end Algebra.IsInvariant

namespace FixedPoints

/-- `G` commutes with scalar multiplication by `FixedPoints.subring B G` on `B`. -/
instance instSMulCommClassSubring {B : Type u} {G : Type v} [CommRing B] [Group G]
    [MulSemiringAction G B] : SMulCommClass G (FixedPoints.subring B G) B where
  smul_comm g a b := by change g • ((a : B) * b) = (a : B) * (g • b); rw [smul_mul', a.property g]

/-- `G` commutes with scalar multiplication by `FixedPoints.subalgebra R B G` on `B`. -/
instance instSMulCommClassSubalgebra {R : Type u} {B : Type v} {G : Type w} [CommSemiring R]
    [CommRing B] [Algebra R B] [Group G] [MulSemiringAction G B] [SMulCommClass G R B] :
    SMulCommClass G (FixedPoints.subalgebra R B G) B where
  smul_comm g a b := by
    change g • ((a : B) * b) = (a : B) * (g • b)
    rw [smul_mul', FixedPoints.mem_subalgebra.mp a.property g]

section Subring

variable {B : Type u} (G : Type v) [CommRing B] [Group G] [MulSemiringAction G B]

/-- Canonical group-averaging Reynolds retraction onto `FixedPoints.subring B G`. -/
noncomputable def reynoldsSubring [Finite G] (hG : IsUnit (Nat.card G : B)) :
    B →ₗ[FixedPoints.subring B G] FixedPoints.subring B G :=
  MulSemiringAction.reynoldsRetraction (A := FixedPoints.subring B G) (G := G) hG

/-- Explicit unfolding of `FixedPoints.reynoldsSubring`. -/
theorem reynoldsSubring_def [Finite G] (hG : IsUnit (Nat.card G : B)) :
    reynoldsSubring G hG =
      MulSemiringAction.reynoldsRetraction (A := FixedPoints.subring B G) (G := G) hG := rfl

/-- Underlying value of `FixedPoints.reynoldsSubring G hG b` in `B` as a normalized orbit sum. -/
theorem coe_reynoldsSubring [Finite G] (hG : IsUnit (Nat.card G : B)) (b : B) :
    let _ : Fintype G := Fintype.ofFinite G
    (reynoldsSubring G hG b : B) = ((hG.unit⁻¹ : Bˣ) : B) * ∑ g : G, g • b :=
  MulSemiringAction.algebraMap_reynoldsRetraction (A := FixedPoints.subring B G) hG b

/-- Underlying value of `FixedPoints.reynoldsSubring G hG b` in `B` using an explicit `Fintype G`.
-/
@[simp, grind =]
theorem coe_reynoldsSubring_of_fintype [Fintype G] (hG : IsUnit (Nat.card G : B)) (b : B) :
    (reynoldsSubring G hG b : B) = ((hG.unit⁻¹ : Bˣ) : B) * ∑ g : G, g • b := by
  rw [coe_reynoldsSubring G hG b]; congr 1
  exact congrArg (fun i : Fintype G ↦ @Finset.sum G B _ (@Finset.univ G i) (· • b))
    (Subsingleton.elim _ _)

/-- `FixedPoints.reynoldsSubring` fixes every element of `FixedPoints.subring B G`. -/
@[simp, grind =]
theorem reynoldsSubring_coe [Finite G] (hG : IsUnit (Nat.card G : B))
    (a : FixedPoints.subring B G) : reynoldsSubring G hG a = a :=
  MulSemiringAction.reynoldsRetraction_algebraMap (A := FixedPoints.subring B G) hG a

/-- `FixedPoints.reynoldsSubring` preserves `1`. -/
@[simp, grind =]
theorem reynoldsSubring_one [Finite G] (hG : IsUnit (Nat.card G : B)) :
    reynoldsSubring G hG 1 = 1 := reynoldsSubring_coe G hG 1

/-- `FixedPoints.reynoldsSubring` is invariant under the action of `G`. -/
@[simp, grind =]
theorem reynoldsSubring_smul_group [Finite G] (hG : IsUnit (Nat.card G : B)) (g : G) (b : B) :
    reynoldsSubring G hG (g • b) = reynoldsSubring G hG b :=
  MulSemiringAction.reynoldsRetraction_smul_group (A := FixedPoints.subring B G) hG g b

end Subring

section Subalgebra

variable (R : Type u) {B : Type v} (G : Type w) [CommRing R] [CommRing B] [Algebra R B]
  [Group G] [MulSemiringAction G B] [SMulCommClass G R B]

/-- Canonical group-averaging Reynolds retraction onto `FixedPoints.subalgebra R B G`. -/
noncomputable def reynoldsSubalgebra [Finite G] (hG : IsUnit (Nat.card G : B)) :
    B →ₗ[FixedPoints.subalgebra R B G] FixedPoints.subalgebra R B G :=
  MulSemiringAction.reynoldsRetraction (A := FixedPoints.subalgebra R B G) (G := G) hG

/-- Explicit unfolding of `FixedPoints.reynoldsSubalgebra`. -/
theorem reynoldsSubalgebra_def [Finite G] (hG : IsUnit (Nat.card G : B)) :
    reynoldsSubalgebra R G hG =
      MulSemiringAction.reynoldsRetraction (A := FixedPoints.subalgebra R B G) (G := G) hG := rfl

/-- Underlying value of `FixedPoints.reynoldsSubalgebra R G hG b` in `B` as a normalized orbit sum.
-/
theorem coe_reynoldsSubalgebra [Finite G] (hG : IsUnit (Nat.card G : B)) (b : B) :
    let _ : Fintype G := Fintype.ofFinite G
    (reynoldsSubalgebra R G hG b : B) = ((hG.unit⁻¹ : Bˣ) : B) * ∑ g : G, g • b :=
  MulSemiringAction.algebraMap_reynoldsRetraction (A := FixedPoints.subalgebra R B G) hG b

/-- Underlying value of `FixedPoints.reynoldsSubalgebra R G hG b` in `B` using an explicit
`Fintype G`. -/
@[simp, grind =]
theorem coe_reynoldsSubalgebra_of_fintype [Fintype G] (hG : IsUnit (Nat.card G : B)) (b : B) :
    (reynoldsSubalgebra R G hG b : B) = ((hG.unit⁻¹ : Bˣ) : B) * ∑ g : G, g • b := by
  rw [coe_reynoldsSubalgebra R G hG b]; congr 1
  exact congrArg (fun i : Fintype G ↦ @Finset.sum G B _ (@Finset.univ G i) (· • b))
    (Subsingleton.elim _ _)

/-- `FixedPoints.reynoldsSubalgebra` fixes every element of `FixedPoints.subalgebra R B G`. -/
@[simp, grind =]
theorem reynoldsSubalgebra_coe [Finite G] (hG : IsUnit (Nat.card G : B))
    (a : FixedPoints.subalgebra R B G) : reynoldsSubalgebra R G hG a = a :=
  MulSemiringAction.reynoldsRetraction_algebraMap (A := FixedPoints.subalgebra R B G) hG a

/-- `FixedPoints.reynoldsSubalgebra` preserves `1`. -/
@[simp, grind =]
theorem reynoldsSubalgebra_one [Finite G] (hG : IsUnit (Nat.card G : B)) :
    reynoldsSubalgebra R G hG 1 = 1 := reynoldsSubalgebra_coe R G hG 1

/-- `FixedPoints.reynoldsSubalgebra` is invariant under the action of `G`. -/
@[simp, grind =]
theorem reynoldsSubalgebra_smul_group [Finite G] (hG : IsUnit (Nat.card G : B)) (g : G) (b : B) :
    reynoldsSubalgebra R G hG (g • b) = reynoldsSubalgebra R G hG b :=
  MulSemiringAction.reynoldsRetraction_smul_group (A := FixedPoints.subalgebra R B G) hG g b

end Subalgebra

end FixedPoints

end GroupAveraging

/-! ### Cyclically pure Noetherian descent and Hilbert's graded finiteness theorem -/

section NoetherianAndHilbert

/-- **Eakin–Fogarty / Reynolds Noetherian descent along cyclically pure homomorphisms.** If
`f : A →+* B` is cyclically pure and `B` is Noetherian, then `A` is Noetherian—with *no*
finite-generation or integrality hypothesis on `f`. -/
theorem RingHom.IsCyclicallyPure.isNoetherianRing {A : Type u} {B : Type v}
    [CommSemiring A] [CommSemiring B] [IsNoetherianRing B] {f : A →+* B} (hf : f.IsCyclicallyPure) :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]; intro I
  let J : ℕ →o Ideal B :=
    ⟨fun n ↦ Ideal.map f (I n), fun _ _ hmn ↦ Ideal.map_mono (I.monotone hmn)⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian B B)) J
  refine ⟨N, fun n hn ↦ ?_⟩
  have hB : Ideal.map f (I N) = Ideal.map f (I n) := hN n hn
  rw [← hf.comap_map_eq (I N), ← hf.comap_map_eq (I n), hB]

/-- Every `A`-linearly split commutative `A`-algebra `B` that is a Noetherian semiring forces `A`
to be Noetherian, without any finite-generation or integrality hypothesis. -/
theorem Algebra.IsLinearlySplit.isNoetherianRing {A : Type u} (B : Type v)
    [CommSemiring A] [CommSemiring B] [IsNoetherianRing B] [Algebra A B]
    [Algebra.IsLinearlySplit A B] :
    IsNoetherianRing A :=
  (Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap A B).isNoetherianRing

/-- Every universally module-injective (pure) commutative `A`-algebra `B` that is a Noetherian ring
forces `A` to be Noetherian (unifying Reynolds splitting and faithfully flat descent). -/
theorem Algebra.IsPure.isNoetherianRing {A : Type u} (B : Type v)
    [CommRing A] [CommRing B] [IsNoetherianRing B] [Algebra A B] [Algebra.IsPure A B] :
    IsNoetherianRing A :=
  (Algebra.IsPure.isCyclicallyPure_algebraMap A B).isNoetherianRing

/-- Along an injective finite-group invariant extension `A → B` of a Noetherian ring `B` with
`IsUnit (Nat.card G : B)`, the invariant base `A` is Noetherian. -/
theorem Algebra.IsInvariant.isNoetherianRing_of_isUnit_natCard (A : Type u) {B : Type v}
    (G : Type w) [CommRing A] [CommRing B] [IsNoetherianRing B] [Algebra A B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G] [FaithfulSMul A B]
    (hG : IsUnit (Nat.card G : B)) : IsNoetherianRing A :=
  (Algebra.IsInvariant.isCyclicallyPure_algebraMap_of_isUnit_natCard A G hG).isNoetherianRing

/-- For any finite group `G` acting on a Noetherian commutative ring `B` with
`IsUnit (Nat.card G : B)`, `FixedPoints.subring B G` is Noetherian. -/
theorem FixedPoints.isNoetherianRing_subring {B : Type u} (G : Type v) [CommRing B]
    [IsNoetherianRing B] [Group G] [Finite G] [MulSemiringAction G B]
    (hG : IsUnit (Nat.card G : B)) : IsNoetherianRing (FixedPoints.subring B G) :=
  Algebra.IsInvariant.isNoetherianRing_of_isUnit_natCard (FixedPoints.subring B G) G hG

/-- For any finite group `G` acting by `R`-algebra automorphisms on a Noetherian commutative
`R`-algebra `B` with `IsUnit (Nat.card G : B)`, `FixedPoints.subalgebra R B G` is Noetherian
(without assuming `R` is Noetherian or `B` is finitely generated over `R`). -/
theorem FixedPoints.isNoetherianRing_subalgebra (R : Type u) {B : Type v} (G : Type w)
    [CommSemiring R] [CommRing B] [IsNoetherianRing B] [Algebra R B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G R B] (hG : IsUnit (Nat.card G : B)) :
    IsNoetherianRing (FixedPoints.subalgebra R B G) := by
  have : IsNoetherianRing (FixedPoints.subring B G) := FixedPoints.isNoetherianRing_subring G hG
  exact isNoetherianRing_of_ringEquiv (FixedPoints.subring B G)
    { toFun := fun x ↦ ⟨x.val, FixedPoints.mem_subalgebra.mpr x.property⟩
      invFun := fun x ↦ ⟨x.val, FixedPoints.mem_subalgebra.mp x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

section HilbertGraded

open DirectSum

/-- **Hilbert's graded finiteness theorem via Reynolds retractions.** Let `S = ⨁_{n : ℕ} 𝒜 n` be a
Noetherian `ℕ`-graded commutative `k`-algebra whose degree-zero component lies in `⊥`, and let `B`
be a `k`-subalgebra of `S`. If `E : S →ₗ[B] B` is a `B`-linear retraction (`∀ b : B, E b = b`)
preserving every homogeneous component `𝒜 n`, then `B` is finitely generated over `k` (`B.FG`). -/
theorem Subalgebra.fg_of_retraction_mem_grade {k : Type u} {S : Type v}
    [CommSemiring k] [CommSemiring S] [Algebra k S] [IsNoetherianRing S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
    (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S)) (B : Subalgebra k S)
    (E : S →ₗ[B] B) (hE_id : ∀ b : B, E b = b)
    (hE_homog : ∀ n (s : S), s ∈ 𝒜 n → (E s : S) ∈ 𝒜 n) : B.FG := by
  refine Subalgebra.fg_of_decompose_mem_of_comap_map_le 𝒜 h𝒜 B ?_ fun J ↦
    ((RingHom.IsCyclicallyPure.of_linearMap_retraction E (hE_id 1)).comap_map_eq J).le
  intro x hx n; classical
  have hx_sum : x = ∑ i ∈ (decompose 𝒜 x).support, (decompose 𝒜 x i : S) :=
    (sum_support_decompose 𝒜 x).symm
  have hE_sum : x = ∑ i ∈ (decompose 𝒜 x).support, (E (decompose 𝒜 x i : S) : S) := by
    calc
      x = (E x : S) := (congrArg Subtype.val (hE_id ⟨x, hx⟩)).symm
      _ = ((∑ i ∈ (decompose 𝒜 x).support, E (decompose 𝒜 x i : S) : B) : S) := by
        rw [← map_sum, ← hx_sum]
      _ = ∑ i ∈ (decompose 𝒜 x).support, (E (decompose 𝒜 x i : S) : S) := map_sum B.val _ _
  have hproj := congrArg (GradedAlgebra.proj 𝒜 n) hE_sum
  rw [map_sum, GradedAlgebra.proj_apply] at hproj
  by_cases hn : n ∈ (decompose 𝒜 x).support
  · rw [Finset.sum_eq_single n] at hproj
    · rw [GradedAlgebra.proj_apply,
        decompose_of_mem_same 𝒜 (hE_homog n _ (SetLike.coe_mem _))] at hproj
      rw [hproj]; exact (E _).property
    · intro j _ hjn; rw [GradedAlgebra.proj_apply]
      exact decompose_of_mem_ne 𝒜 (hE_homog j _ (SetLike.coe_mem _)) hjn
    · intro hn'; exact absurd hn hn'
  · rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero]; exact B.zero_mem

/-- `Algebra.FiniteType` version of `Subalgebra.fg_of_retraction_mem_grade`. -/
theorem Subalgebra.finiteType_of_retraction_mem_grade {k : Type u} {S : Type v}
    [CommSemiring k] [CommSemiring S] [Algebra k S] [IsNoetherianRing S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
    (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S)) (B : Subalgebra k S)
    (E : S →ₗ[B] B) (hE_id : ∀ b : B, E b = b)
    (hE_homog : ∀ n (s : S), s ∈ 𝒜 n → (E s : S) ∈ 𝒜 n) : Algebra.FiniteType k B :=
  (Subalgebra.fg_iff_finiteType B).mp
    (Subalgebra.fg_of_retraction_mem_grade 𝒜 h𝒜 B E hE_id hE_homog)

private lemma inv_mem_grade_zero_of_mem_grade_zero {k : Type u} {S : Type v}
    [CommSemiring k] [CommSemiring S] [Algebra k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
    (u : Sˣ) (hu : (u : S) ∈ 𝒜 0) : ((u⁻¹ : Sˣ) : S) ∈ 𝒜 0 := by
  classical
  have hmul_mem (j : ℕ) : (u : S) * (decompose 𝒜 ((u⁻¹ : Sˣ) : S) j : S) ∈ 𝒜 j := by
    simpa only [zero_add] using
      SetLike.GradedMul.mul_mem hu (SetLike.coe_mem (decompose 𝒜 ((u⁻¹ : Sˣ) : S) j))
  have hcomp_zero (n : ℕ) (hn : n ≠ 0) : (decompose 𝒜 ((u⁻¹ : Sˣ) : S) n : S) = 0 := by
    apply (Units.mul_right_inj u).mp; rw [mul_zero]
    have hproj := congrArg (GradedAlgebra.proj 𝒜 n) (Units.mul_inv u)
    have h1 : GradedAlgebra.proj 𝒜 n (1 : S) = 0 := by
      rw [GradedAlgebra.proj_apply]
      exact decompose_of_mem_ne 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)) hn.symm
    have hlhs : GradedAlgebra.proj 𝒜 n ((u : S) * ((u⁻¹ : Sˣ) : S)) =
        (u : S) * (decompose 𝒜 ((u⁻¹ : Sˣ) : S) n : S) := by
      conv_lhs => rw [← sum_support_decompose 𝒜 ((u⁻¹ : Sˣ) : S), Finset.mul_sum, map_sum]
      by_cases hn_mem : n ∈ (decompose 𝒜 ((u⁻¹ : Sˣ) : S)).support
      · rw [Finset.sum_eq_single n]
        · rw [GradedAlgebra.proj_apply]; exact decompose_of_mem_same 𝒜 (hmul_mem n)
        · intro j _ hjn; rw [GradedAlgebra.proj_apply]; exact decompose_of_mem_ne 𝒜 (hmul_mem j) hjn
        · intro hn'; exact absurd hn_mem hn'
      · rw [Finset.sum_eq_zero]
        · rw [DFinsupp.notMem_support_iff.mp hn_mem, Submodule.coe_zero, mul_zero]
        · intro j hj; rw [GradedAlgebra.proj_apply]
          exact decompose_of_mem_ne 𝒜 (hmul_mem j) fun h ↦ hn_mem (h ▸ hj)
    rwa [hlhs, h1] at hproj
  rw [← sum_support_decompose 𝒜 ((u⁻¹ : Sˣ) : S)]
  refine sum_mem fun n _ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact SetLike.coe_mem _
  · rw [hcomp_zero n hn]; exact zero_mem _

/-- **Hilbert's graded finiteness theorem for nonmodular finite-group invariants.** If a finite
group `G` acts on a Noetherian `ℕ`-graded commutative `k`-algebra `S` (with `S` a ring and
`𝒜 0 ≤ ⊥`) by degree-preserving `k`-algebra automorphisms and `IsUnit (Nat.card G : S)`, then
`FixedPoints.subalgebra k S G` is finitely generated as a `k`-algebra. -/
theorem FixedPoints.fg_subalgebra_of_mem_grade {k : Type u} {S : Type v} (G : Type w)
    [CommSemiring k] [CommRing S] [Algebra k S] [IsNoetherianRing S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G k S]
    (hG_grade : ∀ (g : G) (n : ℕ) {s : S}, s ∈ 𝒜 n → g • s ∈ 𝒜 n)
    (hG : IsUnit (Nat.card G : S)) : (FixedPoints.subalgebra k S G).FG := by
  let B := FixedPoints.subalgebra k S G
  let E0 := FixedPoints.reynoldsSubring G hG
  let E : S →ₗ[B] B :=
    { toFun := fun s ↦ ⟨(E0 s : S), FixedPoints.mem_subalgebra.mpr (E0 s).property⟩
      map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add E0 x y))
      map_smul' := fun b s ↦ Subtype.ext <|
        congrArg Subtype.val (E0.map_smul ⟨b.val, FixedPoints.mem_subalgebra.mp b.property⟩ s) }
  refine Subalgebra.fg_of_retraction_mem_grade 𝒜 h𝒜 B E
    (fun b ↦ Subtype.ext (congrArg Subtype.val
      (FixedPoints.reynoldsSubring_coe G hG ⟨b.val, FixedPoints.mem_subalgebra.mp b.property⟩))) ?_
  intro n s hs; let _ : Fintype G := Fintype.ofFinite G
  change (E0 s : S) ∈ 𝒜 n; rw [FixedPoints.coe_reynoldsSubring_of_fintype]
  have hu_mem0 : (hG.unit : S) ∈ 𝒜 0 := by
    rw [IsUnit.unit_spec, ← map_natCast (algebraMap k S)]
    exact SetLike.algebraMap_mem_graded 𝒜 (Nat.card G : k)
  simpa only [zero_add] using SetLike.GradedMul.mul_mem
    (inv_mem_grade_zero_of_mem_grade_zero 𝒜 hG.unit hu_mem0) (sum_mem fun g _ ↦ hG_grade g n hs)

/-- `Algebra.FiniteType` version of `FixedPoints.fg_subalgebra_of_mem_grade`. -/
theorem FixedPoints.finiteType_subalgebra_of_mem_grade {k : Type u} {S : Type v} (G : Type w)
    [CommSemiring k] [CommRing S] [Algebra k S] [IsNoetherianRing S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G k S]
    (hG_grade : ∀ (g : G) (n : ℕ) {s : S}, s ∈ 𝒜 n → g • s ∈ 𝒜 n)
    (hG : IsUnit (Nat.card G : S)) : Algebra.FiniteType k (FixedPoints.subalgebra k S G) :=
  (Subalgebra.fg_iff_finiteType (FixedPoints.subalgebra k S G)).mp
    (FixedPoints.fg_subalgebra_of_mem_grade G 𝒜 h𝒜 hG_grade hG)

end HilbertGraded

end NoetherianAndHilbert
