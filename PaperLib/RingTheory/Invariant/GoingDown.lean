/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import TauCeti.RingTheory.Invariant.Basic

import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Normality, Going-Down, Prime Heights, and Krull Dimension in Invariant Extensions

This module establishes permanence of relative and absolute integral closedness on fixed subrings
and invariant extensions under arbitrary (possibly infinite) monoids and groups, proves the
Going-Down theorem, prime and ideal height preservation, and Krull dimension equality for
finite-group invariant extensions without normality or domain assumptions, and exhibits a
non-normal cuspidal polynomial invariant extension separating invariant Going-Down from classical
normal Going-Down:

1. **Integral closedness**: Relative integral closedness descends to
   fixed subrings and subalgebras along injective equivariant or semilinear maps
   (`SMulDistribClass`), specializing to `M`-stable subrings and characterizing when `C^M` is
   integrally closed in `C`. For any group `G` acting on an integrally closed domain `B`, extending
   `G` to `FractionRing B` proves `IsIntegrallyClosed` for `B^G` and for any injective
   `G`-invariant base `A` via explicit isomorphisms `A ≃+* B^G` and `A ≃ₐ[R] B^G`.
2. **Going-Down, heights, and Krull dimension**: For a finite group
   `G` and `G`-invariant extension `A → B` with `G` commuting with `A`, `Spec(B) → Spec(A)` is
   surjective iff `ker(algebraMap A B) ≤ nilradical A` (sharp on `ℤ → ZMod 2`), under which
   lying-over, going-up, and transitive `G`-orbits yield `Algebra.HasGoingDown A B`, prime and
   ideal height preservation, and `ringKrullDim B = ringKrullDim A` (hence unconditionally for
   `B^G ↪ B`).
3. **Non-normal cuspidal witness**: Equipping
   `B = (ℚ[X^2, X^3])[Y]` with the involutive `Multiplicative (ZMod 2)` negation `Y ↦ -Y` gives a
   nontrivial domain whose proper invariant subring `B^G ≠ ⊤` satisfies `Algebra.HasGoingDown`
   even though neither `B` nor `B^G` is integrally closed.

## Main declarations

* `FixedPoints.instAlgebraSubring`, `FixedPoints.instAlgebraSubalgebra`,
  `FixedPoints.isIntegrallyClosedIn_subring_of_equivariant`,
  `FixedPoints.instIsIntegrallyClosedInSubring`,
  `FixedPoints.isIntegrallyClosedIn_subalgebra_of_equivariant`,
  `FixedPoints.instIsIntegrallyClosedInSubalgebra`,
  `FixedPoints.isIntegrallyClosedIn_subring_of_isInvariantSubring`,
  `FixedPoints.isIntegrallyClosedIn_subring_iff`, `FixedPoints.isIntegrallyClosedIn_subalgebra_iff`
* `FixedPoints.instIsIntegrallyClosedSubring`, `FixedPoints.instIsIntegrallyClosedSubalgebra`,
  `Algebra.IsInvariant.equivFixedSubring`, `Algebra.IsInvariant.algEquivFixedSubalgebra`,
  `Algebra.IsInvariant.isDomain`, `Algebra.IsInvariant.isIntegrallyClosed`
* `Algebra.IsInvariant.comap_surjective_iff_ker_le_nilradical`,
  `Algebra.IsInvariant.hasGoingDown_of_ker_le_nilradical`, `Algebra.IsInvariant.hasGoingDown`,
  `FixedPoints.hasGoingDown_subring`,
  `FixedPoints.hasGoingDown_subalgebra`, `Ring.not_hasGoingDown_int_zmod_two`,
  `Ring.ker_algebraMap_int_zmod_two_not_le_nilradical`
* `Algebra.IsInvariant.ideal_height_eq_height_under_of_ker_le_nilradical`,
  `Algebra.IsInvariant.prime_height_comap_of_ker_le_nilradical`,
  `Algebra.IsInvariant.ideal_height_eq_height_under`,
  `Algebra.IsInvariant.prime_height_comap`,
  `FixedPoints.ideal_height_eq_height_under_subring`,
  `FixedPoints.prime_height_comap_subring`,
  `FixedPoints.ideal_height_eq_height_under_subalgebra`,
  `FixedPoints.prime_height_comap_subalgebra`
* `Algebra.IsInvariant.ringKrullDim_le`, `Algebra.IsInvariant.ringKrullDim_eq_of_ker_le_nilradical`,
  `Algebra.IsInvariant.ringKrullDim_eq`, `FixedPoints.ringKrullDim_subring`,
  `FixedPoints.ringKrullDim_subalgebra`
* `Polynomial.cuspidalSubalgebra`, `Polynomial.cuspidalSubalgebra_def`,
  `Polynomial.mem_cuspidalSubalgebra_iff`, `Polynomial.X_pow_mem_cuspidalSubalgebra`,
  `Polynomial.X_notMem_cuspidalSubalgebra`, `Polynomial.cuspidalSubalgebra_eq_adjoin`
* `Ring.negVarAlgEquiv`, `Ring.zmodTwoNegVarHom`,
  `Ring.not_isIntegrallyClosed_cuspidalSubalgebra`,
  `Ring.not_isIntegrallyClosed_polynomial_cuspidalSubalgebra`,
  `Ring.not_isIntegrallyClosed_fixedPoints_polynomial_cuspidalSubalgebra`,
  `Ring.fixedPoints_polynomial_cuspidalSubalgebra_ne_top`,
  `Ring.hasGoingDown_fixedPoints_polynomial_cuspidalSubalgebra`,
  `Ring.exists_nonNormal_domain_proper_fixedPoints_hasGoingDown`
-/

@[expose] public section

open scoped Pointwise Polynomial
open Polynomial

/-! ### Semilinear fixed-point algebra structures and relative integral closedness -/

namespace IsInvariantSubring

section InvariantSubringDistrib

variable {M C : Type*} [Monoid M] [Ring C] [MulSemiringAction M C]

/-- For an `M`-invariant subring `S` of `C`, the `M`-action on `C` distributes over multiplication
by scalars in `S`. -/
instance instSMulDistribClass (S : Subring C) [IsInvariantSubring M S] :
    SMulDistribClass M S C where
  smul_distrib_smul m s c := smul_mul' m (s : C) c

end InvariantSubringDistrib

end IsInvariantSubring

namespace FixedPoints

section RelativeSubring

variable {M B C : Type*} [Monoid M] [CommRing B] [CommRing C] [Algebra B C]
  [MulSemiringAction M B] [MulSemiringAction M C]

/-- When `M` acts `B`-semilinearly on `C` (`SMulDistribClass M B C`), the structure map `B →+* C`
restricts to an algebra structure of `FixedPoints.subring C M` over `FixedPoints.subring B M`. -/
instance instAlgebraSubring [SMulDistribClass M B C] :
    Algebra (FixedPoints.subring B M) (FixedPoints.subring C M) :=
  (((algebraMap B C).comp (FixedPoints.subring B M).subtype).codRestrict _
    fun b m ↦ by simp [← algebraMap.smul' m b.val C, b.property m]).toAlgebra

/-- Coercion of `algebraMap (FixedPoints.subring B M) (FixedPoints.subring C M)` to `C`. -/
@[simp, grind =]
theorem coe_algebraMap_subring [SMulDistribClass M B C] (b : FixedPoints.subring B M) :
    (algebraMap (FixedPoints.subring B M) (FixedPoints.subring C M) b : C) = algebraMap B C b :=
  rfl

/-- Scalar-tower compatibility of `FixedPoints.subring B M → FixedPoints.subring C M → C`. -/
instance instIsScalarTowerSubring [SMulDistribClass M B C] :
    IsScalarTower (FixedPoints.subring B M) (FixedPoints.subring C M) C :=
  .of_algebraMap_eq' rfl

/-- Injectivity of `B →+* C` descends to injectivity of
`FixedPoints.subring B M →+* FixedPoints.subring C M`. -/
instance instFaithfulSMulSubring [SMulDistribClass M B C] [FaithfulSMul B C] :
    FaithfulSMul (FixedPoints.subring B M) (FixedPoints.subring C M) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ hxy ↦
    Subtype.ext <| FaithfulSMul.algebraMap_injective B C (congrArg Subtype.val hxy)

/-- **Relative integral closedness of fixed subrings (equivariant hypothesis form).** If `B →+* C`
is injective, `M`-equivariant, and `B` is integrally closed in `C`, then `FixedPoints.subring B M`
is integrally closed in `FixedPoints.subring C M`. -/
theorem isIntegrallyClosedIn_subring_of_equivariant [FaithfulSMul B C] [IsIntegrallyClosedIn B C]
    (heq : ∀ (m : M) (b : B), algebraMap B C (m • b) = m • algebraMap B C b) :
    let : SMulDistribClass M B C := ⟨fun m b c ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul', heq]⟩
    IsIntegrallyClosedIn (FixedPoints.subring B M) (FixedPoints.subring C M) := by
  let : SMulDistribClass M B C := ⟨fun m b c ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', heq]⟩
  refine isIntegrallyClosedIn_iff.mpr ⟨FaithfulSMul.algebraMap_injective _ _, fun {y} hy ↦ ?_⟩
  have hyC : IsIntegral B (y : C) :=
    hy.map_of_comp_eq (FixedPoints.subring B M).subtype (FixedPoints.subring C M).subtype rfl
  obtain ⟨x, hx⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hyC
  have hxM : x ∈ FixedPoints.subring B M := fun m ↦
    FaithfulSMul.algebraMap_injective B C (by rw [heq, hx, y.property m])
  exact ⟨⟨x, hxM⟩, Subtype.ext hx⟩

/-- **Relative integral closedness of fixed subrings.** For any monoid `M` acting compatibly on an
injective algebra extension `B ↪ C` (`[SMulDistribClass M B C]`), if `B` is integrally closed in
`C`, then `FixedPoints.subring B M` is integrally closed in `FixedPoints.subring C M`. -/
instance instIsIntegrallyClosedInSubring [SMulDistribClass M B C] [FaithfulSMul B C]
    [IsIntegrallyClosedIn B C] :
    IsIntegrallyClosedIn (FixedPoints.subring B M) (FixedPoints.subring C M) :=
  isIntegrallyClosedIn_subring_of_equivariant fun m b ↦ algebraMap.smul' m b C

/-- For any `M`-invariant subring `S` of `C` that is integrally closed in `C`, its fixed subring
`FixedPoints.subring S M` is integrally closed in `FixedPoints.subring C M`. -/
theorem isIntegrallyClosedIn_subring_of_isInvariantSubring (S : Subring C)
    [IsInvariantSubring M S] [IsIntegrallyClosedIn S C] :
    IsIntegrallyClosedIn (FixedPoints.subring S M) (FixedPoints.subring C M) :=
  inferInstance

/-- The fixed subring `FixedPoints.subring C M` is integrally closed in `C` if and only if every
element of `C` integral over `FixedPoints.subring C M` is fixed by every element of `M`. -/
theorem isIntegrallyClosedIn_subring_iff :
    IsIntegrallyClosedIn (FixedPoints.subring C M) C ↔
      ∀ c : C, IsIntegral (FixedPoints.subring C M) c → ∀ m : M, m • c = c :=
  Subring.isIntegrallyClosedIn_iff

end RelativeSubring

section RelativeSubalgebra

variable {R M B C : Type*} [CommRing R] [Monoid M] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] [Algebra B C]
  [MulSemiringAction M B] [MulSemiringAction M C]
  [SMulCommClass M R B] [SMulCommClass M R C]

/-- When `M` acts `B`-semilinearly on `C`, the structure map `B →+* C` restricts to an algebra
structure of `FixedPoints.subalgebra R C M` over `FixedPoints.subalgebra R B M`. -/
instance instAlgebraSubalgebra [SMulDistribClass M B C] :
    Algebra (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M) :=
  (((algebraMap B C).comp (FixedPoints.subalgebra R B M).val.toRingHom).codRestrict _
    fun b m ↦ by simp [← algebraMap.smul' m b.val C,
      FixedPoints.mem_subalgebra.mp b.property m]).toAlgebra

/-- Coercion of `algebraMap (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M)` to `C`.
-/
@[simp, grind =]
theorem coe_algebraMap_subalgebra [SMulDistribClass M B C] (b : FixedPoints.subalgebra R B M) :
    (algebraMap (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M) b : C) =
      algebraMap B C b :=
  rfl

/-- Right scalar-tower compatibility of
`FixedPoints.subalgebra R B M → FixedPoints.subalgebra R C M → C`. -/
instance instIsScalarTowerSubalgebraRight [SMulDistribClass M B C] :
    IsScalarTower (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M) C :=
  .of_algebraMap_eq' rfl

/-- Left scalar-tower compatibility of
`R → FixedPoints.subalgebra R B M → FixedPoints.subalgebra R C M`. -/
instance instIsScalarTowerSubalgebraLeft [IsScalarTower R B C] [SMulDistribClass M B C] :
    IsScalarTower R (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M) :=
  .of_algebraMap_eq fun r ↦ Subtype.ext <| IsScalarTower.algebraMap_apply R B C r

/-- Injectivity of `B →+* C` descends to injectivity of
`FixedPoints.subalgebra R B M →+* FixedPoints.subalgebra R C M`. -/
instance instFaithfulSMulSubalgebra [SMulDistribClass M B C] [FaithfulSMul B C] :
    FaithfulSMul (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ hxy ↦
    Subtype.ext <| FaithfulSMul.algebraMap_injective B C (congrArg Subtype.val hxy)

/-- **Relative integral closedness of fixed subalgebras (equivariant hypothesis form).** If
`B →+* C` is injective, `M`-equivariant, and `B` is integrally closed in `C`, then
`FixedPoints.subalgebra R B M` is integrally closed in `FixedPoints.subalgebra R C M`. -/
theorem isIntegrallyClosedIn_subalgebra_of_equivariant [FaithfulSMul B C] [IsIntegrallyClosedIn B C]
    (heq : ∀ (m : M) (b : B), algebraMap B C (m • b) = m • algebraMap B C b) :
    let : SMulDistribClass M B C := ⟨fun m b c ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul', heq]⟩
    IsIntegrallyClosedIn (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M) := by
  let : SMulDistribClass M B C := ⟨fun m b c ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', heq]⟩
  refine isIntegrallyClosedIn_iff.mpr ⟨FaithfulSMul.algebraMap_injective _ _, fun {y} hy ↦ ?_⟩
  have hyC : IsIntegral B (y : C) :=
    hy.map_of_comp_eq (FixedPoints.subalgebra R B M).val.toRingHom
      (FixedPoints.subalgebra R C M).val.toRingHom rfl
  obtain ⟨x, hx⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hyC
  have hxM : x ∈ FixedPoints.subalgebra R B M := fun m ↦
    FaithfulSMul.algebraMap_injective B C (by rw [heq, hx,
      FixedPoints.mem_subalgebra.mp y.property m])
  exact ⟨⟨x, hxM⟩, Subtype.ext hx⟩

/-- **Relative integral closedness of fixed subalgebras.** For any monoid `M` acting compatibly on
an injective `R`-algebra extension `B ↪ C` (`[SMulDistribClass M B C]`), if `B` is integrally closed
in `C`, then `FixedPoints.subalgebra R B M` is integrally closed in
`FixedPoints.subalgebra R C M`. -/
instance instIsIntegrallyClosedInSubalgebra [SMulDistribClass M B C] [FaithfulSMul B C]
    [IsIntegrallyClosedIn B C] :
    IsIntegrallyClosedIn (FixedPoints.subalgebra R B M) (FixedPoints.subalgebra R C M) :=
  isIntegrallyClosedIn_subalgebra_of_equivariant fun m b ↦ algebraMap.smul' m b C

/-- The fixed `R`-subalgebra `FixedPoints.subalgebra R C M` is integrally closed in `C` if and only
if every element of `C` integral over `FixedPoints.subalgebra R C M` is fixed by every element of
`M`. -/
theorem isIntegrallyClosedIn_subalgebra_iff :
    IsIntegrallyClosedIn (FixedPoints.subalgebra R C M) C ↔
      ∀ c : C, IsIntegral (FixedPoints.subalgebra R C M) c → ∀ m : M, m • c = c :=
  Subring.isIntegrallyClosedIn_iff

end RelativeSubalgebra

/-! ### Absolute integral closedness of fixed subrings and invariant extensions -/

section AbsoluteNormality

variable {R G B : Type*} [CommRing R] [Group G] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [MulSemiringAction G B]

/-- **Absolute integral closedness of fixed subrings.** For any group `G` (not necessarily finite)
acting by ring automorphisms on an integrally closed domain `B`, the fixed subring
`FixedPoints.subring B G` is integrally closed. -/
instance instIsIntegrallyClosedSubring : IsIntegrallyClosed (FixedPoints.subring B G) := by
  let : Algebra (FractionRing (FixedPoints.subring B G)) (FractionRing B) :=
    FractionRing.liftAlgebra (FixedPoints.subring B G) (FractionRing B)
  let : MulSemiringAction G (FractionRing B) :=
    IsFractionRing.mulSemiringAction G B (FractionRing B)
  have : SMulCommClass G (FractionRing (FixedPoints.subring B G)) (FractionRing B) :=
    IsFractionRing.smulCommClass G (FixedPoints.subring B G) B
      (FractionRing (FixedPoints.subring B G)) (FractionRing B)
  refine (isIntegrallyClosed_iff (FractionRing (FixedPoints.subring B G))).mpr fun {z} hz ↦ ?_
  have hzL : IsIntegral B
      (algebraMap (FractionRing (FixedPoints.subring B G)) (FractionRing B) z) :=
    (hz.map (IsScalarTower.toAlgHom (FixedPoints.subring B G)
      (FractionRing (FixedPoints.subring B G)) (FractionRing B))).tower_top
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hzL
  have hbG : b ∈ FixedPoints.subring B G := fun g ↦
    IsFractionRing.injective B (FractionRing B) <| by
      rw [algebraMap.smul' g b (FractionRing B), hb, smul_algebraMap]
  refine ⟨⟨b, hbG⟩,
    (algebraMap (FractionRing (FixedPoints.subring B G)) (FractionRing B)).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply (FixedPoints.subring B G)
    (FractionRing (FixedPoints.subring B G)) (FractionRing B),
    IsScalarTower.algebraMap_apply (FixedPoints.subring B G) B (FractionRing B)]
  exact hb

/-- **Absolute integral closedness of fixed subalgebras.** For any group `G` acting by `R`-algebra
automorphisms on an integrally closed domain `B`, the fixed `R`-subalgebra
`FixedPoints.subalgebra R B G` is integrally closed. -/
instance instIsIntegrallyClosedSubalgebra [Algebra R B] [SMulCommClass G R B] :
    IsIntegrallyClosed (FixedPoints.subalgebra R B G) :=
  IsIntegrallyClosed.of_equiv
    (RingEquiv.subringCongr (show FixedPoints.subring B G =
      (FixedPoints.subalgebra R B G).toSubring from rfl))

end AbsoluteNormality

end FixedPoints

namespace Algebra.IsInvariant

section EquivFixed

/-- An injective algebra base `A` of an integral domain `B` is an integral domain. -/
theorem isDomain (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B]
    [IsDomain B] : IsDomain A :=
  (FaithfulSMul.algebraMap_injective A B).isDomain _

variable (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G] [FaithfulSMul A B]

/-- Canonical ring isomorphism `A ≃+* FixedPoints.subring B G` for an injective `G`-invariant
extension `A → B` whose `G`-action commutes with `A`. -/
noncomputable def equivFixedSubring : A ≃+* FixedPoints.subring B G :=
  RingEquiv.ofBijective
    ((algebraMap A B).codRestrict (FixedPoints.subring B G) fun a g ↦ smul_algebraMap g a)
    ⟨fun _ _ hxy ↦ FaithfulSMul.algebraMap_injective A B (congrArg Subtype.val hxy), fun b ↦ by
      obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (b : B) b.property
      exact ⟨a, Subtype.ext ha⟩⟩

/-- Explicit unfolding of `Algebra.IsInvariant.equivFixedSubring`. -/
theorem equivFixedSubring_def :
    equivFixedSubring A B G =
      RingEquiv.ofBijective
        ((algebraMap A B).codRestrict (FixedPoints.subring B G) fun a g ↦ smul_algebraMap g a)
        ⟨fun _ _ hxy ↦ FaithfulSMul.algebraMap_injective A B (congrArg Subtype.val hxy), fun b ↦ by
          obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (b : B) b.property
          exact ⟨a, Subtype.ext ha⟩⟩ :=
  rfl

/-- Underlying value of `Algebra.IsInvariant.equivFixedSubring A B G a` in `B`. -/
theorem coe_equivFixedSubring_apply (a : A) :
    (equivFixedSubring A B G a : B) = algebraMap A B a :=
  rfl

/-- Evaluation of `Algebra.IsInvariant.equivFixedSubring A B G` at `a : A`. -/
@[simp, grind =]
theorem equivFixedSubring_apply (a : A) :
    equivFixedSubring A B G a = ⟨algebraMap A B a, fun g ↦ smul_algebraMap g a⟩ :=
  rfl

/-- Applying `algebraMap A B` to the inverse of `equivFixedSubring A B G` recovers the subtype
coercion to `B`. -/
@[simp, grind =]
theorem algebraMap_equivFixedSubring_symm_apply (b : FixedPoints.subring B G) :
    algebraMap A B ((equivFixedSubring A B G).symm b) = (b : B) := by
  simpa only [coe_equivFixedSubring_apply] using
    congrArg Subtype.val ((equivFixedSubring A B G).apply_symm_apply b)

/-- Left-inverse identity for `equivFixedSubring A B G` on `⟨algebraMap A B a, _⟩`. -/
@[simp, grind =]
theorem equivFixedSubring_symm_mk_algebraMap (a : A) :
    (equivFixedSubring A B G).symm ⟨algebraMap A B a, fun g ↦ smul_algebraMap g a⟩ = a :=
  (equivFixedSubring A B G).symm_apply_apply a

/-- Canonical `R`-algebra isomorphism `A ≃ₐ[R] FixedPoints.subalgebra R B G` for an injective
`G`-invariant `R`-algebra tower `R → A → B` in which `G` commutes with both `R` and `A`. -/
noncomputable def algEquivFixedSubalgebra (R : Type*) [CommRing R] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] [SMulCommClass G R B] :
    A ≃ₐ[R] FixedPoints.subalgebra R B G :=
  AlgEquiv.ofBijective
    ((IsScalarTower.toAlgHom R A B).codRestrict (FixedPoints.subalgebra R B G)
      fun a g ↦ smul_algebraMap g a)
    ⟨fun _ _ hxy ↦ FaithfulSMul.algebraMap_injective A B (congrArg Subtype.val hxy), fun b ↦ by
      obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (b : B) b.property
      exact ⟨a, Subtype.ext ha⟩⟩

/-- Explicit unfolding of `Algebra.IsInvariant.algEquivFixedSubalgebra`. -/
theorem algEquivFixedSubalgebra_def (R : Type*) [CommRing R] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] [SMulCommClass G R B] :
    algEquivFixedSubalgebra A B G R =
      AlgEquiv.ofBijective
        ((IsScalarTower.toAlgHom R A B).codRestrict (FixedPoints.subalgebra R B G)
          fun a g ↦ smul_algebraMap g a)
        ⟨fun _ _ hxy ↦ FaithfulSMul.algebraMap_injective A B (congrArg Subtype.val hxy), fun b ↦ by
          obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (b : B) b.property
          exact ⟨a, Subtype.ext ha⟩⟩ :=
  rfl

/-- Underlying value of `Algebra.IsInvariant.algEquivFixedSubalgebra A B G R a` in `B`. -/
theorem coe_algEquivFixedSubalgebra_apply (R : Type*) [CommRing R] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] [SMulCommClass G R B] (a : A) :
    (algEquivFixedSubalgebra A B G R a : B) = algebraMap A B a :=
  rfl

/-- Evaluation of `Algebra.IsInvariant.algEquivFixedSubalgebra A B G R` at `a : A`. -/
@[simp, grind =]
theorem algEquivFixedSubalgebra_apply (R : Type*) [CommRing R] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] [SMulCommClass G R B] (a : A) :
    algEquivFixedSubalgebra A B G R a = ⟨algebraMap A B a, fun g ↦ smul_algebraMap g a⟩ :=
  rfl

/-- Applying `algebraMap A B` to the inverse of `algEquivFixedSubalgebra A B G R` recovers the
subtype coercion to `B`. -/
@[simp, grind =]
theorem algebraMap_algEquivFixedSubalgebra_symm_apply (R : Type*) [CommRing R] [Algebra R A]
    [Algebra R B] [IsScalarTower R A B] [SMulCommClass G R B]
    (b : FixedPoints.subalgebra R B G) :
    algebraMap A B ((algEquivFixedSubalgebra A B G R).symm b) = (b : B) := by
  simpa only [coe_algEquivFixedSubalgebra_apply] using
    congrArg Subtype.val ((algEquivFixedSubalgebra A B G R).apply_symm_apply b)

/-- Left-inverse identity for `algEquivFixedSubalgebra A B G R` on `⟨algebraMap A B a, _⟩`. -/
@[simp, grind =]
theorem algEquivFixedSubalgebra_symm_mk_algebraMap (R : Type*) [CommRing R] [Algebra R A]
    [Algebra R B] [IsScalarTower R A B] [SMulCommClass G R B] (a : A) :
    (algEquivFixedSubalgebra A B G R).symm ⟨algebraMap A B a, fun g ↦ smul_algebraMap g a⟩ = a :=
  (algEquivFixedSubalgebra A B G R).symm_apply_apply a

include G in
/-- **Normality descent along injective invariant extensions.** If `A → B` is an injective
invariant extension under an arbitrary group `G` acting on `B` by `A`-algebra automorphisms and `B`
is an integrally closed domain, then `A` is integrally closed. -/
theorem isIntegrallyClosed [IsDomain B] [IsIntegrallyClosed B] : IsIntegrallyClosed A :=
  IsIntegrallyClosed.of_equiv (equivFixedSubring A B G).symm

end EquivFixed

/-! ### Going-Down, prime/ideal heights, and Krull dimension for finite-group invariants -/

section GoingDownHeightsDimension

variable {A B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [Algebra.IsInvariant A B G]

include G in
/-- For a finite-group invariant extension `A → B`, the induced map `Spec(B) → Spec(A)` is
surjective if and only if `ker(algebraMap A B) ≤ nilradical A`. -/
theorem comap_surjective_iff_ker_le_nilradical :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) ↔
      RingHom.ker (algebraMap A B) ≤ nilradical A := by
  rw [← PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have hclosed : IsClosedMap (PrimeSpectrum.comap (algebraMap A B)) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap A B)
      (Algebra.isIntegral_def.mp (Algebra.IsInvariant.isIntegral A B G))
  refine ⟨Function.Surjective.denseRange, fun hd ↦ ?_⟩
  rw [← Set.range_eq_univ, ← hclosed.isClosed_range.closure_eq]
  exact hd.closure_range

include G in
/-- **Going-Down for finite-group invariant extensions.** If `G` is a finite group acting on a
commutative ring `B` by `A`-algebra automorphisms, `A → B` is a `G`-invariant extension, and
`ker(algebraMap A B) ≤ nilradical A`, then `A → B` satisfies `Algebra.HasGoingDown A B` without any
domain or integral-closedness assumption on `A` or `B`. -/
theorem hasGoingDown_of_ker_le_nilradical [SMulCommClass G A B]
    (hk : RingHom.ker (algebraMap A B) ≤ nilradical A) :
    Algebra.HasGoingDown A B where
  exists_ideal_le_liesOver_of_lt {p} hp Q hQ hpQ := by
    have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
    have hkp : (⊥ : Ideal B).under A ≤ p := by
      rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
      exact hk.trans (nilradical_le_prime p)
    obtain ⟨P₀, -, hP₀, hP₀p⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B) hkp
    obtain ⟨Q₀, hP₀Q₀, hQ₀, hQ₀q⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (Q.under A) P₀ (hP₀p.trans_le hpQ.le)
    obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G Q₀ Q hQ₀q
    refine ⟨g • P₀, Ideal.map_mono hP₀Q₀, hP₀.smul g, ⟨?_⟩⟩
    rw [Ideal.under_smul A P₀ g, hP₀p]

include G in
/-- Every injective finite-group invariant extension `A ↪ B` in which `G` commutes with `A`
satisfies `Algebra.HasGoingDown A B`. -/
theorem hasGoingDown [SMulCommClass G A B] [FaithfulSMul A B] :
    Algebra.HasGoingDown A B :=
  hasGoingDown_of_ker_le_nilradical G <| by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)]
    exact bot_le

include G in
/-- **Ideal height preservation along finite-group invariant extensions.** Under
`ker(algebraMap A B) ≤ nilradical A`, every ideal `I` of `B` has the same height as its contraction
`I.under A` in `A`. -/
theorem ideal_height_eq_height_under_of_ker_le_nilradical [SMulCommClass G A B]
    (hk : RingHom.ker (algebraMap A B) ≤ nilradical A) (I : Ideal B) :
    I.height = (I.under A).height := by
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have : Algebra.HasGoingDown A B := hasGoingDown_of_ker_le_nilradical G hk
  exact Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown I

include G in
/-- **Prime-spectrum height preservation along finite-group invariant extensions.** Under
`ker(algebraMap A B) ≤ nilradical A`, every point `Q : PrimeSpectrum B` satisfies
`Order.height (PrimeSpectrum.comap (algebraMap A B) Q) = Order.height Q`. -/
theorem prime_height_comap_of_ker_le_nilradical [SMulCommClass G A B]
    (hk : RingHom.ker (algebraMap A B) ≤ nilradical A) (Q : PrimeSpectrum B) :
    Order.height (PrimeSpectrum.comap (algebraMap A B) Q) = Order.height Q := by
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight,
    PrimeSpectrum.comap_asIdeal]
  exact (ideal_height_eq_height_under_of_ker_le_nilradical G hk Q.asIdeal).symm

include G in
/-- Along an injective finite-group invariant extension `A ↪ B`, every ideal `I` of `B` satisfies
`I.height = (I.under A).height`. -/
theorem ideal_height_eq_height_under [SMulCommClass G A B] [FaithfulSMul A B] (I : Ideal B) :
    I.height = (I.under A).height :=
  ideal_height_eq_height_under_of_ker_le_nilradical G
    ((RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B) ▸ bot_le) I

include G in
/-- Along an injective finite-group invariant extension `A ↪ B`, every `Q : PrimeSpectrum B`
satisfies `Order.height (PrimeSpectrum.comap (algebraMap A B) Q) = Order.height Q`. -/
theorem prime_height_comap [SMulCommClass G A B] [FaithfulSMul A B] (Q : PrimeSpectrum B) :
    Order.height (PrimeSpectrum.comap (algebraMap A B) Q) = Order.height Q :=
  prime_height_comap_of_ker_le_nilradical G
    ((RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B) ▸ bot_le) Q

include G in
/-- **Krull dimension upper bound for finite-group invariant extensions.** For every finite-group
invariant extension `A → B`, `ringKrullDim B ≤ ringKrullDim A`. -/
theorem ringKrullDim_le : ringKrullDim B ≤ ringKrullDim A := by
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  exact TauCeti.ringKrullDim_le_of_isIntegral

include G in
/-- **Krull dimension equality for finite-group invariant extensions.** Whenever
`ker(algebraMap A B) ≤ nilradical A`, `ringKrullDim B = ringKrullDim A`. -/
theorem ringKrullDim_eq_of_ker_le_nilradical
    (hk : RingHom.ker (algebraMap A B) ≤ nilradical A) :
    ringKrullDim B = ringKrullDim A := by
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  refine TauCeti.ringKrullDim_le_of_isIntegral.antisymm ?_
  exact TauCeti.ringKrullDim_le_of_hasGoingUp_of_surjective
    ((comap_surjective_iff_ker_le_nilradical G).mpr hk)

include G in
/-- For every injective finite-group invariant extension `A ↪ B`, `ringKrullDim B = ringKrullDim A`.
-/
theorem ringKrullDim_eq [FaithfulSMul A B] : ringKrullDim B = ringKrullDim A :=
  ringKrullDim_eq_of_ker_le_nilradical G
    ((RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B) ▸ bot_le)

end GoingDownHeightsDimension

end Algebra.IsInvariant

namespace FixedPoints

section FiniteGroupSpecializations

variable {R B G : Type*} [CommRing R] [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **Unconditional Going-Down for fixed subrings of finite group actions.** For any finite group
`G` acting by ring automorphisms on an arbitrary commutative ring `B` (neither `IsDomain` nor
`IsIntegrallyClosed` required), `FixedPoints.subring B G ↪ B` satisfies `Algebra.HasGoingDown`. -/
instance hasGoingDown_subring : Algebra.HasGoingDown (FixedPoints.subring B G) B :=
  Algebra.IsInvariant.hasGoingDown G

/-- **Unconditional Going-Down for fixed subalgebras of finite group actions.** For any finite group
`G` acting on a commutative `R`-algebra `B` by `R`-algebra automorphisms,
`FixedPoints.subalgebra R B G ↪ B` satisfies `Algebra.HasGoingDown`. -/
instance hasGoingDown_subalgebra [Algebra R B] [SMulCommClass G R B] :
    Algebra.HasGoingDown (FixedPoints.subalgebra R B G) B :=
  Algebra.IsInvariant.hasGoingDown G

/-- Every ideal `I` of `B` has the same height as its contraction to `FixedPoints.subring B G`. -/
theorem ideal_height_eq_height_under_subring (I : Ideal B) :
    I.height = (I.under (FixedPoints.subring B G)).height :=
  Algebra.IsInvariant.ideal_height_eq_height_under G I

/-- Contraction `Spec(B) → Spec(FixedPoints.subring B G)` preserves prime-spectrum height. -/
@[simp]
theorem prime_height_comap_subring (Q : PrimeSpectrum B) :
    Order.height (PrimeSpectrum.comap (algebraMap (FixedPoints.subring B G) B) Q) =
      Order.height Q :=
  Algebra.IsInvariant.prime_height_comap G Q

/-- Every ideal `I` of `B` has the same height as its contraction to
`FixedPoints.subalgebra R B G`. -/
theorem ideal_height_eq_height_under_subalgebra [Algebra R B] [SMulCommClass G R B] (I : Ideal B) :
    I.height = (I.under (FixedPoints.subalgebra R B G)).height :=
  Algebra.IsInvariant.ideal_height_eq_height_under G I

/-- Contraction `Spec(B) → Spec(FixedPoints.subalgebra R B G)` preserves prime-spectrum height. -/
@[simp]
theorem prime_height_comap_subalgebra [Algebra R B] [SMulCommClass G R B] (Q : PrimeSpectrum B) :
    Order.height (PrimeSpectrum.comap (algebraMap (FixedPoints.subalgebra R B G) B) Q) =
      Order.height Q :=
  Algebra.IsInvariant.prime_height_comap G Q

/-- For any finite group `G` acting on a commutative ring `B`,
`ringKrullDim (FixedPoints.subring B G) = ringKrullDim B`. -/
@[simp]
theorem ringKrullDim_subring : ringKrullDim (FixedPoints.subring B G) = ringKrullDim B :=
  (Algebra.IsInvariant.ringKrullDim_eq G).symm

/-- For any finite group `G` acting on a commutative `R`-algebra `B` by `R`-algebra automorphisms,
`ringKrullDim (FixedPoints.subalgebra R B G) = ringKrullDim B`. -/
@[simp]
theorem ringKrullDim_subalgebra [Algebra R B] [SMulCommClass G R B] :
    ringKrullDim (FixedPoints.subalgebra R B G) = ringKrullDim B :=
  (Algebra.IsInvariant.ringKrullDim_eq G).symm

end FiniteGroupSpecializations

end FixedPoints

/-! ### Canonical cuspidal subalgebra `ℚ[X^2, X^3] ⊆ ℚ[X]` -/

namespace Polynomial

/-- The cuspidal subalgebra `{p ∈ ℚ[X] | p.coeff 1 = 0} ⊆ ℚ[X]`, coordinate ring of the affine
plane cuspidal cubic `y^2 = x^3` over `ℚ`. -/
noncomputable def cuspidalSubalgebra : Subalgebra ℚ ℚ[X] where
  carrier := {p : ℚ[X] | p.coeff 1 = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p.coeff 1 = 0 := hp
    have hq' : q.coeff 1 = 0 := hq
    change (p * q).coeff 1 = 0
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [hp', hq']
  one_mem' := by
    change (1 : ℚ[X]).coeff 1 = 0
    simp [coeff_one]
  add_mem' {p q} hp hq := by
    change (p + q).coeff 1 = 0
    rw [coeff_add, hp, hq, add_zero]
  zero_mem' := coeff_zero 1
  algebraMap_mem' r := by
    change (algebraMap ℚ ℚ[X] r).coeff 1 = 0
    simp

/-- Carrier characterization of `Polynomial.cuspidalSubalgebra`. -/
theorem cuspidalSubalgebra_def :
    (cuspidalSubalgebra : Set ℚ[X]) = {p : ℚ[X] | p.coeff 1 = 0} :=
  rfl

/-- A rational polynomial belongs to `cuspidalSubalgebra` if and only if its linear coefficient
`p.coeff 1` vanishes. -/
@[simp, grind =]
theorem mem_cuspidalSubalgebra_iff {p : ℚ[X]} :
    p ∈ cuspidalSubalgebra ↔ p.coeff 1 = 0 :=
  Iff.rfl

/-- Every monomial `X ^ n` with `n ≠ 1` lies in `cuspidalSubalgebra`. -/
theorem X_pow_mem_cuspidalSubalgebra {n : ℕ} (hn : n ≠ 1) :
    (X ^ n : ℚ[X]) ∈ cuspidalSubalgebra := by
  simp [coeff_X_pow, hn.symm]

/-- The linear indeterminate `X : ℚ[X]` does not belong to `cuspidalSubalgebra`. -/
theorem X_notMem_cuspidalSubalgebra : (X : ℚ[X]) ∉ cuspidalSubalgebra := by
  simp

private lemma X_pow_mem_adjoin_sq_cube :
    ∀ {n : ℕ}, n ≠ 1 → (X ^ n : ℚ[X]) ∈ Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X]) := by
  intro n hn
  match n with
  | 0 => simp
  | 1 => exact False.elim (hn rfl)
  | 2 => exact Algebra.subset_adjoin (by simp)
  | 3 => exact Algebra.subset_adjoin (by simp)
  | m + 4 =>
    have hm : (X ^ (m + 2) : ℚ[X]) ∈ Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X]) :=
      X_pow_mem_adjoin_sq_cube (by omega)
    have h2 : (X ^ 2 : ℚ[X]) ∈ Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X]) :=
      Algebra.subset_adjoin (by simp)
    have heq : (X ^ (m + 4) : ℚ[X]) = X ^ (m + 2) * X ^ 2 := by ring
    rw [heq]
    exact mul_mem hm h2

/-- The cuspidal subalgebra `{p ∈ ℚ[X] | p.coeff 1 = 0}` coincides with the `ℚ`-subalgebra
`ℚ[X^2, X^3]` generated by `X^2` and `X^3`. -/
theorem cuspidalSubalgebra_eq_adjoin :
    cuspidalSubalgebra = Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X]) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · intro p hp
    rw [p.as_sum_support_C_mul_X_pow]
    refine sum_mem fun i hi ↦ ?_
    have hi1 : i ≠ 1 := by
      rintro rfl
      exact (mem_support_iff.mp hi) hp
    have hC : (C (p.coeff i) : ℚ[X]) ∈ Algebra.adjoin ℚ ({X ^ 2, X ^ 3} : Set ℚ[X]) :=
      Subalgebra.algebraMap_mem _ (p.coeff i)
    exact mul_mem hC (X_pow_mem_adjoin_sq_cube hi1)
  · rintro p (rfl | rfl) <;> simp

end Polynomial

/-! ### Sharpness of kernel nilpotence and non-normal cuspidal separation witness -/

namespace Ring

section KernelSharpness

/-- Trivial `PUnit` action on `ZMod 2` making `ℤ → ZMod 2` a finite-group invariant extension. -/
scoped instance instMulSemiringActionPUnitZModTwo : MulSemiringAction PUnit (ZMod 2) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Scalar commutation of `PUnit` and `ℤ` on `ZMod 2`. -/
scoped instance instSMulCommClassPUnitIntZModTwo : SMulCommClass PUnit ℤ (ZMod 2) :=
  ⟨fun _ _ _ ↦ rfl⟩

/-- Surjectivity of `ℤ → ZMod 2` makes it an invariant extension under the trivial group `PUnit`. -/
scoped instance instIsInvariantIntZModTwoPUnit : Algebra.IsInvariant ℤ (ZMod 2) PUnit :=
  ⟨fun b _ ↦ ⟨b.val, by simp⟩⟩

/-- For the surjective invariant extension `ℤ → ZMod 2`, the kernel `(2)` is not contained in
`nilradical ℤ = ⊥`. -/
theorem ker_algebraMap_int_zmod_two_not_le_nilradical :
    ¬ RingHom.ker (algebraMap ℤ (ZMod 2)) ≤ nilradical ℤ := by
  intro hle
  have h2 : (2 : ℤ) ∈ RingHom.ker (algebraMap ℤ (ZMod 2)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr dvd_rfl
  obtain ⟨n, hn⟩ := hle h2
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hn

/-- **Failure of Going-Down without `ker ≤ nilradical`.** Even though `ℤ → ZMod 2` is a finite-group
invariant extension under `PUnit`, `¬ Algebra.HasGoingDown ℤ (ZMod 2)` because `(0) < (2)` in
`Spec(ℤ)` cannot lift below `(0) ∈ Spec(ZMod 2)`. -/
theorem not_hasGoingDown_int_zmod_two : ¬ Algebra.HasGoingDown ℤ (ZMod 2) := by
  intro h
  have hpQ : (⊥ : Ideal ℤ) < (⊥ : Ideal (ZMod 2)).under ℤ := by
    refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal (ZMod 2)).under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_bot]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr dvd_rfl
    rw [← heq, Ideal.mem_bot] at h2
    omega
  obtain ⟨P, hPQ, -, hPo⟩ :=
    Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (p := (⊥ : Ideal ℤ))
      (⊥ : Ideal (ZMod 2)) hpQ
  exact hpQ.ne (le_bot_iff.mp hPQ ▸ hPo.over)

end KernelSharpness

section CuspidalWitness

/-- Involutive `R`-algebra automorphism of `R[X]` fixing `R` and sending `X ↦ -X`. -/
noncomputable def negVarAlgEquiv (R : Type*) [CommRing R] : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (aeval (-X)) (aeval (-X))
    (AlgHom.ext fun f ↦ DFunLike.congr_fun (by ext; simp :
      (aeval (-X : R[X])).comp (aeval (-X)) = AlgHom.id R R[X]) f)
    (AlgHom.ext fun f ↦ DFunLike.congr_fun (by ext; simp :
      (aeval (-X : R[X])).comp (aeval (-X)) = AlgHom.id R R[X]) f)

/-- Explicit unfolding of `Ring.negVarAlgEquiv`. -/
theorem negVarAlgEquiv_def (R : Type*) [CommRing R] :
    negVarAlgEquiv R =
      AlgEquiv.ofAlgHom (aeval (-X)) (aeval (-X))
        (AlgHom.ext fun f ↦ DFunLike.congr_fun (by ext; simp :
          (aeval (-X : R[X])).comp (aeval (-X)) = AlgHom.id R R[X]) f)
        (AlgHom.ext fun f ↦ DFunLike.congr_fun (by ext; simp :
          (aeval (-X : R[X])).comp (aeval (-X)) = AlgHom.id R R[X]) f) :=
  rfl

/-- Evaluation of `Ring.negVarAlgEquiv R` via `Polynomial.aeval (-X)`. -/
@[simp, grind =]
theorem negVarAlgEquiv_apply {R : Type*} [CommRing R] (f : R[X]) :
    negVarAlgEquiv R f = aeval (-X) f :=
  rfl

/-- Evaluation of `(Ring.negVarAlgEquiv R).symm` via `Polynomial.aeval (-X)`. -/
@[simp, grind =]
theorem negVarAlgEquiv_symm_apply {R : Type*} [CommRing R] (f : R[X]) :
    (negVarAlgEquiv R).symm f = aeval (-X) f :=
  rfl

/-- `Ring.negVarAlgEquiv R` fixes constant polynomials `C r`. -/
theorem negVarAlgEquiv_C {R : Type*} [CommRing R] (r : R) :
    negVarAlgEquiv R (C r) = C r :=
  aeval_C (-X) r

/-- `Ring.negVarAlgEquiv R` negates the indeterminate `X`. -/
theorem negVarAlgEquiv_X (R : Type*) [CommRing R] :
    negVarAlgEquiv R (X : R[X]) = -X :=
  aeval_X (-X)

private lemma negVarAlgEquiv_sq (R : Type*) [CommRing R] :
    ((negVarAlgEquiv R).toRingEquiv : RingAut R[X]) ^ 2 = 1 := by
  rw [sq]
  exact RingEquiv.ext fun f ↦ (negVarAlgEquiv R).left_inv f

/-- Group homomorphism `Multiplicative (ZMod 2) →* RingAut R[X]` sending the generator to the
involutive variable-negation automorphism `X ↦ -X`. -/
noncomputable def zmodTwoNegVarHom (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* RingAut R[X] where
  toFun g := ((negVarAlgEquiv R).toRingEquiv : RingAut R[X]) ^ g.toAdd.val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change ((negVarAlgEquiv R).toRingEquiv : RingAut R[X]) ^ (g₁.toAdd + g₂.toAdd).val =
      ((negVarAlgEquiv R).toRingEquiv : RingAut R[X]) ^ g₁.toAdd.val *
        ((negVarAlgEquiv R).toRingEquiv : RingAut R[X]) ^ g₂.toAdd.val
    rw [← pow_add, ZMod.val_add]
    have hmod := Nat.div_add_mod (g₁.toAdd.val + g₂.toAdd.val) 2
    conv_rhs => rw [← hmod, pow_add, pow_mul, negVarAlgEquiv_sq, one_pow, one_mul]

/-- Explicit unfolding of `Ring.zmodTwoNegVarHom`. -/
theorem zmodTwoNegVarHom_def (R : Type*) [CommRing R] (g : Multiplicative (ZMod 2)) :
    zmodTwoNegVarHom R g = ((negVarAlgEquiv R).toRingEquiv : RingAut R[X]) ^ g.toAdd.val :=
  rfl

/-- `Ring.zmodTwoNegVarHom R` sends the identity element `Multiplicative.ofAdd 0` to `1`. -/
theorem zmodTwoNegVarHom_ofAdd_zero (R : Type*) [CommRing R] :
    zmodTwoNegVarHom R (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  simp [zmodTwoNegVarHom_def]

/-- `Ring.zmodTwoNegVarHom R` sends `Multiplicative.ofAdd 1` to `(negVarAlgEquiv R).toRingEquiv`.
-/
@[simp, grind =]
theorem zmodTwoNegVarHom_ofAdd_one (R : Type*) [CommRing R] :
    zmodTwoNegVarHom R (Multiplicative.ofAdd (1 : ZMod 2)) = (negVarAlgEquiv R).toRingEquiv := by
  change ((negVarAlgEquiv R).toRingEquiv : RingAut R[X]) ^ (1 : ZMod 2).val =
    (negVarAlgEquiv R).toRingEquiv
  have hval : (1 : ZMod 2).val = 1 := rfl
  rw [hval, pow_one]

/-- Involutive `Multiplicative (ZMod 2)` action on `Polynomial cuspidalSubalgebra` fixing
`cuspidalSubalgebra` and negating the polynomial variable. -/
noncomputable scoped instance instMulSemiringActionZModTwoCuspidalPoly :
    MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial cuspidalSubalgebra) :=
  MulSemiringAction.compHom _ (zmodTwoNegVarHom cuspidalSubalgebra)

/-- The `Multiplicative (ZMod 2)`-action on `Polynomial cuspidalSubalgebra` fixes constants `C c`.
-/
@[simp]
theorem zmodTwo_smul_cuspidalPoly_C (g : Multiplicative (ZMod 2)) (c : cuspidalSubalgebra) :
    g • (C c : Polynomial cuspidalSubalgebra) = C c := by
  change (((negVarAlgEquiv cuspidalSubalgebra).toRingEquiv :
    RingAut (Polynomial cuspidalSubalgebra)) ^ g.toAdd.val) (C c) = C c
  have hlt : g.toAdd.val < 2 := g.toAdd.val_lt
  interval_cases g.toAdd.val
  · simp
  · rw [pow_one]
    exact negVarAlgEquiv_C c

/-- The nontrivial element `Multiplicative.ofAdd 1` negates `X` in `Polynomial cuspidalSubalgebra`.
-/
@[simp]
theorem zmodTwo_ofAdd_one_smul_cuspidalPoly_X :
    Multiplicative.ofAdd (1 : ZMod 2) • (X : Polynomial cuspidalSubalgebra) = -X := by
  change zmodTwoNegVarHom cuspidalSubalgebra (Multiplicative.ofAdd (1 : ZMod 2)) X = -X
  rw [zmodTwoNegVarHom_ofAdd_one]
  exact negVarAlgEquiv_X cuspidalSubalgebra

private lemma not_isIntegrallyClosed_of_pow_dvd_pow {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} {n : ℕ} (hn : n ≠ 0) (hdvd : a ^ n ∣ b ^ n) (hndvd : ¬ a ∣ b) :
    ¬ IsIntegrallyClosed R := fun _ ↦
  hndvd ((IsIntegrallyClosed.pow_dvd_pow_iff hn).mp hdvd)

private lemma cuspidal_X_sq_not_dvd_X_cube :
    ¬ (⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩ : cuspidalSubalgebra) ∣
      ⟨X ^ 3, X_pow_mem_cuspidalSubalgebra (by decide)⟩ := by
  rintro ⟨c, hc⟩
  have hmul : (X : ℚ[X]) ^ 2 * (c : ℚ[X]) = X ^ 2 * X := by
    calc (X : ℚ[X]) ^ 2 * (c : ℚ[X]) =
          ((⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩ : cuspidalSubalgebra) * c).val := rfl
      _ = (X : ℚ[X]) ^ 3 := congrArg Subtype.val hc.symm
      _ = X ^ 2 * X := by ring
  exact X_notMem_cuspidalSubalgebra (mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) hmul ▸ c.property)

/-- The cuspidal subring `cuspidalSubalgebra = ℚ[X^2, X^3]` is not integrally closed. -/
theorem not_isIntegrallyClosed_cuspidalSubalgebra : ¬ IsIntegrallyClosed cuspidalSubalgebra := by
  let a : cuspidalSubalgebra := ⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩
  let b : cuspidalSubalgebra := ⟨X ^ 3, X_pow_mem_cuspidalSubalgebra (by decide)⟩
  refine not_isIntegrallyClosed_of_pow_dvd_pow (a := a) (b := b) (n := 2) two_ne_zero ?_
    cuspidal_X_sq_not_dvd_X_cube
  exact ⟨a, Subtype.ext (by simp [a, b]; ring)⟩

/-- **Non-normal cuspidal witness (ambient ring).** The polynomial ring
`Polynomial cuspidalSubalgebra` is a nontrivial reduced integral domain that is not integrally
closed. -/
theorem not_isIntegrallyClosed_polynomial_cuspidalSubalgebra :
    ¬ IsIntegrallyClosed (Polynomial cuspidalSubalgebra) := by
  let a : cuspidalSubalgebra := ⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩
  let b : cuspidalSubalgebra := ⟨X ^ 3, X_pow_mem_cuspidalSubalgebra (by decide)⟩
  have hab : b ^ 2 = a ^ 2 * a := Subtype.ext (by simp [a, b]; ring)
  refine not_isIntegrallyClosed_of_pow_dvd_pow (a := C a) (b := C b) (n := 2) two_ne_zero ?_ ?_
  · exact ⟨C a, by rw [← C_pow, ← C_pow, ← C_mul, hab]⟩
  · rintro ⟨h, hh⟩
    exact cuspidal_X_sq_not_dvd_X_cube ⟨h.coeff 0, by
      simpa using congrArg (fun p : Polynomial cuspidalSubalgebra ↦ p.coeff 0) hh⟩

/-- **Non-normal cuspidal witness (invariant subring).** Under the involutive variable-negation
action of `Multiplicative (ZMod 2)` on `Polynomial cuspidalSubalgebra`, the fixed subring is not
integrally closed. -/
theorem not_isIntegrallyClosed_fixedPoints_polynomial_cuspidalSubalgebra :
    ¬ IsIntegrallyClosed
      (FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2))) := by
  let a₀ : cuspidalSubalgebra := ⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩
  let b₀ : cuspidalSubalgebra := ⟨X ^ 3, X_pow_mem_cuspidalSubalgebra (by decide)⟩
  let a : FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2)) :=
    ⟨C a₀, fun g ↦ zmodTwo_smul_cuspidalPoly_C g a₀⟩
  let b : FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2)) :=
    ⟨C b₀, fun g ↦ zmodTwo_smul_cuspidalPoly_C g b₀⟩
  have hab : b₀ ^ 2 = a₀ ^ 2 * a₀ := Subtype.ext (by simp [a₀, b₀]; ring)
  refine not_isIntegrallyClosed_of_pow_dvd_pow (a := a) (b := b) (n := 2) two_ne_zero ?_ ?_
  · refine ⟨a, Subtype.ext ?_⟩
    change (C b₀ : Polynomial cuspidalSubalgebra) ^ 2 = (C a₀) ^ 2 * C a₀
    rw [← C_pow, ← C_pow, ← C_mul, hab]
  · rintro ⟨h, hh⟩
    exact cuspidal_X_sq_not_dvd_X_cube ⟨h.val.coeff 0, by
      simpa [a, b] using
        congrArg (fun p : Polynomial cuspidalSubalgebra ↦ p.coeff 0) (congrArg Subtype.val hh)⟩

/-- **Non-triviality of the cuspidal invariant extension.** The fixed subring of
`Polynomial cuspidalSubalgebra` under `Multiplicative (ZMod 2)` is a proper subring (`≠ ⊤`). -/
theorem fixedPoints_polynomial_cuspidalSubalgebra_ne_top :
    FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2)) ≠ ⊤ := by
  intro htop
  have hX : (X : Polynomial cuspidalSubalgebra) ∈
      FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2)) :=
    htop ▸ Subring.mem_top _
  have hneg := hX (Multiplicative.ofAdd (1 : ZMod 2))
  rw [zmodTwo_ofAdd_one_smul_cuspidalPoly_X] at hneg
  have hcoeff : (-1 : ℚ) = 1 := by
    have h1 := congrArg (fun p : Polynomial cuspidalSubalgebra ↦ ((p.coeff 1 : ℚ[X]).coeff 0)) hneg
    simpa using h1
  norm_num at hcoeff

/-- **Going-Down over a non-normal invariant base.** Even though neither
`Polynomial cuspidalSubalgebra` nor its `Multiplicative (ZMod 2)`-fixed subring is integrally
closed, the proper invariant extension satisfies `Algebra.HasGoingDown`. -/
theorem hasGoingDown_fixedPoints_polynomial_cuspidalSubalgebra :
    Algebra.HasGoingDown
      (FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2)))
      (Polynomial cuspidalSubalgebra) :=
  inferInstance

/-- Combined witness packaging all separation properties of
`Polynomial cuspidalSubalgebra` and its `Multiplicative (ZMod 2)`-fixed subring: a nontrivial
integral domain with a proper finite-group invariant extension satisfying `Algebra.HasGoingDown`
while both base and top fail `IsIntegrallyClosed`. -/
theorem exists_nonNormal_domain_proper_fixedPoints_hasGoingDown :
    Nontrivial (Polynomial cuspidalSubalgebra) ∧
      IsDomain (Polynomial cuspidalSubalgebra) ∧
      ¬ IsIntegrallyClosed (Polynomial cuspidalSubalgebra) ∧
      ¬ IsIntegrallyClosed
        (FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2))) ∧
      FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2)) ≠ ⊤ ∧
      Algebra.HasGoingDown
        (FixedPoints.subring (Polynomial cuspidalSubalgebra) (Multiplicative (ZMod 2)))
        (Polynomial cuspidalSubalgebra) :=
  ⟨inferInstance, inferInstance, not_isIntegrallyClosed_polynomial_cuspidalSubalgebra,
    not_isIntegrallyClosed_fixedPoints_polynomial_cuspidalSubalgebra,
    fixedPoints_polynomial_cuspidalSubalgebra_ne_top, inferInstance⟩

end CuspidalWitness

end Ring
