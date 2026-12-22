module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# $\delta$-Derivations of Lie Algebras

This module develops the general theory of $\delta$-derivations on Lie algebras over arbitrary
commutative rings:

1. **Lie $\delta$-derivations**: `LieAlgebra.IsDeltaDerivation`
   (`φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆)`) and the `R`-submodule
   `LieAlgebra.deltaDerivationSubmodule R L δ`, bridged directly to
   `NonAssocRing.IsDeltaDerivation` on `CommutatorRing L` and to Mathlib's `LieDerivation R L L`
   at `δ = 1`.
2. **Structural properties**: vanishing of `0`-derivations on perfect Lie algebras
   (`derivedSeries R L 1 = ⊤`), scalar multiples of the identity when `2 * δ = 1`, transport along
   Lie algebra equivalences (`LieAlgebra.deltaDerivationSubmoduleCongr`), and quotient descent to
   `L ⧸ I` for any `φ`-invariant Lie ideal `I` (`LieAlgebra.IsDeltaDerivation.quotientMap`).

## Main declarations

* `LieAlgebra.IsDeltaDerivation`, `LieAlgebra.isDeltaDerivation_iff`,
  `LieAlgebra.deltaDerivationSubmodule`, `LieAlgebra.mem_deltaDerivationSubmodule_iff`,
  `LieAlgebra.toCommutatorRingEnd`, `LieAlgebra.isDeltaDerivation_iff_nonAssocRing`,
  `LieAlgebra.isDeltaDerivation_one_iff_exists_lieDerivation`,
  `LieAlgebra.IsDeltaDerivation.toLieDerivation`,
  `LieAlgebra.IsDeltaDerivation.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top`,
  `LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one`,
  `LieAlgebra.IsDeltaDerivation.conj`, `LieAlgebra.deltaDerivationSubmoduleCongr`,
  `LieAlgebra.IsDeltaDerivation.quotientMap`,
  `LieAlgebra.IsDeltaDerivation.isDeltaDerivation_quotientMap`.
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. $\delta$-Derivations of Lie algebras -/

section Basic

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-linear endomorphism `φ : L →ₗ[R] L` of a Lie `R`-algebra `L` is a *`δ`-derivation*
(for `δ : R`) if `φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆)` for all `x, y : L`. -/
def IsDeltaDerivation (δ : R) (φ : L →ₗ[R] L) : Prop :=
  ∀ x y : L, φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆)

/-- Characterization of `LieAlgebra.IsDeltaDerivation`. -/
@[simp, grind =]
theorem isDeltaDerivation_iff {δ : R} {φ : L →ₗ[R] L} :
    IsDeltaDerivation δ φ ↔ ∀ x y : L, φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆) := Iff.rfl

/-- Apply a `δ`-derivation to a Lie bracket. -/
theorem IsDeltaDerivation.map_lie {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ)
    (x y : L) : φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆) := hφ x y

/-- The zero endomorphism is a `δ`-derivation for every `δ : R`. -/
theorem isDeltaDerivation_zero (δ : R) : IsDeltaDerivation δ (0 : L →ₗ[R] L) :=
  fun _ _ ↦ by simp

/-- The sum of two `δ`-derivations is a `δ`-derivation. -/
theorem IsDeltaDerivation.add {δ : R} {φ ψ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) :
    IsDeltaDerivation δ (φ + ψ) := fun x y ↦ by
  simp only [LinearMap.add_apply, hφ x y, hψ x y, add_lie, lie_add, ← smul_add]
  congr 1
  abel

/-- The negation of a `δ`-derivation is a `δ`-derivation. -/
theorem IsDeltaDerivation.neg {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) :
    IsDeltaDerivation δ (-φ) := fun x y ↦ by
  simp only [LinearMap.neg_apply, hφ x y, neg_lie, lie_neg, ← neg_add, smul_neg]

/-- The difference of two `δ`-derivations is a `δ`-derivation. -/
theorem IsDeltaDerivation.sub {δ : R} {φ ψ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) :
    IsDeltaDerivation δ (φ - ψ) := fun x y ↦ by
  simp only [LinearMap.sub_apply, hφ x y, hψ x y, sub_lie, lie_sub, ← smul_sub]
  congr 1
  abel

/-- A scalar multiple of a `δ`-derivation is a `δ`-derivation. -/
theorem IsDeltaDerivation.smul {δ : R} (r : R) {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) :
    IsDeltaDerivation δ (r • φ) := fun x y ↦ by
  simp only [LinearMap.smul_apply, hφ x y, smul_lie, lie_smul, ← smul_add, smul_comm r δ]

/-- Whenever `2 * δ = 1`, every scalar multiple `c • LinearMap.id` is a `δ`-derivation. -/
theorem IsDeltaDerivation.smul_id_of_two_mul_eq_one {δ : R} (hδ : (2 : R) * δ = 1) (c : R) :
    IsDeltaDerivation δ (c • (LinearMap.id : L →ₗ[R] L)) := fun x y ↦ by
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_lie, lie_smul, ← two_smul R,
    smul_smul]
  have hc : δ * (2 * c) = c := by
    calc δ * (2 * c) = (2 * δ) * c := by ring
      _ = 1 * c := by rw [hδ]
      _ = c := one_mul c
  rw [hc]

variable (R L) in
/-- The `R`-submodule of all `δ`-derivations of a Lie `R`-algebra `L`. -/
def deltaDerivationSubmodule (δ : R) :
    Submodule R (Module.End R L) where
  carrier := {φ | IsDeltaDerivation δ φ}
  zero_mem' := isDeltaDerivation_zero δ
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

variable (R L) in
/-- Carrier set definition of `LieAlgebra.deltaDerivationSubmodule`. -/
theorem deltaDerivationSubmodule_def (δ : R) :
    (deltaDerivationSubmodule R L δ : Set (Module.End R L)) = {φ | IsDeltaDerivation δ φ} := rfl

/-- Membership characterization for `LieAlgebra.deltaDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_deltaDerivationSubmodule_iff {δ : R} {φ : Module.End R L} :
    φ ∈ deltaDerivationSubmodule R L δ ↔ IsDeltaDerivation δ φ := Iff.rfl

/-- View an `R`-linear endomorphism of `L` as an `R`-linear endomorphism of `CommutatorRing L`. -/
def toCommutatorRingEnd (φ : L →ₗ[R] L) : CommutatorRing L →ₗ[R] CommutatorRing L where
  toFun := φ
  map_add' := map_add φ
  map_smul' := map_smul φ

@[simp, grind =]
theorem toCommutatorRingEnd_apply (φ : L →ₗ[R] L) (x : CommutatorRing L) :
    toCommutatorRingEnd φ x = φ x := rfl

/-- Bridge to `NonAssocRing.IsDeltaDerivation` on the commutator nonassociative ring
`CommutatorRing L`. -/
theorem isDeltaDerivation_iff_nonAssocRing {δ : R} {φ : L →ₗ[R] L} :
    IsDeltaDerivation δ φ ↔
      NonAssocRing.IsDeltaDerivation δ (toCommutatorRingEnd φ) := by
  rw [isDeltaDerivation_iff, NonAssocRing.isDeltaDerivation_iff]
  rfl

/-- Package a `1`-derivation of a Lie algebra as a Mathlib `LieDerivation R L L`. -/
def IsDeltaDerivation.toLieDerivation {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation (1 : R) φ) :
    LieDerivation R L L where
  toLinearMap := φ
  leibniz' a b := by
    have h := hφ a b
    rw [one_smul, ← lie_skew (φ a) b] at h
    rw [h]
    abel

/-- Pointwise evaluation of `IsDeltaDerivation.toLieDerivation`. -/
@[simp, grind =]
theorem IsDeltaDerivation.toLieDerivation_apply {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation (1 : R) φ) (x : L) :
    hφ.toLieDerivation x = φ x := rfl

/-- Coercing `IsDeltaDerivation.toLieDerivation` back to `L →ₗ[R] L` recovers `φ`. -/
@[simp]
theorem IsDeltaDerivation.coe_toLieDerivation {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation (1 : R) φ) :
    (hφ.toLieDerivation : L →ₗ[R] L) = φ := rfl

/-- Every Mathlib `LieDerivation R L L` has an underlying `1`-derivation. -/
theorem isDeltaDerivation_one_of_lieDerivation (D : LieDerivation R L L) :
    IsDeltaDerivation (1 : R) (D : L →ₗ[R] L) := fun x y ↦ by
  rw [one_smul]
  change D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆
  rw [D.apply_lie_eq_add x y, add_comm]

/-- An `R`-linear endomorphism is a `1`-derivation if and only if it is the underlying linear map
of a Mathlib `LieDerivation R L L`. -/
theorem isDeltaDerivation_one_iff_exists_lieDerivation {φ : L →ₗ[R] L} :
    IsDeltaDerivation (1 : R) φ ↔ ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = φ :=
  ⟨fun h ↦ ⟨h.toLieDerivation, rfl⟩,
    fun ⟨D, hD⟩ ↦ hD ▸ isDeltaDerivation_one_of_lieDerivation D⟩

/-- On a perfect Lie algebra (`derivedSeries R L 1 = ⊤`), every `0`-derivation vanishes. -/
theorem IsDeltaDerivation.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top
    (hperf : LieAlgebra.derivedSeries R L 1 = ⊤) {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation (0 : R) φ) : φ = 0 := by
  have hker : (LieAlgebra.derivedSeries R L 1).toSubmodule ≤ LinearMap.ker φ := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    simpa [LinearMap.mem_ker] using hφ x y
  rw [hperf, LieSubmodule.top_toSubmodule, top_le_iff] at hker
  exact LinearMap.ker_eq_top.mp hker

end Basic

/-! ### 2. Transport along Lie equivalences and quotient descent -/

section TransportAndQuotient

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Conjugating a `δ`-derivation along a Lie algebra equivalence yields a `δ`-derivation. -/
theorem IsDeltaDerivation.conj (e : L ≃ₗ⁅R⁆ L') {δ : R} {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) :
    IsDeltaDerivation δ (e.toLinearEquiv.conj φ) := fun x y ↦ by
  change e (φ (e.symm ⁅x, y⁆)) = δ • (⁅e (φ (e.symm x)), y⁆ + ⁅x, e (φ (e.symm y))⁆)
  rw [e.symm.map_lie x y, hφ (e.symm x) (e.symm y), map_smul, map_add,
    e.map_lie, e.map_lie, e.apply_symm_apply, e.apply_symm_apply]

/-- Linear equivalence between `δ`-derivation submodules induced by a Lie algebra equivalence. -/
def deltaDerivationSubmoduleCongr (e : L ≃ₗ⁅R⁆ L') (δ : R) :
    deltaDerivationSubmodule R L δ ≃ₗ[R] deltaDerivationSubmodule R L' δ where
  toFun φ := ⟨e.toLinearEquiv.conj φ.val, φ.property.conj e⟩
  invFun ψ := ⟨e.symm.toLinearEquiv.conj ψ.val, ψ.property.conj e.symm⟩
  map_add' _ _ := Subtype.ext (map_add e.toLinearEquiv.conj _ _)
  map_smul' _ _ := Subtype.ext (map_smul e.toLinearEquiv.conj _ _)
  left_inv φ := by
    apply Subtype.ext
    ext x
    change e.symm (e (φ.val (e.symm (e x)))) = φ.val x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv ψ := by
    apply Subtype.ext
    ext x
    change e (e.symm (ψ.val (e (e.symm x)))) = ψ.val x
    rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Pointwise evaluation of `LieAlgebra.deltaDerivationSubmoduleCongr`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleCongr_apply (e : L ≃ₗ⁅R⁆ L') (δ : R)
    (φ : deltaDerivationSubmodule R L δ) (x : L') :
    (deltaDerivationSubmoduleCongr e δ φ : L' →ₗ[R] L') x = e (φ.val (e.symm x)) := rfl

/-- The linear endomorphism of `L ⧸ I` induced by a linear map `φ : L →ₗ[R] L` leaving the Lie
ideal `I` invariant (`I.toSubmodule ≤ I.toSubmodule.comap φ`). -/
def IsDeltaDerivation.quotientMap {I : LieIdeal R L} {φ : L →ₗ[R] L}
    (hI : I.toSubmodule ≤ I.toSubmodule.comap φ) :
    (L ⧸ I) →ₗ[R] (L ⧸ I) :=
  Submodule.mapQ I.toSubmodule I.toSubmodule φ hI

/-- Pointwise evaluation of `IsDeltaDerivation.quotientMap` on `LieSubmodule.Quotient.mk x`. -/
@[simp]
theorem IsDeltaDerivation.quotientMap_mk {I : LieIdeal R L} {φ : L →ₗ[R] L}
    (hI : I.toSubmodule ≤ I.toSubmodule.comap φ) (x : L) :
    IsDeltaDerivation.quotientMap hI (LieSubmodule.Quotient.mk (N := I) x) =
      LieSubmodule.Quotient.mk (N := I) (φ x) := rfl

/-- Pointwise evaluation of `IsDeltaDerivation.quotientMap` on `I.mkQ x`. -/
@[simp]
theorem IsDeltaDerivation.quotientMap_mkQ {I : LieIdeal R L} {φ : L →ₗ[R] L}
    (hI : I.toSubmodule ≤ I.toSubmodule.comap φ) (x : L) :
    IsDeltaDerivation.quotientMap hI (I.mkQ x) = I.mkQ (φ x) := rfl

/-- If `φ` is a `δ`-derivation leaving a Lie ideal `I` invariant, then the induced map on `L ⧸ I`
is again a `δ`-derivation. -/
theorem IsDeltaDerivation.isDeltaDerivation_quotientMap {I : LieIdeal R L} {δ : R}
    {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ)
    (hI : I.toSubmodule ≤ I.toSubmodule.comap φ) :
    IsDeltaDerivation δ (IsDeltaDerivation.quotientMap hI) := by
  intro q₁ q₂
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁
  obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
  rw [← I.mkQ.map_lie x y, quotientMap_mkQ, quotientMap_mkQ, quotientMap_mkQ, hφ x y,
    map_smul, map_add, I.mkQ.map_lie, I.mkQ.map_lie]

end TransportAndQuotient

end LieAlgebra
