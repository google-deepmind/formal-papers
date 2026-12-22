module

public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.RingTheory.Flat.IntegrallyClosed

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Algebra.ZMod

/-!
# Splinter Rings, Trace Splitting, and Cyclically Pure Descent

Building on `Algebra.IsLinearlySplit`, `Algebra.IsPure`, and `RingHom.IsCyclicallyPure` from
`PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity`, the ideal socle functor `Ideal.socle` and
`Ideal.socleMap` from `PaperLib.RingTheory.Artinian.GorensteinSocle`, and
`TauCeti.IsIntegrallyClosed.of_faithfullyFlat` from `TauCeti.RingTheory.Flat.IntegrallyClosed`,
this module develops:

1. **Scalar-tower descent of linear splitting and splinter rings**: if `T` is linearly split over
   `R` along a scalar tower `(R, S, T)`, then `S` is linearly split over `R`
   (`Algebra.IsLinearlySplit.of_tower_left`); for any commutative semiring `R`, the diagonal
   product algebra `R × R` is linearly split over `R` (`Algebra.IsLinearlySplit.prod_self`) and has
   cyclically pure `algebraMap` (`RingHom.isCyclicallyPure_algebraMap_prod_self`). A commutative
   ring `R` is a *splinter* (`Ring.IsSplinter R`) if every module-finite injective commutative
   `R`-algebra is `R`-linearly split, a property that lifts across universes via
   `Module.Finite.small` (`Ring.IsSplinter.isLinearlySplit`) and is invariant under ring
   equivalences (`RingEquiv.isSplinter_iff`).
2. **Fields, integral field trace, and normal domains of equicharacteristic zero**: every field `K`
   is a splinter (`Field.instIsSplinter`, `Ring.isSplinter_rat`). Restricting field trace along an
   integral extension of an integrally closed ring yields the canonical `R`-linear integral trace
   map `Algebra.intTraceMap`, which combines with going-up over `(0)` and normalization by field
   degree to prove that every integrally closed domain of equicharacteristic zero (`Algebra ℚ R`)
   is a splinter (`Algebra.isLinearlySplit_of_isIntegrallyClosed_of_ratAlgebra`,
   `Ring.IsSplinter.of_isIntegrallyClosed_of_ratAlgebra`), with `Polynomial ℚ` furnishing a
   non-field splinter witness (`Polynomial.isSplinter_rat`) and `Ring.zModFourParitySubring`
   furnishing a finite nontrivial non-splinter counterexample
   (`Ring.not_isSplinter_zModFourParitySubring`).
3. **Cyclically pure descent of domains, integral closedness, and quotient/socle embeddings**:
   both `IsDomain` and `IsIntegrallyClosed` descend along cyclically pure ring homomorphisms
   (`RingHom.IsCyclicallyPure.isDomain`, `RingHom.IsCyclicallyPure.isIntegrallyClosed`) and hence
   along pure, linearly split, and faithfully flat algebras (`Algebra.IsPure.isDomain`,
   `Algebra.IsPure.isIntegrallyClosed`, `Algebra.IsLinearlySplit.isDomain`,
   `Algebra.IsLinearlySplit.isIntegrallyClosed`, `Module.FaithfullyFlat.isDomain`, complementing
   `TauCeti.IsIntegrallyClosed.of_faithfullyFlat`). Moreover, for any ideals `I, J ≤ R`, cyclic
   purity makes both the induced quotient map `Ideal.Quotient.mapAlgebraQuotient S I : R ⧸ I →ₗ[R]
   S ⧸ I.map (algebraMap R S)` and its `J`-socle restriction injective
   (`Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure`,
   `Ideal.socleMap_mapAlgebraQuotient_injective_of_isCyclicallyPure`, and their pure, linearly
   split, and faithfully flat specializations).

## Main declarations

* `Algebra.IsLinearlySplit.of_tower_left`, `Algebra.IsLinearlySplit.prod_self`,
  `RingHom.isCyclicallyPure_algebraMap_prod_self`: tower descent of linear splitting and linear
  splitting / cyclic purity of `R → R × R`.
* `Ring.IsSplinter`, `Ring.isSplinter_iff`, `Ring.IsSplinter.isLinearlySplit`,
  `RingEquiv.isSplinter_iff`: splinter rings, universe-polymorphic finite splitting, and
  ring-isomorphism invariance.
* `Field.instIsSplinter`, `Ring.isSplinter_rat`, `Algebra.intTraceMap`,
  `Algebra.isLinearlySplit_of_isIntegrallyClosed_of_ratAlgebra`,
  `Ring.IsSplinter.of_isIntegrallyClosed_of_ratAlgebra`, `Polynomial.isSplinter_rat`: splinter
  theorems for fields and normal `ℚ`-algebra domains, plus field and non-field splinter witnesses.
* `Ring.zModFourParitySubring`, `Ring.nontrivial_zModFourParitySubring`,
  `Algebra.not_isLinearlySplit_zModFourParitySubring`,
  `Ring.not_isSplinter_zModFourParitySubring`: finite nontrivial non-normal counterexample to
  linear splitting and `Ring.IsSplinter`.
* `RingHom.IsCyclicallyPure.isDomain`, `RingHom.IsCyclicallyPure.isIntegrallyClosed`,
  `Algebra.IsPure.isDomain`, `Algebra.IsPure.isIntegrallyClosed`,
  `Algebra.IsLinearlySplit.isDomain`, `Algebra.IsLinearlySplit.isIntegrallyClosed`,
  `Module.FaithfullyFlat.isDomain`: descent of integral domains and integral closedness.
* `Ideal.Quotient.mapAlgebraQuotient`,
  `Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure`,
  `Ideal.Quotient.mapAlgebraQuotient_injective_of_isPure`,
  `Ideal.Quotient.mapAlgebraQuotient_injective_of_isLinearlySplit`,
  `Ideal.Quotient.mapAlgebraQuotient_injective_of_faithfullyFlat`,
  `Ideal.socleMap_mapAlgebraQuotient_injective_of_isCyclicallyPure`,
  `Ideal.socleMap_mapAlgebraQuotient_injective_of_isPure`,
  `Ideal.socleMap_mapAlgebraQuotient_injective_of_isLinearlySplit`,
  `Ideal.socleMap_mapAlgebraQuotient_injective_of_faithfullyFlat`: quotient and ideal-socle
  injectivity under cyclically pure, pure, linearly split, and faithfully flat extensions.
-/

@[expose] public section

universe u v w

/-! ### Linearly split towers and splinter rings -/

section LinearlySplitTowersAndSplinters

/-- Along any scalar tower `(R, S, T)` of algebras over a commutative semiring `R` (with `S`
commutative), if `T` is linearly split over `R`, then `S` is linearly split over `R`. -/
theorem Algebra.IsLinearlySplit.of_tower_left (R : Type u) (S : Type v) (T : Type w)
    [CommSemiring R] [CommSemiring S] [Semiring T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsLinearlySplit R T] :
    Algebra.IsLinearlySplit R S := by
  refine .of_retraction_one
    ((Algebra.IsLinearlySplit.retraction R T).comp (IsScalarTower.toAlgHom R S T).toLinearMap) ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    Algebra.IsLinearlySplit.retraction_one]

namespace Algebra.IsLinearlySplit

/-- For any commutative semiring `R`, the diagonal product algebra `R × R` is `R`-linearly split
via the first coordinate projection `LinearMap.fst R R R`. -/
instance prod_self (R : Type u) [CommSemiring R] :
    Algebra.IsLinearlySplit R (R × R) :=
  .of_retraction_one (LinearMap.fst R R R) rfl

end Algebra.IsLinearlySplit

/-- For any commutative semiring `R`, the diagonal structure homomorphism `algebraMap R (R × R)` is
cyclically pure. -/
theorem RingHom.isCyclicallyPure_algebraMap_prod_self (R : Type u) [CommSemiring R] :
    (algebraMap R (R × R)).IsCyclicallyPure :=
  Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap R (R × R)

/-- A commutative ring `R` is a *splinter* if every module-finite commutative `R`-algebra `S` with
injective structure map `algebraMap R S` is `R`-linearly split. -/
class Ring.IsSplinter (R : Type u) [CommRing R] : Prop where
  /-- Every module-finite injective commutative `R`-algebra in `Type u` is `R`-linearly split. -/
  forall_isLinearlySplit :
    ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
      Function.Injective (algebraMap R S) → Algebra.IsLinearlySplit R S

/-- Unfolding characterization of `Ring.IsSplinter`. -/
@[grind =]
theorem Ring.isSplinter_iff (R : Type u) [CommRing R] :
    Ring.IsSplinter R ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S],
        Function.Injective (algebraMap R S) → Algebra.IsLinearlySplit R S :=
  ⟨fun h ↦ h.forall_isLinearlySplit, fun h ↦ ⟨h⟩⟩

/-- If `R` is a splinter, then every module-finite injective commutative `R`-algebra `S : Type v`
in any universe `v` is `R`-linearly split. -/
theorem Ring.IsSplinter.isLinearlySplit {R : Type u} [CommRing R] [Ring.IsSplinter R]
    (S : Type v) [CommRing S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  have : Small.{u} S := Module.Finite.small R S
  let e : Shrink.{u} S ≃ₐ[R] S := Shrink.algEquiv R S
  have : Module.Finite R (Shrink.{u} S) := Module.Finite.equiv e.symm.toLinearEquiv
  have hinj' : Function.Injective (algebraMap R (Shrink.{u} S)) := by
    intro x y hxy
    apply hinj
    simpa only [AlgEquiv.commutes] using congrArg e hxy
  exact e.isLinearlySplit_iff.mp (Ring.IsSplinter.forall_isLinearlySplit (Shrink.{u} S) hinj')

private lemma isSplinter_of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) [Ring.IsSplinter R] :
    Ring.IsSplinter S where
  forall_isLinearlySplit T _ _ _ hinj := by
    let _ : Algebra R S := e.toRingHom.toAlgebra
    let _ : Algebra R T := ((algebraMap S T).comp e.toRingHom).toAlgebra
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let eLin : R →ₗ[R] S :=
      { toFun := e
        map_add' := map_add e
        map_smul' := fun r x ↦ map_mul e r x }
    have : Module.Finite R S := Module.Finite.of_surjective eLin e.surjective
    have : Module.Finite R T := Module.Finite.trans S T
    have hinjRT : Function.Injective (algebraMap R T) := hinj.comp e.injective
    have : Algebra.IsLinearlySplit R T := Ring.IsSplinter.isLinearlySplit T hinjRT
    let φ : T →ₗ[R] R := Algebra.IsLinearlySplit.retraction R T
    refine .of_retraction_one
      { toFun := fun t ↦ e (φ t)
        map_add' := fun x y ↦ by rw [map_add, map_add]
        map_smul' := fun s t ↦ by
          obtain ⟨r, rfl⟩ := e.surjective s
          have hsmul : e r • t = r • t := by
            rw [Algebra.smul_def, Algebra.smul_def]
            rfl
          rw [hsmul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul] } ?_
    change e (φ 1) = 1
    rw [Algebra.IsLinearlySplit.retraction_one, map_one]

/-- `Ring.IsSplinter` is invariant under ring equivalences across arbitrary universes. -/
theorem RingEquiv.isSplinter_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    Ring.IsSplinter R ↔ Ring.IsSplinter S :=
  ⟨fun _ ↦ isSplinter_of_ringEquiv e, fun _ ↦ isSplinter_of_ringEquiv e.symm⟩

end LinearlySplitTowersAndSplinters

/-! ### Fields, integral trace, equicharacteristic-zero normal domains, and witnesses -/

section FieldsAndCharZeroSplinters

namespace Field

/-- Every field `K` is a splinter, since every injective `K`-algebra map splits `K`-linearly. -/
instance instIsSplinter (K : Type u) [Field K] : Ring.IsSplinter K where
  forall_isLinearlySplit _ _ _ _ hinj := Field.isLinearlySplit_of_injective hinj

end Field

/-- Concrete positive witness on `[Nontrivial]` carriers: `ℚ` is a splinter. -/
theorem Ring.isSplinter_rat : Ring.IsSplinter ℚ :=
  inferInstance

/-- Canonical `R`-linear integral field-trace map `S →ₗ[R] R` obtained by restricting
`Algebra.trace K L` along an integral algebra `S` over an integrally closed ring `R` with fraction
field `K` inside a finite-dimensional field extension `L / K`. -/
noncomputable def Algebra.intTraceMap (R : Type u) (S : Type v) (K : Type w) (L : Type*)
    [CommRing R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [Algebra S L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L] : S →ₗ[R] R where
  toFun s := IsIntegralClosure.mk' R (Algebra.trace K L (IsScalarTower.toAlgHom R S L s))
    (Algebra.isIntegral_trace
      ((Algebra.IsIntegral.isIntegral (R := R) s).map (IsScalarTower.toAlgHom R S L)))
  map_add' x y := by
    apply IsFractionRing.injective R K
    simp
  map_smul' r x := by
    apply IsFractionRing.injective R K
    simp only [IsIntegralClosure.algebraMap_mk', IsScalarTower.coe_toAlgHom', RingHom.id_apply,
      map_mul, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact LinearMap.map_smul_of_tower (Algebra.trace K L) r (algebraMap S L x)

/-- Pointwise defining formula for `Algebra.intTraceMap`. -/
lemma Algebra.intTraceMap_def (R : Type u) (S : Type v) (K : Type w) (L : Type*)
    [CommRing R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [Algebra S L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L] (s : S) :
    Algebra.intTraceMap R S K L s =
      IsIntegralClosure.mk' R (Algebra.trace K L (IsScalarTower.toAlgHom R S L s))
        (Algebra.isIntegral_trace
          ((Algebra.IsIntegral.isIntegral (R := R) s).map (IsScalarTower.toAlgHom R S L))) :=
  rfl

/-- Embedding `Algebra.intTraceMap R S K L s` into the fraction field `K` recovers the field trace
`Algebra.trace K L (algebraMap S L s)`. -/
@[simp, grind =]
theorem Algebra.algebraMap_intTraceMap (R : Type u) (S : Type v) (K : Type w) (L : Type*)
    [CommRing R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [Algebra S L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L] (s : S) :
    algebraMap R K (Algebra.intTraceMap R S K L s) = Algebra.trace K L (algebraMap S L s) := by
  simp only [intTraceMap_def, IsIntegralClosure.algebraMap_mk', IsScalarTower.coe_toAlgHom']

/-- On scalars `algebraMap R S r`, `Algebra.intTraceMap R S K L` multiplies by `Module.finrank K L`.
-/
theorem Algebra.intTraceMap_algebraMap (R : Type u) (S : Type v) (K : Type w) (L : Type*)
    [CommRing R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [Algebra S L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L] (r : R) :
    Algebra.intTraceMap R S K L (algebraMap R S r) = Module.finrank K L • r := by
  apply IsFractionRing.injective R K
  rw [Algebra.algebraMap_intTraceMap, ← IsScalarTower.algebraMap_apply R S L,
    IsScalarTower.algebraMap_apply R K L, Algebra.trace_algebraMap, map_nsmul]

/-- `Algebra.intTraceMap R S K L` maps `1` to `(Module.finrank K L : R)`. -/
@[simp, grind =]
theorem Algebra.intTraceMap_one (R : Type u) (S : Type v) (K : Type w) (L : Type*)
    [CommRing R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [Algebra S L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L] :
    Algebra.intTraceMap R S K L 1 = (Module.finrank K L : R) := by
  simpa only [map_one, nsmul_eq_mul, mul_one] using Algebra.intTraceMap_algebraMap R S K L 1

attribute [local instance] FractionRing.liftAlgebra in
/-- Over an integrally closed integral domain `R` equipped with a `ℚ`-algebra structure, every
module-finite commutative `R`-algebra `S` with injective `algebraMap R S` is `R`-linearly split. -/
theorem Algebra.isLinearlySplit_of_isIntegrallyClosed_of_ratAlgebra
    (R : Type u) (S : Type v) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℚ R]
    [CommRing S] [Algebra R S] [Module.Finite R S] (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  have hle : Ideal.under R (⊥ : Ideal S) ≤ (⊥ : Ideal R) := by
    rw [Ideal.under, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
  obtain ⟨Q, _, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal R) (⊥ : Ideal S) hle
  have hinjQ : Function.Injective (algebraMap R (S ⧸ Q)) := by
    rw [RingHom.injective_iff_ker_eq_bot, IsScalarTower.algebraMap_eq R S (S ⧸ Q),
      ← RingHom.comap_ker, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    exact hQunder
  have : FaithfulSMul R (S ⧸ Q) := (faithfulSMul_iff_algebraMap_injective R (S ⧸ Q)).mpr hinjQ
  have : Algebra.IsLinearlySplit R (S ⧸ Q) := by
    let d := Module.finrank (FractionRing R) (FractionRing (S ⧸ Q))
    have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Module.finrank_pos (R := FractionRing R) (M := FractionRing (S ⧸ Q))).ne'
    refine .of_retraction_one ((algebraMap ℚ R (d : ℚ)⁻¹) •
      Algebra.intTraceMap R (S ⧸ Q) (FractionRing R) (FractionRing (S ⧸ Q))) ?_
    rw [LinearMap.smul_apply, Algebra.intTraceMap_one, smul_eq_mul,
      ← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hd, map_one]
  exact Algebra.IsLinearlySplit.of_tower_left R S (S ⧸ Q)

/-- Every integrally closed integral domain `R` equipped with a `ℚ`-algebra structure is a
splinter. -/
theorem Ring.IsSplinter.of_isIntegrallyClosed_of_ratAlgebra (R : Type u)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℚ R] :
    Ring.IsSplinter R where
  forall_isLinearlySplit S _ _ _ hinj :=
    Algebra.isLinearlySplit_of_isIntegrallyClosed_of_ratAlgebra R S hinj

/-- Concrete non-field `[Nontrivial]` witness for `Ring.IsSplinter`: the polynomial ring
`Polynomial ℚ` is a splinter. -/
theorem Polynomial.isSplinter_rat : Ring.IsSplinter (Polynomial ℚ) :=
  Ring.IsSplinter.of_isIntegrallyClosed_of_ratAlgebra (Polynomial ℚ)

/-- The finite non-normal commutative subring `{(x, y) ∈ ZMod 4 × ZMod 4 | 2 * x = 2 * y}`, used as
a concrete nontrivial counterexample to `Ring.IsSplinter`. -/
def Ring.zModFourParitySubring : Subring (ZMod 4 × ZMod 4) where
  carrier := {p | (2 : ZMod 4) * p.1 = 2 * p.2}
  mul_mem' {a b} (ha : (2 : ZMod 4) * a.1 = 2 * a.2) (hb : (2 : ZMod 4) * b.1 = 2 * b.2) := by
    change (2 : ZMod 4) * (a.1 * b.1) = 2 * (a.2 * b.2)
    calc
      (2 : ZMod 4) * (a.1 * b.1) = ((2 : ZMod 4) * a.1) * b.1 := by ring
      _ = (2 * a.2) * b.1 := by rw [ha]
      _ = a.2 * ((2 : ZMod 4) * b.1) := by ring
      _ = a.2 * (2 * b.2) := by rw [hb]
      _ = 2 * (a.2 * b.2) := by ring
  one_mem' := rfl
  add_mem' {a b} (ha : (2 : ZMod 4) * a.1 = 2 * a.2) (hb : (2 : ZMod 4) * b.1 = 2 * b.2) := by
    change (2 : ZMod 4) * (a.1 + b.1) = 2 * (a.2 + b.2)
    rw [mul_add, ha, hb, ← mul_add]
  zero_mem' := rfl
  neg_mem' {a} (ha : (2 : ZMod 4) * a.1 = 2 * a.2) := by
    change (2 : ZMod 4) * (-a.1) = 2 * (-a.2)
    rw [mul_neg, ha, mul_neg]

/-- Carrier set of `Ring.zModFourParitySubring`. -/
lemma Ring.zModFourParitySubring_def :
    (Ring.zModFourParitySubring : Set (ZMod 4 × ZMod 4)) =
      {p | (2 : ZMod 4) * p.1 = 2 * p.2} :=
  rfl

/-- Membership in `Ring.zModFourParitySubring` means `2 * p.1 = 2 * p.2` in `ZMod 4`. -/
@[simp, grind =]
theorem Ring.mem_zModFourParitySubring_iff {p : ZMod 4 × ZMod 4} :
    p ∈ Ring.zModFourParitySubring ↔ (2 : ZMod 4) * p.1 = 2 * p.2 :=
  Iff.rfl

namespace Ring

/-- `Ring.zModFourParitySubring` is a nontrivial commutative ring (`0 ≠ 1`). -/
scoped instance nontrivial_zModFourParitySubring : Nontrivial Ring.zModFourParitySubring :=
  ⟨⟨0, 1, fun h ↦ (by decide : (0 : ZMod 4) ≠ 1) (congrArg (fun x ↦ x.val.1) h)⟩⟩

end Ring

/-- Concrete negative witness for `Algebra.IsLinearlySplit`: the module-finite inclusion of
`Ring.zModFourParitySubring` into `ZMod 4 × ZMod 4` is not linearly split. -/
theorem Algebra.not_isLinearlySplit_zModFourParitySubring :
    ¬ Algebra.IsLinearlySplit Ring.zModFourParitySubring (ZMod 4 × ZMod 4) := by
  intro hsplit
  let φ := Algebra.IsLinearlySplit.retraction Ring.zModFourParitySubring (ZMod 4 × ZMod 4)
  let a : Ring.zModFourParitySubring := ⟨(2, 2), rfl⟩
  let b : Ring.zModFourParitySubring :=
    ⟨(2, 0), Ring.mem_zModFourParitySubring_iff.mpr (by decide)⟩
  let s : ZMod 4 × ZMod 4 := (1, 0)
  have habs : a • s = algebraMap Ring.zModFourParitySubring (ZMod 4 × ZMod 4) b := by decide
  have hret : a * φ s = b := by
    rw [← smul_eq_mul, ← map_smul, habs, Algebra.IsLinearlySplit.retraction_algebraMap]
  have h1 : (2 : ZMod 4) * (φ s).val.1 = 2 := congrArg (fun x ↦ x.val.1) hret
  have h2 : (2 : ZMod 4) * (φ s).val.2 = 0 := congrArg (fun x ↦ x.val.2) hret
  have hmem : (2 : ZMod 4) * (φ s).val.1 = 2 * (φ s).val.2 :=
    Ring.mem_zModFourParitySubring_iff.mp (φ s).property
  have h20 : (2 : ZMod 4) = 0 := by rw [← h1, hmem, h2]
  exact (by decide : (2 : ZMod 4) ≠ 0) h20

/-- Concrete negative witness on `[Nontrivial]` carriers: `Ring.zModFourParitySubring` is not a
splinter. -/
theorem Ring.not_isSplinter_zModFourParitySubring :
    ¬ Ring.IsSplinter Ring.zModFourParitySubring := by
  intro hspl
  have : Module.Finite Ring.zModFourParitySubring (ZMod 4 × ZMod 4) := ⟨⟨Finset.univ, by simp⟩⟩
  exact Algebra.not_isLinearlySplit_zModFourParitySubring
    (hspl.isLinearlySplit (ZMod 4 × ZMod 4) Ring.zModFourParitySubring.subtype_injective)

end FieldsAndCharZeroSplinters

/-! ### Cyclically pure descent of integral domains and integral closedness -/

section CyclicallyPureDescent

/-- Cyclically pure descent of `IsDomain`: if `φ : R →+* S` is a cyclically pure ring homomorphism
from a commutative ring `R` into an integral domain `S`, then `R` is an integral domain. -/
theorem RingHom.IsCyclicallyPure.isDomain {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsDomain S] {φ : R →+* S} (hφ : φ.IsCyclicallyPure) :
    IsDomain R :=
  hφ.injective.isDomain φ

/-- Cyclically pure descent of `IsIntegrallyClosed`: if `φ : R →+* S` is a cyclically pure ring
homomorphism from a commutative ring `R` into an integrally closed domain `S`, then `R` is
integrally closed. -/
theorem RingHom.IsCyclicallyPure.isIntegrallyClosed {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    {φ : R →+* S} (hφ : φ.IsCyclicallyPure) :
    IsIntegrallyClosed R := by
  have hinj : Function.Injective φ := hφ.injective
  have : IsDomain R := hφ.isDomain
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  have hbK : algebraMap R (FractionRing R) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  let g : FractionRing R →+* FractionRing S := IsFractionRing.map hinj
  have hg_eq : ∀ r : R, g (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (φ r) :=
    fun r ↦ IsLocalization.map_eq _ r
  have hzL : _root_.IsIntegral S (g (algebraMap R (FractionRing R) a /
      algebraMap R (FractionRing R) b)) := by
    obtain ⟨p, hp, hpz⟩ := hz
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hcomp : (algebraMap S (FractionRing S)).comp φ =
        g.comp (algebraMap R (FractionRing R)) :=
      RingHom.ext fun r ↦ (hg_eq r).symm
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpz, map_zero]
  obtain ⟨s, hs⟩ := (isIntegrallyClosed_iff (FractionRing S)).mp inferInstance hzL
  have hbs : φ a = s * φ b := by
    apply IsFractionRing.injective S (FractionRing S)
    have hgb : g (algebraMap R (FractionRing R) b) ≠ 0 := (map_ne_zero_iff g g.injective).mpr hbK
    rw [map_mul, hs, ← hg_eq a, ← hg_eq b, map_div₀, div_mul_cancel₀ _ hgb]
  have ha_mem : a ∈ ((Ideal.span {(b : R)}).map φ).comap φ := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨s, by rw [hbs, mul_comm]⟩
  rw [hφ.comap_map_eq, Ideal.mem_span_singleton] at ha_mem
  obtain ⟨r, rfl⟩ := ha_mem
  exact ⟨r, by rw [map_mul, mul_div_cancel_left₀ _ hbK]⟩

/-- Pure descent of `IsDomain`: if `S` is a pure commutative `R`-algebra that is an integral
domain, then `R` is an integral domain. -/
theorem Algebra.IsPure.isDomain {R : Type u} (S : Type v) [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsPure R S] :
    IsDomain R :=
  (Algebra.IsPure.isCyclicallyPure_algebraMap R S).isDomain

/-- Pure descent of `IsIntegrallyClosed`: if `S` is a pure commutative `R`-algebra that is an
integrally closed domain, then `R` is integrally closed. -/
theorem Algebra.IsPure.isIntegrallyClosed {R : Type u} (S : Type v) [CommRing R] [CommRing S]
    [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Algebra.IsPure R S] :
    IsIntegrallyClosed R :=
  (Algebra.IsPure.isCyclicallyPure_algebraMap R S).isIntegrallyClosed

/-- Linearly split descent of `IsDomain`: if `S` is a linearly split commutative `R`-algebra that
is an integral domain, then `R` is an integral domain. -/
theorem Algebra.IsLinearlySplit.isDomain {R : Type u} (S : Type v) [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [Algebra.IsLinearlySplit R S] :
    IsDomain R :=
  (Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap R S).isDomain

/-- Linearly split descent of `IsIntegrallyClosed`: if `S` is a linearly split commutative
`R`-algebra that is an integrally closed domain, then `R` is integrally closed. -/
theorem Algebra.IsLinearlySplit.isIntegrallyClosed {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Algebra.IsLinearlySplit R S] :
    IsIntegrallyClosed R :=
  (Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap R S).isIntegrallyClosed

/-- Faithfully flat descent of `IsDomain`: if `S` is a faithfully flat commutative `R`-algebra that
is an integral domain, then `R` is an integral domain. -/
theorem Module.FaithfullyFlat.isDomain {R : Type u} (S : Type v) [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [Module.FaithfullyFlat R S] :
    IsDomain R :=
  (Module.FaithfullyFlat.isCyclicallyPure_algebraMap R S).isDomain

end CyclicallyPureDescent

/-! ### Quotient and ideal-socle injectivity under cyclically pure extensions -/

section QuotientAndSocleInjectivity

variable {R : Type u} (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The canonical `R`-linear map `(R ⧸ I) →ₗ[R] S ⧸ I.map (algebraMap R S)` induced by
`algebraMap R S` for an ideal `I` of `R`. -/
def Ideal.Quotient.mapAlgebraQuotient (I : Ideal R) :
    (R ⧸ I) →ₗ[R] S ⧸ I.map (algebraMap R S) :=
  Submodule.liftQ I
    ((Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).toLinearMap ∘ₗ Algebra.linearMap R S)
    fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Algebra.linearMap_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem (algebraMap R S) hr

/-- Explicit `Submodule.liftQ` formula for `Ideal.Quotient.mapAlgebraQuotient`. -/
lemma Ideal.Quotient.mapAlgebraQuotient_def (I : Ideal R) :
    Ideal.Quotient.mapAlgebraQuotient S I =
      Submodule.liftQ I
        ((Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).toLinearMap ∘ₗ Algebra.linearMap R S)
        (fun r hr ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            Ideal.Quotient.mkₐ_eq_mk, Algebra.linearMap_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem (algebraMap R S) hr) :=
  rfl

/-- `Ideal.Quotient.mapAlgebraQuotient S I` maps the residue class of `r` to that of
`algebraMap R S r`. -/
@[simp, grind =]
theorem Ideal.Quotient.mapAlgebraQuotient_mk (I : Ideal R) (r : R) :
    Ideal.Quotient.mapAlgebraQuotient S I (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) :=
  rfl

/-- If `algebraMap R S` is cyclically pure, then for every ideal `I` of `R` the canonical quotient
map `Ideal.Quotient.mapAlgebraQuotient S I` is injective. -/
theorem Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure
    (hpure : (algebraMap R S).IsCyclicallyPure) (I : Ideal R) :
    Function.Injective (Ideal.Quotient.mapAlgebraQuotient S I) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.mem_ker, Ideal.Quotient.mapAlgebraQuotient_mk, Ideal.Quotient.eq_zero_iff_mem,
    hpure.mem_map_iff] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

/-- For a pure commutative `R`-algebra `S`, `Ideal.Quotient.mapAlgebraQuotient S I` is injective
for every ideal `I` of `R`. -/
theorem Ideal.Quotient.mapAlgebraQuotient_injective_of_isPure [Algebra.IsPure R S] (I : Ideal R) :
    Function.Injective (Ideal.Quotient.mapAlgebraQuotient S I) :=
  Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (Algebra.IsPure.isCyclicallyPure_algebraMap R S) I

/-- For a linearly split commutative `R`-algebra `S`, `Ideal.Quotient.mapAlgebraQuotient S I` is
injective for every ideal `I` of `R`. -/
theorem Ideal.Quotient.mapAlgebraQuotient_injective_of_isLinearlySplit
    [Algebra.IsLinearlySplit R S] (I : Ideal R) :
    Function.Injective (Ideal.Quotient.mapAlgebraQuotient S I) :=
  Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap R S) I

/-- For a faithfully flat commutative `R`-algebra `S`, `Ideal.Quotient.mapAlgebraQuotient S I` is
injective for every ideal `I` of `R`. -/
theorem Ideal.Quotient.mapAlgebraQuotient_injective_of_faithfullyFlat
    [Module.FaithfullyFlat R S] (I : Ideal R) :
    Function.Injective (Ideal.Quotient.mapAlgebraQuotient S I) :=
  Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (Module.FaithfullyFlat.isCyclicallyPure_algebraMap R S) I

/-- If `algebraMap R S` is cyclically pure, then for any ideals `J` and `I` of `R`, the induced map
on `J`-socles `J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)` is injective. -/
theorem Ideal.socleMap_mapAlgebraQuotient_injective_of_isCyclicallyPure
    (hpure : (algebraMap R S).IsCyclicallyPure) (J I : Ideal R) :
    Function.Injective (J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)) :=
  J.socleMap_injective_of_injective
    (Ideal.Quotient.mapAlgebraQuotient_injective_of_isCyclicallyPure S hpure I)

/-- For a pure commutative `R`-algebra `S` and ideals `J, I` of `R`, the induced map on `J`-socles
`J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)` is injective. -/
theorem Ideal.socleMap_mapAlgebraQuotient_injective_of_isPure
    [Algebra.IsPure R S] (J I : Ideal R) :
    Function.Injective (J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)) :=
  Ideal.socleMap_mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (Algebra.IsPure.isCyclicallyPure_algebraMap R S) J I

/-- For a linearly split commutative `R`-algebra `S` and ideals `J, I` of `R`, the induced map on
`J`-socles `J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)` is injective. -/
theorem Ideal.socleMap_mapAlgebraQuotient_injective_of_isLinearlySplit
    [Algebra.IsLinearlySplit R S] (J I : Ideal R) :
    Function.Injective (J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)) :=
  Ideal.socleMap_mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap R S) J I

/-- For a faithfully flat commutative `R`-algebra `S` and ideals `J, I` of `R`, the induced map on
`J`-socles `J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)` is injective. -/
theorem Ideal.socleMap_mapAlgebraQuotient_injective_of_faithfullyFlat
    [Module.FaithfullyFlat R S] (J I : Ideal R) :
    Function.Injective (J.socleMap (Ideal.Quotient.mapAlgebraQuotient S I)) :=
  Ideal.socleMap_mapAlgebraQuotient_injective_of_isCyclicallyPure S
    (Module.FaithfullyFlat.isCyclicallyPure_algebraMap R S) J I

end QuotientAndSocleInjectivity
