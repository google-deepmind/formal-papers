module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Denumerable
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Ideal.Cotangent.Span
import TauCeti.RingTheory.LocalRing.Localization

/-!
# Functorial Cotangent and Tangent Spaces, Derivation Duality, and Local Surjectivity

This module develops functorial cotangent/tangent spaces, derivation duality, unconditional
Nakayama local surjectivity, and minimal module generating tuples over commutative local rings:
1. **Functorial cotangent maps, base-changed cotangent maps, and Zariski tangent spaces**
   (`IsLocalRing.CotangentSpace`, `IsLocalRing.TangentSpace`): `CotangentSpace.map f` is the
   `ResidueField.map f`-semilinear cotangent map induced by a local ring homomorphism `f : R →+* S`,
   with identity/composition functoriality, ring-isomorphism transport `CotangentSpace.mapEquiv`,
   scalar-extended `ResidueField S`-linear map `CotangentSpace.baseChangeMap R S`, maximal-ideal
   generation equivalences under `(maximalIdeal S).FG`, and contravariant `TangentSpace.pullback`.
2. **Universal Taylor derivation and Zariski tangent duality** (`IsLocalRing`): when
   `algebraMap k (ResidueField R)` is surjective over a field `k`, `taylorCotangentDerivation` is
   the universal Taylor `k`-derivation into `CotangentSpace R` and `tangentSpaceDerivEquiv` is the
   canonical `ResidueField R`-linear equivalence
   `TangentSpace R ≃ₗ[ResidueField R] Derivation k R (ResidueField R)`.
3. **Unconditional Nakayama local surjectivity criterion and non-finite sharpness**: without
   Noetherian hypotheses on `R` or `S`, a module-finite local algebra map `algebraMap R S` is
   surjective iff both `ResidueField.map (algebraMap R S)` and `CotangentSpace.map (algebraMap R S)`
   are surjective; `ratPolyLocToPowerSeries` (`ℚ[X]_(X) →+* ℚ⟦X⟧`) proves sharpness when
   module-finiteness is omitted.
4. **Minimal generating tuples over commutative local rings**: for `M` finite over `R` and
   `v : Fin n → M`, `v` spans `M` iff `1 ⊗ₜ v i` spans `ResidueField R ⊗[R] M`, giving `finrank ≤ n`
   with equality iff the residual images are linearly independent (equivalently, form a basis),
   accompanied by `[Nontrivial]` witnesses on `DualNumber ℚ`.

## Main declarations
* `IsLocalRing.CotangentSpace.map`, `IsLocalRing.CotangentSpace.mapEquiv`,
  `IsLocalRing.CotangentSpace.baseChangeMap`, `IsLocalRing.TangentSpace`,
  `IsLocalRing.TangentSpace.pullback`, `IsLocalRing.taylorCotangentDerivation`,
  `IsLocalRing.tangentSpaceDerivEquiv`
* `IsLocalRing.map_maximalIdeal_eq_iff_span_range_cotangentSpaceMap_eq_top`,
  `IsLocalRing.map_maximalIdeal_eq_iff_baseChangeMap_surjective`,
  `IsLocalRing.algebraMap_surjective_iff_residueField_and_cotangentSpace_surjective`,
  `IsLocalRing.ratPolyLocToPowerSeries`, `IsLocalRing.not_surjective_ratPolyLocToPowerSeries`
* `IsLocalRing.span_range_eq_top_iff_span_tmul_eq_top`,
  `IsLocalRing.finrank_residueField_tensorProduct_le_of_span_eq_top`,
  `IsLocalRing.finrank_residueField_tensorProduct_eq_iff_linearIndependent`,
  `IsLocalRing.finrank_residueField_tensorProduct_eq_iff_nonempty_basis`

## References

* Sylvain Brochard, *Independent sequences and freeness criteria*, arXiv:2204.07006 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct
open Polynomial

namespace RingEquiv
/-- Any ring equivalence `e : R ≃+* S` has a local underlying ring homomorphism `e.toRingHom`. -/
instance instIsLocalHomToRingHom {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    IsLocalHom e.toRingHom :=
  inferInstanceAs <| IsLocalHom (e : R →+* S)

end RingEquiv

namespace IsLocalRing

section CotangentFunctoriality
variable {R S U : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [CommRing U] [IsLocalRing U]

namespace ResidueField

/-- `RingHomId` instance for `ResidueField.map (.id R)`. -/
instance instRingHomId : RingHomId (ResidueField.map (RingHom.id R)) where
  eq_id := ResidueField.map_id

/-- `RingHomCompTriple` instance for composing `ResidueField.map` along local homomorphisms. -/
instance instRingHomCompTriple (f : R →+* S) (g : S →+* U)
    [IsLocalHom f] [IsLocalHom g] :
    RingHomCompTriple (ResidueField.map f) (ResidueField.map g) (ResidueField.map (g.comp f)) where
  comp_eq := (ResidueField.map_comp f g).symm

/-- `RingHomInvPair` instance for `ResidueField.map` along a ring equivalence and its inverse. -/
instance instRingHomInvPair (e : R ≃+* S) :
    RingHomInvPair (ResidueField.map e.toRingHom) (ResidueField.map e.symm.toRingHom) where
  comp_eq := by ext x; obtain ⟨r, rfl⟩ := residue_surjective x; simp
  comp_eq₂ := by ext x; obtain ⟨s, rfl⟩ := residue_surjective x; simp

end ResidueField

/-- The functorial `ResidueField.map f`-semilinear cotangent map induced by a local ring
homomorphism `f : R →+* S`, sending `toCotangentSpace R ⟨x, hx⟩` to
`toCotangentSpace S ⟨f x, map_nonunit f x hx⟩`. -/
noncomputable def CotangentSpace.map (f : R →+* S) [IsLocalHom f] :
    CotangentSpace R →ₛₗ[ResidueField.map f] CotangentSpace S :=
  let liftHom : CotangentSpace R →+ CotangentSpace S :=
    QuotientAddGroup.lift ((maximalIdeal R • ⊤ : Submodule R (maximalIdeal R)).toAddSubgroup)
      ((toCotangentSpace S).toAddMonoidHom.comp
        { toFun := fun x ↦ ⟨f x.val, map_nonunit f x.val x.property⟩
          map_zero' := Subtype.ext (map_zero f)
          map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val) })
      (fun x hx ↦ by
        simp only [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker, AddMonoidHom.coe_comp,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply,
          LinearMap.toAddMonoidHom_coe, toCotangentSpace_apply, Ideal.toCotangent_eq_zero] at hx ⊢
        rw [Submodule.mem_smul_top_iff, Ideal.smul_eq_mul, ← pow_two] at hx
        exact Ideal.pow_right_mono (map_maximalIdeal_le f) 2
          (Ideal.map_pow f (maximalIdeal R) 2 ▸ Ideal.mem_map_of_mem f hx))
  { toAddHom := liftHom.toAddHom
    map_smul' := fun c v ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective c
      obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
      have hl : liftHom (residue R r • (maximalIdeal R).toCotangent x) =
          toCotangentSpace S ⟨f (r * x.val), map_nonunit f (r * x.val) (r • x).property⟩ := by
        rw [← ResidueField.algebraMap_eq, algebraMap_smul, ← map_smul]; rfl
      have hv0 : liftHom ((maximalIdeal R).toCotangent x) =
          toCotangentSpace S ⟨f x.val, map_nonunit f x.val x.property⟩ := rfl
      have hr : ResidueField.map f (residue R r) • liftHom ((maximalIdeal R).toCotangent x) =
          f r • toCotangentSpace S ⟨f x.val, map_nonunit f x.val x.property⟩ := by
        rw [hv0, ResidueField.map_residue]
        exact algebraMap_smul (ResidueField S) (f r)
          (toCotangentSpace S ⟨f x.val, map_nonunit f x.val x.property⟩)
      change liftHom (residue R r • (maximalIdeal R).toCotangent x) =
        ResidueField.map f (residue R r) • liftHom ((maximalIdeal R).toCotangent x)
      have hsub : (⟨f (r * x.val), map_nonunit f (r * x.val) (r • x).property⟩ : maximalIdeal S) =
          f r • ⟨f x.val, map_nonunit f x.val x.property⟩ := Subtype.ext (map_mul f r x.val)
      rw [hl, hr, hsub, toCotangentSpace_apply, toCotangentSpace_apply, map_smul] }

/-- `CotangentSpace.map f` sends `toCotangentSpace R x` to
`toCotangentSpace S ⟨f x.1, map_nonunit f x.1 x.2⟩`. -/
@[simp, grind =]
theorem CotangentSpace.map_toCotangentSpace (f : R →+* S) [IsLocalHom f] (x : maximalIdeal R) :
    CotangentSpace.map f (toCotangentSpace R x) =
      toCotangentSpace S ⟨f x.val, map_nonunit f x.val x.property⟩ := rfl

/-- `CotangentSpace.map f` sends `(maximalIdeal R).toCotangent x` to
`(maximalIdeal S).toCotangent ⟨f x.1, map_nonunit f x.1 x.2⟩`. -/
@[simp, grind =]
theorem CotangentSpace.map_toCotangent (f : R →+* S) [IsLocalHom f] (x : maximalIdeal R) :
    CotangentSpace.map f ((maximalIdeal R).toCotangent x) =
      (maximalIdeal S).toCotangent ⟨f x.val, map_nonunit f x.val x.property⟩ := rfl

/-- Functoriality of `CotangentSpace.map` on the identity ring homomorphism. -/
@[simp] theorem CotangentSpace.map_id : CotangentSpace.map (RingHom.id R) = LinearMap.id' := by
  ext v; obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v; rfl

/-- Pointwise action of `CotangentSpace.map (RingHom.id R)` is the identity. -/
@[grind =] theorem CotangentSpace.map_id_apply (v : CotangentSpace R) :
    CotangentSpace.map (RingHom.id R) v = v := by simp

/-- Functoriality of `CotangentSpace.map` with respect to composition of local homomorphisms. -/
theorem CotangentSpace.map_comp (f : R →+* S) (g : S →+* U) [IsLocalHom f] [IsLocalHom g] :
    CotangentSpace.map (g.comp f) = (CotangentSpace.map g).comp (CotangentSpace.map f) := by
  ext v; obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v; rfl

/-- Pointwise functoriality of `CotangentSpace.map` under composition of local homomorphisms. -/
@[simp, grind =]
theorem CotangentSpace.map_map (f : R →+* S) (g : S →+* U) [IsLocalHom f] [IsLocalHom g]
    (v : CotangentSpace R) :
    CotangentSpace.map g (CotangentSpace.map f v) = CotangentSpace.map (g.comp f) v :=
  congr($((CotangentSpace.map_comp f g).symm) v)

/-- A ring isomorphism `e : R ≃+* S` between commutative local rings induces a
`ResidueField.map e.toRingHom`-semilinear equivalence of Zariski cotangent spaces with inverse
`CotangentSpace.map e.symm.toRingHom`. -/
noncomputable def CotangentSpace.mapEquiv (e : R ≃+* S) :
    CotangentSpace R ≃ₛₗ[ResidueField.map e.toRingHom] CotangentSpace S where
  __ := CotangentSpace.map e.toRingHom
  invFun := CotangentSpace.map e.symm.toRingHom
  left_inv v := by
    obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    change toCotangentSpace R ⟨e.symm (e x.val), _⟩ = toCotangentSpace R x; congr 1; ext; simp
  right_inv v := by
    obtain ⟨x, rfl⟩ := (maximalIdeal S).toCotangent_surjective v
    change toCotangentSpace S ⟨e (e.symm x.val), _⟩ = toCotangentSpace S x; congr 1; ext; simp

/-- Forward evaluation of `CotangentSpace.mapEquiv e` agrees with `CotangentSpace.map e.toRingHom`.
-/
@[simp, grind =] theorem CotangentSpace.mapEquiv_apply (e : R ≃+* S) (v : CotangentSpace R) :
    CotangentSpace.mapEquiv e v = CotangentSpace.map e.toRingHom v := rfl

/-- Inverse evaluation of `CotangentSpace.mapEquiv e` agrees with
`CotangentSpace.map e.symm.toRingHom`. -/
@[simp, grind =] theorem CotangentSpace.mapEquiv_symm_apply (e : R ≃+* S) (w : CotangentSpace S) :
    (CotangentSpace.mapEquiv e).symm w = CotangentSpace.map e.symm.toRingHom w := rfl

/-- For a local ring homomorphism `f : R →+* S` into a commutative local ring `S` whose maximal
ideal `maximalIdeal S` is finitely generated, `(maximalIdeal R).map f = maximalIdeal S` holds iff
the `ResidueField S`-linear span of `Set.range (CotangentSpace.map f)` equals `⊤`. -/
theorem map_maximalIdeal_eq_iff_span_range_cotangentSpaceMap_eq_top
    (f : R →+* S) [IsLocalHom f] (hfg : (maximalIdeal S).FG) :
    (maximalIdeal R).map f = maximalIdeal S ↔
      Submodule.span (ResidueField S) (Set.range (CotangentSpace.map f)) = ⊤ := by
  have hrange : Set.range (CotangentSpace.map f) = Set.range (fun x : maximalIdeal R ↦
      (maximalIdeal S).toCotangent ⟨f x.val, map_nonunit f x.val x.property⟩) := by
    ext w; refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨toCotangentSpace R x, hx⟩⟩
    obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v; exact ⟨x, hv⟩
  have hspan_f : Ideal.span (Set.range fun x : maximalIdeal R ↦ f x.val) =
      (maximalIdeal R).map f := by
    rw [Ideal.map, show (f '' (maximalIdeal R : Set R)) =
      Set.range (fun x : maximalIdeal R ↦ f x.val) by ext y; simp]
  rw [hrange]
  refine Iff.trans ?_ (Ideal.span_quotient_range_toCotangent_eq_top_iff (maximalIdeal S)
    (fun x : maximalIdeal R ↦ f x.val) (fun x ↦ map_nonunit f x.val x.property)).symm
  rw [hspan_f]
  refine ⟨fun h ↦ h ▸ le_sup_left, fun h ↦ le_antisymm (map_maximalIdeal_le f) ?_⟩
  apply Submodule.le_of_le_smul_of_le_jacobson hfg (ringJacobson_eq_maximalIdeal S).ge
  rwa [Ideal.smul_eq_mul, ← pow_two]

end CotangentFunctoriality

section BaseChangedCotangentMap
variable (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- Compatible `ResidueField R`-module structure on `CotangentSpace S` induced via
`algebraMap (ResidueField R) (ResidueField S)` for a local `R`-algebra `S`. -/
noncomputable instance instModuleResidueFieldCotangentSpaceOfLocalAlgebra :
    Module (ResidueField R) (CotangentSpace S) :=
  Module.compHom (CotangentSpace S) (algebraMap (ResidueField R) (ResidueField S))

/-- Scalar-tower compatibility between `ResidueField R` and `ResidueField S` on
`CotangentSpace S`. -/
instance instIsScalarTowerResidueFieldCotangentSpaceOfLocalAlgebra :
    IsScalarTower (ResidueField R) (ResidueField S) (CotangentSpace S) :=
  IsScalarTower.of_compHom (ResidueField R) (ResidueField S) (CotangentSpace S)

/-- The scalar-extended `ResidueField S`-linear cotangent map sending `c ⊗ₜ v` to
`c • CotangentSpace.map (algebraMap R S) v`. -/
noncomputable def CotangentSpace.baseChangeMap :
    ResidueField S ⊗[ResidueField R] CotangentSpace R →ₗ[ResidueField S] CotangentSpace S :=
  LinearMap.liftBaseChange (ResidueField S)
    { toAddHom := (CotangentSpace.map (algebraMap R S)).toAddHom
      map_smul' := fun c v ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective c; rw [RingHom.id_apply]
        change CotangentSpace.map (algebraMap R S) (residue R r • v) =
          algebraMap (ResidueField R) (ResidueField S) (residue R r) •
            CotangentSpace.map (algebraMap R S) v
        rw [(CotangentSpace.map (algebraMap R S)).map_smulₛₗ, ResidueField.map_residue,
          ResidueField.algebraMap_residue] }

/-- On a pure tensor `c ⊗ₜ v`, `CotangentSpace.baseChangeMap R S` evaluates to
`c • CotangentSpace.map (algebraMap R S) v`. -/
@[simp, grind =]
theorem CotangentSpace.baseChangeMap_tmul (c : ResidueField S) (v : CotangentSpace R) :
    CotangentSpace.baseChangeMap R S (c ⊗ₜ v) = c • CotangentSpace.map (algebraMap R S) v := rfl

/-- When `(maximalIdeal S).FG`, `(maximalIdeal R).map (algebraMap R S) = maximalIdeal S` holds iff
`CotangentSpace.baseChangeMap R S` is surjective. -/
theorem map_maximalIdeal_eq_iff_baseChangeMap_surjective (hfg : (maximalIdeal S).FG) :
    (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ↔
      Function.Surjective (CotangentSpace.baseChangeMap R S) := by
  rw [map_maximalIdeal_eq_iff_span_range_cotangentSpaceMap_eq_top (algebraMap R S) hfg,
    ← LinearMap.range_eq_top, CotangentSpace.baseChangeMap, LinearMap.range_liftBaseChange]; rfl

end BaseChangedCotangentMap

section ZariskiTangentSpace
universe u
/-- The Zariski tangent space `Hom_{κ(R)}(𝔪_R / 𝔪_R^2, κ(R))` of a commutative local ring `R`. -/
abbrev TangentSpace (R : Type u) [CommRing R] [IsLocalRing R] : Type u :=
  Module.Dual (ResidueField R) (CotangentSpace R)
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
/-- Contravariant semilinear tangent pullback `TangentSpace S →ₛₗ[...] TangentSpace R` along a
local ring homomorphism `f : R →+* S` with surjective `ResidueField.map f`. -/
noncomputable def TangentSpace.pullback (f : R →+* S) [IsLocalHom f]
    (hf : Function.Surjective (ResidueField.map f)) :
    TangentSpace S →ₛₗ[(RingEquiv.ofBijective (ResidueField.map f)
      ⟨RingHom.injective _, hf⟩).symm.toRingHom] TangentSpace R where
  toFun θ :=
    { toFun := fun v ↦
        (RingEquiv.ofBijective (ResidueField.map f) ⟨RingHom.injective _, hf⟩).symm
          (θ (CotangentSpace.map f v))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c v ↦ by
        let e := RingEquiv.ofBijective (ResidueField.map f) ⟨RingHom.injective _, hf⟩
        simp only [RingHom.id_apply]
        rw [(CotangentSpace.map f).map_smulₛₗ, θ.map_smul, smul_eq_mul, map_mul, smul_eq_mul]
        congr 1; exact e.symm_apply_apply c }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by
    ext; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- Evaluation of the tangent pullback `TangentSpace.pullback f hf θ` on a cotangent vector `v`. -/
@[simp, grind =] theorem TangentSpace.pullback_apply (f : R →+* S) [IsLocalHom f]
    (hf : Function.Surjective (ResidueField.map f)) (θ : TangentSpace S) (v : CotangentSpace R) :
    TangentSpace.pullback f hf θ v =
      (RingEquiv.ofBijective (ResidueField.map f) ⟨RingHom.injective _, hf⟩).symm
        (θ (CotangentSpace.map f v)) := rfl

end ZariskiTangentSpace

section TaylorDerivationAndDuality
variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

/-- The field isomorphism `k ≃+* ResidueField R` when `algebraMap k (ResidueField R)` is
surjective. -/
noncomputable def residueFieldRingEquivOfSurjective
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) :
    k ≃+* ResidueField R :=
  RingEquiv.ofBijective (algebraMap k (ResidueField R)) ⟨RingHom.injective _, hσ⟩

/-- Definitional characterization of `residueFieldRingEquivOfSurjective` via
`RingEquiv.ofBijective`. -/
theorem residueFieldRingEquivOfSurjective_def
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) :
    residueFieldRingEquivOfSurjective hσ =
      RingEquiv.ofBijective (algebraMap k (ResidueField R)) ⟨RingHom.injective _, hσ⟩ := rfl

/-- Forward evaluation of `residueFieldRingEquivOfSurjective hσ` agrees with
`algebraMap k (ResidueField R)`. -/
@[simp, grind =] theorem residueFieldRingEquivOfSurjective_apply
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) (a : k) :
    residueFieldRingEquivOfSurjective hσ a = algebraMap k (ResidueField R) a := rfl

/-- Applying `algebraMap k (ResidueField R)` to `(residueFieldRingEquivOfSurjective hσ).symm x`
recovers `x`. -/
@[simp, grind =] theorem algebraMap_residueFieldRingEquivOfSurjective_symm
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) (x : ResidueField R) :
    algebraMap k (ResidueField R) ((residueFieldRingEquivOfSurjective hσ).symm x) = x :=
  (residueFieldRingEquivOfSurjective hσ).apply_symm_apply x

/-- Subtracting the lifted residue scalar lands in `maximalIdeal R`. -/
theorem sub_algebraMap_inv_residue_mem_maximalIdeal
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) (r : R) :
    r - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r)) ∈
      maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_sub, ← ResidueField.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply k R (ResidueField R),
    algebraMap_residueFieldRingEquivOfSurjective_symm, sub_self]

/-- The universal Taylor `k`-derivation `δ : Derivation k R (CotangentSpace R)` sending `r` to the
cotangent class of `r - σ⁻¹(r + 𝔪_R) · 1_R`. -/
noncomputable def taylorCotangentDerivation
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) :
    Derivation k R (CotangentSpace R) where
  toFun r := toCotangentSpace R
    ⟨r - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r)),
      sub_algebraMap_inv_residue_mem_maximalIdeal hσ r⟩
  map_add' r₁ r₂ := by
    have hsub : (⟨r₁ + r₂ - algebraMap k R
          ((residueFieldRingEquivOfSurjective hσ).symm (residue R (r₁ + r₂))),
        sub_algebraMap_inv_residue_mem_maximalIdeal hσ (r₁ + r₂)⟩ : maximalIdeal R) =
      ⟨r₁ - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r₁)),
        sub_algebraMap_inv_residue_mem_maximalIdeal hσ r₁⟩ +
      ⟨r₂ - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r₂)),
        sub_algebraMap_inv_residue_mem_maximalIdeal hσ r₂⟩ := by
      ext; simp only [Submodule.coe_add, map_add]; ring
    rw [hsub, map_add]
  map_smul' a r := by
    have ha : (residueFieldRingEquivOfSurjective hσ).symm (residue R (a • r)) =
        a * (residueFieldRingEquivOfSurjective hσ).symm (residue R r) := by
      rw [Algebra.smul_def, map_mul, map_mul]; congr 1
      apply (residueFieldRingEquivOfSurjective hσ).injective
      rw [RingEquiv.apply_symm_apply, ← ResidueField.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k R (ResidueField R)]; rfl
    have hsub : (⟨a • r - algebraMap k R
          ((residueFieldRingEquivOfSurjective hσ).symm (residue R (a • r))),
        sub_algebraMap_inv_residue_mem_maximalIdeal hσ (a • r)⟩ : maximalIdeal R) =
      algebraMap k R a •
        ⟨r - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r)),
          sub_algebraMap_inv_residue_mem_maximalIdeal hσ r⟩ := by
      apply Subtype.ext
      change a • r - algebraMap k R
          ((residueFieldRingEquivOfSurjective hσ).symm (residue R (a • r))) =
        algebraMap k R a *
          (r - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r)))
      rw [ha, map_mul, Algebra.smul_def]; ring
    change toCotangentSpace R _ = a • toCotangentSpace R _
    rw [hsub, toCotangentSpace_apply, toCotangentSpace_apply, map_smul,
      ← IsScalarTower.algebraMap_smul R a]
  map_one_eq_zero' := by
    have h1 : (residueFieldRingEquivOfSurjective hσ).symm (residue R 1) = 1 := by
      rw [map_one, map_one]
    change toCotangentSpace R _ = 0
    rw [toCotangentSpace_apply, Ideal.toCotangent_eq_zero]
    change (1 - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R 1)) : R) ∈ _
    rw [h1, map_one, sub_self]; exact zero_mem _
  leibniz' r₁ r₂ := by
    let e := residueFieldRingEquivOfSurjective hσ
    let m₁ : maximalIdeal R := ⟨r₁ - algebraMap k R (e.symm (residue R r₁)),
      sub_algebraMap_inv_residue_mem_maximalIdeal hσ r₁⟩
    let m₂ : maximalIdeal R := ⟨r₂ - algebraMap k R (e.symm (residue R r₂)),
      sub_algebraMap_inv_residue_mem_maximalIdeal hσ r₂⟩
    change toCotangentSpace R _ = r₁ • toCotangentSpace R m₂ + r₂ • toCotangentSpace R m₁
    have hsmul : ∀ (r : R) (w : CotangentSpace R),
        r • w = algebraMap k R (e.symm (residue R r)) • w := fun r w ↦ by
      rw [← IsScalarTower.algebraMap_smul (ResidueField R) r,
        ← IsScalarTower.algebraMap_smul (ResidueField R) (algebraMap k R _),
        ← IsScalarTower.algebraMap_apply k R (ResidueField R), ResidueField.algebraMap_eq]
      change residue R r • w = e (e.symm (residue R r)) • w; rw [RingEquiv.apply_symm_apply]
    rw [hsmul r₁, hsmul r₂, toCotangentSpace_apply, toCotangentSpace_apply, toCotangentSpace_apply,
      ← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
    change (r₁ * r₂ - algebraMap k R (e.symm (residue R (r₁ * r₂)))) -
      (algebraMap k R (e.symm (residue R r₁)) * m₂.val +
        algebraMap k R (e.symm (residue R r₂)) * m₁.val) ∈ maximalIdeal R ^ 2
    rw [map_mul (residue R), map_mul e.symm, map_mul]
    have hd : (r₁ * r₂ - algebraMap k R (e.symm (residue R r₁)) *
          algebraMap k R (e.symm (residue R r₂))) -
        (algebraMap k R (e.symm (residue R r₁)) * m₂.val +
          algebraMap k R (e.symm (residue R r₂)) * m₁.val) = m₁.val * m₂.val := by
      dsimp only [m₁, m₂]; ring
    rw [hd, pow_two]; exact Ideal.mul_mem_mul m₁.property m₂.property

/-- Definitional formula for `taylorCotangentDerivation hσ` at an element `r : R`. -/
theorem taylorCotangentDerivation_def
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) (r : R) :
    taylorCotangentDerivation hσ r =
      toCotangentSpace R
        ⟨r - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r)),
          sub_algebraMap_inv_residue_mem_maximalIdeal hσ r⟩ := rfl

/-- On `x ∈ maximalIdeal R`, `taylorCotangentDerivation hσ` agrees with `toCotangentSpace R`. -/
@[simp, grind =] theorem taylorCotangentDerivation_apply_of_mem_maximalIdeal
    (hσ : Function.Surjective (algebraMap k (ResidueField R)))
    {x : R} (hx : x ∈ maximalIdeal R) :
    taylorCotangentDerivation hσ x = toCotangentSpace R ⟨x, hx⟩ := by
  have hx0 : residue R x = 0 := (residue_eq_zero_iff x).mpr hx
  change toCotangentSpace R _ = toCotangentSpace R ⟨x, hx⟩; congr 1; ext; simp [hx0]

/-- Canonical `ResidueField R`-linear isomorphism `TangentSpace R ≃ₗ[ResidueField R]
Derivation k R (ResidueField R)` when `algebraMap k (ResidueField R)` is surjective. -/
noncomputable def tangentSpaceDerivEquiv
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) :
    TangentSpace R ≃ₗ[ResidueField R] Derivation k R (ResidueField R) where
  toFun θ := (θ.restrictScalars R).compDer (taylorCotangentDerivation hσ)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun D :=
    let fMax : maximalIdeal R →ₗ[R] ResidueField R :=
      { toFun := fun x ↦ D x.val
        map_add' := fun x y ↦ map_add D x.val y.val
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]; change D (r * x.val) = r • D x.val
          rw [Derivation.leibniz, ← IsScalarTower.algebraMap_smul (ResidueField R) x.val,
            ResidueField.algebraMap_eq, (residue_eq_zero_iff x.val).mpr x.property, zero_smul,
              add_zero] }
    have hfMax : ∀ x y : maximalIdeal R, fMax (x * y) = 0 := fun x y ↦ by
      change D (x.val * y.val) = 0
      rw [Derivation.leibniz, ← IsScalarTower.algebraMap_smul (ResidueField R) x.val,
        ← IsScalarTower.algebraMap_smul (ResidueField R) y.val, ResidueField.algebraMap_eq,
        (residue_eq_zero_iff x.val).mpr x.property, (residue_eq_zero_iff y.val).mpr y.property,
          zero_smul,
        zero_smul, add_zero]
    { toAddHom := (Ideal.Cotangent.lift fMax hfMax).toAddHom
      map_smul' := fun c v ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective c
        rw [RingHom.id_apply, ← ResidueField.algebraMap_eq, algebraMap_smul, algebraMap_smul]
        exact (Ideal.Cotangent.lift fMax hfMax).map_smul r v }
  left_inv θ := by
    ext v; obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    change (θ.restrictScalars R).compDer (taylorCotangentDerivation hσ) x.val =
      θ ((maximalIdeal R).toCotangent x)
    simp [taylorCotangentDerivation_apply_of_mem_maximalIdeal hσ x.property, toCotangentSpace_apply]
  right_inv D := by
    ext r
    change D (r - algebraMap k R ((residueFieldRingEquivOfSurjective hσ).symm (residue R r))) = D r
    rw [map_sub, Derivation.map_algebraMap, sub_zero]

/-- Definitional formula for `tangentSpaceDerivEquiv hσ` via `LinearMap.compDer`. -/
theorem tangentSpaceDerivEquiv_def
    (hσ : Function.Surjective (algebraMap k (ResidueField R))) (θ : TangentSpace R) :
    tangentSpaceDerivEquiv hσ θ = (θ.restrictScalars R).compDer (taylorCotangentDerivation hσ) :=
  rfl

/-- Pointwise evaluation of `tangentSpaceDerivEquiv hσ θ` at `r : R`. -/
@[simp, grind =] theorem tangentSpaceDerivEquiv_apply
    (hσ : Function.Surjective (algebraMap k (ResidueField R)))
    (θ : TangentSpace R) (r : R) :
    tangentSpaceDerivEquiv hσ θ r = θ (taylorCotangentDerivation hσ r) := rfl

/-- The inverse of `tangentSpaceDerivEquiv hσ` evaluates a derivation `D` at `toCotangentSpace R x`
as `D x.1`. -/
@[simp, grind =] theorem tangentSpaceDerivEquiv_symm_toCotangentSpace
    (hσ : Function.Surjective (algebraMap k (ResidueField R)))
    (D : Derivation k R (ResidueField R)) (x : maximalIdeal R) :
    (tangentSpaceDerivEquiv hσ).symm D (toCotangentSpace R x) = D x.val := rfl

/-- The inverse of `tangentSpaceDerivEquiv hσ` evaluates a derivation `D` at
`(maximalIdeal R).toCotangent x` as `D x.1`. -/
@[simp, grind =] theorem tangentSpaceDerivEquiv_symm_toCotangent
    (hσ : Function.Surjective (algebraMap k (ResidueField R)))
    (D : Derivation k R (ResidueField R)) (x : maximalIdeal R) :
    (tangentSpaceDerivEquiv hσ).symm D ((maximalIdeal R).toCotangent x) = D x.val := rfl

end TaylorDerivationAndDuality

section NakayamaLocalSurjectivity
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [Algebra R S] [Module.Finite R S] [IsLocalHom (algebraMap R S)]

/-- **Unconditional Nakayama local surjectivity criterion**: for a local homomorphism
`algebraMap R S` between commutative local rings (not assumed Noetherian) making `S` a finitely
generated `R`-module, `algebraMap R S` is surjective iff both `ResidueField.map (algebraMap R S)`
and `CotangentSpace.map (algebraMap R S)` are surjective. -/
theorem algebraMap_surjective_iff_residueField_and_cotangentSpace_surjective :
    Function.Surjective (algebraMap R S) ↔
      Function.Surjective (ResidueField.map (algebraMap R S)) ∧
        Function.Surjective (CotangentSpace.map (algebraMap R S)) := by
  refine ⟨fun hsurj ↦ ⟨?_, ?_⟩, fun ⟨hres, hcot⟩ ↦ ?_⟩
  · intro y; obtain ⟨s, rfl⟩ := residue_surjective y; obtain ⟨r, rfl⟩ := hsurj s
    exact ⟨residue R r, rfl⟩
  · intro w; obtain ⟨y, rfl⟩ := (maximalIdeal S).toCotangent_surjective w
    obtain ⟨r, hr⟩ := hsurj y.val
    have hrm : r ∈ maximalIdeal R := by
      rw [← maximalIdeal_comap (algebraMap R S), Ideal.mem_comap, hr]; exact y.property
    refine ⟨toCotangentSpace R ⟨r, hrm⟩, ?_⟩
    rw [CotangentSpace.map_toCotangentSpace, toCotangentSpace_apply]; congr 1; ext; exact hr
  · set I : Ideal S := (maximalIdeal R).map (algebraMap R S)
    have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top (map_maximalIdeal_le (algebraMap R S)))
    have : IsLocalRing (S ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
    have : Module.Finite R (S ⧸ I) :=
      .of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
    have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ I) := .of_restrictScalars_finite R _ _
    have : IsNoetherianRing (S ⧸ I) := .of_finite (R ⧸ maximalIdeal R) (S ⧸ I)
    have hmax_quot : maximalIdeal (S ⧸ I) = (maximalIdeal S).map (Ideal.Quotient.mk I) :=
      (map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).symm
    have hsq : maximalIdeal (S ⧸ I) ≤ maximalIdeal (S ⧸ I) ^ 2 := by
      rw [hmax_quot, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]; intro y hy
      obtain ⟨v, hv⟩ := hcot ((maximalIdeal S).toCotangent ⟨y, hy⟩)
      obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
      change toCotangentSpace S ⟨algebraMap R S x.val, _⟩ =
        (maximalIdeal S).toCotangent ⟨y, hy⟩ at hv
      rw [toCotangentSpace_apply, Ideal.toCotangent_eq] at hv; rw [Ideal.mem_comap]
      have hxI : Ideal.Quotient.mk I (algebraMap R S x.val) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap R S) x.property)
      have hdiff := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hv
      rw [map_sub, hxI, zero_sub] at hdiff; simpa using neg_mem hdiff
    have hbot : maximalIdeal (S ⧸ I) = ⊥ := by
      rw [← le_bot_iff]
      apply Submodule.le_of_le_smul_of_le_jacobson (maximalIdeal (S ⧸ I)).fg_of_isNoetherianRing
        (ringJacobson_eq_maximalIdeal (S ⧸ I)).ge
      simpa [pow_two, Ideal.smul_eq_mul] using hsq
    have hm_eq : maximalIdeal S = I := by
      have hcomap : (maximalIdeal (S ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal S := by
        let := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        exact maximalIdeal_comap (Ideal.Quotient.mk I)
      rw [← hcomap, hbot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    change Function.Surjective (Algebra.linearMap R S)
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal R).ge
    rw [Ideal.smul_top_eq_map]; intro s _
    obtain ⟨c, hc⟩ := hres (residue S s); obtain ⟨r, rfl⟩ := residue_surjective c
    rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hm_eq] at hc
    rw [← add_sub_cancel (algebraMap R S r) s]
    exact add_mem (Submodule.mem_sup_left ⟨r, rfl⟩)
      (Submodule.mem_sup_right (by simpa [sub_neg_eq_add] using neg_mem hc))

end NakayamaLocalSurjectivity

section NonFiniteSharpness

/-- Over any field `k`, `Ideal.span {Polynomial.X}` in `Polynomial k` is prime. -/
scoped instance instIsPrimeSpanPolynomialX {k : Type*} [Field k] :
    (Ideal.span {(Polynomial.X : Polynomial k)}).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

/-- The canonical ring homomorphism `ℚ[X]_(X) →+* ℚ⟦X⟧` lifting `Polynomial.coeToPowerSeries`. -/
noncomputable def ratPolyLocToPowerSeries :
    Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)}) →+* PowerSeries ℚ :=
  IsLocalization.lift (M := (Ideal.span {(Polynomial.X : Polynomial ℚ)}).primeCompl)
    (g := Polynomial.coeToPowerSeries.ringHom (R := ℚ))
    (fun y ↦ by
      rcases y with ⟨p, hp⟩
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hp
      rw [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.isUnit_iff_constantCoeff,
        Polynomial.constantCoeff_coe]; exact Ne.isUnit hp)

/-- On the image of a polynomial `p : Polynomial ℚ`, `ratPolyLocToPowerSeries` agrees with coercion
to `PowerSeries ℚ`. -/
@[simp, grind =] theorem ratPolyLocToPowerSeries_algebraMap (p : Polynomial ℚ) :
    ratPolyLocToPowerSeries
        (algebraMap (Polynomial ℚ)
          (Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})) p) =
      (p : PowerSeries ℚ) :=
  IsLocalization.lift_eq _ p

/-- The canonical embedding `ratPolyLocToPowerSeries : ℚ[X]_(X) →+* ℚ⟦X⟧` is local. -/
instance instIsLocalHomRatPolyLocToPowerSeries : IsLocalHom ratPolyLocToPowerSeries :=
  IsLocalization.AtPrime.isLocalHom_lift (Ideal.span {(Polynomial.X : Polynomial ℚ)}) _ <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _

/-- `ratPolyLocToPowerSeries : ℚ[X]_(X) →+* ℚ⟦X⟧` is injective. -/
theorem ratPolyLocToPowerSeries_injective : Function.Injective ratPolyLocToPowerSeries := by
  let P := Ideal.span {(Polynomial.X : Polynomial ℚ)}
  let L := Localization.AtPrime P
  rw [injective_iff_map_eq_zero]; intro z hz
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  have hmul := congr_arg ratPolyLocToPowerSeries (IsLocalization.mk'_spec' L p s)
  rw [map_mul, hz, mul_zero, ratPolyLocToPowerSeries_algebraMap, eq_comm,
    Polynomial.coe_eq_zero_iff] at hmul; simp [hmul]

/-- `ratPolyLocToPowerSeries` induces a bijection on residue fields. -/
theorem bijective_residueFieldMap_ratPolyLocToPowerSeries :
    Function.Bijective (ResidueField.map ratPolyLocToPowerSeries) := by
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := residue_surjective y
  have hmem : f - PowerSeries.C (PowerSeries.constantCoeff f) ∈ maximalIdeal (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X (k := ℚ), Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  refine ⟨residue _ (algebraMap (Polynomial ℚ) _ (Polynomial.C (PowerSeries.constantCoeff f))), ?_⟩
  rw [ResidueField.map_residue, ratPolyLocToPowerSeries_algebraMap, Polynomial.coe_C,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  simpa [sub_neg_eq_add] using neg_mem hmem

/-- `ratPolyLocToPowerSeries` induces a bijection on Zariski cotangent spaces. -/
theorem bijective_cotangentSpaceMap_ratPolyLocToPowerSeries :
    Function.Bijective (CotangentSpace.map ratPolyLocToPowerSeries) := by
  let P : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ)}
  let L : Type := Localization.AtPrime P
  have hmaxL : maximalIdeal L = Ideal.span {algebraMap (Polynomial ℚ) L Polynomial.X} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hsurj : Function.Surjective (CotangentSpace.map ratPolyLocToPowerSeries) := by
    intro w; obtain ⟨y, rfl⟩ := (maximalIdeal (PowerSeries ℚ)).toCotangent_surjective w
    have hy : y.val ∈ Ideal.span {(PowerSeries.X : PowerSeries ℚ)} :=
      (PowerSeries.maximalIdeal_eq_span_X (k := ℚ)) ▸ y.property
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hy
    let c : ℚ := PowerSeries.constantCoeff g
    let xLoc : L := algebraMap (Polynomial ℚ) L (Polynomial.C c * Polynomial.X)
    have hxLoc : xLoc ∈ maximalIdeal L := by
      rw [hmaxL, Ideal.mem_span_singleton]
      exact ⟨algebraMap (Polynomial ℚ) L (Polynomial.C c), by simp [xLoc, mul_comm]⟩
    refine ⟨toCotangentSpace L ⟨xLoc, hxLoc⟩, ?_⟩
    rw [CotangentSpace.map_toCotangentSpace, toCotangentSpace_apply, Ideal.toCotangent_eq]
    have hfx : ratPolyLocToPowerSeries xLoc = PowerSeries.C c * PowerSeries.X := by
      dsimp only [xLoc]
      rw [ratPolyLocToPowerSeries_algebraMap, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]
    change ratPolyLocToPowerSeries xLoc - y.val ∈ maximalIdeal (PowerSeries ℚ) ^ 2
    rw [hfx, hg, PowerSeries.maximalIdeal_eq_span_X (k := ℚ), pow_two]
    have hg_sub : g - PowerSeries.C c ∈ Ideal.span {(PowerSeries.X : PowerSeries ℚ)} := by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
        PowerSeries.constantCoeff_C, sub_self]
    have hmul_mem := Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self (PowerSeries.X : PowerSeries ℚ)) hg_sub
    convert neg_mem hmul_mem using 1; ring
  refine ⟨?_, hsurj⟩; rw [injective_iff_map_eq_zero]; intro v hv
  obtain ⟨⟨xval, hxval⟩, rfl⟩ := (maximalIdeal L).toCotangent_surjective v
  change CotangentSpace.map ratPolyLocToPowerSeries (toCotangentSpace L ⟨xval, hxval⟩) = 0 at hv
  rw [CotangentSpace.map_toCotangentSpace, toCotangentSpace_apply, Ideal.toCotangent_eq_zero] at hv
  change ratPolyLocToPowerSeries xval ∈ maximalIdeal (PowerSeries ℚ) ^ 2 at hv
  rw [PowerSeries.maximalIdeal_eq_span_X (k := ℚ), Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hv
  obtain ⟨p, s, hx_eq⟩ := IsLocalization.exists_mk'_eq P.primeCompl xval
  have hp_dvd : Polynomial.X ^ 2 ∣ p := by
    have hmul := congr_arg ratPolyLocToPowerSeries (IsLocalization.mk'_spec' L p s)
    rw [hx_eq, map_mul, ratPolyLocToPowerSeries_algebraMap,
      ratPolyLocToPowerSeries_algebraMap] at hmul
    have hdvd_ps : (PowerSeries.X : PowerSeries ℚ) ^ 2 ∣ (p : PowerSeries ℚ) :=
      hmul ▸ dvd_mul_of_dvd_right hv _
    rw [PowerSeries.X_pow_dvd_iff] at hdvd_ps; rw [Polynomial.X_pow_dvd_iff]
    exact fun d hd ↦ by simpa [Polynomial.coeff_coe] using hdvd_ps d hd
  obtain ⟨q, rfl⟩ := hp_dvd; rw [Ideal.toCotangent_eq_zero]
  change xval ∈ maximalIdeal L ^ 2
  rw [hmaxL, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← hx_eq]
  exact ⟨IsLocalization.mk' L q s, by rw [← map_pow, IsLocalization.mul_mk'_eq_mk'_of_mul]⟩

/-- `ratPolyLocToPowerSeries : ℚ[X]_(X) →+* ℚ⟦X⟧` is not surjective, proving sharpness of
module-finiteness in `algebraMap_surjective_iff_residueField_and_cotangentSpace_surjective`. -/
theorem not_surjective_ratPolyLocToPowerSeries : ¬ Function.Surjective ratPolyLocToPowerSeries := by
  intro hsurj
  have hpoly : Countable (Polynomial ℚ) :=
    Function.Injective.countable (f := AddMonoidAlgebra.coeff) fun _ _ ↦ AddMonoidAlgebra.ext
  have hloc : Countable (Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial ℚ)})) :=
    Function.Surjective.countable
      (IsLocalization.mk'_surjective (Ideal.span {(Polynomial.X : Polynomial ℚ)}).primeCompl)
  have hps : Countable (PowerSeries ℚ) := Function.Surjective.countable hsurj
  have hinj : Function.Injective
      (fun b : ℕ → Bool ↦ (PowerSeries.mk fun n ↦ if b n then 1 else 0 : PowerSeries ℚ)) := by
    intro b₁ b₂ h; funext n; have hn := congr_arg (PowerSeries.coeff n) h
    simp only [PowerSeries.coeff_mk] at hn
    cases hb₁ : b₁ n <;> cases hb₂ : b₂ n <;> simp [hb₁, hb₂] at hn <;> rfl
  have hbool : Countable (ℕ → Bool) := Function.Injective.countable hinj
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  exact Function.cantor_surjective (fun n ↦ {m | g n m = true}) fun U ↦ by
    classical obtain ⟨n, hn⟩ := hg (fun m ↦ decide (m ∈ U))
    exact ⟨n, Set.ext fun m ↦ by simp [hn]⟩

/-- Packaged sharpness witness for Nakayama local surjectivity on `ℚ[X]_(X) →+* ℚ⟦X⟧`. -/
theorem exists_nonSurjective_localHom_bijective_residueField_and_cotangentSpace :
    Function.Injective ratPolyLocToPowerSeries ∧
      Function.Bijective (ResidueField.map ratPolyLocToPowerSeries) ∧
      Function.Bijective (CotangentSpace.map ratPolyLocToPowerSeries) ∧
      ¬ Function.Surjective ratPolyLocToPowerSeries :=
  ⟨ratPolyLocToPowerSeries_injective, bijective_residueFieldMap_ratPolyLocToPowerSeries,
    bijective_cotangentSpaceMap_ratPolyLocToPowerSeries, not_surjective_ratPolyLocToPowerSeries⟩

end NonFiniteSharpness

section MinimalModuleGenerators
variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] {n : ℕ}
/-- Over a commutative local ring `R`, `v : Fin n → M` spans a finite `R`-module `M` iff
`i ↦ (1 : ResidueField R) ⊗ₜ[R] v i` spans `ResidueField R ⊗[R] M` over `ResidueField R`. -/
theorem span_range_eq_top_iff_span_tmul_eq_top (v : Fin n → M) :
    Submodule.span R (Set.range v) = ⊤ ↔
      Submodule.span (ResidueField R)
        (Set.range fun i ↦ (1 : ResidueField R) ⊗ₜ[R] v i) = ⊤ := by
  rw [← map_tensorProduct_mk_eq_top (M := M) (N := Submodule.span R (Set.range v)),
    Submodule.map_span, ← Set.range_comp,
    ← Submodule.restrictScalars_span R (ResidueField R) Ideal.Quotient.mk_surjective,
    Submodule.restrictScalars_eq_top_iff]; rfl

private theorem finrank_add_finrank_ker_linearCombination_tmul {v : Fin n → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) +
      Module.finrank (ResidueField R)
        (LinearMap.ker (Fintype.linearCombination (ResidueField R)
          fun i ↦ (1 : ResidueField R) ⊗ₜ[R] v i)) = n := by
  let f := Fintype.linearCombination (ResidueField R) fun i ↦ (1 : ResidueField R) ⊗ₜ[R] v i
  have hsurj : LinearMap.range f = ⊤ :=
    (Fintype.range_linearCombination _ _).trans ((span_range_eq_top_iff_span_tmul_eq_top v).mp hv)
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rwa [hsurj, finrank_top, Module.finrank_fin_fun] at hrk

/-- When `v : Fin n → M` spans a finite `R`-module `M`,
`Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) ≤ n`. -/
theorem finrank_residueField_tensorProduct_le_of_span_eq_top {v : Fin n → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) ≤ n :=
  Nat.le.intro (finrank_add_finrank_ker_linearCombination_tmul hv)

/-- For a spanning tuple `v : Fin n → M` of a finite `R`-module `M`,
`Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) = n` holds iff
`i ↦ (1 : ResidueField R) ⊗ₜ[R] v i` is `ResidueField R`-linearly independent. -/
theorem finrank_residueField_tensorProduct_eq_iff_linearIndependent {v : Fin n → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) = n ↔
      LinearIndependent (ResidueField R) (fun i ↦ (1 : ResidueField R) ⊗ₜ[R] v i) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination,
    ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hrk := finrank_add_finrank_ker_linearCombination_tmul hv
  omega

/-- For a spanning tuple `v : Fin n → M` of a finite `R`-module `M`,
`Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) = n` holds iff
`i ↦ (1 : ResidueField R) ⊗ₜ[R] v i` forms a `ResidueField R`-basis of `ResidueField R ⊗[R] M`. -/
theorem finrank_residueField_tensorProduct_eq_iff_nonempty_basis {v : Fin n → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) = n ↔
      Nonempty { b : Module.Basis (Fin n) (ResidueField R) (ResidueField R ⊗[R] M) //
        ∀ i, b i = (1 : ResidueField R) ⊗ₜ[R] v i } := by
  rw [finrank_residueField_tensorProduct_eq_iff_linearIndependent hv]
  have hsp := (span_range_eq_top_iff_span_tmul_eq_top v).mp hv
  exact ⟨fun hli ↦ ⟨⟨Module.Basis.mk hli hsp.ge, fun i ↦ Module.Basis.mk_apply hli hsp.ge i⟩⟩,
    fun ⟨⟨b, hb⟩⟩ ↦ by simpa only [← hb] using b.linearIndependent⟩

end MinimalModuleGenerators

section DualNumberWitnesses
/-- Over any field `k`, `algebraMap k (ResidueField (DualNumber k))` is surjective. -/
theorem surjective_algebraMap_residueField_dualNumber (k : Type*) [Field k] :
    Function.Surjective (algebraMap k (ResidueField (DualNumber k))) := by
  intro c; obtain ⟨x, rfl⟩ := residue_surjective c; refine ⟨x.fst, ?_⟩
  rw [IsScalarTower.algebraMap_apply k (DualNumber k) (ResidueField (DualNumber k)),
    ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal,
    mem_nonunits_iff]
  simp [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.algebraMap_eq_inl]

/-- On `DualNumber ℚ`, both `TangentSpace (DualNumber ℚ)` and
`Derivation ℚ (DualNumber ℚ) (ResidueField (DualNumber ℚ))` are nontrivial. -/
theorem nontrivial_tangentSpace_and_derivation_dualNumber_rat :
    Nontrivial (TangentSpace (DualNumber ℚ)) ∧
      Nontrivial (Derivation ℚ (DualNumber ℚ) (ResidueField (DualNumber ℚ))) := by
  have hsmul_snd : ∀ (z : DualNumber ℚ) (q : ℚ),
      z • algebraMap ℚ (ResidueField (DualNumber ℚ)) q =
        algebraMap ℚ (ResidueField (DualNumber ℚ)) (z.fst * q) := fun z q ↦ by
    rw [map_mul, ← Algebra.smul_def, ← IsScalarTower.algebraMap_smul (DualNumber ℚ) z.fst,
      ← sub_eq_zero, ← sub_smul z (algebraMap ℚ (DualNumber ℚ) z.fst),
      ← IsScalarTower.algebraMap_smul (ResidueField (DualNumber ℚ)),
      ResidueField.algebraMap_eq, (residue_eq_zero_iff _).mpr (by
        simp [mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
          TrivSqZeroExt.algebraMap_eq_inl]), zero_smul]
  let D : Derivation ℚ (DualNumber ℚ) (ResidueField (DualNumber ℚ)) :=
    { toFun := fun x ↦ algebraMap ℚ (ResidueField (DualNumber ℚ)) x.snd
      map_add' := fun x y ↦ by rw [TrivSqZeroExt.snd_add, map_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_mul, add_zero, map_mul]
      map_one_eq_zero' := by
        change algebraMap ℚ (ResidueField (DualNumber ℚ)) (1 : DualNumber ℚ).snd = 0
        rw [TrivSqZeroExt.snd_one, map_zero]
      leibniz' := fun x y ↦ by
        change algebraMap ℚ (ResidueField (DualNumber ℚ)) (x * y).snd =
          x • algebraMap ℚ (ResidueField (DualNumber ℚ)) y.snd +
            y • algebraMap ℚ (ResidueField (DualNumber ℚ)) x.snd
        rw [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          map_add, hsmul_snd x y.snd, hsmul_snd y x.snd, mul_comm y.fst x.snd] }
  have : Nontrivial (Derivation ℚ (DualNumber ℚ) (ResidueField (DualNumber ℚ))) :=
    ⟨⟨D, 0, fun h0 ↦ one_ne_zero <| (map_one (algebraMap ℚ _)).symm.trans <|
      (congr_arg (fun d : Derivation ℚ (DualNumber ℚ) _ ↦ d (TrivSqZeroExt.inr 1)) h0).trans rfl⟩⟩
  let e := tangentSpaceDerivEquiv (surjective_algebraMap_residueField_dualNumber ℚ)
  exact ⟨e.toEquiv.nontrivial, inferInstance⟩

/-- Nontrivial witnesses on `DualNumber ℚ` separating minimal generating tuples (`![1]`),
redundant generating tuples (`![1, ε]`), and non-spanning tuples (`![ε]`). -/
theorem minimal_and_nonMinimal_generator_witnesses_dualNumber_rat :
    (Submodule.span (DualNumber ℚ) (Set.range (fun _ : Fin 1 ↦ (1 : DualNumber ℚ))) = ⊤ ∧
      LinearIndependent (ResidueField (DualNumber ℚ))
        (fun _ : Fin 1 ↦ (1 : ResidueField (DualNumber ℚ)) ⊗ₜ[DualNumber ℚ]
          (1 : DualNumber ℚ))) ∧
    (Submodule.span (DualNumber ℚ)
        (Set.range ![1, (TrivSqZeroExt.inr 1 : DualNumber ℚ)]) = ⊤ ∧
      ¬ LinearIndependent (ResidueField (DualNumber ℚ))
        (fun i : Fin 2 ↦ (1 : ResidueField (DualNumber ℚ)) ⊗ₜ[DualNumber ℚ]
          (![1, (TrivSqZeroExt.inr 1 : DualNumber ℚ)] i))) ∧
    Submodule.span (DualNumber ℚ)
      (Set.range (fun _ : Fin 1 ↦ (TrivSqZeroExt.inr 1 : DualNumber ℚ))) ≠ ⊤ := by
  have hfr : Module.finrank (ResidueField (DualNumber ℚ))
      (ResidueField (DualNumber ℚ) ⊗[DualNumber ℚ] DualNumber ℚ) = 1 := by
    rw [(TensorProduct.AlgebraTensorModule.rid (DualNumber ℚ)
      (ResidueField (DualNumber ℚ)) (ResidueField (DualNumber ℚ))).finrank_eq, Module.finrank_self]
  have hsp1 : Submodule.span (DualNumber ℚ) (Set.range fun _ : Fin 1 ↦ (1 : DualNumber ℚ)) = ⊤ := by
    rw [Set.range_const, Ideal.submodule_span_eq, Ideal.span_singleton_one]
  have hsp2 : Submodule.span (DualNumber ℚ)
      (Set.range ![1, (TrivSqZeroExt.inr 1 : DualNumber ℚ)]) = ⊤ := by
    rw [eq_top_iff]; intro x _
    exact Submodule.mem_span.mpr fun p hp ↦ by simpa using p.smul_mem x (hp ⟨0, rfl⟩)
  have hnsp : Submodule.span (DualNumber ℚ)
      (Set.range (fun _ : Fin 1 ↦ (TrivSqZeroExt.inr 1 : DualNumber ℚ))) ≠ ⊤ := by
    rw [Set.range_const, Ideal.submodule_span_eq, Ne, Ideal.span_singleton_eq_top]
    exact DualNumber.isNilpotent_eps.not_isUnit
  refine ⟨⟨hsp1, (finrank_residueField_tensorProduct_eq_iff_linearIndependent hsp1).mp hfr⟩,
    ⟨hsp2, ?_⟩, hnsp⟩
  rw [← finrank_residueField_tensorProduct_eq_iff_linearIndependent hsp2, hfr]; omega

end DualNumberWitnesses

end IsLocalRing
