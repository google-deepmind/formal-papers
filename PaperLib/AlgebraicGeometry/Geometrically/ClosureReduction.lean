module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.FieldTheory.PurelyInseparable.BaseChange
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Closure Reductions and Field Criteria for Geometric Scheme Properties

Field-extension reduction theorems for an arbitrary scheme morphism `f: X ⟶ Spec (.of k)` over a
field `k` (with zero finiteness, quasi-compactness, or reducedness hypotheses on `X`):

1. **Purely inseparable base change**:
   universal homeomorphisms `Spec K ⟶ Spec k` and pullback component equivalences.
2. **Separable and algebraic closure criteria**:
   descent along surjective and dominant maps; unconditional criteria over separably closed fields;
   4-way `List.TFAE` theorems over `k`; and global fiberwise criteria over any base scheme `S`.
3. **Perfection and perfect-field criteria**: 5-way
   `List.TFAE` for `GeometricallyReduced` (`IsReduced X` over `PerfectField k`) and 4-way
   `List.TFAE` for `GeometricallyIntegral` (`IsIntegral X` over `IsAlgClosed k`, and
   `IsReduced X ∧ GeometricallyIrreducible f` over `PerfectField k`).

## Main declarations

* `AlgebraicGeometry.isUniversalHomeomorphism_Spec_of_isPurelyInseparable`,
  `AlgebraicGeometry.connectedComponentsHomeomorphOfIsPullbackPurelyInseparable`,
  `AlgebraicGeometry.irreducibleComponentsEquivOfIsPullbackPurelyInseparable`
* `AlgebraicGeometry.GeometricallyConnected.of_comp_of_surjective`,
  `AlgebraicGeometry.GeometricallyConnected.of_comp_isDominant`,
  `AlgebraicGeometry.bijOn_preimage_isClopen_of_isSepClosed`,
  `AlgebraicGeometry.geometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed`,
  `AlgebraicGeometry.geometricallyConnected_iff_connectedSpace_of_isSepClosed`,
  `AlgebraicGeometry.GeometricallyConnected.tfae_over_field`,
  `AlgebraicGeometry.GeometricallyIrreducible.tfae_over_field`
* `AlgebraicGeometry.GeometricallyReduced.tfae_over_field`,
  `AlgebraicGeometry.geometricallyReduced_iff_isReduced_of_perfectField`,
  `AlgebraicGeometry.GeometricallyIntegral.tfae_over_field`,
  `AlgebraicGeometry.geometricallyIntegral_iff_isIntegral_of_isAlgClosed`,
  `AlgebraicGeometry.geometricallyIntegral_iff_of_perfectField`
-/

@[expose] public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

private noncomputable abbrev specAlgMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))

/-! ### Purely Inseparable Field Extensions and Universal Homeomorphisms -/

section PurelyInseparable

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]

/-- Purely inseparable `K / k` induces a universal homeomorphism `Spec K ⟶ Spec k`. -/
instance isUniversalHomeomorphism_Spec_of_isPurelyInseparable :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  rw [IsUniversalHomeomorphism.SpecMap_iff]
  refine ⟨Algebra.isIntegral_def.mp inferInstance, fun L _ g₁ g₂ hg ↦ ?_, fun _ ↦
    ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  ext x; exact congr($(IsPurelyInseparable.injective_comp_algebraMap k K L hg) x)

variable (k K) in
/-- `Spec.algebraMap` form of `isUniversalHomeomorphism_Spec_of_isPurelyInseparable`. -/
instance isUniversalHomeomorphism_Spec_algebraMap_of_isPurelyInseparable :
    IsUniversalHomeomorphism (Spec.algebraMap k K) :=
  isUniversalHomeomorphism_Spec_of_isPurelyInseparable

/-- Purely inseparable `K / k` induces a geometrically connected `Spec K ⟶ Spec k`. -/
instance geometricallyConnected_Spec_of_isPurelyInseparable :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance

section PullbackSquare

variable {X Y : Scheme.{u}} {fst : Y ⟶ X} {snd : Y ⟶ Spec (.of K)} {f : X ⟶ Spec (.of k)}
  (H : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
/-- Pullback along purely inseparable `K / k` projects to `X` by a universal homeomorphism. -/
theorem isUniversalHomeomorphism_of_isPullback_of_isPurelyInseparable :
    IsUniversalHomeomorphism fst :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsUniversalHomeomorphism.{u}) H.flip inferInstance

/-- `ConnectedComponents` homeomorphism induced by pullback along purely inseparable `K / k`. -/
noncomputable def connectedComponentsHomeomorphOfIsPullbackPurelyInseparable :
    ConnectedComponents Y ≃ₜ ConnectedComponents X :=
  let _ := isUniversalHomeomorphism_of_isPullback_of_isPurelyInseparable H
  let h := IsUniversalHomeomorphism.isHomeomorph fst
  (h.isOpenMap.isQuotientMap fst.continuous h.surjective).isCoinducing.connectedComponentsHomeomorph
    fun x ↦ by
      obtain ⟨y, rfl⟩ := h.surjective x
      have hpre : fst ⁻¹' {fst y} = {y} := Set.ext fun _ ↦
        ⟨fun hz ↦ h.injective hz, fun hz ↦ congrArg fst (Set.mem_singleton_iff.mp hz)⟩
      exact hpre ▸ isConnected_singleton

/-- The pullback component homeomorphism equals `fst.continuous.connectedComponentsMap`. -/
theorem connectedComponentsHomeomorphOfIsPullbackPurelyInseparable_def (c : ConnectedComponents Y) :
    connectedComponentsHomeomorphOfIsPullbackPurelyInseparable H c =
      fst.continuous.connectedComponentsMap c := rfl

/-- The purely inseparable pullback component homeomorphism sends `.mk y` to `.mk (fst y)`. -/
@[simp, grind =] theorem connectedComponentsHomeomorphOfIsPullbackPurelyInseparable_mk (y : Y) :
    connectedComponentsHomeomorphOfIsPullbackPurelyInseparable H (.mk y) = .mk (fst y) := rfl

/-- The inverse pullback component homeomorphism sends `.mk (fst y)` to `.mk y`. -/
@[simp, grind =] theorem connectedComponentsHomeomorphOfIsPullbackPurelyInseparable_symm_mk
    (y : Y) :
    (connectedComponentsHomeomorphOfIsPullbackPurelyInseparable H).symm (.mk (fst y)) = .mk y :=
  (connectedComponentsHomeomorphOfIsPullbackPurelyInseparable H).injective (by simp)

/-- `irreducibleComponents` equivalence induced by pullback along purely inseparable `K / k`. -/
noncomputable def irreducibleComponentsEquivOfIsPullbackPurelyInseparable :
    irreducibleComponents Y ≃ irreducibleComponents X :=
  let _ := isUniversalHomeomorphism_of_isPullback_of_isPurelyInseparable H
  let h := IsUniversalHomeomorphism.isHomeomorph fst
  (irreducibleComponentsEquivOfIsPreirreducibleFiber fst fst.continuous h.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage h.injective).isPreirreducible)
    h.surjective).symm.toEquiv

/-- The pullback `irreducibleComponents` equivalence sends `Z` to its image `fst '' Z.1`. -/
@[simp, grind =] theorem coe_irreducibleComponentsEquivOfIsPullbackPurelyInseparable
    (Z : irreducibleComponents Y) :
    (irreducibleComponentsEquivOfIsPullbackPurelyInseparable H Z : Set X) = fst '' Z.val := rfl

/-- The inverse pullback `irreducibleComponents` equivalence sends `W` to `fst ⁻¹' W.1`. -/
@[simp, grind =] theorem coe_irreducibleComponentsEquivOfIsPullbackPurelyInseparable_symm
    (W : irreducibleComponents X) :
    ((irreducibleComponentsEquivOfIsPullbackPurelyInseparable H).symm W : Set Y) = fst ⁻¹' W.val :=
  rfl

include H in
/-- Connectedness is invariant under pullback along purely inseparable `K / k`. -/
theorem connectedSpace_iff_of_isPullback_of_isPurelyInseparable :
    ConnectedSpace Y ↔ ConnectedSpace X :=
  let _ := isUniversalHomeomorphism_of_isPullback_of_isPurelyInseparable H
  (IsUniversalHomeomorphism.homeomorph fst).connectedSpace_iff

include H in
/-- Irreducibility is invariant under pullback along purely inseparable `K / k`. -/
theorem irreducibleSpace_iff_of_isPullback_of_isPurelyInseparable :
    IrreducibleSpace Y ↔ IrreducibleSpace X :=
  let _ := isUniversalHomeomorphism_of_isPullback_of_isPurelyInseparable H
  (IsUniversalHomeomorphism.homeomorph fst).irreducibleSpace_iff

end PullbackSquare

section ChosenPullback

variable (K) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- `ConnectedComponents` homeomorphism on `pullback f (Spec K)` for purely inseparable `K / k`. -/
noncomputable def connectedComponentsHomeomorphPullbackPurelyInseparable :
    ConnectedComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ≃ₜ
      ConnectedComponents X :=
  connectedComponentsHomeomorphOfIsPullbackPurelyInseparable (.of_hasPullback f _)

/-- On `pullback f (Spec K)`, the component homeomorphism is induced by `pullback.fst`. -/
theorem connectedComponentsHomeomorphPullbackPurelyInseparable_def
    (c : ConnectedComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    connectedComponentsHomeomorphPullbackPurelyInseparable K f c =
      Continuous.connectedComponentsMap
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).continuous c := rfl

/-- On `pullback f (Spec K)`, the component homeomorphism sends `.mk y` via `pullback.fst`. -/
@[simp, grind =] theorem connectedComponentsHomeomorphPullbackPurelyInseparable_mk
    (y : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    connectedComponentsHomeomorphPullbackPurelyInseparable K f (.mk y) =
      .mk (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) y) := rfl

/-- On `pullback f (Spec K)`, the inverse component homeomorphism inverts `pullback.fst`. -/
@[simp, grind =] theorem connectedComponentsHomeomorphPullbackPurelyInseparable_symm_mk
    (y : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    (connectedComponentsHomeomorphPullbackPurelyInseparable K f).symm
        (.mk (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) y)) = .mk y :=
  connectedComponentsHomeomorphOfIsPullbackPurelyInseparable_symm_mk (.of_hasPullback f _) y

/-- `irreducibleComponents` equivalence on `pullback f (Spec K)` for purely inseparable `K / k`. -/
noncomputable def irreducibleComponentsEquivPullbackPurelyInseparable :
    irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ≃
      irreducibleComponents X :=
  irreducibleComponentsEquivOfIsPullbackPurelyInseparable (.of_hasPullback f _)

/-- On `pullback f (Spec K)`, the `irreducibleComponents` equivalence sends `Z` to its image. -/
@[simp, grind =] theorem coe_irreducibleComponentsEquivPullbackPurelyInseparable
    (Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    (irreducibleComponentsEquivPullbackPurelyInseparable K f Z : Set X) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) '' Z.val := rfl

/-- On `pullback f (Spec K)`, the inverse `irreducibleComponents` equivalence takes preimages. -/
@[simp, grind =] theorem coe_irreducibleComponentsEquivPullbackPurelyInseparable_symm
    (W : irreducibleComponents X) :
    ((irreducibleComponentsEquivPullbackPurelyInseparable K f).symm W :
        Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹' W.val := rfl

/-- `ConnectedSpace` invariance on `pullback f (Spec K)` for purely inseparable `K / k`. -/
theorem connectedSpace_pullback_iff_of_isPurelyInseparable :
    ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔
      ConnectedSpace X :=
  connectedSpace_iff_of_isPullback_of_isPurelyInseparable (.of_hasPullback f _)

/-- `IrreducibleSpace` invariance on `pullback f (Spec K)` for purely inseparable `K / k`. -/
theorem irreducibleSpace_pullback_iff_of_isPurelyInseparable :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔
      IrreducibleSpace X :=
  irreducibleSpace_iff_of_isPullback_of_isPurelyInseparable (.of_hasPullback f _)

end ChosenPullback

end PurelyInseparable

/-! ### Separable and Algebraic Closure Characterizations of Connectedness and Irreducibility -/

section ConnectedAndIrreducible

/-- Geometric connectedness descends along surjective morphisms. -/
theorem GeometricallyConnected.of_comp_of_surjective {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) [Surjective f] [GeometricallyConnected (f ≫ g)] : GeometricallyConnected g := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  have : ConnectedSpace ↥(pullback f (pullback.fst g x)) :=
    (pullbackRightPullbackFstIso g x f).hom.homeomorph.connectedSpace_iff.mpr
      (geometrically_iff_of_isClosedUnderIsomorphisms.mp
        (GeometricallyConnected.geometrically_connectedSpace (f := f ≫ g)) K x)
  exact (pullback.snd f (pullback.fst g x)).surjective.connectedSpace
    (pullback.snd f (pullback.fst g x)).continuous

/-- Geometric connectedness of a composite over a field descends along a dominant morphism. -/
theorem GeometricallyConnected.of_comp_isDominant {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsDominant f] (g : Y ⟶ Spec (.of k)) [GeometricallyConnected (f ≫ g)] :
    GeometricallyConnected g := by
  refine ⟨fun L _ y Z fst snd sq ↦ ?_⟩
  have : ConnectedSpace ↥(pullback f fst) := GeometricallyConnected.geometrically_connectedSpace
    _ _ _ ((IsPullback.of_hasPullback f fst).paste_vert sq)
  have : UniversallyOpen fst := MorphismProperty.of_isPullback sq.flip inferInstance
  have hdense : Dense (Set.range (pullback.snd f fst)) :=
    Scheme.Pullback.range_snd f fst ▸ f.denseRange.preimage fst.isOpenMap
  have hconn : _root_.IsConnected (Set.range (pullback.snd f fst)) := Set.image_univ ▸
    isConnected_univ.image (pullback.snd f fst) (pullback.snd f fst).continuous.continuousOn
  exact connectedSpace_iff_univ.mpr (hdense.closure_eq ▸ hconn.closure)

/-- Over a separably closed field `k`, `f : X ⟶ Spec (.of k)` is geometrically irreducible iff `X`
is irreducible, with zero finiteness or reducedness assumptions on `X`. -/
theorem geometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed {k : Type u} [Field k]
    [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyIrreducible f ↔ IrreducibleSpace X := by
  refine ⟨fun _ ↦ GeometricallyIrreducible.irreducibleSpace_of_subsingleton f, fun hX ↦ ?_⟩
  obtain ⟨x⟩ : Nonempty X := hX.toNonempty
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU; let φ : Spec Γ(X, U) ⟶ X := hU.fromSpec
  have hrng : Set.range φ = (U : Set X) := by
    rw [← Scheme.Hom.coe_opensRange, IsAffineOpen.opensRange_fromSpec]
  have : IsDominant φ := by rw [isDominant_iff, DenseRange, hrng]; exact U.isOpen.dense ⟨x, hxU⟩
  obtain ⟨y, -⟩ : ∃ y : Spec Γ(X, U), φ y = x := by rwa [← Set.mem_range, hrng]
  have : Nonempty ↥(Spec Γ(X, U)) := ⟨y⟩
  have : IrreducibleSpace ↥(Spec Γ(X, U)) := φ.isOpenEmbedding.irreducibleSpace
  have : IrreducibleSpace (PrimeSpectrum Γ(X, U)) := ‹IrreducibleSpace ↥(Spec Γ(X, U))›
  have : GeometricallyIrreducible (φ ≫ f) :=
    TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
  exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant φ f

/-- Over a separably closed field, any morphism from an irreducible scheme to `Spec k` is
geometrically irreducible. -/
instance (priority := low) GeometricallyIrreducible.of_isSepClosed {k : Type u} [Field k]
    [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IrreducibleSpace X] :
    GeometricallyIrreducible f :=
  (geometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed f).mpr inferInstance

/-- Over an algebraically closed field, `f : X ⟶ Spec (.of k)` is geometrically irreducible iff `X`
is irreducible. -/
theorem geometricallyIrreducible_iff_irreducibleSpace_of_isAlgClosed {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyIrreducible f ↔ IrreducibleSpace X :=
  geometricallyIrreducible_iff_irreducibleSpace_of_isSepClosed f

private theorem exists_isClopen_preimage_of_isReduced_of_isAlgClosed {k A L : Type*} [Field k]
    [IsAlgClosed k] [CommRing A] [Algebra k A] [_root_.IsReduced A] [Field L] [Algebra k L]
    {W : Set (PrimeSpectrum (A ⊗[k] L))} (hW : IsClopen W) :
    ∃ V : Set (PrimeSpectrum A), IsClopen V ∧
      W = PrimeSpectrum.comap (algebraMap A (A ⊗[k] L)) ⁻¹' V := by
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hW
  obtain ⟨A₀, hA₀, e₁, he₁⟩ := _root_.TensorProduct.Algebra.exists_of_fg e
  have : Algebra.FiniteType k A₀ := ⟨A₀.fg_top.mpr hA₀⟩
  have : _root_.IsReduced A₀ := isReduced_of_injective A₀.val Subtype.val_injective
  obtain ⟨B, -, e₀, he₀⟩ :=
    _root_.TensorProduct.Algebra.exists_of_fg ((Algebra.TensorProduct.comm k A₀ L) e₁)
  have : IsDomain B := Subalgebra.isDomain B
  let ι : A₀ ⊗[k] B →ₐ[k] A ⊗[k] L := Algebra.TensorProduct.map A₀.val B.val
  let e₀' : A₀ ⊗[k] B := (Algebra.TensorProduct.comm k B A₀) e₀
  have hι_inj : Function.Injective ι := by
    have hcomp : ι = (Algebra.TensorProduct.map (AlgHom.id k A) B.val).comp
        (Algebra.TensorProduct.map A₀.val (AlgHom.id k B)) := by ext <;> rfl
    exact hcomp ▸
      (Module.Flat.lTensor_preserves_injective_linearMap B.val.toLinearMap Subtype.val_injective
        |>.comp <|
        Module.Flat.rTensor_preserves_injective_linearMap A₀.val.toLinearMap Subtype.val_injective)
  have hι_e₀' : ι e₀' = e := by
    have h1 : ((Algebra.TensorProduct.comm k A₀ L).toLinearMap.comp
        ((Algebra.TensorProduct.map (AlgHom.id k A₀) B.val).toLinearMap.comp
          (Algebra.TensorProduct.comm k B A₀).toLinearMap)) =
        LinearMap.rTensor A₀ B.val.toLinearMap := by ext b a; rfl
    have hs : Algebra.TensorProduct.map (AlgHom.id k A₀) B.val e₀' = e₁ :=
      (Algebra.TensorProduct.comm k A₀ L).injective ((DFunLike.congr_fun h1 e₀).trans he₀)
    have h2 : ι e₀' = LinearMap.rTensor L A₀.val.toLinearMap
        (Algebra.TensorProduct.map (AlgHom.id k A₀) B.val e₀') := by
      have h2' : ι.toLinearMap = (LinearMap.rTensor L A₀.val.toLinearMap).comp
          (Algebra.TensorProduct.map (AlgHom.id k A₀) B.val).toLinearMap := by ext a b; rfl
      exact DFunLike.congr_fun h2' e₀'
    rw [h2, hs, he₁]
  have he₀'_idem : IsIdempotentElem e₀' := hι_inj (by rw [map_mul, hι_e₀']; exact he.eq)
  obtain ⟨c₀, -, hc₀⟩ := he₀'_idem.exists_isIdempotentElem_eq_tmul_one
  have he_eq : e = algebraMap A (A ⊗[k] L) c₀ := by rw [← hι_e₀', hc₀]; rfl
  have hc_idem : IsIdempotentElem (c₀ : A) :=
    Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap k L).injective <| by
      change algebraMap A (A ⊗[k] L) ((c₀ : A) * c₀) = algebraMap A (A ⊗[k] L) c₀
      rw [map_mul, ← he_eq]; exact he.eq
  exact ⟨PrimeSpectrum.basicOpen (c₀ : A), PrimeSpectrum.isClopen_iff.mpr ⟨c₀, hc_idem, rfl⟩,
    by ext; simp [he_eq]⟩

private theorem exists_isClopen_preimage_primeSpectrum_of_isAlgClosed {k A L : Type*} [Field k]
    [IsAlgClosed k] [CommRing A] [Algebra k A] [Field L] [Algebra k L]
    {W : Set (PrimeSpectrum (A ⊗[k] L))} (hW : IsClopen W) :
    ∃ V : Set (PrimeSpectrum A), IsClopen V ∧
      W = PrimeSpectrum.comap (algebraMap A (A ⊗[k] L)) ⁻¹' V := by
  let A' := A ⧸ nilradical A; let q : A →ₐ[k] A' := Ideal.Quotient.mkₐ k (nilradical A)
  let qL : A ⊗[k] L →ₐ[k] A' ⊗[k] L := Algebra.TensorProduct.map q (AlgHom.id k L)
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hq_ker : RingHom.ker q.toRingHom ≤ nilradical A := fun _ ↦ Ideal.Quotient.eq_zero_iff_mem.mp
  have hq_homeo : IsHomeomorph (PrimeSpectrum.comap q.toRingHom) :=
    PrimeSpectrum.isHomeomorph_comap q.toRingHom
      (fun x ↦ ⟨1, Nat.one_pos, by simpa using hq_surj x⟩) hq_ker
  have hqL_ker : RingHom.ker qL.toRingHom ≤ nilradical (A ⊗[k] L) := by
    change RingHom.ker (RingHomClass.toRingHom (Algebra.TensorProduct.map q (AlgHom.id k L))) ≤
      nilradical (A ⊗[k] L)
    rw [Algebra.TensorProduct.rTensor_ker (R := k) (S := k) (C := L) q hq_surj,
      Ideal.map_le_iff_le_comap]
    intro a ha; obtain ⟨n, hn⟩ := mem_nilradical.mp (hq_ker ha)
    exact mem_nilradical.mpr ⟨n, by rw [← map_pow, hn, map_zero]⟩
  have hqL_surj : Function.Surjective qL.toRingHom :=
    _root_.TensorProduct.map_surjective hq_surj Function.surjective_id
  have hqL_homeo : IsHomeomorph (PrimeSpectrum.comap qL.toRingHom) :=
    PrimeSpectrum.isHomeomorph_comap qL.toRingHom
      (fun x ↦ ⟨1, Nat.one_pos, by simpa using hqL_surj x⟩) hqL_ker
  let hL := hqL_homeo.homeomorph (PrimeSpectrum.comap qL.toRingHom)
  let hA := hq_homeo.homeomorph (PrimeSpectrum.comap q.toRingHom)
  obtain ⟨V', hV', hWV'⟩ := exists_isClopen_preimage_of_isReduced_of_isAlgClosed
    (k := k) (A := A') (L := L) (hW.preimage hL.continuous)
  refine ⟨hA.symm ⁻¹' V', hV'.preimage hA.symm.continuous, Set.ext fun p ↦ ?_⟩
  have hpW : p ∈ W ↔ hL.symm p ∈ hL ⁻¹' W := by simp
  rw [hpW, hWV', Set.mem_preimage, Set.mem_preimage, Set.mem_preimage]
  have hcomm : hA (PrimeSpectrum.comap (algebraMap A' (A' ⊗[k] L)) (hL.symm p)) =
      PrimeSpectrum.comap (algebraMap A (A ⊗[k] L)) p := by
    change PrimeSpectrum.comap ((algebraMap A' (A' ⊗[k] L)).comp q.toRingHom) (hL.symm p) = _
    have hcomp_eq : (algebraMap A' (A' ⊗[k] L)).comp q.toRingHom =
        qL.toRingHom.comp (algebraMap A (A ⊗[k] L)) := by ext; rfl
    rw [hcomp_eq]; exact congrArg (PrimeSpectrum.comap (algebraMap A (A ⊗[k] L)))
      (hL.apply_symm_apply p)
  rw [← hcomm, hA.symm_apply_apply]

private noncomputable abbrev affineSectionsAlgebra {k : Type u} [CommRing k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra

private noncomputable def affineOpenBaseChangeIso {k L : Type u} [CommRing k] [CommRing L]
    [Algebra k L] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlgebra f U
    Spec (.of (Γ(X, U) ⊗[k] L)) ≅ pullback hU.fromSpec (pullback.fst f (specAlgMap k L)) :=
  let _ : Algebra k Γ(X, U) := affineSectionsAlgebra f U
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  (pullbackSpecIso k Γ(X, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
    (pullbackRightPullbackFstIso f (specAlgMap k L) hU.fromSpec).symm

private theorem exists_affineOpen_chart_mem {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U)
    {z : ↥(pullback f (specAlgMap k L))} (hz : pullback.fst f (specAlgMap k L) z ∈ U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlgebra f U
    ∃ z₀ : Spec (.of (Γ(X, U) ⊗[k] L)),
      ((affineOpenBaseChangeIso (L := L) f hU).hom ≫
        pullback.snd hU.fromSpec (pullback.fst f (specAlgMap k L))) z₀ = z := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlgebra f U
  let p := pullback.fst f (specAlgMap k L)
  obtain ⟨z', rfl⟩ : z ∈ Set.range (pullback.snd hU.fromSpec p) := by
    rwa [Scheme.Pullback.range_snd, Set.mem_preimage, ← Scheme.Hom.coe_opensRange,
      IsAffineOpen.opensRange_fromSpec]
  exact ⟨(affineOpenBaseChangeIso (L := L) f hU).inv z', by simp [p, ← Scheme.Hom.comp_apply]⟩

private noncomputable def pullbackTowerIso {k E F : Type u} [CommRing k] [CommRing E] [CommRing F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    pullback f (specAlgMap k F) ≅ pullback (pullback.snd f (specAlgMap k E)) (specAlgMap E F) :=
  have heq : specAlgMap k F = specAlgMap E F ≫ specAlgMap k E := by
    rw [specAlgMap, specAlgMap, specAlgMap, ← Spec.map_comp]
    congr 1; ext r; exact IsScalarTower.algebraMap_apply k E F r
  pullback.congrHom rfl heq ≪≫
    (pullbackLeftPullbackSndIso f (specAlgMap k E) (specAlgMap E F)).symm

private theorem bijOn_preimage_isClopen_of_isAlgClosed {k L : Type u} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    Set.BijOn (pullback.fst f (specAlgMap k L) ⁻¹' ·)
      {V : Set X | IsClopen V} {W : Set ↥(pullback f (specAlgMap k L)) | IsClopen W} := by
  let s := specAlgMap k L; let p : pullback f s ⟶ X := pullback.fst f s
  refine ⟨fun V hV ↦ hV.preimage p.continuous,
    fun V₁ _ V₂ _ h ↦ Set.preimage_injective.mpr p.surjective h, fun W hW ↦ ?_⟩
  have hsat : W = p ⁻¹' (p '' W) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image p W) fun z ⟨w, hwW, hwz⟩ ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p z)) isOpen_univ
    replace hU : IsAffineOpen U := hU
    let A : Type u := Γ(X, U); let _ : Algebra k A := affineSectionsAlgebra f U
    let ι : Spec (.of (A ⊗[k] L)) ⟶ pullback f s :=
      (affineOpenBaseChangeIso (L := L) f hU).hom ≫ pullback.snd hU.fromSpec p
    have hι_fst : ι ≫ p = specAlgMap A (A ⊗[k] L) ≫ hU.fromSpec := by
      have h1 : (pullbackRightPullbackFstIso f s hU.fromSpec).inv ≫
          pullback.snd hU.fromSpec p ≫ p = pullback.fst (hU.fromSpec ≫ f) s ≫ hU.fromSpec := by
        rw [← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc]
      simp only [ι, affineOpenBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [h1, pullback.congrHom_hom, pullback.lift_fst_assoc, Category.comp_id,
        pullbackSpecIso_inv_fst'_assoc]
    obtain ⟨z₁, hz₁⟩ := exists_affineOpen_chart_mem f hU hxU
    obtain ⟨w₁, hw₁⟩ := exists_affineOpen_chart_mem f hU (hwz.symm ▸ hxU)
    obtain ⟨V, -, hV⟩ : ∃ V : Set ↥(Spec (.of A)), IsClopen V ∧
        ι ⁻¹' W = specAlgMap A (A ⊗[k] L) ⁻¹' V :=
      exists_isClopen_preimage_primeSpectrum_of_isAlgClosed (k := k) (A := A) (L := L)
        (hW.preimage ι.continuous)
    have hw₁_in : w₁ ∈ ι ⁻¹' W := by rw [Set.mem_preimage, hw₁]; exact hwW
    rw [hV, Set.mem_preimage] at hw₁_in
    have hsame : specAlgMap A (A ⊗[k] L) z₁ = specAlgMap A (A ⊗[k] L) w₁ :=
      hU.fromSpec.isOpenEmbedding.injective <| by
        have h1 := congr($(hι_fst) z₁); have h2 := congr($(hι_fst) w₁)
        simp only [Scheme.Hom.comp_apply] at h1 h2; rw [← h1, ← h2, hz₁, hw₁, hwz]
    have hz₁_in : z₁ ∈ ι ⁻¹' W := by rw [hV, Set.mem_preimage, hsame]; exact hw₁_in
    rwa [Set.mem_preimage, hz₁] at hz₁_in
  have hcompl : (p '' W)ᶜ = p '' (Wᶜ) := Set.ext fun x ↦
    ⟨fun hx ↦ let ⟨z, hz⟩ := p.surjective x; ⟨z, fun hzW ↦ hx ⟨z, hzW, hz⟩, hz⟩,
     fun ⟨z, hzWc, hz⟩ hz_in ↦ hzWc (hsat.symm ▸ (hz ▸ hz_in : p z ∈ p '' W))⟩
  exact ⟨p '' W,
    ⟨isOpen_compl_iff.mp (hcompl ▸ p.isOpenMap (Wᶜ) hW.1.isOpen_compl), p.isOpenMap W hW.2⟩,
    hsat.symm⟩

/-- Over a separably closed field `k`, preimage along the base-change projection `X_L ⟶ X` for any
field extension `L / k` defines a bijection between the clopen subsets of `X` and those of `X_L`
(with zero finiteness or reducedness assumptions on `X`). -/
theorem bijOn_preimage_isClopen_of_isSepClosed {k : Type u} [Field k] [IsSepClosed k]
    (L : Type u) [Field L] [Algebra k L] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    Set.BijOn (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⁻¹' ·)
      {V : Set X | IsClopen V}
      {W : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) | IsClopen W} := by
  let p := pullback.fst f (specAlgMap k L)
  refine ⟨fun V hV ↦ hV.preimage p.continuous,
    fun V₁ _ V₂ _ h ↦ Set.preimage_injective.mpr p.surjective h, fun W hW ↦ ?_⟩
  let Ω := AlgebraicClosure k; let M := AlgebraicClosure L
  let ι : Ω →ₐ[k] M := IsAlgClosed.lift; let _ : Algebra Ω M := ι.toRingHom.toAlgebra
  have : IsScalarTower k Ω M := .of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  let eL := pullbackTowerIso (k := k) (E := L) (F := M) f
  let eΩ := pullbackTowerIso (k := k) (E := Ω) (F := M) f
  let pLM := pullback.fst (pullback.snd f (specAlgMap k L)) (specAlgMap L M)
  let pΩ := pullback.fst f (specAlgMap k Ω)
  have hWM : IsClopen (eΩ.inv ⁻¹' (eL.hom ⁻¹' (pLM ⁻¹' W))) :=
    ((hW.preimage pLM.continuous).preimage eL.hom.continuous).preimage eΩ.inv.continuous
  obtain ⟨VΩ, hVΩ, hVΩ_eq⟩ :=
    (bijOn_preimage_isClopen_of_isAlgClosed (L := M) (pullback.snd f (specAlgMap k Ω))).2.2 hWM
  have _ := isUniversalHomeomorphism_of_isPullback_of_isPurelyInseparable
    (.of_hasPullback f (specAlgMap k Ω))
  let hΩ := IsUniversalHomeomorphism.homeomorph pΩ
  refine ⟨hΩ.symm ⁻¹' VΩ, hVΩ.preimage hΩ.symm.continuous, ?_⟩
  apply Set.preimage_injective.mpr pLM.surjective
  apply Set.preimage_injective.mpr eL.hom.homeomorph.surjective
  apply Set.preimage_injective.mpr eΩ.inv.homeomorph.surjective
  change eΩ.inv ⁻¹' (eL.hom ⁻¹' (pLM ⁻¹' (p ⁻¹' (hΩ.symm ⁻¹' VΩ)))) =
    eΩ.inv ⁻¹' (eL.hom ⁻¹' (pLM ⁻¹' W))
  rw [← hVΩ_eq]
  ext z
  have hpreV : pΩ ⁻¹' (hΩ.symm ⁻¹' VΩ) = VΩ := Set.ext fun y ↦ by
    simp [hΩ]
  have hfst : ∀ {E : Type u} [CommRing E] [Algebra k E] [Algebra E M] [IsScalarTower k E M],
      (pullbackTowerIso (k := k) (E := E) (F := M) f).hom ≫
        pullback.fst (pullback.snd f (specAlgMap k E)) (specAlgMap E M) ≫
        pullback.fst f (specAlgMap k E) = pullback.fst f (specAlgMap k M) := fun {E} _ _ _ _ ↦ by
    simp [pullbackTowerIso]
  have h1 := congr($(hfst (E := Ω)) (eΩ.inv z))
  have h2 := congr($(hfst (E := L)) (eΩ.inv z))
  simp only [Scheme.Hom.comp_apply] at h1 h2
  have hz : eΩ.hom (eΩ.inv z) = z := by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  rw [hz] at h1
  change p (pLM (eL.hom (eΩ.inv z))) ∈ hΩ.symm ⁻¹' VΩ ↔ _
  rw [h2, ← h1, ← Set.mem_preimage (f := pΩ), hpreV]; rfl

private theorem geometricallyConnected_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [ConnectedSpace X] : GeometricallyConnected f := by
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _; let p := pullback.fst f (specAlgMap k L)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance; obtain ⟨z₀, -⟩ := p.surjective x₀
  refine connectedSpace_iff_clopen.mpr ⟨⟨z₀⟩, fun W hW ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := (bijOn_preimage_isClopen_of_isAlgClosed (L := L) f).2.2 hW
  exact (isClopen_iff.mp hV).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

/-- Over a separably closed field `k`, `f : X ⟶ Spec (.of k)` is geometrically connected iff `X` is
connected, with zero finiteness or reducedness assumptions on `X`. -/
theorem geometricallyConnected_iff_connectedSpace_of_isSepClosed {k : Type u} [Field k]
    [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyConnected f ↔ ConnectedSpace X := by
  refine ⟨fun _ ↦ GeometricallyConnected.connectedSpace_of_subsingleton f, fun _ ↦ ?_⟩
  let sΩ := specAlgMap k (AlgebraicClosure k)
  have : ConnectedSpace ↥(pullback f sΩ) :=
    (connectedSpace_pullback_iff_of_isPurelyInseparable (AlgebraicClosure k) f).mpr inferInstance
  have : GeometricallyConnected (pullback.snd f sΩ) :=
    geometricallyConnected_of_isAlgClosed (pullback.snd f sΩ)
  have : GeometricallyConnected (pullback.snd f sΩ ≫ sΩ) :=
    GeometricallyConnected.comp (pullback.snd f sΩ) sΩ
  have : GeometricallyConnected (pullback.fst f sΩ ≫ f) := by rwa [pullback.condition]
  exact GeometricallyConnected.of_comp_of_surjective (pullback.fst f sΩ) f

/-- Over a separably closed field, any morphism from a connected scheme to `Spec k` is
geometrically connected. -/
instance (priority := low) GeometricallyConnected.of_isSepClosed {k : Type u} [Field k]
    [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [ConnectedSpace X] :
    GeometricallyConnected f :=
  (geometricallyConnected_iff_connectedSpace_of_isSepClosed f).mpr inferInstance

/-- Over an algebraically closed field, `f : X ⟶ Spec (.of k)` is geometrically connected iff `X`
is connected. -/
theorem geometricallyConnected_iff_connectedSpace_of_isAlgClosed {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyConnected f ↔ ConnectedSpace X :=
  geometricallyConnected_iff_connectedSpace_of_isSepClosed f

private theorem prop_pullback_field_of_isSepClosed {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {P : Scheme.{u} → Prop}
    (hhomeo : ∀ {Y Z : Scheme.{u}}, (Y ≃ₜ Z) → (P Y ↔ P Z))
    (hsurj : ∀ {Y Z : Scheme.{u}} (p : Y ⟶ Z), P Y → Surjective p → P Z)
    (hsep : ∀ {ks : Type u} [Field ks] [IsSepClosed ks] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of ks)),
      P Y → ∀ (M : Type u) [Field M] [Algebra ks M], P (pullback g (specAlgMap ks M)))
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsSepClosed Ω] (hΩ : P (pullback f (specAlgMap k Ω)))
    (L : Type u) [Field L] [Algebra k L] : P (pullback f (specAlgMap k L)) := by
  let ks := SeparableClosure k; let ιΩ : ks →ₐ[k] Ω := IsSepClosed.lift
  let _ : Algebra ks Ω := ιΩ.toRingHom.toAlgebra
  have : IsScalarTower k ks Ω := .of_algebraMap_eq fun r ↦ (ιΩ.commutes r).symm
  let gks := pullback.snd f (specAlgMap k ks)
  have hks : P (pullback f (specAlgMap k ks)) := hsurj (pullback.fst gks (specAlgMap ks Ω))
    ((hhomeo (pullbackTowerIso (k := k) (E := ks) (F := Ω) f).hom.homeomorph).mp hΩ) inferInstance
  let M := AlgebraicClosure L; let ιM : ks →ₐ[k] M := IsSepClosed.lift
  let _ : Algebra ks M := ιM.toRingHom.toAlgebra
  have : IsScalarTower k ks M := .of_algebraMap_eq fun r ↦ (ιM.commutes r).symm
  have hM : P (pullback f (specAlgMap k M)) :=
    (hhomeo (pullbackTowerIso (k := k) (E := ks) (F := M) f).inv.homeomorph).mp (hsep gks hks M)
  exact hsurj (pullback.fst (pullback.snd f (specAlgMap k L)) (specAlgMap L M))
    ((hhomeo (pullbackTowerIso (k := k) (E := L) (F := M) f).hom.homeomorph).mp hM) inferInstance

section ClosureTFAE

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Four-way characterization of geometric connectedness over a field**:
`GeometricallyConnected f` iff connected over `AlgebraicClosure k`, `SeparableClosure k`, or some
separably closed `Ω / k`. -/
theorem GeometricallyConnected.tfae_over_field :
    List.TFAE
      [GeometricallyConnected f,
       ConnectedSpace ↥(pullback f
         (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))),
       ConnectedSpace ↥(pullback f
         (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))),
       ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω), IsSepClosed Ω ∧
         ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))] := by
  tfae_have 1 → 2 := fun hf ↦
    pullback_of_geometrically hf.geometrically_connectedSpace (AlgebraicClosure k) _
  tfae_have 2 → 3 := fun h₂ ↦
    (connectedSpace_pullback_iff_of_isPurelyInseparable (AlgebraicClosure k)
      (pullback.snd f (specAlgMap k (SeparableClosure k)))).mp
      ((pullbackTowerIso (k := k) (E := SeparableClosure k) (F := AlgebraicClosure k)
        f).hom.homeomorph.connectedSpace_iff.mp h₂)
  tfae_have 3 → 4 := fun h₃ ↦ ⟨SeparableClosure k, inferInstance, inferInstance, inferInstance, h₃⟩
  tfae_have 4 → 1 := by
    rintro ⟨Ω, _, _, _, hΩ⟩
    rw [geometricallyConnected_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    exact prop_pullback_field_of_isSepClosed f (P := (ConnectedSpace ·))
      (fun e ↦ e.connectedSpace_iff) (fun p _ _ ↦ p.surjective.connectedSpace p.continuous)
      (fun g _ M _ _ ↦
        have := GeometricallyConnected.of_isSepClosed g
        pullback_of_geometrically GeometricallyConnected.geometrically_connectedSpace M _) Ω hΩ
  tfae_finish

/-- Geometric connectedness over `k` iff connected over `AlgebraicClosure k`. -/
theorem geometricallyConnected_iff_connectedSpace_algebraicClosure :
    GeometricallyConnected f ↔ ConnectedSpace ↥(pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
  (GeometricallyConnected.tfae_over_field f).out 1 2

/-- Geometric connectedness over `k` iff connected over `SeparableClosure k`. -/
theorem geometricallyConnected_iff_connectedSpace_separableClosure :
    GeometricallyConnected f ↔ ConnectedSpace ↥(pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))) :=
  (GeometricallyConnected.tfae_over_field f).out 1 3

/-- **Four-way characterization of geometric irreducibility over a field**:
`GeometricallyIrreducible f` iff irreducible over `AlgebraicClosure k`, `SeparableClosure k`, or
some separably closed `Ω / k`. -/
theorem GeometricallyIrreducible.tfae_over_field :
    List.TFAE
      [GeometricallyIrreducible f,
       IrreducibleSpace ↥(pullback f
         (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))),
       IrreducibleSpace ↥(pullback f
         (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))),
       ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω), IsSepClosed Ω ∧
         IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))] := by
  tfae_have 1 → 2 := fun hf ↦
    pullback_of_geometrically hf.geometrically_irreducibleSpace (AlgebraicClosure k) _
  tfae_have 2 → 3 := fun h₂ ↦
    (irreducibleSpace_pullback_iff_of_isPurelyInseparable (AlgebraicClosure k)
      (pullback.snd f (specAlgMap k (SeparableClosure k)))).mp
      ((pullbackTowerIso (k := k) (E := SeparableClosure k) (F := AlgebraicClosure k)
        f).hom.homeomorph.irreducibleSpace_iff.mp h₂)
  tfae_have 3 → 4 := fun h₃ ↦ ⟨SeparableClosure k, inferInstance, inferInstance, inferInstance, h₃⟩
  tfae_have 4 → 1 := by
    rintro ⟨Ω, _, _, _, hΩ⟩
    rw [geometricallyIrreducible_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    exact prop_pullback_field_of_isSepClosed f (P := (IrreducibleSpace ·))
      (fun e ↦ e.irreducibleSpace_iff) (fun p _ _ ↦ p.surjective.irreducibleSpace p.continuous)
      (fun g _ M _ _ ↦
        have := GeometricallyIrreducible.of_isSepClosed g
        pullback_of_geometrically GeometricallyIrreducible.geometrically_irreducibleSpace M _) Ω hΩ
  tfae_finish

/-- Geometric irreducibility over `k` iff irreducible over `AlgebraicClosure k`. -/
theorem geometricallyIrreducible_iff_irreducibleSpace_algebraicClosure :
    GeometricallyIrreducible f ↔ IrreducibleSpace ↥(pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
  (GeometricallyIrreducible.tfae_over_field f).out 1 2

/-- Geometric irreducibility over `k` iff irreducible over `SeparableClosure k`. -/
theorem geometricallyIrreducible_iff_irreducibleSpace_separableClosure :
    GeometricallyIrreducible f ↔ IrreducibleSpace ↥(pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))) :=
  (GeometricallyIrreducible.tfae_over_field f).out 1 3

end ClosureTFAE

section GlobalFibers

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Global fiberwise criterion for `GeometricallyConnected` via algebraic closures. -/
theorem geometricallyConnected_iff_forall_algebraicClosure_fiber :
    GeometricallyConnected f ↔ ∀ s : S, ConnectedSpace ↥(pullback (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (AlgebraicClosure (S.residueField s)))))) :=
  GeometricallyConnected.iff_geometricallyConnected_fiber f |>.trans <| forall_congr' fun s ↦
    geometricallyConnected_iff_connectedSpace_algebraicClosure (f.fiberToSpecResidueField s)

/-- Global fiberwise criterion for `GeometricallyConnected` via separable closures. -/
theorem geometricallyConnected_iff_forall_separableClosure_fiber :
    GeometricallyConnected f ↔ ∀ s : S, ConnectedSpace ↥(pullback (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (SeparableClosure (S.residueField s)))))) :=
  GeometricallyConnected.iff_geometricallyConnected_fiber f |>.trans <| forall_congr' fun s ↦
    geometricallyConnected_iff_connectedSpace_separableClosure (f.fiberToSpecResidueField s)

/-- Global fiberwise criterion for `GeometricallyIrreducible` via algebraic closures. -/
theorem geometricallyIrreducible_iff_forall_algebraicClosure_fiber :
    GeometricallyIrreducible f ↔ ∀ s : S, IrreducibleSpace ↥(pullback (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (AlgebraicClosure (S.residueField s)))))) :=
  GeometricallyIrreducible.iff_geometricallyIrreducible_fiber f |>.trans <| forall_congr' fun s ↦
    geometricallyIrreducible_iff_irreducibleSpace_algebraicClosure (f.fiberToSpecResidueField s)

/-- Global fiberwise criterion for `GeometricallyIrreducible` via separable closures. -/
theorem geometricallyIrreducible_iff_forall_separableClosure_fiber :
    GeometricallyIrreducible f ↔ ∀ s : S, IrreducibleSpace ↥(pullback (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (SeparableClosure (S.residueField s)))))) :=
  GeometricallyIrreducible.iff_geometricallyIrreducible_fiber f |>.trans <| forall_congr' fun s ↦
    geometricallyIrreducible_iff_irreducibleSpace_separableClosure (f.fiberToSpecResidueField s)

end GlobalFibers

end ConnectedAndIrreducible

/-! ### Algebraic Closure, Perfection, and Perfect-Field Criteria for Reducedness and Integrality -/

section ReducedAndIntegral

private theorem isReduced_comm {k A B : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring B]
    [Algebra k A] [Algebra k B] [_root_.IsReduced (A ⊗[k] B)] : _root_.IsReduced (B ⊗[k] A) :=
  isReduced_of_injective (Algebra.TensorProduct.comm k B A)
    (Algebra.TensorProduct.comm k B A).injective

private theorem isReduced_tensorProduct_field_of_isGeometricallyReduced {k A : Type*} [Field k]
    [CommRing A] [Algebra k A] [Algebra.IsGeometricallyReduced k A] (F : Type*) [Field F]
    [Algebra k F] : _root_.IsReduced (A ⊗[k] F) := by
  have : _root_.IsReduced (F ⊗[k] A) :=
    _root_.IsReduced.tensorProduct_of_flat_of_forall_fg (R := k) (C := F) (A := A) fun B hB ↦ by
      have : Algebra.FiniteType k B := ⟨B.fg_top.mpr hB⟩
      have : Algebra.IsGeometricallyReduced k B :=
        Algebra.IsGeometricallyReduced.of_injective B.val Subtype.val_injective
      let K := AlgebraicClosure k; let Ω := AlgebraicClosure F
      let ι : K →ₐ[k] Ω := IsAlgClosed.lift; let _ : Algebra K Ω := ι.toRingHom.toAlgebra
      have : IsScalarTower k K Ω := .of_algebraMap_eq fun r ↦ (ι.commutes r).symm
      have : _root_.IsReduced (K ⊗[k] B) := (Algebra.isGeometricallyReduced_field_iff k B).mp ‹_›
      have : Algebra.FiniteType K (K ⊗[k] B) := inferInstance
      have : _root_.IsReduced ((K ⊗[k] B) ⊗[K] Ω) :=
        TauCeti.instIsReducedTensorProductOfIsAlgClosed K (K ⊗[k] B) Ω
      let e : Ω ⊗[k] B ≃ₐ[K] (K ⊗[k] B) ⊗[K] Ω :=
        (Algebra.TensorProduct.cancelBaseChange k K K Ω B).symm.trans
          (Algebra.TensorProduct.comm K Ω (K ⊗[k] B))
      have : _root_.IsReduced (Ω ⊗[k] B) := isReduced_of_injective e e.injective
      exact isReduced_of_injective
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F Ω) (AlgHom.id k B))
        (Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap F Ω).injective)
  exact isReduced_comm (k := k) (A := F) (B := A)

private theorem isReduced_pullback_spec_iff_forall_affineOpen {k L : Type u} [Field k] [Field L]
    [Algebra k L] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        let _ : Algebra k Γ(X, U) := affineSectionsAlgebra f U
        _root_.IsReduced (Γ(X, U) ⊗[k] L) := by
  let s := specAlgMap k L; let p : pullback f s ⟶ X := pullback.fst f s
  refine ⟨fun _ U hU ↦ ?_, fun h ↦ ?_⟩
  · let _ : Algebra k Γ(X, U) := affineSectionsAlgebra f U
    exact (affine_isReduced_iff (.of (Γ(X, U) ⊗[k] L))).mp <| isReduced_of_isOpenImmersion <|
      (affineOpenBaseChangeIso (L := L) f hU).hom ≫ pullback.snd hU.fromSpec p
  · have : ∀ z : ↥(pullback f s), _root_.IsReduced ((pullback f s).presheaf.stalk z) := fun z ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p z)) isOpen_univ
      replace hU : IsAffineOpen U := hU
      let _ : Algebra k Γ(X, U) := affineSectionsAlgebra f U
      have : _root_.IsReduced (Γ(X, U) ⊗[k] L) := h U hU
      obtain ⟨z₀, hz₀⟩ := exists_affineOpen_chart_mem f hU hzU
      let ι := (affineOpenBaseChangeIso (L := L) f hU).hom ≫ pullback.snd hU.fromSpec p
      exact hz₀ ▸ isReduced_of_injective (asIso (ι.stalkMap z₀)).hom.hom
        (asIso (ι.stalkMap z₀)).commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isReduced_stalk (pullback f s)

private lemma geometricallyIntegral_iff_reduced_and_irreducible {X S : Scheme.{u}} (f : X ⟶ S) :
    GeometricallyIntegral f ↔ GeometricallyReduced f ∧ GeometricallyIrreducible f := by
  change GeometricallyIntegral f ↔
    (@GeometricallyReduced ⊓ @GeometricallyIrreducible : MorphismProperty Scheme.{u}) f
  rw [GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible]

section FieldTFAE

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Five-way characterization of geometric reducedness over a field**: `GeometricallyReduced f`
iff reduced over `AlgebraicClosure k`, some algebraically closed `Ω / k`,
`perfectClosure k (AlgebraicClosure k)`, or every finite purely inseparable `E / k`. -/
theorem GeometricallyReduced.tfae_over_field :
    List.TFAE
      [GeometricallyReduced f,
       IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))),
       ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω),
         IsAlgClosed Ω ∧ IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))),
       IsReduced (pullback f (Spec.map (CommRingCat.ofHom
         (algebraMap k (perfectClosure k (AlgebraicClosure k)))))),
       ∀ (E : Type u) [Field E] [Algebra k E] [Module.Finite k E] [IsPurelyInseparable k E],
         IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))] := by
  tfae_have 1 → 5 := fun hf E _ _ _ _ ↦ pullback_of_geometrically hf.geometrically_isReduced E _
  tfae_have 5 → 4 := fun h₅ ↦ (isReduced_pullback_spec_iff_forall_affineOpen f).mpr fun U hU ↦ by
    let P : Type u := perfectClosure k (AlgebraicClosure k)
    let A : Type u := Γ(X, U); let _ : Algebra k A := affineSectionsAlgebra f U
    refine _root_.IsReduced.tensorProduct_of_flat_of_forall_fg (R := k) (C := A) (A := P)
      fun B hB ↦ ?_
    let _ : Field B := (Subalgebra.isField_of_algebraic (K := k) (L := P) B).toField
    have : Algebra.FiniteType k B := ⟨B.fg_top.mpr hB⟩
    have : Algebra.IsIntegral k B := ⟨fun x ↦ (isIntegral_algHom_iff B.val Subtype.val_injective).mp
      (Algebra.IsIntegral.isIntegral (x : P))⟩
    have : Module.Finite k B := Algebra.IsIntegral.finite
    have : IsPurelyInseparable k B := IsPurelyInseparable.tower_bot k B P
    exact (isReduced_pullback_spec_iff_forall_affineOpen (L := B) f).mp (h₅ B) U hU
  tfae_have 4 → 2 := fun h₄ ↦ (isReduced_pullback_spec_iff_forall_affineOpen f).mpr fun U hU ↦ by
    let Ω := AlgebraicClosure k; let P := perfectClosure k Ω
    have : Algebra.IsAlgebraic P Ω := Algebra.IsAlgebraic.tower_top (K := k) P
    have : Algebra.IsSeparable P Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
    let A : Type u := Γ(X, U); let _ : Algebra k A := affineSectionsAlgebra f U
    have : _root_.IsReduced (A ⊗[k] P) :=
      (isReduced_pullback_spec_iff_forall_affineOpen (L := P) f).mp h₄ U hU
    have : _root_.IsReduced (P ⊗[k] A) := isReduced_comm (k := k) (A := A) (B := P)
    have : _root_.IsReduced (Ω ⊗[k] A) :=
      TauCeti.isReduced_tensorProduct_of_isReduced_of_isSeparable k (E := P) (F := Ω) A
    exact isReduced_comm (k := k) (A := Ω) (B := A)
  tfae_have 2 → 3 := fun h₂ ↦ ⟨AlgebraicClosure k, inferInstance, inferInstance, inferInstance, h₂⟩
  tfae_have 3 → 1 := by
    rintro ⟨Ω, _, _, _, hΩ⟩
    rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _; refine (isReduced_pullback_spec_iff_forall_affineOpen f).mpr fun U hU ↦ ?_
    let A : Type u := Γ(X, U); let _ : Algebra k A := affineSectionsAlgebra f U
    have : _root_.IsReduced (A ⊗[k] Ω) :=
      (isReduced_pullback_spec_iff_forall_affineOpen (L := Ω) f).mp hΩ U hU
    have : _root_.IsReduced (Ω ⊗[k] A) := isReduced_comm (k := k) (A := A) (B := Ω)
    have : Algebra.IsGeometricallyReduced k A :=
      Algebra.IsGeometricallyReduced.of_isReduced_tensorProduct Ω
    exact isReduced_tensorProduct_field_of_isGeometricallyReduced L
  tfae_finish

/-- Geometric reducedness over `k` iff reduced over `AlgebraicClosure k`. -/
theorem geometricallyReduced_iff_isReduced_algebraicClosure :
    GeometricallyReduced f ↔
      IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
  (GeometricallyReduced.tfae_over_field f).out 1 2

/-- **Four-way characterization of geometric integrality over a field**: `GeometricallyIntegral f`
iff integral over `AlgebraicClosure k`, integral over some algebraically closed `Ω / k`, or
irreducible over `SeparableClosure k` and reduced over `perfectClosure k (AlgebraicClosure k)`. -/
theorem GeometricallyIntegral.tfae_over_field :
    List.TFAE
      [GeometricallyIntegral f,
       IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))),
       ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω),
         IsAlgClosed Ω ∧ IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))),
       IrreducibleSpace ↥(pullback f
         (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))) ∧
         IsReduced (pullback f (Spec.map (CommRingCat.ofHom
           (algebraMap k (perfectClosure k (AlgebraicClosure k))))))] := by
  have hred31 : (∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω),
      IsAlgClosed Ω ∧ IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))) ↔
      GeometricallyReduced f := (GeometricallyReduced.tfae_over_field f).out 3 1
  have hirr41 : (∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω), IsSepClosed Ω ∧
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))) ↔
      GeometricallyIrreducible f := (GeometricallyIrreducible.tfae_over_field f).out 4 1
  have hred14 : GeometricallyReduced f ↔ IsReduced (pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap k (perfectClosure k (AlgebraicClosure k)))))) :=
    (GeometricallyReduced.tfae_over_field f).out 1 4
  tfae_have 1 → 2 := fun hf ↦
    pullback_of_geometrically hf.geometrically_isIntegral (AlgebraicClosure k) _
  tfae_have 2 → 3 := fun h₂ ↦ ⟨AlgebraicClosure k, inferInstance, inferInstance, inferInstance, h₂⟩
  tfae_have 3 → 1 := by
    rintro ⟨Ω, hFΩ, hAΩ, halgΩ, hΩ⟩; rw [isIntegral_iff_irreducibleSpace_and_isReduced] at hΩ
    exact (geometricallyIntegral_iff_reduced_and_irreducible f).mpr
      ⟨hred31.mp ⟨Ω, hFΩ, hAΩ, halgΩ, hΩ.2⟩, hirr41.mp ⟨Ω, hFΩ, hAΩ, inferInstance, hΩ.1⟩⟩
  tfae_have 1 ↔ 4 := by
    rw [geometricallyIntegral_iff_reduced_and_irreducible, and_comm,
      geometricallyIrreducible_iff_irreducibleSpace_separableClosure, hred14]
  tfae_finish

/-- Geometric integrality over `k` iff integral over `AlgebraicClosure k`. -/
theorem geometricallyIntegral_iff_isIntegral_algebraicClosure :
    GeometricallyIntegral f ↔
      IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
  (GeometricallyIntegral.tfae_over_field f).out 1 2

end FieldTFAE

/-- Global fiberwise criterion for `GeometricallyReduced` via algebraic closures. -/
theorem geometricallyReduced_iff_forall_algebraicClosure_fiber {X S : Scheme.{u}} (f : X ⟶ S) :
    GeometricallyReduced f ↔ ∀ s : S, IsReduced (pullback (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (AlgebraicClosure (S.residueField s)))))) := by
  have hfib :
      GeometricallyReduced f ↔ ∀ s : S, GeometricallyReduced (f.fiberToSpecResidueField s) := by
    simp only [GeometricallyReduced.eq_geometrically,
      ← geometrically_iff_forall_fiberToSpecResidueField]
  exact hfib.trans <| forall_congr' fun s ↦
    geometricallyReduced_iff_isReduced_algebraicClosure (f.fiberToSpecResidueField s)

/-- Global fiberwise criterion for `GeometricallyIntegral` via algebraic closures. -/
theorem geometricallyIntegral_iff_forall_algebraicClosure_fiber {X S : Scheme.{u}} (f : X ⟶ S) :
    GeometricallyIntegral f ↔ ∀ s : S, IsIntegral (pullback (f.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (AlgebraicClosure (S.residueField s)))))) :=
  GeometricallyIntegral.iff_geometricallyIntegral_fiber f |>.trans <| forall_congr' fun s ↦
    geometricallyIntegral_iff_isIntegral_algebraicClosure (f.fiberToSpecResidueField s)

section PerfectAndAlgClosed

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Over a perfect field `k`, `f : X ⟶ Spec (.of k)` is geometrically reduced iff `X` is reduced. -/
theorem geometricallyReduced_iff_isReduced_of_perfectField [PerfectField k] :
    GeometricallyReduced f ↔ IsReduced X := by
  refine ⟨fun _ ↦ GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f, fun _ ↦ ?_⟩
  have htfae : GeometricallyReduced f ↔
      ∀ (E : Type u) [Field E] [Algebra k E] [Module.Finite k E] [IsPurelyInseparable k E],
        IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) :=
    (GeometricallyReduced.tfae_over_field f).out 1 5
  refine htfae.mpr fun E _ _ _ _ ↦ ?_
  let e : k ≃+* E := RingEquiv.ofBijective (algebraMap k E)
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k E)
  have heq : Spec.map (CommRingCat.ofHom (algebraMap k E)) = Spec.map e.toCommRingCatIso.hom := rfl
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k E))) := by rw [heq]; infer_instance
  exact isReduced_of_isOpenImmersion
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))))

/-- Over a perfect field, any morphism from a reduced scheme to `Spec k` is geometrically reduced.
-/
instance (priority := low) GeometricallyReduced.of_perfectField [PerfectField k] [IsReduced X] :
    GeometricallyReduced f :=
  (geometricallyReduced_iff_isReduced_of_perfectField f).mpr inferInstance

/-- Over an algebraically closed field, `f : X ⟶ Spec (.of k)` is geometrically integral iff `X` is
integral. -/
theorem geometricallyIntegral_iff_isIntegral_of_isAlgClosed [IsAlgClosed k] :
    GeometricallyIntegral f ↔ IsIntegral X := by
  rw [geometricallyIntegral_iff_reduced_and_irreducible,
    geometricallyReduced_iff_isReduced_of_perfectField,
    geometricallyIrreducible_iff_irreducibleSpace_of_isAlgClosed,
    isIntegral_iff_irreducibleSpace_and_isReduced, and_comm]

/-- Over an algebraically closed field, any morphism from an integral scheme to `Spec k` is
geometrically integral. -/
instance (priority := low) GeometricallyIntegral.of_isAlgClosed [IsAlgClosed k] [IsIntegral X] :
    GeometricallyIntegral f :=
  (geometricallyIntegral_iff_isIntegral_of_isAlgClosed f).mpr inferInstance

/-- Over a perfect field `k`, `f : X ⟶ Spec (.of k)` is geometrically integral iff `X` is reduced
and `f` is geometrically irreducible. -/
theorem geometricallyIntegral_iff_of_perfectField [PerfectField k] :
    GeometricallyIntegral f ↔ IsReduced X ∧ GeometricallyIrreducible f := by
  rw [geometricallyIntegral_iff_reduced_and_irreducible,
    geometricallyReduced_iff_isReduced_of_perfectField]

end PerfectAndAlgClosed

end ReducedAndIntegral


end AlgebraicGeometry
