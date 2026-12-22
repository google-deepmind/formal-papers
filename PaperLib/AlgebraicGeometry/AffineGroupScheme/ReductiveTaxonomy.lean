/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Adjoint
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Reductive.LinearlyReductive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.SimplyConnected
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torus

import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.MultiplicativeType
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center
import TauCeti.Algebra.AlgebraicGroup.Semisimple.CommutativeImage
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Recognition
import TauCeti.CategoryTheory.Monoidal.Mon
import TauCeti.RingTheory.TensorProduct.Descent

/-!
# Torus Recognition and the Reductive–Semisimple–Simply-Connected–Adjoint Taxonomy

This module develops scheme-side torus recognition criteria, multiplicative-type linear
reductivity, and the reductive–semisimple–simply-connected–adjoint taxonomy of finite-type affine
group schemes over fields, together with concrete `[Nontrivial]` separation witnesses over `ℚ`:

1. **Scheme-side torus recognition and multiplicative-type linear reductivity**:
   transports `IsCommMonObj`, `GeometricallyReduced`, and geometrically semisimple points across
   `Spec` to characterize tori over any field `k` via multiplicative type + geometric connectedness
   + geometric reducedness, or (under geometric reducedness and connectedness, in particular
   smoothness) commutativity + geometrically semisimple points. Proves linear reductivity of groups
   of multiplicative type (`multiplicativeTypeToLinearlyReductiveFunctor`) and separates
   multiplicative type from tori over `ℚ` via `μ_{2, ℚ}` and `𝔾_{m, ℚ}`.
2. **Reductive–semisimple–simply-connected–adjoint hierarchy and rank-`n` separation**:
   re-exports the reductive, semisimple, simply-connected, and adjoint interfaces alongside
   `reductiveToLinearlyReductiveFunctor` in characteristic zero. Bundles `SL_{n, k}` and
   `PGL_{n, k}` in `SemisimpleAffineGroupSchemeCat k` over every field `k` and rank `n : ℕ`, proves
   `PGL_{n, k}` is adjoint for all `k, n` and `SL_{n, k}` is simply connected for `n ≤ 1`, and
   separates over `ℚ`: `SL_{2, ℚ}` is semisimple yet not adjoint, `PGL_{2, ℚ}` is adjoint yet not
   simply connected, and `𝔾_{m, ℚ}` is reductive yet not semisimple.

## Main declarations

* `TauCeti.commMonObjAffineGroupSchemeProperty`, `geometricallyReducedAffineGroupSchemeProperty`,
  `geometricallySemisimplePointsAffineGroupSchemeProperty`, `isCommMonObj_iff_isCocomm_coordinate`
* `TauCeti.torusAffineGroupSchemeProperty_iff_multiplicativeType_connected_reduced`,
  `torusAffineGroupSchemeProperty_iff_isCommMonObj_and_geometricallySemisimplePoints`,
  `torusAffineGroupSchemeProperty_iff_isCommMonObj_semisimplePoints_of_smooth`
* `TauCeti.multiplicativeTypeAffineGroupSchemeProperty.linearlyReductive`,
  `multiplicativeTypeToLinearlyReductiveFunctor`, `reductiveToLinearlyReductiveFunctor`,
  `AffineGroupSchemeCat.multiplicativeFiniteTypeObj`, `rootsOfUnityFiniteTypeObj`
* `TauCeti.slSemisimpleObj`, `pglSemisimpleObj`, `pglSemisimpleObjGrpIso`,
  `adjointSemisimpleAffineGroupSchemeProperty_pglSemisimpleObj`,
  `simplyConnectedSemisimpleAffineGroupSchemeProperty_slSemisimpleObj_of_le_one`,
  `not_adjointSemisimpleAffineGroupSchemeProperty_slSemisimpleObj_two_rat`,
  `not_simplyConnectedSemisimpleAffineGroupSchemeProperty_pglSemisimpleObj_two_rat`,
  `not_semisimpleAffineGroupSchemeProperty_multiplicativeFiniteTypeObj_rat`

## References

* Konstantin Ardakov, Peter Schneider, *The Bernstein center in natural characteristic*,
  arXiv:2105.06128 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace TauCeti

/-! ### 1. Scheme-side torus recognition and multiplicative-type linear reductivity -/

/-- Object property on affine group schemes over `Spec S` selecting commutative group schemes. -/
def commMonObjAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    ObjectProperty (AffineGroupSchemeCat S) :=
  fun G ↦ IsCommMonObj G.obj.X

/-- Explicit definition of `commMonObjAffineGroupSchemeProperty`. -/
theorem commMonObjAffineGroupSchemeProperty_def (S : CommRingCat.{u}) :
    commMonObjAffineGroupSchemeProperty S = fun G ↦ IsCommMonObj G.obj.X := rfl

@[simp, grind =]
theorem commMonObjAffineGroupSchemeProperty_iff (S : CommRingCat.{u})
    (G : AffineGroupSchemeCat S) :
    commMonObjAffineGroupSchemeProperty S G ↔ IsCommMonObj G.obj.X := Iff.rfl

/-- Commutativity of affine group schemes is invariant under isomorphism. -/
instance instIsClosedUnderIsomorphismsCommMonObjProperty (S : CommRingCat.{u}) :
    (commMonObjAffineGroupSchemeProperty S).IsClosedUnderIsomorphisms where
  of_iso e hG := isCommMonObj_of_grp_iso ((affineGroupSchemeProperty S).ι.mapIso e) hG

private theorem commMonObjAffineGroupSchemeProperty_inverseImage (R : Type u) [CommRing R] :
    (commMonObjAffineGroupSchemeProperty (CommRingCat.of R)).inverseImage
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor =
      (ObjectProperty.op fun H : CommHopfAlgCat.{u} R ↦ Coalgebra.IsCocomm R H) :=
  objectProperty_inverseImage_commHopfAlgCatOpEquiv _ _ _ fun H ↦
    (isCocomm_iff_isCommMonObj_hopfSpec R H).symm

/-- An affine group scheme over `Spec R` is commutative if and only if its coordinate Hopf algebra
is cocommutative. -/
theorem isCommMonObj_iff_isCocomm_coordinate (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    IsCommMonObj G.obj.X ↔
      Coalgebra.IsCocomm R
        (((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop) := by
  let E := commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)
  have hIso : commMonObjAffineGroupSchemeProperty (CommRingCat.of R)
        (E.functor.obj (E.inverse.obj G)) ↔
      commMonObjAffineGroupSchemeProperty (CommRingCat.of R) G :=
    (commMonObjAffineGroupSchemeProperty (CommRingCat.of R)).prop_iff_of_iso (E.counitIso.app G)
  rw [← commMonObjAffineGroupSchemeProperty_iff, ← hIso,
    ← ObjectProperty.prop_inverseImage_iff
      (commMonObjAffineGroupSchemeProperty (CommRingCat.of R)) E.functor (E.inverse.obj G),
    commMonObjAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff]

/-- A finite-type affine group scheme over `Spec R` is commutative if and only if its finite-type
coordinate Hopf algebra is cocommutative. -/
theorem isCommMonObj_iff_isCocomm_finiteType_coordinate (R : Type u) [CommRing R]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of R)) :
    IsCommMonObj G.obj.obj.X ↔
      Coalgebra.IsCocomm R
        (((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat R).inverse.obj
          G).unop) :=
  finiteType_objectProperty_iff_coordinate R
    (commMonObjAffineGroupSchemeProperty (CommRingCat.of R))
    (fun H ↦ Coalgebra.IsCocomm R H) (commMonObjAffineGroupSchemeProperty_inverseImage R) G

/-- Object property on affine group schemes over `Spec S` selecting those with geometrically reduced
structural morphism. -/
def geometricallyReducedAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    ObjectProperty (AffineGroupSchemeCat S) :=
  fun G ↦ GeometricallyReduced G.obj.X.hom

/-- Explicit definition of `geometricallyReducedAffineGroupSchemeProperty`. -/
theorem geometricallyReducedAffineGroupSchemeProperty_def (S : CommRingCat.{u}) :
    geometricallyReducedAffineGroupSchemeProperty S = fun G ↦ GeometricallyReduced G.obj.X.hom :=
  rfl

@[simp, grind =]
theorem geometricallyReducedAffineGroupSchemeProperty_iff (S : CommRingCat.{u})
    (G : AffineGroupSchemeCat S) :
    geometricallyReducedAffineGroupSchemeProperty S G ↔ GeometricallyReduced G.obj.X.hom :=
  Iff.rfl

/-- Geometric reducedness of the structural morphism is invariant under isomorphism of affine group
schemes. -/
instance instIsClosedUnderIsomorphismsGeometricallyReducedProperty (S : CommRingCat.{u}) :
    (geometricallyReducedAffineGroupSchemeProperty S).IsClosedUnderIsomorphisms where
  of_iso e hG := by
    let : MorphismProperty.RespectsIso (@GeometricallyReduced) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.over_iso_iff (@GeometricallyReduced)
      ((Grp.forget _).mapIso ((affineGroupSchemeProperty S).ι.mapIso e))).mp hG

/-- Under the affine Hopf/group-scheme anti-equivalence over a field `k`, geometric reducedness of
the structural morphism corresponds to `geometricallyReducedCommHopfAlgProperty`. -/
theorem geometricallyReducedAffineGroupSchemeProperty_inverseImage (k : Type u) [Field k] :
    (geometricallyReducedAffineGroupSchemeProperty (CommRingCat.of k)).inverseImage
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).functor =
      (geometricallyReducedCommHopfAlgProperty k).op :=
  objectProperty_inverseImage_commHopfAlgCatOpEquiv _ _ _ fun H ↦
    (geometricallyReducedCommHopfAlg_iff_geometricallyReduced_hopfSpec k H).symm

/-- A finite-type affine group scheme over a field `k` has geometrically reduced structural morphism
if and only if its coordinate Hopf algebra satisfies `geometricallyReducedCommHopfAlgProperty`. -/
theorem geometricallyReduced_iff_geometricallyReduced_coordinate (k : Type u) [Field k]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    GeometricallyReduced G.obj.obj.X.hom ↔
      geometricallyReducedCommHopfAlgProperty k
        ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj
          G).unop.obj :=
  finiteType_objectProperty_iff_coordinate k
    (geometricallyReducedAffineGroupSchemeProperty (CommRingCat.of k))
    (geometricallyReducedCommHopfAlgProperty k)
    (geometricallyReducedAffineGroupSchemeProperty_inverseImage k) G

/-- Object property on affine group schemes over a field `k` selecting those whose geometric points
act semisimply in every finite-dimensional representation. -/
def geometricallySemisimplePointsAffineGroupSchemeProperty (k : Type u) [Field k] :
    ObjectProperty (AffineGroupSchemeCat (CommRingCat.of k)) :=
  (geometricallySemisimplePointsCommHopfAlgProperty k).op.inverseImage
    (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).inverse

/-- Explicit definition of `geometricallySemisimplePointsAffineGroupSchemeProperty`. -/
theorem geometricallySemisimplePointsAffineGroupSchemeProperty_def (k : Type u) [Field k] :
    geometricallySemisimplePointsAffineGroupSchemeProperty k =
      (geometricallySemisimplePointsCommHopfAlgProperty k).op.inverseImage
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).inverse := rfl

@[simp, grind =]
theorem geometricallySemisimplePointsAffineGroupSchemeProperty_iff (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) :
    geometricallySemisimplePointsAffineGroupSchemeProperty k G ↔
      geometricallySemisimplePointsCommHopfAlgProperty k
        ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).inverse.obj G).unop :=
  Iff.rfl

/-- Having geometrically semisimple points is invariant under isomorphism of affine group
schemes. -/
instance instIsClosedUnderIsomorphismsGeometricallySemisimplePoints (k : Type u) [Field k] :
    (geometricallySemisimplePointsAffineGroupSchemeProperty k).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    (((geometricallySemisimplePointsCommHopfAlgProperty k).op.inverseImage
      (commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of k)).inverse).IsClosedUnderIsomorphisms)

/-- Pulling `geometricallySemisimplePointsAffineGroupSchemeProperty` back along `Spec` recovers
`geometricallySemisimplePointsCommHopfAlgProperty`. -/
theorem geometricallySemisimplePointsAffineGroupSchemeProperty_inverseImage
    (k : Type u) [Field k] :
    (geometricallySemisimplePointsAffineGroupSchemeProperty k).inverseImage
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).functor =
      (geometricallySemisimplePointsCommHopfAlgProperty k).op := by
  rw [geometricallySemisimplePointsAffineGroupSchemeProperty_def]
  exact ObjectProperty.inverseImage_functor_inverseImage_inverse _ _

open torusCommHopfAlgProperty in
/-- **Scheme-side torus characterization**: a finite-type affine group scheme `G` over a field `k`
is a torus if and only if it is of multiplicative type, geometrically connected, and geometrically
reduced. -/
theorem torusAffineGroupSchemeProperty_iff_multiplicativeType_connected_reduced
    (k : Type u) [Field k]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    torusAffineGroupSchemeProperty k G ↔
      multiplicativeTypeAffineGroupSchemeProperty k G ∧
        GeometricallyConnected G.obj.obj.X.hom ∧
        GeometricallyReduced G.obj.obj.X.hom := by
  rw [torusAffineGroupSchemeProperty_iff, multiplicativeTypeAffineGroupSchemeProperty_iff,
    geometricallyConnected_iff_geometricallyConnected_coordinate,
    geometricallyReduced_iff_geometricallyReduced_coordinate]
  exact iff_multiplicativeType_and_geometricallyConnected_and_geometricallyReduced k _

/-- **Scheme-side geometric-semisimplicity recognition for tori**: a geometrically reduced,
geometrically connected finite-type affine group scheme `G` over a field `k` is a torus if and only
if `G` is commutative (`IsCommMonObj G.obj.obj.X`) and has geometrically semisimple points. -/
theorem torusAffineGroupSchemeProperty_iff_isCommMonObj_and_geometricallySemisimplePoints
    (k : Type u) [Field k]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hred : GeometricallyReduced G.obj.obj.X.hom)
    (hconn : GeometricallyConnected G.obj.obj.X.hom) :
    torusAffineGroupSchemeProperty k G ↔
      IsCommMonObj G.obj.obj.X ∧
        geometricallySemisimplePointsAffineGroupSchemeProperty k G.obj := by
  let H := ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj G).unop
  have hredH := (geometricallyReduced_iff_geometricallyReduced_coordinate k G).mp hred
  have hconnH := (geometricallyConnected_iff_geometricallyConnected_coordinate k G).mp hconn
  let _ : Algebra.IsGeometricallyReduced k H := hredH.isGeometricallyReduced
  rw [torusAffineGroupSchemeProperty_iff, isCommMonObj_iff_isCocomm_finiteType_coordinate,
    finiteType_objectProperty_iff_coordinate k
      (geometricallySemisimplePointsAffineGroupSchemeProperty k)
      (geometricallySemisimplePointsCommHopfAlgProperty k)
      (geometricallySemisimplePointsAffineGroupSchemeProperty_inverseImage k) G]
  exact torusCommHopfAlgProperty_iff_isCocomm_and_geometricallySemisimplePoints H hconnH

/-- **Smooth corollary of torus recognition**: a smooth, geometrically connected finite-type affine
group scheme `G` over a field `k` is a torus if and only if `G` is commutative and has geometrically
semisimple points. -/
theorem torusAffineGroupSchemeProperty_iff_isCommMonObj_semisimplePoints_of_smooth
    (k : Type u) [Field k]
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hsm : Smooth G.obj.obj.X.hom)
    (hconn : GeometricallyConnected G.obj.obj.X.hom) :
    torusAffineGroupSchemeProperty k G ↔
      IsCommMonObj G.obj.obj.X ∧
        geometricallySemisimplePointsAffineGroupSchemeProperty k G.obj := by
  let H := ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj G).unop
  let _ : Algebra.Smooth k H := (smooth_iff_algebraSmooth_coordinate k G).mp hsm
  have hred : GeometricallyReduced G.obj.obj.X.hom :=
    (geometricallyReduced_iff_geometricallyReduced_coordinate k G).mpr
      (geometricallyReducedCommHopfAlgProperty.of_isGeometricallyReduced H.obj)
  exact torusAffineGroupSchemeProperty_iff_isCommMonObj_and_geometricallySemisimplePoints
    k G hred hconn

/-- **Every affine group scheme of multiplicative type over a field is linearly reductive.** -/
@[grind →]
theorem multiplicativeTypeAffineGroupSchemeProperty.linearlyReductive
    {k : Type u} [Field k]
    {G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hG : multiplicativeTypeAffineGroupSchemeProperty k G) :
    linearlyReductiveAffineGroupSchemeProperty k G.obj := by
  rw [finiteType_objectProperty_iff_coordinate k
    (linearlyReductiveAffineGroupSchemeProperty k)
    (linearlyReductiveCommHopfAlgProperty k)
    (linearlyReductiveAffineGroupSchemeProperty_inverseImage k) G]
  exact ((multiplicativeTypeAffineGroupSchemeProperty_iff k G).mp hG).linearlyReductive

/-- **Every torus affine group scheme over a field (in arbitrary characteristic) is linearly
reductive.** -/
@[grind →]
theorem torusAffineGroupSchemeProperty.linearlyReductive
    {k : Type u} [Field k]
    {G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hG : torusAffineGroupSchemeProperty k G) :
    linearlyReductiveAffineGroupSchemeProperty k G.obj :=
  (hG.multiplicativeType k G).linearlyReductive

/-- The fully faithful forgetful embedding from affine group schemes of multiplicative type to
linearly reductive affine group schemes over `k`. -/
noncomputable def multiplicativeTypeToLinearlyReductiveFunctor (k : Type u) [Field k] :
    MultiplicativeTypeAffineGroupSchemeCat k ⥤ LinearlyReductiveAffineGroupSchemeCat k :=
  (linearlyReductiveAffineGroupSchemeProperty k).lift
    ((multiplicativeTypeAffineGroupSchemeProperty k).ι ⋙
      (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι)
    (fun T ↦ T.property.linearlyReductive)

/-- Explicit definition of `multiplicativeTypeToLinearlyReductiveFunctor`. -/
theorem multiplicativeTypeToLinearlyReductiveFunctor_def (k : Type u) [Field k] :
    multiplicativeTypeToLinearlyReductiveFunctor k =
      (linearlyReductiveAffineGroupSchemeProperty k).lift
        ((multiplicativeTypeAffineGroupSchemeProperty k).ι ⋙
          (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι)
        (fun T ↦ T.property.linearlyReductive) := rfl

@[simp, grind =]
theorem multiplicativeTypeToLinearlyReductiveFunctor_obj_obj (k : Type u) [Field k]
    (T : MultiplicativeTypeAffineGroupSchemeCat k) :
    ((multiplicativeTypeToLinearlyReductiveFunctor k).obj T).obj = T.obj.obj := rfl

/-- `multiplicativeTypeToLinearlyReductiveFunctor k` is faithful. -/
instance instFaithfulMultiplicativeTypeToLinearlyReductiveFunctor (k : Type u) [Field k] :
    (multiplicativeTypeToLinearlyReductiveFunctor k).Faithful :=
  Functor.Faithful.of_comp_iso ((linearlyReductiveAffineGroupSchemeProperty k).liftCompιIso _ _)

/-- `multiplicativeTypeToLinearlyReductiveFunctor k` is full. -/
instance instFullMultiplicativeTypeToLinearlyReductiveFunctor (k : Type u) [Field k] :
    (multiplicativeTypeToLinearlyReductiveFunctor k).Full :=
  Functor.Full.of_comp_faithful_iso
    ((linearlyReductiveAffineGroupSchemeProperty k).liftCompιIso _ _)

namespace AffineGroupSchemeCat

/-- The multiplicative group scheme `𝔾ₘ` bundled in `FiniteTypeAffineGroupSchemeCat`. -/
noncomputable abbrev multiplicativeFiniteTypeObj (R : Type u) [CommRing R] :
    FiniteTypeAffineGroupSchemeCat (CommRingCat.of R) :=
  DiagonalizableGroup.finiteTypeGroupScheme R DiagonalizableGroup.multiplicativeCharacterGroup

/-- The roots-of-unity group scheme `μₙ` bundled in `FiniteTypeAffineGroupSchemeCat`. -/
noncomputable abbrev rootsOfUnityFiniteTypeObj (R : Type u) [CommRing R] (n : ℕ) :
    FiniteTypeAffineGroupSchemeCat (CommRingCat.of R) :=
  DiagonalizableGroup.finiteTypeGroupScheme R (RootsOfUnityGroup.characterGroup n)

end AffineGroupSchemeCat

/-- Over any field `k`, `𝔾_{m, k}` satisfies `torusAffineGroupSchemeProperty k`. -/
theorem torusAffineGroupSchemeProperty_multiplicativeFiniteTypeObj (k : Type u) [Field k] :
    torusAffineGroupSchemeProperty k (AffineGroupSchemeCat.multiplicativeFiniteTypeObj k) := by
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let H := DiagonalizableGroup.coordinateRing k DiagonalizableGroup.multiplicativeCharacterGroup
  have hFree : IsMulTorsionFree DiagonalizableGroup.multiplicativeCharacterGroup := by
    refine ⟨fun n hn a b _ hpow ↦ ?_⟩
    have hpow' : a.down ^ n = b.down ^ n := congrArg ULift.down hpow
    have hz : (n : ℤ) • (a.down.toAdd - b.down.toAdd) = 0 := by
      rw [smul_sub, sub_eq_zero]
      simpa only [toAdd_pow, natCast_zsmul] using congrArg Multiplicative.toAdd hpow'
    have heq := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn))
    exact ULift.ext (by rw [← ofAdd_toAdd a.down, heq, ofAdd_toAdd])
  let _ := hFree
  have hE : torusAffineGroupSchemeProperty k (E.functor.obj (op H)) := by
    rw [← ObjectProperty.prop_inverseImage_iff (torusAffineGroupSchemeProperty k) E.functor (op H),
      torusAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff]
    exact splitTorusCommHopfAlgProperty.torus k H (splitTorusCommHopfAlgProperty_coordinateRing k _)
  exact (torusAffineGroupSchemeProperty k).prop_of_iso
    (DiagonalizableGroup.finiteTypeGroupSchemeIso k
      DiagonalizableGroup.multiplicativeCharacterGroup) hE

/-- Over any field `k` and `n : ℕ`, `μ_{n, k}` is of multiplicative type. -/
theorem multiplicativeType_rootsOfUnityFiniteTypeObj (k : Type u) [Field k] (n : ℕ) :
    multiplicativeTypeAffineGroupSchemeProperty k
      (AffineGroupSchemeCat.rootsOfUnityFiniteTypeObj k n) :=
  DiagonalizableGroup.multiplicativeTypeAffineGroupSchemeProperty_groupScheme k
    (RootsOfUnityGroup.characterGroup n)

/-- Over any field `k` and `n : ℕ`, `μ_{n, k}` is linearly reductive. -/
theorem linearlyReductive_rootsOfUnityFiniteTypeObj (k : Type u) [Field k] (n : ℕ) :
    linearlyReductiveAffineGroupSchemeProperty k
      (AffineGroupSchemeCat.rootsOfUnityFiniteTypeObj k n).obj :=
  (multiplicativeType_rootsOfUnityFiniteTypeObj k n).linearlyReductive

/-- The `ℚ`-points of `𝔾_{m, ℚ}` form a nontrivial group (`2 ≠ 1`). -/
instance instNontrivialRatPointsMultiplicativeFiniteTypeObj :
    Nontrivial
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (AffineGroupSchemeCat.multiplicativeFiniteTypeObj ℚ).obj.obj.X) := by
  rw [DiagonalizableGroup.finiteTypeGroupScheme_obj_obj]
  let u : ℚˣ := Units.mk0 2 (by norm_num)
  have hne : u ≠ 1 := fun h ↦ by
    have hval : (2 : ℚ) = 1 := congrArg Units.val h
    norm_num at hval
  exact ⟨(DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ℚ) (A := ℚ)).symm u,
    1, fun heq ↦ hne
      ((DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
        (R := ℚ) (A := ℚ)).symm.injective (heq.trans (map_one _).symm))⟩

/-- The `ℚ`-points of `μ_{2, ℚ}` form a nontrivial group (`-1 ≠ 1`). -/
instance instNontrivialRatPointsRootsOfUnityTwo :
    Nontrivial
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (AffineGroupSchemeCat.rootsOfUnityFiniteTypeObj ℚ 2).obj.obj.X) := by
  rw [DiagonalizableGroup.finiteTypeGroupScheme_obj_obj]
  let ζ : rootsOfUnity 2 ℚ := ⟨-1, by simp⟩
  have hne : ζ ≠ 1 := fun h ↦ by
    have hval : (-1 : ℚ) = 1 := congrArg (fun u : rootsOfUnity 2 ℚ ↦ ((u : ℚˣ) : ℚ)) h
    norm_num at hval
  exact ⟨(RootsOfUnityGroup.schemePointsMulEquiv (R := ℚ) (A := ℚ) 2).symm ζ, 1, fun heq ↦
    hne ((RootsOfUnityGroup.schemePointsMulEquiv (R := ℚ) (A := ℚ) 2).symm.injective
      (heq.trans (map_one _).symm))⟩

/-- `[Nontrivial]` separation over `ℚ`: `μ_{2, ℚ}` is of multiplicative type and linearly
reductive, yet is NOT a torus because its coordinate algebra `ℚ[ℤ/2ℤ]` contains the nontrivial
idempotent `(1 + g) / 2` and hence is not geometrically connected. -/
theorem not_torusAffineGroupSchemeProperty_rootsOfUnityTwo_rat :
    ¬ torusAffineGroupSchemeProperty ℚ (AffineGroupSchemeCat.rootsOfUnityFiniteTypeObj ℚ 2) := by
  intro hTorus
  have hconn := geometricallyConnected_of_torusAffineGroupSchemeProperty ℚ
    (AffineGroupSchemeCat.rootsOfUnityFiniteTypeObj ℚ 2) hTorus
  rw [DiagonalizableGroup.finiteTypeGroupScheme_obj_obj, DiagonalizableGroup.groupScheme_def]
    at hconn
  have hidem_all := (geometricallyConnected_hopfSpec_iff_idempotent_eq_zero_or_one ℚ
    (DiagonalizableGroup.coordinateRing ℚ (RootsOfUnityGroup.characterGroup 2)).obj).mp hconn ℚ
  let g : RootsOfUnityGroup.characterGroup 2 := ULift.up (RootsOfUnityGroup.generator 2)
  have hg_ne : g ≠ 1 := fun hg ↦
    one_ne_zero (congrArg Multiplicative.toAdd (congrArg ULift.down hg) : (1 : ZMod 2) = 0)
  have hg_sq : g * g = 1 := ULift.ext (by
    change RootsOfUnityGroup.generator 2 * RootsOfUnityGroup.generator 2 = 1
    rw [← sq]; exact RootsOfUnityGroup.generator_pow_eq_one 2)
  let s : MonoidAlgebra ℚ (RootsOfUnityGroup.characterGroup 2) :=
    _root_.MonoidAlgebra.single 1 1 + _root_.MonoidAlgebra.single g 1
  let x : MonoidAlgebra ℚ (RootsOfUnityGroup.characterGroup 2) := (2⁻¹ : ℚ) • s
  have hs_sq : s * s = (2 : ℚ) • s := by
    dsimp only [s]; rw [add_mul, mul_add, mul_add]
    simp only [_root_.MonoidAlgebra.single_mul_single, one_mul, mul_one, hg_sq]
    rw [add_comm (_root_.MonoidAlgebra.single g 1) (_root_.MonoidAlgebra.single 1 1), two_smul]
  have hx_idem : IsIdempotentElem x := by
    rw [IsIdempotentElem]; dsimp only [x]; rw [smul_mul_smul_comm, hs_sq, smul_smul]; norm_num
  let e : (DiagonalizableGroup.coordinateRing ℚ (RootsOfUnityGroup.characterGroup 2)).obj ⊗[ℚ] ℚ :=
    x ⊗ₜ[ℚ] 1
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hx_idem.eq]
  let rid := Algebra.TensorProduct.rid ℚ ℚ (MonoidAlgebra ℚ (RootsOfUnityGroup.characterGroup 2))
  rcases hidem_all e he_idem with he0 | he1
  · have hr := congrArg rid he0; rw [map_zero] at hr
    have hx0 : x = 0 := by simpa [e, rid] using hr
    have hcoeff : x.coeff g = 0 := by rw [hx0]; rfl
    have hcoeff_val : x.coeff g = (2⁻¹ : ℚ) := by simp [x, s, hg_ne.symm]
    linarith
  · have hr := congrArg rid he1; rw [map_one] at hr
    have hx1 : x = 1 := by simpa [e, rid] using hr
    have hcoeff : x.coeff g = 0 := by rw [hx1]; simp [_root_.MonoidAlgebra.one_def, hg_ne.symm]
    have hcoeff_val : x.coeff g = (2⁻¹ : ℚ) := by simp [x, s, hg_ne.symm]
    linarith

/-! ### 2. Reductive–semisimple–simply-connected–adjoint taxonomy and rank-`n` separation -/

section SemisimpleTaxonomy

/-- The fully faithful forgetful embedding from reductive affine group schemes to linearly
reductive affine group schemes over a characteristic-zero field `k`. -/
noncomputable def reductiveToLinearlyReductiveFunctor (k : Type u) [Field k] [CharZero k] :
    ReductiveAffineGroupSchemeCat k ⥤ LinearlyReductiveAffineGroupSchemeCat k :=
  (linearlyReductiveAffineGroupSchemeProperty k).lift
    ((reductiveAffineGroupSchemeProperty k).ι ⋙
      (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι)
    (fun G ↦ G.property.linearlyReductive)

/-- Explicit definition of `reductiveToLinearlyReductiveFunctor`. -/
theorem reductiveToLinearlyReductiveFunctor_def (k : Type u) [Field k] [CharZero k] :
    reductiveToLinearlyReductiveFunctor k =
      (linearlyReductiveAffineGroupSchemeProperty k).lift
        ((reductiveAffineGroupSchemeProperty k).ι ⋙
          (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι)
        (fun G ↦ G.property.linearlyReductive) := rfl

@[simp, grind =]
theorem reductiveToLinearlyReductiveFunctor_obj_obj (k : Type u) [Field k] [CharZero k]
    (G : ReductiveAffineGroupSchemeCat k) :
    ((reductiveToLinearlyReductiveFunctor k).obj G).obj = G.obj.obj := rfl

/-- `reductiveToLinearlyReductiveFunctor k` is faithful. -/
instance instFaithfulReductiveToLinearlyReductiveFunctor (k : Type u) [Field k] [CharZero k] :
    (reductiveToLinearlyReductiveFunctor k).Faithful :=
  Functor.Faithful.of_comp_iso ((linearlyReductiveAffineGroupSchemeProperty k).liftCompιIso _ _)

/-- `reductiveToLinearlyReductiveFunctor k` is full. -/
instance instFullReductiveToLinearlyReductiveFunctor (k : Type u) [Field k] [CharZero k] :
    (reductiveToLinearlyReductiveFunctor k).Full :=
  Functor.Full.of_comp_faithful_iso
    ((linearlyReductiveAffineGroupSchemeProperty k).liftCompιIso _ _)

/-- Over any field `k` and rank `n : ℕ`, `SpecialLinear.groupScheme k n` satisfies
`semisimpleAffineGroupSchemeProperty k`. -/
theorem semisimpleAffineGroupSchemeProperty_specialLinear (k : Type u) [Field k] (n : ℕ) :
    semisimpleAffineGroupSchemeProperty k
      ⟨⟨SpecialLinear.groupScheme k n, by
          rw [affineGroupSchemeProperty_iff, SpecialLinear.groupScheme_X_left]; infer_instance⟩,
        by rw [finiteTypeAffineGroupSchemeProperty_iff]; infer_instance⟩ := by
  let slFT : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k) :=
    ⟨⟨SpecialLinear.groupScheme k n, by
        rw [affineGroupSchemeProperty_iff, SpecialLinear.groupScheme_X_left]; infer_instance⟩,
      by rw [finiteTypeAffineGroupSchemeProperty_iff]; infer_instance⟩
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let H := SpecialLinear.finiteTypeCoordinateHopfAlgebra k n
  have hE : semisimpleAffineGroupSchemeProperty k (E.functor.obj (op H)) := by
    rw [← ObjectProperty.prop_inverseImage_iff
        (semisimpleAffineGroupSchemeProperty k) E.functor (op H),
      semisimpleAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff]
    exact SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n
  let eIso : E.functor.obj (op H) ≅ slFT :=
    finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso k (op H) ≪≫
      (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso
        ((affineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso
          (eqToIso (congrArg (fun X ↦ (hopfSpec (CommRingCat.of k)).obj (op X))
            (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n)) ≪≫
            eqToIso (SpecialLinear.groupScheme_def k n).symm))
  exact (semisimpleAffineGroupSchemeProperty k).prop_of_iso eIso hE

/-- The special linear group `SL_{n, k}` bundled as an object of `SemisimpleAffineGroupSchemeCat k`
over any field `k` and rank `n : ℕ`. -/
noncomputable def slSemisimpleObj (k : Type u) [Field k] (n : ℕ) :
    SemisimpleAffineGroupSchemeCat k :=
  ⟨⟨⟨SpecialLinear.groupScheme k n, by
        rw [affineGroupSchemeProperty_iff, SpecialLinear.groupScheme_X_left]; infer_instance⟩,
      by rw [finiteTypeAffineGroupSchemeProperty_iff]; infer_instance⟩,
    semisimpleAffineGroupSchemeProperty_specialLinear k n⟩

@[simp, grind =]
theorem slSemisimpleObj_obj (k : Type u) [Field k] (n : ℕ) :
    (slSemisimpleObj k n).obj.obj.obj = SpecialLinear.groupScheme k n := rfl

/-- Canonical isomorphism identifying the underlying group scheme of `slSemisimpleObj k n` with
`SpecialLinear.groupScheme k n`. -/
noncomputable def slSemisimpleObjGrpIso (k : Type u) [Field k] (n : ℕ) :
    (slSemisimpleObj k n).obj.obj.obj ≅ SpecialLinear.groupScheme k n :=
  Iso.refl (SpecialLinear.groupScheme k n)

private noncomputable def slSemisimpleCoordinateObj (k : Type u) [Field k] (n : ℕ) :
    SemisimpleCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k n),
    (semisimpleCommHopfAlgProperty k).prop_of_iso
      (ObjectProperty.isoMk _ (eqToIso (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n)) :
        SpecialLinear.finiteTypeCoordinateHopfAlgebra k n ≅
          FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k n))
      (SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n)⟩

private noncomputable def slSemisimpleFunctorObjIso (k : Type u) [Field k] (n : ℕ) :
    (semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat k).functor.obj
        (op (slSemisimpleCoordinateObj k n)) ≅
      slSemisimpleObj k n :=
  let α := semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat.functorCompιIso k
  let eGrp := α.app (op (slSemisimpleCoordinateObj k n)) ≪≫
    eqToIso (SpecialLinear.groupScheme_def k n).symm
  (semisimpleAffineGroupSchemeProperty k).ι.preimageIso
    ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of k)).ι.preimageIso eGrp))

private theorem surjective_algebraMap_specialLinear_of_le_one (k : Type u) [Field k]
    {n : ℕ} (hn : n ≤ 1) :
    Function.Surjective (algebraMap k (SpecialLinear.coordinateHopfAlgebra k n)) := by
  have htop : (⊥ : Subalgebra k (SpecialLinear.coordinateHopfAlgebra k n)) = ⊤ := by
    rw [eq_top_iff, ← SpecialLinear.adjoin_range_map_genericMatrix k n, Algebra.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    interval_cases n
    · exact Fin.elim0 i
    · have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi hj; dsimp only
      have h00 : ((GeneralLinear.genericMatrix k 1).map
          (SpecialLinear.coordinateMap k 1).hom) 0 0 = 1 :=
        (Matrix.det_fin_one _).symm.trans (SpecialLinear.det_map_genericMatrix_coordinateMap k 1)
      rw [h00]; exact Subalgebra.one_mem _
  exact fun x ↦ Algebra.mem_bot.mp (htop.symm ▸ Algebra.mem_top)

private theorem simplyConnected_of_surjective_algebraMap (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k)
    (hsurj : Function.Surjective (algebraMap k H.obj.obj)) :
    simplyConnectedSemisimpleCommHopfAlgProperty k H := by
  rw [simplyConnectedSemisimpleCommHopfAlgProperty_iff_forall_surjective]
  intro K f hf
  have haug_ideal : (HopfIdeal.augmentation k H.obj.obj).toIdeal = ⊥ := by
    ext x
    rw [Ideal.mem_bot, HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
    obtain ⟨r, rfl⟩ := hsurj x
    have hr : r = 0 := by simpa using hx
    rw [hr, map_zero]
  have hker : CommHopfAlgCat.kernelHopfIdeal f.hom.hom = ⊥ := by
    ext x
    rw [← HopfIdeal.mem_toIdeal, CommHopfAlgCat.kernelHopfIdeal_toIdeal, haug_ideal,
      Ideal.map_bot, ← @HopfIdeal.bot_toIdeal k K.obj.obj, HopfIdeal.mem_toIdeal]
  let _ : Coalgebra.IsCocomm k K.obj.obj :=
    HopfIdeal.isCentral_bot_iff_isCocomm.mp (hker ▸ hf.isCentral_kernelHopfIdeal)
  let L := AlgebraicClosure k
  have hsolv : geometricallySolvablePointsCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) K.obj).obj :=
    geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm L _
  let eqv := semisimpleCommHopfAlgProperty.geometricFiberCounitBialgEquiv K.property hsolv
  have hsurjBK : Function.Surjective
      (algebraMap L (FiniteTypeCommHopfAlgCat.baseChange (K := L) K.obj)) := fun z ↦
    ⟨eqv z, by
      rw [← semisimpleCommHopfAlgProperty.geometricFiberCounitBialgEquiv_symm_apply K.property
        hsolv, eqv.symm_apply_apply]⟩
  have hsurjK : Function.Surjective (algebraMap k K.obj.obj) := by
    apply RingHom.FaithfullyFlat.codescendsAlong_surjective.of_tensorProduct_map
      (S := L) (Algebra.ofId k K.obj.obj)
    intro z
    obtain ⟨r, hr⟩ := hsurjBK z
    exact ⟨r ⊗ₜ[k] (1 : k), by simpa using hr⟩
  intro y
  obtain ⟨r, rfl⟩ := hsurjK y
  exact ⟨algebraMap k H.obj.obj r, f.hom.hom.hom.toAlgHom.commutes r⟩

/-- In degenerate ranks `n ≤ 1`, `SL_{n, k}` is a simply connected semisimple affine group scheme
over every field `k`. -/
theorem simplyConnectedSemisimpleAffineGroupSchemeProperty_slSemisimpleObj_of_le_one
    (k : Type u) [Field k] {n : ℕ} (hn : n ≤ 1) :
    simplyConnectedSemisimpleAffineGroupSchemeProperty k (slSemisimpleObj k n) := by
  let Hsl := slSemisimpleCoordinateObj k n
  have hSCH := simplyConnected_of_surjective_algebraMap k Hsl
    (surjective_algebraMap_specialLinear_of_le_one k hn)
  let Es := semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat k
  have hSCE : simplyConnectedSemisimpleAffineGroupSchemeProperty k (Es.functor.obj (op Hsl)) := by
    rwa [← ObjectProperty.prop_inverseImage_iff
        (simplyConnectedSemisimpleAffineGroupSchemeProperty k) Es.functor (op Hsl),
      simplyConnectedSemisimpleAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff]
  exact (simplyConnectedSemisimpleAffineGroupSchemeProperty k).prop_of_iso
    (slSemisimpleFunctorObjIso k n) hSCE

/-- The coordinate Hopf algebra `SemisimpleCommHopfAlgCat k` object for `PGL_{n, k}`. -/
noncomputable def pglSemisimpleCoordinateObj (k : Type u) [Field k] (n : ℕ) :
    SemisimpleCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.of k (ProjectiveGeneralLinear.coordinateHopfAlgebra n k),
    ProjectiveGeneralLinear.semisimpleCommHopfAlgProperty_coordinateHopfAlgebra n k⟩

/-- Explicit definition of `pglSemisimpleCoordinateObj`. -/
theorem pglSemisimpleCoordinateObj_def (k : Type u) [Field k] (n : ℕ) :
    pglSemisimpleCoordinateObj k n =
      ⟨FiniteTypeCommHopfAlgCat.of k (ProjectiveGeneralLinear.coordinateHopfAlgebra n k),
        ProjectiveGeneralLinear.semisimpleCommHopfAlgProperty_coordinateHopfAlgebra n k⟩ := rfl

/-- The projective general linear group `PGL_{n, k}` bundled as an object of
`SemisimpleAffineGroupSchemeCat k` over any field `k` and rank `n : ℕ`. -/
noncomputable def pglSemisimpleObj (k : Type u) [Field k] (n : ℕ) :
    SemisimpleAffineGroupSchemeCat k :=
  (semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat k).functor.obj
    (op (pglSemisimpleCoordinateObj k n))

/-- Explicit definition of `pglSemisimpleObj`. -/
theorem pglSemisimpleObj_def (k : Type u) [Field k] (n : ℕ) :
    pglSemisimpleObj k n =
      (semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat k).functor.obj
        (op (pglSemisimpleCoordinateObj k n)) := rfl

/-- Isomorphism identifying the underlying group scheme of `pglSemisimpleObj k n` with
`ProjectiveGeneralLinear.groupScheme n k`. -/
noncomputable def pglSemisimpleObjGrpIso (k : Type u) [Field k] (n : ℕ) :
    (pglSemisimpleObj k n).obj.obj.obj ≅ ProjectiveGeneralLinear.groupScheme n k :=
  ((semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat.functorCompιIso k).app
      (op (pglSemisimpleCoordinateObj k n))) ≪≫
    eqToIso (ConstantMultiplication.groupScheme_def k (n * n)
      (ProjectiveGeneralLinear.structureMatrix n k)).symm

/-- **Over every field `k` and rank `n : ℕ`, `PGL_{n, k}` is an adjoint semisimple affine group
scheme.** -/
theorem adjointSemisimpleAffineGroupSchemeProperty_pglSemisimpleObj
    (k : Type u) [Field k] (n : ℕ) :
    adjointSemisimpleAffineGroupSchemeProperty k (pglSemisimpleObj k n) := by
  dsimp only [pglSemisimpleObj]
  rw [← ObjectProperty.prop_inverseImage_iff
      (adjointSemisimpleAffineGroupSchemeProperty k)
      (semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat k).functor
      (op (pglSemisimpleCoordinateObj k n)),
    adjointSemisimpleAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff,
    adjointSemisimpleCommHopfAlgProperty_iff]
  exact ProjectiveGeneralLinear.centerDefiningIdeal_eq_augmentation n k

private theorem negOneScalarPoint_ne_one :
    SpecialLinear.rootsOfUnityScalarPoints 2
      ((RootsOfUnityGroup.pointsMulEquiv (R := ℚ) (A := ℚ) 2).symm ⟨-1, by simp⟩) ≠ 1 := by
  intro hg_one
  let ζ : rootsOfUnity 2 ℚ := ⟨-1, by simp⟩
  have hmat := congrArg (fun p ↦
    (((SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2 p :
      Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0)) hg_one
  rw [SpecialLinear.coe_pointsMulEquiv_rootsOfUnityScalarPoints, MulEquiv.apply_symm_apply] at hmat
  have h1 : (((SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2 1 :
      Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0) = 1 := by
    rw [map_one]; rfl
  have hneg1 : (Matrix.scalar (Fin 2) ((ζ : ℚˣ) : ℚ)) 0 0 = (-1 : ℚ) := by
    simp [ζ, Matrix.scalar_apply]
  rw [h1, hneg1] at hmat
  norm_num at hmat

/-- Over `ℚ`, `SL_{2, ℚ}` is semisimple yet NOT adjoint, since `-I₂ ∈ SL₂(ℚ)` is a nontrivial
universally central point. -/
theorem not_adjointSemisimpleAffineGroupSchemeProperty_slSemisimpleObj_two_rat :
    ¬ adjointSemisimpleAffineGroupSchemeProperty ℚ (slSemisimpleObj ℚ 2) := by
  intro hadj
  let Hsl := slSemisimpleCoordinateObj ℚ 2
  let Es := semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat ℚ
  have hadjE := (adjointSemisimpleAffineGroupSchemeProperty ℚ).prop_of_iso
    (slSemisimpleFunctorObjIso ℚ 2).symm hadj
  have hadjH : adjointSemisimpleCommHopfAlgProperty ℚ Hsl := by
    rwa [← ObjectProperty.prop_inverseImage_iff
        (adjointSemisimpleAffineGroupSchemeProperty ℚ) Es.functor (op Hsl),
      adjointSemisimpleAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff] at hadjE
  let f := (RootsOfUnityGroup.pointsMulEquiv (R := ℚ) (A := ℚ) 2).symm ⟨-1, by simp⟩
  exact negOneScalarPoint_ne_one
    ((adjointSemisimpleCommHopfAlgProperty_iff_forall_isCentralPoint_eq_one Hsl).mp
      hadjH (CommAlgCat.of ℚ ℚ) _ (SpecialLinear.isCentralPoint_rootsOfUnityScalarPoints 2 f))

/-- Over `ℚ`, `PGL_{2, ℚ}` is adjoint semisimple yet NOT simply connected, witnessed by the
non-isomorphic central isogeny `SL_{2, ℚ} → PGL_{2, ℚ}` whose kernel contains `-I₂ ≠ I₂`. -/
theorem not_simplyConnectedSemisimpleAffineGroupSchemeProperty_pglSemisimpleObj_two_rat :
    ¬ simplyConnectedSemisimpleAffineGroupSchemeProperty ℚ (pglSemisimpleObj ℚ 2) := by
  intro hSC
  have hSCH : simplyConnectedSemisimpleCommHopfAlgProperty ℚ (pglSemisimpleCoordinateObj ℚ 2) := by
    dsimp only [pglSemisimpleObj] at hSC
    rwa [← ObjectProperty.prop_inverseImage_iff
        (simplyConnectedSemisimpleAffineGroupSchemeProperty ℚ)
        (semisimpleCommHopfAlgCatOpEquivSemisimpleAffineGroupSchemeCat ℚ).functor
        (op (pglSemisimpleCoordinateObj ℚ 2)),
      simplyConnectedSemisimpleAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff] at hSC
  let φ : pglSemisimpleCoordinateObj ℚ 2 ⟶ slSemisimpleCoordinateObj ℚ 2 :=
    ObjectProperty.homMk (ObjectProperty.homMk (SpecialLinear.conjugationMap 2 ℚ))
  have hinj := CommHopfAlgCat.Hom.mapPointsFunctor_app_injective_of_surjective
    (SpecialLinear.conjugationMap 2 ℚ)
    (hSCH.surjective φ (SpecialLinear.isCentralIsogeny_conjugationMap 2 ℚ)) (CommAlgCat.of ℚ ℚ)
  let f := (RootsOfUnityGroup.pointsMulEquiv (R := ℚ) (A := ℚ) 2).symm ⟨-1, by simp⟩
  let g := SpecialLinear.rootsOfUnityScalarPoints 2 f
  have hmem : SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2 g ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℚ) := by
    rw [Subgroup.mem_center_iff]; intro M
    exact (SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2).symm.injective (by
      rw [map_mul, map_mul, MulEquiv.symm_apply_apply]
      exact ((SpecialLinear.isCentralPoint_rootsOfUnityScalarPoints 2 f).commute _).symm)
  have hmap1 : (CommHopfAlgCat.Hom.mapPointsFunctor (SpecialLinear.conjugationMap 2 ℚ)).app
      (CommAlgCat.of ℚ ℚ) g = 1 := by
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
    exact (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff (SpecialLinear.conjugationMap 2 ℚ)
      (CommAlgCat.of ℚ ℚ) g).mpr
      ((SpecialLinear.mem_quotientPointsSubgroup_kernelHopfIdeal_conjugationMap_iff
        2 (CommAlgCat.of ℚ ℚ) g).mpr hmem)
  exact negOneScalarPoint_ne_one (hinj (hmap1.trans (map_one _).symm))

/-- The `ℚ`-points of `SL_{2, ℚ}` are nontrivial. -/
instance instNontrivialRatPointsSLSemisimpleObjTwo :
    Nontrivial
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (slSemisimpleObj ℚ 2).obj.obj.obj.X) := by
  rw [slSemisimpleObj_obj]
  let ζ : rootsOfUnity 2 ℚ := ⟨-1, by simp⟩
  let m : Matrix.SpecialLinearGroup (Fin 2) ℚ := SpecialLinear.rootsOfUnityScalarSL 2 ζ
  have hm_ne : m ≠ 1 := fun hm ↦ by
    have h00 : (m : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by rw [hm]; rfl
    have hneg : (m : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = -1 := by simp [m, ζ, Matrix.scalar_apply]
    linarith
  exact ⟨(SpecialLinear.schemePointsMulEquiv 2 ℚ).symm m, 1, fun h ↦
    hm_ne ((SpecialLinear.schemePointsMulEquiv 2 ℚ).symm.injective (h.trans (map_one _).symm))⟩

/-- The `ℚ`-points of `PGL_{2, ℚ}` are nontrivial, witnessed by conjugation by `diag(2, 1)`. -/
instance instNontrivialRatPointsPGLSemisimpleObjTwo :
    Nontrivial
      ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (pglSemisimpleObj ℚ 2).obj.obj.obj.X) := by
  let gGL : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    Units.mk (Matrix.diagonal ![2, 1]) (Matrix.diagonal ![2⁻¹, 1])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hg_not_center : gGL ∉ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℚ) := by
    intro hmem
    let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    let E01_inv : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i < j then -1 else 0
    let u01 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
      Units.mk E01 E01_inv
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E01_inv, Matrix.mul_apply,
          Fin.sum_univ_two])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E01_inv, Matrix.mul_apply,
          Fin.sum_univ_two])
    have heq := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦
      (u : Matrix (Fin 2) (Fin 2) ℚ) 0 1) (Subgroup.mem_center_iff.mp hmem u01)
    simp [gGL, u01, E01, Matrix.mul_apply, Fin.sum_univ_two] at heq
  let σ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.GeneralLinearGroup.innerAut gGL
  have hσ_ne : σ ≠ 1 := fun h1 ↦
    hg_not_center ((Matrix.GeneralLinearGroup.innerAut_eq_one_iff gGL).mp h1)
  let q := (ProjectiveGeneralLinear.pointsMulEquiv 2 ℚ (CommAlgCat.of ℚ ℚ)).symm σ
  have hq_ne : q ≠ 1 := fun hq1 ↦
    hσ_ne ((ProjectiveGeneralLinear.pointsMulEquiv 2 ℚ (CommAlgCat.of ℚ ℚ)).symm.injective
      (hq1.trans (map_one _).symm))
  let hPres := ConstantMultiplication.groupScheme_def ℚ 4
    (ProjectiveGeneralLinear.structureMatrix 2 ℚ)
  let pSpec := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 ℚ) ℚ hPres q
  let oneSpec := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 ℚ) ℚ hPres 1
  have hp_ne : pSpec ≠ oneSpec := fun h ↦ hq_ne
    ((TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 ℚ) ℚ hPres).injective h)
  let eX := (Grp.forget _).mapIso (pglSemisimpleObjGrpIso ℚ 2)
  exact ⟨pSpec ≫ eX.inv, oneSpec ≫ eX.inv, fun h ↦ hp_ne ((cancel_mono eX.inv).mp h)⟩

/-- Over any field `k`, `𝔾_{m, k}` satisfies `reductiveAffineGroupSchemeProperty k`. -/
theorem reductiveAffineGroupSchemeProperty_multiplicativeFiniteTypeObj (k : Type u) [Field k] :
    reductiveAffineGroupSchemeProperty k (AffineGroupSchemeCat.multiplicativeFiniteTypeObj k) :=
  torusAffineGroupSchemeProperty.reductive k _
    (torusAffineGroupSchemeProperty_multiplicativeFiniteTypeObj k)

/-- Over `ℚ`, `𝔾_{m, ℚ}` satisfies `reductiveAffineGroupSchemeProperty ℚ`. -/
theorem reductiveAffineGroupSchemeProperty_multiplicativeFiniteTypeObj_rat :
    reductiveAffineGroupSchemeProperty ℚ (AffineGroupSchemeCat.multiplicativeFiniteTypeObj ℚ) :=
  reductiveAffineGroupSchemeProperty_multiplicativeFiniteTypeObj ℚ

/-- `[Nontrivial]` separation over `ℚ`: `𝔾_{m, ℚ}` is reductive yet NOT semisimple, because its
cocommutative coordinate Hopf algebra `ℚ[ℤ]` is nontrivial (`T ≠ 1`), contradicting triviality of
commutative images (`hom_eq_unit_comp_counit`) on the identity morphism in characteristic zero. -/
theorem not_semisimpleAffineGroupSchemeProperty_multiplicativeFiniteTypeObj_rat :
    ¬ semisimpleAffineGroupSchemeProperty ℚ
      (AffineGroupSchemeCat.multiplicativeFiniteTypeObj ℚ) := by
  intro hSS
  let G0 : FGCommGrpCat.{0} := DiagonalizableGroup.multiplicativeCharacterGroup.{0}
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat ℚ
  let H := DiagonalizableGroup.coordinateRing ℚ G0
  have hSSE := (semisimpleAffineGroupSchemeProperty ℚ).prop_of_iso
    (DiagonalizableGroup.finiteTypeGroupSchemeIso ℚ G0).symm hSS
  have hSSH : semisimpleCommHopfAlgProperty ℚ H := by
    rwa [← ObjectProperty.prop_inverseImage_iff
        (semisimpleAffineGroupSchemeProperty ℚ) E.functor (op H),
      semisimpleAffineGroupSchemeProperty_inverseImage, ObjectProperty.op_iff] at hSSE
  let g : G0 := ULift.up (Multiplicative.ofAdd 1)
  have hg_ne : g ≠ 1 := fun hg ↦ by
    have h1 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd (congrArg ULift.down hg)
    norm_num at h1
  let _ : Coalgebra.IsCocomm ℚ H.obj :=
    inferInstanceAs (Coalgebra.IsCocomm ℚ (MonoidAlgebra ℚ G0))
  have heval : (_root_.MonoidAlgebra.single g (1 : ℚ)) =
      (Bialgebra.unitBialgHom ℚ H)
        (Coalgebra.counit (_root_.MonoidAlgebra.single g (1 : ℚ))) :=
    congrArg (fun f ↦ f.hom (_root_.MonoidAlgebra.single g (1 : ℚ)))
      (hSSH.hom_eq_unit_comp_counit (𝟙 H.obj))
  rw [_root_.MonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one] at heval
  have hcoeff := congrArg (fun p : MonoidAlgebra ℚ G0 ↦ p.coeff g) heval
  have hlhs : (_root_.MonoidAlgebra.single g (1 : ℚ)).coeff g = 1 := by simp
  have hrhs : (1 : MonoidAlgebra ℚ G0).coeff g = 0 := by
    rw [_root_.MonoidAlgebra.one_def]; simp [hg_ne.symm]
  rw [hlhs, hrhs] at hcoeff
  norm_num at hcoeff

end SemisimpleTaxonomy

end TauCeti
