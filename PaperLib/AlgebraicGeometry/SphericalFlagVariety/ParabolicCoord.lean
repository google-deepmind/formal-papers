module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyCoord
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicLie

import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Connected.Generated
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Tangent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.Tangent
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Tangent

/-!
# Coordinate Hopf Algebras and Tangent Lie Algebras of Standard Parabolic Subgroups

For a split semisimple Chevalley datum `D : TauCeti.DynkinType.ChevalleyDatum t ht`, a field `K`,
and a subset `J : Set (Fin t.rank)`, this module constructs the coordinate Hopf algebra
`D.parabolicRing K J` of the standard parabolic subgroup scheme `P_{D,J}/K`, identifies its
`K`-points and tangent Lie algebra, and constructs the adjoint action of `D.points K`.

Field hypotheses vary by result:
- Over any field `K`: `rootCoordMap`, `coordIdeal_toIdeal_le_ker_rootCoordMap`,
  `coordIdeal_toIdeal_le_ker_weightTorus`, `pointsMulEquiv_rootCoordMap`,
  `pointsMulEquiv_weightTorusBaseChangeCoordinateMap`, `parabolicCoordGenMap`, `parabolicIdeal`,
  `parabolicRing`, `borelIdeal`, `borelRing`, `coordIdeal_le_parabolicIdeal`,
  `parabolicQuotientMap`, `mkQuotient_comp_parabolicQuotientMap`, `parabolicSubgroupMapEquiv`,
  `parabolicTangentLieSubalgebra`, `parabolicTangentLieSubalgebra_le_tangentLieSubalgebra`, and the
  finite-type / domain codomain instances (`instFiniteTypeParabolicRing`,
  `instIsDomainParabolicGenCodomain`, `instFiniteTypeParabolicGenCodomain`).
- Over any algebraically closed field `K` (no characteristic-zero assumption):
  `instConnectedSpaceParabolicRing`, `hopfIdealPointsSubgroup_parabolicIdeal`,
  `parabolicPointsEquiv`, `coe_parabolicPointsEquiv_apply`,
  `coordPointsEquiv_comp_parabolicQuotientMap`.
- Over any field `K` of characteristic zero (without assuming `[IsAlgClosed K]`):
  `instSmoothParabolicRing`, `instIsReducedParabolicRing`,
  `matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne`, `le_parabolicTangentLieSubalgebra`,
  `rootSubgroupPoints_conj_matrixRep`.
- Over an algebraically closed field `K` of characteristic zero:
  `instIrreducibleSpaceParabolicRing`, `instIsDomainParabolicRing`,
  `parabolicTangentLieSubalgebra_le`, `parabolicTangentLieSubalgebra_eq`,
  `borelTangentLieSubalgebra_eq`, `exists_innerAutGroup_conj_matrixRep`, `adjointActionGL`,
  `matrixRep_adjointActionGL`, `adjointActionGL_mem_innerAutGroup`,
  `adjointActionGL_rootSubgroupPoints`, `range_adjointActionGL`.

## Main declarations

Under `TauCeti.DynkinType.ChevalleyDatum`:
- Root and torus coordinate morphisms: `rootCoordMap`, `coordIdeal_toIdeal_le_ker_rootCoordMap`,
  `coordIdeal_toIdeal_le_ker_weightTorus`, `pointsMulEquiv_rootCoordMap`,
  `pointsMulEquiv_weightTorusBaseChangeCoordinateMap`.
- Parabolic coordinate Hopf algebra and global instances: `ParabolicCoordGenIdx`,
  `parabolicCoordGenCodomain`, `parabolicCoordGenMap`, `parabolicIdeal`, `parabolicRing`,
  `borelIdeal`, `borelRing`, `coordIdeal_le_parabolicIdeal`, `parabolicQuotientMap`,
  `mkQuotient_comp_parabolicQuotientMap`, `hopfIdealPointsSubgroup_parabolicIdeal`,
  `parabolicSubgroupMapEquiv`, `parabolicPointsEquiv`, `coe_parabolicPointsEquiv_apply`,
  `coordPointsEquiv_comp_parabolicQuotientMap`, `instFiniteTypeParabolicRing`,
  `instSmoothParabolicRing`, `instIsReducedParabolicRing`, `instIsDomainParabolicGenCodomain`,
  `instFiniteTypeParabolicGenCodomain`, `instConnectedSpaceParabolicRing`,
  `instIrreducibleSpaceParabolicRing`, `instIsDomainParabolicRing`.
- Tangent Lie algebra: `parabolicTangentLieSubalgebra`,
  `parabolicTangentLieSubalgebra_le_tangentLieSubalgebra`,
  `matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne`, `parabolicTangentLieSubalgebra_le`,
  `le_parabolicTangentLieSubalgebra`, `parabolicTangentLieSubalgebra_eq`,
  `borelTangentLieSubalgebra_eq`.
- Adjoint action: `rootSubgroupPoints_conj_matrixRep`, `exists_innerAutGroup_conj_matrixRep`,
  `adjointActionGL`, `matrixRep_adjointActionGL`, `adjointActionGL_mem_innerAutGroup`,
  `adjointActionGL_rootSubgroupPoints`, `range_adjointActionGL`.
-/

@[expose] public section

open CategoryTheory WithConv TensorProduct
open _root_.CommHopfAlgCat
open TauCeti.UniversalEnvelopingAlgebra TauCeti.SphericalFlagVariety
open scoped Matrix

universe u

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### All-root coordinate maps and weight-torus point compatibility -/

section RootCoord

variable (K : Type u) [Field K] [CharZero K]

/-- The transported base-changed coordinate morphism `O(GL_{D.dim}/K) ⟶ O(𝔾ₐ/K)` for any
numbered root `γ : Fin t.numRoots` of `D`. -/
noncomputable def rootCoordMap (γ : Fin t.numRoots) :
    GeneralLinear.coordinateHopfAlgebra K D.dim ⟶ AdditiveGroup.coordinateHopfAlgebra K :=
  kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap (t.chevalleySystem ht)
    (t.lieBasis ht).h D.representation D.lattice
    (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
    γ (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator γ)
    D.basis K

omit [CharZero K] in
/-- Every all-root coordinate morphism `D.rootCoordMap K γ` kills the defining ideal
`D.coordIdeal K` of `G_D/K`. -/
theorem coordIdeal_toIdeal_le_ker_rootCoordMap (γ : Fin t.numRoots) :
    (D.coordIdeal K).toIdeal ≤
      RingHom.ker (D.rootCoordMap K γ).hom.toAlgHom.toRingHom := by
  let IK := kostantToralBaseChangePresentationIdeal (t.lieBasis ht).rootGenerator
    (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight K
  let fZ := chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
    D.coordinateWeight γ
  let e := kostantToralBaseChangePresentationIso (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight K
  have hcomp : CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim) IK ≫
      (e.hom ≫ CommHopfAlgCat.baseChangeMap (K := K) fZ ≫
        (AdditiveGroup.coordinateHopfAlgebraBaseChangeIso ℤ K).hom) =
      D.rootCoordMap K γ := by
    rw [← Category.assoc, ← Category.assoc,
      mkQuotient_comp_kostantToralBaseChangePresentationIso_hom, Category.assoc, Category.assoc,
      ← Category.assoc (CommHopfAlgCat.baseChangeMap (K := K) _),
      ← (CommHopfAlgCat.baseChangeFunctor (K := K)).map_comp,
      mkQuotient_comp_chevalleyRootSubgroupToralCoordinateMap,
      CommHopfAlgCat.baseChangeFunctor_map, rootCoordMap,
      kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap_def]
  intro x hx
  have hx' : x ∈ IK.toIdeal := hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hval := DFunLike.congr_fun (congrArg (fun m ↦ m.hom.toAlgHom) hcomp) x
  rw [← hval]
  change (e.hom ≫ CommHopfAlgCat.baseChangeMap (K := K) fZ ≫
    (AdditiveGroup.coordinateHopfAlgebraBaseChangeIso ℤ K).hom).hom
    ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim) IK).hom x) = 0
  rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx', map_zero]

omit [CharZero K] in
/-- Over any field `K`, the weight-torus coordinate morphism kills the defining ideal
`D.coordIdeal K` of `G_D/K`. -/
theorem coordIdeal_toIdeal_le_ker_weightTorus :
    (D.coordIdeal K).toIdeal ≤
      RingHom.ker (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
        D.coordinateWeight).hom.toAlgHom.toRingHom := by
  let IK := kostantToralBaseChangePresentationIdeal (t.lieBasis ht).rootGenerator
    (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight K
  have hcomp := mkQuotient_comp_kostantWeightTorusToralBaseChangePresentationCoordinateMap
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
    D.coordinateWeight K
  intro x hx
  have hx' : x ∈ IK.toIdeal := hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hval := DFunLike.congr_fun (congrArg (fun m ↦ m.hom.toAlgHom) hcomp) x
  rw [← hval]
  change (kostantWeightTorusToralBaseChangePresentationCoordinateMap _ _ _ _ _ _ _ _ K).hom
    ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim) IK).hom x) = 0
  rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx', map_zero]

omit [CharZero K] in
/-- On `K`-points of `𝔾ₐ`, `D.rootCoordMap K γ` gives `D.rootSubgroupPoints γ K`. -/
theorem pointsMulEquiv_rootCoordMap (γ : Fin t.numRoots)
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra K →ₐ[K] K)) :
    GeneralLinear.pointsMulEquiv D.dim
        (toConv (q.ofConv.comp (D.rootCoordMap K γ).hom.toAlgHom)) =
      (D.rootSubgroupPoints γ K (AdditiveGroup.gaPointsMulEquiv q) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) := by
  let hMγ := kostantForm_chevalleySystem_smul_mem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
  let hnilγ := isNilpotent_apply_ι_chevalleySystem D.representation
    D.isNilpotent_representation_rootGenerator
  have hcomp := mkQuotient_comp_kostantRootSubgroupToralBaseChangePresentationCoordinateMap
    (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice hMγ hnilγ D.basis
    D.coordinateWeight K γ
  have hpt := pointsMulEquiv_kostantRootSubgroupToralBaseChangeCoordinateMap
    (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice hMγ hnilγ D.basis
    D.coordinateWeight K γ (CommAlgCat.of K K) q
  have h1 : GeneralLinear.pointsMulEquiv D.dim
      (toConv (q.ofConv.comp (D.rootCoordMap K γ).hom.toAlgHom)) =
      kostantRootSubgroupMatrix (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
        hMγ γ (hnilγ γ) D.basis
        ((@AdditiveGroup.gaPointsMulEquiv ℤ Int.instCommSemiring K _
          (Ring.toIntAlgebra K)).symm (AdditiveGroup.gaPointsMulEquiv q)) := by
    rw [← hpt]
    congr 1
    apply WithConv.ofConv_injective
    ext x
    erw [CommHopfAlgCat.quotientPointsHom_apply_apply,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply,
      WithConv.ofConv_toConv, AlgHom.comp_apply]
    have hx' := DFunLike.congr_fun (congrArg (fun m ↦ m.hom.toAlgHom) hcomp) x
    exact (congrArg q.ofConv hx').symm
  rw [h1, kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup, MulEquiv.apply_symm_apply,
    D.coe_rootSubgroupPoints]

omit [CharZero K] in
/-- On `K`-points of the split torus, `weightTorusBaseChangeCoordinateMap` gives `D.torusPoints K`.
-/
theorem pointsMulEquiv_weightTorusBaseChangeCoordinateMap
    (q : WithConv ((DiagonalizableGroup.coordinateRing K
      (SplitTorus.characterGroup (Fin t.rank))).obj →ₐ[K] K)) :
    GeneralLinear.pointsMulEquiv D.dim
        (toConv (q.ofConv.comp
          (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
            D.coordinateWeight).hom.toAlgHom)) =
      (D.torusPoints K (SplitTorus.pointsMulEquiv q) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) := by
  have hcomp := mkQuotient_comp_kostantWeightTorusToralBaseChangePresentationCoordinateMap
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
    D.coordinateWeight K
  have hpt := pointsMulEquiv_kostantWeightTorusToralBaseChangeCoordinateMap
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
    D.coordinateWeight K rfl (CommAlgCat.of K K) q
  have h1 : GeneralLinear.pointsMulEquiv D.dim
      (toConv (q.ofConv.comp
        (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
          D.coordinateWeight).hom.toAlgHom)) =
      (@kostantTorusMatrix (Fin t.rank) D.carrier _ D.lattice _ D.dim D.basis
        D.coordinateWeight K _ (Ring.toIntAlgebra K))
        (SplitTorus.pointsMulEquiv q) := by
    rw [← hpt]
    congr 1
    apply WithConv.ofConv_injective
    ext x
    erw [CommHopfAlgCat.quotientPointsHom_apply_apply,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply,
      WithConv.ofConv_toConv, AlgHom.comp_apply]
    have hx' := DFunLike.congr_fun (congrArg (fun m ↦ m.hom.toAlgHom) hcomp) x
    exact (congrArg q.ofConv hx').symm
  rw [h1, D.coe_torusPoints]

end RootCoord

/-! ### Coordinate Hopf algebra of `P_{D,J}/K` and `B_D/K` -/

section ParabolicHopf

variable (K : Type u) [Field K] [CharZero K]

/-- Indexing type for the generators of the standard parabolic subgroup `P_{D,J}/K`:
all positive roots, the `J`-indexed negative simple roots, and the weight torus. -/
abbrev ParabolicCoordGenIdx (t : DynkinType) (ht : t.Valid) (J : Set (Fin t.rank)) : Type :=
  Sum (Sum {γ : Fin t.numRoots // γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)}
    {i : Fin t.rank // i ∈ J}) Unit

/-- Codomain family of the generator coordinate morphisms for `P_{D,J}/K`. -/
noncomputable abbrev parabolicCoordGenCodomain (t : DynkinType) (ht : t.Valid) (K' : Type u)
    [Field K'] (J : Set (Fin t.rank)) (j : ParabolicCoordGenIdx t ht J) :
    _root_.CommHopfAlgCat.{u} K' :=
  match j with
  | .inl _ => AdditiveGroup.coordinateHopfAlgebra K'
  | .inr _ => (DiagonalizableGroup.coordinateRing K' (SplitTorus.characterGroup (Fin t.rank))).obj

/-- The generator coordinate morphisms `O(GL_{D.dim}/K) ⟶ H_j` for `P_{D,J}/K`. -/
noncomputable def parabolicCoordGenMap (J : Set (Fin t.rank))
    (j : ParabolicCoordGenIdx t ht J) :
    GeneralLinear.coordinateHopfAlgebra K D.dim ⟶ parabolicCoordGenCodomain t ht K J j :=
  match j with
  | .inl (.inl γ) => D.rootCoordMap K γ.val
  | .inl (.inr i) => D.rootCoordMap K (t.negSimpleIndex ht i.val)
  | .inr _ => GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K D.coordinateWeight

/-- The defining Hopf ideal of the standard parabolic subgroup scheme `P_{D,J}/K` inside
`O(GL_{D.dim}/K)`. -/
noncomputable def parabolicIdeal (J : Set (Fin t.rank)) :
    HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K D.dim) :=
  CommHopfAlgCat.commonKernelHopfIdeal (D.parabolicCoordGenMap K J)

/-- The coordinate Hopf algebra `O(P_{D,J}/K)` of the standard parabolic subgroup scheme. -/
noncomputable abbrev parabolicRing (J : Set (Fin t.rank)) : _root_.CommHopfAlgCat.{u} K :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.parabolicIdeal K J)

/-- The defining Hopf ideal of the standard Borel subgroup scheme `B_D/K` inside `O(GL_{D.dim}/K)`.
-/
noncomputable abbrev borelIdeal : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K D.dim) :=
  D.parabolicIdeal K ∅

/-- The coordinate Hopf algebra `O(B_D/K)` of the standard Borel subgroup scheme. -/
noncomputable abbrev borelRing : _root_.CommHopfAlgCat.{u} K :=
  D.parabolicRing K ∅

omit [CharZero K] in
/-- Over any field `K`, the defining ideal `D.coordIdeal K` of `G_D/K` is contained in the
parabolic defining ideal `D.parabolicIdeal K J`. -/
theorem coordIdeal_le_parabolicIdeal (J : Set (Fin t.rank)) :
    D.coordIdeal K ≤ D.parabolicIdeal K J := by
  rw [parabolicIdeal, CommHopfAlgCat.le_commonKernelHopfIdeal_iff]
  rintro ((γ | i) | ⟨⟩)
  · exact D.coordIdeal_toIdeal_le_ker_rootCoordMap K γ.val
  · exact D.coordIdeal_toIdeal_le_ker_rootCoordMap K (t.negSimpleIndex ht i.val)
  · exact D.coordIdeal_toIdeal_le_ker_weightTorus K

/-- Over any field `K`, the parabolic coordinate Hopf algebra `D.parabolicRing K J` is of finite
type. -/
instance instFiniteTypeParabolicRing (J : Set (Fin t.rank)) :
    Algebra.FiniteType K (D.parabolicRing K J) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (D.parabolicIdeal K J).toIdeal)
    (Ideal.Quotient.mkₐ_surjective K (D.parabolicIdeal K J).toIdeal)

/-- Over a characteristic-zero field `K`, `D.parabolicRing K J` is smooth over `K`. -/
instance instSmoothParabolicRing (J : Set (Fin t.rank)) :
    Algebra.Smooth K (D.parabolicRing K J) :=
  (TauCeti.smoothCommHopfAlgProperty_iff _).mp
    (TauCeti.smoothCommHopfAlgProperty_of_charZero K (D.parabolicRing K J))

/-- Over a characteristic-zero field `K`, `D.parabolicRing K J` is reduced. -/
instance instIsReducedParabolicRing (J : Set (Fin t.rank)) :
    IsReduced (D.parabolicRing K J) :=
  TauCeti.HopfAlgebra.isReduced_of_charZero K (D.parabolicRing K J)

/-- Over any field `K`, each generator codomain (`O(𝔾ₐ/K)` or `O(𝔾ₘ^r/K)`) is an integral domain.
-/
instance instIsDomainParabolicGenCodomain (J : Set (Fin t.rank))
    (j : ParabolicCoordGenIdx t ht J) :
    IsDomain (parabolicCoordGenCodomain t ht K J j) := by
  rcases j with _ | ⟨⟩
  · exact isDomain_additiveGroup_coordinateHopfAlgebra K
  · exact isDomain_splitTorus_coordinateRing K t.rank

/-- Over any field `K`, each generator codomain (`O(𝔾ₐ/K)` or `O(𝔾ₘ^r/K)`) is of finite type. -/
instance instFiniteTypeParabolicGenCodomain (J : Set (Fin t.rank))
    (j : ParabolicCoordGenIdx t ht J) :
    Algebra.FiniteType K (parabolicCoordGenCodomain t ht K J j) := by
  rcases j with _ | ⟨⟩
  · change Algebra.FiniteType K (AdditiveGroup.coordinateHopfAlgebra K)
    infer_instance
  · change Algebra.FiniteType K
      ((DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (Fin t.rank))).obj)
    infer_instance

/-- Over an algebraically closed field `K`, `PrimeSpectrum (D.parabolicRing K J)` is connected. -/
instance instConnectedSpaceParabolicRing [IsAlgClosed K] (J : Set (Fin t.rank)) :
    ConnectedSpace (PrimeSpectrum (D.parabolicRing K J)) :=
  CommHopfAlgCat.connectedSpace_commonKernelQuotient (D.parabolicCoordGenMap K J) fun j ↦ by
    have _ : IsDomain (parabolicCoordGenCodomain t ht K J j) :=
      instIsDomainParabolicGenCodomain K J j
    infer_instance

/-- Over an algebraically closed field `K` of characteristic zero,
`PrimeSpectrum (D.parabolicRing K J)` is irreducible. -/
instance instIrreducibleSpaceParabolicRing [IsAlgClosed K] (J : Set (Fin t.rank)) :
    IrreducibleSpace (PrimeSpectrum (D.parabolicRing K J)) :=
  _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace K (D.parabolicRing K J)

/-- Over an algebraically closed field `K` of characteristic zero, `D.parabolicRing K J` is an
integral domain. -/
instance instIsDomainParabolicRing [IsAlgClosed K] (J : Set (Fin t.rank)) :
    IsDomain (D.parabolicRing K J) :=
  isDomain_of_connected_of_isReduced (D.parabolicRing K J)

omit [CharZero K] in
/-- Over an algebraically closed field `K`, the `K`-points cut out by `D.parabolicIdeal K J`
inside `GL_{D.dim}(K)` coincide with `D.standardParabolic K J`. -/
theorem hopfIdealPointsSubgroup_parabolicIdeal [IsAlgClosed K] (J : Set (Fin t.rank)) :
    GeneralLinear.hopfIdealPointsSubgroup D.dim (D.parabolicIdeal K J) K =
      (D.standardParabolic K J).map (D.points K).subtype := by
  apply le_antisymm
  · intro g hg
    rw [parabolicIdeal, GeneralLinear.mem_hopfIdealPointsSubgroup_iff (R := K)] at hg
    let q := (GeneralLinear.pointsMulEquiv (R := K) (A := K) D.dim).symm g
    have hqg : GeneralLinear.pointsMulEquiv D.dim q = g := MulEquiv.apply_symm_apply _ _
    have hq : q ∈ CommHopfAlgCat.quotientPointsSubgroup
        (GeneralLinear.coordinateHopfAlgebra K D.dim)
        (CommHopfAlgCat.commonKernelHopfIdeal (D.parabolicCoordGenMap K J))
        (CommAlgCat.of K K) :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ (CommAlgCat.of K K) q).mpr hg
    rw [quotientPointsSubgroup_commonKernelHopfIdeal_eq_closure
      (D.parabolicCoordGenMap K J)] at hq
    have hmap := Subgroup.mem_map_of_mem (GeneralLinear.pointsMulEquiv D.dim).toMonoidHom hq
    rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, hqg] at hmap
    have hsub : Subgroup.closure ((GeneralLinear.pointsMulEquiv D.dim).toMonoidHom ''
        ⋃ j : ParabolicCoordGenIdx t ht J, Set.range
          (fun p : WithConv (parabolicCoordGenCodomain t ht K J j →ₐ[K] K) ↦
            toConv (p.ofConv.comp ((D.parabolicCoordGenMap K J j).hom :
              GeneralLinear.coordinateHopfAlgebra K D.dim →ₐ[K]
                parabolicCoordGenCodomain t ht K J j)))) ≤
        (D.standardParabolic K J).map (D.points K).subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨_, hx, rfl⟩
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨(γ | i) | ⟨⟩, p, rfl⟩
      · rw [MulEquiv.coe_toMonoidHom]
        change GeneralLinear.pointsMulEquiv D.dim
          (toConv (p.ofConv.comp (D.rootCoordMap K γ.val).hom.toAlgHom)) ∈ _
        rw [D.pointsMulEquiv_rootCoordMap K γ.val p]
        refine ⟨D.rootSubgroupPoints γ.val K (AdditiveGroup.gaPointsMulEquiv p), ?_, rfl⟩
        exact D.borelSubgroup_le_standardParabolic K J
          ((D.borelSubgroup_le_iff K).mp le_rfl |>.1 γ.val γ.property _)
      · rw [MulEquiv.coe_toMonoidHom]
        change GeneralLinear.pointsMulEquiv D.dim
          (toConv (p.ofConv.comp (D.rootCoordMap K (t.negSimpleIndex ht i.val)).hom.toAlgHom)) ∈ _
        rw [D.pointsMulEquiv_rootCoordMap K (t.negSimpleIndex ht i.val) p]
        refine ⟨D.rootSubgroupPoints (t.negSimpleIndex ht i.val) K
          (AdditiveGroup.gaPointsMulEquiv p), ?_, rfl⟩
        exact D.rootSubgroupPoints_negSimple_mem_standardParabolic K i.property _
      · rw [MulEquiv.coe_toMonoidHom]
        change GeneralLinear.pointsMulEquiv D.dim
          (toConv (p.ofConv.comp
            (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
              D.coordinateWeight).hom.toAlgHom)) ∈ _
        rw [D.pointsMulEquiv_weightTorusBaseChangeCoordinateMap K p]
        refine ⟨D.torusPoints K (SplitTorus.pointsMulEquiv p), ?_, rfl⟩
        exact D.borelSubgroup_le_standardParabolic K J
          ((D.borelSubgroup_le_iff K).mp le_rfl |>.2 _)
    exact hsub hmap
  · rw [Subgroup.map_le_iff_le_comap, D.standardParabolic_le_iff K, D.borelSubgroup_le_iff K]
    have hmem_root : ∀ (γ : Fin t.numRoots) (u : Multiplicative K),
        (D.parabolicIdeal K J).toIdeal ≤
          RingHom.ker (D.rootCoordMap K γ).hom.toAlgHom.toRingHom →
        D.rootSubgroupPoints γ K u ∈
          (GeneralLinear.hopfIdealPointsSubgroup D.dim (D.parabolicIdeal K J) K).comap
            (D.points K).subtype := fun γ u hker ↦ by
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_hopfIdealPointsSubgroup_iff]
      let p : WithConv (AdditiveGroup.coordinateHopfAlgebra K →ₐ[K] K) :=
        (AdditiveGroup.gaPointsMulEquiv (R := K) (A := K)).symm u
      have hp : (D.rootSubgroupPoints γ K u : Matrix.GeneralLinearGroup (Fin D.dim) K) =
          GeneralLinear.pointsMulEquiv D.dim
            (toConv (p.ofConv.comp (D.rootCoordMap K γ).hom.toAlgHom)) := by
        rw [D.pointsMulEquiv_rootCoordMap K γ p, MulEquiv.apply_symm_apply]
      rw [hp, MulEquiv.symm_apply_apply]
      intro x hx
      rw [WithConv.ofConv_toConv, AlgHom.comp_apply]
      have hx0 : (D.rootCoordMap K γ).hom.toAlgHom x = 0 := hker hx
      rw [hx0, map_zero]
    refine ⟨⟨fun γ hγ u ↦ hmem_root γ u ?_, fun s ↦ ?_⟩, fun i hi u ↦ hmem_root _ u ?_⟩
    · simpa only [parabolicIdeal, parabolicCoordGenMap] using
        CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
          (D.parabolicCoordGenMap K J) (.inl (.inl ⟨γ, hγ⟩))
    · rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_hopfIdealPointsSubgroup_iff]
      let p : WithConv ((DiagonalizableGroup.coordinateRing K
          (SplitTorus.characterGroup (Fin t.rank))).obj →ₐ[K] K) :=
        (SplitTorus.pointsMulEquiv (R := K) (A := K)).symm s
      have hp : (D.torusPoints K s : Matrix.GeneralLinearGroup (Fin D.dim) K) =
          GeneralLinear.pointsMulEquiv D.dim
            (toConv (p.ofConv.comp
              (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
                D.coordinateWeight).hom.toAlgHom)) := by
        rw [D.pointsMulEquiv_weightTorusBaseChangeCoordinateMap K p, MulEquiv.apply_symm_apply]
      rw [hp, MulEquiv.symm_apply_apply]
      intro x hx
      rw [WithConv.ofConv_toConv, AlgHom.comp_apply]
      have hker : (D.parabolicIdeal K J).toIdeal ≤
          RingHom.ker (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
            D.coordinateWeight).hom.toAlgHom.toRingHom := by
        simpa only [parabolicIdeal, parabolicCoordGenMap] using
          CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
            (D.parabolicCoordGenMap K J) (.inr ())
      have hx0 : (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
          D.coordinateWeight).hom.toAlgHom x = 0 := hker hx
      rw [hx0, map_zero]
    · simpa only [parabolicIdeal, parabolicCoordGenMap] using
        CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
          (D.parabolicCoordGenMap K J) (.inl (.inr ⟨i, hi⟩))

omit [CharZero K] in
/-- Over any field `K`, the canonical quotient coordinate morphism
`O(G_D/K) ⟶ O(P_{D,J}/K)`. -/
noncomputable def parabolicQuotientMap (J : Set (Fin t.rank)) :
    D.coordRing K ⟶ D.parabolicRing K J :=
  CommHopfAlgCat.liftQuotient (D.coordIdeal K)
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.parabolicIdeal K J))
    (fun x hx ↦ by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        BialgHom.coe_toAlgHom, CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact D.coordIdeal_le_parabolicIdeal K J hx)

omit [CharZero K] in
/-- Over any field `K`, factoring the quotient map `O(GL_{D.dim}/K) ⟶ O(P_{D,J}/K)` through
`O(G_D/K)` via `D.parabolicQuotientMap K J`. -/
theorem mkQuotient_comp_parabolicQuotientMap (J : Set (Fin t.rank)) :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.coordIdeal K) ≫
      D.parabolicQuotientMap K J =
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.parabolicIdeal K J) :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- Canonical group isomorphism identifying `D.standardParabolic K J` with its image subgroup in
`GL (Fin D.dim) K`. -/
noncomputable def parabolicSubgroupMapEquiv (J : Set (Fin t.rank)) :
    D.standardParabolic K J ≃* (D.standardParabolic K J).map (D.points K).subtype :=
  MulEquiv.ofBijective
    ((D.points K).subtype.subgroupMap (D.standardParabolic K J))
    ⟨fun a b hab ↦ by
      have hval : ((a : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) =
          ((b : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :=
        congrArg (fun x ↦ x.val) hab
      exact Subtype.ext (Subtype.ext hval),
     fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩⟩

omit [CharZero K] in
/-- Over an algebraically closed field `K`, canonical group isomorphism identifying `K`-algebra
homomorphisms `D.parabolicRing K J →ₐ[K] K` with `D.standardParabolic K J`. -/
noncomputable def parabolicPointsEquiv [IsAlgClosed K] (J : Set (Fin t.rank)) :
    WithConv (D.parabolicRing K J →ₐ[K] K) ≃* D.standardParabolic K J :=
  (GeneralLinear.hopfIdealPointsSubgroupMulEquiv D.dim (D.parabolicIdeal K J)
      (CommAlgCat.of K K)).trans
    ((MulEquiv.subgroupCongr (D.hopfIdealPointsSubgroup_parabolicIdeal K J)).trans
      (D.parabolicSubgroupMapEquiv K J).symm)

omit [CharZero K] in
/-- Over an algebraically closed field `K`, coercing `D.parabolicPointsEquiv K J q` to
`GL (Fin D.dim) K` agrees with `GeneralLinear.pointsMulEquiv` on the lifted quotient point. -/
theorem coe_parabolicPointsEquiv_apply [IsAlgClosed K] (J : Set (Fin t.rank))
    (q : WithConv (D.parabolicRing K J →ₐ[K] K)) :
    ((D.parabolicPointsEquiv K J q : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) =
      GeneralLinear.pointsMulEquiv D.dim
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
          (D.parabolicIdeal K J) (CommAlgCat.of K K) q) := by
  let e1 := GeneralLinear.hopfIdealPointsSubgroupMulEquiv D.dim (D.parabolicIdeal K J)
    (CommAlgCat.of K K)
  let e2 := MulEquiv.subgroupCongr (D.hopfIdealPointsSubgroup_parabolicIdeal K J)
  let e3 := D.parabolicSubgroupMapEquiv K J
  have h3 : ((e3 (D.parabolicPointsEquiv K J q) :
      (D.standardParabolic K J).map (D.points K).subtype) :
      Matrix.GeneralLinearGroup (Fin D.dim) K) =
      ((D.parabolicPointsEquiv K J q : D.points K) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) := rfl
  have h4 : e3 (D.parabolicPointsEquiv K J q) = e2 (e1 q) :=
    MulEquiv.apply_symm_apply e3 (e2 (e1 q))
  rw [← h3, h4]
  exact GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply D.dim (D.parabolicIdeal K J)
    (CommAlgCat.of K K) q

omit [CharZero K] in
/-- Over any algebraically closed field `K`, pulling a `K`-point of `P_{D,J}` back along
`D.parabolicQuotientMap K J` matches coercion to `D.points K`. -/
theorem coordPointsEquiv_comp_parabolicQuotientMap [IsAlgClosed K] (J : Set (Fin t.rank))
    (q : WithConv (D.parabolicRing K J →ₐ[K] K)) :
    D.coordPointsEquiv K (toConv (q.ofConv.comp (D.parabolicQuotientMap K J).hom.toAlgHom)) =
      (D.parabolicPointsEquiv K J q : D.points K) := by
  apply Subtype.ext
  rw [D.coe_coordPointsEquiv_apply K, D.coe_parabolicPointsEquiv_apply K J]
  congr 1
  apply WithConv.ofConv_injective
  ext x
  let p : WithConv (D.coordRing K →ₐ[K] K) :=
    toConv (q.ofConv.comp (D.parabolicQuotientMap K J).hom.toAlgHom)
  have h1 := CommHopfAlgCat.quotientPointsHom_apply_apply
    (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.coordIdeal K) (CommAlgCat.of K K) p x
  have h2 := CommHopfAlgCat.quotientPointsHom_apply_apply
    (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.parabolicIdeal K J) (CommAlgCat.of K K) q x
  change (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.coordIdeal K) (CommAlgCat.of K K) p).ofConv x =
    (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.parabolicIdeal K J) (CommAlgCat.of K K) q).ofConv x
  rw [h1, h2]
  change q.ofConv ((D.parabolicQuotientMap K J).hom
      ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
        (D.coordIdeal K)).hom x)) =
    q.ofConv ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.parabolicIdeal K J)).hom x)
  have hx := DFunLike.congr_fun
    (congrArg (fun m ↦ m.hom.toAlgHom) (D.mkQuotient_comp_parabolicQuotientMap K J)) x
  exact congrArg q.ofConv hx

end ParabolicHopf

/-! ### Tangent Lie algebra `Lie(P_{D,J}/K) = ρ_K(𝔭_J)` -/

section ParabolicTangent

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [Field K] [CharZero K]

/-- The tangent Lie subalgebra of `P_{D,J}/K` inside `Matrix (Fin D.dim) (Fin D.dim) K`. -/
noncomputable def parabolicTangentLieSubalgebra (J : Set (Fin t.rank)) :
    LieSubalgebra K (Matrix (Fin D.dim) (Fin D.dim) K) :=
  ((D.parabolicIdeal K J).lieSubalgebra (B := K)).map
    (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom

omit [CharZero K] in
/-- Over any field `K`, the tangent Lie subalgebra of `P_{D,J}/K` is contained in the tangent
Lie subalgebra of `G_D/K`. -/
theorem parabolicTangentLieSubalgebra_le_tangentLieSubalgebra (J : Set (Fin t.rank)) :
    D.parabolicTangentLieSubalgebra K J ≤ D.tangentLieSubalgebra K := by
  rintro _ ⟨d, hd, rfl⟩
  refine ⟨d, ?_, rfl⟩
  change d ∈ (D.parabolicIdeal K J).lieSubalgebra (B := K) at hd
  change d ∈ (D.coordIdeal K).lieSubalgebra (B := K)
  rw [HopfIdeal.mem_lieSubalgebra_iff] at hd ⊢
  exact fun x hx ↦ hd x (D.coordIdeal_le_parabolicIdeal K J hx)

/-- Over a characteristic-zero field `K`, entries of `D.matrixRep K (1 ⊗ₜ e_γ)` vanish unless
`D.weight r - D.weight s = root γ`. -/
theorem matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne (γ : Fin t.numRoots)
    {r s : Fin D.dim} (hrs : D.weight r - D.weight s ≠ (t.simplyConnectedRootDatum ht).root γ) :
    D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s = 0 := by
  rw [D.matrixRep_tmul K, one_smul, Matrix.map_apply, D.matrixRepRat_chevalleySystem,
    Matrix.map_apply]
  have h0 : kostantRootGeneratorIntMatrix (t.chevalleySystem ht) (t.lieBasis ht).h
      D.representation D.lattice
      (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
      γ D.basis r s = 0 :=
    kostantRootGeneratorIntMatrix_eq_zero_of_weight_ne (t.chevalleySystem ht) (t.lieBasis ht).h
      D.representation D.lattice _ D.basis D.weight γ
      (fun j ↦ t.lie_lieBasis_h_chevalleySystem ht γ j) D.isCartanWeightVector_basis hrs
  rw [kostantRootGeneratorIntMatrix_eq_toMatrix] at h0
  rw [h0, Int.cast_zero, map_zero]

/-- Cleared-denominator integer cocharacter weights `w_J : Fin D.dim → ℤ` encoding the sign of
`t.parabolicHeight ht J` on weight differences. -/
private theorem exists_parabolicIntWeight (J : Set (Fin t.rank)) :
    ∃ (N : ℕ) (w : Fin D.dim → ℤ), 0 < N ∧
      ∀ a : Fin D.dim, (w a : ℚ) =
        (N : ℚ) * t.parabolicHeight ht J (fun i ↦ (D.weight a i : ℚ)) := by
  let h : (Fin t.rank → ℚ) →ₗ[ℚ] ℚ := t.parabolicHeight ht J
  let q : Fin t.rank → ℚ := fun i ↦ h (Pi.single i 1)
  let N : ℕ := ∏ i : Fin t.rank, (q i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ ↦ (q i).pos
  have hdiv : ∀ i : Fin t.rank, ((q i).den : ℤ) ∣ (N : ℤ) := fun i ↦ by
    exact_mod_cast Finset.dvd_prod_of_mem (fun k ↦ (q k).den) (Finset.mem_univ i)
  let c : Fin t.rank → ℤ := fun i ↦ (q i).num * ((N : ℤ) / ((q i).den : ℤ))
  have hc : ∀ i : Fin t.rank, (c i : ℚ) = (N : ℚ) * q i := fun i ↦ by
    dsimp only [c]
    have hmul : ((q i).den : ℤ) * ((N : ℤ) / ((q i).den : ℤ)) = (N : ℤ) :=
      Int.mul_ediv_cancel' (hdiv i)
    have hden : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
    have hmulQ : ((q i).den : ℚ) * (((N : ℤ) / ((q i).den : ℤ) : ℤ) : ℚ) = (N : ℚ) := by
      exact_mod_cast hmul
    rw [Int.cast_mul]
    conv_rhs => rw [← Rat.num_div_den (q i)]
    field_simp [hden]
    linear_combination (q i).num * hmulQ
  let w : Fin D.dim → ℤ := fun a ↦ ∑ i : Fin t.rank, D.weight a i * c i
  refine ⟨N, w, hN_pos, fun a ↦ ?_⟩
  have hvec : (fun i : Fin t.rank ↦ (D.weight a i : ℚ)) =
      ∑ i : Fin t.rank, (D.weight a i : ℚ) • Pi.single i (1 : ℚ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum]
  dsimp only [w]
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul, hc i, map_smul, smul_eq_mul]
  ring

private theorem root_matrix_blockTriangular {J : Set (Fin t.rank)} {N : ℕ} {w : Fin D.dim → ℤ}
    (hw : ∀ a : Fin D.dim, (w a : ℚ) =
      (N : ℚ) * t.parabolicHeight ht J (fun i ↦ (D.weight a i : ℚ)))
    {γ : Fin t.numRoots} (hγ : γ ∈ t.parabolicRootSet ht J) :
    (D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)).BlockTriangular
      (OrderDual.toDual ∘ w) := by
  intro r s hrs
  have hwlt : w r < w s := OrderDual.toDual_lt_toDual.mp hrs
  apply D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ
  intro heq
  have hdiff : ((w r - w s : ℤ) : ℚ) =
      (N : ℚ) * t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) := by
    rw [Int.cast_sub, hw r, hw s, ← mul_sub, ← map_sub]
    congr 2
    ext k
    have hk := congrFun heq k
    simp only [Pi.sub_apply] at hk
    simp only [Pi.sub_apply, root_rationalRootSystem]
    exact_mod_cast hk
  have hneg : ((w r - w s : ℤ) : ℚ) < 0 := by exact_mod_cast sub_neg.mpr hwlt
  have hnonneg : 0 ≤ (N : ℚ) * t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
    mul_nonneg (Nat.cast_nonneg N) ((t.mem_parabolicRootSet_iff ht J).mp hγ)
  linarith

/-- Upper bound: over an algebraically closed field `K` of characteristic zero,
`D.parabolicTangentLieSubalgebra K J ≤ (t.parabolicLieSubalgebra ht K J).map (D.matrixRep K)`. -/
theorem parabolicTangentLieSubalgebra_le [IsAlgClosed K] (J : Set (Fin t.rank)) :
    D.parabolicTangentLieSubalgebra K J ≤
      (t.parabolicLieSubalgebra ht K J).map (D.matrixRep K) := by
  obtain ⟨N, w, hN, hw⟩ := D.exists_parabolicIntWeight J
  -- Every generator point of `P_{D,J}(K)` preserves the decreasing `w`-filtration.
  have hpts_le : GeneralLinear.hopfIdealPointsSubgroup D.dim (D.parabolicIdeal K J) K ≤
      GeneralLinear.hopfIdealPointsSubgroup D.dim
        (GeneralLinear.weightParabolicDefiningHopfIdeal K w) K := by
    rw [D.hopfIdealPointsSubgroup_parabolicIdeal K J,
      ← GeneralLinear.weightParabolicPoints_eq_hopfIdealPointsSubgroup,
      Subgroup.map_le_iff_le_comap, D.standardParabolic_le_iff K, D.borelSubgroup_le_iff K]
    have hexp_mem : ∀ {γ : Fin t.numRoots}, γ ∈ t.parabolicRootSet ht J →
        ∀ u : Multiplicative K,
          D.rootSubgroupPoints γ K u ∈
            (GeneralLinear.weightParabolicPoints K w K).comap (D.points K).subtype := by
      intro γ hγ u
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_weightParabolicPoints_iff]
      have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
      rw [hu, D.coe_rootSubgroupPoints_eq_expSMulHom K, TauCeti.coe_expSMulHom, toAdd_ofAdd]
      let X := Multiplicative.toAdd u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      have hX_bt : X ∈ Matrix.blockTriangularSubalgebra K K (OrderDual.toDual ∘ w) := by
        change X.BlockTriangular (OrderDual.toDual ∘ w)
        intro r s hrs
        simp only [X, Matrix.smul_apply, smul_eq_mul]
        rw [D.root_matrix_blockTriangular K hw hγ hrs, mul_zero]
      obtain ⟨k, hk⟩ := (D.isNilpotent_matrixRep_chevalleySystem K γ).smul (Multiplicative.toAdd u)
      have hexp_bt : IsNilpotent.exp X ∈
          Matrix.blockTriangularSubalgebra K K (OrderDual.toDual ∘ w) := by
        rw [IsNilpotent.exp_eq_sum hk]
        refine Subalgebra.sum_mem _ fun n _ ↦ ?_
        have hsmul : ((n.factorial : ℚ)⁻¹ • X ^ n) =
            (algebraMap ℚ K (n.factorial : ℚ)⁻¹) • X ^ n := by
          ext r s
          simp only [Matrix.smul_apply, Algebra.smul_def]
          rfl
        rw [hsmul]
        exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hX_bt n) _
      intro r s hrs
      exact hexp_bt (OrderDual.toDual_lt_toDual.mpr hrs)
    refine ⟨⟨fun γ hγ u ↦ hexp_mem (t.posRoots_subset_parabolicRootSet ht J hγ) u, fun τ ↦ ?_⟩,
      fun i hi u ↦ hexp_mem (t.negSimpleIndex_mem_parabolicRootSet ht hi) u⟩
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_weightParabolicPoints_iff]
    intro r s hrs
    have hne : r ≠ s := fun h ↦ (lt_irrefl (w r)) (h ▸ hrs)
    rw [D.coe_torusPoints K τ, kostantTorusMatrix_apply,
      Matrix.GeneralLinearGroup.coe_diagonal_apply_apply]
    simp only [hne, ↓reduceIte]
  have hideal_le : GeneralLinear.weightParabolicDefiningHopfIdeal K w ≤ D.parabolicIdeal K J :=
    hopfIdeal_le_of_points_le hpts_le
  intro M hM
  -- First `M ∈ D.lieImage K`, so `M = D.matrixRep K x`.
  have hM_G : M ∈ D.lieImage K := by
    rw [← D.tangentLieSubalgebra_eq_lieImage K]
    exact D.parabolicTangentLieSubalgebra_le_tangentLieSubalgebra K J hM
  obtain ⟨x, rfl⟩ := hM_G
  -- Also `M` is block-triangular for `w`.
  have hM_bt : (D.matrixRep K x).BlockTriangular (OrderDual.toDual ∘ w) := by
    rw [parabolicTangentLieSubalgebra, LieSubalgebra.mem_map] at hM
    obtain ⟨d, hd, hMd⟩ := hM
    have hdw : d ∈ (GeneralLinear.weightParabolicDefiningHopfIdeal K w).lieSubalgebra (B := K) :=
      (HopfIdeal.mem_lieSubalgebra_iff _ d).mpr fun y hy ↦
        (HopfIdeal.mem_lieSubalgebra_iff _ d).mp hd y (hideal_le hy)
    have hbt := (GeneralLinear.mem_lieSubalgebra_weightParabolicDefiningHopfIdeal_iff w d).mp hdw
    rwa [← GeneralLinear.tangentLieEquivMatrix_apply (R := K) (B := K),
      ← LieEquiv.coe_toLieHom, hMd] at hbt
  -- Express `x` in `t.chevalleyBasisK ht K` and show coordinates outside `parabolicRootSet` vanish.
  refine ⟨x, (t.mem_parabolicLieSubalgebra_iff_repr ht K J x).mpr fun γ hγ ↦ ?_, rfl⟩
  let b := t.chevalleyBasisK ht K
  let c := b.repr x
  have hx_sum : x = (∑ i : Fin t.rank, c (.inl i) • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) +
      ∑ δ : Fin t.numRoots, c (.inr δ) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) := by
    have h := (b.sum_repr x).symm
    rw [Fintype.sum_sum_type] at h
    simpa only [b, c, chevalleyBasisK_inl, chevalleyBasisK_inr] using h
  have hscaled_zero : c (.inr γ) • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) = 0 := by
    ext r s
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    by_cases hrs : D.weight r - D.weight s = (t.simplyConnectedRootDatum ht).root γ
    · have hne : r ≠ s := by
        intro h
        subst h
        rw [sub_self] at hrs
        exact (t.simplyConnectedRootDatum ht).ne_zero γ hrs.symm
      have hwlt : w r < w s := by
        have hdiff : ((w r - w s : ℤ) : ℚ) =
            (N : ℚ) * t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) := by
          rw [Int.cast_sub, hw r, hw s, ← mul_sub, ← map_sub]
          congr 2
          ext k
          have hk := congrFun hrs k
          simp only [Pi.sub_apply] at hk
          simp only [Pi.sub_apply, root_rationalRootSystem]
          exact_mod_cast hk
        have hlt_q : t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) < 0 :=
          lt_of_not_ge (mt (t.mem_parabolicRootSet_iff ht J).mpr hγ)
        have hneg : ((w r - w s : ℤ) : ℚ) < 0 := by
          rw [hdiff]
          exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN) hlt_q
        exact sub_neg.mp (by exact_mod_cast hneg)
      have hM_rs : D.matrixRep K x r s = 0 := hM_bt (OrderDual.toDual_lt_toDual.mpr hwlt)
      have hM_eval : D.matrixRep K x r s =
          c (.inr γ) * D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s := by
        conv_lhs => rw [hx_sum]
        rw [map_add, map_sum, map_sum, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
        have hCartan : ∑ i : Fin t.rank,
            D.matrixRep K (c (.inl i) • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) r s = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [map_smul, Matrix.smul_apply, smul_eq_mul, D.matrixRep_tmul, one_smul,
            Matrix.map_apply, D.matrixRepRat_h, Matrix.diagonal_apply_ne _ hne, map_zero, mul_zero]
        rw [hCartan, zero_add]
        rw [Finset.sum_eq_single γ]
        · rw [map_smul, Matrix.smul_apply, smul_eq_mul]
        · intro δ _ hδγ
          rw [map_smul, Matrix.smul_apply, smul_eq_mul]
          have hrs' : D.weight r - D.weight s ≠ (t.simplyConnectedRootDatum ht).root δ := by
            rw [hrs]
            intro heq
            exact hδγ ((t.simplyConnectedRootDatum ht).root.injective heq.symm)
          rw [D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K δ hrs', mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ γ) hmem
      rw [← hM_eval, hM_rs]
    · rw [D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ hrs, mul_zero]
  have hvec_zero : c (.inr γ) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) = 0 := by
    apply D.matrixRep_injective K
    rw [map_smul, map_zero, hscaled_zero]
  rcases smul_eq_zero.mp hvec_zero with hc0 | hne0
  · exact hc0
  · exact absurd hne0 (by rw [← t.chevalleyBasisK_inr ht K γ]; exact b.ne_zero (.inr γ))

/-- Any root `γ` whose coordinate map kills `D.parabolicIdeal K J` has its root vector in
`D.parabolicTangentLieSubalgebra K J`. -/
private theorem matrixRep_chevalleySystem_mem_parabolicTangentLieSubalgebra_of_le_ker
    (J : Set (Fin t.rank)) (γ : Fin t.numRoots)
    (hker : (D.parabolicIdeal K J).toIdeal ≤
      RingHom.ker (D.rootCoordMap K γ).hom.toAlgHom.toRingHom) :
    D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈ D.parabolicTangentLieSubalgebra K J := by
  rw [parabolicTangentLieSubalgebra, LieSubalgebra.mem_map]
  let f : D.parabolicRing K J ⟶ AdditiveGroup.coordinateHopfAlgebra K :=
    CommHopfAlgCat.liftQuotient (D.parabolicIdeal K J) (D.rootCoordMap K γ) hker
  let d₀ : Derivation K (AdditiveGroup.coordinateHopfAlgebra K)
      (Bialgebra.CounitAlgebra K (AdditiveGroup.coordinateHopfAlgebra K) K) :=
    (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm 1
  let dQ : Derivation K (D.parabolicRing K J)
      (Bialgebra.CounitAlgebra K (D.parabolicRing K J) K) :=
    derivationComp f.hom d₀
  let d : Derivation K (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim) K) :=
    HopfIdeal.quotientLieHom (D.parabolicIdeal K J) dQ
  refine ⟨d, ?_, ?_⟩
  · dsimp only [d]
    rw [← HopfIdeal.quotientLieEquiv_apply_coe (B := K) (D.parabolicIdeal K J) dQ]
    exact (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicIdeal K J) dQ).property
  change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim d = _
  rw [GeneralLinear.tangentLieEquivMatrix_apply]
  have hd_eq : d = derivationComp (D.rootCoordMap K γ).hom d₀ := by
    dsimp only [d, dQ]
    rw [HopfIdeal.quotientLieHom_apply, ← LinearMap.comp_apply, ← derivationComp_comp]
    have hcomp : f.hom.comp (Bialgebra.Quotient.mkBialgHom (D.parabolicIdeal K J).toIdeal) =
        (D.rootCoordMap K γ).hom := by
      have hc := CommHopfAlgCat.mkQuotient_comp_liftQuotient (D.parabolicIdeal K J)
        (D.rootCoordMap K γ) hker
      exact congrArg CommHopfAlgCat.Hom.hom hc
    rw [hcomp]
  rw [hd_eq, rootCoordMap,
    tangentMatrix_derivationComp_kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap]
  simp only [d₀, LinearEquiv.apply_symm_apply, one_smul]
  rw [D.matrixRep_tmul, one_smul, D.matrixRepRat_chevalleySystem]
  ext r s
  simp only [Matrix.map_apply, map_intCast]

/-- Every Cartan generator `D.matrixRep K (1 ⊗ₜ h_j)` lies in `D.parabolicTangentLieSubalgebra K J`.
-/
private theorem matrixRep_h_mem_parabolicTangentLieSubalgebra (J : Set (Fin t.rank))
    (j : Fin t.rank) :
    D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).h j) ∈ D.parabolicTangentLieSubalgebra K J := by
  rw [parabolicTangentLieSubalgebra, LieSubalgebra.mem_map]
  have hker : (D.parabolicIdeal K J).toIdeal ≤
      RingHom.ker (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K
        D.coordinateWeight).hom.toAlgHom.toRingHom := by
    simpa only [parabolicIdeal, parabolicCoordGenMap] using
      CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
        (D.parabolicCoordGenMap K J) (.inr ())
  let π_cat : D.parabolicRing K J ⟶
      (DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (Fin t.rank))).obj :=
    CommHopfAlgCat.liftQuotient (D.parabolicIdeal K J)
      (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K D.coordinateWeight) hker
  let q_hom : GeneralLinear.coordinateHopfAlgebra K D.dim →ₐc[K] D.parabolicRing K J :=
    Bialgebra.Quotient.mkBialgHom (D.parabolicIdeal K J).toIdeal
  have hπ : π_cat.hom.comp q_hom =
      GeneralLinear.weightTorusCoordinateBialgHom (S := K) D.coordinateWeight := by
    have hc := CommHopfAlgCat.mkQuotient_comp_liftQuotient (D.parabolicIdeal K J)
      (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K D.coordinateWeight) hker
    have h1 : π_cat.hom.comp q_hom =
        (GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K D.coordinateWeight).hom :=
      congrArg CommHopfAlgCat.Hom.hom hc
    rw [h1, GeneralLinear.hom_weightTorusBaseChangeCoordinateMap]
  -- Cocharacter `ψ_j` pairing a coordinate weight with the `j`-th fundamental coordinate.
  let ψAdd : (Fin t.rank →₀ ℤ) →+ ℤ :=
    { toFun := fun f ↦ ∑ i : Fin t.rank, f i * (D.weightLatticeBasis i : Fin t.rank → ℤ) j
      map_zero' := by simp
      map_add' := fun f g ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  let ψ : Multiplicative (Fin t.rank →₀ ℤ) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative ψAdd
  let d₀ : Derivation K (LaurentPolynomial K)
      (Bialgebra.CounitAlgebra K (LaurentPolynomial K) K) :=
    (MultiplicativeGroup.tangentLinearEquiv (R := K) (B := K)).symm 1
  let dQ : Derivation K (D.parabolicRing K J)
      (Bialgebra.CounitAlgebra K (D.parabolicRing K J) K) :=
    derivationComp (π_cat.hom.cocharacter ψ) d₀
  let d : Derivation K (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim) K) :=
    HopfIdeal.quotientLieHom (D.parabolicIdeal K J) dQ
  refine ⟨d, ?_, ?_⟩
  · dsimp only [d]
    rw [← HopfIdeal.quotientLieEquiv_apply_coe (B := K) (D.parabolicIdeal K J) dQ]
    exact (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicIdeal K J) dQ).property
  change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim d = _
  rw [GeneralLinear.tangentLieEquivMatrix_apply]
  have hd_eq : d = derivationComp q_hom (derivationComp (π_cat.hom.cocharacter ψ) d₀) :=
    HopfIdeal.quotientLieHom_apply (D.parabolicIdeal K J) dQ
  rw [hd_eq, GeneralLinear.tangentMatrix_derivationComp_cocharacter_of_weightTorus
    q_hom π_cat.hom D.coordinateWeight hπ ψ d₀]
  simp only [d₀, LinearEquiv.apply_symm_apply]
  rw [D.matrixRep_tmul, one_smul, D.matrixRepRat_h]
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp only [Matrix.diagonal_apply_eq, Matrix.map_apply, zsmul_eq_mul, mul_one, map_intCast]
    have hval : (ψ (Multiplicative.ofAdd
        (Finsupp.equivFunOnFinite.symm (D.coordinateWeight r)))).toAdd = D.weight r j := by
      change ∑ i : Fin t.rank,
        D.coordinateWeight r i * (D.weightLatticeBasis i : Fin t.rank → ℤ) j = D.weight r j
      have hsum := congrFun (D.sum_coordinateWeight_smul r) j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum
    rw [hval]
  · simp [Matrix.diagonal_apply_ne _ hrs]

/-- Lower bound: over a characteristic-zero field `K`,
`(t.parabolicLieSubalgebra ht K J).map (D.matrixRep K) ≤ D.parabolicTangentLieSubalgebra K J`. -/
theorem le_parabolicTangentLieSubalgebra (J : Set (Fin t.rank)) :
    (t.parabolicLieSubalgebra ht K J).map (D.matrixRep K) ≤
      D.parabolicTangentLieSubalgebra K J := by
  let P := D.parabolicTangentLieSubalgebra K J
  have hpos : ∀ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈ P := fun γ hγ ↦
    D.matrixRep_chevalleySystem_mem_parabolicTangentLieSubalgebra_of_le_ker K J γ (by
      simpa only [parabolicIdeal, parabolicCoordGenMap] using
        CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
          (D.parabolicCoordGenMap K J) (.inl (.inl ⟨γ, hγ⟩)))
  have hneg_simple : ∀ i ∈ J,
      D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht (t.negSimpleIndex ht i)) ∈ P := fun i hi ↦
    D.matrixRep_chevalleySystem_mem_parabolicTangentLieSubalgebra_of_le_ker K J _ (by
      simpa only [parabolicIdeal, parabolicCoordGenMap] using
        CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
          (D.parabolicCoordGenMap K J) (.inl (.inr ⟨i, hi⟩)))
  -- Induction on positive roots for negative Levi roots `γ = -δ` with `δ > 0`, `h_J(δ) = 0`.
  have hneg_levi : ∀ δ : Fin t.numRoots,
      (t.rationalBase ht).IsPos δ →
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root δ) = 0 →
      D.matrixRep K (1 ⊗ₜ[ℚ]
        t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm δ δ)) ∈ P := by
    intro δ hδ
    have hmain : (t.rationalBase ht).IsPos δ ∧
        (t.parabolicHeight ht J ((t.rationalRootSystem ht).root δ) = 0 →
          D.matrixRep K (1 ⊗ₜ[ℚ]
            t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm δ δ)) ∈ P) := by
      refine hδ.induction_on_add
        (p := fun α ↦ (t.rationalBase ht).IsPos α ∧
          (t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) = 0 →
            D.matrixRep K (1 ⊗ₜ[ℚ]
              t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α α)) ∈ P))
        ?_ ?_
      · intro α hα
        refine ⟨(t.rationalBase ht).isPos_of_mem_support hα, fun hJα ↦ ?_⟩
        obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hα
        rw [t.parabolicHeight_root_simpleIndex ht J i] at hJα
        have hiJ : i ∈ J := by
          by_contra hni
          simp [hni] at hJα
        exact hneg_simple i hiJ
      · intro β s α hsum ⟨hβ_pos, ihβ⟩ hs
        have hs_pos : (t.rationalBase ht).IsPos s := (t.rationalBase ht).isPos_of_mem_support hs
        refine ⟨hβ_pos.add hs_pos hsum, fun hJα ↦ ?_⟩
        obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hs
        have hJ_sum := congrArg (t.parabolicHeight ht J) hsum
        rw [hJα, map_add] at hJ_sum
        have hJβ_nonneg : 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) :=
          t.parabolicHeight_root_nonneg_of_isPos ht J hβ_pos
        have hJi_nonneg : 0 ≤ t.parabolicHeight ht J
            ((t.rationalRootSystem ht).root (t.simpleIndex ht i)) :=
          t.parabolicHeight_root_nonneg_of_isPos ht J hs_pos
        have hJβ0 : t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 0 := by linarith
        have hJi0 : t.parabolicHeight ht J
            ((t.rationalRootSystem ht).root (t.simpleIndex ht i)) = 0 := by linarith
        have hiJ : i ∈ J := by
          rw [t.parabolicHeight_root_simpleIndex ht J i] at hJi0
          by_contra hni
          simp [hni] at hJi0
        let nα := (t.simplyConnectedRootDatum ht).reflectionPerm α α
        let nβ := (t.simplyConnectedRootDatum ht).reflectionPerm β β
        let ni := t.negSimpleIndex ht i
        have hneg_sum : (t.simplyConnectedRootDatum ht).root nα =
            (t.simplyConnectedRootDatum ht).root ni + (t.simplyConnectedRootDatum ht).root nβ := by
          ext k
          have hk := congrFun hsum k
          simp only [root_rationalRootSystem, Pi.add_apply] at hk
          have hkZ : (t.simplyConnectedRootDatum ht).root α k =
              (t.simplyConnectedRootDatum ht).root β k +
                (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) k := by
            exact_mod_cast hk
          simp only [nα, nβ, ni, negSimpleIndex_def, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self, Pi.neg_apply, Pi.add_apply]
          omega
        have hlie := lie_chevalleySystem_eq_structureConstant_zsmul hneg_sum
        have hN_ne : t.structureConstant ht ni nβ ≠ 0 :=
          structureConstant_ne_zero ⟨nα, hneg_sum⟩
        have hNK_ne : (t.structureConstant ht ni nβ : K) ≠ 0 :=
          Int.cast_ne_zero.mpr hN_ne
        have heq : (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht nα =
            (t.structureConstant ht ni nβ : K)⁻¹ •
              ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht ni, (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht nβ⁆ := by
          rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, hlie,
            ← Int.cast_smul_eq_zsmul ℚ, TensorProduct.tmul_smul, ← algebraMap_smul (R := ℚ) K,
            map_intCast, smul_smul, inv_mul_cancel₀ hNK_ne, one_smul]
        rw [heq, map_smul, LieHom.map_lie]
        exact P.smul_mem _ (P.lie_mem (hneg_simple i hiJ) (ihβ hJβ0))
    exact hmain.2
  have hroot : ∀ γ ∈ t.parabolicRootSet ht J,
      D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈ P := by
    intro γ hγ
    by_cases hposγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
    · exact hpos γ hposγ
    · let δ := (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
      have hγ_eq : γ = (t.simplyConnectedRootDatum ht).reflectionPerm δ δ := by
        apply (t.simplyConnectedRootDatum ht).root.injective
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
          RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
      have hδ_pos : (t.rationalBase ht).IsPos δ := by
        have hne0 : (t.rationalBase ht).height γ ≠ 0 := (t.rationalBase ht).height_ne_zero γ
        have hnonpos : ¬ 0 < (t.rationalBase ht).height γ := fun hlt ↦
          hposγ ((mem_posRoots _ _ _).mpr ((RootPairing.Base.isPos_iff _).mpr hlt))
        have hhtδ : (t.rationalBase ht).height δ = -(t.rationalBase ht).height γ := by
          dsimp only [δ]
          rw [← reflectionPerm_rationalRootSystem]
          exact (t.rationalBase ht).height_reflectionPerm_self γ
        rw [RootPairing.Base.isPos_iff, hhtδ]
        omega
      have hJδ : t.parabolicHeight ht J ((t.rationalRootSystem ht).root δ) = 0 := by
        have hneg : t.parabolicHeight ht J ((t.rationalRootSystem ht).root δ) =
            -t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
          t.parabolicHeight_root_reflectionPerm_self ht J γ
        have hnonneg : 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root δ) :=
          t.parabolicHeight_root_nonneg_of_isPos ht J hδ_pos
        have hγ_nonneg : 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
          (t.mem_parabolicRootSet_iff ht J).mp hγ
        linarith
      rw [hγ_eq]
      exact hneg_levi δ hδ_pos hJδ
  rintro _ ⟨x, hx, rfl⟩
  let b := t.chevalleyBasisK ht K
  have hx_sum : x = (∑ i : Fin t.rank, b.repr x (.inl i) • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) +
      ∑ γ : Fin t.numRoots, b.repr x (.inr γ) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
    have h := (b.sum_repr x).symm
    rw [Fintype.sum_sum_type] at h
    simpa only [b, chevalleyBasisK_inl, chevalleyBasisK_inr] using h
  rw [hx_sum, map_add, map_sum, map_sum]
  refine P.add_mem (P.sum_mem fun i _ ↦ ?_) (P.sum_mem fun γ _ ↦ ?_)
  · rw [map_smul]
    exact P.smul_mem _ (D.matrixRep_h_mem_parabolicTangentLieSubalgebra K J i)
  · by_cases hγ : γ ∈ t.parabolicRootSet ht J
    · rw [map_smul]
      exact P.smul_mem _ (hroot γ hγ)
    · rw [(t.mem_parabolicLieSubalgebra_iff_repr ht K J x).mp hx γ hγ, zero_smul, map_zero]
      exact P.zero_mem

/-- **Main tangent Lie algebra theorem for standard parabolics**: over an algebraically closed
field of characteristic zero, `Lie(P_{D,J}/K) = ρ_K(𝔭_J)` inside `Matrix (Fin D.dim) (Fin D.dim) K`.
-/
theorem parabolicTangentLieSubalgebra_eq [IsAlgClosed K] (J : Set (Fin t.rank)) :
    D.parabolicTangentLieSubalgebra K J =
      (t.parabolicLieSubalgebra ht K J).map (D.matrixRep K) :=
  le_antisymm (D.parabolicTangentLieSubalgebra_le K J)
    (D.le_parabolicTangentLieSubalgebra K J)

/-- Over an algebraically closed field `K` of characteristic zero, specialization to the standard
Borel subgroup: `Lie(B_D/K) = ρ_K(𝔟)`. -/
theorem borelTangentLieSubalgebra_eq [IsAlgClosed K] :
    D.parabolicTangentLieSubalgebra K ∅ =
      (t.borelLieSubalgebra ht K).map (D.matrixRep K) :=
  D.parabolicTangentLieSubalgebra_eq K ∅

end ParabolicTangent

/-! ### Adjoint action of `D.points K` and equality with `t.innerAutGroup ht K` -/

section AdjointAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, conjugation of `D.matrixRep K z` by a root subgroup point
`D.rootSubgroupPoints γ K (ofAdd u)` equals `D.matrixRep K (t.rootExpGL ht K γ u • z)`. -/
theorem rootSubgroupPoints_conj_matrixRep (γ : Fin t.numRoots) (u : K)
    (z : K ⊗[ℚ] t.lieAlgebra ht) :
    ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd u) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
      D.matrixRep K z *
      ((((D.rootSubgroupPoints γ K (Multiplicative.ofAdd u))⁻¹ : D.points K) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
      D.matrixRep K (t.rootExpGL ht K γ u • z) := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] t.lieAlgebra ht)
  have hinv : (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u))⁻¹ =
      D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-u)) := by
    rw [← map_inv]
    rfl
  rw [hinv, D.coe_rootSubgroupPoints_eq_expSMulHom K γ u,
    D.coe_rootSubgroupPoints_eq_expSMulHom K γ (-u),
    TauCeti.coe_expSMulHom, TauCeti.coe_expSMulHom, toAdd_ofAdd, toAdd_ofAdd, neg_smul]
  have hnil : IsNilpotent (u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)) :=
    (D.isNilpotent_matrixRep_chevalleySystem K γ).smul u
  have h1 := TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := K) hnil (y := D.matrixRep K z)
  have hfu : D.matrixRep K (u ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
      u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
    rw [D.matrixRep_tmul, D.matrixRep_tmul, one_smul]
  have hmap := LieHom.map_expAd (K := K) (D.matrixRep K)
    (t.isNilpotent_ad_tmul_chevalleySystem ht K γ u).exists_pow_apply_eq_zero
    (by
      rw [hfu]
      exact (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hnil).exists_pow_apply_eq_zero) z
  have hcongr : ∀ {A B : Matrix (Fin D.dim) (Fin D.dim) K}
      {hA : ∀ w, ∃ k, ((LieAlgebra.ad K _ A) ^ k) w = 0}
      {hB : ∀ w, ∃ k, ((LieAlgebra.ad K _ B) ^ k) w = 0},
      A = B → TauCeti.expAd (K := K) A hA (D.matrixRep K z) =
        TauCeti.expAd (K := K) B hB (D.matrixRep K z) := by
    rintro A _ hA hB rfl
    rfl
  rw [t.rootExpGL_smul_eq_expAd ht K γ u z]
  exact h1.symm.trans ((hcongr hfu.symm).trans hmap.symm)

private lemma exists_mem_subgroup_conj_of_mem_closure
    {G G' M E : Type*} [Group G] [Group G'] [Monoid M] [MulAction G' E]
    (f : G →* M) (ρ : E → M) (H : Subgroup G') (S : Set G)
    (hS : ∀ g ∈ S, ∃ φ ∈ H, ∀ z, f g * ρ z * f g⁻¹ = ρ (φ • z))
    {g : G} (hg : g ∈ Subgroup.closure S) :
    ∃ φ ∈ H, ∀ z, f g * ρ z * f g⁻¹ = ρ (φ • z) := by
  have hinv_mul : ∀ a : G, f a⁻¹ * f a = 1 := fun a ↦ by
    rw [← map_mul, inv_mul_cancel, map_one]
  refine Subgroup.closure_induction (p := fun h _ ↦ ∃ φ ∈ H, ∀ z, f h * ρ z * f h⁻¹ = ρ (φ • z))
    hS ?_ (fun a b _ _ ⟨φa, hφa, ha⟩ ⟨φb, hφb, hb⟩ ↦ ?_) (fun a _ ⟨φa, hφa, ha⟩ ↦ ?_) hg
  · refine ⟨1, H.one_mem, fun z ↦ ?_⟩
    rw [inv_one, map_one, one_mul, mul_one, one_smul]
  · refine ⟨φa * φb, H.mul_mem hφa hφb, fun z ↦ ?_⟩
    rw [_root_.mul_inv_rev, map_mul, map_mul, mul_smul]
    calc
      f a * f b * ρ z * (f b⁻¹ * f a⁻¹)
          = f a * (f b * ρ z * f b⁻¹) * f a⁻¹ := by simp only [mul_assoc]
      _ = ρ (φa • (φb • z)) := by rw [hb z, ha (φb • z)]
  · refine ⟨φa⁻¹, H.inv_mem hφa, fun z ↦ ?_⟩
    have hz := ha (φa⁻¹ • z)
    rw [smul_inv_smul] at hz
    rw [_root_.inv_inv, ← hz]
    calc
      f a⁻¹ * (f a * ρ (φa⁻¹ • z) * f a⁻¹) * f a
          = (f a⁻¹ * f a) * ρ (φa⁻¹ • z) * (f a⁻¹ * f a) := by simp only [mul_assoc]
      _ = ρ (φa⁻¹ • z) := by rw [hinv_mul a, one_mul, mul_one]

/-- Over an algebraically closed field `K` of characteristic zero, every `g : D.points K` acts on
`D.lieImage K` by conjugation via an inner automorphism `φ ∈ t.innerAutGroup ht K`. -/
theorem exists_innerAutGroup_conj_matrixRep [IsAlgClosed K] (g : D.points K) :
    ∃ φ : t.innerAutGroup ht K, ∀ z : K ⊗[ℚ] t.lieAlgebra ht,
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
        D.matrixRep K z *
        (((g⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) =
        D.matrixRep K (φ.val • z) := by
  let toMat : D.points K →* Matrix (Fin D.dim) (Fin D.dim) K :=
    (Units.coeHom (Matrix (Fin D.dim) (Fin D.dim) K)).comp (D.points K).subtype
  have hg : g ∈ Subgroup.closure (⋃ i : Fin t.rank,
      Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
        Set.range (D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)) K)) := by
    rw [D.closure_simpleRootSubgroupPoints_eq_top K]
    exact Subgroup.mem_top g
  obtain ⟨φ, hφ, hspec⟩ := exists_mem_subgroup_conj_of_mem_closure toMat (D.matrixRep K)
    (t.innerAutGroup ht K) _ (fun h hh ↦ by
      rw [Set.mem_iUnion] at hh
      rcases hh with ⟨i, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
      · refine ⟨t.rootExpGL ht K (t.simpleIndex ht i) (Multiplicative.toAdd u),
          t.rootExpGL_mem_innerAutGroup ht K _ _, fun z ↦ ?_⟩
        have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
        rw [hu]
        exact D.rootSubgroupPoints_conj_matrixRep K (t.simpleIndex ht i) (Multiplicative.toAdd u) z
      · refine ⟨t.rootExpGL ht K (t.negSimpleIndex ht i) (Multiplicative.toAdd u),
          t.rootExpGL_mem_innerAutGroup ht K _ _, fun z ↦ ?_⟩
        have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
        rw [hu, ← t.negSimpleIndex_def ht i]
        exact D.rootSubgroupPoints_conj_matrixRep K (t.negSimpleIndex ht i)
          (Multiplicative.toAdd u) z) hg
  exact ⟨⟨φ, hφ⟩, hspec⟩

/-- Over an algebraically closed field `K` of characteristic zero, the adjoint representation
`Ad : D.points K →* GL_K(K ⊗[ℚ] t.lieAlgebra ht)` realized by conjugation in
`Matrix (Fin D.dim) (Fin D.dim) K`. -/
noncomputable def adjointActionGL [IsAlgClosed K] :
    D.points K →* LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht) where
  toFun g := (D.exists_innerAutGroup_conj_matrixRep K g).choose.val
  map_one' := by
    apply Units.ext
    apply LinearMap.ext
    intro z
    apply D.matrixRep_injective K
    have h := (D.exists_innerAutGroup_conj_matrixRep K (1 : D.points K)).choose_spec z
    change D.matrixRep K ((D.exists_innerAutGroup_conj_matrixRep K 1).choose.val • z) =
      D.matrixRep K z
    simpa only [Subgroup.coe_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      using h.symm
  map_mul' g₁ g₂ := by
    apply Units.ext
    apply LinearMap.ext
    intro z
    apply D.matrixRep_injective K
    have h12 := (D.exists_innerAutGroup_conj_matrixRep K (g₁ * g₂)).choose_spec z
    have h2 := (D.exists_innerAutGroup_conj_matrixRep K g₂).choose_spec z
    have h1 := (D.exists_innerAutGroup_conj_matrixRep K g₁).choose_spec
      ((D.exists_innerAutGroup_conj_matrixRep K g₂).choose.val • z)
    change D.matrixRep K ((D.exists_innerAutGroup_conj_matrixRep K (g₁ * g₂)).choose.val • z) =
      D.matrixRep K ((D.exists_innerAutGroup_conj_matrixRep K g₁).choose.val •
        ((D.exists_innerAutGroup_conj_matrixRep K g₂).choose.val • z))
    rw [← h1, ← h2, ← h12]
    simp only [Subgroup.coe_mul, Units.val_mul, mul_inv_rev, Subgroup.coe_inv, Matrix.mul_assoc]

/-- Over an algebraically closed field `K` of characteristic zero, the matrix representation
intertwines `D.adjointActionGL K g` with conjugation by `g` in `Matrix (Fin D.dim) (Fin D.dim) K`.
-/
theorem matrixRep_adjointActionGL [IsAlgClosed K] (g : D.points K) (z : K ⊗[ℚ] t.lieAlgebra ht) :
    D.matrixRep K (D.adjointActionGL K g • z) =
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
        D.matrixRep K z *
        (((g⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) :=
  ((D.exists_innerAutGroup_conj_matrixRep K g).choose_spec z).symm

/-- Every `D.adjointActionGL K g` lies in `t.innerAutGroup ht K` (over an algebraically closed
field `K` of characteristic zero). -/
@[simp]
theorem adjointActionGL_mem_innerAutGroup [IsAlgClosed K] (g : D.points K) :
    D.adjointActionGL K g ∈ t.innerAutGroup ht K :=
  (D.exists_innerAutGroup_conj_matrixRep K g).choose.property

/-- On a root subgroup point `D.rootSubgroupPoints γ K (ofAdd u)`, `D.adjointActionGL K` evaluates
to `t.rootExpGL ht K γ u` (over an algebraically closed field `K` of characteristic zero). -/
@[simp]
theorem adjointActionGL_rootSubgroupPoints [IsAlgClosed K] (γ : Fin t.numRoots) (u : K) :
    D.adjointActionGL K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u)) =
      t.rootExpGL ht K γ u := by
  apply Units.ext
  apply LinearMap.ext
  intro z
  apply D.matrixRep_injective K
  change D.matrixRep K (D.adjointActionGL K _ • z) = D.matrixRep K (t.rootExpGL ht K γ u • z)
  rw [D.matrixRep_adjointActionGL K, D.rootSubgroupPoints_conj_matrixRep K γ u z]

/-- Over an algebraically closed field `K` of characteristic zero, the image of the adjoint
representation `D.adjointActionGL K` equals `t.innerAutGroup ht K`. -/
theorem range_adjointActionGL [IsAlgClosed K] :
    (D.adjointActionGL K).range = t.innerAutGroup ht K := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact D.adjointActionGL_mem_innerAutGroup K g
  · rw [t.innerAutGroup_eq_closure ht K, Subgroup.closure_le]
    intro φ hφ
    rw [Set.mem_iUnion] at hφ
    rcases hφ with ⟨i, ⟨c, rfl⟩ | ⟨c, rfl⟩⟩
    · exact ⟨D.rootSubgroupPoints (t.simpleIndex ht i) K (Multiplicative.ofAdd c),
        D.adjointActionGL_rootSubgroupPoints K _ c⟩
    · exact ⟨D.rootSubgroupPoints (t.negSimpleIndex ht i) K (Multiplicative.ofAdd c),
        D.adjointActionGL_rootSubgroupPoints K _ c⟩

end AdjointAction

end TauCeti.DynkinType.ChevalleyDatum
