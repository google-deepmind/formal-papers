module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.CommonKernelGen
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Generation
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.GeneralLinearBaseChange

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Algebra.AlgebraicGroup.Connected.Generated
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Comodule
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.Lie.Killing.EndSubalgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.Tangent
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Internal
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Tangent
import TauCeti.FieldTheory.IsAlgClosed.Units

/-!
# Coordinate Hopf Algebra and Tangent Lie Algebra of a Chevalley Datum

This module constructs the base-changed coordinate Hopf algebra `D.coordRing K` and tangent Lie
algebra `D.tangentLieSubalgebra K` inside `𝔤𝔩_{D.dim}(K)` for a split semisimple Chevalley datum
`D : TauCeti.DynkinType.ChevalleyDatum t ht`. Basic definitions (`coordIdeal`, `coordRing`,
`coordGenMap`, `instFiniteTypeCoordRing`, `hopfIdealPointsSubgroup_coordIdeal`,
`coordPointsEquiv`, `tangentLieSubalgebra`) hold over any field `K`; common-kernel
identification, smoothness/reducedness, and the matrix Lie algebra representation `matrixRep` /
`lieImage` require `[CharZero K]`; connectedness, irreducibility, integrality, point generation,
and `tangentLieSubalgebra_eq_lieImage` require `[IsAlgClosed K] [CharZero K]`.

## Main declarations

- `TauCeti.SphericalFlagVariety.hopfIdeal_le_of_points_le`,
  `TauCeti.SphericalFlagVariety.isDomain_of_connected_of_isReduced`,
  `TauCeti.SphericalFlagVariety.differential_standardComodule_apply`,
  `TauCeti.SphericalFlagVariety.det_one_add_of_isNilpotent`,
  `TauCeti.SphericalFlagVariety.det_exp_of_isNilpotent`
- `TauCeti.DynkinType.ChevalleyDatum.coordIdeal`, `coordRing`, `coordGenCodomain`, `coordGenMap`,
  `coordIdeal_eq_commonKernel`, `hopfIdealPointsSubgroup_coordIdeal`, `coordPointsEquiv`,
  `closure_simpleRootSubgroupPoints_eq_top`
- `TauCeti.DynkinType.ChevalleyDatum.ratBasis`, `matrixRepRat`, `matrixRep`, `lieImage`,
  `lieImageEquiv`, `coe_rootSubgroupPoints_eq_expSMulHom`
- `TauCeti.DynkinType.ChevalleyDatum.tangentLieSubalgebra`, `lieImage_le_tangentLieSubalgebra`,
  `tangentLieSubalgebra_eq_lieImage`
-/

@[expose] public section

open CategoryTheory WithConv TensorProduct
open _root_.CommHopfAlgCat
open TauCeti.UniversalEnvelopingAlgebra
open scoped Matrix

universe u

namespace TauCeti.SphericalFlagVariety

/-! ### General characteristic-zero Hopf-ideal and linear-algebra helpers -/

/-- Over an algebraically closed field of characteristic zero, an inclusion of `K`-point subgroups
of `GL_n` reverses to an inclusion of defining Hopf ideals. -/
theorem hopfIdeal_le_of_points_le {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} {I J : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K n)}
    (h : GeneralLinear.hopfIdealPointsSubgroup n J K ≤
      GeneralLinear.hopfIdealPointsSubgroup n I K) :
    I ≤ J := by
  let Q := CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra K n) J
  have : Algebra.FiniteType K Q :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J.toIdeal)
      (Ideal.Quotient.mkₐ_surjective K J.toIdeal)
  have : IsReduced Q := TauCeti.HopfAlgebra.isReduced_of_charZero K Q
  apply TauCeti.HopfIdeal.le_of_quotientPointsSubgroup_le (K := K)
  intro q hq
  have hg : GeneralLinear.pointsMulEquiv n q ∈ GeneralLinear.hopfIdealPointsSubgroup n I K :=
    h ((GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff n J K q).mpr hq)
  rw [GeneralLinear.mem_hopfIdealPointsSubgroup_iff, MulEquiv.symm_apply_apply] at hg
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr hg

/-- A connected, reduced, finite-type commutative Hopf algebra over an algebraically closed field
is an integral domain. -/
theorem isDomain_of_connected_of_isReduced {K : Type u} [Field K] [IsAlgClosed K]
    (H : _root_.CommHopfAlgCat.{u} K) [Algebra.FiniteType K H] [IsReduced H]
    [ConnectedSpace (PrimeSpectrum H)] :
    IsDomain H := by
  have : IrreducibleSpace (PrimeSpectrum H) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace K H
  have hnil : nilradical H = ⊥ := nilradical_eq_zero H
  have hprime : (⊥ : Ideal H).IsPrime := by
    rw [← hnil]; exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp inferInstance
  have h1 : (1 : H) ≠ 0 := fun h ↦
    hprime.ne_top (Ideal.eq_top_of_isUnit_mem ⊥ (by simp [h]) isUnit_one)
  have : Nontrivial H := ⟨⟨1, 0, h1⟩⟩
  have : NoZeroDivisors H := ⟨fun {a b} hab ↦ by
    have hmem : a * b ∈ (⊥ : Ideal H) := by simpa using hab
    simpa using hprime.mem_or_mem hmem⟩
  exact NoZeroDivisors.to_isDomain H

/-- The differential of the standard comodule of `GL_n` is left multiplication by the tangent
matrix. -/
theorem differential_standardComodule_apply {K : Type u} [Field K] {n : ℕ}
    (d : Derivation K (GeneralLinear.coordinateHopfAlgebra K n)
      (Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K n) K))
    (w : Fin n → K) :
    let _ := GeneralLinear.standardComodule K n
    Comodule.differential (R := K) (H := GeneralLinear.coordinateHopfAlgebra K n) d w =
      GeneralLinear.tangentMatrix n d *ᵥ w := by
  let : Comodule K (GeneralLinear.coordinateHopfAlgebra K n) (Fin n → K) :=
    GeneralLinear.standardComodule K n
  dsimp only; rw [Comodule.differential_apply, GeneralLinear.standardComodule_coact]
  have h := DFunLike.congr_fun
    (GeneralLinear.rid_lTensor_comp_standardCoact K n
      ((Bialgebra.CounitAlgebra.algEquivSelf K
        (GeneralLinear.coordinateHopfAlgebra K n) K).toLinearMap ∘ₗ d.toLinearMap)) w
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap] at h
  have hcomp : LinearMap.tensorComponent
      ((Bialgebra.CounitAlgebra.algEquivSelf K
        (GeneralLinear.coordinateHopfAlgebra K n) K).toLinearMap ∘ₗ d.toLinearMap)
      (GeneralLinear.standardCoact K n w) =
      (TensorProduct.rid K (Fin n → K))
        (LinearMap.lTensor (Fin n → K)
          ((Bialgebra.CounitAlgebra.algEquivSelf K
            (GeneralLinear.coordinateHopfAlgebra K n) K).toLinearMap ∘ₗ d.toLinearMap)
          (GeneralLinear.standardCoact K n w)) := by
    rw [LinearMap.tensorComponent_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hcomp, h, Matrix.mulVecLin_apply]; congr 1
  ext i j; simp only [GeneralLinear.tangentMatrix_apply]; rfl

/-- Over an algebraically closed field, any unipotent matrix `1 + N` (with `N` nilpotent) has
determinant `1`. -/
theorem det_one_add_of_isNilpotent {K : Type u} [Field K] [IsAlgClosed K] {m : ℕ}
    {N : Matrix (Fin m) (Fin m) K} (hN : IsNilpotent N) :
    Matrix.det (1 + N) = 1 := by
  rw [Matrix.det_eq_prod_roots_charpoly]
  apply Multiset.prod_eq_one; intro r hr
  have hroot : Polynomial.IsRoot (Matrix.charpoly (1 + N)) r :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hr
  have hdet0 : Matrix.det (r • (1 : Matrix (Fin m) (Fin m) K) - (1 + N)) = 0 := by
    have hmap : (Polynomial.evalRingHom r).mapMatrix (1 + N).charmatrix =
        r • (1 : Matrix (Fin m) (Fin m) K) - (1 + N) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, hij]
    rw [← hmap, ← RingHom.map_det]
    simpa [Matrix.charpoly, Polynomial.IsRoot] using hroot
  have hdet0' : Matrix.det ((r - 1) • (1 : Matrix (Fin m) (Fin m) K) - N) = 0 := by
    convert hdet0 using 2; rw [sub_smul, one_smul]; abel
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0'
  have hNv : N *ᵥ v = (r - 1) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv; exact hv.symm
  have hpow : ∀ k : ℕ, (N ^ k) *ᵥ v = (r - 1) ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hNv, smul_smul, ← pow_succ]
  obtain ⟨k, hk⟩ := hN
  have h0 : (r - 1) ^ k • v = 0 := by rw [← hpow k, hk, Matrix.zero_mulVec]
  rcases smul_eq_zero.mp h0 with hrk | hv'
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hrk)
  · exact absurd hv' hv0

/-- Over an algebraically closed field of characteristic zero, the matrix exponential of a
nilpotent matrix has determinant `1`. -/
theorem det_exp_of_isNilpotent {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {m : ℕ}
    {X : Matrix (Fin m) (Fin m) K} (hX : IsNilpotent X) :
    Matrix.det (IsNilpotent.exp X) = 1 := by
  rw [show IsNilpotent.exp X = 1 + (IsNilpotent.exp X - 1) by abel]
  exact det_one_add_of_isNilpotent (IsNilpotent.isNilpotent_exp_sub_one hX)

/-- `AdditiveGroup.coordinateHopfAlgebra R` is an integral domain over any domain `R`. -/
theorem isDomain_additiveGroup_coordinateHopfAlgebra (R : Type u) [CommRing R] [IsDomain R] :
    IsDomain (AdditiveGroup.coordinateHopfAlgebra R) := by
  let e : AdditiveGroup.coordinateHopfAlgebra R ≃ₐ[R] MvPolynomial Unit R :=
    SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton Unit R)
  exact Function.Injective.isDomain e.toRingHom e.injective

/-- `AdditiveGroup.coordinateHopfAlgebra ℤ` is `ℤ`-torsion-free. -/
theorem isTorsionFree_int_additiveGroup :
    Module.IsTorsionFree ℤ (AdditiveGroup.coordinateHopfAlgebra ℤ) := by
  let e : AdditiveGroup.coordinateHopfAlgebra ℤ ≃ₐ[ℤ] MvPolynomial Unit ℤ :=
    SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton Unit ℤ)
  exact Module.IsTorsionFree.of_smul_eq_zero fun n x hnx ↦ by
    have he : n • e x = 0 := by rw [← map_zsmul, hnx, map_zero]
    rw [zsmul_eq_mul] at he
    rcases mul_eq_zero.mp he with hn | hx
    · exact Or.inl (Int.cast_eq_zero.mp hn)
    · exact Or.inr (e.injective (by rwa [map_zero]))

/-- The split-torus coordinate algebra `MonoidAlgebra R (Multiplicative (Fin r →₀ ℤ))` is an
integral domain over any domain `R`. -/
theorem isDomain_splitTorus_coordinateRing (R : Type u) [CommRing R] [IsDomain R] (r : ℕ) :
    IsDomain ((DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (Fin r))).obj) :=
  inferInstanceAs (IsDomain (MonoidAlgebra R (Multiplicative (Fin r →₀ ℤ))))

/-- The split-torus coordinate algebra over `ℤ` is `ℤ`-torsion-free. -/
theorem isTorsionFree_int_splitTorus (r : ℕ) :
    Module.IsTorsionFree ℤ
      ((DiagonalizableGroup.coordinateRing ℤ (SplitTorus.characterGroup (Fin r))).obj) :=
  inferInstanceAs (Module.IsTorsionFree ℤ (MonoidAlgebra ℤ (Multiplicative (Fin r →₀ ℤ))))

end TauCeti.SphericalFlagVariety

/-! ### Coordinate Hopf algebra, point generation, and tangent Lie algebra of `ChevalleyDatum` -/

namespace TauCeti.DynkinType.ChevalleyDatum

open TauCeti.SphericalFlagVariety

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

section CoordRing

variable (K : Type u) [Field K] [CharZero K]

/-- The defining Hopf ideal of the base-changed Chevalley group scheme `G_D/K` inside
`O(GL_{D.dim}/K)`. -/
noncomputable def coordIdeal : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K D.dim) :=
  kostantToralBaseChangePresentationIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight K

/-- The coordinate Hopf algebra `O(G_D/K)` of a Chevalley datum over `K`. -/
noncomputable def coordRing : _root_.CommHopfAlgCat.{u} K :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.coordIdeal K)

/-- The codomain family of the simple-root and torus generators of `G_D/K`. -/
noncomputable abbrev coordGenCodomain (t : DynkinType) (K' : Type u) [Field K']
    (j : Sum (Fin t.rank ⊕ Fin t.rank) Unit) : _root_.CommHopfAlgCat.{u} K' :=
  match j with
  | .inl _ => AdditiveGroup.coordinateHopfAlgebra K'
  | .inr _ => (DiagonalizableGroup.coordinateRing K' (SplitTorus.characterGroup (Fin t.rank))).obj

/-- The transported simple-root and torus generator coordinate morphisms for `G_D/K`. -/
noncomputable def coordGenMap (j : Sum (Fin t.rank ⊕ Fin t.rank) Unit) :
    GeneralLinear.coordinateHopfAlgebra K D.dim ⟶ coordGenCodomain t K j :=
  match j with
  | .inl i =>
      kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap (t.lieBasis ht).rootGenerator
        (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice i
        (D.isNilpotent_representation_rootGenerator i) D.basis K
  | .inr _ => GeneralLinear.weightTorusBaseChangeCoordinateMap ℤ K D.coordinateWeight

/-- **Characteristic-zero common-kernel presentation of `G_D/K`**: the defining ideal
`D.coordIdeal K` equals the common kernel over `K` of the transported simple-root and weight-torus
coordinate maps. -/
theorem coordIdeal_eq_commonKernel :
    D.coordIdeal K = CommHopfAlgCat.commonKernelHopfIdeal (D.coordGenMap K) := by
  let f := ToralClosure.Internal.kostantToralGeneratorMap (t.lieBasis ht).rootGenerator
    (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
    D.basis D.coordinateWeight id D.isNilpotent_representation_rootGenerator
  have htf : ∀ j : Sum (Fin t.rank ⊕ Fin t.rank) Unit,
      Module.IsTorsionFree ℤ
        (ToralClosure.Internal.kostantToralGeneratorCodomain
          (J := Fin t.rank ⊕ Fin t.rank) (kappa := Fin t.rank) j) := by
    rintro (i | ⟨⟩)
    · exact isTorsionFree_int_additiveGroup
    · exact isTorsionFree_int_splitTorus t.rank
  let ambient := GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℤ K D.dim
  let e : ∀ j : Sum (Fin t.rank ⊕ Fin t.rank) Unit,
      CommHopfAlgCat.baseChange (K := K)
        (ToralClosure.Internal.kostantToralGeneratorCodomain
          (J := Fin t.rank ⊕ Fin t.rank) (kappa := Fin t.rank) j) ≅
        coordGenCodomain t K j := fun j ↦
    match j with
    | .inl _ => AdditiveGroup.coordinateHopfAlgebraBaseChangeIso ℤ K
    | .inr _ => DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso ℤ K
        (SplitTorus.characterGroup (Fin t.rank))
  have hcompat : ∀ j,
      (ambient.inv ≫ CommHopfAlgCat.baseChangeMap (K := K) (f j)) ≫ (e j).hom =
        D.coordGenMap K j := by
    rintro (i | ⟨⟩)
    · dsimp only [f, ambient, e, coordGenMap]
      rw [Category.assoc, ToralClosure.Internal.kostantToralGeneratorMap_inl,
        kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap_def]
    · dsimp only [f, ambient, e, coordGenMap]
      rw [Category.assoc, ToralClosure.Internal.kostantToralGeneratorMap_inr,
        GeneralLinear.weightTorusBaseChangeCoordinateMap_def]
  have hideal : kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight =
      CommHopfAlgCat.commonKernelHopfIdeal f := by
    apply le_antisymm
    · rw [CommHopfAlgCat.le_commonKernelHopfIdeal_iff]
      rintro (i | ⟨⟩)
      · simpa [f, ToralClosure.Internal.kostantToralGeneratorMap_inl] using
          kostantToralDefiningIdeal_toIdeal_le_root_ker _ _ _ _ _ _ _ _ i
      · dsimp only [f]
        rw [ToralClosure.Internal.kostantToralGeneratorMap_inr]
        exact kostantToralDefiningIdeal_toIdeal_le_torus_ker (t.lieBasis ht).rootGenerator
          (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
          D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight
    · rw [le_kostantToralDefiningIdeal_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simpa [f, ToralClosure.Internal.kostantToralGeneratorMap_inl] using
          CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker f (.inl i)
      · simpa [f, ToralClosure.Internal.kostantToralGeneratorMap_inr] using
          CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker f (.inr ())
  have hmain := map_baseChangeHopfIdeal_commonKernelHopfIdeal_of_charZero (K := K) f
    ambient e (D.coordGenMap K) hcompat
  rw [← hmain]
  apply HopfIdeal.ext; intro x
  rw [coordIdeal, mem_kostantToralBaseChangePresentationIdeal_iff,
    kostantToralBaseChangeIdeal_def, hideal]
  have hsurj : Function.Surjective ambient.hom.hom :=
    (ConcreteCategory.bijective_of_isIso ambient.hom).2
  change ambient.inv.hom x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := K)
      (CommHopfAlgCat.commonKernelHopfIdeal f) ↔ _
  rw [HopfIdeal.mem_map_iff_of_surjective hsurj]
  constructor
  · exact fun hx ↦ ⟨ambient.inv.hom x, hx, CommHopfAlgCat.hom_inv_apply ambient x⟩
  · rintro ⟨y, hy, rfl⟩
    have hinv : ambient.inv.hom (ambient.hom.hom y) = y := by
      have h := congrArg (fun g ↦ g.hom y) ambient.hom_inv_id
      simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at h; exact h
    rwa [hinv]

/-- `D.coordRing K` is a finite-type `K`-algebra. -/
instance instFiniteTypeCoordRing : Algebra.FiniteType K (D.coordRing K) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (D.coordIdeal K).toIdeal)
    (Ideal.Quotient.mkₐ_surjective K (D.coordIdeal K).toIdeal)

/-- `D.coordRing K` is smooth over a characteristic-zero field `K`. -/
instance instSmoothCoordRing : Algebra.Smooth K (D.coordRing K) :=
  (TauCeti.smoothCommHopfAlgProperty_iff _).mp
    (TauCeti.smoothCommHopfAlgProperty_of_charZero K (D.coordRing K))

/-- `D.coordRing K` is reduced over a characteristic-zero field `K`. -/
instance instIsReducedCoordRing : IsReduced (D.coordRing K) :=
  TauCeti.HopfAlgebra.isReduced_of_charZero K (D.coordRing K)

/-- Each generator codomain algebra `coordGenCodomain t K' j` is an integral domain. -/
scoped instance instIsDomainCoordGenCodomain (t : DynkinType) (K' : Type u) [Field K']
    (j : Sum (Fin t.rank ⊕ Fin t.rank) Unit) :
    IsDomain (coordGenCodomain t K' j) := by
  rcases j with i | ⟨⟩
  · exact isDomain_additiveGroup_coordinateHopfAlgebra K'
  · exact isDomain_splitTorus_coordinateRing K' t.rank

/-- Each generator codomain algebra `coordGenCodomain t K' j` is of finite type over `K'`. -/
scoped instance instFiniteTypeCoordGenCodomain (t : DynkinType) (K' : Type u) [Field K']
    (j : Sum (Fin t.rank ⊕ Fin t.rank) Unit) :
    Algebra.FiniteType K' (coordGenCodomain t K' j) := by
  rcases j with i | ⟨⟩
  · exact inferInstanceAs (Algebra.FiniteType K' (AdditiveGroup.coordinateHopfAlgebra K'))
  · exact inferInstanceAs (Algebra.FiniteType K'
      ((DiagonalizableGroup.coordinateRing K' (SplitTorus.characterGroup (Fin t.rank))).obj))

/-- `PrimeSpectrum (D.coordRing K)` is connected over an algebraically closed field `K` of
characteristic zero. -/
instance instConnectedSpaceCoordRing [IsAlgClosed K] :
    ConnectedSpace (PrimeSpectrum (D.coordRing K)) := by
  rw [show D.coordRing K = CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (CommHopfAlgCat.commonKernelHopfIdeal (D.coordGenMap K)) by
    rw [coordRing, D.coordIdeal_eq_commonKernel K]]
  have : Algebra.FiniteType K
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
        (CommHopfAlgCat.commonKernelHopfIdeal (D.coordGenMap K))) :=
    Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ K (CommHopfAlgCat.commonKernelHopfIdeal (D.coordGenMap K)).toIdeal)
      (Ideal.Quotient.mkₐ_surjective K
        (CommHopfAlgCat.commonKernelHopfIdeal (D.coordGenMap K)).toIdeal)
  exact CommHopfAlgCat.connectedSpace_commonKernelQuotient (D.coordGenMap K) fun j ↦ by
    have : IsDomain (coordGenCodomain t K j) := instIsDomainCoordGenCodomain t K j
    infer_instance

/-- `PrimeSpectrum (D.coordRing K)` is irreducible over an algebraically closed field `K` of
characteristic zero. -/
instance instIrreducibleSpaceCoordRing [IsAlgClosed K] :
    IrreducibleSpace (PrimeSpectrum (D.coordRing K)) :=
  _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace K (D.coordRing K)

/-- `D.coordRing K` is an integral domain over an algebraically closed field `K` of
characteristic zero. -/
instance instIsDomainCoordRing [IsAlgClosed K] : IsDomain (D.coordRing K) :=
  isDomain_of_connected_of_isReduced (D.coordRing K)

omit [CharZero K] in
/-- The `K`-points cut out by `D.coordIdeal K` inside `GL_{D.dim}(K)` equal `D.points K`. -/
theorem hopfIdealPointsSubgroup_coordIdeal :
    GeneralLinear.hopfIdealPointsSubgroup D.dim (D.coordIdeal K) K = D.points K := by
  let I := kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight
  let e : CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.coordIdeal K) ≅
      CommHopfAlgCat.baseChange
        (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) I) :=
    kostantToralBaseChangePresentationIso (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight K
  have he : CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
        (D.coordIdeal K) ≫ e.hom =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℤ K D.dim).inv ≫
        CommHopfAlgCat.baseChangeMap
          (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) I) :=
    mkQuotient_comp_kostantToralBaseChangePresentationIso_hom
      (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight K
  let B := CommAlgCat.restrictScalarsObj (algebraMap ℤ K) (CommAlgCat.of K K)
  have hB : B = CommAlgCat.of ℤ K := by
    change @CommAlgCat.of ℤ _ K _ (Algebra.compHom K (algebraMap ℤ K)) = CommAlgCat.of ℤ K
    congr 1; exact Subsingleton.elim _ _
  have hiff : ∀ (C : CommAlgCat ℤ) (hC : C = CommAlgCat.of ℤ K)
      (q : HopfAlgebra.points (R := ℤ)
        (H := GeneralLinear.coordinateHopfAlgebra ℤ D.dim) C)
      (g : Matrix.GeneralLinearGroup (Fin D.dim) K),
      HEq (GeneralLinear.pointsMulEquiv D.dim q) g →
      (q ∈ CommHopfAlgCat.quotientPointsSubgroup
        (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) I C ↔
        g ∈ GeneralLinear.hopfIdealPointsSubgroup D.dim I K) := by
    rintro C rfl q g hqg; cases hqg
    rw [GeneralLinear.mem_hopfIdealPointsSubgroup_iff, MulEquiv.symm_apply_apply,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  have hmem_mpr : ∀ (C : CommAlgCat ℤ) (hC : C = CommAlgCat.of ℤ K)
      (g : Matrix.GeneralLinearGroup (Fin D.dim) K),
      g ∈ GeneralLinear.hopfIdealPointsSubgroup D.dim I K →
      ∃ pZ : HopfAlgebra.points (R := ℤ)
        (H := CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) I) C,
        HEq (GeneralLinear.pointsMulEquiv D.dim
          (CommHopfAlgCat.quotientPointsHom
            (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) I C pZ)) g := by
    rintro C rfl g hg
    rw [GeneralLinear.mem_hopfIdealPointsSubgroup_iff] at hg
    obtain ⟨pZ, hpZ⟩ := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ I
      (CommAlgCat.of ℤ K) _).mpr hg
    exact ⟨pZ, by rw [hpZ, MulEquiv.apply_symm_apply]⟩
  ext g; constructor
  · intro hg
    rw [GeneralLinear.mem_hopfIdealPointsSubgroup_iff] at hg
    obtain ⟨p, hp⟩ :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ (CommAlgCat.of K K) _).mpr hg
    have hpt := GeneralLinear.pointsMulEquiv_quotientPointsHom_baseChangeIsoPointsMulEquiv
      D.dim I (D.coordIdeal K) e he (CommAlgCat.of K K) p
    have hg_eq : g = GeneralLinear.pointsMulEquiv D.dim
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
          (D.coordIdeal K) (CommAlgCat.of K K) p) := by rw [hp, MulEquiv.apply_symm_apply]
    rw [D.points_def K]
    exact (hiff B hB _ g (heq_of_eq (hpt.trans hg_eq.symm))).mp
      (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ I B _)
  · intro hg
    rw [D.points_def K] at hg
    obtain ⟨pZ, hpZ⟩ := hmem_mpr B hB g hg
    let pK := (CommHopfAlgCat.baseChangeIsoPointsMulEquiv e (CommAlgCat.of K K)).symm pZ
    have hpt := GeneralLinear.pointsMulEquiv_quotientPointsHom_baseChangeIsoPointsMulEquiv
      D.dim I (D.coordIdeal K) e he (CommAlgCat.of K K) pK
    have hp_id : (CommHopfAlgCat.baseChangeIsoPointsMulEquiv e (CommAlgCat.of K K)) pK = pZ :=
      MulEquiv.apply_symm_apply _ _
    have hg_eq : g = GeneralLinear.pointsMulEquiv D.dim
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
          (D.coordIdeal K) (CommAlgCat.of K K) pK) := by
      rw [← hpt]; exact (eq_of_heq (by simpa only [hp_id] using hpZ)).symm
    rw [hg_eq]
    exact (GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff D.dim (D.coordIdeal K) K
      _).mpr (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ (D.coordIdeal K)
        (CommAlgCat.of K K) pK)

omit [CharZero K] in
/-- Canonical group isomorphism identifying `K`-algebra homomorphisms `D.coordRing K →ₐ[K] K`
(under convolution) with `D.points K`. -/
noncomputable def coordPointsEquiv :
    WithConv (D.coordRing K →ₐ[K] K) ≃* D.points K :=
  (GeneralLinear.hopfIdealPointsSubgroupMulEquiv D.dim (D.coordIdeal K) (CommAlgCat.of K K)).trans
    (MulEquiv.subgroupCongr (D.hopfIdealPointsSubgroup_coordIdeal K))

omit [CharZero K] in
/-- Coercion of `D.coordPointsEquiv K q` to `GL_{D.dim}(K)` via `quotientPointsHom`. -/
@[simp]
theorem coe_coordPointsEquiv_apply (q : WithConv (D.coordRing K →ₐ[K] K)) :
    (D.coordPointsEquiv K q : Matrix.GeneralLinearGroup (Fin D.dim) K) =
      GeneralLinear.pointsMulEquiv D.dim
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
          (D.coordIdeal K) (CommAlgCat.of K K) q) :=
  GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply D.dim (D.coordIdeal K)
    (CommAlgCat.of K K) q

/-- Over an algebraically closed field of characteristic zero, the `K`-points of `D` are generated
as a subgroup by the positive and negative simple root subgroups. -/
theorem closure_simpleRootSubgroupPoints_eq_top [IsAlgClosed K] :
    Subgroup.closure (⋃ i : Fin t.rank,
      Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
        Set.range (D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)) K)) = ⊤ := by
  rw [← D.rootTorusSubgroup_eq_closure_rootSubgroup K, D.rootTorusSubgroup_def K, eq_top_iff]
  intro g _
  have hg : (g : Matrix.GeneralLinearGroup (Fin D.dim) K) ∈
      GeneralLinear.hopfIdealPointsSubgroup D.dim (D.coordIdeal K) K := by
    rw [D.hopfIdealPointsSubgroup_coordIdeal K]; exact g.property
  rw [D.coordIdeal_eq_commonKernel K, GeneralLinear.mem_hopfIdealPointsSubgroup_iff (R := K)] at hg
  let q := (GeneralLinear.pointsMulEquiv (R := K) (A := K) D.dim).symm
    (g : Matrix.GeneralLinearGroup (Fin D.dim) K)
  have hqg : GeneralLinear.pointsMulEquiv D.dim q = g := MulEquiv.apply_symm_apply _ _
  have hq : q ∈ CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (CommHopfAlgCat.commonKernelHopfIdeal (D.coordGenMap K)) (CommAlgCat.of K K) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff
      (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (CommHopfAlgCat.commonKernelHopfIdeal (D.coordGenMap K))
      (CommAlgCat.of K K) q).mpr hg
  rw [quotientPointsSubgroup_commonKernelHopfIdeal_eq_closure (D.coordGenMap K)] at hq
  have hmap : GeneralLinear.pointsMulEquiv D.dim q ∈
      Subgroup.map (GeneralLinear.pointsMulEquiv D.dim).toMonoidHom
        (Subgroup.closure (⋃ j, Set.range
          (fun p : WithConv (coordGenCodomain t K j →ₐ[K] K) ↦
            toConv (p.ofConv.comp ((D.coordGenMap K j).hom :
              GeneralLinear.coordinateHopfAlgebra K D.dim →ₐ[K] coordGenCodomain t K j))))) :=
    Subgroup.mem_map_of_mem _ hq
  rw [MonoidHom.map_closure, hqg] at hmap
  have hsub : Subgroup.closure ((GeneralLinear.pointsMulEquiv D.dim).toMonoidHom ''
      ⋃ j, Set.range (fun p : WithConv (coordGenCodomain t K j →ₐ[K] K) ↦
        toConv (p.ofConv.comp ((D.coordGenMap K j).hom :
          GeneralLinear.coordinateHopfAlgebra K D.dim →ₐ[K] coordGenCodomain t K j)))) ≤
      (Subgroup.closure ((⋃ γ : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ K)) ∪
        Set.range (D.torusPoints K))).map (D.points K).subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨_, hx, rfl⟩
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨j | ⟨⟩, p, rfl⟩
    · -- Simple root generator `j : Fin t.rank ⊕ Fin t.rank`
      have hcomp := mkQuotient_comp_kostantRootSubgroupToralBaseChangePresentationCoordinateMap
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
        D.coordinateWeight K j
      have hpt := pointsMulEquiv_kostantRootSubgroupToralBaseChangeCoordinateMap
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
        D.coordinateWeight K j (CommAlgCat.of K K) p
      have heq_mat :
          GeneralLinear.pointsMulEquiv D.dim
            (toConv (p.ofConv.comp ((D.coordGenMap K (.inl j)).hom :
              GeneralLinear.coordinateHopfAlgebra K D.dim →ₐ[K]
                AdditiveGroup.coordinateHopfAlgebra K))) =
          kostantRootSubgroupMatrix (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
            D.representation D.lattice D.representation_mem_lattice j
            (D.isNilpotent_representation_rootGenerator j) D.basis
            ((@AdditiveGroup.gaPointsMulEquiv ℤ Int.instCommSemiring K _
              (Ring.toIntAlgebra K)).symm (AdditiveGroup.gaPointsMulEquiv p)) := by
        rw [← hpt]; congr 1; apply WithConv.ofConv_injective; ext x
        erw [CommHopfAlgCat.quotientPointsHom_apply_apply,
          CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply,
          WithConv.ofConv_toConv, AlgHom.comp_apply]
        exact (congrArg p.ofConv (DFunLike.congr_fun
          (congrArg (fun m ↦ m.hom.toAlgHom) hcomp) x)).symm
      rw [MulEquiv.coe_toMonoidHom, heq_mat]
      rcases j with i | i
      · refine ⟨D.rootSubgroupPoints (t.simpleIndex ht i) K (AdditiveGroup.gaPointsMulEquiv p),
          Subgroup.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨_, _, rfl⟩)),
          D.coe_rootSubgroupPoints_simpleIndex i K (AdditiveGroup.gaPointsMulEquiv p)⟩
      · refine ⟨D.rootSubgroupPoints
            ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
              (t.simpleIndex ht i)) K (AdditiveGroup.gaPointsMulEquiv p),
          Subgroup.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨_, _, rfl⟩)),
          D.coe_rootSubgroupPoints_reflectionPerm_simpleIndex i K
            (AdditiveGroup.gaPointsMulEquiv p)⟩
    · -- Weight torus generator
      have hcomp := mkQuotient_comp_kostantWeightTorusToralBaseChangePresentationCoordinateMap
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
        D.coordinateWeight K
      have hpt := pointsMulEquiv_kostantWeightTorusToralBaseChangeCoordinateMap
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis
        D.coordinateWeight K rfl (CommAlgCat.of K K) p
      have heq_mat :
          GeneralLinear.pointsMulEquiv D.dim
            (toConv (p.ofConv.comp ((D.coordGenMap K (.inr ())).hom :
              GeneralLinear.coordinateHopfAlgebra K D.dim →ₐ[K]
                (DiagonalizableGroup.coordinateRing K
                  (SplitTorus.characterGroup (Fin t.rank))).obj))) =
          (@kostantTorusMatrix (Fin t.rank) D.carrier _ D.lattice _ D.dim D.basis
            D.coordinateWeight K _ (Ring.toIntAlgebra K))
            (SplitTorus.pointsMulEquiv p) := by
        rw [← hpt]; congr 1; apply WithConv.ofConv_injective; ext x
        erw [CommHopfAlgCat.quotientPointsHom_apply_apply,
          CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply,
          WithConv.ofConv_toConv, AlgHom.comp_apply]
        exact (congrArg p.ofConv (DFunLike.congr_fun
          (congrArg (fun m ↦ m.hom.toAlgHom) hcomp) x)).symm
      rw [MulEquiv.coe_toMonoidHom, heq_mat]
      refine ⟨D.torusPoints K (SplitTorus.pointsMulEquiv p),
        Subgroup.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
      rw [Subgroup.coe_subtype, D.coe_torusPoints]
  exact (Subgroup.mem_map_iff_mem (D.points K).subtype_injective).mp (hsub hmap)

end CoordRing

/-! ### Rational and base-changed matrix realizations of `t.lieAlgebra ht` -/

section MatrixRep

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `ℚ`-basis of `D.carrier` formed by the lattice basis vectors `D.basis j`. -/
noncomputable def ratBasis : Module.Basis (Fin D.dim) ℚ D.carrier :=
  Module.Basis.mk
    (v := fun j : Fin D.dim ↦ (D.basis j : D.carrier))
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      let N : ℤ := ∏ j : Fin D.dim, (c j).den
      have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ Int.natCast_ne_zero.mpr (c j).den_nz
      have hdiv : ∀ j : Fin D.dim, ((c j).den : ℤ) ∣ N := fun j ↦
        Finset.dvd_prod_of_mem (fun k ↦ ((c k).den : ℤ)) (Finset.mem_univ j)
      let a : Fin D.dim → ℤ := fun j ↦ (c j).num * (N / (c j).den)
      have ha_cast : ∀ j : Fin D.dim, (a j : ℚ) = (N : ℚ) * c j := fun j ↦ by
        dsimp only [a]
        have hmul : ((c j).den : ℤ) * (N / (c j).den) = N := Int.mul_ediv_cancel' (hdiv j)
        have hden : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).den_nz
        have hmulQ : ((c j).den : ℚ) * ((N / (c j).den : ℤ) : ℚ) = (N : ℚ) := by exact_mod_cast hmul
        rw [Int.cast_mul]; conv_rhs => rw [← Rat.num_div_den (c j)]
        field_simp [hden]; linear_combination (c j).num * hmulQ
      have hsum_lat : (∑ j : Fin D.dim, a j • D.basis j : D.lattice) = 0 := by
        apply Subtype.ext; rw [AddSubgroup.coe_zero]
        change D.lattice.subtype (∑ j : Fin D.dim, a j • D.basis j) = 0; rw [map_sum]
        calc
          ∑ j : Fin D.dim, ((a j • D.basis j : D.lattice) : D.carrier)
              = ∑ j : Fin D.dim, (a j : ℚ) • (D.basis j : D.carrier) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [AddSubgroup.coe_zsmul, Int.cast_smul_eq_zsmul]
          _ = ∑ j : Fin D.dim, ((N : ℚ) * c j) • (D.basis j : D.carrier) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [ha_cast j]
          _ = (N : ℚ) • ∑ j : Fin D.dim, c j • (D.basis j : D.carrier) := by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
          _ = 0 := by rw [hc, smul_zero]
      have ha0 : ∀ j, a j = 0 := (Fintype.linearIndependent_iff.mp D.basis.linearIndependent) a
        hsum_lat
      intro j
      have hmul0 : (N : ℚ) * c j = 0 := by rw [← ha_cast j, ha0 j, Int.cast_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left (Int.cast_ne_zero.mpr hN))
    (by rw [D.span_range_basis_eq_top])

/-- Evaluating `D.ratBasis` at `j` returns the lattice basis vector `(D.basis j : D.carrier)`. -/
@[simp]
theorem ratBasis_apply (j : Fin D.dim) : D.ratBasis j = (D.basis j : D.carrier) := by
  simp [ratBasis]

/-- Faithful rational matrix representation `t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin D.dim) (Fin D.dim) ℚ`
in the lattice basis `D.ratBasis`. -/
noncomputable def matrixRepRat :
    t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin D.dim) (Fin D.dim) ℚ :=
  ((LinearMap.toMatrixAlgEquiv D.ratBasis).toAlgHom.toLieHom.comp
    D.representation.toLieHom).comp (_root_.UniversalEnvelopingAlgebra.ι ℚ)

/-- `D.matrixRepRat x` is the matrix of `D.representation (ι x)` in `D.ratBasis`. -/
theorem matrixRepRat_apply (x : t.lieAlgebra ht) :
    D.matrixRepRat x =
      LinearMap.toMatrix D.ratBasis D.ratBasis
        (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ x)) := rfl

/-- The rational matrix representation `D.matrixRepRat` is injective. -/
theorem matrixRepRat_injective : Function.Injective D.matrixRepRat :=
  fun _ _ hxy ↦ D.injective_representation_ι ((LinearMap.toMatrixAlgEquiv D.ratBasis).injective hxy)

/-- For any lattice-preserving operator `f : Module.End ℤ D.lattice` agreeing with
`g : Module.End ℚ D.carrier` on `D.lattice`, the matrix of `g` in `D.ratBasis` is the
integer-to-rational cast of the matrix of `f` in `D.basis`. -/
theorem toMatrix_ratBasis_eq_map_toMatrix_basis (f : Module.End ℤ D.lattice)
    (g : Module.End ℚ D.carrier) (hfg : ∀ m : D.lattice, (f m : D.carrier) = g (m : D.carrier)) :
    LinearMap.toMatrix D.ratBasis D.ratBasis g =
      (LinearMap.toMatrix D.basis D.basis f).map (Int.cast : ℤ → ℚ) := by
  ext r s
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, D.ratBasis_apply,
    ← hfg (D.basis s)]
  have hsum : (f (D.basis s) : D.carrier) =
      ∑ k : Fin D.dim, ((D.basis.repr (f (D.basis s)) k : ℤ) : ℚ) • D.ratBasis k := by
    have h1 := congrArg D.lattice.subtype (D.basis.sum_repr (f (D.basis s)))
    rw [map_sum] at h1
    change D.lattice.subtype (f (D.basis s)) = _; rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((D.basis.repr (f (D.basis s)) k • D.basis k : D.lattice) : D.carrier) = _
    rw [AddSubgroup.coe_zsmul, Int.cast_smul_eq_zsmul ℚ, D.ratBasis_apply]
  rw [hsum, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `D.matrixRepRat` sends each root generator to the `ℤ → ℚ` cast of its Kostant matrix. -/
theorem matrixRepRat_rootGenerator (i : Fin t.rank ⊕ Fin t.rank) :
    D.matrixRepRat ((t.lieBasis ht).rootGenerator i) =
      (LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          D.representation D.lattice D.representation_mem_lattice i)).map (Int.cast : ℤ → ℚ) :=
  D.toMatrix_ratBasis_eq_map_toMatrix_basis _ _ fun m ↦
    coe_kostantRootOperator_apply _ _ _ _ _ i m

/-- `D.matrixRepRat` sends each Chevalley root vector to the `ℤ → ℚ` cast of its matrix. -/
theorem matrixRepRat_chevalleySystem (γ : Fin t.numRoots) :
    D.matrixRepRat (t.chevalleySystem ht γ) =
      (LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
          D.representation D.lattice
          (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
            D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ)).map
        (Int.cast : ℤ → ℚ) :=
  D.toMatrix_ratBasis_eq_map_toMatrix_basis _ _ fun m ↦
    coe_kostantRootOperator_apply _ _ _ _ _ γ m

/-- `D.matrixRepRat` sends `(t.lieBasis ht).h j` to the diagonal matrix of `j`-th weights. -/
theorem matrixRepRat_h (j : Fin t.rank) :
    D.matrixRepRat ((t.lieBasis ht).h j) =
      Matrix.diagonal (fun a : Fin D.dim ↦ (D.weight a j : ℚ)) := by
  ext r s
  rw [D.matrixRepRat_apply, LinearMap.toMatrix_apply, D.ratBasis_apply, Matrix.diagonal_apply]
  have hwt := (isCartanWeightVector_iff _ _).mp (D.isCartanWeightVector_basis s) j
  rw [hwt, map_smul, FunLike.coe_smul, Pi.smul_apply, ← D.ratBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

variable (K : Type u) [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, the faithful `K`-linear matrix representation of
`K ⊗[ℚ] t.lieAlgebra ht` associated to `D`. -/
noncomputable def matrixRep :
    (K ⊗[ℚ] t.lieAlgebra ht) →ₗ⁅K⁆ Matrix (Fin D.dim) (Fin D.dim) K :=
  let bil : K →ₗ[ℚ] t.lieAlgebra ht →ₗ[ℚ] Matrix (Fin D.dim) (Fin D.dim) K :=
    { toFun := fun c ↦
        { toFun := fun x ↦ c • (D.matrixRepRat x).map (algebraMap ℚ K)
          map_add' := fun x y ↦ by
            ext r s
            simp only [map_add, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
            ring
          map_smul' := fun q x ↦ by
            ext r s
            simp only [RingHom.id_apply, map_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
              map_mul]
            rw [Algebra.smul_def]; ring }
      map_add' := fun c₁ c₂ ↦ by ext x r s; simp [add_smul]
      map_smul' := fun q c ↦ by
        ext x r s
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        rw [Algebra.smul_def, Algebra.smul_def]; ring }
  { toFun := TensorProduct.lift bil
    map_add' := map_add _
    map_smul' := fun c z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a x =>
        simp only [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply,
          TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      | add z₁ z₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    map_lie' := fun {z₁ z₂} ↦ by
      induction z₁ using TensorProduct.inductionOn with
      | add a b ha hb => simp only [add_lie, map_add, ha, hb]
      | tmul c₁ x₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | add a b ha hb => simp only [lie_add, map_add, ha, hb]
        | tmul c₂ x₂ =>
          simp only [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.lift.tmul, bil,
            LinearMap.coe_mk, AddHom.coe_mk, LieHom.map_lie, LieRing.of_associative_ring_bracket,
            ← RingHom.mapMatrix_apply, map_sub, map_mul, smul_sub, smul_mul_smul_comm,
            mul_comm c₂ c₁] }

/-- Over a characteristic-zero field `K`, `D.matrixRep K` on pure tensors `c ⊗ₜ[ℚ] x` scales
the mapped rational matrix by `c`. -/
@[simp]
theorem matrixRep_tmul (c : K) (x : t.lieAlgebra ht) :
    D.matrixRep K (c ⊗ₜ[ℚ] x) = c • (D.matrixRepRat x).map (algebraMap ℚ K) := by simp [matrixRep]

/-- Over a characteristic-zero field `K`, the `K`-linear matrix representation `D.matrixRep K`
is faithful. -/
theorem matrixRep_injective : Function.Injective (D.matrixRep K) := by
  let bilMat : K →ₗ[ℚ] Matrix (Fin D.dim) (Fin D.dim) ℚ →ₗ[ℚ] Matrix (Fin D.dim) (Fin D.dim) K :=
    { toFun := fun c ↦
        { toFun := fun M ↦ c • M.map (algebraMap ℚ K)
          map_add' := fun M₁ M₂ ↦ by
            ext r s
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, map_add, smul_eq_mul]
            ring
          map_smul' := fun q M ↦ by
            ext r s
            simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
            rw [Algebra.smul_def]; ring }
      map_add' := fun c₁ c₂ ↦ by ext M r s; simp [add_smul]
      map_smul' := fun q c ↦ by
        ext M r s
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        rw [Algebra.smul_def, Algebra.smul_def]; ring }
  let eMat : (K ⊗[ℚ] Matrix (Fin D.dim) (Fin D.dim) ℚ) →ₗ[K] Matrix (Fin D.dim) (Fin D.dim) K :=
    { toFun := TensorProduct.lift bilMat
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a M =>
          simp only [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply,
            TensorProduct.lift.tmul, bilMat, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
        | add a b ha hb => simp only [smul_add, map_add, ha, hb] }
  have heMat_inj : Function.Injective eMat := by
    let invMat : Matrix (Fin D.dim) (Fin D.dim) K →ₗ[K] (K ⊗[ℚ] Matrix (Fin D.dim) (Fin D.dim) ℚ) :=
      { toFun := fun M ↦ ∑ r : Fin D.dim, ∑ s : Fin D.dim, M r s ⊗ₜ[ℚ] Matrix.single r s 1
        map_add' := fun M₁ M₂ ↦ by
          simp only [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun c M ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
            TensorProduct.smul_tmul'] }
    have hleft : Function.LeftInverse invMat eMat := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul c M =>
        have hM : M = ∑ r : Fin D.dim, ∑ s : Fin D.dim, M r s • Matrix.single r s (1 : ℚ) := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
          · rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
            · simp [Matrix.single_apply_same]
            · exact fun b _ hb ↦ by rw [Matrix.single_apply_of_col_ne i i hb, mul_zero]
          · exact fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
              rw [Matrix.single_apply_of_row_ne ha, mul_zero]
        conv_rhs => rw [hM, TensorProduct.tmul_sum]
        simp only [eMat, bilMat, invMat, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm (algebraMap ℚ K (M r s))]
    exact hleft.injective
  have hcomp : ∀ z, D.matrixRep K z = eMat ((D.matrixRepRat.toLinearMap.baseChange K) z) := fun z ↦
    by
      induction z using TensorProduct.inductionOn with
      | tmul c x => simp [eMat, bilMat]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  intro z₁ z₂ hz; rw [hcomp z₁, hcomp z₂] at hz
  exact Module.Flat.lTensor_preserves_injective_linearMap D.matrixRepRat.toLinearMap
    D.matrixRepRat_injective (heMat_inj hz)

/-- Over a characteristic-zero field `K`, the image of `D.matrixRep K` inside
`Matrix (Fin D.dim) (Fin D.dim) K`. -/
noncomputable def lieImage : LieSubalgebra K (Matrix (Fin D.dim) (Fin D.dim) K) :=
  (D.matrixRep K).range

/-- Over a characteristic-zero field `K`, `D.lieImage K` is isomorphic as a `K`-Lie algebra to
`K ⊗[ℚ] t.lieAlgebra ht`. -/
noncomputable def lieImageEquiv :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ D.lieImage K :=
  LieEquiv.ofInjective (D.matrixRep K) (D.matrixRep_injective K)

/-- `D.lieImage K` is a Killing (semisimple) Lie algebra over a characteristic-zero field `K`. -/
instance instIsKillingLieImage : LieAlgebra.IsKilling K (D.lieImage K) := by
  have : LieAlgebra.IsKilling K (K ⊗[ℚ] t.lieAlgebra ht) :=
    (t.lieAlgebraBaseChangeEquiv ht K).symm.isKilling
  exact (D.lieImageEquiv K).isKilling

/-- Over a characteristic-zero field `K`, every Chevalley root vector `1 ⊗ₜ e_γ` maps to a
nilpotent matrix under `D.matrixRep K`. -/
theorem isNilpotent_matrixRep_chevalleySystem (γ : Fin t.numRoots) :
    IsNilpotent (D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)) := by
  have hnil : IsNilpotent (D.matrixRepRat (t.chevalleySystem ht γ)) := by
    rw [D.matrixRepRat_apply]
    exact (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator γ).map
      (LinearMap.toMatrixAlgEquiv D.ratBasis).toRingHom
  obtain ⟨k, hk⟩ := hnil
  exact ⟨k, by rw [D.matrixRep_tmul, one_smul, ← RingHom.mapMatrix_apply, ← map_pow, hk, map_zero]⟩

/-- Over a characteristic-zero field `K`, every simple root generator maps to a nilpotent matrix
under `D.matrixRep K`. -/
theorem isNilpotent_matrixRep_rootGenerator (i : Fin t.rank ⊕ Fin t.rank) :
    IsNilpotent (D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator i)) := by
  rcases i with i | i
  · rw [LieAlgebra.Basis.rootGenerator_inl, ← t.chevalleySystem_simpleIndex ht i]
    exact D.isNilpotent_matrixRep_chevalleySystem K (t.simpleIndex ht i)
  · rw [LieAlgebra.Basis.rootGenerator_inr, ← t.chevalleySystem_reflectionPerm_simpleIndex ht i]
    exact D.isNilpotent_matrixRep_chevalleySystem K
      ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i))

/-- Over a characteristic-zero field `K`, the root subgroup matrix `D.rootSubgroupPoints γ K u`
is the nilpotent matrix exponential `exp(u • D.matrixRep K (1 ⊗ₜ e_γ))`. -/
theorem coe_rootSubgroupPoints_eq_expSMulHom (γ : Fin t.numRoots) (u : K) :
    (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u) : Matrix.GeneralLinearGroup (Fin D.dim) K) =
      TauCeti.expSMulHom K (D.isNilpotent_matrixRep_chevalleySystem K γ)
        (Multiplicative.ofAdd u) := by
  let E_op := D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))
  have hnil_op : IsNilpotent E_op :=
    isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator γ
  let hMγ := kostantForm_chevalleySystem_smul_mem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
  let X_rat : Matrix (Fin D.dim) (Fin D.dim) ℚ := D.matrixRepRat (t.chevalleySystem ht γ)
  let X_K : Matrix (Fin D.dim) (Fin D.dim) K := D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
  have hXK_eq : X_K = X_rat.map (algebraMap ℚ K) := by simp [X_K, X_rat]
  have hpow_map : ∀ n : ℕ, (X_rat.map (algebraMap ℚ K)) ^ n = (X_rat ^ n).map (algebraMap ℚ K) :=
    fun n ↦ by rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  let d := nilpotencyClass E_op
  have hpow_op : E_op ^ d = 0 := pow_nilpotencyClass hnil_op
  have hpow_rat : X_rat ^ d = 0 := by
    change ((LinearMap.toMatrixAlgEquiv D.ratBasis) E_op) ^ d = 0
    rw [← map_pow, hpow_op, map_zero]
  have hpow_K : (u • X_K) ^ d = 0 := by
    rw [smul_pow, hXK_eq, hpow_map, hpow_rat, Matrix.map_zero _ (map_zero _), smul_zero]
  apply Matrix.GeneralLinearGroup.ext; intro r s
  rw [TauCeti.coe_expSMulHom, toAdd_ofAdd, IsNilpotent.exp_eq_sum hpow_K, Matrix.sum_apply]
  -- Unfold the left-hand side via `kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup`.
  let q := (@AdditiveGroup.gaPointsMulEquiv ℤ Int.instCommSemiring K _
    (Ring.toIntAlgebra K)).symm (Multiplicative.ofAdd u)
  have hq_add : Multiplicative.toAdd
      ((@AdditiveGroup.gaPointsMulEquiv ℤ Int.instCommSemiring K _
        (Ring.toIntAlgebra K)) q) = u := by simp [q]
  have hmat := kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis γ K q
  have hLHS : ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd u) :
      Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s =
      (kostantRootSubgroupMatrix (t.chevalleySystem ht) (t.lieBasis ht).h D.representation
        D.lattice hMγ γ hnil_op D.basis q : Matrix (Fin D.dim) (Fin D.dim) K) r s := by
    rw [D.coe_rootSubgroupPoints, hmat]; simp [q]
  rw [hLHS, kostantRootSubgroupMatrix_apply, repr_kostantRootSubgroupPoints_baseChange]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hq_add, Matrix.smul_apply, smul_pow, Matrix.smul_apply, smul_eq_mul]
  let idp_k := integralDividedPower E_op D.lattice k
    (fun _ hv ↦ dividedPower_apply_mem_of_kostantForm_apply_mem
      (t.chevalleySystem ht) (t.lieBasis ht).h D.representation hMγ γ k hv)
  have hidp_mat : (LinearMap.toMatrix D.basis D.basis idp_k).map (Int.cast : ℤ → ℚ) =
      ((k.factorial : ℚ)⁻¹ • X_rat ^ k) := by
    rw [← D.toMatrix_ratBasis_eq_map_toMatrix_basis idp_k
      ((k.factorial : ℚ)⁻¹ • E_op ^ k) (fun m ↦ by
        rw [coe_integralDividedPower_apply, TauCeti.Associative.dividedPower_def,
          Module.End.smul_def, LinearMap.smul_apply])]
    change LinearMap.toMatrixAlgEquiv D.ratBasis ((k.factorial : ℚ)⁻¹ • E_op ^ k) = _
    rw [map_smul, map_pow]; rfl
  have hentry : ((D.basis.repr (idp_k (D.basis s)) r : ℤ) : ℚ) =
      ((k.factorial : ℚ)⁻¹ : ℚ) * (X_rat ^ k) r s := by
    have h1 := congrFun (congrFun hidp_mat r) s
    simpa only [Matrix.map_apply, LinearMap.toMatrix_apply, Matrix.smul_apply, smul_eq_mul] using h1
  have hentryK : ((D.basis.repr (idp_k (D.basis s)) r : ℤ) : K) =
      (algebraMap ℚ K (k.factorial : ℚ)⁻¹) * (X_K ^ k) r s := by
    have h2 := congrArg (algebraMap ℚ K) hentry
    rw [map_intCast, map_mul] at h2; rw [h2, hXK_eq, hpow_map, Matrix.map_apply]
  rw [zsmul_eq_mul, hentryK]
  have hrat_smul : ((k.factorial : ℚ)⁻¹ • (u ^ k * (X_K ^ k) r s)) =
      algebraMap ℚ K (k.factorial : ℚ)⁻¹ * (u ^ k * (X_K ^ k) r s) :=
    Algebra.smul_def _ _
  rw [hrat_smul]; ring

/-! ### Tangent Lie algebra `Lie(G_D/K) = ρ_K(g_t ⊗ K)` -/

/-- The tangent Lie subalgebra of `G_D/K` realized inside `Matrix (Fin D.dim) (Fin D.dim) K`. -/
noncomputable def tangentLieSubalgebra :
    LieSubalgebra K (Matrix (Fin D.dim) (Fin D.dim) K) :=
  ((D.coordIdeal K).lieSubalgebra (B := K)).map
    (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom

/-- Over a characteristic-zero field `K`, every simple root vector lies in
`D.tangentLieSubalgebra K`. -/
theorem matrixRep_rootGenerator_mem_tangentLieSubalgebra (i : Fin t.rank ⊕ Fin t.rank) :
    D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator i) ∈ D.tangentLieSubalgebra K := by
  rw [tangentLieSubalgebra, coordIdeal, LieSubalgebra.mem_map]
  let I := kostantToralBaseChangePresentationIdeal
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
    D.basis D.coordinateWeight K
  let f := kostantRootSubgroupToralBaseChangePresentationCoordinateMap
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
    D.basis D.coordinateWeight K i
  let d₀ : Derivation K (AdditiveGroup.coordinateHopfAlgebra K)
      (Bialgebra.CounitAlgebra K (AdditiveGroup.coordinateHopfAlgebra K) K) :=
    (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm 1
  let dQ : Derivation K (GeneralLinear.coordinateHopfAlgebra K D.dim ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim ⧸ I.toIdeal) K) :=
    derivationComp f.hom d₀
  let d : Derivation K (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim) K) :=
    HopfIdeal.quotientLieHom I dQ
  refine ⟨d, ?_, ?_⟩
  · dsimp only [d]; rw [← HopfIdeal.quotientLieEquiv_apply_coe (B := K) I dQ]
    exact (HopfIdeal.quotientLieEquiv (B := K) I dQ).property
  change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim d = _
  rw [GeneralLinear.tangentLieEquivMatrix_apply]
  have hd_eq : d = derivationComp
      (kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice i (D.isNilpotent_representation_rootGenerator i)
        D.basis K).hom
      d₀ := by
    have hcomp : f.hom.comp (Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal) =
        (kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap
          (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
          D.representation_mem_lattice i (D.isNilpotent_representation_rootGenerator i)
          D.basis K).hom := by
      dsimp only [f, I]; rw [← CommHopfAlgCat.hom_mkQuotient, ← CommHopfAlgCat.hom_comp]
      exact congrArg CommHopfAlgCat.Hom.hom
        (mkQuotient_comp_kostantRootSubgroupToralBaseChangePresentationCoordinateMap
          (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
          D.basis D.coordinateWeight K i)
    dsimp only [d, dQ]
    rw [HopfIdeal.quotientLieHom_apply, ← LinearMap.comp_apply, ← derivationComp_comp, hcomp]
  rw [hd_eq,
    tangentMatrix_derivationComp_kostantRootSubgroupGeneralLinearBaseChangeCoordinateMap]
  simp only [d₀, LinearEquiv.apply_symm_apply, one_smul, D.matrixRep_tmul,
    D.matrixRepRat_rootGenerator]
  ext r s; simp [Matrix.map_apply]

/-- Over a characteristic-zero field `K`, `D.lieImage K ≤ D.tangentLieSubalgebra K`. -/
theorem lieImage_le_tangentLieSubalgebra :
    D.lieImage K ≤ D.tangentLieSubalgebra K := by
  let ι₁ : t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin D.dim) (Fin D.dim) K :=
    { toFun := fun x ↦ D.matrixRep K (1 ⊗ₜ[ℚ] x)
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun q x ↦ by
        ext r s
        simp only [RingHom.id_apply, D.matrixRep_tmul, map_smul, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, one_mul, map_mul]
        rw [Algebra.smul_def]
      map_lie' := fun {x y} ↦ by
        have hbr : (1 : K) ⊗ₜ[ℚ] ⁅x, y⁆ = ⁅(1 : K) ⊗ₜ[ℚ] x, (1 : K) ⊗ₜ[ℚ] y⁆ := by
          rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
        rw [hbr, LieHom.map_lie] }
  let T_Q : LieSubalgebra ℚ (Matrix (Fin D.dim) (Fin D.dim) K) :=
    { toSubmodule := (D.tangentLieSubalgebra K).toSubmodule.restrictScalars ℚ
      lie_mem' := fun hx hy ↦ (D.tangentLieSubalgebra K).lie_mem hx hy }
  have hspan : LieSubalgebra.lieSpan ℚ (t.lieAlgebra ht)
      (Set.range (t.lieBasis ht).e ∪ Set.range (t.lieBasis ht).f) ≤
      T_Q.comap ι₁ := by
    rw [LieSubalgebra.lieSpan_le]
    rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).e i) ∈ D.tangentLieSubalgebra K
      rw [← LieAlgebra.Basis.rootGenerator_inl]
      exact D.matrixRep_rootGenerator_mem_tangentLieSubalgebra K (.inl i)
    · change D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).f i) ∈ D.tangentLieSubalgebra K
      rw [← LieAlgebra.Basis.rootGenerator_inr]
      exact D.matrixRep_rootGenerator_mem_tangentLieSubalgebra K (.inr i)
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact (D.tangentLieSubalgebra K).add_mem ha hb
  | tmul c x =>
    have h1 : D.matrixRep K (1 ⊗ₜ[ℚ] x) ∈ D.tangentLieSubalgebra K :=
      hspan (by rw [t.lieSpan_lieBasis_e_union_f_eq_top ht]; trivial)
    rw [show c ⊗ₜ[ℚ] x = c • ((1 : K) ⊗ₜ[ℚ] x) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
    exact (D.tangentLieSubalgebra K).smul_mem c h1

/-- **Main tangent-space theorem**: over an algebraically closed field `K` of characteristic zero,
the tangent Lie algebra of `G_D/K` inside `Matrix (Fin D.dim) (Fin D.dim) K` equals the image
`D.lieImage K` of `K ⊗[ℚ] t.lieAlgebra ht`. -/
theorem tangentLieSubalgebra_eq_lieImage [IsAlgClosed K] :
    D.tangentLieSubalgebra K = D.lieImage K := by
  refine le_antisymm ?_ (D.lieImage_le_tangentLieSubalgebra K)
  let H := GeneralLinear.coordinateHopfAlgebra K D.dim
  let toEnd : Matrix (Fin D.dim) (Fin D.dim) K ≃ₗ⁅K⁆ Module.End K (Fin D.dim → K) :=
    (Matrix.toLinAlgEquiv (Pi.basisFun K (Fin D.dim))).toLieEquiv
  have htoEnd_apply : ∀ (A : Matrix (Fin D.dim) (Fin D.dim) K) (v : Fin D.dim → K),
      toEnd A v = A *ᵥ v := fun A v ↦ by
    change Matrix.toLin (Pi.basisFun K (Fin D.dim)) (Pi.basisFun K (Fin D.dim)) A v = A *ᵥ v
    ext j; simp [Matrix.toLin_apply, Finset.sum_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
  let L : LieSubalgebra K (Module.End K (Fin D.dim → K)) := (D.lieImage K).map toEnd.toLieHom
  have hL_equiv : D.lieImage K ≃ₗ⁅K⁆ L := toEnd.ofSubalgebras (D.lieImage K) L rfl
  have : LieAlgebra.IsKilling K L := hL_equiv.isKilling
  -- Helper: any Hopf ideal `I` of `O(GL_n/K)` whose Lie algebra contains all simple root matrices
  -- is contained in `D.coordIdeal K`.
  have hIdeal_le : ∀ I : HopfIdeal K H,
      (∀ i : Fin t.rank ⊕ Fin t.rank,
        D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator i) ∈
          (I.lieSubalgebra (B := K)).map
            (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom) →
      I ≤ D.coordIdeal K := by
    intro I hI
    apply hopfIdeal_le_of_points_le; rw [D.hopfIdealPointsSubgroup_coordIdeal K]
    have htop := D.closure_simpleRootSubgroupPoints_eq_top K
    intro g hg
    let g' : D.points K := ⟨g, hg⟩
    have hg'_mem : g' ∈ Subgroup.closure (⋃ i : Fin t.rank,
        Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
          Set.range (D.rootSubgroupPoints
            ((t.simplyConnectedRootDatum ht).reflectionPerm
              (t.simpleIndex ht i) (t.simpleIndex ht i)) K)) := by
      rw [htop]; trivial
    have hmap : (D.points K).subtype g' ∈
        Subgroup.map (D.points K).subtype (Subgroup.closure _) :=
      Subgroup.mem_map_of_mem _ hg'_mem
    rw [MonoidHom.map_closure] at hmap
    have hexp : ∀ (γ : Fin t.numRoots)
        (hγ : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈
          (I.lieSubalgebra (B := K)).map
            (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom)
        (u : Multiplicative K),
        (D.rootSubgroupPoints γ K u : Matrix.GeneralLinearGroup (Fin D.dim) K) ∈
          GeneralLinear.hopfIdealPointsSubgroup D.dim I K := by
      intro γ hγ u
      rw [show u = Multiplicative.ofAdd (Multiplicative.toAdd u) from (ofAdd_toAdd u).symm,
        D.coe_rootSubgroupPoints_eq_expSMulHom K]
      have hmem := GeneralLinear.expSMulHom_mem_hopfIdealPointsSubgroup D.dim I
        (D.isNilpotent_matrixRep_chevalleySystem K γ) hγ (A := K) (Multiplicative.toAdd u)
      convert hmem using 1
      apply Matrix.GeneralLinearGroup.ext; intro r s
      rw [TauCeti.coe_expSMulHom, TauCeti.coe_expSMulHom]; congr 2
    have hle : Subgroup.closure ((D.points K).subtype ''
        ⋃ i : Fin t.rank,
          Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
            Set.range (D.rootSubgroupPoints
              ((t.simplyConnectedRootDatum ht).reflectionPerm
                (t.simpleIndex ht i) (t.simpleIndex ht i)) K)) ≤
        GeneralLinear.hopfIdealPointsSubgroup D.dim I K := by
      rw [Subgroup.closure_le]
      rintro _ ⟨_, hx, rfl⟩
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨i, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
      · exact hexp _ (by rw [t.chevalleySystem_simpleIndex ht i,
          ← LieAlgebra.Basis.rootGenerator_inl]; exact hI (.inl i)) u
      · exact hexp _ (by rw [t.chevalleySystem_reflectionPerm_simpleIndex ht i,
          ← LieAlgebra.Basis.rootGenerator_inr]; exact hI (.inr i)) u
    exact hle hmap
  -- Step 1 (`hnorm`): `D.coordIdeal K` contains the stabilizer of `D.lieImage K` in the adjoint
  -- comodule of `GL_n`.
  have hnorm_all : ∀ d ∈ (D.coordIdeal K).lieSubalgebra (B := K),
      ∀ Z ∈ D.lieImage K, ⁅GeneralLinear.tangentMatrix D.dim d, Z⁆ ∈ D.lieImage K := by
    let : Comodule K H (Module.Dual K (Bialgebra.CotangentSpace K H)) :=
      Derivation.adjointComodule (R := K) (H := H)
    let eAd : Module.Dual K (Bialgebra.CotangentSpace K H) ≃ₗ⁅K⁆
        Matrix (Fin D.dim) (Fin D.dim) K :=
      (Derivation.cotangentDualLieEquiv (R := K) (H := H)).trans
        (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim)
    let W_ad : Submodule K (Module.Dual K (Bialgebra.CotangentSpace K H)) :=
      (D.lieImage K).toSubmodule.comap eAd.toLinearMap
    have hWad_le : W_ad.stabilizerHopfIdeal H ≤ D.coordIdeal K := by
      apply hIdeal_le; intro i
      let E := D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator i)
      let dE := (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).symm E
      refine ⟨dE, ?_,
        (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).apply_symm_apply E⟩
      change dE ∈ (W_ad.stabilizerHopfIdeal H).lieSubalgebra (B := K)
      rw [Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff]
      intro w hw; rw [Derivation.differential_adjointComodule]
      change eAd ⁅(Derivation.cotangentDualLieEquiv (R := K) (H := H)).symm dE, w⁆ ∈ D.lieImage K
      rw [LieEquiv.map_lie]
      have hdE : eAd ((Derivation.cotangentDualLieEquiv (R := K) (H := H)).symm dE) = E := by
        simp [eAd, dE]
      rw [hdE]; exact (D.lieImage K).lie_mem ⟨1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator i, rfl⟩ hw
    intro d hd Z hZ
    have hd_stab : d ∈ (W_ad.stabilizerHopfIdeal H).lieSubalgebra (B := K) :=
      (HopfIdeal.mem_lieSubalgebra_iff _ _).mpr fun x hx ↦
        (HopfIdeal.mem_lieSubalgebra_iff _ _).mp hd x (hWad_le hx)
    rw [Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff] at hd_stab
    have hw : eAd.symm Z ∈ W_ad := by change eAd (eAd.symm Z) ∈ D.lieImage K; simpa using hZ
    have hact := hd_stab (eAd.symm Z) hw
    rw [Derivation.differential_adjointComodule] at hact
    have hact' : eAd ⁅(Derivation.cotangentDualLieEquiv (R := K) (H := H)).symm d, eAd.symm Z⁆ ∈
        D.lieImage K := hact
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply] at hact'
    have hde : eAd ((Derivation.cotangentDualLieEquiv (R := K) (H := H)).symm d) =
        GeneralLinear.tangentMatrix D.dim d := by
      simp only [eAd, LieEquiv.trans_apply, LieEquiv.apply_symm_apply]
      exact GeneralLinear.tangentLieEquivMatrix_apply D.dim d
    rwa [hde] at hact'
  -- Step 2 (`hinv`): every `L`-submodule `W` has `W.stabilizerHopfIdeal H ≤ D.coordIdeal K`.
  let : Comodule K H (Fin D.dim → K) := GeneralLinear.standardComodule K D.dim
  have hW_stab_le : ∀ W : LieSubmodule K L (Fin D.dim → K),
      W.toSubmodule.stabilizerHopfIdeal H ≤ D.coordIdeal K := by
    intro W; apply hIdeal_le; intro i
    let E := D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator i)
    let dE := (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).symm E
    refine ⟨dE, ?_,
      (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).apply_symm_apply E⟩
    change dE ∈ (W.toSubmodule.stabilizerHopfIdeal H).lieSubalgebra (B := K)
    rw [Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff]
    intro w hw; rw [differential_standardComodule_apply]
    have hE_eq : GeneralLinear.tangentMatrix D.dim dE = E := by
      simpa only [← GeneralLinear.tangentLieEquivMatrix_apply] using
        (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).apply_symm_apply E
    rw [hE_eq]
    have hE_L : toEnd E ∈ L := ⟨E, ⟨1 ⊗ₜ[ℚ] (t.lieBasis ht).rootGenerator i, rfl⟩, rfl⟩
    have hmem := W.lie_mem (x := ⟨toEnd E, hE_L⟩) hw
    change toEnd E w ∈ W at hmem; rwa [htoEnd_apply] at hmem
  -- Now prove every `X ∈ D.tangentLieSubalgebra K` belongs to `D.lieImage K`.
  intro X hX; rw [tangentLieSubalgebra, LieSubalgebra.mem_map] at hX
  rcases hX with ⟨d, hd, rfl⟩
  change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim d ∈ D.lieImage K
  rw [GeneralLinear.tangentLieEquivMatrix_apply]
  set M := GeneralLinear.tangentMatrix D.dim d
  suffices htoEnd : toEnd M ∈ L by
    rcases htoEnd with ⟨M', hM', hMM'⟩; exact (toEnd.injective hMM') ▸ hM'
  have hnorm_L : ∀ z ∈ L, ⁅toEnd M, z⁆ ∈ L := by
    rintro _ ⟨Z, hZ, rfl⟩; change ⁅toEnd M, toEnd Z⁆ ∈ L; rw [← LieEquiv.map_lie]
    exact ⟨⁅M, Z⁆, hnorm_all d hd Z hZ, rfl⟩
  have hinv_L : ∀ W : LieSubmodule K L (Fin D.dim → K), ∀ w ∈ W, (toEnd M) w ∈ W := by
    intro W w hw
    have hd_stab : d ∈ (W.toSubmodule.stabilizerHopfIdeal H).lieSubalgebra (B := K) :=
      (HopfIdeal.mem_lieSubalgebra_iff _ _).mpr fun x hx ↦
        (HopfIdeal.mem_lieSubalgebra_iff _ _).mp hd x (hW_stab_le W hx)
    rw [Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff] at hd_stab
    have h1 := hd_stab w hw; rw [differential_standardComodule_apply] at h1
    rwa [htoEnd_apply]
  refine L.mem_of_forall_lie_mem (toEnd M) hnorm_L hinv_L ?_
  -- Step 3 (`htr`): trace of `(toEnd M)|_W` vanishes for every `L`-submodule `W`.
  intro W
  let q_hom : H →ₐc[K] D.coordRing K :=
    Bialgebra.Quotient.mkBialgHom (R := K) (D.coordIdeal K).toIdeal
  let : Comodule K (D.coordRing K) (Fin D.dim → K) :=
    GeneralLinear.corestrictStandardComodule K D.dim q_hom
  have hW_sub : ∀ ⦃v : Fin D.dim → K⦄, v ∈ W.toSubmodule →
      Comodule.coact (R := K) (C := D.coordRing K) (M := Fin D.dim → K) v ∈
        LinearMap.range (TensorProduct.map W.toSubmodule.subtype
          (LinearMap.id : D.coordRing K →ₗ[K] D.coordRing K)) := by
    intro v hv; rw [W.toSubmodule.coact_mem_range_iff_forall_matrixCoefficient_eq_zero]; intro ψ
    have hcoeff : Comodule.matrixCoefficient (R := K) (C := D.coordRing K)
        (ψ ∘ₗ W.toSubmodule.mkQ) v =
        q_hom (Comodule.matrixCoefficient (R := K) (C := H) (ψ ∘ₗ W.toSubmodule.mkQ) v) := by
      rw [Comodule.matrixCoefficient_def, Comodule.matrixCoefficient_def,
        Comodule.corestrict_coact_apply]
      induction (Comodule.coact (R := K) (C := H) v) using TensorProduct.inductionOn with
      | tmul u h =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, map_smul]
        rfl
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]
    rw [hcoeff]
    have hmem : Comodule.matrixCoefficient (R := K) (C := H) (ψ ∘ₗ W.toSubmodule.mkQ) v ∈
        (D.coordIdeal K).toIdeal :=
      hW_stab_le W (Submodule.matrixCoefficient_mem_stabilizerHopfIdeal (H := H) W.toSubmodule ψ hv)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let N_sub : Subcomodule K (D.coordRing K) (Fin D.dim → K) := ⟨W.toSubmodule, hW_sub⟩
  let m := Module.finrank K N_sub
  let bW : Module.Basis (Fin m) K N_sub := Module.finBasis K N_sub
  let φ_W : GeneralLinear.coordinateHopfAlgebra K m →ₐc[K] D.coordRing K :=
    Comodule.coordinateBialgHom (H := D.coordRing K) bW
  let det_W : D.coordRing K := φ_W (GeneralLinear.determinantGroupLike K m)
  -- Show `det_W = 1` in `D.coordRing K` by point separation on `D.points K`.
  have hdet_one : det_W = 1 := by
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K); intro p; rw [map_one]
    let χ : D.points K →* Kˣ :=
      Matrix.GeneralLinearGroup.det.comp
        ((GeneralLinear.pointsMulEquiv m).toMonoidHom.comp
          ((BialgHom.mapDomain φ_W).comp (D.coordPointsEquiv K).symm.toMonoidHom))
    have hχ_eq : ∀ q : D.coordRing K →ₐ[K] K,
        (χ (D.coordPointsEquiv K (toConv q)) : K) = q det_W := fun q ↦ by
      simp only [χ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
        Matrix.GeneralLinearGroup.val_det_apply, GeneralLinear.pointsMulEquiv_apply,
        ← GeneralLinear.point_apply_determinantGroupLike, BialgHom.mapDomain_apply_apply, det_W]
    suffices hχ_trivial : χ = 1 by rw [← hχ_eq p, hχ_trivial]; rfl
    ext g
    have htop := D.closure_simpleRootSubgroupPoints_eq_top K
    have hg_mem : g ∈ Subgroup.closure (⋃ i : Fin t.rank,
        Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
          Set.range (D.rootSubgroupPoints
            ((t.simplyConnectedRootDatum ht).reflectionPerm
              (t.simpleIndex ht i) (t.simpleIndex ht i)) K)) := by
      rw [htop]; trivial
    have hker : Subgroup.closure (⋃ i : Fin t.rank,
        Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
          Set.range (D.rootSubgroupPoints
            ((t.simplyConnectedRootDatum ht).reflectionPerm
              (t.simpleIndex ht i) (t.simpleIndex ht i)) K)) ≤ χ.ker := by
      rw [Subgroup.closure_le]
      rintro g₀ hg₀; rw [SetLike.mem_coe, MonoidHom.mem_ker]
      let G₀ : Matrix (Fin D.dim) (Fin D.dim) K :=
        ((g₀ : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
      have hnil_root : ∀ (γ : Fin t.numRoots) (u : Multiplicative K),
          IsNilpotent (((D.rootSubgroupPoints γ K u :
            Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) - 1) := by
        intro γ u
        rw [show u = Multiplicative.ofAdd (Multiplicative.toAdd u) from (ofAdd_toAdd u).symm,
          D.coe_rootSubgroupPoints_eq_expSMulHom K, TauCeti.coe_expSMulHom, toAdd_ofAdd]
        exact IsNilpotent.isNilpotent_exp_sub_one
          ((D.isNilpotent_matrixRep_chevalleySystem K γ).smul _)
      have hnil_g₀ : IsNilpotent (G₀ - 1) := by
        rw [Set.mem_iUnion] at hg₀
        rcases hg₀ with ⟨i, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩ <;> exact hnil_root _ u
      apply Units.ext
      simp only [χ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Units.val_one,
        Matrix.GeneralLinearGroup.val_det_apply]
      let q₀ := (D.coordPointsEquiv K).symm g₀
      let C : Matrix (Fin m) (Fin m) K :=
        (GeneralLinear.pointsMulEquiv m (BialgHom.mapDomain φ_W q₀) : Matrix (Fin m) (Fin m) K)
      have hC_act : ∀ j : Fin m,
          G₀ *ᵥ (bW j : Fin D.dim → K) = ∑ i : Fin m, C i j • (bW i : Fin D.dim → K) := by
        intro j
        have hbase : Comodule.basePointsRepresentation (H := D.coordRing K) N_sub q₀ (bW j) =
            ∑ i : Fin m, C i j • bW i := by
          have hC_eq : C = (Comodule.coefficientMatrix (C := D.coordRing K) bW).map q₀.ofConv := by
            simpa only [C, φ_W, BialgHom.mapDomain_apply] using
              AlgHom.pointsMulEquiv_comp_coordinateBialgHom q₀.ofConv bW
          rw [← bW.sum_repr
            (Comodule.basePointsRepresentation (H := D.coordRing K) N_sub q₀ (bW j))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
          rw [hC_eq, Matrix.map_apply, Comodule.coefficientMatrix_apply,
            Comodule.matrixCoefficient_def, Comodule.basePointsRepresentation_apply,
            Comodule.endOfPoint_tmul, one_smul]
          induction (Comodule.coact (R := K) (C := D.coordRing K) (bW j))
            using TensorProduct.inductionOn with
          | tmul v c => simp [map_smul, mul_comm]
          | add a b ha hb => simp only [map_add, FunLike.coe_add, Pi.add_apply, ha, hb]
        have hval := congrArg (fun x : N_sub ↦ (x : Fin D.dim → K)) hbase
        have hsum_coe : ((∑ i : Fin m, C i j • bW i : N_sub) : Fin D.dim → K) =
            ∑ i : Fin m, C i j • (bW i : Fin D.dim → K) := by
          simpa only [Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply, map_smul] using
            (map_sum N_sub.subtype.toLinearMap (fun i : Fin m ↦ C i j • bW i) Finset.univ)
        rw [hsum_coe, N_sub.coe_basePointsRepresentation q₀ (bW j),
          Comodule.basePointsRepresentation_corestrict q_hom q₀,
          GeneralLinear.basePointsRepresentation_eq_mulVec] at hval
        have hpt_g₀ : GeneralLinear.pointToGeneralLinear D.dim (BialgHom.mapDomain q_hom q₀) =
            (g₀ : Matrix.GeneralLinearGroup (Fin D.dim) K) := by
          rw [← GeneralLinear.pointsMulEquiv_apply]
          have h1 := D.coe_coordPointsEquiv_apply K q₀
          simp only [q₀, MulEquiv.apply_symm_apply] at h1; exact h1.symm
        rwa [hpt_g₀] at hval
      have hC_nil : IsNilpotent (C - 1) := by
        obtain ⟨k, hk⟩ := hnil_g₀; refine ⟨k, ?_⟩
        have hpow_act : ∀ n : ℕ, ∀ j : Fin m,
            ((G₀ - 1) ^ n) *ᵥ (bW j : Fin D.dim → K) =
              ∑ i : Fin m, ((C - 1) ^ n) i j • (bW i : Fin D.dim → K) := fun n ↦ by
          induction n with
          | zero => intro j; simp [Matrix.one_apply]
          | succ n ih =>
            intro j; rw [pow_succ', ← Matrix.mulVec_mulVec, ih j, Matrix.mulVec_sum]
            have hstep : ∀ i : Fin m,
                (G₀ - 1) *ᵥ (bW i : Fin D.dim → K) =
                  ∑ l : Fin m, (C - 1) l i • (bW l : Fin D.dim → K) := fun i ↦ by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, hC_act i]
              simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply,
                ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            calc
              ∑ i : Fin m, (G₀ - 1) *ᵥ (((C - 1) ^ n) i j • (bW i : Fin D.dim → K))
                  = ∑ i : Fin m, ((C - 1) ^ n) i j •
                      (∑ l : Fin m, (C - 1) l i • (bW l : Fin D.dim → K)) :=
                    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hstep i]
              _ = ∑ l : Fin m, (∑ i : Fin m, (C - 1) l i * ((C - 1) ^ n) i j) •
                      (bW l : Fin D.dim → K) := by
                    simp_rw [Finset.smul_sum, smul_smul, mul_comm (((C - 1) ^ n) _ j)]
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_smul]
              _ = ∑ l : Fin m, ((C - 1) ^ (n + 1)) l j • (bW l : Fin D.dim → K) :=
                    Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ', Matrix.mul_apply]
        ext i j
        have h0 := hpow_act k j; rw [hk, Matrix.zero_mulVec] at h0
        have h0_sub : (∑ l : Fin m, ((C - 1) ^ k) l j • bW l : N_sub) = 0 := by
          apply Subtype.ext
          have hsum_coe : ((∑ l : Fin m, ((C - 1) ^ k) l j • bW l : N_sub) : Fin D.dim → K) =
              ∑ l : Fin m, ((C - 1) ^ k) l j • (bW l : Fin D.dim → K) := by
            simpa only [Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply, map_smul] using
              (map_sum N_sub.subtype.toLinearMap (fun l : Fin m ↦ ((C - 1) ^ k) l j • bW l)
                Finset.univ)
          rw [hsum_coe, ← h0]; rfl
        simpa using (Fintype.linearIndependent_iff.mp bW.linearIndependent)
          (fun l ↦ ((C - 1) ^ k) l j) h0_sub i
      change C.det = 1
      rw [show C = 1 + (C - 1) by abel]; exact det_one_add_of_isNilpotent hC_nil
    exact congrArg Units.val (hker hg_mem)
  -- Differentiate `det_W = 1` along `dQ := (quotientLieEquiv (D.coordIdeal K)).symm ⟨d, hd⟩`.
  let dQ : Derivation K (D.coordRing K) (Bialgebra.CounitAlgebra K (D.coordRing K) K) :=
    (HopfIdeal.quotientLieEquiv (B := K) (D.coordIdeal K)).symm ⟨d, hd⟩
  have hdQ_comp : HopfIdeal.quotientLieHom (D.coordIdeal K) dQ = d := by
    rw [← HopfIdeal.quotientLieEquiv_apply_coe]
    exact congrArg Subtype.val
      ((HopfIdeal.quotientLieEquiv (B := K) (D.coordIdeal K)).apply_symm_apply ⟨d, hd⟩)
  have htr_zero : Matrix.trace (GeneralLinear.tangentMatrix m (derivationComp φ_W dQ)) = 0 := by
    rw [GeneralLinear.trace_tangentMatrix]
    have hval : (Bialgebra.CounitAlgebra.algEquivSelf K
        (GeneralLinear.coordinateHopfAlgebra K m) K)
        ((derivationComp φ_W dQ) (GeneralLinear.determinantGroupLike K m :
          GeneralLinear.coordinateHopfAlgebra K m)) = 0 := by
      rw [algEquivSelf_derivationComp_apply]
      change (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K) (dQ det_W) = 0
      rw [hdet_one, Derivation.map_one_eq_zero, map_zero]
    simpa only [Bialgebra.CounitAlgebra.algEquivSelf_apply] using hval
  have hmat_eq : GeneralLinear.tangentMatrix m (derivationComp φ_W dQ) =
      LinearMap.toMatrix bW bW ((toEnd M).restrict (hinv_L W)) := by
    ext i j
    rw [GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply,
      BialgHom.coe_toAlgHom, Comodule.coordinateBialgHom_X, Comodule.coefficientMatrix_apply,
      dQ.apply_matrixCoefficient, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
    congr 2; apply Subtype.ext
    have hdiff : ((Comodule.differential (R := K) (H := D.coordRing K) dQ (bW j) : N_sub) :
        Fin D.dim → K) =
        Comodule.differential (R := K) (H := D.coordRing K) dQ (bW j : Fin D.dim → K) := by
      simpa only [Subcomodule.subtype_apply] using N_sub.subtype.map_differential dQ (bW j)
    have hq_dQ : derivationComp q_hom dQ = d :=
      (HopfIdeal.quotientLieHom_apply (D.coordIdeal K) dQ).symm.trans hdQ_comp
    rw [hdiff, Comodule.differential_corestrict (M := Fin D.dim → K) q_hom dQ,
      hq_dQ, differential_standardComodule_apply]
    exact (htoEnd_apply M (bW j)).symm
  change LinearMap.trace K ↥N_sub ((toEnd M).restrict (hinv_L W)) = 0
  rw [LinearMap.trace_eq_matrix_trace K bW, ← hmat_eq, htr_zero]

end MatrixRep

end TauCeti.DynkinType.ChevalleyDatum
