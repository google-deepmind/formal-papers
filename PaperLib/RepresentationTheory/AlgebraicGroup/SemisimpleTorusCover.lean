module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed

import PaperLib.RepresentationTheory.AlgebraicGroup.BorelCovering
import PaperLib.RepresentationTheory.AlgebraicGroup.RankZeroUnipotent
import PaperLib.RepresentationTheory.AlgebraicGroup.SolvableTorusCover
import Mathlib.Algebra.AffineMonoid.UniqueSums
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Faithful
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Semisimple Elements Lie in Tori

This module proves Milne's theorem that in a smooth connected affine algebraic group over an
algebraically closed field, every semisimple rational point lies in a torus, together with
base-case and sharpness results under standard Lean axioms:

* `AlgebraicGroup.exists_torus_quotientPointsSubgroup_mem_of_isSemisimplePoint`: every semisimple
  `k`-point of a smooth connected finite-type affine group scheme over an algebraically closed
  field `k` belongs to the `k`-points subgroup of a torus closed subgroup (Milne, *Algebraic
  Groups*, 2017, Corollary 17.36).
* `AlgebraicGroup.splitTorusCommHopfAlgProperty_generalLinear_one`,
  `AlgebraicGroup.torusCommHopfAlgProperty_generalLinear_one`,
  `AlgebraicGroup.torusCommHopfAlgProperty_quotient_bot_generalLinear_one`,
  `AlgebraicGroup.exists_torus_quotientPointsSubgroup_mem_generalLinear_one`: the rank-one general
  linear group `GL₁` is itself a split torus (hence a torus), so every `k`-point of `GL₁`
  unconditionally lies in the torus subgroup cut out by the zero Hopf ideal `⊥`.
* `AlgebraicGroup.mu2FiniteTypeHopfAlg`, `AlgebraicGroup.mu2NegOnePoint`,
  `AlgebraicGroup.smoothCommHopfAlgProperty_mu2`,
  `AlgebraicGroup.not_connectedSpace_primeSpectrum_mu2`,
  `AlgebraicGroup.isSemisimplePoint_mu2NegOnePoint`,
  `AlgebraicGroup.not_exists_torus_quotientPointsSubgroup_mem_mu2NegOnePoint`: over an
  algebraically closed field of characteristic zero, `μ₂` is smooth and its point `-1` is
  semisimple, yet `μ₂` is disconnected and `-1` lies in no torus closed subgroup of `μ₂`
  (showing that the connectedness hypothesis in Milne's theorem cannot be dropped).

## Main declarations

* `AlgebraicGroup.exists_torus_quotientPointsSubgroup_mem_of_isSemisimplePoint`: Milne's
  torus-covering theorem for semisimple points.
* `AlgebraicGroup.splitTorusCommHopfAlgProperty_generalLinear_one`,
  `AlgebraicGroup.torusCommHopfAlgProperty_generalLinear_one`,
  `AlgebraicGroup.torusCommHopfAlgProperty_quotient_bot_generalLinear_one`,
  `AlgebraicGroup.exists_torus_quotientPointsSubgroup_mem_generalLinear_one`: rank-one `GL₁`
  base case.
* `AlgebraicGroup.mu2FiniteTypeHopfAlg`, `AlgebraicGroup.mu2NegOnePoint`,
  `AlgebraicGroup.smoothCommHopfAlgProperty_mu2`,
  `AlgebraicGroup.not_connectedSpace_primeSpectrum_mu2`,
  `AlgebraicGroup.isSemisimplePoint_mu2NegOnePoint`,
  `AlgebraicGroup.not_exists_torus_quotientPointsSubgroup_mem_mu2NegOnePoint`: `μ₂` sharpness
  counterexample.

## References

* Ruyong Feng, *Inverse problem in difference Galois theory*, arXiv:2611.11397 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory WithConv

namespace AlgebraicGroup

universe u

/-! ## 1. Milne's Torus-Covering Theorem for Semisimple Points -/

private theorem isSemisimplePoint_of_mapDomain_surjective
    {k : Type u} [Field k] [PerfectField k]
    {H K : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommRing K] [HopfAlgebra k K]
    (φ : H →ₐc[k] K) (hφ : Function.Surjective φ)
    {g : WithConv (K →ₐ[k] k)}
    (hg : TauCeti.HopfAlgebra.IsSemisimplePoint (BialgHom.mapDomain φ g)) :
    TauCeti.HopfAlgebra.IsSemisimplePoint g := by
  obtain ⟨M, hM⟩ := TauCeti.Comodule.exists_isFaithful (k := k) (H := H)
  let _ : TauCeti.Comodule k K M := TauCeti.Comodule.Corestrict φ.toCoalgHom
  have hMK : TauCeti.Comodule.IsFaithful (k := k) (H := K) (V := M) :=
    TauCeti.Comodule.isFaithful_corestrict_of_surjective φ hφ hM
  let MK : TauCeti.FGComoduleCat.{u, u, u} k K := TauCeti.FGComoduleCat.of M
  rw [TauCeti.HopfAlgebra.isSemisimplePoint_iff_isSemisimple_pointsAction_of_isFaithful MK hMK]
  have hact :
      TauCeti.Comodule.pointsAction MK g =
        TauCeti.Comodule.pointsAction M (BialgHom.mapDomain φ g) :=
    TauCeti.Comodule.pointsAction_corestrict (V := M) φ g
  rw [hact]
  exact (TauCeti.HopfAlgebra.isSemisimplePoint_def _).mp hg M

/-- **Milne, *Algebraic Groups* (2017), Corollary 17.36.** Every semisimple rational point of a
smooth connected finite-type affine algebraic group over an algebraically closed field lies in a
torus closed subgroup. -/
theorem exists_torus_quotientPointsSubgroup_mem_of_isSemisimplePoint
    {k : Type u} [Field k] [IsAlgClosed k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : TauCeti.smoothCommHopfAlgProperty k H.obj)
    (hconn : ConnectedSpace (PrimeSpectrum H))
    (g : WithConv (H →ₐ[k] k))
    (hg : TauCeti.HopfAlgebra.IsSemisimplePoint g) :
    ∃ I : TauCeti.HopfIdeal k H.obj,
      TauCeti.torusCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient H I) ∧
        g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) := by
  obtain ⟨r, π, hπ, B, _, hB, hBC⟩ :=
    exists_isBorelOverAlgClosed_le_centralizer_identityComponent H hsmooth
  obtain ⟨x, hxB⟩ :=
    exists_conjugate_mem_isBorelOverAlgClosed_of_le_centralizer H hsmooth hconn π hπ B hB hBC g
  let HB := TauCeti.FiniteTypeCommHopfAlgCat.quotient H B
  have hBcand : TauCeti.HopfIdeal.IsBorelCandidate k H B :=
    ((TauCeti.HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop
  have hBsmooth : TauCeti.smoothCommHopfAlgProperty k HB.obj := hBcand.smooth
  have hBconn : ConnectedSpace (PrimeSpectrum HB) :=
    hBcand.geometricallyConnected.connectedSpace
  have hBsolv : Group.IsSolvable (WithConv (HB →ₐ[k] k)) := by
    have hgeom : Group.IsSolvable (WithConv (HB →ₐ[k] AlgebraicClosure k)) :=
      (TauCeti.geometricallySolvablePointsCommHopfAlgProperty_iff _ _).mp
        hBcand.geometricallySolvable
    exact Group.isSolvable_of_isSolvable_injective
      (AlgHom.mapValue_injective (φ := Algebra.ofId k (AlgebraicClosure k))
        (FaithfulSMul.algebraMap_injective k (AlgebraicClosure k)))
  have hg'_mem : ∀ a ∈ B, (x⁻¹ * g * x).ofConv a = 0 :=
    (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj B (CommAlgCat.of k k)
      (x⁻¹ * g * x)).mp hxB
  let gB : WithConv (HB →ₐ[k] k) :=
    TauCeti.CommHopfAlgCat.liftQuotientPoint H.obj B (CommAlgCat.of k k) (x⁻¹ * g * x) hg'_mem
  have hgB_map :
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom B.toIdeal) gB = x⁻¹ * g * x := by
    apply WithConv.ofConv_injective
    ext a
    have hlift := TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint
      H.obj B (CommAlgCat.of k k) (x⁻¹ * g * x) hg'_mem
    have ha := congrArg (fun u : WithConv (H.obj.X →ₐ[k] k) ↦ u.ofConv a) hlift
    rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply] at ha
    have hmk : (Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal) a =
        Ideal.Quotient.mk B.toIdeal a := Bialgebra.Quotient.mkBialgHom_apply B.toIdeal a
    simpa [BialgHom.mapDomain_apply, gB, hmk] using ha
  have hg'_ss : TauCeti.HopfAlgebra.IsSemisimplePoint (x⁻¹ * g * x) := by
    have h := (TauCeti.HopfAlgebra.isSemisimplePoint_conj_iff g x⁻¹).mpr hg
    simpa [inv_inv] using h
  have hgB_ss : TauCeti.HopfAlgebra.IsSemisimplePoint gB :=
    isSemisimplePoint_of_mapDomain_surjective (Bialgebra.Quotient.mkBialgHom B.toIdeal)
      (Bialgebra.Quotient.mkBialgHom_surjective B.toIdeal) (hgB_map.symm ▸ hg'_ss)
  obtain ⟨J, hJtorus, hgB_J⟩ :=
    exists_torus_quotientPointsSubgroup_mem_of_isSolvable HB hBsmooth hBconn hBsolv gB hgB_ss
  let mkB := Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal
  have hmkB_surj : Function.Surjective mkB := Bialgebra.Quotient.mkBialgHom_surjective B.toIdeal
  let I₀ : TauCeti.HopfIdeal k H.obj := J.comapOfSurjective mkB hmkB_surj
  have hI₀_torus :
      TauCeti.torusCommHopfAlgProperty k (TauCeti.FiniteTypeCommHopfAlgCat.quotient H I₀) := by
    let eObj := CommHopfAlgCat.Hom.quotientIsoOfSurjective
      (CommHopfAlgCat.mkQuotient H.obj B) hmkB_surj J
    let eFT : TauCeti.FiniteTypeCommHopfAlgCat.quotient H I₀ ≅
        TauCeti.FiniteTypeCommHopfAlgCat.quotient HB J :=
      ObjectProperty.isoMk _ eObj
    exact (TauCeti.torusCommHopfAlgProperty k).prop_of_iso eFT.symm hJtorus
  have hg'_I₀ :
      x⁻¹ * g * x ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H.obj I₀ (CommAlgCat.of k k) := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro a ha
    have haJ : mkB a ∈ J := TauCeti.HopfIdeal.mem_comapOfSurjective.mp ha
    have h := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff HB.obj J
      (CommAlgCat.of k k) gB).mp hgB_J (mkB a) haJ
    have hmap : (x⁻¹ * g * x).ofConv a = gB.ofConv (mkB a) := by
      rw [← hgB_map, BialgHom.mapDomain_apply]
      rfl
    rw [hmap, h]
  refine ⟨I₀.conjugate x, ?_, ?_⟩
  · let eConj : (H.obj.X ⧸ (I₀.conjugate x).toIdeal) ≃ₐc[k] (H.obj.X ⧸ I₀.toIdeal) :=
      I₀.quotientConjugationEquiv (I₀.conjugate x) x rfl
    let eFT : TauCeti.FiniteTypeCommHopfAlgCat.quotient H (I₀.conjugate x) ≅
        TauCeti.FiniteTypeCommHopfAlgCat.quotient H I₀ :=
      ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk eConj)
    exact (TauCeti.torusCommHopfAlgProperty k).prop_of_iso eFT.symm hI₀_torus
  · have hconj := (TauCeti.CommHopfAlgCat.pointConjugation_mem_conjugate_iff
      (R := k) (H := H.obj.X) I₀ x (CommAlgCat.of k k) (x⁻¹ * g * x)).mpr hg'_I₀
    have heq : AlgHom.mapValue (H := H.obj.X) (Algebra.ofId k k) x * (x⁻¹ * g * x) *
        (AlgHom.mapValue (H := H.obj.X) (Algebra.ofId k k) x)⁻¹ = g := by
      have hof : AlgHom.mapValue (H := H.obj.X) (Algebra.ofId k k) x = x := by
        apply WithConv.ofConv_injective; ext a; simp
      rw [hof]
      group
    rwa [heq] at hconj

/-! ## 2. Base Case: Rank-One General Linear Group `GL₁` -/

private noncomputable def glOneLeftInvAlgHom (k : Type u) [CommRing k] :
    MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) →ₐ[k]
      TauCeti.GeneralLinear.coordinateHopfAlgebra k 1 :=
  let u := (TauCeti.GeneralLinear.isUnit_det_genericMatrix k 1).unit
  TauCeti.DiagonalizableGroup.point (R := k) (TauCeti.freeAbelianCharEquiv.symm fun _ => u)

private theorem glOneLeftInv_comp_diagonalTorusCoordinateMap (k : Type u) [CommRing k] :
    (glOneLeftInvAlgHom k).comp
        (TauCeti.GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 1)).hom.toAlgHom =
      AlgHom.id k (TauCeti.GeneralLinear.coordinateHopfAlgebra k 1) := by
  apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext k 1
  intro i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  rw [AlgHom.comp_apply, AlgHom.id_apply, BialgHom.coe_toAlgHom,
    TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X,
    ite_eq_left_iff.mpr fun h => absurd rfl h]
  rw [glOneLeftInvAlgHom, TauCeti.DiagonalizableGroup.point_single_one,
    TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd_single]
  rw [IsUnit.unit_spec, Matrix.det_fin_one, TauCeti.GeneralLinear.genericMatrix_apply]

private theorem diagonalTorusCoordinateMap_comp_glOneLeftInv (k : Type u) [CommRing k] :
    (TauCeti.GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 1)).hom.toAlgHom.comp
        (glOneLeftInvAlgHom k) =
      AlgHom.id k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))) := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    set z : ℤ := Multiplicative.toAdd m (ULift.up 0)
    set g₀ : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) :=
      Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1)
    have hm : m = g₀ ^ z := by
      apply Multiplicative.toAdd.injective
      refine Finsupp.ext fun ⟨i⟩ => ?_
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [g₀, z, toAdd_zpow]
    rw [hm, AlgHom.comp_apply, AlgHom.id_apply, glOneLeftInvAlgHom,
      TauCeti.DiagonalizableGroup.point_single_one]
    set χ := TauCeti.freeAbelianCharEquiv.symm
      (fun _ : ULift.{u} (Fin 1) => (TauCeti.GeneralLinear.isUnit_det_genericMatrix k 1).unit)
    set φ := (TauCeti.GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 1)).hom.toAlgHom
    let u' : (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))ˣ :=
      ⟨MonoidAlgebra.single g₀ 1, MonoidAlgebra.single g₀⁻¹ 1,
        by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def],
        by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]⟩
    have hmap : φ (χ g₀ : TauCeti.GeneralLinear.coordinateHopfAlgebra k 1) = (u' : _) := by
      rw [TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd_single, IsUnit.unit_spec,
        Matrix.det_fin_one, TauCeti.GeneralLinear.genericMatrix_apply]
      simpa [φ, u', g₀] using
        TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := k) (N := 1) 0 0
    have hunit : Units.map φ.toMonoidHom (χ g₀) = u' := Units.ext hmap
    have hcoe : φ ((χ (g₀ ^ z) : _)) = (Units.map φ.toMonoidHom (χ g₀ ^ z) : _) := by
      rw [map_zpow, Units.coe_map]
      rfl
    rw [hcoe, map_zpow, hunit]
    cases z with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      simp [u', MonoidAlgebra.single_pow]
    | negSucc n =>
      simp only [zpow_negSucc]
      change (MonoidAlgebra.single g₀⁻¹ (1 : k)) ^ (n + 1) = _
      rw [MonoidAlgebra.single_pow, one_pow, inv_pow]
  · ext

private theorem diagonalTorusCoordinateMap_one_bijective (k : Type u) [CommRing k] :
    Function.Bijective
      (TauCeti.GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 1)).hom := by
  refine Function.bijective_iff_has_inverse.mpr ⟨glOneLeftInvAlgHom k, ?_, ?_⟩
  · intro x
    exact AlgHom.congr_fun (glOneLeftInv_comp_diagonalTorusCoordinateMap k) x
  · intro y
    exact AlgHom.congr_fun (diagonalTorusCoordinateMap_comp_glOneLeftInv k) y

private noncomputable def glOneIsoSplitTorus (k : Type u) [CommRing k] :
    TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1 ≅
      TauCeti.DiagonalizableGroup.coordinateRing k
        (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin 1))) :=
  let φ := (TauCeti.GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := 1)).hom
  let eBialg := BialgEquiv.ofBijective φ (diagonalTorusCoordinateMap_one_bijective k)
  let eCat :
      (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1).obj ≅
        (TauCeti.DiagonalizableGroup.coordinateRing k
          (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin 1)))).obj :=
    eqToIso (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra_obj k 1) ≪≫
      _root_.CommHopfAlgCat.isoMk eBialg
  ObjectProperty.isoMk _ eCat

/-- The rank-one general linear group `GL₁` is a split torus over any commutative ring. -/
theorem splitTorusCommHopfAlgProperty_generalLinear_one (k : Type u) [CommRing k] :
    TauCeti.splitTorusCommHopfAlgProperty k
      (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1) := by
  rw [TauCeti.splitTorusCommHopfAlgProperty_iff]
  exact ⟨1, ⟨(glOneIsoSplitTorus k).symm⟩⟩

/-- The rank-one general linear group `GL₁` is a torus over any field. -/
theorem torusCommHopfAlgProperty_generalLinear_one (k : Type u) [Field k] :
    TauCeti.torusCommHopfAlgProperty k
      (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1) :=
  (splitTorusCommHopfAlgProperty_generalLinear_one k).torus k _

/-- The quotient of the coordinate Hopf algebra of `GL₁` by the zero Hopf ideal `⊥` is a
torus. -/
theorem torusCommHopfAlgProperty_quotient_bot_generalLinear_one (k : Type u) [Field k] :
    TauCeti.torusCommHopfAlgProperty k
      (TauCeti.FiniteTypeCommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1)
        (⊥ : TauCeti.HopfIdeal k
          (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1).obj)) :=
  (TauCeti.torusCommHopfAlgProperty k).prop_of_iso
    (TauCeti.FiniteTypeCommHopfAlgCat.quotientBotIso
      (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1)).symm
    (torusCommHopfAlgProperty_generalLinear_one k)

/-- **Base case (`GL₁`).** Over any field `k`, every `k`-rational point of `GL₁` belongs to the
torus subgroup cut out by the zero Hopf ideal `⊥`. -/
theorem exists_torus_quotientPointsSubgroup_mem_generalLinear_one
    {k : Type u} [Field k]
    (g : WithConv (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1 →ₐ[k] k)) :
    ∃ I : TauCeti.HopfIdeal k (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1).obj,
      TauCeti.torusCommHopfAlgProperty k
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient
            (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1) I) ∧
        g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1).obj I
          (CommAlgCat.of k k) := by
  refine ⟨⊥, torusCommHopfAlgProperty_quotient_bot_generalLinear_one k, ?_⟩
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro h hh
  have hh0 : h = 0 := by
    simpa only [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.bot_toIdeal,
      Ideal.mem_bot] using hh
  rw [hh0, map_zero]

/-! ## 3. Sharpness Counterexample (`μ₂`): Connectedness Cannot Be Dropped -/

/-- The bundled finite-type commutative Hopf algebra of `μ₂` over `k`. -/
noncomputable abbrev mu2FiniteTypeHopfAlg (k : Type u) [CommRing k] :
    TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k :=
  TauCeti.FiniteTypeCommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative (ZMod 2)))

/-- The `k`-rational point `-1` of `μ₂`. -/
noncomputable abbrev mu2NegOnePoint (k : Type u) [CommRing k] :
    WithConv (mu2FiniteTypeHopfAlg k →ₐ[k] k) :=
  (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := k) (A := k) 2).symm
    ⟨-1, by simp⟩

private noncomputable def mu2Gen (k : Type u) [CommRing k] :
    MonoidAlgebra k (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : k)

private noncomputable def mu2Idempotent (k : Type u) [Field k] :
    MonoidAlgebra k (Multiplicative (ZMod 2)) :=
  ((2 : k)⁻¹) • ((1 : MonoidAlgebra k (Multiplicative (ZMod 2))) + mu2Gen k)

private theorem mu2Idempotent_mul_one_sub (k : Type u) [Field k] [CharZero k] :
    mu2Idempotent k * (1 - mu2Idempotent k) = 0 := by
  have htwo : (2 : k) ≠ 0 := two_ne_zero
  have hgen : mu2Gen k ^ 2 = 1 := TauCeti.RootsOfUnityGroup.single_generator_pow_eq_one 2
  have hsub :
      (1 : MonoidAlgebra k (Multiplicative (ZMod 2))) - mu2Idempotent k =
        ((2 : k)⁻¹) • ((1 : MonoidAlgebra k (Multiplicative (ZMod 2))) - mu2Gen k) := by
    rw [sub_eq_iff_eq_add, mu2Idempotent, ← smul_add, sub_add_add_cancel,
      ← two_smul k (1 : MonoidAlgebra k _), smul_smul, inv_mul_cancel₀ htwo, one_smul]
  rw [hsub, mu2Idempotent, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hsq :
      ((1 : MonoidAlgebra k (Multiplicative (ZMod 2))) + mu2Gen k) * (1 - mu2Gen k) = 0 := by
    calc
      (1 + mu2Gen k) * (1 - mu2Gen k) = 1 - mu2Gen k ^ 2 := by ring
      _ = 0 := by rw [hgen, sub_self]
  rw [hsq, smul_zero]

private theorem mu2Idempotent_isIdempotentElem (k : Type u) [Field k] [CharZero k] :
    IsIdempotentElem (mu2Idempotent k) := by
  rw [IsIdempotentElem]
  have h := mu2Idempotent_mul_one_sub k
  rw [mul_sub, mul_one, sub_eq_zero] at h
  exact h.symm

private theorem counit_mu2Idempotent (k : Type u) [Field k] [CharZero k] :
    Coalgebra.counit (R := k) (mu2Idempotent k) = 1 := by
  have hcounit_gen : Coalgebra.counit (R := k) (mu2Gen k) = 1 := by
    simp [mu2Gen]
  rw [← Bialgebra.counitAlgHom_apply, mu2Idempotent, map_smul, map_add, map_one,
    Bialgebra.counitAlgHom_apply, hcounit_gen, smul_eq_mul, ← two_mul, mul_one,
    inv_mul_cancel₀ two_ne_zero]

private theorem mu2NegOnePoint_mu2Gen (k : Type u) [CommRing k] :
    (mu2NegOnePoint k).ofConv (mu2Gen k) = (-1 : k) := by
  rw [mu2NegOnePoint, mu2Gen,
    TauCeti.RootsOfUnityGroup.pointsMulEquiv_symm_apply_single_generator]
  rfl

private theorem mu2NegOnePoint_mu2Idempotent (k : Type u) [Field k] :
    (mu2NegOnePoint k).ofConv (mu2Idempotent k) = 0 := by
  rw [mu2Idempotent, map_smul, map_add, map_one, mu2NegOnePoint_mu2Gen,
    add_neg_cancel, smul_zero]

/-- In characteristic zero, `μ₂` is smooth. -/
theorem smoothCommHopfAlgProperty_mu2 (k : Type u) [Field k] [CharZero k] :
    TauCeti.smoothCommHopfAlgProperty k (mu2FiniteTypeHopfAlg k).obj :=
  TauCeti.smoothCommHopfAlgProperty_of_charZero k (mu2FiniteTypeHopfAlg k).obj

/-- In characteristic zero, `μ₂` is disconnected (`Spec k[μ₂]` is not connected). -/
theorem not_connectedSpace_primeSpectrum_mu2 (k : Type u) [Field k] [CharZero k] :
    ¬ ConnectedSpace (PrimeSpectrum (mu2FiniteTypeHopfAlg k)) := by
  intro hconn
  have hidem : IsIdempotentElem (mu2Idempotent k) := mu2Idempotent_isIdempotentElem k
  rcases hidem.eq_zero_or_eq_one_of_preconnectedSpace with h0 | h1
  · have hc := congrArg (Coalgebra.counit (R := k)) h0
    rw [counit_mu2Idempotent, map_zero] at hc
    exact one_ne_zero hc
  · have hg := congrArg (mu2NegOnePoint k).ofConv h1
    rw [mu2NegOnePoint_mu2Idempotent, map_one] at hg
    exact zero_ne_one hg

/-- In characteristic zero, the point `-1` of `μ₂` is semisimple. -/
theorem isSemisimplePoint_mu2NegOnePoint (k : Type u) [Field k] [CharZero k] :
    TauCeti.HopfAlgebra.IsSemisimplePoint (mu2NegOnePoint k) := by
  have hsq : (mu2NegOnePoint k) ^ 2 = 1 := by
    apply (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := k) (A := k) 2).injective
    rw [map_pow, map_one, mu2NegOnePoint, MulEquiv.apply_symm_apply]
    ext
    simp
  exact TauCeti.HopfAlgebra.isSemisimplePoint_of_pow_eq_one two_ne_zero hsq

/-- **Sharpness counterexample (dropping connectedness).** Over an algebraically closed field `k`
of characteristic zero, the semisimple point `-1` of the smooth disconnected group `μ₂` does not
lie in any torus closed subgroup of `μ₂`. -/
theorem not_exists_torus_quotientPointsSubgroup_mem_mu2NegOnePoint
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] :
    ¬ ∃ I : TauCeti.HopfIdeal k (mu2FiniteTypeHopfAlg k).obj,
      TauCeti.torusCommHopfAlgProperty k
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient (mu2FiniteTypeHopfAlg k) I) ∧
        mu2NegOnePoint k ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup (mu2FiniteTypeHopfAlg k).obj I
            (CommAlgCat.of k k) := by
  rintro ⟨I, htorus, hmem⟩
  have hsplit := TauCeti.torusCommHopfAlgProperty.split k _ htorus
  rw [TauCeti.splitTorusCommHopfAlgProperty_iff] at hsplit
  obtain ⟨n, ⟨iso⟩⟩ := hsplit
  have hbij :
      Function.Bijective
        (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom iso.hom).toAlgHom :=
    ConcreteCategory.bijective_of_isIso
      ((forget₂ (TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
        (_root_.CommHopfAlgCat.{u} k)).map iso.hom)
  have hring :
      (MonoidAlgebra k (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin n))) ≃+*
        ((mu2FiniteTypeHopfAlg k).obj ⧸ I.toIdeal)) :=
    (AlgEquiv.ofBijective
      (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom iso.hom).toAlgHom hbij).toRingEquiv
  have hdom : IsDomain ((mu2FiniteTypeHopfAlg k).obj ⧸ I.toIdeal) :=
    Function.Injective.isDomain hring.symm.toRingHom hring.symm.injective
  let q := Ideal.Quotient.mk I.toIdeal
  have hprod : q (mu2Idempotent k) * q (1 - mu2Idempotent k) = 0 := by
    rw [← map_mul, mu2Idempotent_mul_one_sub, map_zero]
  rcases mul_eq_zero.mp hprod with he0 | h1e0
  · have heI : mu2Idempotent k ∈ I :=
      TauCeti.HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp he0)
    have hc : Coalgebra.counit (R := k) (mu2Idempotent k) = 0 := I.counit_eq_zero heI
    rw [counit_mu2Idempotent] at hc
    exact one_ne_zero hc
  · have h1eI : 1 - mu2Idempotent k ∈ I :=
      TauCeti.HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1e0)
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hmem
    have hg := hmem (1 - mu2Idempotent k) h1eI
    rw [map_sub, map_one, mu2NegOnePoint_mu2Idempotent, sub_zero] at hg
    exact one_ne_zero hg

end AlgebraicGroup
