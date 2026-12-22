module

public import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyCategory
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.Ample
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import Mathlib.RingTheory.RingHom.EssFiniteType
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
import TauCeti.CategoryTheory.Comma.Over

/-!
# Differential Criterion for Étale Isogenies and Cube-Ample Multiplication Isogenies

For abelian varieties over an arbitrary field `K`, this module proves the differential
characterizations of unramified and étale homomorphisms and isogenies, deduces the characteristic
dichotomy for `[n]_A` and `torsion A n`, completes the characteristic-zero equivalence between
isogenies and isomorphisms in `IsogenyCategory K`, proves that `[n]_A` (`n ≠ 0`) is an isogeny under
a cube-satisfying (or quadratically scaled) ample line-bundle class, and supplies `[Nontrivial]`
separation witnesses over `ℚ` and `ZMod 2`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.tangentDualCotangentLinearEquiv`,
  `tangentMap_injective_iff_cotangentMap_surjective`,
  `unramified_toSchemeHom_iff_tangentMap_injective`,
  `unramified_toSchemeHom_iff_unramified_ker`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.etale_toSchemeHom_iff_etale_ker`,
  `etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq`,
  `isIsogeny_of_etale_toSchemeHom_of_dim_eq`, `tangentMap_injective_iff_bijective_of_dim_eq`,
  `tangentLinearEquivOfEtale`, `IsIsogeny.tangentLinearEquivOfEtale`, `etale_toSchemeHom_tfae`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.etale_mulBy_of_ne_zero`,
  `etale_torsion_of_ne_zero`, `IsIsogeny.etale_mulBy_and_torsion`, `one_le_dim_iff_dim_ne_zero`,
  `not_unramified_and_not_etale_mulBy_of_charP_dvd`,
  `not_unramified_and_not_etale_mulBy_of_charP_dvd_of_one_le_dim`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isIso_map_toIsogenyCategory`,
  `IsIsogeny.etale_toSchemeHom_of_charZero`, `IsIsogeny.etale_ker_of_charZero`.
* `isQuasiAffine_torsion_of_isAmple_of_pullback_mulBy_eq_zpow_sq`,
  `isFinite_torsion_of_isAmple_of_pullback_mulBy_eq_zpow_sq`,
  `isIsogeny_mulBy_of_isAmple_of_pullback_mulBy_eq_zpow_sq`,
  `isQuasiAffine_torsion_of_isAmple_of_satisfiesCubeIdentity`,
  `isFinite_torsion_of_isAmple_of_satisfiesCubeIdentity`,
  `isIsogeny_mulBy_of_isAmple_of_satisfiesCubeIdentity`,
  `isIsogeny_and_etale_mulBy_of_isAmple_of_satisfiesCubeIdentity`,
  `isIsogeny_iff_isIso_map_toIsogenyCategory_of_satisfiesCubeIdentity`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.f2SupersingularCurve`,
  `exists_rat_elliptic_etale_isogeny_and_not_etale_zero`,
  `exists_zmod2_elliptic_isogeny_not_etale_and_etale_isogeny`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Differential criterion for unramified and étale homomorphisms and isogenies -/

section EtaleDifferentialCriterion

variable {A B : AbelianVariety K}

/-- Canonical `K`-linear isomorphism between `A.TangentSpace` and the `K`-linear dual of the
Zariski cotangent space `ZariskiCotangentSpace A.toScheme A.zeroPoint`. -/
def tangentDualCotangentLinearEquiv (A : AbelianVariety K) :
    A.TangentSpace ≃ₗ[K] Module.Dual K (ZariskiCotangentSpace A.toScheme A.zeroPoint) where
  toFun v :=
    { toFun := fun ω ↦ A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v ω)
      map_add' := fun ω₁ ω₂ ↦ by simp only [tangentSpaceEval_apply, map_add]
      map_smul' := fun k ω ↦ by
        rw [RingHom.id_apply, zariskiCotangentSpace_smul_eq, tangentSpaceEval_apply,
          tangentSpaceEval_apply, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply,
          ← smul_eq_mul] }
  invFun φ := A.tangentSpaceLinearEquiv.symm
    { toFun := fun ω ↦ A.zeroResidueFieldRingEquiv.symm (φ ω)
      map_add' := fun ω₁ ω₂ ↦ by simp only [map_add]
      map_smul' := fun c ω ↦ by
        have hc : c • ω = A.zeroResidueFieldRingEquiv c • ω := by
          rw [zariskiCotangentSpace_smul_eq, RingEquiv.symm_apply_apply]
        rw [RingHom.id_apply, hc, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply,
          ← smul_eq_mul] }
  left_inv v := by
    apply A.tangentSpaceLinearEquiv.injective; ext ω
    simp only [LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
      tangentSpaceEval_apply, RingEquiv.symm_apply_apply]
  right_inv φ := by
    ext ω
    simp only [LinearMap.coe_mk, AddHom.coe_mk, tangentSpaceEval_apply,
      LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_add' v₁ v₂ := by
    ext ω
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, tangentSpaceEval_apply,
      map_add]
  map_smul' k v := by
    ext ω
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      tangentSpace_smul_def, tangentSpaceEval_apply, map_smul, smul_eq_mul, map_mul,
      RingEquiv.apply_symm_apply]

@[simp, grind =]
theorem tangentDualCotangentLinearEquiv_apply (A : AbelianVariety K) (v : A.TangentSpace)
    (ω : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    A.tangentDualCotangentLinearEquiv v ω =
      A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v ω) := by
  rw [tangentDualCotangentLinearEquiv]; rfl

@[simp, grind =]
theorem tangentSpaceLinearEquiv_tangentDualCotangentLinearEquiv_symm (A : AbelianVariety K)
    (φ : Module.Dual K (ZariskiCotangentSpace A.toScheme A.zeroPoint))
    (ω : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    A.tangentSpaceLinearEquiv (A.tangentDualCotangentLinearEquiv.symm φ) ω =
      A.zeroResidueFieldRingEquiv.symm (φ ω) := by
  apply A.zeroResidueFieldRingEquiv.injective
  rw [RingEquiv.apply_symm_apply, ← tangentSpaceEval_apply,
    ← tangentDualCotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

theorem tangentSpaceEval_tangentDualCotangentLinearEquiv_symm (A : AbelianVariety K)
    (φ : Module.Dual K (ZariskiCotangentSpace A.toScheme A.zeroPoint))
    (ω : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    A.tangentSpaceEval (A.tangentDualCotangentLinearEquiv.symm φ) ω =
      A.zeroResidueFieldRingEquiv.symm (φ ω) := by
  rw [tangentSpaceEval_apply, tangentSpaceLinearEquiv_tangentDualCotangentLinearEquiv_symm]

/-- `tangentDualCotangentLinearEquiv` intertwines `tangentSpaceMap f` with pullback along
`IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom`. -/
theorem tangentDualCotangentLinearEquiv_tangentMap (f : A ⟶ B) (v : A.TangentSpace)
    (ω : ZariskiCotangentSpace B.toScheme B.zeroPoint) :
    B.tangentDualCotangentLinearEquiv (tangentSpaceMap f v) ω =
      A.tangentDualCotangentLinearEquiv v
        (IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom ω) := by
  simp only [tangentDualCotangentLinearEquiv_apply, tangentSpaceEval_apply,
    tangentSpaceMap_apply, RingEquiv.apply_symm_apply]

/-- `tangentSpaceMap f` is injective if and only if
`IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom` is surjective. -/
theorem tangentMap_injective_iff_cotangentMap_surjective (f : A ⟶ B) :
    Function.Injective (tangentSpaceMap f) ↔
      Function.Surjective (IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom) := by
  let cotK : ZariskiCotangentSpace B.toScheme B.zeroPoint →ₗ[K]
      ZariskiCotangentSpace A.toScheme A.zeroPoint :=
    { toFun := IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom
      map_add' := map_add _
      map_smul' := fun k ω ↦ by
        rw [RingHom.id_apply, zariskiCotangentSpace_smul_eq, zariskiCotangentSpace_smul_eq,
          LinearMap.map_smulₛₗ]
        congr 1
        apply A.zeroResidueFieldRingEquiv.injective
        rw [zeroResidueFieldRingEquiv_map_stalkMapZeroPoint,
          RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] }
  have hinter : ∀ v : A.TangentSpace,
      B.tangentDualCotangentLinearEquiv (tangentSpaceMap f v) =
        cotK.dualMap (A.tangentDualCotangentLinearEquiv v) := fun v ↦ by
    ext ω
    exact tangentDualCotangentLinearEquiv_tangentMap f v ω
  have hinj :
      Function.Injective (tangentSpaceMap f) ↔ Function.Injective cotK.dualMap := by
    refine ⟨fun hf φ₁ φ₂ hφ ↦ ?_, fun hd v₁ v₂ hv ↦ ?_⟩
    · apply A.tangentDualCotangentLinearEquiv.symm.injective
      apply hf
      apply B.tangentDualCotangentLinearEquiv.injective
      simpa only [hinter, LinearEquiv.apply_symm_apply] using hφ
    · apply A.tangentDualCotangentLinearEquiv.injective
      apply hd
      simpa only [← hinter] using congrArg B.tangentDualCotangentLinearEquiv hv
  rw [hinj, LinearMap.dualMap_injective_iff]
  rfl

private lemma cotangentMap_surjective_of_map_maximalIdeal_eq (f : A ⟶ B)
    (heq : (IsLocalRing.maximalIdeal (B.toScheme.presheaf.stalk B.zeroPoint)).map
      (stalkMapZeroPoint f).hom =
      IsLocalRing.maximalIdeal (A.toScheme.presheaf.stalk A.zeroPoint)) :
    Function.Surjective (IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom) := by
  intro ω
  set S := (A.toScheme.presheaf.stalk A.zeroPoint : Type u)
  let mR := IsLocalRing.maximalIdeal (B.toScheme.presheaf.stalk B.zeroPoint)
  let mS := IsLocalRing.maximalIdeal S
  have hmle : mR.map (stalkMapZeroPoint f).hom ≤ mS := IsLocalRing.map_maximalIdeal_le _
  obtain ⟨⟨s, hs⟩, rfl⟩ := Ideal.toCotangent_surjective mS ω
  have hs' : s ∈ mR.map (stalkMapZeroPoint f).hom := heq.symm ▸ hs
  refine Submodule.span_induction (p := fun s hs' ↦ ∃ b,
      IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom b =
        mS.toCotangent ⟨s, hmle hs'⟩) ?_ ?_ ?_ ?_ hs'
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨mR.toCotangent ⟨r, hr⟩,
      IsLocalRing.cotangentSpaceMap_toCotangent (stalkMapZeroPoint f).hom ⟨r, hr⟩⟩
  · exact ⟨0, by rw [map_zero]; exact (map_zero mS.toCotangent).symm⟩
  · rintro x y _ _ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂, ← map_add]; rfl⟩
  · rintro c x _ ⟨b, hb⟩
    let r : IsLocalRing.ResidueField (B.toScheme.presheaf.stalk B.zeroPoint) :=
      B.zeroResidueFieldRingEquiv.symm (A.zeroResidueFieldRingEquiv (IsLocalRing.residue S c))
    refine ⟨r • b, ?_⟩
    have hr : IsLocalRing.ResidueField.map (stalkMapZeroPoint f).hom r =
        IsLocalRing.residue S c := by
      apply A.zeroResidueFieldRingEquiv.injective
      rw [zeroResidueFieldRingEquiv_map_stalkMapZeroPoint, RingEquiv.apply_symm_apply]
    rw [LinearMap.map_smulₛₗ, hr, hb, ← IsLocalRing.ResidueField.algebraMap_eq,
      IsScalarTower.algebraMap_smul, ← map_smul]
    rfl

/-- By Nakayama's lemma at the rational identity points `0_A` and `0_B`,
`IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom` is surjective if and only if the stalk
map of `Hom.toSchemeHom f` at `A.zeroPoint` is formally unramified. -/
theorem cotangentMap_surjective_iff_formallyUnramified_stalkMap_zeroPoint (f : A ⟶ B) :
    Function.Surjective (IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom) ↔
      ((Hom.toSchemeHom f).stalkMap A.zeroPoint).hom.FormallyUnramified := by
  set R := (B.toScheme.presheaf.stalk B.zeroPoint : Type u)
  set S := (A.toScheme.presheaf.stalk A.zeroPoint : Type u)
  have hstalk : ((Hom.toSchemeHom f).stalkMap A.zeroPoint).hom.FormallyUnramified ↔
      (stalkMapZeroPoint f).hom.FormallyUnramified := by
    rw [stalkMapZeroPoint_eq_stalkCongr_comp]
    exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso
      (B.toScheme.presheaf.stalkCongr (.of_eq (toSchemeHom_zeroPoint f).symm)).hom
      ((Hom.toSchemeHom f).stalkMap A.zeroPoint)).symm
  rw [hstalk]
  have hess : (stalkMapZeroPoint f).hom.EssFiniteType := by
    rw [stalkMapZeroPoint_eq_stalkCongr_comp]
    exact (RingHom.EssFiniteType.respectsIso.cancel_left_isIso
      (B.toScheme.presheaf.stalkCongr (.of_eq (toSchemeHom_zeroPoint f).symm)).hom
      ((Hom.toSchemeHom f).stalkMap A.zeroPoint)).mpr
      (LocallyOfFiniteType.stalkMap (Hom.toSchemeHom f) A.zeroPoint)
  algebraize [(stalkMapZeroPoint f).hom]
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (stalkMapZeroPoint f).hom)
  have hres_bij : Function.Bijective (IsLocalRing.ResidueField.map (stalkMapZeroPoint f).hom) := by
    refine ⟨(IsLocalRing.ResidueField.map (stalkMapZeroPoint f).hom).injective, fun x ↦
      ⟨B.zeroResidueFieldRingEquiv.symm (A.zeroResidueFieldRingEquiv x), by
        apply A.zeroResidueFieldRingEquiv.injective
        rw [zeroResidueFieldRingEquiv_map_stalkMapZeroPoint, RingEquiv.apply_symm_apply]⟩⟩
  have hsep : Algebra.IsSeparable (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) := by
    let e : IsLocalRing.ResidueField R ≃ₐ[IsLocalRing.ResidueField R]
        IsLocalRing.ResidueField S :=
      AlgEquiv.ofBijective (Algebra.ofId _ _) (by
        change Function.Bijective (IsLocalRing.ResidueField.map (stalkMapZeroPoint f).hom)
        exact hres_bij)
    exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl _) e.toRingEquiv rfl
  conv_rhs =>
    rw [← RingHom.algebraMap_toAlgebra (stalkMapZeroPoint f).hom,
      RingHom.formallyUnramified_algebraMap, Algebra.FormallyUnramified.iff_map_maximalIdeal_eq,
      and_iff_right hsep]
  let mR := IsLocalRing.maximalIdeal R
  let mS := IsLocalRing.maximalIdeal S
  have hmle : mR.map (algebraMap R S) ≤ mS := IsLocalRing.map_maximalIdeal_le _
  refine ⟨fun hsurj ↦ le_antisymm hmle ?_, cotangentMap_surjective_of_map_maximalIdeal_eq f⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian mS)
    (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge
  intro s hs
  obtain ⟨ω, hω⟩ := hsurj (mS.toCotangent ⟨s, hs⟩)
  obtain ⟨⟨r, hr⟩, rfl⟩ := Ideal.toCotangent_surjective mR ω
  rw [IsLocalRing.cotangentSpaceMap_toCotangent, ← sub_eq_zero, ← map_sub,
    Ideal.toCotangent_eq_zero, pow_two] at hω
  have hdiff : (stalkMapZeroPoint f).hom r - s ∈ mS • mS := by rwa [smul_eq_mul]
  have hφr : (stalkMapZeroPoint f).hom r ∈ mR.map (algebraMap R S) := Ideal.mem_map_of_mem _ hr
  have hs_eq : s = (stalkMapZeroPoint f).hom r - ((stalkMapZeroPoint f).hom r - s) := by ring
  rw [hs_eq]
  exact sub_mem (Submodule.mem_sup_left hφr) (Submodule.mem_sup_right hdiff)

private lemma unramified_toSchemeHom_algClosed_of_stalkMap_zeroPoint
    {L : Type u} [Field L] [IsAlgClosed L] {A' B' : AbelianVariety L} (f' : A' ⟶ B')
    (h0 : ((Hom.toSchemeHom f').stalkMap A'.zeroPoint).hom.FormallyUnramified) :
    Unramified (Hom.toSchemeHom f') := by
  have hjac : JacobsonSpace A'.toScheme := LocallyOfFiniteType.jacobsonSpace A'.toOver.hom
  have hram_empty : (Hom.toSchemeHom f').ramificationLocus = ∅ := by
    by_contra hne
    obtain ⟨x, hxram, hxc⟩ := nonempty_inter_closedPoints
      (Set.ne_empty_iff_nonempty.mp hne)
      (Hom.toSchemeHom f').isClosed_ramificationLocus.isLocallyClosed
    have hxclosed : IsClosed {x} := mem_closedPoints_iff.mp hxc
    let px : 𝟙_ (Over (Spec (.of L))) ⟶ A'.toOver :=
      Over.homMk (pointOfClosedPoint A'.toOver.hom x hxclosed)
        (by simpa only [Over.tensorUnit_hom] using pointOfClosedPoint_comp A'.toOver.hom x hxclosed)
    let τA := (Over.forget (Spec (.of L))).mapIso (TauCeti.leftTranslation px)
    let τB := (Over.forget (Spec (.of L))).mapIso
      (TauCeti.leftTranslation (px ≫ Hom.toOverHom f'))
    have hcomm : τA.hom ≫ Hom.toSchemeHom f' = Hom.toSchemeHom f' ≫ τB.hom :=
      congrArg Over.Hom.left (TauCeti.leftTranslation_hom_comp (Hom.toOverHom f') px)
    have hτA_zero : τA.hom A'.zeroPoint = x := by
      have hcomp : η[A'.toOver] ≫ (TauCeti.leftTranslation px).hom = px := by
        have h1 : (toUnit (𝟙_ (Over (Spec (.of L)))) ≫ px) * η[A'.toOver] = px := by
          rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
          exact mul_one px
        exact (TauCeti.comp_leftTranslation_hom η[A'.toOver] px).trans h1
      let ptL : (𝟙_ (Over (Spec (.of L)))).left := IsLocalRing.closedPoint L
      have hpt := congrArg (fun g : 𝟙_ (Over (Spec (.of L))) ⟶ A'.toOver ↦ g.left ptL) hcomp
      rw [Over.comp_left, Scheme.Hom.comp_apply] at hpt
      exact (congrArg τA.hom A'.zeroPoint_def).trans
        (hpt.trans (pointOfClosedPoint_apply A'.toOver.hom x hxclosed ptL))
    have hfu_x : ((Hom.toSchemeHom f').stalkMap x).hom.FormallyUnramified := by
      rw [← hτA_zero]
      exact ((Hom.toSchemeHom f').formallyUnramified_stalkMap_iff_of_flat_square
        (Hom.toSchemeHom f') τA.hom τB.hom hcomm A'.zeroPoint).mp h0
    exact ((Hom.toSchemeHom f').mem_ramificationLocus_iff.mp hxram) hfu_x
  have hcover : ∀ x : A'.toScheme, ∃ U : A'.toScheme.Opens, x ∈ U ∧
      Unramified (U.ι ≫ Hom.toSchemeHom f') := fun x ↦ by
    have hfu : ((Hom.toSchemeHom f').stalkMap x).hom.FormallyUnramified := by
      by_contra hnot
      have hmem := (Hom.toSchemeHom f').mem_ramificationLocus_iff.mpr hnot
      rw [hram_empty] at hmem; exact hmem
    obtain ⟨U, hxU, hft, hfuU⟩ := ((Hom.toSchemeHom f').unramifiedAt_iff_stalkMap x).mpr hfu
    exact ⟨U, hxU, { toLocallyOfFiniteType := hft, toFormallyUnramified := hfuU }⟩
  choose U hxU hU using hcover
  have : IsZariskiLocalAtSource @Unramified.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.of_iSup_eq_top U
    (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) hU

/-- A homomorphism `f : A ⟶ B` of abelian varieties over `K` has unramified underlying scheme
morphism if and only if its stalk map at `A.zeroPoint` is formally unramified. -/
theorem unramified_toSchemeHom_iff_stalkMap_zeroPoint (f : A ⟶ B) :
    Unramified (Hom.toSchemeHom f) ↔
      ((Hom.toSchemeHom f).stalkMap A.zeroPoint).hom.FormallyUnramified := by
  refine ⟨fun h ↦ @FormallyUnramified.stalkMap _ _ (Hom.toSchemeHom f)
    h.toFormallyUnramified A.zeroPoint, fun h0 ↦ ?_⟩
  let L := AlgebraicClosure K
  let s : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let fL := Hom.baseChange f L
  let pA : (A.baseChange L).toScheme ⟶ A.toScheme :=
    eqToHom (baseChange_toScheme A L) ≫ pullback.fst A.toOver.hom s
  let pB : (B.baseChange L).toScheme ⟶ B.toScheme :=
    eqToHom (baseChange_toScheme B L) ≫ pullback.fst B.toOver.hom s
  have hpb : IsPullback pA (Hom.toSchemeHom fL) (Hom.toSchemeHom f) pB := by
    refine IsPullback.of_iso (Over.isPullback_pullback_map_left s (Hom.toOverHom f)).flip
      (eqToIso (baseChange_toScheme A L)).symm (Iso.refl A.toScheme)
      (eqToIso (baseChange_toScheme B L)).symm (Iso.refl B.toScheme)
      (by dsimp only [pA]; simp)
      (by
        dsimp only [fL, s]
        rw [Hom.toSchemeHom_baseChange]
        simp only [Over.comp_left, Over.eqToHom_left, Iso.symm_hom, eqToIso.inv]
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
      (by simp) (by dsimp only [pB]; simp)
  have hpA_zero : pA (A.baseChange L).zeroPoint = A.zeroPoint := by
    let pA_over : (Over.map s).obj (A.baseChange L).toOver ⟶ A.toOver :=
      baseChangePointMulEquiv A L (A.baseChange L).toOver (𝟙 (A.baseChange L).toOver)
    have hpA_eq : pA_over.left = pA := by
      dsimp only [pA_over, pA]
      rw [baseChangePointMulEquiv_apply_left, Category.id_comp, Over.eqToHom_left]
    have h1 := baseChangePointMulEquiv_naturality_left A L η[(A.baseChange L).toOver]
      (𝟙 (A.baseChange L).toOver)
    have hone : baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))
        η[(A.baseChange L).toOver] = 1 :=
      map_one (baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L)))))
    rw [Category.comp_id, hone, CategoryTheory.Hom.one_def] at h1
    have hz := congrArg Over.Hom.left h1
    simp only [Over.comp_left, Over.map_map_left, Over.toUnit_left,
      Over.map_obj_hom, Over.tensorUnit_hom] at hz
    change (𝟙 (Spec (.of L)) ≫ s) ≫ A.zeroSection =
      (A.baseChange L).zeroSection ≫ pA_over.left at hz
    rw [Category.id_comp, hpA_eq] at hz
    let ptL : Spec (.of L) := IsLocalRing.closedPoint L
    have hpt := congrArg (fun g : Spec (.of L) ⟶ A.toScheme ↦ g ptL) hz
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      Subsingleton.elim (s ptL) (IsLocalRing.closedPoint K)] at hpt
    exact (congrArg pA (A.baseChange L).zeroPoint_def).trans (hpt.symm.trans A.zeroPoint_def.symm)
  obtain ⟨W, h0W, hftW, hfuW⟩ :=
    ((Hom.toSchemeHom f).unramifiedAt_iff_stalkMap A.zeroPoint).mpr h0
  have hUnramW : Unramified (W.ι ≫ Hom.toSchemeHom f) :=
    { toLocallyOfFiniteType := hftW, toFormallyUnramified := hfuW }
  let WL : (A.baseChange L).toScheme.Opens := pA ⁻¹ᵁ W
  have h0WL : (A.baseChange L).zeroPoint ∈ WL := by
    change pA (A.baseChange L).zeroPoint ∈ W; rwa [hpA_zero]
  have hpb_W :
      IsPullback (pA ∣_ W) (WL.ι ≫ Hom.toSchemeHom fL) (W.ι ≫ Hom.toSchemeHom f) pB :=
    (IsOpenImmersion.isPullback (pA ∣_ W) WL.ι W.ι pA (morphismRestrict_ι pA W).symm
      (by simp only [Scheme.Opens.opensRange_ι]; rfl)).paste_vert hpb
  have hUnramWL : Unramified (WL.ι ≫ Hom.toSchemeHom fL) :=
    MorphismProperty.of_isPullback hpb_W hUnramW
  have h0L : ((Hom.toSchemeHom fL).stalkMap (A.baseChange L).zeroPoint).hom.FormallyUnramified :=
    ((Hom.toSchemeHom fL).unramifiedAt_iff_stalkMap (A.baseChange L).zeroPoint).mp
      ⟨WL, h0WL, hUnramWL.toLocallyOfFiniteType, hUnramWL.toFormallyUnramified⟩
  have hUnram_fL : Unramified (Hom.toSchemeHom fL) :=
    unramified_toSchemeHom_algClosed_of_stalkMap_zeroPoint fL h0L
  have hs_surj : Surjective s := ⟨fun y ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ y⟩⟩
  have hs_flat : Flat s := by
    dsimp only [s]
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  have hpB_surj : Surjective pB := by dsimp only [pB]; infer_instance
  have hpB_flat : Flat pB := by dsimp only [pB]; infer_instance
  have hpB_qc : QuasiCompact pB := by dsimp only [pB]; infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip ⟨⟨hpB_surj, hpB_flat⟩, hpB_qc⟩ hUnram_fL

/-- **Differential criterion for unramified homomorphisms.** The underlying scheme morphism of
`f : A ⟶ B` is unramified if and only if `tangentSpaceMap f` is injective. -/
theorem unramified_toSchemeHom_iff_tangentMap_injective (f : A ⟶ B) :
    Unramified (Hom.toSchemeHom f) ↔ Function.Injective (tangentSpaceMap f) := by
  rw [unramified_toSchemeHom_iff_stalkMap_zeroPoint,
    ← cotangentMap_surjective_iff_formallyUnramified_stalkMap_zeroPoint,
    tangentMap_injective_iff_cotangentMap_surjective]

private lemma formallyUnramified_fiber_zeroPoint_of_unramified_ker (f : A ⟶ B)
    (hker : Unramified (ker f).X.hom) :
    FormallyUnramified ((Hom.toSchemeHom f).fiberToSpecResidueField B.zeroPoint) := by
  have hpb := isPullback_kerι_left f
  have hfu_ker : FormallyUnramified (ker f).X.hom := hker.toFormallyUnramified
  let ptB : Spec (B.toScheme.residueField B.zeroPoint) :=
    IsLocalRing.closedPoint (B.toScheme.residueField B.zeroPoint)
  have hsec_eq : B.toScheme.fromSpecResidueField B.zeroPoint =
      (B.toScheme.fromSpecResidueField B.zeroPoint ≫ B.toOver.hom) ≫ B.zeroSection := by
    refine (eq_comp_comp_iff_of_section B.zeroSection_comp_toOver_hom
      (B.toScheme.fromSpecResidueField B.zeroPoint) ptB).mpr ?_
    have h1 := Scheme.fromSpecResidueField_apply B.zeroPoint ptB
    exact h1.trans (B.zeroPoint_def.trans (congrArg B.zeroSection
      (B.toOver_hom_zeroPoint.symm.trans (congrArg B.toOver.hom h1.symm))))
  let σ : Spec (B.toScheme.residueField B.zeroPoint) ⟶ Spec (.of K) :=
    B.toScheme.fromSpecResidueField B.zeroPoint ≫ B.toOver.hom
  let liftKer : (Hom.toSchemeHom f).fiber B.zeroPoint ⟶ (ker f).X.left :=
    hpb.lift ((Hom.toSchemeHom f).fiberι B.zeroPoint)
      ((Hom.toSchemeHom f).fiberToSpecResidueField B.zeroPoint ≫ σ)
      (by rw [Category.assoc, ← hsec_eq, Scheme.Hom.fiber_fac])
  have hpb_right : IsPullback
      (liftKer ≫ (kerι f).left)
      ((Hom.toSchemeHom f).fiberToSpecResidueField B.zeroPoint)
      (Hom.toSchemeHom f) (σ ≫ B.zeroSection) := by
    dsimp only [liftKer]; rw [hpb.lift_fst, ← hsec_eq]; exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback
    (IsPullback.of_right hpb_right (hpb.lift_snd _ _ _) hpb) hfu_ker

private lemma map_maximalIdeal_localRingHom_of_formallyUnramified_fiber
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hft : φ.FiniteType)
    (pPt : PrimeSpectrum R) (qPt : PrimeSpectrum S) (hpq_pt : PrimeSpectrum.comap φ qPt = pPt)
    (hfu_spec_fib : FormallyUnramified
      ((Spec.map (CommRingCat.ofHom φ)).fiberToSpecResidueField pPt)) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime pPt.asIdeal)).map
      (Localization.localRingHom pPt.asIdeal qPt.asIdeal φ
        (congrArg PrimeSpectrum.asIdeal hpq_pt.symm)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime qPt.asIdeal) := by
  have hpq : pPt.asIdeal = qPt.asIdeal.comap φ := congrArg PrimeSpectrum.asIdeal hpq_pt.symm
  have hp_map_q : pPt.asIdeal.map ((algebraMap S (Localization.AtPrime qPt.asIdeal)).comp φ) =
      IsLocalRing.maximalIdeal (Localization.AtPrime qPt.asIdeal) := by
    algebraize [φ]
    set p := pPt.asIdeal
    set q := qPt.asIdeal
    have hfu_alg_fib : Algebra.FormallyUnramified p.ResidueField (p.Fiber S) := by
      have hφ : CommRingCat.ofHom (algebraMap R S) = CommRingCat.ofHom φ := rfl
      rw [← hφ] at hfu_spec_fib
      have h1 := (MorphismProperty.arrow_mk_iso_iff (@FormallyUnramified)
        (Spec.fiberToSpecResidueFieldIso R S pPt)).mp hfu_spec_fib
      rwa [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
        RingHom.formallyUnramified_algebraMap] at h1
    let QPt := PrimeSpectrum.preimageEquivFiber R S pPt ⟨qPt, hpq_pt⟩
    set Q := QPt.asIdeal
    have hQ_under : Q.comap (RingHomClass.toRingHom Algebra.TensorProduct.includeRight) = q := by
      have h := congrArg (fun x ↦ x.val.asIdeal)
        ((PrimeSpectrum.preimageEquivFiber R S pPt).symm_apply_apply ⟨qPt, hpq_pt⟩)
      simpa only [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.comap_asIdeal,
        AlgHom.toRingHom_eq_coe] using h
    have hfu_locQ : Algebra.FormallyUnramified p.ResidueField (Localization.AtPrime Q) :=
      Algebra.FormallyUnramified.comp p.ResidueField (p.Fiber S) (Localization.AtPrime Q)
    have hft_fib : Algebra.FiniteType p.ResidueField (p.Fiber S) := inferInstance
    have hess_locQ : Algebra.EssFiniteType p.ResidueField (Localization.AtPrime Q) :=
      Algebra.EssFiniteType.comp p.ResidueField (p.Fiber S) (Localization.AtPrime Q)
    have hmax_locQ : IsLocalRing.maximalIdeal (Localization.AtPrime Q) = ⊥ := by
      have hmap := Algebra.FormallyUnramified.map_maximalIdeal
        (R := p.ResidueField) (S := Localization.AtPrime Q)
      rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot, eq_comm] at hmap
    have hfield_locQ : IsField (Localization.AtPrime Q) :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax_locQ
    let r' := Q.comap (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)
    have hfield_quot : IsField (Localization.AtPrime r' ⧸
        (p.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime r'))) :=
      (Ideal.Fiber.algEquivAux₂ p Q).toRingEquiv.symm.toMulEquiv.isField hfield_locQ
    have heq_comap : (p.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime r')) =
        IsLocalRing.maximalIdeal (Localization.AtPrime r') :=
      IsLocalRing.eq_maximalIdeal ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
        hfield_quot)
    have hkey : ∀ (r : Ideal S) [r.IsPrime] (_hr : r = q),
        (p.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime r)) =
          IsLocalRing.maximalIdeal (Localization.AtPrime r) →
        p.map ((algebraMap S (Localization.AtPrime q)).comp φ) =
          IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
      rintro r _ rfl h; rwa [Ideal.map_map] at h
    exact hkey r' hQ_under heq_comap
  have hcomp_loc : (Localization.localRingHom pPt.asIdeal qPt.asIdeal φ hpq).comp
      (algebraMap R (Localization.AtPrime pPt.asIdeal)) =
      (algebraMap S (Localization.AtPrime qPt.asIdeal)).comp φ :=
    RingHom.ext (Localization.localRingHom_to_map pPt.asIdeal qPt.asIdeal φ hpq)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp_loc]
  exact hp_map_q

private lemma map_maximalIdeal_stalkMap_of_localRingHom
    {X Y : Scheme.{u}} (g : X ⟶ Y) {x : X}
    (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) (hx : x ∈ V)
    (hmax_loc : (IsLocalRing.maximalIdeal
        (Localization.AtPrime (hU.primeIdealOf ⟨g x, hVU hx⟩).asIdeal)).map
      (Localization.localRingHom
        (hU.primeIdealOf ⟨g x, hVU hx⟩).asIdeal
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal
        (g.appLE U V hVU).hom
        congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal)) :
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (g x))).map (g.stalkMap x).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let arrowIso := IsAffineOpen.arrowStalkMapIso g U hU V hV hVU hx
  let eL : Y.presheaf.stalk (g x) ≃+*
      Localization.AtPrime (hU.primeIdealOf ⟨g x, hVU hx⟩).asIdeal :=
    (Arrow.leftFunc.mapIso arrowIso).commRingCatIsoToRingEquiv
  let eR : X.presheaf.stalk x ≃+*
      Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    (Arrow.rightFunc.mapIso arrowIso).commRingCatIsoToRingEquiv
  have hcomm_stalk : eR.symm.toRingHom.comp
      (Localization.localRingHom
        (hU.primeIdealOf ⟨g x, hVU hx⟩).asIdeal (hV.primeIdealOf ⟨x, hx⟩).asIdeal
        (g.appLE U V hVU).hom
        congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm) =
      (g.stalkMap x).hom.comp eL.symm.toRingHom :=
    (congrArg CommRingCat.Hom.hom arrowIso.inv.w).symm
  rw [← IsLocalRing.map_maximalIdeal_of_surjective eL.symm.toRingHom eL.symm.surjective,
    Ideal.map_map, ← hcomm_stalk, ← Ideal.map_map, hmax_loc,
    IsLocalRing.map_maximalIdeal_of_surjective eR.symm.toRingHom eR.symm.surjective]

/-- **Kernel unramifiedness equivalence.** The underlying scheme morphism of `f : A ⟶ B` is
unramified if and only if the scheme-theoretic kernel `(ker f).X.hom` is unramified over
`Spec K`. -/
theorem unramified_toSchemeHom_iff_unramified_ker (f : A ⟶ B) :
    Unramified (Hom.toSchemeHom f) ↔ Unramified (ker f).X.hom := by
  refine ⟨fun hf ↦ MorphismProperty.of_isPullback (isPullback_kerι_left f) hf,
    fun hker ↦ ?_⟩
  rw [unramified_toSchemeHom_iff_stalkMap_zeroPoint,
    ← cotangentMap_surjective_iff_formallyUnramified_stalkMap_zeroPoint]
  have hfu_fib := formallyUnramified_fiber_zeroPoint_of_unramified_ker f hker
  obtain ⟨_, ⟨U, hU, rfl⟩, h0B, -⟩ :=
    B.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ B.zeroPoint) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, h0A, hVU⟩ :=
    A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (show A.zeroPoint ∈ (Hom.toSchemeHom f) ⁻¹ᵁ U by
        change Hom.toSchemeHom f A.zeroPoint ∈ U; rwa [toSchemeHom_zeroPoint])
      (U.is_open'.preimage (Hom.toSchemeHom f).continuous)
  let pPt := hU.primeIdealOf ⟨(Hom.toSchemeHom f) A.zeroPoint, hVU h0A⟩
  let qPt := hV.primeIdealOf ⟨A.zeroPoint, h0A⟩
  have hpq_pt : PrimeSpectrum.comap ((Hom.toSchemeHom f).appLE U V hVU).hom qPt = pPt :=
    IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU h0A
  have hpPt_img : hU.fromSpec pPt = B.zeroPoint :=
    (hU.fromSpec_primeIdealOf ⟨(Hom.toSchemeHom f) A.zeroPoint, hVU h0A⟩).trans
      (toSchemeHom_zeroPoint f)
  have hzar : IsZariskiLocalAtSource @FormallyUnramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @FormallyUnramified.{u})
      (Q := @RingHom.FormallyUnramified)
  have hfu_Vfib : FormallyUnramified
      ((hV.fromSpec ≫ Hom.toSchemeHom f).fiberToSpecResidueField B.zeroPoint) := by
    dsimp only [Scheme.Hom.fiberToSpecResidueField] at hfu_fib ⊢
    refine (MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified)
      (pullbackRightPullbackFstIso (Hom.toSchemeHom f) _ hV.fromSpec).hom _).mp ?_
    rw [pullbackRightPullbackFstIso_hom_snd]
    have : IsOpenImmersion
        (pullback.snd hV.fromSpec
          (pullback.fst (Hom.toSchemeHom f) (B.toScheme.fromSpecResidueField B.zeroPoint))) :=
      MorphismProperty.pullback_snd _ _ hV.isOpenImmersion_fromSpec
    exact IsZariskiLocalAtSource.comp hfu_fib _
  have hcomm_aff : hV.fromSpec ≫ Hom.toSchemeHom f =
      Spec.map ((Hom.toSchemeHom f).appLE U V hVU) ≫ hU.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec (Hom.toSchemeHom f) hU hV hVU).symm
  have hopen_U : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hpb_aff : IsPullback (𝟙 _) (Spec.map ((Hom.toSchemeHom f).appLE U V hVU))
      (hV.fromSpec ≫ Hom.toSchemeHom f) hU.fromSpec :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, hcomm_aff]⟩
  have hfu_spec_fib : FormallyUnramified
      ((Spec.map (CommRingCat.ofHom
        ((Hom.toSchemeHom f).appLE U V hVU).hom)).fiberToSpecResidueField pPt) := by
    have hφ : CommRingCat.ofHom ((Hom.toSchemeHom f).appLE U V hVU).hom =
        (Hom.toSchemeHom f).appLE U V hVU := by ext; rfl
    rw [hφ]
    refine MorphismProperty.of_isPullback
      (isPullback_fiberToSpecResidueField_of_isPullback hpb_aff pPt) ?_
    rwa [hpPt_img]
  have hmax_stalk := map_maximalIdeal_stalkMap_of_localRingHom (Hom.toSchemeHom f) U hU V hV hVU
    h0A (map_maximalIdeal_localRingHom_of_formallyUnramified_fiber
      ((Hom.toSchemeHom f).appLE U V hVU).hom ((Hom.toSchemeHom f).finiteType_appLE hU hV hVU)
      pPt qPt hpq_pt hfu_spec_fib)
  let eCongr := (B.toScheme.presheaf.stalkCongr
    (.of_eq (toSchemeHom_zeroPoint f).symm)).commRingCatIsoToRingEquiv
  refine cotangentMap_surjective_of_map_maximalIdeal_eq f ?_
  rw [stalkMapZeroPoint_eq_stalkCongr_comp, CommRingCat.hom_comp, ← Ideal.map_map,
    show (IsLocalRing.maximalIdeal _).map
        ((B.toScheme.presheaf.stalkCongr (.of_eq (toSchemeHom_zeroPoint f).symm)).hom).hom =
        IsLocalRing.maximalIdeal _ from
      IsLocalRing.map_maximalIdeal_of_surjective eCongr.toRingHom eCongr.surjective,
    hmax_stalk]

/-- For any isogeny `f : A ⟶ B`, `Hom.toSchemeHom f` is étale if and only if `(ker f).X.hom` is
étale over `Spec K`. -/
theorem IsIsogeny.etale_toSchemeHom_iff_etale_ker {f : A ⟶ B} (hf : IsIsogeny f) :
    Etale (Hom.toSchemeHom f) ↔ Etale (ker f).X.hom := by
  refine ⟨fun hf_et ↦ MorphismProperty.of_isPullback (isPullback_kerι_left f) hf_et,
    fun hker_et ↦ ?_⟩
  have hunram : Unramified (Hom.toSchemeHom f) :=
    (unramified_toSchemeHom_iff_unramified_ker f).mpr inferInstance
  have : Flat (Hom.toSchemeHom f) := IsIsogeny.flat hf
  have : FormallyUnramified (Hom.toSchemeHom f) := hunram.toFormallyUnramified
  exact Etale.of_formallyUnramified_of_flat (Hom.toSchemeHom f)

/-- If `A.dim = B.dim` and `Hom.toSchemeHom f` is unramified, then `f` is an isogeny. -/
private lemma isIsogeny_of_unramified_toSchemeHom_of_dim_eq (f : A ⟶ B) (hdim : A.dim = B.dim)
    (hunram : Unramified (Hom.toSchemeHom f)) : IsIsogeny f := by
  have hker_unram : Unramified (ker f).X.hom :=
    (unramified_toSchemeHom_iff_unramified_ker f).mp hunram
  have : LocallyOfFiniteType (ker f).X.hom := hker_unram.toLocallyOfFiniteType
  have : FormallyUnramified (ker f).X.hom := hker_unram.toFormallyUnramified
  exact (isIsogeny_iff_locallyQuasiFinite_ker_and_dim_eq f).mpr ⟨inferInstance, hdim⟩

/-- If `A.dim = B.dim`, then `Hom.toSchemeHom f` is étale if and only if `tangentSpaceMap f` is
injective. -/
theorem etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq (f : A ⟶ B)
    (hdim : A.dim = B.dim) :
    Etale (Hom.toSchemeHom f) ↔ Function.Injective (tangentSpaceMap f) := by
  refine ⟨fun _ ↦ (unramified_toSchemeHom_iff_tangentMap_injective f).mp inferInstance,
    fun hinj ↦ ?_⟩
  have hunram := (unramified_toSchemeHom_iff_tangentMap_injective f).mpr hinj
  have : Flat (Hom.toSchemeHom f) :=
    IsIsogeny.flat (isIsogeny_of_unramified_toSchemeHom_of_dim_eq f hdim hunram)
  have : FormallyUnramified (Hom.toSchemeHom f) := hunram.toFormallyUnramified
  exact Etale.of_formallyUnramified_of_flat (Hom.toSchemeHom f)

/-- If `A.dim = B.dim` and `Hom.toSchemeHom f` is étale, then `f` is automatically an isogeny. -/
theorem isIsogeny_of_etale_toSchemeHom_of_dim_eq (f : A ⟶ B) (hdim : A.dim = B.dim)
    [Etale (Hom.toSchemeHom f)] : IsIsogeny f :=
  isIsogeny_of_unramified_toSchemeHom_of_dim_eq f hdim inferInstance

/-- If `A.dim = B.dim`, then `tangentSpaceMap f` is injective if and only if it is bijective. -/
theorem tangentMap_injective_iff_bijective_of_dim_eq (f : A ⟶ B) (hdim : A.dim = B.dim) :
    Function.Injective (tangentSpaceMap f) ↔ Function.Bijective (tangentSpaceMap f) := by
  have hfin : Module.finrank K A.TangentSpace = Module.finrank K B.TangentSpace := by
    have h : (Module.finrank K A.TangentSpace : WithBot ℕ∞) =
        (Module.finrank K B.TangentSpace : WithBot ℕ∞) := by
      rw [finrank_tangentSpace_eq_dim, finrank_tangentSpace_eq_dim, hdim]
    exact_mod_cast h
  exact ⟨fun hinj ↦ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩, fun hbij ↦ hbij.1⟩

/-- **Explicit `K`-linear tangent isomorphism of an étale homomorphism.** When `A.dim = B.dim` and
`Hom.toSchemeHom f` is étale, `tangentSpaceMap f` upgrades to
`A.TangentSpace ≃ₗ[K] B.TangentSpace`. -/
def tangentLinearEquivOfEtale (f : A ⟶ B) (hdim : A.dim = B.dim)
    [Etale (Hom.toSchemeHom f)] : A.TangentSpace ≃ₗ[K] B.TangentSpace :=
  LinearEquiv.ofBijective (tangentSpaceMap f)
    ((tangentMap_injective_iff_bijective_of_dim_eq f hdim).mp
      ((etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq f hdim).mp inferInstance))

@[simp, grind =]
theorem tangentLinearEquivOfEtale_apply (f : A ⟶ B) (hdim : A.dim = B.dim)
    [Etale (Hom.toSchemeHom f)] (v : A.TangentSpace) :
    tangentLinearEquivOfEtale f hdim v = tangentSpaceMap f v := by
  rw [tangentLinearEquivOfEtale]; rfl

/-- **Explicit `K`-linear tangent isomorphism of an étale isogeny.** Any étale isogeny `f : A ⟶ B`
induces a `K`-linear isomorphism `A.TangentSpace ≃ₗ[K] B.TangentSpace` acting as
`tangentSpaceMap f`. -/
def IsIsogeny.tangentLinearEquivOfEtale {f : A ⟶ B} (hf : IsIsogeny f)
    [Etale (Hom.toSchemeHom f)] : A.TangentSpace ≃ₗ[K] B.TangentSpace :=
  AbelianVariety.tangentLinearEquivOfEtale f (IsIsogeny.dim_eq hf)

@[simp, grind =]
theorem IsIsogeny.tangentLinearEquivOfEtale_apply {f : A ⟶ B} (hf : IsIsogeny f)
    [Etale (Hom.toSchemeHom f)] (v : A.TangentSpace) :
    hf.tangentLinearEquivOfEtale v = tangentSpaceMap f v := by
  rw [IsIsogeny.tangentLinearEquivOfEtale, AbelianVariety.tangentLinearEquivOfEtale_apply]

/-- **Five-way differential and kernel criterion for étale isogenies.** Assuming `A.dim = B.dim`,
the following are equivalent for any homomorphism `f : A ⟶ B`:
1. `IsIsogeny f ∧ Etale (Hom.toSchemeHom f)`;
2. `IsIsogeny f ∧ Etale (ker f).X.hom`;
3. `Etale (Hom.toSchemeHom f)`;
4. `Function.Injective (tangentSpaceMap f)`;
5. `Function.Bijective (tangentSpaceMap f)`. -/
theorem etale_toSchemeHom_tfae (f : A ⟶ B) (hdim : A.dim = B.dim) :
    List.TFAE
      [IsIsogeny f ∧ Etale (Hom.toSchemeHom f),
       IsIsogeny f ∧ Etale (ker f).X.hom,
       Etale (Hom.toSchemeHom f),
       Function.Injective (tangentSpaceMap f),
       Function.Bijective (tangentSpaceMap f)] := by
  tfae_have 1 ↔ 2 := and_congr_right fun hf ↦ hf.etale_toSchemeHom_iff_etale_ker
  tfae_have 1 → 3 := fun h ↦ h.2
  tfae_have 3 → 1 := fun het ↦
    ⟨@isIsogeny_of_etale_toSchemeHom_of_dim_eq _ _ _ _ f hdim het, het⟩
  tfae_have 3 ↔ 4 := etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq f hdim
  tfae_have 4 ↔ 5 := tangentMap_injective_iff_bijective_of_dim_eq f hdim
  tfae_finish

end EtaleDifferentialCriterion

/-! ### Multiplication `[n]_A` étaleness and positive-characteristic inseparability -/

section MulByEtaleAndInseparability

/-- When `(n : K) ≠ 0`, `mulBy A n` has étale underlying scheme morphism on any abelian variety
`A` over `K`. -/
theorem etale_mulBy_of_ne_zero (A : AbelianVariety K) {n : ℤ} (hn : (n : K) ≠ 0) :
    Etale (Hom.toSchemeHom (mulBy A n)) := by
  rw [etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq (mulBy A n) rfl, tangentSpaceMap_mulBy]
  intro v₁ v₂ hv
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
    ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K] at hv
  exact smul_right_injective _ hn hv

/-- When `(n : K) ≠ 0`, the `n`-torsion group scheme `torsion A n` is étale over `Spec K`. -/
theorem etale_torsion_of_ne_zero (A : AbelianVariety K) {n : ℤ} (hn : (n : K) ≠ 0) :
    Etale (torsion A n).X.hom := by
  rw [torsion_eq_ker_mulBy]
  exact (isIsogeny_mulBy_of_ne_zero A hn).etale_toSchemeHom_iff_etale_ker.mp
    (etale_mulBy_of_ne_zero A hn)

/-- If `[n]_A` is an isogeny and `(n : K) ≠ 0`, then both `[n]_A` and `(torsion A n).X.hom` are
étale. -/
theorem IsIsogeny.etale_mulBy_and_torsion {A : AbelianVariety K} {n : ℤ}
    (hf : IsIsogeny (mulBy A n)) (hn : (n : K) ≠ 0) :
    Etale (Hom.toSchemeHom (mulBy A n)) ∧ Etale (torsion A n).X.hom := by
  have het := etale_mulBy_of_ne_zero A hn
  exact ⟨het, torsion_eq_ker_mulBy A n ▸ hf.etale_toSchemeHom_iff_etale_ker.mp het⟩

/-- Because `A.dim = (Module.finrank K A.TangentSpace : WithBot ℕ∞)` is a finite natural number,
`1 ≤ A.dim` holds if and only if `A.dim ≠ 0`. -/
@[simp]
theorem one_le_dim_iff_dim_ne_zero (A : AbelianVariety K) :
    1 ≤ A.dim ↔ A.dim ≠ 0 := by
  rw [← finrank_tangentSpace_eq_dim]
  refine ⟨fun h h0 ↦ absurd (h0 ▸ h : (1 : WithBot ℕ∞) ≤ 0) (by decide), fun h0 ↦ ?_⟩
  have h1 : 1 ≤ Module.finrank K A.TangentSpace :=
    Nat.one_le_iff_ne_zero.mpr fun hf ↦ h0 (by rw [hf]; rfl)
  exact_mod_cast h1

/-- When `(n : K) = 0`, the tangent differential `tangentSpaceMap (mulBy A n)` vanishes. -/
theorem tangentMap_mulBy_eq_zero_of_cast_eq_zero (A : AbelianVariety K) {n : ℤ}
    (hn : (n : K) = 0) :
    tangentSpaceMap (mulBy A n) = 0 := by
  rw [tangentSpaceMap_mulBy, ← Int.cast_smul_eq_zsmul K, hn, zero_smul]

/-- When `(n : K) = 0` and `1 ≤ Module.finrank K A.TangentSpace`, `[n]_A` is not unramified. -/
theorem not_unramified_mulBy_of_cast_eq_zero {A : AbelianVariety K} {n : ℤ}
    (hn : (n : K) = 0) (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    ¬ Unramified (Hom.toSchemeHom (mulBy A n)) := by
  rw [unramified_toSchemeHom_iff_tangentMap_injective,
    tangentMap_mulBy_eq_zero_of_cast_eq_zero A hn]
  have : Nontrivial A.TangentSpace := Module.finrank_pos_iff.mp hA
  obtain ⟨v, hv⟩ := exists_ne (0 : A.TangentSpace)
  exact fun hinj ↦ hv (hinj (by simp))

/-- When `(n : K) = 0` and `1 ≤ Module.finrank K A.TangentSpace`, `[n]_A` is not étale. -/
theorem not_etale_mulBy_of_cast_eq_zero {A : AbelianVariety K} {n : ℤ}
    (hn : (n : K) = 0) (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    ¬ Etale (Hom.toSchemeHom (mulBy A n)) := by
  intro; exact not_unramified_mulBy_of_cast_eq_zero hn hA inferInstance

/-- **Inseparability of `[n]_A` in characteristic `p ∣ n` (`A.dim ≠ 0` form).** When
`[CharP K p]`, `(p : ℤ) ∣ n`, and `A.dim ≠ 0`, `tangentSpaceMap (mulBy A n) = 0` and `[n]_A` is
neither unramified nor étale. -/
theorem not_unramified_and_not_etale_mulBy_of_charP_dvd {A : AbelianVariety K}
    (p : ℕ) [CharP K p] {n : ℤ} (hdvd : (p : ℤ) ∣ n) (hdim : A.dim ≠ 0) :
    tangentSpaceMap (mulBy A n) = 0 ∧
      ¬ Unramified (Hom.toSchemeHom (mulBy A n)) ∧
      ¬ Etale (Hom.toSchemeHom (mulBy A n)) := by
  have hn : (n : K) = 0 := by
    obtain ⟨q, rfl⟩ := hdvd
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have hfin : 1 ≤ Module.finrank K A.TangentSpace :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hdim (by rw [← finrank_tangentSpace_eq_dim, h0]; rfl)
  exact ⟨tangentMap_mulBy_eq_zero_of_cast_eq_zero A hn,
    not_unramified_mulBy_of_cast_eq_zero hn hfin, not_etale_mulBy_of_cast_eq_zero hn hfin⟩

/-- **Inseparability of `[n]_A` in characteristic `p ∣ n` (`1 ≤ A.dim` form).** When
`[CharP K p]`, `(p : ℤ) ∣ n`, and `1 ≤ A.dim`, `tangentSpaceMap (mulBy A n) = 0` and `[n]_A` is
neither unramified nor étale. -/
theorem not_unramified_and_not_etale_mulBy_of_charP_dvd_of_one_le_dim {A : AbelianVariety K}
    (p : ℕ) [CharP K p] {n : ℤ} (hdvd : (p : ℤ) ∣ n) (hdim : 1 ≤ A.dim) :
    tangentSpaceMap (mulBy A n) = 0 ∧
      ¬ Unramified (Hom.toSchemeHom (mulBy A n)) ∧
      ¬ Etale (Hom.toSchemeHom (mulBy A n)) :=
  not_unramified_and_not_etale_mulBy_of_charP_dvd p hdvd
    ((one_le_dim_iff_dim_ne_zero A).mp hdim)

end MulByEtaleAndInseparability

/-! ### Characteristic-zero isogeny category equivalence -/

section CharZeroIsogenyCategory

variable [CharZero K] {A B : AbelianVariety K}

/-- **Characteristic-zero characterization of isogenies in `IsogenyCategory K`.** Over a field `K`
of characteristic zero, a homomorphism `f : A ⟶ B` of abelian varieties is an isogeny if and only
if `(toIsogenyCategory K).map f` is an isomorphism in `IsogenyCategory K`. -/
theorem isIsogeny_iff_isIso_map_toIsogenyCategory (f : A ⟶ B) :
    IsIsogeny f ↔ IsIso ((toIsogenyCategory K).map f) := by
  refine ⟨isIso_map_toIsogenyCategory_of_isIsogeny, fun _ ↦ ?_⟩
  obtain ⟨hdim, hbij⟩ := bijective_tangentMap_of_isIso_map_toIsogenyCategory f
  have : Etale (Hom.toSchemeHom f) :=
    (etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq f hdim).mpr hbij.1
  exact isIsogeny_of_etale_toSchemeHom_of_dim_eq f hdim

/-- **Every characteristic-zero isogeny is étale.** Over a field `K` of characteristic zero, every
isogeny `f : A ⟶ B` has étale underlying scheme morphism. -/
theorem IsIsogeny.etale_toSchemeHom_of_charZero {f : A ⟶ B} (hf : IsIsogeny f) :
    Etale (Hom.toSchemeHom f) := by
  have : IsIso ((toIsogenyCategory K).map f) := isIso_map_toIsogenyCategory_of_isIsogeny hf
  obtain ⟨hdim, hbij⟩ := bijective_tangentMap_of_isIso_map_toIsogenyCategory f
  exact (etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq f hdim).mpr hbij.1

/-- **Every characteristic-zero isogeny has étale kernel.** Over a field `K` of characteristic
zero, the kernel group scheme `ker f` of every isogeny `f : A ⟶ B` is étale over `Spec K`. -/
theorem IsIsogeny.etale_ker_of_charZero {f : A ⟶ B} (hf : IsIsogeny f) :
    Etale (ker f).X.hom :=
  hf.etale_toSchemeHom_iff_etale_ker.mp hf.etale_toSchemeHom_of_charZero

end CharZeroIsogenyCategory

/-! ### Cube-ample `[n]_A` isogenies and arbitrary-characteristic `IsogenyCategory` -/

section CubeAmpleMulByIsogeny

/-- If `M ∈ Pic(A)` is ample and satisfies `[n]_A^* M = M ^ (n ^ 2)` for `n ≠ 0`, then the
underlying scheme of `torsion A n` is quasi-affine. -/
theorem isQuasiAffine_torsion_of_isAmple_of_pullback_mulBy_eq_zpow_sq {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hM : M.IsAmple) {n : ℤ} (hn : n ≠ 0)
    (hquad : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M = M ^ (n ^ 2)) :
    (torsion A n).X.left.IsQuasiAffine :=
  isQuasiAffine_of_isAffineHom_of_pullback_mulBy_eq_zpow_sq hM hn hquad (torsionι A n).left
    ⟨(torsion A n).X.hom, torsionι_left_comp_mulBy A n⟩

/-- If `M ∈ Pic(A)` is ample and satisfies `[n]_A^* M = M ^ (n ^ 2)` for `n ≠ 0`, then
`(torsion A n).X.hom : A[n] ⟶ Spec K` is finite. -/
theorem isFinite_torsion_of_isAmple_of_pullback_mulBy_eq_zpow_sq {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hM : M.IsAmple) {n : ℤ} (hn : n ≠ 0)
    (hquad : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M = M ^ (n ^ 2)) :
    IsFinite (torsion A n).X.hom := by
  have : (torsion A n).X.left.IsQuasiAffine :=
    isQuasiAffine_torsion_of_isAmple_of_pullback_mulBy_eq_zpow_sq hM hn hquad
  exact PaperLib.AlgebraicGeometry.isFinite_of_isProper_of_isQuasiAffine (torsion A n).X.hom

/-- **Multiplication by `n ≠ 0` is an isogeny under a quadratically scaled ample class.** If `A`
carries an ample class `M ∈ Pic(A)` with `[n]_A^* M = M ^ (n ^ 2)` for `n ≠ 0`, then
`mulBy A n : A ⟶ A` is an isogeny. -/
theorem isIsogeny_mulBy_of_isAmple_of_pullback_mulBy_eq_zpow_sq {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hM : M.IsAmple) {n : ℤ} (hn : n ≠ 0)
    (hquad : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M = M ^ (n ^ 2)) :
    IsIsogeny (mulBy A n) := by
  rw [isIsogeny_iff_isFinite_ker_and_dim_eq, ← torsion_eq_ker_mulBy]
  exact ⟨isFinite_torsion_of_isAmple_of_pullback_mulBy_eq_zpow_sq hM hn hquad, rfl⟩

/-- If `L ∈ Pic(A)` is ample and satisfies the cube identity, then for every `n ≠ 0`, the
underlying scheme of `torsion A n` is quasi-affine. -/
theorem isQuasiAffine_torsion_of_isAmple_of_satisfiesCubeIdentity {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) (hcube : SatisfiesCubeIdentity A L)
    {n : ℤ} (hn : n ≠ 0) :
    (torsion A n).X.left.IsQuasiAffine :=
  isQuasiAffine_of_isAffineHom_of_comp_mulBy_eq_zeroSection hL hcube hn (torsionι A n).left
    ⟨(torsion A n).X.hom, torsionι_left_comp_mulBy A n⟩

/-- If `L ∈ Pic(A)` is ample and satisfies the cube identity, then for every `n ≠ 0`, the
structure morphism `(torsion A n).X.hom : A[n] ⟶ Spec K` is finite. -/
theorem isFinite_torsion_of_isAmple_of_satisfiesCubeIdentity {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) (hcube : SatisfiesCubeIdentity A L)
    {n : ℤ} (hn : n ≠ 0) :
    IsFinite (torsion A n).X.hom := by
  have : (torsion A n).X.left.IsQuasiAffine :=
    isQuasiAffine_torsion_of_isAmple_of_satisfiesCubeIdentity hL hcube hn
  exact PaperLib.AlgebraicGeometry.isFinite_of_isProper_of_isQuasiAffine (torsion A n).X.hom

/-- **Multiplication by `n ≠ 0` is an isogeny under a cube-ample bundle.** If an abelian variety
`A` admits an ample line-bundle class `L ∈ Pic(A)` satisfying `SatisfiesCubeIdentity A L`, then
`mulBy A n : A ⟶ A` is an isogeny for every nonzero integer `n ≠ 0`. -/
theorem isIsogeny_mulBy_of_isAmple_of_satisfiesCubeIdentity {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) (hcube : SatisfiesCubeIdentity A L)
    {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (mulBy A n) := by
  rw [isIsogeny_iff_isFinite_ker_and_dim_eq, ← torsion_eq_ker_mulBy]
  exact ⟨isFinite_torsion_of_isAmple_of_satisfiesCubeIdentity hL hcube hn, rfl⟩

/-- When `A` admits a cube-ample line-bundle class and `(n : K) ≠ 0`, `mulBy A n` is an étale
isogeny and `torsion A n` is finite étale over `Spec K`. -/
theorem isIsogeny_and_etale_mulBy_of_isAmple_of_satisfiesCubeIdentity {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) (hcube : SatisfiesCubeIdentity A L)
    {n : ℤ} (hnK : (n : K) ≠ 0) :
    IsIsogeny (mulBy A n) ∧
      Etale (Hom.toSchemeHom (mulBy A n)) ∧
      IsFinite (torsion A n).X.hom ∧
      Etale (torsion A n).X.hom := by
  have hn : n ≠ 0 := fun h0 ↦ hnK (by simp [h0])
  have hisog := isIsogeny_mulBy_of_isAmple_of_satisfiesCubeIdentity hL hcube hn
  obtain ⟨het_f, het_tor⟩ := hisog.etale_mulBy_and_torsion hnK
  exact ⟨hisog, het_f, isFinite_torsion_of_isAmple_of_satisfiesCubeIdentity hL hcube hn, het_tor⟩

/-- **Arbitrary-characteristic characterization of isogenies in `IsogenyCategory K` under
cube-ample bundles.** Over any field `K`, if `A` and `B` carry ample line-bundle classes satisfying
`SatisfiesCubeIdentity`, then a homomorphism `f : A ⟶ B` is an isogeny if and only if
`(toIsogenyCategory K).map f` is an isomorphism in `IsogenyCategory K`. -/
theorem isIsogeny_iff_isIso_map_toIsogenyCategory_of_satisfiesCubeIdentity
    {A B : AbelianVariety K} (f : A ⟶ B)
    {LA : LineBundleClass A.toScheme} (hLA : LA.IsAmple) (hcubeA : SatisfiesCubeIdentity A LA)
    {LB : LineBundleClass B.toScheme} (hLB : LB.IsAmple) (hcubeB : SatisfiesCubeIdentity B LB) :
    IsIsogeny f ↔ IsIso ((toIsogenyCategory K).map f) :=
  (isIso_map_toIsogenyCategory_iff_of_isIsogeny_mulBy f
    (fun m hm ↦ isIsogeny_mulBy_of_isAmple_of_satisfiesCubeIdentity hLA hcubeA
      (n := (m : ℤ)) (Int.natCast_ne_zero.mpr hm.ne'))
    (fun m hm ↦ isIsogeny_mulBy_of_isAmple_of_satisfiesCubeIdentity hLB hcubeB
      (n := (m : ℤ)) (Int.natCast_ne_zero.mpr hm.ne'))).symm

end CubeAmpleMulByIsogeny

/-! ### `[Nontrivial]` witnesses over `ℚ` and `ZMod 2` -/

section Witnesses

/-- Supersingular elliptic Weierstrass curve `Y² + Y = X³` (`⟨0, 0, 1, 0, 0⟩`) over
`𝔽₂ = ZMod 2`, with discriminant `Δ = -27 = 1 ≠ 0` in `ZMod 2`. -/
def f2SupersingularCurve : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩

/-- `f2SupersingularCurve` is an elliptic curve over `ZMod 2`. -/
instance instIsEllipticF2SupersingularCurve : f2SupersingularCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; decide

/-- **Domain-authentic `[Nontrivial]` witness over `ℚ`.** On the `1`-dimensional abelian variety
`E = ratCongruentCurve.toAbelianVariety` ($Y^2 = X^3 - X$ over `ℚ`), `[2]_E` is an étale isogeny
of degree `4` whose `2`-torsion `torsion E 2` is finite étale over `Spec ℚ` and whose image in
`IsogenyCategory ℚ` is an isomorphism, whereas `[0]_E` is neither an isogeny, nor étale, nor an
isomorphism in `IsogenyCategory ℚ`. -/
theorem exists_rat_elliptic_etale_isogeny_and_not_etale_zero :
    let E := ratCongruentCurve.toAbelianVariety
    E.dim = 1 ∧
      IsIsogeny (mulBy E 2) ∧
      degree (mulBy E 2) = 4 ∧
      Etale (Hom.toSchemeHom (mulBy E 2)) ∧
      IsFinite (torsion E 2).X.hom ∧
      Etale (torsion E 2).X.hom ∧
      IsIso ((toIsogenyCategory ℚ).map (mulBy E 2)) ∧
      ¬ IsIsogeny (mulBy E 0) ∧
      ¬ Etale (Hom.toSchemeHom (mulBy E 0)) ∧
      ¬ IsIso ((toIsogenyCategory ℚ).map (mulBy E 0)) := by
  let E := ratCongruentCurve.toAbelianVariety
  have hdim : E.dim = 1 := ratCongruentCurve.dim_toAbelianVariety
  have hisog2 : IsIsogeny (mulBy E 2) :=
    isIsogeny_mulBy_toAbelianVariety ratCongruentCurve (by decide)
  obtain ⟨het2, het_tor2⟩ := hisog2.etale_mulBy_and_torsion (by norm_num)
  have hfin_tor2 : IsFinite (torsion E 2).X.hom :=
    torsion_eq_ker_mulBy E 2 ▸
      ((isIsogeny_iff_isFinite_ker_and_dim_eq (mulBy E 2)).mp hisog2).1
  have hnot_isog0 : ¬ IsIsogeny (mulBy E 0) := by
    rw [isIsogeny_mulBy_zero_iff, hdim]; exact one_ne_zero
  have hfin_tan : 1 ≤ Module.finrank ℚ E.TangentSpace := by
    rw [finrank_tangentSpace_toAbelianVariety]
  exact ⟨hdim, hisog2, degree_mulBy_toAbelianVariety ratCongruentCurve (by decide),
    het2, hfin_tor2, het_tor2,
    (isIsogeny_iff_isIso_map_toIsogenyCategory (mulBy E 2)).mp hisog2,
    hnot_isog0, not_etale_mulBy_of_cast_eq_zero (by simp) hfin_tan,
    mt (isIsogeny_iff_isIso_map_toIsogenyCategory (mulBy E 0)).mpr hnot_isog0⟩

/-- **Domain-authentic `[Nontrivial]` separation witness in positive characteristic (`𝔽₂`).**
On `E = f2SupersingularCurve.toAbelianVariety` ($Y^2 + Y = X^3$ over `ZMod 2`), `[2]_E` is an
isogeny of degree `4` that is neither étale nor unramified (`(2 : ZMod 2) = 0`), whereas `[3]_E`
is an étale isogeny of degree `9` (`(3 : ZMod 2) = 1 ≠ 0`) with étale `3`-torsion `torsion E 3`,
sharply separating `IsIsogeny` from `Etale` and `Unramified`. -/
theorem exists_zmod2_elliptic_isogeny_not_etale_and_etale_isogeny :
    let E := f2SupersingularCurve.toAbelianVariety
    E.dim = 1 ∧
      IsIsogeny (mulBy E 2) ∧
      degree (mulBy E 2) = 4 ∧
      ¬ Unramified (Hom.toSchemeHom (mulBy E 2)) ∧
      ¬ Etale (Hom.toSchemeHom (mulBy E 2)) ∧
      IsIsogeny (mulBy E 3) ∧
      degree (mulBy E 3) = 9 ∧
      Etale (Hom.toSchemeHom (mulBy E 3)) ∧
      Etale (torsion E 3).X.hom := by
  let E := f2SupersingularCurve.toAbelianVariety
  have hdim : E.dim = 1 := f2SupersingularCurve.dim_toAbelianVariety
  have h1le : 1 ≤ E.dim := by rw [hdim]
  obtain ⟨-, hnot_unram2, hnot_et2⟩ :=
    not_unramified_and_not_etale_mulBy_of_charP_dvd_of_one_le_dim 2 (dvd_refl (2 : ℤ)) h1le
  have hisog3 : IsIsogeny (mulBy E 3) :=
    isIsogeny_mulBy_toAbelianVariety f2SupersingularCurve (by decide)
  obtain ⟨het3, het_tor3⟩ := hisog3.etale_mulBy_and_torsion (by decide)
  exact ⟨hdim, isIsogeny_mulBy_toAbelianVariety f2SupersingularCurve (by decide),
    degree_mulBy_toAbelianVariety f2SupersingularCurve (by decide), hnot_unram2, hnot_et2,
    hisog3, degree_mulBy_toAbelianVariety f2SupersingularCurve (by decide), het3, het_tor3⟩

end Witnesses

end

end TauCeti.AlgebraicGeometry.AbelianVariety

end
