module

public import PaperLib.AlgebraicGeometry.Geometrically.ClosureReduction
public import PaperLib.AlgebraicGeometry.Geometrically.Irreducible
public import PaperLib.AlgebraicGeometry.AbelianVariety.AbelianSubvariety

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Galois Descent of Abelian Subvarieties and Closed Subschemes

Under standard Lean axioms, this module develops faithful-flatness and Galois-descent machinery
for closed subschemes and abelian subvarieties along a Galois field extension `L / K` (in
particular `AlgebraicClosure K / K` in characteristic `0`):

1. **Faithful flatness of field base change on ideal sheaves**: for any field extension `L / K`
   and any `K`-scheme `f : X ⟶ Spec K`, pullback along `pullback.fst f (Spec L → Spec K)`
   reflects ideal-sheaf order (`comap_pullback_fst_le_iff`) and hence is injective on
   `IdealSheafData`.
2. **Galois descent of closed subschemes**: for any Galois extension `L / K` and any closed
   subscheme `J` of `X ×_{Spec K} Spec L` invariant under `baseChangeFieldAut f σ` for all
   `σ : L ≃ₐ[K] L`, the pushforward `I := J.map (pullback.fst f _)` satisfies
   `I.comap (pullback.fst f _) = J` (`comap_map_pullback_fst_of_galois_invariant`).
3. **Galois action on abelian varieties**: transport of `baseChangeFieldAut` to
   `abelianBaseChangeAut A L σ : (A.baseChange L).toScheme ≅ (A.baseChange L).toScheme`, its
   compatibility with `baseChangeProj`, `baseChangeRationalPointsMap`, and `translateSubscheme`.
4. **Galois descent of abelian subvarieties**: if `K` has characteristic `0` and `B'` is a
   `Gal(Ω/K)`-invariant abelian subvariety of `A.baseChange Ω` (for `Ω = AlgebraicClosure K`), then
   `B := B'.map (baseChangeProj Ω A)` is an abelian subvariety of `A` over `K` with
   `baseChangeSubscheme Ω A B = B'` (`isAbelianSubvariety_map_of_galois_invariant`).

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.comap_pullback_fst_le_iff`
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_pullback_fst_of_galois_invariant`
* `TauCeti.AlgebraicGeometry.AbelianVariety.abelianBaseChangeAut`
* `PaperLib.AlgebraicGeometry.AbelianVariety.baseChangeSubscheme_le_iff`
* `PaperLib.AlgebraicGeometry.AbelianVariety.baseChangeSubscheme_map_of_galois_invariant`
* `TauCeti.AlgebraicGeometry.AbelianVariety.isAbelianSubvariety_map_of_galois_invariant`
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

open scoped TensorProduct

universe u

noncomputable section

/-! ### Part 1 — Affine charts, faithful flatness, and Galois descent of ideal sheaves -/

namespace AlgebraicGeometry.Scheme.IdealSheafData

section FieldBaseChange

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

private abbrev specAlgMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev affineSectionsAlg (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra

private def affineChartPullbackHom {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    Spec (.of (Γ(X, U) ⊗[k] L)) ⟶ pullback f (specAlgMap k L) :=
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  ((pullbackSpecIso k Γ(X, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
    (pullbackRightPullbackFstIso f (specAlgMap k L) hU.fromSpec).symm).hom ≫
    pullback.snd hU.fromSpec (pullback.fst f (specAlgMap k L))

private instance instIsOpenImmersionAffineChartPullbackHom {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    IsOpenImmersion (affineChartPullbackHom (L := L) f hU) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  dsimp only [affineChartPullbackHom]; infer_instance

private theorem affineChartPullbackHom_fst {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    affineChartPullbackHom (L := L) f hU ≫ pullback.fst f (specAlgMap k L) =
      specAlgMap Γ(X, U) (Γ(X, U) ⊗[k] L) ≫ hU.fromSpec := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U; let s := specAlgMap k L
  have h1 : (pullbackRightPullbackFstIso f s hU.fromSpec).inv ≫
      pullback.snd hU.fromSpec (pullback.fst f s) ≫ pullback.fst f s =
      pullback.fst (hU.fromSpec ≫ f) s ≫ hU.fromSpec := by
    rw [← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc]
  simp only [affineChartPullbackHom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h1, pullback.congrHom_hom, pullback.lift_fst_assoc, Category.comp_id,
    pullbackSpecIso_inv_fst'_assoc]

private theorem affineChartPullbackHom_snd {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    affineChartPullbackHom (L := L) f hU ≫ pullback.snd f (specAlgMap k L) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U; let s := specAlgMap k L
  have h1 : (pullbackRightPullbackFstIso f s hU.fromSpec).inv ≫
      pullback.snd hU.fromSpec (pullback.fst f s) ≫ pullback.snd f s =
      pullback.snd (hU.fromSpec ≫ f) s := by simp
  simp only [affineChartPullbackHom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h1, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
  exact pullbackSpecIso_inv_snd k Γ(X, U) L

private theorem range_affineChartPullbackHom {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    Set.range (affineChartPullbackHom (L := L) f hU) =
      pullback.fst f (specAlgMap k L) ⁻¹' (U : Set X) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let eIso := (pullbackSpecIso k Γ(X, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
    (pullbackRightPullbackFstIso f (specAlgMap k L) hU.fromSpec).symm
  change Set.range (eIso.hom ≫ pullback.snd hU.fromSpec (pullback.fst f (specAlgMap k L))) = _
  have hsurj : Set.range ⇑eIso.hom = Set.univ :=
    Set.range_eq_univ.mpr eIso.hom.homeomorph.surjective
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj, Set.image_univ,
    Scheme.Pullback.range_snd, hU.range_fromSpec]

private theorem isPullback_affineChartPullbackHom {U : X.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    IsPullback (specAlgMap Γ(X, U) (Γ(X, U) ⊗[k] L))
      (affineChartPullbackHom (L := L) f hU)
      hU.fromSpec (pullback.fst f (specAlgMap k L)) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  let s := specAlgMap k L
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let eIso : Spec (.of (Γ(X, U) ⊗[k] L)) ≅ pullback hU.fromSpec (pullback.fst f s) :=
    (pullbackSpecIso k Γ(X, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
      (pullbackRightPullbackFstIso f s hU.fromSpec).symm
  have h1 : eIso.hom ≫ pullback.fst hU.fromSpec (pullback.fst f s) =
      specAlgMap Γ(X, U) (Γ(X, U) ⊗[k] L) := by
    simp only [eIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [pullbackRightPullbackFstIso_inv_fst, pullback.congrHom_hom, pullback.lift_fst,
      Category.comp_id, pullbackSpecIso_inv_fst']
  have h2 : eIso.hom ≫ pullback.snd hU.fromSpec (pullback.fst f s) =
      affineChartPullbackHom (L := L) f hU := rfl
  dsimp only
  rw [← h1, ← h2]
  exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc]⟩
    eIso rfl rfl

private theorem affineChartPullbackHom_equivariant {U : X.Opens} (hU : IsAffineOpen U)
    (σ : L ≃ₐ[k] L) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X, U) ≃ₐ[k] Γ(X, U)) σ.symm).toRingHom) ≫
      affineChartPullbackHom (L := L) f hU =
      affineChartPullbackHom (L := L) f hU ≫ (baseChangeFieldAut f σ).hom := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U; apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, baseChangeFieldAut_hom_fst, affineChartPullbackHom_fst,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext a; simp
  · rw [Category.assoc, Category.assoc, baseChangeFieldAut_hom_snd,
      ← Category.assoc (affineChartPullbackHom (L := L) f hU),
      affineChartPullbackHom_snd (L := L) f hU, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; rfl

private theorem ideal_map_includeLeft_le_iff {A : Type u} [CommRing A] [Algebra k A]
    (I J : Ideal A) :
    I.map (algebraMap A (A ⊗[k] L)) ≤ J.map (algebraMap A (A ⊗[k] L)) ↔ I ≤ J := by
  have : Module.FaithfullyFlat A (A ⊗[k] L) := inferInstance
  refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
  have hc := Ideal.comap_mono (f := algebraMap A (A ⊗[k] L)) h
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat] at hc

private def specIdealEquiv (R : CommRingCat.{u}) :
    (Spec R).IdealSheafData ≃o Ideal R :=
  OrderIso.trans (equivOfIsAffine (X := Spec R)).toOrderIso
    { toFun := fun I ↦ I.map (Scheme.ΓSpecIso R).hom.hom
      invFun := fun I ↦ I.map (Scheme.ΓSpecIso R).inv.hom
      left_inv := fun I ↦ by
        dsimp only
        rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
          Ideal.map_id]
      right_inv := fun I ↦ by
        dsimp only
        rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
          Ideal.map_id]
      map_rel_iff' := fun {I J} ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
        have h' := Ideal.map_mono (f := (Scheme.ΓSpecIso R).inv.hom) h
        simpa only [Equiv.coe_fn_mk, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
          CommRingCat.hom_id, Ideal.map_id] using h' }

private theorem ofIdealTop_specIdealEquiv {R : CommRingCat.{u}} (K : (Spec R).IdealSheafData) :
    ofIdealTop ((specIdealEquiv R K).map (Scheme.ΓSpecIso R).inv.hom) = K := by
  have h1 : (specIdealEquiv R K).map (Scheme.ΓSpecIso R).inv.hom = equivOfIsAffine K := by
    change ((equivOfIsAffine K).map (Scheme.ΓSpecIso R).hom.hom).map
      (Scheme.ΓSpecIso R).inv.hom = equivOfIsAffine K
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  rw [h1, ← equivOfIsAffine_symm_apply]
  exact equivOfIsAffine.symm_apply_apply K

private theorem comap_spec_map_eq_specIdealEquiv {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (K : (Spec R).IdealSheafData) :
    specIdealEquiv S (K.comap (Spec.map φ)) = (specIdealEquiv R K).map φ.hom := by
  have hK := ofIdealTop_specIdealEquiv K
  have h1 : K.comap (Spec.map φ) =
      ofIdealTop (((specIdealEquiv R K).map φ.hom).map (Scheme.ΓSpecIso S).inv.hom) := by
    conv_lhs => rw [← hK]
    exact comap_ofIdealTop_map_ΓSpecIso_inv φ (specIdealEquiv R K)
  rw [h1]
  change (equivOfIsAffine (ofIdealTop (((specIdealEquiv R K).map φ.hom).map
    (Scheme.ΓSpecIso S).inv.hom))).map (Scheme.ΓSpecIso S).hom.hom = _
  rw [← equivOfIsAffine_symm_apply, equivOfIsAffine.apply_symm_apply, Ideal.map_map,
    ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

private theorem map_spec_map_eq_specIdealEquiv {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (K : (Spec S).IdealSheafData) :
    specIdealEquiv R (K.map (Spec.map φ)) = (specIdealEquiv S K).comap φ.hom := by
  have hbijR := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom
  let tR : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let tS : (Spec S).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  change ((K.map (Spec.map φ)).ideal tR).map (Scheme.ΓSpecIso R).hom.hom =
    ((K.ideal tS).map (Scheme.ΓSpecIso S).hom.hom).comap φ.hom
  rw [ideal_map_of_isAffineHom]
  have happ : ((Spec.map φ).app ⊤).hom =
      (Scheme.ΓSpecIso S).inv.hom.comp (φ.hom.comp (Scheme.ΓSpecIso R).hom.hom) := by
    have h := Scheme.ΓSpecIso_naturality_assoc φ (Scheme.ΓSpecIso S).inv
    rw [Iso.hom_inv_id, Category.comp_id] at h
    exact congrArg CommRingCat.Hom.hom h
  have hideal : K.ideal ⟨(Spec.map φ) ⁻¹ᵁ ⊤, (isAffineOpen_top _).preimage (Spec.map φ)⟩ =
      K.ideal tS := rfl
  have hcomap_eq :
      (K.ideal ⟨(Spec.map φ) ⁻¹ᵁ ⊤, (isAffineOpen_top _).preimage (Spec.map φ)⟩).comap
        ((Spec.map φ).app ⊤).hom =
      ((K.ideal tS).comap (Scheme.ΓSpecIso S).inv.hom).comap
        (φ.hom.comp (Scheme.ΓSpecIso R).hom.hom) := by
    rw [hideal, happ, Ideal.comap_comap]
    rfl
  have hS : (K.ideal tS).comap (Scheme.ΓSpecIso S).inv.hom =
      (K.ideal tS).map (Scheme.ΓSpecIso S).hom.hom :=
    Ideal.comap_symm (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  rw [hcomap_eq, hS, ← Ideal.comap_comap]
  exact Ideal.map_comap_of_surjective _ hbijR.2 _

/-- **Faithful flatness of field base change on ideal sheaves**: for any field extension `L / k`
and `k`-scheme `f : X ⟶ Spec k`, pulling back along `pullback.fst f (Spec L → Spec k)` reflects
inclusion of ideal sheaves. -/
theorem comap_pullback_fst_le_iff {I J : X.IdealSheafData} :
    I.comap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ≤
        J.comap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ↔
      I ≤ J := by
  refine ⟨fun h ↦ ?_, fun h ↦ comap_mono _ h⟩
  intro U
  have hU : IsAffineOpen U.val := U.property
  let _ : Algebra k Γ(X, U.val) := affineSectionsAlg f U.val
  have hchart : (I.comap (pullback.fst f (specAlgMap k L))).comap
        (affineChartPullbackHom (L := L) f hU) ≤
      (J.comap (pullback.fst f (specAlgMap k L))).comap
        (affineChartPullbackHom (L := L) f hU) :=
    comap_mono (affineChartPullbackHom (L := L) f hU) h
  rw [← comap_comp, ← comap_comp, affineChartPullbackHom_fst, comap_comp, comap_comp] at hchart
  have hle := (specIdealEquiv (.of (Γ(X, U.val) ⊗[k] L))).monotone hchart
  rw [comap_spec_map_eq_specIdealEquiv, comap_spec_map_eq_specIdealEquiv] at hle
  have hI : specIdealEquiv (.of Γ(X, U.val)) (I.comap hU.fromSpec) = I.ideal U := by
    rw [comap_fromSpec_eq_ofIdealTop]
    change (equivOfIsAffine (ofIdealTop ((I.ideal U).map (Scheme.ΓSpecIso _).inv.hom))).map
      (Scheme.ΓSpecIso _).hom.hom = _
    rw [← equivOfIsAffine_symm_apply, equivOfIsAffine.apply_symm_apply, Ideal.map_map,
      ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
  have hJ : specIdealEquiv (.of Γ(X, U.val)) (J.comap hU.fromSpec) = J.ideal U := by
    rw [comap_fromSpec_eq_ofIdealTop]
    change (equivOfIsAffine (ofIdealTop ((J.ideal U).map (Scheme.ΓSpecIso _).inv.hom))).map
      (Scheme.ΓSpecIso _).hom.hom = _
    rw [← equivOfIsAffine_symm_apply, equivOfIsAffine.apply_symm_apply, Ideal.map_map,
      ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
  rw [hI, hJ] at hle
  exact (ideal_map_includeLeft_le_iff (k := k) (L := L) (I.ideal U) (J.ideal U)).mp hle

/-- Pulling back along `pullback.fst f (Spec L → Spec k)` is injective on `IdealSheafData`. -/
theorem comap_pullback_fst_injective :
    Function.Injective
      (fun I : X.IdealSheafData ↦
        I.comap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :=
  fun _ _ h ↦ le_antisymm ((comap_pullback_fst_le_iff f).mp h.le)
    ((comap_pullback_fst_le_iff f).mp h.ge)

private theorem ideal_map_comap_eq_of_galois_invariant [IsGalois k L]
    {A : Type u} [CommRing A] [Algebra k A]
    (W : Ideal (A ⊗[k] L))
    (hW : ∀ σ : L ≃ₐ[k] L,
      W.comap (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ).toRingHom = W) :
    (W.comap (algebraMap A (A ⊗[k] L))).map (algebraMap A (A ⊗[k] L)) = W := by
  let e : L ⊗[k] A ≃ₐ[k] A ⊗[k] L := Algebra.TensorProduct.comm k L A
  let W' : Ideal (L ⊗[k] A) := W.comap e.toRingHom
  let W'sub : Submodule L (L ⊗[k] A) := W'.restrictScalars L
  have hcomm_all : ∀ (σ : L ≃ₐ[k] L) (t : L ⊗[k] A),
      e (TensorProduct.map σ.toLinearMap LinearMap.id t) =
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ) (e t) := by
    intro σ t
    induction t using TensorProduct.inductionOn with
    | tmul l a => simp [e]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hsmul_all : ∀ (l : L) (t : L ⊗[k] A), e (l • t) = ((1 : A) ⊗ₜ[k] l) * e t := by
    intro l t
    induction t using TensorProduct.inductionOn with
    | tmul l' a =>
      simp [e, TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    | add u v hu hv => simp only [smul_add, map_add, mul_add, hu, hv]
  have hW' : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ W'sub,
      TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W'sub := by
    intro σ x hx
    change e (TensorProduct.map σ.toLinearMap LinearMap.id x) ∈ W
    rw [hcomm_all σ x]
    have hinv := hW σ
    have hex : e x ∈ W := hx
    rw [← hinv] at hex
    exact hex
  have hdesc := Submodule.baseChange_comap_eq_of_forall_map_mem W'sub hW'
  refine le_antisymm Ideal.map_comap_le fun z hz ↦ ?_
  have hz' : e.symm z ∈ W'sub := by
    change e (e.symm z) ∈ W; simpa using hz
  rw [← hdesc, Submodule.baseChange_eq_span] at hz'
  have hz_eq : z = e (e.symm z) := (e.apply_symm_apply z).symm
  rw [hz_eq]
  refine Submodule.span_induction
    (p := fun y _ ↦ e y ∈ (W.comap (algebraMap A (A ⊗[k] L))).map (algebraMap A (A ⊗[k] L)))
    ?_ ?_ ?_ ?_ hz'
  · rintro y ⟨a, ha, rfl⟩
    have he1 : e ((TensorProduct.mk k L A 1) a) = algebraMap A (A ⊗[k] L) a := by
      simp [e, Algebra.TensorProduct.algebraMap_apply]
    have haW : a ∈ W.comap (algebraMap A (A ⊗[k] L)) := by
      change algebraMap A (A ⊗[k] L) a ∈ W
      rw [← he1]; exact ha
    rw [he1]
    exact Ideal.mem_map_of_mem _ haW
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro l x _ hx
    rw [hsmul_all l x]
    exact Ideal.mul_mem_left _ _ hx

private theorem comap_map_of_isPullback_open {P Y Z W : Scheme.{u}}
    {p' : P ⟶ Z} {iP : P ⟶ W} {iZ : Z ⟶ Y} {p : W ⟶ Y}
    [IsOpenImmersion iZ] [QuasiCompact p] (H : IsPullback p' iP iZ p)
    (J : W.IdealSheafData) :
    (J.map p).comap iZ = (J.comap iP).map p' := by
  have : IsOpenImmersion iP := MorphismProperty.of_isPullback H inferInstance
  have : QuasiCompact (J.subschemeι ≫ p) := inferInstance
  let pb := IsPullback.of_hasPullback iP J.subschemeι
  have hsq : IsPullback (pullback.fst iP J.subschemeι ≫ p')
      (pullback.snd iP J.subschemeι) iZ (J.subschemeι ≫ p) := by
    have := pb.paste_horiz H
    simpa [Category.assoc] using this
  have hker := ker_eq_comap_of_isPullback_of_isOpenImmersion iZ hsq
  change ((J.subschemeι ≫ p).ker).comap iZ = (J.comap iP).map p'
  rw [← hker, IdealSheafData.map,
    ← Scheme.Hom.ker_comp_of_isIso (J.comapIso iP).inv ((J.comap iP).subschemeι ≫ p'),
    ← Category.assoc, comapIso_inv_subschemeι]

/-- **Galois descent of closed subschemes along a Galois field extension**: if `L / k` is Galois
and `J` is a closed subscheme of `X ×_{Spec k} Spec L` invariant under `baseChangeFieldAut f σ`
for all `σ : L ≃ₐ[k] L`, then `(J.map (pullback.fst f _)).comap (pullback.fst f _) = J`. -/
theorem comap_map_pullback_fst_of_galois_invariant [IsGalois k L]
    (J : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).IdealSheafData)
    (hJ : ∀ σ : L ≃ₐ[k] L, J.comap (baseChangeFieldAut f σ).hom = J) :
    (J.map (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))))).comap
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) = J := by
  let p := pullback.fst f (specAlgMap k L)
  have : IsAffineHom (specAlgMap k L) := inferInstance
  have : IsAffineHom p :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (specAlgMap k L)).flip inferInstance
  have : QuasiCompact p := inferInstance
  let 𝒰 : (pullback f (specAlgMap k L)).OpenCover :=
    Scheme.Cover.mkOfCovers (J := X.affineOpens)
      (fun U ↦
        let _ : Algebra k Γ(X, U.val) := affineSectionsAlg f U.val
        Spec (.of (Γ(X, U.val) ⊗[k] L)))
      (fun U ↦ affineChartPullbackHom (L := L) f (show IsAffineOpen U.val from U.property))
      (fun z ↦ by
        obtain ⟨U, hUaff, hUz, -⟩ :=
          exists_isAffineOpen_mem_and_subset (U := ⊤) (x := p z) (TopologicalSpace.Opens.mem_top _)
        have hz' : z ∈ Set.range (affineChartPullbackHom (L := L) f hUaff) := by
          rw [range_affineChartPullbackHom]; exact hUz
        obtain ⟨w, hw⟩ := hz'
        exact ⟨⟨U, hUaff⟩, w, hw⟩)
      (fun U ↦
        instIsOpenImmersionAffineChartPullbackHom (L :=
            L) f (show IsAffineOpen U.val from U.property))
  refine ext_of_comap_openCover 𝒰 fun (U : X.affineOpens) ↦ ?_
  have hU : IsAffineOpen U.val := U.property
  let _ : Algebra k Γ(X, U.val) := affineSectionsAlg f U.val
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  change ((J.map p).comap p).comap (affineChartPullbackHom (L := L) f hU) =
    J.comap (affineChartPullbackHom (L := L) f hU)
  rw [← comap_comp, affineChartPullbackHom_fst, comap_comp,
    comap_map_of_isPullback_open (isPullback_affineChartPullbackHom (L := L) f hU) J]
  apply (specIdealEquiv (.of (Γ(X, U.val) ⊗[k] L))).injective
  rw [comap_spec_map_eq_specIdealEquiv, map_spec_map_eq_specIdealEquiv]
  refine ideal_map_comap_eq_of_galois_invariant (k := k) (L := L) _ fun σ ↦ ?_
  let ψ : CommRingCat.of (Γ(X, U.val) ⊗[k] L) ⟶ CommRingCat.of (Γ(X, U.val) ⊗[k] L) :=
    CommRingCat.ofHom
      (Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X, U.val) ≃ₐ[k] Γ(X, U.val)) σ).toRingHom
  have hinv_eq :
      (J.comap (affineChartPullbackHom (L := L) f hU)).comap (Spec.map ψ) =
        J.comap (affineChartPullbackHom (L := L) f hU) := by
    rw [← comap_comp]
    have heq := affineChartPullbackHom_equivariant (L := L) f hU σ.symm
    have hψ : Spec.map ψ ≫ affineChartPullbackHom (L := L) f hU =
        affineChartPullbackHom (L := L) f hU ≫ (baseChangeFieldAut f σ.symm).hom := by
      simpa only [ψ, AlgEquiv.symm_symm] using heq
    rw [hψ, comap_comp, hJ σ.symm]
  have hspec := congrArg (specIdealEquiv (.of (Γ(X, U.val) ⊗[k] L))) hinv_eq
  rw [comap_spec_map_eq_specIdealEquiv] at hspec
  have hbij : Function.Bijective ψ.hom :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X, U.val) ≃ₐ[k] Γ(X, U.val)) σ).bijective
  have hc := congrArg (Ideal.comap ψ.hom) hspec
  rw [Ideal.comap_map_of_bijective _ hbij] at hc
  exact hc.symm

end FieldBaseChange

end AlgebraicGeometry.Scheme.IdealSheafData

/-! ### Part 2 — Galois action and Galois descent of abelian subvarieties -/

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom CategoryTheory.Obj

private abbrev specAlg (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Spec (.of L) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

section GaloisAction

variable {K : Type u} [Field K]

private lemma map_iso_eq_comap_inv {S T : Scheme.{u}} (e : S ≅ T) (I : S.IdealSheafData) :
    I.map e.hom = I.comap e.inv := by
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.comap_id (I.map e.hom), ← e.inv_hom_id,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ (Scheme.IdealSheafData.comap_map_le _ _)
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp,
      e.hom_inv_id, Scheme.IdealSheafData.comap_id]

/-- Transport the `L ≃ₐ[K] L` field-automorphism action on `pullback A.toOver.hom (Spec L → Spec K)`
to `(A.baseChange L).toScheme`. -/
def abelianBaseChangeAut (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) : (A.baseChange L).toScheme ≅ (A.baseChange L).toScheme :=
  eqToIso (baseChange_toScheme A L) ≪≫ baseChangeFieldAut A.toOver.hom σ ≪≫
    (eqToIso (baseChange_toScheme A L)).symm

section Extension

variable {L : Type u} [Field L] [Algebra K L]

private lemma baseChange_hom_ext {S : Scheme.{u}} (A : AbelianVariety K)
    {f g : S ⟶ (A.baseChange L).toScheme}
    (h₁ : f ≫ baseChangeProj L A = g ≫ baseChangeProj L A)
    (h₂ : f ≫ (A.baseChange L).toOver.hom = g ≫ (A.baseChange L).toOver.hom) :
    f = g := by
  have heq : (eqToHom (baseChange_toOver A L)).left = eqToHom (baseChange_toScheme A L) := by simp
  have hproj : eqToHom (baseChange_toScheme A L) ≫ pullback.fst A.toOver.hom (specAlg K L) =
      baseChangeProj L A := by
    rw [baseChangeProj_def, heq]
  have hsnd : eqToHom (baseChange_toScheme A L) ≫ pullback.snd A.toOver.hom (specAlg K L) =
      (A.baseChange L).toOver.hom := by
    have h1 := Over.w (eqToHom (baseChange_toOver A L))
    rwa [heq] at h1
  rw [← cancel_mono (eqToHom (baseChange_toScheme A L))]
  apply pullback.hom_ext
  · simpa only [Category.assoc, hproj] using h₁
  · simpa only [Category.assoc, hsnd] using h₂

/-- `abelianBaseChangeAut A L σ` commutes with `baseChangeProj L A`. -/
@[reassoc (attr := simp)]
theorem abelianBaseChangeAut_hom_comp_baseChangeProj (A : AbelianVariety K) (σ : L ≃ₐ[K] L) :
    (abelianBaseChangeAut A L σ).hom ≫ baseChangeProj L A = baseChangeProj L A := by
  have heq : (eqToHom (baseChange_toOver A L)).left = eqToHom (baseChange_toScheme A L) := by simp
  simp only [abelianBaseChangeAut, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    baseChangeProj_def, heq, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    baseChangeFieldAut_hom_fst]

/-- `abelianBaseChangeAut A L σ` covers `Spec(σ⁻¹)` over `Spec L`. -/
@[reassoc (attr := simp)]
theorem abelianBaseChangeAut_hom_comp_toOver_hom (A : AbelianVariety K) (σ : L ≃ₐ[K] L) :
    (abelianBaseChangeAut A L σ).hom ≫ (A.baseChange L).toOver.hom =
      (A.baseChange L).toOver.hom ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom) := by
  have hsnd : eqToHom (baseChange_toScheme A L) ≫
      pullback.snd A.toOver.hom (specAlg K L) = (A.baseChange L).toOver.hom := by
    have h1 := Over.w (eqToHom (baseChange_toOver A L))
    have heq : (eqToHom (baseChange_toOver A L)).left = eqToHom (baseChange_toScheme A L) := by simp
    rwa [heq] at h1
  have hsnd' : eqToHom (baseChange_toScheme A L).symm ≫ (A.baseChange L).toOver.hom =
      pullback.snd A.toOver.hom (specAlg K L) := by
    rw [← hsnd, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  dsimp only [abelianBaseChangeAut, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  rw [Category.assoc, Category.assoc, hsnd', baseChangeFieldAut_hom_snd, ← Category.assoc, hsnd]

/-- `abelianBaseChangeAut A L σ` fixes every `K`-rational point lifted via
`baseChangeRationalPointsMap L A`. -/
@[simp]
theorem abelianBaseChangeAut_hom_pointUnderlying_baseChangeRationalPointsMap
    (A : AbelianVariety K) (σ : L ≃ₐ[K] L) (x : (RationalPoints A)) :
    (abelianBaseChangeAut A L σ).hom
        (pointUnderlying (A.baseChange L) (baseChangeRationalPointsMap L A x)) =
      pointUnderlying (A.baseChange L) (baseChangeRationalPointsMap L A x) := by
  have hcomp :
      (PointGroup.toPoint (baseChangeRationalPointsMap L A x)).left ≫
          (abelianBaseChangeAut A L σ).hom =
        Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
          (PointGroup.toPoint (baseChangeRationalPointsMap L A x)).left := by
    apply baseChange_hom_ext A
    · rw [Category.assoc, abelianBaseChangeAut_hom_comp_baseChangeProj,
        baseChangeRationalPointsMap_comp_baseChangeProj, Category.assoc,
        baseChangeRationalPointsMap_comp_baseChangeProj, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 2; ext r; exact (σ.symm.commutes r).symm
    · have hw : (PointGroup.toPoint (baseChangeRationalPointsMap L A x)).left ≫
          (A.baseChange L).toOver.hom = 𝟙 (Spec (.of L)) := by
        simpa only [Over.tensorUnit_hom] using
          (PointGroup.toPoint (baseChangeRationalPointsMap L A x)).w
      rw [Category.assoc, abelianBaseChangeAut_hom_comp_toOver_hom,
        ← Category.assoc, hw, Category.assoc, hw, Category.comp_id]
      exact Category.id_comp _
  let pt : Spec (.of L) := IsLocalRing.closedPoint L
  have happ := congrArg (fun f ↦ f pt) hcomp
  simpa only [pointUnderlying_def, Scheme.Hom.comp_apply,
    Subsingleton.elim (Spec.map (CommRingCat.ofHom σ.symm.toRingHom) pt) pt] using happ

private lemma translateOver_hom_comp_baseChangeProj (A : AbelianVariety K)
    (x : (RationalPoints A)) :
    (translateOver (A.baseChange L) (baseChangeRationalPointsMap L A x)).hom.left ≫
        baseChangeProj L A =
      baseChangeProj L A ≫ (translateOver A x).hom.left := by
  let p : (A.baseChange L).toOver ⟶ (A.baseChange L).toOver :=
    toUnit (A.baseChange L).toOver ≫ PointGroup.toPoint (baseChangeRationalPointsMap L A x)
  let idA : (A.baseChange L).toOver ⟶ (A.baseChange L).toOver := 𝟙 _
  have hmul : (translateOver (A.baseChange L) (baseChangeRationalPointsMap L A x)).hom =
      p * idA := translateOver_hom_def _ _
  rw [hmul]
  have hp_bc : baseChangePointMulEquiv A L (A.baseChange L).toOver p =
      toUnit ((Over.map (specAlg K L)).obj (A.baseChange L).toOver) ≫ PointGroup.toPoint x := by
    apply Over.OverMorphism.ext
    rw [baseChangePointMulEquiv_apply_left]
    simp only [p, Over.comp_left, Category.assoc]
    rw [← baseChangeProj_def, baseChangeRationalPointsMap_comp_baseChangeProj]
    have hw : (toUnit (A.baseChange L).toOver).left ≫ specAlg K L =
        (toUnit ((Over.map (specAlg K L)).obj (A.baseChange L).toOver)).left := by
      have htu1 : (toUnit (A.baseChange L).toOver).left = (A.baseChange L).toOver.hom := by
        have hw1 := (toUnit (A.baseChange L).toOver).w
        change (toUnit (A.baseChange L).toOver).left ≫ 𝟙 (Spec (.of L)) = _ at hw1
        exact (Category.comp_id _).symm.trans hw1
      have htu2 : (toUnit ((Over.map (specAlg K L)).obj (A.baseChange L).toOver)).left =
          (A.baseChange L).toOver.hom ≫ specAlg K L := by
        have hw2 := (toUnit ((Over.map (specAlg K L)).obj (A.baseChange L).toOver)).w
        change (toUnit ((Over.map (specAlg K L)).obj (A.baseChange L).toOver)).left ≫
          𝟙 (Spec (.of K)) = _ at hw2
        exact (Category.comp_id _).symm.trans hw2
      rw [htu1, htu2]
    rw [← Category.assoc, hw]
  have hid_bc : (baseChangePointMulEquiv A L (A.baseChange L).toOver idA).left =
      baseChangeProj L A := by
    rw [baseChangePointMulEquiv_apply_left]
    simp [idA, baseChangeProj_def]
  have htr_lhs : (p * idA).left ≫ baseChangeProj L A =
      (baseChangePointMulEquiv A L (A.baseChange L).toOver p *
        baseChangePointMulEquiv A L (A.baseChange L).toOver idA).left := by
    rw [← map_mul, baseChangePointMulEquiv_apply_left, baseChangeProj_def, Over.comp_left,
      Category.assoc]
  rw [htr_lhs, hp_bc]
  have hfactor :
      (toUnit ((Over.map (specAlg K L)).obj (A.baseChange L).toOver) ≫ PointGroup.toPoint x) *
          baseChangePointMulEquiv A L (A.baseChange L).toOver idA =
        baseChangePointMulEquiv A L (A.baseChange L).toOver idA ≫ (translateOver A x).hom := by
    rw [translateOver_hom_def, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      isTerminalTensorUnit.hom_ext
        (baseChangePointMulEquiv A L (A.baseChange L).toOver idA ≫ toUnit A.toOver)
        (toUnit _)]
  rw [hfactor, Over.comp_left, hid_bc]

/-- `abelianBaseChangeAut A L σ` commutes with translation by a `K`-rational point lifted to `L`. -/
@[reassoc]
theorem translateOver_hom_comp_abelianBaseChangeAut (A : AbelianVariety K) (σ : L ≃ₐ[K] L)
    (x : (RationalPoints A)) :
    (translateOver (A.baseChange L) (baseChangeRationalPointsMap L A x)).hom.left ≫
        (abelianBaseChangeAut A L σ).hom =
      (abelianBaseChangeAut A L σ).hom ≫
        (translateOver (A.baseChange L) (baseChangeRationalPointsMap L A x)).hom.left := by
  have htr_proj := translateOver_hom_comp_baseChangeProj (L := L) A x
  apply baseChange_hom_ext A
  · rw [Category.assoc, abelianBaseChangeAut_hom_comp_baseChangeProj, htr_proj, Category.assoc,
      htr_proj, ← Category.assoc, abelianBaseChangeAut_hom_comp_baseChangeProj]
  · have htw : (translateOver (A.baseChange L) (baseChangeRationalPointsMap L A x)).hom.left ≫
        (A.baseChange L).toOver.hom = (A.baseChange L).toOver.hom :=
      (translateOver (A.baseChange L) (baseChangeRationalPointsMap L A x)).hom.w
    rw [Category.assoc, abelianBaseChangeAut_hom_comp_toOver_hom, ← Category.assoc, htw,
      Category.assoc, htw, abelianBaseChangeAut_hom_comp_toOver_hom]

/-- `baseChangeSubscheme L A` commutes with translation by `K`-rational points. -/
theorem baseChangeSubscheme_translateSubscheme (A : AbelianVariety K) (x : (RationalPoints A))
    (X : A.toScheme.IdealSheafData) :
    baseChangeSubscheme L A (translateSubscheme A x X) =
      translateSubscheme (A.baseChange L) (baseChangeRationalPointsMap L A x)
        (baseChangeSubscheme L A X) := by
  rw [baseChangeSubscheme_def, baseChangeSubscheme_def, translateSubscheme_def,
    translateSubscheme_def, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← map_neg, translateOver_hom_comp_baseChangeProj]

/-- `baseChangeSubscheme L A` reflects inclusion of closed subschemes. -/
theorem baseChangeSubscheme_le_iff (A : AbelianVariety K) (X Y : A.toScheme.IdealSheafData) :
    baseChangeSubscheme L A X ≤ baseChangeSubscheme L A Y ↔ X ≤ Y := by
  have heq : (eqToHom (baseChange_toOver A L)).left = eqToHom (baseChange_toScheme A L) := by simp
  rw [baseChangeSubscheme_def, baseChangeSubscheme_def, baseChangeProj_def, heq,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
  constructor
  · intro h
    have h' : ((X.comap (pullback.fst A.toOver.hom (specAlg K L))).comap
          (eqToHom (baseChange_toScheme A L))).comap (eqToHom (baseChange_toScheme A L).symm) ≤
        ((Y.comap (pullback.fst A.toOver.hom (specAlg K L))).comap
          (eqToHom (baseChange_toScheme A L))).comap (eqToHom (baseChange_toScheme A L).symm) :=
      Scheme.IdealSheafData.comap_mono (eqToHom (baseChange_toScheme A L).symm) h
    have hX : ((X.comap (pullback.fst A.toOver.hom (specAlg K L))).comap
          (eqToHom (baseChange_toScheme A L))).comap (eqToHom (baseChange_toScheme A L).symm) =
        X.comap (pullback.fst A.toOver.hom (specAlg K L)) := by
      rw [← Scheme.IdealSheafData.comap_comp (X.comap _), eqToHom_trans, eqToHom_refl,
        Scheme.IdealSheafData.comap_id]
    have hY : ((Y.comap (pullback.fst A.toOver.hom (specAlg K L))).comap
          (eqToHom (baseChange_toScheme A L))).comap (eqToHom (baseChange_toScheme A L).symm) =
        Y.comap (pullback.fst A.toOver.hom (specAlg K L)) := by
      rw [← Scheme.IdealSheafData.comap_comp (Y.comap _), eqToHom_trans, eqToHom_refl,
        Scheme.IdealSheafData.comap_id]
    rw [hX, hY] at h'
    exact (Scheme.IdealSheafData.comap_pullback_fst_le_iff (L := L) A.toOver.hom).mp h'
  · intro h
    exact Scheme.IdealSheafData.comap_mono _ (Scheme.IdealSheafData.comap_mono _ h)

/-- Galois descent of a closed subscheme on `A.baseChange L`: if `L / K` is Galois and `J` is
invariant under `abelianBaseChangeAut A L σ` for all `σ : L ≃ₐ[K] L`, then
`baseChangeSubscheme L A (J.map (baseChangeProj L A)) = J`. -/
theorem baseChangeSubscheme_map_of_galois_invariant [IsGalois K L] (A : AbelianVariety K)
    (J : (A.baseChange L).toScheme.IdealSheafData)
    (hJ : ∀ σ : L ≃ₐ[K] L, J.comap (abelianBaseChangeAut A L σ).hom = J) :
    baseChangeSubscheme L A (J.map (baseChangeProj L A)) = J := by
  let e : (A.baseChange L).toScheme ≅ pullback A.toOver.hom (specAlg K L) :=
    eqToIso (baseChange_toScheme A L)
  have hproj : baseChangeProj L A = e.hom ≫ pullback.fst A.toOver.hom (specAlg K L) := by
    have heq : (eqToHom (baseChange_toOver A L)).left = e.hom := by simp [e]
    rw [baseChangeProj_def, heq]
  let J' : (pullback A.toOver.hom (specAlg K L)).IdealSheafData := J.comap e.inv
  have hJ'_inv : ∀ σ : L ≃ₐ[K] L, J'.comap (baseChangeFieldAut A.toOver.hom σ).hom = J' := by
    intro σ
    rw [← Scheme.IdealSheafData.comap_comp]
    have hcomm : (baseChangeFieldAut A.toOver.hom σ).hom ≫ e.inv =
        e.inv ≫ (abelianBaseChangeAut A L σ).hom := by
      simp [abelianBaseChangeAut, e]
    rw [hcomm, Scheme.IdealSheafData.comap_comp, hJ σ]
  have hdesc := Scheme.IdealSheafData.comap_map_pullback_fst_of_galois_invariant
    A.toOver.hom J' hJ'_inv
  rw [baseChangeSubscheme_def, hproj, Scheme.IdealSheafData.map_comp, map_iso_eq_comap_inv e J,
    Scheme.IdealSheafData.comap_comp, hdesc, ← Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    Scheme.IdealSheafData.comap_id]

/-- Any abelian subvariety `B` is reduced (`B.radical = B`), so `B = vanishingIdeal B.support`. -/
theorem IsAbelianSubvariety.eq_vanishingIdeal_support {A : AbelianVariety K}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B) :
    B = Scheme.IdealSheafData.vanishingIdeal B.support := by
  obtain ⟨B', j, hci, rfl⟩ := (isAbelianSubvariety_iff _ _).mp hB
  let e : B'.toScheme ≅ (Hom.toSchemeHom j).ker.subscheme := asIso (Hom.toSchemeHom j).toImage
  have : IsReduced (Hom.toSchemeHom j).ker.subscheme := isReduced_of_isOpenImmersion e.inv
  rw [Scheme.IdealSheafData.vanishingIdeal_support,
    (Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq _).mp inferInstance]

/-- Any abelian subvariety `B` has irreducible support. -/
theorem IsAbelianSubvariety.isIrreducible_support {A : AbelianVariety K}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B) :
    IsIrreducible (B.support : Set A.toScheme) := by
  obtain ⟨B', j, _, rfl⟩ := (isAbelianSubvariety_iff _ _).mp hB
  have : IrreducibleSpace B'.toScheme := inferInstance
  rw [Scheme.Hom.support_ker, ← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ B'.toScheme).image (Hom.toSchemeHom j)
    (Hom.toSchemeHom j).continuous.continuousOn).closure

/-- Any translate of an abelian subvariety has irreducible support. -/
theorem IsAbelianSubvariety.isIrreducible_support_translateSubscheme {A : AbelianVariety K}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B) (x : (RationalPoints A)) :
    IsIrreducible ((translateSubscheme A x B).support : Set A.toScheme) := by
  let h : A.toScheme ≃ₜ A.toScheme :=
    (asIso (translateOver A x).hom.left).hom.homeomorph
  have hpre : ((translateSubscheme A x B).support : Set A.toScheme) =
      h '' (B.support : Set A.toScheme) := by
    rw [support_translateSubscheme]
    ext z
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, Set.mem_image, h]
    constructor
    · intro hz
      refine ⟨(translateOver A (-x)).hom.left z, hz, ?_⟩
      change ((translateOver A (-x)).hom.left ≫ (translateOver A x).hom.left) z = z
      rw [← Over.comp_left, ← translateOver_inv, Iso.inv_hom_id]; rfl
    · rintro ⟨w, hw, rfl⟩
      change ((translateOver A x).hom.left ≫ (translateOver A (-x)).hom.left) w ∈ B.support
      rw [← Over.comp_left, ← translateOver_inv, Iso.hom_inv_id]; exact hw
  rw [hpre]
  exact hB.isIrreducible_support.image h h.continuous.continuousOn

/-- **Galois descent of abelian subvarieties over characteristic-zero fields**: if `K` has
characteristic `0`, `Ω = AlgebraicClosure K`, and `B'` is a `Gal(Ω / K)`-invariant abelian
subvariety of `A.baseChange Ω`, then `B := B'.map (baseChangeProj Ω A)` is an abelian subvariety
of `A` over `K` with `baseChangeSubscheme Ω A B = B'`. -/
theorem isAbelianSubvariety_map_of_galois_invariant [CharZero K]
    (A : AbelianVariety K) (B' : (A.baseChange (AlgebraicClosure K)).toScheme.IdealSheafData)
    (hB' : IsAbelianSubvariety (A.baseChange (AlgebraicClosure K)) B')
    (hGal : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      B'.comap (abelianBaseChangeAut A (AlgebraicClosure K) σ).hom = B') :
    IsAbelianSubvariety A (B'.map (baseChangeProj (AlgebraicClosure K) A)) ∧
      baseChangeSubscheme (AlgebraicClosure K) A
        (B'.map (baseChangeProj (AlgebraicClosure K) A)) = B' := by
  let Ω := AlgebraicClosure K
  let s : Spec (.of Ω) ⟶ Spec (.of K) := specAlg K Ω
  let B : A.toScheme.IdealSheafData := B'.map (baseChangeProj Ω A)
  have hdesc : baseChangeSubscheme Ω A B = B' :=
    baseChangeSubscheme_map_of_galois_invariant A B' hGal
  refine ⟨?_, hdesc⟩
  let B_over : Over (Spec (.of K)) := Over.mk (B.subschemeι ≫ A.toOver.hom)
  let i_over : B_over ⟶ A.toOver := Over.homMk B.subschemeι rfl
  have : IsClosedImmersion i_over.left := inferInstanceAs (IsClosedImmersion B.subschemeι)
  have : IsProper B_over.hom := inferInstanceAs (IsProper (B.subschemeι ≫ A.toOver.hom))
  -- Identify `pullback B_over.hom s` with `B'.subscheme` via `comapPullbackFstIso`
  have hB_comap : B.comap (pullback.fst A.toOver.hom s) =
      B'.comap (eqToHom (baseChange_toScheme A Ω).symm) := by
    have h1 := congrArg (fun I ↦ I.comap (eqToHom (baseChange_toScheme A Ω).symm)) hdesc
    have heq : (eqToHom (baseChange_toOver A Ω)).left = eqToHom (baseChange_toScheme A Ω) := by simp
    rw [baseChangeSubscheme_def, baseChangeProj_def, heq, Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, eqToHom_trans, eqToHom_refl,
      Scheme.IdealSheafData.comap_id] at h1
    exact h1
  let fEq : pullback A.toOver.hom s ⟶ (A.baseChange Ω).toScheme :=
    eqToHom (baseChange_toScheme A Ω).symm
  let eB_sub : B'.subscheme ≅ pullback B_over.hom s :=
    (asIso (pullback.snd fEq B'.subschemeι)).symm ≪≫
      (B'.comapIso fEq).symm ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.subscheme hB_comap.symm) ≪≫
      B.comapPullbackFstIso A.toOver.hom s
  -- Prove `GeometricallyIntegral B_over.hom` using `AlgebraicClosure` reduction
  obtain ⟨B'_av, j', hci', hB'_ker⟩ := (isAbelianSubvariety_iff _ _).mp hB'
  have : IsClosedImmersion (Hom.toSchemeHom j') := hci'
  have : IsIntegral B'.subscheme := by
    rw [hB'_ker]
    exact IsIntegral.of_isIso (asIso (Hom.toSchemeHom j').toImage).hom
  have : IsIntegral (pullback B_over.hom s) := IsIntegral.of_isIso eB_sub.hom
  have : GeometricallyIntegral B_over.hom :=
    (geometricallyIntegral_iff_isIntegral_algebraicClosure B_over.hom).mpr inferInstance
  -- Equip `B_over` with `GrpObj` via `TauCeti.GroupScheme.grpObjOfClosedImmersion`
  let pbA_iso : (A.baseChange Ω).toOver ≅ (Over.pullback s).obj A.toOver :=
    eqToIso (baseChange_toOver A Ω)
  have : IsMonHom pbA_iso.hom := isMonHom_eqToHom_baseChange_toOver A Ω
  have : IsMonHom pbA_iso.inv := isMonHom_eqToHom_baseChange_toOver_symm A Ω
  let i'_over : B'_av.toOver ⟶ (A.baseChange Ω).toOver := Hom.toOverHom j'
  have hpb_sq : IsPullback ((Over.pullback s).map i_over).left
      (pullback.fst B_over.hom s) (pullback.fst A.toOver.hom s) i_over.left := by
    have houter : IsPullback
        (((Over.pullback s).map i_over).left ≫ pullback.snd A.toOver.hom s)
        (pullback.fst B_over.hom s) s (i_over.left ≫ A.toOver.hom) := by
      have hw : ((Over.pullback s).map i_over).left ≫ pullback.snd A.toOver.hom s =
          pullback.snd B_over.hom s := ((Over.pullback s).map i_over).w
      rw [hw, i_over.w]
      exact (IsPullback.of_hasPullback B_over.hom s).flip
    exact IsPullback.of_right houter (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback A.toOver.hom s).flip
  -- Build an isomorphism `B'_av.toOver ≅ (Over.pullback s).obj B_over` over the base change of `A`
  have hi_pb_ker : ((Over.pullback s).map i_over).left.ker =
      (i'_over ≫ pbA_iso.hom).left.ker := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_over.left hpb_sq]
    change B.subschemeι.ker.comap (pullback.fst A.toOver.hom s) = _
    rw [Scheme.IdealSheafData.ker_subschemeι, hB_comap, hB'_ker]
    have hpbA_left : pbA_iso.hom.left = (eqToIso (baseChange_toScheme A Ω)).hom := by
      simp [pbA_iso]
    rw [Over.comp_left, hpbA_left, Scheme.Hom.ker_comp,
      map_iso_eq_comap_inv (eqToIso (baseChange_toScheme A Ω))]
    rfl
  have : IsClosedImmersion ((Over.pullback s).map i_over).left :=
    MorphismProperty.of_isPullback hpb_sq.flip inferInstance
  have : IsClosedImmersion (i'_over ≫ pbA_iso.hom).left := by
    rw [Over.comp_left]; infer_instance
  let u_pb : B'_av.toOver ⟶ (Over.pullback s).obj B_over :=
    closedImmersionOverLift ((Over.pullback s).map i_over) (i'_over ≫ pbA_iso.hom) hi_pb_ker.le
  have hu_fac : u_pb ≫ (Over.pullback s).map i_over = i'_over ≫ pbA_iso.hom :=
    closedImmersionOverLift_comp _ _ _
  have : IsIso ((Over.forget (Spec (.of Ω))).map u_pb) := by
    change IsIso u_pb.left
    rw [closedImmersionOverLift_left]
    exact IsClosedImmersion.isIso_lift ((Over.pullback s).map i_over).left
      (i'_over ≫ pbA_iso.hom).left hi_pb_ker
  have : IsIso u_pb := isIso_of_reflects_iso u_pb (Over.forget (Spec (.of Ω)))
  have : IsIso u_pb.left := (Over.forget (Spec (.of Ω))).map_isIso u_pb
  -- Verify the three closed-subgroup conditions for `i_over : B_over ⟶ A.toOver`
  have hB_ker_comap : i_over.left.ker.comap (pullback.fst A.toOver.hom s) =
      ((Over.pullback s).map i_over).left.ker :=
    (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_over.left hpb_sq).symm
  -- Helper: check `i_over.left.ker ≤ g.left.ker` via pullback to `Spec Ω`
  have check_ker : ∀ {Z : Over (Spec (.of K))} (g : Z ⟶ A.toOver),
      ((Over.pullback s).map i_over).left.ker ≤ ((Over.pullback s).map g).left.ker →
      i_over.left.ker ≤ g.left.ker := by
    intro Z g hpb
    have h1 : i_over.left.ker.comap g.left ≤ ⊥ ↔ i_over.left.ker ≤ g.left.ker := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
    rw [← h1]
    apply (Scheme.IdealSheafData.comap_pullback_fst_le_iff (L := Ω) Z.hom).mp
    rw [Scheme.IdealSheafData.comap_bot, ← Scheme.IdealSheafData.comap_comp]
    have hcomm : pullback.fst Z.hom s ≫ g.left =
        ((Over.pullback s).map g).left ≫ pullback.fst A.toOver.hom s := by
      simp [Over.pullback_map_left]
    rw [hcomm, Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      Scheme.IdealSheafData.map_bot, hB_ker_comap]
    exact hpb
  -- 1. Identity condition: `i_over.left.ker ≤ η[A.toOver].left.ker`
  have he : i_over.left.ker ≤ η[A.toOver].left.ker := by
    apply check_ker η[A.toOver]
    have hε : IsIso (Functor.LaxMonoidal.ε (Over.pullback s)) := inferInstance
    have h1 : Functor.LaxMonoidal.ε (Over.pullback s) ≫ (Over.pullback s).map η[A.toOver] =
        η[(Over.pullback s).obj A.toOver] :=
      (Functor.obj.η_def (F := Over.pullback s) A.toOver).symm
    have h2 : η[B'_av.toOver] ≫ u_pb ≫ (Over.pullback s).map i_over =
        η[(Over.pullback s).obj A.toOver] := by
      rw [hu_fac, ← Category.assoc, IsMonHom.one_hom i'_over, IsMonHom.one_hom pbA_iso.hom]
    have h3 : (Functor.LaxMonoidal.ε (Over.pullback s)).left ≫
        ((Over.pullback s).map η[A.toOver]).left =
        (η[B'_av.toOver] ≫ u_pb).left ≫ ((Over.pullback s).map i_over).left := by
      rw [← Over.comp_left, h1, ← h2, ← Category.assoc, Over.comp_left]
    have : IsIso (Functor.LaxMonoidal.ε (Over.pullback s)).left :=
      (Over.forget (Spec (.of Ω))).map_isIso (Functor.LaxMonoidal.ε (Over.pullback s))
    rw [← Scheme.Hom.ker_comp_of_isIso (Functor.LaxMonoidal.ε (Over.pullback s)).left
      ((Over.pullback s).map η[A.toOver]).left, h3]
    exact Scheme.Hom.le_ker_comp _ _
  -- 2. Multiplication condition: `i_over.left.ker ≤ ((i_over ⊗ₘ i_over) ≫ μ[A.toOver]).left.ker`
  have hm : i_over.left.ker ≤ ((i_over ⊗ₘ i_over) ≫ μ[A.toOver]).left.ker := by
    apply check_ker ((i_over ⊗ₘ i_over) ≫ μ[A.toOver])
    let μ_pb := Functor.LaxMonoidal.μ (Over.pullback s) B_over B_over
    have : IsIso μ_pb := inferInstance
    have : IsIso μ_pb.left := (Over.forget (Spec (.of Ω))).map_isIso μ_pb
    have hnat : μ_pb ≫ (Over.pullback s).map (i_over ⊗ₘ i_over) =
        ((Over.pullback s).map i_over ⊗ₘ (Over.pullback s).map i_over) ≫
          Functor.LaxMonoidal.μ (Over.pullback s) A.toOver A.toOver :=
      (Functor.LaxMonoidal.μ_natural (Over.pullback s) i_over i_over).symm
    have hiso_eq : (u_pb ⊗ₘ u_pb) ≫ μ_pb ≫
        (Over.pullback s).map ((i_over ⊗ₘ i_over) ≫ μ[A.toOver]) =
        μ[B'_av.toOver] ≫ u_pb ≫ (Over.pullback s).map i_over := by
      rw [Functor.map_comp, reassoc_of% hnat,
        ← Functor.obj.μ_def (F := Over.pullback s) A.toOver,
        tensorHom_comp_tensorHom_assoc, hu_fac, ← tensorHom_comp_tensorHom_assoc,
        ← IsMonHom.mul_hom pbA_iso.hom, ← Category.assoc,
        ← IsMonHom.mul_hom i'_over, Category.assoc]
    have : IsIso ((u_pb ⊗ₘ u_pb) ≫ μ_pb).left :=
      (Over.forget (Spec (.of Ω))).map_isIso ((u_pb ⊗ₘ u_pb) ≫ μ_pb)
    rw [← Scheme.Hom.ker_comp_of_isIso ((u_pb ⊗ₘ u_pb) ≫ μ_pb).left
      ((Over.pullback s).map ((i_over ⊗ₘ i_over) ≫ μ[A.toOver])).left,
      ← Over.comp_left, Category.assoc, hiso_eq, ← Category.assoc, Over.comp_left]
    exact Scheme.Hom.le_ker_comp _ _
  -- 3. Inversion condition: `i_over.left.ker ≤ (i_over ≫ ι[A.toOver]).left.ker`
  have hj : i_over.left.ker ≤ (i_over ≫ ι[A.toOver]).left.ker := by
    apply check_ker (i_over ≫ ι[A.toOver])
    have hinv_eq : u_pb ≫ (Over.pullback s).map (i_over ≫ ι[A.toOver]) =
        ι[B'_av.toOver] ≫ u_pb ≫ (Over.pullback s).map i_over := by
      rw [Functor.map_comp, ← Category.assoc, hu_fac, Category.assoc,
        ← Functor.obj.ι_def (F := Over.pullback s),
        ← GrpObj.inv_hom pbA_iso.hom, ← Category.assoc, ← GrpObj.inv_hom i'_over,
        Category.assoc]
    rw [← Scheme.Hom.ker_comp_of_isIso u_pb.left
      ((Over.pullback s).map (i_over ≫ ι[A.toOver])).left,
      ← Over.comp_left, hinv_eq, ← Category.assoc, Over.comp_left]
    exact Scheme.Hom.le_ker_comp _ _
  let : GrpObj B_over := TauCeti.GroupScheme.grpObjOfClosedImmersion i_over he hm hj
  have hMon : IsMonHom i_over :=
    TauCeti.GroupScheme.isMonHom_grpObjOfClosedImmersion i_over he hm hj
  let B_av : AbelianVariety K := AbelianVariety.ofGeometricallyIntegral B_over
  let eB_av : B_av.toOver ≅ B_over := eqToIso (ofGeometricallyIntegral_toOver B_over)
  let j_over : B_av.toOver ⟶ A.toOver := eB_av.hom ≫ i_over
  have hj_one : η[B_av.toOver] ≫ j_over = η[A.toOver] := by
    dsimp only [j_over, eB_av, eqToIso.hom]
    rw [← Category.assoc, ofGeometricallyIntegral_one B_over, IsMonHom.one_hom i_over]
  have hj_mul : μ[B_av.toOver] ≫ j_over = (j_over ⊗ₘ j_over) ≫ μ[A.toOver] := by
    dsimp only [j_over, eB_av, eqToIso.hom]
    rw [← Category.assoc, ofGeometricallyIntegral_mul B_over, Category.assoc,
      IsMonHom.mul_hom i_over, ← tensorHom_comp_tensorHom_assoc]
  let j_av : B_av ⟶ A := Hom.mk' j_over hj_one hj_mul
  have hj_sch : Hom.toSchemeHom j_av = eB_av.hom.left ≫ B.subschemeι := by
    change (Hom.toOverHom j_av).left = _
    rw [Hom.toOverHom_mk' j_over hj_one hj_mul, Over.comp_left]; rfl
  refine (isAbelianSubvariety_iff _ _).mpr ⟨B_av, j_av, ?_, ?_⟩
  · rw [hj_sch]; infer_instance
  · rw [hj_sch, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

/-- The inverse of `abelianBaseChangeAut A L σ` agrees with `abelianBaseChangeAut A L σ.symm`. -/
theorem abelianBaseChangeAut_inv_eq_symm (A : AbelianVariety K) (σ : L ≃ₐ[K] L) :
    (abelianBaseChangeAut A L σ).inv = (abelianBaseChangeAut A L σ.symm).hom := by
  rw [← cancel_epi (abelianBaseChangeAut A L σ).hom, Iso.hom_inv_id]
  rw [← cancel_mono (eqToHom (baseChange_toScheme A L))]
  apply pullback.hom_ext
  · have hproj : eqToHom (baseChange_toScheme A L) ≫ pullback.fst A.toOver.hom (specAlg K L) =
        baseChangeProj L A := by
      have heq : (eqToHom (baseChange_toOver A L)).left =
          eqToHom (baseChange_toScheme A L) := by simp
      rw [baseChangeProj_def, heq]
    rw [Category.assoc, Category.assoc, hproj, Category.assoc,
      abelianBaseChangeAut_hom_comp_baseChangeProj,
      abelianBaseChangeAut_hom_comp_baseChangeProj, Category.id_comp]
  · have hsnd : eqToHom (baseChange_toScheme A L) ≫
        pullback.snd A.toOver.hom (specAlg K L) = (A.baseChange L).toOver.hom := by
      have h1 := Over.w (eqToHom (baseChange_toOver A L))
      have heq : (eqToHom (baseChange_toOver A L)).left =
          eqToHom (baseChange_toScheme A L) := by simp
      rwa [heq] at h1
    rw [Category.assoc, Category.assoc, hsnd, Category.assoc,
      abelianBaseChangeAut_hom_comp_toOver_hom,
      ← Category.assoc, abelianBaseChangeAut_hom_comp_toOver_hom, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, Category.id_comp]
    have hcomp : σ.symm.toRingHom.comp σ.symm.symm.toRingHom = RingHom.id L := by
      ext x; simp
    rw [hcomp, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

/-- The projection `baseChangeProj L A : (A.baseChange L).toScheme ⟶ A.toScheme` is surjective. -/
theorem surjective_baseChangeProj (A : AbelianVariety K) :
    Surjective (baseChangeProj L A) := by
  have hSpecRange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap K L))) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ p⟩
  have : Surjective (pullback.fst A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst, hSpecRange,
      Set.preimage_univ]
  rw [baseChangeProj_def]
  have : IsIso (eqToHom (baseChange_toOver A L)).left :=
    (Over.forget (Spec (.of L))).map_isIso (eqToHom (baseChange_toOver A L))
  infer_instance

/-- `baseChangeProj L A` sends the underlying point of `baseChangeRationalPointsMap L A x` to
`pointUnderlying A x`. -/
@[simp]
theorem baseChangeProj_pointUnderlying_baseChangeRationalPointsMap (A : AbelianVariety K)
    (x : (RationalPoints A)) :
    baseChangeProj L A
        (pointUnderlying (A.baseChange L) (baseChangeRationalPointsMap L A x)) =
      pointUnderlying A x := by
  rw [pointUnderlying_def, pointUnderlying_def]
  let pL : Spec (.of L) := IsLocalRing.closedPoint L
  let pK : Spec (.of K) := IsLocalRing.closedPoint K
  change baseChangeProj L A
      ((PointGroup.toPoint (baseChangeRationalPointsMap L A x)).left pL) =
    (PointGroup.toPoint x).left pK
  rw [← Scheme.Hom.comp_apply, baseChangeRationalPointsMap_comp_baseChangeProj,
    Scheme.Hom.comp_apply, Subsingleton.elim
      (Spec.map (CommRingCat.ofHom (algebraMap K L)) pL) pK]

end Extension

/-- If `B` is an abelian subvariety of `A` and an automorphism `e : A.toScheme ≅ A.toScheme`
preserves `B.support` as a set, then `B.comap e.hom = B`. -/
theorem IsAbelianSubvariety.comap_iso_eq_of_support_eq {A : AbelianVariety K}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B)
    (e : A.toScheme ≅ A.toScheme)
    (hsupp : ((B.comap e.hom).support : Set A.toScheme) = (B.support : Set A.toScheme)) :
    B.comap e.hom = B := by
  have hvan := hB.eq_vanishingIdeal_support
  have hmap : (Scheme.IdealSheafData.vanishingIdeal B.support).comap e.hom =
      (Scheme.IdealSheafData.vanishingIdeal B.support).map e.inv :=
    (map_iso_eq_comap_inv e.symm (Scheme.IdealSheafData.vanishingIdeal B.support)).symm
  conv_lhs => rw [hvan]
  rw [hmap, Scheme.IdealSheafData.map_vanishingIdeal]
  have hcl : TopologicalSpace.Closeds.closure (e.inv '' (B.support : Set A.toScheme)) =
      B.support := by
    apply TopologicalSpace.Closeds.ext
    have himg : e.inv '' (B.support : Set A.toScheme) = (B.support : Set A.toScheme) := by
      ext z
      have hz := congrArg (z ∈ ·) hsupp
      simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        Set.mem_preimage] at hz
      rw [← hz]
      constructor
      · rintro ⟨w, hw, rfl⟩
        change (e.inv ≫ e.hom) w ∈ B.support
        rwa [e.inv_hom_id]
      · intro hze
        refine ⟨e.hom z, hze, ?_⟩
        change (e.hom ≫ e.inv) z = z
        rw [e.hom_inv_id]; rfl
    change closure (e.inv '' (B.support : Set A.toScheme)) = (B.support : Set A.toScheme)
    rw [himg, B.support.isClosed.closure_eq]
  rw [hcl, ← hvan]

/-- Any translate of an abelian subvariety is reduced, so it equals the vanishing ideal of its
support. -/
theorem IsAbelianSubvariety.translateSubscheme_eq_vanishingIdeal_support {A : AbelianVariety K}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B) (x : (RationalPoints A)) :
    translateSubscheme A x B =
      Scheme.IdealSheafData.vanishingIdeal (translateSubscheme A x B).support := by
  let e : A.toScheme ≅ A.toScheme :=
    (Over.forget (Spec (.of K))).mapIso (translateOver A (-x))
  have he_hom : (translateOver A (-x)).hom.left = e.hom := rfl
  have hmap : (Scheme.IdealSheafData.vanishingIdeal B.support).comap e.hom =
      (Scheme.IdealSheafData.vanishingIdeal B.support).map e.inv :=
    (map_iso_eq_comap_inv e.symm (Scheme.IdealSheafData.vanishingIdeal B.support)).symm
  rw [translateSubscheme_def, he_hom]
  have hvan : B.comap e.hom =
      Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure (e.inv '' (B.support : Set A.toScheme))) := by
    conv_lhs => rw [hB.eq_vanishingIdeal_support]
    rw [hmap, Scheme.IdealSheafData.map_vanishingIdeal]
  rw [hvan]
  exact (Scheme.IdealSheafData.gc.u_l_u_eq_u _).symm

end GaloisAction

end PaperLib.AlgebraicGeometry.AbelianVariety

end
