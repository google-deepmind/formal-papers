module

public import PaperLib.RepresentationTheory.TauTilting.LinearIndependence
public import PaperLib.RepresentationTheory.TauTilting.Correspondence
public import PaperLib.RepresentationTheory.TauTilting.LeftApproximation

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.AuslanderReiten.Translate
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite
import TauCeti.RingTheory.Jacobson.Semiperfect

/-!
# The Adachi–Iyama–Reiten Bijection

This module establishes the Adachi–Iyama–Reiten (AIR) bijection between isomorphism classes of
basic $\tau$-tilting pairs and functorially finite torsion classes over an arbitrary field `k` and
finite-dimensional `k`-algebra `Λ`:

1. **Adachi–Iyama–Reiten Bijection**:
   * `ModuleCat.functoriallyFiniteTorsionClass_facClass_of_isTauRigidPair` (Part (i)):
     `Fac(M)` is a functorially finite torsion class for every $\tau$-rigid pair `(M, P)`.
   * `ModuleCat.basicTauTiltingPairProp`,
     `ModuleCat.nonempty_iso_proj_facClass_of_isBasicTauTiltingPair`, and
     `ModuleCat.basicTauTiltingPairEquivTorsionClass` (Part (ii)): `(M, P) ↦ Fac(M)` induces
     a bijection between isomorphism classes of basic $\tau$-tilting pairs and functorially finite
     torsion classes in `mod(Λ)`.
   * `ModuleCat.isExtProjectiveIn_facClass_iff_mem_additiveClosure` and
     `ModuleCat.isExtProjectiveIn_facClass_iff_nonempty_retract_of_indecomposable` (Part (iii)):
     for every $\tau$-tilting pair `(M, P)`, the Ext-projective modules in `Fac(M)` are precisely
     `add(M)`, and the indecomposable Ext-projectives in `Fac(M)` are precisely the indecomposable
     direct summands of `M`.

## Main declarations

* `ModuleCat.TauPairObj`, `ModuleCat.basicTauTiltingPairProp`
* `ModuleCat.functoriallyFiniteTorsionClass_facClass_of_isTauRigidPair`
* `ModuleCat.isExtProjectiveIn_facClass_iff_mem_additiveClosure`
* `ModuleCat.isExtProjectiveIn_facClass_iff_nonempty_retract_of_indecomposable`
* `ModuleCat.nonempty_iso_proj_facClass_of_isBasicTauTiltingPair`
* `ModuleCat.basicTauTiltingPairEquivTorsionClass`

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

section BijectionHelpers

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

omit [FiniteDimensional k Λ] in
private lemma finiteDimensional_of_retract_air {X M : ModuleCat.{u} Λ}
    [FiniteDimensional k M] (r : Retract X M) : FiniteDimensional k X :=
  have : Mono r.i := ⟨fun _ _ h ↦ by simpa [Category.assoc, r.retract] using congrArg (· ≫ r.r) h⟩
  (finDimProp k Λ).prop_of_mono r.i (by rwa [finDimProp_iff])

omit [FiniteDimensional k Λ] in
private lemma finiteDimensional_biproduct_air {ι : Type} [Finite ι] {U : ι → ModuleCat.{u} Λ}
    (hfin : ∀ i, FiniteDimensional k (U i)) :
    FiniteDimensional k (biproduct U : ModuleCat.{u} Λ) :=
  (finDimProp_iff k Λ _).mp (prop_biproduct_finite U fun i ↦ (finDimProp_iff k Λ _).mpr (hfin i))

omit [FiniteDimensional k Λ] in
private lemma exists_iso_indec_of_mem_additiveClosure_biproduct_air {s : ℕ}
    {F : Fin s → ModuleCat.{u} Λ} {X : ModuleCat.{u} Λ}
    (hXind : Indecomposable X) (hFind : ∀ j, Indecomposable (F j))
    (hXfin : FiniteDimensional k X) (hFfin : ∀ j, FiniteDimensional k (F j))
    (hadd : TauCeti.additiveClosure (biproduct F) X) :
    ∃ j : Fin s, Nonempty (X ≅ F j) := by
  classical
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  let Fprod : Fin d × Fin s → ModuleCat.{u} Λ := fun p ↦ F p.2
  let eBip : biproduct (fun _ : Fin d ↦ (biproduct F : ModuleCat.{u} Λ)) ≅ biproduct Fprod :=
    { hom := biproduct.lift fun p : Fin d × Fin s ↦
        biproduct.π (fun _ : Fin d ↦ (biproduct F : ModuleCat.{u} Λ)) p.1 ≫ biproduct.π F p.2
      inv := biproduct.desc (f := Fprod) fun p ↦
        biproduct.ι F p.2 ≫ biproduct.ι (fun _ : Fin d ↦ (biproduct F : ModuleCat.{u} Λ)) p.1
      hom_inv_id := by
        apply biproduct.hom_ext'; intro i
        apply biproduct.hom_ext'; intro l
        rw [← Category.assoc, ← Category.assoc]
        have h1 : (biproduct.ι F l ≫
            biproduct.ι (fun _ : Fin d ↦ (biproduct F : ModuleCat.{u} Λ)) i) ≫
            (biproduct.lift fun p : Fin d × Fin s ↦
              biproduct.π (fun _ : Fin d ↦ (biproduct F : ModuleCat.{u} Λ)) p.1 ≫
                biproduct.π F p.2) = biproduct.ι Fprod (i, l) := by
          apply biproduct.hom_ext; rintro ⟨i', l'⟩
          simp only [Category.assoc, biproduct.lift_π]
          by_cases hi : i = i'
          · subst hi; by_cases hl : l = l'
            · subst hl; simp [Fprod]
            · have hne : (i, l) ≠ (i, l') := fun h ↦ hl (congrArg Prod.snd h)
              simp [Fprod, biproduct.ι_π_ne _ hl, biproduct.ι_π_ne _ hne]
          · have hne : (i, l) ≠ (i', l') := fun h ↦ hi (congrArg Prod.fst h)
            rw [← Category.assoc (biproduct.ι _ i) (biproduct.π _ i'),
              biproduct.ι_π_ne _ hi, zero_comp, comp_zero, biproduct.ι_π_ne _ hne]
        rw [h1, biproduct.ι_desc, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'; rintro ⟨i, l⟩
        apply biproduct.hom_ext; rintro ⟨i', l'⟩
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π]
        by_cases hi : i = i'
        · subst hi; by_cases hl : l = l'
          · subst hl; simp [Fprod]
          · have hne : (i, l) ≠ (i, l') := fun h ↦ hl (congrArg Prod.snd h)
            simp [Fprod, biproduct.ι_π_ne _ hl, biproduct.ι_π_ne _ hne]
        · have hne : (i, l) ≠ (i', l') := fun h ↦ hi (congrArg Prod.fst h)
          rw [Category.id_comp, ← Category.assoc (biproduct.ι _ i) (biproduct.π _ i'),
            biproduct.ι_π_ne _ hi, biproduct.ι_π_ne _ hne, zero_comp, comp_zero] }
  let eFinF : biproduct Fprod ≅
      biproduct (fun m : Fin (Fintype.card (Fin d × Fin s)) ↦
        Fprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) :=
    (biproduct.whiskerEquiv (Fintype.equivFin (Fin d × Fin s)).symm fun _ ↦ Iso.refl _).symm
  have hFprod_fin : ∀ m, FiniteDimensional k
      (Fprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) :=
    fun m ↦ hFfin _
  have := finiteDimensional_biproduct_air (k := k) hFprod_fin
  obtain ⟨m, ⟨em⟩⟩ := exists_iso_summand_of_retract_biproduct (k := k)
    (fun m ↦ hFind _) hXind (r.i ≫ eBip.hom ≫ eFinF.hom) (eFinF.inv ≫ eBip.inv ≫ r.r)
    (by
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        Iso.hom_inv_id_assoc, r.retract])
  exact ⟨((Fintype.equivFin (Fin d × Fin s)).symm m).2, ⟨em⟩⟩

private lemma projective_biproduct_air {ι : Type} [Finite ι] {P : ι → ModuleCat.{u} Λ}
    (hP : ∀ i, Projective (P i)) : Projective (biproduct P : ModuleCat.{u} Λ) := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun {E Z} u e _ ↦ ?_⟩
  have hcomp : ∀ i : ι, ∃ v : P i ⟶ E, v ≫ e = biproduct.ι P i ≫ u := fun i ↦
    have := hP i; ⟨Projective.factorThru _ e, Projective.factorThru_comp _ e⟩
  choose v hv using hcomp
  exact ⟨biproduct.desc v, biproduct.hom_ext' _ _ fun i ↦ by
    rw [← Category.assoc, biproduct.ι_desc, hv i]⟩

private lemma isTauRigid_of_additiveClosure_air {M₀ M : ModuleCat.{u} Λ}
    [FiniteDimensional k M₀] [FiniteDimensional k M]
    (hM₀ : let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
      IsTauRigid k M₀)
    (hadd : TauCeti.additiveClosure M₀ M) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    IsTauRigid k M := by
  dsimp only
  let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  have hsplit := (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M₀ M₀).mp hM₀
  have hfac := facClass_le_of_additiveClosure k hadd
  rw [isTauRigid_iff]
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mpr fun Y hY ↦ ?_
  exact isExtOneSplit_of_retract r.i r.r r.retract
    (isExtOneSplit_biproduct (fun _ : Fin d ↦ M₀) Y fun _ ↦ hsplit Y (hfac Y hY))

private lemma projective_of_additiveClosure_air {P₀ P : ModuleCat.{u} Λ}
    [Projective P₀] (hadd : TauCeti.additiveClosure P₀ P) : Projective P := by
  obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
  have : Projective (biproduct (fun _ : Fin d ↦ P₀)) :=
    projective_biproduct_air fun _ ↦ inferInstance
  exact Retract.projective r

private lemma subsingleton_hom_of_additiveClosure_air {P₀ P M₀ M : ModuleCat.{u} Λ}
    (h : Subsingleton (P₀ ⟶ M₀))
    (hP : TauCeti.additiveClosure P₀ P) (hM : TauCeti.additiveClosure M₀ M) :
    Subsingleton (P ⟶ M) := by
  obtain ⟨dP, ⟨rP⟩⟩ := TauCeti.additiveClosure_iff.mp hP
  obtain ⟨dM, ⟨rM⟩⟩ := TauCeti.additiveClosure_iff.mp hM
  refine ⟨fun f g ↦ ?_⟩
  suffices hz : ∀ φ : P ⟶ M, φ = 0 by rw [hz f, hz g]
  intro φ
  have hz_mid : rP.r ≫ φ ≫ rM.i = 0 := by
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro j
    simpa [Category.assoc] using h.elim _ 0
  calc φ = (rP.i ≫ rP.r) ≫ φ ≫ (rM.i ≫ rM.r) := by
        rw [rP.retract, rM.retract, Category.id_comp, Category.comp_id]
    _ = rP.i ≫ (rP.r ≫ φ ≫ rM.i) ≫ rM.r := by simp only [Category.assoc]
    _ = 0 := by rw [hz_mid, zero_comp, comp_zero]

private lemma isTauRigidPair_of_additiveClosure_air {M₀ P₀ M P : ModuleCat.{u} Λ}
    [FiniteDimensional k M₀] [FiniteDimensional k M]
    (h0 : let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
      IsTauRigidModulePair k M₀ P₀)
    (hM : TauCeti.additiveClosure M₀ M) (hP : TauCeti.additiveClosure P₀ P) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    IsTauRigidModulePair k M P := by
  dsimp only
  have : Projective P₀ := h0.1
  exact ⟨projective_of_additiveClosure_air hP, isTauRigid_of_additiveClosure_air h0.2.1 hM,
    subsingleton_hom_of_additiveClosure_air h0.2.2 hP hM⟩

private lemma isTauRigid_biproduct_of_pairwise {ι : Type} [Finite ι] (F : ι → ModuleCat.{u} Λ)
    (hFfin : ∀ i, FiniteDimensional k (F i))
    (hFpair : ∀ i j,
      let : Module.Finite Λ (F i) :=
        have := hFfin i; Module.Finite.of_restrictScalars_finite k Λ (F i)
      let : Module.Finite Λ (F j) :=
        have := hFfin j; Module.Finite.of_restrictScalars_finite k Λ (F j)
      Subsingleton (F i ⟶ arTranslate k k (F j))) :
    let : FiniteDimensional k (biproduct F : ModuleCat.{u} Λ) :=
      finiteDimensional_biproduct_air (k := k) hFfin
    let : Module.Finite Λ (biproduct F : ModuleCat.{u} Λ) :=
      Module.Finite.of_restrictScalars_finite k Λ (biproduct F : ModuleCat.{u} Λ)
    IsTauRigid k (biproduct F) := by
  classical
  dsimp only
  let _ := Fintype.ofFinite ι
  let : FiniteDimensional k (biproduct F : ModuleCat.{u} Λ) :=
    finiteDimensional_biproduct_air (k := k) hFfin
  let : Module.Finite Λ (biproduct F : ModuleCat.{u} Λ) :=
    Module.Finite.of_restrictScalars_finite k Λ (biproduct F : ModuleCat.{u} Λ)
  have hsplit : ∀ i : ι,
      let : FiniteDimensional k (F i) := hFfin i
      let : Module.Finite Λ (F i) := Module.Finite.of_restrictScalars_finite k Λ (F i)
      ∀ Y : ModuleCat.{u} Λ, facClass k (biproduct F) Y → IsExtOneSplit (F i) Y := by
    intro i _ _ Y hY
    have hsub : Subsingleton (biproduct F ⟶ arTranslate k k (F i)) := ⟨fun a b ↦ by
      apply biproduct.hom_ext'; intro j
      have := hFfin j
      exact (hFpair j i).elim _ _⟩
    exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (F i) (biproduct F)).mp
      hsub Y hY
  rw [isTauRigid_iff]
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (biproduct F)
    (biproduct F)).mpr fun Y hY ↦ ?_
  exact isExtOneSplit_biproduct F Y fun i ↦
    have := hFfin i
    hsplit i Y hY

private lemma isTauRigid_biprod_of_isTauRigid {M U : ModuleCat.{u} Λ}
    [FiniteDimensional k M] [FiniteDimensional k U]
    (hMtau : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigid k M)
    (hUtau : let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
      IsTauRigid k U)
    (hMU : let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
      Subsingleton (M ⟶ arTranslate k k U))
    (hUM : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      Subsingleton (U ⟶ arTranslate k k M)) :
    let : FiniteDimensional k (M ⊞ U : ModuleCat.{u} Λ) :=
      (finDimProp_iff k Λ _).mp ((finDimProp k Λ).prop_biprod
        ((finDimProp_iff k Λ M).mpr inferInstance) ((finDimProp_iff k Λ U).mpr inferInstance))
    let : Module.Finite Λ (M ⊞ U : ModuleCat.{u} Λ) :=
      Module.Finite.of_restrictScalars_finite k Λ (M ⊞ U : ModuleCat.{u} Λ)
    IsTauRigid k (M ⊞ U) := by
  dsimp only
  let : FiniteDimensional k (M ⊞ U : ModuleCat.{u} Λ) :=
    (finDimProp_iff k Λ _).mp ((finDimProp k Λ).prop_biprod
      ((finDimProp_iff k Λ M).mpr inferInstance) ((finDimProp_iff k Λ U).mpr inferInstance))
  let : Module.Finite Λ (M ⊞ U : ModuleCat.{u} Λ) :=
    Module.Finite.of_restrictScalars_finite k Λ (M ⊞ U : ModuleCat.{u} Λ)
  let F : Bool → ModuleCat.{u} Λ := fun b ↦ if b then M else U
  have hFfin : ∀ b, FiniteDimensional k (F b) := by
    intro b; cases b <;> dsimp [F] <;> infer_instance
  have hFpair : ∀ b₁ b₂,
      let : Module.Finite Λ (F b₁) :=
        have := hFfin b₁; Module.Finite.of_restrictScalars_finite k Λ (F b₁)
      let : Module.Finite Λ (F b₂) :=
        have := hFfin b₂; Module.Finite.of_restrictScalars_finite k Λ (F b₂)
      Subsingleton (F b₁ ⟶ arTranslate k k (F b₂)) := by
    rintro (_ | _) (_ | _) <;> [exact hUtau; exact hUM; exact hMU; exact hMtau]
  have e : M ⊞ U ≅ biproduct F :=
    { hom := biproduct.lift fun | true => biprod.fst | false => biprod.snd
      inv := biprod.lift (biproduct.π F true) (biproduct.π F false)
      hom_inv_id := by
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, biproduct.lift_π, Category.id_comp]
        · rw [Category.assoc, biprod.lift_snd, biproduct.lift_π, Category.id_comp]
      inv_hom_id := by
        apply biproduct.hom_ext; rintro (_ | _)
        · simp only [Category.assoc, biproduct.lift_π]
          erw [biprod.lift_snd]; rw [Category.id_comp]
        · simp only [Category.assoc, biproduct.lift_π]
          erw [biprod.lift_fst]; rw [Category.id_comp] }
  let : FiniteDimensional k (biproduct F : ModuleCat.{u} Λ) :=
    finiteDimensional_biproduct_air (k := k) hFfin
  let : Module.Finite Λ (biproduct F : ModuleCat.{u} Λ) :=
    Module.Finite.of_restrictScalars_finite k Λ (biproduct F : ModuleCat.{u} Λ)
  exact IsTauRigid.of_iso (isTauRigid_biproduct_of_pairwise F hFfin hFpair) e.symm

omit [FiniteDimensional k Λ] in
private lemma numIndecSummands_biprod_succ_air {M U : ModuleCat.{u} Λ}
    [FiniteDimensional k M] [FiniteDimensional k U]
    (hUind : Indecomposable U) {r : ℕ} {F : Fin r → ModuleCat.{u} Λ}
    (hFind : ∀ i, Indecomposable (F i))
    (hFneq : ∀ i j, i ≠ j → ¬ Nonempty (F i ≅ F j))
    (eM : M ≅ biproduct F)
    (hU_neq : ∀ i : Fin r, ¬ Nonempty (F i ≅ U)) :
    numIndecSummands (M ⊞ U) = numIndecSummands M + 1 := by
  have hFfin : ∀ i, FiniteDimensional k (F i) := fun i ↦
    finiteDimensional_of_retract_air (k := k)
      { i := biproduct.ι F i ≫ eM.inv, r := eM.hom ≫ biproduct.π F i, retract := by simp }
  let G : Fin (r + 1) → ModuleCat.{u} Λ := fun i ↦ if h : i.val < r then F ⟨i.val, h⟩ else U
  have hGcast : ∀ i : Fin r, G i.castSucc = F i := fun i ↦ dite_eq_left i.isLt
  have hGlast : G (Fin.last r) = U := dite_eq_right (Nat.lt_irrefl r)
  have hGfin : ∀ i, FiniteDimensional k (G i) := fun i ↦ by
    by_cases h : i.val < r
    · have hEq : G i = F ⟨i.val, h⟩ := dite_eq_left h
      rw [hEq]; exact hFfin ⟨i.val, h⟩
    · have hEq : G i = U := dite_eq_right h
      rw [hEq]; infer_instance
  have hGind : ∀ i, Indecomposable (G i) := fun i ↦ by
    by_cases h : i.val < r
    · have hEq : G i = F ⟨i.val, h⟩ := dite_eq_left h
      rw [hEq]; exact hFind ⟨i.val, h⟩
    · have hEq : G i = U := dite_eq_right h
      rw [hEq]; exact hUind
  have hGneq : ∀ i j, i ≠ j → ¬ Nonempty (G i ≅ G j) := fun i j hij ⟨eij⟩ ↦ by
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · have hGi : G i = F ⟨i.val, hi⟩ := dite_eq_left hi
      have hGj : G j = F ⟨j.val, hj⟩ := dite_eq_left hj
      exact hFneq ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := r)) h)))
        ⟨(eqToIso hGi).symm ≪≫ eij ≪≫ eqToIso hGj⟩
    · have hGi : G i = F ⟨i.val, hi⟩ := dite_eq_left hi
      have hGj : G j = U := dite_eq_right hj
      exact hU_neq ⟨i.val, hi⟩ ⟨(eqToIso hGi).symm ≪≫ eij ≪≫ eqToIso hGj⟩
    · have hGi : G i = U := dite_eq_right hi
      have hGj : G j = F ⟨j.val, hj⟩ := dite_eq_left hj
      exact hU_neq ⟨j.val, hj⟩ ⟨(eqToIso hGj).symm ≪≫ eij.symm ≪≫ eqToIso hGi⟩
    · exact hij (Fin.ext (by omega))
  let invComp : ∀ a : Fin (r + 1), G a ⟶ M ⊞ U := fun a ↦
    if h : a.val < r then
      eqToHom (dite_eq_left h : G a = F ⟨a.val, h⟩) ≫ biproduct.ι F ⟨a.val, h⟩ ≫ eM.inv ≫ biprod.inl
    else
      eqToHom (dite_eq_right h : G a = U) ≫ biprod.inr
  have eMU : M ⊞ U ≅ biproduct G :=
    { hom := biprod.desc
        (eM.hom ≫ biproduct.desc fun i ↦
          eqToHom (hGcast i).symm ≫ biproduct.ι G i.castSucc)
        (eqToHom hGlast.symm ≫ biproduct.ι G (Fin.last r))
      inv := biproduct.desc invComp
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, Category.assoc]
          have hleft : (biproduct.desc fun i : Fin r ↦
              eqToHom (hGcast i).symm ≫ biproduct.ι G i.castSucc) ≫
              biproduct.desc invComp = eM.inv ≫ biprod.inl := by
            apply biproduct.hom_ext'; intro i
            rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc]
            have hi : i.castSucc.val < r := i.isLt
            have hinv : invComp i.castSucc =
                eqToHom (dite_eq_left hi : G i.castSucc = F i) ≫ biproduct.ι F i ≫
                  eM.inv ≫ biprod.inl := dite_eq_left hi
            rw [hinv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [hleft, Iso.hom_inv_id_assoc, Category.comp_id]
        · rw [biprod.inr_desc_assoc, Category.assoc, biproduct.ι_desc]
          have hlast : ¬ (Fin.last r).val < r := Nat.lt_irrefl r
          have hinv : invComp (Fin.last r) =
              eqToHom (dite_eq_right hlast : G (Fin.last r) = U) ≫ biprod.inr :=
            dite_eq_right hlast
          rw [hinv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro a
        rw [Category.comp_id, biproduct.ι_desc_assoc]
        by_cases ha : a.val < r
        · have hinv : invComp a =
              eqToHom (dite_eq_left ha : G a = F ⟨a.val, ha⟩) ≫ biproduct.ι F ⟨a.val, ha⟩ ≫
                eM.inv ≫ biprod.inl := dite_eq_left ha
          rw [hinv, Category.assoc, Category.assoc, Category.assoc, biprod.inl_desc,
            Iso.inv_hom_id_assoc, biproduct.ι_desc, ← Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp]
          rfl
        · have hinv : invComp a = eqToHom (dite_eq_right ha : G a = U) ≫ biprod.inr :=
            dite_eq_right ha
          have ha_eq : Fin.last r = a := Fin.ext (by change r = a.val; omega)
          rw [hinv, Category.assoc, biprod.inr_desc, ← Category.assoc, eqToHom_trans]
          cases ha_eq
          rw [eqToHom_refl, Category.id_comp] }
  rw [numIndecSummands_of_iso eMU, numIndecSummands_biproduct_eq (k := k) G hGfin hGind hGneq,
    numIndecSummands_of_iso eM, numIndecSummands_biproduct_eq (k := k) F hFfin hFind hFneq]

end BijectionHelpers

/-! ### 1. Adachi–Iyama–Reiten Bijection (Theorem 1) -/

section AIRDefinitions

/-- The `ObjectProperty` on `(ModuleCat.{u} Λ) × (ModuleCat.{u} Λ)` of finite-dimensional basic
$\tau$-tilting pairs, packaged via `TauPairObj` so isomorphism classes form a `Skeleton`. -/
structure TauPairObj (Λ : Type u) [Ring Λ] where
  /-- First component `M` of the pair `(M, P)`. -/
  fst : ModuleCat.{u} Λ
  /-- Second component `P` of the pair `(M, P)`. -/
  snd : ModuleCat.{u} Λ

/-- Isomorphisms of pairs `(M, P) ≅ (M', P')` are pairs of module isomorphisms. -/
instance instCategoryTauPairObj (Λ : Type u) [Ring Λ] : Category (TauPairObj Λ) where
  Hom A B := (A.fst ⟶ B.fst) × (A.snd ⟶ B.snd)
  id A := (𝟙 A.fst, 𝟙 A.snd)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)

private def tauPairIsoMk {Λ : Type u} [Ring Λ] {A B : TauPairObj Λ}
    (e₁ : A.fst ≅ B.fst) (e₂ : A.snd ≅ B.snd) : A ≅ B where
  hom := (e₁.hom, e₂.hom)
  inv := (e₁.inv, e₂.inv)
  hom_inv_id := Prod.ext e₁.hom_inv_id e₂.hom_inv_id
  inv_hom_id := Prod.ext e₁.inv_hom_id e₂.inv_hom_id

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat in
/-- Property of a pair `(M, P) : TauPairObj Λ` being a finite-dimensional basic $\tau$-tilting
pair. -/
def basicTauTiltingPairProp (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] : ObjectProperty (TauPairObj Λ) :=
  fun X ↦
    ∃ (_ : FiniteDimensional k X.fst) (_ : FiniteDimensional k X.snd),
      let : Module.Finite Λ X.fst := Module.Finite.of_restrictScalars_finite k Λ X.fst
      let : IsArtinian Λ X.fst := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ X.snd := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k X.fst X.snd

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat in
lemma basicTauTiltingPairProp_def (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] :
    basicTauTiltingPairProp k Λ = fun X : TauPairObj Λ ↦
      ∃ (_ : FiniteDimensional k X.fst) (_ : FiniteDimensional k X.snd),
        let : Module.Finite Λ X.fst := Module.Finite.of_restrictScalars_finite k Λ X.fst
        let : IsArtinian Λ X.fst := isArtinian_of_tower k inferInstance
        let : IsArtinian Λ X.snd := isArtinian_of_tower k inferInstance
        IsBasicTauTiltingPair k X.fst X.snd := rfl

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat in
@[simp, grind =]
lemma basicTauTiltingPairProp_iff (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (X : TauPairObj Λ) :
    basicTauTiltingPairProp k Λ X ↔
      ∃ (_ : FiniteDimensional k X.fst) (_ : FiniteDimensional k X.snd),
        let : Module.Finite Λ X.fst := Module.Finite.of_restrictScalars_finite k Λ X.fst
        let : IsArtinian Λ X.fst := isArtinian_of_tower k inferInstance
        let : IsArtinian Λ X.snd := isArtinian_of_tower k inferInstance
        IsBasicTauTiltingPair k X.fst X.snd := Iff.rfl

instance instIsClosedUnderIsomorphismsBasicTauTiltingPairProp
    (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ] :
    (basicTauTiltingPairProp k Λ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    let : Module k X.fst := ModuleCat.moduleOfAlgebraModule X.fst
    let : IsScalarTower k Λ X.fst := ModuleCat.isScalarTower_of_algebra_moduleCat X.fst
    let : Module k X.snd := ModuleCat.moduleOfAlgebraModule X.snd
    let : IsScalarTower k Λ X.snd := ModuleCat.isScalarTower_of_algebra_moduleCat X.snd
    let : Module k Y.fst := ModuleCat.moduleOfAlgebraModule Y.fst
    let : IsScalarTower k Λ Y.fst := ModuleCat.isScalarTower_of_algebra_moduleCat Y.fst
    let : Module k Y.snd := ModuleCat.moduleOfAlgebraModule Y.snd
    let : IsScalarTower k Λ Y.snd := ModuleCat.isScalarTower_of_algebra_moduleCat Y.snd
    obtain ⟨h1, h2, h3⟩ := (basicTauTiltingPairProp_iff k Λ X).mp hX
    have e₁ : X.fst ≅ Y.fst :=
      { hom := e.hom.1, inv := e.inv.1,
        hom_inv_id := congrArg Prod.fst e.hom_inv_id,
        inv_hom_id := congrArg Prod.fst e.inv_hom_id }
    have e₂ : X.snd ≅ Y.snd :=
      { hom := e.hom.2, inv := e.inv.2,
        hom_inv_id := congrArg Prod.snd e.hom_inv_id,
        inv_hom_id := congrArg Prod.snd e.inv_hom_id }
    have hY1 : FiniteDimensional k Y.fst := (finDimProp_iff k Λ _).mpr h1 |>
      (finDimProp k Λ).prop_of_iso e₁ |> (finDimProp_iff k Λ _).mp
    have hY2 : FiniteDimensional k Y.snd := (finDimProp_iff k Λ _).mpr h2 |>
      (finDimProp k Λ).prop_of_iso e₂ |> (finDimProp_iff k Λ _).mp
    refine ⟨hY1, hY2, ?_⟩
    let : Module.Finite Λ X.fst := Module.Finite.of_restrictScalars_finite k Λ X.fst
    let : Module.Finite Λ Y.fst := Module.Finite.of_restrictScalars_finite k Λ Y.fst
    let : IsNoetherian Λ X.fst := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X.fst := isArtinian_of_tower k inferInstance
    let : IsArtinian Λ Y.fst := isArtinian_of_tower k inferInstance
    let : IsNoetherian Λ X.snd := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X.snd := isArtinian_of_tower k inferInstance
    let : IsArtinian Λ Y.snd := isArtinian_of_tower k inferInstance
    exact h3.of_iso e₁ e₂

end AIRDefinitions

section AIRBijection

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- **Adachi–Iyama–Reiten Theorem (Part (i))** ( (i)):
for every $\tau$-rigid pair `(M, P)` in `mod(Λ)`, `facClass k M` is a functorially finite torsion
class. -/
theorem functoriallyFiniteTorsionClass_facClass_of_isTauRigidPair
    {M P : ModuleCat.{u} Λ} [FiniteDimensional k M]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigidModulePair k M P) :
    IsFunctoriallyFiniteTorsionClass k (facClass k M) :=
  ⟨isFinDimTorsionClass_fac_of_isTauRigid (k := k) M hMP.2.1, M, inferInstance, rfl⟩

/-- **Adachi–Iyama–Reiten Theorem (Part (iii) — Additive Closure Form)**
( (iii)): for any $\tau$-tilting pair `(M, P)` in `mod(Λ)` and any
finite-dimensional `Λ`-module `X`, `X` is Ext-projective in `facClass k M` if and only if
`X ∈ additiveClosure M` (equivalently, `add(P(Fac M)) = add(M)`). -/
theorem isExtProjectiveIn_facClass_iff_mem_additiveClosure
    {M P X : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P]
    [FiniteDimensional k X]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauTiltingPair k M P) :
    IsExtProjectiveIn (facClass k M) X ↔ TauCeti.additiveClosure M X := by
  classical
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  constructor
  · intro hXext
    obtain ⟨M₀, hM₀fin, hM₀basic, hM₀add, hM₀fac, hM₀num⟩ := exists_basic_version (k := k) M
    have : FiniteDimensional k M₀ := hM₀fin
    let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
    let : IsNoetherian Λ M₀ := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ M₀ := isArtinian_of_tower k inferInstance
    have hM₀_tau : IsTauRigid k M₀ := (isTauRigid_iff_of_additiveClosure_eq hM₀add).mpr hMP.1.2.1
    have hP_M₀ : Subsingleton (P ⟶ M₀) := ⟨fun a b ↦ by
      obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hM₀add ▸ TauCeti.additiveClosure_self M₀)
      have hz : ∀ φ : P ⟶ M₀, φ = 0 := fun φ ↦ by
        have hcomp : φ ≫ r.i = 0 := by
          apply biproduct.hom_ext; intro _; exact hMP.1.2.2.elim _ _
        calc φ = φ ≫ (r.i ≫ r.r) := by rw [r.retract, Category.comp_id]
          _ = (φ ≫ r.i) ≫ r.r := (Category.assoc _ _ _).symm
          _ = 0 := by rw [hcomp, zero_comp]
      rw [hz a, hz b]⟩
    have h_indec : ∀ U : ModuleCat.{u} Λ, FiniteDimensional k U → Indecomposable U →
        IsExtProjectiveIn (facClass k M₀) U → TauCeti.additiveClosure M₀ U := by
      intro U hUfin hUind hUext
      have hU_tau : let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
          IsTauRigid k U := by
        dsimp only; rw [isTauRigid_iff]
        exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) U U).mpr
          fun Y hY ↦ hUext.2 Y ((facClass_le_iff k (isFinDimTorsionClass_fac_of_isTauRigid
            (k := k) M₀ hM₀_tau) U).mpr hUext.1 Y hY)
      have hM₀_split :=
        (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M₀ M₀).mp hM₀_tau
      have hMU_orth :
          let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
          Subsingleton (M₀ ⟶ arTranslate k k U) :=
        (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) U M₀).mpr
          fun Y hY ↦ hUext.2 Y hY
      have hUM_orth : Subsingleton (U ⟶ arTranslate k k M₀) :=
        (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M₀ U).mpr
          fun Y hY ↦ hM₀_split Y ((facClass_le_iff k (isFinDimTorsionClass_fac_of_isTauRigid
            (k := k) M₀ hM₀_tau) U).mpr hUext.1 Y hY)
      let : FiniteDimensional k (M₀ ⊞ U : ModuleCat.{u} Λ) :=
        (finDimProp_iff k Λ _).mp ((finDimProp k Λ).prop_biprod
          ((finDimProp_iff k Λ M₀).mpr inferInstance) ((finDimProp_iff k Λ U).mpr inferInstance))
      let : Module.Finite Λ (M₀ ⊞ U : ModuleCat.{u} Λ) :=
        Module.Finite.of_restrictScalars_finite k Λ (M₀ ⊞ U : ModuleCat.{u} Λ)
      have hMU_tau : let : Module.Finite Λ (M₀ ⊞ U : ModuleCat.{u} Λ) :=
          Module.Finite.of_restrictScalars_finite k Λ (M₀ ⊞ U : ModuleCat.{u} Λ)
          IsTauRigid k (M₀ ⊞ U) :=
        isTauRigid_biprod_of_isTauRigid hM₀_tau hU_tau hMU_orth hUM_orth
      have hP_hom : Subsingleton (P ⟶ M₀ ⊞ U) := ⟨fun a b ↦ by
        suffices hz : ∀ φ : P ⟶ M₀ ⊞ U, φ = 0 by rw [hz a, hz b]
        intro φ
        have h1 : φ ≫ biprod.fst = 0 := hP_M₀.elim _ 0
        have h2 : φ ≫ biprod.snd = 0 := by
          obtain ⟨r, p, hp⟩ := hUext.1.1
          have : Projective P := hMP.1.1
          have hSubPM : Subsingleton (P ⟶ biproduct fun _ : Fin r ↦ M₀) :=
            ⟨fun f g ↦ biproduct.hom_ext _ _ fun _ ↦ hP_M₀.elim _ _⟩
          rw [← Projective.factorThru_comp (φ ≫ biprod.snd) p,
            hSubPM.elim (Projective.factorThru (φ ≫ biprod.snd) p) 0, zero_comp]
        apply biprod.hom_ext <;> simp [h1, h2]⟩
      have hle : numIndecSummands (M₀ ⊞ U) + numIndecSummands P ≤
          numIndecSummands (ModuleCat.of Λ Λ) :=
        numIndecSummands_add_le_regular_of_isTauRigidPair ⟨hMP.1.1, hMU_tau, hP_hom⟩
      have hnum_eq : numIndecSummands (M₀ ⊞ U) = numIndecSummands M₀ := by
        have hge : numIndecSummands M₀ ≤ numIndecSummands (M₀ ⊞ U) :=
          numIndecSummands_le_of_retract (k := k)
            ⟨{ i := biprod.inl, r := biprod.fst, retract := by simp }⟩
        have := hMP.2
        omega
      by_contra hnot
      obtain ⟨r, F, hFind, hFneq, ⟨eM₀⟩⟩ :=
        (isBasicModule_iff_exists_biproduct (k := k) M₀).mp (hM₀basic inferInstance)
      have hU_neq : ∀ i : Fin r, ¬ Nonempty (F i ≅ U) := fun i ⟨ei⟩ ↦
        hnot ((TauCeti.additiveClosure M₀).prop_of_iso ei
          ((TauCeti.additiveClosure M₀).prop_of_retract
            { i := biproduct.ι F i ≫ eM₀.inv, r := eM₀.hom ≫ biproduct.π F i, retract := by simp }
            (TauCeti.additiveClosure_self M₀)))
      have hcard := numIndecSummands_biprod_succ_air (k := k) hUind hFind hFneq eM₀ hU_neq
      omega
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    obtain ⟨m, G, hGind, ⟨eX⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct X
    have hGfin : ∀ i, FiniteDimensional k (G i) := fun i ↦
      finiteDimensional_of_retract_air (k := k)
        { i := biproduct.ι G i ≫ eX.inv, r := eX.hom ≫ biproduct.π G i, retract := by simp }
    rw [← hM₀add]
    refine (TauCeti.additiveClosure M₀).prop_of_iso eX.symm (prop_biproduct_fin G fun i ↦ ?_)
    have hret : Retract (G i) X :=
      { i := biproduct.ι G i ≫ eX.inv, r := eX.hom ≫ biproduct.π G i, retract := by simp }
    have hGi_ext : IsExtProjectiveIn (facClass k M₀) (G i) := by
      have hGi_in : facClass k M₀ (G i) := by
        rw [hM₀fac]
        have : Epi hret.r := ⟨fun _ _ h ↦ by
          simpa [← Category.assoc, hret.retract] using congrArg (hret.i ≫ ·) h⟩
        obtain ⟨r, p, hp⟩ := hXext.1.1
        exact ⟨⟨r, p ≫ hret.r, epi_comp p hret.r⟩, (finDimProp_iff k Λ _).mpr (hGfin i)⟩
      refine ⟨hGi_in, fun Y hY ↦ ?_⟩
      exact isExtOneSplit_of_retract hret.i hret.r hret.retract (hXext.2 Y (hM₀fac ▸ hY))
    exact h_indec (G i) (hGfin i) (hGind i) hGi_ext
  · intro hadd
    obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
    refine ⟨facClass_le_of_additiveClosure k hadd X (facClass_self k X), fun Y hY ↦ ?_⟩
    have hMsplit := (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mp
      hMP.1.2.1 Y hY
    exact isExtOneSplit_of_retract r.i r.r r.retract
      (isExtOneSplit_biproduct (fun _ : Fin d ↦ M) Y fun _ ↦ hMsplit)

/-- **Adachi–Iyama–Reiten Theorem (Part (iii) — Indecomposable Direct Summands)**
( (iii)): for any $\tau$-tilting pair `(M, P)` in `mod(Λ)`, a
finite-dimensional indecomposable `Λ`-module `U` is Ext-projective in `facClass k M` if and only
if `U` is isomorphic to a direct summand of `M` (`Nonempty (Retract U M)`). -/
theorem isExtProjectiveIn_facClass_iff_nonempty_retract_of_indecomposable
    {M P U : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P]
    [FiniteDimensional k U]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauTiltingPair k M P)
    (hUind : Indecomposable U) :
    IsExtProjectiveIn (facClass k M) U ↔ Nonempty (Retract U M) := by
  rw [isExtProjectiveIn_facClass_iff_mem_additiveClosure hMP]
  constructor
  · intro hadd
    let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
    obtain ⟨s, F, hFind, ⟨eM⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct M
    have hFfin : ∀ j, FiniteDimensional k (F j) := fun j ↦
      finiteDimensional_of_retract_air (k := k)
        { i := biproduct.ι F j ≫ eM.inv, r := eM.hom ≫ biproduct.π F j, retract := by simp }
    have haddF : TauCeti.additiveClosure (biproduct F) U := by
      obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hadd
      exact TauCeti.additiveClosure_iff.mpr
        ⟨d, ⟨{ i := r.i ≫ biproduct.map fun _ ↦ eM.hom,
               r := biproduct.map (fun _ ↦ eM.inv) ≫ r.r,
               retract := by
                 have hid : (biproduct.map fun _ : Fin d ↦ eM.hom) ≫
                     biproduct.map (fun _ ↦ eM.inv) = 𝟙 _ := by
                   apply biproduct.hom_ext'; intro a
                   rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_map,
                     ← Category.assoc, eM.hom_inv_id, Category.id_comp, Category.comp_id]
                 rw [Category.assoc, ← Category.assoc (biproduct.map _), hid,
                   Category.id_comp, r.retract] }⟩⟩
    obtain ⟨j, ⟨ej⟩⟩ := exists_iso_indec_of_mem_additiveClosure_biproduct_air (k := k)
      hUind hFind inferInstance hFfin haddF
    exact ⟨{ i := ej.hom ≫ biproduct.ι F j ≫ eM.inv,
             r := eM.hom ≫ biproduct.π F j ≫ ej.inv,
             retract := by simp }⟩
  · rintro ⟨r⟩
    exact (TauCeti.additiveClosure M).prop_of_retract r (TauCeti.additiveClosure_self M)

/-- **Adachi–Iyama–Reiten Theorem (Part (ii) — Injectivity)** ( (ii)):
if `(M, P)` and `(M', P')` are basic $\tau$-tilting pairs with `facClass k M = facClass k M'`,
then `M ≅ M'` and `P ≅ P'`. -/
theorem nonempty_iso_proj_facClass_of_isBasicTauTiltingPair
    {M P M' P' : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P]
    [FiniteDimensional k M'] [FiniteDimensional k P']
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P)
    (hMP' : let : Module.Finite Λ M' := Module.Finite.of_restrictScalars_finite k Λ M'
      let : IsArtinian Λ M' := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P' := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M' P')
    (hfac : facClass k M = facClass k M') :
    Nonempty (M ≅ M') ∧ Nonempty (P ≅ P') := by
  classical
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : Module.Finite Λ M' := Module.Finite.of_restrictScalars_finite k Λ M'
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ M' := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M' := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P' := isArtinian_of_tower k inferInstance
  obtain ⟨hMP_tilt, hM_basic, -⟩ := (isBasicTauTiltingPair_iff k M P).mp hMP
  obtain ⟨hMP'_tilt, hM'_basic, -⟩ := (isBasicTauTiltingPair_iff k M' P').mp hMP'
  have heM : Nonempty (M ≅ M') := by
    obtain ⟨r, F, hFind, hFneq, ⟨eM⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) M).mp hM_basic
    obtain ⟨s, F', hF'ind, hF'neq, ⟨eM'⟩⟩ :=
      (isBasicModule_iff_exists_biproduct (k := k) M').mp hM'_basic
    have hFfin : ∀ i, FiniteDimensional k (F i) := fun i ↦ finiteDimensional_of_retract_air (k := k)
      { i := biproduct.ι F i ≫ eM.inv, r := eM.hom ≫ biproduct.π F i, retract := by simp }
    have hF'fin : ∀ j, FiniteDimensional k (F' j) := fun j ↦
      finiteDimensional_of_retract_air (k := k)
        { i := biproduct.ι F' j ≫ eM'.inv, r := eM'.hom ≫ biproduct.π F' j, retract := by simp }
    have hFtoF' : ∀ i : Fin r, ∃ j : Fin s, Nonempty (F i ≅ F' j) := fun i ↦ by
      have : FiniteDimensional k (F i) := hFfin i
      have hFi_add : TauCeti.additiveClosure M (F i) :=
        (TauCeti.additiveClosure M).prop_of_retract
          { i := biproduct.ι F i ≫ eM.inv, r := eM.hom ≫ biproduct.π F i, retract := by simp }
          (TauCeti.additiveClosure_self M)
      have hFi_ext : IsExtProjectiveIn (facClass k M) (F i) :=
        (isExtProjectiveIn_facClass_iff_mem_additiveClosure hMP_tilt).mpr hFi_add
      have hFi_add' : TauCeti.additiveClosure M' (F i) :=
        (isExtProjectiveIn_facClass_iff_mem_additiveClosure hMP'_tilt).mp (hfac ▸ hFi_ext)
      have hFi_addB : TauCeti.additiveClosure (biproduct F') (F i) := by
        obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hFi_add'
        exact TauCeti.additiveClosure_iff.mpr
          ⟨d, ⟨{ i := r.i ≫ biproduct.map fun _ ↦ eM'.hom,
                 r := biproduct.map (fun _ ↦ eM'.inv) ≫ r.r,
                 retract := by
                   have hid : (biproduct.map fun _ : Fin d ↦ eM'.hom) ≫
                       biproduct.map (fun _ ↦ eM'.inv) = 𝟙 _ := by
                     apply biproduct.hom_ext'; intro a
                     rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_map,
                       ← Category.assoc, eM'.hom_inv_id, Category.id_comp, Category.comp_id]
                   rw [Category.assoc, ← Category.assoc (biproduct.map _), hid,
                     Category.id_comp, r.retract] }⟩⟩
      exact exists_iso_indec_of_mem_additiveClosure_biproduct_air (k := k) (hFind i)
        hF'ind (hFfin i) hF'fin hFi_addB
    have hF'toF : ∀ j : Fin s, ∃ i : Fin r, Nonempty (F' j ≅ F i) := fun j ↦ by
      have : FiniteDimensional k (F' j) := hF'fin j
      have hFj_add' : TauCeti.additiveClosure M' (F' j) :=
        (TauCeti.additiveClosure M').prop_of_retract
          { i := biproduct.ι F' j ≫ eM'.inv, r := eM'.hom ≫ biproduct.π F' j, retract := by simp }
          (TauCeti.additiveClosure_self M')
      have hFj_ext' : IsExtProjectiveIn (facClass k M') (F' j) :=
        (isExtProjectiveIn_facClass_iff_mem_additiveClosure hMP'_tilt).mpr hFj_add'
      have hFj_add : TauCeti.additiveClosure M (F' j) :=
        (isExtProjectiveIn_facClass_iff_mem_additiveClosure hMP_tilt).mp (hfac.symm ▸ hFj_ext')
      have hFj_addB : TauCeti.additiveClosure (biproduct F) (F' j) := by
        obtain ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hFj_add
        exact TauCeti.additiveClosure_iff.mpr
          ⟨d, ⟨{ i := r.i ≫ biproduct.map fun _ ↦ eM.hom,
                 r := biproduct.map (fun _ ↦ eM.inv) ≫ r.r,
                 retract := by
                   have hid : (biproduct.map fun _ : Fin d ↦ eM.hom) ≫
                       biproduct.map (fun _ ↦ eM.inv) = 𝟙 _ := by
                     apply biproduct.hom_ext'; intro a
                     rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_map,
                       ← Category.assoc, eM.hom_inv_id, Category.id_comp, Category.comp_id]
                   rw [Category.assoc, ← Category.assoc (biproduct.map _), hid,
                     Category.id_comp, r.retract] }⟩⟩
      exact exists_iso_indec_of_mem_additiveClosure_biproduct_air (k := k) (hF'ind j)
        hFind (hF'fin j) hFfin hFj_addB
    choose φ hφ using hFtoF'
    have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
      by_contra hne
      exact hFneq i₁ i₂ hne ⟨(hφ i₁).some ≪≫ eqToIso (congrArg F' h) ≪≫ (hφ i₂).some.symm⟩
    have hφ_surj : Function.Surjective φ := fun j ↦ by
      obtain ⟨i, ⟨eji⟩⟩ := hF'toF j
      refine ⟨i, ?_⟩
      by_contra hne
      exact hF'neq (φ i) j hne ⟨(hφ i).some.symm ≪≫ eji.symm⟩
    let σ : Fin r ≃ Fin s := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    exact ⟨eM.trans ((biproduct.whiskerEquiv σ fun i ↦ (hφ i).some.symm).trans eM'.symm)⟩
  exact ⟨heM, nonempty_iso_proj_of_isBasicTauTiltingPair hMP hMP' heM⟩

end AIRBijection

section AIRBijectionEquiv

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat in
/-- **Adachi–Iyama–Reiten Bijection** ( (ii)):
the assignment `(M, P) ↦ facClass k M` induces a bijection between isomorphism classes of basic
$\tau$-tilting pairs in `mod(Λ)` and functorially finite torsion classes in `mod(Λ)`. -/
noncomputable def basicTauTiltingPairEquivTorsionClass (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] [FiniteDimensional k Λ] :
    Skeleton (basicTauTiltingPairProp k Λ).FullSubcategory ≃
      { W : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k W } :=
  let fwd : Skeleton (basicTauTiltingPairProp k Λ).FullSubcategory →
      { W : ObjectProperty (ModuleCat.{u} Λ) // IsFunctoriallyFiniteTorsionClass k W } :=
    (basicTauTiltingPairProp k Λ).skeletonLift
      (fun X ↦
        have hX := (basicTauTiltingPairProp_iff k Λ X.obj).mp X.property
        have := hX.1
        have := hX.2.1
        let : Module.Finite Λ X.obj.fst := Module.Finite.of_restrictScalars_finite k Λ X.obj.fst
        let : IsArtinian Λ X.obj.fst := isArtinian_of_tower k inferInstance
        let : IsArtinian Λ X.obj.snd := isArtinian_of_tower k inferInstance
        ⟨facClass k X.obj.fst,
          functoriallyFiniteTorsionClass_facClass_of_isTauRigidPair
            ((isBasicTauTiltingPair_iff k X.obj.fst X.obj.snd).mp hX.2.2).1.1⟩)
      (fun X Y ⟨e⟩ ↦ Subtype.ext (facClass_of_iso k
        { hom := e.hom.1, inv := e.inv.1,
          hom_inv_id := congrArg Prod.fst e.hom_inv_id,
          inv_hom_id := congrArg Prod.fst e.inv_hom_id }))
  Equiv.ofBijective fwd
    ⟨fun x y hxy ↦ by
      set X := (fromSkeleton _).obj x; set Y := (fromSkeleton _).obj y
      have hX := (basicTauTiltingPairProp_iff k Λ X.obj).mp X.property
      have hY := (basicTauTiltingPairProp_iff k Λ Y.obj).mp Y.property
      have := hX.1; have := hX.2.1; have := hY.1; have := hY.2.1
      rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at hxy
      dsimp only [fwd] at hxy
      rw [ObjectProperty.skeletonLift_toSkeleton, ObjectProperty.skeletonLift_toSkeleton] at hxy
      have hfac := congrArg Subtype.val hxy
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := nonempty_iso_proj_facClass_of_isBasicTauTiltingPair
        (M := X.obj.fst) (P := X.obj.snd) (M' := Y.obj.fst) (P' := Y.obj.snd)
        hX.2.2 hY.2.2 hfac
      have hcls := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
        (basicTauTiltingPairProp k Λ) X.property Y.property).mpr ⟨tauPairIsoMk e₁ e₂⟩
      rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at hcls,
    fun W ↦ by
      obtain ⟨M, P, hMfin, hPfin, hMP, hW_eq⟩ :=
        exists_basicTauTiltingPair_of_isFunctoriallyFiniteTorsionClass W.property
      refine ⟨toSkeleton ⟨⟨M, P⟩, (basicTauTiltingPairProp_iff k Λ ⟨M, P⟩).mpr
        ⟨hMfin, hPfin, hMP⟩⟩, ?_⟩
      dsimp only [fwd]
      rw [ObjectProperty.skeletonLift_toSkeleton]
      exact Subtype.ext hW_eq.symm⟩

end AIRBijectionEquiv

end ModuleCat
