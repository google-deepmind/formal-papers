/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.HilbertTangent
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.ReverseTangentCategory

/-!
# Reverse Tangent Category Structure on Finite-Dimensional Real Hilbert Spaces

Constructs the Hilbert-space orthogonal dual bundle functor `hilbDualFun`, proves pullback
invertibility `isIso_hilbDualFun_pullbackMap_back`, establishes strict involutivity
`dualBundle_dualBundle`, constructs the unit and counit natural isomorphisms `unitIso` and
`counitIso`, and equips `PaperLib.CategoryTheory.FinHilbCat.{u}` (with tangent submersions) with
the canonical `ReverseTangentCategory` instance `instReverseTangentCategory` (following
Cruttwell–Lemay, 2024). All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.FinHilbCat.dualBundle`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualMap`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualFun`: orthogonal dual display bundle and functor to
  dual differential bundles on `FinHilbCat.{u}`.
* `PaperLib.CategoryTheory.FinHilbCat.unitIso`,
  `PaperLib.CategoryTheory.FinHilbCat.counitIso`,
  `PaperLib.CategoryTheory.FinHilbCat.instReverseTangentCategory`: unit and counit natural
  isomorphisms and canonical reverse tangent category structure on `FinHilbCat.{u}`.

## Main results

* `PaperLib.CategoryTheory.FinHilbCat.dualBundle_base`,
  `PaperLib.CategoryTheory.FinHilbCat.dualBundle_total`,
  `PaperLib.CategoryTheory.FinHilbCat.dualBundle_proj`,
  `PaperLib.CategoryTheory.FinHilbCat.dualBundle_zero`: projection, zero-section, base, and total
  space identities for `dualBundle`.
* `PaperLib.CategoryTheory.FinHilbCat.hilbDualMap_baseMap`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualMap_back_f`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualMap_id`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualMap_comp`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualFun_obj`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualFun_map_baseMap`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualFun_map_back_f`,
  `PaperLib.CategoryTheory.FinHilbCat.hilbDualFun_comp_baseFunctor`:
  functoriality, explicit backward morphism formulas, and base-functor compatibility of
  `hilbDualFun`.
* `PaperLib.CategoryTheory.FinHilbCat.isIso_hilbDualFun_pullbackMap_back`,
  `PaperLib.CategoryTheory.FinHilbCat.dualBundle_dualBundle`: pullback invertibility and strict
  involutivity of `dualBundle`.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 10–92.
* G. S. H. Cruttwell and J.-S. P. Lemay, *Reverse Tangent Categories*, 32nd EACSL Annual
  Conference on Computer Science Logic (CSL 2024), LIPIcs, Vol. 288, pp. 21:1–21:21, 2024,
  doi:10.4230/LIPIcs.CSL.2024.21.
* Davide Barbarossa, *An excursion into Dialectica and Differentiation*, arXiv:2410.22494 (2024)
  (source licensed under CC BY 4.0).

## Tags

finite-dimensional Hilbert space, tangent category, reverse tangent category, display differential
bundle, dual bundle
-/

public section

universe u

open CategoryTheory
open CategoryTheory.Limits hiding comp_zero
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
  CategoryTheory.TangentCategory
open PaperLib.CategoryTheory.TangentCategory DisplayDifferentialBundle DualDifferentialBundle
open CategoryTheory.Category (assoc id_comp comp_id)
open CategoryTheory.Preadditive (add_comp sub_comp)
open CategoryTheory.DaggerCategory
open scoped CategoryTheory.DaggerCategory

namespace PaperLib.CategoryTheory

namespace FinHilbCat

local notation "FinHilbD" => IsTangentSubmersion.morphismProperty FinHilbCat
local notation "HDB" => DisplayDifferentialBundle FinHilbCat FinHilbD
local notation "HDDB" => DualDifferentialBundle FinHilbCat FinHilbD

section HEqHelpers

variable {A A' B B' A₁ A₂ B₁ B₂ C₁ C₂ : FinHilbCat.{u}}

private theorem db_ext {E F : HDB} {φ ψ : E ⟶ F} (h : φ.f = ψ.f) : φ = ψ :=
  DisplayDifferentialBundle.hom_ext h

private theorem dEqH (h : A = B) : (eqToHom h)† = eqToHom h.symm := by
  subst h; simp

private theorem eqH_of {hA : A' = A} {hB : B = B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (h : HEq f g) : eqToHom hA ≫ f ≫ eqToHom hB = g := by
  subst hA hB; simp [eq_of_heq h]

private theorem hNat (hA : A = A') (hB : B = B') {f : A ⟶ B} {g : A' ⟶ B'}
    (h : HEq f g) : f ≫ eqToHom hB = eqToHom hA ≫ g := by
  subst hA hB; simp [eq_of_heq h]

private theorem eqH (hA : A' = A) (hB : B = B') (f : A ⟶ B) :
    HEq (eqToHom hA ≫ f ≫ eqToHom hB) f := by
  subst hA hB; simp

private theorem eqHL (hA : A' = A) (f : A ⟶ B) : HEq (eqToHom hA ≫ f) f := by
  subst hA; simp

private theorem eqHR (hB : B = B') (f : A ⟶ B) : HEq (f ≫ eqToHom hB) f := by
  subst hB; simp

private theorem hcomp {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {g₁ : B₁ ⟶ C₁} {g₂ : B₂ ⟶ C₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hA : A₁ = A₂ := by rfl)
    (hB : B₁ = B₂ := by rfl) (hC : C₁ = C₂ := by rfl) :
    HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  subst hA hB hC; cases eq_of_heq hf; cases eq_of_heq hg; rfl

private theorem hadd {f₁ g₁ : A₁ ⟶ B₁} {f₂ g₂ : A₂ ⟶ B₂} (hf : HEq f₁ f₂)
    (hg : HEq g₁ g₂) (hA : A₁ = A₂ := by rfl) (hB : B₁ = B₂ := by rfl) :
    HEq (f₁ + g₁) (f₂ + g₂) := by
  subst hA hB; cases eq_of_heq hf; cases eq_of_heq hg; rfl

private theorem hsub {f₁ g₁ : A₁ ⟶ B₁} {f₂ g₂ : A₂ ⟶ B₂} (hf : HEq f₁ f₂)
    (hg : HEq g₁ g₂) (hA : A₁ = A₂ := by rfl) (hB : B₁ = B₂ := by rfl) :
    HEq (f₁ - g₁) (f₂ - g₂) := by
  subst hA hB; cases eq_of_heq hf; cases eq_of_heq hg; rfl

private theorem hdag {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} (h : HEq f₁ f₂)
    (hA : A₁ = A₂ := by rfl) (hB : B₁ = B₂ := by rfl) :
    HEq (f₁†) (f₂†) := by
  subst hA hB; cases eq_of_heq h; rfl

end HEqHelpers

/-! ### Duality Functor and Pullback Invertibility -/

/-- The Hilbert-space dual display differential bundle of `E`. -/
noncomputable abbrev dualBundle (E : HDB) : HDB where
  toLift :=
    { A := E.total
      a := lift (E.zero† ≫ E.proj†) (𝟙 _ - E.zero† ≫ E.proj†)
      coassoc := splitIdemp_coassoc _
        (by rw [assoc, ← assoc (E.proj†), ← dagger_comp, E.zero_proj, dagger_id, id_comp]) }
  base := E.base
  proj := E.zero†
  zero := E.proj†
  zero_proj := by rw [← dagger_comp, E.zero_proj, dagger_id]
  proj_zero := (lift_fst (E.zero† ≫ E.proj†) (𝟙 _ - E.zero† ≫ E.proj†)).symm
  isNonSingular := isNonSingular_lift_splitIdemp _
    (by rw [assoc, ← assoc (E.proj†), ← dagger_comp, E.zero_proj, dagger_id, id_comp])
  proj_mem := (IsTangentSubmersion.morphismProperty_iff _).mpr
    ((isTangentSubmersion_ofPreadditiveCartesian_iff (E.zero†)).mpr
      ⟨⟨E.proj†, by rw [← dagger_comp, E.zero_proj, dagger_id]⟩⟩)

/-- The base object of `dualBundle E` is `E.base`. -/
theorem dualBundle_base (E : HDB) : (dualBundle E).base = E.base := rfl

/-- The total object of `dualBundle E` is `E.total`. -/
theorem dualBundle_total (E : HDB) : (dualBundle E).total = E.total := rfl

/-- The projection of `dualBundle E` is `E.zero†`. -/
theorem dualBundle_proj (E : HDB) : (dualBundle E).proj = E.zero† := rfl

/-- The zero section of `dualBundle E` is `E.proj†`. -/
theorem dualBundle_zero (E : HDB) : (dualBundle E).zero = E.proj† := rfl

private theorem lift_comm_of_proj_zero_comm {E₁ E₂ : HDB} (g : E₁.total ⟶ E₂.total)
    (hg : (E₁.proj ≫ E₁.zero) ≫ g = g ≫ (E₂.proj ≫ E₂.zero)) :
    E₁.liftMap ≫ T.map g = g ≫ E₂.liftMap := by
  rw [liftMap_eq_ofPreadditiveCartesian E₁, liftMap_eq_ofPreadditiveCartesian E₂]
  change lift (E₁.proj ≫ E₁.zero) (𝟙 E₁.total - E₁.proj ≫ E₁.zero) ≫ (g ⊗ₘ g) =
    g ≫ lift (E₂.proj ≫ E₂.zero) (𝟙 E₂.total - E₂.proj ≫ E₂.zero)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [assoc, tensorHom_fst, lift_fst, lift_fst_assoc, hg]
  · simp only [assoc, tensorHom_snd, lift_snd, lift_snd_assoc, Preadditive.sub_comp,
      Preadditive.comp_sub, id_comp, comp_id, hg]

private theorem hilbDualMap_sub_zero {E F : HDB} (φ : E ⟶ F) :
    ((dualBundle F).zero ≫ φ.f†) ≫
      (𝟙 (dualBundle E).total - (dualBundle E).proj ≫ (dualBundle E).zero) = 0 := by
  change (F.proj† ≫ φ.f†) ≫ (𝟙 E.total - E.zero† ≫ E.proj†) = 0
  have h0 : (𝟙 E.total - E.proj ≫ E.zero) ≫ φ.f ≫ F.proj = 0 := by
    rw [φ.proj_comm, ← assoc, sub_comp, id_comp, assoc, E.zero_proj, comp_id, sub_self, zero_comp]
  simpa only [dagger_comp, dagger_sub, dagger_id, dagger_zero, assoc] using congrArg (·†) h0

/-- Action of `hilbDualFun` on display differential bundle morphisms via Hilbert-space adjoints. -/
@[expose] noncomputable def hilbDualMap {E F : HDB} (φ : E ⟶ F) :
    (⟨dualBundle E⟩ : HDDB) ⟶ ⟨dualBundle F⟩ :=
  let E' := dualBundle E
  let F' := dualBundle F
  let f := φ.baseHom
  let df := φ.f†
  let bt := F'.pbFst f ≫ E'.zero + (F'.pbSnd f ≫ df) ≫ (𝟙 E'.total - E'.proj ≫ E'.zero)
  have hproj : bt ≫ E'.proj = F'.pbFst f := by
    rw [add_comp, assoc, E'.zero_proj, comp_id, assoc, sub_comp, id_comp, assoc E'.proj,
      E'.zero_proj, comp_id, sub_self, comp_zero, add_zero]
  Hom.ofProjComm (E := ⟨E'⟩) (F := ⟨F'⟩) f bt hproj (by
    have hzero : F'.pullbackZero f ≫ bt = E'.zero := by
      rw [comp_add, ← assoc, F'.pullbackZero_fst, id_comp, ← assoc _ (F'.pbSnd f ≫ df),
        ← assoc _ (F'.pbSnd f), F'.pullbackZero_snd, assoc f F'.zero, assoc f (F'.zero ≫ df),
        hilbDualMap_sub_zero φ, comp_zero, add_zero]
    apply lift_comm_of_proj_zero_comm (E₁ := F'.pullback f) (E₂ := E') bt
    change (F'.pbFst f ≫ F'.pullbackZero f) ≫ bt = bt ≫ E'.proj ≫ E'.zero
    rw [assoc, hzero, ← assoc bt, hproj])

/-- The base morphism of `hilbDualMap φ` equals `φ.baseHom`. -/
@[simp] theorem hilbDualMap_baseMap {E F : HDB} (φ : E ⟶ F) :
    (hilbDualMap φ).baseMap = φ.baseHom := rfl

/-- Explicit formula for the backward total-space map `(hilbDualMap φ).back.f`. -/
theorem hilbDualMap_back_f {E F : HDB} (φ : E ⟶ F) :
    (hilbDualMap φ).back.f = (dualBundle F).pbFst φ.baseHom ≫ (dualBundle E).zero +
      ((dualBundle F).pbSnd φ.baseHom ≫ φ.f†) ≫
        (𝟙 (dualBundle E).total - (dualBundle E).proj ≫ (dualBundle E).zero) := by
  dsimp only [hilbDualMap]
  exact Hom.ofProjComm_back_f _ _ _ _

private theorem hilbDualMap_back_f_eq {E F : HDB} (φ : E ⟶ F)
    (dφ : (dualBundle F).total ⟶ (dualBundle E).total) (hd : dφ = φ.f†) :
    (hilbDualMap φ).back.f = (dualBundle F).pbFst (hilbDualMap φ).baseMap ≫ (dualBundle E).zero +
      ((dualBundle F).pbSnd (hilbDualMap φ).baseMap ≫ dφ) ≫
        (𝟙 (dualBundle E).total - (dualBundle E).proj ≫ (dualBundle E).zero) := by
  subst hd
  exact hilbDualMap_back_f φ

/-- `hilbDualMap` preserves identity bundle morphisms. -/
theorem hilbDualMap_id (E : HDB) : hilbDualMap (𝟙 E) = 𝟙 (⟨dualBundle E⟩ : HDDB) := by
  have hb : (hilbDualMap (𝟙 E)).baseMap = Hom.baseMap (𝟙 (⟨dualBundle E⟩ : HDDB)) := by
    simp [id_baseHom, id_baseMap]
  apply Hom.ext hb
  apply db_ext
  let E' := dualBundle E
  let f := (hilbDualMap (𝟙 E)).baseMap
  have hf : f = 𝟙 E'.base := id_baseHom E
  have hpb : E'.pbFst f = E'.pbSnd f ≫ E'.proj := by
    rw [← comp_id (E'.pbFst f), ← hf, (E'.isPullback_pb f).w]
  have hrhs : E'.pbFst f ≫ E'.zero + ((E'.pbSnd f ≫ (𝟙 E'.total)†) ≫
      (𝟙 E'.total - E'.proj ≫ E'.zero)) = (E'.pullbackMap f).f := by
    rw [hpb, dagger_id, comp_id, assoc, ← comp_add, add_sub_cancel, comp_id, pullbackMap_f]
  rw [comp_f, id_back]
  exact (congrArg ((eqToHom (pullback_eq hb).symm).f ≫ ·)
    ((hilbDualMap_back_f_eq (𝟙 E) _ rfl).trans hrhs)).trans (eqToHom_pullback_snd hf.symm _)

private theorem hilbDualMap_comp_aux {E F G : HDB} (φ : E ⟶ F) (ψ : F ⟶ G)
    (f₁₂ : (dualBundle E).base ⟶ (dualBundle G).base)
    (hf₁₂ : f₁₂ = (hilbDualMap φ).baseMap ≫ (hilbDualMap ψ).baseMap)
    (hp : (dualBundle G).pullback ((hilbDualMap φ).baseMap ≫ (hilbDualMap ψ).baseMap) =
      (dualBundle G).pullback f₁₂) :
    (eqToHom hp).f ≫ ((dualBundle G).pbFst f₁₂ ≫ (dualBundle E).zero +
      (((dualBundle G).pbSnd f₁₂ ≫ (ψ.f† ≫ φ.f†)) ≫
        (𝟙 (dualBundle E).total - (dualBundle E).proj ≫ (dualBundle E).zero))) =
      (compLift (E := ⟨dualBundle E⟩) (F := ⟨dualBundle F⟩) (G := ⟨dualBundle G⟩)
        (hilbDualMap φ).baseMap (hilbDualMap ψ).baseMap (hilbDualMap ψ).back
        (hilbDualMap ψ).back_baseHom).f ≫
        (hilbDualMap φ).back.f := by
  subst hf₁₂
  rw [eqToHom_refl, id_f]
  change 𝟙 ((dualBundle G).pbObj _) ≫ _ = _
  rw [id_comp]
  let E' := dualBundle E
  let F' := dualBundle F
  let G' := dualBundle G
  let f₁ := (hilbDualMap φ).baseMap
  let f₂ := (hilbDualMap ψ).baseMap
  let ψb := (hilbDualMap ψ).back
  let df : F'.total ⟶ E'.total := φ.f†
  let dg : G'.total ⟶ F'.total := ψ.f†
  let ME := 𝟙 E'.total - E'.proj ≫ E'.zero
  let cf : G'.pbObj (f₁ ≫ f₂) ⟶ F'.pbObj f₁ :=
    (compLift f₁ f₂ ψb (hilbDualMap ψ).back_baseHom).f
  let lf : G'.pbObj (f₁ ≫ f₂) ⟶ G'.pbObj f₂ := (liftPullback (E := G') f₁ f₂).f
  have hq0 : (𝟙 F'.total - F'.proj ≫ F'.zero) ≫ df ≫ ME = df ≫ ME := by
    have h0 : (𝟙 E.total - E.proj ≫ E.zero) ≫ φ.f ≫ F.proj ≫ F.zero = 0 := by
      rw [← φ.proj_zero_comm, ← assoc, sub_comp, id_comp, assoc, ← assoc E.zero, E.zero_proj,
        id_comp, sub_self, zero_comp]
    have h0' : (F'.proj ≫ F'.zero) ≫ df ≫ ME = 0 := by
      simpa only [dagger_comp, dagger_sub, dagger_id, dagger_zero, assoc] using congrArg (·†) h0
    rw [sub_comp, id_comp, h0', sub_zero]
  have hcfst : cf ≫ F'.pbFst f₁ = G'.pbFst (f₁ ≫ f₂) := by
    have h := compLift_f_fst (E := ⟨E'⟩) (F := ⟨F'⟩) (G := ⟨G'⟩) f₁ f₂ ψb
      (hilbDualMap ψ).back_baseHom
    rw [pullback_proj] at h
    exact h
  have hlsnd : lf ≫ G'.pbSnd f₂ = G'.pbSnd (f₁ ≫ f₂) := by
    have h := liftPullback_f_snd (E := G') f₁ f₂
    rw [pullbackMap_f] at h
    exact h
  have hcsnd' : cf ≫ F'.pbSnd f₁ = lf ≫ (G'.pbFst f₂ ≫ F'.zero +
      ((G'.pbSnd f₂ ≫ dg) ≫ (𝟙 F'.total - F'.proj ≫ F'.zero))) := by
    have h := compLift_f_snd f₁ f₂ ψb (hilbDualMap ψ).back_baseHom
    rw [pullbackMap_f] at h
    exact h.trans (congrArg (lf ≫ ·) (hilbDualMap_back_f_eq ψ dg rfl))
  have hstep1 : cf ≫ F'.pbSnd f₁ ≫ df ≫ ME = (G'.pbSnd (f₁ ≫ f₂) ≫ (dg ≫ df)) ≫ ME := by
    rw [← assoc cf, hcsnd', comp_add, add_comp, (by
      rw [assoc lf, assoc (G'.pbFst f₂), ← assoc F'.zero df ME, hilbDualMap_sub_zero φ,
        comp_zero, comp_zero] : (lf ≫ G'.pbFst f₂ ≫ F'.zero) ≫ df ≫ ME = 0),
      zero_add, ← assoc lf, ← assoc lf, hlsnd, assoc (G'.pbSnd (f₁ ≫ f₂) ≫ dg), hq0, assoc,
      ← assoc dg df ME, ← assoc (G'.pbSnd (f₁ ≫ f₂))]
  rw [hilbDualMap_back_f_eq φ df rfl]
  change _ = cf ≫ (F'.pbFst f₁ ≫ E'.zero + (F'.pbSnd f₁ ≫ df) ≫ ME)
  rw [comp_add, ← assoc cf, hcfst, assoc (F'.pbSnd f₁) df ME, hstep1]

/-- `hilbDualMap` preserves composition of display differential bundle morphisms. -/
theorem hilbDualMap_comp {E F G : HDB} (φ : E ⟶ F) (ψ : F ⟶ G) :
    hilbDualMap (φ ≫ ψ) = hilbDualMap φ ≫ hilbDualMap ψ := by
  have hb : (hilbDualMap (φ ≫ ψ)).baseMap = (hilbDualMap φ ≫ hilbDualMap ψ).baseMap := by
    simp [comp_baseHom, comp_baseMap]
  apply Hom.ext hb
  apply db_ext
  rw [comp_f, comp_back, comp_f]
  exact (congrArg ((eqToHom (pullback_eq hb).symm).f ≫ ·) (hilbDualMap_back_f_eq (φ ≫ ψ)
    (ψ.f† ≫ φ.f†) (dagger_comp φ.f ψ.f).symm)).trans
    (hilbDualMap_comp_aux φ ψ _ (hb.trans (comp_baseMap _ _)) _)

/-- The duality functor from display differential bundles to dual differential bundles. -/
@[expose] noncomputable def hilbDualFun : HDB ⥤ HDDB where
  obj E := ⟨dualBundle E⟩
  map := hilbDualMap
  map_id := hilbDualMap_id
  map_comp := hilbDualMap_comp

/-- Object action of `hilbDualFun` on display differential bundles. -/
@[simp] theorem hilbDualFun_obj (E : HDB) : hilbDualFun.obj E = ⟨dualBundle E⟩ := rfl

/-- Base-morphism action of `hilbDualFun` on display differential bundle morphisms. -/
@[simp] theorem hilbDualFun_map_baseMap {E F : HDB} (φ : E ⟶ F) :
    (hilbDualFun.map φ).baseMap = φ.baseHom := rfl

/-- Backward total-space map of `hilbDualFun.map φ`. -/
theorem hilbDualFun_map_back_f {E F : HDB} (φ : E ⟶ F) :
    (hilbDualFun.map φ).back.f = (dualBundle F).pbFst φ.baseHom ≫ E.proj† +
      ((dualBundle F).pbSnd φ.baseHom ≫ φ.f†) ≫ (𝟙 E.total - E.zero† ≫ E.proj†) :=
  hilbDualMap_back_f φ

/-- `hilbDualFun` commutes strictly with the base forgetful functors. -/
theorem hilbDualFun_comp_baseFunctor :
    hilbDualFun ⋙ DualDifferentialBundle.baseFunctor FinHilbCat.{u} FinHilbD =
      DisplayDifferentialBundle.baseFunctor FinHilbCat.{u} FinHilbD :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ φ ↦ by
    rw [CategoryTheory.Functor.comp_map, DualDifferentialBundle.baseFunctor_map,
      hilbDualFun_map_baseMap, DisplayDifferentialBundle.baseFunctor_map]
    change φ.baseHom = eqToHom (rfl : _ = _) ≫ φ.baseHom ≫ eqToHom (rfl : _ = _)
    simp only [eqToHom_refl, id_comp, comp_id]

section PullbackInvertibility

private noncomputable def localPullbackCone {X Y Z : FinHilbCat.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) : PullbackCone f g :=
  PullbackCone.mk (pullbackFst f g) (pullbackSnd f g) (pullback_comm f g)

private noncomputable def localIsLimitPullbackCone {X Y Z : FinHilbCat.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) : IsLimit (localPullbackCone f g) :=
  PullbackCone.IsLimit.mk (pullback_comm f g)
    (fun s ↦ ofCLM ((pairCLM s.fst.hom s.snd.hom).codRestrict (pullbackSubmodule f g) fun w ↦
      congrArg (fun k : s.pt ⟶ Z ↦ k.hom w) s.condition))
    (fun _ ↦ hom_ext_apply fun _ ↦ rfl) (fun _ ↦ hom_ext_apply fun _ ↦ rfl)
    fun _ _ h1 h2 ↦ hom_ext_apply fun w ↦ Subtype.ext ((WithLp.equiv 2 (X × Y)).injective
      (Prod.ext (congrArg (fun k : _ ↦ k.hom w) h1) (congrArg (fun k : _ ↦ k.hom w) h2)))

variable (E : HDB) {A : FinHilbCat.{u}} (f : A ⟶ E.base)

private noncomputable def cpZero : A ⟶ pullbackObj f E.proj :=
  (localIsLimitPullbackCone f E.proj).lift
    (PullbackCone.mk (𝟙 A) (f ≫ E.zero) (by simp [E.zero_proj]))

private theorem cpZero_fst : cpZero E f ≫ pullbackFst f E.proj = 𝟙 A :=
  (localIsLimitPullbackCone f E.proj).fac _ .left

private theorem cpZero_snd : cpZero E f ≫ pullbackSnd f E.proj = f ≫ E.zero :=
  (localIsLimitPullbackCone f E.proj).fac _ .right

private theorem cpIdemp : (pullbackFst f E.proj ≫ cpZero E f) ≫
    (pullbackFst f E.proj ≫ cpZero E f) = pullbackFst f E.proj ≫ cpZero E f := by
  rw [assoc, ← assoc (cpZero E f), cpZero_fst, id_comp]

private noncomputable def cpB : HDB where
  toLift := ⟨pullbackObj f E.proj, lift (pullbackFst f E.proj ≫ cpZero E f)
    (𝟙 _ - pullbackFst f E.proj ≫ cpZero E f), splitIdemp_coassoc _ (cpIdemp E f)⟩
  base := A
  proj := pullbackFst f E.proj
  zero := cpZero E f
  zero_proj := cpZero_fst E f
  proj_zero := (lift_fst (pullbackFst f E.proj ≫ cpZero E f)
    (𝟙 _ - pullbackFst f E.proj ≫ cpZero E f)).symm
  isNonSingular := isNonSingular_lift_splitIdemp _ (cpIdemp E f)
  proj_mem := (IsTangentSubmersion.morphismProperty_iff _).mpr
    ((isTangentSubmersion_ofPreadditiveCartesian_iff (pullbackFst f E.proj)).mpr
      ⟨⟨cpZero E f, cpZero_fst E f⟩⟩)

private noncomputable def cpMap : cpB E f ⟶ E := ⟨pullbackSnd f E.proj,
  lift_comm_of_proj_zero_comm (E₁ := cpB E f) (E₂ := E) _ (by
    change (pullbackFst f E.proj ≫ cpZero E f) ≫ pullbackSnd f E.proj =
      pullbackSnd f E.proj ≫ E.proj ≫ E.zero
    rw [assoc, cpZero_snd, ← assoc (pullbackSnd f E.proj), ← pullback_comm, assoc])⟩

private theorem cpMap_baseHom : (cpMap E f).baseHom = f := by
  change cpZero E f ≫ pullbackSnd f E.proj ≫ E.proj = f
  rw [← assoc, cpZero_snd, assoc, E.zero_proj, comp_id]

private theorem isIso_hilbDualFun_canonPullbackMap_back :
    IsIso (hilbDualFun.map (cpMap E f)).back := by
  let P := pullbackObj f E.proj
  let p1 := pullbackFst f E.proj
  let p2 := pullbackSnd f E.proj
  let z0 := cpZero E f
  let p := cpMap E f
  let C := localIsLimitPullbackCone f E.proj
  have hzf := cpZero_fst E f
  have hzs := cpZero_snd E f
  have hpc := pullback_comm f E.proj
  let f' : A ⟶ (dualBundle E).base := p.baseHom
  let fE : A ⟶ E.base := p.baseHom
  have hfE : fE = f := cpMap_baseHom E f
  let u := z0†
  let dz := E.zero†
  let dp := E.proj†
  let d1 := p1†
  let d2 := p2†
  let v := p2 + (u ≫ fE - p2 ≫ dz) ≫ dp
  have hw : u ≫ f' = (v : P ⟶ (dualBundle E).total) ≫ (dualBundle E).proj := by
    change u ≫ fE = v ≫ dz
    rw [add_comp, assoc, ← dagger_comp, E.zero_proj, dagger_id, comp_id, add_sub_cancel]
  let invB := (dualBundle E).pbLift f' u v hw
  let bFst := (dualBundle E).pbFst f'
  let bSndE : (dualBundle E).pbObj f' ⟶ E.total := (dualBundle E).pbSnd f'
  have hinv_fst := (dualBundle E).pbLift_fst f' u v hw
  have hinv_sndE := (dualBundle E).pbLift_snd f' u v hw
  let j : E.total ⟶ P := C.lift (PullbackCone.mk 0 (𝟙 E.total - E.proj ≫ E.zero)
    (by rw [zero_comp, sub_comp, id_comp, assoc, E.zero_proj, comp_id, sub_self]))
  have hj_fst : j ≫ p1 = 0 := C.fac _ .left
  have hj_snd : j ≫ p2 = 𝟙 E.total - E.proj ≫ E.zero := C.fac _ .right
  have hfj : d1 ≫ j† = 0 := by rw [← dagger_comp, hj_fst, dagger_zero]
  have hsj_j : d2 ≫ j† = 𝟙 E.total - dz ≫ dp := by
    rw [← dagger_comp, hj_snd, dagger_sub, dagger_id, dagger_comp]
  have hj_dag : j† = p2 ≫ (𝟙 E.total - dz ≫ dp) := by
    rw [← id_comp (j†), ← pullback_fst_snd_dagger_sum f E.proj, add_comp, assoc, hfj,
      comp_zero, zero_add, assoc, hsj_j]
  have hsj_dag : j† ≫ d2 = 𝟙 P - u ≫ d1 := by
    have hpj : p2 ≫ j = 𝟙 P - p1 ≫ z0 := PullbackCone.IsLimit.hom_ext C
      (by change (p2 ≫ j) ≫ p1 = (𝟙 P - p1 ≫ z0) ≫ p1
          rw [assoc, hj_fst, comp_zero, sub_comp, id_comp, assoc, hzf, comp_id, sub_self])
      (by change (p2 ≫ j) ≫ p2 = (𝟙 P - p1 ≫ z0) ≫ p2
          rw [assoc, hj_snd, Preadditive.comp_sub, comp_id, sub_comp, id_comp, assoc, hzs,
            ← assoc, ← hpc, assoc])
    have hd := congrArg (·†) hpj
    dsimp only [P] at hd
    rwa [dagger_comp, dagger_sub, dagger_id, dagger_comp] at hd
  let Q := 𝟙 P - u ≫ d1
  let b : (dualBundle E).pbObj f' ⟶ P := (hilbDualFun.map p).back.f
  have hb_eq : b = bFst ≫ d1 + (bSndE ≫ d2) ≫ Q := hilbDualMap_back_f p
  have hfu : d1 ≫ u = 𝟙 A := by rw [← dagger_comp, hzf, dagger_id]
  have hbu : b ≫ u = bFst := by
    rw [hb_eq, add_comp, assoc, hfu, comp_id, assoc,
      (by rw [sub_comp, id_comp, assoc, hfu, comp_id, sub_self] : Q ≫ u = 0), comp_zero, add_zero]
  have hv_eq : v = j† + u ≫ fE ≫ dp := by
    dsimp [v]
    rw [hj_dag, Preadditive.comp_sub, comp_id, sub_comp, assoc, assoc]
    abel
  have hbv : b ≫ v = bSndE := by
    have hbj : b ≫ j† = bSndE ≫ (𝟙 E.total - dz ≫ dp) := by
      rw [hb_eq, add_comp, assoc, hfj, comp_zero, zero_add, assoc, sub_comp, id_comp, assoc u,
        hfj, comp_zero, sub_zero, assoc, hsj_j]
    rw [hv_eq, comp_add, hbj, ← assoc b, hbu, ← assoc _ fE, ((dualBundle E).isPullback_pb f').w,
      assoc, Preadditive.comp_sub, comp_id, sub_add_cancel]
  have h_hom_inv : b ≫ invB = 𝟙 ((dualBundle E).pbObj f') := (dualBundle E).pbHom_ext f'
    (by change (b ≫ invB) ≫ bFst = 𝟙 _ ≫ bFst; rw [assoc, hinv_fst, hbu, id_comp])
    (by change (b ≫ invB) ≫ bSndE = 𝟙 _ ≫ bSndE; rw [assoc, hinv_sndE, hbv, id_comp])
  have h_inv_hom : invB ≫ b = 𝟙 P := by
    have hps : dp ≫ d2 = fE† ≫ d1 := by
      rw [← dagger_comp, ← (by rw [hfE, hpc] : p1 ≫ fE = p2 ≫ E.proj), dagger_comp]
    have h3 : (u ≫ fE ≫ dp) ≫ d2 ≫ Q = 0 := by
      simp only [assoc]
      rw [← assoc dp, hps]
      simp only [assoc,
        (by rw [Preadditive.comp_sub, comp_id, ← assoc, hfu, id_comp, sub_self] : d1 ≫ Q = 0),
        comp_zero]
    rw [hb_eq, comp_add, ← assoc invB, hinv_fst, ← assoc invB, ← assoc invB, hinv_sndE, hv_eq,
      add_comp, add_comp, assoc, assoc, h3, add_zero, ← assoc (j†), hsj_dag,
      (by rw [Preadditive.comp_sub, comp_id, sub_comp, id_comp, assoc, ← assoc d1 u, hfu,
            id_comp]; abel : Q ≫ Q = Q),
      add_sub_cancel]
  have _ : IsIso ((totalFunctor FinHilbCat FinHilbD).map (hilbDualFun.map p).back) :=
    ⟨⟨invB, h_hom_inv, h_inv_hom⟩⟩
  exact isIso_of_reflects_iso (hilbDualFun.map p).back (totalFunctor FinHilbCat FinHilbD)

end PullbackInvertibility

/-- The backward map of `hilbDualFun.map (E.pullbackMap f)` is an isomorphism. -/
theorem isIso_hilbDualFun_pullbackMap_back (E : HDB) {A : FinHilbCat.{u}} (f : A ⟶ E.base) :
    IsIso (hilbDualFun.map (E.pullbackMap f)).back := by
  have _ := isIso_hilbDualFun_canonPullbackMap_back E f
  let P := pullbackObj f E.proj
  let p1 := pullbackFst f E.proj
  let p2 := pullbackSnd f E.proj
  let z0 := cpZero E f
  let C := localIsLimitPullbackCone f E.proj
  have hzf : z0 ≫ p1 = 𝟙 A := cpZero_fst E f
  have hzs : z0 ≫ p2 = f ≫ E.zero := cpZero_snd E f
  let eHomF : E.pbObj f ⟶ P :=
    C.lift (PullbackCone.mk (E.pbFst f) (E.pbSnd f) (E.isPullback_pb f).w)
  let eInvF : P ⟶ E.pbObj f := E.pbLift f p1 p2 (pullback_comm f E.proj)
  have hhf : eHomF ≫ p1 = E.pbFst f := C.fac _ .left
  have hhs : eHomF ≫ p2 = E.pbSnd f := C.fac _ .right
  have hif : eInvF ≫ E.pbFst f = p1 := E.pbLift_fst f p1 p2 (pullback_comm f E.proj)
  have his : eInvF ≫ E.pbSnd f = p2 := E.pbLift_snd f p1 p2 (pullback_comm f E.proj)
  let eHom : E.pullback f ⟶ cpB E f := ⟨eHomF, lift_comm_of_proj_zero_comm _ (by
    rw [pullback_proj, pullback_zero]
    exact PullbackCone.IsLimit.hom_ext C
      (by change (E.pbFst f ≫ E.pullbackZero f ≫ eHomF) ≫ p1 = eHomF ≫ (p1 ≫ z0) ≫ p1
          simp only [assoc, hzf, comp_id]; rw [hhf, E.pullbackZero_fst, comp_id])
      (by change (E.pbFst f ≫ E.pullbackZero f ≫ eHomF) ≫ p2 = eHomF ≫ (p1 ≫ z0) ≫ p2
          simp only [assoc, hzs]; rw [hhs, E.pullbackZero_snd, ← assoc eHomF, hhf]))⟩
  let eInv : cpB E f ⟶ E.pullback f := ⟨eInvF, lift_comm_of_proj_zero_comm _ (by
    rw [pullback_proj, pullback_zero]
    exact E.pbHom_ext f
      (by change (p1 ≫ z0 ≫ eInvF) ≫ E.pbFst f =
            eInvF ≫ (E.pbFst f ≫ E.pullbackZero f) ≫ E.pbFst f
          simp only [assoc, hif, hzf, E.pullbackZero_fst, comp_id])
      (by change (p1 ≫ z0 ≫ eInvF) ≫ E.pbSnd f =
            eInvF ≫ (E.pbFst f ≫ E.pullbackZero f) ≫ E.pbSnd f
          simp only [assoc, his, hzs, E.pullbackZero_snd]; rw [← assoc eInvF, hif]))⟩
  have _ : IsIso eHom := ⟨⟨eInv, db_ext (E.pbHom_ext f
      (by change (eHomF ≫ eInvF) ≫ E.pbFst f = 𝟙 _ ≫ E.pbFst f; rw [assoc, hif, hhf, id_comp])
      (by change (eHomF ≫ eInvF) ≫ E.pbSnd f = 𝟙 _ ≫ E.pbSnd f; rw [assoc, his, hhs, id_comp])),
    db_ext (PullbackCone.IsLimit.hom_ext C
      (by change (eInvF ≫ eHomF) ≫ p1 = 𝟙 _ ≫ p1; rw [assoc, hhf, hif, id_comp])
      (by change (eInvF ≫ eHomF) ≫ p2 = 𝟙 _ ≫ p2; rw [assoc, hhs, his, id_comp]))⟩⟩
  rw [← (db_ext (by rw [comp_f, pullbackMap_f]; exact hhs) :
    eHom ≫ cpMap E f = E.pullbackMap f), hilbDualFun.map_comp, comp_back]
  have _ := CategoryTheory.Functor.map_isIso hilbDualFun eHom
  have _ := isIso_back_of_isIso (hilbDualFun.map eHom)
  have _ := isIso_compLift_of_isIso (hilbDualFun.map eHom).baseMap _ _
    (hilbDualFun.map (cpMap E f)).back_baseHom
  exact IsIso.comp_isIso

/-! ### Reverse Tangent Structure on `FinHilbCat` -/

local notation "HDOp" => DualDifferentialBundle.dualFunOp hilbDualFun
  hilbDualFun_comp_baseFunctor isIso_hilbDualFun_pullbackMap_back

private theorem lift_ext_heq {L₁ L₂ : Lift FinHilbCat.{u}} (hA : L₁.A = L₂.A)
    (ha : HEq L₁.a L₂.a) : L₁ = L₂ := by
  rcases L₁ with ⟨_, _, _⟩; rcases L₂ with ⟨_, _, _⟩; cases hA; cases ha; rfl

private theorem hd2 {A B : FinHilbCat.{u}} (f : A ⟶ B) :
    HEq ((f†)†) f := heq_of_eq (dagger_dagger f)

private theorem hdz (E : HDB) :
    HEq (((hilbDualFun.obj E).toBundle.zero)†) E.proj := heq_of_eq (dagger_dagger E.proj)

private theorem hdp (E : HDB) :
    HEq (((hilbDualFun.obj E).toBundle.proj)†) E.zero := heq_of_eq (dagger_dagger E.zero)

private theorem hdProjDual {E F : HDB} (h : E = dualBundle F) :
    HEq (E.proj†) F.zero := by
  subst h; exact heq_of_eq (dagger_dagger F.zero)

private theorem pbMapF_eqH (B : HDB) {A : FinHilbCat.{u}} (f : A ⟶ B.base) :
    (B.pullbackMap f).f = eqToHom (pullback_total B f) ≫ B.pbSnd f :=
  (eqH_of (hB := rfl) (heq_of_eq (pullbackMap_f B f).symm)).symm

/-- `dualBundle` is strictly involutive on display differential bundles in `FinHilbCat`. -/
theorem dualBundle_dualBundle (E : HDB) : dualBundle (dualBundle E) = E := by
  refine DisplayDifferentialBundle.ext (lift_ext_heq rfl (heq_of_eq ?_)) rfl
    (heq_of_eq (by simp)) (heq_of_eq (by simp))
  simpa only [dualBundle, dagger_dagger] using (liftMap_eq_ofPreadditiveCartesian E).symm

private theorem dmBack_of_baseEq {E' F' : HDB} (hb : E'.base = F'.base) (u : E' ⟶ F')
    (hu : u.baseHom = eqToHom hb) :
    (hilbDualFun.map u).back.f = (dualBundle F').pbSnd u.baseHom ≫ u.f† := by
  let E'' := dualBundle E'
  let F'' := dualBundle F'
  let f := (hilbDualMap u).baseMap
  let du : F''.total ⟶ E''.total := u.f†
  have hu' : f = eqToHom (hb : E''.base = F''.base) := (hilbDualMap_baseMap u).trans hu
  have hpb : F''.pbFst f = F''.pbSnd f ≫ F''.proj ≫ eqToHom hb.symm := by
    have h : F''.pbFst f ≫ eqToHom hb = F''.pbSnd f ≫ F''.proj := by
      rw [← hu']; exact (F''.isPullback_pb f).w
    have h' := congrArg (· ≫ eqToHom hb.symm) h
    rwa [assoc, eqToHom_trans, eqToHom_refl, comp_id, assoc] at h'
  have hz : F''.proj ≫ eqToHom hb.symm = du ≫ E''.proj := by
    have h0 : eqToHom hb ≫ F'.zero = E'.zero ≫ u.f := by
      rw [← hu]; exact u.zero_comm.symm
    have hd := congrArg (·†) h0
    dsimp only [F'', E'', du] at hd ⊢
    rwa [dagger_comp, dagger_comp, dEqH] at hd
  change (hilbDualMap u).back.f = F''.pbSnd f ≫ du
  rw [hilbDualMap_back_f_eq u du rfl, hpb, assoc _ _ E''.zero, hz, assoc, assoc, ← assoc du,
    ← comp_add, Preadditive.comp_sub, comp_id, assoc du, add_sub_cancel]

private theorem dmBack_heq {E₀ F₀ E₁ F₁ : HDB} (hE : dualBundle E₀ = E₁)
    (hF : dualBundle F₀ = F₁) (φ : E₀ ⟶ F₀) (g : E₁.base ⟶ F₁.base) (hg : HEq φ.baseHom g)
    (dφ : F₁.total ⟶ E₁.total) (hd : HEq (φ.f†) dφ) :
    HEq (hilbDualFun.map φ).back.f
      (F₁.pbFst g ≫ E₁.zero + (F₁.pbSnd g ≫ dφ) ≫ (𝟙 E₁.total - E₁.proj ≫ E₁.zero)) := by
  subst hE hF; cases eq_of_heq hg; cases eq_of_heq hd; exact heq_of_eq (hilbDualMap_back_f φ)

private theorem conjPb (B : HDB) {A : FinHilbCat.{u}} (f : A ⟶ B.base) :
    let B' := (hilbDualFun.obj B).toBundle
    let f' := (hilbDualFun.map (B.pullbackMap f)).baseMap
    eqToHom (pullback_total B' f').symm ≫ (hilbDualFun.map (B.pullbackMap f)).back.f =
      B'.pbFst f' ≫ (B.pbFst f)† + (B'.pbSnd f' ≫ (B.pbSnd f)†) ≫
        (𝟙 (B.pbObj f) - (B.pullbackZero f)† ≫ (B.pbFst f)†) := by
  intro B' f'
  refine eqH_of (hB := rfl) ((dmBack_heq (rfl : dualBundle (B.pullback f) = _)
    (congrArg DualDifferentialBundle.toBundle (hilbDualFun_obj B)) (B.pullbackMap f) f'
    (heq_of_eq (hilbDualFun_map_baseMap _).symm) ((B.pbSnd f)†)
    (hdag (heq_of_eq (pullbackMap_f B f)))).trans (hadd (hcomp HEq.rfl
    (hdag (heq_of_eq (pullback_proj B f)))) (hcomp (hcomp HEq.rfl HEq.rfl) (hsub HEq.rfl
    (hcomp (hdag (heq_of_eq (pullback_zero B f))) (hdag (heq_of_eq (pullback_proj B f))))))))

private theorem conjPbD (B : HDB) {A : FinHilbCat.{u}} (f : A ⟶ B.base) :
    let B' := (hilbDualFun.obj B).toBundle
    let f' := (hilbDualFun.map (B.pullbackMap f)).baseMap
    (eqToHom (pullback_total B' f').symm ≫ (hilbDualFun.map (B.pullbackMap f)).back.f)† =
      B.pbFst f ≫ (B'.pbFst f')† +
        (𝟙 (B.pbObj f) - B.pbFst f ≫ B.pullbackZero f) ≫ B.pbSnd f ≫ (B'.pbSnd f')† := by
  intro B' f'
  let df := B'.pbFst f'
  let ds := B'.pbSnd f'
  have h1 := (heq_of_eq (dagger_comp df ((B.pbFst f)†))).trans (hcomp (hd2 _) HEq.rfl)
  have h2 : HEq (((ds ≫ (B.pbSnd f)†) ≫ (𝟙 (B.pbObj f) -
      (B.pullbackZero f)† ≫ (B.pbFst f)†))†)
      ((𝟙 (B.pbObj f) - B.pbFst f ≫ B.pullbackZero f) ≫ B.pbSnd f ≫ ds†) :=
    (heq_of_eq (dagger_comp _ _)).trans (hcomp ((heq_of_eq (dagger_sub _ _)).trans
      (hsub (heq_of_eq (dagger_id (B.pbObj f))) ((heq_of_eq (dagger_comp _ _)).trans
        (hcomp (hd2 _) (hd2 _))))) ((heq_of_eq (dagger_comp _ _)).trans (hcomp (hd2 _) HEq.rfl)))
  exact eq_of_heq ((heq_of_eq (congrArg (·†) (conjPb B f))).trans
    ((heq_of_eq (dagger_add _ _)).trans (hadd h1 h2)))

private theorem eqToHom_f {E₁ E₂ : HDB} (h : E₁ = E₂) :
    (eqToHom h).f = eqToHom (congrArg WeakComonad.Coalgebra.A (congrArg
      PreDifferentialBundle.toLift (congrArg DisplayDifferentialBundle.toPreDifferentialBundle
        h))) := by
  subst h; simp

private theorem dOp_dFun_obj (E : HDB) : (hilbDualFun ⋙ HDOp).obj E = E := by
  rw [CategoryTheory.Functor.comp_obj, DualDifferentialBundle.dualFunOp_obj, hilbDualFun_obj,
    hilbDualFun_obj]
  exact dualBundle_dualBundle E

private theorem dOp_tot (X : HDDB) : ((HDOp).obj X).total = X.total := by
  rw [DualDifferentialBundle.dualFunOp_obj, hilbDualFun_obj, dualBundle_total]

private noncomputable def dOpDag {X Y : HDDB} (α : X ⟶ Y) :
    X.toBundle.total ⟶ (hilbDualFun.obj (Y.toBundle.pullback α.baseMap)).toBundle.total :=
  α.back.f†

private theorem dOpMap_f {X Y : HDDB} (α : X ⟶ Y) :
    let bp := (hilbDualFun.map (Y.toBundle.pullbackMap α.baseMap)).back
    let _ : IsIso bp := isIso_hilbDualFun_pullbackMap_back Y.toBundle α.baseMap
    eqToHom (dOp_tot X).symm ≫ ((HDOp).map α).f ≫ eqToHom (dOp_tot Y) = dOpDag α ≫ (inv bp).f ≫
      ((hilbDualFun.obj Y.toBundle).toBundle.pullbackMap
        (hilbDualFun.map (Y.toBundle.pullbackMap α.baseMap)).baseMap).f := by
  intro bp _
  let X' := (hilbDualFun.obj X.toBundle).toBundle
  let f := (hilbDualFun.map α.back).baseMap
  have _ : IsIso f :=
    DualDifferentialBundle.isIso_dualBack_baseMap hilbDualFun hilbDualFun_comp_baseFunctor α
  have _ : IsIso (X'.pullbackMap f) := DisplayDifferentialBundle.instIsIsoPullbackMap X' f
  have _ : IsIso (X'.pullbackMap f).f :=
    (DisplayDifferentialBundle.totalFunctor FinHilbCat FinHilbD).map_isIso (X'.pullbackMap f)
  have hb0 : (hilbDualFun.map α.back).back.f = (X'.pullbackMap f).f ≫ dOpDag α :=
    (dmBack_of_baseEq (pullback_base Y.toBundle α.baseMap) α.back
      (by rw [α.back_baseHom]; exact (eqToHom_refl X.base rfl).symm)).trans
      (eq_of_heq (hcomp (heq_of_eq (pullbackMap_f X' f).symm) HEq.rfl))
  have hpf := congrArg PreDifferentialBundle.Hom.f
    (DualDifferentialBundle.pullbackMap_comp_dualFunOp_map hilbDualFun hilbDualFun_comp_baseFunctor
      isIso_hilbDualFun_pullbackMap_back α)
  have h_eq : (X'.pullbackMap f).f ≫ eqToHom (dOp_tot X).symm ≫ ((HDOp).map α).f ≫
      eqToHom (dOp_tot Y) = (X'.pullbackMap f).f ≫ dOpDag α ≫ (inv bp).f ≫
        ((hilbDualFun.obj Y.toBundle).toBundle.pullbackMap
          (hilbDualFun.map (Y.toBundle.pullbackMap α.baseMap)).baseMap).f := by
    have hr : (hilbDualFun.map α.back).back.f ≫ (inv bp).f ≫
        ((hilbDualFun.obj Y.toBundle).toBundle.pullbackMap
          (hilbDualFun.map (Y.toBundle.pullbackMap α.baseMap)).baseMap).f =
        (X'.pullbackMap f).f ≫ dOpDag α ≫ (inv bp).f ≫
          ((hilbDualFun.obj Y.toBundle).toBundle.pullbackMap
            (hilbDualFun.map (Y.toBundle.pullbackMap α.baseMap)).baseMap).f :=
      (congrArg (· ≫ _) hb0).trans (assoc _ _ _)
    have hl : HEq ((X'.pullbackMap f).f ≫ eqToHom (dOp_tot X).symm ≫ ((HDOp).map α).f ≫
        eqToHom (dOp_tot Y))
        ((X'.pullbackMap f).f ≫ ((HDOp).map α).f) :=
      hcomp HEq.rfl (eqH (dOp_tot X).symm (dOp_tot Y) ((HDOp).map α).f)
        rfl (dOp_tot X).symm (dOp_tot Y).symm
    exact eq_of_heq ((hl.trans (heq_of_eq hpf)).trans (heq_of_eq hr))
  exact (cancel_epi (X'.pullbackMap f).f).mp h_eq

private theorem unitDagBack {E F : HDB} (φ : E ⟶ F) :
    let F' := (hilbDualFun.obj F).toBundle
    let f := (hilbDualFun.map φ).baseMap
    dOpDag (hilbDualFun.map φ) = E.proj ≫ (F'.pbFst f)† +
      (𝟙 E.total - E.proj ≫ E.zero) ≫ φ.f ≫ (F'.pbSnd f)† := by
  intro F' f
  apply eq_of_heq
  let E' := (hilbDualFun.obj E).toBundle
  have hd0 : (F'.pbFst f ≫ E'.zero + (F'.pbSnd f ≫ (φ.f† : F'.total ⟶ E'.total)) ≫
      (𝟙 E'.total - E'.proj ≫ E'.zero))† = (E'.zero)† ≫ (F'.pbFst f)† + (𝟙 E'.total -
      (E'.zero)† ≫ (E'.proj)†) ≫ (φ.f† : F'.total ⟶ E'.total)† ≫ (F'.pbSnd f)† := by
    simp only [dagger_add, dagger_comp, dagger_sub, dagger_id, assoc]
  exact (hdag (dmBack_heq (rfl : dualBundle E = E') (rfl : dualBundle F = F') φ f HEq.rfl
    (φ.f†) HEq.rfl)).trans ((heq_of_eq hd0).trans (hadd (hcomp (hdz E) HEq.rfl)
    (hcomp (hsub HEq.rfl (hcomp (hdz E) (hdp E))) (hcomp (hd2 φ.f) HEq.rfl))))

private theorem unitProjCancel {E F : HDB} (φ : E ⟶ F) :
    let F' := (hilbDualFun.obj F).toBundle
    let f := (hilbDualFun.map φ).baseMap
    (φ.f ≫ (F'.pbSnd f)†) ≫ (𝟙 (F'.pbObj f) - (F'.pullbackZero f)† ≫ (F'.pbFst f)†) =
      (𝟙 E.total - E.proj ≫ E.zero) ≫ φ.f ≫ (F'.pbSnd f)† := by
  intro F' f
  let ds := (F'.pbSnd f)†
  let dz := (F'.pullbackZero f)†
  let df := (F'.pbFst f)†
  have hmid : (φ.f ≫ ds) ≫ dz ≫ df = (E.proj ≫ E.zero) ≫ φ.f ≫ ds := by
    apply eq_of_heq
    have hFT : F.total = F'.total := rfl
    let dsnd : F.total ⟶ F'.pbObj f := eqToHom hFT ≫ ds
    have hdsnd := eqHL hFT ds
    have h1 : HEq (dsnd ≫ dz) (F.proj ≫ φ.baseHom†) := (hcomp hdsnd HEq.rfl).trans
      ((heq_of_eq (by rw [← dagger_comp, F'.pullbackZero_snd, dagger_comp]; rfl)).trans
        (hcomp (hdz F) (hdag HEq.rfl)))
    have h2 : HEq (F.zero ≫ dsnd) (φ.baseHom† ≫ df) := by
      have hd := congrArg (·†) (F'.isPullback_pb f).w
      rw [dagger_comp, dagger_comp] at hd
      exact (hcomp (hdp F).symm hdsnd).trans
        ((heq_of_eq hd.symm).trans (hcomp (hdag HEq.rfl) HEq.rfl))
    have hL : HEq ((φ.f ≫ ds) ≫ dz ≫ df) (((φ.f ≫ F.proj) ≫ φ.baseHom†) ≫ df) :=
      ((hcomp (hcomp HEq.rfl hdsnd.symm) HEq.rfl).trans (heq_of_eq ((assoc φ.f dsnd _).trans
        ((congrArg (φ.f ≫ ·) (assoc dsnd _ _).symm).trans (assoc φ.f _ _).symm)))).trans
        ((hcomp (hcomp HEq.rfl h1) HEq.rfl).trans
          (heq_of_eq (congrArg (· ≫ df) (assoc φ.f F.proj _).symm)))
    have hR : HEq (((E.proj ≫ φ.baseHom) ≫ φ.baseHom†) ≫ df)
        ((E.proj ≫ E.zero) ≫ φ.f ≫ ds) := (heq_of_eq (assoc _ _ _)).trans
      ((hcomp HEq.rfl h2.symm).trans ((heq_of_eq (assoc _ _ _).symm).trans ((heq_of_eq (by
        rw [assoc E.proj φ.baseHom F.zero, ← φ.zero_comm, assoc, assoc, ← assoc E.proj E.zero]
        )).trans (hcomp HEq.rfl (hcomp HEq.rfl hdsnd)))))
    exact hL.trans ((heq_of_eq (by rw [φ.proj_comm])).trans hR)
  rw [Preadditive.comp_sub, comp_id, sub_comp, id_comp]
  exact congrArg ((φ.f ≫ ds) - ·) hmid

private theorem unitNat_hfin {E F : HDB} (φ : E ⟶ F) :
    let ψ := hilbDualFun.map φ
    let F' := (hilbDualFun.obj F).toBundle
    let F'' := (hilbDualFun.obj F').toBundle
    let f := ψ.baseMap
    let bq := (hilbDualFun.map (F'.pullbackMap f)).back
    let f' := (hilbDualFun.map (F'.pullbackMap f)).baseMap
    let _ : IsIso bq := isIso_hilbDualFun_pullbackMap_back F' f
    let ib := (inv bq).f ≫ eqToHom (pullback_total F'' f')
    HEq ((HDOp).map ψ).f (dOpDag ψ ≫ ib ≫ F''.pbSnd f') := by
  intro ψ F' F'' f bq f' _ ib
  refine ((eqH (dOp_tot (hilbDualFun.obj E)).symm (dOp_tot (hilbDualFun.obj F))
    ((HDOp).map ψ).f).symm.trans (heq_of_eq (dOpMap_f ψ))).trans (heq_of_eq ?_)
  rw [pbMapF_eqH F'' f', ← assoc (inv bq).f]

private theorem heq_proj_of_eq {A B : HDB} (h : A = B) : HEq A.proj B.proj := by
  subst h; rfl

private theorem unitNat_hb0 {E F : HDB} (φ : E ⟶ F) :
    E.base = (hilbDualFun.obj ((hilbDualFun.obj F).toBundle.pullback
      (hilbDualFun.map φ).baseMap)).base :=
  (Functor.congr_obj hilbDualFun_comp_baseFunctor E).symm.trans
    ((pullback_base (hilbDualFun.obj F).toBundle (hilbDualFun.map φ).baseMap).symm.trans
      (Functor.congr_obj hilbDualFun_comp_baseFunctor _).symm)

private theorem unitNat_htF (F : HDB) :
    F.total = (hilbDualFun.obj (hilbDualFun.obj F).toBundle).toBundle.total :=
  ((congrArg (fun X : HDDB ↦ X.toBundle.total) (hilbDualFun_obj (hilbDualFun.obj F).toBundle)).trans
    ((dualBundle_total _).trans
      ((congrArg (fun X : HDDB ↦ X.toBundle.total) (hilbDualFun_obj F)).trans
        (dualBundle_total F)))).symm

private theorem unitNat_hL'' {E F : HDB} (φ : E ⟶ F) :
    let ψ := hilbDualFun.map φ
    let F' := (hilbDualFun.obj F).toBundle
    let F'' := (hilbDualFun.obj F').toBundle
    let f := ψ.baseMap
    let f' := (hilbDualFun.map (F'.pullbackMap f)).baseMap
    (E.proj ≫ eqToHom (unitNat_hb0 φ)) ≫ f' =
      (φ.f ≫ eqToHom (unitNat_htF F)) ≫ F''.proj := by
  intro ψ F' F'' f f'
  have hb0 := unitNat_hb0 φ
  have htF := unitNat_htF F
  have hbF'' : F''.base = F.base :=
    (Functor.congr_obj hilbDualFun_comp_baseFunctor F').trans
      (Functor.congr_obj hilbDualFun_comp_baseFunctor F)
  have hf'_eq : f' = eqToHom (Functor.congr_obj hilbDualFun_comp_baseFunctor (F'.pullback f)) ≫
      (F'.pullbackMap f).baseHom ≫
      eqToHom (Functor.congr_obj hilbDualFun_comp_baseFunctor F').symm :=
    Functor.congr_hom hilbDualFun_comp_baseFunctor (F'.pullbackMap f)
  have hf_eq : f = eqToHom (Functor.congr_obj hilbDualFun_comp_baseFunctor E) ≫
      φ.baseHom ≫ eqToHom (Functor.congr_obj hilbDualFun_comp_baseFunctor F).symm :=
    Functor.congr_hom hilbDualFun_comp_baseFunctor φ
  have hf' : HEq f' φ.baseHom :=
    ((heq_of_eq hf'_eq).trans (eqH _ _ _)).trans
      ((heq_of_eq (pullbackMap_baseHom F' f)).trans
        ((heq_of_eq hf_eq).trans (eqH _ _ _)))
  have hF''p : HEq F''.proj F.proj :=
    heq_proj_of_eq ((congrArg (fun X : HDB ↦ (hilbDualFun.obj X).toBundle)
      (congrArg DualDifferentialBundle.toBundle (hilbDualFun_obj F))).trans
      (dualBundle_dualBundle F))
  exact eq_of_heq
    (((hcomp (eqHR hb0 E.proj) hf' rfl hb0.symm hbF'').trans
      (heq_of_eq φ.proj_comm.symm)).trans
      (hcomp (eqHR htF φ.f).symm hF''p.symm rfl htF hbF''.symm))

private noncomputable def unitNatL {E F : HDB} (φ : E ⟶ F) :
    E.total ⟶ (hilbDualFun.obj (hilbDualFun.obj F).toBundle).toBundle.pbObj
      (hilbDualFun.map
        ((hilbDualFun.obj F).toBundle.pullbackMap (hilbDualFun.map φ).baseMap)).baseMap :=
  ((hilbDualFun.obj (hilbDualFun.obj F).toBundle).toBundle).pbLift
    (hilbDualFun.map ((hilbDualFun.obj F).toBundle.pullbackMap (hilbDualFun.map φ).baseMap)).baseMap
    (E.proj ≫ eqToHom (unitNat_hb0 φ)) (φ.f ≫ eqToHom (unitNat_htF F)) (unitNat_hL'' φ)

private theorem unitNatL_fst {E F : HDB} (φ : E ⟶ F) :
    unitNatL φ ≫ ((hilbDualFun.obj (hilbDualFun.obj F).toBundle).toBundle).pbFst
      (hilbDualFun.map
        ((hilbDualFun.obj F).toBundle.pullbackMap (hilbDualFun.map φ).baseMap)).baseMap =
      E.proj ≫ eqToHom (unitNat_hb0 φ) :=
  ((hilbDualFun.obj (hilbDualFun.obj F).toBundle).toBundle).pbLift_fst _ _ _ (unitNat_hL'' φ)

private theorem unitNatL_snd {E F : HDB} (φ : E ⟶ F) :
    unitNatL φ ≫ ((hilbDualFun.obj (hilbDualFun.obj F).toBundle).toBundle).pbSnd
      (hilbDualFun.map
        ((hilbDualFun.obj F).toBundle.pullbackMap (hilbDualFun.map φ).baseMap)).baseMap =
      φ.f ≫ eqToHom (unitNat_htF F) :=
  ((hilbDualFun.obj (hilbDualFun.obj F).toBundle).toBundle).pbLift_snd _ _ _ (unitNat_hL'' φ)

private theorem unitNat_hLb0 {E F : HDB} (φ : E ⟶ F) :
    let ψ := hilbDualFun.map φ
    let F' := (hilbDualFun.obj F).toBundle
    let F'' := (hilbDualFun.obj F').toBundle
    let f := ψ.baseMap
    let pm := hilbDualFun.map (F'.pullbackMap f)
    let f' := pm.baseMap
    let b := eqToHom (pullback_total F'' f').symm ≫ pm.back.f
    unitNatL φ ≫ b = E.proj ≫ (F'.pbFst f)† +
      (𝟙 E.total - E.proj ≫ E.zero) ≫ φ.f ≫ (F'.pbSnd f)† := by
  intro ψ F' F'' f pm f' b
  let df := (F'.pbFst f)†
  let ds := (F'.pbSnd f)†
  have hf : (unitNatL φ ≫ F''.pbFst f') ≫ df = E.proj ≫ df :=
    eq_of_heq (hcomp ((heq_of_eq (unitNatL_fst φ)).trans (eqHR (unitNat_hb0 φ) E.proj))
      HEq.rfl rfl (unitNat_hb0 φ).symm rfl)
  have h2 : unitNatL φ ≫ (F''.pbSnd f' ≫ ds) ≫ (𝟙 (F'.pbObj f) - (F'.pullbackZero f)† ≫ df) =
      (𝟙 E.total - E.proj ≫ E.zero) ≫ φ.f ≫ ds :=
    (eq_of_heq (hcomp (hcomp ((heq_of_eq (unitNatL_snd φ)).trans (eqHR (unitNat_htF F) φ.f))
      HEq.rfl rfl (unitNat_htF F).symm rfl) HEq.rfl)).trans (unitProjCancel φ)
  exact (congrArg (unitNatL φ ≫ ·) (conjPb F' f)).trans ((Preadditive.comp_add _ _ _ _ _ _).trans
    (congrArg₂ (· + ·) ((assoc (unitNatL φ) _ _).symm.trans hf) h2))

private theorem unitNat_back_eq {E F : HDB} (φ : E ⟶ F) :
    let ψ := hilbDualFun.map φ
    let F' := (hilbDualFun.obj F).toBundle
    let F'' := (hilbDualFun.obj F').toBundle
    let f := ψ.baseMap
    let bq := (hilbDualFun.map (F'.pullbackMap f)).back
    let f' := (hilbDualFun.map (F'.pullbackMap f)).baseMap
    let _ : IsIso bq := isIso_hilbDualFun_pullbackMap_back F' f
    let ib := (inv bq).f ≫ eqToHom (pullback_total F'' f')
    HEq (dOpDag ψ ≫ ib ≫ F''.pbSnd f') φ.f := by
  intro ψ F' F'' f bq f' _ ib
  have htE : (hilbDualFun.obj E).toBundle.total = E.total :=
    (congrArg (fun X : HDDB ↦ X.toBundle.total) (hilbDualFun_obj E)).trans (dualBundle_total E)
  let hP2 := pullback_total F'' f'
  let b := eqToHom hP2.symm ≫ bq.f
  have hi : b ≫ ib = 𝟙 (F''.pbObj f') := by
    have hq := congrArg PreDifferentialBundle.Hom.f (IsIso.hom_inv_id bq)
    rw [comp_f, id_f] at hq
    simp only [b, ib, assoc]; rw [← assoc bq.f, hq, id_comp, eqToHom_trans, eqToHom_refl]
  have he1 : (unitNatL φ ≫ b) ≫ ib ≫ F''.pbSnd f' = φ.f ≫ eqToHom (unitNat_htF F) :=
    (assoc (unitNatL φ) b (ib ≫ F''.pbSnd f')).trans
      ((congrArg (unitNatL φ ≫ ·) ((assoc b ib (F''.pbSnd f')).symm.trans
        ((congrArg (· ≫ F''.pbSnd f') hi).trans (id_comp _)))).trans
        (unitNatL_snd φ))
  have hd : HEq (dOpDag ψ) (unitNatL φ ≫ b) :=
    heq_of_eq ((unitDagBack φ).trans (unitNat_hLb0 φ).symm)
  exact (hcomp hd HEq.rfl htE rfl rfl).trans ((heq_of_eq he1).trans (eqHR (unitNat_htF F) φ.f))

private theorem unitNat {E F : HDB} (φ : E ⟶ F) :
    φ ≫ eqToHom (dOp_dFun_obj F).symm =
      eqToHom (dOp_dFun_obj E).symm ≫ (HDOp).map (hilbDualFun.map φ) := by
  apply db_ext
  rw [comp_f, comp_f, eqToHom_f, eqToHom_f]
  exact hNat _ _ ((unitNat_back_eq φ).symm.trans (unitNat_hfin φ).symm)

/-- Unit natural isomorphism `𝟭 ≅ hilbDualFun ⋙ dualFunOp` for `FinHilbCat`. -/
noncomputable def unitIso : 𝟭 HDB ≅ hilbDualFun ⋙ HDOp :=
  NatIso.ofComponents (fun E ↦ eqToIso (dOp_dFun_obj E).symm) fun {_ _} φ ↦ by
    dsimp only [eqToIso.hom, CategoryTheory.Functor.id_map, CategoryTheory.Functor.id_obj]
    exact unitNat φ

private theorem dFun_dOp_obj (X : HDDB) : (HDOp ⋙ hilbDualFun).obj X = X := by
  rw [CategoryTheory.Functor.comp_obj, DualDifferentialBundle.dualFunOp_obj, hilbDualFun_obj,
    hilbDualFun_obj]
  exact congrArg DualDifferentialBundle.mk (dualBundle_dualBundle X.toBundle)

private theorem heq_dOp_proj (X : HDDB) : HEq (((HDOp).obj X).proj†) X.zero := by
  have h_op := DualDifferentialBundle.dualFunOp_obj hilbDualFun hilbDualFun_comp_baseFunctor
    isIso_hilbDualFun_pullbackMap_back
  exact hdProjDual ((h_op X).trans
    (congrArg DualDifferentialBundle.toBundle (hilbDualFun_obj X.toBundle)))

private theorem dual_nat_of_iso_eq {X₁ X₁' X₂ X₂' : HDDB} (h₁ : X₁ = X₁') (h₂ : X₂ = X₂')
    (φ : X₁ ⟶ X₂) (ψ : X₁' ⟶ X₂') (hbase : HEq φ.baseMap ψ.baseMap)
    (hback : ∀ (hp : X₂'.toBundle.pbObj ψ.baseMap = X₂.toBundle.pbObj φ.baseMap)
      (ht : X₁.toBundle.total = X₁'.toBundle.total),
      eqToHom hp ≫ φ.back.f ≫ eqToHom ht = ψ.back.f) :
    φ ≫ eqToHom h₂ = eqToHom h₁ ≫ ψ := by
  subst h₁ h₂
  simp only [eqToHom_refl, comp_id, id_comp]
  have hbase' : φ.baseMap = ψ.baseMap := eq_of_heq hbase
  apply DualDifferentialBundle.Hom.ext hbase'
  apply db_ext
  rw [comp_f, eqToHom_f]
  exact eq_of_heq ((eqH _ rfl φ.back.f).trans ((eqH _ _ φ.back.f).symm.trans
    (heq_of_eq (hback (congrArg (fun g ↦ X₂.toBundle.pbObj g) hbase'.symm) rfl))))

private theorem counitPi (B : HDB) {A : FinHilbCat.{u}} (f : A ⟶ B.base) :
    let Y' := (hilbDualFun.obj B).toBundle
    let pm := hilbDualFun.map (B.pullbackMap f)
    let bp := pm.back
    let f' := pm.baseMap
    let _ : IsIso bp := isIso_hilbDualFun_pullbackMap_back B f
    let ib := (inv bp).f ≫ eqToHom (pullback_total Y' f')
    let dib : Y'.pbObj f' ⟶ B.pbObj f := ib† ≫ eqToHom (pullback_total B f)
    let P := 𝟙 (B.pbObj f) - B.pbFst f ≫ B.pullbackZero f
    P ≫ (B.pbSnd f ≫ (Y'.pbSnd f')†) ≫ dib = P := by
  intro Y' pm bp f' _ ib dib P
  let bf := eqToHom (pullback_total Y' f').symm ≫ bp.f
  have hPf : P ≫ B.pbFst f = 0 := by
    rw [sub_comp, id_comp, assoc, B.pullbackZero_fst, comp_id, sub_self]
  have hPP : P ≫ P = P := by
    rw [Preadditive.comp_sub, comp_id, ← assoc P, hPf, zero_comp, sub_zero]
  have hPb : P ≫ bf† = P ≫ B.pbSnd f ≫ (Y'.pbSnd f')† := by
    have h0 : bf† = B.pbFst f ≫ (Y'.pbFst f')† + P ≫ B.pbSnd f ≫ (Y'.pbSnd f')† := conjPbD B f
    have h1 : P ≫ (B.pbFst f ≫ (Y'.pbFst f')† + P ≫ B.pbSnd f ≫ (Y'.pbSnd f')†) =
        P ≫ B.pbSnd f ≫ (Y'.pbSnd f')† := by
      rw [comp_add, ← assoc, hPf, zero_comp, zero_add, ← assoc, hPP]
    exact eq_of_heq ((hcomp HEq.rfl (heq_of_eq h0)).trans (heq_of_eq h1))
  have hib : ib ≫ bf = 𝟙 _ := by
    have hq := congrArg PreDifferentialBundle.Hom.f (IsIso.inv_hom_id bp)
    rw [comp_f, id_f] at hq
    simp only [ib, bf, assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp, hq]
  have h1 : bf† ≫ ib† = 𝟙 _ := by rw [← dagger_comp, hib, dagger_id]
  have hPi0 : P ≫ (B.pbSnd f ≫ (Y'.pbSnd f')†) ≫ ib† = P := eq_of_heq
    ((heq_of_eq (assoc P _ _).symm).trans ((hcomp (heq_of_eq hPb.symm) HEq.rfl).trans
      ((heq_of_eq ((assoc P _ _).trans (congrArg (P ≫ ·) h1))).trans (heq_of_eq (comp_id P)))))
  exact eq_of_heq ((hcomp HEq.rfl (hcomp HEq.rfl
    (eqHR (pullback_total B f) (ib†)))).trans (heq_of_eq hPi0))

private theorem counitOd {X Y : HDDB} (α : X ⟶ Y) :
    let B := Y.toBundle
    let Y' := (hilbDualFun.obj B).toBundle
    let f := α.baseMap
    let pm := hilbDualFun.map (B.pullbackMap f)
    let bp := pm.back
    let f' := pm.baseMap
    let _ : IsIso bp := isIso_hilbDualFun_pullbackMap_back B f
    let ib := (inv bp).f ≫ eqToHom (pullback_total Y' f')
    let dib : Y'.pbObj f' ⟶ B.pbObj f := ib† ≫ eqToHom (pullback_total B f)
    let ab := eqToHom (pullback_total B f).symm ≫ α.back.f
    let od := eqToHom (dOp_tot Y).symm ≫ ((HDOp).map α).f† ≫ eqToHom (dOp_tot X)
    od = (Y'.pbSnd f')† ≫ dib ≫ ab := by
  intro B Y' f pm bp f' _ ib dib ab od
  have hop := dOpMap_f α
  dsimp only at hop
  change eqToHom (dOp_tot X).symm ≫ ((HDOp).map α).f ≫ eqToHom (dOp_tot Y) =
    dOpDag α ≫ (inv bp).f ≫ (Y'.pullbackMap f').f at hop
  rw [pbMapF_eqH Y' f', ← assoc (inv bp).f] at hop
  have hd := congrArg (·†) hop
  conv_lhs at hd => simp only [dagger_comp, dEqH, assoc]
  have hdr : (dOpDag α ≫ ib ≫ Y'.pbSnd f')† = (Y'.pbSnd f')† ≫ ib† ≫ ab := by
    rw [dagger_comp, dagger_comp, assoc]
    exact congrArg ((Y'.pbSnd f')† ≫ ib† ≫ ·) (eq_of_heq ((hdag (heq_of_eq
      (rfl : dOpDag α = α.back.f†))).trans ((hd2 α.back.f).trans
        (eqHL (pullback_total B f).symm α.back.f).symm)))
  exact eq_of_heq ((heq_of_eq (hd.trans hdr)).trans
    (hcomp HEq.rfl (hcomp (eqHR (pullback_total B f) (ib†)).symm HEq.rfl)))

private theorem counitZero {X Y : HDDB} (α : X ⟶ Y) (hb : HEq ((HDOp).map α).baseHom α.baseMap) :
    let B := Y.toBundle
    let f := α.baseMap
    let oa := (HDOp).map α
    let od := eqToHom (dOp_tot Y).symm ≫ oa.f† ≫ eqToHom (dOp_tot X)
    let MX := 𝟙 X.toBundle.total - X.toBundle.proj ≫ X.toBundle.zero
    (B.pbFst f ≫ B.pullbackZero f) ≫ (B.pbSnd f ≫ od) ≫ MX = 0 := by
  intro B f oa od MX
  have hdc : B.zero ≫ od = f† ≫ X.zero := by
    apply eq_of_heq
    have h0 := congrArg (·†) oa.proj_comm
    rw [dagger_comp, dagger_comp] at h0
    exact (hcomp (heq_dOp_proj Y) (eqH (dOp_tot Y).symm (dOp_tot X) _).symm).symm.trans
      ((heq_of_eq h0).trans (hcomp (hdag hb) (heq_dOp_proj X)))
  have hxz : X.zero ≫ MX = 0 := by
    rw [Preadditive.comp_sub, comp_id, ← assoc, X.toBundle.zero_proj, id_comp, sub_self]
  rw [assoc (B.pbFst f) (B.pullbackZero f), assoc (B.pbSnd f) od MX,
    ← assoc (B.pullbackZero f) (B.pbSnd f) (od ≫ MX), B.pullbackZero_snd, assoc f B.zero,
    ← assoc B.zero od MX, hdc, assoc (f†), hxz, comp_zero, comp_zero, comp_zero]

private theorem counit_hcb {X Y : HDDB} (α : X ⟶ Y)
    (hb : HEq ((HDOp).map α).baseHom α.baseMap)
    (hp : Y.toBundle.pbObj α.baseMap =
      ((HDOp ⋙ hilbDualFun).obj Y).toBundle.pbObj ((HDOp ⋙ hilbDualFun).map α).baseMap)
    (ht : ((HDOp ⋙ hilbDualFun).obj X).toBundle.total = X.toBundle.total) :
    let B := Y.toBundle
    let oa := (HDOp).map α
    let od := eqToHom (dOp_tot Y).symm ≫ oa.f† ≫ eqToHom (dOp_tot X)
    eqToHom hp ≫ ((HDOp ⋙ hilbDualFun).map α).back.f ≫ eqToHom ht =
      B.pbFst α.baseMap ≫ X.toBundle.zero +
        (B.pbSnd α.baseMap ≫ od) ≫ (𝟙 X.toBundle.total - X.toBundle.proj ≫ X.toBundle.zero) := by
  intro B oa od
  have hX : dualBundle ((HDOp).obj X) = X.toBundle :=
    (congrArg DualDifferentialBundle.toBundle (hilbDualFun_obj _)).symm.trans
      (congrArg DualDifferentialBundle.toBundle (dFun_dOp_obj X))
  have hY : dualBundle ((HDOp).obj Y) = Y.toBundle :=
    (congrArg DualDifferentialBundle.toBundle (hilbDualFun_obj _)).symm.trans
      (congrArg DualDifferentialBundle.toBundle (dFun_dOp_obj Y))
  have hm : ((HDOp ⋙ hilbDualFun).map α).back.f = (hilbDualFun.map oa).back.f := rfl
  rw [hm]
  exact eqH_of (dmBack_heq hX hY oa α.baseMap hb od (eqH (dOp_tot Y).symm (dOp_tot X) _).symm)

private theorem counitNat {X Y : HDDB} (α : X ⟶ Y) :
    (HDOp ⋙ hilbDualFun).map α ≫ eqToHom (dFun_dOp_obj Y) = eqToHom (dFun_dOp_obj X) ≫ α := by
  have hb : HEq ((HDOp).map α).baseHom α.baseMap := by
    rw [dualFunOp_map_baseHom]; exact eqH _ _ α.baseMap
  refine dual_nat_of_iso_eq (dFun_dOp_obj X) (dFun_dOp_obj Y) _ α
    ((heq_of_eq (hilbDualFun_map_baseMap _)).trans hb) (fun hp ht ↦ ?_)
  let B := Y.toBundle
  let Y' := (hilbDualFun.obj B).toBundle
  let f := α.baseMap
  let bfst := B.pbFst f
  let bsnd := B.pbSnd f
  let pz := B.pullbackZero f
  let Xp := X.toBundle.proj
  let Xz := X.toBundle.zero
  let pm := hilbDualFun.map (B.pullbackMap f)
  let bp := pm.back
  let f' := pm.baseMap
  have _ : IsIso bp := isIso_hilbDualFun_pullbackMap_back B f
  let ab := eqToHom (pullback_total B f).symm ≫ α.back.f
  let ib := (inv bp).f ≫ eqToHom (pullback_total Y' f')
  let ys := Y'.pbSnd f'
  let dib : Y'.pbObj f' ⟶ B.pbObj f := ib† ≫ eqToHom (pullback_total B f)
  let oa := (HDOp).map α
  let P := 𝟙 (B.pbObj f) - bfst ≫ pz
  let od := eqToHom (dOp_tot Y).symm ≫ oa.f† ≫ eqToHom (dOp_tot X)
  let MX := 𝟙 X.toBundle.total - Xp ≫ Xz
  have hPf : P ≫ bfst = 0 := by
    rw [sub_comp, id_comp, assoc, B.pullbackZero_fst, comp_id, sub_self]
  have hPi : P ≫ (bsnd ≫ ys†) ≫ dib = P := counitPi B f
  have hdo : od = ys† ≫ dib ≫ ab := counitOd α
  have hzk : (bfst ≫ pz) ≫ (bsnd ≫ od) ≫ MX = 0 := counitZero α hb
  have hp1 : ab ≫ Xp = bfst :=
    eq_of_heq ((hcomp (eqH _ rfl α.back.f) HEq.rfl).trans (heq_of_eq α.back_proj))
  have hz1 : pz ≫ ab = Xz :=
    eq_of_heq ((hcomp HEq.rfl (eqH _ rfl α.back.f)).trans (heq_of_eq α.back_zero))
  have hPp : P ≫ ab ≫ MX = P ≫ ab := by
    rw [Preadditive.comp_sub, comp_id, Preadditive.comp_sub, ← assoc ab Xp Xz, hp1,
      ← assoc P bfst Xz, hPf, zero_comp, sub_zero]
  have hdo_step : (bsnd ≫ od) ≫ MX = ((bsnd ≫ ys†) ≫ dib) ≫ ab ≫ MX := by
    have h1 : bsnd ≫ od = (bsnd ≫ ys†) ≫ dib ≫ ab :=
      (congrArg (bsnd ≫ ·) hdo).trans (assoc bsnd (ys†) (dib ≫ ab)).symm
    exact (congrArg (· ≫ MX) h1).trans
      ((assoc (bsnd ≫ ys†) (dib ≫ ab) MX).trans
        ((congrArg ((bsnd ≫ ys†) ≫ ·) (assoc dib ab MX)).trans
          (assoc (bsnd ≫ ys†) dib (ab ≫ MX)).symm))
  have h2 : (bsnd ≫ od) ≫ MX = P ≫ ab := by
    have h1 : (P + bfst ≫ pz) ≫ (bsnd ≫ od) ≫ MX = (bsnd ≫ od) ≫ MX := by
      rw [sub_add_cancel, id_comp]
    have h2' : (P + bfst ≫ pz) ≫ (bsnd ≫ od) ≫ MX = P ≫ (bsnd ≫ od) ≫ MX := by
      rw [add_comp, hzk, add_zero]
    rw [← h1, h2', hdo_step, ← assoc P, hPi, hPp]
  have hcb : eqToHom hp ≫ ((HDOp ⋙ hilbDualFun).map α).back.f ≫ eqToHom ht =
      bfst ≫ Xz + (bsnd ≫ od) ≫ MX := counit_hcb α hb hp ht
  have hfn : bfst ≫ Xz + P ≫ ab = ab := by
    rw [← hz1, ← assoc bfst, ← add_comp, add_sub_cancel, id_comp]
  exact eq_of_heq ((heq_of_eq (hcb.trans ((congrArg (bfst ≫ Xz + ·) h2).trans hfn))).trans
    (eqHL (pullback_total B f).symm α.back.f))

/-- Counit natural isomorphism `dualFunOp ⋙ hilbDualFun ≅ 𝟭` for `FinHilbCat`. -/
noncomputable def counitIso : HDOp ⋙ hilbDualFun ≅ 𝟭 HDDB :=
  NatIso.ofComponents (fun X ↦ eqToIso (dFun_dOp_obj X)) fun {_ _} α ↦ by
    dsimp only [eqToIso.hom, CategoryTheory.Functor.id_map, CategoryTheory.Functor.id_obj]
    exact counitNat α

private theorem eqToHom_baseHom {E₁ E₂ : HDB} (h : E₁ = E₂) : (eqToHom h).baseHom = eqToHom
    (congrArg PreDifferentialBundle.base
      (congrArg DisplayDifferentialBundle.toPreDifferentialBundle h)) := by
  subst h; simp

private theorem dual_eqToHom_baseMap {X₁ X₂ : HDDB} (h : X₁ = X₂) :
    (eqToHom h).baseMap = eqToHom (congrArg DualDifferentialBundle.base h) := by
  subst h; simp

private theorem unitIso_hom_app (E : HDB) :
    unitIso.hom.app E = eqToHom (dOp_dFun_obj E).symm := by
  simp only [unitIso, NatIso.ofComponents_hom_app, eqToIso.hom]

private theorem counitIso_hom_app (X : HDDB) :
    counitIso.hom.app X = eqToHom (dFun_dOp_obj X) := by
  simp only [counitIso, NatIso.ofComponents_hom_app, eqToIso.hom]

/-- `FinHilbCat.{u}` with its tangent submersions forms a reverse tangent category under
`hilbDualFun`. -/
noncomputable instance instReverseTangentCategory :
    ReverseTangentCategory FinHilbCat.{u}
      (IsTangentSubmersion.morphismProperty FinHilbCat.{u}) where
  dualFun := hilbDualFun
  dualFun_comp_baseFunctor := hilbDualFun_comp_baseFunctor
  isIso_dualFun_pullbackMap_back := isIso_hilbDualFun_pullbackMap_back
  unitIso := unitIso
  counitIso := counitIso
  unitIso_hom_baseHom E := by
    rw [unitIso_hom_app E, eqToHom_baseHom (dOp_dFun_obj E).symm]
    exact congrArg eqToHom (Subsingleton.elim _ _)
  counitIso_hom_baseMap X := by
    rw [counitIso_hom_app X, dual_eqToHom_baseMap (dFun_dOp_obj X)]
    exact congrArg eqToHom (Subsingleton.elim _ _)

end FinHilbCat

end PaperLib.CategoryTheory
