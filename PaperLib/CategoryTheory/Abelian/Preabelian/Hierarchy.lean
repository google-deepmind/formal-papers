module

public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.GroupTheory.Torsion
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Rump's Hierarchy, Coimage–Image Comparison, Symmetry Theorem, and Witnesses

This module establishes the structural hierarchy of preabelian categories under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Strict hierarchy inclusions: every abelian category is quasi-abelian and integral; every
   (left/right) quasi-abelian category is (left/right) semi-abelian; and every (left/right) integral
   category is (left/right) semi-abelian.
2. Coimage–image comparison and balanced abelianity criterion: in a left (respectively right)
   semi-abelian category, `Abelian.coimageImageComparison f` is a monomorphism (respectively
   epimorphism); consequently, a Rump semi-abelian category is abelian if and only if every
   monic-epic morphism is an isomorphism.
3. Rump's Symmetry Theorem: in a right semi-abelian left integral category, every pushout of a
   monomorphism is a monomorphism (`IsRightIntegral`); dually for `IsLeftIntegral`; hence for any
   Rump semi-abelian category, `IsLeftIntegral C ↔ IsRightIntegral C ↔ IsIntegral C`.
4. Separation and non-vacuity witnesses: `ModuleCat.{0} ℤ` as an abelian (hence quasi-abelian and
   integral) witness, and the full subcategory `TorsionFreeAb` of torsion-free abelian groups in
   `ModuleCat.{0} ℤ` as a nontrivial quasi-abelian and integral category that is not abelian
   (`IsEmpty (Abelian TorsionFreeAb)`), witnessed by `2 • 𝟙 ℤ`.

## Main definitions

- `PaperLib.CategoryTheory.Preabelian.abelianOfIsSemiAbelianOfForallIsIso`: abelian structure on a
  balanced Rump semi-abelian category.
- `PaperLib.CategoryTheory.Preabelian.torsionFreeProperty`,
  `PaperLib.CategoryTheory.Preabelian.TorsionFreeAb`,
  `PaperLib.CategoryTheory.Preabelian.torsionFreeInt`: full subcategory of torsion-free abelian
  groups in `ModuleCat.{0} ℤ` and its `ℤ` object.

## Main results

- `PaperLib.CategoryTheory.Preabelian.isQuasiAbelian_of_abelian`,
  `PaperLib.CategoryTheory.Preabelian.isIntegral_of_abelian`,
  `PaperLib.CategoryTheory.Preabelian.isLeftSemiAbelian_of_isLeftQuasiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.isRightSemiAbelian_of_isRightQuasiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.isSemiAbelian_of_isQuasiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.isLeftSemiAbelian_of_isLeftIntegral`,
  `PaperLib.CategoryTheory.Preabelian.isRightSemiAbelian_of_isRightIntegral`,
  `PaperLib.CategoryTheory.Preabelian.isSemiAbelian_of_isIntegral`: hierarchy inclusions.
- `PaperLib.CategoryTheory.Preabelian.mono_coimageImageComparison_of_isLeftSemiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.epi_coimageImageComparison_of_isRightSemiAbelian`,
  `PaperLib.CategoryTheory.Preabelian.nonempty_abelian_iff_forall_isIso_of_mono_of_epi`:
  coimage–image comparison and balanced abelianity criterion.
- `PaperLib.CategoryTheory.Preabelian.isRightIntegral_of_isRightSemiAbelian_of_isLeftIntegral`,
  `PaperLib.CategoryTheory.Preabelian.isLeftIntegral_of_isLeftSemiAbelian_of_isRightIntegral`,
  `PaperLib.CategoryTheory.Preabelian.isLeftIntegral_iff_isRightIntegral`,
  `PaperLib.CategoryTheory.Preabelian.isIntegral_iff_isLeftIntegral`,
  `PaperLib.CategoryTheory.Preabelian.isIntegral_iff_isRightIntegral`: Rump's Symmetry Theorem.
- `PaperLib.CategoryTheory.Preabelian.isQuasiAbelian_moduleCatInt`,
  `PaperLib.CategoryTheory.Preabelian.instIsQuasiAbelianTorsionFreeAb`,
  `PaperLib.CategoryTheory.Preabelian.instIsIntegralTorsionFreeAb`,
  `PaperLib.CategoryTheory.Preabelian.isEmpty_abelian_torsionFreeAb`: positive abelian witness
  (`ModuleCat.{0} ℤ`) and non-abelian quasi-abelian integral witness (`TorsionFreeAb`).

## References

* W. Rump, *Almost abelian categories*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **42** (2001), 163–225.
* W. Rump, *A counterexample to Raikov's conjecture*, Bulletin of the London Mathematical Society
  **40** (2008), 985–994, doi:10.1112/blms/bdn080.
* J.-P. Schneiders, *Quasi-abelian categories and sheaves*, Mémoires de la Société Mathématique de
  France **76** (1999), doi:10.24033/msmf.389.
* Yu Liu, Panyue Zhou, *Hearts of twin cotorsion pairs revisited: integral and abelian hearts*,
  arXiv:2306.16603 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

namespace CategoryTheory.Preabelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive

universe v u

section HierarchyInclusions

/-- Every abelian category is integral (every pullback of an epimorphism is an epimorphism and
every pushout of a monomorphism is a monomorphism). -/
theorem isIntegral_of_abelian {C : Type u} [Category.{v} C] [Abelian C] : IsIntegral C :=
  { epi_of_isPullback_of_epi := fun {_ _ _ _ _ _ _ _} hp _ ↦
      Abelian.epi_fst_of_isLimit _ _ hp.isLimit
    mono_of_isPushout_of_mono := fun {_ _ _ _ _ _ _ _} hp _ ↦
      Abelian.mono_inr_of_isColimit _ _ hp.isColimit }

/-- Every abelian category is quasi-abelian. -/
theorem isQuasiAbelian_of_abelian {C : Type u} [Category.{v} C] [Abelian C] :
    IsQuasiAbelian C :=
  { normalEpi_of_isPullback_of_normalEpi := fun {_ _ _ _ a _ _ _} hp ⟨hd⟩ ↦ by
      have : Epi _ := hd.regularEpi.epi
      have : Epi a := Abelian.epi_fst_of_isLimit _ _ hp.isLimit
      exact IsNormalEpiCategory.normalEpiOfEpi a
    normalMono_of_isPushout_of_normalMono := fun {_ _ _ _ _ _ _ d} hp ⟨ha⟩ ↦ by
      have : Mono _ := ha.regularMono.mono
      have : Mono d := Abelian.mono_inr_of_isColimit _ _ hp.isColimit
      exact IsNormalMonoCategory.normalMonoOfMono d }

/-- Every left quasi-abelian category is left semi-abelian. -/
theorem isLeftSemiAbelian_of_isLeftQuasiAbelian {C : Type u} [Category.{v} C] [Preadditive C]
    [IsLeftQuasiAbelian C] : IsLeftSemiAbelian C where
  epi_of_isPullback_of_normalEpi hp hd :=
    (IsLeftQuasiAbelian.normalEpi_of_isPullback_of_normalEpi hp hd).some.regularEpi.epi

/-- Every right quasi-abelian category is right semi-abelian. -/
theorem isRightSemiAbelian_of_isRightQuasiAbelian {C : Type u} [Category.{v} C] [Preadditive C]
    [IsRightQuasiAbelian C] : IsRightSemiAbelian C where
  mono_of_isPushout_of_normalMono hp ha :=
    (IsRightQuasiAbelian.normalMono_of_isPushout_of_normalMono hp ha).some.regularMono.mono

/-- Every quasi-abelian category is Rump semi-abelian. -/
theorem isSemiAbelian_of_isQuasiAbelian {C : Type u} [Category.{v} C] [Preadditive C]
    [IsQuasiAbelian C] : IsSemiAbelian C :=
  have := isLeftSemiAbelian_of_isLeftQuasiAbelian (C := C)
  have := isRightSemiAbelian_of_isRightQuasiAbelian (C := C)
  ⟨⟩

/-- Every left integral category is left semi-abelian. -/
theorem isLeftSemiAbelian_of_isLeftIntegral {C : Type u} [Category.{v} C] [Preadditive C]
    [IsLeftIntegral C] : IsLeftSemiAbelian C where
  epi_of_isPullback_of_normalEpi := fun hp ⟨hd⟩ ↦
    IsLeftIntegral.epi_of_isPullback_of_epi hp hd.regularEpi.epi

/-- Every right integral category is right semi-abelian. -/
theorem isRightSemiAbelian_of_isRightIntegral {C : Type u} [Category.{v} C] [Preadditive C]
    [IsRightIntegral C] : IsRightSemiAbelian C where
  mono_of_isPushout_of_normalMono := fun hp ⟨ha⟩ ↦
    IsRightIntegral.mono_of_isPushout_of_mono hp ha.regularMono.mono

/-- Every integral category is Rump semi-abelian. -/
theorem isSemiAbelian_of_isIntegral {C : Type u} [Category.{v} C] [Preadditive C]
    [IsIntegral C] : IsSemiAbelian C :=
  have := isLeftSemiAbelian_of_isLeftIntegral (C := C)
  have := isRightSemiAbelian_of_isRightIntegral (C := C)
  ⟨⟩

end HierarchyInclusions

section CoimageImageComparison

/-- In a left semi-abelian category, the canonical morphism `coimageImageComparison f` is a
monomorphism for every morphism `f`. -/
theorem mono_coimageImageComparison_of_isLeftSemiAbelian {C : Type u} [Category.{v} C]
    [Preadditive C] [IsPreabelian C] [IsLeftSemiAbelian C] {X Y : C} (f : X ⟶ Y) :
    Mono (Abelian.coimageImageComparison f) := by
  refine Preadditive.mono_of_cancel_zero _ fun {T} u hu ↦ ?_
  let a : pullback (Abelian.coimage.π f) u ⟶ T := pullback.snd _ _
  let b : pullback (Abelian.coimage.π f) u ⟶ X := pullback.fst _ _
  have hNE : Nonempty (NormalEpi (Abelian.coimage.π f)) :=
    ⟨{ W := kernel f
       g := kernel.ι f
       w := cokernel.condition (kernel.ι f)
       isColimit := cokernelIsCokernel (kernel.ι f) }⟩
  have ha : Epi a :=
    IsLeftSemiAbelian.epi_of_isPullback_of_normalEpi (IsPullback.of_hasPullback _ _).flip hNE
  have hbf : b ≫ f = 0 := by
    calc
      b ≫ f = (b ≫ Abelian.coimage.π f) ≫ Abelian.coimageImageComparison f ≫
          Abelian.image.ι f := by
        simp only [Abelian.coimage_image_factorisation, Category.assoc]
      _ = (a ≫ u) ≫ Abelian.coimageImageComparison f ≫ Abelian.image.ι f := by
        rw [pullback.condition]
      _ = a ≫ (u ≫ Abelian.coimageImageComparison f) ≫ Abelian.image.ι f := by
        simp only [Category.assoc]
      _ = 0 := by rw [hu, zero_comp, comp_zero]
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (kernelIsKernel f) b hbf
  have hau : a ≫ u = 0 := by
    calc
      a ≫ u = b ≫ Abelian.coimage.π f := pullback.condition.symm
      _ = (l ≫ kernel.ι f) ≫ Abelian.coimage.π f := by
        rw [← hl]; rfl
      _ = l ≫ kernel.ι f ≫ cokernel.π (kernel.ι f) := by
        rw [Category.assoc]
      _ = 0 := by simp
  exact (cancel_epi a).1 (by rw [hau, comp_zero])

/-- In a right semi-abelian category, the canonical morphism `coimageImageComparison f` is an
epimorphism for every morphism `f`. -/
theorem epi_coimageImageComparison_of_isRightSemiAbelian {C : Type u} [Category.{v} C]
    [Preadditive C] [IsPreabelian C] [IsRightSemiAbelian C] {X Y : C} (f : X ⟶ Y) :
    Epi (Abelian.coimageImageComparison f) := by
  refine Preadditive.epi_of_cancel_zero _ fun {T} v hv ↦ ?_
  let a : T ⟶ pushout (Abelian.image.ι f) v := pushout.inr _ _
  let b : Y ⟶ pushout (Abelian.image.ι f) v := pushout.inl _ _
  have hNM : Nonempty (NormalMono (Abelian.image.ι f)) :=
    ⟨{ Z := cokernel f
       g := cokernel.π f
       w := kernel.condition (cokernel.π f)
       isLimit := kernelIsKernel (cokernel.π f) }⟩
  have ha : Mono a :=
    IsRightSemiAbelian.mono_of_isPushout_of_normalMono (IsPushout.of_hasPushout _ _) hNM
  have hfb : f ≫ b = 0 := by
    calc
      f ≫ b = (Abelian.coimage.π f ≫ Abelian.coimageImageComparison f ≫
          Abelian.image.ι f) ≫ b := by
        rw [Abelian.coimage_image_factorisation]
      _ = Abelian.coimage.π f ≫ Abelian.coimageImageComparison f ≫ v ≫ a := by
        simp only [Category.assoc]
        rw [pushout.condition]
      _ = Abelian.coimage.π f ≫ (Abelian.coimageImageComparison f ≫ v) ≫ a := by
        simp only [Category.assoc]
      _ = 0 := by rw [hv, zero_comp, comp_zero]
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' (cokernelIsCokernel f) b hfb
  have hva : v ≫ a = 0 := by
    calc
      v ≫ a = Abelian.image.ι f ≫ b := pushout.condition.symm
      _ = Abelian.image.ι f ≫ cokernel.π f ≫ l := by
        rw [← hl]; rfl
      _ = (kernel.ι (cokernel.π f) ≫ cokernel.π f) ≫ l := by
        rw [← Category.assoc]
      _ = 0 := by rw [kernel.condition, zero_comp]
  exact (cancel_mono a).1 (by rw [hva, zero_comp])

/-- A Rump semi-abelian category in which every morphism that is both a monomorphism and an
epimorphism is an isomorphism is abelian. -/
@[expose, instance_reducible]
def abelianOfIsSemiAbelianOfForallIsIso {C : Type u} [Category.{v} C] [Preadditive C]
    [IsPreabelian C] [IsSemiAbelian C]
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f → Epi f → IsIso f) : Abelian C :=
  have : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := fun f ↦
    h (Abelian.coimageImageComparison f)
      (mono_coimageImageComparison_of_isLeftSemiAbelian f)
      (epi_coimageImageComparison_of_isRightSemiAbelian f)
  Abelian.ofCoimageImageComparisonIsIso

/-- A Rump semi-abelian category admits an abelian structure if and only if every monic-epic
morphism is an isomorphism. -/
theorem nonempty_abelian_iff_forall_isIso_of_mono_of_epi {C : Type u} [Category.{v} C]
    [Preadditive C] [IsPreabelian C] [IsSemiAbelian C] :
    Nonempty (Abelian C) ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f → Epi f → IsIso f :=
  ⟨fun ⟨hAb⟩ _ _ f _ _ ↦ by
      let instZ : HasZeroMorphisms C := hAb.toPreadditive.preadditiveHasZeroMorphisms
      let nm := @normalMonoOfMono C _ _ _ instZ hAb.toIsNormalMonoCategory f ‹_›
      have hzero : nm.g = (@instZ.zero _ _).zero :=
        (cancel_epi f).1 (by
          rw [nm.w]
          exact (@HasZeroMorphisms.comp_zero C _ instZ _ _ f _).symm)
      exact @KernelFork.IsLimit.isIso_ι C _ instZ _ _ _ _ nm.isLimit hzero,
    fun h ↦ ⟨abelianOfIsSemiAbelianOfForallIsIso h⟩⟩

end CoimageImageComparison

section RumpSymmetry

/-- Rump's Symmetry Theorem (right-integral form): every right semi-abelian, left integral
category is right integral. -/
theorem isRightIntegral_of_isRightSemiAbelian_of_isLeftIntegral {C : Type u} [Category.{v} C]
    [Preadditive C] [IsPreabelian C] [IsRightSemiAbelian C] [IsLeftIntegral C] :
    IsRightIntegral C where
  mono_of_isPushout_of_mono {X Y Z P f u v g} hp hf := by
    have := hf
    let uf : X ⟶ Z ⊞ Y := biprod.lift u f
    let gv : Z ⊞ Y ⟶ P := biprod.desc g (-v)
    have huf_gv : uf ≫ gv = 0 :=
      (biprod_lift_desc_neg_eq_zero_iff u f g v).mpr hp.flip.w
    have hcok : IsColimit (CokernelCofork.ofπ gv huf_gv) :=
      IsPushout.isColimitCokernelCofork hp.flip
    let Q := kernel gv
    let q : Q ⟶ Z ⊞ Y := kernel.ι gv
    let t : X ⟶ Q := kernel.lift gv uf huf_gv
    have htq : t ≫ q = uf := kernel.lift_ι gv uf huf_gv
    have : IsIso (Abelian.coimage.π uf) :=
      CokernelCofork.IsColimit.isIso_π _ (colimit.isColimit (parallelPair (kernel.ι uf) 0))
        ((KernelFork.IsLimit.isZero_of_mono (kernelIsKernel uf)).eq_of_src _ _)
    let e₁ : cokernel uf ≅ P := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel uf) hcok
    have he₁ : cokernel.π uf ≫ e₁.hom = gv :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel uf) hcok .one
    have hk_cond : q ≫ cokernel.π uf = 0 := by
      rw [← cancel_mono e₁.hom, Category.assoc, he₁, zero_comp]
      exact kernel.condition gv
    have hq_lim : IsLimit (KernelFork.ofι q hk_cond) :=
      KernelFork.IsLimit.ofι q hk_cond
        (fun {W} k hk ↦ kernel.lift gv k (by rw [← he₁, ← Category.assoc, hk, zero_comp]))
        (fun {W} k hk ↦ kernel.lift_ι gv k _)
        (fun {W} k hk m hm ↦ Fork.IsLimit.hom_ext (kernelIsKernel gv)
          (hm.trans (kernel.lift_ι gv k _).symm))
    let e₂ : Abelian.image uf ≅ Q :=
      IsLimit.conePointUniqueUpToIso (kernelIsKernel (cokernel.π uf)) hq_lim
    have he₂ : e₂.hom ≫ q = Abelian.image.ι uf :=
      IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel (cokernel.π uf)) hq_lim .zero
    have ht_fac : Abelian.coimage.π uf ≫ Abelian.coimageImageComparison uf ≫ e₂.hom = t := by
      rw [← cancel_mono q, Category.assoc, Category.assoc, he₂,
        Abelian.coimage_image_factorisation, htq]
    have : Epi (Abelian.coimageImageComparison uf) :=
      epi_coimageImageComparison_of_isRightSemiAbelian uf
    have ht_epi : Epi t := by rw [← ht_fac]; infer_instance
    have hkg_gv : biprod.lift (kernel.ι g) (0 : kernel g ⟶ Y) ≫ gv = 0 := by
      rw [biprod.lift_desc, zero_comp, add_zero, kernel.condition]
    let m : kernel g ⟶ Q := kernel.lift gv (biprod.lift (kernel.ι g) 0) hkg_gv
    have hmq : m ≫ q = biprod.lift (kernel.ι g) 0 := kernel.lift_ι gv _ hkg_gv
    let m' : pullback t m ⟶ X := pullback.fst t m
    let t' : pullback t m ⟶ kernel g := pullback.snd t m
    have ht'_epi : Epi t' :=
      IsLeftIntegral.epi_of_isPullback_of_epi (IsPullback.of_hasPullback t m).flip ht_epi
    have hm'f : m' ≫ f = 0 := by
      calc
        m' ≫ f = m' ≫ uf ≫ biprod.snd := by simp [uf]
        _ = (m' ≫ t) ≫ q ≫ biprod.snd := by simp only [← htq, Category.assoc]
        _ = (t' ≫ m) ≫ q ≫ biprod.snd := by rw [pullback.condition]
        _ = t' ≫ (m ≫ q) ≫ biprod.snd := by simp only [Category.assoc]
        _ = 0 := by simp [hmq]
    have hm'_zero : m' = 0 := (cancel_mono f).1 (by simpa using hm'f)
    have htm_zero : t' ≫ m = 0 := by
      dsimp [m', t'] at hm'_zero ⊢
      rw [← pullback.condition, hm'_zero, zero_comp]
    have hm_zero : m = 0 := (cancel_epi t').1 (by simpa using htm_zero)
    have hker_zero : kernel.ι g = 0 := by
      calc
        kernel.ι g = biprod.lift (kernel.ι g) 0 ≫ biprod.fst := by simp
        _ = (m ≫ q) ≫ biprod.fst := by rw [hmq]
        _ = 0 := by simp [hm_zero]
    exact Preadditive.mono_of_kernel_zero hker_zero

/-- Rump's Symmetry Theorem (left-integral form): every left semi-abelian, right integral
category is left integral. -/
theorem isLeftIntegral_of_isLeftSemiAbelian_of_isRightIntegral {C : Type u} [Category.{v} C]
    [Preadditive C] [IsPreabelian C] [IsLeftSemiAbelian C] [IsRightIntegral C] :
    IsLeftIntegral C := by
  have : IsRightSemiAbelian Cᵒᵖ := inferInstance
  have : IsLeftIntegral Cᵒᵖ := inferInstance
  have : IsRightIntegral Cᵒᵖ := isRightIntegral_of_isRightSemiAbelian_of_isLeftIntegral
  exact isRightIntegral_opposite_iff.mp this

/-- In a Rump semi-abelian category, left integrality and right integrality are equivalent. -/
theorem isLeftIntegral_iff_isRightIntegral {C : Type u} [Category.{v} C] [Preadditive C]
    [IsPreabelian C] [IsSemiAbelian C] : IsLeftIntegral C ↔ IsRightIntegral C :=
  ⟨fun _ ↦ isRightIntegral_of_isRightSemiAbelian_of_isLeftIntegral,
   fun _ ↦ isLeftIntegral_of_isLeftSemiAbelian_of_isRightIntegral⟩

/-- A Rump semi-abelian category is integral if and only if it is left integral. -/
theorem isIntegral_iff_isLeftIntegral {C : Type u} [Category.{v} C] [Preadditive C]
    [IsPreabelian C] [IsSemiAbelian C] : IsIntegral C ↔ IsLeftIntegral C :=
  ⟨fun h ↦ h.toIsLeftIntegral, fun _ ↦
    have := isLeftIntegral_iff_isRightIntegral.mp ‹IsLeftIntegral C›
    ⟨⟩⟩

/-- A Rump semi-abelian category is integral if and only if it is right integral. -/
theorem isIntegral_iff_isRightIntegral {C : Type u} [Category.{v} C] [Preadditive C]
    [IsPreabelian C] [IsSemiAbelian C] : IsIntegral C ↔ IsRightIntegral C :=
  (isIntegral_iff_isLeftIntegral).trans isLeftIntegral_iff_isRightIntegral

end RumpSymmetry

section Witnesses

section PositiveAbelianWitness

/-- `ModuleCat.{0} ℤ` is a preabelian, quasi-abelian, integral, and semi-abelian category. -/
example : IsPreabelian (ModuleCat.{0} ℤ) := inferInstance

/-- `ModuleCat.{0} ℤ` is quasi-abelian. -/
theorem isQuasiAbelian_moduleCatInt : IsQuasiAbelian (ModuleCat.{0} ℤ) :=
  isQuasiAbelian_of_abelian

/-- `ModuleCat.{0} ℤ` is integral. -/
theorem isIntegral_moduleCatInt : IsIntegral (ModuleCat.{0} ℤ) :=
  isIntegral_of_abelian

/-- `ModuleCat.{0} ℤ` is Rump semi-abelian. -/
theorem isSemiAbelian_moduleCatInt : IsSemiAbelian (ModuleCat.{0} ℤ) :=
  have := isIntegral_moduleCatInt
  isSemiAbelian_of_isIntegral

end PositiveAbelianWitness

section TorsionFreeAbelianGroups

private def torsionFreeGrpProperty : ObjectProperty AddCommGrpCat.{0} :=
  fun M ↦ IsAddTorsionFree M

private abbrev TorsionFreeAddCommGrp : Type 1 := torsionFreeGrpProperty.FullSubcategory

private lemma isAddTorsionFree_of_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [IsAddTorsionFree N] (f : M →+ N) (hf : Function.Injective f) : IsAddTorsionFree M where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hn _ _ _ h :=
    hf ((IsAddTorsionFree.hasUniqueDiv.nsmul_right_injective hn)
      (by simpa [map_nsmul] using congr_arg f h))

private instance : torsionFreeGrpProperty.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    have : IsAddTorsionFree Y := hY
    exact isAddTorsionFree_of_injective f.hom
      ((AddCommGrpCat.mono_iff_injective f).mp inferInstance)

private instance : torsionFreeGrpProperty.ContainsZero where
  exists_zero := ⟨AddCommGrpCat.of PUnit,
    ⟨fun Y ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext x; change _ = 0; rw [Subsingleton.elim x 0, map_zero]⟩⟩,
     fun Y ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext y⟩⟩⟩,
    inferInstanceAs (IsAddTorsionFree PUnit)⟩

private instance : torsionFreeGrpProperty.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro M ⟨p⟩
    refine ⟨fun n hn a b _ hab ↦ ?_⟩
    have hcomp : ∀ j : Discrete WalkingPair, p.cone.π.app j a = p.cone.π.app j b := fun j ↦ by
      have htor : IsAddTorsionFree (p.diag.obj j) := p.prop_diag_obj j
      exact htor.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
        (by rw [← map_nsmul, ← map_nsmul, hab])
    let φ₁ : AddCommGrpCat.of ℤ ⟶ M := AddCommGrpCat.ofHom (zmultiplesHom M a)
    let φ₂ : AddCommGrpCat.of ℤ ⟶ M := AddCommGrpCat.ofHom (zmultiplesHom M b)
    have hφ : φ₁ = φ₂ := p.isLimit.hom_ext fun j ↦ by
      ext
      simp [φ₁, φ₂, hcomp j]
    simpa [φ₁, φ₂] using congr_arg (fun φ : AddCommGrpCat.of ℤ ⟶ M ↦ φ.hom (1 : ℤ)) hφ

private instance : torsionFreeGrpProperty.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

private instance : HasZeroObject TorsionFreeAddCommGrp :=
  ⟨⟨⟨AddCommGrpCat.of PUnit, inferInstanceAs (IsAddTorsionFree PUnit)⟩,
    ⟨fun Y ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext x; change _ = 0; rw [Subsingleton.elim x 0, map_zero]⟩⟩,
     fun Y ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext y⟩⟩⟩⟩⟩

private instance : HasBinaryBiproducts TorsionFreeAddCommGrp :=
  HasBinaryBiproducts.of_hasBinaryProducts

private noncomputable def grpCokernelObj {M N : TorsionFreeAddCommGrp} (f : M ⟶ N) :
    TorsionFreeAddCommGrp :=
  let Q := N.obj ⧸ f.hom.hom.range
  ⟨AddCommGrpCat.of (Q ⧸ AddCommGroup.torsion Q),
    inferInstanceAs (IsAddTorsionFree (Q ⧸ AddCommGroup.torsion Q))⟩

private noncomputable def grpCokernelπ {M N : TorsionFreeAddCommGrp} (f : M ⟶ N) :
    N ⟶ grpCokernelObj f :=
  let Q := N.obj ⧸ f.hom.hom.range
  let q₁ : N.obj →+ Q := QuotientAddGroup.mk' f.hom.hom.range
  let q₂ : Q →+ (Q ⧸ AddCommGroup.torsion Q) := QuotientAddGroup.mk' (AddCommGroup.torsion Q)
  torsionFreeGrpProperty.homMk (AddCommGrpCat.ofHom (q₂.comp q₁))

private lemma grpCokernel_condition {M N : TorsionFreeAddCommGrp} (f : M ⟶ N) :
    f ≫ grpCokernelπ f = 0 := by
  ext x
  have h1 : (QuotientAddGroup.mk' f.hom.hom.range) (f.hom x) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨x, rfl⟩
  change (QuotientAddGroup.mk' (AddCommGroup.torsion _))
    ((QuotientAddGroup.mk' f.hom.hom.range) (f.hom x)) = 0
  rw [h1, map_zero]

private noncomputable def grpCokernelIsColimit {M N : TorsionFreeAddCommGrp} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (grpCokernelπ f) (grpCokernel_condition f)) := by
  let Q := N.obj ⧸ f.hom.hom.range
  let q₁ : N.obj →+ Q := QuotientAddGroup.mk' f.hom.hom.range
  let q₂ : Q →+ (Q ⧸ AddCommGroup.torsion Q) := QuotientAddGroup.mk' (AddCommGroup.torsion Q)
  refine CokernelCofork.IsColimit.ofπ (grpCokernelπ f) (grpCokernel_condition f)
    (fun {T} g hg ↦ ?_) (fun {T} g hg ↦ ?_) (fun {T} g hg m hm ↦ ?_)
  · have hker : f.hom.hom.range ≤ g.hom.hom.ker := by
      rintro y ⟨x, rfl⟩
      exact congr_arg (fun φ : M ⟶ T ↦ φ.hom x) hg
    let g₁ : Q →+ T.obj := QuotientAddGroup.lift f.hom.hom.range g.hom.hom hker
    have htor : AddCommGroup.torsion Q ≤ g₁.ker := by
      intro q hq
      obtain ⟨n, hn, hnq⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp hq
      have hT : IsAddTorsionFree T.obj := T.property
      have h0 : n • g₁ q = 0 := by
        calc
          n • g₁ q = g₁ (n • q) := (map_nsmul g₁ n q).symm
          _ = 0 := by rw [hnq, map_zero]
      exact (nsmul_eq_zero_iff_right hn.ne').mp h0
    exact torsionFreeGrpProperty.homMk
      (AddCommGrpCat.ofHom (QuotientAddGroup.lift (AddCommGroup.torsion Q) g₁ htor))
  · ext x
    rfl
  · have hsurj : Function.Surjective (q₂.comp q₁) :=
      (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
    ext x
    obtain ⟨y, rfl⟩ := hsurj x
    exact congr_arg (fun φ : N ⟶ T ↦ φ.hom y) hm

private instance : HasCokernels TorsionFreeAddCommGrp where
  has_colimit {_ _} f := HasColimit.mk ⟨_, grpCokernelIsColimit f⟩

private instance : IsPreabelian TorsionFreeAddCommGrp where
  hasFiniteProducts := inferInstance
  hasKernels := inferInstance
  hasCokernels := inferInstance

private lemma grp_nonempty_normalEpi_iff {M N : TorsionFreeAddCommGrp} (f : M ⟶ N) :
    Nonempty (NormalEpi f) ↔ Function.Surjective f.hom := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun hsurj ↦ ?_⟩
  · let hc := IsColimit.coconePointUniqueUpToIso (grpCokernelIsColimit h.g) h.isColimit
    have hfac : grpCokernelπ h.g ≫ hc.hom = f :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (grpCokernelIsColimit h.g) h.isColimit .one
    have h1 : Function.Surjective (grpCokernelπ h.g).hom :=
      (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
    have h2 : Function.Surjective hc.hom.hom :=
      (AddCommGrpCat.epi_iff_surjective hc.hom.hom).mp inferInstance
    rw [← hfac]
    exact h2.comp h1
  · have : IsAddTorsionFree M.obj := M.property
    let W : TorsionFreeAddCommGrp := ⟨AddCommGrpCat.of f.hom.hom.ker,
      isAddTorsionFree_of_injective f.hom.hom.ker.subtype Subtype.val_injective⟩
    let g : W ⟶ M := torsionFreeGrpProperty.homMk (AddCommGrpCat.ofHom f.hom.hom.ker.subtype)
    have hw : g ≫ f = 0 := by
      ext ⟨_, hx⟩
      exact hx
    refine ⟨{
      W := W
      g := g
      w := hw
      isColimit := CokernelCofork.IsColimit.ofπ f hw
        (fun {T} k hk ↦ by
          have hker : f.hom.hom.ker ≤ k.hom.hom.ker := fun x hx ↦ by
            have := congr_arg (fun φ : W ⟶ T ↦ φ.hom ⟨x, hx⟩) hk
            simpa [W, g] using this
          let q : M.obj ⧸ f.hom.hom.ker →+ T.obj :=
            QuotientAddGroup.lift f.hom.hom.ker k.hom.hom hker
          let e : M.obj ⧸ f.hom.hom.ker ≃+ N.obj :=
            QuotientAddGroup.quotientKerEquivOfSurjective f.hom.hom hsurj
          exact torsionFreeGrpProperty.homMk (AddCommGrpCat.ofHom (q.comp e.symm.toAddMonoidHom)))
        (fun {T} k hk ↦ by
          ext x
          let hker : f.hom.hom.ker ≤ k.hom.hom.ker := fun a ha ↦ by
            have := congr_arg (fun φ : W ⟶ T ↦ φ.hom ⟨a, ha⟩) hk
            simpa [W, g] using this
          let q : M.obj ⧸ f.hom.hom.ker →+ T.obj :=
            QuotientAddGroup.lift f.hom.hom.ker k.hom.hom hker
          let e : M.obj ⧸ f.hom.hom.ker ≃+ N.obj :=
            QuotientAddGroup.quotientKerEquivOfSurjective f.hom.hom hsurj
          have he : e (QuotientAddGroup.mk' f.hom.hom.ker x) = f.hom x := rfl
          change q (e.symm (f.hom x)) = k.hom x
          rw [← he, e.symm_apply_apply]
          rfl)
        (fun {T} k hk m hm ↦ by
          ext y
          obtain ⟨x, rfl⟩ := hsurj y
          have hx := congr_arg (fun φ : M ⟶ T ↦ φ.hom x) hm
          let hker : f.hom.hom.ker ≤ k.hom.hom.ker := fun a ha ↦ by
            have := congr_arg (fun φ : W ⟶ T ↦ φ.hom ⟨a, ha⟩) hk
            simpa [W, g] using this
          let q : M.obj ⧸ f.hom.hom.ker →+ T.obj :=
            QuotientAddGroup.lift f.hom.hom.ker k.hom.hom hker
          let e : M.obj ⧸ f.hom.hom.ker ≃+ N.obj :=
            QuotientAddGroup.quotientKerEquivOfSurjective f.hom.hom hsurj
          have he : e (QuotientAddGroup.mk' f.hom.hom.ker x) = f.hom x := rfl
          change m.hom (f.hom x) = q (e.symm (f.hom x))
          rw [← he, e.symm_apply_apply]
          have hq : q (QuotientAddGroup.mk' f.hom.hom.ker x) = k.hom x := rfl
          rw [hq]
          exact hx) }⟩

private lemma grp_nonempty_normalMono_iff {M N : TorsionFreeAddCommGrp} (f : M ⟶ N) :
    Nonempty (NormalMono f) ↔
      Function.Injective f.hom ∧
        ∀ (n : ℤ) (y : N.obj), n ≠ 0 → n • y ∈ f.hom.hom.range → y ∈ f.hom.hom.range := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun ⟨hinj, hpure⟩ ↦ ?_⟩
  · have := torsionFreeGrpProperty.preservesKernels_ι h.g
    have hw : f.hom ≫ h.g.hom = 0 := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, h.w]
      rfl
    have hlim : IsLimit (KernelFork.ofι f.hom hw) :=
      (KernelFork.isLimitMapConeEquiv _ _).toFun
        (isLimitOfPreserves torsionFreeGrpProperty.ι h.isLimit)
    have hmono : Mono f.hom := Fork.IsLimit.mono hlim
    refine ⟨(AddCommGrpCat.mono_iff_injective f.hom).mp hmono, fun n y hn ⟨x, hx⟩ ↦ ?_⟩
    have hgy0 : n • h.g.hom.hom y = 0 := by
      calc
        n • h.g.hom.hom y = h.g.hom.hom (n • y) := (map_zsmul _ _ _).symm
        _ = h.g.hom.hom (f.hom.hom x) := by rw [← hx]
        _ = (f ≫ h.g).hom x := rfl
        _ = 0 := by rw [h.w]; rfl
    have hZ : IsAddTorsionFree h.Z.obj := h.Z.property
    have hgy : h.g.hom.hom y = 0 := (IsAddTorsionFree.zsmul_eq_zero_iff.mp hgy0).resolve_right hn
    let ψ : AddCommGrpCat.of ℤ ⟶ N.obj := AddCommGrpCat.ofHom (zmultiplesHom N.obj y)
    have hψ : ψ ≫ h.g.hom = 0 := by
      ext
      simp [ψ, hgy]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hlim ψ hψ
    refine ⟨l.hom (1 : ℤ), ?_⟩
    simpa [ψ] using congr_arg (fun φ : AddCommGrpCat.of ℤ ⟶ N.obj ↦ φ.hom (1 : ℤ)) hl
  · have hQ : IsAddTorsionFree (N.obj ⧸ f.hom.hom.range) := by
      refine ⟨fun n hn q₁ q₂ _ hnq ↦ ?_⟩
      obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₁
      obtain ⟨y₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₂
      rw [← sub_eq_zero]
      have hsub : (n : ℤ) • (y₁ - y₂) ∈ f.hom.hom.range := by
        have hq : QuotientAddGroup.mk' f.hom.hom.range ((n : ℤ) • (y₁ - y₂)) = 0 := by
          rw [map_zsmul, natCast_zsmul, map_sub, smul_sub, hnq, sub_self]
        rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq
      have hmem := hpure (n : ℤ) (y₁ - y₂) (by omega) hsub
      rw [← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact hmem
    let Z : TorsionFreeAddCommGrp := ⟨AddCommGrpCat.of (N.obj ⧸ f.hom.hom.range), hQ⟩
    let g : N ⟶ Z := torsionFreeGrpProperty.homMk (AddCommGrpCat.ofHom (QuotientAddGroup.mk' _))
    have hw : f ≫ g = 0 := by
      ext x
      change (QuotientAddGroup.mk' f.hom.hom.range) (f.hom x) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨x, rfl⟩
    let e : M.obj ≃+ f.hom.hom.range :=
      AddEquiv.ofBijective (f.hom.hom.rangeRestrict)
        ⟨fun _ _ hab ↦ hinj (congr_arg Subtype.val hab), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
    have he_apply : ∀ y : f.hom.hom.range, f.hom (e.symm y) = y.val := fun y ↦
      congr_arg Subtype.val (e.apply_symm_apply y)
    refine ⟨{
      Z := Z
      g := g
      w := hw
      isLimit := KernelFork.IsLimit.ofι f hw
        (fun {W} k hk ↦ by
          have hmem : ∀ w : W.obj, k.hom w ∈ f.hom.hom.range := fun w ↦ by
            have := congr_arg (fun φ : W ⟶ Z ↦ φ.hom w) hk
            change (QuotientAddGroup.mk' f.hom.hom.range) (k.hom w) = 0 at this
            rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at this
          let k' : W.obj →+ f.hom.hom.range := k.hom.hom.codRestrict f.hom.hom.range hmem
          exact torsionFreeGrpProperty.homMk (AddCommGrpCat.ofHom (e.symm.toAddMonoidHom.comp k')))
        (fun {W} k hk ↦ by
          ext w
          exact he_apply _)
        (fun {W} k hk m hm ↦ by
          ext w
          apply hinj
          have hw' := congr_arg (fun φ : W ⟶ N ↦ φ.hom w) hm
          change f.hom (m.hom w) = f.hom (e.symm ⟨k.hom w, _⟩)
          rw [he_apply]
          exact hw') }⟩

private lemma grp_epi_iff {M N : TorsionFreeAddCommGrp} (f : M ⟶ N) :
    Epi f ↔ ∀ y : N.obj, ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ f.hom.hom.range := by
  refine ⟨fun _ y ↦ ?_, fun hy ↦ ⟨fun {T} g₁ g₂ hg ↦ ?_⟩⟩
  · have hcomp : f ≫ grpCokernelπ f = f ≫ 0 := by simp [grpCokernel_condition]
    have h0 : grpCokernelπ f = 0 := (cancel_epi f).1 hcomp
    have hy0 : (grpCokernelπ f).hom y = 0 :=
      congr_arg (fun φ : N ⟶ grpCokernelObj f ↦ φ.hom y) h0
    change QuotientAddGroup.mk' (AddCommGroup.torsion (N.obj ⧸ f.hom.hom.range))
      (QuotientAddGroup.mk' f.hom.hom.range y) = 0 at hy0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hy0
    obtain ⟨n, hn, hny⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp hy0
    refine ⟨(n : ℤ), by omega, ?_⟩
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      ← natCast_zsmul] at hny
    exact hny
  · ext y
    obtain ⟨n, hn, x, hx⟩ := hy y
    have hT : IsAddTorsionFree T.obj := T.property
    have hdiff : n • (g₁.hom y - g₂.hom y) = 0 := by
      calc
        n • (g₁.hom y - g₂.hom y) = g₁.hom (n • y) - g₂.hom (n • y) := by
          simp [smul_sub, map_zsmul]
        _ = g₁.hom (f.hom x) - g₂.hom (f.hom x) := by rw [← hx]
        _ = (f ≫ g₁).hom x - (f ≫ g₂).hom x := rfl
        _ = 0 := by rw [hg, sub_self]
    exact sub_eq_zero.mp ((IsAddTorsionFree.zsmul_eq_zero_iff.mp hdiff).resolve_right hn)

private instance : IsLeftQuasiAbelian TorsionFreeAddCommGrp where
  normalEpi_of_isPullback_of_normalEpi {A B D E a b c d} hp hd := by
    have hsurj : Function.Surjective d.hom := (grp_nonempty_normalEpi_iff d).mp hd
    have hd_epi : Epi d.hom := (AddCommGrpCat.epi_iff_surjective d.hom).mpr hsurj
    have hp_grp : IsPullback a.hom b.hom c.hom d.hom :=
      IsPullback.of_isLimit
        (isLimitPullbackConeMapOfIsLimit torsionFreeGrpProperty.ι hp.w hp.isLimit)
    have ha_epi : Epi a.hom := Abelian.epi_fst_of_isLimit _ _ hp_grp.isLimit
    exact (grp_nonempty_normalEpi_iff a).mpr ((AddCommGrpCat.epi_iff_surjective a.hom).mp ha_epi)

private instance : IsRightQuasiAbelian TorsionFreeAddCommGrp where
  normalMono_of_isPushout_of_normalMono {A B D E a b c d} hp ha := by
    obtain ⟨hainj, hapure⟩ := (grp_nonempty_normalMono_iff a).mp ha
    let u : A ⟶ B ⊞ D := biprod.lift a b
    let v : B ⊞ D ⟶ E := biprod.desc c (-d)
    have hcok : IsColimit (CokernelCofork.ofπ v
        ((biprod_lift_desc_neg_eq_zero_iff a b c d).mpr hp.w)) :=
      IsPushout.isColimitCokernelCofork hp
    let BD := B ⊞ D
    have hQ : IsAddTorsionFree (BD.obj ⧸ u.hom.hom.range) := by
      refine ⟨fun n hn q₁ q₂ _ hnq ↦ ?_⟩
      obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₁
      obtain ⟨y₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₂
      rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      let y : BD.obj := y₁ - y₂
      have hy_tor : (n : ℤ) • y ∈ u.hom.hom.range := by
        have hq : QuotientAddGroup.mk' u.hom.hom.range ((n : ℤ) • y) = 0 := by
          rw [map_zsmul, natCast_zsmul, map_sub, smul_sub, hnq, sub_self]
        rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq
      obtain ⟨z, hz⟩ := hy_tor
      have hz1 : a.hom z = (n : ℤ) • ((biprod.fst : BD ⟶ B).hom y) := by
        calc
          a.hom z = (biprod.lift a b ≫ biprod.fst).hom z := by rw [biprod.lift_fst]
          _ = (biprod.fst : BD ⟶ B).hom (u.hom z) := rfl
          _ = (biprod.fst : BD ⟶ B).hom ((n : ℤ) • y) := by rw [hz]
          _ = (n : ℤ) • ((biprod.fst : BD ⟶ B).hom y) := map_zsmul _ _ _
      have hz2 : b.hom z = (n : ℤ) • ((biprod.snd : BD ⟶ D).hom y) := by
        calc
          b.hom z = (biprod.lift a b ≫ biprod.snd).hom z := by rw [biprod.lift_snd]
          _ = (biprod.snd : BD ⟶ D).hom (u.hom z) := rfl
          _ = (biprod.snd : BD ⟶ D).hom ((n : ℤ) • y) := by rw [hz]
          _ = (n : ℤ) • ((biprod.snd : BD ⟶ D).hom y) := map_zsmul _ _ _
      obtain ⟨z₀, hz₀⟩ := hapure (n : ℤ) ((biprod.fst : BD ⟶ B).hom y) (by omega) ⟨z, hz1⟩
      have haz : a.hom ((n : ℤ) • z₀) = a.hom z := by rw [map_zsmul, hz₀, hz1]
      have hzz₀ : (n : ℤ) • z₀ = z := hainj haz
      have hbz : b.hom z₀ = (biprod.snd : BD ⟶ D).hom y := by
        have hD : IsAddTorsionFree D.obj := D.property
        have hsub : (n : ℤ) • (b.hom z₀ - (biprod.snd : BD ⟶ D).hom y) = 0 := by
          rw [smul_sub, ← map_zsmul, hzz₀, hz2, sub_self]
        exact sub_eq_zero.mp
          ((IsAddTorsionFree.zsmul_eq_zero_iff.mp hsub).resolve_right (by omega))
      refine ⟨z₀, ?_⟩
      let φ₁ : AddCommGrpCat.of ℤ ⟶ BD.obj := AddCommGrpCat.ofHom (zmultiplesHom BD.obj (u.hom z₀))
      let φ₂ : AddCommGrpCat.of ℤ ⟶ BD.obj := AddCommGrpCat.ofHom (zmultiplesHom BD.obj y)
      have hlim := isLimitOfPreserves torsionFreeGrpProperty.ι (BinaryBiproduct.isLimit B D)
      have hfst : (biprod.fst : BD ⟶ B).hom (u.hom z₀) = (biprod.fst : BD ⟶ B).hom y := by
        change (biprod.lift a b ≫ biprod.fst).hom z₀ = _
        rw [biprod.lift_fst]
        exact hz₀
      have hsnd : (biprod.snd : BD ⟶ D).hom (u.hom z₀) = (biprod.snd : BD ⟶ D).hom y := by
        change (biprod.lift a b ≫ biprod.snd).hom z₀ = _
        rw [biprod.lift_snd]
        exact hbz
      have hφ : φ₁ = φ₂ := by
        apply hlim.hom_ext
        rintro ⟨_ | _⟩
        · ext
          simpa [φ₁, φ₂] using hfst
        · ext
          simpa [φ₁, φ₂] using hsnd
      simpa [φ₁, φ₂] using congr_arg (fun φ : AddCommGrpCat.of ℤ ⟶ BD.obj ↦ φ.hom (1 : ℤ)) hφ
    let Q : TorsionFreeAddCommGrp := ⟨AddCommGrpCat.of (BD.obj ⧸ u.hom.hom.range), hQ⟩
    let πQ : BD ⟶ Q := torsionFreeGrpProperty.homMk (AddCommGrpCat.ofHom (QuotientAddGroup.mk' _))
    have hπQ_cond : u ≫ πQ = 0 := by
      ext z
      change (QuotientAddGroup.mk' u.hom.hom.range) (u.hom z) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨z, rfl⟩
    have hπQ_colim : IsColimit (CokernelCofork.ofπ πQ hπQ_cond) :=
      CokernelCofork.IsColimit.ofπ πQ hπQ_cond
        (fun {T} g hg ↦ by
          have hker : u.hom.hom.range ≤ g.hom.hom.ker := by
            rintro y ⟨z, rfl⟩
            exact congr_arg (fun φ : A ⟶ T ↦ φ.hom z) hg
          exact torsionFreeGrpProperty.homMk
            (AddCommGrpCat.ofHom (QuotientAddGroup.lift u.hom.hom.range g.hom.hom hker)))
        (fun {T} g hg ↦ by ext y; rfl)
        (fun {T} g hg m hm ↦ by
          ext y
          exact congr_arg (fun φ : BD ⟶ T ↦ φ.hom y) hm)
    let iso : Q ≅ E := IsColimit.coconePointUniqueUpToIso hπQ_colim hcok
    have hiso : πQ ≫ iso.hom = v :=
      IsColimit.comp_coconePointUniqueUpToIso_hom hπQ_colim hcok .one
    have hv_surj : Function.Surjective v.hom := by
      rw [← hiso]
      have h1 : Function.Surjective πQ.hom := QuotientAddGroup.mk'_surjective _
      have h2 : Function.Surjective iso.hom.hom :=
        (AddCommGrpCat.epi_iff_surjective iso.hom.hom).mp inferInstance
      exact h2.comp h1
    have hv_ker : ∀ y : BD.obj, v.hom y = 0 ↔ y ∈ u.hom.hom.range := fun y ↦ by
      rw [← hiso]
      constructor
      · intro hy
        have hπ0 : πQ.hom y = 0 := ((AddCommGrpCat.mono_iff_injective iso.hom.hom).mp inferInstance)
          (by simpa using hy)
        change QuotientAddGroup.mk' u.hom.hom.range y = 0 at hπ0
        rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hπ0
      · rintro ⟨z, rfl⟩
        have hπ0 : πQ.hom (u.hom z) = 0 := by
          change QuotientAddGroup.mk' u.hom.hom.range (u.hom z) = 0
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
          exact ⟨z, rfl⟩
        change iso.hom.hom (πQ.hom (u.hom z)) = 0
        rw [hπ0, map_zero]
    refine (grp_nonempty_normalMono_iff d).mpr ⟨?_, fun n e hn ⟨y₀, hy₀⟩ ↦ ?_⟩
    · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro y hy
      rw [AddMonoidHom.mem_ker] at hy
      have hv0 : v.hom ((biprod.inr : D ⟶ BD).hom y) = 0 := by
        have h1 : (biprod.inr : D ⟶ BD) ≫ v = -d := by simp [v]
        have h2 := congr_arg (fun φ : D ⟶ E ↦ φ.hom y) h1
        change v.hom ((biprod.inr : D ⟶ BD).hom y) = -d.hom y at h2
        rw [h2, hy, neg_zero]
      obtain ⟨z, hz⟩ := (hv_ker _).mp hv0
      have haz : a.hom z = 0 := by
        calc
          a.hom z = (biprod.lift a b ≫ biprod.fst).hom z := by rw [biprod.lift_fst]
          _ = (biprod.fst : BD ⟶ B).hom (u.hom z) := rfl
          _ = (biprod.fst : BD ⟶ B).hom ((biprod.inr : D ⟶ BD).hom y) := by rw [hz]
          _ = (biprod.inr ≫ (biprod.fst : BD ⟶ B)).hom y := rfl
          _ = 0 := by simp
      have hz0 : z = 0 := hainj (by simpa using haz)
      have hbz : b.hom z = y := by
        calc
          b.hom z = (biprod.lift a b ≫ biprod.snd).hom z := by rw [biprod.lift_snd]
          _ = (biprod.snd : BD ⟶ D).hom (u.hom z) := rfl
          _ = (biprod.snd : BD ⟶ D).hom ((biprod.inr : D ⟶ BD).hom y) := by rw [hz]
          _ = (biprod.inr ≫ (biprod.snd : BD ⟶ D)).hom y := rfl
          _ = y := by simp
      rw [← hbz, hz0, map_zero]
      rfl
    · obtain ⟨w, hw⟩ := hv_surj e
      let x : B.obj := (biprod.fst : BD ⟶ B).hom w
      let y : D.obj := (biprod.snd : BD ⟶ D).hom w
      have hbd : w = (biprod.inl : B ⟶ BD).hom x + (biprod.inr : D ⟶ BD).hom y := by
        have h1 := congr_arg (fun φ : BD ⟶ BD ↦ φ.hom w) (biprod.total (X := B) (Y := D))
        have h2 : (biprod.fst ≫ biprod.inl : BD ⟶ BD).hom w +
            (biprod.snd ≫ biprod.inr : BD ⟶ BD).hom w = w := h1
        exact h2.symm
      have hinl : v.hom ((biprod.inl : B ⟶ BD).hom x) = c.hom x := by
        have := congr_arg (fun φ : B ⟶ E ↦ φ.hom x) (biprod.inl_desc c (-d))
        exact this
      have hinr : ∀ y' : D.obj, v.hom ((biprod.inr : D ⟶ BD).hom y') = -d.hom y' := fun y' ↦ by
        have := congr_arg (fun φ : D ⟶ E ↦ φ.hom y') (biprod.inr_desc c (-d))
        exact this
      have he_eq : c.hom x - d.hom y = e := by
        calc
          c.hom x - d.hom y = v.hom ((biprod.inl : B ⟶ BD).hom x) +
              v.hom ((biprod.inr : D ⟶ BD).hom y) := by rw [hinl, hinr y, sub_eq_add_neg]
          _ = v.hom w := by rw [← map_add, ← hbd]
          _ = e := hw
      have hvy0 : v.hom (n • w + (biprod.inr : D ⟶ BD).hom y₀) = 0 := by
        rw [map_add, map_zsmul, hw, hinr y₀, hy₀, add_neg_cancel]
      obtain ⟨z, hz⟩ := (hv_ker _).mp hvy0
      have haz : a.hom z = n • x := by
        calc
          a.hom z = (biprod.lift a b ≫ biprod.fst).hom z := by rw [biprod.lift_fst]
          _ = (biprod.fst : BD ⟶ B).hom (u.hom z) := rfl
          _ = (biprod.fst : BD ⟶ B).hom (n • w + (biprod.inr : D ⟶ BD).hom y₀) := by rw [hz]
          _ = n • x + (biprod.inr ≫ (biprod.fst : BD ⟶ B)).hom y₀ := by
              rw [map_add, map_zsmul]; rfl
          _ = n • x := by simp
      obtain ⟨z₀, hz₀⟩ := hapure n x hn ⟨z, haz⟩
      refine ⟨b.hom z₀ - y, ?_⟩
      have hcomm : d.hom (b.hom z₀) = c.hom (a.hom z₀) := by
        have := congr_arg (fun φ : A ⟶ E ↦ φ.hom z₀) hp.w
        exact this.symm
      rw [map_sub, hcomm, hz₀, he_eq]

private instance : IsQuasiAbelian TorsionFreeAddCommGrp where

private instance : IsLeftIntegral TorsionFreeAddCommGrp where
  epi_of_isPullback_of_epi {A B D E a b c d} hp hd := by
    have hdepi := (grp_epi_iff d).mp hd
    refine (grp_epi_iff a).mpr fun x ↦ ?_
    obtain ⟨n, hn, y, hy⟩ := hdepi (c.hom x)
    have hw : a.hom ≫ c.hom = b.hom ≫ d.hom := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
        hp.w]
    have hlim : IsLimit (PullbackCone.mk a.hom b.hom hw) :=
      isLimitPullbackConeMapOfIsLimit torsionFreeGrpProperty.ι hp.w hp.isLimit
    let φ₁ : AddCommGrpCat.of ℤ ⟶ B.obj := AddCommGrpCat.ofHom (zmultiplesHom B.obj (n • x))
    let φ₂ : AddCommGrpCat.of ℤ ⟶ D.obj := AddCommGrpCat.ofHom (zmultiplesHom D.obj y)
    have hcond : φ₁ ≫ c.hom = φ₂ ≫ d.hom := by
      ext
      simp only [φ₁, φ₂, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
        AddCommGrpCat.hom_ofHom, zmultiplesHom_apply, map_zsmul]
      rw [hy]
    let ψ := PullbackCone.IsLimit.lift hlim φ₁ φ₂ hcond
    have hψa : ψ ≫ a.hom = φ₁ := PullbackCone.IsLimit.lift_fst hlim φ₁ φ₂ hcond
    refine ⟨n, hn, ψ.hom (1 : ℤ), ?_⟩
    simpa [φ₁] using congr_arg (fun φ : AddCommGrpCat.of ℤ ⟶ B.obj ↦ φ.hom (1 : ℤ)) hψa

private instance : IsSemiAbelian TorsionFreeAddCommGrp :=
  isSemiAbelian_of_isQuasiAbelian

private instance : IsIntegral TorsionFreeAddCommGrp :=
  isIntegral_iff_isLeftIntegral.mpr inferInstance

private def torsionFreeGrpInt : TorsionFreeAddCommGrp :=
  ⟨AddCommGrpCat.of ℤ, inferInstanceAs (IsAddTorsionFree ℤ)⟩

private theorem isEmpty_abelian_torsionFreeAddCommGrp :
    IsEmpty (Abelian TorsionFreeAddCommGrp) := by
  refine ⟨fun hAb ↦ ?_⟩
  let f : torsionFreeGrpInt ⟶ torsionFreeGrpInt := 𝟙 torsionFreeGrpInt + 𝟙 torsionFreeGrpInt
  have hf_apply : ∀ z : ℤ, f.hom.hom z = z + z := fun _ ↦ rfl
  have hf_mono : Mono f :=
    torsionFreeGrpProperty.ι.mono_of_mono_map
      ((AddCommGrpCat.mono_iff_injective f.hom).mpr fun x y hxy ↦ by
        let x' : ℤ := x
        let y' : ℤ := y
        have heq : x' + x' = y' + y' := (hf_apply x').symm.trans (hxy.trans (hf_apply y'))
        change x' = y'
        omega)
  have hf_epi : Epi f := (grp_epi_iff f).mpr fun y ↦
    ⟨2, by decide, y, by
      let y' : ℤ := y
      change f.hom.hom y' = (2 : ℤ) • y'
      rw [hf_apply y', two_zsmul]⟩
  have hf_iso : IsIso f :=
    (nonempty_abelian_iff_forall_isIso_of_mono_of_epi.mp ⟨hAb⟩) f hf_mono hf_epi
  let one : ℤ := 1
  let k : ℤ := (inv f).hom.hom one
  have h1 : f.hom.hom k = one :=
    congr_arg (fun φ : torsionFreeGrpInt ⟶ torsionFreeGrpInt ↦ φ.hom.hom one)
      (IsIso.inv_hom_id f)
  have h2 : k + k = 1 := (hf_apply k).symm.trans h1
  omega

/-- The object property on `ModuleCat.{0} ℤ` selecting torsion-free abelian groups. -/
@[expose] def torsionFreeProperty : ObjectProperty (ModuleCat.{0} ℤ) :=
  fun M ↦ IsAddTorsionFree M

/-- Definitional characterization of `torsionFreeProperty`. -/
@[simp]
lemma torsionFreeProperty_iff (M : ModuleCat.{0} ℤ) :
    torsionFreeProperty M ↔ IsAddTorsionFree M := Iff.rfl

/-- The full subcategory of torsion-free abelian groups inside `ModuleCat.{0} ℤ`. -/
abbrev TorsionFreeAb : Type 1 := torsionFreeProperty.FullSubcategory

private noncomputable def torsionFreeEquiv : TorsionFreeAb ≌ TorsionFreeAddCommGrp :=
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let e := F.asEquivalence
  { functor :=
      { obj := fun M ↦ ⟨F.obj M.obj, M.property⟩
        map := fun f ↦ torsionFreeGrpProperty.homMk (F.map f.hom) }
    inverse :=
      { obj := fun G ↦ ⟨e.inverse.obj G.obj, by
          have : IsAddTorsionFree ((𝟭 AddCommGrpCat.{0}).obj G.obj) := G.property
          exact isAddTorsionFree_of_injective (e.counitIso.hom.app G.obj).hom
            ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)⟩
        map := fun f ↦ torsionFreeProperty.homMk (e.inverse.map f.hom)
        map_id := fun G ↦ by ext1; exact e.inverse.map_id G.obj
        map_comp := fun f g ↦ by ext1; exact e.inverse.map_comp f.hom g.hom }
    unitIso := NatIso.ofComponents (fun M ↦ torsionFreeProperty.isoMk (e.unitIso.app M.obj))
      (fun f ↦ by ext1; exact e.unitIso.hom.naturality f.hom)
    counitIso := NatIso.ofComponents (fun G ↦ torsionFreeGrpProperty.isoMk (e.counitIso.app G.obj))
      (fun f ↦ by ext1; exact e.counitIso.hom.naturality f.hom)
    functor_unitIso_comp := fun M ↦ by
      ext1
      exact e.functor_unitIso_comp M.obj }

/-- `TorsionFreeAb` is preabelian. -/
instance instIsPreabelianTorsionFreeAb : IsPreabelian TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isPreabelian torsionFreeEquiv.symm

/-- `TorsionFreeAb` is left quasi-abelian. -/
instance instIsLeftQuasiAbelianTorsionFreeAb : IsLeftQuasiAbelian TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isLeftQuasiAbelian torsionFreeEquiv.symm

/-- `TorsionFreeAb` is right quasi-abelian. -/
instance instIsRightQuasiAbelianTorsionFreeAb : IsRightQuasiAbelian TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isRightQuasiAbelian torsionFreeEquiv.symm

/-- `TorsionFreeAb` is quasi-abelian. -/
instance instIsQuasiAbelianTorsionFreeAb : IsQuasiAbelian TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isQuasiAbelian torsionFreeEquiv.symm

/-- `TorsionFreeAb` is left integral. -/
instance instIsLeftIntegralTorsionFreeAb : IsLeftIntegral TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isLeftIntegral torsionFreeEquiv.symm

/-- `TorsionFreeAb` is right integral. -/
instance instIsRightIntegralTorsionFreeAb : IsRightIntegral TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isRightIntegral torsionFreeEquiv.symm

/-- `TorsionFreeAb` is Rump semi-abelian. -/
instance instIsSemiAbelianTorsionFreeAb : IsSemiAbelian TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isSemiAbelian torsionFreeEquiv.symm

/-- `TorsionFreeAb` is integral. -/
instance instIsIntegralTorsionFreeAb : IsIntegral TorsionFreeAb :=
  PaperLib.CategoryTheory.Equivalence.isIntegral torsionFreeEquiv.symm

/-- The nontrivial integer object in `TorsionFreeAb`. -/
@[expose] def torsionFreeInt : TorsionFreeAb :=
  ⟨ModuleCat.of ℤ ℤ, inferInstanceAs (IsAddTorsionFree ℤ)⟩

@[simp]
lemma torsionFreeInt_obj : torsionFreeInt.obj = ModuleCat.of ℤ ℤ := rfl

/-- `TorsionFreeAb` has nontrivial endomorphism group on `torsionFreeInt`. -/
lemma torsionFreeInt_nontrivial : Nontrivial (torsionFreeInt ⟶ torsionFreeInt) :=
  ⟨⟨𝟙 torsionFreeInt, 0, fun h ↦ by
    have := congr_arg (fun φ : torsionFreeInt ⟶ torsionFreeInt ↦ φ.hom (1 : ℤ)) h
    change (1 : ℤ) = 0 at this
    omega⟩⟩

/-- `TorsionFreeAb` is not abelian (witnessed by `2 • 𝟙 ℤ`). -/
theorem isEmpty_abelian_torsionFreeAb : IsEmpty (Abelian TorsionFreeAb) := by
  refine ⟨fun hAb ↦ isEmpty_abelian_torsionFreeAddCommGrp.false ?_⟩
  have : Abelian TorsionFreeAb := hAb
  exact abelianOfEquivalence torsionFreeEquiv.symm.functor

end TorsionFreeAbelianGroups

end Witnesses

end CategoryTheory.Preabelian

end PaperLib
