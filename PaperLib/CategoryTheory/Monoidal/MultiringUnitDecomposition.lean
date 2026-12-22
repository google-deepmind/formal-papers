/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.MultiringCategory
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Semisimple Decomposition of the Unit Object in a Multiring Category with Left Duals

This module proves Theorem 4.3.8 of Etingof–Gelaki–Nikshych–Ostrik (*Tensor Categories*, AMS 2015)
and the induced Peirce component decomposition of a multiring category with left duals (in
Mathlib's convention, `RightRigidCategory A`, where `Xᘁ` carries `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ A` and
`η_ X Xᘁ : 𝟙_ A ⟶ X ⊗ Xᘁ`), using only standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition`: finite direct-sum decomposition
  `𝟙_ A ≅ ⨁ summand` of the tensor unit into pairwise non-isomorphic simple objects.
* `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.incl`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.proj`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.idem`: canonical summand inclusions,
  projections, and idempotents in `End (𝟙_ A)`.
* `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.componentObj`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.component`: Peirce component objects
  `(1_i ⊗ X) ⊗ 1_j` and component subcategories `A_{i,j}`.
* `PaperLib.CategoryTheory.MultiringUnit.unitDecompositionFGModule`: concrete unit decomposition
  on `FGModuleCat k`.

## Main results

* `PaperLib.CategoryTheory.MultiringUnit.isZero_tensor_of_shortExact_unit_left`,
  `PaperLib.CategoryTheory.MultiringUnit.isZero_tensor_of_shortExact_unit_right`: for any short
  exact sequence `0 ⟶ X ⟶ 𝟙_ A ⟶ Y ⟶ 0` in an abelian biexact monoidal preadditive category,
  `IsZero (X ⊗ Y)` and `IsZero (Y ⊗ X)`.
* `PaperLib.CategoryTheory.MultiringUnit.isSplitMono_of_mono_to_unit`,
  `PaperLib.CategoryTheory.MultiringUnit.isSplitEpi_of_epi_from_unit`,
  `PaperLib.CategoryTheory.MultiringUnit.unit_iso_biprod_of_mono`: when `A` also has left duals
  (`RightRigidCategory A`), every monomorphism `X ⟶ 𝟙_ A` splits, every epimorphism `𝟙_ A ⟶ Y`
  splits, and `𝟙_ A ≅ X ⊞ cokernel i`.
* `PaperLib.CategoryTheory.MultiringUnit.simple_unit_of_isRingCategory`: in a ring category with
  left duals, the tensor unit `𝟙_ A` is simple (EGNO Theorem 4.3.8(1)).
* `PaperLib.CategoryTheory.MultiringUnit.exists_unitDecomposition`: existence of a finite
  semisimple unit decomposition whenever `IsFiniteLengthObject (𝟙_ A)` (EGNO Theorem 4.3.8(2)).
* `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.tensor_eq_zero_of_ne`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.tensorSelfIso`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.idem_mul_idem`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.idem_mul_of_ne`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.sum_idem`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.isPrimitiveIdempotent_idem`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.imageIdemIso`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.rightDualSummandIso`: orthogonality,
  idempotence, primitivity in `End (𝟙_ A)`, image identification, and self-duality
  `(summand i)ᘁ ≅ summand i`.
* `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.peirceIso`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.component_iff_iso`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.component_componentObj`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.component_rightDual`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.isZero_tensor_componentObj_left`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.isZero_tensor_componentObj_right`,
  `PaperLib.CategoryTheory.MultiringUnit.UnitDecomposition.component_isSerreClass`: Peirce
  decomposition `X ≅ ⨁ (i, j), (1_i ⊗ X) ⊗ 1_j`, duality `A_{i,j}ᘁ ⊆ A_{j,i}`, and Serre-class
  closure.

## References

* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs, vol. 205, American Mathematical Society, 2015, Section 4.3, Theorem 4.3.8,
  `doi:10.1090/surv/205`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`.
* Zhenbang Zuo, Gongxiang Liu, *Quotient Category of a Multiring Category*, arXiv:2403.06244
  (2024) (source licensed under CC BY 4.0).

## Tags

multiring category, ring category, tensor unit, simple object, Peirce decomposition, Serre class
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject

namespace PaperLib.CategoryTheory.MultiringUnit

local instance instMultiringUnitHasFiniteBiproducts (C : Type*) [Category* C] [Abelian C] :
    HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

/-! ### Unit-subobject splitting -/

section UnitSplitting

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [MonoidalPreadditive A] [IsBiexactMonoidal A]

omit [IsBiexactMonoidal A] in
private lemma whiskerLeft_sum {ι : Type*} (s : Finset ι) (X : A) {Y Z : A}
    (f : ι → (Y ⟶ Z)) : X ◁ (∑ i ∈ s, f i) = ∑ i ∈ s, X ◁ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidalPreadditive.whiskerLeft_add, ih]

omit [IsBiexactMonoidal A] in
private lemma sum_whiskerRight {ι : Type*} (s : Finset ι) {X Y : A} (Z : A)
    (f : ι → (X ⟶ Y)) : (∑ i ∈ s, f i) ▷ Z = ∑ i ∈ s, f i ▷ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidalPreadditive.add_whiskerRight, ih]

omit [MonoidalPreadditive A] in
/-- In an abelian biexact monoidal category, for any short exact sequence
`0 ⟶ X ⟶ 𝟙_ A ⟶ Y ⟶ 0`, the tensor product `X ⊗ Y` is zero. -/
theorem isZero_tensor_of_shortExact_unit_left
    {S : ShortComplex A} (hS : S.ShortExact) (hunit : S.X₂ = 𝟙_ A) :
    IsZero (S.X₁ ⊗ S.X₃) := by
  let e : S.X₂ ≅ 𝟙_ A := eqToIso hunit
  let f : S.X₁ ⟶ 𝟙_ A := S.f ≫ e.hom
  let g : 𝟙_ A ⟶ S.X₃ := e.inv ≫ S.g
  have hfg : f ≫ g = 0 := by simp [f, g, S.zero]
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have : Mono f := mono_comp _ _
  have : Epi g := epi_comp _ _
  have : PreservesFiniteColimits (tensorLeft S.X₁) :=
    IsBiexactMonoidal.preservesFiniteColimits_tensorLeft S.X₁
  have : PreservesFiniteLimits (tensorRight S.X₃) :=
    IsBiexactMonoidal.preservesFiniteLimits_tensorRight S.X₃
  have hcomp : (S.X₁ ◁ g) ≫ (f ▷ S.X₃) = 0 := by
    rw [← cancel_mono (λ_ S.X₃).hom, zero_comp]
    rw [← tensorHom_def', tensorHom_def, Category.assoc]
    rw [leftUnitor_naturality, ← Category.assoc, unitors_equal,
      rightUnitor_naturality, Category.assoc, hfg, comp_zero]
  have : Epi (S.X₁ ◁ g) := inferInstanceAs (Epi ((tensorLeft S.X₁).map g))
  have : Mono (f ▷ S.X₃) := inferInstanceAs (Mono ((tensorRight S.X₃).map f))
  have hzero_r : f ▷ S.X₃ = 0 := by
    rw [← cancel_epi (S.X₁ ◁ g), comp_zero]
    exact hcomp
  have hzero_id : (𝟙 (S.X₁ ⊗ S.X₃)) = 0 := by
    rw [← cancel_mono (f ▷ S.X₃), Category.id_comp, zero_comp, hzero_r]
  exact (IsZero.iff_id_eq_zero _).mpr hzero_id

omit [MonoidalPreadditive A] in
/-- In an abelian biexact monoidal category, for any short exact sequence
`0 ⟶ X ⟶ 𝟙_ A ⟶ Y ⟶ 0`, the tensor product `Y ⊗ X` is zero. -/
theorem isZero_tensor_of_shortExact_unit_right
    {S : ShortComplex A} (hS : S.ShortExact) (hunit : S.X₂ = 𝟙_ A) :
    IsZero (S.X₃ ⊗ S.X₁) := by
  let e : S.X₂ ≅ 𝟙_ A := eqToIso hunit
  let f : S.X₁ ⟶ 𝟙_ A := S.f ≫ e.hom
  let g : 𝟙_ A ⟶ S.X₃ := e.inv ≫ S.g
  have hfg : f ≫ g = 0 := by simp [f, g, S.zero]
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have : Mono f := mono_comp _ _
  have : Epi g := epi_comp _ _
  have : PreservesFiniteColimits (tensorRight S.X₁) :=
    IsBiexactMonoidal.preservesFiniteColimits_tensorRight S.X₁
  have : PreservesFiniteLimits (tensorLeft S.X₃) :=
    IsBiexactMonoidal.preservesFiniteLimits_tensorLeft S.X₃
  have hcomp : (g ▷ S.X₁) ≫ (S.X₃ ◁ f) = 0 := by
    rw [← cancel_mono (ρ_ S.X₃).hom, zero_comp]
    rw [← tensorHom_def, tensorHom_def', Category.assoc]
    rw [rightUnitor_naturality, ← Category.assoc, ← unitors_equal,
      leftUnitor_naturality, Category.assoc, hfg, comp_zero]
  have : Epi (g ▷ S.X₁) := inferInstanceAs (Epi ((tensorRight S.X₁).map g))
  have : Mono (S.X₃ ◁ f) := inferInstanceAs (Mono ((tensorLeft S.X₃).map f))
  have hzero_l : S.X₃ ◁ f = 0 := by
    rw [← cancel_epi (g ▷ S.X₁), comp_zero]
    exact hcomp
  have hzero_id : (𝟙 (S.X₃ ⊗ S.X₁)) = 0 := by
    rw [← cancel_mono (S.X₃ ◁ f), Category.id_comp, zero_comp, hzero_l]
  exact (IsZero.iff_id_eq_zero _).mpr hzero_id

private lemma mono_rightAdjointMate_of_epi
    {X Y : A} [HasRightDual X] [HasRightDual Y] (p : X ⟶ Y) [Epi p] : Mono (pᘁ) := by
  refine ⟨fun {Z} f g hfg ↦ ?_⟩
  have hsub : (f - g) ≫ pᘁ = 0 := by
    rw [Preadditive.sub_comp, hfg, sub_self]
  suffices h : f - g = 0 from sub_eq_zero.mp h
  have : PreservesFiniteColimits (tensorLeft Z) :=
    IsBiexactMonoidal.preservesFiniteColimits_tensorLeft Z
  have : Epi (Z ◁ p) := inferInstanceAs (Epi ((tensorLeft Z).map p))
  apply ExactPairing.rightHom_ext (X := Y) (Y := Yᘁ)
  rw [MonoidalPreadditive.zero_whiskerRight, zero_comp]
  rw [← cancel_epi (Z ◁ p), comp_zero]
  have h1 : (Z ◁ p) ≫ ((f - g) ▷ Y) = ((f - g) ▷ X) ≫ (Yᘁ ◁ p) := by
    rw [← tensorHom_def', ← tensorHom_def]
  rw [← Category.assoc, h1, Category.assoc, ← rightAdjointMate_comp_evaluation p,
    ← Category.assoc, ← comp_whiskerRight, hsub, MonoidalPreadditive.zero_whiskerRight, zero_comp]

omit [MonoidalCategory A] [MonoidalPreadditive A] [IsBiexactMonoidal A] in
private noncomputable def cokernelSectionOfRetract {X Y : A} {i : X ⟶ Y} {r : Y ⟶ X}
    (hir : i ≫ r = 𝟙 X) : cokernel i ⟶ Y :=
  cokernel.desc i (𝟙 Y - r ≫ i) <| by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hir, Category.id_comp, sub_self]

omit [MonoidalCategory A] [MonoidalPreadditive A] [IsBiexactMonoidal A] in
private lemma cokernel_π_comp_cokernelSectionOfRetract {X Y : A} {i : X ⟶ Y} {r : Y ⟶ X}
    (hir : i ≫ r = 𝟙 X) :
    cokernel.π i ≫ cokernelSectionOfRetract hir = 𝟙 Y - r ≫ i :=
  cokernel.π_desc _ _ _

omit [MonoidalCategory A] [MonoidalPreadditive A] [IsBiexactMonoidal A] in
private lemma cokernelSectionOfRetract_comp_π {X Y : A} {i : X ⟶ Y} {r : Y ⟶ X}
    (hir : i ≫ r = 𝟙 X) :
    cokernelSectionOfRetract hir ≫ cokernel.π i = 𝟙 (cokernel i) := by
  rw [← cancel_epi (cokernel.π i), ← Category.assoc,
    cokernel_π_comp_cokernelSectionOfRetract hir, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, cokernel.condition i, comp_zero, sub_zero, Category.comp_id]

omit [MonoidalCategory A] [MonoidalPreadditive A] [IsBiexactMonoidal A] in
private noncomputable def isoBiprodCokernelOfRetract {X Y : A} {i : X ⟶ Y} {r : Y ⟶ X}
    (hir : i ≫ r = 𝟙 X) : Y ≅ X ⊞ cokernel i :=
  TauCeti.isoBiprodOfRetracts i r (cokernelSectionOfRetract hir) (cokernel.π i) hir
    (cokernelSectionOfRetract_comp_π hir)
    (by rw [cokernel_π_comp_cokernelSectionOfRetract hir, add_sub_cancel])

/-- In an abelian biexact monoidal preadditive category with left duals (`RightRigidCategory A`),
every monomorphism `i : X ⟶ 𝟙_ A` splits (`IsSplitMono i`). -/
theorem isSplitMono_of_mono_to_unit [RightRigidCategory A]
    {X : A} (i : X ⟶ 𝟙_ A) [Mono i] : IsSplitMono i := by
  -- Step 1: Form `0 → X → 𝟙_ A → Y → 0` and dualize `p : 𝟙_ A ↠ Y` to `j = pᘁ : Yᘁ ↪ 𝟙_ A`.
  let Y : A := cokernel i
  let p : 𝟙_ A ⟶ Y := cokernel.π i
  let S : ShortComplex A := ShortComplex.mk i p (cokernel.condition i)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
  have hXY : IsZero (X ⊗ Y) := isZero_tensor_of_shortExact_unit_left hS rfl
  let j : Yᘁ ⟶ 𝟙_ A := @rightAdjointMate A _ _ (𝟙_ A) Y hasRightDualUnit _ p
  have : Mono j := @mono_rightAdjointMate_of_epi A _ _ _ _ _ (𝟙_ A) Y hasRightDualUnit _ p _
  let W : A := cokernel j
  let q : 𝟙_ A ⟶ W := cokernel.π j
  let S' : ShortComplex A := ShortComplex.mk j q (cokernel.condition j)
  have hS' : S'.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel j) inferInstance inferInstance
  have hWY : IsZero (W ⊗ Yᘁ) := isZero_tensor_of_shortExact_unit_right hS' rfl
  -- Step 2: Show `i ≫ q : X ⟶ W` is a monomorphism via `K ⊗ Y ↪ X ⊗ Y = 0`.
  have hmono_iq : Mono (i ≫ q) := by
    apply Preadditive.mono_of_kernel_zero
    let K : A := kernel (i ≫ q)
    let k : K ⟶ X := kernel.ι (i ≫ q)
    have hk_zero : (k ≫ i) ≫ q = 0 := by
      rw [Category.assoc]
      exact kernel.condition (i ≫ q)
    have hK_fac : ∃ h : K ⟶ Yᘁ, h ≫ j = k ≫ i := by
      have hlim := hS'.fIsKernel
      exact ⟨hlim.lift (KernelFork.ofι (k ≫ i) hk_zero),
        hlim.fac (KernelFork.ofι (k ≫ i) hk_zero) WalkingParallelPair.zero⟩
    obtain ⟨h, hh⟩ := hK_fac
    have : PreservesFiniteLimits (tensorRight Y) :=
      IsBiexactMonoidal.preservesFiniteLimits_tensorRight Y
    have : Mono (k ▷ Y) := inferInstanceAs (Mono ((tensorRight Y).map k))
    have hKY : IsZero (K ⊗ Y) := hXY.of_mono (k ▷ Y)
    have hh_zero : h = 0 := by
      have h1 : (tensorRightHomEquiv K Y (Yᘁ) (𝟙_ A)).symm (h ≫ (λ_ (Yᘁ)).inv) = 0 :=
        hKY.eq_of_src _ _
      have h2 : h ≫ (λ_ (Yᘁ)).inv = 0 := by
        apply (tensorRightHomEquiv K Y (Yᘁ) (𝟙_ A)).symm.injective
        rw [h1]
        simp [tensorRightHomEquiv]
      rw [← cancel_mono (λ_ (Yᘁ)).inv, zero_comp]
      exact h2
    have hki : k ≫ i = 0 := by rw [← hh, hh_zero, zero_comp]
    rw [← cancel_mono i, zero_comp]
    exact hki
  -- Step 3: Show `i ≫ q : X ⟶ W` is an epimorphism via `W ⊗ Yᘁ ↠ C ⊗ Yᘁ = 0`.
  have hepi_iq : Epi (i ≫ q) := by
    apply Preadditive.epi_of_cokernel_zero
    let C : A := cokernel (i ≫ q)
    let π : W ⟶ C := cokernel.π (i ≫ q)
    have hqπ_fac : ∃ u : Y ⟶ C, p ≫ u = q ≫ π := by
      refine ⟨cokernel.desc i (q ≫ π) ?_, cokernel.π_desc _ _ _⟩
      rw [← Category.assoc]
      exact cokernel.condition (i ≫ q)
    obtain ⟨u, hu⟩ := hqπ_fac
    have : PreservesFiniteColimits (tensorRight (Yᘁ)) :=
      IsBiexactMonoidal.preservesFiniteColimits_tensorRight (Yᘁ)
    have : Epi (π ▷ (Yᘁ)) := inferInstanceAs (Epi ((tensorRight (Yᘁ)).map π))
    have hCY : IsZero (C ⊗ Yᘁ) := hWY.of_epi (π ▷ (Yᘁ))
    have hu_zero : u = 0 := by
      have h1 : tensorRightHomEquiv (𝟙_ A) Y (Yᘁ) C ((λ_ Y).hom ≫ u) = 0 :=
        hCY.eq_of_tgt _ _
      have h2 : (λ_ Y).hom ≫ u = 0 := by
        apply (tensorRightHomEquiv (𝟙_ A) Y (Yᘁ) C).injective
        rw [h1]
        simp [tensorRightHomEquiv]
      rw [← cancel_epi (λ_ Y).hom, comp_zero]
      exact h2
    have hqπ : q ≫ π = 0 := by rw [← hu, hu_zero, comp_zero]
    rw [← cancel_epi q, comp_zero]
    exact hqπ
  -- Step 4: Invert `i ≫ q` to obtain a retraction `q ≫ (i ≫ q)⁻¹` of `i`.
  have hiso : IsIso (i ≫ q) := isIso_of_mono_of_epi (i ≫ q)
  exact ⟨⟨{ retraction := q ≫ inv (i ≫ q), id := by rw [← Category.assoc, IsIso.hom_inv_id] }⟩⟩

/-- Dually, in an abelian biexact monoidal preadditive category with left duals
(`RightRigidCategory A`), every epimorphism `p : 𝟙_ A ⟶ Y` splits (`IsSplitEpi p`). -/
theorem isSplitEpi_of_epi_from_unit [RightRigidCategory A]
    {Y : A} (p : 𝟙_ A ⟶ Y) [Epi p] : IsSplitEpi p := by
  let k : kernel p ⟶ 𝟙_ A := kernel.ι p
  have : IsSplitMono k := isSplitMono_of_mono_to_unit k
  let r : 𝟙_ A ⟶ kernel p := retraction k
  have hkr : k ≫ r = 𝟙 (kernel p) := IsSplitMono.id k
  let S : ShortComplex A := ShortComplex.mk k p (kernel.condition p)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
  have hcolim := hS.gIsCokernel
  have hcond : k ≫ (𝟙 (𝟙_ A) - r ≫ k) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hkr, Category.id_comp, sub_self]
  let s : Y ⟶ 𝟙_ A := hcolim.desc (CokernelCofork.ofπ (𝟙 (𝟙_ A) - r ≫ k) hcond)
  have hps : p ≫ s = 𝟙 (𝟙_ A) - r ≫ k :=
    hcolim.fac (CokernelCofork.ofπ (𝟙 (𝟙_ A) - r ≫ k) hcond) WalkingParallelPair.one
  refine ⟨⟨{ section_ := s, id := ?_ }⟩⟩
  rw [← cancel_epi p, ← Category.assoc, hps, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, kernel.condition p, comp_zero, sub_zero, Category.comp_id]

/-- For any monomorphism `i : X ⟶ 𝟙_ A` in an abelian biexact monoidal preadditive category with
left duals, `𝟙_ A ≅ X ⊞ cokernel i`. -/
theorem unit_iso_biprod_of_mono [RightRigidCategory A]
    {X : A} (i : X ⟶ 𝟙_ A) [Mono i] : Nonempty (𝟙_ A ≅ X ⊞ cokernel i) := by
  have : IsSplitMono i := isSplitMono_of_mono_to_unit i
  exact ⟨isoBiprodCokernelOfRetract (IsSplitMono.id i)⟩

end UnitSplitting

/-! ### EGNO Theorem 4.3.8(1): Simplicity of the unit in a ring category -/

section RingUnitSimple

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- **EGNO Theorem 4.3.8(1)**: In a ring category with left duals (`RightRigidCategory A`), the
tensor unit `𝟙_ A` is a simple object. -/
theorem simple_unit_of_isRingCategory [IsRingCategory k A] [RightRigidCategory A] :
    Simple (𝟙_ A) := by
  have : IsBiexactMonoidal A := IsMultiringCategory.toIsBiexactMonoidal (k := k)
  refine ⟨fun {Y} f hf ↦ ?_⟩
  have hnz : ¬ IsZero (𝟙_ A) := IsRingCategory.not_isZero_unit (k := k) (A := A)
  have hind : Indecomposable (𝟙_ A) := IsRingCategory.indecomposable_unit (k := k) (A := A)
  constructor
  · intro hiso hf0
    apply hnz
    rw [IsZero.iff_id_eq_zero]
    have h1 : inv f ≫ f = 𝟙 (𝟙_ A) := IsIso.inv_hom_id f
    have h2 : inv f ≫ f = 0 := (congrArg (inv f ≫ ·) hf0).trans comp_zero
    exact h1.symm.trans h2
  · intro hf0
    have : IsSplitMono f := isSplitMono_of_mono_to_unit f
    let r : 𝟙_ A ⟶ Y := retraction f
    have hfr : f ≫ r = 𝟙 Y := IsSplitMono.id f
    have he_idem : (r ≫ f) ≫ (r ≫ f) = r ≫ f := by
      rw [Category.assoc, ← Category.assoc f r f, hfr, Category.id_comp]
    rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hind he_idem with h0 | h1
    · exfalso
      apply hf0
      rw [← Category.id_comp f, ← hfr, Category.assoc, h0, comp_zero]
    · exact ⟨⟨r, hfr, h1⟩⟩

end RingUnitSimple

/-! ### EGNO Theorem 4.3.8(2): Semisimple decomposition of the unit object -/

section UnitDecompositionDef

/-- A finite semisimple decomposition of the tensor unit `𝟙_ A` into pairwise non-isomorphic simple
direct summands. -/
structure UnitDecomposition (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A] where
  /-- The finite index type of simple summands of `𝟙_ A`. -/
  Idx : Type
  /-- Finiteness of the index type. -/
  [fintypeIdx : Fintype Idx]
  /-- Decidable equality on the index type. -/
  [decEqIdx : DecidableEq Idx]
  /-- The family of simple summands of `𝟙_ A`. -/
  summand : Idx → A
  /-- Each summand is a simple object. -/
  simple_summand : ∀ i, Simple (summand i)
  /-- Distinct summands are non-isomorphic. -/
  pairwise_not_iso : ∀ {i j}, i ≠ j → IsEmpty (summand i ≅ summand j)
  /-- The biproduct isomorphism `𝟙_ A ≅ ⨁ summand`. -/
  unitIso : 𝟙_ A ≅ ⨁ summand

/-- The index type of a `UnitDecomposition` is finite. -/
instance UnitDecomposition.instFintypeIdx {A : Type u} [Category.{v} A] [Abelian A]
    [MonoidalCategory A] (D : UnitDecomposition A) : Fintype D.Idx :=
  D.fintypeIdx

/-- The index type of a `UnitDecomposition` has decidable equality. -/
instance UnitDecomposition.instDecidableEqIdx {A : Type u} [Category.{v} A] [Abelian A]
    [MonoidalCategory A] (D : UnitDecomposition A) : DecidableEq D.Idx :=
  D.decEqIdx

end UnitDecompositionDef

section FiniteBiproductHelpers

variable {A : Type u} [Category.{v} A] [Abelian A]

private noncomputable def biproductIsoOfIsZeroNe {ι : Type} [Fintype ι]
    (F : ι → A) (i : ι) (hzero : ∀ j, j ≠ i → IsZero (F j)) :
    (⨁ F) ≅ F i where
  hom := biproduct.π F i
  inv := biproduct.ι F i
  hom_inv_id := by
    rw [← biproduct.total]
    symm
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    exact (hzero j hj).eq_of_tgt (biproduct.π F j) 0 ▸ zero_comp
  inv_hom_id := by simp

private noncomputable def biproductZeroIso : (0 : A) ≅ ⨁ (Fin.elim0 : Fin 0 → A) where
  hom := 0
  inv := 0
  hom_inv_id := (isZero_zero A).eq_of_src _ _
  inv_hom_id := by
    apply biproduct.hom_ext
    intro i
    exact Fin.elim0 i

private noncomputable def biprodBiproductConsIso {m : ℕ} (S : A) (F : Fin m → A) :
    S ⊞ (⨁ F) ≅ ⨁ (Fin.cons S F) where
  hom :=
    biprod.desc (eqToHom (Fin.cons_zero (α := fun _ ↦ A) S F).symm ≫ biproduct.ι (Fin.cons S F) 0)
      (biproduct.desc fun j : Fin m ↦
        eqToHom (Fin.cons_succ (α := fun _ ↦ A) S F j).symm ≫
          biproduct.ι (Fin.cons S F) j.succ)
  inv :=
    biproduct.desc
      (Fin.cases (motive := fun i ↦ Fin.cons S F i ⟶ S ⊞ ⨁ F)
        (eqToHom (Fin.cons_zero (α := fun _ ↦ A) S F) ≫ biprod.inl)
        (fun j : Fin m ↦
          eqToHom (Fin.cons_succ (α := fun _ ↦ A) S F j) ≫
            biproduct.ι F j ≫ biprod.inr))
  hom_inv_id := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.assoc, biproduct.ι_desc]
      simp
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc]
      simp
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [biproduct.ι_desc_assoc]
      simp
    · rw [biproduct.ι_desc_assoc]
      simp

private lemma isZero_of_subobject_top_eq_bot {X : A} (h : (⊤ : Subobject X) = ⊥) : IsZero X := by
  have hle : (⊤ : Subobject X) ≤ ⊥ := h.le
  have h1 : Subobject.ofLE (⊤ : Subobject X) ⊥ hle ≫ (⊥ : Subobject X).arrow =
      (⊤ : Subobject X).arrow := Subobject.ofLE_arrow hle
  have htop : (⊤ : Subobject X).arrow = 0 := by rw [← h1, Subobject.bot_arrow, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← Subobject.underlyingIso_inv_top_arrow, htop, comp_zero]

private lemma subobject_eq_bot_of_isZero {X : A} {U : Subobject X} (h : IsZero (U : A)) :
    U = ⊥ := by
  refine le_antisymm ?_ bot_le
  refine Subobject.le_of_comm (h.to_ _) ?_
  exact h.eq_of_src _ _

private lemma simple_of_minimal_subobject {X : A} (U : Subobject X) (hU : U ≠ ⊥)
    (hmin : ∀ V : Subobject X, V ≠ ⊥ → ¬ V < U) : Simple (U : A) := by
  rw [simple_iff_subobject_isSimpleOrder]
  have hnt : Nontrivial (Subobject (U : A)) :=
    ⟨⟨⊥, ⊤, fun hbot_top ↦ hU (subobject_eq_bot_of_isZero
      (isZero_of_subobject_top_eq_bot hbot_top.symm))⟩⟩
  refine ⟨fun V ↦ ?_⟩
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right
    let W : Subobject X := (Subobject.map U.arrow).obj V
    have hW_le : W ≤ U := by
      rw [← Subobject.mk_arrow U, ← Subobject.map_top U.arrow]
      exact (Subobject.map U.arrow).monotone le_top
    have hW_ne : W ≠ ⊥ := by
      intro hW0
      apply hV
      apply (Subobject.mapOrderIsoIcc U.arrow).injective
      apply Subtype.ext
      change (Subobject.map U.arrow).obj V = (Subobject.map U.arrow).obj ⊥
      rw [Subobject.map_bot]
      exact hW0
    have hWU : W = U := by
      rcases eq_or_lt_of_le hW_le with h | h
      · exact h
      · exact (hmin W hW_ne h).elim
    apply (Subobject.mapOrderIsoIcc U.arrow).injective
    apply Subtype.ext
    change (Subobject.map U.arrow).obj V = (Subobject.map U.arrow).obj ⊤
    rw [Subobject.map_top, Subobject.mk_arrow]
    exact hWU

private lemma one_le_toNat_objectLength_of_simple {S : A} [Simple S] [IsFiniteLengthObject S] :
    1 ≤ (objectLength S).toNat := by
  have hne : objectLength S ≠ ⊤ := (isFiniteLengthObject_iff_objectLength_ne_top S).mp inferInstance
  have h0 : objectLength S ≠ 0 := by
    intro hzero
    have hlt : (⊥ : Subobject S) < ⊤ := bot_lt_top
    have hkrull : Order.krullDim (Subobject S) = (0 : ℕ∞) := by
      rw [← coe_objectLength, hzero]
    have h1 : (1 : WithBot ℕ∞) ≤ Order.krullDim (Subobject S) := by
      let c : LTSeries (Subobject S) :=
        { length := 1
          toFun := ![⊥, ⊤]
          step := fun i ↦ by
            fin_cases i
            exact hlt }
      exact le_iSup (fun s : LTSeries (Subobject S) ↦ (s.length : WithBot ℕ∞)) c
    rw [hkrull] at h1
    exact absurd h1 (by decide)
  rcases h : objectLength S with _ | n
  · exact (hne h).elim
  · cases n with
    | zero => exact (h0 h).elim
    | succ m =>
      change 1 ≤ m + 1
      omega

private lemma tensor_eq_zero_of_biproduct_unit [MonoidalCategory A]
    [IsBiexactMonoidal A] {ι : Type} [Finite ι]
    (S : ι → A) (e : 𝟙_ A ≅ ⨁ S) {i j : ι} (hij : i ≠ j) :
    IsZero (S i ⊗ S j) := by
  classical
  let inc : S i ⟶ 𝟙_ A := biproduct.ι S i ≫ e.inv
  let ret : 𝟙_ A ⟶ S i := e.hom ≫ biproduct.π S i
  have : IsSplitMono inc :=
    ⟨⟨{ retraction := ret, id := by simp [inc, ret] }⟩⟩
  let p : 𝟙_ A ⟶ cokernel inc := cokernel.π inc
  let SC : ShortComplex A := ShortComplex.mk inc p (cokernel.condition inc)
  have hSC : SC.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel inc) inferInstance inferInstance
  have hzero : IsZero (S i ⊗ cokernel inc) := isZero_tensor_of_shortExact_unit_left hSC rfl
  let u : S j ⟶ cokernel inc := biproduct.ι S j ≫ e.inv ≫ p
  have hcond : inc ≫ (e.hom ≫ biproduct.π S j) = 0 := by
    simp [inc, biproduct.ι_π_ne _ hij]
  let v : cokernel inc ⟶ S j := cokernel.desc inc (e.hom ≫ biproduct.π S j) hcond
  have huv : u ≫ v = 𝟙 (S j) := by
    simp [u, v, p]
  have : IsSplitMono u := ⟨⟨{ retraction := v, id := huv }⟩⟩
  have : Mono (S i ◁ u) := by
    have : PreservesFiniteLimits (tensorLeft (S i)) :=
      IsBiexactMonoidal.preservesFiniteLimits_tensorLeft (S i)
    exact inferInstanceAs (Mono ((tensorLeft (S i)).map u))
  exact hzero.of_mono (S i ◁ u)

private noncomputable def tensor_self_iso_of_biproduct_unit [MonoidalCategory A]
    [MonoidalPreadditive A] [IsBiexactMonoidal A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ι → A) (e : 𝟙_ A ≅ ⨁ S) (i : ι) :
    S i ⊗ S i ≅ S i := by
  let p : ∀ k : ι, S i ⊗ 𝟙_ A ⟶ S i ⊗ S k := fun k ↦ S i ◁ (e.hom ≫ biproduct.π S k)
  let q : ∀ k : ι, S i ⊗ S k ⟶ S i ⊗ 𝟙_ A := fun k ↦ S i ◁ (biproduct.ι S k ≫ e.inv)
  let eTensor : S i ⊗ 𝟙_ A ≅ ⨁ fun k ↦ S i ⊗ S k :=
    { hom := biproduct.lift p
      inv := biproduct.desc q
      hom_inv_id := by
        rw [biproduct.lift_desc]
        have hsum : ∑ k : ι, p k ≫ q k = S i ◁ (∑ k : ι, e.hom ≫ biproduct.π S k ≫
            biproduct.ι S k ≫ e.inv) := by
          simp only [p, q, ← whiskerLeft_comp, Category.assoc]
          rw [whiskerLeft_sum]
        rw [hsum]
        have htot : (∑ k : ι, e.hom ≫ biproduct.π S k ≫ biproduct.ι S k ≫ e.inv) =
            𝟙 (𝟙_ A) := by
          have h1 : (∑ k : ι, e.hom ≫ biproduct.π S k ≫ biproduct.ι S k ≫ e.inv) =
              e.hom ≫ (∑ k : ι, biproduct.π S k ≫ biproduct.ι S k) ≫ e.inv := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Category.assoc]
          rw [h1, biproduct.total, Category.id_comp, e.hom_inv_id]
        rw [htot, whiskerLeft_id]
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro k₁
        apply biproduct.hom_ext
        intro k₂
        simp only [biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, p, q,
          ← whiskerLeft_comp, Category.assoc, e.inv_hom_id_assoc]
        by_cases h : k₁ = k₂
        · subst h
          simp
        · simp [biproduct.ι_π_ne _ h] }
  let eDiag : (⨁ fun k ↦ S i ⊗ S k) ≅ S i ⊗ S i :=
    biproductIsoOfIsZeroNe (fun k ↦ S i ⊗ S k) i
      (fun j hj ↦ tensor_eq_zero_of_biproduct_unit S e hj.symm)
  exact eDiag.symm ≪≫ eTensor.symm ≪≫ (ρ_ (S i))

private lemma exists_biproduct_simples_of_mono_to_unit [MonoidalCategory A]
    [MonoidalPreadditive A] [IsBiexactMonoidal A] [RightRigidCategory A]
    [IsFiniteLengthObject (𝟙_ A)] :
    ∀ n : ℕ, ∀ (X : A) (ι : X ⟶ 𝟙_ A) [Mono ι],
      (objectLength X).toNat = n →
      ∃ (m : ℕ) (S : Fin m → A), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X ι hmono hn
    have hflX : IsFiniteLengthObject X :=
      (mem_isFiniteLengthObject_iff X).mp
        ((isFiniteLengthObject (C := A)).prop_of_mono ι
          ((mem_isFiniteLengthObject_iff (𝟙_ A)).mpr inferInstance))
    by_cases hX0 : IsZero X
    · refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ⟨hX0.isoZero ≪≫ biproductZeroIso⟩⟩
    · -- Step 1: Extract a minimal nonzero (hence simple) subobject `U` of `X`.
      have hne : ({U : Subobject X | U ≠ ⊥}).Nonempty :=
        ⟨⊤, fun htop ↦ hX0 (isZero_of_subobject_top_eq_bot htop)⟩
      have hwf : WellFounded ((· < ·) : Subobject X → Subobject X → Prop) :=
        (isArtinianObject.is_iff X).mp hflX.isArtinianObject
      let U : Subobject X := hwf.min {U : Subobject X | U ≠ ⊥} hne
      have hU_ne : U ≠ ⊥ := hwf.min_mem {U : Subobject X | U ≠ ⊥} hne
      have hU_min : ∀ V : Subobject X, V ≠ ⊥ → ¬ V < U :=
        fun V hV ↦ hwf.not_lt_min {U : Subobject X | U ≠ ⊥} hV
      have hU_simple : Simple (U : A) := simple_of_minimal_subobject U hU_ne hU_min
      -- Step 2: Split `U ↪ X` using `U ↪ X ↪ 𝟙_ A` to obtain `X ≅ U ⊞ Q` with `Q ↪ 𝟙_ A`.
      have : Mono (U.arrow ≫ ι) := mono_comp _ _
      have : IsSplitMono (U.arrow ≫ ι) := isSplitMono_of_mono_to_unit (U.arrow ≫ ι)
      let r : X ⟶ (U : A) := ι ≫ retraction (U.arrow ≫ ι)
      have hUr : U.arrow ≫ r = 𝟙 (U : A) := by
        dsimp only [r]
        rw [← Category.assoc]
        exact IsSplitMono.id (U.arrow ≫ ι)
      let Q : A := cokernel U.arrow
      let s : Q ⟶ X := cokernelSectionOfRetract hUr
      have hsp : s ≫ cokernel.π U.arrow = 𝟙 Q := cokernelSectionOfRetract_comp_π hUr
      let eSplit : X ≅ (U : A) ⊞ Q := isoBiprodCokernelOfRetract hUr
      have : IsSplitMono s := ⟨⟨{ retraction := cokernel.π U.arrow, id := hsp }⟩⟩
      have : Mono (s ≫ ι) := mono_comp _ _
      -- Step 3: Apply strong induction to `Q` since `length Q < length X`, then prepend `U`.
      let SC : ShortComplex A := ShortComplex.mk U.arrow (cokernel.π U.arrow) (cokernel.condition _)
      have hSC : SC.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel U.arrow)
          inferInstance inferInstance
      have hlen : (objectLength X).toNat = (objectLength (U : A)).toNat +
          (objectLength Q).toNat := hSC.toNat_objectLength_eq_add
      have hflU : IsFiniteLengthObject (U : A) :=
        (mem_isFiniteLengthObject_iff (U : A)).mp
          ((isFiniteLengthObject (C := A)).prop_of_mono U.arrow
            ((mem_isFiniteLengthObject_iff X).mpr hflX))
      have hU_ge : 1 ≤ (objectLength (U : A)).toNat := one_le_toNat_objectLength_of_simple
      have hQ_lt : (objectLength Q).toNat < n := by omega
      obtain ⟨m, S, hS, ⟨eQ⟩⟩ := ih (objectLength Q).toNat hQ_lt Q (s ≫ ι) rfl
      refine ⟨m + 1, Fin.cons (U : A) S, Fin.cases hU_simple hS,
        ⟨eSplit ≪≫ biprod.mapIso (Iso.refl (U : A)) eQ ≪≫ biprodBiproductConsIso (U : A) S⟩⟩

end FiniteBiproductHelpers

section ExistsUnitDecomposition

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [MonoidalPreadditive A] [IsBiexactMonoidal A]

/-- **EGNO Theorem 4.3.8(2)**: In an abelian biexact monoidal preadditive category with left duals
(`RightRigidCategory A`) whose tensor unit `𝟙_ A` has finite length (in particular, in every
multiring category with left duals), the unit object admits a finite semisimple decomposition
`𝟙_ A ≅ ⨁ summand` into pairwise non-isomorphic simple objects. -/
theorem exists_unitDecomposition [RightRigidCategory A] [IsFiniteLengthObject (𝟙_ A)] :
    Nonempty (UnitDecomposition A) := by
  obtain ⟨m, S, hS, ⟨e⟩⟩ :=
    exists_biproduct_simples_of_mono_to_unit (objectLength (𝟙_ A)).toNat (𝟙_ A) (𝟙 (𝟙_ A)) rfl
  refine ⟨{
    Idx := Fin m
    summand := S
    simple_summand := hS
    pairwise_not_iso := fun {i j} hij ↦ ⟨fun iso ↦ ?_⟩
    unitIso := e }⟩
  have hzero : IsZero (S i ⊗ S j) := tensor_eq_zero_of_biproduct_unit S e hij
  have hself : S i ⊗ S i ≅ S i := tensor_self_iso_of_biproduct_unit S e i
  have hiso0 : IsZero (S i) :=
    hzero.of_iso (hself.symm ≪≫ (Iso.refl (S i) ⊗ᵢ iso))
  have : Simple (S i) := hS i
  exact Simple.not_isZero (S i) hiso0

end ExistsUnitDecomposition

/-! ### Properties of a unit decomposition -/

namespace UnitDecomposition

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  (D : UnitDecomposition A)

/-- The canonical inclusion `D.summand i ⟶ 𝟙_ A` of the `i`-th unit summand. -/
noncomputable def incl (i : D.Idx) : D.summand i ⟶ 𝟙_ A :=
  biproduct.ι D.summand i ≫ D.unitIso.inv

/-- Definitional formula for `UnitDecomposition.incl`. -/
theorem incl_def (i : D.Idx) : D.incl i = biproduct.ι D.summand i ≫ D.unitIso.inv := by
  unfold incl
  rfl

/-- The canonical projection `𝟙_ A ⟶ D.summand i` onto the `i`-th unit summand. -/
noncomputable def proj (i : D.Idx) : 𝟙_ A ⟶ D.summand i :=
  D.unitIso.hom ≫ biproduct.π D.summand i

/-- Definitional formula for `UnitDecomposition.proj`. -/
theorem proj_def (i : D.Idx) : D.proj i = D.unitIso.hom ≫ biproduct.π D.summand i := by
  unfold proj
  rfl

/-- The idempotent endomorphism `D.proj i ≫ D.incl i` in `End (𝟙_ A)`. -/
noncomputable def idem (i : D.Idx) : End (𝟙_ A) :=
  End.of (D.proj i ≫ D.incl i)

/-- Definitional formula for `UnitDecomposition.idem`. -/
theorem idem_def (i : D.Idx) : D.idem i = End.of (D.proj i ≫ D.incl i) := by
  unfold idem
  rfl

/-- The underlying morphism of `D.idem i` is `D.proj i ≫ D.incl i`. -/
@[simp]
theorem idem_asHom (i : D.Idx) : (D.idem i).asHom = D.proj i ≫ D.incl i := by
  unfold idem
  rfl

/-- `D.incl i ≫ D.proj i = 𝟙 (D.summand i)`. -/
@[reassoc (attr := simp)]
theorem incl_comp_proj_self (i : D.Idx) : D.incl i ≫ D.proj i = 𝟙 (D.summand i) := by
  simp [incl_def, proj_def]

/-- `D.incl i ≫ D.proj j = 0` for `i ≠ j`. -/
@[reassoc]
theorem incl_comp_proj_of_ne {i j : D.Idx} (h : i ≠ j) : D.incl i ≫ D.proj j = 0 := by
  simp [incl_def, proj_def, biproduct.ι_π_ne _ h]

/-- `D.incl i` is a split monomorphism. -/
instance isSplitMono_incl (i : D.Idx) : IsSplitMono (D.incl i) :=
  ⟨⟨{ retraction := D.proj i, id := D.incl_comp_proj_self i }⟩⟩

/-- `D.proj i` is a split epimorphism. -/
instance isSplitEpi_proj (i : D.Idx) : IsSplitEpi (D.proj i) :=
  ⟨⟨{ section_ := D.incl i, id := D.incl_comp_proj_self i }⟩⟩

/-- Each `D.idem i` is idempotent in `End (𝟙_ A)`. -/
@[simp]
theorem idem_mul_idem (i : D.Idx) : D.idem i * D.idem i = D.idem i := by
  apply End.ext
  change (D.idem i).asHom ≫ (D.idem i).asHom = (D.idem i).asHom
  rw [idem_asHom, Category.assoc, D.incl_comp_proj_self_assoc]

/-- Distinct idempotents `D.idem i` and `D.idem j` are orthogonal. -/
theorem idem_mul_of_ne {i j : D.Idx} (h : i ≠ j) : D.idem i * D.idem j = 0 := by
  apply End.ext
  change (D.idem j).asHom ≫ (D.idem i).asHom = 0
  rw [idem_asHom, idem_asHom, Category.assoc, D.incl_comp_proj_of_ne_assoc h.symm, zero_comp,
    comp_zero]

omit [MonoidalCategory A] in
private lemma sum_end_asHom {X : A} {ι : Type*} (s : Finset ι) (f : ι → End X) :
    (∑ i ∈ s, f i).asHom = ∑ i ∈ s, (f i).asHom := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg ((f a).asHom + ·) ih

/-- The idempotents `D.idem i` sum to `1` in `End (𝟙_ A)`. -/
theorem sum_idem : ∑ i : D.Idx, D.idem i = 1 := by
  apply End.ext
  rw [sum_end_asHom]
  change (∑ i : D.Idx, (D.idem i).asHom) = 𝟙 (𝟙_ A)
  have h1 : (∑ i : D.Idx, (D.idem i).asHom) =
      D.unitIso.hom ≫ (∑ i : D.Idx, biproduct.π D.summand i ≫ biproduct.ι D.summand i) ≫
        D.unitIso.inv := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [idem_asHom, proj_def, incl_def, Category.assoc]
  rw [h1, biproduct.total, Category.id_comp, D.unitIso.hom_inv_id]

private lemma sum_idem_asHom : (∑ i : D.Idx, (D.idem i).asHom) = 𝟙 (𝟙_ A) := by
  rw [← sum_end_asHom, D.sum_idem]
  rfl

/-- Each `D.idem i` is a primitive idempotent in `End (𝟙_ A)`. -/
theorem isPrimitiveIdempotent_idem (i : D.Idx) : TauCeti.IsPrimitiveIdempotent (D.idem i) := by
  have : Simple (D.summand i) := D.simple_summand i
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq (D.idem_mul_idem i) ?_ ?_
  · intro h0
    have h1 : 𝟙 (D.summand i) = 0 := by
      have := congrArg (fun f : End (𝟙_ A) ↦ D.incl i ≫ f.asHom ≫ D.proj i) h0
      simpa [D.incl_comp_proj_self] using this
    exact Simple.not_isZero (D.summand i) ((IsZero.iff_id_eq_zero _).mpr h1)
  · intro f hf hef hfe
    let g : End (D.summand i) := End.of (D.incl i ≫ f.asHom ≫ D.proj i)
    have hf_fac : f.asHom = D.proj i ≫ g.asHom ≫ D.incl i := by
      have hfe' : (D.idem i).asHom ≫ f.asHom = f.asHom := congrArg End.asHom hfe
      have hef' : f.asHom ≫ (D.idem i).asHom = f.asHom := congrArg End.asHom hef
      have h1 : f.asHom = (D.idem i).asHom ≫ f.asHom ≫ (D.idem i).asHom := by
        rw [hef', hfe']
      rw [h1]
      simp [g, Category.assoc]
    have hg_idem : g * g = g := by
      apply End.ext
      change (D.incl i ≫ f.asHom ≫ D.proj i) ≫ (D.incl i ≫ f.asHom ≫ D.proj i) =
        D.incl i ≫ f.asHom ≫ D.proj i
      have hef' : f.asHom ≫ (D.idem i).asHom = f.asHom := congrArg End.asHom hef
      have hff : f.asHom ≫ f.asHom = f.asHom := congrArg End.asHom hf
      calc
        (D.incl i ≫ f.asHom ≫ D.proj i) ≫ (D.incl i ≫ f.asHom ≫ D.proj i)
            = D.incl i ≫ (f.asHom ≫ (D.idem i).asHom) ≫ f.asHom ≫ D.proj i := by
              simp [Category.assoc]
        _ = D.incl i ≫ (f.asHom ≫ f.asHom) ≫ D.proj i := by rw [hef', Category.assoc]
        _ = D.incl i ≫ f.asHom ≫ D.proj i := by rw [hff]
    have hsub : g * (g - 1) = 0 := by rw [mul_sub, mul_one, hg_idem, sub_self]
    rcases mul_eq_zero.mp hsub with hg0 | hg1
    · left
      apply End.ext
      rw [hf_fac]
      have : g.asHom = 0 := congrArg End.asHom hg0
      rw [this, zero_comp, comp_zero]
      rfl
    · right
      apply End.ext
      rw [hf_fac]
      have : g.asHom = 𝟙 (D.summand i) := congrArg End.asHom (sub_eq_zero.mp hg1)
      rw [this, Category.id_comp, idem_asHom]

/-- The abelian image of `(D.idem i).asHom` is canonically isomorphic to `D.summand i`. -/
noncomputable def imageIdemIso (i : D.Idx) :
    Abelian.image (D.idem i).asHom ≅ D.summand i where
  hom := Abelian.image.ι (D.idem i).asHom ≫ D.proj i
  inv := D.incl i ≫ Abelian.factorThruImage (D.idem i).asHom
  hom_inv_id := by
    have he_idem : (D.idem i).asHom ≫ (D.idem i).asHom = (D.idem i).asHom :=
      congrArg End.asHom (D.idem_mul_idem i)
    have hfix : Abelian.image.ι (D.idem i).asHom ≫ (D.idem i).asHom =
        Abelian.image.ι (D.idem i).asHom := by
      rw [← cancel_epi (Abelian.factorThruImage (D.idem i).asHom), ← Category.assoc,
        Abelian.image.fac, he_idem]
    rw [← cancel_mono (Abelian.image.ι (D.idem i).asHom), Category.id_comp]
    calc
      ((Abelian.image.ι (D.idem i).asHom ≫ D.proj i) ≫
          D.incl i ≫ Abelian.factorThruImage (D.idem i).asHom) ≫
          Abelian.image.ι (D.idem i).asHom
          = Abelian.image.ι (D.idem i).asHom ≫ (D.proj i ≫ D.incl i) ≫
              (Abelian.factorThruImage (D.idem i).asHom ≫ Abelian.image.ι (D.idem i).asHom) := by
            simp only [Category.assoc]
      _ = Abelian.image.ι (D.idem i).asHom ≫ (D.idem i).asHom ≫ (D.idem i).asHom := by
            rw [Abelian.image.fac, ← idem_asHom]
      _ = Abelian.image.ι (D.idem i).asHom := by rw [he_idem, hfix]
  inv_hom_id := by
    calc
      (D.incl i ≫ Abelian.factorThruImage (D.idem i).asHom) ≫
          (Abelian.image.ι (D.idem i).asHom ≫ D.proj i)
          = D.incl i ≫ (Abelian.factorThruImage (D.idem i).asHom ≫
              Abelian.image.ι (D.idem i).asHom) ≫ D.proj i := by simp only [Category.assoc]
      _ = D.incl i ≫ (D.proj i ≫ D.incl i) ≫ D.proj i := by rw [Abelian.image.fac, idem_asHom]
      _ = 𝟙 (D.summand i) := by
            rw [← Category.assoc, ← Category.assoc, D.incl_comp_proj_self, Category.id_comp,
              D.incl_comp_proj_self]

section BiexactProperties

variable [MonoidalPreadditive A] [IsBiexactMonoidal A]

omit [MonoidalPreadditive A] in
/-- Distinct simple summands of `𝟙_ A` have zero tensor product. -/
theorem tensor_eq_zero_of_ne {i j : D.Idx} (h : i ≠ j) :
    IsZero (D.summand i ⊗ D.summand j) :=
  tensor_eq_zero_of_biproduct_unit D.summand D.unitIso h

/-- Each simple summand `1_i` of `𝟙_ A` is idempotent under tensor product: `1_i ⊗ 1_i ≅ 1_i`. -/
noncomputable def tensorSelfIso (i : D.Idx) : D.summand i ⊗ D.summand i ≅ D.summand i :=
  tensor_self_iso_of_biproduct_unit D.summand D.unitIso i

/-- Each simple summand `1_i` of `𝟙_ A` is self-dual: `(1_i)ᘁ ≅ 1_i`. -/
noncomputable def rightDualSummandIso [RightRigidCategory A] (i : D.Idx) :
    (D.summand i)ᘁ ≅ D.summand i := by
  -- Step 1: Dualize `incl i ≫ proj i = 𝟙` to obtain a nonzero split monomorphism `m : (1_i)ᘁ ↪ 𝟙_
  -- A`.
  have : Simple (D.summand i) := D.simple_summand i
  let m : (D.summand i)ᘁ ⟶ 𝟙_ A :=
    @rightAdjointMate A _ _ (𝟙_ A) (D.summand i) hasRightDualUnit _ (D.proj i)
  let r : 𝟙_ A ⟶ (D.summand i)ᘁ :=
    @rightAdjointMate A _ _ (D.summand i) (𝟙_ A) _ hasRightDualUnit (D.incl i)
  have hm_split : IsSplitMono m :=
    ⟨⟨{ retraction := r
        id := by
          have hcomp := @comp_rightAdjointMate A _ _ (D.summand i) (𝟙_ A) (D.summand i)
            _ hasRightDualUnit _ (D.incl i) (D.proj i)
          rw [← hcomp, D.incl_comp_proj_self, rightAdjointMate_id] }⟩⟩
  have : Mono m := inferInstance
  have hm_ne : m ≠ 0 := by
    intro hm0
    have h1 : 𝟙 ((D.summand i)ᘁ) = 0 := by
      have := congrArg (fun f : (D.summand i)ᘁ ⟶ 𝟙_ A ↦ f ≫ retraction m) hm0
      simpa [IsSplitMono.id m] using this
    have h2 : 𝟙 (D.summand i) = 0 := by
      apply rightAdjointMate_injective
      rw [rightAdjointMate_id, TauCeti.rightAdjointMate_zero, h1]
    exact Simple.not_isZero (D.summand i) ((IsZero.iff_id_eq_zero _).mpr h2)
  -- Step 2: Show `m ≫ proj j = 0` for `j ≠ i` via `Hom((1_i)ᘁ, 1_j) ≅ Hom(𝟙_ A, 1_i ⊗ 1_j) = 0`.
  have hproj_zero : ∀ j : D.Idx, j ≠ i → m ≫ D.proj j = 0 := by
    intro j hj
    have h0 : IsZero (D.summand i ⊗ D.summand j) := D.tensor_eq_zero_of_ne hj.symm
    have h1 : tensorLeftHomEquiv (𝟙_ A) (D.summand i) ((D.summand i)ᘁ) (D.summand j)
        ((ρ_ ((D.summand i)ᘁ)).hom ≫ m ≫ D.proj j) = 0 := h0.eq_of_tgt _ _
    have h2 : (ρ_ ((D.summand i)ᘁ)).hom ≫ m ≫ D.proj j = 0 := by
      apply (tensorLeftHomEquiv (𝟙_ A) (D.summand i) ((D.summand i)ᘁ) (D.summand j)).injective
      rw [h1]
      simp [tensorLeftHomEquiv]
    rw [← cancel_epi (ρ_ ((D.summand i)ᘁ)).hom, comp_zero]
    exact h2
  -- Step 3: Conclude `u := m ≫ proj i` is a nonzero monomorphism into simple `1_i`, hence an iso.
  let u : (D.summand i)ᘁ ⟶ D.summand i := m ≫ D.proj i
  have hu_incl : u ≫ D.incl i = m := by
    calc
      u ≫ D.incl i = m ≫ (D.idem i).asHom := by simp [u, Category.assoc]
      _ = ∑ k : D.Idx, m ≫ (D.idem k).asHom := by
        symm
        refine Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
        rw [idem_asHom, ← Category.assoc, hproj_zero k hk, zero_comp]
      _ = m ≫ ∑ k : D.Idx, (D.idem k).asHom := by rw [Preadditive.comp_sum]
      _ = m := by rw [D.sum_idem_asHom, Category.comp_id]
  have hmono_u : Mono u := by
    have : Mono (u ≫ D.incl i) := by rw [hu_incl]; exact inferInstance
    exact mono_of_mono u (D.incl i)
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hm_ne
    rw [← hu_incl, hu0, zero_comp]
  have : IsIso u := (Simple.mono_isIso_iff_nonzero u).mpr hu_ne
  exact asIso u

end BiexactProperties

/-! ### Component subcategories and Peirce decomposition -/

section PeirceDecomposition

/-- The `(i, j)`-Peirce component object `(1_i ⊗ X) ⊗ 1_j` of `X`. -/
def componentObj (i j : D.Idx) (X : A) : A :=
  (D.summand i ⊗ X) ⊗ D.summand j

/-- Definitional formula for `UnitDecomposition.componentObj`. -/
theorem componentObj_def (i j : D.Idx) (X : A) :
    D.componentObj i j X = (D.summand i ⊗ X) ⊗ D.summand j := by
  unfold componentObj
  rfl

/-- The `(i, j)`-component subcategory `A_{i,j}`: objects `X` such that `(1_p ⊗ X) ⊗ 1_q = 0`
whenever `(p, q) ≠ (i, j)`. -/
def component (i j : D.Idx) : ObjectProperty A :=
  fun X ↦ ∀ p q : D.Idx, (p ≠ i ∨ q ≠ j) → IsZero ((D.summand p ⊗ X) ⊗ D.summand q)

/-- Definitional unfolding of membership in `UnitDecomposition.component`. -/
theorem component_iff (i j : D.Idx) (X : A) :
    D.component i j X ↔
      ∀ p q : D.Idx, (p ≠ i ∨ q ≠ j) → IsZero ((D.summand p ⊗ X) ⊗ D.summand q) := by
  unfold component
  rfl

private noncomputable def peirceProj (i j : D.Idx) (X : A) : X ⟶ D.componentObj i j X :=
  (λ_ X).inv ≫ (D.proj i ▷ X) ≫ (ρ_ (D.summand i ⊗ X)).inv ≫
    ((D.summand i ⊗ X) ◁ D.proj j) ≫ eqToHom (D.componentObj_def i j X).symm

private noncomputable def peirceIncl (i j : D.Idx) (X : A) : D.componentObj i j X ⟶ X :=
  eqToHom (D.componentObj_def i j X) ≫ ((D.summand i ⊗ X) ◁ D.incl j) ≫
    (ρ_ (D.summand i ⊗ X)).hom ≫ (D.incl i ▷ X) ≫ (λ_ X).hom

/-- **Peirce decomposition**: every object `X : A` decomposes canonically as the finite biproduct
`X ≅ ⨁ (fun p : D.Idx × D.Idx ↦ (1_{p.1} ⊗ X) ⊗ 1_{p.2})`. -/
noncomputable def peirceIso [MonoidalPreadditive A] (X : A) :
    X ≅ ⨁ fun p : D.Idx × D.Idx ↦ D.componentObj p.1 p.2 X where
  hom := biproduct.lift fun p ↦ D.peirceProj p.1 p.2 X
  inv := biproduct.desc fun p ↦ D.peirceIncl p.1 p.2 X
  hom_inv_id := by
    rw [biproduct.lift_desc]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : D.Idx,
        (∑ j : D.Idx, D.peirceProj i j X ≫ D.peirceIncl i j X) =
          (λ_ X).inv ≫ ((D.idem i).asHom ▷ X) ≫ (λ_ X).hom := by
      intro i
      have hterm : ∀ j : D.Idx,
          D.peirceProj i j X ≫ D.peirceIncl i j X =
            (λ_ X).inv ≫ (D.proj i ▷ X) ≫ (ρ_ (D.summand i ⊗ X)).inv ≫
              ((D.summand i ⊗ X) ◁ (D.idem j).asHom) ≫
              (ρ_ (D.summand i ⊗ X)).hom ≫ (D.incl i ▷ X) ≫ (λ_ X).hom := by
        intro j
        simp only [peirceProj, peirceIncl, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, ← whiskerLeft_comp_assoc, idem_asHom]
      simp_rw [hterm]
      rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.comp_sum]
      rw [← Preadditive.sum_comp]
      rw [← whiskerLeft_sum, D.sum_idem_asHom, whiskerLeft_id, Category.id_comp,
        Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, idem_asHom]
    simp_rw [hinner]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight,
      D.sum_idem_asHom, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro p
    apply biproduct.hom_ext
    intro q
    simp only [biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, peirceIncl, peirceProj,
      Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨p1, p2⟩
      rcases q with ⟨q1, q2⟩
      dsimp only at h1 ⊢
      subst h1
      rw [D.incl_comp_proj_self, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc,
        ← whiskerLeft_comp_assoc]
      by_cases h2 : p2 = q2
      · subst h2
        rw [D.incl_comp_proj_self, whiskerLeft_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
        simp
      · rw [D.incl_comp_proj_of_ne h2, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
        have hne : (p1, p2) ≠ (p1, q2) := fun heq ↦ h2 (congrArg (fun x : D.Idx × D.Idx ↦ x.2) heq)
        simp [biproduct.ι_π_ne _ hne]
    · rw [D.incl_comp_proj_of_ne h1, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero,
        comp_zero, comp_zero]
      have hne : p ≠ q := fun heq ↦ h1 (congrArg (fun x : D.Idx × D.Idx ↦ x.1) heq)
      simp [biproduct.ι_π_ne _ hne]

section BiexactPeirce

variable [MonoidalPreadditive A] [IsBiexactMonoidal A]

/-- For `k ≠ i`, left-tensoring `D.componentObj i j X` with `D.summand k` gives a zero object. -/
theorem isZero_tensor_componentObj_left {k i j : D.Idx} (h : k ≠ i) (X : A) :
    IsZero (D.summand k ⊗ D.componentObj i j X) := by
  have hki : IsZero (D.summand k ⊗ D.summand i) := D.tensor_eq_zero_of_ne h
  have h1 : IsZero ((D.summand k ⊗ D.summand i) ⊗ X) :=
    ObjectProperty.IsTwoSidedTensorIdeal.tensor_right X hki
  have h2 : IsZero (((D.summand k ⊗ D.summand i) ⊗ X) ⊗ D.summand j) :=
    ObjectProperty.IsTwoSidedTensorIdeal.tensor_right (D.summand j) h1
  let e : D.summand k ⊗ D.componentObj i j X ≅
      ((D.summand k ⊗ D.summand i) ⊗ X) ⊗ D.summand j :=
    (α_ (D.summand k) (D.summand i ⊗ X) (D.summand j)).symm ≪≫
      ((α_ (D.summand k) (D.summand i) X).symm ⊗ᵢ Iso.refl (D.summand j))
  exact h2.of_iso e

/-- For `k ≠ j`, right-tensoring `D.componentObj i j X` with `D.summand k` gives a zero object. -/
theorem isZero_tensor_componentObj_right {k i j : D.Idx} (h : k ≠ j) (X : A) :
    IsZero (D.componentObj i j X ⊗ D.summand k) := by
  have hjk : IsZero (D.summand j ⊗ D.summand k) := D.tensor_eq_zero_of_ne h.symm
  have h1 : IsZero ((D.summand i ⊗ X) ⊗ (D.summand j ⊗ D.summand k)) :=
    ObjectProperty.IsTwoSidedTensorIdeal.tensor_left (D.summand i ⊗ X) hjk
  exact h1.of_iso (α_ (D.summand i ⊗ X) (D.summand j) (D.summand k))

/-- Every Peirce component object `D.componentObj i j X` lies in `D.component i j`. -/
theorem component_componentObj (i j : D.Idx) (X : A) :
    D.component i j (D.componentObj i j X) := by
  intro p q hpq
  rcases hpq with hp | hq
  · exact ObjectProperty.IsTwoSidedTensorIdeal.tensor_right (D.summand q)
      (D.isZero_tensor_componentObj_left hp X)
  · have h1 : IsZero (D.componentObj i j X ⊗ D.summand q) :=
      D.isZero_tensor_componentObj_right hq X
    have h2 : IsZero (D.summand p ⊗ (D.componentObj i j X ⊗ D.summand q)) :=
      ObjectProperty.IsTwoSidedTensorIdeal.tensor_left (D.summand p) h1
    exact h2.of_iso (α_ (D.summand p) (D.componentObj i j X) (D.summand q))

/-- An object `X` lies in the `(i, j)`-component subcategory iff `X ≅ (1_i ⊗ X) ⊗ 1_j`. -/
theorem component_iff_iso (i j : D.Idx) (X : A) :
    D.component i j X ↔ Nonempty (X ≅ D.componentObj i j X) := by
  constructor
  · intro hX
    let eDiag : (⨁ fun p : D.Idx × D.Idx ↦ D.componentObj p.1 p.2 X) ≅ D.componentObj i j X :=
      biproductIsoOfIsZeroNe (fun p : D.Idx × D.Idx ↦ D.componentObj p.1 p.2 X) (i, j)
        (fun p hp ↦ by
          have hp' : p.1 ≠ i ∨ p.2 ≠ j := by
            by_contra h
            push Not at h
            exact hp (Prod.ext h.1 h.2)
          exact hX p.1 p.2 hp')
    exact ⟨D.peirceIso X ≪≫ eDiag⟩
  · rintro ⟨e⟩ p q hpq
    have h0 : IsZero ((D.summand p ⊗ D.componentObj i j X) ⊗ D.summand q) :=
      D.component_componentObj i j X p q hpq
    exact h0.of_iso (((Iso.refl (D.summand p) ⊗ᵢ e) ⊗ᵢ Iso.refl (D.summand q)))

/-- Taking left duals (`RightRigidCategory A`) sends the `(i, j)`-component subcategory into the
`(j, i)`-component subcategory. -/
theorem component_rightDual [RightRigidCategory A] {i j : D.Idx} {X : A}
    (hX : D.component i j X) : D.component j i (Xᘁ) := by
  obtain ⟨e⟩ := (D.component_iff_iso i j X).mp hX
  let e1 : Xᘁ ≅ (D.componentObj i j X)ᘁ := e.symm.rightAdjointMate
  let e2 : ((D.summand i ⊗ X) ⊗ D.summand j)ᘁ ≅ (D.summand j)ᘁ ⊗ (D.summand i ⊗ X)ᘁ :=
    rightDualTensorIso (D.summand i ⊗ X) (D.summand j)
  let e3 : (D.summand j)ᘁ ⊗ (D.summand i ⊗ X)ᘁ ≅
      (D.summand j)ᘁ ⊗ (Xᘁ ⊗ (D.summand i)ᘁ) :=
    Iso.refl ((D.summand j)ᘁ) ⊗ᵢ rightDualTensorIso (D.summand i) X
  let e4 : (D.summand j)ᘁ ⊗ (Xᘁ ⊗ (D.summand i)ᘁ) ≅
      D.summand j ⊗ (Xᘁ ⊗ D.summand i) :=
    D.rightDualSummandIso j ⊗ᵢ (Iso.refl (Xᘁ) ⊗ᵢ D.rightDualSummandIso i)
  let e5 : D.summand j ⊗ (Xᘁ ⊗ D.summand i) ≅ (D.summand j ⊗ Xᘁ) ⊗ D.summand i :=
    (α_ (D.summand j) (Xᘁ) (D.summand i)).symm
  exact (D.component_iff_iso j i (Xᘁ)).mpr ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5⟩

/-- Each component subcategory `D.component i j` is a Serre class in `A`. -/
theorem component_isSerreClass (i j : D.Idx) : (D.component i j).IsSerreClass := by
  let P : D.Idx → D.Idx → ObjectProperty A := fun p q ↦
    ObjectProperty.inverseImage (IsZero (C := A))
      (tensorLeft (D.summand p) ⋙ tensorRight (D.summand q))
  have hF : ∀ p q : D.Idx, (P p q).IsSerreClass := by
    intro p q
    have : PreservesFiniteLimits (tensorLeft (D.summand p)) :=
      IsBiexactMonoidal.preservesFiniteLimits_tensorLeft (D.summand p)
    have : PreservesFiniteColimits (tensorLeft (D.summand p)) :=
      IsBiexactMonoidal.preservesFiniteColimits_tensorLeft (D.summand p)
    have : PreservesFiniteLimits (tensorRight (D.summand q)) :=
      IsBiexactMonoidal.preservesFiniteLimits_tensorRight (D.summand q)
    have : PreservesFiniteColimits (tensorRight (D.summand q)) :=
      IsBiexactMonoidal.preservesFiniteColimits_tensorRight (D.summand q)
    infer_instance
  refine
    { exists_zero := ⟨0, isZero_zero A, fun p q _ ↦ by
        have := hF p q
        exact (P p q).prop_zero⟩
      prop_of_mono := fun {X Y} f hf hY p q hpq ↦ by
        have := hF p q
        exact (P p q).prop_of_mono f (hY p q hpq)
      prop_of_epi := fun {X Y} f hf hX p q hpq ↦ by
        have := hF p q
        exact (P p q).prop_of_epi f (hX p q hpq)
      prop_X₂_of_shortExact := fun {S} hS h1 h3 p q hpq ↦ by
        have := hF p q
        exact ((P p q).prop_iff_of_shortExact hS).mpr ⟨h1 p q hpq, h3 p q hpq⟩ }

end BiexactPeirce

end PeirceDecomposition

end UnitDecomposition

/-! ### Concrete non-degenerate witness: `FGModuleCat k` -/

section Witness

/-- Concrete non-degenerate unit decomposition for the tensor category `FGModuleCat k` over any
field `k`, with a single simple summand `𝟙_ (FGModuleCat k)` indexed by `Unit`. -/
noncomputable def unitDecompositionFGModule (k : Type u) [Field k] :
    UnitDecomposition (FGModuleCat.{u} k) where
  Idx := Unit
  summand _ := 𝟙_ (FGModuleCat.{u} k)
  simple_summand _ := by
    let : RigidCategory (FGModuleCat.{u} k) :=
      BraidedCategory.rigidCategoryOfRightRigidCategory
    have : IsTensorCategory k (FGModuleCat.{u} k) := FGModuleCat.isTensorCategory k
    exact simple_unit_of_isRingCategory (k := k) (A := FGModuleCat.{u} k)
  pairwise_not_iso {i j} hij := (hij (Subsingleton.elim i j)).elim
  unitIso :=
    (biproductIsoOfIsZeroNe (fun _ : Unit ↦ 𝟙_ (FGModuleCat.{u} k)) ()
      (fun j hj ↦ (hj (Subsingleton.elim j ())).elim)).symm

end Witness

end PaperLib.CategoryTheory.MultiringUnit
