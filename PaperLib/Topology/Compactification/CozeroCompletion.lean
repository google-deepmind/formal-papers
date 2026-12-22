/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.MacNeilleCompletion
public import PaperLib.Topology.Compactification.Realcompact

/-!
# Cozero Opens and Dedekind–MacNeille Completion of Open Sets

This file develops the distributive lattice `TopologicalSpace.CozeroOpens X` of cozero open
subsets of a topological space `X` and proves Bezhanishvili's characterization of when the frame
`TopologicalSpace.Opens X` is canonically isomorphic to the Dedekind–MacNeille completion
`DedekindCut (CozeroOpens X)`.

## Main definitions

* `TopologicalSpace.CozeroOpens X`: the subtype of `TopologicalSpace.Opens X` consisting of open
  subsets that belong to `TopologicalSpace.cozeroSets X`.
* `TopologicalSpace.cozeroOpensToOpens`: the canonical order embedding `CozeroOpens X ↪o Opens X`.
* `TopologicalSpace.IsCanonicalDMCompletionOfCozero X`: the property that `CozeroOpens X` is both
  join-dense and meet-dense in `Opens X`.

## Main results

* `TopologicalSpace.isCanonicalDMCompletionOfCozero_iff_exists_orderIso`: `Opens X` is canonically
  order-isomorphic to `DedekindCut (CozeroOpens X)` via an isomorphism extending
  `DedekindCut.principal C ↦ (C : Opens X)` if and only if `IsCanonicalDMCompletionOfCozero X`.
* `TopologicalSpace.cozeroOpens_supDense_iff_completelyRegularSpace`: join-density of
  `CozeroOpens X` in `Opens X` is equivalent to `CompletelyRegularSpace X`.
* `TopologicalSpace.cozeroOpens_infDense_iff_forall_singleton_mem_zeroSets`: for a $T_1$ space `X`,
  meet-density of `CozeroOpens X` in `Opens X` is equivalent to every singleton being a zero set.
* `TopologicalSpace.isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets`: for an
  arbitrary topological space `X`, `IsCanonicalDMCompletionOfCozero X` holds if and only if `X` is
  completely regular and the closure of every singleton is a zero set.
* `TopologicalSpace.isCanonicalDMCompletionOfCozero_iff` and
  `TopologicalSpace.isCanonicalDMCompletionOfCozero_iff_t35Space`: for a $T_0$ space `X`,
  `IsCanonicalDMCompletionOfCozero X` holds if and only if `X` is $T_{3\frac{1}{2}}$ (equivalently,
  completely regular) and every singleton is a zero set.

## References

* G. Bezhanishvili, F. K. Dashiell, M. A. Moshier, and J. Walters-Wayland, *Dedekind–MacNeille
  and Related Completions: Subfitness, Regularity, and Booleanness*, Order (2025)
  (DOI: `10.1007/s11083-024-09691-9`).
* H. M. MacNeille, *Partially Ordered Sets*, Trans. Amer. Math. Soc. (1937)
  (DOI: `10.1090/s0002-9947-1937-1501929-x`).
* L. Gillman and M. Jerison, *Rings of Continuous Functions*, Springer-Verlag, New York, 1960
  (DOI: `10.1007/978-1-4615-7819-2`).
* P. T. Johnstone, *Stone Spaces*, Cambridge University Press, 1982 (ISBN `0-521-23893-5`).

All proofs use only standard Lean axioms.
* Klaas Pieter Hart, *An Infinite Library*, arXiv:2508.13325 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace TopologicalSpace

section OpensLattice

variable {X : Type*} [TopologicalSpace X]

/-- The carrier set of the infimum of a family `S` of open sets in `Opens X` is the interior of
the intersection of the sets in `S`. -/
theorem opens_coe_sInf (S : Set (Opens X)) :
    ((sInf S : Opens X) : Set X) = interior (⋂ U ∈ S, (U : Set X)) := by
  change interior (⋂₀ (SetLike.coe '' S)) = _
  rw [Set.sInter_image]

/-- Formulas for the carrier sets of `sSup S` and `sInf S` in `Opens X`. -/
theorem opens_coe_sSup_and_sInf (S : Set (Opens X)) :
    ((sSup S : Opens X) : Set X) = (⋃ U ∈ S, (U : Set X)) ∧
      ((sInf S : Opens X) : Set X) = interior (⋂ U ∈ S, (U : Set X)) :=
  ⟨Opens.coe_sSup, opens_coe_sInf S⟩

variable (X) in
/-- The subtype of `Opens X` consisting of cozero open subsets of `X`. -/
@[expose] def CozeroOpens : Type _ :=
  {U : Opens X // (U : Set X) ∈ cozeroSets X}

variable (X) in
/-- Definitional unfolding of `CozeroOpens X`. -/
theorem cozeroOpens_def :
    CozeroOpens X = {U : Opens X // (U : Set X) ∈ cozeroSets X} :=
  rfl

instance instCoeOutCozeroOpens : CoeOut (CozeroOpens X) (Opens X) where
  coe U := U.val

@[ext]
theorem CozeroOpens.ext {U V : CozeroOpens X} (h : (U : Opens X) = V) : U = V :=
  Subtype.ext h

instance instDistribLatticeCozeroOpens : DistribLattice (CozeroOpens X) where
  le U V := (U : Opens X) ≤ V
  lt U V := (U : Opens X) < V
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := CozeroOpens.ext (le_antisymm h₁ h₂)
  sup U V := ⟨(U : Opens X) ⊔ V, union_mem_cozeroSets U.property V.property⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf U V := ⟨(U : Opens X) ⊓ V, inter_mem_cozeroSets U.property V.property⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  le_sup_inf _ _ _ := le_sup_inf

instance instBoundedOrderCozeroOpens : BoundedOrder (CozeroOpens X) where
  bot := ⟨⊥, mem_cozeroSets_of_isClopen isClopen_empty⟩
  bot_le U := @bot_le (Opens X) _ _ U.val
  top := ⟨⊤, mem_cozeroSets_of_isClopen isClopen_univ⟩
  le_top U := @le_top (Opens X) _ _ U.val

instance instInhabitedCozeroOpens : Inhabited (CozeroOpens X) :=
  ⟨⊥⟩

@[simp]
theorem CozeroOpens.val_le_val {U V : CozeroOpens X} : (U : Opens X) ≤ V ↔ U ≤ V :=
  Iff.rfl

@[simp]
theorem CozeroOpens.val_lt_val {U V : CozeroOpens X} : (U : Opens X) < V ↔ U < V :=
  Iff.rfl

@[simp]
theorem CozeroOpens.val_sup (U V : CozeroOpens X) :
    ((U ⊔ V : CozeroOpens X) : Opens X) = (U : Opens X) ⊔ V :=
  rfl

@[simp]
theorem CozeroOpens.val_inf (U V : CozeroOpens X) :
    ((U ⊓ V : CozeroOpens X) : Opens X) = (U : Opens X) ⊓ V :=
  rfl

@[simp]
theorem CozeroOpens.val_bot : ((⊥ : CozeroOpens X) : Opens X) = ⊥ :=
  rfl

@[simp]
theorem CozeroOpens.val_top : ((⊤ : CozeroOpens X) : Opens X) = ⊤ :=
  rfl

/-- The canonical order embedding from `CozeroOpens X` into `Opens X`. -/
@[expose] def cozeroOpensToOpens : CozeroOpens X ↪o Opens X where
  toEmbedding := ⟨fun U ↦ (U : Opens X), Subtype.val_injective⟩
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `cozeroOpensToOpens`. -/
theorem cozeroOpensToOpens_def :
    (cozeroOpensToOpens : CozeroOpens X → Opens X) = Subtype.val :=
  rfl

@[simp]
theorem cozeroOpensToOpens_apply (C : CozeroOpens X) :
    cozeroOpensToOpens C = (C : Opens X) :=
  rfl

@[simp]
theorem cozeroOpensToOpens_sup (U V : CozeroOpens X) :
    cozeroOpensToOpens (U ⊔ V) = cozeroOpensToOpens U ⊔ cozeroOpensToOpens V :=
  rfl

@[simp]
theorem cozeroOpensToOpens_inf (U V : CozeroOpens X) :
    cozeroOpensToOpens (U ⊓ V) = cozeroOpensToOpens U ⊓ cozeroOpensToOpens V :=
  rfl

@[simp]
theorem cozeroOpensToOpens_bot : cozeroOpensToOpens (⊥ : CozeroOpens X) = ⊥ :=
  rfl

@[simp]
theorem cozeroOpensToOpens_top : cozeroOpensToOpens (⊤ : CozeroOpens X) = ⊤ :=
  rfl

end OpensLattice

section CanonicalDMCompletion

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- `Opens X` is the canonical Dedekind–MacNeille completion of `CozeroOpens X` when
`CozeroOpens X` is both join-dense and meet-dense in `Opens X`. -/
@[expose] def IsCanonicalDMCompletionOfCozero : Prop :=
  (∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} = U) ∧
    (∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U)

variable (X) in
/-- Definitional unfolding of `IsCanonicalDMCompletionOfCozero`. -/
theorem isCanonicalDMCompletionOfCozero_def :
    IsCanonicalDMCompletionOfCozero X =
      ((∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} = U) ∧
        (∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U)) :=
  rfl

/-- Characterization of `IsCanonicalDMCompletionOfCozero` in terms of join-density and
meet-density of `CozeroOpens X` in `Opens X`. -/
theorem isCanonicalDMCompletionOfCozero_iff_supDense_infDense :
    IsCanonicalDMCompletionOfCozero X ↔
      (∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} = U) ∧
        (∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U) :=
  Iff.rfl

private theorem le_of_mem_left_of_mem_right {A : DedekindCut (CozeroOpens X)}
    {a b : CozeroOpens X} (ha : a ∈ A.left) (hb : b ∈ A.right) : a ≤ b := by
  rw [← A.lowerBounds_right] at ha
  exact ha hb

private theorem sSup_cut_left_eq_sInf_cut_right
    (hInf : ∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U)
    (A : DedekindCut (CozeroOpens X)) :
    sSup (cozeroOpensToOpens '' A.left) = sInf (cozeroOpensToOpens '' A.right) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨b, hb, rfl⟩
    exact le_of_mem_left_of_mem_right ha hb
  · set U := sSup (cozeroOpensToOpens '' A.left)
    set W := sInf (cozeroOpensToOpens '' A.right)
    calc
      W = sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ W ≤ V} := (hInf W).symm
      _ ≤ sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} := by
        refine sInf_le_sInf ?_
        rintro V ⟨C, rfl, hUC⟩
        have hbR : C ∈ A.right := by
          rw [← A.upperBounds_left]
          intro a ha
          have haU : (a : Opens X) ≤ U := le_sSup ⟨a, ha, rfl⟩
          exact haU.trans hUC
        have hWle : W ≤ (C : Opens X) := sInf_le ⟨C, hbR, rfl⟩
        exact ⟨C, rfl, hWle⟩
      _ = U := hInf U

private theorem isNormalCut_cozeroBelow
    (hSup : ∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} = U)
    (hInf : ∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U)
    (U : Opens X) :
    Order.IsNormalCut {C : CozeroOpens X | (C : Opens X) ≤ U} := by
  have hUB : upperBounds {C : CozeroOpens X | (C : Opens X) ≤ U} =
      {D : CozeroOpens X | U ≤ (D : Opens X)} := by
    ext D
    simp only [mem_upperBounds, Set.mem_ofPred_eq, ← CozeroOpens.val_le_val]
    refine ⟨fun h ↦ ?_, fun h C hC ↦ hC.trans h⟩
    calc
      U = sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} := (hSup U).symm
      _ ≤ (D : Opens X) := by
        refine sSup_le ?_
        rintro V ⟨C, rfl, hCU⟩
        exact h C hCU
  rw [Order.isNormalCut_iff, hUB]
  ext C
  simp only [mem_lowerBounds, Set.mem_ofPred_eq, ← CozeroOpens.val_le_val]
  refine ⟨fun h ↦ ?_, fun h D hUD ↦ h.trans hUD⟩
  calc
    (C : Opens X) ≤ sInf {V : Opens X | ∃ D : CozeroOpens X, (D : Opens X) = V ∧ U ≤ V} := by
      refine le_sInf ?_
      rintro V ⟨D, rfl, hUD⟩
      exact h D hUD
    _ = U := hInf U

/-- `IsCanonicalDMCompletionOfCozero X` holds if and only if there is an order isomorphism
`DedekindCut (CozeroOpens X) ≃o Opens X` extending `C ↦ (C : Opens X)`. -/
theorem isCanonicalDMCompletionOfCozero_iff_exists_orderIso :
    IsCanonicalDMCompletionOfCozero X ↔
      ∃ e : DedekindCut (CozeroOpens X) ≃o Opens X,
        ∀ C : CozeroOpens X, e (DedekindCut.principal C) = (C : Opens X) := by
  constructor
  · -- Construct the order isomorphism from join- and meet-density.
    rintro ⟨hSup, hInf⟩
    let toFun : DedekindCut (CozeroOpens X) → Opens X :=
      fun A ↦ sSup (cozeroOpensToOpens '' A.left)
    let invFun : Opens X → DedekindCut (CozeroOpens X) :=
      fun U ↦ (DedekindCut.normalCutOrderIso (CozeroOpens X)).symm
        ⟨{C : CozeroOpens X | (C : Opens X) ≤ U}, isNormalCut_cozeroBelow hSup hInf U⟩
    have hLeft : Function.LeftInverse invFun toFun := by
      intro A
      ext C
      simp only [invFun, DedekindCut.left_normalCutOrderIso_symm_apply, Set.mem_ofPred_eq, toFun]
      rw [sSup_cut_left_eq_sInf_cut_right hInf A]
      refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
      · rw [← A.lowerBounds_right]
        intro b hb
        exact hC.trans (sInf_le ⟨b, hb, rfl⟩)
      · refine le_sInf ?_
        rintro _ ⟨b, hb, rfl⟩
        exact le_of_mem_left_of_mem_right hC hb
    have hRight : Function.RightInverse invFun toFun := by
      intro U
      have hImg : (cozeroOpensToOpens '' (invFun U).left) =
          {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} := by
        ext V
        simp only [invFun, DedekindCut.left_normalCutOrderIso_symm_apply, Set.mem_image,
          Set.mem_ofPred_eq, cozeroOpensToOpens_apply]
        exact ⟨fun ⟨C, hCU, hCV⟩ ↦ ⟨C, hCV, hCV ▸ hCU⟩,
          fun ⟨C, hCV, hVU⟩ ↦ ⟨C, hCV.symm ▸ hVU, hCV⟩⟩
      dsimp only [toFun]
      rw [hImg, hSup U]
    have hMonoInv : Monotone invFun := by
      intro U W hUW C hC
      simp only [invFun, DedekindCut.left_normalCutOrderIso_symm_apply, Set.mem_ofPred_eq] at hC ⊢
      exact hC.trans hUW
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := hLeft
      right_inv := hRight
      map_rel_iff' := by
        intro A B
        refine ⟨fun h ↦ ?_, fun h ↦ sSup_le_sSup (Set.image_mono h)⟩
        simpa [hLeft A, hLeft B] using hMonoInv h
    }, fun C ↦ ?_⟩
    dsimp only [toFun]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact ha
    · exact le_sSup ⟨C, show C ≤ C from le_rfl, rfl⟩
  · -- Recover join-density and meet-density from an order isomorphism extending `principal`.
    rintro ⟨e, he⟩
    refine ⟨fun U ↦ ?_, fun U ↦ ?_⟩
    · apply le_antisymm
      · refine sSup_le ?_
        rintro V ⟨C, rfl, hCU⟩
        exact hCU
      · set A := e.symm U
        have hA : (⨆ a ∈ A.left, DedekindCut.principal a) = A := DedekindCut.biSup_left_principal A
        have hU : U = ⨆ a ∈ A.left, (a : Opens X) := by
          calc
            U = e A := (e.apply_symm_apply U).symm
            _ = e (⨆ a ∈ A.left, DedekindCut.principal a) := by rw [hA]
            _ = ⨆ a ∈ A.left, e (DedekindCut.principal a) := by simp only [e.map_iSup]
            _ = ⨆ a ∈ A.left, (a : Opens X) := by simp only [he]
        conv_lhs => rw [hU]
        refine iSup₂_le fun a ha ↦ le_sSup ⟨a, rfl, ?_⟩
        have haLe : DedekindCut.principal a ≤ A :=
          hA ▸ le_iSup₂ (f := fun b _ ↦ DedekindCut.principal b) a ha
        calc
          (a : Opens X) = e (DedekindCut.principal a) := (he a).symm
          _ ≤ e A := e.monotone haLe
          _ = U := e.apply_symm_apply U
    · apply le_antisymm
      · set A := e.symm U
        have hA : (⨅ b ∈ A.right, DedekindCut.principal b) = A :=
          DedekindCut.biInf_right_principal A
        have hU : U = ⨅ b ∈ A.right, (b : Opens X) := by
          calc
            U = e A := (e.apply_symm_apply U).symm
            _ = e (⨅ b ∈ A.right, DedekindCut.principal b) := by rw [hA]
            _ = ⨅ b ∈ A.right, e (DedekindCut.principal b) := by simp only [e.map_iInf]
            _ = ⨅ b ∈ A.right, (b : Opens X) := by simp only [he]
        conv_rhs => rw [hU]
        refine le_iInf₂ fun b hb ↦ sInf_le ⟨b, rfl, ?_⟩
        have hbGe : A ≤ DedekindCut.principal b :=
          hA ▸ iInf₂_le (f := fun c _ ↦ DedekindCut.principal c) b hb
        calc
          U = e A := (e.apply_symm_apply U).symm
          _ ≤ e (DedekindCut.principal b) := e.monotone hbGe
          _ = (b : Opens X) := he b
      · refine le_sInf ?_
        rintro V ⟨C, rfl, hUC⟩
        exact hUC

end CanonicalDMCompletion

section BezhanishviliCharacterization

variable {X : Type*} [TopologicalSpace X]

/-- Join-density of `CozeroOpens X` in `Opens X` is equivalent to `CompletelyRegularSpace X`. -/
theorem cozeroOpens_supDense_iff_completelyRegularSpace :
    (∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} = U) ↔
      CompletelyRegularSpace X := by
  constructor
  · intro hSup
    refine ⟨fun x K hK hxK ↦ ?_⟩
    let U : Opens X := ⟨Kᶜ, hK.isOpen_compl⟩
    have hxU : x ∈ ((sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} :
        Opens X) : Set X) := by
      rw [hSup U]
      exact hxK
    rw [Opens.coe_sSup, Set.mem_iUnion₂] at hxU
    rcases hxU with ⟨V, ⟨C, rfl, hCU⟩, hxC⟩
    rcases mem_cozeroSets_iff_exists_unitInterval.mp C.property with ⟨g, hg⟩
    have hgx : g x ≠ 0 := show x ∈ {y | g y ≠ 0} from hg ▸ hxC
    have hgx_pos : (0 : ℝ) < (g x : ℝ) :=
      lt_of_le_of_ne (unitInterval.nonneg (g x)) (Ne.symm (Subtype.coe_ne_coe.mpr hgx))
    let f : X → unitInterval := fun y ↦
      ⟨max 0 (1 - (g y : ℝ) / (g x : ℝ)),
        le_max_left _ _,
        max_le zero_le_one (sub_le_self 1 (div_nonneg (unitInterval.nonneg _) hgx_pos.le))⟩
    refine ⟨f, Continuous.subtype_mk
      (continuous_const.max (continuous_const.sub
        ((continuous_subtypeVal.comp g.continuous).div_const _))) _, ?_, fun y hyK ↦ ?_⟩
    · ext
      simp [f, div_self hgx_pos.ne']
    · have hyC : y ∉ ((C : Opens X) : Set X) := fun hyC ↦ hCU hyC hyK
      have hgy : g y = 0 := by
        by_contra hne
        exact hyC (hg ▸ hne)
      ext
      simp [f, hgy]
  · intro hCR U
    apply le_antisymm
    · refine sSup_le ?_
      rintro V ⟨C, rfl, hCU⟩
      exact hCU
    · intro x hxU
      rcases exists_cozeroSet_mem_subset_of_isOpen U.isOpen hxU with ⟨C, hC, hxC, hCU⟩
      let C' : CozeroOpens X := ⟨⟨C, isOpen_of_mem_cozeroSets hC⟩, hC⟩
      change x ∈ ((sSup {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ V ≤ U} :
        Opens X) : Set X)
      rw [Opens.coe_sSup, Set.mem_iUnion₂]
      exact ⟨(C' : Opens X), ⟨C', rfl, hCU⟩, hxC⟩

/-- A topological space in which every singleton is a zero set is a $T_1$ space. -/
theorem t1Space_of_singleton_mem_zeroSets
    (hSing : ∀ x : X, ({x} : Set X) ∈ zeroSets X) : T1Space X := by
  refine ⟨fun x ↦ ?_⟩
  have hOpen : IsOpen ({x} : Set X)ᶜ :=
    isOpen_of_mem_cozeroSets (compl_mem_cozeroSets_iff.mpr (hSing x))
  exact isOpen_compl_iff.mp hOpen

private theorem cozeroOpens_infDense_of_closure_singleton_mem_zeroSets
    (hClos : ∀ x : X, closure ({x} : Set X) ∈ zeroSets X) (U : Opens X) :
    sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U := by
  apply le_antisymm
  · intro x hx
    change x ∈ ((sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} :
      Opens X) : Set X) at hx
    rw [opens_coe_sInf] at hx
    have hx' : x ∈ ⋂ V ∈ {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧
      U ≤ V}, (V : Set X) :=
      interior_subset hx
    by_contra hxU
    have hClosSub : closure ({x} : Set X) ⊆ (U : Set X)ᶜ :=
      U.isOpen.isClosed_compl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxU)
    have hCoz : (closure ({x} : Set X))ᶜ ∈ cozeroSets X :=
      compl_mem_cozeroSets_iff.mpr (hClos x)
    let C : CozeroOpens X := ⟨⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩, hCoz⟩
    have hUC : U ≤ (C : Opens X) := Set.subset_compl_comm.mp hClosSub
    have hxC : x ∈ ((C : Opens X) : Set X) :=
      (Set.mem_iInter₂.mp hx') (C : Opens X) ⟨C, rfl, hUC⟩
    exact hxC (subset_closure rfl)
  · refine le_sInf ?_
    rintro V ⟨C, rfl, hUC⟩
    exact hUC

private theorem eq_top_of_cozeroOpens_infDense
    (hInf : ∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U)
    {U : Opens X} (hTop : ∀ C : CozeroOpens X, U ≤ (C : Opens X) → (C : Opens X) = ⊤) :
    U = ⊤ := by
  have hSet : {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = {⊤} := by
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨C, hCV, hUC⟩ ↦ hCV ▸ hTop C (hCV ▸ hUC),
      fun hV ↦ ⟨⊤, hV.symm, hV ▸ le_top⟩⟩
  rw [← hInf U, hSet, sInf_singleton]

/-- If every singleton in `X` is a zero set, then `CozeroOpens X` is meet-dense in `Opens X`. -/
theorem cozeroOpens_infDense_of_singleton_mem_zeroSets
    (hSing : ∀ x : X, ({x} : Set X) ∈ zeroSets X) (U : Opens X) :
    sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U := by
  have : T1Space X := t1Space_of_singleton_mem_zeroSets hSing
  exact cozeroOpens_infDense_of_closure_singleton_mem_zeroSets
    (fun x ↦ by simpa [isClosed_singleton.closure_eq] using hSing x) U

/-- In a $T_1$ space where `CozeroOpens X` is meet-dense in `Opens X`, every singleton is a
zero set. -/
theorem singleton_mem_zeroSets_of_cozeroOpens_infDense [T1Space X]
    (hInf : ∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U)
    (x : X) : ({x} : Set X) ∈ zeroSets X := by
  by_contra hxZero
  let U : Opens X := ⟨({x} : Set X)ᶜ, isClosed_singleton.isOpen_compl⟩
  have hTop : ∀ C : CozeroOpens X, U ≤ (C : Opens X) → (C : Opens X) = ⊤ := by
    intro C hUC
    have hSub : ((C : Opens X) : Set X)ᶜ ⊆ {x} := Set.compl_subset_comm.mp hUC
    have hNe : ((C : Opens X) : Set X)ᶜ ≠ {x} := by
      intro hEq
      apply hxZero
      rw [← hEq, ← compl_mem_cozeroSets_iff, compl_compl]
      exact C.property
    have hEmpty : ((C : Opens X) : Set X)ᶜ = ∅ :=
      (Set.subset_singleton_iff_eq.mp hSub).resolve_right hNe
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    by_contra hyC
    have : y ∈ ((C : Opens X) : Set X)ᶜ := hyC
    rw [hEmpty] at this
    exact this
  have hU : U = ⊤ := eq_top_of_cozeroOpens_infDense hInf hTop
  have hxUniv : x ∈ (U : Set X) := hU ▸ Set.mem_univ x
  exact hxUniv rfl

/-- For a $T_1$ space `X`, meet-density of `CozeroOpens X` in `Opens X` is equivalent to every
singleton being a zero set. -/
theorem cozeroOpens_infDense_iff_forall_singleton_mem_zeroSets [T1Space X] :
    (∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, (C : Opens X) = V ∧ U ≤ V} = U) ↔
      ∀ x : X, ({x} : Set X) ∈ zeroSets X :=
  ⟨singleton_mem_zeroSets_of_cozeroOpens_infDense, cozeroOpens_infDense_of_singleton_mem_zeroSets⟩

private theorem closure_singleton_subset_of_isOpen [CompletelyRegularSpace X]
    {x : X} {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    closure ({x} : Set X) ⊆ O := by
  rcases CompletelyRegularSpace.completely_regular x Oᶜ hO.isClosed_compl
      (Set.notMem_compl_iff.mpr hxO) with ⟨f, hfCont, hfx, hfO⟩
  have hClos : closure ({x} : Set X) ⊆ f ⁻¹' {0} :=
    (isClosed_singleton.preimage hfCont).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hfx)
  refine hClos.trans fun y hy ↦ ?_
  by_contra hyO
  have hfy : f y = 1 := hfO hyO
  rw [Set.mem_preimage, Set.mem_singleton_iff, hfy] at hy
  exact one_ne_zero hy

/-- General characterization valid for every topological space `X` (without assuming $T_0$):
`Opens X` is the canonical Dedekind–MacNeille completion of `CozeroOpens X` if and only if `X`
is completely regular and the closure of every singleton is a zero set. -/
theorem isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets :
    IsCanonicalDMCompletionOfCozero X ↔
      CompletelyRegularSpace X ∧ ∀ x : X, closure ({x} : Set X) ∈ zeroSets X := by
  constructor
  · -- Join-density gives complete regularity; meet-density forces `closure {x}` to be a
    -- zero set via the open complement `U = (closure {x})ᶜ`.
    rintro ⟨hSup, hInf⟩
    have hCR : CompletelyRegularSpace X :=
      cozeroOpens_supDense_iff_completelyRegularSpace.mp hSup
    refine ⟨hCR, fun x ↦ ?_⟩
    by_contra hxClos
    let U : Opens X := ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hTop : ∀ C : CozeroOpens X, U ≤ (C : Opens X) → (C : Opens X) = ⊤ := by
      intro C hUC
      have hSub : ((C : Opens X) : Set X)ᶜ ⊆ closure ({x} : Set X) := Set.compl_subset_comm.mp hUC
      have hxNotMem : x ∉ ((C : Opens X) : Set X)ᶜ := by
        intro hxC
        have hClosSub : closure ({x} : Set X) ⊆ ((C : Opens X) : Set X)ᶜ :=
          (C : Opens X).isOpen.isClosed_compl.closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr hxC)
        apply hxClos
        have hEq : ((C : Opens X) : Set X)ᶜ = closure ({x} : Set X) :=
          Set.Subset.antisymm hSub hClosSub
        rw [← hEq, ← compl_mem_cozeroSets_iff, compl_compl]
        exact C.property
      have hxC : x ∈ ((C : Opens X) : Set X) := not_not.mp hxNotMem
      have hClosSubC : closure ({x} : Set X) ⊆ ((C : Opens X) : Set X) :=
        closure_singleton_subset_of_isOpen (C : Opens X).isOpen hxC
      ext y
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      by_cases hy : y ∈ closure ({x} : Set X)
      · exact hClosSubC hy
      · exact hUC hy
    have hU : U = ⊤ := eq_top_of_cozeroOpens_infDense hInf hTop
    have hxU : x ∈ (U : Set X) := hU ▸ Set.mem_univ x
    exact hxU (subset_closure rfl)
  · -- Complete regularity gives join-density and zero-set closures give meet-density.
    rintro ⟨hCR, hClos⟩
    exact ⟨cozeroOpens_supDense_iff_completelyRegularSpace.mpr hCR,
      cozeroOpens_infDense_of_closure_singleton_mem_zeroSets hClos⟩

/-- If `X` is completely regular and every singleton is a zero set, then `Opens X` is the
canonical Dedekind–MacNeille completion of `CozeroOpens X`. -/
theorem isCanonicalDMCompletionOfCozero_of_completelyRegularSpace_of_singleton_zeroSets
    [CompletelyRegularSpace X] (hSing : ∀ x : X, ({x} : Set X) ∈ zeroSets X) :
    IsCanonicalDMCompletionOfCozero X :=
  ⟨cozeroOpens_supDense_iff_completelyRegularSpace.mpr ‹CompletelyRegularSpace X›,
    cozeroOpens_infDense_of_singleton_mem_zeroSets hSing⟩

/-- Bezhanishvili's characterization for $T_0$ spaces: `Opens X` is the canonical
Dedekind–MacNeille completion of `CozeroOpens X` if and only if `X` is completely regular and
every singleton in `X` is a zero set. -/
theorem isCanonicalDMCompletionOfCozero_iff [T0Space X] :
    IsCanonicalDMCompletionOfCozero X ↔
      CompletelyRegularSpace X ∧ ∀ x : X, ({x} : Set X) ∈ zeroSets X := by
  constructor
  · intro h
    rcases isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets.mp h with ⟨hCR, hClos⟩
    have : T35Space X := ⟨⟩
    refine ⟨hCR, fun x ↦ ?_⟩
    simpa [isClosed_singleton.closure_eq] using hClos x
  · rintro ⟨hCR, hSing⟩
    exact @isCanonicalDMCompletionOfCozero_of_completelyRegularSpace_of_singleton_zeroSets
      X _ hCR hSing

/-- Variant of Bezhanishvili's characterization in terms of `T35Space X`. -/
theorem isCanonicalDMCompletionOfCozero_iff_t35Space [T0Space X] :
    IsCanonicalDMCompletionOfCozero X ↔
      T35Space X ∧ ∀ x : X, ({x} : Set X) ∈ zeroSets X := by
  rw [isCanonicalDMCompletionOfCozero_iff]
  exact ⟨fun ⟨hCR, hSing⟩ ↦ ⟨⟨⟩, hSing⟩, fun ⟨hT35, hSing⟩ ↦ ⟨hT35.toCompletelyRegularSpace,
    hSing⟩⟩

/-- For a $T_0$ space `X`, `Opens X` is canonically order-isomorphic to
`DedekindCut (CozeroOpens X)` if and only if `X` is completely regular and every singleton is a
zero set. -/
theorem exists_orderIso_dedekindCut_cozeroOpens_iff [T0Space X] :
    (∃ e : DedekindCut (CozeroOpens X) ≃o Opens X,
      ∀ C : CozeroOpens X, e (DedekindCut.principal C) = (C : Opens X)) ↔
      CompletelyRegularSpace X ∧ ∀ x : X, ({x} : Set X) ∈ zeroSets X :=
  isCanonicalDMCompletionOfCozero_iff_exists_orderIso.symm.trans
    isCanonicalDMCompletionOfCozero_iff

/-- For every metric space `M`, `Opens M` is the canonical Dedekind–MacNeille completion of
`CozeroOpens M`. -/
theorem isCanonicalDMCompletionOfCozero_of_metricSpace {M : Type*} [MetricSpace M] :
    IsCanonicalDMCompletionOfCozero M := by
  refine isCanonicalDMCompletionOfCozero_of_completelyRegularSpace_of_singleton_zeroSets fun x ↦ ?_
  rw [zeroSets_def]
  refine ⟨⟨fun y ↦ dist y x, continuous_id.dist continuous_const⟩, ?_⟩
  ext y
  simp [ContinuousMap.zeroSet_def, dist_eq_zero, eq_comm]

/-- `Opens ℝ` is the canonical Dedekind–MacNeille completion of `CozeroOpens ℝ`. -/
theorem isCanonicalDMCompletionOfCozero_real :
    IsCanonicalDMCompletionOfCozero ℝ :=
  isCanonicalDMCompletionOfCozero_of_metricSpace

private theorem indiscrete_isOpen_iff (s : Set (WithTopology Bool ⊤)) :
    IsOpen s ↔ s = ∅ ∨ s = Set.univ := by
  rw [WithTopology.isOpen_iff ⊤, @isOpen_top_iff Bool]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hEmpty | hUniv
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have : WithTopology.ofTopology x ∈ WithTopology.toTopology ⊤ ⁻¹' s := hx
      rw [hEmpty] at this
      exact this
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      change WithTopology.ofTopology x ∈ WithTopology.toTopology ⊤ ⁻¹' s
      rw [hUniv]
      trivial
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem indiscrete_completelyRegular :
    CompletelyRegularSpace (WithTopology Bool ⊤) := by
  refine ⟨fun x K hK hxK ↦ ?_⟩
  rcases (indiscrete_isOpen_iff Kᶜ).mp hK.isOpen_compl with hComplEmpty | hComplUniv
  · exfalso
    have : x ∈ Kᶜ := hxK
    rw [hComplEmpty] at this
    exact this
  · have hK_empty : K = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hyK
      have : y ∈ Kᶜ := hComplUniv ▸ Set.mem_univ y
      exact this hyK
    subst hK_empty
    exact ⟨0, continuous_const, rfl, fun _ h ↦ False.elim h⟩

/-- Without `[T0Space X]`, `IsCanonicalDMCompletionOfCozero X` does not imply that singletons are
zero sets: the two-point indiscrete space `WithTopology Bool ⊤` provides a counterexample. -/
theorem exists_not_t0Space_isCanonicalDMCompletionOfCozero_not_singleton_zeroSets :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsCanonicalDMCompletionOfCozero X ∧
        CompletelyRegularSpace X ∧
        ¬ T0Space X ∧
        ¬ (∀ x : X, ({x} : Set X) ∈ zeroSets X) := by
  let X := WithTopology Bool ⊤
  have hCR : CompletelyRegularSpace X := indiscrete_completelyRegular
  refine ⟨X, inferInstance, ?_, hCR, ?_, ?_⟩
  · refine isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets.mpr ⟨hCR, fun x ↦ ?_⟩
    have hUniv : closure ({x} : Set X) = Set.univ := by
      apply Set.eq_univ_of_forall fun y ↦ ?_
      rw [mem_closure_iff]
      intro O hO hyO
      rcases (indiscrete_isOpen_iff O).mp hO with rfl | rfl
      · exact False.elim hyO
      · exact ⟨x, trivial, rfl⟩
    rw [hUniv, ← Set.compl_empty]
    refine compl_mem_cozeroSets_iff.mp ?_
    rw [compl_compl]
    exact mem_cozeroSets_of_isClopen isClopen_empty
  · intro hT0
    let a : X := WithTopology.toTopology ⊤ true
    let b : X := WithTopology.toTopology ⊤ false
    have hInsep : Inseparable a b := by
      rw [inseparable_iff_forall_isOpen]
      intro O hO
      rcases (indiscrete_isOpen_iff O).mp hO with rfl | rfl <;> simp
    have hBool : true = false := congrArg WithTopology.ofTopology hInsep.eq
    cases hBool
  · intro hSing
    let a : X := WithTopology.toTopology ⊤ true
    have hOpen : IsOpen ({a} : Set X)ᶜ :=
      isOpen_of_mem_cozeroSets (compl_mem_cozeroSets_iff.mpr (hSing a))
    rcases (indiscrete_isOpen_iff ({a} : Set X)ᶜ).mp hOpen with hEmpty | hTop
    · let b : X := WithTopology.toTopology ⊤ false
      have hb : b ∈ ({a} : Set X)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, a, b]
        intro hEq
        cases congrArg WithTopology.ofTopology hEq
      rw [hEmpty] at hb
      exact hb
    · have ha : a ∈ ({a} : Set X)ᶜ := hTop ▸ Set.mem_univ a
      exact ha rfl

end BezhanishviliCharacterization

end TopologicalSpace
