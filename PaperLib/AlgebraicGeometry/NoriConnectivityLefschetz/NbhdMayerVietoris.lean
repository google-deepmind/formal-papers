/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NeighborhoodCohomology
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair
import Mathlib.Topology.Separation.Regular

/-!
# Neighborhood Mayer–Vietoris and subset strong excision

This module establishes the neighborhood Mayer–Vietoris long exact sequence for closed pairs in a
normal space and derives subset strong excision.

## Main declarations

* `AlgebraicGeometry.nbhdMVToBiprod`, `AlgebraicGeometry.nbhdMVFromBiprod`,
  `AlgebraicGeometry.nbhdMVδ`: morphisms of the neighborhood Mayer–Vietoris sequence.
* `AlgebraicGeometry.nbhdMVToBiprod_naturality`, `AlgebraicGeometry.nbhdMVFromBiprod_naturality`,
  `AlgebraicGeometry.nbhdMVδ_naturality`: naturality of the Mayer–Vietoris morphisms.
* `AlgebraicGeometry.nbhdMV_exact₁`, `AlgebraicGeometry.nbhdMV_exact₂`,
  `AlgebraicGeometry.nbhdMV_exact₃`, `AlgebraicGeometry.mono_nbhdMVToBiprod_zero`: exactness.
* `AlgebraicGeometry.isIso_nbhdCohomologyMap_excision`: subset strong excision for closed triples
  in a normal space.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Topology
open TauCeti

namespace AlgebraicGeometry

section NbhdMV

variable {X : TopCat.{0}} {A₁ A₂ B₁ B₂ : Set X}

private lemma moduleCat_neg_apply {M N : ModuleCat.{0} ℚ} (f : M ⟶ N) (x : M) :
    (-f) x = -(f x) :=
  rfl

private lemma biprod_decomp {M N : ModuleCat.{0} ℚ} (w : ↑(M ⊞ N)) :
    w = (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) w) +
      (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) w) := by
  have hid := ConcreteCategory.congr_hom (biprod.total (X := M) (Y := N)) w
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using hid.symm

private lemma biprod_eq_zero_of_fst_snd {M N : ModuleCat.{0} ℚ} {w : ↑(M ⊞ N)}
    (h1 : (biprod.fst : M ⊞ N ⟶ M) w = 0)
    (h2 : (biprod.snd : M ⊞ N ⟶ N) w = 0) : w = 0 := by
  rw [biprod_decomp w, h1, h2, map_zero, map_zero, add_zero]

/-- The first map `ℋ^n(X; A₁ ∪ A₂, B₁ ∪ B₂) ⟶ ℋ^n(X; A₁, B₁) ⊞ ℋ^n(X; A₂, B₂)` of the
neighborhood Mayer–Vietoris sequence. -/
def nbhdMVToBiprod (n : ℕ) :
    nbhdCohomology X (A₁ ∪ A₂) (B₁ ∪ B₂) n ⟶
      nbhdCohomology X A₁ B₁ n ⊞ nbhdCohomology X A₂ B₂ n :=
  biprod.lift
    (nbhdCohomologyRes Set.subset_union_left Set.subset_union_left n)
    (nbhdCohomologyRes Set.subset_union_right Set.subset_union_right n)

/-- The second map `ℋ^n(X; A₁, B₁) ⊞ ℋ^n(X; A₂, B₂) ⟶ ℋ^n(X; A₁ ∩ A₂, B₁ ∩ B₂)` of the
neighborhood Mayer–Vietoris sequence. -/
def nbhdMVFromBiprod (n : ℕ) :
    nbhdCohomology X A₁ B₁ n ⊞ nbhdCohomology X A₂ B₂ n ⟶
      nbhdCohomology X (A₁ ∩ A₂) (B₁ ∩ B₂) n :=
  biprod.desc
    (nbhdCohomologyRes Set.inter_subset_left Set.inter_subset_left n)
    (-nbhdCohomologyRes Set.inter_subset_right Set.inter_subset_right n)

/-- First projection of `nbhdMVToBiprod` is restriction to `(A₁, B₁)`. -/
@[reassoc (attr := simp)]
lemma nbhdMVToBiprod_fst (n : ℕ) :
    nbhdMVToBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n ≫ biprod.fst =
      nbhdCohomologyRes Set.subset_union_left Set.subset_union_left n :=
  biprod.lift_fst _ _

/-- Second projection of `nbhdMVToBiprod` is restriction to `(A₂, B₂)`. -/
@[reassoc (attr := simp)]
lemma nbhdMVToBiprod_snd (n : ℕ) :
    nbhdMVToBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n ≫ biprod.snd =
      nbhdCohomologyRes Set.subset_union_right Set.subset_union_right n :=
  biprod.lift_snd _ _

/-- First summand of `nbhdMVFromBiprod` is restriction from `(A₁, B₁)`. -/
@[reassoc (attr := simp)]
lemma inl_nbhdMVFromBiprod (n : ℕ) :
    biprod.inl ≫ nbhdMVFromBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n =
      nbhdCohomologyRes Set.inter_subset_left Set.inter_subset_left n :=
  biprod.inl_desc _ _

/-- Second summand of `nbhdMVFromBiprod` is negated restriction from `(A₂, B₂)`. -/
@[reassoc (attr := simp)]
lemma inr_nbhdMVFromBiprod (n : ℕ) :
    biprod.inr ≫ nbhdMVFromBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n =
      -nbhdCohomologyRes Set.inter_subset_right Set.inter_subset_right n :=
  biprod.inr_desc _ _

/-- The composite `nbhdMVToBiprod ≫ nbhdMVFromBiprod` vanishes. -/
@[reassoc (attr := simp)]
lemma nbhdMVToBiprod_fromBiprod (n : ℕ) :
    nbhdMVToBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n ≫
      nbhdMVFromBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n = 0 := by
  rw [nbhdMVToBiprod, nbhdMVFromBiprod, biprod.lift_desc, Preadditive.comp_neg,
    nbhdCohomologyRes_comp, nbhdCohomologyRes_comp, add_neg_cancel]

/-- Naturality of `nbhdMVToBiprod` under continuous maps. -/
@[reassoc]
lemma nbhdMVToBiprod_naturality {Y : TopCat.{0}} {A₁' A₂' B₁' B₂' : Set Y}
    (f : X ⟶ Y) (hfA₁ : Set.MapsTo f A₁ A₁') (hfA₂ : Set.MapsTo f A₂ A₂')
    (hfB₁ : Set.MapsTo f B₁ B₁') (hfB₂ : Set.MapsTo f B₂ B₂') (n : ℕ) :
    nbhdMVToBiprod (A₁ := A₁') (A₂ := A₂') (B₁ := B₁') (B₂ := B₂') n ≫
        biprod.map (nbhdCohomologyMap f hfA₁ hfB₁ n) (nbhdCohomologyMap f hfA₂ hfB₂ n) =
      nbhdCohomologyMap f (hfA₁.union_union hfA₂) (hfB₁.union_union hfB₂) n ≫
        nbhdMVToBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n := by
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.map_fst, nbhdMVToBiprod_fst_assoc, Category.assoc,
      nbhdMVToBiprod_fst, nbhdCohomologyRes_comp_map, nbhdCohomologyMap_comp_res]
  · rw [Category.assoc, biprod.map_snd, nbhdMVToBiprod_snd_assoc, Category.assoc,
      nbhdMVToBiprod_snd, nbhdCohomologyRes_comp_map, nbhdCohomologyMap_comp_res]

/-- Naturality of `nbhdMVFromBiprod` under continuous maps. -/
@[reassoc]
lemma nbhdMVFromBiprod_naturality {Y : TopCat.{0}} {A₁' A₂' B₁' B₂' : Set Y}
    (f : X ⟶ Y) (hfA₁ : Set.MapsTo f A₁ A₁') (hfA₂ : Set.MapsTo f A₂ A₂')
    (hfB₁ : Set.MapsTo f B₁ B₁') (hfB₂ : Set.MapsTo f B₂ B₂') (n : ℕ) :
    nbhdMVFromBiprod (A₁ := A₁') (A₂ := A₂') (B₁ := B₁') (B₂ := B₂') n ≫
        nbhdCohomologyMap f (hfA₁.inter_inter hfA₂) (hfB₁.inter_inter hfB₂) n =
      biprod.map (nbhdCohomologyMap f hfA₁ hfB₁ n) (nbhdCohomologyMap f hfA₂ hfB₂ n) ≫
        nbhdMVFromBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n := by
  apply biprod.hom_ext'
  · rw [inl_nbhdMVFromBiprod_assoc, biprod.inl_map_assoc, inl_nbhdMVFromBiprod,
      nbhdCohomologyRes_comp_map, nbhdCohomologyMap_comp_res]
  · rw [inr_nbhdMVFromBiprod_assoc, biprod.inr_map_assoc, inr_nbhdMVFromBiprod,
      Preadditive.neg_comp, Preadditive.comp_neg, nbhdCohomologyRes_comp_map,
      nbhdCohomologyMap_comp_res]

/-- Openness of `U` pulled back to any subtype `W`. -/
private lemma isOpen_preimage_union {U W : Set X} (hU : IsOpen U) :
    IsOpen ((↑) ⁻¹' U : Set ↥W) :=
  hU.preimage continuous_subtypeVal

/-- The union open neighborhood pair of `P₁` and `P₂`. -/
private abbrev openNhdPairUnion (P₁ : OpenNhdPair X A₁ B₁) (P₂ : OpenNhdPair X A₂ B₂) :
    OpenNhdPair X (A₁ ∪ A₂) (B₁ ∪ B₂) where
  U := P₁.U ∪ P₂.U
  V := P₁.V ∪ P₂.V
  isOpen_U := P₁.isOpen_U.union P₂.isOpen_U
  isOpen_V := P₁.isOpen_V.union P₂.isOpen_V
  subset_U := Set.union_subset_union P₁.subset_U P₂.subset_U
  subset_V := Set.union_subset_union P₁.subset_V P₂.subset_V
  V_subset_U := Set.union_subset_union P₁.V_subset_U P₂.V_subset_U

/-- The intersection open neighborhood pair of `P₁` and `P₂`. -/
private abbrev openNhdPairInter (P₁ : OpenNhdPair X A₁ B₁) (P₂ : OpenNhdPair X A₂ B₂) :
    OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂) where
  U := P₁.U ∩ P₂.U
  V := P₁.V ∩ P₂.V
  isOpen_U := P₁.isOpen_U.inter P₂.isOpen_U
  isOpen_V := P₁.isOpen_V.inter P₂.isOpen_V
  subset_U := Set.inter_subset_inter P₁.subset_U P₂.subset_U
  subset_V := Set.inter_subset_inter P₁.subset_V P₂.subset_V
  V_subset_U := Set.inter_subset_inter P₁.V_subset_U P₂.V_subset_U

/-- Lift a kernel element of `nbhdMVToBiprod` to a representative killed by the singular pair
Mayer–Vietoris map on a pair `(P₁, P₂)`. -/
private lemma exists_pair_mv_toBiprod_eq_zero {n : ℕ}
    {x : nbhdCohomology X (A₁ ∪ A₂) (B₁ ∪ B₂) n}
    (hx : nbhdMVToBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n x = 0) :
    ∃ (P₁ : OpenNhdPair X A₁ B₁) (P₂ : OpenNhdPair X A₂ B₂)
      (y' : (TopPair.ofInclusion (openNhdPairUnion P₁ P₂).V_subset_U).singularCohomology
        ratMod ℚ ratMod n),
      nbhdCohomologyι n (openNhdPairUnion P₁ P₂) y' = x ∧
        TopCat.singularCohomologyPairMayerVietorisToBiprod ratMod ℚ ratMod
          P₁.V_subset_U P₂.V_subset_U n y' = 0 := by
  have hx1 : nbhdCohomologyRes Set.subset_union_left Set.subset_union_left n x = 0 := by
    have h1 := congrArg (fun z ↦ (biprod.fst : nbhdCohomology X A₁ B₁ n ⊞
      nbhdCohomology X A₂ B₂ n ⟶ nbhdCohomology X A₁ B₁ n) z) hx
    rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_fst, map_zero] at h1
    exact h1
  have hx2 : nbhdCohomologyRes Set.subset_union_right Set.subset_union_right n x = 0 := by
    have h2 := congrArg (fun z ↦ (biprod.snd : nbhdCohomology X A₁ B₁ n ⊞
      nbhdCohomology X A₂ B₂ n ⟶ nbhdCohomology X A₂ B₂ n) z) hx
    rw [← ConcreteCategory.comp_apply, nbhdMVToBiprod_snd, map_zero] at h2
    exact h2
  obtain ⟨P, -, y, rfl⟩ := exists_nbhdCohomologyι_eq x ⊥
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res, nbhdCohomologyι_eq_zero_iff] at hx1 hx2
  obtain ⟨P₁, hP₁, hP₁0⟩ := hx1
  obtain ⟨P₂, hP₂, hP₂0⟩ := hx2
  have hPU : P ≤ openNhdPairUnion P₁ P₂ :=
    ⟨Set.union_subset hP₁.1 hP₂.1, Set.union_subset hP₁.2 hP₂.2⟩
  refine ⟨P₁, P₂, TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPU) n y,
    singularCohomologyMap_comp_nbhdCohomologyι_apply n hPU y, ?_⟩
  refine biprod_eq_zero_of_fst_snd ?_ ?_
  · rw [← ConcreteCategory.comp_apply, TopCat.singularCohomologyPairMayerVietorisToBiprod_fst,
      ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hfac : TopPair.ofInclusionMap P₁.V_subset_U
          (Set.union_subset_union P₁.V_subset_U P₂.V_subset_U)
          (ContinuousMap.inclusion Set.subset_union_left)
          (fun _ hx ↦ Set.subset_union_left hx) ≫
          OpenNhdPair.inclMap hPU = OpenNhdPair.inclMap hP₁ :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
          ofInclusionMap_fst_val]
        rfl
    rw [hfac, hP₁0]
  · rw [← ConcreteCategory.comp_apply, TopCat.singularCohomologyPairMayerVietorisToBiprod_snd,
      ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hfac : TopPair.ofInclusionMap P₂.V_subset_U
          (Set.union_subset_union P₁.V_subset_U P₂.V_subset_U)
          (ContinuousMap.inclusion Set.subset_union_right)
          (fun _ hx ↦ Set.subset_union_right hx) ≫
          OpenNhdPair.inclMap hPU = OpenNhdPair.inclMap hP₂ :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
          ofInclusionMap_fst_val]
        rfl
    rw [hfac, hP₂0]

/-- In degree `0`, `ℋ^0(X; A₁ ∪ A₂, B₁ ∪ B₂) ⟶ ℋ^0(X; A₁, B₁) ⊞ ℋ^0(X; A₂, B₂)` is injective. -/
theorem mono_nbhdMVToBiprod_zero :
    Mono (nbhdMVToBiprod (X := X) (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) 0) := by
  rw [ModuleCat.mono_iff_injective]
  intro x₁ x₂ hEq
  rw [← sub_eq_zero] at hEq ⊢
  rw [← map_sub] at hEq
  obtain ⟨P₁, P₂, y', hy', hy'0⟩ := exists_pair_mv_toBiprod_eq_zero hEq
  have hinj := (ModuleCat.mono_iff_injective _).1
    (TopCat.mono_singularCohomologyPairMayerVietorisToBiprod_zero ratMod ℚ ratMod
      P₁.V_subset_U P₂.V_subset_U
      (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
      (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V))
  have hy0 : y' = 0 := hinj (hy'0.trans (map_zero _).symm)
  rw [← hy', hy0, map_zero]

/-- Component map `H^n(P.U, P.V) ⟶ ℋ^m(X; A₁ ∪ A₂, B₁ ∪ B₂)` using a chosen pair `(P₁, P₂)` with
`P ≤ openNhdPairInter P₁ P₂`. -/
private def nbhdMVδComp (P : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂))
    (P₁ : OpenNhdPair X A₁ B₁) (P₂ : OpenNhdPair X A₂ B₂)
    (hle : P ≤ openNhdPairInter P₁ P₂) (n m : ℕ) (h : n + 1 = m := by lia) :
    (TopPair.ofInclusion P.V_subset_U).singularCohomology ratMod ℚ ratMod n ⟶
      nbhdCohomology X (A₁ ∪ A₂) (B₁ ∪ B₂) m :=
  TopPair.singularCohomologyMap (OpenNhdPair.inclMap hle) n ≫
    TopCat.singularCohomologyPairMayerVietorisδ ratMod ℚ ratMod P₁.V_subset_U P₂.V_subset_U
      (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
      (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V) n m h ≫
    nbhdCohomologyι m (openNhdPairUnion P₁ P₂)

/-- Refining `(S₁, S₂)` to `(R₁, R₂)` does not change `nbhdMVδComp`. -/
private lemma nbhdMVδComp_refine {S : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂)}
    {S₁ R₁ : OpenNhdPair X A₁ B₁} {S₂ R₂ : OpenNhdPair X A₂ B₂}
    (hS : S ≤ openNhdPairInter S₁ S₂) (h1 : S₁ ≤ R₁) (h2 : S₂ ≤ R₂)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdMVδComp S S₁ S₂ hS n m h =
      nbhdMVδComp S R₁ R₂
        (hS.trans ⟨Set.inter_subset_inter h1.1 h2.1, Set.inter_subset_inter h1.2 h2.2⟩) n m h := by
  have hunion : openNhdPairUnion S₁ S₂ ≤ openNhdPairUnion R₁ R₂ :=
    ⟨Set.union_subset_union h1.1 h2.1, Set.union_subset_union h1.2 h2.2⟩
  dsimp only [nbhdMVδComp]
  rw [← singularCohomologyMap_comp_nbhdCohomologyι m hunion]
  have hnat := TopCat.singularCohomologyPairMayerVietorisδ_naturality_of_subset ratMod ℚ ratMod
    R₁.V_subset_U R₂.V_subset_U
    (isOpen_preimage_union R₁.isOpen_U) (isOpen_preimage_union R₂.isOpen_U)
    (isOpen_preimage_union R₁.isOpen_V) (isOpen_preimage_union R₂.isOpen_V)
    S₁.V_subset_U S₂.V_subset_U
    (isOpen_preimage_union S₁.isOpen_U) (isOpen_preimage_union S₂.isOpen_U)
    (isOpen_preimage_union S₁.isOpen_V) (isOpen_preimage_union S₂.isOpen_V)
    h1.1 h2.1 h1.2 h2.2 n m h
  have hunion_eq : OpenNhdPair.inclMap hunion =
      TopPair.ofInclusionMap (Set.union_subset_union R₁.V_subset_U R₂.V_subset_U)
        (Set.union_subset_union S₁.V_subset_U S₂.V_subset_U)
        (ContinuousMap.inclusion (Set.union_subset_union h1.1 h2.1))
        (fun _ hx ↦ Set.union_subset_union h1.2 h2.2 hx) :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
  have hSR : openNhdPairInter S₁ S₂ ≤ openNhdPairInter R₁ R₂ :=
    ⟨Set.inter_subset_inter h1.1 h2.1, Set.inter_subset_inter h1.2 h2.2⟩
  have hmap : TopPair.ofInclusionMap (Set.inter_subset_inter R₁.V_subset_U R₂.V_subset_U)
        (Set.inter_subset_inter S₁.V_subset_U S₂.V_subset_U)
        (ContinuousMap.inclusion (Set.inter_subset_inter h1.1 h2.1))
        (fun _ hx ↦ Set.inter_subset_inter h1.2 h2.2 hx) ≫
        OpenNhdPair.inclMap hS =
      OpenNhdPair.inclMap (hS.trans hSR) :=
    topPair_ofInclusion_hom_ext fun _ ↦ by
      simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
        ofInclusionMap_fst_val]
      rfl
  rw [hunion_eq,
    ← Category.assoc (TopCat.singularCohomologyPairMayerVietorisδ _ _ _ _ _ _ _ _ _ _ _ _),
    hnat, Category.assoc, ← TopPair.singularCohomologyMap_comp_assoc, hmap]

/-- `nbhdMVδComp` is compatible with refining `P ≤ Q` and replacing `(P₁, P₂)` by `(Q₁, Q₂)`. -/
private lemma nbhdMVδComp_compat {P Q : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂)} (hPQ : P ≤ Q)
    (P₁ Q₁ : OpenNhdPair X A₁ B₁) (P₂ Q₂ : OpenNhdPair X A₂ B₂)
    (hP : P ≤ openNhdPairInter P₁ P₂) (hQ : Q ≤ openNhdPairInter Q₁ Q₂)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) n ≫
        nbhdMVδComp Q Q₁ Q₂ hQ n m h = nbhdMVδComp P P₁ P₂ hP n m h := by
  let R₁ : OpenNhdPair X A₁ B₁ :=
    ⟨P₁.U ∩ Q₁.U, P₁.V ∩ Q₁.V, P₁.isOpen_U.inter Q₁.isOpen_U, P₁.isOpen_V.inter Q₁.isOpen_V,
      Set.subset_inter P₁.subset_U Q₁.subset_U, Set.subset_inter P₁.subset_V Q₁.subset_V,
      Set.inter_subset_inter P₁.V_subset_U Q₁.V_subset_U⟩
  let R₂ : OpenNhdPair X A₂ B₂ :=
    ⟨P₂.U ∩ Q₂.U, P₂.V ∩ Q₂.V, P₂.isOpen_U.inter Q₂.isOpen_U, P₂.isOpen_V.inter Q₂.isOpen_V,
      Set.subset_inter P₂.subset_U Q₂.subset_U, Set.subset_inter P₂.subset_V Q₂.subset_V,
      Set.inter_subset_inter P₂.V_subset_U Q₂.V_subset_U⟩
  have hPR₁ : P₁ ≤ R₁ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  have hPR₂ : P₂ ≤ R₂ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  have hQR₁ : Q₁ ≤ R₁ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  have hQR₂ : Q₂ ≤ R₂ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  rw [nbhdMVδComp_refine hP hPR₁ hPR₂ n m h, nbhdMVδComp_refine hQ hQR₁ hQR₂ n m h]
  dsimp only [nbhdMVδComp]
  rw [← TopPair.singularCohomologyMap_comp_assoc]
  congr 2
  exact topPair_ofInclusion_hom_ext fun _ ↦ by
    simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply]

section Normal

variable [NormalSpace X]

/-- Separating two closed sets inside an open neighborhood of their intersection in a normal
space. -/
private lemma exists_isOpen_inter_subset {s t W : Set X} (hs : IsClosed s) (ht : IsClosed t)
    (hW : IsOpen W) (hstW : s ∩ t ⊆ W) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ s ⊆ U ∧ t ⊆ V ∧ U ∩ V ⊆ W := by
  have hmem : W ∈ 𝓝ˢ (s ∩ t) := hW.mem_nhdsSet.2 hstW
  rw [hs.nhdsSet_inter_eq ht, Filter.mem_inf_iff] at hmem
  obtain ⟨S, hS, T, hT, hST⟩ := hmem
  obtain ⟨U, hUo, hsU, hUS⟩ := mem_nhdsSet_iff_exists.1 hS
  obtain ⟨V, hVo, htV, hVT⟩ := mem_nhdsSet_iff_exists.1 hT
  exact ⟨U, V, hUo, hVo, hsU, htV,
    (Set.inter_subset_inter hUS hVT).trans (by rw [← hST])⟩

/-- Given `P : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂)` for closed `A₁, A₂, B₁, B₂` with `Bᵢ ⊆ Aᵢ`,
find open neighborhood pairs `P₁` of `(A₁, B₁)` and `P₂` of `(A₂, B₂)` whose intersection lies
inside `P`. -/
private lemma exists_nbhdPair_inter_le (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂)
    (P : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂)) :
    ∃ (P₁ : OpenNhdPair X A₁ B₁) (P₂ : OpenNhdPair X A₂ B₂),
      P₁.U ∩ P₂.U ⊆ P.U ∧ P₁.V ∩ P₂.V ⊆ P.V := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hA₁U₁, hA₂U₂, hUinter⟩ :=
    exists_isOpen_inter_subset hA₁ hA₂ P.isOpen_U P.subset_U
  obtain ⟨V₁, V₂, hV₁, hV₂, hB₁V₁, hB₂V₂, hVinter⟩ :=
    exists_isOpen_inter_subset hB₁ hB₂ P.isOpen_V P.subset_V
  refine ⟨⟨U₁, V₁ ∩ U₁, hU₁, hV₁.inter hU₁, hA₁U₁,
      Set.subset_inter hB₁V₁ (hB₁A₁.trans hA₁U₁), Set.inter_subset_right⟩,
    ⟨U₂, V₂ ∩ U₂, hU₂, hV₂.inter hU₂, hA₂U₂,
      Set.subset_inter hB₂V₂ (hB₂A₂.trans hA₂U₂), Set.inter_subset_right⟩,
    hUinter,
    (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left).trans hVinter⟩

/-- The connecting morphism `ℋ^n(X; A₁ ∩ A₂, B₁ ∩ B₂) ⟶ ℋ^m(X; A₁ ∪ A₂, B₁ ∪ B₂)` (`n + 1 = m`)
of the neighborhood Mayer–Vietoris sequence for closed pairs in a normal space. -/
def nbhdMVδ (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂) (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdCohomology X (A₁ ∩ A₂) (B₁ ∩ B₂) n ⟶ nbhdCohomology X (A₁ ∪ A₂) (B₁ ∪ B₂) m :=
  nbhdCohomologyDesc
    (fun P ↦
      let hEx := exists_nbhdPair_inter_le hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ P
      nbhdMVδComp P hEx.choose hEx.choose_spec.choose hEx.choose_spec.choose_spec n m h)
    (fun _ _ hPQ ↦ nbhdMVδComp_compat hPQ _ _ _ _ _ _ n m h)

/-- Evaluating `nbhdMVδ` on `openNhdPairInter P₁ P₂` recovers the singular pair Mayer–Vietoris
connecting morphism followed by `nbhdCohomologyι`. -/
@[reassoc]
private lemma nbhdCohomologyι_nbhdMVδ (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂)
    (P₁ : OpenNhdPair X A₁ B₁) (P₂ : OpenNhdPair X A₂ B₂) {n m : ℕ} {h : n + 1 = m} :
    nbhdCohomologyι n (openNhdPairInter P₁ P₂) ≫
        nbhdMVδ hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ n m h =
      TopCat.singularCohomologyPairMayerVietorisδ ratMod ℚ ratMod P₁.V_subset_U P₂.V_subset_U
          (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
          (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V) n m h ≫
        nbhdCohomologyι m (openNhdPairUnion P₁ P₂) := by
  rw [nbhdMVδ, nbhdCohomologyι_desc]
  let hEx := exists_nbhdPair_inter_le hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ (openNhdPairInter P₁ P₂)
  have hEq := nbhdMVδComp_compat (le_refl (openNhdPairInter P₁ P₂)) P₁ hEx.choose P₂
    hEx.choose_spec.choose (le_refl _) hEx.choose_spec.choose_spec n m h
  rw [OpenNhdPair.inclMap_id, TopPair.singularCohomologyMap_id, Category.id_comp] at hEq
  rw [hEq, nbhdMVδComp, OpenNhdPair.inclMap_id, TopPair.singularCohomologyMap_id, Category.id_comp]

/-- Naturality of `nbhdMVδ` under continuous maps between normal spaces. -/
@[reassoc]
lemma nbhdMVδ_naturality {Y : TopCat.{0}} [NormalSpace Y] {A₁' A₂' B₁' B₂' : Set Y}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂)
    (hA₁' : IsClosed A₁') (hA₂' : IsClosed A₂') (hB₁' : IsClosed B₁') (hB₂' : IsClosed B₂')
    (hB₁A₁' : B₁' ⊆ A₁') (hB₂A₂' : B₂' ⊆ A₂')
    (f : X ⟶ Y) (hfA₁ : Set.MapsTo f A₁ A₁') (hfA₂ : Set.MapsTo f A₂ A₂')
    (hfB₁ : Set.MapsTo f B₁ B₁') (hfB₂ : Set.MapsTo f B₂ B₂')
    (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdMVδ hA₁' hA₂' hB₁' hB₂' hB₁A₁' hB₂A₂' n m h ≫
        nbhdCohomologyMap f (hfA₁.union_union hfA₂) (hfB₁.union_union hfB₂) m =
      nbhdCohomologyMap f (hfA₁.inter_inter hfA₂) (hfB₁.inter_inter hfB₂) n ≫
        nbhdMVδ hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ n m h := by
  refine nbhdCohomology_hom_ext fun Q ↦ ?_
  obtain ⟨Q₁, Q₂, hQU, hQV⟩ := exists_nbhdPair_inter_le hA₁' hA₂' hB₁' hB₂' hB₁A₁' hB₂A₂' Q
  have hle : Q ≤ openNhdPairInter Q₁ Q₂ := ⟨hQU, hQV⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_assoc n hle,
    ← singularCohomologyMap_comp_nbhdCohomologyι_assoc n hle]
  congr 1
  rw [nbhdCohomologyι_nbhdMVδ_assoc, nbhdCohomologyι_map, nbhdCohomologyι_map_assoc]
  let P₁ := Q₁.comap f hfA₁ hfB₁
  let P₂ := Q₂.comap f hfA₂ hfB₂
  have hU1 : Set.MapsTo f P₁.U Q₁.U := fun _ hx ↦ by simpa [P₁, OpenNhdPair.comap_U] using hx
  have hU2 : Set.MapsTo f P₂.U Q₂.U := fun _ hx ↦ by simpa [P₂, OpenNhdPair.comap_U] using hx
  have hV1 : Set.MapsTo f P₁.V Q₁.V := fun _ hx ↦ by simpa [P₁, OpenNhdPair.comap_V] using hx
  have hV2 : Set.MapsTo f P₂.V Q₂.V := fun _ hx ↦ by simpa [P₂, OpenNhdPair.comap_V] using hx
  have hInter_le : (openNhdPairInter Q₁ Q₂).comap f (hfA₁.inter_inter hfA₂)
      (hfB₁.inter_inter hfB₂) ≤ openNhdPairInter P₁ P₂ :=
    ⟨fun _ hx ↦ by
        simp only [openNhdPairInter, OpenNhdPair.comap_U, Set.mem_preimage, Set.mem_inter_iff]
        exact ⟨hU1 hx.1, hU2 hx.2⟩,
      fun _ hx ↦ by
        simp only [openNhdPairInter, OpenNhdPair.comap_V, Set.mem_preimage, Set.mem_inter_iff]
        exact ⟨hV1 hx.1, hV2 hx.2⟩⟩
  have hUnion_le : (openNhdPairUnion Q₁ Q₂).comap f (hfA₁.union_union hfA₂)
      (hfB₁.union_union hfB₂) ≤ openNhdPairUnion P₁ P₂ :=
    ⟨fun _ hx ↦ by
        simp only [openNhdPairUnion, OpenNhdPair.comap_U, Set.mem_preimage, Set.mem_union]
        exact hx.imp (fun h1 ↦ hU1 h1) (fun h2 ↦ hU2 h2),
      fun _ hx ↦ by
        simp only [openNhdPairUnion, OpenNhdPair.comap_V, Set.mem_preimage, Set.mem_union]
        exact hx.imp (fun h1 ↦ hV1 h1) (fun h2 ↦ hV2 h2)⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι m hUnion_le,
    ← singularCohomologyMap_comp_nbhdCohomologyι_assoc n hInter_le,
    nbhdCohomologyι_nbhdMVδ, ← TopPair.singularCohomologyMap_comp_assoc,
    ← TopPair.singularCohomologyMap_comp_assoc, ← Category.assoc]
  have hnat := TopCat.singularCohomologyPairMayerVietorisδ_naturality ratMod ℚ ratMod
    P₁.V_subset_U P₂.V_subset_U
    (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
    (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V)
    Q₁.V_subset_U Q₂.V_subset_U
    (isOpen_preimage_union Q₁.isOpen_U) (isOpen_preimage_union Q₂.isOpen_U)
    (isOpen_preimage_union Q₁.isOpen_V) (isOpen_preimage_union Q₂.isOpen_V)
    f hU1 hU2 hV1 hV2 n m h
  have h1 : OpenNhdPair.inclMap hUnion_le ≫
        (openNhdPairUnion Q₁ Q₂).comapPair f (hfA₁.union_union hfA₂) (hfB₁.union_union hfB₂) =
      TopPair.ofInclusionMap (Set.union_subset_union P₁.V_subset_U P₂.V_subset_U)
        (Set.union_subset_union Q₁.V_subset_U Q₂.V_subset_U)
        ⟨(hU1.union_union hU2).restrict, f.hom.continuous.restrict _⟩
        fun _ hx ↦ hV1.union_union hV2 hx :=
    topPair_ofInclusion_hom_ext fun x ↦ by
      rw [topPair_ofInclusion_fst_comp_val, OpenNhdPair.comapPair_fst_apply,
        OpenNhdPair.inclMap_fst_apply]
      exact (ofInclusionMap_fst_val (Set.union_subset_union P₁.V_subset_U P₂.V_subset_U)
        (Set.union_subset_union Q₁.V_subset_U Q₂.V_subset_U)
        ⟨(hU1.union_union hU2).restrict, f.hom.continuous.restrict _⟩
        (fun _ hx ↦ hV1.union_union hV2 hx) x).symm
  have h2 : OpenNhdPair.inclMap hInter_le ≫
        (openNhdPairInter Q₁ Q₂).comapPair f (hfA₁.inter_inter hfA₂) (hfB₁.inter_inter hfB₂) =
      TopPair.ofInclusionMap (Set.inter_subset_inter P₁.V_subset_U P₂.V_subset_U)
        (Set.inter_subset_inter Q₁.V_subset_U Q₂.V_subset_U)
        ⟨(hU1.inter_inter hU2).restrict, f.hom.continuous.restrict _⟩
        fun _ hx ↦ hV1.inter_inter hV2 hx :=
    topPair_ofInclusion_hom_ext fun x ↦ by
      rw [topPair_ofInclusion_fst_comp_val, OpenNhdPair.comapPair_fst_apply,
        OpenNhdPair.inclMap_fst_apply]
      exact (ofInclusionMap_fst_val (Set.inter_subset_inter P₁.V_subset_U P₂.V_subset_U)
        (Set.inter_subset_inter Q₁.V_subset_U Q₂.V_subset_U)
        ⟨(hU1.inter_inter hU2).restrict, f.hom.continuous.restrict _⟩
        (fun _ hx ↦ hV1.inter_inter hV2 hx) x).symm
  rw [h1, h2, ← Category.assoc, hnat]

/-- The composite `nbhdMVδ ≫ nbhdMVToBiprod` vanishes. -/
@[reassoc (attr := simp)]
lemma nbhdMVδ_toBiprod (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdMVδ hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ n m h ≫
      nbhdMVToBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) m = 0 := by
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  obtain ⟨P₁, P₂, hU, hV⟩ := exists_nbhdPair_inter_le hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ P
  have hle : P ≤ openNhdPairInter P₁ P₂ := ⟨hU, hV⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_assoc n hle, nbhdCohomologyι_nbhdMVδ_assoc,
    comp_zero]
  have h0 := TopCat.singularCohomologyPairMayerVietorisδ_toBiprod ratMod ℚ ratMod
    P₁.V_subset_U P₂.V_subset_U
    (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
    (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V) n m h
  apply biprod.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, nbhdMVToBiprod_fst,
      nbhdCohomologyι_res, zero_comp]
    have hle1 : (⟨P₁.U ∪ P₂.U, P₁.V ∪ P₂.V, P₁.isOpen_U.union P₂.isOpen_U,
        P₁.isOpen_V.union P₂.isOpen_V,
        Set.subset_union_left.trans (openNhdPairUnion P₁ P₂).subset_U,
        Set.subset_union_left.trans (openNhdPairUnion P₁ P₂).subset_V,
        (openNhdPairUnion P₁ P₂).V_subset_U⟩ : OpenNhdPair X A₁ B₁) ≤ P₁ :=
      ⟨Set.subset_union_left, Set.subset_union_left⟩
    rw [← singularCohomologyMap_comp_nbhdCohomologyι m hle1]
    have hcomp := congrArg (· ≫ biprod.fst) h0
    rw [Category.assoc, TopCat.singularCohomologyPairMayerVietorisToBiprod_fst, zero_comp] at hcomp
    have hmap : OpenNhdPair.inclMap hle1 =
        TopPair.ofInclusionMap P₁.V_subset_U
          (Set.union_subset_union P₁.V_subset_U P₂.V_subset_U)
          (ContinuousMap.inclusion Set.subset_union_left)
          fun _ hx ↦ Set.subset_union_left hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    rw [← Category.assoc _ (TopPair.singularCohomologyMap _ m), hmap, hcomp, zero_comp, comp_zero]
  · rw [Category.assoc, Category.assoc, Category.assoc, nbhdMVToBiprod_snd,
      nbhdCohomologyι_res, zero_comp]
    have hle2 : (⟨P₁.U ∪ P₂.U, P₁.V ∪ P₂.V, P₁.isOpen_U.union P₂.isOpen_U,
        P₁.isOpen_V.union P₂.isOpen_V,
        Set.subset_union_right.trans (openNhdPairUnion P₁ P₂).subset_U,
        Set.subset_union_right.trans (openNhdPairUnion P₁ P₂).subset_V,
        (openNhdPairUnion P₁ P₂).V_subset_U⟩ : OpenNhdPair X A₂ B₂) ≤ P₂ :=
      ⟨Set.subset_union_right, Set.subset_union_right⟩
    rw [← singularCohomologyMap_comp_nbhdCohomologyι m hle2]
    have hcomp := congrArg (· ≫ biprod.snd) h0
    rw [Category.assoc, TopCat.singularCohomologyPairMayerVietorisToBiprod_snd, zero_comp] at hcomp
    have hmap : OpenNhdPair.inclMap hle2 =
        TopPair.ofInclusionMap P₂.V_subset_U
          (Set.union_subset_union P₁.V_subset_U P₂.V_subset_U)
          (ContinuousMap.inclusion Set.subset_union_right)
          fun _ hx ↦ Set.subset_union_right hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    rw [← Category.assoc _ (TopPair.singularCohomologyMap _ m), hmap, hcomp, zero_comp, comp_zero]

/-- The composite `nbhdMVFromBiprod ≫ nbhdMVδ` vanishes. -/
@[reassoc (attr := simp)]
lemma nbhdMVFromBiprod_δ (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    nbhdMVFromBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n ≫
      nbhdMVδ hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ n m h = 0 := by
  apply biprod.hom_ext'
  · rw [inl_nbhdMVFromBiprod_assoc, comp_zero]
    refine nbhdCohomology_hom_ext fun P₁ ↦ ?_
    rw [nbhdCohomologyι_res_assoc, comp_zero]
    let P₂ : OpenNhdPair X A₂ B₂ := ⊥
    have hle : (⟨P₁.U, P₁.V, P₁.isOpen_U, P₁.isOpen_V, Set.inter_subset_left.trans P₁.subset_U,
        Set.inter_subset_left.trans P₁.subset_V, P₁.V_subset_U⟩ :
        OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂)) ≤ openNhdPairInter P₁ P₂ :=
      ⟨Set.inter_subset_left, Set.inter_subset_left⟩
    rw [← singularCohomologyMap_comp_nbhdCohomologyι_assoc n hle, nbhdCohomologyι_nbhdMVδ]
    have h0 := congrArg (biprod.inl ≫ ·)
      (TopCat.singularCohomologyPairMayerVietorisFromBiprod_δ ratMod ℚ ratMod
        P₁.V_subset_U P₂.V_subset_U
        (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
        (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V) n m h)
    rw [TopCat.inl_singularCohomologyPairMayerVietorisFromBiprod_assoc, comp_zero] at h0
    have hmap : OpenNhdPair.inclMap hle =
        TopPair.ofInclusionMap (Set.inter_subset_inter P₁.V_subset_U P₂.V_subset_U) P₁.V_subset_U
          (ContinuousMap.inclusion Set.inter_subset_left)
          fun _ hx ↦ Set.inter_subset_left hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    rw [hmap, ← Category.assoc, h0, zero_comp]
  · rw [inr_nbhdMVFromBiprod_assoc, Preadditive.neg_comp, comp_zero, neg_eq_zero]
    refine nbhdCohomology_hom_ext fun P₂ ↦ ?_
    rw [nbhdCohomologyι_res_assoc, comp_zero]
    let P₁ : OpenNhdPair X A₁ B₁ := ⊥
    have hle : (⟨P₂.U, P₂.V, P₂.isOpen_U, P₂.isOpen_V, Set.inter_subset_right.trans P₂.subset_U,
        Set.inter_subset_right.trans P₂.subset_V, P₂.V_subset_U⟩ :
        OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂)) ≤ openNhdPairInter P₁ P₂ :=
      ⟨Set.inter_subset_right, Set.inter_subset_right⟩
    rw [← singularCohomologyMap_comp_nbhdCohomologyι_assoc n hle, nbhdCohomologyι_nbhdMVδ]
    have h0 := congrArg (biprod.inr ≫ ·)
      (TopCat.singularCohomologyPairMayerVietorisFromBiprod_δ ratMod ℚ ratMod
        P₁.V_subset_U P₂.V_subset_U
        (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
        (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V) n m h)
    rw [TopCat.inr_singularCohomologyPairMayerVietorisFromBiprod_assoc, Preadditive.neg_comp,
      comp_zero, neg_eq_zero] at h0
    have hmap : OpenNhdPair.inclMap hle =
        TopPair.ofInclusionMap (Set.inter_subset_inter P₁.V_subset_U P₂.V_subset_U) P₂.V_subset_U
          (ContinuousMap.inclusion Set.inter_subset_right)
          fun _ hx ↦ Set.inter_subset_right hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    rw [hmap, ← Category.assoc, h0, zero_comp]

/-- **Exactness of neighborhood Mayer–Vietoris at `ℋ^m(X; A₁ ∪ A₂, B₁ ∪ B₂)`.** -/
theorem nbhdMV_exact₁ (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (nbhdMVδ_toBiprod hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ n m h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  dsimp only [ShortComplex.mk] at hx ⊢
  obtain ⟨P₁, P₂, y', rfl, hy'0⟩ := exists_pair_mv_toBiprod_eq_zero hx
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyPairMayerVietoris_exact₁ ratMod ℚ ratMod P₁.V_subset_U P₂.V_subset_U
      (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
      (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V) n m h) y' hy'0
  dsimp only [ShortComplex.mk] at z hz
  refine ⟨nbhdCohomologyι n (openNhdPairInter P₁ P₂) z, ?_⟩
  rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_nbhdMVδ, ConcreteCategory.comp_apply, hz]

/-- **Exactness of neighborhood Mayer–Vietoris at `ℋ^n(X; A₁, B₁) ⊞ ℋ^n(X; A₂, B₂)`.** -/
theorem nbhdMV_exact₂ (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂) (n : ℕ) :
    (ShortComplex.mk _ _
      (nbhdMVToBiprod_fromBiprod (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro w hw
  dsimp only [ShortComplex.mk] at w hw ⊢
  let x₁ : nbhdCohomology X A₁ B₁ n :=
    (biprod.fst : nbhdCohomology X A₁ B₁ n ⊞ nbhdCohomology X A₂ B₂ n ⟶ _) w
  let x₂ : nbhdCohomology X A₂ B₂ n :=
    (biprod.snd : nbhdCohomology X A₁ B₁ n ⊞ nbhdCohomology X A₂ B₂ n ⟶ _) w
  have hw_eq : w = (biprod.inl : nbhdCohomology X A₁ B₁ n ⟶
        nbhdCohomology X A₁ B₁ n ⊞ nbhdCohomology X A₂ B₂ n) x₁ +
      (biprod.inr : nbhdCohomology X A₂ B₂ n ⟶
        nbhdCohomology X A₁ B₁ n ⊞ nbhdCohomology X A₂ B₂ n) x₂ :=
    biprod_decomp w
  obtain ⟨P₁, -, y₁, hy₁⟩ := exists_nbhdCohomologyι_eq x₁ ⊥
  obtain ⟨P₂, -, y₂, hy₂⟩ := exists_nbhdCohomologyι_eq x₂ ⊥
  rw [hw_eq, map_add, ← ConcreteCategory.comp_apply biprod.inl,
    ← ConcreteCategory.comp_apply biprod.inr, inl_nbhdMVFromBiprod, inr_nbhdMVFromBiprod,
    ← hy₁, ← hy₂, moduleCat_neg_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, nbhdCohomologyι_res, nbhdCohomologyι_res] at hw
  let P₁' : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂) :=
    ⟨P₁.U, P₁.V, P₁.isOpen_U, P₁.isOpen_V, Set.inter_subset_left.trans P₁.subset_U,
      Set.inter_subset_left.trans P₁.subset_V, P₁.V_subset_U⟩
  let P₂' : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂) :=
    ⟨P₂.U, P₂.V, P₂.isOpen_U, P₂.isOpen_V, Set.inter_subset_right.trans P₂.subset_U,
      Set.inter_subset_right.trans P₂.subset_V, P₂.V_subset_U⟩
  have hle1 : P₁' ≤ openNhdPairInter P₁ P₂ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  have hle2 : P₂' ≤ openNhdPairInter P₁ P₂ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  change nbhdCohomologyι n P₁' y₁ + -(nbhdCohomologyι n P₂' y₂) = 0 at hw
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle1,
    ← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle2,
    ← map_neg, ← map_add, nbhdCohomologyι_eq_zero_iff] at hw
  obtain ⟨Q, hQle, hQ0⟩ := hw
  obtain ⟨Q₁, Q₂, hQU, hQV⟩ := exists_nbhdPair_inter_le hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ Q
  let R₁ := P₁ ⊔ Q₁
  let R₂ := P₂ ⊔ Q₂
  have hR₁ : P₁ ≤ R₁ := le_sup_left
  have hR₂ : P₂ ≤ R₂ := le_sup_left
  have hQR : Q ≤ openNhdPairInter R₁ R₂ :=
    ⟨(Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right).trans hQU,
     (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right).trans hQV⟩
  let z₁ := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hR₁) n y₁
  let z₂ := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hR₂) n y₂
  let N₁ := (TopPair.ofInclusion R₁.V_subset_U).singularCohomology ratMod ℚ ratMod n
  let N₂ := (TopPair.ofInclusion R₂.V_subset_U).singularCohomology ratMod ℚ ratMod n
  let u : ↑(N₁ ⊞ N₂) := (biprod.inl : N₁ ⟶ N₁ ⊞ N₂) z₁ + (biprod.inr : N₂ ⟶ N₁ ⊞ N₂) z₂
  have hu0 : TopCat.singularCohomologyPairMayerVietorisFromBiprod ratMod ℚ ratMod
      R₁.V_subset_U R₂.V_subset_U n u = 0 := by
    dsimp only [u]
    rw [map_add, ← ConcreteCategory.comp_apply biprod.inl, ← ConcreteCategory.comp_apply biprod.inr,
      TopCat.inl_singularCohomologyPairMayerVietorisFromBiprod,
      TopCat.inr_singularCohomologyPairMayerVietorisFromBiprod, moduleCat_neg_apply]
    dsimp only [z₁, z₂]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
    have hf1 : TopPair.ofInclusionMap (Set.inter_subset_inter R₁.V_subset_U R₂.V_subset_U)
        R₁.V_subset_U (ContinuousMap.inclusion Set.inter_subset_left)
        (fun _ hx ↦ Set.inter_subset_left hx) ≫ OpenNhdPair.inclMap hR₁ =
        OpenNhdPair.inclMap hQR ≫ OpenNhdPair.inclMap hQle ≫ OpenNhdPair.inclMap hle1 :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
          ofInclusionMap_fst_val]
        rfl
    have hf2 : TopPair.ofInclusionMap (Set.inter_subset_inter R₁.V_subset_U R₂.V_subset_U)
        R₂.V_subset_U (ContinuousMap.inclusion Set.inter_subset_right)
        (fun _ hx ↦ Set.inter_subset_right hx) ≫ OpenNhdPair.inclMap hR₂ =
        OpenNhdPair.inclMap hQR ≫ OpenNhdPair.inclMap hQle ≫ OpenNhdPair.inclMap hle2 :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
          ofInclusionMap_fst_val]
        rfl
    rw [hf1, hf2, TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp,
      TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ← map_neg, ← map_add, ← map_neg, ← map_add, hQ0, map_zero]
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyPairMayerVietoris_exact₂ ratMod ℚ ratMod R₁.V_subset_U R₂.V_subset_U
      (isOpen_preimage_union R₁.isOpen_U) (isOpen_preimage_union R₂.isOpen_U)
      (isOpen_preimage_union R₁.isOpen_V) (isOpen_preimage_union R₂.isOpen_V) n) u hu0
  refine ⟨nbhdCohomologyι n (openNhdPairUnion R₁ R₂) v, ?_⟩
  have h1 : nbhdCohomologyRes Set.subset_union_left Set.subset_union_left n
      (nbhdCohomologyι n (openNhdPairUnion R₁ R₂) v) = x₁ := by
    rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res]
    let Q₁' : OpenNhdPair X A₁ B₁ :=
      ⟨R₁.U ∪ R₂.U, R₁.V ∪ R₂.V, R₁.isOpen_U.union R₂.isOpen_U, R₁.isOpen_V.union R₂.isOpen_V,
        Set.subset_union_left.trans (openNhdPairUnion R₁ R₂).subset_U,
        Set.subset_union_left.trans (openNhdPairUnion R₁ R₂).subset_V,
        (openNhdPairUnion R₁ R₂).V_subset_U⟩
    have hle : Q₁' ≤ R₁ := ⟨Set.subset_union_left, Set.subset_union_left⟩
    change nbhdCohomologyι n Q₁' v = x₁
    rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle]
    let M₁ := (TopPair.ofInclusion R₁.V_subset_U).singularCohomology ratMod ℚ ratMod n
    let M₂ := (TopPair.ofInclusion R₂.V_subset_U).singularCohomology ratMod ℚ ratMod n
    have hfv := congrArg (fun a ↦ (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) a) hv
    rw [← ConcreteCategory.comp_apply,
      TopCat.singularCohomologyPairMayerVietorisToBiprod_fst] at hfv
    have hu1 : (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) u = z₁ := by
      dsimp only [u]
      rw [map_add, ← ConcreteCategory.comp_apply biprod.inl,
        ← ConcreteCategory.comp_apply biprod.inr, biprod.inl_fst, biprod.inr_fst]
      simp
    have hmap : OpenNhdPair.inclMap hle =
        TopPair.ofInclusionMap R₁.V_subset_U
          (Set.union_subset_union R₁.V_subset_U R₂.V_subset_U)
          (ContinuousMap.inclusion Set.subset_union_left)
          fun _ hx ↦ Set.subset_union_left hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    rw [hmap, hfv, hu1, singularCohomologyMap_comp_nbhdCohomologyι_apply n hR₁, hy₁]
  have h2 : nbhdCohomologyRes Set.subset_union_right Set.subset_union_right n
      (nbhdCohomologyι n (openNhdPairUnion R₁ R₂) v) = x₂ := by
    rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_res]
    let Q₂' : OpenNhdPair X A₂ B₂ :=
      ⟨R₁.U ∪ R₂.U, R₁.V ∪ R₂.V, R₁.isOpen_U.union R₂.isOpen_U, R₁.isOpen_V.union R₂.isOpen_V,
        Set.subset_union_right.trans (openNhdPairUnion R₁ R₂).subset_U,
        Set.subset_union_right.trans (openNhdPairUnion R₁ R₂).subset_V,
        (openNhdPairUnion R₁ R₂).V_subset_U⟩
    have hle : Q₂' ≤ R₂ := ⟨Set.subset_union_right, Set.subset_union_right⟩
    change nbhdCohomologyι n Q₂' v = x₂
    rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n hle]
    let M₁ := (TopPair.ofInclusion R₁.V_subset_U).singularCohomology ratMod ℚ ratMod n
    let M₂ := (TopPair.ofInclusion R₂.V_subset_U).singularCohomology ratMod ℚ ratMod n
    have hfv := congrArg (fun a ↦ (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) a) hv
    rw [← ConcreteCategory.comp_apply,
      TopCat.singularCohomologyPairMayerVietorisToBiprod_snd] at hfv
    have hu2 : (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) u = z₂ := by
      dsimp only [u]
      rw [map_add, ← ConcreteCategory.comp_apply biprod.inl,
        ← ConcreteCategory.comp_apply biprod.inr, biprod.inl_snd, biprod.inr_snd]
      simp
    have hmap : OpenNhdPair.inclMap hle =
        TopPair.ofInclusionMap R₂.V_subset_U
          (Set.union_subset_union R₁.V_subset_U R₂.V_subset_U)
          (ContinuousMap.inclusion Set.subset_union_right)
          fun _ hx ↦ Set.subset_union_right hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    rw [hmap, hfv, hu2, singularCohomologyMap_comp_nbhdCohomologyι_apply n hR₂, hy₂]
  rw [biprod_decomp (nbhdMVToBiprod n (nbhdCohomologyι n (openNhdPairUnion R₁ R₂) v)), hw_eq,
    ← ConcreteCategory.comp_apply (nbhdMVToBiprod n) biprod.fst,
    ← ConcreteCategory.comp_apply (nbhdMVToBiprod n) biprod.snd,
    nbhdMVToBiprod_fst, nbhdMVToBiprod_snd, h1, h2]

/-- **Exactness of neighborhood Mayer–Vietoris at `ℋ^n(X; A₁ ∩ A₂, B₁ ∩ B₂)`.** -/
theorem nbhdMV_exact₃ (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB₁A₁ : B₁ ⊆ A₁) (hB₂A₂ : B₂ ⊆ A₂)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (nbhdMVFromBiprod_δ hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ n m h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  dsimp only [ShortComplex.mk] at hx ⊢
  obtain ⟨P, -, y, rfl⟩ := exists_nbhdCohomologyι_eq x ⊥
  obtain ⟨P₁, P₂, hPU, hPV⟩ := exists_nbhdPair_inter_le hA₁ hA₂ hB₁ hB₂ hB₁A₁ hB₂A₂ P
  have hPle : P ≤ openNhdPairInter P₁ P₂ := ⟨hPU, hPV⟩
  let y₁ := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPle) n y
  have hy_eq : nbhdCohomologyι n (openNhdPairInter P₁ P₂) y₁ = nbhdCohomologyι n P y :=
    singularCohomologyMap_comp_nbhdCohomologyι_apply n hPle y
  rw [← hy_eq, ← ConcreteCategory.comp_apply, nbhdCohomologyι_nbhdMVδ,
    ConcreteCategory.comp_apply, nbhdCohomologyι_eq_zero_iff] at hx
  obtain ⟨Q, hQle, hQ0⟩ := hx
  let R₁ : OpenNhdPair X A₁ B₁ :=
    ⟨Q.U ∩ P₁.U, Q.V ∩ P₁.V, Q.isOpen_U.inter P₁.isOpen_U, Q.isOpen_V.inter P₁.isOpen_V,
      Set.subset_inter (Set.subset_union_left.trans Q.subset_U) P₁.subset_U,
      Set.subset_inter (Set.subset_union_left.trans Q.subset_V) P₁.subset_V,
      Set.inter_subset_inter Q.V_subset_U P₁.V_subset_U⟩
  let R₂ : OpenNhdPair X A₂ B₂ :=
    ⟨Q.U ∩ P₂.U, Q.V ∩ P₂.V, Q.isOpen_U.inter P₂.isOpen_U, Q.isOpen_V.inter P₂.isOpen_V,
      Set.subset_inter (Set.subset_union_right.trans Q.subset_U) P₂.subset_U,
      Set.subset_inter (Set.subset_union_right.trans Q.subset_V) P₂.subset_V,
      Set.inter_subset_inter Q.V_subset_U P₂.V_subset_U⟩
  have hPR₁ : P₁ ≤ R₁ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  have hPR₂ : P₂ ≤ R₂ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  have hI_le : openNhdPairInter P₁ P₂ ≤ openNhdPairInter R₁ R₂ :=
    ⟨Set.inter_subset_inter hPR₁.1 hPR₂.1, Set.inter_subset_inter hPR₁.2 hPR₂.2⟩
  let y₂ := TopPair.singularCohomologyMap (OpenNhdPair.inclMap hI_le) n y₁
  have hδ0 : TopCat.singularCohomologyPairMayerVietorisδ ratMod ℚ ratMod R₁.V_subset_U R₂.V_subset_U
      (isOpen_preimage_union R₁.isOpen_U) (isOpen_preimage_union R₂.isOpen_U)
      (isOpen_preimage_union R₁.isOpen_V) (isOpen_preimage_union R₂.isOpen_V) n m h y₂ = 0 := by
    have hnat := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyPairMayerVietorisδ_naturality_of_subset ratMod ℚ ratMod
        R₁.V_subset_U R₂.V_subset_U
        (isOpen_preimage_union R₁.isOpen_U) (isOpen_preimage_union R₂.isOpen_U)
        (isOpen_preimage_union R₁.isOpen_V) (isOpen_preimage_union R₂.isOpen_V)
        P₁.V_subset_U P₂.V_subset_U
        (isOpen_preimage_union P₁.isOpen_U) (isOpen_preimage_union P₂.isOpen_U)
        (isOpen_preimage_union P₁.isOpen_V) (isOpen_preimage_union P₂.isOpen_V)
        hPR₁.1 hPR₂.1 hPR₁.2 hPR₂.2 n m h) y₁
    simp only [ConcreteCategory.comp_apply] at hnat
    have hUQ : Q ≤ openNhdPairUnion R₁ R₂ :=
      ⟨Set.union_subset Set.inter_subset_left Set.inter_subset_left,
       Set.union_subset Set.inter_subset_left Set.inter_subset_left⟩
    have hfac : TopPair.ofInclusionMap (Set.union_subset_union R₁.V_subset_U R₂.V_subset_U)
        (Set.union_subset_union P₁.V_subset_U P₂.V_subset_U)
        (ContinuousMap.inclusion (Set.union_subset_union hPR₁.1 hPR₂.1))
        (fun _ hx ↦ Set.union_subset_union hPR₁.2 hPR₂.2 hx) =
        OpenNhdPair.inclMap hUQ ≫ OpenNhdPair.inclMap hQle :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        simp only [topPair_ofInclusion_fst_comp_val, OpenNhdPair.inclMap_fst_apply,
          ofInclusionMap_fst_val]
        rfl
    have hmapI : TopPair.ofInclusionMap (Set.inter_subset_inter R₁.V_subset_U R₂.V_subset_U)
        (Set.inter_subset_inter P₁.V_subset_U P₂.V_subset_U)
        (ContinuousMap.inclusion (Set.inter_subset_inter hPR₁.1 hPR₂.1))
        (fun _ hx ↦ Set.inter_subset_inter hPR₁.2 hPR₂.2 hx) =
        OpenNhdPair.inclMap hI_le :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [ofInclusionMap_fst_val, OpenNhdPair.inclMap_fst_apply]; rfl
    rw [hmapI] at hnat
    rw [← hnat, hfac, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
      hQ0, map_zero]
  obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyPairMayerVietoris_exact₃ ratMod ℚ ratMod R₁.V_subset_U R₂.V_subset_U
      (isOpen_preimage_union R₁.isOpen_U) (isOpen_preimage_union R₂.isOpen_U)
      (isOpen_preimage_union R₁.isOpen_V) (isOpen_preimage_union R₂.isOpen_V) n m h) y₂ hδ0
  dsimp only [ShortComplex.mk] at u hu
  let M₁ := (TopPair.ofInclusion R₁.V_subset_U).singularCohomology ratMod ℚ ratMod n
  let M₂ := (TopPair.ofInclusion R₂.V_subset_U).singularCohomology ratMod ℚ ratMod n
  let u₁ : M₁ := (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) u
  let u₂ : M₂ := (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) u
  have hu_eq : u = (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) u₁ + (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) u₂ :=
    biprod_decomp u
  refine ⟨(biprod.inl : nbhdCohomology X A₁ B₁ n ⟶ _ ⊞ _) (nbhdCohomologyι n R₁ u₁) +
      (biprod.inr : nbhdCohomology X A₂ B₂ n ⟶ _ ⊞ _) (nbhdCohomologyι n R₂ u₂), ?_⟩
  rw [map_add, ← ConcreteCategory.comp_apply biprod.inl, ← ConcreteCategory.comp_apply biprod.inr,
    inl_nbhdMVFromBiprod, inr_nbhdMVFromBiprod, moduleCat_neg_apply,
    ← ConcreteCategory.comp_apply (nbhdCohomologyι n R₁),
    ← ConcreteCategory.comp_apply (nbhdCohomologyι n R₂),
    nbhdCohomologyι_res, nbhdCohomologyι_res]
  let R₁' : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂) :=
    ⟨R₁.U, R₁.V, R₁.isOpen_U, R₁.isOpen_V, Set.inter_subset_left.trans R₁.subset_U,
      Set.inter_subset_left.trans R₁.subset_V, R₁.V_subset_U⟩
  let R₂' : OpenNhdPair X (A₁ ∩ A₂) (B₁ ∩ B₂) :=
    ⟨R₂.U, R₂.V, R₂.isOpen_U, R₂.isOpen_V, Set.inter_subset_right.trans R₂.subset_U,
      Set.inter_subset_right.trans R₂.subset_V, R₂.V_subset_U⟩
  have h1 : R₁' ≤ openNhdPairInter R₁ R₂ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  have h2 : R₂' ≤ openNhdPairInter R₁ R₂ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  change nbhdCohomologyι n R₁' u₁ + -(nbhdCohomologyι n R₂' u₂) = nbhdCohomologyι n P y
  rw [← singularCohomologyMap_comp_nbhdCohomologyι_apply n h1,
    ← singularCohomologyMap_comp_nbhdCohomologyι_apply n h2, ← map_neg, ← map_add]
  have hhu : TopPair.singularCohomologyMap (OpenNhdPair.inclMap h1) n u₁ +
      -(TopPair.singularCohomologyMap (OpenNhdPair.inclMap h2) n u₂) = y₂ := by
    rw [hu_eq, map_add, ← ConcreteCategory.comp_apply biprod.inl,
      ← ConcreteCategory.comp_apply biprod.inr,
      TopCat.inl_singularCohomologyPairMayerVietorisFromBiprod,
      TopCat.inr_singularCohomologyPairMayerVietorisFromBiprod, moduleCat_neg_apply] at hu
    have hm1 : OpenNhdPair.inclMap h1 =
        TopPair.ofInclusionMap (Set.inter_subset_inter R₁.V_subset_U R₂.V_subset_U) R₁.V_subset_U
          (ContinuousMap.inclusion Set.inter_subset_left)
          fun _ hx ↦ Set.inter_subset_left hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    have hm2 : OpenNhdPair.inclMap h2 =
        TopPair.ofInclusionMap (Set.inter_subset_inter R₁.V_subset_U R₂.V_subset_U) R₂.V_subset_U
          (ContinuousMap.inclusion Set.inter_subset_right)
          fun _ hx ↦ Set.inter_subset_right hx :=
      topPair_ofInclusion_hom_ext fun _ ↦ by
        rw [OpenNhdPair.inclMap_fst_apply, ofInclusionMap_fst_val]; rfl
    rwa [hm1, hm2]
  rw [hhu, singularCohomologyMap_comp_nbhdCohomologyι_apply n hI_le, hy_eq]

/-- **Subset strong excision** for closed sets in a normal space: if `A, B, C` are closed with
`B ⊆ A` and `A ∩ C ⊆ B`, then `ℋ^n(X; A ∪ C, B ∪ C) ⟶ ℋ^n(X; A, B)` is an isomorphism. -/
theorem isIso_nbhdCohomologyMap_excision {A B C : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (hBA : B ⊆ A) (hAC : A ∩ C ⊆ B) (n : ℕ) :
    IsIso (nbhdCohomologyRes (X := X) (A := A) (B := B) (A' := A ∪ C) (B' := B ∪ C)
      Set.subset_union_left Set.subset_union_left n) := by
  have hBC_eq : B ∩ C = A ∩ C := Set.Subset.antisymm (Set.inter_subset_inter_left C hBA)
    (Set.subset_inter hAC Set.inter_subset_right)
  have hZ_C : ∀ k, IsZero (nbhdCohomology X C C k) := fun k ↦ isZero_nbhdCohomology_self X C k
  have hZ_I : ∀ k, IsZero (nbhdCohomology X (A ∩ C) (B ∩ C) k) := fun k ↦ by
    rw [hBC_eq]
    exact isZero_nbhdCohomology_self X (A ∩ C) k
  have hfst_iso : IsIso (biprod.fst : nbhdCohomology X A B n ⊞ nbhdCohomology X C C n ⟶
      nbhdCohomology X A B n) :=
    ⟨biprod.inl, by
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, biprod.inl_snd, comp_zero]; exact (hZ_C n).eq_of_tgt _ _,
      biprod.inl_fst⟩
  have hmv_iso : IsIso (nbhdMVToBiprod (A₁ := A) (A₂ := C) (B₁ := B) (B₂ := C) n) := by
    have : Epi (nbhdMVToBiprod (A₁ := A) (A₂ := C) (B₁ := B) (B₂ := C) n) :=
      (nbhdMV_exact₂ hA hC hB hC hBA Set.Subset.rfl n).epi_f ((hZ_I n).eq_of_tgt _ _)
    have : Mono (nbhdMVToBiprod (A₁ := A) (A₂ := C) (B₁ := B) (B₂ := C) n) := by
      cases n with
      | zero => exact mono_nbhdMVToBiprod_zero
      | succ m =>
        exact (nbhdMV_exact₁ hA hC hB hC hBA Set.Subset.rfl m (m + 1)).mono_g
          ((hZ_I m).eq_of_src _ _)
    exact isIso_of_mono_of_epi _
  rw [← nbhdMVToBiprod_fst (A₁ := A) (A₂ := C) (B₁ := B) (B₂ := C) n]
  exact IsIso.comp_isIso

end Normal

end NbhdMV

end AlgebraicGeometry
