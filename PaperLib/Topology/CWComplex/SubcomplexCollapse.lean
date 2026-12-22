module

public import PaperLib.Topology.CWComplex.Connectedness
public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import PaperLib.Topology.Constructions.SubspaceCollapse

import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.CWComplex.Classical.Pushout
import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.Classical.Trans
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# CW Quotients by Subcomplexes and Zero-Cell Reduction

This module equips the unpointed subspace collapse `SubspaceCollapse (Subtype.val ⁻¹' E)` of a
Hausdorff CW complex `C` by any nonempty subcomplex `E` with its canonical Hausdorff CW complex
structure, identifies its cells in every dimension, proves finiteness preservation and contractible
subcomplex collapse homotopy equivalence, and applies iterated edge collapse to reduce any finite
connected CW complex to a homotopy-equivalent finite CW complex with a single `0`-cell.

## Main declarations

- `Topology.CWComplex.Subcomplex.t2Space_collapse`: the quotient `C / E` is Hausdorff.
- `Topology.CWComplex.Subcomplex.cwComplexCollapse`: canonical CW structure on `C / E`.
- `Topology.CWComplex.Subcomplex.collapseCellZeroEquiv`,
  `Topology.CWComplex.Subcomplex.collapseCellSuccEquiv`: bijections describing the `0`-cells and
  `(n + 1)`-cells of `C / E`.
- `Topology.CWComplex.Subcomplex.finite_collapse`: finiteness of `C / E` when `C` is finite.
- `Topology.CWComplex.Subcomplex.collapseHomotopyEquiv`: homotopy equivalence `C ≃ₕ C / E` when `E`
  is contractible.
- `Topology.CWComplex.exists_finite_cwComplex_unique_zeroCell`: every finite connected Hausdorff CW
  complex is homotopy equivalent to a finite Hausdorff CW complex with a single `0`-cell.

## References

* Oren Ben-Bassat, *On a Conjecture of Fiedorowicz*, arXiv:2610.38760 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open PaperLib (SubspaceCollapse)
open scoped ContinuousMap

universe u

namespace Topology.CWComplex

/-! ### 1. CW Quotients by Nonempty Subcomplexes -/

namespace Subcomplex

section Collapse

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- Constant map from a subcomplex `E` to `PUnit.{u + 1}`. -/
private abbrev collapseConstMap (E : Subcomplex C) : C((E : Set X), PUnit.{u + 1}) :=
  ContinuousMap.const (E : Set X) PUnit.unit

/-- The point-adjunction space obtained by collapsing a subcomplex `E` of `C` to `PUnit`. -/
private abbrev collapseAdjSpace (E : Subcomplex C) : TopCat.{u} :=
  let _ := E.relCWComplex
  TauCeti.relCWAdjunctionSpace (C := C) (D := (E : Set X)) (collapseConstMap E)

/-- Canonical homeomorphism identifying the point-adjunction pushout `PUnit ∪_E C` with the
unpointed subspace collapse `SubspaceCollapse (Subtype.val ⁻¹' E)` for any nonempty subcomplex
`E` of `C`. -/
private def collapseAdjHomeomorph (E : Subcomplex C) (hE : (E : Set X).Nonempty) :
    collapseAdjSpace E ≃ₜ SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C) := by
  have hE_sub : (E : Set X) ⊆ C := E.subset_complex
  let A : Set C := Subtype.val ⁻¹' (E : Set X)
  let e₀ : C := ⟨hE.some, hE_sub hE.some_mem⟩
  have he₀ : e₀ ∈ A := hE.some_mem
  let _ := E.relCWComplex
  let a := collapseConstMap E
  let i := TauCeti.relCWBaseInclusion (C := C) (D := (E : Set X))
  let hdesc_w :
      i ≫ TopCat.ofHom ⟨SubspaceCollapse.mk A, SubspaceCollapse.continuous_mk A⟩ =
      TopCat.ofHom a ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (SubspaceCollapse.mk A e₀)) := by
    ext e
    exact SubspaceCollapse.mk_eq_mk_of_mem e.property he₀
  let toFunHom : collapseAdjSpace E ⟶ TopCat.of (SubspaceCollapse A) :=
    pushout.desc
      (TopCat.ofHom ⟨SubspaceCollapse.mk A, SubspaceCollapse.continuous_mk A⟩)
      (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (SubspaceCollapse.mk A e₀)))
      hdesc_w
  let invFun : SubspaceCollapse A → collapseAdjSpace E :=
    SubspaceCollapse.lift A (⇑(pushout.inl i (TopCat.ofHom a))) fun x hx y hy ↦ by
      have hx' : (pushout.inl i (TopCat.ofHom a)) x =
          (pushout.inr i (TopCat.ofHom a)) PUnit.unit :=
        ConcreteCategory.congr_hom (pushout.condition (f := i) (g := TopCat.ofHom a)) ⟨x.val, hx⟩
      have hy' : (pushout.inl i (TopCat.ofHom a)) y =
          (pushout.inr i (TopCat.ofHom a)) PUnit.unit :=
        ConcreteCategory.congr_hom (pushout.condition (f := i) (g := TopCat.ofHom a)) ⟨y.val, hy⟩
      exact hx'.trans hy'.symm
  have hinv_cont : Continuous invFun :=
    SubspaceCollapse.continuous_lift _ (pushout.inl i (TopCat.ofHom a)).hom.continuous
  refine
    { toFun := toFunHom
      invFun := invFun
      left_inv := fun q ↦ ?_
      right_inv := fun q ↦ ?_
      continuous_toFun := toFunHom.hom.continuous
      continuous_invFun := hinv_cont }
  · have hcomp : toFunHom ≫ TopCat.ofHom ⟨invFun, hinv_cont⟩ = 𝟙 (collapseAdjSpace E) := by
      refine pushout.hom_ext ?_ ?_
      · ext c
        have h := ConcreteCategory.congr_hom (pushout.inl_desc _ _ hdesc_w) c
        change invFun (toFunHom (pushout.inl i (TopCat.ofHom a) c)) =
          pushout.inl i (TopCat.ofHom a) c
        rw [show toFunHom (pushout.inl i (TopCat.ofHom a) c) = SubspaceCollapse.mk A c from h]
        rfl
      · ext ⟨⟩
        have h := ConcreteCategory.congr_hom (pushout.inr_desc _ _ hdesc_w) PUnit.unit
        have hcond : pushout.inl i (TopCat.ofHom a) e₀ =
            pushout.inr i (TopCat.ofHom a) PUnit.unit :=
          ConcreteCategory.congr_hom (pushout.condition (f := i) (g := TopCat.ofHom a))
            ⟨hE.some, hE.some_mem⟩
        change invFun (toFunHom (pushout.inr i (TopCat.ofHom a) PUnit.unit)) =
          pushout.inr i (TopCat.ofHom a) PUnit.unit
        rw [show toFunHom (pushout.inr i (TopCat.ofHom a) PUnit.unit) =
            SubspaceCollapse.mk A e₀ from h]
        exact hcond
    exact ConcreteCategory.congr_hom hcomp q
  · induction q using SubspaceCollapse.ind with
    | h c =>
      exact ConcreteCategory.congr_hom (pushout.inl_desc _ _ hdesc_w) c

/-- Compatibility condition for composing the relative CW structure of `PUnit ∪_E C` with the
single-vertex CW structure on `PUnit`. -/
private theorem collapseAdjCellFrontier_subset (E : Subcomplex C) :
    let _ := E.relCWComplex
    let _ := TauCeti.relativeCWPushout C (collapseConstMap E)
    let _ := (TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
      (C := C) (D := (E : Set X)) (collapseConstMap E)).relCWComplex
      (C := (univ : Set PUnit.{u + 1})) (D := ∅) image_univ (image_empty _)
    ∀ n (j : cell (univ : Set (collapseAdjSpace E)) n),
      cellFrontier n j ∩ range (pushout.inr (TauCeti.relCWBaseInclusion
        (C := C) (D := (E : Set X))) (TopCat.ofHom (collapseConstMap E))) ⊆
        skeletonLT (range (pushout.inr (TauCeti.relCWBaseInclusion
          (C := C) (D := (E : Set X))) (TopCat.ofHom (collapseConstMap E)))) n := by
  dsimp only
  let _ := E.relCWComplex
  let _ := TauCeti.relativeCWPushout C (collapseConstMap E)
  let _ := (TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
    (C := C) (D := (E : Set X)) (collapseConstMap E)).relCWComplex
    (C := (univ : Set PUnit.{u + 1})) (D := ∅) image_univ (image_empty _)
  intro n j
  cases n with
  | zero =>
    rintro x ⟨⟨y, hy, rfl⟩, -⟩
    have hy0 : y = 0 := Subsingleton.elim y 0
    rw [hy0, mem_sphere_zero_iff_norm, norm_zero] at hy
    exact absurd hy zero_ne_one
  | succ n =>
    rintro x ⟨-, hx⟩
    exact RelCWComplex.mem_skeletonLT_iff.2 <| by
      right
      obtain ⟨p, rfl⟩ := hx
      have hf := TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
        (C := C) (D := (E : Set X)) (collapseConstMap E)
      refine ⟨0, by exact_mod_cast Nat.zero_lt_succ n,
        ((hf.relCWComplexCellEquiv (C := (univ : Set PUnit.{u + 1})) (D := ∅)
          image_univ (image_empty _) 0).symm ⟨p, mem_univ p⟩), ?_⟩
      rw [hf.openCell_relCWComplex, Equiv.apply_symm_apply]
      refine ⟨p, ?_, rfl⟩
      simp [openCell_zero_eq_singleton]

/-- The CW structure on the point-adjunction space `PUnit ∪_E C`, obtained by composing the
relative CW structure of `PUnit ∪_E C` over `range inr` with the single `0`-cell structure on
`range inr`. -/
@[instance_reducible]
private def collapseAdjCWComplex (E : Subcomplex C) :
    CWComplex (univ : Set (collapseAdjSpace E)) :=
  let _ := E.relCWComplex
  let _ := TauCeti.relativeCWPushout C (collapseConstMap E)
  let _ := (TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
    (C := C) (D := (E : Set X)) (collapseConstMap E)).relCWComplex
    (C := (univ : Set PUnit.{u + 1})) (D := ∅) image_univ (image_empty _)
  @RelCWComplex.toCWComplex _ _ _
    (TauCeti.relCWComplexTrans _ _ ∅ (collapseAdjCellFrontier_subset E))

/-- Collapsing any nonempty subcomplex `E` of a Hausdorff CW complex `C` yields a Hausdorff
quotient space `SubspaceCollapse (Subtype.val ⁻¹' E)`. -/
theorem t2Space_collapse (E : Subcomplex C) (hE : (E : Set X).Nonempty) :
    T2Space (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C)) := by
  let _ := E.relCWComplex
  exact (collapseAdjHomeomorph E hE).symm.isEmbedding.t2Space

/-- **CW structure on the quotient `C / E` by a nonempty subcomplex.** Transporting the
point-adjunction CW structure across `PUnit ∪_E C ≃ₜ SubspaceCollapse (Subtype.val ⁻¹' E)` equips
`C / E` with a classical CW structure whose `0`-cells are the collapsed vertex together with the
`0`-cells of `C` outside `E`, and whose `(n + 1)`-cells are the `(n + 1)`-cells of `C` outside
`E`. -/
@[instance_reducible]
def cwComplexCollapse (E : Subcomplex C) (hE : (E : Set X).Nonempty) :
    CWComplex (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C))) :=
  let _ := collapseAdjCWComplex E
  @RelCWComplex.toCWComplex _ _ _
    ((collapseAdjHomeomorph E hE).isClosedEmbedding.relCWComplex
      (C := (univ : Set (collapseAdjSpace E))) (D := ∅)
      (image_univ.trans (collapseAdjHomeomorph E hE).range_coe) (image_empty _))

/-- Cell equivalence on the point-adjunction space `PUnit ∪_E C`. -/
private def collapseAdjCellEquiv (E : Subcomplex C) (n : ℕ) :
    let _ := collapseAdjCWComplex E
    cell (univ : Set (collapseAdjSpace E)) n ≃
      cell (univ : Set PUnit.{u + 1}) n ⊕ ↥(E.I n)ᶜ :=
  let e_sub := E.relCWComplexCellEquiv n
  let _ := E.relCWComplex
  let _ := TauCeti.relativeCWPushout C (collapseConstMap E)
  let _ := (TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
    (C := C) (D := (E : Set X)) (collapseConstMap E)).relCWComplex
    (C := (univ : Set PUnit.{u + 1})) (D := ∅) image_univ (image_empty _)
  let e₂ := TauCeti.relCWComplexTransCellEquiv (collapseAdjCellFrontier_subset E) n
  let hf := TauCeti.isClosedEmbedding_pushout_inr_relCWBaseInclusion
    (C := C) (D := (E : Set X)) (collapseConstMap E)
  let e_base := hf.relCWComplexCellEquiv (C := (univ : Set PUnit.{u + 1})) (D := ∅)
    image_univ (image_empty _) n
  let e_rel := (TauCeti.relativeCWPushoutCellEquiv C (collapseConstMap E) n).trans e_sub
  e₂.trans (Equiv.sumCongr e_base e_rel)

/-- The `n`-cells of `C / E` correspond to `cell (univ : Set PUnit) n ⊕ ↥(E.I n)ᶜ`. -/
private def collapseCellEquiv (E : Subcomplex C) (hE : (E : Set X).Nonempty) (n : ℕ) :
    let _ := cwComplexCollapse E hE
    cell (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C))) n ≃
      cell (univ : Set PUnit.{u + 1}) n ⊕ ↥(E.I n)ᶜ :=
  let e₂ := collapseAdjCellEquiv E n
  let _ := collapseAdjCWComplex E
  let e₁ := (collapseAdjHomeomorph E hE).isClosedEmbedding.relCWComplexCellEquiv
    (C := (univ : Set (collapseAdjSpace E))) (D := ∅)
    (image_univ.trans (collapseAdjHomeomorph E hE).range_coe) (image_empty _) n
  e₁.trans e₂

/-- The `0`-cells of `C / E` are the collapsed vertex `PUnit` together with the `0`-cells of `C`
outside `E`. -/
def collapseCellZeroEquiv (E : Subcomplex C) (hE : (E : Set X).Nonempty) :
    let _ := cwComplexCollapse E hE
    cell (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C))) 0 ≃
      PUnit.{u + 1} ⊕ ↥(E.I 0)ᶜ :=
  (collapseCellEquiv E hE 0).trans (Equiv.sumCongr (Equiv.Set.univ PUnit.{u + 1}) (.refl _))

/-- For `n ≥ 0`, the `(n + 1)`-cells of `C / E` are in bijection with the `(n + 1)`-cells of `C`
outside `E`. -/
def collapseCellSuccEquiv (E : Subcomplex C) (hE : (E : Set X).Nonempty) (n : ℕ) :
    let _ := cwComplexCollapse E hE
    cell (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C))) (n + 1) ≃
      ↥(E.I (n + 1))ᶜ :=
  (collapseCellEquiv E hE (n + 1)).trans (Equiv.emptySum PEmpty.{u + 1} ↥(E.I (n + 1))ᶜ)

/-- Collapsing a nonempty subcomplex of a finite CW complex produces a finite CW complex. -/
theorem finite_collapse [RelCWComplex.Finite C] (E : Subcomplex C) (hE : (E : Set X).Nonempty) :
    let _ := cwComplexCollapse E hE
    RelCWComplex.Finite
      (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C))) := by
  let _ := cwComplexCollapse E hE
  have hfin_cell (n : ℕ) : _root_.Finite (cell C n) := RelCWComplex.FiniteType.finite_cell n
  have : RelCWComplex.FiniteDimensional
      (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C))) :=
    ⟨by
      filter_upwards [RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅),
        Filter.eventually_ge_atTop 1] with n hn hn1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      exact (collapseCellSuccEquiv E hE m).isEmpty_congr.2 inferInstance⟩
  have : RelCWComplex.FiniteType
      (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C))) :=
    ⟨fun n ↦ by
      cases n with
      | zero =>
        have := hfin_cell 0
        exact (collapseCellZeroEquiv E hE).finite_iff.2 inferInstance
      | succ m =>
        have := hfin_cell (m + 1)
        exact (collapseCellSuccEquiv E hE m).finite_iff.2 inferInstance⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType _

/-- **Homotopy equivalence for collapsing a contractible subcomplex.** If `E` is a contractible
subcomplex of a Hausdorff CW complex `C`, then the collapse projection
`C → SubspaceCollapse (Subtype.val ⁻¹' E)` is a homotopy equivalence. -/
def collapseHomotopyEquiv (E : Subcomplex C) [ContractibleSpace (E : Set X)] :
    C ≃ₕ SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C) := by
  have hE_sub : (E : Set X) ⊆ C := E.subset_complex
  have hE_homeo : (E : Set X) ≃ₜ (Subtype.val ⁻¹' (E : Set X) : Set C) :=
    { toFun := fun x ↦ ⟨⟨x.val, hE_sub x.property⟩, x.property⟩
      invFun := fun x ↦ ⟨x.val.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  let _ : ContractibleSpace (Subtype.val ⁻¹' (E : Set X) : Set C) :=
    hE_homeo.contractibleSpace_iff.1 inferInstance
  let _ := E.relCWComplex
  exact SubspaceCollapse.homotopyEquiv
    (TauCeti.hasHomotopyExtensionProperty_base (C := C) (D := (E : Set X)))

/-- The forward map of `Subcomplex.collapseHomotopyEquiv` is the collapse quotient map
`SubspaceCollapse.mk`. -/
@[simp]
lemma collapseHomotopyEquiv_apply (E : Subcomplex C) [ContractibleSpace (E : Set X)] (x : C) :
    collapseHomotopyEquiv E x = SubspaceCollapse.mk (Subtype.val ⁻¹' (E : Set X) : Set C) x := by
  have hE_homeo : (E : Set X) ≃ₜ (Subtype.val ⁻¹' (E : Set X) : Set C) :=
    { toFun := fun y ↦ ⟨⟨y.val, E.subset_complex y.property⟩, y.property⟩
      invFun := fun y ↦ ⟨y.val.val, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  have : ContractibleSpace (Subtype.val ⁻¹' (E : Set X) : Set C) :=
    hE_homeo.contractibleSpace_iff.1 inferInstance
  exact SubspaceCollapse.homotopyEquiv_apply _ x

end Collapse

end Subcomplex

/-! ### 2. Reducing a Finite Connected CW Complex to a Single Zero-Cell -/

section ZeroCellReduction

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The subcomplex of `C` generated by a single `1`-cell `e` with endpoints `x` and `y`, having
`0`-cells `{x, y}`, `1`-cell `{e}`, and no higher cells. -/
private def closedCellOneSubcomplex {C : Set X} [CWComplex C] (e : cell C 1)
    {x y : cell C 0} (hxy : cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪
      closedCell (C := C) 0 y) : Subcomplex C :=
  RelCWComplex.Subcomplex.ofIsCellularClosed
    (I := fun n ↦ match n with | 0 => {x, y} | 1 => {e} | _ + 2 => ∅) <| by
    rw [CWComplex.isCellularClosed_iff]
    intro n i hi
    match n with
    | 0 =>
      rintro z ⟨w, hw, rfl⟩
      have hw0 : w = 0 := Subsingleton.elim w 0
      rw [hw0, mem_sphere_zero_iff_norm, norm_zero] at hw
      exact absurd hw zero_ne_one
    | 1 =>
      have rfl_i : i = e := mem_singleton_iff.1 hi
      subst rfl_i
      rw [hxy]
      refine union_subset ?_ ?_
      · refine subset_iUnion₂_of_subset 0 zero_lt_one ?_
        refine subset_iUnion₂_of_subset x (by simp) ?_
        rw [closedCell_zero_eq_singleton, openCell_zero_eq_singleton]
      · refine subset_iUnion₂_of_subset 0 zero_lt_one ?_
        refine subset_iUnion₂_of_subset y (by simp) ?_
        rw [closedCell_zero_eq_singleton, openCell_zero_eq_singleton]
    | _ + 2 => exact hi.elim

private lemma coe_closedCellOneSubcomplex {C : Set X} [CWComplex C] (e : cell C 1)
    {x y : cell C 0} (hxy : cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪
      closedCell (C := C) 0 y) :
    (closedCellOneSubcomplex e hxy : Set X) = closedCell (C := C) 1 e := by
  dsimp only [closedCellOneSubcomplex]
  rw [Subcomplex.coe_ofIsCellularClosed]
  refine subset_antisymm ?_ ?_
  · refine iUnion_subset fun n ↦ iUnion_subset fun j ↦ ?_
    match n with
    | 0 =>
      rcases j.property with hj | hj
      · rw [hj, openCell_zero_eq_singleton, ← closedCell_zero_eq_singleton]
        exact (subset_union_left.trans hxy.symm.le).trans (cellFrontier_subset_closedCell 1 e)
      · rw [hj, openCell_zero_eq_singleton, ← closedCell_zero_eq_singleton]
        exact (subset_union_right.trans hxy.symm.le).trans (cellFrontier_subset_closedCell 1 e)
    | 1 =>
      have hj : j.val = e := mem_singleton_iff.1 j.property
      rw [hj]
      exact openCell_subset_closedCell 1 e
    | _ + 2 => exact j.property.elim
  · rw [← cellFrontier_union_openCell_eq_closedCell 1 e, hxy]
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
      exact subset_iUnion_of_subset 0
        (subset_iUnion_of_subset ⟨x, by simp⟩ subset_rfl)
    · rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
      exact subset_iUnion_of_subset 0
        (subset_iUnion_of_subset ⟨y, by simp⟩ subset_rfl)
    · exact subset_iUnion_of_subset 1
        (subset_iUnion_of_subset ⟨e, by simp⟩ subset_rfl)

/-- If a `1`-cell `e` of a Hausdorff CW complex has two distinct `0`-cells as its endpoints, then
its closed cell is homeomorphic to the closed unit interval `closedBall (0 : Fin 1 → ℝ) 1`, and is
therefore contractible. -/
private lemma contractibleSpace_closedCell_one_of_ne {C : Set X} [CWComplex C] (e : cell C 1)
    {x y : cell C 0} (hxy : cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪
      closedCell (C := C) 0 y) (hne : x ≠ y) :
    ContractibleSpace (closedCell (C := C) 1 e) := by
  let f : closedBall (0 : Fin 1 → ℝ) 1 → closedCell (C := C) 1 e :=
    fun t ↦ ⟨map 1 e t, ⟨t, t.property, rfl⟩⟩
  have hf_cont : Continuous f :=
    ((RelCWComplex.continuousOn 1 e).domRestrict).subtype_mk _
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  have hsphere (t : Fin 1 → ℝ) (ht : t ∈ sphere (0 : Fin 1 → ℝ) 1) :
      t = (fun _ ↦ (1 : ℝ)) ∨ t = (fun _ ↦ (-1 : ℝ)) := by
    have hnorm : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 ht
    have h0 : |t 0| = 1 := by
      have : ‖t‖ = ‖t 0‖ := by
        rw [Pi.norm_def]
        simp
      rwa [this, Real.norm_eq_abs] at hnorm
    rcases (abs_eq zero_le_one).1 h0 with h1 | hm1
    · left; ext i; fin_cases i; exact h1
    · right; ext i; fin_cases i; exact hm1
  have hne_pts : map 1 e (fun _ ↦ (1 : ℝ)) ≠ map 1 e (fun _ ↦ (-1 : ℝ)) := by
    intro heq
    have hmem_x : map 0 x ![] ∈ cellFrontier (C := C) 1 e := by
      rw [hxy, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton]
      exact Or.inl rfl
    have hmem_y : map 0 y ![] ∈ cellFrontier (C := C) 1 e := by
      rw [hxy, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton]
      exact Or.inr rfl
    obtain ⟨tx, htxs, htx⟩ := hmem_x
    obtain ⟨ty, htys, hty⟩ := hmem_y
    have htx_eq : map 1 e tx = map 1 e (fun _ ↦ 1) := by
      rcases hsphere tx htxs with rfl | rfl
      · rfl
      · exact heq.symm
    have hty_eq : map 1 e ty = map 1 e (fun _ ↦ 1) := by
      rcases hsphere ty htys with rfl | rfl
      · rfl
      · exact heq.symm
    have h0eq : map 0 x ![] = map 0 y ![] := by
      rw [← htx, htx_eq, ← hty_eq, hty]
    exact hne ((RelCWComplex.map_zero_eq_self_iff C).1 h0eq)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : map 1 e a.val = map 1 e b.val := congrArg Subtype.val hab
    have ha : a.val ∈ ball (0 : Fin 1 → ℝ) 1 ∨ a.val ∈ sphere (0 : Fin 1 → ℝ) 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 a.property) with h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact Or.inr (mem_sphere_zero_iff_norm.2 h)
    have hb : b.val ∈ ball (0 : Fin 1 → ℝ) 1 ∨ b.val ∈ sphere (0 : Fin 1 → ℝ) 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 b.property) with h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact Or.inr (mem_sphere_zero_iff_norm.2 h)
    have hdisj : Disjoint (openCell (C := C) 1 e) (cellFrontier (C := C) 1 e) := by
      rw [hxy, disjoint_union_right]
      constructor
      · rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
        exact disjoint_openCell_of_ne (by simp)
      · rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
        exact disjoint_openCell_of_ne (by simp)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Subtype.ext ((map 1 e).injOn (by rwa [source_eq]) (by rwa [source_eq]) hval)
    · exact False.elim (hdisj.notMem_of_mem_left ⟨a.val, ha, rfl⟩ ⟨b.val, hb, hval.symm⟩)
    · exact False.elim (hdisj.notMem_of_mem_left ⟨b.val, hb, rfl⟩ ⟨a.val, ha, hval⟩)
    · rcases hsphere a.val ha with ha1 | ham1 <;> rcases hsphere b.val hb with hb1 | hbm1
      · exact Subtype.ext (ha1.trans hb1.symm)
      · exact False.elim (hne_pts (by rw [← ha1, ← hbm1, hval]))
      · exact False.elim (hne_pts (by rw [← hb1, ← ham1, hval]))
      · exact Subtype.ext (ham1.trans hbm1.symm)
  let h : closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ closedCell (C := C) 1 e :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  have : ContractibleSpace (closedBall (0 : Fin 1 → ℝ) 1) :=
    Metric.contractibleSpace_closedBall (x := 0) (r := 1) zero_le_one
  exact h.contractibleSpace_iff.1 inferInstance

/-- If a connected Hausdorff CW complex has at least two distinct `0`-cells, then there exists a
`1`-cell whose two endpoints are distinct `0`-cells. -/
private lemma exists_oneCell_ne_endpoints {C : Set X} [CWComplex C] [ConnectedSpace C]
    {u v : cell C 0} (huv : u ≠ v) :
    ∃ (e : cell C 1) (x y : cell C 0), x ≠ y ∧
      cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y := by
  have hconn : (OneSkeletonGraph C).toSimpleGraph.Connected :=
    isConnected_iff_oneSkeletonGraph_connected.1 (isConnected_iff_connectedSpace.2 inferInstance)
  obtain ⟨w⟩ := hconn ⟨u, trivial⟩ ⟨v, trivial⟩
  cases w with
  | nil => exact False.elim (huv rfl)
  | cons hadj _ =>
    rename_i y _
    obtain ⟨hne, e, he⟩ := Graph.toSimpleGraph_adj .. ▸ hadj
    exact ⟨e, u, y.val, fun h ↦ hne (Subtype.ext h), he⟩

/-- **Zero-cell reduction for finite connected CW complexes.** Every finite connected Hausdorff CW
complex `C` in an ambient space `X : Type u` is homotopy equivalent to a finite Hausdorff CW
complex `W : Type u` with a single `0`-cell. -/
theorem exists_finite_cwComplex_unique_zeroCell {C : Set X} [CWComplex C]
    [RelCWComplex.Finite C] [ConnectedSpace C] :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)),
      Nonempty (Unique (cell (univ : Set W) 0)) ∧ Nonempty (C ≃ₕ W) := by
  suffices h : ∀ (k : ℕ) (Y : Type u) [TopologicalSpace Y] [T2Space Y] (D : Set Y)
      [CWComplex D] [RelCWComplex.Finite D] [ConnectedSpace D],
      Nat.card (cell D 0) = k →
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
        (_ : RelCWComplex.Finite (univ : Set W)),
        Nonempty (Unique (cell (univ : Set W) 0)) ∧ Nonempty (D ≃ₕ W) from
    h (Nat.card (cell C 0)) X C rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Y _ _ D _ _ _ hk
    have : _root_.Finite (cell D 0) := RelCWComplex.FiniteType.finite_cell 0
    have hconn : (OneSkeletonGraph D).toSimpleGraph.Connected :=
      isConnected_iff_oneSkeletonGraph_connected.1 (isConnected_iff_connectedSpace.2 inferInstance)
    have hnonempty0 : Nonempty (cell D 0) := ⟨hconn.nonempty.some.val⟩
    have hk_pos : 0 < k := hk ▸ Nat.card_pos
    by_cases hk1 : k = 1
    · obtain ⟨hsub0, _⟩ := Nat.card_eq_one_iff_unique.1 (hk.trans hk1)
      obtain ⟨v₀⟩ := hnonempty0
      let E : Subcomplex D := RelCWComplex.Subcomplex.ofIsCellularClosed
        (I := fun n ↦ match n with | 0 => {v₀} | _ + 1 => ∅) <| by
          rw [CWComplex.isCellularClosed_iff]
          intro n i hi
          cases n with
          | zero =>
            rintro z ⟨w, hw, rfl⟩
            have hw0 : w = 0 := Subsingleton.elim w 0
            rw [hw0, mem_sphere_zero_iff_norm, norm_zero] at hw
            exact absurd hw zero_ne_one
          | succ _ => exact hi.elim
      have hE_ne : (E : Set Y).Nonempty := by
        refine ⟨map 0 v₀ ![], ?_⟩
        dsimp only [E]
        rw [Subcomplex.coe_ofIsCellularClosed]
        exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨⟨v₀, rfl⟩, by simp [openCell_zero_eq_singleton]⟩⟩
      have hE_sub : (Subtype.val ⁻¹' (E : Set Y) : Set D).Subsingleton := by
        rintro ⟨a, haD⟩ ha ⟨b, hbD⟩ hb
        rw [mem_preimage] at ha hb
        dsimp only [E] at ha hb
        rw [Subcomplex.coe_ofIsCellularClosed] at ha hb
        obtain ⟨na, ⟨ja, hja⟩, hza⟩ := mem_iUnion₂.1 ha
        obtain ⟨nb, ⟨jb, hjb⟩, hzb⟩ := mem_iUnion₂.1 hb
        cases na with
        | succ _ => exact hja.elim
        | zero =>
          cases nb with
          | succ _ => exact hjb.elim
          | zero =>
            have hja' : ja = v₀ := hja
            have hjb' : jb = v₀ := hjb
            subst hja' hjb'
            rw [openCell_zero_eq_singleton, mem_singleton_iff] at hza hzb
            exact Subtype.ext (hza.trans hzb.symm)
      let := Subcomplex.t2Space_collapse E hE_ne
      let := Subcomplex.cwComplexCollapse E hE_ne
      let := Subcomplex.finite_collapse E hE_ne
      have : IsEmpty ↥(E.I 0)ᶜ :=
        ⟨fun ⟨w, hw⟩ ↦ hw (hsub0.elim w v₀ ▸ mem_singleton v₀)⟩
      let e0 : cell (univ : Set (SubspaceCollapse (Subtype.val ⁻¹' (E : Set Y) : Set D))) 0 ≃
          PUnit.{u + 1} :=
        (Subcomplex.collapseCellZeroEquiv E hE_ne).trans (Equiv.sumEmpty PUnit.{u + 1} ↥(E.I 0)ᶜ)
      exact ⟨SubspaceCollapse (Subtype.val ⁻¹' (E : Set Y) : Set D), inferInstance, inferInstance,
        inferInstance, inferInstance, ⟨e0.unique⟩,
        ⟨(SubspaceCollapse.subsingletonHomeomorph hE_sub).toHomotopyEquiv⟩⟩
    · have hk2 : 1 < k := lt_of_le_of_ne hk_pos (Ne.symm hk1)
      have hnt : Nontrivial (cell D 0) :=
        Finite.one_lt_card_iff_nontrivial.1 (hk ▸ hk2)
      obtain ⟨u, v, huv⟩ := exists_pair_ne (cell D 0)
      obtain ⟨e, x, y, hxy_ne, hxy⟩ := exists_oneCell_ne_endpoints (C := D) huv
      let E : Subcomplex D := closedCellOneSubcomplex e hxy
      have hE_coe : (E : Set Y) = closedCell (C := D) 1 e := coe_closedCellOneSubcomplex e hxy
      have hE_ne : (E : Set Y).Nonempty := hE_coe ▸ ⟨map 1 e 0, map_zero_mem_closedCell 1 e⟩
      have : ContractibleSpace (E : Set Y) := by
        have hcontr := contractibleSpace_closedCell_one_of_ne e hxy hxy_ne
        exact (Homeomorph.setCongr hE_coe).contractibleSpace_iff.2 hcontr
      let Q := SubspaceCollapse (Subtype.val ⁻¹' (E : Set Y) : Set D)
      let : T2Space Q := Subcomplex.t2Space_collapse E hE_ne
      let : CWComplex (univ : Set Q) := Subcomplex.cwComplexCollapse E hE_ne
      let : RelCWComplex.Finite (univ : Set Q) := Subcomplex.finite_collapse E hE_ne
      let heq : D ≃ₕ Q := Subcomplex.collapseHomotopyEquiv E
      have : ConnectedSpace Q := by
        rw [connectedSpace_iff_univ,
          ← (SubspaceCollapse.mk_surjective (Subtype.val ⁻¹' (E : Set Y) : Set D)).range_eq]
        exact isConnected_range (SubspaceCollapse.continuous_mk _)
      have : ConnectedSpace (univ : Set Q) :=
        (Homeomorph.Set.univ Q).symm.connectedSpace_iff.1 inferInstance
      have hcard_Q : Nat.card (cell (univ : Set Q) 0) < k := by
        classical
        have hcard_eq : Nat.card (cell (univ : Set Q) 0) = 1 + Nat.card ↥(E.I 0)ᶜ := by
          rw [Nat.card_congr (Subcomplex.collapseCellZeroEquiv E hE_ne), Nat.card_sum,
            Nat.card_unique]
        have hsum : Nat.card ↥(E.I 0) + Nat.card ↥(E.I 0)ᶜ = k := by
          rw [← hk, ← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl (E.I 0))]
        have hpair : Nat.card ↥(E.I 0) = 2 := by
          change Nat.card ↥({x, y} : Set (cell D 0)) = 2
          rw [Nat.card_coe_set_eq, Set.ncard_pair hxy_ne]
        omega
      obtain ⟨W, htop, ht2, hcw, hfin, huniqW, ⟨heqW⟩⟩ :=
        ih (Nat.card (cell (univ : Set Q) 0)) hcard_Q Q (univ : Set Q) rfl
      exact ⟨W, htop, ht2, hcw, hfin, huniqW,
        ⟨heq.trans ((Homeomorph.Set.univ Q).symm.toHomotopyEquiv.trans heqW)⟩⟩

end ZeroCellReduction

end Topology.CWComplex
