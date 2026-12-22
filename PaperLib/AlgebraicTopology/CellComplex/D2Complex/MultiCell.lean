module

public import PaperLib.AlgebraicTopology.CellComplex.D2Complex.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.Homotopy.CellAttachment
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.DiskBoundary

import TauCeti.AlgebraicTopology.Cellular.Incidence
import TauCeti.AlgebraicTopology.Cellular.Naturality
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.CWComplex.Abstract.Trans
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.Covering.Convex

/-!
# Multi-Cell 3-Cell Attachment Construction for Wall's D2 Complexes

This module generalizes Dyer's single-$3$-cell attachment (`PaperLib.AlgebraicTopology.
CellComplex.D2Complex.Dyer`) to simultaneously attaching an arbitrary finite family of $3$-cells
indexed by a type $\iota$ to a finite path-connected Hausdorff $2$-dimensional CW complex $Y$.

Given a basepoint $y_0 \in Y$ and a split monomorphism of $\mathbb{Z}[\pi_1(Y, y_0)]$-modules
$$e_2' : \mathbb{Z}[\pi_1(Y, y_0)]^{\oplus \iota} \longrightarrow C_2(\widetilde Y; \mathbb{Z})$$
satisfying $e_2' \circ \partial_2 = 0$, Hurewicz's theorem on the simply connected universal cover
$\widetilde Y$ represents each basis cycle $z_i = e_2'(e_i)$ by a pointed continuous map
$\widetilde\varphi_i : S^2 \to \widetilde Y$. Attaching a $3$-cell along each composite
$\varphi_i = p \circ \widetilde\varphi_i : S^2 \to Y$ yields a finite path-connected Hausdorff
$3$-dimensional CW complex $X = Y \cup_{\{\varphi_i\}} \bigsqcup_{i \in \iota} D^3$ satisfying:

* `X` has the same number of $m$-cells as `Y` for $m < 3$, `Nat.card ι` $3$-cells, and no cells in
  dimensions $\ge 4$;
* $\pi_1(X, i(y_0)) \simeq^* \pi_1(Y, y_0)$;
* $\chi(X) = \chi(Y) - |\iota|$;
* $X$ is a Wall D2 complex (`TauCeti.IsD2Complex X`), because $\partial_3 : C_3(\widetilde X) \to
  C_2(\widetilde X)$ identifies with the split monomorphism $e_2'$ over $\mathbb{Z}[\pi_1(X)]$.

## Main declarations

* `AlgebraicTopology.multiDyerAttachingMapLift`, `AlgebraicTopology.multiDyerAttachingMap`,
  `AlgebraicTopology.multiDyerThreeComplex`, `AlgebraicTopology.multiDyerThreeComplex_def`,
  `AlgebraicTopology.multiDyerIncl`: the lifted sphere maps $\widetilde\varphi_i : S^2 \to
  \widetilde Y$, their projections $\varphi_i : S^2 \to Y$, the simultaneous $3$-cell attachment,
  and the canonical inclusion $Y \hookrightarrow X$.
* `AlgebraicTopology.cwComplexMultiDyerThreeComplex`,
  `AlgebraicTopology.finite_cwComplexMultiDyerThreeComplex`,
  `AlgebraicTopology.pathConnectedSpace_multiDyerThreeComplex`,
  `AlgebraicTopology.isEmpty_cell_multiDyerThreeComplex_of_four_le`,
  `AlgebraicTopology.card_cell_multiDyerThreeComplex_of_lt_three`,
  `AlgebraicTopology.card_cell_multiDyerThreeComplex_three`: CW structure, finiteness,
  path-connectedness, dimension bound $\le 3$, and exact cell counts.
* `AlgebraicTopology.multiDyerFundamentalGroupMulEquiv`,
  `AlgebraicTopology.cwEulerChar_multiDyerThreeComplex`,
  `AlgebraicTopology.isD2Complex_multiDyerThreeComplex`: fundamental group isomorphism, Euler
  characteristic $\chi(X) = \chi(Y) - |\iota|$, and Wall D2 complex property.
* `AlgebraicTopology.multiDyerFreeHom`, `AlgebraicTopology.multiDyerFreeHom_def`,
  `AlgebraicTopology.multiDyerFreeHom_apply_single`,
  `AlgebraicTopology.multiDyerFreeHom_comp_d_eq_zero`,
  `AlgebraicTopology.isSplitMono_multiDyerFreeHom`,
  `AlgebraicTopology.exists_multiDyerThreeComplex_of_splitTwoCycles`: convenience bridges from a
  family of cellular $2$-cycles with a $\mathbb{Z}[\pi_1(Y, y_0)]$-linear splitting retraction
  $s : C_2(\widetilde Y) \to \mathbb{Z}[\pi_1(Y, y_0)]^{\oplus \iota}$.
* `AlgebraicTopology.exists_nontrivial_multiDyerThreeComplex_empty`: concrete `[Nontrivial]`
  witness attaching an empty family of $3$-cells to $S^1$.

## References

* Wajid Mannan, *Explicit generators for the relation module in the example of
  Gruenberg-Linnell*, arXiv:2308.12930 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Limits Metric Set TauCeti Topology
  Topology.RelCWComplex
open scoped ContinuousMap

namespace AlgebraicTopology

section MultiDyerConstruction

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CWComplex (@univ Y)]
  [RelCWComplex.Finite (@univ Y)] [PathConnectedSpace Y]
  (y₀ : Y) (hdimY : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Y) n))
  {ι : Type}
  (e₂' : Rep.free ℤ (FundamentalGroup Y y₀) ι ⟶
    (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2)

/-- The image in $C_2(\widetilde Y; \mathbb{Z})$ of the $i$-th free basis generator of
`Rep.free ℤ (π₁(Y, y₀)) ι` under `e₂'`. -/
private def multiDyerCycleElement (i : ι) :
    (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 :=
  e₂'.hom (Finsupp.single i (MonoidAlgebra.single 1 1))

private lemma multiDyerCycleElement_d_eq_zero
    (hcycle : e₂' ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0) (i : ι) :
    (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 (multiDyerCycleElement y₀ e₂' i) = 0 := by
  have h := congrArg (fun f ↦ f.hom (Finsupp.single i (MonoidAlgebra.single 1 1))) hcycle
  simpa [multiDyerCycleElement] using h

variable (hcycle : e₂' ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0)

/-- The singular homology class in $H_2(\widetilde Y; \mathbb{Z})$ corresponding to the $i$-th
cellular $2$-cycle `multiDyerCycleElement y₀ e₂' i`. -/
private def multiDyerSingularClass (i : ι) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover y₀)) := by
  let hG := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional y₀
  let C' : Set (UniversalCover y₀) :=
    (UniversalCover.proj : UniversalCover y₀ → Y) ⁻¹' univ
  let _ : CWComplex C' := cwComplexPreimage (univ : Set Y) hG.isCoveringMap
  have _ : T2Space (UniversalCover y₀) := hG.isCoveringMap.t2Space
  let K := ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
    (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (universalCoverCellularChainComplexRep Y y₀ ℤ)
  let z : K.X 2 := multiDyerCycleElement y₀ e₂' i
  have hz : K.d 2 1 z = 0 := multiDyerCycleElement_d_eq_zero y₀ e₂' hcycle i
  let c : K.cycles 2 :=
    (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv.hom
      ((K.sc' 3 2 1).moduleCatCyclesIso.inv.hom ⟨z, hz⟩)
  exact (universalCoverCellularSingularHomologyIso Y y₀ ℤ 2).hom ((K.homologyπ 2).hom c)

omit [RelCWComplex.Finite (@univ Y)] [PathConnectedSpace Y] in
private lemma universalCover_subsingleton_homotopyGroup_lt_two_multi
    [RelCWComplex.FiniteDimensional (@univ Y)] :
    ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) (UniversalCover y₀)
      (UniversalCover.basepointLift y₀)) := by
  have _ : SimplyConnectedSpace (UniversalCover y₀) := UniversalCover.simplyConnectedSpace y₀
  intro k hk
  interval_cases k
  · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  · exact (HomotopyGroup.pi1EquivFundamentalGroup (X := UniversalCover y₀)
      (x := UniversalCover.basepointLift y₀)).subsingleton

/-- A generalized $2$-loop in $\widetilde Y$ whose attaching sphere carries
`multiDyerSingularClass y₀ e₂' hcycle i` in $H_2(\widetilde Y; \mathbb{Z})$. -/
private def multiDyerGenLoop (i : ι) :
    GenLoop (Fin 2) (UniversalCover y₀) (UniversalCover.basepointLift y₀) := by
  let hε := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz 1
  let ε : ℤˣ := hε.choose
  let hsc := universalCover_subsingleton_homotopyGroup_lt_two_multi y₀
  let α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover y₀)) :=
    ((ε⁻¹ : ℤˣ) : ℤ) • multiDyerSingularClass y₀ e₂' hcycle i
  let g := Additive.toMul ((HomotopyGroup.hurewiczAddEquiv hsc).symm α)
  exact Quotient.out g

private lemma singularHomologyMap_multiDyerGenLoop (i : ι) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (GenLoop.diskBoundaryMap (multiDyerGenLoop y₀ e₂' hcycle i))).hom
      ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) 2).app (TopCat.diskBoundary.{0} 3)
        ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 2).inv 1)) =
      multiDyerSingularClass y₀ e₂' hcycle i := by
  let hε := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz 1
  let ε : ℤˣ := hε.choose
  have hspec := hε.choose_spec (TopCat.of (UniversalCover y₀))
    (UniversalCover.basepointLift y₀) (multiDyerGenLoop y₀ e₂' hcycle i)
  rw [hspec]
  let hsc := universalCover_subsingleton_homotopyGroup_lt_two_multi y₀
  let α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover y₀)) :=
    ((ε⁻¹ : ℤˣ) : ℤ) • multiDyerSingularClass y₀ e₂' hcycle i
  have hout : (⟦multiDyerGenLoop y₀ e₂' hcycle i⟧ :
      HomotopyGroup (Fin 2) (UniversalCover y₀) (UniversalCover.basepointLift y₀)) =
      Additive.toMul ((HomotopyGroup.hurewiczAddEquiv hsc).symm α) :=
    Quotient.out_eq _
  have hhur :
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (multiDyerGenLoop y₀ e₂' hcycle i)).hom 1 = α := by
    have h1 := HomotopyGroup.hurewiczAddEquiv_apply hsc
      ((HomotopyGroup.hurewiczAddEquiv hsc).symm α)
    rw [AddEquiv.apply_symm_apply] at h1
    refine (congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : ℤ))
      (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) 1
        (multiDyerGenLoop y₀ e₂' hcycle i)).symm).trans ?_
    rw [hout, ← HomotopyGroup.hurewiczHom_apply]
    exact h1.symm
  rw [hhur]
  change (ε : ℤ) • ((ε⁻¹ : ℤˣ) : ℤ) • multiDyerSingularClass y₀ e₂' hcycle i =
    multiDyerSingularClass y₀ e₂' hcycle i
  rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- The lifted attaching map $\widetilde\varphi_i : S^2 \to \widetilde Y$ of the $i$-th attached
$3$-cell, sending $[S^2]$ to the cycle class of `e₂'(e_i)`. -/
def multiDyerAttachingMapLift (i : ι) :
    TopCat.diskBoundary.{0} 3 ⟶ TopCat.of (UniversalCover y₀) :=
  GenLoop.diskBoundaryMap (multiDyerGenLoop y₀ e₂' hcycle i)

/-- Attaching map $\varphi_i = p \circ \widetilde\varphi_i : S^2 \to Y$ of the $i$-th attached
$3$-cell. -/
def multiDyerAttachingMap (i : ι) :
    TopCat.diskBoundary.{0} 3 ⟶ TopCat.of Y :=
  multiDyerAttachingMapLift y₀ e₂' hcycle i ≫
    TopCat.ofHom ⟨UniversalCover.proj, UniversalCover.continuous_proj y₀⟩

/-- **Simultaneous multi-$3$-cell attachment** $Y \cup_{\{\varphi_i\}} \bigsqcup_{i \in \iota} D^3$
along a family of cellular $2$-cycles packaged by `e₂'`. -/
def multiDyerThreeComplex : Type :=
  cellAttachment (multiDyerAttachingMap y₀ e₂' hcycle)

/-- Defining equation of `TauCeti.multiDyerThreeComplex`. -/
theorem multiDyerThreeComplex_def :
    multiDyerThreeComplex y₀ e₂' hcycle =
      cellAttachment (multiDyerAttachingMap y₀ e₂' hcycle) := (rfl)

/-- Topological space structure on `TauCeti.multiDyerThreeComplex`. -/
instance instTopologicalSpaceMultiDyerThreeComplex :
    TopologicalSpace (multiDyerThreeComplex y₀ e₂' hcycle) :=
  inferInstanceAs (TopologicalSpace
    (cellAttachment (multiDyerAttachingMap y₀ e₂' hcycle)))

/-- Hausdorff (`T2Space`) structure on `TauCeti.multiDyerThreeComplex`. -/
instance instT2SpaceMultiDyerThreeComplex :
    T2Space (multiDyerThreeComplex y₀ e₂' hcycle) :=
  inferInstanceAs (T2Space
    (cellAttachment (multiDyerAttachingMap y₀ e₂' hcycle)))

/-- The inclusion $Y \hookrightarrow Y \cup \bigsqcup_{i \in \iota} D^3$. -/
def multiDyerIncl :
    TopCat.of Y ⟶ TopCat.of (multiDyerThreeComplex y₀ e₂' hcycle) :=
  cellAttachmentIncl (multiDyerAttachingMap y₀ e₂' hcycle)

/-- The canonical CW complex structure on `TauCeti.multiDyerThreeComplex`, obtained by attaching
$|\iota|$ $3$-cells to the finite $2$-complex `Y`. -/
@[instance_reducible]
def cwComplexMultiDyerThreeComplex :
    CWComplex (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) :=
  (cellAttachmentAttachCells (multiDyerAttachingMap y₀ e₂' hcycle)
    ).toRelativeCWComplex.cwComplexTrans (N := 3)
    (fun _ hm ↦ hdimY hm)
    (fun _ hm ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _)

/-- Equivalence identifying the $m$-cells of `multiDyerThreeComplex` with the $m$-cells of `Y`
plus the attached $3$-cells in dimension $3$. -/
private def multiDyerCellEquiv (m : ℕ) :
    @cell _ _ (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) ∅
        (cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle).instRelCWComplex m ≃
      cell (univ : Set Y) m ⊕
        ((cellAttachmentAttachCells (multiDyerAttachingMap y₀ e₂' hcycle)
          ).toRelativeCWComplex.attachCells m (not_isMax m)).ι :=
  (cellAttachmentAttachCells (multiDyerAttachingMap y₀ e₂' hcycle)
    ).toRelativeCWComplex.cwComplexTransCellEquiv (N := 3)
    (fun _ hm ↦ hdimY hm)
    (fun _ hm ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _) m

/-- Equivalence identifying the $3$-cells of `multiDyerThreeComplex` with `ι`. -/
private def multiDyerCellThreeEquiv :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    cell (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) 3 ≃ ι :=
  have _ : IsEmpty (cell (univ : Set Y) 3) := hdimY le_rfl
  (multiDyerCellEquiv y₀ hdimY e₂' hcycle 3).trans
    ((Equiv.emptySum _ _).trans
      (cellAttachmentAttachCells (multiDyerAttachingMap y₀ e₂' hcycle)
        ).toRelativeCWComplexAttachCellsEquiv)

/-- `multiDyerThreeComplex` has no cells in dimensions $\ge 4$. -/
theorem isEmpty_cell_multiDyerThreeComplex_of_four_le :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    ∀ ⦃n : ℕ⦄, 4 ≤ n →
      IsEmpty (cell (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) n) := by
  intro _ m hm
  have _ : IsEmpty (cell (univ : Set Y) m) := hdimY (by omega)
  have _ : IsEmpty (((cellAttachmentAttachCells
      (multiDyerAttachingMap y₀ e₂' hcycle)
      ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
    (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
  exact (multiDyerCellEquiv y₀ hdimY e₂' hcycle m).isEmpty_congr.mpr inferInstance

/-- For a finite index type `ι`, `multiDyerThreeComplex` is a finite CW complex. -/
theorem finite_cwComplexMultiDyerThreeComplex [_root_.Finite ι] :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    RelCWComplex.Finite (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) := by
  let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
  have hcell (m : ℕ) :
      _root_.Finite (cell (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) m) := by
    have _ : _root_.Finite (cell (univ : Set Y) m) := RelCWComplex.FiniteType.finite_cell m
    by_cases hm : m = 3
    · subst hm
      exact Finite.of_equiv ι (multiDyerCellThreeEquiv y₀ hdimY e₂' hcycle).symm
    · have _ : IsEmpty (((cellAttachmentAttachCells
          (multiDyerAttachingMap y₀ e₂' hcycle)
          ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
        (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι hm _
      exact Finite.of_equiv _ (multiDyerCellEquiv y₀ hdimY e₂' hcycle m).symm
  have _ : RelCWComplex.FiniteDimensional (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) :=
    ⟨Filter.eventually_atTop.2
      ⟨4, isEmpty_cell_multiDyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle⟩⟩
  have _ : RelCWComplex.FiniteType (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) := ⟨hcell⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType
    (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle))

/-- `multiDyerThreeComplex` is path-connected. -/
theorem pathConnectedSpace_multiDyerThreeComplex :
    PathConnectedSpace (multiDyerThreeComplex y₀ e₂' hcycle) := by
  have hpi0 := (bijective_homotopyGroupMap_cellAttachmentIncl
    (multiDyerAttachingMap y₀ e₂' hcycle) (N := Fin 0) (by simp) y₀).2
  have _ : Subsingleton (π_ 0 Y y₀) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  have _ : Subsingleton (π_ 0 (multiDyerThreeComplex y₀ e₂' hcycle)
      (multiDyerIncl y₀ e₂' hcycle y₀)) := hpi0.subsingleton
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨⟨⟦multiDyerIncl y₀ e₂' hcycle y₀⟧⟩,
      (HomotopyGroup.pi0EquivZerothHomotopy
        (x := multiDyerIncl y₀ e₂' hcycle y₀)).symm.subsingleton⟩

/-- Attaching $3$-cells induces an isomorphism
$\pi_1(Y \cup \bigsqcup_{i \in \iota} D^3, i(y_0)) \simeq^* \pi_1(Y, y_0)$. -/
def multiDyerFundamentalGroupMulEquiv :
    FundamentalGroup (multiDyerThreeComplex y₀ e₂' hcycle)
      (multiDyerIncl y₀ e₂' hcycle y₀) ≃* FundamentalGroup Y y₀ :=
  (MulEquiv.ofBijective (FundamentalGroup.mapOfEq (multiDyerIncl y₀ e₂' hcycle).hom rfl) <|
    (HomotopyGroup.bijective_map_iff_bijective_mapOfEq
      (multiDyerIncl y₀ e₂' hcycle).hom rfl).1
      (bijective_homotopyGroupMap_cellAttachmentIncl
        (multiDyerAttachingMap y₀ e₂' hcycle) (N := Fin 1) (by simp) y₀)).symm

@[simp]
lemma multiDyerFundamentalGroupMulEquiv_symm_apply (g : FundamentalGroup Y y₀) :
    (multiDyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm g =
      FundamentalGroup.mapOfEq (multiDyerIncl y₀ e₂' hcycle).hom rfl g := by
  unfold multiDyerFundamentalGroupMulEquiv
  rfl

/-- For every $m < 3$, `multiDyerThreeComplex` has the same number of $m$-cells as `Y`. -/
theorem card_cell_multiDyerThreeComplex_of_lt_three {m : ℕ} (hm : m < 3) :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    Nat.card (cell (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) m) =
      Nat.card (cell (univ : Set Y) m) := by
  intro _
  have _ : _root_.Finite (cell (univ : Set Y) m) := RelCWComplex.FiniteType.finite_cell m
  have _ : IsEmpty (((cellAttachmentAttachCells
      (multiDyerAttachingMap y₀ e₂' hcycle)
      ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
    (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
  rw [Nat.card_congr (multiDyerCellEquiv y₀ hdimY e₂' hcycle m), Nat.card_sum,
    Nat.card_of_isEmpty (α := ((cellAttachmentAttachCells
      (multiDyerAttachingMap y₀ e₂' hcycle)
      ).toRelativeCWComplex.attachCells m (not_isMax m)).ι), add_zero]

/-- `multiDyerThreeComplex` has `Nat.card ι` $3$-cells. -/
theorem card_cell_multiDyerThreeComplex_three :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    Nat.card (cell (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) 3) = Nat.card ι := by
  intro _
  exact Nat.card_congr (multiDyerCellThreeEquiv y₀ hdimY e₂' hcycle)

/-- Attaching $|\iota|$ $3$-cells lowers the CW Euler characteristic by $|\iota|$:
$\chi(Y \cup \bigsqcup_{i \in \iota} D^3) = \chi(Y) - |\iota|$. -/
theorem cwEulerChar_multiDyerThreeComplex [_root_.Finite ι] :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    cwEulerChar (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) =
      cwEulerChar (univ : Set Y) - (Nat.card ι : ℤ) := by
  intro _
  have _ : RelCWComplex.Finite (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) :=
    finite_cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
  rw [cwEulerChar_eq_sum_range (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) (N := 4)
      (fun n hn ↦ isEmpty_cell_multiDyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle hn),
    cwEulerChar_eq_sum_range (univ : Set Y) (N := 3) (fun n hn ↦ hdimY hn),
    Finset.sum_range_succ]
  have hsum :
      ∑ m ∈ Finset.range 3,
          (-1 : ℤ) ^ m *
            (Nat.card (cell (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) m) : ℤ) =
        ∑ m ∈ Finset.range 3, (-1 : ℤ) ^ m * (Nat.card (cell (univ : Set Y) m) : ℤ) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [card_cell_multiDyerThreeComplex_of_lt_three y₀ hdimY e₂' hcycle (Finset.mem_range.mp hm)]
  rw [hsum, card_cell_multiDyerThreeComplex_three y₀ hdimY e₂' hcycle]
  ring

private lemma coe_cellAttachingMap_multiDyerTopCell (i : ι) (z : TopCat.diskBoundary.{0} 3) :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    ((cellAttachingMap ((multiDyerCellThreeEquiv y₀ hdimY e₂' hcycle).symm i) z :
      skeletonLT (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) ((3 : ℕ) : ℕ∞)) :
      multiDyerThreeComplex y₀ e₂' hcycle) =
      multiDyerIncl y₀ e₂' hcycle (multiDyerAttachingMap y₀ e₂' hcycle i z) := by
  let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
  rw [coe_cellAttachingMap_apply]
  let φ := multiDyerAttachingMap y₀ e₂' hcycle
  let c := (cellAttachmentAttachCells φ).toRelativeCWComplex
  let k := (cellAttachmentAttachCells φ).toRelativeCWComplexAttachCellsEquiv.symm i
  have hsymm : (multiDyerCellThreeEquiv y₀ hdimY e₂' hcycle).symm i =
      (multiDyerCellEquiv y₀ hdimY e₂' hcycle 3).symm (.inr k) := by
    have _ : IsEmpty (cell (univ : Set Y) 3) := hdimY le_rfl
    rfl
  rw [hsymm]
  have hmap := TopCat.RelativeCWComplex.map_cwComplexTransCellEquiv_symm_inr
    (X := TopCat.of Y) c (N := 3) (fun _ hm' ↦ hdimY hm')
    (fun _ hm' ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _) 3 k (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 z))
  refine hmap.trans ?_
  rw [Homeomorph.symm_apply_apply]
  have hι : (⟨3, not_isMax 3, k⟩ : c.Cells).ι = cellAttachmentCell φ i := by
    have h := (cellAttachmentAttachCells φ).toRelativeCWComplex_cells_ι k
    have hk : (cellAttachmentAttachCells φ).toRelativeCWComplexAttachCellsEquiv k = i :=
      Equiv.apply_symm_apply _ i
    rw [hk, cellAttachmentAttachCells_cell] at h
    exact h
  rw [hι]
  exact (ConcreteCategory.congr_hom (cellAttachment_boundary φ i) z).symm

/-- **Multi-cell $3$-cell attachment is a Wall D2 complex**: if `ι` is finite and `e₂'` is a split
monomorphism `Rep.free ℤ π₁(Y, y₀) ι ⟶ C₂(Ỹ; ℤ)` with `e₂' ≫ ∂₂ = 0`, then
`multiDyerThreeComplex y₀ e₂' hcycle` satisfies `TauCeti.IsD2Complex`. -/
theorem isD2Complex_multiDyerThreeComplex [_root_.Finite ι] (hsplit : IsSplitMono e₂') :
    let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
    IsD2Complex (multiDyerThreeComplex y₀ e₂' hcycle) := by
  let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
  have _ : RelCWComplex.Finite (univ : Set (multiDyerThreeComplex y₀ e₂' hcycle)) :=
    finite_cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
  have _ : PathConnectedSpace (multiDyerThreeComplex y₀ e₂' hcycle) :=
    pathConnectedSpace_multiDyerThreeComplex y₀ e₂' hcycle
  have hdim4 := isEmpty_cell_multiDyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle
  let X := multiDyerThreeComplex y₀ e₂' hcycle
  let inc := multiDyerIncl y₀ e₂' hcycle
  let x₀ : X := inc y₀
  rw [isD2Complex_iff_isSplitMono x₀ hdim4]
  let ψ : FundamentalGroup Y y₀ ≃* FundamentalGroup X x₀ :=
    (multiDyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm
  let hGY := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional y₀
  let hGX := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
  let CY : Set (UniversalCover y₀) :=
    (UniversalCover.proj : UniversalCover y₀ → Y) ⁻¹' univ
  let CX : Set (UniversalCover x₀) :=
    (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ
  let _ : CWComplex CY := cwComplexPreimage (univ : Set Y) hGY.isCoveringMap
  let _ : CWComplex CX := cwComplexPreimage (univ : Set X) hGX.isCoveringMap
  have _ : T2Space (UniversalCover y₀) := hGY.isCoveringMap.t2Space
  have _ : T2Space (UniversalCover x₀) := hGX.isCoveringMap.t2Space
  let itilde : C(UniversalCover y₀, UniversalCover x₀) := UniversalCover.mapOfEq inc.hom rfl
  let fTop : TopCat.of CY ⟶ TopCat.of CX :=
    TopCat.ofHom ⟨fun e ↦ ⟨itilde e.val, mem_univ _⟩,
      (itilde.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hf_cell : IsCellular CY CX fTop := by
    refine isCellular_of_map_eq CY CX (fun _ h ↦ h.elim) fun m c ↦ ?_
    let p := cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m c
    let jX : cell (univ : Set X) m := (multiDyerCellEquiv y₀ hdimY e₂' hcycle m).symm (.inl p.1)
    have hmap_inl : ⇑(map m jX) = inc ∘ map m p.1 :=
      TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
        (X := TopCat.of Y) _ _ _ m p.1
    have hproj0 : (itilde (map m c 0)).proj = map m jX 0 := by
      have hc0 : (map m c 0).proj = map m p.1 0 := by
        have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m).symm p = c :=
          Equiv.symm_apply_apply _ c
        rw [← hc]
        exact apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p
          (mem_closedBall_self zero_le_one)
      rw [UniversalCover.proj_mapOfEq, hc0, congr_fun hmap_inl 0]
      rfl
    let pX : Σ j : cell (univ : Set X) m, UniversalCover.proj ⁻¹' {map m j 0} :=
      ⟨jX, ⟨itilde (map m c 0), hproj0⟩⟩
    let cX : cell CX m := (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap m).symm pX
    refine ⟨cX, fun x hx _ ↦ ?_⟩
    change itilde (map m c x) = map m cX x
    have hcomp : UniversalCover.proj ∘
        (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ itilde (map m c y)) =
        UniversalCover.proj ∘ (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ map m cX y) := by
      funext y
      have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m).symm p = c :=
        Equiv.symm_apply_apply _ c
      have h1 : (itilde (map m c y)).proj = inc (map m p.1 y) := by
        rw [UniversalCover.proj_mapOfEq, ← hc,
          apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p y.property]
      have h2 : (map m cX y).proj = map m jX y :=
        apply_map_cellPreimageEquiv_symm (univ : Set X) hGX.isCoveringMap pX y.property
      exact h1.trans ((congr_fun hmap_inl y).symm.trans h2.symm)
    have hcont1 : Continuous (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ itilde (map m c y)) :=
      itilde.continuous.comp
        (continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CY) m c))
    have hcont2 : Continuous (fun y : closedBall (0 : Fin m → ℝ) 1 ↦ map m cX y) :=
      continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CX) m cX)
    have h0 : itilde (map m c 0) = map m cX 0 :=
      (map_cellPreimageEquiv_symm_zero (univ : Set X) hGX.isCoveringMap pX).symm
    have _ : PreconnectedSpace (closedBall (0 : Fin m → ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_closedBall (0 : Fin m → ℝ) 1).isPreconnected
    exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont1 hcont2 hcomp
      ⟨0, mem_closedBall_self zero_le_one⟩ h0) ⟨x, hx⟩
  -- Build the equivariant isomorphism `f₂ : C₂(Ỹ) ≅ Res(ψ)(C₂(X̃))`.
  let cellMap2 : cell CY 2 → cell CX 2 := fun c ↦
    let p := cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c
    let jX : cell (univ : Set X) 2 := (multiDyerCellEquiv y₀ hdimY e₂' hcycle 2).symm (.inl p.1)
    have hmap_inl : ⇑(map 2 jX) = inc ∘ map 2 p.1 :=
      TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
        (X := TopCat.of Y) _ _ _ 2 p.1
    have hproj0 : (itilde (map 2 c 0)).proj = map 2 jX 0 := by
      have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).symm p = c :=
        Equiv.symm_apply_apply _ c
      have hc0 : (map 2 c 0).proj = map 2 p.1 0 := by
        rw [← hc]
        exact apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p
          (mem_closedBall_self zero_le_one)
      rw [UniversalCover.proj_mapOfEq, hc0, congr_fun hmap_inl 0]
      rfl
    (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2).symm
      ⟨jX, ⟨itilde (map 2 c 0), hproj0⟩⟩
  have hcellMap2_fst (c : cell CY 2) :
      (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c)).1 =
        (multiDyerCellEquiv y₀ hdimY e₂' hcycle 2).symm
          (.inl (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c).1) :=
    congrArg Sigma.fst (Equiv.apply_symm_apply _ _)
  have hcellMap2_snd (c : cell CY 2) :
      ((cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c)).2 :
        UniversalCover x₀) = itilde (map 2 c 0) :=
    congrArg (fun s ↦ s.2.val) (Equiv.apply_symm_apply
      (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2) _)
  have hcellMap2_eq (c : cell CY 2) :
      cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2
          (cellularChainBasis CY ℤ 2 c) =
        cellularChainBasis CX ℤ 2 (cellMap2 c) := by
    refine cellularChainGroupMap_cellularChainBasis CY CX hf_cell ℤ fun x hx _ ↦ ?_
    change itilde (map 2 c x) = map 2 (cellMap2 c) x
    let p := cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c
    let jX : cell (univ : Set X) 2 := (multiDyerCellEquiv y₀ hdimY e₂' hcycle 2).symm (.inl p.1)
    have hmap_inl : ⇑(map 2 jX) = inc ∘ map 2 p.1 :=
      TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
        (X := TopCat.of Y) _ _ _ 2 p.1
    have hcomp : UniversalCover.proj ∘
        (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ itilde (map 2 c y)) =
        UniversalCover.proj ∘
        (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ map 2 (cellMap2 c) y) := by
      funext y
      have hc : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).symm p = c :=
        Equiv.symm_apply_apply _ c
      have h1 : (itilde (map 2 c y)).proj = inc (map 2 p.1 y) := by
        rw [UniversalCover.proj_mapOfEq, ← hc,
          apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap p y.property]
      have h2 : (map 2 (cellMap2 c) y).proj = map 2 jX y := by
        have hp2 := apply_map_cellPreimageEquiv_symm (univ : Set X) hGX.isCoveringMap
          (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c)) y.property
        rw [Equiv.symm_apply_apply, hcellMap2_fst c] at hp2
        exact hp2
      exact h1.trans ((congr_fun hmap_inl y).symm.trans h2.symm)
    have hcont1 :
        Continuous (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ itilde (map 2 c y)) :=
      itilde.continuous.comp
        (continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CY) 2 c))
    have hcont2 :
        Continuous (fun y : closedBall (0 : Fin 2 → ℝ) 1 ↦ map 2 (cellMap2 c) y) :=
      continuousOn_iff_continuous_domRestrict.1
        (RelCWComplex.continuousOn (C := CX) 2 (cellMap2 c))
    have h0 : itilde (map 2 c 0) = map 2 (cellMap2 c) 0 := by
      have hm0 := map_cellPreimageEquiv_symm_zero (univ : Set X) hGX.isCoveringMap
        (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 c))
      rw [Equiv.symm_apply_apply] at hm0
      exact (hcellMap2_snd c).symm.trans hm0.symm
    have _ : PreconnectedSpace (closedBall (0 : Fin 2 → ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_closedBall (0 : Fin 2 → ℝ) 1).isPreconnected
    exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont1 hcont2 hcomp
      ⟨0, mem_closedBall_self zero_le_one⟩ h0) ⟨x, hx⟩
  let _ : MulAction (FundamentalGroup Y y₀) (cell CY 2) :=
    cellPreimageMulAction (univ : Set Y) hGY 2
  let _ : MulAction (FundamentalGroup X x₀) (cell CX 2) :=
    cellPreimageMulAction (univ : Set X) hGX 2
  have hcellMap2_smul (g : FundamentalGroup Y y₀) (c : cell CY 2) :
      cellMap2 (g • c) = ψ g • cellMap2 c := by
    apply (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2).injective
    have hfst : (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 (g • c))).1 =
        (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (ψ g • cellMap2 c)).1 := by
      rw [hcellMap2_fst, cellPreimageEquiv_smul_fst, cellPreimageEquiv_smul_fst, hcellMap2_fst]
    refine Sigma.ext hfst ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hfst])).mpr ?_
    rw [hcellMap2_snd, coe_cellPreimageEquiv_smul_snd, hcellMap2_snd, map_smul_cellPreimage]
    change UniversalCover.mapOfEq inc.hom rfl (g • map 2 c 0) =
      (multiDyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm g •
        UniversalCover.mapOfEq inc.hom rfl (map 2 c 0)
    rw [multiDyerFundamentalGroupMulEquiv_symm_apply]
    exact UniversalCover.mapOfEq_smul inc.hom rfl g (map 2 c 0)
  have hf_intertwine2 (g : FundamentalGroup Y y₀) :
      (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom ∘ₗ
          cellularChainRepresentation (univ : Set Y) hGY ℤ 2 g =
        cellularChainRepresentation (univ : Set X) hGX ℤ 2 (ψ g) ∘ₗ
          (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom := by
    apply (cellularChainBasis CY ℤ 2).ext
    intro c
    simp only [LinearMap.comp_apply]
    rw [cellularChainRepresentation_cellularChainBasis, hcellMap2_eq, hcellMap2_eq,
      cellularChainRepresentation_cellularChainBasis, hcellMap2_smul]
  let f₂Rep : Rep.of (cellularChainRepresentation (univ : Set Y) hGY ℤ 2) ⟶
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.of (cellularChainRepresentation (univ : Set X) hGX ℤ 2)) :=
    Rep.ofHom
      { toLinearMap := (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom
        isIntertwining' g := hf_intertwine2 g }
  let f₂ : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 ⟶
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        ((universalCoverCellularChainComplexRep X x₀ ℤ).X 2) :=
    eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2) ≫ f₂Rep ≫
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
        (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 2).symm)
  have hf₂_iso : IsIso f₂ := by
    have hX2_empty : IsEmpty (((cellAttachmentAttachCells
        (multiDyerAttachingMap y₀ e₂' hcycle)
        ).toRelativeCWComplex.attachCells 2 (not_isMax 2)).ι) :=
      (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
    have hf₂_basis_bijective : Function.Bijective
        (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom := by
      have hcellMap_bij : Function.Bijective cellMap2 := by
        constructor
        · intro c₁ c₂ hEq
          have hj_eq : (multiDyerCellEquiv y₀ hdimY e₂' hcycle 2).symm
              (.inl (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁).1) =
              (multiDyerCellEquiv y₀ hdimY e₂' hcycle 2).symm
              (.inl (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂).1) := by
            rw [← hcellMap2_fst c₁, ← hcellMap2_fst c₂, hEq]
          have hjY : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁).1 =
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂).1 :=
            Sum.inl.inj ((multiDyerCellEquiv y₀ hdimY e₂' hcycle 2).symm.injective hj_eq)
          have hval_eq : itilde (map 2 c₁ 0) = itilde (map 2 c₂ 0) := by
            rw [← hcellMap2_snd c₁, ← hcellMap2_snd c₂, hEq]
          have hproj_same : (map 2 c₁ 0).proj = (map 2 c₂ 0).proj := by
            have h1 := apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁)
              (mem_closedBall_self zero_le_one)
            have h2 := apply_map_cellPreimageEquiv_symm (univ : Set Y) hGY.isCoveringMap
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂)
              (mem_closedBall_self zero_le_one)
            rw [Equiv.symm_apply_apply] at h1 h2
            rw [h1, h2, hjY]
          obtain ⟨g, hg⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hproj_same
          have hsmul : ψ g • itilde (map 2 c₂ 0) = itilde (map 2 c₂ 0) := by
            have hg' : g • map 2 c₂ 0 = map 2 c₁ 0 := hg
            have hmap_smul : itilde (g • map 2 c₂ 0) = ψ g • itilde (map 2 c₂ 0) := by
              change UniversalCover.mapOfEq inc.hom rfl (g • map 2 c₂ 0) =
                (multiDyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm g •
                  UniversalCover.mapOfEq inc.hom rfl (map 2 c₂ 0)
              rw [multiDyerFundamentalGroupMulEquiv_symm_apply]
              exact UniversalCover.mapOfEq_smul inc.hom rfl g (map 2 c₂ 0)
            rw [← hmap_smul, hg', hval_eq]
          have hg1 : g = 1 :=
            ψ.injective ((IsCancelSMul.right_cancel (ψ g) 1 (itilde (map 2 c₂ 0))
              (hsmul.trans (one_smul _ _).symm)).trans (map_one ψ).symm)
          have hcenter : map 2 c₁ 0 = map 2 c₂ 0 := by
            have hg' : g • map 2 c₂ 0 = map 2 c₁ 0 := hg
            rw [← hg', hg1, one_smul]
          apply (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).injective
          refine Sigma.ext hjY ?_
          have h1 := map_cellPreimageEquiv_symm_zero (univ : Set Y) hGY.isCoveringMap
            (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₁)
          have h2 := map_cellPreimageEquiv_symm_zero (univ : Set Y) hGY.isCoveringMap
            (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 c₂)
          rw [Equiv.symm_apply_apply] at h1 h2
          exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hjY])).mpr
            (h1.symm.trans (hcenter.trans h2))
        · intro cX
          let pX := cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 cX
          rcases hj : multiDyerCellEquiv y₀ hdimY e₂' hcycle 2 pX.1 with jY | k
          · have hjX : pX.1 = (multiDyerCellEquiv y₀ hdimY e₂' hcycle 2).symm (.inl jY) :=
              (Equiv.eq_symm_apply _).mpr hj
            have hmap_inl : ⇑(map 2 pX.1) = inc ∘ map 2 jY := by
              rw [hjX]
              exact TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
                (X := TopCat.of Y) _ _ _ 2 jY
            obtain ⟨eY, heY⟩ := UniversalCover.proj_surjective (x₀ := y₀) (map 2 jY 0)
            have hproj_itilde : (itilde eY).proj = pX.2.val.proj := by
              rw [UniversalCover.proj_mapOfEq, heY]
              have hp2 : pX.2.val.proj = map 2 pX.1 0 := pX.2.property
              rw [hp2, congr_fun hmap_inl 0]
              rfl
            obtain ⟨gX, hgX⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp hproj_itilde.symm
            let gY : FundamentalGroup Y y₀ := ψ.symm gX
            let eY' : UniversalCover y₀ := gY • eY
            have heY' : eY'.proj = map 2 jY 0 := by
              rw [UniversalCover.proj_smul, heY]
            let cY : cell CY 2 :=
              (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2).symm ⟨jY, ⟨eY', heY'⟩⟩
            refine ⟨cY, ?_⟩
            apply (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2).injective
            have hcY_fst : (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap 2 cY).1 = jY :=
              congrArg Sigma.fst (Equiv.apply_symm_apply _ _)
            have hfst : (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 2 (cellMap2 cY)).1 =
                pX.1 := by
              rw [hcellMap2_fst cY, hcY_fst, hjX]
            refine Sigma.ext hfst ?_
            refine (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hfst])).mpr ?_
            rw [hcellMap2_snd cY]
            have hcY0 : map 2 cY 0 = eY' :=
              map_cellPreimageEquiv_symm_zero (univ : Set Y) hGY.isCoveringMap
                ⟨jY, ⟨eY', heY'⟩⟩
            rw [hcY0]
            have hgX' : gX • itilde eY = pX.2.val := hgX
            have hsmul' : itilde (gY • eY) = ψ gY • itilde eY := by
              change UniversalCover.mapOfEq inc.hom rfl (gY • eY) =
                (multiDyerFundamentalGroupMulEquiv y₀ e₂' hcycle).symm gY •
                  UniversalCover.mapOfEq inc.hom rfl eY
              rw [multiDyerFundamentalGroupMulEquiv_symm_apply]
              exact UniversalCover.mapOfEq_smul inc.hom rfl gY eY
            change itilde (gY • eY) = pX.2.val
            rw [hsmul', MulEquiv.apply_symm_apply, hgX']
          · exact hX2_empty.elim k
      let eCell : cell CY 2 ≃ cell CX 2 := Equiv.ofBijective cellMap2 hcellMap_bij
      let bY := cellularChainBasis CY ℤ 2
      let bX := cellularChainBasis CX ℤ 2
      have hlin : (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom =
          (bY.equiv bX eCell).toLinearMap := by
        apply bY.ext
        intro c
        rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, hcellMap2_eq c]
        rfl
      rw [hlin]
      exact (bY.equiv bX eCell).bijective
    have _ : IsIso f₂Rep := by
      have _ :
          IsIso ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ)).map f₂Rep) :=
        (ConcreteCategory.isIso_iff_bijective _).2 hf₂_basis_bijective
      exact isIso_of_reflects_iso f₂Rep
        (forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ))
    have _ : IsIso ((Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
        (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 2).symm)) :=
      Functor.map_isIso _ _
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance inferInstance)
  -- For each `i : ι`, pick the canonical lifted $3$-cell `cTilde3 i` over `e3.symm i` whose
  -- boundary equals `f₂(multiDyerCycleElement y₀ e₂' i)`.
  let e3 : cell (univ : Set X) 3 ≃ ι := multiDyerCellThreeEquiv y₀ hdimY e₂' hcycle
  let s₀ : TopCat.diskBoundary.{0} 3 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let x₀Ball : closedBall (0 : Fin 3 → ℝ) 1 :=
    diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 s₀)
  have hcellLift (i : ι) :
      ∃ cT : cell CX 3,
        (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 3 cT).1 = e3.symm i ∧
        (cellularDifferential CX (ModuleCat.of ℤ ℤ) 2).hom (cellularChainBasis CX ℤ 3 cT) =
          (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom
            ((eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)).hom
              (multiDyerCycleElement y₀ e₂' i)) := by
    let c₃ : cell (univ : Set X) 3 := e3.symm i
    have hproj_s₀ :
        (itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i s₀)).proj = map 3 c₃ x₀Ball := by
      rw [UniversalCover.proj_mapOfEq]
      have h1 := coe_cellAttachingMap_multiDyerTopCell y₀ hdimY e₂' hcycle i s₀
      rw [coe_cellAttachingMap_apply] at h1
      exact h1.symm
    let cellBall₃ : C(closedBall (0 : Fin 3 → ℝ) 1, X) :=
      ⟨fun y ↦ map 3 c₃ y,
        continuousOn_iff_continuous_domRestrict.1
          (RelCWComplex.continuousOn (C := (univ : Set X)) 3 c₃)⟩
    obtain ⟨L, ⟨hLx₀, hLproj⟩, -⟩ :=
      hGX.isCoveringMap.existsUnique_continuousMap_lifts_of_convex (convex_closedBall 0 1) cellBall₃
        x₀Ball (itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i s₀)) hproj_s₀
    have hL0 : (L ⟨0, mem_closedBall_self zero_le_one⟩).proj = map 3 c₃ 0 :=
      congr_fun hLproj ⟨0, mem_closedBall_self zero_le_one⟩
    let cT : cell CX 3 :=
      (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 3).symm
        ⟨c₃, ⟨L ⟨0, mem_closedBall_self zero_le_one⟩, hL0⟩⟩
    refine ⟨cT, congrArg Sigma.fst (Equiv.apply_symm_apply _ _), ?_⟩
    have hmap_cT_eq_L (y : closedBall (0 : Fin 3 → ℝ) 1) : map 3 cT y = L y := by
      have hcomp : UniversalCover.proj ∘
          (fun w : closedBall (0 : Fin 3 → ℝ) 1 ↦ map 3 cT w) =
          UniversalCover.proj ∘ L := by
        funext w
        exact (apply_map_cellPreimageEquiv_symm (univ : Set X) hGX.isCoveringMap _ w.property).trans
          (congr_fun hLproj w).symm
      have hcont : Continuous (fun w : closedBall (0 : Fin 3 → ℝ) 1 ↦ map 3 cT w) :=
        continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn (C := CX) 3 cT)
      have h0 : map 3 cT 0 = L ⟨0, mem_closedBall_self zero_le_one⟩ :=
        map_cellPreimageEquiv_symm_zero (univ : Set X) hGX.isCoveringMap _
      have _ : PreconnectedSpace (closedBall (0 : Fin 3 → ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1
          (convex_closedBall (0 : Fin 3 → ℝ) 1).isPreconnected
      exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont L.continuous hcomp
        ⟨0, mem_closedBall_self zero_le_one⟩ h0) y
    have hcoe_att_cT (z : TopCat.diskBoundary.{0} 3) :
        ((cellAttachingMap cT z : skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀) =
          itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i z) := by
      have hcomp : UniversalCover.proj ∘
          (fun w : TopCat.diskBoundary.{0} 3 ↦
            ((cellAttachingMap cT w : skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀)) =
          UniversalCover.proj ∘ (fun w : TopCat.diskBoundary.{0} 3 ↦
            itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i w)) := by
        funext w
        change ((cellAttachingMap cT w :
            skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀).proj =
          (itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i w)).proj
        rw [coe_cellAttachingMap_apply, hmap_cT_eq_L, UniversalCover.proj_mapOfEq]
        have hLw : (L (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 w))).proj =
            map 3 c₃ (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 w)) :=
          congr_fun hLproj (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 w))
        rw [hLw]
        have h1 := coe_cellAttachingMap_multiDyerTopCell y₀ hdimY e₂' hcycle i w
        rw [coe_cellAttachingMap_apply] at h1
        exact h1
      have hcont1 : Continuous (fun w : TopCat.diskBoundary.{0} 3 ↦
          ((cellAttachingMap cT w :
            skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀)) :=
        continuous_subtypeVal.comp (cellAttachingMap cT).hom.continuous
      have hcont2 : Continuous (fun w : TopCat.diskBoundary.{0} 3 ↦
          itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i w)) :=
        itilde.continuous.comp (multiDyerAttachingMapLift y₀ e₂' hcycle i).hom.continuous
      have hs₀ :
          ((cellAttachingMap cT s₀ :
            skeletonLT CX ((3 : ℕ) : ℕ∞)) : UniversalCover x₀) =
          itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i s₀) := by
        rw [coe_cellAttachingMap_apply, hmap_cT_eq_L, hLx₀]
      have _ : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          norm_num) (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
      have _ : PreconnectedSpace (TopCat.diskBoundary.{0} 3) :=
        Homeomorph.ulift.symm.surjective.denseRange.preconnectedSpace
          Homeomorph.ulift.symm.continuous
      exact congr_fun (hGX.isCoveringMap.eq_of_comp_eq hcont1 hcont2 hcomp s₀ hs₀) z
    let R := ModuleCat.of ℤ ℤ
    have hCY_sk3 : (skeletonLT CY ((3 : ℕ) : ℕ∞) : Set (UniversalCover y₀)) = CY := by
      apply subset_antisymm (skeletonLT CY ((3 : ℕ) : ℕ∞)).subset_complex
      intro e he
      rw [← CWComplex.union (C := CY)] at he
      simp only [mem_iUnion] at he
      obtain ⟨m, c, w, hw, rfl⟩ := he
      have hm3 : m < 3 := by
        by_contra h
        exact (hdimY (not_lt.mp h)).elim (cellPreimageEquiv (univ : Set Y) hGY.isCoveringMap m c).1
      rw [coe_skeletonLT, empty_union]
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨by exact_mod_cast hm3,
        mem_iUnion.mpr ⟨c, w, hw, rfl⟩⟩⟩
    let eCY : UniversalCover y₀ ≃ₜ CY :=
      (Homeomorph.Set.univ (UniversalCover y₀)).symm.trans
        (Homeomorph.setCongr preimage_univ.symm)
    let eSkY : CY ≃ₜ skeletonLT CY ((3 : ℕ) : ℕ∞) := (Homeomorph.setCongr hCY_sk3).symm
    let isoYSk : TopCat.of (UniversalCover y₀) ≅ skeletonObj CY 3 :=
      @TopCat.isoOfHomeo (TopCat.of (UniversalCover y₀)) (skeletonObj CY 3) (eCY.trans eSkY)
    let φY : TopCat.diskBoundary.{0} 3 ⟶ skeletonObj CY 3 :=
      multiDyerAttachingMapLift y₀ e₂' hcycle i ≫ isoYSk.hom
    have hatt_factor : cellAttachingMap cT = φY ≫ skeletonMap CY CX hf_cell 3 := by
      refine TopCat.ext fun z ↦ Subtype.ext ?_
      refine (hcoe_att_cT z).trans ?_
      change itilde (multiDyerAttachingMapLift y₀ e₂' hcycle i z) =
        ((skeletonMap CY CX hf_cell 3).hom.toFun (φY z)).val
      rw [skeletonMap_apply]
      rfl
    let genS2 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj
        (TopCat.diskBoundary.{0} 3) :=
      ((reducedSingularHomologyι R 2).app (TopCat.diskBoundary.{0} 3)).hom
        ((reducedSingularHomologyTopCatSphereIso R 2).inv.hom (1 : ℤ))
    have hstepB : (cellularDifferential CX R 2).hom (cellularChainBasis CX ℤ 3 cT) =
        (skeletonPairπ CX R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap cT)) R 2).hom genS2) := by
      rw [cellularChainBasis_apply]
      have h := ι_cellularChainGroupIso_inv_comp_cellularDifferential CX R 2 cT
      exact congrArg (fun m ↦ m.hom (1 : ℤ)) h
    rw [hstepB, hatt_factor, TopCat.toSSet.map_comp, SSet.homologyMap_comp]
    have hnat_π : SSet.homologyMap (TopCat.toSSet.map (skeletonMap CY CX hf_cell 3)) R 2 ≫
        skeletonPairπ CX R 2 =
        skeletonPairπ CY R 2 ≫ cellularChainGroupMap CY CX hf_cell R 2 := by
      have h := TopPair.singularHomologyπ_naturality (skeletonPairMap CY CX hf_cell 2) (R := R) 2
      rw [skeletonPairMap_fst, ← cellularChainGroupMap_def] at h
      exact h
    have hstepC : (skeletonPairπ CX R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map φY) R 2 ≫
            SSet.homologyMap (TopCat.toSSet.map (skeletonMap CY CX hf_cell 3)) R 2).hom genS2) =
        (cellularChainGroupMap CY CX hf_cell R 2).hom
          ((skeletonPairπ CY R 2).hom
            ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) := by
      have h := congrArg (fun m ↦ m.hom ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2))
        hnat_π
      erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
      erw [ModuleCat.comp_apply]
      exact h
    rw [hstepC]
    congr 1
    let K := ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
      (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (universalCoverCellularChainComplexRep Y y₀ ℤ)
    let zK : K.X 2 := multiDyerCycleElement y₀ e₂' i
    have hzK : K.d 2 1 zK = 0 := multiDyerCycleElement_d_eq_zero y₀ e₂' hcycle i
    let cK : K.cycles 2 :=
      (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv.hom
        ((K.sc' 3 2 1).moduleCatCyclesIso.inv.hom ⟨zK, hzK⟩)
    let isoF := cellularChainComplexRepForget₂Iso (univ : Set Y) hGY ℤ
    have hK_eq : K = ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
        (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (cellularChainComplexRep (univ : Set Y) hGY ℤ) :=
      congrArg (((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀))
        (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj)
        (universalCoverCellularChainComplexRep_def Y y₀ ℤ)
    let cY : (cellularChainComplex CY R).cycles 2 :=
      (HomologicalComplex.cyclesMap (eqToHom hK_eq ≫ isoF.hom) 2).hom cK
    have hiCycles_cY : ((cellularChainComplex CY R).iCycles 2).hom cY =
        (eqToHom (cellularChainComplex_X CY R 2).symm).hom
          ((eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)).hom zK) := by
      have h1 := HomologicalComplex.cyclesMap_i (eqToHom hK_eq ≫ isoF.hom) 2
      have h2 := congrArg (fun m ↦ m.hom cK) h1
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      have hcKi : (K.iCycles 2).hom cK = zK := by
        have ha := congrArg
          (fun m ↦ m.hom ((K.sc' 3 2 1).moduleCatCyclesIso.inv.hom ⟨zK, hzK⟩))
          (K.cyclesIsoSc'_inv_iCycles 3 2 1 (by simp) (by simp))
        have hb := congrArg (fun m ↦ m.hom ⟨zK, hzK⟩)
          (K.sc' 3 2 1).moduleCatCyclesIso_inv_iCycles
        exact ha.trans hb
      rw [hcKi] at h2
      refine h2.trans ?_
      have hcomp_f : ((eqToHom hK_eq ≫ isoF.hom).f 2).hom zK =
          (isoF.hom.f 2).hom
            ((eqToHom (congrArg
              (fun C : ChainComplex (ModuleCat.{0} ℤ) ℕ ↦ C.X 2) hK_eq)).hom zK) := by
        rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
          HomologicalComplex.eqToHom_f hK_eq 2]
      rw [hcomp_f, cellularChainComplexRepForget₂Iso_hom_f]
      have hEqX : K.X 2 =
          ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ)).obj
            (Rep.of (cellularChainRepresentation (univ : Set Y) hGY ℤ 2))) :=
        congrArg ((forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ)).obj)
          (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)
      have hEq_chain : (eqToHom (congrArg
          (fun C : ChainComplex (ModuleCat.{0} ℤ) ℕ ↦ C.X 2) hK_eq) ≫
          eqToHom (by
            rw [Functor.mapHomologicalComplex_obj_X, cellularChainComplex_X,
              cellularChainComplexRep_X]
            rfl)) =
          eqToHom hEqX ≫ eqToHom (cellularChainComplex_X CY R 2).symm := by
        simp only [eqToHom_trans]
      have h3 := congrArg (fun m ↦ m.hom zK) hEq_chain
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
      refine h3.trans ?_
      congr 1
      have hmap_eqToHom := eqToHom_map
        (forget₂ (Rep.{0} ℤ (FundamentalGroup Y y₀)) (ModuleCat.{0} ℤ))
        (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)
      exact (congrArg (fun m ↦ m.hom zK) hmap_eqToHom).symm
    let eHomeo : CY ≃ₜ UniversalCover y₀ :=
      (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ (UniversalCover y₀))
    let isoCY : TopCat.of CY ≅ TopCat.of (UniversalCover y₀) :=
      @TopCat.isoOfHomeo (TopCat.of CY) (TopCat.of (UniversalCover y₀)) eHomeo
    have hφY_eq : (SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2 =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoYSk.hom).hom
          (multiDyerSingularClass y₀ e₂' hcycle i) := by
      have h := singularHomologyMap_multiDyerGenLoop y₀ e₂' hcycle i
      have hcomp := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_comp
        (multiDyerAttachingMapLift y₀ e₂' hcycle i) isoYSk.hom)
      have hcomp' := congrArg (fun m ↦ m.hom genS2) hcomp
      exact hcomp'.trans (congrArg _ h)
    have hsing_eq : ((complexBasePair CY).singularHomologyπ R 2).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.inv).hom
          (multiDyerSingularClass y₀ e₂' hcycle i)) =
        ((skeletonBasePair CY 2).singularHomologyMap (skeletonBasePairToComplex CY 2) R 2).hom
          ((cellularCyclesIso CY R 2).hom.hom cY) := by
      have h1 : multiDyerSingularClass y₀ e₂' hcycle i =
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.hom).hom
            ((cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
              (((cellularChainComplex CY R).homologyπ 2).hom cY)) := by
        dsimp only [multiDyerSingularClass]
        have hnat_π := HomologicalComplex.homologyπ_naturality (eqToHom hK_eq ≫ isoF.hom) 2
        have hnat_π' := congrArg (fun m ↦ m.hom cK) hnat_π
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_π'
        have hIso := universalCoverCellularSingularHomologyIso_hom Y y₀ ℤ 2
        have hIso' := congrArg (fun m ↦ m.hom ((K.homologyπ 2).hom cK)) hIso
        refine hIso'.trans ?_
        erw [ModuleCat.comp_apply, ModuleCat.comp_apply]
        exact congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.hom).hom
          (congrArg (cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom hnat_π')
      rw [h1]
      have hcancel_homeo :
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.inv).hom
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map isoCY.hom).hom
              ((cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
                (((cellularChainComplex CY R).homologyπ 2).hom cY))) =
            (cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
              (((cellularChainComplex CY R).homologyπ 2).hom cY) := by
        let w₀ := (cellularSingularHomologyIsoOfCWComplex CY R 2).hom.hom
          (((cellularChainComplex CY R).homologyπ 2).hom cY)
        have hmap := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_comp
          isoCY.hom isoCY.inv).symm.trans
          ((congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map)
            isoCY.hom_inv_id).trans
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_id _))
        have hmap' := congrArg (fun m ↦ m.hom w₀) hmap
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] using hmap'
      rw [hcancel_homeo]
      have hπ := congrArg (fun m ↦ m.hom (((cellularChainComplex CY R).homologyπ 2).hom cY))
        (cellularSingularHomologyIsoOfCWComplex_hom_comp_singularHomologyπ CY R 2)
      have hπ2 := congrArg (fun m ↦ m.hom cY)
        (homologyπ_comp_cellularSingularHomologyIso_hom CY R 2)
      exact hπ.trans hπ2
    have hsk2_pi : ((skeletonBasePair CY 2).singularHomologyπ R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2) =
        (cellularCyclesIso CY R 2).hom.hom cY := by
      have _ : IsIso (skeletonBasePairToComplex CY 2) :=
        isIso_skeletonBasePairToComplex_of_eq CY 2 hCY_sk3
      have _ : IsIso ((skeletonBasePair CY 2).singularHomologyMap
          (skeletonBasePairToComplex CY 2) R 2) := by
        refine ⟨⟨TopPair.singularHomologyMap (inv (skeletonBasePairToComplex CY 2)) R 2, ?_, ?_⟩⟩
        · rw [← TopPair.singularHomologyMap_comp, IsIso.hom_inv_id, TopPair.singularHomologyMap_id]
        · rw [← TopPair.singularHomologyMap_comp, IsIso.inv_hom_id, TopPair.singularHomologyMap_id]
      apply ((ConcreteCategory.isIso_iff_bijective
        ((skeletonBasePair CY 2).singularHomologyMap (skeletonBasePairToComplex CY 2) R 2)).1
        inferInstance).1
      rw [← hsing_eq]
      have hnat := TopPair.singularHomologyπ_naturality (skeletonBasePairToComplex CY 2) (R := R) 2
      have hnat' := congrArg (fun m ↦ m.hom
        ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) hnat
      erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hnat'
      refine hnat'.symm.trans ?_
      congr 1
      rw [hφY_eq]
      have hmap_eq : TopPair.Hom.fst (skeletonBasePairToComplex CY 2) =
          isoYSk.inv ≫ isoCY.inv := by
        refine TopCat.ext fun x ↦ Subtype.ext ?_
        rw [skeletonBasePairToComplex_fst]
        rfl
      rw [hmap_eq]
      have hcomp := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map_comp
        isoYSk.hom (isoYSk.inv ≫ isoCY.inv)).symm.trans
        (congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map)
          (Iso.hom_inv_id_assoc _ _))
      exact congrArg (fun m ↦ m.hom (multiDyerSingularClass y₀ e₂' hcycle i)) hcomp
    have hfactor_π : skeletonPairπ CY R 2 =
        (skeletonBasePair CY 2).singularHomologyπ R 2 ≫
          (skeletonBasePair CY 2).singularHomologyMap
            (skeletonBasePairToSkeletonPair CY 2) R 2 := by
      have h := SSetPair.homologyπ_naturality
        (TopPair.toSSetPair.map (skeletonBasePairToSkeletonPair CY 2)) R 2
      have hid : (TopPair.toSSetPair.map (skeletonBasePairToSkeletonPair CY 2)).right = 𝟙 _ := by
        change TopCat.toSSet.map (TopPair.Hom.fst (skeletonBasePairToSkeletonPair CY 2)) = 𝟙 _
        rw [skeletonBasePairToSkeletonPair_fst]
        exact TopCat.toSSet.map_id (skeletonObj CY (2 + 1))
      rw [hid] at h
      erw [SSet.homologyMap_id, Category.id_comp] at h
      exact h
    have hstepD : (skeletonPairπ CY R 2).hom
          ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2) =
        ((skeletonBasePair CY 2).singularHomologyMap
          (skeletonBasePairToSkeletonPair CY 2) R 2).hom
          (((skeletonBasePair CY 2).singularHomologyπ R 2).hom
            ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) := by
      have h := congrArg
        (fun m ↦ m.hom ((SSet.homologyMap (TopCat.toSSet.map φY) R 2).hom genS2)) hfactor_π
      erw [ModuleCat.comp_apply] at h
      exact h
    rw [hstepD, hsk2_pi]
    have h2 : ((cellularChainComplex CY R).iCycles 2).hom cY =
        (eqToHom (cellularChainComplex_X CY R 2).symm).hom
          (((skeletonBasePair CY 2).singularHomologyMap
            (skeletonBasePairToSkeletonPair CY 2) R 2).hom
            ((cellularCyclesIso CY R 2).hom.hom cY)) := by
      have hcomp := (Iso.hom_inv_id_assoc (cellularCyclesIso CY R 2)
        ((cellularChainComplex CY R).iCycles 2)).symm.trans
        (congrArg ((cellularCyclesIso CY R 2).hom ≫ ·)
          (cellularCyclesIso_inv_comp_iCycles CY R 2))
      have hc := congrArg (fun m ↦ m.hom cY) hcomp
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hc
    have h3 := congrArg (eqToHom (cellularChainComplex_X CY R 2)).hom (h2.symm.trans hiCycles_cY)
    have hcancel : ∀ v : (cellularChainGroup CY R 2 : ModuleCat.{0} ℤ),
        (eqToHom (cellularChainComplex_X CY R 2)).hom
          ((eqToHom (cellularChainComplex_X CY R 2).symm).hom v) = v := fun v ↦ by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans, eqToHom_refl,
        ModuleCat.hom_id, LinearMap.id_apply]
    rw [hcancel, hcancel] at h3
    exact h3
  choose cTilde3 hcTilde3_fst hcTilde3_d using hcellLift
  -- Assemble `iso₃ : Rep.free ℤ (π₁ Y) ι ≅ Res(ψ)(C₃(X̃))`.
  let s₃ : cell (univ : Set X) 3 → cell CX 3 := fun j ↦ cTilde3 (e3 j)
  have hs₃ : ∀ j : cell (univ : Set X) 3,
      (cellPreimageEquiv (univ : Set X) hGX.isCoveringMap 3 (s₃ j)).1 = j := fun j ↦ by
    dsimp only [s₃]
    rw [hcTilde3_fst, Equiv.symm_apply_apply]
  let isoFreeX3 : Rep.of (cellularChainRepresentation (univ : Set X) hGX ℤ 3) ≅
      Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3) :=
    cellularChainRepIsoFree (univ : Set X) hGX ℤ s₃ hs₃
  let mapFree : Rep.free ℤ (FundamentalGroup Y y₀) ι ⟶
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)) :=
    Rep.freeLift (k := ℤ) (G := FundamentalGroup Y y₀)
      (A := (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)))
      (fun i : ι ↦
        Finsupp.single (e3.symm i) (MonoidAlgebra.single (1 : FundamentalGroup X x₀) (1 : ℤ)))
  let invFree :
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        (Rep.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)) ⟶
      Rep.free ℤ (FundamentalGroup Y y₀) ι :=
    Rep.ofHom
      { toLinearMap :=
          Finsupp.lsum ℤ fun j : cell (univ : Set X) 3 ↦
            (Finsupp.lsingle (e3 j)).comp
              (MonoidAlgebra.mapDomainAlgHom ℤ ℤ ψ.symm).toLinearMap
        isIntertwining' g := by
          apply Finsupp.lhom_ext'
          intro j
          apply MonoidAlgebra.lhom_ext'
          intro h
          apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Finsupp.lsingle_apply,
            MonoidHom.comp_apply, Finsupp.lsum_single, AlgHom.toLinearMap_apply,
            MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
          change ((Finsupp.lsum ℤ fun j' : cell (univ : Set X) 3 ↦
              (Finsupp.lsingle (e3 j')).comp
                (MonoidAlgebra.mapDomainAlgHom ℤ ℤ ψ.symm).toLinearMap)
            (Representation.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3) (ψ g)
              (Finsupp.single j (MonoidAlgebra.single h 1)))) =
            Representation.free ℤ (FundamentalGroup Y y₀) ι g
              (Finsupp.single (e3 j) (MonoidAlgebra.single (ψ.symm h) 1))
          rw [Representation.free_single_single, Representation.free_single_single]
          simp [map_mul, MulEquiv.symm_apply_apply] }
  have hmap_inv_free : mapFree ≫ invFree = 𝟙 _ := by
    apply Rep.free_ext
    intro i
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id]
    have hunit : mapFree.hom (Finsupp.single i (MonoidAlgebra.single 1 1)) =
        Finsupp.single (e3.symm i) (MonoidAlgebra.single 1 1) := by
      simp [mapFree, Rep.freeLift, Representation.freeLift_single_single]
    rw [hunit]
    simp [invFree]
  have hinv_map_free : invFree ≫ mapFree = 𝟙 _ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    apply Finsupp.lhom_ext'
    intro j
    apply MonoidAlgebra.lhom_ext'
    intro h
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Finsupp.lsingle_apply,
      Rep.hom_comp, Rep.hom_id]
    change mapFree.hom (invFree.hom (Finsupp.single j (MonoidAlgebra.single h 1))) =
      Finsupp.single j (MonoidAlgebra.single h 1)
    have hinv_eval : invFree.hom (Finsupp.single j (MonoidAlgebra.single h 1)) =
        Finsupp.single (e3 j) (MonoidAlgebra.single (ψ.symm h) 1) := by
      simp [invFree]
    rw [hinv_eval]
    have hsmul : (Finsupp.single (e3 j) (MonoidAlgebra.single (ψ.symm h) (1 : ℤ)) :
        Rep.free ℤ (FundamentalGroup Y y₀) ι) =
        (Rep.free ℤ (FundamentalGroup Y y₀) ι).ρ (ψ.symm h)
          (Finsupp.single (e3 j) (MonoidAlgebra.single 1 1)) := by
      change Finsupp.single (e3 j) (MonoidAlgebra.single (ψ.symm h) 1) =
        Representation.free ℤ (FundamentalGroup Y y₀) ι (ψ.symm h)
          (Finsupp.single (e3 j) (MonoidAlgebra.single 1 1))
      rw [Representation.free_single_single, mul_one]
    rw [hsmul, Rep.hom_comm_apply]
    have hunit : mapFree.hom (Finsupp.single (e3 j) (MonoidAlgebra.single 1 1)) =
        Finsupp.single (e3.symm (e3 j)) (MonoidAlgebra.single 1 1) := by
      simp [mapFree, Rep.freeLift, Representation.freeLift_single_single]
    rw [hunit, Equiv.symm_apply_apply]
    change Representation.free ℤ (FundamentalGroup X x₀) (cell (univ : Set X) 3)
        (ψ (ψ.symm h)) (Finsupp.single j (MonoidAlgebra.single 1 1)) =
      Finsupp.single j (MonoidAlgebra.single h 1)
    rw [MulEquiv.apply_symm_apply, Representation.free_single_single, mul_one]
  let iso₃ : Rep.free ℤ (FundamentalGroup Y y₀) ι ≅
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).obj
        ((universalCoverCellularChainComplexRep X x₀ ℤ).X 3) :=
    ⟨mapFree, invFree, hmap_inv_free, hinv_map_free⟩ ≪≫
      (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).mapIso
        (isoFreeX3.symm ≪≫ eqToIso (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm)
  have hcomm_d₃ :
      iso₃.hom ≫
        (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
          ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) =
        e₂' ≫ f₂ := by
    apply Rep.free_ext
    intro i
    simp only [iso₃, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      eqToIso.hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.resMap_hom_apply]
    have hunit : mapFree.hom (Finsupp.single i (MonoidAlgebra.single 1 1)) =
        Finsupp.single (e3.symm i) (MonoidAlgebra.single 1 1) := by
      simp [mapFree, Rep.freeLift, Representation.freeLift_single_single]
    rw [hunit]
    have hres_eval : (Rep.resMap (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)
          (isoFreeX3.inv ≫ eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm)).hom
          (Finsupp.single (e3.symm i) (MonoidAlgebra.single 1 1)) =
        (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm).hom
          (cellularChainBasis CX ℤ 3 (cTilde3 i)) := by
      let _ := cellPreimageMulAction (univ : Set X) hGX 3
      have hs₃_eq : s₃ (e3.symm i) = cTilde3 i := by simp [s₃]
      rw [Rep.resMap_hom_apply, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
        cellularChainRepIsoFree_inv_hom_single (univ : Set X) hGX ℤ s₃ hs₃ (e3.symm i) 1, one_smul,
        hs₃_eq]
    rw [hres_eval, universalCoverCellularChainComplexRep_d]
    simp only [f₂, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    have hcancelX : (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3)).hom
        ((eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm).hom
          (cellularChainBasis CX ℤ 3 (cTilde3 i))) = cellularChainBasis CX ℤ 3 (cTilde3 i) := by
      rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, eqToHom_trans,
        eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply]
    rw [hcancelX]
    refine congrArg (eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 2).symm).hom ?_
    change (cellularDifferentialRep (univ : Set X) hGX ℤ 2).hom.toLinearMap
        (cellularChainBasis CX ℤ 3 (cTilde3 i)) =
      (cellularChainGroupMap CY CX hf_cell (ModuleCat.of ℤ ℤ) 2).hom
        ((eqToHom (universalCoverCellularChainComplexRep_X Y y₀ ℤ 2)).hom
          (multiDyerCycleElement y₀ e₂' i))
    rw [cellularDifferentialRep_hom_toLinearMap]
    exact hcTilde3_d i
  have hsplit_res : IsSplitMono
      ((Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
        ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2)) := by
    have heq : (Rep.resFunctor (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀)).map
          ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) =
        iso₃.inv ≫ e₂' ≫ f₂ := by
      rw [← hcomm_d₃, Iso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  obtain ⟨⟨rRes, hrRes⟩⟩ := hsplit_res
  let r : (universalCoverCellularChainComplexRep X x₀ ℤ).X 2 ⟶
      (universalCoverCellularChainComplexRep X x₀ ℤ).X 3 :=
    Rep.liftHomOfSurj (ψ : FundamentalGroup Y y₀ →* FundamentalGroup X x₀) ψ.surjective rRes
  refine ⟨⟨⟨r, ?_⟩⟩⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
  exact congrArg (fun m ↦ m.hom v) hrRes

end MultiDyerConstruction

section SplitTwoCycles

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CWComplex (@univ Y)]
  [RelCWComplex.Finite (@univ Y)] [PathConnectedSpace Y] (y₀ : Y) {ι : Type}

/-- The $\mathbb{Z}[\pi_1(Y, y_0)]$-equivariant morphism
`Rep.free ℤ (FundamentalGroup Y y₀) ι ⟶ C₂(Ỹ; ℤ)` sending the $i$-th basis generator to `z i`. -/
def multiDyerFreeHom (z : ι → (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) :
    Rep.free ℤ (FundamentalGroup Y y₀) ι ⟶
      (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 :=
  Rep.freeLift (k := ℤ) (G := FundamentalGroup Y y₀)
    (A := (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) z

/-- Defining equation of `TauCeti.multiDyerFreeHom`. -/
theorem multiDyerFreeHom_def (z : ι → (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) :
    multiDyerFreeHom y₀ z =
      Rep.freeLift (k := ℤ) (G := FundamentalGroup Y y₀)
        (A := (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) z := by
  unfold multiDyerFreeHom
  rfl

@[simp]
theorem multiDyerFreeHom_apply_single
    (z : ι → (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2) (i : ι) :
    (multiDyerFreeHom y₀ z).hom (Finsupp.single i (MonoidAlgebra.single 1 1)) = z i := by
  change ((universalCoverCellularChainComplexRep Y y₀ ℤ).X 2).ρ.freeLift z
      (Finsupp.single i (MonoidAlgebra.single 1 1)) = z i
  rw [Representation.freeLift_single_single, map_one, one_apply_eq_self]
  exact @one_smul ℤ _ _ DistribMulAction.toMulAction (z i)

/-- If each `z i` is a cellular $2$-cycle ($\partial_2(z_i) = 0$), then `multiDyerFreeHom y₀ z`
composes with $\partial_2$ to zero. -/
theorem multiDyerFreeHom_comp_d_eq_zero
    {z : ι → (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2}
    (hz : ∀ i, ((universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1).hom (z i) = 0) :
    multiDyerFreeHom y₀ z ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0 := by
  apply Rep.free_ext
  intro i
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    multiDyerFreeHom_apply_single, hz i]
  simp

/-- If `z : ι → C₂(Ỹ; ℤ)` admits a $\mathbb{Z}[\pi_1(Y, y_0)]$-linear retraction
$s : C_2(\widetilde Y; \mathbb{Z}) \to \mathbb{Z}[\pi_1(Y, y_0)]^{\oplus \iota}$ sending `z i` to
the $i$-th basis vector, then `multiDyerFreeHom y₀ z` is a split monomorphism. -/
theorem isSplitMono_multiDyerFreeHom
    {z : ι → (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2}
    {s : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 ⟶
      Rep.free ℤ (FundamentalGroup Y y₀) ι}
    (hs : ∀ i, s.hom (z i) = Finsupp.single i (MonoidAlgebra.single 1 1)) :
    IsSplitMono (multiDyerFreeHom y₀ z) := by
  refine ⟨⟨⟨s, ?_⟩⟩⟩
  apply Rep.free_ext
  intro i
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    multiDyerFreeHom_apply_single, hs i]
  rfl

/-- **Simultaneous $3$-cell attachment from a split family of cellular $2$-cycles**: given a finite
path-connected Hausdorff $2$-complex `Y` with basepoint `y₀`, a finite index type `ι`, a family of
cellular $2$-cycles $z_i \in C_2(\widetilde Y; \mathbb{Z})$ with $\partial_2(z_i) = 0$, and an
equivariant splitting
$s : C_2(\widetilde Y; \mathbb{Z}) \to \mathbb{Z}[\pi_1(Y, y_0)]^{\oplus \iota}$ mapping each
$z_i$ to the $i$-th basis generator, there exists a finite path-connected Hausdorff D2 $3$-complex
`X` with basepoint `x₀` such that $\pi_1(X, x_0) \simeq^* \pi_1(Y, y_0)$,
$\chi(X) = \chi(Y) - |\iota|$, `X` has the same number of $m$-cells as `Y` for $m < 3$, and `X` has
`Nat.card ι` $3$-cells. -/
theorem exists_multiDyerThreeComplex_of_splitTwoCycles [_root_.Finite ι]
    (hdimY : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Y) n))
    (z : ι → (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2)
    (hz : ∀ i, ((universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1).hom (z i) = 0)
    (s : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 ⟶
      Rep.free ℤ (FundamentalGroup Y y₀) ι)
    (hs : ∀ i, s.hom (z i) = Finsupp.single i (MonoidAlgebra.single 1 1)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (@univ X))
      (_ : RelCWComplex.Finite (@univ X)) (_ : PathConnectedSpace X) (x₀ : X),
      (∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)) ∧
      (∀ ⦃m : ℕ⦄, m < 3 → Nat.card (cell (univ : Set X) m) = Nat.card (cell (univ : Set Y) m)) ∧
      Nat.card (cell (univ : Set X) 3) = Nat.card ι ∧
      IsD2Complex X ∧
      Nonempty (FundamentalGroup X x₀ ≃* FundamentalGroup Y y₀) ∧
      cwEulerChar (univ : Set X) = cwEulerChar (univ : Set Y) - (Nat.card ι : ℤ) := by
  let e₂' := multiDyerFreeHom y₀ z
  have hcycle : e₂' ≫ (universalCoverCellularChainComplexRep Y y₀ ℤ).d 2 1 = 0 :=
    multiDyerFreeHom_comp_d_eq_zero y₀ hz
  have hsplit : IsSplitMono e₂' := isSplitMono_multiDyerFreeHom y₀ hs
  let _ := cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle
  exact ⟨multiDyerThreeComplex y₀ e₂' hcycle, inferInstance, inferInstance,
    cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle,
    finite_cwComplexMultiDyerThreeComplex y₀ hdimY e₂' hcycle,
    pathConnectedSpace_multiDyerThreeComplex y₀ e₂' hcycle,
    multiDyerIncl y₀ e₂' hcycle y₀,
    isEmpty_cell_multiDyerThreeComplex_of_four_le y₀ hdimY e₂' hcycle,
    fun _ hm ↦ card_cell_multiDyerThreeComplex_of_lt_three y₀ hdimY e₂' hcycle hm,
    card_cell_multiDyerThreeComplex_three y₀ hdimY e₂' hcycle,
    isD2Complex_multiDyerThreeComplex y₀ hdimY e₂' hcycle hsplit,
    ⟨multiDyerFundamentalGroupMulEquiv y₀ e₂' hcycle⟩,
    cwEulerChar_multiDyerThreeComplex y₀ hdimY e₂' hcycle⟩

end SplitTwoCycles

section Witness

/-- Concrete `[Nontrivial]` witness for
`AlgebraicTopology.exists_multiDyerThreeComplex_of_splitTwoCycles`: attaching an empty family
(`ι = PEmpty`) of $3$-cells to the $1$-sphere $S^1$ (realized as the presentation complex of
$\langle a \mid \emptyset \rangle$) yields a nontrivial finite path-connected D2 complex with $0$
$3$-cells and Euler characteristic $0$. -/
theorem exists_nontrivial_multiDyerThreeComplex_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (@univ X))
      (_ : RelCWComplex.Finite (@univ X)) (_ : PathConnectedSpace X),
      Nontrivial X ∧ IsD2Complex X ∧ Nat.card (cell (univ : Set X) 3) = 0 := by
  let R : Set (FreeGroup PUnit.{1}) := ∅
  let Y : Type := PresentationComplex R
  let y₀ : Y := PresentationComplex.basepoint R
  have _ : RelCWComplex.FiniteType (univ : Set Y) := by
    refine ⟨fun n ↦ ?_⟩
    match n with
    | 0 => exact inferInstance
    | 1 => exact Finite.of_equiv PUnit (PresentationComplex.cellOneEquiv R).symm
    | 2 => exact Finite.of_equiv R (PresentationComplex.cellTwoEquiv R).symm
    | n + 3 =>
      have _ := PresentationComplex.isEmpty_cell R (n := n + 3) (by omega)
      exact inferInstance
  have _ : RelCWComplex.Finite (univ : Set Y) :=
    RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set Y)
  have hdimY : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set Y) n) :=
    fun _ hn ↦ PresentationComplex.isEmpty_cell R hn
  let z : PEmpty → (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 := PEmpty.elim
  let s : (universalCoverCellularChainComplexRep Y y₀ ℤ).X 2 ⟶
      Rep.free ℤ (FundamentalGroup Y y₀) PEmpty := 0
  obtain ⟨X, hT, hT2, hCW, hFin, hPC, x₀, _, _, hcard3, hD2, ⟨hpi1⟩, _⟩ :=
    exists_multiDyerThreeComplex_of_splitTwoCycles y₀ hdimY z (fun i ↦ i.elim) s (fun i ↦ i.elim)
  have hnt : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have _ : Subsingleton (FundamentalGroup X x₀) := inferInstance
    have hsubG : Subsingleton (PresentedGroup R) :=
      (hpi1.trans (PresentationComplex.fundamentalGroupMulEquiv R)).symm.toEquiv.subsingleton
    have h1 : (PresentedGroup.of PUnit.unit : PresentedGroup R) = 1 :=
      hsubG.elim _ _
    have hne : (PresentedGroup.of PUnit.unit : PresentedGroup R) ≠ 1 := by
      intro heq
      let f : PresentedGroup R →* Multiplicative ℤ :=
        PresentedGroup.toGroup (f := fun _ : PUnit.{1} ↦ Multiplicative.ofAdd (1 : ℤ))
          (fun _ hr ↦ False.elim hr)
      have hlift : f (PresentedGroup.of PUnit.unit) = f 1 := congrArg f heq
      rw [map_one] at hlift
      simp [f] at hlift
    exact hne h1
  exact ⟨X, hT, hT2, hCW, hFin, hPC, hnt, hD2, by simpa using hcard3⟩

end Witness

end AlgebraicTopology

end
