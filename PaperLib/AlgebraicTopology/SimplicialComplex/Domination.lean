module

public import PaperLib.AlgebraicTopology.SimplicialComplex.StrongCollapse
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.AlgebraicTopology.Sphere.UnreducedSuspension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex
public import TauCeti.Topology.WedgeSum

import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.NDRPair
import TauCeti.Topology.Homotopy.Extension.Pushout

/-!
# Simplicial Vertex Domination, Link–Deletion Wedge Decompositions, and Exhaustion Contractibility

This module develops combinatorial vertex domination, closed-neighborhood domination criteria for
flag complexes, single-vertex and batch vertex-restriction homotopy equivalences without ambient
finiteness assumptions, the link–deletion wedge/suspension decomposition and contractible-link
vertex removal theorem on weak realizations, and contractibility of infinite simplicial complexes
from finite-subset exhaustion via CW Whitehead theory.

## Main declarations
- `PreAbstractSimplicialComplex.IsDominatedBy.collapsesTo_deletion`,
  `AbstractSimplicialComplex.IsDominatedBy`, `AbstractSimplicialComplex.closedNeighborhood`,
  `AbstractSimplicialComplex.IsFlag.isDominatedBy_of_closedNeighborhood_subset`.
- `AbstractSimplicialComplex.IsDominatedBy.homotopyEquivRestrictCompl`,
  `AbstractSimplicialComplex.nonempty_homotopyEquiv_restrict_of_dominated`,
  `AbstractSimplicialComplex.IsFlag.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset`.
- `AbstractSimplicialComplex.binaryWedgeFamily`, `AbstractSimplicialComplex.binaryWedgeTopology`,
  `AbstractSimplicialComplex.binaryWedgeBase`, `AbstractSimplicialComplex.BinaryWedgeSum`,
  `AbstractSimplicialComplex.linkToRestrictCompl`,
  `AbstractSimplicialComplex.nonempty_homotopyEquiv_wedge_of_link_homotopic_const`,
  `AbstractSimplicialComplex.exists_homotopyEquiv_wedge_of_link_nullhomotopic`,
  `AbstractSimplicialComplex.nonempty_homotopyEquiv_restrict_compl_of_contractible_link`,
  `AbstractSimplicialComplex.IsFlag.linkRealizationHomeomorphRestrictNeighborSet`,
  `AbstractSimplicialComplex.IsFlag.nonempty_homotopyEquiv_restrict_compl_of_contractible`,
  `AbstractSimplicialComplex.IsFlag.nonempty_homotopyEquiv_restrict_diff_singleton_of_contractible`.
- `AbstractSimplicialComplex.cwType_realization`,
  `AbstractSimplicialComplex.contractibleSpace_realization_of_forall_isConnBelow`,
  `AbstractSimplicialComplex.contractibleSpace_realization_of_forall_finset_subset_contractible`.
- `AbstractSimplicialComplex.dominationPathGraphThree`,
  `SimpleGraph.not_isDominatedBy_cliqueComplex_cycleGraph_four`.

## References

* Raju Kumar Gupta, Sourav Sarkar, Samir Shukla, *On the Vietoris-Rips Complexes of Integer
  Lattices*, arXiv:2511.04238 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology TauCeti TauCeti.SetLike ContinuousMap
open scoped Topology.Homotopy

universe u

/-! ### 1. Simplicial Domination and Closed Neighborhoods -/

namespace PreAbstractSimplicialComplex
section Domination
variable {ι : Type*}

/-- When finitely many faces of `K` contain `a`, domination of `a` by `b` induces a finite
simplicial collapse `CollapsesTo K (deletion K {a})`. -/
theorem IsDominatedBy.collapsesTo_deletion [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {a b : ι} (h : PaperLib.PreAbstractSimplicialComplex.IsDominatedBy K a b)
    (hfin : {σ : Finset ι | σ ∈ K ∧ a ∈ σ}.Finite) :
    CollapsesTo K (deletion K {a}) :=
  collapsesTo_deletion_vertex_of_dominated h.ne hfin fun _ hσ ha ↦ h.insert_mem hσ ha

end Domination
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section DominationAndClosedNeighborhood
variable {ι : Type*}

/-- Vertex `a` is dominated by vertex `b` in an abstract simplicial complex `K` if `a ≠ b` and
every face `σ ∈ K` containing `a` admits a face `τ ∈ K` with underlying vertex set
`insert b (σ : Set ι)`. -/
@[expose] def IsDominatedBy (K : AbstractSimplicialComplex ι) (a b : ι) : Prop :=
  a ≠ b ∧ ∀ σ ∈ K, a ∈ σ → ∃ τ ∈ K, (τ : Set ι) = insert b (σ : Set ι)

/-- Definitional equation for `AbstractSimplicialComplex.IsDominatedBy`. -/
lemma isDominatedBy_def (K : AbstractSimplicialComplex ι) (a b : ι) :
    K.IsDominatedBy a b =
      (a ≠ b ∧ ∀ σ ∈ K, a ∈ σ → ∃ τ ∈ K, (τ : Set ι) = insert b (σ : Set ι)) := rfl

/-- Unfolding characterization of `AbstractSimplicialComplex.IsDominatedBy`. -/
lemma isDominatedBy_iff {K : AbstractSimplicialComplex ι} {a b : ι} :
    K.IsDominatedBy a b ↔
      a ≠ b ∧ ∀ σ ∈ K, a ∈ σ → ∃ τ ∈ K, (τ : Set ι) = insert b (σ : Set ι) := Iff.rfl

/-- Over `[DecidableEq ι]`, `PaperLib.PreAbstractSimplicialComplex.IsDominatedBy` on
`K.toPreAbstractSimplicialComplex` coincides with `K.IsDominatedBy a b`. -/
@[grind =] lemma toPreAbstractSimplicialComplex_isDominatedBy_iff [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {a b : ι} :
    PaperLib.PreAbstractSimplicialComplex.IsDominatedBy K.toPreAbstractSimplicialComplex a b ↔
      K.IsDominatedBy a b := by
  rw [PaperLib.PreAbstractSimplicialComplex.isDominatedBy_iff, isDominatedBy_iff]
  refine ⟨fun ⟨_, hba, h⟩ ↦ ⟨hba.symm, fun σ hσ ha ↦
      ⟨insert b σ, h hσ ha, Finset.coe_insert b σ⟩⟩,
    fun ⟨hab, h⟩ ↦ ⟨PreAbstractSimplicialComplex.mem_vertices.mp (K.singleton_mem a), hab.symm,
      fun σ hσ ha ↦ ?_⟩⟩
  obtain ⟨τ, hτ, hset⟩ := h σ hσ ha
  rwa [← Finset.coe_inj.mp (hset.trans (Finset.coe_insert b σ).symm)]

/-- Over `[DecidableEq ι]`, `K.IsDominatedBy a b` holds iff `a ≠ b` and `insert b σ ∈ K` for every
`σ ∈ K` with `a ∈ σ`. -/
@[simp, grind =] theorem isDominatedBy_iff_insert [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {a b : ι} :
    K.IsDominatedBy a b ↔ a ≠ b ∧ ∀ σ ∈ K, a ∈ σ → insert b σ ∈ K := by
  rw [← toPreAbstractSimplicialComplex_isDominatedBy_iff,
    PaperLib.PreAbstractSimplicialComplex.isDominatedBy_iff, ne_comm]
  exact ⟨fun ⟨_, hab, h⟩ ↦ ⟨hab, fun _ hσ ha ↦ h hσ ha⟩,
    fun ⟨hab, h⟩ ↦ ⟨PreAbstractSimplicialComplex.mem_vertices.mp (K.singleton_mem a), hab,
      fun _ hσ ha ↦ h _ hσ ha⟩⟩

/-- A dominated vertex is distinct from its dominating vertex. -/
theorem IsDominatedBy.ne {K : AbstractSimplicialComplex ι} {a b : ι} (h : K.IsDominatedBy a b) :
    a ≠ b := h.1

/-- Adjoining a dominating vertex `b` to any face of `K` containing `a` yields a face of `K`. -/
theorem IsDominatedBy.insert_mem [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b : ι}
    (h : K.IsDominatedBy a b) {σ : Finset ι} (hσ : σ ∈ K) (ha : a ∈ σ) :
    insert b σ ∈ K := (isDominatedBy_iff_insert.mp h).2 σ hσ ha

/-- If `a` is dominated by `b` in `K`, then `a` and `b` are adjacent in `K.oneSkeleton`. -/
theorem IsDominatedBy.adj_oneSkeleton {K : AbstractSimplicialComplex ι} {a b : ι}
    (h : K.IsDominatedBy a b) : K.oneSkeleton.Adj a b := by
  classical
  refine oneSkeleton_adj.mpr ⟨h.ne, ?_⟩
  simpa only [Finset.pair_comm] using
    h.insert_mem (K.singleton_mem a) (Finset.mem_singleton_self a)

/-- When finitely many faces of `K` contain `a`, domination of `a` by `b` induces a finite
simplicial collapse `CollapsesTo K.toPreAbstractSimplicialComplex (deletion ... {a})`. -/
theorem IsDominatedBy.collapsesTo_deletion {K : AbstractSimplicialComplex ι}
    {a b : ι} (h : K.IsDominatedBy a b) (hfin : {σ : Finset ι | σ ∈ K ∧ a ∈ σ}.Finite) :
    PreAbstractSimplicialComplex.CollapsesTo K.toPreAbstractSimplicialComplex
      (PreAbstractSimplicialComplex.deletion K.toPreAbstractSimplicialComplex {a}) := by
  classical
  exact PreAbstractSimplicialComplex.IsDominatedBy.collapsesTo_deletion
    (toPreAbstractSimplicialComplex_isDominatedBy_iff.mpr h) hfin

/-- The closed neighborhood `N[v, K]` of a vertex `v` in `K`, consisting of `v` together with all
vertices adjacent to `v` in `K.oneSkeleton`. -/
@[expose] def closedNeighborhood (K : AbstractSimplicialComplex ι) (v : ι) : Set ι :=
  insert v (K.oneSkeleton.neighborSet v)

/-- Definitional equation for `AbstractSimplicialComplex.closedNeighborhood`. -/
lemma closedNeighborhood_def (K : AbstractSimplicialComplex ι) (v : ι) :
    K.closedNeighborhood v = insert v (K.oneSkeleton.neighborSet v) := rfl

/-- Membership characterization for `K.closedNeighborhood v`. -/
@[simp, grind =] theorem mem_closedNeighborhood_iff {K : AbstractSimplicialComplex ι} {v u : ι} :
    u ∈ K.closedNeighborhood v ↔ u = v ∨ K.oneSkeleton.Adj v u := by
  rw [closedNeighborhood_def, Set.mem_insert_iff, SimpleGraph.mem_neighborSet]

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborhood (K : AbstractSimplicialComplex ι) (v : ι) :
    v ∈ K.closedNeighborhood v := mem_closedNeighborhood_iff.mpr (Or.inl rfl)

/-- Symmetry of closed-neighborhood membership. -/
theorem closedNeighborhood_symm {K : AbstractSimplicialComplex ι} {u v : ι} :
    u ∈ K.closedNeighborhood v ↔ v ∈ K.closedNeighborhood u := by
  rw [mem_closedNeighborhood_iff, mem_closedNeighborhood_iff, eq_comm]
  exact or_congr_right (K.oneSkeleton.adj_comm v u)

/-- If `a` is dominated by `b` in `K`, then `K.closedNeighborhood a ⊆ K.closedNeighborhood b`. -/
theorem IsDominatedBy.closedNeighborhood_subset {K : AbstractSimplicialComplex ι} {a b : ι}
    (h : K.IsDominatedBy a b) : K.closedNeighborhood a ⊆ K.closedNeighborhood b := by
  classical
  intro u hu; rw [mem_closedNeighborhood_iff] at hu ⊢; rcases hu with rfl | hadj
  · exact Or.inr h.adj_oneSkeleton.symm
  · by_cases hub : u = b
    · exact Or.inl hub
    · have hbau := h.insert_mem (oneSkeleton_adj.mp hadj).2 (Finset.mem_insert_self a {u})
      exact Or.inr (oneSkeleton_adj.mpr ⟨Ne.symm hub, (K.isRelLowerSet_faces hbau).2
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self b _,
          Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))⟩)
        (Finset.insert_nonempty b {u})⟩)

/-- **Flag closed-neighborhood domination criterion**: if `K` is a flag complex, `a ≠ b`, and
`K.closedNeighborhood a ⊆ K.closedNeighborhood b`, then `K.IsDominatedBy a b`. -/
theorem IsFlag.isDominatedBy_of_closedNeighborhood_subset {K : AbstractSimplicialComplex ι}
    (hflag : K.IsFlag) {a b : ι} (hab : a ≠ b)
    (hsub : K.closedNeighborhood a ⊆ K.closedNeighborhood b) : K.IsDominatedBy a b := by
  classical
  refine isDominatedBy_iff_insert.mpr ⟨hab, fun σ hσ haσ ↦ ?_⟩
  refine isFlag_mem_of_clique hflag (Finset.insert_nonempty b σ) fun x hx y hy hne ↦ ?_
  have hb_adj : ∀ z ∈ σ, b ≠ z → K.oneSkeleton.Adj b z := fun z hz hbz ↦
    (mem_closedNeighborhood_iff.mp (hsub (mem_closedNeighborhood_iff.mpr <|
      if hza : z = a then Or.inl hza
      else Or.inr (oneSkeleton_adj_of_mem hσ haσ hz (Ne.symm hza))))).resolve_left (Ne.symm hbz)
  rcases Finset.mem_insert.mp hx with rfl | hxσ <;> rcases Finset.mem_insert.mp hy with rfl | hyσ
  · exact (hne rfl).elim
  · exact hb_adj y hyσ hne
  · exact (hb_adj x hxσ hne.symm).symm
  · exact oneSkeleton_adj_of_mem hσ hxσ hyσ hne

/-- In a flag complex `K`, `K.IsDominatedBy a b` holds iff `a ≠ b` and
`K.closedNeighborhood a ⊆ K.closedNeighborhood b`. -/
@[grind =] theorem IsFlag.isDominatedBy_iff_closedNeighborhood_subset
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) {a b : ι} :
    K.IsDominatedBy a b ↔ a ≠ b ∧ K.closedNeighborhood a ⊆ K.closedNeighborhood b :=
  ⟨fun h ↦ ⟨h.ne, h.closedNeighborhood_subset⟩,
    fun ⟨hab, hsub⟩ ↦ hflag.isDominatedBy_of_closedNeighborhood_subset hab hsub⟩

/-- The `1`-skeleton of `K.restrict S` coincides with `K.oneSkeleton.induce S`. -/
@[simp] theorem oneSkeleton_restrict (K : AbstractSimplicialComplex ι) (S : Set ι) :
    (K.restrict S).oneSkeleton = K.oneSkeleton.induce S := by
  classical
  ext u v; rw [oneSkeleton_adj, SimpleGraph.induce_adj, oneSkeleton_adj, mem_restrict_iff,
    Finset.image_insert, Finset.image_singleton]
  exact ⟨fun ⟨hne, hmem⟩ ↦ ⟨fun hEq ↦ hne (Subtype.ext hEq), hmem⟩,
    fun ⟨hne, hmem⟩ ↦ ⟨fun hEq ↦ hne (congrArg Subtype.val hEq), hmem⟩⟩

/-- Every vertex restriction `K.restrict S` of a flag complex `K` is again a flag complex. -/
theorem IsFlag.restrict {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) (S : Set ι) :
    (K.restrict S).IsFlag := by
  rw [← flagClosure_eq_self_iff.mpr hflag, flagClosure_def, SimpleGraph.restrict_cliqueComplex]
  exact SimpleGraph.isFlag_cliqueComplex _

end DominationAndClosedNeighborhood

/-! ### 2. Single-Vertex and Batch-Restriction Homotopy Equivalences under Domination -/

section DominationHomotopy
variable {ι : Type*}

attribute [local instance] Classical.decEq

private def dominatedRetractionSimplicialMap {K : AbstractSimplicialComplex ι} {a b : ι}
    (h : K.IsDominatedBy a b) : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex
      (K.restrict ({a}ᶜ : Set ι)).toPreAbstractSimplicialComplex where
  toFun x := if hx : x = a then ⟨b, Set.mem_compl_singleton_iff.mpr h.ne.symm⟩ else
    ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩
  map_face' σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff]
    rw [mem_toPreAbstractSimplicialComplex] at hσ
    have hne := ((K.isRelLowerSet_faces hσ).1.image (fun x ↦
      if hx : x = a then (⟨b, Set.mem_compl_singleton_iff.mpr h.ne.symm⟩ : ({a}ᶜ : Set ι)) else
        ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩)).image Subtype.val
    by_cases ha : a ∈ σ
    · refine (K.isRelLowerSet_faces (h.insert_mem hσ ha)).2 (fun y hy ↦ ?_) hne
      obtain ⟨_, hu, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      by_cases hxa : x = a <;> simp [hxa, hx]
    · refine (K.isRelLowerSet_faces hσ).2 (fun y hy ↦ ?_) hne
      obtain ⟨_, hu, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      simpa [show x ≠ a from fun h' ↦ ha (h' ▸ hx)] using hx

private lemma dominatedRetraction_comp_restrictInclusion {K : AbstractSimplicialComplex ι}
    {a b : ι} (h : K.IsDominatedBy a b) :
    (dominatedRetractionSimplicialMap h).comp (K.restrictInclusion ({a}ᶜ : Set ι)) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (K.restrict ({a}ᶜ : Set ι)).toPreAbstractSimplicialComplex := by
  apply DFunLike.ext; intro y
  rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply, coe_restrictInclusion]
  exact dite_eq_right (Set.mem_compl_singleton_iff.mp y.property)

private lemma areContiguous_restrictInclusion_comp_dominatedRetraction
    {K : AbstractSimplicialComplex ι} {a b : ι} (h : K.IsDominatedBy a b) :
    PreAbstractSimplicialComplex.AreContiguous
      ((K.restrictInclusion ({a}ᶜ : Set ι)).comp (dominatedRetractionSimplicialMap h))
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) := by
  intro σ hσ; rw [mem_toPreAbstractSimplicialComplex] at hσ ⊢
  have hne : (σ.image ((K.restrictInclusion ({a}ᶜ : Set ι)).comp
      (dominatedRetractionSimplicialMap h)) ∪ σ.image
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)).Nonempty :=
    ((K.isRelLowerSet_faces hσ).1.image _).mono Finset.subset_union_left
  by_cases ha : a ∈ σ
  · refine (K.isRelLowerSet_faces (h.insert_mem hσ ha)).2 (fun y hy ↦ ?_) hne
    rcases Finset.mem_union.mp hy with hyL | hyR
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyL
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, coe_restrictInclusion]
      change (if hx' : x = a then (⟨b, Set.mem_compl_singleton_iff.mpr h.ne.symm⟩ : ({a}ᶜ : Set ι))
        else ⟨x, Set.mem_compl_singleton_iff.mpr hx'⟩).val ∈ insert b σ
      by_cases hxa : x = a <;> simp [hxa, hx]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyR
      rw [PreAbstractSimplicialComplex.SimplicialMap.id_apply]; exact Finset.mem_insert_of_mem hx
  · refine (K.isRelLowerSet_faces hσ).2 (fun y hy ↦ ?_) hne
    rcases Finset.mem_union.mp hy with hyL | hyR
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyL
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, coe_restrictInclusion]
      change (if hx' : x = a then (⟨b, Set.mem_compl_singleton_iff.mpr h.ne.symm⟩ : ({a}ᶜ : Set ι))
        else ⟨x, Set.mem_compl_singleton_iff.mpr hx'⟩).val ∈ σ
      simpa [show x ≠ a from fun h' ↦ ha (h' ▸ hx)] using hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyR
      rwa [PreAbstractSimplicialComplex.SimplicialMap.id_apply]

/-- **Domination vertex-deletion homotopy equivalence**: if vertex `a` is dominated by `b` in `K`,
then `K.Realization` is homotopy equivalent to `(K.restrict ({a}ᶜ)).Realization`. -/
def IsDominatedBy.homotopyEquivRestrictCompl {K : AbstractSimplicialComplex ι} {a b : ι}
    (h : K.IsDominatedBy a b) : K.Realization ≃ₕ (K.restrict ({a}ᶜ : Set ι)).Realization where
  toFun := (dominatedRetractionSimplicialMap h).realizationMap
  invFun := (K.restrictInclusion ({a}ᶜ : Set ι)).realizationMap
  left_inv := by
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
    exact (areContiguous_restrictInclusion_comp_dominatedRetraction h).homotopic_realizationMap
  right_inv := by
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      dominatedRetraction_comp_restrictInclusion h,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]

/-- The homotopy inverse of `IsDominatedBy.homotopyEquivRestrictCompl` is
`|(K.restrictInclusion {a}ᶜ)|`. -/
@[simp] theorem IsDominatedBy.homotopyEquivRestrictCompl_symm_apply
    {K : AbstractSimplicialComplex ι} {a b : ι} (h : K.IsDominatedBy a b)
    (y : (K.restrict ({a}ᶜ : Set ι)).Realization) :
    h.homotopyEquivRestrictCompl.symm y =
      (K.restrictInclusion ({a}ᶜ : Set ι)).realizationMap y := by
  change h.homotopyEquivRestrictCompl.invFun y = _; unfold homotopyEquivRestrictCompl; rfl

/-- **Flag closed-neighborhood vertex-deletion homotopy equivalence**: if `K` is a flag complex,
`a ≠ b`, and `K.closedNeighborhood a ⊆ K.closedNeighborhood b`, then `K.Realization` is homotopy
equivalent to `(K.restrict ({a}ᶜ)).Realization`. -/
def IsFlag.homotopyEquivRestrictComplOfClosedNeighborhoodSubset {K : AbstractSimplicialComplex ι}
    (hflag : K.IsFlag) {a b : ι} (hab : a ≠ b)
    (hsub : K.closedNeighborhood a ⊆ K.closedNeighborhood b) :
    K.Realization ≃ₕ (K.restrict ({a}ᶜ : Set ι)).Realization :=
  (hflag.isDominatedBy_of_closedNeighborhood_subset hab hsub).homotopyEquivRestrictCompl

private def restrictRestrictHomeomorphOfEquiv (K : AbstractSimplicialComplex ι)
    {S T : Set ι} {U : Set S} (e : U ≃ T) (he : ∀ u : U, (e u).val = u.val.val) :
    ((K.restrict S).restrict U).Realization ≃ₜ (K.restrict T).Realization := by
  have he_symm : ∀ z : T, (e.symm z).val.val = z.val := fun z ↦ by
    rw [← he (e.symm z), e.apply_symm_apply]
  let f : PreAbstractSimplicialComplex.SimplicialMap
      ((K.restrict S).restrict U).toPreAbstractSimplicialComplex
      (K.restrict T).toPreAbstractSimplicialComplex :=
    { toFun := e, map_face' := fun σ hσ ↦ by
        rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff, mem_restrict_iff] at hσ
        rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff]
        convert hσ using 1; apply Finset.coe_inj.mp
        ext w; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨u.val, ⟨u, hu, rfl⟩, (he u).symm.trans hw⟩,
          fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨e u, ⟨u, hu, rfl⟩, (he u).trans hw⟩⟩ }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (K.restrict T).toPreAbstractSimplicialComplex
      ((K.restrict S).restrict U).toPreAbstractSimplicialComplex :=
    { toFun := e.symm, map_face' := fun σ hσ ↦ by
        rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff] at hσ
        rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff, mem_restrict_iff]
        convert hσ using 1; apply Finset.coe_inj.mp
        ext w; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hw⟩ ↦ ⟨z, hz, (he_symm z).symm.trans hw⟩,
          fun ⟨z, hz, hw⟩ ↦ ⟨(e.symm z).val, ⟨e.symm z, ⟨z, hz, rfl⟩, rfl⟩, (he_symm z).trans hw⟩⟩ }
  exact f.realizationHomeomorph g
    (DFunLike.ext _ _ fun _ ↦ by simp [f, g]) (DFunLike.ext _ _ fun _ ↦ by simp [f, g])

private def restrictComplDiffSingletonHomeomorph (K : AbstractSimplicialComplex ι)
    {T : Set ι} {x : ι} (hx : x ∈ T) :
    ((K.restrict T).restrict ({(⟨x, hx⟩ : T)}ᶜ : Set T)).Realization ≃ₜ
      (K.restrict (T \ {x})).Realization :=
  restrictRestrictHomeomorphOfEquiv K
    { toFun := fun u ↦ ⟨u.val.val, u.val.property, fun h ↦ u.property (Subtype.ext h)⟩
      invFun := fun z ↦ ⟨⟨z.val, z.property.1⟩, fun h ↦ z.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    fun _ ↦ rfl

private lemma nonempty_homotopyEquiv_restrict_of_dominated_aux (K : AbstractSimplicialComplex ι)
    {B S : Set ι}
    (hdom : ∀ x ∈ S \ B, ∃ y ∈ B, ∀ σ ∈ K, (σ : Set ι) ⊆ S → x ∈ σ →
      ∃ τ ∈ K, (τ : Set ι) = insert y (σ : Set ι)) :
    ∀ (n : ℕ) (T : Set ι), B ⊆ T → T ⊆ S → (T \ B).Finite → (T \ B).ncard ≤ n →
      Nonempty ((K.restrict T).Realization ≃ₕ (K.restrict B).Realization) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hBT hTS hfin hcard
    rcases (T \ B).eq_empty_or_nonempty with hEmpty | ⟨x, hxTB⟩
    · cases le_antisymm (Set.sdiff_eq_empty.mp hEmpty) hBT
      exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    · obtain ⟨y, hyB, hy_dom⟩ := hdom x ⟨hTS hxTB.1, hxTB.2⟩
      let aT : T := ⟨x, hxTB.1⟩
      let bT : T := ⟨y, hBT hyB⟩
      have hdomT : (K.restrict T).IsDominatedBy aT bT := by
        refine isDominatedBy_iff_insert.mpr ⟨fun hEq ↦ ?_, ?_⟩
        · have hxy : x = y := congrArg Subtype.val hEq; exact hxTB.2 (hxy ▸ hyB)
        · intro σ hσ haσ; rw [mem_restrict_iff] at hσ ⊢
          have hσS : ((σ.image Subtype.val : Finset ι) : Set ι) ⊆ S := by
            rintro z hz; rw [Finset.coe_image] at hz; obtain ⟨u, _, rfl⟩ := hz; exact hTS u.property
          obtain ⟨τ, hτ, hτ_eq⟩ :=
            hy_dom (σ.image Subtype.val) hσ hσS (Finset.mem_image_of_mem Subtype.val haσ)
          have hcoe : (τ : Set ι) = (((insert bT σ).image Subtype.val : Finset ι) : Set ι) := by
            rw [hτ_eq, Finset.image_insert, Finset.coe_insert]
          rwa [← Finset.coe_inj.mp hcoe]
      let T' : Set ι := T \ {x}
      have hBT' : B ⊆ T' :=
        fun z hz ↦ ⟨hBT hz, fun hzx ↦ hxTB.2 (Set.mem_singleton_iff.mp hzx ▸ hz)⟩
      have hsub_diff : T' \ B ⊂ T \ B :=
        Set.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ⟨hz.1.1, hz.2⟩,
          fun hEq ↦ (hEq ▸ hxTB : x ∈ T' \ B).1.2 (Set.mem_singleton x)⟩
      obtain ⟨e₂⟩ := ih (T' \ B).ncard ((Set.ncard_lt_ncard hsub_diff hfin).trans_le hcard) T'
        hBT' (Set.sdiff_subset.trans hTS) (hfin.subset hsub_diff.subset) le_rfl
      exact ⟨(hdomT.homotopyEquivRestrictCompl.trans
        (restrictComplDiffSingletonHomeomorph K hxTB.1).toHomotopyEquiv).trans e₂⟩

/-- **Batch domination restriction theorem**: if `B ⊆ S`, `(S \ B).Finite`, and every `x ∈ S \ B`
is dominated on `S`-supported faces of `K` by some vertex `y ∈ B`, then `(K.restrict S).Realization`
is homotopy equivalent to `(K.restrict B).Realization`. -/
theorem nonempty_homotopyEquiv_restrict_of_dominated {K : AbstractSimplicialComplex ι}
    {B S : Set ι} (hBS : B ⊆ S) (hfin : (S \ B).Finite)
    (hdom : ∀ x ∈ S \ B, ∃ y ∈ B, ∀ σ ∈ K, (σ : Set ι) ⊆ S → x ∈ σ →
      ∃ τ ∈ K, (τ : Set ι) = insert y (σ : Set ι)) :
    Nonempty ((K.restrict S).Realization ≃ₕ (K.restrict B).Realization) :=
  nonempty_homotopyEquiv_restrict_of_dominated_aux K hdom (S \ B).ncard S hBS Subset.rfl hfin le_rfl

/-- **Flag batch closed-neighborhood restriction theorem**: if `K` is a flag complex, `B ⊆ S`,
`(S \ B).Finite`, and for every `x ∈ S` with `x ∉ B` there exists `y ∈ B` whose closed neighborhood
within `S` contains that of `x`, then `(K.restrict S).Realization` is homotopy equivalent to
`(K.restrict B).Realization`. -/
theorem IsFlag.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) {B S : Set ι}
    (hBS : B ⊆ S) (hfin : (S \ B).Finite)
    (hdom : ∀ x ∈ S, x ∉ B → ∃ y ∈ B, ∀ z ∈ S,
      (z = x ∨ K.oneSkeleton.Adj x z) → (z = y ∨ K.oneSkeleton.Adj y z)) :
    Nonempty ((K.restrict S).Realization ≃ₕ (K.restrict B).Realization) := by
  refine nonempty_homotopyEquiv_restrict_of_dominated hBS hfin fun x hx ↦ ?_
  obtain ⟨y, hyB, hy_nbhd⟩ := hdom x hx.1 hx.2
  refine ⟨y, hyB, fun σ hσ hσS hxσ ↦ ⟨insert y σ, ?_, Finset.coe_insert y σ⟩⟩
  refine isFlag_mem_of_clique hflag (Finset.insert_nonempty y σ) fun u hu w hw hne ↦ ?_
  have hy_adj : ∀ z ∈ σ, y ≠ z → K.oneSkeleton.Adj y z := fun z hz hyz ↦ by
    have hxz : z = x ∨ K.oneSkeleton.Adj x z :=
      if hzx : z = x then Or.inl hzx else Or.inr (oneSkeleton_adj_of_mem hσ hxσ hz (Ne.symm hzx))
    exact (hy_nbhd z (hσS hz) hxz).resolve_left (Ne.symm hyz)
  rcases Finset.mem_insert.mp hu with rfl | huσ <;>
    rcases Finset.mem_insert.mp hw with rfl | hwσ
  · exact (hne rfl).elim
  · exact hy_adj w hwσ hne
  · exact (hy_adj u huσ hne.symm).symm
  · exact oneSkeleton_adj_of_mem hσ huσ hwσ hne

end DominationHomotopy
end AbstractSimplicialComplex

/-! ### 3. Binary Wedge Sums and Link–Deletion Wedge Decomposition -/

namespace AbstractSimplicialComplex
section BinaryWedge

/-- Two-summand type family on `Bool` sending `false` to `X` and `true` to `Y`. -/
abbrev binaryWedgeFamily (X Y : Type u) : Bool → Type u
  | false => X
  | true => Y

/-- Definitional equation for `AbstractSimplicialComplex.binaryWedgeFamily`. -/
lemma binaryWedgeFamily_def (X Y : Type u) (b : Bool) :
    binaryWedgeFamily X Y b = Bool.rec X Y b := by cases b <;> rfl

/-- Topological space structure on each fiber of `binaryWedgeFamily`. -/
abbrev binaryWedgeTopology {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    ∀ b : Bool, TopologicalSpace (binaryWedgeFamily X Y b)
  | false => ‹TopologicalSpace X›
  | true => ‹TopologicalSpace Y›

/-- Basepoint selector `(x₀, y₀)` on `binaryWedgeFamily X Y`. -/
@[expose] def binaryWedgeBase {X Y : Type u} (x₀ : X) (y₀ : Y) :
    ∀ b : Bool, binaryWedgeFamily X Y b
  | false => x₀
  | true => y₀

/-- Definitional equation for `AbstractSimplicialComplex.binaryWedgeBase`. -/
lemma binaryWedgeBase_def {X Y : Type u} (x₀ : X) (y₀ : Y) (b : Bool) :
    binaryWedgeBase x₀ y₀ b = Bool.rec (motive := binaryWedgeFamily X Y) x₀ y₀ b := by
  cases b <;> rfl

@[simp, grind =] theorem binaryWedgeBase_false {X Y : Type u} (x₀ : X) (y₀ : Y) :
    binaryWedgeBase x₀ y₀ false = x₀ := rfl

@[simp, grind =] theorem binaryWedgeBase_true {X Y : Type u} (x₀ : X) (y₀ : Y) :
    binaryWedgeBase x₀ y₀ true = y₀ := rfl

/-- Binary wedge sum of pointed types `(X, x₀)` and `(Y, y₀)` via `TauCeti.WedgeSum`. -/
@[expose] def BinaryWedgeSum {X Y : Type u} (x₀ : X) (y₀ : Y) : Type u :=
  TauCeti.WedgeSum (binaryWedgeBase x₀ y₀)

instance instTopologicalSpaceBinaryWedgeSum {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (x₀ : X) (y₀ : Y) : TopologicalSpace (BinaryWedgeSum x₀ y₀) :=
  let : ∀ b : Bool, TopologicalSpace (binaryWedgeFamily X Y b) := binaryWedgeTopology
  inferInstanceAs (TopologicalSpace (TauCeti.WedgeSum (binaryWedgeBase x₀ y₀)))

private def homotopyEquivLeftOfHomotopyRel {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) {y₀ : Y}
    (H : (ContinuousMap.id Y).HomotopyRel (ContinuousMap.const Y y₀) {y₀}) :
    BinaryWedgeSum x₀ y₀ ≃ₕ X := by
  let : ∀ b : Bool, TopologicalSpace (binaryWedgeFamily X Y b) := binaryWedgeTopology
  let p := binaryWedgeBase x₀ y₀
  let gConst := ContinuousMap.const unitInterval (TauCeti.WedgeSum.base p)
  let F : ∀ b : Bool, C(unitInterval × binaryWedgeFamily X Y b, TauCeti.WedgeSum p)
    | false => (TauCeti.WedgeSum.incl p false).comp ContinuousMap.snd
    | true => (TauCeti.WedgeSum.incl p true).comp H.toContinuousMap
  have hF : ∀ (b : Bool) (t : unitInterval), F b (t, p b) = gConst t := fun b t ↦ by
    cases b
    · exact TauCeti.WedgeSum.incl_apply_self false
    · change TauCeti.WedgeSum.incl p true (H (t, y₀)) = TauCeti.WedgeSum.base p
      rw [H.eq_fst t (Set.mem_singleton y₀), ContinuousMap.id_apply]
      exact TauCeti.WedgeSum.incl_apply_self true
  let G : (ContinuousMap.id (TauCeti.WedgeSum p)).Homotopy
      ((TauCeti.WedgeSum.incl p false).comp (TauCeti.WedgeSum.proj p false)) :=
    { toContinuousMap := TauCeti.WedgeSum.liftProd F gConst hF
      map_zero_left := fun w ↦ by
        induction w using TauCeti.WedgeSum.ind with
        | base => rw [ContinuousMap.toFun_eq_coe, TauCeti.WedgeSum.liftProd_base]; rfl
        | incl b z =>
          rw [ContinuousMap.toFun_eq_coe, TauCeti.WedgeSum.liftProd_incl]; cases b
          · rfl
          · change TauCeti.WedgeSum.incl p true (H (0, z)) = TauCeti.WedgeSum.incl p true z
            rw [H.apply_zero, ContinuousMap.id_apply]
      map_one_left := fun w ↦ by
        induction w using TauCeti.WedgeSum.ind with
        | base =>
          rw [ContinuousMap.toFun_eq_coe, TauCeti.WedgeSum.liftProd_base,
            ContinuousMap.comp_apply, TauCeti.WedgeSum.proj_base]
          exact (TauCeti.WedgeSum.incl_apply_self (x := p) false).symm
        | incl b z =>
          rw [ContinuousMap.toFun_eq_coe, TauCeti.WedgeSum.liftProd_incl]; cases b
          · simp only [F, ContinuousMap.comp_apply, ContinuousMap.snd_apply,
              TauCeti.WedgeSum.proj_incl_self]
          · change TauCeti.WedgeSum.incl p true (H (1, z)) =
              TauCeti.WedgeSum.incl p false
                (TauCeti.WedgeSum.proj p false (TauCeti.WedgeSum.incl _ true z))
            rw [H.apply_one, ContinuousMap.const_apply,
              TauCeti.WedgeSum.proj_incl_of_ne (by decide : true ≠ false)]
            exact (TauCeti.WedgeSum.incl_apply_self (x := p) true).trans
              (TauCeti.WedgeSum.incl_apply_self (x := p) false).symm }
  let e : TauCeti.WedgeSum p ≃ₕ X :=
    { toFun := TauCeti.WedgeSum.proj p false
      invFun := TauCeti.WedgeSum.incl p false
      left_inv := ⟨G.symm⟩
      right_inv := by rw [TauCeti.WedgeSum.proj_comp_incl] }
  exact e

private def meridianShrinkHomotopy {X : Type u} [TopologicalSpace X] (x₀ : X) :
    (UnreducedSuspension.map (ContinuousMap.const X x₀)).HomotopyRel
      (ContinuousMap.const (UnreducedSuspension X) UnreducedSuspension.north)
      {UnreducedSuspension.north} :=
  let southPath : C(unitInterval, UnreducedSuspension X) :=
    ⟨fun s ↦ UnreducedSuspension.mk (unitInterval.symm s, x₀),
      UnreducedSuspension.mk.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)⟩
  let cylRaw : C(unitInterval × (unitInterval × X), UnreducedSuspension X) :=
    ⟨fun q ↦ UnreducedSuspension.mk (unitInterval.symm q.1 * q.2.1, x₀),
      UnreducedSuspension.mk.continuous.comp (((unitInterval.continuous_symm.comp
        continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk continuous_const)⟩
  let descCurry : C(UnreducedSuspension X, C(unitInterval, UnreducedSuspension X)) :=
    UnreducedSuspension.desc (ContinuousMap.const unitInterval UnreducedSuspension.north) southPath
      (cylRaw.comp ContinuousMap.prodSwap).curry
      (fun _ ↦ ContinuousMap.ext fun _ ↦ by simp [cylRaw])
      (fun _ ↦ ContinuousMap.ext fun _ ↦ by simp [cylRaw, southPath])
  { toContinuousMap := descCurry.uncurry.comp ContinuousMap.prodSwap
    map_zero_left := fun z ↦ by
      induction z using UnreducedSuspension.inductionOn <;> simp [descCurry, southPath, cylRaw]
    map_one_left := fun z ↦ by
      induction z using UnreducedSuspension.inductionOn <;> simp [descCurry, southPath, cylRaw]
    prop' := fun _ z hz ↦ by obtain rfl := Set.mem_singleton_iff.mp hz; simp [descCurry] }

private theorem exists_homotopyRel_north_of_contractibleSpace (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : Nonempty ((ContinuousMap.id (UnreducedSuspension X)).HomotopyRel
      (ContinuousMap.const (UnreducedSuspension X) UnreducedSuspension.north)
      {UnreducedSuspension.north}) := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  let H₁ : (ContinuousMap.id (UnreducedSuspension X)).HomotopyRel
      (UnreducedSuspension.map (ContinuousMap.const X x₀)) {UnreducedSuspension.north} :=
    { toHomotopy := H.unreducedSuspension.cast UnreducedSuspension.map_id rfl
      prop' := fun _ z hz ↦ by obtain rfl := Set.mem_singleton_iff.mp hz; simp }
  exact ⟨H₁.trans (meridianShrinkHomotopy x₀)⟩

end BinaryWedge

section LinkDeletionWedge

open CategoryTheory CategoryTheory.Limits

variable {ι : Type u}

/-- The canonical continuous inclusion from the link realization `|(link K {v})|` into the
vertex-deletion realization `|(K.restrict {v}ᶜ)|`. -/
@[expose] def linkToRestrictCompl [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    C((PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization,
      (K.restrict ({v}ᶜ : Set ι)).Realization) :=
  let lk := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  let e_lk := lk.ambientHomeomorph (PreAbstractSimplicialComplex.le_top lk)
    PreAbstractSimplicialComplex.link_le
  let e_del := K.restrictRealizationHomeomorph ({v}ᶜ : Set ι)
  let toDel : C({x : K.Realization // x.val.support ∈ lk},
      {x : K.Realization // (x.val.support : Set ι) ⊆ ({v}ᶜ : Set ι)}) :=
    ⟨fun z ↦ ⟨z.val, Set.subset_compl_singleton_iff.mpr
      (Finset.disjoint_singleton_right.mp
          (PreAbstractSimplicialComplex.mem_link.mp z.property).2.1)⟩,
      continuous_subtypeVal.subtype_mk _⟩
  (⟨e_del.symm, e_del.symm.continuous⟩ : C(_, _)).comp (toDel.comp ⟨e_lk, e_lk.continuous⟩)

/-- Definitional equation for `AbstractSimplicialComplex.linkToRestrictCompl`. -/
lemma linkToRestrictCompl_def [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    K.linkToRestrictCompl v =
      let lk := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
      let e_lk := lk.ambientHomeomorph (PreAbstractSimplicialComplex.le_top lk)
        PreAbstractSimplicialComplex.link_le
      let e_del := K.restrictRealizationHomeomorph ({v}ᶜ : Set ι)
      (⟨e_del.symm, e_del.symm.continuous⟩ : C(_, _)).comp
        ((⟨fun z : {x : K.Realization // x.val.support ∈ lk} ↦
            ⟨z.val, Set.subset_compl_singleton_iff.mpr
              (Finset.disjoint_singleton_right.mp
                (PreAbstractSimplicialComplex.mem_link.mp z.property).2.1)⟩,
          continuous_subtypeVal.subtype_mk _⟩ : C(_, _)).comp
          ⟨e_lk, e_lk.continuous⟩) := rfl

/-- Coordinate evaluation of `AbstractSimplicialComplex.linkToRestrictCompl`. -/
@[simp, grind =] theorem linkToRestrictCompl_val_apply [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization)
    (w : ({v}ᶜ : Set ι)) :
    (K.linkToRestrictCompl v y).val w = y.val.val w.val := by
  rw [linkToRestrictCompl_def, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.coe_mk, restrictRealizationHomeomorph_symm_val,
    Finsupp.comapDomain_apply]
  exact congrArg (fun f : ι →₀ ℝ ↦ f w.val)
    ((PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
      {v}).ambientHomeomorph_val (PreAbstractSimplicialComplex.le_top _)
      PreAbstractSimplicialComplex.link_le y)

private abbrev linkHomeo [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :=
  (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).ambientHomeomorph
    (PreAbstractSimplicialComplex.le_top _) PreAbstractSimplicialComplex.link_le

private lemma restrictRealizationHomeomorph_linkToRestrictCompl_val [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    (K.restrictRealizationHomeomorph ({v}ᶜ : Set ι) (K.linkToRestrictCompl v y)).val =
      (linkHomeo K v y).val := by
  rw [linkToRestrictCompl_def, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Homeomorph.apply_symm_apply]; rfl

private def linkToClosedStar [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    C((PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization,
      K.closedStarRealization {v}) :=
  (⟨fun z : {x : K.Realization // x.val.support ∈
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}} ↦
      ⟨z.val, K.mem_closedStarRealization.mpr
        (PreAbstractSimplicialComplex.link_le_closedStar z.property)⟩,
    continuous_subtypeVal.subtype_mk _⟩ : C(_, _)).comp
    ⟨linkHomeo K v, (linkHomeo K v).continuous⟩

private lemma linkToClosedStar_val [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    (linkToClosedStar K v y).val = (linkHomeo K v y).val := rfl

private lemma isClosedEmbedding_linkToClosedStar [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (v : ι) : Topology.IsClosedEmbedding (linkToClosedStar K v) := by
  let lk := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  let inc : C({x : K.Realization // x.val.support ∈ lk}, K.closedStarRealization {v}) :=
    ⟨fun z ↦ ⟨z.val, K.mem_closedStarRealization.mpr
      (PreAbstractSimplicialComplex.link_le_closedStar z.property)⟩,
      continuous_subtypeVal.subtype_mk _⟩
  have hinc : Topology.IsClosedEmbedding inc :=
    .of_continuous_injective_isClosedMap inc.continuous
      (fun a b hab ↦ Subtype.ext (congrArg (fun q ↦ q.val) hab)) fun F hF ↦ by
        rw [show inc '' F = Subtype.val ⁻¹' (Subtype.val '' F) by
          ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨a, ha, hza⟩ ↦ ⟨a, ha, congrArg Subtype.val hza⟩,
            fun ⟨a, ha, hza⟩ ↦ ⟨a, ha, Subtype.ext hza⟩⟩]
        exact ((K.isClosed_setOf_support_mem
          PreAbstractSimplicialComplex.link_le).isClosedEmbedding_subtypeVal.isClosedMap
          _ hF).preimage continuous_subtypeVal
  exact hinc.comp (linkHomeo K v).isClosedEmbedding

private lemma range_linkToClosedStar [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    Set.range (linkToClosedStar K v) = {z : K.closedStarRealization {v} | z.val.val.support ∈
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}} := by
  let e_lk := linkHomeo K v
  ext z
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e_lk y).property, fun hz ↦ ⟨e_lk.symm ⟨z.val, hz⟩, Subtype.ext ?_⟩⟩
  rw [linkToClosedStar_val]; exact congrArg Subtype.val (e_lk.apply_symm_apply ⟨z.val, hz⟩)

private lemma mem_link_singleton_iff_of_mem_closedStar [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {v : ι} {σ : Finset ι}
    (hσ : σ ∈ PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}) :
    σ ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ↔ v ∉ σ := by
  rw [PreAbstractSimplicialComplex.mem_closedStar_nonempty] at hσ
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, Finset.disjoint_singleton_right]
  exact ⟨fun h ↦ h.2.1, fun hv ↦ ⟨hσ.1, hv, hσ.2⟩⟩

private lemma hasHomotopyExtensionProperty_range_linkToClosedStar [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι) :
    TauCeti.HasHomotopyExtensionProperty (Set.range (linkToClosedStar K v)) := by
  let st := PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}
  let M := st.vertexComplex
  let e_sub := subcomplexPolyhedronHomeomorph
    (PreAbstractSimplicialComplex.closedStar_le (K := K.toPreAbstractSimplicialComplex) (σ := {v}))
  let e_cgr : {x : K.Realization // x.val.support ∈ st} ≃ₜ K.closedStarRealization {v} :=
    Homeomorph.setCongr (s := {x : K.Realization | x.val.support ∈ st})
      (t := K.closedStarRealization {v}) (Set.ext fun _ ↦ K.mem_closedStarRealization.symm)
  let eM : M.Realization ≃ₜ K.closedStarRealization {v} := e_sub.trans e_cgr
  let sM : Set st.vertices := {u : st.vertices | u.val ≠ v}
  have heM_supp : ∀ z : M.Realization, (eM z).val.val.support =
      z.val.support.image Subtype.val := by
    intro z
    have hval : (eM z).val = (PreAbstractSimplicialComplex.vertexComplexInclusion K
        PreAbstractSimplicialComplex.closedStar_le).realizationMap z := by
      change (e_cgr (e_sub z)).val = _; rw [Homeomorph.setCongr_apply]
      exact subcomplexPolyhedronHomeomorph_apply_val PreAbstractSimplicialComplex.closedStar_le z
    rw [hval, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      PreAbstractSimplicialComplex.coe_vertexComplexInclusion]
  have himg : eM '' {z : M.Realization | (z.val.support : Set st.vertices) ⊆ sM} =
      Set.range (linkToClosedStar K v) := by
    rw [range_linkToClosedStar]; ext w
    refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ ⟨eM.symm w, ?_, eM.apply_symm_apply w⟩⟩
    · rw [← hzw, mem_ofPred_eq,
        mem_link_singleton_iff_of_mem_closedStar (K.mem_closedStarRealization.mp (eM z).property),
        heM_supp z, Finset.mem_image]
      rintro ⟨u, hu, huv⟩; exact hz hu huv
    · intro u hu huv
      have hw' :=
        (mem_link_singleton_iff_of_mem_closedStar (K.mem_closedStarRealization.mp w.property)).mp hw
      have hsupp : w.val.val.support = (eM.symm w).val.support.image Subtype.val :=
        (congrArg (fun q : K.closedStarRealization {v} ↦ q.val.val.support)
          (eM.apply_symm_apply w).symm).trans (heM_supp (eM.symm w))
      have hv_mem : v ∈ (eM.symm w).val.support.image Subtype.val :=
        Finset.mem_image.mpr ⟨u, hu, huv⟩
      rw [← hsupp] at hv_mem; exact hw' hv_mem
  rw [← himg]; exact (M.hasHomotopyExtensionProperty_setOf_support_subset sM).image eM

private def restrictComplInclusionMap (K : AbstractSimplicialComplex ι) (v : ι) :
    C((K.restrict ({v}ᶜ : Set ι)).Realization, K.Realization) :=
  ⟨fun a ↦ (K.restrictRealizationHomeomorph ({v}ᶜ : Set ι) a).val,
    continuous_subtypeVal.comp (K.restrictRealizationHomeomorph ({v}ᶜ : Set ι)).continuous⟩

private lemma isClosedEmbedding_restrictComplInclusionMap (K : AbstractSimplicialComplex ι)
    (v : ι) : Topology.IsClosedEmbedding (restrictComplInclusionMap K v) := by
  have hcl : IsClosed {x : K.Realization | (x.val.support : Set ι) ⊆ ({v}ᶜ : Set ι)} := by
    rw [show {x : K.Realization | (x.val.support : Set ι) ⊆ ({v}ᶜ : Set ι)} =
      {x : K.Realization | x.val v = 0} by
      ext x; rw [mem_ofPred_eq, mem_ofPred_eq, Set.subset_compl_singleton_iff, Finset.mem_coe,
        Finsupp.notMem_support_iff]]
    exact isClosed_eq ((continuous_apply v).comp (continuous_realization_coe K)) continuous_const
  exact hcl.isClosedEmbedding_subtypeVal.comp
    (K.restrictRealizationHomeomorph ({v}ᶜ : Set ι)).isClosedEmbedding

private lemma mem_range_restrictComplInclusionMap (K : AbstractSimplicialComplex ι) (v : ι)
    (x : K.Realization) :
    x ∈ Set.range (restrictComplInclusionMap K v) ↔ (x.val.support : Set ι) ⊆ ({v}ᶜ : Set ι) :=
  ⟨fun ⟨a, ha⟩ ↦ ha ▸ (K.restrictRealizationHomeomorph ({v}ᶜ : Set ι) a).property, fun hx ↦
    ⟨(K.restrictRealizationHomeomorph ({v}ᶜ : Set ι)).symm ⟨x, hx⟩,
      congrArg Subtype.val
        ((K.restrictRealizationHomeomorph ({v}ᶜ : Set ι)).apply_symm_apply ⟨x, hx⟩)⟩⟩

private lemma isPushout_realization_link_closedStar_restrictCompl [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι) :
    IsPushout (TopCat.ofHom (linkToClosedStar K v)) (TopCat.ofHom (K.linkToRestrictCompl v))
      (TopCat.ofHom (ContinuousMap.subtypeVal (K.closedStarRealization {v})))
      (TopCat.ofHom (restrictComplInclusionMap K v)) := by
  let iDel : TopCat.of (K.restrict ({v}ᶜ : Set ι)).Realization ⟶ TopCat.of K.Realization :=
    TopCat.ofHom (restrictComplInclusionMap K v)
  let jStar : TopCat.of (K.closedStarRealization {v}) ⟶ TopCat.of K.Realization :=
    TopCat.ofHom (ContinuousMap.subtypeVal (K.closedStarRealization {v}))
  have hiDel : Topology.IsClosedEmbedding iDel := isClosedEmbedding_restrictComplInclusionMap K v
  have hjStar : Topology.IsClosedEmbedding jStar := by
    refine (?_ : IsClosed (K.closedStarRealization {v})).isClosedEmbedding_subtypeVal
    rw [show K.closedStarRealization {v} = {x : K.Realization | x.val.support ∈
      PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}} from
      Set.ext fun _ ↦ K.mem_closedStarRealization]
    exact K.isClosed_setOf_support_mem PreAbstractSimplicialComplex.closedStar_le
  have hcover : Set.range iDel ∪ ⋃ _ : Unit, Set.range jStar = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hv : v ∈ x.val.support
    · refine Or.inr ⟨(), ⟨x, ?_⟩, rfl⟩
      rw [mem_closedStarRealization_iff, Finset.union_singleton, Finset.insert_eq_of_mem hv]
      exact support_mem K x
    · exact Or.inl ((mem_range_restrictComplInclusionMap K v x).mpr
        (Set.subset_compl_singleton_iff.mpr hv))
  have hmeet : ∀ (a : (K.restrict ({v}ᶜ : Set ι)).Realization) (b : K.closedStarRealization {v}),
      iDel a = jStar b →
        ∃ y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization,
          K.linkToRestrictCompl v y = a ∧ linkToClosedStar K v y = b := by
    intro a b hab
    have hb_supp := (mem_range_restrictComplInclusionMap K v b.val).mp ⟨a, hab⟩
    have hb_lk := (mem_link_singleton_iff_of_mem_closedStar
      (K.mem_closedStarRealization.mp b.property)).mpr (Set.subset_compl_singleton_iff.mp hb_supp)
    let e_lk := linkHomeo K v
    let y := e_lk.symm ⟨b.val, hb_lk⟩
    refine ⟨y, ?_, Subtype.ext (by
      rw [linkToClosedStar_val]
      exact congrArg Subtype.val (e_lk.apply_symm_apply ⟨b.val, hb_lk⟩))⟩
    apply hiDel.injective
    change restrictComplInclusionMap K v (K.linkToRestrictCompl v y) = iDel a
    rw [hab]
    change (K.restrictRealizationHomeomorph ({v}ᶜ : Set ι) (K.linkToRestrictCompl v y)).val = b.val
    rw [restrictRealizationHomeomorph_linkToRestrictCompl_val]
    exact congrArg Subtype.val (e_lk.apply_symm_apply ⟨b.val, hb_lk⟩)
  have hw : TopCat.ofHom (linkToClosedStar K v) ≫ jStar =
      TopCat.ofHom (K.linkToRestrictCompl v) ≫ iDel :=
    TopCat.hom_ext (ContinuousMap.ext fun y ↦
      (restrictRealizationHomeomorph_linkToRestrictCompl_val K v y).symm)
  let glued (s : PushoutCocone (TopCat.ofHom (linkToClosedStar K v))
      (TopCat.ofHom (K.linkToRestrictCompl v))) :=
    TopCat.exists_glue_of_isClosedEmbedding (ι := Unit) (B := fun _ ↦ _) hiDel
      (fun _ ↦ hjStar) hcover (fun _ _ hne ↦ (hne rfl).elim) s.inr (fun _ ↦ s.inl) fun _ a b hab ↦
        let ⟨y, hy1, hy2⟩ := hmeet a b hab
        hy1 ▸ hy2 ▸ (ConcreteCategory.congr_hom s.condition y).symm
  refine IsPushout.of_isColimit' ⟨hw⟩
    (PushoutCocone.IsColimit.mk hw (fun s ↦ (glued s).choose)
      (fun s ↦ (glued s).choose_spec.2 ()) (fun s ↦ (glued s).choose_spec.1) fun s m hm₁ hm₂ ↦ ?_)
  ext x; rcases hcover.symm ▸ Set.mem_univ x with ⟨a, rfl⟩ | hx
  · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hm₂, (glued s).choose_spec.1]
  · obtain ⟨_, b, rfl⟩ := Set.mem_iUnion.mp hx
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hm₁,
      (glued s).choose_spec.2 ()]

private lemma conePoint_mem_closedStar [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (t : unitInterval) (x : K.Realization) (hx : x.val.support ∈
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}) :
    ∃ z : K.closedStarRealization {v},
      z.val.val = (1 - (t : ℝ)) • x.val + (t : ℝ) • Finsupp.single v 1 := by
  have hface : insert v (carrier K x).val ∈ K := by
    rw [carrier_val, ← mem_toPreAbstractSimplicialComplex]
    simpa only [Finset.union_singleton] using
      (PreAbstractSimplicialComplex.mem_link_nonempty.mp hx).2.2
  have hmem : (1 - (t : ℝ)) • x.val + (t : ℝ) • Finsupp.single v 1 ∈
      (standardGeometricComplex K).space :=
    mem_realization_iff.mpr ⟨insert v (carrier K x).val, hface, by
      simpa only [Finset.coe_image] using
        StandardSimplex.smul_add_single_mem ⟨x.val, mem_convexHull_carrier K x⟩ v t⟩
  have hsupp : ((1 - (t : ℝ)) • x.val + (t : ℝ) • Finsupp.single v 1).support ⊆
      insert v (carrier K x).val := by
    rw [carrier_val]
    exact Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_smul.trans (Finset.subset_insert _ _))
      (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))))
  refine ⟨⟨⟨_, hmem⟩, ?_⟩, rfl⟩
  rw [mem_closedStarRealization_iff]
  refine (K.isRelLowerSet_faces hface).2 ?_
    ((Finset.singleton_nonempty v).mono Finset.subset_union_right)
  rw [Finset.union_singleton]
  exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, hsupp⟩

private def closedStarConeOnVCFun [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (p : unitInterval ×
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
        {v}).vertexComplex.Realization) : K.closedStarRealization {v} :=
  let e_vc := subcomplexPolyhedronHomeomorph
    (PreAbstractSimplicialComplex.link_le (K := K.toPreAbstractSimplicialComplex) (σ := {v}))
  (conePoint_mem_closedStar K v p.1 (e_vc p.2).val (e_vc p.2).property).choose

private lemma continuous_closedStarConeOnVCFun [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι) : Continuous (closedStarConeOnVCFun K v) := by
  let lk := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  let e_vc := subcomplexPolyhedronHomeomorph
    (PreAbstractSimplicialComplex.link_le (K := K.toPreAbstractSimplicialComplex) (σ := {v}))
  suffices Continuous (fun p ↦ (closedStarConeOnVCFun K v p).val) from this.subtype_mk _
  rw [continuous_prod_iff_faceInclusion]; intro τ
  let σ : Finset ι := τ.val.image Subtype.val
  have hσ_lk : σ ∈ lk := PreAbstractSimplicialComplex.mem_vertexComplex.mp τ.property
  have hσv : insert v σ ∈ K := by
    rw [← mem_toPreAbstractSimplicialComplex]
    simpa only [Finset.union_singleton] using
      (PreAbstractSimplicialComplex.mem_link_nonempty.mp hσ_lk).2.2
  let g : unitInterval × StandardSimplex τ.val → StandardSimplex (insert v σ) := fun q ↦
    ⟨(1 - (q.1 : ℝ)) • Finsupp.mapDomain Subtype.val q.2.val + (q.1 : ℝ) • Finsupp.single v 1, by
      simpa only [Finset.coe_image, StandardSimplex.map_val] using
        (StandardSimplex.map q.2 Subtype.val).smul_add_single_mem v q.1⟩
  have hg : Continuous g := by
    apply continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
    have hmap_w : Continuous (fun q : unitInterval × StandardSimplex τ.val ↦
        (StandardSimplex.map q.2 (Subtype.val : lk.vertices → ι)).val w) :=
      ((continuous_apply w).comp
        ((continuous_induced_dom (f := fun z : StandardSimplex σ ↦ (z.val : ι → ℝ))).comp
          (StandardSimplex.continuous_map Subtype.val))).comp continuous_snd
    have ht : Continuous (fun q : unitInterval × StandardSimplex τ.val ↦ (q.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    refine ((((continuous_const (y := (1 : ℝ))).sub ht).mul hmap_w).add
      (ht.mul (continuous_const (y := (Finsupp.single v (1 : ℝ)) w)))).congr fun q ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, g,
      StandardSimplex.map_val, add_apply, smul_apply, smul_eq_mul]; rfl
  refine ((continuous_faceInclusion K ⟨insert v σ, hσv⟩).comp hg).congr fun q ↦ Subtype.ext ?_
  dsimp only [Function.comp_apply, closedStarConeOnVCFun]
  have hspec := (conePoint_mem_closedStar K v q.1
    (e_vc (faceInclusion lk.vertexComplex τ q.2)).val
    (e_vc (faceInclusion lk.vertexComplex τ q.2)).property).choose_spec
  rw [hspec, faceInclusion_val]
  simp only [g, e_vc, subcomplexPolyhedronHomeomorph_apply_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.coe_vertexComplexInclusion, faceInclusion_val]

private def closedStarConeMap [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    C(unitInterval ×
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization,
      K.closedStarRealization {v}) :=
  let e_vc := subcomplexPolyhedronHomeomorph
    (PreAbstractSimplicialComplex.link_le (K := K.toPreAbstractSimplicialComplex) (σ := {v}))
  (⟨closedStarConeOnVCFun K v, continuous_closedStarConeOnVCFun K v⟩ : C(_, _)).comp
    ((ContinuousMap.id unitInterval).prodMap
      (e_vc.symm.toContinuousMap.comp (linkHomeo K v).toContinuousMap))

private lemma closedStarConeMap_val [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (t : unitInterval)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    (closedStarConeMap K v (t, y)).val.val =
      (1 - (t : ℝ)) • (linkHomeo K v y).val.val + (t : ℝ) • Finsupp.single v 1 := by
  let e_vc := subcomplexPolyhedronHomeomorph
    (PreAbstractSimplicialComplex.link_le (K := K.toPreAbstractSimplicialComplex) (σ := {v}))
  refine (conePoint_mem_closedStar K v t (e_vc (e_vc.symm (linkHomeo K v y))).val
    (e_vc (e_vc.symm (linkHomeo K v y))).property).choose_spec.trans ?_
  rw [e_vc.apply_symm_apply]

private lemma closedStarConeMap_zero [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    closedStarConeMap K v (0, y) = linkToClosedStar K v y := by
  apply Subtype.ext; apply Subtype.ext; rw [closedStarConeMap_val, linkToClosedStar_val]; simp

private lemma closedStarConeMap_one [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    closedStarConeMap K v (1, y) = K.starApex v := by
  apply Subtype.ext; apply Subtype.ext; rw [closedStarConeMap_val, starApex_val, vertex_val]; simp

private def closedStarToSuspensionFun [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (x : K.closedStarRealization {v}) : TauCeti.UnreducedSuspension
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization :=
  if hx : x.val.val v < 1 then
    let y_geom := K.starLinkProjection v ⟨x.val,
        (K.mem_puncturedClosedStar v x.val).mpr ⟨x.property, hx⟩⟩
    TauCeti.UnreducedSuspension.mk (⟨x.val.val v, Realization.nonneg K x.val v, hx.le⟩,
      (linkHomeo K v).symm ⟨y_geom.val, (K.mem_geometricLink_iff v _).mp y_geom.property⟩)
  else TauCeti.UnreducedSuspension.south

private lemma closedStarToSuspensionFun_coneMap [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (v : ι) (t : unitInterval)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    closedStarToSuspensionFun K v (closedStarConeMap K v (t, y)) =
      TauCeti.UnreducedSuspension.mk (t, y) := by
  let e_lk := linkHomeo K v
  have he_v0 : (e_lk y).val.val v = 0 := by
    rw [PreAbstractSimplicialComplex.ambientHomeomorph_val]
    exact Finsupp.notMem_support_iff.mp
      (Finset.disjoint_singleton_right.mp (PreAbstractSimplicialComplex.mem_link.mp y.property).2.1)
  have hcoord_v : (closedStarConeMap K v (t, y)).val.val v = (t : ℝ) := by
    rw [closedStarConeMap_val, add_apply, smul_apply, smul_eq_mul, he_v0]; simp
  unfold closedStarToSuspensionFun
  by_cases ht : (t : ℝ) < 1
  · have hx : (closedStarConeMap K v (t, y)).val.val v < 1 := hcoord_v.trans_lt ht
    simp only [hx, ↓reduceDIte]
    refine congrArg TauCeti.UnreducedSuspension.mk (Prod.ext (Subtype.ext hcoord_v) ?_)
    apply e_lk.injective; rw [e_lk.apply_symm_apply]
    apply Subtype.ext; apply Subtype.ext; ext w; rw [starLinkProjection_apply]
    by_cases hwv : w = v
    · subst hwv; simp [he_v0]
    · simp only [hwv, ↓reduceIte]
      change (1 - (closedStarConeMap K v (t, y)).val.val v)⁻¹ *
        (closedStarConeMap K v (t, y)).val.val w = (e_lk y).val.val w
      rw [hcoord_v, closedStarConeMap_val, add_apply, smul_apply, smul_eq_mul,
        smul_apply, smul_eq_mul, Finsupp.single_apply]
      simp only [hwv, ↓reduceIte, mul_zero, add_zero, ← mul_assoc,
        inv_mul_cancel₀ (sub_pos.mpr ht).ne', one_mul]; rfl
  · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht)); subst ht1
    have hx : ¬ (closedStarConeMap K v (1, y)).val.val v < 1 := by simp [hcoord_v]
    simp only [hx, ↓reduceDIte, TauCeti.UnreducedSuspension.mk_one]

private lemma continuous_closedStarToSuspensionFun [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι) :
    Continuous (closedStarToSuspensionFun K v) := by
  let lk := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  let st := PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {v}
  let e_lk := linkHomeo K v
  let e_st : {x : K.Realization // x.val.support ∈ st} ≃ₜ K.closedStarRealization {v} :=
    Homeomorph.setCongr (s := {x : K.Realization | x.val.support ∈ st})
      (t := K.closedStarRealization {v}) (Set.ext fun _ ↦ K.mem_closedStarRealization.symm)
  rw [← e_st.comp_continuous_iff',
    continuous_subtype_iff_faceInclusion PreAbstractSimplicialComplex.closedStar_le]
  intro σ hσ; let τ : Finset ι := σ.erase v
  rcases τ.eq_empty_or_nonempty with hτ_empty | hτ_ne
  · have hσ_sub : σ ⊆ {v} := fun u hu ↦ Finset.mem_singleton.mpr <| by_contra fun huv ↦
      Finset.notMem_empty u (hτ_empty ▸ Finset.mem_erase.mpr ⟨huv, hu⟩)
    have hconst : ((closedStarToSuspensionFun K v ∘ e_st) ∘ fun z : StandardSimplex σ ↦
        ⟨faceInclusion K ⟨σ, PreAbstractSimplicialComplex.closedStar_le hσ⟩ z,
          support_faceInclusion_mem PreAbstractSimplicialComplex.closedStar_le hσ z⟩) =
        fun _ ↦ TauCeti.UnreducedSuspension.south := by
      funext z
      have hsupp : z.val.support ⊆ {v} := (StandardSimplex.support_subset z).trans hσ_sub
      have hzv : z.val v = 1 := by
        have hsum := StandardSimplex.sum_eq_one z
        rw [Finsupp.sum_of_support_subset z.val hsupp (fun _ r ↦ r) (fun _ _ ↦ rfl),
          Finset.sum_singleton] at hsum; exact hsum
      have hnot : ¬ (e_st ⟨faceInclusion K ⟨σ, PreAbstractSimplicialComplex.closedStar_le hσ⟩ z,
          support_faceInclusion_mem PreAbstractSimplicialComplex.closedStar_le hσ z⟩).val.val v <
          1 := by
        rw [not_lt, Homeomorph.setCongr_apply, Subtype.coe_mk, faceInclusion_val, hzv]
      dsimp only [Function.comp_apply, closedStarToSuspensionFun]; simp only [hnot, ↓reduceDIte]
    rw [hconst]; exact continuous_const
  · have hτ_lk : τ ∈ lk := PreAbstractSimplicialComplex.mem_link_nonempty.mpr
      ⟨hτ_ne, Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ),
        (K.isRelLowerSet_faces (PreAbstractSimplicialComplex.mem_closedStar_nonempty.mp hσ).2).2
          (Finset.union_subset_union (Finset.erase_subset v σ) Subset.rfl)
          (hτ_ne.mono Finset.subset_union_left)⟩
    have hσ_ins : σ ⊆ insert v τ := fun u hu ↦
      if huv : u = v then huv ▸ Finset.mem_insert_self v τ
      else Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)
    have hins_st : insert v τ ∈ st := PreAbstractSimplicialComplex.mem_closedStar_nonempty.mpr
      ⟨Finset.insert_nonempty v τ, by
        rw [show insert v τ ∪ {v} = τ ∪ {v} by ext w; simp]
        exact (PreAbstractSimplicialComplex.mem_link_nonempty.mp hτ_lk).2.2⟩
    let π_τ : unitInterval × StandardSimplex τ → StandardSimplex (insert v τ) := fun p ↦
      ⟨(1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • Finsupp.single v 1,
        by simpa only [Finset.coe_image] using p.2.smul_add_single_mem v p.1⟩
    have hπ_cont : Continuous π_τ := by
      apply continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
      have hy : Continuous (fun p : unitInterval × StandardSimplex τ ↦ p.2.val w) :=
        ((continuous_apply w).comp
          (continuous_induced_dom (f := fun y : StandardSimplex τ ↦ (y.val : ι → ℝ)))).comp
          continuous_snd
      have ht : Continuous (fun p : unitInterval × StandardSimplex τ ↦ (p.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      exact ((((continuous_const (y := (1 : ℝ))).sub ht).mul hy).add
        (ht.mul (continuous_const (y := (Finsupp.single v (1 : ℝ)) w)))).congr fun p ↦ by
          simp [π_τ, Finsupp.single_apply]
    have hπ_surj : Function.Surjective π_τ := by
      intro z; by_cases hzv : z.val v < 1
      · let y_vec : ι →₀ ℝ := (1 - z.val v)⁻¹ • z.val.erase v
        have hy_mem :
            y_vec ∈ convexHull ℝ ((fun w ↦ Finsupp.single w (1 : ℝ)) '' (τ : Set ι)) := by
          rw [mem_standardSimplex_iff]; refine ⟨fun w ↦ ?_, ?_, ?_⟩
          · dsimp only [y_vec]; rw [smul_apply, smul_eq_mul]
            refine mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hzv).le) ?_
            by_cases hwv : w = v
            · simp [hwv]
            · simpa [Finsupp.erase_ne hwv] using StandardSimplex.nonneg z w
          · have hsum := Finsupp.add_sum_erase' z.val v (fun _ r ↦ r) (fun _ ↦ rfl)
            rw [StandardSimplex.sum_eq_one z] at hsum; dsimp only [y_vec]
            rw [Finsupp.sum_smul_index' (by simp)]; simp only [smul_eq_mul, ← Finsupp.mul_sum]
            rw [show (z.val.erase v).sum (fun _ r ↦ r) = 1 - z.val v by linarith,
              inv_mul_cancel₀ (sub_pos.mpr hzv).ne']
          · refine Finsupp.support_smul.trans fun w hw ↦ ?_
            rw [Finsupp.support_erase, Finset.mem_erase] at hw
            exact (Finset.mem_insert.mp (StandardSimplex.support_subset z hw.2)).resolve_left hw.1
        refine ⟨(⟨z.val v, StandardSimplex.nonneg z v, hzv.le⟩,
          ⟨y_vec, by simpa only [Finset.coe_image] using hy_mem⟩), Subtype.ext ?_⟩
        ext w; simp only [π_τ, y_vec, add_apply, smul_apply, smul_eq_mul,
          Finsupp.single_apply]
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [hwv, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hzv).ne']
      · obtain ⟨u₀, hu₀⟩ := hτ_ne
        have hle1 : z.val v ≤ 1 := by
          have hle := Realization.le_one K
            (faceInclusion K ⟨insert v τ, PreAbstractSimplicialComplex.closedStar_le hins_st⟩ z) v
          simpa only [faceInclusion_val] using hle
        have hzv1 : z.val v = 1 := le_antisymm hle1 (not_lt.mp hzv)
        have hz_eq : z.val = Finsupp.single v 1 := by
          have hval := (Realization.eq_vertex_iff K
            (faceInclusion K ⟨insert v τ, PreAbstractSimplicialComplex.closedStar_le hins_st⟩ z)
            v).mpr (by simpa only [faceInclusion_val] using hzv1)
          simpa only [faceInclusion_val, vertex_val] using congrArg Subtype.val hval
        have hu₀_mem : Finsupp.single u₀ (1 : ℝ) ∈
            convexHull ℝ ((fun w ↦ Finsupp.single w (1 : ℝ)) '' (τ : Set ι)) :=
          subset_convexHull ℝ _ ⟨u₀, hu₀, rfl⟩
        exact ⟨(1, ⟨Finsupp.single u₀ 1, by simpa only [Finset.coe_image] using hu₀_mem⟩),
          Subtype.ext (by simp [π_τ, hz_eq])⟩
    have hπ_quot : Topology.IsQuotientMap π_τ := hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
    let jSub : StandardSimplex τ → {x : K.Realization // x.val.support ∈ lk} := fun y ↦
      ⟨faceInclusion K ⟨τ, PreAbstractSimplicialComplex.link_le hτ_lk⟩ y,
        support_faceInclusion_mem PreAbstractSimplicialComplex.link_le hτ_lk y⟩
    let j_τ : C(StandardSimplex τ, lk.Realization) :=
      (⟨e_lk.symm, e_lk.symm.continuous⟩ : C(_, _)).comp ⟨jSub,
        (continuous_faceInclusion K ⟨τ, PreAbstractSimplicialComplex.link_le hτ_lk⟩).subtype_mk _⟩
    let g_ins : StandardSimplex (insert v τ) → TauCeti.UnreducedSuspension lk.Realization :=
      (closedStarToSuspensionFun K v ∘ e_st) ∘ fun z ↦
        ⟨faceInclusion K ⟨insert v τ, PreAbstractSimplicialComplex.closedStar_le hins_st⟩ z,
          support_faceInclusion_mem PreAbstractSimplicialComplex.closedStar_le hins_st z⟩
    have hg_ins_cont : Continuous g_ins := by
      rw [hπ_quot.continuous_iff]
      refine (TauCeti.UnreducedSuspension.mk.continuous.comp
        (continuous_fst.prodMk (j_τ.continuous.comp continuous_snd))).congr fun p ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← closedStarToSuspensionFun_coneMap K v p.1 (j_τ p.2)]
      dsimp only [g_ins, Function.comp_apply]; congr 1
      apply Subtype.ext; apply Subtype.ext
      rw [closedStarConeMap_val, Homeomorph.setCongr_apply, faceInclusion_val]
      have he_j : (e_lk (j_τ p.2)).val.val = p.2.val :=
        (congrArg (fun q : {x : K.Realization // x.val.support ∈ lk} ↦ q.val.val)
          (e_lk.apply_symm_apply (jSub p.2))).trans
          (faceInclusion_val K ⟨τ, PreAbstractSimplicialComplex.link_le hτ_lk⟩ p.2)
      rw [he_j]
    let inc_σ : StandardSimplex σ → StandardSimplex (insert v τ) := fun z ↦
      ⟨z.val, by
        have hz := z.property; simp only [Finset.coe_image] at hz ⊢
        exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hσ_ins)) hz⟩
    have hinc_cont : Continuous inc_σ := continuous_induced_rng.mpr continuous_induced_dom
    refine (hg_ins_cont.comp hinc_cont).congr fun z ↦ ?_
    dsimp only [Function.comp_apply, g_ins]; congr 1
    apply Subtype.ext; apply Subtype.ext
    exact (faceInclusion_val K ⟨insert v τ, PreAbstractSimplicialComplex.closedStar_le hins_st⟩
      (inc_σ z)).trans
      (faceInclusion_val K ⟨σ, PreAbstractSimplicialComplex.closedStar_le hσ⟩ z).symm

private def closedStarToSuspension [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    C(K.closedStarRealization {v},
      TauCeti.UnreducedSuspension
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :=
  ⟨closedStarToSuspensionFun K v, continuous_closedStarToSuspensionFun K v⟩

private lemma closedStarToSuspension_starApex [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (v : ι) : closedStarToSuspension K v (K.starApex v) = TauCeti.UnreducedSuspension.south := by
  change closedStarToSuspensionFun K v (K.starApex v) = _; unfold closedStarToSuspensionFun
  have hnot : ¬ (K.starApex v).val.val v < 1 := by simp [starApex_val]
  simp only [hnot, ↓reduceDIte]

private lemma closedStarToSuspension_linkToClosedStar [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι)
    (y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    closedStarToSuspension K v (linkToClosedStar K v y) = TauCeti.UnreducedSuspension.north := by
  rw [← closedStarConeMap_zero K v y]
  exact (closedStarToSuspensionFun_coneMap K v 0 y).trans (TauCeti.UnreducedSuspension.mk_zero y)

private lemma exists_coneMap_eq_of_lt [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (x : K.closedStarRealization {v}) (hx : x.val.val v < 1) :
    ∃ y : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization,
      x = closedStarConeMap K v (⟨x.val.val v, Realization.nonneg K x.val v, hx.le⟩, y) ∧
        closedStarToSuspension K v x =
          TauCeti.UnreducedSuspension.mk
              (⟨x.val.val v, Realization.nonneg K x.val v, hx.le⟩, y) := by
  let e_lk := linkHomeo K v
  let p : K.puncturedClosedStar v :=
    ⟨x.val, (K.mem_puncturedClosedStar v x.val).mpr ⟨x.property, hx⟩⟩
  let y_geom := K.starLinkProjection v p
  let y := e_lk.symm ⟨y_geom.val, (K.mem_geometricLink_iff v _).mp y_geom.property⟩
  let t : unitInterval := ⟨x.val.val v, Realization.nonneg K x.val v, hx.le⟩
  have heq : x = closedStarConeMap K v (t, y) := by
    apply Subtype.ext; apply Subtype.ext; rw [closedStarConeMap_val]
    rw [congrArg (fun q ↦ q.val.val) (e_lk.apply_symm_apply _)]; ext w
    simp only [add_apply, smul_apply, smul_eq_mul, Finsupp.single_apply,
      y_geom, starLinkProjection_apply, p, t]
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hx).ne']
  exact ⟨y, heq, (congrArg (closedStarToSuspension K v) heq).trans
    (closedStarToSuspensionFun_coneMap K v t y)⟩

private lemma isPushout_wedgeSum_const [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)
    (d₀ : (K.restrict ({v}ᶜ : Set ι)).Realization) :
    let : ∀ b : Bool, TopologicalSpace (binaryWedgeFamily (K.restrict ({v}ᶜ : Set ι)).Realization
      (UnreducedSuspension (PreAbstractSimplicialComplex.link
        K.toPreAbstractSimplicialComplex {v}).Realization) b) := binaryWedgeTopology
    let p := binaryWedgeBase d₀ (UnreducedSuspension.north : UnreducedSuspension
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization)
    IsPushout (TopCat.ofHom (linkToClosedStar K v)) (TopCat.ofHom (ContinuousMap.const _ d₀))
      (TopCat.ofHom ((WedgeSum.incl p true).comp (closedStarToSuspension K v)))
      (TopCat.ofHom (WedgeSum.incl p false)) := by
  let D := (K.restrict ({v}ᶜ : Set ι)).Realization
  let S := UnreducedSuspension
    (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization
  let : ∀ b : Bool, TopologicalSpace (binaryWedgeFamily D S b) := binaryWedgeTopology
  let p := binaryWedgeBase d₀ (UnreducedSuspension.north : S)
  let j₁ : TopCat.of (K.closedStarRealization {v}) ⟶ TopCat.of (WedgeSum p) :=
    TopCat.ofHom ((WedgeSum.incl p true).comp (closedStarToSuspension K v))
  let k₁ : TopCat.of D ⟶ TopCat.of (WedgeSum p) := TopCat.ofHom (WedgeSum.incl p false)
  have hw : TopCat.ofHom (linkToClosedStar K v) ≫ j₁ =
      TopCat.ofHom (ContinuousMap.const _ d₀) ≫ k₁ := by
    ext y; change WedgeSum.incl p true (closedStarToSuspension K v (linkToClosedStar K v y)) =
      WedgeSum.incl p false d₀
    rw [closedStarToSuspension_linkToClosedStar]
    exact (WedgeSum.incl_apply_self (x := p) true).trans
      (WedgeSum.incl_apply_self (x := p) false).symm
  let fSusp (s : PushoutCocone (TopCat.ofHom (linkToClosedStar K v))
      (TopCat.ofHom (ContinuousMap.const _ d₀))) : C(S, s.pt) :=
    UnreducedSuspension.desc (s.inr.hom d₀) (s.inl.hom (K.starApex v))
      (s.inl.hom.comp (closedStarConeMap K v))
      (fun y ↦ by rw [ContinuousMap.comp_apply, closedStarConeMap_zero]; exact
        ConcreteCategory.congr_hom s.condition y)
      (fun y ↦ by rw [ContinuousMap.comp_apply, closedStarConeMap_one])
  let fFam (s : PushoutCocone (TopCat.ofHom (linkToClosedStar K v))
      (TopCat.ofHom (ContinuousMap.const _ d₀))) : ∀ b : Bool, C(binaryWedgeFamily D S b, s.pt) :=
    fun b ↦ match b with | false => s.inr.hom | true => fSusp s
  have hfFam (s : PushoutCocone (TopCat.ofHom (linkToClosedStar K v))
      (TopCat.ofHom (ContinuousMap.const _ d₀))) (b : Bool) : fFam s b (p b) = s.inr.hom d₀ := by
    cases b with | false => rfl | true => exact UnreducedSuspension.desc_north _ _ _ _ _
  let descMap (s : PushoutCocone (TopCat.ofHom (linkToClosedStar K v))
      (TopCat.ofHom (ContinuousMap.const _ d₀))) : TopCat.of (WedgeSum p) ⟶ s.pt :=
    TopCat.ofHom (WedgeSum.lift (fFam s) (s.inr.hom d₀) (hfFam s))
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw descMap
    (fun s ↦ by
      ext x; rw [ConcreteCategory.comp_apply]
      change WedgeSum.lift (fFam s) (s.inr.hom d₀) (hfFam s)
        (WedgeSum.incl p true (closedStarToSuspension K v x)) = s.inl.hom x
      rw [WedgeSum.lift_incl]; change fSusp s (closedStarToSuspension K v x) = s.inl.hom x
      by_cases hx : x.val.val v < 1
      · obtain ⟨y, hxeq, hqeq⟩ := exists_coneMap_eq_of_lt K v x hx
        rw [hqeq]; dsimp only [fSusp]
        rw [UnreducedSuspension.desc_mk, ContinuousMap.comp_apply, ← hxeq]
      · rw [eq_starApex_of_not_lt K v hx, closedStarToSuspension_starApex]
        dsimp only [fSusp]; rw [UnreducedSuspension.desc_south])
    (fun s ↦ by
      ext d; rw [ConcreteCategory.comp_apply]
      change WedgeSum.lift (fFam s) (s.inr.hom d₀) (hfFam s) (WedgeSum.incl p false d) = s.inr.hom d
      rw [WedgeSum.lift_incl])
    fun s m hm₁ hm₂ ↦ ?_)
  have hm_base : m.hom (WedgeSum.base p) = (descMap s).hom (WedgeSum.base p) := by
    have hd : m.hom (WedgeSum.base p) = s.inr.hom d₀ := by
      rw [← WedgeSum.incl_apply_self (x := p) false]; exact ConcreteCategory.congr_hom hm₂ d₀
    exact hd.trans (WedgeSum.lift_base (fFam s) (s.inr.hom d₀) (hfFam s)).symm
  refine TopCat.hom_ext (WedgeSum.hom_ext hm_base fun b ↦ ?_)
  cases b with
  | false =>
    ext d; have hd : m.hom (WedgeSum.incl p false d) = s.inr.hom d :=
      ConcreteCategory.congr_hom hm₂ d
    rw [ContinuousMap.comp_apply, hd]
    change s.inr.hom d = WedgeSum.lift (fFam s) (s.inr.hom d₀) (hfFam s) (WedgeSum.incl p false d)
    rw [WedgeSum.lift_incl]
  | true =>
    refine UnreducedSuspension.continuousMap_ext ?_ ?_ fun q ↦ ?_
    · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
      have hn : WedgeSum.incl p true UnreducedSuspension.north = WedgeSum.base p :=
        WedgeSum.incl_apply_self (x := p) true
      rw [hn, hm_base]
    · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        show (descMap s).hom = WedgeSum.lift (fFam s) (s.inr.hom d₀) (hfFam s) from rfl,
        WedgeSum.lift_incl]
      change _ = fSusp s UnreducedSuspension.south; dsimp only [fSusp]
      rw [UnreducedSuspension.desc_south, ← closedStarToSuspension_starApex K v]
      exact ConcreteCategory.congr_hom hm₁ (K.starApex v)
    · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        show (descMap s).hom = WedgeSum.lift (fFam s) (s.inr.hom d₀) (hfFam s) from rfl,
        WedgeSum.lift_incl]
      change _ = fSusp s (UnreducedSuspension.mk q); dsimp only [fSusp]
      rw [UnreducedSuspension.desc_mk, ContinuousMap.comp_apply,
        ← show closedStarToSuspension K v (closedStarConeMap K v q) =
          UnreducedSuspension.mk q from closedStarToSuspensionFun_coneMap K v q.1 q.2]
      exact ConcreteCategory.congr_hom hm₁ (closedStarConeMap K v q)

/-- **Link–Deletion Wedge Theorem (pointed form)**: for any abstract simplicial complex `K`, vertex
`v : ι`, and basepoint `d₀ : (K.restrict ({v}ᶜ)).Realization`, if `K.linkToRestrictCompl v` is
homotopic to `ContinuousMap.const _ d₀`, then `K.Realization` is homotopy equivalent to the binary
wedge sum of `((K.restrict ({v}ᶜ)).Realization, d₀)` and
`(UnreducedSuspension (link K {v}).Realization, north)`. -/
theorem nonempty_homotopyEquiv_wedge_of_link_homotopic_const [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {v : ι} {d₀ : (K.restrict ({v}ᶜ : Set ι)).Realization}
    (hnull : (K.linkToRestrictCompl v).Homotopic (ContinuousMap.const _ d₀)) :
    Nonempty (K.Realization ≃ₕ BinaryWedgeSum d₀
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
          {v}).Realization)) := by
  let : ∀ b : Bool, TopologicalSpace (binaryWedgeFamily (K.restrict ({v}ᶜ : Set ι)).Realization
      (UnreducedSuspension (PreAbstractSimplicialComplex.link
        K.toPreAbstractSimplicialComplex {v}).Realization) b) := binaryWedgeTopology
  obtain ⟨H⟩ := hnull
  obtain ⟨φ, ψ, _, _, hφψ, hψφ⟩ := IsPushout.exists_homotopicRel_id_of_homotopy
    (isPushout_realization_link_closedStar_restrictCompl K v) (isPushout_wedgeSum_const K v d₀)
    (isClosedEmbedding_linkToClosedStar K v).isEmbedding
    (hasHomotopyExtensionProperty_range_linkToClosedStar K v) H
  let e : K.Realization ≃ₕ WedgeSum (binaryWedgeBase d₀ (UnreducedSuspension.north :
      UnreducedSuspension (PreAbstractSimplicialComplex.link
        K.toPreAbstractSimplicialComplex {v}).Realization)) :=
    { toFun := φ.hom
      invFun := ψ.hom
      left_inv := by simpa only [TopCat.hom_comp] using hφψ.homotopic
      right_inv := by simpa only [TopCat.hom_comp] using hψφ.homotopic }
  exact ⟨e⟩

/-- **Link–Deletion Wedge Theorem (`Nullhomotopic` form)**: if `K.linkToRestrictCompl v` is
nullhomotopic, then there exists `d₀ : (K.restrict ({v}ᶜ)).Realization` such that `K.Realization` is
homotopy equivalent to `BinaryWedgeSum d₀ UnreducedSuspension.north`. -/
theorem exists_homotopyEquiv_wedge_of_link_nullhomotopic [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {v : ι} (hnull : (K.linkToRestrictCompl v).Nullhomotopic) :
    ∃ d₀ : (K.restrict ({v}ᶜ : Set ι)).Realization,
      Nonempty (K.Realization ≃ₕ BinaryWedgeSum d₀
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization)) :=
  let ⟨d₀, hd₀⟩ := hnull; ⟨d₀, nonempty_homotopyEquiv_wedge_of_link_homotopic_const hd₀⟩

/-- **Contractible-Link Vertex Removal**: if `(link K {v}).Realization` is contractible, then
`K.Realization` is homotopy equivalent to `(K.restrict ({v}ᶜ)).Realization`. -/
theorem nonempty_homotopyEquiv_restrict_compl_of_contractible_link [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {v : ι}
    (hc : ContractibleSpace
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization) :
    Nonempty (K.Realization ≃ₕ (K.restrict ({v}ᶜ : Set ι)).Realization) := by
  obtain ⟨y₀, hy₀⟩ := (contractible_iff_id_nullhomotopic _).mp hc
  let d₀ := K.linkToRestrictCompl v y₀
  have hnull : (K.linkToRestrictCompl v).Homotopic (ContinuousMap.const _ d₀) := by
    simpa only [ContinuousMap.comp_id, ContinuousMap.comp_const] using
      (ContinuousMap.Homotopic.refl (K.linkToRestrictCompl v)).comp hy₀
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_wedge_of_link_homotopic_const hnull
  obtain ⟨H_susp⟩ := exists_homotopyRel_north_of_contractibleSpace
    (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization
  exact ⟨e₁.trans (homotopyEquivLeftOfHomotopyRel d₀ H_susp)⟩

private lemma map_restrict_neighborSet_eq_link [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) (v : ι) :
    (K.restrict (K.oneSkeleton.neighborSet v)).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype (· ∈ K.oneSkeleton.neighborSet v)) =
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} := by
  let _ : DecidablePred (· ∈ K.oneSkeleton.neighborSet v) := Classical.decPred _
  apply SetLike.ext; intro σ
  rw [PreAbstractSimplicialComplex.mem_map_iff, PreAbstractSimplicialComplex.mem_link,
    Finset.disjoint_singleton_right]
  refine ⟨fun ⟨τ, hτ, hEq⟩ ↦ ?_, fun ⟨hσ, hvσ, hσv⟩ ↦ ?_⟩
  · rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff] at hτ
    have hcoe_eq : (Subtype.val '' (τ : Set (K.oneSkeleton.neighborSet v)) : Set ι) = σ := by
      simpa only [Finset.coe_image, Function.Embedding.coe_subtype] using
        congrArg (fun s : Finset ι ↦ (s : Set ι)) hEq
    have hσK : σ ∈ K := by
      have hcoe : (σ : Set ι) =
          ((@Finset.image _ _ (Classical.decEq ι) Subtype.val τ : Finset ι) : Set ι) := by
        rw [@Finset.coe_image _ _ (Classical.decEq ι), hcoe_eq]
      exact Finset.coe_inj.mp hcoe ▸ hτ
    have hsub : ∀ u ∈ σ, K.oneSkeleton.Adj v u := fun u hu ↦ by
      obtain ⟨w, _, rfl⟩ : u ∈ (Subtype.val '' (τ : Set (K.oneSkeleton.neighborSet v)) : Set ι) :=
        hcoe_eq.symm ▸ hu
      exact w.property
    refine ⟨mem_toPreAbstractSimplicialComplex.mpr hσK,
      fun hvτ ↦ K.oneSkeleton.loopless.irrefl v (hsub v hvτ),
      mem_toPreAbstractSimplicialComplex.mpr ?_⟩
    rw [Finset.union_singleton]
    refine isFlag_mem_of_clique hflag (Finset.insert_nonempty v σ) fun x hx y hy hne ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hxσ <;> rcases Finset.mem_insert.mp hy with rfl | hyσ
    · exact (hne rfl).elim
    · exact hsub y hyσ
    · exact (hsub x hxσ).symm
    · exact oneSkeleton_adj_of_mem hσK hxσ hyσ hne
  · rw [mem_toPreAbstractSimplicialComplex] at hσ hσv
    have hsub : ∀ u ∈ σ, u ∈ K.oneSkeleton.neighborSet v := fun u hu ↦ by
      rw [Finset.union_singleton] at hσv
      exact oneSkeleton_adj_of_mem hσv (Finset.mem_insert_self v σ)
        (Finset.mem_insert_of_mem hu) (fun hvu ↦ hvσ (hvu ▸ hu))
    let τ : Finset (K.oneSkeleton.neighborSet v) := σ.subtype (· ∈ K.oneSkeleton.neighborSet v)
    have hτ_set : (Subtype.val '' (τ : Set (K.oneSkeleton.neighborSet v)) : Set ι) = σ := by
      ext u; simp only [τ, Set.mem_image, Finset.mem_coe, Finset.mem_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hu, rfl⟩ ↦ hu, fun hu ↦ ⟨u, hsub u hu, hu, rfl⟩⟩
    have hτ_img : τ.image (Function.Embedding.subtype (· ∈ K.oneSkeleton.neighborSet v)) = σ :=
      Finset.coe_inj.mp (by
        simpa only [Finset.coe_image, Function.Embedding.coe_subtype] using hτ_set)
    have hτ_img_cl : @Finset.image _ _ (Classical.decEq ι) Subtype.val τ = σ :=
      Finset.coe_inj.mp (by rw [@Finset.coe_image _ _ (Classical.decEq ι), hτ_set])
    refine ⟨τ, ?_, hτ_img⟩
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff, hτ_img_cl]; exact hσ

/-- **Flag Link Homeomorphism**: when `K` is a flag complex, `(link K {v}).Realization` is
canonically homeomorphic to `(K.restrict (K.oneSkeleton.neighborSet v)).Realization`. -/
def IsFlag.linkRealizationHomeomorphRestrictNeighborSet [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) (v : ι) :
    (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).Realization ≃ₜ
      (K.restrict (K.oneSkeleton.neighborSet v)).Realization :=
  let P := (K.restrict (K.oneSkeleton.neighborSet v)).toPreAbstractSimplicialComplex
  ((PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
    {v}).ambientHomeomorph (PreAbstractSimplicialComplex.le_top _)
    PreAbstractSimplicialComplex.link_le).trans
    (P.realizationRelabelingHomeomorph
      (Function.Embedding.subtype (· ∈ K.oneSkeleton.neighborSet v))
      (map_restrict_neighborSet_eq_link hflag v) rfl PreAbstractSimplicialComplex.link_le).symm

/-- **Flag Contractible-Neighborhood Vertex Removal**: if `K` is a flag complex and
`(K.restrict (K.oneSkeleton.neighborSet v)).Realization` is contractible, then `K.Realization` is
homotopy equivalent to `(K.restrict ({v}ᶜ)).Realization` (with no `[DecidableEq ι]` needed). -/
theorem IsFlag.nonempty_homotopyEquiv_restrict_compl_of_contractible
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) {v : ι}
    (hc : ContractibleSpace (K.restrict (K.oneSkeleton.neighborSet v)).Realization) :
    Nonempty (K.Realization ≃ₕ (K.restrict ({v}ᶜ : Set ι)).Realization) := by
  classical
  exact nonempty_homotopyEquiv_restrict_compl_of_contractible_link
    (hflag.linkRealizationHomeomorphRestrictNeighborSet v).contractibleSpace

/-- **Flag Contractible-Neighborhood Vertex Removal on Restrictions**: if `K` is a flag complex,
`v ∈ S`, and `(K.restrict {z ∈ S | K.oneSkeleton.Adj v z}).Realization` is contractible, then
`(K.restrict S).Realization` is homotopy equivalent to `(K.restrict (S \ {v})).Realization`. -/
theorem IsFlag.nonempty_homotopyEquiv_restrict_diff_singleton_of_contractible
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) {S : Set ι} {v : ι} (hv : v ∈ S)
    (hc : ContractibleSpace (K.restrict {z ∈ S | K.oneSkeleton.Adj v z}).Realization) :
    Nonempty ((K.restrict S).Realization ≃ₕ (K.restrict (S \ {v})).Realization) := by
  classical
  let vS : S := ⟨v, hv⟩
  let eN : ((K.restrict S).restrict ((K.restrict S).oneSkeleton.neighborSet vS)).Realization ≃ₜ
      (K.restrict {z ∈ S | K.oneSkeleton.Adj v z}).Realization :=
    restrictRestrictHomeomorphOfEquiv K
      { toFun := fun u ↦ ⟨u.val.val, u.val.property, by
          let wS : S := u.val
          have hadj : (K.restrict S).oneSkeleton.Adj vS wS := u.property
          rwa [oneSkeleton_restrict, SimpleGraph.induce_adj] at hadj⟩
        invFun := fun z ↦ ⟨⟨z.val, z.property.1⟩, by
          change (K.restrict S).oneSkeleton.Adj vS ⟨z.val, z.property.1⟩
          rw [oneSkeleton_restrict, SimpleGraph.induce_adj]; exact z.property.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } fun _ ↦ rfl
  obtain ⟨e₁⟩ := (hflag.restrict S).nonempty_homotopyEquiv_restrict_compl_of_contractible
    (v := vS) eN.contractibleSpace
  exact ⟨e₁.trans (restrictComplDiffSingletonHomeomorph K hv).toHomotopyEquiv⟩
end LinkDeletionWedge

/-! ### 4. Infinite Simplicial Complex Contractibility from Subcomplex Exhaustion -/

section ExhaustionContractibility
variable {ι : Type u}

/-- Every weak geometric realization `K.Realization` has `CWType`. -/
theorem cwType_realization (K : AbstractSimplicialComplex ι) :
    TauCeti.CWType K.Realization := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := realizationCWComplex K
  exact TauCeti.CWType.of_cwComplex_univ (Realization K)

/-- **Whitehead contractibility for simplicial realizations**: if `K.Realization` satisfies
`TopologicalSpace.IsConnBelow m K.Realization` for all `m : ℕ`, then it is contractible. -/
theorem contractibleSpace_realization_of_forall_isConnBelow (K : AbstractSimplicialComplex ι)
    (hconn : ∀ m : ℕ, TopologicalSpace.IsConnBelow m K.Realization) :
    ContractibleSpace K.Realization := by
  have : TauCeti.CWType K.Realization := K.cwType_realization
  obtain ⟨⟨x₀⟩, _⟩ := (TopologicalSpace.isConnBelow_one_iff K.Realization).mp (hconn 1)
  exact TauCeti.contractibleSpace_of_subsingleton_homotopyGroup x₀ fun n ↦
    (hconn (n + 2)).2 x₀ (n + 1) (Nat.lt_succ_self (n + 1))

/-- **Subcomplex exhaustion contractibility**: if `ι` is nonempty and every finite subset
`F : Finset ι` lies in some `S : Set ι` with `(K.restrict S).Realization` contractible, then
`K.Realization` is contractible. -/
theorem contractibleSpace_realization_of_forall_finset_subset_contractible [Nonempty ι]
    (K : AbstractSimplicialComplex ι)
    (h : ∀ F : Finset ι, ∃ S : Set ι, (F : Set ι) ⊆ S ∧
      ContractibleSpace (K.restrict S).Realization) :
    ContractibleSpace K.Realization := by
  classical
  have _ : Nonempty K.Realization := ⟨K.vertex (Classical.arbitrary ι)⟩
  refine K.contractibleSpace_realization_of_forall_isConnBelow fun m ↦
    TopologicalSpace.isConnBelow_of_forall_nullhomotopic_inclusion (fun C hC ↦ ?_) m
  let incC : C(C, K.Realization) := ⟨Subtype.val, continuous_subtypeVal⟩
  change incC.Nullhomotopic
  obtain ⟨F, g, hg⟩ := K.exists_finite_restrict_factorization incC
    (by simpa only [incC, ContinuousMap.coe_mk, Subtype.range_coe] using hC)
  obtain ⟨S, hFS, hcS⟩ := h F
  obtain ⟨s₀, hs₀⟩ := (contractible_iff_id_nullhomotopic _).mp hcS
  let ιS := K.restrictInclusion S; let ιFS := K.restrictInclusionOfSubset hFS
  rw [show incC = ιS.realizationMap.comp (ιFS.realizationMap.comp g) by
    rw [← hg, ← K.restrictInclusion_comp_restrictInclusionOfSubset hFS,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ContinuousMap.comp_assoc]]
  have hnull_FS : (ιFS.realizationMap.comp g).Homotopic (ContinuousMap.const C s₀) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      hs₀.comp (ContinuousMap.Homotopic.refl (ιFS.realizationMap.comp g))
  exact ⟨ιS.realizationMap s₀, by simpa only [ContinuousMap.comp_const] using
    (ContinuousMap.Homotopic.refl ιS.realizationMap).comp hnull_FS⟩
end ExhaustionContractibility

/-! ### 5. Concrete Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- The `3`-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
@[expose] def dominationPathGraphThree : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j : Fin 3 ↦ (i : ℕ) + 1 = (j : ℕ)

/-- Definitional equation for `AbstractSimplicialComplex.dominationPathGraphThree`. -/
lemma dominationPathGraphThree_def :
    dominationPathGraphThree =
      SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i : ℕ) + 1 = (j : ℕ)) := rfl

/-- Positive `[Nontrivial]` witness: in `dominationPathGraphThree.cliqueComplex` on `Fin 3`,
the leaf vertex `0` is dominated by the central vertex `1`. -/
theorem isDominatedBy_zero_one_dominationPathGraphThree :
    dominationPathGraphThree.cliqueComplex.IsDominatedBy 0 1 := by
  refine (SimpleGraph.isFlag_cliqueComplex
    dominationPathGraphThree).isDominatedBy_of_closedNeighborhood_subset (by decide) fun u hu ↦ ?_
  rw [mem_closedNeighborhood_iff, SimpleGraph.oneSkeleton_cliqueComplex] at hu ⊢
  fin_cases u <;> simp_all [dominationPathGraphThree]

/-- Negative `[Nontrivial]` witness: in `dominationPathGraphThree.cliqueComplex` on `Fin 3`, the
central vertex `1` is not dominated by the leaf vertex `0`. -/
theorem not_isDominatedBy_one_zero_dominationPathGraphThree :
    ¬ dominationPathGraphThree.cliqueComplex.IsDominatedBy 1 0 := fun h ↦ by
  have h12 : (2 : Fin 3) ∈ dominationPathGraphThree.cliqueComplex.closedNeighborhood 1 := by
    rw [mem_closedNeighborhood_iff, SimpleGraph.oneSkeleton_cliqueComplex]
    exact Or.inr ⟨by decide, Or.inl (by decide)⟩
  have h02 := h.closedNeighborhood_subset h12
  rw [mem_closedNeighborhood_iff, SimpleGraph.oneSkeleton_cliqueComplex] at h02
  rcases h02 with hEq | hadj
  · exact absurd hEq (by decide)
  · simp [dominationPathGraphThree] at hadj
end Witnesses
end AbstractSimplicialComplex

namespace SimpleGraph
section CycleFourDominationWitness

/-- Negative `[Nontrivial]` witness: in the flag complex `(cycleGraph 4).cliqueComplex` on `Fin 4`,
no vertex dominates any other vertex. -/
theorem not_isDominatedBy_cliqueComplex_cycleGraph_four (a b : Fin 4) :
    ¬ (cycleGraph 4).cliqueComplex.IsDominatedBy a b := fun h ↦ by
  have hab := h.ne
  have hmem : ∀ u : Fin 4,
      (u = a ∨ (cycleGraph 4).Adj a u) → (u = b ∨ (cycleGraph 4).Adj b u) := fun u hu ↦ by
    have hu' : u ∈ (cycleGraph 4).cliqueComplex.closedNeighborhood a := by
      rwa [AbstractSimplicialComplex.mem_closedNeighborhood_iff, oneSkeleton_cliqueComplex]
    have hb' := h.closedNeighborhood_subset hu'
    rwa [AbstractSimplicialComplex.mem_closedNeighborhood_iff, oneSkeleton_cliqueComplex] at hb'
  clear h; revert a b hab hmem; decide
end CycleFourDominationWitness
end SimpleGraph
