module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced Forests and the Induced Forest Number

This file develops reusable theory for induced forests (`PaperLib.SimpleGraph.IsInducedForest`)
and the induced forest number (`PaperLib.SimpleGraph.inducedForestNum`) on canonical `SimpleGraph`
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): hereditary and
antimonotonicity laws, complement duality with feedback vertex sets and `feedbackVertexNum`,
additive splitting across component-closed vertex subsets, the finite forest Euler--component
identity, the independent component-transversal bound (attained by maximum independent sets), and
exact evaluations on empty, complete, path, and cycle graphs.

## Main definitions

- `PaperLib.SimpleGraph.IsInducedForest`: predicate asserting that a vertex subset induces an
  acyclic subgraph.
- `PaperLib.SimpleGraph.inducedForestNum`: supremum of cardinalities of finite induced forests of
  a simple graph.

## Main results

- **Induced forest predicate & permanence**: `PaperLib.SimpleGraph.isInducedForest_def`,
  `PaperLib.SimpleGraph.isInducedForest_iff`,
  `PaperLib.SimpleGraph.isInducedForest_iff_isFeedbackVertexSet_compl`,
  `PaperLib.SimpleGraph.isFeedbackVertexSet_iff_isInducedForest_compl`,
  `PaperLib.SimpleGraph.isInducedForest_empty`,
  `PaperLib.SimpleGraph.isInducedForest_singleton`, `PaperLib.SimpleGraph.isInducedForest_pair`,
  `PaperLib.SimpleGraph.isInducedForest_univ`, `PaperLib.SimpleGraph.isInducedForest_bot`,
  `PaperLib.SimpleGraph.IsInducedForest.subset`, `PaperLib.SimpleGraph.IsInducedForest.anti`,
  `PaperLib.SimpleGraph.IsIndepSet.isInducedForest`,
  `PaperLib.SimpleGraph.Iso.isInducedForest_image_iff`,
  `PaperLib.SimpleGraph.Iso.isInducedForest_preimage_iff`,
  `PaperLib.SimpleGraph.IsCompClosed.isInducedForest_iff`.
- **Induced forest number & feedback duality**: `PaperLib.SimpleGraph.inducedForestNum_def`,
  `PaperLib.SimpleGraph.IsInducedForest.card_le_inducedForestNum`,
  `PaperLib.SimpleGraph.IsInducedForest.ncard_le_inducedForestNum`,
  `PaperLib.SimpleGraph.exists_finset_isInducedForest_card_eq_inducedForestNum`,
  `PaperLib.SimpleGraph.inducedForestNum_le_iff`, `PaperLib.SimpleGraph.inducedForestNum_eq_iff`,
  `PaperLib.SimpleGraph.natCast_inducedForestNum_add_feedbackVertexNum`,
  `PaperLib.SimpleGraph.inducedForestNum_add_toNat_feedbackVertexNum`,
  `PaperLib.SimpleGraph.inducedForestNum_le_natCard`,
  `PaperLib.SimpleGraph.inducedForestNum_eq_natCard_iff`,
  `PaperLib.SimpleGraph.indepNum_le_inducedForestNum`,
  `PaperLib.SimpleGraph.inducedForestNum_anti`, `PaperLib.SimpleGraph.Iso.inducedForestNum_eq`,
  `PaperLib.SimpleGraph.IsCompClosed.inducedForestNum_eq_add`.
- **Euler--component identity & independent transversal bound**:
  `PaperLib.SimpleGraph.IsInducedForest.ncard_eq_ncard_edgeSet_add_components`,
  `PaperLib.SimpleGraph.IsInducedForest.ncard_sub_ncard_edgeSet_le_indepNum`,
  `PaperLib.SimpleGraph.IsMaximumIndepSet.ncard_sub_ncard_edgeSet_eq_indepNum`.
- **Concrete benchmarks**: `PaperLib.SimpleGraph.inducedForestNum_bot`,
  `PaperLib.SimpleGraph.inducedForestNum_completeGraph`,
  `PaperLib.SimpleGraph.inducedForestNum_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.inducedForestNum_pathGraph`,
  `PaperLib.SimpleGraph.inducedForestNum_cycleGraph`.

## References

- R. Diestel, *Graph Theory*, Springer, 2017. DOI: `10.1007/978-3-662-53622-3`
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2008.
  DOI: `10.1007/978-1-84628-970-5`
- O. V. Borodin, *On acyclic colorings of planar graphs*, Discrete Mathematics, 1979.
  DOI: `10.1016/0012-365x(79)90077-3`
- J. Akiyama and M. Watanabe, *Maximum induced forests of planar graphs*, Graphs and
  Combinatorics, 1987. DOI: `10.1007/bf01788541`
- N. Alon, D. Mubayi, and R. Thomas, *Large induced forests in sparse graphs*, Journal of Graph
  Theory, 2001. DOI: `10.1002/jgt.1028`
- M. R. Salavatipour, *Large Induced Forests in Triangle-Free Planar Graphs*, Graphs and
  Combinatorics, 2006. DOI: `10.1007/s00373-006-0642-7`
* Heejae Jung, *A 15/31 Counterexample Family to the Albertson-Berman Conjecture*,
  arXiv:2608.17350 (2026) (source licensed under CC BY 4.0).

## Tags

simple graph, induced forest, induced forest number, feedback vertex set, acyclic graph
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Induced Forest Predicate and Basic Permanence -/

section IsInducedForest

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

private def induceCommIso (G : SimpleGraph V) (S T : Set V) :
    (G.induce S).induce (Subtype.val ⁻¹' T) ≃g (G.induce T).induce (Subtype.val ⁻¹' S) :=
  ⟨⟨fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩, fun x ↦ ⟨⟨x.val.val, x.property⟩,
      x.val.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Iff.rfl⟩

/-- A vertex subset `S` of a simple graph `G` is an **induced forest** if the induced subgraph
`G.induce S` is acyclic. -/
@[expose]
def IsInducedForest (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).IsAcyclic

/-- Definitional expansion of `PaperLib.SimpleGraph.IsInducedForest`. -/
theorem isInducedForest_def (G : SimpleGraph V) (S : Set V) :
    IsInducedForest G S = (G.induce S).IsAcyclic := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsInducedForest`. -/
@[grind =]
theorem isInducedForest_iff {S : Set V} :
    IsInducedForest G S ↔ (G.induce S).IsAcyclic := Iff.rfl

/-- Complement duality: `S` is an induced forest in `G` if and only if `Sᶜ` is a feedback vertex
set of `G`. -/
theorem isInducedForest_iff_isFeedbackVertexSet_compl {S : Set V} :
    IsInducedForest G S ↔ G.IsFeedbackVertexSet Sᶜ := by
  rw [isInducedForest_iff, isFeedbackVertexSet_iff, compl_compl]

/-- Complement duality: `S` is a feedback vertex set of `G` if and only if `Sᶜ` is an induced
forest in `G`. -/
theorem isFeedbackVertexSet_iff_isInducedForest_compl {S : Set V} :
    G.IsFeedbackVertexSet S ↔ IsInducedForest G Sᶜ := by
  rw [isFeedbackVertexSet_iff, isInducedForest_iff]

/-- The empty vertex set is an induced forest in every simple graph. -/
@[simp]
theorem isInducedForest_empty : IsInducedForest G ∅ :=
  IsAcyclic.of_subsingleton

/-- Every singleton vertex set is an induced forest in any simple graph. -/
@[simp]
theorem isInducedForest_singleton (v : V) : IsInducedForest G {v} :=
  IsAcyclic.of_subsingleton

/-- Every vertex pair `{u, v}` is an induced forest in any simple graph. -/
theorem isInducedForest_pair (u v : V) : IsInducedForest G {u, v} := by
  rw [isInducedForest_iff]
  refine IsAcyclic.of_card_le_two ?_
  rw [ENat.card_coe_set_eq]
  exact (Set.encard_insert_le {v} u).trans (by rw [Set.encard_singleton]; rfl)

/-- `Set.univ` is an induced forest in `G` if and only if `G` is acyclic. -/
@[simp]
theorem isInducedForest_univ : IsInducedForest G Set.univ ↔ G.IsAcyclic := by
  rw [isInducedForest_iff_isFeedbackVertexSet_compl, Set.compl_univ, isFeedbackVertexSet_empty]

/-- Every vertex subset is an induced forest in the empty graph `⊥`. -/
@[simp]
theorem isInducedForest_bot (S : Set V) : IsInducedForest (⊥ : SimpleGraph V) S :=
  isInducedForest_iff_isFeedbackVertexSet_compl.mpr (isFeedbackVertexSet_bot Sᶜ)

/-- Hereditary property: every subset of an induced forest is an induced forest. -/
theorem IsInducedForest.subset {S T : Set V} (hT : IsInducedForest G T) (hST : S ⊆ T) :
    IsInducedForest G S :=
  isInducedForest_iff_isFeedbackVertexSet_compl.mpr <|
    (isInducedForest_iff_isFeedbackVertexSet_compl.mp hT).subset (Set.compl_subset_compl.mpr hST)

/-- Antimonotonicity in edges: an induced forest of a supergraph `G'` remains an induced forest of
any spanning subgraph `G ≤ G'`. -/
theorem IsInducedForest.anti {S : Set V} (hG : G ≤ G') (hS : IsInducedForest G' S) :
    IsInducedForest G S :=
  isInducedForest_iff_isFeedbackVertexSet_compl.mpr <|
    (isInducedForest_iff_isFeedbackVertexSet_compl.mp hS).mono hG

/-- Every independent set of `G` induces an edgeless subgraph and is therefore an induced forest. -/
theorem IsIndepSet.isInducedForest {S : Set V} (hS : G.IsIndepSet S) : IsInducedForest G S := by
  rw [isInducedForest_iff]
  have hbot : G.induce S = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun hadj ↦ hS hu hv (G.ne_of_adj hadj) hadj, False.elim⟩
  rw [hbot]
  exact isAcyclic_bot

/-- Graph isomorphisms preserve and reflect induced forests under preimage. -/
@[simp]
theorem Iso.isInducedForest_preimage_iff (f : G ≃g H) {S : Set W} :
    IsInducedForest G (f ⁻¹' S) ↔ IsInducedForest H S := by
  rw [isInducedForest_iff_isFeedbackVertexSet_compl,
    isInducedForest_iff_isFeedbackVertexSet_compl, ← Set.preimage_compl]
  exact isFeedbackVertexSet_preimage_iso f

/-- Graph isomorphisms preserve and reflect induced forests under direct image. -/
@[simp]
theorem Iso.isInducedForest_image_iff (f : G ≃g H) {S : Set V} :
    IsInducedForest H (f '' S) ↔ IsInducedForest G S := by
  rw [RelIso.image_eq_preimage_symm]
  exact Iso.isInducedForest_preimage_iff f.symm

/-- For a component-closed set `S`, a vertex subset `T` is an induced forest in `G` if and only if
its restrictions to `G.induce S` and `G.induce Sᶜ` are both induced forests. -/
theorem IsCompClosed.isInducedForest_iff {S T : Set V} (hS : G.IsCompClosed S) :
    IsInducedForest G T ↔
      IsInducedForest (G.induce S) (Subtype.val ⁻¹' T) ∧
        IsInducedForest (G.induce Sᶜ) (Subtype.val ⁻¹' T) := by
  have hST : (G.induce T).IsCompClosed (Subtype.val ⁻¹' S) := fun _ _ hu hadj ↦ hS hu hadj
  rw [PaperLib.SimpleGraph.isInducedForest_iff, hST.isAcyclic_iff,
    PaperLib.SimpleGraph.isInducedForest_iff, PaperLib.SimpleGraph.isInducedForest_iff]
  have e1 : (G.induce T).induce (Subtype.val ⁻¹' S) ≃g
      (G.induce S).induce (Subtype.val ⁻¹' T) := induceCommIso G T S
  have e2 : (G.induce T).induce (Subtype.val ⁻¹' S)ᶜ ≃g
      (G.induce Sᶜ).induce (Subtype.val ⁻¹' T) := induceCommIso G T Sᶜ
  rw [e1.isAcyclic_iff, e2.isAcyclic_iff]

end IsInducedForest

/-! ### 2. Induced Forest Number and Feedback Vertex Duality -/

section InducedForestNumGen

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **induced forest number** of a simple graph `G` is the supremum of cardinalities of finite
vertex subsets `S : Finset V` inducing an acyclic subgraph in `G`. -/
noncomputable def inducedForestNum (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n}

/-- Definitional expansion of `PaperLib.SimpleGraph.inducedForestNum`. -/
theorem inducedForestNum_def (G : SimpleGraph V) :
    inducedForestNum G =
      sSup {n : ℕ | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n} := by
  rfl

/-- Graph isomorphisms preserve the induced forest number. -/
theorem Iso.inducedForestNum_eq (f : G ≃g H) : inducedForestNum G = inducedForestNum H := by
  rw [inducedForestNum_def, inducedForestNum_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map f.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    rw [Finset.coe_map, Equiv.coe_toEmbedding]
    exact (Iso.isInducedForest_image_iff f).mpr hS
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map f.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    rw [Finset.coe_map, Equiv.coe_toEmbedding]
    exact (Iso.isInducedForest_image_iff f.symm).mpr hT

private lemma nonempty_inducedForestCards (G : SimpleGraph V) :
    {n : ℕ | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n}.Nonempty :=
  ⟨0, ∅, by rw [Finset.coe_empty]; exact isInducedForest_empty, Finset.card_empty⟩

end InducedForestNumGen

section InducedForestNumFinite

variable {V : Type*} [Finite V] {G G' : SimpleGraph V}

private lemma bddAbove_inducedForestCards (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ ⟨S, _, hcard⟩ ↦ hcard ▸ S.card_le_univ⟩

/-- On a finite vertex type, every finite induced forest has cardinality at most
`inducedForestNum G`. -/
theorem IsInducedForest.card_le_inducedForestNum {S : Finset V}
    (hS : IsInducedForest G (S : Set V)) : S.card ≤ inducedForestNum G :=
  le_csSup (bddAbove_inducedForestCards G) ⟨S, hS, rfl⟩

/-- On a finite vertex type, every induced forest `S : Set V` has
`S.ncard ≤ inducedForestNum G`. -/
theorem IsInducedForest.ncard_le_inducedForestNum {S : Set V} (hS : IsInducedForest G S) :
    S.ncard ≤ inducedForestNum G := by
  have hfin : S.Finite := Set.toFinite S
  have hS' : IsInducedForest G (hfin.toFinset : Set V) := by
    rw [Set.Finite.coe_toFinset]
    exact hS
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact hS'.card_le_inducedForestNum

/-- Every finite simple graph admits a finite induced forest attaining `inducedForestNum G`. -/
theorem exists_finset_isInducedForest_card_eq_inducedForestNum (G : SimpleGraph V) :
    ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = inducedForestNum G :=
  Nat.sSup_mem (nonempty_inducedForestCards G) (bddAbove_inducedForestCards G)

/-- Upper-bound characterization of `PaperLib.SimpleGraph.inducedForestNum` on finite vertex
types. -/
theorem inducedForestNum_le_iff {n : ℕ} :
    inducedForestNum G ≤ n ↔ ∀ S : Finset V, IsInducedForest G (S : Set V) → S.card ≤ n := by
  refine ⟨fun h S hS ↦ hS.card_le_inducedForestNum.trans h, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_finset_isInducedForest_card_eq_inducedForestNum G
  exact hcard ▸ h S hS

/-- Exact-value characterization of `PaperLib.SimpleGraph.inducedForestNum` on finite vertex
types. -/
theorem inducedForestNum_eq_iff {n : ℕ} :
    inducedForestNum G = n ↔
      (∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n) ∧
        ∀ S : Finset V, IsInducedForest G (S : Set V) → S.card ≤ n := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨exists_finset_isInducedForest_card_eq_inducedForestNum G,
      fun _ hS ↦ hS.card_le_inducedForestNum⟩
  · rintro ⟨⟨S, hS, rfl⟩, hub⟩
    exact le_antisymm (inducedForestNum_le_iff.mpr hub) hS.card_le_inducedForestNum

/-- Complement duality in `ℕ∞`: on any finite simple graph `G`, the induced forest number and
feedback vertex number sum to `Nat.card V`. -/
theorem natCast_inducedForestNum_add_feedbackVertexNum (G : SimpleGraph V) :
    (inducedForestNum G : ℕ∞) + G.feedbackVertexNum = Nat.card V := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isInducedForest_card_eq_inducedForestNum G
    have hFVS : G.IsFeedbackVertexSet ((Sᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl]
      exact isInducedForest_iff_isFeedbackVertexSet_compl.mp hS
    calc (inducedForestNum G : ℕ∞) + G.feedbackVertexNum
        ≤ (S.card : ℕ∞) + ((Sᶜ : Finset V) : Set V).encard := by
          rw [← hcard]; exact add_le_add le_rfl hFVS.feedbackVertexNum_le
      _ = ((S.card + Sᶜ.card : ℕ) : ℕ∞) := by
          rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_add]
      _ = (Fintype.card V : ℕ∞) := by rw [Finset.card_add_card_compl]
  · obtain ⟨T, hT_card, hT⟩ := G.feedbackVertexNum_exists
    let F : Finset V := T.toFinset
    have hIF : IsInducedForest G ((Fᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, Set.coe_toFinset]
      exact isFeedbackVertexSet_iff_isInducedForest_compl.mp hT
    have hF_encard : (F.card : ℕ∞) = G.feedbackVertexNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hT_card]
    calc (Fintype.card V : ℕ∞)
        = ((Fᶜ.card + F.card : ℕ) : ℕ∞) := by rw [add_comm, Finset.card_add_card_compl]
      _ = (Fᶜ.card : ℕ∞) + (F.card : ℕ∞) := Nat.cast_add _ _
      _ ≤ (inducedForestNum G : ℕ∞) + G.feedbackVertexNum := by
          rw [hF_encard]
          exact add_le_add (Nat.cast_le.mpr hIF.card_le_inducedForestNum) le_rfl

/-- Complement duality in `ℕ`: on any finite simple graph `G`,
`inducedForestNum G + G.feedbackVertexNum.toNat = Nat.card V`. -/
theorem inducedForestNum_add_toNat_feedbackVertexNum (G : SimpleGraph V) :
    inducedForestNum G + G.feedbackVertexNum.toNat = Nat.card V := by
  have h := natCast_inducedForestNum_add_feedbackVertexNum G
  rw [← ENat.natCast_toNat G.feedbackVertexNum_ne_top_of_finite, ← Nat.cast_add] at h
  exact Nat.cast_injective h

/-- On a finite vertex type, `inducedForestNum G ≤ Nat.card V`. -/
theorem inducedForestNum_le_natCard (G : SimpleGraph V) : inducedForestNum G ≤ Nat.card V := by
  have := inducedForestNum_add_toNat_feedbackVertexNum G
  omega

/-- On a finite vertex type, `inducedForestNum G = Nat.card V` if and only if `G` is acyclic. -/
theorem inducedForestNum_eq_natCard_iff : inducedForestNum G = Nat.card V ↔ G.IsAcyclic := by
  have hsum := inducedForestNum_add_toNat_feedbackVertexNum G
  have hfin := G.feedbackVertexNum_ne_top_of_finite
  have h0_iff : G.feedbackVertexNum.toNat = 0 ↔ G.feedbackVertexNum = 0 := by
    rw [ENat.toNat_eq_zero]
    exact or_iff_left hfin
  rw [← feedbackVertexNum_eq_zero, ← h0_iff]
  omega

/-- Every independent set is an induced forest, so `G.indepNum ≤ inducedForestNum G` on finite
vertex types. -/
theorem indepNum_le_inducedForestNum (G : SimpleGraph V) : G.indepNum ≤ inducedForestNum G := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  exact hS.card_eq ▸ (IsIndepSet.isInducedForest hS.isIndepSet).card_le_inducedForestNum

/-- Antimonotonicity of the induced forest number under spanning subgraph inclusion. -/
theorem inducedForestNum_anti (h : G ≤ G') : inducedForestNum G' ≤ inducedForestNum G :=
  inducedForestNum_le_iff.mpr fun _ hS ↦ (hS.anti h).card_le_inducedForestNum

/-- Additive splitting of the induced forest number across any component-closed vertex subset and
its complement. -/
theorem IsCompClosed.inducedForestNum_eq_add {S : Set V} (hS : G.IsCompClosed S) :
    inducedForestNum G = inducedForestNum (G.induce S) + inducedForestNum (G.induce Sᶜ) := by
  have hG := inducedForestNum_add_toNat_feedbackVertexNum G
  have h1 := inducedForestNum_add_toNat_feedbackVertexNum (G.induce S)
  have h2 := inducedForestNum_add_toNat_feedbackVertexNum (G.induce Sᶜ)
  have hfv : G.feedbackVertexNum.toNat =
      (G.induce S).feedbackVertexNum.toNat + (G.induce Sᶜ).feedbackVertexNum.toNat := by
    rw [hS.feedbackVertexNum_eq_add,
      ENat.toNat_add (G.induce S).feedbackVertexNum_ne_top_of_finite
        (G.induce Sᶜ).feedbackVertexNum_ne_top_of_finite]
  have hcard : Nat.card S + Nat.card (Sᶜ : Set V) = Nat.card V := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
  omega

end InducedForestNumFinite

/-! ### 3. Finite Forest Euler--Component Identity and Independent Transversal Bound -/

section EulerAndTransversal

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- **Finite induced-forest Euler--component identity**: for every induced forest `S` in a finite
simple graph `G`, `|S| = |E(G[S])| + c(G[S])`. -/
theorem IsInducedForest.ncard_eq_ncard_edgeSet_add_components {S : Set V}
    (hS : IsInducedForest G S) :
    S.ncard = (G.induce S).edgeSet.ncard + Nat.card (G.induce S).ConnectedComponent := by
  rw [← Nat.card_coe_set_eq]
  exact hS.ncard_edgeSet_add_card_connectedComponent.symm

/-- **Independent component-transversal bound**: for every induced forest `S` in a finite simple
graph `G`, `|S| - |E(G[S])| ≤ α(G)` by selecting one representative vertex from each connected
component of `G.induce S`. -/
theorem IsInducedForest.ncard_sub_ncard_edgeSet_le_indepNum {S : Set V}
    (hS : IsInducedForest G S) :
    S.ncard - (G.induce S).edgeSet.ncard ≤ G.indepNum := by
  classical
  have := Fintype.ofFinite (G.induce S).ConnectedComponent
  let rep : (G.induce S).ConnectedComponent → S := fun c ↦
    ⟨c.nonempty_supp.some.val, c.nonempty_supp.some.property⟩
  have hrep_mem : ∀ c : (G.induce S).ConnectedComponent, rep c ∈ c.supp :=
    fun c ↦ c.nonempty_supp.some_mem
  have hrep_inj : Function.Injective (fun c ↦ (rep c).val) := by
    intro c₁ c₂ heq
    have hsub : rep c₁ = rep c₂ := Subtype.ext heq
    by_contra hne
    exact Set.disjoint_left.mp ((G.induce S).pairwise_disjoint_supp_connectedComponent hne)
      (hrep_mem c₁) (hsub ▸ hrep_mem c₂)
  let T : Finset V := Finset.univ.map ⟨fun c ↦ (rep c).val, hrep_inj⟩
  have hT_indep : G.IsIndepSet (T : Set V) := by
    intro u hu v hv huv hadj
    simp only [T, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe,
      Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨c₁, rfl⟩
    rcases hv with ⟨c₂, rfl⟩
    have hc_eq : c₁ = c₂ := by
      have hadjS : (G.induce S).Adj (rep c₁) (rep c₂) := hadj
      have hmem₂ : rep c₂ ∈ c₁.supp := c₁.mem_supp_of_adj_mem_supp (hrep_mem c₁) hadjS
      by_contra hne
      exact Set.disjoint_left.mp ((G.induce S).pairwise_disjoint_supp_connectedComponent hne)
        hmem₂ (hrep_mem c₂)
    exact huv (congrArg (fun c ↦ (rep c).val) hc_eq)
  have hT_card : T.card = Nat.card (G.induce S).ConnectedComponent := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_eq_nat_card]
  have heuler := hS.ncard_eq_ncard_edgeSet_add_components
  have hle := hT_indep.card_le_indepNum
  omega

/-- Every maximum independent set `S` is an edgeless induced forest attaining equality in
`PaperLib.SimpleGraph.IsInducedForest.ncard_sub_ncard_edgeSet_le_indepNum`:
`|S| - |E(G[S])| = α(G)`. -/
theorem IsMaximumIndepSet.ncard_sub_ncard_edgeSet_eq_indepNum {S : Finset V}
    (hS : G.IsMaximumIndepSet S) :
    (S : Set V).ncard - (G.induce (S : Set V)).edgeSet.ncard = G.indepNum := by
  have hbot : G.induce (S : Set V) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun hadj ↦ hS.isIndepSet hu hv (G.ne_of_adj hadj) hadj, False.elim⟩
  rw [hbot, edgeSet_bot, Set.ncard_empty, Nat.sub_zero, Set.ncard_coe_finset]
  exact G.maximumIndepSet_card_eq_indepNum S hS

end EulerAndTransversal

/-! ### 4. Concrete Graph Benchmarks -/

section Benchmarks

variable {V : Type*}

variable (V) in
/-- The induced forest number of the empty graph `⊥` on a finite type `V` is `Nat.card V`. -/
@[simp]
theorem inducedForestNum_bot [Finite V] :
    inducedForestNum (⊥ : SimpleGraph V) = Nat.card V :=
  inducedForestNum_eq_natCard_iff.mpr isAcyclic_bot

variable (V) in
/-- The induced forest number of the complete graph `completeGraph V` on a finite type `V` equals
`min (Nat.card V) 2`. -/
theorem inducedForestNum_completeGraph [Finite V] :
    inducedForestNum (completeGraph V) = min (Nat.card V) 2 := by
  classical
  cases nonempty_fintype V
  by_cases hle : Nat.card V ≤ 2
  · rw [Nat.min_eq_left hle]
    refine inducedForestNum_eq_natCard_iff.mpr (IsAcyclic.of_card_le_two ?_)
    rw [ENat.card_eq_coe_natCard]
    exact Nat.cast_le.mpr hle
  · push Not at hle
    rw [Nat.min_eq_right hle.le]
    refine le_antisymm (inducedForestNum_le_iff.mpr fun S hS ↦ ?_) ?_
    · by_contra hgt
      push Not at hgt
      obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq (n := 3) hgt
      let emb : {x // x ∈ t} ↪ (S : Set V) :=
        ⟨fun x ↦ ⟨x.val, hts x.property⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : (S : Set V) ↦ z.val) h)⟩
      let u : Finset (S : Set V) := t.attach.map emb
      exact hS.cliqueFree_three u
        ⟨fun _ _ _ _ hab ↦ Subtype.coe_ne_coe.mpr hab, by simp [u, ht_card]⟩
    · have h2 : 2 ≤ (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
      obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq h2
      obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hS_card
      have hpair : IsInducedForest (completeGraph V) (({u, v} : Finset V) : Set V) := by
        rw [Finset.coe_insert, Finset.coe_singleton]
        exact isInducedForest_pair u v
      exact hS_card ▸ hpair.card_le_inducedForestNum

/-- The complete graph $K_4$ on `Fin 4` has induced forest number `2`. -/
theorem inducedForestNum_completeGraph_fin_four :
    inducedForestNum (completeGraph (Fin 4)) = 2 := by
  rw [inducedForestNum_completeGraph, Nat.card_fin]
  decide

/-- The path graph `pathGraph n` has induced forest number `n` for every `n : ℕ`. -/
@[simp]
theorem inducedForestNum_pathGraph (n : ℕ) : inducedForestNum (pathGraph n) = n :=
  (inducedForestNum_eq_natCard_iff.mpr (isAcyclic_pathGraph n)).trans (Nat.card_fin n)

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` has induced forest number `n - 1`. -/
theorem inducedForestNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    inducedForestNum (cycleGraph n) = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1_val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (a := 1) (b := n) (by omega)
  refine le_antisymm ?_ ?_
  · have hle : inducedForestNum (cycleGraph n) ≤ n := by
      simpa using inducedForestNum_le_natCard (cycleGraph n)
    have hne : inducedForestNum (cycleGraph n) ≠ n := by
      intro heq
      have hacyc : (cycleGraph n).IsAcyclic :=
        inducedForestNum_eq_natCard_iff.mp (heq.trans (Nat.card_fin n).symm)
      exact (isAcyclic_iff_free_cycleGraph.mp hacyc) n hn (.refl _)
    omega
  · let S : Finset (Fin n) := ({0} : Finset (Fin n))ᶜ
    have hcard : S.card = n - 1 := by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    have hS : IsInducedForest (cycleGraph n) (S : Set (Fin n)) := by
      rw [isInducedForest_iff]
      refine isAcyclic_of_forall_adj_le_eq (fun v : (S : Set (Fin n)) ↦ v.val.val) ?_
      intro v u w hvu hvw hu hw
      have : v.val.val ≠ 0 := fun h ↦ (by simpa [S] using v.property : v.val ≠ 0) (Fin.ext h)
      have hu0 : u.val.val ≠ 0 := fun h ↦ (by simpa [S] using u.property : u.val ≠ 0) (Fin.ext h)
      have hw0 : w.val.val ≠ 0 := fun h ↦ (by simpa [S] using w.property : w.val ≠ 0) (Fin.ext h)
      have step : ∀ a : Fin n, a.val ≠ 0 → (cycleGraph n).Adj v.val a → a.val ≤ v.val.val →
          v.val.val = a.val + 1 := by
        intro a ha0 hadj hale
        have := a.isLt
        have := v.val.isLt
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hva | hav
        · have hval := congrArg Fin.val hva
          rw [Fin.val_add_eq_ite, h1_val] at hval
          split_ifs at hval <;> omega
        · have hval := congrArg Fin.val hav
          rw [Fin.val_add_eq_ite, h1_val] at hval
          split_ifs at hval <;> omega
      have h1 := step u.val hu0 hvu hu
      have h2 := step w.val hw0 hvw hw
      exact Subtype.ext (Fin.ext (by omega))
    exact hcard ▸ hS.card_le_inducedForestNum

end Benchmarks

end PaperLib.SimpleGraph
