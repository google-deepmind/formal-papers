module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forman–Ricci Curvature, Combinatorial Hodge 1-Laplacian, and Cycle Augmentations

Discrete Ricci curvature theory on finite simple graphs `SimpleGraph V` built on
`PaperLib.Combinatorics.GraphCurvature.SimpleCycle`: un-augmented and cycle-augmented
Forman–Ricci curvature, the combinatorial Hodge 1-Laplacian $L_1$, Forman's Bochner–Weitzenböck
identity and discrete Bochner vanishing theorem, vertex-order independence, the explicit
augmentation identity, and quasi-convex, triangle, triangle-free, bipartite, and acyclic
specializations.

## Main declarations
- `SimpleGraph.formanRicciEdge`, `SimpleGraph.formanRicciEdge_of_isRegularOfDegree`,
  `SimpleGraph.formanRicciEdge_eq_of_degree_sum_eq`, `SimpleGraph.frcCurvature`.
- `SimpleGraph.adjacentEdgeFinset`, `SimpleGraph.nonAdjacentEdgeFinset`,
  `SimpleGraph.card_adjacentEdgeFinset`, `SimpleGraph.augmentedFormanCurvature`,
  `SimpleGraph.augmentedFormanFull`, `SimpleGraph.augmentedFormanLengthLe`,
  `SimpleGraph.afrcCurvature`, `SimpleGraph.afrcLeCurvature`.
- `SimpleGraph.hodgeLaplacianOne`, `SimpleGraph.hodgeLaplacianOne_diag`,
  `SimpleGraph.abs_hodgeLaplacianOne_of_adjacent`,
  `SimpleGraph.abs_hodgeLaplacianOne_of_nonAdjacent`,
  `SimpleGraph.hodgeLaplacianOne_diag_sub_sum_abs_offDiag_eq`,
  `SimpleGraph.sum_augmentedFormanCurvature_mul_sq_le_hodgeLaplacianOne`,
  `SimpleGraph.eq_zero_of_harmonic_of_pos_augmentedFormanCurvature`.
- `SimpleGraph.augmentedFormanCurvature_order_independent`,
  `SimpleGraph.augmentedFormanFull_order_independent`,
  `SimpleGraph.augmentedFormanLengthLe_order_independent`,
  `SimpleGraph.afrcCurvature_order_independent`,
  `SimpleGraph.afrcLeCurvature_order_independent`.
- `SimpleGraph.augmentedFormanCurvature_eq_formanRicciEdge_aug`,
  `SimpleGraph.sum_adjacent_min_eq_card_sharing_cycle`,
  `SimpleGraph.two_mul_sum_adjacent_min_le_degree`.
- `SimpleGraph.IsIndependentCycleSet`,
  `SimpleGraph.augmentedFormanCurvature_of_isIndependentCycleSet`,
  `SimpleGraph.augmentedFormanCurvature_of_isIndependentCycleSet_by_length`,
  `SimpleGraph.isIndependentCycleSet_cyclesOfLengthLe_three`,
  `SimpleGraph.card_three_cycles_containing_edge_eq_commonNeighbors`,
  `SimpleGraph.augmentedFormanLengthLe_three_eq`, `SimpleGraph.afrcLeCurvature_three_eq`,
  `SimpleGraph.CliqueFree.augmentedFormanLengthLe_three_eq`,
  `SimpleGraph.IsBipartite.augmentedFormanLengthLe_three_eq`,
  `SimpleGraph.IsBipartite.afrcLeCurvature_three_eq_frcCurvature`,
  `SimpleGraph.augmentedFormanCurvature_empty`,
  `SimpleGraph.augmentedFormanLengthLe_of_lt_three`,
  `SimpleGraph.IsAcyclic.augmentedFormanFull_eq`,
  `SimpleGraph.IsAcyclic.augmentedFormanLengthLe_eq`,
  `SimpleGraph.IsAcyclic.afrcCurvature_eq_frcCurvature`,
  `SimpleGraph.IsAcyclic.afrcLeCurvature_eq_frcCurvature`.

## References

* Danillo Barros de Souza, Jonatas T. S. da Cunha, Fernando A. N. Santos, Jürgen Jost, Serafim
  Rodrigues, *Efficient set-theoretic algorithms for computing high-order Forman-Ricci curvature
  on abstract simplicial complexes*, arXiv:2308.11763 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Un-Augmented Forman–Ricci Curvature -/

section UnaugmentedFormanRicci

variable {V : Type*}

/-- Un-augmented integer-valued Forman–Ricci curvature $\mathcal{F}_G(s(u, v)) = 4 - \deg_G(u) -
\deg_G(v)$ of an unordered vertex pair $e \in \mathrm{Sym2}(V)$ in a finite simple graph $G$. -/
def formanRicciEdge (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) : ℤ :=
  Sym2.lift ⟨fun u v ↦ 4 - (G.degree u : ℤ) - (G.degree v : ℤ), fun _ _ ↦ by ring⟩ e

lemma formanRicciEdge_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : Sym2 V) :
    G.formanRicciEdge e =
      Sym2.lift ⟨fun u v ↦ 4 - (G.degree u : ℤ) - (G.degree v : ℤ), fun _ _ ↦ by ring⟩ e := rfl

@[simp, grind =]
lemma formanRicciEdge_mk (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    G.formanRicciEdge s(u, v) = 4 - (G.degree u : ℤ) - (G.degree v : ℤ) := rfl

/-- On a $d$-regular finite simple graph $G$, `formanRicciEdge G s(u, v) = 4 - 2 * d`. -/
theorem formanRicciEdge_of_isRegularOfDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (u v : V) :
    G.formanRicciEdge s(u, v) = 4 - 2 * (d : ℤ) := by
  rw [formanRicciEdge_mk, hreg u, hreg v]; ring

/-- Unordered pairs with equal endpoint degree sums have equal Forman–Ricci curvature. -/
theorem formanRicciEdge_eq_of_degree_sum_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {u₁ v₁ u₂ v₂ : V} (hsum : G.degree u₁ + G.degree v₁ = G.degree u₂ + G.degree v₂) :
    G.formanRicciEdge s(u₁, v₁) = G.formanRicciEdge s(u₂, v₂) := by
  rw [formanRicciEdge_mk, formanRicciEdge_mk]; omega

/-- Real-valued un-augmented Forman–Ricci curvature $\mathcal{F}_G(e) \in \mathbb{R}$ on a finite
simple graph $G$, without requiring an external `[DecidableRel G.Adj]` instance. -/
noncomputable def frcCurvature (G : SimpleGraph V) [Fintype V] (e : Sym2 V) : ℝ := by
  classical exact (G.formanRicciEdge e : ℝ)

lemma frcCurvature_def (G : SimpleGraph V) [Fintype V] (e : Sym2 V) :
    G.frcCurvature e = by classical exact (G.formanRicciEdge e : ℝ) := rfl

@[simp, grind =]
lemma frcCurvature_eq_formanRicciEdge (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (e : Sym2 V) : G.frcCurvature e = (G.formanRicciEdge e : ℝ) := by
  rw [frcCurvature_def]; congr!

lemma frcCurvature_mk (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    G.frcCurvature s(u, v) = 4 - (G.degree u : ℝ) - (G.degree v : ℝ) := by
  rw [frcCurvature_eq_formanRicciEdge, formanRicciEdge_mk]; push_cast; ring

end UnaugmentedFormanRicci

/-! ### Edge Adjacency Finsets and Augmented Forman–Ricci Curvature -/

section EdgeAdjacencyFinsets

variable {V : Type*} [Fintype V]

/-- Finite set of edges $e' \in E(G)$ adjacent to $e$: distinct edges sharing a vertex with $e$. -/
noncomputable def adjacentEdgeFinset (G : SimpleGraph V) (e : Sym2 V) : Finset (Sym2 V) := by
  classical exact (G.edgeFinset.erase e).filter fun e' ↦ ∃ v : V, v ∈ e ∧ v ∈ e'

lemma adjacentEdgeFinset_def (G : SimpleGraph V) (e : Sym2 V) :
    adjacentEdgeFinset G e =
      by classical exact (G.edgeFinset.erase e).filter fun e' ↦ ∃ v : V, v ∈ e ∧ v ∈ e' := rfl

@[simp, grind =]
lemma mem_adjacentEdgeFinset_iff (G : SimpleGraph V) (e e' : Sym2 V) :
    e' ∈ adjacentEdgeFinset G e ↔ e' ≠ e ∧ e' ∈ G.edgeSet ∧ ∃ v : V, v ∈ e ∧ v ∈ e' := by
  classical simp [adjacentEdgeFinset_def, and_assoc]

/-- Finite set of edges $e' \in E(G)$ non-adjacent to $e$: distinct edges sharing no vertex with
$e$. -/
noncomputable def nonAdjacentEdgeFinset (G : SimpleGraph V) (e : Sym2 V) : Finset (Sym2 V) := by
  classical exact (G.edgeFinset.erase e).filter fun e' ↦ ∀ v : V, v ∈ e → v ∉ e'

lemma nonAdjacentEdgeFinset_def (G : SimpleGraph V) (e : Sym2 V) :
    nonAdjacentEdgeFinset G e =
      by classical exact (G.edgeFinset.erase e).filter fun e' ↦ ∀ v : V, v ∈ e → v ∉ e' := rfl

@[simp, grind =]
lemma mem_nonAdjacentEdgeFinset_iff (G : SimpleGraph V) (e e' : Sym2 V) :
    e' ∈ nonAdjacentEdgeFinset G e ↔ e' ≠ e ∧ e' ∈ G.edgeSet ∧ ∀ v : V, v ∈ e → v ∉ e' := by
  classical simp [nonAdjacentEdgeFinset_def, and_assoc]

private lemma card_adjacent_filter_add_two [DecidableEq V] (G : SimpleGraph V)
    {S : Finset (Sym2 V)} (hsub : ∀ e' ∈ S, e' ∈ G.edgeSet) {v₁ v₂ : V} (hadj : G.Adj v₁ v₂)
    (heS : s(v₁, v₂) ∈ S) :
    ((adjacentEdgeFinset G s(v₁, v₂)).filter fun e' ↦ e' ∈ S).card + 2 =
      (S.filter fun e' ↦ v₁ ∈ e').card + (S.filter fun e' ↦ v₂ ∈ e').card := by
  let t₁ := (S.filter fun e' ↦ v₁ ∈ e').erase s(v₁, v₂)
  let t₂ := (S.filter fun e' ↦ v₂ ∈ e').erase s(v₁, v₂)
  have hunion : ((adjacentEdgeFinset G s(v₁, v₂)).filter fun e' ↦ e' ∈ S) = t₁ ∪ t₂ := by
    ext e'
    simp only [t₁, t₂, Finset.mem_filter, mem_adjacentEdgeFinset_iff, Finset.mem_union,
      Finset.mem_erase]
    refine ⟨?_, fun h ↦ h.elim
      (fun ⟨hne, he', hv1⟩ ↦ ⟨⟨hne, hsub e' he', v₁, Sym2.mem_mk_left v₁ v₂, hv1⟩, he'⟩)
      (fun ⟨hne, he', hv2⟩ ↦ ⟨⟨hne, hsub e' he', v₂, Sym2.mem_mk_right v₁ v₂, hv2⟩, he'⟩)⟩
    rintro ⟨⟨hne, _, w, hw1, hw2⟩, he'⟩
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl
    · exact Or.inl ⟨hne, he', hw2⟩
    · exact Or.inr ⟨hne, he', hw2⟩
  have hdisj : Disjoint t₁ t₂ := Finset.disjoint_left.mpr fun e' h₁ h₂ ↦
    (Finset.mem_erase.mp h₁).1 ((Sym2.mem_and_mem_iff hadj.ne).mp
      ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp h₁).2).2,
        (Finset.mem_filter.mp (Finset.mem_erase.mp h₂).2).2⟩)
  have hc1 : t₁.card + 1 = (S.filter fun e' ↦ v₁ ∈ e').card :=
    Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heS, Sym2.mem_mk_left v₁ v₂⟩)
  have hc2 : t₂.card + 1 = (S.filter fun e' ↦ v₂ ∈ e').card :=
    Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heS, Sym2.mem_mk_right v₁ v₂⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj]; omega

private lemma card_adjacentEdgeFinset_add_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    (adjacentEdgeFinset G s(v₁, v₂)).card + 2 = G.degree v₁ + G.degree v₂ := by
  classical
  have h := card_adjacent_filter_add_two G (fun _ h' ↦ G.mem_edgeFinset.mp h') hadj
    (G.mem_edgeFinset.mpr hadj)
  have hfilt : ((adjacentEdgeFinset G s(v₁, v₂)).filter fun e' ↦ e' ∈ G.edgeFinset) =
      adjacentEdgeFinset G s(v₁, v₂) :=
    Finset.filter_true_of_mem fun _ h' ↦
      G.mem_edgeFinset.mpr ((mem_adjacentEdgeFinset_iff G _ _).mp h').2.1
  rwa [hfilt, ← G.incidenceFinset_eq_filter v₁, ← G.incidenceFinset_eq_filter v₂,
    G.card_incidenceFinset_eq_degree v₁, G.card_incidenceFinset_eq_degree v₂] at h

/-- For every edge $s(v_1, v_2) \in E(G)$, `#(adjacentEdgeFinset G s(v₁, v₂)) =
G.degree v₁ + G.degree v₂ - 2`. -/
theorem card_adjacentEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    (adjacentEdgeFinset G s(v₁, v₂)).card = G.degree v₁ + G.degree v₂ - 2 := by
  have h := card_adjacentEdgeFinset_add_two G hadj; omega

end EdgeAdjacencyFinsets

section AugmentedFormanDefinitions

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Augmented Forman–Ricci curvature** $\mathcal{AF}_{\mathcal{C}}(e)$ of $e \in \mathrm{Sym2}(V)$
with respect to a finite cycle collection $\mathcal{C}$. -/
noncomputable def augmentedFormanCurvature (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    (e : Sym2 V) : ℤ :=
  2 + cycleCountMatrix C e e -
    (∑ e' ∈ adjacentEdgeFinset G e,
      |cycleCountMatrix C e e' + cycleCountMatrix C e' e - 1|) -
    ∑ e' ∈ nonAdjacentEdgeFinset G e,
      |cycleCountMatrix C e e' - cycleCountMatrix C e' e|

lemma augmentedFormanCurvature_def (G : SimpleGraph V) (C : Finset (SimpleCycle G)) (e : Sym2 V) :
    augmentedFormanCurvature G C e =
      2 + cycleCountMatrix C e e -
        (∑ e' ∈ adjacentEdgeFinset G e,
          |cycleCountMatrix C e e' + cycleCountMatrix C e' e - 1|) -
        ∑ e' ∈ nonAdjacentEdgeFinset G e,
          |cycleCountMatrix C e e' - cycleCountMatrix C e' e| := rfl

@[simp, grind =]
lemma augmentedFormanCurvature_apply (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    (e : Sym2 V) :
    augmentedFormanCurvature G C e =
      2 + ((C.filter fun γ ↦ e ∈ γ.edges).card : ℤ) -
        (∑ e' ∈ adjacentEdgeFinset G e,
          |cycleCountMatrix C e e' + cycleCountMatrix C e' e - 1|) -
        ∑ e' ∈ nonAdjacentEdgeFinset G e,
          |cycleCountMatrix C e e' - cycleCountMatrix C e' e| := by
  rw [augmentedFormanCurvature_def, cycleCountMatrix_self]

/-- Full-graph **augmented Forman–Ricci curvature** $\mathcal{AF}_G(e)$ over all simple cycles. -/
noncomputable def augmentedFormanFull (G : SimpleGraph V) (e : Sym2 V) : ℤ :=
  augmentedFormanCurvature G G.allSimpleCycles e

lemma augmentedFormanFull_def (G : SimpleGraph V) (e : Sym2 V) :
    augmentedFormanFull G e = augmentedFormanCurvature G G.allSimpleCycles e := rfl

@[simp, grind =]
lemma augmentedFormanFull_apply (G : SimpleGraph V) (e : Sym2 V) :
    augmentedFormanFull G e =
      2 + ((G.allSimpleCycles.filter fun γ ↦ e ∈ γ.edges).card : ℤ) -
        (∑ e' ∈ adjacentEdgeFinset G e,
          |cycleCountMatrix G.allSimpleCycles e e' +
            cycleCountMatrix G.allSimpleCycles e' e - 1|) -
        ∑ e' ∈ nonAdjacentEdgeFinset G e,
          |cycleCountMatrix G.allSimpleCycles e e' -
            cycleCountMatrix G.allSimpleCycles e' e| := by
  rw [augmentedFormanFull_def, augmentedFormanCurvature_apply]

/-- Length-bounded **augmented Forman–Ricci curvature** $\mathcal{AF}_n(e)$ over cycles of length
at most $n$. -/
noncomputable def augmentedFormanLengthLe (G : SimpleGraph V) (n : ℕ) (e : Sym2 V) : ℤ :=
  augmentedFormanCurvature G (G.cyclesOfLengthLe n) e

lemma augmentedFormanLengthLe_def (G : SimpleGraph V) (n : ℕ) (e : Sym2 V) :
    augmentedFormanLengthLe G n e = augmentedFormanCurvature G (G.cyclesOfLengthLe n) e := rfl

@[simp, grind =]
lemma augmentedFormanLengthLe_apply (G : SimpleGraph V) (n : ℕ) (e : Sym2 V) :
    augmentedFormanLengthLe G n e =
      2 + (((G.cyclesOfLengthLe n).filter fun γ ↦ e ∈ γ.edges).card : ℤ) -
        (∑ e' ∈ adjacentEdgeFinset G e,
          |cycleCountMatrix (G.cyclesOfLengthLe n) e e' +
            cycleCountMatrix (G.cyclesOfLengthLe n) e' e - 1|) -
        ∑ e' ∈ nonAdjacentEdgeFinset G e,
          |cycleCountMatrix (G.cyclesOfLengthLe n) e e' -
            cycleCountMatrix (G.cyclesOfLengthLe n) e' e| := by
  rw [augmentedFormanLengthLe_def, augmentedFormanCurvature_apply]

/-- Real-valued full-graph augmented Forman–Ricci curvature $\mathcal{AF}_G(e) \in \mathbb{R}$. -/
noncomputable def afrcCurvature (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  (augmentedFormanFull G e : ℝ)

lemma afrcCurvature_def (G : SimpleGraph V) (e : Sym2 V) :
    afrcCurvature G e = (augmentedFormanFull G e : ℝ) := rfl

@[simp, grind =]
lemma afrcCurvature_apply (G : SimpleGraph V) (e : Sym2 V) :
    afrcCurvature G e = (augmentedFormanCurvature G G.allSimpleCycles e : ℝ) := rfl

/-- Real-valued length-bounded augmented Forman–Ricci curvature $\mathcal{AF}_n(e) \in \mathbb{R}$.
-/
noncomputable def afrcLeCurvature (G : SimpleGraph V) (n : ℕ) (e : Sym2 V) : ℝ :=
  (augmentedFormanLengthLe G n e : ℝ)

lemma afrcLeCurvature_def (G : SimpleGraph V) (n : ℕ) (e : Sym2 V) :
    afrcLeCurvature G n e = (augmentedFormanLengthLe G n e : ℝ) := rfl

@[simp, grind =]
lemma afrcLeCurvature_apply (G : SimpleGraph V) (n : ℕ) (e : Sym2 V) :
    afrcLeCurvature G n e = (augmentedFormanCurvature G (G.cyclesOfLengthLe n) e : ℝ) := rfl

end AugmentedFormanDefinitions

/-! ### Combinatorial Hodge 1-Laplacian and Forman's Bochner–Weitzenböck Identity -/

section IncidenceSignHelpers

variable {V : Type*} [LinearOrder V]

private lemma vertexIncidenceSign_mul_self_of_mem {e : Sym2 V} (he : ¬ e.IsDiag) {v : V}
    (hv : v ∈ e) : vertexIncidenceSign v e * vertexIncidenceSign v e = 1 := by
  have hne := (vertexIncidenceSign_ne_zero_iff_of_not_isDiag he).mpr hv
  have hle := abs_le.mp (abs_vertexIncidenceSign_le_one v e)
  rcases (by omega : vertexIncidenceSign v e = -1 ∨ vertexIncidenceSign v e = 1) with h | h <;>
    rw [h] <;> decide

private lemma cycleSignedBoundary_mul_eq_neg_vertexIncidenceSign_mul {G : SimpleGraph V}
    {γ : SimpleCycle G} {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) {w : V} (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂)
    (he₁ : e₁ ∈ γ.edges) (he₂ : e₂ ∈ γ.edges) :
    cycleSignedBoundary γ e₁ * cycleSignedBoundary γ e₂ =
      -(vertexIncidenceSign w e₁ * vertexIncidenceSign w e₂) := by
  classical
  have hsub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ γ.edges.filter fun e ↦ w ∈ e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact Finset.mem_filter.mpr ⟨he₁, hw₁⟩
    · rw [Finset.mem_singleton.mp he']; exact Finset.mem_filter.mpr ⟨he₂, hw₂⟩
  have hfilt : γ.edges.filter (fun e ↦ w ∈ e) = {e₁, e₂} :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [γ.card_edges_incident_of_mem ⟨e₁, he₁, hw₁⟩, Finset.card_pair hne])).symm
  have hzero : vertexIncidenceSign w e₁ * cycleSignedBoundary γ e₁ +
      vertexIncidenceSign w e₂ * cycleSignedBoundary γ e₂ = 0 := by
    have hsum := sum_cycleSignedBoundary_incident_eq_zero γ w
    rw [← Finset.sum_filter_add_sum_filter_not γ.edges (fun e ↦ w ∈ e)] at hsum
    have hrest : (∑ e ∈ γ.edges.filter fun e ↦ w ∉ e,
        vertexIncidenceSign w e * cycleSignedBoundary γ e) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        rw [vertexIncidenceSign_of_notMem (Finset.mem_filter.mp he).2, zero_mul]
    rw [hrest, add_zero, hfilt, Finset.sum_pair hne] at hsum; exact hsum
  have hv₁ := vertexIncidenceSign_mul_self_of_mem (γ.not_isDiag_of_mem_edges he₁) hw₁
  have hc₂ : cycleSignedBoundary γ e₂ * cycleSignedBoundary γ e₂ = 1 := by
    rw [cycleSignedBoundary_mul_eq]
    simp only [he₂, and_self, (areAlignedInCycle_self_iff γ e₂).mpr he₂, ↓reduceIte]
  have hlin := eq_neg_of_add_eq_zero_left hzero
  calc cycleSignedBoundary γ e₁ * cycleSignedBoundary γ e₂
      = (vertexIncidenceSign w e₁ * vertexIncidenceSign w e₁) *
          (cycleSignedBoundary γ e₁ * cycleSignedBoundary γ e₂) := by rw [hv₁, one_mul]
    _ = vertexIncidenceSign w e₁ * (vertexIncidenceSign w e₁ * cycleSignedBoundary γ e₁) *
          cycleSignedBoundary γ e₂ := by ring
    _ = vertexIncidenceSign w e₁ * (-(vertexIncidenceSign w e₂ * cycleSignedBoundary γ e₂)) *
          cycleSignedBoundary γ e₂ := by rw [hlin]
    _ = -(vertexIncidenceSign w e₁ * vertexIncidenceSign w e₂) *
          (cycleSignedBoundary γ e₂ * cycleSignedBoundary γ e₂) := by ring
    _ = -(vertexIncidenceSign w e₁ * vertexIncidenceSign w e₂) := by rw [hc₂, mul_one]

end IncidenceSignHelpers

section HodgeLaplacianAndBochner

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Unweighted combinatorial Hodge 1-Laplacian matrix entry
$(L_1)_{e_1, e_2} = (\partial_1^{\mathsf{T}} \partial_1 +
\partial_2 \partial_2^{\mathsf{T}})_{e_1, e_2}$ for a finite simple graph $G$ augmented by a
cycle collection $\mathcal{C}$. -/
noncomputable def hodgeLaplacianOne (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    (e₁ e₂ : G.edgeSet) : ℤ :=
  (∑ v : V, vertexIncidenceSign v e₁.val * vertexIncidenceSign v e₂.val) +
    ∑ γ ∈ C, cycleSignedBoundary γ e₁.val * cycleSignedBoundary γ e₂.val

lemma hodgeLaplacianOne_def (G : SimpleGraph V) (C : Finset (SimpleCycle G)) (e₁ e₂ : G.edgeSet) :
    hodgeLaplacianOne G C e₁ e₂ =
      (∑ v : V, vertexIncidenceSign v e₁.val * vertexIncidenceSign v e₂.val) +
        ∑ γ ∈ C, cycleSignedBoundary γ e₁.val * cycleSignedBoundary γ e₂.val := rfl

lemma hodgeLaplacianOne_symm (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    (e₁ e₂ : G.edgeSet) : hodgeLaplacianOne G C e₁ e₂ = hodgeLaplacianOne G C e₂ e₁ := by
  rw [hodgeLaplacianOne_def, hodgeLaplacianOne_def]; simp_rw [mul_comm]

private lemma sum_vertexIncidenceSign_mul_self {e : Sym2 V} (he : ¬ e.IsDiag) :
    (∑ v : V, vertexIncidenceSign v e * vertexIncidenceSign v e) = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
    have hterm : ∀ v : V,
        vertexIncidenceSign v s(a, b) * vertexIncidenceSign v s(a, b) =
          (if v = a then (1 : ℤ) else 0) + (if v = b then (1 : ℤ) else 0) := fun v ↦ by
      by_cases hva : v = a
      · subst hva; simp only [hab, ↓reduceIte, add_zero]
        exact vertexIncidenceSign_mul_self_of_mem he (Sym2.mem_mk_left v b)
      · by_cases hvb : v = b
        · subst hvb; simp only [hva, ↓reduceIte, zero_add]
          exact vertexIncidenceSign_mul_self_of_mem he (Sym2.mem_mk_right a v)
        · simp [hva, hvb, vertexIncidenceSign_of_notMem (by simp [hva, hvb] : v ∉ s(a, b))]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private lemma sum_vertexIncidenceSign_mul_of_mem_shared {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    {w : V} (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂) :
    (∑ v : V, vertexIncidenceSign v e₁ * vertexIncidenceSign v e₂) =
      vertexIncidenceSign w e₁ * vertexIncidenceSign w e₂ := by
  refine Finset.sum_eq_single w (fun v _ hvw ↦ ?_) (fun h ↦ (h (Finset.mem_univ w)).elim)
  by_cases hv₁ : v ∈ e₁
  · have hv₂ : v ∉ e₂ := fun hv₂ ↦ hne (((Sym2.mem_and_mem_iff hvw).mp ⟨hv₁, hw₁⟩).trans
      ((Sym2.mem_and_mem_iff hvw).mp ⟨hv₂, hw₂⟩).symm)
    rw [vertexIncidenceSign_of_notMem hv₂, mul_zero]
  · rw [vertexIncidenceSign_of_notMem hv₁, zero_mul]

private lemma sum_vertexIncidenceSign_mul_of_disjoint {e₁ e₂ : Sym2 V}
    (hdisj : ∀ v : V, v ∈ e₁ → v ∉ e₂) :
    (∑ v : V, vertexIncidenceSign v e₁ * vertexIncidenceSign v e₂) = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by
    by_cases hv₁ : v ∈ e₁
    · rw [vertexIncidenceSign_of_notMem (hdisj v hv₁), mul_zero]
    · rw [vertexIncidenceSign_of_notMem hv₁, zero_mul]

/-- Diagonal entry of the Hodge 1-Laplacian: $(L_1)_{e, e} = 2 + \Gamma_{\mathcal{C}}(e, e)$. -/
theorem hodgeLaplacianOne_diag (G : SimpleGraph V) (C : Finset (SimpleCycle G)) (e : G.edgeSet) :
    hodgeLaplacianOne G C e e = 2 + cycleCountMatrix C e.val e.val := by
  classical
  rw [hodgeLaplacianOne_def,
    sum_vertexIncidenceSign_mul_self (G.not_isDiag_of_mem_edgeSet e.property),
    sum_cycleSignedBoundary_mul, cycleCountMatrix_self]
  have h1 : (C.filter fun γ ↦ e.val ∈ γ.edges ∧ e.val ∈ γ.edges ∧ AreAlignedInCycle γ e.val e.val) =
      C.filter fun γ ↦ e.val ∈ γ.edges := by
    ext γ; simp only [Finset.mem_filter, areAlignedInCycle_self_iff]; tauto
  have h2 : (C.filter fun γ ↦ e.val ∈ γ.edges ∧ e.val ∈ γ.edges ∧
      ¬ AreAlignedInCycle γ e.val e.val) =
      ∅ := by
    ext γ; simp only [Finset.mem_filter, Finset.notMem_empty, areAlignedInCycle_self_iff]; tauto
  rw [h1, h2, Finset.card_empty, Nat.cast_zero, sub_zero]

/-- Off-diagonal magnitude of $L_1$ on adjacent edges: for $e' \sim e$,
$|(L_1)_{e, e'}| = |\Gamma_{\mathcal{C}}(e, e') + \Gamma_{\mathcal{C}}(e', e) - 1|$. -/
theorem abs_hodgeLaplacianOne_of_adjacent (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    {e e' : G.edgeSet} (hadj : e'.val ∈ adjacentEdgeFinset G e.val) :
    |hodgeLaplacianOne G C e e'| =
      |cycleCountMatrix C e.val e'.val + cycleCountMatrix C e'.val e.val - 1| := by
  classical
  rcases (mem_adjacentEdgeFinset_iff G e.val e'.val).mp hadj with ⟨hne', _, w, hwe, hwe'⟩
  have hne : e.val ≠ e'.val := hne'.symm
  let s : ℤ := vertexIncidenceSign w e.val * vertexIncidenceSign w e'.val
  have hs_abs : |s| = 1 := by
    have h1 := vertexIncidenceSign_mul_self_of_mem (G.not_isDiag_of_mem_edgeSet e.property) hwe
    have h2 := vertexIncidenceSign_mul_self_of_mem (G.not_isDiag_of_mem_edgeSet e'.property) hwe'
    have hsq : |s| * |s| = 1 := by
      rw [← abs_mul]; change |s * s| = 1
      have : s * s = 1 := by dsimp [s]; nlinarith [h1, h2]
      rw [this, abs_one]
    nlinarith [abs_nonneg s]
  have hterm : ∀ γ ∈ C,
      cycleSignedBoundary γ e.val * cycleSignedBoundary γ e'.val =
        if e.val ∈ γ.edges ∧ e'.val ∈ γ.edges then -s else 0 := fun γ _ ↦ by
    by_cases hm : e.val ∈ γ.edges ∧ e'.val ∈ γ.edges
    · simp only [hm]
      exact cycleSignedBoundary_mul_eq_neg_vertexIncidenceSign_mul hne hwe hwe' hm.1 hm.2
    · simp only [hm, ↓reduceIte]
      exact (not_and_or.mp hm).elim
        (fun h1 ↦ by rw [cycleSignedBoundary_eq_zero_of_notMem_edges h1, zero_mul])
        (fun h2 ↦ by rw [cycleSignedBoundary_eq_zero_of_notMem_edges h2, mul_zero])
  rw [hodgeLaplacianOne_def, sum_vertexIncidenceSign_mul_of_mem_shared hne hwe hwe',
    Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    cycleCountMatrix_add_symm_of_ne C hne]
  have hfact : s + ((C.filter fun γ ↦ e.val ∈ γ.edges ∧ e'.val ∈ γ.edges).card : ℤ) * (-s) =
      (-s) * (((C.filter fun γ ↦ e.val ∈ γ.edges ∧ e'.val ∈ γ.edges).card : ℤ) - 1) := by ring
  change |s + ((C.filter fun γ ↦ e.val ∈ γ.edges ∧ e'.val ∈ γ.edges).card : ℤ) * (-s)| = _
  rw [hfact, abs_mul, abs_neg, hs_abs, one_mul]

/-- Off-diagonal magnitude of $L_1$ on non-adjacent edges: for $e' \not\sim e$,
$|(L_1)_{e, e'}| = |\Gamma_{\mathcal{C}}(e, e') - \Gamma_{\mathcal{C}}(e', e)|$. -/
theorem abs_hodgeLaplacianOne_of_nonAdjacent (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    {e e' : G.edgeSet} (hnonadj : e'.val ∈ nonAdjacentEdgeFinset G e.val) :
    |hodgeLaplacianOne G C e e'| =
      |cycleCountMatrix C e.val e'.val - cycleCountMatrix C e'.val e.val| := by
  rcases (mem_nonAdjacentEdgeFinset_iff G e.val e'.val).mp hnonadj with ⟨hne', _, hdisj⟩
  rw [hodgeLaplacianOne_def, sum_vertexIncidenceSign_mul_of_disjoint hdisj, zero_add,
    abs_cycleCountMatrix_sub_eq_abs_sum C hne'.symm]

private lemma sum_edgeSet_filter_eq_sum_sym2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : G.edgeSet} {p : G.edgeSet → Prop} [DecidablePred p] {T : Finset (Sym2 V)}
    {f : G.edgeSet → ℤ} {g : Sym2 V → ℤ}
    (hmem : ∀ e' : G.edgeSet, e' ≠ e ∧ p e' ↔ e'.val ∈ T)
    (hsub : ∀ b ∈ T, b ∈ G.edgeSet) (hfg : ∀ e' : G.edgeSet, e'.val ∈ T → f e' = g e'.val) :
    (∑ e' ∈ (Finset.univ.erase e).filter p, f e') = ∑ b ∈ T, g b :=
  Finset.sum_bij (fun e' _ ↦ e'.val)
    (fun e' he' ↦ (hmem e').mp ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp he').1).1,
      (Finset.mem_filter.mp he').2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, hsub b hb⟩,
      have ⟨hne, hp⟩ := (hmem ⟨b, hsub b hb⟩).mpr hb
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hp⟩, rfl⟩)
    (fun e' he' ↦ hfg e' ((hmem e').mp ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp he').1).1,
      (Finset.mem_filter.mp he').2⟩))

/-- **Forman's Bochner–Weitzenböck Curvature Identity**: for every edge $e \in E(G)$ and every
cycle collection $\mathcal{C}$,
$(L_1)_{e, e} - \sum_{e' \ne e} |(L_1)_{e, e'}| = \mathcal{AF}_{\mathcal{C}}(e)$. -/
theorem hodgeLaplacianOne_diag_sub_sum_abs_offDiag_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (SimpleCycle G)) (e : G.edgeSet) :
    hodgeLaplacianOne G C e e -
        ∑ e' ∈ Finset.univ.erase e, |hodgeLaplacianOne G C e e'| =
      augmentedFormanCurvature G C e.val := by
  classical
  rw [hodgeLaplacianOne_diag, augmentedFormanCurvature_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase e)
      (fun e' : G.edgeSet ↦ ∃ v : V, v ∈ e.val ∧ v ∈ e'.val),
    sum_edgeSet_filter_eq_sum_sym2
      (g := fun b ↦ |cycleCountMatrix C e.val b + cycleCountMatrix C b e.val - 1|)
      (fun e' ↦ by simp [Subtype.ext_iff, e'.property])
      (fun _ hb ↦ ((mem_adjacentEdgeFinset_iff G e.val _).mp hb).2.1)
      (fun _ h ↦ abs_hodgeLaplacianOne_of_adjacent G C h),
    sum_edgeSet_filter_eq_sum_sym2
      (g := fun b ↦ |cycleCountMatrix C e.val b - cycleCountMatrix C b e.val|)
      (fun e' ↦ by simp [Subtype.ext_iff, e'.property])
      (fun _ hb ↦ ((mem_nonAdjacentEdgeFinset_iff G e.val _).mp hb).2.1)
      (fun _ h ↦ abs_hodgeLaplacianOne_of_nonAdjacent G C h)]
  ring

/-- **Discrete Bochner Quadratic Inequality**: for every finite simple graph $G$, cycle collection
$\mathcal{C}$, and real $1$-cochain $x : E(G) \to \mathbb{R}$,
$\sum_{e \in E(G)} \mathcal{AF}_{\mathcal{C}}(e) x(e)^2 \le \langle x, L_1 x \rangle$. -/
theorem sum_augmentedFormanCurvature_mul_sq_le_hodgeLaplacianOne (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset (SimpleCycle G)) (x : G.edgeSet → ℝ) :
    (∑ e : G.edgeSet, (augmentedFormanCurvature G C e.val : ℝ) * (x e) ^ 2) ≤
      ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet,
        (hodgeLaplacianOne G C e₁ e₂ : ℝ) * x e₁ * x e₂ := by
  let L : G.edgeSet → G.edgeSet → ℝ := fun e₁ e₂ ↦ (hodgeLaplacianOne G C e₁ e₂ : ℝ)
  have hcurv : ∀ e : G.edgeSet,
      (augmentedFormanCurvature G C e.val : ℝ) = L e e - ∑ e' ∈ Finset.univ.erase e, |L e e'| := by
    intro e
    have hR : (augmentedFormanCurvature G C e.val : ℝ) =
        ((hodgeLaplacianOne G C e e -
          ∑ e' ∈ Finset.univ.erase e, |hodgeLaplacianOne G C e e'| : ℤ) : ℝ) := by
      rw [hodgeLaplacianOne_diag_sub_sum_abs_offDiag_eq G C e]
    simpa [L] using hR
  have hquad :
      (∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, L e₁ e₂ * x e₁ * x e₂) =
        (∑ e : G.edgeSet, L e e * (x e) ^ 2) +
          ∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁, L e₁ e₂ * x e₁ * x e₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun e₂ ↦ L e₁ e₂ * x e₁ * x e₂) (Finset.mem_univ e₁)]
    ring
  have hswap :
      (∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂| * (x e₂) ^ 2) =
        ∑ e₁ : G.edgeSet, (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂|) * (x e₁) ^ 2 := by
    have h1 : ∀ e₁ : G.edgeSet,
        (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂| * (x e₂) ^ 2) =
          ∑ e₂ : G.edgeSet, if e₂ ≠ e₁ then |L e₁ e₂| * (x e₂) ^ 2 else 0 := fun e₁ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext e₂; simp
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter,
      show (Finset.univ.filter fun e₁ : G.edgeSet ↦ e₂ ≠ e₁) = Finset.univ.erase e₂ by
        ext e₁; simp [ne_comm]]
    exact Finset.sum_congr rfl fun e₁ _ ↦ by
      have : L e₁ e₂ = L e₂ e₁ := by dsimp [L]; exact_mod_cast hodgeLaplacianOne_symm G C e₁ e₂
      rw [this]
  have hnonneg :
      0 ≤ ∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁,
        (|L e₁ e₂| * ((x e₁) ^ 2 + (x e₂) ^ 2) + 2 * L e₁ e₂ * x e₁ * x e₂) :=
    Finset.sum_nonneg fun e₁ _ ↦ Finset.sum_nonneg fun e₂ _ ↦
      (le_total 0 (L e₁ e₂)).elim
        (fun h ↦ by rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x e₁ + x e₂)])
        (fun h ↦ by rw [abs_of_nonpos h]; nlinarith [sq_nonneg (x e₁ - x e₂)])
  have hexpand :
      (∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁,
        (|L e₁ e₂| * ((x e₁) ^ 2 + (x e₂) ^ 2) + 2 * L e₁ e₂ * x e₁ * x e₂)) =
      2 * (∑ e₁ : G.edgeSet, (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂|) * (x e₁) ^ 2) +
        2 * (∑ e₁ : G.edgeSet, ∑ e₂ ∈ Finset.univ.erase e₁, L e₁ e₂ * x e₁ * x e₂) := by
    have hsplit : ∀ e₁ : G.edgeSet,
        (∑ e₂ ∈ Finset.univ.erase e₁,
          (|L e₁ e₂| * ((x e₁) ^ 2 + (x e₂) ^ 2) + 2 * L e₁ e₂ * x e₁ * x e₂)) =
        (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂|) * (x e₁) ^ 2 +
          (∑ e₂ ∈ Finset.univ.erase e₁, |L e₁ e₂| * (x e₂) ^ 2) +
          2 * (∑ e₂ ∈ Finset.univ.erase e₁, L e₁ e₂ * x e₁ * x e₂) := fun e₁ ↦ by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hswap]; ring
  have hcurv_sum :
      (∑ e : G.edgeSet, (augmentedFormanCurvature G C e.val : ℝ) * (x e) ^ 2) =
        (∑ e : G.edgeSet, L e e * (x e) ^ 2) -
          ∑ e : G.edgeSet, (∑ e' ∈ Finset.univ.erase e, |L e e'|) * (x e) ^ 2 := by
    simp_rw [hcurv, sub_mul, Finset.sum_sub_distrib]
  change _ ≤ ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, L e₁ e₂ * x e₁ * x e₂
  linarith

/-- **Discrete Bochner Vanishing Theorem**: if every edge of $G$ has strictly positive
$\mathcal{AF}_{\mathcal{C}}(e)$, then every $L_1$-harmonic real $1$-cochain vanishes. -/
theorem eq_zero_of_harmonic_of_pos_augmentedFormanCurvature {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : Finset (SimpleCycle G)}
    (hpos : ∀ e : G.edgeSet, 0 < augmentedFormanCurvature G C e.val) {x : G.edgeSet → ℝ}
    (hharm : ∀ e₁ : G.edgeSet,
      (∑ e₂ : G.edgeSet, (hodgeLaplacianOne G C e₁ e₂ : ℝ) * x e₂) = 0) : x = 0 := by
  have hquad_zero :
      (∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet,
        (hodgeLaplacianOne G C e₁ e₂ : ℝ) * x e₁ * x e₂) = 0 :=
    Finset.sum_eq_zero fun e₁ _ ↦ by
      rw [show (∑ e₂ : G.edgeSet, (hodgeLaplacianOne G C e₁ e₂ : ℝ) * x e₁ * x e₂) =
            x e₁ * ∑ e₂ : G.edgeSet, (hodgeLaplacianOne G C e₁ e₂ : ℝ) * x e₂ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hharm e₁, mul_zero]
  have hle := hquad_zero ▸ sum_augmentedFormanCurvature_mul_sq_le_hodgeLaplacianOne G C x
  have hnn : ∀ e ∈ (Finset.univ : Finset G.edgeSet),
      0 ≤ (augmentedFormanCurvature G C e.val : ℝ) * (x e) ^ 2 := fun e _ ↦
    mul_nonneg (by exact_mod_cast (hpos e).le) (sq_nonneg _)
  funext e
  have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hle (Finset.sum_nonneg hnn)) e (Finset.mem_univ e)
  exact (mul_eq_zero.mp he0).elim
    (fun h ↦ ((Int.cast_pos.mpr (hpos e) : (0 : ℝ) < _).ne' h).elim) sq_eq_zero_iff.mp

end HodgeLaplacianAndBochner

/-! ### Vertex-Order Independence -/

section OrderIndependence

variable {V : Type*}

private noncomputable def edgeOrderGauge (o₁ o₂ : LinearOrder V) : Sym2 V → ℤ :=
  Sym2.lift
    ⟨fun u v ↦ by
      classical
      exact if u = v then 1
        else if (@LT.lt V o₁.toLT u v ↔ @LT.lt V o₂.toLT u v) then 1 else -1,
      fun u v ↦ by
        classical
        by_cases huv : u = v
        · subst huv; rfl
        · simp only [huv, Ne.symm huv, ↓reduceIte]
          have h1 : @LT.lt V o₁.toLT v u ↔ ¬ @LT.lt V o₁.toLT u v :=
            ⟨@lt_asymm V o₁.toPreorder v u, (@lt_or_gt_of_ne V o₁ u v huv).resolve_left⟩
          have h2 : @LT.lt V o₂.toLT v u ↔ ¬ @LT.lt V o₂.toLT u v :=
            ⟨@lt_asymm V o₂.toPreorder v u, (@lt_or_gt_of_ne V o₂ u v huv).resolve_left⟩
          simp only [h1, h2, not_iff_not]⟩

private lemma abs_edgeOrderGauge (o₁ o₂ : LinearOrder V) (e : Sym2 V) :
    |edgeOrderGauge o₁ o₂ e| = 1 := by
  classical induction e using Sym2.ind with
  | _ u v => dsimp only [edgeOrderGauge, Sym2.lift_mk]; split_ifs <;> decide

private lemma walkSignedChain_eq_gauge_mul (o₁ o₂ : LinearOrder V)
    {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (e : Sym2 V) :
    @walkSignedChain V o₂ G a b p e =
      edgeOrderGauge o₁ o₂ e * @walkSignedChain V o₁ G a b p e := by
  classical
  induction p with
  | nil => simp
  | @cons x y _ h rest ih =>
    rw [@walkSignedChain_cons V o₂, @walkSignedChain_cons V o₁, mul_add, ih]; congr 1
    by_cases hxy : s(x, y) = e
    · subst hxy; dsimp only [edgeOrderGauge, Sym2.lift_mk]
      by_cases h1 : @LT.lt V o₁.toLT x y <;> by_cases h2 : @LT.lt V o₂.toLT x y <;>
        simp [h.ne, h1, h2]
    · simp [hxy]

/-- **Vertex-Order Independence Theorem**: $\mathcal{AF}_{\mathcal{C}}(e)$ is independent of the
choice of linear order on $V$. -/
theorem augmentedFormanCurvature_order_independent [Fintype V] (G : SimpleGraph V)
    (C : Finset (SimpleCycle G)) (e : Sym2 V) (o₁ o₂ : LinearOrder V) :
    @augmentedFormanCurvature V _ o₁ G C e = @augmentedFormanCurvature V _ o₂ G C e := by
  rw [@augmentedFormanCurvature_apply V _ o₁, @augmentedFormanCurvature_apply V _ o₂]
  have hadj_eq :
      (∑ e' ∈ adjacentEdgeFinset G e,
        |@cycleCountMatrix V o₁ G C e e' + @cycleCountMatrix V o₁ G C e' e - 1|) =
      ∑ e' ∈ adjacentEdgeFinset G e,
        |@cycleCountMatrix V o₂ G C e e' + @cycleCountMatrix V o₂ G C e' e - 1| :=
    Finset.sum_congr rfl fun e' he' ↦ by
      have hne : e ≠ e' := ((mem_adjacentEdgeFinset_iff G e e').mp he').1.symm
      rw [@cycleCountMatrix_add_symm_of_ne V o₁ G C e e' hne,
        @cycleCountMatrix_add_symm_of_ne V o₂ G C e e' hne, Finset.filter_congr_decidable]
  have hnonadj_eq :
      (∑ e' ∈ nonAdjacentEdgeFinset G e,
        |@cycleCountMatrix V o₁ G C e e' - @cycleCountMatrix V o₁ G C e' e|) =
      ∑ e' ∈ nonAdjacentEdgeFinset G e,
        |@cycleCountMatrix V o₂ G C e e' - @cycleCountMatrix V o₂ G C e' e| :=
    Finset.sum_congr rfl fun e' he' ↦ by
      have hne' : e ≠ e' := ((mem_nonAdjacentEdgeFinset_iff G e e').mp he').1.symm
      rw [@abs_cycleCountMatrix_sub_eq_abs_sum V o₁ G C e e' hne',
        @abs_cycleCountMatrix_sub_eq_abs_sum V o₂ G C e e' hne']
      have hterm : ∀ γ ∈ C,
          @cycleSignedBoundary V o₂ G γ e * @cycleSignedBoundary V o₂ G γ e' =
            (edgeOrderGauge o₁ o₂ e * edgeOrderGauge o₁ o₂ e') *
              (@cycleSignedBoundary V o₁ G γ e * @cycleSignedBoundary V o₁ G γ e') := fun γ _ ↦ by
        rw [@cycleSignedBoundary_def V o₂, @cycleSignedBoundary_def V o₂,
          walkSignedChain_eq_gauge_mul o₁ o₂, walkSignedChain_eq_gauge_mul o₁ o₂,
          ← @cycleSignedBoundary_def V o₁, ← @cycleSignedBoundary_def V o₁]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, abs_mul, abs_mul,
        abs_edgeOrderGauge, abs_edgeOrderGauge, one_mul, one_mul]
  rw [hadj_eq, hnonadj_eq, Finset.filter_congr_decidable]

/-- Full-graph $\mathcal{AF}_G(e)$ is independent of the choice of vertex linear order. -/
theorem augmentedFormanFull_order_independent [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    (o₁ o₂ : LinearOrder V) :
    @augmentedFormanFull V _ o₁ G e = @augmentedFormanFull V _ o₂ G e :=
  augmentedFormanCurvature_order_independent G G.allSimpleCycles e o₁ o₂

/-- Length-bounded $\mathcal{AF}_n(e)$ is independent of the choice of vertex linear order. -/
theorem augmentedFormanLengthLe_order_independent [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (e : Sym2 V) (o₁ o₂ : LinearOrder V) :
    @augmentedFormanLengthLe V _ o₁ G n e = @augmentedFormanLengthLe V _ o₂ G n e :=
  augmentedFormanCurvature_order_independent G (G.cyclesOfLengthLe n) e o₁ o₂

/-- Real-valued full-graph $\mathcal{AF}_G(e)$ is independent of the vertex linear order. -/
theorem afrcCurvature_order_independent [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    (o₁ o₂ : LinearOrder V) :
    @afrcCurvature V _ o₁ G e = @afrcCurvature V _ o₂ G e := by
  rw [@afrcCurvature_def V _ o₁, @afrcCurvature_def V _ o₂,
    augmentedFormanFull_order_independent G e o₁ o₂]

/-- Real-valued length-bounded $\mathcal{AF}_n(e)$ is independent of the vertex linear order. -/
theorem afrcLeCurvature_order_independent [Fintype V] (G : SimpleGraph V) (n : ℕ) (e : Sym2 V)
    (o₁ o₂ : LinearOrder V) :
    @afrcLeCurvature V _ o₁ G n e = @afrcLeCurvature V _ o₂ G n e := by
  rw [@afrcLeCurvature_def V _ o₁, @afrcLeCurvature_def V _ o₂,
    augmentedFormanLengthLe_order_independent G n e o₁ o₂]

end OrderIndependence

/-! ### Explicit Forman–Ricci Augmentation Formula -/

private lemma cycleCountMatrix_add_symm_eq_sum_filter {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (C : Finset (SimpleCycle G)) {e e' : Sym2 V} (hne : e ≠ e') :
    cycleCountMatrix C e e' + cycleCountMatrix C e' e =
      ∑ γ ∈ C.filter (fun γ ↦ e ∈ γ.edges), if e' ∈ γ.edges then (1 : ℤ) else 0 := by
  rw [cycleCountMatrix_add_symm_of_ne C hne,
    show (C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges) =
      (C.filter fun γ ↦ e ∈ γ.edges).filter fun γ ↦ e' ∈ γ.edges by ext γ; simp [and_assoc],
    Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

section ExplicitAugmentationFormula

variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma card_adjacent_in_simpleCycle (G : SimpleGraph V) {γ : SimpleCycle G} {e : Sym2 V}
    (he : e ∈ γ.edges) : ((adjacentEdgeFinset G e).filter fun e' ↦ e' ∈ γ.edges).card = 2 := by
  have heG := γ.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ v₁ v₂ =>
    have h := card_adjacent_filter_add_two G (fun _ h' ↦ γ.edges_subset_edgeSet h') heG he
    rw [γ.card_edges_incident_of_mem ⟨s(v₁, v₂), he, Sym2.mem_mk_left v₁ v₂⟩,
      γ.card_edges_incident_of_mem ⟨s(v₁, v₂), he, Sym2.mem_mk_right v₁ v₂⟩] at h
    exact Nat.add_right_cancel h

private lemma sum_adjacent_cycleCountMatrix_add (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    (e : Sym2 V) :
    (∑ e' ∈ adjacentEdgeFinset G e,
      (cycleCountMatrix C e e' + cycleCountMatrix C e' e)) =
      2 * cycleCountMatrix C e e := by
  rw [Finset.sum_congr rfl fun e' he' ↦
        cycleCountMatrix_add_symm_eq_sum_filter C
          ((mem_adjacentEdgeFinset_iff G e e').mp he').1.symm,
    Finset.sum_comm,
    Finset.sum_congr rfl fun γ hγ ↦ show
        (∑ e' ∈ adjacentEdgeFinset G e, if e' ∈ γ.edges then (1 : ℤ) else 0) = 2 by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_adjacent_in_simpleCycle G (Finset.mem_filter.mp hγ).2,
    Finset.sum_const, cycleCountMatrix_self]
  simp [mul_comm]

private lemma int_abs_sub_one_eq {m : ℤ} (hm : 0 ≤ m) : |m - 1| = m + 1 - 2 * min m 1 := by
  by_cases h0 : m = 0
  · subst h0; decide
  · rw [abs_of_nonneg (by omega), min_eq_right (by omega : 1 ≤ m)]; ring

/-- **Explicit Forman–Ricci Augmentation Formula**: for every edge $e \in E(G)$ and cycle
collection $\mathcal{C}$,
$\mathcal{AF}_{\mathcal{C}}(e) = \mathcal{F}_G(e) - \Gamma_{\mathcal{C}}(e, e) +
2 \sum_{e' \sim e} \min\{\Gamma_{\mathcal{C}}(e, e') + \Gamma_{\mathcal{C}}(e', e), 1\} -
\sum_{e' \not\sim e} |\Gamma_{\mathcal{C}}(e, e') - \Gamma_{\mathcal{C}}(e', e)|$. -/
theorem augmentedFormanCurvature_eq_formanRicciEdge_aug (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (SimpleCycle G)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    augmentedFormanCurvature G C e =
      G.formanRicciEdge e - cycleCountMatrix C e e +
        2 * (∑ e' ∈ adjacentEdgeFinset G e,
          min (cycleCountMatrix C e e' + cycleCountMatrix C e' e) 1) -
        ∑ e' ∈ nonAdjacentEdgeFinset G e,
          |cycleCountMatrix C e e' - cycleCountMatrix C e' e| := by
  induction e using Sym2.ind with
  | _ v₁ v₂ =>
    have hadj : G.Adj v₁ v₂ := he
    rw [augmentedFormanCurvature_def, formanRicciEdge_mk]
    have hadj_abs :
        (∑ e' ∈ adjacentEdgeFinset G s(v₁, v₂),
          |cycleCountMatrix C s(v₁, v₂) e' + cycleCountMatrix C e' s(v₁, v₂) - 1|) =
        2 * cycleCountMatrix C s(v₁, v₂) s(v₁, v₂) +
          ((adjacentEdgeFinset G s(v₁, v₂)).card : ℤ) -
          2 * ∑ e' ∈ adjacentEdgeFinset G s(v₁, v₂),
            min (cycleCountMatrix C s(v₁, v₂) e' + cycleCountMatrix C e' s(v₁, v₂)) 1 := by
      rw [Finset.sum_congr rfl fun e' _ ↦ int_abs_sub_one_eq
            (add_nonneg (cycleCountMatrix_nonneg C _ _) (cycleCountMatrix_nonneg C _ _)),
        Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_adjacent_cycleCountMatrix_add,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hdeg := card_adjacentEdgeFinset_add_two G hadj
    have hdegZ : ((adjacentEdgeFinset G s(v₁, v₂)).card : ℤ) =
        (G.degree v₁ : ℤ) + (G.degree v₂ : ℤ) - 2 := by omega
    rw [hadj_abs, hdegZ]; ring

/-- The sum $\sum_{e' \sim e} \min\{\Gamma_{\mathcal{C}}(e, e') + \Gamma_{\mathcal{C}}(e', e), 1\}$
counts the adjacent edges $e' \sim e$ sharing at least one cycle in $\mathcal{C}$ with $e$. -/
theorem sum_adjacent_min_eq_card_sharing_cycle (G : SimpleGraph V) (C : Finset (SimpleCycle G))
    (e : Sym2 V) :
    (∑ e' ∈ adjacentEdgeFinset G e,
      min (cycleCountMatrix C e e' + cycleCountMatrix C e' e) 1) =
      (((adjacentEdgeFinset G e).filter fun e' ↦
        ∃ γ ∈ C, e ∈ γ.edges ∧ e' ∈ γ.edges).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  rw [cycleCountMatrix_add_symm_of_ne C ((mem_adjacentEdgeFinset_iff G e e').mp he').1.symm]
  by_cases hex : ∃ γ ∈ C, e ∈ γ.edges ∧ e' ∈ γ.edges
  · rcases hex with ⟨γ₀, hγ₀, he₀, he'₀⟩
    have hpos : 1 ≤ ((C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges).card : ℤ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀, he₀, he'₀⟩⟩)
    rw [min_eq_right hpos, ite_eq_left_iff.mpr fun h ↦ (h ⟨γ₀, hγ₀, he₀, he'₀⟩).elim, Nat.cast_one]
  · have hemp : (C.filter fun γ ↦ e ∈ γ.edges ∧ e' ∈ γ.edges) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun γ hγ ⟨h1, h2⟩ ↦ hex ⟨γ, hγ, h1, h2⟩
    simp [hex, hemp]

/-- Degree upper bound on the positive neighbor contribution: for $s(v_1, v_2) \in E(G)$,
$2 \sum_{e' \sim s(v_1, v_2)} \min\{\Gamma_{\mathcal{C}}(e, e') + \Gamma_{\mathcal{C}}(e', e), 1\}
\le 2 (\deg_G(v_1) + \deg_G(v_2) - 2)$. -/
theorem two_mul_sum_adjacent_min_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (SimpleCycle G)) {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    2 * (∑ e' ∈ adjacentEdgeFinset G s(v₁, v₂),
      min (cycleCountMatrix C s(v₁, v₂) e' + cycleCountMatrix C e' s(v₁, v₂)) 1) ≤
      2 * ((G.degree v₁ : ℤ) + (G.degree v₂ : ℤ) - 2) := by
  rw [sum_adjacent_min_eq_card_sharing_cycle]
  have hle := Finset.card_filter_le (adjacentEdgeFinset G s(v₁, v₂))
    fun e' ↦ ∃ γ ∈ C, s(v₁, v₂) ∈ γ.edges ∧ e' ∈ γ.edges
  have hdeg := card_adjacentEdgeFinset_add_two G hadj
  omega

end ExplicitAugmentationFormula

/-! ### Quasi-Convex, Triangle, Bipartite, and Acyclic Specializations -/

section AcyclicAndEmpty

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Augmenting with the empty cycle collection recovers $\mathcal{F}_G(e)$ on $e \in E(G)$. -/
theorem augmentedFormanCurvature_empty (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V}
    (he : e ∈ G.edgeSet) : augmentedFormanCurvature G ∅ e = G.formanRicciEdge e := by
  rw [augmentedFormanCurvature_eq_formanRicciEdge_aug G ∅ he]; simp

/-- For $n < 3$, $\mathcal{AF}_n(e) = \mathcal{F}_G(e)$ on every edge $e \in E(G)$. -/
theorem augmentedFormanLengthLe_of_lt_three (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hn : n < 3) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    augmentedFormanLengthLe G n e = G.formanRicciEdge e := by
  rw [augmentedFormanLengthLe_def, cyclesOfLengthLe_eq_empty_of_lt_three G hn,
    augmentedFormanCurvature_empty G he]

/-- On an acyclic finite simple graph $G$, $\mathcal{AF}_G(e) = \mathcal{F}_G(e)$ on $E(G)$. -/
theorem IsAcyclic.augmentedFormanFull_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    augmentedFormanFull G e = G.formanRicciEdge e := by
  rw [augmentedFormanFull_def, hG.allSimpleCycles_eq_empty, augmentedFormanCurvature_empty G he]

/-- On an acyclic finite simple graph $G$, $\mathcal{AF}_n(e) = \mathcal{F}_G(e)$ for all $n$. -/
theorem IsAcyclic.augmentedFormanLengthLe_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (n : ℕ) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    augmentedFormanLengthLe G n e = G.formanRicciEdge e := by
  rw [augmentedFormanLengthLe_def, hG.cyclesOfLengthLe_eq_empty n,
    augmentedFormanCurvature_empty G he]

/-- Real-valued acyclic identity: `afrcCurvature G e = G.frcCurvature e` on $e \in E(G)$. -/
theorem IsAcyclic.afrcCurvature_eq_frcCurvature {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : afrcCurvature G e = G.frcCurvature e := by
  classical rw [afrcCurvature_def, frcCurvature_eq_formanRicciEdge, hG.augmentedFormanFull_eq he]

/-- Real-valued length-bounded acyclic identity: `afrcLeCurvature G n e = G.frcCurvature e`. -/
theorem IsAcyclic.afrcLeCurvature_eq_frcCurvature {G : SimpleGraph V} (hG : G.IsAcyclic)
    (n : ℕ) {e : Sym2 V} (he : e ∈ G.edgeSet) : afrcLeCurvature G n e = G.frcCurvature e := by
  classical
  rw [afrcLeCurvature_def, frcCurvature_eq_formanRicciEdge, hG.augmentedFormanLengthLe_eq n he]

end AcyclicAndEmpty

section IndependentCyclesAndTriangles

variable {V : Type*}

/-- Predicate asserting that a finite cycle collection $\mathcal{C}$ is *quasi-convex*
(independent): any two distinct cycles in $\mathcal{C}$ share at most one edge. -/
def IsIndependentCycleSet [DecidableEq V] {G : SimpleGraph V}
    (C : Finset (SimpleCycle G)) : Prop :=
  ∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ ≠ γ₂ → (γ₁.edges ∩ γ₂.edges).card ≤ 1

@[simp, grind =]
lemma isIndependentCycleSet_iff [DecidableEq V] {G : SimpleGraph V}
    (C : Finset (SimpleCycle G)) :
    IsIndependentCycleSet C ↔
      ∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ ≠ γ₂ → (γ₁.edges ∩ γ₂.edges).card ≤ 1 := Iff.rfl

private lemma card_nonAdjacent_in_simpleCycle [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {γ : SimpleCycle G} {e : Sym2 V} (he : e ∈ γ.edges) :
    ((nonAdjacentEdgeFinset G e).filter fun e' ↦ e' ∈ γ.edges).card + 3 = γ.length := by
  have hpart : γ.edges.erase e =
      ((adjacentEdgeFinset G e).filter fun e' ↦ e' ∈ γ.edges) ∪
        ((nonAdjacentEdgeFinset G e).filter fun e' ↦ e' ∈ γ.edges) := by
    ext e'
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
      mem_adjacentEdgeFinset_iff, mem_nonAdjacentEdgeFinset_iff]
    refine ⟨fun ⟨hne, hγ'⟩ ↦ ?_, fun h ↦ h.elim (fun x ↦ ⟨x.1.1, x.2⟩) (fun x ↦ ⟨x.1.1, x.2⟩)⟩
    by_cases hsh : ∃ v : V, v ∈ e ∧ v ∈ e'
    · exact Or.inl ⟨⟨hne, γ.edges_subset_edgeSet hγ', hsh⟩, hγ'⟩
    · exact Or.inr ⟨⟨hne, γ.edges_subset_edgeSet hγ', fun v hv₁ hv₂ ↦ hsh ⟨v, hv₁, hv₂⟩⟩, hγ'⟩
  have hdisj : Disjoint ((adjacentEdgeFinset G e).filter fun e' ↦ e' ∈ γ.edges)
      ((nonAdjacentEdgeFinset G e).filter fun e' ↦ e' ∈ γ.edges) :=
    Finset.disjoint_left.mpr fun e' h₁ h₂ ↦
      let ⟨v, hv₁, hv₂⟩ := ((mem_adjacentEdgeFinset_iff G e e').mp (Finset.mem_filter.mp h₁).1).2.2
      ((mem_nonAdjacentEdgeFinset_iff G e e').mp (Finset.mem_filter.mp h₂).1).2.2 v hv₁ hv₂
  have hc := Finset.card_erase_add_one he
  rw [hpart, Finset.card_union_of_disjoint hdisj, card_adjacent_in_simpleCycle G he,
    ← SimpleCycle.length_def] at hc
  omega

/-- **Quasi-Convex (Independent Cycle-Set) Formula**: if `IsIndependentCycleSet C` and
$e \in E(G)$, then $\mathcal{AF}_{\mathcal{C}}(e) = \mathcal{F}_G(e) +
\sum_{\gamma \in \mathcal{C},\, e \in \gamma} (6 - |\gamma|)$. -/
theorem augmentedFormanCurvature_of_isIndependentCycleSet [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset (SimpleCycle G)}
    (hC : IsIndependentCycleSet C) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    augmentedFormanCurvature G C e =
      G.formanRicciEdge e + ∑ γ ∈ C.filter (fun γ ↦ e ∈ γ.edges), (6 - (γ.length : ℤ)) := by
  rw [augmentedFormanCurvature_eq_formanRicciEdge_aug G C he]
  have hpair_le_one : ∀ {e' : Sym2 V}, e ≠ e' →
      cycleCountMatrix C e e' + cycleCountMatrix C e' e ≤ 1 := by
    intro e' hne; rw [cycleCountMatrix_add_symm_of_ne C hne]; norm_cast
    refine Finset.card_le_one.mpr fun γ₁ h₁ γ₂ h₂ ↦ by_contra fun hγne ↦ ?_
    have hm1 := Finset.mem_filter.mp h₁; have hm2 := Finset.mem_filter.mp h₂
    have hsub : ({e, e'} : Finset (Sym2 V)) ⊆ γ₁.edges ∩ γ₂.edges := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Finset.mem_inter.mpr ⟨hm1.2.1, hm2.2.1⟩)
        (fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ Finset.mem_inter.mpr ⟨hm1.2.2, hm2.2.2⟩)
    have hc2 : ({e, e'} : Finset (Sym2 V)).card = 2 := Finset.card_pair hne
    have hle := (Finset.card_le_card hsub).trans (hC γ₁ hm1.1 γ₂ hm2.1 hγne)
    omega
  have hadj_min :
      (∑ e' ∈ adjacentEdgeFinset G e,
        min (cycleCountMatrix C e e' + cycleCountMatrix C e' e) 1) =
      2 * cycleCountMatrix C e e := by
    rw [Finset.sum_congr rfl fun e' he' ↦
      min_eq_left (hpair_le_one ((mem_adjacentEdgeFinset_iff G e e').mp he').1.symm),
      sum_adjacent_cycleCountMatrix_add]
  have hnonadj_sum :
      (∑ e' ∈ nonAdjacentEdgeFinset G e,
        |cycleCountMatrix C e e' - cycleCountMatrix C e' e|) =
      ∑ γ ∈ C.filter (fun γ ↦ e ∈ γ.edges), ((γ.length : ℤ) - 3) := by
    have habs_eq : ∀ e' ∈ nonAdjacentEdgeFinset G e,
        |cycleCountMatrix C e e' - cycleCountMatrix C e' e| =
          ∑ γ ∈ C.filter (fun γ ↦ e ∈ γ.edges), if e' ∈ γ.edges then (1 : ℤ) else 0 := by
      intro e' he'
      have hne : e ≠ e' := ((mem_nonAdjacentEdgeFinset_iff G e e').mp he').1.symm
      have ha := cycleCountMatrix_nonneg C e e'; have hb := cycleCountMatrix_nonneg C e' e
      have hle1 := hpair_le_one hne
      rw [show |cycleCountMatrix C e e' - cycleCountMatrix C e' e| =
            cycleCountMatrix C e e' + cycleCountMatrix C e' e by
          by_cases ha0 : cycleCountMatrix C e e' = 0
          · rw [ha0, zero_sub, zero_add, abs_neg, abs_of_nonneg hb]
          · have hb0 : cycleCountMatrix C e' e = 0 := by omega
            rw [hb0, sub_zero, add_zero, abs_of_nonneg ha],
        cycleCountMatrix_add_symm_eq_sum_filter C hne]
    rw [Finset.sum_congr rfl habs_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hlen := card_nonAdjacent_in_simpleCycle G (Finset.mem_filter.mp hγ).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; omega
  rw [hadj_min, hnonadj_sum, cycleCountMatrix_self]
  have h3 : 3 * (((C.filter fun γ ↦ e ∈ γ.edges).card : ℤ)) =
      ∑ _ ∈ C.filter (fun γ ↦ e ∈ γ.edges), (3 : ℤ) := by simp [mul_comm]
  have hdiff :
      (∑ _ ∈ C.filter (fun γ ↦ e ∈ γ.edges), (3 : ℤ)) -
        (∑ γ ∈ C.filter (fun γ ↦ e ∈ γ.edges), ((γ.length : ℤ) - 3)) =
      ∑ γ ∈ C.filter (fun γ ↦ e ∈ γ.edges), (6 - (γ.length : ℤ)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Length-grouped form of the quasi-convex formula over `n ∈ Finset.Icc 3 (Fintype.card V)`. -/
theorem augmentedFormanCurvature_of_isIndependentCycleSet_by_length [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset (SimpleCycle G)}
    (hC : IsIndependentCycleSet C) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    augmentedFormanCurvature G C e =
      G.formanRicciEdge e +
        ∑ n ∈ Finset.Icc 3 (Fintype.card V),
          (6 - (n : ℤ)) *
            ((C.filter fun γ ↦ γ.length = n ∧ e ∈ γ.edges).card : ℤ) := by
  rw [augmentedFormanCurvature_of_isIndependentCycleSet G hC he]; congr 1
  let S := C.filter fun γ ↦ e ∈ γ.edges
  have hmaps : ∀ γ ∈ S, γ.length ∈ Finset.Icc 3 (Fintype.card V) := fun γ _ ↦
    Finset.mem_Icc.mpr ⟨γ.three_le_length, γ.length_le_card⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun γ ↦ 6 - (γ.length : ℤ))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfib : (S.filter fun γ ↦ γ.length = n) =
      C.filter fun γ ↦ γ.length = n ∧ e ∈ γ.edges := by
    ext γ; simp only [S, Finset.mem_filter]; tauto
  rw [Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2],
    Finset.sum_const, hfib, nsmul_eq_mul, mul_comm]

private lemma not_reverse_eq_nil_local {G : SimpleGraph V} {u v : V} {q : G.Walk u v}
    (hq : ¬ q.Nil) : ∀ h : v = u, q.reverse ≠ h ▸ Walk.nil := by
  rintro rfl hrev; apply hq; rw [← Walk.length_eq_zero_iff, ← Walk.length_reverse, hrev]; rfl

private lemma triangle_walk_edges_eq [DecidableEq V] {G : SimpleGraph V}
    {v₁ v₂ : V} (c₁ : G.Walk v₁ v₁) (hc₁ : c₁.IsCycle) (hlen₁ : c₁.length = 3)
    (he₁ : s(v₁, v₂) ∈ c₁.edges) :
    ∃ w : V, G.Adj v₁ w ∧ G.Adj v₂ w ∧
      (SimpleCycle.ofWalk c₁ hc₁).edges = {s(v₁, v₂), s(v₂, w), s(w, v₁)} := by
  have hex_c₂ : ∃ (c₂ : G.Walk v₁ v₁) (hc₂ : c₂.IsCycle),
      c₂.length = 3 ∧ c₂.snd = v₂ ∧
        SimpleCycle.ofWalk c₂ hc₂ = SimpleCycle.ofWalk c₁ hc₁ := by
    cases c₁ with
    | nil => exact (hc₁.ne_nil rfl).elim
    | @cons _ x _ h₁ q =>
      rcases (Walk.cons_isCycle_iff q h₁).mp hc₁ with ⟨hq, _⟩
      simp only [Walk.edges_cons, List.mem_cons] at he₁
      rcases he₁ with heq | hmem_q
      · have hv₂x : v₂ = x :=
          (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ (h₁.ne h.1).elim)
        exact ⟨Walk.cons h₁ q, hc₁, hlen₁, by simpa using hv₂x.symm, rfl⟩
      · have hv₂_snd := hq.reverse.eq_snd_of_mem_edges
          (by rwa [Walk.edges_reverse, List.mem_reverse])
        have hrev_snd : (Walk.cons h₁ q).reverse.snd = v₂ := by
          rw [Walk.reverse_cons]
          cases hqr : q.reverse with
          | nil => exact (not_reverse_eq_nil_local (Walk.not_nil_of_isCycle_cons hc₁) rfl hqr).elim
          | cons _ _ => rw [hv₂_snd, hqr]; simp
        exact ⟨(Walk.cons h₁ q).reverse, hc₁.reverse,
          by rw [Walk.length_reverse]; exact hlen₁, hrev_snd, SimpleCycle.ofWalk_reverse _ hc₁⟩
  obtain ⟨c₂, _, hlen₂, hsnd₂, hof₂⟩ := hex_c₂
  cases c₂ with
  | nil => simp at hlen₂
  | @cons _ x _ _ r₁ =>
    have hxv₂ : x = v₂ := by simpa using hsnd₂
    subst hxv₂
    cases r₁ with
    | nil => simp at hlen₂
    | @cons _ w _ h2w r₂ =>
      cases r₂ with
      | nil => simp at hlen₂
      | @cons _ _ _ hwz r₃ =>
        cases r₃ with
        | cons _ _ => simp only [Walk.length_cons] at hlen₂; omega
        | nil =>
          exact ⟨w, hwz.symm, h2w, by
            rw [← congr_arg SimpleCycle.edges hof₂]; ext a; simp [SimpleCycle.mem_edges_ofWalk_iff]⟩

private lemma triangle_simpleCycle_edges_eq [DecidableEq V] {G : SimpleGraph V}
    {γ : SimpleCycle G} (hlen : γ.length = 3) {v₁ v₂ : V} (he : s(v₁, v₂) ∈ γ.edges) :
    ∃ w : V, G.Adj v₁ w ∧ G.Adj v₂ w ∧ γ.edges = {s(v₁, v₂), s(v₂, w), s(w, v₁)} := by
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hlen
  have hv₁ : v₁ ∈ c.support := c.fst_mem_support_of_mem_edges he
  obtain ⟨w, hw₁, hw₂, hE⟩ :=
    triangle_walk_edges_eq (c.rotate v₁ hv₁) (hc.rotate hv₁) (by simpa using hlen)
      ((c.rotate_edges v₁ hv₁).mem_iff.mpr he)
  rw [SimpleCycle.ofWalk_rotate c hc hv₁] at hE
  exact ⟨w, hw₁, hw₂, hE⟩

private lemma triangle_third_vertex_eq [DecidableEq V] {G : SimpleGraph V}
    {v₁ v₂ w₁ w₂ : V} (hadj : G.Adj v₁ v₂) (hw₁ : G.Adj v₁ w₁) (hw₂ : G.Adj v₂ w₁)
    (hm : s(v₂, w₁) ∈ ({s(v₁, v₂), s(v₂, w₂), s(w₂, v₁)} : Finset (Sym2 V)) ∨
          s(w₁, v₁) ∈ ({s(v₁, v₂), s(v₂, w₂), s(w₂, v₁)} : Finset (Sym2 V))) :
    w₁ = w₂ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with (h | h | h) | (h | h | h) <;>
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact h1 | exact h2 | exact (hadj.ne h1.symm).elim | exact (hadj.ne h2).elim |
      exact (hw₁.ne h1.symm).elim | exact (hw₁.ne h2.symm).elim |
      exact (hw₂.ne h1.symm).elim | exact (hw₂.ne h2.symm).elim

/-- In every finite simple graph $G$, `G.cyclesOfLengthLe 3` is an independent cycle set. -/
theorem isIndependentCycleSet_cyclesOfLengthLe_three [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsIndependentCycleSet (G.cyclesOfLengthLe 3) := by
  rw [isIndependentCycleSet_iff]
  intro γ₁ h₁ γ₂ h₂ hne
  have hl₁ := le_antisymm ((mem_cyclesOfLengthLe_iff G 3 γ₁).mp h₁) γ₁.three_le_length
  have hl₂ := le_antisymm ((mem_cyclesOfLengthLe_iff G 3 γ₂).mp h₂) γ₂.three_le_length
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by_contra fun he_ne ↦ ?_
  rcases Finset.mem_inter.mp he₁ with ⟨he₁₁, he₁₂⟩
  rcases Finset.mem_inter.mp he₂ with ⟨he₂₁, he₂₂⟩
  induction e₁ using Sym2.ind with
  | _ v₁ v₂ =>
    have hadj12 : G.Adj v₁ v₂ := γ₁.edges_subset_edgeSet he₁₁
    obtain ⟨w₁, hw₁₁, hw₁₂, hE₁⟩ := triangle_simpleCycle_edges_eq hl₁ he₁₁
    obtain ⟨w₂, _, _, hE₂⟩ := triangle_simpleCycle_edges_eq hl₂ he₁₂
    rw [hE₁] at he₂₁; rw [hE₂] at he₂₂
    have hw_eq : w₁ = w₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₂₁
      rcases he₂₁ with rfl | rfl | rfl
      · exact (he_ne rfl).elim
      · exact triangle_third_vertex_eq hadj12 hw₁₁ hw₁₂ (Or.inl he₂₂)
      · exact triangle_third_vertex_eq hadj12 hw₁₁ hw₁₂ (Or.inr he₂₂)
    subst hw_eq; exact hne (SimpleCycle.ext (hE₁.trans hE₂.symm))

/-- For $s(v_1, v_2) \in E(G)$, the number of $3$-cycles containing $s(v_1, v_2)$ equals
`(G.commonNeighbors v₁ v₂).ncard`. -/
theorem card_three_cycles_containing_edge_eq_commonNeighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    ((G.cyclesOfLengthLe 3).filter fun γ ↦ s(v₁, v₂) ∈ γ.edges).card =
      (G.commonNeighbors v₁ v₂).ncard := by
  classical
  rw [show (G.commonNeighbors v₁ v₂).ncard = (G.neighborFinset v₁ ∩ G.neighborFinset v₂).card by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [mem_commonNeighbors]]
  have mkTri : ∀ w ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂,
      ∃ γ : SimpleCycle G, γ.length = 3 ∧
        γ.edges = {s(v₁, v₂), s(v₂, w), s(w, v₁)} := fun w hw ↦ by
    have hw₁ := (G.mem_neighborFinset v₁ w).mp (Finset.mem_inter.mp hw).1
    have hw₂ := (G.mem_neighborFinset v₂ w).mp (Finset.mem_inter.mp hw).2
    let c : G.Walk v₁ v₁ := Walk.cons hadj (Walk.cons hw₂ (Walk.cons hw₁.symm Walk.nil))
    have hc : c.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
      ⟨by rw [Walk.isPath_def]; simp [hw₂.ne, hw₁.ne.symm, hadj.ne.symm], by
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun x ↦ hadj.ne x.1) (fun x ↦ hw₁.ne x.1),
          fun h ↦ (Sym2.eq_iff.mp h).elim (fun x ↦ hw₁.ne x.1) (fun x ↦ hw₂.ne x.2)⟩⟩
    exact ⟨SimpleCycle.ofWalk c hc, by simp [c],
      by ext a; simp [c, SimpleCycle.mem_edges_ofWalk_iff]⟩
  refine (Finset.card_bij (fun w hw ↦ Classical.choose (mkTri w hw)) ?_ ?_ ?_).symm
  · intro w hw; obtain ⟨hlen, hE⟩ := Classical.choose_spec (mkTri w hw)
    rw [Finset.mem_filter, mem_cyclesOfLengthLe_iff]; exact ⟨hlen.le, by rw [hE]; simp⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have hset := (Classical.choose_spec (mkTri w₁ hw₁)).2.symm.trans
      ((congr_arg SimpleCycle.edges heq).trans (Classical.choose_spec (mkTri w₂ hw₂)).2)
    exact triangle_third_vertex_eq hadj
      ((G.mem_neighborFinset v₁ w₁).mp (Finset.mem_inter.mp hw₁).1)
      ((G.mem_neighborFinset v₂ w₁).mp (Finset.mem_inter.mp hw₁).2)
      (Or.inl (by rw [← hset]; simp))
  · intro γ hγ; rcases Finset.mem_filter.mp hγ with ⟨hγ3, heγ⟩
    obtain ⟨w, hw₁, hw₂, hE⟩ := triangle_simpleCycle_edges_eq
      (le_antisymm ((mem_cyclesOfLengthLe_iff G 3 γ).mp hγ3) γ.three_le_length) heγ
    have hw_mem : w ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ w).mpr hw₁,
        (G.mem_neighborFinset v₂ w).mpr hw₂⟩
    exact ⟨w, hw_mem, SimpleCycle.ext ((Classical.choose_spec (mkTri w hw_mem)).2.trans hE.symm)⟩

/-- **Explicit Triangle Augmentation Formula**: for $s(v_1, v_2) \in E(G)$,
$\mathcal{AF}_3(s(v_1, v_2)) = \mathcal{F}_G(s(v_1, v_2)) + 3 |N_G(v_1) \cap N_G(v_2)|$. -/
theorem augmentedFormanLengthLe_three_eq [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    augmentedFormanLengthLe G 3 s(v₁, v₂) =
      G.formanRicciEdge s(v₁, v₂) + 3 * ((G.commonNeighbors v₁ v₂).ncard : ℤ) := by
  rw [augmentedFormanLengthLe_def,
    augmentedFormanCurvature_of_isIndependentCycleSet G
      (isIndependentCycleSet_cyclesOfLengthLe_three G) hadj]
  congr 1
  have hconst : ∀ γ ∈ (G.cyclesOfLengthLe 3).filter (fun γ ↦ s(v₁, v₂) ∈ γ.edges),
      6 - (γ.length : ℤ) = 3 := fun γ hγ ↦ by
    rw [le_antisymm ((mem_cyclesOfLengthLe_iff G 3 γ).mp (Finset.mem_filter.mp hγ).1)
      γ.three_le_length]; decide
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_three_cycles_containing_edge_eq_commonNeighbors G hadj]

/-- Real-valued explicit triangle augmentation formula on $s(v_1, v_2) \in E(G)$. -/
theorem afrcLeCurvature_three_eq [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) :
    afrcLeCurvature G 3 s(v₁, v₂) =
      G.frcCurvature s(v₁, v₂) + 3 * ((G.commonNeighbors v₁ v₂).ncard : ℝ) := by
  classical
  rw [afrcLeCurvature_def, frcCurvature_eq_formanRicciEdge, augmentedFormanLengthLe_three_eq G hadj]
  push_cast; ring

/-- On any triangle-free graph (`G.CliqueFree 3`), $\mathcal{AF}_3(e) = \mathcal{F}_G(e)$ on
$e \in E(G)$. -/
theorem CliqueFree.augmentedFormanLengthLe_three_eq [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : augmentedFormanLengthLe G 3 e = G.formanRicciEdge e := by
  induction e using Sym2.ind with
  | _ v₁ v₂ =>
    have hadj : G.Adj v₁ v₂ := he
    rw [SimpleGraph.augmentedFormanLengthLe_three_eq G hadj,
      show G.commonNeighbors v₁ v₂ = ∅ by
        ext w; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hw₁ hw₂ ↦ hcf {v₁, v₂, w} (is3Clique_triple_iff.mpr ⟨hadj, hw₁, hw₂⟩),
      Set.ncard_empty, Nat.cast_zero, mul_zero, add_zero]

/-- **Bipartite $\mathcal{AF}_3 = \mathcal{F}$ Identity**: on any bipartite finite simple graph
$G$, $\mathcal{AF}_3(e) = \mathcal{F}_G(e)$ for every edge $e \in E(G)$. -/
theorem IsBipartite.augmentedFormanLengthLe_three_eq [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : augmentedFormanLengthLe G 3 e = G.formanRicciEdge e :=
  (hbip.cliqueFree (by decide : 2 < 3)).augmentedFormanLengthLe_three_eq he

/-- Real-valued bipartite $\mathcal{AF}_3 = \mathcal{F}$ identity on $e \in E(G)$. -/
theorem IsBipartite.afrcLeCurvature_three_eq_frcCurvature [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    afrcLeCurvature G 3 e = G.frcCurvature e := by
  classical
  rw [afrcLeCurvature_def, frcCurvature_eq_formanRicciEdge,
    hbip.augmentedFormanLengthLe_three_eq he]

end IndependentCyclesAndTriangles

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def k4TriWalk012 : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0) Walk.nil))

private def k4TriWalk023 : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0) Walk.nil))

private def k4QuadWalk0123 : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0) Walk.nil)))

private lemma isCycle_k4TriWalk012 : k4TriWalk012.IsCycle := by
  classical exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private lemma isCycle_k4TriWalk023 : k4TriWalk023.IsCycle := by
  classical exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private lemma isCycle_k4QuadWalk0123 : k4QuadWalk0123.IsCycle := by
  classical exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

/-- Positive non-vacuity witness for `IsIndependentCycleSet` on `Fin 4`: two triangles in $K_4$
sharing one edge (`s(0, 2)`) form an independent cycle set of cardinality $2$. -/
theorem exists_isIndependentCycleSet_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (_ : DecidableEq V) (G : SimpleGraph V)
      (C : Finset (SimpleCycle G)), 2 ≤ C.card ∧ IsIndependentCycleSet C := by
  let γ₁ := SimpleCycle.ofWalk k4TriWalk012 isCycle_k4TriWalk012
  let γ₂ := SimpleCycle.ofWalk k4TriWalk023 isCycle_k4TriWalk023
  have hinter : γ₁.edges ∩ γ₂.edges = {s(0, 2)} := by
    ext x; simp only [Finset.mem_inter, γ₁, γ₂, SimpleCycle.mem_edges_ofWalk_iff, k4TriWalk012,
      k4TriWalk023, Walk.edges_cons, Walk.edges_nil, Finset.mem_singleton]; revert x; decide
  have hne : γ₁ ≠ γ₂ := fun h ↦ by
    have hm : s(0, 1) ∈ γ₁.edges ∩ γ₂.edges :=
      Finset.mem_inter.mpr ⟨by simp [γ₁, k4TriWalk012], by rw [← h]; simp [γ₁, k4TriWalk012]⟩
    rw [hinter] at hm; exact absurd hm (by decide)
  refine ⟨Fin 4, inferInstance, inferInstance, ⊤, {γ₁, γ₂}, by rw [Finset.card_pair hne], ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact (hab rfl).elim
  · rw [Finset.mem_singleton.mp hb', hinter, Finset.card_singleton]
  · rw [Finset.mem_singleton.mp ha', Finset.inter_comm, hinter, Finset.card_singleton]
  · exact (hab ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm)).elim

/-- Negative non-tautology witness for `IsIndependentCycleSet` on `Fin 4`: a triangle and a
$4$-cycle in $K_4$ sharing two edges (`s(0, 1)` and `s(1, 2)`) fail quasi-convexity. -/
theorem exists_not_isIndependentCycleSet_nontrivial :
    ∃ (V : Type) (_ : Nontrivial V) (_ : DecidableEq V) (G : SimpleGraph V)
      (C : Finset (SimpleCycle G)), ¬ IsIndependentCycleSet C := by
  let γ₁ := SimpleCycle.ofWalk k4TriWalk012 isCycle_k4TriWalk012
  let γ₂ := SimpleCycle.ofWalk k4QuadWalk0123 isCycle_k4QuadWalk0123
  refine ⟨Fin 4, inferInstance, inferInstance, ⊤, {γ₁, γ₂}, fun hind ↦ ?_⟩
  have hne : γ₁ ≠ γ₂ := fun h ↦ by
    have hl := congr_arg SimpleCycle.length h
    simp [γ₁, γ₂, k4TriWalk012, k4QuadWalk0123] at hl
  have hsub : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))) ⊆ γ₁.edges ∩ γ₂.edges := fun x hx ↦ by
    simp only [Finset.mem_inter, γ₁, γ₂, SimpleCycle.mem_edges_ofWalk_iff, k4TriWalk012,
      k4QuadWalk0123, Walk.edges_cons, Walk.edges_nil]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp
    · rw [Finset.mem_singleton.mp hx']; simp
  have hle := (Finset.card_le_card hsub).trans (hind γ₁ (by simp) γ₂ (by simp) hne)
  have hc2 : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))).card = 2 := by decide
  omega

end NonVacuityWitnesses

end SimpleGraph
