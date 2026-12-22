module

public import PaperLib.Combinatorics.SimpleGraph.SubdivisionMetric.Defs

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Barycentric Subdivisions of Complete Bipartite Graphs

This module develops the neighborhood geometry, shortest-path distance table, and metric-dimension
regimes for the barycentric subdivision
`(completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision` (`BS(K_{a, b})`), proved under
standard Lean axioms:

1. **Edge parameterization, vertex sets, and closed neighborhoods**: canonical edge constructor
   `bsBipartiteEdge`, equivalence `bsBipartiteEdgeEquiv`, vertex elimination principle
   `bsBipartiteVertex_ind`, vertex classes `barycentricLeft`, `barycentricRight`,
   `barycentricRow`, and `barycentricSubdivVerts`, and closed-neighborhood identities and
   disjointness.
2. **Connectedness, shortest-path distances, and separation**: connectedness of `BS(K_{a, b})`,
   exact `edist` and `dist` formulas across all original and subdivision vertex pairs, and the
   right-part closed-neighborhood symmetric-difference separation criterion.
3. **Metric-dimension regimes and sharpness**: the universal lower bound `b - 1 ≤ metricDim`,
   the large-`b` formula `metricDim = b - 1` when `2 * a ≤ b`, the subcritical strict inequality
   `b - 1 < metricDim` when `2 ≤ b < 2 * a`, the threshold formula `metricDim = b` when
   `b = 2 * a - 2` (`2 ≤ a`), and concrete sharpness checks on `BS(K_{1, 2})` and `BS(K_{2, 2})`.

## Main declarations

All declarations live in namespace `SimpleGraph`:
* `bsBipartiteEdge`, `bsBipartiteEdgeEquiv`, `exists_eq_bsBipartiteEdge`, `bsBipartiteVertex_ind`,
  `barycentricLeft`, `barycentricRight`, `barycentricRow`, `barycentricSubdivVerts`,
  `closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_{inl_inl,inl_inr,inr}`,
  `pairwiseDisjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph`.
* `connected_barycentricSubdivision_completeBipartiteGraph`,
  `barycentricSubdivision_completeBipartiteGraph_edist_inl_inl_inr`,
  `barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inl`,
  `barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_inr`,
  `barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inl`,
  `barycentricSubdivision_completeBipartiteGraph_{edist,dist}_*`,
  `barycentricSubdivision_completeBipartiteGraph_dist_eq_of_ne_one`,
  `barycentricSubdivision_completeBipartiteGraph_{edist,dist}_ne_iff_mem_symmDiff`.
* `sub_one_le_metricDim_barycentricSubdivision_completeBipartiteGraph`,
  `metricDim_barycentricSubdivision_completeBipartiteGraph_of_two_mul_le`,
  `lt_metricDim_barycentricSubdivision_completeBipartiteGraph_of_lt_two_mul`,
  `le_metricDim_barycentricSubdivision_completeBipartiteGraph_of_lt_two_mul`,
  `metricDim_barycentricSubdivision_completeBipartiteGraph_threshold`,
  `metricDim_barycentricSubdivision_completeBipartiteGraph_one_two`,
  `isMetricBasis_barycentricSubdivision_completeBipartiteGraph_one_two`,
  `metricDim_barycentricSubdivision_completeBipartiteGraph_two_two`,
  `not_isMetricGenerator_barycentricSubdivision_completeBipartiteGraph_two_two_singleton`.

## References

* Vidya S, Prasanna Poojary, Bilal Ahmad Rather, Vadiraja Bhatta G R, *Metric Bases of
  Barycentric and Matching Subdivisions of Zero-Divisor Graphs*, arXiv:2609.09896 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Edge Parameterization, Vertex Subsets, and Closed Neighborhoods -/

section BipartiteSetup

/-- The canonical subdivision edge `{q_i, p_j}` in `completeBipartiteGraph (Fin a) (Fin b)`. -/
@[expose] def bsBipartiteEdge (a b : ℕ) (i : Fin a) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeSet := ⟨s(.inl i, .inr j), by simp⟩

theorem bsBipartiteEdge_def (a b : ℕ) (i : Fin a) (j : Fin b) :
    bsBipartiteEdge a b i j = ⟨s(.inl i, .inr j), by simp⟩ := rfl

@[simp, grind =] theorem bsBipartiteEdge_val (a b : ℕ) (i : Fin a) (j : Fin b) :
    (bsBipartiteEdge a b i j).val = s(.inl i, .inr j) := rfl

@[simp, grind =] theorem bsBipartiteEdge_inj {a b : ℕ} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b} :
    bsBipartiteEdge a b i₁ j₁ = bsBipartiteEdge a b i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
  exacts [⟨Sum.inl.inj h1, Sum.inr.inj h2⟩, False.elim (Sum.inl_ne_inr h1)]

@[grind =] theorem mem_bsBipartiteEdge_iff {a b : ℕ} {u : Fin a ⊕ Fin b}
    {i : Fin a} {j : Fin b} : u ∈ (bsBipartiteEdge a b i j).val ↔ u = .inl i ∨ u = .inr j := by
  simp [bsBipartiteEdge_val, Sym2.mem_iff]

theorem inl_mem_bsBipartiteEdge_iff {a b : ℕ} {i' i : Fin a} {j : Fin b} :
    (.inl i' : Fin a ⊕ Fin b) ∈ (bsBipartiteEdge a b i j).val ↔ i' = i := by simp

theorem inr_mem_bsBipartiteEdge_iff {a b : ℕ} {j' : Fin b} {i : Fin a} {j : Fin b} :
    (.inr j' : Fin a ⊕ Fin b) ∈ (bsBipartiteEdge a b i j).val ↔ j' = j := by simp

/-- Equivalence between `Fin a × Fin b` and `(completeBipartiteGraph (Fin a) (Fin b)).edgeSet`. -/
@[expose] def bsBipartiteEdgeEquiv (a b : ℕ) :
    Fin a × Fin b ≃ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet where
  toFun p := bsBipartiteEdge a b p.1 p.2
  invFun e :=
    let fn : Fin a ⊕ Fin b → Fin a ⊕ Fin b → Option (Fin a × Fin b)
      | .inl i, .inr j => some (i, j) | .inr j, .inl i => some (i, j) | _, _ => none
    have hsymm : ∀ u v, fn u v = fn v u := by rintro (i | j) (i' | j') <;> rfl
    have hsome : (e.val.lift ⟨fn, hsymm⟩).isSome := by
      rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at hs; rcases u with i | j <;> rcases v with i' | j' <;> simp_all [fn]
    (e.val.lift ⟨fn, hsymm⟩).get hsome
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at hs; rcases u with i | j <;> rcases v with i' | j'
      exacts [False.elim (by simp at hs), rfl,
        Subtype.ext Sym2.eq_swap, False.elim (by simp at hs)]

@[simp, grind =] theorem bsBipartiteEdgeEquiv_apply (a b : ℕ) (p : Fin a × Fin b) :
    bsBipartiteEdgeEquiv a b p = bsBipartiteEdge a b p.1 p.2 := rfl

@[simp, grind =] theorem bsBipartiteEdgeEquiv_symm_apply (a b : ℕ) (i : Fin a) (j : Fin b) :
    (bsBipartiteEdgeEquiv a b).symm (bsBipartiteEdge a b i j) = (i, j) := rfl

/-- Every edge of `completeBipartiteGraph (Fin a) (Fin b)` equals `bsBipartiteEdge a b i j`
for some `i` and `j`. -/
theorem exists_eq_bsBipartiteEdge {a b : ℕ}
    (e : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    ∃ (i : Fin a) (j : Fin b), e = bsBipartiteEdge a b i j :=
  let p := (bsBipartiteEdgeEquiv a b).symm e
  ⟨p.1, p.2, ((bsBipartiteEdgeEquiv a b).apply_symm_apply e).symm⟩

private lemma bsBipartiteEdge_ind {a b : ℕ}
    {P : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet → Prop}
    (h : ∀ (i : Fin a) (j : Fin b), P (bsBipartiteEdge a b i j))
    (e : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) : P e := by
  obtain ⟨i, j, rfl⟩ := exists_eq_bsBipartiteEdge e; exact h i j

/-- Elimination principle for vertices of `BS(K_{a, b})` into `q_i`, `p_j`, and `u_j^i`. -/
theorem bsBipartiteVertex_ind {a b : ℕ}
    {P : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet → Prop}
    (hq : ∀ i : Fin a, P (.inl (.inl i))) (hp : ∀ j : Fin b, P (.inl (.inr j)))
    (hu : ∀ (i : Fin a) (j : Fin b), P (.inr (bsBipartiteEdge a b i j)))
    (x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) : P x := by
  rcases x with (i | j) | e
  exacts [hq i, hp j, bsBipartiteEdge_ind (P := fun e ↦ P (.inr e)) hu e]

@[elab_as_elim] private lemma bsBipartiteVertex_elim {a b : ℕ}
    {P : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet → Prop}
    (hq : ∀ i : Fin a, P (.inl (.inl i))) (hp : ∀ j : Fin b, P (.inl (.inr j)))
    (hu : ∀ (i : Fin a) (j : Fin b), P (.inr (bsBipartiteEdge a b i j)))
    (x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) : P x :=
  bsBipartiteVertex_ind hq hp hu x

@[grind =] theorem barycentricSubdivision_completeBipartiteGraph_adj_inl_inl_inr
    (a b : ℕ) (i i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.Adj
      (.inl (.inl i)) (.inr (bsBipartiteEdge a b i' j')) ↔ i = i' := by simp

@[grind =] theorem barycentricSubdivision_completeBipartiteGraph_adj_inr_inl_inl
    (a b : ℕ) (i' : Fin a) (j' : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.Adj
      (.inr (bsBipartiteEdge a b i' j')) (.inl (.inl i)) ↔ i = i' := by simp

@[grind =] theorem barycentricSubdivision_completeBipartiteGraph_adj_inl_inr_inr
    (a b : ℕ) (j : Fin b) (i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.Adj
      (.inl (.inr j)) (.inr (bsBipartiteEdge a b i' j')) ↔ j = j' := by simp

@[grind =] theorem barycentricSubdivision_completeBipartiteGraph_adj_inr_inl_inr
    (a b : ℕ) (i' : Fin a) (j' : Fin b) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.Adj
      (.inr (bsBipartiteEdge a b i' j')) (.inl (.inr j)) ↔ j = j' := by simp

/-- The left original-vertex part `S_q = {q_0, ..., q_{a-1}}` in `BS(K_{a, b})`. -/
@[expose] def barycentricLeft (a b : ℕ) :
    Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :=
  Set.range fun i : Fin a ↦ .inl (.inl i)

/-- The right original-vertex part `S_p = {p_0, ..., p_{b-1}}` in `BS(K_{a, b})`. -/
@[expose] def barycentricRight (a b : ℕ) :
    Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :=
  Set.range fun j : Fin b ↦ .inl (.inr j)

/-- Row `U^i = {u_j^i : j < b}` of subdivision vertices incident to `q_i` in `BS(K_{a, b})`. -/
@[expose] def barycentricRow (a b : ℕ) (i : Fin a) :
    Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :=
  Set.range fun j : Fin b ↦ .inr (bsBipartiteEdge a b i j)

/-- The set `U` of all edge-subdivision vertices in `BS(K_{a, b})`. -/
@[expose] def barycentricSubdivVerts (a b : ℕ) :
    Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :=
  Set.range Sum.inr

theorem barycentricLeft_def (a b : ℕ) :
    barycentricLeft a b = Set.range fun i : Fin a ↦ .inl (.inl i) := rfl

theorem barycentricRight_def (a b : ℕ) :
    barycentricRight a b = Set.range fun j : Fin b ↦ .inl (.inr j) := rfl

theorem barycentricRow_def (a b : ℕ) (i : Fin a) :
    barycentricRow a b i = Set.range fun j : Fin b ↦ .inr (bsBipartiteEdge a b i j) := rfl

theorem barycentricSubdivVerts_def (a b : ℕ) :
    barycentricSubdivVerts a b = Set.range Sum.inr := rfl

theorem mem_barycentricLeft_iff {a b : ℕ}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ barycentricLeft a b ↔ ∃ i : Fin a, x = .inl (.inl i) := by
  simp [barycentricLeft, eq_comm]

theorem mem_barycentricRight_iff {a b : ℕ}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ barycentricRight a b ↔ ∃ j : Fin b, x = .inl (.inr j) := by
  simp [barycentricRight, eq_comm]

theorem mem_barycentricRow_iff {a b : ℕ} {i : Fin a}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ barycentricRow a b i ↔ ∃ j : Fin b, x = .inr (bsBipartiteEdge a b i j) := by
  simp [barycentricRow, eq_comm]

theorem mem_barycentricSubdivVerts_iff {a b : ℕ}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ barycentricSubdivVerts a b ↔
      ∃ e : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet, x = .inr e := by
  simp [barycentricSubdivVerts, eq_comm]

@[simp] theorem inl_inl_mem_barycentricLeft (a b : ℕ) (i : Fin a) :
    (.inl (.inl i) : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
      barycentricLeft a b := ⟨i, rfl⟩

@[simp] theorem inl_inr_notMem_barycentricLeft (a b : ℕ) (j : Fin b) :
    (.inl (.inr j) : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
      barycentricLeft a b := by simp [barycentricLeft]

@[simp] theorem inr_notMem_barycentricLeft (a b : ℕ)
    (e : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    (.inr e : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
      barycentricLeft a b := by simp [barycentricLeft]

@[simp] theorem inl_inr_mem_barycentricRight (a b : ℕ) (j : Fin b) :
    (.inl (.inr j) : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
      barycentricRight a b := ⟨j, rfl⟩

@[simp] theorem inl_inl_notMem_barycentricRight (a b : ℕ) (i : Fin a) :
    (.inl (.inl i) : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
      barycentricRight a b := by simp [barycentricRight]

@[simp] theorem inr_notMem_barycentricRight (a b : ℕ)
    (e : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    (.inr e : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
      barycentricRight a b := by simp [barycentricRight]

@[simp] theorem inl_notMem_barycentricRow (a b : ℕ) (i : Fin a) (u : Fin a ⊕ Fin b) :
    (.inl u : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
      barycentricRow a b i := by simp [barycentricRow]

@[simp] theorem inr_bsBipartiteEdge_mem_barycentricRow_iff (a b : ℕ) (i i' : Fin a) (j : Fin b) :
    (.inr (bsBipartiteEdge a b i' j) :
        (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
      barycentricRow a b i ↔ i' = i := by simp [barycentricRow, eq_comm]

@[simp] theorem inl_notMem_barycentricSubdivVerts (a b : ℕ) (u : Fin a ⊕ Fin b) :
    (.inl u : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
      barycentricSubdivVerts a b := by simp [barycentricSubdivVerts]

@[simp] theorem inr_mem_barycentricSubdivVerts (a b : ℕ)
    (e : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    (.inr e : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
      barycentricSubdivVerts a b := ⟨e, rfl⟩

/-- The rows `U^i` partition `barycentricSubdivVerts a b`. -/
theorem iUnion_barycentricRow_eq (a b : ℕ) :
    (⋃ i : Fin a, barycentricRow a b i) = barycentricSubdivVerts a b := by
  ext x; induction x using bsBipartiteVertex_elim <;> simp

/-- Distinct rows `barycentricRow a b i` are pairwise disjoint. -/
theorem pairwiseDisjoint_barycentricRow (a b : ℕ) :
    (Set.univ : Set (Fin a)).PairwiseDisjoint (barycentricRow a b) := by
  intro i₁ _ i₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨_, rfl⟩ := mem_barycentricRow_iff.mp hx₁
  obtain ⟨_, hEq⟩ := mem_barycentricRow_iff.mp hx₂
  exact hne (bsBipartiteEdge_inj.mp (Sum.inr.inj hEq)).1

/-- Each row `barycentricRow a b i` has cardinality `b`. -/
theorem ncard_barycentricRow (a b : ℕ) (i : Fin a) : (barycentricRow a b i).ncard = b := by
  rw [barycentricRow_def, Set.ncard_range_of_injective (fun _ _ h ↦
    (bsBipartiteEdge_inj.mp (Sum.inr.inj h)).2), Nat.card_fin]

/-- Closed neighborhood of a left original vertex `q_i` in `BS(K_{a, b})`. -/
theorem closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inl
    (a b : ℕ) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inl i)) =
      insert (.inl (.inl i)) (barycentricRow a b i) := by
  ext x; induction x using bsBipartiteVertex_elim <;> simp [mem_closedNeighborSet, eq_comm]

/-- Closed neighborhood of a right original vertex `p_j` in `BS(K_{a, b})`. -/
theorem closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr
    (a b : ℕ) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) =
      insert (.inl (.inr j)) (Set.range fun i : Fin a ↦ .inr (bsBipartiteEdge a b i j)) := by
  ext x; induction x using bsBipartiteVertex_elim <;> simp [mem_closedNeighborSet, eq_comm]

theorem mem_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr_iff
    {a b : ℕ} {j : Fin b}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ↔
      x = .inl (.inr j) ∨ ∃ i : Fin a, x = .inr (bsBipartiteEdge a b i j) := by
  rw [closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr]; simp [eq_comm]

/-- Closed neighborhood of a subdivision vertex `u_j^i` in `BS(K_{a, b})`. -/
theorem closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inr
    (a b : ℕ) (i : Fin a) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inr (bsBipartiteEdge a b i j)) =
      {.inl (.inl i), .inr (bsBipartiteEdge a b i j), .inl (.inr j)} := by
  ext x; induction x using bsBipartiteVertex_elim <;> simp [mem_closedNeighborSet, eq_comm]

/-- Distinct right vertices have disjoint closed neighborhoods in `BS(K_{a, b})`. -/
theorem disjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr
    {a b : ℕ} {j k : Fin b} (hjk : j ≠ k) :
    Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)))
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k))) := by
  rw [Set.disjoint_left]; intro x hxj hxk
  rcases mem_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr_iff.mp hxj
    with rfl | ⟨i, rfl⟩
  · simp [hjk] at hxk
  · simp only [mem_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr_iff,
      Sum.inr_ne_inl, Sum.inr.injEq, bsBipartiteEdge_inj, exists_and_right, exists_eq',
      true_and, false_or] at hxk; exact hjk hxk

/-- Pairwise disjointness of `{N[p_j] : j < b}` in `BS(K_{a, b})`. -/
theorem pairwiseDisjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph
    (a b : ℕ) : (Set.univ : Set (Fin b)).PairwiseDisjoint fun j ↦
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) :=
  fun _ _ _ _ hjk ↦
    disjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr hjk

/-- Every closed neighborhood `N[p_j]` lies inside `S_p ∪ U`. -/
theorem closedNeighborSet_inl_inr_subset_right_union_subdivVerts (a b : ℕ) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ⊆
      barycentricRight a b ∪ barycentricSubdivVerts a b := fun x hx ↦ by
  rcases mem_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr_iff.mp hx
    with rfl | ⟨i, rfl⟩
  exacts [Or.inl (inl_inr_mem_barycentricRight a b j),
    Or.inr (inr_mem_barycentricSubdivVerts a b _)]

end BipartiteSetup

/-! ### 2. Connectedness, Complete Distance Table, and Right-Part Separation -/

section BipartiteDistances

/-- `BS(K_{a, b})` is connected whenever `1 ≤ a` and `1 ≤ b`. -/
theorem connected_barycentricSubdivision_completeBipartiteGraph {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.Connected :=
  let _ : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩; let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  connected_completeBipartiteGraph.barycentricSubdivision

private lemma cb_edgeDist_inl {a b : ℕ} (i i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeDist (.inl i) (bsBipartiteEdge a b i' j').val =
      if i = i' then 0 else 1 := by
  rw [bsBipartiteEdge_val, edgeDist_mk, dist_completeBipartiteGraph_inl_inr]
  by_cases hi : i = i'; · subst hi; simp
  · have : Nonempty (Fin b) := ⟨j'⟩; rw [dist_completeBipartiteGraph_inl_inl_of_ne hi]; simp [hi]

private lemma cb_edgeDist_inr {a b : ℕ} (j : Fin b) (i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeDist (.inr j) (bsBipartiteEdge a b i' j').val =
      if j = j' then 0 else 1 := by
  rw [bsBipartiteEdge_val, edgeDist_mk, dist_completeBipartiteGraph_inr_inl]
  by_cases hj : j = j'; · subst hj; simp
  · have : Nonempty (Fin a) := ⟨i'⟩; rw [dist_completeBipartiteGraph_inr_inr_of_ne hj]; simp [hj]

/-- Extended distance `edist(q_i, p_j) = 2` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_inl_inl_inr
    (a b : ℕ) (i : Fin a) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
      (.inl (.inl i)) (.inl (.inr j)) = 2 := by
  rw [barycentricSubdivision_edist_inl_inl, edist_completeBipartiteGraph_inl_inr]; decide

/-- Extended distance `edist(p_j, q_i) = 2` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inl
    (a b : ℕ) (j : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
      (.inl (.inr j)) (.inl (.inl i)) = 2 := by
  rw [edist_comm, barycentricSubdivision_completeBipartiteGraph_edist_inl_inl_inr]

/-- Shortest-path distance `dist(q_i, p_j) = 2` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_inr
    (a b : ℕ) (i : Fin a) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inl i)) (.inl (.inr j)) = 2 := by
  rw [barycentricSubdivision_dist_inl_inl, dist_completeBipartiteGraph_inl_inr]

/-- Shortest-path distance `dist(p_j, q_i) = 2` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inl
    (a b : ℕ) (j : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inr j)) (.inl (.inl i)) = 2 := by
  rw [dist_comm, barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_inr]

/-- Extended distance `edist(q_{i₁}, q_{i₂}) = 4` for `i₁ ≠ i₂` when `1 ≤ b`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_inl_inl_of_ne {a b : ℕ}
    (hb : 1 ≤ b) {i₁ i₂ : Fin a} (h : i₁ ≠ i₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
      (.inl (.inl i₁)) (.inl (.inl i₂)) = 4 := by
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  rw [barycentricSubdivision_edist_inl_inl, edist_completeBipartiteGraph_inl_inl_of_ne h]; decide

/-- Shortest-path distance `dist(q_{i₁}, q_{i₂}) = 4` for `i₁ ≠ i₂` when `1 ≤ b`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_of_ne {a b : ℕ}
    (hb : 1 ≤ b) {i₁ i₂ : Fin a} (h : i₁ ≠ i₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inl i₁)) (.inl (.inl i₂)) = 4 := by
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  rw [barycentricSubdivision_dist_inl_inl, dist_completeBipartiteGraph_inl_inl_of_ne h]

/-- Extended distance `edist(p_{j₁}, p_{j₂}) = 4` for `j₁ ≠ j₂` when `1 ≤ a`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inr_of_ne {a b : ℕ}
    (ha : 1 ≤ a) {j₁ j₂ : Fin b} (h : j₁ ≠ j₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
      (.inl (.inr j₁)) (.inl (.inr j₂)) = 4 := by
  let _ : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  rw [barycentricSubdivision_edist_inl_inl, edist_completeBipartiteGraph_inr_inr_of_ne h]; decide

/-- Shortest-path distance `dist(p_{j₁}, p_{j₂}) = 4` for `j₁ ≠ j₂` when `1 ≤ a`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_of_ne {a b : ℕ}
    (ha : 1 ≤ a) {j₁ j₂ : Fin b} (h : j₁ ≠ j₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inr j₁)) (.inl (.inr j₂)) = 4 := by
  let _ : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  rw [barycentricSubdivision_dist_inl_inl, dist_completeBipartiteGraph_inr_inr_of_ne h]

/-- Shortest-path distance `dist(q_i, u_{j'}^{i'})` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_inr_edge
    (a b : ℕ) (i i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inl i)) (.inr (bsBipartiteEdge a b i' j')) =
      if i = i' then 1 else 3 := by
  let _ : Nonempty (Fin a) := ⟨i⟩; let _ : Nonempty (Fin b) := ⟨j'⟩
  rw [connected_completeBipartiteGraph.barycentricSubdivision_dist_inl_inr, cb_edgeDist_inl]
  split_ifs <;> rfl

/-- Shortest-path distance `dist(u_{j'}^{i'}, q_i)` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inl_inl
    (a b : ℕ) (i' : Fin a) (j' : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i' j')) (.inl (.inl i)) =
      if i = i' then 1 else 3 := by
  rw [dist_comm, barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_inr_edge]

/-- Shortest-path distance `dist(p_j, u_{j'}^{i'})` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge
    (a b : ℕ) (j : Fin b) (i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inr j)) (.inr (bsBipartiteEdge a b i' j')) =
      if j = j' then 1 else 3 := by
  let _ : Nonempty (Fin a) := ⟨i'⟩; let _ : Nonempty (Fin b) := ⟨j⟩
  rw [connected_completeBipartiteGraph.barycentricSubdivision_dist_inl_inr, cb_edgeDist_inr]
  split_ifs <;> rfl

/-- Shortest-path distance `dist(u_{j'}^{i'}, p_j)` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inl_inr
    (a b : ℕ) (i' : Fin a) (j' : Fin b) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i' j')) (.inl (.inr j)) =
      if j = j' then 1 else 3 := by
  rw [dist_comm, barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge]

/-- Shortest-path distance `dist(u_{j₁}^{i₁}, u_{j₂}^{i₂})` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inr_edge
    (a b : ℕ) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i₁ j₁)) (.inr (bsBipartiteEdge a b i₂ j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then 0 else if i₁ = i₂ ∨ j₁ = j₂ then 2 else 4 := by
  let _ : Nonempty (Fin a) := ⟨i₁⟩; let _ : Nonempty (Fin b) := ⟨j₁⟩
  by_cases hij : i₁ = i₂ ∧ j₁ = j₂
  · obtain ⟨rfl, rfl⟩ := hij; simp
  · have hs : s((.inl i₁ : Fin a ⊕ Fin b), .inr j₁) ≠ s(.inl i₂, .inr j₂) := fun h ↦
      hij (bsBipartiteEdge_inj.mp (Subtype.ext h))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hmk := connected_completeBipartiteGraph.barycentricSubdivision_dist_inr_inr_mk_of_ne
      (by simp : (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl i₁) (.inr j₁))
      (by simp : (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl i₂) (.inr j₂)) hs
    dsimp only [bsBipartiteEdge]; change _ = _ at hmk; rw [hmk]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
    · exact absurd ⟨hi, hj⟩ hij
    · subst hi; simp [hj, dist_completeBipartiteGraph_inr_inr_of_ne hj]
    · subst hj; simp [hi, dist_completeBipartiteGraph_inl_inl_of_ne hi]
    · simp [hi, hj, dist_completeBipartiteGraph_inl_inl_of_ne hi,
        dist_completeBipartiteGraph_inr_inr_of_ne hj]

private lemma edist_of_connected_dist {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} {n : ℕ}
    (h : (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist x y = n) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist x y = n := by
  rw [← (connected_barycentricSubdivision_completeBipartiteGraph ha hb x y).coe_dist_eq_edist, h]

/-- Extended distance `edist(q_i, u_{j'}^{i'})` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_inl_inl_inr_edge
    (a b : ℕ) (i i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
        (.inl (.inl i)) (.inr (bsBipartiteEdge a b i' j')) =
      if i = i' then 1 else 3 := by
  rw [edist_of_connected_dist ((Nat.zero_le _).trans_lt i.isLt) ((Nat.zero_le _).trans_lt j'.isLt)
    (barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_inr_edge a b i i' j')]
  split_ifs <;> rfl

/-- Extended distance `edist(p_j, u_{j'}^{i'})` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inr_edge
    (a b : ℕ) (j : Fin b) (i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
        (.inl (.inr j)) (.inr (bsBipartiteEdge a b i' j')) =
      if j = j' then 1 else 3 := by
  rw [edist_of_connected_dist ((Nat.zero_le _).trans_lt i'.isLt) ((Nat.zero_le _).trans_lt j.isLt)
    (barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge a b j i' j')]
  split_ifs <;> rfl

/-- Extended distance `edist(u_{j₁}^{i₁}, u_{j₂}^{i₂})` in `BS(K_{a, b})`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_inr_edge_inr_edge
    (a b : ℕ) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
        (.inr (bsBipartiteEdge a b i₁ j₁)) (.inr (bsBipartiteEdge a b i₂ j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then 0 else if i₁ = i₂ ∨ j₁ = j₂ then 2 else 4 := by
  rw [edist_of_connected_dist ((Nat.zero_le _).trans_lt i₁.isLt)
    ((Nat.zero_le _).trans_lt j₁.isLt)
    (barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inr_edge a b i₁ i₂ j₁ j₂)]
  split_ifs <;> rfl

private lemma not_reachable_cb_zero_left {b : ℕ} {j r : Fin b} (hjr : j ≠ r) :
    ¬ (completeBipartiteGraph (Fin 0) (Fin b)).barycentricSubdivision.Reachable
      (.inl (.inr j)) (.inl (.inr r)) := by
  rintro ⟨w⟩; cases w with
  | nil => exact hjr rfl
  | @cons _ z _ hadj _ =>
    rcases z with (i | _) | e
    exacts [i.elim0, by simp at hadj, (exists_eq_bsBipartiteEdge e).choose.elim0]

/-- Any vertex `x ∉ {p_j, p_k}` outside `N[p_j] ∪ N[p_k]` has equal distance to `p_j` and
`p_k`. -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_eq_of_ne_one
    {a b : ℕ} (j k : Fin b)
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet}
    (hxj : x ≠ .inl (.inr j)) (hxk : x ≠ .inl (.inr k))
    (hj1 : (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inr j)) x ≠ 1)
    (hk1 : (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inr k)) x ≠ 1) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist (.inl (.inr j)) x =
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inr k)) x := by
  induction x using bsBipartiteVertex_elim with
  | hq i => simp
  | hp r =>
    have hrj : j ≠ r := fun h ↦ hxj (h ▸ rfl); have hrk : k ≠ r := fun h ↦ hxk (h ▸ rfl)
    by_cases ha : 1 ≤ a
    · rw [barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_of_ne ha hrj,
        barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_of_ne ha hrk]
    · obtain rfl : a = 0 := by omega
      rw [dist_eq_zero_of_not_reachable (not_reachable_cb_zero_left hrj),
        dist_eq_zero_of_not_reachable (not_reachable_cb_zero_left hrk)]
  | hu i r =>
    rw [barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge] at hj1 ⊢
    rw [barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge] at hk1 ⊢
    split_ifs at hj1 hk1 ⊢ <;> first | contradiction | rfl

/-- Extended-distance separation criterion for distinct right vertices `p_j` and `p_k`. -/
theorem barycentricSubdivision_completeBipartiteGraph_edist_ne_iff_mem_symmDiff
    {a b : ℕ} {j k : Fin b} (hjk : j ≠ k)
    (x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist (.inl (.inr j)) x ≠
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist
        (.inl (.inr k)) x ↔
      x ∈ symmDiff
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)))
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr k))) := by
  rw [Set.mem_symmDiff]; induction x using bsBipartiteVertex_elim with
  | hq i => simp [mem_closedNeighborSet]
  | hp r =>
    have hdisj : ∀ s : Fin b,
        (.inl (.inr r) ∈
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr s))) ↔
        r = s := fun s ↦ by simp [mem_closedNeighborSet]
    rw [hdisj j, hdisj k]
    by_cases hrj : r = j
    · subst hrj
      simp only [true_and, not_false_eq_true, hjk, false_and, or_false, iff_true, edist_self]
      exact ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist_pos_of_ne
        (fun h ↦ hjk (Sum.inr.inj (Sum.inl.inj h.symm)))).ne
    · by_cases hrk : r = k
      · subst hrk
        simp only [hrj, false_and, not_false_eq_true, true_and, false_or, iff_true, edist_self]
        exact ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.edist_pos_of_ne
          (fun h ↦ hjk (Sum.inr.inj (Sum.inl.inj h)))).ne.symm
      · simp only [hrj, hrk, false_and, not_false_eq_true, or_self, iff_false, not_not]
        by_cases ha : 1 ≤ a
        · rw [barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inr_of_ne
              ha (Ne.symm hrj),
            barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inr_of_ne
              ha (Ne.symm hrk)]
        · obtain rfl : a = 0 := by omega
          have htop : ∀ s : Fin b, s ≠ r →
              (completeBipartiteGraph (Fin 0) (Fin b)).barycentricSubdivision.edist
                (.inl (.inr s)) (.inl (.inr r)) = ⊤ := fun s hsr ↦
            by_contra fun hne ↦
              not_reachable_cb_zero_left hsr (edist_ne_top_iff_reachable.mp hne)
          rw [htop j (Ne.symm hrj), htop k (Ne.symm hrk)]
  | hu i r =>
    simp only [mem_closedNeighborSet, barycentricSubdivision_adj_inl_inr,
      inr_mem_bsBipartiteEdge_iff, Sum.inr_ne_inl, false_or]
    rw [barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inr_edge,
      barycentricSubdivision_completeBipartiteGraph_edist_inl_inr_inr_edge]
    by_cases hrj : j = r <;> by_cases hrk : k = r <;> simp [hrj, hrk, eq_comm]

/-- Finite-distance separation criterion for distinct right vertices `p_j` and `p_k` (`1 ≤ a`). -/
theorem barycentricSubdivision_completeBipartiteGraph_dist_ne_iff_mem_symmDiff
    {a b : ℕ} (ha : 1 ≤ a) {j k : Fin b} (hjk : j ≠ k)
    (x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist (.inl (.inr j)) x ≠
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inr k)) x ↔
      x ∈ symmDiff
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)))
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr k))) := by
  have hconn := connected_barycentricSubdivision_completeBipartiteGraph
    (a := a) (b := b) ha ((Nat.zero_le _).trans_lt j.isLt)
  rw [← barycentricSubdivision_completeBipartiteGraph_edist_ne_iff_mem_symmDiff hjk,
    ← (hconn (.inl (.inr j)) x).coe_dist_eq_edist,
    ← (hconn (.inl (.inr k)) x).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

end BipartiteDistances

/-! ### 3. Metric-Dimension Regimes of `BS(K_{a, b})` -/

section BipartiteDimension

private lemma d_uq (a b : ℕ) (i' : Fin a) (j' : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i' j')) (.inl (.inl i)) =
      if i = i' then 1 else 3 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inl_inl a b i' j' i

private lemma d_up (a b : ℕ) (i' : Fin a) (j' : Fin b) (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i' j')) (.inl (.inr j)) =
      if j = j' then 1 else 3 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inl_inr a b i' j' j

private lemma d_pu (a b : ℕ) (j : Fin b) (i' : Fin a) (j' : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inl (.inr j)) (.inr (bsBipartiteEdge a b i' j')) =
      if j = j' then 1 else 3 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge a b j i' j'

private lemma d_uu (a b : ℕ) (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
        (.inr (bsBipartiteEdge a b i₁ j₁)) (.inr (bsBipartiteEdge a b i₂ j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then 0 else if i₁ = i₂ ∨ j₁ = j₂ then 2 else 4 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inr_edge a b i₁ i₂ j₁ j₂

private lemma d_pp {a b : ℕ} (ha : 1 ≤ a) {j₁ j₂ : Fin b} (h : j₁ ≠ j₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inr j₁)) (.inl (.inr j₂)) = 4 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_of_ne ha h

private lemma d_pq (a b : ℕ) (j : Fin b) (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
      (.inl (.inr j)) (.inl (.inl i)) = 2 :=
  barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inl a b j i

private lemma mem_Np {a b : ℕ} {j : Fin b}
    {x : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet} :
    x ∈ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ↔
      x = .inl (.inr j) ∨ ∃ i : Fin a, x = .inr (bsBipartiteEdge a b i j) :=
  mem_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr_iff

private lemma disj_Np {a b : ℕ} {j k : Fin b} (hjk : j ≠ k) :
    Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)))
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k))) :=
  disjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr hjk

private lemma pair_Np (a b : ℕ) :
    (Set.univ : Set (Fin b)).PairwiseDisjoint fun j ↦
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) :=
  pairwiseDisjoint_closedNeighborSet_barycentricSubdivision_completeBipartiteGraph a b

private lemma conn_BS {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.Connected :=
  connected_barycentricSubdivision_completeBipartiteGraph (a := a) (b := b) ha hb

private lemma sum_ncard_inter_eq_ncard_iUnion {V ι : Type*} [Finite V] [Fintype ι]
    {A : ι → Set V} (hdisj : (Set.univ : Set ι).PairwiseDisjoint A) (W : Set V) :
    ∑ i : ι, (A i ∩ W).ncard = ((⋃ i : ι, A i) ∩ W).ncard := by
  classical
  let f : ι → Finset V := fun i ↦ (Set.toFinite (A i ∩ W)).toFinset
  have hfdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := fun i₁ _ i₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hx₁.1 hx₂.1
  have hbi : ((Finset.univ.biUnion f : Finset V) : Set V) = (⋃ i : ι, A i) ∩ W := by
    ext x; simp [f]
  rw [← hbi, Set.ncard_coe_finset, Finset.card_biUnion hfdisj]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma sum_ncard_inter_le {V ι : Type*} [Finite V] [Fintype ι] {A : ι → Set V}
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint A) (W : Set V) :
    ∑ i : ι, (A i ∩ W).ncard ≤ W.ncard := (sum_ncard_inter_eq_ncard_iUnion hdisj W).trans_le
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite W))

private lemma sp_collision_of_two_disjoint {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    {j₁ j₂ : Fin b}
    (h₁ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₁))) W)
    (h₂ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₂))) W) :
    (.inl (.inr j₁) ∉ W) ∧ (.inl (.inr j₂) ∉ W) ∧
      ∀ w ∈ W,
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
            w (.inl (.inr j₁)) =
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
            w (.inl (.inr j₂)) := by
  have hp₁ := Set.disjoint_left.mp h₁
    ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet
      (.inl (.inr j₁)))
  have hp₂ := Set.disjoint_left.mp h₂
    ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet
      (.inl (.inr j₂)))
  refine ⟨hp₁, hp₂, fun w hw ↦ ?_⟩
  have hd : ∀ j,
      Disjoint
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j))) W →
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist (.inl (.inr j)) w ≠
        1 := fun j hj h ↦ Set.disjoint_right.mp hj hw
    (((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.mem_closedNeighborSet
      _ _).mpr (Or.inr (dist_eq_one_iff_adj.mp h)))
  rw [dist_comm (u := w) (v := .inl (.inr j₁)), dist_comm (u := w) (v := .inl (.inr j₂))]
  exact barycentricSubdivision_completeBipartiteGraph_dist_eq_of_ne_one j₁ j₂
    (fun h ↦ hp₁ (h ▸ hw)) (fun h ↦ hp₂ (h ▸ hw)) (hd j₁ h₁) (hd j₂ h₂)

private lemma not_isMetricGenerator_of_exists_ne_dist_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcol : ∃ x y, x ≠ y ∧ ∀ w ∈ W,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w x =
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w y) :
    ¬ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsMetricGenerator W :=
  fun hgen ↦ by
    rw [(conn_BS ha hb).isMetricGenerator_iff_dist] at hgen
    obtain ⟨_, _, hxy, heq⟩ := hcol; obtain ⟨w, hw, hdiff⟩ := hgen hxy; exact hdiff (heq w hw)

private lemma exists_two_in_row {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)} {m : Fin a}
    (h2 : 2 ≤ (barycentricRow a b m ∩ W).ncard) (j : Fin b) :
    ∃ s : Fin b, s ≠ j ∧ .inr (bsBipartiteEdge a b m s) ∈ W := by
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (h2 : 1 < _)
  obtain ⟨s₁, rfl⟩ := mem_barycentricRow_iff.mp hu.1
  obtain ⟨s₂, rfl⟩ := mem_barycentricRow_iff.mp hv.1
  have hs12 : s₁ ≠ s₂ := fun h ↦ huv (by subst h; rfl)
  exact if hs1 : s₁ = j then ⟨s₂, fun h ↦ hs12 (hs1.trans h.symm), hv.2⟩ else ⟨s₁, hs1, hu.2⟩

private lemma col_fn_inj {a b : ℕ}
    (f : Fin b → (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)
    (hf : ∀ j : Fin b,
      f j ∈ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j))) :
    Function.Injective f := fun j₁ j₂ heq ↦ by_contra fun hne ↦ Set.disjoint_left.mp (disj_Np hne)
  (hf j₁) (heq ▸ hf j₂)

/-- Universal lower bound `b - 1 ≤ metricDim(BS(K_{a, b}))` for `1 ≤ a` and `2 ≤ b`. -/
theorem sub_one_le_metricDim_barycentricSubdivision_completeBipartiteGraph {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) :
    b - 1 ≤ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.metricDim := by
  classical
  obtain ⟨W, hcard, hgen⟩ :=
    (completeBipartiteGraph (Fin a)
      (Fin b)).barycentricSubdivision.exists_finset_card_eq_metricDim
  by_contra hlt; push Not at hlt
  let hit : Finset (Fin b) := Finset.univ.filter fun j : Fin b ↦
    ¬ Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)))
      (W : Set _)
  have hcoe : (W : Set ((Fin a ⊕ Fin b) ⊕
      (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)).ncard = W.card :=
    Set.ncard_coe_finset W
  have hhit_le : hit.card ≤ b - 2 := by
    have h1 : hit.card ≤ ∑ j ∈ hit,
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)) ∩ W).ncard := by
      simpa using Finset.sum_le_sum fun j hj ↦ Nat.succ_le_of_lt ((Set.ncard_pos
        (Set.toFinite _)).mpr
        (Set.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hj).2))
    have h2 : ∑ j ∈ hit,
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)) ∩ (W : Set _)).ncard ≤
        (W : Set ((Fin a ⊕ Fin b) ⊕
          (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)).ncard :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
        (sum_ncard_inter_le (pair_Np a b) _)
    omega
  have hmiss : 1 < (Finset.univ \ hit).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hmiss
  have hd : ∀ j ∈ hitᶜ,
      Disjoint
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)))
        (W : Set _) :=
    fun j hj ↦ by simpa [hit] using hj
  obtain ⟨-, -, heq⟩ := sp_collision_of_two_disjoint
    (hd j₁ (by simpa using hj₁)) (hd j₂ (by simpa using hj₂))
  exact not_isMetricGenerator_of_exists_ne_dist_eq ha (by omega)
    ⟨.inl (.inr j₁), .inl (.inr j₂), fun h ↦ hjne (Sum.inr.inj (Sum.inl.inj h)), heq⟩ hgen

private def barycentricBigWitness (a b : ℕ) :
    Finset ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :=
  (Finset.univ.filter fun j : Fin b ↦ j.val < b - 1).image fun j ↦
    if j.val = 0 then .inl (.inr j)
    else if h : (j.val + 1) / 2 < a then .inr (bsBipartiteEdge a b ⟨(j.val + 1) / 2, h⟩ j)
    else .inl (.inr j)

private lemma barycentricBigWitness_elem_mem (a b : ℕ) (j : Fin b) :
    (if j.val = 0 then
      (.inl (.inr j) : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)
     else if h : (j.val + 1) / 2 < a then .inr (bsBipartiteEdge a b ⟨(j.val + 1) / 2, h⟩ j)
     else .inl (.inr j)) ∈
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) := by
  split_ifs with h0 h
  · exact
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet _
  · exact mem_Np.mpr (Or.inr ⟨⟨(j.val + 1) / 2, h⟩, rfl⟩)
  · exact
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet _

private lemma card_barycentricBigWitness {a b : ℕ} (hb : 1 ≤ b) :
    (barycentricBigWitness a b).card = b - 1 := by
  rw [barycentricBigWitness, Finset.card_image_of_injective _
    (col_fn_inj _ (barycentricBigWitness_elem_mem a b))]
  have hfilt : (Finset.univ.filter fun j : Fin b ↦ j.val < b - 1) =
      Finset.univ.erase ⟨b - 1, by omega⟩ := by
    ext j; have hj := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]; omega
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma isMetricGenerator_barycentricBigWitness {a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsMetricGenerator
      (barycentricBigWitness a b : Set _) := by
  have hb : 2 ≤ b := by omega
  have hconn := conn_BS ha (by omega : 1 ≤ b); rw [hconn.isMetricGenerator_iff_dist]
  let p₀ : Fin b := ⟨0, by omega⟩
  have hp₀ : (.inl (.inr p₀) :
      (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
        (barycentricBigWitness a b : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p₀]; omega⟩, by simp [p₀]⟩)
  have hcol : ∀ k : Fin b, k.val < b - 1 → ∃ w ∈ (barycentricBigWitness a b : Set _),
      w ∈ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) := fun k hk ↦
    ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩),
      barycentricBigWitness_elem_mem a b k⟩
  have hrow : ∀ m : Fin a, 1 ≤ m.val →
      2 ≤ (barycentricRow a b m ∩ (barycentricBigWitness a b : Set _)).ncard := fun m hm1 ↦ by
    let j₁ : Fin b := ⟨2 * m.val - 1, by omega⟩; let j₂ : Fin b := ⟨2 * m.val, by omega⟩
    have hmem_j : ∀ j : Fin b, j.val < b - 1 → j.val ≠ 0 → (j.val + 1) / 2 = m.val →
        (.inr (bsBipartiteEdge a b m j) :
            (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          barycentricRow a b m ∩ (barycentricBigWitness a b : Set _) :=
        fun j hjlt hjnz hdiv ↦ by
      refine ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b m m j).mpr rfl, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, ?_⟩)⟩
      have hlt : (j.val + 1) / 2 < a := hdiv.symm ▸ m.isLt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjnz]; split_ifs
      exact congrArg
        (fun k ↦ (Sum.inr (bsBipartiteEdge a b k j) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)) (Fin.ext hdiv)
    have hpair : ({.inr (bsBipartiteEdge a b m j₁), .inr (bsBipartiteEdge a b m j₂)} : Set _) ⊆
        barycentricRow a b m ∩ (barycentricBigWitness a b : Set _) := fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact hmem_j j₁ (by dsimp [j₁]; omega) (by dsimp [j₁]; omega) (by dsimp [j₁]; omega)
      · rw [Set.mem_singleton_iff.mp hx2]
        exact hmem_j j₂ (by dsimp [j₂]; omega) (by dsimp [j₂]; omega) (by dsimp [j₂]; omega)
    have hne12 : (.inr (bsBipartiteEdge a b m j₁) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ≠
        .inr (bsBipartiteEdge a b m j₂) := fun h ↦ by
      have := congrArg Fin.val (bsBipartiteEdge_inj.mp (Sum.inr.inj h)).2
      dsimp [j₁, j₂] at this; omega
    simpa [Set.ncard_pair hne12] using Set.ncard_le_ncard hpair (Set.toFinite _)
  have hdiff_uu : ∀ (a₁ a₂ : Fin a) (b₁ b₂ : Fin b), a₁ ≠ a₂ → 1 ≤ a₁.val →
      (.inr (bsBipartiteEdge a b a₁ b₁) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
        (barycentricBigWitness a b : Set _) →
      ∃ w ∈ (barycentricBigWitness a b : Set _),
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
            w (.inr (bsBipartiteEdge a b a₁ b₁)) ≠
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
            w (.inr (bsBipartiteEdge a b a₂ b₂)) := fun a₁ a₂ b₁ b₂ ha₁₂ ha1 hb₁ ↦ by
    obtain ⟨s, hsb₂, hsW⟩ := exists_two_in_row (hrow a₁ ha1) b₂
    refine ⟨.inr (bsBipartiteEdge a b a₁ s), hsW, ?_⟩
    rw [d_uu, d_uu]; simp [show s ≠ b₁ from fun h ↦ hb₁ (h ▸ hsW), hsb₂, ha₁₂]
  intro x y hxy
  by_cases hxW : x ∈ (barycentricBigWitness a b : Set _)
  · exact ⟨x, hxW, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
  · by_cases hyW : y ∈ (barycentricBigWitness a b : Set _)
    · exact ⟨y, hyW, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne.symm⟩
    · induction x using bsBipartiteVertex_elim with
      | hq m₁ => induction y using bsBipartiteVertex_elim with
        | hq m₂ =>
          have hmne : m₁ ≠ m₂ := fun h ↦ hxy (h ▸ rfl)
          obtain ⟨m, hmm, hm1⟩ : ∃ m, (m = m₁ ∨ m = m₂) ∧ 1 ≤ m.val :=
            if h0 : m₁.val = 0 then ⟨m₂, Or.inr rfl, Nat.pos_of_ne_zero fun h ↦
              hmne (Fin.ext (h0.trans h.symm))⟩ else ⟨m₁, Or.inl rfl, Nat.pos_of_ne_zero h0⟩
          obtain ⟨s, -, hsW⟩ := exists_two_in_row (hrow m hm1) p₀
          refine ⟨.inr (bsBipartiteEdge a b m s), hsW, ?_⟩
          rw [d_uq, d_uq]; rcases hmm with rfl | rfl <;> simp [hmne, hmne.symm]
        | hp j =>
          refine ⟨.inl (.inr p₀), hp₀, ?_⟩
          rw [d_pq, d_pp ha (show p₀ ≠ j from fun h ↦ hyW (h ▸ hp₀))]; decide
        | hu m j =>
          refine ⟨.inl (.inr p₀), hp₀, ?_⟩; rw [d_pq, d_pu]; split_ifs <;> decide
      | hp j₁ => induction y using bsBipartiteVertex_elim with
        | hq m =>
          refine ⟨.inl (.inr p₀), hp₀, ?_⟩
          rw [d_pp ha (show p₀ ≠ j₁ from fun h ↦ hxW (h ▸ hp₀)), d_pq]; decide
        | hp j₂ =>
          have hjne : j₁ ≠ j₂ := fun h ↦ hxy (h ▸ rfl)
          obtain ⟨k, hkj, hk_lt⟩ : ∃ k : Fin b, (k = j₁ ∨ k = j₂) ∧ k.val < b - 1 :=
            if h1 : j₁.val < b - 1 then ⟨j₁, Or.inl rfl, h1⟩ else ⟨j₂, Or.inr rfl, by
              have := j₁.isLt; have := j₂.isLt
              have : j₁.val ≠ j₂.val := fun h ↦ hjne (Fin.ext h); omega⟩
          obtain ⟨w, hwW, hwN⟩ := hcol k hk_lt
          rcases mem_Np.mp hwN with rfl | ⟨r, rfl⟩
          · rcases hkj with rfl | rfl; exacts [False.elim (hxW hwW), False.elim (hyW hwW)]
          · refine ⟨.inr (bsBipartiteEdge a b r k), hwW, ?_⟩
            rw [d_up, d_up]; rcases hkj with rfl | rfl <;> simp [hjne, hjne.symm]
        | hu m k =>
          refine ⟨.inl (.inr p₀), hp₀, ?_⟩
          rw [d_pp ha (show p₀ ≠ j₁ from fun h ↦ hxW (h ▸ hp₀)), d_pu]; split_ifs <;> decide
      | hu m₁ j₁ => induction y using bsBipartiteVertex_elim with
        | hq t =>
          refine ⟨.inl (.inr p₀), hp₀, ?_⟩; rw [d_pu, d_pq]; split_ifs <;> decide
        | hp j =>
          refine ⟨.inl (.inr p₀), hp₀, ?_⟩
          rw [d_pu, d_pp ha (show p₀ ≠ j from fun h ↦ hyW (h ▸ hp₀))]; split_ifs <;> decide
        | hu m₂ j₂ =>
          by_cases hm : m₁ = m₂
          · subst hm; have hjne : j₁ ≠ j₂ := fun h ↦ hxy (h ▸ rfl)
            obtain ⟨k, hkj, hk_lt⟩ : ∃ k : Fin b, (k = j₁ ∨ k = j₂) ∧ k.val < b - 1 :=
              if h1 : j₁.val < b - 1 then ⟨j₁, Or.inl rfl, h1⟩ else ⟨j₂, Or.inr rfl, by
                have := j₁.isLt; have := j₂.isLt
                have : j₁.val ≠ j₂.val := fun h ↦ hjne (Fin.ext h); omega⟩
            obtain ⟨w, hwW, hwN⟩ := hcol k hk_lt
            rcases mem_Np.mp hwN with rfl | ⟨t, rfl⟩
            · refine ⟨.inl (.inr k), hwW, ?_⟩
              rw [d_pu, d_pu]; rcases hkj with rfl | rfl <;> simp [hjne, hjne.symm]
            · have htm : t ≠ m₁ := fun h ↦ by subst h; rcases hkj with rfl | rfl <;> contradiction
              refine ⟨.inr (bsBipartiteEdge a b t k), hwW, ?_⟩
              rw [d_uu, d_uu]; rcases hkj with rfl | rfl <;> simp [htm, hjne, hjne.symm]
          · by_cases h0 : m₁.val = 0
            · obtain ⟨w, hwW, hd⟩ := hdiff_uu m₂ m₁ j₂ j₁ (Ne.symm hm)
                (Nat.pos_of_ne_zero fun h ↦ hm (Fin.ext (h0.trans h.symm))) hyW
              exact ⟨w, hwW, hd.symm⟩
            · exact hdiff_uu m₁ m₂ j₁ j₂ hm (Nat.pos_of_ne_zero h0) hxW

/-- Exact metric dimension `metricDim(BS(K_{a, b})) = b - 1` in the large-`b` regime
`2 * a ≤ b` (`1 ≤ a`). -/
theorem metricDim_barycentricSubdivision_completeBipartiteGraph_of_two_mul_le
    {a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.metricDim = b - 1 :=
  le_antisymm
    ((metricDim_le_of_isMetricGenerator (isMetricGenerator_barycentricBigWitness ha hab)).trans_eq
      (card_barycentricBigWitness (by omega)))
    (sub_one_le_metricDim_barycentricSubdivision_completeBipartiteGraph ha (by omega))

private lemma exists_disjoint_ne_of_two_le {V ι : Type*} [Finite V] [Fintype ι]
    {A : ι → Set V} {W : Set V} (hle : ∑ i : ι, (A i ∩ W).ncard ≤ Fintype.card ι - 1)
    {i₀ k : ι} (hik : k ≠ i₀) (h2 : 2 ≤ (A k ∩ W).ncard) :
    ∃ i₁ : ι, i₁ ≠ i₀ ∧ i₁ ≠ k ∧ Disjoint (A i₁) W := by
  classical
  have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨k, i₀, hik⟩
  by_contra hnot; push Not at hnot; let S : Finset ι := (Finset.univ.erase i₀).erase k
  have hS_card : S.card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega
  have hge : ∀ i ∈ S, 1 ≤ (A i ∩ W).ncard := fun i hi ↦ by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      (Set.not_disjoint_iff_nonempty_inter.mp (hnot i hi.2 hi.1))
  have hS_sum : Fintype.card ι - 2 ≤ ∑ i ∈ S, (A i ∩ W).ncard := by
    simpa [hS_card] using Finset.sum_le_sum hge
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun i ↦ (A i ∩ W).ncard)
    (Finset.subset_univ (insert k S))
  rw [Finset.sum_insert (by simp [S])] at hsum_le; omega

private lemma unique_landmark_of_isMetricGenerator {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard : W.ncard = b - 1)
    (hgen : (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsMetricGenerator W) :
    ∃ j₀ : Fin b,
      Disjoint
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j₀))) W ∧
      (∀ k : Fin b, k ≠ j₀ →
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr k)) ∩ W).ncard = 1) ∧
      Disjoint W (barycentricLeft a b) := by
  have hex : ∃ j₀ : Fin b,
      Disjoint
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j₀))) W := by
    by_contra hnot; push Not at hnot
    have hsum : b ≤ ∑ j : Fin b,
        ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr j)) ∩ W).ncard := by
      simpa [Fintype.card_fin] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
          (Set.not_disjoint_iff_nonempty_inter.mp (hnot j)))
    have hle := sum_ncard_inter_le (pair_Np a b) W; omega
  obtain ⟨j₀, hj₀⟩ := hex
  have huniq : ∀ k : Fin b, k ≠ j₀ →
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) ∩ W).ncard = 1 := fun k hk ↦ by
    by_contra hk1
    rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · obtain ⟨-, -, heq⟩ := sp_collision_of_two_disjoint hj₀
        (Set.disjoint_iff_inter_eq_empty.mpr
          ((Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.lt_one_iff.mp hlt)))
      exact not_isMetricGenerator_of_exists_ne_dist_eq ha (by omega)
        ⟨.inl (.inr j₀), .inl (.inr k), fun h ↦ hk.symm (Sum.inr.inj (Sum.inl.inj h)), heq⟩ hgen
    · have hsum' : ∑ j : Fin b,
          ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr j)) ∩ W).ncard ≤
          Fintype.card (Fin b) - 1 := by
        simpa [Fintype.card_fin, hcard] using sum_ncard_inter_le (pair_Np a b) W
      obtain ⟨j₁, hj₁0, -, hdj₁⟩ := exists_disjoint_ne_of_two_le hsum' hk hgt
      obtain ⟨-, -, heq⟩ := sp_collision_of_two_disjoint hj₀ hdj₁
      exact not_isMetricGenerator_of_exists_ne_dist_eq ha (by omega)
        ⟨.inl (.inr j₀), .inl (.inr j₁),
          fun h ↦ hj₁0.symm (Sum.inr.inj (Sum.inl.inj h)), heq⟩ hgen
  have hsum : ∑ j : Fin b,
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) ∩ W).ncard = W.ncard := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      (Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.disjoint_iff_inter_eq_empty.mp hj₀), zero_add,
      Finset.sum_congr rfl fun k hk ↦ huniq k (Finset.ne_of_mem_erase hk), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin, hcard]
  have hsub : W ⊆ ⋃ j : Fin b,
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) := by
    rw [sum_ncard_inter_eq_ncard_iUnion (pair_Np a b)] at hsum
    exact (Set.eq_of_subset_of_ncard_le Set.inter_subset_right hsum.ge (Set.toFinite W)) ▸
      Set.inter_subset_left
  refine ⟨j₀, hj₀, huniq, Set.disjoint_left.mpr fun x hxW hxL ↦ ?_⟩
  obtain ⟨j, hjx⟩ := Set.mem_iUnion.mp (hsub hxW)
  obtain ⟨i, rfl⟩ := mem_barycentricLeft_iff.mp hxL
  rcases closedNeighborSet_inl_inr_subset_right_union_subdivVerts a b j hjx with hR | hU
  exacts [inl_inl_notMem_barycentricRight a b i hR, inl_notMem_barycentricSubdivVerts a b _ hU]

private lemma row_le_one_witness {a b : ℕ}
    {W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)} {j₀ : Fin b}
    (hj₀ : Disjoint
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j₀))) W)
    (huniq : ∀ k : Fin b, k ≠ j₀ →
      ((completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr k)) ∩ W).ncard = 1)
    {m : Fin a} (hm : (barycentricRow a b m ∩ W).ncard ≤ 1) :
    ∃ k : Fin b, .inl (.inr k) ∉ W ∧
      (∀ s : Fin b,
        (.inr (bsBipartiteEdge a b m s) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈ W → s = k) ∧
      (∀ t : Fin a,
        (.inr (bsBipartiteEdge a b t k) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈ W → t = m) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1
  · have hm_emp : barycentricRow a b m ∩ W = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm0
    refine ⟨j₀, Set.disjoint_left.mp hj₀
        ((completeBipartiteGraph (Fin a)
          (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet _),
      fun s hw ↦ False.elim ?_, fun t hw ↦ False.elim ?_⟩
    · simpa [hm_emp] using
        (show (.inr (bsBipartiteEdge a b m s) :
            (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          barycentricRow a b m ∩ W from
          ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b m m s).mpr rfl, hw⟩)
    · exact Set.disjoint_left.mp hj₀ (mem_Np.mpr (Or.inr ⟨t, rfl⟩)) hw
  · obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hm1
    have hu_mem : u ∈ barycentricRow a b m ∩ W := hu ▸ Set.mem_singleton u
    obtain ⟨k, rfl⟩ := mem_barycentricRow_iff.mp hu_mem.1
    have hkj₀ : k ≠ j₀ := fun h ↦ by
      subst h; exact Set.disjoint_left.mp hj₀ (mem_Np.mpr (Or.inr ⟨m, rfl⟩)) hu_mem.2
    have hNk : ({.inr (bsBipartiteEdge a b m k)} :
        Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)) =
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
          (.inl (.inr k)) ∩ W :=
      Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr ⟨mem_Np.mpr (Or.inr ⟨m, rfl⟩), hu_mem.2⟩)
        (by simpa [Set.ncard_singleton] using (huniq k hkj₀).le) (Set.toFinite _)
    refine ⟨k, fun h ↦ ?_, fun s hw ↦ ?_, fun t hw ↦ ?_⟩
    · have h1 : (.inl (.inr k) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr k)) ∩ W :=
        ⟨(completeBipartiteGraph (Fin a)
          (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet _, h⟩
      rw [← hNk, Set.mem_singleton_iff] at h1; exact Sum.inl_ne_inr h1
    · have h1 : (.inr (bsBipartiteEdge a b m s) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          barycentricRow a b m ∩ W :=
        ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b m m s).mpr rfl, hw⟩
      rw [hu, Set.mem_singleton_iff, Sum.inr.injEq, bsBipartiteEdge_inj] at h1; exact h1.2
    · have h1 : (.inr (bsBipartiteEdge a b t k) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
            (.inl (.inr k)) ∩ W := ⟨mem_Np.mpr (Or.inr ⟨t, rfl⟩), hw⟩
      rw [← hNk, Set.mem_singleton_iff, Sum.inr.injEq, bsBipartiteEdge_inj] at h1; exact h1.1

private lemma two_mul_le_of_isMetricGenerator_card_sub_one {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    {W₀ : Finset ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)}
    (hcard₀ : W₀.card = b - 1)
    (hgen : (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsMetricGenerator
      (W₀ : Set _)) : 2 * a ≤ b := by
  let W : Set ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) := W₀
  have hcard : W.ncard = b - 1 := by simpa [W, Set.ncard_coe_finset] using hcard₀
  obtain ⟨j₀, hj₀, huniq, hdisjL⟩ := unique_landmark_of_isMetricGenerator ha hb hcard hgen
  have hmem_RO :
      ∀ {w : (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet}, w ∈ W →
      (∃ s : Fin b, w = .inl (.inr s)) ∨
        ∃ (t : Fin a) (s : Fin b), w = .inr (bsBipartiteEdge a b t s) := fun {w} hw ↦ by
    induction w using bsBipartiteVertex_elim with
    | hq i =>
      exact False.elim (Set.disjoint_left.mp hdisjL hw (inl_inl_mem_barycentricLeft a b i))
    | hp s => exact Or.inl ⟨s, rfl⟩
    | hu t s => exact Or.inr ⟨t, s, rfl⟩
  have htwo_rows : ∀ {m n : Fin a}, m ≠ n →
      (barycentricRow a b m ∩ W).ncard ≤ 1 → (barycentricRow a b n ∩ W).ncard ≤ 1 → False :=
    fun {m n} hmn hm hn ↦ by
      by_cases hboth0 : barycentricRow a b m ∩ W = ∅ ∧ barycentricRow a b n ∩ W = ∅
      · refine not_isMetricGenerator_of_exists_ne_dist_eq ha (by omega)
          ⟨.inl (.inl m), .inl (.inl n), fun h ↦ hmn (Sum.inl.inj (Sum.inl.inj h)), fun w hw ↦ ?_⟩
          hgen
        rcases hmem_RO hw with ⟨s, rfl⟩ | ⟨t, s, rfl⟩
        · simp
        · have hne_fn : ∀ r : Fin a, barycentricRow a b r ∩ W = ∅ → t ≠ r := fun r hr h ↦ by
            subst h
            have h1 : (.inr (bsBipartiteEdge a b t s) :
                (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
                barycentricRow a b t ∩ W :=
              ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b t t s).mpr rfl, hw⟩
            rw [hr] at h1; exact h1
          rw [d_uq, d_uq]; simp [(hne_fn m hboth0.1).symm, (hne_fn n hboth0.2).symm]
      · obtain ⟨km, hpkm, hrm, hcm⟩ := row_le_one_witness hj₀ huniq hm
        obtain ⟨kn, hpkn, hrn, hcn⟩ := row_le_one_witness hj₀ huniq hn
        have hk_ne : km ≠ kn := fun h ↦ by
          subst h; rcases not_and_or.mp hboth0 with hmne | hnne
          · obtain ⟨_, hwR, hwW⟩ := Set.ne_empty_iff_nonempty.mp hmne
            obtain ⟨s, rfl⟩ := mem_barycentricRow_iff.mp hwR
            have hsk := hrm s hwW; subst hsk; exact hmn (hcn m hwW)
          · obtain ⟨_, hwR, hwW⟩ := Set.ne_empty_iff_nonempty.mp hnne
            obtain ⟨s, rfl⟩ := mem_barycentricRow_iff.mp hwR
            have hsk := hrn s hwW; subst hsk; exact hmn (hcm n hwW).symm
        refine not_isMetricGenerator_of_exists_ne_dist_eq ha (by omega)
          ⟨.inr (bsBipartiteEdge a b m kn), .inr (bsBipartiteEdge a b n km),
            fun h ↦ hmn (bsBipartiteEdge_inj.mp (Sum.inr.inj h)).1, fun w hw ↦ ?_⟩ hgen
        rcases hmem_RO hw with ⟨s, rfl⟩ | ⟨t, s, rfl⟩
        · rw [d_pu, d_pu]; simp [show s ≠ km from fun h ↦ hpkm (h ▸ hw),
            show s ≠ kn from fun h ↦ hpkn (h ▸ hw)]
        · rw [d_uu, d_uu]; by_cases htm : t = m
          · subst htm; have hsk := hrm s hw; subst hsk; simp [hmn, hk_ne]
          · by_cases htn : t = n
            · subst htn; have hsk := hrn s hw; subst hsk; simp [hmn.symm, hk_ne.symm]
            · simp [htm, htn, show s ≠ km from fun h ↦ htm (hcm t (h ▸ hw)),
                show s ≠ kn from fun h ↦ htn (hcn t (h ▸ hw))]
  by_cases hne : (barycentricRight a b ∩ W).Nonempty
  · obtain ⟨_, hxR, hxW⟩ := hne; obtain ⟨r, rfl⟩ := mem_barycentricRight_iff.mp hxR
    have hex_m₀ : ∃ m₀ : Fin a, ∀ m : Fin a, m ≠ m₀ → 2 ≤ (barycentricRow a b m ∩ W).ncard := by
      by_contra hnot; push Not at hnot
      obtain ⟨m₀, -, hlt₀⟩ := hnot ⟨0, ha⟩; obtain ⟨m₁, hm10, hlt₁⟩ := hnot m₀
      exact htwo_rows hm10 (by omega) (by omega)
    obtain ⟨m₀, hm₀⟩ := hex_m₀
    have hsum_rows : 2 * (a - 1) ≤ ∑ m : Fin a, (barycentricRow a b m ∩ W).ncard := by
      have h1 : 2 * (a - 1) ≤
          ∑ m ∈ (Finset.univ : Finset (Fin a)).erase m₀, (barycentricRow a b m ∩ W).ncard := by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, mul_comm] using
          Finset.sum_le_sum (s := Finset.univ.erase m₀) fun m hm ↦
            hm₀ m (Finset.ne_of_mem_erase hm)
      exact h1.trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
    have hrow_sub : ∑ m : Fin a, (barycentricRow a b m ∩ W).ncard ≤
        (W \ {.inl (.inr r)}).ncard := by
      have heq : ∑ m : Fin a, (barycentricRow a b m ∩ W).ncard =
          ∑ m : Fin a, (barycentricRow a b m ∩ (W \ {.inl (.inr r)})).ncard :=
        Finset.sum_congr rfl fun m _ ↦ congrArg Set.ncard <| Set.ext fun x ↦ by
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hxR', hxW'⟩ ↦ ⟨hxR', hxW', fun h ↦ by
            subst h; exact inl_notMem_barycentricRow a b m _ hxR'⟩,
            fun ⟨hxR', hxW', _⟩ ↦ ⟨hxR', hxW'⟩⟩
      rw [heq]; exact sum_ncard_inter_le (pairwiseDisjoint_barycentricRow a b) _
    have hdiff := Set.ncard_sdiff_singleton_add_one hxW (Set.toFinite W); omega
  · have hall : ∀ m : Fin a, 2 ≤ (barycentricRow a b m ∩ W).ncard := fun m ↦ by
      by_contra hlt
      obtain ⟨k, -, hrm, hck⟩ := row_le_one_witness (m := m) hj₀ huniq (by omega)
      refine not_isMetricGenerator_of_exists_ne_dist_eq ha (by omega)
        ⟨.inl (.inl m), .inl (.inr k), fun h ↦ Sum.inl_ne_inr (Sum.inl.inj h), fun w hw ↦ ?_⟩ hgen
      rcases hmem_RO hw with ⟨s, rfl⟩ | ⟨t, s, rfl⟩
      · exact False.elim (hne ⟨.inl (.inr s), inl_inr_mem_barycentricRight a b s, hw⟩)
      · rw [d_uq, d_up]
        have heqv : t = m ↔ s = k := ⟨fun h ↦ hrm s (h ▸ hw), fun h ↦ hck t (h ▸ hw)⟩
        by_cases htm : t = m
        · simp [htm, heqv.mp htm]
        · simp [Ne.symm htm, Ne.symm (fun h ↦ htm (heqv.mpr h))]
    have hsum_rows : 2 * a ≤ ∑ m : Fin a, (barycentricRow a b m ∩ W).ncard := by
      simpa [mul_comm] using Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hall m
    have hle := sum_ncard_inter_le (pairwiseDisjoint_barycentricRow a b) W; omega

/-- Subcritical strict lower bound `b - 1 < metricDim(BS(K_{a, b}))` when `2 ≤ b < 2 * a`. -/
theorem lt_metricDim_barycentricSubdivision_completeBipartiteGraph_of_lt_two_mul
    {a b : ℕ} (hb : 2 ≤ b) (hlt : b < 2 * a) :
    b - 1 < (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.metricDim := by
  have ha : 1 ≤ a := by omega
  obtain ⟨W, hcard, hgen⟩ :=
    (completeBipartiteGraph (Fin a)
      (Fin b)).barycentricSubdivision.exists_finset_card_eq_metricDim
  have hge := sub_one_le_metricDim_barycentricSubdivision_completeBipartiteGraph ha hb
  rw [← hcard] at hge ⊢; refine lt_of_le_of_ne hge fun heq ↦ ?_
  have := two_mul_le_of_isMetricGenerator_card_sub_one ha hb heq.symm hgen; omega

/-- Subcritical lower bound `b ≤ metricDim(BS(K_{a, b}))` when `2 ≤ b < 2 * a`. -/
theorem le_metricDim_barycentricSubdivision_completeBipartiteGraph_of_lt_two_mul
    {a b : ℕ} (hb : 2 ≤ b) (hlt : b < 2 * a) :
    b ≤ (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.metricDim := by
  have := lt_metricDim_barycentricSubdivision_completeBipartiteGraph_of_lt_two_mul hb hlt; omega

private def barycentricThrWitness (a b : ℕ) :
    Finset ((Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :=
  Finset.univ.image fun j : Fin b ↦
    if h : j.val / 2 + 1 < a then .inr (bsBipartiteEdge a b ⟨j.val / 2 + 1, h⟩ j) else .inl (.inr j)

private lemma barycentricThrWitness_elem_mem (a b : ℕ) (j : Fin b) :
    (if h : j.val / 2 + 1 < a then
      (.inr (bsBipartiteEdge a b ⟨j.val / 2 + 1, h⟩ j) :
        (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)
     else .inl (.inr j)) ∈
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.closedNeighborSet
        (.inl (.inr j)) := by
  split_ifs with h
  · exact mem_Np.mpr (Or.inr ⟨⟨j.val / 2 + 1, h⟩, rfl⟩)
  · exact
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.self_mem_closedNeighborSet _

private lemma card_barycentricThrWitness (a b : ℕ) : (barycentricThrWitness a b).card = b := by
  rw [barycentricThrWitness, Finset.card_image_of_injective _
    (col_fn_inj _ (barycentricThrWitness_elem_mem a b)), Finset.card_univ, Fintype.card_fin]

private lemma isMetricGenerator_barycentricThrWitness {a b : ℕ}
    (ha : 2 ≤ a) (hb : b = 2 * a - 2) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.IsMetricGenerator
      (barycentricThrWitness a b : Set _) := by
  have hconn := conn_BS (by omega : 1 ≤ a) (by omega : 1 ≤ b)
  rw [hconn.isMetricGenerator_iff_dist]
  have hmem : ∀ j : Fin b,
      (.inr (bsBipartiteEdge a b ⟨j.val / 2 + 1, by have := j.isLt; omega⟩ j) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
        (barycentricThrWitness a b : Set _) := fun j ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, by simp [show j.val / 2 + 1 < a by have := j.isLt; omega]⟩)
  have hrow : ∀ m : Fin a, 1 ≤ m.val → 2 ≤ (barycentricRow a b m ∩
      (barycentricThrWitness a b : Set _)).ncard := fun m hm1 ↦ by
    let j₁ : Fin b := ⟨2 * m.val - 2, by have := m.isLt; omega⟩
    let j₂ : Fin b := ⟨2 * m.val - 1, by have := m.isLt; omega⟩
    have hm_pair : ({.inr (bsBipartiteEdge a b m j₁), .inr (bsBipartiteEdge a b m j₂)} : Set _) ⊆
        barycentricRow a b m ∩ (barycentricThrWitness a b : Set _) := fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz2
      · refine ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b m m j₁).mpr rfl, ?_⟩
        convert hmem j₁ using 3; exact Fin.ext (by dsimp [j₁]; omega)
      · rw [Set.mem_singleton_iff.mp hz2]
        refine ⟨(inr_bsBipartiteEdge_mem_barycentricRow_iff a b m m j₂).mpr rfl, ?_⟩
        convert hmem j₂ using 3; exact Fin.ext (by dsimp [j₂]; omega)
    have hne12 : (.inr (bsBipartiteEdge a b m j₁) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ≠
        .inr (bsBipartiteEdge a b m j₂) := fun h ↦ by
      have := congrArg Fin.val (bsBipartiteEdge_inj.mp (Sum.inr.inj h)).2
      dsimp [j₁, j₂] at this; omega
    simpa [Set.ncard_pair hne12] using Set.ncard_le_ncard hm_pair (Set.toFinite _)
  have hex_row : ∀ m : Fin a, 1 ≤ m.val → ∀ j : Fin b, ∃ s : Fin b, s ≠ j ∧
      (.inr (bsBipartiteEdge a b m s) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∈
        (barycentricThrWitness a b : Set _) :=
    fun m hm j ↦ exists_two_in_row (hrow m hm) j
  let j₀ : Fin b := ⟨0, by omega⟩; let i₀ : Fin a := ⟨j₀.val / 2 + 1, by have := j₀.isLt; omega⟩
  have hodd_even : ∀ (v : Fin a ⊕ Fin b) (i : Fin a) (j : Fin b),
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
          (.inr (bsBipartiteEdge a b i₀ j₀)) (.inl v) ≠
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
          (.inr (bsBipartiteEdge a b i₀ j₀)) (.inr (bsBipartiteEdge a b i j)) := by
    rintro (m | r) i j <;> [rw [d_uq, d_uu]; rw [d_up, d_uu]] <;> split_ifs <;> decide
  have hsep_lr : ∀ (m : Fin a) (j : Fin b), ∃ w ∈ (barycentricThrWitness a b : Set _),
      (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist w (.inl (.inl m)) ≠
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
          w (.inl (.inr j)) := fun m j ↦ by
    let i : Fin a := ⟨j.val / 2 + 1, by have := j.isLt; omega⟩
    by_cases him : i = m
    · subst him; obtain ⟨k, hkj, hkW⟩ := hex_row i (by dsimp [i]; omega) j
      refine ⟨.inr (bsBipartiteEdge a b i k), hkW, ?_⟩; rw [d_uq, d_up]; simp [hkj.symm]
    · refine ⟨.inr (bsBipartiteEdge a b i j), hmem j, ?_⟩; rw [d_uq, d_up]; simp [Ne.symm him]
  have hdiff_uu : ∀ (a₁ a₂ : Fin a) (b₁ b₂ : Fin b), a₁ ≠ a₂ → 1 ≤ a₁.val →
      (.inr (bsBipartiteEdge a b a₁ b₁) :
          (Fin a ⊕ Fin b) ⊕ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) ∉
        (barycentricThrWitness a b : Set _) →
      ∃ w ∈ (barycentricThrWitness a b : Set _),
        (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
            w (.inr (bsBipartiteEdge a b a₁ b₁)) ≠
          (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.dist
            w (.inr (bsBipartiteEdge a b a₂ b₂)) := fun a₁ a₂ b₁ b₂ ha₁₂ ha1 hb₁ ↦ by
    obtain ⟨s, hsb₂, hsW⟩ := hex_row a₁ ha1 b₂; have hsb₁ : s ≠ b₁ := fun h ↦ hb₁ (h ▸ hsW)
    refine ⟨.inr (bsBipartiteEdge a b a₁ s), hsW, ?_⟩; rw [d_uu, d_uu]; simp [hsb₁, hsb₂, ha₁₂]
  intro x y hxy
  by_cases hxW : x ∈ (barycentricThrWitness a b : Set _)
  · exact ⟨x, hxW, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
  · by_cases hyW : y ∈ (barycentricThrWitness a b : Set _)
    · exact ⟨y, hyW, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne.symm⟩
    · induction x using bsBipartiteVertex_elim with
      | hq m₁ => induction y using bsBipartiteVertex_elim with
        | hq m₂ =>
          have hmne : m₁ ≠ m₂ := fun h ↦ hxy (h ▸ rfl)
          obtain ⟨m, hmm, hm1⟩ : ∃ m, (m = m₁ ∨ m = m₂) ∧ 1 ≤ m.val :=
            if h0 : m₁.val = 0 then ⟨m₂, Or.inr rfl, Nat.pos_of_ne_zero fun h ↦
              hmne (Fin.ext (h0.trans h.symm))⟩ else ⟨m₁, Or.inl rfl, Nat.pos_of_ne_zero h0⟩
          obtain ⟨s, -, hsW⟩ := hex_row m hm1 j₀; refine ⟨.inr (bsBipartiteEdge a b m s), hsW, ?_⟩
          rw [d_uq, d_uq]; rcases hmm with rfl | rfl <;> simp [hmne, hmne.symm]
        | hp j => exact hsep_lr m₁ j
        | hu m j => exact ⟨_, hmem j₀, hodd_even (.inl m₁) m j⟩
      | hp j₁ => induction y using bsBipartiteVertex_elim with
        | hq m => obtain ⟨w, hwW, hd⟩ := hsep_lr m j₁; exact ⟨w, hwW, hd.symm⟩
        | hp j₂ =>
          refine ⟨.inr (bsBipartiteEdge a b ⟨j₁.val / 2 + 1, by have := j₁.isLt; omega⟩ j₁),
            hmem j₁, ?_⟩; rw [d_up, d_up]; simp [show j₁ ≠ j₂ from fun h ↦ hxy (h ▸ rfl), eq_comm]
        | hu m j => exact ⟨_, hmem j₀, hodd_even (.inr j₁) m j⟩
      | hu m₁ j₁ => induction y using bsBipartiteVertex_elim with
        | hq m => exact ⟨_, hmem j₀, (hodd_even (.inl m) m₁ j₁).symm⟩
        | hp j => exact ⟨_, hmem j₀, (hodd_even (.inr j) m₁ j₁).symm⟩
        | hu m₂ j₂ =>
          by_cases hm : m₁ = m₂
          · subst hm
            have hne_i : (⟨j₁.val / 2 + 1, by have := j₁.isLt; omega⟩ : Fin a) ≠ m₁ := fun h ↦
              hxW (by convert hmem j₁ using 2; exact congrArg (bsBipartiteEdge a b · j₁) h.symm)
            refine ⟨.inr (bsBipartiteEdge a b ⟨j₁.val / 2 + 1, by have := j₁.isLt; omega⟩ j₁),
              hmem j₁, ?_⟩
            rw [d_uu, d_uu]; simp [hne_i, show j₁ ≠ j₂ from fun h ↦ hxy (h ▸ rfl)]
          · by_cases h0 : m₁.val = 0
            · obtain ⟨w, hwW, hd⟩ := hdiff_uu m₂ m₁ j₂ j₁ (Ne.symm hm)
                (Nat.pos_of_ne_zero fun h ↦ hm (Fin.ext (h0.trans h.symm))) hyW
              exact ⟨w, hwW, hd.symm⟩
            · exact hdiff_uu m₁ m₂ j₁ j₂ hm (Nat.pos_of_ne_zero h0) hxW

/-- Exact metric dimension `metricDim(BS(K_{a, b})) = b` in the threshold regime `b = 2 * a - 2`
(`2 ≤ a`). -/
theorem metricDim_barycentricSubdivision_completeBipartiteGraph_threshold
    {a b : ℕ} (ha : 2 ≤ a) (hb : b = 2 * a - 2) :
    (completeBipartiteGraph (Fin a) (Fin b)).barycentricSubdivision.metricDim = b := le_antisymm
  ((metricDim_le_of_isMetricGenerator (isMetricGenerator_barycentricThrWitness ha hb)).trans_eq
    (card_barycentricThrWitness a b))
  (le_metricDim_barycentricSubdivision_completeBipartiteGraph_of_lt_two_mul (by omega) (by omega))

end BipartiteDimension

/-! ### 4. Concrete Benchmarks and Sharpness Checks -/

section Sharpness

/-- Concrete benchmark on `BS(K_{1, 2})`: `metricDim(BS(K_{1, 2})) = 1`. -/
theorem metricDim_barycentricSubdivision_completeBipartiteGraph_one_two :
    (completeBipartiteGraph (Fin 1) (Fin 2)).barycentricSubdivision.metricDim = 1 :=
  metricDim_barycentricSubdivision_completeBipartiteGraph_of_two_mul_le (by decide) (by decide)

/-- The singleton `{p_0}` is a metric basis of `BS(K_{1, 2})`. -/
theorem isMetricBasis_barycentricSubdivision_completeBipartiteGraph_one_two :
    (completeBipartiteGraph (Fin 1) (Fin 2)).barycentricSubdivision.IsMetricBasis
      ({(.inl (.inr 0) :
        (Fin 1 ⊕ Fin 2) ⊕ (completeBipartiteGraph (Fin 1) (Fin 2)).edgeSet)} : Set _) := by
  have heq : barycentricBigWitness 1 2 = {.inl (.inr 0)} := by
    ext x; simp only [barycentricBigWitness, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    exact ⟨fun ⟨j, _, h⟩ ↦ by fin_cases j <;> simp_all, fun h ↦ ⟨0, by decide, by simp [h]⟩⟩
  have hgen := isMetricGenerator_barycentricBigWitness (a := 1) (b := 2) (by decide) (by decide)
  rw [heq, Finset.coe_singleton] at hgen
  exact ⟨Set.finite_singleton _, hgen,
    by rw [Set.ncard_singleton, metricDim_barycentricSubdivision_completeBipartiteGraph_one_two]⟩

/-- Concrete threshold benchmark on `BS(K_{2, 2})`: `metricDim(BS(K_{2, 2})) = 2`. -/
theorem metricDim_barycentricSubdivision_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).barycentricSubdivision.metricDim = 2 :=
  metricDim_barycentricSubdivision_completeBipartiteGraph_threshold (by decide) rfl

/-- On `BS(K_{2, 2})`, `{p_0}` fails to resolve `u_1^0` and `u_1^1` (illustrating sharpness of
`2 * a ≤ b`). -/
theorem not_isMetricGenerator_barycentricSubdivision_completeBipartiteGraph_two_two_singleton :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).barycentricSubdivision.IsMetricGenerator
      ({(.inl (.inr 0) :
        (Fin 2 ⊕ Fin 2) ⊕ (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet)} : Set _) := by
  refine not_isMetricGenerator_of_exists_ne_dist_eq (by decide) (by decide)
    ⟨.inr (bsBipartiteEdge 2 2 0 1), .inr (bsBipartiteEdge 2 2 1 1), by decide, fun w hw ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hw, d_pu, d_pu]

end Sharpness

end SimpleGraph
