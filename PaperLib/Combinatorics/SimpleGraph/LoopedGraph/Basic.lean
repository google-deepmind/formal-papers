module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Graphs with Self-Loops, Adjacency Spectra, and Gutman Self-Loop Graph Energy

This module develops the relational, matrix-theoretic, and spectral foundations of undirected graphs
with self-loops (`LoopedGraph`) and their Gutman–Redžepović–Furtula–Sahal self-loop energy on top
of `PaperLib.Combinatorics.SimpleGraph.Energy` and
`PaperLib.Combinatorics.StructuralDecomposition.Modular`:

1. **Carrier, simple-graph decomposition, relabeling, and isomorphisms**:
   `LoopedGraph V` as symmetric binary relations on `V`, underlying simple graph
   `LoopedGraph.toSimpleGraph`, loop set `LoopedGraph.loopSet`, `[Decidable]`-free loop attachment
   `SimpleGraph.withLoops` and loopless embedding `SimpleGraph.toLoopedGraph`, canonical bijection
   `LoopedGraph.equivSimpleGraphProdSet`, vertex transport `LoopedGraph.mapEquiv`, and looped-graph
   isomorphisms `LoopedGraph.Iso`.
2. **Adjacency matrices, ordered real spectra, and Gutman self-loop energy**:
   `[DecidableRel]`-free `{0, 1}` adjacency matrices `LoopedGraph.adjMatrix`, diagonal splitting
   `SimpleGraph.adjMatrix_withLoops`, ordered real Hermitian eigenvalues
   `LoopedGraph.adjEigenvalues`, trace identity `LoopedGraph.sum_adjEigenvalues_eq_ncard_loopSet`,
   Gutman self-loop energy `LoopedGraph.energy` and `SimpleGraph.selfLoopEnergy`, root-multiset
   representation `LoopedGraph.energy_eq_sum_map_roots_charpoly`, exact edgeless formula
   `SimpleGraph.selfLoopEnergy_bot`, Gutman's bipartite complement symmetry
   `SimpleGraph.IsBipartite.selfLoopEnergy_compl`, and equienergeticity
   `LoopedGraph.AreEquienergetic`.
3. **Disjoint unions, replicated copies, complete joins, and two-vertex witnesses**:
   `LoopedGraph.sum`, `LoopedGraph.copies`, and `LoopedGraph.join`, block-diagonal, Kronecker, and
   all-ones block adjacency formulas, characteristic polynomials, linear energy scaling
   `LoopedGraph.energy_copies`, clique-freeness preservation
   `LoopedGraph.cliqueFree_toSimpleGraph_copies`, isomorphism restriction across joins
   `LoopedGraph.Iso.restrictLeftOfJoinToLoopedGraph`, and concrete two-vertex spectral witnesses.

## Main declarations

- **Carrier & decomposition**: `LoopedGraph`, `LoopedGraph.toSimpleGraph`, `LoopedGraph.loopSet`,
  `SimpleGraph.withLoops`, `SimpleGraph.toLoopedGraph`, `LoopedGraph.equivSimpleGraphProdSet`,
  `LoopedGraph.Iso`, `LoopedGraph.Iso.toSimpleGraphIso`, `LoopedGraph.mapEquiv`,
  `LoopedGraph.isoMapEquiv`.
- **Adjacency spectra & Gutman self-loop energy**: `LoopedGraph.adjMatrix`,
  `SimpleGraph.adjMatrix_withLoops`, `SimpleGraph.adjMatrix_toLoopedGraph`,
  `LoopedGraph.adjEigenvalues`, `LoopedGraph.sum_adjEigenvalues_eq_ncard_loopSet`,
  `LoopedGraph.energy`, `SimpleGraph.selfLoopEnergy`,
  `LoopedGraph.energy_eq_sum_map_roots_charpoly`, `SimpleGraph.energy_toLoopedGraph`,
  `SimpleGraph.selfLoopEnergy_empty`, `SimpleGraph.selfLoopEnergy_univ`,
  `SimpleGraph.selfLoopEnergy_bot`, `SimpleGraph.IsBipartite.selfLoopEnergy_compl`,
  `LoopedGraph.AreEquienergetic`.
- **Operations & witnesses**: `LoopedGraph.sum`, `LoopedGraph.copies`,
  `LoopedGraph.charpoly_adjMatrix_copies`, `LoopedGraph.energy_copies`,
  `LoopedGraph.sum_adjMatrix_copies_row`, `LoopedGraph.cliqueFree_toSimpleGraph_copies`,
  `LoopedGraph.join`, `LoopedGraph.adjMatrix_join`,
  `LoopedGraph.Iso.restrictLeftOfJoinToLoopedGraph`,
  `SimpleGraph.selfLoopEnergy_bot_fin_two_singleton_zero`,
  `SimpleGraph.selfLoopEnergy_top_fin_two_singleton_zero`,
  `SimpleGraph.selfLoopEnergy_top_fin_two_singleton_one`,
  `SimpleGraph.energy_lt_selfLoopEnergy_top_fin_two_singleton_zero`.

## References

* B. R. Rakshith, Kinkar Chandra Das, B. J. Manjunatha, *On Energy of Graphs with Self-Loops*,
  arXiv:2405.15547 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open scoped Matrix Polynomial Kronecker

/-! ### 1. Carrier, Simple-Graph Decomposition, Relabeling, and Isomorphisms -/

/-- An undirected graph on vertex type `V` allowing at most one self-loop per vertex and no
parallel edges, represented by a symmetric set of ordered vertex pairs `edgePairs : Set (V × V)`.
-/
structure LoopedGraph (V : Type*) where
  /-- Symmetric set of adjacent vertex pairs (`(v, v) ∈ edgePairs` encodes a self-loop at `v`). -/
  edgePairs : Set (V × V)
  /-- Symmetry of the adjacency relation. -/
  symm : Std.Symm (fun u v ↦ (u, v) ∈ edgePairs) := by aesop_graph

namespace LoopedGraph

section Basic

variable {V : Type*}

/-- The symmetric adjacency relation of a `LoopedGraph` (`L.Adj v v` encodes a self-loop at `v`). -/
@[expose]
def Adj (L : LoopedGraph V) (u v : V) : Prop := (u, v) ∈ L.edgePairs

/-- Extensionality for `LoopedGraph` via pointwise equivalence of adjacency relations. -/
@[ext, grind ext]
theorem ext {L₁ L₂ : LoopedGraph V} (h : ∀ u v : V, L₁.Adj u v ↔ L₂.Adj u v) : L₁ = L₂ := by
  cases L₁; cases L₂; congr 1; ext ⟨u, v⟩; exact h u v

/-- Symmetry of adjacency in a `LoopedGraph`. -/
@[symm]
theorem adj_symm (L : LoopedGraph V) {u v : V} (h : L.Adj u v) : L.Adj v u := L.symm.symm u v h

/-- Commutativity of adjacency in a `LoopedGraph`. -/
theorem adj_comm (L : LoopedGraph V) (u v : V) : L.Adj u v ↔ L.Adj v u := L.symm.iff u v

/-- The underlying loopless `SimpleGraph V` obtained from `L : LoopedGraph V` by deleting all
self-loops (`u ≠ v` and `L.Adj u v`). -/
@[expose]
def toSimpleGraph (L : LoopedGraph V) : SimpleGraph V where
  Adj u v := L.Adj u v ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨L.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `LoopedGraph.toSimpleGraph` on adjacency relations. -/
theorem toSimpleGraph_def (L : LoopedGraph V) :
    L.toSimpleGraph.Adj = fun u v ↦ L.Adj u v ∧ u ≠ v := rfl

/-- Off-diagonal adjacency characterization of `L.toSimpleGraph`. -/
@[simp, grind =]
theorem toSimpleGraph_adj (L : LoopedGraph V) (u v : V) :
    L.toSimpleGraph.Adj u v ↔ L.Adj u v ∧ u ≠ v := Iff.rfl

theorem toSimpleGraph_adj_of_ne (L : LoopedGraph V) {u v : V} (hne : u ≠ v) :
    L.toSimpleGraph.Adj u v ↔ L.Adj u v := and_iff_left hne

/-- The set `{v : V | L.Adj v v}` of vertices carrying a self-loop in `L`. -/
@[expose]
def loopSet (L : LoopedGraph V) : Set V := {v | L.Adj v v}

/-- Definitional expansion of `LoopedGraph.loopSet`. -/
theorem loopSet_def (L : LoopedGraph V) : L.loopSet = {v | L.Adj v v} := rfl

/-- A vertex `v` belongs to `L.loopSet` if and only if `L.Adj v v`. -/
@[simp, grind =]
theorem mem_loopSet (L : LoopedGraph V) (v : V) : v ∈ L.loopSet ↔ L.Adj v v := Iff.rfl

end Basic

end LoopedGraph

section WithLoops

variable {V : Type*}

/-- The looped graph `withLoops G S` obtained from a simple graph `G : SimpleGraph V` by attaching
a self-loop at every vertex in `S : Set V`. -/
@[expose]
def withLoops (G : SimpleGraph V) (S : Set V) : LoopedGraph V where
  edgePairs := {p | (p.1 = p.2 ∧ p.1 ∈ S) ∨ G.Adj p.1 p.2}
  symm := ⟨fun _ _ h ↦ h.elim
    (fun ⟨heq, hm⟩ ↦ Or.inl ⟨heq.symm, by dsimp at heq ⊢; exact heq ▸ hm⟩)
    (fun hadj ↦ Or.inr hadj.symm)⟩

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.withLoops`. -/
theorem withLoops_def (G : SimpleGraph V) (S : Set V) :
    (withLoops G S).Adj = fun u v ↦ (u = v ∧ u ∈ S) ∨ G.Adj u v := rfl

@[grind =]
theorem withLoops_adj (G : SimpleGraph V) (S : Set V) (u v : V) :
    (withLoops G S).Adj u v ↔ (u = v ∧ u ∈ S) ∨ G.Adj u v := Iff.rfl

/-- A vertex `v` has a self-loop in `withLoops G S` if and only if `v ∈ S`. -/
@[simp, grind =]
theorem withLoops_adj_self (G : SimpleGraph V) (S : Set V) (v : V) :
    (withLoops G S).Adj v v ↔ v ∈ S := by simp [withLoops_adj]

/-- Between distinct vertices `u ≠ v`, adjacency in `withLoops G S` coincides with adjacency in
`G`. -/
theorem withLoops_adj_of_ne (G : SimpleGraph V) (S : Set V) {u v : V} (hne : u ≠ v) :
    (withLoops G S).Adj u v ↔ G.Adj u v := by simp [withLoops_adj, hne]

/-- Deleting self-loops from `withLoops G S` recovers `G`. -/
@[simp, grind =]
theorem toSimpleGraph_withLoops (G : SimpleGraph V) (S : Set V) :
    (withLoops G S).toSimpleGraph = G := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [withLoops_adj, huv]

/-- The loop set of `withLoops G S` is `S`. -/
@[simp, grind =]
theorem loopSet_withLoops (G : SimpleGraph V) (S : Set V) : (withLoops G S).loopSet = S := by
  ext v; simp

/-- A simple graph `G` viewed as a loopless `LoopedGraph V`, defined as `withLoops G ∅`. -/
@[expose]
def toLoopedGraph (G : SimpleGraph V) : LoopedGraph V := withLoops G ∅

/-- Definitional expansion of `PaperLib.SimpleGraph.toLoopedGraph`. -/
theorem toLoopedGraph_def (G : SimpleGraph V) : toLoopedGraph G = withLoops G ∅ := rfl

/-- Adjacency in `toLoopedGraph G` coincides with adjacency in `G`. -/
@[simp, grind =]
theorem toLoopedGraph_adj (G : SimpleGraph V) (u v : V) :
    (toLoopedGraph G).Adj u v ↔ G.Adj u v := by simp [toLoopedGraph_def, withLoops_adj]

/-- The underlying simple graph of `toLoopedGraph G` is `G`. -/
@[simp, grind =]
theorem toSimpleGraph_toLoopedGraph (G : SimpleGraph V) :
    (toLoopedGraph G).toSimpleGraph = G := by rw [toLoopedGraph_def, toSimpleGraph_withLoops]

/-- The loop set of `toLoopedGraph G` is empty. -/
@[simp, grind =]
theorem loopSet_toLoopedGraph (G : SimpleGraph V) : (toLoopedGraph G).loopSet = ∅ := by
  rw [toLoopedGraph_def, loopSet_withLoops]

end WithLoops

namespace LoopedGraph

section DecompositionAndIso

variable {U V W : Type*}

/-- Reattaching `L.loopSet` to `L.toSimpleGraph` reconstructs `L`. -/
@[simp, grind =]
theorem toSimpleGraph_withLoops_loopSet (L : LoopedGraph V) :
    withLoops L.toSimpleGraph L.loopSet = L := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [withLoops_adj, huv]

/-- Canonical equivalence identifying looped graphs on `V` with pairs `(G, S)` of a simple graph
`G : SimpleGraph V` and a loop subset `S : Set V`. -/
@[expose]
def equivSimpleGraphProdSet (V : Type*) : LoopedGraph V ≃ SimpleGraph V × Set V where
  toFun L := (L.toSimpleGraph, L.loopSet)
  invFun p := withLoops p.1 p.2
  left_inv L := L.toSimpleGraph_withLoops_loopSet
  right_inv p := Prod.ext (toSimpleGraph_withLoops p.1 p.2) (loopSet_withLoops p.1 p.2)

/-- Definitional expansion of `LoopedGraph.equivSimpleGraphProdSet` on objects. -/
theorem equivSimpleGraphProdSet_def (V : Type*) (L : LoopedGraph V) :
    equivSimpleGraphProdSet V L = (L.toSimpleGraph, L.loopSet) := rfl

@[simp, grind =]
theorem equivSimpleGraphProdSet_apply (L : LoopedGraph V) :
    equivSimpleGraphProdSet V L = (L.toSimpleGraph, L.loopSet) := rfl

@[simp, grind =]
theorem equivSimpleGraphProdSet_symm_apply (p : SimpleGraph V × Set V) :
    (equivSimpleGraphProdSet V).symm p = withLoops p.1 p.2 := rfl

/-- An isomorphism between looped graphs `L₁` and `L₂` is a relation isomorphism `RelIso L₁.Adj
L₂.Adj`. -/
abbrev Iso (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) := RelIso L₁.Adj L₂.Adj

namespace Iso

/-- The identity isomorphism on a looped graph `L`. -/
protected abbrev refl {L : LoopedGraph V} : L.Iso L := RelIso.refl _

/-- The inverse of a looped-graph isomorphism. -/
protected abbrev symm {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) : L₂.Iso L₁ :=
  RelIso.symm e

/-- Composition of looped-graph isomorphisms. -/
protected abbrev trans {L₁ : LoopedGraph U} {L₂ : LoopedGraph V} {L₃ : LoopedGraph W}
    (e₁ : L₁.Iso L₂) (e₂ : L₂.Iso L₃) : L₁.Iso L₃ := RelIso.trans e₁ e₂

theorem map_adj_iff {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) {u v : V} :
    L₂.Adj (e u) (e v) ↔ L₁.Adj u v := e.map_rel_iff

/-- A looped-graph isomorphism `e : L₁.Iso L₂` induces an isomorphism `L₁.toSimpleGraph ≃g
L₂.toSimpleGraph` on underlying simple graphs. -/
@[expose]
def toSimpleGraphIso {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    L₁.toSimpleGraph ≃g L₂.toSimpleGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [e.map_rel_iff]

/-- Definitional expansion of `LoopedGraph.Iso.toSimpleGraphIso`. -/
theorem toSimpleGraphIso_def {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    e.toSimpleGraphIso.toEquiv = e.toEquiv := rfl

@[simp]
theorem toSimpleGraphIso_apply {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) (v : V) :
    e.toSimpleGraphIso v = e v := rfl

@[simp]
theorem toSimpleGraphIso_toEquiv {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    e.toSimpleGraphIso.toEquiv = e.toEquiv := rfl

/-- A looped-graph isomorphism preserves self-loop membership. -/
@[grind =]
theorem mem_loopSet_iff {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) {v : V} :
    e v ∈ L₂.loopSet ↔ v ∈ L₁.loopSet := by simp [e.map_rel_iff]

/-- A looped-graph isomorphism maps `L₁.loopSet` bijectively onto `L₂.loopSet`. -/
@[simp]
theorem image_loopSet {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    e '' L₁.loopSet = L₂.loopSet := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩; exact e.mem_loopSet_iff.mpr hv
  · exact e.mem_loopSet_iff.mp (by simpa using hw)

/-- Isomorphic looped graphs have equal loop-set cardinalities `Set.ncard`. -/
theorem ncard_loopSet_eq {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    L₁.loopSet.ncard = L₂.loopSet.ncard := by
  rw [← e.image_loopSet, Set.ncard_image_of_injective _ e.injective]

end Iso

/-- Transport a looped graph `L : LoopedGraph V` along a bijection `e : V ≃ W`. -/
@[expose]
def mapEquiv (e : V ≃ W) (L : LoopedGraph V) : LoopedGraph W where
  edgePairs := {p | L.Adj (e.symm p.1) (e.symm p.2)}
  symm := ⟨fun _ _ h ↦ L.adj_symm h⟩

/-- Definitional expansion of adjacency in `LoopedGraph.mapEquiv`. -/
theorem mapEquiv_def (e : V ≃ W) (L : LoopedGraph V) :
    (L.mapEquiv e).Adj = fun u v ↦ L.Adj (e.symm u) (e.symm v) := rfl

@[simp, grind =]
theorem mapEquiv_adj (e : V ≃ W) (L : LoopedGraph V) (u v : W) :
    (L.mapEquiv e).Adj u v ↔ L.Adj (e.symm u) (e.symm v) := Iff.rfl

/-- Canonical looped-graph isomorphism `L.Iso (L.mapEquiv e)` induced by `e : V ≃ W`. -/
@[expose]
def isoMapEquiv (L : LoopedGraph V) (e : V ≃ W) : L.Iso (L.mapEquiv e) where
  toEquiv := e
  map_rel_iff' := by simp

/-- Definitional expansion of `LoopedGraph.isoMapEquiv`. -/
theorem isoMapEquiv_def (L : LoopedGraph V) (e : V ≃ W) : (L.isoMapEquiv e).toEquiv = e := rfl

@[simp]
theorem isoMapEquiv_apply (L : LoopedGraph V) (e : V ≃ W) (v : V) : L.isoMapEquiv e v = e v := rfl

@[simp]
theorem isoMapEquiv_toEquiv (L : LoopedGraph V) (e : V ≃ W) : (L.isoMapEquiv e).toEquiv = e := rfl

@[simp]
theorem loopSet_mapEquiv (e : V ≃ W) (L : LoopedGraph V) :
    (L.mapEquiv e).loopSet = e '' L.loopSet := (L.isoMapEquiv e).image_loopSet.symm

/-- Relabeling vertices of `L` along `e : V ≃ W` preserves `loopSet.ncard`. -/
theorem ncard_loopSet_mapEquiv (e : V ≃ W) (L : LoopedGraph V) :
    (L.mapEquiv e).loopSet.ncard = L.loopSet.ncard := (L.isoMapEquiv e).ncard_loopSet_eq.symm

end DecompositionAndIso

/-! ### 2. Adjacency Matrix, Eigenvalues, and Gutman Self-Loop Energy -/

section AdjMatrix

variable {V W : Type*}

/-- The `{0, 1}`-valued adjacency matrix of a looped graph `L : LoopedGraph V` over `R`, defined
without any `[DecidableRel L.Adj]` assumption via `Set.indicator`. -/
noncomputable def adjMatrix (L : LoopedGraph V) (R : Type*) [Zero R] [One R] : Matrix V V R :=
  Matrix.of fun u v ↦ {w | L.Adj u w}.indicator (fun _ ↦ 1) v

/-- Definitional expansion of `LoopedGraph.adjMatrix`. -/
theorem adjMatrix_def (L : LoopedGraph V) (R : Type*) [Zero R] [One R] :
    L.adjMatrix R = Matrix.of fun u v ↦ {w | L.Adj u w}.indicator (fun _ ↦ 1) v := by rfl

theorem adjMatrix_apply (L : LoopedGraph V) (R : Type*) [Zero R] [One R] (u v : V)
    [Decidable (L.Adj u v)] :
    L.adjMatrix R u v = if L.Adj u v then 1 else 0 := by
  rw [adjMatrix_def, Matrix.of_apply]
  exact Set.indicator_apply {w | L.Adj u w} (fun _ ↦ 1) v

@[simp, grind =]
theorem adjMatrix_apply_of_adj {L : LoopedGraph V} {R : Type*} [Zero R] [One R] {u v : V}
    (h : L.Adj u v) : L.adjMatrix R u v = 1 := by
  rw [adjMatrix_def, Matrix.of_apply]
  exact Set.indicator_of_mem (s := {w | L.Adj u w}) h _

@[simp, grind =]
theorem adjMatrix_apply_of_not_adj {L : LoopedGraph V} {R : Type*} [Zero R] [One R] {u v : V}
    (h : ¬ L.Adj u v) : L.adjMatrix R u v = 0 := by
  rw [adjMatrix_def, Matrix.of_apply]
  exact Set.indicator_of_notMem (s := {w | L.Adj u w}) h _

/-- The adjacency matrix of any looped graph is equal to its transpose. -/
@[simp]
theorem transpose_adjMatrix (L : LoopedGraph V) (R : Type*) [Zero R] [One R] :
    (L.adjMatrix R)ᵀ = L.adjMatrix R := by
  ext u v
  by_cases h : L.Adj u v
  · simp [h, L.adj_symm h]
  · have h' : ¬ L.Adj v u := fun hvu ↦ h (L.adj_symm hvu)
    simp [h, h']

/-- The adjacency matrix of any looped graph is symmetric. -/
theorem isSymm_adjMatrix (L : LoopedGraph V) (R : Type*) [Zero R] [One R] :
    (L.adjMatrix R).IsSymm := L.transpose_adjMatrix R

/-- Over `ℝ`, the adjacency matrix of any looped graph is Hermitian. -/
theorem isHermitian_adjMatrix_real (L : LoopedGraph V) : (L.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_adjMatrix]

/-- Applying a ring homomorphism entrywise to `L.adjMatrix R` yields `L.adjMatrix S`. -/
theorem map_adjMatrix_ringHom {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (L : LoopedGraph V) (f : R →+* S) : (L.adjMatrix R).map f = L.adjMatrix S := by
  ext u v; by_cases h : L.Adj u v <;> simp [h]

/-- Reindexing `L₁.adjMatrix R` along a looped-graph isomorphism `e : L₁.Iso L₂` yields
`L₂.adjMatrix R`. -/
theorem Iso.reindex_adjMatrix {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂)
    (R : Type*) [Zero R] [One R] :
    Matrix.reindex e.toEquiv e.toEquiv (L₁.adjMatrix R) = L₂.adjMatrix R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have heu : e (e.toEquiv.symm u) = u := e.apply_symm_apply u
  have hev : e (e.toEquiv.symm v) = v := e.apply_symm_apply v
  by_cases h : L₂.Adj u v
  · have h' : L₁.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) :=
      e.map_adj_iff.mp (by rwa [heu, hev])
    rw [adjMatrix_apply_of_adj h', adjMatrix_apply_of_adj h]
  · have h' : ¬ L₁.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := fun h₁ ↦
      h (by have h₂ := e.map_adj_iff.mpr h₁; rwa [heu, hev] at h₂)
    rw [adjMatrix_apply_of_not_adj h', adjMatrix_apply_of_not_adj h]

/-- On a finite vertex type `V`, the trace of `L.adjMatrix R` equals `(L.loopSet.ncard : R)`. -/
theorem trace_adjMatrix_eq_ncard_loopSet [Fintype V] (L : LoopedGraph V) (R : Type*)
    [AddCommMonoidWithOne R] : (L.adjMatrix R).trace = (L.loopSet.ncard : R) := by
  classical
  rw [Matrix.trace]
  have hsum :
      ∑ v : V, (L.adjMatrix R).diag v = ∑ v : V, if v ∈ L.loopSet then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.diag_apply]
    by_cases hv : v ∈ L.loopSet
    · simp only [hv, ↓reduceIte, adjMatrix_apply_of_adj ((L.mem_loopSet v).mp hv)]
    · simp only [hv, ↓reduceIte, adjMatrix_apply_of_not_adj (mt (L.mem_loopSet v).mpr hv)]
  rw [hsum, Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2; ext v; simp

end AdjMatrix

end LoopedGraph

section AdjMatrixWithLoops

variable {V : Type*}

/-- Attaching self-loops at `S : Set V` adds the diagonal indicator matrix of `S` to
`G.adjMatrix R`. -/
theorem adjMatrix_withLoops [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    (R : Type*) [AddZeroClass R] [One R] :
    (withLoops G S).adjMatrix R =
      Matrix.diagonal (S.indicator fun _ ↦ (1 : R)) + G.adjMatrix R := by
  ext u v
  by_cases huv : u = v
  · subst huv; by_cases hv : u ∈ S <;> simp [hv]
  · by_cases hadj : G.Adj u v
    · have hL : (withLoops G S).Adj u v := (withLoops_adj_of_ne G S huv).mpr hadj
      simp [Matrix.diagonal_apply_ne _ huv, hL, hadj]
    · have hL : ¬ (withLoops G S).Adj u v := fun h ↦ hadj ((withLoops_adj_of_ne G S huv).mp h)
      simp [Matrix.diagonal_apply_ne _ huv, hL, hadj]

/-- Viewing `G` as a loopless `LoopedGraph` preserves its adjacency matrix over any `R`. -/
@[simp, grind =]
theorem adjMatrix_toLoopedGraph (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [Zero R] [One R] : (toLoopedGraph G).adjMatrix R = G.adjMatrix R := by
  ext u v; by_cases hadj : G.Adj u v <;> simp [hadj]

end AdjMatrixWithLoops

namespace LoopedGraph

section SpectrumAndEnergy

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The real adjacency eigenvalues of a finite looped graph `L`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def adjEigenvalues (L : LoopedGraph V) : Fin (Fintype.card V) → ℝ :=
  L.isHermitian_adjMatrix_real.eigenvalues₀

/-- Definitional expansion of `LoopedGraph.adjEigenvalues`. -/
theorem adjEigenvalues_def (L : LoopedGraph V) :
    L.adjEigenvalues = L.isHermitian_adjMatrix_real.eigenvalues₀ := by rfl

/-- The real adjacency eigenvalue tuple `L.adjEigenvalues` is antitone (nonincreasing). -/
theorem adjEigenvalues_antitone (L : LoopedGraph V) : Antitone L.adjEigenvalues :=
  L.isHermitian_adjMatrix_real.eigenvalues₀_antitone

/-- The multiset of real roots of `(L.adjMatrix ℝ).charpoly` coincides with the multiset of entries
of `L.adjEigenvalues`. -/
theorem roots_charpoly_adjMatrix_real (L : LoopedGraph V) :
    ((L.adjMatrix ℝ).charpoly).roots = Multiset.map L.adjEigenvalues Finset.univ.val := by
  simpa [adjEigenvalues_def] using L.isHermitian_adjMatrix_real.roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(L.adjMatrix ℝ).charpoly` over `ℝ` into its real adjacency
eigenvalues. -/
theorem charpoly_adjMatrix_real_eq_prod (L : LoopedGraph V) :
    (L.adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (L.adjEigenvalues i)) := by
  rw [L.isHermitian_adjMatrix_real.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The sum of the real adjacency eigenvalues of `L` equals the number of self-loops
`(L.loopSet.ncard : ℝ)`. -/
theorem sum_adjEigenvalues_eq_ncard_loopSet (L : LoopedGraph V) :
    ∑ i : Fin (Fintype.card V), L.adjEigenvalues i = (L.loopSet.ncard : ℝ) := by
  have hsum :
      ∑ i : Fin (Fintype.card V), L.adjEigenvalues i =
        ∑ v : V, L.isHermitian_adjMatrix_real.eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [L.trace_adjMatrix_eq_ncard_loopSet ℝ] using
    L.isHermitian_adjMatrix_real.trace_eq_sum_eigenvalues.symm

/-- Isomorphic finite looped graphs have equal characteristic polynomials over every commutative
ring `R`. -/
theorem Iso.charpoly_adjMatrix_eq [Fintype W] [DecidableEq W]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) (R : Type*) [CommRing R] :
    (L₁.adjMatrix R).charpoly = (L₂.adjMatrix R).charpoly := by
  rw [← e.reindex_adjMatrix R, Matrix.charpoly_reindex]

/-- Isomorphic finite looped graphs have identical nonincreasing real adjacency eigenvalue tuples
up to `finCongr` along the cardinality equivalence. -/
theorem Iso.adjEigenvalues_eq [Fintype W] [DecidableEq W]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    L₁.adjEigenvalues = L₂.adjEigenvalues ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn L₁.adjEigenvalues = List.ofFn L₂.adjEigenvalues := by
    rw [adjEigenvalues_def, adjEigenvalues_def,
      ← L₁.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← L₂.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_adjMatrix_eq ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg L₂.adjEigenvalues (Fin.ext rfl))

/-- **Gutman self-loop energy** (Gutman–Redžepović–Furtula–Sahal, 2021) of a finite looped graph
`L`, defined as `∑ i, |λᵢ(L) - |Σ(L)| / |V||`. -/
noncomputable def energy (L : LoopedGraph V) : ℝ :=
  ∑ i : Fin (Fintype.card V),
    |L.adjEigenvalues i - (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)|

/-- Definitional expansion of `LoopedGraph.energy`. -/
theorem energy_def (L : LoopedGraph V) :
    L.energy =
      ∑ i : Fin (Fintype.card V),
        |L.adjEigenvalues i - (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)| := by rfl

/-- Multiset-of-roots formula for `LoopedGraph.energy`: summing `|x - |Σ(L)| / |V||` over the
roots (with multiplicity) of `(L.adjMatrix ℝ).charpoly` equals `L.energy`. -/
theorem energy_eq_sum_map_roots_charpoly (L : LoopedGraph V) :
    L.energy =
      (((L.adjMatrix ℝ).charpoly.roots.map fun x ↦
        |x - (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ)|)).sum := by
  rw [L.roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl

/-- The Gutman self-loop energy of any finite looped graph is nonnegative. -/
theorem energy_nonneg (L : LoopedGraph V) : 0 ≤ L.energy :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Any looped graph on an empty vertex type has energy `0`. -/
@[simp]
theorem energy_isEmpty [IsEmpty V] (L : LoopedGraph V) : L.energy = 0 := by
  have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
  rw [energy_def]
  exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)

/-- Any looped graph on a vertex type with at most one vertex (`[Subsingleton V]`) has energy
`0`. -/
@[simp]
theorem energy_subsingleton [Subsingleton V] (L : LoopedGraph V) : L.energy = 0 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact L.energy_isEmpty
  · have hcard : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr
      ⟨Classical.arbitrary V, fun _ ↦ Subsingleton.elim _ _⟩
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (Fintype.card V))) = {i₀} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
    have htr := L.sum_adjEigenvalues_eq_ncard_loopSet
    rw [huniv, Finset.sum_singleton] at htr
    rw [energy_def, huniv, Finset.sum_singleton, hcard, Nat.cast_one, div_one, htr, sub_self,
      abs_zero]

/-- Isomorphic finite looped graphs have equal Gutman self-loop energy. -/
theorem Iso.energy_eq [Fintype W] [DecidableEq W]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) : L₁.energy = L₂.energy := by
  rw [energy_def, energy_def]
  refine Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun i ↦ ?_
  have hev := congrFun e.adjEigenvalues_eq i
  simp only [Function.comp_apply] at hev
  rw [hev, e.ncard_loopSet_eq]
  congr 3
  rw [Fintype.card_congr e.toEquiv]

/-- Two finite looped graphs `L₁ : LoopedGraph V` and `L₂ : LoopedGraph W` are **equienergetic**
if they have the same number of vertices and equal Gutman self-loop energy. -/
@[expose]
def AreEquienergetic [Fintype W] [DecidableEq W] (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    Prop := Fintype.card V = Fintype.card W ∧ L₁.energy = L₂.energy

/-- Definitional expansion of `LoopedGraph.AreEquienergetic`. -/
theorem areEquienergetic_def [Fintype W] [DecidableEq W]
    (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    L₁.AreEquienergetic L₂ = (Fintype.card V = Fintype.card W ∧ L₁.energy = L₂.energy) := rfl

/-- Equivalence unfolding `LoopedGraph.AreEquienergetic`. -/
@[simp, grind =]
theorem areEquienergetic_iff [Fintype W] [DecidableEq W]
    (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    L₁.AreEquienergetic L₂ ↔ Fintype.card V = Fintype.card W ∧ L₁.energy = L₂.energy := Iff.rfl

/-- Equienergeticity of finite looped graphs is reflexive. -/
@[refl]
theorem AreEquienergetic.refl (L : LoopedGraph V) : L.AreEquienergetic L := ⟨rfl, rfl⟩

/-- Equienergeticity of finite looped graphs is symmetric. -/
@[symm]
theorem AreEquienergetic.symm [Fintype W] [DecidableEq W]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (h : L₁.AreEquienergetic L₂) :
    L₂.AreEquienergetic L₁ := ⟨h.1.symm, h.2.symm⟩

/-- Equienergeticity of finite looped graphs is transitive. -/
theorem AreEquienergetic.trans {U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} {L₃ : LoopedGraph U}
    (h₁₂ : L₁.AreEquienergetic L₂) (h₂₃ : L₂.AreEquienergetic L₃) :
    L₁.AreEquienergetic L₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

end SpectrumAndEnergy

end LoopedGraph

section SelfLoopEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Gutman self-loop energy** `E(G_S)` of a finite simple graph `G` with self-loops attached
at the vertex subset `S : Set V`, defined as `(withLoops G S).energy`. -/
noncomputable def selfLoopEnergy (G : SimpleGraph V) (S : Set V) : ℝ := (withLoops G S).energy

/-- Definitional expansion of `PaperLib.SimpleGraph.selfLoopEnergy`. -/
theorem selfLoopEnergy_def (G : SimpleGraph V) (S : Set V) :
    selfLoopEnergy G S = (withLoops G S).energy := by rfl

/-- Viewing a finite simple graph `G` as a loopless `LoopedGraph` preserves its energy. -/
@[simp]
theorem energy_toLoopedGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    (toLoopedGraph G).energy = G.energy := by
  have hev : (toLoopedGraph G).adjEigenvalues = G.adjEigenvalues := by
    have hlist : List.ofFn (toLoopedGraph G).adjEigenvalues = List.ofFn G.adjEigenvalues := by
      rw [LoopedGraph.adjEigenvalues_def, _root_.SimpleGraph.adjEigenvalues_def,
        ← (toLoopedGraph G).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
        ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
        adjMatrix_toLoopedGraph G ℝ]
    funext i
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
    simpa [List.getElem?_ofFn, i.isLt] using hget
  simp [LoopedGraph.energy_def, _root_.SimpleGraph.energy_def, hev]

/-- Attaching no self-loops (`S = ∅`) recovers the ordinary graph energy `G.energy`. -/
@[simp]
theorem selfLoopEnergy_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopEnergy G ∅ = G.energy := by
  rw [selfLoopEnergy_def, ← toLoopedGraph_def G, energy_toLoopedGraph]

private lemma charpoly_one_add {R : Type*} [CommRing R] (M : Matrix V V R) :
    (1 + M).charpoly = M.charpoly.comp (Polynomial.X - 1) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)
  have hcm : (1 + M).charmatrix = M.charmatrix.map φ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [φ, Matrix.charmatrix_apply_eq, sub_sub]
    · simp [φ, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij]
  rw [Matrix.charpoly, hcm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.charpoly]
  rfl

private lemma charpoly_one_sub {R : Type*} [CommRing R] (M : Matrix V V R) :
    (1 - M).charpoly = (-1 : R[X]) ^ Fintype.card V * M.charpoly.comp (1 - Polynomial.X) := by
  let ψ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (1 - Polynomial.X)
  have hcm : (1 - M).charmatrix = -(M.charmatrix.map ψ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [ψ, Matrix.charmatrix_apply_eq]; ring
    · simp [ψ, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij]
  rw [Matrix.charpoly, hcm, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← Matrix.charpoly]
  rfl

private lemma roots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)
    have hlin_ne : Polynomial.X - Polynomial.C (f a) ≠ 0 := Polynomial.X_sub_C_ne_zero (f a)
    rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero hlin_ne hprod_ne),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons,
      Multiset.singleton_add]

/-- Attaching a self-loop at every vertex (`S = Set.univ`) shifts all eigenvalues by `+1` and the
average loop density by `+1`, leaving `G.selfLoopEnergy Set.univ = G.energy`. -/
@[simp]
theorem selfLoopEnergy_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopEnergy G Set.univ = G.energy := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [selfLoopEnergy_def, LoopedGraph.energy_isEmpty, _root_.SimpleGraph.energy_def]
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    exact (Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)).symm
  · have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hind : (Set.univ : Set V).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext v; simp
    have hmat : (withLoops G Set.univ).adjMatrix ℝ = 1 + G.adjMatrix ℝ := by
      rw [adjMatrix_withLoops G Set.univ ℝ, hind, Matrix.diagonal_one]
    have hcp :
        ((withLoops G Set.univ).adjMatrix ℝ).charpoly =
          ∏ i : Fin (Fintype.card V),
            (Polynomial.X - Polynomial.C (G.adjEigenvalues i + 1)) := by
      rw [hmat, charpoly_one_add, G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [sub_sub, add_comm]
    have hroots :
        ((withLoops G Set.univ).adjMatrix ℝ).charpoly.roots =
          Finset.univ.val.map fun i ↦ G.adjEigenvalues i + 1 := by
      rw [hcp, roots_prod_X_sub_C]
    have hncard : (withLoops G Set.univ).loopSet.ncard = Fintype.card V := by
      rw [loopSet_withLoops, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [selfLoopEnergy_def, LoopedGraph.energy_eq_sum_map_roots_charpoly, hroots, hncard,
      div_self hn_ne, Multiset.map_map]
    simp [_root_.SimpleGraph.energy_def, Finset.sum]

/-- **Edgeless self-loop energy formula**: attaching self-loops at `S : Set V` on the edgeless
graph `⊥ : SimpleGraph V` produces self-loop energy `2 * |S| * (|V| - |S|) / |V|`. -/
theorem selfLoopEnergy_bot (S : Set V) :
    selfLoopEnergy (⊥ : SimpleGraph V) S =
      2 * (S.ncard : ℝ) * ((Fintype.card V - S.ncard : ℕ) : ℝ) / (Fintype.card V : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [selfLoopEnergy_def, LoopedGraph.energy_isEmpty, Fintype.card_eq_zero]; simp
  · set n := Fintype.card V
    set α := S.ncard
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hle : α ≤ n := by
      simpa [α, n, Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ S)
    have hmat :
        (withLoops (⊥ : SimpleGraph V) S).adjMatrix ℝ =
          Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ)) := by
      rw [adjMatrix_withLoops (⊥ : SimpleGraph V) S ℝ, _root_.SimpleGraph.adjMatrix_bot, add_zero]
    have hroots :
        ((withLoops (⊥ : SimpleGraph V) S).adjMatrix ℝ).charpoly.roots =
          Finset.univ.val.map (S.indicator fun _ ↦ (1 : ℝ)) := by
      rw [hmat, Matrix.charpoly_diagonal, roots_prod_X_sub_C]
    rw [selfLoopEnergy_def, LoopedGraph.energy_eq_sum_map_roots_charpoly, hroots,
      loopSet_withLoops, Multiset.map_map]
    change ∑ v : V, |S.indicator (fun _ ↦ (1 : ℝ)) v - (α : ℝ) / (n : ℝ)| = _
    let T : Finset V := Finset.univ.filter (· ∈ S)
    have hcardT : T.card = α := by simpa [T, α] using (Set.ncard_eq_toFinset_card' S).symm
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S)
      (fun v ↦ |S.indicator (fun _ ↦ (1 : ℝ)) v - (α : ℝ) / (n : ℝ)|)).symm
    rw [hsplit]
    have hdiv_le_one : (α : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hle)
    have hdiv_nonneg : 0 ≤ (α : ℝ) / (n : ℝ) := by positivity
    have hsum1 :
        ∑ v ∈ T, |S.indicator (fun _ ↦ (1 : ℝ)) v - (α : ℝ) / (n : ℝ)| =
          (α : ℝ) * (1 - (α : ℝ) / (n : ℝ)) := by
      have hcongr :
          ∑ v ∈ T, |S.indicator (fun _ ↦ (1 : ℝ)) v - (α : ℝ) / (n : ℝ)| =
            ∑ _v ∈ T, (1 - (α : ℝ) / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Set.indicator_of_mem (Finset.mem_filter.mp hv).2,
          abs_of_nonneg (sub_nonneg.mpr hdiv_le_one)]
      rw [hcongr, Finset.sum_const, hcardT, nsmul_eq_mul]
    have hcardTc : (Finset.univ.filter fun v : V ↦ v ∉ S).card = n - α := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (· ∈ S)
      rw [Finset.card_univ] at htot
      change T.card + (Finset.univ.filter fun v : V ↦ v ∉ S).card = n at htot
      omega
    have hsum2 :
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ S),
            |S.indicator (fun _ ↦ (1 : ℝ)) v - (α : ℝ) / (n : ℝ)| =
          ((n - α : ℕ) : ℝ) * ((α : ℝ) / (n : ℝ)) := by
      have hcongr :
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ S),
              |S.indicator (fun _ ↦ (1 : ℝ)) v - (α : ℝ) / (n : ℝ)| =
            ∑ _v ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), ((α : ℝ) / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Set.indicator_of_notMem (Finset.mem_filter.mp hv).2, zero_sub, abs_neg,
          abs_of_nonneg hdiv_nonneg]
      rw [hcongr, Finset.sum_const, hcardTc, nsmul_eq_mul]
    rw [show Finset.univ.filter (· ∈ S) = T from rfl, hsum1, hsum2, Nat.cast_sub hle]
    field_simp [hn_ne]
    ring

/-- **Gutman's bipartite complement symmetry** (Gutman–Redžepović–Furtula–Sahal, 2021): for any
finite bipartite simple graph `G` and any vertex subset `S : Set V`, replacing `S` by its
complement `Sᶜ` preserves the self-loop energy (`G.selfLoopEnergy Sᶜ = G.selfLoopEnergy S`). -/
theorem IsBipartite.selfLoopEnergy_compl {G : SimpleGraph V} (hG : G.IsBipartite) (S : Set V) :
    selfLoopEnergy G Sᶜ = selfLoopEnergy G S := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [selfLoopEnergy_def]
  · obtain ⟨c⟩ := hG
    let d : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    let P : Matrix V V ℝ := Matrix.diagonal d
    have hd_sq : ∀ v : V, d v * d v = 1 := fun v ↦ by dsimp only [d]; split_ifs <;> ring
    have hP_sq : P * P = 1 := by
      dsimp only [P]
      rw [Matrix.diagonal_mul_diagonal]
      ext u v
      by_cases huv : u = v
      · subst huv; simp [hd_sq]
      · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
    have hPAGP : P * G.adjMatrix ℝ * P = -G.adjMatrix ℝ := by
      refine Matrix.ext fun u v ↦ ?_
      dsimp only [P]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hadj : G.Adj u v
      · have hne_c : c u ≠ c v := c.valid hadj
        have hprod : d u * d v = -1 := by
          dsimp only [d]
          by_cases h1 : c u = 0 <;> by_cases h2 : c v = 0
          · exact absurd (h1.trans h2.symm) hne_c
          · simp [h1, h2]
          · simp [h1, h2]
          · have heq : c u = c v := by
              have hu := (c u).isLt
              have hv := (c v).isLt
              have h1' : (c u).val ≠ 0 := fun h ↦ h1 (Fin.ext h)
              have h2' : (c v).val ≠ 0 := fun h ↦ h2 (Fin.ext h)
              exact Fin.ext (by omega)
            exact absurd heq hne_c
        simp only [_root_.SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, Matrix.neg_apply]
        linarith
      · simp [hadj]
    let DS : Matrix V V ℝ := Matrix.diagonal (S.indicator fun _ ↦ (1 : ℝ))
    let DSc : Matrix V V ℝ := Matrix.diagonal (Sᶜ.indicator fun _ ↦ (1 : ℝ))
    have hDSc : DSc = 1 - DS := by
      refine Matrix.ext fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; by_cases hu : u ∈ S <;> simp [DS, DSc, hu]
      · simp [DS, DSc, Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
    have hPDS : P * DS * P = DS := by
      have hcomm : P * DS = DS * P := by
        simp only [P, DS, Matrix.diagonal_mul_diagonal]
        congr 1; ext v; exact mul_comm _ _
      rw [hcomm, mul_assoc, hP_sq, Matrix.mul_one]
    have hconj :
        P * (withLoops G Sᶜ).adjMatrix ℝ * P = 1 - (withLoops G S).adjMatrix ℝ := by
      rw [adjMatrix_withLoops G Sᶜ ℝ, adjMatrix_withLoops G S ℝ]
      change P * (DSc + G.adjMatrix ℝ) * P = 1 - (DS + G.adjMatrix ℝ)
      rw [hDSc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hP_sq, hPDS, hPAGP]
      refine Matrix.ext fun u v ↦ ?_; simp; ring
    have hsim_charpoly :
        ((withLoops G Sᶜ).adjMatrix ℝ).charpoly =
          (1 - (withLoops G S).adjMatrix ℝ).charpoly := by
      set M := (withLoops G Sᶜ).adjMatrix ℝ
      let dC : V → ℝ[X] := fun v ↦ Polynomial.C (d v)
      let PC : Matrix V V ℝ[X] := Matrix.diagonal dC
      have hdC_sq : ∀ v : V, dC v * dC v = 1 := fun v ↦ by
        simp only [dC, ← map_mul, hd_sq, map_one]
      have hPC_sq : PC * PC = 1 := by
        dsimp only [PC]
        rw [Matrix.diagonal_mul_diagonal]
        refine Matrix.ext fun u v ↦ ?_
        by_cases huv : u = v
        · subst huv; simp [hdC_sq]
        · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
      have hcm : (P * M * P).charmatrix = PC * M.charmatrix * PC := by
        refine Matrix.ext fun u v ↦ ?_
        by_cases huv : u = v
        · subst huv
          rw [Matrix.charmatrix_apply_eq]
          dsimp only [P, PC]
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
            Matrix.charmatrix_apply_eq]
          simp only [dC]
          calc
            Polynomial.X - Polynomial.C (d u * M u u * d u)
                = Polynomial.X * (Polynomial.C (d u) * Polynomial.C (d u)) -
                    Polynomial.C (d u) * Polynomial.C (M u u) * Polynomial.C (d u) := by
                  rw [← map_mul, hd_sq u, map_one, mul_one, ← map_mul, ← map_mul]
            _ = Polynomial.C (d u) * (Polynomial.X - Polynomial.C (M u u)) *
                  Polynomial.C (d u) := by ring
        · rw [Matrix.charmatrix_apply_ne _ _ _ huv]
          dsimp only [P, PC]
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
            Matrix.charmatrix_apply_ne _ _ _ huv]
          simp only [dC, map_mul]
          ring
      have hPMP : (P * M * P).charpoly = M.charpoly := by
        rw [Matrix.charpoly, hcm, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
          hPC_sq, Matrix.det_one, one_mul, ← Matrix.charpoly]
      rw [← hPMP, hconj]
    have hcp_compl :
        ((withLoops G Sᶜ).adjMatrix ℝ).charpoly =
          ∏ i : Fin (Fintype.card V),
            (Polynomial.X - Polynomial.C (1 - (withLoops G S).adjEigenvalues i)) := by
      rw [hsim_charpoly, charpoly_one_sub, (withLoops G S).charpoly_adjMatrix_real_eq_prod,
        Polynomial.prod_comp]
      have hpow :
          (-1 : ℝ[X]) ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), (-1 : ℝ[X]) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_one]
      ring
    have hroots_compl :
        ((withLoops G Sᶜ).adjMatrix ℝ).charpoly.roots =
          Finset.univ.val.map fun i ↦ 1 - (withLoops G S).adjEigenvalues i := by
      rw [hcp_compl, roots_prod_X_sub_C]
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hle : S.ncard ≤ Fintype.card V := by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ S)
    have hncard_compl : Sᶜ.ncard = Fintype.card V - S.ncard := by
      have hadd := Set.ncard_compl_add_ncard S
      rw [Nat.card_eq_fintype_card] at hadd
      omega
    have havg :
        (Sᶜ.ncard : ℝ) / (Fintype.card V : ℝ) =
          1 - (S.ncard : ℝ) / (Fintype.card V : ℝ) := by
      rw [hncard_compl, Nat.cast_sub hle, sub_div, div_self hn_ne]
    rw [selfLoopEnergy_def, selfLoopEnergy_def, LoopedGraph.energy_eq_sum_map_roots_charpoly,
      hroots_compl, loopSet_withLoops, havg, Multiset.map_map]
    change ∑ i : Fin (Fintype.card V),
        |(1 - (withLoops G S).adjEigenvalues i) - (1 - (S.ncard : ℝ) / (Fintype.card V : ℝ))| =
      (withLoops G S).energy
    rw [LoopedGraph.energy_def, loopSet_withLoops]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (1 - (withLoops G S).adjEigenvalues i) -
        (1 - (S.ncard : ℝ) / (Fintype.card V : ℝ)) =
      -((withLoops G S).adjEigenvalues i - (S.ncard : ℝ) / (Fintype.card V : ℝ)) by ring,
      abs_neg]

end SelfLoopEnergy

/-! ### 3. Operations: Disjoint Unions, Replicated Copies, and Complete Joins -/

namespace LoopedGraph

section Sum

variable {V W : Type*}

/-- Disjoint union `L₁.sum L₂` of two looped graphs `L₁ : LoopedGraph V` and `L₂ : LoopedGraph W`
on `V ⊕ W`. -/
@[expose]
def sum (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) : LoopedGraph (V ⊕ W) where
  edgePairs := {p | match p.1, p.2 with
    | .inl u, .inl v => L₁.Adj u v
    | .inr u, .inr v => L₂.Adj u v
    | .inl _, .inr _ | .inr _, .inl _ => False}
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact L₁.adj_symm h
    · exact h
    · exact h
    · exact L₂.adj_symm h⟩

/-- Definitional expansion of adjacency in `LoopedGraph.sum`. -/
theorem sum_def (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.sum L₂).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => L₁.Adj u v
      | .inr u, .inr v => L₂.Adj u v
      | .inl _, .inr _ | .inr _, .inl _ => False := rfl

@[simp, grind =]
theorem sum_adj_inl (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (u v : V) :
    (L₁.sum L₂).Adj (.inl u) (.inl v) ↔ L₁.Adj u v := Iff.rfl

@[simp, grind =]
theorem sum_adj_inr (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (u v : W) :
    (L₁.sum L₂).Adj (.inr u) (.inr v) ↔ L₂.Adj u v := Iff.rfl

@[simp]
theorem not_sum_adj_inl_inr (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (u : V) (w : W) :
    ¬ (L₁.sum L₂).Adj (.inl u) (.inr w) := id

@[simp]
theorem not_sum_adj_inr_inl (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (w : W) (u : V) :
    ¬ (L₁.sum L₂).Adj (.inr w) (.inl u) := id

/-- The underlying simple graph of `L₁.sum L₂` is `L₁.toSimpleGraph ⊕g L₂.toSimpleGraph`. -/
@[simp, grind =]
theorem toSimpleGraph_sum (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.sum L₂).toSimpleGraph = L₁.toSimpleGraph ⊕g L₂.toSimpleGraph := by
  ext (u | u) (v | v) <;> simp

/-- The loop set of `L₁.sum L₂` is `Sum.inl '' L₁.loopSet ∪ Sum.inr '' L₂.loopSet`. -/
theorem loopSet_sum (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.sum L₂).loopSet = Sum.inl '' L₁.loopSet ∪ Sum.inr '' L₂.loopSet := by
  ext (v | w) <;> simp

/-- Loop-count additivity for disjoint unions of looped graphs on finite vertex types. -/
@[simp]
theorem ncard_loopSet_sum [Finite V] [Finite W] (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.sum L₂).loopSet.ncard = L₁.loopSet.ncard + L₂.loopSet.ncard := by
  have hdisj : Disjoint (Sum.inl '' L₁.loopSet : Set (V ⊕ W)) (Sum.inr '' L₂.loopSet) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [loopSet_sum, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- The adjacency matrix of `L₁.sum L₂` is the block-diagonal matrix
`Matrix.fromBlocks (L₁.adjMatrix R) 0 0 (L₂.adjMatrix R)`. -/
theorem adjMatrix_sum (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (R : Type*) [Zero R] [One R] :
    (L₁.sum L₂).adjMatrix R = Matrix.fromBlocks (L₁.adjMatrix R) 0 0 (L₂.adjMatrix R) := by
  ext (u | u) (v | v)
  · by_cases h : L₁.Adj u v <;> simp [h]
  · simp
  · simp
  · by_cases h : L₂.Adj u v <;> simp [h]

/-- Characteristic polynomial factorization for disjoint unions of finite looped graphs. -/
@[simp]
theorem charpoly_adjMatrix_sum [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (R : Type*) [CommRing R] :
    ((L₁.sum L₂).adjMatrix R).charpoly =
      (L₁.adjMatrix R).charpoly * (L₂.adjMatrix R).charpoly := by
  rw [adjMatrix_sum, Matrix.charpoly_fromBlocks_zero₁₂]

end Sum

section Copies

variable {V : Type*}

/-- The `n`-fold disjoint union `L.copies n` (`n L`) of a looped graph `L` on `Fin n × V`. -/
@[expose]
def copies (n : ℕ) (L : LoopedGraph V) : LoopedGraph (Fin n × V) where
  edgePairs := {p | p.1.1 = p.2.1 ∧ L.Adj p.1.2 p.2.2}
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, L.adj_symm h.2⟩⟩

/-- Definitional expansion of adjacency in `LoopedGraph.copies`. -/
theorem copies_def (n : ℕ) (L : LoopedGraph V) :
    (L.copies n).Adj = fun p q ↦ p.1 = q.1 ∧ L.Adj p.2 q.2 := rfl

@[simp, grind =]
theorem copies_adj (n : ℕ) (L : LoopedGraph V) (p q : Fin n × V) :
    (L.copies n).Adj p q ↔ p.1 = q.1 ∧ L.Adj p.2 q.2 := Iff.rfl

/-- Adjacency in `(L.copies n).toSimpleGraph` holds if and only if both vertices lie in the same
copy and are adjacent in `L.toSimpleGraph`. -/
@[grind =]
theorem toSimpleGraph_copies_adj (n : ℕ) (L : LoopedGraph V) (p q : Fin n × V) :
    (L.copies n).toSimpleGraph.Adj p q ↔ p.1 = q.1 ∧ L.toSimpleGraph.Adj p.2 q.2 := by
  rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩
  simp only [toSimpleGraph_adj, copies_adj, ne_eq, Prod.mk.injEq, not_and]
  grind

/-- Characterization of the underlying simple graph `(L.copies n).toSimpleGraph`. -/
theorem toSimpleGraph_copies (n : ℕ) (L : LoopedGraph V) :
    (L.copies n).toSimpleGraph =
      SimpleGraph.mk (fun p q : Fin n × V ↦ p.1 = q.1 ∧ L.toSimpleGraph.Adj p.2 q.2)
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ L.toSimpleGraph.loopless.irrefl _ h.2⟩ := by
  ext p q; exact L.toSimpleGraph_copies_adj n p q

/-- The loop set of `L.copies n` is `Set.univ ×ˢ L.loopSet`. -/
theorem loopSet_copies (n : ℕ) (L : LoopedGraph V) :
    (L.copies n).loopSet = (Set.univ : Set (Fin n)) ×ˢ L.loopSet := by ext ⟨_, _⟩; simp

/-- Loop-count scaling `|(n L).loopSet| = n * |L.loopSet|`. -/
@[simp]
theorem ncard_loopSet_copies (n : ℕ) (L : LoopedGraph V) :
    (L.copies n).loopSet.ncard = n * L.loopSet.ncard := by
  rw [loopSet_copies, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

/-- Over any `MulZeroOneClass R`, `(L.copies n).adjMatrix R` equals the Kronecker product
`(1 : Matrix (Fin n) (Fin n) R) ⊗ₖ L.adjMatrix R`. -/
theorem adjMatrix_copies_eq_kronecker (n : ℕ) (L : LoopedGraph V) (R : Type*)
    [MulZeroOneClass R] :
    (L.copies n).adjMatrix R = (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ L.adjMatrix R := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [Matrix.kroneckerMap_apply]
  by_cases hij : i = j
  · subst hij; by_cases hadj : L.Adj u v <;> simp [hadj]
  · simp [hij, Matrix.one_apply_ne hij]

/-- Reindexing `Fin n × V ≃ V × Fin n` identifies `(L.copies n).adjMatrix R` with the
`n`-block-diagonal matrix `Matrix.blockDiagonal (fun _ : Fin n ↦ L.adjMatrix R)`. -/
theorem adjMatrix_copies_eq_reindex_blockDiagonal (n : ℕ) (L : LoopedGraph V) (R : Type*)
    [Zero R] [One R] :
    (L.copies n).adjMatrix R =
      Matrix.reindex (Equiv.prodComm V (Fin n)) (Equiv.prodComm V (Fin n))
        (Matrix.blockDiagonal fun _ : Fin n ↦ L.adjMatrix R) := by
  refine Matrix.ext fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases hij : i = j
  · subst hij; by_cases hadj : L.Adj u v <;> simp [Matrix.blockDiagonal_apply_eq, hadj]
  · have hnadj : ¬ (L.copies n).Adj (i, u) (j, v) := fun h ↦ hij h.1
    rw [adjMatrix_apply_of_not_adj hnadj, Matrix.blockDiagonal_apply_ne _ _ _ hij]

/-- Over any commutative ring `R`, the characteristic polynomial of `(L.copies n).adjMatrix R` is
`((L.adjMatrix R).charpoly) ^ n`. -/
@[simp]
theorem charpoly_adjMatrix_copies [Fintype V] [DecidableEq V] (n : ℕ) (L : LoopedGraph V)
    (R : Type*) [CommRing R] :
    ((L.copies n).adjMatrix R).charpoly = ((L.adjMatrix R).charpoly) ^ n := by
  rw [adjMatrix_copies_eq_reindex_blockDiagonal, Matrix.charpoly_reindex]
  have hcm :
      (Matrix.blockDiagonal fun _ : Fin n ↦ L.adjMatrix R).charmatrix =
        Matrix.blockDiagonal fun _ : Fin n ↦ (L.adjMatrix R).charmatrix := by
    ext ⟨u, i⟩ ⟨v, j⟩
    by_cases hij : i = j
    · subst hij
      by_cases huv : u = v
      · subst huv; simp [Matrix.charmatrix_apply_eq, Matrix.blockDiagonal_apply_eq]
      · have hp : (u, i) ≠ (v, i) := fun h ↦ huv (Prod.mk.inj h).1
        simp [Matrix.charmatrix_apply_ne _ _ _ hp, Matrix.charmatrix_apply_ne _ _ _ huv,
          Matrix.blockDiagonal_apply_eq]
    · have hp : (u, i) ≠ (v, j) := fun h ↦ hij (Prod.mk.inj h).2
      simp [Matrix.charmatrix_apply_ne _ _ _ hp, Matrix.blockDiagonal_apply_ne _ _ _ hij]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Matrix.charpoly]

/-- Gutman self-loop energy scales linearly under taking `n` disjoint copies:
`(L.copies n).energy = n * L.energy`. -/
@[simp]
theorem energy_copies [Fintype V] [DecidableEq V] (n : ℕ) (L : LoopedGraph V) :
    (L.copies n).energy = (n : ℝ) * L.energy := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE : IsEmpty (Fin 0 × V) := inferInstance
    rw [energy_isEmpty, Nat.cast_zero, zero_mul]
  · rcases isEmpty_or_nonempty V with hV | hNV
    · have hE : IsEmpty (Fin n × V) := inferInstance
      rw [energy_isEmpty, L.energy_isEmpty, mul_zero]
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hroots :
          (((L.copies n).adjMatrix ℝ).charpoly).roots =
            n • ((L.adjMatrix ℝ).charpoly).roots := by
        rw [charpoly_adjMatrix_copies, Polynomial.roots_pow]
      have havg :
          ((L.copies n).loopSet.ncard : ℝ) / (Fintype.card (Fin n × V) : ℝ) =
            (L.loopSet.ncard : ℝ) / (Fintype.card V : ℝ) := by
        rw [ncard_loopSet_copies, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
          mul_div_mul_left _ _ hn_ne]
      rw [energy_eq_sum_map_roots_charpoly, energy_eq_sum_map_roots_charpoly, hroots, havg,
        Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

/-- In `L.copies n`, the `(i, u)`-th row sum of `(L.copies n).adjMatrix R` equals the `u`-th row
sum of `L.adjMatrix R`. -/
theorem sum_adjMatrix_copies_row [Fintype V] (n : ℕ) (L : LoopedGraph V) (R : Type*)
    [AddCommMonoid R] [One R] (i : Fin n) (u : V) :
    ∑ q : Fin n × V, (L.copies n).adjMatrix R (i, u) q = ∑ v : V, L.adjMatrix R u v := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : L.Adj u v <;> simp [hadj]
  · intro j _ hji
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    exact adjMatrix_apply_of_not_adj fun h ↦ hji h.1.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Whenever `1 ≤ n`, the underlying simple graph `(L.copies n).toSimpleGraph` is `k`-clique-free
if and only if `L.toSimpleGraph` is `k`-clique-free. -/
theorem cliqueFree_toSimpleGraph_copies {n : ℕ} (hn : 1 ≤ n) (L : LoopedGraph V) (k : ℕ) :
    (L.copies n).toSimpleGraph.CliqueFree k ↔ L.toSimpleGraph.CliqueFree k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact iff_of_false (fun h ↦ h ∅ ⟨by simp, rfl⟩) (fun h ↦ h ∅ ⟨by simp, rfl⟩)
  · constructor
    · intro hcf t ht
      let i₀ : Fin n := ⟨0, hn⟩
      let emb : V ↪ Fin n × V := ⟨fun u ↦ (i₀, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      refine hcf (t.map emb) ⟨?_, by simp [ht.card_eq]⟩
      intro p hp q hq hpq
      rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hq with ⟨v, hv, rfl⟩
      exact (L.toSimpleGraph_copies_adj n (i₀, u) (i₀, v)).mpr
        ⟨rfl, ht.isClique hu hv fun h ↦ hpq (congrArg emb h)⟩
    · intro hcf s hs
      obtain ⟨⟨i₀, u₀⟩, hp₀⟩ := Finset.card_pos.mp (hs.card_eq ▸ hk)
      have hsame : ∀ p ∈ s, p.1 = i₀ := fun p hp ↦ by
        by_cases heq : p = (i₀, u₀)
        · rw [heq]
        · exact ((L.toSimpleGraph_copies_adj n p (i₀, u₀)).mp (hs.isClique hp hp₀ heq)).1
      have hinj : Set.InjOn Prod.snd (s : Set (Fin n × V)) := fun p hp q hq hsnd ↦
        Prod.ext ((hsame p hp).trans (hsame q hq).symm) hsnd
      refine hcf (s.image Prod.snd) ⟨?_, by rw [Finset.card_image_of_injOn hinj, hs.card_eq]⟩
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      exact ((L.toSimpleGraph_copies_adj n p q).mp
        (hs.isClique hp hq fun h ↦ huv (congrArg Prod.snd h))).2

end Copies

section Join

variable {V W : Type*}

/-- Complete join `L₁.join L₂` (`L₁ ∨ L₂`) of two looped graphs `L₁ : LoopedGraph V` and
`L₂ : LoopedGraph W` on `V ⊕ W`, preserving internal adjacencies (and self-loops) on each summand
and connecting every left vertex to every right vertex. -/
@[expose]
def join (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) : LoopedGraph (V ⊕ W) where
  edgePairs := {p | match p.1, p.2 with
    | .inl u, .inl v => L₁.Adj u v
    | .inr u, .inr v => L₂.Adj u v
    | .inl _, .inr _ | .inr _, .inl _ => True}
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact L₁.adj_symm h
    · trivial
    · trivial
    · exact L₂.adj_symm h⟩

/-- Definitional expansion of adjacency in `LoopedGraph.join`. -/
theorem join_def (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.join L₂).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => L₁.Adj u v
      | .inr u, .inr v => L₂.Adj u v
      | .inl _, .inr _ | .inr _, .inl _ => True := rfl

@[simp, grind =]
theorem join_adj_inl (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (u v : V) :
    (L₁.join L₂).Adj (.inl u) (.inl v) ↔ L₁.Adj u v := Iff.rfl

@[simp, grind =]
theorem join_adj_inr (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (u v : W) :
    (L₁.join L₂).Adj (.inr u) (.inr v) ↔ L₂.Adj u v := Iff.rfl

@[simp, grind .]
theorem join_adj_inl_inr (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (u : V) (w : W) :
    (L₁.join L₂).Adj (.inl u) (.inr w) := trivial

@[simp, grind .]
theorem join_adj_inr_inl (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (w : W) (u : V) :
    (L₁.join L₂).Adj (.inr w) (.inl u) := trivial

/-- The underlying simple graph of `L₁.join L₂` is the simple-graph join
`L₁.toSimpleGraph.join L₂.toSimpleGraph`. -/
@[simp, grind =]
theorem toSimpleGraph_join (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.join L₂).toSimpleGraph = L₁.toSimpleGraph.join L₂.toSimpleGraph := by
  ext (u | u) (v | v) <;> simp

/-- The loop set of `L₁.join L₂` is `Sum.inl '' L₁.loopSet ∪ Sum.inr '' L₂.loopSet`. -/
theorem loopSet_join (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.join L₂).loopSet = Sum.inl '' L₁.loopSet ∪ Sum.inr '' L₂.loopSet := by
  ext (v | w) <;> simp

/-- Loop-count additivity for complete joins of looped graphs on finite vertex types. -/
@[simp]
theorem ncard_loopSet_join [Finite V] [Finite W] (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    (L₁.join L₂).loopSet.ncard = L₁.loopSet.ncard + L₂.loopSet.ncard := by
  have hdisj : Disjoint (Sum.inl '' L₁.loopSet : Set (V ⊕ W)) (Sum.inr '' L₂.loopSet) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [loopSet_join, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- The adjacency matrix of `L₁.join L₂` is the block matrix with diagonal blocks `L₁.adjMatrix R`
and `L₂.adjMatrix R` and all-ones off-diagonal blocks. -/
theorem adjMatrix_join (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) (R : Type*) [Zero R] [One R] :
    (L₁.join L₂).adjMatrix R =
      Matrix.fromBlocks (L₁.adjMatrix R) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) (L₂.adjMatrix R) := by
  ext (u | u) (v | v)
  · by_cases h : L₁.Adj u v <;> simp [h]
  · simp
  · simp
  · by_cases h : L₂.Adj u v <;> simp [h]

/-- Under an isomorphism `e : (L₁.join B₁.toLoopedGraph).Iso (L₂.join B₂.toLoopedGraph)` where
`L₁.loopSet = Set.univ` and `B₂` is loopless, every left vertex `.inl v₁` maps into the left
summand of `V₂ ⊕ W₂`. -/
theorem Iso.isLeft_apply_inl_of_joinToLoopedGraph {V₁ W₁ V₂ W₂ : Type*}
    {L₁ : LoopedGraph V₁} {B₁ : SimpleGraph W₁}
    {L₂ : LoopedGraph V₂} {B₂ : SimpleGraph W₂}
    (e : (L₁.join (toLoopedGraph B₁)).Iso (L₂.join (toLoopedGraph B₂)))
    (h₁ : L₁.loopSet = Set.univ) (v₁ : V₁) :
    (e (.inl v₁)).isLeft = true := by
  cases hy : e (.inl v₁) with
  | inl _ => rfl
  | inr w₂ =>
    exfalso
    have hloop : (L₂.join (toLoopedGraph B₂)).Adj (e (.inl v₁)) (e (.inl v₁)) :=
      e.map_adj_iff.mpr (by rw [join_adj_inl, ← mem_loopSet, h₁]; trivial)
    rw [hy, join_adj_inr, toLoopedGraph_adj] at hloop
    exact B₂.loopless.irrefl w₂ hloop

/-- If `L₁` and `L₂` carry self-loops at every vertex (`loopSet = Set.univ`) and `B₁`, `B₂` are
loopless simple graphs, any looped-graph isomorphism
`e : (L₁.join (toLoopedGraph B₁)).Iso (L₂.join (toLoopedGraph B₂))` restricts on loop-bearing
vertices to a looped-graph isomorphism `L₁.Iso L₂`. -/
def Iso.restrictLeftOfJoinToLoopedGraph {V₁ W₁ V₂ W₂ : Type*}
    {L₁ : LoopedGraph V₁} {B₁ : SimpleGraph W₁}
    {L₂ : LoopedGraph V₂} {B₂ : SimpleGraph W₂}
    (e : (L₁.join (toLoopedGraph B₁)).Iso (L₂.join (toLoopedGraph B₂)))
    (h₁ : L₁.loopSet = Set.univ) (h₂ : L₂.loopSet = Set.univ) :
    L₁.Iso L₂ where
  toFun v₁ := (e (.inl v₁)).getLeft (e.isLeft_apply_inl_of_joinToLoopedGraph h₁ v₁)
  invFun v₂ := (e.symm (.inl v₂)).getLeft (e.symm.isLeft_apply_inl_of_joinToLoopedGraph h₂ v₂)
  left_inv v₁ := by
    apply Sum.inl_injective (β := W₁)
    simp only [Sum.inl_getLeft, e.symm_apply_apply]
  right_inv v₂ := by
    apply Sum.inl_injective (β := W₂)
    simp only [Sum.inl_getLeft, e.apply_symm_apply]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk]
    rw [← L₂.join_adj_inl (toLoopedGraph B₂), Sum.inl_getLeft, Sum.inl_getLeft,
      e.map_adj_iff, join_adj_inl]

/-- Applying `e.restrictLeftOfJoinToLoopedGraph h₁ h₂` at `v` commutes with `Sum.inl` and `e`. -/
@[simp]
theorem Iso.inl_restrictLeftOfJoinToLoopedGraph_apply {V₁ W₁ V₂ W₂ : Type*}
    {L₁ : LoopedGraph V₁} {B₁ : SimpleGraph W₁}
    {L₂ : LoopedGraph V₂} {B₂ : SimpleGraph W₂}
    (e : (L₁.join (toLoopedGraph B₁)).Iso (L₂.join (toLoopedGraph B₂)))
    (h₁ : L₁.loopSet = Set.univ) (h₂ : L₂.loopSet = Set.univ) (v : V₁) :
    Sum.inl (e.restrictLeftOfJoinToLoopedGraph h₁ h₂ v) = e (.inl v) :=
  Sum.inl_getLeft (e (.inl v)) (e.isLeft_apply_inl_of_joinToLoopedGraph h₁ v)

end Join

end LoopedGraph

/-! ### 4. Concrete Two-Vertex Self-Loop Energy Witnesses -/

section Witnesses

/-- Attaching a single self-loop at vertex `0` of the edgeless two-vertex graph
`⊥ : SimpleGraph (Fin 2)` yields self-loop energy `1`. -/
theorem selfLoopEnergy_bot_fin_two_singleton_zero :
    selfLoopEnergy (⊥ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) = 1 := by
  rw [selfLoopEnergy_bot, Set.ncard_singleton, Fintype.card_fin]
  norm_num

/-- Attaching a single self-loop at vertex `0` of `K₂ = (⊤ : SimpleGraph (Fin 2))` yields
self-loop energy `√5`. -/
theorem selfLoopEnergy_top_fin_two_singleton_zero :
    selfLoopEnergy (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) = Real.sqrt 5 := by
  let L : LoopedGraph (Fin 2) := withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))
  let i₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by decide⟩
  let i₁ : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {i₀, i₁} := by decide
  have hne01 : i₀ ≠ i₁ := by decide
  have hncard : L.loopSet.ncard = 1 := by
    rw [loopSet_withLoops, Set.ncard_singleton]
  have htr : L.adjEigenvalues i₀ + L.adjEigenvalues i₁ = 1 := by
    have hs := L.sum_adjEigenvalues_eq_ncard_loopSet
    rw [huniv, Finset.sum_pair hne01, hncard, Nat.cast_one] at hs
    exact hs
  have hdet_mat : (L.adjMatrix ℝ).det = -1 := by
    have h00 : L.adjMatrix ℝ 0 0 = 1 := LoopedGraph.adjMatrix_apply_of_adj (by simp [L])
    have h01 : L.adjMatrix ℝ 0 1 = 1 :=
      LoopedGraph.adjMatrix_apply_of_adj (by simp [L, withLoops_adj])
    have h10 : L.adjMatrix ℝ 1 0 = 1 :=
      LoopedGraph.adjMatrix_apply_of_adj (by simp [L, withLoops_adj])
    have h11 : L.adjMatrix ℝ 1 1 = 0 := LoopedGraph.adjMatrix_apply_of_not_adj (by simp [L])
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    norm_num
  have hdet_ev : L.adjEigenvalues i₀ * L.adjEigenvalues i₁ = -1 := by
    have hd :
        (L.adjMatrix ℝ).det = ∏ i : Fin (Fintype.card (Fin 2)), L.adjEigenvalues i := by
      rw [L.isHermitian_adjMatrix_real.det_eq_prod_eigenvalues]
      exact Fintype.prod_equiv
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm _ _ fun _ ↦ rfl
    rw [hdet_mat, huniv, Finset.prod_pair hne01] at hd
    exact hd.symm
  have hE :
      selfLoopEnergy (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) =
        |L.adjEigenvalues i₀ - 1 / 2| + |L.adjEigenvalues i₁ - 1 / 2| := by
    rw [selfLoopEnergy_def, LoopedGraph.energy_def, huniv, Finset.sum_pair hne01]
    have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by rw [Fintype.card_fin]; norm_num
    rw [hncard, Nat.cast_one, hcard2]
  have hd_neg : L.adjEigenvalues i₁ - 1 / 2 = -(L.adjEigenvalues i₀ - 1 / 2) := by linarith
  have hd_sq : (L.adjEigenvalues i₀ - 1 / 2) ^ 2 = 5 / 4 := by
    have hmul :
        (L.adjEigenvalues i₀ - 1 / 2) * (L.adjEigenvalues i₁ - 1 / 2) = -5 / 4 := by
      calc
        (L.adjEigenvalues i₀ - 1 / 2) * (L.adjEigenvalues i₁ - 1 / 2) =
            L.adjEigenvalues i₀ * L.adjEigenvalues i₁ -
              (L.adjEigenvalues i₀ + L.adjEigenvalues i₁) / 2 + 1 / 4 := by ring
        _ = -5 / 4 := by rw [hdet_ev, htr]; norm_num
    rw [hd_neg] at hmul
    linarith [show (L.adjEigenvalues i₀ - 1 / 2) * -(L.adjEigenvalues i₀ - 1 / 2) =
      -(L.adjEigenvalues i₀ - 1 / 2) ^ 2 by ring]
  have hsq : (|L.adjEigenvalues i₀ - 1 / 2| + |L.adjEigenvalues i₁ - 1 / 2|) ^ 2 = 5 := by
    rw [hd_neg, abs_neg]
    calc
      (|L.adjEigenvalues i₀ - 1 / 2| + |L.adjEigenvalues i₀ - 1 / 2|) ^ 2 =
          4 * |L.adjEigenvalues i₀ - 1 / 2| ^ 2 := by ring
      _ = 4 * (L.adjEigenvalues i₀ - 1 / 2) ^ 2 := by rw [sq_abs]
      _ = 5 := by rw [hd_sq]; norm_num
  rw [hE, ← hsq, Real.sqrt_sq (by positivity)]

/-- By Gutman's bipartite complement symmetry on `K₂`, attaching a single self-loop at vertex `1`
also yields self-loop energy `√5`. -/
theorem selfLoopEnergy_top_fin_two_singleton_one :
    selfLoopEnergy (⊤ : SimpleGraph (Fin 2)) ({1} : Set (Fin 2)) = Real.sqrt 5 := by
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨_root_.SimpleGraph.Coloring.mk id fun {_ _} h ↦ h⟩
  have hcompl : ({0} : Set (Fin 2))ᶜ = ({1} : Set (Fin 2)) := by
    ext x; fin_cases x <;> simp
  rw [← hcompl, IsBipartite.selfLoopEnergy_compl hbip, selfLoopEnergy_top_fin_two_singleton_zero]

/-- Attaching a single self-loop at vertex `0` of `K₂` strictly increases its Gutman energy
(`2 < √5`). -/
theorem energy_lt_selfLoopEnergy_top_fin_two_singleton_zero :
    (⊤ : SimpleGraph (Fin 2)).energy <
      selfLoopEnergy (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) := by
  rw [_root_.SimpleGraph.energy_top_fin_two, selfLoopEnergy_top_fin_two_singleton_zero]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Witnesses

end PaperLib.SimpleGraph
