module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Incidence-Weighted Hypergraphs, Kirchhoff Laplacians, and Normalized Laplacian Spectra

This module develops the combinatorial and matrix-spectral theory of incidence-simple hypergraphs
`IncidenceHypergraph V E` and real incidence-weighted hypergraphs `IncidenceWeightedHypergraph V E`:

1. **Incidence-simple hypergraphs (`IncidenceHypergraph`)**: binary incidence relation
   `inc : V → E → Prop`, incident hyperedge set `incEdgeSet`, incident vertex set `edgeVertSet`,
   combinatorial degree `deg` and hyperedge size `edgeSize` via `Set.ncard` (requiring zero
   decidability assumptions), maximum degree `maxDeg` ($\Delta$) and maximum hyperedge size
   `maxEdgeSize` ($\nabla$) with empty-type guards and `IsGreatest` attainment on nonempty finite
   types, primal $2$-section simple graph `adjGraph`, and realization as an edge-indexed
   `MultiHypergraph V E` (`toMultiHypergraph`) with degree, hyperedge-cardinality, and handshaking
   identities.
2. **Incidence-weighted hypergraphs (`IncidenceWeightedHypergraph`)**: real incidence weights
   `weight : V → E → ℝ` supported on `inc` (`weight_ne_zero_iff`), canonical constructor `ofWeight`,
   weight-only extensionality (`IncidenceWeightedHypergraph.ext`), vertex magnitude `mag`, hyperedge
   effect `eff`, double-counting identity `sum_mag_eq_sum_eff`, unit-signed $\{-1, 0, 1\}$
   specializations (`mag_eq_deg_of_sq_eq_one`, `eff_eq_edgeSize_of_sq_eq_one`), and symmetric
   zero-diagonal pairwise hyperedge adjacency weights `adjWeight` ($\zeta_e$).
3. **Associated hypergraph matrices and Gram factorizations**: diagonal magnitude matrix
   `magMatrix` ($M(G)$), Moore–Penrose inverse square-root diagonal matrix `invSqrtMagMatrix`
   ($M^{-1/2}(G)$, guarded with `0` when `mag v = 0`), incidence matrix `incMatrix` ($H(G)$),
   adjacency matrix `adjMatrix` ($A(G)$), normalized adjacency matrix `normAdjMatrix` ($C(G)$),
   Kirchhoff Laplacian `kirchhoffLaplacian` ($K(G) = M(G) - A(G) = H(G) H(G)^\top$), and normalized
   Laplacian `normLaplacian` ($L(G) = M^{-1/2}(G) K(G) M^{-1/2}(G)$), together with symmetry,
   positive semidefiniteness, diagonal structure, and $L(G) = 1 - C(G)$ when all magnitudes are
   strictly positive.
4. **Rayleigh–Ritz extremal characterizations and the maximum hyperedge-size spectral bound**:
   `Matrix.rayleighQuotient_of_ne_zero`, `Matrix.IsHermitian.isGreatest_rayleighQuotient`, and
   `Matrix.IsHermitian.isLeast_rayleighQuotient` on `Matrix.rayleighQuotient`; quadratic form and
   Rayleigh quotient expansions of $K(G)$ and $L(G)$; the unconditional Mulas–Duttweiler spectral
   upper bound `eigenvalues₀_zero_normLaplacian_le_maxEdgeSize` ($\lambda_{\max}(L(G)) \le \nabla$);
   and concrete three-vertex witnesses on `Fin 3` (`singleEdgeThreeWitness`,
   `nonuniformWeightedWitness`, `isolatedVertexWitness`).

## Main declarations

- **Incidence-simple hypergraphs**: `IncidenceHypergraph`, `IncidenceHypergraph.incEdgeSet`,
  `IncidenceHypergraph.edgeVertSet`, `IncidenceHypergraph.deg`, `IncidenceHypergraph.edgeSize`,
  `IncidenceHypergraph.deg_eq_card_filter`, `IncidenceHypergraph.edgeSize_eq_card_filter`,
  `IncidenceHypergraph.maxDeg`, `IncidenceHypergraph.maxEdgeSize`,
  `IncidenceHypergraph.deg_le_maxDeg`, `IncidenceHypergraph.edgeSize_le_maxEdgeSize`,
  `IncidenceHypergraph.isGreatest_maxDeg`, `IncidenceHypergraph.isGreatest_maxEdgeSize`,
  `IncidenceHypergraph.adjGraph`, `IncidenceHypergraph.toMultiHypergraph`,
  `IncidenceHypergraph.toMultiHypergraph_degree_eq_deg`,
  `IncidenceHypergraph.card_toMultiHypergraph_inc_eq_edgeSize`,
  `IncidenceHypergraph.sum_deg_eq_sum_edgeSize`.
- **Incidence-weighted hypergraphs, magnitudes, effects, and adjacency weights**:
  `IncidenceWeightedHypergraph`, `IncidenceWeightedHypergraph.ext`,
  `IncidenceWeightedHypergraph.ofWeight`, `IncidenceWeightedHypergraph.weight_eq_zero_iff`,
  `IncidenceWeightedHypergraph.mag`, `IncidenceWeightedHypergraph.eff`,
  `IncidenceWeightedHypergraph.sum_mag_eq_sum_eff`, `IncidenceWeightedHypergraph.mag_nonneg`,
  `IncidenceWeightedHypergraph.eff_nonneg`, `IncidenceWeightedHypergraph.mag_eq_zero_iff`,
  `IncidenceWeightedHypergraph.mag_pos_iff`, `IncidenceWeightedHypergraph.eff_eq_zero_iff`,
  `IncidenceWeightedHypergraph.eff_pos_iff`,
  `IncidenceWeightedHypergraph.weight_eq_zero_of_mag_eq_zero`,
  `IncidenceWeightedHypergraph.mag_eq_deg_of_sq_eq_one`,
  `IncidenceWeightedHypergraph.eff_eq_edgeSize_of_sq_eq_one`,
  `IncidenceWeightedHypergraph.mag_eq_deg_of_mem_unitSigned`,
  `IncidenceWeightedHypergraph.eff_eq_edgeSize_of_mem_unitSigned`,
  `IncidenceWeightedHypergraph.adjWeight`, `IncidenceWeightedHypergraph.adjWeight_self`,
  `IncidenceWeightedHypergraph.adjWeight_of_ne`, `IncidenceWeightedHypergraph.adjWeight_symm`.
- **Hypergraph matrices and Gram factorizations**:
  `IncidenceWeightedHypergraph.magMatrix`, `IncidenceWeightedHypergraph.invSqrtMag`,
  `IncidenceWeightedHypergraph.invSqrtMag_of_pos`, `IncidenceWeightedHypergraph.invSqrtMag_nonneg`,
  `IncidenceWeightedHypergraph.mul_invSqrtMag_sq_of_pos`,
  `IncidenceWeightedHypergraph.weight_mul_invSqrtMag_eq_div`,
  `IncidenceWeightedHypergraph.invSqrtMagMatrix`, `IncidenceWeightedHypergraph.incMatrix`,
  `IncidenceWeightedHypergraph.adjMatrix`, `IncidenceWeightedHypergraph.adjMatrix_diag`,
  `IncidenceWeightedHypergraph.adjMatrix_apply_of_ne`,
  `IncidenceWeightedHypergraph.isSymm_adjMatrix`,
  `IncidenceWeightedHypergraph.isHermitian_adjMatrix`, `IncidenceWeightedHypergraph.normAdjMatrix`,
  `IncidenceWeightedHypergraph.normAdjMatrix_diag`,
  `IncidenceWeightedHypergraph.normAdjMatrix_apply_of_ne`,
  `IncidenceWeightedHypergraph.normAdjMatrix_eq_zero_iff_of_ne`,
  `IncidenceWeightedHypergraph.isSymm_normAdjMatrix`,
  `IncidenceWeightedHypergraph.isHermitian_normAdjMatrix`,
  `IncidenceWeightedHypergraph.kirchhoffLaplacian`,
  `IncidenceWeightedHypergraph.kirchhoffLaplacian_eq_incMatrix_mul_transpose`,
  `IncidenceWeightedHypergraph.isSymm_kirchhoffLaplacian`,
  `IncidenceWeightedHypergraph.isHermitian_kirchhoffLaplacian`,
  `IncidenceWeightedHypergraph.posSemidef_kirchhoffLaplacian`,
  `IncidenceWeightedHypergraph.normLaplacian`,
  `IncidenceWeightedHypergraph.normLaplacian_eq_mul_transpose`,
  `IncidenceWeightedHypergraph.isSymm_normLaplacian`,
  `IncidenceWeightedHypergraph.isHermitian_normLaplacian`,
  `IncidenceWeightedHypergraph.posSemidef_normLaplacian`,
  `IncidenceWeightedHypergraph.normLaplacian_diag`,
  `IncidenceWeightedHypergraph.normLaplacian_apply_of_ne`,
  `IncidenceWeightedHypergraph.normLaplacian_eq_one_sub_normAdjMatrix`.
- **Rayleigh–Ritz variational bounds, normalized Laplacian spectrum, and `Fin 3` witnesses**:
  `Matrix.rayleighQuotient_of_ne_zero`, `Matrix.IsHermitian.rayleighQuotient_le_eigenvalues₀_zero`,
  `Matrix.IsHermitian.eigenvalues₀_last_le_rayleighQuotient`,
  `Matrix.IsHermitian.isGreatest_rayleighQuotient`, `Matrix.IsHermitian.isLeast_rayleighQuotient`,
  `Matrix.IsHermitian.eigenvalues₀_zero_le_iff`,
  `IncidenceWeightedHypergraph.dotProduct_kirchhoffLaplacian_mulVec`,
  `IncidenceWeightedHypergraph.dotProduct_normLaplacian_mulVec`,
  `IncidenceWeightedHypergraph.rayleighQuotient_normLaplacian`,
  `IncidenceWeightedHypergraph.rayleighQuotient_normLaplacian_of_pos`,
  `IncidenceWeightedHypergraph.dotProduct_normLaplacian_mulVec_le_maxEdgeSize_mul`,
  `IncidenceWeightedHypergraph.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize`,
  `IncidenceWeightedHypergraph.singleEdgeThreeWitness`,
  `IncidenceWeightedHypergraph.nonuniformWeightedWitness`,
  `IncidenceWeightedHypergraph.isolatedVertexWitness`.

## References

* Luke Duttweiler, Sally W. Thurston, Anthony Almudevar, *Spectral Bayesian Network Theory*,
  arXiv:2210.07962 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Finset InnerProductSpace Matrix

/-! ### Incidence-Simple Hypergraphs -/

/-- An *incidence-simple hypergraph* `G = (V, E, ℐ)` on ambient vertex type `V` and hyperedge index
type `E`, specified by its binary vertex-hyperedge incidence relation `inc : V → E → Prop`. -/
@[ext]
structure IncidenceHypergraph (V E : Type*) where
  /-- Binary incidence predicate `(v, e) ∈ ℐ` relating vertices `v : V` and hyperedges `e : E`. -/
  inc : V → E → Prop

namespace IncidenceHypergraph

variable {V E : Type*}

/-- The set `E_G(v) = {e : E | G.inc v e}` of hyperedges incident to vertex `v`. -/
def incEdgeSet (G : IncidenceHypergraph V E) (v : V) : Set E :=
  {e | G.inc v e}

/-- Unfolding lemma for `IncidenceHypergraph.incEdgeSet`. -/
theorem incEdgeSet_def (G : IncidenceHypergraph V E) (v : V) :
    G.incEdgeSet v = {e | G.inc v e} := rfl

/-- Membership characterization for `IncidenceHypergraph.incEdgeSet`. -/
@[simp, grind =]
theorem mem_incEdgeSet_iff {G : IncidenceHypergraph V E} {v : V} {e : E} :
    e ∈ G.incEdgeSet v ↔ G.inc v e := Iff.rfl

/-- The set `V_G(e) = {v : V | G.inc v e}` of vertices incident to hyperedge `e`. -/
def edgeVertSet (G : IncidenceHypergraph V E) (e : E) : Set V :=
  {v | G.inc v e}

/-- Unfolding lemma for `IncidenceHypergraph.edgeVertSet`. -/
theorem edgeVertSet_def (G : IncidenceHypergraph V E) (e : E) :
    G.edgeVertSet e = {v | G.inc v e} := rfl

/-- Membership characterization for `IncidenceHypergraph.edgeVertSet`. -/
@[simp, grind =]
theorem mem_edgeVertSet_iff {G : IncidenceHypergraph V E} {e : E} {v : V} :
    v ∈ G.edgeVertSet e ↔ G.inc v e := Iff.rfl

/-- Combinatorial degree `deg(v) = |{e : E | G.inc v e}|` of vertex `v`, defined via `Set.ncard`
without decidability hypotheses (returning `0` if infinitely many hyperedges contain `v`). -/
def deg (G : IncidenceHypergraph V E) (v : V) : ℕ :=
  (G.incEdgeSet v).ncard

/-- Unfolding lemma for `IncidenceHypergraph.deg`. -/
theorem deg_def (G : IncidenceHypergraph V E) (v : V) :
    G.deg v = (G.incEdgeSet v).ncard := rfl

/-- Combinatorial size `size(e) = |{v : V | G.inc v e}|` of hyperedge `e`, defined via `Set.ncard`
without decidability hypotheses (returning `0` if `e` contains infinitely many vertices). -/
def edgeSize (G : IncidenceHypergraph V E) (e : E) : ℕ :=
  (G.edgeVertSet e).ncard

/-- Unfolding lemma for `IncidenceHypergraph.edgeSize`. -/
theorem edgeSize_def (G : IncidenceHypergraph V E) (e : E) :
    G.edgeSize e = (G.edgeVertSet e).ncard := rfl

/-- On a finite hyperedge type `E`, `G.deg v` equals the `Finset` cardinality of incident
hyperedges. -/
theorem deg_eq_card_filter [Fintype E] (G : IncidenceHypergraph V E) (v : V)
    [DecidablePred (G.inc v)] :
    G.deg v = #(Finset.univ.filter (G.inc v)) := by
  rw [deg_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext e
  simp

/-- On a finite vertex type `V`, `G.edgeSize e` equals the `Finset` cardinality of incident
vertices. -/
theorem edgeSize_eq_card_filter [Fintype V] (G : IncidenceHypergraph V E) (e : E)
    [DecidablePred (G.inc · e)] :
    G.edgeSize e = #(Finset.univ.filter (G.inc · e)) := by
  rw [edgeSize_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext v
  simp

/-- Maximum vertex degree `Δ = sup_{v : V} deg(v)` on a finite vertex type `V` (`0` if `V` is
empty). -/
def maxDeg [Fintype V] (G : IncidenceHypergraph V E) : ℕ :=
  Finset.univ.sup G.deg

/-- Unfolding lemma for `IncidenceHypergraph.maxDeg`. -/
theorem maxDeg_def [Fintype V] (G : IncidenceHypergraph V E) :
    G.maxDeg = Finset.univ.sup G.deg := rfl

/-- On an empty vertex type, `maxDeg` is `0`. -/
@[simp, grind =]
theorem maxDeg_of_isEmpty [Fintype V] [IsEmpty V] (G : IncidenceHypergraph V E) :
    G.maxDeg = 0 := by
  simp [maxDeg_def]

/-- Maximum hyperedge size `∇ = sup_{e : E} size(e)` on a finite hyperedge type `E` (`0` if `E` is
empty). -/
def maxEdgeSize [Fintype E] (G : IncidenceHypergraph V E) : ℕ :=
  Finset.univ.sup G.edgeSize

/-- Unfolding lemma for `IncidenceHypergraph.maxEdgeSize`. -/
theorem maxEdgeSize_def [Fintype E] (G : IncidenceHypergraph V E) :
    G.maxEdgeSize = Finset.univ.sup G.edgeSize := rfl

/-- On an empty hyperedge type, `maxEdgeSize` is `0`. -/
@[simp, grind =]
theorem maxEdgeSize_of_isEmpty [Fintype E] [IsEmpty E] (G : IncidenceHypergraph V E) :
    G.maxEdgeSize = 0 := by
  simp [maxEdgeSize_def]

/-- Every vertex degree is bounded above by `maxDeg`. -/
theorem deg_le_maxDeg [Fintype V] (G : IncidenceHypergraph V E) (v : V) :
    G.deg v ≤ G.maxDeg :=
  Finset.le_sup (f := G.deg) (Finset.mem_univ v)

/-- Every hyperedge size is bounded above by `maxEdgeSize`. -/
theorem edgeSize_le_maxEdgeSize [Fintype E] (G : IncidenceHypergraph V E) (e : E) :
    G.edgeSize e ≤ G.maxEdgeSize :=
  Finset.le_sup (f := G.edgeSize) (Finset.mem_univ e)

/-- On a nonempty finite vertex type `V`, `G.maxDeg` is the greatest element of
`Set.range G.deg`. -/
theorem isGreatest_maxDeg [Fintype V] [Nonempty V] (G : IncidenceHypergraph V E) :
    IsGreatest (Set.range G.deg) G.maxDeg := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty G.deg
  exact ⟨⟨v, hv.symm⟩, by rintro _ ⟨w, rfl⟩; exact G.deg_le_maxDeg w⟩

/-- On a nonempty finite hyperedge type `E`, `G.maxEdgeSize` is the greatest element of
`Set.range G.edgeSize`. -/
theorem isGreatest_maxEdgeSize [Fintype E] [Nonempty E] (G : IncidenceHypergraph V E) :
    IsGreatest (Set.range G.edgeSize) G.maxEdgeSize := by
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty G.edgeSize
  exact ⟨⟨e, he.symm⟩, by rintro _ ⟨f, rfl⟩; exact G.edgeSize_le_maxEdgeSize f⟩

/-- The primal $2$-section adjacency graph on `V`: distinct vertices `u ≠ v` are adjacent iff they
are jointly incident to at least one hyperedge `e : E`. -/
def adjGraph (G : IncidenceHypergraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, G.inc u e ∧ G.inc v e
  symm := ⟨fun _ _ ⟨hne, e, hu, hv⟩ ↦ ⟨hne.symm, e, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Unfolding lemma for `IncidenceHypergraph.adjGraph`. -/
theorem adjGraph_def (G : IncidenceHypergraph V E) :
    G.adjGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ e, G.inc u e ∧ G.inc v e
        symm := ⟨fun _ _ ⟨hne, e, hu, hv⟩ ↦ ⟨hne.symm, e, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization in the primal $2$-section `G.adjGraph`. -/
@[simp, grind =]
theorem adjGraph_adj {G : IncidenceHypergraph V E} {u v : V} :
    G.adjGraph.Adj u v ↔ u ≠ v ∧ ∃ e, G.inc u e ∧ G.inc v e := Iff.rfl

/-- Canonical realization of an `IncidenceHypergraph V E` on finite types `V` and `E` as an
edge-indexed `MultiHypergraph V E` with full vertex and hyperedge sets. -/
def toMultiHypergraph [Fintype V] [Fintype E] (G : IncidenceHypergraph V E) :
    MultiHypergraph V E where
  verts := Finset.univ
  edges := Finset.univ
  inc e := @Finset.filter V (G.inc · e) (Classical.decPred _) Finset.univ
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ he := False.elim (he (Finset.mem_univ _))

/-- Vertex set of `G.toMultiHypergraph`. -/
@[simp, grind =]
theorem toMultiHypergraph_verts [Fintype V] [Fintype E] (G : IncidenceHypergraph V E) :
    G.toMultiHypergraph.verts = Finset.univ := rfl

/-- Active hyperedge set of `G.toMultiHypergraph`. -/
@[simp, grind =]
theorem toMultiHypergraph_edges [Fintype V] [Fintype E] (G : IncidenceHypergraph V E) :
    G.toMultiHypergraph.edges = Finset.univ := rfl

/-- Membership in `G.toMultiHypergraph.inc e` coincides with `G.inc v e`. -/
@[simp, grind =]
theorem mem_toMultiHypergraph_inc_iff [Fintype V] [Fintype E]
    {G : IncidenceHypergraph V E} {e : E} {v : V} :
    v ∈ G.toMultiHypergraph.inc e ↔ G.inc v e := by
  simp [toMultiHypergraph]

/-- Vertex degree in `G.toMultiHypergraph` agrees with `G.deg`. -/
@[simp, grind =]
theorem toMultiHypergraph_degree_eq_deg [Fintype V] [Fintype E]
    (G : IncidenceHypergraph V E) (v : V) :
    G.toMultiHypergraph.degree v = G.deg v := by
  classical
  rw [G.deg_eq_card_filter v, MultiHypergraph.degree_def]
  congr 1
  ext e
  simp

/-- Hyperedge vertex-cardinality in `G.toMultiHypergraph` agrees with `G.edgeSize`. -/
@[simp, grind =]
theorem card_toMultiHypergraph_inc_eq_edgeSize [Fintype V] [Fintype E]
    (G : IncidenceHypergraph V E) (e : E) :
    #(G.toMultiHypergraph.inc e) = G.edgeSize e := by
  classical
  rw [G.edgeSize_eq_card_filter e]
  simp [toMultiHypergraph]

/-- Double-counting handshaking identity for finite incidence-simple hypergraphs:
`∑ v, deg(v) = ∑ e, size(e)`. -/
theorem sum_deg_eq_sum_edgeSize [Fintype V] [Fintype E] (G : IncidenceHypergraph V E) :
    ∑ v : V, G.deg v = ∑ e : E, G.edgeSize e := by
  simpa using G.toMultiHypergraph.sum_degree_eq_sum_card_inc

end IncidenceHypergraph

/-! ### Incidence-Weighted Hypergraphs, Magnitudes, Effects, and Adjacency Weights -/

/-- An *incidence-weighted hypergraph* `G = (V, E, ℐ, ω)` consists of an incidence-simple
hypergraph `(V, E, ℐ)` equipped with a real incidence weight function `weight : V → E → ℝ` whose
nonzero support coincides with `ℐ`. -/
structure IncidenceWeightedHypergraph (V E : Type*) extends IncidenceHypergraph V E where
  /-- Real incidence weight `ω(v, e)` assigned to vertex `v` and hyperedge `e`. -/
  weight : V → E → ℝ
  /-- An incidence weight `ω(v, e)` is nonzero if and only if `(v, e)` is incident. -/
  weight_ne_zero_iff : ∀ v e, weight v e ≠ 0 ↔ inc v e

namespace IncidenceWeightedHypergraph

section Basic

variable {V E : Type*}

/-- Two incidence-weighted hypergraphs coincide iff their weight functions agree pointwise; equality
of the underlying incidence relations follows automatically from `weight_ne_zero_iff`. -/
@[ext]
theorem ext {G₁ G₂ : IncidenceWeightedHypergraph V E}
    (h : ∀ v e, G₁.weight v e = G₂.weight v e) : G₁ = G₂ := by
  rcases G₁ with ⟨⟨inc₁⟩, w₁, hw₁⟩
  rcases G₂ with ⟨⟨inc₂⟩, w₂, hw₂⟩
  have hw : w₁ = w₂ := funext fun v ↦ funext (h v)
  subst hw
  congr
  ext v e
  exact (hw₁ v e).symm.trans (hw₂ v e)

/-- Canonical constructor building an `IncidenceWeightedHypergraph V E` from an arbitrary weight
function `ω : V → E → ℝ`, with incidence relation `ω v e ≠ 0`. -/
def ofWeight (ω : V → E → ℝ) : IncidenceWeightedHypergraph V E where
  inc v e := ω v e ≠ 0
  weight := ω
  weight_ne_zero_iff _ _ := Iff.rfl

/-- Unfolding lemma for `IncidenceWeightedHypergraph.ofWeight`. -/
theorem ofWeight_def (ω : V → E → ℝ) :
    ofWeight ω =
      { inc := fun v e ↦ ω v e ≠ 0
        weight := ω
        weight_ne_zero_iff := fun _ _ ↦ Iff.rfl } := rfl

/-- Weight projection of `IncidenceWeightedHypergraph.ofWeight`. -/
@[simp, grind =]
theorem ofWeight_weight (ω : V → E → ℝ) : (ofWeight ω).weight = ω := rfl

/-- Incidence relation of `IncidenceWeightedHypergraph.ofWeight`. -/
@[simp, grind =]
theorem ofWeight_inc (ω : V → E → ℝ) (v : V) (e : E) :
    (ofWeight ω).inc v e ↔ ω v e ≠ 0 := Iff.rfl

/-- Reconstructing an incidence-weighted hypergraph from its own weight function is the identity. -/
@[simp, grind =]
theorem ofWeight_weight_self (G : IncidenceWeightedHypergraph V E) :
    ofWeight G.weight = G := by
  ext v e
  rfl

/-- An incidence weight `G.weight v e` vanishes iff `v` and `e` are not incident. -/
@[simp, grind =]
theorem weight_eq_zero_iff (G : IncidenceWeightedHypergraph V E) (v : V) (e : E) :
    G.weight v e = 0 ↔ ¬ G.inc v e :=
  (not_iff_comm.mp (G.weight_ne_zero_iff v e)).symm

/-- Non-incident pairs carry zero incidence weight. -/
theorem weight_eq_zero_of_not_inc {G : IncidenceWeightedHypergraph V E} {v : V} {e : E}
    (h : ¬ G.inc v e) : G.weight v e = 0 :=
  (G.weight_eq_zero_iff v e).mpr h

/-- Magnitude `mag(v) = ∑ e, ω(v, e)^2` of vertex `v` over a finite hyperedge type `E`. -/
def mag [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) : ℝ :=
  ∑ e, G.weight v e ^ 2

/-- Unfolding lemma for `IncidenceWeightedHypergraph.mag`. -/
theorem mag_def [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.mag v = ∑ e, G.weight v e ^ 2 := rfl

/-- Effect `eff(e) = ∑ v, ω(v, e)^2` of hyperedge `e` over a finite vertex type `V`. -/
def eff [Fintype V] (G : IncidenceWeightedHypergraph V E) (e : E) : ℝ :=
  ∑ v, G.weight v e ^ 2

/-- Unfolding lemma for `IncidenceWeightedHypergraph.eff`. -/
theorem eff_def [Fintype V] (G : IncidenceWeightedHypergraph V E) (e : E) :
    G.eff e = ∑ v, G.weight v e ^ 2 := rfl

/-- Weighted handshaking identity: the sum of vertex magnitudes equals the sum of hyperedge
effects. -/
theorem sum_mag_eq_sum_eff [Fintype V] [Fintype E] (G : IncidenceWeightedHypergraph V E) :
    ∑ v, G.mag v = ∑ e, G.eff e :=
  Finset.sum_comm

/-- Vertex magnitudes are nonnegative. -/
theorem mag_nonneg [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) :
    0 ≤ G.mag v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Hyperedge effects are nonnegative. -/
theorem eff_nonneg [Fintype V] (G : IncidenceWeightedHypergraph V E) (e : E) :
    0 ≤ G.eff e :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vertex magnitude vanishes iff `v` is incident to no hyperedge. -/
theorem mag_eq_zero_iff [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.mag v = 0 ↔ ∀ e, ¬ G.inc v e := by
  rw [mag_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Vertex magnitude is strictly positive iff `v` is incident to at least one hyperedge. -/
theorem mag_pos_iff [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) :
    0 < G.mag v ↔ ∃ e, G.inc v e := by
  rw [lt_iff_le_and_ne, and_iff_right (G.mag_nonneg v), ne_comm, ne_eq, G.mag_eq_zero_iff v]
  push Not
  rfl

/-- Hyperedge effect vanishes iff `e` is incident to no vertex. -/
theorem eff_eq_zero_iff [Fintype V] (G : IncidenceWeightedHypergraph V E) (e : E) :
    G.eff e = 0 ↔ ∀ v, ¬ G.inc v e := by
  rw [eff_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Hyperedge effect is strictly positive iff `e` is incident to at least one vertex. -/
theorem eff_pos_iff [Fintype V] (G : IncidenceWeightedHypergraph V E) (e : E) :
    0 < G.eff e ↔ ∃ v, G.inc v e := by
  rw [lt_iff_le_and_ne, and_iff_right (G.eff_nonneg e), ne_comm, ne_eq, G.eff_eq_zero_iff e]
  push Not
  rfl

/-- If `G.mag v = 0`, every incidence weight at `v` vanishes. -/
theorem weight_eq_zero_of_mag_eq_zero [Fintype E] {G : IncidenceWeightedHypergraph V E} {v : V}
    (h : G.mag v = 0) (e : E) : G.weight v e = 0 :=
  G.weight_eq_zero_of_not_inc ((G.mag_eq_zero_iff v).mp h e)

/-- Unit-signed specialization for vertex magnitude: if every hyperedge incident to `v` carries
unit squared weight `ω(v, e)^2 = 1`, then `mag(v) = deg(v)`. -/
theorem mag_eq_deg_of_sq_eq_one [Fintype E] {G : IncidenceWeightedHypergraph V E} {v : V}
    (h : ∀ e, G.inc v e → G.weight v e ^ 2 = 1) :
    G.mag v = G.deg v := by
  classical
  rw [mag_def, G.deg_eq_card_filter v, ← Finset.sum_filter_add_sum_filter_not Finset.univ (G.inc v)]
  have h1 : ∑ e ∈ Finset.univ.filter (G.inc v), G.weight v e ^ 2 =
      #(Finset.univ.filter (G.inc v)) := by
    calc ∑ e ∈ Finset.univ.filter (G.inc v), G.weight v e ^ 2
        = ∑ _e ∈ Finset.univ.filter (G.inc v), (1 : ℝ) :=
          Finset.sum_congr rfl fun e he ↦ h e (Finset.mem_filter.mp he).2
      _ = #(Finset.univ.filter (G.inc v)) := by simp
  have h0 : ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ G.inc v e), G.weight v e ^ 2 = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      rw [G.weight_eq_zero_of_not_inc (Finset.mem_filter.mp he).2, zero_pow two_ne_zero]
  rw [h1, h0, add_zero]

/-- Unit-signed specialization for hyperedge effect: if every vertex incident to `e` carries unit
squared weight `ω(v, e)^2 = 1`, then `eff(e) = size(e)`. -/
theorem eff_eq_edgeSize_of_sq_eq_one [Fintype V] {G : IncidenceWeightedHypergraph V E} {e : E}
    (h : ∀ v, G.inc v e → G.weight v e ^ 2 = 1) :
    G.eff e = G.edgeSize e := by
  classical
  rw [eff_def, G.edgeSize_eq_card_filter e,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (G.inc · e)]
  have h1 : ∑ v ∈ Finset.univ.filter (G.inc · e), G.weight v e ^ 2 =
      #(Finset.univ.filter (G.inc · e)) := by
    calc ∑ v ∈ Finset.univ.filter (G.inc · e), G.weight v e ^ 2
        = ∑ _v ∈ Finset.univ.filter (G.inc · e), (1 : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ h v (Finset.mem_filter.mp hv).2
      _ = #(Finset.univ.filter (G.inc · e)) := by simp
  have h0 : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ G.inc v e), G.weight v e ^ 2 = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [G.weight_eq_zero_of_not_inc (Finset.mem_filter.mp hv).2, zero_pow two_ne_zero]
  rw [h1, h0, add_zero]

/-- Oriented hypergraph specialization: if all weights lie in `{-1, 0, 1}`, then
`mag(v) = deg(v)`. -/
theorem mag_eq_deg_of_mem_unitSigned [Fintype E] {G : IncidenceWeightedHypergraph V E}
    (h : ∀ v e, G.weight v e ∈ ({-1, 0, 1} : Set ℝ)) (v : V) :
    G.mag v = G.deg v := by
  refine G.mag_eq_deg_of_sq_eq_one fun e he ↦ ?_
  have hwne : G.weight v e ≠ 0 := (G.weight_ne_zero_iff v e).mpr he
  rcases h v e with hw | hzero | hw
  · rw [hw]; norm_num
  · exact False.elim (hwne hzero)
  · rw [hw]; norm_num

/-- Oriented hypergraph specialization: if all weights lie in `{-1, 0, 1}`, then
`eff(e) = size(e)`. -/
theorem eff_eq_edgeSize_of_mem_unitSigned [Fintype V] {G : IncidenceWeightedHypergraph V E}
    (h : ∀ v e, G.weight v e ∈ ({-1, 0, 1} : Set ℝ)) (e : E) :
    G.eff e = G.edgeSize e := by
  refine G.eff_eq_edgeSize_of_sq_eq_one fun v hv ↦ ?_
  have hwne : G.weight v e ≠ 0 := (G.weight_ne_zero_iff v e).mpr hv
  rcases h v e with hw | hzero | hw
  · rw [hw]; norm_num
  · exact False.elim (hwne hzero)
  · rw [hw]; norm_num

/-- Pairwise hyperedge adjacency weight `ζ_e(u, v)`, equal to `0` on the diagonal `u = v` and
`-ω(u, e) ω(v, e)` for distinct vertices `u ≠ v`. -/
def adjWeight [DecidableEq V] (G : IncidenceWeightedHypergraph V E) (e : E) (u v : V) : ℝ :=
  if u = v then 0 else -G.weight u e * G.weight v e

/-- Unfolding lemma for `IncidenceWeightedHypergraph.adjWeight`. -/
theorem adjWeight_def [DecidableEq V] (G : IncidenceWeightedHypergraph V E) (e : E) (u v : V) :
    G.adjWeight e u v = if u = v then 0 else -G.weight u e * G.weight v e := rfl

/-- The pairwise hyperedge adjacency weight vanishes on the diagonal (`u = v`). -/
@[simp, grind =]
theorem adjWeight_self [DecidableEq V] (G : IncidenceWeightedHypergraph V E) (e : E) (u : V) :
    G.adjWeight e u u = 0 := by
  simp [adjWeight]

/-- Off-diagonal evaluation of `IncidenceWeightedHypergraph.adjWeight`. -/
@[simp, grind =]
theorem adjWeight_of_ne [DecidableEq V] (G : IncidenceWeightedHypergraph V E) (e : E) {u v : V}
    (h : u ≠ v) :
    G.adjWeight e u v = -G.weight u e * G.weight v e := by
  simp [adjWeight, h]

/-- Symmetry of the pairwise hyperedge adjacency weight `ζ_e(u, v) = ζ_e(v, u)`. -/
theorem adjWeight_symm [DecidableEq V] (G : IncidenceWeightedHypergraph V E) (e : E) (u v : V) :
    G.adjWeight e u v = G.adjWeight e v u := by
  by_cases h : u = v
  · subst h; rfl
  · rw [G.adjWeight_of_ne e h, G.adjWeight_of_ne e (Ne.symm h)]
    ring

end Basic

/-! ### Associated Hypergraph Matrices and Gram Factorizations -/

section Matrices

variable {V E : Type*}

/-- The incidence matrix `H(G) ∈ ℝ^{V × E}` with entries `H(G)_{v, e} = ω(v, e)`. -/
def incMatrix (G : IncidenceWeightedHypergraph V E) : Matrix V E ℝ :=
  Matrix.of G.weight

/-- Unfolding lemma for `IncidenceWeightedHypergraph.incMatrix`. -/
theorem incMatrix_def (G : IncidenceWeightedHypergraph V E) :
    G.incMatrix = Matrix.of G.weight := rfl

/-- Entrywise evaluation of `IncidenceWeightedHypergraph.incMatrix`. -/
@[simp, grind =]
theorem incMatrix_apply (G : IncidenceWeightedHypergraph V E) (v : V) (e : E) :
    G.incMatrix v e = G.weight v e := rfl

/-- Moore–Penrose inverse square-root vertex magnitude `mag(v)^{-1/2} · 1_{mag(v) > 0}`, explicitly
guarded to `0` when `mag(v) = 0`. -/
def invSqrtMag [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) : ℝ :=
  if G.mag v = 0 then 0 else (Real.sqrt (G.mag v))⁻¹

/-- Unfolding lemma for `IncidenceWeightedHypergraph.invSqrtMag`. -/
theorem invSqrtMag_def [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.invSqrtMag v = if G.mag v = 0 then 0 else (Real.sqrt (G.mag v))⁻¹ := rfl

/-- At an isolated vertex (`mag(v) = 0`), `invSqrtMag` evaluates to `0`. -/
theorem invSqrtMag_of_mag_eq_zero [Fintype E] {G : IncidenceWeightedHypergraph V E} {v : V}
    (h : G.mag v = 0) : G.invSqrtMag v = 0 := by
  simp [invSqrtMag_def, h]

/-- When `mag(v) > 0`, `invSqrtMag v` equals `(Real.sqrt (G.mag v))⁻¹`. -/
theorem invSqrtMag_of_pos [Fintype E] {G : IncidenceWeightedHypergraph V E} {v : V}
    (h : 0 < G.mag v) : G.invSqrtMag v = (Real.sqrt (G.mag v))⁻¹ := by
  simp [invSqrtMag_def, h.ne']

/-- `invSqrtMag v` is nonnegative for every vertex `v`. -/
theorem invSqrtMag_nonneg [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) :
    0 ≤ G.invSqrtMag v := by
  rw [invSqrtMag_def]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- When `mag(v) > 0`, `mag(v) * invSqrtMag(v)^2 = 1`. -/
theorem mul_invSqrtMag_sq_of_pos [Fintype E] {G : IncidenceWeightedHypergraph V E} {v : V}
    (h : 0 < G.mag v) :
    G.mag v * G.invSqrtMag v ^ 2 = 1 := by
  rw [G.invSqrtMag_of_pos h, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']

/-- Unconditional bound `mag(v) * invSqrtMag(v)^2 ≤ 1`, equal to `1` if `mag(v) > 0` and `0` if
`mag(v) = 0`. -/
theorem mul_invSqrtMag_sq_le_one [Fintype E] (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.mag v * G.invSqrtMag v ^ 2 ≤ 1 := by
  rcases (G.mag_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact zero_le_one
  · exact (G.mul_invSqrtMag_sq_of_pos hpos).le

/-- Unconditional rescaling identity `ω(v, e) * invSqrtMag(v) = ω(v, e) / √(mag(v))` (when
`mag(v) = 0`, `ω(v, e)` also vanishes so both sides are `0`). -/
theorem weight_mul_invSqrtMag_eq_div [Fintype E] (G : IncidenceWeightedHypergraph V E)
    (v : V) (e : E) :
    G.weight v e * G.invSqrtMag v = G.weight v e / Real.sqrt (G.mag v) := by
  rcases (G.mag_nonneg v).eq_or_lt with h0 | hpos
  · rw [G.weight_eq_zero_of_mag_eq_zero h0.symm e, zero_mul, zero_div]
  · rw [G.invSqrtMag_of_pos hpos, div_eq_mul_inv]

/-- Diagonal vertex-magnitude matrix `M(G) = diag(mag)`. -/
def magMatrix [DecidableEq V] [Fintype E] (G : IncidenceWeightedHypergraph V E) : Matrix V V ℝ :=
  Matrix.diagonal G.mag

/-- Unfolding lemma for `IncidenceWeightedHypergraph.magMatrix`. -/
theorem magMatrix_def [DecidableEq V] [Fintype E] (G : IncidenceWeightedHypergraph V E) :
    G.magMatrix = Matrix.diagonal G.mag := rfl

/-- Diagonal entry of `magMatrix`. -/
@[simp, grind =]
theorem magMatrix_apply_self [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.magMatrix v v = G.mag v :=
  Matrix.diagonal_apply_eq G.mag v

/-- Symmetry of `magMatrix`. -/
theorem isSymm_magMatrix [DecidableEq V] [Fintype E] (G : IncidenceWeightedHypergraph V E) :
    G.magMatrix.IsSymm :=
  Matrix.isSymm_diagonal G.mag

/-- Moore–Penrose inverse square-root magnitude matrix `M^{-1/2}(G) = diag(invSqrtMag)`. -/
def invSqrtMagMatrix [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) : Matrix V V ℝ :=
  Matrix.diagonal G.invSqrtMag

/-- Unfolding lemma for `IncidenceWeightedHypergraph.invSqrtMagMatrix`. -/
theorem invSqrtMagMatrix_def [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.invSqrtMagMatrix = Matrix.diagonal G.invSqrtMag := rfl

/-- Diagonal entry of `invSqrtMagMatrix`. -/
@[simp, grind =]
theorem invSqrtMagMatrix_apply_self [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.invSqrtMagMatrix v v = G.invSqrtMag v :=
  Matrix.diagonal_apply_eq G.invSqrtMag v

/-- Symmetry of `invSqrtMagMatrix`. -/
theorem isSymm_invSqrtMagMatrix [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.invSqrtMagMatrix.IsSymm :=
  Matrix.isSymm_diagonal G.invSqrtMag

/-- Adjacency matrix `A(G) ∈ ℝ^{V × V}` with entries `A(G)_{u, v} = ∑ e, ζ_e(u, v)`. -/
def adjMatrix [DecidableEq V] [Fintype E] (G : IncidenceWeightedHypergraph V E) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ e, G.adjWeight e u v

/-- Unfolding lemma for `IncidenceWeightedHypergraph.adjMatrix`. -/
theorem adjMatrix_def [DecidableEq V] [Fintype E] (G : IncidenceWeightedHypergraph V E) :
    G.adjMatrix = Matrix.of fun u v ↦ ∑ e, G.adjWeight e u v := rfl

/-- The diagonal entries of `adjMatrix` vanish (`A(G)_{v, v} = 0`). -/
@[simp, grind =]
theorem adjMatrix_diag [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.adjMatrix v v = 0 := by
  simp [adjMatrix]

/-- Off-diagonal entry of `adjMatrix`: for `u ≠ v`, `A(G)_{u, v} = -∑ e, ω(u, e) ω(v, e)`. -/
theorem adjMatrix_apply_of_ne [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) {u v : V} (h : u ≠ v) :
    G.adjMatrix u v = -∑ e, G.weight u e * G.weight v e := by
  simp [adjMatrix, G.adjWeight_of_ne _ h, neg_mul, Finset.sum_neg_distrib]

/-- Symmetry of `adjMatrix`. -/
theorem isSymm_adjMatrix [DecidableEq V] [Fintype E] (G : IncidenceWeightedHypergraph V E) :
    G.adjMatrix.IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, adjMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun e _ ↦ G.adjWeight_symm e v u

/-- Hermiticity of `adjMatrix` over `ℝ`. -/
theorem isHermitian_adjMatrix [DecidableEq V] [Fintype E] (G : IncidenceWeightedHypergraph V E) :
    G.adjMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

/-- Normalized adjacency matrix `C(G) = M^{-1/2}(G) A(G) M^{-1/2}(G)`. -/
def normAdjMatrix [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) : Matrix V V ℝ :=
  G.invSqrtMagMatrix * G.adjMatrix * G.invSqrtMagMatrix

/-- Unfolding lemma for `IncidenceWeightedHypergraph.normAdjMatrix`. -/
theorem normAdjMatrix_def [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normAdjMatrix = G.invSqrtMagMatrix * G.adjMatrix * G.invSqrtMagMatrix := rfl

/-- Entrywise scaling formula for `normAdjMatrix`. -/
theorem normAdjMatrix_apply [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (u v : V) :
    G.normAdjMatrix u v = G.invSqrtMag u * G.adjMatrix u v * G.invSqrtMag v := by
  rw [normAdjMatrix_def, invSqrtMagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The diagonal entries of `normAdjMatrix` vanish (`C(G)_{v, v} = 0`). -/
@[simp, grind =]
theorem normAdjMatrix_diag [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.normAdjMatrix v v = 0 := by
  rw [G.normAdjMatrix_apply v v, G.adjMatrix_diag v, mul_zero, zero_mul]

/-- Off-diagonal entry of `normAdjMatrix`: for `u ≠ v`,
`C(G)_{u, v} = -(∑ e, ω(u, e) ω(v, e)) * invSqrtMag(u) * invSqrtMag(v)`. -/
theorem normAdjMatrix_apply_of_ne [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) {u v : V} (h : u ≠ v) :
    G.normAdjMatrix u v =
      -(∑ e, G.weight u e * G.weight v e) * G.invSqrtMag u * G.invSqrtMag v := by
  rw [G.normAdjMatrix_apply u v, G.adjMatrix_apply_of_ne h]
  ring

/-- For distinct vertices `u ≠ v`, `C(G)_{u, v} = 0` iff `∑ e, ω(u, e) ω(v, e) = 0`. -/
theorem normAdjMatrix_eq_zero_iff_of_ne [Fintype V] [DecidableEq V] [Fintype E]
    {G : IncidenceWeightedHypergraph V E} {u v : V} (h : u ≠ v) :
    G.normAdjMatrix u v = 0 ↔ ∑ e, G.weight u e * G.weight v e = 0 := by
  rw [G.normAdjMatrix_apply_of_ne h]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rcases (G.mag_nonneg u).eq_or_lt with hu0 | hupos
  · exact Finset.sum_eq_zero fun e _ ↦ by
      rw [G.weight_eq_zero_of_mag_eq_zero hu0.symm e, zero_mul]
  · rcases (G.mag_nonneg v).eq_or_lt with hv0 | hvpos
    · exact Finset.sum_eq_zero fun e _ ↦ by
        rw [G.weight_eq_zero_of_mag_eq_zero hv0.symm e, mul_zero]
    · have hu_ne : G.invSqrtMag u ≠ 0 := by
        rw [G.invSqrtMag_of_pos hupos]
        exact inv_ne_zero (Real.sqrt_pos.mpr hupos).ne'
      have hv_ne : G.invSqrtMag v ≠ 0 := by
        rw [G.invSqrtMag_of_pos hvpos]
        exact inv_ne_zero (Real.sqrt_pos.mpr hvpos).ne'
      have hmul : -(∑ e, G.weight u e * G.weight v e) * G.invSqrtMag u = 0 :=
        (mul_eq_zero.mp h0).resolve_right hv_ne
      exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hu_ne)

/-- Symmetry of `normAdjMatrix`. -/
theorem isSymm_normAdjMatrix [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normAdjMatrix.IsSymm := by
  rw [Matrix.IsSymm, normAdjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    G.isSymm_invSqrtMagMatrix.eq, G.isSymm_adjMatrix.eq, Matrix.mul_assoc]

/-- Hermiticity of `normAdjMatrix` over `ℝ`. -/
theorem isHermitian_normAdjMatrix [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normAdjMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_normAdjMatrix

/-- Kirchhoff Laplacian matrix `K(G) = M(G) - A(G)`. -/
def kirchhoffLaplacian [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) : Matrix V V ℝ :=
  G.magMatrix - G.adjMatrix

/-- Unfolding lemma for `IncidenceWeightedHypergraph.kirchhoffLaplacian`. -/
theorem kirchhoffLaplacian_def [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.kirchhoffLaplacian = G.magMatrix - G.adjMatrix := rfl

/-- Diagonal entries of `kirchhoffLaplacian` equal the vertex magnitudes `mag(v)`. -/
@[simp, grind =]
theorem kirchhoffLaplacian_diag [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.kirchhoffLaplacian v v = G.mag v := by
  simp [kirchhoffLaplacian_def]

/-- Entrywise Gram formula for `kirchhoffLaplacian`: `K(G)_{u, v} = ∑ e, ω(u, e) ω(v, e)`. -/
theorem kirchhoffLaplacian_apply [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (u v : V) :
    G.kirchhoffLaplacian u v = ∑ e, G.weight u e * G.weight v e := by
  by_cases h : u = v
  · subst h
    simp [mag_def, sq]
  · simp [kirchhoffLaplacian_def, magMatrix_def, Matrix.diagonal_apply_ne _ h,
      G.adjMatrix_apply_of_ne h]

/-- Outer-product Gram factorization of the Kirchhoff Laplacian: `K(G) = H(G) H(G)ᵀ`. -/
theorem kirchhoffLaplacian_eq_incMatrix_mul_transpose [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.kirchhoffLaplacian = G.incMatrix * G.incMatrixᵀ := by
  ext u v
  rw [G.kirchhoffLaplacian_apply u v, Matrix.mul_apply]
  simp

/-- Symmetry of `kirchhoffLaplacian`. -/
theorem isSymm_kirchhoffLaplacian [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.kirchhoffLaplacian.IsSymm := by
  rw [Matrix.IsSymm, G.kirchhoffLaplacian_eq_incMatrix_mul_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Hermiticity of `kirchhoffLaplacian` over `ℝ`. -/
theorem isHermitian_kirchhoffLaplacian [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.kirchhoffLaplacian.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_kirchhoffLaplacian

/-- Positive semidefiniteness of `kirchhoffLaplacian`. -/
theorem posSemidef_kirchhoffLaplacian [Finite V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.kirchhoffLaplacian.PosSemidef := by
  rw [G.kirchhoffLaplacian_eq_incMatrix_mul_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose G.incMatrix

/-- Normalized Laplacian matrix `L(G) = M^{-1/2}(G) K(G) M^{-1/2}(G)`. -/
def normLaplacian [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) : Matrix V V ℝ :=
  G.invSqrtMagMatrix * G.kirchhoffLaplacian * G.invSqrtMagMatrix

/-- Unfolding lemma for `IncidenceWeightedHypergraph.normLaplacian`. -/
theorem normLaplacian_def [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normLaplacian = G.invSqrtMagMatrix * G.kirchhoffLaplacian * G.invSqrtMagMatrix := rfl

/-- Outer-product Gram factorization of the normalized Laplacian:
`L(G) = (M^{-1/2}(G) H(G)) (M^{-1/2}(G) H(G))ᵀ`. -/
theorem normLaplacian_eq_mul_transpose [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normLaplacian =
      (G.invSqrtMagMatrix * G.incMatrix) * (G.invSqrtMagMatrix * G.incMatrix)ᵀ := by
  rw [normLaplacian_def, G.kirchhoffLaplacian_eq_incMatrix_mul_transpose, Matrix.transpose_mul,
    G.isSymm_invSqrtMagMatrix.eq]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `normLaplacian`. -/
theorem isSymm_normLaplacian [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normLaplacian.IsSymm := by
  rw [Matrix.IsSymm, G.normLaplacian_eq_mul_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Hermiticity of `normLaplacian` over `ℝ`. -/
theorem isHermitian_normLaplacian [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normLaplacian.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_normLaplacian

/-- Positive semidefiniteness of `normLaplacian`. -/
theorem posSemidef_normLaplacian [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) :
    G.normLaplacian.PosSemidef := by
  rw [normLaplacian_def, invSqrtMagMatrix_def]
  exact G.posSemidef_kirchhoffLaplacian.diagonal_mul_mul_diagonal G.invSqrtMag

/-- Diagonal characterization of `normLaplacian`: `L(G)_{v, v} = 1` if `mag(v) > 0` and `0` if
`mag(v) = 0`. -/
theorem normLaplacian_diag [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) (v : V) :
    G.normLaplacian v v = if 0 < G.mag v then 1 else 0 := by
  rw [normLaplacian_def, invSqrtMagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    G.kirchhoffLaplacian_diag v]
  split_ifs with hpos
  · calc G.invSqrtMag v * G.mag v * G.invSqrtMag v
        = G.mag v * G.invSqrtMag v ^ 2 := by ring
      _ = 1 := G.mul_invSqrtMag_sq_of_pos hpos
  · have h0 : G.mag v = 0 := le_antisymm (not_lt.mp hpos) (G.mag_nonneg v)
    rw [h0, mul_zero, zero_mul]

/-- Off-diagonal entries of `normLaplacian` negate those of `normAdjMatrix`. -/
theorem normLaplacian_apply_of_ne [Fintype V] [DecidableEq V] [Fintype E]
    (G : IncidenceWeightedHypergraph V E) {u v : V} (h : u ≠ v) :
    G.normLaplacian u v = -G.normAdjMatrix u v := by
  rw [normLaplacian_def, kirchhoffLaplacian_def, invSqrtMagMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.sub_apply, magMatrix_def, Matrix.diagonal_apply_ne _ h, zero_sub,
    G.normAdjMatrix_apply u v]
  ring

/-- When every vertex has strictly positive magnitude (`∀ v, 0 < G.mag v`), the normalized
Laplacian satisfies `L(G) = 1 - C(G)`. -/
theorem normLaplacian_eq_one_sub_normAdjMatrix [Fintype V] [DecidableEq V] [Fintype E]
    {G : IncidenceWeightedHypergraph V E} (hpos : ∀ v, 0 < G.mag v) :
    G.normLaplacian = 1 - G.normAdjMatrix := by
  ext u v
  by_cases h : u = v
  · subst h
    simp [G.normLaplacian_diag u, hpos u]
  · rw [G.normLaplacian_apply_of_ne h, Matrix.sub_apply, Matrix.one_apply_ne h, zero_sub]

end Matrices

end IncidenceWeightedHypergraph

/-! ### Courant–Fischer / Rayleigh–Ritz Extremal Characterizations on Real Symmetric Matrices -/

namespace Matrix

section RayleighQuotientAPI

variable {ι : Type*} [Fintype ι]

/-- For a nonzero vector `x : ι → ℝ`, `B.rayleighQuotient x` equals
`dotProduct x (B *ᵥ x) / dotProduct x x`. -/
theorem rayleighQuotient_of_ne_zero {B : Matrix ι ι ℝ} {x : ι → ℝ} (hx : x ≠ 0) :
    B.rayleighQuotient x = dotProduct x (B *ᵥ x) / dotProduct x x := by
  have hpos : 0 < dotProduct x x := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) fun h ↦
      hx (funext fun i ↦ mul_self_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h.symm i
      (Finset.mem_univ i)
  exact le_antisymm
    ((rayleighQuotient_le_iff hx).mpr (le_of_eq (div_mul_cancel₀ _ hpos.ne').symm))
    ((le_rayleighQuotient_iff hx).mpr (le_of_eq (div_mul_cancel₀ _ hpos.ne')))

section Extremal

variable [DecidableEq ι] [Nonempty ι]

/-- Every Rayleigh quotient of a real symmetric matrix at a nonzero vector is bounded above by its
largest eigenvalue `hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem IsHermitian.rayleighQuotient_le_eigenvalues₀_zero {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) {x : ι → ℝ} (hx : x ≠ 0) :
    B.rayleighQuotient x ≤ hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let xe : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hxe : xe ≠ 0 := fun h0 ↦ hx (by simpa only [xe, WithLp.toLp_eq_zero] using h0)
  have hnorm_pos : 0 < ‖xe‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxe)
  have hray : B.rayleighQuotient x = RCLike.re ⟪B.toEuclideanLin xe, xe⟫_ℝ / ‖xe‖ ^ 2 :=
    B.rayleighQuotient_eq_re_inner_div_sq_norm xe
  rw [hray, RCLike.re_to_real, real_inner_comm, div_le_iff₀ hnorm_pos]
  exact hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq xe

/-- Every Rayleigh quotient of a real symmetric matrix at a nonzero vector is bounded below by its
smallest eigenvalue `hB.eigenvalues₀ ⟨Fintype.card ι - 1, ...⟩`. -/
theorem IsHermitian.eigenvalues₀_last_le_rayleighQuotient {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) {x : ι → ℝ} (hx : x ≠ 0) :
    hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      B.rayleighQuotient x := by
  let xe : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hxe : xe ≠ 0 := fun h0 ↦ hx (by simpa only [xe, WithLp.toLp_eq_zero] using h0)
  have hnorm_pos : 0 < ‖xe‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxe)
  have hray : B.rayleighQuotient x = RCLike.re ⟪B.toEuclideanLin xe, xe⟫_ℝ / ‖xe‖ ^ 2 :=
    B.rayleighQuotient_eq_re_inner_div_sq_norm xe
  rw [hray, RCLike.re_to_real, real_inner_comm, le_div_iff₀ hnorm_pos]
  exact hB.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin xe

/-- **Rayleigh–Ritz maximum theorem**: on a nonempty finite index type `ι`, the largest eigenvalue
`hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩` of a real symmetric matrix `B` is the greatest element of
the Rayleigh quotient image `B.rayleighQuotient '' {x : ι → ℝ | x ≠ 0}`. -/
theorem IsHermitian.isGreatest_rayleighQuotient {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    IsGreatest (B.rayleighQuotient '' {x : ι → ℝ | x ≠ 0})
      (hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hB
  let u := hT.eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  have hu1 : ‖u‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 _
  have hTu : B.toEuclideanLin u = (hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace _
  have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_zero] using h0)
    rw [hu0, norm_zero] at hu1
    norm_num at hu1
  refine ⟨⟨u.ofLp, hu_ne, ?_⟩, ?_⟩
  · rw [B.rayleighQuotient_eq_inner_of_norm_eq_one hu1, hTu, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
  · rintro _ ⟨x, hx, rfl⟩
    exact hB.rayleighQuotient_le_eigenvalues₀_zero hx

/-- **Rayleigh–Ritz minimum theorem**: on a nonempty finite index type `ι`, the smallest eigenvalue
`hB.eigenvalues₀ ⟨Fintype.card ι - 1, ...⟩` of a real symmetric matrix `B` is the least element of
the Rayleigh quotient image `B.rayleighQuotient '' {x : ι → ℝ | x ≠ 0}`. -/
theorem IsHermitian.isLeast_rayleighQuotient {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    IsLeast (B.rayleighQuotient '' {x : ι → ℝ | x ≠ 0})
      (hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  let k : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let hT := isSymmetric_toEuclideanLin_iff.mpr hB
  let u := hT.eigenvectorBasis finrank_euclideanSpace k
  have hu1 : ‖u‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 _
  have hTu : B.toEuclideanLin u = (hB.eigenvalues₀ k : ℝ) • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace _
  have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_zero] using h0)
    rw [hu0, norm_zero] at hu1
    norm_num at hu1
  refine ⟨⟨u.ofLp, hu_ne, ?_⟩, ?_⟩
  · rw [B.rayleighQuotient_eq_inner_of_norm_eq_one hu1, hTu, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
  · rintro _ ⟨x, hx, rfl⟩
    exact hB.eigenvalues₀_last_le_rayleighQuotient hx

/-- Variational upper-bound criterion for the largest eigenvalue of a real symmetric matrix:
`λ_max(B) ≤ c` iff `B.rayleighQuotient x ≤ c` for every nonzero `x : ι → ℝ`. -/
theorem IsHermitian.eigenvalues₀_zero_le_iff {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {c : ℝ} :
    hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ c ↔
      ∀ x : ι → ℝ, x ≠ 0 → B.rayleighQuotient x ≤ c := by
  refine ⟨fun hc x hx ↦ (hB.rayleighQuotient_le_eigenvalues₀_zero hx).trans hc, fun hall ↦ ?_⟩
  obtain ⟨⟨x, hx, hrx⟩, _⟩ := hB.isGreatest_rayleighQuotient
  exact hrx ▸ hall x hx

end Extremal

end RayleighQuotientAPI

end Matrix

/-! ### Normalized Laplacian Rayleigh Quotient and Maximum Hyperedge-Size Spectral Bound -/

namespace IncidenceWeightedHypergraph

section SpectralBound

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Quadratic form of the Kirchhoff Laplacian:
`x ⬝ᵥ (K(G) *ᵥ x) = ∑ e, (∑ v, ω(v, e) x_v)^2`. -/
theorem dotProduct_kirchhoffLaplacian_mulVec (G : IncidenceWeightedHypergraph V E) (x : V → ℝ) :
    dotProduct x (G.kirchhoffLaplacian *ᵥ x) = ∑ e, (∑ v, G.weight v e * x v) ^ 2 := by
  rw [G.kirchhoffLaplacian_eq_incMatrix_mul_transpose, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  have hvec : x ᵥ* G.incMatrix = G.incMatrixᵀ *ᵥ x := by
    rw [Matrix.mulVec_transpose]
  rw [hvec]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, incMatrix_apply, sq]

/-- Quadratic form of the normalized Laplacian:
`x ⬝ᵥ (L(G) *ᵥ x) = ∑ e, (∑ v, ω(v, e) * invSqrtMag(v) * x_v)^2`. -/
theorem dotProduct_normLaplacian_mulVec (G : IncidenceWeightedHypergraph V E) (x : V → ℝ) :
    dotProduct x (G.normLaplacian *ᵥ x) =
      ∑ e, (∑ v, G.weight v e * G.invSqrtMag v * x v) ^ 2 := by
  rw [normLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,
    show x ᵥ* G.invSqrtMagMatrix = G.invSqrtMagMatrix *ᵥ x by
      simpa only [G.isSymm_invSqrtMagMatrix.eq] using
        (Matrix.mulVec_transpose G.invSqrtMagMatrix x).symm,
    G.dotProduct_kirchhoffLaplacian_mulVec]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [invSqrtMagMatrix_def, Matrix.mulVec_diagonal]
  ring

/-- Rayleigh quotient expansion of `G.normLaplacian` at any nonzero vector `x : V → ℝ`. -/
theorem rayleighQuotient_normLaplacian (G : IncidenceWeightedHypergraph V E) {x : V → ℝ}
    (hx : x ≠ 0) :
    G.normLaplacian.rayleighQuotient x =
      (∑ e, (∑ v, G.weight v e * G.invSqrtMag v * x v) ^ 2) / ∑ v, x v ^ 2 := by
  rw [G.normLaplacian.rayleighQuotient_of_ne_zero hx, G.dotProduct_normLaplacian_mulVec]
  congr 1
  simp [dotProduct, sq]

/-- Rayleigh quotient expansion of `G.normLaplacian` in terms of `/ √(mag(v))` when every vertex
has strictly positive magnitude (`∀ v, 0 < G.mag v`). -/
theorem rayleighQuotient_normLaplacian_of_pos {G : IncidenceWeightedHypergraph V E}
    (hpos : ∀ v, 0 < G.mag v) {x : V → ℝ} (hx : x ≠ 0) :
    G.normLaplacian.rayleighQuotient x =
      (∑ e, (∑ v, G.weight v e / Real.sqrt (G.mag v) * x v) ^ 2) / ∑ v, x v ^ 2 := by
  rw [G.rayleighQuotient_normLaplacian hx]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.invSqrtMag_of_pos (hpos v), div_eq_mul_inv]

/-- Quadratic-form upper bound for the normalized Laplacian: for every `x : V → ℝ`,
`x ⬝ᵥ (L(G) *ᵥ x) ≤ maxEdgeSize(G) * ∑ v, x_v^2`. -/
theorem dotProduct_normLaplacian_mulVec_le_maxEdgeSize_mul
    (G : IncidenceWeightedHypergraph V E) (x : V → ℝ) :
    dotProduct x (G.normLaplacian *ᵥ x) ≤ (G.maxEdgeSize : ℝ) * ∑ v, x v ^ 2 := by
  classical
  rw [G.dotProduct_normLaplacian_mulVec]
  have hedge : ∀ e : E,
      (∑ v : V, G.weight v e * G.invSqrtMag v * x v) ^ 2 ≤
        (G.maxEdgeSize : ℝ) * ∑ v : V, (G.weight v e * G.invSqrtMag v * x v) ^ 2 := by
    intro e
    let S : Finset V := Finset.univ.filter (G.inc · e)
    have hsum_eq : ∑ v : V, G.weight v e * G.invSqrtMag v * x v =
        ∑ v ∈ S, 1 * (G.weight v e * G.invSqrtMag v * x v) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.inc · e)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ G.inc v e),
          G.weight v e * G.invSqrtMag v * x v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          rw [G.weight_eq_zero_of_not_inc (Finset.mem_filter.mp hv).2, zero_mul, zero_mul]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
    have hcs :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
        (fun v ↦ G.weight v e * G.invSqrtMag v * x v)
    have hcard : ∑ _v ∈ S, (1 : ℝ) ^ 2 = (G.edgeSize e : ℝ) := by
      rw [G.edgeSize_eq_card_filter e]
      simp [S]
    have hsub : ∑ v ∈ S, (G.weight v e * G.invSqrtMag v * x v) ^ 2 ≤
        ∑ v : V, (G.weight v e * G.invSqrtMag v * x v) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    calc (∑ v : V, G.weight v e * G.invSqrtMag v * x v) ^ 2
        = (∑ v ∈ S, 1 * (G.weight v e * G.invSqrtMag v * x v)) ^ 2 := by rw [hsum_eq]
      _ ≤ (∑ _v ∈ S, (1 : ℝ) ^ 2) * ∑ v ∈ S, (G.weight v e * G.invSqrtMag v * x v) ^ 2 := hcs
      _ = (G.edgeSize e : ℝ) * ∑ v ∈ S, (G.weight v e * G.invSqrtMag v * x v) ^ 2 := by rw [hcard]
      _ ≤ (G.edgeSize e : ℝ) * ∑ v : V, (G.weight v e * G.invSqrtMag v * x v) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ ≤ (G.maxEdgeSize : ℝ) * ∑ v : V, (G.weight v e * G.invSqrtMag v * x v) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.edgeSize_le_maxEdgeSize e))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ∑ e : E, (∑ v : V, G.weight v e * G.invSqrtMag v * x v) ^ 2
      ≤ ∑ e : E, (G.maxEdgeSize : ℝ) * ∑ v : V, (G.weight v e * G.invSqrtMag v * x v) ^ 2 :=
        Finset.sum_le_sum fun e _ ↦ hedge e
    _ = (G.maxEdgeSize : ℝ) *
          ∑ e : E, ∑ v : V, G.weight v e ^ 2 * (G.invSqrtMag v ^ 2 * x v ^ 2) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (G.maxEdgeSize : ℝ) * ∑ v : V, (G.mag v * G.invSqrtMag v ^ 2) * x v ^ 2 := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_mul, G.mag_def v, mul_assoc]
    _ ≤ (G.maxEdgeSize : ℝ) * ∑ v : V, 1 * x v ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right (G.mul_invSqrtMag_sq_le_one v) (sq_nonneg _)
    _ = (G.maxEdgeSize : ℝ) * ∑ v : V, x v ^ 2 := by simp

/-- **Mulas–Duttweiler spectral upper bound**: for any incidence-weighted hypergraph `G` on a
nonempty finite vertex type `V` and finite hyperedge type `E`, the largest eigenvalue of its
normalized Laplacian `G.normLaplacian` is at most `G.maxEdgeSize` ($\nabla$). -/
theorem eigenvalues₀_zero_normLaplacian_le_maxEdgeSize [Nonempty V]
    (G : IncidenceWeightedHypergraph V E) :
    G.isHermitian_normLaplacian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ G.maxEdgeSize := by
  rw [G.isHermitian_normLaplacian.eigenvalues₀_zero_le_iff]
  intro x hx
  rw [Matrix.rayleighQuotient_le_iff hx]
  simpa only [dotProduct, sq] using G.dotProduct_normLaplacian_mulVec_le_maxEdgeSize_mul x

end SpectralBound

/-! ### Three-Vertex Attainment, Non-Uniform Weighting, and Isolated-Vertex Sharpness Witnesses -/

section Witnesses

/-- Three-vertex single-hyperedge unit-weighted hypergraph on `Fin 3` and `Fin 1`, attaining the
maximum hyperedge-size spectral bound `λ_max(L(G)) = 3 = maxEdgeSize`. -/
def singleEdgeThreeWitness : IncidenceWeightedHypergraph (Fin 3) (Fin 1) :=
  ofWeight fun _ _ ↦ 1

/-- Every vertex of `singleEdgeThreeWitness` has magnitude `1`. -/
theorem singleEdgeThreeWitness_mag (v : Fin 3) :
    singleEdgeThreeWitness.mag v = 1 := by
  simp [singleEdgeThreeWitness, mag_def]

/-- `singleEdgeThreeWitness` has maximum degree `1` and maximum hyperedge size `3`. -/
theorem singleEdgeThreeWitness_maxDeg_and_maxEdgeSize :
    singleEdgeThreeWitness.maxDeg = 1 ∧ singleEdgeThreeWitness.maxEdgeSize = 3 := by
  have hdeg : ∀ v : Fin 3, singleEdgeThreeWitness.deg v = 1 := fun v ↦ by
    have h := singleEdgeThreeWitness.mag_eq_deg_of_sq_eq_one (v := v) fun _ _ ↦ by
      simp [singleEdgeThreeWitness]
    exact Nat.cast_inj.mp (by rw [← h, singleEdgeThreeWitness_mag v, Nat.cast_one])
  have hsize : ∀ e : Fin 1, singleEdgeThreeWitness.edgeSize e = 3 := fun e ↦ by
    have h := singleEdgeThreeWitness.eff_eq_edgeSize_of_sq_eq_one (e := e) fun _ _ ↦ by
      simp [singleEdgeThreeWitness]
    have heff : singleEdgeThreeWitness.eff e = 3 := by
      simp [singleEdgeThreeWitness, eff_def]
    exact Nat.cast_inj.mp (by rw [← h, heff]; norm_num)
  constructor
  · apply le_antisymm
    · rw [IncidenceHypergraph.maxDeg_def]
      exact Finset.sup_le fun v _ ↦ (hdeg v).le
    · exact (hdeg 0).ge.trans (singleEdgeThreeWitness.deg_le_maxDeg 0)
  · apply le_antisymm
    · rw [IncidenceHypergraph.maxEdgeSize_def]
      exact Finset.sup_le fun e _ ↦ (hsize e).le
    · exact (hsize 0).ge.trans (singleEdgeThreeWitness.edgeSize_le_maxEdgeSize 0)

/-- `singleEdgeThreeWitness` satisfies `L(G) = 1 - C(G)` and attains
`λ_max(L(G)) = 3 = maxEdgeSize`. -/
theorem singleEdgeThreeWitness_eigenvalues₀_zero :
    singleEdgeThreeWitness.normLaplacian = 1 - singleEdgeThreeWitness.normAdjMatrix ∧
      singleEdgeThreeWitness.isHermitian_normLaplacian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 3 ∧
      singleEdgeThreeWitness.isHermitian_normLaplacian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        singleEdgeThreeWitness.maxEdgeSize := by
  have hpos : ∀ v : Fin 3, 0 < singleEdgeThreeWitness.mag v := fun v ↦ by
    rw [singleEdgeThreeWitness_mag v]; exact one_pos
  have hmax : singleEdgeThreeWitness.maxEdgeSize = 3 :=
    singleEdgeThreeWitness_maxDeg_and_maxEdgeSize.2
  have hlam :
      singleEdgeThreeWitness.isHermitian_normLaplacian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 3 := by
    apply le_antisymm
    · simpa only [hmax, Nat.cast_ofNat] using
        singleEdgeThreeWitness.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize
    · let ones : Fin 3 → ℝ := fun _ ↦ 1
      have hne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
      have hray := singleEdgeThreeWitness.rayleighQuotient_normLaplacian_of_pos hpos hne
      have hval : singleEdgeThreeWitness.normLaplacian.rayleighQuotient ones = 3 := by
        rw [hray]
        simp only [ones, Fin.sum_univ_one, Fin.sum_univ_three, singleEdgeThreeWitness_mag]
        simp [singleEdgeThreeWitness]
        norm_num
      exact hval ▸
        singleEdgeThreeWitness.isHermitian_normLaplacian.rayleighQuotient_le_eigenvalues₀_zero hne
  refine ⟨singleEdgeThreeWitness.normLaplacian_eq_one_sub_normAdjMatrix hpos, hlam, ?_⟩
  rw [hlam, hmax, Nat.cast_ofNat]

/-- Non-uniformly weighted three-vertex hypergraph on `Fin 3` and `Fin 2` with weights
`(3, -3, 0)` on hyperedge `0` and `(0, 3, 2)` on hyperedge `1`, separating combinatorial degree
`deg(1) = 2` from weighted magnitude `mag(1) = 18`. -/
def nonuniformWeightedWitness : IncidenceWeightedHypergraph (Fin 3) (Fin 2) :=
  ofWeight fun v e ↦
    if e = 0 then (if v = 0 then 3 else if v = 1 then -3 else 0)
    else (if v = 0 then 0 else if v = 1 then 3 else 2)

/-- On `nonuniformWeightedWitness`, vertex `1` has combinatorial degree `2` and magnitude `18 ≠ 2`,
hyperedge `0` has effect `18` and size `2`, all magnitudes are strictly positive, `L(G) = 1 - C(G)`,
and `λ_max(L(G)) ≤ 2`. -/
theorem nonuniformWeightedWitness_mag_ne_deg :
    nonuniformWeightedWitness.deg 1 = 2 ∧
      nonuniformWeightedWitness.mag 1 = 18 ∧
      nonuniformWeightedWitness.mag 1 ≠ nonuniformWeightedWitness.deg 1 ∧
      nonuniformWeightedWitness.eff 0 = 18 ∧
      nonuniformWeightedWitness.maxEdgeSize = 2 ∧
      nonuniformWeightedWitness.normLaplacian = 1 - nonuniformWeightedWitness.normAdjMatrix ∧
      nonuniformWeightedWitness.isHermitian_normLaplacian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ 2 := by
  classical
  have hdeg1 : nonuniformWeightedWitness.deg 1 = 2 := by
    rw [nonuniformWeightedWitness.deg_eq_card_filter 1]
    have hfilt :
        Finset.univ.filter (nonuniformWeightedWitness.inc 1) = ({0, 1} : Finset (Fin 2)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases e <;> simp [nonuniformWeightedWitness]
    rw [hfilt]
    decide
  have hmag1 : nonuniformWeightedWitness.mag 1 = 18 := by
    rw [mag_def, Fin.sum_univ_two]
    simp [nonuniformWeightedWitness]
    norm_num
  have heff0 : nonuniformWeightedWitness.eff 0 = 18 := by
    rw [eff_def, Fin.sum_univ_three]
    simp [nonuniformWeightedWitness]
    norm_num
  have hpos : ∀ v : Fin 3, 0 < nonuniformWeightedWitness.mag v := by
    intro v
    fin_cases v <;>
      · rw [mag_def, Fin.sum_univ_two]
        simp [nonuniformWeightedWitness]
  have hsize0 : nonuniformWeightedWitness.edgeSize 0 = 2 := by
    rw [nonuniformWeightedWitness.edgeSize_eq_card_filter 0]
    have hfilt :
        Finset.univ.filter (nonuniformWeightedWitness.inc · 0) = ({0, 1} : Finset (Fin 3)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases v <;> simp [nonuniformWeightedWitness]
    rw [hfilt]
    decide
  have hsize1 : nonuniformWeightedWitness.edgeSize 1 = 2 := by
    rw [nonuniformWeightedWitness.edgeSize_eq_card_filter 1]
    have hfilt :
        Finset.univ.filter (nonuniformWeightedWitness.inc · 1) = ({1, 2} : Finset (Fin 3)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases v <;> simp [nonuniformWeightedWitness]
    rw [hfilt]
    decide
  have hmax : nonuniformWeightedWitness.maxEdgeSize = 2 := by
    apply le_antisymm
    · rw [IncidenceHypergraph.maxEdgeSize_def]
      refine Finset.sup_le fun e _ ↦ ?_
      fin_cases e
      · exact hsize0.le
      · exact hsize1.le
    · exact hsize0.ge.trans (nonuniformWeightedWitness.edgeSize_le_maxEdgeSize 0)
  refine ⟨hdeg1, hmag1, ?_, heff0, hmax,
    nonuniformWeightedWitness.normLaplacian_eq_one_sub_normAdjMatrix hpos, ?_⟩
  · rw [hmag1, hdeg1]
    norm_num
  · simpa only [hmax, Nat.cast_ofNat] using
      nonuniformWeightedWitness.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize

/-- Three-vertex hypergraph on `Fin 3` and `Fin 1` in which vertices `0` and `1` form a hyperedge
of size `2` with unit weights while vertex `2` is isolated (`mag(2) = 0`). -/
def isolatedVertexWitness : IncidenceWeightedHypergraph (Fin 3) (Fin 1) :=
  ofWeight fun v _ ↦ if v = 2 then 0 else 1

/-- Hypothesis-sharpness witness: `isolatedVertexWitness` has `mag(2) = 0` and
`normLaplacian ≠ 1 - normAdjMatrix` (showing `∀ v, 0 < G.mag v` cannot be dropped in
`normLaplacian_eq_one_sub_normAdjMatrix`). -/
theorem isolatedVertexWitness_normLaplacian_ne_one_sub_normAdjMatrix :
    isolatedVertexWitness.mag 2 = 0 ∧
      isolatedVertexWitness.normLaplacian ≠ 1 - isolatedVertexWitness.normAdjMatrix := by
  have hmag2 : isolatedVertexWitness.mag 2 = 0 := by
    simp [isolatedVertexWitness, mag_def]
  refine ⟨hmag2, fun heq ↦ ?_⟩
  have hdiag := congrFun (congrFun heq 2) 2
  rw [isolatedVertexWitness.normLaplacian_diag 2, hmag2, Matrix.sub_apply,
    Matrix.one_apply_eq, isolatedVertexWitness.normAdjMatrix_diag 2, sub_zero] at hdiag
  simp at hdiag

/-- Despite having an isolated vertex, `isolatedVertexWitness` has `maxEdgeSize = 2` and attains
the Mulas–Duttweiler bound `λ_max(L(G)) = 2 = maxEdgeSize`. -/
theorem isolatedVertexWitness_eigenvalues₀_zero :
    isolatedVertexWitness.maxEdgeSize = 2 ∧
      isolatedVertexWitness.isHermitian_normLaplacian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 := by
  have hsize0 : isolatedVertexWitness.edgeSize (0 : Fin 1) = 2 := by
    have h := isolatedVertexWitness.eff_eq_edgeSize_of_sq_eq_one (e := (0 : Fin 1)) fun v hv ↦ by
      fin_cases v
      · simp [isolatedVertexWitness]
      · simp [isolatedVertexWitness]
      · simp [isolatedVertexWitness] at hv
    have heff : isolatedVertexWitness.eff (0 : Fin 1) = 2 := by
      simp [isolatedVertexWitness, eff_def, Fin.sum_univ_three]
      norm_num
    exact Nat.cast_inj.mp (by rw [← h, heff]; norm_num)
  have hmax : isolatedVertexWitness.maxEdgeSize = 2 := by
    apply le_antisymm
    · rw [IncidenceHypergraph.maxEdgeSize_def]
      refine Finset.sup_le fun e _ ↦ ?_
      fin_cases e
      exact hsize0.le
    · exact hsize0.ge.trans (isolatedVertexWitness.edgeSize_le_maxEdgeSize (0 : Fin 1))
  refine ⟨hmax, le_antisymm ?_ ?_⟩
  · simpa only [hmax, Nat.cast_ofNat] using
      isolatedVertexWitness.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize
  · let z : Fin 3 → ℝ := fun v ↦ if v = 2 then 0 else 1
    have hzne : z ≠ 0 := by
      intro h0
      have hz0 : z 0 = 0 := congrFun h0 0
      simp [z] at hz0
    have hmag0 : isolatedVertexWitness.mag (0 : Fin 3) = 1 := by
      simp [isolatedVertexWitness, mag_def]
    have hmag1 : isolatedVertexWitness.mag (1 : Fin 3) = 1 := by
      simp [isolatedVertexWitness, mag_def]
    have hmag2 : isolatedVertexWitness.mag (2 : Fin 3) = 0 :=
      isolatedVertexWitness_normLaplacian_ne_one_sub_normAdjMatrix.1
    have hval : isolatedVertexWitness.normLaplacian.rayleighQuotient z = 2 := by
      rw [isolatedVertexWitness.rayleighQuotient_normLaplacian hzne]
      simp only [z, Fin.sum_univ_one, Fin.sum_univ_three, invSqrtMag_def, hmag0, hmag1, hmag2]
      simp [isolatedVertexWitness]
      norm_num
    exact hval ▸
      isolatedVertexWitness.isHermitian_normLaplacian.rayleighQuotient_le_eigenvalues₀_zero hzne

end Witnesses

end IncidenceWeightedHypergraph

end
