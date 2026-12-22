module

public import PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.List.Chain

/-!
# Oriented Hypergraphs, $P_1$-Maps, Paths, Laplacians, and Transpose Duality

This module develops the foundational combinatorial and spectral theory of oriented hypergraphs
`SignedIncidenceHypergraph V E I` in the incidence-port framework:

1. **Core carrier, transpose duality, degrees, bidirectedness, and incidence-simplicity**:
   `SignedIncidenceHypergraph V E I` (`port`, `attach`, `sign`), strict involutive duality
   `SignedIncidenceHypergraph.dual`, `vertexDegree` and `edgeSize` with handshaking identities,
   `IsBidirected`, `IsWeakBidirected`, `IsIncidenceSimple`, and the bidirected mate `otherInc`.
2. **$P_1$-maps, directed paths and circles, and walk signs**:
   local $1$-step transitions `SignedIncidenceHypergraph.P1Map`
   (`IsBackstep`, `IsAdjacency`, `IsLoop`,
   `rev`, `stepSign = -(σ(i) * σ(j))`), simple alternating `DirectedPath` and `DirectedCircle`,
   and the walk-sign functional `asgn` matching the product of `stepSign` along any $P_1$-sequence.
3. **Incidence, degree, adjacency, and Laplacian matrices, duality, and integer realization**:
   integer incidence matrix `incMatrix` (`dual.incMatrix = incMatrixᵀ`), symmetric Laplacian
   `laplacian = incMatrix * incMatrixᵀ`, $P_1$-expansion `-laplacian u v = ∑ m, m.stepSign`,
   `laplacian = degreeMatrix - adjMatrix`, rectangular characteristic-polynomial duality
   `X ^ |E| * charpoly(L(G)) = X ^ |V| * charpoly(L(G*))`, and canonical realization
   `ofIntMatrix` of any integer matrix.
4. **Bridge to `IncidenceWeightedHypergraph` and concrete `Fin` witnesses**:
   exact embedding `toIncidenceWeightedHypergraph` for incidence-simple oriented hypergraphs
   preserving incidence matrices, Kirchhoff Laplacians, degrees, sizes, magnitudes, effects, and
   adjacency matrices, witnessed on `diamondWitness` ($4 \times 5$) and `multiArrowWitness`
   ($2 \times 2$).

## Main declarations

- **Core carrier, duality, degrees, and predicates**: `SignedIncidenceHypergraph`,
  `SignedIncidenceHypergraph.dual`, `SignedIncidenceHypergraph.dual_port`,
  `SignedIncidenceHypergraph.dual_attach`,
  `SignedIncidenceHypergraph.dual_sign`, `SignedIncidenceHypergraph.dual_dual`,
  `SignedIncidenceHypergraph.vertexDegree`, `SignedIncidenceHypergraph.edgeSize`,
  `SignedIncidenceHypergraph.vertexDegree_dual`, `SignedIncidenceHypergraph.edgeSize_dual`,
  `SignedIncidenceHypergraph.sum_vertexDegree_eq_card`,
  `SignedIncidenceHypergraph.sum_edgeSize_eq_card`,
  `SignedIncidenceHypergraph.IsBidirected`, `SignedIncidenceHypergraph.IsWeakBidirected`,
  `SignedIncidenceHypergraph.IsBidirected.isWeakBidirected`,
  `SignedIncidenceHypergraph.IsIncidenceSimple`,
  `SignedIncidenceHypergraph.otherInc`, `SignedIncidenceHypergraph.otherInc_ne`,
  `SignedIncidenceHypergraph.attach_otherInc`, `SignedIncidenceHypergraph.otherInc_otherInc`,
  `SignedIncidenceHypergraph.eq_or_eq_otherInc`.
- **$P_1$-maps, paths, circles, and walk signs**: `SignedIncidenceHypergraph.P1Map`,
  `SignedIncidenceHypergraph.P1Map.tailVertex`, `SignedIncidenceHypergraph.P1Map.headVertex`,
  `SignedIncidenceHypergraph.P1Map.edge`, `SignedIncidenceHypergraph.P1Map.IsBackstep`,
  `SignedIncidenceHypergraph.P1Map.IsAdjacency`, `SignedIncidenceHypergraph.P1Map.IsLoop`,
  `SignedIncidenceHypergraph.P1Map.rev`, `SignedIncidenceHypergraph.P1Map.stepSign`,
  `SignedIncidenceHypergraph.P1Map.stepSign_backstep`,
  `SignedIncidenceHypergraph.P1Map.stepSign_rev`,
  `SignedIncidenceHypergraph.P1Map.incSeq`, `SignedIncidenceHypergraph.DirectedPath`,
  `SignedIncidenceHypergraph.DirectedCircle`, `SignedIncidenceHypergraph.asgn`,
  `SignedIncidenceHypergraph.asgn_incSeq`.
- **Matrices, spectral duality, and integer realization**: `SignedIncidenceHypergraph.incMatrix`,
  `SignedIncidenceHypergraph.incMatrix_dual`, `SignedIncidenceHypergraph.laplacian`,
  `SignedIncidenceHypergraph.laplacian_apply`, `SignedIncidenceHypergraph.isSymm_laplacian`,
  `SignedIncidenceHypergraph.neg_laplacian_apply_eq_sum_p1Map`,
  `SignedIncidenceHypergraph.degreeMatrix`,
  `SignedIncidenceHypergraph.adjMatrix`, `SignedIncidenceHypergraph.isSymm_adjMatrix`,
  `SignedIncidenceHypergraph.laplacian_eq_degreeMatrix_sub_adjMatrix`,
  `SignedIncidenceHypergraph.charpoly_laplacian_dual`, `SignedIncidenceHypergraph.ofIntMatrix`,
  `SignedIncidenceHypergraph.ofIntMatrix_incMatrix`.
- **Bridge and concrete `Fin` witnesses**:
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph`,
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph_incMatrix`,
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph_kirchhoffLaplacian`,
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph_deg`,
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph_edgeSize`,
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph_mag`,
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph_eff`,
  `SignedIncidenceHypergraph.toIncidenceWeightedHypergraph_adjMatrix`,
  `SignedIncidenceHypergraph.diamondWitness`,
  `SignedIncidenceHypergraph.diamondWitnessTriangle`, `SignedIncidenceHypergraph.multiArrowMatrix`,
  `SignedIncidenceHypergraph.multiArrowWitness`,
  `SignedIncidenceHypergraph.not_isIncidenceSimple_multiArrowWitness`,
  `SignedIncidenceHypergraph.multiArrowWitness_incMatrix`,
  `SignedIncidenceHypergraph.multiArrowWitness_laplacian`.

## References

* Blake Dvarishkis, Josephine Reynes, Lucas J. Rusnak, *Oriented hypergraphs and generalizing
  the Harary-Sachs theorem to integer matrices*, arXiv:2506.12271 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

/-- An *oriented hypergraph* on vertex type `V`, hyperedge type `E`, and incidence type `I`,
specified by vertex attachment `port : I → V`, hyperedge attachment `attach : I → E`, and unit
orientation signs `sign : I → ℤˣ`. -/
@[ext]
structure SignedIncidenceHypergraph (V E I : Type*) where
  /-- Vertex endpoint attached to each incidence `i : I`. -/
  port : I → V
  /-- Hyperedge attached to each incidence `i : I`. -/
  attach : I → E
  /-- Unit sign `±1` assigned to each incidence `i : I`. -/
  sign : I → ℤˣ

namespace SignedIncidenceHypergraph

/-! ### Transpose Duality, Degrees, Bidirectedness, and Incidence-Simplicity -/

section Basic

variable {V E I : Type*}

/-- The *transpose dual* `G.dual` of an oriented hypergraph `G`, exchanging `port` and `attach`. -/
def dual (G : SignedIncidenceHypergraph V E I) : SignedIncidenceHypergraph E V I :=
    ⟨G.attach, G.port, G.sign⟩

/-- Unfolding lemma for `SignedIncidenceHypergraph.dual`. -/
theorem dual_def (G : SignedIncidenceHypergraph V E I) : G.dual = ⟨G.attach, G.port, G.sign⟩ := rfl

/-- The vertex attachment map of `G.dual` is `G.attach`. -/
@[simp, grind =] theorem dual_port (G : SignedIncidenceHypergraph V E I) : G.dual.port = G.attach :=
  rfl

/-- The hyperedge attachment map of `G.dual` is `G.port`. -/
@[simp, grind =] theorem dual_attach (G : SignedIncidenceHypergraph V E I) : G.dual.attach =
  G.port := rfl

/-- The incidence sign map of `G.dual` equals `G.sign`. -/
@[simp, grind =] theorem dual_sign (G : SignedIncidenceHypergraph V E I) : G.dual.sign = G.sign :=
  rfl

/-- Transpose duality is a strict involution: `G.dual.dual = G`. -/
@[simp, grind =] theorem dual_dual (G : SignedIncidenceHypergraph V E I) : G.dual.dual = G := rfl

/-- Vertex degree `deg(v) = |{i : I | port i = v}|` counting incidences attached to `v`. -/
def vertexDegree [Fintype I] [DecidableEq V] (G : SignedIncidenceHypergraph V E I) (v : V) : ℕ :=
  (Finset.univ.filter fun i ↦ G.port i = v).card

/-- Unfolding lemma for `SignedIncidenceHypergraph.vertexDegree`. -/
theorem vertexDegree_def [Fintype I] [DecidableEq V] (G : SignedIncidenceHypergraph V E I) (v : V) :
    G.vertexDegree v = (Finset.univ.filter fun i ↦ G.port i = v).card := rfl

/-- Hyperedge size `size(e) = |{i : I | attach i = e}|` counting incidences attached to `e`. -/
def edgeSize [Fintype I] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) (e : E) : ℕ :=
  (Finset.univ.filter fun i ↦ G.attach i = e).card

/-- Unfolding lemma for `SignedIncidenceHypergraph.edgeSize`. -/
theorem edgeSize_def [Fintype I] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) (e : E) :
    G.edgeSize e = (Finset.univ.filter fun i ↦ G.attach i = e).card := rfl

/-- Vertex degrees in `G.dual` equal hyperedge sizes in `G`. -/
@[simp, grind =] theorem vertexDegree_dual [Fintype I] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (e : E) : G.dual.vertexDegree e = G.edgeSize e := rfl

/-- Hyperedge sizes in `G.dual` equal vertex degrees in `G`. -/
@[simp, grind =] theorem edgeSize_dual [Fintype I] [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) (v : V) : G.dual.edgeSize v = G.vertexDegree v := rfl

/-- Handshaking identity over vertices: summing `vertexDegree` over `V` counts `I`. -/
theorem sum_vertexDegree_eq_card [Fintype V] [Fintype I] [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) : ∑ v : V, G.vertexDegree v = Fintype.card I := by
  simpa [vertexDegree_def] using (Finset.card_eq_sum_card_fiberwise
    (f := G.port) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Handshaking identity over hyperedges: summing `edgeSize` over `E` counts `I`. -/
theorem sum_edgeSize_eq_card [Fintype E] [Fintype I] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : ∑ e : E, G.edgeSize e = Fintype.card I :=
  G.dual.sum_vertexDegree_eq_card

/-- An oriented hypergraph `G` is *bidirected* if every hyperedge carries exactly `2` incidences. -/
def IsBidirected [Fintype I] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) : Prop :=
  ∀ e, G.edgeSize e = 2

/-- Equivalence characterization of `SignedIncidenceHypergraph.IsBidirected`. -/
@[grind =] theorem isBidirected_iff [Fintype I] [DecidableEq E]
  {G : SignedIncidenceHypergraph V E I} :
    G.IsBidirected ↔ ∀ e, G.edgeSize e = 2 := Iff.rfl

/-- An oriented hypergraph `G` is *weakly bidirected* if every hyperedge carries at most `2`
incidences. -/
def IsWeakBidirected [Fintype I] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) : Prop :=
  ∀ e, G.edgeSize e ≤ 2

/-- Equivalence characterization of `SignedIncidenceHypergraph.IsWeakBidirected`. -/
@[grind =] theorem isWeakBidirected_iff [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} : G.IsWeakBidirected ↔ ∀ e, G.edgeSize e ≤ 2 := Iff.rfl

/-- Every bidirected oriented hypergraph is weakly bidirected. -/
theorem IsBidirected.isWeakBidirected [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsBidirected) : G.IsWeakBidirected :=
  fun e ↦ (h e).le

/-- An oriented hypergraph `G` is *incidence-simple* if each `(v, e)` carries at most one
incidence `i : I`. -/
def IsIncidenceSimple [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : Prop :=
  ∀ v e, (Finset.univ.filter fun i ↦ G.port i = v ∧ G.attach i = e).card ≤ 1

/-- Equivalence characterization of `SignedIncidenceHypergraph.IsIncidenceSimple`. -/
@[grind =] theorem isIncidenceSimple_iff [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} :
    G.IsIncidenceSimple ↔
      ∀ v e, (Finset.univ.filter fun i ↦ G.port i = v ∧ G.attach i = e).card ≤ 1 := Iff.rfl

/-- In an incidence-simple oriented hypergraph, incidences with equal `port` and `attach`
coincide. -/
theorem IsIncidenceSimple.eq_of_port_eq_of_attach_eq [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple) {i j : I}
    (hp : G.port i = G.port j) (ha : G.attach i = G.attach j) : i = j := by
  let S := Finset.univ.filter fun k : I ↦ G.port k = G.port j ∧ G.attach k = G.attach j
  exact Finset.card_le_one.mp (h (G.port j) (G.attach j))
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ha⟩)
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)

/-- Existence and uniqueness of the complementary incidence on `G.attach i` when
`G.IsBidirected`. -/
theorem existsUnique_otherInc [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsBidirected) (i : I) :
    ∃! j : I, j ≠ i ∧ G.attach j = G.attach i := by
  classical
  let S := Finset.univ.filter fun j : I ↦ G.attach j = G.attach i
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hS : S.card = 2 := by simpa [S, edgeSize_def] using h (G.attach i)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hi, hS])
  have ha_mem : a ∈ S.erase i := ha ▸ Finset.mem_singleton_self a
  refine ⟨a, ⟨(Finset.mem_erase.mp ha_mem).1,
    (Finset.mem_filter.mp (Finset.mem_erase.mp ha_mem).2).2⟩, fun j ⟨hne, hj⟩ ↦ ?_⟩
  have hj_mem : j ∈ S.erase i :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  rw [ha, Finset.mem_singleton] at hj_mem
  exact hj_mem

/-- Canonical *bidirected mate* `G.otherInc h i` of `i` in a bidirected oriented hypergraph. -/
noncomputable def otherInc [Fintype I] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (h : G.IsBidirected) (i : I) : I :=
  (existsUnique_otherInc h i).choose

/-- The bidirected mate of `i` is distinct from `i`. -/
theorem otherInc_ne [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsBidirected) (i : I) : G.otherInc h i ≠ i :=
  (existsUnique_otherInc h i).choose_spec.1.1

/-- The bidirected mate of `i` attaches to the same hyperedge as `i`. -/
@[simp, grind =] theorem attach_otherInc [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsBidirected) (i : I) :
    G.attach (G.otherInc h i) = G.attach i :=
  (existsUnique_otherInc h i).choose_spec.1.2

/-- Every incidence `j` on `G.attach i` is either `i` or `G.otherInc h i`. -/
theorem eq_or_eq_otherInc [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsBidirected) {i j : I}
    (hij : G.attach j = G.attach i) : j = i ∨ j = G.otherInc h i := by
  by_cases hji : j = i
  · exact Or.inl hji
  · exact Or.inr ((existsUnique_otherInc h i).choose_spec.2 j ⟨hji, hij⟩)

/-- Taking the bidirected mate twice is the identity (`G.otherInc h (G.otherInc h i) = i`). -/
@[simp, grind =] theorem otherInc_otherInc [Fintype I] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsBidirected) (i : I) :
    G.otherInc h (G.otherInc h i) = i := by
  rcases eq_or_eq_otherInc h (i := G.otherInc h i) (j := i) (G.attach_otherInc h i).symm with
    heq | heq
  · exact False.elim (G.otherInc_ne h i heq.symm)
  · exact heq.symm

end Basic

/-! ### $P_1$-Maps, Directed Paths and Circles, and Walk Signs -/

section PathsAndSigns

variable {V E I : Type*}

/-- A *$P_1$-map* (local $1$-step transition) in an oriented hypergraph `G` consists of a tail
incidence `tailInc : I` and a head incidence `headInc : I` attached to the same hyperedge. -/
@[ext]
structure P1Map (G : SignedIncidenceHypergraph V E I) where
  /-- Initial incidence of the $1$-step transition. -/
  tailInc : I
  /-- Terminal incidence of the $1$-step transition. -/
  headInc : I
  /-- Both incidences attach to the same hyperedge of `G`. -/
  attach_eq : G.attach tailInc = G.attach headInc

namespace P1Map

/-- Initial vertex `G.port m.tailInc` of a $P_1$-map `m`. -/
def tailVertex {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : V := G.port m.tailInc

/-- Unfolding lemma for `P1Map.tailVertex`. -/
theorem tailVertex_def {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.tailVertex = G.port m.tailInc := rfl

/-- Terminal vertex `G.port m.headInc` of a $P_1$-map `m`. -/
def headVertex {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : V := G.port m.headInc

/-- Unfolding lemma for `P1Map.headVertex`. -/
theorem headVertex_def {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.headVertex = G.port m.headInc := rfl

/-- Common hyperedge `G.attach m.tailInc` traversed by a $P_1$-map `m`. -/
def edge {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : E := G.attach m.tailInc

/-- Unfolding lemma for `P1Map.edge`. -/
theorem edge_def {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.edge = G.attach m.tailInc := rfl

/-- `m.edge` also equals `G.attach m.headInc`. -/
theorem edge_eq_attach_headInc {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.edge = G.attach m.headInc := m.attach_eq

/-- A $P_1$-map is a *backstep* when `tailInc = headInc`. -/
def IsBackstep {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : Prop := m.tailInc = m.headInc

/-- Equivalence characterization of `P1Map.IsBackstep`. -/
@[simp, grind =] theorem isBackstep_iff {G : SignedIncidenceHypergraph V E I} {m : G.P1Map} :
    m.IsBackstep ↔ m.tailInc = m.headInc := Iff.rfl

/-- Decidability of `P1Map.IsBackstep` from `DecidableEq I`. -/
instance instDecidableIsBackstep [DecidableEq I] {G : SignedIncidenceHypergraph V E I} (m : G.P1Map)
    :
    Decidable m.IsBackstep := inferInstanceAs (Decidable (m.tailInc = m.headInc))

/-- A $P_1$-map is an *adjacency* when `tailInc ≠ headInc`. -/
def IsAdjacency {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : Prop := m.tailInc ≠ m.headInc

/-- Equivalence characterization of `P1Map.IsAdjacency`. -/
@[simp, grind =] theorem isAdjacency_iff {G : SignedIncidenceHypergraph V E I} {m : G.P1Map} :
    m.IsAdjacency ↔ m.tailInc ≠ m.headInc := Iff.rfl

/-- Decidability of `P1Map.IsAdjacency` from `DecidableEq I`. -/
instance instDecidableIsAdjacency [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (m : G.P1Map) :
    Decidable m.IsAdjacency := inferInstanceAs (Decidable (m.tailInc ≠ m.headInc))

/-- A $P_1$-map is an adjacency if and only if it is not a backstep. -/
theorem not_isBackstep_iff_isAdjacency {G : SignedIncidenceHypergraph V E I} {m : G.P1Map} :
    ¬ m.IsBackstep ↔ m.IsAdjacency := Iff.rfl

/-- A $P_1$-map is a *loop* when it is an adjacency whose endpoints coincide. -/
def IsLoop {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : Prop :=
  m.tailInc ≠ m.headInc ∧ m.tailVertex = m.headVertex

/-- Equivalence characterization of `P1Map.IsLoop`. -/
@[simp, grind =] theorem isLoop_iff {G : SignedIncidenceHypergraph V E I} {m : G.P1Map} :
    m.IsLoop ↔ m.tailInc ≠ m.headInc ∧ m.tailVertex = m.headVertex := Iff.rfl

/-- Decidability of `P1Map.IsLoop` from `DecidableEq I` and `DecidableEq V`. -/
instance instDecidableIsLoop [DecidableEq I] [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : Decidable m.IsLoop :=
  inferInstanceAs (Decidable (m.tailInc ≠ m.headInc ∧ m.tailVertex = m.headVertex))

/-- Every loop is an adjacency. -/
theorem IsLoop.isAdjacency {G : SignedIncidenceHypergraph V E I} {m : G.P1Map} (h : m.IsLoop) :
    m.IsAdjacency := h.1

/-- Reverse `m.rev` of a $P_1$-map `m`, swapping `tailInc` and `headInc`. -/
def rev {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : G.P1Map :=
  ⟨m.headInc, m.tailInc, m.attach_eq.symm⟩

/-- Unfolding lemma for `P1Map.rev`. -/
theorem rev_def {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev = ⟨m.headInc, m.tailInc, m.attach_eq.symm⟩ := rfl

/-- Tail incidence of `m.rev`. -/
@[simp, grind =] theorem rev_tailInc {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.tailInc = m.headInc := rfl

/-- Head incidence of `m.rev`. -/
@[simp, grind =] theorem rev_headInc {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.headInc = m.tailInc := rfl

/-- Tail vertex of `m.rev`. -/
@[simp, grind =] theorem rev_tailVertex {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.tailVertex = m.headVertex := rfl

/-- Head vertex of `m.rev`. -/
@[simp, grind =] theorem rev_headVertex {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.headVertex = m.tailVertex := rfl

/-- Reversing a $P_1$-map preserves its hyperedge. -/
@[simp, grind =] theorem rev_edge {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.edge = m.edge := m.attach_eq.symm

/-- Reversing a $P_1$-map twice is the identity. -/
@[simp, grind =] theorem rev_rev {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.rev = m := rfl

/-- Reversal preserves backsteps. -/
@[grind =] theorem isBackstep_rev {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.IsBackstep ↔ m.IsBackstep := eq_comm

/-- Reversal preserves adjacencies. -/
@[grind =] theorem isAdjacency_rev {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.IsAdjacency ↔ m.IsAdjacency := ne_comm

/-- Reversal preserves loops. -/
@[grind =] theorem isLoop_rev {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.IsLoop ↔ m.IsLoop := by simp [IsLoop, eq_comm]

/-- Signed step weight `-(σ(tailInc) * σ(headInc)) : ℤˣ` of a $P_1$-map `m`. -/
def stepSign {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) : ℤˣ :=
  -(G.sign m.tailInc * G.sign m.headInc)

/-- Unfolding lemma for `P1Map.stepSign`. -/
theorem stepSign_def {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.stepSign = -(G.sign m.tailInc * G.sign m.headInc) := rfl

/-- Integer coercion of `P1Map.stepSign`. -/
theorem coe_stepSign {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    (m.stepSign : ℤ) = -((G.sign m.tailInc : ℤ) * (G.sign m.headInc : ℤ)) := by
  simp [stepSign_def]

/-- Every backstep `P1Map` has `stepSign = -1`. -/
@[grind =] theorem stepSign_backstep {G : SignedIncidenceHypergraph V E I} {m : G.P1Map}
    (h : m.IsBackstep) : m.stepSign = -1 := by
  rw [stepSign_def, isBackstep_iff.mp h, Int.units_mul_self]

/-- Reversing a $P_1$-map preserves `stepSign`. -/
@[simp, grind =] theorem stepSign_rev {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) :
    m.rev.stepSign = m.stepSign := by
  rw [stepSign_def, stepSign_def, rev_tailInc, rev_headInc, mul_comm]

/-- Flattened list `[m₁.tailInc, m₁.headInc, ...]` of incidences along a list of $P_1$-maps. -/
def incSeq {G : SignedIncidenceHypergraph V E I} (ms : List G.P1Map) : List I :=
  ms.flatMap fun m ↦ [m.tailInc, m.headInc]

/-- Unfolding lemma for `P1Map.incSeq`. -/
theorem incSeq_def {G : SignedIncidenceHypergraph V E I} (ms : List G.P1Map) :
    incSeq ms = ms.flatMap fun m ↦ [m.tailInc, m.headInc] := rfl

/-- `incSeq` of the empty list is empty. -/
@[simp, grind =] theorem incSeq_nil {G : SignedIncidenceHypergraph V E I} :
    incSeq ([] : List G.P1Map) = [] := rfl

/-- `incSeq` on `m :: ms` prepends `m.tailInc` and `m.headInc`. -/
@[simp, grind =] theorem incSeq_cons {G : SignedIncidenceHypergraph V E I} (m : G.P1Map)
    (ms : List G.P1Map) : incSeq (m :: ms) = m.tailInc :: m.headInc :: incSeq ms := rfl

/-- Length of `P1Map.incSeq ms` is `2 * ms.length`. -/
@[simp, grind =] theorem incSeq_length {G : SignedIncidenceHypergraph V E I} (ms : List G.P1Map) :
    (incSeq ms).length = 2 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [incSeq_cons, ih, Nat.mul_succ, Nat.add_assoc]

/-- Reversing a list of $P_1$-maps with `P1Map.rev` reverses its incidence sequence. -/
theorem incSeq_map_rev_reverse {G : SignedIncidenceHypergraph V E I} (ms : List G.P1Map) :
    incSeq (ms.map rev).reverse = (incSeq ms).reverse := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, List.reverse_cons, incSeq_def, List.flatMap_append, ← incSeq_def, ih]
    simp [incSeq_def, List.reverse_cons]

/-- Finite instance on `G.P1Map` when `I` is finite and `E` has decidable equality. -/
instance instFintype [Fintype I] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) :
    Fintype G.P1Map :=
  Fintype.ofEquiv {p : I × I // G.attach p.1 = G.attach p.2}
    { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, j, h⟩
      invFun := fun m ↦ ⟨⟨m.tailInc, m.headInc⟩, m.attach_eq⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Decidable equality on `G.P1Map` inherited from `DecidableEq I`. -/
instance instDecidableEq [DecidableEq I] (G : SignedIncidenceHypergraph V E I)
    : DecidableEq G.P1Map :=
  fun m₁ m₂ ↦ decidable_of_iff (m₁.tailInc = m₂.tailInc ∧ m₁.headInc = m₂.headInc)
    (by rw [P1Map.ext_iff])

end P1Map

private theorem nodup_incSeq_of_steps {V E I : Type*} {G : SignedIncidenceHypergraph V E I}
    {ms : List G.P1Map} (hadj : ∀ m ∈ ms, m.IsAdjacency)
    (hedges : (ms.map P1Map.edge).Nodup) : (P1Map.incSeq ms).Nodup := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.nodup_cons,
      List.mem_map] at hadj hedges
    have hdisj : ∀ x ∈ P1Map.incSeq ms, x ≠ m.tailInc ∧ x ≠ m.headInc := by
      intro x hx
      rw [P1Map.incSeq_def, List.mem_flatMap] at hx
      obtain ⟨m', hm', hx'⟩ := hx
      have hne_edge : m'.edge ≠ m.edge := fun heq ↦ hedges.1 ⟨m', hm', heq⟩
      have hx_att : G.attach x = m'.edge := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl
        · rfl
        · exact m'.attach_eq.symm
      refine ⟨fun hxt ↦ hne_edge ?_, fun hxh ↦ hne_edge ?_⟩
      · rw [← hx_att, hxt]; rfl
      · rw [← hx_att, hxh, ← m.attach_eq]; rfl
    rw [P1Map.incSeq_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, fun hmem ↦ (hdisj m.headInc hmem).2 rfl, ih hadj.2 hedges.2⟩
    simp only [List.mem_cons, not_or]
    exact ⟨hadj.1, fun hmem ↦ (hdisj m.tailInc hmem).1 rfl⟩

private theorem rev_vertexSeq_aux {V E I : Type*} {G : SignedIncidenceHypergraph V E I}
    {v : V} {ms : List G.P1Map} (hhead : ∀ m ∈ ms.head?, m.tailVertex = v)
    (hchain : ms.IsChain fun m₁ m₂ ↦ m₁.headVertex = m₂.tailVertex) :
    ((ms.getLast?.map P1Map.headVertex).getD v) ::
        ((ms.map P1Map.rev).reverse).map P1Map.headVertex =
      (v :: ms.map P1Map.headVertex).reverse := by
  induction ms generalizing v with
  | nil => rfl
  | cons m ms ih =>
    have hmv : m.tailVertex = v := hhead m (by simp)
    cases ms with
    | nil => simp [hmv]
    | cons m' ms' =>
      have hlink : m.headVertex = m'.tailVertex := (List.isChain_cons_cons.mp hchain).1
      have ih' := ih (fun x hx ↦ by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        exact hx ▸ hlink.symm) (List.isChain_cons_cons.mp hchain).2
      have hlast_ne : (m' :: ms').getLast? ≠ none :=
        mt List.getLast?_eq_none_iff.mp (List.cons_ne_nil m' ms')
      obtain ⟨last, hlast_eq⟩ := Option.ne_none_iff_exists'.mp hlast_ne
      rw [hlast_eq, Option.map_some, Option.getD_some] at ih'
      rw [List.getLast?_cons_cons, hlast_eq, Option.map_some, Option.getD_some]
      calc last.headVertex :: (((m :: m' :: ms').map P1Map.rev).reverse.map P1Map.headVertex)
          = last.headVertex ::
              (((m' :: ms').map P1Map.rev).reverse.map P1Map.headVertex ++ [v]) := by
            rw [List.map_cons, List.reverse_cons, List.map_append, List.map_singleton,
              P1Map.rev_headVertex, hmv]
        _ = (last.headVertex ::
              ((m' :: ms').map P1Map.rev).reverse.map P1Map.headVertex) ++ [v] := rfl
        _ = (m.headVertex :: (m' :: ms').map P1Map.headVertex).reverse ++ [v] := by rw [ih']
        _ = (v :: (m :: m' :: ms').map P1Map.headVertex).reverse := by
            rw [← List.reverse_cons]; rfl

private theorem perm_headVertex_tailVertex_of_closed {V E I : Type*}
    {G : SignedIncidenceHypergraph V E I} {ms : List G.P1Map}
    (hne : ms ≠ []) (hchain : ms.IsChain fun m₁ m₂ ↦ m₁.headVertex = m₂.tailVertex)
    (hclosed : ∀ m₁ ∈ ms.head?, ∀ m₂ ∈ ms.getLast?, m₂.headVertex = m₁.tailVertex) :
    (ms.map P1Map.headVertex).Perm (ms.map P1Map.tailVertex) := by
  cases ms with
  | nil => exact False.elim (hne rfl)
  | cons m ms =>
    have hrot : ∀ (a : G.P1Map) (as : List G.P1Map),
        (a :: as).IsChain (fun m₁ m₂ ↦ m₁.headVertex = m₂.tailVertex) →
        ((a :: as).map P1Map.headVertex) =
          as.map P1Map.tailVertex ++ [((a :: as).getLast (List.cons_ne_nil a as)).headVertex] := by
      intro a as
      induction as generalizing a with
      | nil => intro _; simp
      | cons b bs ihb =>
        intro hc
        have hab : a.headVertex = b.tailVertex := (List.isChain_cons_cons.mp hc).1
        have hrec := ihb b (List.isChain_cons_cons.mp hc).2
        simp only [List.map_cons, List.getLast_cons (List.cons_ne_nil b bs), hab] at hrec ⊢
        rw [hrec, List.cons_append]
    have hmem : (m :: ms).getLast (List.cons_ne_nil m ms) ∈ (m :: ms).getLast? := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil m ms)]
      exact Option.mem_some_iff.mpr rfl
    rw [hrot m ms hchain, hclosed m (by simp) _ hmem]
    simp

/-- A *directed path* in an oriented hypergraph `G`, given by a starting vertex `start : V` and a
vertex-chained list `steps : List G.P1Map` of adjacency $P_1$-maps with distinct vertices and
distinct hyperedges. -/
@[ext]
structure DirectedPath (G : SignedIncidenceHypergraph V E I) where
  /-- Starting vertex of the directed path. -/
  start : V
  /-- Sequence of $P_1$-steps along the directed path. -/
  steps : List G.P1Map
  /-- Any nonempty path begins its first $P_1$-step at `start`. -/
  head_tailVertex : ∀ m ∈ steps.head?, m.tailVertex = start
  /-- Consecutive $P_1$-steps match terminal and initial vertices. -/
  chain_vertex : steps.IsChain fun m₁ m₂ ↦ m₁.headVertex = m₂.tailVertex
  /-- Every $P_1$-step in the path is an adjacency (`tailInc ≠ headInc`). -/
  adj_steps : ∀ m ∈ steps, m.IsAdjacency
  /-- All vertices visited along the path are distinct. -/
  nodup_vertices : (start :: steps.map P1Map.headVertex).Nodup
  /-- All hyperedges traversed along the path are distinct. -/
  nodup_edges : (steps.map P1Map.edge).Nodup

namespace DirectedPath

/-- Number of $P_1$-steps in a directed path. -/
def length {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : ℕ := p.steps.length

/-- Terminal vertex reached at the end of a directed path (`p.start` when empty). -/
def endVertex {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : V :=
  (p.steps.getLast?.map P1Map.headVertex).getD p.start

/-- Full list of vertices `[v₀, v₁, ..., vₖ]` visited by a directed path. -/
def vertexSeq {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : List V :=
  p.start :: p.steps.map P1Map.headVertex

/-- List of hyperedges traversed by a directed path. -/
def edgeSeq {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : List E :=
  p.steps.map P1Map.edge

/-- Flattened list of incidences `[i₁, j₁, ..., iₖ, jₖ]` along a directed path. -/
def incSeq {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : List I :=
    P1Map.incSeq p.steps

/-- Multiplicative sign `(p.steps.map P1Map.stepSign).prod : ℤˣ` of a directed path. -/
def sign {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : ℤˣ :=
  (p.steps.map P1Map.stepSign).prod

/-- Trivial zero-step directed path at a vertex `v`. -/
def nil (G : SignedIncidenceHypergraph V E I) (v : V) : G.DirectedPath where
  start := v
  steps := []
  head_tailVertex _ h := by simp at h
  chain_vertex := List.isChain_nil
  adj_steps _ h := by simp at h
  nodup_vertices := by simp
  nodup_edges := by simp

/-- Single-step directed path formed from an adjacency $P_1$-map with distinct endpoints. -/
def single {G : SignedIncidenceHypergraph V E I} (m : G.P1Map)
    (hadj : m.IsAdjacency) (hne : m.tailVertex ≠ m.headVertex) : G.DirectedPath where
  start := m.tailVertex
  steps := [m]
  head_tailVertex _ hm := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hm
    rw [hm]
  chain_vertex := List.isChain_singleton m
  adj_steps _ hm := by simp only [List.mem_singleton] at hm; exact hm ▸ hadj
  nodup_vertices := by simp [hne]
  nodup_edges := by simp

/-- Reversed directed path running from `p.endVertex` back to `p.start`. -/
def rev {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : G.DirectedPath where
  start := p.endVertex
  steps := (p.steps.map P1Map.rev).reverse
  head_tailVertex m hm := by
    rw [List.head?_reverse, List.getLast?_map] at hm
    cases hlast : p.steps.getLast? with
    | none => simp [hlast] at hm
    | some x =>
      rw [hlast] at hm
      simp only [Option.map_some, Option.mem_some_iff] at hm
      subst hm
      simp [endVertex, hlast]
  chain_vertex := by
    rw [List.isChain_reverse, List.isChain_map]
    exact p.chain_vertex.imp fun _ _ h ↦ h.symm
  adj_steps m hm := by
    rw [List.mem_reverse, List.mem_map] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    exact (P1Map.isAdjacency_rev m').mpr (p.adj_steps m' hm')
  nodup_vertices := by
    dsimp only [endVertex]
    rw [rev_vertexSeq_aux p.head_tailVertex p.chain_vertex]
    exact List.nodup_reverse.mpr p.nodup_vertices
  nodup_edges := by
    have heq : ((p.steps.map P1Map.rev).reverse).map P1Map.edge =
        (p.steps.map P1Map.edge).reverse := by
      simp [List.map_reverse, Function.comp_def]
    rw [heq]
    exact List.nodup_reverse.mpr p.nodup_edges

/-- Every directed path traverses pairwise distinct incidences in `p.incSeq`. -/
theorem nodup_incSeq {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) : p.incSeq.Nodup :=
  nodup_incSeq_of_steps p.adj_steps p.nodup_edges

/-- Reversing a directed path preserves its multiplicative sign. -/
@[simp, grind =] theorem sign_rev {G : SignedIncidenceHypergraph V E I} (p : G.DirectedPath) :
    p.rev.sign = p.sign := by
  dsimp only [sign, rev]
  rw [List.map_reverse, List.prod_reverse, List.map_map]
  simp [Function.comp_def]

end DirectedPath

/-- A *directed circle* (simple closed cycle) in an oriented hypergraph `G`, given by a nonempty
closed vertex-chained list `steps : List G.P1Map` of adjacency $P_1$-maps with distinct vertices
and distinct hyperedges. -/
@[ext]
structure DirectedCircle (G : SignedIncidenceHypergraph V E I) where
  /-- Sequence of $P_1$-steps around the directed circle. -/
  steps : List G.P1Map
  /-- A circle has length at least `1`. -/
  nonempty_steps : steps ≠ []
  /-- Consecutive $P_1$-steps match terminal and initial vertices. -/
  chain_vertex : steps.IsChain fun m₁ m₂ ↦ m₁.headVertex = m₂.tailVertex
  /-- The terminal vertex of the final step equals the initial vertex of the first step. -/
  closed : ∀ m₁ ∈ steps.head?, ∀ m₂ ∈ steps.getLast?, m₂.headVertex = m₁.tailVertex
  /-- Every $P_1$-step in the circle is an adjacency (`tailInc ≠ headInc`). -/
  adj_steps : ∀ m ∈ steps, m.IsAdjacency
  /-- Base vertices `steps.map P1Map.tailVertex` visited around the circle are distinct. -/
  nodup_vertices : (steps.map P1Map.tailVertex).Nodup
  /-- Hyperedges traversed around the circle are distinct. -/
  nodup_edges : (steps.map P1Map.edge).Nodup

namespace DirectedCircle

/-- Number of $P_1$-steps in a directed circle. -/
def length {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) : ℕ := c.steps.length

/-- Base vertex of a directed circle. -/
def startVertex {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) : V :=
  (c.steps.head c.nonempty_steps).tailVertex

/-- Distinct base vertices visited around a directed circle. -/
def vertexSeq {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) : List V :=
  c.steps.map P1Map.tailVertex

/-- Distinct hyperedges traversed around a directed circle. -/
def edgeSeq {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) : List E :=
  c.steps.map P1Map.edge

/-- Flattened list of incidences `[i₁, j₁, ..., iₖ, jₖ]` around a directed circle. -/
def incSeq {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) : List I :=
  P1Map.incSeq c.steps

/-- Multiplicative sign `(c.steps.map P1Map.stepSign).prod : ℤˣ` of a directed circle. -/
def sign {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) : ℤˣ :=
  (c.steps.map P1Map.stepSign).prod

/-- Length-1 directed circle formed from a single loop $P_1$-map. -/
def ofLoop {G : SignedIncidenceHypergraph V E I} (m : G.P1Map) (h : m.IsLoop)
    : G.DirectedCircle where
  steps := [m]
  nonempty_steps := List.cons_ne_nil m []
  chain_vertex := List.isChain_singleton m
  closed _ h₁ _ h₂ := by
    simp only [List.head?_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq]
      at h₁ h₂
    rw [← h₂, ← h₁]
    exact h.2.symm
  adj_steps _ hm := by simp only [List.mem_singleton] at hm; exact hm ▸ h.1
  nodup_vertices := by simp
  nodup_edges := by simp

/-- Reversed directed circle traversing the same edges and vertices in the opposite orientation. -/
def rev {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) : G.DirectedCircle where
  steps := (c.steps.map P1Map.rev).reverse
  nonempty_steps := by simp [c.nonempty_steps]
  chain_vertex := by
    rw [List.isChain_reverse, List.isChain_map]
    exact c.chain_vertex.imp fun _ _ h ↦ h.symm
  closed m₁ hm₁ m₂ hm₂ := by
    rw [List.head?_reverse, List.getLast?_map] at hm₁
    rw [List.getLast?_reverse, List.head?_map] at hm₂
    cases hhead : c.steps.head? with
    | none => exact False.elim (c.nonempty_steps (List.head?_eq_none_iff.mp hhead))
    | some a =>
      cases hlast : c.steps.getLast? with
      | none => exact False.elim (c.nonempty_steps (List.getLast?_eq_none_iff.mp hlast))
      | some b =>
        rw [hlast] at hm₁; rw [hhead] at hm₂
        simp only [Option.map_some, Option.mem_some_iff] at hm₁ hm₂
        subst hm₁ hm₂
        exact (c.closed a hhead b hlast).symm
  adj_steps m hm := by
    rw [List.mem_reverse, List.mem_map] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    exact (P1Map.isAdjacency_rev m').mpr (c.adj_steps m' hm')
  nodup_vertices := by
    have heq : ((c.steps.map P1Map.rev).reverse).map P1Map.tailVertex =
        (c.steps.map P1Map.headVertex).reverse := by
      simp [List.map_reverse, Function.comp_def]
    rw [heq, List.nodup_reverse]
    exact (perm_headVertex_tailVertex_of_closed c.nonempty_steps c.chain_vertex
      c.closed).nodup_iff.mpr c.nodup_vertices
  nodup_edges := by
    have heq : ((c.steps.map P1Map.rev).reverse).map P1Map.edge =
        (c.steps.map P1Map.edge).reverse := by
      simp [List.map_reverse, Function.comp_def]
    rw [heq]
    exact List.nodup_reverse.mpr c.nodup_edges

/-- Every directed circle traverses pairwise distinct incidences in `c.incSeq`. -/
theorem nodup_incSeq {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle)
    : c.incSeq.Nodup :=
  nodup_incSeq_of_steps c.adj_steps c.nodup_edges

/-- Reversing a directed circle preserves its multiplicative sign. -/
@[simp, grind =] theorem sign_rev {G : SignedIncidenceHypergraph V E I} (c : G.DirectedCircle) :
    c.rev.sign = c.sign := by
  dsimp only [sign, rev]
  rw [List.map_reverse, List.prod_reverse, List.map_map]
  simp [Function.comp_def]

end DirectedCircle

/-- Alternating walk sign `(-1 : ℤ) ^ (l.length / 2) * ∏ i ∈ l, (G.sign i : ℤ)` associated to
an incidence sequence `l : List I`. -/
def asgn (G : SignedIncidenceHypergraph V E I) (l : List I) : ℤ :=
  (-1 : ℤ) ^ (l.length / 2) * (l.map fun i ↦ (G.sign i : ℤ)).prod

/-- Unfolding lemma for `SignedIncidenceHypergraph.asgn`. -/
theorem asgn_def (G : SignedIncidenceHypergraph V E I) (l : List I) :
    G.asgn l = (-1 : ℤ) ^ (l.length / 2) * (l.map fun i ↦ (G.sign i : ℤ)).prod := rfl

/-- `G.asgn [] = 1` on the empty incidence sequence. -/
@[simp, grind =] theorem asgn_nil (G : SignedIncidenceHypergraph V E I) : G.asgn [] = 1 := by
  simp [asgn_def]

/-- `G.asgn` evaluates on any sequence of $P_1$-maps to the product of `stepSign`. -/
theorem asgn_incSeq (G : SignedIncidenceHypergraph V E I) (ms : List G.P1Map) :
    G.asgn (P1Map.incSeq ms) = ((ms.map P1Map.stepSign).prod : ℤ) := by
  induction ms with
  | nil => simp [asgn_def]
  | cons m ms ih =>
    rw [asgn_def] at ih ⊢
    rw [P1Map.incSeq_cons, List.length_cons, List.length_cons, P1Map.incSeq_length]
    have hdiv : (2 * ms.length + 1 + 1) / 2 = ms.length + 1 := by omega
    rw [hdiv, pow_succ', List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.map_cons, List.prod_cons, Units.val_mul, P1Map.coe_stepSign]
    calc ((-1 : ℤ) * (-1 : ℤ) ^ ms.length) *
          ((G.sign m.tailInc : ℤ) * ((G.sign m.headInc : ℤ) *
            ((P1Map.incSeq ms).map fun i ↦ (G.sign i : ℤ)).prod))
        = (-((G.sign m.tailInc : ℤ) * (G.sign m.headInc : ℤ))) *
            ((-1 : ℤ) ^ ms.length * ((P1Map.incSeq ms).map fun i ↦ (G.sign i : ℤ)).prod) := by
          ring
      _ = (-((G.sign m.tailInc : ℤ) * (G.sign m.headInc : ℤ))) *
            ((ms.map P1Map.stepSign).prod : ℤ) := by
          rw [P1Map.incSeq_length, Nat.mul_div_right _ two_pos] at ih
          rw [ih]

/-- Evaluation of `asgn` along a directed path equals `(p.sign : ℤ)`. -/
@[simp, grind =] theorem DirectedPath.asgn_incSeq {G : SignedIncidenceHypergraph V E I}
    (p : G.DirectedPath) : G.asgn p.incSeq = (p.sign : ℤ) := G.asgn_incSeq p.steps

/-- Evaluation of `asgn` along a directed circle equals `(c.sign : ℤ)`. -/
@[simp, grind =] theorem DirectedCircle.asgn_incSeq {G : SignedIncidenceHypergraph V E I}
    (c : G.DirectedCircle) : G.asgn c.incSeq = (c.sign : ℤ) := G.asgn_incSeq c.steps

end PathsAndSigns

/-! ### Incidence, Laplacian, Degree, and Adjacency Matrices and Spectral Duality -/

section Matrices

variable {V E I : Type*}

/-- Integer incidence matrix `H(G) ∈ ℤ^{V × E}` whose `(v, e)` entry sums `(G.sign i : ℤ)` over
all incidences `i : I` with `G.port i = v` and `G.attach i = e`. -/
def incMatrix [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : Matrix V E ℤ :=
  Matrix.of fun v e ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.port i = v ∧ G.attach i = e), (G.sign i : ℤ)

/-- Unfolding lemma for `SignedIncidenceHypergraph.incMatrix`. -/
theorem incMatrix_def [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) :
    G.incMatrix = Matrix.of fun v e ↦
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.port i = v ∧ G.attach i = e), (G.sign i : ℤ) := rfl

/-- Entrywise evaluation of `SignedIncidenceHypergraph.incMatrix`. -/
@[simp, grind =] theorem incMatrix_apply [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (v : V) (e : E) :
    G.incMatrix v e =
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.port i = v ∧ G.attach i = e), (G.sign i : ℤ) := rfl

/-- Transpose duality for incidence matrices: `G.dual.incMatrix = G.incMatrixᵀ`. -/
@[simp, grind =] theorem incMatrix_dual [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : G.dual.incMatrix = G.incMatrixᵀ := by
  ext e v
  rw [incMatrix_apply, Matrix.transpose_apply, incMatrix_apply]
  congr 1; ext i; simp [and_comm]

/-- Kirchhoff Laplacian matrix `L(G) = H(G) H(G)ᵀ ∈ ℤ^{V × V}` of an oriented hypergraph `G`. -/
def laplacian [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : Matrix V V ℤ :=
  G.incMatrix * G.incMatrixᵀ

/-- Unfolding lemma for `SignedIncidenceHypergraph.laplacian`. -/
theorem laplacian_def [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : G.laplacian = G.incMatrix * G.incMatrixᵀ := rfl

/-- Entrywise inner-product expansion of `SignedIncidenceHypergraph.laplacian`. -/
theorem laplacian_apply [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (u v : V) :
    G.laplacian u v = ∑ e : E, G.incMatrix u e * G.incMatrix v e := by
  rw [laplacian_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

/-- Symmetry of `SignedIncidenceHypergraph.laplacian`. -/
theorem isSymm_laplacian [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : G.laplacian.IsSymm := by
  rw [Matrix.IsSymm, laplacian_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Dual Laplacian factorization `G.dual.laplacian = G.incMatrixᵀ * G.incMatrix`. -/
theorem dual_laplacian_eq [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : G.dual.laplacian = G.incMatrixᵀ * G.incMatrix := by
  rw [laplacian_def, incMatrix_dual, Matrix.transpose_transpose]

private theorem laplacian_apply_eq_sum_pair [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) (u v : V) :
    G.laplacian u v =
      ∑ p ∈ @Finset.filter (I × I)
        (fun p ↦ G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = G.attach p.2)
        (Classical.decPred _) Finset.univ,
        (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) := by
  classical
  rw [G.laplacian_apply u v]
  have hprod : ∀ e : E, G.incMatrix u e * G.incMatrix v e = ∑ p : I × I,
      if G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = e ∧ G.attach p.2 = e
      then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0 := fun e ↦ by
    rw [incMatrix_apply, incMatrix_apply, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> first | (exfalso; tauto) | simp [*]
  simp_rw [hprod]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = G.attach p.2
  · have heq : ∀ e : E,
        (if G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = e ∧ G.attach p.2 = e
         then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0) =
        if e = G.attach p.1 then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0 := fun e ↦ by
      by_cases he : e = G.attach p.1
      · subst he; simp [hp]
      · simp [he, Ne.symm he]
    simp_rw [heq, Finset.sum_ite_eq']
    simp [hp]
  · simp only [hp, ite_false]
    exact Finset.sum_eq_zero fun e _ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hp ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.symm⟩)

/-- Negated Laplacian entry `-G.laplacian u v` equals the sum of `m.stepSign` over all $P_1$-maps
`m : G.P1Map` from `u` to `v`. -/
theorem neg_laplacian_apply_eq_sum_p1Map [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) (u v : V) :
    -G.laplacian u v =
      ∑ m : G.P1Map with m.tailVertex = u ∧ m.headVertex = v, (m.stepSign : ℤ) := by
  classical
  rw [G.laplacian_apply_eq_sum_pair u v, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun p hp ↦ (⟨p.1, p.2, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2.2.2⟩ :
      G.P1Map))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun m hm ↦ ?_) (fun p hp ↦ ?_)
  · have h' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, h'.2.1⟩
  · exact Prod.ext (congrArg P1Map.tailInc h) (congrArg P1Map.headInc h)
  · have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨(m.tailInc, m.headInc), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, hm'.1, hm'.2, m.attach_eq⟩, rfl⟩
  · exact (P1Map.coe_stepSign
      ⟨p.1, p.2, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2.2.2⟩).symm

/-- Diagonal vertex-degree matrix `D(G) = diag(vertexDegree) ∈ ℤ^{V × V}`. -/
def degreeMatrix [Fintype I] [DecidableEq V] (G : SignedIncidenceHypergraph V E I) : Matrix V V ℤ :=
  Matrix.diagonal fun v ↦ (G.vertexDegree v : ℤ)

/-- Unfolding lemma for `SignedIncidenceHypergraph.degreeMatrix`. -/
theorem degreeMatrix_def [Fintype I] [DecidableEq V] (G : SignedIncidenceHypergraph V E I) :
    G.degreeMatrix = Matrix.diagonal fun v ↦ (G.vertexDegree v : ℤ) := rfl

/-- Diagonal entry of `SignedIncidenceHypergraph.degreeMatrix`. -/
@[simp, grind =] theorem degreeMatrix_apply_self [Fintype I] [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) (v : V) : G.degreeMatrix v v = (G.vertexDegree v : ℤ) :=
  Matrix.diagonal_apply_eq _ v

/-- Off-diagonal entry of `SignedIncidenceHypergraph.degreeMatrix`. -/
theorem degreeMatrix_apply_ne [Fintype I] [DecidableEq V] (G : SignedIncidenceHypergraph V E I)
    {u v : V} (h : u ≠ v) : G.degreeMatrix u v = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Symmetry of `SignedIncidenceHypergraph.degreeMatrix`. -/
theorem isSymm_degreeMatrix [Fintype I] [DecidableEq V] (G : SignedIncidenceHypergraph V E I) :
    G.degreeMatrix.IsSymm := Matrix.isSymm_diagonal _

/-- Adjacency matrix `A(G) ∈ ℤ^{V × V}` summing `-(σ(i) * σ(j))` over all non-backstep
incidences `i ≠ j` with `G.port i = u`, `G.port j = v`, and `G.attach i = G.attach j`. -/
noncomputable def adjMatrix [Fintype I] (G : SignedIncidenceHypergraph V E I) : Matrix V V ℤ :=
  Matrix.of fun u v ↦
    ∑ p ∈ @Finset.filter (I × I)
      (fun p ↦ p.1 ≠ p.2 ∧ G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = G.attach p.2)
      (Classical.decPred _) Finset.univ,
      -((G.sign p.1 : ℤ) * (G.sign p.2 : ℤ))

/-- Unfolding lemma for `SignedIncidenceHypergraph.adjMatrix`. -/
theorem adjMatrix_def [Fintype I] (G : SignedIncidenceHypergraph V E I) :
    G.adjMatrix = Matrix.of fun u v ↦
      ∑ p ∈ @Finset.filter (I × I)
        (fun p ↦ p.1 ≠ p.2 ∧ G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = G.attach p.2)
        (Classical.decPred _) Finset.univ,
        -((G.sign p.1 : ℤ) * (G.sign p.2 : ℤ)) := rfl

/-- Entrywise evaluation of `SignedIncidenceHypergraph.adjMatrix` with decidable incidence
equality. -/
@[simp, grind =]
theorem adjMatrix_apply [Fintype I] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    (G : SignedIncidenceHypergraph V E I) (u v : V) :
    G.adjMatrix u v =
      ∑ p ∈ Finset.univ.filter
        (fun p : I × I ↦
          p.1 ≠ p.2 ∧ G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = G.attach p.2),
        -((G.sign p.1 : ℤ) * (G.sign p.2 : ℤ)) := by
  rw [adjMatrix_def, Matrix.of_apply]
  exact congrArg (Finset.sum · _) (Finset.filter_congr_decidable ..)

/-- Entrywise $P_1$-adjacency expansion of `SignedIncidenceHypergraph.adjMatrix`. -/
theorem adjMatrix_apply_eq_sum_p1Map [Fintype I] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    (G : SignedIncidenceHypergraph V E I) (u v : V) :
    G.adjMatrix u v =
      ∑ m : G.P1Map with m.IsAdjacency ∧ m.tailVertex = u ∧ m.headVertex = v,
        (m.stepSign : ℤ) := by
  rw [G.adjMatrix_apply u v]
  refine Finset.sum_bij
    (fun p hp ↦ (⟨p.1, p.2, (Finset.mem_filter.mp hp).2.2.2.2⟩ : G.P1Map))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun m hm ↦ ?_) (fun p hp ↦ ?_)
  · have h' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, h'.2.1, h'.2.2.1⟩
  · exact Prod.ext (congrArg P1Map.tailInc h) (congrArg P1Map.headInc h)
  · have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨(m.tailInc, m.headInc),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1, hm'.2.1, hm'.2.2, m.attach_eq⟩, rfl⟩
  · exact (P1Map.coe_stepSign ⟨p.1, p.2, (Finset.mem_filter.mp hp).2.2.2.2⟩).symm

/-- Symmetry of `SignedIncidenceHypergraph.adjMatrix`. -/
theorem isSymm_adjMatrix [Fintype I] (G : SignedIncidenceHypergraph V E I)
    : G.adjMatrix.IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, adjMatrix_def, Matrix.of_apply]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ by rw [mul_comm])
  · have h' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, h'.1.symm, h'.2.2.1, h'.2.1, h'.2.2.2.symm⟩
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · have h' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
    exact ⟨(p.2, p.1), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, h'.1.symm, h'.2.2.1, h'.2.1, h'.2.2.2.symm⟩, rfl⟩

/-- Degree-adjacency decomposition of the Kirchhoff Laplacian: `G.laplacian = G.degreeMatrix -
G.adjMatrix` for every finite oriented hypergraph. -/
theorem laplacian_eq_degreeMatrix_sub_adjMatrix [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) :
    G.laplacian = G.degreeMatrix - G.adjMatrix := by
  classical
  ext u v
  rw [Matrix.sub_apply, G.laplacian_apply_eq_sum_pair u v, adjMatrix_def, Matrix.of_apply]
  let P : I × I → Prop :=
    fun p ↦ G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = G.attach p.2
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (I × I))
    (fun p : I × I ↦ p.1 = p.2)
    (fun p : I × I ↦ if P p then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0)
  have hL :
      ∑ p ∈ @Finset.filter (I × I) P (Classical.decPred _) Finset.univ,
        (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) =
      ∑ p : I × I, if P p then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [P]
  rw [hL, ← hsplit]
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : I × I ↦ p.1 = p.2),
        (if P p then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0) =
      G.degreeMatrix u v := by
    have hsum_i :
        ∑ p ∈ Finset.univ.filter (fun p : I × I ↦ p.1 = p.2),
          (if P p then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0) =
        ∑ i : I, if G.port i = u ∧ G.port i = v then (1 : ℤ) else 0 := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans
          (heq.trans (Finset.mem_filter.mp hp₂).2)))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp ↦ ?_)
      have hpeq := (Finset.mem_filter.mp hp).2
      have h1 : (G.sign p.1 : ℤ) * (G.sign p.1 : ℤ) = 1 := by
        rcases Int.units_eq_one_or (G.sign p.1) with hs | hs <;> simp [hs]
      by_cases hpuv : G.port p.1 = u ∧ G.port p.1 = v
      · have hP : P p := ⟨hpuv.1, hpeq ▸ hpuv.2, hpeq ▸ rfl⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h,
          ite_eq_left_iff.mpr fun h ↦ absurd hpuv h, ← hpeq, h1]
      · have hnP : ¬ P p := fun hP ↦ hpuv ⟨hP.1, hpeq ▸ hP.2.1⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnP,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpuv]
    rw [hsum_i]
    by_cases huv : u = v
    · subst huv
      rw [G.degreeMatrix_apply_self u, vertexDegree_def, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    · rw [G.degreeMatrix_apply_ne huv]
      exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (huv (h.1.symm.trans h.2))
  have hoff :
      ∑ p ∈ Finset.univ.filter (fun p : I × I ↦ ¬ p.1 = p.2),
        (if P p then (G.sign p.1 : ℤ) * (G.sign p.2 : ℤ) else 0) =
      -∑ p ∈ @Finset.filter (I × I)
        (fun p ↦ p.1 ≠ p.2 ∧ G.port p.1 = u ∧ G.port p.2 = v ∧ G.attach p.1 = G.attach p.2)
        (Classical.decPred _) Finset.univ,
        -((G.sign p.1 : ℤ) * (G.sign p.2 : ℤ)) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hne : p.1 = p.2
    · simp [hne]
    · by_cases hP : P p
      · have hcond : p.1 ≠ p.2 ∧ G.port p.1 = u ∧ G.port p.2 = v ∧
            G.attach p.1 = G.attach p.2 := ⟨hne, hP⟩
        simp [hne, hP, hcond]
      · simp [hne, P] at hP ⊢
  rw [hdiag, hoff, sub_eq_add_neg]

/-- **Spectral duality for Laplacian characteristic polynomials**:
`X ^ |E| * charpoly(L(G)) = X ^ |V| * charpoly(L(G.dual))`. -/
theorem charpoly_laplacian_dual [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] (G : SignedIncidenceHypergraph V E I) :
    Polynomial.X ^ Fintype.card E * G.laplacian.charpoly =
      Polynomial.X ^ Fintype.card V * G.dual.laplacian.charpoly := by
  rw [laplacian_def, G.dual_laplacian_eq]
  exact Matrix.charpoly_mul_comm' G.incMatrix G.incMatrixᵀ

/-- Canonical realization of any integer matrix `H : Matrix V E ℤ` as an oriented hypergraph
on `V` and `E` with incidence type `Σ p : V × E, Fin (H p.1 p.2).natAbs`. -/
def ofIntMatrix (H : Matrix V E ℤ) :
    SignedIncidenceHypergraph V E (Σ p : V × E, Fin (H p.1 p.2).natAbs) where
  port x := x.1.1
  attach x := x.1.2
  sign x := if 0 ≤ H x.1.1 x.1.2 then 1 else -1

/-- Vertex attachment map of `SignedIncidenceHypergraph.ofIntMatrix`. -/
@[simp, grind =] theorem ofIntMatrix_port (H : Matrix V E ℤ)
    (x : Σ p : V × E, Fin (H p.1 p.2).natAbs) : (ofIntMatrix H).port x = x.1.1 := rfl

/-- Hyperedge attachment map of `SignedIncidenceHypergraph.ofIntMatrix`. -/
@[simp, grind =] theorem ofIntMatrix_attach (H : Matrix V E ℤ)
    (x : Σ p : V × E, Fin (H p.1 p.2).natAbs) : (ofIntMatrix H).attach x = x.1.2 := rfl

/-- Incidence sign map of `SignedIncidenceHypergraph.ofIntMatrix`. -/
@[simp, grind =] theorem ofIntMatrix_sign (H : Matrix V E ℤ)
    (x : Σ p : V × E, Fin (H p.1 p.2).natAbs) :
    (ofIntMatrix H).sign x = if 0 ≤ H x.1.1 x.1.2 then 1 else -1 := rfl

/-- The incidence matrix of `SignedIncidenceHypergraph.ofIntMatrix H` recovers `H` identically. -/
@[simp, grind =] theorem ofIntMatrix_incMatrix [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (H : Matrix V E ℤ) : (ofIntMatrix H).incMatrix = H := by
  ext v e
  rw [incMatrix_apply, Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [ofIntMatrix_port, ofIntMatrix_attach, ofIntMatrix_sign]
  rw [Finset.sum_eq_single v (fun x _ hxv ↦ by simp [hxv]) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
  rw [Finset.sum_eq_single e (fun y _ hye ↦ by simp [hye]) (fun he ↦ absurd (Finset.mem_univ e) he)]
  simp only [and_self, ite_true]
  trans ((H v e).natAbs : ℤ) * (if 0 ≤ H v e then 1 else -1)
  · simp; split_ifs <;> simp
  · split_ifs with hnonneg
    · simp [Int.natAbs_of_nonneg hnonneg]
    · simp [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg)]

end Matrices

/-! ### Bridge to `IncidenceWeightedHypergraph` and Concrete `Fin` Witnesses -/

section Bridge

variable {V E I : Type*}

private theorem incMatrix_ne_zero_iff_of_isIncidenceSimple [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
    (v : V) (e : E) :
    G.incMatrix v e ≠ 0 ↔ ∃ i, G.port i = v ∧ G.attach i = e := by
  rw [G.incMatrix_apply v e]
  let S := Finset.univ.filter fun i : I ↦ G.port i = v ∧ G.attach i = e
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h v e) with h0 | h1
  · have hS : S = ∅ := Finset.card_eq_zero.mp h0
    change (∑ i ∈ S, (G.sign i : ℤ)) ≠ 0 ↔ ∃ i, G.port i = v ∧ G.attach i = e
    rw [hS, Finset.sum_empty]
    refine ⟨fun hne ↦ False.elim (hne rfl), fun ⟨i, hi⟩ ↦ ?_⟩
    have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hS] at him
    exact False.elim (Finset.notMem_empty _ him)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hS : S = {i} := hi
    have him : i ∈ S := by rw [hS]; exact Finset.mem_singleton_self i
    have hip : G.port i = v ∧ G.attach i = e := (Finset.mem_filter.mp him).2
    change (∑ j ∈ S, (G.sign j : ℤ)) ≠ 0 ↔ ∃ j, G.port j = v ∧ G.attach j = e
    rw [hS, Finset.sum_singleton]
    exact ⟨fun _ ↦ ⟨i, hip⟩, fun _ ↦ Units.ne_zero _⟩

/-- Canonical embedding of an incidence-simple oriented hypergraph `G` into
`IncidenceWeightedHypergraph V E` with incidence relation `∃ i, G.port i = v ∧ G.attach i = e`
and integer-cast weights `(G.incMatrix v e : ℝ)`. -/
def toIncidenceWeightedHypergraph [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (h : G.IsIncidenceSimple) :
    IncidenceWeightedHypergraph V E where
  inc v e := ∃ i, G.port i = v ∧ G.attach i = e
  weight v e := (G.incMatrix v e : ℝ)
  weight_ne_zero_iff v e := by
    rw [Int.cast_ne_zero]
    exact incMatrix_ne_zero_iff_of_isIncidenceSimple h v e

/-- Incidence characterization of `G.toIncidenceWeightedHypergraph h`. -/
@[simp, grind =] theorem toIncidenceWeightedHypergraph_inc [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
    (v : V) (e : E) :
    (G.toIncidenceWeightedHypergraph h).inc v e ↔ ∃ i, G.port i = v ∧ G.attach i = e := Iff.rfl

/-- Incidence weight evaluation of `G.toIncidenceWeightedHypergraph h`. -/
@[simp, grind =] theorem toIncidenceWeightedHypergraph_weight [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
    (v : V) (e : E) :
    (G.toIncidenceWeightedHypergraph h).weight v e = (G.incMatrix v e : ℝ) := rfl

/-- Every incidence weight of `G.toIncidenceWeightedHypergraph h` lies in `{-1, 0, 1}`. -/
theorem toIncidenceWeightedHypergraph_weight_mem [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple) (v : V) (e : E) :
    (G.toIncidenceWeightedHypergraph h).weight v e ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [toIncidenceWeightedHypergraph_weight, G.incMatrix_apply v e]
  let S := Finset.univ.filter fun i : I ↦ G.port i = v ∧ G.attach i = e
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h v e) with h0 | h1
  · have hS : S = ∅ := Finset.card_eq_zero.mp h0
    change (((∑ j ∈ S, (G.sign j : ℤ) : ℤ) : ℝ)) ∈ ({-1, 0, 1} : Set ℝ)
    rw [hS, Finset.sum_empty, Int.cast_zero]
    simp
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    change (((∑ j ∈ S, (G.sign j : ℤ) : ℤ) : ℝ)) ∈ ({-1, 0, 1} : Set ℝ)
    rw [show S = {i} from hi, Finset.sum_singleton]
    rcases Int.units_eq_one_or (G.sign i) with hs | hs <;> simp [hs]

/-- Incidence matrix agreement `(G.toIncidenceWeightedHypergraph h).incMatrix =
G.incMatrix.map Int.cast`. -/
theorem toIncidenceWeightedHypergraph_incMatrix [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple) :
    (G.toIncidenceWeightedHypergraph h).incMatrix = G.incMatrix.map Int.cast := by
  ext v e
  rw [IncidenceWeightedHypergraph.incMatrix_apply, Matrix.map_apply,
    toIncidenceWeightedHypergraph_weight]

/-- Kirchhoff Laplacian agreement `(G.toIncidenceWeightedHypergraph h).kirchhoffLaplacian =
G.laplacian.map Int.cast`. -/
theorem toIncidenceWeightedHypergraph_kirchhoffLaplacian [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
      :
    (G.toIncidenceWeightedHypergraph h).kirchhoffLaplacian = G.laplacian.map Int.cast := by
  rw [IncidenceWeightedHypergraph.kirchhoffLaplacian_eq_incMatrix_mul_transpose,
    toIncidenceWeightedHypergraph_incMatrix]
  ext u v
  rw [Matrix.mul_apply, Matrix.map_apply, G.laplacian_apply u v]
  simp only [Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

private theorem card_filter_exists_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (g : α → Prop) [DecidablePred g]
    (hinj : ∀ a₁ a₂, g a₁ → g a₂ → f a₁ = f a₂ → a₁ = a₂) :
    #(Finset.univ.filter fun b : β ↦ ∃ a : α, g a ∧ f a = b) =
      #(Finset.univ.filter g) := by
  classical
  refine Finset.card_bij
    (fun b hb ↦ ((Finset.mem_filter.mp hb).2 : ∃ a, g a ∧ f a = b).choose)
    (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hb).2 : ∃ a, g a ∧ f a = b).choose_spec.1⟩)
    (fun b₁ hb₁ b₂ hb₂ heq ↦ by
      have h₁ := ((Finset.mem_filter.mp hb₁).2 : ∃ a, g a ∧ f a = b₁).choose_spec.2
      have h₂ := ((Finset.mem_filter.mp hb₂).2 : ∃ a, g a ∧ f a = b₂).choose_spec.2
      rw [← h₁, ← h₂, heq])
    (fun a ha ↦ by
      have hga : g a := (Finset.mem_filter.mp ha).2
      have hmem : f a ∈ Finset.univ.filter (fun b ↦ ∃ a', g a' ∧ f a' = b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hga, rfl⟩
      refine ⟨f a, hmem, ?_⟩
      have hspec := ((Finset.mem_filter.mp hmem).2 : ∃ a', g a' ∧ f a' = f a).choose_spec
      exact hinj _ a hspec.1 hga hspec.2)

/-- Vertex degree agreement `(G.toIncidenceWeightedHypergraph h).deg v = G.vertexDegree v`. -/
theorem toIncidenceWeightedHypergraph_deg [Finite E] [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
    (v : V) : (G.toIncidenceWeightedHypergraph h).deg v = G.vertexDegree v := by
  let _ := Fintype.ofFinite E
  classical
  rw [IncidenceHypergraph.deg_eq_card_filter, G.vertexDegree_def v]
  simpa only [toIncidenceWeightedHypergraph_inc] using
    card_filter_exists_eq G.attach (fun i ↦ G.port i = v)
      fun _ _ h₁ h₂ ha ↦ h.eq_of_port_eq_of_attach_eq (h₁.trans h₂.symm) ha

/-- Hyperedge size agreement `(G.toIncidenceWeightedHypergraph h).edgeSize e = G.edgeSize e`. -/
theorem toIncidenceWeightedHypergraph_edgeSize [Finite V] [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
    (e : E) : (G.toIncidenceWeightedHypergraph h).edgeSize e = G.edgeSize e := by
  let _ := Fintype.ofFinite V
  classical
  rw [IncidenceHypergraph.edgeSize_eq_card_filter, G.edgeSize_def e]
  simpa only [toIncidenceWeightedHypergraph_inc, and_comm] using
    card_filter_exists_eq G.port (fun i ↦ G.attach i = e)
      fun _ _ h₁ h₂ hp ↦ h.eq_of_port_eq_of_attach_eq hp (h₁.trans h₂.symm)

/-- Vertex magnitude agreement `(G.toIncidenceWeightedHypergraph h).mag v =
(G.vertexDegree v : ℝ)`. -/
theorem toIncidenceWeightedHypergraph_mag [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
    (v : V) : (G.toIncidenceWeightedHypergraph h).mag v = (G.vertexDegree v : ℝ) := by
  rw [(G.toIncidenceWeightedHypergraph h).mag_eq_deg_of_mem_unitSigned
    (G.toIncidenceWeightedHypergraph_weight_mem h), G.toIncidenceWeightedHypergraph_deg h v]

/-- Hyperedge effect agreement `(G.toIncidenceWeightedHypergraph h).eff e =
(G.edgeSize e : ℝ)`. -/
theorem toIncidenceWeightedHypergraph_eff [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
    (e : E) : (G.toIncidenceWeightedHypergraph h).eff e = (G.edgeSize e : ℝ) := by
  rw [(G.toIncidenceWeightedHypergraph h).eff_eq_edgeSize_of_mem_unitSigned
    (G.toIncidenceWeightedHypergraph_weight_mem h),
    G.toIncidenceWeightedHypergraph_edgeSize h e]

/-- Adjacency matrix agreement `(G.toIncidenceWeightedHypergraph h).adjMatrix =
G.adjMatrix.map Int.cast`. -/
theorem toIncidenceWeightedHypergraph_adjMatrix [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} (h : G.IsIncidenceSimple)
      :
    (G.toIncidenceWeightedHypergraph h).adjMatrix = G.adjMatrix.map Int.cast := by
  have hK := G.toIncidenceWeightedHypergraph_kirchhoffLaplacian h
  rw [IncidenceWeightedHypergraph.kirchhoffLaplacian_def,
    G.laplacian_eq_degreeMatrix_sub_adjMatrix] at hK
  have hM : (G.toIncidenceWeightedHypergraph h).magMatrix = G.degreeMatrix.map Int.cast := by
    ext u v
    by_cases huv : u = v
    · subst huv
      rw [IncidenceWeightedHypergraph.magMatrix_apply_self, Matrix.map_apply,
        G.degreeMatrix_apply_self, G.toIncidenceWeightedHypergraph_mag h u, Int.cast_natCast]
    · rw [IncidenceWeightedHypergraph.magMatrix_def, Matrix.diagonal_apply_ne _ huv,
        Matrix.map_apply, G.degreeMatrix_apply_ne huv, Int.cast_zero]
  ext u v
  have hKuv := congrFun (congrFun hK u) v
  have hMuv := congrFun (congrFun hM u) v
  rw [Matrix.sub_apply] at hKuv
  simp only [Matrix.map_apply, Matrix.sub_apply, Int.cast_sub] at hKuv hMuv
  rw [Matrix.map_apply]
  linarith

end Bridge

/-! ### Concrete `Fin` Witnesses -/

section Witnesses

/-- Explicit `4 × 5` bidirected, incidence-simple oriented hypergraph realizing the diamond graph
`K_4 - e` on `Fin 4` with `5` edges (`Fin 5`) and `10` incidences (`Fin 10`). -/
def diamondWitness : SignedIncidenceHypergraph (Fin 4) (Fin 5) (Fin 10) where
  port i := match i with
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1
    | 5 => 2 | 6 => 1 | 7 => 3 | 8 => 2 | 9 => 3
  attach i := ⟨i.val / 2, by omega⟩
  sign i := if i.val % 2 = 0 then 1 else -1

/-- `diamondWitness` is bidirected (every edge has size `2`). -/
theorem diamondWitness_isBidirected : diamondWitness.IsBidirected := by
  intro e; fin_cases e <;> decide

/-- `diamondWitness` is incidence-simple. -/
theorem diamondWitness_isIncidenceSimple : diamondWitness.IsIncidenceSimple := by
  intro v e; fin_cases v <;> fin_cases e <;> decide

/-- Vertex degrees of `diamondWitness` are `(2, 3, 3, 2)`. -/
theorem diamondWitness_vertexDegree :
    diamondWitness.vertexDegree 0 = 2 ∧ diamondWitness.vertexDegree 1 = 3 ∧
      diamondWitness.vertexDegree 2 = 3 ∧ diamondWitness.vertexDegree 3 = 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Explicit Kirchhoff Laplacian matrix of `diamondWitness`. -/
theorem diamondWitness_laplacian :
    diamondWitness.laplacian = Matrix.of fun u v : Fin 4 ↦
      if u = v then (if u = 0 ∨ u = 3 then (2 : ℤ) else 3)
      else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 0 else -1 := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Explicit triangle directed circle `0 → 1 → 2 → 0` inside `diamondWitness`. -/
def diamondWitnessTriangle : diamondWitness.DirectedCircle where
  steps := [⟨0, 1, rfl⟩, ⟨4, 5, rfl⟩, ⟨3, 2, rfl⟩]
  nonempty_steps := by simp
  chain_vertex := by decide
  closed := by decide
  adj_steps := by decide
  nodup_vertices := by decide
  nodup_edges := by decide

/-- `diamondWitnessTriangle` has length `3`, positive sign `1`, and `asgn = 1`. -/
theorem diamondWitnessTriangle_sign :
    diamondWitnessTriangle.length = 3 ∧ diamondWitnessTriangle.sign = 1 ∧
      diamondWitness.asgn diamondWitnessTriangle.incSeq = 1 := by
  refine ⟨rfl, by decide, ?_⟩
  rw [diamondWitnessTriangle.asgn_incSeq]
  decide

/-- The `IncidenceWeightedHypergraph` bridge on `diamondWitness` preserves the Kirchhoff Laplacian
and satisfies the normalized-Laplacian spectral bound `λ_max(L) ≤ 2`. -/
theorem diamondWitness_bridge :
    let H := diamondWitness.toIncidenceWeightedHypergraph diamondWitness_isIncidenceSimple
    H.kirchhoffLaplacian = diamondWitness.laplacian.map Int.cast ∧
      H.isHermitian_normLaplacian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 := by
  intro H
  refine ⟨diamondWitness.toIncidenceWeightedHypergraph_kirchhoffLaplacian
    diamondWitness_isIncidenceSimple, ?_⟩
  have hmax : H.maxEdgeSize ≤ 2 := by
    rw [IncidenceHypergraph.maxEdgeSize_def]
    refine Finset.sup_le fun e _ ↦ ?_
    rw [diamondWitness.toIncidenceWeightedHypergraph_edgeSize
      diamondWitness_isIncidenceSimple e, diamondWitness_isBidirected e]
  exact H.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize.trans (by exact_mod_cast hmax)

/-- Explicit `2 × 2` integer matrix with entry `2` witnessing multi-incidence oriented
hypergraphs. -/
def multiArrowMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2
    else if i = 1 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- Canonical oriented hypergraph realizing `multiArrowMatrix` via `ofIntMatrix`. -/
def multiArrowWitness :
    SignedIncidenceHypergraph (Fin 2) (Fin 2)
      (Σ p : Fin 2 × Fin 2, Fin (multiArrowMatrix p.1 p.2).natAbs) :=
  ofIntMatrix multiArrowMatrix

/-- `multiArrowWitness` is not incidence-simple (pair `(0, 0)` carries `2` incidences). -/
theorem not_isIncidenceSimple_multiArrowWitness : ¬ multiArrowWitness.IsIncidenceSimple := by
  intro h
  have hfail : ¬ (Finset.univ.filter
      fun i ↦ multiArrowWitness.port i = 0 ∧ multiArrowWitness.attach i = 0).card ≤ 1 := by
    decide
  exact hfail (h 0 0)

/-- The incidence matrix of `multiArrowWitness` equals `multiArrowMatrix`. -/
theorem multiArrowWitness_incMatrix : multiArrowWitness.incMatrix = multiArrowMatrix :=
  ofIntMatrix_incMatrix multiArrowMatrix

/-- Explicit Laplacian matrix `[[4, -2], [-2, 2]]` and nonzero loop adjacency entry
`adjMatrix 0 0 = -2` of `multiArrowWitness`. -/
theorem multiArrowWitness_laplacian :
    multiArrowWitness.laplacian = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (4 : ℤ)
      else if i = 1 ∧ j = 1 then 2
      else -2) ∧
      multiArrowWitness.adjMatrix 0 0 = -2 := by
  have hL : multiArrowWitness.laplacian = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (4 : ℤ)
      else if i = 1 ∧ j = 1 then 2
      else -2 := by
    ext i j
    rw [laplacian_apply]
    simp_rw [multiArrowWitness_incMatrix]
    simp only [multiArrowMatrix, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hdeg : multiArrowWitness.vertexDegree 0 = 2 := by decide
  have hdec := congrFun (congrFun multiArrowWitness.laplacian_eq_degreeMatrix_sub_adjMatrix 0) 0
  rw [Matrix.sub_apply, multiArrowWitness.degreeMatrix_apply_self 0, hdeg] at hdec
  have h00 : multiArrowWitness.laplacian 0 0 = 4 := by rw [hL]; decide
  rw [h00] at hdec
  refine ⟨hL, ?_⟩
  omega

end Witnesses

end SignedIncidenceHypergraph
