module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Edge Blow-Ups, Vertex Splitting, and Apex–Turán Joins

This module develops four reusable extremal-graph-theory constructions under standard Lean axioms
for critical graphs and forbidden edge blow-ups (Simonovits 1974; Liu 2013; Yuan 2022):

1. **Subset minimum degree** (`SimpleGraph.minDegreeOn`): the minimum neighborhood cardinality
   `sInf ((fun v ↦ (G.neighborSet v).ncard) '' S)` over an arbitrary vertex subset `S : Set V`,
   together with attainment on nonempty subsets, lower-bound characterization, isomorphism
   invariance, and compatibility with `SimpleGraph.minDegree` on finite nonempty graphs.
2. **Edge blow-ups** (`SimpleGraph.edgeBlowUp`): for `r : ℕ`, the simple graph $G^r$ on
   `V ⊕ (G.edgeSet × Fin (r - 2))` obtained by replacing each edge of `G` with an $r$-clique
   sharing no new vertices across distinct edges, along with functorial lifts for induced
   embeddings, isomorphisms, and subgraph copies, embedded edge $r$-cliques, and preservation of
   $r$-colorability and chromatic number $\chi(G^r) = r$.
3. **Apex–Turán and independent–Turán joins** (`SimpleGraph.turanApexJoin`,
   `SimpleGraph.turanIndepJoin`): the extremal candidate graphs
   $H(n, p, q) = K_{q - 1} + T(n - (q - 1), p)$ and
   $H'(n, p, q) = \overline{K}_{q - 1} + T(n - (q - 1), p)$, their exact edge-count formulas
   `SimpleGraph.turanApexEdgeCount` and `SimpleGraph.turanIndepEdgeCount`, and their colorability
   bounds.
4. **Vertex splitting and blow-up embeddings into Turán joins** (`SimpleGraph.vertexSplit`):
   splitting every vertex in `U : Set V` into degree-$1$ copies indexed by its incident edges,
   preserving unsplit vertex degrees, edge cardinality, colorability, bipartiteness, and
   acyclicity while satisfying `G.vertexCoverNum ≤ (G.vertexSplit U).vertexCoverNum`, culminating
   in `SimpleGraph.edgeBlowUp_isContained_vertexSplit_join_turanGraph`: whenever `G` is finite
   and `(p - 1)`-colorable, $G^{p + 1}$ embeds into the join of `G.vertexSplit U` with a balanced
   `(p - 1)`-partite Turán graph `turanGraph ((p - 1) * N) (p - 1)`.

## Main declarations

- `SimpleGraph.minDegreeOn`, `SimpleGraph.minDegreeOn_le_ncard_neighborSet`,
  `SimpleGraph.minDegreeOn_le_degree`, `SimpleGraph.exists_mem_ncard_neighborSet_eq_minDegreeOn`,
  `SimpleGraph.le_minDegreeOn_iff`, `SimpleGraph.Iso.minDegreeOn_image`,
  `SimpleGraph.minDegreeOn_univ_eq_minDegree`
- `SimpleGraph.edgeBlowUp`, `SimpleGraph.Embedding.inlEdgeBlowUp`,
  `SimpleGraph.edgeBlowUpTwoIso`, `SimpleGraph.Iso.edgeBlowUpCongr`,
  `SimpleGraph.Embedding.edgeBlowUp`, `SimpleGraph.Copy.edgeBlowUp`,
  `SimpleGraph.IsContained.edgeBlowUp`, `SimpleGraph.edgeBlowUpCliqueEmbedding`,
  `SimpleGraph.Colorable.edgeBlowUp`, `SimpleGraph.chromaticNumber_edgeBlowUp`
- `SimpleGraph.turanApexJoin`, `SimpleGraph.turanIndepJoin`, `SimpleGraph.turanApexEdgeCount`,
  `SimpleGraph.turanIndepEdgeCount`, `SimpleGraph.card_turanApexJoin_verts`,
  `SimpleGraph.card_edgeFinset_turanApexJoin`, `SimpleGraph.card_edgeFinset_turanIndepJoin`,
  `SimpleGraph.turanApexEdgeCount_eq_turanIndepEdgeCount_add`,
  `SimpleGraph.colorable_turanIndepJoin`, `SimpleGraph.colorable_turanApexJoin`
- `SimpleGraph.VertexSplitVert`, `SimpleGraph.vertexSplitEndpointRel`,
  `SimpleGraph.vertexSplit`, `SimpleGraph.vertexSplitProj`, `SimpleGraph.vertexSplitProjHom`,
  `SimpleGraph.vertexSplitEmptyIso`, `SimpleGraph.ncard_neighborSet_vertexSplit_inr`,
  `SimpleGraph.ncard_neighborSet_vertexSplit_univ`, `SimpleGraph.vertexSplitNeighborEquivInl`,
  `SimpleGraph.ncard_neighborSet_vertexSplit_inl`, `SimpleGraph.exists_adj_vertexSplit`,
  `SimpleGraph.vertexSplitEdgeEquiv`, `SimpleGraph.ncard_edgeSet_vertexSplit`,
  `SimpleGraph.card_edgeFinset_vertexSplit`, `SimpleGraph.IsVertexCover.image_vertexSplitProj`,
  `SimpleGraph.vertexCoverNum_le_vertexCoverNum_vertexSplit`,
  `SimpleGraph.Colorable.vertexSplit`, `SimpleGraph.IsBipartite.vertexSplit`,
  `SimpleGraph.IsAcyclic.vertexSplit`,
  `SimpleGraph.edgeBlowUp_isContained_vertexSplit_join_turanGraph_of_le`,
  `SimpleGraph.edgeBlowUp_isContained_vertexSplit_join_turanGraph`

## References

* Cheng Chi, Long-Tu Yuan, *The Tur\'an number for the edge blow-up of trees: the missing case*,
  arXiv:2206.05162 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

private theorem sym2_out_mk_eq {α : Type*} (z : Sym2 α) :
    s((Quot.out z).1, (Quot.out z).2) = z :=
  Quot.out_eq z

/-! ### 1. Subset minimum degree -/

section MinDegreeOn

/-- The minimum degree `G.minDegreeOn S` of `G` over a vertex subset `S : Set V`, defined as the
infimum in `ℕ` of the neighborhood cardinalities `(G.neighborSet v).ncard` for `v ∈ S` (taking
value `0` when `S = ∅`). -/
noncomputable def minDegreeOn {V : Type*} (G : SimpleGraph V) (S : Set V) : ℕ :=
  sInf ((fun v ↦ (G.neighborSet v).ncard) '' S)

/-- Definitional unfolding of `SimpleGraph.minDegreeOn`. -/
theorem minDegreeOn_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.minDegreeOn S = sInf ((fun v ↦ (G.neighborSet v).ncard) '' S) := by
  rw [minDegreeOn]

@[simp]
theorem minDegreeOn_empty {V : Type*} (G : SimpleGraph V) : G.minDegreeOn ∅ = 0 := by
  simp [minDegreeOn]

@[simp]
theorem minDegreeOn_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    G.minDegreeOn {v} = (G.neighborSet v).ncard := by
  simp [minDegreeOn]

/-- Every vertex `v ∈ S` has neighborhood cardinality at least `G.minDegreeOn S`. -/
theorem minDegreeOn_le_ncard_neighborSet {V : Type*} (G : SimpleGraph V) {S : Set V} {v : V}
    (hv : v ∈ S) : G.minDegreeOn S ≤ (G.neighborSet v).ncard :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- Every vertex `v ∈ S` with finite neighborhood has `G.degree v` at least `G.minDegreeOn S`. -/
theorem minDegreeOn_le_degree {V : Type*} (G : SimpleGraph V) {S : Set V} {v : V}
    [Fintype (G.neighborSet v)] (hv : v ∈ S) : G.minDegreeOn S ≤ G.degree v := by
  have hcard : (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← card_neighborSet_eq_degree]
  exact hcard ▸ G.minDegreeOn_le_ncard_neighborSet hv

/-- On a nonempty subset `S`, `G.minDegreeOn S` is attained by some vertex `v ∈ S`. -/
theorem exists_mem_ncard_neighborSet_eq_minDegreeOn {V : Type*} (G : SimpleGraph V) {S : Set V}
    (hS : S.Nonempty) : ∃ v ∈ S, (G.neighborSet v).ncard = G.minDegreeOn S := by
  simpa [minDegreeOn] using Nat.sInf_mem (hS.image fun v ↦ (G.neighborSet v).ncard)

/-- Lower-bound characterization of `G.minDegreeOn S` on a nonempty subset `S`. -/
theorem le_minDegreeOn_iff {V : Type*} (G : SimpleGraph V) {S : Set V} (hS : S.Nonempty)
    {k : ℕ} : k ≤ G.minDegreeOn S ↔ ∀ v ∈ S, k ≤ (G.neighborSet v).ncard := by
  rw [minDegreeOn, le_csInf_iff (OrderBot.bddBelow _) (hS.image _)]
  simp

/-- Graph isomorphisms preserve subset minimum degree along vertex-set images. -/
theorem Iso.minDegreeOn_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : H.minDegreeOn (e '' S) = G.minDegreeOn S := by
  have hnbhd : ∀ v : V, (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := fun v ↦ by
    simp only [← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.mapNeighborSet v).symm
  simp only [minDegreeOn, Set.image_image, hnbhd]

/-- On a finite nonempty vertex type, `G.minDegreeOn Set.univ` agrees with `G.minDegree`. -/
theorem minDegreeOn_univ_eq_minDegree {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.minDegreeOn Set.univ = G.minDegree := by
  have huniv : (Set.univ : Set V).Nonempty := Set.univ_nonempty
  have hdeg : ∀ v : V, (G.neighborSet v).ncard = G.degree v := fun v ↦ by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← card_neighborSet_eq_degree]
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    exact (G.minDegreeOn_le_degree (Set.mem_univ v)).trans hv.symm.le
  · rw [G.le_minDegreeOn_iff huniv]
    intro v _
    rw [hdeg v]
    exact G.minDegree_le_degree v

end MinDegreeOn

/-! ### 2. Edge blow-ups -/

section EdgeBlowUp

/-- The edge blow-up $G^r$ on `V ⊕ (G.edgeSet × Fin (r - 2))`, obtained by replacing each edge
`e` of `G` with an $r$-clique consisting of the two endpoints of `e` together with `r - 2` new
vertices pairwise adjacent to one another and to both endpoints of `e`. -/
def edgeBlowUp {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    SimpleGraph (V ⊕ (G.edgeSet × Fin (r - 2))) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (e, _) => u ∈ (e : Sym2 V)
    | .inr (e, _), .inl u => u ∈ (e : Sym2 V)
    | .inr (e₁, i₁), .inr (e₂, i₂) => e₁ = e₂ ∧ i₁ ≠ i₂
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => fun ⟨he, hi⟩ ↦ ⟨he.symm, hi.symm⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr (_, _) => fun h ↦ h.2 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.edgeBlowUp`. -/
theorem edgeBlowUp_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    (G.edgeBlowUp r).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr (e, _) => u ∈ (e : Sym2 V)
      | .inr (e, _), .inl u => u ∈ (e : Sym2 V)
      | .inr (e₁, i₁), .inr (e₂, i₂) => e₁ = e₂ ∧ i₁ ≠ i₂ := by
  ext x y
  cases x <;> cases y <;> rfl

@[simp, grind =]
theorem edgeBlowUp_adj_inl_inl {V : Type*} {G : SimpleGraph V} {r : ℕ} {u v : V} :
    (G.edgeBlowUp r).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem edgeBlowUp_adj_inl_inr {V : Type*} {G : SimpleGraph V} {r : ℕ} {u : V}
    {e : G.edgeSet} {i : Fin (r - 2)} :
    (G.edgeBlowUp r).Adj (.inl u) (.inr (e, i)) ↔ u ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem edgeBlowUp_adj_inr_inl {V : Type*} {G : SimpleGraph V} {r : ℕ} {e : G.edgeSet}
    {i : Fin (r - 2)} {u : V} :
    (G.edgeBlowUp r).Adj (.inr (e, i)) (.inl u) ↔ u ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem edgeBlowUp_adj_inr_inr {V : Type*} {G : SimpleGraph V} {r : ℕ} {e₁ e₂ : G.edgeSet}
    {i₁ i₂ : Fin (r - 2)} :
    (G.edgeBlowUp r).Adj (.inr (e₁, i₁)) (.inr (e₂, i₂)) ↔ e₁ = e₂ ∧ i₁ ≠ i₂ := Iff.rfl

/-- Decidability of adjacency in `G.edgeBlowUp r` when `V` has decidable equality and `G.Adj` is
decidable. -/
instance instDecidableRelEdgeBlowUpAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) : DecidableRel (G.edgeBlowUp r).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl u, .inr (e, _) => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr (e, _), .inl u => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr (e₁, i₁), .inr (e₂, i₂) => inferInstanceAs (Decidable (e₁ = e₂ ∧ i₁ ≠ i₂))

/-- The canonical induced embedding of `G` into `G.edgeBlowUp r` on the left summand. -/
def Embedding.inlEdgeBlowUp {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    G ↪g G.edgeBlowUp r where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
theorem Embedding.inlEdgeBlowUp_apply {V : Type*} (G : SimpleGraph V) (r : ℕ) (u : V) :
    Embedding.inlEdgeBlowUp G r u = .inl u := by
  rw [Embedding.inlEdgeBlowUp]; rfl

/-- When `r = 2`, no auxiliary vertices are added and `G.edgeBlowUp 2` is canonically isomorphic
to `G`. -/
def edgeBlowUpTwoIso {V : Type*} (G : SimpleGraph V) : G.edgeBlowUp 2 ≃g G where
  toFun
    | .inl u => u
    | .inr (_, i) => Fin.elim0 i
  invFun := Sum.inl
  left_inv
    | .inl _ => rfl
    | .inr (_, i) => Fin.elim0 i
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl v => rfl
      | inr p => exact Fin.elim0 p.2
    | inr p => exact Fin.elim0 p.2

@[simp]
theorem edgeBlowUpTwoIso_apply_inl {V : Type*} (G : SimpleGraph V) (u : V) :
    G.edgeBlowUpTwoIso (.inl u) = u := by
  rw [edgeBlowUpTwoIso]; rfl

@[simp]
theorem edgeBlowUpTwoIso_symm_apply {V : Type*} (G : SimpleGraph V) (u : V) :
    G.edgeBlowUpTwoIso.symm u = .inl u := by
  rw [edgeBlowUpTwoIso]; rfl

/-- An induced graph embedding `f : G ↪g H` lifts functorially to
`G.edgeBlowUp r ↪g H.edgeBlowUp r`. -/
def Embedding.edgeBlowUp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (r : ℕ) : G.edgeBlowUp r ↪g H.edgeBlowUp r where
  toEmbedding := Function.Embedding.sumMap f.toEmbedding
    (Function.Embedding.prodMap f.mapEdgeSet (Function.Embedding.refl _))
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact f.map_rel_iff
      | inr p =>
        rcases p with ⟨e, i⟩
        change (H.edgeBlowUp r).Adj (.inl (f u)) (.inr (f.mapEdgeSet e, i)) ↔ u ∈ (e : Sym2 V)
        simp only [edgeBlowUp_adj_inl_inr, Embedding.mapEdgeSet_apply, Hom.mapEdgeSet_coe,
          Sym2.mem_map]
        exact ⟨fun ⟨z, hz, hfz⟩ ↦ f.injective hfz ▸ hz, fun hu ↦ ⟨u, hu, rfl⟩⟩
    | inr p =>
      rcases p with ⟨e₁, i₁⟩
      cases y with
      | inl v =>
        change (H.edgeBlowUp r).Adj (.inr (f.mapEdgeSet e₁, i₁)) (.inl (f v)) ↔
          v ∈ (e₁ : Sym2 V)
        simp only [edgeBlowUp_adj_inr_inl, Embedding.mapEdgeSet_apply, Hom.mapEdgeSet_coe,
          Sym2.mem_map]
        exact ⟨fun ⟨z, hz, hfz⟩ ↦ f.injective hfz ▸ hz, fun hv ↦ ⟨v, hv, rfl⟩⟩
      | inr q =>
        rcases q with ⟨e₂, i₂⟩
        change (H.edgeBlowUp r).Adj (.inr (f.mapEdgeSet e₁, i₁)) (.inr (f.mapEdgeSet e₂, i₂)) ↔
          e₁ = e₂ ∧ i₁ ≠ i₂
        rw [edgeBlowUp_adj_inr_inr, f.mapEdgeSet.injective.eq_iff]

@[simp]
theorem Embedding.edgeBlowUp_apply_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (r : ℕ) (u : V) : f.edgeBlowUp r (.inl u) = .inl (f u) := by
  rw [Embedding.edgeBlowUp]; rfl

@[simp]
theorem Embedding.edgeBlowUp_apply_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (r : ℕ) (e : G.edgeSet) (i : Fin (r - 2)) :
    f.edgeBlowUp r (.inr (e, i)) = .inr (f.mapEdgeSet e, i) := by
  rw [Embedding.edgeBlowUp]; rfl

/-- A graph isomorphism `f : G ≃g H` lifts to `G.edgeBlowUp r ≃g H.edgeBlowUp r`. -/
def Iso.edgeBlowUpCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (r : ℕ) : G.edgeBlowUp r ≃g H.edgeBlowUp r where
  toEquiv := Equiv.sumCongr f.toEquiv (Equiv.prodCongr f.mapEdgeSet (Equiv.refl _))
  map_rel_iff' := (f.toEmbedding.edgeBlowUp r).map_rel_iff

@[simp]
theorem Iso.edgeBlowUpCongr_apply_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (r : ℕ) (u : V) : f.edgeBlowUpCongr r (.inl u) = .inl (f u) := by
  rw [Iso.edgeBlowUpCongr]; rfl

@[simp]
theorem Iso.edgeBlowUpCongr_apply_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (r : ℕ) (e : G.edgeSet) (i : Fin (r - 2)) :
    f.edgeBlowUpCongr r (.inr (e, i)) = .inr (f.mapEdgeSet e, i) := by
  rw [Iso.edgeBlowUpCongr]; rfl

/-- A subgraph copy `f : Copy G H` lifts to a subgraph copy
`Copy (G.edgeBlowUp r) (H.edgeBlowUp r)`. -/
def Copy.edgeBlowUp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) (r : ℕ) : Copy (G.edgeBlowUp r) (H.edgeBlowUp r) where
  toHom :=
    { toFun := Sum.map f (Prod.map f.mapEdgeSet _root_.id)
      map_rel' := by
        intro x y hxy
        cases x with
        | inl u =>
          cases y with
          | inl v => exact f.toHom.map_rel hxy
          | inr p =>
            rcases p with ⟨e, i⟩
            exact Sym2.mem_map.mpr ⟨u, hxy, rfl⟩
        | inr p =>
          rcases p with ⟨e₁, i₁⟩
          cases y with
          | inl v => exact Sym2.mem_map.mpr ⟨v, hxy, rfl⟩
          | inr q =>
            rcases q with ⟨e₂, i₂⟩
            exact ⟨congrArg f.mapEdgeSet hxy.1, hxy.2⟩ }
  injective' := by
    rintro (u₁ | ⟨e₁, i₁⟩) (u₂ | ⟨e₂, i₂⟩) h
    · exact congrArg Sum.inl (f.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · rcases Prod.mk.inj (Sum.inr.inj h) with ⟨he, hi⟩
      exact congrArg Sum.inr (Prod.ext (f.mapEdgeSet.injective he) hi)

@[simp]
theorem Copy.edgeBlowUp_apply_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) (r : ℕ) (u : V) : f.edgeBlowUp r (.inl u) = .inl (f u) := by
  rw [Copy.edgeBlowUp]; rfl

@[simp]
theorem Copy.edgeBlowUp_apply_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) (r : ℕ) (e : G.edgeSet) (i : Fin (r - 2)) :
    f.edgeBlowUp r (.inr (e, i)) = .inr (f.mapEdgeSet e, i) := by
  rw [Copy.edgeBlowUp]; rfl

/-- Subgraph containment `G ⊑ H` is preserved under `r`-clique edge blow-ups. -/
theorem IsContained.edgeBlowUp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G ⊑ H) (r : ℕ) : G.edgeBlowUp r ⊑ H.edgeBlowUp r :=
  let ⟨f⟩ := h
  ⟨f.edgeBlowUp r⟩

private def edgeBlowUpCliqueFun {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {r : ℕ} (hr : 2 ≤ r) (k : Fin r) : V ⊕ (G.edgeSet × Fin (r - 2)) :=
  if hk0 : k.val = 0 then .inl u
  else if hk1 : k.val = 1 then .inl v
  else .inr (⟨s(u, v), huv⟩, ⟨k.val - 2, by omega⟩)

private theorem edgeBlowUpCliqueFun_cases {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {r : ℕ} (hr : 2 ≤ r) (k : Fin r) :
    (k.val = 0 ∧ edgeBlowUpCliqueFun huv hr k = .inl u) ∨
      (k.val = 1 ∧ edgeBlowUpCliqueFun huv hr k = .inl v) ∨
      ∃ hk : k.val ≠ 0 ∧ k.val ≠ 1,
        edgeBlowUpCliqueFun huv hr k =
          .inr (⟨s(u, v), huv⟩, ⟨k.val - 2, by omega⟩) := by
  unfold edgeBlowUpCliqueFun
  split_ifs with hk0 hk1
  · exact Or.inl ⟨hk0, rfl⟩
  · exact Or.inr (Or.inl ⟨hk1, rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨hk0, hk1⟩, rfl⟩)

/-- Every edge `huv : G.Adj u v` determines an induced `r`-clique embedding
`completeGraph (Fin r) ↪g G.edgeBlowUp r` when `2 ≤ r`. -/
def edgeBlowUpCliqueEmbedding {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {r : ℕ} (hr : 2 ≤ r) : completeGraph (Fin r) ↪g G.edgeBlowUp r where
  toFun := edgeBlowUpCliqueFun huv hr
  inj' a b hab := by
    rcases edgeBlowUpCliqueFun_cases huv hr a with ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ <;>
      rcases edgeBlowUpCliqueFun_cases huv hr b with ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ <;>
      rw [hfa, hfb] at hab
    · exact Fin.ext (by omega)
    · exact False.elim (huv.ne (Sum.inl.inj hab))
    · cases hab
    · exact False.elim (huv.ne (Sum.inl.inj hab).symm)
    · exact Fin.ext (by omega)
    · cases hab
    · cases hab
    · cases hab
    · have hsub : a.val - 2 = b.val - 2 := by
        simpa [Prod.mk.injEq, Fin.ext_iff] using Sum.inr.inj hab
      exact Fin.ext (by omega)
  map_rel_iff' {a b} := by
    change (G.edgeBlowUp r).Adj (edgeBlowUpCliqueFun huv hr a)
      (edgeBlowUpCliqueFun huv hr b) ↔ a ≠ b
    rcases edgeBlowUpCliqueFun_cases huv hr a with ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨ha, hfa⟩ <;>
      rcases edgeBlowUpCliqueFun_cases huv hr b with ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hb, hfb⟩ <;>
      rw [hfa, hfb]
    · simp only [edgeBlowUp_adj_inl_inl, G.loopless.irrefl u, false_iff, not_not]
      exact Fin.ext (by omega)
    · simp only [edgeBlowUp_adj_inl_inl, huv, true_iff, ne_eq, Fin.ext_iff]; omega
    · simp only [edgeBlowUp_adj_inl_inr, Sym2.mem_iff, true_or, true_iff, ne_eq, Fin.ext_iff]
      omega
    · simp only [edgeBlowUp_adj_inl_inl, huv.symm, true_iff, ne_eq, Fin.ext_iff]; omega
    · simp only [edgeBlowUp_adj_inl_inl, G.loopless.irrefl v, false_iff, not_not]
      exact Fin.ext (by omega)
    · simp only [edgeBlowUp_adj_inl_inr, Sym2.mem_iff, or_true, true_iff, ne_eq, Fin.ext_iff]
      omega
    · simp only [edgeBlowUp_adj_inr_inl, Sym2.mem_iff, true_or, true_iff, ne_eq, Fin.ext_iff]
      omega
    · simp only [edgeBlowUp_adj_inr_inl, Sym2.mem_iff, or_true, true_iff, ne_eq, Fin.ext_iff]
      omega
    · simp only [edgeBlowUp_adj_inr_inr, true_and, ne_eq, Fin.ext_iff]
      omega

/-- The image of `edgeBlowUpCliqueEmbedding huv hr` forms an `r`-clique in `G.edgeBlowUp r`. -/
theorem isNClique_edgeBlowUpCliqueEmbedding {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {r : ℕ} (hr : 2 ≤ r) :
    (G.edgeBlowUp r).IsNClique r
      (Finset.univ.map (edgeBlowUpCliqueEmbedding huv hr).toEmbedding) := by
  refine ⟨?_, by simp⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact (edgeBlowUpCliqueEmbedding huv hr).map_rel_iff.mpr fun hab ↦ hxy (congrArg _ hab)

/-- If `G` is `r`-colorable, then `G.edgeBlowUp r` is `r`-colorable. -/
theorem Colorable.edgeBlowUp {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hcol : G.Colorable r) : (G.edgeBlowUp r).Colorable r := by
  classical
  obtain ⟨c⟩ := hcol
  have hcard : ∀ e : G.edgeSet,
      ((Finset.univ : Finset (Fin r)) \
        {c (Quot.out (e : Sym2 V)).1, c (Quot.out (e : Sym2 V)).2}).card = r - 2 := by
    intro e
    have hadj : G.Adj (Quot.out (e : Sym2 V)).1 (Quot.out (e : Sym2 V)).2 := by
      rw [← mem_edgeSet, sym2_out_mk_eq]
      exact e.property
    have hne : c (Quot.out (e : Sym2 V)).1 ≠ c (Quot.out (e : Sym2 V)).2 := c.valid hadj
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_pair hne]
  refine ⟨Coloring.mk (fun x ↦ match x with
    | .inl w => c w
    | .inr (e, i) =>
        (((Finset.univ : Finset (Fin r)) \
          {c (Quot.out (e : Sym2 V)).1, c (Quot.out (e : Sym2 V)).2}).equivFinOfCardEq
            (hcard e) |>.symm i).val)
    ?_⟩
  intro x y hxy
  cases x with
  | inl u =>
    cases y with
    | inl v => exact c.valid hxy
    | inr p =>
      rcases p with ⟨e, i⟩
      have hu : u = (Quot.out (e : Sym2 V)).1 ∨ u = (Quot.out (e : Sym2 V)).2 := by
        have hmem : u ∈ s((Quot.out (e : Sym2 V)).1, (Quot.out (e : Sym2 V)).2) := by
          rwa [sym2_out_mk_eq]
        exact Sym2.mem_iff.mp hmem
      have hmem_sdiff :=
        (((Finset.univ : Finset (Fin r)) \
          {c (Quot.out (e : Sym2 V)).1, c (Quot.out (e : Sym2 V)).2}).equivFinOfCardEq
            (hcard e) |>.symm i).property
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem_sdiff
      rcases hu with rfl | rfl
      · exact Ne.symm hmem_sdiff.2.1
      · exact Ne.symm hmem_sdiff.2.2
  | inr p =>
    rcases p with ⟨e₁, i₁⟩
    cases y with
    | inl v =>
      have hv : v = (Quot.out (e₁ : Sym2 V)).1 ∨ v = (Quot.out (e₁ : Sym2 V)).2 := by
        have hmem : v ∈ s((Quot.out (e₁ : Sym2 V)).1, (Quot.out (e₁ : Sym2 V)).2) := by
          rwa [sym2_out_mk_eq]
        exact Sym2.mem_iff.mp hmem
      have hmem_sdiff :=
        (((Finset.univ : Finset (Fin r)) \
          {c (Quot.out (e₁ : Sym2 V)).1, c (Quot.out (e₁ : Sym2 V)).2}).equivFinOfCardEq
            (hcard e₁) |>.symm i₁).property
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem_sdiff
      rcases hv with rfl | rfl
      · exact hmem_sdiff.2.1
      · exact hmem_sdiff.2.2
    | inr q =>
      rcases q with ⟨e₂, i₂⟩
      rcases hxy with ⟨rfl, hi⟩
      intro heq
      apply hi
      exact (((Finset.univ : Finset (Fin r)) \
        {c (Quot.out (e₁ : Sym2 V)).1, c (Quot.out (e₁ : Sym2 V)).2}).equivFinOfCardEq
          (hcard e₁)).symm.injective (Subtype.ext heq)

/-- If `2 ≤ r`, `G ≠ ⊥`, and `G` is `r`-colorable, then `(G.edgeBlowUp r).chromaticNumber = r`. -/
theorem chromaticNumber_edgeBlowUp {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    (hne : G ≠ ⊥) (hcol : G.Colorable r) : (G.edgeBlowUp r).chromaticNumber = r := by
  apply le_antisymm
  · exact hcol.edgeBlowUp.chromaticNumber_le
  · have hadj : ∃ u v : V, G.Adj u v := by
      by_contra! h
      exact hne (SimpleGraph.ext
        (funext fun u ↦ funext fun v ↦ propext (iff_of_false (h u v) id)))
    obtain ⟨u, v, huv⟩ := hadj
    exact le_chromaticNumber_of_pairwise_adj (by simp)
      (edgeBlowUpCliqueEmbedding huv hr)
      fun i j hij ↦ (edgeBlowUpCliqueEmbedding huv hr).map_rel_iff.mpr hij

end EdgeBlowUp

/-! ### 3. Apex–Turán and independent–Turán joins -/

section ApexTuran

/-- The apex–Turán join $H(n, p, q) = K_{q - 1} + T(n - (q - 1), p)$ on
`Fin (q - 1) ⊕ Fin (n - (q - 1))`. -/
def turanApexJoin (n p q : ℕ) : SimpleGraph (Fin (q - 1) ⊕ Fin (n - (q - 1))) :=
  (⊤ : SimpleGraph (Fin (q - 1))).join (turanGraph (n - (q - 1)) p)

/-- The independent–Turán join $H'(n, p, q) = \overline{K}_{q - 1} + T(n - (q - 1), p)$ on
`Fin (q - 1) ⊕ Fin (n - (q - 1))`. -/
def turanIndepJoin (n p q : ℕ) : SimpleGraph (Fin (q - 1) ⊕ Fin (n - (q - 1))) :=
  (⊥ : SimpleGraph (Fin (q - 1))).join (turanGraph (n - (q - 1)) p)

/-- The edge count $h(n, p, q) = \binom{q - 1}{2} + (q - 1)(n - (q - 1)) + t(n - (q - 1), p)$
of `turanApexJoin n p q`. -/
def turanApexEdgeCount (n p q : ℕ) : ℕ :=
  (q - 1).choose 2 + (q - 1) * (n - (q - 1)) + turanNumber (n - (q - 1)) p

/-- The edge count $h'(n, p, q) = (q - 1)(n - (q - 1)) + t(n - (q - 1), p)$ of
`turanIndepJoin n p q`. -/
def turanIndepEdgeCount (n p q : ℕ) : ℕ :=
  (q - 1) * (n - (q - 1)) + turanNumber (n - (q - 1)) p

/-- Definitional unfolding of `SimpleGraph.turanApexJoin`. -/
theorem turanApexJoin_def (n p q : ℕ) :
    turanApexJoin n p q =
      (⊤ : SimpleGraph (Fin (q - 1))).join (turanGraph (n - (q - 1)) p) := by
  rw [turanApexJoin]

/-- Definitional unfolding of `SimpleGraph.turanIndepJoin`. -/
theorem turanIndepJoin_def (n p q : ℕ) :
    turanIndepJoin n p q =
      (⊥ : SimpleGraph (Fin (q - 1))).join (turanGraph (n - (q - 1)) p) := by
  rw [turanIndepJoin]

/-- Definitional unfolding of `SimpleGraph.turanApexEdgeCount`. -/
theorem turanApexEdgeCount_def (n p q : ℕ) :
    turanApexEdgeCount n p q =
      (q - 1).choose 2 + (q - 1) * (n - (q - 1)) + turanNumber (n - (q - 1)) p := by
  rw [turanApexEdgeCount]

/-- Definitional unfolding of `SimpleGraph.turanIndepEdgeCount`. -/
theorem turanIndepEdgeCount_def (n p q : ℕ) :
    turanIndepEdgeCount n p q =
      (q - 1) * (n - (q - 1)) + turanNumber (n - (q - 1)) p := by
  rw [turanIndepEdgeCount]

/-- Decidability of adjacency in `turanApexJoin n p q`. -/
instance instDecidableRelTuranApexJoinAdj (n p q : ℕ) :
    DecidableRel (turanApexJoin n p q).Adj := by
  rw [turanApexJoin_def]
  infer_instance

/-- Decidability of adjacency in `turanIndepJoin n p q`. -/
instance instDecidableRelTuranIndepJoinAdj (n p q : ℕ) :
    DecidableRel (turanIndepJoin n p q).Adj := by
  rw [turanIndepJoin_def]
  infer_instance

/-- `turanIndepJoin n p q` is a spanning subgraph of `turanApexJoin n p q`. -/
theorem turanIndepJoin_le_turanApexJoin (n p q : ℕ) :
    turanIndepJoin n p q ≤ turanApexJoin n p q := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [turanIndepJoin_def, turanApexJoin_def]

/-- When `q - 1 ≤ n`, the vertex type `Fin (q - 1) ⊕ Fin (n - (q - 1))` of `turanApexJoin n p q`
and `turanIndepJoin n p q` has cardinality `n`. -/
theorem card_turanApexJoin_verts {n q : ℕ} (hq : q - 1 ≤ n) :
    Fintype.card (Fin (q - 1) ⊕ Fin (n - (q - 1))) = n := by
  simp [hq]

/-- Exact edge count of `turanApexJoin n p q`. -/
@[simp]
theorem card_edgeFinset_turanApexJoin (n p q : ℕ) :
    (turanApexJoin n p q).edgeFinset.card = turanApexEdgeCount n p q := by
  have h : (turanApexJoin n p q).edgeFinset =
      ((⊤ : SimpleGraph (Fin (q - 1))).join (turanGraph (n - (q - 1)) p)).edgeFinset := by
    ext e
    simp [turanApexJoin_def]
  rw [h, card_edgeFinset_join, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Fintype.card_fin, turanApexEdgeCount_def, turanNumber]
  ring

/-- Exact edge count of `turanIndepJoin n p q`. -/
@[simp]
theorem card_edgeFinset_turanIndepJoin (n p q : ℕ) :
    (turanIndepJoin n p q).edgeFinset.card = turanIndepEdgeCount n p q := by
  have h : (turanIndepJoin n p q).edgeFinset =
      ((⊥ : SimpleGraph (Fin (q - 1))).join (turanGraph (n - (q - 1)) p)).edgeFinset := by
    ext e
    simp [turanIndepJoin_def]
  rw [h, card_edgeFinset_join, turanIndepEdgeCount_def, turanNumber]
  simp [Nat.add_comm]

/-- `turanApexEdgeCount n p q` exceeds `turanIndepEdgeCount n p q` by `(q - 1).choose 2`. -/
theorem turanApexEdgeCount_eq_turanIndepEdgeCount_add (n p q : ℕ) :
    turanApexEdgeCount n p q = turanIndepEdgeCount n p q + (q - 1).choose 2 := by
  simp only [turanApexEdgeCount_def, turanIndepEdgeCount_def]
  ring

/-- For `1 ≤ p`, `turanIndepJoin n p q` is `(p + 1)`-colorable. -/
theorem colorable_turanIndepJoin (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    (turanIndepJoin n p q).Colorable (p + 1) := by
  have hp0 : NeZero p := ⟨by omega⟩
  let ct := Coloring.turanGraph (n - (q - 1)) p
  refine ⟨Coloring.mk (fun x ↦ match x with
    | .inl _ => Fin.last p
    | .inr v => (ct v).castSucc) ?_⟩
  intro x y hxy
  cases x with
  | inl u =>
    cases y with
    | inl v => simp [turanIndepJoin_def] at hxy
    | inr v => exact (Fin.castSucc_lt_last (ct v)).ne'
  | inr u =>
    cases y with
    | inl v => exact (Fin.castSucc_lt_last (ct u)).ne
    | inr v =>
      simp only [turanIndepJoin_def, join_adj_inr] at hxy
      exact Fin.castSucc_injective p |>.ne (ct.valid hxy)

/-- For `1 ≤ p` and `1 ≤ q`, `turanApexJoin n p q` is `(p + q - 1)`-colorable. -/
theorem colorable_turanApexJoin (n : ℕ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (turanApexJoin n p q).Colorable (p + q - 1) := by
  have hp0 : NeZero p := ⟨by omega⟩
  let ct := Coloring.turanGraph (n - (q - 1)) p
  refine ⟨Coloring.mk (fun x ↦ match x with
    | .inl u => ⟨p + u.val, by omega⟩
    | .inr v => ⟨(ct v).val, by omega⟩) ?_⟩
  intro x y hxy
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      simp only [turanApexJoin_def, join_adj_inl, top_adj, ne_eq, Fin.ext_iff] at hxy ⊢
      omega
    | inr v =>
      have hlt : (ct v).val < p := (ct v).isLt
      simp only [ne_eq, Fin.ext_iff]
      omega
  | inr u =>
    cases y with
    | inl v =>
      have hlt : (ct u).val < p := (ct u).isLt
      simp only [ne_eq, Fin.ext_iff]
      omega
    | inr v =>
      simp only [turanApexJoin_def, join_adj_inr] at hxy
      have hne : (ct u).val ≠ (ct v).val := fun h ↦ ct.valid hxy (Fin.ext h)
      simp only [ne_eq, Fin.ext_iff]
      exact hne

end ApexTuran

/-! ### 4. Vertex splitting and blow-up embeddings into Turán joins -/

section VertexSplit

/-- Vertex carrier of the split graph `G.vertexSplit U`: vertices outside `U` remain intact, while
each vertex `v ∈ U` is replaced by one copy `(v, e)` for each incident edge `e ∈ G.edgeSet`. -/
abbrev VertexSplitVert {V : Type*} (G : SimpleGraph V) (U : Set V) : Type _ :=
  {v : V // v ∉ U} ⊕ {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}

/-- Natural vertex projection `VertexSplitVert G U → V` forgetting the incident edge of split
vertices. -/
def vertexSplitProj {V : Type*} {G : SimpleGraph V} {U : Set V} :
    VertexSplitVert G U → V :=
  Sum.elim Subtype.val (fun p ↦ p.val.1)

/-- Definitional unfolding of `SimpleGraph.vertexSplitProj`. -/
theorem vertexSplitProj_def {V : Type*} {G : SimpleGraph V} {U : Set V} :
    (vertexSplitProj (G := G) (U := U)) = Sum.elim Subtype.val (fun p ↦ p.val.1) := by
  rw [vertexSplitProj]

@[simp, grind =]
theorem vertexSplitProj_inl {V : Type*} {G : SimpleGraph V} {U : Set V}
    (u : {v : V // v ∉ U}) : vertexSplitProj (G := G) (.inl u) = u.val := by
  rw [vertexSplitProj]; rfl

@[simp, grind =]
theorem vertexSplitProj_inr {V : Type*} {G : SimpleGraph V} {U : Set V}
    (p : {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}) :
    vertexSplitProj (U := U) (.inr p) = p.val.1 := by
  rw [vertexSplitProj]; rfl

/-- Relational specification of the canonical lift in `VertexSplitVert G U` of an endpoint `v`
along an edge `e : G.edgeSet`. -/
def vertexSplitEndpointRel {V : Type*} (G : SimpleGraph V) (U : Set V)
    (e : G.edgeSet) (v : V) (x : VertexSplitVert G U) : Prop :=
  (∃ hv : v ∉ U, x = .inl ⟨v, hv⟩) ∨ (∃ hv : v ∈ U ∧ v ∈ (e : Sym2 V), x = .inr ⟨(v, e), hv⟩)

/-- Definitional unfolding of `SimpleGraph.vertexSplitEndpointRel`. -/
theorem vertexSplitEndpointRel_def {V : Type*} (G : SimpleGraph V) (U : Set V)
    (e : G.edgeSet) (v : V) (x : VertexSplitVert G U) :
    vertexSplitEndpointRel G U e v x =
      ((∃ hv : v ∉ U, x = .inl ⟨v, hv⟩) ∨
        (∃ hv : v ∈ U ∧ v ∈ (e : Sym2 V), x = .inr ⟨(v, e), hv⟩)) := by
  rw [vertexSplitEndpointRel]

@[simp, grind =]
theorem vertexSplitEndpointRel_inl {V : Type*} {G : SimpleGraph V} {U : Set V}
    {e : G.edgeSet} {v : V} {u : {w : V // w ∉ U}} :
    vertexSplitEndpointRel G U e v (.inl u) ↔ u.val = v := by
  simp only [vertexSplitEndpointRel, Sum.inl.injEq, Subtype.ext_iff, reduceCtorEq, exists_false,
    or_false]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ u.property, h⟩⟩

@[simp, grind =]
theorem vertexSplitEndpointRel_inr {V : Type*} {G : SimpleGraph V} {U : Set V}
    {e : G.edgeSet} {v : V} {p : {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}} :
    vertexSplitEndpointRel G U e v (.inr p) ↔ p.val.1 = v ∧ p.val.2 = e := by
  simp only [vertexSplitEndpointRel, reduceCtorEq, exists_false, false_or, Sum.inr.injEq,
    Subtype.ext_iff, Prod.ext_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ p.property.1, h1 ▸ h2 ▸ p.property.2⟩, h1, h2⟩⟩

private theorem vertexSplitEndpointRel_proj {V : Type*} {G : SimpleGraph V} {U : Set V}
    {e : G.edgeSet} {v : V} {x : VertexSplitVert G U}
    (hx : vertexSplitEndpointRel G U e v x) : vertexSplitProj x = v := by
  rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

private theorem vertexSplitEndpointRel_unique {V : Type*} {G : SimpleGraph V} {U : Set V}
    {e : G.edgeSet} {v : V} {x y : VertexSplitVert G U}
    (hx : vertexSplitEndpointRel G U e v x) (hy : vertexSplitEndpointRel G U e v y) : x = y := by
  rcases hx with ⟨hvx, rfl⟩ | ⟨hvx, rfl⟩ <;> rcases hy with ⟨hvy, rfl⟩ | ⟨hvy, rfl⟩
  · rfl
  · exact False.elim (hvx hvy.1)
  · exact False.elim (hvy hvx.1)
  · rfl

private theorem exists_vertexSplitEndpointRel {V : Type*} (G : SimpleGraph V) (U : Set V)
    (e : G.edgeSet) {v : V} (hv : v ∈ (e : Sym2 V)) :
    ∃ x : VertexSplitVert G U, vertexSplitEndpointRel G U e v x := by
  by_cases hvU : v ∈ U
  · exact ⟨.inr ⟨(v, e), ⟨hvU, hv⟩⟩, Or.inr ⟨⟨hvU, hv⟩, rfl⟩⟩
  · exact ⟨.inl ⟨v, hvU⟩, Or.inl ⟨hvU, rfl⟩⟩

/-- The vertex-split graph `G.vertexSplit U` obtained by replacing every vertex in `U` with
degree-1 copies indexed by its incident edges in `G`. -/
def vertexSplit {V : Type*} (G : SimpleGraph V) (U : Set V) :
    SimpleGraph (VertexSplitVert G U) where
  Adj x y := ∃ u v : V, ∃ huv : G.Adj u v,
    vertexSplitEndpointRel G U ⟨s(u, v), huv⟩ u x ∧
    vertexSplitEndpointRel G U ⟨s(u, v), huv⟩ v y
  symm.symm x y := by
    rintro ⟨u, v, huv, hx, hy⟩
    have heq : (⟨s(v, u), huv.symm⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ :=
      Subtype.ext Sym2.eq_swap
    exact ⟨v, u, huv.symm, heq ▸ hy, heq ▸ hx⟩
  loopless.irrefl x := by
    rintro ⟨u, v, huv, hx, hy⟩
    have hu := vertexSplitEndpointRel_proj hx
    have hv := vertexSplitEndpointRel_proj hy
    exact G.loopless.irrefl u (hu.symm.trans hv ▸ huv)

/-- Definitional unfolding of adjacency in `SimpleGraph.vertexSplit`. -/
theorem vertexSplit_def {V : Type*} (G : SimpleGraph V) (U : Set V) :
    (G.vertexSplit U).Adj = fun x y ↦ ∃ u v : V, ∃ huv : G.Adj u v,
      vertexSplitEndpointRel G U ⟨s(u, v), huv⟩ u x ∧
      vertexSplitEndpointRel G U ⟨s(u, v), huv⟩ v y := by
  rw [vertexSplit]

@[simp, grind =]
theorem vertexSplit_adj_inl_inl {V : Type*} {G : SimpleGraph V} {U : Set V}
    {u v : {w : V // w ∉ U}} :
    (G.vertexSplit U).Adj (.inl u) (.inl v) ↔ G.Adj u.val v.val := by
  simp only [vertexSplit_def, vertexSplitEndpointRel_inl]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab, fun huv ↦ ⟨u.val, v.val, huv, rfl, rfl⟩⟩

@[simp, grind =]
theorem vertexSplit_adj_inl_inr {V : Type*} {G : SimpleGraph V} {U : Set V}
    {u : {w : V // w ∉ U}} {p : {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}} :
    (G.vertexSplit U).Adj (.inl u) (.inr p) ↔ (p.val.2 : Sym2 V) = s(u.val, p.val.1) := by
  simp only [vertexSplit_def, vertexSplitEndpointRel_inl, vertexSplitEndpointRel_inr,
    Subtype.ext_iff]
  constructor
  · rintro ⟨a, b, _, rfl, rfl, hp⟩
    exact hp
  · intro hp
    have huv : G.Adj u.val p.val.1 := by
      rw [← mem_edgeSet, ← hp]
      exact p.val.2.property
    exact ⟨u.val, p.val.1, huv, rfl, rfl, hp⟩

@[simp, grind =]
theorem vertexSplit_adj_inr_inl {V : Type*} {G : SimpleGraph V} {U : Set V}
    {p : {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}} {u : {w : V // w ∉ U}} :
    (G.vertexSplit U).Adj (.inr p) (.inl u) ↔ (p.val.2 : Sym2 V) = s(p.val.1, u.val) := by
  rw [adj_comm, vertexSplit_adj_inl_inr, Sym2.eq_swap]

@[simp, grind =]
theorem vertexSplit_adj_inr_inr {V : Type*} {G : SimpleGraph V} {U : Set V}
    {p q : {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}} :
    (G.vertexSplit U).Adj (.inr p) (.inr q) ↔ p.val.2 = q.val.2 ∧ p.val.1 ≠ q.val.1 := by
  simp only [vertexSplit_def, vertexSplitEndpointRel_inr]
  constructor
  · rintro ⟨a, b, hab, ⟨rfl, hp⟩, ⟨rfl, hq⟩⟩
    exact ⟨hp.trans hq.symm, hab.ne⟩
  · rintro ⟨he, hne⟩
    have hp_mem : p.val.1 ∈ (p.val.2 : Sym2 V) := p.property.2
    have hq_mem : q.val.1 ∈ (p.val.2 : Sym2 V) := he ▸ q.property.2
    have hsym : (p.val.2 : Sym2 V) = s(p.val.1, q.val.1) := by
      have hout := sym2_out_mk_eq (p.val.2 : Sym2 V)
      rw [← hout, Sym2.mem_iff] at hp_mem hq_mem
      rw [← hout, Sym2.eq_iff]
      rcases hp_mem with hp1 | hp2 <;> rcases hq_mem with hq1 | hq2
      · exact False.elim (hne (hp1.trans hq1.symm))
      · exact Or.inl ⟨hp1.symm, hq2.symm⟩
      · exact Or.inr ⟨hq1.symm, hp2.symm⟩
      · exact False.elim (hne (hp2.trans hq2.symm))
    have hadj : G.Adj p.val.1 q.val.1 := by
      rw [← mem_edgeSet, ← hsym]
      exact p.val.2.property
    have he_eq : p.val.2 = ⟨s(p.val.1, q.val.1), hadj⟩ := Subtype.ext hsym
    exact ⟨p.val.1, q.val.1, hadj, ⟨rfl, he_eq⟩, ⟨rfl, he.symm.trans he_eq⟩⟩

/-- Decidability of adjacency in `G.vertexSplit U` when `V` has decidable equality and `G.Adj` is
decidable. -/
instance instDecidableRelVertexSplitAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Set V) : DecidableRel (G.vertexSplit U).Adj
  | .inl _, .inl _ => decidable_of_iff' _ vertexSplit_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff' _ vertexSplit_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ vertexSplit_adj_inr_inl
  | .inr _, .inr _ => decidable_of_iff' _ vertexSplit_adj_inr_inr

/-- The projection `vertexSplitProj` defines a graph homomorphism `G.vertexSplit U →g G`. -/
def vertexSplitProjHom {V : Type*} (G : SimpleGraph V) (U : Set V) :
    G.vertexSplit U →g G where
  toFun := vertexSplitProj
  map_rel' := by
    rintro x y ⟨u, v, huv, hx, hy⟩
    exact (vertexSplitEndpointRel_proj hx).symm ▸ (vertexSplitEndpointRel_proj hy).symm ▸ huv

@[simp]
theorem vertexSplitProjHom_apply {V : Type*} (G : SimpleGraph V) (U : Set V)
    (x : VertexSplitVert G U) : G.vertexSplitProjHom U x = vertexSplitProj x := by
  rw [vertexSplitProjHom]; rfl

/-- Splitting along the empty set produces a graph canonically isomorphic to `G`. -/
def vertexSplitEmptyIso {V : Type*} (G : SimpleGraph V) : G.vertexSplit ∅ ≃g G where
  toFun := vertexSplitProj
  invFun v := .inl ⟨v, Set.notMem_empty v⟩
  left_inv
    | .inl ⟨_, _⟩ => rfl
    | .inr ⟨_, hp, _⟩ => False.elim (Set.notMem_empty _ hp)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩ | ⟨_, hp, _⟩
    · rcases y with ⟨v, hv⟩ | ⟨_, hq, _⟩
      · change G.Adj (vertexSplitProj (G := G) (U := ∅) (.inl ⟨u, hu⟩))
          (vertexSplitProj (G := G) (U := ∅) (.inl ⟨v, hv⟩)) ↔ _
        rw [vertexSplitProj_inl, vertexSplitProj_inl, vertexSplit_adj_inl_inl]
      · exact False.elim (Set.notMem_empty _ hq)
    · exact False.elim (Set.notMem_empty _ hp)

@[simp]
theorem vertexSplitEmptyIso_apply {V : Type*} (G : SimpleGraph V) (x : VertexSplitVert G ∅) :
    G.vertexSplitEmptyIso x = vertexSplitProj x := by
  rw [vertexSplitEmptyIso]; rfl

@[simp]
theorem vertexSplitEmptyIso_symm_apply {V : Type*} (G : SimpleGraph V) (v : V) :
    G.vertexSplitEmptyIso.symm v = .inl ⟨v, Set.notMem_empty v⟩ := by
  rw [vertexSplitEmptyIso]; rfl

/-- Every split vertex `.inr p` in `G.vertexSplit U` has a singleton neighborhood. -/
theorem exists_neighborSet_vertexSplit_inr_eq_singleton {V : Type*} (G : SimpleGraph V)
    (U : Set V) (p : {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}) :
    ∃ z : VertexSplitVert G U, (G.vertexSplit U).neighborSet (.inr p) = {z} := by
  classical
  let w : V := Sym2.Mem.other p.property.2
  have hw_eq : s(p.val.1, w) = (p.val.2 : Sym2 V) := Sym2.other_spec p.property.2
  have hw_mem : w ∈ (p.val.2 : Sym2 V) := by
    rw [← hw_eq]
    exact Sym2.mem_mk_right _ _
  have hpw_adj : G.Adj p.val.1 w := by
    rw [← mem_edgeSet, hw_eq]
    exact p.val.2.property
  obtain ⟨z, hz⟩ := exists_vertexSplitEndpointRel G U p.val.2 hw_mem
  refine ⟨z, Set.ext fun y ↦ ?_⟩
  simp only [mem_neighborSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, hab, hp_rel, hy_rel⟩
    rw [vertexSplitEndpointRel_inr] at hp_rel
    rcases hp_rel with ⟨rfl, hp_e⟩
    have hb_eq : b = w := by
      have hsym : s(p.val.1, w) = s(p.val.1, b) := hw_eq.trans (congrArg Subtype.val hp_e)
      rcases Sym2.eq_iff.mp hsym with ⟨_, hbw⟩ | ⟨_, hwp⟩
      · exact hbw.symm
      · exact False.elim (hpw_adj.ne hwp.symm)
    subst hb_eq
    rw [← hp_e] at hy_rel
    exact vertexSplitEndpointRel_unique hy_rel hz
  · rintro rfl
    have he_eq : (⟨s(p.val.1, w), hpw_adj⟩ : G.edgeSet) = p.val.2 := Subtype.ext hw_eq
    refine ⟨p.val.1, w, hpw_adj, ?_, he_eq.symm ▸ hz⟩
    rw [vertexSplitEndpointRel_inr]
    exact ⟨rfl, he_eq.symm⟩

/-- Every split vertex `.inr p` in `G.vertexSplit U` has neighborhood cardinality `1`. -/
@[simp]
theorem ncard_neighborSet_vertexSplit_inr {V : Type*} (G : SimpleGraph V) (U : Set V)
    (p : {p : V × G.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 V)}) :
    ((G.vertexSplit U).neighborSet (.inr p)).ncard = 1 := by
  obtain ⟨z, hz⟩ := exists_neighborSet_vertexSplit_inr_eq_singleton G U p
  rw [hz, Set.ncard_singleton]

/-- In the full split `G.vertexSplit Set.univ`, every vertex has neighborhood cardinality `1`. -/
@[simp]
theorem ncard_neighborSet_vertexSplit_univ {V : Type*} (G : SimpleGraph V)
    (x : VertexSplitVert G Set.univ) :
    ((G.vertexSplit Set.univ).neighborSet x).ncard = 1 := by
  rcases x with ⟨v, hv⟩ | p
  · exact False.elim (hv (Set.mem_univ v))
  · exact ncard_neighborSet_vertexSplit_inr G Set.univ p

/-- For every unsplit vertex `u : {v : V // v ∉ U}`, `vertexSplitProj` restricts to a bijection
between `(G.vertexSplit U).neighborSet (.inl u)` and `G.neighborSet u.1`. -/
noncomputable def vertexSplitNeighborEquivInl {V : Type*} (G : SimpleGraph V) (U : Set V)
    (u : {v : V // v ∉ U}) :
    (G.vertexSplit U).neighborSet (.inl u) ≃ G.neighborSet u.val := by
  refine Equiv.ofBijective
    (fun x ↦ ⟨vertexSplitProj x.val, (G.vertexSplitProjHom U).map_rel x.property⟩) ⟨?_, ?_⟩
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
    apply Subtype.ext
    have hval : vertexSplitProj x₁ = vertexSplitProj x₂ := congrArg Subtype.val h
    have he₁ : ∃ huw : G.Adj u.val (vertexSplitProj x₁),
        vertexSplitEndpointRel G U ⟨s(u.val, vertexSplitProj x₁), huw⟩ (vertexSplitProj x₁) x₁ := by
      rcases x₁ with v₁ | p₁
      · rw [vertexSplitProj_inl]
        exact ⟨vertexSplit_adj_inl_inl.mp hx₁, vertexSplitEndpointRel_inl.mpr rfl⟩
      · rw [vertexSplitProj_inr]
        have hp₁ := vertexSplit_adj_inl_inr.mp hx₁
        have hadj : G.Adj u.val p₁.val.1 := by
          rw [← mem_edgeSet, ← hp₁]; exact p₁.val.2.property
        exact ⟨hadj, vertexSplitEndpointRel_inr.mpr ⟨rfl, Subtype.ext hp₁⟩⟩
    have he₂ : ∃ huw : G.Adj u.val (vertexSplitProj x₂),
        vertexSplitEndpointRel G U ⟨s(u.val, vertexSplitProj x₂), huw⟩ (vertexSplitProj x₂) x₂ := by
      rcases x₂ with v₂ | p₂
      · rw [vertexSplitProj_inl]
        exact ⟨vertexSplit_adj_inl_inl.mp hx₂, vertexSplitEndpointRel_inl.mpr rfl⟩
      · rw [vertexSplitProj_inr]
        have hp₂ := vertexSplit_adj_inl_inr.mp hx₂
        have hadj : G.Adj u.val p₂.val.1 := by
          rw [← mem_edgeSet, ← hp₂]; exact p₂.val.2.property
        exact ⟨hadj, vertexSplitEndpointRel_inr.mpr ⟨rfl, Subtype.ext hp₂⟩⟩
    obtain ⟨huw₁, hr₁⟩ := he₁
    obtain ⟨huw₂, hr₂⟩ := he₂
    have hr₂' : vertexSplitEndpointRel G U ⟨s(u.val, vertexSplitProj x₁), huw₁⟩
        (vertexSplitProj x₁) x₂ := by
      convert hr₂ using 2
      exact Subtype.ext (congrArg (fun z ↦ s(u.val, z)) hval)
    exact vertexSplitEndpointRel_unique hr₁ hr₂'
  · rintro ⟨w, huw⟩
    obtain ⟨x, hx⟩ :=
        exists_vertexSplitEndpointRel G U ⟨s(u.val, w), huw⟩ (Sym2.mem_mk_right u.val w)
    have hadj : (G.vertexSplit U).Adj (.inl u) x :=
      ⟨u.val, w, huw, vertexSplitEndpointRel_inl.mpr rfl, hx⟩
    exact ⟨⟨x, hadj⟩, Subtype.ext (vertexSplitEndpointRel_proj hx)⟩

@[simp]
theorem vertexSplitNeighborEquivInl_apply_coe {V : Type*} (G : SimpleGraph V) (U : Set V)
    (u : {v : V // v ∉ U}) (x : (G.vertexSplit U).neighborSet (.inl u)) :
    (G.vertexSplitNeighborEquivInl U u x : V) = vertexSplitProj x.val := by
  dsimp only [vertexSplitNeighborEquivInl]
  exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ x)

/-- Unsplit vertices `.inl u` preserve their neighborhood cardinality in `G.vertexSplit U`. -/
@[simp]
theorem ncard_neighborSet_vertexSplit_inl {V : Type*} (G : SimpleGraph V) (U : Set V)
    (u : {v : V // v ∉ U}) :
    ((G.vertexSplit U).neighborSet (.inl u)).ncard = (G.neighborSet u.val).ncard := by
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr (G.vertexSplitNeighborEquivInl U u)

/-- If `G` has no isolated vertices, then `G.vertexSplit U` has no isolated vertices. -/
theorem exists_adj_vertexSplit {V : Type*} {G : SimpleGraph V} (U : Set V)
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) (x : VertexSplitVert G U) :
    ∃ y : VertexSplitVert G U, (G.vertexSplit U).Adj x y := by
  rcases x with u | p
  · obtain ⟨w, huw⟩ := hno u.val
    let y := (G.vertexSplitNeighborEquivInl U u).symm ⟨w, huw⟩
    exact ⟨y.val, y.property⟩
  · obtain ⟨z, hz⟩ := exists_neighborSet_vertexSplit_inr_eq_singleton G U p
    have hz_mem : z ∈ (G.vertexSplit U).neighborSet (.inr p) := by simp [hz]
    exact ⟨z, hz_mem⟩

/-- Pushforward of edges along `vertexSplitProjHom` is a bijection between
`(G.vertexSplit U).edgeSet` and `G.edgeSet`. -/
noncomputable def vertexSplitEdgeEquiv {V : Type*} (G : SimpleGraph V) (U : Set V) :
    (G.vertexSplit U).edgeSet ≃ G.edgeSet := by
  refine Equiv.ofBijective (G.vertexSplitProjHom U).mapEdgeSet ⟨?_, ?_⟩
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    apply Subtype.ext
    dsimp only
    have h₁ : e₁ = s((Quot.out e₁).1, (Quot.out e₁).2) := (sym2_out_mk_eq e₁).symm
    have h₂ : e₂ = s((Quot.out e₂).1, (Quot.out e₂).2) := (sym2_out_mk_eq e₂).symm
    have hadj₁ : (G.vertexSplit U).Adj (Quot.out e₁).1 (Quot.out e₁).2 := by
      rwa [← mem_edgeSet, ← h₁]
    have hadj₂ : (G.vertexSplit U).Adj (Quot.out e₂).1 (Quot.out e₂).2 := by
      rwa [← mem_edgeSet, ← h₂]
    obtain ⟨u₁, v₁, huv₁, hx₁, hy₁⟩ := hadj₁
    obtain ⟨u₂, v₂, huv₂, hx₂, hy₂⟩ := hadj₂
    have hmap₁ : ((G.vertexSplitProjHom U).mapEdgeSet ⟨e₁, he₁⟩ : Sym2 V) = s(u₁, v₁) := by
      rw [Hom.mapEdgeSet_coe]
      change Sym2.map (G.vertexSplitProjHom U) e₁ = s(u₁, v₁)
      rw [h₁]
      change s(G.vertexSplitProjHom U (Quot.out e₁).1,
        G.vertexSplitProjHom U (Quot.out e₁).2) = s(u₁, v₁)
      rw [vertexSplitProjHom_apply, vertexSplitProjHom_apply,
        vertexSplitEndpointRel_proj hx₁, vertexSplitEndpointRel_proj hy₁]
    have hmap₂ : ((G.vertexSplitProjHom U).mapEdgeSet ⟨e₂, he₂⟩ : Sym2 V) = s(u₂, v₂) := by
      rw [Hom.mapEdgeSet_coe]
      change Sym2.map (G.vertexSplitProjHom U) e₂ = s(u₂, v₂)
      rw [h₂]
      change s(G.vertexSplitProjHom U (Quot.out e₂).1,
        G.vertexSplitProjHom U (Quot.out e₂).2) = s(u₂, v₂)
      rw [vertexSplitProjHom_apply, vertexSplitProjHom_apply,
        vertexSplitEndpointRel_proj hx₂, vertexSplitEndpointRel_proj hy₂]
    have hsym : s(u₁, v₁) = s(u₂, v₂) :=
      hmap₁.symm.trans ((congrArg Subtype.val h).trans hmap₂)
    have he_eq : (⟨s(u₁, v₁), huv₁⟩ : G.edgeSet) = ⟨s(u₂, v₂), huv₂⟩ := Subtype.ext hsym
    rw [h₁, h₂]
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [vertexSplitEndpointRel_unique hx₁ hx₂, vertexSplitEndpointRel_unique hy₁ hy₂]
    · rw [vertexSplitEndpointRel_unique hx₁ (he_eq ▸ hy₂),
        vertexSplitEndpointRel_unique hy₁ (he_eq ▸ hx₂), Sym2.eq_swap]
  · intro e
    let u : V := (Quot.out (e : Sym2 V)).1
    let v : V := (Quot.out (e : Sym2 V)).2
    have huv_sym : s(u, v) = (e : Sym2 V) := sym2_out_mk_eq (e : Sym2 V)
    have huv : G.Adj u v := by
      rw [← mem_edgeSet, huv_sym]
      exact e.property
    have he_mk : (⟨s(u, v), huv⟩ : G.edgeSet) = e := Subtype.ext huv_sym
    have hu_mem : u ∈ (e : Sym2 V) := by
      rw [← huv_sym]; exact Sym2.mem_mk_left u v
    have hv_mem : v ∈ (e : Sym2 V) := by
      rw [← huv_sym]; exact Sym2.mem_mk_right u v
    obtain ⟨x, hx⟩ := exists_vertexSplitEndpointRel G U e hu_mem
    obtain ⟨y, hy⟩ := exists_vertexSplitEndpointRel G U e hv_mem
    have hadj : (G.vertexSplit U).Adj x y :=
      ⟨u, v, huv, he_mk.symm ▸ hx, he_mk.symm ▸ hy⟩
    refine ⟨⟨s(x, y), hadj⟩, Subtype.ext ?_⟩
    rw [Hom.mapEdgeSet_coe]
    change s(G.vertexSplitProjHom U x, G.vertexSplitProjHom U y) = (e : Sym2 V)
    rw [vertexSplitProjHom_apply, vertexSplitProjHom_apply,
      vertexSplitEndpointRel_proj hx, vertexSplitEndpointRel_proj hy, huv_sym]

@[simp]
theorem vertexSplitEdgeEquiv_apply {V : Type*} (G : SimpleGraph V) (U : Set V)
    (e : (G.vertexSplit U).edgeSet) :
    G.vertexSplitEdgeEquiv U e = (G.vertexSplitProjHom U).mapEdgeSet e := by
  dsimp only [vertexSplitEdgeEquiv]
  exact Equiv.ofBijective_apply _ _ e

/-- Vertex splitting preserves the natural cardinality of the edge set. -/
@[simp]
theorem ncard_edgeSet_vertexSplit {V : Type*} (G : SimpleGraph V) (U : Set V) :
    (G.vertexSplit U).edgeSet.ncard = G.edgeSet.ncard := by
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr (G.vertexSplitEdgeEquiv U)

/-- Vertex splitting preserves the finite edge count `#G.edgeFinset`. -/
@[simp]
theorem card_edgeFinset_vertexSplit {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Set V)
    [DecidableRel G.Adj] [Fintype (VertexSplitVert G U)]
    [DecidableRel (G.vertexSplit U).Adj] :
    (G.vertexSplit U).edgeFinset.card = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_vertexSplit,
    ← coe_edgeFinset, Set.ncard_coe_finset]

/-- Projecting any vertex cover of `G.vertexSplit U` along `vertexSplitProj` yields a vertex cover
of `G`. -/
theorem IsVertexCover.image_vertexSplitProj {V : Type*} {G : SimpleGraph V} {U : Set V}
    {C : Set (VertexSplitVert G U)} (hC : (G.vertexSplit U).IsVertexCover C) :
    G.IsVertexCover (vertexSplitProj '' C) := by
  intro u v huv
  obtain ⟨x, hx⟩ :=
    exists_vertexSplitEndpointRel G U ⟨s(u, v), huv⟩ (Sym2.mem_mk_left u v)
  obtain ⟨y, hy⟩ :=
    exists_vertexSplitEndpointRel G U ⟨s(u, v), huv⟩ (Sym2.mem_mk_right u v)
  have hadj : (G.vertexSplit U).Adj x y := ⟨u, v, huv, hx, hy⟩
  rcases hC hadj with hxC | hyC
  · exact Or.inl ⟨x, hxC, vertexSplitEndpointRel_proj hx⟩
  · exact Or.inr ⟨y, hyC, vertexSplitEndpointRel_proj hy⟩

/-- Vertex splitting never decreases the vertex cover number:
`G.vertexCoverNum ≤ (G.vertexSplit U).vertexCoverNum`. -/
theorem vertexCoverNum_le_vertexCoverNum_vertexSplit {V : Type*} (G : SimpleGraph V)
    (U : Set V) : G.vertexCoverNum ≤ (G.vertexSplit U).vertexCoverNum := by
  obtain ⟨C, hC_card, hC⟩ := vertexCoverNum_exists (G.vertexSplit U)
  exact hC.image_vertexSplitProj.vertexCoverNum_le.trans
    ((Set.encard_image_le vertexSplitProj C).trans_eq hC_card)

/-- `k`-colorability is preserved under vertex splitting. -/
theorem Colorable.vertexSplit {V : Type*} {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k)
    (U : Set V) : (G.vertexSplit U).Colorable k :=
  hG.of_hom (G.vertexSplitProjHom U)

/-- Bipartiteness is preserved under vertex splitting. -/
theorem IsBipartite.vertexSplit {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite)
    (U : Set V) : (G.vertexSplit U).IsBipartite :=
  Colorable.vertexSplit hG U

/-- Acyclicity is preserved under vertex splitting. -/
theorem IsAcyclic.vertexSplit {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (U : Set V) :
    (G.vertexSplit U).IsAcyclic := by
  intro x c hc
  let p : G.Walk (vertexSplitProj x) (vertexSplitProj x) := c.map (G.vertexSplitProjHom U)
  have hp_trail : p.IsTrail := by
    rw [Walk.isTrail_def]
    change (c.map (G.vertexSplitProjHom U)).edges.Nodup
    rw [Walk.edges_map]
    refine c.isTrail_def.mp hc.isTrail |>.map_on ?_
    intro e₁ he₁ e₂ he₂ heq
    have h₁ : e₁ ∈ (G.vertexSplit U).edgeSet := c.edges_subset_edgeSet he₁
    have h₂ : e₂ ∈ (G.vertexSplit U).edgeSet := c.edges_subset_edgeSet he₂
    have hinj : G.vertexSplitEdgeEquiv U ⟨e₁, h₁⟩ = G.vertexSplitEdgeEquiv U ⟨e₂, h₂⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((G.vertexSplitEdgeEquiv U).injective hinj)
  have hp_path : p.IsPath := (hG.isPath_iff_isTrail p).mpr hp_trail
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons hadj c' =>
    have hsup : p.support = vertexSplitProj x :: (c'.map (G.vertexSplitProjHom U)).support :=
      Walk.support_cons _ _
    have hnodup := hp_path.support_nodup
    rw [hsup, List.nodup_cons] at hnodup
    exact hnodup.1 (Walk.end_mem_support _)

/-- Quantitative blow-up embedding theorem: if `G` is a finite `(p - 1)`-colorable simple graph
and `Fintype.card V + Nat.card G.edgeSet ≤ N`, then `G.edgeBlowUp (p + 1)` embeds as a subgraph of
`(G.vertexSplit U).join (turanGraph ((p - 1) * N) (p - 1))`. -/
theorem edgeBlowUp_isContained_vertexSplit_join_turanGraph_of_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {p N : ℕ} (hcol : G.Colorable (p - 1)) (U : Set V)
    (hN : Fintype.card V + Nat.card G.edgeSet ≤ N) :
    G.edgeBlowUp (p + 1) ⊑ (G.vertexSplit U).join (turanGraph ((p - 1) * N) (p - 1)) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hN' : Fintype.card (V ⊕ G.edgeSet) ≤ N := by
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := G.edgeSet)]
    exact hN
  let idx : V ⊕ G.edgeSet ↪ Fin N :=
    (Fintype.equivFin (V ⊕ G.edgeSet)).toEmbedding.trans (Fin.castLEEmb hN')
  obtain ⟨c⟩ := hcol
  have hp_eq : (p + 1) - 2 = p - 1 := by omega
  let a : G.edgeSet → V := fun e ↦ (Quot.out (e : Sym2 V)).1
  let b : G.edgeSet → V := fun e ↦ (Quot.out (e : Sym2 V)).2
  have hab_eq : ∀ e : G.edgeSet, s(a e, b e) = (e : Sym2 V) := fun e ↦ sym2_out_mk_eq (e : Sym2 V)
  have ha_mem : ∀ e : G.edgeSet, a e ∈ (e : Sym2 V) := fun e ↦ by
    rw [← hab_eq e]; exact Sym2.mem_mk_left _ _
  have hb_mem : ∀ e : G.edgeSet, b e ∈ (e : Sym2 V) := fun e ↦ by
    rw [← hab_eq e]; exact Sym2.mem_mk_right _ _
  have hab_adj : ∀ e : G.edgeSet, G.Adj (a e) (b e) := fun e ↦ by
    rw [← mem_edgeSet, hab_eq e]; exact e.property
  let φInr : G.edgeSet → Fin ((p + 1) - 2) →
      VertexSplitVert G U ⊕ (Fin (p - 1) × Fin N) := fun e i ↦
    if ha : a e ∈ U ∧ i.cast hp_eq = c (a e) then .inl (.inr ⟨(a e, e), ⟨ha.1, ha_mem e⟩⟩)
    else if hb : b e ∈ U ∧ i.cast hp_eq = c (b e) then .inl (.inr ⟨(b e, e), ⟨hb.1, hb_mem e⟩⟩)
    else .inr (i.cast hp_eq, idx (.inr e))
  have hφInr_cases : ∀ (e : G.edgeSet) (i : Fin ((p + 1) - 2)),
      (∃ ha : a e ∈ U ∧ i.cast hp_eq = c (a e),
        φInr e i = .inl (.inr ⟨(a e, e), ⟨ha.1, ha_mem e⟩⟩)) ∨
      ((¬ (a e ∈ U ∧ i.cast hp_eq = c (a e))) ∧
        ∃ hb : b e ∈ U ∧ i.cast hp_eq = c (b e),
          φInr e i = .inl (.inr ⟨(b e, e), ⟨hb.1, hb_mem e⟩⟩)) ∨
      ((¬ (a e ∈ U ∧ i.cast hp_eq = c (a e))) ∧
        (¬ (b e ∈ U ∧ i.cast hp_eq = c (b e))) ∧
        φInr e i = .inr (i.cast hp_eq, idx (.inr e))) := by
    intro e i
    dsimp only [φInr]
    split_ifs with ha hb
    · exact Or.inl ⟨ha, rfl⟩
    · exact Or.inr (Or.inl ⟨ha, hb, rfl⟩)
    · exact Or.inr (Or.inr ⟨ha, hb, rfl⟩)
  let φ : V ⊕ (G.edgeSet × Fin ((p + 1) - 2)) →
      VertexSplitVert G U ⊕ (Fin (p - 1) × Fin N) := fun x ↦
    match x with
    | .inl u =>
      if hu : u ∈ U then .inr (c u, idx (.inl u)) else .inl (.inl ⟨u, hu⟩)
    | .inr (e, i) => φInr e i
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    cases x with
    | inl u₁ =>
      cases y with
      | inl u₂ =>
        dsimp only [φ] at hxy
        by_cases h₁ : u₁ ∈ U <;> by_cases h₂ : u₂ ∈ U <;>
          simp only [h₁, h₂, ↓reduceDIte] at hxy
        · have hidx : idx (.inl u₁) = idx (.inl u₂) := (Prod.mk.inj (Sum.inr.inj hxy)).2
          exact congrArg Sum.inl (Sum.inl.inj (idx.injective hidx))
        · cases hxy
        · cases hxy
        · exact congrArg Sum.inl (Subtype.mk.inj (Sum.inl.inj (Sum.inl.inj hxy)))
      | inr q =>
        rcases q with ⟨e, i⟩
        dsimp only [φ] at hxy
        by_cases hu : u₁ ∈ U <;> simp only [hu, ↓reduceDIte] at hxy
        · rcases hφInr_cases e i with ⟨_, hφ⟩ | ⟨_, _, hφ⟩ | ⟨_, _, hφ⟩ <;> rw [hφ] at hxy
          · cases hxy
          · cases hxy
          · have hidx : idx (.inl u₁) = idx (.inr e) := (Prod.mk.inj (Sum.inr.inj hxy)).2
            cases idx.injective hidx
        · rcases hφInr_cases e i with ⟨_, hφ⟩ | ⟨_, _, hφ⟩ | ⟨_, _, hφ⟩ <;> rw [hφ] at hxy <;>
            cases hxy
    | inr p₁ =>
      rcases p₁ with ⟨e₁, i₁⟩
      cases y with
      | inl u₂ =>
        dsimp only [φ] at hxy
        by_cases hu : u₂ ∈ U <;> simp only [hu, ↓reduceDIte] at hxy
        · rcases hφInr_cases e₁ i₁ with ⟨_, hφ⟩ | ⟨_, _, hφ⟩ | ⟨_, _, hφ⟩ <;> rw [hφ] at hxy
          · cases hxy
          · cases hxy
          · have hidx : idx (.inr e₁) = idx (.inl u₂) := (Prod.mk.inj (Sum.inr.inj hxy)).2
            cases idx.injective hidx
        · rcases hφInr_cases e₁ i₁ with ⟨_, hφ⟩ | ⟨_, _, hφ⟩ | ⟨_, _, hφ⟩ <;> rw [hφ] at hxy <;>
            cases hxy
      | inr p₂ =>
        rcases p₂ with ⟨e₂, i₂⟩
        dsimp only [φ] at hxy
        rcases hφInr_cases e₁ i₁ with ⟨ha₁, hφ₁⟩ | ⟨_, hb₁, hφ₁⟩ | ⟨_, _, hφ₁⟩ <;>
          rcases hφInr_cases e₂ i₂ with ⟨ha₂, hφ₂⟩ | ⟨_, hb₂, hφ₂⟩ | ⟨_, _, hφ₂⟩ <;>
          rw [hφ₁, hφ₂] at hxy
        · rcases Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj (Sum.inl.inj hxy))) with ⟨_, rfl⟩
          have hi : i₁.cast hp_eq = i₂.cast hp_eq := ha₁.2.trans ha₂.2.symm
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi)))
        · rcases Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj (Sum.inl.inj hxy))) with ⟨hv_eq, rfl⟩
          exact False.elim ((hab_adj e₁).ne hv_eq)
        · cases hxy
        · rcases Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj (Sum.inl.inj hxy))) with ⟨hv_eq, rfl⟩
          exact False.elim ((hab_adj e₁).ne hv_eq.symm)
        · rcases Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj (Sum.inl.inj hxy))) with ⟨_, rfl⟩
          have hi : i₁.cast hp_eq = i₂.cast hp_eq := hb₁.2.trans hb₂.2.symm
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi)))
        · cases hxy
        · cases hxy
        · cases hxy
        · rcases Prod.mk.inj (Sum.inr.inj hxy) with ⟨hi, hidx⟩
          have he : e₁ = e₂ := Sum.inr.inj (idx.injective hidx)
          exact congrArg Sum.inr (Prod.ext he (Fin.ext (by simpa using congrArg Fin.val hi)))
  have hφ_adj_inl_inr : ∀ (u : V) (e : G.edgeSet) (i : Fin ((p + 1) - 2)),
      u ∈ (e : Sym2 V) →
      ((G.vertexSplit U).join (completeEquipartiteGraph (p - 1) N)).Adj
        (φ (.inl u)) (φ (.inr (e, i))) := by
    intro u e i hu_mem
    have hu_ab : u = a e ∨ u = b e := by
      rw [← hab_eq e, Sym2.mem_iff] at hu_mem
      exact hu_mem
    dsimp only [φ]
    by_cases hu : u ∈ U <;> simp only [hu, ↓reduceDIte]
    · rcases hφInr_cases e i with ⟨_, hφ⟩ | ⟨_, _, hφ⟩ | ⟨ha, hb, hφ⟩ <;> rw [hφ]
      · exact join_adj_inr_inl _ _
      · exact join_adj_inr_inl _ _
      · rw [join_adj_inr, completeEquipartiteGraph_adj]
        dsimp only
        rcases hu_ab with rfl | rfl
        · exact fun h ↦ ha ⟨hu, h.symm⟩
        · exact fun h ↦ hb ⟨hu, h.symm⟩
    · rcases hφInr_cases e i with ⟨ha, hφ⟩ | ⟨_, hb, hφ⟩ | ⟨_, _, hφ⟩ <;> rw [hφ]
      · rw [join_adj_inl, vertexSplit_adj_inl_inr]
        dsimp only
        rcases hu_ab with rfl | rfl
        · exact False.elim (hu ha.1)
        · rw [← hab_eq e, Sym2.eq_swap]
      · rw [join_adj_inl, vertexSplit_adj_inl_inr]
        dsimp only
        rcases hu_ab with rfl | rfl
        · exact (hab_eq e).symm
        · exact False.elim (hu hb.1)
      · exact join_adj_inl_inr _ _
  let copyEquip : Copy (G.edgeBlowUp (p + 1))
      ((G.vertexSplit U).join (completeEquipartiteGraph (p - 1) N)) :=
    { toHom :=
        { toFun := φ
          map_rel' := by
            intro x y hxy
            cases x with
            | inl u =>
              cases y with
              | inl v =>
                dsimp only [φ]
                by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
                  simp only [hu, hv, ↓reduceDIte]
                · rw [join_adj_inr, completeEquipartiteGraph_adj]
                  exact c.valid hxy
                · exact join_adj_inr_inl _ _
                · exact join_adj_inl_inr _ _
                · exact join_adj_inl.mpr (vertexSplit_adj_inl_inl.mpr hxy)
              | inr q =>
                rcases q with ⟨e, i⟩
                exact hφ_adj_inl_inr u e i hxy
            | inr p₁ =>
              rcases p₁ with ⟨e₁, i₁⟩
              cases y with
              | inl v =>
                exact ((G.vertexSplit U).join (completeEquipartiteGraph (p - 1) N)).adj_symm
                  (hφ_adj_inl_inr v e₁ i₁ hxy)
              | inr p₂ =>
                rcases p₂ with ⟨e₂, i₂⟩
                rcases hxy with ⟨rfl, hi⟩
                have hi' : i₁.cast hp_eq ≠ i₂.cast hp_eq := fun h ↦
                  hi (Fin.ext (by simpa using congrArg Fin.val h))
                dsimp only [φ]
                rcases hφInr_cases e₁ i₁ with ⟨ha₁, hφ₁⟩ | ⟨_, hb₁, hφ₁⟩ | ⟨_, _, hφ₁⟩ <;>
                  rcases hφInr_cases e₁ i₂ with ⟨ha₂, hφ₂⟩ | ⟨_, hb₂, hφ₂⟩ | ⟨_, _, hφ₂⟩ <;>
                  rw [hφ₁, hφ₂]
                · exact False.elim (hi' (ha₁.2.trans ha₂.2.symm))
                · rw [join_adj_inl, vertexSplit_adj_inr_inr]
                  exact ⟨rfl, (hab_adj e₁).ne⟩
                · exact join_adj_inl_inr _ _
                · rw [join_adj_inl, vertexSplit_adj_inr_inr]
                  exact ⟨rfl, (hab_adj e₁).ne.symm⟩
                · exact False.elim (hi' (hb₁.2.trans hb₂.2.symm))
                · exact join_adj_inl_inr _ _
                · exact join_adj_inr_inl _ _
                · exact join_adj_inr_inl _ _
                · rw [join_adj_inr, completeEquipartiteGraph_adj]
                  exact hi' }
      injective' := hφ_inj }
  exact ⟨(Iso.joinCongr Iso.refl completeEquipartiteGraph.turanGraph).toCopy.comp copyEquip⟩

/-- Blow-up embedding theorem: for any finite `(p - 1)`-colorable simple graph `G` and any vertex
subset `U : Set V`, there exists `N : ℕ` such that `G.edgeBlowUp (p + 1)` embeds as a subgraph of
`(G.vertexSplit U).join (turanGraph ((p - 1) * N) (p - 1))`. -/
theorem edgeBlowUp_isContained_vertexSplit_join_turanGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) {p : ℕ} (hcol : G.Colorable (p - 1)) (U : Set V) :
    ∃ N : ℕ, G.edgeBlowUp (p + 1) ⊑
      (G.vertexSplit U).join (turanGraph ((p - 1) * N) (p - 1)) := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V + Nat.card G.edgeSet,
    G.edgeBlowUp_isContained_vertexSplit_join_turanGraph_of_le hcol U le_rfl⟩

end VertexSplit

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete witness: the $3$-clique edge blow-up of $K_2$ has chromatic number $3$, while
$h(7, 2, 3) = 17$ strictly exceeds $h'(7, 2, 3) = 16$. -/
theorem edgeBlowUp_and_apexTuran_witness :
    ((completeGraph (Fin 2)).edgeBlowUp 3).chromaticNumber = 3 ∧
      turanApexEdgeCount 7 2 3 = 17 ∧
      turanIndepEdgeCount 7 2 3 = 16 := by
  refine ⟨?_, ?_, ?_⟩
  · apply chromaticNumber_edgeBlowUp (by decide)
    · intro hbot
      have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
      rw [hbot] at hadj
      exact hadj
    · exact (colorable_of_fintype (completeGraph (Fin 2))).mono (by decide)
  · simp [turanApexEdgeCount_def, turanNumber_two]
  · simp [turanIndepEdgeCount_def, turanNumber_two]

end Witnesses

end SimpleGraph
