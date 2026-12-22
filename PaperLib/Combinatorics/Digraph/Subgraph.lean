module

public import PaperLib.Combinatorics.Digraph.Copy

/-!
# Subgraphs of a Directed Graph

Genuine vertex-and-arc subdigraphs `Digraph.Subgraph D` of a directed graph `D : Digraph V`,
intrinsic neighborhood and semidegree invariants (`Set.ncard` and `sInf`-based, independent of
`[Fintype]` and `[Decidable]` instances), bridges to `Digraph.Copy` and `Digraph.ContainsCopy`,
and finite witnesses on `Fin 3`:

1. **Subdigraph structure, order, and arc reversal**: `Digraph.Subgraph` (bundled vertex set and
   arc relation closed under endpoints and contained in `D.Adj`), `PartialOrder (D.Subgraph)`,
   `BoundedOrder (D.Subgraph)` (`⊤`, `⊥`), and arc reversal `Subgraph.reverse`.
2. **Coercions, spanning/induced subdigraphs, and `toSubgraph`**: intrinsic digraph coercion
   `Subgraph.coe`, spanning digraph coercion `Subgraph.spanningCoe`, looplessness and asymmetry
   inheritance, `Subgraph.IsSpanning`, `Subgraph.IsInduced`, `Digraph.induceSubgraph`,
   `Subgraph.induce`, and `Digraph.toSubgraph`.
3. **Bridges with `Digraph.Copy` and `Digraph.ContainsCopy`**: `Subgraph.toCopy`,
   `Subgraph.containsCopy`, `Copy.toSubgraph`, and `Copy.isoToSubgraphCoe`.
4. **Intrinsic neighborhoods, vertex cardinality, and semidegrees**: `Subgraph.outNeighborSet`,
   `Subgraph.inNeighborSet`, `Subgraph.outDegree`, `Subgraph.inDegree`, `Subgraph.vertCard`,
   `Subgraph.minOutDegree`, `Subgraph.minInDegree`, and `Subgraph.minSemidegree`, together with
   ambient and cardinality bounds, nonempty-guarded nat/real minimum characterizations,
   `Subgraph.coe` / `Digraph.induceSubgraph` / `Digraph.toSubgraph` comparisons, and
   `Digraph.exists_subgraph_of_containsCopy`.
5. **Non-vacuity, inducedness, and sharpness witnesses on `Fin 3`**: spanning vs. non-spanning
   and induced vs. non-induced subdigraphs on `directedCycle 3`, copy extraction into `⊤`, and
   sharpness of looplessness for `minSemidegree < vertCard`.

## Main declarations

- `Digraph.Subgraph`, `Digraph.Subgraph.instPartialOrderSubgraph`,
  `Digraph.Subgraph.instBoundedOrderSubgraph`, `Digraph.Subgraph.reverse`
- `Digraph.Subgraph.coe`, `Digraph.Subgraph.isLoopless`, `Digraph.Subgraph.isOriented`,
  `Digraph.Subgraph.IsSpanning`, `Digraph.Subgraph.IsInduced`, `Digraph.Subgraph.spanningCoe`,
  `Digraph.induceSubgraph`, `Digraph.Subgraph.induce`, `Digraph.toSubgraph`
- `Digraph.Subgraph.toCopy`, `Digraph.Subgraph.containsCopy`, `Digraph.Copy.toSubgraph`,
  `Digraph.Copy.isoToSubgraphCoe`
- `Digraph.Subgraph.outNeighborSet`, `Digraph.Subgraph.inNeighborSet`,
  `Digraph.Subgraph.outDegree`, `Digraph.Subgraph.inDegree`, `Digraph.Subgraph.vertCard`,
  `Digraph.Subgraph.minOutDegree`, `Digraph.Subgraph.minInDegree`,
  `Digraph.Subgraph.minSemidegree`, `Digraph.exists_subgraph_of_containsCopy`
- `Digraph.exists_fin_three_subgraph_spanning_induced_witnesses`,
  `Digraph.exists_fin_three_subgraph_copy_and_loopless_sharpness`

## References

* Andrzej Grzesik, Vojtěch Rödl, Jan Volec, *Subgraphs with a positive minimum semidegree in
  digraphs with large outdegree*, arXiv:2408.06015 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Subdigraph Structure, Order, and Arc Reversal -/

/-- A subdigraph of a directed graph `D : Digraph V`, consisting of a vertex subset `verts`
together with an arc subset `arcs` supported on `verts × verts` and contained in `D.Adj`. -/
structure Subgraph {V : Type*} (D : Digraph V) where
  /-- The vertex set of the subdigraph. -/
  verts : Set V
  /-- The arc set of the subdigraph as a set of ordered vertex pairs. -/
  arcs : Set (V × V)
  /-- Every arc of the subdigraph is an arc of `D`. -/
  adj_sub : ∀ {v w : V}, (v, w) ∈ arcs → D.Adj v w
  /-- Every arc `(v, w)` of the subdigraph has `v ∈ verts`. -/
  head_vert : ∀ {v w : V}, (v, w) ∈ arcs → v ∈ verts
  /-- Every arc `(v, w)` of the subdigraph has `w ∈ verts`. -/
  tail_vert : ∀ {v w : V}, (v, w) ∈ arcs → w ∈ verts

namespace Subgraph

section OrderAndReverse
variable {V : Type*} {D : Digraph V}

/-- The adjacency relation of a subdigraph `H`, holding when `(v, w) ∈ H.arcs`. -/
def Adj (H : D.Subgraph) (v w : V) : Prop := (v, w) ∈ H.arcs

/-- Two subdigraphs are equal when their vertex sets and adjacency relations coincide. -/
@[ext]
theorem ext {H₁ H₂ : D.Subgraph} (hverts : H₁.verts = H₂.verts)
    (hadj : H₁.Adj = H₂.Adj) : H₁ = H₂ := by
  cases H₁ with | mk v₁ a₁ _ _ _ =>
  cases H₂ with | mk v₂ a₂ _ _ _ =>
  cases hverts
  have harcs : a₁ = a₂ := Set.ext fun ⟨v, w⟩ ↦ by
    simpa [Adj] using congr_fun (congr_fun hadj v) w
  cases harcs
  rfl

/-- Every arc of `H` is an arc of the ambient digraph `D`. -/
theorem Adj.adj_sub {H : D.Subgraph} {v w : V} (h : H.Adj v w) : D.Adj v w := H.adj_sub h

/-- The first endpoint of an arc of `H` lies in `H.verts`. -/
theorem Adj.head_vert {H : D.Subgraph} {v w : V} (h : H.Adj v w) : v ∈ H.verts := H.head_vert h

/-- The second endpoint of an arc of `H` lies in `H.verts`. -/
theorem Adj.tail_vert {H : D.Subgraph} {v w : V} (h : H.Adj v w) : w ∈ H.verts := H.tail_vert h

/-- Partial order on `D.Subgraph`: `H₁ ≤ H₂` holds when `H₁.verts ⊆ H₂.verts` and every arc of
`H₁` is an arc of `H₂`. -/
instance instPartialOrderSubgraph : PartialOrder (D.Subgraph) where
  le H₁ H₂ := H₁.verts ⊆ H₂.verts ∧ ∀ ⦃v w : V⦄, H₁.Adj v w → H₂.Adj v w
  le_refl _ := ⟨Set.Subset.rfl, fun _ _ h ↦ h⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, fun _ _ h ↦ h₂₃.2 (h₁₂.2 h)⟩
  le_antisymm _ _ h₁₂ h₂₁ := Subgraph.ext (Set.Subset.antisymm h₁₂.1 h₂₁.1)
    (funext₂ fun _ _ ↦ propext ⟨fun h ↦ h₁₂.2 h, fun h ↦ h₂₁.2 h⟩)

/-- The top subdigraph `⊤ : D.Subgraph`, with vertex set `Set.univ` and adjacency `D.Adj`. -/
instance instTopSubgraph : Top (D.Subgraph) where
  top :=
    { verts := Set.univ
      arcs := {p | D.Adj p.1 p.2}
      adj_sub := id
      head_vert := fun _ ↦ Set.mem_univ _
      tail_vert := fun _ ↦ Set.mem_univ _ }

/-- The bottom subdigraph `⊥ : D.Subgraph`, with empty vertex set and no arcs. -/
instance instBotSubgraph : Bot (D.Subgraph) where
  bot :=
    { verts := ∅
      arcs := ∅
      adj_sub := False.elim
      head_vert := False.elim
      tail_vert := False.elim }

/-- Bounded order on `D.Subgraph` with top `⊤` and bottom `⊥`. -/
instance instBoundedOrderSubgraph : BoundedOrder (D.Subgraph) where
  le_top H := ⟨Set.subset_univ _, fun _ _ h ↦ H.adj_sub h⟩
  bot_le _ := ⟨Set.empty_subset _, fun _ _ ↦ False.elim⟩

/-- Default inhabited instance on `D.Subgraph`, given by `⊥`. -/
instance instInhabitedSubgraph : Inhabited (D.Subgraph) := ⟨⊥⟩

/-- Characterization of subdigraph inclusion `H₁ ≤ H₂`. -/
theorem le_iff {H₁ H₂ : D.Subgraph} :
    H₁ ≤ H₂ ↔ H₁.verts ⊆ H₂.verts ∧ ∀ ⦃v w : V⦄, H₁.Adj v w → H₂.Adj v w := .rfl

/-- Inclusion of subdigraphs implies inclusion of their vertex sets. -/
@[gcongr] theorem verts_mono {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) : H₁.verts ⊆ H₂.verts := h.1

/-- Inclusion of subdigraphs preserves adjacency. -/
theorem adj_mono {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) {v w : V} (hadj : H₁.Adj v w) :
    H₂.Adj v w := h.2 hadj

/-- The vertex set of `⊤ : D.Subgraph` is `Set.univ`. -/
@[simp] theorem top_verts : (⊤ : D.Subgraph).verts = Set.univ := rfl

/-- Adjacency in `⊤ : D.Subgraph` coincides with `D.Adj`. -/
@[simp, grind =] theorem top_adj (v w : V) : (⊤ : D.Subgraph).Adj v w ↔ D.Adj v w := .rfl

/-- The vertex set of `⊥ : D.Subgraph` is empty. -/
@[simp] theorem bot_verts : (⊥ : D.Subgraph).verts = ∅ := rfl

/-- The bottom subdigraph `⊥ : D.Subgraph` has no arcs. -/
@[simp, grind =] theorem bot_adj (v w : V) : (⊥ : D.Subgraph).Adj v w ↔ False := .rfl

/-- A subdigraph equals `⊥` if and only if its vertex set is empty. -/
theorem eq_bot_iff_verts_eq_empty (H : D.Subgraph) : H = ⊥ ↔ H.verts = ∅ :=
  ⟨(· ▸ bot_verts), fun h ↦ Subgraph.ext (h ▸ bot_verts (D := D)) <|
    funext₂ fun _ _ ↦ propext ⟨fun hadj ↦ by simpa [h] using H.head_vert hadj, False.elim⟩⟩

/-- A subdigraph differs from `⊥` if and only if its vertex set is nonempty. -/
theorem ne_bot_iff_verts_nonempty (H : D.Subgraph) : H ≠ ⊥ ↔ H.verts.Nonempty :=
  H.eq_bot_iff_verts_eq_empty.not.trans Set.ne_empty_iff_nonempty

/-- The converse subdigraph `H.reverse : D.reverse.Subgraph`, keeping `H.verts` and reversing
all arcs. -/
def reverse (H : D.Subgraph) : D.reverse.Subgraph where
  verts := H.verts
  arcs := {p | H.Adj p.2 p.1}
  adj_sub h := H.adj_sub h
  head_vert h := H.tail_vert h
  tail_vert h := H.head_vert h

/-- Definitional unfolding of `Digraph.Subgraph.reverse`. -/
lemma reverse_def (H : D.Subgraph) :
    H.reverse = ⟨H.verts, {p | H.Adj p.2 p.1},
      fun h ↦ H.adj_sub h, fun h ↦ H.tail_vert h, fun h ↦ H.head_vert h⟩ := rfl

/-- The vertex set of `H.reverse` equals `H.verts`. -/
@[simp] theorem reverse_verts (H : D.Subgraph) : H.reverse.verts = H.verts := rfl

/-- Adjacency in `H.reverse` reverses the endpoints of `H.Adj`. -/
@[simp, grind =] theorem reverse_adj (H : D.Subgraph) (v w : V) :
    H.reverse.Adj v w ↔ H.Adj w v := .rfl

/-- Arc reversal on subdigraphs is an involution. -/
@[simp] theorem reverse_reverse (H : D.Subgraph) : H.reverse.reverse = H := by
  cases H; rfl

@[simp] theorem reverse_top : (⊤ : D.Subgraph).reverse = (⊤ : D.reverse.Subgraph) := rfl

@[simp] theorem reverse_bot : (⊥ : D.Subgraph).reverse = (⊥ : D.reverse.Subgraph) := rfl

/-- Arc reversal on subdigraphs is monotone. -/
@[gcongr] theorem reverse_mono {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) :
    H₁.reverse ≤ H₂.reverse := ⟨h.1, fun _ _ hadj ↦ h.2 hadj⟩

@[simp] theorem reverse_le_reverse_iff {H₁ H₂ : D.Subgraph} :
    H₁.reverse ≤ H₂.reverse ↔ H₁ ≤ H₂ :=
  ⟨fun h ↦ ⟨h.1, fun _ _ hadj ↦ h.2 hadj⟩, fun h ↦ reverse_mono h⟩

end OrderAndReverse

/-! ### Section 2: Coercions, Spanning and Induced Subdigraphs, and `toSubgraph` -/

section CoeAndInduced
variable {V : Type*} {D : Digraph V}

/-- The intrinsic digraph `H.coe : Digraph H.verts` associated to a subdigraph `H`. -/
def coe (H : D.Subgraph) : Digraph H.verts := ⟨fun u v ↦ H.Adj u.val v.val⟩

/-- Definitional unfolding of `Digraph.Subgraph.coe`. -/
lemma coe_def (H : D.Subgraph) : H.coe = ⟨fun u v ↦ H.Adj u.val v.val⟩ := rfl

/-- Adjacency in `H.coe` agrees with `H.Adj` on the underlying vertices. -/
@[simp, grind =] theorem coe_adj (H : D.Subgraph) (u v : H.verts) :
    H.coe.Adj u v ↔ H.Adj u.val v.val := .rfl

/-- Coercion to `Digraph H.verts` commutes with arc reversal. -/
theorem coe_reverse (H : D.Subgraph) : H.reverse.coe = H.coe.reverse := rfl

/-- Any subdigraph of a loopless digraph has a loopless intrinsic digraph `H.coe`. -/
theorem isLoopless (H : D.Subgraph) (hD : D.IsLoopless) : H.coe.IsLoopless :=
  fun v hv ↦ hD v.val (H.adj_sub hv)

/-- Any subdigraph of an oriented digraph has an oriented intrinsic digraph `H.coe`. -/
theorem isOriented (H : D.Subgraph) (hD : D.IsOriented) : H.coe.IsOriented :=
  fun _ _ huv hvu ↦ hD (H.adj_sub huv) (H.adj_sub hvu)

/-- A subdigraph `H` of `D` is spanning if every vertex of `V` lies in `H.verts`. -/
def IsSpanning (H : D.Subgraph) : Prop := ∀ v : V, v ∈ H.verts

/-- Definitional unfolding of `Digraph.Subgraph.IsSpanning`. -/
lemma isSpanning_def (H : D.Subgraph) : H.IsSpanning = ∀ v : V, v ∈ H.verts := rfl

/-- Characterization of `Digraph.Subgraph.IsSpanning` via `H.verts = Set.univ`. -/
theorem isSpanning_iff {H : D.Subgraph} : H.IsSpanning ↔ H.verts = Set.univ :=
  Set.eq_univ_iff_forall.symm

/-- Extracting `H.verts = Set.univ` from `H.IsSpanning`. -/
theorem IsSpanning.verts_eq_univ {H : D.Subgraph} (h : H.IsSpanning) : H.verts = Set.univ :=
  isSpanning_iff.mp h

/-- Every vertex belongs to a spanning subdigraph. -/
theorem IsSpanning.mem {H : D.Subgraph} (h : H.IsSpanning) (v : V) : v ∈ H.verts := h v

@[simp] theorem isSpanning_top : (⊤ : D.Subgraph).IsSpanning := Set.mem_univ

/-- A subdigraph `H` of `D` is induced if every arc of `D` with both endpoints in `H.verts` is
already an arc of `H`. -/
def IsInduced (H : D.Subgraph) : Prop :=
  ∀ ⦃v⦄, v ∈ H.verts → ∀ ⦃w⦄, w ∈ H.verts → D.Adj v w → H.Adj v w

/-- Definitional unfolding of `Digraph.Subgraph.IsInduced`. -/
lemma isInduced_def (H : D.Subgraph) :
    H.IsInduced = ∀ ⦃v⦄, v ∈ H.verts → ∀ ⦃w⦄, w ∈ H.verts → D.Adj v w → H.Adj v w := rfl

/-- In an induced subdigraph `H`, adjacency between vertices of `H.verts` coincides with adjacency
in `D`. -/
@[simp] protected theorem IsInduced.adj {H : D.Subgraph} (hH : H.IsInduced) {a b : H.verts} :
    H.Adj a.val b.val ↔ D.Adj a.val b.val :=
  ⟨H.adj_sub, hH a.property b.property⟩

@[simp] theorem isInduced_top : (⊤ : D.Subgraph).IsInduced := fun _ _ _ _ h ↦ h

@[simp] theorem isInduced_bot : (⊥ : D.Subgraph).IsInduced := fun _ hv ↦ hv.elim

/-- Coercion of `H : D.Subgraph` to a spanning digraph on `V`, treating vertices outside
`H.verts` as isolated. -/
def spanningCoe (H : D.Subgraph) : Digraph V := ⟨H.Adj⟩

/-- Definitional unfolding of `Digraph.Subgraph.spanningCoe`. -/
lemma spanningCoe_def (H : D.Subgraph) : H.spanningCoe = ⟨H.Adj⟩ := rfl

@[simp, grind =] theorem spanningCoe_adj (H : D.Subgraph) (v w : V) :
    H.spanningCoe.Adj v w ↔ H.Adj v w := .rfl

/-- The spanning coercion `H.spanningCoe` is a spanning subdigraph of `D`. -/
theorem spanningCoe_le (H : D.Subgraph) : H.spanningCoe ≤ D := fun _ _ h ↦ H.adj_sub h

@[simp] theorem spanningCoe_top : (⊤ : D.Subgraph).spanningCoe = D := rfl

@[simp] theorem spanningCoe_bot : (⊥ : D.Subgraph).spanningCoe = ⊥ := rfl

/-- `Subgraph.spanningCoe` is monotone with respect to subdigraph inclusion. -/
@[gcongr] theorem spanningCoe_mono {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) :
    H₁.spanningCoe ≤ H₂.spanningCoe := h.2

/-- `Subgraph.spanningCoe` commutes with arc reversal. -/
theorem spanningCoe_reverse (H : D.Subgraph) : H.reverse.spanningCoe = H.spanningCoe.reverse := rfl

/-- If `D` is loopless, then `H.spanningCoe` is loopless. -/
theorem isLoopless_spanningCoe (H : D.Subgraph) (hD : D.IsLoopless) :
    H.spanningCoe.IsLoopless := hD.anti H.spanningCoe_le

/-- If `D` is oriented, then `H.spanningCoe` is oriented. -/
theorem isOriented_spanningCoe (H : D.Subgraph) (hD : D.IsOriented) :
    H.spanningCoe.IsOriented := hD.anti H.spanningCoe_le

/-- The induced subdigraph of `H : D.Subgraph` on a subset `S : Set V`, with vertex set
`H.verts ∩ S` and arcs of `H` whose both endpoints lie in `S`. -/
def induce (H : D.Subgraph) (S : Set V) : D.Subgraph where
  verts := H.verts ∩ S
  arcs := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ H.Adj p.1 p.2}
  adj_sub h := H.adj_sub h.2.2
  head_vert h := ⟨H.head_vert h.2.2, h.1⟩
  tail_vert h := ⟨H.tail_vert h.2.2, h.2.1⟩

/-- Definitional unfolding of `Digraph.Subgraph.induce`. -/
lemma induce_def (H : D.Subgraph) (S : Set V) :
    H.induce S = ⟨H.verts ∩ S, {p | p.1 ∈ S ∧ p.2 ∈ S ∧ H.Adj p.1 p.2},
      fun h ↦ H.adj_sub h.2.2, fun h ↦ ⟨H.head_vert h.2.2, h.1⟩,
      fun h ↦ ⟨H.tail_vert h.2.2, h.2.1⟩⟩ := rfl

@[simp] theorem induce_verts (H : D.Subgraph) (S : Set V) : (H.induce S).verts = H.verts ∩ S := rfl

@[simp, grind =] theorem induce_adj (H : D.Subgraph) (S : Set V) (v w : V) :
    (H.induce S).Adj v w ↔ v ∈ S ∧ w ∈ S ∧ H.Adj v w := .rfl

/-- Inducing a subdigraph on `S` produces a subdigraph of `H`. -/
theorem induce_le (H : D.Subgraph) (S : Set V) : H.induce S ≤ H :=
  ⟨Set.inter_subset_left, fun _ _ h ↦ h.2.2⟩

/-- Inducing an induced subdigraph on `S` yields an induced subdigraph. -/
theorem IsInduced.induce {H : D.Subgraph} (hH : H.IsInduced) (S : Set V) :
    (H.induce S).IsInduced := fun _ hv _ hw hadj ↦ ⟨hv.2, hw.2, hH hv.1 hw.1 hadj⟩

end CoeAndInduced

end Subgraph

section AmbientSubgraphs
variable {V : Type*}

/-- The induced subdigraph of `D : Digraph V` on a vertex subset `S : Set V`, packaged as a
`D.Subgraph`. -/
def induceSubgraph (D : Digraph V) (S : Set V) : D.Subgraph where
  verts := S
  arcs := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}
  adj_sub h := h.2.2
  head_vert h := h.1
  tail_vert h := h.2.1

/-- Definitional unfolding of `Digraph.induceSubgraph`. -/
lemma induceSubgraph_def (D : Digraph V) (S : Set V) :
    D.induceSubgraph S = ⟨S, {p | p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2},
      fun h ↦ h.2.2, fun h ↦ h.1, fun h ↦ h.2.1⟩ := rfl

/-- The vertex set of `D.induceSubgraph S` is `S`. -/
@[simp] theorem induceSubgraph_verts (D : Digraph V) (S : Set V) :
    (D.induceSubgraph S).verts = S := rfl

/-- Adjacency in `D.induceSubgraph S` holds iff both endpoints lie in `S` and are adjacent in
`D`. -/
@[simp, grind =] theorem induceSubgraph_adj (D : Digraph V) (S : Set V) (v w : V) :
    (D.induceSubgraph S).Adj v w ↔ v ∈ S ∧ w ∈ S ∧ D.Adj v w := .rfl

/-- Every ambient induced subdigraph `D.induceSubgraph S` is induced. -/
@[simp] theorem isInduced_induceSubgraph (D : Digraph V) (S : Set V) :
    (D.induceSubgraph S).IsInduced := fun _ hv _ hw hadj ↦ ⟨hv, hw, hadj⟩

/-- The intrinsic digraph `(D.induceSubgraph S).coe` equals `D.induce S`. -/
@[simp] theorem coe_induceSubgraph (D : Digraph V) (S : Set V) :
    (D.induceSubgraph S).coe = D.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change (D.induceSubgraph S).Adj u v ↔ (D.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩
  rw [induceSubgraph_adj, Digraph.induce_adj]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hv, h⟩⟩

/-- Inducing `⊤ : D.Subgraph` on `S` coincides with `D.induceSubgraph S`. -/
@[simp] theorem Subgraph.induce_top (D : Digraph V) (S : Set V) :
    (⊤ : D.Subgraph).induce S = D.induceSubgraph S := by
  ext <;> simp

/-- Arc reversal commutes with `Digraph.induceSubgraph`. -/
theorem reverse_induceSubgraph (D : Digraph V) (S : Set V) :
    (D.induceSubgraph S).reverse = D.reverse.induceSubgraph S := by
  ext <;> simp [and_left_comm]

/-- Package a spanning subdigraph relation `G ≤ D` on `Digraph V` as a `D.Subgraph`. -/
def toSubgraph {G D : Digraph V} (h : G ≤ D) : D.Subgraph where
  verts := Set.univ
  arcs := {p | G.Adj p.1 p.2}
  adj_sub hadj := h hadj
  head_vert _ := Set.mem_univ _
  tail_vert _ := Set.mem_univ _

/-- Definitional unfolding of `Digraph.toSubgraph`. -/
lemma toSubgraph_def {G D : Digraph V} (h : G ≤ D) :
    toSubgraph h = ⟨Set.univ, {p | G.Adj p.1 p.2}, fun hadj ↦ h hadj,
      fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩ := rfl

/-- The vertex set of `toSubgraph h` is `Set.univ`. -/
@[simp] theorem toSubgraph_verts {G D : Digraph V} (h : G ≤ D) :
    (toSubgraph h).verts = Set.univ := rfl

/-- Adjacency in `toSubgraph h` coincides with `G.Adj`. -/
@[simp, grind =] theorem toSubgraph_adj {G D : Digraph V} (h : G ≤ D) (v w : V) :
    (toSubgraph h).Adj v w ↔ G.Adj v w := .rfl

/-- A subdigraph arising from `G ≤ D` is always spanning. -/
theorem toSubgraph_isSpanning {G D : Digraph V} (h : G ≤ D) : (toSubgraph h).IsSpanning :=
  Set.mem_univ

@[simp] theorem spanningCoe_toSubgraph {G D : Digraph V} (h : G ≤ D) :
    (toSubgraph h).spanningCoe = G := rfl

end AmbientSubgraphs

/-! ### Section 3: Bridges Between `Subgraph`, `Copy`, and `ContainsCopy` -/

section CopyBridge
variable {U V : Type*}

/-- Canonical copy of `H.coe` inside `D` via subtype inclusion. -/
def Subgraph.toCopy {D : Digraph V} (H : D.Subgraph) : H.coe.Copy D where
  toHom := ⟨Subtype.val, fun huv ↦ H.adj_sub huv⟩
  injective' := Subtype.val_injective

@[simp] theorem Subgraph.toCopy_apply {D : Digraph V} (H : D.Subgraph) (v : H.verts) :
    H.toCopy v = v.val := rfl

/-- Every subdigraph `H : D.Subgraph` witnesses `H.coe.ContainsCopy D`. -/
theorem Subgraph.containsCopy {D : Digraph V} (H : D.Subgraph) : H.coe.ContainsCopy D :=
  ⟨H.toCopy⟩

/-- The image subdigraph of a copy `f : G.Copy D` inside the host digraph `D`. -/
def Copy.toSubgraph {G : Digraph U} {D : Digraph V} (f : G.Copy D) : D.Subgraph where
  verts := Set.range f
  arcs := {p | ∃ u₁ u₂ : U, G.Adj u₁ u₂ ∧ f u₁ = p.1 ∧ f u₂ = p.2}
  adj_sub := by rintro _ _ ⟨_, _, hadj, rfl, rfl⟩; exact f.map_adj hadj
  head_vert := by rintro _ _ ⟨u₁, _, _, rfl, _⟩; exact ⟨u₁, rfl⟩
  tail_vert := by rintro _ _ ⟨_, u₂, _, _, rfl⟩; exact ⟨u₂, rfl⟩

/-- Definitional unfolding of `Digraph.Copy.toSubgraph`. -/
lemma Copy.toSubgraph_def {G : Digraph U} {D : Digraph V} (f : G.Copy D) :
    f.toSubgraph = ⟨Set.range f, {p | ∃ u₁ u₂ : U, G.Adj u₁ u₂ ∧ f u₁ = p.1 ∧ f u₂ = p.2},
      by rintro _ _ ⟨_, _, hadj, rfl, rfl⟩; exact f.map_adj hadj,
      by rintro _ _ ⟨u₁, _, _, rfl, _⟩; exact ⟨u₁, rfl⟩,
      by rintro _ _ ⟨_, u₂, _, _, rfl⟩; exact ⟨u₂, rfl⟩⟩ := rfl

/-- The vertex set of `f.toSubgraph` is the range `Set.range f`. -/
@[simp] theorem Copy.toSubgraph_verts {G : Digraph U} {D : Digraph V} (f : G.Copy D) :
    f.toSubgraph.verts = Set.range f := rfl

/-- An ordered pair `(v, w)` is an arc of `f.toSubgraph` iff it is the `f`-image of an arc of
`G`. -/
@[simp, grind =] theorem Copy.toSubgraph_adj {G : Digraph U} {D : Digraph V} (f : G.Copy D)
    (v w : V) :
    f.toSubgraph.Adj v w ↔ ∃ u₁ u₂ : U, G.Adj u₁ u₂ ∧ f u₁ = v ∧ f u₂ = w := .rfl

/-- Adjacency in `f.toSubgraph` between image vertices `f u₁` and `f u₂` agrees with adjacency in
the pattern digraph `G`. -/
theorem Copy.toSubgraph_adj_apply {G : Digraph U} {D : Digraph V} (f : G.Copy D) (u₁ u₂ : U) :
    f.toSubgraph.Adj (f u₁) (f u₂) ↔ G.Adj u₁ u₂ :=
  ⟨fun ⟨_, _, h, h1, h2⟩ ↦ (f.injective h1) ▸ (f.injective h2) ▸ h, fun h ↦ ⟨u₁, u₂, h, rfl, rfl⟩⟩

/-- Every copy `f : G.Copy D` induces a digraph isomorphism `G.Iso f.toSubgraph.coe` onto the
intrinsic digraph of its image subdigraph. -/
noncomputable def Copy.isoToSubgraphCoe {G : Digraph U} {D : Digraph V} (f : G.Copy D) :
    G.Iso f.toSubgraph.coe where
  toEquiv := Equiv.ofInjective f f.injective
  map_rel_iff' := fun {u₁ u₂} ↦ f.toSubgraph_adj_apply u₁ u₂

theorem Copy.isoToSubgraphCoe_apply_coe {G : Digraph U} {D : Digraph V} (f : G.Copy D)
    (u : U) : ((f.isoToSubgraphCoe u : f.toSubgraph.verts) : V) = f u := rfl

/-- A host digraph `D` contains a copy of `G` if and only if some subdigraph `H : D.Subgraph` has
`H.coe` isomorphic to `G`. -/
theorem containsCopy_iff_exists_subgraph_iso {G : Digraph U} {D : Digraph V} :
    G.ContainsCopy D ↔ ∃ H : D.Subgraph, Nonempty (G.Iso H.coe) :=
  ⟨fun ⟨f⟩ ↦ ⟨f.toSubgraph, ⟨f.isoToSubgraphCoe⟩⟩,
    fun ⟨H, ⟨φ⟩⟩ ↦ ⟨H.toCopy.comp (Copy.ofIso φ)⟩⟩

end CopyBridge

/-! ### Section 4: Intrinsic Neighborhoods, Vertex Cardinality, and Semidegrees -/

namespace Subgraph

section NeighborhoodsAndDegrees
variable {V : Type*} {D : Digraph V}

/-- The intrinsic out-neighborhood `{w | H.Adj v w}` of `v` in the subdigraph `H`. -/
def outNeighborSet (H : D.Subgraph) (v : V) : Set V := {w | H.Adj v w}

/-- Definitional unfolding of `Digraph.Subgraph.outNeighborSet`. -/
lemma outNeighborSet_def (H : D.Subgraph) (v : V) : H.outNeighborSet v = {w | H.Adj v w} := rfl

@[simp, grind =] theorem mem_outNeighborSet_iff {H : D.Subgraph} {v w : V} :
    w ∈ H.outNeighborSet v ↔ H.Adj v w := .rfl

/-- The intrinsic out-neighborhood in `H` is contained in the ambient out-neighborhood in `D`. -/
theorem outNeighborSet_subset_amb (H : D.Subgraph) (v : V) :
    H.outNeighborSet v ⊆ D.outNeighborSet v := fun _ h ↦ H.adj_sub h

/-- Every out-neighbor in `H` belongs to `H.verts`. -/
theorem outNeighborSet_subset_verts (H : D.Subgraph) (v : V) :
    H.outNeighborSet v ⊆ H.verts := fun _ h ↦ H.tail_vert h

@[simp] theorem outNeighborSet_top (v : V) :
    (⊤ : D.Subgraph).outNeighborSet v = D.outNeighborSet v := rfl

@[simp] theorem outNeighborSet_bot (v : V) : (⊥ : D.Subgraph).outNeighborSet v = ∅ := rfl

/-- The intrinsic in-neighborhood `{u | H.Adj u v}` of `v` in the subdigraph `H`. -/
def inNeighborSet (H : D.Subgraph) (v : V) : Set V := {u | H.Adj u v}

/-- Definitional unfolding of `Digraph.Subgraph.inNeighborSet`. -/
lemma inNeighborSet_def (H : D.Subgraph) (v : V) : H.inNeighborSet v = {u | H.Adj u v} := rfl

@[simp, grind =] theorem mem_inNeighborSet_iff {H : D.Subgraph} {u v : V} :
    u ∈ H.inNeighborSet v ↔ H.Adj u v := .rfl

/-- The intrinsic in-neighborhood in `H` is contained in the ambient in-neighborhood in `D`. -/
theorem inNeighborSet_subset_amb (H : D.Subgraph) (v : V) :
    H.inNeighborSet v ⊆ D.inNeighborSet v := fun _ h ↦ H.adj_sub h

/-- Every in-neighbor in `H` belongs to `H.verts`. -/
theorem inNeighborSet_subset_verts (H : D.Subgraph) (v : V) :
    H.inNeighborSet v ⊆ H.verts := fun _ h ↦ H.head_vert h

@[simp] theorem inNeighborSet_top (v : V) :
    (⊤ : D.Subgraph).inNeighborSet v = D.inNeighborSet v := rfl

@[simp] theorem inNeighborSet_bot (v : V) : (⊥ : D.Subgraph).inNeighborSet v = ∅ := rfl

@[simp] theorem outNeighborSet_reverse (H : D.Subgraph) (v : V) :
    H.reverse.outNeighborSet v = H.inNeighborSet v := rfl

@[simp] theorem inNeighborSet_reverse (H : D.Subgraph) (v : V) :
    H.reverse.inNeighborSet v = H.outNeighborSet v := rfl

/-- The intrinsic outdegree `(H.outNeighborSet v).ncard` of `v` in `H` (without `[Fintype]` or
`[Decidable]` dependencies). -/
noncomputable def outDegree (H : D.Subgraph) (v : V) : ℕ := (H.outNeighborSet v).ncard

/-- Definitional unfolding of `Digraph.Subgraph.outDegree`. -/
lemma outDegree_def (H : D.Subgraph) (v : V) : H.outDegree v = (H.outNeighborSet v).ncard := rfl

/-- The intrinsic indegree `(H.inNeighborSet v).ncard` of `v` in `H` (without `[Fintype]` or
`[Decidable]` dependencies). -/
noncomputable def inDegree (H : D.Subgraph) (v : V) : ℕ := (H.inNeighborSet v).ncard

/-- Definitional unfolding of `Digraph.Subgraph.inDegree`. -/
lemma inDegree_def (H : D.Subgraph) (v : V) : H.inDegree v = (H.inNeighborSet v).ncard := rfl

/-- The vertex cardinality `H.verts.ncard` of `H` (equal to `0` if `H.verts` is infinite). -/
noncomputable def vertCard (H : D.Subgraph) : ℕ := H.verts.ncard

/-- Definitional unfolding of `Digraph.Subgraph.vertCard`. -/
lemma vertCard_def (H : D.Subgraph) : H.vertCard = H.verts.ncard := rfl

@[simp] theorem outDegree_bot (v : V) : (⊥ : D.Subgraph).outDegree v = 0 := by simp [outDegree_def]

@[simp] theorem inDegree_bot (v : V) : (⊥ : D.Subgraph).inDegree v = 0 := by simp [inDegree_def]

@[simp] theorem vertCard_bot : (⊥ : D.Subgraph).vertCard = 0 := by simp [vertCard_def]

@[simp] theorem outDegree_top [Fintype V] (v : V) :
    (⊤ : D.Subgraph).outDegree v = D.outDegree v := by
  rw [outDegree_def, outNeighborSet_top, Digraph.outDegree_def]

@[simp] theorem inDegree_top [Fintype V] (v : V) :
    (⊤ : D.Subgraph).inDegree v = D.inDegree v := by
  rw [inDegree_def, inNeighborSet_top, Digraph.inDegree_def]

@[simp] theorem vertCard_top [Fintype V] : (⊤ : D.Subgraph).vertCard = Fintype.card V := by
  rw [vertCard_def, top_verts, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Reversing all arcs turns outdegree into indegree. -/
@[simp] theorem outDegree_reverse (H : D.Subgraph) (v : V) :
    H.reverse.outDegree v = H.inDegree v := by
  rw [outDegree_def, inDegree_def, outNeighborSet_reverse]

/-- Reversing all arcs turns indegree into outdegree. -/
@[simp] theorem inDegree_reverse (H : D.Subgraph) (v : V) :
    H.reverse.inDegree v = H.outDegree v := by
  rw [inDegree_def, outDegree_def, inNeighborSet_reverse]

@[simp] theorem vertCard_reverse (H : D.Subgraph) : H.reverse.vertCard = H.vertCard := rfl

/-- Outdegree in a subdigraph is bounded above by outdegree in the ambient finite digraph `D`. -/
theorem outDegree_le_amb [Fintype V] (H : D.Subgraph) (v : V) :
    H.outDegree v ≤ D.outDegree v := by
  rw [outDegree_def, Digraph.outDegree_def]
  exact Set.ncard_le_ncard (H.outNeighborSet_subset_amb v) (Set.toFinite _)

/-- Indegree in a subdigraph is bounded above by indegree in the ambient finite digraph `D`. -/
theorem inDegree_le_amb [Fintype V] (H : D.Subgraph) (v : V) :
    H.inDegree v ≤ D.inDegree v := by
  rw [inDegree_def, Digraph.inDegree_def]
  exact Set.ncard_le_ncard (H.inNeighborSet_subset_amb v) (Set.toFinite _)

/-- Outdegree in a subdigraph with finite vertex set is at most `H.vertCard`. -/
theorem outDegree_le_vertCard (H : D.Subgraph) (hfin : H.verts.Finite) (v : V) :
    H.outDegree v ≤ H.vertCard := by
  rw [outDegree_def, vertCard_def]
  exact Set.ncard_le_ncard (H.outNeighborSet_subset_verts v) hfin

/-- Indegree in a subdigraph with finite vertex set is at most `H.vertCard`. -/
theorem inDegree_le_vertCard (H : D.Subgraph) (hfin : H.verts.Finite) (v : V) :
    H.inDegree v ≤ H.vertCard := by
  rw [inDegree_def, vertCard_def]
  exact Set.ncard_le_ncard (H.inNeighborSet_subset_verts v) hfin

/-- Outdegree is monotone with respect to subdigraph inclusion when the larger vertex set is
finite. -/
theorem outDegree_mono {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) (hfin : H₂.verts.Finite) (v : V) :
    H₁.outDegree v ≤ H₂.outDegree v := by
  rw [outDegree_def, outDegree_def]
  exact Set.ncard_le_ncard (fun _ hw ↦ h.2 hw) (hfin.subset (H₂.outNeighborSet_subset_verts v))

/-- Indegree is monotone with respect to subdigraph inclusion when the larger vertex set is
finite. -/
theorem inDegree_mono {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) (hfin : H₂.verts.Finite) (v : V) :
    H₁.inDegree v ≤ H₂.inDegree v := by
  rw [inDegree_def, inDegree_def]
  exact Set.ncard_le_ncard (fun _ hu ↦ h.2 hu) (hfin.subset (H₂.inNeighborSet_subset_verts v))

/-- Vertex cardinality is monotone with respect to subdigraph inclusion when the larger vertex set
is finite. -/
theorem vertCard_mono {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) (hfin : H₂.verts.Finite) :
    H₁.vertCard ≤ H₂.vertCard := by
  rw [vertCard_def, vertCard_def]; exact Set.ncard_le_ncard h.1 hfin

/-- A finite subdigraph has positive `vertCard` if and only if its vertex set is nonempty. -/
theorem vertCard_pos_iff {H : D.Subgraph} (hfin : H.verts.Finite) :
    0 < H.vertCard ↔ H.verts.Nonempty := by
  rw [vertCard_def, Set.ncard_pos hfin]

/-- The intrinsic minimum outdegree `sInf (H.outDegree '' H.verts)` of `H`. -/
noncomputable def minOutDegree (H : D.Subgraph) : ℕ := sInf (H.outDegree '' H.verts)

/-- Definitional unfolding of `Digraph.Subgraph.minOutDegree`. -/
lemma minOutDegree_def (H : D.Subgraph) : H.minOutDegree = sInf (H.outDegree '' H.verts) := rfl

/-- The intrinsic minimum indegree `sInf (H.inDegree '' H.verts)` of `H`. -/
noncomputable def minInDegree (H : D.Subgraph) : ℕ := sInf (H.inDegree '' H.verts)

/-- Definitional unfolding of `Digraph.Subgraph.minInDegree`. -/
lemma minInDegree_def (H : D.Subgraph) : H.minInDegree = sInf (H.inDegree '' H.verts) := rfl

/-- The intrinsic minimum semidegree `min H.minOutDegree H.minInDegree` of `H`. -/
noncomputable def minSemidegree (H : D.Subgraph) : ℕ := min H.minOutDegree H.minInDegree

/-- Definitional unfolding of `Digraph.Subgraph.minSemidegree`. -/
lemma minSemidegree_def (H : D.Subgraph) :
    H.minSemidegree = min H.minOutDegree H.minInDegree := rfl

@[simp] theorem minOutDegree_bot : (⊥ : D.Subgraph).minOutDegree = 0 := by
  simp [minOutDegree_def]

@[simp] theorem minInDegree_bot : (⊥ : D.Subgraph).minInDegree = 0 := by
  simp [minInDegree_def]

@[simp] theorem minSemidegree_bot : (⊥ : D.Subgraph).minSemidegree = 0 := by
  simp [minSemidegree_def]

/-- Reversing all arcs swaps `minOutDegree` with `minInDegree`. -/
@[simp] theorem minOutDegree_reverse (H : D.Subgraph) :
    H.reverse.minOutDegree = H.minInDegree := by
  rw [minOutDegree_def, minInDegree_def, reverse_verts,
    show H.reverse.outDegree = H.inDegree from funext (outDegree_reverse H)]

/-- Reversing all arcs swaps `minInDegree` with `minOutDegree`. -/
@[simp] theorem minInDegree_reverse (H : D.Subgraph) :
    H.reverse.minInDegree = H.minOutDegree := by
  rw [minInDegree_def, minOutDegree_def, reverse_verts,
    show H.reverse.inDegree = H.outDegree from funext (inDegree_reverse H)]

/-- Reversing all arcs preserves `minSemidegree`. -/
@[simp] theorem minSemidegree_reverse (H : D.Subgraph) :
    H.reverse.minSemidegree = H.minSemidegree := by
  rw [minSemidegree_def, minSemidegree_def, minOutDegree_reverse, minInDegree_reverse, min_comm]

/-- Every vertex `v ∈ H.verts` has `H.minOutDegree ≤ H.outDegree v`. -/
theorem minOutDegree_le (H : D.Subgraph) {v : V} (hv : v ∈ H.verts) :
    H.minOutDegree ≤ H.outDegree v := by
  rw [minOutDegree_def]; exact Nat.sInf_le ⟨v, hv, rfl⟩

/-- Every vertex `v ∈ H.verts` has `H.minInDegree ≤ H.inDegree v`. -/
theorem minInDegree_le (H : D.Subgraph) {v : V} (hv : v ∈ H.verts) :
    H.minInDegree ≤ H.inDegree v := by
  rw [minInDegree_def]; exact Nat.sInf_le ⟨v, hv, rfl⟩

/-- Every vertex `v ∈ H.verts` has `H.minSemidegree ≤ H.outDegree v`. -/
theorem minSemidegree_le_outDegree (H : D.Subgraph) {v : V} (hv : v ∈ H.verts) :
    H.minSemidegree ≤ H.outDegree v := by
  rw [minSemidegree_def]; exact (min_le_left _ _).trans (H.minOutDegree_le hv)

/-- Every vertex `v ∈ H.verts` has `H.minSemidegree ≤ H.inDegree v`. -/
theorem minSemidegree_le_inDegree (H : D.Subgraph) {v : V} (hv : v ∈ H.verts) :
    H.minSemidegree ≤ H.inDegree v := by
  rw [minSemidegree_def]; exact (min_le_right _ _).trans (H.minInDegree_le hv)

/-- Nonempty-guarded lower bound characterization for `H.minOutDegree`. -/
theorem le_minOutDegree_iff {H : D.Subgraph} (hne : H.verts.Nonempty) {k : ℕ} :
    k ≤ H.minOutDegree ↔ ∀ v ∈ H.verts, k ≤ H.outDegree v := by
  rw [minOutDegree_def, le_csInf_iff (OrderBot.bddBelow _) (hne.image H.outDegree)]
  simp

/-- Nonempty-guarded lower bound characterization for `H.minInDegree`. -/
theorem le_minInDegree_iff {H : D.Subgraph} (hne : H.verts.Nonempty) {k : ℕ} :
    k ≤ H.minInDegree ↔ ∀ v ∈ H.verts, k ≤ H.inDegree v := by
  rw [minInDegree_def, le_csInf_iff (OrderBot.bddBelow _) (hne.image H.inDegree)]
  simp

/-- Nonempty-guarded lower bound characterization for `H.minSemidegree`. -/
theorem le_minSemidegree_iff {H : D.Subgraph} (hne : H.verts.Nonempty) {k : ℕ} :
    k ≤ H.minSemidegree ↔ ∀ v ∈ H.verts, k ≤ H.outDegree v ∧ k ≤ H.inDegree v := by
  rw [minSemidegree_def, le_min_iff, le_minOutDegree_iff hne, le_minInDegree_iff hne]
  exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨h1 v hv, h2 v hv⟩,
    fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩⟩

/-- Real lower bound characterization for `H.minOutDegree` when `H.verts` is nonempty. -/
theorem real_le_minOutDegree_iff {H : D.Subgraph} (hne : H.verts.Nonempty) {r : ℝ} :
    r ≤ (H.minOutDegree : ℝ) ↔ ∀ v ∈ H.verts, r ≤ (H.outDegree v : ℝ) := by
  refine ⟨fun h v hv ↦ h.trans (Nat.cast_le.mpr (H.minOutDegree_le hv)), fun h ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := Nat.sInf_mem (hne.image H.outDegree)
  rw [← minOutDegree_def] at hvn
  rw [← hvn]; exact h v hv

/-- Real lower bound characterization for `H.minInDegree` when `H.verts` is nonempty. -/
theorem real_le_minInDegree_iff {H : D.Subgraph} (hne : H.verts.Nonempty) {r : ℝ} :
    r ≤ (H.minInDegree : ℝ) ↔ ∀ v ∈ H.verts, r ≤ (H.inDegree v : ℝ) := by
  refine ⟨fun h v hv ↦ h.trans (Nat.cast_le.mpr (H.minInDegree_le hv)), fun h ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := Nat.sInf_mem (hne.image H.inDegree)
  rw [← minInDegree_def] at hvn
  rw [← hvn]; exact h v hv

/-- Real lower bound characterization for `H.minSemidegree` when `H.verts` is nonempty. -/
theorem real_le_minSemidegree_iff {H : D.Subgraph} (hne : H.verts.Nonempty) {r : ℝ} :
    r ≤ (H.minSemidegree : ℝ) ↔
      ∀ v ∈ H.verts, r ≤ (H.outDegree v : ℝ) ∧ r ≤ (H.inDegree v : ℝ) := by
  rw [minSemidegree_def, Nat.cast_min, le_min_iff, real_le_minOutDegree_iff hne,
    real_le_minInDegree_iff hne]
  exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨h1 v hv, h2 v hv⟩,
    fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩⟩

/-- For any subdigraph with finite vertex set, `H.minSemidegree ≤ H.vertCard`. -/
theorem minSemidegree_le_vertCard (H : D.Subgraph) (hfin : H.verts.Finite) :
    H.minSemidegree ≤ H.vertCard := by
  rcases H.verts.eq_empty_or_nonempty with hemp | ⟨v, hv⟩
  · simp [minSemidegree_def, minOutDegree_def, hemp]
  · exact (H.minSemidegree_le_outDegree hv).trans (H.outDegree_le_vertCard hfin v)

/-- For a nonempty finite loopless subdigraph, `H.minSemidegree < H.vertCard`. -/
theorem minSemidegree_lt_vertCard_of_isLoopless (H : D.Subgraph) (hne : H.verts.Nonempty)
    (hfin : H.verts.Finite) (hloop : H.coe.IsLoopless) :
    H.minSemidegree < H.vertCard := by
  obtain ⟨v, hv⟩ := hne
  have hsub : H.outNeighborSet v ⊆ H.verts \ {v} := fun w hw ↦
    ⟨H.tail_vert hw, fun heq ↦ hloop ⟨v, hv⟩ (coe_adj H ⟨v, hv⟩ ⟨v, hv⟩ |>.mpr (heq ▸ hw))⟩
  have hle : H.outDegree v ≤ H.vertCard - 1 := by
    rw [outDegree_def, vertCard_def, ← Set.ncard_sdiff_singleton_of_mem hv]
    exact Set.ncard_le_ncard hsub hfin.sdiff
  have hpos : 0 < H.vertCard := (vertCard_pos_iff hfin).mpr ⟨v, hv⟩
  exact lt_of_le_of_lt ((H.minSemidegree_le_outDegree hv).trans hle) (Nat.sub_lt hpos Nat.one_pos)

/-- For a nonempty finite subdigraph of a loopless digraph, `H.minSemidegree < H.vertCard`. -/
theorem minSemidegree_lt_vertCard_of_amb_isLoopless (H : D.Subgraph) (hne : H.verts.Nonempty)
    (hfin : H.verts.Finite) (hD : D.IsLoopless) :
    H.minSemidegree < H.vertCard :=
  H.minSemidegree_lt_vertCard_of_isLoopless hne hfin (H.isLoopless hD)

@[simp] theorem top_minOutDegree [Fintype V] : (⊤ : D.Subgraph).minOutDegree = D.minOutDegree := by
  rw [minOutDegree_def, Digraph.minOutDegree_def, top_verts, Set.image_univ]
  congr 1; ext n; simp [outDegree_top]

@[simp] theorem top_minInDegree [Fintype V] : (⊤ : D.Subgraph).minInDegree = D.minInDegree := by
  rw [← minOutDegree_reverse, reverse_top, top_minOutDegree, Digraph.minOutDegree_reverse]

/-- The intrinsic minimum semidegree of `⊤ : D.Subgraph` agrees with `D.minSemidegree`. -/
@[simp] theorem top_minSemidegree [Fintype V] :
    (⊤ : D.Subgraph).minSemidegree = D.minSemidegree := by
  rw [minSemidegree_def, Digraph.minSemidegree_def, top_minOutDegree, top_minInDegree]

@[simp] theorem toSubgraph_outDegree [Fintype V] {G D : Digraph V} (h : G ≤ D) (v : V) :
    (toSubgraph h).outDegree v = G.outDegree v := by
  rw [outDegree_def, Digraph.outDegree_def]; rfl

@[simp] theorem toSubgraph_inDegree [Fintype V] {G D : Digraph V} (h : G ≤ D) (v : V) :
    (toSubgraph h).inDegree v = G.inDegree v := by
  rw [inDegree_def, Digraph.inDegree_def]; rfl

@[simp] theorem toSubgraph_minOutDegree [Fintype V] {G D : Digraph V} (h : G ≤ D) :
    (toSubgraph h).minOutDegree = G.minOutDegree := by
  rw [minOutDegree_def, Digraph.minOutDegree_def, toSubgraph_verts, Set.image_univ]
  congr 1; ext n; simp [toSubgraph_outDegree]

@[simp] theorem toSubgraph_minInDegree [Fintype V] {G D : Digraph V} (h : G ≤ D) :
    (toSubgraph h).minInDegree = G.minInDegree := by
  rw [minInDegree_def, Digraph.minInDegree_def, toSubgraph_verts, Set.image_univ]
  congr 1; ext n; simp [toSubgraph_inDegree]

/-- The intrinsic minimum semidegree of `toSubgraph h` agrees with `G.minSemidegree`. -/
@[simp] theorem toSubgraph_minSemidegree [Fintype V] {G D : Digraph V} (h : G ≤ D) :
    (toSubgraph h).minSemidegree = G.minSemidegree := by
  rw [minSemidegree_def, Digraph.minSemidegree_def, toSubgraph_minOutDegree,
    toSubgraph_minInDegree]

/-- On finite `H.verts`, the outdegree of `v : H.verts` in `H.coe` equals `H.outDegree v.1`. -/
theorem coe_outDegree (H : D.Subgraph) [Fintype H.verts] (v : H.verts) :
    H.coe.outDegree v = H.outDegree v.val := by
  rw [Digraph.outDegree_def, outDegree_def,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext w
  refine ⟨?_, fun hw ↦ ⟨⟨w, H.tail_vert hw⟩, hw, rfl⟩⟩
  rintro ⟨u, hu, rfl⟩; exact hu

/-- On finite `H.verts`, the indegree of `v : H.verts` in `H.coe` equals `H.inDegree v.1`. -/
theorem coe_inDegree (H : D.Subgraph) [Fintype H.verts] (v : H.verts) :
    H.coe.inDegree v = H.inDegree v.val := by
  rw [Digraph.inDegree_def, inDegree_def,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext u
  refine ⟨?_, fun hu ↦ ⟨⟨u, H.head_vert hu⟩, hu, rfl⟩⟩
  rintro ⟨w, hw, rfl⟩; exact hw

/-- On finite `H.verts`, the minimum outdegree of `H.coe` equals `H.minOutDegree`. -/
theorem coe_minOutDegree (H : D.Subgraph) [Fintype H.verts] :
    H.coe.minOutDegree = H.minOutDegree := by
  rw [Digraph.minOutDegree_def, minOutDegree_def]
  congr 1; ext n
  simp only [Set.mem_range, Set.mem_image, Subtype.exists]
  exact ⟨fun ⟨v, hv, hn⟩ ↦ ⟨v, hv, (H.coe_outDegree ⟨v, hv⟩).symm.trans hn⟩,
    fun ⟨v, hv, hn⟩ ↦ ⟨v, hv, (H.coe_outDegree ⟨v, hv⟩).trans hn⟩⟩

/-- On finite `H.verts`, the minimum indegree of `H.coe` equals `H.minInDegree`. -/
theorem coe_minInDegree (H : D.Subgraph) [Fintype H.verts] :
    H.coe.minInDegree = H.minInDegree := by
  rw [Digraph.minInDegree_def, minInDegree_def]
  congr 1; ext n
  simp only [Set.mem_range, Set.mem_image, Subtype.exists]
  exact ⟨fun ⟨v, hv, hn⟩ ↦ ⟨v, hv, (H.coe_inDegree ⟨v, hv⟩).symm.trans hn⟩,
    fun ⟨v, hv, hn⟩ ↦ ⟨v, hv, (H.coe_inDegree ⟨v, hv⟩).trans hn⟩⟩

/-- On finite `H.verts`, the minimum semidegree of `H.coe` equals `H.minSemidegree`. -/
theorem coe_minSemidegree (H : D.Subgraph) [Fintype H.verts] :
    H.coe.minSemidegree = H.minSemidegree := by
  rw [Digraph.minSemidegree_def, minSemidegree_def, H.coe_minOutDegree, H.coe_minInDegree]

end NeighborhoodsAndDegrees

end Subgraph

section InducedAndCopyDegrees
variable {U V : Type*}

/-- Minimum outdegree of `D.induceSubgraph S` agrees with `(D.induce S).minOutDegree`. -/
theorem induceSubgraph_minOutDegree (D : Digraph V) (S : Set V) [Fintype S] :
    (D.induceSubgraph S).minOutDegree = (D.induce S).minOutDegree := by
  let _ : Fintype (D.induceSubgraph S).verts := ‹Fintype S›
  rw [← (D.induceSubgraph S).coe_minOutDegree, coe_induceSubgraph]; rfl

/-- Minimum indegree of `D.induceSubgraph S` agrees with `(D.induce S).minInDegree`. -/
theorem induceSubgraph_minInDegree (D : Digraph V) (S : Set V) [Fintype S] :
    (D.induceSubgraph S).minInDegree = (D.induce S).minInDegree := by
  let _ : Fintype (D.induceSubgraph S).verts := ‹Fintype S›
  rw [← (D.induceSubgraph S).coe_minInDegree, coe_induceSubgraph]; rfl

/-- Minimum semidegree of `D.induceSubgraph S` agrees with `(D.induce S).minSemidegree`. -/
theorem induceSubgraph_minSemidegree (D : Digraph V) (S : Set V) [Fintype S] :
    (D.induceSubgraph S).minSemidegree = (D.induce S).minSemidegree := by
  let _ : Fintype (D.induceSubgraph S).verts := ‹Fintype S›
  rw [← (D.induceSubgraph S).coe_minSemidegree, coe_induceSubgraph]; rfl

/-- Digraph isomorphisms preserve minimum outdegree on finite vertex types. -/
theorem Iso.minOutDegree_eq [Fintype U] [Fintype V] {G : Digraph U} {D : Digraph V}
    (φ : G.Iso D) : D.minOutDegree = G.minOutDegree := by
  rw [minOutDegree_def, minOutDegree_def]
  congr 1; ext n; simp only [Set.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨φ u, (φ.outDegree_eq u).trans hu⟩⟩
  obtain ⟨u, rfl⟩ := φ.surjective v
  exact ⟨u, (φ.outDegree_eq u).symm.trans hv⟩

/-- Digraph isomorphisms preserve minimum indegree on finite vertex types. -/
theorem Iso.minInDegree_eq [Fintype U] [Fintype V] {G : Digraph U} {D : Digraph V}
    (φ : G.Iso D) : D.minInDegree = G.minInDegree := by
  rw [← minOutDegree_reverse, ← minOutDegree_reverse]; exact φ.reverse.minOutDegree_eq

/-- Digraph isomorphisms preserve minimum semidegree on finite vertex types. -/
theorem Iso.minSemidegree_eq [Fintype U] [Fintype V] {G : Digraph U} {D : Digraph V}
    (φ : G.Iso D) : D.minSemidegree = G.minSemidegree := by
  rw [minSemidegree_def, minSemidegree_def, φ.minOutDegree_eq, φ.minInDegree_eq]

/-- Every copy containment `G.ContainsCopy D` with finite nonempty pattern `G` yields a subdigraph
`H : D.Subgraph` having nonempty vertex set of cardinality `Fintype.card U` and matching minimum
outdegree, minimum indegree, and minimum semidegree. -/
theorem exists_subgraph_of_containsCopy {U V : Type*} [Fintype U] [Nonempty U]
    {G : Digraph U} {D : Digraph V} (h : G.ContainsCopy D) :
    ∃ H : D.Subgraph,
      H.verts.Nonempty ∧
      H.vertCard = Fintype.card U ∧
      H.minOutDegree = G.minOutDegree ∧
      H.minInDegree = G.minInDegree ∧
      H.minSemidegree = G.minSemidegree := by
  obtain ⟨f⟩ := h
  let H : D.Subgraph := f.toSubgraph
  have hne : H.verts.Nonempty := Set.range_nonempty f
  have hcard : H.vertCard = Fintype.card U := by
    rw [Subgraph.vertCard_def, Copy.toSubgraph_verts, ← Set.image_univ,
      Set.ncard_image_of_injective _ f.injective, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hiso : G.Iso H.coe := f.isoToSubgraphCoe
  have : Fintype H.verts := Fintype.ofEquiv U hiso.toEquiv
  have hout : H.minOutDegree = G.minOutDegree := by
    rw [← H.coe_minOutDegree, hiso.minOutDegree_eq]
  have hin : H.minInDegree = G.minInDegree := by
    rw [← H.coe_minInDegree, hiso.minInDegree_eq]
  have hsemi : H.minSemidegree = G.minSemidegree := by
    rw [Subgraph.minSemidegree_def, Digraph.minSemidegree_def, hout, hin]
  exact ⟨H, hne, hcard, hout, hin, hsemi⟩

end InducedAndCopyDegrees

/-! ### Section 5: Non-Vacuity, Inducedness, and Sharpness Witnesses on `Fin 3` -/

section Witnesses

private lemma directedCycle_fin3_outNeighborSet (v : Fin 3) :
    (directedCycle 3).outNeighborSet v = {⟨(v.val + 1) % 3, Nat.mod_lt _ (by decide)⟩} := by
  ext w; fin_cases v <;> fin_cases w <;> simp [directedCycle_adj]

private lemma directedCycle_fin3_inNeighborSet (v : Fin 3) :
    (directedCycle 3).inNeighborSet v = {⟨(v.val + 2) % 3, Nat.mod_lt _ (by decide)⟩} := by
  ext w; fin_cases v <;> fin_cases w <;> simp [directedCycle_adj]

private lemma directedCycle_fin3_minOutDegree : (directedCycle 3).minOutDegree = 1 := by
  have hout : ∀ v : Fin 3, (directedCycle 3).outDegree v = 1 := fun v ↦ by
    rw [outDegree_def, directedCycle_fin3_outNeighborSet, Set.ncard_singleton]
  exact le_antisymm (((directedCycle 3).minOutDegree_le 0).trans_eq (hout 0))
    (le_minOutDegree_iff.mpr fun v ↦ (hout v).ge)

private lemma directedCycle_fin3_minInDegree : (directedCycle 3).minInDegree = 1 := by
  have hin : ∀ v : Fin 3, (directedCycle 3).inDegree v = 1 := fun v ↦ by
    rw [inDegree_def, directedCycle_fin3_inNeighborSet, Set.ncard_singleton]
  exact le_antisymm (((directedCycle 3).minInDegree_le 0).trans_eq (hin 0))
    (le_minInDegree_iff.mpr fun v ↦ (hin v).ge)

private lemma directedCycle_fin3_minSemidegree : (directedCycle 3).minSemidegree = 1 := by
  rw [minSemidegree_def, directedCycle_fin3_minOutDegree, directedCycle_fin3_minInDegree, min_self]

/-- Non-vacuity and separation witnesses on `directedCycle 3` (`Fin 3`): `⊤` is spanning,
induced, and satisfies `minSemidegree = 1 < 3 = vertCard`; `⊥` is non-spanning and induced with
`vertCard = 0`; `toSubgraph (bot_le : ⊥ ≤ directedCycle 3)` is spanning yet not induced; and
`(directedCycle 3).induceSubgraph {0, 1}` is induced yet non-spanning with `vertCard = 2` and
`minSemidegree = 0`. -/
theorem exists_fin_three_subgraph_spanning_induced_witnesses :
    ((⊤ : (directedCycle 3).Subgraph).IsSpanning ∧
      (⊤ : (directedCycle 3).Subgraph).IsInduced ∧
      (⊤ : (directedCycle 3).Subgraph).vertCard = 3 ∧
      (⊤ : (directedCycle 3).Subgraph).minSemidegree = 1) ∧
    (¬ (⊥ : (directedCycle 3).Subgraph).IsSpanning ∧
      (⊥ : (directedCycle 3).Subgraph).IsInduced ∧
      (⊥ : (directedCycle 3).Subgraph).vertCard = 0) ∧
    (∃ H₁ : (directedCycle 3).Subgraph, H₁.IsSpanning ∧ ¬ H₁.IsInduced) ∧
    (∃ H₂ : (directedCycle 3).Subgraph, H₂.IsInduced ∧ ¬ H₂.IsSpanning ∧
      H₂.vertCard = 2 ∧ H₂.minSemidegree = 0) := by
  have htop_semi : (⊤ : (directedCycle 3).Subgraph).minSemidegree = 1 := by
    rw [Subgraph.top_minSemidegree, directedCycle_fin3_minSemidegree]
  refine ⟨⟨Subgraph.isSpanning_top, Subgraph.isInduced_top, by simp, htop_semi⟩,
    ⟨fun h ↦ h 0, Subgraph.isInduced_bot, Subgraph.vertCard_bot⟩,
    ⟨toSubgraph (bot_le : (⊥ : Digraph (Fin 3)) ≤ directedCycle 3), toSubgraph_isSpanning _,
      fun hind ↦ by
        have hadj : (toSubgraph (bot_le : (⊥ : Digraph (Fin 3)) ≤ directedCycle 3)).Adj 0 1 :=
          hind (Set.mem_univ _) (Set.mem_univ _) (by simp [directedCycle_adj])
        simp at hadj⟩,
    ⟨(directedCycle 3).induceSubgraph ({0, 1} : Set (Fin 3)), isInduced_induceSubgraph _ _,
      fun hspan ↦ by
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hspan 2
        simp at h2,
      ?_, ?_⟩⟩
  · rw [Subgraph.vertCard_def, induceSubgraph_verts, Set.ncard_pair (by decide)]
  · have hout1 : ((directedCycle 3).induceSubgraph ({0, 1} : Set (Fin 3))).outDegree 1 = 0 := by
      rw [Subgraph.outDegree_def, Set.ncard_eq_zero (Set.toFinite _),
        Set.eq_empty_iff_forall_notMem]
      intro w hw; rw [Subgraph.mem_outNeighborSet_iff, induceSubgraph_adj] at hw
      fin_cases w <;> simp [directedCycle_adj] at hw
    exact Nat.eq_zero_of_le_zero
      ((((directedCycle 3).induceSubgraph ({0, 1} : Set (Fin 3))).minSemidegree_le_outDegree
        (by simp)).trans_eq hout1)

/-- Copy extraction and looplessness-sharpness witnesses on `Fin 3`: `directedCycle 3` embeds into
`(⊤ : Digraph (Fin 3))`, giving a loopless subdigraph `H` with `H.vertCard = 3` and
`H.minSemidegree = 1 < 3`, whereas `(⊤ : (⊤ : Digraph (Fin 3)).Subgraph)` has self-loops and
`minSemidegree = 3 = vertCard`, and `(⊥ : Digraph (Fin 3))` contains no copy of
`directedCycle 3`. -/
theorem exists_fin_three_subgraph_copy_and_loopless_sharpness :
    (∃ H : (⊤ : Digraph (Fin 3)).Subgraph,
      H.verts.Nonempty ∧ H.vertCard = 3 ∧ H.minOutDegree = 1 ∧ H.minInDegree = 1 ∧
      H.minSemidegree = 1 ∧ H.minSemidegree < H.vertCard) ∧
    ((⊤ : (⊤ : Digraph (Fin 3)).Subgraph).minSemidegree = 3 ∧
      (⊤ : (⊤ : Digraph (Fin 3)).Subgraph).vertCard = 3) ∧
    ¬ (directedCycle 3).ContainsCopy (⊥ : Digraph (Fin 3)) := by
  have hcopy : (directedCycle 3).ContainsCopy (⊤ : Digraph (Fin 3)) :=
    ⟨⟨⟨_root_.id, fun _ ↦ trivial⟩, Function.injective_id⟩⟩
  obtain ⟨H, hne, hcard, hout, hin, hsemi⟩ := exists_subgraph_of_containsCopy hcopy
  rw [Fintype.card_fin] at hcard
  have hmin_top : (⊤ : Digraph (Fin 3)).minSemidegree = 3 := by
    have hout3 : (⊤ : Digraph (Fin 3)).minOutDegree = 3 := le_antisymm
      (((⊤ : Digraph (Fin 3)).minOutDegree_le 0).trans_eq (by simp))
      (le_minOutDegree_iff.mpr fun _ ↦ by simp)
    have hin3 : (⊤ : Digraph (Fin 3)).minInDegree = 3 := le_antisymm
      (((⊤ : Digraph (Fin 3)).minInDegree_le 0).trans_eq (by simp))
      (le_minInDegree_iff.mpr fun _ ↦ by simp)
    rw [minSemidegree_def, hout3, hin3, min_self]
  refine ⟨⟨H, hne, hcard, hout.trans directedCycle_fin3_minOutDegree,
    hin.trans directedCycle_fin3_minInDegree, hsemi.trans directedCycle_fin3_minSemidegree, ?_⟩,
    ⟨by rw [Subgraph.top_minSemidegree, hmin_top], by simp⟩,
    fun ⟨f⟩ ↦ f.map_adj (u := 0) (v := 1) (by simp [directedCycle_adj])⟩
  rw [hsemi, directedCycle_fin3_minSemidegree, hcard]; decide

end Witnesses

end Digraph
