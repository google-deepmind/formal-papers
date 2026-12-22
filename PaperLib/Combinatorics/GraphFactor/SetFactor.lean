module

public import PaperLib.Combinatorics.GraphFactor.Multigraph
public import PaperLib.Combinatorics.EdgeColoring.AlternatingFactor
public import PaperLib.Combinatorics.Graph.Tree

/-!
# Multigraph Set-Factors, Spanning $f'$-Trees, and Hamiltonian Path Reduction

This module develops degree-set factors ($A$-factors for $A \subseteq \mathbb{Z}$), degree-bounded
spanning trees (spanning $f'$-trees for $f' : V(G) \to \mathbb{N}$), and the reduction from
multigraph Hamiltonian paths to spanning $2$-trees directly on Mathlib's multigraph carrier
`Graph α β`.

All degree conditions are formulated via extended valency `Graph.eDegree` in `ℕ∞` so that
vertices of infinite valency never suffer from `⊤.toNat = 0` truncation artifacts, together with
`Graph.degree` characterizations under `[Finite E(G)]`.

## Main declarations

* `Graph.IsSetFactor`, `Graph.HasSetFactor`, `Graph.isSetFactor_iff_degree`,
  `Graph.isGFFactor_iff_isSetFactor_Icc`: multigraph $A$-factors for $A : \mathrm{Set}\,\mathbb{Z}$,
  their finite-edge `Graph.degree` characterization, monotonicity, and equivalence between constant
  $(a, b)$-factors and `[a, b]`-factors.
* `Graph.IsSpanningFTree`, `Graph.HasSpanningFTree`, `Graph.isSpanningFTree_iff_degree`,
  `Graph.IsSpanningFTree.isGFFactor`, `Graph.IsSpanningFTree.mono_bound`,
  `Graph.IsSpanningFTree.of_isSpanningSubgraph`: spanning trees bounded above in valency by
  `f' : V(G) → ℕ`.
* `Graph.HasHamiltonianPath`, `Graph.Walk.IsHamiltonianPath.isSpanningTree_restrict`,
  `Graph.Walk.IsHamiltonianPath.degree_restrict_le_two`,
  `Graph.Walk.IsHamiltonianPath.isSpanningFTree_two`,
  `Graph.HasHamiltonianPath.hasSpanningFTree_two`: existence of Hamiltonian paths in multigraphs
  and the spanning $2$-tree traced by the edges of a Hamiltonian path.

## References

* Morteza Hasanvand, *The existence of $m$-tree-connected $(g,f+f'-m)$-factors using
  $(g,f)$-factors and $m$-tree-connected $(m,f')$-factors*, arXiv:2205.06717 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Graph

/-! ### Multigraph $A$-Factors -/

section SetFactors

variable {α : Type u} {β : Type v}

/-- A spanning subgraph `F ≤s G` is an **`A`-factor** (or **set-factor**) of a multigraph `G` for
`A : Set ℤ` if every actual vertex `v : V(G)` has finite extended valency `F.eDegree v.1 = d`
for some `d : ℕ` with `(d : ℤ) ∈ A`. -/
def IsSetFactor (G : Graph α β) (A : Set ℤ) (F : Graph α β) : Prop :=
  F ≤s G ∧ ∀ v : V(G), ∃ d : ℕ, F.eDegree v.val = d ∧ (d : ℤ) ∈ A

/-- Unfolding characterization of `Graph.IsSetFactor`. -/
theorem isSetFactor_def (G : Graph α β) (A : Set ℤ) (F : Graph α β) :
    G.IsSetFactor A F =
      (F ≤s G ∧ ∀ v : V(G), ∃ d : ℕ, F.eDegree v.val = d ∧ (d : ℤ) ∈ A) := (rfl)

/-- Logical characterization of `Graph.IsSetFactor`. -/
theorem isSetFactor_iff {G : Graph α β} {A : Set ℤ} {F : Graph α β} :
    G.IsSetFactor A F ↔
      F ≤s G ∧ ∀ v : V(G), ∃ d : ℕ, F.eDegree v.val = d ∧ (d : ℤ) ∈ A := Iff.rfl

/-- Natural-number `Graph.degree` characterization of `Graph.IsSetFactor` when `E(G)` is finite. -/
theorem isSetFactor_iff_degree {G : Graph α β} [Finite E(G)] {A : Set ℤ} {F : Graph α β} :
    G.IsSetFactor A F ↔ F ≤s G ∧ ∀ v : V(G), (F.degree v.val : ℤ) ∈ A := by
  rw [isSetFactor_iff]
  refine and_congr_right fun hFG ↦ forall_congr' fun v ↦ ?_
  have hfin : (F.incidenceSet v.val).Finite :=
    (Set.toFinite E(G)).subset ((F.incidenceSet_subset_edgeSet v.val).trans hFG.le.edgeSet_mono)
  rw [← F.cast_degree_eq hfin]
  exact ⟨fun ⟨d, hd, hmem⟩ ↦ Nat.cast_injective hd ▸ hmem, fun hmem ↦ ⟨F.degree v.val, rfl, hmem⟩⟩

/-- A multigraph `G` **has an `A`-factor** if there exists a spanning subgraph `F` satisfying
`G.IsSetFactor A F`. -/
def HasSetFactor (G : Graph α β) (A : Set ℤ) : Prop :=
  ∃ F : Graph α β, G.IsSetFactor A F

/-- Unfolding characterization of `Graph.HasSetFactor`. -/
theorem hasSetFactor_def (G : Graph α β) (A : Set ℤ) :
    G.HasSetFactor A = (∃ F : Graph α β, G.IsSetFactor A F) := (rfl)

/-- Logical characterization of `Graph.HasSetFactor`. -/
theorem hasSetFactor_iff {G : Graph α β} {A : Set ℤ} :
    G.HasSetFactor A ↔ ∃ F : Graph α β, G.IsSetFactor A F := Iff.rfl

/-- Every `A`-factor of `G` is a spanning subgraph of `G`. -/
theorem IsSetFactor.isSpanningSubgraph {G : Graph α β} {A : Set ℤ} {F : Graph α β}
    (h : G.IsSetFactor A F) : F ≤s G := h.1

/-- Every `A`-factor of `G` is a subgraph of `G`. -/
theorem IsSetFactor.le {G : Graph α β} {A : Set ℤ} {F : Graph α β}
    (h : G.IsSetFactor A F) : F ≤ G := h.1.le

/-- Every `A`-factor of `G` has the same vertex set as `G`. -/
theorem IsSetFactor.vertexSet_eq {G : Graph α β} {A : Set ℤ} {F : Graph α β}
    (h : G.IsSetFactor A F) : V(F) = V(G) := h.1.vertexSet_eq

/-- Every actual vertex of `G` has integer-coerced `Graph.degree` in `A` inside an `A`-factor
`F`. -/
theorem IsSetFactor.degree_mem {G : Graph α β} {A : Set ℤ} {F : Graph α β}
    (h : G.IsSetFactor A F) (v : V(G)) : (F.degree v.val : ℤ) ∈ A := by
  obtain ⟨d, hd, hmem⟩ := h.2 v
  rw [degree_def, hd, ENat.toNat_natCast]
  exact hmem

/-- An `A`-factor of `G` witnesses `G.HasSetFactor A`. -/
theorem IsSetFactor.hasSetFactor {G : Graph α β} {A : Set ℤ} {F : Graph α β}
    (h : G.IsSetFactor A F) : G.HasSetFactor A := ⟨F, h⟩

/-- Enlarging the degree target set `A ⊆ B` preserves `Graph.IsSetFactor`. -/
theorem IsSetFactor.mono_set {G : Graph α β} {A B : Set ℤ} {F : Graph α β}
    (h : G.IsSetFactor A F) (hAB : A ⊆ B) : G.IsSetFactor B F :=
  ⟨h.1, fun v ↦ let ⟨d, hd, hmem⟩ := h.2 v; ⟨d, hd, hAB hmem⟩⟩

/-- Enlarging the degree target set `A ⊆ B` preserves `Graph.HasSetFactor`. -/
theorem HasSetFactor.mono_set {G : Graph α β} {A B : Set ℤ}
    (h : G.HasSetFactor A) (hAB : A ⊆ B) : G.HasSetFactor B :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono_set hAB⟩

/-- Every `A`-factor of a spanning subgraph `G ≤s G'` is also an `A`-factor of `G'`. -/
theorem IsSetFactor.of_isSpanningSubgraph {G G' F : Graph α β} {A : Set ℤ}
    (hGG' : G ≤s G') (hF : G.IsSetFactor A F) : G'.IsSetFactor A F :=
  ⟨⟨hF.1.le.trans hGG'.le, hF.1.vertexSet_eq.trans hGG'.vertexSet_eq⟩,
    fun w ↦ hF.2 ⟨w.val, hGG'.vertexSet_eq.symm ▸ w.property⟩⟩

/-- Existence of an `A`-factor transfers along a spanning-subgraph inclusion `G ≤s G'`. -/
theorem HasSetFactor.of_isSpanningSubgraph {G G' : Graph α β} {A : Set ℤ}
    (hGG' : G ≤s G') (hG : G.HasSetFactor A) : G'.HasSetFactor A :=
  let ⟨F, hF⟩ := hG; ⟨F, hF.of_isSpanningSubgraph hGG'⟩

/-- For constant bounds `a, b : ℕ`, a constant `(a, b)`-factor is equivalently an `Icc (a : ℤ) b`
set-factor. -/
theorem isGFFactor_iff_isSetFactor_Icc (G : Graph α β) (a b : ℕ) (F : Graph α β) :
    G.IsGFFactor (fun _ ↦ a) (fun _ ↦ b) F ↔ G.IsSetFactor (Icc (a : ℤ) (b : ℤ)) F := by
  rw [isGFFactor_iff, isSetFactor_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ⟨fun ⟨ha, hb⟩ ↦ ?_, ?_⟩
  · have hne : F.eDegree v.val ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top b) hb
    refine ⟨(F.eDegree v.val).toNat, (ENat.natCast_toNat hne).symm, ?_⟩
    rw [← ENat.natCast_toNat hne, Nat.cast_le] at ha hb
    exact ⟨Int.ofNat_le.mpr ha, Int.ofNat_le.mpr hb⟩
  · rintro ⟨d, hd, ha, hb⟩
    rw [hd, Nat.cast_le, Nat.cast_le]
    exact ⟨Int.ofNat_le.mp ha, Int.ofNat_le.mp hb⟩

/-- For constant bounds `a, b : ℕ`, a multigraph has a constant `(a, b)`-factor if and only if it
has an `Icc (a : ℤ) b` set-factor. -/
theorem hasGFFactor_iff_hasSetFactor_Icc (G : Graph α β) (a b : ℕ) :
    G.HasGFFactor (fun _ ↦ a) (fun _ ↦ b) ↔ G.HasSetFactor (Icc (a : ℤ) (b : ℤ)) := by
  rw [hasGFFactor_iff, hasSetFactor_iff]
  exact exists_congr fun F ↦ isGFFactor_iff_isSetFactor_Icc G a b F

end SetFactors

/-! ### Spanning $f'$-Trees -/

section SpanningFTrees

variable {α : Type u} {β : Type v}

/-- A spanning tree `T` of `G` is a **spanning `f'`-tree** for `f' : V(G) → ℕ` if every actual
vertex `v : V(G)` satisfies `T.eDegree v.1 ≤ (f' v : ℕ∞)`. -/
def IsSpanningFTree (G : Graph α β) (f' : V(G) → ℕ) (T : Graph α β) : Prop :=
  T.IsSpanningTree G ∧ ∀ v : V(G), T.eDegree v.val ≤ (f' v : ℕ∞)

/-- Unfolding characterization of `Graph.IsSpanningFTree`. -/
theorem isSpanningFTree_def (G : Graph α β) (f' : V(G) → ℕ) (T : Graph α β) :
    G.IsSpanningFTree f' T =
      (T.IsSpanningTree G ∧ ∀ v : V(G), T.eDegree v.val ≤ (f' v : ℕ∞)) := (rfl)

/-- Logical characterization of `Graph.IsSpanningFTree`. -/
theorem isSpanningFTree_iff {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β} :
    G.IsSpanningFTree f' T ↔
      T.IsSpanningTree G ∧ ∀ v : V(G), T.eDegree v.val ≤ (f' v : ℕ∞) := Iff.rfl

/-- Natural-number `Graph.degree` characterization of `Graph.IsSpanningFTree` when `E(G)` is
finite. -/
theorem isSpanningFTree_iff_degree {G : Graph α β} [Finite E(G)] {f' : V(G) → ℕ}
    {T : Graph α β} :
    G.IsSpanningFTree f' T ↔ T.IsSpanningTree G ∧ ∀ v : V(G), T.degree v.val ≤ f' v := by
  rw [isSpanningFTree_iff]
  refine and_congr_right fun hTG ↦ forall_congr' fun v ↦ ?_
  have hfin : (T.incidenceSet v.val).Finite :=
    (Set.toFinite E(G)).subset ((T.incidenceSet_subset_edgeSet v.val).trans hTG.le.edgeSet_mono)
  rw [← T.cast_degree_eq hfin, Nat.cast_le]

/-- A multigraph `G` **has a spanning `f'`-tree** if there exists `T` with
`G.IsSpanningFTree f' T`. -/
def HasSpanningFTree (G : Graph α β) (f' : V(G) → ℕ) : Prop :=
  ∃ T : Graph α β, G.IsSpanningFTree f' T

/-- Unfolding characterization of `Graph.HasSpanningFTree`. -/
theorem hasSpanningFTree_def (G : Graph α β) (f' : V(G) → ℕ) :
    G.HasSpanningFTree f' = (∃ T : Graph α β, G.IsSpanningFTree f' T) := (rfl)

/-- Logical characterization of `Graph.HasSpanningFTree`. -/
theorem hasSpanningFTree_iff {G : Graph α β} {f' : V(G) → ℕ} :
    G.HasSpanningFTree f' ↔ ∃ T : Graph α β, G.IsSpanningFTree f' T := Iff.rfl

/-- Every spanning `f'`-tree of `G` is a spanning tree of `G`. -/
theorem IsSpanningFTree.isSpanningTree {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : T.IsSpanningTree G := h.1

/-- Every spanning `f'`-tree of `G` is a spanning subgraph of `G`. -/
theorem IsSpanningFTree.isSpanningSubgraph {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : T ≤s G := h.1.isSpanningSubgraph

/-- Every spanning `f'`-tree of `G` is a subgraph of `G`. -/
theorem IsSpanningFTree.le {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : T ≤ G := h.1.le

/-- Every spanning `f'`-tree of `G` has the same vertex set as `G`. -/
theorem IsSpanningFTree.vertexSet_eq {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : V(T) = V(G) := h.1.vertexSet_eq

/-- Every spanning `f'`-tree is a tree. -/
theorem IsSpanningFTree.isTree {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : T.IsTree := h.1.isTree

/-- Any multigraph admitting a spanning `f'`-tree is connected. -/
theorem IsSpanningFTree.connected {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : G.Connected := h.1.connected

/-- Natural-number degree bound `T.degree v.1 ≤ f' v` for a spanning `f'`-tree `T`. -/
theorem IsSpanningFTree.degree_le {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) (v : V(G)) : T.degree v.val ≤ f' v := by
  rw [degree_def]
  exact ENat.toNat_le_of_le_natCast (h.2 v)

/-- Every spanning `f'`-tree of `G` is a `(0, f')`-factor of `G`. -/
theorem IsSpanningFTree.isGFFactor {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : G.IsGFFactor (fun _ ↦ 0) f' T := by
  simp [h.isSpanningSubgraph, h.2]

/-- A spanning `f'`-tree of `G` witnesses `G.HasSpanningFTree f'`. -/
theorem IsSpanningFTree.hasSpanningFTree {G : Graph α β} {f' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) : G.HasSpanningFTree f' := ⟨T, h⟩

/-- Increasing the upper bound `f' ≤ f''` preserves `Graph.IsSpanningFTree`. -/
theorem IsSpanningFTree.mono_bound {G : Graph α β} {f' f'' : V(G) → ℕ} {T : Graph α β}
    (h : G.IsSpanningFTree f' T) (hf : ∀ v, f' v ≤ f'' v) : G.IsSpanningFTree f'' T :=
  ⟨h.1, fun v ↦ (h.2 v).trans (Nat.cast_le.mpr (hf v))⟩

/-- Existence of a spanning `f'`-tree is monotone in the upper bound `f'`. -/
theorem HasSpanningFTree.mono_bound {G : Graph α β} {f' f'' : V(G) → ℕ}
    (h : G.HasSpanningFTree f') (hf : ∀ v, f' v ≤ f'' v) : G.HasSpanningFTree f'' :=
  let ⟨T, hT⟩ := h; ⟨T, hT.mono_bound hf⟩

/-- Every spanning `f'`-tree of a spanning subgraph `G ≤s G'` is also a spanning tree of `G'`
with the corresponding degree bound. -/
theorem IsSpanningFTree.of_isSpanningSubgraph {G G' T : Graph α β} {f' : V(G') → ℕ}
    (hGG' : G ≤s G')
    (hT : G.IsSpanningFTree (fun v ↦ f' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩) T) :
    G'.IsSpanningFTree f' T :=
  ⟨(isSpanningTree_def T G').mpr ⟨hT.isSpanningSubgraph.trans hGG', hT.isTree⟩,
    fun w ↦ by simpa only [Subtype.coe_eta] using hT.2 ⟨w.val, hGG'.vertexSet_eq.symm ▸ w.property⟩⟩

/-- Existence of a spanning `f'`-tree transfers along a spanning-subgraph inclusion `G ≤s G'`. -/
theorem HasSpanningFTree.of_isSpanningSubgraph {G G' : Graph α β} {f' : V(G') → ℕ}
    (hGG' : G ≤s G')
    (hG : G.HasSpanningFTree (fun v ↦ f' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩)) :
    G'.HasSpanningFTree f' :=
  let ⟨T, hT⟩ := hG; ⟨T, hT.of_isSpanningSubgraph hGG'⟩

end SpanningFTrees

/-! ### Hamiltonian Paths and Spanning $2$-Trees -/

section HamiltonianPath

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A multigraph `G` **has a Hamiltonian path** if some walk in `G` is a Hamiltonian path. -/
def HasHamiltonianPath (G : Graph α β) : Prop :=
  ∃ (x y : α) (p : G.Walk x y), p.IsHamiltonianPath

/-- Unfolding characterization of `Graph.HasHamiltonianPath`. -/
theorem hasHamiltonianPath_def (G : Graph α β) :
    G.HasHamiltonianPath = (∃ (x y : α) (p : G.Walk x y), p.IsHamiltonianPath) := (rfl)

/-- Logical characterization of `Graph.HasHamiltonianPath`. -/
theorem hasHamiltonianPath_iff {G : Graph α β} :
    G.HasHamiltonianPath ↔ ∃ (x y : α) (p : G.Walk x y), p.IsHamiltonianPath := Iff.rfl

namespace Walk.IsHamiltonianPath

/-- The vertex set of a Hamiltonian path coincides with `V(G)`. -/
theorem vertexSet_eq {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) :
    p.vertexSet = V(G) :=
  ((Walk.isHamiltonianPath_def p).mp hp).2

/-- The starting vertex of a Hamiltonian path is an actual vertex of `G`. -/
theorem start_mem {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) : x ∈ V(G) :=
  hp.vertexSet_eq ▸ p.start_mem_vertexSet

/-- The ending vertex of a Hamiltonian path is an actual vertex of `G`. -/
theorem end_mem {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) : y ∈ V(G) :=
  hp.vertexSet_eq ▸ p.end_mem_vertexSet_self

/-- Every actual vertex of `G` belongs to the support of a Hamiltonian path. -/
theorem mem_support {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) {w : α}
    (hw : w ∈ V(G)) : w ∈ p.support :=
  (p.mem_vertexSet_iff w).mp (hp.vertexSet_eq.symm ▸ hw)

/-- A Hamiltonian path witnesses `G.HasHamiltonianPath`. -/
theorem hasHamiltonianPath {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) :
    G.HasHamiltonianPath :=
  ⟨x, y, p, hp⟩

/-- Any multigraph admitting a Hamiltonian path has a finite vertex set. -/
theorem finite_vertexSet {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) :
    V(G).Finite :=
  hp.vertexSet_eq ▸ p.vertexSet_finite

/-- Restricting `G` to the edges of a Hamiltonian path `p` equals the traced walk graph
`G.walkGraph p`. -/
theorem restrict_edges_eq_walkGraph {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) :
    G.restrict {e | e ∈ p.edges} = G.walkGraph p := by
  refine Graph.ext ?_ fun e a b ↦ ?_
  · rw [vertexSet_restrict, Walk.vertexSet_walkGraph, ← Walk.vertexSet_def, hp.vertexSet_eq]
  · rw [restrict_isLink, Walk.walkGraph_isLink, mem_ofPred_eq, and_comm]

/-- Any multigraph admitting a Hamiltonian path is connected. -/
theorem connected {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) : G.Connected := by
  have hconn : (G.restrict {e | e ∈ p.edges}).Connected := by
    rw [hp.restrict_edges_eq_walkGraph]
    exact p.connected_walkGraph
  rw [connected_iff_forall_reachable]
  exact ⟨⟨x, hp.start_mem⟩, fun a b ha hb ↦
    (hconn.reachable (by simpa using ha) (by simpa using hb)).mono restrict_le⟩

/-- Restricting `G` to the traversed edges of a Hamiltonian path `p` yields a spanning tree of
`G`. -/
theorem isSpanningTree_restrict {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) :
    (G.restrict {e | e ∈ p.edges}).IsSpanningTree G := by
  classical
  let T : Graph α β := G.restrict {e | e ∈ p.edges}
  have hTeq : T = G.walkGraph p := hp.restrict_edges_eq_walkGraph
  have hVfin : Finite V(T) := by
    rw [vertexSet_restrict]
    exact hp.finite_vertexSet.to_subtype
  have hEeq : E(T) = {e | e ∈ p.edges} := by
    rw [hTeq, Walk.edgeSet_walkGraph]
  have hEfin : Finite E(T) := by
    rw [hEeq]
    exact p.edges.finite_toSet.to_subtype
  have hVcard : V(T).ncard = p.length + 1 := by
    have hset : V(T) = (p.support.toFinset : Set α) := by
      rw [vertexSet_restrict, ← hp.vertexSet_eq]
      ext w
      simp
    rw [hset, ncard_coe_finset, List.toFinset_card_of_nodup hp.isPath.support_nodup,
      Walk.length_support]
  have hEcard : E(T).ncard = p.length := by
    have hset : E(T) = (p.edges.toFinset : Set β) := by
      rw [hEeq]
      ext e
      simp
    rw [hset, ncard_coe_finset,
      List.toFinset_card_of_nodup (p.edges_nodup_of_support_nodup hp.isPath.support_nodup),
      Walk.length_edges]
  refine (isSpanningTree_def T G).mpr ⟨G.restrict_isSpanningSubgraph _, ?_⟩
  refine isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨?_, by omega⟩
  rw [hTeq]
  exact p.connected_walkGraph

private theorem ncard_setOf_mem_edges_inc_start_le_one {a b : α} {q : G.Walk a b}
    (hq : q.IsPath) : {e : β | e ∈ q.edges ∧ G.Inc e a}.ncard ≤ 1 := by
  cases q with
  | nil =>
    have hempty : {e : β | e ∈ (Walk.nil : G.Walk a a).edges ∧ G.Inc e a} = ∅ := by ext; simp
    rw [hempty, ncard_empty]
    exact Nat.zero_le 1
  | @cons _ z _ e₀ h₀ r =>
    obtain ⟨_, ha_not⟩ := (Walk.isPath_cons e₀ h₀ r).mp hq
    have hsub : {e : β | e ∈ (Walk.cons e₀ h₀ r).edges ∧ G.Inc e a} ⊆ {e₀} := by
      rintro e ⟨he_mem, hea⟩
      simp only [Walk.edges_cons, List.mem_cons] at he_mem
      refine mem_singleton_iff.mpr (he_mem.resolve_right fun her ↦ ?_)
      obtain ⟨w, hew⟩ := hea
      exact ha_not (r.mem_support_of_isLink_of_mem_edges hew her)
    exact (ncard_le_ncard hsub (finite_singleton e₀)).trans_eq (ncard_singleton e₀)

/-- Along a Hamiltonian path `p`, every vertex `w : V(G)` has `Graph.degree` at most `2` in
`G.restrict {e | e ∈ p.edges}`. -/
theorem degree_restrict_le_two {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) (w : V(G)) :
    (G.restrict {e | e ∈ p.edges}).degree w.val ≤ 2 := by
  let T : Graph α β := G.restrict {e | e ∈ p.edges}
  have hloop : T.Loopless := hp.isSpanningTree_restrict.isTree.loopless
  rw [T.degree_eq_incidenceCount, T.incidenceCount_def]
  obtain ⟨q, r, heq⟩ := Walk.mem_support_iff_exists_append.mp (hp.mem_support w.property)
  have hpath_qr : (q.append r).IsPath := heq ▸ hp.isPath
  have hq_path : q.reverse.IsPath := by
    rw [Walk.isPath_reverse, Walk.isPath_def]
    exact (List.nodup_append.mp ((Walk.support_append q r) ▸ hpath_qr.support_nodup)).1
  have hr_path : r.IsPath := by
    rw [Walk.isPath_def]
    exact (List.nodup_append.mp
      ((Walk.support_append_eq_support_dropLast_append q r) ▸ hpath_qr.support_nodup)).2.1
  have hinc_eq : T.incidenceSet w.val =
      {e : β | e ∈ q.reverse.edges ∧ G.Inc e w.val} ∪ {e : β | e ∈ r.edges ∧ G.Inc e w.val} := by
    ext e
    simp only [T, mem_incidenceSet, restrict_inc, mem_ofPred_eq, heq,
      Walk.edges_append, List.mem_append, mem_union, Walk.edges_reverse, List.mem_reverse]
    tauto
  rw [hinc_eq]
  exact (ncard_union_le _ _).trans
    (add_le_add (ncard_setOf_mem_edges_inc_start_le_one hq_path)
      (ncard_setOf_mem_edges_inc_start_le_one hr_path))

/-- Restricting `G` to the edges of a Hamiltonian path `p` produces a spanning $2$-tree of `G`. -/
theorem isSpanningFTree_two {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) :
    G.IsSpanningFTree (fun _ ↦ 2) (G.restrict {e | e ∈ p.edges}) := by
  refine ⟨hp.isSpanningTree_restrict, fun w ↦ ?_⟩
  have hfin : ((G.restrict {e | e ∈ p.edges}).incidenceSet w.val).Finite :=
    p.edges.finite_toSet.subset fun _ he ↦ (restrict_inc.mp he).2
  rw [← (G.restrict {e | e ∈ p.edges}).cast_degree_eq hfin]
  exact Nat.cast_le.mpr (hp.degree_restrict_le_two w)

end Walk.IsHamiltonianPath

/-- Every multigraph containing a Hamiltonian path contains a spanning $2$-tree. -/
theorem HasHamiltonianPath.hasSpanningFTree_two {G : Graph α β} (h : G.HasHamiltonianPath) :
    G.HasSpanningFTree (fun _ ↦ 2) := by
  obtain ⟨_, _, p, hp⟩ := h
  exact ⟨G.restrict {e | e ∈ p.edges}, hp.isSpanningFTree_two⟩

end HamiltonianPath

end Graph
