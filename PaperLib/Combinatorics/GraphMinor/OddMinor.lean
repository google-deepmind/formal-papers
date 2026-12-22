module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.FinCases

/-!
# Odd Graph Minors, Edge-Cut Contractions, and Odd Clique Expansions

This module develops the theory of odd graph minors and odd clique minors on `SimpleGraph`, their
characterization via parity-respecting edge-cut contractions, their spanning-tree expansion
characterization for complete graphs, bipartite obstructions to odd $K_3$-minors, and small-order
base cases:

1. **Cut subgraphs (`SimpleGraph.cutSubgraph`)**: the spanning subgraph retaining the edges of $G$
   whose endpoints receive distinct colors under a Boolean vertex coloring.
2. **Odd minor models and the odd minor relation (`SimpleGraph.IsOddMinorModel`,
   `SimpleGraph.IsOddMinor`, `SimpleGraph.HasOddCliqueMinor`)**: connected pairwise-disjoint branch
   sets equipped with a vertex $2$-coloring whose cut subgraph is connected on every branch set
   (equivalently, each branch set admits a properly $2$-colored spanning tree) and which realizes
   every edge of the pattern graph by a monochromatic edge; reduction to ordinary minors,
   reflexivity, subgraph monotonicity, injective adjacency-preserving maps, graph embeddings,
   isomorphism invariance on both arguments, and vertex-cardinality bounds.
3. **Edge-cut contraction characterization (`SimpleGraph.IsEdgeCutOddMinor`,
   `SimpleGraph.isOddMinor_iff_isEdgeCutOddMinor`)**: equivalence between
   `SimpleGraph.IsOddMinor H G` and obtaining $H$ as a connected-partition quotient of a subgraph
   $G'$ of an induced subgraph $G[U]$ whose cut edges (with respect to a Boolean coloring) span
   every contracted class while all inter-class edges of $G'$ are monochromatic and all intra-class
   edges of $G'$ belong to the cut.
4. **Odd clique expansions (`SimpleGraph.IsOddCliqueExpansion`,
   `SimpleGraph.hasOddCliqueMinor_iff_exists_isOddCliqueExpansion`)**: equivalence between
   `SimpleGraph.HasOddCliqueMinor G k` and $k$ pairwise-disjoint nonempty trees in $G$ accompanied
   by a vertex $2$-coloring that is proper on each tree $T_i$ and admits a monochromatic connecting
   edge of $G$ between every pair of distinct trees.
5. **Bipartite obstruction, small-order base cases, and non-induced branch witness
   (`SimpleGraph.IsBipartite.not_hasOddCliqueMinor_three`,
   `SimpleGraph.not_hasOddCliqueMinor_three_completeBipartiteGraph`,
   `SimpleGraph.hasOddCliqueMinor_zero`, `SimpleGraph.hasOddCliqueMinor_one_iff`,
   `SimpleGraph.hasOddCliqueMinor_two_iff`)**: exclusion of odd $K_3$-minors (and all odd
   $K_k$-minors for $k \ge 3$) in bipartite graphs and complete bipartite graphs, positive odd
   $K_3$-minor witness on $K_3$, a positive non-induced branch-set witness, and exact
   characterizations for $k \in \{0, 1, 2\}$.

## Main declarations

* `SimpleGraph.cutSubgraph`, `SimpleGraph.cutSubgraph_def`, `SimpleGraph.cutSubgraph_adj_iff`,
  `SimpleGraph.cutSubgraph_le`.
* `SimpleGraph.IsOddMinorModel`, `SimpleGraph.IsOddMinor`, `SimpleGraph.HasOddCliqueMinor`,
  together with `SimpleGraph.isOddMinorModel_def`, `SimpleGraph.isOddMinorModel_iff`,
  `SimpleGraph.IsOddMinorModel.nonempty`, `SimpleGraph.IsOddMinorModel.cut_connected`,
  `SimpleGraph.IsOddMinorModel.connected`, `SimpleGraph.IsOddMinorModel.disjoint`,
  `SimpleGraph.IsOddMinorModel.exists_adj_mono`, `SimpleGraph.IsOddMinorModel.of_proper_on_branch`,
  `SimpleGraph.IsOddMinorModel.isMinorModel`, `SimpleGraph.isOddMinor_def`,
  `SimpleGraph.isOddMinor_iff`, `SimpleGraph.hasOddCliqueMinor_def`, and
  `SimpleGraph.hasOddCliqueMinor_iff`.
* `SimpleGraph.IsOddMinor.isMinor`, `SimpleGraph.IsOddMinor.of_injective_of_adj`,
  `SimpleGraph.IsOddMinor.of_embedding`, `SimpleGraph.IsOddMinor.refl`,
  `SimpleGraph.IsOddMinor.of_le`, `SimpleGraph.IsOddMinor.of_le_left`,
  `SimpleGraph.Iso.isOddMinor_congr_left`, `SimpleGraph.Iso.isOddMinor_congr_right`,
  `SimpleGraph.IsOddMinor.card_le`, `SimpleGraph.HasOddCliqueMinor.hasCliqueMinor`,
  `SimpleGraph.HasOddCliqueMinor.le_card`, and `SimpleGraph.HasOddCliqueMinor.mono`.
* `SimpleGraph.IsEdgeCutOddMinor`, `SimpleGraph.isEdgeCutOddMinor_def`,
  `SimpleGraph.isEdgeCutOddMinor_iff`, and `SimpleGraph.isOddMinor_iff_isEdgeCutOddMinor`.
* `SimpleGraph.IsOddCliqueExpansion`, `SimpleGraph.isOddCliqueExpansion_def`,
  `SimpleGraph.isOddCliqueExpansion_iff`, `SimpleGraph.IsOddCliqueExpansion.of_proper_on_branch`,
  and `SimpleGraph.hasOddCliqueMinor_iff_exists_isOddCliqueExpansion`.
* `SimpleGraph.IsBipartite.not_hasOddCliqueMinor_three`,
  `SimpleGraph.IsBipartite.not_hasOddCliqueMinor`,
  `SimpleGraph.not_hasOddCliqueMinor_three_completeBipartiteGraph`,
  `SimpleGraph.hasOddCliqueMinor_three_completeGraph_fin3`,
  `SimpleGraph.exists_isOddMinorModel_non_bipartite_induce`,
  `SimpleGraph.hasOddCliqueMinor_zero`, `SimpleGraph.hasOddCliqueMinor_one_iff`,
  `SimpleGraph.hasOddCliqueMinor_two_iff`, and `SimpleGraph.hasOddCliqueMinor_two_iff_ne_bot`.

## References

* Raphael Steiner, *Hadwiger's conjecture and topological bounds*, arXiv:2312.17130 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section CutSubgraph

variable {V : Type*}

/-- Given a simple graph $G$ on $V$ and a Boolean vertex coloring
$\mathrm{cut} \colon V \to \{0, 1\}$, the *cut subgraph* `G.cutSubgraph cut` retains precisely the
edges of $G$ whose endpoints receive distinct colors under $\mathrm{cut}$. -/
def cutSubgraph (G : SimpleGraph V) (cut : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ cut x ≠ cut y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `SimpleGraph.cutSubgraph`. -/
lemma cutSubgraph_def (G : SimpleGraph V) (cut : V → Bool) :
    (G.cutSubgraph cut).Adj = fun x y ↦ G.Adj x y ∧ cut x ≠ cut y := rfl

/-- Adjacency characterization for `SimpleGraph.cutSubgraph`. -/
@[simp, grind =]
lemma cutSubgraph_adj_iff {G : SimpleGraph V} {cut : V → Bool} {x y : V} :
    (G.cutSubgraph cut).Adj x y ↔ G.Adj x y ∧ cut x ≠ cut y := Iff.rfl

/-- Every cut subgraph `G.cutSubgraph cut` is a spanning subgraph of `G`. -/
theorem cutSubgraph_le (G : SimpleGraph V) (cut : V → Bool) : G.cutSubgraph cut ≤ G :=
  fun _ _ h ↦ h.1

end CutSubgraph

section OddMinorModel

variable {U W V : Type*}

private lemma connected_of_surjective_hom {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (hG₁ : G₁.Connected) (f : G₁ →g G₂) (hf : Function.Surjective f) : G₂.Connected := by
  rw [connected_iff]
  obtain ⟨a₀⟩ := hG₁.nonempty
  refine ⟨fun b₁ b₂ ↦ ?_, ⟨f a₀⟩⟩
  obtain ⟨a₁, rfl⟩ := hf b₁
  obtain ⟨a₂, rfl⟩ := hf b₂
  obtain ⟨p⟩ := hG₁.preconnected a₁ a₂
  exact ⟨p.map f⟩

/-- Let $H$ be a simple graph on $W$ and $G$ a simple graph on $V$. A branch-set family
$B \colon W \to \mathcal{P}(V)$ together with a vertex $2$-coloring $c \colon V \to \{0, 1\}$ is an
*odd minor model* of $H$ in $G$ if each branch set $B(u)$ is nonempty and connected in the cut
subgraph `G.cutSubgraph c`, distinct branch sets are disjoint, and every edge $u \sim_H v$ is
witnessed by at least one monochromatic edge of $G$ between $B(u)$ and $B(v)$. -/
def IsOddMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) (c : V → Bool) :
    Prop :=
  (∀ u, (B u).Nonempty) ∧
    (∀ u, ((G.cutSubgraph c).induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    (∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y ∧ c x = c y)

/-- Definitional expansion of `SimpleGraph.IsOddMinorModel`. -/
lemma isOddMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V)
    (c : V → Bool) :
    IsOddMinorModel H G B c =
      ((∀ u, (B u).Nonempty) ∧
        (∀ u, ((G.cutSubgraph c).induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        (∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y ∧ c x = c y)) := rfl

/-- Unfolding characterization of `SimpleGraph.IsOddMinorModel`. -/
@[grind =]
lemma isOddMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V)
    (c : V → Bool) :
    IsOddMinorModel H G B c ↔
      (∀ u, (B u).Nonempty) ∧
        (∀ u, ((G.cutSubgraph c).induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        (∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y ∧ c x = c y) := Iff.rfl

/-- Every branch set in an odd minor model is nonempty. -/
theorem IsOddMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    {c : V → Bool} (h : IsOddMinorModel H G B c) (u : W) : (B u).Nonempty :=
  h.1 u

/-- Every branch set in an odd minor model induces a connected subgraph of `G.cutSubgraph c`. -/
theorem IsOddMinorModel.cut_connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    {c : V → Bool} (h : IsOddMinorModel H G B c) (u : W) :
    ((G.cutSubgraph c).induce (B u)).Connected :=
  h.2.1 u

/-- Every branch set in an odd minor model induces a connected subgraph of the host graph. -/
theorem IsOddMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    {c : V → Bool} (h : IsOddMinorModel H G B c) (u : W) : (G.induce (B u)).Connected :=
  let f : (G.cutSubgraph c).induce (B u) →g G.induce (B u) :=
    { toFun := id, map_rel' := fun hadj ↦ hadj.1 }
  connected_of_surjective_hom (h.cut_connected u) f Function.surjective_id

/-- Distinct vertices have disjoint branch sets in any odd minor model. -/
theorem IsOddMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    {c : V → Bool} (h : IsOddMinorModel H G B c) {u v : W} (hne : u ≠ v) : Disjoint (B u) (B v) :=
  h.2.2.1 hne

/-- Every edge of the pattern graph is witnessed by a monochromatic edge of the host graph between
the corresponding branch sets. -/
theorem IsOddMinorModel.exists_adj_mono {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    {c : V → Bool} (h : IsOddMinorModel H G B c) {u v : W} (hadj : H.Adj u v) :
    ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y ∧ c x = c y :=
  h.2.2.2 hadj

/-- Sufficient criterion for an odd minor model when the vertex $2$-coloring `c` is proper on
every induced branch subgraph `G[B u]`. -/
theorem IsOddMinorModel.of_proper_on_branch {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} {c : V → Bool}
    (hne : ∀ u, (B u).Nonempty)
    (hconn : ∀ u, (G.induce (B u)).Connected)
    (hdisj : Pairwise (fun u v ↦ Disjoint (B u) (B v)))
    (hprop : ∀ u, ∀ ⦃x y : V⦄, x ∈ B u → y ∈ B u → G.Adj x y → c x ≠ c y)
    (hmono : ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y ∧ c x = c y) :
    IsOddMinorModel H G B c := by
  refine ⟨hne, fun u ↦ ?_, hdisj, hmono⟩
  let f : G.induce (B u) →g (G.cutSubgraph c).induce (B u) :=
    { toFun := id
      map_rel' := fun {a b} hadj ↦ ⟨hadj, hprop u a.property b.property hadj⟩ }
  exact connected_of_surjective_hom (hconn u) f Function.surjective_id

/-- Every odd minor model forgets the coloring to yield an ordinary connected branch-set minor
model. -/
theorem IsOddMinorModel.isMinorModel {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    {c : V → Bool} (h : IsOddMinorModel H G B c) : IsMinorModel H G B :=
  ⟨h.nonempty, h.connected, fun _ _ hne ↦ h.disjoint hne, fun _ _ hadj ↦
    let ⟨x, hx, y, hy, hxy, _⟩ := h.exists_adj_mono hadj
    ⟨x, hx, y, hy, hxy⟩⟩

/-- A simple graph $H$ on $W$ is an *odd minor* of a simple graph $G$ on $V$ if there exist a
branch-set family $B \colon W \to \mathcal{P}(V)$ and a vertex $2$-coloring
$c \colon V \to \{0, 1\}$ forming an odd minor model of $H$ in $G$. -/
def IsOddMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (B : W → Set V) (c : V → Bool), IsOddMinorModel H G B c

/-- Definitional expansion of `SimpleGraph.IsOddMinor`. -/
lemma isOddMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsOddMinor H G = ∃ (B : W → Set V) (c : V → Bool), IsOddMinorModel H G B c := rfl

/-- Unfolding characterization of `SimpleGraph.IsOddMinor`. -/
@[simp, grind =]
lemma isOddMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsOddMinor H G ↔ ∃ (B : W → Set V) (c : V → Bool), IsOddMinorModel H G B c := Iff.rfl

/-- A simple graph $G$ *has an odd $K_k$-minor* (`SimpleGraph.HasOddCliqueMinor G k`) if the
complete graph `SimpleGraph.completeGraph (Fin k)` is an odd minor of $G$. -/
def HasOddCliqueMinor (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsOddMinor (completeGraph (Fin k)) G

/-- Definitional expansion of `SimpleGraph.HasOddCliqueMinor`. -/
lemma hasOddCliqueMinor_def (G : SimpleGraph V) (k : ℕ) :
    G.HasOddCliqueMinor k = IsOddMinor (completeGraph (Fin k)) G := rfl

/-- Unfolding characterization of `SimpleGraph.HasOddCliqueMinor`. -/
@[simp, grind =]
lemma hasOddCliqueMinor_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasOddCliqueMinor k ↔ IsOddMinor (completeGraph (Fin k)) G := Iff.rfl

/-- Every odd minor of $G$ is in particular a minor of $G$. -/
theorem IsOddMinor.isMinor {H : SimpleGraph W} {G : SimpleGraph V} (h : IsOddMinor H G) :
    IsMinor H G :=
  let ⟨B, _, hB⟩ := h
  ⟨B, hB.isMinorModel⟩

/-- An injective map preserving adjacency exhibits the domain graph as an odd minor of the
codomain graph via singleton branch sets and a constant vertex coloring. -/
theorem IsOddMinor.of_injective_of_adj {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsOddMinor H G := by
  refine ⟨fun u ↦ {f u}, fun _ ↦ true, fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (hf.ne hne),
    fun _ _ huv ↦ ⟨f _, Set.mem_singleton _, f _, Set.mem_singleton _, hadj huv, rfl⟩⟩
  rw [connected_iff]
  exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩

/-- Odd minor containment is preserved under graph embeddings into a larger host graph. -/
theorem IsOddMinor.of_embedding {H : SimpleGraph U} {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ↪g G₂) (h : IsOddMinor H G₁) : IsOddMinor H G₂ := by
  classical
  obtain ⟨B, c, hB⟩ := h
  let c₂ : V → Bool := fun y ↦ if hy : ∃ x, e x = y then c hy.choose else false
  have hc₂ : ∀ x : W, c₂ (e x) = c x := fun x ↦ by
    have hex : ∃ x', e x' = e x := ⟨x, rfl⟩
    simp only [c₂, hex, ↓reduceDIte]
    exact congrArg c (e.injective hex.choose_spec)
  refine ⟨fun u ↦ e '' B u, c₂, fun u ↦ (hB.nonempty u).image e, fun u ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (hB.disjoint hne),
    fun _ _ hadj ↦ ?_⟩
  · let ψ : (G₁.cutSubgraph c).induce (B u) ≃g (G₂.cutSubgraph c₂).induce (e '' B u) :=
      { toEquiv := Equiv.Set.image e (B u) e.injective
        map_rel_iff' := by
          intro a b
          change (G₂.Adj (e a.val) (e b.val) ∧ c₂ (e a.val) ≠ c₂ (e b.val)) ↔
            (G₁.Adj a.val b.val ∧ c a.val ≠ c b.val)
          rw [e.map_rel_iff, hc₂, hc₂] }
    exact ψ.connected_iff.mp (hB.cut_connected u)
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy, hc⟩ := hB.exists_adj_mono hadj
    exact ⟨e x₀, ⟨x₀, hx₀, rfl⟩, e y₀, ⟨y₀, hy₀, rfl⟩, e.map_rel_iff.mpr hxy, by simpa [hc₂]⟩

/-- Reflexivity of the odd graph minor relation: every simple graph is an odd minor of itself. -/
@[refl]
theorem IsOddMinor.refl (G : SimpleGraph V) : IsOddMinor G G :=
  IsOddMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ h

/-- Every spanning subgraph $G_1 \le G_2$ on the same vertex type is an odd minor of $G_2$. -/
theorem IsOddMinor.of_le {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : IsOddMinor G₁ G₂ :=
  IsOddMinor.of_injective_of_adj Function.injective_id fun _ _ hadj ↦ h hadj

/-- Deleting edges from the pattern graph preserves odd minor containment. -/
theorem IsOddMinor.of_le_left {H₁ H₂ : SimpleGraph W} {G : SimpleGraph V} (hle : H₁ ≤ H₂)
    (h : IsOddMinor H₂ G) : IsOddMinor H₁ G :=
  let ⟨B, c, hB⟩ := h
  ⟨B, c, hB.nonempty, hB.cut_connected, fun _ _ hne ↦ hB.disjoint hne,
    fun _ _ hadj ↦ hB.exists_adj_mono (hle hadj)⟩

private lemma isOddMinor_of_iso_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (φ : H₁ ≃g H₂) (h : IsOddMinor H₂ G) : IsOddMinor H₁ G := by
  obtain ⟨B, c, hB⟩ := h
  refine ⟨fun u ↦ B (φ u), c, fun u ↦ hB.nonempty (φ u), fun u ↦ hB.cut_connected (φ u),
    fun _ _ hne ↦ hB.disjoint (φ.injective.ne hne),
    fun _ _ hadj ↦ hB.exists_adj_mono (φ.map_rel_iff.mpr hadj)⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsOddMinor` in the left argument. -/
theorem Iso.isOddMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) : IsOddMinor H₁ G ↔ IsOddMinor H₂ G :=
  ⟨isOddMinor_of_iso_left e.symm, isOddMinor_of_iso_left e⟩

private lemma isOddMinor_of_iso_right {H : SimpleGraph U} {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (φ : G₁ ≃g G₂) (h : IsOddMinor H G₁) : IsOddMinor H G₂ := by
  obtain ⟨B, c, hB⟩ := h
  refine ⟨fun u ↦ φ '' B u, fun x ↦ c (φ.symm x), fun u ↦ (hB.nonempty u).image φ,
    fun u ↦ ?_, fun _ _ hne ↦ Set.disjoint_image_of_injective φ.injective (hB.disjoint hne),
    fun _ _ hadj ↦ ?_⟩
  · let ψ : (G₁.cutSubgraph c).induce (B u) ≃g
        (G₂.cutSubgraph (fun x ↦ c (φ.symm x))).induce (φ '' B u) :=
      { toEquiv := Equiv.Set.image φ (B u) φ.injective
        map_rel_iff' := by
          intro a b
          change (G₂.Adj (φ a.val) (φ b.val) ∧ c (φ.symm (φ a.val)) ≠ c (φ.symm (φ b.val))) ↔
            (G₁.Adj a.val b.val ∧ c a.val ≠ c b.val)
          simp only [φ.map_rel_iff, φ.symm_apply_apply] }
    exact ψ.connected_iff.mp (hB.cut_connected u)
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy, hc⟩ := hB.exists_adj_mono hadj
    refine ⟨φ x₀, ⟨x₀, hx₀, rfl⟩, φ y₀, ⟨y₀, hy₀, rfl⟩, φ.map_rel_iff.mpr hxy, ?_⟩
    simpa using hc

/-- Graph isomorphism invariance of `SimpleGraph.IsOddMinor` in the right argument. -/
theorem Iso.isOddMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) : IsOddMinor H G₁ ↔ IsOddMinor H G₂ :=
  ⟨isOddMinor_of_iso_right e, isOddMinor_of_iso_right e.symm⟩

/-- If $H$ is an odd minor of $G$ between finite graphs, then $|W| \le |V|$. -/
theorem IsOddMinor.card_le [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsOddMinor H G) : Fintype.card W ≤ Fintype.card V :=
  h.isMinor.card_le

/-- Every odd $K_k$-minor of $G$ is in particular a $K_k$-minor of $G$. -/
theorem HasOddCliqueMinor.hasCliqueMinor {G : SimpleGraph V} {k : ℕ}
    (h : G.HasOddCliqueMinor k) : G.HasCliqueMinor k :=
  h.isMinor

/-- If a finite graph $G$ has an odd $K_k$-minor, then $k \le |V|$. -/
theorem HasOddCliqueMinor.le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasOddCliqueMinor k) : k ≤ Fintype.card V :=
  h.hasCliqueMinor.le_card

/-- Downward monotonicity of odd clique minors in the clique order $k$. -/
theorem HasOddCliqueMinor.mono {G : SimpleGraph V} {m n : ℕ} (hmn : m ≤ n)
    (h : G.HasOddCliqueMinor n) : G.HasOddCliqueMinor m := by
  obtain ⟨B, c, hB⟩ := h
  let ι : Fin m → Fin n := Fin.castLE hmn
  have hinj : Function.Injective ι := Fin.castLE_injective hmn
  refine ⟨fun i ↦ B (ι i), c, fun i ↦ hB.nonempty (ι i), fun i ↦ hB.cut_connected (ι i),
    fun _ _ hij ↦ hB.disjoint (hinj.ne hij),
    fun _ _ hij ↦ hB.exists_adj_mono (hinj.ne hij)⟩

end OddMinorModel

section EdgeCutContraction

variable {W V : Type*}

/-- Edge-cut contraction predicate `SimpleGraph.IsEdgeCutOddMinor H G`: there exist a vertex subset
$U \subseteq V$, a subgraph $G'$ on $U$ of $G[U]$, a Boolean coloring
$\mathrm{cut} \colon U \to \{0, 1\}$, and an equivalence relation $s$ on $U$ such that every
$s$-class induces a connected subgraph of $G'_{\mathrm{cut}}$, every edge of $G'$ between distinct
$s$-classes is monochromatic under $\mathrm{cut}$, every edge of $G'$ inside an $s$-class is
bichromatic under $\mathrm{cut}$, and $H \simeq_g G' / s$. -/
def IsEdgeCutOddMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (U : Set V) (G' : SimpleGraph U) (cut : U → Bool) (s : Setoid U),
    (∀ x y : U, G'.Adj x y → G.Adj x.val y.val) ∧
    (G'.cutSubgraph cut).IsConnectedSetoid s ∧
    (∀ x y : U, G'.Adj x y → ¬ s.r x y → cut x = cut y) ∧
    (∀ x y : U, s.r x y → G'.Adj x y → cut x ≠ cut y) ∧
    Nonempty (H ≃g G'.quotientGraph s)

/-- Definitional expansion of `SimpleGraph.IsEdgeCutOddMinor`. -/
lemma isEdgeCutOddMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsEdgeCutOddMinor H G =
      ∃ (U : Set V) (G' : SimpleGraph U) (cut : U → Bool) (s : Setoid U),
        (∀ x y : U, G'.Adj x y → G.Adj x.val y.val) ∧
        (G'.cutSubgraph cut).IsConnectedSetoid s ∧
        (∀ x y : U, G'.Adj x y → ¬ s.r x y → cut x = cut y) ∧
        (∀ x y : U, s.r x y → G'.Adj x y → cut x ≠ cut y) ∧
        Nonempty (H ≃g G'.quotientGraph s) := rfl

/-- Unfolding characterization of `SimpleGraph.IsEdgeCutOddMinor`. -/
@[simp, grind =]
lemma isEdgeCutOddMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsEdgeCutOddMinor H G ↔
      ∃ (U : Set V) (G' : SimpleGraph U) (cut : U → Bool) (s : Setoid U),
        (∀ x y : U, G'.Adj x y → G.Adj x.val y.val) ∧
        (G'.cutSubgraph cut).IsConnectedSetoid s ∧
        (∀ x y : U, G'.Adj x y → ¬ s.r x y → cut x = cut y) ∧
        (∀ x y : U, s.r x y → G'.Adj x y → cut x ≠ cut y) ∧
        Nonempty (H ≃g G'.quotientGraph s) := Iff.rfl

/-- Characterization of odd minors via edge-cut contractions: `IsOddMinor H G` holds if and only
if `IsEdgeCutOddMinor H G` holds. -/
theorem isOddMinor_iff_isEdgeCutOddMinor {H : SimpleGraph W} {G : SimpleGraph V} :
    IsOddMinor H G ↔ IsEdgeCutOddMinor H G := by
  classical
  constructor
  · rintro ⟨B, c, hB⟩
    let U : Set V := minorModelSupp B
    have huniq : ∀ {u₁ u₂ : W} {x : V}, x ∈ B u₁ → x ∈ B u₂ → u₁ = u₂ := fun hx₁ hx₂ ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
    let ρ : U → W := fun x ↦ (mem_minorModelSupp_iff.mp x.property).choose
    have hρ_mem : ∀ x : U, x.val ∈ B (ρ x) :=
        fun x ↦ (mem_minorModelSupp_iff.mp x.property).choose_spec
    have hρ_eq : ∀ {x : U} {u : W}, x.val ∈ B u → ρ x = u := fun hx ↦ huniq (hρ_mem _) hx
    let s : Setoid U := Setoid.ker ρ
    let G' : SimpleGraph U :=
      { Adj := fun x y ↦ G.Adj x.val y.val ∧
          ((ρ x = ρ y ∧ c x.val ≠ c y.val) ∨ (H.Adj (ρ x) (ρ y) ∧ c x.val = c y.val))
        symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.elim
          (fun ⟨hρ, hc⟩ ↦ Or.inl ⟨hρ.symm, hc.symm⟩)
          fun ⟨hH, hc⟩ ↦ Or.inr ⟨hH.symm, hc.symm⟩⟩⟩
        loopless := ⟨fun x ⟨hadj, _⟩ ↦ G.loopless.irrefl x.val hadj⟩ }
    let cut : U → Bool := fun x ↦ c x.val
    refine ⟨U, G', cut, s, fun _ _ h ↦ h.1, isConnectedSetoid_iff _ _ |>.mpr fun v ↦ ?_,
      fun _ _ ⟨_, h⟩ hne ↦ h.elim (fun ⟨hρ, _⟩ ↦ False.elim (hne hρ)) fun ⟨_, hc⟩ ↦ hc,
      fun _ _ hsr ⟨_, h⟩ ↦ h.elim (fun ⟨_, hc⟩ ↦ hc)
        fun ⟨hH, _⟩ ↦ False.elim (H.loopless.irrefl _ (hsr ▸ hH)), ?_⟩
    · let u := ρ v
      have hmem_of : ∀ {z : U}, s.r z v → z.val ∈ B u := fun {z} hz ↦ by
        have hzu : ρ z = u := hz
        exact hzu ▸ hρ_mem z
      let e : {x : U | s.r x v} ≃ B u :=
        { toFun := fun z ↦ ⟨z.val.val, hmem_of z.property⟩
          invFun := fun y ↦ ⟨⟨y.val, mem_minorModelSupp_iff.mpr ⟨u, y.property⟩⟩,
            hρ_eq (x := ⟨y.val, mem_minorModelSupp_iff.mpr ⟨u, y.property⟩⟩) y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let φ : ((G'.cutSubgraph cut).induce {x : U | s.r x v}) ≃g
          ((G.cutSubgraph c).induce (B u)) :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b
            change (G.Adj a.val.val b.val.val ∧ c a.val.val ≠ c b.val.val) ↔
              (G.Adj a.val.val b.val.val ∧
                ((ρ a.val = ρ b.val ∧ c a.val.val ≠ c b.val.val) ∨
                  (H.Adj (ρ a.val) (ρ b.val) ∧ c a.val.val = c b.val.val))) ∧
              c a.val.val ≠ c b.val.val
            have hab : ρ a.val = ρ b.val := a.property.trans b.property.symm
            exact ⟨fun ⟨hadj, hc⟩ ↦ ⟨⟨hadj, Or.inl ⟨hab, hc⟩⟩, hc⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩ }
      exact φ.symm.connected_iff.mp (hB.cut_connected u)
    · let rep : W → U := fun u ↦
        ⟨(hB.nonempty u).some, mem_minorModelSupp_iff.mpr ⟨u, (hB.nonempty u).some_mem⟩⟩
      have hρ_rep : ∀ u : W, ρ (rep u) = u := fun u ↦ hρ_eq (hB.nonempty u).some_mem
      let β : W ≃ Quotient s :=
        { toFun := fun u ↦ Quotient.mk s (rep u)
          invFun := Quotient.lift ρ fun _ _ h ↦ h
          left_inv := hρ_rep
          right_inv := fun q ↦ by
            obtain ⟨x, rfl⟩ := Quotient.exists_rep q
            exact Quotient.sound (hρ_rep (ρ x)) }
      refine ⟨{ toEquiv := β, map_rel_iff' := ?_ }⟩
      intro u₁ u₂
      rw [quotientGraph_adj_iff]
      constructor
      · rintro ⟨hne, x, y, ⟨_, h⟩, hx, hy⟩
        have hxu : ρ x = u₁ := (congrArg (Quotient.lift ρ fun _ _ h ↦ h) hx).trans (hρ_rep u₁)
        have hyu : ρ y = u₂ := (congrArg (Quotient.lift ρ fun _ _ h ↦ h) hy).trans (hρ_rep u₂)
        rcases h with ⟨hρ, _⟩ | ⟨hH, _⟩
        · exact False.elim (hne (hx.symm.trans ((Quotient.sound hρ).trans hy)))
        · rwa [hxu, hyu] at hH
      · intro hadj
        obtain ⟨x₀, hx₀, y₀, hy₀, hxy, hc⟩ := hB.exists_adj_mono hadj
        let x : U := ⟨x₀, mem_minorModelSupp_iff.mpr ⟨u₁, hx₀⟩⟩
        let y : U := ⟨y₀, mem_minorModelSupp_iff.mpr ⟨u₂, hy₀⟩⟩
        have hρx : ρ x = u₁ := hρ_eq hx₀
        have hρy : ρ y = u₂ := hρ_eq hy₀
        refine ⟨β.injective.ne hadj.ne, x, y, ⟨hxy, Or.inr ⟨?_, hc⟩⟩,
          Quotient.sound (hρx.trans (hρ_rep u₁).symm),
          Quotient.sound (hρy.trans (hρ_rep u₂).symm)⟩
        rwa [hρx, hρy]
  · rintro ⟨U, G', cut, s, hG', hs_conn, h_inter, _, ⟨iso⟩⟩
    refine iso.isOddMinor_congr_left.mpr ?_
    let B₀ : Quotient s → Set V := fun q ↦ Subtype.val '' (Quotient.mk s ⁻¹' {q})
    let c : V → Bool := fun v ↦ if hv : v ∈ U then cut ⟨v, hv⟩ else false
    have hc_val : ∀ x : U, c x.val = cut x := fun x ↦ by simp [c]
    refine ⟨B₀, c, fun q ↦ ?_, fun q ↦ ?_, fun q₁ q₂ hne ↦ ?_, fun q₁ q₂ hadj ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      exact ⟨u.val, u, rfl, rfl⟩
    · obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      let f : ((G'.cutSubgraph cut).induce {x : U | s.r x v}) →g
          ((G.cutSubgraph c).induce (B₀ (Quotient.mk s v))) :=
        { toFun := fun z ↦ ⟨z.val.val, z.val, Quotient.sound z.property, rfl⟩
          map_rel' := fun {a b} hadj ↦ ⟨hG' _ _ hadj.1, by simpa [hc_val] using hadj.2⟩ }
      refine connected_of_surjective_hom (hs_conn v) f ?_
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, Quotient.eq.mp hx⟩, rfl⟩
    · dsimp only
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, h₁, rfl⟩ ⟨u₂, h₂, hu⟩
      have heq : u₂ = u₁ := Subtype.ext hu
      exact hne (h₁.symm.trans (heq ▸ h₂))
    · obtain ⟨hne, u₁, u₂, hu, h₁, h₂⟩ := quotientGraph_adj_iff.mp hadj
      have hnsr : ¬ s.r u₁ u₂ := fun hsr ↦ hne (h₁.symm.trans ((Quotient.sound hsr).trans h₂))
      refine ⟨u₁.val, ⟨u₁, h₁, rfl⟩, u₂.val, ⟨u₂, h₂, rfl⟩, hG' u₁ u₂ hu, ?_⟩
      rw [hc_val, hc_val]
      exact h_inter u₁ u₂ hu hnsr

end EdgeCutContraction

section OddCliqueExpansion

variable {V : Type*}

/-- An *odd $K_k$-expansion* in $G$ consists of $k$ pairwise-disjoint nonempty subsets
$T_0, \dots, T_{k-1} \subseteq V$, a tree structure $T^{\mathrm{graph}}_i$ on each $T_i$ whose
edges are edges of $G$, and a vertex $2$-coloring $c \colon V \to \{0, 1\}$ that is proper on each
tree $T^{\mathrm{graph}}_i$ and witnesses every pair $i \neq j$ with a monochromatic edge of $G$
between $T_i$ and $T_j$. -/
def IsOddCliqueExpansion (G : SimpleGraph V) (k : ℕ) (T : Fin k → Set V)
    (T_graph : ∀ i, SimpleGraph (T i)) (c : V → Bool) : Prop :=
  (∀ i, (T i).Nonempty) ∧
    (∀ i, (T_graph i).IsTree) ∧
    (∀ i (u v : T i), (T_graph i).Adj u v → G.Adj u.val v.val) ∧
    Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
    (∀ i (u v : T i), (T_graph i).Adj u v → c u.val ≠ c v.val) ∧
    (∀ ⦃i j : Fin k⦄, i ≠ j → ∃ x ∈ T i, ∃ y ∈ T j, G.Adj x y ∧ c x = c y)

/-- Definitional expansion of `SimpleGraph.IsOddCliqueExpansion`. -/
lemma isOddCliqueExpansion_def (G : SimpleGraph V) (k : ℕ) (T : Fin k → Set V)
    (T_graph : ∀ i, SimpleGraph (T i)) (c : V → Bool) :
    IsOddCliqueExpansion G k T T_graph c =
      ((∀ i, (T i).Nonempty) ∧
        (∀ i, (T_graph i).IsTree) ∧
        (∀ i (u v : T i), (T_graph i).Adj u v → G.Adj u.val v.val) ∧
        Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
        (∀ i (u v : T i), (T_graph i).Adj u v → c u.val ≠ c v.val) ∧
        (∀ ⦃i j : Fin k⦄, i ≠ j → ∃ x ∈ T i, ∃ y ∈ T j, G.Adj x y ∧ c x = c y)) := rfl

/-- Unfolding characterization of `SimpleGraph.IsOddCliqueExpansion`. -/
@[grind =]
lemma isOddCliqueExpansion_iff (G : SimpleGraph V) (k : ℕ) (T : Fin k → Set V)
    (T_graph : ∀ i, SimpleGraph (T i)) (c : V → Bool) :
    IsOddCliqueExpansion G k T T_graph c ↔
      (∀ i, (T i).Nonempty) ∧
        (∀ i, (T_graph i).IsTree) ∧
        (∀ i (u v : T i), (T_graph i).Adj u v → G.Adj u.val v.val) ∧
        Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
        (∀ i (u v : T i), (T_graph i).Adj u v → c u.val ≠ c v.val) ∧
        (∀ ⦃i j : Fin k⦄, i ≠ j → ∃ x ∈ T i, ∃ y ∈ T j, G.Adj x y ∧ c x = c y) := Iff.rfl

/-- Sufficient criterion for an odd $K_k$-expansion when `c` is proper on every induced subgraph
`G[T i]`. -/
theorem IsOddCliqueExpansion.of_proper_on_branch {G : SimpleGraph V} {k : ℕ} {T : Fin k → Set V}
    {T_graph : ∀ i, SimpleGraph (T i)} {c : V → Bool}
    (hne : ∀ i, (T i).Nonempty)
    (htree : ∀ i, (T_graph i).IsTree)
    (hsub : ∀ i (u v : T i), (T_graph i).Adj u v → G.Adj u.val v.val)
    (hdisj : Pairwise (fun i j ↦ Disjoint (T i) (T j)))
    (hprop : ∀ i, ∀ ⦃x y : V⦄, x ∈ T i → y ∈ T i → G.Adj x y → c x ≠ c y)
    (hmono : ∀ ⦃i j : Fin k⦄, i ≠ j → ∃ x ∈ T i, ∃ y ∈ T j, G.Adj x y ∧ c x = c y) :
    IsOddCliqueExpansion G k T T_graph c :=
  ⟨hne, htree, hsub, hdisj, fun i u v hadj ↦ hprop i u.property v.property (hsub i u v hadj), hmono⟩

/-- Characterization of odd $K_k$-minors via spanning-tree odd clique expansions. -/
theorem hasOddCliqueMinor_iff_exists_isOddCliqueExpansion (G : SimpleGraph V) (k : ℕ) :
    G.HasOddCliqueMinor k ↔
      ∃ (T : Fin k → Set V) (T_graph : ∀ i, SimpleGraph (T i)) (c : V → Bool),
        IsOddCliqueExpansion G k T T_graph c := by
  constructor
  · rintro ⟨B, c, hB⟩
    have htree : ∀ i : Fin k, ∃ T₀ ≤ (G.cutSubgraph c).induce (B i), T₀.IsTree :=
      fun i ↦ (hB.cut_connected i).exists_isTree_le
    refine ⟨B, fun i ↦ (htree i).choose, c, hB.nonempty, fun i ↦ (htree i).choose_spec.2,
      fun i u v hadj ↦ ((htree i).choose_spec.1 hadj).1, fun _ _ hij ↦ hB.disjoint hij,
      fun i u v hadj ↦ ((htree i).choose_spec.1 hadj).2,
      fun _ _ hij ↦ hB.exists_adj_mono hij⟩
  · rintro ⟨T, T_graph, c, hne, htree, hsub, hdisj, hproper, hmono⟩
    refine ⟨T, c, hne, fun i ↦ ?_, hdisj, fun _ _ hij ↦ hmono hij⟩
    let f : T_graph i →g (G.cutSubgraph c).induce (T i) :=
      { toFun := id
        map_rel' := fun hadj ↦ ⟨hsub i _ _ hadj, hproper i _ _ hadj⟩ }
    exact connected_of_surjective_hom (htree i).connected f Function.surjective_id

end OddCliqueExpansion

section BipartiteAndSmallOrders

variable {V : Type*}

private lemma parity_eq_iff_of_walk {G : SimpleGraph V} {S : Set V}
    {f g : V → Fin 2} {c : V → Bool}
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → f x ≠ f y)
    (hg : ∀ x : V, g x = if c x then 1 else 0)
    {u v : S} (p : ((G.cutSubgraph c).induce S).Walk u v) :
    (f u.val = g u.val) ↔ (f v.val = g v.val) := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b _ hadj _ ih =>
    have hfa : (f a.val).val ≠ (f b.val).val := Fin.val_ne_of_ne (hf hadj.1)
    have hc : c a.val ≠ c b.val := hadj.2
    have hga : (g a.val).val ≠ (g b.val).val := by
      rw [hg a.val, hg b.val]
      cases hca : c a.val <;> cases hcb : c b.val <;> simp_all
    have h1 := (f a.val).isLt; have h2 := (g a.val).isLt; have h3 := (f b.val).isLt; have h4 :=
        (g b.val).isLt
    have step : (f a.val = g a.val) ↔ (f b.val = g b.val) := by
      simp only [Fin.ext_iff]
      omega
    exact step.trans ih

/-- Every bipartite graph excludes $K_3$ as an odd minor. -/
theorem IsBipartite.not_hasOddCliqueMinor_three {G : SimpleGraph V} (hG : G.IsBipartite) :
    ¬ G.HasOddCliqueMinor 3 := by
  rintro ⟨B, c, hB⟩
  obtain ⟨f⟩ := hG
  let g : V → Fin 2 := fun v ↦ if c v then 1 else 0
  have hinv : ∀ (i : Fin 3) {x y : V}, x ∈ B i → y ∈ B i → ((f x = g x) ↔ (f y = g y)) := by
    intro i x y hx hy
    obtain ⟨p⟩ := (hB.cut_connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact parity_eq_iff_of_walk (fun _ _ h ↦ f.valid h) (fun _ ↦ rfl) p
  let P : Fin 3 → Prop := fun i ↦ ∃ x ∈ B i, f x = g x
  have hpair : ∃ i j : Fin 3, i ≠ j ∧ (P i ↔ P j) := by
    by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2
    · exact ⟨0, 1, by decide, iff_of_true h0 h1⟩
    · exact ⟨0, 1, by decide, iff_of_true h0 h1⟩
    · exact ⟨0, 2, by decide, iff_of_true h0 h2⟩
    · exact ⟨1, 2, by decide, iff_of_false h1 h2⟩
    · exact ⟨1, 2, by decide, iff_of_true h1 h2⟩
    · exact ⟨0, 2, by decide, iff_of_false h0 h2⟩
    · exact ⟨0, 1, by decide, iff_of_false h0 h1⟩
    · exact ⟨0, 1, by decide, iff_of_false h0 h1⟩
  obtain ⟨i, j, hij, hP⟩ := hpair
  obtain ⟨x, hx, y, hy, hadj, hc⟩ := hB.exists_adj_mono hij
  have hfg : (f x = g x) ↔ (f y = g y) := by
    constructor
    · intro hfx
      obtain ⟨y₀, hy₀, hfy₀⟩ := hP.mp ⟨x, hx, hfx⟩
      exact (hinv j hy₀ hy).mp hfy₀
    · intro hfy
      obtain ⟨x₀, hx₀, hfx₀⟩ := hP.mpr ⟨y, hy, hfy⟩
      exact (hinv i hx₀ hx).mp hfx₀
  have hgx : g x = g y := by simp [g, hc]
  have hfxy : (f x).val ≠ (f y).val := Fin.val_ne_of_ne (f.valid hadj)
  have h1 := (f x).isLt; have h2 := (f y).isLt; have h3 := (g y).isLt
  rw [hgx, Fin.ext_iff, Fin.ext_iff] at hfg
  omega

/-- Every bipartite graph excludes $K_k$ as an odd minor for every $k \ge 3$. -/
theorem IsBipartite.not_hasOddCliqueMinor {G : SimpleGraph V} (hG : G.IsBipartite) {k : ℕ}
    (hk : 3 ≤ k) : ¬ G.HasOddCliqueMinor k :=
  fun h ↦ hG.not_hasOddCliqueMinor_three (h.mono hk)

/-- Every complete bipartite graph excludes $K_3$ as an odd minor. -/
theorem not_hasOddCliqueMinor_three_completeBipartiteGraph (V₁ V₂ : Type*) :
    ¬ (completeBipartiteGraph V₁ V₂).HasOddCliqueMinor 3 :=
  (IsBipartite.completeBipartiteGraph V₁ V₂).not_hasOddCliqueMinor_three

/-- Positive witness: the complete graph $K_3$ contains an odd $K_3$-minor. -/
theorem hasOddCliqueMinor_three_completeGraph_fin3 :
    (completeGraph (Fin 3)).HasOddCliqueMinor 3 :=
  IsOddMinor.refl _

/-- Separating witness: on the $4$-vertex graph consisting of a triangle $\{0, 1, 2\}$ with leaf
`3` attached at `2`, the branch sets `{0, 1, 2}` and `{3}` with coloring `false, true, false,
false` form an odd $K_2$-minor model even though the induced subgraph on `{0, 1, 2}` is not
bipartite (its spanning path `0 - 1 - 2` is properly $2$-colored). -/
theorem exists_isOddMinorModel_non_bipartite_induce :
    ∃ (G : SimpleGraph (Fin 4)) (B : Fin 2 → Set (Fin 4)) (c : Fin 4 → Bool),
      IsOddMinorModel (completeGraph (Fin 2)) G B c ∧ ¬ (G.induce (B 0)).IsBipartite := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ a ≠ b ∧ (a.val < 3 ∧ b.val < 3 ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let B : Fin 2 → Set (Fin 4) := fun i ↦ if i = 0 then {0, 1, 2} else {3}
  let c : Fin 4 → Bool := fun v ↦ decide (v = 1)
  refine ⟨G, B, c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [B]
  · intro i; fin_cases i
    · have h01 : ((G.cutSubgraph c).induce (B 0)).Adj ⟨0, by simp [B]⟩ ⟨1, by simp [B]⟩ := by
        refine ⟨⟨by decide, Or.inl (by decide)⟩, by decide⟩
      have h12 : ((G.cutSubgraph c).induce (B 0)).Adj ⟨1, by simp [B]⟩ ⟨2, by simp [B]⟩ := by
        refine ⟨⟨by decide, Or.inl (by decide)⟩, by decide⟩
      rw [connected_iff]
      refine ⟨fun a b ↦ ?_, ⟨⟨1, by simp [B]⟩⟩⟩
      have hreach1 : ∀ x : B 0,
          ((G.cutSubgraph c).induce (B 0)).Reachable ⟨1, by simp [B]⟩ x := by
        rintro ⟨x, hx⟩
        simp only [B, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact h01.symm.reachable
        · exact .refl _
        · exact h12.reachable
      exact (hreach1 a).symm.trans (hreach1 b)
    · rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨3, by simp [B]⟩⟩⟩
      simp only [B, Fin.ext_iff, Fin.val_zero, one_ne_zero, ↓reduceIte,
        Set.mem_singleton_iff] at ha hb
      have heq : a = b := Fin.ext (ha.trans hb.symm)
      subst heq
      rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨2, by simp [B], 3, by simp [B], ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, rfl⟩
    · exact ⟨3, by simp [B], 2, by simp [B], ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩
    · exact absurd rfl hij
  · rintro ⟨col⟩
    have h01 : col ⟨0, by simp [B]⟩ ≠ col ⟨1, by simp [B]⟩ :=
      col.valid ⟨by decide, Or.inl (by decide)⟩
    have h12 : col ⟨1, by simp [B]⟩ ≠ col ⟨2, by simp [B]⟩ :=
      col.valid ⟨by decide, Or.inl (by decide)⟩
    have h02 : col ⟨0, by simp [B]⟩ ≠ col ⟨2, by simp [B]⟩ :=
      col.valid ⟨by decide, Or.inl (by decide)⟩
    omega

/-- Every simple graph has an odd $K_0$-minor. -/
theorem hasOddCliqueMinor_zero (G : SimpleGraph V) : G.HasOddCliqueMinor 0 :=
  ⟨Fin.elim0, fun _ ↦ true, fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u,
    fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u⟩

/-- A simple graph has an odd $K_1$-minor if and only if its vertex type is nonempty. -/
theorem hasOddCliqueMinor_one_iff (G : SimpleGraph V) : G.HasOddCliqueMinor 1 ↔ Nonempty V := by
  constructor
  · rintro ⟨B, _, hB⟩
    exact ⟨(hB.nonempty 0).some⟩
  · rintro ⟨v⟩
    refine IsOddMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ v)
      (fun a b _ ↦ Subsingleton.elim a b) fun a b hadj ↦ ?_
    exact False.elim ((completeGraph (Fin 1)).loopless.irrefl a (Subsingleton.elim a b ▸ hadj))

/-- A simple graph has an odd $K_2$-minor if and only if it contains at least one edge. -/
theorem hasOddCliqueMinor_two_iff (G : SimpleGraph V) :
    G.HasOddCliqueMinor 2 ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · rintro ⟨B, c, hB⟩
    obtain ⟨x, _, y, _, hadj, _⟩ :=
      hB.exists_adj_mono (by decide : (completeGraph (Fin 2)).Adj 0 1)
    exact ⟨x, y, hadj⟩
  · rintro ⟨u, v, hadj⟩
    let f : Fin 2 → V := fun i ↦ if i = 0 then u else v
    have hf : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, hadj.ne, hadj.ne']
    refine IsOddMinor.of_injective_of_adj hf fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · exact hadj
    · exact hadj.symm
    · exact False.elim (hab rfl)

/-- A simple graph has an odd $K_2$-minor if and only if it is not the empty graph `⊥`. -/
theorem hasOddCliqueMinor_two_iff_ne_bot (G : SimpleGraph V) :
    G.HasOddCliqueMinor 2 ↔ G ≠ ⊥ := by
  simp only [hasOddCliqueMinor_two_iff, ne_eq, SimpleGraph.ext_iff, funext_iff, bot_adj]
  push Not
  simp

end BipartiteAndSmallOrders

end SimpleGraph

