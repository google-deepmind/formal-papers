module

public import PaperLib.Combinatorics.EdgeColoring.GallaiColoring
public import PaperLib.Combinatorics.ExtremalGraphTheory.RainbowSubgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card

/-!
# Rainbow Subgraph Bridges, Gallai Partitions, and Strong Gallai Decomposition

This module bridges `SimpleGraph.HasRainbowCopy` / `SimpleGraph.RainbowFree` with
`SimpleGraph.EdgeLabeling.labelGraph` and upstream `SimpleGraph.TopEdgeLabeling.IsGallaiColoring`,
develops `Finpartition`-valued Gallai partitions (`SimpleGraph.TopEdgeLabeling.GallaiPartition`) and
inter-part edge counts, proves the weighted connected-graph edge-sum lower bound, derives
`SimpleGraph.TopEdgeLabeling.exists_gallaiPartition` from upstream
`SimpleGraph.TopEdgeLabeling.IsGallaiColoring.exists_isGallaiPartition`, and proves the
Feffer–Fu–Yan strong Gallai decomposition theorem
(`SimpleGraph.TopEdgeLabeling.exists_strongGallaiPartition`).

## Main declarations

- `SimpleGraph.hasRainbowCopy_labelGraph_iff`, `SimpleGraph.rainbowFree_labelGraph_iff`:
  equivalence between rainbow copies in `c.labelGraph` and injective color pullbacks along
  `SimpleGraph.Copy H G`.
- `SimpleGraph.TopEdgeLabeling.isGallaiColoring_iff_rainbowFree`: equivalence between
  `SimpleGraph.TopEdgeLabeling.IsGallaiColoring` and rainbow-`K_3`-freeness of `c.labelGraph`.
- `SimpleGraph.TopEdgeLabeling.GallaiPartition`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.nonempty_of_mem_parts`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.baseColors_nonempty`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.interEdges`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.interEdgesOfColor`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.mem_interEdgesOfColor`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.mem_interEdges_of_part_ne`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.card_interEdgesOfColor_le_filter`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.toSetPartition`,
  `SimpleGraph.TopEdgeLabeling.GallaiPartition.isGallaiPartition`:
  finite Gallai partitions, inter-part edge color counts, and correspondence with
  `SimpleGraph.TopEdgeLabeling.IsGallaiPartition`.
- `SimpleGraph.TopEdgeLabeling.weighted_connected_edge_sum_ge`,
  `SimpleGraph.TopEdgeLabeling.twoPartFinpartition`,
  `SimpleGraph.TopEdgeLabeling.twoPartFinpartition_parts_card`,
  `SimpleGraph.TopEdgeLabeling.mem_twoPartFinpartition_parts`:
  weighted connected-graph edge-sum bound and two-part `Finpartition` helpers.
- `SimpleGraph.TopEdgeLabeling.exists_gallaiPartition`,
  `SimpleGraph.TopEdgeLabeling.exists_strongGallaiPartition`:
  Gallai's partition theorem (`Finpartition` form) and the Feffer–Fu–Yan strong Gallai
  decomposition theorem (`Fintype.card V - 1` inter-part edges per base color).
- `SimpleGraph.TopEdgeLabeling.exists_strongGallaiPartition_witness_fin_four`,
  `SimpleGraph.TopEdgeLabeling.weighted_connected_edge_sum_witness_fin_three`:
  concrete `[Nontrivial]` witnesses.

## References

* Zhuo Wu, Jun Yan, *Distribution of colours in rainbow H-free colourings*, arXiv:2309.05606
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Rainbow Subgraph Copies and Edge-Labeling Bridge -/

section RainbowCopyBridge

variable {W V α : Type*} {H : SimpleGraph W} {G : SimpleGraph V}

/-- An edge labeling `c : G.EdgeLabeling α` contains a rainbow copy of `H` (in the sense of
`SimpleGraph.HasRainbowCopy H c.labelGraph`) if and only if there exists a copy `f : H.Copy G`
whose pulled-back edge labeling `c.pullback f.toHom` is injective. -/
theorem hasRainbowCopy_labelGraph_iff {c : G.EdgeLabeling α} :
    HasRainbowCopy H c.labelGraph ↔
      ∃ f : H.Copy G, Function.Injective (c.pullback f.toHom) := by
  rw [hasRainbowCopy_iff]
  constructor
  · rintro ⟨f, col, hcol, hedge⟩
    have hadj : ∀ {x y : W}, H.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      have hmem := hedge ⟨s(x, y), hxy⟩
      rw [Sym2.map_mk, mem_edgeSet, EdgeLabeling.labelGraph_adj] at hmem
      exact hmem.1
    refine ⟨⟨⟨f, hadj⟩, f.injective⟩, fun e₁ e₂ heq ↦ hcol ?_⟩
    have h1 := hedge e₁
    have h2 := hedge e₂
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        rw [Sym2.map_mk, mem_edgeSet, EdgeLabeling.labelGraph_adj] at h1 h2
        exact h1.2.symm.trans (heq.trans h2.2)
  · rintro ⟨f, hinj⟩
    refine ⟨f.toEmbedding, c.pullback f.toHom, hinj, fun e ↦ ?_⟩
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, mem_edgeSet, EdgeLabeling.labelGraph_adj]
      exact ⟨f.toHom.map_adj he, rfl⟩

/-- An edge labeling `c : G.EdgeLabeling α` is rainbow-`H`-free (`RainbowFree H c.labelGraph`)
if and only if no copy `f : H.Copy G` receives pairwise distinct colors on `H.edgeSet`. -/
theorem rainbowFree_labelGraph_iff {c : G.EdgeLabeling α} :
    RainbowFree H c.labelGraph ↔
      ∀ f : H.Copy G, ¬ Function.Injective (c.pullback f.toHom) := by
  rw [rainbowFree_iff_not_hasRainbowCopy, hasRainbowCopy_labelGraph_iff]
  push Not
  rfl

end RainbowCopyBridge

namespace TopEdgeLabeling

section GallaiColoringBridge

private lemma finThree_edgeSet_eq (a b : Fin 3) (h : a ≠ b) :
    (⟨s(a, b), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = ⟨s(0, 1), by decide⟩ ∨
    (⟨s(a, b), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = ⟨s(1, 2), by decide⟩ ∨
    (⟨s(a, b), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = ⟨s(0, 2), by decide⟩ := by
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    first
    | exact (h rfl).elim
    | exact Or.inl rfl
    | exact Or.inl (Subtype.ext Sym2.eq_swap)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
    | exact Or.inr (Or.inr rfl)
    | exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))

/-- A complete-graph edge coloring `c : TopEdgeLabeling V α` is a Gallai coloring (in the sense
of `SimpleGraph.TopEdgeLabeling.IsGallaiColoring`) if and only if `c.labelGraph` is
rainbow-`K_3`-free (`SimpleGraph.RainbowFree (⊤ : SimpleGraph (Fin 3)) c.labelGraph`). -/
theorem isGallaiColoring_iff_rainbowFree {V α : Type*} {c : TopEdgeLabeling V α} :
    c.IsGallaiColoring ↔ RainbowFree (⊤ : SimpleGraph (Fin 3)) c.labelGraph := by
  rw [isGallaiColoring_iff_not_rainbow, rainbowFree_labelGraph_iff]
  constructor
  · intro h f hinj
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have h20 : f 2 ≠ f 0 := f.injective.ne (by decide)
    refine h h01 h12 h20 ⟨?_, ?_, ?_⟩
    · intro heq
      have hsub := hinj (a₁ := ⟨s(0, 1), by decide⟩) (a₂ := ⟨s(1, 2), by decide⟩) heq
      simp at hsub
    · intro heq
      have hsub := hinj (a₁ := ⟨s(1, 2), by decide⟩) (a₂ := ⟨s(2, 0), by decide⟩) heq
      simp at hsub
    · intro heq
      have hsub := hinj (a₁ := ⟨s(2, 0), by decide⟩) (a₂ := ⟨s(0, 1), by decide⟩) heq
      simp at hsub
  · intro h u v w huv hvw hwu ⟨h1, h2, h3⟩
    let fFun : Fin 3 → V := ![u, v, w]
    have hfInj : Function.Injective fFun := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, fFun,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij <;>
        first
        | rfl
        | exact (huv hij).elim
        | exact (huv hij.symm).elim
        | exact (hwu hij).elim
        | exact (hwu hij.symm).elim
        | exact (hvw hij).elim
        | exact (hvw hij.symm).elim
    let f : (⊤ : SimpleGraph (Fin 3)).Copy (⊤ : SimpleGraph V) :=
      ⟨⟨fFun, fun hab ↦ hfInj.ne hab⟩, hfInj⟩
    have hf01 : EdgeLabeling.pullback c f.toHom ⟨s(0, 1), by decide⟩ = c.get u v huv := rfl
    have hf12 : EdgeLabeling.pullback c f.toHom ⟨s(1, 2), by decide⟩ = c.get v w hvw := rfl
    have hf02 : EdgeLabeling.pullback c f.toHom ⟨s(0, 2), by decide⟩ = c.get w u hwu :=
      c.get_comm w u hwu.symm
    refine h f fun e₁ e₂ heq ↦ ?_
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        rcases finThree_edgeSet_eq a₁ b₁ he₁ with hA | hA | hA <;>
          rcases finThree_edgeSet_eq a₂ b₂ he₂ with hB | hB | hB <;>
          rw [hA, hB] at heq ⊢
        · exact (h1 (hf01.symm.trans (heq.trans hf12))).elim
        · exact (h3 (hf02.symm.trans (heq.symm.trans hf01))).elim
        · exact (h1 (hf01.symm.trans (heq.symm.trans hf12))).elim
        · exact (h2 (hf12.symm.trans (heq.trans hf02))).elim
        · exact (h3 (hf02.symm.trans (heq.trans hf01))).elim
        · exact (h2 (hf12.symm.trans (heq.symm.trans hf02))).elim

end GallaiColoringBridge

/-! ### 2. Finite Gallai Partitions and Inter-Part Edge Counts -/

section GallaiPartitionDef

variable {V α : Type*} [Fintype V] [DecidableEq V]

/-- A finite *Gallai partition* of a complete graph on `V` under an edge coloring
`c : TopEdgeLabeling V α` consists of a `Finpartition` of `Finset.univ` into at least `2`
nonempty parts together with a base color finset `baseColors` of size at most `2` such that all
edges between distinct parts share a single color in `baseColors`. -/
@[ext]
structure GallaiPartition (c : TopEdgeLabeling V α) where
  /-- The underlying partition of the vertex set into nonempty parts. -/
  partition : Finpartition (Finset.univ : Finset V)
  /-- The set of at most two base colors appearing between distinct parts. -/
  baseColors : Finset α
  /-- There are at least two parts in the partition. -/
  two_le_card_parts : 2 ≤ partition.parts.card
  /-- At most two base colors appear between distinct parts. -/
  card_baseColors_le_two : baseColors.card ≤ 2
  /-- All edges between any two distinct parts share a common color in `baseColors`. -/
  inter_part_monochromatic :
    ∀ A ∈ partition.parts, ∀ B ∈ partition.parts, A ≠ B →
      ∃ γ ∈ baseColors, ∀ u ∈ A, ∀ v ∈ B, ∀ h : u ≠ v, c.get u v h = γ

namespace GallaiPartition

variable {c : TopEdgeLabeling V α} (P : c.GallaiPartition)

/-- Every part of a `GallaiPartition` is nonempty. -/
theorem nonempty_of_mem_parts {A : Finset V} (hA : A ∈ P.partition.parts) : A.Nonempty :=
  P.partition.nonempty_of_mem_parts hA

/-- Since `P` has at least two parts, `P.baseColors` is nonempty. -/
theorem baseColors_nonempty : P.baseColors.Nonempty := by
  obtain ⟨A, hA, B, hB, hAB⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) P.two_le_card_parts)
  obtain ⟨γ, hγ, _⟩ := P.inter_part_monochromatic A hA B hB hAB
  exact ⟨γ, hγ⟩

/-- The finset of all edges of `⊤ : SimpleGraph V` whose endpoints lie in distinct parts of `P`. -/
def interEdges : Finset (⊤ : SimpleGraph V).edgeSet :=
  Finset.univ.filter fun e ↦
    ∃ u v : V, s(u, v) = e.val ∧ P.partition.part u ≠ P.partition.part v

/-- Definitional expansion of `GallaiPartition.interEdges`. -/
theorem interEdges_def :
    P.interEdges =
      Finset.univ.filter fun e ↦
        ∃ u v : V, s(u, v) = e.val ∧ P.partition.part u ≠ P.partition.part v := by
  rfl

/-- The finset of inter-part edges of `P` that receive color `γ`. -/
def interEdgesOfColor [DecidableEq α] (γ : α) :
    Finset (⊤ : SimpleGraph V).edgeSet :=
  P.interEdges.filter fun e ↦ @id α (c e) = γ

/-- Definitional expansion of `GallaiPartition.interEdgesOfColor`. -/
theorem interEdgesOfColor_def [DecidableEq α] (γ : α) :
    P.interEdgesOfColor γ = P.interEdges.filter fun e ↦ @id α (c e) = γ := by
  rfl

/-- Membership characterization for `GallaiPartition.interEdgesOfColor`. -/
@[simp, grind =]
theorem mem_interEdgesOfColor [DecidableEq α] {γ : α}
    {e : (⊤ : SimpleGraph V).edgeSet} :
    e ∈ P.interEdgesOfColor γ ↔ e ∈ P.interEdges ∧ c e = γ :=
  Finset.mem_filter

/-- An edge joining vertices in distinct parts of `P` belongs to `P.interEdges`. -/
theorem mem_interEdges_of_part_ne {u v : V} (huv : P.partition.part u ≠ P.partition.part v) :
    (⟨s(u, v), fun heq ↦ huv (congrArg P.partition.part heq)⟩ :
      (⊤ : SimpleGraph V).edgeSet) ∈ P.interEdges := by
  simp only [interEdges_def, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨u, v, rfl, huv⟩

/-- Pulling back a `GallaiPartition` along an injection `f : V ↪ W` injects `P.interEdgesOfColor γ`
into the `γ`-colored edges of `⊤ : SimpleGraph W`. -/
theorem card_interEdgesOfColor_le_filter {W : Type*} [Fintype W] [DecidableEq W] [DecidableEq α]
    {c' : TopEdgeLabeling W α} (f : V ↪ W) (P' : (c'.pullback f).GallaiPartition) (γ : α) :
    (P'.interEdgesOfColor γ).card ≤
      (Finset.univ.filter fun e : (⊤ : SimpleGraph W).edgeSet ↦ @id α (c' e) = γ).card := by
  let emb : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph W) := ⟨f, by simp⟩
  refine Finset.card_le_card_of_injOn emb.mapEdgeSet ?_ ?_
  · intro e he
    rw [Finset.mem_coe, mem_interEdgesOfColor] at he
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, he.2⟩
  · intro e₁ _ e₂ _ heq
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    have heq' : Sym2.map f e₁ = Sym2.map f e₂ := congrArg Subtype.val heq
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s(f a₁, f b₁) = s(f a₂, f b₂) at heq'
        rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain rfl := f.injective h1
          obtain rfl := f.injective h2
          rfl
        · obtain rfl := f.injective h1
          obtain rfl := f.injective h2
          exact Subtype.ext Sym2.eq_swap

/-- The underlying `Set (Set V)` partition induced by a `GallaiPartition`. -/
def toSetPartition : Set (Set V) :=
  ((↑) : Finset V → Set V) '' (P.partition.parts : Set (Finset V))

/-- Definitional expansion of `GallaiPartition.toSetPartition`. -/
theorem toSetPartition_def :
    P.toSetPartition = ((↑) : Finset V → Set V) '' (P.partition.parts : Set (Finset V)) := by
  rfl

/-- Every `GallaiPartition` induces a `SimpleGraph.TopEdgeLabeling.IsGallaiPartition` on `V`. -/
theorem isGallaiPartition : c.IsGallaiPartition P.toSetPartition := by
  classical
  refine isGallaiPartition_iff.mpr ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨A, hA, hA_empty⟩
    have hA_eq : A = ∅ := Finset.coe_eq_empty.mp hA_empty
    exact P.partition.ne_empty hA hA_eq
  · intro v
    refine ⟨(P.partition.part v : Set V),
      ⟨⟨P.partition.part v, P.partition.part_mem.mpr (Finset.mem_univ v), rfl⟩,
        P.partition.mem_part (Finset.mem_univ v)⟩, ?_⟩
    rintro S ⟨⟨B, hB, rfl⟩, hvB⟩
    exact congrArg ((↑) : Finset V → Set V) (P.partition.part_eq_of_mem hB hvB).symm
  · obtain ⟨A, hA, B, hB, hAB⟩ :=
      Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) P.two_le_card_parts)
    exact ⟨(A : Set V), ⟨A, hA, rfl⟩, (B : Set V), ⟨B, hB, rfl⟩,
      fun heq ↦ hAB (Finset.coe_injective heq)⟩
  · rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ hAB u u' v v' hu hu' hv hv' huv huv'
    obtain ⟨γ, _, hcol⟩ :=
      P.inter_part_monochromatic A hA B hB (fun heq ↦ hAB (congrArg _ heq))
    exact (hcol u hu v hv huv).trans (hcol u' hu' v' hv' huv').symm
  · obtain ⟨c₁, hc₁⟩ := P.baseColors_nonempty
    rcases Finset.eq_empty_or_nonempty (P.baseColors.erase c₁) with hemp | ⟨c₂, hc₂⟩
    · refine ⟨c₁, c₁, ?_⟩
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ hAB u v hu hv huv
      obtain ⟨γ, hγ, hcol⟩ :=
        P.inter_part_monochromatic A hA B hB (fun heq ↦ hAB (congrArg _ heq))
      have hγ_eq : γ = c₁ := by
        by_contra hne
        have hmem : γ ∈ P.baseColors.erase c₁ := Finset.mem_erase.mpr ⟨hne, hγ⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      exact Or.inl ((hcol u hu v hv huv).trans hγ_eq)
    · refine ⟨c₁, c₂, ?_⟩
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ hAB u v hu hv huv
      obtain ⟨γ, hγ, hcol⟩ :=
        P.inter_part_monochromatic A hA B hB (fun heq ↦ hAB (congrArg _ heq))
      have herase : (P.baseColors.erase c₁).card ≤ 1 := by
        have h1 := Finset.card_erase_add_one hc₁
        have h2 := P.card_baseColors_le_two
        omega
      by_cases hγ1 : γ = c₁
      · exact Or.inl ((hcol u hu v hv huv).trans hγ1)
      · have hγ2 : γ = c₂ :=
          Finset.card_le_one.mp herase γ (Finset.mem_erase.mpr ⟨hγ1, hγ⟩) c₂ hc₂
        exact Or.inr ((hcol u hu v hv huv).trans hγ2)

end GallaiPartition

end GallaiPartitionDef

/-! ### 3. Weighted Connected-Graph Edge-Sum Lower Bound -/

section WeightedConnectedGraph

/-- In any connected simple graph `G` on a finite vertex type `U` of size at least `2` with
positive vertex weights `w u ≥ 1`, the sum of edge-endpoint weight products `w u * w v` over
`G.edgeFinset` is at least `(∑ u, w u) - 1`. -/
theorem weighted_connected_edge_sum_ge {U : Type*} [Fintype U]
    (G : SimpleGraph U) [Fintype G.edgeSet] (hG : G.Connected)
    (w : U → ℕ) (hw : ∀ u : U, 1 ≤ w u) (hU : 2 ≤ Fintype.card U) :
    (∑ u : U, w u) - 1 ≤
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w u * w v, fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := hne
  have hparent : ∀ u : U, u ≠ r → ∃ p : U, G.Adj p u ∧ G.dist r p + 1 = G.dist r u := by
    intro u hur
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist r u
    have hrev_len : q.reverse.length = q.length := Walk.length_reverse q
    cases hrev : q.reverse with
    | nil => exact (hur rfl).elim
    | @cons _ p _ hadj q' =>
      have hadj' : G.Adj u p := hadj
      refine ⟨p, hadj'.symm, ?_⟩
      rw [hrev, Walk.length_cons] at hrev_len
      have hlen : q'.length + 1 = G.dist r u := hrev_len.trans hq
      have hle1 : G.dist r p ≤ q'.length := by
        rw [dist_comm]
        exact dist_le q'
      have hle2 : G.dist r u ≤ G.dist r p + 1 := by
        have htri : G.dist r u ≤ G.dist r p + G.dist p u := hG.dist_triangle
        have hadj_dist : G.dist p u = 1 := dist_eq_one_iff_adj.mpr hadj'.symm
        omega
      omega
  choose p hp_adj hp_dist using hparent
  let f : {u : U // u ≠ r} → Sym2 U := fun u ↦ s(p u.val u.property, u.val)
  have hf_mem : ∀ u : {u : U // u ≠ r}, f u ∈ G.edgeFinset := fun u ↦
    G.mem_edgeFinset.mpr (hp_adj u.val u.property)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hu⟩ | ⟨hp1, hp2⟩
    · exact Subtype.ext hu
    · have hd1 := hp_dist u₁.val u₁.property
      have hd2 := hp_dist u₂.val u₂.property
      have hp1' : p u₁.val u₁.property = u₂.val := hp1
      have hp2' : u₁.val = p u₂.val u₂.property := hp2
      have h1 : G.dist r u₂.val + 1 = G.dist r u₁.val := hp1' ▸ hd1
      have h2 : G.dist r u₁.val + 1 = G.dist r u₂.val := hp2' ▸ hd2
      omega
  have hsub : Finset.univ.image f ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    exact hf_mem u
  let g : Sym2 U → ℕ := Sym2.lift ⟨fun u v ↦ w u * w v, fun _ _ ↦ mul_comm _ _⟩
  have hsum_le : ∑ u : {u : U // u ≠ r}, g (f u) ≤ ∑ e ∈ G.edgeFinset, g e := by
    calc ∑ u : {u : U // u ≠ r}, g (f u)
        = ∑ e ∈ Finset.univ.image f, g e :=
          (Finset.sum_image fun u₁ _ u₂ _ h ↦ hf_inj h).symm
      _ ≤ ∑ e ∈ G.edgeFinset, g e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have hex_u0 : ∃ u₀ : U, u₀ ≠ r ∧ G.Adj r u₀ := by
    obtain ⟨u₁, hu₁⟩ := Fintype.exists_ne_of_one_lt_card hU r
    obtain ⟨q⟩ := hG r u₁
    cases q with
    | nil => exact (hu₁ rfl).elim
    | @cons _ u₀ _ hadj _ =>
      have hadj' : G.Adj r u₀ := hadj
      exact ⟨u₀, hadj'.ne', hadj'⟩
  obtain ⟨u₀, hu₀_ne, hu₀_adj⟩ := hex_u0
  have hpu₀ : p u₀ hu₀_ne = r := by
    have hd1 : G.dist r u₀ = 1 := dist_eq_one_iff_adj.mpr hu₀_adj
    have hd0 : G.dist r (p u₀ hu₀_ne) = 0 := by have := hp_dist u₀ hu₀_ne; omega
    rw [dist_comm] at hd0
    exact hG.dist_eq_zero_iff.mp hd0
  let u₀Sub : {u : U // u ≠ r} := ⟨u₀, hu₀_ne⟩
  have hu₀_term : w r + w u₀ - 1 ≤ g (f u₀Sub) := by
    have h1 : g (f u₀Sub) = w r * w u₀ := by simp [g, f, u₀Sub, hpu₀]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (hw r)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (hw u₀)
    have hmul : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
    have hle : a + b + 1 ≤ (a + 1) * (b + 1) := by omega
    rw [h1, ha, hb]
    omega
  have hother_term : ∀ u : {u : U // u ≠ r}, u ≠ u₀Sub → w u.val ≤ g (f u) := by
    intro u _
    have h1 : g (f u) = w (p u.val u.property) * w u.val := by simp [g, f]
    rw [h1]
    exact Nat.le_mul_of_pos_left _ (hw _)
  have hsplit_sum :
      ∑ u : {u : U // u ≠ r}, w u.val =
        w u₀ + ∑ u ∈ Finset.univ.erase u₀Sub, w u.val := by
    rw [← Finset.add_sum_erase Finset.univ (fun u : {u : U // u ≠ r} ↦ w u.val)
      (Finset.mem_univ u₀Sub)]
  have hsplit_g :
      ∑ u : {u : U // u ≠ r}, g (f u) =
        g (f u₀Sub) + ∑ u ∈ Finset.univ.erase u₀Sub, g (f u) := by
    rw [← Finset.add_sum_erase Finset.univ (fun u : {u : U // u ≠ r} ↦ g (f u))
      (Finset.mem_univ u₀Sub)]
  have hsplit_U : ∑ u : U, w u = w r + ∑ u : {u : U // u ≠ r}, w u.val := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ r)]
    congr 1
    refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
      (fun u _ ↦ ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hrest_le :
      ∑ u ∈ Finset.univ.erase u₀Sub, w u.val ≤
        ∑ u ∈ Finset.univ.erase u₀Sub, g (f u) :=
    Finset.sum_le_sum fun u hu ↦ hother_term u (Finset.mem_erase.mp hu).1
  have hwr_pos : 1 ≤ w r := hw r
  change (∑ u : U, w u) - 1 ≤ ∑ e ∈ G.edgeFinset, g e
  omega

end WeightedConnectedGraph

/-! ### 4. Two-Part Finpartitions and Gallai's Decomposition Theorem -/

section TwoPartFinpartition

/-- The two-part `Finpartition` of `Finset.univ` formed by two nonempty disjoint complementary
finsets `A` and `B`. -/
def twoPartFinpartition {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) :
    Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofExistsUnique {A, B} (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      have ha : a ∈ A ∪ B := huniv ▸ Finset.mem_univ a
      rcases Finset.mem_union.mp ha with haA | haB
      · refine ⟨A, ⟨Finset.mem_insert_self A {B}, haA⟩, ?_⟩
        rintro C ⟨hC, haC⟩
        rcases Finset.mem_insert.mp hC with rfl | hCB
        · rfl
        · rw [Finset.mem_singleton] at hCB
          subst hCB
          exact (Finset.disjoint_left.mp hdisj haA haC).elim
      · refine ⟨B, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self B), haB⟩, ?_⟩
        rintro C ⟨hC, haC⟩
        rcases Finset.mem_insert.mp hC with rfl | hCB
        · exact (Finset.disjoint_left.mp hdisj haC haB).elim
        · exact Finset.mem_singleton.mp hCB)
    (fun h ↦ by
      rcases Finset.mem_insert.mp h with hA' | hB'
      · exact hA.ne_empty hA'.symm
      · exact hB.ne_empty (Finset.mem_singleton.mp hB').symm)

/-- A two-part `Finpartition` has exactly `2` parts. -/
@[simp]
theorem twoPartFinpartition_parts_card {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) :
    (twoPartFinpartition A B hA hB hdisj huniv).parts.card = 2 := by
  have hne : A ≠ B := fun h ↦ by
    obtain ⟨a, ha⟩ := hA
    exact Finset.disjoint_left.mp hdisj ha (h ▸ ha)
  exact Finset.card_pair hne

/-- Membership characterization for the parts of `twoPartFinpartition`. -/
@[simp, grind =]
theorem mem_twoPartFinpartition_parts {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) {C : Finset V} :
    C ∈ (twoPartFinpartition A B hA hB hdisj huniv).parts ↔ C = A ∨ C = B := by
  simp [twoPartFinpartition]

end TwoPartFinpartition

section GallaiAndStrongDecomposition

/-- **Gallai's Decomposition Theorem** (Gallai 1967, `Finpartition` form): every Gallai coloring
of a finite complete graph on at least `2` vertices admits a finite `GallaiPartition`. -/
theorem exists_gallaiPartition {V α : Type*} [Fintype V] [DecidableEq V]
    {c : TopEdgeLabeling V α} (hc : c.IsGallaiColoring) (hV : 2 ≤ Fintype.card V) :
    Nonempty c.GallaiPartition := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P, hP⟩ := hc.exists_isGallaiPartition
  let parts : Finset (Finset V) := Finset.univ.filter fun A : Finset V ↦ (A : Set V) ∈ P
  have hmem_parts : ∀ {A : Finset V}, A ∈ parts ↔ (A : Set V) ∈ P := by
    intro A
    simp only [parts, Finset.mem_filter, Finset.mem_univ, true_and]
  let hpart : Finpartition (Finset.univ : Finset V) :=
    Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
      (fun v _ ↦ by
        obtain ⟨S, ⟨hSP, hvS⟩, huniq⟩ := hP.isPartition.2 v
        refine ⟨S.toFinset, ⟨hmem_parts.mpr ?_, Set.mem_toFinset.mpr hvS⟩, ?_⟩
        · simpa only [Set.coe_toFinset] using hSP
        · rintro B ⟨hB, hvB⟩
          have hBeq : (B : Set V) = S := huniq (B : Set V) ⟨hmem_parts.mp hB, hvB⟩
          exact Finset.coe_injective (hBeq.trans (Set.coe_toFinset S).symm))
      (fun hempty ↦ hP.isPartition.1 (by simpa only [Finset.coe_empty] using hmem_parts.mp hempty))
  have htwo_parts : 2 ≤ hpart.parts.card := by
    obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := hP.nontrivial
    have h₁ : S₁.toFinset ∈ parts :=
      hmem_parts.mpr (by simpa only [Set.coe_toFinset] using hS₁)
    have h₂ : S₂.toFinset ∈ parts :=
      hmem_parts.mpr (by simpa only [Set.coe_toFinset] using hS₂)
    have hne : S₁.toFinset ≠ S₂.toFinset := fun heq ↦ by
      have hset : (S₁.toFinset : Set V) = (S₂.toFinset : Set V) := congrArg _ heq
      exact hS₁₂ (by simpa only [Set.coe_toFinset] using hset)
    exact Nat.succ_le_of_lt (by
      simpa only [hpart, Finpartition.ofExistsUnique_parts] using
        Finset.one_lt_card.mpr ⟨_, h₁, _, h₂, hne⟩)
  obtain ⟨c₁, c₂, htwo_col⟩ := hP.exists_two_colors
  refine ⟨⟨hpart, {c₁, c₂}, htwo_parts, Finset.card_le_two, fun A hA B hB hAB ↦ ?_⟩⟩
  dsimp only [hpart] at hA hB
  rw [Finpartition.ofExistsUnique_parts] at hA hB
  have hAP : (A : Set V) ∈ P := hmem_parts.mp hA
  have hBP : (B : Set V) ∈ P := hmem_parts.mp hB
  have hAB_set : (A : Set V) ≠ (B : Set V) := fun heq ↦ hAB (Finset.coe_injective heq)
  have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp fun heq ↦
    hP.isPartition.1 (by simpa [heq] using hAP)
  have hB_ne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp fun heq ↦
    hP.isPartition.1 (by simpa [heq] using hBP)
  obtain ⟨u₀, hu₀⟩ := hA_ne
  obtain ⟨v₀, hv₀⟩ := hB_ne
  have huv₀ : u₀ ≠ v₀ := fun heq ↦ by
    obtain ⟨S, _, huniq⟩ := hP.isPartition.2 u₀
    have hAS : (A : Set V) = S := huniq (A : Set V) ⟨hAP, hu₀⟩
    have hBS : (B : Set V) = S := huniq (B : Set V) ⟨hBP, heq ▸ hv₀⟩
    exact hAB_set (hAS.trans hBS.symm)
  refine ⟨c.get u₀ v₀ huv₀, ?_, fun u hu v hv huv ↦
    hP.get_eq hAP hBP hAB_set hu hu₀ hv hv₀ huv huv₀⟩
  rcases htwo_col hAP hBP hAB_set hu₀ hv₀ huv₀ with h | h
  · exact Finset.mem_insert.mpr (Or.inl h)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))

private lemma top_get_symm {V α : Type*} (c : TopEdgeLabeling V α) {u v : V}
    {huv : u ≠ v} {γ : α} (h : c.get u v huv = γ) : c.get v u huv.symm = γ :=
  (c.get_comm u v huv.symm).trans h

private def partColorGraph {V α : Type*} [Fintype V] [DecidableEq V]
    {c : TopEdgeLabeling V α} (P : c.GallaiPartition) (γ : α) :
    SimpleGraph {A : Finset V // A ∈ P.partition.parts} where
  Adj A B := A ≠ B ∧ ∀ u ∈ A.val, ∀ v ∈ B.val, ∀ h : u ≠ v, c.get u v h = γ
  symm := by
    refine ⟨?_⟩
    rintro A B ⟨hAB, hcol⟩
    exact ⟨hAB.symm, fun v hv u hu hvu ↦ top_get_symm c (hcol u hu v hv hvu.symm)⟩
  loopless := by refine ⟨?_⟩; rintro A ⟨h, _⟩; exact h rfl

private def coarsenGallaiPartition {V α : Type*} [Fintype V] [DecidableEq V]
    {c : TopEdgeLabeling V α} (P : c.GallaiPartition) (C : Finset (Finset V))
    (hC_sub : C ⊆ P.partition.parts) (hC_ne : C.Nonempty)
    (hrest_ne : (P.partition.parts \ C).Nonempty) (γ₀ : α)
    (hcol : ∀ A ∈ C, ∀ B ∈ P.partition.parts \ C,
      ∀ u ∈ A, ∀ v ∈ B, ∀ h : u ≠ v, c.get u v h = γ₀) :
    c.GallaiPartition := by
  let S₁ : Finset V := C.biUnion id
  let S₂ : Finset V := (P.partition.parts \ C).biUnion id
  have hS₁ : S₁.Nonempty := by
    obtain ⟨A, hA⟩ := hC_ne
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts (hC_sub hA)
    exact ⟨a, Finset.mem_biUnion.mpr ⟨A, hA, ha⟩⟩
  have hS₂ : S₂.Nonempty := by
    obtain ⟨B, hB⟩ := hrest_ne
    obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts (Finset.mem_sdiff.mp hB).1
    exact ⟨b, Finset.mem_biUnion.mpr ⟨B, hB, hb⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx₂
    have hAB : A ≠ B := fun h ↦ (Finset.mem_sdiff.mp hB).2 (h ▸ hA)
    exact Finset.disjoint_left.mp
      (P.partition.disjoint (hC_sub hA) (Finset.mem_sdiff.mp hB).1 hAB) hxA hxB
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_sdiff,
      Finset.mem_univ, iff_true, S₁, S₂]
    by_cases hC : P.partition.part x ∈ C
    · exact Or.inl ⟨_, hC, P.partition.mem_part (Finset.mem_univ _)⟩
    · exact Or.inr ⟨_, ⟨P.partition.part_mem.mpr (Finset.mem_univ _), hC⟩,
        P.partition.mem_part (Finset.mem_univ _)⟩
  refine ⟨twoPartFinpartition S₁ S₂ hS₁ hS₂ hdisj huniv, {γ₀},
    by rw [twoPartFinpartition_parts_card], by simp, ?_⟩
  intro A hA B hB hAB
  rw [mem_twoPartFinpartition_parts] at hA hB
  refine ⟨γ₀, Finset.mem_singleton_self _, fun u hu v hv huv ↦ ?_⟩
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact (hAB rfl).elim
  · obtain ⟨A', hA', huA'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨B', hB', hvB'⟩ := Finset.mem_biUnion.mp hv
    exact hcol A' hA' B' hB' u huA' v hvB' huv
  · obtain ⟨A', hA', hvA'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨B', hB', huB'⟩ := Finset.mem_biUnion.mp hu
    exact top_get_symm c (hcol A' hA' B' hB' v hvA' u huB' huv.symm)
  · exact (hAB rfl).elim

private def pairEdges {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) :
    Finset (⊤ : SimpleGraph V).edgeSet :=
  Finset.univ.filter fun e ↦ ∃ u ∈ A, ∃ v ∈ B, s(u, v) = e.val

private lemma pairEdges_comm {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) :
    pairEdges A B = pairEdges B A := by
  ext e
  simp only [pairEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨u, hu, v, hv, huv⟩ <;> exact ⟨v, hv, u, hu, Sym2.eq_swap.trans huv⟩

private lemma card_interEdgesOfColor_ge_of_connected {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] {c : TopEdgeLabeling V α} (P : c.GallaiPartition) (γ : α)
    (hconn : (partColorGraph P γ).Connected) :
    Fintype.card V - 1 ≤ (P.interEdgesOfColor γ).card := by
  classical
  let U := {A : Finset V // A ∈ P.partition.parts}
  let w : U → ℕ := fun A ↦ A.val.card
  have hw : ∀ A : U, 1 ≤ w A := fun A ↦ (P.nonempty_of_mem_parts A.property).card_pos
  have hU : 2 ≤ Fintype.card U := by
    rw [Fintype.card_coe]
    exact P.two_le_card_parts
  have hsum_w : ∑ A : U, w A = Fintype.card V := by
    rw [Finset.univ_eq_attach, Finset.sum_attach P.partition.parts (fun A ↦ A.card)]
    have hbi := Finset.card_biUnion fun A hA B hB hAB ↦ P.partition.disjoint hA hB hAB
    rw [P.partition.biUnion_parts, Finset.card_univ] at hbi
    simpa [w] using hbi.symm
  have hconn_ge := weighted_connected_edge_sum_ge (partColorGraph P γ) hconn w hw hU
  rw [hsum_w] at hconn_ge
  let pairSym2 : Sym2 U → Finset (⊤ : SimpleGraph V).edgeSet :=
    Sym2.lift ⟨fun A B ↦ pairEdges A.val B.val, fun A B ↦ pairEdges_comm A.val B.val⟩
  have hcard_e : ∀ e ∈ (partColorGraph P γ).edgeFinset,
      (pairSym2 e).card = Sym2.lift ⟨fun A B : U ↦ w A * w B, fun _ _ ↦ mul_comm _ _⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ A B =>
      have hadj : (partColorGraph P γ).Adj A B := SimpleGraph.mem_edgeFinset.mp he
      have hAB_parts : A.val ≠ B.val := fun h ↦ hadj.1 (Subtype.ext h)
      have hdisj : Disjoint A.val B.val := P.partition.disjoint A.property B.property hAB_parts
      simp only [pairSym2, Sym2.lift_mk, w, ← Finset.card_product A.val B.val]
      refine (Finset.card_bij
        (fun p hp ↦ (⟨s(p.1, p.2), fun h ↦ Finset.disjoint_left.mp hdisj
          (Finset.mem_product.mp hp).1 (h ▸ (Finset.mem_product.mp hp).2)⟩ :
          (⊤ : SimpleGraph V).edgeSet))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun x hx ↦ ?_)).symm
      · simp only [pairEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h1 h2
        · exact (Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp₁).1
            (h1 ▸ (Finset.mem_product.mp hp₂).2)).elim
      · simp only [pairEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨u, hu, v, hv, huv⟩ := hx
        exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, Subtype.ext huv⟩
  have hsub_e : ∀ e ∈ (partColorGraph P γ).edgeFinset, pairSym2 e ⊆ P.interEdgesOfColor γ := by
    intro e he
    induction e using Sym2.ind with
    | _ A B =>
      have hadj : (partColorGraph P γ).Adj A B := SimpleGraph.mem_edgeFinset.mp he
      have hAB_parts : A.val ≠ B.val := fun h ↦ hadj.1 (Subtype.ext h)
      have hdisj : Disjoint A.val B.val := P.partition.disjoint A.property B.property hAB_parts
      intro x hx
      simp only [pairSym2, Sym2.lift_mk, pairEdges, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      obtain ⟨u, hu, v, hv, huv⟩ := hx
      have huv_ne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)
      have hpart_ne : P.partition.part u ≠ P.partition.part v := by
        rw [P.partition.part_eq_of_mem A.property hu, P.partition.part_eq_of_mem B.property hv]
        exact hAB_parts
      rcases x with ⟨x1, hx1⟩
      dsimp only at huv ⊢
      subst huv
      rw [P.mem_interEdgesOfColor]
      exact ⟨P.mem_interEdges_of_part_ne hpart_ne, hadj.2 u hu v hv huv_ne⟩
  have hdisj_e :
      ((partColorGraph P γ).edgeFinset : Set (Sym2 U)).PairwiseDisjoint pairSym2 := by
    intro e₁ _ e₂ _ hne
    induction e₁ using Sym2.ind with
    | _ A₁ B₁ =>
      induction e₂ using Sym2.ind with
      | _ A₂ B₂ =>
        change Disjoint (pairSym2 s(A₁, B₁)) (pairSym2 s(A₂, B₂))
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [pairSym2, Sym2.lift_mk, pairEdges, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx₁ hx₂
        obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := hx₁
        obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := hx₂
        rcases Sym2.eq_iff.mp (huv₁.trans huv₂.symm) with ⟨rfl, rfl⟩ | ⟨huv, hvu⟩
        · have hA : A₁ = A₂ := Subtype.ext ((P.partition.part_eq_of_mem A₁.property hu₁).symm.trans
            (P.partition.part_eq_of_mem A₂.property hu₂))
          have hB : B₁ = B₂ := Subtype.ext ((P.partition.part_eq_of_mem B₁.property hv₁).symm.trans
            (P.partition.part_eq_of_mem B₂.property hv₂))
          exact hne (by rw [hA, hB])
        · have hA : A₁ = B₂ := Subtype.ext ((P.partition.part_eq_of_mem A₁.property hu₁).symm.trans
            (P.partition.part_eq_of_mem B₂.property (huv ▸ hv₂)))
          have hB : B₁ = A₂ := Subtype.ext ((P.partition.part_eq_of_mem B₁.property hv₁).symm.trans
            (P.partition.part_eq_of_mem A₂.property (hvu ▸ hu₂)))
          exact hne (by rw [hA, hB, Sym2.eq_swap])
  have hsum_le :
      ∑ e ∈ (partColorGraph P γ).edgeFinset,
        Sym2.lift ⟨fun A B : U ↦ w A * w B, fun _ _ ↦ mul_comm _ _⟩ e ≤
        (P.interEdgesOfColor γ).card := by
    calc ∑ e ∈ (partColorGraph P γ).edgeFinset,
          Sym2.lift ⟨fun A B : U ↦ w A * w B, fun _ _ ↦ mul_comm _ _⟩ e
        = ∑ e ∈ (partColorGraph P γ).edgeFinset, (pairSym2 e).card :=
          Finset.sum_congr rfl fun e he ↦ (hcard_e e he).symm
      _ = ((partColorGraph P γ).edgeFinset.biUnion pairSym2).card :=
          (Finset.card_biUnion hdisj_e).symm
      _ ≤ (P.interEdgesOfColor γ).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr hsub_e)
  exact le_trans hconn_ge hsum_le

/-- **Strong Gallai Decomposition Theorem** (Feffer–Fu–Yan 2020): every Gallai coloring of a
finite complete graph on at least `2` vertices admits a Gallai partition `P` such that every base
color in `P.baseColors` appears on at least `Fintype.card V - 1` inter-part edges of `P`. -/
theorem exists_strongGallaiPartition {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    {c : TopEdgeLabeling V α} (hc : c.IsGallaiColoring) (hV : 2 ≤ Fintype.card V) :
    ∃ P : c.GallaiPartition, ∀ γ ∈ P.baseColors,
      Fintype.card V - 1 ≤ (P.interEdgesOfColor γ).card := by
  classical
  obtain ⟨P₀⟩ := exists_gallaiPartition hc hV
  have hex_card : ∃ n : ℕ, ∃ P : c.GallaiPartition, P.partition.parts.card = n :=
    ⟨P₀.partition.parts.card, P₀, rfl⟩
  obtain ⟨P₁, hP₁_card⟩ := Nat.find_spec hex_card
  have hP₁_min : ∀ Q : c.GallaiPartition, P₁.partition.parts.card ≤ Q.partition.parts.card :=
    fun Q ↦ hP₁_card ▸ Nat.find_min' hex_card ⟨Q, rfl⟩
  let usedColors : Finset α := P₁.baseColors.filter fun γ ↦
    ∃ A ∈ P₁.partition.parts, ∃ B ∈ P₁.partition.parts,
      A ≠ B ∧ ∀ u ∈ A, ∀ v ∈ B, ∀ h : u ≠ v, c.get u v h = γ
  let P : c.GallaiPartition :=
    ⟨P₁.partition, usedColors, P₁.two_le_card_parts,
      le_trans (Finset.card_filter_le _ _) P₁.card_baseColors_le_two,
      fun A hA B hB hAB ↦ by
        obtain ⟨γ, hγ, hcol⟩ := P₁.inter_part_monochromatic A hA B hB hAB
        exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, ⟨A, hA, B, hB, hAB, hcol⟩⟩, hcol⟩⟩
  refine ⟨P, fun γ hγ ↦ ?_⟩
  obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀, hcol₀⟩ := (Finset.mem_filter.mp hγ).2
  let U := {A : Finset V // A ∈ P.partition.parts}
  have hconn : (partColorGraph P γ).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨A₀, hA₀⟩⟩ }
    by_contra hpre
    simp only [SimpleGraph.Preconnected, not_forall] at hpre
    obtain ⟨X, Y, hXY_not⟩ := hpre
    let CU : Finset U := Finset.univ.filter fun Z : U ↦ (partColorGraph P γ).Reachable X Z
    let C : Finset (Finset V) := CU.image Subtype.val
    have hC_sub : C ⊆ P.partition.parts := fun A hA ↦ by
      obtain ⟨Z, _, rfl⟩ := Finset.mem_image.mp hA
      exact Z.property
    have hC_ne : C.Nonempty := ⟨X.val, Finset.mem_image.mpr
      ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl X⟩, rfl⟩⟩
    have hY_notC : Y.val ∉ C := fun h ↦ by
      obtain ⟨Z, hZ, hZY⟩ := Finset.mem_image.mp h
      exact hXY_not ((Subtype.ext hZY) ▸ (Finset.mem_filter.mp hZ).2)
    have hrest_ne : (P.partition.parts \ C).Nonempty :=
      ⟨Y.val, Finset.mem_sdiff.mpr ⟨Y.property, hY_notC⟩⟩
    have hcross_ne : ∀ A ∈ C, ∀ B ∈ P.partition.parts \ C,
        ∃ δ ∈ P.baseColors.erase γ,
          ∀ u ∈ A, ∀ v ∈ B, ∀ h : u ≠ v, c.get u v h = δ := by
      intro A hA B hB
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hA
      have hZ_reach : (partColorGraph P γ).Reachable X Z := (Finset.mem_filter.mp hZ).2
      have hB_mem : B ∈ P.partition.parts := (Finset.mem_sdiff.mp hB).1
      have hAB : Z.val ≠ B := fun h ↦ (Finset.mem_sdiff.mp hB).2 (h ▸ hA)
      obtain ⟨δ, hδ, hcolAB⟩ := P.inter_part_monochromatic Z.val Z.property B hB_mem hAB
      have hδ_ne : δ ≠ γ := fun h ↦ by
        have hadj : (partColorGraph P γ).Adj Z ⟨B, hB_mem⟩ :=
          ⟨fun heq ↦ hAB (congrArg Subtype.val heq), h ▸ hcolAB⟩
        have hB_reach : (partColorGraph P γ).Reachable X ⟨B, hB_mem⟩ :=
          hZ_reach.trans hadj.reachable
        exact (Finset.mem_sdiff.mp hB).2
          (Finset.mem_image.mpr ⟨⟨B, hB_mem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_reach⟩, rfl⟩)
      exact ⟨δ, Finset.mem_erase.mpr ⟨hδ_ne, hδ⟩, hcolAB⟩
    have herase_card : (P.baseColors.erase γ).card ≤ 1 := by
      have h1 := Finset.card_erase_add_one hγ
      have h2 := P.card_baseColors_le_two
      omega
    rcases Finset.eq_empty_or_nonempty (P.baseColors.erase γ) with hempty | ⟨γ', hγ'⟩
    · obtain ⟨A_some, hA_some⟩ := hC_ne
      obtain ⟨B_some, hB_some⟩ := hrest_ne
      obtain ⟨δ, hδ, _⟩ := hcross_ne A_some hA_some B_some hB_some
      rw [hempty] at hδ
      exact Finset.notMem_empty _ hδ
    · have hcross_eq : ∀ A ∈ C, ∀ B ∈ P.partition.parts \ C,
          ∀ u ∈ A, ∀ v ∈ B, ∀ h : u ≠ v, c.get u v h = γ' := by
        intro A hA B hB u hu v hv huv
        obtain ⟨δ, hδ, hcolAB⟩ := hcross_ne A hA B hB
        have hδ_eq : δ = γ' := Finset.card_le_one.mp herase_card δ hδ γ' hγ'
        exact hδ_eq ▸ hcolAB u hu v hv huv
      by_cases h3 : 3 ≤ P.partition.parts.card
      · let Q := coarsenGallaiPartition P C hC_sub hC_ne hrest_ne γ' hcross_eq
        have hle := hP₁_min Q
        have hQ_card : Q.partition.parts.card = 2 := by
          dsimp only [Q, coarsenGallaiPartition]
          exact twoPartFinpartition_parts_card _ _ _ _ _ _
        change P.partition.parts.card ≤ Q.partition.parts.card at hle
        omega
      · have hU_card : Fintype.card U = 2 := by
          have h2 := P.two_le_card_parts
          rw [Fintype.card_coe]
          omega
        have hXY_ne : X ≠ Y := fun h ↦ hXY_not (h ▸ Reachable.refl X)
        have hU_eq : ∀ Z : U, Z = X ∨ Z = Y := by
          intro Z
          by_contra hneither
          push Not at hneither
          have hsub : ({X, Y, Z} : Finset U) ⊆ Finset.univ := Finset.subset_univ _
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hXY_ne, hneither.1.symm]),
            Finset.card_pair hneither.2.symm, Finset.card_univ, hU_card] at hcard
          omega
        have hγ'_ne : γ' ≠ γ := (Finset.mem_erase.mp hγ').1
        obtain ⟨u₀, hu₀⟩ := P.nonempty_of_mem_parts hA₀
        obtain ⟨v₀, hv₀⟩ := P.nonempty_of_mem_parts hB₀
        have huv₀ : u₀ ≠ v₀ := fun h ↦
          Finset.disjoint_left.mp (P.partition.disjoint hA₀ hB₀ hAB₀) hu₀ (h ▸ hv₀)
        rcases hU_eq ⟨A₀, hA₀⟩ with hAX | hAY <;> rcases hU_eq ⟨B₀, hB₀⟩ with hBX | hBY
        · exact hAB₀ (congrArg Subtype.val (hAX.trans hBX.symm))
        · have hA_in : A₀ ∈ C := Finset.mem_image.mpr
            ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl X⟩,
              congrArg Subtype.val hAX.symm⟩
          have hY_val : Y.val = B₀ := congrArg Subtype.val hBY.symm
          have hB_in : B₀ ∈ P.partition.parts \ C :=
            Finset.mem_sdiff.mpr ⟨hB₀, hY_val ▸ hY_notC⟩
          exact hγ'_ne ((hcross_eq A₀ hA_in B₀ hB_in u₀ hu₀ v₀ hv₀ huv₀).symm.trans
            (hcol₀ u₀ hu₀ v₀ hv₀ huv₀))
        · have hB_in : B₀ ∈ C := Finset.mem_image.mpr
            ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl X⟩,
              congrArg Subtype.val hBX.symm⟩
          have hY_val : Y.val = A₀ := congrArg Subtype.val hAY.symm
          have hA_in : A₀ ∈ P.partition.parts \ C :=
            Finset.mem_sdiff.mpr ⟨hA₀, hY_val ▸ hY_notC⟩
          exact hγ'_ne ((hcross_eq B₀ hB_in A₀ hA_in v₀ hv₀ u₀ hu₀ huv₀.symm).symm.trans
            (top_get_symm c (hcol₀ u₀ hu₀ v₀ hv₀ huv₀)))
        · exact hAB₀ (congrArg Subtype.val (hAY.trans hBY.symm))
  exact card_interEdgesOfColor_ge_of_connected P γ hconn

end GallaiAndStrongDecomposition

/-! ### 5. Concrete Nontrivial Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witness on `Fin 4` of a Gallai coloring admitting a `GallaiPartition`
with two base colors, each appearing on at least `4 - 1 = 3` inter-part edges. -/
theorem exists_strongGallaiPartition_witness_fin_four :
    ∃ (c : TopEdgeLabeling (Fin 4) (Fin 2)),
      c.IsGallaiColoring ∧
      ∃ P : c.GallaiPartition, P.baseColors.card = 2 ∧
        ∀ γ ∈ P.baseColors, 3 ≤ (P.interEdgesOfColor γ).card := by
  let c : TopEdgeLabeling (Fin 4) (Fin 2) := fun e ↦
    if e.val = s(0, 1) ∨ e.val = s(1, 2) ∨ e.val = s(2, 3) then 0 else 1
  have hc : c.IsGallaiColoring := by
    rw [isGallaiColoring_iff]
    intro u v w huv hvw hwu
    have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    rcases hfin (c.get u v huv) with h1 | h1 <;>
      rcases hfin (c.get v w hvw) with h2 | h2 <;>
      rcases hfin (c.get w u hwu) with h3 | h3 <;>
      simp [h1, h2, h3]
  let P : c.GallaiPartition :=
    ⟨⊥, Finset.univ, by decide, by decide, fun A hA B hB hAB ↦ by
      rw [Finpartition.mem_bot_iff] at hA hB
      obtain ⟨x, _, rfl⟩ := hA
      obtain ⟨y, _, rfl⟩ := hB
      have hxy : x ≠ y := fun h ↦ hAB (congrArg singleton h)
      refine ⟨c.get x y hxy, Finset.mem_univ _, fun a ha b hb hab ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp hb
      rfl⟩
  refine ⟨c, hc, P, by decide, fun γ _ ↦ ?_⟩
  fin_cases γ <;> decide

/-- Sharpness witness for `weighted_connected_edge_sum_ge`: on the `3`-vertex path with unit
weights `w _ = 1`, the lower bound `(∑ u, w u) - 1 = 2` is attained with equality. -/
theorem weighted_connected_edge_sum_witness_fin_three :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    G.Connected ∧
      (∑ _ : Fin 3, (1 : ℕ)) - 1 =
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun _ _ ↦ (1 : ℕ) * 1, fun _ _ ↦ mul_comm _ _⟩ e := by
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), ?_⟩
  have hsum :
      ∑ e ∈ (SimpleGraph.pathGraph 3).edgeFinset,
        Sym2.lift ⟨fun _ _ ↦ (1 : ℕ) * 1, fun _ _ ↦ mul_comm _ _⟩ e =
        (SimpleGraph.pathGraph 3).edgeFinset.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => simp
  have hcard : (SimpleGraph.pathGraph 3).edgeFinset.card = 2 := by
    have hset : (SimpleGraph.pathGraph 3).edgeFinset = {s((0 : Fin 3), 1), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v => fin_cases u <;> fin_cases v <;> decide
    rw [hset]
    decide
  simp [hsum, hcard]

end NontrivialWitnesses

end TopEdgeLabeling

end SimpleGraph
