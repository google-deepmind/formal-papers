module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.Chordal.DoublyLexical

import PaperLib.Combinatorics.Graph.Bipartite
import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Chordal Bipartite Characterizations and Non-$P_5$-Center Vertices

Reusable structural graph theory for chordal bipartite graphs (`SimpleGraph.IsChordalBipartite`,
imported from `PaperLib.Combinatorics.SimpleGraph.Chordal.DoublyLexical`) and centers of induced
five-vertex paths (`SimpleGraph.IsP5Center`). Under standard Lean axioms, this module establishes:

1. Induced-subgraph-free cycle characterizations of chordal bipartite graphs
   (`SimpleGraph.isChordalBipartite_iff_forall_isInducedSubgraphFree_cycleGraph`), inclusion of
   chain graphs (`SimpleGraph.IsChainGraph.isChordalBipartite`), and the characterizations of
   forests (`SimpleGraph.IsAcyclic`) as bipartite chordal graphs and as `C₄`-free chordal bipartite
   graphs.
2. Tuple and neighborhood-comparability characterizations of `P₅`-centers in bipartite graphs,
   showing that a vertex `v` in a bipartite graph `G` avoids being the center of an induced `P₅`
   if and only if the open neighborhoods of the neighbors of `v` are pairwise comparable under
   inclusion, in which case the union of the distance-`1` and distance-`2` spheres around `v`
   induces a chain graph.
3. The Farber–Lubiw non-`P₅`-center theorem (`SimpleGraph.IsChordalBipartite.exists_not_isP5Center`
   and its color-class refinement
   `SimpleGraph.IsChordalBipartite.exists_mem_not_isP5Center_of_isBipartiteWith`), derived from
   Lubiw's doubly lexical `Γ`-free biadjacency ordering.
4. Sharpness on `cycleGraph 6`, showing that every vertex of the bipartite non-chordal-bipartite
   graph `C₆` is an induced `P₅`-center (`SimpleGraph.forall_isP5Center_cycleGraph_six`).

## Main declarations

* `SimpleGraph.isChordalBipartite_iff_forall_isInducedSubgraphFree_cycleGraph`,
  `SimpleGraph.IsChordalBipartite.isInducedSubgraphFree_cycleGraph`,
  `SimpleGraph.IsChordalBipartite.isEmpty_cycleGraph_embedding`,
  `SimpleGraph.IsChordalBipartite.of_embedding`
* `SimpleGraph.IsChainGraph.isChordalBipartite`,
  `SimpleGraph.isChordalBipartite_completeBipartiteGraph`
* `SimpleGraph.isAcyclic_iff_isBipartite_and_isChordal`,
  `SimpleGraph.isAcyclic_iff_isChordalBipartite_and_cycleGraph_four_free`
* `SimpleGraph.IsP5Center`, `SimpleGraph.isP5Center_def`, `SimpleGraph.isP5Center_iff`,
  `SimpleGraph.IsP5Center.of_embedding`, `SimpleGraph.Iso.isP5Center_iff`,
  `SimpleGraph.IsChainGraph.not_isP5Center`
* `SimpleGraph.IsBipartite.isP5Center_iff_exists_incomparable_neighbors`,
  `SimpleGraph.IsBipartite.not_isP5Center_iff_nested_neighbors`,
  `SimpleGraph.IsBipartite.isChainGraph_sphere_one_two_of_not_isP5Center`
* `SimpleGraph.IsChordalBipartite.exists_mem_not_isP5Center_of_isBipartiteWith`,
  `SimpleGraph.IsChordalBipartite.exists_not_isP5Center`
* `SimpleGraph.forall_isP5Center_cycleGraph_six`

## References

* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Induced-cycle characterizations, chain graphs, and acyclicity -/

section ChordalBipartite
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is chordal bipartite if and only if `G` is bipartite and
`(cycleGraph m)`-free as an induced subgraph for every `m ≥ 6`. -/
theorem isChordalBipartite_iff_forall_isInducedSubgraphFree_cycleGraph :
    G.IsChordalBipartite ↔
      G.IsBipartite ∧ ∀ m : ℕ, 6 ≤ m → G.IsInducedSubgraphFree (cycleGraph m) := by
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  exact and_congr_right fun _ ↦ forall₂_congr fun m _ ↦
    (isInducedSubgraphFree_iff G (cycleGraph m)).symm

/-- No cycle `cycleGraph m` of length `m ≥ 6` embeds as an induced subgraph into a chordal
bipartite graph. -/
theorem IsChordalBipartite.isEmpty_cycleGraph_embedding (h : G.IsChordalBipartite) {m : ℕ}
    (hm : 6 ≤ m) : IsEmpty (cycleGraph m ↪g G) :=
  (isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding.mp h).2 m hm

/-- A chordal bipartite graph is `(cycleGraph m)`-free for every `m ≥ 6`. -/
theorem IsChordalBipartite.isInducedSubgraphFree_cycleGraph (h : G.IsChordalBipartite) {m : ℕ}
    (hm : 6 ≤ m) : G.IsInducedSubgraphFree (cycleGraph m) :=
  (isInducedSubgraphFree_iff G (cycleGraph m)).mpr (h.isEmpty_cycleGraph_embedding hm)

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves chordal bipartiteness. -/
theorem IsChordalBipartite.of_embedding (hH : H.IsChordalBipartite) (f : G ↪g H) :
    G.IsChordalBipartite :=
  f.isChordalBipartite hH

private def twoK2GraphEmbeddingCycleGraphOfSixLe {m : ℕ} (hm : 6 ≤ m) :
    twoK2Graph ↪g cycleGraph m := by
  have edge {a b : ℕ} (hb : b < m) (h1 : b = a + 1) :
      (cycleGraph m).Adj ⟨a, by omega⟩ ⟨b, hb⟩ := by
    rw [cycleGraph_adj']; right
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp; omega))]; simp [h1]
  have nonedge {a b : ℕ} (ha : a < b) (hb : b < m) (h1 : b ≠ a + 1)
      (hc : ¬ (a = 0 ∧ b + 1 = m)) :
      ¬ (cycleGraph m).Adj ⟨a, ha.trans hb⟩ ⟨b, hb⟩ := by
    rw [cycleGraph_adj']; rintro (h | h)
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr ha)] at h; simp at h; omega
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr ha.le)] at h; simp at h; omega
  exact twoK2GraphEmbedding (v₀ := ⟨0, by omega⟩) (v₁ := ⟨1, by omega⟩)
    (v₂ := ⟨3, by omega⟩) (v₃ := ⟨4, by omega⟩) (edge (by omega) rfl) (edge (by omega) rfl)
    (nonedge (by decide) (by omega) (by decide) (by omega))
    (nonedge (by decide) (by omega) (by decide) (by omega))
    (nonedge (by decide) (by omega) (by decide) (by omega))
    (nonedge (by decide) (by omega) (by decide) (by omega))

/-- Every chain graph is chordal bipartite. -/
theorem IsChainGraph.isChordalBipartite (hG : G.IsChainGraph) : G.IsChordalBipartite := by
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  refine ⟨hG.isBipartite, fun m hm ↦ ⟨fun f ↦ ?_⟩⟩
  exact hG.isEmpty_twoK2Graph_embedding.false
    (f.comp (twoK2GraphEmbeddingCycleGraphOfSixLe hm))

/-- Every complete bipartite graph `completeBipartiteGraph V W` is chordal bipartite. -/
theorem isChordalBipartite_completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).IsChordalBipartite :=
  IsChordalBipartite.completeBipartiteGraph V W

private lemma exists_shorter_isCycle_of_not_isChordless {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hnc : ¬ c.IsChordless) :
    ∃ (w : V) (c' : G.Walk w w), c'.IsCycle ∧ c'.length < c.length := by
  rw [Walk.isChordless_iff_forall_mem_edges] at hnc
  push Not at hnc
  obtain ⟨x, y, hx, hy, hadj, hnotMem⟩ := hnc
  have hmem_getVert {z : V} (hz : z ∈ c.support) :
      ∃ i : ℕ, i < c.length ∧ c.getVert i = z := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨0, by have := hc.three_le_length; omega, by simp⟩
    · exact ⟨i, hlt, rfl⟩
  obtain ⟨i, hi, rfl⟩ := hmem_getVert hx
  obtain ⟨j, hj, rfl⟩ := hmem_getVert hy
  clear hx hy
  have hij_ne : i ≠ j := fun h ↦ hadj.ne (congrArg c.getVert h)
  wlog hlt : i < j generalizing i j
  · rw [Sym2.eq_swap] at hnotMem
    exact this j hj i hi hadj.symm hnotMem hij_ne.symm (by omega)
  let s : G.Walk (c.getVert i) (c.getVert j) :=
    ((c.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hlt.le])
  have hs_len : s.length = j - i := by
    rw [Walk.length_copy, Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega)]
  have hs_get (k : ℕ) (hk : k ≤ s.length) : s.getVert k = c.getVert (i + k) := by
    rw [hs_len] at hk
    simp only [s, Walk.getVert_copy]
    rw [(c.drop i).take_getVert (j - i) k, Nat.min_eq_right hk, Walk.drop_getVert]
  have hs_path : s.IsPath := by
    rw [Walk.isPath_def, List.nodup_iff_injective_get]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [List.get_eq_getElem] at hab
    rw [Walk.length_support, hs_len] at ha hb
    rw [← s.getVert_eq_support_getElem (by omega), ← s.getVert_eq_support_getElem (by omega),
      hs_get a (by omega), hs_get b (by omega)] at hab
    have heq := hc.getVert_injOn' (by simp; omega) (by simp; omega) hab
    exact Fin.ext (by dsimp; omega)
  have hs_edges : s.edges ⊆ c.edges := by
    rw [Walk.edges_copy]
    exact ((Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop c i)).edges_subset
  have hnot_s : s(c.getVert j, c.getVert i) ∉ s.edges := by
    rw [Sym2.eq_swap]; exact fun hm ↦ hnotMem (hs_edges hm)
  have hnot_full : ¬ (i = 0 ∧ j + 1 = c.length) := by
    rintro ⟨rfl, hj1⟩; apply hnotMem; rw [Walk.getVert_zero]
    refine c.mk_mem_edges_iff_exists.mpr ⟨j, hj, ?_⟩
    rw [hj1, Walk.getVert_length, Sym2.eq_swap]
  refine ⟨c.getVert j, Walk.cons hadj.symm s,
    (Walk.cons_isCycle_iff s hadj.symm).mpr ⟨hs_path, hnot_s⟩, ?_⟩
  rw [Walk.length_cons, hs_len]; omega

/-- A simple graph is acyclic if and only if it is both bipartite and chordal. -/
theorem isAcyclic_iff_isBipartite_and_isChordal :
    G.IsAcyclic ↔ G.IsBipartite ∧ G.IsChordal := by
  refine ⟨fun hG ↦ ⟨hG.isChordalBipartite.isBipartite, hG.isChordal⟩, fun ⟨hbip, hch⟩ ↦ ?_⟩
  by_contra hnac
  rw [not_isAcyclic_iff_exists_isCycle] at hnac
  classical
  let P (m : ℕ) : Prop := ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m
  have hex : ∃ m, P m := let ⟨u, c, hc⟩ := hnac; ⟨c.length, u, c, hc, rfl⟩
  obtain ⟨u, c, hc, hlen⟩ : P (Nat.find hex) := Nat.find_spec hex
  have hcl : c.IsChordless := by
    by_contra hnc
    obtain ⟨w, c', hc', hlt⟩ := exists_shorter_isCycle_of_not_isChordless hc hnc
    exact Nat.find_min hex (hlen ▸ hlt) ⟨w, c', hc', rfl⟩
  have h3 : c.length = 3 := isChordal_iff_forall_isChordless_length_eq_three.mp hch hc hcl
  have heven : Even c.length := (isBipartite_iff_forall_isCycle_even.mp hbip) c hc
  rw [h3] at heven
  exact absurd heven (by decide)

/-- A simple graph is acyclic (a forest) if and only if it is chordal bipartite and `C₄`-free. -/
theorem isAcyclic_iff_isChordalBipartite_and_cycleGraph_four_free :
    G.IsAcyclic ↔ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree (cycleGraph 4) := by
  refine ⟨fun hG ↦ ⟨hG.isChordalBipartite, ?_⟩, fun ⟨hcb, hc4⟩ ↦ ?_⟩
  · rw [isInducedSubgraphFree_iff]
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG.isChordal) 4 (le_refl 4)
  · refine isAcyclic_iff_isBipartite_and_isChordal.mpr ⟨hcb.isBipartite, ?_⟩
    rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    intro m hm
    rcases (by omega : m = 4 ∨ m = 5 ∨ 6 ≤ m) with rfl | rfl | hm6
    · exact (isInducedSubgraphFree_iff G (cycleGraph 4)).mp hc4
    · exact ⟨fun f ↦ hcb.isBipartite.isC3C5Free.2 ⟨f⟩⟩
    · exact hcb.isEmpty_cycleGraph_embedding hm6

end ChordalBipartite

/-! ### Centers of induced `P₅` and bipartite neighborhood comparability -/

section P5Center
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v` of `G` is a **`P₅`-center** if `v` is the central vertex `f 2` of an induced
`5`-vertex path `f : pathGraph 5 ↪g G`. -/
def IsP5Center (G : SimpleGraph V) (v : V) : Prop :=
  ∃ f : pathGraph 5 ↪g G, f 2 = v

lemma isP5Center_def (G : SimpleGraph V) (v : V) :
    G.IsP5Center v = ∃ f : pathGraph 5 ↪g G, f 2 = v :=
  propext Iff.rfl

@[simp, grind =]
theorem isP5Center_iff {v : V} :
    G.IsP5Center v ↔ ∃ f : pathGraph 5 ↪g G, f 2 = v := Iff.rfl

/-- Induced graph embeddings push `P₅`-centers forward. -/
theorem IsP5Center.of_embedding {v : V} (hv : G.IsP5Center v) (f : G ↪g H) :
    H.IsP5Center (f v) :=
  let ⟨g, hg⟩ := hv; ⟨f.comp g, by simp [hg]⟩

/-- Graph isomorphisms preserve and reflect `P₅`-centers. -/
theorem Iso.isP5Center_iff (e : G ≃g H) {v : V} :
    H.IsP5Center (e v) ↔ G.IsP5Center v :=
  ⟨fun h ↦ by simpa using h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- No vertex of a chain graph is the center of an induced `P₅`. -/
theorem IsChainGraph.not_isP5Center (hG : G.IsChainGraph) (v : V) : ¬ G.IsP5Center v :=
  fun ⟨f, _⟩ ↦ hG.isEmpty_twoK2Graph_embedding.false (f.comp twoK2GraphEmbeddingPathGraphFive)

/-- In a bipartite graph `G`, a vertex `v` is the center of an induced `P₅` if and only if `v` has
two neighbors `b₁, b₂` whose open neighborhoods are incomparable (witnessed by `a₁` adjacent to
`b₁` but not `b₂`, and `a₂` adjacent to `b₂` but not `b₁`). -/
theorem IsBipartite.isP5Center_iff_exists_incomparable_neighbors (hG : G.IsBipartite) {v : V} :
    G.IsP5Center v ↔ ∃ b₁ b₂ a₁ a₂ : V,
      G.Adj v b₁ ∧ G.Adj v b₂ ∧ G.Adj b₁ a₁ ∧ ¬ G.Adj b₂ a₁ ∧ G.Adj b₂ a₂ ∧ ¬ G.Adj b₁ a₂ := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f 1, f 3, f 0, f 4,
      f.map_adj_iff.mpr (by decide : (SimpleGraph.pathGraph 5).Adj 2 1),
      f.map_adj_iff.mpr (by decide : (SimpleGraph.pathGraph 5).Adj 2 3),
      f.map_adj_iff.mpr (by decide : (SimpleGraph.pathGraph 5).Adj 1 0),
      mt f.map_adj_iff.mp (by decide : ¬ (SimpleGraph.pathGraph 5).Adj 3 0),
      f.map_adj_iff.mpr (by decide : (SimpleGraph.pathGraph 5).Adj 3 4),
      mt f.map_adj_iff.mp (by decide : ¬ (SimpleGraph.pathGraph 5).Adj 1 4)⟩
  · rintro ⟨b₁, b₂, a₁, a₂, hvb₁, hvb₂, hb₁a₁, hnb₂a₁, hb₂a₂, hnb₁a₂⟩
    obtain ⟨c⟩ := hG
    have fin2_eq {x y z : Fin 2} (hxz : x ≠ z) (hyz : y ≠ z) : x = y := by
      have := x.isLt; have := y.isLt; have := z.isLt
      have hxz' : x.val ≠ z.val := fun h ↦ hxz (Fin.ext h)
      have hyz' : y.val ≠ z.val := fun h ↦ hyz (Fin.ext h)
      exact Fin.ext (by omega)
    have hca₁ : c a₁ = c v := fin2_eq (c.valid hb₁a₁).symm (c.valid hvb₁)
    have hca₂ : c a₂ = c v := fin2_eq (c.valid hb₂a₂).symm (c.valid hvb₂)
    have hcb : c b₁ = c b₂ := fin2_eq (c.valid hvb₁).symm (c.valid hvb₂).symm
    have hcvb₁ : c v ≠ c b₁ := c.valid hvb₁
    have hne_b₁b₂ : b₁ ≠ b₂ := fun h ↦ hnb₂a₁ (h ▸ hb₁a₁)
    have hne_a₁v : a₁ ≠ v := fun h ↦ hnb₂a₁ (h ▸ hvb₂.symm)
    have hne_a₂v : a₂ ≠ v := fun h ↦ hnb₁a₂ (h ▸ hvb₁.symm)
    have hne_a₁a₂ : a₁ ≠ a₂ := fun h ↦ hnb₁a₂ (h ▸ hb₁a₁)
    have hn_a₁v : ¬ G.Adj a₁ v := fun h ↦ c.valid h hca₁
    have hn_a₁a₂ : ¬ G.Adj a₁ a₂ := fun h ↦ c.valid h (hca₁.trans hca₂.symm)
    have hn_va₂ : ¬ G.Adj v a₂ := fun h ↦ c.valid h hca₂.symm
    have hn_b₁b₂ : ¬ G.Adj b₁ b₂ := fun h ↦ c.valid h hcb
    let g : Fin 5 → V
      | ⟨0, _⟩ => a₁
      | ⟨1, _⟩ => b₁
      | ⟨2, _⟩ => v
      | ⟨3, _⟩ => b₂
      | ⟨4, _⟩ => a₂
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      fin_cases i <;> fin_cases j <;> try exact absurd hlt (by decide)
      all_goals dsimp only [g] at hij
      · exact hcvb₁ (hca₁.symm.trans (congrArg c hij))
      · exact hne_a₁v hij
      · exact hcvb₁ ((hca₁.symm.trans (congrArg c hij)).trans hcb.symm)
      · exact hne_a₁a₂ hij
      · exact hcvb₁ (congrArg c hij).symm
      · exact hne_b₁b₂ hij
      · exact hcvb₁ ((congrArg c hij).trans hca₂).symm
      · exact hcvb₁ ((congrArg c hij).trans hcb.symm)
      · exact hne_a₂v hij.symm
      · exact hcvb₁ (hcb.trans ((congrArg c hij).trans hca₂)).symm
    refine ⟨⟨⟨g, hginj⟩, ?_⟩, rfl⟩
    have hn_a₁b₂ : ¬ G.Adj a₁ b₂ := mt Adj.symm hnb₂a₁
    have hn_a₂b₁ : ¬ G.Adj a₂ b₁ := mt Adj.symm hnb₁a₂
    have hn_va₁ : ¬ G.Adj v a₁ := mt Adj.symm hn_a₁v
    have hn_a₂a₁ : ¬ G.Adj a₂ a₁ := mt Adj.symm hn_a₁a₂
    have hn_a₂v : ¬ G.Adj a₂ v := mt Adj.symm hn_va₂
    have hn_b₂b₁ : ¬ G.Adj b₂ b₁ := mt Adj.symm hn_b₁b₂
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [Function.Embedding.coeFn_mk, g] <;>
      simp [SimpleGraph.pathGraph_adj, hb₁a₁, hb₁a₁.symm, hvb₁, hvb₁.symm, hvb₂, hvb₂.symm,
        hb₂a₂, hb₂a₂.symm, hnb₂a₁, hn_a₁b₂, hnb₁a₂, hn_a₂b₁,
        hn_a₁v, hn_va₁, hn_a₁a₂, hn_a₂a₁, hn_va₂, hn_a₂v, hn_b₁b₂, hn_b₂b₁]

/-- In a bipartite graph `G`, a vertex `v` is not the center of any induced `P₅` if and only if
the open neighborhoods of any two neighbors `b₁, b₂` of `v` are comparable under inclusion. -/
theorem IsBipartite.not_isP5Center_iff_nested_neighbors (hG : G.IsBipartite) {v : V} :
    ¬ G.IsP5Center v ↔ ∀ ⦃b₁ b₂ : V⦄, G.Adj v b₁ → G.Adj v b₂ →
      G.neighborSet b₁ ⊆ G.neighborSet b₂ ∨ G.neighborSet b₂ ⊆ G.neighborSet b₁ := by
  rw [IsBipartite.isP5Center_iff_exists_incomparable_neighbors hG]
  constructor
  · intro hn b₁ b₂ hvb₁ hvb₂
    by_contra! hncmp
    obtain ⟨a₁, ha₁₁, ha₁₂⟩ := Set.not_subset.mp hncmp.1
    obtain ⟨a₂, ha₂₂, ha₂₁⟩ := Set.not_subset.mp hncmp.2
    exact hn ⟨b₁, b₂, a₁, a₂, hvb₁, hvb₂, ha₁₁, ha₁₂, ha₂₂, ha₂₁⟩
  · rintro hnest ⟨b₁, b₂, a₁, a₂, hvb₁, hvb₂, hb₁a₁, hnb₂a₁, hb₂a₂, hnb₁a₂⟩
    rcases hnest hvb₁ hvb₂ with hsub | hsub
    · exact hnb₂a₁ (hsub hb₁a₁)
    · exact hnb₁a₂ (hsub hb₂a₂)

/-- If `G` is bipartite and `v` is not the center of an induced `P₅`, then the subgraph induced on
the union of the distance-`1` sphere `G.neighborSet v` and the distance-`2` sphere
`{u : V | u ≠ v ∧ ∃ b ∈ G.neighborSet v, G.Adj b u}` around `v` is a chain graph. -/
theorem IsBipartite.isChainGraph_sphere_one_two_of_not_isP5Center (hG : G.IsBipartite) {v : V}
    (hv : ¬ G.IsP5Center v) :
    (G.induce
      (G.neighborSet v ∪ {u : V | u ≠ v ∧ ∃ b ∈ G.neighborSet v, G.Adj b u})).IsChainGraph := by
  let S₁ : Set V := G.neighborSet v
  let S₂ : Set V := {u : V | u ≠ v ∧ ∃ b ∈ S₁, G.Adj b u}
  let S : Set V := S₁ ∪ S₂
  have fin2_eq {x y z : Fin 2} (hxz : x ≠ z) (hyz : y ≠ z) : x = y := by
    have := x.isLt; have := y.isLt; have := z.isLt
    have hxz' : x.val ≠ z.val := fun h ↦ hxz (Fin.ext h)
    have hyz' : y.val ≠ z.val := fun h ↦ hyz (Fin.ext h)
    exact Fin.ext (by omega)
  obtain ⟨c⟩ := hG
  have hcS₁ {b : V} (hb : b ∈ S₁) : c b ≠ c v := (c.valid hb).symm
  have hcS₂ {u : V} (hu : u ∈ S₂) : c u = c v := by
    obtain ⟨_, b, hb, hbu⟩ := hu
    exact fin2_eq (c.valid hbu).symm (c.valid hb)
  let U : Set S := {x | (x : V) ∈ S₁}
  let W : Set S := {x | (x : V) ∈ S₂}
  have hdisj : Disjoint U W := Set.disjoint_left.mpr fun x hxU hxW ↦ hcS₁ hxU (hcS₂ hxW)
  have huniv : U ∪ W = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ x.property
  have hbip : (G.induce S).IsBipartiteWith U W :=
    { disjoint := hdisj
      mem_of_adj := fun {x y} hxy ↦ by
        rcases x.property with hx₁ | hx₂ <;> rcases y.property with hy₁ | hy₂
        · exact absurd (fin2_eq (hcS₁ hx₁) (hcS₁ hy₁)) (c.valid hxy)
        · exact .inl ⟨hx₁, hy₂⟩
        · exact .inr ⟨hx₂, hy₁⟩
        · exact absurd ((hcS₂ hx₂).trans (hcS₂ hy₂).symm) (c.valid hxy) }
  have hnest := (IsBipartite.not_isP5Center_iff_nested_neighbors ⟨c⟩).mp hv
  refine isChainGraph_iff_exists_isNestedBipartition.mpr ⟨U, W,
    isNestedBipartition_of_left hbip huniv fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rcases hnest hx₁ hx₂ with hsub | hsub
  · exact .inl fun y hy ↦ hsub hy
  · exact .inr fun y hy ↦ hsub hy

end P5Center

/-! ### The Farber–Lubiw non-`P₅`-center theorem and sharpness -/

section NonP5Center

/-- **Side-Specific Farber–Lubiw Non-`P₅`-Center Theorem**: in any finite chordal bipartite graph
`G` with bipartition `G.IsBipartiteWith A B`, every nonempty side `A` contains at least one vertex
that is not the center of an induced `P₅` in `G`. -/
theorem IsChordalBipartite.exists_mem_not_isP5Center_of_isBipartiteWith {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordalBipartite) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hA : A.Nonempty) :
    ∃ a ∈ A, ¬ G.IsP5Center a := by
  classical
  by_cases hB : B.Nonempty
  · let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype B := Fintype.ofFinite B
    let rel : A → B → Bool := fun x y ↦ decide (G.Adj x.val y.val)
    obtain ⟨eR, eC, hDL⟩ := exists_isDoublyLexical_reindex rel
    let M : Fin (Fintype.card A) → Fin (Fintype.card B) → Bool := fun i j ↦ rel (eR i) (eC j)
    have hM (i : Fin (Fintype.card A)) (j : Fin (Fintype.card B)) :
        M i j = true ↔ G.Adj (eR i).val (eC j).val := decide_eq_true_iff
    have heR_inj : Function.Injective (fun i ↦ (eR i).val) :=
      Subtype.val_injective.comp eR.injective
    have heC_inj : Function.Injective (fun j ↦ (eC j).val) :=
      Subtype.val_injective.comp eC.injective
    have hrangeR : Set.range (fun i ↦ (eR i).val) ⊆ A := by rintro _ ⟨i, rfl⟩; exact (eR i).property
    have hrangeC : Set.range (fun j ↦ (eC j).val) ⊆ B := by rintro _ ⟨j, rfl⟩; exact (eC j).property
    have hdisj : Disjoint (Set.range fun i ↦ (eR i).val) (Set.range fun j ↦ (eC j).val) :=
      hbip.disjoint.mono hrangeR hrangeC
    have hindR : G.IsIndepSet (Set.range fun i ↦ (eR i).val) := fun _ hx _ hy _ hadj ↦
      Set.disjoint_left.mp hbip.disjoint (hrangeR hy) (hbip.mem_of_mem_adj (hrangeR hx) hadj)
    have hindC : G.IsIndepSet (Set.range fun j ↦ (eC j).val) := fun _ hx _ hy _ hadj ↦
      Set.disjoint_left.mp hbip.symm.disjoint (hrangeC hy)
        (hbip.symm.mem_of_mem_adj (hrangeC hx) hadj)
    have hnoΓ : ¬ HasGammaSubmatrix M :=
      not_hasGammaSubmatrix_of_isDoublyLexical hG heR_inj heC_inj hdisj hindR hindC hM hDL
    have hp : 0 < Fintype.card A := Fintype.card_pos_iff.mpr hA.to_subtype
    let i₀ : Fin (Fintype.card A) := ⟨0, hp⟩
    let a₀ : A := eR i₀
    refine ⟨a₀.val, a₀.property, fun hp5 ↦ ?_⟩
    obtain ⟨b₁, b₂, a₁, a₂, hvb₁, hvb₂, hb₁a₁, hnb₂a₁, hb₂a₂, hnb₁a₂⟩ :=
      (IsBipartite.isP5Center_iff_exists_incomparable_neighbors hG.isBipartite).mp hp5
    have hb₁B : b₁ ∈ B := hbip.mem_of_mem_adj a₀.property hvb₁
    have hb₂B : b₂ ∈ B := hbip.mem_of_mem_adj a₀.property hvb₂
    have ha₁A : a₁ ∈ A := hbip.symm.mem_of_mem_adj hb₁B hb₁a₁
    have ha₂A : a₂ ∈ A := hbip.symm.mem_of_mem_adj hb₂B hb₂a₂
    let j₁ : Fin (Fintype.card B) := eC.symm ⟨b₁, hb₁B⟩
    let j₂ : Fin (Fintype.card B) := eC.symm ⟨b₂, hb₂B⟩
    let r₁ : Fin (Fintype.card A) := eR.symm ⟨a₁, ha₁A⟩
    let r₂ : Fin (Fintype.card A) := eR.symm ⟨a₂, ha₂A⟩
    have hj₁_eq : (eC j₁).val = b₁ := congrArg Subtype.val (eC.apply_symm_apply _)
    have hj₂_eq : (eC j₂).val = b₂ := congrArg Subtype.val (eC.apply_symm_apply _)
    have hr₁_eq : (eR r₁).val = a₁ := congrArg Subtype.val (eR.apply_symm_apply _)
    have hr₂_eq : (eR r₂).val = a₂ := congrArg Subtype.val (eR.apply_symm_apply _)
    have h0_j1 : M i₀ j₁ = true := (hM i₀ j₁).mpr (hj₁_eq ▸ hvb₁)
    have h0_j2 : M i₀ j₂ = true := (hM i₀ j₂).mpr (hj₂_eq ▸ hvb₂)
    have hr1_j1 : M r₁ j₁ = true := (hM r₁ j₁).mpr (by rw [hr₁_eq, hj₁_eq]; exact hb₁a₁.symm)
    have hr1_j2 : M r₁ j₂ = false := Bool.eq_false_iff.mpr fun h ↦ by
      have hadj := (hM r₁ j₂).mp h; rw [hr₁_eq, hj₂_eq] at hadj; exact hnb₂a₁ hadj.symm
    have hr2_j2 : M r₂ j₂ = true := (hM r₂ j₂).mpr (by rw [hr₂_eq, hj₂_eq]; exact hb₂a₂.symm)
    have hr2_j1 : M r₂ j₁ = false := Bool.eq_false_iff.mpr fun h ↦ by
      have hadj := (hM r₂ j₁).mp h; rw [hr₂_eq, hj₁_eq] at hadj; exact hnb₁a₂ hadj.symm
    rcases lt_trichotomy j₁ j₂ with hj_lt | hj_eq | hj_gt
    · have hi_lt : i₀ < r₁ := by
        have hne : i₀ ≠ r₁ := fun h ↦ by rw [h, hr1_j2] at h0_j2; exact absurd h0_j2 (by decide)
        exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm))
      exact hnoΓ (hasGammaSubmatrix_iff.mpr
        ⟨i₀, r₁, j₁, j₂, hi_lt, hj_lt, h0_j1, h0_j2, hr1_j1, hr1_j2⟩)
    · rw [hj_eq, hr1_j2] at hr1_j1; exact absurd hr1_j1 (by decide)
    · have hi_lt : i₀ < r₂ := by
        have hne : i₀ ≠ r₂ := fun h ↦ by rw [h, hr2_j1] at h0_j1; exact absurd h0_j1 (by decide)
        exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm))
      exact hnoΓ (hasGammaSubmatrix_iff.mpr
        ⟨i₀, r₂, j₂, j₁, hi_lt, hj_gt, h0_j2, h0_j1, hr2_j2, hr2_j1⟩)
  · obtain ⟨a₀, ha₀⟩ := hA
    refine ⟨a₀, ha₀, fun ⟨f, hf⟩ ↦ hB ?_⟩
    exact ⟨f 3, hbip.mem_of_mem_adj ha₀
      (hf ▸ f.map_adj_iff.mpr (by decide : (SimpleGraph.pathGraph 5).Adj 2 3))⟩

/-- **Farber–Lubiw Non-`P₅`-Center Theorem**: every finite nonempty chordal bipartite simple graph
possesses at least one vertex that is not the center of an induced `P₅`. -/
theorem IsChordalBipartite.exists_not_isP5Center {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordalBipartite) :
    ∃ v : V, ¬ G.IsP5Center v := by
  obtain ⟨c⟩ := hG.isBipartite
  let A : Set V := {v | c v = 0}
  let B : Set V := {v | c v = 1}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hv0 hv1 ↦
    absurd ((hv0 : c v = 0).symm.trans (hv1 : c v = 1)) (by decide)
  have huniv : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
    have := (c v).isLt
    exact (by omega : (c v).val = 0 ∨ (c v).val = 1).imp Fin.ext Fin.ext
  have hbip : G.IsBipartiteWith A B :=
    { disjoint := hdisj
      mem_of_adj := fun {x y} hxy ↦ by
        rcases huniv x with hxA | hxB <;> rcases huniv y with hyA | hyB
        · exact absurd (hxA.trans hyA.symm) (c.valid hxy)
        · exact .inl ⟨hxA, hyB⟩
        · exact .inr ⟨hxB, hyA⟩
        · exact absurd (hxB.trans hyB.symm) (c.valid hxy) }
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rcases huniv v₀ with hvA | hvB
  · obtain ⟨a, _, ha⟩ := hG.exists_mem_not_isP5Center_of_isBipartiteWith hbip ⟨v₀, hvA⟩
    exact ⟨a, ha⟩
  · obtain ⟨b, _, hb⟩ := hG.exists_mem_not_isP5Center_of_isBipartiteWith hbip.symm ⟨v₀, hvB⟩
    exact ⟨b, hb⟩

/-- Every vertex of the bipartite graph `cycleGraph 6` is the center of an induced `P₅`, showing
that chordal bipartiteness cannot be relaxed to bipartiteness in
`SimpleGraph.IsChordalBipartite.exists_not_isP5Center`. -/
theorem forall_isP5Center_cycleGraph_six : ∀ v : Fin 6, (cycleGraph 6).IsP5Center v := by
  intro v
  fin_cases v <;>
    [ refine ⟨⟨⟨![4, 5, 0, 1, 2], by decide⟩, by decide⟩, rfl⟩;
      refine ⟨⟨⟨![5, 0, 1, 2, 3], by decide⟩, by decide⟩, rfl⟩;
      refine ⟨⟨⟨![0, 1, 2, 3, 4], by decide⟩, by decide⟩, rfl⟩;
      refine ⟨⟨⟨![1, 2, 3, 4, 5], by decide⟩, by decide⟩, rfl⟩;
      refine ⟨⟨⟨![2, 3, 4, 5, 0], by decide⟩, by decide⟩, rfl⟩;
      refine ⟨⟨⟨![3, 4, 5, 0, 1], by decide⟩, by decide⟩, rfl⟩ ]

end NonP5Center

end SimpleGraph
