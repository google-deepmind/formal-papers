module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Brandt
public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Maximal Triangle-Free Graphs, Edge Matchings, and Auxiliary Triangle Link Graphs

This module develops reusable extremal graph theory infrastructure for maximal clique-free and
maximal triangle-free graphs (bridging `PaperLib.SimpleGraph.IsMaximalTriangleFree` from
`PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Brandt` to
`SimpleGraph.IsMaximalCliqueFree 3`), maximum matching size on canonical
`SimpleGraph.IsMatchingSet` / `SimpleGraph.matchingFinsets`, and
auxiliary triangle link graphs on canonical `Mathlib` `SimpleGraph` carriers:

1. **Maximal clique-free and maximal triangle-free graphs**: `IsMaximalCliqueFree`, equivalence
   with `IsMaximalTriangleFree` (`isMaximalTriangleFree_iff_isMaximalCliqueFree_three`), finite
   extension existence (`CliqueFree.exists_le_isMaximalCliqueFree`), the finite families
   `maximalCliqueFreeFinset` and `maximalTriangleFreeFinset`, and the unique cross-edge
   observation for an edge whose endpoint has a unique neighbor in its part against an independent
   set.
2. **Matchings and maximum matching size**: `edgeMatchingVerts`, `HasMatchingOfSize`,
   `maxMatchingSize` (built directly on `SimpleGraph.IsMatchingSet` and
   `SimpleGraph.matchingFinsets`), bridge lemmas to `Subgraph.IsMatching`, monotonicity,
   isomorphism invariance, complement independence of maximum matching vertices, and the greedy
   edge bound `|E(G)| ≤ 2 * Δ(G) * ν(G)`.
3. **Auxiliary triangle link graph**: `triangleLinkGraph S A` on `A.edgeSet` (connecting two edges
   of `A` that complete a triangle with an edge of `S`), triangle-freeness of `triangleLinkGraph`
   when `S` and `A` are triangle-free, maximal independent set correspondence for maximal
   triangle-free extensions of `S` inside `S ⊔ A`, and the resulting `misCount` upper bounds for
   `maximalTriangleFreeSubgraphsContaining` and `maximalTriangleFreeExtensionsIn`.
4. **Cartesian products and bipartite link-graph isomorphisms**: triangle-freeness of `G □ H`,
   `misCount` formulas for `G □ ⊥`, `⊥ □ H`, and `G □ H` vs `H □ G`, the exact edge count of
   `G □ H`, the canonical graph isomorphism
   `triangleLinkGraph G ((⊤ : SimpleGraph V).between X Y) ≃g (G.induce X) □ (G.induce Y)` (and its
   `S ⊔ T` specialization), and the resulting extension count bound by
   `((S.induce X) □ (T.induce Y)).misCount`.
5. **Non-vacuity and non-tautology witnesses** on `Fin 3`, `Fin 4`, and `Fin 5`.

## Main declarations

- `SimpleGraph.IsMaximalCliqueFree`, `SimpleGraph.isMaximalCliqueFree_def`,
  `SimpleGraph.isMaximalCliqueFree_iff`, `SimpleGraph.CliqueFree.exists_le_isMaximalCliqueFree`,
  `SimpleGraph.isMaximalTriangleFree_iff_isMaximalCliqueFree_three`,
  `SimpleGraph.maximalCliqueFreeFinset`, `SimpleGraph.maximalTriangleFreeFinset`,
  `SimpleGraph.IsMaximalTriangleFree.adj_iff_not_adj_of_unique_neighbor_of_isIndepSet`,
  `SimpleGraph.IsMaximalTriangleFree.xor_adj_of_unique_neighbor_of_isIndepSet`.
- `SimpleGraph.edgeMatchingVerts`, `SimpleGraph.IsMatchingSet.card_edgeMatchingVerts`,
  `SimpleGraph.HasMatchingOfSize`, `SimpleGraph.maxMatchingSize`,
  `SimpleGraph.maxMatchingSize_mono`, `SimpleGraph.maxMatchingSize_congr`,
  `SimpleGraph.two_mul_maxMatchingSize_le_card`,
  `SimpleGraph.isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize`,
  `SimpleGraph.card_edgeFinset_le_two_mul_maxDegree_mul_maxMatchingSize`.
- `SimpleGraph.triangleLinkGraph`, `SimpleGraph.triangleLinkGraph_adj_iff`,
  `SimpleGraph.triangleLinkGraph_cliqueFree_three`,
  `SimpleGraph.isIndepSet_triangleLinkGraph_of_cliqueFree_three`,
  `SimpleGraph.maximal_isIndepSet_triangleLinkGraph_of_maximal`,
  `SimpleGraph.maximalTriangleFreeSubgraphsContaining`,
  `SimpleGraph.maximalTriangleFreeExtensionsIn`,
  `SimpleGraph.card_maximalTriangleFreeSubgraphsContaining_le_misCount`,
  `SimpleGraph.card_maximalTriangleFreeExtensionsIn_le_misCount`.
- `SimpleGraph.CliqueFree.boxProd_three`, `SimpleGraph.misCount_boxProd_comm`,
  `SimpleGraph.misCount_boxProd_bot_right`, `SimpleGraph.misCount_boxProd_bot_left`,
  `SimpleGraph.card_edgeFinset_boxProd`, `SimpleGraph.between_top_cliqueFree_three`,
  `SimpleGraph.between_top_adj_iff_of_disjoint`,
  `SimpleGraph.triangleLinkGraphBetweenTopIso`, `SimpleGraph.triangleLinkGraphSupBetweenTopIso`,
  `SimpleGraph.misCount_triangleLinkGraph_between_top`,
  `SimpleGraph.misCount_triangleLinkGraph_sup_between_top`,
  `SimpleGraph.card_maximalTriangleFreeSubgraphsContaining_between_top_le_misCount_boxProd`,
  `SimpleGraph.card_maximalTriangleFreeExtensionsIn_between_top_le_misCount_boxProd`.
-/

@[expose] public section

namespace SimpleGraph

private lemma cliqueFree_three_iff_forall_not_adj {V : Type*} {G : SimpleGraph V} :
    G.CliqueFree 3 ↔ ∀ u v w : V, G.Adj u v → G.Adj u w → ¬ G.Adj v w := by
  classical
  constructor
  · intro h u v w huv huw hvw
    exact h {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
  · intro h s hs
    obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
    exact h u v w huv huw hvw

private lemma maximal_isIndepSet_coe_iff_aux {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    Maximal G.IsIndepSet (S : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ ∀ x, x ∉ S → ∃ y ∈ S, G.Adj y x := by
  rw [isMaximalIndepSet_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun x hx ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hins : G.IsIndepSet (insert x (S : Set V)) := by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact fun h ↦ hno b hb h.symm
      · exact hno a ha
      · exact hS ha hb hab
    exact hx (hmax (insert x (S : Set V)) hins (Set.subset_insert x _) (Set.mem_insert x _))
  · rintro ⟨hS, hdom⟩
    refine ⟨hS, fun T hT hST x hxT ↦ ?_⟩
    by_contra hxS
    obtain ⟨y, hyS, hyx⟩ := hdom x hxS
    exact hT (hST hyS) hxT hyx.ne hyx

private lemma exists_common_neighbor_of_is3Clique_sup_edge {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {u v : V} {s : Finset V}
    (hs : (G ⊔ edge u v).IsNClique 3 s) :
    ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  have aux : ∀ {x y z : V}, (edge u v).Adj x y → (G ⊔ edge u v).Adj x z →
      (G ⊔ edge u v).Adj y z → ∃ w : V, G.Adj u w ∧ G.Adj v w := by
    intro x y z hxy hxz hyz
    have hxy' := ((edge_adj (s := u) (t := v) x y).mp hxy).1
    have hxzG : G.Adj x z := hxz.resolve_right fun h ↦ by
      have h' := ((edge_adj (s := u) (t := v) x z).mp h).1
      rcases hxy' with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩ <;> rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hyz.ne (hyv.trans h2.symm)
      · exact hxz.ne (hxu.trans h2.symm)
      · exact hxz.ne (hxv.trans h2.symm)
      · exact hyz.ne (hyu.trans h2.symm)
    have hyzG : G.Adj y z := hyz.resolve_right fun h ↦ by
      have h' := ((edge_adj (s := u) (t := v) y z).mp h).1
      rcases hxy' with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩ <;> rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hyz.ne (hyv.trans h2.symm)
      · exact hxz.ne (hxu.trans h2.symm)
      · exact hxz.ne (hxv.trans h2.symm)
      · exact hyz.ne (hyu.trans h2.symm)
    rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, hxzG, hyzG⟩
    · exact ⟨z, hyzG, hxzG⟩
  rcases hab with habG | habE
  · rcases hac with hacG | hacE
    · rcases hbc with hbcG | hbcE
      · exact (cliqueFree_three_iff_forall_not_adj.mp hG a b c habG hacG hbcG).elim
      · exact aux hbcE (Or.inl habG.symm) (Or.inl hacG.symm)
    · exact aux hacE (Or.inl habG) hbc.symm
  · exact aux habE hac hbc

/-! ### 1. Maximal Clique-Free and Maximal Triangle-Free Graphs -/

section MaximalCliqueFree

variable {V : Type*}

/-- A simple graph `G` is *maximal `K_n`-free* if it is `CliqueFree n` and no strictly larger
simple graph on the same vertex type is `CliqueFree n`. -/
def IsMaximalCliqueFree (n : ℕ) (G : SimpleGraph V) : Prop :=
  Maximal (fun H : SimpleGraph V ↦ H.CliqueFree n) G

theorem isMaximalCliqueFree_def (n : ℕ) (G : SimpleGraph V) :
    G.IsMaximalCliqueFree n ↔ Maximal (fun H : SimpleGraph V ↦ H.CliqueFree n) G :=
  Iff.rfl

@[simp, grind =]
theorem isMaximalCliqueFree_iff {n : ℕ} {G : SimpleGraph V} :
    G.IsMaximalCliqueFree n ↔
      G.CliqueFree n ∧ ∀ H : SimpleGraph V, H.CliqueFree n → G ≤ H → H ≤ G :=
  Iff.rfl

/-- Every maximal `K_n`-free graph is `K_n`-free. -/
theorem IsMaximalCliqueFree.cliqueFree {n : ℕ} {G : SimpleGraph V}
    (h : G.IsMaximalCliqueFree n) : G.CliqueFree n :=
  h.prop

/-- Any `K_n`-free supergraph of a maximal `K_n`-free graph equals it. -/
theorem IsMaximalCliqueFree.eq_of_le {n : ℕ} {G H : SimpleGraph V}
    (hG : G.IsMaximalCliqueFree n) (hH : H.CliqueFree n) (hle : G ≤ H) : G = H :=
  le_antisymm hle (hG.le_of_ge hH hle)

/-- A globally maximal `K_n`-free graph `G` sandwiched between `S` and `U` is maximal among
`K_n`-free subgraphs of `U` containing `S`. -/
theorem IsMaximalCliqueFree.maximal_between {n : ℕ} {S U G : SimpleGraph V}
    (hG : G.IsMaximalCliqueFree n) (hSG : S ≤ G) (hGU : G ≤ U) :
    Maximal (fun H : SimpleGraph V ↦ S ≤ H ∧ H ≤ U ∧ H.CliqueFree n) G :=
  ⟨⟨hSG, hGU, hG.cliqueFree⟩, fun _ hH hle ↦ hG.le_of_ge hH.2.2 hle⟩

/-- Adding any missing edge to a maximal `K_n`-free graph creates an `n`-clique. -/
theorem IsMaximalCliqueFree.exists_isNClique_sup_edge {n : ℕ} {G : SimpleGraph V}
    (hG : G.IsMaximalCliqueFree n) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ s : Finset V, (G ⊔ edge u v).IsNClique n s := by
  by_contra hcf
  push Not at hcf
  have hle : G ⊔ edge u v ≤ G := hG.le_of_ge hcf le_sup_left
  exact hnadj (hle (Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)))

/-- Every `K_n`-free graph on a finite vertex type extends to a maximal `K_n`-free graph. -/
theorem CliqueFree.exists_le_isMaximalCliqueFree [Finite V] {n : ℕ} {G : SimpleGraph V}
    (hG : G.CliqueFree n) : ∃ H : SimpleGraph V, G ≤ H ∧ H.IsMaximalCliqueFree n := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let F : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ G ≤ H ∧ H.CliqueFree n
  have hGmem : G ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hG⟩
  obtain ⟨H, hHmem, hHmax⟩ :=
    Finset.exists_max_image F (fun K : SimpleGraph V ↦ K.edgeFinset.card) ⟨G, hGmem⟩
  rcases Finset.mem_filter.mp hHmem with ⟨-, hGH, hHcf⟩
  refine ⟨H, hGH, hHcf, fun K hKcf hHK ↦ ?_⟩
  have hKmem : K ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGH.trans hHK, hKcf⟩
  have hsub : H.edgeFinset ⊆ K.edgeFinset := edgeFinset_mono hHK
  have hcard : K.edgeFinset.card ≤ H.edgeFinset.card := hHmax K hKmem
  have heq : H.edgeFinset = K.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard
  intro u v huv
  have hmem : s(u, v) ∈ H.edgeFinset := heq ▸ (K.mem_edgeFinset.mpr huv)
  exact H.mem_edgeFinset.mp hmem

/-- A simple graph is maximal triangle-free (in the common-neighbor sense of
`PaperLib.SimpleGraph.IsMaximalTriangleFree`) if and only if it is maximal `K_3`-free. -/
theorem isMaximalTriangleFree_iff_isMaximalCliqueFree_three {G : SimpleGraph V} :
    PaperLib.SimpleGraph.IsMaximalTriangleFree G ↔ G.IsMaximalCliqueFree 3 := by
  rw [PaperLib.SimpleGraph.isMaximalTriangleFree_iff]
  constructor
  · rintro ⟨hcf, hcn⟩
    refine ⟨hcf, fun H hHcf hGH u v huv ↦ ?_⟩
    by_contra hnadj
    obtain ⟨w, huw, hvw⟩ := hcn u v huv.ne hnadj
    exact cliqueFree_three_iff_forall_not_adj.mp hHcf u v w huv (hGH huw) (hGH hvw)
  · intro hG
    refine ⟨hG.cliqueFree, fun u v hne hnadj ↦ ?_⟩
    obtain ⟨s, hs⟩ := IsMaximalCliqueFree.exists_isNClique_sup_edge hG hne hnadj
    exact exists_common_neighbor_of_is3Clique_sup_edge hG.cliqueFree hs

/-- Every maximal triangle-free graph is triangle-free. -/
theorem IsMaximalTriangleFree.cliqueFree {G : SimpleGraph V}
    (h : PaperLib.SimpleGraph.IsMaximalTriangleFree G) : G.CliqueFree 3 :=
  (PaperLib.SimpleGraph.isMaximalTriangleFree_iff.mp h).1

/-- Any triangle-free supergraph of a maximal triangle-free graph equals it. -/
theorem IsMaximalTriangleFree.eq_of_le {G H : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMaximalTriangleFree G) (hH : H.CliqueFree 3) (hle : G ≤ H) :
    G = H :=
  IsMaximalCliqueFree.eq_of_le (isMaximalTriangleFree_iff_isMaximalCliqueFree_three.mp hG) hH hle

/-- In a maximal triangle-free graph, every pair of distinct non-adjacent vertices shares a common
neighbor. -/
theorem IsMaximalTriangleFree.exists_common_neighbor_of_not_adj {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMaximalTriangleFree G) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    ∃ w : V, G.Adj u w ∧ G.Adj v w :=
  (PaperLib.SimpleGraph.isMaximalTriangleFree_iff.mp hG).2 u v hne hnadj

/-- In a maximal triangle-free graph, two distinct vertices are non-adjacent iff they have a
common neighbor. -/
theorem IsMaximalTriangleFree.not_adj_iff_exists_common_neighbor {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMaximalTriangleFree G) {u v : V} (hne : u ≠ v) :
    ¬ G.Adj u v ↔ ∃ w : V, G.Adj u w ∧ G.Adj v w :=
  ⟨IsMaximalTriangleFree.exists_common_neighbor_of_not_adj hG hne, fun ⟨w, huw, hvw⟩ huv ↦
    cliqueFree_three_iff_forall_not_adj.mp
      (IsMaximalTriangleFree.cliqueFree hG) u v w huv huw hvw⟩

/-- Every triangle-free graph on a finite vertex type extends to a maximal triangle-free graph. -/
theorem CliqueFree.exists_le_isMaximalTriangleFree [Finite V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ PaperLib.SimpleGraph.IsMaximalTriangleFree H :=
  PaperLib.SimpleGraph.exists_maximal_cliqueFree_three_le hG

/-- The finset of all maximal `K_n`-free simple graphs on a finite vertex type `V`. -/
noncomputable def maximalCliqueFreeFinset (V : Type*) [Finite V] (n : ℕ) :
    Finset (SimpleGraph V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun G : SimpleGraph V ↦ G.IsMaximalCliqueFree n

theorem maximalCliqueFreeFinset_def (V : Type*) [Finite V] [Fintype (SimpleGraph V)] (n : ℕ)
    [DecidablePred fun G : SimpleGraph V ↦ G.IsMaximalCliqueFree n] :
    maximalCliqueFreeFinset V n =
      Finset.univ.filter fun G : SimpleGraph V ↦ G.IsMaximalCliqueFree n := by
  classical
  ext G
  simp [maximalCliqueFreeFinset]

@[simp, grind =]
theorem mem_maximalCliqueFreeFinset_iff [Finite V] {n : ℕ} {G : SimpleGraph V} :
    G ∈ maximalCliqueFreeFinset V n ↔ G.IsMaximalCliqueFree n := by
  classical
  simp [maximalCliqueFreeFinset]

/-- For `2 ≤ n`, every finite vertex type supports at least one maximal `K_n`-free graph. -/
theorem maximalCliqueFreeFinset_nonempty (V : Type*) [Finite V] {n : ℕ} (hn : 2 ≤ n) :
    (maximalCliqueFreeFinset V n).Nonempty := by
  obtain ⟨H, -, hH⟩ := (cliqueFree_bot (α := V) hn).exists_le_isMaximalCliqueFree
  exact ⟨H, mem_maximalCliqueFreeFinset_iff.mpr hH⟩

/-- The finset of all maximal triangle-free simple graphs on a finite vertex type `V`. -/
noncomputable def maximalTriangleFreeFinset (V : Type*) [Finite V] :
    Finset (SimpleGraph V) :=
  maximalCliqueFreeFinset V 3

theorem maximalTriangleFreeFinset_def (V : Type*) [Finite V] :
    maximalTriangleFreeFinset V = maximalCliqueFreeFinset V 3 :=
  rfl

@[simp, grind =]
theorem mem_maximalTriangleFreeFinset_iff [Finite V] {G : SimpleGraph V} :
    G ∈ maximalTriangleFreeFinset V ↔ PaperLib.SimpleGraph.IsMaximalTriangleFree G :=
  mem_maximalCliqueFreeFinset_iff.trans isMaximalTriangleFree_iff_isMaximalCliqueFree_three.symm

/-- Every finite vertex type supports at least one maximal triangle-free graph. -/
theorem maximalTriangleFreeFinset_nonempty (V : Type*) [Finite V] :
    (maximalTriangleFreeFinset V).Nonempty :=
  maximalCliqueFreeFinset_nonempty V (by omega)

/-- **Unique cross-edge observation.** In a maximal triangle-free graph `G` whose vertex set is
covered by disjoint sets `X` and `Y` with `Y` independent, if `u₁ ∈ X` is adjacent to `u₂` and
has no other neighbor in `X`, then every vertex `y ∈ Y` is adjacent to `u₁` if and only if it is
not adjacent to `u₂`. -/
theorem IsMaximalTriangleFree.adj_iff_not_adj_of_unique_neighbor_of_isIndepSet
    {G : SimpleGraph V} (hG : PaperLib.SimpleGraph.IsMaximalTriangleFree G) {X Y : Set V}
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ) (hY : G.IsIndepSet Y)
    {u₁ u₂ y : V} (hu₁ : u₁ ∈ X) (hu₁₂ : G.Adj u₁ u₂)
    (huniq : ∀ x ∈ X, G.Adj u₁ x → x = u₂) (hy : y ∈ Y) :
    G.Adj u₁ y ↔ ¬ G.Adj u₂ y := by
  constructor
  · intro hu₁y hu₂y
    exact cliqueFree_three_iff_forall_not_adj.mp
      (IsMaximalTriangleFree.cliqueFree hG) u₁ u₂ y hu₁₂ hu₁y hu₂y
  · intro hnu₂y
    by_contra hnu₁y
    have hne : u₁ ≠ y := fun h ↦ Set.disjoint_left.mp hdisj hu₁ (h ▸ hy)
    obtain ⟨w, hu₁w, hyw⟩ :=
      IsMaximalTriangleFree.exists_common_neighbor_of_not_adj hG hne hnu₁y
    have hw : w ∈ X ∨ w ∈ Y := by
      have : w ∈ X ∪ Y := hcov.symm ▸ Set.mem_univ w
      exact this
    rcases hw with hwX | hwY
    · exact hnu₂y (huniq w hwX hu₁w ▸ hyw.symm)
    · exact hY hy hwY hyw.ne hyw

/-- Exclusive-or form of the unique cross-edge observation: every `y ∈ Y` is adjacent to exactly
one of the endpoints `u₁, u₂` of an isolated matching edge in `X`. -/
theorem IsMaximalTriangleFree.xor_adj_of_unique_neighbor_of_isIndepSet
    {G : SimpleGraph V} (hG : PaperLib.SimpleGraph.IsMaximalTriangleFree G) {X Y : Set V}
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ) (hY : G.IsIndepSet Y)
    {u₁ u₂ y : V} (hu₁ : u₁ ∈ X) (hu₁₂ : G.Adj u₁ u₂)
    (huniq : ∀ x ∈ X, G.Adj u₁ x → x = u₂) (hy : y ∈ Y) :
    Xor (G.Adj u₁ y) (G.Adj u₂ y) := by
  have hiff :=
    IsMaximalTriangleFree.adj_iff_not_adj_of_unique_neighbor_of_isIndepSet
      hG hdisj hcov hY hu₁ hu₁₂ huniq hy
  by_cases h : G.Adj u₁ y
  · exact Or.inl ⟨h, hiff.mp h⟩
  · exact Or.inr ⟨not_not.mp (fun h' ↦ h (hiff.mpr h')), h⟩

end MaximalCliqueFree

/-! ### 2. Matchings and Maximum Matching Size -/

section Matchings

variable {V W : Type*}

/-- Two edges in a matching set sharing a vertex must be equal. -/
theorem IsMatchingSet.eq_of_mem {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hM.2 he₁ he₂ hne) hv₁ hv₂

/-- No element of a matching set is a diagonal pair. -/
theorem IsMatchingSet.not_isDiag {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {e : Sym2 V} (he : e ∈ M) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (hM.1 he)

/-- Every matching set of `G` induces a matching subgraph in the sense of `Subgraph.IsMatching`. -/
theorem IsMatchingSet.exists_subgraph_isMatching {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) :
    ∃ S : G.Subgraph, S.IsMatching ∧ S.edgeSet = M := by
  let S : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ M, v ∈ e}
      Adj := fun u v ↦ s(u, v) ∈ M
      adj_sub := fun huv ↦ hM.1 huv
      edge_vert := fun huv ↦ ⟨s(_, _), huv, Sym2.mem_mk_left _ _⟩
      symm := ⟨fun _ _ huv ↦ by rwa [Sym2.eq_swap]⟩ }
  refine ⟨S, ?_, ?_⟩
  · rintro v ⟨e, heM, hve⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · refine ⟨b, heM, fun w hvw ↦ ?_⟩
      have heq := hM.eq_of_mem hvw heM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hM.not_isDiag heM (Sym2.mk_isDiag_iff.mpr rfl)).elim
    · refine ⟨a, by simpa [S, Sym2.eq_swap] using heM, fun w hvw ↦ ?_⟩
      have heq := hM.eq_of_mem hvw heM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact (hM.not_isDiag heM (Sym2.mk_isDiag_iff.mpr rfl)).elim
      · rfl
  · ext e
    induction e using Sym2.ind with | _ u v =>
    rfl

/-- The edge set of any `Subgraph.IsMatching` is a matching set of `G`. -/
theorem Subgraph.IsMatching.isMatchingSet_edgeSet {G : SimpleGraph V} {S : G.Subgraph}
    (hS : S.IsMatching) : G.IsMatchingSet S.edgeSet := by
  refine ⟨S.edgeSet_subset, ?_⟩
  intro e₁ he₁ e₂ he₂ hne
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have hadj₁ : S.Adj a₁ b₁ := he₁
  have hadj₂ : S.Adj a₂ b₂ := he₂
  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
  · exact hne (congrArg (s(v, ·)) (hS.eq_of_adj_left hadj₁ hadj₂))
  · exact hne (by rw [Sym2.eq_swap]; exact congrArg (s(·, v)) (hS.eq_of_adj_left hadj₁ hadj₂.symm))
  · exact hne (by rw [Sym2.eq_swap]; exact congrArg (s(v, ·)) (hS.eq_of_adj_left hadj₁.symm hadj₂))
  · exact hne (congrArg (s(·, v)) (hS.eq_of_adj_right hadj₁ hadj₂))

/-- The finset of vertices incident to at least one edge in `M`. -/
def edgeMatchingVerts [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

theorem edgeMatchingVerts_def [DecidableEq V] (M : Finset (Sym2 V)) :
    edgeMatchingVerts M = M.biUnion Sym2.toFinset :=
  rfl

@[simp, grind =]
theorem mem_edgeMatchingVerts_iff [DecidableEq V] {M : Finset (Sym2 V)} {v : V} :
    v ∈ edgeMatchingVerts M ↔ ∃ e ∈ M, v ∈ e := by
  simp [edgeMatchingVerts, Sym2.mem_toFinset]

/-- The vertices covered by a finite matching `M` have cardinality `2 * M.card`. -/
theorem IsMatchingSet.card_edgeMatchingVerts [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    (edgeMatchingVerts M).card = 2 * M.card := by
  rw [edgeMatchingVerts_def, Finset.card_biUnion]
  · calc
      ∑ e ∈ M, e.toFinset.card = ∑ _e ∈ M, 2 :=
        Finset.sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag e (hM.not_isDiag he)
      _ = 2 * M.card := by simp [mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      Set.disjoint_left.mp (hM.2 he₁ he₂ hne) (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)

/-- Every finite matching of a finite graph has size at most half the number of vertices. -/
theorem IsMatchingSet.two_mul_card_le_card [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    2 * M.card ≤ Fintype.card V := by
  classical
  rw [← hM.card_edgeMatchingVerts]
  exact Finset.card_le_univ _

/-- `G.HasMatchingOfSize k` asserts that `G` admits a finite matching of cardinality `k`. -/
def HasMatchingOfSize (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = k

theorem hasMatchingOfSize_def (G : SimpleGraph V) (k : ℕ) :
    G.HasMatchingOfSize k ↔
      ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = k :=
  Iff.rfl

@[simp, grind =]
theorem hasMatchingOfSize_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasMatchingOfSize k ↔
      ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = k :=
  Iff.rfl

/-- Every graph has a matching of size `0`. -/
theorem hasMatchingOfSize_zero (G : SimpleGraph V) : G.HasMatchingOfSize 0 :=
  ⟨∅, by simp, Finset.card_empty⟩

/-- If `G` has a matching of size `k` and `j ≤ k`, then `G` has a matching of size `j`. -/
theorem HasMatchingOfSize.mono_size {G : SimpleGraph V} {j k : ℕ}
    (h : G.HasMatchingOfSize k) (hjk : j ≤ k) : G.HasMatchingOfSize j := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨N, hNM, hNcard⟩ := Finset.exists_subset_card_eq hjk
  exact ⟨N, hM.mono (Finset.coe_subset.mpr hNM), hNcard⟩

/-- `HasMatchingOfSize` is monotone in the graph order. -/
theorem HasMatchingOfSize.mono_graph {G H : SimpleGraph V} {k : ℕ}
    (hle : G ≤ H) (h : G.HasMatchingOfSize k) : H.HasMatchingOfSize k := by
  obtain ⟨M, hM, hcard⟩ := h
  exact ⟨M, hM.of_le hle, hcard⟩

/-- The maximum cardinality `ν(G)` of a matching of a finite simple graph `G`. -/
noncomputable def maxMatchingSize [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.matchingFinsets.sup Finset.card

theorem maxMatchingSize_def [Fintype V] (G : SimpleGraph V) :
    G.maxMatchingSize = G.matchingFinsets.sup Finset.card :=
  rfl

/-- Every finite simple graph achieves its `maxMatchingSize`. -/
theorem exists_isMatchingSet_card_eq_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize := by
  obtain ⟨M, hM, hsup⟩ :=
    Finset.exists_mem_eq_sup G.matchingFinsets ⟨∅, G.empty_mem_matchingFinsets⟩ Finset.card
  exact ⟨M, (G.mem_matchingFinsets M).mp hM, hsup.symm⟩

/-- Every finite simple graph has a matching of size `G.maxMatchingSize`. -/
theorem hasMatchingOfSize_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    G.HasMatchingOfSize G.maxMatchingSize :=
  G.exists_isMatchingSet_card_eq_maxMatchingSize

/-- Every matching of a finite graph has size at most `G.maxMatchingSize`. -/
theorem IsMatchingSet.card_le_maxMatchingSize [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    M.card ≤ G.maxMatchingSize :=
  Finset.le_sup (f := Finset.card) ((G.mem_matchingFinsets M).mpr hM)

/-- If `G` has a matching of size `k`, then `k ≤ G.maxMatchingSize`. -/
theorem le_maxMatchingSize_of_hasMatchingOfSize [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasMatchingOfSize k) : k ≤ G.maxMatchingSize := by
  obtain ⟨M, hM, rfl⟩ := h
  exact hM.card_le_maxMatchingSize

/-- A finite graph has a matching of size `k` if and only if `k ≤ G.maxMatchingSize`. -/
theorem hasMatchingOfSize_iff_le_maxMatchingSize [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasMatchingOfSize k ↔ k ≤ G.maxMatchingSize :=
  ⟨le_maxMatchingSize_of_hasMatchingOfSize, G.hasMatchingOfSize_maxMatchingSize.mono_size⟩

/-- `G.maxMatchingSize ≤ k` iff every matching finset of `G` has cardinality at most `k`. -/
theorem maxMatchingSize_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.maxMatchingSize ≤ k ↔
      ∀ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) → M.card ≤ k := by
  simp only [maxMatchingSize_def, Finset.sup_le_iff, mem_matchingFinsets]

/-- `maxMatchingSize` is monotone under the subgraph order. -/
theorem maxMatchingSize_mono [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    G.maxMatchingSize ≤ H.maxMatchingSize :=
  le_maxMatchingSize_of_hasMatchingOfSize (G.hasMatchingOfSize_maxMatchingSize.mono_graph hle)

/-- Isomorphic finite graphs have the same maximum matching size. -/
theorem maxMatchingSize_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maxMatchingSize = H.maxMatchingSize := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    let N := e.matchingFinsetsEquiv ⟨M, (G.mem_matchingFinsets M).mpr hM⟩
    have hNcard : N.val.card = M.card := Finset.card_map _
    exact hcard ▸ hNcard ▸ ((H.mem_matchingFinsets N.val).mp N.property).card_le_maxMatchingSize
  · obtain ⟨M, hM, hcard⟩ := H.exists_isMatchingSet_card_eq_maxMatchingSize
    let N := e.symm.matchingFinsetsEquiv ⟨M, (H.mem_matchingFinsets M).mpr hM⟩
    have hNcard : N.val.card = M.card := Finset.card_map _
    exact hcard ▸ hNcard ▸ ((G.mem_matchingFinsets N.val).mp N.property).card_le_maxMatchingSize

/-- Twice the maximum matching size is at most the number of vertices. -/
theorem two_mul_maxMatchingSize_le_card [Fintype V] (G : SimpleGraph V) :
    2 * G.maxMatchingSize ≤ Fintype.card V := by
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  exact hcard ▸ hM.two_mul_card_le_card

/-- Deleting the vertices covered by a maximum matching leaves an independent set. -/
theorem isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hcard : M.card = G.maxMatchingSize) :
    G.IsIndepSet (edgeMatchingVerts M : Set V)ᶜ := by
  intro u hu v hv _ huv
  have hnotmem : s(u, v) ∉ M := fun hmem ↦
    hu (Finset.mem_coe.mpr (mem_edgeMatchingVerts_iff.mpr ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩))
  have hins : G.IsMatchingSet ((insert s(u, v) M : Finset (Sym2 V)) : Set (Sym2 V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heM
      · exact huv
      · exact hM.1 heM
    · intro e₁ he₁ e₂ he₂ hne
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | he₁M <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | he₂M
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
        · exact hu (Finset.mem_coe.mpr (mem_edgeMatchingVerts_iff.mpr ⟨e₂, he₂M, hw₂⟩))
        · exact hv (Finset.mem_coe.mpr (mem_edgeMatchingVerts_iff.mpr ⟨e₂, he₂M, hw₂⟩))
      · rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
        · exact hu (Finset.mem_coe.mpr (mem_edgeMatchingVerts_iff.mpr ⟨e₁, he₁M, hw₁⟩))
        · exact hv (Finset.mem_coe.mpr (mem_edgeMatchingVerts_iff.mpr ⟨e₁, he₁M, hw₁⟩))
      · exact Set.disjoint_left.mp (hM.2 he₁M he₂M hne) hw₁ hw₂
  have hle := hins.card_le_maxMatchingSize
  rw [Finset.card_insert_of_notMem hnotmem, hcard] at hle
  omega

/-- Every finite graph has at most `2 * Δ(G) * ν(G)` edges. -/
theorem card_edgeFinset_le_two_mul_maxDegree_mul_maxMatchingSize [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ 2 * G.maxDegree * G.maxMatchingSize := by
  classical
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have hind := isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hcard
  have hsub : G.edgeFinset ⊆ (edgeMatchingVerts M).biUnion (fun v ↦ G.incidenceFinset v) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    by_cases hu : u ∈ edgeMatchingVerts M
    · exact Finset.mem_biUnion.mpr ⟨u, hu, G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_left u v⟩⟩
    · by_cases hv : v ∈ edgeMatchingVerts M
      · exact Finset.mem_biUnion.mpr ⟨v, hv, G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_right u v⟩⟩
      · exact (hind hu hv huv.ne huv).elim
  calc
    G.edgeFinset.card ≤ ((edgeMatchingVerts M).biUnion (fun v ↦ G.incidenceFinset v)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ edgeMatchingVerts M, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ edgeMatchingVerts M, G.degree v :=
      Finset.sum_congr rfl fun v _ ↦ G.card_incidenceFinset_eq_degree v
    _ ≤ ∑ _v ∈ edgeMatchingVerts M, G.maxDegree :=
      Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
    _ = (edgeMatchingVerts M).card * G.maxDegree := by simp
    _ = 2 * G.maxDegree * G.maxMatchingSize := by
      rw [hM.card_edgeMatchingVerts, hcard]; ring

end Matchings

/-! ### 3. Auxiliary Triangle Link Graph -/

section TriangleLinkGraph

variable {V : Type*}

/-- The *triangle link graph* `S.triangleLinkGraph A` (written $L_S[A]$) has vertex set
`A.edgeSet`, with two edges `a₁, a₂ ∈ E(A)` adjacent if they share an endpoint `u` whose opposite
endpoints `v₁, v₂` are adjacent in `S` (so `a₁, a₂` together with `s(v₁, v₂) ∈ E(S)` form a
triangle). -/
def triangleLinkGraph (S A : SimpleGraph V) : SimpleGraph A.edgeSet where
  Adj a₁ a₂ := ∃ u v₁ v₂ : V, a₁.val = s(u, v₁) ∧ a₂.val = s(u, v₂) ∧ S.Adj v₁ v₂
  symm := ⟨fun _ _ ⟨u, v₁, v₂, h₁, h₂, hS⟩ ↦ ⟨u, v₂, v₁, h₂, h₁, hS.symm⟩⟩
  loopless := ⟨fun a ⟨u, v₁, v₂, h₁, h₂, hS⟩ ↦ by
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS.ne rfl
    · exact A.not_isDiag_of_mem_edgeSet a.property (h₁ ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

theorem triangleLinkGraph_def (S A : SimpleGraph V) (a₁ a₂ : A.edgeSet) :
    (S.triangleLinkGraph A).Adj a₁ a₂ ↔
      ∃ u v₁ v₂ : V, a₁.val = s(u, v₁) ∧ a₂.val = s(u, v₂) ∧ S.Adj v₁ v₂ :=
  Iff.rfl

@[simp, grind =]
theorem triangleLinkGraph_adj_iff {S A : SimpleGraph V} {a₁ a₂ : A.edgeSet} :
    (S.triangleLinkGraph A).Adj a₁ a₂ ↔
      ∃ u v₁ v₂ : V, a₁.val = s(u, v₁) ∧ a₂.val = s(u, v₂) ∧ S.Adj v₁ v₂ :=
  Iff.rfl

/-- Characterization of adjacency in `S.triangleLinkGraph A` in terms of triangles in `S ⊔ A`
whose third edge lies in `S`. -/
theorem triangleLinkGraph_adj_iff_exists_is3Clique [DecidableEq V] {S A : SimpleGraph V}
    {a₁ a₂ : A.edgeSet} :
    (S.triangleLinkGraph A).Adj a₁ a₂ ↔
      ∃ u v₁ v₂ : V,
        a₁.val = s(u, v₁) ∧ a₂.val = s(u, v₂) ∧ s(v₁, v₂) ∈ S.edgeSet ∧
          (S ⊔ A).IsNClique 3 {u, v₁, v₂} := by
  constructor
  · rintro ⟨u, v₁, v₂, h₁, h₂, hS⟩
    have huv₁ : A.Adj u v₁ := A.mem_edgeSet.mp (h₁ ▸ a₁.property)
    have huv₂ : A.Adj u v₂ := A.mem_edgeSet.mp (h₂ ▸ a₂.property)
    exact ⟨u, v₁, v₂, h₁, h₂, S.mem_edgeSet.mpr hS,
      is3Clique_triple_iff.mpr ⟨Or.inr huv₁, Or.inr huv₂, Or.inl hS⟩⟩
  · rintro ⟨u, v₁, v₂, h₁, h₂, hS, -⟩
    exact ⟨u, v₁, v₂, h₁, h₂, S.mem_edgeSet.mp hS⟩

/-- If `S` and `A` are both triangle-free, then `S.triangleLinkGraph A` is triangle-free. -/
theorem triangleLinkGraph_cliqueFree_three {S A : SimpleGraph V}
    (hS : S.CliqueFree 3) (hA : A.CliqueFree 3) :
    (S.triangleLinkGraph A).CliqueFree 3 := by
  rw [cliqueFree_three_iff_forall_not_adj]
  intro a₁ a₂ a₃ h₁₂ h₁₃ h₂₃
  have hne₁₂ : a₁ ≠ a₂ := h₁₂.ne
  have hne₁₃ : a₁ ≠ a₃ := h₁₃.ne
  have hne₂₃ : a₂ ≠ a₃ := h₂₃.ne
  have hS3 := cliqueFree_three_iff_forall_not_adj.mp hS
  have hA3 := cliqueFree_three_iff_forall_not_adj.mp hA
  rcases h₁₂ with ⟨u₁₂, x₁, y₂, ha₁_12, ha₂_12, hSx₁y₂⟩
  rcases h₂₃ with ⟨u₂₃, x₂, y₃, ha₂_23, ha₃_23, hSx₂y₃⟩
  rcases h₁₃ with ⟨u₁₃, x₁', y₃', ha₁_13, ha₃_13, hSx₁'y₃'⟩
  rcases Sym2.eq_iff.mp (ha₂_12.symm.trans ha₂_23) with ⟨rfl, rfl⟩ | ⟨h2a, h2b⟩
  · rcases Sym2.eq_iff.mp (ha₁_12.symm.trans ha₁_13) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Sym2.eq_iff.mp (ha₃_23.symm.trans ha₃_13) with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact hS3 x₁ y₂ y₃ hSx₁y₂ hSx₁'y₃' hSx₂y₃
      · exact A.not_isDiag_of_mem_edgeSet a₃.property (ha₃_23 ▸ Sym2.mk_isDiag_iff.mpr rfl)
    · rcases Sym2.eq_iff.mp (ha₃_23.symm.trans ha₃_13) with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact A.not_isDiag_of_mem_edgeSet a₁.property (ha₁_12 ▸ Sym2.mk_isDiag_iff.mpr rfl)
      · exact hne₁₃ (Subtype.ext (ha₁_12.trans ha₃_23.symm))
  · subst h2a h2b
    rcases Sym2.eq_iff.mp (ha₁_12.symm.trans ha₁_13) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · subst h1a h1b
      rcases Sym2.eq_iff.mp (ha₃_23.symm.trans ha₃_13) with ⟨h3a, -⟩ | ⟨h3a, h3b⟩
      · exact A.not_isDiag_of_mem_edgeSet a₂.property (ha₂_12 ▸ Sym2.mk_isDiag_iff.mpr h3a.symm)
      · exact hne₂₃ (Subtype.ext (ha₂_12.trans (h3b.symm ▸ (Sym2.eq_swap.trans ha₃_23.symm))))
    · subst h1a h1b
      rcases Sym2.eq_iff.mp (ha₃_23.symm.trans ha₃_13) with ⟨h3a, -⟩ | ⟨h3a, h3b⟩
      · exact hne₁₂ (Subtype.ext (ha₁_12.trans (h3a.symm ▸ ha₂_12.symm)))
      · have hA1 : A.Adj u₁₂ x₁ := A.mem_edgeSet.mp (ha₁_12 ▸ a₁.property)
        have hA2 : A.Adj u₁₂ y₂ := A.mem_edgeSet.mp (ha₂_12 ▸ a₂.property)
        have hA3e : A.Adj y₂ x₁ := A.mem_edgeSet.mp (h3b ▸ (ha₃_23 ▸ a₃.property))
        exact hA3 u₁₂ x₁ y₂ hA1 hA2 hA3e.symm

/-- For any triangle-free supergraph `G` of `S`, the edges of `A` lying in `G` form an independent
set in `S.triangleLinkGraph A`. -/
theorem isIndepSet_triangleLinkGraph_of_cliqueFree_three {S A G : SimpleGraph V}
    (hSG : S ≤ G) (hG : G.CliqueFree 3) :
    (S.triangleLinkGraph A).IsIndepSet {a : A.edgeSet | a.val ∈ G.edgeSet} := by
  intro a₁ ha₁ a₂ ha₂ _ ⟨u, v₁, v₂, h₁, h₂, hS⟩
  have hGu₁ : G.Adj u v₁ := G.mem_edgeSet.mp (h₁ ▸ ha₁)
  have hGu₂ : G.Adj u v₂ := G.mem_edgeSet.mp (h₂ ▸ ha₂)
  exact cliqueFree_three_iff_forall_not_adj.mp hG u v₁ v₂ hGu₁ hGu₂ (hSG hS)

/-- If `A` is triangle-free and `S ⊔ A` has no triangle with one edge in `A` and two edges in `S`,
then for every maximal triangle-free subgraph `G` of `S ⊔ A` containing `S`, the edges of `A`
present in `G` form a maximal independent set of `S.triangleLinkGraph A`. -/
theorem maximal_isIndepSet_triangleLinkGraph_of_maximal {S A G : SimpleGraph V}
    (hA : A.CliqueFree 3)
    (hno : ∀ u v w : V, A.Adj u v → S.Adj u w → S.Adj v w → False)
    (hG : Maximal (fun H : SimpleGraph V ↦ S ≤ H ∧ H ≤ S ⊔ A ∧ H.CliqueFree 3) G) :
    Maximal (S.triangleLinkGraph A).IsIndepSet {a : A.edgeSet | a.val ∈ G.edgeSet} := by
  rcases hG with ⟨⟨hSG, hGSA, hGcf⟩, hGmax⟩
  refine ⟨isIndepSet_triangleLinkGraph_of_cliqueFree_three hSG hGcf, ?_⟩
  intro T hTind hsub a haT
  by_contra haG
  rcases a with ⟨e, heA⟩
  induction e using Sym2.ind with | _ u v =>
  have huvA : A.Adj u v := A.mem_edgeSet.mp heA
  let G' : SimpleGraph V := G ⊔ edge u v
  have hG'cf : G'.CliqueFree 3 := by
    intro s hs
    obtain ⟨w, huw, hvw⟩ := exists_common_neighbor_of_is3Clique_sup_edge hGcf hs
    rcases hGSA huw with huwS | huwA <;> rcases hGSA hvw with hvwS | hvwA
    · exact hno u v w huvA huwS hvwS
    · let b : A.edgeSet := ⟨s(v, w), A.mem_edgeSet.mpr hvwA⟩
      have hbT : b ∈ T := hsub (G.mem_edgeSet.mpr hvw)
      have hadj : (S.triangleLinkGraph A).Adj ⟨s(u, v), heA⟩ b :=
        ⟨v, u, w, Sym2.eq_swap, rfl, huwS⟩
      exact hTind haT hbT hadj.ne hadj
    · let b : A.edgeSet := ⟨s(u, w), A.mem_edgeSet.mpr huwA⟩
      have hbT : b ∈ T := hsub (G.mem_edgeSet.mpr huw)
      have hadj : (S.triangleLinkGraph A).Adj ⟨s(u, v), heA⟩ b :=
        ⟨u, v, w, rfl, rfl, hvwS⟩
      exact hTind haT hbT hadj.ne hadj
    · exact cliqueFree_three_iff_forall_not_adj.mp hA u v w huvA huwA hvwA
  have hG'le : G' ≤ S ⊔ A := sup_le hGSA fun p q hpq ↦ by
    rcases ((edge_adj (s := u) (t := v) p q).mp hpq).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr huvA
    · exact Or.inr huvA.symm
  have hle : G' ≤ G := hGmax ⟨hSG.trans le_sup_left, hG'le, hG'cf⟩ le_sup_left
  exact haG (G.mem_edgeSet.mpr
    (hle (Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huvA.ne⟩))))

/-- The finset of simple graphs on `V` that are inclusion-maximal among triangle-free subgraphs
of `S ⊔ A` containing `S`. -/
noncomputable def maximalTriangleFreeSubgraphsContaining [Finite V]
    (S A : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun G : SimpleGraph V ↦
    Maximal (fun H : SimpleGraph V ↦ S ≤ H ∧ H ≤ S ⊔ A ∧ H.CliqueFree 3) G

theorem maximalTriangleFreeSubgraphsContaining_def [Finite V] [Fintype (SimpleGraph V)]
    (S A : SimpleGraph V)
    [DecidablePred fun G : SimpleGraph V ↦
      Maximal (fun H : SimpleGraph V ↦ S ≤ H ∧ H ≤ S ⊔ A ∧ H.CliqueFree 3) G] :
    S.maximalTriangleFreeSubgraphsContaining A =
      Finset.univ.filter fun G : SimpleGraph V ↦
        Maximal (fun H : SimpleGraph V ↦ S ≤ H ∧ H ≤ S ⊔ A ∧ H.CliqueFree 3) G := by
  classical
  ext G
  simp [maximalTriangleFreeSubgraphsContaining]

@[simp, grind =]
theorem mem_maximalTriangleFreeSubgraphsContaining_iff [Finite V] {S A G : SimpleGraph V} :
    G ∈ S.maximalTriangleFreeSubgraphsContaining A ↔
      Maximal (fun H : SimpleGraph V ↦ S ≤ H ∧ H ≤ S ⊔ A ∧ H.CliqueFree 3) G := by
  classical
  simp [maximalTriangleFreeSubgraphsContaining]

/-- The finset of globally maximal triangle-free graphs `G` on `V` satisfying `S ≤ G ≤ S ⊔ A`. -/
noncomputable def maximalTriangleFreeExtensionsIn [Finite V]
    (S A : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical
  exact (maximalTriangleFreeFinset V).filter fun G : SimpleGraph V ↦ S ≤ G ∧ G ≤ S ⊔ A

theorem maximalTriangleFreeExtensionsIn_def [Finite V] (S A : SimpleGraph V)
    [DecidablePred fun G : SimpleGraph V ↦ S ≤ G ∧ G ≤ S ⊔ A] :
    S.maximalTriangleFreeExtensionsIn A =
      (maximalTriangleFreeFinset V).filter fun G : SimpleGraph V ↦ S ≤ G ∧ G ≤ S ⊔ A := by
  classical
  ext G
  simp [maximalTriangleFreeExtensionsIn]

@[simp, grind =]
theorem mem_maximalTriangleFreeExtensionsIn_iff [Finite V] {S A G : SimpleGraph V} :
    G ∈ S.maximalTriangleFreeExtensionsIn A ↔
      PaperLib.SimpleGraph.IsMaximalTriangleFree G ∧ S ≤ G ∧ G ≤ S ⊔ A := by
  classical
  simp [maximalTriangleFreeExtensionsIn]

/-- Every globally maximal triangle-free extension of `S` inside `S ⊔ A` is maximal among
triangle-free subgraphs of `S ⊔ A` containing `S`. -/
theorem maximalTriangleFreeExtensionsIn_subset [Finite V] (S A : SimpleGraph V) :
    S.maximalTriangleFreeExtensionsIn A ⊆ S.maximalTriangleFreeSubgraphsContaining A := by
  intro G hG
  rcases mem_maximalTriangleFreeExtensionsIn_iff.mp hG with ⟨hmax, hSG, hGSA⟩
  exact mem_maximalTriangleFreeSubgraphsContaining_iff.mpr
    ((isMaximalTriangleFree_iff_isMaximalCliqueFree_three.mp hmax).maximal_between hSG hGSA)

/-- If `A` is triangle-free and `S ⊔ A` contains no triangle with one edge in `A` and two edges in
`S`, then the number of maximal triangle-free subgraphs of `S ⊔ A` containing `S` is at most
`(S.triangleLinkGraph A).misCount`. -/
theorem card_maximalTriangleFreeSubgraphsContaining_le_misCount [Finite V]
    {S A : SimpleGraph V} (hA : A.CliqueFree 3)
    (hno : ∀ u v w : V, A.Adj u v → S.Adj u w → S.Adj v w → False) :
    (S.maximalTriangleFreeSubgraphsContaining A).card ≤ (S.triangleLinkGraph A).misCount := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype A.edgeSet := Fintype.ofFinite A.edgeSet
  rw [misCount_def]
  refine Finset.card_le_card_of_injOn
    (fun G : SimpleGraph V ↦ Finset.univ.filter fun a : A.edgeSet ↦ a.val ∈ G.edgeSet) ?_ ?_
  · intro G hG
    rw [Finset.mem_coe, mem_maximalIndepFinsets_iff]
    have hcoe : ((Finset.univ.filter fun a : A.edgeSet ↦ a.val ∈ G.edgeSet : Finset A.edgeSet) :
        Set A.edgeSet) = {a : A.edgeSet | a.val ∈ G.edgeSet} := by
      ext a; simp
    rw [hcoe]
    exact maximal_isIndepSet_triangleLinkGraph_of_maximal hA hno
      (mem_maximalTriangleFreeSubgraphsContaining_iff.mp hG)
  · intro G₁ hG₁ G₂ hG₂ heq
    dsimp only at heq
    rcases (mem_maximalTriangleFreeSubgraphsContaining_iff.mp hG₁).prop with ⟨hSG₁, hG₁SA, -⟩
    rcases (mem_maximalTriangleFreeSubgraphsContaining_iff.mp hG₂).prop with ⟨hSG₂, hG₂SA, -⟩
    ext u v
    constructor
    · intro huv
      rcases hG₁SA huv with hS | hAuv
      · exact hSG₂ hS
      · have hmem : (⟨s(u, v), A.mem_edgeSet.mpr hAuv⟩ : A.edgeSet) ∈
            Finset.univ.filter fun a : A.edgeSet ↦ a.val ∈ G₂.edgeSet := by
          rw [← heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G₁.mem_edgeSet.mpr huv⟩
        exact G₂.mem_edgeSet.mp (Finset.mem_filter.mp hmem).2
    · intro huv
      rcases hG₂SA huv with hS | hAuv
      · exact hSG₁ hS
      · have hmem : (⟨s(u, v), A.mem_edgeSet.mpr hAuv⟩ : A.edgeSet) ∈
            Finset.univ.filter fun a : A.edgeSet ↦ a.val ∈ G₁.edgeSet := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G₂.mem_edgeSet.mpr huv⟩
        exact G₁.mem_edgeSet.mp (Finset.mem_filter.mp hmem).2

/-- Under the same hypotheses, the number of globally maximal triangle-free graphs `G` satisfying
`S ≤ G ≤ S ⊔ A` is at most `(S.triangleLinkGraph A).misCount`. -/
theorem card_maximalTriangleFreeExtensionsIn_le_misCount [Finite V]
    {S A : SimpleGraph V} (hA : A.CliqueFree 3)
    (hno : ∀ u v w : V, A.Adj u v → S.Adj u w → S.Adj v w → False) :
    (S.maximalTriangleFreeExtensionsIn A).card ≤ (S.triangleLinkGraph A).misCount :=
  (Finset.card_le_card (S.maximalTriangleFreeExtensionsIn_subset A)).trans
    (card_maximalTriangleFreeSubgraphsContaining_le_misCount hA hno)

end TriangleLinkGraph

/-! ### 4. Cartesian Products and Bipartite Link-Graph Isomorphisms -/

section BoxProdAndBipartiteLink

variable {V W : Type*}

/-- The Cartesian product of two triangle-free graphs is triangle-free. -/
theorem CliqueFree.boxProd_three {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) :
    (G □ H).CliqueFree 3 := by
  rw [cliqueFree_three_iff_forall_not_adj]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ h₁₂ h₁₃ h₂₃
  rcases h₁₂ with ⟨hG₁₂, rfl⟩ | ⟨hH₁₂, rfl⟩ <;>
    rcases h₁₃ with ⟨hG₁₃, hEq₁₃⟩ | ⟨hH₁₃, hEq₁₃⟩ <;>
    rcases h₂₃ with ⟨hG₂₃, hEq₂₃⟩ | ⟨hH₂₃, hEq₂₃⟩
  · exact cliqueFree_three_iff_forall_not_adj.mp hG a₁ a₂ a₃ hG₁₂ hG₁₃ hG₂₃
  · exact hH₂₃.ne hEq₁₃
  · exact hH₁₃.ne hEq₂₃
  · exact hG₁₂.ne (hEq₁₃.trans hEq₂₃.symm)
  · exact hH₁₂.ne (hEq₁₃.trans hEq₂₃.symm)
  · exact hG₁₃.ne hEq₂₃
  · exact hG₂₃.ne hEq₁₃
  · exact cliqueFree_three_iff_forall_not_adj.mp hH b₁ b₂ b₃ hH₁₂ hH₁₃ hH₂₃

/-- `misCount` is invariant under commuting factors of a Cartesian product. -/
theorem misCount_boxProd_comm [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).misCount = (H □ G).misCount :=
  misCount_congr (boxProdComm G H)

/-- Taking the Cartesian product with an edgeless graph raises `misCount` to the power of the
second factor's cardinality. -/
theorem misCount_boxProd_bot_right [Finite V] [Fintype W] (G : SimpleGraph V) :
    (G □ (⊥ : SimpleGraph W)).misCount = G.misCount ^ Fintype.card W := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [misCount_def, misCount_def, ← Finset.card_univ, ← Finset.prod_const, ← Fintype.card_piFinset]
  refine Finset.card_bij
    (fun S _ w ↦ Finset.univ.filter fun v : V ↦ (v, w) ∈ S) ?_ ?_ ?_
  · intro S hS
    rcases maximal_isIndepSet_coe_iff_aux.mp
      (((G □ (⊥ : SimpleGraph W)).mem_maximalIndepFinsets_iff S).mp hS) with ⟨hSind, hSdom⟩
    refine Fintype.mem_piFinset.mpr fun w ↦
      (G.mem_maximalIndepFinsets_iff _).mpr (maximal_isIndepSet_coe_iff_aux.mpr ⟨?_, ?_⟩)
    · intro a ha b hb hab hadj
      have haS : (a, w) ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hbS : (b, w) ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      exact hSind haS hbS (fun h ↦ hab (congrArg Prod.fst h)) (boxProd_adj_left.mpr hadj)
    · intro v hv
      have hvS : (v, w) ∉ S := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨⟨u, w'⟩, huw'S, hadj⟩ := hSdom (v, w) hvS
      rcases boxProd_adj.mp hadj with ⟨huv, rfl⟩ | ⟨hbot, -⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw'S⟩, huv⟩
      · exact hbot.elim
  · intro S₁ _ S₂ _ heq
    ext ⟨v, w⟩
    have := Finset.ext_iff.mp (congrFun heq w) v
    simpa using this
  · intro f hf
    have hfw := Fintype.mem_piFinset.mp hf
    let S : Finset (V × W) := Finset.univ.filter fun p : V × W ↦ p.1 ∈ f p.2
    refine ⟨S, ((G □ (⊥ : SimpleGraph W)).mem_maximalIndepFinsets_iff S).mpr
      (maximal_isIndepSet_coe_iff_aux.mpr ⟨?_, ?_⟩), ?_⟩
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ _ hadj
      rcases boxProd_adj.mp hadj with ⟨ha, rfl⟩ | ⟨hbot, -⟩
      · have hind :=
          (maximal_isIndepSet_coe_iff_aux.mp ((G.mem_maximalIndepFinsets_iff _).mp (hfw b₁))).1
        have h₁' : a₁ ∈ f b₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have h₂' : a₂ ∈ f b₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        exact hind h₁' h₂' ha.ne ha
      · exact hbot.elim
    · rintro ⟨v, w⟩ hvw
      have hdom :=
        (maximal_isIndepSet_coe_iff_aux.mp ((G.mem_maximalIndepFinsets_iff _).mp (hfw w))).2
      have hvn : v ∉ f w := fun h ↦ hvw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨u, hu, huv⟩ := hdom v hvn
      exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, boxProd_adj_left.mpr huv⟩
    · funext w
      ext v
      simp [S]

/-- Left-hand variant of `SimpleGraph.misCount_boxProd_bot_right`. -/
theorem misCount_boxProd_bot_left [Fintype V] [Finite W] (H : SimpleGraph W) :
    ((⊥ : SimpleGraph V) □ H).misCount = H.misCount ^ Fintype.card V := by
  rw [misCount_boxProd_comm, misCount_boxProd_bot_right]

/-- The number of edges in `G □ H` equals `|W| * |E(G)| + |V| * |E(H)|`. -/
theorem card_edgeFinset_boxProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet] [Fintype (G □ H).edgeSet] :
    (G □ H).edgeFinset.card =
      Fintype.card W * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card := by
  classical
  have h1 := (G □ H).sum_degrees_eq_twice_card_edges
  have h2 : ∑ x : V × W, (G □ H).degree x =
      Fintype.card W * (∑ v : V, G.degree v) + Fintype.card V * (∑ w : W, H.degree w) := by
    calc
      ∑ x : V × W, (G □ H).degree x
        = ∑ v : V, ∑ w : W, (G.degree v + H.degree w) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          exact degree_boxProd (G := G) (H := H) (v, w)
      _ = (∑ v : V, ∑ _w : W, G.degree v) + ∑ _v : V, ∑ w : W, H.degree w := by
          simp_rw [Finset.sum_add_distrib]
      _ = Fintype.card W * (∑ v : V, G.degree v) + Fintype.card V * (∑ w : W, H.degree w) := by
          simp [Finset.sum_const, Finset.mul_sum]
  rw [G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges] at h2
  have hmul : 2 * (G □ H).edgeFinset.card =
      2 * (Fintype.card W * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card) := by
    calc
      2 * (G □ H).edgeFinset.card = ∑ x : V × W, (G □ H).degree x := by
        convert h1.symm
      _ = Fintype.card W * (2 * G.edgeFinset.card) + Fintype.card V * (2 * H.edgeFinset.card) := by
        convert h2
      _ = 2 * (Fintype.card W * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmul

/-- For disjoint vertex sets `X` and `Y`, the complete bipartite graph
`(⊤ : SimpleGraph V).between X Y` is triangle-free. -/
theorem between_top_cliqueFree_three {X Y : Set V} (hdisj : Disjoint X Y) :
    ((⊤ : SimpleGraph V).between X Y).CliqueFree 3 :=
  (between_isBipartite hdisj).cliqueFree (by omega)

/-- For disjoint `X, Y`, adjacency in `(⊤ : SimpleGraph V).between X Y` reduces to one endpoint in
`X` and the other in `Y`. -/
theorem between_top_adj_iff_of_disjoint {X Y : Set V} (hdisj : Disjoint X Y) {u v : V} :
    ((⊤ : SimpleGraph V).between X Y).Adj u v ↔ (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := by
  rw [between_adj, top_adj, and_iff_right_iff_imp]
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact fun h ↦ Set.disjoint_left.mp hdisj hu (h ▸ hv)
  · exact fun h ↦ Set.disjoint_left.mp hdisj hv (h ▸ hu)

/-- Canonical bijection between `X × Y` and the edges of `(⊤ : SimpleGraph V).between X Y` for
disjoint vertex sets `X, Y`. -/
noncomputable def prodEquivBetweenTopEdgeSet {X Y : Set V} (hdisj : Disjoint X Y) :
    X × Y ≃ ((⊤ : SimpleGraph V).between X Y).edgeSet :=
  Equiv.ofBijective
    (fun p : X × Y ↦ ⟨s(p.1.val, p.2.val), ((⊤ : SimpleGraph V).between X Y).mem_edgeSet.mpr
      ((between_top_adj_iff_of_disjoint hdisj).mpr (Or.inl ⟨p.1.property, p.2.property⟩))⟩)
    ⟨by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
      have hs : s(x₁.val, y₁.val) = s(x₂.val, y₂.val) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hxy, -⟩
      · exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
      · exact (Set.disjoint_left.mp hdisj x₁.property (hxy ▸ y₂.property)).elim,
     by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      rcases (between_top_adj_iff_of_disjoint hdisj).mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
      · exact ⟨(⟨v, hv⟩, ⟨u, hu⟩), Subtype.ext Sym2.eq_swap⟩⟩

@[simp]
theorem prodEquivBetweenTopEdgeSet_apply_val {X Y : Set V} (hdisj : Disjoint X Y)
    (p : X × Y) :
    (prodEquivBetweenTopEdgeSet hdisj p).val = s(p.1.val, p.2.val) :=
  rfl

/-- Canonical graph isomorphism between the auxiliary triangle link graph
`G.triangleLinkGraph ((⊤ : SimpleGraph V).between X Y)` and the Cartesian product
`(G.induce X) □ (G.induce Y)` for disjoint vertex sets `X` and `Y`. -/
noncomputable def triangleLinkGraphBetweenTopIso (G : SimpleGraph V) {X Y : Set V}
    (hdisj : Disjoint X Y) :
    G.triangleLinkGraph ((⊤ : SimpleGraph V).between X Y) ≃g (G.induce X) □ (G.induce Y) :=
  (RelIso.mk (prodEquivBetweenTopEdgeSet hdisj) (by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    change (G.triangleLinkGraph ((⊤ : SimpleGraph V).between X Y)).Adj
        ⟨s(x₁.val, y₁.val), _⟩ ⟨s(x₂.val, y₂.val), _⟩ ↔
      ((G.induce X) □ (G.induce Y)).Adj (x₁, y₁) (x₂, y₂)
    rw [triangleLinkGraph_adj_iff, boxProd_adj]
    constructor
    · rintro ⟨u, v₁, v₂, h₁, h₂, hG⟩
      rcases Sym2.eq_iff.mp h₁ with ⟨hu, hv₁⟩ | ⟨hu, hv₁⟩
      · subst hu hv₁
        rcases Sym2.eq_iff.mp h₂ with ⟨hx, hv₂⟩ | ⟨-, hxy⟩
        · subst hv₂
          exact Or.inr ⟨hG, Subtype.ext hx.symm⟩
        · exact (Set.disjoint_left.mp hdisj x₁.property (hxy.symm ▸ y₂.property)).elim
      · subst hu hv₁
        rcases Sym2.eq_iff.mp h₂ with ⟨hyx, -⟩ | ⟨hv₂, hy⟩
        · exact (Set.disjoint_left.mp hdisj x₂.property (hyx ▸ y₁.property)).elim
        · subst hv₂
          exact Or.inl ⟨hG, Subtype.ext hy.symm⟩
    · rintro (⟨hGx, hy⟩ | ⟨hGy, hx⟩)
      · dsimp only at hy hGx
        exact ⟨y₁.val, x₁.val, x₂.val, Sym2.eq_swap, by rw [hy]; exact Sym2.eq_swap, hGx⟩
      · dsimp only at hx hGy
        exact ⟨x₁.val, y₁.val, y₂.val, rfl, by rw [hx], hGy⟩)).symm

@[simp]
theorem triangleLinkGraphBetweenTopIso_symm_apply_val (G : SimpleGraph V) {X Y : Set V}
    (hdisj : Disjoint X Y) (p : X × Y) :
    ((triangleLinkGraphBetweenTopIso G hdisj).symm p).val = s(p.1.val, p.2.val) :=
  rfl

@[simp]
theorem triangleLinkGraphBetweenTopIso_apply_mk (G : SimpleGraph V) {X Y : Set V}
    (hdisj : Disjoint X Y) (x : X) (y : Y)
    (h : s(x.val, y.val) ∈ ((⊤ : SimpleGraph V).between X Y).edgeSet) :
    triangleLinkGraphBetweenTopIso G hdisj ⟨s(x.val, y.val), h⟩ = (x, y) :=
  (triangleLinkGraphBetweenTopIso G hdisj).apply_symm_apply (x, y)

/-- Specialization of `SimpleGraph.triangleLinkGraphBetweenTopIso` to `S ⊔ T` when `T` has no
edges inside `X` and `S` has no edges inside `Y`:
`(S ⊔ T).triangleLinkGraph ((⊤ : SimpleGraph V).between X Y) ≃g (S.induce X) □ (T.induce Y)`. -/
noncomputable def triangleLinkGraphSupBetweenTopIso {S T : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y)
    (hTX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ T.Adj x₁ x₂)
    (hSY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ S.Adj y₁ y₂) :
    (S ⊔ T).triangleLinkGraph ((⊤ : SimpleGraph V).between X Y) ≃g (S.induce X) □ (T.induce Y) :=
  (triangleLinkGraphBetweenTopIso (S ⊔ T) hdisj).trans
    { toEquiv := Equiv.refl (X × Y)
      map_rel_iff' := by
        intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
        change ((S.induce X) □ (T.induce Y)).Adj (x₁, y₁) (x₂, y₂) ↔
          (((S ⊔ T).induce X) □ ((S ⊔ T).induce Y)).Adj (x₁, y₁) (x₂, y₂)
        simp only [boxProd_adj, induce_adj, sup_adj]
        constructor
        · rintro (⟨hS, hy⟩ | ⟨hT, hx⟩)
          · exact Or.inl ⟨Or.inl hS, hy⟩
          · exact Or.inr ⟨Or.inr hT, hx⟩
        · rintro (⟨hS | hT, hy⟩ | ⟨hS | hT, hx⟩)
          · exact Or.inl ⟨hS, hy⟩
          · exact (hTX x₁.val x₁.property x₂.val x₂.property hT).elim
          · exact (hSY y₁.val y₁.property y₂.val y₂.property hS).elim
          · exact Or.inr ⟨hT, hx⟩ }

@[simp]
theorem triangleLinkGraphSupBetweenTopIso_symm_apply_val {S T : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y)
    (hTX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ T.Adj x₁ x₂)
    (hSY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ S.Adj y₁ y₂) (p : X × Y) :
    ((triangleLinkGraphSupBetweenTopIso hdisj hTX hSY).symm p).val = s(p.1.val, p.2.val) :=
  rfl

@[simp]
theorem triangleLinkGraphSupBetweenTopIso_apply_mk {S T : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y)
    (hTX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ T.Adj x₁ x₂)
    (hSY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ S.Adj y₁ y₂) (x : X) (y : Y)
    (h : s(x.val, y.val) ∈ ((⊤ : SimpleGraph V).between X Y).edgeSet) :
    triangleLinkGraphSupBetweenTopIso hdisj hTX hSY ⟨s(x.val, y.val), h⟩ = (x, y) :=
  (triangleLinkGraphSupBetweenTopIso hdisj hTX hSY).apply_symm_apply (x, y)

/-- The maximal independent set count of `G.triangleLinkGraph ((⊤ : SimpleGraph V).between X Y)`
equals that of `(G.induce X) □ (G.induce Y)`. -/
theorem misCount_triangleLinkGraph_between_top [Finite V] (G : SimpleGraph V) {X Y : Set V}
    (hdisj : Disjoint X Y) :
    (G.triangleLinkGraph ((⊤ : SimpleGraph V).between X Y)).misCount =
      ((G.induce X) □ (G.induce Y)).misCount :=
  misCount_congr (triangleLinkGraphBetweenTopIso G hdisj)

/-- The maximal independent set count of
`(S ⊔ T).triangleLinkGraph ((⊤ : SimpleGraph V).between X Y)` equals that of
`(S.induce X) □ (T.induce Y)` when `T` has no edges inside `X` and `S` has no edges inside `Y`. -/
theorem misCount_triangleLinkGraph_sup_between_top [Finite V] {S T : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y)
    (hTX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ T.Adj x₁ x₂)
    (hSY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ S.Adj y₁ y₂) :
    ((S ⊔ T).triangleLinkGraph ((⊤ : SimpleGraph V).between X Y)).misCount =
      ((S.induce X) □ (T.induce Y)).misCount :=
  misCount_congr (triangleLinkGraphSupBetweenTopIso hdisj hTX hSY)

/-- For disjoint `X, Y` and graphs `S` supported on `X` and `T` supported on `Y`, the number of
maximal triangle-free subgraphs of `(S ⊔ T) ⊔ (⊤.between X Y)` containing `S ⊔ T` is at most
`((S.induce X) □ (T.induce Y)).misCount`. -/
theorem card_maximalTriangleFreeSubgraphsContaining_between_top_le_misCount_boxProd [Finite V]
    {X Y : Set V} {S T : SimpleGraph V} (hdisj : Disjoint X Y)
    (hS : ∀ u v : V, S.Adj u v → u ∈ X ∧ v ∈ X)
    (hT : ∀ u v : V, T.Adj u v → u ∈ Y ∧ v ∈ Y) :
    ((S ⊔ T).maximalTriangleFreeSubgraphsContaining ((⊤ : SimpleGraph V).between X Y)).card ≤
      ((S.induce X) □ (T.induce Y)).misCount := by
  have hTX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ T.Adj x₁ x₂ :=
    fun x₁ hx₁ x₂ _ hadj ↦ Set.disjoint_left.mp hdisj hx₁ (hT x₁ x₂ hadj).1
  have hSY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ S.Adj y₁ y₂ :=
    fun y₁ hy₁ y₂ _ hadj ↦ Set.disjoint_left.mp hdisj (hS y₁ y₂ hadj).1 hy₁
  rw [← misCount_triangleLinkGraph_sup_between_top hdisj hTX hSY]
  refine card_maximalTriangleFreeSubgraphsContaining_le_misCount
    (between_top_cliqueFree_three hdisj) fun u v w huv huw hvw ↦ ?_
  rcases (between_top_adj_iff_of_disjoint hdisj).mp huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩ <;>
    rcases huw with huwS | huwT <;> rcases hvw with hvwS | hvwT
  · exact Set.disjoint_left.mp hdisj (hS v w hvwS).1 hvY
  · exact Set.disjoint_left.mp hdisj (hS u w huwS).2 (hT v w hvwT).2
  · exact Set.disjoint_left.mp hdisj huX (hT u w huwT).1
  · exact Set.disjoint_left.mp hdisj huX (hT u w huwT).1
  · exact Set.disjoint_left.mp hdisj (hS u w huwS).1 huY
  · exact Set.disjoint_left.mp hdisj (hS u w huwS).1 huY
  · exact Set.disjoint_left.mp hdisj (hS v w hvwS).2 (hT u w huwT).2
  · exact Set.disjoint_left.mp hdisj hvX (hT v w hvwT).1

/-- For disjoint `X, Y` and graphs `S` supported on `X` and `T` supported on `Y`, the number of
globally maximal triangle-free extensions `G` satisfying `S ⊔ T ≤ G ≤ (S ⊔ T) ⊔ (⊤.between X Y)`
is at most `((S.induce X) □ (T.induce Y)).misCount`. -/
theorem card_maximalTriangleFreeExtensionsIn_between_top_le_misCount_boxProd [Finite V]
    {X Y : Set V} {S T : SimpleGraph V} (hdisj : Disjoint X Y)
    (hS : ∀ u v : V, S.Adj u v → u ∈ X ∧ v ∈ X)
    (hT : ∀ u v : V, T.Adj u v → u ∈ Y ∧ v ∈ Y) :
    ((S ⊔ T).maximalTriangleFreeExtensionsIn ((⊤ : SimpleGraph V).between X Y)).card ≤
      ((S.induce X) □ (T.induce Y)).misCount :=
  (Finset.card_le_card ((S ⊔ T).maximalTriangleFreeExtensionsIn_subset _)).trans
    (card_maximalTriangleFreeSubgraphsContaining_between_top_le_misCount_boxProd hdisj hS hT)

end BoxProdAndBipartiteLink

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-tautology witness: the edgeless graph on `Fin 3` is triangle-free but not maximal
triangle-free. -/
theorem not_isMaximalTriangleFree_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).CliqueFree 3 ∧
      ¬ PaperLib.SimpleGraph.IsMaximalTriangleFree (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨cliqueFree_bot (by omega), fun h ↦ ?_⟩
  obtain ⟨w, hw, -⟩ := IsMaximalTriangleFree.exists_common_neighbor_of_not_adj h
    (u := (0 : Fin 3)) (v := 1) (by decide) (by simp)
  exact hw

/-- Non-vacuity and sharpness witness for `IsMatchingSet` and `maxMatchingSize`: `cycleGraph 4`
has maximum matching size `2`, while two incident edges fail to form a matching. -/
theorem maxMatchingSize_cycleGraph_four :
    (cycleGraph 4).maxMatchingSize = 2 ∧
      ¬ (cycleGraph 4).IsMatchingSet ({s((0 : Fin 4), 1), s(1, 2)} : Set (Sym2 (Fin 4))) := by
  constructor
  · apply le_antisymm
    · have hle := two_mul_maxMatchingSize_le_card (cycleGraph 4)
      simp only [Fintype.card_fin] at hle
      omega
    · refine le_maxMatchingSize_of_hasMatchingOfSize
        ⟨{s((0 : Fin 4), 1), s(2, 3)}, ⟨?_, ?_⟩, by decide⟩
      · intro e he
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl <;> decide
      · intro e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact hne rfl
        · simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂; revert v hv₁ hv₂; decide
        · simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂; revert v hv₁ hv₂; decide
        · exact hne rfl
  · intro hM
    have hd := hM.2 (x := s((0 : Fin 4), 1)) (y := s((1 : Fin 4), 2))
      (by simp) (by simp) (by decide)
    exact Set.disjoint_left.mp hd (by simp : (1 : Fin 4) ∈ (s((0 : Fin 4), 1) : Set (Fin 4)))
      (by simp : (1 : Fin 4) ∈ (s((1 : Fin 4), 2) : Set (Fin 4)))

/-- Non-vacuity witness for `triangleLinkGraph` and `triangleLinkGraphBetweenTopIso`: for
`G = K_2 ⊔ K_2` on `Fin 4` split into `{0, 1}` and `{2, 3}`, the triangle link graph of `G` on the
complete bipartite graph between `{0, 1}` and `{2, 3}` is triangle-free, isomorphic to
`cycleGraph 4`, and has `misCount = 2`. -/
theorem exists_nontrivial_triangleLinkGraph_misCount_eq_two :
    let X : Set (Fin 4) := {0, 1}
    let Y : Set (Fin 4) := {2, 3}
    let G : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 1), s(2, 3)}
    (G.triangleLinkGraph ((⊤ : SimpleGraph (Fin 4)).between X Y)).CliqueFree 3 ∧
      (G.triangleLinkGraph ((⊤ : SimpleGraph (Fin 4)).between X Y)).misCount = 2 := by
  intro X Y G
  have hdisj : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro x hx hy
    revert x hx hy
    decide
  have hGcf : G.CliqueFree 3 := by
    rw [cliqueFree_three_iff_forall_not_adj]
    intro u v w huv huw hvw
    revert u v w huv huw hvw
    decide
  refine ⟨triangleLinkGraph_cliqueFree_three hGcf (between_top_cliqueFree_three hdisj), ?_⟩
  rw [misCount_triangleLinkGraph_between_top G hdisj]
  let f : X × Y → Fin 4 := fun p ↦
    if p.1.val = 0 then (if p.2.val = 2 then 0 else 3) else (if p.2.val = 2 then 1 else 2)
  let g : Fin 4 → X × Y := fun i ↦
    match i with
    | ⟨0, _⟩ => (⟨0, Or.inl rfl⟩, ⟨2, Or.inl rfl⟩)
    | ⟨1, _⟩ => (⟨1, Or.inr rfl⟩, ⟨2, Or.inl rfl⟩)
    | ⟨2, _⟩ => (⟨1, Or.inr rfl⟩, ⟨3, Or.inr rfl⟩)
    | ⟨3, _⟩ => (⟨0, Or.inl rfl⟩, ⟨3, Or.inr rfl⟩)
  let iso : (G.induce X) □ (G.induce Y) ≃g cycleGraph 4 :=
    { toFun := f
      invFun := g
      left_inv := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
      right_inv := by
        intro i
        fin_cases i <;> rfl
      map_rel_iff' := by
        rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩
        rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl <;>
          rcases hx₂ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
          simp only [f, G, boxProd_adj, induce_adj, fromEdgeSet_adj, cycleGraph_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff] <;>
          decide }
  rw [misCount_congr iso, misCount_cycleGraph_four]

end Witnesses

end SimpleGraph
