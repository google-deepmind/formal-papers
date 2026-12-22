module

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

/-!
# Pseudo Strongly Regular Graphs

Pseudo strongly regular finite simple graphs (`SimpleGraph.IsPseudoSRGWith` and
`SimpleGraph.IsPseudoStronglyRegular`), where every vertex has degree `k` and every pair of
distinct non-adjacent vertices has `μ` common neighbors (dropping the constant common-neighbor
condition on adjacent pairs):

1. **Definitions, API, and basic bounds**: `_def`/`_iff` unfolding, projections, `k < n`,
   `k + 1 < n`, `μ ≤ k`, `2 * k + 2 ≤ n + μ` when `G ≠ ⊤`, union-cardinality formulas, and
   non-completeness of non-strongly-regular pseudo strongly regular graphs.
2. **Bridges and isomorphism invariance**: upward bridges from `IsSRGWith` and `IsStronglyRegular`,
   characterizations `IsPseudoSRGWith.isSRGWith_iff`, `IsPseudoSRGWith.isStronglyRegular_iff`,
   `isSRGWith_iff_isEdgeRegularWith_and_isPseudoSRGWith`,
   `isStronglyRegular_iff_isEdgeRegular_and_isPseudoStronglyRegular`, and `Iso` invariance.
3. **Complement duality**: exact parameter and parameter-free dualities between
   `IsEdgeRegularWith` (`IsEdgeRegular`) and `IsPseudoSRGWith` (`IsPseudoStronglyRegular`),
   including `G.IsEdgeRegularWith n k l ↔ k < n ∧ 2 * k ≤ n + l ∧ Gᶜ.IsPseudoSRGWith n
   (n - k - 1) (n + l - 2 * k)` and the sharp dual for `Gᶜ.IsEdgeRegularWith`.
4. **The case `μ = 0` and connectedness for `0 < μ`**: equivalence with distinct-vertex
   adjacency transitivity and clique connected components, `(k + 1)`-clique spread partition,
   divisibility `(k + 1) ∣ n`, strong regularity `IsSRGWith n k (k - 1) 0`, positivity `0 < μ`
   for non-strongly-regular pseudo strongly regular graphs, connectedness for `0 < μ`, and
   `G.ediam = 2` when `G ≠ ⊤` and `0 < μ`.
5. **Concrete witnesses and strict separations**: `⊤` and `⊥` on `Fin n`, `cycleGraph 5` as both
   `(5, 2, 0)`-edge-regular and `(5, 2, 1)`-pseudo strongly regular, `(cycleGraph 6)ᶜ` as
   `(6, 3, 2)`-pseudo strongly regular yet not edge-regular (and not strongly regular), and
   `cycleGraph 6` as edge-regular yet not pseudo strongly regular.

## Main declarations

- `SimpleGraph.IsPseudoSRGWith`, `SimpleGraph.isPseudoSRGWith_def`,
  `SimpleGraph.isPseudoSRGWith_iff`, `SimpleGraph.IsPseudoStronglyRegular`,
  `SimpleGraph.isPseudoStronglyRegular_def`, `SimpleGraph.isPseudoStronglyRegular_iff`,
  `SimpleGraph.IsRegularOfDegree.deg_lt_card`.
- `SimpleGraph.IsPseudoSRGWith` projections and bounds (`card_eq`, `pos`, `nonempty`, `regular`,
  `degree_eq`, `card_neighborFinset_eq`, `card_commonNeighbors_eq_of_not_adj`,
  `card_neighborFinset_inter_eq_of_not_adj`, `isPseudoStronglyRegular`, `deg_lt_card`,
  `deg_add_one_lt_card_of_ne_top`, `le_deg_of_ne_top`,
  `two_mul_deg_add_two_le_add_of_ne_top`, `card_neighborFinset_union_eq`,
  `card_neighborFinset_union_of_not_adj`, `ne_top_of_not_isStronglyRegular`).
- `SimpleGraph.IsSRGWith.isPseudoSRGWith`, `SimpleGraph.IsSRGWith.isPseudoSRGWith_of_nonempty`,
  `SimpleGraph.IsSRGWith.isPseudoStronglyRegular`,
  `SimpleGraph.IsStronglyRegular.exists_isPseudoSRGWith`,
  `SimpleGraph.IsStronglyRegular.isPseudoStronglyRegular`,
  `SimpleGraph.IsPseudoSRGWith.isSRGWith_iff`,
  `SimpleGraph.IsPseudoSRGWith.isStronglyRegular_iff`,
  `SimpleGraph.isSRGWith_iff_isEdgeRegularWith_and_isPseudoSRGWith`,
  `SimpleGraph.isStronglyRegular_iff_isEdgeRegular_and_isPseudoStronglyRegular`,
  `SimpleGraph.Iso.isPseudoSRGWith_iff`, `SimpleGraph.Iso.isPseudoStronglyRegular_iff`.
- `SimpleGraph.IsEdgeRegularWith.deg_lt_card`, `SimpleGraph.IsEdgeRegularWith.two_mul_deg_le_add`,
  `SimpleGraph.IsEdgeRegularWith.compl_isPseudoSRGWith`,
  `SimpleGraph.isEdgeRegularWith_iff_compl_isPseudoSRGWith`,
  `SimpleGraph.IsPseudoSRGWith.compl_isEdgeRegularWith`,
  `SimpleGraph.isPseudoSRGWith_iff_compl_isEdgeRegularWith`,
  `SimpleGraph.isPseudoSRGWith_iff_compl_isEdgeRegularWith_of_ne_top`,
  `SimpleGraph.IsEdgeRegular.compl_isPseudoStronglyRegular`,
  `SimpleGraph.IsPseudoStronglyRegular.compl_isEdgeRegular`,
  `SimpleGraph.isEdgeRegular_iff_compl_isPseudoStronglyRegular`,
  `SimpleGraph.isPseudoStronglyRegular_iff_compl_isEdgeRegular`.
- `SimpleGraph.IsPseudoSRGWith.adj_transitive_of_zero`, `SimpleGraph.isPseudoSRGWith_zero_iff`,
  `SimpleGraph.IsPseudoSRGWith.mu_eq_zero_iff_adj_transitive`,
  `SimpleGraph.isPseudoSRGWith_zero_iff_isClique_connectedComponent`,
  `SimpleGraph.IsPseudoSRGWith.isClique_connectedComponent_of_zero`,
  `SimpleGraph.IsPseudoSRGWith.isNClique_insert_neighborFinset_of_zero`,
  `SimpleGraph.IsPseudoSRGWith.ncard_connectedComponent_of_zero`,
  `SimpleGraph.IsPseudoSRGWith.isCliqueSpread_of_zero`,
  `SimpleGraph.IsPseudoSRGWith.dvd_card_of_zero`, `SimpleGraph.IsPseudoSRGWith.isSRGWith_of_zero`,
  `SimpleGraph.IsPseudoSRGWith.isStronglyRegular_of_zero`,
  `SimpleGraph.IsPseudoSRGWith.exists_adj_and_not_adj_of_ne_top_of_zero`,
  `SimpleGraph.IsPseudoSRGWith.pos_of_not_isStronglyRegular`,
  `SimpleGraph.IsPseudoSRGWith.connected_of_pos`,
  `SimpleGraph.IsPseudoSRGWith.connected_of_not_isStronglyRegular`,
  `SimpleGraph.IsPseudoSRGWith.ediam_eq_two`.
- `SimpleGraph.isPseudoSRGWith_top`, `SimpleGraph.isPseudoSRGWith_top_fin`,
  `SimpleGraph.isPseudoSRGWith_bot`, `SimpleGraph.isPseudoSRGWith_bot_fin`,
  `SimpleGraph.isEdgeRegularWith_cycleGraph_five`,
  `SimpleGraph.isPseudoSRGWith_cycleGraph_five`,
  `SimpleGraph.isPseudoSRGWith_compl_cycleGraph_six`,
  `SimpleGraph.not_isPseudoStronglyRegular_cycleGraph_six`,
  `SimpleGraph.not_isEdgeRegular_compl_cycleGraph_six`,
  `SimpleGraph.not_isStronglyRegular_compl_cycleGraph_six`.

## References

* Jeepamol J Palathingal, Aparna Lakshmanan S, Greg Markowsky, *The transformation of
  edge-regular and pseudo strongly regular graphs under graph operations*, arXiv:2110.02101
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definitions and Basic API -/

section Defs

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is pseudo strongly regular with parameters `(n, k, μ)` if
`Fintype.card V = n`, `0 < n`, `G` is `k`-regular, and every pair of distinct non-adjacent
vertices has `μ` common neighbors. -/
def IsPseudoSRGWith (G : SimpleGraph V) [DecidableRel G.Adj] (n k μ : ℕ) : Prop :=
  Fintype.card V = n ∧ 0 < n ∧ G.IsRegularOfDegree k ∧
    Pairwise fun v w ↦ ¬ G.Adj v w → Fintype.card (G.commonNeighbors v w) = μ

/-- Definitional unfolding of `SimpleGraph.IsPseudoSRGWith`. -/
theorem isPseudoSRGWith_def (G : SimpleGraph V) [DecidableRel G.Adj] (n k μ : ℕ) :
    G.IsPseudoSRGWith n k μ = (Fintype.card V = n ∧ 0 < n ∧ G.IsRegularOfDegree k ∧
      Pairwise fun v w ↦ ¬ G.Adj v w → Fintype.card (G.commonNeighbors v w) = μ) := rfl

/-- Logical characterization of `SimpleGraph.IsPseudoSRGWith`. -/
@[simp, grind =]
theorem isPseudoSRGWith_iff {G : SimpleGraph V} [DecidableRel G.Adj] {n k μ : ℕ} :
    G.IsPseudoSRGWith n k μ ↔ Fintype.card V = n ∧ 0 < n ∧ G.IsRegularOfDegree k ∧
      Pairwise fun v w ↦ ¬ G.Adj v w → Fintype.card (G.commonNeighbors v w) = μ := Iff.rfl

/-- A finite simple graph `G` is pseudo strongly regular if it satisfies
`G.IsPseudoSRGWith n k μ` for some parameters `(n, k, μ)`. -/
def IsPseudoStronglyRegular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ n k μ, G.IsPseudoSRGWith n k μ

/-- Definitional unfolding of `SimpleGraph.IsPseudoStronglyRegular`. -/
theorem isPseudoStronglyRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsPseudoStronglyRegular = (∃ n k μ, G.IsPseudoSRGWith n k μ) := rfl

/-- Logical characterization of `SimpleGraph.IsPseudoStronglyRegular`. -/
@[simp, grind =]
theorem isPseudoStronglyRegular_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsPseudoStronglyRegular ↔ ∃ n k μ, G.IsPseudoSRGWith n k μ := Iff.rfl

end Defs

/-- In any nonempty finite `k`-regular graph, the degree `k` is strictly less than the number of
vertices. -/
theorem IsRegularOfDegree.deg_lt_card {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : G.IsRegularOfDegree k) : k < Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [← h v]
  exact G.degree_lt_card_verts v

private lemma card_neighborFinset_union_add_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (v w : V) :
    (G.neighborFinset v ∪ G.neighborFinset w).card + Fintype.card (G.commonNeighbors v w) =
      2 * k := by
  have hinc := Finset.card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  rw [G.card_neighborFinset_inter_eq_card_commonNeighbors v w,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hreg v, hreg w, ← two_mul]
    at hinc
  exact hinc

/-! ### 2. Projections and Parameter Bounds -/

section Projections

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k μ : ℕ}

/-- Vertex count of a pseudo strongly regular graph. -/
theorem IsPseudoSRGWith.card_eq (h : G.IsPseudoSRGWith n k μ) : Fintype.card V = n := h.1

/-- Strict positivity of the vertex count of a pseudo strongly regular graph. -/
theorem IsPseudoSRGWith.pos (h : G.IsPseudoSRGWith n k μ) : 0 < n := h.2.1

/-- A pseudo strongly regular graph has a nonempty vertex type. -/
theorem IsPseudoSRGWith.nonempty (h : G.IsPseudoSRGWith n k μ) : Nonempty V :=
  Fintype.card_pos_iff.mp (h.card_eq ▸ h.pos)

/-- Regularity projection from `IsPseudoSRGWith`. -/
theorem IsPseudoSRGWith.regular (h : G.IsPseudoSRGWith n k μ) : G.IsRegularOfDegree k := h.2.2.1

/-- Every vertex in an `(n, k, μ)`-pseudo strongly regular graph has degree `k`. -/
theorem IsPseudoSRGWith.degree_eq (h : G.IsPseudoSRGWith n k μ) (v : V) : G.degree v = k :=
  h.regular v

/-- Every vertex in an `(n, k, μ)`-pseudo strongly regular graph has `k` neighbors. -/
theorem IsPseudoSRGWith.card_neighborFinset_eq (h : G.IsPseudoSRGWith n k μ) (v : V) :
    (G.neighborFinset v).card = k := by
  rw [card_neighborFinset_eq_degree, h.degree_eq v]

/-- Distinct non-adjacent vertices in an `(n, k, μ)`-pseudo strongly regular graph share `μ`
common neighbors. -/
theorem IsPseudoSRGWith.card_commonNeighbors_eq_of_not_adj (h : G.IsPseudoSRGWith n k μ)
    {v w : V} (hne : v ≠ w) (hna : ¬ G.Adj v w) : Fintype.card (G.commonNeighbors v w) = μ :=
  h.2.2.2 hne hna

/-- Neighbor-finset intersection version of `IsPseudoSRGWith.card_commonNeighbors_eq_of_not_adj`. -/
theorem IsPseudoSRGWith.card_neighborFinset_inter_eq_of_not_adj [DecidableEq V]
    (h : G.IsPseudoSRGWith n k μ) {v w : V} (hne : v ≠ w) (hna : ¬ G.Adj v w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card = μ := by
  rw [G.card_neighborFinset_inter_eq_card_commonNeighbors v w,
    h.card_commonNeighbors_eq_of_not_adj hne hna]

/-- Forgetful bridge from `IsPseudoSRGWith` to `IsPseudoStronglyRegular`. -/
theorem IsPseudoSRGWith.isPseudoStronglyRegular (h : G.IsPseudoSRGWith n k μ) :
    G.IsPseudoStronglyRegular :=
  ⟨n, k, μ, h⟩

/-- In any `(n, k, μ)`-pseudo strongly regular graph, `k < n`. -/
theorem IsPseudoSRGWith.deg_lt_card (h : G.IsPseudoSRGWith n k μ) : k < n := by
  obtain ⟨v⟩ := h.nonempty
  rw [← h.degree_eq v, ← h.card_eq]
  exact G.degree_lt_card_verts v

/-- In a non-complete `(n, k, μ)`-pseudo strongly regular graph, `k + 1 < n`. -/
theorem IsPseudoSRGWith.deg_add_one_lt_card_of_ne_top (h : G.IsPseudoSRGWith n k μ)
    (htop : G ≠ ⊤) : k + 1 < n := by
  classical
  obtain ⟨v, w, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
  have hsub : G.neighborFinset v ⊆ (Finset.univ.erase v).erase w := by
    intro u hu
    rw [mem_neighborFinset] at hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hu.ne.symm, Finset.mem_univ u⟩⟩
    rintro rfl
    exact hna hu
  have hcard := Finset.card_le_card hsub
  rw [h.card_neighborFinset_eq v,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h.card_eq] at hcard
  have h2 : 2 ≤ n := by
    rw [← h.card_eq, ← Finset.card_univ]
    exact Finset.one_lt_card.mpr ⟨v, Finset.mem_univ v, w, Finset.mem_univ w, hne⟩
  omega

/-- In a non-complete `(n, k, μ)`-pseudo strongly regular graph, `μ ≤ k`. -/
theorem IsPseudoSRGWith.le_deg_of_ne_top (h : G.IsPseudoSRGWith n k μ) (htop : G ≠ ⊤) :
    μ ≤ k := by
  obtain ⟨v, w, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
  rw [← h.card_commonNeighbors_eq_of_not_adj hne hna, ← h.degree_eq v]
  exact G.card_commonNeighbors_le_degree_left v w

/-- For any vertices `v, w` in an `(n, k, μ)`-pseudo strongly regular graph, the union of their
neighbor finsets has size `2 * k - Fintype.card (G.commonNeighbors v w)`. -/
theorem IsPseudoSRGWith.card_neighborFinset_union_eq [DecidableEq V]
    (h : G.IsPseudoSRGWith n k μ) (v w : V) :
    (G.neighborFinset v ∪ G.neighborFinset w).card = 2 * k - Fintype.card (G.commonNeighbors v w) :=
  Nat.eq_sub_of_add_eq (card_neighborFinset_union_add_commonNeighbors h.regular v w)

/-- For distinct non-adjacent vertices `v, w` in an `(n, k, μ)`-pseudo strongly regular graph, the
union of their neighbor finsets has size `2 * k - μ`. -/
theorem IsPseudoSRGWith.card_neighborFinset_union_of_not_adj [DecidableEq V]
    (h : G.IsPseudoSRGWith n k μ) {v w : V} (hne : v ≠ w) (hna : ¬ G.Adj v w) :
    (G.neighborFinset v ∪ G.neighborFinset w).card = 2 * k - μ := by
  rw [h.card_neighborFinset_union_eq v w, h.card_commonNeighbors_eq_of_not_adj hne hna]

/-- In a non-complete `(n, k, μ)`-pseudo strongly regular graph, `2 * k + 2 ≤ n + μ`. -/
theorem IsPseudoSRGWith.two_mul_deg_add_two_le_add_of_ne_top (h : G.IsPseudoSRGWith n k μ)
    (htop : G ≠ ⊤) : 2 * k + 2 ≤ n + μ := by
  classical
  obtain ⟨v, w, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
  have hsum := card_neighborFinset_union_add_commonNeighbors h.regular v w
  rw [h.card_commonNeighbors_eq_of_not_adj hne hna] at hsum
  have hdisj : Disjoint (G.neighborFinset v ∪ G.neighborFinset w) ({v, w} : Finset V) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
    simp only [Finset.mem_union, mem_neighborFinset] at hu
    rcases hu' with rfl | rfl
    · exact hu.elim (G.loopless.irrefl _) fun hadj ↦ hna hadj.symm
    · exact hu.elim hna (G.loopless.irrefl _)
  have hcard : (G.neighborFinset v ∪ G.neighborFinset w).card + 2 ≤ n := by
    rw [← Finset.card_pair hne, ← Finset.card_union_of_disjoint hdisj, ← h.card_eq,
      ← Finset.card_univ]
    exact Finset.card_le_univ _
  omega

/-- A pseudo strongly regular graph that is not strongly regular cannot be the complete graph. -/
theorem IsPseudoSRGWith.ne_top_of_not_isStronglyRegular (h : G.IsPseudoSRGWith n k μ)
    (hns : ¬ G.IsStronglyRegular) : G ≠ ⊤ := fun htop ↦ by
  classical
  refine hns ⟨n, k, n - 2, μ, h.card_eq, h.regular, fun x y hadj ↦ ?_, h.2.2.2⟩
  have hset : (G.commonNeighbors x y).toFinset = Finset.univ \ ({x, y} : Finset V) := by
    ext u
    simp only [Set.mem_toFinset, mem_commonNeighbors, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and, htop, top_adj]
    tauto
  rw [← Set.toFinset_card, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_pair hadj.ne, h.card_eq]

end Projections

/-! ### 3. Bridges with Strong Regularity and Isomorphism Invariance -/

section Bridges

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k l μ : ℕ}

/-- Upward bridge from `IsSRGWith` with `0 < n` to `IsPseudoSRGWith`. -/
theorem IsSRGWith.isPseudoSRGWith (h : G.IsSRGWith n k l μ) (hn : 0 < n) :
    G.IsPseudoSRGWith n k μ :=
  ⟨h.card, hn, h.regular, h.of_not_adj⟩

/-- Upward bridge from `IsSRGWith` on a nonempty vertex type to `IsPseudoSRGWith`. -/
theorem IsSRGWith.isPseudoSRGWith_of_nonempty [Nonempty V] (h : G.IsSRGWith n k l μ) :
    G.IsPseudoSRGWith n k μ :=
  h.isPseudoSRGWith (h.card ▸ Fintype.card_pos)

/-- Upward bridge from `IsSRGWith` on a nonempty vertex type to `IsPseudoStronglyRegular`. -/
theorem IsSRGWith.isPseudoStronglyRegular [Nonempty V] (h : G.IsSRGWith n k l μ) :
    G.IsPseudoStronglyRegular :=
  h.isPseudoSRGWith_of_nonempty.isPseudoStronglyRegular

/-- Every nonempty strongly regular graph satisfies `IsPseudoSRGWith` for some parameters. -/
theorem IsStronglyRegular.exists_isPseudoSRGWith [Nonempty V] (h : G.IsStronglyRegular) :
    ∃ n k μ, G.IsPseudoSRGWith n k μ :=
  let ⟨n, k, _, μ, h'⟩ := h
  ⟨n, k, μ, h'.isPseudoSRGWith_of_nonempty⟩

/-- Every nonempty strongly regular graph is pseudo strongly regular. -/
theorem IsStronglyRegular.isPseudoStronglyRegular [Nonempty V] (h : G.IsStronglyRegular) :
    G.IsPseudoStronglyRegular :=
  h.exists_isPseudoSRGWith

/-- Given `IsPseudoSRGWith n k μ`, `IsSRGWith n k l μ` reduces to the constant `l` on adjacent
pairs. -/
theorem IsPseudoSRGWith.isSRGWith_iff (h : G.IsPseudoSRGWith n k μ) :
    G.IsSRGWith n k l μ ↔ ∀ v w, G.Adj v w → Fintype.card (G.commonNeighbors v w) = l :=
  ⟨fun h' ↦ h'.of_adj, fun h' ↦ ⟨h.card_eq, h.regular, h', h.2.2.2⟩⟩

/-- Given `IsPseudoSRGWith n k μ`, `IsStronglyRegular` reduces to a common-neighbor constant `l`
on adjacent pairs. -/
theorem IsPseudoSRGWith.isStronglyRegular_iff (h : G.IsPseudoSRGWith n k μ) :
    G.IsStronglyRegular ↔ ∃ l, ∀ v w, G.Adj v w → Fintype.card (G.commonNeighbors v w) = l :=
  ⟨fun ⟨_, _, l, _, h'⟩ ↦ ⟨l, h'.of_adj⟩,
    fun ⟨l, hl⟩ ↦ ⟨n, k, l, μ, h.isSRGWith_iff.mpr hl⟩⟩

/-- When `0 < n`, `IsSRGWith n k l μ` is equivalent to being both `(n, k, l)`-edge-regular and
`(n, k, μ)`-pseudo strongly regular. -/
theorem isSRGWith_iff_isEdgeRegularWith_and_isPseudoSRGWith (hn : 0 < n) :
    G.IsSRGWith n k l μ ↔ G.IsEdgeRegularWith n k l ∧ G.IsPseudoSRGWith n k μ :=
  ⟨fun h ↦ ⟨h.isEdgeRegularWith hn, h.isPseudoSRGWith hn⟩,
    fun ⟨he, hp⟩ ↦ ⟨he.card_eq, he.regular, fun _ _ ↦ he.card_commonNeighbors_eq, hp.2.2.2⟩⟩

/-- On a nonempty finite vertex type, a graph is strongly regular if and only if it is both
edge-regular and pseudo strongly regular. -/
theorem isStronglyRegular_iff_isEdgeRegular_and_isPseudoStronglyRegular [Nonempty V] :
    G.IsStronglyRegular ↔ G.IsEdgeRegular ∧ G.IsPseudoStronglyRegular := by
  refine ⟨fun h ↦ ⟨h.isEdgeRegular, h.isPseudoStronglyRegular⟩, ?_⟩
  rintro ⟨⟨v₁, k₁, l, he⟩, ⟨v₂, k₂, μ, hp⟩⟩
  have hveq : v₁ = v₂ := he.card_eq.symm.trans hp.card_eq
  obtain ⟨x⟩ := ‹Nonempty V›
  have hkeq : k₁ = k₂ := (he.degree_eq x).symm.trans (hp.degree_eq x)
  subst hveq; subst hkeq
  exact ⟨v₁, k₁, l, μ,
    (isSRGWith_iff_isEdgeRegularWith_and_isPseudoSRGWith he.pos).mpr ⟨he, hp⟩⟩

end Bridges

section Iso

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma iso_isPseudoSRGWith_mp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) {n k μ : ℕ} (h : G₁.IsPseudoSRGWith n k μ) : G₂.IsPseudoSRGWith n k μ := by
  refine ⟨φ.card_eq.symm.trans h.card_eq, h.pos, fun y ↦ ?_, fun y₁ y₂ hne hna ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.degree_eq x, h.degree_eq x]
  · obtain ⟨x₁, rfl⟩ := φ.surjective y₁
    obtain ⟨x₂, rfl⟩ := φ.surjective y₂
    rw [φ.card_commonNeighbors_eq x₁ x₂]
    exact h.card_commonNeighbors_eq_of_not_adj (fun h' ↦ hne (congrArg φ h'))
      (mt φ.map_adj_iff.mpr hna)

/-- Graph isomorphisms preserve and reflect `IsPseudoSRGWith`. -/
theorem Iso.isPseudoSRGWith_iff (φ : G ≃g H) {n k μ : ℕ} :
    G.IsPseudoSRGWith n k μ ↔ H.IsPseudoSRGWith n k μ :=
  ⟨iso_isPseudoSRGWith_mp φ, iso_isPseudoSRGWith_mp φ.symm⟩

/-- Graph isomorphisms preserve and reflect `IsPseudoStronglyRegular`. -/
theorem Iso.isPseudoStronglyRegular_iff (φ : G ≃g H) :
    G.IsPseudoStronglyRegular ↔ H.IsPseudoStronglyRegular :=
  exists₃_congr fun _ _ _ ↦ φ.isPseudoSRGWith_iff

end Iso

/-! ### 4. Complement Duality with Edge-Regular Graphs -/

section ComplementDuality

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any `(n, k, l)`-edge-regular graph satisfies `k < n`. -/
theorem IsEdgeRegularWith.deg_lt_card {n k l : ℕ} (h : G.IsEdgeRegularWith n k l) : k < n := by
  obtain ⟨v⟩ := h.nonempty
  rw [← h.degree_eq v, ← h.card_eq]
  exact G.degree_lt_card_verts v

/-- Any `(n, k, l)`-edge-regular graph satisfies `2 * k ≤ n + l`. -/
theorem IsEdgeRegularWith.two_mul_deg_le_add {n k l : ℕ} (h : G.IsEdgeRegularWith n k l) :
    2 * k ≤ n + l := by
  classical
  by_cases hadj : ∃ v w : V, G.Adj v w
  · obtain ⟨v, w, hvw⟩ := hadj
    have hsum := card_neighborFinset_union_add_commonNeighbors h.regular v w
    rw [h.card_commonNeighbors_eq hvw] at hsum
    have hle : (G.neighborFinset v ∪ G.neighborFinset w).card ≤ n := by
      rw [← h.card_eq, ← Finset.card_univ]
      exact Finset.card_le_univ _
    omega
  · obtain ⟨v⟩ := h.nonempty
    have hemp : G.neighborFinset v = ∅ := by
      ext w
      simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun hw ↦ hadj ⟨v, w, hw⟩
    have hk0 : k = 0 := by rw [← h.card_neighborFinset_eq v, hemp, Finset.card_empty]
    omega

private lemma compl_commonNeighbors_card_of_adj [DecidableEq V] {v w : V} (hadj : G.Adj v w) :
    Fintype.card (Gᶜ.commonNeighbors v w) =
      Fintype.card V - (G.neighborFinset v ∪ G.neighborFinset w).card := by
  have hset : (Gᶜ.commonNeighbors v w).toFinset = (G.neighborFinset v ∪ G.neighborFinset w)ᶜ := by
    ext u
    simp only [Set.mem_toFinset, mem_commonNeighbors, compl_adj, Finset.mem_compl,
      Finset.mem_union, mem_neighborFinset, not_or]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.2, h₂.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨⟨?_, h₁⟩, ⟨?_, h₂⟩⟩⟩
    · rintro rfl; exact h₂ hadj.symm
    · rintro rfl; exact h₁ hadj
  rw [← Set.toFinset_card, hset, Finset.card_compl, Fintype.card_eq_nat_card,
    Nat.card_eq_fintype_card]

private lemma compl_commonNeighbors_card_of_not_adj [DecidableEq V] {v w : V} (hne : v ≠ w)
    (hna : ¬ G.Adj v w) :
    Fintype.card (Gᶜ.commonNeighbors v w) =
      Fintype.card V - ((G.neighborFinset v ∪ G.neighborFinset w).card + 2) := by
  have hset : (Gᶜ.commonNeighbors v w).toFinset =
      (G.neighborFinset v ∪ G.neighborFinset w)ᶜ \ ({v, w} : Finset V) := by
    ext u
    simp only [Set.mem_toFinset, mem_commonNeighbors, compl_adj, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_union, mem_neighborFinset, not_or, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hsub : ({v, w} : Finset V) ⊆ (G.neighborFinset v ∪ G.neighborFinset w)ᶜ := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_compl, Finset.mem_union, mem_neighborFinset, not_or]
    rcases hu with rfl | rfl
    · exact ⟨G.loopless.irrefl _, fun h ↦ hna h.symm⟩
    · exact ⟨hna, G.loopless.irrefl _⟩
  rw [← Set.toFinset_card, hset, Finset.card_sdiff_of_subset hsub, Finset.card_compl,
    Finset.card_pair hne, Nat.sub_sub]

/-- The complement of an `(n, k, l)`-edge-regular graph is
`(n, n - k - 1, n + l - 2 * k)`-pseudo strongly regular. -/
theorem IsEdgeRegularWith.compl_isPseudoSRGWith [DecidableEq V] {n k l : ℕ}
    (h : G.IsEdgeRegularWith n k l) :
    Gᶜ.IsPseudoSRGWith n (n - k - 1) (n + l - 2 * k) := by
  refine ⟨h.card_eq, h.pos, ?_, fun v w hne hna ↦ ?_⟩
  · rw [← h.card_eq, Nat.sub_sub, add_comm, ← Nat.sub_sub]
    exact h.regular.compl
  · have hadj : G.Adj v w := by_contra fun h' ↦ hna ⟨hne, h'⟩
    have hcnt := compl_commonNeighbors_card_of_adj hadj
    have hsum := card_neighborFinset_union_add_commonNeighbors h.regular v w
    rw [h.card_commonNeighbors_eq hadj] at hsum
    rw [hcnt, h.card_eq]
    omega

/-- Complement duality characterizing `(n, k, l)`-edge-regularity of `G` via
`(n, n - k - 1, n + l - 2 * k)`-pseudo strong regularity of `Gᶜ`. -/
theorem isEdgeRegularWith_iff_compl_isPseudoSRGWith [DecidableEq V] {n k l : ℕ} :
    G.IsEdgeRegularWith n k l ↔
      k < n ∧ 2 * k ≤ n + l ∧ Gᶜ.IsPseudoSRGWith n (n - k - 1) (n + l - 2 * k) := by
  refine ⟨fun h ↦ ⟨h.deg_lt_card, h.two_mul_deg_le_add, h.compl_isPseudoSRGWith⟩, ?_⟩
  rintro ⟨hk, hle, hc⟩
  have hreg : G.IsRegularOfDegree k := fun v ↦ by
    have hdc := G.degree_compl (v := v)
    have hlt := G.degree_lt_card_verts v
    rw [hc.degree_eq v, hc.card_eq] at hdc
    rw [hc.card_eq] at hlt
    omega
  refine isEdgeRegularWith_iff.mpr ⟨hc.card_eq, hc.pos, hreg, fun v w hadj ↦ ?_⟩
  have hc' := hc.card_commonNeighbors_eq_of_not_adj hadj.ne fun h' ↦ h'.2 hadj
  have hcnt := compl_commonNeighbors_card_of_adj hadj
  have hsum := card_neighborFinset_union_add_commonNeighbors hreg v w
  have hunion : (G.neighborFinset v ∪ G.neighborFinset w).card ≤ n := by
    rw [← hc.card_eq, ← Finset.card_univ]
    exact Finset.card_le_univ _
  rw [hcnt, hc.card_eq] at hc'
  omega

/-- The complement of an `(n, k, μ)`-pseudo strongly regular graph is
`(n, n - k - 1, n + μ - 2 * k - 2)`-edge-regular. -/
theorem IsPseudoSRGWith.compl_isEdgeRegularWith [DecidableEq V] {n k μ : ℕ}
    (h : G.IsPseudoSRGWith n k μ) :
    Gᶜ.IsEdgeRegularWith n (n - k - 1) (n + μ - 2 * k - 2) := by
  refine isEdgeRegularWith_iff.mpr ⟨h.card_eq, h.pos, ?_, fun v w hadj ↦ ?_⟩
  · rw [← h.card_eq, Nat.sub_sub, add_comm, ← Nat.sub_sub]
    exact h.regular.compl
  · rw [compl_adj] at hadj
    have hcnt := compl_commonNeighbors_card_of_not_adj hadj.1 hadj.2
    have hsum := card_neighborFinset_union_add_commonNeighbors h.regular v w
    rw [h.card_commonNeighbors_eq_of_not_adj hadj.1 hadj.2] at hsum
    rw [hcnt, h.card_eq]
    omega

/-- Complement duality characterizing `(n, k, μ)`-pseudo strong regularity of `G` via
`(n, n - k - 1, n + μ - 2 * k - 2)`-edge-regularity of `Gᶜ`. -/
theorem isPseudoSRGWith_iff_compl_isEdgeRegularWith [DecidableEq V] {n k μ : ℕ} :
    G.IsPseudoSRGWith n k μ ↔
      k < n ∧ (k + 1 < n → 2 * k + 2 ≤ n + μ) ∧
        Gᶜ.IsEdgeRegularWith n (n - k - 1) (n + μ - 2 * k - 2) := by
  refine ⟨fun h ↦ ⟨h.deg_lt_card, fun hk1 ↦ h.two_mul_deg_add_two_le_add_of_ne_top ?_,
      h.compl_isEdgeRegularWith⟩, ?_⟩
  · intro htop
    obtain ⟨v⟩ := h.nonempty
    have hne : G.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hw ↦ hw.ne.symm, fun hw ↦ htop ▸ (top_adj v w).mpr hw.symm⟩
    have hd : k = n - 1 := by
      rw [← h.card_neighborFinset_eq v, hne, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, h.card_eq]
    omega
  · rintro ⟨hk, hle, hc⟩
    have hreg : G.IsRegularOfDegree k := fun v ↦ by
      have hdc := G.degree_compl (v := v)
      have hlt := G.degree_lt_card_verts v
      rw [hc.degree_eq v, hc.card_eq] at hdc
      rw [hc.card_eq] at hlt
      omega
    refine ⟨hc.card_eq, hc.pos, hreg, fun v w hne hna ↦ ?_⟩
    have hadjc : Gᶜ.Adj v w := ⟨hne, hna⟩
    have hk1 : k + 1 < n := by
      have hpos : 0 < Gᶜ.degree v := hadjc.degree_pos_left
      rw [hc.degree_eq v] at hpos
      omega
    have h2 : 2 * k + 2 ≤ n + μ := hle hk1
    have hcnt := compl_commonNeighbors_card_of_not_adj hne hna
    have hc' := hc.card_commonNeighbors_eq hadjc
    have hsum := card_neighborFinset_union_add_commonNeighbors hreg v w
    have hdisj : Disjoint (G.neighborFinset v ∪ G.neighborFinset w) ({v, w} : Finset V) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      simp only [Finset.mem_union, mem_neighborFinset] at hu
      rcases hu' with rfl | rfl
      · exact hu.elim (G.loopless.irrefl _) fun hadj ↦ hna hadj.symm
      · exact hu.elim hna (G.loopless.irrefl _)
    have hle_n : (G.neighborFinset v ∪ G.neighborFinset w).card + 2 ≤ n := by
      rw [← Finset.card_pair hne, ← Finset.card_union_of_disjoint hdisj, ← hc.card_eq,
        ← Finset.card_univ]
      exact Finset.card_le_univ _
    rw [hcnt, hc.card_eq] at hc'
    omega

/-- For a non-complete graph `G ≠ ⊤`, `(n, k, μ)`-pseudo strong regularity of `G` is equivalent
to `k + 1 < n ∧ 2 * k + 2 ≤ n + μ` together with `(n, n - k - 1, n + μ - 2 * k - 2)`-edge
regularity of `Gᶜ`. -/
theorem isPseudoSRGWith_iff_compl_isEdgeRegularWith_of_ne_top [DecidableEq V] (htop : G ≠ ⊤)
    {n k μ : ℕ} :
    G.IsPseudoSRGWith n k μ ↔
      k + 1 < n ∧ 2 * k + 2 ≤ n + μ ∧ Gᶜ.IsEdgeRegularWith n (n - k - 1) (n + μ - 2 * k - 2) := by
  refine ⟨fun h ↦ ⟨h.deg_add_one_lt_card_of_ne_top htop,
      h.two_mul_deg_add_two_le_add_of_ne_top htop, h.compl_isEdgeRegularWith⟩, ?_⟩
  rintro ⟨hk1, hle, hc⟩
  exact isPseudoSRGWith_iff_compl_isEdgeRegularWith.mpr ⟨by omega, fun _ ↦ hle, hc⟩

/-- The complement of an edge-regular graph is pseudo strongly regular. -/
theorem IsEdgeRegular.compl_isPseudoStronglyRegular [DecidableEq V] (h : G.IsEdgeRegular) :
    Gᶜ.IsPseudoStronglyRegular :=
  let ⟨_, _, _, h'⟩ := h
  h'.compl_isPseudoSRGWith.isPseudoStronglyRegular

/-- The complement of a pseudo strongly regular graph is edge-regular. -/
theorem IsPseudoStronglyRegular.compl_isEdgeRegular [DecidableEq V]
    (h : G.IsPseudoStronglyRegular) : Gᶜ.IsEdgeRegular :=
  let ⟨_, _, _, h'⟩ := h
  h'.compl_isEdgeRegularWith.isEdgeRegular

private lemma isEdgeRegular_congr_graph {G₁ G₂ : SimpleGraph V} [d₁ : DecidableRel G₁.Adj]
    [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) : G₁.IsEdgeRegular ↔ G₂.IsEdgeRegular := by
  subst h
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma isPseudoStronglyRegular_congr_graph {G₁ G₂ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.IsPseudoStronglyRegular ↔ G₂.IsPseudoStronglyRegular := by
  subst h
  cases Subsingleton.elim d₁ d₂
  rfl

/-- A finite simple graph `G` is edge-regular if and only if its complement `Gᶜ` is pseudo
strongly regular. -/
theorem isEdgeRegular_iff_compl_isPseudoStronglyRegular [DecidableEq V] :
    G.IsEdgeRegular ↔ Gᶜ.IsPseudoStronglyRegular :=
  ⟨IsEdgeRegular.compl_isPseudoStronglyRegular, fun h ↦
    (isEdgeRegular_congr_graph (compl_compl G)).mp
      (IsPseudoStronglyRegular.compl_isEdgeRegular h)⟩

/-- A finite simple graph `G` is pseudo strongly regular if and only if its complement `Gᶜ` is
edge-regular. -/
theorem isPseudoStronglyRegular_iff_compl_isEdgeRegular [DecidableEq V] :
    G.IsPseudoStronglyRegular ↔ Gᶜ.IsEdgeRegular :=
  ⟨IsPseudoStronglyRegular.compl_isEdgeRegular, fun h ↦
    (isPseudoStronglyRegular_congr_graph (compl_compl G)).mp
      (IsEdgeRegular.compl_isPseudoStronglyRegular h)⟩

end ComplementDuality

/-! ### 5. Characterization of `μ = 0` and Connectedness for `0 < μ` -/

section MuZeroAndConnected

private lemma adj_of_reachable_of_adj_transitive {V : Type*} {G : SimpleGraph V}
    (htrans : ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c)
    {u v : V} (hr : G.Reachable u v) (hne : u ≠ v) : G.Adj u v := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head a b hab _ ih =>
    by_cases hbc_eq : b = v
    · subst hbc_eq; exact hab
    · exact htrans hab (ih hbc_eq) hne

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k μ : ℕ}

/-- In an `(n, k, 0)`-pseudo strongly regular graph, adjacency is transitive on distinct
vertices. -/
theorem IsPseudoSRGWith.adj_transitive_of_zero (h : G.IsPseudoSRGWith n k 0) :
    ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by
  intro a b c hab hbc hac
  by_contra hna
  have hmem : b ∈ G.commonNeighbors a c := ⟨hab, hbc.symm⟩
  have hpos : 0 < Fintype.card (G.commonNeighbors a c) :=
    Fintype.card_pos_iff.mpr ⟨⟨b, hmem⟩⟩
  rw [h.card_commonNeighbors_eq_of_not_adj hac hna] at hpos
  omega

/-- For a `k`-regular graph on `n > 0` vertices, `IsPseudoSRGWith n k 0` holds if and only if
adjacency is transitive on distinct vertices. -/
theorem isPseudoSRGWith_zero_iff (hn : Fintype.card V = n) (hpos : 0 < n)
    (hreg : G.IsRegularOfDegree k) :
    G.IsPseudoSRGWith n k 0 ↔ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by
  refine ⟨IsPseudoSRGWith.adj_transitive_of_zero, fun htrans ↦ ⟨hn, hpos, hreg, ?_⟩⟩
  intro v w hne hna
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ hna (htrans hb.1 hb.2.symm hne)⟩

/-- In a non-complete `(n, k, μ)`-pseudo strongly regular graph, `μ = 0` if and only if adjacency
is transitive on distinct vertices. -/
theorem IsPseudoSRGWith.mu_eq_zero_iff_adj_transitive (h : G.IsPseudoSRGWith n k μ)
    (htop : G ≠ ⊤) :
    μ = 0 ↔ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by
  refine ⟨fun h0 ↦ (h0 ▸ h).adj_transitive_of_zero, fun htrans ↦ ?_⟩
  obtain ⟨v, w, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
  rw [← h.card_commonNeighbors_eq_of_not_adj hne hna, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ hna (htrans hb.1 hb.2.symm hne)⟩

/-- For a `k`-regular graph on `n > 0` vertices, `IsPseudoSRGWith n k 0` holds if and only if
every connected component of `G` is a clique. -/
theorem isPseudoSRGWith_zero_iff_isClique_connectedComponent (hn : Fintype.card V = n)
    (hpos : 0 < n) (hreg : G.IsRegularOfDegree k) :
    G.IsPseudoSRGWith n k 0 ↔ ∀ c : G.ConnectedComponent, G.IsClique c.supp := by
  rw [isPseudoSRGWith_zero_iff hn hpos hreg]
  refine ⟨fun htrans c u hu v hv huv ↦ ?_, fun hcl a b c hab hbc hac ↦ ?_⟩
  · exact adj_of_reachable_of_adj_transitive htrans
      (ConnectedComponent.exact (hu.trans hv.symm)) huv
  · exact hcl (G.connectedComponentMk b) (ConnectedComponent.sound hab.reachable)
      (ConnectedComponent.sound hbc.symm.reachable) hac

/-- Every connected component of an `(n, k, 0)`-pseudo strongly regular graph is a clique. -/
theorem IsPseudoSRGWith.isClique_connectedComponent_of_zero (h : G.IsPseudoSRGWith n k 0)
    (c : G.ConnectedComponent) : G.IsClique c.supp :=
  (isPseudoSRGWith_zero_iff_isClique_connectedComponent h.card_eq h.pos h.regular).mp h c

private lemma coe_insert_neighborFinset_eq_supp (h : G.IsPseudoSRGWith n k 0) [DecidableEq V]
    (v : V) : ((insert v (G.neighborFinset v) : Finset V) : Set V) =
      (G.connectedComponentMk v).supp := by
  have hcl : G.IsClique (G.connectedComponentMk v).supp :=
    h.isClique_connectedComponent_of_zero (G.connectedComponentMk v)
  ext w
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_neighborFinset,
    ConnectedComponent.mem_supp_iff]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro (rfl | hadj)
    · rfl
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm
  · by_cases hwv : w = v
    · exact Or.inl hwv
    · exact Or.inr (hcl rfl hw (Ne.symm hwv))

/-- In an `(n, k, 0)`-pseudo strongly regular graph, every closed neighborhood
`insert v (G.neighborFinset v)` is a `(k + 1)`-clique. -/
theorem IsPseudoSRGWith.isNClique_insert_neighborFinset_of_zero [DecidableEq V]
    (h : G.IsPseudoSRGWith n k 0) (v : V) :
    G.IsNClique (k + 1) (insert v (G.neighborFinset v)) := by
  refine ⟨?_, ?_⟩
  · rw [coe_insert_neighborFinset_eq_supp h v]
    exact h.isClique_connectedComponent_of_zero _
  · rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      h.card_neighborFinset_eq v]

/-- Every connected component of an `(n, k, 0)`-pseudo strongly regular graph has cardinality
`k + 1`. -/
theorem IsPseudoSRGWith.ncard_connectedComponent_of_zero (h : G.IsPseudoSRGWith n k 0)
    (c : G.ConnectedComponent) : c.supp.ncard = k + 1 := by
  classical
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have hmk : G.connectedComponentMk v = c := hv
  rw [← hmk, ← coe_insert_neighborFinset_eq_supp h v, Set.ncard_coe_finset]
  exact (h.isNClique_insert_neighborFinset_of_zero v).card_eq

/-- In an `(n, k, 0)`-pseudo strongly regular graph, the closed neighborhoods
`insert x (G.neighborFinset x)` form a clique spread partitioning `V`. -/
theorem IsPseudoSRGWith.isCliqueSpread_of_zero [DecidableEq V]
    (h : G.IsPseudoSRGWith n k 0) :
    G.IsCliqueSpread ((Finset.univ : Finset V).image fun x ↦ insert x (G.neighborFinset x)) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ h₁ C₂ h₂ hne ↦ ?_, fun x ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨v, rfl⟩ := hC
    exact ⟨(h.isNClique_insert_neighborFinset_of_zero v).isClique, Finset.insert_nonempty _ _⟩
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨v₁, rfl⟩ := h₁
    obtain ⟨v₂, rfl⟩ := h₂
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hs₁ : u ∈ (G.connectedComponentMk v₁).supp := by
      rw [← coe_insert_neighborFinset_eq_supp h v₁]; exact hu₁
    have hs₂ : u ∈ (G.connectedComponentMk v₂).supp := by
      rw [← coe_insert_neighborFinset_eq_supp h v₂]; exact hu₂
    have hcomp : G.connectedComponentMk v₁ = G.connectedComponentMk v₂ :=
      (ConnectedComponent.mem_supp_iff _ _).mp hs₁ |>.symm.trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hs₂)
    apply hne
    apply Finset.coe_injective
    rw [coe_insert_neighborFinset_eq_supp h v₁, coe_insert_neighborFinset_eq_supp h v₂, hcomp]
  · exact ⟨insert x (G.neighborFinset x), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_insert_self _ _⟩

/-- In an `(n, k, 0)`-pseudo strongly regular graph, `k + 1` divides `n`. -/
theorem IsPseudoSRGWith.dvd_card_of_zero (h : G.IsPseudoSRGWith n k 0) : k + 1 ∣ n := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset G.ConnectedComponent))
    (f := G.connectedComponentMk) (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ c : G.ConnectedComponent,
      (Finset.univ.filter fun v ↦ G.connectedComponentMk v = c).card = k + 1 := fun c ↦ by
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hmk : G.connectedComponentMk v = c := hv
    have hset : (Finset.univ.filter fun w ↦ G.connectedComponentMk w = c) =
        insert v (G.neighborFinset v) := by
      apply Finset.coe_injective
      rw [coe_insert_neighborFinset_eq_supp h v, hmk]
      ext w
      simp [ConnectedComponent.mem_supp_iff]
    rw [hset, (h.isNClique_insert_neighborFinset_of_zero v).card_eq]
  rw [Finset.card_univ, h.card_eq, Finset.sum_congr rfl fun c _ ↦ hfib c, Finset.sum_const,
    smul_eq_mul] at hsum
  exact ⟨(Finset.univ : Finset G.ConnectedComponent).card, hsum.trans (mul_comm _ _)⟩

/-- Every `(n, k, 0)`-pseudo strongly regular graph is strongly regular with parameters
`(n, k, k - 1, 0)`. -/
theorem IsPseudoSRGWith.isSRGWith_of_zero (h : G.IsPseudoSRGWith n k 0) :
    G.IsSRGWith n k (k - 1) 0 := by
  classical
  refine h.isSRGWith_iff.mpr fun v w hvw ↦ ?_
  have hset : (G.commonNeighbors v w).toFinset = (G.neighborFinset v).erase w := by
    ext u
    simp only [Set.mem_toFinset, mem_commonNeighbors, Finset.mem_erase, mem_neighborFinset]
    refine ⟨fun ⟨hvu, hwu⟩ ↦ ⟨hwu.ne.symm, hvu⟩, fun ⟨huw, hvu⟩ ↦ ?_⟩
    exact ⟨hvu, h.adj_transitive_of_zero hvw.symm hvu huw.symm⟩
  rw [← Set.toFinset_card, hset,
    Finset.card_erase_of_mem ((mem_neighborFinset G v w).mpr hvw), h.card_neighborFinset_eq v]

/-- Every `(n, k, 0)`-pseudo strongly regular graph is strongly regular. -/
theorem IsPseudoSRGWith.isStronglyRegular_of_zero (h : G.IsPseudoSRGWith n k 0) :
    G.IsStronglyRegular :=
  h.isSRGWith_of_zero.isStronglyRegular

/-- In a non-complete `(n, k, 0)`-pseudo strongly regular graph of positive degree `k`, there exist
vertices `a, b, c` with `G.Adj a b`, `¬ G.Adj a c`, and `¬ G.Adj b c`. -/
theorem IsPseudoSRGWith.exists_adj_and_not_adj_of_ne_top_of_zero (h : G.IsPseudoSRGWith n k 0)
    (hk : 0 < k) (htop : G ≠ ⊤) :
    ∃ a b c : V, G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c := by
  classical
  obtain ⟨a⟩ := h.nonempty
  have hpos : 0 < G.degree a := by rw [h.degree_eq a]; exact hk
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp hpos
  have hlt : (insert a (G.neighborFinset a)).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
      h.card_neighborFinset_eq a, h.card_eq]
    exact h.deg_add_one_lt_card_of_ne_top htop
  have hss : insert a (G.neighborFinset a) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun heq ↦ by rw [heq, Finset.card_univ] at hlt; exact hlt.false
  obtain ⟨c, _, hc⟩ := Finset.exists_of_ssubset hss
  simp only [Finset.mem_insert, mem_neighborFinset, not_or] at hc
  refine ⟨a, b, c, hab, hc.2, fun hbc ↦ hc.2 ?_⟩
  exact h.adj_transitive_of_zero hab hbc (Ne.symm hc.1)

/-- Every pseudo strongly regular graph that is not strongly regular satisfies `0 < μ`. -/
theorem IsPseudoSRGWith.pos_of_not_isStronglyRegular (h : G.IsPseudoSRGWith n k μ)
    (hns : ¬ G.IsStronglyRegular) : 0 < μ := by
  by_contra h0
  have hμ : μ = 0 := by omega
  exact hns (hμ ▸ h).isStronglyRegular_of_zero

/-- Every pseudo strongly regular graph with `0 < μ` is connected. -/
theorem IsPseudoSRGWith.connected_of_pos (h : G.IsPseudoSRGWith n k μ) (hμ : 0 < μ) :
    G.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := h.nonempty }
  by_cases huv : u = v
  · subst huv; exact Reachable.rfl
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · have hpos : 0 < Fintype.card (G.commonNeighbors u v) := by
        rw [h.card_commonNeighbors_eq_of_not_adj huv hadj]; exact hμ
      obtain ⟨w, hw⟩ := Fintype.card_pos_iff.mp hpos
      exact hw.1.reachable.trans hw.2.symm.reachable

/-- Every pseudo strongly regular graph that is not strongly regular is connected. -/
theorem IsPseudoSRGWith.connected_of_not_isStronglyRegular (h : G.IsPseudoSRGWith n k μ)
    (hns : ¬ G.IsStronglyRegular) : G.Connected :=
  h.connected_of_pos (h.pos_of_not_isStronglyRegular hns)

/-- Every non-complete pseudo strongly regular graph with `0 < μ` has extended diameter `2`. -/
theorem IsPseudoSRGWith.ediam_eq_two (h : G.IsPseudoSRGWith n k μ) (htop : G ≠ ⊤) (hμ : 0 < μ) :
    G.ediam = 2 := by
  refine le_antisymm ?_ ?_
  · rw [ediam_le_iff]
    intro u v
    by_contra! hc
    obtain ⟨hne, hna, hcard⟩ := two_lt_edist_iff.mp hc
    have hpos : 0 < Fintype.card (G.commonNeighbors u v) := by
      rw [h.card_commonNeighbors_eq_of_not_adj hne hna]; exact hμ
    obtain ⟨w, hw⟩ := Fintype.card_pos_iff.mp hpos
    rw [hcard] at hw
    exact hw
  · obtain ⟨u, v, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
    have hpos : 0 < Fintype.card (G.commonNeighbors u v) := by
      rw [h.card_commonNeighbors_eq_of_not_adj hne hna]; exact hμ
    obtain ⟨w, hw⟩ := Fintype.card_pos_iff.mp hpos
    have hed : G.edist u v = 2 := edist_eq_two_iff.mpr ⟨hne, hna, ⟨w, hw⟩⟩
    exact hed ▸ edist_le_ediam

end MuZeroAndConnected

/-! ### 6. Concrete Witnesses and Strict Separations -/

section Witnesses

/-- Every nonempty complete graph is `(Fintype.card V, Fintype.card V - 1, μ)`-pseudo strongly
regular for any `μ`. -/
theorem isPseudoSRGWith_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (μ : ℕ) :
    (⊤ : SimpleGraph V).IsPseudoSRGWith (Fintype.card V) (Fintype.card V - 1) μ :=
  ⟨rfl, Fintype.card_pos, IsRegularOfDegree.top,
    fun v w hne hna ↦ (hna ((top_adj v w).mpr hne)).elim⟩

/-- The complete graph on `Fin n` (`0 < n`) is `(n, n - 1, μ)`-pseudo strongly regular for any
`μ`. -/
theorem isPseudoSRGWith_top_fin (n : ℕ) (hn : 0 < n) (μ : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsPseudoSRGWith n (n - 1) μ := by
  have _ : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by simpa using hn)
  simpa using isPseudoSRGWith_top (V := Fin n) μ

/-- Every nonempty empty graph is `(Fintype.card V, 0, 0)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_bot {V : Type*} [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).IsPseudoSRGWith (Fintype.card V) 0 0 :=
  (bot_strongly_regular (ℓ := 0)).isPseudoSRGWith_of_nonempty

/-- The empty graph on `Fin n` (`0 < n`) is `(n, 0, 0)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_bot_fin (n : ℕ) (hn : 0 < n) :
    (⊥ : SimpleGraph (Fin n)).IsPseudoSRGWith n 0 0 := by
  have _ : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by simpa using hn)
  simpa using isPseudoSRGWith_bot (V := Fin n)

/-- The $5$-cycle `cycleGraph 5` is `(5, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_cycleGraph_five : (cycleGraph 5).IsEdgeRegularWith 5 2 0 :=
  ⟨rfl, by decide, fun _ ↦ cycleGraph_degree_three_le, fun x y hxy ↦ by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert x y hxy; decide⟩

/-- The $5$-cycle `cycleGraph 5` is `(5, 2, 1)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_cycleGraph_five : (cycleGraph 5).IsPseudoSRGWith 5 2 1 :=
  ⟨rfl, by decide, fun _ ↦ cycleGraph_degree_three_le, fun x y hne hna ↦ by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert x y hne hna; decide⟩

/-- The complement of the $6$-cycle `(cycleGraph 6)ᶜ` is `(6, 3, 2)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_compl_cycleGraph_six : (cycleGraph 6)ᶜ.IsPseudoSRGWith 6 3 2 := by
  simpa using isEdgeRegularWith_cycleGraph_six.compl_isPseudoSRGWith

/-- The $6$-cycle `cycleGraph 6` is edge-regular yet not pseudo strongly regular. -/
theorem not_isPseudoStronglyRegular_cycleGraph_six :
    ¬ (cycleGraph 6).IsPseudoStronglyRegular := fun hp ↦
  not_isStronglyRegular_cycleGraph_six
    (isStronglyRegular_iff_isEdgeRegular_and_isPseudoStronglyRegular.mpr
      ⟨isEdgeRegularWith_cycleGraph_six.isEdgeRegular, hp⟩)

/-- The complement `(cycleGraph 6)ᶜ` is pseudo strongly regular yet not edge-regular. -/
theorem not_isEdgeRegular_compl_cycleGraph_six : ¬ (cycleGraph 6)ᶜ.IsEdgeRegular := fun he ↦
  not_isPseudoStronglyRegular_cycleGraph_six
    (isPseudoStronglyRegular_iff_compl_isEdgeRegular.mpr he)

/-- The complement `(cycleGraph 6)ᶜ` is pseudo strongly regular yet not strongly regular. -/
theorem not_isStronglyRegular_compl_cycleGraph_six : ¬ (cycleGraph 6)ᶜ.IsStronglyRegular :=
  fun hs ↦ not_isEdgeRegular_compl_cycleGraph_six hs.isEdgeRegular

end Witnesses

end SimpleGraph
