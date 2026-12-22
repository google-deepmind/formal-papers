module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Greedy Independent Sets, Metric Spacing Conflict Graphs, and Vertex Elimination

Algorithmic and metric-coarsening primitives on `SimpleGraph`:

1. **Maximal independent sets and greedy neighbor-marking**: neighbor-domination
   characterization of `Maximal G.IsIndepSet`, greedy neighbor-marking independent sets
   (`greedyIndepSetAux`, `greedyIndepSet`), inspection counting (`greedyMarkInspectionsAux`,
   `greedyMarkInspections`), exact equality with the selected degree sum, and the sharp
   $O(|V| + |E|)$ work bound.
2. **Nearest-neighbor spacing and metric spacing conflict graphs**: guarded
   `nearestNeighborSpacing`, nonnegativity, metric-space positivity, neighbor attainment,
   `distSpacingConflictGraph` and `strictDistSpacingConflictGraph`, independent-set
   characterizations, monotonicity in `β`, nearest-neighbor conflict existence, and the
   quadratic $\binom{|V|}{2}$ edge-count blowup.
3. **In-place vertex elimination and contraction bridge**: `contractInto`, its explicit graph
   isomorphism `contractIntoInduceIsoContractEdge` to `G.contractEdge s(v_keep, v_drop)`,
   minor containment, unconditional edge-count non-increase, exact common-neighbor edge drop,
   and strict edge decrease along an edge.
4. **Order-dependence and separation witnesses**: explicit witnesses on `Fin 3`, `Fin 4`, `ℝ`,
   and finite real point sets.

## Main declarations

* `SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj`,
  `SimpleGraph.maximal_isIndepSet_coe_iff`,
  `SimpleGraph.greedyIndepSetAux`, `SimpleGraph.greedyIndepSet`,
  `SimpleGraph.greedyMarkInspectionsAux`, `SimpleGraph.greedyMarkInspections`,
  `SimpleGraph.greedyIndepSet_subset_toFinset`, `SimpleGraph.isIndepSet_greedyIndepSet`,
  `SimpleGraph.exists_adj_greedyIndepSet_of_mem`, `SimpleGraph.exists_adj_greedyIndepSet`,
  `SimpleGraph.isMaximal_isIndepSet_greedyIndepSet`,
  `SimpleGraph.greedyMarkInspections_eq_sum_degree`,
  `SimpleGraph.greedyMarkInspections_le_card_edgeFinset`,
  `SimpleGraph.length_add_greedyMarkInspections_le`.
* `SimpleGraph.nearestNeighborSpacing`, `SimpleGraph.nearestNeighborSpacing_nonneg`,
  `SimpleGraph.nearestNeighborSpacing_le_dist_of_adj`,
  `SimpleGraph.le_nearestNeighborSpacing_iff`,
  `SimpleGraph.exists_adj_dist_eq_nearestNeighborSpacing`,
  `SimpleGraph.nearestNeighborSpacing_pos`, `SimpleGraph.distSpacingConflictGraph`,
  `SimpleGraph.strictDistSpacingConflictGraph`,
  `SimpleGraph.isIndepSet_distSpacingConflictGraph_iff`,
  `SimpleGraph.isIndepSet_strictDistSpacingConflictGraph_iff`,
  `SimpleGraph.strictDistSpacingConflictGraph_le_distSpacingConflictGraph`,
  `SimpleGraph.distSpacingConflictGraph_mono`,
  `SimpleGraph.strictDistSpacingConflictGraph_mono`,
  `SimpleGraph.exists_adj_distSpacingConflictGraph_nearestNeighborSpacing`,
  `SimpleGraph.distSpacingConflictGraph_eq_top_of_forall_le`,
  `SimpleGraph.strictDistSpacingConflictGraph_eq_top_of_forall_lt`,
  `SimpleGraph.card_edgeFinset_distSpacingConflictGraph_eq_choose_two`,
  `SimpleGraph.card_edgeFinset_strictDistSpacingConflictGraph_eq_choose_two`.
* `SimpleGraph.contractInto`, `SimpleGraph.contractInto_adj_iff`,
  `SimpleGraph.not_contractInto_adj_drop_left`, `SimpleGraph.not_contractInto_adj_drop_right`,
  `SimpleGraph.contractInto_adj_of_ne_drop`, `SimpleGraph.contractInto_adj_keep_of_adj_drop`,
  `SimpleGraph.contractInto_adj_keep_iff`, `SimpleGraph.contractInto_adj_iff_of_ne`,
  `SimpleGraph.contractIntoInduceIsoContractEdge`,
  `SimpleGraph.Adj.isMinor_contractInto_induce`,
  `SimpleGraph.ncard_edgeSet_contractInto_eq_ncard_contractEdge`,
  `SimpleGraph.card_edgeFinset_contractInto_eq_card_edgeFinset_contractEdge`,
  `SimpleGraph.card_edgeFinset_contractInto_le`,
  `SimpleGraph.card_edgeFinset_eq_card_edgeFinset_contractInto_add`,
  `SimpleGraph.card_edgeFinset_contractInto_add_one_le`.
* `SimpleGraph.greedyIndepSet_pathGraph_three_asc`,
  `SimpleGraph.greedyIndepSet_pathGraph_three_mid`,
  `SimpleGraph.exists_greedyIndepSet_card_ne_pathGraph_three`,
  `SimpleGraph.greedyIndepSet_pathGraph_four_asc`,
  `SimpleGraph.greedyIndepSet_pathGraph_four_mid`,
  `SimpleGraph.distSpacingConflictGraph_real_witness`,
  `SimpleGraph.nearestNeighborSpacing_real_finset_witness`,
  `SimpleGraph.contractInto_pathGraph_four_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Maximal Independent Sets and Greedy Neighbor-Marking -/

section MaximalIndepSet

variable {V : Type*}

/-- An independent set `S : Set V` is inclusion-maximal (`Maximal G.IsIndepSet S`) if and only
if `S` is independent and every vertex outside `S` is adjacent to at least one vertex in `S`. -/
theorem maximal_isIndepSet_iff_forall_exists_adj {G : SimpleGraph V} {S : Set V} :
    Maximal G.IsIndepSet S ↔ G.IsIndepSet S ∧ ∀ w, w ∉ S → ∃ u ∈ S, G.Adj u w := by
  rw [isMaximalIndepSet_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun w hw ↦ ?_⟩
    by_contra hno; push Not at hno
    have hins : G.IsIndepSet (insert w S) := by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact False.elim (hab rfl)
      · exact fun hwb ↦ hno b hb hwb.symm
      · exact hno a ha
      · exact hS ha hb hab
    exact hw (hmax (insert w S) hins (Set.subset_insert w S) (Set.mem_insert w S))
  · rintro ⟨hS, hdom⟩
    refine ⟨hS, fun T hT hST w hwT ↦ ?_⟩
    by_contra hwS
    obtain ⟨u, huS, huw⟩ := hdom w hwS
    exact hT (hST huS) hwT huw.ne huw

/-- `Finset` specialization of `SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj`. -/
theorem maximal_isIndepSet_coe_iff {G : SimpleGraph V} {S : Finset V} :
    Maximal G.IsIndepSet (S : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ ∀ w, w ∉ S → ∃ u ∈ S, G.Adj u w := by
  simpa only [Finset.mem_coe] using maximal_isIndepSet_iff_forall_exists_adj (G := G) (S := S)

end MaximalIndepSet

section GreedyIndepSet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Accumulator step for greedy neighbor-marking independent set construction: scanning `order`
from left to right, each unmarked vertex `v ∉ excluded` is inserted into `selected`, while `v`
and all of its neighbors are marked in `excluded`. -/
def greedyIndepSetAux (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → Finset V → Finset V → Finset V
  | [], selected, _ => selected
  | v :: rest, selected, excluded =>
    if v ∈ excluded then G.greedyIndepSetAux rest selected excluded
    else G.greedyIndepSetAux rest (insert v selected) (insert v (excluded ∪ G.neighborFinset v))

/-- Accumulator step counting total neighbor inspections performed by greedy neighbor-marking:
whenever an unmarked vertex `v ∉ excluded` is selected, all `G.degree v` incident neighbor
entries are inspected and marked. -/
def greedyMarkInspectionsAux (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Finset V → ℕ
  | [], _ => 0
  | v :: rest, excluded =>
    if v ∈ excluded then G.greedyMarkInspectionsAux rest excluded
    else G.degree v + G.greedyMarkInspectionsAux rest (insert v (excluded ∪ G.neighborFinset v))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp, grind =]
lemma greedyIndepSetAux_nil (selected excluded : Finset V) :
    G.greedyIndepSetAux [] selected excluded = selected := rfl

@[simp, grind =]
lemma greedyIndepSetAux_cons (v : V) (rest : List V) (selected excluded : Finset V) :
    G.greedyIndepSetAux (v :: rest) selected excluded =
      if v ∈ excluded then G.greedyIndepSetAux rest selected excluded
      else G.greedyIndepSetAux rest (insert v selected)
        (insert v (excluded ∪ G.neighborFinset v)) := rfl

/-- Greedy neighbor-marking independent set produced by scanning `order` from empty initial
selected and excluded sets. -/
def greedyIndepSet (order : List V) : Finset V := G.greedyIndepSetAux order ∅ ∅

/-- Definitional expansion of `SimpleGraph.greedyIndepSet`. -/
lemma greedyIndepSet_def (order : List V) :
    G.greedyIndepSet order = G.greedyIndepSetAux order ∅ ∅ := rfl

@[simp, grind =]
lemma greedyIndepSet_nil : G.greedyIndepSet [] = ∅ := rfl

@[simp, grind =]
lemma greedyMarkInspectionsAux_nil (excluded : Finset V) :
    G.greedyMarkInspectionsAux [] excluded = 0 := rfl

@[simp, grind =]
lemma greedyMarkInspectionsAux_cons (v : V) (rest : List V) (excluded : Finset V) :
    G.greedyMarkInspectionsAux (v :: rest) excluded =
      if v ∈ excluded then G.greedyMarkInspectionsAux rest excluded
      else G.degree v +
        G.greedyMarkInspectionsAux rest (insert v (excluded ∪ G.neighborFinset v)) := rfl

/-- Total number of neighbor inspections executed by `SimpleGraph.greedyIndepSet G order`. -/
def greedyMarkInspections (order : List V) : ℕ := G.greedyMarkInspectionsAux order ∅

/-- Definitional expansion of `SimpleGraph.greedyMarkInspections`. -/
lemma greedyMarkInspections_def (order : List V) :
    G.greedyMarkInspections order = G.greedyMarkInspectionsAux order ∅ := rfl

@[simp, grind =]
lemma greedyMarkInspections_nil : G.greedyMarkInspections [] = 0 := rfl

private lemma greedyIndepSetAux_subset_union_toFinset
    (order : List V) (selected excluded : Finset V) :
    G.greedyIndepSetAux order selected excluded ⊆ selected ∪ order.toFinset := by
  induction order generalizing selected excluded with
  | nil => simp
  | cons v rest ih =>
    simp only [greedyIndepSetAux_cons, List.toFinset_cons]
    split_ifs
    · exact (ih selected excluded).trans
        (Finset.union_subset_union_right (Finset.subset_insert v _))
    · refine (ih _ _).trans fun x hx ↦ ?_
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto

private lemma isIndepSet_greedyIndepSetAux (order : List V) (selected excluded : Finset V)
    (hind : G.IsIndepSet (selected : Set V))
    (hclosed : ∀ u ∈ selected, ∀ w, G.Adj u w → w ∈ excluded) :
    G.IsIndepSet (G.greedyIndepSetAux order selected excluded : Set V) := by
  induction order generalizing selected excluded with
  | nil => exact hind
  | cons v rest ih =>
    simp only [greedyIndepSetAux_cons]
    split_ifs with hv
    · exact ih selected excluded hind hclosed
    · refine ih (insert v selected) (insert v (excluded ∪ G.neighborFinset v)) ?_ ?_
      · rintro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact False.elim (hab rfl)
        · exact fun hadj ↦ hv (hclosed b hb a hadj.symm)
        · exact fun hadj ↦ hv (hclosed a ha b hadj)
        · exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
      · intro u hu w huw
        simp only [Finset.mem_insert, Finset.mem_union, G.mem_neighborFinset] at hu ⊢
        rcases hu with rfl | hu
        · exact Or.inr (Or.inr huw)
        · exact Or.inr (Or.inl (hclosed u hu w huw))

private lemma exists_adj_greedyIndepSetAux (order : List V) (selected excluded : Finset V)
    (hdom : ∀ w ∈ excluded, w ∈ selected ∨ ∃ u ∈ selected, G.Adj u w) :
    ∀ w, (w ∈ excluded ∨ w ∈ order) →
      w ∈ G.greedyIndepSetAux order selected excluded ∨
        ∃ u ∈ G.greedyIndepSetAux order selected excluded, G.Adj u w := by
  induction order generalizing selected excluded with
  | nil => intro w hw; exact hw.elim (hdom w) (by simp)
  | cons v rest ih =>
    intro w hw; simp only [greedyIndepSetAux_cons]
    split_ifs with hv
    · refine ih selected excluded hdom w ?_
      exact hw.elim Or.inl fun hw ↦
        (List.mem_cons.mp hw).elim (fun h ↦ Or.inl (h ▸ hv)) Or.inr
    · have hdom' : ∀ z ∈ insert v (excluded ∪ G.neighborFinset v),
          z ∈ insert v selected ∨ ∃ u ∈ insert v selected, G.Adj u z := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_union, G.mem_neighborFinset] at hz
        rcases hz with rfl | hz | hvz
        · exact Or.inl (Finset.mem_insert_self z selected)
        · exact (hdom z hz).elim (fun hzS ↦ Or.inl (Finset.mem_insert_of_mem hzS))
            fun ⟨u, huS, huz⟩ ↦ Or.inr ⟨u, Finset.mem_insert_of_mem huS, huz⟩
        · exact Or.inr ⟨v, Finset.mem_insert_self v selected, hvz⟩
      refine ih (insert v selected) (insert v (excluded ∪ G.neighborFinset v)) hdom' w ?_
      exact hw.elim (fun h ↦ Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
        fun hw ↦ (List.mem_cons.mp hw).elim
          (fun h ↦ Or.inl (h ▸ Finset.mem_insert_self _ _)) Or.inr

private lemma greedyMarkInspectionsAux_add_sum_degree
    (order : List V) (selected excluded : Finset V) (hsub : selected ⊆ excluded) :
    G.greedyMarkInspectionsAux order excluded + ∑ u ∈ selected, G.degree u =
      ∑ u ∈ G.greedyIndepSetAux order selected excluded, G.degree u := by
  induction order generalizing selected excluded with
  | nil => simp
  | cons v rest ih =>
    simp only [greedyMarkInspectionsAux_cons, greedyIndepSetAux_cons]
    split_ifs with hv
    · exact ih selected excluded hsub
    · have hvS : v ∉ selected := fun h ↦ hv (hsub h)
      have hsub' : insert v selected ⊆ insert v (excluded ∪ G.neighborFinset v) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub hx))
      have hih := ih (insert v selected) (insert v (excluded ∪ G.neighborFinset v)) hsub'
      rw [Finset.sum_insert hvS] at hih; omega

/-- Every vertex selected by `SimpleGraph.greedyIndepSet` appears in the visit list `order`. -/
theorem greedyIndepSet_subset_toFinset (order : List V) :
    G.greedyIndepSet order ⊆ order.toFinset := by
  simpa [greedyIndepSet_def] using G.greedyIndepSetAux_subset_union_toFinset order ∅ ∅

/-- For any visit list `order`, `G.greedyIndepSet order` is an independent set of `G`. -/
theorem isIndepSet_greedyIndepSet (order : List V) :
    G.IsIndepSet (G.greedyIndepSet order : Set V) := by
  rw [greedyIndepSet_def]
  exact G.isIndepSet_greedyIndepSetAux order ∅ ∅ (by simp) (by simp)

/-- Every vertex `w` appearing in `order` that is not selected by `G.greedyIndepSet order` has an
adjacent selected vertex in `G.greedyIndepSet order`. -/
theorem exists_adj_greedyIndepSet_of_mem {order : List V} {w : V}
    (hw : w ∈ order) (hnot : w ∉ G.greedyIndepSet order) :
    ∃ u ∈ G.greedyIndepSet order, G.Adj u w := by
  rw [greedyIndepSet_def] at hnot ⊢
  exact (G.exists_adj_greedyIndepSetAux order ∅ ∅ (by simp) w (Or.inr hw)).resolve_left hnot

/-- If every vertex of `V` appears in `order`, then every unselected vertex is dominated by some
vertex in `G.greedyIndepSet order`. -/
theorem exists_adj_greedyIndepSet {order : List V} (hcover : ∀ v : V, v ∈ order)
    {w : V} (hnot : w ∉ G.greedyIndepSet order) :
    ∃ u ∈ G.greedyIndepSet order, G.Adj u w :=
  G.exists_adj_greedyIndepSet_of_mem (hcover w) hnot

/-- If every vertex of `V` appears in `order`, then `G.greedyIndepSet order` is an
inclusion-maximal independent set of `G`. -/
theorem isMaximal_isIndepSet_greedyIndepSet {order : List V} (hcover : ∀ v : V, v ∈ order) :
    Maximal G.IsIndepSet (G.greedyIndepSet order : Set V) :=
  maximal_isIndepSet_coe_iff.mpr
    ⟨G.isIndepSet_greedyIndepSet order, fun _ hw ↦ G.exists_adj_greedyIndepSet hcover hw⟩

/-- The total number of neighbor inspections performed by greedy neighbor-marking equals the sum
of degrees of the selected independent set. -/
theorem greedyMarkInspections_eq_sum_degree (order : List V) :
    G.greedyMarkInspections order = ∑ u ∈ G.greedyIndepSet order, G.degree u := by
  simpa [greedyMarkInspections_def, greedyIndepSet_def] using
    G.greedyMarkInspectionsAux_add_sum_degree order ∅ ∅ (Finset.empty_subset ∅)

/-- Sharp edge-count work bound for greedy neighbor-marking: the total number of neighbor
inspections never exceeds the number of edges of `G`. -/
theorem greedyMarkInspections_le_card_edgeFinset (order : List V) :
    G.greedyMarkInspections order ≤ G.edgeFinset.card := by
  rw [G.greedyMarkInspections_eq_sum_degree order]
  exact (G.isIndepSet_greedyIndepSet order).sum_degree_le_card_edgeFinset

/-- Combined $O(|V| + |E|)$ work bound for duplicate-free visit orders: the number of vertex
visits plus neighbor inspections is at most `Fintype.card V + G.edgeFinset.card`. -/
theorem length_add_greedyMarkInspections_le {order : List V} (hnodup : order.Nodup) :
    order.length + G.greedyMarkInspections order ≤ Fintype.card V + G.edgeFinset.card :=
  Nat.add_le_add hnodup.length_le_card (G.greedyMarkInspections_le_card_edgeFinset order)

end GreedyIndepSet

/-! ### Nearest-Neighbor Spacing and Metric Spacing Conflict Graphs -/

section MetricSpacing

section PseudoMetric

variable {V : Type*} [PseudoMetricSpace V]

/-- Guarded nearest-neighbor spacing of a vertex `v` in a finite simple graph `G` over a
pseudometric space: the minimum distance from `v` to a neighbor in `G.neighborFinset v`, defaulting
to `0` when `v` is isolated. -/
noncomputable def nearestNeighborSpacing [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℝ :=
  if h : (G.neighborFinset v).Nonempty then
    (G.neighborFinset v).inf' h (fun w ↦ Dist.dist v w)
  else 0

/-- Definitional expansion of `SimpleGraph.nearestNeighborSpacing`. -/
lemma nearestNeighborSpacing_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.nearestNeighborSpacing v =
      if h : (G.neighborFinset v).Nonempty then
        (G.neighborFinset v).inf' h (fun w ↦ Dist.dist v w)
      else 0 := rfl

@[simp, grind =]
lemma nearestNeighborSpacing_of_nonempty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (h : (G.neighborFinset v).Nonempty) :
    G.nearestNeighborSpacing v = (G.neighborFinset v).inf' h (fun w ↦ Dist.dist v w) := by
  simp [nearestNeighborSpacing_def, h]

@[simp, grind =]
lemma nearestNeighborSpacing_of_eq_empty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (h : G.neighborFinset v = ∅) : G.nearestNeighborSpacing v = 0 := by
  simp [nearestNeighborSpacing_def, h]

/-- Nearest-neighbor spacing is always nonnegative. -/
theorem nearestNeighborSpacing_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : 0 ≤ G.nearestNeighborSpacing v := by
  by_cases h : (G.neighborFinset v).Nonempty
  · rw [G.nearestNeighborSpacing_of_nonempty h, Finset.le_inf'_iff]; exact fun _ _ ↦ dist_nonneg
  · rw [G.nearestNeighborSpacing_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp h)]

/-- For every edge `G.Adj v w`, the nearest-neighbor spacing at `v` is at most `Dist.dist v w`. -/
theorem nearestNeighborSpacing_le_dist_of_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} (hadj : G.Adj v w) : G.nearestNeighborSpacing v ≤ Dist.dist v w := by
  have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
  rw [G.nearestNeighborSpacing_of_nonempty ⟨w, hw⟩]
  exact Finset.inf'_le (fun u ↦ Dist.dist v u) hw

/-- Lower-bound characterization of `SimpleGraph.nearestNeighborSpacing` at a non-isolated
vertex `v`. -/
theorem le_nearestNeighborSpacing_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (h : (G.neighborFinset v).Nonempty) {r : ℝ} :
    r ≤ G.nearestNeighborSpacing v ↔ ∀ w, G.Adj v w → r ≤ Dist.dist v w := by
  rw [G.nearestNeighborSpacing_of_nonempty h, Finset.le_inf'_iff]
  exact ⟨fun hle w hadj ↦ hle w ((G.mem_neighborFinset v w).mpr hadj),
    fun hle w hw ↦ hle w ((G.mem_neighborFinset v w).mp hw)⟩

/-- At every non-isolated vertex `v`, the nearest-neighbor spacing is attained by some neighbor
`w` of `v`. -/
theorem exists_adj_dist_eq_nearestNeighborSpacing [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (h : (G.neighborFinset v).Nonempty) :
    ∃ w, G.Adj v w ∧ Dist.dist v w = G.nearestNeighborSpacing v := by
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' h (fun u ↦ Dist.dist v u)
  exact ⟨w, (G.mem_neighborFinset v w).mp hw,
    by rw [G.nearestNeighborSpacing_of_nonempty h, heq]⟩

/-- Non-strict metric spacing conflict graph for spacing `sp : V → ℝ` and factor `β : ℝ`:
distinct vertices `u ≠ v` conflict when `Dist.dist u v ≤ β * (sp u + sp v)`. -/
def distSpacingConflictGraph (sp : V → ℝ) (β : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Dist.dist u v ≤ β * (sp u + sp v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm, add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.distSpacingConflictGraph`. -/
lemma distSpacingConflictGraph_def (sp : V → ℝ) (β : ℝ) :
    distSpacingConflictGraph sp β =
      { Adj := fun u v ↦ u ≠ v ∧ Dist.dist u v ≤ β * (sp u + sp v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm, add_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma distSpacingConflictGraph_adj_iff (sp : V → ℝ) (β : ℝ) (u v : V) :
    (distSpacingConflictGraph sp β).Adj u v ↔ u ≠ v ∧ Dist.dist u v ≤ β * (sp u + sp v) :=
  Iff.rfl

/-- Strict metric spacing conflict graph for spacing `sp : V → ℝ` and factor `β : ℝ`:
distinct vertices `u ≠ v` conflict when `Dist.dist u v < β * (sp u + sp v)`. -/
def strictDistSpacingConflictGraph (sp : V → ℝ) (β : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Dist.dist u v < β * (sp u + sp v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm, add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.strictDistSpacingConflictGraph`. -/
lemma strictDistSpacingConflictGraph_def (sp : V → ℝ) (β : ℝ) :
    strictDistSpacingConflictGraph sp β =
      { Adj := fun u v ↦ u ≠ v ∧ Dist.dist u v < β * (sp u + sp v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm, add_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma strictDistSpacingConflictGraph_adj_iff (sp : V → ℝ) (β : ℝ) (u v : V) :
    (strictDistSpacingConflictGraph sp β).Adj u v ↔
      u ≠ v ∧ Dist.dist u v < β * (sp u + sp v) :=
  Iff.rfl

/-- Characterization of independent sets in `SimpleGraph.distSpacingConflictGraph`: `S` is
independent iff distinct vertices `u, v ∈ S` satisfy `β * (sp u + sp v) < Dist.dist u v`. -/
theorem isIndepSet_distSpacingConflictGraph_iff (sp : V → ℝ) (β : ℝ) (S : Set V) :
    (distSpacingConflictGraph sp β).IsIndepSet S ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → β * (sp u + sp v) < Dist.dist u v :=
  ⟨fun hS _ hu _ hv huv ↦ lt_of_not_ge fun hle ↦ hS hu hv huv ⟨huv, hle⟩,
    fun h u hu v hv huv hadj ↦ not_lt_of_ge hadj.2 (h u hu v hv huv)⟩

/-- Characterization of independent sets in `SimpleGraph.strictDistSpacingConflictGraph`: `S` is
independent iff distinct vertices `u, v ∈ S` satisfy `β * (sp u + sp v) ≤ Dist.dist u v`. -/
theorem isIndepSet_strictDistSpacingConflictGraph_iff (sp : V → ℝ) (β : ℝ) (S : Set V) :
    (strictDistSpacingConflictGraph sp β).IsIndepSet S ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → β * (sp u + sp v) ≤ Dist.dist u v :=
  ⟨fun hS _ hu _ hv huv ↦ le_of_not_gt fun hlt ↦ hS hu hv huv ⟨huv, hlt⟩,
    fun h u hu v hv huv hadj ↦ not_le_of_gt hadj.2 (h u hu v hv huv)⟩

/-- The strict spacing conflict graph is a spanning subgraph of the non-strict one. -/
theorem strictDistSpacingConflictGraph_le_distSpacingConflictGraph (sp : V → ℝ) (β : ℝ) :
    strictDistSpacingConflictGraph sp β ≤ distSpacingConflictGraph sp β :=
  fun _ _ h ↦ ⟨h.1, le_of_lt h.2⟩

/-- For nonnegative spacing profiles `0 ≤ sp`, `SimpleGraph.distSpacingConflictGraph` is monotone
in the spacing parameter `β`. -/
theorem distSpacingConflictGraph_mono {sp : V → ℝ} (hsp : ∀ v, 0 ≤ sp v)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    distSpacingConflictGraph sp β₁ ≤ distSpacingConflictGraph sp β₂ :=
  fun u v h ↦ ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hβ (add_nonneg (hsp u) (hsp v)))⟩

/-- For nonnegative spacing profiles `0 ≤ sp`, `SimpleGraph.strictDistSpacingConflictGraph` is
monotone in the spacing parameter `β`. -/
theorem strictDistSpacingConflictGraph_mono {sp : V → ℝ} (hsp : ∀ v, 0 ≤ sp v)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    strictDistSpacingConflictGraph sp β₁ ≤ strictDistSpacingConflictGraph sp β₂ :=
  fun u v h ↦
    ⟨h.1, lt_of_lt_of_le h.2 (mul_le_mul_of_nonneg_right hβ (add_nonneg (hsp u) (hsp v)))⟩

/-- For `1 ≤ β`, every non-isolated vertex `v` of a finite graph `G` has a neighbor `w` that also
conflicts with `v` in `distSpacingConflictGraph G.nearestNeighborSpacing β`. -/
theorem exists_adj_distSpacingConflictGraph_nearestNeighborSpacing [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (h : (G.neighborFinset v).Nonempty)
    {β : ℝ} (hβ : 1 ≤ β) :
    ∃ w, G.Adj v w ∧ (distSpacingConflictGraph G.nearestNeighborSpacing β).Adj v w := by
  obtain ⟨w, hadj, hdist⟩ := G.exists_adj_dist_eq_nearestNeighborSpacing h
  refine ⟨w, hadj, hadj.ne, ?_⟩
  have h1 := le_add_of_nonneg_right (a := G.nearestNeighborSpacing v)
    (G.nearestNeighborSpacing_nonneg w)
  have h2 := le_mul_of_one_le_left
    (add_nonneg (G.nearestNeighborSpacing_nonneg v) (G.nearestNeighborSpacing_nonneg w)) hβ
  exact hdist.le.trans (h1.trans h2)

/-- If every pair of distinct vertices satisfies `Dist.dist u v ≤ β * (sp u + sp v)`, then
`distSpacingConflictGraph sp β` is the complete graph `⊤`. -/
theorem distSpacingConflictGraph_eq_top_of_forall_le {sp : V → ℝ} {β : ℝ}
    (h : ∀ u v : V, u ≠ v → Dist.dist u v ≤ β * (sp u + sp v)) :
    distSpacingConflictGraph sp β = ⊤ := by
  ext u v; simp only [distSpacingConflictGraph_adj_iff, top_adj]
  exact ⟨And.left, fun huv ↦ ⟨huv, h u v huv⟩⟩

/-- If every pair of distinct vertices satisfies `Dist.dist u v < β * (sp u + sp v)`, then
`strictDistSpacingConflictGraph sp β` is the complete graph `⊤`. -/
theorem strictDistSpacingConflictGraph_eq_top_of_forall_lt {sp : V → ℝ} {β : ℝ}
    (h : ∀ u v : V, u ≠ v → Dist.dist u v < β * (sp u + sp v)) :
    strictDistSpacingConflictGraph sp β = ⊤ := by
  ext u v; simp only [strictDistSpacingConflictGraph_adj_iff, top_adj]
  exact ⟨And.left, fun huv ↦ ⟨huv, h u v huv⟩⟩

/-- Quadratic edge-count blowup for `SimpleGraph.distSpacingConflictGraph`: when all distinct
pairs satisfy `Dist.dist u v ≤ β * (sp u + sp v)`, the conflict graph has
`(Fintype.card V).choose 2` edges. -/
theorem card_edgeFinset_distSpacingConflictGraph_eq_choose_two [Fintype V]
    {sp : V → ℝ} {β : ℝ} [Fintype (distSpacingConflictGraph sp β).edgeSet]
    (h : ∀ u v : V, u ≠ v → Dist.dist u v ≤ β * (sp u + sp v)) :
    (distSpacingConflictGraph sp β).edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hset : (distSpacingConflictGraph sp β).edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; simp [distSpacingConflictGraph_eq_top_of_forall_le h]
  rw [hset, card_edgeFinset_top_eq_card_choose_two]

/-- Quadratic edge-count blowup for `SimpleGraph.strictDistSpacingConflictGraph`: when all
distinct pairs satisfy `Dist.dist u v < β * (sp u + sp v)`, the strict conflict graph has
`(Fintype.card V).choose 2` edges. -/
theorem card_edgeFinset_strictDistSpacingConflictGraph_eq_choose_two [Fintype V]
    {sp : V → ℝ} {β : ℝ} [Fintype (strictDistSpacingConflictGraph sp β).edgeSet]
    (h : ∀ u v : V, u ≠ v → Dist.dist u v < β * (sp u + sp v)) :
    (strictDistSpacingConflictGraph sp β).edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hset :
      (strictDistSpacingConflictGraph sp β).edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; simp [strictDistSpacingConflictGraph_eq_top_of_forall_lt h]
  rw [hset, card_edgeFinset_top_eq_card_choose_two]

end PseudoMetric

/-- In a metric space, the nearest-neighbor spacing at any non-isolated vertex `v` is strictly
positive. -/
theorem nearestNeighborSpacing_pos {V : Type*} [MetricSpace V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (h : (G.neighborFinset v).Nonempty) :
    0 < G.nearestNeighborSpacing v := by
  obtain ⟨w, hadj, heq⟩ := G.exists_adj_dist_eq_nearestNeighborSpacing h
  exact heq ▸ dist_pos.mpr hadj.ne

end MetricSpacing

/-! ### In-Place Vertex Elimination and Single-Edge Contraction Bridge -/

section ContractInto

variable {V : Type*}

/-- In-place contraction of vertex `v_drop` into `v_keep`: isolates `v_drop`, preserves all edges
of `G` not incident to `v_drop`, and reattaches every neighbor `u ≠ v_keep` of `v_drop` to
`v_keep`. When `v_keep = v_drop`, this simply isolates `v_drop`. -/
def contractInto (G : SimpleGraph V) (v_keep v_drop : V) : SimpleGraph V where
  Adj x y :=
    x ≠ y ∧ x ≠ v_drop ∧ y ≠ v_drop ∧
      (G.Adj x y ∨ (x = v_keep ∧ G.Adj v_drop y) ∨ (y = v_keep ∧ G.Adj x v_drop))
  symm := ⟨fun _ _ ⟨hne, hx, hy, h⟩ ↦
    ⟨hne.symm, hy, hx, h.elim (fun ha ↦ Or.inl ha.symm)
      (fun h' ↦ h'.elim (fun ⟨h1, ha⟩ ↦ Or.inr (Or.inr ⟨h1, ha.symm⟩))
        fun ⟨h1, ha⟩ ↦ Or.inr (Or.inl ⟨h1, ha.symm⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.contractInto`. -/
lemma contractInto_def (G : SimpleGraph V) (v_keep v_drop : V) :
    G.contractInto v_keep v_drop =
      { Adj := fun x y ↦
          x ≠ y ∧ x ≠ v_drop ∧ y ≠ v_drop ∧
            (G.Adj x y ∨ (x = v_keep ∧ G.Adj v_drop y) ∨ (y = v_keep ∧ G.Adj x v_drop))
        symm := ⟨fun _ _ ⟨hne, hx, hy, h⟩ ↦
          ⟨hne.symm, hy, hx, h.elim (fun ha ↦ Or.inl ha.symm)
            (fun h' ↦ h'.elim (fun ⟨h1, ha⟩ ↦ Or.inr (Or.inr ⟨h1, ha.symm⟩))
              fun ⟨h1, ha⟩ ↦ Or.inr (Or.inl ⟨h1, ha.symm⟩))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma contractInto_adj_iff (G : SimpleGraph V) (v_keep v_drop x y : V) :
    (G.contractInto v_keep v_drop).Adj x y ↔
      x ≠ y ∧ x ≠ v_drop ∧ y ≠ v_drop ∧
        (G.Adj x y ∨ (x = v_keep ∧ G.Adj v_drop y) ∨ (y = v_keep ∧ G.Adj x v_drop)) :=
  Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.contractInto`. -/
instance instDecidableRelContractIntoAdj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v_keep v_drop : V) :
    DecidableRel (G.contractInto v_keep v_drop).Adj :=
  fun x y ↦ decidable_of_iff _ (G.contractInto_adj_iff v_keep v_drop x y).symm

/-- The dropped vertex `v_drop` has no outgoing adjacencies in `G.contractInto v_keep v_drop`. -/
theorem not_contractInto_adj_drop_left (G : SimpleGraph V) (v_keep v_drop y : V) :
    ¬ (G.contractInto v_keep v_drop).Adj v_drop y := fun h ↦ h.2.1 rfl

/-- The dropped vertex `v_drop` has no incoming adjacencies in `G.contractInto v_keep v_drop`. -/
theorem not_contractInto_adj_drop_right (G : SimpleGraph V) (v_keep v_drop x : V) :
    ¬ (G.contractInto v_keep v_drop).Adj x v_drop := fun h ↦ h.2.2.1 rfl

/-- Every edge of `G` not incident to `v_drop` is preserved in `G.contractInto v_keep v_drop`. -/
theorem contractInto_adj_of_ne_drop {G : SimpleGraph V} {v_keep v_drop x y : V}
    (hx : x ≠ v_drop) (hy : y ≠ v_drop) (hadj : G.Adj x y) :
    (G.contractInto v_keep v_drop).Adj x y := ⟨hadj.ne, hx, hy, Or.inl hadj⟩

/-- Every neighbor `u ≠ v_keep` of `v_drop` becomes adjacent to `v_keep` in
`G.contractInto v_keep v_drop` whenever `v_keep ≠ v_drop`. -/
theorem contractInto_adj_keep_of_adj_drop {G : SimpleGraph V} {v_keep v_drop u : V}
    (hkv : v_keep ≠ v_drop) (huk : u ≠ v_keep) (hadj : G.Adj v_drop u) :
    (G.contractInto v_keep v_drop).Adj v_keep u :=
  ⟨huk.symm, hkv, hadj.ne.symm, Or.inr (Or.inl ⟨rfl, hadj⟩)⟩

/-- Adjacency to `v_keep` in `G.contractInto v_keep v_drop` for `u ≠ v_keep, v_drop`. -/
theorem contractInto_adj_keep_iff {G : SimpleGraph V} {v_keep v_drop u : V}
    (hkv : v_keep ≠ v_drop) (huk : u ≠ v_keep) (hud : u ≠ v_drop) :
    (G.contractInto v_keep v_drop).Adj v_keep u ↔ G.Adj v_keep u ∨ G.Adj v_drop u := by
  simp only [contractInto_adj_iff, huk.symm, hkv, hud, ne_eq, not_false_eq_true, true_and,
    huk, false_and, or_false]

/-- Adjacency between two vertices outside `{v_keep, v_drop}` is unchanged by `contractInto`. -/
theorem contractInto_adj_iff_of_ne {G : SimpleGraph V} {v_keep v_drop x y : V}
    (hxk : x ≠ v_keep) (hxd : x ≠ v_drop) (hyk : y ≠ v_keep) (hyd : y ≠ v_drop) :
    (G.contractInto v_keep v_drop).Adj x y ↔ G.Adj x y := by
  simp only [contractInto_adj_iff, hxd, hyd, hxk, hyk, ne_eq, not_false_eq_true, false_and,
    or_false, true_and, and_iff_right_iff_imp]
  exact Adj.ne

private lemma contractProj_eq_of_ne_drop {v_keep v_drop x u : V} (hu : u ≠ v_drop) :
    contractProj s(v_keep, v_drop) x = contractProj s(v_keep, v_drop) u ↔
      x = u ∨ (u = v_keep ∧ x = v_drop) := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun ⟨_, h2⟩ ↦ False.elim (hu h2))
      fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩,
    fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨h2, h1⟩)⟩

/-- Canonical graph isomorphism between the induced subgraph of `G.contractInto v_keep v_drop` on
`{u : V | u ≠ v_drop}` and the quotient contraction `G.contractEdge s(v_keep, v_drop)` whenever
`v_keep ≠ v_drop`. -/
noncomputable def contractIntoInduceIsoContractEdge (G : SimpleGraph V) {v_keep v_drop : V}
    (hne : v_keep ≠ v_drop) :
    (G.contractInto v_keep v_drop).induce {u : V | u ≠ v_drop} ≃g
      G.contractEdge s(v_keep, v_drop) where
  toFun u := contractProj s(v_keep, v_drop) u.val
  invFun := by
    classical
    refine Quotient.lift (fun x ↦ if h : x = v_drop then ⟨v_keep, hne⟩ else ⟨x, h⟩) ?_
    intro a b hab
    rcases edgeSetoid_rel_iff.mp hab with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne]
  left_inv u := by
    classical
    change (if h : u.val = v_drop then ⟨v_keep, hne⟩ else ⟨u.val, h⟩) = u
    split_ifs with h
    · exact False.elim (u.property h)
    · rfl
  right_inv c := by
    classical
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    change contractProj s(v_keep, v_drop)
      (if h : x = v_drop then (⟨v_keep, hne⟩ : {u : V | u ≠ v_drop}) else ⟨x, h⟩).val =
      contractProj s(v_keep, v_drop) x
    by_cases hx : x = v_drop
    · subst hx; simp [contractProj_eq_iff]
    · simp [hx]
  map_rel_iff' := by
    intro u v
    change (G.contractEdge s(v_keep, v_drop)).Adj
        (contractProj s(v_keep, v_drop) u.val) (contractProj s(v_keep, v_drop) v.val) ↔
      (G.contractInto v_keep v_drop).Adj u.val v.val
    rw [contractEdge_adj_iff, contractInto_adj_iff]
    have hproj_ne :
        contractProj s(v_keep, v_drop) u.val ≠ contractProj s(v_keep, v_drop) v.val ↔
          u.val ≠ v.val := by
      rw [not_iff_not, contractProj_eq_of_ne_drop v.property]
      exact ⟨fun h ↦ h.elim id fun ⟨_, h⟩ ↦ False.elim (u.property h), Or.inl⟩
    constructor
    · rintro ⟨hcne, x, y, hxy, hx, hy⟩
      refine ⟨hproj_ne.mp hcne, u.property, v.property, ?_⟩
      rcases (contractProj_eq_of_ne_drop u.property).mp hx with rfl | ⟨hu_keep, hx_drop⟩ <;>
        rcases (contractProj_eq_of_ne_drop v.property).mp hy with rfl | ⟨hv_keep, hy_drop⟩
      · exact Or.inl hxy
      · exact Or.inr (Or.inr ⟨hv_keep, hy_drop ▸ hxy⟩)
      · exact Or.inr (Or.inl ⟨hu_keep, hx_drop ▸ hxy⟩)
      · subst hx_drop; subst hy_drop; exact False.elim (G.loopless.irrefl _ hxy)
    · rintro ⟨huv, _, _, hadj | ⟨hu_keep, hadj⟩ | ⟨hv_keep, hadj⟩⟩
      · exact ⟨hproj_ne.mpr huv, u.val, v.val, hadj, rfl, rfl⟩
      · exact ⟨hproj_ne.mpr huv, v_drop, v.val, hadj,
          (contractProj_eq_of_ne_drop u.property).mpr (Or.inr ⟨hu_keep, rfl⟩), rfl⟩
      · exact ⟨hproj_ne.mpr huv, u.val, v_drop, hadj, rfl,
          (contractProj_eq_of_ne_drop v.property).mpr (Or.inr ⟨hv_keep, rfl⟩)⟩

@[simp, grind =]
theorem contractIntoInduceIsoContractEdge_apply (G : SimpleGraph V) {v_keep v_drop : V}
    (hne : v_keep ≠ v_drop) (u : {u : V | u ≠ v_drop}) :
    G.contractIntoInduceIsoContractEdge hne u = contractProj s(v_keep, v_drop) u.val := rfl

@[simp, grind =]
theorem contractIntoInduceIsoContractEdge_symm_apply_of_ne (G : SimpleGraph V) {v_keep v_drop : V}
    (hne : v_keep ≠ v_drop) {x : V} (hx : x ≠ v_drop) :
    (G.contractIntoInduceIsoContractEdge hne).symm (contractProj s(v_keep, v_drop) x) =
      ⟨x, hx⟩ :=
  (G.contractIntoInduceIsoContractEdge hne).symm_apply_apply ⟨x, hx⟩

@[simp, grind =]
theorem contractIntoInduceIsoContractEdge_symm_apply_drop (G : SimpleGraph V) {v_keep v_drop : V}
    (hne : v_keep ≠ v_drop) :
    (G.contractIntoInduceIsoContractEdge hne).symm (contractProj s(v_keep, v_drop) v_drop) =
      ⟨v_keep, hne⟩ := by
  have hproj : contractProj s(v_keep, v_drop) v_drop = contractProj s(v_keep, v_drop) v_keep :=
    contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  rw [hproj]
  exact G.contractIntoInduceIsoContractEdge_symm_apply_of_ne hne hne

/-- Whenever `G.Adj v_keep v_drop`, the induced subgraph of `G.contractInto v_keep v_drop` on
`{u : V | u ≠ v_drop}` is a minor of `G`. -/
theorem Adj.isMinor_contractInto_induce {G : SimpleGraph V} {v_keep v_drop : V}
    (hadj : G.Adj v_keep v_drop) :
    IsMinor ((G.contractInto v_keep v_drop).induce {u : V | u ≠ v_drop}) G :=
  (G.contractIntoInduceIsoContractEdge hadj.ne).isMinor_congr_left.mpr hadj.isMinor_contractEdge

private lemma ncard_edgeSet_eq_card_edgeFinset {W : Type*} (H : SimpleGraph W)
    [Fintype H.edgeSet] : H.edgeSet.ncard = H.edgeFinset.card := by
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_contractInto_eq_induce (G : SimpleGraph V)
    (v_keep v_drop : V) :
    (G.contractInto v_keep v_drop).edgeSet.ncard =
      ((G.contractInto v_keep v_drop).induce {u : V | u ≠ v_drop}).edgeSet.ncard := by
  symm
  refine Set.BijOn.ncard_eq (f := Sym2.map Subtype.val) ⟨?_, ?_, ?_⟩
  · intro e he; induction e with | mk x y => simpa [Sym2.map_mk] using he
  · intro _ _ _ _ heq; exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e with | mk x y =>
      have hadj : (G.contractInto v_keep v_drop).Adj x y :=
        (G.contractInto v_keep v_drop).mem_edgeSet.mp he
      exact ⟨s(⟨x, hadj.2.1⟩, ⟨y, hadj.2.2.1⟩), hadj, rfl⟩

/-- `G.contractInto v_keep v_drop` has the exact same edge-set cardinality as the quotient
contraction `G.contractEdge s(v_keep, v_drop)` whenever `v_keep ≠ v_drop`. -/
theorem ncard_edgeSet_contractInto_eq_ncard_contractEdge (G : SimpleGraph V)
    {v_keep v_drop : V} (hne : v_keep ≠ v_drop) :
    (G.contractInto v_keep v_drop).edgeSet.ncard =
      (G.contractEdge s(v_keep, v_drop)).edgeSet.ncard := by
  rw [ncard_edgeSet_contractInto_eq_induce G v_keep v_drop]
  let φ := G.contractIntoInduceIsoContractEdge hne
  refine Set.BijOn.ncard_eq (f := Sym2.map φ) ⟨?_, ?_, ?_⟩
  · intro e he; induction e with | mk x y => simpa [Sym2.map_mk] using φ.map_rel_iff.mpr he
  · intro _ _ _ _ heq; exact Sym2.map.injective φ.injective heq
  · intro e he
    induction e with | mk c₁ c₂ =>
      refine ⟨s(φ.symm c₁, φ.symm c₂), ?_, by simp [Sym2.map_mk]⟩
      simpa using φ.symm.map_rel_iff.mpr ((G.contractEdge s(v_keep, v_drop)).mem_edgeSet.mp he)

/-- `edgeFinset` version of `SimpleGraph.ncard_edgeSet_contractInto_eq_ncard_contractEdge`. -/
theorem card_edgeFinset_contractInto_eq_card_edgeFinset_contractEdge
    (G : SimpleGraph V) {v_keep v_drop : V} (hne : v_keep ≠ v_drop)
    [Fintype (G.contractInto v_keep v_drop).edgeSet]
    [Fintype (G.contractEdge s(v_keep, v_drop)).edgeSet] :
    (G.contractInto v_keep v_drop).edgeFinset.card =
      (G.contractEdge s(v_keep, v_drop)).edgeFinset.card := by
  rw [← ncard_edgeSet_eq_card_edgeFinset (G.contractInto v_keep v_drop),
    ← ncard_edgeSet_eq_card_edgeFinset (G.contractEdge s(v_keep, v_drop))]
  exact G.ncard_edgeSet_contractInto_eq_ncard_contractEdge hne

/-- Unconditional edge-count non-increase under `SimpleGraph.contractInto`: for any vertices
`v_keep, v_drop : V`, `(G.contractInto v_keep v_drop).edgeFinset.card ≤ G.edgeFinset.card`. -/
theorem card_edgeFinset_contractInto_le (G : SimpleGraph V) (v_keep v_drop : V)
    [Fintype G.edgeSet] [Fintype (G.contractInto v_keep v_drop).edgeSet] :
    (G.contractInto v_keep v_drop).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  let g : V → V := fun x ↦ if x = v_keep then v_drop else x
  let f : Sym2 V → Sym2 V := fun e ↦ if e ∈ G.edgeSet then e else Sym2.map g e
  have hreattach : ∀ {e : Sym2 V},
      e ∈ (G.contractInto v_keep v_drop).edgeSet → e ∉ G.edgeSet →
        ∃ u, u ≠ v_keep ∧ u ≠ v_drop ∧ e = s(v_keep, u) ∧ G.Adj v_drop u := by
    intro e he hG
    induction e with | mk x y =>
      rcases (G.contractInto v_keep v_drop).mem_edgeSet.mp he with
        ⟨hxy, hx, hy, hadj | ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩⟩
      · exact False.elim (hG (G.mem_edgeSet.mpr hadj))
      · exact ⟨y, hxy.symm, hy, rfl, hadj⟩
      · exact ⟨x, hxy, hx, Sym2.eq_swap, hadj.symm⟩
  have hnot_mem_drop : ∀ {e : Sym2 V},
      e ∈ (G.contractInto v_keep v_drop).edgeSet → v_drop ∉ e := by
    intro e he
    induction e with | mk a b =>
      have hadj := (G.contractInto v_keep v_drop).mem_edgeSet.mp he
      exact fun hmem ↦ (Sym2.mem_iff.mp hmem).elim (fun h ↦ hadj.2.1 h.symm)
        fun h ↦ hadj.2.2.1 h.symm
  have hcross : ∀ {e₁ e₂ : Sym2 V},
      e₁ ∈ (G.contractInto v_keep v_drop).edgeSet →
      e₂ ∈ (G.contractInto v_keep v_drop).edgeSet →
      e₁ ∈ G.edgeSet → e₂ ∉ G.edgeSet → f e₁ = f e₂ → False := by
    intro e₁ e₂ he₁' he₂' hG₁ hG₂ heq
    obtain ⟨u, huk, _, rfl, _⟩ := hreattach he₂' hG₂
    have hdrop : v_drop ∈ e₁ := by
      have : f e₁ = s(v_drop, u) := by simpa [f, hG₂, Sym2.map_mk, g, huk] using heq
      simp only [f, hG₁, ↓reduceIte] at this
      exact this ▸ Sym2.mem_mk_left v_drop u
    exact hnot_mem_drop he₁' hdrop
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    have he' := (G.contractInto v_keep v_drop).mem_edgeFinset.mp he
    by_cases hG : e ∈ G.edgeSet
    · simp [f, hG]
    · obtain ⟨u, huk, _, rfl, hadj⟩ := hreattach he' hG
      simpa [f, hG, Sym2.map_mk, g, huk] using hadj
  · intro e₁ he₁ e₂ he₂ heq
    have he₁' := (G.contractInto v_keep v_drop).mem_edgeFinset.mp he₁
    have he₂' := (G.contractInto v_keep v_drop).mem_edgeFinset.mp he₂
    by_cases hG₁ : e₁ ∈ G.edgeSet <;> by_cases hG₂ : e₂ ∈ G.edgeSet
    · simpa [f, hG₁, hG₂] using heq
    · exact False.elim (hcross he₁' he₂' hG₁ hG₂ heq)
    · exact False.elim (hcross he₂' he₁' hG₂ hG₁ heq.symm)
    · obtain ⟨u₁, hu₁k, _, rfl, _⟩ := hreattach he₁' hG₁
      obtain ⟨u₂, hu₂k, hu₂d, rfl, _⟩ := hreattach he₂' hG₂
      have hpair : s(v_drop, u₁) = s(v_drop, u₂) := by
        simpa [f, hG₁, hG₂, Sym2.map_mk, g, hu₁k, hu₂k] using heq
      rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨hdu, _⟩
      · rfl
      · exact False.elim (hu₂d hdu.symm)

/-- Exact common-neighbor edge-count formula under `SimpleGraph.contractInto` along an adjacent
pair `G.Adj v_keep v_drop`. -/
theorem card_edgeFinset_eq_card_edgeFinset_contractInto_add [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v_keep v_drop : V} (hadj : G.Adj v_keep v_drop) :
    G.edgeFinset.card =
      (G.contractInto v_keep v_drop).edgeFinset.card + 1 +
        (G.neighborFinset v_keep ∩ G.neighborFinset v_drop).card := by
  have h1 := hadj.ncard_edgeSet_eq_ncard_contractEdge_add
  rw [← G.ncard_edgeSet_contractInto_eq_ncard_contractEdge hadj.ne,
    ncard_edgeSet_eq_card_edgeFinset G,
    ncard_edgeSet_eq_card_edgeFinset (G.contractInto v_keep v_drop)] at h1
  have hN : (G.neighborSet v_keep ∩ G.neighborSet v_drop).ncard =
      (G.neighborFinset v_keep ∩ G.neighborFinset v_drop).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  omega

/-- Contracting an edge `G.Adj v_keep v_drop` via `SimpleGraph.contractInto` strictly decreases
the edge count: `(G.contractInto v_keep v_drop).edgeFinset.card + 1 ≤ G.edgeFinset.card`. -/
theorem card_edgeFinset_contractInto_add_one_le [Finite V]
    {G : SimpleGraph V} {v_keep v_drop : V} (hadj : G.Adj v_keep v_drop)
    [Fintype G.edgeSet] [Fintype (G.contractInto v_keep v_drop).edgeSet] :
    (G.contractInto v_keep v_drop).edgeFinset.card + 1 ≤ G.edgeFinset.card := by
  have h := hadj.ncard_edgeSet_contractEdge_add_one_le
  rw [← G.ncard_edgeSet_contractInto_eq_ncard_contractEdge hadj.ne,
    ncard_edgeSet_eq_card_edgeFinset (G.contractInto v_keep v_drop),
    ncard_edgeSet_eq_card_edgeFinset G] at h
  exact h

end ContractInto

/-! ### Nontrivial Order-Dependence and Separation Witnesses -/

section Witnesses

/-- On `pathGraph 3`, visiting `[0, 1, 2]` selects `{0, 2}` and inspects all `2` edges. -/
theorem greedyIndepSet_pathGraph_three_asc :
    (pathGraph 3).greedyIndepSet [0, 1, 2] = {0, 2} ∧
      (pathGraph 3).greedyMarkInspections [0, 1, 2] = 2 := by decide

/-- On `pathGraph 3`, visiting `[1, 0, 2]` selects `{1}` (size `1`) and inspects all `2` edges. -/
theorem greedyIndepSet_pathGraph_three_mid :
    (pathGraph 3).greedyIndepSet [1, 0, 2] = {1} ∧
      (pathGraph 3).greedyMarkInspections [1, 0, 2] = 2 := by decide

/-- Greedy maximal independent set cardinality depends on the visit order: on `pathGraph 3`,
two duplicate-free full vertex orderings yield maximal independent sets of distinct cardinalities
`2` and `1`. -/
theorem exists_greedyIndepSet_card_ne_pathGraph_three :
    ∃ l₁ l₂ : List (Fin 3), l₁.Nodup ∧ l₂.Nodup ∧
      (∀ v : Fin 3, v ∈ l₁) ∧ (∀ v : Fin 3, v ∈ l₂) ∧
      ((pathGraph 3).greedyIndepSet l₁).card ≠ ((pathGraph 3).greedyIndepSet l₂).card := by
  refine ⟨[0, 1, 2], [1, 0, 2], by decide, by decide, by decide, by decide, ?_⟩
  rw [greedyIndepSet_pathGraph_three_asc.1, greedyIndepSet_pathGraph_three_mid.1]; decide

/-- On `pathGraph 4`, visiting `[0, 1, 2, 3]` yields `{0, 2}` and `3` neighbor inspections
(attaining the sharp edge-count bound `|(pathGraph 4).edgeFinset|`). -/
theorem greedyIndepSet_pathGraph_four_asc :
    (pathGraph 4).greedyIndepSet [0, 1, 2, 3] = {0, 2} ∧
      (pathGraph 4).greedyMarkInspections [0, 1, 2, 3] = 3 := by decide

/-- On `pathGraph 4`, visiting `[1, 0, 2, 3]` yields the distinct maximal independent set `{1, 3}`
and `3` neighbor inspections, demonstrating order-dependence of the selected set. -/
theorem greedyIndepSet_pathGraph_four_mid :
    (pathGraph 4).greedyIndepSet [1, 0, 2, 3] = {1, 3} ∧
      (pathGraph 4).greedyMarkInspections [1, 0, 2, 3] = 3 ∧
      (pathGraph 4).greedyIndepSet [0, 1, 2, 3] ≠ (pathGraph 4).greedyIndepSet [1, 0, 2, 3] := by
  decide

/-- Positive, negative, and strict-vs-non-strict boundary witnesses for metric spacing conflict
graphs on `ℝ` with constant unit spacing `sp := fun _ ↦ 1` and `β = 1`. -/
theorem distSpacingConflictGraph_real_witness :
    (distSpacingConflictGraph (fun _ : ℝ ↦ (1 : ℝ)) 1).Adj 0 1 ∧
      ¬ (distSpacingConflictGraph (fun _ : ℝ ↦ (1 : ℝ)) 1).Adj 0 3 ∧
      (distSpacingConflictGraph (fun _ : ℝ ↦ (1 : ℝ)) 1).Adj 0 2 ∧
      ¬ (strictDistSpacingConflictGraph (fun _ : ℝ ↦ (1 : ℝ)) 1).Adj 0 2 := by
  simp only [distSpacingConflictGraph_adj_iff, strictDistSpacingConflictGraph_adj_iff,
    Real.dist_eq]
  norm_num

/-- Positive and isolated-vertex zero witnesses for `SimpleGraph.nearestNeighborSpacing` on the
3-point real metric space `{0, 1, 4} ⊆ ℝ`. -/
theorem nearestNeighborSpacing_real_finset_witness :
    let S : Finset ℝ := {0, 1, 4}
    let v₀ : S := ⟨0, by simp [S]⟩
    (⊤ : SimpleGraph S).nearestNeighborSpacing v₀ = 1 ∧
      (⊥ : SimpleGraph S).nearestNeighborSpacing v₀ = 0 := by
  intro S v₀
  constructor
  · have hne : ((⊤ : SimpleGraph S).neighborFinset v₀).Nonempty :=
      ⟨⟨1, by simp [S]⟩, by simp [v₀]⟩
    refine le_antisymm ?_ ?_
    · have hadj : (⊤ : SimpleGraph S).Adj v₀ ⟨1, by simp [S]⟩ := by simp [v₀]
      simpa [v₀, Subtype.dist_eq, Real.dist_eq] using
        (⊤ : SimpleGraph S).nearestNeighborSpacing_le_dist_of_adj hadj
    · rw [(⊤ : SimpleGraph S).le_nearestNeighborSpacing_iff hne]
      intro w hadj
      have hw : w.val = 0 ∨ w.val = 1 ∨ w.val = 4 := by
        simpa only [S, Finset.mem_insert, Finset.mem_singleton] using w.property
      rcases hw with h0 | h1 | h4
      · exact False.elim (hadj (Subtype.ext h0.symm))
      · simp [v₀, Subtype.dist_eq, Real.dist_eq, h1]
      · simp [v₀, Subtype.dist_eq, Real.dist_eq, h4]
  · exact (⊥ : SimpleGraph S).nearestNeighborSpacing_of_eq_empty (by simp)

/-- Positive, negative, and edge-count drop witnesses for `SimpleGraph.contractInto` on
`pathGraph 4`: contracting `1` into `0` reattaches `2` to `0`, preserves `2–3`, isolates `1`,
and reduces the edge count from `3` to `2`. -/
theorem contractInto_pathGraph_four_witness :
    ((pathGraph 4).contractInto 0 1).Adj 0 2 ∧
      ((pathGraph 4).contractInto 0 1).Adj 2 3 ∧
      ¬ ((pathGraph 4).contractInto 0 1).Adj 1 2 ∧
      ¬ ((pathGraph 4).contractInto 0 1).Adj 0 1 ∧
      ((pathGraph 4).contractInto 0 1).edgeFinset.card = 2 ∧
      (pathGraph 4).edgeFinset.card = 3 := by decide

end Witnesses

end SimpleGraph
