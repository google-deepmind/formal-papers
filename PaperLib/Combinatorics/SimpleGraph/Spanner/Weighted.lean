module

public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import PaperLib.Combinatorics.WeightedGraph.HopDistance
public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Multiplicative Graph Spanners and Metrication

Reusable infrastructure for weighted multiplicative `α`-spanners, unweighted bridges,
Peleg–Schäffer adjacent-pair sufficiency, finite-graph geodesic path attainment, minimum-weight
spanners, and metrication (`SimpleGraph.metricize`):

1. **Weighted multiplicative `α`-spanners (`SimpleGraph.IsWeightedMultSpanner`)**: subgraphs
   `H ≤ G` preserving reachability and stretching `weightedDist w` by at most `α`, together
   with `_def`/`_iff` characterizations, subgraph and stretch monotonicity, transitivity, and
   unweighted bridges to `SimpleGraph.IsMultSpanner` (including `H = G` rigidity for `α < 2`).
2. **Adjacent-pair sufficiency (`SimpleGraph.isWeightedMultSpanner_iff_forall_adj`)**: for `1 ≤ α`
   and nonnegative edge weights, `H ≤ G` is a weighted multiplicative `α`-spanner of `(G, w)` if
   and only if every edge `G.Adj u v` has `H.Reachable u v` and
   `H.weightedDist w u v ≤ α * G.weightedDist w u v`.
3. **Finite-graph path attainment and minimum-weight spanners**: attainment of `weightedDist` by
   a simple `G.Path u v` on finite graphs with nonnegative weights
   (`SimpleGraph.exists_isPath_weight_eq_weightedDist`), `SimpleGraph.totalEdgeWeight` monotonicity
   lemmas (extending `PaperLib.Combinatorics.PlanarExtremal.EdgeWeights`), and existence of
   minimum-weight `α`-spanners (`SimpleGraph.IsMinWeightSpanner`,
   `SimpleGraph.exists_isMinWeightSpanner`).
4. **Metrication (`SimpleGraph.metricize`)**: deleting edges `G.Adj u v` whose weight strictly
   exceeds `G.weightedDist w u v` yields a subgraph `G.metricize w ≤ G` preserving all
   reachability relations, all pairwise weighted distances
   (`SimpleGraph.weightedDist_metricize_eq`), and the exact family of minimum-weight `α`-spanners
   (`SimpleGraph.le_metricize_of_isMinWeightSpanner`,
   `SimpleGraph.isMinWeightSpanner_metricize_iff`).
5. **Concrete witnesses on `Fin 3`**: explicit weighted triangle `completeGraph (Fin 3)` with a
   non-metric edge of weight `3 > 1 + 1`, showing `metricize` deletes that edge while preserving
   all pairwise distances and the optimal `1`-spanner weight `2`.

## Main declarations

* `SimpleGraph.IsWeightedMultSpanner`, `SimpleGraph.isWeightedMultSpanner_def`,
  `SimpleGraph.isWeightedMultSpanner_iff`, `SimpleGraph.IsWeightedMultSpanner.le`,
  `SimpleGraph.IsWeightedMultSpanner.reachable`, `SimpleGraph.IsWeightedMultSpanner.dist_le`,
  `SimpleGraph.IsWeightedMultSpanner.mono_graph`,
  `SimpleGraph.IsWeightedMultSpanner.mono_stretch`, `SimpleGraph.isWeightedMultSpanner_self`,
  `SimpleGraph.IsWeightedMultSpanner.trans`.
* `SimpleGraph.weightedDist_const_one_eq_dist`,
  `SimpleGraph.isWeightedMultSpanner_const_one_iff`,
  `SimpleGraph.eq_of_isMultSpanner_of_lt_two`,
  `SimpleGraph.eq_of_isWeightedMultSpanner_const_one_of_lt_two`.
* `SimpleGraph.isWeightedMultSpanner_iff_forall_adj`.
* `SimpleGraph.exists_isPath_weight_eq_weightedDist`, `SimpleGraph.totalEdgeWeight_eq_sum`,
  `SimpleGraph.totalEdgeWeight_mono`, `SimpleGraph.totalEdgeWeight_le_of_le`,
  `SimpleGraph.IsMinWeightSpanner`, `SimpleGraph.isMinWeightSpanner_def`,
  `SimpleGraph.IsMinWeightSpanner.isWeightedMultSpanner`,
  `SimpleGraph.IsMinWeightSpanner.le_totalEdgeWeight`, `SimpleGraph.exists_isMinWeightSpanner`.
* `SimpleGraph.metricize`, `SimpleGraph.metricize_def`, `SimpleGraph.metricize_adj`,
  `SimpleGraph.metricize_le`, `SimpleGraph.weightedDist_metricize_eq`,
  `SimpleGraph.isWeightedMultSpanner_metricize_iff`,
  `SimpleGraph.le_metricize_of_isMinWeightSpanner`,
  `SimpleGraph.isMinWeightSpanner_metricize_iff`.
* `SimpleGraph.triWeight`, `SimpleGraph.triWeight_symm`,
  `SimpleGraph.metricize_completeGraph_three_eq`,
  `SimpleGraph.isMinWeightSpanner_completeGraph_three_witness`.

## References

* Fritz Bökler, Markus Chimani, Henning Jasper, Mirko H. Wagner, *Exact Minimum Weight Spanners
  via Column Generation*, arXiv:2406.19164 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Auxiliary walk and weighted-distance lemmas -/

section WalkHelpers

private def walkOfLE {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) :
    ∀ {u v : V}, H₁.Walk u v → H₂.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons hadj q => .cons (h hadj) (walkOfLE h q)

private lemma walkOfLE_weight {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) (w : V → V → ℝ) :
    ∀ {u v : V} (p : H₁.Walk u v), (walkOfLE h p).weight w = p.weight w
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [walkOfLE, walkOfLE_weight h w q]

private lemma weightedDist_anti {H₁ H₂ : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, H₂.Adj x y → 0 ≤ w x y) (hle : H₁ ≤ H₂)
    {u v : V} (hr : H₁.Reachable u v) :
    H₂.weightedDist w u v ≤ H₁.weightedDist w u v := by
  obtain ⟨p₀⟩ := hr
  refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact (weightedDist_le_weight hw (walkOfLE hle p)).trans_eq (walkOfLE_weight hle w p)

private lemma weightedDist_triangle_of_reachable {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v z : V}
    (huv : G.Reachable u v) (hvz : G.Reachable v z) :
    G.weightedDist w u z ≤ G.weightedDist w u v + G.weightedDist w v z := by
  have hne_uv : {r : ℝ | ∃ p : G.Walk u v, p.weight w = r}.Nonempty :=
    let ⟨p⟩ := huv; ⟨p.weight w, p, rfl⟩
  have hne_vz : {r : ℝ | ∃ q : G.Walk v z, q.weight w = r}.Nonempty :=
    let ⟨q⟩ := hvz; ⟨q.weight w, q, rfl⟩
  have hstep1 : ∀ p : G.Walk u v, G.weightedDist w u z - p.weight w ≤ G.weightedDist w v z := by
    intro p
    refine le_csInf hne_vz ?_
    rintro _ ⟨q, rfl⟩
    have hle := weightedDist_le_weight hw (p.append q)
    rw [Walk.weight_append] at hle
    linarith
  have hstep2 : G.weightedDist w u z - G.weightedDist w v z ≤ G.weightedDist w u v := by
    refine le_csInf hne_uv ?_
    rintro _ ⟨p, rfl⟩
    linarith [hstep1 p]
  linarith

private lemma weightedDist_of_not_reachable {G : SimpleGraph V} (w : V → V → ℝ) {u v : V}
    (hr : ¬ G.Reachable u v) : G.weightedDist w u v = 0 := by
  rw [weightedDist_def]
  have hempty : {r : ℝ | ∃ p : G.Walk u v, p.weight w = r} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p, _⟩ ↦ hr ⟨p⟩
  rw [hempty, Real.sInf_empty]

end WalkHelpers

/-! ### Weighted multiplicative spanners and unweighted bridges -/

section WeightedMultSpanner

/-- A subgraph `H` of `G` is a **weighted multiplicative `α`-spanner** of `(G, w)` if `H ≤ G` and
every `G`-reachable pair `(u, v)` remains `H`-reachable with
`H.weightedDist w u v ≤ α * G.weightedDist w u v`. -/
def IsWeightedMultSpanner (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ u v : V, G.Reachable u v →
    H.Reachable u v ∧ H.weightedDist w u v ≤ α * G.weightedDist w u v

/-- Definitional expansion of `SimpleGraph.IsWeightedMultSpanner`. -/
lemma isWeightedMultSpanner_def (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (H : SimpleGraph V) :
    G.IsWeightedMultSpanner w α H =
      (H ≤ G ∧ ∀ u v : V, G.Reachable u v →
        H.Reachable u v ∧ H.weightedDist w u v ≤ α * G.weightedDist w u v) := rfl

/-- Logical characterization of `SimpleGraph.IsWeightedMultSpanner`. -/
@[simp, grind =]
lemma isWeightedMultSpanner_iff {G H : SimpleGraph V} {w : V → V → ℝ} {α : ℝ} :
    G.IsWeightedMultSpanner w α H ↔
      H ≤ G ∧ ∀ u v : V, G.Reachable u v →
        H.Reachable u v ∧ H.weightedDist w u v ≤ α * G.weightedDist w u v := Iff.rfl

/-- Every weighted multiplicative spanner of `G` is a subgraph of `G`. -/
lemma IsWeightedMultSpanner.le {G H : SimpleGraph V} {w : V → V → ℝ} {α : ℝ}
    (h : G.IsWeightedMultSpanner w α H) : H ≤ G := h.1

/-- Every weighted multiplicative spanner preserves vertex reachability from `G`. -/
lemma IsWeightedMultSpanner.reachable {G H : SimpleGraph V} {w : V → V → ℝ} {α : ℝ}
    (h : G.IsWeightedMultSpanner w α H) {u v : V} (hr : G.Reachable u v) :
    H.Reachable u v := (h.2 u v hr).1

/-- Distance stretch inequality for a weighted multiplicative `α`-spanner on reachable pairs. -/
lemma IsWeightedMultSpanner.dist_le {G H : SimpleGraph V} {w : V → V → ℝ} {α : ℝ}
    (h : G.IsWeightedMultSpanner w α H) {u v : V} (hr : G.Reachable u v) :
    H.weightedDist w u v ≤ α * G.weightedDist w u v := (h.2 u v hr).2

/-- Adding edges to a weighted multiplicative `α`-spanner inside `G` preserves the spanner
property under nonnegative edge weights. -/
lemma IsWeightedMultSpanner.mono_graph {G H H' : SimpleGraph V} {w : V → V → ℝ} {α : ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (h : G.IsWeightedMultSpanner w α H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    G.IsWeightedMultSpanner w α H' := by
  refine ⟨hH'G, fun u v hreach ↦ ?_⟩
  obtain ⟨hrH, hdist⟩ := h.2 u v hreach
  have hwH' : ∀ ⦃x y : V⦄, H'.Adj x y → 0 ≤ w x y := fun _ _ hadj ↦ hw (hH'G hadj)
  exact ⟨hrH.mono hHH', (weightedDist_anti hwH' hHH' hrH).trans hdist⟩

/-- Weakening the stretch factor of a weighted multiplicative spanner preserves the spanner
property under nonnegative edge weights. -/
lemma IsWeightedMultSpanner.mono_stretch {G H : SimpleGraph V} {w : V → V → ℝ} {α β : ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (h : G.IsWeightedMultSpanner w α H) (hαβ : α ≤ β) :
    G.IsWeightedMultSpanner w β H := by
  refine ⟨h.1, fun u v hreach ↦ ⟨h.reachable hreach, ?_⟩⟩
  have hnonneg : 0 ≤ G.weightedDist w u v := weightedDist_nonneg hw u v
  exact (h.dist_le hreach).trans (mul_le_mul_of_nonneg_right hαβ hnonneg)

/-- Every graph with nonnegative edge weights is a weighted multiplicative `α`-spanner of itself
for any `1 ≤ α`. -/
lemma isWeightedMultSpanner_self (G : SimpleGraph V) {w : V → V → ℝ} {α : ℝ}
    (hα : 1 ≤ α) (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) :
    G.IsWeightedMultSpanner w α G := by
  refine ⟨le_rfl, fun u v hr ↦ ⟨hr, ?_⟩⟩
  have hnonneg : 0 ≤ G.weightedDist w u v := weightedDist_nonneg hw u v
  simpa using mul_le_mul_of_nonneg_right hα hnonneg

/-- Composition of weighted multiplicative spanners multiplies their stretch factors. -/
lemma IsWeightedMultSpanner.trans {G H₁ H₂ : SimpleGraph V} {w : V → V → ℝ} {α₁ α₂ : ℝ}
    (h₁ : G.IsWeightedMultSpanner w α₁ H₁) (h₂ : H₁.IsWeightedMultSpanner w α₂ H₂)
    (hα₂ : 0 ≤ α₂) :
    G.IsWeightedMultSpanner w (α₁ * α₂) H₂ := by
  refine ⟨h₂.1.trans h₁.1, fun u v hr ↦ ?_⟩
  have hr₁ : H₁.Reachable u v := h₁.reachable hr
  refine ⟨h₂.reachable hr₁, ?_⟩
  calc H₂.weightedDist w u v
      ≤ α₂ * H₁.weightedDist w u v := h₂.dist_le hr₁
    _ ≤ α₂ * (α₁ * G.weightedDist w u v) :=
        mul_le_mul_of_nonneg_left (h₁.dist_le hr) hα₂
    _ = (α₁ * α₂) * G.weightedDist w u v := by ring

private lemma walk_weight_const_one {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]

/-- On reachable vertex pairs, `weightedDist` with unit edge weights coincides with the
combinatorial shortest-walk distance `SimpleGraph.dist`. -/
theorem weightedDist_const_one_eq_dist {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) :
    G.weightedDist (fun _ _ ↦ (1 : ℝ)) u v = G.dist u v := by
  have hw : ∀ ⦃x y : V⦄, G.Adj x y → (0 : ℝ) ≤ 1 := fun _ _ _ ↦ zero_le_one
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hle := weightedDist_le_weight hw p
    rw [walk_weight_const_one, hp] at hle
    exact hle
  · obtain ⟨p₀⟩ := hr
    refine le_csInf ⟨p₀.weight (fun _ _ ↦ 1), p₀, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    rw [walk_weight_const_one]
    exact Nat.cast_le.mpr (G.dist_le q)

/-- With unit edge weights `1`, `IsWeightedMultSpanner` is equivalent to unweighted
`IsMultSpanner`. -/
theorem isWeightedMultSpanner_const_one_iff {G H : SimpleGraph V} {α : ℝ} :
    G.IsWeightedMultSpanner (fun _ _ ↦ (1 : ℝ)) α H ↔ G.IsMultSpanner α H := by
  rw [isWeightedMultSpanner_iff, isMultSpanner_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ forall_congr' fun hrG ↦ ?_
  refine and_congr_right fun hrH ↦ ?_
  rw [weightedDist_const_one_eq_dist hrH, weightedDist_const_one_eq_dist hrG]

/-- Any unweighted multiplicative `α`-spanner with `α < 2` must equal the ambient graph `G`. -/
theorem eq_of_isMultSpanner_of_lt_two {G H : SimpleGraph V} {α : ℝ}
    (hα : α < 2) (h : G.IsMultSpanner α H) : H = G := by
  rw [isMultSpanner_iff] at h
  refine le_antisymm h.1 fun u v huv ↦ ?_
  have hrG : G.Reachable u v := huv.reachable
  obtain ⟨hrH, hdist⟩ := h.2 u v hrG
  have hG1 : G.dist u v = 1 := by
    have hcoe : (G.dist u v : ℕ∞) = 1 :=
      hrG.coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr huv)
    exact Nat.cast_injective hcoe
  rw [hG1, Nat.cast_one, mul_one] at hdist
  have hlt : H.dist u v < 2 := by
    have hlt_real : (H.dist u v : ℝ) < ((2 : ℕ) : ℝ) := by
      simpa using lt_of_le_of_lt hdist hα
    exact Nat.cast_lt.mp hlt_real
  have hne0 : H.dist u v ≠ 0 := fun h0 ↦ by
    have hed0 : H.edist u v = 0 := by
      rw [← hrH.coe_dist_eq_edist, h0, Nat.cast_zero]
    exact G.ne_of_adj huv (edist_eq_zero_iff.mp hed0)
  have h1 : H.dist u v = 1 := by omega
  have hed1 : H.edist u v = 1 := by
    rw [← hrH.coe_dist_eq_edist, h1, Nat.cast_one]
  exact edist_eq_one_iff_adj.mp hed1

/-- Any weighted multiplicative `α`-spanner with unit edge weights and `α < 2` must equal
the ambient graph `G`. -/
theorem eq_of_isWeightedMultSpanner_const_one_of_lt_two {G H : SimpleGraph V} {α : ℝ}
    (hα : α < 2) (h : G.IsWeightedMultSpanner (fun _ _ ↦ (1 : ℝ)) α H) :
    H = G :=
  eq_of_isMultSpanner_of_lt_two hα (isWeightedMultSpanner_const_one_iff.mp h)

end WeightedMultSpanner

/-! ### Peleg–Schäffer adjacent-pair sufficiency -/

section AdjacentPairSufficiency

private lemma reachable_and_weightedDist_le_of_walk {G H : SimpleGraph V} {w : V → V → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hwG : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hwH : ∀ ⦃x y : V⦄, H.Adj x y → 0 ≤ w x y)
    (hadj : ∀ u v : V, G.Adj u v →
      H.Reachable u v ∧ H.weightedDist w u v ≤ α * G.weightedDist w u v) :
    ∀ {u v : V} (p : G.Walk u v),
      H.Reachable u v ∧ H.weightedDist w u v ≤ α * p.weight w
  | u, _, .nil => by
    refine ⟨Reachable.refl u, ?_⟩
    rw [weightedDist_self hwH u, Walk.weight_nil, mul_zero]
  | u, v, .cons (v := z) huv q => by
    obtain ⟨hr_uz, hd_uz⟩ := hadj u z huv
    obtain ⟨hr_zv, hd_zv⟩ := reachable_and_weightedDist_le_of_walk hα hwG hwH hadj q
    refine ⟨hr_uz.trans hr_zv, ?_⟩
    have htri := weightedDist_triangle_of_reachable hwH hr_uz hr_zv
    have hedge : G.weightedDist w u z ≤ w u z := weightedDist_adj_le hwG huv
    have h1 : H.weightedDist w u z ≤ α * w u z :=
      hd_uz.trans (mul_le_mul_of_nonneg_left hedge hα)
    rw [Walk.weight_cons, mul_add]
    linarith

/-- **Peleg–Schäffer adjacent-pair sufficiency**: for `1 ≤ α` and nonnegative edge weights `w`,
a subgraph `H ≤ G` is a weighted multiplicative `α`-spanner of `(G, w)` if and only if every
edge `G.Adj u v` is `H`-reachable with `H.weightedDist w u v ≤ α * G.weightedDist w u v`. -/
theorem isWeightedMultSpanner_iff_forall_adj {G H : SimpleGraph V} {w : V → V → ℝ}
    {α : ℝ} (hα : 1 ≤ α) (hw : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w u v) :
    G.IsWeightedMultSpanner w α H ↔
      H ≤ G ∧ ∀ u v : V, G.Adj u v →
        H.Reachable u v ∧ H.weightedDist w u v ≤ α * G.weightedDist w u v := by
  rw [isWeightedMultSpanner_iff]
  refine and_congr_right fun hHG ↦ ⟨fun h u v huv ↦ h u v huv.reachable, fun hadj u v hr ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hwH : ∀ ⦃x y : V⦄, H.Adj x y → 0 ≤ w x y := fun _ _ hxy ↦ hw (hHG hxy)
  obtain ⟨p₀⟩ := hr
  refine ⟨(reachable_and_weightedDist_le_of_walk hα_pos.le hw hwH hadj p₀).1, ?_⟩
  rw [mul_comm, ← div_le_iff₀ hα_pos]
  refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  rw [div_le_iff₀ hα_pos, mul_comm]
  exact (reachable_and_weightedDist_le_of_walk hα_pos.le hw hwH hadj q).2

end AdjacentPairSufficiency

/-! ### Geodesic path attainment and minimum-weight spanners -/

section MinWeightSpanner

/-- **Finite-graph geodesic path attainment**: on a finite graph with nonnegative edge weights,
any reachable pair `(u, v)` is joined by a simple path `p : G.Path u v` whose weight attains
`G.weightedDist w u v`. -/
theorem exists_isPath_weight_eq_weightedDist (G : SimpleGraph V) [Finite V]
    {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Path u v, p.val.weight w = G.weightedDist w u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hrange_fin : (Set.range (Subtype.val : G.Path u v → G.Walk u v)).Finite :=
    Set.finite_range _
  let P_fin : Finset (G.Walk u v) := hrange_fin.toFinset
  let W_fin : Finset ℝ := P_fin.image (Walk.weight w)
  obtain ⟨q₀⟩ := hr
  let p₀ : G.Path u v := ⟨q₀.bypass, q₀.bypass_isPath⟩
  have hp₀_mem : p₀.val ∈ P_fin := hrange_fin.mem_toFinset.mpr ⟨p₀, rfl⟩
  have hW_ne : W_fin.Nonempty := ⟨p₀.val.weight w, Finset.mem_image.mpr ⟨p₀.val, hp₀_mem, rfl⟩⟩
  obtain ⟨q_min, hq_min_mem, hq_min_eq⟩ := Finset.mem_image.mp (W_fin.min'_mem hW_ne)
  obtain ⟨p_min, rfl⟩ := hrange_fin.mem_toFinset.mp hq_min_mem
  refine ⟨p_min, le_antisymm ?_ (weightedDist_le_weight hw p_min.val)⟩
  refine le_csInf ⟨q₀.weight w, q₀, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  let q_byp : G.Path u v := ⟨q.bypass, q.bypass_isPath⟩
  have hqb_mem : q_byp.val.weight w ∈ W_fin :=
    Finset.mem_image.mpr ⟨q_byp.val, hrange_fin.mem_toFinset.mpr ⟨q_byp, rfl⟩, rfl⟩
  have hmin : p_min.val.weight w ≤ q_byp.val.weight w := hq_min_eq ▸ W_fin.min'_le _ hqb_mem
  exact hmin.trans (q.weight_bypass_le hw)

/-- Explicit `Finset.sum` characterization of `SimpleGraph.totalEdgeWeight` for any
`[Fintype H.edgeSet]` instance. -/
lemma totalEdgeWeight_eq_sum (H : SimpleGraph V) [Finite V] [Fintype H.edgeSet]
    (w : Sym2 V → ℝ) :
    H.totalEdgeWeight w = ∑ e ∈ H.edgeFinset, w e := by
  rw [totalEdgeWeight_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [mem_edgeFinset]

/-- `SimpleGraph.totalEdgeWeight` is monotone under pointwise inequality of edge weights on edges
of `H`. -/
lemma totalEdgeWeight_mono (H : SimpleGraph V) [Finite V]
    {w₁ w₂ : Sym2 V → ℝ} (hle : ∀ e ∈ H.edgeSet, w₁ e ≤ w₂ e) :
    H.totalEdgeWeight w₁ ≤ H.totalEdgeWeight w₂ := by
  rw [totalEdgeWeight_def, totalEdgeWeight_def]
  exact Finset.sum_le_sum fun e he ↦ hle e ((Set.Finite.mem_toFinset _).mp he)

/-- `SimpleGraph.totalEdgeWeight` is monotone under subgraph inclusion `H₁ ≤ H₂` when edge
weights are nonnegative on `H₂`. -/
lemma totalEdgeWeight_le_of_le {H₁ H₂ : SimpleGraph V} [Finite V]
    (hH : H₁ ≤ H₂) {w : Sym2 V → ℝ} (hw_nonneg : ∀ e ∈ H₂.edgeSet, 0 ≤ w e) :
    H₁.totalEdgeWeight w ≤ H₂.totalEdgeWeight w := by
  rw [totalEdgeWeight_def, totalEdgeWeight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun e he _ ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at he ⊢
    exact edgeSet_mono hH he
  · rw [Set.Finite.mem_toFinset] at he
    exact hw_nonneg e he

/-- A subgraph `H` is a **minimum-weight `α`-spanner** of `(G, w)` if `H` is a weighted
multiplicative `α`-spanner of `G` minimizing `totalEdgeWeight` among all weighted
multiplicative `α`-spanners of `G`. -/
def IsMinWeightSpanner (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) (α : ℝ) (H : SimpleGraph V) : Prop :=
  G.IsWeightedMultSpanner w α H ∧
    ∀ H' : SimpleGraph V, G.IsWeightedMultSpanner w α H' →
      H.totalEdgeWeight (Sym2.lift ⟨w, hw⟩) ≤ H'.totalEdgeWeight (Sym2.lift ⟨w, hw⟩)

/-- Definitional expansion of `SimpleGraph.IsMinWeightSpanner`. -/
lemma isMinWeightSpanner_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) (α : ℝ) (H : SimpleGraph V) :
    G.IsMinWeightSpanner w hw α H =
      (G.IsWeightedMultSpanner w α H ∧
        ∀ H' : SimpleGraph V, G.IsWeightedMultSpanner w α H' →
          H.totalEdgeWeight (Sym2.lift ⟨w, hw⟩) ≤ H'.totalEdgeWeight (Sym2.lift ⟨w, hw⟩)) := rfl

/-- A minimum-weight `α`-spanner is in particular a weighted multiplicative `α`-spanner. -/
lemma IsMinWeightSpanner.isWeightedMultSpanner {G H : SimpleGraph V} [Fintype V]
    {w : V → V → ℝ} {hw : ∀ x y, w x y = w y x} {α : ℝ}
    (h : G.IsMinWeightSpanner w hw α H) : G.IsWeightedMultSpanner w α H := h.1

/-- Optimality inequality for a minimum-weight `α`-spanner against any competing `α`-spanner. -/
lemma IsMinWeightSpanner.le_totalEdgeWeight {G H H' : SimpleGraph V} [Fintype V]
    {w : V → V → ℝ} {hw : ∀ x y, w x y = w y x} {α : ℝ}
    (h : G.IsMinWeightSpanner w hw α H) (hH' : G.IsWeightedMultSpanner w α H') :
    H.totalEdgeWeight (Sym2.lift ⟨w, hw⟩) ≤ H'.totalEdgeWeight (Sym2.lift ⟨w, hw⟩) := h.2 H' hH'

/-- Every finite graph `G` with symmetric nonnegative edge weights admits a minimum-weight
multiplicative `α`-spanner for any `1 ≤ α`. -/
theorem exists_isMinWeightSpanner (G : SimpleGraph V) [Fintype V]
    {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    {α : ℝ} (hα : 1 ≤ α) :
    ∃ H : SimpleGraph V, G.IsMinWeightSpanner w hw_symm α H := by
  classical
  let ℱ : Finset (SimpleGraph V) :=
    (G.edgeFinset.powerset.image
      (fun E : Finset (Sym2 V) ↦ SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))).filter
      (fun H ↦ G.IsWeightedMultSpanner w α H)
  have hmem_of_spanner : ∀ H : SimpleGraph V, G.IsWeightedMultSpanner w α H → H ∈ ℱ := by
    intro H hH
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨H.edgeFinset, ?_, ?_⟩, hH⟩
    · exact Finset.mem_powerset.mpr fun e he ↦
        mem_edgeFinset.mpr (edgeSet_mono hH.le (mem_edgeFinset.mp he))
    · simp
  have hℱ_ne : ℱ.Nonempty := ⟨G, hmem_of_spanner G (isWeightedMultSpanner_self G hα hw_nonneg)⟩
  obtain ⟨H, hH_mem, hH_min⟩ :=
    Finset.exists_min_image ℱ (fun H ↦ H.totalEdgeWeight (Sym2.lift ⟨w, hw_symm⟩)) hℱ_ne
  exact ⟨H, (Finset.mem_filter.mp hH_mem).2, fun H' hH' ↦ hH_min H' (hmem_of_spanner H' hH')⟩

end MinWeightSpanner

/-! ### Metrication of weighted graphs -/

section Metrication

/-- Metrication of a weighted graph `(G, w)`: the subgraph of `G` obtained by deleting every edge
`(u, v)` whose direct weight strictly exceeds `G.weightedDist w u v` (symmetrized so that
adjacency is symmetric for arbitrary `w`). -/
def metricize (G : SimpleGraph V) (w : V → V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ w u v ≤ G.weightedDist w u v ∧ w v u ≤ G.weightedDist w v u
  symm := ⟨fun _ _ ⟨h, h₁, h₂⟩ ↦ ⟨h.symm, h₂, h₁⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

/-- Definitional adjacency expansion of `SimpleGraph.metricize`. -/
lemma metricize_def (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) :
    (G.metricize w).Adj u v =
      (G.Adj u v ∧ w u v ≤ G.weightedDist w u v ∧ w v u ≤ G.weightedDist w v u) := rfl

/-- Adjacency characterization of `SimpleGraph.metricize` for symmetric edge weights. -/
@[simp, grind =]
lemma metricize_adj (G : SimpleGraph V) {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    (u v : V) :
    (G.metricize w).Adj u v ↔ G.Adj u v ∧ w u v ≤ G.weightedDist w u v := by
  rw [metricize_def, hw v u, weightedDist_symm hw v u, and_self]

/-- The metrication `G.metricize w` is always a subgraph of `G`. -/
lemma metricize_le (G : SimpleGraph V) (w : V → V → ℝ) : G.metricize w ≤ G :=
  fun _ _ h ↦ h.1

private lemma exists_metricize_walk_of_weight_eq {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) :
    ∀ {u v : V} (q : G.Walk u v), q.weight w = G.weightedDist w u v →
      ∃ q' : (G.metricize w).Walk u v, q'.weight w = G.weightedDist w u v
  | u, _, .nil, hq => by
    refine ⟨Walk.nil, ?_⟩
    rw [Walk.weight_nil] at hq ⊢
    exact hq
  | u, v, .cons (v := z) huz q, hq => by
    rw [Walk.weight_cons] at hq
    have htri := weightedDist_triangle_of_reachable hw_nonneg huz.reachable ⟨q⟩
    have hq_ge : G.weightedDist w z v ≤ q.weight w := weightedDist_le_weight hw_nonneg q
    have huz_le : w u z ≤ G.weightedDist w u z := by linarith
    have huz_met : (G.metricize w).Adj u z := (metricize_adj G hw_symm u z).mpr ⟨huz, huz_le⟩
    have huz_ge : G.weightedDist w u z ≤ w u z := weightedDist_adj_le hw_nonneg huz
    have hq_eq : q.weight w = G.weightedDist w z v := by linarith
    obtain ⟨q', hq'⟩ := exists_metricize_walk_of_weight_eq hw_symm hw_nonneg q hq_eq
    refine ⟨Walk.cons huz_met q', ?_⟩
    rw [Walk.weight_cons, hq', ← hq_eq, hq]

/-- **Metrication distance preservation**: on a finite graph with positive symmetric edge weights,
`G.metricize w` preserves all reachability relations and all pairwise weighted distances. -/
theorem weightedDist_metricize_eq (G : SimpleGraph V) [Finite V]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (u v : V) :
    ((G.metricize w).Reachable u v ↔ G.Reachable u v) ∧
      (G.metricize w).weightedDist w u v = G.weightedDist w u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := exists_isPath_weight_eq_weightedDist G (fun _ _ h ↦ hw.nonneg h) hr
    obtain ⟨q', hq'⟩ :=
      exists_metricize_walk_of_weight_eq hw.symm (fun _ _ h ↦ hw.nonneg h) p.val hp
    have hrM : (G.metricize w).Reachable u v := ⟨q'⟩
    refine ⟨⟨fun _ ↦ hr, fun _ ↦ hrM⟩, le_antisymm ?_ ?_⟩
    · have hwM : ∀ ⦃x y : V⦄, (G.metricize w).Adj x y → 0 ≤ w x y :=
        fun _ _ h ↦ hw.nonneg (G.metricize_le w h)
      exact (weightedDist_le_weight hwM q').trans_eq hq'
    · exact weightedDist_anti (fun _ _ h ↦ hw.nonneg h) (G.metricize_le w) hrM
  · have hrM : ¬ (G.metricize w).Reachable u v :=
      fun h ↦ hr (h.mono (G.metricize_le w))
    refine ⟨⟨fun h ↦ absurd h hrM, fun h ↦ absurd h hr⟩, ?_⟩
    rw [weightedDist_of_not_reachable w hrM, weightedDist_of_not_reachable w hr]

/-- Any subgraph `H ≤ G.metricize w` is a weighted multiplicative `α`-spanner of `G.metricize w`
if and only if it is a weighted multiplicative `α`-spanner of `G`. -/
theorem isWeightedMultSpanner_metricize_iff {G H : SimpleGraph V} [Finite V]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (α : ℝ)
    (hHM : H ≤ G.metricize w) :
    (G.metricize w).IsWeightedMultSpanner w α H ↔ G.IsWeightedMultSpanner w α H := by
  rw [isWeightedMultSpanner_iff, isWeightedMultSpanner_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hHM.trans (G.metricize_le w), fun u v hrG ↦ ?_⟩,
      fun ⟨_, h⟩ ↦ ⟨hHM, fun u v hrM ↦ ?_⟩⟩
  · have hmet := weightedDist_metricize_eq G hw u v
    obtain ⟨hrH, hdist⟩ := h u v (hmet.1.mpr hrG)
    exact ⟨hrH, hdist.trans_eq (congrArg (α * ·) hmet.2)⟩
  · have hmet := weightedDist_metricize_eq G hw u v
    obtain ⟨hrH, hdist⟩ := h u v (hmet.1.mp hrM)
    exact ⟨hrH, hdist.trans_eq (congrArg (α * ·) hmet.2.symm)⟩

private lemma exists_split_walk_of_edges_nodup {G : SimpleGraph V} (w : V → V → ℝ) {u v : V} :
    ∀ {a b : V} (q : G.Walk a b), q.edges.Nodup → s(u, v) ∈ q.edges →
      ∃ (x y : V) (p₁ : G.Walk a x) (p₂ : G.Walk y b),
        s(x, y) = s(u, v) ∧ p₁.weight w + w x y + p₂.weight w = q.weight w ∧
          s(u, v) ∉ p₁.edges ∧ s(u, v) ∉ p₂.edges
  | _, _, .nil, _, hmem => by simp at hmem
  | a, b, .cons (v := c) hadj q', hnodup, hmem => by
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · refine ⟨a, c, .nil, q', heq.symm, ?_, by simp, heq ▸ hnodup.1⟩
      rw [Walk.weight_nil, zero_add, Walk.weight_cons]
    · obtain ⟨x, y, p₁, p₂, hxy, hwt, hp₁, hp₂⟩ :=
        exists_split_walk_of_edges_nodup w q' hnodup.2 hmem'
      refine ⟨x, y, .cons hadj p₁, p₂, hxy, ?_, ?_, hp₂⟩
      · rw [Walk.weight_cons, Walk.weight_cons, ← hwt]
        ring
      · simp only [Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨fun h ↦ hnodup.1 (h ▸ hmem'), hp₁⟩

private lemma lift_walk_avoiding_edge {H H' : SimpleGraph V} (w : V → V → ℝ) {u v : V}
    (hsub : ∀ ⦃x y : V⦄, H.Adj x y → s(x, y) ≠ s(u, v) → H'.Adj x y) :
    ∀ {a b : V} (q : H.Walk a b), s(u, v) ∉ q.edges →
      ∃ q' : H'.Walk a b, q'.weight w = q.weight w
  | a, _, .nil, _ => ⟨.nil, rfl⟩
  | a, b, .cons (v := c) hadj q, hnot => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    obtain ⟨q', hwt⟩ := lift_walk_avoiding_edge w hsub q hnot.2
    refine ⟨.cons (hsub hadj (Ne.symm hnot.1)) q', ?_⟩
    rw [Walk.weight_cons, Walk.weight_cons, hwt]

private lemma lift_walk_of_edges_subset {G H' : SimpleGraph V} (w : V → V → ℝ)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, e ∈ H'.edgeSet) :
    ∀ {a b : V} (q : G.Walk a b), (∀ e ∈ q.edges, e ∈ E) →
      ∃ q' : H'.Walk a b, q'.weight w = q.weight w
  | a, _, .nil, _ => ⟨.nil, rfl⟩
  | a, b, .cons (v := c) _ q, hsub => by
    have hac : H'.Adj a c := hE s(a, c) (hsub s(a, c) (by simp))
    obtain ⟨q', hwt⟩ := lift_walk_of_edges_subset w hE q fun e he ↦ hsub e (by simp [he])
    refine ⟨.cons hac q', ?_⟩
    rw [Walk.weight_cons, Walk.weight_cons, hwt]

private lemma sum_edges_toFinset_eq_weight [DecidableEq V] {G : SimpleGraph V} (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    ∀ {a b : V} (q : G.Walk a b), q.edges.Nodup →
      ∑ e ∈ q.edges.toFinset, Sym2.lift ⟨w, hw⟩ e = q.weight w
  | a, _, .nil, _ => by simp
  | a, b, .cons (v := c) _ q, hnodup => by
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    have hnot : s(a, c) ∉ q.edges.toFinset := by simpa using hnodup.1
    rw [Walk.edges_cons, List.toFinset_cons, Finset.sum_insert hnot, Sym2.lift_mk,
      sum_edges_toFinset_eq_weight w hw q hnodup.2, Walk.weight_cons]

/-- **Metrication inclusion for minimum-weight spanners**: every minimum-weight `α`-spanner `H`
of a finite graph `G` with positive symmetric edge weights satisfies `H ≤ G.metricize w`. -/
theorem le_metricize_of_isMinWeightSpanner {G H : SimpleGraph V} [Fintype V]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ}
    (hH : G.IsMinWeightSpanner w hw.symm α H) : H ≤ G.metricize w := by
  classical
  by_contra hnot
  obtain ⟨u, v, huv_H, huv_not_M⟩ : ∃ u v : V, H.Adj u v ∧ ¬ (G.metricize w).Adj u v := by
    by_contra! hall
    exact hnot fun x y hxy ↦ hall x y hxy
  have huv_G : G.Adj u v := hH.isWeightedMultSpanner.le huv_H
  have hlt_wt : G.weightedDist w u v < w u v := by
    by_contra hle
    push Not at hle
    exact huv_not_M ((metricize_adj G hw.symm u v).mpr ⟨huv_G, hle⟩)
  obtain ⟨P, hP_wt⟩ :=
    exists_isPath_weight_eq_weightedDist G (fun _ _ h ↦ hw.nonneg h) huv_G.reachable
  let E_P : Finset (Sym2 V) := P.val.edges.toFinset
  let H₁ : SimpleGraph V := H.deleteEdges {s(u, v)}
  let H₂ : SimpleGraph V := SimpleGraph.fromEdgeSet (E_P : Set (Sym2 V))
  let H' : SimpleGraph V := H₁ ⊔ H₂
  have hH₂_G : H₂ ≤ G := by
    intro x y hxy
    rw [fromEdgeSet_adj] at hxy
    have heP : s(x, y) ∈ P.val.edges := List.mem_toFinset.mp (Finset.mem_coe.mp hxy.1)
    exact P.val.edges_subset_edgeSet heP
  have hH'G : H' ≤ G :=
    sup_le ((SimpleGraph.deleteEdges_le {s(u, v)}).trans hH.isWeightedMultSpanner.le) hH₂_G
  have hH₁_lift : ∀ ⦃x y : V⦄, H.Adj x y → s(x, y) ≠ s(u, v) → H'.Adj x y := by
    intro x y hxy hne
    exact Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, Set.notMem_singleton_iff.mpr hne⟩)
  have hH₂_lift : ∀ e ∈ E_P, e ∈ H'.edgeSet := by
    intro e he
    rw [edgeSet_sup]
    refine Or.inr ?_
    rw [edgeSet_fromEdgeSet]
    refine ⟨Finset.mem_coe.mpr he, ?_⟩
    have heG : e ∈ G.edgeSet := P.val.edges_subset_edgeSet (List.mem_toFinset.mp he)
    induction e using Sym2.ind with
    | _ x y => exact G.ne_of_adj heG
  have hH'_span : G.IsWeightedMultSpanner w α H' := by
    rw [isWeightedMultSpanner_iff]
    refine ⟨hH'G, fun a b hrG ↦ ?_⟩
    obtain ⟨hrH, hdistH⟩ := hH.isWeightedMultSpanner.2 a b hrG
    have hwH : ∀ ⦃x y : V⦄, H.Adj x y → 0 ≤ w x y :=
      fun _ _ h ↦ hw.nonneg (hH.isWeightedMultSpanner.le h)
    have hwH' : ∀ ⦃x y : V⦄, H'.Adj x y → 0 ≤ w x y :=
      fun _ _ h ↦ hw.nonneg (hH'G h)
    obtain ⟨R, hR_wt⟩ := exists_isPath_weight_eq_weightedDist H hwH hrH
    by_cases heR : s(u, v) ∈ R.val.edges
    · obtain ⟨x, y, p₁, p₂, hxy, hsplit_wt, hp₁_not, hp₂_not⟩ :=
        exists_split_walk_of_edges_nodup w R.val R.property.isTrail.edges_nodup heR
      obtain ⟨p₁', hp₁'⟩ := lift_walk_avoiding_edge w hH₁_lift p₁ hp₁_not
      obtain ⟨p₂', hp₂'⟩ := lift_walk_avoiding_edge w hH₁_lift p₂ hp₂_not
      rcases Sym2.eq_iff.mp hxy with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
      · subst hxu hyv
        obtain ⟨P', hP'⟩ :=
          lift_walk_of_edges_subset w hH₂_lift P.val fun e he ↦ List.mem_toFinset.mpr he
        let Q : H'.Walk a b := (p₁'.append P').append p₂'
        have hQ_wt : Q.weight w ≤ R.val.weight w := by
          simp only [Q, Walk.weight_append]
          linarith
        refine ⟨⟨Q⟩, (weightedDist_le_weight hwH' Q).trans ?_⟩
        exact hQ_wt.trans (hR_wt.le.trans hdistH)
      · subst hxv hyu
        obtain ⟨P', hP'⟩ := lift_walk_of_edges_subset w hH₂_lift P.val.reverse fun e he ↦ by
          rw [Walk.edges_reverse, List.mem_reverse] at he
          exact List.mem_toFinset.mpr he
        let Q : H'.Walk a b := (p₁'.append P').append p₂'
        have hQ_wt : Q.weight w ≤ R.val.weight w := by
          simp only [Q, Walk.weight_append]
          have hPrev : P.val.reverse.weight w = P.val.weight w := P.val.weight_reverse hw.symm
          have hsym : w x y = w y x := hw.symm x y
          linarith
        refine ⟨⟨Q⟩, (weightedDist_le_weight hwH' Q).trans ?_⟩
        exact hQ_wt.trans (hR_wt.le.trans hdistH)
    · obtain ⟨R', hR'⟩ := lift_walk_avoiding_edge w hH₁_lift R.val heR
      refine ⟨⟨R'⟩, (weightedDist_le_weight hwH' R').trans ?_⟩
      exact hR'.le.trans (hR_wt.le.trans hdistH)
  have hwt_lt :
      H'.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) <
        H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) := by
    rw [totalEdgeWeight_eq_sum, totalEdgeWeight_eq_sum]
    let f : Sym2 V → ℝ := Sym2.lift ⟨w, hw.symm⟩
    have hf_nonneg : ∀ e ∈ (H.edgeFinset.erase s(u, v)) ∪ E_P, 0 ≤ f e := by
      intro e he
      have heG : e ∈ G.edgeSet := by
        rcases Finset.mem_union.mp he with he₁ | he₂
        · exact edgeSet_mono hH.isWeightedMultSpanner.le
            (mem_edgeFinset.mp (Finset.mem_of_mem_erase he₁))
        · exact P.val.edges_subset_edgeSet (List.mem_toFinset.mp he₂)
      induction e using Sym2.ind with
      | _ x y => exact hw.nonneg heG
    have hsub : H'.edgeFinset ⊆ (H.edgeFinset.erase s(u, v)) ∪ E_P := by
      intro e he
      rw [mem_edgeFinset, edgeSet_sup] at he
      rcases he with he₁ | he₂
      · rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he₁
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨he₁.2, mem_edgeFinset.mpr he₁.1⟩)
      · rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe] at he₂
        exact Finset.mem_union_right _ he₂.1
    have hsum1 : ∑ e ∈ H'.edgeFinset, f e ≤ ∑ e ∈ (H.edgeFinset.erase s(u, v)) ∪ E_P, f e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hf_nonneg e he
    have hunion_inter :=
      Finset.sum_union_inter (s₁ := H.edgeFinset.erase s(u, v)) (s₂ := E_P) (f := f)
    have hinter_nonneg : 0 ≤ ∑ e ∈ (H.edgeFinset.erase s(u, v)) ∩ E_P, f e :=
      Finset.sum_nonneg fun e he ↦ hf_nonneg e (Finset.mem_union_left _ (Finset.mem_inter.mp he).1)
    have herase : f s(u, v) + ∑ e ∈ H.edgeFinset.erase s(u, v), f e = ∑ e ∈ H.edgeFinset, f e :=
      Finset.add_sum_erase H.edgeFinset f (mem_edgeFinset.mpr huv_H)
    have hfuv : f s(u, v) = w u v := Sym2.lift_mk ⟨w, hw.symm⟩ u v
    have hEP : ∑ e ∈ E_P, f e = G.weightedDist w u v := by
      simpa [f, E_P] using
        (sum_edges_toFinset_eq_weight w hw.symm P.val P.property.isTrail.edges_nodup).trans hP_wt
    linarith
  exact not_lt_of_ge (hH.le_totalEdgeWeight hH'_span) hwt_lt

/-- **Metrication invariance of minimum-weight spanners**: on a finite graph `G` with positive
symmetric edge weights and `1 ≤ α`, a subgraph `H` is a minimum-weight `α`-spanner of
`G.metricize w` if and only if `H` is a minimum-weight `α`-spanner of `G`. -/
theorem isMinWeightSpanner_metricize_iff {G H : SimpleGraph V} [Fintype V]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α) :
    (G.metricize w).IsMinWeightSpanner w hw.symm α H ↔
      G.IsMinWeightSpanner w hw.symm α H := by
  have hwM : (G.metricize w).IsPosEdgeWeight w :=
    ⟨fun _ _ h ↦ hw.pos (G.metricize_le w h), hw.symm⟩
  constructor
  · intro hM
    have hHM : H ≤ G.metricize w := hM.isWeightedMultSpanner.le
    refine ⟨(isWeightedMultSpanner_metricize_iff hw α hHM).mp hM.isWeightedMultSpanner,
      fun H' hH'G ↦ ?_⟩
    obtain ⟨H₀, hH₀⟩ :=
      exists_isMinWeightSpanner G hw.symm (fun _ _ h ↦ hw.nonneg h) hα
    have hH₀M : H₀ ≤ G.metricize w := le_metricize_of_isMinWeightSpanner hw hH₀
    have hH₀_spanM : (G.metricize w).IsWeightedMultSpanner w α H₀ :=
      (isWeightedMultSpanner_metricize_iff hw α hH₀M).mpr hH₀.isWeightedMultSpanner
    exact (hM.le_totalEdgeWeight hH₀_spanM).trans (hH₀.le_totalEdgeWeight hH'G)
  · intro hG
    have hHM : H ≤ G.metricize w := le_metricize_of_isMinWeightSpanner hw hG
    refine ⟨(isWeightedMultSpanner_metricize_iff hw α hHM).mpr hG.isWeightedMultSpanner,
      fun H' hH'M ↦ ?_⟩
    have hH'G : G.IsWeightedMultSpanner w α H' :=
      (isWeightedMultSpanner_metricize_iff hw α hH'M.le).mp hH'M
    exact hG.le_totalEdgeWeight hH'G

end Metrication

/-! ### Concrete witnesses on `Fin 3` -/

section Witnesses

/-- Explicit symmetric edge weight on `Fin 3` assigning weight `3` to the non-metric edge
`s(0, 2)` and weight `1` to `s(0, 1)` and `s(1, 2)`. -/
def triWeight (x y : Fin 3) : ℝ :=
  if s(x, y) = s((0 : Fin 3), 2) then 3 else 1

/-- Symmetry of `SimpleGraph.triWeight`. -/
lemma triWeight_symm (x y : Fin 3) : triWeight x y = triWeight y x := by
  simp only [triWeight, Sym2.eq_swap]

private lemma one_le_triWeight (x y : Fin 3) : (1 : ℝ) ≤ triWeight x y := by
  simp only [triWeight]
  split_ifs <;> norm_num

private lemma triWeight_isPosEdgeWeight :
    (completeGraph (Fin 3)).IsPosEdgeWeight triWeight :=
  ⟨fun x y _ ↦ lt_of_lt_of_le zero_lt_one (one_le_triWeight x y), triWeight_symm⟩

private lemma two_le_triWeight_dist_of_not_adj {H : SimpleGraph (Fin 3)}
    (hHG : H ≤ completeGraph (Fin 3)) {u v : Fin 3} (huv : u ≠ v)
    (hr : H.Reachable u v) (hnadj : ¬ H.Adj u v) :
    (2 : ℝ) ≤ H.weightedDist triWeight u v := by
  obtain ⟨p⟩ := hr
  refine le_csInf ⟨p.weight triWeight, p, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  cases q with
  | nil => exact absurd rfl huv
  | @cons _ a _ hadj q' =>
    cases q' with
    | nil => exact absurd hadj hnadj
    | @cons _ b _ _ q'' =>
      have h1 := one_le_triWeight u a
      have h2 := one_le_triWeight a b
      have hq'' : 0 ≤ q''.weight triWeight :=
        q''.weight_nonneg fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg (hHG h)
      rw [Walk.weight_cons, Walk.weight_cons]
      linarith

private lemma one_le_completeGraph_three_weightedDist {u v : Fin 3} (huv : u ≠ v) :
    (1 : ℝ) ≤ (completeGraph (Fin 3)).weightedDist triWeight u v := by
  have hadj : (completeGraph (Fin 3)).Adj u v := huv
  refine le_csInf ⟨triWeight u v, Walk.cons hadj Walk.nil, by simp⟩ ?_
  rintro _ ⟨q, rfl⟩
  cases q with
  | nil => exact absurd rfl huv
  | @cons _ a _ _ q' =>
    have h1 := one_le_triWeight u a
    have hq' : 0 ≤ q'.weight triWeight :=
      q'.weight_nonneg fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg h
    rw [Walk.weight_cons]
    linarith

private lemma completeGraph_three_weightedDist_02 :
    (completeGraph (Fin 3)).weightedDist triWeight 0 2 = 2 := by
  have h01 : (completeGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (completeGraph (Fin 3)).Adj 1 2 := by decide
  let p : (completeGraph (Fin 3)).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hp_wt : p.weight triWeight = 2 := by
    simp [p, triWeight]
    norm_num
  refine le_antisymm
    ((weightedDist_le_weight (fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg h) p).trans_eq hp_wt) ?_
  refine le_csInf ⟨p.weight triWeight, p, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  cases q with
  | @cons _ a _ _ q' =>
    cases q' with
    | nil =>
      simp only [Walk.weight_cons, Walk.weight_nil, add_zero, triWeight, ↓reduceIte]
      norm_num
    | @cons _ b _ _ q'' =>
      have h1 := one_le_triWeight 0 a
      have h2 := one_le_triWeight a b
      have hq'' : 0 ≤ q''.weight triWeight :=
        q''.weight_nonneg fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg h
      rw [Walk.weight_cons, Walk.weight_cons]
      linarith

/-- Metrication of `completeGraph (Fin 3)` with edge `s(0, 2)` of weight `3 > 1 + 1` and edges
`s(0, 1)`, `s(1, 2)` of weight `1` deletes the non-metric edge `s(0, 2)` and equals
`pathGraph 3`. -/
theorem metricize_completeGraph_three_eq :
    (completeGraph (Fin 3)).metricize triWeight = pathGraph 3 := by
  ext u v
  rw [metricize_adj (completeGraph (Fin 3)) triWeight_symm u v, pathGraph_adj]
  fin_cases u <;> fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp
  · have hwt : triWeight 0 1 = 1 := by simp [triWeight]
    have hle := one_le_completeGraph_three_weightedDist (by decide : (0 : Fin 3) ≠ 1)
    simp [hwt, hle]
  · have hwt : triWeight 0 2 = 3 := by simp [triWeight]
    rw [completeGraph_three_weightedDist_02, hwt]
    norm_num
  · have hwt : triWeight 1 0 = 1 := by simp [triWeight]
    have hle := one_le_completeGraph_three_weightedDist (by decide : (1 : Fin 3) ≠ 0)
    simp [hwt, hle]
  · simp
  · have hwt : triWeight 1 2 = 1 := by simp [triWeight]
    have hle := one_le_completeGraph_three_weightedDist (by decide : (1 : Fin 3) ≠ 2)
    simp [hwt, hle]
  · have hwt : triWeight 2 0 = 3 := by simp [triWeight]
    rw [weightedDist_symm triWeight_symm 2 0, completeGraph_three_weightedDist_02, hwt]
    norm_num
  · have hwt : triWeight 2 1 = 1 := by simp [triWeight]
    have hle := one_le_completeGraph_three_weightedDist (by decide : (2 : Fin 3) ≠ 1)
    simp [hwt, hle]
  · simp

private lemma pathGraph_three_totalEdgeWeight :
    (pathGraph 3).totalEdgeWeight (Sym2.lift ⟨triWeight, triWeight_symm⟩) = 2 := by
  classical
  rw [totalEdgeWeight_eq_sum]
  have hedge : (pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]
      fin_cases x <;> fin_cases y <;> decide
  rw [hedge, Finset.sum_pair (by decide), Sym2.lift_mk, Sym2.lift_mk]
  simp only [triWeight]
  norm_num

private lemma completeGraph_three_totalEdgeWeight :
    (completeGraph (Fin 3)).totalEdgeWeight (Sym2.lift ⟨triWeight, triWeight_symm⟩) = 5 := by
  classical
  rw [totalEdgeWeight_eq_sum]
  have hedge : (completeGraph (Fin 3)).edgeFinset = {s(0, 1), s(1, 2), s(0, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet]
      fin_cases x <;> fin_cases y <;> decide
  rw [hedge, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Sym2.lift_mk, Sym2.lift_mk, Sym2.lift_mk]
  simp only [triWeight]
  norm_num

/-- Concrete witness on `Fin 3` for metrication and minimum-weight `1`-spanners:
`pathGraph 3` is a minimum-weight `1`-spanner of both `completeGraph (Fin 3)` and its metrication
`(completeGraph (Fin 3)).metricize triWeight` with optimal edge weight `2`, while
`completeGraph (Fin 3)` itself preserves distances (`IsWeightedMultSpanner`) with strictly
larger weight `5` and fails minimality. -/
theorem isMinWeightSpanner_completeGraph_three_witness :
    (∀ u v : Fin 3,
      ((completeGraph (Fin 3)).metricize triWeight).weightedDist triWeight u v =
        (completeGraph (Fin 3)).weightedDist triWeight u v) ∧
    (completeGraph (Fin 3)).IsMinWeightSpanner triWeight triWeight_symm 1 (pathGraph 3) ∧
    ((completeGraph (Fin 3)).metricize triWeight).IsMinWeightSpanner
      triWeight triWeight_symm 1 (pathGraph 3) ∧
    (pathGraph 3).totalEdgeWeight (Sym2.lift ⟨triWeight, triWeight_symm⟩) = 2 ∧
    (completeGraph (Fin 3)).IsWeightedMultSpanner triWeight 1 (completeGraph (Fin 3)) ∧
    ¬ (completeGraph (Fin 3)).IsMinWeightSpanner
      triWeight triWeight_symm 1 (completeGraph (Fin 3)) := by
  have hdist : ∀ u v : Fin 3,
      ((completeGraph (Fin 3)).metricize triWeight).weightedDist triWeight u v =
        (completeGraph (Fin 3)).weightedDist triWeight u v :=
    fun u v ↦ (weightedDist_metricize_eq (completeGraph (Fin 3)) triWeight_isPosEdgeWeight u v).2
  have hpath_span : (completeGraph (Fin 3)).IsWeightedMultSpanner triWeight 1 (pathGraph 3) := by
    have hM_span :
        ((completeGraph (Fin 3)).metricize triWeight).IsWeightedMultSpanner
          triWeight 1 ((completeGraph (Fin 3)).metricize triWeight) :=
      isWeightedMultSpanner_self _ le_rfl
        fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg (metricize_le _ _ h)
    conv_rhs at hM_span => rw [metricize_completeGraph_three_eq]
    exact (isWeightedMultSpanner_metricize_iff triWeight_isPosEdgeWeight 1
      metricize_completeGraph_three_eq.ge).mp hM_span
  have hpath_min :
      (completeGraph (Fin 3)).IsMinWeightSpanner triWeight triWeight_symm 1 (pathGraph 3) := by
    refine ⟨hpath_span, fun H' hH' ↦ ?_⟩
    have h01_G : (completeGraph (Fin 3)).Adj 0 1 := by decide
    have h12_G : (completeGraph (Fin 3)).Adj 1 2 := by decide
    have hr01 : H'.Reachable 0 1 := hH'.reachable h01_G.reachable
    have hr12 : H'.Reachable 1 2 := hH'.reachable h12_G.reachable
    have h01_H' : H'.Adj 0 1 := by
      by_contra hnadj
      have hdist_le := hH'.dist_le h01_G.reachable
      have hG01 : (completeGraph (Fin 3)).weightedDist triWeight 0 1 ≤ 1 :=
        (weightedDist_adj_le (fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg h) h01_G).trans_eq
          (by simp [triWeight])
      have hH'01 := two_le_triWeight_dist_of_not_adj hH'.le (by decide) hr01 hnadj
      linarith
    have h12_H' : H'.Adj 1 2 := by
      by_contra hnadj
      have hdist_le := hH'.dist_le h12_G.reachable
      have hG12 : (completeGraph (Fin 3)).weightedDist triWeight 1 2 ≤ 1 :=
        (weightedDist_adj_le (fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg h) h12_G).trans_eq
          (by simp [triWeight])
      have hH'12 := two_le_triWeight_dist_of_not_adj hH'.le (by decide) hr12 hnadj
      linarith
    have hle_H' : pathGraph 3 ≤ H' := by
      intro x y hxy
      rw [pathGraph_adj] at hxy
      fin_cases x <;> fin_cases y <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxy ⊢
      all_goals first
        | exact absurd hxy (by decide)
        | exact h01_H'
        | exact h01_H'.symm
        | exact h12_H'
        | exact h12_H'.symm
    exact totalEdgeWeight_le_of_le hle_H' fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y => exact triWeight_isPosEdgeWeight.nonneg (hH'.le he)
  have hM_min :
      ((completeGraph (Fin 3)).metricize triWeight).IsMinWeightSpanner
        triWeight triWeight_symm 1 (pathGraph 3) :=
    (isMinWeightSpanner_metricize_iff triWeight_isPosEdgeWeight le_rfl).mpr hpath_min
  have hself : (completeGraph (Fin 3)).IsWeightedMultSpanner triWeight 1 (completeGraph (Fin 3)) :=
    isWeightedMultSpanner_self _ le_rfl fun _ _ h ↦ triWeight_isPosEdgeWeight.nonneg h
  have hnot_min :
      ¬ (completeGraph (Fin 3)).IsMinWeightSpanner
        triWeight triWeight_symm 1 (completeGraph (Fin 3)) := by
    intro hmin
    have hle := hmin.le_totalEdgeWeight hpath_span
    rw [completeGraph_three_totalEdgeWeight, pathGraph_three_totalEdgeWeight] at hle
    norm_num at hle
  exact ⟨hdist, hpath_min, hM_min, pathGraph_three_totalEdgeWeight, hself, hnot_min⟩

end Witnesses

end SimpleGraph
