module

public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Topology.GeodesicQuasiIsometry
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Topology.Subpath

/-!
# Merge Trees: Geometric Realization, Partial Order, Shift Flow, and Isomorphism Space
This module develops cellular merge trees over finite combinatorial trees: geometric tree
realization (`isMetricTree_toUnitMetricGraph`, `isRealTree_toUnitMetricGraph`,
`compactSpace_toUnitMetricGraph`), the wedge carrier `MergeTreeSpace` with its shortest-path metric
and quotient topology, `MergeTree` and sublevel compactness, the ancestor `PartialOrder`, jointly
continuous shift flow `iShift`, semilattice `lca`/`lcaFinset`, finite `leaves`/`branchPoints`/
`criticalValues`, local ancestor neighborhoods, height-preserving homeomorphisms `Iso`, vertex
reindexing `reindex`, isomorphism moduli `MT`, constructive builder `ofRootedHeights`, and a 3-leaf
witness on `Fin 4`.

## Main declarations

- `AlgebraicTopology.isMetricTree_toUnitMetricGraph`,
  `AlgebraicTopology.isRealTree_toUnitMetricGraph`, `AlgebraicTopology.tripodCenter`,
  `AlgebraicTopology.compactSpace_toUnitMetricGraph`, `AlgebraicTopology.MergeTreeSpace`
- `AlgebraicTopology.MergeTreeSpace.toTree`, `AlgebraicTopology.MergeTreeSpace.toRay`,
  `AlgebraicTopology.MergeTreeSpace.projTree`, `AlgebraicTopology.MergeTreeSpace.projRay`,
  `AlgebraicTopology.MergeTreeSpace.continuous_iff_comp_toTree_toRay`
- `AlgebraicTopology.MergeTree`, `AlgebraicTopology.MergeTree.isCompact_sublevel`,
  `AlgebraicTopology.MergeTree.le`, `AlgebraicTopology.MergeTree.iShift`,
  `AlgebraicTopology.MergeTree.lca`, `AlgebraicTopology.MergeTree.lcaFinset`,
  `AlgebraicTopology.MergeTree.IsLeaf`, `AlgebraicTopology.MergeTree.IsBranchPoint`
- `AlgebraicTopology.MergeTree.leaves`, `AlgebraicTopology.MergeTree.branchPoints`,
  `AlgebraicTopology.MergeTree.criticalValues`, `AlgebraicTopology.MergeTree.Iso`,
  `AlgebraicTopology.MergeTree.reindex`, `AlgebraicTopology.MergeTree.ofRootedHeights`
- `AlgebraicTopology.MT`, `AlgebraicTopology.MergeTree.toMT`, `AlgebraicTopology.MT.numLeaves`,
  `AlgebraicTopology.MT.subspace`, `AlgebraicTopology.starThreeLeafTree`,
  `AlgebraicTopology.trivialOneLeafTree`, `AlgebraicTopology.instNontrivialMT`

## References

* David Beers, Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  arXiv:2509.02755 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology
open Filter Function Set
open scoped Topology unitInterval

/-! ### 1. Geometric Trees and $\mathbb{R}$-Tree Helpers -/
section GeometricTrees
variable {V : Type*} [Finite V] {Γ : SimpleGraph V}
/-- The unit-edge metric graph `Γ.toUnitMetricGraph` of a finite tree `Γ` is a metric tree. -/
theorem isMetricTree_toUnitMetricGraph (hΓ : Γ.IsTree) : Γ.toUnitMetricGraph.IsMetricTree := by
  rw [MetricGraph.isMetricTree_iff]
  exact ⟨Γ.isConnected_toUnitMetricGraph_iff.mpr hΓ.connected, inferInstance, inferInstance,
    inferInstance, by simpa only [Nat.card_coe_set_eq] using hΓ.ncard_edgeSet_add_one⟩
/-- `Γ.toUnitMetricGraph.Point` for a finite tree `Γ` is an $\mathbb{R}$-tree. -/
theorem isRealTree_toUnitMetricGraph (hΓ : Γ.IsTree) [Fact Γ.Connected] :
    Metric.IsRealTree Γ.toUnitMetricGraph.Point :=
  Γ.toUnitMetricGraph.isRealTree_of_isMetricTree (isMetricTree_toUnitMetricGraph hΓ)
/-- `Γ.toUnitMetricGraph.Point` for a finite tree `Γ` is compact. -/
theorem compactSpace_toUnitMetricGraph (hΓ : Γ.IsTree) [Fact Γ.Connected] :
    CompactSpace Γ.toUnitMetricGraph.Point :=
  let _ : Fact Γ.toUnitMetricGraph.IsConnected :=
    ⟨Γ.isConnected_toUnitMetricGraph_iff.mpr hΓ.connected⟩
  let _ : Fact Γ.toUnitMetricGraph.IsCompactGraph :=
    ⟨(isMetricTree_toUnitMetricGraph hΓ).isCompactGraph⟩
  Γ.toUnitMetricGraph.compactSpace_of_isCompactGraph
omit [Finite V] in
/-- `Γ.toUnitMetricGraph.Point` for a tree `Γ` is nonempty. -/
theorem nonempty_toUnitMetricGraph (hΓ : Γ.IsTree) : Nonempty Γ.toUnitMetricGraph.Point :=
  let _ : Nonempty V := hΓ.connected.nonempty; inferInstance
end GeometricTrees
section RealTreeHelpers
variable {X : Type*} [MetricSpace X] [Metric.IsRealTree X]
/-- In any $\mathbb{R}$-tree `X`, every path `γ : Path a b` covers `Metric.metricSegment X a b`. -/
theorem isRealTree_metricSegment_subset_range_path {a b : X} (γ : Path a b) :
    Metric.metricSegment X a b ⊆ Set.range γ := by
  intro z hz
  by_cases hza : z = a; · exact hza ▸ γ.source_mem_range
  by_cases hzb : z = b; · exact hzb ▸ γ.target_mem_range
  by_contra hnot
  let U : Set X := {w : X | dist a w < dist a z + dist z w}
  let V : Set X := {w : X | z ∈ Metric.metricSegment X a w ∧ w ≠ z}
  have hU_open : IsOpen U := isOpen_lt (continuous_const.dist continuous_id)
    (continuous_const.add (continuous_const.dist continuous_id))
  have hV_open : IsOpen V := Metric.isOpen_iff.mpr fun w ⟨hw, hwz⟩ ↦
    ⟨dist z w, dist_pos.mpr hwz.symm, fun w' hw' ↦ ⟨by
      rw [Metric.mem_ball, dist_comm] at hw'; have hwa := Metric.mem_metricSegment_iff.mp hw
      have h1 : dist a z + dist w w' < dist a w + dist z w' := by
        linarith [dist_nonneg (x := z) (y := w')]
      refine (le_max_iff.mp (Metric.IsRealTree.four_point_ineq a w z w')).elim
        (fun hle ↦ absurd (hle.trans_lt h1) (lt_irrefl _)) fun hle ↦ ?_
      rw [Metric.mem_metricSegment_iff]; have hzw := dist_comm w z
      exact le_antisymm (by linarith) (dist_triangle a z w'),
      fun hEq ↦ by rw [Metric.mem_ball, hEq, dist_comm] at hw'; exact hw'.false⟩⟩
  have hcov : Set.range γ ⊆ U ∪ V := by
    rintro _ ⟨t, rfl⟩; by_cases hmem : z ∈ Metric.metricSegment X a (γ t)
    exacts [Or.inr ⟨hmem, fun h ↦ hnot ⟨t, h⟩⟩, Or.inl (lt_of_le_of_ne (dist_triangle a z (γ t))
      fun hEq ↦ hmem (Metric.mem_metricSegment_iff.mpr hEq.symm))]
  have haU : a ∈ U := by
    simp only [U, Set.mem_ofPred_eq, dist_self]
    linarith [dist_pos.mpr (Ne.symm hza), dist_nonneg (x := z) (y := a)]
  obtain ⟨w, -, hwU, hwV⟩ := (isConnected_range γ.continuous).isPreconnected U V hU_open hV_open
    hcov ⟨a, γ.source_mem_range, haU⟩ ⟨b, γ.target_mem_range, hz, fun h ↦ hzb h.symm⟩
  exact hwU.ne (Metric.mem_metricSegment_iff.mp hwV.1).symm
/-- In any $\mathbb{R}$-tree `X`, every triple `x y z : X` has a unique tripod center lying on
all three pairwise metric segments `[x, y]`, `[x, z]`, and `[y, z]`. -/
theorem isRealTree_existsUnique_tripodCenter (x y z : X) :
    ∃! m : X, m ∈ Metric.metricSegment X x y ∧
      m ∈ Metric.metricSegment X x z ∧ m ∈ Metric.metricSegment X y z := by
  let s : ℝ := Metric.gromovProduct x y z
  have hs_def : 2 * s = dist x y + dist x z - dist y z := by
    simp only [s, Metric.gromovProduct_eq]; ring
  obtain ⟨m, ⟨hmxy, hxm⟩, -⟩ := Metric.IsRealTree.existsUnique_mem_metricSegment_dist_eq x y
    ⟨Metric.gromovProduct_nonneg x y z,
      by linarith [dist_triangle x y z, dist_comm z y, dist_comm x z]⟩
  have hm_sum := Metric.mem_metricSegment_iff.mp hmxy
  have hxz_my : m ∈ Metric.metricSegment X x z ∧ m ∈ Metric.metricSegment X y z := by
    rcases Metric.IsRealTree.metricSegment_subset_union x z y hmxy with hmz | hmz
    · have := Metric.mem_metricSegment_iff.mp hmz
      exact ⟨hmz, Metric.mem_metricSegment_iff.mpr (by rw [dist_comm y m]; linarith)⟩
    · rw [Metric.metricSegment_comm] at hmz; have h2 := Metric.mem_metricSegment_iff.mp hmz
      exact ⟨Metric.mem_metricSegment_iff.mpr (by rw [dist_comm y m] at h2; linarith), hmz⟩
  refine ⟨m, ⟨hmxy, hxz_my.1, hxz_my.2⟩, fun m' ⟨hm'xy, hm'xz, hm'yz⟩ ↦ ?_⟩
  have h1 := Metric.mem_metricSegment_iff.mp hm'xy; have h2 := Metric.mem_metricSegment_iff.mp hm'xz
  have h3 := Metric.mem_metricSegment_iff.mp hm'yz; rw [dist_comm y m'] at h3
  exact Metric.IsRealTree.eq_of_mem_metricSegment_of_dist_eq hm'xy hmxy (by linarith)
/-- Canonical tripod center (median) of three points `x y z : X` in an $\mathbb{R}$-tree. -/
noncomputable def tripodCenter (x y z : X) : X :=
  (isRealTree_existsUnique_tripodCenter x y z).choose
lemma tripodCenter_mem_left (x y z : X) : tripodCenter x y z ∈ Metric.metricSegment X x y :=
  (isRealTree_existsUnique_tripodCenter x y z).choose_spec.1.1
lemma tripodCenter_mem_mid (x y z : X) : tripodCenter x y z ∈ Metric.metricSegment X x z :=
  (isRealTree_existsUnique_tripodCenter x y z).choose_spec.1.2.1
lemma tripodCenter_mem_right (x y z : X) : tripodCenter x y z ∈ Metric.metricSegment X y z :=
  (isRealTree_existsUnique_tripodCenter x y z).choose_spec.1.2.2
lemma eq_tripodCenter_of_mem {x y z m : X} (h1 : m ∈ Metric.metricSegment X x y)
    (h2 : m ∈ Metric.metricSegment X x z) (h3 : m ∈ Metric.metricSegment X y z) :
    m = tripodCenter x y z :=
  (isRealTree_existsUnique_tripodCenter x y z).choose_spec.2 m ⟨h1, h2, h3⟩
lemma tripodCenter_comm_left (x y z : X) : tripodCenter x y z = tripodCenter y x z :=
  eq_tripodCenter_of_mem (Metric.metricSegment_comm y x ▸ tripodCenter_mem_left x y z)
    (tripodCenter_mem_right x y z) (tripodCenter_mem_mid x y z)
lemma tripodCenter_self_right (x r : X) : tripodCenter x r r = r :=
  (eq_tripodCenter_of_mem (Metric.right_mem_metricSegment x r)
    (Metric.right_mem_metricSegment x r) (Metric.left_mem_metricSegment r r)).symm
lemma tripodCenter_self_left (r y : X) : tripodCenter r y r = r :=
  (eq_tripodCenter_of_mem (Metric.left_mem_metricSegment r y)
    (Metric.left_mem_metricSegment r r) (Metric.right_mem_metricSegment y r)).symm
end RealTreeHelpers
/-! ### 2. `MergeTreeSpace`, Metric Structure, and Quotient Topology -/
section MergeTreeSpaceDefs
/-- Equivalence relation generating `MergeTreeSpace Γ root`, identifying `root ~ 0`. -/
def mergeTreeSetoid {V : Type*} (Γ : SimpleGraph V) (root : Γ.toUnitMetricGraph.Point) :
    Setoid (Γ.toUnitMetricGraph.Point ⊕ Set.Ico (0 : ℝ) 1) where
  r a b := a = b ∨ (a = .inl root ∧ b = .inr ⟨0, le_rfl, zero_lt_one⟩) ∨
    (a = .inr ⟨0, le_rfl, zero_lt_one⟩ ∧ b = .inl root)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ by
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]
      trans := fun ha hb ↦ by
        rcases ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · exact hb
        · rcases hb with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · cases h
          · exact Or.inl rfl
        · rcases hb with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl rfl
          · cases h }
/-- Pointed wedge sum of `Γ.toUnitMetricGraph.Point` and `[0, 1)` identifying `root` with `0`. -/
def MergeTreeSpace {V : Type*} (Γ : SimpleGraph V) (root : Γ.toUnitMetricGraph.Point) : Type _ :=
  Quotient (mergeTreeSetoid Γ root)
namespace MergeTreeSpace
variable {V : Type*} {Γ : SimpleGraph V} {root : Γ.toUnitMetricGraph.Point}
lemma mergeTreeSpace_def : MergeTreeSpace Γ root = Quotient (mergeTreeSetoid Γ root) := rfl
/-- Canonical embedding of the geometric tree into `MergeTreeSpace Γ root`. -/
def toTree (x : Γ.toUnitMetricGraph.Point) : MergeTreeSpace Γ root :=
  Quotient.mk (mergeTreeSetoid Γ root) (.inl x)
/-- Canonical embedding of `[0, 1)` into `MergeTreeSpace Γ root`. -/
def toRay (t : Set.Ico (0 : ℝ) 1) : MergeTreeSpace Γ root :=
  Quotient.mk (mergeTreeSetoid Γ root) (.inr t)
lemma toTree_def (x : Γ.toUnitMetricGraph.Point) :
    (toTree x : MergeTreeSpace Γ root) = Quotient.mk (mergeTreeSetoid Γ root) (.inl x) := rfl
lemma toRay_def (t : Set.Ico (0 : ℝ) 1) :
    (toRay t : MergeTreeSpace Γ root) = Quotient.mk (mergeTreeSetoid Γ root) (.inr t) := rfl
@[simp, grind =] theorem toTree_root :
    (toTree root : MergeTreeSpace Γ root) = toRay ⟨0, le_rfl, zero_lt_one⟩ :=
  Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
theorem toTree_injective : Function.Injective (toTree (Γ := Γ) (root := root)) := by
  intro x y hxy; rcases Quotient.exact hxy with h | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Sum.inl.inj h
  · cases h2
  · cases h1
theorem toRay_injective : Function.Injective (toRay (Γ := Γ) (root := root)) := by
  intro s t hst; rcases Quotient.exact hst with h | ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Sum.inr.inj h
  · cases h1
  · cases h2
@[simp, grind =] theorem toTree_eq_toTree_iff {x y : Γ.toUnitMetricGraph.Point} :
    (toTree x : MergeTreeSpace Γ root) = toTree y ↔ x = y := toTree_injective.eq_iff
@[simp, grind =] theorem toRay_eq_toRay_iff {s t : Set.Ico (0 : ℝ) 1} :
    (toRay s : MergeTreeSpace Γ root) = toRay t ↔ s = t := toRay_injective.eq_iff
@[simp, grind =] theorem toTree_eq_toRay_iff {x : Γ.toUnitMetricGraph.Point}
    {t : Set.Ico (0 : ℝ) 1} :
    (toTree x : MergeTreeSpace Γ root) = toRay t ↔ x = root ∧ t.val = 0 := by
  constructor
  · intro h; rcases Quotient.exact h with h | ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h
    · exact ⟨Sum.inl.inj h1, congrArg Subtype.val (Sum.inr.inj h2)⟩
    · cases h1
  · rintro ⟨rfl, ht⟩; rw [show t = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext ht, toTree_root]
@[simp, grind =] theorem toRay_eq_toTree_iff {t : Set.Ico (0 : ℝ) 1}
    {x : Γ.toUnitMetricGraph.Point} :
    (toRay t : MergeTreeSpace Γ root) = toTree x ↔ x = root ∧ t.val = 0 :=
  eq_comm.trans toTree_eq_toRay_iff
theorem eq_toTree_or_toRay (u : MergeTreeSpace Γ root) :
    (∃ x, u = toTree x) ∨ (∃ t, u = toRay t) := by
  induction u using Quotient.ind with
  | _ a => cases a with | inl x => exact Or.inl ⟨x, rfl⟩ | inr t => exact Or.inr ⟨t, rfl⟩
/-- Lift compatible maps on `Γ.toUnitMetricGraph.Point` and `Set.Ico (0 : ℝ) 1`. -/
def lift {α : Type*} (f : Γ.toUnitMetricGraph.Point → α) (g : Set.Ico (0 : ℝ) 1 → α)
    (hfg : f root = g ⟨0, le_rfl, zero_lt_one⟩) : MergeTreeSpace Γ root → α :=
  Quotient.lift (Sum.elim f g) (by
    rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [rfl, hfg, hfg.symm])
@[simp, grind =] lemma lift_toTree {α : Type*} (f : Γ.toUnitMetricGraph.Point → α)
    (g : Set.Ico (0 : ℝ) 1 → α) (hfg : f root = g ⟨0, le_rfl, zero_lt_one⟩)
    (x : Γ.toUnitMetricGraph.Point) : lift f g hfg (toTree x) = f x := rfl
@[simp, grind =] lemma lift_toRay {α : Type*} (f : Γ.toUnitMetricGraph.Point → α)
    (g : Set.Ico (0 : ℝ) 1 → α) (hfg : f root = g ⟨0, le_rfl, zero_lt_one⟩)
    (t : Set.Ico (0 : ℝ) 1) : lift f g hfg (toRay t) = g t := rfl
end MergeTreeSpace
end MergeTreeSpaceDefs
section MergeTreeSpaceMetric
variable {V : Type*} {Γ : SimpleGraph V} {root : Γ.toUnitMetricGraph.Point}
/-- Raw distance kernel on `Γ.toUnitMetricGraph.Point ⊕ Set.Ico (0 : ℝ) 1`. -/
noncomputable def mergeTreeSumDist (Γ : SimpleGraph V) (root : Γ.toUnitMetricGraph.Point)
    [Fact Γ.Connected] : Γ.toUnitMetricGraph.Point ⊕ Set.Ico (0 : ℝ) 1 →
    Γ.toUnitMetricGraph.Point ⊕ Set.Ico (0 : ℝ) 1 → ℝ
  | .inl x, .inl y => dist x y | .inr s, .inr t => |s.val - t.val|
  | .inl x, .inr t => dist x root + t.val | .inr t, .inl x => dist x root + t.val
private lemma mergeTreeSumDist_comm [Fact Γ.Connected]
    (a b : Γ.toUnitMetricGraph.Point ⊕ Set.Ico (0 : ℝ) 1) :
    mergeTreeSumDist Γ root a b = mergeTreeSumDist Γ root b a := by
  cases a <;> cases b <;> simp only [mergeTreeSumDist, dist_comm, abs_sub_comm]
private lemma mergeTreeSumDist_triangle [Fact Γ.Connected]
    (a b c : Γ.toUnitMetricGraph.Point ⊕ Set.Ico (0 : ℝ) 1) :
    mergeTreeSumDist Γ root a c ≤ mergeTreeSumDist Γ root a b + mergeTreeSumDist Γ root b c := by
  rcases a with x | s <;> rcases b with y | t <;> rcases c with z | u <;>
    simp only [mergeTreeSumDist]
  · exact dist_triangle x y z
  · linarith [dist_triangle x y root]
  · linarith [dist_triangle x root z, dist_comm root z, t.property.1]
  · linarith [neg_le_abs (t.val - u.val), le_abs_self (t.val - u.val), dist_nonneg (x :=
      x) (y := root)]
  · linarith [dist_triangle z y root, dist_comm z y, dist_comm y root, s.property.1]
  · have habs : |s.val - u.val| ≤ s.val + u.val :=
      abs_le.mpr ⟨by linarith [s.property.1, u.property.1], by linarith [s.property.1,
          u.property.1]⟩
    linarith [dist_nonneg (x := y) (y := root)]
  · linarith [neg_le_abs (s.val - t.val), le_abs_self (s.val - t.val),
      dist_nonneg (x := z) (y := root), t.property.1]
  · exact abs_sub_le s.val t.val u.val
/-- Canonical shortest-path `MetricSpace` structure on `MergeTreeSpace Γ root`. -/
noncomputable instance instMetricSpaceMergeTreeSpace (Γ : SimpleGraph V)
    (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    MetricSpace (MergeTreeSpace Γ root) where
  dist := Quotient.lift₂ (mergeTreeSumDist Γ root) fun _ _ _ _ ha hb ↦ by
    have hL : ∀ {u u' v}, (mergeTreeSetoid Γ root).r u u' →
        mergeTreeSumDist Γ root u v = mergeTreeSumDist Γ root u' v := by
      intro u u' v h; rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · rfl
      all_goals cases v with
        | inl y => simp [mergeTreeSumDist, dist_comm]
        | inr t => simp [mergeTreeSumDist, abs_of_nonneg t.property.1]
    have hC : ∀ u v, mergeTreeSumDist Γ root u v = mergeTreeSumDist Γ root v u := fun u v ↦ by
      cases u <;> cases v <;> simp only [mergeTreeSumDist, dist_comm, abs_sub_comm]
    exact (hL ha).trans (by rw [hC, hL hb, hC])
  dist_self u := by induction u using Quotient.ind with | _ a => cases a <;> simp [mergeTreeSumDist]
  dist_comm u v := by
    induction u, v using Quotient.inductionOn₂ with | _ a b => exact mergeTreeSumDist_comm a b
  dist_triangle u v w := by
    induction u, v, w using Quotient.inductionOn₃ with
    | _ a b c => exact mergeTreeSumDist_triangle a b c
  eq_of_dist_eq_zero {u v} h := by
    induction u, v using Quotient.inductionOn₂ with | _ a b =>
      rcases a with x | s <;> rcases b with y | t
      · exact congrArg MergeTreeSpace.toTree (dist_eq_zero.mp h)
      · change dist x root + t.val = 0 at h
        exact MergeTreeSpace.toTree_eq_toRay_iff.mpr
          ⟨dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := root), t.property.1]),
            by linarith [dist_nonneg (x := x) (y := root), t.property.1]⟩
      · change dist y root + s.val = 0 at h
        exact MergeTreeSpace.toRay_eq_toTree_iff.mpr
          ⟨dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := root), s.property.1]),
            by linarith [dist_nonneg (x := y) (y := root), s.property.1]⟩
      · change |s.val - t.val| = 0 at h
        exact congrArg MergeTreeSpace.toRay (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h)))
namespace MergeTreeSpace
@[simp, grind =] theorem dist_toTree_toTree (x y : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    dist (toTree x : MergeTreeSpace Γ root) (toTree y) = dist x y := rfl
@[simp, grind =] theorem dist_toRay_toRay (s t : Set.Ico (0 : ℝ) 1) [Fact Γ.Connected] :
    dist (toRay s : MergeTreeSpace Γ root) (toRay t) = |s.val - t.val| := rfl
@[simp, grind =] theorem dist_toTree_toRay (x : Γ.toUnitMetricGraph.Point) (t : Set.Ico (0 : ℝ) 1)
    [Fact Γ.Connected] :
    dist (toTree x : MergeTreeSpace Γ root) (toRay t) = dist x root + t.val := rfl
@[simp, grind =] theorem dist_toRay_toTree (t : Set.Ico (0 : ℝ) 1) (x : Γ.toUnitMetricGraph.Point)
    [Fact Γ.Connected] :
    dist (toRay t : MergeTreeSpace Γ root) (toTree x) = dist x root + t.val := rfl
theorem isometry_toTree (Γ : SimpleGraph V) (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    Isometry (toTree : Γ.toUnitMetricGraph.Point → MergeTreeSpace Γ root) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl
theorem isometry_toRay (Γ : SimpleGraph V) (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    Isometry (toRay : Set.Ico (0 : ℝ) 1 → MergeTreeSpace Γ root) :=
  Isometry.of_dist_eq fun s t ↦ by rw [dist_toRay_toRay, Subtype.dist_eq, Real.dist_eq]
@[continuity, fun_prop] theorem continuous_toTree (Γ : SimpleGraph V)
    (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    Continuous (toTree : Γ.toUnitMetricGraph.Point → MergeTreeSpace Γ root) :=
  (isometry_toTree Γ root).continuous
@[continuity, fun_prop] theorem continuous_toRay (Γ : SimpleGraph V)
    (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    Continuous (toRay : Set.Ico (0 : ℝ) 1 → MergeTreeSpace Γ root) :=
  (isometry_toRay Γ root).continuous
/-- Nonemptiness of `MergeTreeSpace Γ root` (witnessed by `toTree root`). -/
instance instNonempty : Nonempty (MergeTreeSpace Γ root) := ⟨toTree root⟩
/-- Canonical `1`-Lipschitz retraction onto the geometric tree. -/
noncomputable def projTree : MergeTreeSpace Γ root → Γ.toUnitMetricGraph.Point := lift id
  (fun _ ↦ root) rfl
@[simp, grind =] lemma projTree_toTree (x : Γ.toUnitMetricGraph.Point) :
    projTree (toTree x : MergeTreeSpace Γ root) = x := rfl
@[simp, grind =] lemma projTree_toRay (t : Set.Ico (0 : ℝ) 1) :
    projTree (toRay t : MergeTreeSpace Γ root) = root := rfl
@[continuity, fun_prop] theorem continuous_projTree (Γ : SimpleGraph V)
    (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    Continuous (projTree (Γ := Γ) (root := root)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  rcases eq_toTree_or_toRay u with ⟨x, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases eq_toTree_or_toRay v with ⟨y, rfl⟩ | ⟨t, rfl⟩
  exacts [by simp, by simp [le_add_of_nonneg_right t.property.1],
    by simp [dist_comm root y, le_add_of_nonneg_right s.property.1], by simp [abs_nonneg]]
/-- Canonical `1`-Lipschitz projection onto `Set.Ico (0 : ℝ) 1`. -/
noncomputable def projRay : MergeTreeSpace Γ root → Set.Ico (0 : ℝ) 1 :=
  lift (fun _ ↦ ⟨0, le_rfl, zero_lt_one⟩) id rfl
@[simp, grind =] lemma projRay_toTree (x : Γ.toUnitMetricGraph.Point) :
    projRay (toTree x : MergeTreeSpace Γ root) = ⟨0, le_rfl, zero_lt_one⟩ := rfl
@[simp, grind =] lemma projRay_toRay (t : Set.Ico (0 : ℝ) 1) :
    projRay (toRay t : MergeTreeSpace Γ root) = t := rfl
@[continuity, fun_prop] theorem continuous_projRay (Γ : SimpleGraph V)
    (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    Continuous (projRay (Γ := Γ) (root := root)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  rcases eq_toTree_or_toRay u with ⟨x, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases eq_toTree_or_toRay v with ⟨y, rfl⟩ | ⟨t, rfl⟩
  exacts [by simp, by simp [Subtype.dist_eq, abs_of_nonneg t.property.1, dist_nonneg],
    by simp [Subtype.dist_eq, abs_of_nonneg s.property.1, dist_nonneg],
    by simp [Subtype.dist_eq, Real.dist_eq]]
/-- The metric topology on `MergeTreeSpace Γ root` coincides with the quotient topology. -/
theorem isOpen_iff_preimage_toTree_toRay (s : Set (MergeTreeSpace Γ root)) [Fact Γ.Connected] :
    IsOpen s ↔ IsOpen (toTree ⁻¹' s) ∧ IsOpen (toRay ⁻¹' s) := by
  refine ⟨fun hs ↦ ⟨hs.preimage (continuous_toTree Γ root), hs.preimage (continuous_toRay Γ root)⟩,
    fun ⟨hsT, hsR⟩ ↦ Metric.isOpen_iff.mpr fun u hu ↦ ?_⟩
  by_cases hu0 : u = toTree root
  · subst hu0; obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hsT root hu
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hsR ⟨0, le_rfl, zero_lt_one⟩
      (by simpa [toTree_root] using hu)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv ↦ ?_⟩; rw [Metric.mem_ball] at hv
    rcases eq_toTree_or_toRay v with ⟨y, rfl⟩ | ⟨t, rfl⟩
    · exact hb₁ (Metric.mem_ball.mpr ((dist_toTree_toTree y root ▸ hv).trans_le (min_le_left _ _)))
    · rw [toTree_root, dist_toRay_toRay] at hv; exact hb₂ (Metric.mem_ball.mpr (by
        rw [Subtype.dist_eq, Real.dist_eq]; exact hv.trans_le (min_le_right _ _)))
  · rcases eq_toTree_or_toRay u with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hsT x hu
      refine ⟨min δ₁ (dist x root), lt_min hδ₁ (dist_pos.mpr fun h ↦ hu0 (by rw [h])),
        fun v hv ↦ ?_⟩
      rw [Metric.mem_ball] at hv; rcases eq_toTree_or_toRay v with ⟨y, rfl⟩ | ⟨t, rfl⟩
      · exact hb₁ (Metric.mem_ball.mpr ((dist_toTree_toTree y x ▸ hv).trans_le (min_le_left _ _)))
      · rw [dist_toRay_toTree] at hv; linarith [lt_of_lt_of_le hv (min_le_right _ _), t.property.1]
    · have ht0 : 0 < t.val := lt_of_le_of_ne t.property.1 fun h ↦
        hu0 (by rw [show t = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext h.symm, ← toTree_root])
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hsR t hu
      refine ⟨min δ₁ t.val, lt_min hδ₁ ht0, fun v hv ↦ ?_⟩; rw [Metric.mem_ball] at hv
      rcases eq_toTree_or_toRay v with ⟨y, rfl⟩ | ⟨s', rfl⟩
      · rw [dist_toTree_toRay] at hv
        linarith [lt_of_lt_of_le hv (min_le_right _ _), dist_nonneg (x := y) (y := root)]
      · rw [dist_toRay_toRay] at hv; exact hb₁ (Metric.mem_ball.mpr (by
          rw [Subtype.dist_eq, Real.dist_eq]; exact hv.trans_le (min_le_left _ _)))
/-- Continuity out of `MergeTreeSpace Γ root`: `f` is continuous iff `f ∘ toTree` and
`f ∘ toRay` are continuous. -/
theorem continuous_iff_comp_toTree_toRay {Y : Type*} [TopologicalSpace Y]
    (f : MergeTreeSpace Γ root → Y) [Fact Γ.Connected] :
    Continuous f ↔ Continuous (f ∘ toTree) ∧ Continuous (f ∘ toRay) :=
  ⟨fun hf ↦ ⟨hf.comp (continuous_toTree Γ root), hf.comp (continuous_toRay Γ root)⟩,
    fun ⟨hT, hR⟩ ↦ continuous_def.mpr fun _ hU ↦
      (isOpen_iff_preimage_toTree_toRay _).mpr ⟨hU.preimage hT, hU.preimage hR⟩⟩
/-- Every capped subtree `Set.range toTree ∪ toRay '' {t | t.1 ≤ c}` (`c < 1`) is compact. -/
theorem isCompact_range_toTree_union_toRay [Finite V] (hΓ : Γ.IsTree) [Fact Γ.Connected]
    (c : ℝ) (hc : c < 1) : IsCompact (Set.range (toTree (Γ := Γ) (root := root)) ∪
      toRay '' {t : Set.Ico (0 : ℝ) 1 | t.val ≤ c}) := by
  have : CompactSpace Γ.toUnitMetricGraph.Point := compactSpace_toUnitMetricGraph hΓ
  refine (isCompact_range (continuous_toTree Γ root)).union
    ((?_ : IsCompact _).image (continuous_toRay Γ root))
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' {t : Set.Ico (0 : ℝ) 1 | t.val ≤ c} = Set.Icc (0 : ℝ) c := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨by rintro ⟨t, htc, rfl⟩; exact ⟨t.property.1, htc⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨r, h0, h1.trans_lt hc⟩, h1, rfl⟩⟩
  rw [himg]; exact isCompact_Icc
end MergeTreeSpace
end MergeTreeSpaceMetric
/-! ### 3. Merge Trees (`MergeTree`) and Sublevel Compactness -/
/-- A cellular *merge tree* on finite vertex set `V`: a finite combinatorial tree `graph` with
basepoint `root` and a continuous height function `toFun` on `MergeTreeSpace graph root` strictly
increasing along `[0, 1)` to `+∞` and along every injective path in the tree toward `root`. -/
structure MergeTree (V : Type*) [Fintype V] where
  /-- Underlying finite combinatorial tree. -/
  graph : SimpleGraph V
  /-- Tree axiom on `graph`. -/
  isTree : graph.IsTree
  /-- Distinguished root point in the geometric realization of `graph`. -/
  root : graph.toUnitMetricGraph.Point
  /-- Height function on the merge tree space. -/
  toFun : MergeTreeSpace graph root → ℝ
  /-- Continuity of the height function. -/
  continuous_toFun : let _ : Fact graph.Connected := ⟨isTree.connected⟩; Continuous toFun
  /-- Strict monotonicity of the height function along `[0, 1)`. -/
  strictMono_toRay : StrictMono (fun t : Set.Ico (0 : ℝ) 1 ↦ toFun (MergeTreeSpace.toRay t))
  /-- Divergence to `+∞` along `[0, 1)` as the parameter approaches `1⁻`. -/
  tendsto_toRay_atTop :
    Filter.Tendsto (fun t : Set.Ico (0 : ℝ) 1 ↦ toFun (MergeTreeSpace.toRay t))
      (Filter.comap Subtype.val (𝓝[<] 1)) Filter.atTop
  /-- Strict monotonicity along every injective path in the geometric tree to `root`. -/
  strictMono_injective_path :
    let _ : Fact graph.Connected := ⟨isTree.connected⟩
    ∀ ⦃y : graph.toUnitMetricGraph.Point⦄ (γ : Path y root), Function.Injective γ →
      StrictMono (fun t : unitInterval ↦ toFun (MergeTreeSpace.toTree (γ t)))
namespace MergeTree
section BasicAPI
variable {V : Type*} [Fintype V]
/-- Coerce a merge tree `T` to its underlying carrier space `MergeTreeSpace T.graph T.root`. -/
instance instCoeSort : CoeSort (MergeTree V) (Type _) := ⟨fun T ↦ MergeTreeSpace T.graph T.root⟩
/-- Coerce a merge tree `T` to its height function `T → ℝ`. -/
instance instCoeFun : CoeFun (MergeTree V) (fun T ↦ T → ℝ) := ⟨fun T ↦ T.toFun⟩
/-- Shortest-path metric space instance on the carrier space of a merge tree. -/
noncomputable instance instMetricSpace (T : MergeTree V) : MetricSpace T :=
  let hconn : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  @instMetricSpaceMergeTreeSpace V T.graph T.root hconn
/-- Nonemptiness of a merge tree carrier (witnessed by its root). -/
instance instNonempty (T : MergeTree V) : Nonempty T := ⟨MergeTreeSpace.toTree T.root⟩
@[continuity, fun_prop] theorem continuous (T : MergeTree V) : Continuous (T : T → ℝ) :=
  T.continuous_toFun
private lemma continuous_toTree (T : MergeTree V) [Fact T.graph.Connected] :
    Continuous (fun x ↦ (MergeTreeSpace.toTree x : T)) := MergeTreeSpace.continuous_toTree _ _
private lemma continuous_toRay (T : MergeTree V) :
    Continuous (fun t ↦ (MergeTreeSpace.toRay t : T)) :=
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩; MergeTreeSpace.continuous_toRay _ _
private lemma continuous_projTree (T : MergeTree V) [Fact T.graph.Connected] :
    Continuous (fun u : T ↦ MergeTreeSpace.projTree u) := MergeTreeSpace.continuous_projTree _ _
private lemma continuous_projRay (T : MergeTree V) :
    Continuous (fun u : T ↦ MergeTreeSpace.projRay u) :=
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩; MergeTreeSpace.continuous_projRay _ _
/-- Every sublevel set `{x : T | T x ≤ M}` of a merge tree is compact. -/
theorem isCompact_sublevel (T : MergeTree V) (M : ℝ) : IsCompact {x : T | T x ≤ M} := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  obtain ⟨U, hU, hUsub⟩ := Filter.mem_comap.mp (T.tendsto_toRay_atTop (Filter.Ioi_mem_atTop M))
  obtain ⟨c, hc1, hcsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  exact (MergeTreeSpace.isCompact_range_toTree_union_toRay T.isTree c hc1).of_isClosed_subset
    (isClosed_Iic.preimage T.continuous) fun x hx ↦ by
      rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨y, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨t, not_lt.mp fun hlt ↦ (not_le_of_gt (hUsub
          (hcsub ⟨hlt, t.property.2⟩))) hx, rfl⟩
end BasicAPI
/-! ### 4. Ancestor Partial Order, Shift Flow `iShift`, and `lca` -/
section PartialOrderSection
variable {V : Type*} [Fintype V] (T : MergeTree V)
/-- Ancestor relation on `T`: `u ≤ v` iff `u = v` or a `T`-strictly increasing path joins
`u` to `v`. -/
def le (u v : T) : Prop := u = v ∨ ∃ γ : Path u v, StrictMono (fun t : unitInterval ↦ T (γ t))
lemma le_def (u v : T) :
    T.le u v = (u = v ∨ ∃ γ : Path u v, StrictMono (fun t : unitInterval ↦ T (γ t))) := rfl
private lemma strictMono_trans_path {u v w : T}
    (γ₁ : Path u v) (h₁ : StrictMono (fun t : unitInterval ↦ T (γ₁ t)))
    (γ₂ : Path v w) (h₂ : StrictMono (fun t : unitInterval ↦ T (γ₂ t))) :
    StrictMono (fun t : unitInterval ↦ T ((γ₁.trans γ₂) t)) := by
  intro s t hst; dsimp only; rw [Path.trans_apply, Path.trans_apply]
  split_ifs with hs ht ht
  · exact h₁ (Subtype.coe_lt_coe.mp (by dsimp; linarith [show (s : ℝ) < t from hst]))
  · exact lt_of_le_of_lt
      ((h₁.monotone (Subtype.coe_le_coe.mp (by dsimp; linarith))).trans_eq (congrArg T γ₁.target))
      ((congrArg T γ₂.source.symm).trans_lt
        (h₂ (Subtype.coe_lt_coe.mp (by dsimp; linarith [not_le.mp ht]))))
  · exact absurd (le_trans (le_of_lt (Subtype.coe_lt_coe.mp hst)) ht) hs
  · exact h₂ (Subtype.coe_lt_coe.mp (by dsimp; linarith [show (s : ℝ) < t from hst]))
private lemma lt_of_le_of_ne_aux {u v : T} (huv : T.le u v) (hne : u ≠ v) : T u < T v := by
  rcases huv with rfl | ⟨γ, hγ⟩
  exacts [absurd rfl hne, by simpa only [γ.source, γ.target] using hγ (zero_lt_one : (0 : I) < 1)]
/-- Ancestor partial order on `T`. -/
noncomputable instance instPartialOrder : PartialOrder T where
  le := T.le; le_refl u := Or.inl rfl
  le_trans u v w huv hvw := by
    rcases huv with rfl | ⟨γ₁, hγ₁⟩; · exact hvw
    rcases hvw with rfl | ⟨γ₂, hγ₂⟩; · exact Or.inr ⟨γ₁, hγ₁⟩
    exact Or.inr ⟨γ₁.trans γ₂, strictMono_trans_path T γ₁ hγ₁ γ₂ hγ₂⟩
  le_antisymm u v huv hvu := by
    by_contra hne
    exact lt_asymm (lt_of_le_of_ne_aux T huv hne) (lt_of_le_of_ne_aux T hvu (Ne.symm hne))
lemma le_iff (u v : T) :
    u ≤ v ↔ u = v ∨ ∃ γ : Path u v, StrictMono (fun t : unitInterval ↦ T (γ t)) := Iff.rfl
/-- Strict monotonicity of the height function with respect to the strict ancestor order `<`. -/
theorem strictMono_of_le {u v : T} (h : u < v) : T u < T v := lt_of_le_of_ne_aux T h.le h.ne
/-- Monotonicity of the height function with respect to the ancestor partial order `≤`. -/
theorem monotone_toFun : Monotone (T : T → ℝ) := fun _ _ h ↦
  (eq_or_lt_of_le h).elim (fun heq ↦ heq ▸ le_rfl) (fun hlt ↦ (strictMono_of_le T hlt).le)
private lemma geodesicPath_isRealTree {X : Type*} [MetricSpace X] [Metric.IsRealTree X] (a b : X) :
    ∃ γ : Path a b, Set.range γ = Metric.metricSegment X a b ∧ (a ≠ b → Function.Injective γ) := by
  obtain ⟨φ, hφ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
  let γ : Path a b := ⟨⟨fun t ↦ φ t.val,
    continuousOn_iff_continuous_domRestrict.mp hφ.lipschitzOnWith.continuousOn⟩,
    hφ.source, hφ.target⟩
  refine ⟨γ, ?_, fun hab s t hst ↦ ?_⟩
  · rw [← Metric.IsRealTree.image_Icc_eq_metricSegment hφ]; ext z
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.val, t.property, ht⟩, fun ⟨x, hx, hxz⟩ ↦ ⟨⟨x, hx⟩, hxz⟩⟩
  · have hdist := hφ.dist_eq s.val s.property t.val t.property
    change dist (γ s) (γ t) = |(s : ℝ) - t| * dist a b at hdist; rw [hst, dist_self] at hdist
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
      ((mul_eq_zero.mp hdist.symm).resolve_right (dist_ne_zero.mpr hab))))
private lemma strictMono_path_notMem_openRay {u : T} {x : T.graph.toUnitMetricGraph.Point}
    (γ : Path u (MergeTreeSpace.toTree x)) (hγ : StrictMono (fun t : unitInterval ↦ T (γ t))) :
    ∀ t : unitInterval, (MergeTreeSpace.projRay (γ t)).val = 0 := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩; intro t₀; by_contra hpos
  have ht₀_pos : 0 < (MergeTreeSpace.projRay (γ t₀)).val :=
    lt_of_le_of_ne (MergeTreeSpace.projRay (γ t₀)).property.1 (Ne.symm hpos)
  let r₀ := MergeTreeSpace.projRay (γ t₀)
  have hγt₀ : γ t₀ = MergeTreeSpace.toRay r₀ := by
    rcases MergeTreeSpace.eq_toTree_or_toRay (γ t₀) with ⟨y, hy⟩ | ⟨s, hs⟩
    · simp only [hy, MergeTreeSpace.projRay_toTree] at ht₀_pos; exact absurd ht₀_pos (lt_irrefl 0)
    · simp only [r₀, hs, MergeTreeSpace.projRay_toRay]
  let F : Set unitInterval := {t : unitInterval | (MergeTreeSpace.projRay (γ t)).val = 0}
  have hF_closed : IsClosed F := isClosed_singleton.preimage
    (continuous_subtypeVal.comp (T.continuous_projRay.comp γ.continuous))
  obtain ⟨t₁, ⟨ht₁F, ht₀t₁⟩, ht₁_min⟩ := (hF_closed.inter isClosed_Ici).isCompact.exists_isLeast
    ⟨1, by simp only [F, Set.mem_ofPred_eq, γ.target, MergeTreeSpace.projRay_toTree], t₀.property.2⟩
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₀t₁ fun heq ↦ hpos (heq ▸ ht₁F)
  have hγt₁ : γ t₁ = MergeTreeSpace.toRay ⟨0, le_rfl, zero_lt_one⟩ := by
    have hev : ∀ᶠ t in 𝓝[<] t₁, γ t = MergeTreeSpace.toRay (MergeTreeSpace.projRay (γ t)) := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_t₁] with t ⟨ht₀t, htt₁⟩
      have hnotF : t ∉ F := fun hF ↦ (ht₁_min ⟨hF, ht₀t.le⟩).not_gt htt₁
      rcases MergeTreeSpace.eq_toTree_or_toRay (γ t) with ⟨y, hy⟩ | ⟨s, hs⟩
      · exact absurd (by simp only [F, Set.mem_ofPred_eq, hy, MergeTreeSpace.projRay_toTree]) hnotF
      · simp [hs]
    have : (𝓝[<] t₁).NeBot := nhdsLT_neBot_of_exists_lt ⟨t₀, ht₀_lt_t₁⟩
    have heq := tendsto_nhds_unique
      ((γ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      ((T.continuous_toRay.comp (T.continuous_projRay.comp
        γ.continuous)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h0 : MergeTreeSpace.projRay (γ t₁) = ⟨0, le_rfl, zero_lt_one⟩ := Subtype.ext ht₁F
    change γ t₁ = MergeTreeSpace.toRay (MergeTreeSpace.projRay (γ t₁)) at heq; rwa [h0] at heq
  have hlt1 : T (γ t₀) < T (γ t₁) := hγ ht₀_lt_t₁; rw [hγt₀, hγt₁] at hlt1
  exact lt_asymm hlt1 (T.strictMono_toRay (Subtype.coe_lt_coe.mp ht₀_pos))
private lemma toTree_le_toTree_of_mem_metricSegment [Fact T.graph.Connected]
    {x y : T.graph.toUnitMetricGraph.Point}
    (hy : y ∈ Metric.metricSegment T.graph.toUnitMetricGraph.Point x T.root) :
    (MergeTreeSpace.toTree x : T) ≤ MergeTreeSpace.toTree y := by
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  by_cases hxy : x = y; · subst hxy; exact le_rfl
  obtain ⟨γ₁, hγ₁_range, hγ₁_inj⟩ := geodesicPath_isRealTree x y
  by_cases hyr : y = T.root
  · subst hyr
    exact Or.inr ⟨γ₁.map T.continuous_toTree, T.strictMono_injective_path γ₁ (hγ₁_inj hxy)⟩
  obtain ⟨γ₂, hγ₂_range, hγ₂_inj⟩ := geodesicPath_isRealTree y T.root
  have hmeet : Set.range γ₁ ∩ Set.range γ₂ = {y} := by
    rw [hγ₁_range, hγ₂_range]; ext z
    simp only [Set.mem_inter_iff, Metric.mem_metricSegment_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun h ↦ h ▸ ⟨by simp, by simp⟩⟩
    have := Metric.mem_metricSegment_iff.mp hy; have := dist_triangle x z T.root
    exact dist_eq_zero.mp (by linarith [dist_nonneg (x := z) (y := y), dist_comm y z])
  have hinj_cross : ∀ {s t : unitInterval} (hs : (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2),
      γ₁ ⟨2 * (s : ℝ), by linarith [s.property.1], by linarith [hs]⟩ =
        γ₂ ⟨2 * (t : ℝ) - 1, by linarith [not_le.mp ht], by linarith [t.property.2]⟩ → s = t := by
    intro s t _ ht hst
    have hmem : γ₁ _ ∈ Set.range γ₁ ∩ Set.range γ₂ := ⟨Set.mem_range_self _, ⟨_, hst.symm⟩⟩
    rw [hmeet, Set.mem_singleton_iff] at hmem
    exact absurd (congrArg Subtype.val (hγ₂_inj hyr (hst.symm.trans (hmem.trans γ₂.source.symm))))
      (by dsimp; linarith [not_le.mp ht])
  have hinj : Function.Injective (γ₁.trans γ₂) := fun s t hst ↦ by
    rw [Path.trans_apply, Path.trans_apply] at hst; split_ifs at hst with hs ht ht
    exacts [Subtype.ext (by linarith [congrArg Subtype.val (hγ₁_inj hxy hst)]),
      hinj_cross hs ht hst, (hinj_cross ht hs hst.symm).symm,
      Subtype.ext (by linarith [congrArg Subtype.val (hγ₂_inj hyr hst)])]
  have hsm := T.strictMono_injective_path (γ₁.trans γ₂) hinj
  refine Or.inr ⟨γ₁.map T.continuous_toTree, fun s t hst ↦ ?_⟩
  have heval : ∀ r : unitInterval,
      (γ₁.trans γ₂) ⟨(r : ℝ) / 2, by linarith [r.property.1], by linarith [r.property.2]⟩ =
          γ₁ r := fun r ↦ by
    rw [Path.trans_apply]; split_ifs with h
    · congr 1; apply Subtype.ext; change 2 * ((r : ℝ) / 2) = r; ring
    · exfalso; change ¬ (r : ℝ) / 2 ≤ 1 / 2 at h; linarith [r.property.2]
  have hhalf : (⟨(s : ℝ) / 2, by linarith [s.property.1], by linarith [s.property.2]⟩ :
      unitInterval) <
      ⟨(t : ℝ) / 2, by linarith [t.property.1], by linarith [t.property.2]⟩ :=
          Subtype.coe_lt_coe.mp (by
    change (s : ℝ) / 2 < (t : ℝ) / 2; linarith [show (s : ℝ) < t from hst])
  simpa only [heval, Path.map_coe, Function.comp_apply] using hsm hhalf
/-- Exact characterization of `≤` between two points in the geometric tree. -/
theorem toTree_le_toTree_iff [Fact T.graph.Connected]
    (x y : T.graph.toUnitMetricGraph.Point) :
    (MergeTreeSpace.toTree x : T) ≤ MergeTreeSpace.toTree y ↔
      y ∈ Metric.metricSegment T.graph.toUnitMetricGraph.Point x T.root := by
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  refine ⟨fun h ↦ ?_, toTree_le_toTree_of_mem_metricSegment T⟩
  rcases h with heq | ⟨γ, hγ⟩
  · obtain rfl := MergeTreeSpace.toTree_injective heq; exact Metric.left_mem_metricSegment x T.root
  · have hproj := strictMono_path_notMem_openRay T γ hγ
    let γT : Path x y := ⟨⟨fun t ↦ MergeTreeSpace.projTree (γ t),
      T.continuous_projTree.comp γ.continuous⟩, by simp [γ.source], by simp [γ.target]⟩
    have htoTree : ∀ t : unitInterval, MergeTreeSpace.toTree (γT t) = γ t := fun t ↦ by
      rcases MergeTreeSpace.eq_toTree_or_toRay (γ t) with ⟨z, hz⟩ | ⟨s, hs⟩
      · simp [γT, hz]
      · have hs0 : s = ⟨0, le_rfl, zero_lt_one⟩ :=
          Subtype.ext (by have := hproj t; rwa [hs, MergeTreeSpace.projRay_toRay] at this)
        simp [γT, hs, hs0]
    obtain ⟨s, hs⟩ := isRealTree_metricSegment_subset_range_path γT
      (tripodCenter_mem_left x y T.root)
    have hT_m_le_y : T (MergeTreeSpace.toTree (tripodCenter x y T.root)) ≤
        T (MergeTreeSpace.toTree y) := by
      rw [show MergeTreeSpace.toTree (tripodCenter x y T.root) = γ s by rw [← hs, htoTree s]]
      exact (hγ.monotone s.property.2).trans_eq (congrArg T γ.target)
    by_cases hmy : tripodCenter x y T.root = y
    · exact hmy ▸ tripodCenter_mem_mid x y T.root
    · exfalso; have hyr : y ≠ T.root := fun h ↦ by
        rw [h, tripodCenter_self_right] at hmy; exact hmy rfl
      obtain ⟨β, hβ_range, hβ_inj⟩ := geodesicPath_isRealTree y T.root
      obtain ⟨r, hr⟩ := hβ_range ▸ tripodCenter_mem_right x y T.root
      have hr0 : (0 : unitInterval) < r :=
        lt_of_le_of_ne r.property.1 fun hr_eq ↦ hmy (by rw [← hr, ← hr_eq, β.source])
      have hsm := T.strictMono_injective_path β (hβ_inj hyr) hr0
      dsimp only at hsm; rw [β.source, hr] at hsm; exact (lt_of_lt_of_le hsm hT_m_le_y).false
/-- Exact characterization of `≤` along the unbounded ray `[0, 1)`. -/
theorem toRay_le_toRay_iff (s t : Set.Ico (0 : ℝ) 1) :
    (MergeTreeSpace.toRay s : T) ≤ MergeTreeSpace.toRay t ↔ s ≤ t := by
  constructor
  · rintro (heq | ⟨γ, hγ⟩); · exact le_of_eq (MergeTreeSpace.toRay_injective heq)
    · by_contra hlt; push Not at hlt
      exact lt_asymm (T.strictMono_toRay hlt)
        (by simpa only [γ.source, γ.target] using hγ (zero_lt_one : (0 : unitInterval) < 1))
  · intro hst; rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
    let φ : unitInterval → Set.Ico (0 : ℝ) 1 := fun u ↦
      ⟨(1 - (u : ℝ)) * s.val + (u : ℝ) * t.val,
        add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) s.property.1)
            (mul_nonneg u.property.1 t.property.1),
        by have hlt' : s.val < t.val := hlt; nlinarith [u.property.1, u.property.2, t.property.2]⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)) _
    have hφ_strict : StrictMono φ := fun u v huv ↦ Subtype.coe_lt_coe.mp (by
      have hst' : s.val < t.val := hlt; have huv' : (u : ℝ) < v := huv; dsimp only [φ]; nlinarith)
    exact Or.inr ⟨⟨⟨fun u ↦ MergeTreeSpace.toRay (φ u), T.continuous_toRay.comp hφ_cont⟩,
      by simp [φ], by simp [φ]⟩, fun u v huv ↦ T.strictMono_toRay (hφ_strict huv)⟩
@[simp] theorem toTree_le_toRay (x : T.graph.toUnitMetricGraph.Point) (t : Set.Ico (0 : ℝ) 1) :
    (MergeTreeSpace.toTree x : T) ≤ MergeTreeSpace.toRay t := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  have h1 := (T.toTree_le_toTree_iff x T.root).mpr (Metric.right_mem_metricSegment x T.root)
  rw [MergeTreeSpace.toTree_root] at h1; exact h1.trans
      ((T.toRay_le_toRay_iff _ t).mpr t.property.1)
@[simp] theorem toRay_le_toTree_iff (t : Set.Ico (0 : ℝ) 1) (x : T.graph.toUnitMetricGraph.Point) :
    (MergeTreeSpace.toRay t : T) ≤ MergeTreeSpace.toTree x ↔ t.val = 0 ∧ x = T.root := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  refine ⟨fun h ↦ ?_, fun ⟨ht0, hx⟩ ↦ ?_⟩
  · have ht0 : t.val = 0 := h.elim (fun heq ↦ (MergeTreeSpace.toRay_eq_toTree_iff.mp heq).2)
      fun ⟨γ, hγ⟩ ↦ by simpa [γ.source] using strictMono_path_notMem_openRay T γ hγ 0
    rw [show t = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext ht0, ← MergeTreeSpace.toTree_root,
      T.toTree_le_toTree_iff, Metric.metricSegment_self, Set.mem_singleton_iff] at h
    exact ⟨ht0, h⟩
  · rw [hx, show t = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext ht0, ← MergeTreeSpace.toTree_root]
/-- Global characterization of `≤` via `MergeTreeSpace.projRay` and `MergeTreeSpace.projTree`. -/
theorem le_iff_projRay_and_projTree [Fact T.graph.Connected] (u v : T) :
    u ≤ v ↔ (MergeTreeSpace.projRay u).val ≤ (MergeTreeSpace.projRay v).val ∧
      MergeTreeSpace.projTree v ∈ Metric.metricSegment
        T.graph.toUnitMetricGraph.Point (MergeTreeSpace.projTree u) T.root := by
  rcases MergeTreeSpace.eq_toTree_or_toRay u with ⟨x, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases MergeTreeSpace.eq_toTree_or_toRay v with ⟨y, rfl⟩ | ⟨t, rfl⟩
  · simp [T.toTree_le_toTree_iff]
  · simp [t.property.1]
  · simp only [T.toRay_le_toTree_iff, MergeTreeSpace.projRay_toRay, MergeTreeSpace.projRay_toTree,
      MergeTreeSpace.projTree_toRay, MergeTreeSpace.projTree_toTree, Metric.metricSegment_self,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hs, hy⟩ ↦ ⟨hs.le, hy⟩, fun ⟨hs, hy⟩ ↦ ⟨le_antisymm hs s.property.1, hy⟩⟩
  · simp [T.toRay_le_toRay_iff, Subtype.coe_le_coe]
/-- The ancestors above any fixed point `x : T` form a total order. -/
theorem totalOrder_above {x y z : T} (hxy : x ≤ y) (hxz : x ≤ z) : y ≤ z ∨ z ≤ y := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  rw [T.le_iff_projRay_and_projTree] at hxy hxz
  rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨b, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases MergeTreeSpace.eq_toTree_or_toRay z with ⟨c, rfl⟩ | ⟨t, rfl⟩
  · have hb := hxy.2; have hc := hxz.2; simp only [MergeTreeSpace.projTree_toTree] at hb hc
    have hbc := Metric.IsRealTree.dist_eq_abs_sub_of_mem_metricSegment hb hc
    have := Metric.mem_metricSegment_iff.mp hb; have := Metric.mem_metricSegment_iff.mp hc
    rcases le_total (dist (MergeTreeSpace.projTree x) b) (dist (MergeTreeSpace.projTree x) c) with
      hle | hle
    · left; rw [T.toTree_le_toTree_iff, Metric.mem_metricSegment_iff]
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hbc; linarith
    · right; rw [T.toTree_le_toTree_iff, Metric.mem_metricSegment_iff]
      rw [abs_of_nonneg (sub_nonneg.mpr hle), dist_comm b c] at hbc; linarith
  · exact Or.inl (T.toTree_le_toRay b t)
  · exact Or.inr (T.toTree_le_toRay c s)
  · rw [T.toRay_le_toRay_iff, T.toRay_le_toRay_iff]; exact le_total s t
/-- For every `x : T` and `r ≥ T x`, there is a unique ancestor `y ≥ x` with `T y = r`. -/
theorem existsUnique_ancestor_of_le (x : T) {r : ℝ} (hr : T x ≤ r) : ∃! y : T, x ≤ y ∧ T y = r := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  have huniq : ∀ {y₁ y₂ : T}, x ≤ y₁ → T y₁ = r → x ≤ y₂ → T y₂ = r → y₁ = y₂ := fun h1 hT1 h2 hT2 ↦
    (T.totalOrder_above h1 h2).elim
      (fun h12 ↦ eq_of_le_of_not_lt h12 fun hlt ↦ (T.strictMono_of_le hlt).ne (hT1.trans hT2.symm))
      (fun h21 ↦ (eq_of_le_of_not_lt h21
        fun hlt ↦ (T.strictMono_of_le hlt).ne (hT2.trans hT1.symm)).symm)
  have hray_ex : ∀ {a : Set.Ico (0 : ℝ) 1}, T (MergeTreeSpace.toRay a) ≤ r →
      ∃ s : Set.Ico (0 : ℝ) 1, a ≤ s ∧ T (MergeTreeSpace.toRay s) = r := by
    intro a ha
    obtain ⟨U, hU, hUsub⟩ := Filter.mem_comap.mp (T.tendsto_toRay_atTop (Filter.Ioi_mem_atTop r))
    obtain ⟨c, hc1, hcsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    let b : Set.Ico (0 : ℝ) 1 := ⟨max a.val ((max c 0 + 1) / 2), le_max_of_le_left a.property.1,
      max_lt a.property.2 (by linarith [max_lt hc1 zero_lt_one])⟩
    have hrb : r < T (MergeTreeSpace.toRay b) := hUsub (hcsub ⟨lt_of_lt_of_le
      (by linarith [le_max_left c 0, max_lt hc1 zero_lt_one]) (le_max_right _ _), b.property.2⟩)
    let g : ℝ → ℝ := fun u ↦
      if hu : u ∈ Set.Ico (0 : ℝ) 1 then T (MergeTreeSpace.toRay ⟨u, hu⟩) else 0
    have hg_eq : ∀ {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1),
        g u = T (MergeTreeSpace.toRay ⟨u, hu⟩) := fun {u} hu ↦ by dsimp only [g]; split_ifs; rfl
    have hsub : Set.Icc a.val b.val ⊆ Set.Ico (0 : ℝ) 1 :=
      (Set.Icc_subset_Ico_right b.property.2).trans (Set.Ico_subset_Ico_left a.property.1)
    have hg_cont : ContinuousOn g (Set.Icc a.val b.val) :=
        continuousOn_iff_continuous_domRestrict.mpr
      ((T.continuous.comp (T.continuous_toRay.comp
        (Continuous.subtype_mk continuous_subtypeVal (fun u ↦ hsub u.property)))).congr
        fun u ↦ (hg_eq (hsub u.property)).symm)
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (show a.val ≤ b.val from le_max_left _ _) hg_cont
      ⟨(hg_eq a.property).symm ▸ ha, (hg_eq b.property).symm ▸ hrb.le⟩
    exact ⟨⟨u, a.property.1.trans hu.1, hu.2.trans_lt b.property.2⟩, hu.1,
      (hg_eq ⟨a.property.1.trans hu.1, hu.2.trans_lt b.property.2⟩).symm.trans hgu⟩
  rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · by_cases hroot : r ≤ T (MergeTreeSpace.toTree T.root)
    · obtain ⟨γ, hγ_range, _⟩ := geodesicPath_isRealTree a T.root
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
        (T.continuous.comp (T.continuous_toTree.comp γ.continuous)).continuousOn
        ⟨by change T (MergeTreeSpace.toTree (γ 0)) ≤ r; rw [γ.source]; exact hr,
         by change r ≤ T (MergeTreeSpace.toTree (γ 1)); rw [γ.target]; exact hroot⟩
      have hle := (T.toTree_le_toTree_iff a (γ t)).mpr (hγ_range ▸ Set.mem_range_self t)
      exact ⟨MergeTreeSpace.toTree (γ t), ⟨hle, ht⟩, fun y ⟨hy1, hy2⟩ ↦ huniq hy1 hy2 hle ht⟩
    · obtain ⟨s, -, hs⟩ := hray_ex (by
        rw [← MergeTreeSpace.toTree_root]; exact (not_le.mp hroot).le)
      exact ⟨MergeTreeSpace.toRay s, ⟨T.toTree_le_toRay a s, hs⟩,
        fun y ⟨hy1, hy2⟩ ↦ huniq hy1 hy2 (T.toTree_le_toRay a s) hs⟩
  · obtain ⟨s, has, hs⟩ := hray_ex hr; have hle := (T.toRay_le_toRay_iff a s).mpr has
    exact ⟨MergeTreeSpace.toRay s, ⟨hle, hs⟩, fun y ⟨hy1, hy2⟩ ↦ huniq hy1 hy2 hle hs⟩
/-- Ancestor shift flow `i^t(x)` on `T`: unique ancestor `y ≥ x` at height `T x + t` (`t ≥ 0`). -/
noncomputable def iShift (t : ℝ) (ht : 0 ≤ t) (x : T) : T :=
  (T.existsUnique_ancestor_of_le x (le_add_of_nonneg_right ht)).choose
lemma iShift_def (t : ℝ) (ht : 0 ≤ t) (x : T) :
    T.iShift t ht x = (T.existsUnique_ancestor_of_le x (le_add_of_nonneg_right ht)).choose := rfl
theorem le_iShift (t : ℝ) (ht : 0 ≤ t) (x : T) : x ≤ T.iShift t ht x :=
  (T.existsUnique_ancestor_of_le x (le_add_of_nonneg_right ht)).choose_spec.1.1
@[simp, grind =] theorem toFun_iShift (t : ℝ) (ht : 0 ≤ t) (x : T) :
    T (T.iShift t ht x) = T x + t :=
  (T.existsUnique_ancestor_of_le x (le_add_of_nonneg_right ht)).choose_spec.1.2
theorem iShift_eq_of_le {t : ℝ} (ht : 0 ≤ t) {x y : T} (hxy : x ≤ y) (hT : T y = T x + t) :
    T.iShift t ht x = y :=
  ((T.existsUnique_ancestor_of_le x (le_add_of_nonneg_right ht)).choose_spec.2 y ⟨hxy, hT⟩).symm
@[simp] theorem iShift_zero (x : T) : T.iShift 0 le_rfl x = x :=
  T.iShift_eq_of_le le_rfl le_rfl (by simp)
theorem iShift_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : T) :
    T.iShift (s + t) (add_nonneg hs ht) x = T.iShift t ht (T.iShift s hs x) :=
  T.iShift_eq_of_le (add_nonneg hs ht)
    ((T.le_iShift s hs x).trans (T.le_iShift t ht (T.iShift s hs x)))
    (by rw [toFun_iShift, toFun_iShift, add_assoc])
theorem iShift_mono (t : ℝ) (ht : 0 ≤ t) {x y : T} (hxy : x ≤ y) :
    T.iShift t ht x ≤ T.iShift t ht y := by
  rcases T.totalOrder_above (T.le_iShift t ht x) (hxy.trans (T.le_iShift t ht y)) with h | h
  · exact h
  · refine le_of_eq (eq_of_le_of_not_lt h fun hlt ↦ ?_).symm
    have h1 := T.strictMono_of_le hlt; rw [toFun_iShift, toFun_iShift] at h1
    linarith [T.monotone_toFun hxy]
/-- The ancestor order relation `{(u, v) : T × T | u ≤ v}` is closed in `T × T`. -/
theorem isClosed_le : IsClosed {p : T × T | p.1 ≤ p.2} := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  have heq : {p : T × T | p.1 ≤ p.2} =
      {p : T × T | (MergeTreeSpace.projRay p.1).val ≤ (MergeTreeSpace.projRay p.2).val} ∩
      {p : T × T | dist (MergeTreeSpace.projTree p.1) (MergeTreeSpace.projTree p.2) +
        dist (MergeTreeSpace.projTree p.2) T.root = dist (MergeTreeSpace.projTree p.1) T.root} := by
    ext ⟨u, v⟩; simp [T.le_iff_projRay_and_projTree, Metric.mem_metricSegment_iff]
  rw [heq]
  exact (_root_.isClosed_le (continuous_subtypeVal.comp (T.continuous_projRay.comp continuous_fst))
    (continuous_subtypeVal.comp (T.continuous_projRay.comp continuous_snd))).inter
    (isClosed_eq (((T.continuous_projTree.comp continuous_fst).dist
      (T.continuous_projTree.comp continuous_snd)).add
      ((T.continuous_projTree.comp continuous_snd).dist continuous_const))
      ((T.continuous_projTree.comp continuous_fst).dist continuous_const))
/-- Joint continuity of the shift flow `(t, x) ↦ T.iShift t.1 t.2 x` on `{t : ℝ // 0 ≤ t} × T`. -/
theorem continuous_iShift :
    Continuous (fun p : {t : ℝ // 0 ≤ t} × T ↦ T.iShift p.1.val p.1.property p.2) := by
  let S : {t : ℝ // 0 ≤ t} × T → T := fun p ↦ T.iShift p.1.val p.1.property p.2
  rw [continuous_iff_continuousAt]; intro p₀; let M : ℝ := T p₀.2 + p₀.1.val + 1
  have hcont : Continuous (fun p : {t : ℝ // 0 ≤ t} × T ↦ T p.2 + p.1.val) :=
    (T.continuous.comp continuous_snd).add (continuous_subtypeVal.comp continuous_fst)
  have hK : ∀ᶠ p in 𝓝 p₀, S p ∈ {z : T | T z ≤ M} := by
    filter_upwards [hcont.continuousAt (Iio_mem_nhds (lt_add_one _))] with p hp
    dsimp only [S, Set.mem_ofPred_eq]; rw [T.toFun_iShift]; exact hp.le
  refine (T.isCompact_sublevel M).tendsto_nhds_of_unique_mapClusterPt hK fun z _ hz ↦ ?_
  let G : Filter ({t : ℝ // 0 ≤ t} × T) := 𝓝 p₀ ⊓ Filter.comap S (𝓝 z)
  have hneG : NeBot G := by
    rw [Filter.neBot_inf_comap_iff_map]; rw [mapClusterPt_def, ClusterPt] at hz; rwa [inf_comm]
  have hp2 : Filter.Tendsto (fun p : {t : ℝ // 0 ≤ t} × T ↦ p.2) G (𝓝 p₀.2) :=
    continuous_snd.continuousAt.tendsto.mono_left inf_le_left
  have hS : Filter.Tendsto S G (𝓝 z) := Filter.tendsto_comap.mono_left inf_le_right
  have hle_z : p₀.2 ≤ z := T.isClosed_le.mem_of_tendsto (hp2.prodMk_nhds hS)
    (Filter.Eventually.of_forall fun p ↦ T.le_iShift p.1.val p.1.property p.2)
  have hTz1 : Filter.Tendsto (fun p ↦ T (S p)) G (𝓝 (T z)) :=
    T.continuous.continuousAt.tendsto.comp hS
  have hTz2 : Filter.Tendsto (fun p ↦ T (S p)) G (𝓝 (T p₀.2 + p₀.1.val)) := by
    rw [show (fun p : {t : ℝ // 0 ≤ t} × T ↦ T (S p)) = fun p ↦ T p.2 + p.1.val from
      funext fun p ↦ T.toFun_iShift p.1.val p.1.property p.2]
    exact hcont.continuousAt.tendsto.mono_left inf_le_left
  exact (T.iShift_eq_of_le p₀.1.property hle_z (tendsto_nhds_unique hTz1 hTz2)).symm
/-- Least common ancestor `lca x y` in `T`. -/
noncomputable def lca (x y : T) : T :=
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  MergeTreeSpace.lift
    (fun a ↦ MergeTreeSpace.lift (fun b ↦ MergeTreeSpace.toTree (tripodCenter a b T.root))
      MergeTreeSpace.toRay (by rw [tripodCenter_self_right, MergeTreeSpace.toTree_root]))
    (fun s ↦ MergeTreeSpace.lift (fun _ ↦ MergeTreeSpace.toRay s)
      (fun t ↦ MergeTreeSpace.toRay (max s t))
      (congrArg MergeTreeSpace.toRay (Subtype.ext (max_eq_left s.property.1)).symm))
    (by
      funext y'; rcases MergeTreeSpace.eq_toTree_or_toRay y' with ⟨b, rfl⟩ | ⟨t, rfl⟩
      exacts [by simp [tripodCenter_self_left],
        congrArg MergeTreeSpace.toRay (Subtype.ext (max_eq_right t.property.1)).symm]) x y
@[simp, grind =] lemma lca_toTree_toTree [Fact T.graph.Connected]
    [Metric.IsRealTree T.graph.toUnitMetricGraph.Point] (a b : T.graph.toUnitMetricGraph.Point) :
    T.lca (MergeTreeSpace.toTree a) (MergeTreeSpace.toTree b) =
      MergeTreeSpace.toTree (tripodCenter a b T.root) := rfl
@[simp, grind =] lemma lca_toTree_toRay (a : T.graph.toUnitMetricGraph.Point)
    (t : Set.Ico (0 : ℝ) 1) :
    T.lca (MergeTreeSpace.toTree a) (MergeTreeSpace.toRay t) = MergeTreeSpace.toRay t := rfl
@[simp, grind =] lemma lca_toRay_toTree (s : Set.Ico (0 : ℝ) 1)
    (b : T.graph.toUnitMetricGraph.Point) :
    T.lca (MergeTreeSpace.toRay s) (MergeTreeSpace.toTree b) = MergeTreeSpace.toRay s := rfl
@[simp, grind =] lemma lca_toRay_toRay (s t : Set.Ico (0 : ℝ) 1) :
    T.lca (MergeTreeSpace.toRay s) (MergeTreeSpace.toRay t) = MergeTreeSpace.toRay (max s t) := rfl
theorem lca_comm (x y : T) : T.lca x y = T.lca y x := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨b, rfl⟩ | ⟨t, rfl⟩
  exacts [by simp [tripodCenter_comm_left], rfl, rfl, by simp [max_comm]]
theorem le_lca_left (x y : T) : x ≤ T.lca x y := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨b, rfl⟩ | ⟨t, rfl⟩
  exacts [(T.toTree_le_toTree_iff a _).mpr (tripodCenter_mem_mid a b T.root),
    T.toTree_le_toRay a t, le_rfl, (T.toRay_le_toRay_iff s (max s t)).mpr (le_max_left s t)]
theorem le_lca_right (x y : T) : y ≤ T.lca x y := T.lca_comm x y ▸ T.le_lca_left y x
theorem lca_le {x y z : T} (hx : x ≤ z) (hy : y ≤ z) : T.lca x y ≤ z := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  rcases MergeTreeSpace.eq_toTree_or_toRay z with ⟨c, rfl⟩ | ⟨r, rfl⟩
  · rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨s, rfl⟩
    · rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨b, rfl⟩ | ⟨t, rfl⟩
      · have hxc := (T.toTree_le_toTree_iff a c).mp hx
        have hyc := (T.toTree_le_toTree_iff b c).mp hy
        have hm_xy := Metric.mem_metricSegment_iff.mp (tripodCenter_mem_left a b T.root)
        have h1 := Metric.mem_metricSegment_iff.mp hxc
        have h2 := Metric.mem_metricSegment_iff.mp hyc
        have h3 := Metric.mem_metricSegment_iff.mp (tripodCenter_mem_mid a b T.root)
        have h4 := Metric.mem_metricSegment_iff.mp (tripodCenter_mem_right a b T.root)
        rw [dist_comm b (tripodCenter a b T.root)] at h4
        have hcr_le : dist c T.root ≤ dist (tripodCenter a b T.root) T.root := by
          by_contra hlt; push Not at hlt
          have htri := dist_triangle a c b; rw [dist_comm c b] at htri; linarith
        have hmc := Metric.IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
          (tripodCenter_mem_mid a b T.root) hxc
        rw [abs_of_nonpos (sub_nonpos.mpr (by linarith))] at hmc
        exact (T.toTree_le_toTree_iff (tripodCenter a b T.root) c).mpr
          (Metric.mem_metricSegment_iff.mpr (by linarith))
      · obtain ⟨ht, rfl⟩ := (T.toRay_le_toTree_iff t c).mp hy
        rw [show t = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext ht, ← MergeTreeSpace.toTree_root,
          T.lca_toTree_toTree, tripodCenter_self_right]
    · obtain ⟨hs, rfl⟩ := (T.toRay_le_toTree_iff s c).mp hx
      rw [show s = ⟨0, le_rfl, zero_lt_one⟩ from Subtype.ext hs]
      rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨b, rfl⟩ | ⟨t, rfl⟩
      · rw [← MergeTreeSpace.toTree_root, T.lca_toTree_toTree, tripodCenter_self_left]
      · rw [T.lca_toRay_toRay, show max (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1) t = t from
          Subtype.ext (max_eq_right t.property.1)]; exact hy
  · rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨s, rfl⟩ <;>
      rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨b, rfl⟩ | ⟨t, rfl⟩
    exacts [T.toTree_le_toRay _ r, hy, hx, (T.toRay_le_toRay_iff (max s t) r).mpr
      (max_le ((T.toRay_le_toRay_iff s r).mp hx) ((T.toRay_le_toRay_iff t r).mp hy))]
/-- Semilattice join instance on `T` given by `T.lca`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup T where
  sup := T.lca; le_sup_left := T.le_lca_left; le_sup_right := T.le_lca_right
  sup_le _ _ _ := T.lca_le
/-- Least common ancestor of a nonempty finite subset `S : Finset T`. -/
noncomputable def lcaFinset (S : Finset T) (hS : S.Nonempty) : T := S.sup' hS id
lemma lcaFinset_def (S : Finset T) (hS : S.Nonempty) : T.lcaFinset S hS = S.sup' hS id := rfl
/-- Universal property of `T.lcaFinset S hS` as the least upper bound of `S`. -/
theorem lcaFinset_spec (S : Finset T) (hS : S.Nonempty) :
    (∀ x ∈ S, x ≤ T.lcaFinset S hS) ∧ ∀ z : T, (∀ x ∈ S, x ≤ z) → T.lcaFinset S hS ≤ z :=
  ⟨fun _ hx ↦ Finset.le_sup' id hx, fun _ hz ↦ Finset.sup'_le hS id hz⟩
@[simp] theorem lca_eq_self_of_le {x y : T} (h : x ≤ y) : T.lca x y = y :=
  le_antisymm (T.lca_le h le_rfl) (T.le_lca_right x y)
theorem max_le_toFun_lca (x y : T) : max (T x) (T y) ≤ T (T.lca x y) :=
  max_le (T.monotone_toFun (T.le_lca_left x y)) (T.monotone_toFun (T.le_lca_right x y))
theorem toFun_lca_le_max (x y : T) :
    T (T.lca x y) ≤ max (T (MergeTreeSpace.toTree T.root)) (max (T x) (T y)) := by
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨b, rfl⟩ | ⟨t, rfl⟩
  · exact (T.monotone_toFun (T.lca_le
      ((T.toTree_le_toTree_iff a T.root).mpr (Metric.right_mem_metricSegment a T.root))
      ((T.toTree_le_toTree_iff b T.root).mpr (Metric.right_mem_metricSegment b T.root)))).trans
      (le_max_left _ _)
  exacts [le_max_of_le_right (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
    by simp only [lca_toRay_toRay]; rcases le_total s t with h | h
       · rw [max_eq_right h]; exact le_max_of_le_right (le_max_right _ _)
       · rw [max_eq_left h]; exact le_max_of_le_right (le_max_left _ _)]
end PartialOrderSection
/-! ### 5. Leaves, Branch Points, Critical Values, and Local Ancestor Neighborhoods -/
section LeavesAndBranchPoints
variable {V : Type*} [Fintype V] (T : MergeTree V)
/-- A point `x : T` is a *leaf* of `T` if it is `≤`-minimal in `T`. -/
def IsLeaf (x : T) : Prop := ∀ y : T, y ≤ x → y = x
lemma isLeaf_def (x : T) : T.IsLeaf x = (∀ y : T, y ≤ x → y = x) := rfl
/-- A point `b : T` is a *branch point* if it is `lca l₁ l₂` for distinct leaves `l₁ ≠ l₂`. -/
def IsBranchPoint (b : T) : Prop :=
  ∃ l₁ l₂ : T, T.IsLeaf l₁ ∧ T.IsLeaf l₂ ∧ l₁ ≠ l₂ ∧ b = T.lca l₁ l₂
lemma isBranchPoint_def (b : T) :
    T.IsBranchPoint b = (∃ l₁ l₂ : T, T.IsLeaf l₁ ∧ T.IsLeaf l₂ ∧ l₁ ≠ l₂ ∧ b = T.lca l₁ l₂) :=
  rfl
/-- Finite set of image points of vertices `V` inside `T`. -/
noncomputable def vertexImage (T : MergeTree V) : Finset T := by
  classical exact Finset.univ.image fun v : V ↦ MergeTreeSpace.toTree (.vertex v)
private lemma exists_mem_vertexImage_le (x : T) : ∃ u ∈ T.vertexImage, u ≤ x := by
  classical
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  have htree : ∀ y : T.graph.toUnitMetricGraph.Point,
      ∃ v : V, (MergeTreeSpace.toTree (.vertex v) : T) ≤ MergeTreeSpace.toTree y := fun y ↦ by
    cases y with
    | vertex v => exact ⟨v, le_rfl⟩
    | ray r _ => exact Empty.elim r
    | edge e s =>
      let G := T.graph.toUnitMetricGraph; let u := G.src e; let v := G.tgt e
      let m := tripodCenter (MetricGraph.Point.vertex u) (MetricGraph.Point.vertex v) T.root
      obtain ⟨r, hr, hrm⟩ := (G.mem_closedEdgeSet_iff e).mp
        (MetricGraph.metricSegment_src_tgt_eq_closedEdgeSet G e ▸
          tripodCenter_mem_left (MetricGraph.Point.vertex u) (MetricGraph.Point.vertex v) T.root)
      have hedge_d : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
          dist (G.edgeMap e a) (G.edgeMap e b) = |b - a| :=
        T.graph.dist_toUnitMetricGraph_edgeMap_eq_abs_sub e
      have hs1 : s.val ∈ Set.Icc (0 : ℝ) 1 := ⟨s.property.1.le, s.property.2.le⟩
      have hr1 : r ∈ Set.Icc (0 : ℝ) 1 := by simpa [G] using hr
      have h1e : G.edgeMap e 1 = .vertex v := by simpa [G, v] using G.edgeMap_edgeLen e
      have hmur := Metric.mem_metricSegment_iff.mp
        (tripodCenter_mem_mid (MetricGraph.Point.vertex u) (MetricGraph.Point.vertex v) T.root)
      have hmvr := Metric.mem_metricSegment_iff.mp
        (tripodCenter_mem_right (MetricGraph.Point.vertex u) (MetricGraph.Point.vertex v) T.root)
      have hdym : dist (MetricGraph.Point.edge e s : G.Point) m = |r - s.val| := by
        simpa [G.edgeMap_coe_Ioo, hrm] using hedge_d hs1 hr1
      rcases le_total s.val r with hsr | hrs
      · have hduy : dist (MetricGraph.Point.vertex u : G.Point) (.edge e s) = s.val := by
          simpa [G.edgeMap_zero, G.edgeMap_coe_Ioo, abs_of_pos s.property.1] using
            hedge_d ⟨le_rfl, zero_le_one⟩ hs1
        have hdum : dist (MetricGraph.Point.vertex u : G.Point) m = r := by
          simpa [G.edgeMap_zero, hrm, abs_of_nonneg hr1.1] using hedge_d ⟨le_rfl, zero_le_one⟩ hr1
        rw [abs_of_nonneg (sub_nonneg.mpr hsr)] at hdym
        exact ⟨u, (T.toTree_le_toTree_iff _ _).mpr (Metric.mem_metricSegment_iff.mpr (by
          linarith [dist_triangle (MetricGraph.Point.vertex u : G.Point) (.edge e s) T.root,
            dist_triangle (MetricGraph.Point.edge e s : G.Point) m T.root]))⟩
      · have hdvy : dist (MetricGraph.Point.vertex v : G.Point) (.edge e s) = 1 - s.val := by
          have h := hedge_d ⟨zero_le_one, le_rfl⟩ hs1; simp only [h1e, G.edgeMap_coe_Ioo] at h
          rw [h, abs_of_nonpos (sub_nonpos.mpr hs1.2)]; ring
        have hdvm : dist (MetricGraph.Point.vertex v : G.Point) m = 1 - r := by
          have h := hedge_d ⟨zero_le_one, le_rfl⟩ hr1; simp only [h1e, hrm] at h
          rw [h, abs_of_nonpos (sub_nonpos.mpr hr1.2)]; ring
        rw [abs_of_nonpos (sub_nonpos.mpr hrs)] at hdym
        exact ⟨v, (T.toTree_le_toTree_iff _ _).mpr (Metric.mem_metricSegment_iff.mpr (by
          linarith [dist_triangle (MetricGraph.Point.vertex v : G.Point) (.edge e s) T.root,
            dist_triangle (MetricGraph.Point.edge e s : G.Point) m T.root]))⟩
  rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨y, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨v, hv⟩ := htree y
    exact ⟨MergeTreeSpace.toTree (.vertex v), Finset.mem_image_of_mem _ (Finset.mem_univ v), hv⟩
  · obtain ⟨v, hv⟩ := htree T.root; exact ⟨MergeTreeSpace.toTree (.vertex v),
      Finset.mem_image_of_mem _ (Finset.mem_univ v), hv.trans (T.toTree_le_toRay T.root t)⟩
private lemma exists_leaf_le_aux (x : T) : ∃ l : T, T.IsLeaf l ∧ l ≤ x := by
  classical
  let A : Finset T := T.vertexImage.filter (· ≤ x)
  obtain ⟨l, hlA, hlmin⟩ := A.exists_min_image T (let ⟨u, huV, hux⟩ := T.exists_mem_vertexImage_le x
    ⟨u, Finset.mem_filter.mpr ⟨huV, hux⟩⟩)
  obtain ⟨_, hlx⟩ := Finset.mem_filter.mp hlA
  refine ⟨l, fun y hyl ↦ ?_, hlx⟩; obtain ⟨u, huV, huy⟩ := T.exists_mem_vertexImage_le y
  have hT_eq : T y = T l := le_antisymm (T.monotone_toFun hyl)
    ((hlmin u (Finset.mem_filter.mpr ⟨huV, huy.trans (hyl.trans hlx)⟩)).trans (by
      exact T.monotone_toFun huy))
  exact eq_of_le_of_not_lt hyl fun hlt ↦ (T.strictMono_of_le hlt).ne hT_eq
/-- Finite set of leaves (`≤`-minimal points) of `T`. -/
noncomputable def leaves : Finset T := by classical exact T.vertexImage.filter T.IsLeaf
@[simp, grind =] theorem mem_leaves_iff {x : T} : x ∈ T.leaves ↔ T.IsLeaf x := by
  classical simp only [leaves, Finset.mem_filter, and_iff_right_iff_imp]
  intro hx; obtain ⟨u, huV, hux⟩ := T.exists_mem_vertexImage_le x; rwa [← hx u hux]
/-- Every point `x : T` lies above at least one leaf of `T`. -/
theorem exists_leaf_le (x : T) : ∃ l ∈ T.leaves, l ≤ x :=
  let ⟨l, hl, hlx⟩ := T.exists_leaf_le_aux x; ⟨l, T.mem_leaves_iff.mpr hl, hlx⟩
/-- Every merge tree has at least one leaf. -/
theorem one_le_leaves_card : 1 ≤ T.leaves.card :=
  let ⟨l, hl, _⟩ := T.exists_leaf_le (MergeTreeSpace.toTree T.root)
  Finset.Nonempty.card_pos ⟨l, hl⟩
/-- Finite set of branch points (`lca l₁ l₂` for distinct leaves `l₁ ≠ l₂`) of `T`. -/
noncomputable def branchPoints : Finset T := by
  classical exact T.leaves.offDiag.image fun p ↦ T.lca p.1 p.2
@[simp, grind =] theorem mem_branchPoints_iff {b : T} : b ∈ T.branchPoints ↔ T.IsBranchPoint b := by
  classical
  simp only [branchPoints, Finset.mem_image, Finset.mem_offDiag, mem_leaves_iff, IsBranchPoint]
  exact ⟨fun ⟨⟨l₁, l₂⟩, ⟨h₁, h₂, hne⟩, hb⟩ ↦ ⟨l₁, l₂, h₁, h₂, hne, hb.symm⟩,
    fun ⟨l₁, l₂, h₁, h₂, hne, hb⟩ ↦ ⟨(l₁, l₂), ⟨h₁, h₂, hne⟩, hb.symm⟩⟩
/-- Finite set of critical values `{T x | IsLeaf x ∨ IsBranchPoint x}` of `T`. -/
noncomputable def criticalValues : Finset ℝ := by
  classical exact (T.leaves ∪ T.branchPoints).image T
@[simp, grind =] theorem mem_criticalValues_iff {r : ℝ} :
    r ∈ T.criticalValues ↔ ∃ x : T, (T.IsLeaf x ∨ T.IsBranchPoint x) ∧ T x = r := by
  classical simp only [criticalValues, Finset.mem_image, Finset.mem_union, mem_leaves_iff,
    mem_branchPoints_iff]
/-- Every point `x : T` admits a neighborhood `U ∈ 𝓝 x` where `T x ≤ T y` implies `x ≤ y`. -/
theorem exists_nhds_le_of_toFun_le (x : T) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, T x ≤ T y → x ≤ y := by
  classical
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph T.isTree
  let S : Finset T := T.branchPoints.filter (· ≠ x)
  let r : ℝ := if hS : S.Nonempty then S.inf' hS (fun b ↦ dist x b) else 1
  have hr_pos : 0 < r := if hS : S.Nonempty then by
    simp only [r, hS, ↓reduceDIte, Finset.lt_inf'_iff]
    exact fun b hb ↦ dist_pos.mpr (Finset.mem_filter.mp hb).2.symm
  else by simp [r, hS]
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr_pos, fun y hy hTxy ↦ ?_⟩
  have hcomp : x ≤ y ∨ y ≤ x := by
    by_contra hnot; rw [not_or] at hnot
    obtain ⟨l₁, hl₁, hl₁x⟩ := T.exists_leaf_le x; obtain ⟨l₂, hl₂, hl₂y⟩ := T.exists_leaf_le y
    have hl_ne : l₁ ≠ l₂ := fun h ↦ (T.totalOrder_above hl₁x (h ▸ hl₂y)).elim hnot.1 hnot.2
    have hlca_eq : T.lca x y = T.lca l₁ l₂ := le_antisymm (T.lca_le
      ((T.totalOrder_above hl₁x (T.le_lca_left l₁ l₂)).resolve_right fun h ↦
        (T.totalOrder_above ((T.le_lca_right l₁ l₂).trans h) hl₂y).elim hnot.1 hnot.2)
      ((T.totalOrder_above hl₂y (T.le_lca_right l₁ l₂)).resolve_right fun h ↦
        (T.totalOrder_above hl₁x ((T.le_lca_left l₁ l₂).trans h)).elim hnot.1 hnot.2))
      (T.lca_le (hl₁x.trans (T.le_lca_left x y)) (hl₂y.trans (T.le_lca_right x y)))
    have hbS : T.lca x y ∈ S := Finset.mem_filter.mpr ⟨T.mem_branchPoints_iff.mpr
      ⟨l₁, l₂, T.mem_leaves_iff.mp hl₁, T.mem_leaves_iff.mp hl₂, hl_ne, hlca_eq⟩,
      fun heq ↦ hnot.2 (heq ▸ T.le_lca_right x y)⟩
    have hr_le : r ≤ dist x (T.lca x y) := by
      have hSne : S.Nonempty := ⟨T.lca x y, hbS⟩
      simp only [r, hSne, ↓reduceDIte]; exact Finset.inf'_le (fun b ↦ dist x b) hbS
    have hdist_le : dist x (T.lca x y) ≤ dist x y := by
      rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨a, rfl⟩ | ⟨s, rfl⟩ <;>
        rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨c, rfl⟩ | ⟨t, rfl⟩
      · have hm := Metric.mem_metricSegment_iff.mp (tripodCenter_mem_left a c T.root)
        change dist a (tripodCenter a c T.root) ≤ dist a c
        linarith [dist_nonneg (x := tripodCenter a c T.root) (y := c)]
      · exact absurd (T.toTree_le_toRay a t) hnot.1
      · exact absurd (T.toTree_le_toRay c s) hnot.2
      · exact (le_total s t).elim (fun h ↦ absurd ((T.toRay_le_toRay_iff s t).mpr h) hnot.1)
          (fun h ↦ absurd ((T.toRay_le_toRay_iff t s).mpr h) hnot.2)
    rw [Metric.mem_ball, dist_comm] at hy; linarith
  exact hcomp.elim id fun hyx ↦ (eq_or_lt_of_le hyx).elim (fun heq ↦ heq ▸ le_rfl)
    fun hlt ↦ absurd (T.strictMono_of_le hlt) (not_lt_of_ge hTxy)
end LeavesAndBranchPoints

/-! ### 6. Isomorphisms, Reindexing, `MT`, `ofRootedHeights`, and 3-Leaf Witness -/
section IsomorphismsAndMT
/-- Height-preserving homeomorphism (merge tree isomorphism) between `T₁` and `T₂`. -/
@[ext] structure Iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) where
  /-- Underlying homeomorphism of merge tree carrier spaces. -/
  toHomeomorph : T₁ ≃ₜ T₂
  /-- Height-preservation condition `T₂ (φ x) = T₁ x`. -/
  map_toFun : ∀ x : T₁, T₂ (toHomeomorph x) = T₁ x
namespace Iso
variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
  {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {T₃ : MergeTree V₃}
/-- Identity isomorphism on a merge tree `T`. -/
noncomputable def refl (T : MergeTree V₁) : T.Iso T := ⟨Homeomorph.refl T, fun _ ↦ rfl⟩
@[simp, grind =] lemma refl_apply (T : MergeTree V₁) (x : T) :
    (Iso.refl T).toHomeomorph x = x := rfl
/-- Inverse of a merge tree isomorphism. -/
noncomputable def symm (φ : T₁.Iso T₂) : T₂.Iso T₁ :=
  ⟨φ.toHomeomorph.symm, fun y ↦ by simpa using (φ.map_toFun (φ.toHomeomorph.symm y)).symm⟩
@[simp, grind =] lemma symm_toHomeomorph (φ : T₁.Iso T₂) :
    φ.symm.toHomeomorph = φ.toHomeomorph.symm := rfl
/-- Composition of merge tree isomorphisms. -/
noncomputable def trans (φ : T₁.Iso T₂) (ψ : T₂.Iso T₃) : T₁.Iso T₃ :=
  ⟨φ.toHomeomorph.trans ψ.toHomeomorph,
    fun x ↦ (ψ.map_toFun (φ.toHomeomorph x)).trans (φ.map_toFun x)⟩
@[simp, grind =] lemma trans_toHomeomorph (φ : T₁.Iso T₂) (ψ : T₂.Iso T₃) :
    (φ.trans ψ).toHomeomorph = φ.toHomeomorph.trans ψ.toHomeomorph := rfl
private lemma le_of_iso {A : MergeTree V₁} {B : MergeTree V₂} (ψ : A.Iso B) {u v : A}
    (h : u ≤ v) : ψ.toHomeomorph u ≤ ψ.toHomeomorph v := h.elim (fun heq ↦ heq ▸ le_rfl)
  fun ⟨γ, hγ⟩ ↦ Or.inr ⟨γ.map ψ.toHomeomorph.continuous, fun s t hst ↦ by
    simpa only [Path.map_coe, Function.comp_apply, ψ.map_toFun] using hγ hst⟩
@[simp, grind =] theorem le_iff (φ : T₁.Iso T₂) (x y : T₁) :
    φ.toHomeomorph x ≤ φ.toHomeomorph y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa only [symm_toHomeomorph, Homeomorph.symm_apply_apply] using le_of_iso φ.symm h,
    le_of_iso φ⟩
@[simp, grind =] theorem map_iShift (φ : T₁.Iso T₂) (t : ℝ) (ht : 0 ≤ t) (x : T₁) :
    φ.toHomeomorph (T₁.iShift t ht x) = T₂.iShift t ht (φ.toHomeomorph x) :=
  (T₂.iShift_eq_of_le ht ((φ.le_iff x _).mpr (T₁.le_iShift t ht x))
    (by rw [φ.map_toFun, T₁.toFun_iShift, φ.map_toFun])).symm
@[simp, grind =] theorem map_lca (φ : T₁.Iso T₂) (x y : T₁) :
    φ.toHomeomorph (T₁.lca x y) = T₂.lca (φ.toHomeomorph x) (φ.toHomeomorph y) := by
  refine le_antisymm ?_ (T₂.lca_le ((φ.le_iff _ _).mpr (T₁.le_lca_left x y))
    ((φ.le_iff _ _).mpr (T₁.le_lca_right x y)))
  have h1 : x ≤ φ.toHomeomorph.symm (T₂.lca (φ.toHomeomorph x) (φ.toHomeomorph y)) := by
    rw [← φ.le_iff, Homeomorph.apply_symm_apply]; exact T₂.le_lca_left _ _
  have h2 : y ≤ φ.toHomeomorph.symm (T₂.lca (φ.toHomeomorph x) (φ.toHomeomorph y)) := by
    rw [← φ.le_iff, Homeomorph.apply_symm_apply]; exact T₂.le_lca_right _ _
  have h3 := T₁.lca_le h1 h2; rwa [← φ.le_iff, Homeomorph.apply_symm_apply] at h3
@[simp, grind =] theorem isLeaf_iff (φ : T₁.Iso T₂) (x : T₁) :
    T₂.IsLeaf (φ.toHomeomorph x) ↔ T₁.IsLeaf x :=
  ⟨fun h y hy ↦ φ.toHomeomorph.injective (h (φ.toHomeomorph y) ((φ.le_iff _ _).mpr hy)),
    fun h y hy ↦ ((congrArg φ.toHomeomorph (h _ ((φ.le_iff _ _).mp
      (by simpa using hy)))).symm.trans (φ.toHomeomorph.apply_symm_apply y)).symm⟩
@[simp, grind =] theorem isBranchPoint_iff (φ : T₁.Iso T₂) (b : T₁) :
    T₂.IsBranchPoint (φ.toHomeomorph b) ↔ T₁.IsBranchPoint b := by
  refine ⟨fun ⟨l₁, l₂, h₁, h₂, hne, hb⟩ ↦ ?_, fun ⟨l₁, l₂, h₁, h₂, hne, hb⟩ ↦
    ⟨φ.toHomeomorph l₁, φ.toHomeomorph l₂, (φ.isLeaf_iff l₁).mpr h₁, (φ.isLeaf_iff l₂).mpr h₂,
      fun h ↦ hne (φ.toHomeomorph.injective h), by rw [hb, φ.map_lca]⟩⟩
  refine ⟨φ.toHomeomorph.symm l₁, φ.toHomeomorph.symm l₂, (φ.isLeaf_iff _).mp (by simpa using h₁),
    (φ.isLeaf_iff _).mp (by simpa using h₂), fun h ↦ hne (φ.toHomeomorph.symm.injective h),
    φ.toHomeomorph.injective ?_⟩
  rw [φ.map_lca, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hb]
theorem leaves_card_eq (φ : T₁.Iso T₂) : T₁.leaves.card = T₂.leaves.card :=
  Finset.card_bij (fun l _ ↦ φ.toHomeomorph l)
    (fun l hl ↦ T₂.mem_leaves_iff.mpr ((φ.isLeaf_iff l).mpr (T₁.mem_leaves_iff.mp hl)))
    (fun _ _ _ _ h ↦ φ.toHomeomorph.injective h) (fun l₂ hl₂ ↦ ⟨φ.toHomeomorph.symm l₂,
      T₁.mem_leaves_iff.mpr ((φ.isLeaf_iff _).mp (by simpa using T₂.mem_leaves_iff.mp hl₂)),
      Homeomorph.apply_symm_apply _ _⟩)
end Iso
/-- Combinatorial isomorphism of unit metric graphs induced by `e : V ≃ V'`. -/
def reindexCombIso {V V' : Type*} (e : V ≃ V') (Γ : SimpleGraph V) :
    Γ.toUnitMetricGraph.CombIso (Γ.map e).toUnitMetricGraph where
  vEquiv := e; bEdgeEquiv := (SimpleGraph.Iso.map e Γ).mapEdgeSet; rayEquiv := Equiv.refl Empty
  edgeLen_eq _ := rfl; rayOrigin_eq r := r.elim
  endpoints_eq ep := by
    have h1 := SimpleGraph.toUnitMetricGraph_endpoints (Γ := Γ.map e)
      ((SimpleGraph.Iso.map e Γ).mapEdgeSet ep)
    have h2 := SimpleGraph.toUnitMetricGraph_endpoints (Γ := Γ) ep
    have hmap : ((SimpleGraph.Iso.map e Γ).mapEdgeSet ep).val = Sym2.map e ep.val := rfl
    rw [h1, hmap, ← h2]; rfl
/-- Isometry equivalence of `MergeTreeSpace` induced by `e : V ≃ V'`. -/
noncomputable def reindexSpaceIsometry {V V' : Type*} (e : V ≃ V') (Γ : SimpleGraph V)
    (root : Γ.toUnitMetricGraph.Point) [Fact Γ.Connected] :
    let _ : Fact (Γ.map e).Connected := ⟨(SimpleGraph.Iso.map e Γ).connected_iff.mp Fact.out⟩
    MergeTreeSpace Γ root ≃ᵢ
      MergeTreeSpace (Γ.map e) ((reindexCombIso e Γ).toIsometryEquiv root) := by
  intro _; let isoTree := (reindexCombIso e Γ).toIsometryEquiv
  let f : MergeTreeSpace Γ root → MergeTreeSpace (Γ.map e) (isoTree root) :=
    MergeTreeSpace.lift (fun x ↦ MergeTreeSpace.toTree (isoTree x)) MergeTreeSpace.toRay
      MergeTreeSpace.toTree_root
  let g : MergeTreeSpace (Γ.map e) (isoTree root) → MergeTreeSpace Γ root := MergeTreeSpace.lift
    (fun x ↦ MergeTreeSpace.toTree (isoTree.symm x)) MergeTreeSpace.toRay (by simp)
  refine ⟨⟨f, g,
    fun u ↦ by rcases MergeTreeSpace.eq_toTree_or_toRay u with ⟨x, rfl⟩ | ⟨t, rfl⟩ <;> simp [f, g],
    fun v ↦ by rcases MergeTreeSpace.eq_toTree_or_toRay v with ⟨x, rfl⟩ | ⟨t, rfl⟩ <;> simp [f, g]⟩,
    Isometry.of_dist_eq fun u v ↦ ?_⟩
  rcases MergeTreeSpace.eq_toTree_or_toRay u with ⟨x, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases MergeTreeSpace.eq_toTree_or_toRay v with ⟨y, rfl⟩ | ⟨t, rfl⟩ <;>
    simp [f, isoTree.dist_eq]
/-- Reindex the vertex set of a merge tree along a bijection `e : V ≃ V'`. -/
noncomputable def reindex {V V' : Type*} [Fintype V] [Fintype V']
    (e : V ≃ V') (T : MergeTree V) : MergeTree V' :=
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let gIso : T.graph ≃g T.graph.map e := SimpleGraph.Iso.map e T.graph
  let _ : Fact (T.graph.map e).Connected := ⟨gIso.connected_iff.mp T.isTree.connected⟩
  let isoTree := (reindexCombIso e T.graph).toIsometryEquiv
  let isoSpace := reindexSpaceIsometry e T.graph T.root
  { graph := T.graph.map e, isTree := gIso.isTree_iff.mp T.isTree, root := isoTree T.root
    toFun := T.toFun ∘ isoSpace.symm, continuous_toFun := T.continuous.comp isoSpace.symm.continuous
    strictMono_toRay := fun s t hst ↦ by
      have hsr : ∀ u : Set.Ico (0 : ℝ) 1,
          isoSpace.symm (MergeTreeSpace.toRay u) = MergeTreeSpace.toRay u := fun u ↦
        isoSpace.injective (by simp [isoSpace, reindexSpaceIsometry])
      simpa only [Function.comp_apply, hsr] using T.strictMono_toRay hst
    tendsto_toRay_atTop := by
      have hsr : (fun t : Set.Ico (0 : ℝ) 1 ↦
          (T.toFun ∘ isoSpace.symm) (MergeTreeSpace.toRay t)) =
          fun t ↦ T.toFun (MergeTreeSpace.toRay t) := funext fun t ↦ congrArg T.toFun
        (isoSpace.injective (by simp [isoSpace, reindexSpaceIsometry]))
      rw [hsr]; exact T.tendsto_toRay_atTop
    strictMono_injective_path := fun y γ hγ s t hst ↦ by
      let γ' : Path (isoTree.symm y) T.root :=
        (γ.map isoTree.symm.continuous).cast rfl (isoTree.symm_apply_apply T.root).symm
      have hpt : ∀ u : unitInterval,
          isoSpace.symm (MergeTreeSpace.toTree (γ u)) = MergeTreeSpace.toTree (γ' u) := fun u ↦ by
        apply isoSpace.injective; rw [isoSpace.apply_symm_apply]
        change MergeTreeSpace.toTree (γ u) = MergeTreeSpace.toTree (isoTree (isoTree.symm (γ u)))
        rw [isoTree.apply_symm_apply]
      simpa only [Function.comp_apply, hpt] using
        T.strictMono_injective_path γ' (isoTree.symm.injective.comp hγ) hst }
/-- Canonical isomorphism `T.Iso (T.reindex e)` witnessing invariance under vertex reindexing. -/
noncomputable def isoReindex {V V' : Type*} [Fintype V] [Fintype V']
    (e : V ≃ V') (T : MergeTree V) : T.Iso (T.reindex e) :=
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Fact (T.graph.map e).Connected :=
    ⟨(SimpleGraph.Iso.map e T.graph).connected_iff.mp T.isTree.connected⟩
  let isoSpace := reindexSpaceIsometry e T.graph T.root
  ⟨isoSpace.toHomeomorph, fun x ↦ congrArg T.toFun (isoSpace.symm_apply_apply x)⟩
end IsomorphismsAndMT
section RootedHeightsBuilder
/-- Piecewise linear extension of vertex heights `h : V → ℝ` to `Γ.toUnitMetricGraph.Point`. -/
noncomputable def rootedLinearFun {V : Type*} (Γ : SimpleGraph V) (h : V → ℝ) :
    Γ.toUnitMetricGraph.Point → ℝ := Γ.toUnitMetricGraph.mkFun h
  (fun e t ↦ (1 - t) * h (Γ.toUnitMetricGraph.src e) + t * h (Γ.toUnitMetricGraph.tgt e))
  Empty.elim
lemma rootedLinearFun_edge_lt {V : Type*} (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
    (root : V) (h : V → ℝ) (hh : ∀ {u v}, Γ.Adj u v → Γ.dist v root < Γ.dist u root → h u < h v)
    (e : {p : Sym2 V // p ∈ Γ.edgeSet}) [Fact Γ.Connected]
    {a b : Γ.toUnitMetricGraph.Point} (ha : a ∈ Γ.toUnitMetricGraph.closedEdgeSet e)
    (hb : b ∈ Γ.toUnitMetricGraph.closedEdgeSet e)
    (hdist : dist b (.vertex root) < dist a (.vertex root)) :
    rootedLinearFun Γ h a < rootedLinearFun Γ h b := by
  let G := Γ.toUnitMetricGraph
  obtain ⟨r₁, hr₁, rfl⟩ := (G.mem_closedEdgeSet_iff e).mp ha
  obtain ⟨r₂, hr₂, rfl⟩ := (G.mem_closedEdgeSet_iff e).mp hb
  have he0 : (1 - (0 : ℝ)) * h (G.src e) + 0 * h (G.tgt e) = h (G.src e) := by ring
  have he1 : (1 - G.edgeLen e) * h (G.src e) + G.edgeLen e * h (G.tgt e) = h (G.tgt e) := by
    change (1 - (1 : ℝ)) * h (G.src e) + 1 * h (G.tgt e) = h (G.tgt e); ring
  change G.mkFun h _ Empty.elim (G.edgeMap e r₁) < G.mkFun h _ Empty.elim (G.edgeMap e r₂)
  rw [G.mkFun_edgeMap _ _ _ e he0 he1 hr₁, G.mkFun_edgeMap _ _ _ e he0 he1 hr₂]
  have hdist_edge : ∀ r ∈ Set.Icc (0 : ℝ) 1, dist (G.edgeMap e r) (.vertex root) =
      if Γ.dist root (G.src e) = Γ.dist root (G.tgt e) + 1
      then (Γ.dist root (G.tgt e) : ℝ) + (1 - r) else (Γ.dist root (G.src e) : ℝ) + r := by
    intro r hr; have hadj := Γ.toUnitMetricGraph_adj e
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [G.edgeMap_zero, Γ.dist_toUnitMetricGraph_vertex_vertex]
      split_ifs with hc; · rw [Γ.dist_comm (u := G.src e) (v := root), hc]; push_cast; ring
      · rw [Γ.dist_comm]; simp
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · have h1e : G.edgeMap e 1 = .vertex (G.tgt e) := by simpa [G] using G.edgeMap_edgeLen e
        rw [h1e, Γ.dist_toUnitMetricGraph_vertex_vertex]
        split_ifs with hc; · rw [Γ.dist_comm]; ring
        · rcases hΓ.dist_eq_dist_add_one_of_adj root hadj with h1 | h2
          exacts [absurd h1 hc, by rw [Γ.dist_comm (u := G.tgt e) (v := root), h2]; push_cast; ring]
      · rw [G.edgeMap_of_mem_Ioo e ⟨hr0, hr1⟩, dist_comm,
          Γ.dist_toUnitMetricGraph_vertex_edge root e ⟨r, hr0, hr1⟩]
        rcases hΓ.dist_eq_dist_add_one_of_adj root hadj with h1 | h2 <;> split_ifs with hc
        exacts [by rw [h1]; push_cast; exact min_eq_right (by linarith [hr.1, hr.2]), absurd h1 hc,
          by dsimp only [G] at hc; omega,
          by rw [h2]; push_cast; exact min_eq_left (by linarith [hr.1, hr.2])]
  rw [hdist_edge r₁ (by simpa [G] using hr₁), hdist_edge r₂ (by simpa [G] using hr₂)] at hdist
  split_ifs at hdist with hcase
  · have hh_lt : h (G.src e) < h (G.tgt e) := hh (Γ.toUnitMetricGraph_adj e) (by
      rw [Γ.dist_comm (u := G.tgt e) (v := root), Γ.dist_comm (u := G.src e) (v := root)]; omega)
    nlinarith
  · have h2 : Γ.dist root (G.tgt e) = Γ.dist root (G.src e) + 1 :=
      (hΓ.dist_eq_dist_add_one_of_adj root (Γ.toUnitMetricGraph_adj e)).resolve_left hcase
    have hh_lt : h (G.tgt e) < h (G.src e) := hh (Γ.toUnitMetricGraph_adj e).symm (by
      rw [Γ.dist_comm (u := G.src e) (v := root), Γ.dist_comm (u := G.tgt e) (v := root)]; omega)
    nlinarith
/-- Constructive builder for a `MergeTree V` from a tree `Γ`, root `root`, and vertex heights `h`
strictly increasing along edges directed toward `root`. -/
noncomputable def ofRootedHeights {V : Type*} [Fintype V] (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
    (root : V) (h : V → ℝ) (hh : ∀ {u v}, Γ.Adj u v → Γ.dist v root < Γ.dist u root → h u < h v) :
    MergeTree V := by
  let _ : Fact Γ.Connected := ⟨hΓ.connected⟩
  let _ : Metric.IsRealTree Γ.toUnitMetricGraph.Point := isRealTree_toUnitMetricGraph hΓ
  let G := Γ.toUnitMetricGraph; let fTree : G.Point → ℝ := rootedLinearFun Γ h
  have hfTree_cont : Continuous fTree := by
    classical
    let C : ℝ := 1 + ∑ e : {p : Sym2 V // p ∈ Γ.edgeSet}, |h (G.tgt e) - h (G.src e)|
    have hC_pos : 0 < C :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have he0 : ∀ e, (1 - (0 : ℝ)) * h (G.src e) + 0 * h (G.tgt e) = h (G.src e) := fun _ ↦ by ring
    have he1 : ∀ e, (1 - G.edgeLen e) * h (G.src e) + G.edgeLen e * h (G.tgt e) = h (G.tgt e) :=
      fun _ ↦ by change (1 - (1 : ℝ)) * _ + 1 * _ = _; ring
    have hlip : LipschitzWith 1 (fun x ↦ fTree x / C) :=
      G.lipschitzWith_one_of_edge_ray_lipschitz (fun e s hs t ht ↦ by
        dsimp only [fTree, rootedLinearFun]
        rw [G.mkFun_edgeMap h _ Empty.elim e (he0 e) (he1 e) ht,
          G.mkFun_edgeMap h _ Empty.elim e (he0 e) (he1 e) hs]
        have hdiff : ((1 - t) * h (G.src e) + t * h (G.tgt e)) / C -
            ((1 - s) * h (G.src e) + s * h (G.tgt e)) / C =
            (t - s) * (h (G.tgt e) - h (G.src e)) / C := by ring
        rw [hdiff, abs_div, abs_mul, abs_of_pos hC_pos]
        have hle : |h (G.tgt e) - h (G.src e)| ≤ C := by
          have := Finset.single_le_sum (f := fun e' ↦ |h (G.tgt e') - h (G.src e')|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e); linarith
        exact (div_le_iff₀ hC_pos).mpr (mul_le_mul_of_nonneg_left hle (abs_nonneg _))) (·.elim)
    rw [show fTree = fun x ↦ C * (fTree x / C) from
      funext fun x ↦ (mul_div_cancel₀ _ hC_pos.ne').symm]
    exact continuous_const.mul hlip.continuous
  let fRay : Set.Ico (0 : ℝ) 1 → ℝ := fun t ↦ h root + t.val / (1 - t.val)
  have hfRay_cont : Continuous fRay := continuous_const.add
    (continuous_subtypeVal.div (continuous_const.sub continuous_subtypeVal)
      fun t ↦ sub_ne_zero.mpr t.property.2.ne')
  have hcompat : fTree (.vertex root) = fRay ⟨0, le_rfl, zero_lt_one⟩ := by
    simp [fTree, rootedLinearFun, fRay]
  have hfTree_segWalk : ∀ {x y : G.Point} (w : G.SegWalk x y),
      dist y (.vertex root) + w.length = dist x (.vertex root) →
      fTree x ≤ fTree y ∧ (x ≠ y → fTree x < fTree y) := by
    intro x y w; induction w with
    | nil z => intro _; exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
    | raySeg r => exact Empty.elim r
    | @edgeSeg e a b ha hb z tail ih =>
      intro hlen
      have h1 : dist (G.edgeMap e a) (.vertex root) ≤
          |b - a| + dist (G.edgeMap e b) (.vertex root) := by
        linarith [dist_triangle (G.edgeMap e a) (G.edgeMap e b) (.vertex root),
          G.dist_edgeMap_le e a b]
      have h2 : dist (G.edgeMap e b) (.vertex root) ≤ tail.length + dist z (.vertex root) := by
        linarith [dist_triangle (G.edgeMap e b) z (.vertex root), G.dist_le_segWalk_length tail]
      simp only [MetricGraph.SegWalk.length_edgeSeg] at hlen
      obtain ⟨htail_le, htail_lt⟩ := ih (by linarith)
      have hedge : fTree (G.edgeMap e a) ≤ fTree (G.edgeMap e b) ∧
          (G.edgeMap e a ≠ G.edgeMap e b → fTree (G.edgeMap e a) < fTree (G.edgeMap e b)) := by
        by_cases hab : a = b; · subst hab; exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
        · have hlt_f := rootedLinearFun_edge_lt Γ hΓ root h hh e ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            (by linarith [abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))])
          exact ⟨hlt_f.le, fun _ ↦ hlt_f⟩
      classical exact ⟨hedge.1.trans htail_le, fun hne ↦
        if hmid : G.edgeMap e a = G.edgeMap e b then hmid ▸ htail_lt (fun hz ↦ hne (hmid.trans hz))
        else lt_of_lt_of_le (hedge.2 hmid) htail_le⟩
  refine
    { graph := Γ, isTree := hΓ, root := .vertex root
      toFun := MergeTreeSpace.lift fTree fRay hcompat
      continuous_toFun :=
        (MergeTreeSpace.continuous_iff_comp_toTree_toRay _).mpr ⟨hfTree_cont, hfRay_cont⟩
      strictMono_toRay := fun s t hst ↦ by
        change h root + s.val / (1 - s.val) < h root + t.val / (1 - t.val)
        have hdiv : s.val / (1 - s.val) < t.val / (1 - t.val) := by
          rw [div_lt_div_iff₀ (sub_pos.mpr s.property.2) (sub_pos.mpr t.property.2)]
          have hlt : s.val < t.val := hst; nlinarith
        linarith
      tendsto_toRay_atTop := by
        rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_iff, Filter.mem_comap]
        let c : ℝ := 1 - 1 / (max (M - h root) 0 + 2)
        refine ⟨Set.Ioo c 1, Ioo_mem_nhdsLT (by
          linarith [show 0 < 1 / (max (M - h root) 0 + 2) by positivity]), fun t ⟨hct, ht1⟩ ↦ ?_⟩
        change M ≤ h root + t.val / (1 - t.val); have hpos : 0 < 1 - t.val := sub_pos.mpr ht1
        have hinv : max (M - h root) 0 + 2 < 1 / (1 - t.val) := by
          rw [lt_div_iff₀ hpos]
          have := mul_lt_mul_of_pos_left (by linarith : 1 - t.val < 1 / (max (M - h root) 0 + 2))
            (by positivity : 0 < max (M - h root) 0 + 2)
          rwa [mul_one_div_cancel (by positivity)] at this
        have hsplit : t.val / (1 - t.val) = 1 / (1 - t.val) - 1 := by field_simp; ring
        linarith [le_max_left (M - h root) 0]
      strictMono_injective_path := fun y γ hγ s t hst ↦ by
        let m := tripodCenter (γ s) (γ t) (.vertex root)
        obtain ⟨u, ⟨_, hut⟩, hu⟩ : m ∈ γ '' Set.Icc s t := (γ.range_subpath_of_le s t hst.le) ▸
          isRealTree_metricSegment_subset_range_path (γ.subpath s t)
            (tripodCenter_mem_left (γ s) (γ t) (.vertex root))
        obtain ⟨v, ⟨htv, _⟩, hv⟩ : m ∈ γ '' Set.Icc t 1 :=
            (γ.range_subpath_of_le t 1 t.property.2) ▸
          isRealTree_metricSegment_subset_range_path (γ.subpath t 1)
            (by rw [γ.target]; exact tripodCenter_mem_right (γ s) (γ t) (.vertex root))
        have hmt : m = γ t := by rw [← hu, le_antisymm hut (hγ (hu.trans hv.symm) ▸ htv)]
        have hseg : dist (γ s) (γ t) + dist (γ t) (.vertex root) = dist (γ s) (.vertex root) :=
          Metric.mem_metricSegment_iff.mp (hmt ▸ tripodCenter_mem_mid (γ s) (γ t) (.vertex root))
        obtain ⟨w, hw⟩ := Γ.exists_segWalk_length_eq_dist_toUnitMetricGraph (γ s) (γ t)
        exact (hfTree_segWalk w (by linarith)).2 (fun h ↦ hst.ne (hγ h)) }
@[simp, grind =] theorem ofRootedHeights_toTree_vertex {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hΓ : Γ.IsTree) (root : V) (h : V → ℝ)
    (hh : ∀ {u v}, Γ.Adj u v → Γ.dist v root < Γ.dist u root → h u < h v) (v : V) :
    ofRootedHeights Γ hΓ root h hh (MergeTreeSpace.toTree (.vertex v)) = h v := by
  dsimp only [ofRootedHeights]; rw [MergeTreeSpace.lift_toTree]
  exact Γ.toUnitMetricGraph.mkFun_vertex h _ Empty.elim v
end RootedHeightsBuilder
end MergeTree
section MTQuotient
/-- Equivalence relation of merge tree isomorphism on `Σ n : ℕ, MergeTree (Fin n)`. -/
noncomputable def mtSetoid : Setoid (Σ n : ℕ, MergeTree (Fin n)) where
  r a b := Nonempty (a.2.Iso b.2)
  iseqv := ⟨fun a ↦ ⟨MergeTree.Iso.refl a.2⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩
/-- Space `MT` of isomorphism classes of finite merge trees. -/
def MT : Type := Quotient mtSetoid
lemma mt_def : MT = Quotient mtSetoid := rfl
/-- Canonical quotient map from any merge tree `T : MergeTree V` into `MT`. -/
noncomputable def MergeTree.toMT {V : Type*} [Fintype V] (T : MergeTree V) : MT :=
  Quotient.mk mtSetoid ⟨Fintype.card V, T.reindex (Fintype.equivFin V)⟩
lemma MergeTree.toMT_def {V : Type*} [Fintype V] (T : MergeTree V) :
    T.toMT = Quotient.mk mtSetoid ⟨Fintype.card V, T.reindex (Fintype.equivFin V)⟩ := rfl
@[simp, grind =] theorem toMT_eq_iff_nonempty_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} :
    T₁.toMT = T₂.toMT ↔ Nonempty (T₁.Iso T₂) := by
  change Quotient.mk mtSetoid ⟨Fintype.card V₁, T₁.reindex (Fintype.equivFin V₁)⟩ =
    Quotient.mk mtSetoid ⟨Fintype.card V₂, T₂.reindex (Fintype.equivFin V₂)⟩ ↔ Nonempty (T₁.Iso T₂)
  rw [Quotient.eq]; change Nonempty ((T₁.reindex _).Iso (T₂.reindex _)) ↔ Nonempty (T₁.Iso T₂)
  exact ⟨fun ⟨ψ⟩ ↦ ⟨((MergeTree.isoReindex _ T₁).trans ψ).trans (MergeTree.isoReindex _ T₂).symm⟩,
    fun ⟨φ⟩ ↦ ⟨((MergeTree.isoReindex _ T₁).symm.trans φ).trans (MergeTree.isoReindex _ T₂)⟩⟩
/-- Number of leaves of an isomorphism class in `MT`. -/
noncomputable def MT.numLeaves : MT → ℕ :=
  Quotient.lift (fun a ↦ a.2.leaves.card) fun _ _ ⟨φ⟩ ↦ φ.leaves_card_eq
@[simp, grind =] theorem toMT_numLeaves {V : Type*} [Fintype V] (T : MergeTree V) :
    T.toMT.numLeaves = T.leaves.card := by
  dsimp only [MergeTree.toMT, MT.numLeaves]; rw [Quotient.lift_mk]
  exact (MergeTree.isoReindex _ T).leaves_card_eq.symm
/-- Subspace `MTₙ` of merge trees with at most `n` leaves. -/
def MT.subspace (n : ℕ) : Set MT := {T : MT | T.numLeaves ≤ n}
lemma MT.subspace_def (n : ℕ) : MT.subspace n = {T : MT | T.numLeaves ≤ n} := rfl
@[simp, grind =] theorem MT.mem_subspace_iff {n : ℕ} {T : MT} :
    T ∈ MT.subspace n ↔ T.numLeaves ≤ n := Iff.rfl
end MTQuotient
section Witnesses
/-- Vertex height function on `Fin 4` assigning `3` to center `0` and `0, 1, 2` to `1, 2, 3`. -/
def star4Height (i : Fin 4) : ℝ := if i = 0 then 3 else (i : ℝ) - 1
/-- Nontrivial 3-leaf merge tree on `Fin 4` built from `SimpleGraph.starGraph 0` with root `0`. -/
noncomputable def starThreeLeafTree : MergeTree (Fin 4) :=
  MergeTree.ofRootedHeights (SimpleGraph.starGraph (0 : Fin 4))
    (SimpleGraph.isTree_starGraph 0) 0 star4Height (by
      intro u v hadj _; rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj with ⟨hne, rfl | rfl⟩
      · have h0 : (SimpleGraph.starGraph (0 : Fin 4)).dist 0 0 = 0 := SimpleGraph.dist_self; omega
      · fin_cases u
        exacts [absurd rfl hne, by norm_num [star4Height], by norm_num [star4Height],
          by norm_num [star4Height]])
theorem starThreeLeafTree_isLeaf_iff (i : Fin 4) :
    starThreeLeafTree.IsLeaf (MergeTreeSpace.toTree (.vertex i)) ↔ i ≠ 0 := by
  classical
  let _ : Fact (SimpleGraph.starGraph (0 : Fin 4)).Connected :=
    ⟨(SimpleGraph.isTree_starGraph 0).connected⟩
  let _ : Fact starThreeLeafTree.graph.Connected := ⟨starThreeLeafTree.isTree.connected⟩
  refine ⟨fun hi h0 ↦ ?_, fun hi0 y hy ↦ ?_⟩
  · subst h0
    have hlt : MergeTreeSpace.toTree (.vertex (1 : Fin 4)) ≤
        (MergeTreeSpace.toTree (.vertex (0 : Fin 4)) : starThreeLeafTree) :=
      (starThreeLeafTree.toTree_le_toTree_iff _ _).mpr
        (by change starThreeLeafTree.root ∈ _; exact Metric.right_mem_metricSegment _ _)
    exact absurd (MetricGraph.Point.vertex.inj (MergeTreeSpace.toTree_injective (hi _ hlt)))
      (by decide)
  · rcases MergeTreeSpace.eq_toTree_or_toRay y with ⟨z, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨u, huV, huy⟩ := starThreeLeafTree.exists_mem_vertexImage_le (MergeTreeSpace.toTree z)
      rw [MergeTree.vertexImage, Finset.mem_image] at huV; obtain ⟨j, _, rfl⟩ := huV
      have hj_le := huy.trans hy
      rw [starThreeLeafTree.toTree_le_toTree_iff, Metric.mem_metricSegment_iff] at hj_le
      let P := (SimpleGraph.starGraph (0 : Fin 4)).toUnitMetricGraph.Point
      change dist (.vertex j : P) (.vertex i) + dist (.vertex i : P) (.vertex 0) =
        dist (.vertex j : P) (.vertex 0) at hj_le
      simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex] at hj_le
      have hdi : (SimpleGraph.starGraph (0 : Fin 4)).dist i 0 = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_center_adj hi0.symm).symm
      have hdj : (SimpleGraph.starGraph (0 : Fin 4)).dist j 0 ≤ 1 := if hj0 : j = 0 then
        by subst hj0; simp else (SimpleGraph.dist_eq_one_iff_adj.mpr
          (SimpleGraph.starGraph_center_adj (Ne.symm hj0)).symm).le
      have hji : j = i := ((SimpleGraph.isTree_starGraph 0).connected.dist_eq_zero_iff).mp (by
        have hN : (SimpleGraph.starGraph (0 : Fin 4)).dist j i +
            (SimpleGraph.starGraph (0 : Fin 4)).dist i 0 =
            (SimpleGraph.starGraph (0 : Fin 4)).dist j 0 := by exact_mod_cast hj_le
        omega)
      subst hji; exact le_antisymm hy huy
    · obtain ⟨_, heq⟩ := (starThreeLeafTree.toRay_le_toTree_iff t _).mp hy
      exact absurd (MetricGraph.Point.vertex.inj
        (show MetricGraph.Point.vertex i = MetricGraph.Point.vertex 0 from heq)) hi0
theorem starThreeLeafTree_leaves_card : starThreeLeafTree.leaves.card = 3 := by
  classical
  have hleaves : starThreeLeafTree.leaves =
      ({1, 2, 3} : Finset (Fin 4)).image fun i ↦ MergeTreeSpace.toTree (.vertex i) := by
    ext x; simp only [MergeTree.mem_leaves_iff, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi, hxi⟩ ↦ hxi ▸
      (starThreeLeafTree_isLeaf_iff i).mpr (by rcases hi with rfl | rfl | rfl <;> decide)⟩
    obtain ⟨u, huV, hux⟩ := starThreeLeafTree.exists_mem_vertexImage_le x
    obtain rfl := hx u hux; rw [MergeTree.vertexImage, Finset.mem_image] at huV
    obtain ⟨i, _, rfl⟩ := huV; have hi0 := (starThreeLeafTree_isLeaf_iff i).mp hx
    refine ⟨i, ?_, rfl⟩; fin_cases i <;> simp_all
  rw [hleaves, Finset.card_image_of_injective]; exacts [by decide, fun _ _ hij ↦
    MetricGraph.Point.vertex.inj (MergeTreeSpace.toTree_injective hij)]
theorem nontrivial_starThreeLeafTree : Nontrivial starThreeLeafTree :=
  ⟨⟨MergeTreeSpace.toTree (.vertex 1), MergeTreeSpace.toTree (.vertex 2),
    fun h ↦ by cases MetricGraph.Point.vertex.inj (MergeTreeSpace.toTree_injective h)⟩⟩
/-- Canonical 1-leaf merge tree on `Fin 1`. -/
noncomputable def trivialOneLeafTree : MergeTree (Fin 1) := MergeTree.ofRootedHeights ⊥
  SimpleGraph.IsTree.of_subsingleton 0 (fun _ ↦ 0) fun h ↦ False.elim h
theorem trivialOneLeafTree_leaves_card : trivialOneLeafTree.leaves.card = 1 := by
  classical exact le_antisymm ((Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (Finset.card_fin 1).le)) trivialOneLeafTree.one_le_leaves_card
/-- The space `MT` of merge trees is nontrivial (witnessed by a 1-leaf tree and a 3-leaf tree). -/
instance instNontrivialMT : Nontrivial MT := ⟨⟨trivialOneLeafTree.toMT, starThreeLeafTree.toMT,
  fun h ↦ by
    have hcard := congrArg MT.numLeaves h
    rw [toMT_numLeaves, toMT_numLeaves, trivialOneLeafTree_leaves_card,
      starThreeLeafTree_leaves_card] at hcard; omega⟩⟩
end Witnesses
end AlgebraicTopology
