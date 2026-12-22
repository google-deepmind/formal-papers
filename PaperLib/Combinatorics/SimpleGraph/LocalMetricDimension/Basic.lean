module

public import PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Local Metric Bridges, Adjacency Metric Dimension, and Local Adjacency Metric Dimension

This module extends `PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric` with additional
local resolving set characterizations and develops adjacency resolving sets and local adjacency
resolving sets on canonical `Mathlib` `SimpleGraph` carriers:

1. **Local resolving set bridges**: off-set adjacent-pair characterizations
   (`SimpleGraph.isLocalMetricGenerator_iff_not_mem`,
   `SimpleGraph.Connected.isLocalMetricGenerator_iff_not_mem_dist`), empty-set characterization
   (`SimpleGraph.isLocalMetricGenerator_empty`),
   `SimpleGraph.IsMetricGenerator.isLocalMetricGenerator`,
   `SimpleGraph.localMetricDim_bot`, and `SimpleGraph.localMetricDim_le_metricDim`.
2. **Adjacency resolving sets and adjacency metric dimension** (`SimpleGraph.IsAdjMetricGenerator`,
   `SimpleGraph.adjMetricDim`): vertex subsets distinguishing every pair of distinct vertices
   outside the set by neighborhood indicator, with monotonicity, attainment on `[Finite V]`, and
   graph-isomorphism invariance.
3. **Local adjacency resolving sets and local adjacency metric dimension**
   (`SimpleGraph.IsLocalAdjMetricGenerator`, `SimpleGraph.localAdjMetricDim`): vertex subsets
   distinguishing every pair of adjacent vertices outside the set by neighborhood indicator, with
   full-graph adjacency characterization, subset monotonicity, the fundamental chain of
   inequalities `localMetricDim ≤ localAdjMetricDim` and `localAdjMetricDim ≤ adjMetricDim`,
   edge lower bounds, and graph-isomorphism invariance.

## Main declarations

* `SimpleGraph.isLocalMetricGenerator_iff_not_mem`,
  `SimpleGraph.Connected.isLocalMetricGenerator_iff_not_mem_dist`,
  `SimpleGraph.localMetricDim_le_metricDim`.
* `SimpleGraph.IsAdjMetricGenerator`, `SimpleGraph.adjMetricDim`.
* `SimpleGraph.IsLocalAdjMetricGenerator`, `SimpleGraph.localAdjMetricDim`.
* `SimpleGraph.IsLocalAdjMetricGenerator.isLocalMetricGenerator`,
  `SimpleGraph.localMetricDim_le_localAdjMetricDim`,
  `SimpleGraph.localAdjMetricDim_le_adjMetricDim`.
* `SimpleGraph.Iso.adjMetricDim_eq`, `SimpleGraph.Iso.localAdjMetricDim_eq`.

## References

* Ali Ghalavand, Sandi Klavžar, Xueliang Li, *Intertwining local (adjacency) metric dimension
  with the clique number of a graph*, arXiv:2507.13777 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section LocalMetricDimension

variable {V W : Type*}

/-! ### Local resolving set bridges and dimension comparisons -/

/-- A vertex subset `S : Set V` is a local resolving set of `G` if and only if any two adjacent
vertices outside `S` have distinct extended distances to some `v ∈ S`. -/
theorem isLocalMetricGenerator_iff_not_mem (G : SimpleGraph V) (S : Set V) :
    G.IsLocalMetricGenerator S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → G.Adj x y → ∃ v ∈ S, G.edist v x ≠ G.edist v y := by
  refine ⟨fun h x y _ _ hadj ↦ h hadj, fun h x y hadj ↦ ?_⟩
  by_cases hx : x ∈ S
  · exact ⟨x, hx, by simp [edist_eq_one_iff_adj.mpr hadj]⟩
  · by_cases hy : y ∈ S
    · exact ⟨y, hy, by simp [edist_eq_one_iff_adj.mpr hadj.symm]⟩
    · exact h hx hy hadj

/-- On a connected graph, `IsLocalMetricGenerator` can be checked on adjacent pairs outside `S`
with natural-number `G.dist`. -/
theorem Connected.isLocalMetricGenerator_iff_not_mem_dist {G : SimpleGraph V}
    (hconn : G.Connected) (S : Set V) :
    G.IsLocalMetricGenerator S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → G.Adj x y → ∃ v ∈ S, G.dist v x ≠ G.dist v y := by
  rw [isLocalMetricGenerator_iff_not_mem]
  refine forall₅_congr fun x y _ _ _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← (hconn v x).coe_dist_eq_edist, ← (hconn v y).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

/-- `∅` is a local resolving set of `G` if and only if `G = ⊥`. -/
@[simp] theorem isLocalMetricGenerator_empty (G : SimpleGraph V) :
    G.IsLocalMetricGenerator (∅ : Set V) ↔ G = ⊥ := by
  simp only [isLocalMetricGenerator_def, Set.mem_empty_iff_false, false_and, exists_false,
    imp_false, SimpleGraph.ext_iff, funext_iff, bot_adj, eq_iff_iff, iff_false]

/-- Every metric generator of `G` is in particular a local resolving set of `G`. -/
theorem IsMetricGenerator.isLocalMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMetricGenerator S) : G.IsLocalMetricGenerator S := fun _ _ hadj ↦
  hS hadj.ne

/-- The edgeless graph `⊥` has local metric dimension `0`. -/
@[simp] theorem localMetricDim_bot (V : Type*) :
    (⊥ : SimpleGraph V).localMetricDim = 0 :=
  Nat.eq_zero_of_le_zero
    (localMetricDim_le_of_isLocalMetricGenerator (S := (∅ : Finset V))
      (by simp))

/-- On any finite graph, `G.localMetricDim ≤ G.metricDim`. -/
theorem localMetricDim_le_metricDim [Finite V] (G : SimpleGraph V) :
    G.localMetricDim ≤ G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  exact (localMetricDim_le_of_isLocalMetricGenerator hS.isLocalMetricGenerator).trans_eq hcard

/-! ### Adjacency resolving sets and adjacency metric dimension -/

/-- A vertex subset `S : Set V` is an *adjacency resolving set* (or *adjacency metric generator*)
of `G` if for any two distinct vertices outside `S`, some `v ∈ S` is adjacent to exactly one of
them. -/
def IsAdjMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → x ≠ y → ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y)

/-- Definitional expansion of `SimpleGraph.IsAdjMetricGenerator`. -/
theorem isAdjMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsAdjMetricGenerator S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → x ≠ y → ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) :=
  Iff.rfl

/-- Contrapositive characterization of `SimpleGraph.IsAdjMetricGenerator`: vertices outside `S`
having identical neighborhoods in `S` must coincide. -/
theorem isAdjMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsAdjMetricGenerator S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → (∀ v ∈ S, (G.Adj v x ↔ G.Adj v y)) → x = y := by
  refine ⟨fun h x y hx hy hadj ↦ by_contra fun hne ↦ ?_, fun h x y hx hy hne ↦ ?_⟩
  · obtain ⟨v, hv, hdiff⟩ := h hx hy hne
    have hsame := hadj v hv
    tauto
  · by_contra hnot
    push Not at hnot
    have hadj : ∀ v ∈ S, (G.Adj v x ↔ G.Adj v y) := fun v hv ↦ by
      have hnv := hnot v hv
      tauto
    exact hne (h hx hy hadj)

/-- Any superset of an adjacency resolving set is an adjacency resolving set. -/
theorem IsAdjMetricGenerator.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsAdjMetricGenerator S) : G.IsAdjMetricGenerator T := fun _ _ hx hy hne ↦
  let ⟨v, hv, hdiff⟩ := hS (fun h ↦ hx (hST h)) (fun h ↦ hy (hST h)) hne
  ⟨v, hST hv, hdiff⟩

/-- The full vertex set `Set.univ` is always an adjacency resolving set of `G`. -/
@[simp] theorem isAdjMetricGenerator_univ (G : SimpleGraph V) :
    G.IsAdjMetricGenerator (Set.univ : Set V) := fun _ _ hx _ _ ↦ (hx (Set.mem_univ _)).elim

/-- `∅` is an adjacency resolving set of `G` if and only if `V` is a `Subsingleton`. -/
@[simp] theorem isAdjMetricGenerator_empty (G : SimpleGraph V) :
    G.IsAdjMetricGenerator (∅ : Set V) ↔ Subsingleton V := by
  simp only [isAdjMetricGenerator_def, Set.mem_empty_iff_false, not_false_eq_true,
    false_and, exists_false, imp_false, forall_const, ne_eq, not_not, subsingleton_iff]

/-- Graph isomorphisms preserve adjacency resolving sets. -/
theorem Iso.isAdjMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsAdjMetricGenerator (f '' S) ↔ G.IsAdjMetricGenerator S := by
  refine ⟨fun h x y hx hy hne ↦ ?_, fun h x y hx hy hne ↦ ?_⟩
  · have hfx : f x ∉ f '' S := fun ⟨a, ha, hea⟩ ↦ hx (f.injective hea ▸ ha)
    have hfy : f y ∉ f '' S := fun ⟨a, ha, hea⟩ ↦ hy (f.injective hea ▸ ha)
    obtain ⟨w, ⟨v, hv, rfl⟩, hdiff⟩ := h hfx hfy (f.injective.ne hne)
    exact ⟨v, hv, by simpa [f.map_adj_iff] using hdiff⟩
  · have hsx : f.symm x ∉ S := fun ha ↦ hx ⟨f.symm x, ha, f.apply_symm_apply x⟩
    have hsy : f.symm y ∉ S := fun ha ↦ hy ⟨f.symm y, ha, f.apply_symm_apply y⟩
    obtain ⟨v, hv, hdiff⟩ := h hsx hsy (f.symm.injective.ne hne)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, f.map_adj_iff, f.map_adj_iff]
    exact hdiff

/-- The *adjacency metric dimension* `G.adjMetricDim` of a simple graph `G`, defined as the
infimum of cardinalities of finite adjacency resolving sets of `G`. -/
noncomputable def adjMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsAdjMetricGenerator (S : Set V)}

/-- Definitional expansion of `SimpleGraph.adjMetricDim`. -/
theorem adjMetricDim_def (G : SimpleGraph V) :
    G.adjMetricDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsAdjMetricGenerator (S : Set V)} :=
  rfl

/-- Every finite graph admits a finite adjacency resolving set of cardinality `G.adjMetricDim`. -/
theorem exists_finset_card_eq_adjMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.adjMetricDim ∧ G.IsAdjMetricGenerator (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show G.adjMetricDim ∈
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsAdjMetricGenerator (S : Set V)} from
    Nat.sInf_mem ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simp⟩

/-- Any finite adjacency resolving set `S` yields `G.adjMetricDim ≤ S.card`. -/
theorem adjMetricDim_le_of_isAdjMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsAdjMetricGenerator (S : Set V)) : G.adjMetricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- The adjacency metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem adjMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.adjMetricDim ≤ Fintype.card V :=
  (adjMetricDim_le_of_isAdjMetricGenerator (S := Finset.univ)
    (by simp)).trans_eq Finset.card_univ

/-- Graph isomorphisms preserve adjacency metric dimension. -/
theorem Iso.adjMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.adjMetricDim = H.adjMetricDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isAdjMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isAdjMetricGenerator_iff.mpr hT⟩

/-! ### Local adjacency resolving sets and local adjacency metric dimension -/

/-- A vertex subset `S : Set V` is a *local adjacency resolving set* (or *local adjacency metric
generator*) of `G` if for any two adjacent vertices outside `S`, some `v ∈ S` is adjacent to
exactly one of them. -/
def IsLocalAdjMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → G.Adj x y → ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y)

/-- Definitional expansion of `SimpleGraph.IsLocalAdjMetricGenerator`. -/
theorem isLocalAdjMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsLocalAdjMetricGenerator S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → G.Adj x y → ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) :=
  Iff.rfl

/-- Contrapositive characterization of `SimpleGraph.IsLocalAdjMetricGenerator`: adjacent vertices
outside `S` cannot have identical neighborhoods in `S`. -/
theorem isLocalAdjMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsLocalAdjMetricGenerator S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → G.Adj x y → (∀ v ∈ S, (G.Adj v x ↔ G.Adj v y)) → False := by
  refine ⟨fun h x y hx hy hadj hsame ↦ ?_, fun h x y hx hy hadj ↦ ?_⟩
  · obtain ⟨v, hv, hdiff⟩ := h hx hy hadj
    have h0 := hsame v hv
    tauto
  · by_contra hnot
    push Not at hnot
    exact h hx hy hadj fun v hv ↦ by have hnv := hnot v hv; tauto

/-- Equivalence between `IsLocalAdjMetricGenerator` and neighborhood-separating all adjacent
pairs of vertices in `G`. -/
theorem isLocalAdjMetricGenerator_iff_adj (G : SimpleGraph V) (S : Set V) :
    G.IsLocalAdjMetricGenerator S ↔
      ∀ ⦃x y : V⦄, G.Adj x y → ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
  refine ⟨fun h x y hadj ↦ ?_, fun h x y _ _ hadj ↦ h hadj⟩
  by_cases hx : x ∈ S
  · exact ⟨x, hx, by simp [hadj]⟩
  · by_cases hy : y ∈ S
    · exact ⟨y, hy, by simp [hadj.symm]⟩
    · exact h hx hy hadj

/-- Any superset of a local adjacency resolving set is a local adjacency resolving set. -/
theorem IsLocalAdjMetricGenerator.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsLocalAdjMetricGenerator S) : G.IsLocalAdjMetricGenerator T := fun _ _ hx hy hadj ↦
  let ⟨v, hv, hdiff⟩ := hS (fun h ↦ hx (hST h)) (fun h ↦ hy (hST h)) hadj
  ⟨v, hST hv, hdiff⟩

/-- The full vertex set `Set.univ` is always a local adjacency resolving set of `G`. -/
@[simp] theorem isLocalAdjMetricGenerator_univ (G : SimpleGraph V) :
    G.IsLocalAdjMetricGenerator (Set.univ : Set V) :=
  fun _ _ hx _ _ ↦ (hx (Set.mem_univ _)).elim

/-- `∅` is a local adjacency resolving set of `G` if and only if `G = ⊥`. -/
@[simp] theorem isLocalAdjMetricGenerator_empty (G : SimpleGraph V) :
    G.IsLocalAdjMetricGenerator (∅ : Set V) ↔ G = ⊥ := by
  simp only [isLocalAdjMetricGenerator_def, Set.mem_empty_iff_false, not_false_eq_true,
    false_and, exists_false, imp_false, forall_const, SimpleGraph.ext_iff, funext_iff, bot_adj,
    eq_iff_iff, iff_false]

/-- Every adjacency resolving set is a local adjacency resolving set. -/
theorem IsAdjMetricGenerator.isLocalAdjMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsAdjMetricGenerator S) : G.IsLocalAdjMetricGenerator S := fun _ _ hx hy hadj ↦
  hS hx hy hadj.ne

/-- Every local adjacency resolving set is a local resolving set: if `v ∈ S` is adjacent to
exactly one of `x, y ∉ S`, then one of `G.edist v x, G.edist v y` equals `1` and the other is
not `1`. -/
theorem IsLocalAdjMetricGenerator.isLocalMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsLocalAdjMetricGenerator S) : G.IsLocalMetricGenerator S := by
  rw [isLocalMetricGenerator_iff_not_mem]
  intro x y hx hy hadj
  obtain ⟨v, hv, hdiff⟩ := hS hx hy hadj
  refine ⟨v, hv, fun hEq ↦ ?_⟩
  by_cases hvx : G.Adj v x
  · have hvy : ¬ G.Adj v y := hdiff.mp hvx
    have h1 : G.edist v x = 1 := edist_eq_one_iff_adj.mpr hvx
    exact hvy (edist_eq_one_iff_adj.mp (hEq.symm.trans h1))
  · have hvy : G.Adj v y := by tauto
    have h1 : G.edist v y = 1 := edist_eq_one_iff_adj.mpr hvy
    exact hvx (edist_eq_one_iff_adj.mp (hEq.trans h1))

/-- Graph isomorphisms preserve local adjacency resolving sets. -/
theorem Iso.isLocalAdjMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsLocalAdjMetricGenerator (f '' S) ↔ G.IsLocalAdjMetricGenerator S := by
  rw [isLocalAdjMetricGenerator_iff_adj, isLocalAdjMetricGenerator_iff_adj]
  refine ⟨fun h x y hadj ↦ ?_, fun h x y hadj ↦ ?_⟩
  · obtain ⟨w, ⟨v, hv, rfl⟩, hdiff⟩ := h ((f.map_adj_iff).mpr hadj)
    exact ⟨v, hv, by simpa [f.map_adj_iff] using hdiff⟩
  · obtain ⟨v, hv, hdiff⟩ := h ((f.symm.map_adj_iff).mpr hadj)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, f.map_adj_iff, f.map_adj_iff]
    exact hdiff

/-- The *local adjacency metric dimension* `G.localAdjMetricDim` of a simple graph `G`, defined as
the infimum of cardinalities of finite local adjacency resolving sets of `G`. -/
noncomputable def localAdjMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsLocalAdjMetricGenerator (S : Set V)}

/-- Definitional expansion of `SimpleGraph.localAdjMetricDim`. -/
theorem localAdjMetricDim_def (G : SimpleGraph V) :
    G.localAdjMetricDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsLocalAdjMetricGenerator (S : Set V)} :=
  rfl

/-- Every finite graph admits a finite local adjacency resolving set of cardinality
`G.localAdjMetricDim`. -/
theorem exists_finset_card_eq_localAdjMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.localAdjMetricDim ∧ G.IsLocalAdjMetricGenerator (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show G.localAdjMetricDim ∈
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsLocalAdjMetricGenerator (S : Set V)} from
    Nat.sInf_mem ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simp⟩

/-- Any finite local adjacency resolving set `S` yields `G.localAdjMetricDim ≤ S.card`. -/
theorem localAdjMetricDim_le_of_isLocalAdjMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsLocalAdjMetricGenerator (S : Set V)) : G.localAdjMetricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- The edgeless graph `⊥` has local adjacency metric dimension `0`. -/
@[simp] theorem localAdjMetricDim_bot (V : Type*) :
    (⊥ : SimpleGraph V).localAdjMetricDim = 0 :=
  Nat.eq_zero_of_le_zero
    (localAdjMetricDim_le_of_isLocalAdjMetricGenerator (S := (∅ : Finset V))
      (by simp))

/-- The local adjacency metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem localAdjMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.localAdjMetricDim ≤ Fintype.card V :=
  (localAdjMetricDim_le_of_isLocalAdjMetricGenerator (S := Finset.univ)
    (by simp)).trans_eq Finset.card_univ

/-- On any finite graph, `G.localAdjMetricDim ≤ G.adjMetricDim`. -/
theorem localAdjMetricDim_le_adjMetricDim [Finite V] (G : SimpleGraph V) :
    G.localAdjMetricDim ≤ G.adjMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_adjMetricDim
  exact (localAdjMetricDim_le_of_isLocalAdjMetricGenerator
    hS.isLocalAdjMetricGenerator).trans_eq hcard

/-- Fundamental inequality comparing local metric dimension and local adjacency metric dimension
on finite graphs: `G.localMetricDim ≤ G.localAdjMetricDim`. -/
theorem localMetricDim_le_localAdjMetricDim [Finite V] (G : SimpleGraph V) :
    G.localMetricDim ≤ G.localAdjMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_localAdjMetricDim
  exact (localMetricDim_le_of_isLocalMetricGenerator
    hS.isLocalMetricGenerator).trans_eq hcard

/-- Every finite simple graph possessing at least one edge has `1 ≤ G.localAdjMetricDim`. -/
theorem one_le_localAdjMetricDim_of_exists_adj [Finite V] {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) : 1 ≤ G.localAdjMetricDim :=
  (one_le_localMetricDim_of_exists_adj hadj).trans G.localMetricDim_le_localAdjMetricDim

/-- Graph isomorphisms preserve local adjacency metric dimension. -/
theorem Iso.localAdjMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.localAdjMetricDim = H.localAdjMetricDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isLocalAdjMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isLocalAdjMetricGenerator_iff.mpr hT⟩

end LocalMetricDimension

end SimpleGraph
