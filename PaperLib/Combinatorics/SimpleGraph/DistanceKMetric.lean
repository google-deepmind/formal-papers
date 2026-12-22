module

public import PaperLib.Combinatorics.SimpleGraph.AdjacencyDimension
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

/-!
# Distance-$k$ Resolving Sets and Distance-$k$ Dimension of Simple Graphs

This module extends `PaperLib.Combinatorics.SimpleGraph.MetricDimension`,
`PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric`, and
`PaperLib.Combinatorics.SimpleGraph.AdjacencyDimension` with truncated vertex distances
$d_k(x, y) = \min\{d(x, y), k + 1\}$, distance-$k$ resolving sets, distance-$k$ bases, and the
distance-$k$ dimension $\dim_k(G)$ (also known as the $k$-metric dimension) on canonical
`Mathlib` `SimpleGraph` carriers:

1. **Truncated distances `SimpleGraph.edistK` and `SimpleGraph.distK`**:
   - Extended truncated distance `G.edistK k x y = min (G.edist x y) (k + 1 : ℕ∞)` and
     natural-number truncated distance `G.distK k x y = (G.edistK k x y).toNat` (which equals
     `min (G.dist x y) (k + 1)` on connected graphs and `k + 1` on unreachable pairs).
   - Reflexivity, symmetry, upper bound `≤ k + 1`, zero-distance characterization, triangle
     inequality, monotonicity in `k`, and graph-isomorphism invariance.
2. **Distance-$k$ resolving sets, bases, and dimension**:
   - `SimpleGraph.IsDistKResolvingSet`, `SimpleGraph.distKDim`, and `SimpleGraph.IsDistKBasis`,
     with `distK` and connected `dist` characterizations, superset monotonicity, `Set.univ`
     generators, finite basis attainment, and isomorphism invariance.
3. **Foundational bounds, diameter stabilization, twin lemma, and $k = 1$ adjacency bridge**:
   - Monotonicity `G.metricDim ≤ G.distKDim k` and `G.distKDim k ≤ G.distKDim k'` for
     `k' ≤ k`, diameter stabilization `G.distKDim k = G.metricDim` whenever `G.ediam ≤ k + 1`
     (in particular when `G` is finite and connected with `G.diam ≤ k + 1`, such as
     `G.diam ∈ {1, 2}` for `k ≥ 1`), twin-pair intersection
     `IsTwin.exists_mem_of_isDistKResolvingSet`, general bounds
     `1 ≤ G.distKDim k ≤ Fintype.card V - 1` on finite connected nontrivial graphs, and exact
     `k = 1` equivalence with `SimpleGraph.IsAdjacencyResolvingSet`, `SimpleGraph.adjacencyDim`,
     and `SimpleGraph.IsAdjacencyBasis`.
4. **Non-vacuity and separation witnesses**:
   - Exact evaluations on `pathGraph 4` (`distKDim (pathGraph 4) 1 = 2` vs
     `distKDim (pathGraph 4) 2 = 1`) and `⊤ : SimpleGraph (Fin 4)`.

## Main declarations

* `SimpleGraph.edistK`, `SimpleGraph.distK`, `SimpleGraph.Connected.distK_eq_min`.
* `SimpleGraph.IsDistKResolvingSet`, `SimpleGraph.distKDim`, `SimpleGraph.IsDistKBasis`.
* `SimpleGraph.isDistKResolvingSet_iff_distK`,
  `SimpleGraph.Connected.isDistKResolvingSet_iff_dist`.
* `SimpleGraph.metricDim_le_distKDim`, `SimpleGraph.distKDim_anti`,
  `SimpleGraph.distKDim_le_distKDim_one`, `SimpleGraph.distKDim_eq_metricDim_of_ediam_le`,
  `SimpleGraph.Connected.distKDim_eq_metricDim_of_diam_le`.
* `SimpleGraph.IsTwin.exists_mem_of_isDistKResolvingSet`,
  `SimpleGraph.one_le_distKDim_of_nontrivial`,
  `SimpleGraph.distKDim_le_card_sub_one_of_connected`.
* `SimpleGraph.edistK_one_eq_coe_adjCode`, `SimpleGraph.distK_one_eq_adjCode`,
  `SimpleGraph.isDistKResolvingSet_one_iff_isAdjacencyResolvingSet`,
  `SimpleGraph.distKDim_one_eq_adjacencyDim`, `SimpleGraph.isDistKBasis_one_iff_isAdjacencyBasis`.

## References

* Jesse Geneson, Eunjeong Yi, *The distance-k dimension of graphs*, arXiv:2106.08303 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Truncated Distances `edistK` and `distK` -/

section TruncatedDistances

variable {V W : Type*}

/-- The extended truncated shortest-path distance `min (G.edist x y) (k + 1)` in `ℕ∞`. -/
@[expose] noncomputable def edistK (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ∞ :=
  min (G.edist x y) ((k + 1 : ℕ) : ℕ∞)

/-- Definitional expansion of `SimpleGraph.edistK`. -/
theorem edistK_def (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.edistK k x y = min (G.edist x y) ((k + 1 : ℕ) : ℕ∞) := rfl

@[simp, grind =] theorem edistK_self (G : SimpleGraph V) (k : ℕ) (x : V) :
    G.edistK k x x = 0 := by
  simp [edistK_def]

theorem edistK_comm (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.edistK k x y = G.edistK k y x := by
  simp only [edistK_def, edist_comm]

theorem edistK_le_add_one (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.edistK k x y ≤ ((k + 1 : ℕ) : ℕ∞) :=
  min_le_right _ _

theorem edistK_le_edist (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.edistK k x y ≤ G.edist x y :=
  min_le_left _ _

@[simp] theorem edistK_eq_zero_iff (G : SimpleGraph V) (k : ℕ) {x y : V} :
    G.edistK k x y = 0 ↔ x = y := by
  simp [edistK_def, edist_eq_zero_iff]

theorem edistK_triangle (G : SimpleGraph V) (k : ℕ) (x y z : V) :
    G.edistK k x z ≤ G.edistK k x y + G.edistK k y z := by
  simp only [edistK_def]
  rcases le_total (G.edist x y) ((k + 1 : ℕ) : ℕ∞) with hxy | hxy
  · rcases le_total (G.edist y z) ((k + 1 : ℕ) : ℕ∞) with hyz | hyz
    · rw [min_eq_left hxy, min_eq_left hyz]
      exact (min_le_left _ _).trans G.edist_triangle
    · rw [min_eq_right hyz]
      exact (min_le_right _ _).trans le_add_self
  · rw [min_eq_right hxy]
    exact (min_le_right _ _).trans le_self_add

theorem edistK_mono_k (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x y : V) :
    G.edistK k₁ x y ≤ G.edistK k₂ x y :=
  min_le_min le_rfl (Nat.cast_le.mpr (Nat.add_le_add_right hk 1))

theorem edistK_eq_edist_of_edist_le {G : SimpleGraph V} {k : ℕ} {x y : V}
    (h : G.edist x y ≤ ((k + 1 : ℕ) : ℕ∞)) : G.edistK k x y = G.edist x y :=
  min_eq_left h

@[simp] theorem Iso.edistK_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (x y : V) : H.edistK k (f x) (f y) = G.edistK k x y := by
  simp [edistK_def, f.edist_eq]

/-- The natural-number truncated shortest-path distance `d_k(x, y) = min {d(x, y), k + 1}`
(defined via `(G.edistK k x y).toNat` so unreachable pairs receive `k + 1`). -/
@[expose] noncomputable def distK (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ :=
  (G.edistK k x y).toNat

/-- Definitional expansion of `SimpleGraph.distK`. -/
theorem distK_def (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.distK k x y = (G.edistK k x y).toNat := rfl

theorem coe_distK_eq_edistK (G : SimpleGraph V) (k : ℕ) (x y : V) :
    (G.distK k x y : ℕ∞) = G.edistK k x y := by
  rw [distK_def, ENat.natCast_toNat]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.edistK_le_add_one k x y)

theorem distK_eq_min_of_reachable {G : SimpleGraph V} {x y : V} (h : G.Reachable x y) (k : ℕ) :
    G.distK k x y = min (G.dist x y) (k + 1) := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_distK_eq_edistK, edistK_def, ← h.coe_dist_eq_edist]
  rcases le_total (G.dist x y) (k + 1) with hle | hle
  · rw [min_eq_left hle, min_eq_left (Nat.cast_le.mpr hle)]
  · rw [min_eq_right hle, min_eq_right (Nat.cast_le.mpr hle)]

theorem distK_eq_add_one_of_not_reachable {G : SimpleGraph V} {x y : V} (h : ¬ G.Reachable x y)
    (k : ℕ) : G.distK k x y = k + 1 := by
  rw [distK_def, edistK_def, edist_eq_top_of_not_reachable h, min_top_left, ENat.toNat_natCast]

/-- On a connected graph, `G.distK k x y` equals `min (G.dist x y) (k + 1)`. -/
theorem Connected.distK_eq_min {G : SimpleGraph V} (hconn : G.Connected) (k : ℕ) (x y : V) :
    G.distK k x y = min (G.dist x y) (k + 1) :=
  distK_eq_min_of_reachable (hconn x y) k

@[simp, grind =] theorem distK_self (G : SimpleGraph V) (k : ℕ) (x : V) :
    G.distK k x x = 0 := by
  simp [distK_def]

theorem distK_comm (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.distK k x y = G.distK k y x := by
  simp only [distK_def, edistK_comm]

theorem distK_le_add_one (G : SimpleGraph V) (k : ℕ) (x y : V) :
    G.distK k x y ≤ k + 1 := by
  rw [← Nat.cast_le (α := ℕ∞), coe_distK_eq_edistK]
  exact G.edistK_le_add_one k x y

@[simp] theorem distK_eq_zero_iff (G : SimpleGraph V) (k : ℕ) {x y : V} :
    G.distK k x y = 0 ↔ x = y := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_zero, coe_distK_eq_edistK, edistK_eq_zero_iff]

theorem distK_triangle (G : SimpleGraph V) (k : ℕ) (x y z : V) :
    G.distK k x z ≤ G.distK k x y + G.distK k y z := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, coe_distK_eq_edistK,
    coe_distK_eq_edistK, coe_distK_eq_edistK]
  exact G.edistK_triangle k x y z

theorem distK_mono_k (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x y : V) :
    G.distK k₁ x y ≤ G.distK k₂ x y := by
  rw [← Nat.cast_le (α := ℕ∞), coe_distK_eq_edistK, coe_distK_eq_edistK]
  exact G.edistK_mono_k hk x y

@[simp] theorem Iso.distK_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (x y : V) : H.distK k (f x) (f y) = G.distK k x y := by
  simp [distK_def, f.edistK_map]

end TruncatedDistances

/-! ### 2. Distance-$k$ Resolving Sets, Bases, and Dimension -/

section DistanceKDimension

variable {V W : Type*}

/-- A vertex subset `S : Set V` is a *distance-`k` resolving set* of `G` if every pair of
distinct vertices `x ≠ y` is distinguished by `G.edistK k v` for some `v ∈ S`. -/
@[expose] def IsDistKResolvingSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.edistK k v x ≠ G.edistK k v y

/-- Definitional expansion of `SimpleGraph.IsDistKResolvingSet`. -/
theorem isDistKResolvingSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsDistKResolvingSet k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.edistK k v x ≠ G.edistK k v y := Iff.rfl

/-- Contrapositive characterization of `SimpleGraph.IsDistKResolvingSet`. -/
theorem isDistKResolvingSet_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsDistKResolvingSet k S ↔
      ∀ ⦃x y : V⦄, (∀ v ∈ S, G.edistK k v x = G.edistK k v y) → x = y := by
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ let ⟨v, hv, hd⟩ := h hne; hd (hxy v hv),
    fun h x y hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

/-- Unconditional characterization of `SimpleGraph.IsDistKResolvingSet` in terms of `G.distK`. -/
theorem isDistKResolvingSet_iff_distK (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsDistKResolvingSet k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.distK k v x ≠ G.distK k v y := by
  refine forall₃_congr fun x y _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← G.coe_distK_eq_edistK k v x, ← G.coe_distK_eq_edistK k v y, Nat.cast_injective.ne_iff]

/-- On a connected graph, `IsDistKResolvingSet` can be checked directly with `min (G.dist ...)`. -/
theorem Connected.isDistKResolvingSet_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (k : ℕ) (S : Set V) :
    G.IsDistKResolvingSet k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, min (G.dist v x) (k + 1) ≠ min (G.dist v y) (k + 1) := by
  rw [G.isDistKResolvingSet_iff_distK]
  simp only [hconn.distK_eq_min]

/-- The *distance-`k` dimension* `G.distKDim k` of a simple graph `G`, defined as the infimum of
cardinalities of finite distance-`k` resolving sets of `G`. -/
@[expose] noncomputable def distKDim (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ G.IsDistKResolvingSet k (S : Set V)}

/-- Definitional expansion of `SimpleGraph.distKDim`. -/
theorem distKDim_def (G : SimpleGraph V) (k : ℕ) :
    G.distKDim k =
      sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ G.IsDistKResolvingSet k (S : Set V)} := rfl

/-- A vertex subset `S` is a *distance-`k` basis* of `G` if `S` is finite, is a distance-`k`
resolving set of `G`, and satisfies `S.ncard = G.distKDim k`. -/
@[expose] def IsDistKBasis (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  S.Finite ∧ G.IsDistKResolvingSet k S ∧ S.ncard = G.distKDim k

/-- Definitional expansion of `SimpleGraph.IsDistKBasis`. -/
theorem isDistKBasis_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsDistKBasis k S ↔ S.Finite ∧ G.IsDistKResolvingSet k S ∧ S.ncard = G.distKDim k := Iff.rfl

@[grind =] theorem isDistKBasis_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsDistKBasis k S ↔ S.Finite ∧ G.IsDistKResolvingSet k S ∧ S.ncard = G.distKDim k := Iff.rfl

theorem isDistKBasis_coe_finset_iff {G : SimpleGraph V} {k : ℕ} {S : Finset V} :
    G.IsDistKBasis k (S : Set V) ↔
      G.IsDistKResolvingSet k (S : Set V) ∧ S.card = G.distKDim k := by
  simp [isDistKBasis_def, S.finite_toSet]

/-- Any superset of a distance-`k` resolving set is a distance-`k` resolving set. -/
theorem IsDistKResolvingSet.mono {G : SimpleGraph V} {k : ℕ} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsDistKResolvingSet k S) : G.IsDistKResolvingSet k T := fun _ _ hxy ↦
  let ⟨v, hv, hd⟩ := hS hxy; ⟨v, hST hv, hd⟩

/-- The full vertex set `Set.univ` is always a distance-`k` resolving set of `G`. -/
theorem isDistKResolvingSet_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsDistKResolvingSet k (Set.univ : Set V) := fun x _ hxy ↦
  ⟨x, Set.mem_univ x, fun h ↦ hxy ((G.edistK_eq_zero_iff k).mp (h.symm.trans (G.edistK_self k x)))⟩

/-- Every finite graph admits a finite distance-`k` resolving set of cardinality `G.distKDim k`. -/
theorem exists_finset_card_eq_distKDim [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Finset V, S.card = G.distKDim k ∧ G.IsDistKResolvingSet k (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show G.distKDim k ∈
      {m : ℕ | ∃ S : Finset V, S.card = m ∧ G.IsDistKResolvingSet k (S : Set V)} from
    Nat.sInf_mem
      ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isDistKResolvingSet_univ k⟩

/-- Every finite simple graph admits a distance-`k` basis. -/
theorem exists_isDistKBasis [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Set V, G.IsDistKBasis k S :=
  let ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim k
  ⟨S, isDistKBasis_coe_finset_iff.mpr ⟨hS, hcard⟩⟩

/-- Any finite distance-`k` resolving set `S` satisfies `G.distKDim k ≤ S.card`. -/
theorem distKDim_le_of_isDistKResolvingSet {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : G.IsDistKResolvingSet k (S : Set V)) : G.distKDim k ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Any finite distance-`k` resolving set has cardinality at least that of any distance-`k`
basis. -/
theorem IsDistKBasis.ncard_le_of_isDistKResolvingSet {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    (hS : G.IsDistKBasis k S) (hT_fin : T.Finite) (hT : G.IsDistKResolvingSet k T) :
    S.ncard ≤ T.ncard := by
  rw [hS.2.2, ← hT_fin.coe_toFinset, Set.ncard_coe_finset]
  exact distKDim_le_of_isDistKResolvingSet (by simpa using hT)

/-- The distance-`k` dimension of a finite graph is at most `Fintype.card V`. -/
theorem distKDim_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distKDim k ≤ Fintype.card V :=
  (distKDim_le_of_isDistKResolvingSet (S := Finset.univ)
    (by simpa using G.isDistKResolvingSet_univ k)).trans_eq Finset.card_univ

/-- Graph isomorphisms preserve distance-`k` resolving sets. -/
theorem Iso.isDistKResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {S : Set V} : H.IsDistKResolvingSet k (f '' S) ↔ G.IsDistKResolvingSet k S := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨w, ⟨v, hv, rfl⟩, hdiff⟩ := h (f.injective.ne hxy)
    exact ⟨v, hv, by simpa using hdiff⟩
  · obtain ⟨v, hv, hdiff⟩ := h (f.symm.injective.ne hxy)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, f.edistK_map, f.edistK_map]
    exact hdiff

/-- Graph isomorphisms preserve distance-`k` dimension. -/
theorem Iso.distKDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) :
    G.distKDim k = H.distKDim k := by
  classical
  refine congrArg sInf (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isDistKResolvingSet_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isDistKResolvingSet_iff.mpr hT⟩

/-- Graph isomorphisms preserve distance-`k` bases. -/
theorem Iso.isDistKBasis_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {S : Set V} : H.IsDistKBasis k (f '' S) ↔ G.IsDistKBasis k S := by
  simp [isDistKBasis_def, Set.finite_image_iff f.injective.injOn, f.isDistKResolvingSet_iff,
    Set.ncard_image_of_injective S f.injective, f.distKDim_eq]

/-! ### 3. Monotonicity, Diameter Stabilization, Twin Lemma, and General Bounds -/

/-- Every distance-`k` resolving set is a metric generator. -/
theorem IsDistKResolvingSet.isMetricGenerator {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsDistKResolvingSet k S) : G.IsMetricGenerator S := fun _ _ hxy ↦
  let ⟨v, hv, hd⟩ := hS hxy
  ⟨v, hv, fun heq ↦ hd (by simp [edistK_def, heq])⟩

/-- If `k₁ ≤ k₂`, every distance-`k₁` resolving set is a distance-`k₂` resolving set. -/
theorem IsDistKResolvingSet.anti_k {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S : Set V}
    (hS : G.IsDistKResolvingSet k₁ S) : G.IsDistKResolvingSet k₂ S := fun x y hxy ↦ by
  obtain ⟨v, hv, hd⟩ := hS hxy
  refine ⟨v, hv, fun heq ↦ hd ?_⟩
  have h1 : G.edistK k₁ v x = min (G.edistK k₂ v x) ((k₁ + 1 : ℕ) : ℕ∞) := by
    simp only [edistK_def, min_assoc]
    congr 1
    exact (min_eq_right (Nat.cast_le.mpr (Nat.add_le_add_right hk 1))).symm
  have h2 : G.edistK k₁ v y = min (G.edistK k₂ v y) ((k₁ + 1 : ℕ) : ℕ∞) := by
    simp only [edistK_def, min_assoc]
    congr 1
    exact (min_eq_right (Nat.cast_le.mpr (Nat.add_le_add_right hk 1))).symm
  rw [h1, h2, heq]

/-- On any finite graph, `G.metricDim ≤ G.distKDim k`. -/
theorem metricDim_le_distKDim [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.metricDim ≤ G.distKDim k := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim k
  exact (metricDim_le_of_isMetricGenerator hS.isMetricGenerator).trans_eq hcard

/-- On any finite graph, `G.distKDim` is antitone in `k`. -/
theorem distKDim_anti [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.distKDim k₂ ≤ G.distKDim k₁ := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim k₁
  exact (distKDim_le_of_isDistKResolvingSet (hS.anti_k hk)).trans_eq hcard

/-- For every `1 ≤ k`, `G.distKDim k ≤ G.distKDim 1` on any finite graph. -/
theorem distKDim_le_distKDim_one [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.distKDim k ≤ G.distKDim 1 :=
  G.distKDim_anti hk

/-- When `G.ediam ≤ k + 1`, distance-`k` resolving sets coincide with metric generators. -/
theorem isDistKResolvingSet_iff_isMetricGenerator_of_ediam_le {G : SimpleGraph V} {k : ℕ}
    (hdiam : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞)) (S : Set V) :
    G.IsDistKResolvingSet k S ↔ G.IsMetricGenerator S := by
  refine ⟨IsDistKResolvingSet.isMetricGenerator, fun hS x y hxy ↦ ?_⟩
  obtain ⟨v, hv, hd⟩ := hS hxy
  refine ⟨v, hv, ?_⟩
  rwa [G.edistK_eq_edist_of_edist_le (edist_le_ediam.trans hdiam),
    G.edistK_eq_edist_of_edist_le (edist_le_ediam.trans hdiam)]

/-- When `G.ediam ≤ k + 1`, `G.distKDim k = G.metricDim`. -/
theorem distKDim_eq_metricDim_of_ediam_le (G : SimpleGraph V) {k : ℕ}
    (hdiam : G.ediam ≤ ((k + 1 : ℕ) : ℕ∞)) : G.distKDim k = G.metricDim := by
  simp only [distKDim_def, metricDim_def,
    G.isDistKResolvingSet_iff_isMetricGenerator_of_ediam_le hdiam]

/-- On a finite connected graph with `G.diam ≤ k + 1`, `G.distKDim k = G.metricDim`. -/
theorem Connected.distKDim_eq_metricDim_of_diam_le [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hdiam : G.diam ≤ k + 1) : G.distKDim k = G.metricDim := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hfin : G.ediam ≠ ⊤ := by
    rw [ediam_def, ne_eq, iSup_eq_top]
    push Not
    refine ⟨((Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2 : ℕ) : ℕ∞), ENat.natCast_lt_top _, ?_⟩
    rintro ⟨u, v⟩
    rw [← (hconn u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr
      (Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (u, v)))
  apply G.distKDim_eq_metricDim_of_ediam_le
  rw [← ENat.natCast_toNat hfin]
  exact Nat.cast_le.mpr hdiam

/-- Every distance-`k` resolving set must contain at least one vertex from every pair of twin
vertices. -/
theorem IsTwin.exists_mem_of_isDistKResolvingSet {G : SimpleGraph V} {u w : V}
    (ht : G.IsTwin u w) {k : ℕ} {S : Set V} (hS : G.IsDistKResolvingSet k S) :
    u ∈ S ∨ w ∈ S := by
  by_contra hnot
  push Not at hnot
  obtain ⟨v, hvS, hdiff⟩ := hS ht.ne
  have hvu : v ≠ u := fun h ↦ hnot.1 (h ▸ hvS)
  have hvw : v ≠ w := fun h ↦ hnot.2 (h ▸ hvS)
  have heq_edist : G.edist v u = G.edist v w := by
    have h1 := ((twinSwapIso (Or.inr ht)).edist_eq v u).symm
    simpa [hvu, hvw] using h1
  exact hdiff (by simp [edistK_def, heq_edist])

/-- Every nontrivial finite graph has distance-`k` dimension at least `1`. -/
theorem one_le_distKDim_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) (k : ℕ) :
    1 ≤ G.distKDim k :=
  (one_le_metricDim_of_nontrivial G).trans (G.metricDim_le_distKDim k)

/-- For a connected finite graph of order `n ≥ 2`, `G.distKDim k ≤ Fintype.card V - 1`. -/
theorem distKDim_le_card_sub_one_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (k : ℕ) :
    G.distKDim k ≤ Fintype.card V - 1 := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, w, huw⟩ := exists_pair_ne V
  have hgen : G.IsDistKResolvingSet k ((Finset.univ.erase w : Finset V) : Set V) := by
    rw [hconn.isDistKResolvingSet_iff_dist]
    intro x y hxy
    by_cases hxw : x = w
    · subst x
      by_cases hyu : y = u
      · subst y
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩), by
          have hpos : 0 < G.dist u w := hconn.pos_dist_of_ne huw
          simp only [dist_self, Nat.zero_min, ne_eq]
          omega⟩
      · exact ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩), by
          have hpos : 0 < G.dist y w := hconn.pos_dist_of_ne (Ne.symm hxy)
          simp only [dist_self, Nat.zero_min, ne_eq]
          omega⟩
    · exact ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩), by
        have hpos : 0 < G.dist x y := hconn.pos_dist_of_ne hxy
        simp only [dist_self, Nat.zero_min, ne_eq]
        omega⟩
  calc G.distKDim k ≤ (Finset.univ.erase w).card := distKDim_le_of_isDistKResolvingSet hgen
    _ = Fintype.card V - 1 := Finset.card_erase_of_mem (Finset.mem_univ w)

/-- At `k = 1`, extended truncated distance equals the adjacency code cast into `ℕ∞`. -/
theorem edistK_one_eq_coe_adjCode (G : SimpleGraph V) (v w : V) :
    G.edistK 1 v w = (G.adjCode v w : ℕ∞) := by
  rw [edistK_def, coe_adjCode_eq_min_edist, min_comm]
  norm_num

/-- At `k = 1`, truncated distance equals `G.adjCode`. -/
theorem distK_one_eq_adjCode (G : SimpleGraph V) (v w : V) :
    G.distK 1 v w = G.adjCode v w := by
  rw [distK_def, edistK_one_eq_coe_adjCode, ENat.toNat_natCast]

/-- Distance-`1` resolving sets coincide with adjacency resolving sets. -/
theorem isDistKResolvingSet_one_iff_isAdjacencyResolvingSet (G : SimpleGraph V) (S : Set V) :
    G.IsDistKResolvingSet 1 S ↔ G.IsAdjacencyResolvingSet S := by
  simp only [isDistKResolvingSet_iff_distK, isAdjacencyResolvingSet_def, distK_one_eq_adjCode]

/-- On any simple graph, `G.distKDim 1 = G.adjacencyDim`. -/
theorem distKDim_one_eq_adjacencyDim (G : SimpleGraph V) : G.distKDim 1 = G.adjacencyDim := by
  simp only [distKDim_def, adjacencyDim_def, isDistKResolvingSet_one_iff_isAdjacencyResolvingSet]

/-- Distance-`1` bases coincide with adjacency bases. -/
theorem isDistKBasis_one_iff_isAdjacencyBasis (G : SimpleGraph V) (S : Set V) :
    G.IsDistKBasis 1 S ↔ G.IsAdjacencyBasis S := by
  simp only [isDistKBasis_def, isAdjacencyBasis_def,
    isDistKResolvingSet_one_iff_isAdjacencyResolvingSet, distKDim_one_eq_adjacencyDim]

end DistanceKDimension

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma pathGraph_walk_abs_le {n : ℕ} {x y : Fin n} (p : (pathGraph n).Walk x y) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [pathGraph_adj] at hab
    rw [Walk.length_cons]
    omega

private lemma exists_pathGraph_walk_of_le {n : ℕ} :
    ∀ (d : ℕ) (x y : Fin n), (x : ℕ) ≤ (y : ℕ) → (y : ℕ) - (x : ℕ) = d →
      ∃ p : (pathGraph n).Walk x y, p.length = d
  | 0, x, y, hxy, hd => by
    have heq : x = y := Fin.ext (by omega)
    subst heq; exact ⟨.nil, rfl⟩
  | d + 1, x, y, hxy, hd => by
    let x' : Fin n := ⟨(x : ℕ) + 1, by omega⟩
    have hadj : (pathGraph n).Adj x x' := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨q, hq⟩ :=
      exists_pathGraph_walk_of_le d x' y (by dsimp [x']; omega) (by dsimp [x']; omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

private lemma pathGraph_four_dist (x y : Fin 4) :
    (pathGraph 4).dist x y = Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  refine le_antisymm ?_ ?_
  · rcases le_total (x : ℕ) (y : ℕ) with hxy | hyx
    · obtain ⟨p, hp⟩ := exists_pathGraph_walk_of_le ((y : ℕ) - (x : ℕ)) x y hxy rfl
      calc (pathGraph 4).dist x y ≤ p.length := dist_le p
        _ = Int.natAbs ((x : ℤ) - (y : ℤ)) := by omega
    · obtain ⟨p, hp⟩ := exists_pathGraph_walk_of_le ((x : ℕ) - (y : ℕ)) y x hyx rfl
      calc (pathGraph 4).dist x y = (pathGraph 4).dist y x := (pathGraph 4).dist_comm
        _ ≤ p.length := dist_le p
        _ = Int.natAbs ((x : ℤ) - (y : ℤ)) := by omega
  · obtain ⟨p, hp⟩ := (connected_pathGraph_add_one 3).exists_walk_length_eq_dist x y
    rw [← hp]
    exact pathGraph_walk_abs_le p

private lemma pathGraph_four_connected : (pathGraph 4).Connected :=
  connected_pathGraph_add_one 3

/-- On `P_4`, the distance-`1` dimension equals `2`. -/
theorem distKDim_pathGraph_four_one : (pathGraph 4).distKDim 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have hgen :
        (pathGraph 4).IsDistKResolvingSet 1 (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [pathGraph_four_connected.isDistKResolvingSet_iff_dist]
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [pathGraph_four_dist]
    exact (distKDim_le_of_isDistKResolvingSet hgen).trans (by decide)
  · obtain ⟨S, hcard, hS⟩ := (pathGraph 4).exists_finset_card_eq_distKDim 1
    rw [← hcard]
    by_contra hlt
    have hle : S.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨w, hw⟩
    rw [pathGraph_four_connected.isDistKResolvingSet_iff_dist] at hS
    fin_cases w
    · obtain ⟨v, hv, hdiff⟩ := hS (x := (2 : Fin 4)) (y := (3 : Fin 4)) (by decide)
      have hv0 := Finset.mem_singleton.mp (hw (Finset.mem_coe.mp hv))
      subst hv0; simp [pathGraph_four_dist] at hdiff
    · obtain ⟨v, hv, hdiff⟩ := hS (x := (0 : Fin 4)) (y := (2 : Fin 4)) (by decide)
      have hv1 := Finset.mem_singleton.mp (hw (Finset.mem_coe.mp hv))
      subst hv1; simp [pathGraph_four_dist] at hdiff
    · obtain ⟨v, hv, hdiff⟩ := hS (x := (1 : Fin 4)) (y := (3 : Fin 4)) (by decide)
      have hv2 := Finset.mem_singleton.mp (hw (Finset.mem_coe.mp hv))
      subst hv2; simp [pathGraph_four_dist] at hdiff
    · obtain ⟨v, hv, hdiff⟩ := hS (x := (0 : Fin 4)) (y := (1 : Fin 4)) (by decide)
      have hv3 := Finset.mem_singleton.mp (hw (Finset.mem_coe.mp hv))
      subst hv3; simp [pathGraph_four_dist] at hdiff

/-- On `P_4`, the distance-`2` dimension drops to `1`. -/
theorem distKDim_pathGraph_four_two : (pathGraph 4).distKDim 2 = 1 := by
  refine le_antisymm ?_ ((pathGraph 4).one_le_distKDim_of_nontrivial 2)
  have hgen : (pathGraph 4).IsDistKResolvingSet 2 (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [pathGraph_four_connected.isDistKResolvingSet_iff_dist]
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [pathGraph_four_dist]
  exact (distKDim_le_of_isDistKResolvingSet hgen).trans (by decide)

/-- On the complete graph `K_4`, the distance-`1` dimension equals `3`. -/
theorem distKDim_top_fin_four : (⊤ : SimpleGraph (Fin 4)).distKDim 1 = 3 := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := connected_top
  refine le_antisymm ?_ ?_
  · simpa using
      (⊤ : SimpleGraph (Fin 4)).distKDim_le_card_sub_one_of_connected hconn (by decide) 1
  · obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph (Fin 4)).exists_finset_card_eq_distKDim 1
    rw [← hcard]
    by_contra hlt
    have hle : (Finset.univ \ S).card ≥ 2 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simp at this
      omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hle
    have htwin : (⊤ : SimpleGraph (Fin 4)).IsTwin u w := by
      rw [isTwin_iff_forall_adj_of_ne]
      exact ⟨huw, fun z hzu hzw ↦ by simp [hzu.symm, hzw.symm]⟩
    rcases htwin.exists_mem_of_isDistKResolvingSet hS with huS | hwS
    · exact (Finset.mem_sdiff.mp hu).2 huS
    · exact (Finset.mem_sdiff.mp hw).2 hwS

end Witnesses

end SimpleGraph
