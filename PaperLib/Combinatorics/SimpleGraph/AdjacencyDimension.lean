module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.VertexSpan.Metric

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Adjacency Codes, Adjacency Resolving Sets, and Adjacency Dimension

This module develops the adjacency metric (the truncated distance `min 2 (G.edist v w)`),
adjacency resolving sets, adjacency dimension `G.adjacencyDim`, and adjacency bases on canonical
`Mathlib` `SimpleGraph` carriers:

1. **Adjacency codes**: `SimpleGraph.adjCode` taking values `0` on equal vertices, `1` on adjacent
   vertices, and `2` on distinct non-adjacent vertices, together with complement symmetry,
   isomorphism invariance, and exact bridges to `SimpleGraph.edist` and `SimpleGraph.dist`.
2. **Adjacency resolving sets, dimension, and bases**: `SimpleGraph.IsAdjacencyResolvingSet`,
   `SimpleGraph.adjacencyDim`, and `SimpleGraph.IsAdjacencyBasis`, with `Sᶜ`-reductions,
   monotonicity, `Set.univ`, complement invariance, unconditional inclusion into
   `IsMetricGenerator` (and equality when `G.ediam ≤ 2` or `G.diam = 2`), finite basis existence,
   cardinality bounds, and isomorphism invariance.
3. **Structural and extremal results**: twin-pair intersection and twin-class lower bounds, the
   exponential order bound `Fintype.card V ≤ G.adjacencyDim + 2 ^ G.adjacencyDim`, exact values for
   complete and empty graphs (`G = ⊤ ∨ G = ⊥` characterization of `G.adjacencyDim = |V| - 1`), and
   the characterization of graphs with `G.adjacencyDim = 1` via `P_2`, `P_3`, and their complements.
4. **Paths and cycles**: a shared `degree ≤ 2` lower bound and explicit modulo-5 resolving sets
   establishing `(pathGraph n).adjacencyDim = (2 * n + 2) / 5` for all `n` and
   `(cycleGraph n).adjacencyDim = (2 * n + 2) / 5` for all `n ≥ 4`.
5. **Non-vacuity and sharpness witnesses**: concrete verifications on `pathGraph 4`, `cycleGraph 5`,
   `pathGraph 1`, and `starGraph (0 : Fin 4)`.

## Main declarations

* `SimpleGraph.adjCode`, `SimpleGraph.coe_adjCode_eq_min_edist`,
  `SimpleGraph.adjCode_eq_dist_of_ediam_le_two`, `SimpleGraph.adjCode_compl_eq_iff`.
* `SimpleGraph.IsAdjacencyResolvingSet`, `SimpleGraph.adjacencyDim`,
  `SimpleGraph.IsAdjacencyBasis`, `SimpleGraph.IsAdjacencyResolvingSet.isMetricGenerator`,
  `SimpleGraph.metricDim_le_adjacencyDim`, `SimpleGraph.adjacencyDim_eq_metricDim_of_ediam_le_two`,
  `SimpleGraph.adjacencyDim_eq_metricDim_of_diam_eq_two`.
* `SimpleGraph.IsAdjacencyResolvingSet.inter_pair_nonempty_of_isTwin`,
  `SimpleGraph.ncard_twinVertices_sub_ncard_twinSets_le_adjacencyDim`,
  `SimpleGraph.card_le_add_two_pow_of_isAdjacencyResolvingSet`,
  `SimpleGraph.card_le_adjacencyDim_add_two_pow`.
* `SimpleGraph.adjacencyDim_top`, `SimpleGraph.adjacencyDim_bot`,
  `SimpleGraph.adjacencyDim_eq_card_sub_one_iff`, `SimpleGraph.adjacencyDim_eq_one_iff`.
* `SimpleGraph.adjacencyDim_pathGraph`, `SimpleGraph.adjacencyDim_cycleGraph`.
* Witnesses: `SimpleGraph.adjacencyDim_pathGraph_four`, `SimpleGraph.metricDim_pathGraph_four`,
  `SimpleGraph.adjacencyDim_cycleGraph_five`, `SimpleGraph.adjacencyDim_pathGraph_one`,
  `SimpleGraph.starGraph_fin_four_adjacency_witness`.

## References

* Mohsen Jannesari, *Graphs with constant adjacency dimension*, arXiv:2103.00607 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Adjacency Codes -/

section AdjCode

variable {V W : Type*}

/-- The adjacency code `G.adjCode v w` in `ℕ`: `0` if `v = w`, `1` if `G.Adj v w`, and `2`
otherwise. -/
noncomputable def adjCode (G : SimpleGraph V) (v w : V) : ℕ :=
  let _ := Classical.propDecidable
  if v = w then 0 else if G.Adj v w then 1 else 2

/-- Definitional expansion of `SimpleGraph.adjCode`. -/
theorem adjCode_def (G : SimpleGraph V) (v w : V) :
    G.adjCode v w =
      let _ := Classical.propDecidable
      if v = w then 0 else if G.Adj v w then 1 else 2 := rfl

@[simp, grind =] theorem adjCode_self (G : SimpleGraph V) (v : V) : G.adjCode v v = 0 := by
  classical simp [adjCode_def]

theorem adjCode_eq_zero_iff (G : SimpleGraph V) {v w : V} : G.adjCode v w = 0 ↔ v = w := by
  classical
  rw [adjCode_def]
  split_ifs with h1 h2 <;> simp [h1]

theorem adjCode_eq_one_iff (G : SimpleGraph V) {v w : V} : G.adjCode v w = 1 ↔ G.Adj v w := by
  classical
  rw [adjCode_def]
  split_ifs with h1 h2
  · subst h1; simp
  · simp [h2]
  · simp [h2]

theorem adjCode_eq_two_iff (G : SimpleGraph V) {v w : V} :
    G.adjCode v w = 2 ↔ v ≠ w ∧ ¬ G.Adj v w := by
  classical
  rw [adjCode_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

theorem adjCode_of_ne_of_not_adj {G : SimpleGraph V} {v w : V} (hne : v ≠ w)
    (hnadj : ¬ G.Adj v w) : G.adjCode v w = 2 :=
  (G.adjCode_eq_two_iff).mpr ⟨hne, hnadj⟩

theorem adjCode_comm (G : SimpleGraph V) (v w : V) : G.adjCode v w = G.adjCode w v := by
  classical
  rcases eq_or_ne v w with rfl | hne
  · rfl
  · by_cases h1 : G.Adj v w <;> simp [adjCode_def, hne, hne.symm, h1, G.adj_comm]

theorem adjCode_le_two (G : SimpleGraph V) (v w : V) : G.adjCode v w ≤ 2 := by
  classical
  by_cases h1 : v = w <;> by_cases h2 : G.Adj v w <;> simp [adjCode_def, h1, h2]

theorem adjCode_pos_iff (G : SimpleGraph V) {v w : V} : 0 < G.adjCode v w ↔ v ≠ w := by
  rw [Nat.pos_iff_ne_zero, ne_eq, G.adjCode_eq_zero_iff]

theorem adjCode_compl_eq_iff (G : SimpleGraph V) (v x y : V) :
    Gᶜ.adjCode v x = Gᶜ.adjCode v y ↔ G.adjCode v x = G.adjCode v y := by
  classical
  by_cases hvx : v = x <;> by_cases hvy : v = y
  · rw [← hvx, ← hvy]; simp
  · rw [← hvx]
    by_cases hay : G.Adj v y <;> simp [adjCode_def, hvy, hay]
  · rw [← hvy]
    by_cases hax : G.Adj v x <;> simp [adjCode_def, hvx, hax]
  · by_cases hax : G.Adj v x <;> by_cases hay : G.Adj v y <;>
      simp [adjCode_def, hvx, hvy, hax, hay]

@[simp] theorem Iso.adjCode_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (v w : V) :
    H.adjCode (f v) (f w) = G.adjCode v w := by
  classical
  simp only [adjCode_def, f.injective.eq_iff, f.map_adj_iff]

/-- The adjacency code cast to `ℕ∞` equals `min 2 (G.edist v w)`. -/
theorem coe_adjCode_eq_min_edist (G : SimpleGraph V) (v w : V) :
    (G.adjCode v w : ℕ∞) = min 2 (G.edist v w) := by
  classical
  rw [adjCode_def]
  split_ifs with h1 h2
  · subst h1; simp
  · rw [edist_eq_one_iff_adj.mpr h2]; decide
  · have h0 : G.edist v w ≠ 0 := (edist_pos_of_ne h1).ne'
    have h1' : G.edist v w ≠ 1 := fun h ↦ h2 (edist_eq_one_iff_adj.mp h)
    have h2le : (2 : ℕ∞) ≤ G.edist v w := by
      cases hd : G.edist v w with
      | top => exact le_top
      | coe n =>
        rw [hd] at h0 h1'
        have hn0 : n ≠ 0 := fun h ↦ h0 (by simp [h])
        have hn1 : n ≠ 1 := fun h ↦ h1' (by simp [h])
        have h2n : (2 : ℕ) ≤ n := by omega
        exact_mod_cast h2n
    rw [min_eq_left h2le]; rfl

theorem adjCode_eq_min_dist_of_reachable {G : SimpleGraph V} {v w : V} (h : G.Reachable v w) :
    G.adjCode v w = min 2 (G.dist v w) := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [coe_adjCode_eq_min_edist, ← h.coe_dist_eq_edist]
  rcases le_total 2 (G.dist v w) with hle | hle
  · rw [min_eq_left hle, min_eq_left (by exact_mod_cast hle)]; rfl
  · rw [min_eq_right hle, min_eq_right (by exact_mod_cast hle)]

theorem adjCode_eq_dist_of_ediam_le_two {G : SimpleGraph V} (h : G.ediam ≤ 2) (v w : V) :
    G.adjCode v w = G.dist v w := by
  have hed : G.edist v w ≤ 2 := G.edist_le_ediam.trans h
  have hne : G.edist v w ≠ ⊤ := fun htop ↦ by rw [htop] at hed; exact absurd hed (by decide)
  have hreach : G.Reachable v w := edist_ne_top_iff_reachable.mp hne
  have hd : G.dist v w ≤ 2 := by
    rw [← Nat.cast_le (α := ℕ∞), hreach.coe_dist_eq_edist]; exact hed
  rw [adjCode_eq_min_dist_of_reachable hreach, min_eq_right hd]

end AdjCode

/-! ### 2. Adjacency Resolving Sets, Adjacency Dimension, and Adjacency Bases -/

section AdjacencyResolving

variable {V W : Type*}

/-- A vertex subset `S : Set V` is an *adjacency resolving set* of `G` if every pair of distinct
vertices `x ≠ y` is distinguished by `G.adjCode v` for some `v ∈ S`. -/
def IsAdjacencyResolvingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.adjCode v x ≠ G.adjCode v y

theorem isAdjacencyResolvingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsAdjacencyResolvingSet S ↔
      ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.adjCode v x ≠ G.adjCode v y := Iff.rfl

theorem isAdjacencyResolvingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsAdjacencyResolvingSet S ↔
      ∀ ⦃x y : V⦄, (∀ v ∈ S, G.adjCode v x = G.adjCode v y) → x = y := by
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ let ⟨v, hv, hd⟩ := h hne; hd (hxy v hv),
    fun h x y hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

theorem isAdjacencyResolvingSet_iff_sdiff (G : SimpleGraph V) (S : Set V) :
    G.IsAdjacencyResolvingSet S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → x ≠ y → ∃ v ∈ S, G.adjCode v x ≠ G.adjCode v y := by
  refine ⟨fun h x y _ _ hxy ↦ h hxy, fun h x y hxy ↦ ?_⟩
  by_cases hx : x ∈ S
  · exact ⟨x, hx, by rw [adjCode_self]; exact ((G.adjCode_pos_iff).mpr hxy).ne⟩
  · by_cases hy : y ∈ S
    · exact ⟨y, hy, by rw [adjCode_self]; exact ((G.adjCode_pos_iff).mpr hxy.symm).ne'⟩
    · exact h hx hy hxy

private lemma adjCode_ne_iff_not_adj_iff {G : SimpleGraph V} {v x y : V}
    (hvx : v ≠ x) (hvy : v ≠ y) :
    G.adjCode v x ≠ G.adjCode v y ↔ ¬ (G.Adj v x ↔ G.Adj v y) := by
  classical
  simp only [adjCode_def, hvx, hvy, ↓reduceIte]
  by_cases hax : G.Adj v x <;> by_cases hay : G.Adj v y <;> simp [hax, hay]

private lemma isAdjacencyResolvingSet_iff_adj_sdiff (G : SimpleGraph V) (S : Set V) :
    G.IsAdjacencyResolvingSet S ↔
      ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → x ≠ y → ∃ v ∈ S, ¬ (G.Adj v x ↔ G.Adj v y) := by
  rw [isAdjacencyResolvingSet_iff_sdiff]
  refine forall₅_congr fun x y hx hy _ ↦ exists_congr fun v ↦ ?_
  refine and_congr_right fun hv ↦ ?_
  exact adjCode_ne_iff_not_adj_iff (fun h ↦ hx (h ▸ hv)) (fun h ↦ hy (h ▸ hv))

/-- Any superset of an adjacency resolving set is an adjacency resolving set. -/
theorem IsAdjacencyResolvingSet.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsAdjacencyResolvingSet S) : G.IsAdjacencyResolvingSet T := fun _ _ hxy ↦
  let ⟨v, hv, hne⟩ := hS hxy; ⟨v, hST hv, hne⟩

/-- The full vertex set `Set.univ` is always an adjacency resolving set of `G`. -/
theorem isAdjacencyResolvingSet_univ (G : SimpleGraph V) :
    G.IsAdjacencyResolvingSet (Set.univ : Set V) :=
  fun x y hxy ↦ ⟨x, Set.mem_univ x, by rw [adjCode_self]; exact ((G.adjCode_pos_iff).mpr hxy).ne⟩

@[simp] theorem isAdjacencyResolvingSet_compl_iff (G : SimpleGraph V) (S : Set V) :
    Gᶜ.IsAdjacencyResolvingSet S ↔ G.IsAdjacencyResolvingSet S := by
  simp only [isAdjacencyResolvingSet_def, ne_eq, adjCode_compl_eq_iff]

/-- Every adjacency resolving set is a metric generator. -/
theorem IsAdjacencyResolvingSet.isMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsAdjacencyResolvingSet S) : G.IsMetricGenerator S := fun _ _ hxy ↦ by
  obtain ⟨v, hv, hne⟩ := hS hxy
  refine ⟨v, hv, fun hed ↦ hne (Nat.cast_injective (R := ℕ∞) ?_)⟩
  rw [coe_adjCode_eq_min_edist, coe_adjCode_eq_min_edist, hed]

/-- On graphs of extended diameter at most `2`, adjacency resolving sets coincide with metric
generators. -/
theorem isAdjacencyResolvingSet_iff_isMetricGenerator_of_ediam_le_two {G : SimpleGraph V}
    (h : G.ediam ≤ 2) (S : Set V) :
    G.IsAdjacencyResolvingSet S ↔ G.IsMetricGenerator S := by
  refine ⟨IsAdjacencyResolvingSet.isMetricGenerator, fun hS x y hxy ↦ ?_⟩
  obtain ⟨v, hv, hne⟩ := hS hxy
  refine ⟨v, hv, fun hc ↦ hne ?_⟩
  have h1 : (G.adjCode v x : ℕ∞) = (G.adjCode v y : ℕ∞) :=
    congrArg (Nat.cast : ℕ → ℕ∞) hc
  rw [coe_adjCode_eq_min_edist, coe_adjCode_eq_min_edist,
    min_eq_right (G.edist_le_ediam.trans h), min_eq_right (G.edist_le_ediam.trans h)] at h1
  exact h1

theorem Iso.isAdjacencyResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsAdjacencyResolvingSet (f '' S) ↔ G.IsAdjacencyResolvingSet S := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨w, ⟨v, hv, rfl⟩, hdiff⟩ := h (f.injective.ne hxy)
    exact ⟨v, hv, by simpa using hdiff⟩
  · obtain ⟨v, hv, hdiff⟩ := h (f.symm.injective.ne hxy)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, f.adjCode_map, f.adjCode_map]
    exact hdiff

/-- The *adjacency dimension* `G.adjacencyDim` of a simple graph `G`, defined as the infimum of
cardinalities of finite adjacency resolving sets of `G`. -/
noncomputable def adjacencyDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsAdjacencyResolvingSet (S : Set V)}

theorem adjacencyDim_def (G : SimpleGraph V) :
    G.adjacencyDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsAdjacencyResolvingSet (S : Set V)} := rfl

/-- A vertex subset `S` is an *adjacency basis* of `G` if `S` is finite, is an adjacency resolving
set of `G`, and satisfies `S.ncard = G.adjacencyDim`. -/
def IsAdjacencyBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ G.IsAdjacencyResolvingSet S ∧ S.ncard = G.adjacencyDim

theorem isAdjacencyBasis_def (G : SimpleGraph V) (S : Set V) :
    G.IsAdjacencyBasis S ↔ S.Finite ∧ G.IsAdjacencyResolvingSet S ∧ S.ncard = G.adjacencyDim :=
  Iff.rfl

@[grind =] theorem isAdjacencyBasis_iff (G : SimpleGraph V) (S : Set V) :
    G.IsAdjacencyBasis S ↔ S.Finite ∧ G.IsAdjacencyResolvingSet S ∧ S.ncard = G.adjacencyDim :=
  Iff.rfl

theorem isAdjacencyBasis_coe_finset_iff {G : SimpleGraph V} {S : Finset V} :
    G.IsAdjacencyBasis (S : Set V) ↔
      G.IsAdjacencyResolvingSet (S : Set V) ∧ S.card = G.adjacencyDim := by
  simp [isAdjacencyBasis_def, S.finite_toSet]

/-- Every finite graph admits a finite adjacency resolving set of cardinality `G.adjacencyDim`. -/
theorem exists_finset_card_eq_adjacencyDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.adjacencyDim ∧ G.IsAdjacencyResolvingSet (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsAdjacencyResolvingSet (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isAdjacencyResolvingSet_univ⟩

/-- Every finite simple graph admits an adjacency basis. -/
theorem exists_isAdjacencyBasis [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsAdjacencyBasis S :=
  let ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_adjacencyDim
  ⟨S, isAdjacencyBasis_coe_finset_iff.mpr ⟨hS, hcard⟩⟩

/-- Any finite adjacency resolving set `S` satisfies `G.adjacencyDim ≤ S.card`. -/
theorem adjacencyDim_le_of_isAdjacencyResolvingSet {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsAdjacencyResolvingSet (S : Set V)) : G.adjacencyDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- The adjacency dimension of a finite graph is at most `Fintype.card V`. -/
theorem adjacencyDim_le_card [Fintype V] (G : SimpleGraph V) : G.adjacencyDim ≤ Fintype.card V :=
  (adjacencyDim_le_of_isAdjacencyResolvingSet (S := Finset.univ)
    (by simpa using G.isAdjacencyResolvingSet_univ)).trans_eq Finset.card_univ

/-- The adjacency dimension of a finite graph is at most `Fintype.card V - 1`. -/
theorem adjacencyDim_le_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.adjacencyDim ≤ Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Nat.zero_le _ |>.trans' (Nat.eq_zero_of_le_zero
      (by simpa [Fintype.card_eq_zero] using G.adjacencyDim_le_card)).le
  · cases hV with
    | intro v₀ =>
      have hres : G.IsAdjacencyResolvingSet ((Finset.univ.erase v₀ : Finset V) : Set V) := by
        rw [isAdjacencyResolvingSet_iff_sdiff]
        intro x y hx hy hxy
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hx hy
        exact (hxy (hx.trans hy.symm)).elim
      exact (adjacencyDim_le_of_isAdjacencyResolvingSet hres).trans_eq
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ])

/-- Every finite nontrivial simple graph has adjacency dimension at least `1`. -/
theorem one_le_adjacencyDim_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.adjacencyDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_adjacencyDim
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨v, hv, -⟩ := hS hxy
  exact hcard ▸ Finset.card_pos.mpr ⟨v, hv⟩

/-- A simple graph on a subsingleton vertex type has adjacency dimension `0`. -/
theorem adjacencyDim_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.adjacencyDim = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hres : G.IsAdjacencyResolvingSet ((∅ : Finset V) : Set V) := fun x y hxy ↦
    (hxy (Subsingleton.elim x y)).elim
  exact (adjacencyDim_le_of_isAdjacencyResolvingSet hres).trans_eq Finset.card_empty

@[simp] theorem adjacencyDim_compl (G : SimpleGraph V) : Gᶜ.adjacencyDim = G.adjacencyDim := by
  simp only [adjacencyDim_def, isAdjacencyResolvingSet_compl_iff]

/-- On any finite simple graph, `G.metricDim ≤ G.adjacencyDim`. -/
theorem metricDim_le_adjacencyDim [Finite V] (G : SimpleGraph V) :
    G.metricDim ≤ G.adjacencyDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_adjacencyDim
  exact (metricDim_le_of_isMetricGenerator hS.isMetricGenerator).trans_eq hcard

/-- On any graph with extended diameter at most `2`, `G.adjacencyDim = G.metricDim`. -/
theorem adjacencyDim_eq_metricDim_of_ediam_le_two {G : SimpleGraph V} (h : G.ediam ≤ 2) :
    G.adjacencyDim = G.metricDim := by
  simp only [adjacencyDim_def, metricDim_def,
    isAdjacencyResolvingSet_iff_isMetricGenerator_of_ediam_le_two h]

/-- On any graph of diameter `2`, `G.adjacencyDim = G.metricDim`. -/
theorem adjacencyDim_eq_metricDim_of_diam_eq_two {G : SimpleGraph V} (h : G.diam = 2) :
    G.adjacencyDim = G.metricDim := by
  have hne : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
  have hed : G.ediam ≤ 2 := by
    rw [← natCast_diam_eq_ediam_iff.mpr hne, h]; rfl
  exact adjacencyDim_eq_metricDim_of_ediam_le_two hed

/-- Graph isomorphisms preserve adjacency dimension. -/
theorem Iso.adjacencyDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.adjacencyDim = H.adjacencyDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isAdjacencyResolvingSet_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isAdjacencyResolvingSet_iff.mpr hT⟩

theorem Iso.isAdjacencyBasis_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsAdjacencyBasis (f '' S) ↔ G.IsAdjacencyBasis S := by
  simp [isAdjacencyBasis_def, Set.finite_image_iff f.injective.injOn,
    f.isAdjacencyResolvingSet_iff, Set.ncard_image_of_injective S f.injective, f.adjacencyDim_eq]

end AdjacencyResolving

/-! ### 3. Twin Bounds, Exponential Order Bound, and Extremal Characterizations -/

section StructuralAndExtremal

variable {V : Type*}

/-- Every adjacency resolving set contains at least one vertex from every pair of twins. -/
theorem IsAdjacencyResolvingSet.inter_pair_nonempty_of_isTwin {G : SimpleGraph V} {S : Set V}
    (hS : G.IsAdjacencyResolvingSet S) {u v : V} (ht : G.IsTwin u v) :
    (S ∩ {u, v}).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have huS : u ∉ S := fun hu ↦ Set.notMem_empty u (hemp ▸ ⟨hu, by simp⟩)
  have hvS : v ∉ S := fun hv ↦ Set.notMem_empty v (hemp ▸ ⟨hv, by simp⟩)
  obtain ⟨w, hwS, hdiff⟩ := (isAdjacencyResolvingSet_iff_adj_sdiff G S).mp hS huS hvS ht.ne
  have hwu : w ≠ u := fun h ↦ huS (h ▸ hwS)
  have hwv : w ≠ v := fun h ↦ hvS (h ▸ hwS)
  obtain ⟨-, hall⟩ := (isTwin_iff_forall_adj_of_ne G u v).mp ht
  exact hdiff ((G.adj_comm w u).trans ((hall w hwu hwv).trans (G.adj_comm v w)))

/-- On any finite simple graph, `G.twinVertices.ncard - G.twinSets.ncard ≤ G.adjacencyDim`. -/
theorem ncard_twinVertices_sub_ncard_twinSets_le_adjacencyDim [Finite V] (G : SimpleGraph V) :
    G.twinVertices.ncard - G.twinSets.ncard ≤ G.adjacencyDim := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_adjacencyDim
  let hfinT := Set.toFinite G.twinSets
  let T := hfinT.toFinset
  have hpart : (T : Set (Set V)) = G.twinSets := hfinT.coe_toFinset
  have hC_ge : ∀ C ∈ T, C.ncard - 1 ≤ ((S : Set V) ∩ C).ncard := by
    intro C hC
    have hC' : C ∈ G.twinSets := hpart ▸ Finset.mem_coe.mpr hC
    have hsub_le : (C \ (S : Set V)).ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff_eq]
      by_contra hne
      obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp fun hemp ↦ hne (Or.inl hemp)
      by_cases hex : ∃ b ∈ C \ (S : Set V), b ≠ a
      · obtain ⟨b, hb, hba⟩ := hex
        obtain ⟨z, hzS, hzab⟩ := hS.inter_pair_nonempty_of_isTwin
          (((isTwinSet_iff_maximal G C).mp hC').2.1 ha.1 hb.1 hba.symm)
        rcases hzab with rfl | rfl
        · exact ha.2 hzS
        · exact hb.2 hzS
      · push Not at hex
        exact hne (Or.inr ⟨a, Set.eq_singleton_iff_unique_mem.mpr ⟨ha, hex⟩⟩)
    have hsum : ((S : Set V) ∩ C).ncard + (C \ (S : Set V)).ncard = C.ncard := by
      rw [Set.inter_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard C (S : Set V) (Set.toFinite C)]
    omega
  have hdisj : (T : Set (Set V)).PairwiseDisjoint fun C ↦
      (Set.toFinite ((S : Set V) ∩ C)).toFinset := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (G.pairwiseDisjoint_twinSets (hpart ▸ hC₁) (hpart ▸ hC₂) hne)
      hx₁.2 hx₂.2
  have hdisj_all : (T : Set (Set V)).PairwiseDisjoint fun C ↦ (Set.toFinite C).toFinset := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (G.pairwiseDisjoint_twinSets (hpart ▸ hC₁) (hpart ▸ hC₂) hne) hx₁ hx₂
  have hbi_all : ((T.biUnion fun C ↦ (Set.toFinite C).toFinset : Finset V) : Set V) =
      G.twinVertices := by
    ext x
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Set.Finite.mem_toFinset]
    rw [← G.sUnion_twinSets, Set.mem_sUnion, ← hpart]
    simp only [Finset.mem_coe, exists_prop]
  have hsum_C : ∑ C ∈ T, C.ncard = G.twinVertices.ncard := by
    rw [← hbi_all, Set.ncard_coe_finset, Finset.card_biUnion hdisj_all]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Set.ncard_coe_finset (Set.toFinite C).toFinset, Set.Finite.coe_toFinset]
  have hbi_SC :
      ((T.biUnion fun C ↦ (Set.toFinite ((S : Set V) ∩ C)).toFinset : Finset V) : Set V) ⊆
        (S : Set V) := by
    intro x hx
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Set.Finite.mem_toFinset] at hx
    obtain ⟨_, _, hxSC⟩ := hx
    exact hxSC.1
  have hsum_SC : ∑ C ∈ T, ((S : Set V) ∩ C).ncard ≤ S.card := by
    have hcard_bi :
        (T.biUnion fun C ↦ (Set.toFinite ((S : Set V) ∩ C)).toFinset).card ≤ S.card := by
      rw [← Set.ncard_coe_finset _, ← Set.ncard_coe_finset S]
      exact Set.ncard_le_ncard hbi_SC S.finite_toSet
    rw [Finset.card_biUnion hdisj] at hcard_bi
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun C _ ↦ ?_)) hcard_bi
    rw [← Set.ncard_coe_finset (Set.toFinite ((S : Set V) ∩ C)).toFinset, Set.Finite.coe_toFinset]
  have hsum_sub : ∑ C ∈ T, (C.ncard - 1) + T.card = ∑ C ∈ T, C.ncard := by
    have h1 : T.card = ∑ _C ∈ T, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have h2 := two_le_ncard_of_mem_twinSets (hpart ▸ Finset.mem_coe.mpr hC)
    omega
  have hle_sum := Finset.sum_le_sum hC_ge
  have hcardT : T.card = G.twinSets.ncard := by rw [← hpart, Set.ncard_coe_finset]
  omega

/-- Any finite adjacency resolving set `S` bounds the graph order by `S.card + 2 ^ S.card`. -/
theorem card_le_add_two_pow_of_isAdjacencyResolvingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsAdjacencyResolvingSet (S : Set V)) :
    Fintype.card V ≤ S.card + 2 ^ S.card := by
  classical
  let f : ↑(Finset.univ \ S) → (S → Bool) := fun x v ↦ decide (G.Adj v.val x.val)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx : x.val ∉ (S : Set V) := (Finset.mem_sdiff.mp x.property).2
    have hy : y.val ∉ (S : Set V) := (Finset.mem_sdiff.mp y.property).2
    by_contra hne
    obtain ⟨v, hv, hdiff⟩ := (isAdjacencyResolvingSet_iff_adj_sdiff G (S : Set V)).mp hS
      hx hy (Subtype.coe_ne_coe.mpr hne)
    have hfv := congrFun hxy ⟨v, hv⟩
    simp only [f, decide_eq_decide] at hfv
    exact hdiff hfv
  have hle : (Finset.univ \ S).card ≤ 2 ^ S.card := by
    calc (Finset.univ \ S).card
        = Fintype.card ↑(Finset.univ \ S) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (S → Bool) := Fintype.card_le_of_injective f hinj
      _ = 2 ^ S.card := by simp
  have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) S
  simp only [Finset.univ_inter, Finset.card_univ] at hpart
  omega

/-- Every finite graph satisfies `Fintype.card V ≤ G.adjacencyDim + 2 ^ G.adjacencyDim`. -/
theorem card_le_adjacencyDim_add_two_pow [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.adjacencyDim + 2 ^ G.adjacencyDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_adjacencyDim
  simpa [hcard] using card_le_add_two_pow_of_isAdjacencyResolvingSet hS

/-- The complete graph `⊤` on a finite type has adjacency dimension `Fintype.card V - 1`. -/
theorem adjacencyDim_top [Fintype V] : (⊤ : SimpleGraph V).adjacencyDim = Fintype.card V - 1 := by
  classical
  refine le_antisymm (adjacencyDim_le_card_sub_one ⊤) ?_
  obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_adjacencyDim
  have hsdiff : (Finset.univ \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    rw [Finset.mem_sdiff] at hx hy
    obtain ⟨v, hv, hdiff⟩ := (isAdjacencyResolvingSet_iff_adj_sdiff (⊤ : SimpleGraph V)
      (S : Set V)).mp hS hx.2 hy.2 hne
    have hvx : v ≠ x := fun h ↦ hx.2 (h ▸ hv)
    have hvy : v ≠ y := fun h ↦ hy.2 (h ▸ hv)
    exact hdiff (by simp [hvx, hvy])
  have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) S
  simp only [Finset.univ_inter, Finset.card_univ] at hpart
  omega

/-- The empty graph `⊥` on a finite type has adjacency dimension `Fintype.card V - 1`. -/
theorem adjacencyDim_bot [Fintype V] : (⊥ : SimpleGraph V).adjacencyDim = Fintype.card V - 1 := by
  rw [← adjacencyDim_compl, compl_bot, adjacencyDim_top]

private lemma exists_triple_adj_not_adj {G : SimpleGraph V} (hntop : G ≠ ⊤) (hnbot : G ≠ ⊥) :
    ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ ¬ G.Adj u w := by
  have hadj_ex : ∃ a b : V, G.Adj a b := by
    by_contra hnone; push Not at hnone
    exact hnbot (by ext x y; simp [hnone x y])
  have hnadj_ex : ∃ c d : V, c ≠ d ∧ ¬ G.Adj c d := by
    by_contra hnone; push Not at hnone
    exact hntop (by ext x y; exact ⟨Adj.ne, hnone x y⟩)
  obtain ⟨a, b, hab⟩ := hadj_ex
  obtain ⟨c, d, hcd, hncd⟩ := hnadj_ex
  by_cases hac : a = c
  · subst hac; exact ⟨a, b, d, hab.ne, fun h ↦ hncd (h ▸ hab), hcd, hab, hncd⟩
  · by_cases had : a = d
    · subst had; exact ⟨a, b, c, hab.ne, fun h ↦ hncd (h ▸ hab).symm, hcd.symm, hab,
        fun h ↦ hncd h.symm⟩
    · by_cases hbc : b = c
      · subst hbc; exact ⟨b, a, d, hab.ne.symm, fun h ↦ hncd (h ▸ hab.symm), hcd, hab.symm, hncd⟩
      · by_cases hbd : b = d
        · subst hbd; exact ⟨b, a, c, hab.ne.symm, fun h ↦ hncd (h ▸ hab), hcd.symm, hab.symm,
            fun h ↦ hncd h.symm⟩
        · by_cases h_ac : G.Adj a c
          · exact ⟨c, a, d, Ne.symm hac, had, hcd, h_ac.symm, hncd⟩
          · exact ⟨a, b, c, hab.ne, hbc, hac, hab, h_ac⟩

/-- A finite simple graph has adjacency dimension `Fintype.card V - 1` if and only if it is
complete or empty. -/
theorem adjacencyDim_eq_card_sub_one_iff [Fintype V] (G : SimpleGraph V) :
    G.adjacencyDim = Fintype.card V - 1 ↔ G = ⊤ ∨ G = ⊥ := by
  classical
  refine ⟨fun hdim ↦ ?_, ?_⟩
  · by_contra hnor; push Not at hnor
    obtain ⟨u, v, w, huv, hvw, huw, huv_adj, huw_nadj⟩ := exists_triple_adj_not_adj hnor.1 hnor.2
    let S : Finset V := (Finset.univ.erase v).erase w
    have huS : u ∈ S := Finset.mem_erase.mpr ⟨huw, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩⟩
    have hres : G.IsAdjacencyResolvingSet (S : Set V) := by
      rw [isAdjacencyResolvingSet_iff_adj_sdiff]
      intro x y hx hy hxy
      have hmem : ∀ z : V, z ∉ (S : Set V) → z = v ∨ z = w := fun z hz ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, not_and,
          not_not] at hz
        exact by_cases Or.inr fun hzw ↦ Or.inl (hz hzw)
      refine ⟨u, huS, ?_⟩
      rcases hmem x hx with rfl | rfl <;> rcases hmem y hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact fun h ↦ huw_nadj (h.mp huv_adj)
      · exact fun h ↦ huw_nadj (h.mpr huv_adj)
      · exact (hxy rfl).elim
    have hcardS : S.card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    have hcard3 : 3 ≤ Fintype.card V := by
      have hsub : ({u, v, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have h3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
      exact h3 ▸ (Finset.card_le_card hsub).trans_eq (Finset.card_univ)
    have hle := (adjacencyDim_le_of_isAdjacencyResolvingSet hres).trans_eq hcardS
    omega
  · rintro (rfl | rfl)
    · exact adjacencyDim_top
    · exact adjacencyDim_bot

private noncomputable def isoPathTwoOfAdj {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hall : ∀ x : V, x = u ∨ x = v) (hadj : G.Adj u v) : pathGraph 2 ≃g G where
  toFun i := if i = 0 then u else v
  invFun x := by classical exact if x = u then 0 else 1
  left_inv i := by fin_cases i <;> simp [huv.symm]
  right_inv x := by rcases hall x with rfl | rfl <;> simp [huv.symm]
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, hadj, hadj.symm]

private noncomputable def isoPathThreeOfAdj {G : SimpleGraph V} {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hall : ∀ x : V, x = u ∨ x = v ∨ x = w)
    (h1 : G.Adj u v) (h2 : G.Adj v w) (h3 : ¬ G.Adj u w) : pathGraph 3 ≃g G where
  toFun i := if i = 0 then u else if i = 1 then v else w
  invFun x := by classical exact if x = u then 0 else if x = v then 1 else 2
  left_inv i := by fin_cases i <;> simp [huv.symm, huw.symm, hvw.symm]
  right_inv x := by rcases hall x with rfl | rfl | rfl <;> simp [huv.symm, huw.symm, hvw.symm]
  map_rel_iff' {i j} := by
    have h3' : ¬ G.Adj w u := fun h ↦ h3 h.symm
    fin_cases i <;> fin_cases j <;>
      simp [pathGraph_adj, h1, h1.symm, h2, h2.symm, h3, h3']

end StructuralAndExtremal

/-! ### 4. Adjacency Dimension of Paths and Cycles -/

section PathsAndCycles

private lemma two_mul_card_le_of_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) {S : Finset V}
    (hS : G.IsAdjacencyResolvingSet (S : Set V)) :
    (2 * Fintype.card V + 2) / 5 ≤ S.card := by
  classical
  let U : Finset V := Finset.univ \ S
  let c : V → ℕ := fun x ↦ (G.neighborFinset x ∩ S).card
  let U₀ : Finset V := U.filter fun x ↦ c x = 0
  let U₁ : Finset V := U.filter fun x ↦ c x = 1
  let U₂ : Finset V := U.filter fun x ↦ 2 ≤ c x
  have hU_part : U.card = U₀.card + U₁.card + U₂.card := by
    have hdisj01 : Disjoint U₀ U₁ := Finset.disjoint_filter.mpr fun x _ h0 h1 ↦ by omega
    have hdisj012 : Disjoint (U₀ ∪ U₁) U₂ := Finset.disjoint_left.mpr fun x h01 h2 ↦ by
      simp only [U₀, U₁, U₂, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
    have hunion : U₀ ∪ U₁ ∪ U₂ = U := by
      ext x; simp only [U₀, U₁, U₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hx ↦ by
        rcases Nat.lt_trichotomy (c x) 1 with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hx, by omega⟩)
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inr ⟨hx, by omega⟩⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
  have hU₀_le : U₀.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    simp only [U₀, U, c, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.card_eq_zero] at hx hy
    obtain ⟨v, hv, hdiff⟩ := (isAdjacencyResolvingSet_iff_adj_sdiff G (S : Set V)).mp hS
      hx.1 hy.1 hne
    have hvx : ¬ G.Adj v x := fun h ↦ Finset.notMem_empty v
      (hx.2 ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr h.symm, hv⟩)
    have hvy : ¬ G.Adj v y := fun h ↦ Finset.notMem_empty v
      (hy.2 ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr h.symm, hv⟩)
    exact hdiff (by simp [hvx, hvy])
  have hU₁_le : U₁.card ≤ S.card := by
    have hex : ∀ x ∈ U₁, ∃ v ∈ S, G.neighborFinset x ∩ S = {v} := fun x hx ↦ by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2
      have hvS : v ∈ S := (Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)).2
      exact ⟨v, hvS, hv⟩
    choose f hfS hfeq using hex
    let g : V → V := fun x ↦ if hx : x ∈ U₁ then f x hx else x
    refine Finset.card_le_card_of_injOn g (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    · have hx' : x ∈ U₁ := Finset.mem_coe.mp hx
      dsimp only [g]; split_ifs
      exact hfS x hx'
    · have hx' : x ∈ U₁ := Finset.mem_coe.mp hx
      have hy' : y ∈ U₁ := Finset.mem_coe.mp hy
      dsimp only [g] at hxy; split_ifs at hxy
      by_contra hne
      have hxU : x ∉ (S : Set V) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).2
      have hyU : y ∉ (S : Set V) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy').1).2
      obtain ⟨v, hvS, hdiff⟩ := (isAdjacencyResolvingSet_iff_adj_sdiff G (S : Set V)).mp hS
        hxU hyU hne
      have hvS' : v ∈ S := hvS
      have hfx : G.Adj v x ↔ v = f x hx' := by
        have hm := Finset.ext_iff.mp (hfeq x hx') v
        simpa [Finset.mem_inter, G.mem_neighborFinset, hvS', G.adj_comm] using hm
      have hfy : G.Adj v y ↔ v = f y hy' := by
        have hm := Finset.ext_iff.mp (hfeq y hy') v
        simpa [Finset.mem_inter, G.mem_neighborFinset, hvS', G.adj_comm] using hm
      exact hdiff (by rw [hfx, hfy, hxy])
  have hdouble : ∑ x ∈ U, c x = ∑ v ∈ S, (G.neighborFinset v ∩ U).card := by
    have hl : ∀ x : V, c x = ∑ v ∈ S, if G.Adj x v then 1 else 0 := fun x ↦ by
      dsimp only [c]
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [G.mem_neighborFinset, and_comm]
    have hr : ∀ v : V, (G.neighborFinset v ∩ U).card = ∑ x ∈ U, if G.Adj x v then 1 else 0 :=
      fun v ↦ by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext x; simp [G.mem_neighborFinset, G.adj_comm, and_comm]
    simp_rw [hl, hr]
    exact Finset.sum_comm
  have hr_le : ∑ v ∈ S, (G.neighborFinset v ∩ U).card ≤ 2 * S.card := by
    calc ∑ v ∈ S, (G.neighborFinset v ∩ U).card
        ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ ↦
          (Finset.card_le_card Finset.inter_subset_left).trans
            ((G.card_neighborFinset_eq_degree v).le.trans (hdeg v))
      _ = 2 * S.card := by simp [Finset.sum_const, mul_comm]
  have hl_ge : U₁.card + 2 * U₂.card ≤ ∑ x ∈ U, c x := by
    have hsub12 : Disjoint U₁ U₂ := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by omega
    have hsubU : U₁ ∪ U₂ ⊆ U := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    calc U₁.card + 2 * U₂.card
        = (∑ _x ∈ U₁, 1) + (∑ _x ∈ U₂, 2) := by simp [Finset.sum_const, mul_comm]
      _ ≤ (∑ x ∈ U₁, c x) + (∑ x ∈ U₂, c x) :=
          add_le_add (Finset.sum_le_sum fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])
            (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2)
      _ = ∑ x ∈ U₁ ∪ U₂, c x := (Finset.sum_union hsub12).symm
      _ ≤ ∑ x ∈ U, c x := Finset.sum_le_sum_of_subset hsubU
  have hpart_all := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) S
  simp only [Finset.univ_inter, Finset.card_univ] at hpart_all
  change U.card + S.card = Fintype.card V at hpart_all
  omega

private lemma cycleGraph_degree_le_two (n : ℕ) (v : Fin n) : (cycleGraph n).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_contra hlt
  have h2lt : 2 < ((cycleGraph n).neighborFinset v).card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
  rw [mem_neighborFinset] at ha hb hc
  rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj ha hb hc with rfl | rfl | rfl <;> contradiction

private lemma pathGraph_degree_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  have hsub : (pathGraph n).neighborFinset v ⊆ (cycleGraph n).neighborFinset v := fun w hw ↦ by
    rw [mem_neighborFinset] at hw ⊢
    exact pathGraph_le_cycleGraph hw
  calc (pathGraph n).degree v
      = ((pathGraph n).neighborFinset v).card := (card_neighborFinset_eq_degree _ v).symm
    _ ≤ ((cycleGraph n).neighborFinset v).card := Finset.card_le_card hsub
    _ = (cycleGraph n).degree v := card_neighborFinset_eq_degree _ v
    _ ≤ 2 := cycleGraph_degree_le_two n v

private def pathResolvingPred (n i : ℕ) : Bool :=
  if n % 5 = 3 ∧ i + 1 = n then true
  else if n % 5 = 3 ∧ i + 2 = n then false
  else i % 5 = 1 ∨ i % 5 = 3

private def pathResolvingSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ pathResolvingPred n i.val = true

private lemma mem_pathResolvingSet {n : ℕ} {i : Fin n} :
    i ∈ pathResolvingSet n ↔ pathResolvingPred n i.val = true := by
  simp [pathResolvingSet]

private lemma card_pathResolvingSet (n : ℕ) :
    (pathResolvingSet n).card = (2 * n + 2) / 5 := by
  let p : ℕ → Bool := fun i ↦ decide (i % 5 = 1 ∨ i % 5 = 3)
  let R (m : ℕ) : Finset ℕ := (Finset.range m).filter fun i ↦ p i = true
  have hR : ∀ m : ℕ, (R m).card = 2 * (m / 5) +
      if m % 5 = 0 ∨ m % 5 = 1 then 0 else if m % 5 = 2 ∨ m % 5 = 3 then 1 else 2 := by
    intro m
    induction m with
    | zero => simp [R]
    | succ m ih =>
      have hstep : R (m + 1) = if p m = true then insert m (R m) else R m := by
        dsimp only [R]
        rw [Finset.range_add_one, Finset.filter_insert]
      have hnot : m ∉ R m := fun h ↦ by
        simp only [R, Finset.mem_filter, Finset.mem_range] at h; omega
      have hcard : (R (m + 1)).card =
          (R m).card + if m % 5 = 1 ∨ m % 5 = 3 then 1 else 0 := by
        rw [hstep]
        by_cases hm : m % 5 = 1 ∨ m % 5 = 3
        · have hpm : p m = true := decide_eq_true hm
          simp only [hpm, ↓reduceIte, hm, Finset.card_insert_of_notMem hnot]
        · have hpm : p m = false := decide_eq_false hm
          simp only [hpm, Bool.false_eq_true, ↓reduceIte, hm, add_zero]
      rw [hcard, ih]
      obtain ⟨q, r, hqr, hr⟩ : ∃ q r : ℕ, m = 5 * q + r ∧ r < 5 :=
        ⟨m / 5, m % 5, (Nat.div_add_mod m 5).symm, Nat.mod_lt m (by decide)⟩
      subst hqr
      have hdiv_r : (5 * q + r) / 5 = q := by
        rw [Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt hr, add_zero]
      have hmod_r : (5 * q + r) % 5 = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl
      · simp [show (5 * q + 0 + 1) / 5 = q by omega, show (5 * q + 0 + 1) % 5 = 1 by omega]
      · simp [hdiv_r, hmod_r, show (5 * q + 1 + 1) / 5 = q by omega,
          show (5 * q + 1 + 1) % 5 = 2 by omega]
      · simp [hdiv_r, hmod_r, show (5 * q + 2 + 1) / 5 = q by omega,
          show (5 * q + 2 + 1) % 5 = 3 by omega]
      · simp [hdiv_r, hmod_r, show (5 * q + 3 + 1) / 5 = q by omega,
          show (5 * q + 3 + 1) % 5 = 4 by omega]
      · simp [hdiv_r, hmod_r, show (5 * q + 4 + 1) / 5 = q + 1 by omega,
          show (5 * q + 4 + 1) % 5 = 0 by omega]
        omega
  let Sbase (m : ℕ) : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ p i.val = true
  have hSbase : ∀ m : ℕ, (Sbase m).card = (R m).card := fun m ↦ by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ?_)
    · simp only [Sbase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [R, hi, i.isLt]
    · simp only [R, Finset.mem_filter, Finset.mem_range] at ha
      exact ⟨⟨a, ha.1⟩, by simp [Sbase, ha.2], rfl⟩
  have hdiv_mod : ∀ k : ℕ, (2 * k + 2) / 5 = 2 * (k / 5) +
      if k % 5 = 0 ∨ k % 5 = 1 then 0 else if k % 5 = 2 ∨ k % 5 = 3 then 1 else 2 := by
    intro k
    obtain ⟨q, r, hqr, hr⟩ : ∃ q r : ℕ, k = 5 * q + r ∧ r < 5 :=
      ⟨k / 5, k % 5, (Nat.div_add_mod k 5).symm, Nat.mod_lt k (by decide)⟩
    subst hqr
    have hdiv_r : (5 * q + r) / 5 = q := by
      rw [Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt hr, add_zero]
    have hmod_r : (5 * q + r) % 5 = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv2 : (2 * (5 * q + r) + 2) / 5 = 2 * q + (2 * r + 2) / 5 := by
      rw [show 2 * (5 * q + r) + 2 = 5 * (2 * q) + (2 * r + 2) by ring,
        Nat.mul_add_div (by decide : 0 < 5)]
    rw [hdiv2]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp [hdiv_r, hmod_r]
  by_cases hm3 : n % 5 = 3
  · have hn3 : 3 ≤ n := by omega
    let a : Fin n := ⟨n - 1, by omega⟩
    let b : Fin n := ⟨n - 2, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
    have ha_pred : pathResolvingPred n a.val = true := by
      simp [pathResolvingPred, hm3, a, show n - 1 + 1 = n by omega]
    have hb_pred : pathResolvingPred n b.val = false := by
      simp [pathResolvingPred, hm3, b]; omega
    have hb_base : b ∈ Sbase n := by
      simp only [Sbase, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_true_eq, b]
      omega
    have ha_nbase : a ∉ Sbase n := by
      simp only [Sbase, Finset.mem_filter, Finset.mem_univ, true_and, p, decide_eq_true_eq, a]
      omega
    have hset : pathResolvingSet n = insert a ((Sbase n).erase b) := by
      ext i
      rw [mem_pathResolvingSet, Finset.mem_insert, Finset.mem_erase]
      by_cases hia : i = a
      · subst hia; simp [ha_pred]
      · by_cases hib : i = b
        · subst hib; simp [hb_pred, hab.symm]
        · have hi1 : i.val + 1 ≠ n := fun h ↦ hia (Fin.ext (by dsimp [a]; omega))
          have hi2 : i.val + 2 ≠ n := fun h ↦ hib (Fin.ext (by dsimp [b]; omega))
          simp [pathResolvingPred, Sbase, p, hia, hib, hi1, hi2]
    rw [hset, Finset.card_insert_of_notMem (fun h ↦ ha_nbase (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hb_base, hSbase n, hR n, hdiv_mod n]
  · have hset : pathResolvingSet n = Sbase n := by
      ext i
      simp [mem_pathResolvingSet, pathResolvingPred, hm3, Sbase, p]
    rw [hset, hSbase n, hR n, hdiv_mod n]

private lemma pathResolvingSet_resolves_of_five_le {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hle : pathGraph n ≤ G) (hle_c : G ≤ cycleGraph n) :
    G.IsAdjacencyResolvingSet (pathResolvingSet n : Set (Fin n)) := by
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hval1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have hval2 : (2 : Fin n).val = 2 :=
    (Fin.val_ofNat n 2).trans (Nat.mod_eq_of_lt (by omega))
  have h2eq : (2 : Fin n) = 1 + 1 :=
    Fin.ext (by rw [hval2, Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)])
  have hnot_adj_step : ∀ s : Fin n, ¬ (cycleGraph n).Adj (s - 2) (s + 1) := fun s h ↦ by
    have h12 : (2 : Fin n) ≠ 0 := fun hz ↦ by
      have hv := congrArg Fin.val hz; rw [hval2, Fin.val_zero] at hv; omega
    have h14 : (2 : Fin n) + 2 ≠ 0 := fun hz ↦ by
      have hv := congrArg Fin.val hz
      rw [Fin.val_add, hval2, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv; omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
    · apply h12
      have hss : s - 2 = s := add_right_cancel h1.symm
      have hs2 : s = s + 2 := calc s = (s - 2) + 2 := (sub_add_cancel s 2).symm
        _ = s + 2 := by rw [hss]
      calc (2 : Fin n) = (s + 2) - s := by abel
        _ = s - s := by rw [← hs2]
        _ = 0 := sub_self s
    · apply h14
      have hs4 : s = s + (2 + 2) := by
        calc s = (s - 2) + 2 := (sub_add_cancel s 2).symm
          _ = ((s + 1) + 1) + 2 := by rw [h1]
          _ = s + (2 + 2) := by rw [h2eq]; abel
      calc (2 : Fin n) + 2 = (s + (2 + 2)) - s := by abel
        _ = s - s := by rw [← hs4]
        _ = 0 := sub_self s
  have h_adj_succ : ∀ a : Fin n, a.val + 1 < n → G.Adj a (a + 1) := fun a ha ↦ by
    apply hle
    rw [pathGraph_adj]
    left
    rw [Fin.val_add, hval1, Nat.mod_eq_of_lt ha]
  have h_adj_pred : ∀ a : Fin n, 1 ≤ a.val → G.Adj a (a - 1) := fun a ha ↦ by
    apply hle
    rw [pathGraph_adj]
    right
    have hval : (a - 1).val = a.val - 1 := by
      rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, hval1]; exact ha), hval1]
    omega
  have h_one_mem : (1 : Fin n) ∈ pathResolvingSet n := by
    simp only [mem_pathResolvingSet, pathResolvingPred, hval1]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    decide
  rw [isAdjacencyResolvingSet_iff_adj_sdiff]
  intro x y hx hy hxy
  by_contra heq
  push Not at heq
  have h_has_nbr : ∀ z : Fin n, z ∉ pathResolvingSet n → z.val ≠ 5 * (n / 5) →
      ∃ s ∈ pathResolvingSet n, G.Adj s z := by
    intro z hz hzne
    rw [mem_pathResolvingSet] at hz
    have hmod5 : z.val % 5 = 0 ∨ z.val % 5 = 1 ∨ z.val % 5 = 2 ∨ z.val % 5 = 3 ∨
        z.val % 5 = 4 := by omega
    rcases hmod5 with hm | hm | hm | hm | hm
    · have hlt : z.val + 5 ≤ n := by omega
      refine ⟨z + 1, ?_, (h_adj_succ z (by omega)).symm⟩
      have hv : (z + 1).val = z.val + 1 := by
        rw [Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)]
      simp only [mem_pathResolvingSet, pathResolvingPred, hv]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
      simp; omega
    · have hm3 : n % 5 = 3 ∧ z.val + 2 = n := by
        simp only [pathResolvingPred, hm, true_or, decide_true] at hz
        split_ifs at hz with h1 h2
        · exfalso; omega
        · exact h2
        · simp at hz
      refine ⟨z + 1, ?_, (h_adj_succ z (by omega)).symm⟩
      have hv : (z + 1).val = z.val + 1 := by
        rw [Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)]
      simp [mem_pathResolvingSet, pathResolvingPred, hv, hm3.1, hm3.2]
    · refine ⟨z - 1, ?_, (h_adj_pred z (by omega)).symm⟩
      have hv : (z - 1).val = z.val - 1 := by
        rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, hval1]; omega), hval1]
      have hnot3 : ¬ (n % 5 = 3 ∧ (z.val - 1) + 2 = n) := by
        intro ⟨h1, h2⟩
        simp only [pathResolvingPred, h1, true_and] at hz
        have h1' : z.val + 1 = n := by omega
        simp [h1'] at hz
      simp only [mem_pathResolvingSet, pathResolvingPred, hv]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot3 h))]
      simp; omega
    · exfalso
      simp only [pathResolvingPred, hm, or_true, decide_true] at hz
      split_ifs at hz with h1 h2
      · simp at hz
      · omega
      · simp at hz
    · refine ⟨z - 1, ?_, (h_adj_pred z (by omega)).symm⟩
      have hv : (z - 1).val = z.val - 1 := by
        rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, hval1]; omega), hval1]
      simp only [mem_pathResolvingSet, pathResolvingPred, hv]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
      simp; omega
  obtain ⟨s, hsS, hsx, hsy⟩ : ∃ s ∈ pathResolvingSet n, G.Adj s x ∧ G.Adj s y := by
    by_cases hx0 : x.val = 5 * (n / 5)
    · have hy0 : y.val ≠ 5 * (n / 5) := fun h ↦ hxy (Fin.ext (hx0.trans h.symm))
      obtain ⟨s, hsS, hsy⟩ := h_has_nbr y hy hy0
      exact ⟨s, hsS, (heq s hsS).mpr hsy, hsy⟩
    · obtain ⟨s, hsS, hsx⟩ := h_has_nbr x hx hx0
      exact ⟨s, hsS, hsx, (heq s hsS).mp hsx⟩
  have hcx : (cycleGraph n).Adj s x := hle_c hsx
  have hcy : (cycleGraph n).Adj s y := hle_c hsy
  have hpair : (x = s - 1 ∧ y = s + 1) ∨ (y = s - 1 ∧ x = s + 1) := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcx with hx1 | hx1 <;>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcy with hy1 | hy1
    · exact (hxy (hx1.trans hy1.symm)).elim
    · right; exact ⟨by rw [hy1, add_sub_cancel_right], hx1⟩
    · left; exact ⟨by rw [hx1, add_sub_cancel_right], hy1⟩
    · exact (hxy (add_right_cancel (hx1.symm.trans hy1))).elim
  wlog hxy_ord : x = s - 1 ∧ y = s + 1 generalizing x y
  · exact this (x := y) (y := x) hy hx hxy.symm (fun v hv ↦ (heq v hv).symm) hsy hsx
      hcy hcx hpair.symm (hpair.resolve_left hxy_ord)
  obtain ⟨rfl, rfl⟩ := hxy_ord
  rw [mem_pathResolvingSet] at hsS
  simp only [pathResolvingPred] at hsS
  split_ifs at hsS with hlast hpen
  · have hn8 : 8 ≤ n := by omega
    have h0_eq : s + 1 = 0 := by
      ext; rw [Fin.val_add, hval1, hlast.2, Nat.mod_self, Fin.val_zero]
    have hadj1 : G.Adj 1 (s + 1) := by
      rw [h0_eq, ← zero_add (1 : Fin n)]
      exact (h_adj_succ 0 (by rw [Fin.val_zero]; omega)).symm
    have hnadj1 : ¬ (cycleGraph n).Adj 1 (s - 1) := fun h ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
      · have hv := congrArg Fin.val h1
        have hs1 : (s - 1).val = n - 2 := by
          rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, hval1]; omega), hval1]; omega
        rw [hs1, Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [sub_add_cancel] at h1
        have hv := congrArg Fin.val h1
        rw [hval1] at hv
        omega
    exact hnadj1 (hle_c ((heq 1 h_one_mem).mpr hadj1))
  · simp only [decide_eq_true_eq] at hsS
    rcases hsS with hs1 | hs3
    · by_cases hslast : s.val + 1 = n
      · have hn6 : 6 ≤ n := by omega
        have h0_eq : s + 1 = 0 := by
          ext; rw [Fin.val_add, hval1, hslast, Nat.mod_self, Fin.val_zero]
        have hadj1 : G.Adj 1 (s + 1) := by
          rw [h0_eq, ← zero_add (1 : Fin n)]
          exact (h_adj_succ 0 (by rw [Fin.val_zero]; omega)).symm
        have hnadj1 : ¬ (cycleGraph n).Adj 1 (s - 1) := fun h ↦ by
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
          · have hv := congrArg Fin.val h1
            have hs1' : (s - 1).val = n - 2 := by
              rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, hval1]; omega), hval1]; omega
            rw [hs1', Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · rw [sub_add_cancel] at h1
            have hv := congrArg Fin.val h1
            rw [hval1] at hv
            omega
        exact hnadj1 (hle_c ((heq 1 h_one_mem).mpr hadj1))
      · have hs2lt : s.val + 2 < n := by
          by_contra hge
          have heq2 : s.val + 2 = n := by omega
          exact hpen ⟨by omega, heq2⟩
        have hs2_mem : s + 2 ∈ pathResolvingSet n := by
          have hv : (s + 2).val = s.val + 2 := by
            rw [Fin.val_add, hval2, Nat.mod_eq_of_lt hs2lt]
          simp only [mem_pathResolvingSet, pathResolvingPred, hv]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
          simp; omega
        have hadj2 : G.Adj (s + 2) (s + 1) := by
          have hs1_eq : (s + 1) + 1 = s + 2 := by rw [add_assoc, ← h2eq]
          rw [← hs1_eq]
          refine (h_adj_succ (s + 1) ?_).symm
          rw [Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)]
          exact hs2lt
        have hnadj2 : ¬ (cycleGraph n).Adj (s + 2) (s - 1) := by
          intro h
          refine hnot_adj_step (s + 1) ?_
          have h' : (cycleGraph n).Adj (s - 1) (s + 2) := h.symm
          rwa [show s + 1 - 2 = s - 1 by rw [h2eq]; abel,
            show s + 1 + 1 = s + 2 by rw [add_assoc, ← h2eq]]
        exact hnadj2 (hle_c ((heq (s + 2) hs2_mem).mpr hadj2))
    · have hs2_mem : s - 2 ∈ pathResolvingSet n := by
        have hv : (s - 2).val = s.val - 2 := by
          rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, hval2]; omega), hval2]
        simp only [mem_pathResolvingSet, pathResolvingPred, hv]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
        simp; omega
      have hadj2 : G.Adj (s - 2) (s - 1) := by
        have hs1_eq : (s - 2) + 1 = s - 1 := by rw [h2eq]; abel
        rw [← hs1_eq]
        refine h_adj_succ (s - 2) ?_
        rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def, hval2]; omega), hval2]
        omega
      have hnadj2 : ¬ (cycleGraph n).Adj (s - 2) (s + 1) := hnot_adj_step s
      exact hnadj2 (hle_c ((heq (s - 2) hs2_mem).mp hadj2))

/-- For every `n : ℕ`, `(pathGraph n).adjacencyDim = (2 * n + 2) / 5`. -/
theorem adjacencyDim_pathGraph (n : ℕ) : (pathGraph n).adjacencyDim = (2 * n + 2) / 5 := by
  refine le_antisymm ?_ ?_
  · have hres : (pathGraph n).IsAdjacencyResolvingSet (pathResolvingSet n : Set (Fin n)) := by
      rcases lt_or_ge n 5 with hn | hn
      · interval_cases n
        · intro x; exact x.elim0
        · intro x y hxy; exact (hxy (Subsingleton.elim x y)).elim
        · rw [isAdjacencyResolvingSet_iff_adj_sdiff]; decide
        · rw [isAdjacencyResolvingSet_iff_adj_sdiff]; decide
        · rw [isAdjacencyResolvingSet_iff_adj_sdiff]; decide
      · exact pathResolvingSet_resolves_of_five_le hn le_rfl pathGraph_le_cycleGraph
    exact (adjacencyDim_le_of_isAdjacencyResolvingSet hres).trans_eq (card_pathResolvingSet n)
  · obtain ⟨S, hcard, hS⟩ := (pathGraph n).exists_finset_card_eq_adjacencyDim
    simpa [hcard, Fintype.card_fin] using
      two_mul_card_le_of_degree_le_two (pathGraph_degree_le_two n) hS

/-- For every `n ≥ 4`, `(cycleGraph n).adjacencyDim = (2 * n + 2) / 5`. -/
theorem adjacencyDim_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).adjacencyDim = (2 * n + 2) / 5 := by
  classical
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hn with rfl | hn5
    · have hres :
          (cycleGraph 4).IsAdjacencyResolvingSet (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
        rw [isAdjacencyResolvingSet_iff_adj_sdiff]; decide
      exact (adjacencyDim_le_of_isAdjacencyResolvingSet hres).trans_eq (by decide)
    · have hres := pathResolvingSet_resolves_of_five_le hn5 pathGraph_le_cycleGraph le_rfl
      exact (adjacencyDim_le_of_isAdjacencyResolvingSet hres).trans_eq (card_pathResolvingSet n)
  · obtain ⟨S, hcard, hS⟩ := (cycleGraph n).exists_finset_card_eq_adjacencyDim
    simpa [hcard, Fintype.card_fin] using
      two_mul_card_le_of_degree_le_two (cycleGraph_degree_le_two n) hS

/-- A finite simple graph on at least `2` vertices has adjacency dimension `1` if and only if it is
isomorphic to `P_2`, `P_3`, or the complement of `P_2` or `P_3`. -/
theorem adjacencyDim_eq_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    G.adjacencyDim = 1 ↔
      Nonempty (G ≃g pathGraph 2) ∨ Nonempty (G ≃g pathGraph 3) ∨
        Nonempty (Gᶜ ≃g pathGraph 2) ∨ Nonempty (Gᶜ ≃g pathGraph 3) := by
  classical
  constructor
  · intro hdim
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_adjacencyDim
    rw [hdim] at hcard
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
    have hle3 : Fintype.card V ≤ 3 := by
      simpa using card_le_add_two_pow_of_isAdjacencyResolvingSet hS
    rcases (by omega : Fintype.card V = 2 ∨ Fintype.card V = 3) with h2 | h3
    · have herase : (Finset.univ.erase u : Finset V).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h2]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp herase
      have huv : u ≠ v := by
        have hmem : v ∈ Finset.univ.erase u := hv ▸ Finset.mem_singleton_self v
        exact (Finset.mem_erase.mp hmem).1.symm
      have hall : ∀ x : V, x = u ∨ x = v := fun x ↦ by
        by_cases hxu : x = u
        · exact Or.inl hxu
        · right
          have hmem : x ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩
          rw [hv, Finset.mem_singleton] at hmem; exact hmem
      by_cases hadj : G.Adj u v
      · exact Or.inl ⟨(isoPathTwoOfAdj huv hall hadj).symm⟩
      · right; right; left
        exact ⟨(isoPathTwoOfAdj (G := Gᶜ) huv hall (by simp [huv, hadj])).symm⟩
    · have herase : (Finset.univ.erase u : Finset V).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h3]
      obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp herase
      have hau : u ≠ a :=
        (Finset.mem_erase.mp (hab_eq.symm ▸ Finset.mem_insert_self a {b})).1.symm
      have hbu : u ≠ b := (Finset.mem_erase.mp
        (hab_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1.symm
      have hdiff := (isAdjacencyResolvingSet_iff_adj_sdiff G ({u} : Set V)).mp
        (by simpa using hS) (by simp [hau.symm]) (by simp [hbu.symm]) hab
      obtain ⟨z, hz, hzdiff⟩ := hdiff
      have hzu : z = u := Set.mem_singleton_iff.mp hz
      rw [hzu] at hzdiff
      obtain ⟨v, w, huv, hvw, huw, hall, huv_adj, huw_nadj⟩ :
          ∃ v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ (∀ x : V, x = u ∨ x = v ∨ x = w) ∧
            G.Adj u v ∧ ¬ G.Adj u w := by
        have hall_ab : ∀ x : V, x = u ∨ x = a ∨ x = b := fun x ↦ by
          by_cases hxu : x = u
          · exact Or.inl hxu
          · right
            have hmem : x ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩
            rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem
        by_cases ha_adj : G.Adj u a
        · exact ⟨a, b, hau, hab, hbu, hall_ab, ha_adj,
            fun hb_adj ↦ hzdiff (iff_of_true ha_adj hb_adj)⟩
        · have hb_adj : G.Adj u b := by
            by_contra hb; exact hzdiff (iff_of_false ha_adj hb)
          exact ⟨b, a, hbu, hab.symm, hau,
            fun x ↦ by rcases hall_ab x with rfl | rfl | rfl <;> tauto, hb_adj, ha_adj⟩
      by_cases hvw_adj : G.Adj v w
      · right; left
        exact ⟨(isoPathThreeOfAdj huv hvw huw hall huv_adj hvw_adj huw_nadj).symm⟩
      · right; right; right
        exact ⟨(isoPathThreeOfAdj (G := Gᶜ) huw hvw.symm huv
          (fun x ↦ by rcases hall x with rfl | rfl | rfl <;> tauto)
          ⟨huw, huw_nadj⟩ ⟨hvw.symm, fun h ↦ hvw_adj h.symm⟩ (fun h ↦ h.2 huv_adj)).symm⟩
  · intro h
    rcases h with h1 | h2 | h3 | h4
    · obtain ⟨f⟩ := h1; rw [f.adjacencyDim_eq, adjacencyDim_pathGraph]
    · obtain ⟨f⟩ := h2; rw [f.adjacencyDim_eq, adjacencyDim_pathGraph]
    · obtain ⟨f⟩ := h3; rw [← G.adjacencyDim_compl, f.adjacencyDim_eq, adjacencyDim_pathGraph]
    · obtain ⟨f⟩ := h4; rw [← G.adjacencyDim_compl, f.adjacencyDim_eq, adjacencyDim_pathGraph]

end PathsAndCycles

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact adjacency dimension of `pathGraph 4` (`P_4`). -/
theorem adjacencyDim_pathGraph_four : (pathGraph 4).adjacencyDim = 2 := by
  rw [adjacencyDim_pathGraph]

/-- Exact metric dimension of `pathGraph 4` (`P_4`), separating `metricDim` from `adjacencyDim`. -/
theorem metricDim_pathGraph_four : (pathGraph 4).metricDim = 1 := by
  refine le_antisymm ?_ (one_le_metricDim_of_nontrivial _)
  have hgen : (pathGraph 4).IsMetricGenerator (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [(connected_pathGraph.mpr (by decide)).isMetricGenerator_iff_dist]
    intro x y hxy
    refine ⟨0, by simp, ?_⟩
    rw [dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist]
    fin_cases x <;> fin_cases y <;> simp_all [Nat.dist]
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (by decide)

/-- Exact adjacency dimension of `cycleGraph 5` (`C_5`). -/
theorem adjacencyDim_cycleGraph_five : (cycleGraph 5).adjacencyDim = 2 := by
  rw [adjacencyDim_cycleGraph (by decide)]

/-- Exact adjacency dimension of `pathGraph 1` (`P_1`), witnessing the `2 ≤ Fintype.card V` guard in
`SimpleGraph.adjacencyDim_eq_one_iff`. -/
theorem adjacencyDim_pathGraph_one : (pathGraph 1).adjacencyDim = 0 := by
  rw [adjacencyDim_pathGraph]

/-- On `starGraph (0 : Fin 4)` (`K_{1,3}`, diameter `2`), adjacency dimension and metric dimension
both equal `2`. -/
theorem starGraph_fin_four_adjacency_witness :
    (starGraph (0 : Fin 4)).adjacencyDim = 2 ∧ (starGraph (0 : Fin 4)).metricDim = 2 := by
  have hed : (starGraph (0 : Fin 4)).ediam ≤ 2 := by
    rw [ediam_le_iff]
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · simp
    · by_cases hu0 : u = 0
      · subst hu0; rw [edist_eq_one_iff_adj.mpr (starGraph_center_adj huv)]; decide
      · by_cases hv0 : v = 0
        · subst hv0; rw [edist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hu0))]; decide
        · calc (starGraph (0 : Fin 4)).edist u v
              ≤ (starGraph (0 : Fin 4)).edist u 0 + (starGraph (0 : Fin 4)).edist 0 v :=
                (starGraph (0 : Fin 4)).edist_triangle
            _ = 1 + 1 := by
                rw [edist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hu0)),
                  edist_eq_one_iff_adj.mpr (starGraph_center_adj (Ne.symm hv0))]
            _ = 2 := by decide
  rw [adjacencyDim_eq_metricDim_of_ediam_le_two hed]
  exact ⟨metricDim_starGraph_fin_four, metricDim_starGraph_fin_four⟩

end Witnesses

end SimpleGraph
