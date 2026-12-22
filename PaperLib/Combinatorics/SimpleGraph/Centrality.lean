module

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Betweenness
public import PaperLib.Combinatorics.SimpleGraph.MeanDistance
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.TravelGroupoid.Existence

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.Centrality.Distance
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Centralities, Subset Mean Distance, and Geodesic Stress Counting

This module defines canonical graph-theoretic centrality measures and metric averaging primitives
on `SimpleGraph V`, extending `SimpleGraph.meanDist`
(`PaperLib.Combinatorics.SimpleGraph.MeanDistance`), `SimpleGraph.unnormalizedClosenessCentrality`
(`PaperLib.Combinatorics.SimpleGraph.Centrality.Distance`), `SimpleGraph.geodesicWalksFinset` /
`SimpleGraph.shortestPathCount` / `SimpleGraph.shortestPathThroughCount`
(`PaperLib.Combinatorics.SimpleGraph.Centrality.Betweenness`), `SimpleGraph.Walk.IsGeodesic`
(`PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal`), `SimpleGraph.IsGeodetic`
(`PaperLib.Combinatorics.TravelGroupoid.Existence`), and `SimpleGraph.IsPendant`
(`PaperLib.Combinatorics.SimpleGraph.PendantPruning`):

1. **Ambient subset mean distance (`SimpleGraph.subsetMeanDist`)**: the average ambient
   shortest-path distance over all distinct ordered pairs in a vertex subset `S : Finset V`,
   together with equivalences with `meanDist` and `offDiag` sums, nonnegativity, boundary lemmas,
   and isomorphism invariance.
2. **Closeness centrality and radiality (`SimpleGraph.closenessCentrality`,
   `SimpleGraph.radiality`)**: normalized inverse total distance (factored onto
   `SimpleGraph.unnormalizedClosenessCentrality`) and diameter-complement radiality without
   spurious `[DecidableEq V]` binders, `[0, 1]` and `[0, diam]` bounds on connected graphs,
   isomorphism equivariance, and complete-graph evaluations.
3. **Geodesic path counting and stress centrality (`SimpleGraph.geodesicCount`,
   `SimpleGraph.geodesicCountThrough`, `SimpleGraph.stressCentrality`,
   `SimpleGraph.pendantCount`)**: geodesic counts and intermediate counts factored onto
   `PaperLib.Combinatorics.SimpleGraph.Centrality.Betweenness`, uniqueness on geodetic graphs,
   stress centrality `Str(i)`, vanishing on pendant vertices and complete graphs, star-graph
   evaluations, and `[Nontrivial]` witnesses.

## Main declarations

* `SimpleGraph.subsetMeanDist`, `SimpleGraph.subsetMeanDist_def`,
  `SimpleGraph.subsetMeanDist_univ_eq_meanDist`, `SimpleGraph.Iso.subsetMeanDist_eq`.
* `SimpleGraph.closenessCentrality`, `SimpleGraph.closenessCentrality_def`,
  `SimpleGraph.Connected.closenessCentrality_le_one`, `SimpleGraph.Iso.closenessCentrality_eq`.
* `SimpleGraph.radiality`, `SimpleGraph.radiality_def`, `SimpleGraph.Connected.radiality_nonneg`,
  `SimpleGraph.Connected.radiality_le_diam`, `SimpleGraph.Iso.radiality_eq`.
* `SimpleGraph.geodesicCount`, `SimpleGraph.geodesicCountThrough`,
  `SimpleGraph.stressCentrality`, `SimpleGraph.pendantCount`,
  `SimpleGraph.IsGeodetic.geodesicCount_eq_one`,
  `SimpleGraph.IsGeodetic.geodesicCountThrough_eq_one_iff_dist`,
  `SimpleGraph.IsPendant.stressCentrality_eq_zero`,
  `SimpleGraph.stressCentrality_starGraph_center`.

## References

* Mikhail Tuzhilin, *Relations between average shortest path length and another centralities in
  graphs*, arXiv:2412.03601 (2024) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Ambient Subset Mean Distance and Vertex-Deletion Monotonicity -/

section SubsetMeanDist

variable {V W : Type*}

/-- The average ambient shortest-path distance of a finite vertex subset `S : Finset V` with
respect to the ambient graph metric `G.dist`, defaulting to `0` when `S.card ≤ 1`. -/
noncomputable def subsetMeanDist (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ)) / ((S.card : ℝ) * ((S.card : ℝ) - 1))

/-- Definitional unfolding of `SimpleGraph.subsetMeanDist`. -/
theorem subsetMeanDist_def (G : SimpleGraph V) (S : Finset V) :
    G.subsetMeanDist S =
      (∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ)) / ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by rfl

private lemma card_mul_card_sub_one_nonneg' (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith only [hm]

/-- On `S.card ≤ 1`, the ambient subset mean distance vanishes. -/
theorem subsetMeanDist_of_card_le_one {G : SimpleGraph V} {S : Finset V} (hS : S.card ≤ 1) :
    G.subsetMeanDist S = 0 := by
  rw [subsetMeanDist_def]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · simp [h0]
  · simp [h1]

@[simp]
theorem subsetMeanDist_empty (G : SimpleGraph V) : G.subsetMeanDist ∅ = 0 :=
  G.subsetMeanDist_of_card_le_one (by simp)

@[simp]
theorem subsetMeanDist_singleton (G : SimpleGraph V) (v : V) : G.subsetMeanDist {v} = 0 :=
  G.subsetMeanDist_of_card_le_one (by simp)

/-- On `Finset.univ`, `G.subsetMeanDist Finset.univ` coincides with `G.meanDist`. -/
@[simp]
theorem subsetMeanDist_univ_eq_meanDist [Fintype V] (G : SimpleGraph V) :
    G.subsetMeanDist Finset.univ = G.meanDist := by
  rw [subsetMeanDist_def, meanDist_eq_sum_univ_div, Finset.card_univ]

/-- The ambient subset mean distance is always nonnegative. -/
theorem subsetMeanDist_nonneg (G : SimpleGraph V) (S : Finset V) :
    0 ≤ G.subsetMeanDist S := by
  rw [subsetMeanDist_def]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (card_mul_card_sub_one_nonneg' S.card)

/-- Off-diagonal sum characterization of `SimpleGraph.subsetMeanDist`. -/
theorem subsetMeanDist_eq_sum_offDiag_div (G : SimpleGraph V) (S : Finset V) :
    G.subsetMeanDist S =
      (∑ p ∈ S.offDiag, (G.dist p.1 p.2 : ℝ)) / ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  classical
  have hoff : S.offDiag = (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2) := by
    ext p; simp [and_assoc]
  have hsum : ∑ p ∈ S.offDiag, (G.dist p.1 p.2 : ℝ) = ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) := by
    rw [hoff, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v <;> simp [huv]
  rw [subsetMeanDist_def, hsum]

/-- Graph isomorphisms preserve `SimpleGraph.subsetMeanDist`. -/
theorem Iso.subsetMeanDist_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Finset V) : H.subsetMeanDist (S.map e.toEquiv.toEmbedding) = G.subsetMeanDist S := by
  rw [subsetMeanDist_def, subsetMeanDist_def, Finset.card_map, Finset.sum_map,
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_map _ _ _]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    congrArg Nat.cast (e.dist_eq u v)

end SubsetMeanDist

/-! ### 2. Closeness Centrality and Radiality -/

section ClosenessAndRadiality

variable {V W : Type*}

/-- The **closeness centrality** of vertex `v` in a finite simple graph `G`:
`(Fintype.card V - 1) / ∑ t : V, G.dist v t`, defaulting to `0` when the denominator vanishes. -/
noncomputable def closenessCentrality [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  ((Fintype.card V : ℝ) - 1) * G.unnormalizedClosenessCentrality v

/-- Definitional unfolding of `SimpleGraph.closenessCentrality`. -/
theorem closenessCentrality_def [Fintype V] (G : SimpleGraph V) (v : V) :
    G.closenessCentrality v = ((Fintype.card V : ℝ) - 1) / (∑ t : V, (G.dist v t : ℝ)) := by
  rw [closenessCentrality, unnormalizedClosenessCentrality_eq_inv_sum_dist, div_eq_mul_inv]

/-- Closeness centrality vanishes on a subsingleton vertex type. -/
@[simp]
theorem closenessCentrality_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (v : V) : G.closenessCentrality v = 0 := by
  have h1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun w ↦ Subsingleton.elim w v⟩
  simp [closenessCentrality, h1]

/-- Closeness centrality is always nonnegative. -/
theorem closenessCentrality_nonneg [Fintype V] (G : SimpleGraph V) (v : V) :
    0 ≤ G.closenessCentrality v := by
  have hnonempty : Nonempty V := ⟨v⟩
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_nonneg (sub_nonneg.mpr h1) (G.unnormalizedClosenessCentrality_nonneg v)

/-- In a finite connected simple graph, `G.closenessCentrality v ≤ 1`. -/
theorem Connected.closenessCentrality_le_one [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) : G.closenessCentrality v ≤ 1 := by
  classical
  rcases subsingleton_or_nontrivial V with _ | _
  · simp
  · have hden : (Fintype.card V : ℝ) - 1 ≤ ∑ t : V, (G.dist v t : ℝ) := by
      have hcard : (Fintype.card V : ℝ) - 1 = ∑ _t ∈ Finset.univ.erase v, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      have hle : ∑ _t ∈ Finset.univ.erase v, (1 : ℝ) ≤
          ∑ t ∈ Finset.univ.erase v, (G.dist v t : ℝ) :=
        Finset.sum_le_sum fun t ht ↦ by
          exact_mod_cast hG.pos_dist_of_ne (Finset.ne_of_mem_erase ht).symm
      have herase : ∑ t ∈ Finset.univ.erase v, (G.dist v t : ℝ) = ∑ t : V, (G.dist v t : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun t ↦ (G.dist v t : ℝ)) (Finset.mem_univ v),
          dist_self, Nat.cast_zero, zero_add]
      linarith
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
      linarith
    rw [closenessCentrality_def]
    exact div_le_one_of_le₀ hden (by linarith)

/-- Graph isomorphisms preserve `SimpleGraph.closenessCentrality`. -/
theorem Iso.closenessCentrality_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    H.closenessCentrality (e v) = G.closenessCentrality v := by
  rw [closenessCentrality, closenessCentrality, Fintype.card_congr e.toEquiv,
    e.unnormalizedClosenessCentrality_eq v]

/-- On a nontrivial complete graph `⊤`, closeness centrality equals `1` at every vertex. -/
@[simp]
theorem closenessCentrality_top [Fintype V] [Nontrivial V] (v : V) :
    (⊤ : SimpleGraph V).closenessCentrality v = 1 := by
  rw [closenessCentrality, unnormalizedClosenessCentrality_top,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hpos : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    linarith
  exact mul_inv_cancel₀ hpos

/-- The **radiality** of vertex `v` in a finite simple graph `G`:
`(∑ t ≠ v, (G.diam + 1 - G.dist v t)) / (Fintype.card V - 1)`, computed via full sum minus the
diagonal term `G.diam + 1` so no `[DecidableEq V]` instance is required. -/
noncomputable def radiality [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  ((∑ t : V, ((G.diam : ℝ) + 1 - (G.dist v t : ℝ))) - ((G.diam : ℝ) + 1)) /
    ((Fintype.card V : ℝ) - 1)

/-- Definitional unfolding of `SimpleGraph.radiality`. -/
theorem radiality_def [Fintype V] (G : SimpleGraph V) (v : V) :
    G.radiality v =
      ((∑ t : V, ((G.diam : ℝ) + 1 - (G.dist v t : ℝ))) - ((G.diam : ℝ) + 1)) /
        ((Fintype.card V : ℝ) - 1) := by rfl

/-- Expression of `SimpleGraph.radiality` as an average over `Finset.univ.erase v`. -/
theorem radiality_eq_sum_erase [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.radiality v =
      (∑ t ∈ Finset.univ.erase v, ((G.diam : ℝ) + 1 - (G.dist v t : ℝ))) /
        ((Fintype.card V : ℝ) - 1) := by
  rw [radiality_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), dist_self,
    Nat.cast_zero, sub_zero, add_sub_cancel_left]

/-- Radiality vanishes on a subsingleton vertex type. -/
@[simp]
theorem radiality_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) (v : V) :
    G.radiality v = 0 := by
  have h1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun w ↦ Subsingleton.elim w v⟩
  simp [radiality_def, h1]

/-- Radiality simplifies to `(G.diam + 1) - (∑ t, G.dist v t) / (|V| - 1)` whenever
`2 ≤ Fintype.card V`. -/
theorem radiality_eq_diam_add_one_sub [Fintype V] (hcard : 2 ≤ Fintype.card V) (G : SimpleGraph V)
    (v : V) :
    G.radiality v =
      ((G.diam : ℝ) + 1) - (∑ t : V, (G.dist v t : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  rw [radiality_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn1]
  ring

/-- In any finite connected graph, radiality is nonnegative. -/
theorem Connected.radiality_nonneg [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 ≤ G.radiality v := by
  classical
  rcases subsingleton_or_nontrivial V with _ | _
  · simp
  · have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
    have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
      linarith
    rw [radiality_eq_sum_erase]
    refine div_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) hn1
    have hle : (G.dist v t : ℝ) ≤ (G.diam : ℝ) := by exact_mod_cast dist_le_diam hed
    linarith

/-- In any finite connected graph, radiality is bounded above by `G.diam`. -/
theorem Connected.radiality_le_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    G.radiality v ≤ (G.diam : ℝ) := by
  classical
  rcases subsingleton_or_nontrivial V with _ | _
  · simp
  · have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
      linarith
    rw [radiality_eq_sum_erase, div_le_iff₀ hn1_pos]
    have hpt : ∀ t ∈ Finset.univ.erase v, ((G.diam : ℝ) + 1 - (G.dist v t : ℝ)) ≤ (G.diam : ℝ) :=
      fun t ht ↦ by
        have hpos : (1 : ℝ) ≤ (G.dist v t : ℝ) := by
          exact_mod_cast hG.pos_dist_of_ne (Finset.ne_of_mem_erase ht).symm
        linarith
    calc ∑ t ∈ Finset.univ.erase v, ((G.diam : ℝ) + 1 - (G.dist v t : ℝ))
        ≤ ∑ _t ∈ Finset.univ.erase v, (G.diam : ℝ) := Finset.sum_le_sum hpt
      _ = (G.diam : ℝ) * ((Fintype.card V : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_comm]

/-- Graph isomorphisms preserve `SimpleGraph.radiality`. -/
theorem Iso.radiality_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.radiality (e v) = G.radiality v := by
  have hdiam : H.diam = G.diam := by
    have hed : H.ediam = G.ediam := by
      refine le_antisymm ?_ ?_
      · rw [ediam_le_iff]; intro x y
        rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.edist_eq]
        exact edist_le_ediam
      · rw [ediam_le_iff]; intro x y
        rw [← e.edist_eq x y]
        exact edist_le_ediam
    rw [diam, diam, hed]
  rw [radiality_def, radiality_def, Fintype.card_congr e.toEquiv, hdiam]
  congr 1
  have hsum : ∑ w : W, ((G.diam : ℝ) + 1 - (H.dist (e v) w : ℝ)) =
      ∑ t : V, ((G.diam : ℝ) + 1 - (G.dist v t : ℝ)) :=
    (Fintype.sum_equiv e.toEquiv (fun t ↦ (G.diam : ℝ) + 1 - (G.dist v t : ℝ))
      (fun w ↦ (G.diam : ℝ) + 1 - (H.dist (e v) w : ℝ))
      fun t ↦ by rw [RelIso.coe_fn_toEquiv, e.dist_eq v t]).symm
  rw [hsum]

/-- On a nontrivial complete graph `⊤`, every vertex has radiality `1`. -/
@[simp]
theorem radiality_top [Fintype V] [Nontrivial V] (v : V) :
    (⊤ : SimpleGraph V).radiality v = 1 := by
  classical
  rw [radiality_eq_sum_erase, diam_top]
  have hpt : ∀ t ∈ Finset.univ.erase v,
      (((1 : ℕ) : ℝ) + 1 - ((⊤ : SimpleGraph V).dist v t : ℝ)) = 1 :=
    fun t ht ↦ by rw [dist_top_of_ne (Finset.ne_of_mem_erase ht).symm]; norm_num
  have hcard : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
    div_self hcard]

end ClosenessAndRadiality

/-! ### 3. Geodesic Path Counting, Stress Centrality, and Pendant Counts -/

section StressCentrality

variable {V W : Type*}

/-- Membership in `G.geodesicWalksFinset s t` characterizes geodesic walks from `s` to `t`. -/
@[simp, grind =]
theorem mem_geodesicWalksFinset_iff [Fintype V] (G : SimpleGraph V) {s t : V} (p : G.Walk s t) :
    p ∈ G.geodesicWalksFinset s t ↔ p.IsGeodesic :=
  (G.mem_geodesicWalksFinset_iff_length p).trans Walk.isGeodesic_iff.symm

/-- The total number `σ_{st}` of shortest paths from `s` to `t` in a finite simple graph `G`. -/
noncomputable def geodesicCount [Fintype V] (G : SimpleGraph V) (s t : V) : ℕ :=
  G.shortestPathCount s t

theorem geodesicCount_def [Fintype V] (G : SimpleGraph V) (s t : V) :
    G.geodesicCount s t = (G.geodesicWalksFinset s t).card := by
  classical
  rw [geodesicCount, shortestPathCount_apply]
  congr 1
  ext w
  rw [mem_finsetWalkLength_iff, mem_geodesicWalksFinset_iff_length]

/-- The number `σ_{st}(i)` of shortest paths from `s` to `t` passing through vertex `i`. -/
noncomputable def geodesicCountThrough [Fintype V] (G : SimpleGraph V) (s t i : V) : ℕ :=
  G.shortestPathThroughCount s t i

theorem geodesicCountThrough_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s t i : V) :
    G.geodesicCountThrough s t i =
      ((G.geodesicWalksFinset s t).filter fun p ↦ i ∈ p.support).card := by
  classical
  rw [geodesicCountThrough, shortestPathThroughCount_apply]
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_finsetWalkLength_iff, mem_geodesicWalksFinset_iff_length]

/-- For every triple `(s, t, i)`, `G.geodesicCountThrough s t i ≤ G.geodesicCount s t`. -/
theorem geodesicCountThrough_le_geodesicCount [Fintype V] (G : SimpleGraph V) (s t i : V) :
    G.geodesicCountThrough s t i ≤ G.geodesicCount s t :=
  G.shortestPathThroughCount_le s t i

/-- If `s` and `t` are reachable in `G`, then `0 < G.geodesicCount s t`. -/
theorem Reachable.geodesicCount_pos [Fintype V] {G : SimpleGraph V} {s t : V}
    (hr : G.Reachable s t) : 0 < G.geodesicCount s t :=
  (G.shortestPathCount_pos_iff s t).mpr hr

/-- In a geodetic graph `G`, there is a unique geodesic walk between every pair `(s, t)`. -/
theorem IsGeodetic.geodesicCount_eq_one [Fintype V] {G : SimpleGraph V} (hG : G.IsGeodetic)
    (s t : V) : G.geodesicCount s t = 1 := by
  rw [geodesicCount_def, Finset.card_eq_one]
  obtain ⟨p, hp, huniq⟩ := hG.2 s t
  refine ⟨p, Finset.eq_singleton_iff_unique_mem.mpr ⟨(G.mem_geodesicWalksFinset_iff p).mpr hp,
    fun q hq ↦ huniq q ((G.mem_geodesicWalksFinset_iff q).mp hq)⟩⟩

/-- In a geodetic graph `G`, `G.geodesicCountThrough s t i ≤ 1` and equals `1` iff `i` lies on the
unique geodesic walk from `s` to `t`. -/
theorem IsGeodetic.geodesicCountThrough_eq_ite [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsGeodetic) (s t i : V) :
    G.geodesicCountThrough s t i = if i ∈ (hG.2 s t).choose.support then 1 else 0 := by
  let p := (hG.2 s t).choose
  have hp : p.IsGeodesic := (hG.2 s t).choose_spec.1
  have huniq : ∀ q : G.Walk s t, q.IsGeodesic → q = p := (hG.2 s t).choose_spec.2
  have hset : G.geodesicWalksFinset s t = {p} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(G.mem_geodesicWalksFinset_iff p).mpr hp,
      fun q hq ↦ huniq q ((G.mem_geodesicWalksFinset_iff q).mp hq)⟩
  rw [geodesicCountThrough_def, hset]
  change (({p} : Finset (G.Walk s t)).filter fun q ↦ i ∈ q.support).card =
      if i ∈ p.support then 1 else 0
  by_cases hi : i ∈ p.support
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), Finset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), Finset.card_empty]

/-- In a geodetic graph `G`, `G.geodesicCountThrough s t i = 1` iff `G.dist s i + G.dist i t =
G.dist s t`. -/
theorem IsGeodetic.geodesicCountThrough_eq_one_iff_dist [Fintype V] {G : SimpleGraph V}
    (hG : G.IsGeodetic) (s t i : V) :
    G.geodesicCountThrough s t i = 1 ↔ G.dist s i + G.dist i t = G.dist s t := by
  classical
  rw [hG.geodesicCountThrough_eq_ite]
  let p := (hG.2 s t).choose
  have hp : p.length = G.dist s t := (hG.2 s t).choose_spec.1
  have hmem : i ∈ p.support ↔ G.dist s i + G.dist i t = G.dist s t := by
    constructor
    · intro hi
      have hlen : (p.takeUntil i hi).length + (p.dropUntil i hi).length = G.dist s t := by
        rw [← Walk.length_append, Walk.take_spec, hp]
      have h1 : G.dist s i ≤ (p.takeUntil i hi).length := dist_le _
      have h2 : G.dist i t ≤ (p.dropUntil i hi).length := dist_le _
      have htri : G.dist s t ≤ G.dist s i + G.dist i t := (hG.connected s i).dist_triangle_left t
      omega
    · intro hdist
      obtain ⟨q₁, hq₁⟩ := hG.connected.exists_walk_length_eq_dist s i
      obtain ⟨q₂, hq₂⟩ := hG.connected.exists_walk_length_eq_dist i t
      have hq : (q₁.append q₂).IsGeodesic := by
        rw [Walk.isGeodesic_iff, Walk.length_append, hq₁, hq₂, hdist]
      have heq : q₁.append q₂ = p := (hG.2 s t).choose_spec.2 (q₁.append q₂) hq
      rw [← heq, Walk.support_append]
      exact List.mem_append_left _ q₁.end_mem_support
  change (if i ∈ p.support then 1 else 0) = 1 ↔ _
  by_cases hi : i ∈ p.support
  · simp [hi, hmem.mp hi]
  · simp [hi, hmem.not.mp hi]

/-- The **stress centrality** `Str(i)` of vertex `i` in a finite simple graph `G`:
`∑ s, ∑ t, σ_{st}(i)` summed over all ordered pairs `(s, t)` with `s ≠ t`, `s ≠ i`, and `t ≠ i`. -/
noncomputable def stressCentrality [Fintype V] (G : SimpleGraph V) (i : V) : ℕ := by
  classical
  exact ∑ s : V, ∑ t : V, if s ≠ t ∧ s ≠ i ∧ t ≠ i then G.geodesicCountThrough s t i else 0

theorem stressCentrality_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : V) :
    G.stressCentrality i =
      ∑ s : V, ∑ t : V, if s ≠ t ∧ s ≠ i ∧ t ≠ i then G.geodesicCountThrough s t i else 0 := by
  unfold stressCentrality
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : s ≠ t ∧ s ≠ i ∧ t ≠ i <;> simp [h]

/-- Geodesic walk finsets are preserved in cardinality under graph isomorphisms. -/
theorem Iso.geodesicCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (s t : V) :
    H.geodesicCount (e s) (e t) = G.geodesicCount s t :=
  e.shortestPathCount_eq s t

/-- Geodesic counts through `i` are invariant under graph isomorphisms. -/
theorem Iso.geodesicCountThrough_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (s t i : V) :
    H.geodesicCountThrough (e s) (e t) (e i) = G.geodesicCountThrough s t i :=
  e.shortestPathThroughCount_eq s t i

/-- Graph isomorphisms preserve `SimpleGraph.stressCentrality`. -/
theorem Iso.stressCentrality_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (i : V) :
    H.stressCentrality (e i) = G.stressCentrality i := by
  classical
  rw [stressCentrality_def, stressCentrality_def]
  refine (Fintype.sum_equiv e.toEquiv
    (fun s ↦ ∑ t : V, if s ≠ t ∧ s ≠ i ∧ t ≠ i then G.geodesicCountThrough s t i else 0)
    (fun s' ↦ ∑ t' : W,
      if s' ≠ t' ∧ s' ≠ e i ∧ t' ≠ e i then H.geodesicCountThrough s' t' (e i) else 0)
    fun s ↦ Fintype.sum_equiv e.toEquiv
      (fun t ↦ if s ≠ t ∧ s ≠ i ∧ t ≠ i then G.geodesicCountThrough s t i else 0)
      (fun t' ↦
        if e s ≠ t' ∧ e s ≠ e i ∧ t' ≠ e i then H.geodesicCountThrough (e s) t' (e i) else 0)
      fun t ↦ ?_).symm
  simp only [RelIso.coe_fn_toEquiv, ne_eq, e.injective.eq_iff]
  split_ifs
  · exact (e.geodesicCountThrough_eq s t i).symm
  · rfl

/-- In a complete graph `⊤`, every vertex has stress centrality `0`. -/
@[simp]
theorem stressCentrality_top [Fintype V] (i : V) : (⊤ : SimpleGraph V).stressCentrality i = 0 := by
  classical
  rw [stressCentrality_def]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with h
  · rw [geodesicCountThrough_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hmem
    have hlen : p.length = 1 := by
      have hp' := ((⊤ : SimpleGraph V).mem_geodesicWalksFinset_iff p).mp hp
      rw [Walk.isGeodesic_iff, dist_top_of_ne h.1] at hp'
      exact hp'
    rcases p with _ | ⟨_, q⟩
    · simp at hlen
    · cases q with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with rfl | rfl
        · exact h.2.1 rfl
        · exact h.2.2 rfl
      | cons _ _ => simp at hlen
  · rfl

/-- A geodesic walk cannot contain a vertex of degree at most `1` strictly in its interior. -/
theorem not_mem_support_of_isGeodesic_of_degree_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s t i : V} (hs : i ≠ s) (ht : i ≠ t) (hdeg : G.degree i ≤ 1)
    {p : G.Walk s t} (hp : p.IsGeodesic) : i ∉ p.support := by
  classical
  intro hi
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  let p₁ := p.takeUntil i hi
  let p₂ := p.dropUntil i hi
  have hsupp : p.support = p₁.support ++ p₂.support.tail := by
    have hspec : p₁.append p₂ = p := p.take_spec hi
    have hlen_app := Walk.support_append p₁ p₂
    rw [hspec] at hlen_app
    exact hlen_app
  have hne₁ : ¬ p₁.Nil := Walk.not_nil_of_ne hs.symm
  have hne₂ : ¬ p₂.Nil := Walk.not_nil_of_ne ht
  have hp₁_rev : ¬ p₁.reverse.Nil := by simpa using hne₁
  let u := p₁.reverse.snd
  let w := p₂.snd
  have hiu : G.Adj i u := p₁.reverse.adj_snd hp₁_rev
  have hiw : G.Adj i w := p₂.adj_snd hne₂
  have hu_mem : u ∈ p₁.support := by
    have h1 : u ∈ p₁.reverse.support.tail := Walk.snd_mem_tail_support hp₁_rev
    have h2 : u ∈ p₁.reverse.support := List.mem_of_mem_tail h1
    simpa [Walk.support_reverse] using h2
  have hw_mem : w ∈ p₂.support.tail := Walk.snd_mem_tail_support hne₂
  have hu_eq_w : u = w := by
    have hcard : (G.neighborFinset i).card ≤ 1 := by rwa [card_neighborFinset_eq_degree]
    have huN : u ∈ G.neighborFinset i := (G.mem_neighborFinset i u).mpr hiu
    have hwN : w ∈ G.neighborFinset i := (G.mem_neighborFinset i w).mpr hiw
    exact Finset.card_le_one.mp hcard u huN w hwN
  have hnodup : p.support.Nodup := hpath.support_nodup
  rw [hsupp] at hnodup
  exact (List.disjoint_of_nodup_append hnodup) hu_mem (hu_eq_w ▸ hw_mem)

/-- Every pendant vertex (`G.IsPendant i`) has stress centrality `0`. -/
theorem IsPendant.stressCentrality_eq_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {i : V} (hi : G.IsPendant i) : G.stressCentrality i = 0 := by
  classical
  rw [stressCentrality_def]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with h
  · rw [geodesicCountThrough_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    exact not_mem_support_of_isGeodesic_of_degree_le_one h.2.1.symm h.2.2.symm
      (by rw [isPendant_iff.mp hi]) ((G.mem_geodesicWalksFinset_iff p).mp hp)
  · rfl

/-- On any finite star graph `starGraph r`, every non-center vertex `v ≠ r` has stress centrality
`0`. -/
theorem stressCentrality_starGraph_of_ne_center [Fintype V] {r v : V} (hv : v ≠ r) :
    (starGraph r).stressCentrality v = 0 := by
  classical
  exact IsPendant.stressCentrality_eq_zero (by rw [isPendant_iff, degree_starGraph_of_ne_center hv])

/-- On any finite star graph `starGraph r`, the center `r` has stress centrality
`(Fintype.card V - 1) * (Fintype.card V - 2)`. -/
theorem stressCentrality_starGraph_center [Fintype V] (r : V) :
    (starGraph r).stressCentrality r = (Fintype.card V - 1) * (Fintype.card V - 2) := by
  classical
  rw [stressCentrality_def]
  have hgeod : (starGraph r).IsGeodetic :=
    ⟨connected_starGraph r, fun u v ↦ by
      obtain ⟨p, hp⟩ := (connected_starGraph r).exists_walk_length_eq_dist u v
      refine ⟨p, Walk.isGeodesic_iff.mpr hp, fun q hq ↦ ?_⟩
      have hp' : p.IsPath := p.isPath_of_length_eq_dist hp
      have hq' : q.IsPath := q.isPath_of_length_eq_dist (Walk.isGeodesic_iff.mp hq)
      have hsub := ((isAcyclic_starGraph r).subsingleton_path u v).elim ⟨p, hp'⟩ ⟨q, hq'⟩
      exact congrArg Subtype.val hsub.symm⟩
  have hsum : ∀ s t : V, (if s ≠ t ∧ s ≠ r ∧ t ≠ r then
      (starGraph r).geodesicCountThrough s t r else 0) =
      if s ≠ t ∧ s ≠ r ∧ t ≠ r then 1 else 0 := fun s t ↦ by
    split_ifs with h
    · rw [hgeod.geodesicCountThrough_eq_one_iff_dist]
      rw [dist_starGraph r s r, dist_starGraph r r t, dist_starGraph r s t,
        ite_eq_right_iff.mpr (fun heq ↦ (h.2.1 heq).elim),
        ite_eq_right_iff.mpr (fun heq ↦ (h.2.2.symm heq).elim),
        ite_eq_right_iff.mpr (fun heq ↦ (h.1 heq).elim),
        ite_eq_left_iff.mpr (fun hne ↦ (hne (Or.inr rfl)).elim),
        ite_eq_left_iff.mpr (fun hne ↦ (hne (Or.inl rfl)).elim),
        ite_eq_right_iff.mpr (fun hor ↦ ((not_or.mpr ⟨h.2.1, h.2.2⟩) hor).elim)]
    · rfl
  simp_rw [hsum]
  have hfilt : (∑ s : V, ∑ t : V, if s ≠ t ∧ s ≠ r ∧ t ≠ r then (1 : ℕ) else 0) =
      ∑ s ∈ Finset.univ.erase r, ∑ _t ∈ (Finset.univ.erase r).erase s, 1 := by
    have h1 : ∀ s : V, (∑ t : V, if s ≠ t ∧ s ≠ r ∧ t ≠ r then (1 : ℕ) else 0) =
        if s ≠ r then ∑ _t ∈ (Finset.univ.erase r).erase s, 1 else 0 := fun s ↦ by
      by_cases hsr : s = r
      · subst hsr; simp
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hsr).elim), ← Finset.sum_filter]
        congr 1
        ext t
        simp [hsr, ne_comm, and_comm]
    simp_rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext s; simp [ne_comm]) fun s _ ↦ rfl
  rw [hfilt]
  have hrow : ∀ s ∈ Finset.univ.erase r,
      ∑ _t ∈ (Finset.univ.erase r).erase s, (1 : ℕ) = Fintype.card V - 2 := fun s hs ↦ by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hs,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    omega
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- The number of pendant vertices (`G.degree v = 1`) in a finite simple graph `G`. -/
def pendantCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter G.IsPendant).card

theorem pendantCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.pendantCount = (Finset.univ.filter G.IsPendant).card := by rfl

@[simp]
theorem pendantCount_top [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj]
    (hcard : 3 ≤ Fintype.card V) : (⊤ : SimpleGraph V).pendantCount = 0 := by
  rw [pendantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hv
  rw [isPendant_iff,
    (degree_eq_card_sub_one (G := (⊤ : SimpleGraph V)) v).mpr fun _ h ↦ h] at hv
  omega

theorem Iso.pendantCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    H.pendantCount = G.pendantCount := by
  rw [pendantCount_def, pendantCount_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h' := (e.isPendant_iff (e.symm w)).mp
    rw [e.apply_symm_apply w] at h'
    exact h' hw.2
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.isPendant_iff v).mpr hv.2⟩,
      e.symm_apply_apply v⟩

end StressCentrality

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `⊤ : SimpleGraph (Fin 4)`: closeness centrality `1`,
radiality `1`, zero stress centrality, zero pendant count, and mean distance `1`. -/
example :
    Nontrivial (Fin 4) ∧
      (⊤ : SimpleGraph (Fin 4)).closenessCentrality 0 = 1 ∧
      (⊤ : SimpleGraph (Fin 4)).radiality 0 = 1 ∧
      (⊤ : SimpleGraph (Fin 4)).stressCentrality 0 = 0 ∧
      (⊤ : SimpleGraph (Fin 4)).pendantCount = 0 ∧
      (⊤ : SimpleGraph (Fin 4)).meanDist = 1 :=
  ⟨inferInstance, closenessCentrality_top 0, radiality_top 0, stressCentrality_top 0,
    pendantCount_top (V := Fin 4) (by decide), meanDist_top⟩

/-- Concrete `[Nontrivial]` witness on `starGraph (0 : Fin 4)`: center stress `6` vs leaf stress
`0` and leaf pendantness. -/
example :
    Nontrivial (Fin 4) ∧
      (starGraph (0 : Fin 4)).stressCentrality 0 = 6 ∧
      (starGraph (0 : Fin 4)).stressCentrality 1 = 0 ∧
      (starGraph (0 : Fin 4)).IsPendant 1 ∧
      ¬ (starGraph (0 : Fin 4)).IsPendant 0 := by
  refine ⟨inferInstance, ?_, stressCentrality_starGraph_of_ne_center (by decide), ?_, ?_⟩
  · simpa using stressCentrality_starGraph_center (0 : Fin 4)
  · rw [isPendant_iff, degree_starGraph_of_ne_center (by decide)]
  · rw [isPendant_iff, degree_starGraph_center]
    decide

end Witnesses

end SimpleGraph
