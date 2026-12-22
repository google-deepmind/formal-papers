module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Weighted Threshold Graphs, Chordality, and Monotone Clique Numbers

This module develops real- and order-weighted threshold graphs (`weightedThresholdGraph`,
`IsThresholdGraph`) on canonical `SimpleGraph` carriers, establishes their perfect elimination
orderings, unconditional chordality and Berge perfection, derives exact clique-number and
chromatic-number formulas for split and weighted threshold graphs, and provides `[Nontrivial]`
separation witnesses on `Fin 4`:

1. **Weighted threshold graphs & predicate (`def:sg_weighted_threshold_graph`,
   `prop:sg_threshold_hereditary_and_mono`)**:
   - `SimpleGraph.weightedThresholdGraph` over arbitrary commutative additive magmas equipped with
     `<`, together with decidable adjacency, neighborhood weight-monotonicity
     `SimpleGraph.weightedThresholdGraph_neighbor_mono`, induced-embedding pullback
     `SimpleGraph.Embedding.eq_weightedThresholdGraph_comp`, and the real-weighted threshold
     predicate `SimpleGraph.IsThresholdGraph` closed under `⊥`, `⊤`, natural-number weights,
     induced subgraphs, and graph isomorphisms.
2. **Elimination orderings, chordality, and perfection (`thm:sg_threshold_peo_chordal_perfect`)**:
   - Nondecreasing weight orderings are perfect elimination orderings
     (`SimpleGraph.weightedThresholdGraph.isPerfectElimination_of_monotone`), every finite weighted
     threshold graph admits a perfect elimination ordering
     (`SimpleGraph.weightedThresholdGraph.exists_isPerfectElimination`), and every weighted
     threshold graph on an arbitrary (possibly infinite) vertex type is chordal and Berge-perfect
     (`SimpleGraph.weightedThresholdGraph.isChordal`,
     `SimpleGraph.weightedThresholdGraph.isPerfect`, `SimpleGraph.IsThresholdGraph.isChordal`,
     `SimpleGraph.IsThresholdGraph.isPerfect`,
     `SimpleGraph.IsThresholdGraph.chromaticNumber_eq_cliqueNum`).
3. **Split graphs and optimal clique/chromatic numbers (`thm:sg_split_and_threshold_clique_num`)**:
   - Unconditional chordality of split graphs
     (`SimpleGraph.isChordal_of_isClique_of_isIndepSet_compl`), exact clique and chromatic numbers
     for split partitions with a non-neighbor witness
     (`SimpleGraph.cliqueNum_eq_card_of_isClique_of_isIndepSet_compl`,
     `SimpleGraph.chromaticNumber_eq_card_of_isClique_of_isIndepSet_compl`), and weighted threshold
     specializations (`SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card`,
     `SimpleGraph.weightedThresholdGraph.chromaticNumber_eq_card`,
     `SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card_of_le`,
     `SimpleGraph.weightedThresholdGraph.chromaticNumber_eq_card_of_le`).
4. **Concrete separation witnesses (`rem:sg_threshold_witnesses`)**:
   - `SimpleGraph.diamondGraph` is threshold (`SimpleGraph.isThresholdGraph_diamondGraph`), whereas
     `pathGraph 4` is chordal yet not threshold (`SimpleGraph.not_isThresholdGraph_pathGraph_four`)
     and `cycleGraph 4` is perfect yet not threshold
     (`SimpleGraph.not_isThresholdGraph_cycleGraph_four`).

## Main declarations

- `SimpleGraph.weightedThresholdGraph`, `SimpleGraph.weightedThresholdGraph_neighbor_mono`,
  `SimpleGraph.IsThresholdGraph`
- `SimpleGraph.weightedThresholdGraph.isPerfectElimination_of_monotone`,
  `SimpleGraph.weightedThresholdGraph.exists_isPerfectElimination`,
  `SimpleGraph.weightedThresholdGraph.isChordal`, `SimpleGraph.IsThresholdGraph.isChordal`,
  `SimpleGraph.IsThresholdGraph.isPerfect`,
  `SimpleGraph.IsThresholdGraph.chromaticNumber_eq_cliqueNum`
- `SimpleGraph.isChordal_of_isClique_of_isIndepSet_compl`,
  `SimpleGraph.cliqueNum_eq_card_of_isClique_of_isIndepSet_compl`,
  `SimpleGraph.chromaticNumber_eq_card_of_isClique_of_isIndepSet_compl`,
  `SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card`,
  `SimpleGraph.weightedThresholdGraph.chromaticNumber_eq_card`,
  `SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card_of_le`,
  `SimpleGraph.weightedThresholdGraph.chromaticNumber_eq_card_of_le`
- `SimpleGraph.isThresholdGraph_diamondGraph`, `SimpleGraph.not_isThresholdGraph_pathGraph_four`,
  `SimpleGraph.not_isThresholdGraph_cycleGraph_four`

## References

* Xuanlong Ma, Samir Zahirović, Yubo Lv, Yanhong She, *Forbidden subgraphs in enhanced power
  graphs of finite groups*, arXiv:2104.04754 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section WeightedThreshold

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Weighted threshold graphs and the `IsThresholdGraph` predicate -/

/-- The weighted threshold simple graph on vertex type `V` induced by a weight function `w : V → α`
and threshold `t : α`: distinct vertices `u ≠ v` are adjacent if and only if `t < w u + w v`. -/
def weightedThresholdGraph [AddCommMagma α] [LT α] (w : V → α) (t : α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ t < w u + w v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, add_comm (w _) (w _) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.weightedThresholdGraph`. -/
instance instDecidableRelWeightedThresholdGraph [AddCommMagma α] [LT α] [DecidableEq V]
    [DecidableLT α] (w : V → α) (t : α) : DecidableRel (weightedThresholdGraph w t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ t < w u + w v))

/-- Definitional expansion of `SimpleGraph.weightedThresholdGraph`. -/
lemma weightedThresholdGraph_def [AddCommMagma α] [LT α] (w : V → α) (t : α) :
    weightedThresholdGraph w t =
      { Adj := fun u v ↦ u ≠ v ∧ t < w u + w v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, add_comm (w _) (w _) ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.weightedThresholdGraph`. -/
@[simp, grind =]
theorem weightedThresholdGraph_adj [AddCommMagma α] [LT α] {w : V → α} {t : α} {u v : V} :
    (weightedThresholdGraph w t).Adj u v ↔ u ≠ v ∧ t < w u + w v := Iff.rfl

/-- Neighborhood monotonicity in a weighted threshold graph: if `u` is adjacent to `z`,
`w u ≤ w v`, and `v ≠ z`, then `v` is also adjacent to `z`. -/
theorem weightedThresholdGraph_neighbor_mono [AddCommMagma α] [Preorder α] [AddRightMono α]
    {w : V → α} {t : α} {u v z : V} (hadj : (weightedThresholdGraph w t).Adj u z)
    (hw : w u ≤ w v) (hvz : v ≠ z) : (weightedThresholdGraph w t).Adj v z :=
  ⟨hvz, lt_of_lt_of_le hadj.2 (add_le_add_left hw (w z))⟩

/-- Pulling back a weighted threshold graph along an induced graph embedding `f : G ↪g H` yields
the weighted threshold graph for the composed weight function `w ∘ f` with the same threshold. -/
theorem Embedding.eq_weightedThresholdGraph_comp [AddCommMagma α] [LT α] {w : W → α} {t : α}
    (f : G ↪g weightedThresholdGraph w t) : G = weightedThresholdGraph (w ∘ f) t := by
  ext u v
  rw [← f.map_adj_iff, weightedThresholdGraph_adj, weightedThresholdGraph_adj, f.injective.ne_iff]
  rfl

/-- A simple graph `G` is a threshold graph if there exist real vertex weights `w : V → ℝ` and a
real threshold `t : ℝ` such that `G = weightedThresholdGraph w t`. -/
def IsThresholdGraph (G : SimpleGraph V) : Prop :=
  ∃ (w : V → ℝ) (t : ℝ), G = weightedThresholdGraph w t

/-- Definitional expansion of `SimpleGraph.IsThresholdGraph`. -/
lemma isThresholdGraph_def (G : SimpleGraph V) :
    G.IsThresholdGraph = ∃ (w : V → ℝ) (t : ℝ), G = weightedThresholdGraph w t := rfl

-- `@[simp]` omitted on `isThresholdGraph_iff` so `isThresholdGraph_bot`, `isThresholdGraph_top`,
-- and `isThresholdGraph_weightedThresholdGraph` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsThresholdGraph`. -/
@[grind =]
theorem isThresholdGraph_iff :
    G.IsThresholdGraph ↔ ∃ (w : V → ℝ) (t : ℝ), G = weightedThresholdGraph w t := Iff.rfl

/-- Every real-weighted threshold graph satisfies `SimpleGraph.IsThresholdGraph`. -/
@[simp]
theorem isThresholdGraph_weightedThresholdGraph (w : V → ℝ) (t : ℝ) :
    (weightedThresholdGraph w t).IsThresholdGraph :=
  ⟨w, t, rfl⟩

/-- Every natural-number-weighted threshold graph satisfies `SimpleGraph.IsThresholdGraph`. -/
@[simp]
theorem isThresholdGraph_weightedThresholdGraph_nat (w : V → ℕ) (t : ℕ) :
    (weightedThresholdGraph w t).IsThresholdGraph := by
  refine ⟨fun v ↦ (w v : ℝ), (t : ℝ), ?_⟩
  ext u v
  simp only [weightedThresholdGraph_adj, ← Nat.cast_add, Nat.cast_lt]

/-- The edgeless simple graph `⊥` on any vertex type is a threshold graph. -/
@[simp]
theorem isThresholdGraph_bot : (⊥ : SimpleGraph V).IsThresholdGraph := by
  refine ⟨fun _ ↦ 0, 0, ?_⟩
  ext u v
  simp

/-- The complete simple graph `⊤` on any vertex type is a threshold graph. -/
@[simp]
theorem isThresholdGraph_top : (⊤ : SimpleGraph V).IsThresholdGraph := by
  refine ⟨fun _ ↦ 1, 0, ?_⟩
  ext u v
  simp [weightedThresholdGraph_adj]

/-- Pulling back along an induced graph embedding `G ↪g H` preserves `SimpleGraph.IsThresholdGraph`.
-/
theorem Embedding.isThresholdGraph (f : G ↪g H) (hH : H.IsThresholdGraph) :
    G.IsThresholdGraph := by
  rcases hH with ⟨w, t, rfl⟩
  exact ⟨w ∘ f, t, f.eq_weightedThresholdGraph_comp⟩

/-- Being a threshold graph is hereditary: every induced subgraph of a threshold graph is a
threshold graph. -/
theorem IsThresholdGraph.induce (hG : G.IsThresholdGraph) (S : Set V) :
    (G.induce S).IsThresholdGraph :=
  (Embedding.induce S).isThresholdGraph hG

/-- Being a threshold graph is invariant under graph isomorphism. -/
theorem Iso.isThresholdGraph_iff (e : G ≃g H) : G.IsThresholdGraph ↔ H.IsThresholdGraph :=
  ⟨e.symm.toEmbedding.isThresholdGraph, e.toEmbedding.isThresholdGraph⟩

end WeightedThreshold

section EliminationAndPerfection

variable {V α : Type*} {G : SimpleGraph V}

/-! ### Elimination orderings, chordality, and Berge perfection -/

/-- Any bijection `σ : Fin n ≃ V` ordering vertices by nondecreasing weights `Monotone (w ∘ σ)` is
a perfect elimination ordering of `weightedThresholdGraph w t`. -/
theorem weightedThresholdGraph.isPerfectElimination_of_monotone [AddCommMagma α] [Preorder α]
    [AddRightMono α] {n : ℕ} {w : V → α} {t : α} {σ : Fin n ≃ V} (hσ : Monotone (w ∘ σ)) :
    (weightedThresholdGraph w t).IsPerfectElimination σ := by
  intro i j k hij _ hjk _ hik_adj
  exact weightedThresholdGraph_neighbor_mono hik_adj (hσ (le_of_lt hij)) (σ.injective.ne hjk)

/-- Every weighted threshold graph on a finite vertex type over a linearly ordered commutative
additive magma with `AddRightMono` admits a perfect elimination ordering. -/
theorem weightedThresholdGraph.exists_isPerfectElimination [Fintype V] [AddCommMagma α]
    [LinearOrder α] [AddRightMono α] (w : V → α) (t : α) :
    ∃ σ : Fin (Fintype.card V) ≃ V, (weightedThresholdGraph w t).IsPerfectElimination σ := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨(Tuple.sort (w ∘ e)).trans e, ?_⟩
  exact weightedThresholdGraph.isPerfectElimination_of_monotone (Tuple.monotone_sort (w ∘ e))

/-- Every weighted threshold graph over a linearly ordered commutative additive magma with
`AddRightMono` on an arbitrary (possibly infinite) vertex type is chordal. -/
theorem weightedThresholdGraph.isChordal [AddCommMagma α] [LinearOrder α] [AddRightMono α]
    (w : V → α) (t : α) : (weightedThresholdGraph w t).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  have hcyc : (cycleGraph m).IsChordal := by
    rw [f.eq_weightedThresholdGraph_comp]
    exact isChordal_iff_exists_isPerfectElimination.mpr
      (weightedThresholdGraph.exists_isPerfectElimination (w ∘ f) t)
  exact ((isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hcyc) m hm).false Embedding.refl

/-- Every weighted threshold graph over a linearly ordered commutative additive magma with
`AddRightMono` on an arbitrary (possibly infinite) vertex type is Berge-perfect. -/
theorem weightedThresholdGraph.isPerfect [AddCommMagma α] [LinearOrder α] [AddRightMono α]
    (w : V → α) (t : α) : (weightedThresholdGraph w t).IsPerfect :=
  (weightedThresholdGraph.isChordal w t).isPerfect

/-- On a finite vertex type, the chromatic number of any weighted threshold graph equals its clique
number. -/
theorem weightedThresholdGraph.chromaticNumber_eq_cliqueNum [Finite V] [AddCommMagma α]
    [LinearOrder α] [AddRightMono α] (w : V → α) (t : α) :
    (weightedThresholdGraph w t).chromaticNumber = (weightedThresholdGraph w t).cliqueNum :=
  (weightedThresholdGraph.isChordal w t).chromaticNumber_eq_cliqueNum

/-- Every threshold graph on an arbitrary (possibly infinite) vertex type is chordal. -/
theorem IsThresholdGraph.isChordal (hG : G.IsThresholdGraph) : G.IsChordal := by
  rcases hG with ⟨w, t, rfl⟩
  exact weightedThresholdGraph.isChordal w t

/-- Every threshold graph on an arbitrary (possibly infinite) vertex type is Berge-perfect. -/
theorem IsThresholdGraph.isPerfect (hG : G.IsThresholdGraph) : G.IsPerfect :=
  hG.isChordal.isPerfect

/-- On a finite vertex type, the chromatic number of any threshold graph equals its clique number.
-/
theorem IsThresholdGraph.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsThresholdGraph) :
    G.chromaticNumber = G.cliqueNum :=
  hG.isChordal.chromaticNumber_eq_cliqueNum

end EliminationAndPerfection

section SplitAndMonotoneCliques

variable {V α : Type*} {G : SimpleGraph V}

/-! ### Split graphs and optimal clique and chromatic numbers -/

private lemma cycleGraph_adj_step {m : ℕ} (k : ℕ) (hk : k + 1 < m) :
    (cycleGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  have h1 : ((⟨k + 1, hk⟩ : Fin m) - ⟨k, by omega⟩).val = 1 := by
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]
    dsimp; omega
  exact cycleGraph_adj'.mpr (.inr h1)

private lemma cycleGraph_adj_zero_last {m : ℕ} (hm : 4 ≤ m) :
    (cycleGraph m).Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  have h1 : ((⟨0, by omega⟩ : Fin m) - ⟨m - 1, by omega⟩).val = 1 := by
    rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))]
    dsimp; omega
  exact cycleGraph_adj'.mpr (.inl h1)

private lemma cycleGraph_not_adj_of_lt {m a b : ℕ} (ha : a < b) (hb : b < m)
    (h1 : b - a ≠ 1) (h2 : m + a - b ≠ 1) :
    ¬ (cycleGraph m).Adj ⟨a, by omega⟩ ⟨b, hb⟩ := by
  intro hadj
  rcases cycleGraph_adj'.mp hadj with h | h
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))] at h
    dsimp at h; omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))] at h
    dsimp at h; omega

/-- **Foldes–Hammer (forward direction)**: every split graph — a simple graph `G` on an arbitrary
vertex type `V` admitting a partition into a clique `S` and an independent set `Sᶜ` — is chordal. -/
theorem isChordal_of_isClique_of_isIndepSet_compl {S : Set V} (hS : G.IsClique S)
    (hI : G.IsIndepSet Sᶜ) : G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  have hmem_of_adj {x y : Fin m} (hxy : (cycleGraph m).Adj x y) (hx : f x ∉ S) : f y ∈ S := by
    by_contra hy
    exact hI hx hy (f.injective.ne hxy.ne) (f.map_adj_iff.mpr hxy)
  by_cases h0 : f ⟨0, by omega⟩ ∈ S
  · have h2 : f ⟨2, by omega⟩ ∉ S := fun h2S ↦
      cycleGraph_not_adj_of_lt (m := m) (a := 0) (b := 2) (by omega) (by omega) (by omega)
        (by omega) <| f.map_adj_iff.mp <| hS h0 h2S (f.injective.ne (by simp))
    have h1 : f ⟨1, by omega⟩ ∈ S := hmem_of_adj (cycleGraph_adj_step 1 (by omega)).symm h2
    have h3 : f ⟨3, by omega⟩ ∈ S := hmem_of_adj (cycleGraph_adj_step 2 (by omega)) h2
    exact cycleGraph_not_adj_of_lt (m := m) (a := 1) (b := 3) (by omega) (by omega) (by omega)
      (by omega) <| f.map_adj_iff.mp <| hS h1 h3 (f.injective.ne (by simp))
  · have h1 : f ⟨1, by omega⟩ ∈ S := hmem_of_adj (cycleGraph_adj_step 0 (by omega)) h0
    have hl : f ⟨m - 1, by omega⟩ ∈ S := hmem_of_adj (cycleGraph_adj_zero_last hm) h0
    have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    exact cycleGraph_not_adj_of_lt (m := m) (a := 1) (b := m - 1) (by omega) (by omega) (by omega)
      (by omega) <| f.map_adj_iff.mp <| hS h1 hl (f.injective.ne hne)

/-- If a finite graph `G` splits into a clique `S : Finset V` and an independent complement
`(S : Set V)ᶜ`, and every vertex outside `S` misses at least one vertex of `S`, then `S` is a
maximum clique: `G.cliqueNum = S.card`. -/
theorem cliqueNum_eq_card_of_isClique_of_isIndepSet_compl [Finite V] {S : Finset V}
    (hS : G.IsClique (S : Set V)) (hI : G.IsIndepSet (S : Set V)ᶜ)
    (hmax : ∀ u ∉ S, ∃ s ∈ S, ¬ G.Adj u s) : G.cliqueNum = S.card := by
  classical
  apply le_antisymm
  · obtain ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
    rw [← hT.card_eq]
    have hsplit : (T ∩ S).card + (T \ S).card = T.card := Finset.card_inter_add_card_sdiff T S
    by_cases h0 : (T \ S).card = 0
    · have hsub : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      exact Finset.card_le_card hsub
    · by_cases h1 : (T \ S).card = 1
      · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
        have hu_mem : u ∈ T \ S := hu_eq ▸ Finset.mem_singleton_self u
        obtain ⟨huT, huS⟩ := Finset.mem_sdiff.mp hu_mem
        obtain ⟨s, hsS, hnadj⟩ := hmax u huS
        have hs_not_inter : s ∉ T ∩ S := fun hs ↦ by
          have hsT : s ∈ T := (Finset.mem_inter.mp hs).1
          have hne : u ≠ s := fun heq ↦ huS (heq ▸ hsS)
          exact hnadj (hT.isClique huT hsT hne)
        have hlt : (T ∩ S).card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.inter_subset_right |>.mpr
            ⟨s, hsS, hs_not_inter⟩)
        omega
      · have hgt : 1 < (T \ S).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨haT, haS⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hbT, hbS⟩ := Finset.mem_sdiff.mp hb
        exact (hI haS hbS hab (hT.isClique haT hbT hab)).elim
  · exact hS.card_le_cliqueNum

/-- Under the split-graph hypotheses of
`SimpleGraph.cliqueNum_eq_card_of_isClique_of_isIndepSet_compl`, `G` is chordal and its chromatic
number equals `S.card`. -/
theorem chromaticNumber_eq_card_of_isClique_of_isIndepSet_compl [Finite V] {S : Finset V}
    (hS : G.IsClique (S : Set V)) (hI : G.IsIndepSet (S : Set V)ᶜ)
    (hmax : ∀ u ∉ S, ∃ s ∈ S, ¬ G.Adj u s) : G.chromaticNumber = S.card := by
  rw [(isChordal_of_isClique_of_isIndepSet_compl hS hI).chromaticNumber_eq_cliqueNum,
    cliqueNum_eq_card_of_isClique_of_isIndepSet_compl hS hI hmax]

/-- Exact clique number of a finite weighted threshold graph whenever `S : Finset V` is a clique,
no distinct pair outside `S` exceeds threshold `t`, and every vertex outside `S` fails to exceed
threshold `t` with some vertex of `S`. -/
theorem weightedThresholdGraph.cliqueNum_eq_card [Finite V] [AddCommMagma α] [Preorder α]
    {w : V → α} {t : α} {S : Finset V}
    (hS : (weightedThresholdGraph w t).IsClique (S : Set V))
    (hI : ∀ u ∉ S, ∀ v ∉ S, u ≠ v → w u + w v ≤ t)
    (hmax : ∀ u ∉ S, ∃ s ∈ S, w u + w s ≤ t) :
    (weightedThresholdGraph w t).cliqueNum = S.card := by
  refine cliqueNum_eq_card_of_isClique_of_isIndepSet_compl hS ?_ ?_
  · intro u hu v hv hne hadj
    exact not_lt_of_ge (hI u hu v hv hne) hadj.2
  · intro u hu
    obtain ⟨s, hs, hle⟩ := hmax u hu
    exact ⟨s, hs, fun hadj ↦ not_lt_of_ge hle hadj.2⟩

/-- Exact chromatic number of a finite weighted threshold graph under the split-threshold hypotheses
of `SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card`. -/
theorem weightedThresholdGraph.chromaticNumber_eq_card [Finite V] [AddCommMagma α] [Preorder α]
    {w : V → α} {t : α} {S : Finset V}
    (hS : (weightedThresholdGraph w t).IsClique (S : Set V))
    (hI : ∀ u ∉ S, ∀ v ∉ S, u ≠ v → w u + w v ≤ t)
    (hmax : ∀ u ∉ S, ∃ s ∈ S, w u + w s ≤ t) :
    (weightedThresholdGraph w t).chromaticNumber = S.card := by
  refine chromaticNumber_eq_card_of_isClique_of_isIndepSet_compl hS ?_ ?_
  · intro u hu v hv hne hadj
    exact not_lt_of_ge (hI u hu v hv hne) hadj.2
  · intro u hu
    obtain ⟨s, hs, hle⟩ := hmax u hu
    exact ⟨s, hs, fun hadj ↦ not_lt_of_ge hle hadj.2⟩

private lemma weightedThresholdGraph_pair_le_of_le [AddCommMagma α] [Preorder α] [AddRightMono α]
    {w : V → α} {t : α} {S : Finset V} {s₀ : V} (hle : ∀ u ∉ S, w u ≤ w s₀)
    (hsum : ∀ u ∉ S, w u + w s₀ ≤ t) {u v : V} (hu : u ∉ S) (hv : v ∉ S) :
    w u + w v ≤ t := by
  have h1 : w v + w u ≤ w s₀ + w u := add_le_add_left (hle v hv) (w u)
  rw [add_comm (w v) (w u), add_comm (w s₀) (w u)] at h1
  exact h1.trans (hsum u hu)

/-- Threshold-tail clique number formula: if `S : Finset V` is a clique in
`weightedThresholdGraph w t` containing a pivot vertex `s₀ ∈ S` such that every vertex `u ∉ S`
satisfies `w u ≤ w s₀` and `w u + w s₀ ≤ t`, then `(weightedThresholdGraph w t).cliqueNum = S.card`.
-/
theorem weightedThresholdGraph.cliqueNum_eq_card_of_le [Finite V] [AddCommMagma α] [Preorder α]
    [AddRightMono α] {w : V → α} {t : α} {S : Finset V} {s₀ : V} (hs₀ : s₀ ∈ S)
    (hS : (weightedThresholdGraph w t).IsClique (S : Set V))
    (hle : ∀ u ∉ S, w u ≤ w s₀) (hsum : ∀ u ∉ S, w u + w s₀ ≤ t) :
    (weightedThresholdGraph w t).cliqueNum = S.card :=
  weightedThresholdGraph.cliqueNum_eq_card hS
    (fun _ hu _ hv _ ↦ weightedThresholdGraph_pair_le_of_le hle hsum hu hv)
    (fun u hu ↦ ⟨s₀, hs₀, hsum u hu⟩)

/-- Threshold-tail chromatic number formula under the hypotheses of
`SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card_of_le`. -/
theorem weightedThresholdGraph.chromaticNumber_eq_card_of_le [Finite V] [AddCommMagma α]
    [Preorder α] [AddRightMono α] {w : V → α} {t : α} {S : Finset V} {s₀ : V} (hs₀ : s₀ ∈ S)
    (hS : (weightedThresholdGraph w t).IsClique (S : Set V))
    (hle : ∀ u ∉ S, w u ≤ w s₀) (hsum : ∀ u ∉ S, w u + w s₀ ≤ t) :
    (weightedThresholdGraph w t).chromaticNumber = S.card :=
  weightedThresholdGraph.chromaticNumber_eq_card hS
    (fun _ hu _ hv _ ↦ weightedThresholdGraph_pair_le_of_le hle hsum hu hv)
    (fun u hu ↦ ⟨s₀, hs₀, hsum u hu⟩)

end SplitAndMonotoneCliques

section ThresholdWitnesses

/-! ### Concrete `[Nontrivial]` separation witnesses -/

/-- `diamondGraph` on `Fin 4` is the weighted threshold graph with weights `![1, 2, 2, 1]` and
threshold `2`. -/
theorem diamondGraph_eq_weightedThresholdGraph :
    diamondGraph = weightedThresholdGraph (![(1 : ℝ), 2, 2, 1]) 2 := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp only [diamondGraph_adj, weightedThresholdGraph_adj, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, ne_eq, not_true_eq_false, false_and, Fin.reduceEq, not_false_eq_true,
      and_self, or_self, true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      or_false, false_or, and_false] <;>
    norm_num

/-- `diamondGraph` on `Fin 4` is a threshold graph. -/
theorem isThresholdGraph_diamondGraph : diamondGraph.IsThresholdGraph :=
  ⟨![(1 : ℝ), 2, 2, 1], 2, diamondGraph_eq_weightedThresholdGraph⟩

/-- The `4`-vertex path graph `pathGraph 4` is not a threshold graph (strictly separating
`IsThresholdGraph` inside `IsChordal`). -/
theorem not_isThresholdGraph_pathGraph_four : ¬ (pathGraph 4).IsThresholdGraph := by
  rintro ⟨w, t, h⟩
  have h01 : t < w 0 + w 1 :=
    (weightedThresholdGraph_adj.mp (h ▸ (by decide : (pathGraph 4).Adj 0 1))).2
  have h23 : t < w 2 + w 3 :=
    (weightedThresholdGraph_adj.mp (h ▸ (by decide : (pathGraph 4).Adj 2 3))).2
  have h02 : ¬ (t < w 0 + w 2) := fun hlt ↦
    (by decide : ¬ (pathGraph 4).Adj 0 2) (h.symm ▸ ⟨by decide, hlt⟩)
  have h13 : ¬ (t < w 1 + w 3) := fun hlt ↦
    (by decide : ¬ (pathGraph 4).Adj 1 3) (h.symm ▸ ⟨by decide, hlt⟩)
  linarith

/-- The `4`-cycle `cycleGraph 4` is not a threshold graph (strictly separating `IsThresholdGraph`
inside `IsPerfect`). -/
theorem not_isThresholdGraph_cycleGraph_four : ¬ (cycleGraph 4).IsThresholdGraph :=
  fun h ↦ not_isChordal_cycleGraph_four h.isChordal

end ThresholdWitnesses

end SimpleGraph
