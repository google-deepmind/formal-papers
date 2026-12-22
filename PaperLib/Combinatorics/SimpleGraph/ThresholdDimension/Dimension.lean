module

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.Basic
public import Mathlib.Basic.Finite.Sum

import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Threshold Dimension, Threshold Intersection Number, and Chvátal–Hammer Theory

This module develops threshold covers, threshold intersections, `SimpleGraph.thresholdDimension`,
and `SimpleGraph.thresholdIntersectionNumber` on canonical `SimpleGraph` carriers:

1. **Threshold-cover and threshold-intersection predicates (`def:td_dimension`)**:
   - `SimpleGraph.HasThresholdDimensionLe` (`G = ⨆ i, T i` for `k` threshold graphs) and
     `SimpleGraph.HasThresholdIntersectionLe` (`G = ⨅ i, T i` for `k` threshold graphs), with
     monotonicity, pullback along embeddings, hereditary closure, isomorphism invariance,
     isolated-vertex sum and universal-clique join invariances, complementation duality, and the
     constructive bounds `Nat.card V - G.indepNum` and `Nat.card V - G.cliqueNum`.
   - `SimpleGraph.thresholdDimension` and `SimpleGraph.thresholdIntersectionNumber` on finite
     vertex types, with `sInf` characterizations, complement duality, `0`/`1` characterizations,
     and disjoint-union additivity (`SimpleGraph.HasThresholdDimensionLe.sum`,
     `SimpleGraph.thresholdDimension_sum`).
2. **Chvátal–Hammer theorem (`thm:td_chvatal_hammer`)**:
   - `G.thresholdDimension ≤ Nat.card V - G.indepNum`, the triangle-free equality
     `CliqueFree.thresholdDimension_eq_natCard_sub_indepNum`, and `Nat.card V - 1` order bounds.
3. **Pairwise-`2K₂` lower bound (`prop:td_2k2_lower_bound`)**:
   - `SimpleGraph.le_hasThresholdDimensionLe_of_pairwise_twoK2` and
     `SimpleGraph.le_thresholdDimension_of_pairwise_twoK2`.
4. **Concrete threshold-dimension evaluations (`rem:td_dimension_witnesses`)**:
   - Exact threshold dimensions and threshold intersection numbers for `cycleGraph 4`,
     `twoK2Graph`, and `pathGraph 4`.

## Main declarations

- `SimpleGraph.HasThresholdDimensionLe`, `SimpleGraph.HasThresholdIntersectionLe`,
  `SimpleGraph.hasThresholdDimensionLe_natCard_sub_indepNum`,
  `SimpleGraph.hasThresholdIntersectionLe_natCard_sub_cliqueNum`
- `SimpleGraph.thresholdDimension`, `SimpleGraph.thresholdIntersectionNumber`,
  `SimpleGraph.thresholdIntersectionNumber_eq_thresholdDimension_compl`,
  `SimpleGraph.HasThresholdDimensionLe.sum`, `SimpleGraph.thresholdDimension_sum`
- `SimpleGraph.thresholdDimension_le_natCard_sub_indepNum`,
  `SimpleGraph.CliqueFree.natCard_sub_indepNum_le_thresholdDimension`,
  `SimpleGraph.CliqueFree.thresholdDimension_eq_natCard_sub_indepNum`
- `SimpleGraph.le_hasThresholdDimensionLe_of_pairwise_twoK2`,
  `SimpleGraph.le_thresholdDimension_of_pairwise_twoK2`
- `SimpleGraph.thresholdDimension_cycleGraph_four`,
  `SimpleGraph.thresholdIntersectionNumber_cycleGraph_four`,
  `SimpleGraph.thresholdDimension_twoK2Graph`,
  `SimpleGraph.thresholdIntersectionNumber_twoK2Graph`,
  `SimpleGraph.thresholdDimension_pathGraph_four`,
  `SimpleGraph.thresholdIntersectionNumber_pathGraph_four`

## References

* Sean Bailey, David Brown, Michael Snyder, Nicole Turner, *Dot Product Representations of
  Graphs Using Tropical Arithmetic*, arXiv:2402.14953 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Threshold-cover and threshold-intersection predicates -/

section ThresholdCover

variable {V W : Type*}

/-- A simple graph `G` has *threshold dimension at most `k`* if `G` is the supremum (edge union)
of `k` threshold graphs on `V`. -/
@[expose]
def HasThresholdDimensionLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Fin k → SimpleGraph V, (∀ i, (T i).IsThresholdGraph) ∧ ⨆ i, T i = G

/-- Definitional expansion of `SimpleGraph.HasThresholdDimensionLe`. -/
lemma hasThresholdDimensionLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasThresholdDimensionLe k =
      (∃ T : Fin k → SimpleGraph V, (∀ i, (T i).IsThresholdGraph) ∧ ⨆ i, T i = G) := rfl

/-- Characterization of `SimpleGraph.HasThresholdDimensionLe`. -/
@[simp, grind =]
theorem hasThresholdDimensionLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasThresholdDimensionLe k ↔
      ∃ T : Fin k → SimpleGraph V, (∀ i, (T i).IsThresholdGraph) ∧ ⨆ i, T i = G := Iff.rfl

/-- A simple graph `G` has *threshold intersection number at most `k`* if `G` is the infimum (edge
intersection) of `k` threshold graphs on `V`. -/
@[expose]
def HasThresholdIntersectionLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Fin k → SimpleGraph V, (∀ i, (T i).IsThresholdGraph) ∧ ⨅ i, T i = G

/-- Definitional expansion of `SimpleGraph.HasThresholdIntersectionLe`. -/
lemma hasThresholdIntersectionLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasThresholdIntersectionLe k =
      (∃ T : Fin k → SimpleGraph V, (∀ i, (T i).IsThresholdGraph) ∧ ⨅ i, T i = G) := rfl

/-- Characterization of `SimpleGraph.HasThresholdIntersectionLe`. -/
@[simp, grind =]
theorem hasThresholdIntersectionLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasThresholdIntersectionLe k ↔
      ∃ T : Fin k → SimpleGraph V, (∀ i, (T i).IsThresholdGraph) ∧ ⨅ i, T i = G := Iff.rfl

private def extendFin {k m : ℕ} (hk : 0 < k) : Fin m → Fin k :=
  fun i ↦ if hi : i.val < k then ⟨i.val, hi⟩ else ⟨0, hk⟩

private lemma extendFin_surjective {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Function.Surjective (extendFin hk : Fin m → Fin k) := fun j ↦
  ⟨⟨j.val, j.isLt.trans_le hkm⟩, by simp [extendFin, j.isLt]⟩

/-- A simple graph has threshold dimension at most `0` if and only if it is edgeless (`⊥`). -/
theorem hasThresholdDimensionLe_zero_iff {G : SimpleGraph V} :
    G.HasThresholdDimensionLe 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨_, _, hsup⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · rw [← hsup]; ext; simp
  · subst hbot; refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩; ext; simp

/-- A simple graph has threshold intersection number at most `0` if and only if it is complete
(`⊤`). -/
theorem hasThresholdIntersectionLe_zero_iff {G : SimpleGraph V} :
    G.HasThresholdIntersectionLe 0 ↔ G = ⊤ := by
  refine ⟨fun ⟨_, _, hinf⟩ ↦ ?_, fun htop ↦ ?_⟩
  · rw [← hinf]; ext; simp
  · subst htop; refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩; ext; simp

/-- The edgeless graph `⊥` has threshold dimension at most `k` for every `k : ℕ`. -/
theorem hasThresholdDimensionLe_bot (k : ℕ) : (⊥ : SimpleGraph V).HasThresholdDimensionLe k := by
  refine ⟨fun _ ↦ ⊥, fun _ ↦ isThresholdGraph_bot, ?_⟩; ext; simp

/-- The complete graph `⊤` has threshold intersection number at most `k` for every `k : ℕ`. -/
theorem hasThresholdIntersectionLe_top (k : ℕ) :
    (⊤ : SimpleGraph V).HasThresholdIntersectionLe k := by
  refine ⟨fun _ ↦ ⊤, fun _ ↦ isThresholdGraph_top, ?_⟩; ext; simp

/-- Upward monotonicity of `SimpleGraph.HasThresholdDimensionLe` in `k`. -/
theorem HasThresholdDimensionLe.mono {G : SimpleGraph V} {k m : ℕ}
    (h : G.HasThresholdDimensionLe k) (hkm : k ≤ m) : G.HasThresholdDimensionLe m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hasThresholdDimensionLe_zero_iff.mp h]; exact hasThresholdDimensionLe_bot m
  · obtain ⟨T, hT, rfl⟩ := h
    have hsurj := extendFin_surjective hk hkm
    refine ⟨T ∘ extendFin hk, fun i ↦ hT _, le_antisymm ?_ ?_⟩
    · exact iSup_le fun i ↦ le_iSup T (extendFin hk i)
    · exact iSup_le fun j ↦ let ⟨i, hi⟩ := hsurj j; hi ▸ le_iSup (T ∘ extendFin hk) i

/-- Upward monotonicity of `SimpleGraph.HasThresholdIntersectionLe` in `k`. -/
theorem HasThresholdIntersectionLe.mono {G : SimpleGraph V} {k m : ℕ}
    (h : G.HasThresholdIntersectionLe k) (hkm : k ≤ m) : G.HasThresholdIntersectionLe m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hasThresholdIntersectionLe_zero_iff.mp h]; exact hasThresholdIntersectionLe_top m
  · obtain ⟨T, hT, rfl⟩ := h
    have hsurj := extendFin_surjective hk hkm
    refine ⟨T ∘ extendFin hk, fun i ↦ hT _, le_antisymm ?_ ?_⟩
    · exact le_iInf fun j ↦ let ⟨i, hi⟩ := hsurj j; hi ▸ iInf_le (T ∘ extendFin hk) i
    · exact le_iInf fun i ↦ iInf_le T (extendFin hk i)

/-- A simple graph has threshold dimension at most `1` if and only if it is a threshold graph. -/
theorem hasThresholdDimensionLe_one_iff {G : SimpleGraph V} :
    G.HasThresholdDimensionLe 1 ↔ G.IsThresholdGraph := by
  refine ⟨fun ⟨T, hT, hsup⟩ ↦ ?_, fun hG ↦ ⟨fun _ ↦ G, fun _ ↦ hG, ?_⟩⟩
  · have heq : ⨆ i : Fin 1, T i = T 0 := by ext; simp
    rw [← hsup, heq]; exact hT 0
  · ext; simp

/-- A simple graph has threshold intersection number at most `1` if and only if it is a threshold
graph. -/
theorem hasThresholdIntersectionLe_one_iff {G : SimpleGraph V} :
    G.HasThresholdIntersectionLe 1 ↔ G.IsThresholdGraph := by
  refine ⟨fun ⟨T, hT, hinf⟩ ↦ ?_, fun hG ↦ ⟨fun _ ↦ G, fun _ ↦ hG, ?_⟩⟩
  · have heq : ⨅ i : Fin 1, T i = T 0 := by ext; simp
    rw [← hinf, heq]; exact hT 0
  · ext; simp

/-- Every threshold graph has threshold dimension at most `k` for any `1 ≤ k`. -/
theorem hasThresholdDimensionLe_of_isThresholdGraph {G : SimpleGraph V} (hG : G.IsThresholdGraph)
    {k : ℕ} (hk : 1 ≤ k) : G.HasThresholdDimensionLe k :=
  (hasThresholdDimensionLe_one_iff.mpr hG).mono hk

/-- Every threshold graph has threshold intersection number at most `k` for any `1 ≤ k`. -/
theorem hasThresholdIntersectionLe_of_isThresholdGraph {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) {k : ℕ} (hk : 1 ≤ k) : G.HasThresholdIntersectionLe k :=
  (hasThresholdIntersectionLe_one_iff.mpr hG).mono hk

/-- The complete graph `⊤` has threshold dimension at most `k` for any `1 ≤ k`. -/
theorem hasThresholdDimensionLe_top {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph V).HasThresholdDimensionLe k :=
  hasThresholdDimensionLe_of_isThresholdGraph isThresholdGraph_top hk

/-- The edgeless graph `⊥` has threshold intersection number at most `k` for any `1 ≤ k`. -/
theorem hasThresholdIntersectionLe_bot {k : ℕ} (hk : 1 ≤ k) :
    (⊥ : SimpleGraph V).HasThresholdIntersectionLe k :=
  hasThresholdIntersectionLe_of_isThresholdGraph isThresholdGraph_bot hk

/-- Induced graph embeddings preserve `HasThresholdDimensionLe` downward. -/
theorem Embedding.hasThresholdDimensionLe {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {k : ℕ} (hH : H.HasThresholdDimensionLe k) : G.HasThresholdDimensionLe k := by
  obtain ⟨T, hT, hsup⟩ := hH
  refine ⟨fun i ↦ (T i).comap f, fun i ↦
    (Embedding.comap f.toEmbedding (T i)).isThresholdGraph (hT i), ?_⟩
  ext u v
  simp only [iSup_adj, comap_adj]
  rw [← iSup_adj, hsup, f.map_adj_iff]

/-- Induced graph embeddings preserve `HasThresholdIntersectionLe` downward. -/
theorem Embedding.hasThresholdIntersectionLe {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {k : ℕ} (hH : H.HasThresholdIntersectionLe k) : G.HasThresholdIntersectionLe k := by
  obtain ⟨T, hT, hinf⟩ := hH
  refine ⟨fun i ↦ (T i).comap f, fun i ↦
    (Embedding.comap f.toEmbedding (T i)).isThresholdGraph (hT i), ?_⟩
  ext u v
  simp only [iInf_adj, comap_adj]
  rw [← f.injective.ne_iff, ← iInf_adj, hinf, f.map_adj_iff]

/-- `HasThresholdDimensionLe` is hereditary under induced subgraphs. -/
theorem HasThresholdDimensionLe.induce {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasThresholdDimensionLe k) (S : Set V) : (G.induce S).HasThresholdDimensionLe k :=
  (Embedding.induce S).hasThresholdDimensionLe hG

/-- `HasThresholdIntersectionLe` is hereditary under induced subgraphs. -/
theorem HasThresholdIntersectionLe.induce {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasThresholdIntersectionLe k) (S : Set V) :
    (G.induce S).HasThresholdIntersectionLe k :=
  (Embedding.induce S).hasThresholdIntersectionLe hG

/-- Graph isomorphisms preserve and reflect `HasThresholdDimensionLe`. -/
theorem Iso.hasThresholdDimensionLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasThresholdDimensionLe k ↔ H.HasThresholdDimensionLe k :=
  ⟨fun h ↦ e.symm.toEmbedding.hasThresholdDimensionLe h,
    fun h ↦ e.toEmbedding.hasThresholdDimensionLe h⟩

/-- Graph isomorphisms preserve and reflect `HasThresholdIntersectionLe`. -/
theorem Iso.hasThresholdIntersectionLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasThresholdIntersectionLe k ↔ H.HasThresholdIntersectionLe k :=
  ⟨fun h ↦ e.symm.toEmbedding.hasThresholdIntersectionLe h,
    fun h ↦ e.toEmbedding.hasThresholdIntersectionLe h⟩

/-- Disjointly adjoining an edgeless graph `⊥ : SimpleGraph W` preserves and reflects
`HasThresholdDimensionLe` whenever `V` is finite. -/
theorem hasThresholdDimensionLe_sum_bot_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    (G ⊕g (⊥ : SimpleGraph W)).HasThresholdDimensionLe k ↔ G.HasThresholdDimensionLe k := by
  refine ⟨fun h ↦ Embedding.sumInl.hasThresholdDimensionLe h, fun ⟨T, hT, hsup⟩ ↦ ?_⟩
  refine ⟨fun i ↦ (T i) ⊕g (⊥ : SimpleGraph W), fun i ↦ (hT i).sum_bot W, ?_⟩
  ext (u | u) (v | v) <;> simp [← hsup]

/-- Disjointly prepending an edgeless graph `⊥ : SimpleGraph W` preserves and reflects
`HasThresholdDimensionLe` whenever `V` is finite. -/
theorem hasThresholdDimensionLe_bot_sum_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    ((⊥ : SimpleGraph W) ⊕g G).HasThresholdDimensionLe k ↔ G.HasThresholdDimensionLe k :=
  Iso.sumComm.hasThresholdDimensionLe_iff.trans hasThresholdDimensionLe_sum_bot_iff

/-- Disjoint union of threshold-coverable graphs sums their cover sizes on finite vertex types. -/
theorem HasThresholdDimensionLe.sum [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {k₁ k₂ : ℕ} (hG : G.HasThresholdDimensionLe k₁)
    (hH : H.HasThresholdDimensionLe k₂) :
    (G ⊕g H).HasThresholdDimensionLe (k₁ + k₂) := by
  obtain ⟨T₁, hT₁, hsup₁⟩ := hG
  obtain ⟨T₂, hT₂, hsup₂⟩ := hH
  let Tsum : Fin k₁ ⊕ Fin k₂ → SimpleGraph (V ⊕ W)
    | .inl i => T₁ i ⊕g (⊥ : SimpleGraph W)
    | .inr j => (⊥ : SimpleGraph V) ⊕g T₂ j
  let T : Fin (k₁ + k₂) → SimpleGraph (V ⊕ W) := fun r ↦ Tsum (finSumFinEquiv.symm r)
  refine ⟨T, fun r ↦ ?_, ?_⟩
  · cases hr : finSumFinEquiv.symm r with
    | inl i => simp only [T, hr, Tsum]; exact (hT₁ i).sum_bot W
    | inr j => simp only [T, hr, Tsum]; exact isThresholdGraph_bot_sum_iff.mpr (hT₂ j)
  · ext (x | x) (y | y)
    · rw [sum_adj_inl, iSup_adj, ← hsup₁, iSup_adj]
      constructor
      · rintro ⟨r, hr⟩
        rcases hr' : finSumFinEquiv.symm r with i | j <;> simp only [T, hr', Tsum] at hr
        · exact ⟨i, hr⟩
        · simp at hr
      · rintro ⟨i, hi⟩
        refine ⟨finSumFinEquiv (.inl i), ?_⟩
        simp [T, Tsum, hi]
    · constructor
      · intro h
        rw [iSup_adj] at h
        obtain ⟨r, hr⟩ := h
        rcases hr' : finSumFinEquiv.symm r with i | j <;> simp only [T, hr', Tsum] at hr
        · exact (not_adj_sum_inl_inr x y hr).elim
        · exact (not_adj_sum_inl_inr x y hr).elim
      · intro h
        exact (not_adj_sum_inl_inr x y h).elim
    · constructor
      · intro h
        rw [iSup_adj] at h
        obtain ⟨r, hr⟩ := h
        rcases hr' : finSumFinEquiv.symm r with i | j <;> simp only [T, hr', Tsum] at hr
        · exact (not_adj_sum_inl_inr y x hr.symm).elim
        · exact (not_adj_sum_inl_inr y x hr.symm).elim
      · intro h
        exact (not_adj_sum_inl_inr y x h.symm).elim
    · rw [sum_adj_inr, iSup_adj, ← hsup₂, iSup_adj]
      constructor
      · rintro ⟨r, hr⟩
        rcases hr' : finSumFinEquiv.symm r with i | j <;> simp only [T, hr', Tsum] at hr
        · simp at hr
        · exact ⟨j, hr⟩
      · rintro ⟨j, hj⟩
        refine ⟨finSumFinEquiv (.inr j), ?_⟩
        simp [T, Tsum, hj]

/-- On a finite vertex type `V`, `G` is an intersection of `k` threshold graphs if and only if
`Gᶜ` is a union of `k` threshold graphs. -/
theorem hasThresholdIntersectionLe_iff_hasThresholdDimensionLe_compl [Finite V]
    {G : SimpleGraph V} {k : ℕ} :
    G.HasThresholdIntersectionLe k ↔ Gᶜ.HasThresholdDimensionLe k := by
  constructor
  · rintro ⟨T, hT, hinf⟩
    refine ⟨fun i ↦ (T i)ᶜ, fun i ↦ (hT i).compl, ?_⟩
    rw [← hinf]
    ext u v
    by_cases huv : u = v <;> simp [huv]
  · rintro ⟨T, hT, hsup⟩
    refine ⟨fun i ↦ (T i)ᶜ, fun i ↦ (hT i).compl, ?_⟩
    rw [← compl_inj_iff, ← hsup]
    ext u v
    by_cases huv : u = v <;> simp [huv]

/-- On a finite vertex type `V`, `Gᶜ` is a union of `k` threshold graphs if and only if `G` is
an intersection of `k` threshold graphs. -/
theorem hasThresholdDimensionLe_compl_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    Gᶜ.HasThresholdDimensionLe k ↔ G.HasThresholdIntersectionLe k :=
  hasThresholdIntersectionLe_iff_hasThresholdDimensionLe_compl.symm

/-- On a finite vertex type `V`, `Gᶜ` is an intersection of `k` threshold graphs if and only if
`G` is a union of `k` threshold graphs. -/
theorem hasThresholdIntersectionLe_compl_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    Gᶜ.HasThresholdIntersectionLe k ↔ G.HasThresholdDimensionLe k := by
  rw [hasThresholdIntersectionLe_iff_hasThresholdDimensionLe_compl, compl_compl]

/-- Joining a complete graph `⊤ : SimpleGraph W` preserves and reflects
`HasThresholdIntersectionLe` when both `V` and `W` are finite. -/
theorem hasThresholdIntersectionLe_join_top_iff [Finite V] [Finite W] {G : SimpleGraph V} {k : ℕ} :
    (G.join (⊤ : SimpleGraph W)).HasThresholdIntersectionLe k ↔ G.HasThresholdIntersectionLe k := by
  rw [hasThresholdIntersectionLe_iff_hasThresholdDimensionLe_compl, compl_join_eq_sum_compl,
    compl_top, hasThresholdDimensionLe_sum_bot_iff, hasThresholdDimensionLe_compl_iff]

/-- Prepending a complete join with `⊤ : SimpleGraph W` preserves and reflects
`HasThresholdIntersectionLe` when both `V` and `W` are finite. -/
theorem hasThresholdIntersectionLe_top_join_iff [Finite V] [Finite W] {G : SimpleGraph V} {k : ℕ} :
    ((⊤ : SimpleGraph W).join G).HasThresholdIntersectionLe k ↔ G.HasThresholdIntersectionLe k :=
  Iso.joinComm.hasThresholdIntersectionLe_iff.trans hasThresholdIntersectionLe_join_top_iff

private lemma starWeightedThresholdGraph_adj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v x y : V) :
    (weightedThresholdGraph
      (fun u ↦ if u = v then (2 : ℝ) else if G.Adj v u then 0 else -2) 1).Adj x y ↔
        x ≠ y ∧ ((x = v ∧ G.Adj v y) ∨ (y = v ∧ G.Adj v x)) := by
  rw [weightedThresholdGraph_adj]
  refine and_congr_right fun hxy ↦ ?_
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact (hxy (hxv.trans hyv.symm)).elim
  · subst hxv
    by_cases hadj : G.Adj x y <;> simp [hyv, hadj]
  · subst hyv
    by_cases hadj : G.Adj y x <;> simp [hxv, hadj]
  · by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y <;> simp [hxv, hyv, h1, h2] <;> norm_num

/-- Every finite simple graph `G` can be covered by `Nat.card V - G.indepNum` star-like threshold
subgraphs centered outside a maximum independent set. -/
theorem hasThresholdDimensionLe_natCard_sub_indepNum [Finite V] (G : SimpleGraph V) :
    G.HasThresholdDimensionLe (Nat.card V - G.indepNum) := by
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  let S : Finset V := Finset.univ \ I
  have hIcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  have hScard : Fintype.card S = Nat.card V - G.indepNum := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hIcard]
  let e : Fin (Nat.card V - G.indepNum) ≃ S := (Fintype.equivFinOfCardEq hScard).symm
  let T : Fin (Nat.card V - G.indepNum) → SimpleGraph V := fun i ↦
    weightedThresholdGraph
      (fun u ↦ if u = (e i).val then (2 : ℝ) else if G.Adj (e i).val u then 0 else -2) 1
  refine ⟨T, fun i ↦ isThresholdGraph_weightedThresholdGraph _ _, le_antisymm ?_ ?_⟩
  · refine iSup_le fun i x y hadj ↦ ?_
    rcases ((starWeightedThresholdGraph_adj (e i).val x y).mp hadj).2 with
      ⟨rfl, hxy⟩ | ⟨rfl, hyx⟩
    · exact hxy
    · exact hyx.symm
  · intro x y hadj
    rw [iSup_adj]
    by_cases hxI : x ∈ I
    · have hyS : y ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h ↦
        hI.isIndepSet hxI h hadj.ne hadj⟩
      let i : Fin (Nat.card V - G.indepNum) := e.symm ⟨y, hyS⟩
      refine ⟨i, (starWeightedThresholdGraph_adj (e i).val x y).mpr ⟨hadj.ne, .inr ?_⟩⟩
      have hei : (e i).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyS⟩)
      exact ⟨hei.symm, hei ▸ hadj.symm⟩
    · have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩
      let i : Fin (Nat.card V - G.indepNum) := e.symm ⟨x, hxS⟩
      refine ⟨i, (starWeightedThresholdGraph_adj (e i).val x y).mpr ⟨hadj.ne, .inl ?_⟩⟩
      have hei : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      exact ⟨hei.symm, hei ▸ hadj⟩

/-- Every finite simple graph `G` is an intersection of `Nat.card V - G.cliqueNum` threshold
graphs. -/
theorem hasThresholdIntersectionLe_natCard_sub_cliqueNum [Finite V] (G : SimpleGraph V) :
    G.HasThresholdIntersectionLe (Nat.card V - G.cliqueNum) := by
  rw [hasThresholdIntersectionLe_iff_hasThresholdDimensionLe_compl, ← indepNum_compl]
  exact Gᶜ.hasThresholdDimensionLe_natCard_sub_indepNum

end ThresholdCover

/-! ### Threshold dimension and threshold intersection number -/

section Invariants

variable {V W : Type*}

/-- The *threshold dimension* `G.thresholdDimension` of a simple graph `G`: the minimum
number `k` of threshold graphs on `V` whose union equals `G`. -/
@[expose]
noncomputable def thresholdDimension (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasThresholdDimensionLe k}

/-- Definitional expansion of `SimpleGraph.thresholdDimension`. -/
lemma thresholdDimension_def (G : SimpleGraph V) :
    G.thresholdDimension = sInf {k : ℕ | G.HasThresholdDimensionLe k} := rfl

/-- Every finite simple graph `G` admits a threshold cover of size `G.thresholdDimension`. -/
theorem hasThresholdDimensionLe_thresholdDimension [Finite V] (G : SimpleGraph V) :
    G.HasThresholdDimensionLe G.thresholdDimension :=
  Nat.sInf_mem (s := {k : ℕ | G.HasThresholdDimensionLe k})
    ⟨Nat.card V - G.indepNum, G.hasThresholdDimensionLe_natCard_sub_indepNum⟩

/-- `G.thresholdDimension ≤ k` if and only if `G.HasThresholdDimensionLe k`. -/
@[simp, grind =]
theorem thresholdDimension_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.thresholdDimension ≤ k ↔ G.HasThresholdDimensionLe k :=
  ⟨G.hasThresholdDimensionLe_thresholdDimension.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- `k ≤ G.thresholdDimension` if and only if every threshold cover of `G` has size at least `k`.
-/
theorem le_thresholdDimension_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.thresholdDimension ↔ ∀ m : ℕ, G.HasThresholdDimensionLe m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (thresholdDimension_le_iff.mpr hm),
    fun h ↦ h _ G.hasThresholdDimensionLe_thresholdDimension⟩

/-- Graph isomorphisms preserve `SimpleGraph.thresholdDimension`. -/
theorem Iso.thresholdDimension_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.thresholdDimension = H.thresholdDimension :=
  le_antisymm
    (thresholdDimension_le_iff.mpr (e.hasThresholdDimensionLe_iff.mpr
      H.hasThresholdDimensionLe_thresholdDimension))
    (thresholdDimension_le_iff.mpr (e.hasThresholdDimensionLe_iff.mp
      G.hasThresholdDimensionLe_thresholdDimension))

/-- Induced graph embeddings satisfy `G.thresholdDimension ≤ H.thresholdDimension`. -/
theorem Embedding.thresholdDimension_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : G.thresholdDimension ≤ H.thresholdDimension :=
  thresholdDimension_le_iff.mpr
    (f.hasThresholdDimensionLe H.hasThresholdDimensionLe_thresholdDimension)

/-- Induced subgraphs satisfy `(G.induce S).thresholdDimension ≤ G.thresholdDimension`. -/
theorem thresholdDimension_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).thresholdDimension ≤ G.thresholdDimension :=
  (Embedding.induce S).thresholdDimension_le

/-- `G.thresholdDimension = 0` if and only if `G = ⊥`. -/
theorem thresholdDimension_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.thresholdDimension = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, thresholdDimension_le_iff, hasThresholdDimensionLe_zero_iff]

/-- The edgeless graph `⊥` has threshold dimension `0`. -/
@[simp]
theorem thresholdDimension_bot [Finite V] : (⊥ : SimpleGraph V).thresholdDimension = 0 :=
  thresholdDimension_eq_zero_iff.mpr rfl

/-- `G.thresholdDimension ≤ 1` if and only if `G` is a threshold graph. -/
theorem thresholdDimension_le_one_iff [Finite V] {G : SimpleGraph V} :
    G.thresholdDimension ≤ 1 ↔ G.IsThresholdGraph :=
  thresholdDimension_le_iff.trans hasThresholdDimensionLe_one_iff

/-- `G.thresholdDimension = 1` if and only if `G` is a nonempty-edge threshold graph (`G ≠ ⊥`). -/
theorem thresholdDimension_eq_one_iff [Finite V] {G : SimpleGraph V} :
    G.thresholdDimension = 1 ↔ G.IsThresholdGraph ∧ G ≠ ⊥ := by
  rw [← thresholdDimension_le_one_iff, ne_eq, ← thresholdDimension_eq_zero_iff]
  omega

/-- Disjointly adjoining an edgeless graph `⊥ : SimpleGraph W` preserves threshold dimension. -/
@[simp]
theorem thresholdDimension_sum_bot [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊥ : SimpleGraph W)).thresholdDimension = G.thresholdDimension := by
  simp only [thresholdDimension_def, hasThresholdDimensionLe_sum_bot_iff]

/-- Disjointly prepending an edgeless graph `⊥ : SimpleGraph W` preserves threshold dimension. -/
@[simp]
theorem thresholdDimension_bot_sum [Finite V] (G : SimpleGraph V) :
    ((⊥ : SimpleGraph W) ⊕g G).thresholdDimension = G.thresholdDimension := by
  simp only [thresholdDimension_def, hasThresholdDimensionLe_bot_sum_iff]

private lemma thresholdGraph_sum_not_both_edges {G : SimpleGraph V} {H : SimpleGraph W}
    {T : SimpleGraph (V ⊕ W)} (hT : T.IsThresholdGraph) (hle : T ≤ G ⊕g H) :
    (∀ u₁ u₂ : V, ¬ T.Adj (.inl u₁) (.inl u₂)) ∨
      (∀ w₁ w₂ : W, ¬ T.Adj (.inr w₁) (.inr w₂)) := by
  by_contra! hboth
  rcases hboth with ⟨⟨u₁, u₂, hu⟩, ⟨w₁, w₂, hw⟩⟩
  have hno₁ : ¬ T.Adj (.inl u₁) (.inr w₁) := fun h ↦ not_adj_sum_inl_inr u₁ w₁ (hle h)
  have hno₂ : ¬ T.Adj (.inl u₁) (.inr w₂) := fun h ↦ not_adj_sum_inl_inr u₁ w₂ (hle h)
  have hno₃ : ¬ T.Adj (.inl u₂) (.inr w₁) := fun h ↦ not_adj_sum_inl_inr u₂ w₁ (hle h)
  have hno₄ : ¬ T.Adj (.inl u₂) (.inr w₂) := fun h ↦ not_adj_sum_inl_inr u₂ w₂ (hle h)
  exact not_isThresholdGraph_twoK2Graph
    ((twoK2GraphEmbedding hu hw hno₁ hno₂ hno₃ hno₄).isThresholdGraph hT)

/-- Threshold dimension is additive under disjoint union of finite simple graphs:
`(G ⊕g H).thresholdDimension = G.thresholdDimension + H.thresholdDimension`. -/
theorem thresholdDimension_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).thresholdDimension = G.thresholdDimension + H.thresholdDimension := by
  classical
  apply le_antisymm
  · exact thresholdDimension_le_iff.mpr
      (G.hasThresholdDimensionLe_thresholdDimension.sum
        H.hasThresholdDimensionLe_thresholdDimension)
  · obtain ⟨T, hT, hsup⟩ := (G ⊕g H).hasThresholdDimensionLe_thresholdDimension
    let k := (G ⊕g H).thresholdDimension
    let S₁ : Finset (Fin k) :=
      Finset.univ.filter fun i ↦ ∃ u₁ u₂ : V, (T i).Adj (.inl u₁) (.inl u₂)
    let S₂ : Finset (Fin k) :=
      Finset.univ.filter fun i ↦ ∃ w₁ w₂ : W, (T i).Adj (.inr w₁) (.inr w₂)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      obtain ⟨u₁, u₂, hu⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨w₁, w₂, hw⟩ := (Finset.mem_filter.mp hi₂).2
      have hle : T i ≤ G ⊕g H := hsup ▸ le_iSup T i
      rcases thresholdGraph_sum_not_both_edges (hT i) hle with hL | hR
      · exact hL u₁ u₂ hu
      · exact hR w₁ w₂ hw
    have hG_le : G.thresholdDimension ≤ S₁.card := by
      let e₁ : Fin S₁.card ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
      rw [thresholdDimension_le_iff]
      refine ⟨fun r ↦ (T (e₁ r).val).comap Sum.inl,
        fun r ↦ (Embedding.comap ⟨Sum.inl, Sum.inl_injective⟩ _).isThresholdGraph (hT _), ?_⟩
      ext u v
      simp only [iSup_adj, comap_adj]
      constructor
      · rintro ⟨r, hr⟩
        have hle : T (e₁ r).val ≤ G ⊕g H := hsup ▸ le_iSup T (e₁ r).val
        exact sum_adj_inl.mp (hle hr)
      · intro huv
        have hadj : (G ⊕g H).Adj (.inl u) (.inl v) := sum_adj_inl.mpr huv
        obtain ⟨i, hi⟩ := iSup_adj.mp (hsup.symm ▸ hadj)
        have hiS₁ : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hi⟩
        refine ⟨e₁.symm ⟨i, hiS₁⟩, ?_⟩
        simpa only [Equiv.apply_symm_apply] using hi
    have hH_le : H.thresholdDimension ≤ S₂.card := by
      let e₂ : Fin S₂.card ≃ S₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
      rw [thresholdDimension_le_iff]
      refine ⟨fun r ↦ (T (e₂ r).val).comap Sum.inr,
        fun r ↦ (Embedding.comap ⟨Sum.inr, Sum.inr_injective⟩ _).isThresholdGraph (hT _), ?_⟩
      ext u v
      simp only [iSup_adj, comap_adj]
      constructor
      · rintro ⟨r, hr⟩
        have hle : T (e₂ r).val ≤ G ⊕g H := hsup ▸ le_iSup T (e₂ r).val
        exact sum_adj_inr.mp (hle hr)
      · intro huv
        have hadj : (G ⊕g H).Adj (.inr u) (.inr v) := sum_adj_inr.mpr huv
        obtain ⟨i, hi⟩ := iSup_adj.mp (hsup.symm ▸ hadj)
        have hiS₂ : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hi⟩
        refine ⟨e₂.symm ⟨i, hiS₂⟩, ?_⟩
        simpa only [Equiv.apply_symm_apply] using hi
    have hcard : S₁.card + S₂.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    omega

/-- The *threshold intersection number* `G.thresholdIntersectionNumber` of a simple graph `G`:
the minimum number `k` of threshold graphs on `V` whose intersection equals `G`. -/
@[expose]
noncomputable def thresholdIntersectionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasThresholdIntersectionLe k}

/-- Definitional expansion of `SimpleGraph.thresholdIntersectionNumber`. -/
lemma thresholdIntersectionNumber_def (G : SimpleGraph V) :
    G.thresholdIntersectionNumber = sInf {k : ℕ | G.HasThresholdIntersectionLe k} := rfl

/-- Every finite simple graph `G` admits a threshold intersection representation of size
`G.thresholdIntersectionNumber`. -/
theorem hasThresholdIntersectionLe_thresholdIntersectionNumber [Finite V] (G : SimpleGraph V) :
    G.HasThresholdIntersectionLe G.thresholdIntersectionNumber :=
  Nat.sInf_mem (s := {k : ℕ | G.HasThresholdIntersectionLe k})
    ⟨Nat.card V - G.cliqueNum, G.hasThresholdIntersectionLe_natCard_sub_cliqueNum⟩

/-- `G.thresholdIntersectionNumber ≤ k` if and only if `G.HasThresholdIntersectionLe k`. -/
@[simp, grind =]
theorem thresholdIntersectionNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.thresholdIntersectionNumber ≤ k ↔ G.HasThresholdIntersectionLe k :=
  ⟨G.hasThresholdIntersectionLe_thresholdIntersectionNumber.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- `k ≤ G.thresholdIntersectionNumber` if and only if every threshold intersection of `G` has
size at least `k`. -/
theorem le_thresholdIntersectionNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.thresholdIntersectionNumber ↔ ∀ m : ℕ, G.HasThresholdIntersectionLe m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (thresholdIntersectionNumber_le_iff.mpr hm),
    fun h ↦ h _ G.hasThresholdIntersectionLe_thresholdIntersectionNumber⟩

/-- Duality between threshold intersection number and threshold dimension of the complement. -/
theorem thresholdIntersectionNumber_eq_thresholdDimension_compl [Finite V] (G : SimpleGraph V) :
    G.thresholdIntersectionNumber = Gᶜ.thresholdDimension := by
  simp only [thresholdIntersectionNumber_def, thresholdDimension_def,
    hasThresholdIntersectionLe_iff_hasThresholdDimensionLe_compl]

/-- The threshold dimension of `Gᶜ` equals the threshold intersection number of `G`. -/
theorem thresholdDimension_compl [Finite V] (G : SimpleGraph V) :
    Gᶜ.thresholdDimension = G.thresholdIntersectionNumber :=
  G.thresholdIntersectionNumber_eq_thresholdDimension_compl.symm

/-- The threshold intersection number of `Gᶜ` equals the threshold dimension of `G`. -/
theorem thresholdIntersectionNumber_compl [Finite V] (G : SimpleGraph V) :
    Gᶜ.thresholdIntersectionNumber = G.thresholdDimension := by
  rw [thresholdIntersectionNumber_eq_thresholdDimension_compl, compl_compl]

/-- Graph isomorphisms preserve `SimpleGraph.thresholdIntersectionNumber`. -/
theorem Iso.thresholdIntersectionNumber_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.thresholdIntersectionNumber = H.thresholdIntersectionNumber := by
  rw [thresholdIntersectionNumber_eq_thresholdDimension_compl,
    thresholdIntersectionNumber_eq_thresholdDimension_compl]
  exact e.compl.thresholdDimension_eq

/-- Induced graph embeddings satisfy
`G.thresholdIntersectionNumber ≤ H.thresholdIntersectionNumber`. -/
theorem Embedding.thresholdIntersectionNumber_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) :
    G.thresholdIntersectionNumber ≤ H.thresholdIntersectionNumber :=
  thresholdIntersectionNumber_le_iff.mpr
    (f.hasThresholdIntersectionLe H.hasThresholdIntersectionLe_thresholdIntersectionNumber)

/-- Induced subgraphs satisfy
`(G.induce S).thresholdIntersectionNumber ≤ G.thresholdIntersectionNumber`. -/
theorem thresholdIntersectionNumber_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).thresholdIntersectionNumber ≤ G.thresholdIntersectionNumber :=
  (Embedding.induce S).thresholdIntersectionNumber_le

/-- `G.thresholdIntersectionNumber = 0` if and only if `G = ⊤`. -/
theorem thresholdIntersectionNumber_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.thresholdIntersectionNumber = 0 ↔ G = ⊤ := by
  rw [← Nat.le_zero, thresholdIntersectionNumber_le_iff, hasThresholdIntersectionLe_zero_iff]

/-- The complete graph `⊤` has threshold intersection number `0`. -/
@[simp]
theorem thresholdIntersectionNumber_top [Finite V] :
    (⊤ : SimpleGraph V).thresholdIntersectionNumber = 0 :=
  thresholdIntersectionNumber_eq_zero_iff.mpr rfl

/-- `G.thresholdIntersectionNumber ≤ 1` if and only if `G` is a threshold graph. -/
theorem thresholdIntersectionNumber_le_one_iff [Finite V] {G : SimpleGraph V} :
    G.thresholdIntersectionNumber ≤ 1 ↔ G.IsThresholdGraph :=
  thresholdIntersectionNumber_le_iff.trans hasThresholdIntersectionLe_one_iff

/-- `G.thresholdIntersectionNumber = 1` if and only if `G` is a non-complete threshold graph
(`G ≠ ⊤`). -/
theorem thresholdIntersectionNumber_eq_one_iff [Finite V] {G : SimpleGraph V} :
    G.thresholdIntersectionNumber = 1 ↔ G.IsThresholdGraph ∧ G ≠ ⊤ := by
  rw [← thresholdIntersectionNumber_le_one_iff, ne_eq, ← thresholdIntersectionNumber_eq_zero_iff]
  omega

/-- Taking the complete join with `⊤ : SimpleGraph W` preserves threshold intersection number. -/
@[simp]
theorem thresholdIntersectionNumber_join_top [Finite V] [Finite W] (G : SimpleGraph V) :
    (G.join (⊤ : SimpleGraph W)).thresholdIntersectionNumber = G.thresholdIntersectionNumber := by
  simp only [thresholdIntersectionNumber_def, hasThresholdIntersectionLe_join_top_iff]

/-- Prepending a complete join with `⊤ : SimpleGraph W` preserves threshold intersection number. -/
@[simp]
theorem thresholdIntersectionNumber_top_join [Finite V] [Finite W] (G : SimpleGraph V) :
    ((⊤ : SimpleGraph W).join G).thresholdIntersectionNumber = G.thresholdIntersectionNumber := by
  simp only [thresholdIntersectionNumber_def, hasThresholdIntersectionLe_top_join_iff]

end Invariants

/-! ### The Chvátal–Hammer theorem -/

section ChvatalHammer

variable {V : Type*}

/-- Every finite simple graph `G` has `G.thresholdDimension ≤ Nat.card V - G.indepNum`. -/
theorem thresholdDimension_le_natCard_sub_indepNum [Finite V] (G : SimpleGraph V) :
    G.thresholdDimension ≤ Nat.card V - G.indepNum :=
  thresholdDimension_le_iff.mpr G.hasThresholdDimensionLe_natCard_sub_indepNum

/-- For every finite triangle-free simple graph `G`,
`Nat.card V - G.indepNum ≤ G.thresholdDimension`. -/
theorem CliqueFree.natCard_sub_indepNum_le_thresholdDimension [Finite V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : Nat.card V - G.indepNum ≤ G.thresholdDimension := by
  by_cases hne : Nonempty V
  · let _ := Fintype.ofFinite V
    classical
    obtain ⟨T, hT, hsup⟩ := G.hasThresholdDimensionLe_thresholdDimension
    have hstar : ∀ i : Fin G.thresholdDimension,
        ∃ c : V, ∀ ⦃u v : V⦄, (T i).Adj u v → u = c ∨ v = c := fun i ↦
      (hT i).exists_star_center (hcf.anti (hsup ▸ le_iSup T i))
    choose c hc using hstar
    let C : Finset V := Finset.univ.image c
    have hCcard : C.card ≤ G.thresholdDimension :=
      Finset.card_image_le.trans_eq (Finset.card_fin G.thresholdDimension)
    have hIndep : G.IsIndepSet ((Finset.univ \ C : Finset V) : Set V) := by
      intro u hu v hv _ hadj
      have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
      have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
      obtain ⟨i, hi⟩ := iSup_adj.mp (hsup.symm ▸ hadj)
      rcases hc i hi with rfl | rfl
      · exact huC (Finset.mem_image_of_mem c (Finset.mem_univ i))
      · exact hvC (Finset.mem_image_of_mem c (Finset.mem_univ i))
    have hI_le : (Finset.univ \ C).card ≤ G.indepNum := hIndep.card_le_indepNum
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ] at hI_le
    have hC_le : C.card ≤ Fintype.card V := C.card_le_univ
    rw [Nat.card_eq_fintype_card]
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [Nat.card_of_isEmpty, Nat.zero_sub]
    exact Nat.zero_le _

/-- **Chvátal–Hammer Theorem**: every finite triangle-free simple graph `G` satisfies
`G.thresholdDimension = Nat.card V - G.indepNum`. -/
theorem CliqueFree.thresholdDimension_eq_natCard_sub_indepNum [Finite V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : G.thresholdDimension = Nat.card V - G.indepNum :=
  le_antisymm G.thresholdDimension_le_natCard_sub_indepNum
    hcf.natCard_sub_indepNum_le_thresholdDimension

/-- On a finite nonempty vertex type `V`, `G.thresholdDimension ≤ Nat.card V - 1`. -/
theorem thresholdDimension_le_card_sub_one_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.thresholdDimension ≤ Nat.card V - 1 := by
  have hpos : 1 ≤ G.indepNum := by
    have hne : Gᶜ.cliqueNum ≠ 0 := Gᶜ.cliqueNum_ne_zero_of_finite
    rw [cliqueNum_compl] at hne
    exact Nat.pos_of_ne_zero hne
  exact G.thresholdDimension_le_natCard_sub_indepNum.trans (Nat.sub_le_sub_left hpos _)

/-- On a finite nonempty vertex type `V`, `G.thresholdIntersectionNumber ≤ Nat.card V - 1`. -/
theorem thresholdIntersectionNumber_le_card_sub_one_of_nonempty [Finite V] [Nonempty V]
    (G : SimpleGraph V) : G.thresholdIntersectionNumber ≤ Nat.card V - 1 := by
  rw [thresholdIntersectionNumber_eq_thresholdDimension_compl]
  exact Gᶜ.thresholdDimension_le_card_sub_one_of_nonempty

end ChvatalHammer

/-! ### Pairwise-`2K₂` lower bound -/

section TwoK2LowerBound

variable {V : Type*}

/-- **Pairwise-`2K₂` edge lower bound** on `HasThresholdDimensionLe`: `k` edges `(u i, v i)` with
no cross-edges between distinct pairs force any threshold cover of `G` to have size at least `k`.
-/
theorem le_hasThresholdDimensionLe_of_pairwise_twoK2 {G : SimpleGraph V} {k m : ℕ}
    (u v : Fin k → V) (hadj : ∀ i, G.Adj (u i) (v i))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (u i) (u j) ∧ ¬ G.Adj (u i) (v j) ∧
      ¬ G.Adj (v i) (u j) ∧ ¬ G.Adj (v i) (v j)) :
    G.HasThresholdDimensionLe m → k ≤ m := by
  rintro ⟨T, hT, hsup⟩
  have hcov : ∀ i : Fin k, ∃ r : Fin m, (T r).Adj (u i) (v i) := fun i ↦
    iSup_adj.mp (hsup.symm ▸ hadj i)
  choose f hf using hcov
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hle : T (f i) ≤ G := hsup ▸ le_iSup T (f i)
    obtain ⟨h1, h2, h3, h4⟩ := hcross i j hne
    let emb : twoK2Graph ↪g T (f i) := twoK2GraphEmbedding
      (hf i) (hij ▸ hf j) (fun h ↦ h1 (hle h)) (fun h ↦ h2 (hle h))
      (fun h ↦ h3 (hle h)) (fun h ↦ h4 (hle h))
    exact not_isThresholdGraph_twoK2Graph (emb.isThresholdGraph (hT (f i)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- **Pairwise-`2K₂` edge lower bound** on `thresholdDimension`. -/
theorem le_thresholdDimension_of_pairwise_twoK2 [Finite V] {G : SimpleGraph V} {k : ℕ}
    (u v : Fin k → V) (hadj : ∀ i, G.Adj (u i) (v i))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (u i) (u j) ∧ ¬ G.Adj (u i) (v j) ∧
      ¬ G.Adj (v i) (u j) ∧ ¬ G.Adj (v i) (v j)) :
    k ≤ G.thresholdDimension :=
  le_hasThresholdDimensionLe_of_pairwise_twoK2 u v hadj hcross
    G.hasThresholdDimensionLe_thresholdDimension

end TwoK2LowerBound

/-! ### Concrete threshold-dimension witnesses (`C₄`, `2K₂`, `P₄`) -/

section Witnesses

private lemma indepNum_le_of_paired_adj {k : ℕ} (G : SimpleGraph (Fin (2 * k)))
    (hpair : ∀ i : Fin k, G.Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩) :
    G.indepNum ≤ k := by
  refine csSup_le' fun n ⟨s, hs, hcard⟩ ↦ ?_
  rw [← hcard]
  let f : s → Fin k := fun v ↦ ⟨v.val.val / 2, by omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
    by_contra hne
    have hdiv : u.val / 2 = v.val / 2 := congrArg Fin.val heq
    have hadj_q := hpair ⟨u.val / 2, by omega⟩
    have huv_ne : u ≠ v := fun h ↦ hne (Subtype.ext h)
    have hcase : (u = ⟨2 * (u.val / 2), by omega⟩ ∧ v = ⟨2 * (u.val / 2) + 1, by omega⟩) ∨
        (v = ⟨2 * (u.val / 2), by omega⟩ ∧ u = ⟨2 * (u.val / 2) + 1, by omega⟩) := by
      rcases Nat.even_or_odd' u.val with ⟨a, hu_eq | hu_eq⟩ <;>
        rcases Nat.even_or_odd' v.val with ⟨b, hv_eq | hv_eq⟩
      · exact (huv_ne (Fin.ext (by omega))).elim
      · exact .inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · exact .inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · exact (huv_ne (Fin.ext (by omega))).elim
    rcases hcase with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
    · rw [← hu_eq, ← hv_eq] at hadj_q
      exact hs hu hv huv_ne hadj_q
    · rw [← hu_eq, ← hv_eq] at hadj_q
      exact hs hv hu huv_ne.symm hadj_q
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

private lemma indepNum_eq_of_paired_adj {k : ℕ} (G : SimpleGraph (Fin (2 * k)))
    (hpair : ∀ i : Fin k, G.Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩)
    (I : Finset (Fin (2 * k))) (hI : G.IsIndepSet (I : Set (Fin (2 * k)))) (hcard : I.card = k) :
    G.indepNum = k :=
  le_antisymm (indepNum_le_of_paired_adj G hpair) (le_of_eq_of_le hcard.symm hI.card_le_indepNum)

private lemma indepNum_cycleGraph_four : (cycleGraph 4).indepNum = 2 :=
  indepNum_eq_of_paired_adj (k := 2) (cycleGraph 4) (fun i ↦ by fin_cases i <;> decide) {0, 2}
    (fun u hu v hv hne ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact (hne rfl).elim | decide)
    (by decide)

/-- The `4`-cycle `cycleGraph 4` has threshold dimension `2`. -/
theorem thresholdDimension_cycleGraph_four : (cycleGraph 4).thresholdDimension = 2 := by
  have hcf : (cycleGraph 4).CliqueFree 3 := fun s hs ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact (by decide : ∀ x y z : Fin 4,
      ¬ ((cycleGraph 4).Adj x y ∧ (cycleGraph 4).Adj x z ∧ (cycleGraph 4).Adj y z))
      a b c ⟨hab, hac, hbc⟩
  rw [hcf.thresholdDimension_eq_natCard_sub_indepNum, Nat.card_fin, indepNum_cycleGraph_four]

/-- The graph `twoK2Graph` (`2K₂`) has threshold dimension `2`. -/
theorem thresholdDimension_twoK2Graph : twoK2Graph.thresholdDimension = 2 := by
  apply le_antisymm
  · rw [thresholdDimension_le_iff]
    let T : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 2)
      | 0 => (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))
      | 1 => (⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    refine ⟨T, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact isThresholdGraph_top.sum_bot (Fin 2)
      · exact isThresholdGraph_bot_sum_iff.mpr isThresholdGraph_top
    · rw [twoK2Graph_def]
      ext (u | u) (v | v) <;> simp [T, Fin.exists_fin_two]
  · by_contra! hlt
    have hle : twoK2Graph.thresholdDimension ≤ 1 := by omega
    exact not_isThresholdGraph_twoK2Graph (thresholdDimension_le_one_iff.mp hle)

/-- The `4`-cycle `cycleGraph 4` has threshold intersection number `2`. -/
theorem thresholdIntersectionNumber_cycleGraph_four :
    (cycleGraph 4).thresholdIntersectionNumber = 2 := by
  rw [thresholdIntersectionNumber_eq_thresholdDimension_compl,
    twoK2GraphIsoComplCycleFour.symm.thresholdDimension_eq]
  exact thresholdDimension_twoK2Graph

/-- The graph `twoK2Graph` (`2K₂`) has threshold intersection number `2`. -/
theorem thresholdIntersectionNumber_twoK2Graph : twoK2Graph.thresholdIntersectionNumber = 2 := by
  rw [thresholdIntersectionNumber_eq_thresholdDimension_compl,
    twoK2GraphIsoComplCycleFour.compl.thresholdDimension_eq, compl_compl]
  exact thresholdDimension_cycleGraph_four

/-- The `4`-vertex path `pathGraph 4` has threshold dimension `2`. -/
theorem thresholdDimension_pathGraph_four : (pathGraph 4).thresholdDimension = 2 := by
  have hcf : (pathGraph 4).CliqueFree 3 := cliqueFree_hasse_three (α := Fin 4)
  rw [hcf.thresholdDimension_eq_natCard_sub_indepNum, Nat.card_fin, indepNum_pathGraph_four]

/-- The `4`-vertex path `pathGraph 4` has threshold intersection number `2`. -/
theorem thresholdIntersectionNumber_pathGraph_four :
    (pathGraph 4).thresholdIntersectionNumber = 2 := by
  rw [thresholdIntersectionNumber_eq_thresholdDimension_compl,
    pathGraphFourComplIso.symm.thresholdDimension_eq]
  exact thresholdDimension_pathGraph_four

end Witnesses

end SimpleGraph
