module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition

import Mathlib.Algebra.BigOperators.Fin

/-!
# Threshold Graph Creation Sequences, Characterization, and Block-Run Normal Forms

This module develops the binary `List Bool` creation-sequence model for finite threshold graphs on
canonical `SimpleGraph` carriers (building on
`PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition`), proving connectivity and canonical
creation-sequence uniqueness, exact enumeration of unlabeled connected threshold graphs, positive
block-run normal forms, and `[Nontrivial]` separation witnesses on `Fin 4`:

1. **Creation threshold graphs & exponential weights (`def:sg_creation_threshold`)**:
   - `SimpleGraph.creationThresholdGraph` on `Fin b.length` for `b : List Bool`, wrapping
     `SimpleGraph.thresholdSeqGraph`, with decidable adjacency, `creationThresholdGraph_def`, and
     `@[simp, grind =] creationThresholdGraph_adj`.
   - Realization as a weighted threshold graph with exponential weights
     `if b[i.1] then (2 ^ (i : ℕ) : ℝ) else -(2 ^ (i : ℕ) : ℝ)` at threshold `0`
     (`SimpleGraph.creationThresholdGraph_eq_weightedThresholdGraph`,
     `SimpleGraph.isThresholdGraph_creationThresholdGraph`).
2. **Chvátal–Hammer characterization (`thm:sg_chvatal_hammer`)**:
   - Exclusion of `pathGraph 4`, `cycleGraph 4`, and `twoK2Graph`
     (`SimpleGraph.isEmpty_pathGraph_four_of_isThresholdGraph`,
     `SimpleGraph.isEmpty_cycleGraph_four_of_isThresholdGraph`,
     `SimpleGraph.isEmpty_twoK2Graph_of_isThresholdGraph`) and the extreme-vertex dichotomy
     (`SimpleGraph.exists_isolated_or_isUniversal_of_isEmpty_forbidden`).
   - Equivalence of `IsThresholdGraph`, `{P₄, C₄, 2K₂}`-freeness, and isomorphism to
     `creationThresholdGraph b` with initial `false` on finite vertex types
     (`SimpleGraph.exists_creationThresholdGraph_iso_of_isEmpty_forbidden`,
     `SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden`,
     `SimpleGraph.isThresholdGraph_iff_exists_creationThresholdGraph`,
     `SimpleGraph.tfae_isThresholdGraph_creation`).
3. **Connectedness, uniqueness, canonical sequences, and exact count
   (`thm:sg_creation_uniqueness_count`)**:
   - `SimpleGraph.connected_creationThresholdGraph_iff`,
     `SimpleGraph.creationThresholdGraph_iso_iff`.
   - `SimpleGraph.completeCreationSeq` and `SimpleGraph.starCreationSeq`, realizing `⊤` and
     `starGraph ⟨n - 1, _⟩`.
   - `SimpleGraph.connectedThresholdIsoSetoid` and exact enumeration `2 ^ (n - 2)` of connected
     threshold graphs on `Fin n` modulo graph isomorphism for `2 ≤ n`
     (`SimpleGraph.natCard_quotient_connectedThresholdIsoSetoid`,
     `SimpleGraph.card_quotient_connectedThresholdIsoSetoid`).
4. **Positive block-run normal forms (`def:sg_block_binary_string`, `thm:sg_block_run_unique`)**:
   - `SimpleGraph.blockBinaryString`, length/head/last/connectedness formulas, existence for finite
     connected threshold graphs on at least `2` vertices
     (`SimpleGraph.exists_blockBinaryString_of_connected`), parameter injectivity
     (`SimpleGraph.blockBinaryString_inj`,
     `SimpleGraph.iso_creationThresholdGraph_blockBinaryString_iff`), and block-run realizations of
     `completeCreationSeq` and `starCreationSeq`.
5. **Concrete `[Nontrivial]` separation witnesses (`prop:sg_threshold_creation_witnesses`)**:
   - Explicit isomorphism `diamondGraph ≃g creationThresholdGraph [false, false, true, true]` and
     non-isomorphism of `0011` (`diamondGraph`) and `0101`.

## Main declarations

- `SimpleGraph.creationThresholdGraph`,
  `SimpleGraph.creationThresholdGraph_eq_weightedThresholdGraph`,
  `SimpleGraph.isThresholdGraph_creationThresholdGraph`
- `SimpleGraph.isEmpty_pathGraph_four_of_isThresholdGraph`,
  `SimpleGraph.isEmpty_cycleGraph_four_of_isThresholdGraph`,
  `SimpleGraph.isEmpty_twoK2Graph_of_isThresholdGraph`,
  `SimpleGraph.exists_isolated_or_isUniversal_of_isEmpty_forbidden`
- `SimpleGraph.exists_creationThresholdGraph_iso_of_isEmpty_forbidden`,
  `SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden`,
  `SimpleGraph.isThresholdGraph_iff_exists_creationThresholdGraph`,
  `SimpleGraph.tfae_isThresholdGraph_creation`
- `SimpleGraph.connected_creationThresholdGraph_iff`,
  `SimpleGraph.creationThresholdGraph_iso_iff`, `SimpleGraph.completeCreationSeq`,
  `SimpleGraph.starCreationSeq`, `SimpleGraph.connectedThresholdIsoSetoid`,
  `SimpleGraph.natCard_quotient_connectedThresholdIsoSetoid`,
  `SimpleGraph.card_quotient_connectedThresholdIsoSetoid`
- `SimpleGraph.blockBinaryString`, `SimpleGraph.length_blockBinaryString`,
  `SimpleGraph.exists_blockBinaryString_of_connected`, `SimpleGraph.blockBinaryString_inj`,
  `SimpleGraph.iso_creationThresholdGraph_blockBinaryString_iff`
- `SimpleGraph.diamondGraphIsoCreationThreshold`,
  `SimpleGraph.not_nonempty_iso_creationThresholdGraph_0011_0101`

## References

* Santanu Mandal, Ranjit Mehatari, *On the Seidel spectrum of threshold graphs*,
  arXiv:2101.03364 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section CreationThreshold

/-! ### Creation threshold graphs and exponential real-weight realization -/

/-- The creation threshold graph associated with a binary creation sequence `b : List Bool`:
vertices are `Fin b.length`, and distinct vertices `u ≠ v` are adjacent if and only if the later
creation bit `b[max u.1 v.1]` equals `true`. -/
@[expose]
def creationThresholdGraph (b : List Bool) : SimpleGraph (Fin b.length) :=
  thresholdSeqGraph (fun i : Fin b.length ↦ b[i.val])

/-- Decidable adjacency instance for `SimpleGraph.creationThresholdGraph`. -/
instance instDecidableRelCreationThresholdGraph (b : List Bool) :
    DecidableRel (creationThresholdGraph b).Adj :=
  inferInstanceAs (DecidableRel (thresholdSeqGraph (fun i : Fin b.length ↦ b[i.val])).Adj)

/-- Definitional expansion of `SimpleGraph.creationThresholdGraph`. -/
lemma creationThresholdGraph_def (b : List Bool) :
    creationThresholdGraph b =
      { Adj := fun u v : Fin b.length ↦
          u ≠ v ∧ b[max u.val v.val]'(max_lt u.isLt v.isLt) = true
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [max_comm] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  ext u v
  simp only [creationThresholdGraph, thresholdSeqGraph_adj, ne_eq]
  exact and_congr_right fun _ ↦ by simp

/-- Adjacency characterization of `SimpleGraph.creationThresholdGraph`. -/
@[simp, grind =]
theorem creationThresholdGraph_adj {b : List Bool} {u v : Fin b.length} :
    (creationThresholdGraph b).Adj u v ↔
      u ≠ v ∧ b[max u.val v.val]'(max_lt u.isLt v.isLt) = true := by
  simp only [creationThresholdGraph, thresholdSeqGraph_adj, ne_eq]
  exact and_congr_right fun _ ↦ by simp

/-- Every creation threshold graph `creationThresholdGraph b` is realized as a real-weighted
threshold graph at threshold `0` using exponential weights `± 2 ^ i`. -/
theorem creationThresholdGraph_eq_weightedThresholdGraph (b : List Bool) :
    creationThresholdGraph b =
      weightedThresholdGraph
        (fun i : Fin b.length ↦ if b[i.val] then (2 ^ (i : ℕ) : ℝ) else -(2 ^ (i : ℕ) : ℝ)) 0 := by
  simpa [creationThresholdGraph, Nat.cast_pow, Nat.cast_ofNat] using
    thresholdSeqGraph_eq_weightedThresholdGraph (fun i : Fin b.length ↦ b[i.val])

/-- Every creation threshold graph `creationThresholdGraph b` is a threshold graph. -/
@[simp]
theorem isThresholdGraph_creationThresholdGraph (b : List Bool) :
    (creationThresholdGraph b).IsThresholdGraph :=
  isThresholdGraph_thresholdSeqGraph (fun i : Fin b.length ↦ b[i.val])

end CreationThreshold

section ForbiddenAndCharacterization

/-! ### Forbidden induced subgraphs and the Chvátal–Hammer characterization -/

/-- No threshold graph contains `pathGraph 4` as an induced subgraph. -/
theorem isEmpty_pathGraph_four_of_isThresholdGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : IsEmpty (pathGraph 4 ↪g G) :=
  hG.isEmpty_pathGraph_four_embedding

/-- No threshold graph contains `cycleGraph 4` as an induced subgraph. -/
theorem isEmpty_cycleGraph_four_of_isThresholdGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : IsEmpty (cycleGraph 4 ↪g G) :=
  hG.isEmpty_cycleGraph_four_embedding

/-- No threshold graph contains `twoK2Graph` (`2K₂`) as an induced subgraph. -/
theorem isEmpty_twoK2Graph_of_isThresholdGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : IsEmpty (twoK2Graph ↪g G) :=
  hG.isEmpty_twoK2Graph_embedding

/-- Structural dichotomy for finite `{P₄, C₄, 2K₂}`-free graphs: every finite nonempty simple
graph excluding induced `pathGraph 4`, `cycleGraph 4`, and `twoK2Graph` possesses either an
isolated vertex or a universal vertex. -/
theorem exists_isolated_or_isUniversal_of_isEmpty_forbidden {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hP4 : IsEmpty (pathGraph 4 ↪g G)) (hC4 : IsEmpty (cycleGraph 4 ↪g G))
    (h2K2 : IsEmpty (twoK2Graph ↪g G)) :
    ∃ v : V, G.IsIsolated v ∨ G.IsUniversal v := by
  rcases exists_isolated_or_universal_of_free hP4 hC4 h2K2 with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, .inl fun _ h ↦ hv _ h⟩
  · exact ⟨v, .inr fun _ hne ↦ hv _ hne.symm⟩

private def thresholdSeqGraphIsoCreation {n : ℕ} (b : Fin n → Bool) :
    thresholdSeqGraph b ≃g creationThresholdGraph (List.ofFn b) where
  toEquiv := finCongr (List.length_ofFn (f := b)).symm
  map_rel_iff' {u v} := by
    simp only [creationThresholdGraph_adj, thresholdSeqGraph_adj, ne_eq, Fin.ext_iff,
      finCongr_apply, Fin.val_cast, List.getElem_ofFn]
    refine and_congr_right fun _ ↦ ?_
    have hmax : (⟨max u.val v.val, max_lt u.isLt v.isLt⟩ : Fin n) = max u v :=
      Fin.ext (by rcases le_total u v with h | h <;> simp [h])
    rw [hmax]

/-- **Chvátal–Hammer (forbidden subgraphs to creation sequence)**: every finite `{P₄, C₄, 2K₂}`-
free simple graph is isomorphic to `creationThresholdGraph b` for a binary creation sequence `b`
beginning with `false` whenever nonempty. -/
theorem exists_creationThresholdGraph_iso_of_isEmpty_forbidden {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP4 : IsEmpty (pathGraph 4 ↪g G)) (hC4 : IsEmpty (cycleGraph 4 ↪g G))
    (h2K2 : IsEmpty (twoK2Graph ↪g G)) :
    ∃ b : List Bool, (∀ h : 0 < b.length, b[0] = false) ∧
      Nonempty (G ≃g creationThresholdGraph b) := by
  cases nonempty_fintype V
  have hforb : IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧
      IsEmpty (twoK2Graph ↪g G) := ⟨hP4, hC4, h2K2⟩
  obtain ⟨b, hb0, ⟨e⟩⟩ := ((tfae_isThresholdGraph G).out 2 4).mp hforb
  refine ⟨List.ofFn b, fun h ↦ ?_, ⟨e.trans (thresholdSeqGraphIsoCreation b)⟩⟩
  rw [List.getElem_ofFn]
  exact hb0 (by simpa using h)

/-- **Chvátal–Hammer Forbidden-Subgraph Characterization**: a finite simple graph `G` is a
threshold graph if and only if none of `pathGraph 4`, `cycleGraph 4`, or `twoK2Graph` embeds into
`G` as an induced subgraph. -/
theorem isThresholdGraph_iff_isEmpty_forbidden {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) :=
  isThresholdGraph_iff_forbidden

/-- **Chvátal–Hammer Creation-Sequence Characterization**: a finite simple graph `G` is a threshold
graph if and only if it is isomorphic to `creationThresholdGraph b` for some binary creation
sequence `b` starting with `false` when nonempty. -/
theorem isThresholdGraph_iff_exists_creationThresholdGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsThresholdGraph ↔
      ∃ b : List Bool, (∀ h : 0 < b.length, b[0] = false) ∧
        Nonempty (G ≃g creationThresholdGraph b) := by
  cases nonempty_fintype V
  refine ⟨fun hG ↦ ?_, fun ⟨b, _, ⟨e⟩⟩ ↦
    e.isThresholdGraph_iff.mpr (isThresholdGraph_creationThresholdGraph b)⟩
  obtain ⟨b, hb0, ⟨e⟩⟩ := hG.exists_iso_thresholdSeqGraph
  refine ⟨List.ofFn b, fun h ↦ ?_, ⟨e.trans (thresholdSeqGraphIsoCreation b)⟩⟩
  rw [List.getElem_ofFn]
  exact hb0 (by simpa using h)

/-- **Chvátal–Hammer Three-Way Equivalence**: on any finite vertex type `V`, being a threshold
graph, excluding induced `P₄`, `C₄`, and `2K₂`, and being isomorphic to a creation threshold graph
with initial `false` are all equivalent. -/
theorem tfae_isThresholdGraph_creation {V : Type*} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsThresholdGraph,
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G),
      ∃ b : List Bool, (∀ h : 0 < b.length, b[0] = false) ∧
        Nonempty (G ≃g creationThresholdGraph b)
    ] := by
  tfae_have 1 ↔ 2 := isThresholdGraph_iff_isEmpty_forbidden
  tfae_have 1 ↔ 3 := isThresholdGraph_iff_exists_creationThresholdGraph
  tfae_finish

end ForbiddenAndCharacterization

section UniquenessAndCounting

/-! ### Connectedness, uniqueness of creation sequences, canonical examples, and exact count -/

/-- A nonempty creation threshold graph `creationThresholdGraph b` (`0 < b.length`) is connected if
and only if either `b.length = 1` or its final creation bit `b[b.length - 1]` is `true`. -/
theorem connected_creationThresholdGraph_iff {b : List Bool} (hb : 0 < b.length) :
    (creationThresholdGraph b).Connected ↔
      b.length = 1 ∨ b[b.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one) = true := by
  constructor
  · intro hconn
    by_cases h1 : b.length = 1
    · exact .inl h1
    · right
      have : Nontrivial (Fin b.length) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      let vLast : Fin b.length := ⟨b.length - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
      obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr
        (hconn.preconnected.not_isIsolated vLast)
      rw [creationThresholdGraph_adj] at hw
      have hmax : max vLast.val w.val = b.length - 1 :=
        max_eq_left (by have := w.isLt; dsimp [vLast]; omega)
      have hget : b[max vLast.val w.val]'(max_lt vLast.isLt w.isLt) =
          b[b.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one) := by congr 1
      exact hget ▸ hw.2
  · rintro (h1 | hlast)
    · have : Nonempty (Fin b.length) := ⟨⟨0, hb⟩⟩
      have : Subsingleton (Fin b.length) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin]; omega)
      exact .of_subsingleton
    · let vLast : Fin b.length := ⟨b.length - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
      refine Connected.of_isUniversal (v := vLast) fun w hne ↦ ?_
      have hmax : max vLast.val w.val = b.length - 1 :=
        max_eq_left (by have := w.isLt; dsimp [vLast]; omega)
      have hget : b[max vLast.val w.val]'(max_lt vLast.isLt w.isLt) =
          b[b.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one) := by congr 1
      exact creationThresholdGraph_adj.mpr ⟨hne, hget ▸ hlast⟩

private def isoSwapOfIsIsolated {V : Type*} [DecidableEq V] {G : SimpleGraph V} (u₁ u₂ : V)
    (h₁ : G.IsIsolated u₁) (h₂ : G.IsIsolated u₂) : G ≃g G where
  toEquiv := Equiv.swap u₁ u₂
  map_rel_iff' {x y} := by
    by_cases hx1 : x = u₁
    · subst hx1; simp [h₁ y, h₂ (Equiv.swap x u₂ y)]
    · by_cases hx2 : x = u₂
      · subst hx2; simp [h₂ y, h₁ (Equiv.swap u₁ x y)]
      · by_cases hy1 : y = u₁
        · subst hy1; simp only [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_left]
          exact ⟨fun h ↦ absurd h.symm (h₂ x), fun h ↦ absurd h.symm (h₁ x)⟩
        · by_cases hy2 : y = u₂
          · subst hy2; simp only [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_right]
            exact ⟨fun h ↦ absurd h.symm (h₁ x), fun h ↦ absurd h.symm (h₂ x)⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hy1 hy2]

private lemma isoSwapOfIsIsolated_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u₁ u₂ : V) (h₁ : G.IsIsolated u₁) (h₂ : G.IsIsolated u₂) (x : V) :
    isoSwapOfIsIsolated u₁ u₂ h₁ h₂ x = Equiv.swap u₁ u₂ x := rfl

private def isoSwapOfIsUniversal {V : Type*} [DecidableEq V] {G : SimpleGraph V} (u₁ u₂ : V)
    (h₁ : G.IsUniversal u₁) (h₂ : G.IsUniversal u₂) : G ≃g G :=
  { toEquiv := Equiv.swap u₁ u₂
    map_rel_iff' {x y} := by
      have hadj := (isoSwapOfIsIsolated (G := Gᶜ) u₁ u₂
        (isIsolated_compl_iff_isUniversal.mpr h₁)
        (isIsolated_compl_iff_isUniversal.mpr h₂)).compl.map_adj_iff (v := x) (w := y)
      simpa [compl_compl, isoSwapOfIsIsolated_apply] using hadj }

private lemma isIsolated_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} (hv : G.IsIsolated v) : H.IsIsolated (e v) := fun w h ↦
  hv (e.symm w) (by simpa [e.symm_apply_apply] using e.symm.map_adj_iff.mpr h)

private lemma isUniversal_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} (hv : G.IsUniversal v) : H.IsUniversal (e v) := fun w hne ↦ by
  have hne' : v ≠ e.symm w := fun h ↦ hne (by simp [h])
  simpa using e.map_adj_iff.mpr (hv hne')

private def creationThresholdGraphCongr {b₁ b₂ : List Bool} (h : b₁ = b₂) :
    creationThresholdGraph b₁ ≃g creationThresholdGraph b₂ where
  toEquiv := finCongr (congrArg List.length h)
  map_rel_iff' := by subst h; intro u v; rfl

private def creationThresholdGraphInitIsoOfFix {a₁ a₂ : List Bool} {x : Bool}
    (e : creationThresholdGraph (a₁ ++ [x]) ≃g creationThresholdGraph (a₂ ++ [x]))
    (hlen : a₁.length = a₂.length)
    (hfix : e ⟨a₁.length, by simp⟩ = ⟨a₂.length, by simp⟩) :
    creationThresholdGraph a₁ ≃g creationThresholdGraph a₂ :=
  have castLt {l : List Bool} (i : Fin l.length) : i.val < (l ++ [x]).length := by
    rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt i.isLt
  have himg {i : Fin a₁.length} : (e ⟨i.val, castLt i⟩).val < a₂.length := by
    have hlt : (e ⟨i.val, castLt i⟩).val < a₂.length + 1 := by
        simpa using (e ⟨i.val, castLt i⟩).isLt
    have hne : e ⟨i.val, castLt i⟩ ≠ e ⟨a₁.length, by simp⟩ :=
      e.injective.ne (Fin.ne_of_val_ne (by dsimp; exact Nat.ne_of_lt i.isLt))
    rw [hfix] at hne
    have hval_ne : (e ⟨i.val, castLt i⟩).val ≠ a₂.length := fun h ↦ hne (Fin.ext h)
    omega
  have hsymm_fix : e.symm ⟨a₂.length, by simp⟩ = ⟨a₁.length, by simp⟩ :=
    e.symm_apply_eq.mpr hfix.symm
  have hsymm_img {j : Fin a₂.length} : (e.symm ⟨j.val, castLt j⟩).val < a₁.length := by
    have hlt : (e.symm ⟨j.val, castLt j⟩).val < a₁.length + 1 := by
      simpa using (e.symm ⟨j.val, castLt j⟩).isLt
    have hne : e.symm ⟨j.val, castLt j⟩ ≠ e.symm ⟨a₂.length, by simp⟩ :=
      e.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; exact Nat.ne_of_lt j.isLt))
    rw [hsymm_fix] at hne
    have hval_ne : (e.symm ⟨j.val, castLt j⟩).val ≠ a₁.length := fun h ↦ hne (Fin.ext h)
    omega
  { toFun := fun i ↦ ⟨(e ⟨i.val, castLt i⟩).val, himg⟩
    invFun := fun j ↦ ⟨(e.symm ⟨j.val, castLt j⟩).val, hsymm_img⟩
    left_inv := fun i ↦ Fin.ext <| by
      dsimp only
      have h : (⟨(e ⟨i.val, castLt i⟩).val, castLt ⟨(e ⟨i.val, castLt i⟩).val, himg⟩⟩ :
          Fin (a₂ ++ [x]).length) = e ⟨i.val, castLt i⟩ := Fin.ext rfl
      rw [h, e.symm_apply_apply]
    right_inv := fun j ↦ Fin.ext <| by
      dsimp only
      have h : (⟨(e.symm ⟨j.val, castLt j⟩).val, castLt ⟨(e.symm ⟨j.val, castLt j⟩).val,
          hsymm_img⟩⟩ :
          Fin (a₁ ++ [x]).length) = e.symm ⟨j.val, castLt j⟩ := Fin.ext rfl
      rw [h, e.apply_symm_apply]
    map_rel_iff' := fun {i₁ i₂} ↦ by
      have hadj : (creationThresholdGraph (a₂ ++ [x])).Adj
            (e ⟨i₁.val, castLt i₁⟩) (e ⟨i₂.val, castLt i₂⟩) ↔
          (creationThresholdGraph (a₁ ++ [x])).Adj ⟨i₁.val, castLt i₁⟩ ⟨i₂.val, castLt i₂⟩ :=
        e.map_adj_iff
      change (creationThresholdGraph a₂).Adj
          ⟨(e ⟨i₁.val, castLt i₁⟩).val, himg⟩ ⟨(e ⟨i₂.val, castLt i₂⟩).val, himg⟩ ↔
        (creationThresholdGraph a₁).Adj i₁ i₂
      simp only [creationThresholdGraph_adj, ne_eq, Fin.ext_iff] at hadj ⊢
      rw [List.getElem_append_left (max_lt i₁.isLt i₂.isLt),
        List.getElem_append_left (max_lt himg himg)] at hadj
      exact hadj }

private lemma creationThresholdGraph_eq_of_iso_aux :
    ∀ n : ℕ, ∀ b₁ b₂ : List Bool, b₁.length = n → b₂.length = n →
      (∀ h : 0 < b₁.length, b₁[0] = false) → (∀ h : 0 < b₂.length, b₂[0] = false) →
      creationThresholdGraph b₁ ≃g creationThresholdGraph b₂ → b₁ = b₂
  | 0, b₁, b₂, h1, h2, _, _, _ =>
    (List.length_eq_zero_iff.mp h1).trans (List.length_eq_zero_iff.mp h2).symm
  | 1, b₁, b₂, h1, h2, hb₁, hb₂, _ => by
    obtain ⟨x₁, rfl⟩ := List.length_eq_one_iff.mp h1
    obtain ⟨x₂, rfl⟩ := List.length_eq_one_iff.mp h2
    have hx₁ := hb₁ Nat.zero_lt_one
    have hx₂ := hb₂ Nat.zero_lt_one
    simp only [List.getElem_cons_zero] at hx₁ hx₂
    rw [hx₁, hx₂]
  | k + 2, b₁, b₂, h1, h2, hb₁, hb₂, e => by
    have hne1 : b₁ ≠ [] := List.ne_nil_of_length_eq_add_one h1
    have hne2 : b₂ ≠ [] := List.ne_nil_of_length_eq_add_one h2
    let a₁ := b₁.dropLast; let x₁ := b₁.getLast hne1
    have ha₁_eq : a₁ ++ [x₁] = b₁ := List.dropLast_append_getLast hne1
    let a₂ := b₂.dropLast; let x₂ := b₂.getLast hne2
    have ha₂_eq : a₂ ++ [x₂] = b₂ := List.dropLast_append_getLast hne2
    have ha₁_len : a₁.length = k + 1 := by simp [a₁, h1]
    have ha₂_len : a₂.length = k + 1 := by simp [a₂, h2]
    have hconn := e.connected_iff
    rw [connected_creationThresholdGraph_iff (by omega),
      connected_creationThresholdGraph_iff (by omega)] at hconn
    have hx₁_true : x₁ = true ↔ b₁[b₁.length - 1]'(by omega) = true := by
      simp [x₁, List.getLast_eq_getElem]
    have hx₂_true : x₂ = true ↔ b₂[b₂.length - 1]'(by omega) = true := by
      simp [x₂, List.getLast_eq_getElem]
    have hx_eq : x₁ = x₂ := Bool.eq_iff_iff.mpr <| by
      rw [hx₁_true, hx₂_true]; simpa [h1, h2] using hconn
    rw [← hx_eq] at ha₂_eq
    have ha₁₀ : ∀ h : 0 < a₁.length, a₁[0] = false := fun h ↦ by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_append_left h,
        congrArg (·[0]?) ha₁_eq, List.getElem?_eq_getElem (by omega)]
      exact congrArg some (hb₁ (by omega))
    have ha₂₀ : ∀ h : 0 < a₂.length, a₂[0] = false := fun h ↦ by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_append_left h,
        congrArg (·[0]?) ha₂_eq, List.getElem?_eq_getElem (by omega)]
      exact congrArg some (hb₂ (by omega))
    let eCast : creationThresholdGraph (a₁ ++ [x₁]) ≃g creationThresholdGraph (a₂ ++ [x₁]) :=
      (creationThresholdGraphCongr ha₁_eq).trans (e.trans (creationThresholdGraphCongr ha₂_eq.symm))
    let v₁ : Fin (a₁ ++ [x₁]).length := ⟨a₁.length, by simp⟩
    let v₂ : Fin (a₂ ++ [x₁]).length := ⟨a₂.length, by simp⟩
    have hex_fix : ∃ e' : creationThresholdGraph (a₁ ++ [x₁]) ≃g
        creationThresholdGraph (a₂ ++ [x₁]), e' v₁ = v₂ := by
      rcases Bool.dichotomy x₁ with hx | hx
      · have hiso {a : List Bool} (v : Fin (a ++ [false]).length) (hv : v.val = a.length) :
            (creationThresholdGraph (a ++ [false])).IsIsolated v := fun w ↦ by
          rw [creationThresholdGraph_adj]; rintro ⟨_, hget⟩
          have hw : w.val < a.length + 1 := by simpa using w.isLt
          have hmax : max v.val w.val = a.length := by rw [hv]; exact max_eq_left (by omega)
          have hget' : (a ++ [false])[max v.val w.val]'(max_lt v.isLt w.isLt) =
              (a ++ [false])[a.length]'(by simp) := by congr 1
          rw [hget', List.getElem_append_right le_rfl] at hget; simp at hget
        have ha₁f : a₁ ++ [x₁] = a₁ ++ [false] := by rw [hx]
        have ha₂f : a₂ ++ [x₁] = a₂ ++ [false] := by rw [hx]
        let eCast' : creationThresholdGraph (a₁ ++ [false]) ≃g
            creationThresholdGraph (a₂ ++ [false]) :=
          (creationThresholdGraphCongr ha₁f).symm.trans
            (eCast.trans (creationThresholdGraphCongr ha₂f))
        let v₁' : Fin (a₁ ++ [false]).length := ⟨a₁.length, by simp⟩
        let v₂' : Fin (a₂ ++ [false]).length := ⟨a₂.length, by simp⟩
        let sw := isoSwapOfIsIsolated (eCast' v₁') v₂'
          (isIsolated_of_iso eCast' (hiso v₁' rfl)) (hiso v₂' rfl)
        refine ⟨(creationThresholdGraphCongr ha₁f).trans
          ((eCast'.trans sw).trans (creationThresholdGraphCongr ha₂f).symm), ?_⟩
        simp [creationThresholdGraphCongr, v₁, v₁', v₂, v₂', sw, isoSwapOfIsIsolated]
      · have huniv {a : List Bool} (v : Fin (a ++ [true]).length) (hv : v.val = a.length) :
            (creationThresholdGraph (a ++ [true])).IsUniversal v := fun w hne ↦ by
          rw [creationThresholdGraph_adj]
          have hw : w.val < a.length + 1 := by simpa using w.isLt
          have hmax : max v.val w.val = a.length := by rw [hv]; exact max_eq_left (by omega)
          have hget' : (a ++ [true])[max v.val w.val]'(max_lt v.isLt w.isLt) =
              (a ++ [true])[a.length]'(by simp) := by congr 1
          exact ⟨hne, by rw [hget', List.getElem_append_right le_rfl]; simp⟩
        have ha₁t : a₁ ++ [x₁] = a₁ ++ [true] := by rw [hx]
        have ha₂t : a₂ ++ [x₁] = a₂ ++ [true] := by rw [hx]
        let eCast' : creationThresholdGraph (a₁ ++ [true]) ≃g
            creationThresholdGraph (a₂ ++ [true]) :=
          (creationThresholdGraphCongr ha₁t).symm.trans
            (eCast.trans (creationThresholdGraphCongr ha₂t))
        let v₁' : Fin (a₁ ++ [true]).length := ⟨a₁.length, by simp⟩
        let v₂' : Fin (a₂ ++ [true]).length := ⟨a₂.length, by simp⟩
        let sw := isoSwapOfIsUniversal (eCast' v₁') v₂'
          (isUniversal_of_iso eCast' (huniv v₁' rfl)) (huniv v₂' rfl)
        refine ⟨(creationThresholdGraphCongr ha₁t).trans
          ((eCast'.trans sw).trans (creationThresholdGraphCongr ha₂t).symm), ?_⟩
        simp [creationThresholdGraphCongr, v₁, v₁', v₂, v₂', sw, isoSwapOfIsUniversal]
    obtain ⟨e', he'⟩ := hex_fix
    have ha_eq := creationThresholdGraph_eq_of_iso_aux (k + 1) a₁ a₂ ha₁_len ha₂_len ha₁₀ ha₂₀
      (creationThresholdGraphInitIsoOfFix e' (by omega) he')
    rw [← ha₁_eq, ← ha₂_eq, ha_eq]

/-- **Uniqueness of Normalized Creation Sequences**: among binary creation sequences `b₁, b₂` that
begin with `false` whenever nonempty, `creationThresholdGraph b₁ ≃g creationThresholdGraph b₂` if
and only if `b₁ = b₂`. -/
theorem creationThresholdGraph_iso_iff {b₁ b₂ : List Bool}
    (hb₁ : ∀ h : 0 < b₁.length, b₁[0] = false)
    (hb₂ : ∀ h : 0 < b₂.length, b₂[0] = false) :
    Nonempty (creationThresholdGraph b₁ ≃g creationThresholdGraph b₂) ↔ b₁ = b₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Iso.refl⟩⟩
  have hlen : b₁.length = b₂.length := by simpa using Fintype.card_congr e.toEquiv
  exact creationThresholdGraph_eq_of_iso_aux b₁.length b₁ b₂ rfl hlen.symm hb₁ hb₂ e

/-- Canonical binary creation sequence of length `n` for the complete graph `Kₙ`: `[]` when `n = 0`,
and `false` followed by `n - 1` copies of `true` when `n ≥ 1`. -/
@[expose]
def completeCreationSeq : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: List.replicate n true

/-- Length of `SimpleGraph.completeCreationSeq`. -/
@[simp]
theorem length_completeCreationSeq (n : ℕ) : (completeCreationSeq n).length = n := by
  cases n <;> simp [completeCreationSeq]

/-- When `0 < n`, `completeCreationSeq n` begins with `false`. -/
theorem completeCreationSeq_getElem_zero {n : ℕ} (hn : 0 < n) :
    (completeCreationSeq n)[0]'(by rw [length_completeCreationSeq]; exact hn) = false := by
  cases n with | zero => omega | succ _ => rfl

/-- The creation threshold graph of `completeCreationSeq n` is the complete graph `⊤`. -/
theorem creationThresholdGraph_completeCreationSeq (n : ℕ) :
    creationThresholdGraph (completeCreationSeq n) = ⊤ := by
  cases n with
  | zero => ext u; exact u.elim0
  | succ m =>
    ext u v
    simp only [creationThresholdGraph_adj, top_adj, ne_eq, and_iff_left_iff_imp]
    intro hne
    have hpos : 0 < max u.val v.val := by
      by_contra h0
      have hmax0 : max u.val v.val = 0 := by omega
      exact hne (Fin.ext (by omega : u.val = v.val))
    have hlt : max u.val v.val - 1 < m := by have := u.isLt; have := v.isLt; simp at *; omega
    obtain ⟨k, hk⟩ : ∃ k, max u.val v.val = k + 1 := ⟨max u.val v.val - 1, by omega⟩
    have hget : (completeCreationSeq (m + 1))[max u.val v.val]'(max_lt u.isLt v.isLt) =
        (false :: List.replicate m true)[k + 1]'(by simp; omega) := by
      simp [completeCreationSeq, hk]
    rw [hget, List.getElem_cons_succ, List.getElem_replicate]

/-- Canonical binary creation sequence of length `n` for the star graph `K_{1, n - 1}`: `[]` when
`n = 0`, `[false]` when `n = 1`, and `n - 1` copies of `false` followed by `true` when `n ≥ 2`. -/
@[expose]
def starCreationSeq : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | n + 2 => List.replicate (n + 1) false ++ [true]

/-- Length of `SimpleGraph.starCreationSeq`. -/
@[simp]
theorem length_starCreationSeq (n : ℕ) : (starCreationSeq n).length = n := by
  rcases n with _ | _ | m <;> simp [starCreationSeq]

/-- When `0 < n`, `starCreationSeq n` begins with `false`. -/
theorem starCreationSeq_getElem_zero {n : ℕ} (hn : 0 < n) :
    (starCreationSeq n)[0]'(by rw [length_starCreationSeq]; exact hn) = false := by
  rcases n with _ | _ | m <;> [omega; rfl; simp [starCreationSeq]]

private lemma creationThresholdGraph_replicate_false_snoc_true (m : ℕ) :
    creationThresholdGraph (List.replicate m false ++ [true]) =
      starGraph ⟨m, by simp⟩ := by
  ext u v
  simp only [creationThresholdGraph_adj, starGraph_adj, ne_eq, Fin.ext_iff]
  refine and_congr_right fun hne ↦ ?_
  have hu : u.val < m + 1 := Nat.lt_of_lt_of_eq u.isLt (by simp)
  have hv : v.val < m + 1 := Nat.lt_of_lt_of_eq v.isLt (by simp)
  by_cases hum : u.val = m
  · have hget : (List.replicate m false ++ [true])[max u.val v.val]'(max_lt u.isLt v.isLt) =
        (List.replicate m false ++ [true])[m]'(by simp) := by
      congr 1; rw [hum]; exact max_eq_left (by omega)
    rw [hget, List.getElem_append_right (by simp)]; simp [hum]
  · by_cases hvm : v.val = m
    · have hget : (List.replicate m false ++ [true])[max u.val v.val]'(max_lt u.isLt v.isLt) =
          (List.replicate m false ++ [true])[m]'(by simp) := by
        congr 1; rw [hvm]; exact max_eq_right (by omega)
      rw [hget, List.getElem_append_right (by simp)]; simp [hvm]
    · have hmax : max u.val v.val < m := by omega
      rw [List.getElem_append_left (by simpa using hmax), List.getElem_replicate]
      simp [hum, hvm]

/-- For `1 ≤ n`, the creation threshold graph of `starCreationSeq n` equals `starGraph ⟨n - 1, _⟩`
on `Fin (starCreationSeq n).length`. -/
theorem creationThresholdGraph_starCreationSeq {n : ℕ} (hn : 1 ≤ n) :
    creationThresholdGraph (starCreationSeq n) =
      starGraph ⟨n - 1, by rw [length_starCreationSeq]; omega⟩ := by
  rcases n with _ | _ | m
  · omega
  · have : Subsingleton (Fin (starCreationSeq 1).length) := by
      rw [length_starCreationSeq]; infer_instance
    ext u v; obtain rfl := Subsingleton.elim u v; simp
  · exact creationThresholdGraph_replicate_false_snoc_true (m + 1)

/-- Explicit isomorphism `creationThresholdGraph (starCreationSeq n) ≃g starGraph ⟨n - 1, _⟩` onto
`Fin n` for `1 ≤ n`. -/
@[expose]
def creationThresholdGraphStarIso {n : ℕ} (hn : 1 ≤ n) :
    creationThresholdGraph (starCreationSeq n) ≃g starGraph (⟨n - 1, by omega⟩ : Fin n) where
  toEquiv := finCongr (length_starCreationSeq n)
  map_rel_iff' {u v} := by
    change (starGraph (⟨n - 1, by omega⟩ : Fin n)).Adj
        (u.cast (length_starCreationSeq n)) (v.cast (length_starCreationSeq n)) ↔
      (creationThresholdGraph (starCreationSeq n)).Adj u v
    rw [creationThresholdGraph_starCreationSeq hn, starGraph_adj, starGraph_adj]
    simp [Fin.ext_iff]

/-- Setoid of graph isomorphism on connected threshold graphs over `Fin n`. -/
@[expose]
def connectedThresholdIsoSetoid (n : ℕ) :
    Setoid {G : SimpleGraph (Fin n) // G.IsThresholdGraph ∧ G.Connected} where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Logical characterization of equivalence in `SimpleGraph.connectedThresholdIsoSetoid`. -/
@[simp]
theorem connectedThresholdIsoSetoid_r_iff {n : ℕ}
    (G H : {G : SimpleGraph (Fin n) // G.IsThresholdGraph ∧ G.Connected}) :
    (connectedThresholdIsoSetoid n).r G H ↔ Nonempty (G.val ≃g H.val) := Iff.rfl

/-- Finiteness of the isomorphism quotient of connected threshold graphs on `Fin n`. -/
instance instFiniteQuotientConnectedThresholdIsoSetoid (n : ℕ) :
    Finite (Quotient (connectedThresholdIsoSetoid n)) :=
  Quotient.finite _

/-- Equivalence between isomorphism classes of connected threshold graphs on `Fin n` (`2 ≤ n`) and
functions `Fin (n - 2) → Bool`. -/
@[expose]
noncomputable def connectedThresholdQuotientEquivFun (n : ℕ) (hn : 2 ≤ n) :
    Quotient (connectedThresholdIsoSetoid n) ≃ (Fin (n - 2) → Bool) := by
  let seq (f : Fin (n - 2) → Bool) : List Bool := false :: (List.ofFn f ++ [true])
  have hseq_len (f : Fin (n - 2) → Bool) : (seq f).length = n := by simp [seq]; omega
  let toGraph (f : Fin (n - 2) → Bool) :
      {G : SimpleGraph (Fin n) // G.IsThresholdGraph ∧ G.Connected} :=
    let b := seq f
    let eqv : Fin n ≃ Fin b.length := finCongr (hseq_len f).symm
    let G := (creationThresholdGraph b).comap eqv
    have iso : G ≃g creationThresholdGraph b := ⟨eqv, Iff.rfl⟩
    have hthresh : G.IsThresholdGraph :=
      iso.isThresholdGraph_iff.mpr (isThresholdGraph_creationThresholdGraph b)
    have hbpos : 0 < b.length := by simp [b, seq]
    have hblast : b[b.length - 1]'(Nat.sub_lt hbpos Nat.zero_lt_one) = true := by
      have hsub : b.length - 1 = (List.ofFn f).length + 1 := by simp [b, seq]
      have hget : b[b.length - 1]'(Nat.sub_lt hbpos Nat.zero_lt_one) =
          (List.ofFn f ++ [true])[(List.ofFn f).length]'(by simp) := by
        simp only [b, seq, hsub, List.getElem_cons_succ]
      rw [hget, List.getElem_append_right le_rfl]; simp
    ⟨G, hthresh,
      iso.connected_iff.mpr ((connected_creationThresholdGraph_iff hbpos).mpr (.inr hblast))⟩
  let Φ : (Fin (n - 2) → Bool) → Quotient (connectedThresholdIsoSetoid n) :=
    fun f ↦ Quotient.mk (connectedThresholdIsoSetoid n) (toGraph f)
  have hbij : Function.Bijective Φ := by
    refine ⟨fun f₁ f₂ heq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨e⟩ := (Quotient.exact heq : Nonempty ((toGraph f₁).val ≃g (toGraph f₂).val))
      let e₁ : (toGraph f₁).val ≃g creationThresholdGraph (seq f₁) :=
        ⟨finCongr (hseq_len f₁).symm, Iff.rfl⟩
      let e₂ : (toGraph f₂).val ≃g creationThresholdGraph (seq f₂) :=
        ⟨finCongr (hseq_len f₂).symm, Iff.rfl⟩
      have hb : seq f₁ = seq f₂ := (creationThresholdGraph_iso_iff
        (b₁ := seq f₁) (b₂ := seq f₂) (fun _ ↦ rfl) (fun _ ↦ rfl)).mp
        ⟨e₁.symm.trans (e.trans e₂)⟩
      simp only [seq, List.cons.injEq, List.append_cancel_right_eq, true_and] at hb
      exact List.ofFn_inj.mp hb
    · induction q using Quotient.inductionOn with
      | h G =>
        obtain ⟨b, hb0, ⟨e⟩⟩ := isThresholdGraph_iff_exists_creationThresholdGraph.mp G.property.1
        have hlen : b.length = n := by simpa using Fintype.card_congr e.symm.toEquiv
        have hbpos : 0 < b.length := by omega
        have hblast : b[b.length - 1]'(Nat.sub_lt hbpos Nat.zero_lt_one) = true := by
          rcases (connected_creationThresholdGraph_iff hbpos).mp
              (e.connected_iff.mp G.property.2) with
            h1 | hlast
          · omega
          · exact hlast
        let f : Fin (n - 2) → Bool := fun i ↦ b[i.val + 1]'(by omega)
        have hb_eq : b = seq f := by
          apply List.ext_getElem (by rw [hseq_len f, hlen])
          intro i hi₁ hi₂
          rcases (by omega : i = 0 ∨ (1 ≤ i ∧ i ≤ n - 2) ∨ i = n - 1) with
            rfl | ⟨hi_ge, hi_le⟩ | rfl
          · exact hb0 hbpos
          · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            have hcons : (seq f)[i]'hi₂ = (List.ofFn f ++ [true])[j]'(by simp; omega) := by
              simp only [seq, hj, List.getElem_cons_succ]
            rw [hcons, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
            dsimp [f]; congr 1
          · have hk : n - 1 = (List.ofFn f).length + 1 := by simp; omega
            have hcons : (seq f)[n - 1]'hi₂ =
                (List.ofFn f ++ [true])[(List.ofFn f).length]'(by simp) := by
              simp only [seq, hk, List.getElem_cons_succ]
            have hget : b[n - 1]'hi₁ = b[b.length - 1]'(Nat.sub_lt hbpos Nat.zero_lt_one) := by
              congr 1; omega
            rw [hcons, List.getElem_append_right le_rfl, hget, hblast]; simp
        refine ⟨f, Quotient.sound ?_⟩
        change Nonempty ((toGraph f).val ≃g G.val)
        let e₁ : (toGraph f).val ≃g creationThresholdGraph (seq f) :=
          ⟨finCongr (hseq_len f).symm, Iff.rfl⟩
        let eCast : creationThresholdGraph (seq f) ≃g creationThresholdGraph b :=
          { toEquiv := finCongr (congrArg List.length hb_eq.symm)
            map_rel_iff' := fun {u v} ↦ by
              simp only [creationThresholdGraph_adj, Fin.ext_iff, ne_eq]
              refine and_congr_right fun _ ↦ ?_
              have hget : b[max ((finCongr (congrArg List.length hb_eq.symm)) u).val
                  ((finCongr (congrArg List.length hb_eq.symm)) v).val]'
                    (max_lt ((finCongr _ u).isLt) ((finCongr _ v).isLt)) =
                  (seq f)[max u.val v.val]'(max_lt u.isLt v.isLt) := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
                simp [hb_eq]
              rw [hget] }
        exact ⟨e₁.trans (eCast.trans e.symm)⟩
  exact (Equiv.ofBijective Φ hbij).symm

/-- For `2 ≤ n`, the number of isomorphism classes (`Nat.card`) of connected threshold graphs on
`Fin n` equals `2 ^ (n - 2)`. -/
theorem natCard_quotient_connectedThresholdIsoSetoid {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Quotient (connectedThresholdIsoSetoid n)) = 2 ^ (n - 2) := by
  rw [Nat.card_congr (connectedThresholdQuotientEquivFun n hn), Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For `2 ≤ n`, `Fintype.card` of the isomorphism quotient of connected threshold graphs on
`Fin n` equals `2 ^ (n - 2)`. -/
theorem card_quotient_connectedThresholdIsoSetoid {n : ℕ} (hn : 2 ≤ n)
    [Fintype (Quotient (connectedThresholdIsoSetoid n))] :
    Fintype.card (Quotient (connectedThresholdIsoSetoid n)) = 2 ^ (n - 2) := by
  rw [Fintype.card_congr (connectedThresholdQuotientEquivFun n hn), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]

end UniquenessAndCounting

section BlockRunNormalForm

/-! ### Positive block-run normal forms -/

/-- Binary creation sequence assembled from `k` alternating blocks of `s i` `false` bits and
`t i` `true` bits: `(List.finRange k).flatMap (fun i ↦ List.replicate (s i) false ++ ...)`. -/
@[expose]
def blockBinaryString {k : ℕ} (s t : Fin k → ℕ) : List Bool :=
  (List.finRange k).flatMap fun i ↦ List.replicate (s i) false ++ List.replicate (t i) true

/-- Definitional expansion of `SimpleGraph.blockBinaryString`. -/
lemma blockBinaryString_def {k : ℕ} (s t : Fin k → ℕ) :
    blockBinaryString s t =
      (List.finRange k).flatMap fun i ↦ List.replicate (s i) false ++ List.replicate (t i) true :=
  rfl

/-- On `Fin 0`, `blockBinaryString` is empty. -/
@[simp]
theorem blockBinaryString_zero (s t : Fin 0 → ℕ) : blockBinaryString s t = [] := rfl

/-- Head-block recursion for `blockBinaryString` on `Fin (k + 1)`. -/
theorem blockBinaryString_succ {k : ℕ} (s t : Fin (k + 1) → ℕ) :
    blockBinaryString s t =
      List.replicate (s 0) false ++ List.replicate (t 0) true ++
        blockBinaryString (s ∘ Fin.succ) (t ∘ Fin.succ) := by
  simp [blockBinaryString, List.finRange_succ, List.flatMap_map, List.append_assoc]

/-- Exact length formula for `blockBinaryString`:
`(blockBinaryString s t).length = ∑ i, (s i + t i)`. -/
@[simp]
theorem length_blockBinaryString {k : ℕ} (s t : Fin k → ℕ) :
    (blockBinaryString s t).length = ∑ i : Fin k, (s i + t i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [blockBinaryString_succ, List.length_append, List.length_append, List.length_replicate,
      List.length_replicate, ih (s ∘ Fin.succ) (t ∘ Fin.succ), Fin.sum_univ_succ]
    simp [add_assoc]

/-- For `1 ≤ k` and positive block lengths `1 ≤ s i`, `1 ≤ t i`, `blockBinaryString s t` has
length at least `2`. -/
theorem length_blockBinaryString_ge_two {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    2 ≤ (blockBinaryString s t).length := by
  rw [length_blockBinaryString]
  have h1 : s ⟨0, hk⟩ + t ⟨0, hk⟩ ≤ ∑ i : Fin k, (s i + t i) :=
    Finset.single_le_sum (f := fun i : Fin k ↦ s i + t i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hk⟩ : Fin k))
  have h2 := hs ⟨0, hk⟩; have h3 := ht ⟨0, hk⟩; omega

/-- Whenever `∀ i, 1 ≤ s i` and `blockBinaryString s t` is nonempty, its initial bit is `false`. -/
theorem blockBinaryString_getElem_zero {k : ℕ} {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i)
    (hpos : 0 < (blockBinaryString s t).length) :
    (blockBinaryString s t)[0]'hpos = false := by
  rcases k with _ | m
  · simp at hpos
  · have hs0 : 0 < s 0 := hs 0
    simp only [blockBinaryString_succ, List.append_assoc]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

private lemma getElem_append_last {α : Type*} (l₁ l₂ : List α) (h₂ : 0 < l₂.length) :
    (l₁ ++ l₂)[(l₁ ++ l₂).length - 1]'(by simp; omega) =
      l₂[l₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) := by
  have hget : (l₁ ++ l₂)[(l₁ ++ l₂).length - 1]'(by simp; omega) =
      (l₁ ++ l₂)[l₁.length + (l₂.length - 1)]'(by simp; omega) := by
    congr 1; simp; omega
  rw [hget, List.getElem_append_right (by omega)]
  congr 1; omega

private lemma getElem_append_last_eq {α : Type*} {l l₁ l₂ : List α} (hl : l = l₁ ++ l₂)
    (hl_pos : 0 < l.length) (h₂ : 0 < l₂.length) :
    l[l.length - 1]'(Nat.sub_lt hl_pos Nat.zero_lt_one) =
      l₂[l₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) := by
  subst hl
  rw [getElem_append_last l₁ l₂ h₂]

/-- When `1 ≤ k` and `∀ i, 1 ≤ t i`, the final bit of `blockBinaryString s t` is `true`. -/
theorem blockBinaryString_getElem_last {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (ht : ∀ i, 1 ≤ t i) :
    (blockBinaryString s t)[(blockBinaryString s t).length - 1]'(by
      have := length_blockBinaryString s t
      have hpos : 0 < ∑ i : Fin k, (s i + t i) :=
        lt_of_lt_of_le (by have := ht ⟨0, hk⟩; omega)
          (Finset.single_le_sum (f := fun i : Fin k ↦ s i + t i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
      omega) = true := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · have ht0 : 1 ≤ t 0 := ht 0
      have hrep : (List.replicate (s 0) false ++ List.replicate (t 0) true)[
            (List.replicate (s 0) false ++ List.replicate (t 0) true).length - 1]'(by
              simp; omega) = true := by
        rw [getElem_append_last _ _ (by simp; omega)]; simp
      simpa only [blockBinaryString_succ, blockBinaryString_zero, List.append_nil] using hrep
    · have hsub_len : 0 < (blockBinaryString (s ∘ Fin.succ) (t ∘ Fin.succ)).length := by
        rw [length_blockBinaryString]
        have hpos : 1 ≤ (s ∘ Fin.succ) 0 + (t ∘ Fin.succ) 0 := by
          have ht1 := ht (Fin.succ 0); change 1 ≤ (t ∘ Fin.succ) 0 at ht1; omega
        exact lt_of_lt_of_le hpos
          (Finset.single_le_sum (f := fun i : Fin (m' + 1) ↦ (s ∘ Fin.succ) i + (t ∘ Fin.succ) i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m' + 1))))
      have ih_res := ih (by omega) (s := s ∘ Fin.succ) (t := t ∘ Fin.succ) (fun i ↦ ht i.succ)
      have hlen_pos : 0 < (blockBinaryString s t).length := by
        rw [blockBinaryString_succ, List.length_append]; omega
      rw [getElem_append_last_eq (blockBinaryString_succ s t) hlen_pos hsub_len, ih_res]

/-- For `1 ≤ k` and positive block lengths `1 ≤ s i, 1 ≤ t i`, `creationThresholdGraph
(blockBinaryString s t)` is connected. -/
theorem connected_creationThresholdGraph_blockBinaryString {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (creationThresholdGraph (blockBinaryString s t)).Connected := by
  have hlen : 2 ≤ (blockBinaryString s t).length := length_blockBinaryString_ge_two hk hs ht
  exact (connected_creationThresholdGraph_iff (by omega)).mpr
    (.inr (blockBinaryString_getElem_last hk ht))

private lemma split_leading_eq (c : Bool) :
    ∀ l : List Bool, ∃ (n : ℕ) (rest : List Bool),
      l = List.replicate n c ++ rest ∧ (∀ h : 0 < rest.length, rest[0]'h ≠ c)
  | [] => ⟨0, [], rfl, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | x :: xs =>
    if hx : x = c then
      let ⟨n, rest, heq, hne⟩ := split_leading_eq c xs
      ⟨n + 1, rest, by simp [hx, heq, List.replicate_succ], hne⟩
    else
      ⟨0, x :: xs, rfl, fun _ ↦ by simpa using hx⟩

private lemma exists_blockBinaryString_eq_of_head_false_last_true :
    ∀ n : ℕ, ∀ b : List Bool, b.length = n → (hb2 : 2 ≤ b.length) →
      b[0]'(by omega) = false → b[b.length - 1]'(by omega) = true →
      ∃ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ),
        (∀ i, 1 ≤ s i) ∧ (∀ i, 1 ≤ t i) ∧ b = blockBinaryString s t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hbn hb2 hb0 hblast
    obtain ⟨s0, q, hbq, hq0⟩ := split_leading_eq false b
    have hs0_pos : 1 ≤ s0 := by
      by_contra hs0
      have hs0z : s0 = 0 := by omega
      subst hs0z; simp only [List.replicate_zero, List.nil_append] at hbq
      have hqpos : 0 < q.length := by rw [← hbq]; omega
      have hq_false : q[0]'hqpos = false := by
        have hget : q[0]'hqpos = b[0]'(by omega) := by congr 1; exact hbq.symm
        rw [hget, hb0]
      exact hq0 hqpos hq_false
    have hq_ne : q ≠ [] := by
      intro hqe; subst hqe; rw [List.append_nil] at hbq
      have hget : b[b.length - 1]'(by omega) =
          (List.replicate s0 false)[b.length - 1]'(by rw [← hbq]; omega) := by congr 1
      rw [hget, List.getElem_replicate] at hblast
      exact absurd hblast (by decide)
    have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq_ne
    have hq_head : q[0]'hq_pos = true := by
      cases hq : q[0]'hq_pos <;> [exact absurd hq (hq0 hq_pos); rfl]
    have hq_last : q[q.length - 1]'(Nat.sub_lt hq_pos Nat.zero_lt_one) = true :=
      (getElem_append_last_eq hbq (by omega) hq_pos).symm.trans hblast
    obtain ⟨t0, b', hqb', hb'0⟩ := split_leading_eq true q
    have ht0_pos : 1 ≤ t0 := by
      by_contra ht0
      have ht0z : t0 = 0 := by omega
      subst ht0z; simp only [List.replicate_zero, List.nil_append] at hqb'
      have hb'pos : 0 < b'.length := by rw [← hqb']; exact hq_pos
      have hb'_true : b'[0]'hb'pos = true := by
        have hget : b'[0]'hb'pos = q[0]'hq_pos := by congr 1; exact hqb'.symm
        rw [hget, hq_head]
      exact hb'0 hb'pos hb'_true
    by_cases hb'e : b' = []
    · subst hb'e; rw [List.append_nil] at hqb'
      refine ⟨1, le_rfl, fun _ ↦ s0, fun _ ↦ t0, fun _ ↦ hs0_pos, fun _ ↦ ht0_pos, ?_⟩
      simp only [blockBinaryString_succ, blockBinaryString_zero, List.append_nil]
      rw [hbq, hqb']
    · have hb'_pos : 0 < b'.length := List.length_pos_of_ne_nil hb'e
      have hb'_head : b'[0]'hb'_pos = false := by
        cases hb' : b'[0]'hb'_pos <;> [rfl; exact absurd hb' (hb'0 hb'_pos)]
      have hb'_last : b'[b'.length - 1]'(Nat.sub_lt hb'_pos Nat.zero_lt_one) = true :=
        (getElem_append_last_eq hqb' hq_pos hb'_pos).symm.trans hq_last
      have hb'_ge2 : 2 ≤ b'.length := by
        by_contra hb'_lt
        have hb'_one : b'.length = 1 := by omega
        have hget0 : b'[0]'hb'_pos = b'[b'.length - 1]'(Nat.sub_lt hb'_pos Nat.zero_lt_one) := by
          congr 1; omega
        rw [hb'_head, hb'_last] at hget0; exact absurd hget0 (by decide)
      have hb'_lt_n : b'.length < n := by
        have hlen_b : b.length = s0 + t0 + b'.length := by
          calc b.length = (List.replicate s0 false ++ (List.replicate t0 true ++ b')).length := by
                rw [hbq, hqb']
            _ = s0 + t0 + b'.length := by simp [add_assoc]
        omega
      obtain ⟨k', _, s', t', hs', ht', hb'_eq⟩ :=
        ih b'.length hb'_lt_n b' rfl hb'_ge2 hb'_head hb'_last
      refine ⟨k' + 1, by omega, Fin.cons s0 s', Fin.cons t0 t',
        Fin.cases hs0_pos hs', Fin.cases ht0_pos ht', ?_⟩
      rw [blockBinaryString_succ]
      simp only [Fin.cons_zero, Fin.cons_comp_succ]
      rw [← hb'_eq, List.append_assoc, ← hqb', ← hbq]

/-- Every finite connected threshold graph on at least `2` vertices is isomorphic to
`creationThresholdGraph (blockBinaryString s t)` for some `1 ≤ k` and positive block lengths
`∀ i, 1 ≤ s i` and `∀ i, 1 ≤ t i`. -/
theorem exists_blockBinaryString_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ),
      (∀ i, 1 ≤ s i) ∧ (∀ i, 1 ≤ t i) ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString s t)) := by
  obtain ⟨b, hb0, ⟨e⟩⟩ := isThresholdGraph_iff_exists_creationThresholdGraph.mp hG
  have hlen : b.length = Fintype.card V := by simpa using Fintype.card_congr e.symm.toEquiv
  have hb2 : 2 ≤ b.length := by omega
  have hblast : b[b.length - 1]'(by omega) = true := by
    rcases (connected_creationThresholdGraph_iff (by omega)).mp (e.connected_iff.mp hconn) with
      h1 | hlast
    · omega
    · exact hlast
  obtain ⟨k, hk, s, t, hs, ht, hbeq⟩ :=
    exists_blockBinaryString_eq_of_head_false_last_true b.length b rfl hb2 (hb0 (by omega)) hblast
  exact ⟨k, hk, s, t, hs, ht, ⟨e.trans (creationThresholdGraphCongr hbeq)⟩⟩

private lemma eq_of_replicate_append_of_head_ne {c : Bool} :
    ∀ {a₁ a₂ : ℕ} {r₁ r₂ : List Bool},
      (∀ h : 0 < r₁.length, r₁[0]'h ≠ c) → (∀ h : 0 < r₂.length, r₂[0]'h ≠ c) →
      List.replicate a₁ c ++ r₁ = List.replicate a₂ c ++ r₂ → a₁ = a₂ ∧ r₁ = r₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, by simpa using heq⟩
  | 0, _ + 1, r₁, _, hr₁, _, heq => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
    have h0 : 0 < r₁.length := by rw [heq]; simp
    exact absurd (by simp [heq] : r₁[0]'h0 = c) (hr₁ h0)
  | _ + 1, 0, _, r₂, _, hr₂, heq => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
    have h0 : 0 < r₂.length := by rw [← heq]; simp
    exact absurd (by simp [← heq] : r₂[0]'h0 = c) (hr₂ h0)
  | _ + 1, _ + 1, _, _, hr₁, hr₂, heq => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
    obtain ⟨hmn, hr⟩ := eq_of_replicate_append_of_head_ne hr₁ hr₂ heq
    exact ⟨congrArg Nat.succ hmn, hr⟩

private lemma blockBinaryString_inj_aux :
    ∀ {k₁ k₂ : ℕ} {s₁ t₁ : Fin k₁ → ℕ} {s₂ t₂ : Fin k₂ → ℕ},
      (∀ i, 1 ≤ s₁ i) → (∀ i, 1 ≤ t₁ i) → (∀ i, 1 ≤ s₂ i) → (∀ i, 1 ≤ t₂ i) →
      blockBinaryString s₁ t₁ = blockBinaryString s₂ t₂ →
      ∃ hk : k₁ = k₂, s₁ = s₂ ∘ Fin.cast hk ∧ t₁ = t₂ ∘ Fin.cast hk
  | 0, 0, _, _, _, _, _, _, _, _, _ =>
    ⟨rfl, funext fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩
  | 0, m₂ + 1, _, _, s₂, t₂, _, _, hs₂, ht₂, heq => by
    have hlen : 0 = (blockBinaryString s₂ t₂).length := by rw [← heq]; rfl
    have hpos := length_blockBinaryString_ge_two (Nat.succ_pos m₂) hs₂ ht₂
    omega
  | m₁ + 1, 0, s₁, t₁, _, _, hs₁, ht₁, _, _, heq => by
    have hlen : (blockBinaryString s₁ t₁).length = 0 := by rw [heq]; rfl
    have hpos := length_blockBinaryString_ge_two (Nat.succ_pos m₁) hs₁ ht₁
    omega
  | m₁ + 1, m₂ + 1, s₁, t₁, s₂, t₂, hs₁, ht₁, hs₂, ht₂, heq => by
    rw [blockBinaryString_succ, blockBinaryString_succ, List.append_assoc, List.append_assoc] at heq
    have htail_head_ne_false {a : ℕ} {b : List Bool} (ha : 1 ≤ a) :
        ∀ h : 0 < (List.replicate a true ++ b).length,
          (List.replicate a true ++ b)[0]'h ≠ false := fun h ↦ by
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      decide
    obtain ⟨hs0, hrest⟩ := eq_of_replicate_append_of_head_ne
      (htail_head_ne_false (ht₁ 0)) (htail_head_ne_false (ht₂ 0)) heq
    have hblock_head_ne_true {m : ℕ} {s' t' : Fin m → ℕ} (hs' : ∀ i, 1 ≤ s' i) :
        ∀ h : 0 < (blockBinaryString s' t').length,
          (blockBinaryString s' t')[0]'h ≠ true := fun h ↦ by
      rw [blockBinaryString_getElem_zero hs' h]; decide
    obtain ⟨ht0, htail⟩ := eq_of_replicate_append_of_head_ne
      (hblock_head_ne_true fun i ↦ hs₁ i.succ)
      (hblock_head_ne_true fun i ↦ hs₂ i.succ) hrest
    obtain ⟨hm, hs', ht'⟩ := blockBinaryString_inj_aux
      (fun i ↦ hs₁ i.succ) (fun i ↦ ht₁ i.succ)
      (fun i ↦ hs₂ i.succ) (fun i ↦ ht₂ i.succ) htail
    refine ⟨congrArg Nat.succ hm, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · refine Fin.cases (by simpa using hs0) (fun j ↦ congrFun hs' j) i
    · refine Fin.cases (by simpa using ht0) (fun j ↦ congrFun ht' j) i

/-- **Parameter Injectivity for Positive Block-Run Encodings**: if `s₁, t₁` and `s₂, t₂` have all
entries at least `1` and yield the same `blockBinaryString`, then `k₁ = k₂` and `s₁, t₁` agree
with `s₂, t₂` along `Fin.cast`. -/
theorem blockBinaryString_inj {k₁ k₂ : ℕ} {s₁ t₁ : Fin k₁ → ℕ} {s₂ t₂ : Fin k₂ → ℕ}
    (hs₁ : ∀ i, 1 ≤ s₁ i) (ht₁ : ∀ i, 1 ≤ t₁ i)
    (hs₂ : ∀ i, 1 ≤ s₂ i) (ht₂ : ∀ i, 1 ≤ t₂ i)
    (h : blockBinaryString s₁ t₁ = blockBinaryString s₂ t₂) :
    ∃ hk : k₁ = k₂, s₁ = s₂ ∘ Fin.cast hk ∧ t₁ = t₂ ∘ Fin.cast hk :=
  blockBinaryString_inj_aux hs₁ ht₁ hs₂ ht₂ h

/-- **Block-Run Isomorphism Classification**: for positive block parameters `1 ≤ s₁ i, t₁ i` and
`1 ≤ s₂ i, t₂ i`, `creationThresholdGraph (blockBinaryString s₁ t₁)` and
`creationThresholdGraph (blockBinaryString s₂ t₂)` are isomorphic if and only if `k₁ = k₂` and
their block-size tuples coincide along `Fin.cast`. -/
theorem iso_creationThresholdGraph_blockBinaryString_iff {k₁ k₂ : ℕ}
    {s₁ t₁ : Fin k₁ → ℕ} {s₂ t₂ : Fin k₂ → ℕ}
    (hs₁ : ∀ i, 1 ≤ s₁ i) (ht₁ : ∀ i, 1 ≤ t₁ i)
    (hs₂ : ∀ i, 1 ≤ s₂ i) (ht₂ : ∀ i, 1 ≤ t₂ i) :
    Nonempty (creationThresholdGraph (blockBinaryString s₁ t₁) ≃g
        creationThresholdGraph (blockBinaryString s₂ t₂)) ↔
      ∃ hk : k₁ = k₂, s₁ = s₂ ∘ Fin.cast hk ∧ t₁ = t₂ ∘ Fin.cast hk := by
  constructor
  · intro hiso
    have hstr : blockBinaryString s₁ t₁ = blockBinaryString s₂ t₂ :=
      (creationThresholdGraph_iso_iff (blockBinaryString_getElem_zero hs₁)
        (blockBinaryString_getElem_zero hs₂)).mp hiso
    exact blockBinaryString_inj hs₁ ht₁ hs₂ ht₂ hstr
  · rintro ⟨hk, rfl, rfl⟩; subst hk; exact ⟨Iso.refl⟩

/-- For `2 ≤ n`, `completeCreationSeq n` is the `1`-block binary string with `s = ![1]` and
`t = ![n - 1]`. -/
theorem completeCreationSeq_eq_blockBinaryString {n : ℕ} (hn : 2 ≤ n) :
    completeCreationSeq n =
      blockBinaryString (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [completeCreationSeq, blockBinaryString_succ]

/-- For `2 ≤ n`, `starCreationSeq n` is the `1`-block binary string with `s = ![n - 1]` and
`t = ![1]`. -/
theorem starCreationSeq_eq_blockBinaryString {n : ℕ} (hn : 2 ≤ n) :
    starCreationSeq n =
      blockBinaryString (fun _ : Fin 1 ↦ n - 1) (fun _ : Fin 1 ↦ 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp [starCreationSeq, blockBinaryString_succ]

/-- For `2 ≤ n`, `creationThresholdGraph (blockBinaryString (fun _ : Fin 1 ↦ 1) (fun _ ↦ n - 1))`
equals the complete graph `⊤`. -/
theorem creationThresholdGraph_blockBinaryString_complete {n : ℕ} (hn : 2 ≤ n) :
    creationThresholdGraph (blockBinaryString (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ n - 1)) =
      ⊤ := by
  rw [← completeCreationSeq_eq_blockBinaryString hn]
  exact creationThresholdGraph_completeCreationSeq n

/-- For `2 ≤ n`, `creationThresholdGraph (blockBinaryString (fun _ : Fin 1 ↦ n - 1) (fun _ ↦ 1))`
equals `starGraph ⟨n - 1, _⟩`. -/
theorem creationThresholdGraph_blockBinaryString_star {n : ℕ} (hn : 2 ≤ n) :
    creationThresholdGraph (blockBinaryString (fun _ : Fin 1 ↦ n - 1) (fun _ : Fin 1 ↦ 1)) =
      starGraph ⟨n - 1, by simp⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hseq : blockBinaryString (fun _ : Fin 1 ↦ m + 2 - 1) (fun _ : Fin 1 ↦ 1) =
      List.replicate (m + 2 - 1) false ++ [true] := by simp [blockBinaryString_succ]
  have hstar := creationThresholdGraph_replicate_false_snoc_true (m + 2 - 1)
  ext u v
  have hu : u.val < (List.replicate (m + 2 - 1) false ++ [true]).length :=
    Nat.lt_of_lt_of_eq u.isLt (congrArg List.length hseq)
  have hv : v.val < (List.replicate (m + 2 - 1) false ++ [true]).length :=
    Nat.lt_of_lt_of_eq v.isLt (congrArg List.length hseq)
  have hiff := congrArg
    (fun G : SimpleGraph (Fin (List.replicate (m + 2 - 1) false ++ [true]).length) ↦
      G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩)
    hstar
  simpa only [creationThresholdGraph_adj, starGraph_adj, ne_eq, Fin.ext_iff,
    show (blockBinaryString (fun _ : Fin 1 ↦ m + 2 - 1) (fun _ : Fin 1 ↦ 1))[max u.val v.val]'
        (max_lt u.isLt v.isLt) =
      (List.replicate (m + 2 - 1) false ++ [true])[max u.val v.val]'(max_lt hu hv) from by
        congr 1] using iff_of_eq hiff

end BlockRunNormalForm

section Witnesses

/-! ### Concrete `[Nontrivial]` separation witnesses on `Fin 4` -/

/-- Explicit graph isomorphism exhibiting `diamondGraph` as `creationThresholdGraph [false, false,
true, true]` via swapping `1` and `3`. -/
@[expose]
def diamondGraphIsoCreationThreshold :
    diamondGraph ≃g creationThresholdGraph [false, false, true, true] :=
  diamondGraphIsoThresholdSeqGraph.trans
    { toEquiv := (Equiv.swap (2 : Fin 4) 3).trans
        (finCongr (by decide : 4 = [false, false, true, true].length))
      map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide }

/-- Block-run representation `![2] ![2]` of `[false, false, true, true]`. -/
theorem blockBinaryString_two_two :
    blockBinaryString ![2] ![2] = [false, false, true, true] := by
  simp [blockBinaryString_succ]

/-- Block-run representation `![1, 1] ![1, 1]` of `[false, true, false, true]`. -/
theorem blockBinaryString_one_one_one_one :
    blockBinaryString ![1, 1] ![1, 1] = [false, true, false, true] := by
  decide

/-- Non-isomorphism witness on `Fin 4`: the creation threshold graphs for `0011` and `0101` are
not isomorphic. -/
theorem not_nonempty_iso_creationThresholdGraph_0011_0101 :
    ¬ Nonempty (creationThresholdGraph [false, false, true, true] ≃g
      creationThresholdGraph [false, true, false, true]) := by
  rw [creationThresholdGraph_iso_iff (fun _ ↦ rfl) (fun _ ↦ rfl)]
  decide

/-- Concrete `[Nontrivial]` non-isomorphism witness on `Fin 4`: `diamondGraph` is not isomorphic
to `creationThresholdGraph [false, true, false, true]`. -/
theorem not_nonempty_iso_diamondGraph_creationThresholdGraph_0101 :
    ¬ Nonempty (diamondGraph ≃g creationThresholdGraph [false, true, false, true]) := by
  rintro ⟨e⟩
  exact not_nonempty_iso_creationThresholdGraph_0011_0101
    ⟨diamondGraphIsoCreationThreshold.symm.trans e⟩

end Witnesses

end SimpleGraph
