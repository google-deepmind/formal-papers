module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Tactic.FinCases

/-!
# Extremal Metric Dimension: Graphs with Metric Dimension `n - 2`

This module develops exact metric dimension formulas for complete graphs, complete bipartite
graphs, and complete joins, together with the Chartrand--Eroh--Johnson--Ollermann (2000)
characterization of all finite connected simple graphs of order `n ≥ 4` satisfying
`G.metricDim = n - 2`:

1. **Exact family formulas**: `metricDim_top` (`n - 1`), `metricDim_completeBipartiteGraph_eq`
   (`s + t - 2` for `s, t ≥ 1`, `3 ≤ s + t`), `metricDim_completeJoin_top_bot_eq`
   (`s + t - 2` for `s ≥ 1`, `t ≥ 2`), and `metricDim_completeJoin_top_sum_top_one_eq`
   (`s + t + 1 - 2` for `s, t ≥ 1`).
2. **Diameter-two and cycle/clique structure**: any connected graph of order `n ≥ 4` with
   `G.metricDim = n - 2` satisfies `G.ediam ≤ 2` and `G.diam = 2`, is complete bipartite in the
   bipartite case, and has `3 ≤ G.cliqueNum` in the non-bipartite case (excluding odd cycles of
   length `5` and `≥ 7`).
3. **Chartrand--Eroh--Johnson--Ollermann theorem**: `metricDim_eq_card_sub_two_iff`, characterizing
   `G.metricDim = Fintype.card V - 2` for connected graphs on `4 ≤ Fintype.card V` vertices as
   isomorphism to `K_{s, t}`, `K_s ∨ \overline{K}_t`, or `K_s ∨ (K_t ⊕ K_1)`.
4. **Non-vacuity and sharpness witnesses**: concrete computations on `K_{2,2}`,
   `K_2 ∨ \overline{K}_2`, `K_2 ∨ (K_1 ⊕ K_1)`, and `K_1 ∨ (K_2 ⊕ K_1)`, plus sharpness of
   `4 ≤ Fintype.card V`, `3 ≤ s + t`, and `2 ≤ t`.

## Main declarations

* `SimpleGraph.metricDim_top`, `SimpleGraph.metricDim_completeBipartiteGraph_eq`,
  `SimpleGraph.metricDim_completeJoin_top_bot_eq`,
  `SimpleGraph.metricDim_completeJoin_top_sum_top_one_eq`.
* `SimpleGraph.ediam_le_two_of_metricDim_eq_card_sub_two`,
  `SimpleGraph.ediam_eq_two_of_metricDim_eq_card_sub_two`,
  `SimpleGraph.diam_eq_two_of_metricDim_eq_card_sub_two`,
  `SimpleGraph.nonempty_iso_completeBipartite_of_isBipartite_ediam_le_two`,
  `SimpleGraph.exists_isNClique_three_le_of_not_isBipartite_ediam_le_two_of_metricDim`.
* `SimpleGraph.metricDim_eq_card_sub_two_iff`.
* Witnesses: `SimpleGraph.metricDim_completeBipartiteGraph_two_two`,
  `SimpleGraph.metricDim_completeJoin_top_bot_two_two`,
  `SimpleGraph.metricDim_completeJoin_top_sum_top_one_two_one`,
  `SimpleGraph.metricDim_completeJoin_top_sum_top_one_one_two`,
  `SimpleGraph.metricDim_top_fin_three_sharpness`,
  `SimpleGraph.metricDim_completeBipartiteGraph_one_one_sharpness`,
  `SimpleGraph.metricDim_completeJoin_top_bot_two_one_sharpness`.

## References

* Mohsen Jannesari, *Graphs with constant adjacency dimension*, arXiv:2103.00607 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Exact Metric Dimensions of Complete, Complete Bipartite, and Join Graphs -/

section ExactFamilies

variable {V W : Type*}

private lemma completeJoin_connected [Nonempty V] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : (G.completeJoin H).Connected := by
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rcases x with a | b <;> rcases y with c | d
  · exact Reachable.trans (Adj.reachable (completeJoin_adj_inl_inr G H a w₀))
      (Adj.reachable (completeJoin_adj_inr_inl G H w₀ c))
  · exact Adj.reachable (completeJoin_adj_inl_inr G H a d)
  · exact Adj.reachable (completeJoin_adj_inr_inl G H b c)
  · exact Reachable.trans (Adj.reachable (completeJoin_adj_inr_inl G H b v₀))
      (Adj.reachable (completeJoin_adj_inl_inr G H v₀ d))

private lemma not_mem_pair_of_isTwin {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsMetricGenerator (S : Set V)) {u v : V} (ht : G.IsTwin u v)
    (hu : u ∉ S) (hv : v ∉ S) : False := by
  obtain ⟨w, hwS, hmem⟩ := hS.inter_pair_nonempty_of_isTwin ht
  rcases hmem with rfl | rfl <;> contradiction

private lemma card_sdiff_inter_le_one_of_pairwise_isTwin [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : Finset V} (hS : G.IsMetricGenerator (S : Set V))
    (hA : (A : Set V).Pairwise G.IsTwin) :
    ((Finset.univ \ S) ∩ A).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  rw [Finset.mem_inter, Finset.mem_sdiff] at hx hy
  exact not_mem_pair_of_isTwin hS (hA hx.2 hy.2 hne) hx.1.2 hy.1.2

private lemma metricDim_le_card_sub_two_of_exists_adj_not_adj [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {u v w : V} (huv : u ≠ v)
    (hwu_ne : w ≠ u) (hwv_ne : w ≠ v) (hwu : G.Adj w u) (hwv : ¬ G.Adj w v) :
    G.metricDim ≤ Fintype.card V - 2 := by
  classical
  let S : Finset V := Finset.univ \ {u, v}
  have hwS : w ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwu_ne, hwv_ne]⟩
  have hgen : G.IsMetricGenerator (S : Set V) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    by_cases hx : x ∈ S
    · exact ⟨x, hx, by simp [(hconn.pos_dist_of_ne hxy).ne]⟩
    · by_cases hy : y ∈ S
      · exact ⟨y, hy, by simp [(hconn.pos_dist_of_ne hxy.symm).ne.symm]⟩
      · have hxuv : x = u ∨ x = v := by
          simpa [S, Finset.mem_sdiff, Finset.mem_univ, not_and, not_not, or_iff_not_imp_left]
            using hx
        have hyuv : y = u ∨ y = v := by
          simpa [S, Finset.mem_sdiff, Finset.mem_univ, not_and, not_not, or_iff_not_imp_left]
            using hy
        have hd1 : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hwu
        have hd2 : 1 < G.dist w v := hconn.one_lt_dist_of_ne_of_not_adj hwv_ne hwv
        refine ⟨w, hwS, ?_⟩
        rcases hxuv with rfl | rfl <;> rcases hyuv with rfl | rfl
        · exact (hxy rfl).elim
        · omega
        · omega
        · exact (hxy rfl).elim
  have hsum : S.card + ({u, v} : Finset V).card = Fintype.card V := by
    dsimp only [S]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  rw [Finset.card_pair huv] at hsum
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (by omega)

private lemma isTwin_completeJoin_top_left (H : SimpleGraph W) {i i' : V} (hne : i ≠ i') :
    ((⊤ : SimpleGraph V).completeJoin H).IsTwin (.inl i) (.inl i') := by
  rw [isTwin_iff_forall_adj_of_ne]
  refine ⟨fun h ↦ hne (Sum.inl.inj h), fun w hwi hwi' ↦ ?_⟩
  rcases w with k | j
  · simp only [completeJoin_adj_inl, top_adj, ne_eq]
    exact ⟨fun _ h ↦ hwi' (congrArg Sum.inl h.symm), fun _ h ↦ hwi (congrArg Sum.inl h.symm)⟩
  · simp only [completeJoin_adj_inl_inr]

private lemma isTwin_completeJoin_bot_right (G : SimpleGraph V) {j j' : W} (hne : j ≠ j') :
    (G.completeJoin (⊥ : SimpleGraph W)).IsTwin (.inr j) (.inr j') := by
  rw [isTwin_iff_forall_adj_of_ne]
  refine ⟨fun h ↦ hne (Sum.inr.inj h), fun w hwj hwj' ↦ ?_⟩
  rcases w with i | k
  · simp only [completeJoin_adj_inr_inl]
  · simp only [completeJoin_adj_inr, bot_adj]

private lemma isTwin_completeJoin_sum_top_right (G : SimpleGraph V) (H : SimpleGraph W)
    {t : ℕ} {j j' : Fin t} (hne : j ≠ j') :
    (G.completeJoin ((⊤ : SimpleGraph (Fin t)) ⊕g H)).IsTwin (.inr (.inl j)) (.inr (.inl j')) := by
  rw [isTwin_iff_forall_adj_of_ne]
  refine ⟨fun h ↦ hne (Sum.inl.inj (Sum.inr.inj h)), fun w hw1 hw2 ↦ ?_⟩
  rcases w with i | (k | l)
  · simp only [completeJoin_adj_inr_inl]
  · simp only [completeJoin_adj_inr, sum_adj_inl, top_adj, ne_eq]
    exact ⟨fun _ h ↦ hw2 (congrArg (Sum.inr ∘ Sum.inl) h.symm),
      fun _ h ↦ hw1 (congrArg (Sum.inr ∘ Sum.inl) h.symm)⟩
  · simp only [completeJoin_adj_inr, sum_adj]

/-- Exact metric dimension of the complete graph `(⊤ : SimpleGraph V)` on a finite vertex type. -/
theorem metricDim_top [Fintype V] : (⊤ : SimpleGraph V).metricDim = Fintype.card V - 1 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [hcard]
    exact Nat.le_zero.mp ((metricDim_le_card (⊤ : SimpleGraph V)).trans_eq hcard)
  | inr hne =>
    obtain ⟨v₀⟩ := hne
    refine le_antisymm ?_ ?_
    · let S : Finset V := Finset.univ.erase v₀
      have hgen : (⊤ : SimpleGraph V).IsMetricGenerator (S : Set V) := by
        intro x y hxy
        by_cases hx : x ∈ S
        · exact ⟨x, hx, by simp [(edist_pos_of_ne hxy).ne]⟩
        · have hxv : x = v₀ := by simpa [S] using hx
          have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hxv ▸ hxy.symm, Finset.mem_univ y⟩
          exact ⟨y, hyS, by simp [(edist_pos_of_ne hxy.symm).ne.symm]⟩
      have hcard : S.card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hcard
    · obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_metricDim
      have htw : ((Finset.univ : Finset V) : Set V).Pairwise (⊤ : SimpleGraph V).IsTwin := by
        intro u _ v _ huv
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨huv, fun w hwu hwv ↦ by simp [hwu.symm, hwv.symm]⟩
      have hle := card_sdiff_inter_le_one_of_pairwise_isTwin hS htw
      simp only [Finset.inter_univ] at hle
      have hsum : (Finset.univ \ S).card + S.card = Fintype.card V := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      omega

private lemma card_sdiff_le_two_of_two_twin_parts [Fintype V] {G : SimpleGraph V}
    {S A B : Finset V} (hS : G.IsMetricGenerator (S : Set V))
    (hcover : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hA : (A : Set V).Pairwise G.IsTwin) (hB : (B : Set V).Pairwise G.IsTwin) :
    Fintype.card V - 2 ≤ S.card := by
  classical
  let U := Finset.univ \ S
  have hleA := card_sdiff_inter_le_one_of_pairwise_isTwin hS hA
  have hleB := card_sdiff_inter_le_one_of_pairwise_isTwin hS hB
  change (U ∩ A).card ≤ 1 at hleA
  change (U ∩ B).card ≤ 1 at hleB
  have hsub : U ⊆ (U ∩ A) ∪ (U ∩ B) := fun x hx ↦ by
    rcases hcover x with hxA | hxB
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxB⟩)
  have hUle : U.card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hsum : U.card + S.card = Fintype.card V := by
    dsimp only [U]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  omega

/-- Exact metric dimension of the complete bipartite graph `K_{s, t}` for `1 ≤ s`, `1 ≤ t`, and
`3 ≤ s + t`. -/
theorem metricDim_completeBipartiteGraph_eq {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h3 : 3 ≤ s + t) :
    (completeBipartiteGraph (Fin s) (Fin t)).metricDim = s + t - 2 := by
  have hns : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hnt : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hconn : (completeBipartiteGraph (Fin s) (Fin t)).Connected := by
    rw [← completeJoin_bot_bot]
    exact completeJoin_connected _ _
  refine le_antisymm ?_ ?_
  · have hle : (completeBipartiteGraph (Fin s) (Fin t)).metricDim ≤
        Fintype.card (Fin s ⊕ Fin t) - 2 := by
      let u₀ : Fin s ⊕ Fin t := .inl ⟨0, hs⟩
      let v₀ : Fin s ⊕ Fin t := .inr ⟨0, ht⟩
      rcases le_or_gt 2 s with hs2 | hs1
      · exact metricDim_le_card_sub_two_of_exists_adj_not_adj hconn (u := v₀) (v := u₀)
          (w := .inl ⟨1, hs2⟩) (by simp) (by simp)
          (by simp [u₀, Fin.ext_iff]) (by simp [v₀]) (by simp [u₀])
      · have ht2 : 2 ≤ t := by omega
        exact metricDim_le_card_sub_two_of_exists_adj_not_adj hconn (u := u₀) (v := v₀)
          (w := .inr ⟨1, ht2⟩) (by simp) (by simp)
          (by simp [v₀, Fin.ext_iff]) (by simp [u₀]) (by simp [v₀])
    simpa [Fintype.card_sum, Fintype.card_fin] using hle
  · obtain ⟨S, hcard, hS⟩ :=
      (completeBipartiteGraph (Fin s) (Fin t)).exists_finset_card_eq_metricDim
    let A : Finset (Fin s ⊕ Fin t) := Finset.univ.filter fun x ↦ x.isLeft = true
    let B : Finset (Fin s ⊕ Fin t) := Finset.univ.filter fun x ↦ x.isRight = true
    have hA : (A : Set (Fin s ⊕ Fin t)).Pairwise
        (completeBipartiteGraph (Fin s) (Fin t)).IsTwin := by
      rintro (i | i) hi (j | j) hj hij
      · rw [← completeJoin_bot_bot, isTwin_iff_forall_adj_of_ne]
        refine ⟨hij, fun w hwi hwj ↦ ?_⟩
        rcases w with k | l <;> simp
      all_goals simp [A] at hi hj
    have hB : (B : Set (Fin s ⊕ Fin t)).Pairwise
        (completeBipartiteGraph (Fin s) (Fin t)).IsTwin := by
      rintro (i | i) hi (j | j) hj hij
      · simp [B] at hi
      · simp [B] at hi
      · simp [B] at hj
      · rw [← completeJoin_bot_bot]
        exact isTwin_completeJoin_bot_right ⊥ fun h ↦ hij (congrArg Sum.inr h)
    have hle := card_sdiff_le_two_of_two_twin_parts hS
      (fun x ↦ by rcases x with i | j <;> simp [A, B]) hA hB
    simpa [Fintype.card_sum, Fintype.card_fin, hcard] using hle

/-- Exact metric dimension of the complete join `K_s ∨ \overline{K}_t` for `1 ≤ s` and
`2 ≤ t`. -/
theorem metricDim_completeJoin_top_bot_eq {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    (completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t))).metricDim =
      s + t - 2 := by
  have hns : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hnt : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  let G := completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t))
  have hconn : G.Connected := completeJoin_connected _ _
  refine le_antisymm ?_ ?_
  · have hle := metricDim_le_card_sub_two_of_exists_adj_not_adj hconn
      (u := (.inl ⟨0, hs⟩ : Fin s ⊕ Fin t)) (v := (.inr ⟨0, by omega⟩ : Fin s ⊕ Fin t))
      (w := (.inr ⟨1, ht⟩ : Fin s ⊕ Fin t)) (by simp) (by simp)
      (by simp [Fin.ext_iff]) (completeJoin_adj_inr_inl _ _ _ _)
      (by simp [G, completeJoin_adj_inr])
    simpa [G, Fintype.card_sum, Fintype.card_fin] using hle
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
    let A : Finset (Fin s ⊕ Fin t) := Finset.univ.filter fun x ↦ x.isLeft = true
    let B : Finset (Fin s ⊕ Fin t) := Finset.univ.filter fun x ↦ x.isRight = true
    have hA : (A : Set (Fin s ⊕ Fin t)).Pairwise G.IsTwin := by
      rintro (i | i) hi (j | j) hj hij
      · exact isTwin_completeJoin_top_left _ fun h ↦ hij (congrArg Sum.inl h)
      all_goals simp [A] at hi hj
    have hB : (B : Set (Fin s ⊕ Fin t)).Pairwise G.IsTwin := by
      rintro (i | i) hi (j | j) hj hij
      · simp [B] at hi
      · simp [B] at hi
      · simp [B] at hj
      · exact isTwin_completeJoin_bot_right _ fun h ↦ hij (congrArg Sum.inr h)
    have hle := card_sdiff_le_two_of_two_twin_parts hS
      (fun x ↦ by rcases x with i | j <;> simp [A, B]) hA hB
    simpa [G, Fintype.card_sum, Fintype.card_fin, hcard] using hle

/-- Exact metric dimension of `K_s ∨ (K_t ⊕ K_1)` for `1 ≤ s` and `1 ≤ t`. -/
theorem metricDim_completeJoin_top_sum_top_one_eq {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeJoin (⊤ : SimpleGraph (Fin s))
      ((⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin 1)))).metricDim = s + t + 1 - 2 := by
  have hns : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hnt : Nonempty (Fin t ⊕ Fin 1) := ⟨.inl ⟨0, ht⟩⟩
  let G := completeJoin (⊤ : SimpleGraph (Fin s))
    ((⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin 1)))
  have hconn : G.Connected := completeJoin_connected _ _
  refine le_antisymm ?_ ?_
  · have hle := metricDim_le_card_sub_two_of_exists_adj_not_adj hconn
      (u := (.inl ⟨0, hs⟩ : Fin s ⊕ (Fin t ⊕ Fin 1)))
      (v := (.inr (.inl ⟨0, ht⟩) : Fin s ⊕ (Fin t ⊕ Fin 1)))
      (w := (.inr (.inr 0) : Fin s ⊕ (Fin t ⊕ Fin 1)))
      (by simp) (by simp) (by simp)
      (completeJoin_adj_inr_inl _ _ _ _)
      (by simp [G, completeJoin_adj_inr])
    simpa [G, Fintype.card_sum, Fintype.card_fin, add_assoc] using hle
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
    let U := Finset.univ \ S
    let A : Finset (Fin s ⊕ (Fin t ⊕ Fin 1)) := Finset.univ.filter fun x ↦ x.isLeft = true
    let B : Finset (Fin s ⊕ (Fin t ⊕ Fin 1)) :=
      Finset.univ.filter fun x ↦ (match x with | .inr (.inl _) => true | _ => false) = true
    let c : Fin s ⊕ (Fin t ⊕ Fin 1) := .inr (.inr 0)
    have hA : (A : Set (Fin s ⊕ (Fin t ⊕ Fin 1))).Pairwise G.IsTwin := by
      rintro (i | (j | k)) hi (i' | (j' | k')) hj hij
      · exact isTwin_completeJoin_top_left _ fun h ↦ hij (congrArg Sum.inl h)
      all_goals simp [A] at hi hj
    have hB : (B : Set (Fin s ⊕ (Fin t ⊕ Fin 1))).Pairwise G.IsTwin := by
      rintro (i | (j | k)) hi (i' | (j' | k')) hj hij
      · simp [B] at hi
      · simp [B] at hi
      · simp [B] at hi
      · simp [B] at hj
      · exact isTwin_completeJoin_sum_top_right _ _ fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inl) h)
      all_goals simp [B] at hi hj
    have hleA := card_sdiff_inter_le_one_of_pairwise_isTwin hS hA
    have hleB := card_sdiff_inter_le_one_of_pairwise_isTwin hS hB
    change (U ∩ A).card ≤ 1 at hleA
    change (U ∩ B).card ≤ 1 at hleB
    have hU_le : U.card ≤ 2 := by
      by_cases hcU : c ∈ U
      · have hnot_both : ¬ ((U ∩ A).Nonempty ∧ (U ∩ B).Nonempty) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          rw [Finset.mem_inter, Finset.mem_sdiff] at ha hb
          have ha_not : a ∉ S := ha.1.2
          have hb_not : b ∉ S := hb.1.2
          have hc_not : c ∉ S := (Finset.mem_sdiff.mp hcU).2
          rcases a with i | (j | k)
          · rcases b with i' | (j | k)
            · simp [B] at hb
            · have hab : (Sum.inl i : Fin s ⊕ (Fin t ⊕ Fin 1)) ≠ .inr (.inl j) := by simp
              obtain ⟨w, hwS, hdiff⟩ := hS hab
              have hwc : w ≠ c := fun h ↦ hc_not (h ▸ hwS)
              have hwa : G.Adj w (.inl i) := by
                rcases w with i₀ | (j₀ | k₀)
                · rw [completeJoin_adj_inl, top_adj]
                  exact fun h ↦ ha_not (h ▸ hwS)
                · exact completeJoin_adj_inr_inl _ _ _ _
                · exact (hwc (by simp [c, Fin.ext_iff])).elim
              have hwb : G.Adj w (.inr (.inl j)) := by
                rcases w with i₀ | (j₀ | k₀)
                · exact completeJoin_adj_inl_inr _ _ _ _
                · rw [completeJoin_adj_inr, sum_adj_inl, top_adj]
                  exact fun h ↦ hb_not (h ▸ hwS)
                · exact (hwc (by simp [c, Fin.ext_iff])).elim
              exact hdiff (by rw [edist_eq_one_iff_adj.mpr hwa, edist_eq_one_iff_adj.mpr hwb])
            · simp [B] at hb
          all_goals simp [A] at ha
        have hsub : U ⊆ (U ∩ A) ∪ (U ∩ B) ∪ {c} := fun x hx ↦ by
          rcases x with i | (j | k)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hx, by simp [A]⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hx, by simp [B]⟩))
          · have hk0 : k = 0 := Fin.eq_zero k
            subst hk0; exact Finset.mem_union_right _ (Finset.mem_singleton_self c)
        have hcard_ab : (U ∩ A).card = 0 ∨ (U ∩ B).card = 0 := by
          by_contra hpos
          simp only [not_or, ← ne_eq, ← Nat.pos_iff_ne_zero, Finset.card_pos] at hpos
          exact hnot_both hpos
        have hcard_u : U.card ≤ (U ∩ A).card + (U ∩ B).card + 1 :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add (Finset.card_union_le _ _) (by simp)))
        omega
      · have hsub : U ⊆ (U ∩ A) ∪ (U ∩ B) := fun x hx ↦ by
          rcases x with i | (j | k)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp [A]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp [B]⟩)
          · have hk0 : k = 0 := Fin.eq_zero k
            subst hk0; exact (hcU hx).elim
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hsum : U.card + S.card = Fintype.card (Fin s ⊕ (Fin t ⊕ Fin 1)) := by
      dsimp only [U]
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    rw [hcard] at hsum
    dsimp only [G] at hsum
    simp only [Fintype.card_sum, Fintype.card_fin] at hsum
    omega

end ExactFamilies

/-! ### 2. Diameter Two, Bipartite Reduction, and Triangle Existence -/

section StructuralLemmas

variable {V W : Type*}

private lemma not_resolve_triple_of_metricDim_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdim : G.metricDim = Fintype.card V - 2)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h12 : ∃ w ∈ (Finset.univ \ {a, b, c} : Finset V), G.dist w a ≠ G.dist w b)
    (h23 : ∃ w ∈ (Finset.univ \ {a, b, c} : Finset V), G.dist w b ≠ G.dist w c)
    (h13 : ∃ w ∈ (Finset.univ \ {a, b, c} : Finset V), G.dist w a ≠ G.dist w c) : False := by
  let S : Finset V := Finset.univ \ {a, b, c}
  have hgen : G.IsMetricGenerator (S : Set V) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    by_cases hx : x ∈ S
    · exact ⟨x, hx, by simp [(hconn.pos_dist_of_ne hxy).ne]⟩
    · by_cases hy : y ∈ S
      · exact ⟨y, hy, by simp [(hconn.pos_dist_of_ne hxy.symm).ne.symm]⟩
      · have hxabc : x = a ∨ x = b ∨ x = c := by
          simpa [S, Finset.mem_sdiff, Finset.mem_univ, not_and, not_not, or_iff_not_imp_left]
            using hx
        have hyabc : y = a ∨ y = b ∨ y = c := by
          simpa [S, Finset.mem_sdiff, Finset.mem_univ, not_and, not_not, or_iff_not_imp_left]
            using hy
        rcases hxabc with rfl | rfl | rfl <;> rcases hyabc with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact h12
        · exact h13
        · exact let ⟨w, hw, hd⟩ := h12; ⟨w, hw, hd.symm⟩
        · exact (hxy rfl).elim
        · exact h23
        · exact let ⟨w, hw, hd⟩ := h13; ⟨w, hw, hd.symm⟩
        · exact let ⟨w, hw, hd⟩ := h23; ⟨w, hw, hd.symm⟩
        · exact (hxy rfl).elim
  obtain ⟨w, hwS, -⟩ := h12
  have hcard_triple : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hsum : S.card + ({a, b, c} : Finset V).card = Fintype.card V := by
    dsimp only [S]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  rw [hcard_triple] at hsum
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w, hwS⟩
  have hle : G.metricDim ≤ S.card := metricDim_le_of_isMetricGenerator hgen
  omega

private lemma dist_walk_three_prefix {G : SimpleGraph V} (hconn : G.Connected)
    {v₀ v₁ v₂ v₃ v : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (p3 : G.Walk v₃ v)
    (hp : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 p3))).length = G.dist v₀ v) :
    G.dist v₀ v₁ = 1 ∧ G.dist v₀ v₂ = 2 ∧ G.dist v₀ v₃ = 3 := by
  have hdist0v : G.dist v₀ v = p3.length + 3 := by
    simpa [Walk.length_cons, Nat.add_assoc] using hp.symm
  have hd1 : G.dist v₀ v₁ = 1 := dist_eq_one_iff_adj.mpr h01
  have hd2_le : G.dist v₀ v₂ ≤ 2 := dist_le (Walk.cons h01 (Walk.cons h12 .nil))
  have hd2v_le : G.dist v₂ v ≤ p3.length + 1 := by
    simpa [Walk.length_cons] using dist_le (Walk.cons h23 p3)
  have htri2 : G.dist v₀ v ≤ G.dist v₀ v₂ + G.dist v₂ v := hconn.dist_triangle
  have hd2 : G.dist v₀ v₂ = 2 := by omega
  have hd3_le : G.dist v₀ v₃ ≤ 3 := dist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 .nil)))
  have hd3v_le : G.dist v₃ v ≤ p3.length := dist_le p3
  have htri3 : G.dist v₀ v ≤ G.dist v₀ v₃ + G.dist v₃ v := hconn.dist_triangle
  have hd3 : G.dist v₀ v₃ = 3 := by omega
  exact ⟨hd1, hd2, hd3⟩

/-- Any connected finite graph on `n ≥ 4` vertices with `G.metricDim = n - 2` has extended
diameter at most `2`. -/
theorem ediam_le_two_of_metricDim_eq_card_sub_two [Fintype V] {G : SimpleGraph V}
    (h4 : 4 ≤ Fintype.card V) (hconn : G.Connected) (hdim : G.metricDim = Fintype.card V - 2) :
    G.ediam ≤ 2 := by
  classical
  by_contra hnot
  have hlt : 2 < G.ediam := lt_of_not_ge hnot
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hntop : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  obtain ⟨u, v, huv⟩ := exists_edist_eq_ediam_of_ne_top hntop
  have h3e : (3 : ℕ∞) ≤ G.edist u v := by
    rw [huv]; exact Order.add_one_le_of_lt hlt
  have h3 : 3 ≤ G.dist u v := by
    rw [← (hconn u v).coe_dist_eq_edist] at h3e
    exact ENat.natCast_le_natCast.mp h3e
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  cases p with
  | nil => rw [dist_self] at h3; omega
  | @cons _ v₁ _ h01 p1 =>
    cases p1 with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at hp; omega
    | @cons _ v₂ _ h12 p2 =>
      cases p2 with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hp; omega
      | @cons _ v₃ _ h23 p3 =>
        obtain ⟨hd1, hd2, hd3⟩ := dist_walk_three_prefix hconn h01 h12 h23 p3 hp
        have h12_ne : v₁ ≠ v₂ := fun h ↦ by rw [h] at hd1; omega
        have h23_ne : v₂ ≠ v₃ := fun h ↦ by rw [h] at hd2; omega
        have h13_ne : v₁ ≠ v₃ := fun h ↦ by rw [h] at hd1; omega
        have h01_ne : u ≠ v₁ := fun h ↦ by rw [← h, dist_self] at hd1; omega
        have h02_ne : u ≠ v₂ := fun h ↦ by rw [← h, dist_self] at hd2; omega
        have h03_ne : u ≠ v₃ := fun h ↦ by rw [← h, dist_self] at hd3; omega
        have huS : u ∈ (Finset.univ \ {v₁, v₂, v₃} : Finset V) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [h01_ne, h02_ne, h03_ne]⟩
        exact not_resolve_triple_of_metricDim_eq hconn hdim h12_ne h23_ne h13_ne
          ⟨u, huS, by omega⟩ ⟨u, huS, by omega⟩ ⟨u, huS, by omega⟩

/-- Any connected finite graph on `n ≥ 4` vertices with `G.metricDim = n - 2` has extended
diameter equal to `2`. -/
theorem ediam_eq_two_of_metricDim_eq_card_sub_two [Fintype V] {G : SimpleGraph V}
    (h4 : 4 ≤ Fintype.card V) (hconn : G.Connected) (hdim : G.metricDim = Fintype.card V - 2) :
    G.ediam = 2 := by
  have hle := ediam_le_two_of_metricDim_eq_card_sub_two h4 hconn hdim
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne0 : G.ediam ≠ 0 := ediam_ne_zero
  have hne1 : G.ediam ≠ 1 := fun h1 ↦ by
    have htop : G = ⊤ := ediam_eq_one.mp h1
    rw [htop, metricDim_top] at hdim
    omega
  have hge1 : 1 ≤ G.ediam := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
  have h1lt : 1 < G.ediam := lt_of_le_of_ne hge1 hne1.symm
  have h2le : (2 : ℕ∞) ≤ G.ediam := Order.add_one_le_of_lt h1lt
  exact le_antisymm hle h2le

/-- Any connected finite graph on `n ≥ 4` vertices with `G.metricDim = n - 2` has diameter
equal to `2`. -/
theorem diam_eq_two_of_metricDim_eq_card_sub_two [Fintype V] {G : SimpleGraph V}
    (h4 : 4 ≤ Fintype.card V) (hconn : G.Connected) (hdim : G.metricDim = Fintype.card V - 2) :
    G.diam = 2 := by
  rw [diam, ediam_eq_two_of_metricDim_eq_card_sub_two h4 hconn hdim]
  rfl

private noncomputable def isoTopOfIsClique {G : SimpleGraph V}
    {A : Finset V} (hA : G.IsClique (A : Set V)) :
    G.induce (A : Set V) ≃g (⊤ : SimpleGraph (Fin A.card)) where
  toEquiv := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  map_rel_iff' {u v} := by
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    rw [top_adj, ne_eq, e.apply_eq_iff_eq, induce_adj]
    exact ⟨fun hne ↦ hA u.property v.property (fun h ↦ hne (Subtype.ext h)),
      fun hadj h ↦ G.ne_of_adj hadj (congrArg Subtype.val h)⟩

private noncomputable def isoBotOfIsIndepSet {G : SimpleGraph V}
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) :
    G.induce (A : Set V) ≃g (⊥ : SimpleGraph (Fin A.card)) where
  toEquiv := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  map_rel_iff' {u v} := by
    rw [bot_adj, induce_adj]
    exact ⟨False.elim, fun hadj ↦ hA u.property v.property (G.ne_of_adj hadj) hadj⟩

private noncomputable def isoCompleteJoinOfPartition [Fintype V] [DecidableEq V] {α β : Type*}
    {G : SimpleGraph V} {A B : Finset V}
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (e₁ : G.induce (A : Set V) ≃g H₁) (e₂ : G.induce (B : Set V) ≃g H₂) :
    G ≃g H₁.completeJoin H₂ := by
  classical
  let f : α ⊕ β → V := Sum.elim (fun i ↦ (e₁.symm i).val) (fun j ↦ (e₂.symm j).val)
  let g : V → α ⊕ β := fun v ↦
    if hv : v ∈ A then .inl (e₁ ⟨v, hv⟩)
    else .inr (e₂ ⟨v, by
      have hun : v ∈ A ∪ B := hunion ▸ Finset.mem_univ v
      exact (Finset.mem_union.mp hun).resolve_left hv⟩)
  have hleft : Function.LeftInverse g f := by
    rintro (i | j)
    · dsimp only [f, g, Sum.elim_inl]
      have hi : (e₁.symm i).val ∈ A := (e₁.symm i).property
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact congrArg Sum.inl (e₁.apply_symm_apply i)
    · dsimp only [f, g, Sum.elim_inr]
      have hj : (e₂.symm j).val ∉ A := Finset.disjoint_right.mp hdisj (e₂.symm j).property
      rw [dite_eq_right_of_eq_false (eq_false hj)]
      exact congrArg Sum.inr (e₂.apply_symm_apply j)
  have hright : Function.RightInverse g f := fun v ↦ by
    dsimp only [f, g]
    by_cases hv : v ∈ A <;> simp [hv]
  exact (show H₁.completeJoin H₂ ≃g G from {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      rintro (i₁ | j₁) (i₂ | j₂)
      · dsimp only [f, Sum.elim_inl]
        rw [completeJoin_adj_inl]
        exact e₁.symm.map_rel_iff'
      · dsimp only [f, Sum.elim_inl, Sum.elim_inr]
        exact ⟨fun _ ↦ completeJoin_adj_inl_inr _ _ _ _,
          fun _ ↦ hcross _ (e₁.symm i₁).property _ (e₂.symm j₂).property⟩
      · dsimp only [f, Sum.elim_inr, Sum.elim_inl]
        exact ⟨fun _ ↦ completeJoin_adj_inr_inl _ _ _ _,
          fun _ ↦ (hcross _ (e₁.symm i₂).property _ (e₂.symm j₁).property).symm⟩
      · dsimp only [f, Sum.elim_inr]
        rw [completeJoin_adj_inr]
        exact e₂.symm.map_rel_iff' }).symm

/-- Every finite nontrivial connected bipartite graph with extended diameter at most `2` is
isomorphic to a complete bipartite graph `K_{s, t}` with `1 ≤ s` and `1 ≤ t`. -/
theorem nonempty_iso_completeBipartite_of_isBipartite_ediam_le_two [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) [Nontrivial V] (hbip : G.IsBipartite)
    (hdiam : G.ediam ≤ 2) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Nonempty (G ≃g completeBipartiteGraph (Fin s) (Fin t)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨c2⟩ := hbip
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c2
  let A : Finset V := Finset.univ.filter fun v ↦ c v = false
  let B : Finset V := Finset.univ.filter fun v ↦ c v = true
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn x y
  have hstep : ∃ a b : V, G.Adj a b := by
    cases p with
    | nil => exact (hxy rfl).elim
    | @cons _ z _ hadj _ => exact ⟨x, z, hadj⟩
  obtain ⟨a, b, hab⟩ := hstep
  have hcab : c a ≠ c b := c.valid hab
  have hA_ne : A.Nonempty := by
    cases hca : c a <;> cases hcb : c b
    · exact (hcab (hca.trans hcb.symm)).elim
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩⟩
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩⟩
    · exact (hcab (hca.trans hcb.symm)).elim
  have hB_ne : B.Nonempty := by
    cases hca : c a <;> cases hcb : c b
    · exact (hcab (hca.trans hcb.symm)).elim
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩⟩
    · exact (hcab (hca.trans hcb.symm)).elim
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by simp [h1] at h2
  have hunion : A ∪ B = Finset.univ := by
    ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases c v <;> simp
  have hA_ind : G.IsIndepSet (A : Set V) := fun u hu v hv _ hadj ↦ by
    have hcu := (Finset.mem_filter.mp hu).2
    have hcv := (Finset.mem_filter.mp hv).2
    exact c.valid hadj (hcu.trans hcv.symm)
  have hB_ind : G.IsIndepSet (B : Set V) := fun u hu v hv _ hadj ↦ by
    have hcu := (Finset.mem_filter.mp hu).2
    have hcv := (Finset.mem_filter.mp hv).2
    exact c.valid hadj (hcu.trans hcv.symm)
  have hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := by
    intro u hu v hv
    have hcu := (Finset.mem_filter.mp hu).2
    have hcv := (Finset.mem_filter.mp hv).2
    have hcne : c u ≠ c v := by rw [hcu, hcv]; decide
    have hune : u ≠ v := fun h ↦ hcne (congrArg c h)
    have hed : G.edist u v ≤ 2 := hdiam.trans' edist_le_ediam
    have hd : G.dist u v ≤ 2 := by
      rw [← (hconn u v).coe_dist_eq_edist] at hed
      exact ENat.natCast_le_natCast.mp hed
    have hdpos : 0 < G.dist u v := hconn.pos_dist_of_ne hune
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u v
    have hodd : ¬ Even q.length := by
      rw [c.even_length_iff_congr q, hcu, hcv]
      decide
    have hq1 : q.length = 1 := by
      have hne2 : q.length ≠ 2 := fun h2 ↦ hodd (h2 ▸ by decide)
      omega
    exact dist_eq_one_iff_adj.mp (hq.symm.trans hq1)
  refine ⟨A.card, B.card, Finset.card_pos.mpr hA_ne, Finset.card_pos.mpr hB_ne, ⟨?_⟩⟩
  rw [← completeJoin_bot_bot]
  exact isoCompleteJoinOfPartition hdisj hunion hcross
    (isoBotOfIsIndepSet hA_ind) (isoBotOfIsIndepSet hB_ind)

private lemma not_adj_of_oddGirth_eq_five {G : SimpleGraph V} (hg : G.oddGirth = 5)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c := fun hac ↦ by
  have hodd : Odd (Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm .nil))).length := by
    simp only [Walk.length_cons, Walk.length_nil]
    decide
  have hle :=
    (Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm .nil))).oddGirth_le_length_of_odd hodd
  simp only [Walk.length_cons, Walk.length_nil] at hle
  omega

/-- Every finite connected non-bipartite graph with `G.ediam ≤ 2` and
`G.metricDim = Fintype.card V - 2` contains a triangle (`3 ≤ G.cliqueNum`). -/
theorem exists_isNClique_three_le_of_not_isBipartite_ediam_le_two_of_metricDim [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hnbip : ¬ G.IsBipartite) (hdiam : G.ediam ≤ 2) (hdim : G.metricDim = Fintype.card V - 2) :
    3 ≤ G.cliqueNum := by
  classical
  obtain ⟨u, c, hc, hodd, hlen⟩ := exists_oddGirth_eq_length hnbip
  have h3le : 3 ≤ c.length := hlen ▸ three_le_oddGirth hnbip
  have hle5 : c.length ≤ 5 := by
    by_contra hlt7
    have h7 : 7 ≤ c.length := by
      obtain ⟨k, hk⟩ := hodd
      omega
    cases c with
    | nil => simp at hodd
    | @cons _ v₁ _ h01 c1 =>
      cases c1 with
      | nil => simp at h7
      | @cons _ v₂ _ h12 c2 =>
        cases c2 with
        | nil => simp at h7
        | @cons _ v₃ _ h23 p2 =>
          have hlen_c : p2.length + 3 = G.oddGirth := by
            simpa [Walk.length_cons, Nat.add_assoc] using hlen.symm
          have hed : G.edist u v₃ ≤ 2 := hdiam.trans' edist_le_ediam
          have hd : G.dist u v₃ ≤ 2 := by
            rw [← (hconn u v₃).coe_dist_eq_edist] at hed
            exact ENat.natCast_le_natCast.mp hed
          obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u v₃
          have hqle2 : q.length ≤ 2 := hq ▸ hd
          by_cases hqodd : Odd q.length
          · let w₁ : G.Walk u u := q.append p2
            have hw₁_odd : Odd w₁.length := by
              have hlen3 : Odd (p2.length + 3) := by
                simpa [Walk.length_cons, Nat.add_assoc] using hodd
              have hp2_even : Even p2.length := by
                obtain ⟨k, hk⟩ := hlen3
                exact ⟨k - 1, by omega⟩
              simpa [w₁, Walk.length_append] using hqodd.add_even hp2_even
            have hw₁_le := w₁.oddGirth_le_length_of_odd hw₁_odd
            simp only [w₁, Walk.length_append] at hw₁_le
            omega
          · have hqeven : Even q.length := Nat.not_odd_iff_even.mp hqodd
            let p₁ : G.Walk u v₃ := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 .nil))
            let w₂ : G.Walk u u := p₁.append q.reverse
            have hw₂_odd : Odd w₂.length := by
              have hp₁_len : p₁.length = 3 := rfl
              simpa [w₂, Walk.length_append, hp₁_len, Walk.length_reverse] using
                (by decide : Odd 3).add_even hqeven
            have hw₂_le := w₂.oddGirth_le_length_of_odd hw₂_odd
            simp only [w₂, p₁, Walk.length_append, Walk.length_cons, Walk.length_nil,
              Walk.length_reverse] at hw₂_le
            omega
  have hl3 : c.length = 3 := by
    by_contra hne3
    have h5 : c.length = 5 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hg5 : G.oddGirth = 5 := hlen.trans h5
    cases c with
    | nil => simp at h5
    | @cons _ v₁ _ h01 c1 =>
      cases c1 with
      | nil => simp at h5
      | @cons _ v₂ _ h12 c2 =>
        cases c2 with
        | nil => simp at h5
        | @cons _ v₃ _ h23 c3 =>
          cases c3 with
          | nil => simp at h5
          | @cons _ v₄ _ h34 c4 =>
            cases c4 with
            | nil => simp at h5
            | @cons _ v₅ _ h40 c5 =>
              have hlen0 : c5.length = 0 := by
                simp only [Walk.length_cons] at h5
                omega
              cases c5 with
              | nil =>
                have hnd := hc.support_nodup
                simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                  List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
                rcases hnd with ⟨⟨h12_ne, h13_ne, h14_ne, h10_ne⟩,
                  ⟨h23_ne, h24_ne, h20_ne⟩, ⟨h34_ne, h30_ne⟩, h40_ne, _⟩
                have hn02 := not_adj_of_oddGirth_eq_five hg5 h01 h12
                have hn03 : ¬ G.Adj u v₃ := fun h ↦
                  not_adj_of_oddGirth_eq_five hg5 h34 h40 h.symm
                have hn13 := not_adj_of_oddGirth_eq_five hg5 h12 h23
                have hn14 : ¬ G.Adj v₁ v₄ := fun h ↦
                  not_adj_of_oddGirth_eq_five hg5 h40 h01 h.symm
                have hn24 := not_adj_of_oddGirth_eq_five hg5 h23 h34
                have hd32 : G.dist v₃ v₂ = 1 := dist_eq_one_iff_adj.mpr h23.symm
                have hd40 : G.dist v₄ u = 1 := dist_eq_one_iff_adj.mpr h40
                have hd30 : 1 < G.dist v₃ u :=
                  hconn.one_lt_dist_of_ne_of_not_adj h30_ne (fun h ↦ hn03 h.symm)
                have hd31 : 1 < G.dist v₃ v₁ :=
                  hconn.one_lt_dist_of_ne_of_not_adj (Ne.symm h13_ne) (fun h ↦ hn13 h.symm)
                have hd41 : 1 < G.dist v₄ v₁ :=
                  hconn.one_lt_dist_of_ne_of_not_adj (Ne.symm h14_ne) (fun h ↦ hn14 h.symm)
                have hd42 : 1 < G.dist v₄ v₂ :=
                  hconn.one_lt_dist_of_ne_of_not_adj (Ne.symm h24_ne) (fun h ↦ hn24 h.symm)
                let S : Finset V := Finset.univ \ {u, v₁, v₂}
                have hv₃S : v₃ ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₃,
                  by simp [h30_ne, Ne.symm h13_ne, Ne.symm h23_ne]⟩
                have hv₄S : v₄ ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₄,
                  by simp [h40_ne, Ne.symm h14_ne, Ne.symm h24_ne]⟩
                exact not_resolve_triple_of_metricDim_eq hconn hdim
                  (Ne.symm h10_ne) h12_ne (Ne.symm h20_ne)
                  ⟨v₄, hv₄S, by omega⟩ ⟨v₃, hv₃S, by omega⟩ ⟨v₃, hv₃S, by omega⟩
              | cons _ _ => simp at hlen0
  cases c with
  | nil => simp at hl3
  | @cons _ v₁ _ h01 c1 =>
    cases c1 with
    | nil => simp at hl3
    | @cons _ v₂ _ h12 c2 =>
      cases c2 with
      | nil => simp at hl3
      | @cons _ v₃ _ h20 c3 =>
        have hlen0 : c3.length = 0 := by simp only [Walk.length_cons] at hl3; omega
        cases c3 with
        | nil =>
          have hcl : G.IsNClique 3 {u, v₁, v₂} :=
            is3Clique_triple_iff.mpr ⟨h01, h20.symm, h12⟩
          exact hcl.card_eq ▸ hcl.isClique.card_le_cliqueNum
        | cons _ _ => simp at hlen0

end StructuralLemmas

/-! ### 3. Chartrand--Eroh--Johnson--Ollermann Characterization (`dim(G) = n - 2`) -/

section Characterization

variable {V : Type*}

private lemma exists_nonadj_of_maxClique [Finite V]
    {G : SimpleGraph V} {Q : Finset V} (hQ : G.IsNClique G.cliqueNum Q)
    (x : V) : ∃ q ∈ Q, ¬ G.Adj x q := by
  classical
  by_contra hnot
  push Not at hnot
  have hcl : G.IsNClique (G.cliqueNum + 1) (insert x Q) := hQ.insert hnot
  have hle := hcl.isClique.card_le_cliqueNum
  rw [hcl.card_eq] at hle
  omega

private lemma exists_adj_of_mem_sdiff_maxClique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.ediam ≤ 2)
    (hdim : G.metricDim = Fintype.card V - 2)
    {Q : Finset V} (hQ : G.IsNClique G.cliqueNum Q) (h3 : 3 ≤ Q.card)
    {x : V} (hx : x ∈ Finset.univ \ Q) : ∃ q ∈ Q, G.Adj x q := by
  by_contra hno
  push Not at hno
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₁, hq₁Q⟩ := hQ_ne
  have hxQ : x ∉ Q := (Finset.mem_sdiff.mp hx).2
  have hxq₁ : x ≠ q₁ := fun h ↦ hxQ (h ▸ hq₁Q)
  have hnxq₁ : ¬ G.Adj x q₁ := hno q₁ hq₁Q
  have hed : G.edist x q₁ = 2 := by
    refine le_antisymm (hdiam.trans' edist_le_ediam) ?_
    have h1lt : 1 < G.dist x q₁ := hconn.one_lt_dist_of_ne_of_not_adj hxq₁ hnxq₁
    rw [← (hconn x q₁).coe_dist_eq_edist]
    exact_mod_cast (by omega : 2 ≤ G.dist x q₁)
  obtain ⟨y, hy⟩ := (edist_eq_two_iff.mp hed).2.2
  obtain ⟨hxy, hyq₁⟩ := G.mem_commonNeighbors.mp hy
  have hyQ : y ∉ Q := fun hyin ↦ hno y hyin hxy
  obtain ⟨q₂, hq₂Q, hnyq₂⟩ := exists_nonadj_of_maxClique hQ y
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hnyq₂ (h ▸ hyq₁.symm)
  have hsubQ : ({q₁, q₂} : Finset V).card < Q.card := by
    have := Finset.card_pair hq₁₂; omega
  obtain ⟨q₃, hq₃Q, hq₃not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsubQ
  have hq₁₃ : q₁ ≠ q₃ := fun h ↦ hq₃not (by simp [h])
  have hq₂₃ : q₂ ≠ q₃ := fun h ↦ hq₃not (by simp [h])
  have hxq₂ : x ≠ q₂ := fun h ↦ hxQ (h ▸ hq₂Q)
  have hxq₃ : x ≠ q₃ := fun h ↦ hxQ (h ▸ hq₃Q)
  have hyq₂ : y ≠ q₂ := fun h ↦ hyQ (h ▸ hq₂Q)
  have hS_y : y ∈ (Finset.univ \ {x, q₁, q₂} : Finset V) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hxy.ne.symm, hyq₁.ne.symm, hyq₂]⟩
  have hS_q₃ : q₃ ∈ (Finset.univ \ {x, q₁, q₂} : Finset V) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ q₃, by simp [hxq₃.symm, hq₁₃.symm, hq₂₃.symm]⟩
  have hdyx : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
  have hdyq₁ : G.dist y q₁ = 1 := dist_eq_one_iff_adj.mpr hyq₁.symm
  have hdyq₂ : 1 < G.dist y q₂ :=
    hconn.one_lt_dist_of_ne_of_not_adj (fun h ↦ hyQ (h ▸ hq₂Q)) hnyq₂
  have hdq₃x : 1 < G.dist q₃ x :=
    hconn.one_lt_dist_of_ne_of_not_adj hxq₃.symm (fun h ↦ hno q₃ hq₃Q h.symm)
  have hdq₃q₁ : G.dist q₃ q₁ = 1 := dist_eq_one_iff_adj.mpr (hQ.isClique hq₃Q hq₁Q hq₁₃.symm)
  have hdq₃q₂ : G.dist q₃ q₂ = 1 := dist_eq_one_iff_adj.mpr (hQ.isClique hq₃Q hq₂Q hq₂₃.symm)
  exact not_resolve_triple_of_metricDim_eq hconn hdim hxq₁ hq₁₂ hxq₂
    ⟨q₃, hS_q₃, by omega⟩ ⟨y, hS_y, by omega⟩ ⟨y, hS_y, by omega⟩

private lemma exists_unique_nonadj_of_mem_sdiff_maxClique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : G.ediam ≤ 2)
    (hdim : G.metricDim = Fintype.card V - 2)
    {Q : Finset V} (hQ : G.IsNClique G.cliqueNum Q) (h3 : 3 ≤ Q.card)
    (hR2 : 2 ≤ (Finset.univ \ Q).card) {x : V} (hx : x ∈ Finset.univ \ Q) :
    ∃! q : V, q ∈ Q ∧ ¬ G.Adj x q := by
  obtain ⟨q₀, hq₀Q, hnxq₀⟩ := exists_nonadj_of_maxClique hQ x
  refine ⟨q₀, ⟨hq₀Q, hnxq₀⟩, fun q ⟨hqQ, hnxq⟩ ↦ ?_⟩
  by_contra hqq₀
  obtain ⟨a, haQ, hxa⟩ := exists_adj_of_mem_sdiff_maxClique hconn hdiam hdim hQ h3 hx
  have haq : a ≠ q := fun h ↦ hnxq (h ▸ hxa)
  have haq₀ : a ≠ q₀ := fun h ↦ hnxq₀ (h ▸ hxa)
  have hR_sub : ({x} : Finset V).card < (Finset.univ \ Q).card := by simp; omega
  obtain ⟨y, hyR, hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card hR_sub
  have hyx' : y ≠ x := fun h ↦ hyx (Finset.mem_singleton.mpr h)
  have hyQ : y ∉ Q := (Finset.mem_sdiff.mp hyR).2
  have hxQ : x ∉ Q := (Finset.mem_sdiff.mp hx).2
  have hay : a ≠ y := fun h ↦ hyQ (h ▸ haQ)
  have hqy : q ≠ y := fun h ↦ hyQ (h ▸ hqQ)
  have hq₀y : q₀ ≠ y := fun h ↦ hyQ (h ▸ hq₀Q)
  have hy_adj_of : ∀ b ∈ Q, a ≠ b → ¬ G.Adj x b → ∀ z ∈ Q, z ≠ a → z ≠ b → G.Adj z y := by
    intro b hbQ hab hnxb z hzQ hza hzb
    by_contra hnz
    have hby : b ≠ y := fun h ↦ hyQ (h ▸ hbQ)
    have hzy : z ≠ y := fun h ↦ hyQ (h ▸ hzQ)
    have hxa_ne : x ≠ a := fun h ↦ hxQ (h ▸ haQ)
    have hxb_ne : x ≠ b := fun h ↦ hxQ (h ▸ hbQ)
    have hS_x : x ∈ (Finset.univ \ {a, b, y} : Finset V) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxa_ne, hxb_ne, hyx'.symm]⟩
    have hS_z : z ∈ (Finset.univ \ {a, b, y} : Finset V) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hza, hzb, hzy]⟩
    have hdxa : G.dist x a = 1 := dist_eq_one_iff_adj.mpr hxa
    have hdxb : 1 < G.dist x b := hconn.one_lt_dist_of_ne_of_not_adj hxb_ne hnxb
    have hdza : G.dist z a = 1 := dist_eq_one_iff_adj.mpr (hQ.isClique hzQ haQ hza)
    have hdzb : G.dist z b = 1 := dist_eq_one_iff_adj.mpr (hQ.isClique hzQ hbQ hzb)
    have hdzy : 1 < G.dist z y := hconn.one_lt_dist_of_ne_of_not_adj hzy hnz
    exact not_resolve_triple_of_metricDim_eq hconn hdim hab hby hay
      ⟨x, hS_x, by omega⟩ ⟨z, hS_z, by omega⟩ ⟨z, hS_z, by omega⟩
  have hyq₀ : G.Adj q₀ y := hy_adj_of q hqQ haq hnxq q₀ hq₀Q haq₀.symm (Ne.symm hqq₀)
  have hyq : G.Adj q y := hy_adj_of q₀ hq₀Q haq₀ hnxq₀ q hqQ haq.symm hqq₀
  have hnya : ¬ G.Adj y a := by
    obtain ⟨z, hzQ, hnyz⟩ := exists_nonadj_of_maxClique hQ y
    by_cases hza : z = a
    · exact hza ▸ hnyz
    · by_cases hzq : z = q
      · exact (hnyz (hzq ▸ hyq.symm)).elim
      · exact (hnyz (hy_adj_of q hqQ haq hnxq z hzQ hza hzq).symm).elim
  have hax : a ≠ x := fun h ↦ hxQ (h ▸ haQ)
  have hqx : q ≠ x := fun h ↦ hxQ (h ▸ hqQ)
  have hq₀x : q₀ ≠ x := fun h ↦ hxQ (h ▸ hq₀Q)
  have hS_y : y ∈ (Finset.univ \ {a, q, x} : Finset V) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hay.symm, hqy.symm, hyx']⟩
  have hS_q₀ : q₀ ∈ (Finset.univ \ {a, q, x} : Finset V) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ q₀, by simp [haq₀.symm, Ne.symm hqq₀, hq₀x]⟩
  have hdya : 1 < G.dist y a := hconn.one_lt_dist_of_ne_of_not_adj hay.symm hnya
  have hdyq : G.dist y q = 1 := dist_eq_one_iff_adj.mpr hyq.symm
  have hdq₀a : G.dist q₀ a = 1 := dist_eq_one_iff_adj.mpr (hQ.isClique hq₀Q haQ haq₀.symm)
  have hdq₀q : G.dist q₀ q = 1 := dist_eq_one_iff_adj.mpr (hQ.isClique hq₀Q hqQ (Ne.symm hqq₀))
  have hdq₀x : 1 < G.dist q₀ x :=
    hconn.one_lt_dist_of_ne_of_not_adj hq₀x (fun h ↦ hnxq₀ h.symm)
  exact not_resolve_triple_of_metricDim_eq hconn hdim haq hqx hax
    ⟨y, hS_y, by omega⟩ ⟨q₀, hS_q₀, by omega⟩ ⟨q₀, hS_q₀, by omega⟩

private lemma unique_nonadj_eq_of_mem_sdiff_maxClique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdim : G.metricDim = Fintype.card V - 2)
    {Q : Finset V} (h3 : 3 ≤ Q.card)
    {x y q₁ q₂ : V} (hx : x ∈ Finset.univ \ Q) (hy : y ∈ Finset.univ \ Q)
    (hq₁Q : q₁ ∈ Q) (hq₂Q : q₂ ∈ Q)
    (hx_only : ¬ G.Adj x q₁ ∧ ∀ q ∈ Q, q ≠ q₁ → G.Adj x q)
    (hy_only : ¬ G.Adj y q₂ ∧ ∀ q ∈ Q, q ≠ q₂ → G.Adj y q) : q₁ = q₂ := by
  by_contra hne
  have hsubQ : ({q₁, q₂} : Finset V).card < Q.card := by
    have := Finset.card_pair hne; omega
  obtain ⟨q₃, hq₃Q, hq₃not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsubQ
  have hq₁₃ : q₁ ≠ q₃ := fun h ↦ hq₃not (by simp [h])
  have hq₂₃ : q₂ ≠ q₃ := fun h ↦ hq₃not (by simp [h])
  have hxQ : x ∉ Q := (Finset.mem_sdiff.mp hx).2
  have hyQ : y ∉ Q := (Finset.mem_sdiff.mp hy).2
  have hx1 : x ≠ q₁ := fun h ↦ hxQ (h ▸ hq₁Q)
  have hx2 : x ≠ q₂ := fun h ↦ hxQ (h ▸ hq₂Q)
  have hx3 : x ≠ q₃ := fun h ↦ hxQ (h ▸ hq₃Q)
  have hy1 : y ≠ q₁ := fun h ↦ hyQ (h ▸ hq₁Q)
  have hy2 : y ≠ q₂ := fun h ↦ hyQ (h ▸ hq₂Q)
  have hy3 : y ≠ q₃ := fun h ↦ hyQ (h ▸ hq₃Q)
  have hS_x : x ∈ (Finset.univ \ {q₁, q₂, q₃} : Finset V) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx1, hx2, hx3]⟩
  have hS_y : y ∈ (Finset.univ \ {q₁, q₂, q₃} : Finset V) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hy1, hy2, hy3]⟩
  have hdx1 : 1 < G.dist x q₁ := hconn.one_lt_dist_of_ne_of_not_adj hx1 hx_only.1
  have hdx2 : G.dist x q₂ = 1 := dist_eq_one_iff_adj.mpr (hx_only.2 q₂ hq₂Q (Ne.symm hne))
  have hdx3 : G.dist x q₃ = 1 := dist_eq_one_iff_adj.mpr (hx_only.2 q₃ hq₃Q hq₁₃.symm)
  have hdy2 : 1 < G.dist y q₂ := hconn.one_lt_dist_of_ne_of_not_adj hy2 hy_only.1
  have hdy3 : G.dist y q₃ = 1 := dist_eq_one_iff_adj.mpr (hy_only.2 q₃ hq₃Q hq₂₃.symm)
  exact not_resolve_triple_of_metricDim_eq hconn hdim hne hq₂₃ hq₁₃
    ⟨x, hS_x, by omega⟩ ⟨y, hS_y, by omega⟩ ⟨x, hS_x, by omega⟩

private lemma isIndepSet_sdiff_maxClique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} (hQ : G.IsNClique G.cliqueNum Q)
    {q₀ : V} (hq₀Q : q₀ ∈ Q)
    (hall : ∀ x ∈ Finset.univ \ Q, ¬ G.Adj x q₀ ∧ ∀ q ∈ Q, q ≠ q₀ → G.Adj x q) :
    G.IsIndepSet ((Finset.univ \ Q : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  have hxR : x ∈ Finset.univ \ Q := by simpa using hx
  have hyR : y ∈ Finset.univ \ Q := by simpa using hy
  have hxe : G.IsNClique (G.cliqueNum - 1) (Q.erase q₀) := hQ.erase_of_mem hq₀Q
  have hcl1 : G.IsNClique G.cliqueNum (insert y (Q.erase q₀)) := by
    have h1 := hxe.insert fun q hq ↦ (hall y hyR).2 q
      (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    have hpos : 1 ≤ G.cliqueNum := by
      rw [← hQ.card_eq]; exact Finset.card_pos.mpr ⟨q₀, hq₀Q⟩
    simpa [Nat.sub_add_cancel hpos] using h1
  have hcl2 : G.IsNClique (G.cliqueNum + 1) (insert x (insert y (Q.erase q₀))) := by
    refine hcl1.insert fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hadj
    · exact (hall x hxR).2 z (Finset.mem_of_mem_erase hz')
        (Finset.ne_of_mem_erase hz')
  have hle := hcl2.isClique.card_le_cliqueNum
  rw [hcl2.card_eq] at hle
  omega

/-- **Chartrand--Eroh--Johnson--Ollermann Theorem (2000)**: for a finite connected simple graph
`G` on `n ≥ 4` vertices, `G.metricDim = n - 2` if and only if `G` is isomorphic to
`K_{s, t}` (`s, t ≥ 1`), `K_s ∨ \overline{K}_t` (`s ≥ 1, t ≥ 2`), or
`K_s ∨ (K_t ⊕ K_1)` (`s, t ≥ 1`). -/
theorem metricDim_eq_card_sub_two_iff [Fintype V] {G : SimpleGraph V}
    (h4 : 4 ≤ Fintype.card V) (hconn : G.Connected) :
    G.metricDim = Fintype.card V - 2 ↔
      (∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Nonempty (G ≃g completeBipartiteGraph (Fin s) (Fin t))) ∨
      (∃ s t : ℕ, 1 ≤ s ∧ 2 ≤ t ∧
        Nonempty (G ≃g completeJoin (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin t)))) ∨
      (∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧
        Nonempty (G ≃g completeJoin (⊤ : SimpleGraph (Fin s))
          ((⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin 1))))) := by
  classical
  constructor
  · intro hdim
    have hdiam : G.ediam ≤ 2 := ediam_le_two_of_metricDim_eq_card_sub_two h4 hconn hdim
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases hbip : G.IsBipartite
    · exact Or.inl (nonempty_iso_completeBipartite_of_isBipartite_ediam_le_two hconn hbip hdiam)
    · have h3ω : 3 ≤ G.cliqueNum :=
        exists_isNClique_three_le_of_not_isBipartite_ediam_le_two_of_metricDim
          hconn hbip hdiam hdim
      obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
      have hQ_card : Q.card = G.cliqueNum := hQ.card_eq
      have hntop : G ≠ ⊤ := fun htop ↦ by
        rw [htop, metricDim_top] at hdim
        omega
      have hω_lt : G.cliqueNum < Fintype.card V := by
        have hle := G.cliqueNum_le_natCard
        rw [Nat.card_eq_fintype_card] at hle
        exact lt_of_le_of_ne hle (fun heq ↦ hntop (cliqueNum_eq_natCard.mp
          (by simpa [Nat.card_eq_fintype_card] using heq)))
      let R : Finset V := Finset.univ \ Q
      have hsum_QR : R.card + Q.card = Fintype.card V := by
        dsimp only [R]
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      have hR_pos : 1 ≤ R.card := by omega
      rcases eq_or_lt_of_le hR_pos with hR1 | hR2
      · right; right
        obtain ⟨x₀, hx₀R⟩ := Finset.card_eq_one.mp hR1.symm
        have hx₀_mem : x₀ ∈ R := hx₀R ▸ Finset.mem_singleton_self x₀
        have hx₀Q : x₀ ∉ Q := (Finset.mem_sdiff.mp hx₀_mem).2
        let SQ : Finset V := Q.filter fun q ↦ G.Adj x₀ q
        let TQ : Finset V := Q.filter fun q ↦ ¬ G.Adj x₀ q
        have hSQ_pos : 1 ≤ SQ.card := by
          obtain ⟨y, hy⟩ := exists_ne x₀
          obtain ⟨p⟩ := hconn x₀ y
          cases p with
          | nil => exact (hy rfl).elim
          | @cons _ z _ hxz _ =>
            have hzR : z ∉ R := by
              rw [hx₀R, Finset.mem_singleton]
              exact hxz.ne.symm
            have hzQ : z ∈ Q := by simpa [R] using hzR
            exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzQ, hxz⟩⟩
        have hTQ_pos : 1 ≤ TQ.card := by
          obtain ⟨q, hqQ, hnxq⟩ := exists_nonadj_of_maxClique hQ x₀
          exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hnxq⟩⟩
        let B : Finset V := insert x₀ TQ
        have hdisj : Disjoint SQ B := by
          refine Finset.disjoint_left.mpr fun v hvS hvB ↦ ?_
          have hvQ : v ∈ Q := (Finset.mem_filter.mp hvS).1
          have hvadj : G.Adj x₀ v := (Finset.mem_filter.mp hvS).2
          rcases Finset.mem_insert.mp hvB with rfl | hvT
          · exact hx₀Q hvQ
          · exact (Finset.mem_filter.mp hvT).2 hvadj
        have hunion : SQ ∪ B = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hvQ : v ∈ Q
          · by_cases hvadj : G.Adj x₀ v
            · exact Or.inl (Finset.mem_filter.mpr ⟨hvQ, hvadj⟩)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvQ, hvadj⟩))
          · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩
            rw [hx₀R, Finset.mem_singleton] at hvR
            subst hvR; exact Or.inr (Finset.mem_insert_self _ _)
        have hcross : ∀ a ∈ SQ, ∀ b ∈ B, G.Adj a b := by
          intro a ha b hb
          have haQ : a ∈ Q := (Finset.mem_filter.mp ha).1
          have ha_adj : G.Adj x₀ a := (Finset.mem_filter.mp ha).2
          rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact ha_adj.symm
          · have hbQ : b ∈ Q := (Finset.mem_filter.mp hbT).1
            have hab : a ≠ b := fun h ↦ (Finset.mem_filter.mp hbT).2 (h ▸ ha_adj)
            exact hQ.isClique haQ hbQ hab
        have hSQ_cl : G.IsClique (SQ : Set V) :=
          hQ.isClique.subset (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
        let eT : (TQ : Set V) ≃ Fin TQ.card := Fintype.equivFinOfCardEq (Fintype.card_coe TQ)
        have hx₀TQ : x₀ ∉ TQ := fun h ↦ hx₀Q (Finset.mem_filter.mp h).1
        let fB : Fin TQ.card ⊕ Fin 1 → ↥(B : Set V) :=
          Sum.elim (fun i ↦ ⟨(eT.symm i).val, Finset.mem_insert_of_mem (eT.symm i).property⟩)
            (fun _ ↦ ⟨x₀, Finset.mem_insert_self x₀ TQ⟩)
        let gB : ↥(B : Set V) → Fin TQ.card ⊕ Fin 1 := fun v ↦
          if hv : v.val ∈ TQ then .inl (eT ⟨v.val, hv⟩) else .inr 0
        have hleftB : Function.LeftInverse gB fB := by
          rintro (i | j)
          · dsimp only [fB, gB, Sum.elim_inl]
            have hi : (eT.symm i).val ∈ TQ := (eT.symm i).property
            rw [dite_eq_left_of_eq_true (eq_true hi)]
            exact congrArg Sum.inl (eT.apply_symm_apply i)
          · have hj0 : j = 0 := Fin.eq_zero j
            subst hj0
            dsimp only [fB, gB, Sum.elim_inr]
            rw [dite_eq_right_of_eq_false (eq_false hx₀TQ)]
        have hrightB : Function.RightInverse gB fB := fun ⟨v, hv⟩ ↦ by
          dsimp only [fB, gB]
          by_cases hvT : v ∈ TQ
          · simp [hvT]
          · have hvx₀ : v = x₀ := (Finset.mem_insert.mp hv).resolve_right hvT
            subst hvx₀; simp [hx₀TQ]
        let eB_rev : ((⊤ : SimpleGraph (Fin TQ.card)) ⊕g (⊤ : SimpleGraph (Fin 1))) ≃g
            G.induce (B : Set V) :=
          { toFun := fB
            invFun := gB
            left_inv := hleftB
            right_inv := hrightB
            map_rel_iff' := by
              rintro (i₁ | j₁) (i₂ | j₂)
              · dsimp only [fB, Sum.elim_inl]
                rw [induce_adj, sum_adj_inl, top_adj, ne_eq]
                refine ⟨fun hadj heq ↦ ?_, fun hne ↦ ?_⟩
                · exact G.ne_of_adj hadj (congrArg (fun k ↦ (eT.symm k).val) heq)
                · have h1Q : (eT.symm i₁).val ∈ Q := (Finset.mem_filter.mp (eT.symm i₁).property).1
                  have h2Q : (eT.symm i₂).val ∈ Q := (Finset.mem_filter.mp (eT.symm i₂).property).1
                  exact hQ.isClique h1Q h2Q (fun h ↦ hne (eT.symm.injective (Subtype.ext h)))
              · dsimp only [fB, Sum.elim_inl, Sum.elim_inr]
                simp only [induce_adj, sum_adj]
                exact ⟨fun h ↦ ((Finset.mem_filter.mp (eT.symm i₁).property).2 h.symm).elim,
                  False.elim⟩
              · dsimp only [fB, Sum.elim_inr, Sum.elim_inl]
                simp only [induce_adj, sum_adj]
                exact ⟨fun h ↦ ((Finset.mem_filter.mp (eT.symm i₂).property).2 h).elim, False.elim⟩
              · have hj1 : j₁ = 0 := Fin.eq_zero j₁
                have hj2 : j₂ = 0 := Fin.eq_zero j₂
                subst hj1; subst hj2
                simp }
        exact ⟨SQ.card, TQ.card, hSQ_pos, hTQ_pos,
          ⟨isoCompleteJoinOfPartition hdisj hunion hcross
            (isoTopOfIsClique hSQ_cl) eB_rev.symm⟩⟩
      · right; left
        have hR2' : 2 ≤ R.card := by omega
        obtain ⟨x₀, hx₀R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        obtain ⟨q₀, ⟨hq₀Q, hnx₀q₀⟩, huniq₀⟩ :=
          exists_unique_nonadj_of_mem_sdiff_maxClique hconn hdiam hdim hQ (by omega) hR2' hx₀R
        have hall : ∀ x ∈ R, ¬ G.Adj x q₀ ∧ ∀ q ∈ Q, q ≠ q₀ → G.Adj x q := by
          intro x hxR
          obtain ⟨q₁, ⟨hq₁Q, hnxq₁⟩, huniq₁⟩ :=
            exists_unique_nonadj_of_mem_sdiff_maxClique hconn hdiam hdim hQ (by omega) hR2' hxR
          have hx_only : ¬ G.Adj x q₁ ∧ ∀ q ∈ Q, q ≠ q₁ → G.Adj x q :=
            ⟨hnxq₁, fun q hqQ hqq₁ ↦ by_contra fun hnz ↦ hqq₁ (huniq₁ q ⟨hqQ, hnz⟩)⟩
          have hx₀_only : ¬ G.Adj x₀ q₀ ∧ ∀ q ∈ Q, q ≠ q₀ → G.Adj x₀ q :=
            ⟨hnx₀q₀, fun q hqQ hqq₀ ↦ by_contra fun hnz ↦ hqq₀ (huniq₀ q ⟨hqQ, hnz⟩)⟩
          have hqeq : q₁ = q₀ :=
            unique_nonadj_eq_of_mem_sdiff_maxClique hconn hdim (by omega)
              hxR hx₀R hq₁Q hq₀Q hx_only hx₀_only
          exact hqeq ▸ hx_only
        let K : Finset V := Q.erase q₀
        let I : Finset V := insert q₀ R
        have hdisj : Disjoint K I := by
          refine Finset.disjoint_left.mpr fun v hvK hvI ↦ ?_
          rcases Finset.mem_insert.mp hvI with rfl | hvR
          · exact Finset.notMem_erase _ _ hvK
          · exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_of_mem_erase hvK)
        have hunion : K ∪ I = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hvQ : v ∈ Q
          · by_cases hvq₀ : v = q₀
            · subst hvq₀; exact Or.inr (Finset.mem_insert_self _ _)
            · exact Or.inl (Finset.mem_erase.mpr ⟨hvq₀, hvQ⟩)
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩))
        have hcross : ∀ a ∈ K, ∀ b ∈ I, G.Adj a b := by
          intro a haK b hbI
          have haQ : a ∈ Q := Finset.mem_of_mem_erase haK
          have haq₀ : a ≠ q₀ := Finset.ne_of_mem_erase haK
          rcases Finset.mem_insert.mp hbI with rfl | hbR
          · exact hQ.isClique haQ hq₀Q haq₀
          · exact ((hall b hbR).2 a haQ haq₀).symm
        have hK_cl : G.IsClique (K : Set V) := hQ.isClique.subset (by simp [K])
        have hR_ind := isIndepSet_sdiff_maxClique hQ hq₀Q hall
        have hI_ind : G.IsIndepSet (I : Set V) := by
          intro u hu v hv huv hadj
          simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
          rcases hu with rfl | huR <;> rcases hv with rfl | hvR
          · exact huv rfl
          · exact (hall v hvR).1 hadj.symm
          · exact (hall u huR).1 hadj
          · exact hR_ind huR hvR huv hadj
        have hK_pos : 1 ≤ K.card := by
          rw [Finset.card_erase_of_mem hq₀Q]; omega
        have hI_ge : 2 ≤ I.card := by
          have hq₀R : q₀ ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 hq₀Q
          rw [Finset.card_insert_of_notMem hq₀R]
          omega
        exact ⟨K.card, I.card, hK_pos, hI_ge,
          ⟨isoCompleteJoinOfPartition hdisj hunion hcross
            (isoTopOfIsClique hK_cl) (isoBotOfIsIndepSet hI_ind)⟩⟩
  · rintro (⟨s, t, hs, ht, ⟨e⟩⟩ | ⟨s, t, hs, ht, ⟨e⟩⟩ | ⟨s, t, hs, ht, ⟨e⟩⟩)
    · have hcard : Fintype.card V = s + t := by
        simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e.toEquiv
      rw [e.metricDim_eq, metricDim_completeBipartiteGraph_eq hs ht (by omega), hcard]
    · have hcard : Fintype.card V = s + t := by
        simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e.toEquiv
      rw [e.metricDim_eq, metricDim_completeJoin_top_bot_eq hs ht, hcard]
    · have hcard : Fintype.card V = s + t + 1 := by
        simpa [Fintype.card_sum, Fintype.card_fin, add_assoc] using Fintype.card_congr e.toEquiv
      rw [e.metricDim_eq, metricDim_completeJoin_top_sum_top_one_eq hs ht, hcard]

end Characterization

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete benchmark: `K_{2,2}` (`C_4`) has metric dimension `2`, is connected, and has
diameter `2`. -/
theorem metricDim_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).metricDim = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).diam = 2 := by
  have hdim : (completeBipartiteGraph (Fin 2) (Fin 2)).metricDim = 2 := by
    simpa using metricDim_completeBipartiteGraph_eq (s := 2) (t := 2) (by decide) (by decide)
      (by decide)
  have hconn : (completeBipartiteGraph (Fin 2) (Fin 2)).Connected := by
    rw [← completeJoin_bot_bot]
    exact completeJoin_connected _ _
  have hdiam : (completeBipartiteGraph (Fin 2) (Fin 2)).diam = 2 :=
    diam_eq_two_of_metricDim_eq_card_sub_two (by decide) hconn (by simpa using hdim)
  exact ⟨hdim, hconn, hdiam⟩

/-- Concrete benchmark: `K_2 ∨ \overline{K}_2` (the diamond graph on `4` vertices) has metric
dimension `2`. -/
theorem metricDim_completeJoin_top_bot_two_two :
    (completeJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))).metricDim = 2 := by
  simpa using metricDim_completeJoin_top_bot_eq (s := 2) (t := 2) (by decide) (by decide)

/-- Concrete benchmark: `K_2 ∨ (K_1 ⊕ K_1)` on `4` vertices has metric dimension `2`. -/
theorem metricDim_completeJoin_top_sum_top_one_two_one :
    (completeJoin (⊤ : SimpleGraph (Fin 2))
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 1)))).metricDim = 2 := by
  simpa using metricDim_completeJoin_top_sum_top_one_eq (s := 2) (t := 1) (by decide) (by decide)

/-- Concrete benchmark: `K_1 ∨ (K_2 ⊕ K_1)` (the paw graph on `4` vertices) has metric
dimension `2`. -/
theorem metricDim_completeJoin_top_sum_top_one_one_two :
    (completeJoin (⊤ : SimpleGraph (Fin 1))
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1)))).metricDim = 2 := by
  simpa using metricDim_completeJoin_top_sum_top_one_eq (s := 1) (t := 2) (by decide) (by decide)

/-- Sharpness witness on `K_3`: `(⊤ : SimpleGraph (Fin 3)).metricDim = 2 ≠ Fintype.card (Fin 3) - 2`
and `(⊤ : SimpleGraph (Fin 3)).diam = 1`, illustrating why `G ≠ ⊤` (`G.diam = 2`) and
`4 ≤ Fintype.card V` govern the `n - 2` regime. -/
theorem metricDim_top_fin_three_sharpness :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ (⊤ : SimpleGraph (Fin 3)).metricDim = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).metricDim ≠ Fintype.card (Fin 3) - 2 ∧
      (⊤ : SimpleGraph (Fin 3)).diam = 1 := by
  have hdim : (⊤ : SimpleGraph (Fin 3)).metricDim = 2 := by
    simpa using metricDim_top (V := Fin 3)
  exact ⟨connected_top, hdim, by simp [hdim], diam_top⟩

/-- Sharpness witness for `3 ≤ s + t` in `metricDim_completeBipartiteGraph_eq` and
`4 ≤ Fintype.card V` in `metricDim_eq_card_sub_two_iff`: `K_{1,1} ≃g K_2` has metric dimension
`1 ≠ 1 + 1 - 2`. -/
theorem metricDim_completeBipartiteGraph_one_one_sharpness :
    (completeBipartiteGraph (Fin 1) (Fin 1)).metricDim = 1 ∧
      (completeBipartiteGraph (Fin 1) (Fin 1)).metricDim ≠ 1 + 1 - 2 := by
  have hiso : completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
      left_inv := by rintro (a | b) <;> simp [Fin.eq_zero]
      right_inv := fun i ↦ by fin_cases i <;> simp
      map_rel_iff' := by
        rintro (a | b) (c | d)
        · simp [Fin.eq_zero]
        · simp
        · simp
        · simp [Fin.eq_zero] }
  have hdim : (completeBipartiteGraph (Fin 1) (Fin 1)).metricDim = 1 := by
    rw [hiso.metricDim_eq, metricDim_top]
    decide
  exact ⟨hdim, by simp [hdim]⟩

/-- Sharpness witness for `2 ≤ t` in `metricDim_completeJoin_top_bot_eq`: `K_2 ∨ \overline{K}_1`
is isomorphic to `K_3`, so its metric dimension is `2 ≠ 2 + 1 - 2`. -/
theorem metricDim_completeJoin_top_bot_two_one_sharpness :
    (completeJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1))).metricDim = 2 ∧
      (completeJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1))).metricDim ≠ 2 + 1 - 2 := by
  have hiso : completeJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1)) ≃g
      (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun _ ↦ 2)
      invFun := fun i ↦ if h : i.val < 2 then .inl ⟨i.val, h⟩ else .inr 0
      left_inv := by
        rintro (i | j)
        · simp [i.isLt]
        · have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          simp
      right_inv := fun i ↦ by
        fin_cases i <;> simp
      map_rel_iff' := by
        rintro (i₁ | j₁) (i₂ | j₂)
        · simp [completeJoin_adj_inl, Fin.ext_iff]
        · simp [completeJoin_adj_inl_inr, Fin.ext_iff, Nat.ne_of_lt i₁.isLt]
        · simp [completeJoin_adj_inr_inl, Fin.ext_iff, Nat.ne_of_gt i₂.isLt]
        · have hj1 : j₁ = 0 := Fin.eq_zero j₁
          have hj2 : j₂ = 0 := Fin.eq_zero j₂
          subst hj1; subst hj2
          simp }
  have hdim : (completeJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1))).metricDim = 2 := by
    rw [hiso.metricDim_eq, metricDim_top]
    decide
  exact ⟨hdim, by simp [hdim]⟩

end Witnesses

end SimpleGraph
