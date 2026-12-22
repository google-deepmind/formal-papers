module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import TauCeti.Combinatorics.Hypergraph.PairColor.EquitableRegularization
import TauCeti.Combinatorics.Hypergraph.PairColor.Regular
import TauCeti.Combinatorics.Hypergraph.PairColor.Density
import TauCeti.Combinatorics.Hypergraph.PairColor.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Partition.Equipartition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chvátal–Rödl–Szemerédi–Trotter Linear Ramsey Bound for Bounded-Degree Graphs

This module proves the **Chvátal–Rödl–Szemerédi–Trotter theorem** (1983) under standard Lean
axioms: for every number of colors `r ≥ 1` and maximum degree bound `Δ`, there exists a constant
`C > 0` (depending only on `r` and `Δ`) such that every finite graph `H` with `H.maxDegree ≤ Δ`
satisfies `edgeRamseyNumber (fun _ : Fin r ↦ H) ≤ C * Fintype.card W` (and likewise
`(⊤ : SimpleGraph V).IsEdgeRamsey (fun _ : Fin r ↦ H)` whenever `C * Fintype.card W ≤
Fintype.card V`, across arbitrary universes).

## Main declarations

- `SimpleGraph.isContained_of_colorable_clusters`: pure-graph greedy blow-up embedding lemma from
  a proper `k`-coloring of `H` and vertex clusters satisfying degree-inheritance and slack bounds.
- `SimpleGraph.isEdgeRamsey_top_of_maxDegree_eq_zero`,
  `SimpleGraph.edgeRamseyNumber_maxDegree_zero_le`,
  `SimpleGraph.edgeRamseyNumber_maxDegree_zero_eq`: sharp `C = 1` bound and exact evaluation for
  `Δ = 0`.
- `SimpleGraph.exists_linear_isEdgeRamsey_maxDegree`,
  `SimpleGraph.exists_linear_edgeRamseyNumber_maxDegree`: Chvátal–Rödl–Szemerédi–Trotter linear
  multicolor Ramsey theorem for graphs of bounded maximum degree.
- `SimpleGraph.exists_linear_isEdgeRamsey₂_maxDegree`,
  `SimpleGraph.exists_linear_edgeRamseyNumber₂_maxDegree`: two-color specializations via
  `SimpleGraph.IsEdgeRamsey₂` and `SimpleGraph.edgeRamseyNumber₂`.
- `SimpleGraph.edgeRamseyNumber₂_pathGraph_three_eq`: exact evaluation for `pathGraph 3`
  (`r = 2`, `Δ = 2`), showing `edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) = 3`.

## References

- V. Chvátal, V. Rödl, E. Szemerédi, and W. T. Trotter Jr., *The Ramsey number of a graph with
  bounded maximum degree*, J. Combin. Theory Ser. B **34** (1983), 239–243.
* Jasmin Katz, Xiaopan Lian, Alexandru Malekshahian, Andrey Shapiro, *A linear upper bound for
  zero-sum Ramsey numbers of bounded degree graphs*, arXiv:2512.17790 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

universe u v

/-! ### 1. Pure-Graph Greedy Blow-Up Embedding Lemma -/

section GreedyBlowUp

private lemma antitone_on_le_of_step {s : ℕ → ℕ} {Δ : ℕ}
    (hs : ∀ i < Δ, s (i + 1) ≤ s i) : ∀ {i j : ℕ}, i ≤ j → j ≤ Δ → s j ≤ s i := by
  intro i j hij hjΔ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : i + d ≤ Δ := by omega
    have h2 : i + d < Δ := by omega
    exact (hs (i + d) h2).trans (ih (Nat.le_add_right i d) h1)

/-- Pure-graph greedy blow-up embedding lemma: if `H` admits a proper `k`-coloring `χ`, `B` is a
family of clusters in `G` with size schedule `s : Fin k → ℕ → ℕ` and bad-set bound
`bad : Fin k → ℕ` such that every `U ⊆ B b` of size at least `s b i` leaves at most `bad a`
vertices in `B a` with fewer than `s b (i + 1)` neighbors in `U`, and
`Δ * bad a + Fintype.card W ≤ s a Δ` for all `a`, then `H ⊑ G`. -/
theorem isContained_of_colorable_clusters {V : Type v} {W : Type u} [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    {k Δ : ℕ} (hΔ : H.maxDegree ≤ Δ) (χ : H.Coloring (Fin k))
    (B : Fin k → Finset V) (s : Fin k → ℕ → ℕ) (bad : Fin k → ℕ)
    (hs0 : ∀ a, s a 0 ≤ #(B a))
    (hs_anti : ∀ a, ∀ i < Δ, s a (i + 1) ≤ s a i)
    (hstep : ∀ {a b : Fin k}, a ≠ b → ∀ i < Δ, ∀ U ⊆ B b, s b i ≤ #U →
      #{x ∈ B a | #{y ∈ U | G.Adj x y} < s b (i + 1)} ≤ bad a)
    (hslack : ∀ a, Δ * bad a + Fintype.card W ≤ s a Δ) :
    H ⊑ G := by
  classical
  cases isEmpty_or_nonempty W
  · exact IsContained.of_isEmpty
  let n : ℕ := Fintype.card W
  let ord : Fin n ≃ W := (Fintype.equivFin W).symm
  let pref : ℕ → Finset W := fun m ↦ (Finset.univ.filter fun i : Fin n ↦ i.val < m).image ord
  let pastDeg : ℕ → W → ℕ := fun m w ↦ #((pref m).filter fun u ↦ H.Adj u w)
  let Cand : ℕ → (W → V) → W → Finset V := fun m f w ↦
    (B (χ w)).filter fun x ↦ ∀ u ∈ pref m, H.Adj u w → G.Adj (f u) x
  have hpref0 : pref 0 = ∅ := by ext w; simp [pref]
  have hpref_card : ∀ m ≤ n, #(pref m) ≤ m := fun m _ ↦ by
    refine card_image_le.trans ?_
    rw [← card_image_of_injective _ Fin.val_injective]
    refine (card_le_card fun x hx ↦ ?_).trans (card_range m).le
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_filter.mp hi).2
  have hpast_le : ∀ m w, pastDeg m w ≤ Δ := fun m w ↦
    (card_le_card fun u hu ↦ (H.mem_neighborFinset w u).mpr ((mem_filter.mp hu).2).symm).trans
      ((H.card_neighborFinset_eq_degree w).symm ▸ (H.degree_le_maxDegree w).trans hΔ)
  have hinv : ∀ m ≤ n, ∃ f : W → V,
      Set.InjOn f (pref m) ∧
      (∀ u ∈ pref m, f u ∈ B (χ u)) ∧
      (∀ u ∈ pref m, ∀ v ∈ pref m, H.Adj u v → G.Adj (f u) (f v)) ∧
      (∀ w ∉ pref m, s (χ w) (pastDeg m w) ≤ #(Cand m f w)) := by
    intro m hm
    induction m with
    | zero =>
      have : Nonempty V := by
        obtain ⟨w₀⟩ := ‹Nonempty W›
        have hpos : 0 < #(B (χ w₀)) := lt_of_lt_of_le Fintype.card_pos
          ((Nat.le_add_left _ _).trans ((hslack (χ w₀)).trans
            ((antitone_on_le_of_step (hs_anti (χ w₀)) (Nat.zero_le Δ) le_rfl).trans
              (hs0 (χ w₀)))))
        exact (Finset.card_pos.mp hpos).elim fun x _ ↦ ⟨x⟩
      refine ⟨fun _ ↦ Classical.arbitrary V, by simp [hpref0], by simp [hpref0],
        by simp [hpref0], fun w _ ↦ ?_⟩
      simpa [Cand, pastDeg, hpref0] using hs0 (χ w)
    | succ m ih =>
      obtain ⟨f, hf_inj, hf_B, hf_hom, hf_cand⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < n := hm
      let w₀ : W := ord ⟨m, hm_lt⟩
      have hw₀_not : w₀ ∉ pref m := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := mem_image.mp hmem
        have hi_lt : i.val < m := (mem_filter.mp hi).2
        have : i.val = m := congrArg Fin.val (ord.injective heq)
        omega
      have hpref_succ : pref (m + 1) = insert w₀ (pref m) := by
        ext w; simp only [pref, mem_image, mem_filter, mem_univ, true_and, mem_insert]
        refine ⟨fun ⟨i, hi, hw⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun h ↦ Or.inr ⟨i, h, hw⟩)
          (fun h ↦ Or.inl (hw.symm.trans (congrArg ord (Fin.ext h)))),
          fun h ↦ h.elim (fun hw ↦ ⟨⟨m, hm_lt⟩, Nat.lt_succ_self m, hw.symm⟩)
            (fun ⟨i, hi, hw⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hw⟩)⟩
      let nextNbrs : Finset W := (H.neighborFinset w₀).filter (fun w ↦ w ∉ pref (m + 1))
      let badFor : W → Finset V := fun w ↦
        (B (χ w₀)).filter fun x ↦ #{y ∈ Cand m f w | G.Adj x y} < s (χ w) (pastDeg m w + 1)
      let totalBad : Finset V := nextNbrs.biUnion badFor
      let used : Finset V := (pref m).image f
      have hnext_card : #nextNbrs ≤ Δ := (card_filter_le _ _).trans
        ((H.card_neighborFinset_eq_degree w₀).symm ▸ (H.degree_le_maxDegree w₀).trans hΔ)
      have hbad_bound : ∀ w ∈ nextNbrs, #(badFor w) ≤ bad (χ w₀) := by
        intro w hw
        have hw_adj : H.Adj w₀ w := (H.mem_neighborFinset w₀ w).mp (mem_filter.mp hw).1
        have hw_not_m : w ∉ pref m := fun h ↦
          (mem_filter.mp hw).2 (hpref_succ ▸ mem_insert_of_mem h)
        have hpast_w : pastDeg m w < Δ := by
          have hsub : insert w₀ ((pref m).filter fun u ↦ H.Adj u w) ⊆ H.neighborFinset w := by
            intro u hu
            rcases mem_insert.mp hu with rfl | hu'
            · exact (H.mem_neighborFinset w w₀).mpr hw_adj.symm
            · exact (H.mem_neighborFinset w u).mpr ((mem_filter.mp hu').2).symm
          have hnf : w₀ ∉ (pref m).filter fun u ↦ H.Adj u w :=
            fun h ↦ hw₀_not (mem_filter.mp h).1
          have hlt := card_le_card hsub
          rw [card_insert_of_notMem hnf, H.card_neighborFinset_eq_degree w] at hlt
          exact lt_of_lt_of_le (Nat.lt_of_succ_le hlt) ((H.degree_le_maxDegree w).trans hΔ)
        exact hstep (χ.valid hw_adj) (pastDeg m w) hpast_w (Cand m f w) (filter_subset _ _)
          (hf_cand w hw_not_m)
      have htotalBad_card : #totalBad ≤ Δ * bad (χ w₀) :=
        card_biUnion_le.trans ((sum_le_sum hbad_bound).trans (by
          simpa using Nat.mul_le_mul_right (bad (χ w₀)) hnext_card))
      have hused_card : #used < n :=
        card_image_le.trans_lt ((hpref_card m (by omega)).trans_lt hm_lt)
      have hcand_w₀ : Δ * bad (χ w₀) + n ≤ #(Cand m f w₀) :=
        (hslack (χ w₀)).trans ((antitone_on_le_of_step (hs_anti (χ w₀)) (hpast_le m w₀)
          le_rfl).trans (hf_cand w₀ hw₀_not))
      have hrem_pos : 0 < #(Cand m f w₀ \ (totalBad ∪ used)) := by
        have hcov : Cand m f w₀ ⊆ (Cand m f w₀ \ (totalBad ∪ used)) ∪ (totalBad ∪ used) := by
          rw [sdiff_union_self_eq_union]; exact subset_union_left
        have h1 : #(Cand m f w₀) ≤ #(Cand m f w₀ \ (totalBad ∪ used)) + #(totalBad ∪ used) :=
          (card_le_card hcov).trans (card_union_le _ _)
        have h2 : #(totalBad ∪ used) ≤ Δ * bad (χ w₀) + #used :=
          (card_union_le _ _).trans (Nat.add_le_add_right htotalBad_card _)
        omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hrem_pos
      obtain ⟨hx₀_cand, hx₀_not⟩ := mem_sdiff.mp hx₀
      have hx₀_not_bad : x₀ ∉ totalBad := fun h ↦ hx₀_not (mem_union_left _ h)
      have hx₀_not_used : x₀ ∉ used := fun h ↦ hx₀_not (mem_union_right _ h)
      have hx₀_B : x₀ ∈ B (χ w₀) := (mem_filter.mp hx₀_cand).1
      have hx₀_adj : ∀ u ∈ pref m, H.Adj u w₀ → G.Adj (f u) x₀ := (mem_filter.mp hx₀_cand).2
      let f' : W → V := Function.update f w₀ x₀
      have hf'_upd : ∀ u ∈ pref m, f' u = f u := fun u hu ↦
        Function.update_of_ne (fun heq : u = w₀ ↦ hw₀_not (heq ▸ hu)) x₀ f
      have hf'_w₀ : f' w₀ = x₀ := Function.update_self w₀ x₀ f
      refine ⟨f', ?_, ?_, ?_, ?_⟩
      · intro u hu v hv heq
        rw [hpref_succ, mem_coe, mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · rfl
        · exact (hx₀_not_used (mem_image.mpr ⟨v, hv, by rw [← hf'_upd v hv, ← heq, hf'_w₀]⟩)).elim
        · exact (hx₀_not_used (mem_image.mpr ⟨u, hu, by rw [← hf'_upd u hu, heq, hf'_w₀]⟩)).elim
        · exact hf_inj hu hv (by rwa [← hf'_upd u hu, ← hf'_upd v hv])
      · intro u hu
        rcases (hpref_succ ▸ mem_insert).mp hu with rfl | hu
        · rwa [hf'_w₀]
        · rw [hf'_upd u hu]; exact hf_B u hu
      · intro u hu v hv hadj
        rw [hpref_succ, mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact (H.loopless.irrefl _ hadj).elim
        · rw [hf'_w₀, hf'_upd v hv]; exact (hx₀_adj v hv hadj.symm).symm
        · rw [hf'_upd u hu, hf'_w₀]; exact hx₀_adj u hu hadj
        · rw [hf'_upd u hu, hf'_upd v hv]; exact hf_hom u hu v hv hadj
      · intro w hw_not_succ
        have hw_not_m : w ∉ pref m := fun h ↦ hw_not_succ (hpref_succ ▸ mem_insert_of_mem h)
        by_cases hadj : H.Adj w₀ w
        · have hw_next : w ∈ nextNbrs :=
            mem_filter.mpr ⟨(H.mem_neighborFinset w₀ w).mpr hadj, hw_not_succ⟩
          have hx₀_good : s (χ w) (pastDeg m w + 1) ≤ #{y ∈ Cand m f w | G.Adj x₀ y} := by
            by_contra! hlt
            exact hx₀_not_bad (mem_biUnion.mpr ⟨w, hw_next, mem_filter.mpr ⟨hx₀_B, hlt⟩⟩)
          have hpast_succ : pastDeg (m + 1) w = pastDeg m w + 1 := by
            have hfilt : (pref (m + 1)).filter (fun u ↦ H.Adj u w) =
                insert w₀ ((pref m).filter fun u ↦ H.Adj u w) := by
              ext u; simp only [hpref_succ, mem_filter, mem_insert]
              exact ⟨fun ⟨h, huw⟩ ↦ h.elim Or.inl (fun hu ↦ Or.inr ⟨hu, huw⟩),
                fun h ↦ h.elim (fun h' ↦ ⟨Or.inl h', h' ▸ hadj⟩)
                  (fun ⟨hu, huw⟩ ↦ ⟨Or.inr hu, huw⟩)⟩
            have hnf : w₀ ∉ (pref m).filter fun u ↦ H.Adj u w :=
              fun h ↦ hw₀_not (mem_filter.mp h).1
            dsimp only [pastDeg]; rw [hfilt, card_insert_of_notMem hnf]
          have hcand_succ : Cand (m + 1) f' w = (Cand m f w).filter fun y ↦ G.Adj x₀ y := by
            ext y; simp only [Cand, hpref_succ, mem_filter, mem_insert]
            refine ⟨fun ⟨hyB, hy⟩ ↦ ⟨⟨hyB, fun u hu huw ↦ ?_⟩, ?_⟩,
              fun ⟨⟨hyB, hy⟩, hadjy⟩ ↦ ⟨hyB, fun u hu huw ↦ ?_⟩⟩
            · rw [← hf'_upd u hu]; exact hy u (Or.inr hu) huw
            · rw [← hf'_w₀]; exact hy w₀ (Or.inl rfl) hadj
            · rcases hu with rfl | hu
              · rwa [hf'_w₀]
              · rw [hf'_upd u hu]; exact hy u hu huw
          rw [hpast_succ, hcand_succ]; exact hx₀_good
        · have hpast_succ : pastDeg (m + 1) w = pastDeg m w := by
            dsimp only [pastDeg]; refine congrArg Finset.card ?_; ext u
            simp only [hpref_succ, mem_filter, mem_insert]
            exact ⟨fun ⟨h, huw⟩ ↦ h.elim (fun h' ↦ (hadj (h' ▸ huw)).elim) (⟨·, huw⟩),
              fun ⟨hu, huw⟩ ↦ ⟨Or.inr hu, huw⟩⟩
          have hcand_succ : Cand (m + 1) f' w = Cand m f w := by
            ext y; simp only [Cand, hpref_succ, mem_filter, mem_insert, and_congr_right_iff]
            refine fun _ ↦ ⟨fun h u hu huw ↦ ?_, fun h u hu huw ↦ ?_⟩
            · rw [← hf'_upd u hu]; exact h u (Or.inr hu) huw
            · rcases hu with rfl | hu
              · exact (hadj huw).elim
              · rw [hf'_upd u hu]; exact h u hu huw
          rw [hpast_succ, hcand_succ]; exact hf_cand w hw_not_m
  obtain ⟨f, hf_inj, _, hf_hom, _⟩ := hinv n le_rfl
  have hpref_univ : pref n = Finset.univ := by
    ext w
    simp only [pref, mem_image, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨ord.symm w, (ord.symm w).isLt, ord.apply_symm_apply w⟩
  rw [hpref_univ, coe_univ] at hf_inj
  refine ⟨⟨⟨f, fun {u v} huv ↦ hf_hom u (hpref_univ ▸ mem_univ u) v
    (hpref_univ ▸ mem_univ v) huv⟩, fun u v heq ↦ hf_inj (Set.mem_univ u) (Set.mem_univ v) heq⟩⟩

end GreedyBlowUp

/-! ### 2. Base Case `Δ = 0` -/

section ZeroDegree

/-- Every complete graph on at least `Fintype.card W` vertices is edge-Ramsey in `r ≥ 1` colors
for any `0`-degree graph `H` on `W`. -/
theorem isEdgeRamsey_top_of_maxDegree_eq_zero {r : ℕ} (hr : 1 ≤ r)
    {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (hΔ : H.maxDegree = 0)
    {V : Type v} [Fintype V] (hcard : Fintype.card W ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsEdgeRamsey (fun _ : Fin r ↦ H) := by
  have hH : H = ⊥ := SimpleGraph.maxDegree_eq_zero_iff.mp hΔ
  rw [hH, isEdgeRamsey_iff]
  intro C
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨⟨0, hr⟩, (Copy.bot f).isContained⟩

/-- Exact `Δ = 0` upper bound: for `r ≥ 1` and `H.maxDegree = 0`,
`edgeRamseyNumber (fun _ : Fin r ↦ H) ≤ Fintype.card W`. -/
theorem edgeRamseyNumber_maxDegree_zero_le {r : ℕ} (hr : 1 ≤ r)
    {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (hΔ : H.maxDegree = 0) :
    edgeRamseyNumber (fun _ : Fin r ↦ H) ≤ Fintype.card W :=
  edgeRamseyNumber_le_iff.mpr (isEdgeRamsey_top_of_maxDegree_eq_zero hr H hΔ (by simp))

/-- Exact `Δ = 0` evaluation: for `r ≥ 1` and `H.maxDegree = 0`,
`edgeRamseyNumber (fun _ : Fin r ↦ H) = Fintype.card W`. -/
theorem edgeRamseyNumber_maxDegree_zero_eq {r : ℕ} (hr : 1 ≤ r)
    {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (hΔ : H.maxDegree = 0) :
    edgeRamseyNumber (fun _ : Fin r ↦ H) = Fintype.card W := by
  refine le_antisymm (edgeRamseyNumber_maxDegree_zero_le hr H hΔ) ?_
  rw [edgeRamseyNumber_def]
  refine le_csInf ⟨Fintype.card W, edgeRamseyNumber_le_iff.mp
    (edgeRamseyNumber_maxDegree_zero_le hr H hΔ)⟩ fun N hN ↦ ?_
  let C : TopEdgeLabeling (Fin N) (Fin r) := fun _ ↦ ⟨0, hr⟩
  obtain ⟨_, ⟨g⟩⟩ := isEdgeRamsey_iff.mp hN C
  simpa using Fintype.card_le_of_injective g g.injective

end ZeroDegree

/-! ### 3. Regularity Bridge and Chvátal–Rödl–Szemerédi–Trotter Theorem -/

section CRST

private def topEdgeLabelingToPairColor {V K : Type*} (C : TopEdgeLabeling V K) :
    TauCeti.PairColorSystem K V where
  color p := C.get p.val.1 p.val.2 p.property
  rev := id
  rev_involutive _ := rfl
  color_rev p := C.get_comm p.val.1 p.val.2 p.property.symm

private lemma topEdgeLabelingToPairColor_colorOfPair_eq_some_iff {V K : Type*}
    (C : TopEdgeLabeling V K) (x y : V) (c : K) :
    (topEdgeLabelingToPairColor C).colorOfPair x y = some c ↔ (C.labelGraph c).Adj x y := by
  rw [TauCeti.PairColorSystem.colorOfPair_eq_some_iff, TopEdgeLabeling.labelGraph_adj]
  rfl

private lemma regularity_degree_lemma {V K : Type*} [DecidableEq V] [DecidableEq K]
    (C : TopEdgeLabeling V K) {ε d : ℝ} (hε : 0 < ε) {c : K} {A B U : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hreg : (topEdgeLabelingToPairColor C).IsRegularPair ε A B)
    (hd : d ≤ (TauCeti.pairColorDensity (topEdgeLabelingToPairColor C) c A B : ℝ))
    (hUB : U ⊆ B) (hU : ε * (#B : ℝ) ≤ (#U : ℝ)) :
    (#(A.filter fun x ↦ (#(U.filter fun y ↦ (C.labelGraph c).Adj x y) : ℝ) <
      (d - ε) * (#U : ℝ)) : ℝ) < ε * (#A : ℝ) := by
  classical
  let S := topEdgeLabelingToPairColor C
  let Bad : Finset V := A.filter fun x ↦
    (#(U.filter fun y ↦ (C.labelGraph c).Adj x y) : ℝ) < (d - ε) * (#U : ℝ)
  by_contra! hle
  have hBad_pos : 0 < (#Bad : ℝ) := lt_of_lt_of_le (mul_pos hε (Nat.cast_pos.mpr hA.card_pos)) hle
  have hU_pos : 0 < (#U : ℝ) := lt_of_lt_of_le (mul_pos hε (Nat.cast_pos.mpr hB.card_pos)) hU
  have hBad_A : Bad ⊆ A := filter_subset _ _
  have hdisj : Disjoint Bad U := hAB.mono hBad_A hUB
  have hcount :
      (#((Bad ×ˢ U).filter fun p ↦ S.colorOfPair p.1 p.2 = some c) : ℝ) =
        ∑ x ∈ Bad, (#(U.filter fun y ↦ (C.labelGraph c).Adj x y) : ℝ) := by
    have hcard : #((Bad ×ˢ U).filter fun p ↦ S.colorOfPair p.1 p.2 = some c) =
        ∑ x ∈ Bad, #(U.filter fun y ↦ (C.labelGraph c).Adj x y) := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [card_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      simp [S, topEdgeLabelingToPairColor_colorOfPair_eq_some_iff]
    exact_mod_cast hcard
  have hsum_lt :
      ∑ x ∈ Bad, (#(U.filter fun y ↦ (C.labelGraph c).Adj x y) : ℝ) <
        ∑ _x ∈ Bad, (d - ε) * (#U : ℝ) :=
    sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.cast_pos.mp hBad_pos)) fun x hx ↦
      (mem_filter.mp hx).2
  have hdens_mul :
      (TauCeti.pairColorDensity S c Bad U : ℝ) * ((#Bad : ℝ) * (#U : ℝ)) =
        (#((Bad ×ˢ U).filter fun p ↦ S.colorOfPair p.1 p.2 = some c) : ℝ) := by
    exact_mod_cast TauCeti.pairColorDensity_mul_card_of_disjoint S c hdisj
  have hlt_dens : (TauCeti.pairColorDensity S c Bad U : ℝ) < d - ε := by
    have hprod_pos : 0 < (#Bad : ℝ) * (#U : ℝ) := mul_pos hBad_pos hU_pos
    rw [sum_const, nsmul_eq_mul] at hsum_lt
    nlinarith
  have hreg_BadU :=
    (TauCeti.PairColorSystem.isRegularPair_iff.mp hreg) c Bad hBad_A U hUB hle hU
  have hbound := (abs_le.mp hreg_BadU).1
  linarith

private lemma exists_regular_cluster_subset {V K : Type*} [Fintype V] [DecidableEq V]
    (S : TauCeti.PairColorSystem K V) {ε : ℝ} (hε : 0 < ε)
    {P : Finpartition (univ : Finset V)} {t : ℕ} (ht2 : 2 ≤ t) (htP : t ≤ #P.parts)
    (hirr : (#(S.irregularPairs ε P) : ℝ) ≤ 4 * ε * (#P.parts : ℝ) ^ 2)
    (hεt : 16 * ε * (t : ℝ) ^ 2 ≤ 1) :
    ∃ T ∈ P.parts.powersetCard t, ∀ A ∈ T, ∀ B ∈ T, A ≠ B → S.IsRegularPair ε A B := by
  by_contra! hno
  have hT_pos : ∀ T ∈ P.parts.powersetCard t,
      1 ≤ #{AB ∈ S.irregularPairs ε P | AB.1 ∈ T ∧ AB.2 ∈ T} := by
    intro T hT
    obtain ⟨A, hAT, B, hBT, hne, hnot⟩ := hno T hT
    have hsub := (mem_powersetCard.mp hT).1
    exact Finset.card_pos.mpr ⟨(A, B), mem_filter.mpr
      ⟨S.mem_irregularPairs.mpr ⟨hsub hAT, hsub hBT, hne, hnot⟩, hAT, hBT⟩⟩
  have hcount_pair : ∀ AB ∈ S.irregularPairs ε P,
      #{T ∈ P.parts.powersetCard t | AB.1 ∈ T ∧ AB.2 ∈ T} = (#P.parts - 2).choose (t - 2) := by
    intro AB hAB
    obtain ⟨hA, hB, hAB_ne, _⟩ := S.mem_irregularPairs.mp hAB
    have hcard_base : #((P.parts.erase AB.1).erase AB.2) = #P.parts - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hAB_ne.symm, hB⟩), card_erase_of_mem hA, Nat.sub_sub]
    rw [← hcard_base, ← card_powersetCard (t - 2) ((P.parts.erase AB.1).erase AB.2)]
    refine card_bij (fun T _ ↦ (T.erase AB.1).erase AB.2) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hT_pow, hAT, hBT⟩ := mem_filter.mp hT
      obtain ⟨hT_sub, hT_card⟩ := mem_powersetCard.mp hT_pow
      refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨hxB, hxA⟩ := mem_erase.mp hx
        obtain ⟨hxA', hxT⟩ := mem_erase.mp hxA
        exact mem_erase.mpr ⟨hxB, mem_erase.mpr ⟨hxA', hT_sub hxT⟩⟩
      · rw [card_erase_of_mem (mem_erase.mpr ⟨hAB_ne.symm, hBT⟩), card_erase_of_mem hAT,
          hT_card, Nat.sub_sub]
    · intro T₁ hT₁ T₂ hT₂ heq
      obtain ⟨_, hA₁, hB₁⟩ := mem_filter.mp hT₁
      obtain ⟨_, hA₂, hB₂⟩ := mem_filter.mp hT₂
      have heq1 := congrArg (fun S ↦ insert AB.1 (insert AB.2 S)) heq
      rw [insert_erase (mem_erase.mpr ⟨hAB_ne.symm, hB₁⟩), insert_erase hA₁,
        insert_erase (mem_erase.mpr ⟨hAB_ne.symm, hB₂⟩), insert_erase hA₂] at heq1
      exact heq1
    · intro U hU
      obtain ⟨hU_sub, hU_card⟩ := mem_powersetCard.mp hU
      have hB_notU : AB.2 ∉ U := fun h ↦ (mem_erase.mp (hU_sub h)).1 rfl
      have hA_notU : AB.1 ∉ U := fun h ↦ (mem_erase.mp (mem_erase.mp (hU_sub h)).2).1 rfl
      refine ⟨insert AB.1 (insert AB.2 U), mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
        mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hA
        · rcases mem_insert.mp hx with rfl | hx
          · exact hB
          · exact mem_of_mem_erase (mem_of_mem_erase (hU_sub hx))
      · have hA_not_ins : AB.1 ∉ insert AB.2 U :=
          fun h ↦ (mem_insert.mp h).elim hAB_ne hA_notU
        rw [card_insert_of_notMem hA_not_ins, card_insert_of_notMem hB_notU, hU_card]
        omega
      · ext x; simp only [mem_erase, mem_insert]
        exact ⟨fun ⟨hxB, hxA, h⟩ ↦ h.elim (fun h1 ↦ (hxA h1).elim)
            (fun h ↦ h.elim (fun h2 ↦ (hxB h2).elim) id),
          fun hxU ↦ ⟨fun h ↦ hB_notU (h ▸ hxU), fun h ↦ hA_notU (h ▸ hxU), Or.inr (Or.inr hxU)⟩⟩
  have hdouble :
      #(P.parts.powersetCard t) ≤ #(S.irregularPairs ε P) * (#P.parts - 2).choose (t - 2) := by
    calc #(P.parts.powersetCard t)
        = ∑ _T ∈ P.parts.powersetCard t, 1 := by simp
      _ ≤ ∑ T ∈ P.parts.powersetCard t, #{AB ∈ S.irregularPairs ε P | AB.1 ∈ T ∧ AB.2 ∈ T} :=
          sum_le_sum hT_pos
      _ = ∑ T ∈ P.parts.powersetCard t, ∑ AB ∈ S.irregularPairs ε P,
            if AB.1 ∈ T ∧ AB.2 ∈ T then 1 else 0 :=
          sum_congr rfl fun T _ ↦ by rw [card_filter]
      _ = ∑ AB ∈ S.irregularPairs ε P, ∑ T ∈ P.parts.powersetCard t,
            if AB.1 ∈ T ∧ AB.2 ∈ T then 1 else 0 := sum_comm
      _ = ∑ AB ∈ S.irregularPairs ε P, #{T ∈ P.parts.powersetCard t | AB.1 ∈ T ∧ AB.2 ∈ T} :=
          sum_congr rfl fun AB _ ↦ by rw [card_filter]
      _ = ∑ _AB ∈ S.irregularPairs ε P, (#P.parts - 2).choose (t - 2) :=
          sum_congr rfl hcount_pair
      _ = #(S.irregularPairs ε P) * (#P.parts - 2).choose (t - 2) := by simp
  rw [card_powersetCard] at hdouble
  let k : ℕ := #P.parts
  change k.choose t ≤ #(S.irregularPairs ε P) * (k - 2).choose (t - 2) at hdouble
  have hk2 : 2 ≤ k := ht2.trans htP
  have hchoose_id : t * (t - 1) * k.choose t = k * (k - 1) * (k - 2).choose (t - 2) := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht2
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk2
    rw [hk']
    have h1 := Nat.add_one_mul_choose_eq (1 + k') (1 + t')
    have h2 := Nat.add_one_mul_choose_eq k' t'
    rw [show 1 + k' + 1 = 2 + k' by omega, show 1 + t' + 1 = 2 + t' by omega] at h1
    rw [show k' + 1 = 1 + k' by omega, show t' + 1 = 1 + t' by omega] at h2
    rw [show 2 + t' - 1 = 1 + t' by omega, show 2 + t' - 2 = t' by omega,
      show 2 + k' - 1 = 1 + k' by omega, show 2 + k' - 2 = k' by omega]; nlinarith
  have hdoubleR : (k.choose t : ℝ) ≤ 4 * ε * (k : ℝ) ^ 2 * ((k - 2).choose (t - 2) : ℝ) :=
    (by exact_mod_cast hdouble : (k.choose t : ℝ) ≤
        (#(S.irregularPairs ε P) : ℝ) * ((k - 2).choose (t - 2) : ℝ)).trans
      (mul_le_mul_of_nonneg_right hirr (Nat.cast_nonneg _))
  have hchoose_idR : (t : ℝ) * ((t : ℝ) - 1) * (k.choose t : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k - 2).choose (t - 2) : ℝ) := by
    have ht1 : (1 : ℕ) ≤ t := by omega
    have hk1 : (1 : ℕ) ≤ k := by omega
    exact_mod_cast hchoose_id
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkt_pos : (0 : ℝ) < k.choose t := by exact_mod_cast Nat.choose_pos htP
  have hmul : (k : ℝ) * ((k : ℝ) - 1) * (k.choose t : ℝ) ≤
      4 * ε * (k : ℝ) ^ 2 * ((t : ℝ) * ((t : ℝ) - 1) * (k.choose t : ℝ)) := by
    calc (k : ℝ) * ((k : ℝ) - 1) * (k.choose t : ℝ)
        ≤ (k : ℝ) * ((k : ℝ) - 1) * (4 * ε * (k : ℝ) ^ 2 * ((k - 2).choose (t - 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdoubleR (by nlinarith)
      _ = 4 * ε * (k : ℝ) ^ 2 *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k - 2).choose (t - 2) : ℝ)) := by ring
      _ = 4 * ε * (k : ℝ) ^ 2 * ((t : ℝ) * ((t : ℝ) - 1) * (k.choose t : ℝ)) := by
          rw [hchoose_idR]
  have hupper : 4 * ε * (k : ℝ) ^ 2 * ((t : ℝ) * ((t : ℝ) - 1) * (k.choose t : ℝ)) ≤
      (1 / 2 : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) * (k.choose t : ℝ)) := by
    have hk_sq : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    have ht_sq : (t : ℝ) * ((t : ℝ) - 1) ≤ (t : ℝ) ^ 2 := by nlinarith
    have hcoeff : 4 * ε * (k : ℝ) ^ 2 * ((t : ℝ) * ((t : ℝ) - 1)) ≤
        (1 / 2 : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
      have h1 : 4 * ε * (k : ℝ) ^ 2 * ((t : ℝ) * ((t : ℝ) - 1)) ≤
          4 * ε * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_left ht_sq (by positivity)
      have h2 : 4 * ε * (k : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤
          (8 * ε * (t : ℝ) ^ 2) * ((k : ℝ) * ((k : ℝ) - 1)) := by
        linarith [mul_le_mul_of_nonneg_left hk_sq (by positivity : 0 ≤ 4 * ε * (t : ℝ) ^ 2)]
      have h3 : (8 * ε * (t : ℝ) ^ 2) * ((k : ℝ) * ((k : ℝ) - 1)) ≤
          (1 / 2 : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
      exact h1.trans (h2.trans h3)
    linarith [mul_le_mul_of_nonneg_right hcoeff hkt_pos.le]
  have hk_prod_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) * (k.choose t : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity
  linarith

private lemma extract_regular_dense_clusters {V : Type v} [Fintype V] [DecidableEq V]
    {r Δ t : ℕ} (hr : 1 ≤ r) (ht2 : 2 ≤ t)
    (ht_ram : edgeRamseyNumber (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin (Δ + 1)))) ≤ t)
    {ε : ℝ} (hε : 0 < ε) (hεt : 16 * ε * (t : ℝ) ^ 2 ≤ 1)
    {P : Finpartition (univ : Finset V)} (hP_eq : P.IsEquipartition) (htP : t ≤ #P.parts)
    (htV : t ≤ Fintype.card V)
    (C : TopEdgeLabeling V (Fin r))
    (hsum_irr : ∑ AB ∈ (topEdgeLabelingToPairColor C).irregularPairs ε P,
      (#AB.1 * #AB.2 : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    ∃ (c : Fin r) (B_cl : Fin (Δ + 1) → Finset V),
      (∀ a, B_cl a ∈ P.parts) ∧
      (∀ {a b : Fin (Δ + 1)}, a ≠ b →
        Disjoint (B_cl a) (B_cl b) ∧
        (topEdgeLabelingToPairColor C).IsRegularPair ε (B_cl a) (B_cl b) ∧
        1 / (r : ℝ) ≤
          (TauCeti.pairColorDensity (topEdgeLabelingToPairColor C) c (B_cl a) (B_cl b) : ℝ)) := by
  let S := topEdgeLabelingToPairColor C
  have hP_pos : 0 < #P.parts := by omega
  have hpart_V : ∀ A ∈ P.parts, Fintype.card V ≤ 2 * #P.parts * #A := by
    intro A hA
    have hA_pos : 1 ≤ #A := (P.nonempty_of_mem_parts hA).card_pos
    have hdiv : Fintype.card V / #P.parts ≤ #A := by
      simpa using hP_eq.average_le_card_part hA
    have hmod := Nat.mod_lt (Fintype.card V) hP_pos
    have hdm := Nat.div_add_mod (Fintype.card V) #P.parts
    calc Fintype.card V = #P.parts * (Fintype.card V / #P.parts) + Fintype.card V % #P.parts :=
          hdm.symm
      _ ≤ #P.parts * #A + #P.parts := by nlinarith
      _ ≤ #P.parts * #A + #P.parts * #A := by nlinarith
      _ = 2 * #P.parts * #A := by ring
  have hirr_card : (#(S.irregularPairs ε P) : ℝ) ≤ 4 * ε * (#P.parts : ℝ) ^ 2 := by
    have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ AB ∈ S.irregularPairs ε P,
        (Fintype.card V : ℝ) ^ 2 ≤ 4 * (#P.parts : ℝ) ^ 2 * ((#AB.1 : ℝ) * (#AB.2 : ℝ)) := by
      intro AB hAB
      obtain ⟨h1, h2, _, _⟩ := S.mem_irregularPairs.mp hAB
      have hV1 : (Fintype.card V : ℝ) ≤ 2 * (#P.parts : ℝ) * (#AB.1 : ℝ) :=
        by exact_mod_cast hpart_V AB.1 h1
      have hV2 : (Fintype.card V : ℝ) ≤ 2 * (#P.parts : ℝ) * (#AB.2 : ℝ) :=
        by exact_mod_cast hpart_V AB.2 h2
      nlinarith [mul_le_mul hV1 hV2 (Nat.cast_nonneg _) (by positivity)]
    have hsum_lb : (#(S.irregularPairs ε P) : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
        4 * (#P.parts : ℝ) ^ 2 * ∑ AB ∈ S.irregularPairs ε P, ((#AB.1 : ℝ) * (#AB.2 : ℝ)) := by
      calc (#(S.irregularPairs ε P) : ℝ) * (Fintype.card V : ℝ) ^ 2
          = ∑ _AB ∈ S.irregularPairs ε P, (Fintype.card V : ℝ) ^ 2 := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ AB ∈ S.irregularPairs ε P,
              4 * (#P.parts : ℝ) ^ 2 * ((#AB.1 : ℝ) * (#AB.2 : ℝ)) := sum_le_sum hterm
        _ = 4 * (#P.parts : ℝ) ^ 2 *
              ∑ AB ∈ S.irregularPairs ε P, ((#AB.1 : ℝ) * (#AB.2 : ℝ)) := by rw [← mul_sum]
    have hmul_le : (#(S.irregularPairs ε P) : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
        (4 * ε * (#P.parts : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ 2 :=
      hsum_lb.trans (mul_le_mul_of_nonneg_left hsum_irr (by positivity) |>.trans_eq (by ring))
    exact le_of_mul_le_mul_right hmul_le (sq_pos_of_pos hV_pos)
  obtain ⟨T, hT_pow, hT_reg⟩ := exists_regular_cluster_subset S hε ht2 htP hirr_card hεt
  obtain ⟨hT_sub, hT_card⟩ := mem_powersetCard.mp hT_pow
  let eT : T ≃ Fin t := T.equivFinOfCardEq hT_card
  let A_part : Fin t → Finset V := fun i ↦ (eT.symm i).val
  have hA_mem : ∀ i, A_part i ∈ P.parts := fun i ↦ hT_sub (eT.symm i).property
  have hA_inj : Function.Injective A_part := fun _ _ hij ↦ eT.symm.injective (Subtype.ext hij)
  have hex_color : ∀ i j : Fin t, i ≠ j →
      ∃ c : Fin r, (1 : ℚ) / (r : ℚ) ≤ TauCeti.pairColorDensity S c (A_part i) (A_part j) := by
    intro i j hij
    have hdisj := P.disjoint (hA_mem i) (hA_mem j) (hA_inj.ne hij)
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (hA_mem i)
    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts (hA_mem j)
    have hsupp : ((A_part i ×ˢ A_part j).filter fun p ↦ p.1 ≠ p.2).Nonempty :=
      ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hdisj.forall_ne_finset hx hy⟩⟩
    have hsum1 := TauCeti.sum_pairColorDensity S (A_part i) (A_part j) hsupp
    by_contra! hlt
    have hsum_lt : ∑ c : Fin r, TauCeti.pairColorDensity S c (A_part i) (A_part j) <
        ∑ _c : Fin r, (1 : ℚ) / (r : ℚ) := by
      have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      exact sum_lt_sum_of_nonempty univ_nonempty fun c _ ↦ hlt c
    have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_self hrQ] at hsum_lt
    linarith
  let chooseOrd : ∀ i j : Fin t, i < j → Fin r := fun i j hij ↦ (hex_color i j hij.ne).choose
  let chooseOrd_spec : ∀ i j : Fin t, (hij : i < j) →
      (1 : ℚ) / (r : ℚ) ≤ TauCeti.pairColorDensity S (chooseOrd i j hij) (A_part i) (A_part j) :=
    fun i j hij ↦ (hex_color i j hij.ne).choose_spec
  let colFun : ∀ i j : Fin t, (⊤ : SimpleGraph (Fin t)).Adj i j → Fin r := fun i j hij ↦
    if h : i < j then chooseOrd i j h else chooseOrd j i (lt_of_le_of_ne (not_lt.mp h) hij.symm)
  have hcolFun_symm : ∀ (i j : Fin t) (hij : (⊤ : SimpleGraph (Fin t)).Adj i j),
      colFun j i hij.symm = colFun i j hij := fun i j hij ↦ by
    by_cases h : i < j
    · simp [colFun, h, lt_asymm h]
    · simp [colFun, h, lt_of_le_of_ne (not_lt.mp h) hij.symm]
  let C_T : TopEdgeLabeling (Fin t) (Fin r) := EdgeLabeling.mk colFun hcolFun_symm
  have hCT_dense : ∀ i j : Fin t, (hij : i ≠ j) →
      1 / (r : ℝ) ≤
        (TauCeti.pairColorDensity S (C_T.get i j hij) (A_part i) (A_part j) : ℝ) := by
    intro i j hij
    rw [EdgeLabeling.get_mk]
    by_cases h : i < j
    · simp only [colFun, h, ↓reduceDIte]
      simpa using (Rat.cast_le (K := ℝ)).mpr (chooseOrd_spec i j h)
    · have hjlt : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
      simp only [colFun, h, ↓reduceDIte]
      have hswap : TauCeti.pairColorDensity S (chooseOrd j i hjlt) (A_part i) (A_part j) =
          TauCeti.pairColorDensity S (chooseOrd j i hjlt) (A_part j) (A_part i) := by
        simpa [S, topEdgeLabelingToPairColor] using
          TauCeti.pairColorDensity_swap S (chooseOrd j i hjlt) (A_part j) (A_part i)
      rw [hswap]; simpa using (Rat.cast_le (K := ℝ)).mpr (chooseOrd_spec j i hjlt)
  have hramseyT : (⊤ : SimpleGraph (Fin t)).IsEdgeRamsey
      (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin (Δ + 1)))) := edgeRamseyNumber_le_iff.mp ht_ram
  obtain ⟨c, ⟨φ⟩⟩ := isEdgeRamsey_iff.mp hramseyT C_T
  refine ⟨c, fun a ↦ A_part (φ a), fun a ↦ hA_mem (φ a), fun {a b} hab ↦ ?_⟩
  obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (φ a) (φ b)).mp (φ.toHom.map_adj hab)
  have hdens := hCT_dense (φ a) (φ b) hne
  rw [hget] at hdens
  exact ⟨P.disjoint (hA_mem (φ a)) (hA_mem (φ b)) (hA_inj.ne hne),
    hT_reg _ (eT.symm (φ a)).property _ (eT.symm (φ b)).property (hA_inj.ne hne), hdens⟩

private lemma embed_into_regular_clusters {V : Type v} {W : Type u} [Fintype W]
    {r Δ : ℕ} (hr : 1 ≤ r) (hΔ : 1 ≤ Δ)
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : H.maxDegree ≤ Δ)
    (hW_pos : 1 ≤ Fintype.card W) (C : TopEdgeLabeling V (Fin r)) (c : Fin r) {ε : ℝ}
    (hε : 0 < ε) (hε_r : ε ≤ 1 / (2 * (r : ℝ)))
    (hε_deg : ((Δ : ℝ) + 1) * ε ≤ (1 / (r : ℝ) - ε) ^ Δ / 2)
    (B_cl : Fin (Δ + 1) → Finset V) (hB_ne : ∀ a, (B_cl a).Nonempty)
    (hB_size : ∀ a, 2 * (Nat.ceil (1 / ε) + 1) * Fintype.card W ≤ #(B_cl a))
    (hB_pair : ∀ {a b : Fin (Δ + 1)}, a ≠ b →
      Disjoint (B_cl a) (B_cl b) ∧
      (topEdgeLabelingToPairColor C).IsRegularPair ε (B_cl a) (B_cl b) ∧
      1 / (r : ℝ) ≤
        (TauCeti.pairColorDensity (topEdgeLabelingToPairColor C) c (B_cl a) (B_cl b) : ℝ)) :
    H ⊑ C.labelGraph c := by
  classical
  let d : ℝ := 1 / (r : ℝ)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd_sub_lb : 1 / (2 * (r : ℝ)) ≤ d - ε := by
    have heq : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ)) := by field_simp; ring
    dsimp [d]; linarith
  have hd_sub_pos : 0 < d - ε := lt_of_lt_of_le (by positivity) hd_sub_lb
  have hd_sub_le_one : d - ε ≤ 1 := by
    have : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hr_ge
    dsimp [d]; linarith
  obtain ⟨χ⟩ := (H.isSubgraphDegenerate_maxDegree.mono hdeg).colorable_of_finite
  let s : Fin (Δ + 1) → ℕ → ℕ := fun a i ↦ Nat.ceil ((d - ε) ^ i * (#(B_cl a) : ℝ))
  let bad : Fin (Δ + 1) → ℕ := fun a ↦ Nat.ceil (ε * (#(B_cl a) : ℝ)) - 1
  have hs0 : ∀ a, s a 0 ≤ #(B_cl a) := fun a ↦ by simp [s]
  have hs_anti : ∀ a, ∀ i < Δ, s a (i + 1) ≤ s a i := by
    intro a i _; refine Nat.ceil_mono ?_; rw [pow_succ']
    have h1 := mul_le_mul_of_nonneg_right hd_sub_le_one (pow_nonneg hd_sub_pos.le i)
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg #(B_cl a))]
  have hstep : ∀ {a b : Fin (Δ + 1)}, a ≠ b → ∀ i < Δ, ∀ U ⊆ B_cl b, s b i ≤ #U →
      #{x ∈ B_cl a | #{y ∈ U | (C.labelGraph c).Adj x y} < s b (i + 1)} ≤ bad a := by
    intro a b hab i hiΔ U hUB hU_s
    obtain ⟨hdisj, hreg, hdens⟩ := hB_pair hab
    have hU_ge_pow : (d - ε) ^ i * (#(B_cl b) : ℝ) ≤ (#U : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hU_s)
    have hpow_ge : ε ≤ (d - ε) ^ i := by
      have h1 := pow_le_pow_of_le_one hd_sub_pos.le hd_sub_le_one hiΔ.le
      have h2 : ε ≤ (d - ε) ^ Δ := by
        have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
        have hpow0 : 0 ≤ (d - ε) ^ Δ := pow_nonneg hd_sub_pos.le Δ
        nlinarith
      exact h2.trans h1
    have hreg_deg := regularity_degree_lemma C hε (hB_ne a) (hB_ne b) hdisj hreg hdens hUB
      ((mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg #(B_cl b))).trans hU_ge_pow)
    have hsub :
        (B_cl a).filter (fun x ↦ #{y ∈ U | (C.labelGraph c).Adj x y} < s b (i + 1)) ⊆
          (B_cl a).filter (fun x ↦ (#(U.filter fun y ↦ (C.labelGraph c).Adj x y) : ℝ) <
            (d - ε) * (#U : ℝ)) := by
      intro x hx; obtain ⟨hxA, hlt⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxA, lt_of_lt_of_le (Nat.lt_ceil.mp hlt) ?_⟩
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left hU_ge_pow hd_sub_pos.le
    exact Nat.le_pred_of_lt (Nat.lt_ceil.mpr
      (lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hsub)) hreg_deg))
  have hslack : ∀ a, Δ * bad a + Fintype.card W ≤ s a Δ := by
    intro a
    have hB_pos : 0 < #(B_cl a) := (hB_ne a).card_pos
    have hW_lt_eps : (Fintype.card W : ℝ) < ε * (#(B_cl a) : ℝ) := by
      have h1 : 2 * ((Nat.ceil (1 / ε) : ℝ) + 1) * (Fintype.card W : ℝ) ≤ (#(B_cl a) : ℝ) :=
        by exact_mod_cast hB_size a
      have h2 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hW_posR : (0 : ℝ) < Fintype.card W := by exact_mod_cast hW_pos
      have h3 : 2 * (1 / ε + 1) * (Fintype.card W : ℝ) ≤ (#(B_cl a) : ℝ) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hε.le
      have heq : ε * (2 * (1 / ε + 1) * (Fintype.card W : ℝ)) =
          2 * (1 + ε) * (Fintype.card W : ℝ) := by field_simp
      nlinarith
    have hbad_lt : (bad a : ℝ) < ε * (#(B_cl a) : ℝ) := by
      have hc : 1 ≤ Nat.ceil (ε * (#(B_cl a) : ℝ)) :=
        Nat.ceil_pos.mpr (mul_pos hε (Nat.cast_pos.mpr hB_pos))
      have h1 := Nat.ceil_lt_add_one (mul_nonneg hε.le (Nat.cast_nonneg #(B_cl a)))
      have h2 : (bad a : ℝ) = (Nat.ceil (ε * (#(B_cl a) : ℝ)) : ℝ) - 1 := by
        simp only [bad]; rw [Nat.cast_sub hc, Nat.cast_one]
      linarith
    have htotal_lt : ((Δ * bad a + Fintype.card W : ℕ) : ℝ) <
        ((Δ : ℝ) + 1) * ε * (#(B_cl a) : ℝ) := by
      have hΔ_posR : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      push_cast; nlinarith
    have hpow_ge : ((Δ : ℝ) + 1) * ε * (#(B_cl a) : ℝ) ≤ (d - ε) ^ Δ * (#(B_cl a) : ℝ) := by
      have hpow0 : 0 < (d - ε) ^ Δ := pow_pos hd_sub_pos Δ
      exact mul_le_mul_of_nonneg_right (by dsimp [d] at hε_deg ⊢; linarith) (Nat.cast_nonneg _)
    exact le_of_lt (Nat.lt_ceil.mpr (htotal_lt.trans_le hpow_ge))
  exact isContained_of_colorable_clusters (C.labelGraph c) H hdeg χ B_cl s bad
    hs0 hs_anti hstep hslack

private noncomputable def crstT (r Δ : ℕ) : ℕ :=
  max 2 (edgeRamseyNumber (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin (Δ + 1)))))

private noncomputable def crstEps (r Δ : ℕ) : ℝ :=
  min (1 / (16 * (crstT r Δ : ℝ) ^ 2)) ((1 / (2 * (r : ℝ))) ^ Δ / (2 * (Δ : ℝ) + 2))

private noncomputable def crstBound (r Δ : ℕ) : ℕ :=
  TauCeti.equitablePairColorRegularityBound (crstEps r Δ) (crstT r Δ)

private noncomputable def crstConst (r Δ : ℕ) : ℕ :=
  if Δ = 0 then 1 else 2 * crstBound r Δ * (Nat.ceil (1 / crstEps r Δ) + 1) + crstBound r Δ + 1

private lemma crstConst_pos (r Δ : ℕ) : 0 < crstConst r Δ := by
  dsimp [crstConst]; split_ifs <;> omega

private lemma crstConst_zero (r : ℕ) : crstConst r 0 = 1 :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma crstConst_of_ne_zero {r Δ : ℕ} (h : Δ ≠ 0) :
    crstConst r Δ = 2 * crstBound r Δ * (Nat.ceil (1 / crstEps r Δ) + 1) + crstBound r Δ + 1 :=
  ite_eq_right_iff.mpr fun h' ↦ (h h').elim

private lemma crstEps_pos {r Δ : ℕ} (hr : 1 ≤ r) : 0 < crstEps r Δ := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have ht_pos : (0 : ℝ) < crstT r Δ :=
    by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (le_max_left _ _))
  dsimp [crstEps]
  exact lt_min (by positivity) (div_pos (pow_pos (by positivity) _) (by positivity))

private lemma crstT_le_crstBound {r Δ : ℕ} (hr : 1 ≤ r) : crstT r Δ ≤ crstBound r Δ := by
  have hε := crstEps_pos (Δ := Δ) hr
  dsimp [crstBound]; rw [TauCeti.equitablePairColorRegularityBound_def]
  have h2 : ∀ n k, k ≤ (fun m ↦ ⌈8 / crstEps r Δ ^ 5⌉₊ * (m * 4 ^ m ^ 2))^[n] k := fun n k ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact ih.trans (TauCeti.le_ceil_mul_mul_four_pow_sq hε _)
  exact (le_max_left _ _).trans (h2 _ _)

private lemma crst_pos_card_ge {r Δ : ℕ} (hr : 1 ≤ r) (hΔ : 1 ≤ Δ)
    {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : H.maxDegree ≤ Δ)
    {V : Type v} [Fintype V] (hcard : crstConst r Δ * Fintype.card W ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsEdgeRamsey (fun _ : Fin r ↦ H) := by
  classical
  by_cases hW0 : Fintype.card W = 0
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    rw [isEdgeRamsey_iff]; intro C; exact ⟨⟨0, hr⟩, IsContained.of_isEmpty⟩
  have hW_pos : 1 ≤ Fintype.card W := Nat.one_le_iff_ne_zero.mpr hW0
  rw [crstConst_of_ne_zero (by omega)] at hcard
  let t : ℕ := crstT r Δ; let ε : ℝ := crstEps r Δ; let B : ℕ := crstBound r Δ
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_ram : edgeRamseyNumber (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin (Δ + 1)))) ≤ t :=
    le_max_right _ _
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hε_pos : 0 < ε := crstEps_pos hr
  have hε_t : 16 * ε * (t : ℝ) ^ 2 ≤ 1 := by
    have hle : ε ≤ 1 / (16 * (t : ℝ) ^ 2) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 16 * (t : ℝ) ^ 2)
    have heq : 1 / (16 * (t : ℝ) ^ 2) * (16 * (t : ℝ) ^ 2) = 1 := by field_simp
    linarith
  have hε_deg_raw : ε ≤ (1 / (2 * (r : ℝ))) ^ Δ / (2 * (Δ : ℝ) + 2) := min_le_right _ _
  have hε_r : ε ≤ 1 / (2 * (r : ℝ)) := by
    have h12 : (1 : ℝ) / (2 * (r : ℝ)) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < 2 * (r : ℝ))).mpr (by linarith)
    have hpow : (1 / (2 * (r : ℝ))) ^ Δ ≤ 1 / (2 * (r : ℝ)) := by
      simpa using pow_le_pow_of_le_one (by positivity) h12 hΔ
    have hden : (1 : ℝ) ≤ 2 * (Δ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
    exact hε_deg_raw.trans ((div_le_self (by positivity) hden).trans hpow)
  have hε_deg : ((Δ : ℝ) + 1) * ε ≤ (1 / (r : ℝ) - ε) ^ Δ / 2 := by
    have h2 : (2 * (Δ : ℝ) + 2) * ε ≤ (1 / (2 * (r : ℝ))) ^ Δ := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at hε_deg_raw
    have hd_lb : 1 / (2 * (r : ℝ)) ≤ 1 / (r : ℝ) - ε := by
      have heq : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ)) := by field_simp; ring
      linarith
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 * (r : ℝ))) hd_lb Δ]
  have ht_le_B : t ≤ B := crstT_le_crstBound hr
  have hB_pos : 0 < B := lt_of_lt_of_le (by omega) ht_le_B
  have htV : t ≤ Fintype.card V := ht_le_B.trans ((by omega :
    B ≤ 2 * B * (Nat.ceil (1 / ε) + 1) + B + 1).trans
      ((Nat.le_mul_of_pos_right _ hW_pos).trans hcard))
  rw [isEdgeRamsey_iff]; intro C
  obtain ⟨P, hP_eq, htP, hPB, hsum_irr⟩ :=
    (topEdgeLabelingToPairColor C).exists_equipartition_sum_irregularPairs_le hε_pos htV
  have hP_pos : 0 < #P.parts := by omega
  have hpart_min : ∀ A ∈ P.parts, 2 * (Nat.ceil (1 / ε) + 1) * Fintype.card W ≤ #A := by
    intro A hA
    have h1 : B * (2 * (Nat.ceil (1 / ε) + 1) * Fintype.card W) ≤ Fintype.card V :=
      (by nlinarith : B * (2 * (Nat.ceil (1 / ε) + 1) * Fintype.card W) ≤
        (2 * B * (Nat.ceil (1 / ε) + 1) + B + 1) * Fintype.card W).trans hcard
    have h2 : 2 * (Nat.ceil (1 / ε) + 1) * Fintype.card W ≤ Fintype.card V / B := by
      rw [← Nat.mul_div_right (2 * (Nat.ceil (1 / ε) + 1) * Fintype.card W) hB_pos]
      exact Nat.div_le_div_right h1
    exact h2.trans ((Nat.div_le_div_left hPB hP_pos).trans
      (by simpa using hP_eq.average_le_card_part hA))
  obtain ⟨c, B_cl, hBcl_mem, hBcl_pair⟩ :=
    extract_regular_dense_clusters hr ht2 ht_ram hε_pos hε_t hP_eq htP htV C hsum_irr
  exact ⟨c, embed_into_regular_clusters hr hΔ H hdeg hW_pos C c hε_pos hε_r hε_deg B_cl
    (fun a ↦ P.nonempty_of_mem_parts (hBcl_mem a))
    (fun a ↦ hpart_min (B_cl a) (hBcl_mem a)) hBcl_pair⟩

/-- **Chvátal–Rödl–Szemerédi–Trotter Theorem (1983)**, arrow form: for every number of colors
`r ≥ 1` and maximum degree bound `Δ`, there exists a constant `C > 0` depending only on `r` and
`Δ` such that every finite graph `H` on `W` with `H.maxDegree ≤ Δ` satisfies
`(⊤ : SimpleGraph V).IsEdgeRamsey (fun _ : Fin r ↦ H)` whenever
`C * Fintype.card W ≤ Fintype.card V`. -/
theorem exists_linear_isEdgeRamsey_maxDegree (r Δ : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.maxDegree ≤ Δ → ∀ {V : Type v} [Fintype V], C * Fintype.card W ≤ Fintype.card V →
        (⊤ : SimpleGraph V).IsEdgeRamsey (fun _ : Fin r ↦ H) := by
  refine ⟨crstConst r Δ, crstConst_pos r Δ, fun {W} _ H _ hdeg {V} _ hcard ↦ ?_⟩
  by_cases hΔ0 : Δ = 0
  · subst hΔ0; rw [crstConst_zero, one_mul] at hcard
    exact isEdgeRamsey_top_of_maxDegree_eq_zero hr H (Nat.eq_zero_of_le_zero hdeg) hcard
  · exact crst_pos_card_ge hr (Nat.one_le_iff_ne_zero.mpr hΔ0) H hdeg hcard

/-- **Chvátal–Rödl–Szemerédi–Trotter Theorem (1983)**, Ramsey-number form: for every `r ≥ 1` and
`Δ : ℕ`, there exists `C > 0` depending only on `r` and `Δ` such that every finite graph `H` on
`W` with `H.maxDegree ≤ Δ` satisfies
`edgeRamseyNumber (fun _ : Fin r ↦ H) ≤ C * Fintype.card W`. -/
theorem exists_linear_edgeRamseyNumber_maxDegree (r Δ : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.maxDegree ≤ Δ → edgeRamseyNumber (fun _ : Fin r ↦ H) ≤ C * Fintype.card W := by
  obtain ⟨C, hC_pos, hCRST⟩ := exists_linear_isEdgeRamsey_maxDegree.{u, 0} r Δ hr
  exact ⟨C, hC_pos, fun {W} _ H _ hdeg ↦
    edgeRamseyNumber_le_iff.mpr (hCRST H hdeg (V := Fin (C * Fintype.card W)) (by simp))⟩

/-- Two-color arrow form of the Chvátal–Rödl–Szemerédi–Trotter theorem: for every `Δ : ℕ`, there
exists `C > 0` such that `(⊤ : SimpleGraph V).IsEdgeRamsey₂ H H` whenever `H.maxDegree ≤ Δ` and
`C * Fintype.card W ≤ Fintype.card V`. -/
theorem exists_linear_isEdgeRamsey₂_maxDegree (Δ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.maxDegree ≤ Δ → ∀ {V : Type v} [Fintype V], C * Fintype.card W ≤ Fintype.card V →
        (⊤ : SimpleGraph V).IsEdgeRamsey₂ H H := by
  obtain ⟨C, hC_pos, hCRST⟩ := exists_linear_isEdgeRamsey_maxDegree.{u, v} 2 Δ (by omega)
  refine ⟨C, hC_pos, fun {W} _ H _ hdeg {V} _ hcard ↦ ?_⟩
  rw [isEdgeRamsey₂_iff]; intro C₂
  obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp (hCRST H hdeg hcard) C₂
  fin_cases i; exacts [Or.inl hi, Or.inr hi]

/-- Two-color Ramsey-number form of the Chvátal–Rödl–Szemerédi–Trotter theorem: for every `Δ : ℕ`,
there exists `C > 0` such that `edgeRamseyNumber₂ H H ≤ C * Fintype.card W` whenever
`H.maxDegree ≤ Δ`. -/
theorem exists_linear_edgeRamseyNumber₂_maxDegree (Δ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.maxDegree ≤ Δ → edgeRamseyNumber₂ H H ≤ C * Fintype.card W := by
  obtain ⟨C, hC_pos, hCRST⟩ := exists_linear_isEdgeRamsey₂_maxDegree.{u, 0} Δ
  exact ⟨C, hC_pos, fun {W} _ H _ hdeg ↦
    edgeRamseyNumber₂_le_iff.mpr (hCRST H hdeg (V := Fin (C * Fintype.card W)) (by simp))⟩

end CRST

/-! ### 4. Exact Evaluation for `pathGraph 3` -/

section PathGraphThree

/-- For `pathGraph 3` (`Δ = 2`, `r = 2`), the graph is non-edgeless with maximum degree `2` and
satisfies `edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) = 3`, while `pathGraph 3` itself does not
satisfy `IsEdgeRamsey₂ (pathGraph 3) (pathGraph 3)`. -/
theorem edgeRamseyNumber₂_pathGraph_three_eq :
    pathGraph 3 ≠ ⊥ ∧
    (pathGraph 3).maxDegree = 2 ∧
    edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) = 3 ∧
    ¬ (pathGraph 3).IsEdgeRamsey₂ (pathGraph 3) (pathGraph 3) := by
  have hne : pathGraph 3 ≠ ⊥ := fun h ↦ by
    have hadj : (pathGraph 3).Adj 0 1 := by decide
    rwa [h] at hadj
  have hdeg : (pathGraph 3).maxDegree = 2 := by decide
  have heq : edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) = 3 := by
    refine le_antisymm
      (edgeRamseyNumber₂_le_iff.mpr isEdgeRamsey₂_top_fin_three_pathGraph_three) ?_
    rw [edgeRamseyNumber₂_def]
    refine le_csInf ⟨3, isEdgeRamsey₂_top_fin_three_pathGraph_three⟩ fun N hN ↦ ?_
    by_contra! hlt
    let C : TopEdgeLabeling (Fin N) (Fin 2) := fun _ ↦ 0
    rcases isEdgeRamsey₂_iff.mp hN C with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩ <;>
      · have := Fintype.card_le_of_injective g g.injective; simp at this; omega
  exact ⟨hne, hdeg, heq, not_isEdgeRamsey₂_pathGraph_three⟩

end PathGraphThree

end SimpleGraph
