module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure

import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Data.Nat.Log
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Edge Metric and Mixed Metric Dimension Classifications

This module establishes foundational bounds, exact values on standard families, and extremal graph
characterizations for `SimpleGraph.edgeMetricDim` and `SimpleGraph.mixedMetricDim` (complementing
the `SimpleGraph.metricDim` classifications in
`PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension` and
`PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal`):

1. **Maximum-degree lower bound for edge metric dimension**:
   `SimpleGraph.Connected.clog_maxDegree_le_edgeMetricDim`: for any finite connected graph `G`,
   `Nat.clog 2 G.maxDegree ≤ G.edgeMetricDim`.
2. **Exact edge metric dimensions of standard families**:
   - Path graphs (`3 ≤ n`): `(pathGraph n).edgeMetricDim = 1`, and
     `G.edgeMetricDim = 1 ↔ 3 ≤ Fintype.card V ∧ Nonempty (G ≃g pathGraph (Fintype.card V))`
     for finite connected `G`.
   - Cycle graphs (`3 ≤ n`): `(cycleGraph n).edgeMetricDim = 2`.
   - Complete graphs (`3 ≤ Fintype.card V`):
     `(⊤ : SimpleGraph V).edgeMetricDim = Fintype.card V - 1`.
3. **Mixed metric dimension classifications**:
   - Path graphs (`2 ≤ n`): `(pathGraph n).mixedMetricDim = 2` and
     `G.mixedMetricDim = 2 ↔ 2 ≤ Fintype.card V ∧ Nonempty (G ≃g pathGraph (Fintype.card V))`
     for finite connected `G`.
   - Complete bipartite graphs (`2 ≤ Fintype.card α`, `2 ≤ Fintype.card β`):
     `(completeBipartiteGraph α β).mixedMetricDim =
       if Fintype.card α = 2 ∨ Fintype.card β = 2 then Fintype.card α + Fintype.card β - 1
       else Fintype.card α + Fintype.card β - 2`.

For maximal-neighbor graphs and the classification `G.mixedMetricDim = Fintype.card V`, see
`PaperLib.Combinatorics.SimpleGraph.DoublyMetric.MaximalNeighbor`.

## Main declarations

* `SimpleGraph.Connected.clog_maxDegree_le_edgeMetricDim`.
* `SimpleGraph.edgeMetricDim_pathGraph`, `SimpleGraph.Connected.edgeMetricDim_eq_one_iff`,
  `SimpleGraph.edgeMetricDim_cycleGraph`, `SimpleGraph.edgeMetricDim_top`,
  `SimpleGraph.edgeMetricDim_top_fin`.
* `SimpleGraph.mixedMetricDim_pathGraph`, `SimpleGraph.Connected.mixedMetricDim_eq_two_iff`.
* `SimpleGraph.mixedMetricDim_completeBipartiteGraph`,
  `SimpleGraph.mixedMetricDim_completeBipartiteGraph_fin`.

## References

* Jozef Kratica, Vera Kovačević-Vujčić, Mirjana Čangalović, *A new lower bound for doubly metric
  dimension and related extremal differences*, arXiv:2310.06071 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Maximum-Degree Lower Bound for Edge Metric Dimension -/

section MaxDegreeBound

variable {V : Type*}

/-- For any finite connected simple graph `G`, `Nat.clog 2 G.maxDegree ≤ G.edgeMetricDim`. -/
theorem Connected.clog_maxDegree_le_edgeMetricDim {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) :
    Nat.clog 2 G.maxDegree ≤ G.edgeMetricDim := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  rw [← hcard, Nat.clog_le_iff_le_pow (by decide), hv, ← G.card_neighborFinset_eq_degree]
  let f : G.neighborFinset v → (S → Bool) := fun u w ↦ decide (G.dist w.val u.val < G.dist w.val v)
  have hf : Function.Injective f := by
    intro u₁ u₂ hfeq
    by_contra hne
    have hne_val : u₁.val ≠ u₂.val := fun h ↦ hne (Subtype.ext h)
    have hadj₁ : G.Adj v u₁.val := (G.mem_neighborFinset v u₁.val).mp u₁.property
    have hadj₂ : G.Adj v u₂.val := (G.mem_neighborFinset v u₂.val).mp u₂.property
    let e₁ : G.edgeSet := ⟨s(v, u₁.val), hadj₁⟩
    let e₂ : G.edgeSet := ⟨s(v, u₂.val), hadj₂⟩
    have hee : e₁ ≠ e₂ := fun h ↦ by
      have hsym : s(v, u₁.val) = s(v, u₂.val) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hne_val h2
      · exact hadj₁.ne h2.symm
    rw [hconn.isEdgeMetricGenerator_iff_dist] at hS
    obtain ⟨w, hwS, hdiff⟩ := hS hee
    have hfw := congrFun hfeq ⟨w, hwS⟩
    simp only [f, decide_eq_decide] at hfw
    have h1 := hadj₁.diff_dist_adj (u := w)
    have h2 := hadj₂.diff_dist_adj (u := w)
    simp only [e₁, e₂, edgeDist_mk] at hdiff
    omega
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hle
  exact hle

end MaxDegreeBound

/-! ### 2. Path, Cycle, and Complete Graph Dimensions -/

section StandardFamilies

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- For `3 ≤ n`, the edge metric dimension of `pathGraph n` equals `1`. -/
@[simp] theorem edgeMetricDim_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).edgeMetricDim = 1 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hnt : Nontrivial (pathGraph n).edgeSet := by
    refine ⟨⟨⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩,
      ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩, ?_⟩⟩
    · simp [mem_edgeSet, pathGraph_adj]
    · simp [mem_edgeSet, pathGraph_adj]
    · intro h
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ s(⟨1, by omega⟩, ⟨2, by omega⟩) := by
        have hv := congrArg Subtype.val h
        dsimp only at hv
        rw [← hv]
        simp
      simp [Fin.ext_iff] at h0
  refine le_antisymm ?_ (one_le_edgeMetricDim_of_nontrivial_edgeSet (pathGraph n))
  have hgen : (pathGraph n).IsEdgeMetricGenerator
      (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
    rw [hconn.isEdgeMetricGenerator_iff_dist]
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hee
    induction s₁ using Sym2.ind with
    | _ a b =>
      induction s₂ using Sym2.ind with
      | _ c d =>
        rw [mem_edgeSet, pathGraph_adj] at hs₁ hs₂
        refine ⟨⟨0, by omega⟩, by simp, ?_⟩
        simp only [edgeDist_mk, dist_pathGraph_eq_natDist, Nat.dist]
        intro heq
        apply hee
        apply Subtype.ext
        dsimp only
        rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
        · rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · rw [Sym2.eq_iff]; exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · rw [Sym2.eq_iff]; exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  exact (edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq (Finset.card_singleton _)

private lemma exists_mem_degree_one_of_iso_pathGraph {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n) (f : G ≃g pathGraph n) :
    ∃ v : V, G.degree v = 1 := by
  refine ⟨f.symm ⟨0, by omega⟩, ?_⟩
  rw [← f.degree_eq, f.apply_symm_apply]
  have hnf : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- A finite connected simple graph `G` has edge metric dimension `1` if and only if
`3 ≤ Fintype.card V` and `G` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem Connected.edgeMetricDim_eq_one_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) :
    G.edgeMetricDim = 1 ↔ 3 ≤ Fintype.card V ∧ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  constructor
  · intro hdim
    have hnt : Nontrivial G.edgeSet := by
      by_contra hnot
      have : Subsingleton G.edgeSet := not_nontrivial_iff_subsingleton.mp hnot
      rw [edgeMetricDim_eq_zero_of_subsingleton_edgeSet] at hdim
      omega
    obtain ⟨e₁, e₂, he⟩ := exists_pair_ne G.edgeSet
    have h3 : 3 ≤ Fintype.card V := by
      by_contra hlt
      have hcard : Fintype.card V ≤ 2 := by omega
      rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
      induction s₁ using Sym2.ind with
      | _ a b =>
        induction s₂ using Sym2.ind with
        | _ c d =>
          have hab : a ≠ b := hs₁.ne
          have hcd : c ≠ d := hs₂.ne
          have hle2 : ∀ x : V, x = a ∨ x = b := fun x ↦ by
            by_contra hnx
            push Not at hnx
            have h3c : ({x, a, b} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hnx.1, hnx.2]), Finset.card_pair hab]
            have := Finset.card_le_univ ({x, a, b} : Finset V)
            omega
          apply he; apply Subtype.ext
          rcases hle2 c with rfl | rfl <;> rcases hle2 d with rfl | rfl
          · exact (hcd rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hcd rfl).elim
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
    rw [hdim] at hcard
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.coe_singleton, hconn.isEdgeMetricGenerator_iff_dist] at hS
    have hinj : ∀ e₁ e₂ : G.edgeSet, G.edgeDist w e₁.val = G.edgeDist w e₂.val → e₁ = e₂ := by
      intro e₁ e₂ heq
      by_contra hne
      obtain ⟨z, hz, hdiff⟩ := hS hne
      rw [Set.mem_singleton_iff.mp hz] at hdiff
      exact hdiff heq
    have hdeg_w : G.degree w ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      have hadj₁ : G.Adj w x₁ := (G.mem_neighborFinset w x₁).mp hx₁
      have hadj₂ : G.Adj w x₂ := (G.mem_neighborFinset w x₂).mp hx₂
      have heq := hinj ⟨s(w, x₁), hadj₁⟩ ⟨s(w, x₂), hadj₂⟩ (by simp)
      have hsym : s(w, x₁) = s(w, x₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact (hadj₁.ne h2.symm).elim
    have hdeg_le2 : ∀ x : V, G.degree x ≤ 2 := by
      intro x
      by_cases hxw : x = w
      · subst hxw; omega
      · let prev : Finset V := (G.neighborFinset x).filter fun y ↦ G.dist w y < G.dist w x
        let next : Finset V := (G.neighborFinset x).filter fun y ↦ G.dist w x ≤ G.dist w y
        have hprev : prev.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
          simp only [prev, Finset.mem_filter, G.mem_neighborFinset] at hy₁ hy₂
          have h1 : G.dist w y₁ = G.dist w x - 1 := by
            have := hy₁.1.diff_dist_adj (u := w); omega
          have h2 : G.dist w y₂ = G.dist w x - 1 := by
            have := hy₂.1.diff_dist_adj (u := w); omega
          have he₁ : G.edgeDist w s(x, y₁) = G.dist w x - 1 := by
            rw [edgeDist_mk, h1]; omega
          have he₂ : G.edgeDist w s(x, y₂) = G.dist w x - 1 := by
            rw [edgeDist_mk, h2]; omega
          have heq := hinj ⟨s(x, y₁), hy₁.1⟩ ⟨s(x, y₂), hy₂.1⟩ (he₁.trans he₂.symm)
          have hsym : s(x, y₁) = s(x, y₂) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact (hy₁.1.ne h.symm).elim
        have hnext : next.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
          simp only [next, Finset.mem_filter, G.mem_neighborFinset] at hy₁ hy₂
          have he₁ : G.edgeDist w s(x, y₁) = G.dist w x := by
            rw [edgeDist_mk]; exact min_eq_left hy₁.2
          have he₂ : G.edgeDist w s(x, y₂) = G.dist w x := by
            rw [edgeDist_mk]; exact min_eq_left hy₂.2
          have heq := hinj ⟨s(x, y₁), hy₁.1⟩ ⟨s(x, y₂), hy₂.1⟩ (he₁.trans he₂.symm)
          have hsym : s(x, y₁) = s(x, y₂) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact (hy₁.1.ne h.symm).elim
        have hunion : G.neighborFinset x = prev ∪ next := by
          ext y
          simp only [prev, next, Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
          by_cases hlt : G.dist w y < G.dist w x
          · exact Or.inl ⟨hy, hlt⟩
          · exact Or.inr ⟨hy, le_of_not_gt hlt⟩
        rw [← card_neighborFinset_eq_degree, hunion]
        exact (Finset.card_union_le prev next).trans (by omega)
    rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg_le2 with
      hpath | ⟨hc3, ⟨f⟩⟩
    · exact ⟨h3, hpath⟩
    · exfalso
      have hdw2 : (cycleGraph (Fintype.card V)).degree (f w) = 2 :=
        cycleGraph_degree_eq_two hc3 (f w)
      rw [f.degree_eq] at hdw2
      omega
  · rintro ⟨h3, ⟨f⟩⟩
    rw [f.edgeMetricDim_eq, edgeMetricDim_pathGraph h3]

private lemma isEdgeMetricGenerator_cycleGraph_zero_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (cycleGraph n).IsEdgeMetricGenerator (({0, 1} : Finset (Fin n)) : Set (Fin n)) := by
  rw [connected_cycleGraph.isEdgeMetricGenerator_iff_dist]
  intro e₁ e₂ hee
  have hrepr : ∀ e : (cycleGraph n).edgeSet,
      ∃ i : Fin n, e.val = s(i, i + 1) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hs
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hs with rfl | rfl
      · exact ⟨u, rfl⟩
      · exact ⟨v, Sym2.eq_swap⟩
  obtain ⟨i, hi⟩ := hrepr e₁
  obtain ⟨j, hj⟩ := hrepr e₂
  have hij : i ≠ j := fun h ↦ hee (Subtype.ext (by rw [hi, hj, h]))
  have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h0_eval : ∀ k : Fin n, (cycleGraph n).edgeDist 0 s(k, k + 1) =
      if 2 * (k.val + 1) ≤ n then k.val else n - 1 - k.val := by
    intro k
    rw [edgeDist_mk, dist_cycleGraph, dist_cycleGraph, cycleDist_def, cycleDist_def]
    have hc0 : ∀ w : Fin n, min (w - 0).val (0 - w).val = min w.val (n - w.val) := by
      intro w
      by_cases hw0 : w.val = 0
      · have : w = 0 := Fin.ext hw0; subst this; simp
      · have hne0 : w ≠ 0 := fun h ↦ hw0 (congrArg Fin.val h)
        rw [sub_zero, zero_sub, Fin.val_neg, ite_eq_right hne0]
    rw [hc0 k, hc0 (k + 1)]
    have hk1 : (k + 1).val = if k.val + 1 = n then 0 else k.val + 1 := by
      rw [Fin.val_add, h1val]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hk1]
    split_ifs <;> omega
  have h1_eval : ∀ k : Fin n, (cycleGraph n).edgeDist 1 s(k, k + 1) =
      if k.val = 0 then 0
      else if 2 * k.val ≤ n then k.val - 1
      else n - k.val := by
    intro k
    have hrot : (cycleGraph n).edgeDist 1 s(k, k + 1) =
        (cycleGraph n).edgeDist 0 s(k - 1, k - 1 + 1) := by
      let f : cycleGraph n ≃g cycleGraph n :=
        { toFun := fun x ↦ x - 1
          invFun := fun x ↦ x + 1
          left_inv := fun x ↦ sub_add_cancel x 1
          right_inv := fun x ↦ add_sub_cancel_right x 1
          map_rel_iff' := fun {a b} ↦ by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            simp [cycleGraph_adj, sub_sub_sub_cancel_right] }
      have hf1 : f 1 = 0 := sub_self 1
      have hmap : s(k, k + 1).map f = s(k - 1, k - 1 + 1) := by
        simp [f, sub_add_cancel]
      rw [← f.edgeDist_map 1 s(k, k + 1), hf1, hmap]
    rw [hrot, h0_eval (k - 1)]
    by_cases hk0 : k.val = 0
    · have hk_eq0 : k = 0 := Fin.ext hk0
      have hm1 : ((0 : Fin n) - 1).val = n - 1 := by
        have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [h1val, Fin.val_zero] at this; omega
        rw [zero_sub, Fin.val_neg, ite_eq_right h1ne0, h1val]
      rw [hk_eq0, Fin.val_zero, ite_eq_left rfl, hm1]
      split_ifs <;> omega
    · have hm1 : (k - 1).val = k.val - 1 := by
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [h1val]; omega)), h1val]
      rw [ite_eq_right hk0, hm1]
      split_ifs <;> omega
  by_contra hnot
  push Not at hnot
  have h0 : (cycleGraph n).edgeDist 0 s(i, i + 1) = (cycleGraph n).edgeDist 0 s(j, j + 1) := by
    simpa [hi, hj] using hnot 0 (by simp)
  have h1 : (cycleGraph n).edgeDist 1 s(i, i + 1) = (cycleGraph n).edgeDist 1 s(j, j + 1) := by
    simpa [hi, hj] using hnot 1 (by simp)
  rw [h0_eval i, h0_eval j] at h0
  rw [h1_eval i, h1_eval j] at h1
  have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  split_ifs at h0 h1 <;> omega

/-- For `3 ≤ n`, the edge metric dimension of `cycleGraph n` equals `2`. -/
@[simp] theorem edgeMetricDim_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeMetricDim = 2 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · exact (edgeMetricDim_le_of_isEdgeMetricGenerator
      (isEdgeMetricGenerator_cycleGraph_zero_one hn)).trans Finset.card_le_two
  · by_contra hlt
    have hle : (cycleGraph n).edgeMetricDim ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (cycleGraph n).edgeMetricDim with h0 | hpos
    · have hnt : Nontrivial (cycleGraph n).edgeSet := by
        refine ⟨⟨⟨s(0, 1), by simpa using TauCeti.cycleGraph_adj_add_one hn 0⟩,
          ⟨s(1, (1 : Fin n) + 1), TauCeti.cycleGraph_adj_add_one hn 1⟩, ?_⟩⟩
        intro h
        have h0mem : (0 : Fin n) ∈ s((1 : Fin n), 1 + 1) := by
          have hv := congrArg Subtype.val h
          dsimp only at hv
          rw [← hv]
          simp
        have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        have h2val : ((1 : Fin n) + 1).val = 2 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_zero, h1val, h2val] at h0mem
        omega
      have := one_le_edgeMetricDim_of_nontrivial_edgeSet (cycleGraph n)
      omega
    · have h1 : (cycleGraph n).edgeMetricDim = 1 := by omega
      obtain ⟨_, ⟨f⟩⟩ := (connected_cycleGraph (n := n)).edgeMetricDim_eq_one_iff.mp h1
      obtain ⟨v, hv⟩ := exists_mem_degree_one_of_iso_pathGraph
        (by omega : 2 ≤ Fintype.card (Fin n)) f
      have hd2 : (cycleGraph n).degree v = 2 := cycleGraph_degree_eq_two hn v
      omega

/-- For `3 ≤ Fintype.card V`, the edge metric dimension of `⊤ : SimpleGraph V` is
`Fintype.card V - 1`. -/
theorem edgeMetricDim_top {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).edgeMetricDim = Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine le_antisymm ?_ ?_
  · have hgen : (⊤ : SimpleGraph V).IsEdgeMetricGenerator
        ((Finset.univ.erase v₀ : Finset V) : Set V) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ he
      induction s₁ using Sym2.ind with
      | _ a b =>
        induction s₂ using Sym2.ind with
        | _ c d =>
          by_contra hnot; push Not at hnot
          have hmem : ∀ w : V, w ≠ v₀ → (w ∈ s(a, b) ↔ w ∈ s(c, d)) := by
            intro w hw
            have h := hnot w (by simp [hw])
            dsimp only at h
            by_cases h1 : w ∈ s(a, b)
            · have he1 : (⊤ : SimpleGraph V).edgeEDist w s(a, b) = 0 :=
                (⊤ : SimpleGraph V).edgeEDist_eq_zero_iff.mpr h1
              have he2 : (⊤ : SimpleGraph V).edgeEDist w s(c, d) = 0 := by
                rw [← h]; exact he1
              exact ⟨fun _ ↦ (⊤ : SimpleGraph V).edgeEDist_eq_zero_iff.mp he2, fun _ ↦ h1⟩
            · constructor
              · intro h'; exact (h1 h').elim
              · intro h2
                have he2 : (⊤ : SimpleGraph V).edgeEDist w s(c, d) = 0 :=
                  (⊤ : SimpleGraph V).edgeEDist_eq_zero_iff.mpr h2
                exact (h1 ((⊤ : SimpleGraph V).edgeEDist_eq_zero_iff.mp (h.trans he2))).elim
          have hne_ab : a ≠ b := hs₁
          have hne_cd : c ≠ d := hs₂
          have hfin : ({a, b} : Finset V) \ {v₀} = ({c, d} : Finset V) \ {v₀} := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, hw0⟩
              exact ⟨Sym2.mem_iff.mp ((hmem w hw0).mp (Sym2.mem_iff.mpr hw)), hw0⟩
            · rintro ⟨hw, hw0⟩
              exact ⟨Sym2.mem_iff.mp ((hmem w hw0).mpr (Sym2.mem_iff.mpr hw)), hw0⟩
          have sdiff_pair_left : ∀ {x y : V}, x ≠ y → ({x, y} : Finset V) \ {x} = {y} := by
            intro x y hxy
            ext w
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hne⟩
              · exact (hne rfl).elim
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, hxy.symm⟩
          have sdiff_pair_right : ∀ {x y : V}, x ≠ y → ({x, y} : Finset V) \ {y} = {x} := by
            intro x y hxy
            ext w
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hne⟩
              · rfl
              · exact (hne rfl).elim
            · rintro rfl
              exact ⟨Or.inl rfl, hxy⟩
          have hcard1 : (({a, b} : Finset V) \ {v₀}).card =
              if v₀ ∈ ({a, b} : Finset V) then 1 else 2 := by
            by_cases h : v₀ ∈ ({a, b} : Finset V)
            · rw [ite_eq_left h]
              rcases Finset.mem_insert.mp h with rfl | h'
              · rw [sdiff_pair_left hne_ab, Finset.card_singleton]
              · have hbv : v₀ = b := Finset.mem_singleton.mp h'
                subst hbv
                rw [sdiff_pair_right hne_ab, Finset.card_singleton]
            · rw [ite_eq_right h, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h,
                Finset.card_pair hne_ab]
          have hcard2 : (({c, d} : Finset V) \ {v₀}).card =
              if v₀ ∈ ({c, d} : Finset V) then 1 else 2 := by
            by_cases h : v₀ ∈ ({c, d} : Finset V)
            · rw [ite_eq_left h]
              rcases Finset.mem_insert.mp h with rfl | h'
              · rw [sdiff_pair_left hne_cd, Finset.card_singleton]
              · have hdv : v₀ = d := Finset.mem_singleton.mp h'
                subst hdv
                rw [sdiff_pair_right hne_cd, Finset.card_singleton]
            · rw [ite_eq_right h, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h,
                Finset.card_pair hne_cd]
          rw [hfin] at hcard1
          by_cases hv1 : v₀ ∈ ({a, b} : Finset V) <;> by_cases hv2 : v₀ ∈ ({c, d} : Finset V)
          · have h1 := Finset.ext_iff.mp hfin
            apply he; apply Subtype.ext
            rcases Finset.mem_insert.mp hv1 with rfl | h1' <;>
              rcases Finset.mem_insert.mp hv2 with rfl | h2'
            · have hb : b = d := by
                have := (h1 b).mp (Finset.mem_sdiff.mpr ⟨by simp, by simp [hne_ab.symm]⟩)
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
                exact this.1.resolve_left hne_ab.symm
              rw [Sym2.eq_iff]; exact Or.inl ⟨rfl, hb⟩
            · have hdv : v₀ = d := Finset.mem_singleton.mp h2'
              subst hdv
              have hb : b = c := by
                have := (h1 b).mp (Finset.mem_sdiff.mpr ⟨by simp, by simp [hne_ab.symm]⟩)
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
                exact this.1.resolve_right hne_ab.symm
              rw [Sym2.eq_iff]; exact Or.inr ⟨rfl, hb⟩
            · have hbv : v₀ = b := Finset.mem_singleton.mp h1'
              subst hbv
              have ha : a = d := by
                have := (h1 a).mp (Finset.mem_sdiff.mpr ⟨by simp, by simp [hne_ab]⟩)
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
                exact this.1.resolve_left hne_ab
              rw [Sym2.eq_iff]; exact Or.inr ⟨ha, rfl⟩
            · have hbv : v₀ = b := Finset.mem_singleton.mp h1'
              have hdv : v₀ = d := Finset.mem_singleton.mp h2'
              subst hbv; subst hdv
              have ha : a = c := by
                have := (h1 a).mp (Finset.mem_sdiff.mpr ⟨by simp, by simp [hne_ab]⟩)
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
                exact this.1.resolve_right hne_ab
              rw [Sym2.eq_iff]; exact Or.inl ⟨ha, rfl⟩
          · simp [hv1] at hcard1
            simp [hv2] at hcard2
            omega
          · simp [hv1] at hcard1
            simp [hv2] at hcard2
            omega
          · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv1,
              Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv2] at hfin
            apply he; apply Subtype.ext
            have ha := Finset.ext_iff.mp hfin a
            have hb := Finset.ext_iff.mp hfin b
            simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hne_ab rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hne_ab rfl).elim
    simpa [Finset.card_erase_of_mem (Finset.mem_univ v₀)] using
      edgeMetricDim_le_of_isEdgeMetricGenerator hgen
  · obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_edgeMetricDim
    rw [← hcard]
    by_contra hlt
    have h2 : 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    rw [Finset.mem_sdiff] at hu hv
    have hlt3 : ({u, v} : Finset V).card < (Finset.univ : Finset V).card :=
      Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    let e₁ : (⊤ : SimpleGraph V).edgeSet := ⟨s(u, w), Ne.symm hw.1⟩
    let e₂ : (⊤ : SimpleGraph V).edgeSet := ⟨s(v, w), Ne.symm hw.2⟩
    have hee : e₁ ≠ e₂ := fun h ↦ by
      have hsym : s(u, w) = s(v, w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact hw.1 h1.symm
    obtain ⟨z, hzS, hdiff⟩ := hS hee
    have hzu : z ≠ u := fun h ↦ hu.2 (h ▸ hzS)
    have hzv : z ≠ v := fun h ↦ hv.2 (h ▸ hzS)
    by_cases hzw : z = w
    · subst hzw
      exact hdiff (by simp [e₁, e₂, edist_top_of_ne hzu, edist_top_of_ne hzv])
    · exact hdiff (by simp [e₁, e₂, edist_top_of_ne hzu, edist_top_of_ne hzv, edist_top_of_ne hzw])

/-- On `Fin n` with `3 ≤ n`, `(⊤ : SimpleGraph (Fin n)).edgeMetricDim = n - 1`. -/
theorem edgeMetricDim_top_fin {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).edgeMetricDim = n - 1 := by
  simpa using edgeMetricDim_top (V := Fin n) (by simpa using hn)

end StandardFamilies

/-! ### 3. Mixed Metric Dimension Classifications -/

section MixedMetric

/-- For `2 ≤ n`, the mixed metric dimension of `pathGraph n` equals `2`. -/
@[simp] theorem mixedMetricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).mixedMetricDim = 2 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have hgen : (pathGraph n).IsMixedMetricGenerator
        (({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
      rw [hconn.isMixedMetricGenerator_iff_dist]
      rintro (u | e₁) (v | e₂) hxy
      · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
        simp only [elemDist_inl, dist_pathGraph_eq_natDist, Nat.dist]
        intro heq; apply hxy; congr 1; ext; omega
      · rcases e₂ with ⟨s₂, hs₂⟩
        induction s₂ using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet, pathGraph_adj] at hs₂
          by_cases h : u.val ≤ min a.val b.val
          · refine ⟨⟨n - 1, by omega⟩, by simp, ?_⟩
            simp only [elemDist_inl, elemDist_inr, edgeDist_mk, dist_pathGraph_eq_natDist,
              Nat.dist]
            omega
          · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
            simp only [elemDist_inl, elemDist_inr, edgeDist_mk, dist_pathGraph_eq_natDist,
              Nat.dist]
            omega
      · rcases e₁ with ⟨s₁, hs₁⟩
        induction s₁ using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet, pathGraph_adj] at hs₁
          by_cases h : v.val ≤ min a.val b.val
          · refine ⟨⟨n - 1, by omega⟩, by simp, ?_⟩
            simp only [elemDist_inl, elemDist_inr, edgeDist_mk, dist_pathGraph_eq_natDist,
              Nat.dist]
            omega
          · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
            simp only [elemDist_inl, elemDist_inr, edgeDist_mk, dist_pathGraph_eq_natDist,
              Nat.dist]
            omega
      · rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
        induction s₁ using Sym2.ind with
        | _ a b =>
          induction s₂ using Sym2.ind with
          | _ c d =>
            rw [mem_edgeSet, pathGraph_adj] at hs₁ hs₂
            refine ⟨⟨0, by omega⟩, by simp, ?_⟩
            simp only [elemDist_inr, edgeDist_mk, dist_pathGraph_eq_natDist, Nat.dist]
            intro heq; apply hxy; congr 1; apply Subtype.ext; dsimp only
            rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
            · have ha : a = c := Fin.ext (by omega)
              have hb : b = d := Fin.ext (by omega)
              rw [Sym2.eq_iff]; exact Or.inl ⟨ha, hb⟩
            · have ha : a = d := Fin.ext (by omega)
              have hb : b = c := Fin.ext (by omega)
              rw [Sym2.eq_iff]; exact Or.inr ⟨ha, hb⟩
            · have ha : a = d := Fin.ext (by omega)
              have hb : b = c := Fin.ext (by omega)
              rw [Sym2.eq_iff]; exact Or.inr ⟨ha, hb⟩
            · have ha : a = c := Fin.ext (by omega)
              have hb : b = d := Fin.ext (by omega)
              rw [Sym2.eq_iff]; exact Or.inl ⟨ha, hb⟩
    exact (mixedMetricDim_le_of_isMixedMetricGenerator hgen).trans Finset.card_le_two
  · exact two_le_mixedMetricDim_of_exists_adj
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [pathGraph_adj]⟩

/-- A finite connected simple graph `G` has mixed metric dimension `2` if and only if
`2 ≤ Fintype.card V` and `G` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem Connected.mixedMetricDim_eq_two_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) :
    G.mixedMetricDim = 2 ↔ 2 ≤ Fintype.card V ∧ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  constructor
  · intro hdim
    have h2 : 2 ≤ Fintype.card V := by
      by_contra hlt
      have hcard : Fintype.card V ≤ 1 := by omega
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
      have : Subsingleton (V ⊕ G.edgeSet) := by
        refine ⟨fun x y ↦ ?_⟩
        rcases x with u | ⟨s, hs⟩ <;> rcases y with v | ⟨t, ht⟩
        · exact congrArg Sum.inl (Subsingleton.elim u v)
        · induction t using Sym2.ind with
          | _ a b => exact ((G.mem_edgeSet.mp ht).ne (Subsingleton.elim a b)).elim
        · induction s using Sym2.ind with
          | _ a b => exact ((G.mem_edgeSet.mp hs).ne (Subsingleton.elim a b)).elim
        · induction s using Sym2.ind with
          | _ a b => exact ((G.mem_edgeSet.mp hs).ne (Subsingleton.elim a b)).elim
      have hgen : G.IsMixedMetricGenerator ((∅ : Finset V) : Set V) := fun x y hne ↦
        (hne (Subsingleton.elim x y)).elim
      have := (mixedMetricDim_le_of_isMixedMetricGenerator hgen).trans_eq Finset.card_empty
      omega
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
    rw [hdim] at hcard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.coe_insert, Finset.coe_singleton, hconn.isMixedMetricGenerator_iff_dist] at hS
    have hstep : ∀ ⦃x y : V⦄, G.Adj x y →
        G.dist a y < G.dist a x ∨ G.dist b y < G.dist b x := by
      intro x y hadj
      let e : G.edgeSet := ⟨s(x, y), hadj⟩
      obtain ⟨w, hw, hdiff⟩ := hS (Sum.inl_ne_inr (a := x) (b := e))
      simp only [elemDist_inl, elemDist_inr, e, edgeDist_mk] at hdiff
      rcases hw with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hsub_dist : ∀ k : ℕ, Set.Subsingleton {x : V | G.dist a x = k} := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro y₁ hy₁ y₂ hy₂
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have h1 := hconn.dist_eq_zero_iff.mp hy₁
          have h2 := hconn.dist_eq_zero_iff.mp hy₂
          exact h1.symm.trans h2
        · have hy₁' : G.dist a y₁ = k := hy₁
          have hy₂' : G.dist a y₂ = k := hy₂
          obtain ⟨p₁, _, hp₁_len⟩ := hconn.exists_path_of_dist a y₁
          obtain ⟨p₂, _, hp₂_len⟩ := hconn.exists_path_of_dist a y₂
          have hlen1 : p₁.reverse.length = k := by rw [Walk.length_reverse, hp₁_len, hy₁']
          have hlen2 : p₂.reverse.length = k := by rw [Walk.length_reverse, hp₂_len, hy₂']
          have hnil1 : ¬ p₁.reverse.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
          have hnil2 : ¬ p₂.reverse.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
          let u₁ := p₁.reverse.snd
          let u₂ := p₂.reverse.snd
          have hadj₁ : G.Adj u₁ y₁ := (p₁.reverse.adj_snd hnil1).symm
          have hadj₂ : G.Adj u₂ y₂ := (p₂.reverse.adj_snd hnil2).symm
          have hdu₁ : G.dist a u₁ = k - 1 := by
            have hle : G.dist a u₁ ≤ k - 1 := by
              have htail : p₁.reverse.tail.length = k - 1 := by simp [hlen1]
              have hd : G.dist u₁ a ≤ p₁.reverse.tail.length := dist_le p₁.reverse.tail
              rw [G.dist_comm] at hd
              exact hd.trans_eq htail
            have hdiff := hadj₁.diff_dist_adj (u := a)
            omega
          have hdu₂ : G.dist a u₂ = k - 1 := by
            have hle : G.dist a u₂ ≤ k - 1 := by
              have htail : p₂.reverse.tail.length = k - 1 := by simp [hlen2]
              have hd : G.dist u₂ a ≤ p₂.reverse.tail.length := dist_le p₂.reverse.tail
              rw [G.dist_comm] at hd
              exact hd.trans_eq htail
            have hdiff := hadj₂.diff_dist_adj (u := a)
            omega
          have hu_eq : u₁ = u₂ := ih (k - 1) (by omega) hdu₁ hdu₂
          have hb₁ : G.dist b y₁ = G.dist b u₁ - 1 := by
            rcases hstep hadj₁ with ha1 | hb1
            · omega
            · have := hadj₁.diff_dist_adj (u := b); omega
          have hb₂ : G.dist b y₂ = G.dist b u₂ - 1 := by
            rcases hstep hadj₂ with ha2 | hb2
            · omega
            · have := hadj₂.diff_dist_adj (u := b); omega
          have hbu_eq : G.dist b u₁ = G.dist b u₂ := congrArg (G.dist b) hu_eq
          by_contra hne
          obtain ⟨w, hw, hdiff⟩ := hS (Sum.inl_injective.ne hne)
          rcases hw with rfl | rfl <;> simp only [elemDist_inl] at hdiff <;> omega
    have hdeg_le2 : ∀ x : V, G.degree x ≤ 2 := by
      intro x
      rw [← card_neighborFinset_eq_degree]
      let prev := (G.neighborFinset x).filter fun y ↦ G.dist a y < G.dist a x
      let next := (G.neighborFinset x).filter fun y ↦ G.dist a x < G.dist a y
      have hprev : prev.card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
        simp only [prev, Finset.mem_filter, G.mem_neighborFinset] at hy₁ hy₂
        have h1 : G.dist a y₁ = G.dist a x - 1 := by
          have := hy₁.1.diff_dist_adj (u := a); omega
        have h2 : G.dist a y₂ = G.dist a x - 1 := by
          have := hy₂.1.diff_dist_adj (u := a); omega
        exact hsub_dist (G.dist a x - 1) h1 h2
      have hnext : next.card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
        simp only [next, Finset.mem_filter, G.mem_neighborFinset] at hy₁ hy₂
        have h1 : G.dist a y₁ = G.dist a x + 1 := by
          have := hy₁.1.diff_dist_adj (u := a); omega
        have h2 : G.dist a y₂ = G.dist a x + 1 := by
          have := hy₂.1.diff_dist_adj (u := a); omega
        exact hsub_dist (G.dist a x + 1) h1 h2
      have hunion : G.neighborFinset x = prev ∪ next := by
        ext y
        simp only [prev, next, Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
        refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        by_cases hlt : G.dist a y < G.dist a x
        · exact Or.inl ⟨hadj, hlt⟩
        · by_cases hgt : G.dist a x < G.dist a y
          · exact Or.inr ⟨hadj, hgt⟩
          · exfalso
            have heq : G.dist a y = G.dist a x := by omega
            exact hadj.ne.symm (hsub_dist (G.dist a x) heq rfl)
      rw [hunion]
      exact (Finset.card_union_le prev next).trans (by omega)
    have hdeg_a : G.degree a ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      have h1 : G.dist a y₁ = 1 := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset a y₁).mp hy₁)
      have h2 : G.dist a y₂ = 1 := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset a y₂).mp hy₂)
      exact hsub_dist 1 h1 h2
    rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg_le2 with
      hpath | ⟨hc3, ⟨f⟩⟩
    · exact ⟨h2, hpath⟩
    · exfalso
      have hda2 : (cycleGraph (Fintype.card V)).degree (f a) = 2 :=
        cycleGraph_degree_eq_two hc3 (f a)
      rw [f.degree_eq] at hda2
      omega
  · rintro ⟨h2, ⟨f⟩⟩
    rw [f.mixedMetricDim_eq, mixedMetricDim_pathGraph h2]

private lemma isMixedMetricGenerator_completeBipartiteGraph_compl_pair
    {α β : Type*} [Fintype α] [Fintype β] (hα : 3 ≤ Fintype.card α) (hβ : 3 ≤ Fintype.card β)
    (a₀ : α) (b₀ : β) :
    (completeBipartiteGraph α β).IsMixedMetricGenerator
      (({.inl a₀, .inr b₀} : Set (α ⊕ β))ᶜ) := by
  classical
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨b₀⟩
  rw [(connected_completeBipartiteGraph (α := α) (β := β)).isMixedMetricGenerator_iff_dist]
  let S : Set (α ⊕ β) := ({.inl a₀, .inr b₀} : Set (α ⊕ β))ᶜ
  have exists_other_a : ∀ a : α, ∃ a' : α, a' ≠ a₀ ∧ a' ≠ a := fun a ↦ by
    have hlt : ({a₀, a} : Finset α).card < (Finset.univ : Finset α).card :=
      Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
    obtain ⟨a', -, ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
    exact ⟨a', ha'.1, ha'.2⟩
  have exists_other_b : ∀ b : β, ∃ b' : β, b' ≠ b₀ ∧ b' ≠ b := fun b ↦ by
    have hlt : ({b₀, b} : Finset β).card < (Finset.univ : Finset β).card :=
      Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
    obtain ⟨b', -, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
    exact ⟨b', hb'.1, hb'.2⟩
  have edge_repr : ∀ e : (completeBipartiteGraph α β).edgeSet,
      ∃ a : α, ∃ b : β, e.val = s(.inl a, .inr b) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rcases u with a | b <;> rcases v with a' | b'
      · simp at hs
      · exact ⟨a, b', rfl⟩
      · exact ⟨a', b, Sym2.eq_swap⟩
      · simp at hs
  have v_sep_e : ∀ (u : α ⊕ β) (e : (completeBipartiteGraph α β).edgeSet),
      ∃ w ∈ S, (completeBipartiteGraph α β).dist w u ≠
        (completeBipartiteGraph α β).edgeDist w e.val := by
    intro u e
    obtain ⟨a, b, he⟩ := edge_repr e
    rcases u with u | u
    · by_cases hua : u = a₀
      · subst hua
        obtain ⟨a', ha'0, ha'a⟩ := exists_other_a a
        refine ⟨.inl a', by simp [S, ha'0], ?_⟩
        rw [he, edgeDist_mk, dist_completeBipartiteGraph_inl_inl_of_ne ha'0,
          dist_completeBipartiteGraph_inl_inl_of_ne ha'a, dist_completeBipartiteGraph_inl_inr]
        decide
      · by_cases hue : u = a
        · subst hue
          obtain ⟨a', ha'0, ha'a⟩ := exists_other_a u
          refine ⟨.inl a', by simp [S, ha'0], ?_⟩
          rw [he, edgeDist_mk, dist_completeBipartiteGraph_inl_inl_of_ne ha'a,
            dist_completeBipartiteGraph_inl_inr]
          decide
        · refine ⟨.inl u, by simp [S, hua], ?_⟩
          rw [he, edgeDist_mk, dist_self, dist_completeBipartiteGraph_inl_inl_of_ne hue,
            dist_completeBipartiteGraph_inl_inr]
          decide
    · by_cases hub : u = b₀
      · subst hub
        obtain ⟨b', hb'0, hb'b⟩ := exists_other_b b
        refine ⟨.inr b', by simp [S, hb'0], ?_⟩
        rw [he, edgeDist_mk, dist_completeBipartiteGraph_inr_inr_of_ne hb'0,
          dist_completeBipartiteGraph_inr_inl, dist_completeBipartiteGraph_inr_inr_of_ne hb'b]
        decide
      · by_cases hue : u = b
        · subst hue
          obtain ⟨b', hb'0, hb'b⟩ := exists_other_b u
          refine ⟨.inr b', by simp [S, hb'0], ?_⟩
          rw [he, edgeDist_mk, dist_completeBipartiteGraph_inr_inr_of_ne hb'b,
            dist_completeBipartiteGraph_inr_inl]
          decide
        · refine ⟨.inr u, by simp [S, hub], ?_⟩
          rw [he, edgeDist_mk, dist_self, dist_completeBipartiteGraph_inr_inl,
            dist_completeBipartiteGraph_inr_inr_of_ne hue]
          decide
  rintro (u | e₁) (v | e₂) hxy
  · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
    by_cases hu : u ∈ S
    · exact ⟨u, hu, by simp [(connected_completeBipartiteGraph.pos_dist_of_ne huv).ne]⟩
    · by_cases hv : v ∈ S
      · exact ⟨v, hv, by simp [(connected_completeBipartiteGraph.pos_dist_of_ne huv.symm).ne.symm]⟩
      · obtain ⟨a', ha'0, -⟩ := exists_other_a a₀
        by_cases hu1 : u = .inl a₀
        · by_cases hv1 : v = .inl a₀
          · exact (huv (hu1.trans hv1.symm)).elim
          · have hv2 : v = .inr b₀ := by
              by_contra h
              exact hv (by simp [S, hv1, h])
            rw [hu1, hv2]
            exact ⟨.inl a', by simp [ha'0], by
              rw [elemDist_inl, elemDist_inl, dist_completeBipartiteGraph_inl_inl_of_ne ha'0,
                dist_completeBipartiteGraph_inl_inr]; decide⟩
        · have hu2 : u = .inr b₀ := by
            by_contra h
            exact hu (by simp [S, hu1, h])
          by_cases hv1 : v = .inl a₀
          · rw [hu2, hv1]
            exact ⟨.inl a', by simp [ha'0], by
              rw [elemDist_inl, elemDist_inl, dist_completeBipartiteGraph_inl_inr,
                dist_completeBipartiteGraph_inl_inl_of_ne ha'0]; decide⟩
          · have hv2 : v = .inr b₀ := by
              by_contra h
              exact hv (by simp [S, hv1, h])
            exact (huv (hu2.trans hv2.symm)).elim
  · exact v_sep_e u e₂
  · obtain ⟨w, hw, hdiff⟩ := v_sep_e v e₁
    exact ⟨w, hw, hdiff.symm⟩
  · obtain ⟨a₁, b₁, he₁⟩ := edge_repr e₁
    obtain ⟨a₂, b₂, he₂⟩ := edge_repr e₂
    have hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra hnot; push Not at hnot
      exact hxy (congrArg Sum.inr (Subtype.ext (by rw [he₁, he₂, hnot.1, hnot.2])))
    rcases hne with ha | hb
    · by_cases ha₁ : a₁ = a₀
      · subst ha₁
        refine ⟨.inl a₂, by simp [ha.symm], ?_⟩
        simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_self,
          dist_completeBipartiteGraph_inl_inr, dist_completeBipartiteGraph_inl_inl_of_ne ha.symm]
        decide
      · refine ⟨.inl a₁, by simp [ha₁], ?_⟩
        simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_self,
          dist_completeBipartiteGraph_inl_inr, dist_completeBipartiteGraph_inl_inl_of_ne ha]
        decide
    · by_cases hb₁ : b₁ = b₀
      · subst hb₁
        refine ⟨.inr b₂, by simp [hb.symm], ?_⟩
        simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_self,
          dist_completeBipartiteGraph_inr_inl, dist_completeBipartiteGraph_inr_inr_of_ne hb.symm]
        decide
      · refine ⟨.inr b₁, by simp [hb₁], ?_⟩
        simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_self,
          dist_completeBipartiteGraph_inr_inl, dist_completeBipartiteGraph_inr_inr_of_ne hb]
        decide

private lemma isMixedMetricGenerator_completeBipartiteGraph_compl_singleton
    {α β : Type*} [Fintype β] (hβ : 2 ≤ Fintype.card β)
    (a₀ : α) :
    (completeBipartiteGraph α β).IsMixedMetricGenerator (({.inl a₀} : Set (α ⊕ β))ᶜ) := by
  classical
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  rw [(connected_completeBipartiteGraph (α := α) (β := β)).isMixedMetricGenerator_iff_dist]
  let S : Set (α ⊕ β) := ({.inl a₀} : Set (α ⊕ β))ᶜ
  have exists_other_b : ∀ b : β, ∃ b' : β, b' ≠ b := fun b ↦ by
    have hlt : ({b} : Finset β).card < (Finset.univ : Finset β).card := by
      rw [Finset.card_singleton, Finset.card_univ]; omega
    obtain ⟨b', -, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨b', by simpa using hb'⟩
  have edge_repr : ∀ e : (completeBipartiteGraph α β).edgeSet,
      ∃ a : α, ∃ b : β, e.val = s(.inl a, .inr b) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rcases u with a | b <;> rcases v with a' | b'
      · simp at hs
      · exact ⟨a, b', rfl⟩
      · exact ⟨a', b, Sym2.eq_swap⟩
      · simp at hs
  have v_sep_e : ∀ (u : α ⊕ β) (e : (completeBipartiteGraph α β).edgeSet),
      ∃ w ∈ S, (completeBipartiteGraph α β).dist w u ≠
        (completeBipartiteGraph α β).edgeDist w e.val := by
    intro u e
    obtain ⟨a, b, he⟩ := edge_repr e
    rcases u with u | u
    · by_cases hue : u = a
      · subst hue
        refine ⟨.inr b, by simp [S], ?_⟩
        rw [he, edgeDist_mk, dist_completeBipartiteGraph_inr_inl, dist_self]
        decide
      · by_cases hua : u = a₀
        · subst hua
          refine ⟨.inl a, by simp [S, Ne.symm hue], ?_⟩
          rw [he, edgeDist_mk, dist_completeBipartiteGraph_inl_inl_of_ne (Ne.symm hue),
            dist_completeBipartiteGraph_inl_inr, dist_self]
          decide
        · refine ⟨.inl u, by simp [S, hua], ?_⟩
          rw [he, edgeDist_mk, dist_self, dist_completeBipartiteGraph_inl_inl_of_ne hue,
            dist_completeBipartiteGraph_inl_inr]
          decide
    · by_cases hue : u = b
      · subst hue
        obtain ⟨b', hb'⟩ := exists_other_b u
        refine ⟨.inr b', by simp [S], ?_⟩
        rw [he, edgeDist_mk, dist_completeBipartiteGraph_inr_inr_of_ne hb',
          dist_completeBipartiteGraph_inr_inl]
        decide
      · refine ⟨.inr u, by simp [S], ?_⟩
        rw [he, edgeDist_mk, dist_self, dist_completeBipartiteGraph_inr_inl,
          dist_completeBipartiteGraph_inr_inr_of_ne hue]
        decide
  rintro (u | e₁) (v | e₂) hxy
  · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
    by_cases hu : u ∈ S
    · exact ⟨u, hu, by simp [(connected_completeBipartiteGraph.pos_dist_of_ne huv).ne]⟩
    · refine ⟨v, ?_, by simp [(connected_completeBipartiteGraph.pos_dist_of_ne huv.symm).ne.symm]⟩
      simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hu ⊢
      exact fun h ↦ huv (hu.trans h.symm)
  · exact v_sep_e u e₂
  · obtain ⟨w, hw, hdiff⟩ := v_sep_e v e₁
    exact ⟨w, hw, hdiff.symm⟩
  · obtain ⟨a₁, b₁, he₁⟩ := edge_repr e₁
    obtain ⟨a₂, b₂, he₂⟩ := edge_repr e₂
    have hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra hnot; push Not at hnot
      exact hxy (congrArg Sum.inr (Subtype.ext (by rw [he₁, he₂, hnot.1, hnot.2])))
    rcases hne with ha | hb
    · by_cases ha₁ : a₁ = a₀
      · subst ha₁
        refine ⟨.inl a₂, by simp [ha.symm], ?_⟩
        simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_self,
          dist_completeBipartiteGraph_inl_inr, dist_completeBipartiteGraph_inl_inl_of_ne ha.symm]
        decide
      · refine ⟨.inl a₁, by simp [ha₁], ?_⟩
        simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_self,
          dist_completeBipartiteGraph_inl_inr, dist_completeBipartiteGraph_inl_inl_of_ne ha]
        decide
    · refine ⟨.inr b₁, by simp, ?_⟩
      simp only [elemDist_inr, he₁, he₂, edgeDist_mk, dist_self,
        dist_completeBipartiteGraph_inr_inl, dist_completeBipartiteGraph_inr_inr_of_ne hb]
      decide

/-- For `2 ≤ Fintype.card α` and `2 ≤ Fintype.card β`, the mixed metric dimension of
`completeBipartiteGraph α β` is `|α| + |β| - 1` if `|α| = 2 ∨ |β| = 2`, and `|α| + |β| - 2`
otherwise. -/
theorem mixedMetricDim_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β) :
    (completeBipartiteGraph α β).mixedMetricDim =
      if Fintype.card α = 2 ∨ Fintype.card β = 2 then Fintype.card α + Fintype.card β - 1
      else Fintype.card α + Fintype.card β - 2 := by
  classical
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨b₀⟩
  have hconn : (completeBipartiteGraph α β).Connected := connected_completeBipartiteGraph
  have hmiss_le_one : ∀ {S : Finset (α ⊕ β)},
      (completeBipartiteGraph α β).IsMixedMetricGenerator (S : Set (α ⊕ β)) →
      (∀ a₁ a₂ : α, Sum.inl a₁ ∉ S → Sum.inl a₂ ∉ S → a₁ = a₂) ∧
      (∀ b₁ b₂ : β, Sum.inr b₁ ∉ S → Sum.inr b₂ ∉ S → b₁ = b₂) := by
    intro S hS
    rw [hconn.isMixedMetricGenerator_iff_dist] at hS
    refine ⟨fun a₁ a₂ ha₁ ha₂ ↦ ?_, fun b₁ b₂ hb₁ hb₂ ↦ ?_⟩
    · by_contra hne
      have hinj_ne : (Sum.inl (Sum.inl a₁) :
          (α ⊕ β) ⊕ (completeBipartiteGraph α β).edgeSet) ≠ .inl (.inl a₂) :=
        fun h ↦ hne (Sum.inl.inj (Sum.inl.inj h))
      obtain ⟨w, hwS, hdiff⟩ := hS hinj_ne
      rcases w with a | b
      · have hwa₁ : a ≠ a₁ := fun h ↦ ha₁ (h ▸ hwS)
        have hwa₂ : a ≠ a₂ := fun h ↦ ha₂ (h ▸ hwS)
        simp only [elemDist_inl, dist_completeBipartiteGraph_inl_inl_of_ne hwa₁,
          dist_completeBipartiteGraph_inl_inl_of_ne hwa₂] at hdiff
        exact hdiff rfl
      · simp only [elemDist_inl, dist_completeBipartiteGraph_inr_inl] at hdiff
        exact hdiff rfl
    · by_contra hne
      have hinj_ne : (Sum.inl (Sum.inr b₁) :
          (α ⊕ β) ⊕ (completeBipartiteGraph α β).edgeSet) ≠ .inl (.inr b₂) :=
        fun h ↦ hne (Sum.inr.inj (Sum.inl.inj h))
      obtain ⟨w, hwS, hdiff⟩ := hS hinj_ne
      rcases w with a | b
      · simp only [elemDist_inl, dist_completeBipartiteGraph_inl_inr] at hdiff
        exact hdiff rfl
      · have hwb₁ : b ≠ b₁ := fun h ↦ hb₁ (h ▸ hwS)
        have hwb₂ : b ≠ b₂ := fun h ↦ hb₂ (h ▸ hwS)
        simp only [elemDist_inl, dist_completeBipartiteGraph_inr_inr_of_ne hwb₁,
          dist_completeBipartiteGraph_inr_inr_of_ne hwb₂] at hdiff
        exact hdiff rfl
  have hcard_ge : ∀ {S : Finset (α ⊕ β)},
      (completeBipartiteGraph α β).IsMixedMetricGenerator (S : Set (α ⊕ β)) →
      Fintype.card α + Fintype.card β - 2 ≤ S.card := by
    intro S hS
    obtain ⟨ha, hb⟩ := hmiss_le_one hS
    have hcomp : (Finset.univ \ S).card ≤ 2 := by
      let A := (Finset.univ \ S).filter fun x : α ⊕ β ↦ x.isLeft
      let B := (Finset.univ \ S).filter fun x : α ⊕ β ↦ x.isRight
      have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_sdiff] at hx hy
        rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
        · exact congrArg Sum.inl (ha a₁ a₂ hx.1.2 hy.1.2)
        · simp at hy
        · simp at hx
        · simp at hx
      have hB : B.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_sdiff] at hx hy
        rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
        · simp at hx
        · simp at hx
        · simp at hy
        · exact congrArg Sum.inr (hb b₁ b₂ hx.1.2 hy.1.2)
      have hunion : Finset.univ \ S = A ∪ B := by
        ext x; rcases x with a | b <;> simp [A, B]
      rw [hunion]
      exact (Finset.card_union_le A B).trans (by omega)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_sum]
      at hcomp
    omega
  split_ifs with h2
  · refine le_antisymm ?_ ?_
    · have hgen : (completeBipartiteGraph α β).IsMixedMetricGenerator
          ((Finset.univ.erase (.inl a₀) : Finset (α ⊕ β)) : Set (α ⊕ β)) := by
        have hcoe : ((Finset.univ.erase (.inl a₀) : Finset (α ⊕ β)) : Set (α ⊕ β)) =
            ({.inl a₀} : Set (α ⊕ β))ᶜ := by ext x; simp
        exact hcoe ▸ isMixedMetricGenerator_completeBipartiteGraph_compl_singleton hβ a₀
      simpa [Finset.card_erase_of_mem (Finset.mem_univ _), Fintype.card_sum] using
        mixedMetricDim_le_of_isMixedMetricGenerator hgen
    · obtain ⟨S, hcard, hS⟩ := (completeBipartiteGraph α β).exists_finset_card_eq_mixedMetricDim
      rw [← hcard]
      by_contra hlt
      have hge := hcard_ge hS
      have hcomp_eq : (Finset.univ \ S).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_sum]
        omega
      obtain ⟨ha, hb⟩ := hmiss_le_one hS
      have hex_a : ∃ a_miss : α, Sum.inl a_miss ∉ S := by
        by_contra hno; push Not at hno
        have h1 : (Finset.univ \ S).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
          rw [Finset.mem_sdiff] at hx hy
          rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
          · exact (hx.2 (hno a₁)).elim
          · exact (hx.2 (hno a₁)).elim
          · exact (hy.2 (hno a₂)).elim
          · exact congrArg Sum.inr (hb b₁ b₂ hx.2 hy.2)
        omega
      have hex_b : ∃ b_miss : β, Sum.inr b_miss ∉ S := by
        by_contra hno; push Not at hno
        have h1 : (Finset.univ \ S).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
          rw [Finset.mem_sdiff] at hx hy
          rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
          · exact congrArg Sum.inl (ha a₁ a₂ hx.2 hy.2)
          · exact (hy.2 (hno b₂)).elim
          · exact (hx.2 (hno b₁)).elim
          · exact (hx.2 (hno b₁)).elim
        omega
      obtain ⟨a_miss, ha_miss⟩ := hex_a
      obtain ⟨b_miss, hb_miss⟩ := hex_b
      rw [hconn.isMixedMetricGenerator_iff_dist] at hS
      rcases h2 with hα2 | hβ2
      · have hne_a : (Finset.univ.erase a_miss : Finset α).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          omega
        obtain ⟨a₁, ha₁⟩ := hne_a
        have ha₁_ne : a₁ ≠ a_miss := Finset.ne_of_mem_erase ha₁
        have hall_a : ∀ a : α, Sum.inl a ∈ S → a = a₁ := by
          intro a haS
          by_contra hne
          have hma : a_miss ≠ a := fun h ↦ ha_miss (h ▸ haS)
          have hcard_a : ({a_miss, a₁, a} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [ha₁_ne.symm, hma]),
              Finset.card_pair (Ne.symm hne)]
          have hle_a := Finset.card_le_univ ({a_miss, a₁, a} : Finset α)
          omega
        let e : (completeBipartiteGraph α β).edgeSet := ⟨s(.inl a₁, .inr b_miss), Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨w, hwS, hdiff⟩ := hS (Sum.inl_ne_inr (a := .inl a₁) (b := e))
        rcases w with a | b
        · have heq := hall_a a hwS
          subst heq
          simp [e, edgeDist_mk] at hdiff
        · have hbb : b ≠ b_miss := fun h ↦ hb_miss (h ▸ hwS)
          simp only [elemDist_inl, elemDist_inr, e, edgeDist_mk,
            dist_completeBipartiteGraph_inr_inl] at hdiff
          rw [dist_completeBipartiteGraph_inr_inr_of_ne hbb] at hdiff
          exact hdiff (by decide)
      · have hne_b : (Finset.univ.erase b_miss : Finset β).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          omega
        obtain ⟨b₁, hb₁⟩ := hne_b
        have hb₁_ne : b₁ ≠ b_miss := Finset.ne_of_mem_erase hb₁
        have hall_b : ∀ b : β, Sum.inr b ∈ S → b = b₁ := by
          intro b hbS
          by_contra hne
          have hmb : b_miss ≠ b := fun h ↦ hb_miss (h ▸ hbS)
          have hcard_b : ({b_miss, b₁, b} : Finset β).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hb₁_ne.symm, hmb]),
              Finset.card_pair (Ne.symm hne)]
          have hle_b := Finset.card_le_univ ({b_miss, b₁, b} : Finset β)
          omega
        let e : (completeBipartiteGraph α β).edgeSet := ⟨s(.inl a_miss, .inr b₁), Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨w, hwS, hdiff⟩ := hS (Sum.inl_ne_inr (a := .inr b₁) (b := e))
        rcases w with a | b
        · have haa : a ≠ a_miss := fun h ↦ ha_miss (h ▸ hwS)
          simp only [elemDist_inl, elemDist_inr, e, edgeDist_mk,
            dist_completeBipartiteGraph_inl_inr] at hdiff
          rw [dist_completeBipartiteGraph_inl_inl_of_ne haa] at hdiff
          exact hdiff (by decide)
        · have heq := hall_b b hwS
          subst heq
          simp [e, edgeDist_mk] at hdiff
  · push Not at h2
    have hα3 : 3 ≤ Fintype.card α := by omega
    have hβ3 : 3 ≤ Fintype.card β := by omega
    refine le_antisymm ?_ ?_
    · let S : Finset (α ⊕ β) := (Finset.univ.erase (.inl a₀)).erase (.inr b₀)
      have hcoe : (S : Set (α ⊕ β)) = ({.inl a₀, .inr b₀} : Set (α ⊕ β))ᶜ := by
        ext x; simp only [S, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; tauto
      have hgen : (completeBipartiteGraph α β).IsMixedMetricGenerator (S : Set (α ⊕ β)) :=
        hcoe ▸ isMixedMetricGenerator_completeBipartiteGraph_compl_pair hα3 hβ3 a₀ b₀
      have hcardS : S.card = Fintype.card α + Fintype.card β - 2 := by
        have hmem1 : (.inr b₀ : α ⊕ β) ∈ Finset.univ.erase (.inl a₀) := by simp
        rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_sum]
        omega
      exact (mixedMetricDim_le_of_isMixedMetricGenerator hgen).trans_eq hcardS
    · obtain ⟨S, hcard, hS⟩ := (completeBipartiteGraph α β).exists_finset_card_eq_mixedMetricDim
      exact hcard ▸ hcard_ge hS

/-- For `2 ≤ r` and `2 ≤ t`, the mixed metric dimension of `completeBipartiteGraph (Fin r) (Fin t)`
is `r + t - 1` if `r = 2 ∨ t = 2`, and `r + t - 2` otherwise. -/
theorem mixedMetricDim_completeBipartiteGraph_fin {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    (completeBipartiteGraph (Fin r) (Fin t)).mixedMetricDim =
      if r = 2 ∨ t = 2 then r + t - 1 else r + t - 2 := by
  simpa using mixedMetricDim_completeBipartiteGraph (α := Fin r) (β := Fin t)
    (by simpa using hr) (by simpa using ht)

end MixedMetric

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `(pathGraph 3).edgeMetricDim = 1`. -/
theorem edgeMetricDim_pathGraph_three : (pathGraph 3).edgeMetricDim = 1 :=
  edgeMetricDim_pathGraph (by decide)

/-- Positive witness: `(cycleGraph 4).edgeMetricDim = 2`. -/
theorem edgeMetricDim_cycleGraph_four : (cycleGraph 4).edgeMetricDim = 2 :=
  edgeMetricDim_cycleGraph (by decide)

/-- Exact mixed metric dimension of `K_{2, 3}`. -/
theorem mixedMetricDim_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).mixedMetricDim = 4 := by
  rw [mixedMetricDim_completeBipartiteGraph_fin (by decide) (by decide), ite_eq_left (Or.inl rfl)]

end Witnesses

end SimpleGraph
