module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteCycleLayer
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Asymmetric High-Girth Bipartite Zarankiewicz Bounds and `{C_4, C_6}`-Free Subgraphs

This module proves two classical extremal results on even-cycle-free bipartite graphs under
standard Lean axioms:

1. **Naor–Verstraëte (2005) asymmetric high-girth bipartite Zarankiewicz bound**:
   for `ℓ ≥ 2` and a finite bipartite graph `G` with parts `U, W` containing no even cycle
   `cycleGraph (2 * k)` for `2 ≤ k ≤ ℓ`:
   * if `Odd ℓ`, then
     `(G.edgeFinset.card : ℝ) ≤ 4 * (((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * ℓ)) +
       W.card + U.card)`;
   * if `Even ℓ`, then
     `(G.edgeFinset.card : ℝ) ≤ 4 * (((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2) *
       (U.card : ℝ) ^ (1 / (ℓ : ℝ)) + W.card + U.card)`.
   We also derive the unified `U.card ≤ W.card` specialization and the linear `12 * W.card`
   bound in the small-part regime `|U| ≤ |W|^((ℓ - 1) / (ℓ + 1))`.
2. **Füredi–Naor–Verstraëte (2006) `{C_4, C_6}`-free subgraph theorem**:
   every finite bipartite `C_6`-free simple graph `G` contains a spanning subgraph `H ≤ G`
   that is both `C_4`-free and `C_6`-free and satisfies `G.degree v ≤ 2 * H.degree v` for
   every vertex `v`.

## Main declarations

* `SimpleGraph.card_edgeFinset_le_of_isBipartiteWith_free_evenCycles`: Naor–Verstraëte (2005)
  asymmetric `{C_4, ..., C_{2ℓ}}`-free bipartite edge bound (both odd-`ℓ` and even-`ℓ` cases).
* `SimpleGraph.card_edgeFinset_le_of_isBipartiteWith_free_evenCycles_of_le`: unified bound
  when `1 ≤ U.card` and `U.card ≤ W.card`.
* `SimpleGraph.card_edgeFinset_le_twelve_mul_of_rpow_le`: linear bound `e(G) ≤ 12 * |W|`
  when `1 ≤ U.card`, `1 ≤ W.card`, and `|U| ≤ |W|^((ℓ - 1) / (ℓ + 1))`.
* `SimpleGraph.exists_subgraph_free_cycleGraph_four_six_degree_ge`: Füredi–Naor–Verstraëte
  (2006) spanning `{C_4, C_6}`-free subgraph preserving at least half of every vertex degree.

## References

* Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko, *Phase Transition of Degenerate Turán Problems in
  \({p}\)-Norms*, arXiv:2411.15579 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Part 1: BFS tree expansion in `{C_4, ..., C_{2ℓ}}`-free bipartite graphs -/

section NaorVerstraeteGirth

variable {V : Type*}

private lemma walk_parity_mem_parts {G : SimpleGraph V} {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {u v : V} (p : G.Walk u v) :
    (u ∈ U → (Even p.length → v ∈ U) ∧ (Odd p.length → v ∈ W)) ∧
      (u ∈ W → (Even p.length → v ∈ W) ∧ (Odd p.length → v ∈ U)) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    constructor
    · intro ha
      have hq := ih.2 (hUW.mem_of_mem_adj ha hadj)
      rw [Walk.length_cons]
      exact ⟨fun hev ↦ hq.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)),
        fun hodd ↦ hq.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))⟩
    · intro ha
      have hq := ih.1 (hUW.symm.mem_of_mem_adj ha hadj)
      rw [Walk.length_cons]
      exact ⟨fun hev ↦ hq.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)),
        fun hodd ↦ hq.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))⟩

private lemma not_adj_of_edist_eq_of_isBipartiteWith {G : SimpleGraph V} {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {v₀ u v : V} (hv₀ : v₀ ∈ U) {r : ℕ}
    (hu : G.edist v₀ u = (r : ℕ∞)) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ¬ G.Adj u v := by
  obtain ⟨pu, hpu⟩ := exists_walk_of_edist_eq_coe hu
  obtain ⟨pv, hpv⟩ := exists_walk_of_edist_eq_coe hv
  intro hadj
  have hdisj : Disjoint U W := disjoint_coe.mp hUW.disjoint
  by_cases hr : Even r
  · have huU : u ∈ U := ((walk_parity_mem_parts hUW pu).1 hv₀).1 (hpu ▸ hr)
    have hvU : v ∈ U := ((walk_parity_mem_parts hUW pv).1 hv₀).1 (hpv ▸ hr)
    exact Finset.disjoint_left.mp hdisj hvU (hUW.mem_of_mem_adj huU hadj)
  · have hodd : Odd r := Nat.not_even_iff_odd.mp hr
    have huW : u ∈ W := ((walk_parity_mem_parts hUW pu).1 hv₀).2 (hpu ▸ hodd)
    have hvW : v ∈ W := ((walk_parity_mem_parts hUW pv).1 hv₀).2 (hpv ▸ hodd)
    exact Finset.disjoint_left.mp hdisj (hUW.symm.mem_of_mem_adj huW hadj) hvW

private lemma edist_neighbor_cases_of_isBipartiteWith {G : SimpleGraph V} {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {v₀ u v : V} (hv₀ : v₀ ∈ U) {r : ℕ}
    (hr : 1 ≤ r) (hu : G.edist v₀ u = (r : ℕ∞)) (hadj : G.Adj u v) :
    G.edist v₀ v = ((r - 1 : ℕ) : ℕ∞) ∨ G.edist v₀ v = ((r + 1 : ℕ) : ℕ∞) := by
  have hle1 : G.edist v₀ v ≤ (r : ℕ∞) + 1 :=
    G.edist_triangle.trans (by rw [hu, edist_eq_one_iff_adj.mpr hadj])
  have hne_top : G.edist v₀ v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist v₀ v = (s : ℕ∞) :=
    ⟨(G.edist v₀ v).toNat, (ENat.natCast_toNat hne_top).symm⟩
  have hle2 : (r : ℕ∞) ≤ (s : ℕ∞) + 1 :=
    hu.symm.trans_le (G.edist_triangle.trans (by rw [hs, edist_eq_one_iff_adj.mpr hadj.symm]))
  have hs1 : s ≤ r + 1 := by rw [hs] at hle1; exact_mod_cast hle1
  have hs2 : r ≤ s + 1 := by exact_mod_cast hle2
  have hsne : s ≠ r := fun hsr ↦
    not_adj_of_edist_eq_of_isBipartiteWith hUW hv₀ hu (hs.trans (by rw [hsr])) hadj
  rcases (by omega : s = r - 1 ∨ s = r + 1) with rfl | rfl
  · exact Or.inl hs
  · exact Or.inr hs

private lemma exists_parent_of_edist_eq {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∃ p : V, G.Adj v p ∧ G.edist v₀ p = ((r - 1 : ℕ) : ℕ∞) := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hv
  have hwnil : ¬ w.Nil := fun hnil ↦ by have := hnil.length_eq_zero; omega
  refine ⟨w.penultimate, (w.adj_penultimate hwnil).symm, le_antisymm ?_ ?_⟩
  · simpa [Walk.length_dropLast, hw] using (w.dropLast.edist_le : G.edist v₀ w.penultimate ≤ _)
  · have htri : (r : ℕ∞) ≤ G.edist v₀ w.penultimate + 1 :=
      hv.symm.trans_le
        (G.edist_triangle.trans (by rw [edist_eq_one_iff_adj.mpr (w.adj_penultimate hwnil)]))
    cases h : G.edist v₀ w.penultimate with
    | top => exact le_top
    | coe s =>
      rw [h] at htri
      have : r ≤ s + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : r - 1 ≤ s)

private noncomputable def bfsParent (G : SimpleGraph V) (v₀ v : V) : V := by
  classical
  exact if h : ∃ r : ℕ, 1 ≤ r ∧ G.edist v₀ v = (r : ℕ∞) then
    Classical.choose (exists_parent_of_edist_eq h.choose_spec.1 h.choose_spec.2)
  else v₀

private lemma bfsParent_spec {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    G.Adj v (bfsParent G v₀ v) ∧ G.edist v₀ (bfsParent G v₀ v) = ((r - 1 : ℕ) : ℕ∞) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ G.edist v₀ v = (m : ℕ∞) := ⟨r, hr, hv⟩
  have hdef : bfsParent G v₀ v =
      Classical.choose (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2) := by
    dsimp only [bfsParent]; split_ifs; rfl
  have heq : hex.choose = r := Nat.cast_injective (hex.choose_spec.2.symm.trans hv)
  rw [hdef]
  have hspec :=
    Classical.choose_spec (exists_parent_of_edist_eq hex.choose_spec.1 hex.choose_spec.2)
  exact ⟨hspec.1, hspec.2.trans (by rw [heq])⟩

private lemma iterate_bfsParent_edist {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ t : ℕ, t ≤ r → G.edist v₀ ((bfsParent G v₀)^[t] v) = ((r - t : ℕ) : ℕ∞)
  | 0, _ => by simpa using hv
  | t + 1, ht => by
    rw [Function.iterate_succ_apply']
    have hprev := iterate_bfsParent_edist hv t (by omega)
    simpa [show r - t - 1 = r - (t + 1) by omega] using
      (bfsParent_spec (by omega : 1 ≤ r - t) hprev).2

private lemma iterate_bfsParent_adj {G : SimpleGraph V} {v₀ v : V} {r t : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) (ht : t < r) :
    G.Adj ((bfsParent G v₀)^[t] v) ((bfsParent G v₀)^[t + 1] v) := by
  rw [Function.iterate_succ_apply']
  exact (bfsParent_spec (by omega : 1 ≤ r - t) (iterate_bfsParent_edist hv t (by omega))).1

private noncomputable def bfsTreeWalk {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ), t ≤ r → G.Walk ((bfsParent G v₀)^[t] v) v
  | 0, _ => .nil
  | t + 1, ht =>
    .cons (iterate_bfsParent_adj hv (by omega)).symm (bfsTreeWalk hv t (by omega))

private lemma bfsTreeWalk_length {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by rw [bfsTreeWalk, Walk.length_cons, bfsTreeWalk_length hv t (by omega)]

private lemma mem_bfsTreeWalk_support_iff {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r) (z : V),
      z ∈ (bfsTreeWalk hv t ht).support ↔ ∃ s ≤ t, z = (bfsParent G v₀)^[s] v
  | 0, _, z => by simp [bfsTreeWalk]
  | t + 1, ht, z => by
    simp only [bfsTreeWalk, Walk.support_cons, List.mem_cons,
      mem_bfsTreeWalk_support_iff hv t (by omega)]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨t + 1, le_rfl, rfl⟩
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨s, by omega, rfl⟩

private lemma bfsTreeWalk_isPath {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∀ (t : ℕ) (ht : t ≤ r), (bfsTreeWalk hv t ht).IsPath
  | 0, _ => .nil
  | t + 1, ht =>
    (bfsTreeWalk_isPath hv t (by omega)).cons fun hmem ↦ by
      obtain ⟨s, hs, heq⟩ := (mem_bfsTreeWalk_support_iff hv t (by omega) _).mp hmem
      have h1 := iterate_bfsParent_edist hv (t + 1) ht
      have h2 := iterate_bfsParent_edist hv s (by omega)
      rw [heq] at h1
      have : r - (t + 1) = r - s := Nat.cast_injective (h1.symm.trans h2)
      omega

/-- In a `{C_4, ..., C_{2ℓ}}`-free graph, any vertex at BFS distance `j + 1 ≤ ℓ` has at most one
neighbor at distance `j`. -/
private lemma unique_prev_layer_neighbor {G : SimpleGraph V} {v₀ w u₁ u₂ : V} {ℓ j : ℕ}
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (hj : j + 1 ≤ ℓ)
    (hw : G.edist v₀ w = ((j + 1 : ℕ) : ℕ∞))
    (hu₁ : G.edist v₀ u₁ = (j : ℕ∞)) (hu₂ : G.edist v₀ u₂ = (j : ℕ∞))
    (h1 : G.Adj w u₁) (h2 : G.Adj w u₂) : u₁ = u₂ := by
  classical
  by_contra hne
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    subst hj_eq
    exact hne ((edist_eq_zero_iff.mp hu₁).symm.trans (edist_eq_zero_iff.mp hu₂))
  let P_anc : ℕ → Prop := fun t ↦ (bfsParent G v₀)^[t] u₁ = (bfsParent G v₀)^[t] u₂
  have hPj : P_anc j := by
    have he1 := iterate_bfsParent_edist hu₁ j le_rfl
    have he2 := iterate_bfsParent_edist hu₂ j le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, edist_eq_zero_iff] at he1 he2
    exact he1.symm.trans he2
  set d : ℕ := Nat.find ⟨j, hPj⟩
  have hd_le : d ≤ j := Nat.find_min' ⟨j, hPj⟩ hPj
  have hd_eq : (bfsParent G v₀)^[d] u₁ = (bfsParent G v₀)^[d] u₂ := Nat.find_spec ⟨j, hPj⟩
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    rw [hd_zero] at hd_eq
    exact hne (by simpa using hd_eq)
  have hd_prev_ne : (bfsParent G v₀)^[d - 1] u₁ ≠ (bfsParent G v₀)^[d - 1] u₂ :=
    Nat.find_min ⟨j, hPj⟩ (by omega : d - 1 < d)
  set rstar : V := (bfsParent G v₀)^[d] u₁
  let P : G.Walk rstar u₂ := (bfsTreeWalk hu₂ d hd_le).copy hd_eq.symm rfl
  let Q : G.Walk rstar u₁ := (bfsTreeWalk hu₁ d hd_le).copy rfl rfl
  let R : G.Walk u₁ u₂ := Walk.cons h1.symm (Walk.cons h2 .nil)
  have hP_path : P.IsPath := (Walk.isPath_copy _ _ _).mpr (bfsTreeWalk_isPath hu₂ d hd_le)
  have hQ_path : Q.IsPath := (Walk.isPath_copy _ _ _).mpr (bfsTreeWalk_isPath hu₁ d hd_le)
  have hR_path : R.IsPath := by
    have h1path : (Walk.cons h2 Walk.nil).IsPath := Walk.IsPath.nil.cons (by simp [h2.ne])
    refine h1path.cons ?_
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    exact ⟨h1.symm.ne, hne⟩
  have hP_supp : ∀ z, z ∈ P.support ↔ ∃ s ≤ d, z = (bfsParent G v₀)^[s] u₂ := fun z ↦ by
    dsimp only [P]; rw [Walk.support_copy]; exact mem_bfsTreeWalk_support_iff hu₂ d hd_le z
  have hQ_supp : ∀ z, z ∈ Q.support ↔ ∃ s ≤ d, z = (bfsParent G v₀)^[s] u₁ := fun z ↦ by
    dsimp only [Q]; rw [Walk.support_copy]; exact mem_bfsTreeWalk_support_iff hu₁ d hd_le z
  have hPQ : ∀ z ∈ P.support, z ∈ Q.support → z = rstar := by
    intro z hzP hzQ
    obtain ⟨s₂, hs₂, rfl⟩ := (hP_supp z).mp hzP
    obtain ⟨s₁, hs₁, heq⟩ := (hQ_supp _).mp hzQ
    have hed1 := iterate_bfsParent_edist hu₁ s₁ (by omega)
    have hed2 := iterate_bfsParent_edist hu₂ s₂ (by omega)
    have hs_eq : s₁ = s₂ := by
      have : j - s₂ = j - s₁ := Nat.cast_injective (hed2.symm.trans (by rw [heq]; exact hed1))
      omega
    subst hs_eq
    rcases eq_or_lt_of_le hs₁ with rfl | hlt
    · exact hd_eq.symm
    · exfalso
      have hsum : (d - 1 - s₁) + s₁ = d - 1 := by omega
      have hcol_eq : (bfsParent G v₀)^[d - 1] u₂ = (bfsParent G v₀)^[d - 1] u₁ := by
        rw [← hsum, Function.iterate_add_apply, Function.iterate_add_apply]
        exact congrArg ((bfsParent G v₀)^[d - 1 - s₁]) heq
      exact hd_prev_ne hcol_eq.symm
  have hmeet : ∀ {x : V} (hx : G.edist v₀ x = (j : ℕ∞)) {z : V},
      (∃ s ≤ d, z = (bfsParent G v₀)^[s] x) → z ∈ R.support → z = x := by
    rintro x hx z ⟨s, hs, rfl⟩ hzR
    have hed := iterate_bfsParent_edist hx s (by omega)
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzR
    rcases hzR with hzu₁ | hzw | hzu₂
    · have : j - s = j := Nat.cast_injective (hed.symm.trans (hzu₁ ▸ hu₁))
      simp [show s = 0 by omega]
    · have : j - s = j + 1 := Nat.cast_injective (hed.symm.trans (hzw ▸ hw))
      omega
    · have : j - s = j := Nat.cast_injective (hed.symm.trans (hzu₂ ▸ hu₂))
      simp [show s = 0 by omega]
  have hcyc : ((Q.append R).append P.reverse).IsCycle :=
    hP_path.isCycle_append_append_reverse hQ_path hR_path (Ne.symm hne) hPQ
      (fun z hzP hzR ↦ hmeet hu₂ ((hP_supp z).mp hzP) hzR)
      (fun z hzQ hzR ↦ hmeet hu₁ ((hQ_supp z).mp hzQ) hzR)
  have hlen : ((Q.append R).append P.reverse).length = 2 * (d + 1) := by
    simp only [Walk.length_append, Walk.length_reverse, P, Q, R, Walk.length_copy,
      bfsTreeWalk_length, Walk.length_cons, Walk.length_nil]
    omega
  exact hfree (d + 1) (by omega) (by omega)
    ((cycleGraph_isContained_iff (by omega : 2 < 2 * (d + 1))).mpr ⟨rstar, _, hcyc, hlen⟩)

private lemma card_bfsLayer_succ_ge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V))
    {ℓ dU dW : ℕ} (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (hdegU : ∀ u ∈ U, dU ≤ (W.filter (G.Adj u)).card)
    (hdegW : ∀ w ∈ W, dW ≤ (U.filter (G.Adj w)).card)
    {v₀ : V} (hv₀ : v₀ ∈ U) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ) :
    let L : ℕ → Finset V := fun t ↦ Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)
    (if Even i then dU - 1 else dW - 1) * (L i).card ≤ (L (i + 1)).card := by
  classical
  intro L
  have hLeven : ∀ t, Even t → L t ⊆ U := fun t ht v hv ↦ by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_filter.mp hv).2
    exact ((walk_parity_mem_parts hUW p).1 hv₀).1 (hp ▸ ht)
  have hLodd : ∀ t, Odd t → L t ⊆ W := fun t ht v hv ↦ by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_filter.mp hv).2
    exact ((walk_parity_mem_parts hUW p).1 hv₀).2 (hp ▸ ht)
  have hprev_card : ∀ u ∈ L i, ((L (i - 1)).filter (G.Adj u)).card ≤ 1 := fun u hu ↦
    Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
      unique_prev_layer_neighbor hfree (by omega)
        ((show (i - 1) + 1 = i by omega).symm ▸ (mem_filter.mp hu).2)
        (mem_filter.mp (mem_filter.mp hp₁).1).2 (mem_filter.mp (mem_filter.mp hp₂).1).2
        (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2
  have hnext_card : ∀ u ∈ L i,
      (if Even i then dU - 1 else dW - 1) ≤ ((L (i + 1)).filter (G.Adj u)).card := by
    intro u hu
    have hprev1 := hprev_card u hu
    have hsplit : ∀ S : Finset V, S.filter (G.Adj u) ⊆
        (L (i - 1)).filter (G.Adj u) ∪ (L (i + 1)).filter (G.Adj u) := fun S w hw ↦ by
      have hadj : G.Adj u w := (mem_filter.mp hw).2
      rcases edist_neighbor_cases_of_isBipartiteWith hUW hv₀ hi1 (mem_filter.mp hu).2 hadj with
        h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hadj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2⟩, hadj⟩)
    have hunion := card_union_le ((L (i - 1)).filter (G.Adj u)) ((L (i + 1)).filter (G.Adj u))
    split_ifs with hev
    · have hdeg := hdegU u (hLeven i hev hu)
      have hsub := card_le_card (hsplit W); omega
    · have hdeg := hdegW u (hLodd i (Nat.not_even_iff_odd.mp hev) hu)
      have hsub := card_le_card (hsplit U); omega
  have hdisj_children : (L i : Set V).PairwiseDisjoint fun u ↦ (L (i + 1)).filter (G.Adj u) :=
    fun u₁ hu₁ u₂ hu₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne <|
      unique_prev_layer_neighbor hfree hiℓ (mem_filter.mp (mem_filter.mp hw₁).1).2
        (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2
        (mem_filter.mp hw₁).2.symm (mem_filter.mp hw₂).2.symm
  have hbiUnion_sub : (L i).biUnion (fun u ↦ (L (i + 1)).filter (G.Adj u)) ⊆ L (i + 1) := by
    intro w hw; obtain ⟨_, _, hwu⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hwu).1
  calc (if Even i then dU - 1 else dW - 1) * (L i).card
      = ∑ _u ∈ L i, (if Even i then dU - 1 else dW - 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ L i, ((L (i + 1)).filter (G.Adj u)).card := Finset.sum_le_sum hnext_card
    _ = ((L i).biUnion (fun u ↦ (L (i + 1)).filter (G.Adj u))).card :=
          (Finset.card_biUnion hdisj_children).symm
    _ ≤ (L (i + 1)).card := card_le_card hbiUnion_sub

private lemma card_bfsLayer_ge_pow [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V))
    {ℓ dU dW : ℕ} (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (hdegU : ∀ u ∈ U, dU ≤ (W.filter (G.Adj u)).card)
    (hdegW : ∀ w ∈ W, dW ≤ (U.filter (G.Adj w)).card)
    {v₀ : V} (hv₀ : v₀ ∈ U) :
    ∀ t : ℕ, 1 ≤ t → t ≤ ℓ →
      dU * (dW - 1) ^ (t / 2) * (dU - 1) ^ ((t - 1) / 2) ≤
        (Finset.univ.filter fun v ↦ G.edist v₀ v = (t : ℕ∞)).card := by
  classical
  intro t ht1 htℓ
  induction t with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.zero_add, Nat.reduceDiv, Nat.sub_self, Nat.zero_div, pow_zero, mul_one]
      refine (hdegU v₀ hv₀).trans (card_le_card fun w hw ↦ ?_)
      exact mem_filter.mpr ⟨mem_univ _, edist_eq_one_iff_adj.mpr (mem_filter.mp hw).2⟩
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hih := ih hm1 (by omega)
      have hstep := card_bfsLayer_succ_ge hUW hfree hdegU hdegW hv₀ hm1 htℓ
      dsimp only at hstep
      by_cases hme : Even m
      · obtain ⟨k, rfl⟩ := hme
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨k, rfl⟩)] at hstep
        rw [show (k + k + 1) / 2 = k by omega, show (k + k + 1 - 1) / 2 = k by omega]
        rw [show (k + k) / 2 = k by omega, show (k + k - 1) / 2 = k - 1 by omega] at hih
        calc dU * (dW - 1) ^ k * (dU - 1) ^ k
            = (dU - 1) * (dU * (dW - 1) ^ k * (dU - 1) ^ (k - 1)) := by
                have hpow : (dU - 1) ^ k = (dU - 1) * (dU - 1) ^ (k - 1) := by
                  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
                rw [hpow]; ring
          _ ≤ (dU - 1) * (Finset.univ.filter fun v ↦ G.edist v₀ v = ((k + k : ℕ) : ℕ∞)).card :=
                Nat.mul_le_mul_left _ hih
          _ ≤ (Finset.univ.filter fun v ↦ G.edist v₀ v = ((k + k + 1 : ℕ) : ℕ∞)).card := hstep
      · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hme
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hme h)] at hstep
        rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1 - 1) / 2 = k by omega]
        rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega] at hih
        calc dU * (dW - 1) ^ (k + 1) * (dU - 1) ^ k
            = (dW - 1) * (dU * (dW - 1) ^ k * (dU - 1) ^ k) := by rw [pow_succ']; ring
          _ ≤ (dW - 1) * (Finset.univ.filter fun v ↦ G.edist v₀ v = ((2 * k + 1 : ℕ) : ℕ∞)).card :=
                Nat.mul_le_mul_left _ hih
          _ ≤ (Finset.univ.filter fun v ↦ G.edist v₀ v = ((2 * k + 1 + 1 : ℕ) : ℕ∞)).card := hstep

private lemma div_sub_one_ge_div_four_exact {e n : ℕ} (hn : 0 < n) (he : 2 * n < e) :
    (e : ℝ) / (4 * (n : ℝ)) ≤ (((e - 1) / (2 * n) : ℕ) : ℝ) := by
  set q : ℕ := (e - 1) / (2 * n)
  have hq1 : 1 ≤ q := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have he_le : e ≤ (q + 1) * (2 * n) := by
    have hmod : 2 * n * q + (e - 1) % (2 * n) = e - 1 := Nat.div_add_mod (e - 1) (2 * n)
    have hlt := Nat.mod_lt (e - 1) (by omega : 0 < 2 * n)
    have hmul : (q + 1) * (2 * n) = 2 * n * q + 2 * n := by ring
    omega
  have he_le4 : e ≤ q * (4 * n) := by nlinarith
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))).mpr (by exact_mod_cast he_le4)

private lemma nat_le_pow_rpow_odd {e u w k : ℕ} (hu : 0 < u) (hw : 0 < w)
    (he_u : 2 * u < e) (he_w : 2 * w < e)
    (hbound : ((e - 1) / (2 * u) + 1) * ((e - 1) / (2 * w)) ^ k * ((e - 1) / (2 * u)) ^ k ≤ w) :
    (e : ℝ) ≤ 4 * (((u : ℝ) * (w : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)))) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have h1 := div_sub_one_ge_div_four_exact hu he_u
  have h2 := div_sub_one_ge_div_four_exact hw he_w
  have h1' : (e : ℝ) / (4 * (u : ℝ)) ≤ (((e - 1) / (2 * u) + 1 : ℕ) : ℝ) :=
    h1.trans (by exact_mod_cast Nat.le_succ _)
  have hpowR : ((e : ℝ) / (4 * (u : ℝ))) * ((e : ℝ) / (4 * (w : ℝ))) ^ k *
      ((e : ℝ) / (4 * (u : ℝ))) ^ k ≤ (w : ℝ) := by
    have hbdR : ((((e - 1) / (2 * u) + 1 : ℕ) : ℝ) * (((e - 1) / (2 * w) : ℕ) : ℝ) ^ k *
        (((e - 1) / (2 * u) : ℕ) : ℝ) ^ k) ≤ (w : ℝ) := by exact_mod_cast hbound
    exact le_trans (by gcongr) hbdR
  have halg : ((e : ℝ) / 4) ^ (2 * k + 1) ≤ ((u : ℝ) * (w : ℝ)) ^ (k + 1) := by
    have hprod := mul_le_mul_of_nonneg_right hpowR
      (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ (k + 1) * (w : ℝ) ^ k)
    have hlhs : (((e : ℝ) / (4 * (u : ℝ))) * ((e : ℝ) / (4 * (w : ℝ))) ^ k *
        ((e : ℝ) / (4 * (u : ℝ))) ^ k) * ((u : ℝ) ^ (k + 1) * (w : ℝ) ^ k) =
        ((e : ℝ) / 4) ^ (2 * k + 1) := by
      have ha : (e : ℝ) / (4 * (u : ℝ)) * (u : ℝ) = (e : ℝ) / 4 := by field_simp [hu_pos.ne']
      have hb : ((e : ℝ) / (4 * (w : ℝ))) ^ k * (w : ℝ) ^ k = ((e : ℝ) / 4) ^ k := by
        rw [← mul_pow]; exact congrArg (· ^ k) (by field_simp [hw_pos.ne'])
      have hc : ((e : ℝ) / (4 * (u : ℝ))) ^ k * (u : ℝ) ^ k = ((e : ℝ) / 4) ^ k := by
        rw [← mul_pow]; exact congrArg (· ^ k) (by field_simp [hu_pos.ne'])
      calc (((e : ℝ) / (4 * (u : ℝ))) * ((e : ℝ) / (4 * (w : ℝ))) ^ k *
              ((e : ℝ) / (4 * (u : ℝ))) ^ k) * ((u : ℝ) ^ (k + 1) * (w : ℝ) ^ k)
          = ((e : ℝ) / (4 * (u : ℝ)) * (u : ℝ)) *
              (((e : ℝ) / (4 * (w : ℝ))) ^ k * (w : ℝ) ^ k) *
              (((e : ℝ) / (4 * (u : ℝ))) ^ k * (u : ℝ) ^ k) := by rw [pow_succ']; ring
        _ = ((e : ℝ) / 4) * ((e : ℝ) / 4) ^ k * ((e : ℝ) / 4) ^ k := by rw [ha, hb, hc]
        _ = ((e : ℝ) / 4) ^ (2 * k + 1) := by rw [pow_succ', two_mul, pow_add]; ring
    have hrhs : (w : ℝ) * ((u : ℝ) ^ (k + 1) * (w : ℝ) ^ k) =
        ((u : ℝ) * (w : ℝ)) ^ (k + 1) := by rw [mul_pow, pow_succ']; ring
    linarith
  have hℓ_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) halg
    (by positivity : (0 : ℝ) ≤ 1 / ((2 * k + 1 : ℕ) : ℝ))
  rw [← Real.rpow_natCast ((e : ℝ) / 4) (2 * k + 1), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hℓ_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast ((u : ℝ) * (w : ℝ)) (k + 1), ← Real.rpow_mul (by positivity)] at hrpow
  have hexp : ((k + 1 : ℕ) : ℝ) * (1 / ((2 * k + 1 : ℕ) : ℝ)) =
      (1 : ℝ) / 2 + 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [show (2 : ℝ) * (k : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hexp] at hrpow; linarith

private lemma nat_le_pow_rpow_even {e u w k : ℕ} (hk : 1 ≤ k) (hu : 0 < u) (hw : 0 < w)
    (he_u : 2 * u < e) (he_w : 2 * w < e)
    (hbound : ((e - 1) / (2 * u) + 1) * ((e - 1) / (2 * w)) ^ k *
      ((e - 1) / (2 * u)) ^ (k - 1) ≤ u) :
    (e : ℝ) ≤ 4 * (((u : ℝ) * (w : ℝ)) ^ ((1 : ℝ) / 2) *
      (u : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ))) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have h1 := div_sub_one_ge_div_four_exact hu he_u
  have h2 := div_sub_one_ge_div_four_exact hw he_w
  have h1' : (e : ℝ) / (4 * (u : ℝ)) ≤ (((e - 1) / (2 * u) + 1 : ℕ) : ℝ) :=
    h1.trans (by exact_mod_cast Nat.le_succ _)
  have hpowR : ((e : ℝ) / (4 * (u : ℝ))) * ((e : ℝ) / (4 * (w : ℝ))) ^ k *
      ((e : ℝ) / (4 * (u : ℝ))) ^ (k - 1) ≤ (u : ℝ) := by
    have hbdR : ((((e - 1) / (2 * u) + 1 : ℕ) : ℝ) * (((e - 1) / (2 * w) : ℕ) : ℝ) ^ k *
        (((e - 1) / (2 * u) : ℕ) : ℝ) ^ (k - 1)) ≤ (u : ℝ) := by exact_mod_cast hbound
    exact le_trans (by gcongr) hbdR
  have halg : ((e : ℝ) / 4) ^ (2 * k) ≤ ((u : ℝ) * (w : ℝ)) ^ k * (u : ℝ) := by
    have hprod := mul_le_mul_of_nonneg_right hpowR
      (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ k * (w : ℝ) ^ k)
    have hlhs : (((e : ℝ) / (4 * (u : ℝ))) * ((e : ℝ) / (4 * (w : ℝ))) ^ k *
        ((e : ℝ) / (4 * (u : ℝ))) ^ (k - 1)) * ((u : ℝ) ^ k * (w : ℝ) ^ k) =
        ((e : ℝ) / 4) ^ (2 * k) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hxu : (u : ℝ) ^ k = (u : ℝ) * (u : ℝ) ^ (k - 1) := by
        conv_lhs => rw [hk_eq, pow_succ']
      have ha : (e : ℝ) / (4 * (u : ℝ)) * (u : ℝ) = (e : ℝ) / 4 := by field_simp [hu_pos.ne']
      have hb : ((e : ℝ) / (4 * (w : ℝ))) ^ k * (w : ℝ) ^ k = ((e : ℝ) / 4) ^ k := by
        rw [← mul_pow]; exact congrArg (· ^ k) (by field_simp [hw_pos.ne'])
      have hc : ((e : ℝ) / (4 * (u : ℝ))) ^ (k - 1) * (u : ℝ) ^ (k - 1) =
          ((e : ℝ) / 4) ^ (k - 1) := by
        rw [← mul_pow]; exact congrArg (· ^ (k - 1)) (by field_simp [hu_pos.ne'])
      calc (((e : ℝ) / (4 * (u : ℝ))) * ((e : ℝ) / (4 * (w : ℝ))) ^ k *
              ((e : ℝ) / (4 * (u : ℝ))) ^ (k - 1)) * ((u : ℝ) ^ k * (w : ℝ) ^ k)
          = ((e : ℝ) / (4 * (u : ℝ)) * (u : ℝ)) *
              (((e : ℝ) / (4 * (w : ℝ))) ^ k * (w : ℝ) ^ k) *
              (((e : ℝ) / (4 * (u : ℝ))) ^ (k - 1) * (u : ℝ) ^ (k - 1)) := by rw [hxu]; ring
        _ = ((e : ℝ) / 4) * ((e : ℝ) / 4) ^ k * ((e : ℝ) / 4) ^ (k - 1) := by rw [ha, hb, hc]
        _ = ((e : ℝ) / 4) ^ (2 * k) := by
            have h1e : ((e : ℝ) / 4) ^ k = ((e : ℝ) / 4) * ((e : ℝ) / 4) ^ (k - 1) := by
              conv_lhs => rw [hk_eq, pow_succ']
            rw [two_mul, pow_add]; conv_rhs => arg 1; rw [h1e]
            ring
    have hrhs : (u : ℝ) * ((u : ℝ) ^ k * (w : ℝ) ^ k) =
        ((u : ℝ) * (w : ℝ)) ^ k * (u : ℝ) := by rw [mul_pow]; ring
    linarith
  have hℓ_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) halg
    (by positivity : (0 : ℝ) ≤ 1 / ((2 * k : ℕ) : ℝ))
  rw [← Real.rpow_natCast ((e : ℝ) / 4) (2 * k), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hℓ_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((u : ℝ) * (w : ℝ)) k, ← Real.rpow_mul (by positivity)] at hrpow
  have hexp : (k : ℝ) * (1 / ((2 * k : ℕ) : ℝ)) = (1 : ℝ) / 2 := by
    push_cast; field_simp [show (k : ℝ) ≠ 0 by positivity]
  rw [hexp] at hrpow; linarith

/-- **Naor–Verstraëte (2005) asymmetric high-girth bipartite Zarankiewicz bound**:
for `ℓ ≥ 2` and a finite bipartite graph `G` with parts `U, W` containing no even cycle
`cycleGraph (2 * k)` for `2 ≤ k ≤ ℓ`:
* if `Odd ℓ`, then
  `(G.edgeFinset.card : ℝ) ≤ 4 * (((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * ℓ)) +
    W.card + U.card)`;
* if `Even ℓ`, then
  `(G.edgeFinset.card : ℝ) ≤ 4 * (((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2) *
    (U.card : ℝ) ^ (1 / (ℓ : ℝ)) + W.card + U.card)`. -/
theorem card_edgeFinset_le_of_isBipartiteWith_free_evenCycles
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) :
    (Odd ℓ →
      (G.edgeFinset.card : ℝ) ≤
        4 * (((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) +
          (W.card : ℝ) + (U.card : ℝ))) ∧
    (Even ℓ →
      (G.edgeFinset.card : ℝ) ≤
        4 * (((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2) * (U.card : ℝ) ^ (1 / (ℓ : ℝ)) +
          (W.card : ℝ) + (U.card : ℝ))) := by
  classical
  have hpos_of_gt : 2 * U.card < G.edgeFinset.card → 2 * W.card < G.edgeFinset.card →
      0 < U.card ∧ 0 < W.card := fun h1 h2 ↦
    ⟨by by_contra h0
        have := card_edgeFinset_eq_zero_of_left_empty hUW (Finset.card_eq_zero.mp (by omega))
        omega,
     by by_contra h0
        have := card_edgeFinset_eq_zero_of_right_empty hUW (Finset.card_eq_zero.mp (by omega))
        omega⟩
  have hpeel : 2 * U.card < G.edgeFinset.card → 2 * W.card < G.edgeFinset.card →
      (Odd ℓ →
        ((G.edgeFinset.card - 1) / (2 * U.card) + 1) *
          ((G.edgeFinset.card - 1) / (2 * W.card)) ^ (ℓ / 2) *
          ((G.edgeFinset.card - 1) / (2 * U.card)) ^ ((ℓ - 1) / 2) ≤ W.card) ∧
      (Even ℓ →
        ((G.edgeFinset.card - 1) / (2 * U.card) + 1) *
          ((G.edgeFinset.card - 1) / (2 * W.card)) ^ (ℓ / 2) *
          ((G.edgeFinset.card - 1) / (2 * U.card)) ^ ((ℓ - 1) / 2) ≤ U.card) := by
    intro h2U h2W
    set a : ℕ := (G.edgeFinset.card - 1) / (2 * U.card)
    set b : ℕ := (G.edgeFinset.card - 1) / (2 * W.card)
    have hstrict : a * U.card + b * W.card < G.edgeFinset.card := by
      have h1 : 2 * (a * U.card) ≤ G.edgeFinset.card - 1 :=
        (show 2 * (a * U.card) = a * (2 * U.card) by ring).trans_le
          (Nat.div_mul_le_self (G.edgeFinset.card - 1) (2 * U.card))
      have h2 : 2 * (b * W.card) ≤ G.edgeFinset.card - 1 :=
        (show 2 * (b * W.card) = b * (2 * W.card) by ring).trans_le
          (Nat.div_mul_le_self (G.edgeFinset.card - 1) (2 * W.card))
      omega
    obtain ⟨U', hU'U, W', hW'W, ⟨v₀, hv₀⟩, _, hdegU', hdegW'⟩ :=
      exists_subset_bipartite_minDegree_ge hUW hstrict
    let H : SimpleGraph (U' ∪ W' : Finset V) := G.induce ((U' ∪ W' : Finset V) : Set V)
    let A : Finset (U' ∪ W' : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ U'
    let B : Finset (U' ∪ W' : Finset V) := Finset.univ.filter fun x ↦ x.val ∈ W'
    have hdisjUW : Disjoint U W := disjoint_coe.mp hUW.disjoint
    have hH_bip : H.IsBipartiteWith (A : Set _) (B : Set _) := by
      refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun x y hadj ↦ ?_⟩
      · simp only [A, B, mem_coe, mem_filter, mem_univ, true_and] at hxA hxB
        exact Finset.disjoint_left.mp (hdisjUW.mono hU'U hW'W) hxA hxB
      · rcases hUW.mem_of_adj hadj with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
        · exact Or.inl ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            (mem_union.mp x.property).resolve_right fun hxW ↦
              Finset.disjoint_left.mp hdisjUW hxU (hW'W hxW)⟩),
            mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            (mem_union.mp y.property).resolve_left fun hyU ↦
              Finset.disjoint_left.mp hdisjUW (hU'U hyU) hyW⟩)⟩
        · exact Or.inr ⟨mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            (mem_union.mp x.property).resolve_left fun hxU ↦
              Finset.disjoint_left.mp hdisjUW (hU'U hxU) hxW⟩),
            mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            (mem_union.mp y.property).resolve_right fun hyW ↦
              Finset.disjoint_left.mp hdisjUW hyU (hW'W hyW)⟩)⟩
    have hH_free : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free H :=
      fun k hk1 hk2 ⟨f⟩ ↦ hfree k hk1 hk2 ⟨(Copy.induce G ((U' ∪ W' : Finset V) : Set V)).comp f⟩
    have hdegA : ∀ u ∈ A, a + 1 ≤ (B.filter (H.Adj u)).card := fun u hu ↦ by
      have hcard_eq : (W'.filter (G.Adj u.val)).card = (B.filter (H.Adj u)).card :=
        card_bij (fun w hw ↦ ⟨w, mem_union_right U' (mem_filter.mp hw).1⟩)
          (fun w hw ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).1⟩,
            (mem_filter.mp hw).2⟩) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w hw ↦ ⟨w.val, mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).2,
            (mem_filter.mp hw).2⟩, Subtype.ext rfl⟩)
      exact hcard_eq ▸ hdegU' u.val (mem_filter.mp hu).2
    have hdegB : ∀ w ∈ B, b + 1 ≤ (A.filter (H.Adj w)).card := fun w hw ↦ by
      have hcard_eq : (U'.filter (G.Adj w.val)).card = (A.filter (H.Adj w)).card :=
        card_bij (fun u hu ↦ ⟨u, mem_union_left W' (mem_filter.mp hu).1⟩)
          (fun u hu ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).1⟩,
            (mem_filter.mp hu).2⟩) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun u hu ↦ ⟨u.val, mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).2,
            (mem_filter.mp hu).2⟩, Subtype.ext rfl⟩)
      exact hcard_eq ▸ hdegW' w.val (mem_filter.mp hw).2
    let v₀' : (U' ∪ W' : Finset V) := ⟨v₀, mem_union_left W' hv₀⟩
    have hv₀A : v₀' ∈ A := mem_filter.mpr ⟨mem_univ _, hv₀⟩
    have hlayer := card_bfsLayer_ge_pow hH_bip hH_free hdegA hdegB hv₀A ℓ (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at hlayer
    have hA_card : A.card = U'.card := card_bij (fun x _ ↦ x.val)
      (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, mem_union_left W' hu⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
    have hB_card : B.card = W'.card := card_bij (fun x _ ↦ x.val)
      (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, mem_union_right U' hw⟩, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩)
    refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
    · have hsubB : (Finset.univ.filter fun v ↦ H.edist v₀' v = (ℓ : ℕ∞)) ⊆ B := fun v hv ↦ by
        obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_filter.mp hv).2
        exact ((walk_parity_mem_parts hH_bip p).1 hv₀A).2 (hp ▸ hodd)
      exact hlayer.trans ((card_le_card hsubB).trans (hB_card ▸ card_le_card hW'W))
    · have hsubA : (Finset.univ.filter fun v ↦ H.edist v₀' v = (ℓ : ℕ∞)) ⊆ A := fun v hv ↦ by
        obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_filter.mp hv).2
        exact ((walk_parity_mem_parts hH_bip p).1 hv₀A).1 (hp ▸ heven)
      exact hlayer.trans ((card_le_card hsubA).trans (hA_card ▸ card_le_card hU'U))
  have hUnn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hWnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  constructor
  · intro hodd
    by_cases hsmall : G.edgeFinset.card ≤ 2 * U.card ∨ G.edgeFinset.card ≤ 2 * W.card
    · have hrpow_nn : 0 ≤ ((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) := by
        positivity
      rcases hsmall with h1 | h2
      · have : (G.edgeFinset.card : ℝ) ≤ 2 * (U.card : ℝ) := by exact_mod_cast h1
        linarith
      · have : (G.edgeFinset.card : ℝ) ≤ 2 * (W.card : ℝ) := by exact_mod_cast h2
        linarith
    · push Not at hsmall
      obtain ⟨h2U, h2W⟩ := hsmall
      obtain ⟨hUpos, hWpos⟩ := hpos_of_gt h2U h2W
      obtain ⟨hbd_odd, _⟩ := hpeel h2U h2W
      obtain ⟨k, rfl⟩ := hodd
      have hbd := hbd_odd ⟨k, rfl⟩
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega] at hbd
      have hmain := nat_le_pow_rpow_odd hUpos hWpos h2U h2W hbd
      linarith
  · intro heven
    by_cases hsmall : G.edgeFinset.card ≤ 2 * U.card ∨ G.edgeFinset.card ≤ 2 * W.card
    · have hrpow_nn : 0 ≤ ((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2) *
          (U.card : ℝ) ^ (1 / (ℓ : ℝ)) := by positivity
      rcases hsmall with h1 | h2
      · have : (G.edgeFinset.card : ℝ) ≤ 2 * (U.card : ℝ) := by exact_mod_cast h1
        linarith
      · have : (G.edgeFinset.card : ℝ) ≤ 2 * (W.card : ℝ) := by exact_mod_cast h2
        linarith
    · push Not at hsmall
      obtain ⟨h2U, h2W⟩ := hsmall
      obtain ⟨hUpos, hWpos⟩ := hpos_of_gt h2U h2W
      obtain ⟨_, hbd_even⟩ := hpeel h2U h2W
      obtain ⟨k, hℓeq⟩ := heven
      have hℓ_eq : ℓ = 2 * k := by omega
      subst hℓ_eq
      have hbd := hbd_even ⟨k, by omega⟩
      rw [show (2 * k) / 2 = k by omega, show (2 * k - 1) / 2 = k - 1 by omega] at hbd
      have hmain := nat_le_pow_rpow_even (by omega) hUpos hWpos h2U h2W hbd
      linarith

/-- Unified Naor–Verstraëte (2005) bound when `1 ≤ U.card` and `U.card ≤ W.card`:
for every `ℓ ≥ 2` (odd or even) and every `{C_4, ..., C_{2ℓ}}`-free bipartite graph `G`
with parts `U, W`,
`e(G) ≤ 4 * ((|U| * |W|)^(1/2 + 1/(2ℓ)) + |W| + |U|)`. -/
theorem card_edgeFinset_le_of_isBipartiteWith_free_evenCycles_of_le
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (hU1 : 1 ≤ U.card) (hUW_le : U.card ≤ W.card) :
    (G.edgeFinset.card : ℝ) ≤
      4 * (((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) +
        (W.card : ℝ) + (U.card : ℝ)) := by
  have hmain := card_edgeFinset_le_of_isBipartiteWith_free_evenCycles hUW hℓ hfree
  by_cases hodd : Odd ℓ
  · exact hmain.1 hodd
  · have hbd := hmain.2 (Nat.not_odd_iff_even.mp hodd)
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
    have hsq : (U.card : ℝ) ^ (2 : ℕ) ≤ (U.card : ℝ) * (W.card : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hUW_le) hUpos.le
    have hr1 : (U.card : ℝ) ^ (1 / (ℓ : ℝ)) ≤
        ((U.card : ℝ) * (W.card : ℝ)) ^ (1 / (2 * (ℓ : ℝ))) := by
      have hr := Real.rpow_le_rpow (by positivity) hsq
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (ℓ : ℝ)))
      rwa [← Real.rpow_natCast (U.card : ℝ) 2, ← Real.rpow_mul hUpos.le,
        show ((2 : ℕ) : ℝ) * (1 / (2 * (ℓ : ℝ))) = 1 / (ℓ : ℝ) by
          push_cast; field_simp [hℓ_ne]] at hr
    have hterm : ((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2) * (U.card : ℝ) ^ (1 / (ℓ : ℝ)) ≤
        ((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) := by
      rw [Real.rpow_add (mul_pos hUpos hWpos)]
      exact mul_le_mul_of_nonneg_left hr1 (by positivity)
    linarith

/-- Small-part linear specialization of Naor–Verstraëte (2005):
if `1 ≤ U.card`, `1 ≤ W.card`, and `|U| ≤ |W|^((ℓ - 1) / (ℓ + 1))`, then every
`{C_4, ..., C_{2ℓ}}`-free bipartite graph `G` with parts `U, W` satisfies
`e(G) ≤ 12 * |W|`. -/
theorem card_edgeFinset_le_twelve_mul_of_rpow_le
    {G : SimpleGraph V} [Fintype G.edgeSet] {U W : Finset V}
    (hUW : G.IsBipartiteWith (U : Set V) (W : Set V)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (hU1 : 1 ≤ U.card) (hW1 : 1 ≤ W.card)
    (hrpow : (U.card : ℝ) ≤ (W.card : ℝ) ^ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1))) :
    (G.edgeFinset.card : ℝ) ≤ 12 * (W.card : ℝ) := by
  have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW1
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by linarith
  have hexp_le1 : ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hUW_leR : (U.card : ℝ) ≤ (W.card : ℝ) :=
    hrpow.trans ((Real.rpow_le_rpow_of_exponent_le hW_ge1 hexp_le1).trans (by rw [Real.rpow_one]))
  have hbd := card_edgeFinset_le_of_isBipartiteWith_free_evenCycles_of_le hUW hℓ hfree hU1
    (by exact_mod_cast hUW_leR)
  have hprod : (U.card : ℝ) * (W.card : ℝ) ≤ (W.card : ℝ) ^ (2 * (ℓ : ℝ) / ((ℓ : ℝ) + 1)) := by
    calc (U.card : ℝ) * (W.card : ℝ)
        ≤ (W.card : ℝ) ^ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hrpow hW_pos.le
      _ = (W.card : ℝ) ^ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) * (W.card : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (W.card : ℝ) ^ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1) + 1) :=
            (Real.rpow_add hW_pos _ _).symm
      _ = (W.card : ℝ) ^ (2 * (ℓ : ℝ) / ((ℓ : ℝ) + 1)) := by
            congr 1; field_simp [show (ℓ : ℝ) + 1 ≠ 0 by linarith]; ring
  have hpow_le : ((U.card * W.card : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) ≤ (W.card : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hprod
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ)))
    rw [← Real.rpow_mul hW_pos.le] at hr
    have hexp_eq : 2 * (ℓ : ℝ) / ((ℓ : ℝ) + 1) * ((1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ))) = 1 := by
      field_simp [show (ℓ : ℝ) + 1 ≠ 0 by linarith, show (ℓ : ℝ) ≠ 0 by linarith]
    rwa [hexp_eq, Real.rpow_one] at hr
  linarith

end NaorVerstraeteGirth

/-! ### Part 2: Füredi–Naor–Verstraëte (2006) `{C_4, C_6}`-free subgraph theorem -/

section FurediNaorVerstraete

variable {V : Type*}

private lemma copy_cycleGraph_six_of_vertices {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hnd : ([v₀, v₁, v₂, v₃, v₄, v₅] : List V).Nodup)
    (e0 : G.Adj v₀ v₁) (e1 : G.Adj v₁ v₂) (e2 : G.Adj v₂ v₃)
    (e3 : G.Adj v₃ v₄) (e4 : G.Adj v₄ v₅) (e5 : G.Adj v₅ v₀) :
    cycleGraph 6 ⊑ G := by
  let f : Fin 6 → V
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
  have hfin : ∀ i j : Fin 6, (cycleGraph 6).Adj i j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨ (i = 5 ∧ j = 0) ∨ (i = 0 ∧ j = 5) := by decide
  have hf_get : ∀ i : Fin 6, f i = [v₀, v₁, v₂, v₃, v₄, v₅][i.val] := by
    intro i; fin_cases i <;> rfl
  refine ⟨{ toHom := ⟨f, ?_⟩, injective' := fun i j hij ↦ ?_ }⟩
  · intro i j hij
    rcases hfin i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e0
    · exact e0.symm
    · exact e1
    · exact e1.symm
    · exact e2
    · exact e2.symm
    · exact e3
    · exact e3.symm
    · exact e4
    · exact e4.symm
    · exact e5
    · exact e5.symm
  · change f i = f j at hij
    rw [hf_get i, hf_get j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

private def IsFourCycleQuad (G : SimpleGraph V) (a a' b b' : V) : Prop :=
  a ≠ a' ∧ b ≠ b' ∧ G.Adj a b ∧ G.Adj a b' ∧ G.Adj a' b ∧ G.Adj a' b'

private lemma eq_or_eq_of_shared_edge_fourCycle {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (hC6 : (cycleGraph 6).Free G)
    {a b a₁ b₁ a₂ b₂ : V}
    (h1 : IsFourCycleQuad G a a₁ b b₁) (h2 : IsFourCycleQuad G a a₂ b b₂) :
    a₁ = a₂ ∨ b₁ = b₂ := by
  by_contra hne; push Not at hne; obtain ⟨ha₁₂, hb₁₂⟩ := hne
  have hstep : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
  have hc_ab : c a ≠ c b := c.valid h1.2.2.1
  have hc_a₁ : c a₁ = c a := hstep _ _ _ (c.valid h1.2.2.2.2.1) (c.valid h1.2.2.1.symm)
  have hc_a₂ : c a₂ = c a := hstep _ _ _ (c.valid h2.2.2.2.2.1) (c.valid h2.2.2.1.symm)
  have hc_b₁ : c b₁ = c b := hstep _ _ _ (c.valid h1.2.2.2.1.symm) (c.valid h1.2.2.1)
  have hc_b₂ : c b₂ = c b := hstep _ _ _ (c.valid h2.2.2.2.1.symm) (c.valid h2.2.2.1)
  have hne_col : ∀ x y : V, c x = c a → c y = c b → x ≠ y := fun x y hx hy h ↦
    hc_ab (hx.symm.trans ((congrArg c h).trans hy))
  have hnd : ([a, b₁, a₁, b, a₂, b₂] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hne_col a b₁ rfl hc_b₁, h1.1, hne_col a b rfl rfl, h2.1, hne_col a b₂ rfl hc_b₂⟩,
      ⟨(hne_col a₁ b₁ hc_a₁ hc_b₁).symm, h1.2.1.symm, (hne_col a₂ b₁ hc_a₂ hc_b₁).symm, hb₁₂⟩,
      ⟨hne_col a₁ b hc_a₁ rfl, ha₁₂, hne_col a₁ b₂ hc_a₁ hc_b₂⟩,
      ⟨(hne_col a₂ b hc_a₂ rfl).symm, h2.2.1⟩, hne_col a₂ b₂ hc_a₂ hc_b₂⟩
  exact hC6 (copy_cycleGraph_six_of_vertices hnd
    h1.2.2.2.1 h1.2.2.2.2.2.symm h1.2.2.2.2.1 h2.2.2.2.2.1.symm h2.2.2.2.2.2 h2.2.2.2.1.symm)

private lemma no_cross_k23_k32 {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (hC6 : (cycleGraph 6).Free G)
    {a b a₁ a₂ b₁ b₂ : V}
    (h1 : IsFourCycleQuad G a a₁ b b₁)
    (h2 : IsFourCycleQuad G a a₁ b b₂) (hb₁₂ : b₁ ≠ b₂)
    (h3 : IsFourCycleQuad G a a₂ b b₁) (ha₁₂ : a₁ ≠ a₂) : False := by
  have hstep : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
  have hc_ab : c a ≠ c b := c.valid h1.2.2.1
  have hc_a₁ : c a₁ = c a := hstep _ _ _ (c.valid h1.2.2.2.2.1) (c.valid h1.2.2.1.symm)
  have hc_a₂ : c a₂ = c a := hstep _ _ _ (c.valid h3.2.2.2.2.1) (c.valid h3.2.2.1.symm)
  have hc_b₁ : c b₁ = c b := hstep _ _ _ (c.valid h1.2.2.2.1.symm) (c.valid h1.2.2.1)
  have hc_b₂ : c b₂ = c b := hstep _ _ _ (c.valid h2.2.2.2.1.symm) (c.valid h2.2.2.1)
  have hne_col : ∀ x y : V, c x = c a → c y = c b → x ≠ y := fun x y hx hy h ↦
    hc_ab (hx.symm.trans ((congrArg c h).trans hy))
  have hnd : ([a, b₂, a₁, b, a₂, b₁] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hne_col a b₂ rfl hc_b₂, h1.1, hne_col a b rfl rfl, h3.1, hne_col a b₁ rfl hc_b₁⟩,
      ⟨(hne_col a₁ b₂ hc_a₁ hc_b₂).symm, h2.2.1.symm, (hne_col a₂ b₂ hc_a₂ hc_b₂).symm, hb₁₂.symm⟩,
      ⟨hne_col a₁ b hc_a₁ rfl, ha₁₂, hne_col a₁ b₁ hc_a₁ hc_b₁⟩,
      ⟨(hne_col a₂ b hc_a₂ rfl).symm, h1.2.1⟩, hne_col a₂ b₁ hc_a₂ hc_b₁⟩
  exact hC6 (copy_cycleGraph_six_of_vertices hnd
    h2.2.2.2.1 h2.2.2.2.2.2.symm h1.2.2.2.2.1 h3.2.2.2.2.1.symm h3.2.2.2.2.2 h1.2.2.2.1.symm)

private def IsHub [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (p : Sym2 V) : Prop :=
  ∃ u v : V, p = s(u, v) ∧ u ≠ v ∧
    let S := G.neighborFinset u ∩ G.neighborFinset v
    3 ≤ S.card ∨
      (S.card = 2 ∧ c u = 0 ∧
        ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → (G.neighborFinset w₁ ∩ G.neighborFinset w₂).card = 2)

private lemma isHub_pair_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} {u v : V} (hp : IsHub G c s(u, v)) :
    u ≠ v ∧
      let S := G.neighborFinset u ∩ G.neighborFinset v
      (3 ≤ S.card ∨
        (S.card = 2 ∧ c u = 0 ∧
          ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → (G.neighborFinset w₁ ∩ G.neighborFinset w₂).card = 2)) := by
  obtain ⟨u', v', heq, hne, hspec⟩ := hp
  have hsame : c u = c v := by
    have hSpos : 0 < (G.neighborFinset u' ∩ G.neighborFinset v').card := by
      rcases hspec with h3 | ⟨h2, _, _⟩ <;> omega
    obtain ⟨w, hw⟩ := card_pos.mp hSpos
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    have hstep : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hstep _ _ _ (c.valid hw.1) (c.valid hw.2.symm)
    · exact hstep _ _ _ (c.valid hw.2) (c.valid hw.1.symm)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hne, hspec⟩
  · refine ⟨hne.symm, ?_⟩; rw [inter_comm]
    rcases hspec with h3 | ⟨h2, hc0, hall⟩
    · exact Or.inl h3
    · exact Or.inr ⟨h2, hsame ▸ hc0, hall⟩

private lemma exists_hub_of_fourCycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) {a a' b b' : V} (h4 : IsFourCycleQuad G a a' b b') :
    IsHub G c s(a, a') ∨ IsHub G c s(b, b') := by
  let Sa := G.neighborFinset a ∩ G.neighborFinset a'
  let Sb := G.neighborFinset b ∩ G.neighborFinset b'
  have hbSa : b ∈ Sa := mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h4.2.2.1,
    (mem_neighborFinset G a' b).mpr h4.2.2.2.2.1⟩
  have hb'Sa : b' ∈ Sa := mem_inter.mpr ⟨(mem_neighborFinset G a b').mpr h4.2.2.2.1,
    (mem_neighborFinset G a' b').mpr h4.2.2.2.2.2⟩
  have haSb : a ∈ Sb := mem_inter.mpr ⟨(mem_neighborFinset G b a).mpr h4.2.2.1.symm,
    (mem_neighborFinset G b' a).mpr h4.2.2.2.1.symm⟩
  have ha'Sb : a' ∈ Sb := mem_inter.mpr ⟨(mem_neighborFinset G b a').mpr h4.2.2.2.2.1.symm,
    (mem_neighborFinset G b' a').mpr h4.2.2.2.2.2.symm⟩
  have hSa2 : 2 ≤ Sa.card := Finset.one_lt_card.mpr ⟨b, hbSa, b', hb'Sa, h4.2.1⟩
  have hSb2 : 2 ≤ Sb.card := Finset.one_lt_card.mpr ⟨a, haSb, a', ha'Sb, h4.1⟩
  by_cases hSa3 : 3 ≤ Sa.card
  · exact Or.inl ⟨a, a', rfl, h4.1, Or.inl hSa3⟩
  · by_cases hSb3 : 3 ≤ Sb.card
    · exact Or.inr ⟨b, b', rfl, h4.2.1, Or.inl hSb3⟩
    · have hSa_eq : Sa.card = 2 := by omega
      have hSb_eq : Sb.card = 2 := by omega
      have hSa_pair : Sa = {b, b'} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          rcases mem_insert.mp hx with rfl | hx'
          · exact hbSa
          · rw [mem_singleton.mp hx']; exact hb'Sa)
        (by rw [Finset.card_pair h4.2.1, hSa_eq])).symm
      have hSb_pair : Sb = {a, a'} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          rcases mem_insert.mp hx with rfl | hx'
          · exact haSb
          · rw [mem_singleton.mp hx']; exact ha'Sb)
        (by rw [Finset.card_pair h4.1, hSb_eq])).symm
      have hfin2 : ∀ x y : Fin 2, x ≠ y → x = 0 ∨ y = 0 := by decide
      rcases hfin2 (c a) (c b) (c.valid h4.2.2.1) with hca | hcb
      · refine Or.inl ⟨a, a', rfl, h4.1, Or.inr ⟨hSa_eq, hca, fun w₁ hw₁ w₂ hw₂ hwne ↦ ?_⟩⟩
        change w₁ ∈ Sa at hw₁; change w₂ ∈ Sa at hw₂
        rw [hSa_pair, mem_insert, mem_singleton] at hw₁ hw₂
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
        · exact False.elim (hwne rfl)
        · exact hSb_eq
        · rw [inter_comm]; exact hSb_eq
        · exact False.elim (hwne rfl)
      · refine Or.inr ⟨b, b', rfl, h4.2.1, Or.inr ⟨hSb_eq, hcb, fun w₁ hw₁ w₂ hw₂ hwne ↦ ?_⟩⟩
        change w₁ ∈ Sb at hw₁; change w₂ ∈ Sb at hw₂
        rw [hSb_pair, mem_insert, mem_singleton] at hw₁ hw₂
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
        · exact False.elim (hwne rfl)
        · exact hSa_eq
        · rw [inter_comm]; exact hSa_eq
        · exact False.elim (hwne rfl)

private lemma hub_unique_of_edge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (hC6 : (cycleGraph 6).Free G)
    {p₁ p₂ : Sym2 V} (hp₁ : IsHub G c p₁) (hp₂ : IsHub G c p₂)
    {u₁ v₁ w₁ u₂ v₂ w₂ : V}
    (heq₁ : p₁ = s(u₁, v₁)) (hw₁ : w₁ ∈ G.neighborFinset u₁ ∩ G.neighborFinset v₁)
    (heq₂ : p₂ = s(u₂, v₂)) (hw₂ : w₂ ∈ G.neighborFinset u₂ ∩ G.neighborFinset v₂)
    (hedge : s(u₁, w₁) = s(u₂, w₂)) : p₁ = p₂ := by
  subst heq₁ heq₂
  obtain ⟨hne₁, hspec₁⟩ := isHub_pair_spec hp₁
  obtain ⟨hne₂, hspec₂⟩ := isHub_pair_spec hp₂
  set S₁ := G.neighborFinset u₁ ∩ G.neighborFinset v₁
  set S₂ := G.neighborFinset u₂ ∩ G.neighborFinset v₂
  have hS₁2 : 2 ≤ S₁.card := by rcases hspec₁ with h3 | ⟨h2, _, _⟩ <;> omega
  have hS₂2 : 2 ≤ S₂.card := by rcases hspec₂ with h3 | ⟨h2, _, _⟩ <;> omega
  have hw₁_adj : G.Adj u₁ w₁ ∧ G.Adj v₁ w₁ := by
    rwa [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw₁
  have hw₂_adj : G.Adj u₂ w₂ ∧ G.Adj v₂ w₂ := by
    rwa [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw₂
  obtain ⟨x₁, hx₁, hx₁_ne⟩ : ∃ x₁ ∈ S₁, x₁ ≠ w₁ := by
    obtain ⟨x₁, hx₁⟩ :=
      card_pos.mp (show 0 < (S₁.erase w₁).card by rw [card_erase_of_mem hw₁]; omega)
    exact ⟨x₁, (mem_erase.mp hx₁).2, (mem_erase.mp hx₁).1⟩
  obtain ⟨x₂, hx₂, hx₂_ne⟩ : ∃ x₂ ∈ S₂, x₂ ≠ w₂ := by
    obtain ⟨x₂, hx₂⟩ :=
      card_pos.mp (show 0 < (S₂.erase w₂).card by rw [card_erase_of_mem hw₂]; omega)
    exact ⟨x₂, (mem_erase.mp hx₂).2, (mem_erase.mp hx₂).1⟩
  have hx₁_adj : G.Adj u₁ x₁ ∧ G.Adj v₁ x₁ := by
    rwa [mem_inter, mem_neighborFinset, mem_neighborFinset] at hx₁
  have hx₂_adj : G.Adj u₂ x₂ ∧ G.Adj v₂ x₂ := by
    rwa [mem_inter, mem_neighborFinset, mem_neighborFinset] at hx₂
  have hq₁ : IsFourCycleQuad G u₁ v₁ w₁ x₁ :=
    ⟨hne₁, hx₁_ne.symm, hw₁_adj.1, hx₁_adj.1, hw₁_adj.2, hx₁_adj.2⟩
  rcases Sym2.eq_iff.mp hedge with ⟨hu_eq, hw_eq⟩ | ⟨huw, hwu⟩
  · subst hu_eq hw_eq
    have hq₂ : IsFourCycleQuad G u₁ v₂ w₁ x₂ :=
      ⟨hne₂, hx₂_ne.symm, hw₂_adj.1, hx₂_adj.1, hw₂_adj.2, hx₂_adj.2⟩
    rcases eq_or_eq_of_shared_edge_fourCycle c hC6 hq₁ hq₂ with hv_eq | hx_eq
    · rw [hv_eq]
    · subst hx_eq
      by_contra hne_p
      have hv_ne : v₁ ≠ v₂ := fun h ↦ hne_p (by rw [h])
      rcases hspec₁ with h3 | ⟨_, _, hall⟩
      · have hpos : 0 < ((S₁.erase w₁).erase x₁).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hx₁_ne, hx₁⟩), card_erase_of_mem hw₁]; omega
        obtain ⟨y, hy⟩ := card_pos.mp hpos
        have hyS₁ : y ∈ S₁ := (mem_erase.mp (mem_erase.mp hy).2).2
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hyS₁
        exact no_cross_k23_k32 c hC6 hq₁
          ⟨hne₁, ((mem_erase.mp (mem_erase.mp hy).2).1).symm, hw₁_adj.1, hyS₁.1, hw₁_adj.2, hyS₁.2⟩
          (mem_erase.mp hy).1.symm hq₂ hv_ne
      · have hcard2 := hall w₁ hw₁ x₁ hx₁ hx₁_ne.symm
        have hsub3 : ({u₁, v₁, v₂} : Finset V) ⊆ G.neighborFinset w₁ ∩ G.neighborFinset x₁ := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨(mem_neighborFinset G w₁ _).mpr hw₁_adj.1.symm,
              (mem_neighborFinset G x₁ _).mpr hx₁_adj.1.symm⟩
          · exact mem_inter.mpr ⟨(mem_neighborFinset G w₁ _).mpr hw₁_adj.2.symm,
              (mem_neighborFinset G x₁ _).mpr hx₁_adj.2.symm⟩
          · exact mem_inter.mpr ⟨(mem_neighborFinset G w₁ _).mpr hw₂_adj.2.symm,
              (mem_neighborFinset G x₁ _).mpr hx₂_adj.2.symm⟩
        have hcard3 : ({u₁, v₁, v₂} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne₁, hne₂]), card_insert_of_notMem (by simp [hv_ne]),
            card_singleton]
        have hle := card_le_card hsub3; omega
  · subst huw hwu
    exfalso
    have hq₂ : IsFourCycleQuad G u₁ x₂ w₁ v₂ :=
      ⟨hx₂_ne.symm, hne₂, hw₂_adj.1.symm, hw₂_adj.2.symm, hx₂_adj.1.symm, hx₂_adj.2.symm⟩
    have hq_main : IsFourCycleQuad G u₁ v₁ w₁ v₂ → False := fun hqm ↦ by
      have hv₂S₁ : v₂ ∈ S₁ := mem_inter.mpr ⟨(mem_neighborFinset G u₁ v₂).mpr hqm.2.2.2.1,
        (mem_neighborFinset G v₁ v₂).mpr hqm.2.2.2.2.2⟩
      have hv₁S₂ : v₁ ∈ S₂ := mem_inter.mpr ⟨(mem_neighborFinset G w₁ v₁).mpr hqm.2.2.2.2.1.symm,
        (mem_neighborFinset G v₂ v₁).mpr hqm.2.2.2.2.2.symm⟩
      rcases hspec₁ with h3₁ | ⟨_, hc1, hall1⟩
      · rcases hspec₂ with h3₂ | ⟨_, _, hall2⟩
        · have hpos₁ : 0 < ((S₁.erase w₁).erase v₂).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hne₂.symm, hv₂S₁⟩), card_erase_of_mem hw₁]; omega
          obtain ⟨y₁, hy₁⟩ := card_pos.mp hpos₁
          have hy₁S₁ : y₁ ∈ S₁ := (mem_erase.mp (mem_erase.mp hy₁).2).2
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hy₁S₁
          have hpos₂ : 0 < ((S₂.erase u₁).erase v₁).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hne₁.symm, hv₁S₂⟩), card_erase_of_mem hw₂]; omega
          obtain ⟨y₂, hy₂⟩ := card_pos.mp hpos₂
          have hy₂S₂ : y₂ ∈ S₂ := (mem_erase.mp (mem_erase.mp hy₂).2).2
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hy₂S₂
          exact no_cross_k23_k32 c hC6 hqm
            ⟨hne₁, (mem_erase.mp (mem_erase.mp hy₁).2).1.symm, hqm.2.2.1, hy₁S₁.1,
              hqm.2.2.2.2.1, hy₁S₁.2⟩ (mem_erase.mp hy₁).1.symm
            ⟨(mem_erase.mp (mem_erase.mp hy₂).2).1.symm, hne₂, hqm.2.2.1, hqm.2.2.2.1,
              hy₂S₂.1.symm, hy₂S₂.2.symm⟩ (mem_erase.mp hy₂).1.symm
        · have hcard2 := hall2 u₁ hw₂ v₁ hv₁S₂ hne₁
          change S₁.card = 2 at hcard2; omega
      · rcases hspec₂ with h3₂ | ⟨_, hc2, _⟩
        · have hcard2 := hall1 w₁ hw₁ v₂ hv₂S₁ hne₂
          change S₂.card = 2 at hcard2; omega
        · exact c.valid hw₁_adj.1 (hc1.trans hc2.symm)
    rcases eq_or_eq_of_shared_edge_fourCycle c hC6 hq₁ hq₂ with heq | heq
    · exact hq_main (heq ▸ hq₂)
    · exact hq_main (heq ▸ hq₁)

/-- Canonical first endpoint of a `2`-element pair `p : Sym2 V` under a total index `idx`. -/
private noncomputable def hubFst {n : ℕ} (idx : V ≃ Fin n) (v₀ : V) (p : Sym2 V) : V := by
  classical
  exact if h : ∃ u v : V, p = s(u, v) ∧ idx u < idx v then h.choose else v₀

/-- Canonical second endpoint of a `2`-element pair `p : Sym2 V` under a total index `idx`. -/
private noncomputable def hubSnd {n : ℕ} (idx : V ≃ Fin n) (v₀ : V) (p : Sym2 V) : V := by
  classical
  exact if h : ∃ u v : V, p = s(u, v) ∧ idx u < idx v then h.choose_spec.choose else v₀

private lemma hubFst_hubSnd_spec {n : ℕ} (idx : V ≃ Fin n) (v₀ : V) {u v : V} (hne : u ≠ v) :
    s(u, v) = s(hubFst idx v₀ s(u, v), hubSnd idx v₀ s(u, v)) ∧
      hubFst idx v₀ s(u, v) ≠ hubSnd idx v₀ s(u, v) := by
  classical
  have hex : ∃ a b : V, s(u, v) = s(a, b) ∧ idx a < idx b := by
    rcases lt_or_gt_of_ne (idx.injective.ne hne) with hlt | hgt
    · exact ⟨u, v, rfl, hlt⟩
    · exact ⟨v, u, Sym2.eq_swap, hgt⟩
  have h1 : hubFst idx v₀ s(u, v) = hex.choose := by
    dsimp only [hubFst]; split_ifs; rfl
  have h2 : hubSnd idx v₀ s(u, v) = hex.choose_spec.choose := by
    dsimp only [hubSnd]; split_ifs; rfl
  rw [h1, h2]
  exact ⟨hex.choose_spec.choose_spec.1,
    fun h ↦ (congrArg idx h).not_lt hex.choose_spec.choose_spec.2⟩

private noncomputable def hubCommon [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (idx : V ≃ Fin n) (v₀ : V)
    (p : Sym2 V) : Finset V :=
  G.neighborFinset (hubFst idx v₀ p) ∩ G.neighborFinset (hubSnd idx v₀ p)

private def IsDeletedInHub [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 2))
    {n : ℕ} (idx : V ≃ Fin n) (v₀ : V) (p e : Sym2 V) : Prop :=
  IsHub G c p ∧ ∃ (w : V) (hw : w ∈ hubCommon G idx v₀ p),
    let S := hubCommon G idx v₀ p
    let i : ℕ := (S.equivFin ⟨w, hw⟩).val
    (1 ≤ i ∧ i ≤ S.card / 2 ∧ e = s(hubSnd idx v₀ p, w)) ∨
    (S.card / 2 < i ∧ e = s(hubFst idx v₀ p, w))

/-- Spanning subgraph of `G` obtained by thinning each hub `K_{2, |S|}` block to a balanced
spanning tree. -/
private def thinnedGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 2))
    {n : ℕ} (idx : V ≃ Fin n) (v₀ : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ ∃ p : Sym2 V, IsDeletedInHub G c idx v₀ p s(x, y)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

private lemma thinnedGraph_free_cycleGraph_four [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 2))
    {n : ℕ} (idx : V ≃ Fin n) (v₀ : V) :
    (cycleGraph 4).Free (thinnedGraph G c idx v₀) := by
  intro ⟨f⟩
  set H := thinnedGraph G c idx v₀
  have h01 : H.Adj (f 0) (f 1) := f.toHom.map_rel (by decide)
  have h12 : H.Adj (f 1) (f 2) := f.toHom.map_rel (by decide)
  have h23 : H.Adj (f 2) (f 3) := f.toHom.map_rel (by decide)
  have h30 : H.Adj (f 3) (f 0) := f.toHom.map_rel (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h4G : IsFourCycleQuad G (f 0) (f 2) (f 1) (f 3) :=
    ⟨h02, h13, h01.1, h30.1.symm, h12.1.symm, h23.1⟩
  have hcontra : ∀ (p : Sym2 V) (hp : IsHub G c p) (x y : V),
      x ≠ y → x ∈ hubCommon G idx v₀ p → y ∈ hubCommon G idx v₀ p →
      H.Adj (hubFst idx v₀ p) x → H.Adj (hubSnd idx v₀ p) x →
      H.Adj (hubFst idx v₀ p) y → H.Adj (hubSnd idx v₀ p) y → False := by
    intro p hp x y hxy hxS hyS hax hbx hay hby
    have hidx0 : ∀ z (hz : z ∈ hubCommon G idx v₀ p),
        H.Adj (hubFst idx v₀ p) z → H.Adj (hubSnd idx v₀ p) z →
        ((hubCommon G idx v₀ p).equivFin ⟨z, hz⟩).val = 0 := by
      intro z hz haz hbz
      by_contra hne0
      set i : ℕ := ((hubCommon G idx v₀ p).equivFin ⟨z, hz⟩).val
      by_cases hle : i ≤ (hubCommon G idx v₀ p).card / 2
      · exact hbz.2 ⟨p, hp, z, hz, Or.inl ⟨by omega, hle, rfl⟩⟩
      · exact haz.2 ⟨p, hp, z, hz, Or.inr ⟨by omega, rfl⟩⟩
    exact hxy (congrArg Subtype.val ((hubCommon G idx v₀ p).equivFin.injective
      (Fin.ext ((hidx0 x hxS hax hbx).trans (hidx0 y hyS hay hby).symm))))
  have hside : ∀ {u₁ u₂ w₁ w₂ : V}, u₁ ≠ u₂ → w₁ ≠ w₂ → IsHub G c s(u₁, u₂) →
      H.Adj u₁ w₁ → H.Adj u₂ w₁ → H.Adj u₁ w₂ → H.Adj u₂ w₂ → False := by
    intro u₁ u₂ w₁ w₂ hu hw hp ha1 hb1 ha2 hb2
    set p := s(u₁, u₂)
    obtain ⟨hp_ord, _⟩ := hubFst_hubSnd_spec idx v₀ hu
    have hS_eq : hubCommon G idx v₀ p = G.neighborFinset u₁ ∩ G.neighborFinset u₂ := by
      dsimp only [hubCommon]
      rcases Sym2.eq_iff.mp hp_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, inter_comm]
    have hw₁S : w₁ ∈ hubCommon G idx v₀ p := by
      rw [hS_eq]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha1.1,
        (mem_neighborFinset G _ _).mpr hb1.1⟩
    have hw₂S : w₂ ∈ hubCommon G idx v₀ p := by
      rw [hS_eq]; exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha2.1,
        (mem_neighborFinset G _ _).mpr hb2.1⟩
    rcases Sym2.eq_iff.mp hp_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcontra p hp w₁ w₂ hw hw₁S hw₂S (h1 ▸ ha1) (h2 ▸ hb1) (h1 ▸ ha2) (h2 ▸ hb2)
    · exact hcontra p hp w₁ w₂ hw hw₁S hw₂S (h2 ▸ hb1) (h1 ▸ ha1) (h2 ▸ hb2) (h1 ▸ ha2)
  rcases exists_hub_of_fourCycle c h4G with hp02 | hp13
  · exact hside h02 h13 hp02 h01 h12.symm h30.symm h23
  · exact hside h13 h02 hp13 h01.symm h30 h12 h23.symm

/-- For each hub `p`, at least half of the edges incident to `v` in hub `p`'s block survive in
`thinnedGraph G c idx v₀`. -/
private lemma card_hubNeighbors_le_two_mul_kept [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 2))
    (hC6 : (cycleGraph 6).Free G) {n : ℕ} (idx : V ≃ Fin n) (v₀ : V)
    [DecidableRel (thinnedGraph G c idx v₀).Adj] (v : V)
    {p : Sym2 V} (hp : IsHub G c p) :
    let H := thinnedGraph G c idx v₀
    let hubN : Finset V := (G.neighborFinset v).filter fun w ↦
      (v = hubFst idx v₀ p ∨ v = hubSnd idx v₀ p) ∧ w ∈ hubCommon G idx v₀ p ∨
      v ∈ hubCommon G idx v₀ p ∧ (w = hubFst idx v₀ p ∨ w = hubSnd idx v₀ p)
    hubN.card ≤ 2 * (hubN ∩ H.neighborFinset v).card := by
  classical
  intro H hubN
  have ⟨u₀, v₁, hp_eq, hne₀, _⟩ := hp
  have ⟨hp_ord, hne_ord⟩ : p = s(hubFst idx v₀ p, hubSnd idx v₀ p) ∧
      hubFst idx v₀ p ≠ hubSnd idx v₀ p := hp_eq ▸ hubFst_hubSnd_spec idx v₀ hne₀
  let a := hubFst idx v₀ p
  let b := hubSnd idx v₀ p
  let S := hubCommon G idx v₀ p
  have hS2 : 2 ≤ S.card := by
    have hp' : IsHub G c s(a, b) := hp_ord ▸ hp
    rcases (isHub_pair_spec hp').2 with h3 | ⟨h2, _, _⟩
    · exact le_trans (by decide : 2 ≤ 3) h3
    · exact le_of_eq h2.symm
  have hdel_mem : ∀ {q e : Sym2 V}, IsDeletedInHub G c idx v₀ q e →
      ∃ u₁ u₂ w : V, q = s(u₁, u₂) ∧ w ∈ G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∧
        e = s(u₁, w) := by
    intro q e ⟨hq, w, hw, hcases⟩
    have ⟨uq, vq, hq_eq, hneq, _⟩ := hq
    have heq : q = s(hubFst idx v₀ q, hubSnd idx v₀ q) :=
      hq_eq ▸ (hubFst_hubSnd_spec idx v₀ hneq).1
    rcases hcases with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨hubSnd idx v₀ q, hubFst idx v₀ q, w, heq.trans Sym2.eq_swap, ?_, rfl⟩
      rw [inter_comm]; exact hw
    · exact ⟨hubFst idx v₀ q, hubSnd idx v₀ q, w, heq, hw, rfl⟩
  have hnot_del_other : ∀ w ∈ hubN, ¬ IsDeletedInHub G c idx v₀ p s(v, w) →
      w ∈ H.neighborFinset v := by
    intro w hw hnotp
    have hGvw : G.Adj v w := (mem_neighborFinset G v w).mp (mem_filter.mp hw).1
    refine (mem_neighborFinset H v w).mpr ⟨hGvw, fun ⟨q, hq_del⟩ ↦ ?_⟩
    obtain ⟨uq, vq, wq, hq_eq, hwq, hedge_q⟩ := hdel_mem hq_del
    have hvw_in_p : ∃ up vp wp, p = s(up, vp) ∧
        wp ∈ G.neighborFinset up ∩ G.neighborFinset vp ∧ s(v, w) = s(up, wp) := by
      rcases (mem_filter.mp hw).2 with ⟨rfl | rfl, hwS⟩ | ⟨hvS, rfl | rfl⟩
      · exact ⟨a, b, w, hp_ord, hwS, rfl⟩
      · refine ⟨b, a, w, hp_ord.trans Sym2.eq_swap, ?_, rfl⟩; rw [inter_comm]; exact hwS
      · exact ⟨a, b, v, hp_ord, hvS, Sym2.eq_swap⟩
      · refine ⟨b, a, v, hp_ord.trans Sym2.eq_swap, ?_, Sym2.eq_swap⟩
        rw [inter_comm]; exact hvS
    obtain ⟨up, vp, wp, hp_eq', hwp, hedge_p⟩ := hvw_in_p
    have hpq : p = q := hub_unique_of_edge c hC6 hp hq_del.1 hp_eq' hwp hq_eq hwq
      (hedge_p.symm.trans hedge_q)
    exact hnotp (hpq ▸ hq_del)
  have hdisj_abS : a ∉ S ∧ b ∉ S :=
    ⟨fun ha ↦ G.loopless.irrefl a ((mem_neighborFinset G a a).mp (mem_inter.mp ha).1),
     fun hb ↦ G.loopless.irrefl b ((mem_neighborFinset G b b).mp (mem_inter.mp hb).2)⟩
  by_cases hva : v = a
  · have hhubN_eq : hubN = S := by
      ext w; simp only [hubN, hva, mem_filter, mem_neighborFinset]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim And.right (fun ⟨haS, _⟩ ↦ False.elim (hdisj_abS.1 haS)),
        fun hwS ↦ ⟨(mem_neighborFinset G a w).mp (mem_inter.mp hwS).1, Or.inl ⟨Or.inl rfl, hwS⟩⟩⟩
    have hkept_sub : S.filter (fun w ↦ ∃ hw : w ∈ S, (S.equivFin ⟨w, hw⟩).val ≤ S.card / 2) ⊆
        hubN ∩ H.neighborFinset v := by
      intro w hw
      obtain ⟨hwS, _, hle⟩ := mem_filter.mp hw
      have hwm : w ∈ hubN := hhubN_eq ▸ hwS
      refine mem_inter.mpr ⟨hwm, hnot_del_other w hwm fun ⟨_, w', hw', hcases⟩ ↦ ?_⟩
      change (1 ≤ (S.equivFin ⟨w', hw'⟩).val ∧ (S.equivFin ⟨w', hw'⟩).val ≤ S.card / 2 ∧
        s(v, w) = s(b, w')) ∨ (S.card / 2 < (S.equivFin ⟨w', hw'⟩).val ∧ s(v, w) = s(a, w'))
        at hcases
      rw [hva] at hcases
      rcases hcases with ⟨_, _, heq⟩ | ⟨hlt, heq⟩
      · rcases Sym2.eq_iff.mp heq with ⟨hab, _⟩ | ⟨haw', _⟩
        · exact hne_ord hab
        · exact hdisj_abS.1 (haw' ▸ hw')
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨haw', _⟩
        · omega
        · exact hdisj_abS.1 (haw' ▸ hw')
    have hcount : S.card / 2 + 1 ≤
        (S.filter (fun w ↦ ∃ hw : w ∈ S, (S.equivFin ⟨w, hw⟩).val ≤ S.card / 2)).card := by
      calc S.card / 2 + 1 = (Finset.range (S.card / 2 + 1)).card := (Finset.card_range _).symm
        _ ≤ _ := Finset.card_le_card_of_injOn
            (fun i ↦ if hi : i < S.card then (S.equivFin.symm ⟨i, hi⟩).val else a)
            (fun i hi ↦ by
              have hi_lt : i < S.card / 2 + 1 := mem_range.mp (mem_coe.mp hi)
              have hiS : i < S.card := by omega
              simp only [hiS, ↓reduceDIte, mem_coe, mem_filter]
              refine ⟨(S.equivFin.symm ⟨i, hiS⟩).property, (S.equivFin.symm ⟨i, hiS⟩).property, ?_⟩
              simp only [Subtype.coe_eta, Equiv.apply_symm_apply]; omega)
            (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have hi₁S : i₁ < S.card := by have := mem_range.mp (mem_coe.mp hi₁); omega
              have hi₂S : i₂ < S.card := by have := mem_range.mp (mem_coe.mp hi₂); omega
              simp only [hi₁S, hi₂S, ↓reduceDIte] at heq
              exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext heq)))
    have hle := hcount.trans (card_le_card hkept_sub)
    have hcardN : hubN.card = S.card := congrArg Finset.card hhubN_eq
    omega
  · by_cases hvb : v = b
    · have hhubN_eq : hubN = S := by
        ext w; simp only [hubN, hvb, mem_filter, mem_neighborFinset]
        refine ⟨fun ⟨_, h⟩ ↦ h.elim And.right (fun ⟨hbS, _⟩ ↦ False.elim (hdisj_abS.2 hbS)),
          fun hwS ↦ ⟨(mem_neighborFinset G b w).mp (mem_inter.mp hwS).2, Or.inl ⟨Or.inr rfl, hwS⟩⟩⟩
      have hkept_sub :
          S.filter (fun w ↦ ∃ hw : w ∈ S,
            (S.equivFin ⟨w, hw⟩).val = 0 ∨ S.card / 2 < (S.equivFin ⟨w, hw⟩).val) ⊆
            hubN ∩ H.neighborFinset v := by
        intro w hw
        obtain ⟨hwS, _, hcond⟩ := mem_filter.mp hw
        have hwm : w ∈ hubN := hhubN_eq ▸ hwS
        refine mem_inter.mpr ⟨hwm, hnot_del_other w hwm fun ⟨_, w', hw', hcases⟩ ↦ ?_⟩
        change (1 ≤ (S.equivFin ⟨w', hw'⟩).val ∧ (S.equivFin ⟨w', hw'⟩).val ≤ S.card / 2 ∧
          s(v, w) = s(b, w')) ∨ (S.card / 2 < (S.equivFin ⟨w', hw'⟩).val ∧ s(v, w) = s(a, w'))
          at hcases
        rw [hvb] at hcases
        rcases hcases with ⟨_, _, heq⟩ | ⟨_, heq⟩
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hbw', _⟩
          · omega
          · exact hdisj_abS.2 (hbw' ▸ hw')
        · rcases Sym2.eq_iff.mp heq with ⟨hba, _⟩ | ⟨hbw', _⟩
          · exact hne_ord hba.symm
          · exact hdisj_abS.2 (hbw' ▸ hw')
      let T : Finset ℕ := insert 0 (Finset.Ico (S.card / 2 + 1) S.card)
      have hT_card : T.card = S.card - S.card / 2 := by
        rw [card_insert_of_notMem (by simp only [mem_Ico]; omega), Nat.card_Ico]; omega
      have hcount : S.card - S.card / 2 ≤
          (S.filter (fun w ↦ ∃ hw : w ∈ S,
            (S.equivFin ⟨w, hw⟩).val = 0 ∨ S.card / 2 < (S.equivFin ⟨w, hw⟩).val)).card := by
        rw [← hT_card]
        refine Finset.card_le_card_of_injOn
          (fun i ↦ if hi : i < S.card then (S.equivFin.symm ⟨i, hi⟩).val else b) ?_ ?_
        · intro i hi
          have hiT : i = 0 ∨ (S.card / 2 + 1 ≤ i ∧ i < S.card) := by
            simpa [T, mem_insert, mem_Ico] using mem_coe.mp hi
          have hiS : i < S.card := by rcases hiT with rfl | ⟨_, h⟩ <;> omega
          simp only [hiS, ↓reduceDIte, mem_coe, mem_filter]
          refine ⟨(S.equivFin.symm ⟨i, hiS⟩).property, (S.equivFin.symm ⟨i, hiS⟩).property, ?_⟩
          simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
          rcases hiT with rfl | ⟨h1, _⟩
          · exact Or.inl rfl
          · exact Or.inr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          have hi₁S : i₁ < S.card := by
            have h : i₁ = 0 ∨ (S.card / 2 + 1 ≤ i₁ ∧ i₁ < S.card) := by
              simpa [T, mem_insert, mem_Ico] using mem_coe.mp hi₁
            rcases h with rfl | ⟨_, h2⟩ <;> omega
          have hi₂S : i₂ < S.card := by
            have h : i₂ = 0 ∨ (S.card / 2 + 1 ≤ i₂ ∧ i₂ < S.card) := by
              simpa [T, mem_insert, mem_Ico] using mem_coe.mp hi₂
            rcases h with rfl | ⟨_, h2⟩ <;> omega
          simp only [hi₁S, hi₂S, ↓reduceDIte] at heq
          exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext heq))
      have hle := hcount.trans (card_le_card hkept_sub)
      have hcardN : hubN.card = S.card := congrArg Finset.card hhubN_eq
      omega
    · by_cases hvS : v ∈ S
      · have hhubN_eq : hubN = {a, b} := by
          ext w
          simp only [hubN, mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
          constructor
          · rintro ⟨_, ⟨h1 | h2, _⟩ | ⟨_, hwab⟩⟩
            · exact False.elim (hva h1)
            · exact False.elim (hvb h2)
            · exact hwab
          · rintro (rfl | rfl)
            · exact ⟨((mem_neighborFinset G a v).mp (mem_inter.mp hvS).1).symm,
                Or.inr ⟨hvS, Or.inl rfl⟩⟩
            · exact ⟨((mem_neighborFinset G b v).mp (mem_inter.mp hvS).2).symm,
                Or.inr ⟨hvS, Or.inr rfl⟩⟩
        have hex_kept : a ∈ hubN ∩ H.neighborFinset v ∨ b ∈ hubN ∩ H.neighborFinset v := by
          let i : ℕ := (S.equivFin ⟨v, hvS⟩).val
          by_cases hle : i ≤ S.card / 2
          · left
            have haN : a ∈ hubN := by rw [hhubN_eq]; exact mem_insert_self a {b}
            refine mem_inter.mpr ⟨haN, hnot_del_other a haN fun ⟨_, w', hw', hcases⟩ ↦ ?_⟩
            change (1 ≤ (S.equivFin ⟨w', hw'⟩).val ∧ (S.equivFin ⟨w', hw'⟩).val ≤ S.card / 2 ∧
              s(v, a) = s(b, w')) ∨ (S.card / 2 < (S.equivFin ⟨w', hw'⟩).val ∧
              s(v, a) = s(a, w')) at hcases
            rcases hcases with ⟨_, _, heq⟩ | ⟨_, heq⟩
            · rcases Sym2.eq_iff.mp heq with ⟨hvb', _⟩ | ⟨_, hab⟩
              · exact hvb hvb'
              · exact hne_ord hab
            · rcases Sym2.eq_iff.mp heq with ⟨hva', _⟩ | ⟨rfl, _⟩
              · exact hva hva'
              · omega
          · right
            have hbN : b ∈ hubN := by
              rw [hhubN_eq]; exact mem_insert_of_mem (mem_singleton_self b)
            refine mem_inter.mpr ⟨hbN, hnot_del_other b hbN fun ⟨_, w', hw', hcases⟩ ↦ ?_⟩
            change (1 ≤ (S.equivFin ⟨w', hw'⟩).val ∧ (S.equivFin ⟨w', hw'⟩).val ≤ S.card / 2 ∧
              s(v, b) = s(b, w')) ∨ (S.card / 2 < (S.equivFin ⟨w', hw'⟩).val ∧
              s(v, b) = s(a, w')) at hcases
            rcases hcases with ⟨_, _, heq⟩ | ⟨_, heq⟩
            · rcases Sym2.eq_iff.mp heq with ⟨hvb', _⟩ | ⟨rfl, _⟩
              · exact hvb hvb'
              · omega
            · rcases Sym2.eq_iff.mp heq with ⟨hva', _⟩ | ⟨_, hba⟩
              · exact hva hva'
              · exact hne_ord hba.symm
        have hpos : 1 ≤ (hubN ∩ H.neighborFinset v).card := by
          rcases hex_kept with h | h <;> exact card_pos.mpr ⟨_, h⟩
        have hcardN : hubN.card = 2 := (congrArg Finset.card hhubN_eq).trans (card_pair hne_ord)
        omega
      · have hempty : hubN = ∅ := by
          ext w; simp only [hubN, mem_filter, notMem_empty, iff_false]
          rintro ⟨_, ⟨h1 | h2, _⟩ | ⟨h3, _⟩⟩
          · exact hva h1
          · exact hvb h2
          · exact hvS h3
        rw [hempty]; simp

/-- **Füredi–Naor–Verstraëte (2006) `{C_4, C_6}`-free subgraph theorem**:
every finite bipartite `C_6`-free simple graph `G` admits a spanning subgraph `H ≤ G` that is
both `C_4`-free and `C_6`-free and satisfies `G.degree v ≤ 2 * H.degree v` for every vertex `v`. -/
theorem exists_subgraph_free_cycleGraph_four_six_degree_ge [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (hC6 : (cycleGraph 6).Free G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (cycleGraph 4).Free H ∧ (cycleGraph 6).Free H ∧
      ∀ [DecidableRel H.Adj] (v : V), G.degree v ≤ 2 * H.degree v := by
  classical
  by_cases hV : Nonempty V
  swap
  · refine ⟨⊥, bot_le, fun ⟨f⟩ ↦ hV ⟨f 0⟩, fun ⟨f⟩ ↦ hV ⟨f 0⟩, fun [DecidableRel _] v ↦
      False.elim (hV ⟨v⟩)⟩
  obtain ⟨v₀⟩ := hV
  obtain ⟨c⟩ := hbip
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph V := thinnedGraph G c idx v₀
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  have hC4H : (cycleGraph 4).Free H := thinnedGraph_free_cycleGraph_four G c idx v₀
  have hC6H : (cycleGraph 6).Free H := fun ⟨f⟩ ↦
    hC6 ⟨{ toHom := ⟨f, fun hab ↦ hHG (f.toHom.map_rel hab)⟩, injective' := f.injective }⟩
  refine ⟨H, hHG, hC4H, hC6H, fun [DecidableRel H.Adj] v ↦ ?_⟩
  let hubs : Finset (Sym2 V) := Finset.univ.filter fun p ↦ IsHub G c p
  let hubN : Sym2 V → Finset V := fun p ↦
    (G.neighborFinset v).filter fun w ↦
      (v = hubFst idx v₀ p ∨ v = hubSnd idx v₀ p) ∧ w ∈ hubCommon G idx v₀ p ∨
      v ∈ hubCommon G idx v₀ p ∧ (w = hubFst idx v₀ p ∨ w = hubSnd idx v₀ p)
  have hhubN_disj : (hubs : Set (Sym2 V)).PairwiseDisjoint hubN := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    have hp₁' : IsHub G c p₁ := (mem_filter.mp hp₁).2
    have hp₂' : IsHub G c p₂ := (mem_filter.mp hp₂).2
    have ⟨u₁', v₁', hp₁_eq, hne₁', _⟩ := hp₁'
    have ⟨u₂', v₂', hp₂_eq, hne₂', _⟩ := hp₂'
    have hp₁_ord : p₁ = s(hubFst idx v₀ p₁, hubSnd idx v₀ p₁) :=
      hp₁_eq ▸ (hubFst_hubSnd_spec idx v₀ hne₁').1
    have hp₂_ord : p₂ = s(hubFst idx v₀ p₂, hubSnd idx v₀ p₂) :=
      hp₂_eq ▸ (hubFst_hubSnd_spec idx v₀ hne₂').1
    have hmem : ∀ {p : Sym2 V}, p = s(hubFst idx v₀ p, hubSnd idx v₀ p) → w ∈ hubN p →
        ∃ u₁ v₁ w₁, p = s(u₁, v₁) ∧
          w₁ ∈ G.neighborFinset u₁ ∩ G.neighborFinset v₁ ∧ s(v, w) = s(u₁, w₁) := by
      intro p hp_ord hw
      rcases (mem_filter.mp hw).2 with ⟨rfl | rfl, hwS⟩ | ⟨hvS, rfl | rfl⟩
      · exact ⟨hubFst idx v₀ p, hubSnd idx v₀ p, w, hp_ord, hwS, rfl⟩
      · exact ⟨hubSnd idx v₀ p, hubFst idx v₀ p, w, hp_ord.trans Sym2.eq_swap,
          by rwa [inter_comm], rfl⟩
      · exact ⟨hubFst idx v₀ p, hubSnd idx v₀ p, v, hp_ord, hvS, Sym2.eq_swap⟩
      · exact ⟨hubSnd idx v₀ p, hubFst idx v₀ p, v, hp_ord.trans Sym2.eq_swap,
          by rwa [inter_comm], Sym2.eq_swap⟩
    obtain ⟨u₁, v₁, w₁, h1, hw1, he1⟩ := hmem hp₁_ord hw₁
    obtain ⟨u₂, v₂, w₂, h2, hw2, he2⟩ := hmem hp₂_ord hw₂
    exact hub_unique_of_edge c hC6 hp₁' hp₂' h1 hw1 h2 hw2 (he1.symm.trans he2)
  let Uhub : Finset V := hubs.biUnion hubN
  let R : Finset V := G.neighborFinset v \ Uhub
  have hUhub_sub : Uhub ⊆ G.neighborFinset v := fun w hw ↦ by
    obtain ⟨p, _, hwp⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hwp).1
  have hR_sub_H : R ⊆ H.neighborFinset v := fun w hw ↦ by
    refine (mem_neighborFinset H v w).mpr
      ⟨(mem_neighborFinset G v w).mp (mem_sdiff.mp hw).1, fun ⟨p, hp_del⟩ ↦ (mem_sdiff.mp hw).2 ?_⟩
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp_del.1⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp hw).1, ?_⟩⟩
    obtain ⟨_, w', hw', ⟨_, _, heq⟩ | ⟨_, heq⟩⟩ := hp_del
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨Or.inr rfl, hw'⟩, Or.inr ⟨hw', Or.inr rfl⟩]
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨Or.inl rfl, hw'⟩, Or.inr ⟨hw', Or.inl rfl⟩]
  have hdisj_UH : (hubs : Set (Sym2 V)).PairwiseDisjoint fun p ↦ hubN p ∩ H.neighborFinset v :=
    fun p₁ hp₁ p₂ hp₂ hne ↦ (hhubN_disj hp₁ hp₂ hne).mono inter_subset_left inter_subset_left
  have hUhub_H_sub : (hubs.biUnion fun p ↦ hubN p ∩ H.neighborFinset v) ⊆
      Uhub ∩ H.neighborFinset v := fun w hw ↦ by
    obtain ⟨p, hp, hwp⟩ := mem_biUnion.mp hw
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨p, hp, (mem_inter.mp hwp).1⟩, (mem_inter.mp hwp).2⟩
  have hUhub_card : Uhub.card ≤ 2 * (Uhub ∩ H.neighborFinset v).card :=
    calc Uhub.card = ∑ p ∈ hubs, (hubN p).card := Finset.card_biUnion hhubN_disj
      _ ≤ ∑ p ∈ hubs, 2 * (hubN p ∩ H.neighborFinset v).card := Finset.sum_le_sum fun p hp ↦
            card_hubNeighbors_le_two_mul_kept G c hC6 idx v₀ v (mem_filter.mp hp).2
      _ = 2 * (hubs.biUnion fun p ↦ hubN p ∩ H.neighborFinset v).card := by
            rw [← Finset.mul_sum, Finset.card_biUnion hdisj_UH]
      _ ≤ 2 * (Uhub ∩ H.neighborFinset v).card := Nat.mul_le_mul_left 2 (card_le_card hUhub_H_sub)
  have hG_split : (G.neighborFinset v).card = R.card + Uhub.card :=
    (Finset.card_sdiff_add_card_eq_card hUhub_sub).symm
  have hH_ge : R.card + (Uhub ∩ H.neighborFinset v).card ≤ (H.neighborFinset v).card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_self_left.mono_right inter_subset_left)]
    exact card_le_card (Finset.union_subset hR_sub_H inter_subset_right)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]; omega

end FurediNaorVerstraete

end SimpleGraph
