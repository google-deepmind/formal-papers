module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEvenCycle
public import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
public import PaperLib.Combinatorics.ExtremalGraphTheory.CodegreeGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Cycle Counts and Quadratic Degree Bounds in Octagon-Free Graphs

This module proves the Gerbner–Győri–Methuku–Vizer bound $\mathrm{ex}(n, C_4, C_8) = O(n^2)$
together with quadratic upper bounds on the second degree moment $\sum_{v \in V} d_G(v)^2$ and the
off-diagonal codegree square sum $\sum_{u \neq v} |N_G(u) \cap N_G(v)|^2$ for finite $C_8$-free
simple graphs, under standard Lean axioms.

The argument proceeds in four stages:
1. **High-degree vertex bound** (`SimpleGraph.card_filter_degree_ge_le_of_free_cycleGraph_eight`):
   partitioning edges incident to any vertex set $S \subseteq V$ into internal edges of $G[S]$ and
   crossing edges between $S$ and $V \setminus S$, and applying Bondy–Simonovits (`k = 4`) to
   $G[S]$ and Naor–Verstraëte (`k = 4`) to the crossing bipartite subgraph yields
   $|S_D| \le 6561 \, n^{5/3} / D^{8/3} + 20 \, n / D$ whenever $288 \, n^{1/4} \le D$.
2. **Quadratic degree sum** (`SimpleGraph.exists_sum_sq_degree_le_of_free_cycleGraph_eight`):
   splitting vertices at threshold $576 \, n^{1/4}$ and summing dyadic degree buckets
   $2^j \le d_G(v) < 2^{j+1}$ bounds $\sum_{v \in V} d_G(v)^2 \le C_1 \, n^2$.
3. **Quadratic codegree sum** (`SimpleGraph.exists_sum_sq_codegree_le_of_free_cycleGraph_eight`):
   splitting ordered pairs $u \neq v$ into low codegree ($c(u, v) < 8$, bounded via
   $\sum_{v} d_G(v)^2$), intermediate codegree ($8 \le c(u, v) \le n^{3/4}$, bounded via dyadic
   codegree threshold graphs $G^{(8 \cdot 2^r)}$ and the linear codegree budget), and high
   codegree ($n^{3/4} < c(u, v)$, where both endpoints lie in $H_3 = \{u \mid n^{3/4} < d_G(u)\}$
   and $\sum_{u \in H_3} d_G(u) = O(n)$) yields $\sum_{u \neq v} c(u, v)^2 \le C_2 \, n^2$.
4. **Generalized Turán bound and witnesses**
   (`SimpleGraph.exists_copyCount_cycleGraph_four_le_of_free_cycleGraph_eight`,
   `SimpleGraph.generalizedExtremalNumber_cycleGraph_four_eight_le`,
   `SimpleGraph.isBigO_generalizedExtremalNumber_cycleGraph_four_eight`):
   combining $4 \, c_4(G) = \sum_{u \neq v} \binom{c(u, v)}{2}$ with the quadratic codegree sum
   yields $\mathrm{ex}(n, C_4, C_8) \le C \, n^2$, paired with concrete witnesses on $K_{2, 2}$ and
   $K_{4, 4}$.

## Main declarations

* `SimpleGraph.card_filter_degree_ge_le_of_free_cycleGraph_eight`: high-degree vertex count bound
  for $288 \, n^{1/4} \le D$ in a finite $C_8$-free graph.
* `SimpleGraph.exists_sum_sq_degree_le_of_free_cycleGraph_eight`: quadratic upper bound
  $\sum_{v : V} (G.\mathrm{degree}\ v : \mathbb{R})^2 \le C_1 \, n^2$.
* `SimpleGraph.exists_sum_sq_codegree_le_of_free_cycleGraph_eight`: quadratic upper bound
  $\sum_{u : V} \sum_{v \in \mathrm{univ}.\mathrm{erase}\ u}
  (\#(N_G(u) \cap N_G(v)) : \mathbb{R})^2 \le C_2 \, n^2$.
* `SimpleGraph.exists_copyCount_cycleGraph_four_le_of_free_cycleGraph_eight`,
  `SimpleGraph.generalizedExtremalNumber_cycleGraph_four_eight_le`,
  `SimpleGraph.bipartiteGeneralizedExtremalNumber_cycleGraph_four_eight_le`,
  `SimpleGraph.isBigO_generalizedExtremalNumber_cycleGraph_four_eight`,
  `SimpleGraph.isBigO_bipartiteGeneralizedExtremalNumber_cycleGraph_four_eight`:
  quadratic upper bounds and asymptotic $O(n^2)$ estimates for $C_4$ copies in $C_8$-free hosts.
* `SimpleGraph.copyCount_cycleGraph_four_completeBipartiteGraph_fin_two`,
  `SimpleGraph.free_cycleGraph_eight_completeBipartiteGraph_fin_two`,
  `SimpleGraph.one_le_bipartiteGeneralizedExtremalNumber_four_eight`,
  `SimpleGraph.one_le_generalizedExtremalNumber_four_eight`,
  `SimpleGraph.not_free_cycleGraph_eight_completeBipartiteGraph_fin_four`:
  concrete positive and sharpness witnesses on $K_{2, 2}$ and $K_{4, 4}$.

## References

* Zian Chen, Jinghua Deng, *The exact generalized Turán number for \(C_6\) in \(C_8\)-free
  graphs*, arXiv:2607.03856 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter Asymptotics

namespace SimpleGraph

/-! ### 1. Degree Sums over Subsets and High-Degree Vertex Bounds -/

section HighDegree

private def cutBipartite {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ ((u ∈ S ∧ w ∉ S) ∨ (u ∉ S ∧ w ∈ S))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2⟩

private lemma cutBipartite_le {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    cutBipartite G S ≤ G :=
  fun _ _ h ↦ h.1

private lemma cutBipartite_isBipartiteWith {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (cutBipartite G S).IsBipartiteWith (S : Set V) ((Finset.univ \ S : Finset V) : Set V) where
  disjoint := disjoint_coe.mpr disjoint_sdiff_self_right
  mem_of_adj := by
    intro u w hadj
    rcases hadj.2 with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact Or.inl ⟨hu, by simp [hw]⟩
    · exact Or.inr ⟨by simp [hu], hw⟩

private lemma sum_degree_eq_two_mul_induce_add_cutBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] [DecidableRel (cutBipartite G S).Adj] :
    ∑ v ∈ S, G.degree v =
      2 * #(G.induce (S : Set V)).edgeFinset + #(cutBipartite G S).edgeFinset := by
  classical
  have hdeg_split : ∀ v ∈ S,
      G.degree v =
        (∑ w ∈ S, if G.Adj v w then 1 else 0) +
          (∑ w ∈ Finset.univ \ S, if G.Adj v w then 1 else 0) := by
    intro v _
    rw [← G.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset v = Finset.univ.filter (fun w ↦ G.Adj v w) := by
      ext w; simp [mem_neighborFinset]
    rw [hfilt, Finset.card_filter, ← Finset.sum_sdiff (Finset.subset_univ S), Nat.add_comm]
  have hind_eq :
      ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then 1 else 0) =
        2 * #(G.induce (S : Set V)).edgeFinset := by
    rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges,
      ← Finset.sum_coe_sort S (fun v ↦ ∑ w ∈ S, if G.Adj v w then 1 else 0)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_one]
    symm
    refine Finset.card_bij (fun (y : S) _ ↦ y.val)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨y.property, by simpa [mem_neighborFinset] using hy⟩)
      (fun y₁ _ y₂ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
        by simpa [mem_neighborFinset] using (Finset.mem_filter.mp hw).2, rfl⟩)
  have hcut_eq :
      2 * #(cutBipartite G S).edgeFinset =
        2 * ∑ v ∈ S, ∑ w ∈ Finset.univ \ S, (if G.Adj v w then 1 else 0) := by
    rw [← (cutBipartite G S).sum_degrees_eq_twice_card_edges,
      ← Finset.sum_sdiff (Finset.subset_univ S), Nat.add_comm]
    have hL :
        ∑ v ∈ S, (cutBipartite G S).degree v =
          ∑ v ∈ S, ∑ w ∈ Finset.univ \ S, (if G.Adj v w then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← (cutBipartite G S).card_neighborFinset_eq_degree]
      have hflt : (cutBipartite G S).neighborFinset v =
          (Finset.univ \ S).filter (fun w ↦ G.Adj v w) := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        change (G.Adj v w ∧ ((v ∈ S ∧ w ∉ S) ∨ (v ∉ S ∧ w ∈ S))) ↔ w ∉ S ∧ G.Adj v w
        exact ⟨fun ⟨hadj, h⟩ ↦ ⟨h.elim And.right (fun p ↦ False.elim (p.1 hv)), hadj⟩,
          fun ⟨hw, hadj⟩ ↦ ⟨hadj, Or.inl ⟨hv, hw⟩⟩⟩
      rw [hflt, Finset.card_filter]
    have hR :
        ∑ w ∈ Finset.univ \ S, (cutBipartite G S).degree w =
          ∑ v ∈ S, ∑ w ∈ Finset.univ \ S, (if G.Adj v w then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw' : w ∉ S := (Finset.mem_sdiff.mp hw).2
      rw [← (cutBipartite G S).card_neighborFinset_eq_degree]
      have hflt : (cutBipartite G S).neighborFinset w = S.filter (fun v ↦ G.Adj v w) := by
        ext v
        simp only [mem_neighborFinset, Finset.mem_filter]
        change (G.Adj w v ∧ ((w ∈ S ∧ v ∉ S) ∨ (w ∉ S ∧ v ∈ S))) ↔ v ∈ S ∧ G.Adj v w
        exact ⟨fun ⟨hadj, h⟩ ↦ ⟨h.elim (fun p ↦ False.elim (hw' p.1)) And.right, hadj.symm⟩,
          fun ⟨hv, hadj⟩ ↦ ⟨hadj.symm, Or.inr ⟨hw', hv⟩⟩⟩
      rw [hflt, Finset.card_filter]
    rw [hL, hR, ← two_mul]
  rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, hind_eq]
  omega

private lemma sum_degree_subset_le_of_free_cycleGraph_eight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G) (S : Finset V) :
    ((∑ v ∈ S, G.degree v : ℕ) : ℝ) ≤
      144 * (#S : ℝ) ^ (5 / 4 : ℝ) +
        5 * ((#S : ℝ) * (Fintype.card V : ℝ)) ^ (5 / 8 : ℝ) +
        5 * (Fintype.card V : ℝ) := by
  classical
  have hsum_nat := sum_degree_eq_two_mul_induce_add_cutBipartite G S
  set GS := G.induce (S : Set V)
  set BS := cutBipartite G S
  have hGS_free : (cycleGraph 8).Free GS :=
    fun hcopy ↦ hfree (hcopy.trans ⟨Copy.induce G (S : Set V)⟩)
  have hBS_free : (cycleGraph 8).Free BS :=
    fun hcopy ↦ hfree (hcopy.trans (IsContained.of_le (cutBipartite_le G S)))
  have hBS_bip : BS.IsBipartiteWith (S : Set V) ((Finset.univ \ S : Finset V) : Set V) :=
    cutBipartite_isBipartiteWith G S
  have hGS_bd := card_edgeFinset_le_of_free_cycleGraph_two_mul (hk := (by decide : 2 ≤ 4)) hGS_free
  norm_num at hGS_bd
  have hGS_bd' : (GS.edgeFinset.card : ℝ) ≤ 72 * (#S : ℝ) ^ (5 / 4 : ℝ) := hGS_bd
  have hBS_bd := card_edgeFinset_le_of_isBipartite_free_cycleGraph_two_mul
    hBS_bip (hk := (by decide : 2 ≤ 4)) hBS_free
  norm_num at hBS_bd
  have hT_le : (#(Finset.univ \ S) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ \ S))
  have hST_eq : (#S : ℝ) + (#(Finset.univ \ S) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl S)
  have hBS_bd' :
      (BS.edgeFinset.card : ℝ) ≤
        5 * ((#S : ℝ) * (Fintype.card V : ℝ)) ^ (5 / 8 : ℝ) + 5 * (Fintype.card V : ℝ) := by
    have hpow :
        ((#S : ℝ) * (#(Finset.univ \ S) : ℝ)) ^ (5 / 8 : ℝ) ≤
          ((#S : ℝ) * (Fintype.card V : ℝ)) ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _)) (by positivity)
    linarith
  have hcast : ((∑ v ∈ S, G.degree v : ℕ) : ℝ) =
      2 * (GS.edgeFinset.card : ℝ) + (BS.edgeFinset.card : ℝ) := by
    exact_mod_cast hsum_nat
  linarith

/-- **High-degree vertex bound in $C_8$-free graphs**: in a finite $C_8$-free simple graph $G$ on
$n = |V|$ vertices, for any threshold $D \ge 288 \, n^{1/4}$, the number of vertices of degree at
least $D$ is at most $6561 \, n^{5/3} / D^{8/3} + 20 \, n / D$. -/
theorem card_filter_degree_ge_le_of_free_cycleGraph_eight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {D : ℝ} (hD_pos : 0 < D) (hD_lb : 288 * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤ D) :
    (#(Finset.univ.filter fun v : V ↦ D ≤ (G.degree v : ℝ)) : ℝ) ≤
      6561 * (Fintype.card V : ℝ) ^ (5 / 3 : ℝ) / D ^ (8 / 3 : ℝ) +
        20 * (Fintype.card V : ℝ) / D := by
  classical
  set S := Finset.univ.filter fun v : V ↦ D ≤ (G.degree v : ℝ)
  set s : ℝ := (#S : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  by_cases hS0 : S.card = 0
  · have hs0 : s = 0 := by simp [s, hS0]
    rw [hs0]
    positivity
  · have hs_pos : 0 < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hsn : s ≤ n := by change (#S : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast S.card_le_univ
    have hn_pos : 0 < n := lt_of_lt_of_le hs_pos hsn
    have hdeg_lb : D * s ≤ ((∑ v ∈ S, G.degree v : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc D * s = ∑ _ ∈ S, D := by simp [s, mul_comm]
        _ ≤ ∑ v ∈ S, (G.degree v : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hdeg_ub := sum_degree_subset_le_of_free_cycleGraph_eight hfree S
    have hs54 : 144 * s ^ (5 / 4 : ℝ) ≤ (1 / 2 : ℝ) * D * s := by
      have hexp : s ^ (5 / 4 : ℝ) = s ^ (1 / 4 : ℝ) * s := by
        conv_lhs => rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hs_pos,
          Real.rpow_one]
      have h14 : s ^ (1 / 4 : ℝ) ≤ n ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hs_pos.le hsn (by positivity)
      rw [hexp]
      nlinarith
    have hrem : (1 / 2 : ℝ) * D * s ≤ 5 * (s * n) ^ (5 / 8 : ℝ) + 5 * n := by linarith
    rw [Real.mul_rpow hs_pos.le hn_pos.le] at hrem
    have hsplit :
        (1 / 4 : ℝ) * D * s ≤ 5 * (s ^ (5 / 8 : ℝ) * n ^ (5 / 8 : ℝ)) ∨
          (1 / 4 : ℝ) * D * s ≤ 5 * n := by
      by_contra hnot
      push Not at hnot
      linarith
    have hterm1_nonneg : 0 ≤ 6561 * n ^ (5 / 3 : ℝ) / D ^ (8 / 3 : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg hD_pos.le _)
    have hterm2_nonneg : 0 ≤ 20 * n / D :=
      div_nonneg (mul_nonneg (by norm_num) hn_pos.le) hD_pos.le
    rcases hsplit with h1 | h2
    · have hs38_eq : s = s ^ (3 / 8 : ℝ) * s ^ (5 / 8 : ℝ) := by
        conv_lhs => rw [show s = s ^ (1 : ℝ) by rw [Real.rpow_one],
          show (1 : ℝ) = 3 / 8 + 5 / 8 by norm_num, Real.rpow_add hs_pos]
      have hs58_pos : 0 < s ^ (5 / 8 : ℝ) := Real.rpow_pos_of_pos hs_pos _
      have hs38_le : s ^ (3 / 8 : ℝ) ≤ 20 * n ^ (5 / 8 : ℝ) / D := by
        rw [le_div_iff₀ hD_pos]
        have hmul : ((1 / 4 : ℝ) * D * s ^ (3 / 8 : ℝ)) * s ^ (5 / 8 : ℝ) ≤
            (5 * n ^ (5 / 8 : ℝ)) * s ^ (5 / 8 : ℝ) := by
          calc ((1 / 4 : ℝ) * D * s ^ (3 / 8 : ℝ)) * s ^ (5 / 8 : ℝ)
              = (1 / 4 : ℝ) * D * (s ^ (3 / 8 : ℝ) * s ^ (5 / 8 : ℝ)) := by ring
            _ = (1 / 4 : ℝ) * D * s := by rw [← hs38_eq]
            _ ≤ 5 * (s ^ (5 / 8 : ℝ) * n ^ (5 / 8 : ℝ)) := h1
            _ = (5 * n ^ (5 / 8 : ℝ)) * s ^ (5 / 8 : ℝ) := by ring
        have hcancel := le_of_mul_le_mul_right hmul hs58_pos
        linarith
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hs_pos.le _) hs38_le
        (by norm_num : (0 : ℝ) ≤ 8 / 3)
      have hlhs : (s ^ (3 / 8 : ℝ)) ^ (8 / 3 : ℝ) = s := by
        rw [← Real.rpow_mul hs_pos.le, show (3 / 8 : ℝ) * (8 / 3 : ℝ) = 1 by norm_num,
          Real.rpow_one]
      have h20 : (20 : ℝ) ^ (8 / 3 : ℝ) ≤ 6561 := by
        have hbase : ((20 : ℝ) ^ (8 : ℝ)) ^ (1 / 3 : ℝ) ≤ ((6561 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          show (8 : ℝ) * (1 / 3 : ℝ) = 8 / 3 by norm_num,
          show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hbase
        exact hbase
      have hrhs :
          (20 * n ^ (5 / 8 : ℝ) / D) ^ (8 / 3 : ℝ) ≤ 6561 * n ^ (5 / 3 : ℝ) / D ^ (8 / 3 : ℝ) := by
        rw [Real.div_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)) hD_pos.le,
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le, show (5 / 8 : ℝ) * (8 / 3 : ℝ) = 5 / 3 by norm_num]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg hn_pos.le _))
          (Real.rpow_nonneg hD_pos.le _)
      rw [hlhs] at hrpow
      exact le_add_of_le_of_nonneg (hrpow.trans hrhs) hterm2_nonneg
    · have hs_ub : s ≤ 20 * n / D := by
        rw [le_div_iff₀ hD_pos]
        linarith
      exact le_add_of_nonneg_of_le hterm1_nonneg hs_ub

end HighDegree

/-! ### 2. Quadratic Degree Sum in Octagon-Free Graphs -/

section DegreeSquareSum

private lemma sum_range_two_pow (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma sum_geom_two_rpow_neg_two_thirds_le_three (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ)) ≤ 3 := by
  have hr_eq : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ)) = ((2 : ℝ) ^ (- (2 / 3 : ℝ))) ^ j := by
    intro j
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  simp_rw [hr_eq]
  set r : ℝ := (2 : ℝ) ^ (- (2 / 3 : ℝ))
  have hr_lt : r < 2 / 3 := by
    have hpow : r ^ (3 : ℝ) < (2 / 3 : ℝ) ^ (3 : ℝ) := by
      have hr3 : r ^ (3 : ℝ) = (1 / 4 : ℝ) := by
        dsimp [r]
        rw [← Real.rpow_mul (by positivity), show (- (2 / 3 : ℝ)) * 3 = -2 by norm_num]
        norm_num
      rw [hr3]
      norm_num
    by_contra hge
    push Not at hge
    have hmono := Real.rpow_le_rpow (by positivity) hge (by positivity : (0 : ℝ) ≤ 3)
    linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hgeom := geom_sum_eq (show r ≠ 1 by linarith) (M + 1)
  have hrpow_nonneg : 0 ≤ r ^ (M + 1) := by positivity
  have hsum_le : ∑ j ∈ Finset.range (M + 1), r ^ j ≤ 1 / (1 - r) := by
    rw [hgeom, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
  have h1r_ge : (1 / 3 : ℝ) ≤ 1 - r := by linarith
  have hinv_le : 1 / (1 - r) ≤ 3 := by
    rw [div_le_iff₀ h1r_pos]
    linarith
  exact hsum_le.trans hinv_le

/-- **Quadratic degree sum in $C_8$-free graphs**: there exists a constant $C_1 > 0$ such that
every finite $C_8$-free simple graph $G$ on $n = |V|$ vertices satisfies
$\sum_{v \in V} d_G(v)^2 \le C_1 \, n^2$. -/
theorem exists_sum_sq_degree_le_of_free_cycleGraph_eight.{u} :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∑ v : V, (G.degree v : ℝ) ^ 2 ≤ C₁ * (Fintype.card V : ℝ) ^ 2 := by
  refine ⟨410668, by positivity, fun {V} _ G _ hfree ↦ ?_⟩
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  by_cases hn0 : Fintype.card V = 0
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    simp [n]
  · have hn_ge1 : (1 : ℝ) ≤ n := by
      change (1 : ℝ) ≤ (Fintype.card V : ℝ)
      exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn_pos : 0 < n := by linarith
    set D₀ : ℝ := 288 * n ^ (1 / 4 : ℝ)
    set L : Finset V := Finset.univ.filter fun v : V ↦ (G.degree v : ℝ) < 2 * D₀
    set H : Finset V := Finset.univ.filter fun v : V ↦ 2 * D₀ ≤ (G.degree v : ℝ)
    have hsplit_V :
        ∑ v : V, (G.degree v : ℝ) ^ 2 =
          (∑ v ∈ L, (G.degree v : ℝ) ^ 2) + (∑ v ∈ H, (G.degree v : ℝ) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : V ↦ (G.degree v : ℝ) < 2 * D₀)]
      congr 2
      ext v
      simp [H]
    have hL_bd : ∑ v ∈ L, (G.degree v : ℝ) ^ 2 ≤ 331776 * n ^ 2 := by
      have hterm : ∀ v ∈ L, (G.degree v : ℝ) ^ 2 ≤ 331776 * n := by
        intro v hv
        have hlt : (G.degree v : ℝ) < 2 * D₀ := (Finset.mem_filter.mp hv).2
        have hd0 : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
        have hsq : (G.degree v : ℝ) ^ 2 ≤ (2 * D₀) ^ 2 := by nlinarith
        have hD₀_sq : (2 * D₀) ^ 2 = 331776 * n ^ (1 / 2 : ℝ) := by
          dsimp [D₀]
          calc (2 * (288 * n ^ (1 / 4 : ℝ))) ^ 2
              = 331776 * (n ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ)) := by ring
            _ = 331776 * n ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hn_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
        have hn12 : n ^ (1 / 2 : ℝ) ≤ n := by
          conv_rhs => rw [← Real.rpow_one n]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        linarith
      have hL_card : (#L : ℝ) ≤ n := by
        change (#L : ℝ) ≤ (Fintype.card V : ℝ)
        exact_mod_cast L.card_le_univ
      calc ∑ v ∈ L, (G.degree v : ℝ) ^ 2
          ≤ ∑ _ ∈ L, 331776 * n := Finset.sum_le_sum hterm
        _ = (#L : ℝ) * (331776 * n) := by simp
        _ ≤ n * (331776 * n) := mul_le_mul_of_nonneg_right hL_card (by positivity)
        _ = 331776 * n ^ 2 := by ring
    set M : ℕ := Nat.log 2 (Fintype.card V)
    set J : Finset ℕ := (Finset.range (M + 1)).filter fun j : ℕ ↦ D₀ ≤ (2 : ℝ) ^ j
    set B : ℕ → Finset V := fun j ↦
      H.filter fun v : V ↦ 2 ^ j ≤ G.degree v ∧ G.degree v < 2 ^ (j + 1)
    have hH_cover : ∀ v ∈ H, ∃ j ∈ J, v ∈ B j := by
      intro v hv
      have hge2D₀ : 2 * D₀ ≤ (G.degree v : ℝ) := (Finset.mem_filter.mp hv).2
      have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
      have hd_pos : 0 < G.degree v := by
        have : (0 : ℝ) < (G.degree v : ℝ) := by linarith
        exact Nat.cast_pos.mp this
      have hd_le_n : G.degree v ≤ Fintype.card V := (G.degree_lt_card_verts v).le
      refine ⟨Nat.log 2 (G.degree v), ?_, ?_⟩
      · simp only [J, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le (Nat.log_mono_right hd_le_n), ?_⟩
        have hlt2 : (G.degree v : ℝ) < 2 * (2 : ℝ) ^ Nat.log 2 (G.degree v) := by
          have hnat : G.degree v < 2 ^ (Nat.log 2 (G.degree v) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) _
          have hcast : (G.degree v : ℝ) < ((2 ^ (Nat.log 2 (G.degree v) + 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa [pow_succ', mul_comm] using hcast
        linarith
      · simp only [B, Finset.mem_filter]
        exact ⟨hv, Nat.pow_log_le_self 2 hd_pos.ne', Nat.lt_pow_succ_log_self (by decide) _⟩
    have hH_le_sum :
        ∑ v ∈ H, (G.degree v : ℝ) ^ 2 ≤ ∑ j ∈ J, ∑ v ∈ B j, (G.degree v : ℝ) ^ 2 := by
      calc ∑ v ∈ H, (G.degree v : ℝ) ^ 2
          ≤ ∑ v ∈ H, ∑ j ∈ J, if v ∈ B j then (G.degree v : ℝ) ^ 2 else 0 := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            obtain ⟨j₀, hj₀, hvj₀⟩ := hH_cover v hv
            have hsingle : (G.degree v : ℝ) ^ 2 ≤
                ∑ j ∈ J, if v ∈ B j then (G.degree v : ℝ) ^ 2 else 0 := by
              rw [← Finset.sum_erase_add _ _ hj₀]
              simp only [hvj₀, ↓reduceIte]
              exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
            exact hsingle
        _ = ∑ j ∈ J, ∑ v ∈ H, if v ∈ B j then (G.degree v : ℝ) ^ 2 else 0 := Finset.sum_comm
        _ = ∑ j ∈ J, ∑ v ∈ B j, (G.degree v : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext v
          simp [B]
    have hbucket_bd : ∀ j ∈ J,
        ∑ v ∈ B j, (G.degree v : ℝ) ^ 2 ≤
          26244 * n ^ (5 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ)) + 80 * n * (2 : ℝ) ^ j := by
      intro j hj
      have hjD₀ : D₀ ≤ (2 : ℝ) ^ j := (Finset.mem_filter.mp hj).2
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      set S_j := Finset.univ.filter fun v : V ↦ (2 : ℝ) ^ j ≤ (G.degree v : ℝ)
      have hB_sub : B j ⊆ S_j := by
        intro v hv
        have hv2 : 2 ^ j ≤ G.degree v := (Finset.mem_filter.mp hv).2.1
        simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and]
        exact_mod_cast hv2
      have hS_bd := card_filter_degree_ge_le_of_free_cycleGraph_eight G hfree h2j_pos hjD₀
      have hdeg_max : ∀ v ∈ B j, (G.degree v : ℝ) ^ 2 ≤ 4 * ((2 : ℝ) ^ j) ^ 2 := by
        intro v hv
        have hvlt : G.degree v < 2 ^ (j + 1) := (Finset.mem_filter.mp hv).2.2
        have hvltR : (G.degree v : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
          have : (G.degree v : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hvlt
          have hpow : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by push_cast; ring
          linarith
        have hd0 : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hcard_le : (#(B j) : ℝ) ≤ (#S_j : ℝ) := by
        exact_mod_cast Finset.card_le_card hB_sub
      calc ∑ v ∈ B j, (G.degree v : ℝ) ^ 2
          ≤ ∑ _ ∈ B j, 4 * ((2 : ℝ) ^ j) ^ 2 := Finset.sum_le_sum hdeg_max
        _ = (#(B j) : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) := by simp
        _ ≤ (#S_j : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ ≤ (6561 * n ^ (5 / 3 : ℝ) / ((2 : ℝ) ^ j) ^ (8 / 3 : ℝ) + 20 * n / (2 : ℝ) ^ j) *
              (4 * ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_right hS_bd (by positivity)
        _ = 26244 * n ^ (5 / 3 : ℝ) * (((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j) ^ (8 / 3 : ℝ)) +
              80 * n * (((2 : ℝ) ^ j) ^ 2 / (2 : ℝ) ^ j) := by ring
        _ = 26244 * n ^ (5 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ)) + 80 * n * (2 : ℝ) ^ j := by
          have hdiv1 : ((2 : ℝ) ^ j) ^ 2 / ((2 : ℝ) ^ j) ^ (8 / 3 : ℝ) =
              ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_sub h2j_pos]
            norm_num
          have hdiv2 : ((2 : ℝ) ^ j) ^ 2 / (2 : ℝ) ^ j = (2 : ℝ) ^ j := by
            field_simp [h2j_pos.ne']
          rw [hdiv1, hdiv2]
    have hH_bd : ∑ v ∈ H, (G.degree v : ℝ) ^ 2 ≤ 78892 * n ^ 2 := by
      have hn53 : n ^ (5 / 3 : ℝ) ≤ n ^ 2 := by
        conv_rhs => rw [← Real.rpow_natCast n 2]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hsum1 := sum_geom_two_rpow_neg_two_thirds_le_three M
      have hsum2 : ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ j ≤ 2 * n := by
        have hgeomR : ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ j =
            ((∑ j ∈ Finset.range (M + 1), 2 ^ j : ℕ) : ℝ) := by
          simp
        have h2M : 2 ^ M ≤ Fintype.card V := Nat.pow_log_le_self 2 hn0
        have h2M1 : ((∑ j ∈ Finset.range (M + 1), 2 ^ j : ℕ) : ℝ) ≤ 2 * n := by
          change ((∑ j ∈ Finset.range (M + 1), 2 ^ j : ℕ) : ℝ) ≤ 2 * (Fintype.card V : ℝ)
          exact_mod_cast (show ∑ j ∈ Finset.range (M + 1), 2 ^ j ≤ 2 * Fintype.card V by
            have := sum_range_two_pow (M + 1); rw [pow_succ'] at this; omega)
        linarith
      calc ∑ v ∈ H, (G.degree v : ℝ) ^ 2
          ≤ ∑ j ∈ J,
              (26244 * n ^ (5 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ)) + 80 * n * (2 : ℝ) ^ j) :=
            hH_le_sum.trans (Finset.sum_le_sum hbucket_bd)
        _ ≤ ∑ j ∈ Finset.range (M + 1),
              (26244 * n ^ (5 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ)) + 80 * n * (2 : ℝ) ^ j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = 26244 * n ^ (5 / 3 : ℝ) *
              (∑ j ∈ Finset.range (M + 1), ((2 : ℝ) ^ j) ^ (- (2 / 3 : ℝ))) +
              80 * n * (∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 26244 * n ^ 2 * 3 + 80 * n * (2 * n) := by
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left (a := (26244 : ℝ)) hn53 (by norm_num))
              hsum1 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            have hb := mul_le_mul_of_nonneg_left (a := 80 * n) hsum2 (by positivity)
            linarith
        _ = 78892 * n ^ 2 := by ring
    linarith

end DegreeSquareSum

/-! ### 3. Quadratic Codegree Sum in Octagon-Free Graphs -/

section CodegreeSquareSum

private lemma sum_sq_codegree_lt_eight_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C₁ : ℝ}
    (hdeg2 : ∑ w : V, (G.degree w : ℝ) ^ 2 ≤ C₁ * (Fintype.card V : ℝ) ^ 2) :
    ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (if #(G.neighborFinset u ∩ G.neighborFinset v) < 8 then
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) ≤
      7 * C₁ * (Fintype.card V : ℝ) ^ 2 := by
  have h1 : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
      (if #(G.neighborFinset u ∩ G.neighborFinset v) < 8 then
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) ≤
        7 * (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
    intro u v _
    split_ifs with hlt
    · have hle7 : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ 7 := by
        exact_mod_cast Nat.le_of_lt_succ hlt
      have hc0 : (0 : ℝ) ≤ (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · positivity
  have hsum_nat := G.sum_offDiag_card_commonNeighbors_eq_two_mul_sum_choose_two
  have hchoose_le :
      2 * ∑ w : V, (G.degree w).choose 2 ≤ ∑ w : V, G.degree w ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, sq]
    exact Nat.mul_le_mul_left (G.degree w) (Nat.sub_le (G.degree w) 1)
  have hsum_real :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ)) ≤
        ∑ w : V, (G.degree w : ℝ) ^ 2 := by
    have hcast :
        (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ)) ≤
          ((∑ w : V, G.degree w ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat ▸ hchoose_le
    simpa [Nat.cast_sum] using hcast
  calc ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (if #(G.neighborFinset u ∩ G.neighborFinset v) < 8 then
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0)
      ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (7 * (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ)) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ h1 u v hv
    _ = 7 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 7 * ∑ w : V, (G.degree w : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (a := (7 : ℝ)) hsum_real (by norm_num)
    _ ≤ 7 * (C₁ * (Fintype.card V : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (a := (7 : ℝ)) hdeg2 (by norm_num)
    _ = 7 * C₁ * (Fintype.card V : ℝ) ^ 2 := by ring

private lemma sum_sq_codegree_mid_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    (hn : 1 ≤ Fintype.card V) :
    ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (if 8 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤
            (Fintype.card V : ℝ) ^ (3 / 4 : ℝ) then
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) ≤
      2304 * (Fintype.card V : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  set R : ℕ := Nat.log 2 (Fintype.card V)
  set I : Finset ℕ := (Finset.range (R + 1)).filter fun r : ℕ ↦
    8 * (2 : ℝ) ^ r ≤ n ^ (3 / 4 : ℝ)
  have hcover : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
      8 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) →
      (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ n ^ (3 / 4 : ℝ) →
      ∃ r ∈ I,
        8 * 2 ^ r ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
          #(G.neighborFinset u ∩ G.neighborFinset v) < 8 * 2 ^ (r + 1) := by
    intro u v _ hge8 hle34
    set c := #(G.neighborFinset u ∩ G.neighborFinset v)
    have hc_le_n : c ≤ Fintype.card V :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (G.degree_lt_card_verts u).le
    have hdiv_pos : 0 < c / 8 := by omega
    have hdiv_le : c / 8 ≤ Fintype.card V := (Nat.div_le_self _ _).trans hc_le_n
    set r := Nat.log 2 (c / 8)
    have hr_lo : 2 ^ r ≤ c / 8 := Nat.pow_log_le_self 2 hdiv_pos.ne'
    have hr_hi : c / 8 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hc_lo : 8 * 2 ^ r ≤ c := by omega
    have hc_hi : c < 8 * 2 ^ (r + 1) := by omega
    refine ⟨r, ?_, hc_lo, hc_hi⟩
    simp only [I, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.log_mono_right hdiv_le), ?_⟩
    have hc_loR : 8 * (2 : ℝ) ^ r ≤ (c : ℝ) := by exact_mod_cast hc_lo
    exact hc_loR.trans hle34
  have hbucket_bd : ∀ r ∈ I,
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        if 8 * 2 ^ r ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
            #(G.neighborFinset u ∩ G.neighborFinset v) < 8 * 2 ^ (r + 1) then
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) ≤
        1152 * n ^ (5 / 4 : ℝ) * (8 * (2 : ℝ) ^ r) := by
    intro r _
    set t : ℕ := 8 * 2 ^ r
    have ht_ge8 : 8 ≤ t := Nat.le_mul_of_pos_right 8 (Nat.two_pow_pos r)
    have hpair_bd : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
        (if t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
            #(G.neighborFinset u ∩ G.neighborFinset v) < 8 * 2 ^ (r + 1) then
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) ≤
          if (G.codegreeGraph t).Adj u v then 4 * (t : ℝ) ^ 2 else 0 := by
      intro u v hv
      have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      split_ifs with h1 h2 h2
      · have hlt : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ 2 * (t : ℝ) := by
          have : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) <
              ((8 * 2 ^ (r + 1) : ℕ) : ℝ) := by
            exact_mod_cast h1.2
          have ht2 : ((8 * 2 ^ (r + 1) : ℕ) : ℝ) = 2 * (t : ℝ) := by
            dsimp [t]; push_cast; rw [pow_succ']; ring
          linarith
        have hc0 : (0 : ℝ) ≤ (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := Nat.cast_nonneg _
        nlinarith
      · exfalso
        apply h2
        rw [codegreeGraph_adj, ncard_commonNeighbors_eq_card_neighborFinset_inter]
        exact ⟨hne, h1.1⟩
      · positivity
      · exact le_rfl
    have hsum_adj :
        (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          if (G.codegreeGraph t).Adj u v then (4 * (t : ℝ) ^ 2) else 0) =
          (2 * #(G.codegreeGraph t).edgeFinset : ℝ) * (4 * (t : ℝ) ^ 2) := by
      have hrow : ∀ u : V,
          (∑ v ∈ Finset.univ.erase u,
            if (G.codegreeGraph t).Adj u v then (4 * (t : ℝ) ^ 2) else 0) =
            ((G.codegreeGraph t).degree u : ℝ) * (4 * (t : ℝ) ^ 2) := by
        intro u
        have her :
            (∑ v ∈ Finset.univ.erase u,
              if (G.codegreeGraph t).Adj u v then (4 * (t : ℝ) ^ 2) else 0) =
              ∑ v : V, if (G.codegreeGraph t).Adj u v then (4 * (t : ℝ) ^ 2) else 0 := by
          rw [← Finset.sum_erase_add (a := u) (h := Finset.mem_univ u)]
          simp
        rw [her, ← (G.codegreeGraph t).card_neighborFinset_eq_degree]
        have hflt : (G.codegreeGraph t).neighborFinset u =
            Finset.univ.filter fun v ↦ (G.codegreeGraph t).Adj u v := by
          ext v; simp [mem_neighborFinset]
        rw [hflt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hrow, ← Finset.sum_mul]
      congr 1
      exact_mod_cast (G.codegreeGraph t).sum_degrees_eq_twice_card_edges
    have hbudget : (t : ℝ) * (#(G.codegreeGraph t).edgeFinset : ℝ) ≤ 144 * n ^ (5 / 4 : ℝ) := by
      have h1 : (t : ℝ) * (#(G.codegreeGraph t).edgeFinset : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast mul_card_edgeFinset_codegreeGraph_le G hfree ht_ge8
      have h2 := card_edgeFinset_le_of_free_cycleGraph_two_mul (hk := (by decide : 2 ≤ 4)) hfree
      norm_num at h2
      linarith
    calc (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          if 8 * 2 ^ r ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
              #(G.neighborFinset u ∩ G.neighborFinset v) < 8 * 2 ^ (r + 1) then
            (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0)
        ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            if (G.codegreeGraph t).Adj u v then 4 * (t : ℝ) ^ 2 else 0 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ hpair_bd u v hv
      _ = 8 * (t : ℝ) * ((t : ℝ) * (#(G.codegreeGraph t).edgeFinset : ℝ)) := by
          rw [hsum_adj]; ring
      _ ≤ 8 * (t : ℝ) * (144 * n ^ (5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (a := 8 * (t : ℝ)) hbudget (by positivity)
      _ = 1152 * n ^ (5 / 4 : ℝ) * (8 * (2 : ℝ) ^ r) := by
          dsimp [t]; simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; ring
  have hI_sum : ∑ r ∈ I, 8 * (2 : ℝ) ^ r ≤ 2 * n ^ (3 / 4 : ℝ) := by
    by_cases hI_ne : I.Nonempty
    · set rmax := I.max' hI_ne
      have hrmax_mem : rmax ∈ I := Finset.max'_mem I hI_ne
      have hrmax_bd : 8 * (2 : ℝ) ^ rmax ≤ n ^ (3 / 4 : ℝ) := (Finset.mem_filter.mp hrmax_mem).2
      have hsub : I ⊆ Finset.range (rmax + 1) := fun r hr ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I r hr))
      have hgeom : ∑ r ∈ Finset.range (rmax + 1), 8 * (2 : ℝ) ^ r ≤ 2 * (8 * (2 : ℝ) ^ rmax) := by
        rw [← Finset.mul_sum]
        have hg : ∑ r ∈ Finset.range (rmax + 1), (2 : ℝ) ^ r =
            ((∑ r ∈ Finset.range (rmax + 1), 2 ^ r : ℕ) : ℝ) := by
          simp
        have hnat : ∑ r ∈ Finset.range (rmax + 1), 2 ^ r ≤ 2 * 2 ^ rmax := by
          have := sum_range_two_pow (rmax + 1); rw [pow_succ'] at this; omega
        have hcast : ((∑ r ∈ Finset.range (rmax + 1), 2 ^ r : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ rmax := by
          exact_mod_cast hnat
        linarith
      calc ∑ r ∈ I, 8 * (2 : ℝ) ^ r
          ≤ ∑ r ∈ Finset.range (rmax + 1), 8 * (2 : ℝ) ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ 2 * (8 * (2 : ℝ) ^ rmax) := hgeom
        _ ≤ 2 * n ^ (3 / 4 : ℝ) := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI_ne, Finset.sum_empty]
      positivity
  calc ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (if 8 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
            (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ n ^ (3 / 4 : ℝ) then
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0)
      ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u, ∑ r ∈ I,
          (if 8 * 2 ^ r ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
              #(G.neighborFinset u ∩ G.neighborFinset v) < 8 * 2 ^ (r + 1) then
            (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
        split_ifs with hmid
        · obtain ⟨r₀, hr₀, hrange⟩ := hcover u v hv hmid.1 hmid.2
          rw [← Finset.sum_erase_add _ _ hr₀]
          simp only [hrange, and_self, ↓reduceIte]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
        · exact Finset.sum_nonneg fun _ _ ↦ by positivity
    _ = ∑ r ∈ I, ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (if 8 * 2 ^ r ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
              #(G.neighborFinset u ∩ G.neighborFinset v) < 8 * 2 ^ (r + 1) then
            (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ ≤ ∑ r ∈ I, 1152 * n ^ (5 / 4 : ℝ) * (8 * (2 : ℝ) ^ r) := Finset.sum_le_sum hbucket_bd
    _ = 1152 * n ^ (5 / 4 : ℝ) * ∑ r ∈ I, 8 * (2 : ℝ) ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ 1152 * n ^ (5 / 4 : ℝ) * (2 * n ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (a := 1152 * n ^ (5 / 4 : ℝ)) hI_sum (by positivity)
    _ = 2304 * (n ^ (5 / 4 : ℝ) * n ^ (3 / 4 : ℝ)) := by ring
    _ = 2304 * n ^ 2 := by
        rw [← Real.rpow_add hn_pos]
        norm_num

private lemma sum_sq_codegree_high_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    (hn : 331776 ≤ Fintype.card V) :
    ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      (if (Fintype.card V : ℝ) ^ (3 / 4 : ℝ) <
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) then
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) ≤
      (144 * 6581 ^ 2 + 5 * 6581 + 5) ^ 2 * (Fintype.card V : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ge : (331776 : ℝ) ≤ n := by
    change (331776 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have hn_ge1 : (1 : ℝ) ≤ n := by linarith
  set H₃ : Finset V := Finset.univ.filter fun u : V ↦ n ^ (3 / 4 : ℝ) < (G.degree u : ℝ)
  set S₃ : Finset V := Finset.univ.filter fun u : V ↦ n ^ (3 / 4 : ℝ) ≤ (G.degree u : ℝ)
  have hH₃_sub : H₃ ⊆ S₃ := fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.le⟩
  have hD_lb : 288 * n ^ (1 / 4 : ℝ) ≤ n ^ (3 / 4 : ℝ) := by
    have h576 : (576 : ℝ) ^ (2 : ℝ) ≤ n := by norm_num; exact hn_ge
    have hn12 : (576 : ℝ) ≤ n ^ (1 / 2 : ℝ) := by
      have hsq := Real.rpow_le_rpow (by positivity) h576 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hsq
    have hexp : n ^ (3 / 4 : ℝ) = n ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
    rw [hexp]
    nlinarith [show (0 : ℝ) ≤ n ^ (1 / 4 : ℝ) by positivity]
  have hS₃_bd := card_filter_degree_ge_le_of_free_cycleGraph_eight G hfree (by positivity) hD_lb
  have hH₃_card : (#H₃ : ℝ) ≤ 6581 * n ^ (1 / 4 : ℝ) := by
    have hle : (#H₃ : ℝ) ≤ (#S₃ : ℝ) := by exact_mod_cast Finset.card_le_card hH₃_sub
    have hterm1 : 6561 * n ^ (5 / 3 : ℝ) / (n ^ (3 / 4 : ℝ)) ^ (8 / 3 : ℝ) ≤
        6561 * n ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hn_pos.le, show (3 / 4 : ℝ) * (8 / 3 : ℝ) = 2 by norm_num,
        Real.rpow_two n, div_le_iff₀ (by positivity)]
      have hexp : n ^ (5 / 3 : ℝ) ≤ n ^ (1 / 4 : ℝ) * n ^ 2 := by
        conv_rhs => rw [← Real.rpow_natCast n 2]
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      linarith
    have hterm2 : 20 * n / n ^ (3 / 4 : ℝ) = 20 * n ^ (1 / 4 : ℝ) := by
      have hn1 : n = n ^ (1 / 4 : ℝ) * n ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
      have hn34_ne : n ^ (3 / 4 : ℝ) ≠ 0 := by positivity
      calc 20 * n / n ^ (3 / 4 : ℝ)
          = (20 * n ^ (1 / 4 : ℝ)) * n ^ (3 / 4 : ℝ) / n ^ (3 / 4 : ℝ) := by
              conv_lhs => arg 1; rw [hn1]
              ring
        _ = 20 * n ^ (1 / 4 : ℝ) := mul_div_cancel_right₀ _ hn34_ne
    linarith
  have hH₃_deg_sum : ∑ u ∈ H₃, (G.degree u : ℝ) ≤ (144 * 6581 ^ 2 + 5 * 6581 + 5) * n := by
    have hsub := sum_degree_subset_le_of_free_cycleGraph_eight hfree H₃
    rw [Nat.cast_sum] at hsub
    have h1 : (#H₃ : ℝ) ^ (5 / 4 : ℝ) ≤ 6581 ^ 2 * n := by
      have hp : (#H₃ : ℝ) ^ (5 / 4 : ℝ) ≤ (6581 * n ^ (1 / 4 : ℝ)) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hH₃_card (by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        show (1 / 4 : ℝ) * (5 / 4 : ℝ) = 5 / 16 by norm_num] at hp
      have h6581 : (6581 : ℝ) ^ (5 / 4 : ℝ) ≤ 6581 ^ 2 := by
        conv_rhs => rw [← Real.rpow_natCast (6581 : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hn516 : n ^ (5 / 16 : ℝ) ≤ n := by
        conv_rhs => rw [← Real.rpow_one n]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      exact hp.trans (mul_le_mul h6581 hn516 (by positivity) (by positivity))
    have h2 : ((#H₃ : ℝ) * n) ^ (5 / 8 : ℝ) ≤ 6581 * n := by
      have hp : ((#H₃ : ℝ) * n) ^ (5 / 8 : ℝ) ≤ (6581 * n ^ (1 / 4 : ℝ) * n) ^ (5 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hH₃_card hn_pos.le)
          (by positivity)
      have hrew : (6581 : ℝ) * n ^ (1 / 4 : ℝ) * n = 6581 * n ^ (5 / 4 : ℝ) := by
        calc (6581 : ℝ) * n ^ (1 / 4 : ℝ) * n
            = 6581 * (n ^ (1 / 4 : ℝ) * n ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 6581 * n ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_add hn_pos, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num]
      have hrhs_eq :
          (6581 * n ^ (5 / 4 : ℝ)) ^ (5 / 8 : ℝ) = 6581 ^ (5 / 8 : ℝ) * n ^ (25 / 32 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
          show (5 / 4 : ℝ) * (5 / 8 : ℝ) = 25 / 32 by norm_num]
      rw [hrew, hrhs_eq] at hp
      have h6581 : (6581 : ℝ) ^ (5 / 8 : ℝ) ≤ 6581 := by
        conv_rhs => rw [← Real.rpow_one (6581 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hn2532 : n ^ (25 / 32 : ℝ) ≤ n := by
        conv_rhs => rw [← Real.rpow_one n]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      exact hp.trans (mul_le_mul h6581 hn2532 (by positivity) (by positivity))
    linarith
  have hpair_bd : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
      (if n ^ (3 / 4 : ℝ) < (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) then
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) ≤
        if u ∈ H₃ ∧ v ∈ H₃ then (G.degree u : ℝ) * (G.degree v : ℝ) else 0 := by
    intro u v _
    split_ifs with hgt hmem hmem
    · have hle_u : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ (G.degree u : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have hle_v : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ (G.degree v : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hc0 : (0 : ℝ) ≤ (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · exfalso
      apply hmem
      have hle_u : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ (G.degree u : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have hle_v : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ (G.degree v : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt.trans_le hle_u⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt.trans_le hle_v⟩⟩
    · positivity
    · exact le_rfl
  have hinner : ∀ u : V,
      (∑ v : V, if u ∈ H₃ ∧ v ∈ H₃ then (G.degree u : ℝ) * (G.degree v : ℝ) else 0) =
        if u ∈ H₃ then (G.degree u : ℝ) * ∑ v ∈ H₃, (G.degree v : ℝ) else 0 := by
    intro u
    by_cases hu : u ∈ H₃
    · simp [hu, Finset.mul_sum]
    · simp [hu]
  calc ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (if n ^ (3 / 4 : ℝ) < (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) then
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0)
      ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          if u ∈ H₃ ∧ v ∈ H₃ then (G.degree u : ℝ) * (G.degree v : ℝ) else 0 :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ hpair_bd u v hv
    _ ≤ ∑ u : V, ∑ v : V,
          if u ∈ H₃ ∧ v ∈ H₃ then (G.degree u : ℝ) * (G.degree v : ℝ) else 0 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← Finset.sum_erase_add (a := u) (h := Finset.mem_univ u)]
        exact le_add_of_nonneg_right (by positivity)
    _ = (∑ u ∈ H₃, (G.degree u : ℝ)) ^ 2 := by
        simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.sum_mul, sq]
    _ ≤ ((144 * 6581 ^ 2 + 5 * 6581 + 5) * n) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hH₃_deg_sum 2
    _ = (144 * 6581 ^ 2 + 5 * 6581 + 5) ^ 2 * n ^ 2 := by ring

/-- **Quadratic codegree sum in $C_8$-free graphs**: there exists a constant $C_2 > 0$ such that
every finite $C_8$-free simple graph $G$ on $n = |V|$ vertices satisfies
$\sum_{u \in V} \sum_{v \in V \setminus \{u\}} |N_G(u) \cap N_G(v)|^2 \le C_2 \, n^2$. -/
theorem exists_sum_sq_codegree_le_of_free_cycleGraph_eight.{u} :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 ≤
          C₂ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₁, _, hdeg2_all⟩ := exists_sum_sq_degree_le_of_free_cycleGraph_eight.{u}
  set C₂ : ℝ := max (331776 ^ 2) (7 * C₁ + 2304 + (144 * 6581 ^ 2 + 5 * 6581 + 5) ^ 2)
  refine ⟨C₂, by positivity, fun {V} _ _ G _ hfree ↦ ?_⟩
  set n : ℝ := (Fintype.card V : ℝ)
  by_cases hn_small : Fintype.card V < 331776
  · have hn_le : n ≤ 331776 := by
      change (Fintype.card V : ℝ) ≤ 331776
      exact_mod_cast hn_small.le
    have hpair : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 ≤ n ^ 2 := by
      intro u v _
      have hc : (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ n := by
        have hnat : #(G.neighborFinset u ∩ G.neighborFinset v) ≤ Fintype.card V :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) (G.degree_lt_card_verts u).le
        change (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ (Fintype.card V : ℝ)
        exact_mod_cast hnat
      have hc0 : 0 ≤ (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have herase_le : ∀ u : V, (#(Finset.univ.erase u) : ℝ) ≤ n := fun u ↦ by
      change (#(Finset.univ.erase u) : ℝ) ≤ (Fintype.card V : ℝ)
      exact_mod_cast (Finset.univ.erase u).card_le_univ
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hn2 : n ^ 2 ≤ 331776 ^ 2 := by nlinarith
    calc ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2
        ≤ ∑ u : V, ∑ _ ∈ Finset.univ.erase u, n ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ hpair u v hv
      _ ≤ ∑ _ : V, n * n ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (herase_le u) (sq_nonneg n)
      _ = n ^ 2 * n ^ 2 := by simp [n]; ring
      _ ≤ 331776 ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hn2 (sq_nonneg n)
      _ ≤ C₂ * n ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg n)
  · have hn_ge : 331776 ≤ Fintype.card V := not_lt.mp hn_small
    have hsplit :
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 =
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            if #(G.neighborFinset u ∩ G.neighborFinset v) < 8 then
              (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) +
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            if 8 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧
                (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ n ^ (3 / 4 : ℝ) then
              (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) +
          (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            if n ^ (3 / 4 : ℝ) < (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) then
              (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      set x := (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ)
      by_cases h1 : #(G.neighborFinset u ∩ G.neighborFinset v) < 8
      · have hnot2 : ¬ (8 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) ∧ x ≤ n ^ (3 / 4 : ℝ)) :=
          fun h ↦ absurd h1 (not_lt.mpr h.1)
        have hnot3 : ¬ n ^ (3 / 4 : ℝ) < x := by
          have hx8 : x ≤ 8 := by
            change (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ≤ 8
            exact_mod_cast h1.le
          have hn34 : (8 : ℝ) ≤ n ^ (3 / 4 : ℝ) := by
            have hn_geR : (331776 : ℝ) ≤ n := by
              change (331776 : ℝ) ≤ (Fintype.card V : ℝ)
              exact_mod_cast hn_ge
            have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ n := by norm_num; linarith
            have hpow := Real.rpow_le_rpow (by positivity) h16 (by positivity : (0 : ℝ) ≤ 3 / 4)
            rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (3 / 4 : ℝ) = 3 by norm_num] at hpow
            norm_num at hpow
            exact hpow
          linarith
        simp [h1, hnot2, hnot3, x]
      · by_cases h2 : x ≤ n ^ (3 / 4 : ℝ)
        · have hge8 : 8 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) := not_lt.mp h1
          have hnot3 : ¬ n ^ (3 / 4 : ℝ) < x := not_lt.mpr h2
          simp [h1, hge8, h2, hnot3, x]
        · have hgt3 : n ^ (3 / 4 : ℝ) < x := not_le.mp h2
          simp [h1, h2, hgt3, x]
    have hb1 := sum_sq_codegree_lt_eight_le G (hdeg2_all G hfree)
    have hb2 := sum_sq_codegree_mid_le G hfree (by omega)
    have hb3 := sum_sq_codegree_high_le G hfree hn_ge
    have hC₂_ge : 7 * C₁ + 2304 + (144 * 6581 ^ 2 + 5 * 6581 + 5) ^ 2 ≤ C₂ := le_max_right _ _
    have hsum_le :
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 ≤
          (7 * C₁ + 2304 + (144 * 6581 ^ 2 + 5 * 6581 + 5) ^ 2) * n ^ 2 := by
      linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hC₂_ge (sq_nonneg n))

end CodegreeSquareSum

/-! ### 4. Four-Cycle Counts and Generalized Turán Bounds -/

section GeneralizedTuranBound

/-- **Gerbner–Győri–Methuku–Vizer $C_4$-count bound in $C_8$-free graphs**: there exists a
constant $C > 0$ such that every finite $C_8$-free simple graph $G$ on $n = |V|$ vertices satisfies
$G.\mathrm{copyCount}\ (\mathrm{cycleGraph}\ 4) \le C \, n^2$. -/
theorem exists_copyCount_cycleGraph_four_le_of_free_cycleGraph_eight.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        (cycleGraph 8).Free G →
        (G.copyCount (cycleGraph 4) : ℝ) ≤ C * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hcodeg2⟩ := exists_sum_sq_codegree_le_of_free_cycleGraph_eight.{u}
  refine ⟨C₂ / 8, by positivity, fun {V} _ G hfree ↦ ?_⟩
  classical
  have h4 := G.four_mul_copyCount_cycleGraph_four_eq_sum_choose_two
  have h8_nat :
      8 * G.copyCount (cycleGraph 4) ≤
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v)) ^ 2 := by
    calc 8 * G.copyCount (cycleGraph 4)
        = 2 * (4 * G.copyCount (cycleGraph 4)) := by ring
      _ = ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            2 * (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := by
          rw [h4, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (#(G.neighborFinset u ∩ G.neighborFinset v)) ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, sq]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  have h8_real :
      8 * (G.copyCount (cycleGraph 4) : ℝ) ≤
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 := by
    have hcast :
        ((8 * G.copyCount (cycleGraph 4) : ℕ) : ℝ) ≤
          ((∑ u : V, ∑ v ∈ Finset.univ.erase u,
            (#(G.neighborFinset u ∩ G.neighborFinset v)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h8_nat
    simpa [Nat.cast_sum] using hcast
  have hbd := h8_real.trans (hcodeg2 G hfree)
  linarith

/-- **Quadratic upper bound on $\mathrm{ex}(n, C_4, C_8)$**: there exists $C > 0$ such that
$\mathrm{ex}(n, C_4, C_8) \le C \, n^2$ for every $n \in \mathbb{N}$. -/
theorem generalizedExtremalNumber_cycleGraph_four_eight_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        (generalizedExtremalNumber n (cycleGraph 4) (cycleGraph 8) : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨C, hC_pos, hcopy⟩ := exists_copyCount_cycleGraph_four_le_of_free_cycleGraph_eight.{0}
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hnonneg : 0 ≤ C * (n : ℝ) ^ 2 := by positivity
  by_cases hex0 : generalizedExtremalNumber n (cycleGraph 4) (cycleGraph 8) = 0
  · simp [hex0, hnonneg]
  · obtain ⟨G, hfree, heq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber
      (n := n) (H := cycleGraph 4) (F := cycleGraph 8) ⟨⊥, fun ⟨f⟩ ↦ by
        have hadj := f.toHom.map_adj (by decide : (cycleGraph 8).Adj 0 1)
        exact hadj⟩
    rw [← heq]
    simpa only [Fintype.card_fin] using hcopy G hfree

/-- **Quadratic upper bound on $\mathrm{ex}_{\mathrm{bip}}(n, C_4, C_8)$**: there exists $C > 0$
such that $\mathrm{ex}_{\mathrm{bip}}(n, C_4, C_8) \le C \, n^2$ for every $n \in \mathbb{N}$. -/
theorem bipartiteGeneralizedExtremalNumber_cycleGraph_four_eight_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        (bipartiteGeneralizedExtremalNumber n (cycleGraph 4) (cycleGraph 8) : ℝ) ≤
          C * (n : ℝ) ^ 2 := by
  obtain ⟨C, hC_pos, hbound⟩ := generalizedExtremalNumber_cycleGraph_four_eight_le
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hle : (bipartiteGeneralizedExtremalNumber n (cycleGraph 4) (cycleGraph 8) : ℝ) ≤
      (generalizedExtremalNumber n (cycleGraph 4) (cycleGraph 8) : ℝ) := by
    exact_mod_cast bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber n
      (cycleGraph 4) (cycleGraph 8)
  exact hle.trans (hbound n)

/-- **Asymptotic Gerbner–Győri–Methuku–Vizer bound**:
$\mathrm{ex}(n, C_4, C_8) = O(n^2)$ as $n \to \infty$. -/
theorem isBigO_generalizedExtremalNumber_cycleGraph_four_eight :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (cycleGraph 4) (cycleGraph 8) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  obtain ⟨C, _, hbound⟩ := generalizedExtremalNumber_cycleGraph_four_eight_le
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound n

/-- **Asymptotic bipartite Gerbner–Győri–Methuku–Vizer bound**:
$\mathrm{ex}_{\mathrm{bip}}(n, C_4, C_8) = O(n^2)$ as $n \to \infty$. -/
theorem isBigO_bipartiteGeneralizedExtremalNumber_cycleGraph_four_eight :
    (fun n : ℕ ↦ (bipartiteGeneralizedExtremalNumber n (cycleGraph 4) (cycleGraph 8) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  obtain ⟨C, _, hbound⟩ := bipartiteGeneralizedExtremalNumber_cycleGraph_four_eight_le
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound n

end GeneralizedTuranBound

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: $K_{2, 2}$ (`completeBipartiteGraph (Fin 2) (Fin 2)`) contains exactly `1`
unlabelled copy of $C_4$. -/
theorem copyCount_cycleGraph_four_completeBipartiteGraph_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).copyCount (cycleGraph 4) = 1 := by
  have h := copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin 2 2 (ℓ := 2) (by decide)
  norm_num [Nat.descFactorial_succ] at h
  exact h

/-- Positive freeness witness: $K_{2, 2}$ is $C_8$-free. -/
theorem free_cycleGraph_eight_completeBipartiteGraph_fin_two :
    (cycleGraph 8).Free (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  free_cycleGraph_two_mul_completeBipartiteGraph_fin (a := 2) (b := 2) (k := 4) (by decide)

/-- Positive extremal lower-bound witness: $1 \le \mathrm{ex}_{\mathrm{bip}}(4, C_4, C_8)$. -/
theorem one_le_bipartiteGeneralizedExtremalNumber_four_eight :
    1 ≤ bipartiteGeneralizedExtremalNumber 4 (cycleGraph 4) (cycleGraph 8) := by
  simpa only [copyCount_cycleGraph_four_completeBipartiteGraph_fin_two] using
    copyCount_le_bipartiteGeneralizedExtremalNumber (n := 4) (H := cycleGraph 4)
      (F := cycleGraph 8) (G := completeBipartiteGraph (Fin 2) (Fin 2)) (by decide)
      (IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2))
      free_cycleGraph_eight_completeBipartiteGraph_fin_two

/-- Positive extremal lower-bound witness: $1 \le \mathrm{ex}(4, C_4, C_8)$. -/
theorem one_le_generalizedExtremalNumber_four_eight :
    1 ≤ generalizedExtremalNumber 4 (cycleGraph 4) (cycleGraph 8) :=
  one_le_bipartiteGeneralizedExtremalNumber_four_eight.trans
    (bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber 4 _ _)

/-- Sharpness witness: $K_{4, 4}$ (`completeBipartiteGraph (Fin 4) (Fin 4)`) is not $C_8$-free. -/
theorem not_free_cycleGraph_eight_completeBipartiteGraph_fin_four :
    ¬ (cycleGraph 8).Free (completeBipartiteGraph (Fin 4) (Fin 4)) := fun hfree ↦ by
  have hzero := copyCount_eq_zero.mpr hfree
  have hcnt := copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin 4 4 (ℓ := 4) (by decide)
  rw [show 2 * 4 = 8 from rfl] at hcnt
  rw [hcnt] at hzero
  norm_num [Nat.descFactorial_succ] at hzero

end Witnesses

end SimpleGraph
