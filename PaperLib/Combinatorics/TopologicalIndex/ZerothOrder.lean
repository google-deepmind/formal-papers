/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Zeroth-Order General Randić Index and Discrete Power Majorization

Theory (under standard Lean axioms) of the zeroth-order general Randić index on finite simple
graphs and discrete balanced-tuple power-sum majorization:

1. **Zeroth-order general Randić index (`SimpleGraph.genZerothOrderRandicIndex`)**:
   Properties of ${}^0\!R_\alpha(G) = \sum_{v \in V} d_v^\alpha$ for $\alpha \in \mathbb{R}$,
   with `⊥` (`α ≠ 0` and `α = 0`), `⊤`, special values at `α = 0, 1, 2, 3` (including bridges to
   `2 * #G.edgeFinset`, `G.firstZagrebIndex`, and `G.forgottenIndex`), subgraph monotonicity/
   antitonicity, `[δ, Δ]` bounds, regular graphs, and exact formulas on `pathGraph`, `starGraph`,
   and `clawGraph`.
2. **Discrete power-sum transfer and `Real.balancedRpowSum`**:
   Strict monotonicity/antitonicity of $t \mapsto (t + 1)^\alpha - t^\alpha$ on $(0, \infty)$ for
   $\alpha \in (0, 1)$ and $\alpha \in (-\infty, 0) \cup (1, \infty)$, one-step discrete transfer
   inequalities, linear-increment telescoping inequalities (`rpow_sub_two_mul_rpow_three_sub_two`,
   `rpow_add_sub_two_lt_mul_two_rpow`, `three_rpow_sub_two_mul_two_rpow_add_one_lt_zero`,
   `three_rpow_sub_two_mul_two_rpow_add_one_pos`), balanced-tuple power sums
   `Real.balancedRpowSum`, general balanced-sum optimality with equality characterization, two-part
   balanced transfer monotonicity, and global graph bounds via `2 * #G.edgeFinset`.
3. **Concrete `[Nontrivial]` witnesses**:
   Explicit evaluations and comparisons between `pathGraph 4` and `clawGraph 3` (both for general
   `0 < α < 1` vs `α < 0 ∨ 1 < α` and specifically at `α = 1 / 2` and `α = 2`), together with
   `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.genZerothOrderRandicIndex_bot`,
  `SimpleGraph.genZerothOrderRandicIndex_zero`,
  `SimpleGraph.genZerothOrderRandicIndex_one_eq_twice_card_edgeFinset`,
  `SimpleGraph.genZerothOrderRandicIndex_two_eq_firstZagrebIndex`,
  `SimpleGraph.IsRegularOfDegree.genZerothOrderRandicIndex_eq`,
  `SimpleGraph.genZerothOrderRandicIndex_top`,
  `SimpleGraph.degree_pathGraph_interior`, `SimpleGraph.genZerothOrderRandicIndex_pathGraph`,
  `SimpleGraph.genZerothOrderRandicIndex_starGraph`,
  `SimpleGraph.genZerothOrderRandicIndex_clawGraph`.
- `Real.strictAntiOn_rpow_add_one_sub_rpow`, `Real.strictMonoOn_rpow_add_one_sub_rpow`,
  `Real.rpow_add_rpow_lt_transfer`, `Real.rpow_transfer_lt_add_rpow`,
  `Real.rpow_sub_two_mul_rpow_three_sub_two`,
  `Real.rpow_sub_two_mul_rpow_three_sub_two_le_zero`,
  `Real.rpow_sub_two_mul_rpow_three_sub_two_lt_zero`,
  `Real.rpow_sub_two_mul_rpow_three_sub_two_nonneg`,
  `Real.rpow_sub_two_mul_rpow_three_sub_two_pos`,
  `Real.rpow_add_sub_two_lt_mul_two_rpow`, `Real.mul_two_rpow_lt_rpow_add_sub_two`,
  `Real.three_rpow_sub_two_mul_two_rpow_add_one_lt_zero`,
  `Real.three_rpow_sub_two_mul_two_rpow_add_one_pos`.
- `Real.balancedRpowSum`, `Real.balancedRpowSum_succ`, `Real.balancedRpowSum_eq_of_isBalanced`,
  `Real.sum_rpow_le_balancedRpowSum`, `Real.sum_rpow_eq_balancedRpowSum_iff`,
  `Real.balancedRpowSum_le_sum_rpow`, `Real.balancedRpowSum_eq_sum_rpow_iff`,
  `Real.balancedRpowSum_add_balancedRpowSum_step_eq`.
- `SimpleGraph.genZerothOrderRandicIndex_le_balancedRpowSum`,
  `SimpleGraph.balancedRpowSum_le_genZerothOrderRandicIndex`,
  `SimpleGraph.genZerothOrderRandicIndex_clawGraph_three_half_lt_pathGraph_four_half`,
  `SimpleGraph.genZerothOrderRandicIndex_pathGraph_four_two_lt_clawGraph_three_two`,
  `SimpleGraph.genZerothOrderRandicIndex_top_fin_three`.

## References

* Chang Liu, Jianping Li, *Sharp bounds on the zeroth-order general Randi\'c index of trees in
  terms of domination number*, arXiv:2103.15288 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Zeroth-Order General Randić Index (`SimpleGraph.genZerothOrderRandicIndex`) -/

namespace SimpleGraph

section ZerothDefs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp, grind =] theorem genZerothOrderRandicIndex_zero :
    G.genZerothOrderRandicIndex 0 = (Fintype.card V : ℝ) := by
  simp [genZerothOrderRandicIndex_eq_sum]

@[simp, grind =] theorem genZerothOrderRandicIndex_bot {α : ℝ} (hα : α ≠ 0) :
    (⊥ : SimpleGraph V).genZerothOrderRandicIndex α = 0 := by
  simp [genZerothOrderRandicIndex_eq_sum, Real.zero_rpow hα]

/-- Evaluation of `genZerothOrderRandicIndex` on `⊥` at $\alpha = 0$. -/
theorem genZerothOrderRandicIndex_bot_zero :
    (⊥ : SimpleGraph V).genZerothOrderRandicIndex 0 = (Fintype.card V : ℝ) :=
  genZerothOrderRandicIndex_zero ⊥

/-- Unconditional nonnegativity: $0 \le R_\alpha^0(G)$ for every $\alpha \in \mathbb{R}$. -/
theorem genZerothOrderRandicIndex_nonneg (α : ℝ) : 0 ≤ G.genZerothOrderRandicIndex α :=
  Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (Nat.cast_nonneg (G.degree v)) α

/-- Positivity whenever `G` contains at least one edge. -/
theorem genZerothOrderRandicIndex_pos_of_nonempty_edgeFinset
    (hne : G.edgeFinset.Nonempty) (α : ℝ) : 0 < G.genZerothOrderRandicIndex α := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hdu : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    exact Finset.sum_pos' (fun w _ ↦ Real.rpow_nonneg (Nat.cast_nonneg (G.degree w)) α)
      ⟨u, Finset.mem_univ u, Real.rpow_pos_of_pos (Nat.cast_pos.mpr hdu) α⟩

/-- Positivity on any connected nontrivial finite simple graph. -/
theorem Connected.genZerothOrderRandicIndex_pos [Nontrivial V] (hc : G.Connected) (α : ℝ) :
    0 < G.genZerothOrderRandicIndex α := by
  obtain ⟨u⟩ := hc.nonempty
  have hne : G.edgeFinset.Nonempty := by
    have hpos : 0 < G.degree u :=
      lt_of_lt_of_le hc.preconnected.minDegree_pos_of_nontrivial (G.minDegree_le_degree u)
    rw [← G.card_neighborFinset_eq_degree] at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨s(u, w), G.mem_edgeFinset.mpr ((G.mem_neighborFinset u w).mp hw)⟩
  exact G.genZerothOrderRandicIndex_pos_of_nonempty_edgeFinset hne α

/-- Evaluation at natural-number exponents: $R_k^0(G) = \sum_{v \in V} d_v^k$. -/
theorem genZerothOrderRandicIndex_natCast (k : ℕ) :
    G.genZerothOrderRandicIndex (k : ℝ) = ∑ v : V, (G.degree v : ℝ) ^ k := by
  simp [genZerothOrderRandicIndex_eq_sum, Real.rpow_natCast]

/-- Special value at $\alpha = 1$: $R_1^0(G) = 2 |E(G)|$. -/
theorem genZerothOrderRandicIndex_one_eq_twice_card_edgeFinset :
    G.genZerothOrderRandicIndex 1 = 2 * (#G.edgeFinset : ℝ) := by
  rw [genZerothOrderRandicIndex_eq_sum]
  simp only [Real.rpow_one]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Bridge at $\alpha = 2$: $R_2^0(G) = M_1(G)$. -/
theorem genZerothOrderRandicIndex_two_eq_firstZagrebIndex :
    G.genZerothOrderRandicIndex 2 = G.firstZagrebIndex := by
  rw [genZerothOrderRandicIndex_eq_sum, G.firstZagrebIndex_eq_sum_degree_sq]
  exact Finset.sum_congr rfl fun v _ ↦ by simp

/-- Bridge at $\alpha = 3$: $R_3^0(G) = F(G)$. -/
theorem genZerothOrderRandicIndex_three_eq_forgottenIndex :
    G.genZerothOrderRandicIndex 3 = G.forgottenIndex := by
  rw [genZerothOrderRandicIndex_eq_sum, G.forgottenIndex_eq_sum_degree_cube]
  exact Finset.sum_congr rfl fun v _ ↦ by simp

/-- For nonzero $\alpha$, isolated vertices contribute $0$ to $R_\alpha^0(G)$. -/
theorem genZerothOrderRandicIndex_eq_sum_filter_degree_pos {α : ℝ} (hα : α ≠ 0) :
    G.genZerothOrderRandicIndex α =
      ∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v), (G.degree v : ℝ) ^ α := by
  rw [genZerothOrderRandicIndex_eq_sum]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hvn ↦ ?_
  have hd : G.degree v = 0 := by simpa [Finset.mem_filter] using hvn
  simp [hd, Real.zero_rpow hα]

/-- Spanning-subgraph monotonicity for $\alpha \ge 0$. -/
theorem genZerothOrderRandicIndex_mono_of_nonneg {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) {α : ℝ} (hα : 0 ≤ α) :
    H.genZerothOrderRandicIndex α ≤ G.genZerothOrderRandicIndex α :=
  Finset.sum_le_sum fun _ _ ↦
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (H.degree_le_of_le hHG)) hα

/-- Spanning-subgraph antitonicity for $\alpha \le 0$ when every vertex of $H$ is non-isolated. -/
theorem genZerothOrderRandicIndex_anti_of_nonpos {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) (hdeg : ∀ v : V, 1 ≤ H.degree v) {α : ℝ} (hα : α ≤ 0) :
    G.genZerothOrderRandicIndex α ≤ H.genZerothOrderRandicIndex α :=
  Finset.sum_le_sum fun v _ ↦
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (hdeg v))
      (Nat.cast_le.mpr (H.degree_le_of_le hHG)) hα

/-- $[\delta, \Delta]$ lower bound for $\alpha \ge 0$. -/
theorem card_mul_minDegree_rpow_le_genZerothOrderRandicIndex {α : ℝ} (hα : 0 ≤ α) :
    (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ α ≤ G.genZerothOrderRandicIndex α := by
  calc (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ α
      = ∑ _v : V, (G.minDegree : ℝ) ^ α := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ G.genZerothOrderRandicIndex α :=
        Finset.sum_le_sum fun v _ ↦
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (G.minDegree_le_degree v)) hα

/-- $[\delta, \Delta]$ upper bound for $\alpha \ge 0$. -/
theorem genZerothOrderRandicIndex_le_card_mul_maxDegree_rpow {α : ℝ} (hα : 0 ≤ α) :
    G.genZerothOrderRandicIndex α ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) ^ α := by
  calc G.genZerothOrderRandicIndex α
      ≤ ∑ _v : V, (G.maxDegree : ℝ) ^ α :=
        Finset.sum_le_sum fun v _ ↦
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (G.degree_le_maxDegree v)) hα
    _ = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) ^ α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- $[\delta, \Delta]$ lower bound for $\alpha \le 0$ when $\delta(G) \ge 1$. -/
theorem card_mul_maxDegree_rpow_le_genZerothOrderRandicIndex_of_nonpos
    (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : α ≤ 0) :
    (Fintype.card V : ℝ) * (G.maxDegree : ℝ) ^ α ≤ G.genZerothOrderRandicIndex α := by
  calc (Fintype.card V : ℝ) * (G.maxDegree : ℝ) ^ α
      = ∑ _v : V, (G.maxDegree : ℝ) ^ α := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ G.genZerothOrderRandicIndex α :=
        Finset.sum_le_sum fun v _ ↦
          Real.rpow_le_rpow_of_nonpos
            (Nat.cast_pos.mpr (lt_of_lt_of_le hδ (G.minDegree_le_degree v)))
            (Nat.cast_le.mpr (G.degree_le_maxDegree v)) hα

/-- $[\delta, \Delta]$ upper bound for $\alpha \le 0$ when $\delta(G) \ge 1$. -/
theorem genZerothOrderRandicIndex_le_card_mul_minDegree_rpow_of_nonpos
    (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : α ≤ 0) :
    G.genZerothOrderRandicIndex α ≤ (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ α := by
  calc G.genZerothOrderRandicIndex α
      ≤ ∑ _v : V, (G.minDegree : ℝ) ^ α :=
        Finset.sum_le_sum fun v _ ↦
          Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hδ)
            (Nat.cast_le.mpr (G.minDegree_le_degree v)) hα
    _ = (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ZerothDefs

section ZerothFamilies
variable {V W : Type*} [Fintype V]

/-- Exact evaluation on $d$-regular graphs: $R_\alpha^0(G) = |V|\, d^\alpha$. -/
theorem IsRegularOfDegree.genZerothOrderRandicIndex_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) (α : ℝ) :
    G.genZerothOrderRandicIndex α = (Fintype.card V : ℝ) * (d : ℝ) ^ α := by
  rw [genZerothOrderRandicIndex_eq_sum, Finset.sum_congr rfl fun v _ ↦ by rw [h v],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact evaluation on regular graphs in terms of $\delta(G)$. -/
theorem IsRegular.genZerothOrderRandicIndex_eq_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (α : ℝ) :
    G.genZerothOrderRandicIndex α = (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ α :=
  h.isRegularOfDegree_minDegree.genZerothOrderRandicIndex_eq α

/-- Exact evaluation on the complete graph $K_n$: $R_\alpha^0(K_n) = |V|\,(|V| - 1)^\alpha$. -/
theorem genZerothOrderRandicIndex_top [DecidableEq V] (α : ℝ) :
    (⊤ : SimpleGraph V).genZerothOrderRandicIndex α =
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ α :=
  IsRegularOfDegree.top.genZerothOrderRandicIndex_eq α

private lemma degree_pathGraph_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hset : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

private lemma degree_pathGraph_last_eq {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hset : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

/-- Interior vertex degree of `pathGraph n` for `0 < i.val` and `i.val + 1 < n`. -/
theorem degree_pathGraph_interior {n : ℕ} {i : Fin n} (h0 : 0 < i.val) (hn : i.val + 1 < n) :
    (pathGraph n).degree i = 2 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hset : (pathGraph n).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [hset, Finset.card_pair]
  intro heq
  have hval : (⟨i.val - 1, by omega⟩ : Fin n).val = (⟨i.val + 1, by omega⟩ : Fin n).val :=
    congrArg Fin.val heq
  dsimp at hval
  omega

/-- Exact formula on the path graph $P_n$ for $n \ge 2$:
$R_\alpha^0(P_n) = (n - 2)\,2^\alpha + 2$. -/
theorem genZerothOrderRandicIndex_pathGraph {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (pathGraph n).genZerothOrderRandicIndex α = ((n : ℝ) - 2) * (2 : ℝ) ^ α + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [genZerothOrderRandicIndex_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hd0 : (pathGraph (m + 2)).degree 0 = 1 := degree_pathGraph_zero_eq (by omega)
  have hdl : (pathGraph (m + 2)).degree (Fin.last m).succ = 1 := by
    simpa [Fin.last] using degree_pathGraph_last_eq (n := m + 2) (by omega)
  have hdi : ∀ j : Fin m, (pathGraph (m + 2)).degree j.castSucc.succ = 2 := fun j ↦
    degree_pathGraph_interior (by simp) (by dsimp; omega)
  simp only [hd0, hdl, Nat.cast_one, Real.one_rpow]
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [hdi j]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.cast_add]
  ring

/-- Exact formula on the star graph `starGraph r` with $|V| \ge 2$:
$R_\alpha^0(S_{|V|}) = (|V| - 1)^\alpha + (|V| - 1)$. -/
theorem genZerothOrderRandicIndex_starGraph [DecidableEq V] (r : V) (hcard : 2 ≤ Fintype.card V)
    (α : ℝ) :
    (starGraph r).genZerothOrderRandicIndex α =
      ((Fintype.card V : ℝ) - 1) ^ α + ((Fintype.card V : ℝ) - 1) := by
  rw [genZerothOrderRandicIndex_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hdr : (starGraph r).degree r = Fintype.card V - 1 := degree_starGraph_center
  have hdv : ∀ v ∈ Finset.univ.erase r, ((starGraph r).degree v : ℝ) ^ α = 1 := fun v hv ↦ by
    rw [degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1, Nat.cast_one, Real.one_rpow]
  rw [hdr, Finset.sum_congr rfl hdv, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]

/-- Exact formula on the $n$-leaf claw graph `clawGraph n`:
$R_\alpha^0(K_{1, n}) = n^\alpha + n$. -/
theorem genZerothOrderRandicIndex_clawGraph (n : ℕ) (α : ℝ) :
    (clawGraph n).genZerothOrderRandicIndex α = (n : ℝ) ^ α + (n : ℝ) := by
  rw [genZerothOrderRandicIndex_eq_sum, Fintype.sum_option, degree_clawGraph_none]
  simp [degree_clawGraph_some]

end ZerothFamilies

end SimpleGraph

/-! ### 2. Discrete Power-Sum Transfer and Balanced-Tuple Majorization (`Real`) -/

namespace Real

section RpowTransfer

private lemma hasDerivAt_rpow_add_one_sub_rpow (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (x + 1) ^ α - x ^ α)
      (α * ((t + 1) ^ (α - 1) - t ^ (α - 1))) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ α) (α * (t + 1) ^ (α - 1)) t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).rpow_const (Or.inl ht1)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * t ^ (α - 1)) t :=
    hasDerivAt_rpow_const (Or.inl ht.ne')
  simpa [mul_sub] using h1.fun_sub h2

/-- For $0 < \alpha < 1$, the increment $t \mapsto (t + 1)^\alpha - t^\alpha$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_rpow_add_one_sub_rpow {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    StrictAntiOn (fun t : ℝ ↦ (t + 1) ^ α - t ^ α) (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun t : ℝ ↦ α * ((t + 1) ^ (α - 1) - t ^ (α - 1))) (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht ↦ (hasDerivAt_rpow_add_one_sub_rpow α ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    exact (hasDerivAt_rpow_add_one_sub_rpow α ht).hasDerivWithinAt
  · intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    have hlt : (t + 1) ^ (α - 1) < t ^ (α - 1) :=
      rpow_lt_rpow_of_neg ht (lt_add_one t) (sub_neg.mpr h1)
    exact mul_neg_of_pos_of_neg h0 (sub_neg.mpr hlt)

/-- For $\alpha < 0$ or $\alpha > 1$, the increment $t \mapsto (t + 1)^\alpha - t^\alpha$ is
strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_rpow_add_one_sub_rpow {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    StrictMonoOn (fun t : ℝ ↦ (t + 1) ^ α - t ^ α) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun t : ℝ ↦ α * ((t + 1) ^ (α - 1) - t ^ (α - 1))) (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht ↦ (hasDerivAt_rpow_add_one_sub_rpow α ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    exact (hasDerivAt_rpow_add_one_sub_rpow α ht).hasDerivWithinAt
  · intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    rcases hα with hneg | hgt
    · have hlt : (t + 1) ^ (α - 1) < t ^ (α - 1) :=
        rpow_lt_rpow_of_neg ht (lt_add_one t) (by linarith)
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr hlt)
    · have hlt : t ^ (α - 1) < (t + 1) ^ (α - 1) :=
        rpow_lt_rpow (le_of_lt ht) (lt_add_one t) (sub_pos.mpr hgt)
      exact mul_pos (zero_lt_one.trans hgt) (sub_pos.mpr hlt)

/-- Discrete increment antitonicity on positive integers for $0 < \alpha < 1$. -/
theorem rpow_add_one_sub_rpow_lt_of_lt {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) :
    ((b + 1 : ℕ) : ℝ) ^ α - (b : ℝ) ^ α < ((a + 1 : ℕ) : ℝ) ^ α - (a : ℝ) ^ α := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa [Nat.cast_add, Nat.cast_one] using
    strictAntiOn_rpow_add_one_sub_rpow h0 h1 ha0 hb0 (Nat.cast_lt.mpr hab)

/-- Discrete increment monotonicity on positive integers for $\alpha < 0$ or $\alpha > 1$. -/
theorem lt_rpow_add_one_sub_rpow_of_lt {α : ℝ} (hα : α < 0 ∨ 1 < α) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) :
    ((a + 1 : ℕ) : ℝ) ^ α - (a : ℝ) ^ α < ((b + 1 : ℕ) : ℝ) ^ α - (b : ℝ) ^ α := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa [Nat.cast_add, Nat.cast_one] using
    strictMonoOn_rpow_add_one_sub_rpow hα ha0 hb0 (Nat.cast_lt.mpr hab)

/-- Strict one-step transfer inequality for $0 < \alpha < 1$: when $1 \le y$ and $y + 2 \le x$,
$x^\alpha + y^\alpha < (x - 1)^\alpha + (y + 1)^\alpha$. -/
theorem rpow_add_rpow_lt_transfer {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {x y : ℕ}
    (hy : 1 ≤ y) (hxy : y + 2 ≤ x) :
    (x : ℝ) ^ α + (y : ℝ) ^ α < ((x - 1 : ℕ) : ℝ) ^ α + ((y + 1 : ℕ) : ℝ) ^ α := by
  have hstep : ((x - 1 + 1 : ℕ) : ℝ) ^ α - ((x - 1 : ℕ) : ℝ) ^ α <
      ((y + 1 : ℕ) : ℝ) ^ α - (y : ℝ) ^ α :=
    rpow_add_one_sub_rpow_lt_of_lt h0 h1 hy (by omega)
  have hx : x - 1 + 1 = x := by omega
  rw [hx] at hstep
  linarith

/-- Strict one-step transfer inequality for $\alpha < 0$ or $\alpha > 1$: when $1 \le y$ and
$y + 2 \le x$, $(x - 1)^\alpha + (y + 1)^\alpha < x^\alpha + y^\alpha$. -/
theorem rpow_transfer_lt_add_rpow {α : ℝ} (hα : α < 0 ∨ 1 < α) {x y : ℕ}
    (hy : 1 ≤ y) (hxy : y + 2 ≤ x) :
    ((x - 1 : ℕ) : ℝ) ^ α + ((y + 1 : ℕ) : ℝ) ^ α < (x : ℝ) ^ α + (y : ℝ) ^ α := by
  have hstep : ((y + 1 : ℕ) : ℝ) ^ α - (y : ℝ) ^ α <
      ((x - 1 + 1 : ℕ) : ℝ) ^ α - ((x - 1 : ℕ) : ℝ) ^ α :=
    lt_rpow_add_one_sub_rpow_of_lt hα hy (by omega)
  have hx : x - 1 + 1 = x := by omega
  rw [hx] at hstep
  linarith

private lemma sum_Ico_rpow_succ_sub {a b : ℕ} (hab : a ≤ b) (α : ℝ) :
    ∑ i ∈ Finset.Ico a b, (((i + 1 : ℕ) : ℝ) ^ α - (i : ℝ) ^ α) = (b : ℝ) ^ α - (a : ℝ) ^ α := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

/-- Telescoping identity for $\Delta_\alpha(d) = d^\alpha - 2^\alpha - (d - 2)(3^\alpha - 2^\alpha)$
on $d \ge 2$. -/
theorem rpow_sub_two_mul_rpow_three_sub_two {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    (d : ℝ) ^ α - (2 : ℝ) ^ α - ((d - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) =
      ∑ i ∈ Finset.Ico 2 d,
        ((((i + 1 : ℕ) : ℝ) ^ α - (i : ℝ) ^ α) - ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) := by
  rw [Finset.sum_sub_distrib, sum_Ico_rpow_succ_sub hd, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul]
  rfl

/-- Exact vanishing of $\Delta_\alpha(3)$. -/
theorem rpow_sub_two_mul_rpow_three_sub_two_three (α : ℝ) :
    (3 : ℝ) ^ α - (2 : ℝ) ^ α - ((3 - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) = 0 := by
  norm_num

/-- Nonpositivity of $\Delta_\alpha(d)$ for $d \ge 3$ and $0 < \alpha < 1$. -/
theorem rpow_sub_two_mul_rpow_three_sub_two_le_zero {d : ℕ} (hd : 3 ≤ d)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (d : ℝ) ^ α - (2 : ℝ) ^ α - ((d - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) ≤ 0 := by
  rw [rpow_sub_two_mul_rpow_three_sub_two (by omega)]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  rcases eq_or_lt_of_le (Finset.mem_Ico.mp hi).1 with rfl | hi2
  · norm_num
  · exact sub_nonpos.mpr (rpow_add_one_sub_rpow_lt_of_lt h0 h1 (by omega) hi2).le

/-- Strict negativity of $\Delta_\alpha(d)$ for $d \ge 4$ and $0 < \alpha < 1$. -/
theorem rpow_sub_two_mul_rpow_three_sub_two_lt_zero {d : ℕ} (hd : 4 ≤ d)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (d : ℝ) ^ α - (2 : ℝ) ^ α - ((d - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) < 0 := by
  rw [rpow_sub_two_mul_rpow_three_sub_two (by omega)]
  have h3 : (3 : ℕ) ∈ Finset.Ico 2 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h3]
  have hlt : ((4 : ℝ) ^ α - (3 : ℝ) ^ α) - ((3 : ℝ) ^ α - (2 : ℝ) ^ α) < 0 := by
    simpa [Nat.cast_ofNat] using
      sub_neg.mpr (rpow_add_one_sub_rpow_lt_of_lt h0 h1 (a := 2) (b := 3) (by omega) (by omega))
  have hle : ∑ i ∈ (Finset.Ico 2 d).erase 3,
      ((((i + 1 : ℕ) : ℝ) ^ α - (i : ℝ) ^ α) - ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rcases eq_or_lt_of_le (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).1 with rfl | hi2
    · norm_num
    · exact sub_nonpos.mpr (rpow_add_one_sub_rpow_lt_of_lt h0 h1 (by omega) hi2).le
  norm_num at hlt hle ⊢
  linarith

/-- Nonnegativity of $\Delta_\alpha(d)$ for $d \ge 3$ and $\alpha < 0$ or $\alpha > 1$. -/
theorem rpow_sub_two_mul_rpow_three_sub_two_nonneg {d : ℕ} (hd : 3 ≤ d)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    0 ≤ (d : ℝ) ^ α - (2 : ℝ) ^ α - ((d - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) := by
  rw [rpow_sub_two_mul_rpow_three_sub_two (by omega)]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rcases eq_or_lt_of_le (Finset.mem_Ico.mp hi).1 with rfl | hi2
  · norm_num
  · exact sub_nonneg.mpr (lt_rpow_add_one_sub_rpow_of_lt hα (by omega) hi2).le

/-- Strict positivity of $\Delta_\alpha(d)$ for $d \ge 4$ and $\alpha < 0$ or $\alpha > 1$. -/
theorem rpow_sub_two_mul_rpow_three_sub_two_pos {d : ℕ} (hd : 4 ≤ d)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    0 < (d : ℝ) ^ α - (2 : ℝ) ^ α - ((d - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) := by
  rw [rpow_sub_two_mul_rpow_three_sub_two (by omega)]
  have h3 : (3 : ℕ) ∈ Finset.Ico 2 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h3]
  have hgt : 0 < ((4 : ℝ) ^ α - (3 : ℝ) ^ α) - ((3 : ℝ) ^ α - (2 : ℝ) ^ α) := by
    simpa [Nat.cast_ofNat] using
      sub_pos.mpr (lt_rpow_add_one_sub_rpow_of_lt hα (a := 2) (b := 3) (by omega) (by omega))
  have hge : 0 ≤ ∑ i ∈ (Finset.Ico 2 d).erase 3,
      ((((i + 1 : ℕ) : ℝ) ^ α - (i : ℝ) ^ α) - ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rcases eq_or_lt_of_le (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).1 with rfl | hi2
    · norm_num
    · exact sub_nonneg.mpr (lt_rpow_add_one_sub_rpow_of_lt hα (by omega) hi2).le
  norm_num at hgt hge ⊢
  linarith

private lemma rpow_add_sub_two_sub_mul_two_rpow_eq {k : ℕ} (hk : 2 ≤ k) (α : ℝ) :
    ((k : ℝ) ^ α + ((k - 2 : ℕ) : ℝ)) - ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ α =
      ∑ i ∈ Finset.Ico 2 k,
        ((((i + 1 : ℕ) : ℝ) ^ α - (i : ℝ) ^ α) - ((2 : ℝ) ^ α - (1 : ℝ) ^ α)) := by
  rw [Finset.sum_sub_distrib, sum_Ico_rpow_succ_sub hk, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, one_rpow]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk]; norm_num
  simp only [hk1, hk2, Nat.cast_ofNat]
  ring

/-- Discrete Jensen telescoping inequality for $k \ge 3$ and $0 < \alpha < 1$:
$k^\alpha + (k - 2) < (k - 1)\,2^\alpha$. -/
theorem rpow_add_sub_two_lt_mul_two_rpow {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (k : ℝ) ^ α + ((k - 2 : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ α := by
  rw [← sub_neg, rpow_add_sub_two_sub_mul_two_rpow_eq (by omega)]
  refine Finset.sum_neg ?_ ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  intro i hi
  have hi1 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
  simpa [Nat.cast_one] using
    sub_neg.mpr (rpow_add_one_sub_rpow_lt_of_lt h0 h1 (a := 1) (b := i) le_rfl (by omega))

/-- Discrete Jensen telescoping inequality for $k \ge 3$ and $\alpha < 0$ or $\alpha > 1$:
$(k - 1)\,2^\alpha < k^\alpha + (k - 2)$. -/
theorem mul_two_rpow_lt_rpow_add_sub_two {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ α < (k : ℝ) ^ α + ((k - 2 : ℕ) : ℝ) := by
  rw [← sub_pos, rpow_add_sub_two_sub_mul_two_rpow_eq (by omega)]
  refine Finset.sum_pos ?_ ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  intro i hi
  have hi1 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
  simpa [Nat.cast_one] using
    sub_pos.mpr (lt_rpow_add_one_sub_rpow_of_lt hα (a := 1) (b := i) le_rfl (by omega))

/-- Strict concavity comparison $3^\alpha - 2\cdot 2^\alpha + 1 < 0$ for $0 < \alpha < 1$. -/
theorem three_rpow_sub_two_mul_two_rpow_add_one_lt_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1 < 0 := by
  have h := rpow_add_sub_two_lt_mul_two_rpow (k := 3) (by omega) h0 h1
  norm_num at h
  linarith

/-- Strict convexity comparison $3^\alpha - 2\cdot 2^\alpha + 1 > 0$ for $\alpha < 0$ or
$\alpha > 1$. -/
theorem three_rpow_sub_two_mul_two_rpow_add_one_pos {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    0 < (3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1 := by
  have h := mul_two_rpow_lt_rpow_add_sub_two (k := 3) (by omega) hα
  norm_num at h
  linarith

end RpowTransfer

section BalancedRpowSum

/-- The **balanced power sum** of $k$ positive integers summing to $N$ at exponent $\alpha$:
$r$ entries equal $q + 1$ and $k - r$ entries equal $q$, where $N = q k + r$ with $0 \le r < k$. -/
noncomputable def balancedRpowSum (k N : ℕ) (α : ℝ) : ℝ :=
  let q := N / k
  let r := N % k
  (r : ℝ) * ((q + 1 : ℕ) : ℝ) ^ α + ((k - r : ℕ) : ℝ) * (q : ℝ) ^ α

theorem balancedRpowSum_def (k N : ℕ) (α : ℝ) :
    balancedRpowSum k N α =
      ((N % k : ℕ) : ℝ) * ((N / k + 1 : ℕ) : ℝ) ^ α +
        ((k - N % k : ℕ) : ℝ) * ((N / k : ℕ) : ℝ) ^ α := rfl

@[simp] theorem balancedRpowSum_zero_left (N : ℕ) (α : ℝ) :
    balancedRpowSum 0 N α = (N : ℝ) := by
  simp [balancedRpowSum_def]

@[simp] theorem balancedRpowSum_zero_right (k : ℕ) (α : ℝ) :
    balancedRpowSum k 0 α = (k : ℝ) * (0 : ℝ) ^ α := by
  simp [balancedRpowSum_def]

/-- Evaluation of `Real.balancedRpowSum` on exact multiples $N = k q$. -/
theorem balancedRpowSum_mul {k : ℕ} (hk : 1 ≤ k) (q : ℕ) (α : ℝ) :
    balancedRpowSum k (k * q) α = (k : ℝ) * (q : ℝ) ^ α := by
  have hpos : 0 < k := hk
  simp [balancedRpowSum_def, Nat.mul_div_right q hpos, Nat.mul_mod_right]

/-- Evaluation of `Real.balancedRpowSum` at exponent $\alpha = 0$. -/
theorem balancedRpowSum_zero_exp {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    balancedRpowSum k N 0 = (k : ℝ) := by
  have hlt : N % k < k := Nat.mod_lt N hk
  rw [balancedRpowSum_def]
  simp only [rpow_zero, mul_one]
  rw [Nat.cast_sub hlt.le]
  ring

/-- Evaluation of `Real.balancedRpowSum` at exponent $\alpha = 1$. -/
theorem balancedRpowSum_one_exp {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    balancedRpowSum k N 1 = (N : ℝ) := by
  have hlt : N % k < k := Nat.mod_lt N hk
  rw [balancedRpowSum_def]
  simp only [rpow_one, Nat.cast_add, Nat.cast_one, Nat.cast_sub hlt.le]
  have hdiv : ((N % k : ℕ) : ℝ) + (k : ℝ) * ((N / k : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.mod_add_div N k
  linarith

/-- One-step increment of `Real.balancedRpowSum` with respect to the total sum $N$:
for $k \ge 1$, $B_\alpha(k, N + 1) - B_\alpha(k, N) = (N / k + 1)^\alpha - (N / k)^\alpha$. -/
theorem balancedRpowSum_succ {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (α : ℝ) :
    balancedRpowSum k (N + 1) α - balancedRpowSum k N α =
      ((N / k + 1 : ℕ) : ℝ) ^ α - ((N / k : ℕ) : ℝ) ^ α := by
  have hlt : N % k < k := Nat.mod_lt N hk
  rw [balancedRpowSum_def, balancedRpowSum_def]
  by_cases hwrap : N % k + 1 < k
  · have hd : (N + 1) / k = N / k := by
      have h1 : N + 1 = k * (N / k) + (N % k + 1) := by
        have := Nat.div_add_mod N k; omega
      rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt hwrap, add_zero]
    have hm : (N + 1) % k = N % k + 1 := by
      have h1 : N + 1 = k * (N / k) + (N % k + 1) := by
        have := Nat.div_add_mod N k; omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
    rw [hd, hm, Nat.cast_sub (by omega), Nat.cast_sub hlt.le]
    push_cast
    ring
  · have heq : N % k + 1 = k := by omega
    have h1 : N + 1 = k * (N / k + 1) := by
      have := Nat.div_add_mod N k
      rw [Nat.mul_add_one]
      omega
    rw [h1, Nat.mul_div_right _ hk, Nat.mul_mod_right, Nat.cast_zero, zero_mul, zero_add,
      Nat.sub_zero]
    have hm : ((N % k : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : ((N % k : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast heq
      linarith
    have hkr : k - N % k = 1 := by omega
    rw [hm, hkr, Nat.cast_one, one_mul]
    ring

/-- Evaluation of `Real.balancedRpowSum` on any balanced finite tuple ($x_i \le x_j + 1$ on $s$). -/
theorem balancedRpowSum_eq_of_isBalanced {ι : Type*} (s : Finset ι) {x : ι → ℕ} {N : ℕ}
    (hsum : ∑ i ∈ s, x i = N) (hbal : ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1) (α : ℝ) :
    ∑ i ∈ s, (x i : ℝ) ^ α = balancedRpowSum s.card N α := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty] at hsum; subst hsum; simp
  · obtain ⟨j₀, hj₀, hjm⟩ := Finset.exists_mem_eq_inf' hs x
    set m := x j₀
    have hm_le : ∀ i ∈ s, m ≤ x i := fun i hi ↦ hjm ▸ Finset.inf'_le x hi
    have h_le_m1 : ∀ i ∈ s, x i ≤ m + 1 := fun i hi ↦ hbal i hi j₀ hj₀
    let A := s.filter fun i ↦ x i = m + 1
    let B := s.filter fun i ↦ x i = m
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
    have hunion : A ∪ B = s := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, A, B]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        have h1 := hm_le i hi
        have h2 := h_le_m1 i hi
        rcases Nat.eq_or_lt_of_le h1 with h_eq | h_lt
        · exact Or.inr ⟨hi, h_eq.symm⟩
        · exact Or.inl ⟨hi, by omega⟩
    have hcard : A.card + B.card = s.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
    have hA_lt : A.card < s.card := by omega
    have hsum_nat : s.card * m + A.card = N := by
      rw [← hsum, ← hunion, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj]
      have hA_sum : ∑ i ∈ A, x i = A.card * (m + 1) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          smul_eq_mul]
      have hB_sum : ∑ i ∈ B, x i = B.card * m := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
          smul_eq_mul]
      rw [hA_sum, hB_sum]
      ring
    have hdiv : N / s.card = m := by
      rw [← hsum_nat, Nat.mul_add_div (Finset.card_pos.mpr hs), Nat.div_eq_of_lt hA_lt, add_zero]
    have hmod : N % s.card = A.card := by
      rw [← hsum_nat, Nat.mul_add_mod, Nat.mod_eq_of_lt hA_lt]
    rw [balancedRpowSum_def, hdiv, hmod, show s.card - A.card = B.card by omega]
    rw [← hunion, Finset.sum_union hdisj]
    have hA_rpow : ∑ i ∈ A, (x i : ℝ) ^ α = (A.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
        nsmul_eq_mul]
    have hB_rpow : ∑ i ∈ B, (x i : ℝ) ^ α = (B.card : ℝ) * (m : ℝ) ^ α := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
        nsmul_eq_mul]
    rw [hA_rpow, hB_rpow]

private lemma exists_transfer_step {ι : Type*} (s : Finset ι) {x : ι → ℕ}
    (hx : ∀ i ∈ s, 1 ≤ x i) {N : ℕ} (hsum : ∑ i ∈ s, x i = N)
    (hnb : ¬ ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1) :
    ∃ (a b : ι) (y : ι → ℕ), a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ 1 ≤ x b ∧ x b + 2 ≤ x a ∧
      (∀ i ∈ s, 1 ≤ y i) ∧ (∑ i ∈ s, y i = N) ∧ (∑ i ∈ s, y i ^ 2 < ∑ i ∈ s, x i ^ 2) ∧
        (∀ α : ℝ, (∑ i ∈ s, (y i : ℝ) ^ α) - (∑ i ∈ s, (x i : ℝ) ^ α) =
          (((x a - 1 : ℕ) : ℝ) ^ α + ((x b + 1 : ℕ) : ℝ) ^ α) -
            ((x a : ℝ) ^ α + (x b : ℝ) ^ α)) := by
  classical
  push Not at hnb
  obtain ⟨a, ha, b, hb, hab_lt⟩ := hnb
  have hxy : x b + 2 ≤ x a := by omega
  have hne : a ≠ b := by rintro rfl; omega
  let y : ι → ℕ := fun i ↦ if i = a then x a - 1 else if i = b then x b + 1 else x i
  have hya : y a = x a - 1 := by simp [y]
  have hyb : y b = x b + 1 := by simp [y, hne.symm]
  have hyo : ∀ i, i ≠ a → i ≠ b → y i = x i := fun i hia hib ↦ by simp [y, hia, hib]
  have hy_ge : ∀ i ∈ s, 1 ≤ y i := fun i hi ↦ by
    by_cases hia : i = a
    · subst hia; rw [hya]; omega
    · by_cases hib : i = b
      · subst hib; rw [hyb]; omega
      · rw [hyo i hia hib]; exact hx i hi
  let rest := (s.erase a).erase b
  have hb_erase : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hsplit_sum : ∀ f : ι → ℕ,
      ∑ i ∈ s, f i = f a + f b + ∑ i ∈ rest, f i := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb_erase]
    ring
  have hsplit_real : ∀ f : ι → ℝ,
      ∑ i ∈ s, f i = f a + f b + ∑ i ∈ rest, f i := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb_erase]
    ring
  have hrest_eq : ∀ {g : ℕ → ℝ}, ∑ i ∈ rest, g (y i) = ∑ i ∈ rest, g (x i) := fun {g} ↦
    Finset.sum_congr rfl fun i hi ↦ by
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      rw [hyo i hia hib]
  have hrest_nat : ∑ i ∈ rest, y i = ∑ i ∈ rest, x i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      rw [hyo i hia hib]
  have hrest_sq : ∑ i ∈ rest, y i ^ 2 = ∑ i ∈ rest, x i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      rw [hyo i hia hib]
  refine ⟨a, b, y, ha, hb, hne, hx b hb, hxy, hy_ge, ?_, ?_, ?_⟩
  · rw [hsplit_sum y, hya, hyb, hrest_nat, ← hsum, hsplit_sum x]; omega
  · rw [hsplit_sum (fun i ↦ y i ^ 2), hsplit_sum (fun i ↦ x i ^ 2), hya, hyb, hrest_sq]
    have hxa_ge : 2 ≤ x a := by omega
    have hsq : (x a - 1) ^ 2 + (x b + 1) ^ 2 < x a ^ 2 + x b ^ 2 := by
      zify [show 1 ≤ x a by omega]
      nlinarith
    omega
  · intro α
    rw [hsplit_real (fun i ↦ (y i : ℝ) ^ α), hsplit_real (fun i ↦ (x i : ℝ) ^ α),
      hya, hyb, hrest_eq (g := fun n ↦ (n : ℝ) ^ α)]
    ring

private lemma balancedRpowSum_optimality_aux {ι : Type*} (s : Finset ι) :
    ∀ (M : ℕ) (x : ι → ℕ) {N : ℕ},
      ∑ i ∈ s, x i ^ 2 ≤ M → (∀ i ∈ s, 1 ≤ x i) → ∑ i ∈ s, x i = N →
        ∀ {α : ℝ},
          ((0 < α ∧ α < 1) →
            ∑ i ∈ s, (x i : ℝ) ^ α ≤ balancedRpowSum s.card N α ∧
              ((¬ ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1) →
                ∑ i ∈ s, (x i : ℝ) ^ α < balancedRpowSum s.card N α)) ∧
          ((α < 0 ∨ 1 < α) →
            balancedRpowSum s.card N α ≤ ∑ i ∈ s, (x i : ℝ) ^ α ∧
              ((¬ ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1) →
                balancedRpowSum s.card N α < ∑ i ∈ s, (x i : ℝ) ^ α)) := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro x N hM hx hsum α
    by_cases hbal : ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1
    · have heq := balancedRpowSum_eq_of_isBalanced s hsum hbal α
      refine ⟨fun _ ↦ ⟨heq.le, fun hnb ↦ absurd hbal hnb⟩,
        fun _ ↦ ⟨heq.ge, fun hnb ↦ absurd hbal hnb⟩⟩
    · obtain ⟨a, b, y, -, -, -, hxb1, hxy, hy_ge, hysum, hysq, hdiff⟩ :=
        exists_transfer_step s hx hsum hbal
      have hlt_M : ∑ i ∈ s, y i ^ 2 < M := lt_of_lt_of_le hysq hM
      have hIH := ih (∑ i ∈ s, y i ^ 2) hlt_M y le_rfl hy_ge hysum (α := α)
      refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hα ↦ ?_⟩
      · have hstep := rpow_add_rpow_lt_transfer h0 h1 hxb1 hxy
        have hlt_sum : ∑ i ∈ s, (x i : ℝ) ^ α < ∑ i ∈ s, (y i : ℝ) ^ α := by
          have hd := hdiff α; linarith
        have hlt_bal : ∑ i ∈ s, (x i : ℝ) ^ α < balancedRpowSum s.card N α :=
          lt_of_lt_of_le hlt_sum (hIH.1 ⟨h0, h1⟩).1
        exact ⟨hlt_bal.le, fun _ ↦ hlt_bal⟩
      · have hstep := rpow_transfer_lt_add_rpow hα hxb1 hxy
        have hlt_sum : ∑ i ∈ s, (y i : ℝ) ^ α < ∑ i ∈ s, (x i : ℝ) ^ α := by
          have hd := hdiff α; linarith
        have hlt_bal : balancedRpowSum s.card N α < ∑ i ∈ s, (x i : ℝ) ^ α :=
          lt_of_le_of_lt (hIH.2 hα).1 hlt_sum
        exact ⟨hlt_bal.le, fun _ ↦ hlt_bal⟩

/-- Strict balanced-sum inequality for $0 < \alpha < 1$ when the tuple is not balanced. -/
theorem sum_rpow_lt_balancedRpowSum_of_not_isBalanced {ι : Type*} (s : Finset ι) {x : ι → ℕ}
    (hx : ∀ i ∈ s, 1 ≤ x i) {N : ℕ} (hsum : ∑ i ∈ s, x i = N)
    (hnb : ¬ ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∑ i ∈ s, (x i : ℝ) ^ α < balancedRpowSum s.card N α :=
  ((balancedRpowSum_optimality_aux s (∑ i ∈ s, x i ^ 2) x le_rfl hx hsum).1 ⟨h0, h1⟩).2 hnb

/-- Balanced-sum upper bound for $0 < \alpha < 1$:
$\sum_{i \in s} x_i^\alpha \le B_\alpha(|s|, N)$. -/
theorem sum_rpow_le_balancedRpowSum {ι : Type*} (s : Finset ι) {x : ι → ℕ}
    (hx : ∀ i ∈ s, 1 ≤ x i) {N : ℕ} (hsum : ∑ i ∈ s, x i = N)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∑ i ∈ s, (x i : ℝ) ^ α ≤ balancedRpowSum s.card N α :=
  ((balancedRpowSum_optimality_aux s (∑ i ∈ s, x i ^ 2) x le_rfl hx hsum).1 ⟨h0, h1⟩).1

/-- Equality characterization for $0 < \alpha < 1$: $\sum_{i \in s} x_i^\alpha = B_\alpha(|s|, N)$
iff $x_i \le x_j + 1$ for all $i, j \in s$. -/
theorem sum_rpow_eq_balancedRpowSum_iff {ι : Type*} (s : Finset ι) {x : ι → ℕ}
    (hx : ∀ i ∈ s, 1 ≤ x i) {N : ℕ} (hsum : ∑ i ∈ s, x i = N)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∑ i ∈ s, (x i : ℝ) ^ α = balancedRpowSum s.card N α ↔
      ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1 := by
  refine ⟨fun heq ↦ by_contra fun hnb ↦ ?_,
    fun hbal ↦ balancedRpowSum_eq_of_isBalanced s hsum hbal α⟩
  exact (sum_rpow_lt_balancedRpowSum_of_not_isBalanced s hx hsum hnb h0 h1).ne heq

/-- Strict balanced-sum inequality for $\alpha < 0$ or $\alpha > 1$ when not balanced. -/
theorem balancedRpowSum_lt_sum_rpow_of_not_isBalanced {ι : Type*} (s : Finset ι) {x : ι → ℕ}
    (hx : ∀ i ∈ s, 1 ≤ x i) {N : ℕ} (hsum : ∑ i ∈ s, x i = N)
    (hnb : ¬ ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    balancedRpowSum s.card N α < ∑ i ∈ s, (x i : ℝ) ^ α :=
  ((balancedRpowSum_optimality_aux s (∑ i ∈ s, x i ^ 2) x le_rfl hx hsum).2 hα).2 hnb

/-- Balanced-sum lower bound for $\alpha < 0$ or $\alpha > 1$:
$B_\alpha(|s|, N) \le \sum_{i \in s} x_i^\alpha$. -/
theorem balancedRpowSum_le_sum_rpow {ι : Type*} (s : Finset ι) {x : ι → ℕ}
    (hx : ∀ i ∈ s, 1 ≤ x i) {N : ℕ} (hsum : ∑ i ∈ s, x i = N)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    balancedRpowSum s.card N α ≤ ∑ i ∈ s, (x i : ℝ) ^ α :=
  ((balancedRpowSum_optimality_aux s (∑ i ∈ s, x i ^ 2) x le_rfl hx hsum).2 hα).1

/-- Equality characterization for $\alpha < 0$ or $\alpha > 1$:
$B_\alpha(|s|, N) = \sum_{i \in s} x_i^\alpha$ iff $x_i \le x_j + 1$ for all $i, j \in s$. -/
theorem balancedRpowSum_eq_sum_rpow_iff {ι : Type*} (s : Finset ι) {x : ι → ℕ}
    (hx : ∀ i ∈ s, 1 ≤ x i) {N : ℕ} (hsum : ∑ i ∈ s, x i = N)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    balancedRpowSum s.card N α = ∑ i ∈ s, (x i : ℝ) ^ α ↔
      ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1 := by
  refine ⟨fun heq ↦ by_contra fun hnb ↦ ?_,
    fun hbal ↦ (balancedRpowSum_eq_of_isBalanced s hsum hbal α).symm⟩
  exact (balancedRpowSum_lt_sum_rpow_of_not_isBalanced s hx hsum hnb hα).ne heq

/-- Exact one-unit two-part transfer difference for `Real.balancedRpowSum`. -/
theorem balancedRpowSum_add_balancedRpowSum_step_eq {k₁ k₂ N₁ N₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hN₂ : 1 ≤ N₂) (α : ℝ) :
    (balancedRpowSum k₁ (N₁ + 1) α + balancedRpowSum k₂ (N₂ - 1) α) -
        (balancedRpowSum k₁ N₁ α + balancedRpowSum k₂ N₂ α) =
      (((N₁ / k₁ + 1 : ℕ) : ℝ) ^ α - ((N₁ / k₁ : ℕ) : ℝ) ^ α) -
        ((((N₂ - 1) / k₂ + 1 : ℕ) : ℝ) ^ α - (((N₂ - 1) / k₂ : ℕ) : ℝ) ^ α) := by
  have h1 := balancedRpowSum_succ hk₁ N₁ α
  have h2 := balancedRpowSum_succ hk₂ (N₂ - 1) α
  rw [Nat.sub_add_cancel hN₂] at h2
  linarith

/-- Non-strict two-part balanced transfer for $0 < \alpha < 1$. -/
theorem balancedRpowSum_add_balancedRpowSum_step_le {k₁ k₂ N₁ N₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hN₂ : k₂ + 1 ≤ N₂) (hq : (N₂ - 1) / k₂ ≤ N₁ / k₁)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    balancedRpowSum k₁ (N₁ + 1) α + balancedRpowSum k₂ (N₂ - 1) α ≤
      balancedRpowSum k₁ N₁ α + balancedRpowSum k₂ N₂ α := by
  have hdiff := balancedRpowSum_add_balancedRpowSum_step_eq (N₁ := N₁) (N₂ := N₂)
    hk₁ hk₂ (by omega) α
  rcases eq_or_lt_of_le hq with heq | hlt
  · rw [heq, sub_self] at hdiff; linarith
  · have hq2 : 1 ≤ (N₂ - 1) / k₂ := (Nat.le_div_iff_mul_le hk₂).mpr (by omega)
    have hstep := rpow_add_one_sub_rpow_lt_of_lt h0 h1 hq2 hlt
    linarith

/-- Strict two-part balanced transfer for $0 < \alpha < 1$. -/
theorem balancedRpowSum_add_balancedRpowSum_step_lt {k₁ k₂ N₁ N₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hN₂ : k₂ + 1 ≤ N₂) (hq : (N₂ - 1) / k₂ < N₁ / k₁)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    balancedRpowSum k₁ (N₁ + 1) α + balancedRpowSum k₂ (N₂ - 1) α <
      balancedRpowSum k₁ N₁ α + balancedRpowSum k₂ N₂ α := by
  have hdiff := balancedRpowSum_add_balancedRpowSum_step_eq (N₁ := N₁) (N₂ := N₂)
    hk₁ hk₂ (by omega) α
  have hq2 : 1 ≤ (N₂ - 1) / k₂ := (Nat.le_div_iff_mul_le hk₂).mpr (by omega)
  have hstep := rpow_add_one_sub_rpow_lt_of_lt h0 h1 hq2 hq
  linarith

/-- Non-strict two-part balanced transfer for $\alpha < 0$ or $\alpha > 1$. -/
theorem balancedRpowSum_add_balancedRpowSum_step_ge {k₁ k₂ N₁ N₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hN₂ : k₂ + 1 ≤ N₂) (hq : (N₂ - 1) / k₂ ≤ N₁ / k₁)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    balancedRpowSum k₁ N₁ α + balancedRpowSum k₂ N₂ α ≤
      balancedRpowSum k₁ (N₁ + 1) α + balancedRpowSum k₂ (N₂ - 1) α := by
  have hdiff := balancedRpowSum_add_balancedRpowSum_step_eq (N₁ := N₁) (N₂ := N₂)
    hk₁ hk₂ (by omega) α
  rcases eq_or_lt_of_le hq with heq | hlt
  · rw [heq, sub_self] at hdiff; linarith
  · have hq2 : 1 ≤ (N₂ - 1) / k₂ := (Nat.le_div_iff_mul_le hk₂).mpr (by omega)
    have hstep := lt_rpow_add_one_sub_rpow_of_lt hα hq2 hlt
    linarith

/-- Strict two-part balanced transfer for $\alpha < 0$ or $\alpha > 1$. -/
theorem balancedRpowSum_add_balancedRpowSum_step_gt {k₁ k₂ N₁ N₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hN₂ : k₂ + 1 ≤ N₂) (hq : (N₂ - 1) / k₂ < N₁ / k₁)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    balancedRpowSum k₁ N₁ α + balancedRpowSum k₂ N₂ α <
      balancedRpowSum k₁ (N₁ + 1) α + balancedRpowSum k₂ (N₂ - 1) α := by
  have hdiff := balancedRpowSum_add_balancedRpowSum_step_eq (N₁ := N₁) (N₂ := N₂)
    hk₁ hk₂ (by omega) α
  have hq2 : 1 ≤ (N₂ - 1) / k₂ := (Nat.le_div_iff_mul_le hk₂).mpr (by omega)
  have hstep := lt_rpow_add_one_sub_rpow_of_lt hα hq2 hq
  linarith

end BalancedRpowSum

end Real

/-! ### 3. Global Balanced Degree-Sum Bounds and Concrete `[Nontrivial]` Witnesses -/

namespace SimpleGraph

section BalancedGraphBounds
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Global balanced upper bound on $R_\alpha^0(G)$ for $0 < \alpha < 1$ when $\delta(G) \ge 1$. -/
theorem genZerothOrderRandicIndex_le_balancedRpowSum (hδ : 1 ≤ G.minDegree)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α ≤
      Real.balancedRpowSum (Fintype.card V) (2 * #G.edgeFinset) α := by
  simpa only [genZerothOrderRandicIndex_eq_sum, Finset.card_univ] using
    Real.sum_rpow_le_balancedRpowSum Finset.univ
      (fun v _ ↦ le_trans hδ (G.minDegree_le_degree v))
      G.sum_degrees_eq_twice_card_edges h0 h1

/-- Equality characterization for `genZerothOrderRandicIndex_le_balancedRpowSum`. -/
theorem genZerothOrderRandicIndex_eq_balancedRpowSum_iff (hδ : 1 ≤ G.minDegree)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α =
        Real.balancedRpowSum (Fintype.card V) (2 * #G.edgeFinset) α ↔
      ∀ u v : V, G.degree u ≤ G.degree v + 1 := by
  simpa only [genZerothOrderRandicIndex_eq_sum, Finset.card_univ, Finset.mem_univ,
    true_implies] using
    Real.sum_rpow_eq_balancedRpowSum_iff Finset.univ
      (fun v _ ↦ le_trans hδ (G.minDegree_le_degree v))
      G.sum_degrees_eq_twice_card_edges h0 h1

/-- Global balanced lower bound on $R_\alpha^0(G)$ for $\alpha < 0$ or $\alpha > 1$ when
$\delta(G) \ge 1$. -/
theorem balancedRpowSum_le_genZerothOrderRandicIndex (hδ : 1 ≤ G.minDegree)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    Real.balancedRpowSum (Fintype.card V) (2 * #G.edgeFinset) α ≤
      G.genZerothOrderRandicIndex α := by
  simpa only [genZerothOrderRandicIndex_eq_sum, Finset.card_univ] using
    Real.balancedRpowSum_le_sum_rpow Finset.univ
      (fun v _ ↦ le_trans hδ (G.minDegree_le_degree v))
      G.sum_degrees_eq_twice_card_edges hα

/-- Equality characterization for `balancedRpowSum_le_genZerothOrderRandicIndex`. -/
theorem balancedRpowSum_eq_genZerothOrderRandicIndex_iff (hδ : 1 ≤ G.minDegree)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    Real.balancedRpowSum (Fintype.card V) (2 * #G.edgeFinset) α =
        G.genZerothOrderRandicIndex α ↔
      ∀ u v : V, G.degree u ≤ G.degree v + 1 := by
  simpa only [genZerothOrderRandicIndex_eq_sum, Finset.card_univ, Finset.mem_univ,
    true_implies] using
    Real.balancedRpowSum_eq_sum_rpow_iff Finset.univ
      (fun v _ ↦ le_trans hδ (G.minDegree_le_degree v))
      G.sum_degrees_eq_twice_card_edges hα

end BalancedGraphBounds

section Witnesses

/-- Concrete evaluation on $K_3$: $R_\alpha^0(K_3) = 3 \cdot 2^\alpha$. -/
theorem genZerothOrderRandicIndex_top_fin_three (α : ℝ) :
    (⊤ : SimpleGraph (Fin 3)).genZerothOrderRandicIndex α = 3 * (2 : ℝ) ^ α := by
  rw [genZerothOrderRandicIndex_top]
  norm_num

/-- Concrete evaluation on $P_4$: $R_\alpha^0(P_4) = 2 \cdot 2^\alpha + 2$. -/
theorem genZerothOrderRandicIndex_pathGraph_four (α : ℝ) :
    (pathGraph 4).genZerothOrderRandicIndex α = 2 * (2 : ℝ) ^ α + 2 := by
  rw [genZerothOrderRandicIndex_pathGraph (by omega)]
  norm_num

/-- Concrete evaluation on $K_{1, 3}$: $R_\alpha^0(K_{1, 3}) = 3^\alpha + 3$. -/
theorem genZerothOrderRandicIndex_clawGraph_three (α : ℝ) :
    (clawGraph 3).genZerothOrderRandicIndex α = (3 : ℝ) ^ α + 3 := by
  rw [genZerothOrderRandicIndex_clawGraph]
  norm_num

/-- For $0 < \alpha < 1$, the claw $K_{1, 3}$ has strictly smaller $R_\alpha^0$ than the path
$P_4$. -/
theorem genZerothOrderRandicIndex_clawGraph_three_lt_pathGraph_four
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (clawGraph 3).genZerothOrderRandicIndex α < (pathGraph 4).genZerothOrderRandicIndex α := by
  rw [genZerothOrderRandicIndex_clawGraph_three, genZerothOrderRandicIndex_pathGraph_four]
  linarith [Real.three_rpow_sub_two_mul_two_rpow_add_one_lt_zero h0 h1]

/-- For $\alpha < 0$ or $\alpha > 1$, the path $P_4$ has strictly smaller $R_\alpha^0$ than the
claw $K_{1, 3}$. -/
theorem genZerothOrderRandicIndex_pathGraph_four_lt_clawGraph_three
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    (pathGraph 4).genZerothOrderRandicIndex α < (clawGraph 3).genZerothOrderRandicIndex α := by
  rw [genZerothOrderRandicIndex_pathGraph_four, genZerothOrderRandicIndex_clawGraph_three]
  linarith [Real.three_rpow_sub_two_mul_two_rpow_add_one_pos hα]

/-- Concrete witness at $\alpha = 1 / 2$: $R_{1/2}^0(K_{1, 3}) < R_{1/2}^0(P_4)$. -/
theorem genZerothOrderRandicIndex_clawGraph_three_half_lt_pathGraph_four_half :
    (clawGraph 3).genZerothOrderRandicIndex (1 / 2) <
      (pathGraph 4).genZerothOrderRandicIndex (1 / 2) :=
  genZerothOrderRandicIndex_clawGraph_three_lt_pathGraph_four (by norm_num) (by norm_num)

/-- Concrete witness at $\alpha = 2$: $R_2^0(P_4) = 10 < 12 = R_2^0(K_{1, 3})$. -/
theorem genZerothOrderRandicIndex_pathGraph_four_two_lt_clawGraph_three_two :
    (pathGraph 4).genZerothOrderRandicIndex 2 = 10 ∧
      (clawGraph 3).genZerothOrderRandicIndex 2 = 12 ∧
      (pathGraph 4).genZerothOrderRandicIndex 2 < (clawGraph 3).genZerothOrderRandicIndex 2 := by
  refine ⟨?_, ?_, genZerothOrderRandicIndex_pathGraph_four_lt_clawGraph_three (Or.inr one_lt_two)⟩
  · rw [genZerothOrderRandicIndex_pathGraph_four]; norm_num
  · rw [genZerothOrderRandicIndex_clawGraph_three]; norm_num

end Witnesses

end SimpleGraph
