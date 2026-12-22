module

public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tournament Domination, Fisher–Ryan Weights, Paradoxical Scaling, and Chromatic Continuity

Closed out-neighborhood properties, game-theoretic fractional domination, greedy logarithmic
dominating sets, quantitative logarithmic paradoxical tournaments, and chromatic continuity under
arc reversal and vertex partitions for tournaments (`Digraph.IsTournament`):

1. **Closed out-neighborhoods and tournament degree averaging**: isomorphism transport, finite
   loopless cardinality, tournament neighborhood partitions, and finite degree averaging for
   `Digraph.closedOutNeighborhood` and `Digraph.closedInNeighborhood`.
2. **Fisher–Ryan tournament game and dominating probability distributions**:
   `Digraph.tournamentGameMatrix`, skew-symmetry and diagonal vanishing on oriented digraphs, and
   the **Fisher–Ryan theorem (1995)** via von Neumann's minimax saddle-point theorem.
3. **Greedy logarithmic dominating sets**:
   `IsTournament.exists_dominating_finset_card_le_ceil_logb_two`.
4. **Quantitative logarithmic Erdős paradoxical tournaments**: `exists_paradoxical_floor_half_log`.
5. **Chromatic continuity and partitions**: `IsTournament.chromaticNumber_reverseArc_le_add_one`,
   `IsTournament.chromaticNumber_le_add_of_union`,
   `IsTournament.chromaticNumber_induce_insert_le_add_one`,
   `IsTournament.exists_partition_chromaticNumber_ge`, and
   `SimpleGraph.exists_le_chromaticNumber_backedgeTournament_eq`.
6. **Concrete `[Nontrivial]` witnesses on `Fin 3`**: positive and negative witnesses on
   `Digraph.cycTournamentFinThree` and `Digraph.ofLinearOrder`.

### Boundary regimes
Because `Digraph.tournamentGameMatrix` tests `D.Adj u v` before `D.Adj v u`, a self-loop `(v, v)`
evaluates to `1` rather than `0`, so `Digraph.tournamentGameMatrix_self` guards with `¬ D.Adj v v`
and skew-symmetry requires `D.IsOriented`. Degree averaging, Fisher–Ryan weights, and greedy
domination require `[Nonempty V]`, whereas chromatic continuity holds for all `[Finite V]`.

## Main declarations

- `Digraph.Iso.closedOutNeighborhood_apply`, `Digraph.Iso.closedInNeighborhood_apply`,
  `Digraph.IsLoopless.ncard_closedOutNeighborhood`,
  `Digraph.IsTournament.exists_two_mul_outDegree_ge_pred`,
  `Digraph.IsTournament.exists_two_mul_ncard_closedOutNeighborhood_ge`
- `Digraph.tournamentGameMatrix`, `Digraph.IsOriented.tournamentGameMatrix_skew`,
  `Digraph.IsOriented.matrixBilinearPayoff_tournamentGameMatrix_self`,
  `Digraph.IsTournament.exists_simplex_closedInNeighborhood_ge_half`,
  `Digraph.IsTournament.exists_prob_closedInNeighborhood_ge_half`,
  `Digraph.IsTournament.exists_simplex_closedOutNeighborhood_ge_half`,
  `Digraph.IsTournament.exists_prob_closedOutNeighborhood_ge_half`
- `Digraph.IsTournament.exists_dominating_finset_card_le_ceil_logb_two`,
  `Digraph.exists_paradoxical_floor_half_log`
- `Digraph.IsTournament.chromaticNumber_reverseArc_le_add_one`,
  `Digraph.IsTournament.chromaticNumber_le_add_of_union`,
  `Digraph.IsTournament.chromaticNumber_induce_insert_le_add_one`,
  `Digraph.IsTournament.exists_partition_chromaticNumber_ge`,
  `SimpleGraph.exists_le_chromaticNumber_backedgeTournament_eq`
- `Digraph.exists_fin_three_fisher_ryan_witness`,
  `Digraph.exists_fin_three_greedy_domination_witness`,
  `Digraph.exists_fin_three_chromatic_continuity_witness`

## References

* António Girão, Kevin Hendrey, Freddie Illingworth, Florian Lehner, Lukas Michel, et al.,
  *Chromatic number is not tournament-local*, arXiv:2305.15585 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph
/-! ### 1. Closed Out-Neighborhoods and Tournament Degree Averaging -/
section ClosedOutNeighborhood
variable {V W : Type*}

/-- A digraph isomorphism maps closed out-neighborhoods to closed out-neighborhoods. -/
theorem Iso.closedOutNeighborhood_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    E.closedOutNeighborhood (φ v) = φ '' D.closedOutNeighborhood v := by
  rw [closedOutNeighborhood_def, closedOutNeighborhood_def, φ.outNeighborSet_apply,
    Set.image_insert_eq]

/-- A digraph isomorphism maps closed in-neighborhoods to closed in-neighborhoods. -/
theorem Iso.closedInNeighborhood_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    E.closedInNeighborhood (φ v) = φ '' D.closedInNeighborhood v := by
  rw [← closedOutNeighborhood_reverse, ← closedOutNeighborhood_reverse, ← φ.reverse_apply,
    φ.reverse.closedOutNeighborhood_apply v]
  rfl

/-- In a finite loopless digraph, `(D.closedOutNeighborhood v).ncard = D.outDegree v + 1`. -/
theorem IsLoopless.ncard_closedOutNeighborhood [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (v : V) : (D.closedOutNeighborhood v).ncard = D.outDegree v + 1 := by
  rw [closedOutNeighborhood_def,
    Set.ncard_insert_of_notMem (hD.not_adj_self v) (Set.toFinite _), outDegree_eq_ncard]

/-- In a tournament `T`, the closed out- and in-neighborhoods of `v` intersect solely at `{v}`. -/
theorem IsTournament.inter_closedOutNeighborhood_closedInNeighborhood {T : Digraph V}
    (hT : T.IsTournament) (v : V) :
    T.closedOutNeighborhood v ∩ T.closedInNeighborhood v = {v} := by
  ext u; simp only [Set.mem_inter_iff, mem_closedOutNeighborhood_iff,
    mem_closedInNeighborhood_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hout, hin⟩ ↦ ?_, fun rfl ↦ ⟨.inl rfl, .inl rfl⟩⟩
  rcases hout with rfl | hvu
  · rfl
  · rcases hin with rfl | huv
    exacts [rfl, (hT.isOriented.not_adj_symm hvu huv).elim]

/-- In a tournament `T`, `T.closedOutNeighborhood v` and `T.inNeighborSet v` are disjoint. -/
theorem IsTournament.disjoint_closedOutNeighborhood_inNeighborSet {T : Digraph V}
    (hT : T.IsTournament) (v : V) :
    Disjoint (T.closedOutNeighborhood v) (T.inNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hu hvu ↦
    hu.elim (fun heq ↦ hT.isLoopless.not_adj_self v (heq ▸ hvu))
      (fun hvw ↦ hT.isOriented.not_adj_symm hvw hvu)

/-- In a tournament `T`, `T.closedInNeighborhood v` and `T.outNeighborSet v` are disjoint. -/
theorem IsTournament.disjoint_closedInNeighborhood_outNeighborSet {T : Digraph V}
    (hT : T.IsTournament) (v : V) :
    Disjoint (T.closedInNeighborhood v) (T.outNeighborSet v) := by
  simpa using (isTournament_reverse_iff.mpr hT).disjoint_closedOutNeighborhood_inNeighborSet v

/-- In a tournament `T`, `T.closedInNeighborhood v` and `T.outNeighborSet v` cover `Set.univ`. -/
theorem IsTournament.closedInNeighborhood_union_outNeighborSet {T : Digraph V}
    (hT : T.IsTournament) (v : V) :
    T.closedInNeighborhood v ∪ T.outNeighborSet v = Set.univ := by
  ext u; simp only [Set.mem_union, mem_closedInNeighborhood_iff, mem_outNeighborSet_iff,
    Set.mem_univ, iff_true]
  by_cases huv : u = v
  exacts [.inl (.inl huv), (hT.adj_or_adj huv).elim (fun h ↦ .inl (.inr h)) .inr]

/-- In a tournament `T`, `T.closedOutNeighborhood v` and `T.inNeighborSet v` cover `Set.univ`. -/
theorem IsTournament.closedOutNeighborhood_union_inNeighborSet {T : Digraph V}
    (hT : T.IsTournament) (v : V) :
    T.closedOutNeighborhood v ∪ T.inNeighborSet v = Set.univ := by
  simpa using (isTournament_reverse_iff.mpr hT).closedInNeighborhood_union_outNeighborSet v

/-- **Tournament outdegree averaging**: every finite nonempty tournament `T` on `V` has a vertex
`x` satisfying `Fintype.card V - 1 ≤ 2 * T.outDegree x`. -/
theorem IsTournament.exists_two_mul_outDegree_ge_pred [Fintype V] [Nonempty V] {T : Digraph V}
    (hT : T.IsTournament) : ∃ x : V, Fintype.card V - 1 ≤ 2 * T.outDegree x := by
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ T.outDegree Finset.univ_nonempty
  refine ⟨x, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := V))⟩
  have hsum : ∑ v : V, (T.outDegree v + T.inDegree v) = Fintype.card V * (Fintype.card V - 1) :=
    (Finset.sum_congr rfl fun v _ ↦ hT.outDegree_add_inDegree v).trans (by simp)
  have htwo : 2 * ∑ v : V, T.outDegree v = Fintype.card V * (Fintype.card V - 1) := by
    rw [two_mul, ← hsum, Finset.sum_add_distrib, T.sum_outDegree_eq_sum_inDegree]
  have hle : ∑ v : V, T.outDegree v ≤ Fintype.card V * T.outDegree x :=
    (Finset.sum_le_sum fun v _ ↦ hx v (Finset.mem_univ v)).trans_eq (by simp)
  calc Fintype.card V * (Fintype.card V - 1) = 2 * ∑ v : V, T.outDegree v := htwo.symm
    _ ≤ 2 * (Fintype.card V * T.outDegree x) := Nat.mul_le_mul_left 2 hle
    _ = Fintype.card V * (2 * T.outDegree x) := by ring

/-- **Closed out-neighborhood averaging**: every finite nonempty tournament `T` on `V` has a vertex
`x` whose closed out-neighborhood covers at least half the vertices
(`Fintype.card V ≤ 2 * (T.closedOutNeighborhood x).ncard`). -/
theorem IsTournament.exists_two_mul_ncard_closedOutNeighborhood_ge [Fintype V] [Nonempty V]
    {T : Digraph V} (hT : T.IsTournament) :
    ∃ x : V, Fintype.card V ≤ 2 * (T.closedOutNeighborhood x).ncard := by
  obtain ⟨x, hx⟩ := hT.exists_two_mul_outDegree_ge_pred
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  exact ⟨x, by rw [hT.isLoopless.ncard_closedOutNeighborhood x]; omega⟩

end ClosedOutNeighborhood

/-! ### 2. Fisher–Ryan Tournament Game and Dominating Probability Distributions -/

section FisherRyan
variable {V : Type*}

/-- The tournament game payoff matrix of a digraph `D`: `1` if `D.Adj u v`, `-1` if `¬ D.Adj u v`
and `D.Adj v u`, and `0` otherwise. -/
noncomputable def tournamentGameMatrix (D : Digraph V) (u v : V) : ℝ := by
  classical exact if D.Adj u v then 1 else if D.Adj v u then -1 else 0

/-- Definitional characterization of `Digraph.tournamentGameMatrix` under decidable adjacency. -/
lemma tournamentGameMatrix_def (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    D.tournamentGameMatrix u v = if D.Adj u v then 1 else if D.Adj v u then -1 else 0 := by
  rw [tournamentGameMatrix]; split_ifs <;> rfl

/-- At any arc `(u, v)` of `D`, `D.tournamentGameMatrix u v = 1`. -/
theorem tournamentGameMatrix_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    D.tournamentGameMatrix u v = 1 := by
  classical rw [tournamentGameMatrix_def, ite_eq_left h]

/-- At any pair `(u, v)` with neither `(u, v)` nor `(v, u)` in `D`,
`D.tournamentGameMatrix u v = 0`. -/
theorem tournamentGameMatrix_of_not_adj {D : Digraph V} {u v : V}
    (huv : ¬ D.Adj u v) (hvu : ¬ D.Adj v u) : D.tournamentGameMatrix u v = 0 := by
  classical rw [tournamentGameMatrix_def, ite_eq_right huv, ite_eq_right hvu]

/-- At any vertex `v` without a self-loop (`¬ D.Adj v v`), `D.tournamentGameMatrix v v = 0`. -/
theorem tournamentGameMatrix_self {D : Digraph V} {v : V} (h : ¬ D.Adj v v) :
    D.tournamentGameMatrix v v = 0 := tournamentGameMatrix_of_not_adj h h

/-- In an oriented digraph `D`, a reverse arc `(v, u)` gives `D.tournamentGameMatrix u v = -1`. -/
theorem IsOriented.tournamentGameMatrix_of_adj_symm {D : Digraph V} (hD : D.IsOriented)
    {u v : V} (h : D.Adj v u) : D.tournamentGameMatrix u v = -1 := by
  classical rw [tournamentGameMatrix_def, ite_eq_right (hD.not_adj_symm h), ite_eq_left h]

/-- In an oriented digraph `D`, `D.tournamentGameMatrix` is skew-symmetric. -/
theorem IsOriented.tournamentGameMatrix_skew {D : Digraph V} (hD : D.IsOriented) (u v : V) :
    D.tournamentGameMatrix u v = - D.tournamentGameMatrix v u := by
  by_cases huv : D.Adj u v
  · rw [tournamentGameMatrix_of_adj huv, hD.tournamentGameMatrix_of_adj_symm huv, neg_neg]
  · by_cases hvu : D.Adj v u
    · rw [hD.tournamentGameMatrix_of_adj_symm hvu, tournamentGameMatrix_of_adj hvu]
    · rw [tournamentGameMatrix_of_not_adj huv hvu,
        tournamentGameMatrix_of_not_adj hvu huv, neg_zero]

/-- In a finite oriented digraph `D`, the bilinear payoff of `D.tournamentGameMatrix` vanishes on
every diagonal pair `(p, p)`. -/
theorem IsOriented.matrixBilinearPayoff_tournamentGameMatrix_self [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (p : Convexity.StdSimplex ℝ V) :
    GameTheory.matrixBilinearPayoff D.tournamentGameMatrix p p = 0 := by
  have hneg : GameTheory.matrixBilinearPayoff D.tournamentGameMatrix p p =
      - GameTheory.matrixBilinearPayoff D.tournamentGameMatrix p p := by
    rw [GameTheory.matrixBilinearPayoff_apply]; conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hD.tournamentGameMatrix_skew u v]; ring
  linarith

/-- **Fisher–Ryan theorem (1995), closed out-neighborhood simplex form**: every finite nonempty
tournament `T` on `V` admits a probability distribution `w ∈ Δ(V)` placing mass at least `1 / 2`
on the closed out-neighborhood `T.closedOutNeighborhood u` of every vertex `u`. -/
theorem IsTournament.exists_simplex_closedOutNeighborhood_ge_half [Fintype V] [Nonempty V]
    {T : Digraph V} (hT : T.IsTournament) :
    ∃ w : Convexity.StdSimplex ℝ V,
      ∀ u : V, (1 / 2 : ℝ) ≤ ∑ v : V, (T.closedOutNeighborhood u).indicator w.weights v := by
  obtain ⟨p, q, hsaddle⟩ :=
    GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff T.tournamentGameMatrix
  have hval_ge : 0 ≤ GameTheory.matrixBilinearPayoff T.tournamentGameMatrix p q := by
    have h := hsaddle p (Set.mem_univ _) p (Set.mem_univ _)
    rwa [hT.isOriented.matrixBilinearPayoff_tournamentGameMatrix_self p] at h
  refine ⟨q, fun u ↦ ?_⟩
  have hrow : 0 ≤ ∑ v : V, T.tournamentGameMatrix u v * q.weights v := by
    have h := hsaddle (Convexity.StdSimplex.single u) (Set.mem_univ _) q (Set.mem_univ _)
    rw [GameTheory.matrixBilinearPayoff_single_left] at h
    exact hval_ge.trans h
  have hsum :
      (1 : ℝ) ≤ 2 * ∑ v : V, (T.closedOutNeighborhood u).indicator q.weights v := by
    calc
      (1 : ℝ) = ∑ v : V, q.weights v := q.total_of_fintype.symm
      _ ≤ ∑ v : V, q.weights v + ∑ v : V, T.tournamentGameMatrix u v * q.weights v :=
        le_add_of_nonneg_right hrow
      _ = ∑ v : V, (q.weights v + T.tournamentGameMatrix u v * q.weights v) :=
        (Finset.sum_add_distrib).symm
      _ ≤ ∑ v : V, 2 * (T.closedOutNeighborhood u).indicator q.weights v := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases huv : v = u
        · subst huv
          rw [tournamentGameMatrix_self (hT.isLoopless.not_adj_self v), zero_mul, add_zero,
            Set.indicator_of_mem (T.self_mem_closedOutNeighborhood v)]
          linarith [q.weights_nonneg v]
        · by_cases hadj : T.Adj u v
          · rw [tournamentGameMatrix_of_adj hadj, one_mul,
              Set.indicator_of_mem (T.mem_closedOutNeighborhood_of_adj hadj)]
            linarith
          · have hvu : T.Adj v u := (hT.adj_iff_not_adj huv).mpr hadj
            have hnot : v ∉ T.closedOutNeighborhood u := by
              rintro (rfl | h)
              · exact huv rfl
              · exact hadj h
            rw [hT.isOriented.tournamentGameMatrix_of_adj_symm hvu, Set.indicator_of_notMem hnot]
            linarith
      _ = 2 * ∑ v : V, (T.closedOutNeighborhood u).indicator q.weights v :=
        (Finset.mul_sum _ _ _).symm
  linarith

/-- **Fisher–Ryan theorem (1995), closed in-neighborhood simplex form**: every finite nonempty
tournament `T` on `V` admits a probability distribution `w ∈ Δ(V)` placing mass at least `1 / 2`
on the closed in-neighborhood `T.closedInNeighborhood u` of every vertex `u`. -/
theorem IsTournament.exists_simplex_closedInNeighborhood_ge_half [Fintype V] [Nonempty V]
    {T : Digraph V} (hT : T.IsTournament) :
    ∃ w : Convexity.StdSimplex ℝ V,
      ∀ u : V, (1 / 2 : ℝ) ≤ ∑ v : V, (T.closedInNeighborhood u).indicator w.weights v := by
  simpa only [closedOutNeighborhood_reverse] using
    (isTournament_reverse_iff.mpr hT).exists_simplex_closedOutNeighborhood_ge_half

/-- **Fisher–Ryan theorem (1995), closed in-neighborhood weight-function form**: every finite
nonempty tournament `T` on `V` admits nonnegative vertex weights summing to `1` with mass at least
`1 / 2` on `T.closedInNeighborhood u` for every `u`. -/
theorem IsTournament.exists_prob_closedInNeighborhood_ge_half [Fintype V] [Nonempty V]
    {T : Digraph V} (hT : T.IsTournament) :
    ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v : V, w v = 1) ∧
      ∀ u : V, (1 / 2 : ℝ) ≤ ∑ v : V, (T.closedInNeighborhood u).indicator w v := by
  obtain ⟨w, hw⟩ := hT.exists_simplex_closedInNeighborhood_ge_half
  exact ⟨w.weights, fun v ↦ w.weights_nonneg v, w.total_of_fintype, hw⟩

/-- **Fisher–Ryan theorem (1995), closed out-neighborhood weight-function form**: every finite
nonempty tournament `T` on `V` admits nonnegative vertex weights summing to `1` with mass at least
`1 / 2` on `T.closedOutNeighborhood u` for every `u`. -/
theorem IsTournament.exists_prob_closedOutNeighborhood_ge_half [Fintype V] [Nonempty V]
    {T : Digraph V} (hT : T.IsTournament) :
    ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v : V, w v = 1) ∧
      ∀ u : V, (1 / 2 : ℝ) ≤ ∑ v : V, (T.closedOutNeighborhood u).indicator w v := by
  obtain ⟨w, hw⟩ := hT.exists_simplex_closedOutNeighborhood_ge_half
  exact ⟨w.weights, fun v ↦ w.weights_nonneg v, w.total_of_fintype, hw⟩

end FisherRyan

/-! ### 3. Greedy Logarithmic Dominating Sets in Tournaments -/

section GreedyDomination

private lemma one_le_ceil_logb_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have := Nat.le_ceil (Real.logb 2 (n : ℝ))
    rw [h0, Nat.cast_zero] at this
    linarith

private lemma two_le_ceil_logb_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  have hlt : (1 : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 < n))
  by_contra hlt2
  have hle1 : ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ 1 := by omega
  have := (Nat.le_ceil (Real.logb 2 (n : ℝ))).trans
    (by exact_mod_cast hle1 : (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) ≤ 1)
  linarith

private lemma one_add_ceil_logb_two_le {r n : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    1 + ⌈Real.logb 2 (r : ℝ)⌉₊ ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h1 : (1 : ℝ) + Real.logb 2 (r : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc
      (1 : ℝ) + Real.logb 2 (r : ℝ) = Real.logb 2 2 + Real.logb 2 (r : ℝ) := by
        rw [Real.logb_self_eq_one (by norm_num)]
      _ = Real.logb 2 (2 * (r : ℝ)) := (Real.logb_mul (by norm_num) hr_pos.ne').symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h2r)
  set k := ⌈Real.logb 2 (n : ℝ)⌉₊
  have hk1 : 1 ≤ k := one_le_ceil_logb_two (by omega)
  have hceil_r : ⌈Real.logb 2 (r : ℝ)⌉₊ ≤ k - 1 := by
    refine Nat.ceil_le.mpr ?_
    have hle_k : Real.logb 2 (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  omega

/-- **Greedy logarithmic dominating set in a finite tournament**: every finite nonempty tournament
`T` on `V` admits a vertex subset `S : Finset V` of cardinality at most `⌈Real.logb 2 |V|⌉₊` whose
out-image omits at most one vertex (`(Set.univ \ T.outImage (S : Set V)).ncard ≤ 1`). -/
theorem IsTournament.exists_dominating_finset_card_le_ceil_logb_two {V : Type*} [Fintype V]
    [Nonempty V] {T : Digraph V} (hT : T.IsTournament) :
    ∃ S : Finset V, S.card ≤ ⌈Real.logb 2 (Fintype.card V)⌉₊ ∧
      (Set.univ \ T.outImage (S : Set V)).ncard ≤ 1 := by
  suffices hstrong : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] [Nonempty W] {D : Digraph W},
      D.IsTournament → Fintype.card W = n →
      ∃ S : Finset W, S.card ≤ ⌈Real.logb 2 (Fintype.card W)⌉₊ ∧
        (Set.univ \ D.outImage (S : Set W)).ncard ≤ 1 ∧ (2 ≤ n → S.Nonempty) by
    obtain ⟨S, hcard, hdom, -⟩ := hstrong (Fintype.card V) hT rfl
    exact ⟨S, hcard, hdom⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ D hD hcardW
    classical
    have hn_pos : 1 ≤ n := hcardW ▸ Fintype.card_pos
    by_cases hn1 : n = 1
    · refine ⟨∅, Nat.zero_le _, ?_, fun h ↦ by omega⟩
      rw [Finset.coe_empty, outImage_empty, Set.sdiff_empty, Set.ncard_univ,
        Nat.card_eq_fintype_card, hcardW, hn1]
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨x, hx⟩ := hD.exists_two_mul_outDegree_ge_pred
      rw [hcardW] at hx
      let R : Set W := D.inNeighborSet x
      have hR_card : Fintype.card R = D.inDegree x := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← inDegree_eq_ncard]
      have hsum_deg := hD.outDegree_add_inDegree x
      rw [hcardW] at hsum_deg
      have h2r : 2 * Fintype.card R ≤ n - 1 := by omega
      by_cases hr0 : Fintype.card R = 0
      · have hR_empty : R = ∅ := by
          rw [← Set.ncard_eq_zero (Set.toFinite R), ← inDegree_eq_ncard, ← hR_card, hr0]
        refine ⟨{x}, by simpa using one_le_ceil_logb_two (hcardW.symm ▸ hn2), ?_,
          fun _ ↦ Finset.singleton_nonempty x⟩
        have hsub : Set.univ \ D.outImage (({x} : Finset W) : Set W) ⊆ {x} := by
          intro w hw; by_contra hwx
          have hwx_in : w ∈ R := (hD.adj_iff_not_adj hwx).mpr fun h ↦ hw.2 ⟨x, by simp, h⟩
          rw [hR_empty] at hwx_in; exact hwx_in
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)
      · by_cases hr1 : Fintype.card R = 1
        · obtain ⟨y⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
          have hR_eq : R = {y.val} := by
            have hnc : R.ncard = 1 := by rw [← inDegree_eq_ncard, ← hR_card, hr1]
            exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr y.property)
              (by rw [hnc, Set.ncard_singleton]) (Set.toFinite R)).symm
          let S : Finset W := {x, y.val}
          refine ⟨S, Finset.card_le_two.trans (two_le_ceil_logb_two (by omega)), ?_,
            fun _ ↦ ⟨x, by simp [S]⟩⟩
          have hsub : Set.univ \ D.outImage (S : Set W) ⊆ {y.val} := by
            intro w hw
            have hnot_x : w ≠ x := fun hwx ↦ hw.2 ⟨y.val, by simp [S], hwx ▸ y.property⟩
            have hwR : w ∈ R :=
              (hD.adj_iff_not_adj hnot_x).mpr fun h ↦ hw.2 ⟨x, by simp [S], h⟩
            rwa [hR_eq] at hwR
          exact (Set.ncard_le_ncard hsub (Set.finite_singleton y.val)).trans_eq
            (Set.ncard_singleton y.val)
        · have hr2 : 2 ≤ Fintype.card R := by omega
          have _ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨S', hS'_card, hS'_dom, hS'_ne⟩ := ih (Fintype.card R) (by omega) (hD.induce R) rfl
          obtain ⟨y₀, hy₀⟩ := hS'_ne hr2
          let S : Finset W := insert x (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
          refine ⟨S, ?_, ?_, fun _ ↦ ⟨x, Finset.mem_insert_self x _⟩⟩
          · have hcardS : S.card ≤ 1 + S'.card := by
              simpa [S, add_comm] using Finset.card_insert_le x
                (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
            exact hcardS.trans ((Nat.add_le_add_left hS'_card 1).trans
              (by rw [hcardW]; exact one_add_ceil_logb_two_le (by omega) (by omega)))
          · have hsub : Set.univ \ D.outImage (S : Set W) ⊆
                Subtype.val '' (Set.univ \ (D.induce R).outImage (S' : Set R)) := fun w hw ↦ by
              have hwx : w ≠ x := fun heq ↦ hw.2 ⟨y₀.val, by simp [S, hy₀], heq ▸ y₀.property⟩
              have hwR : w ∈ R := (hD.adj_iff_not_adj hwx).mpr fun h ↦ hw.2 ⟨x, by simp [S], h⟩
              exact ⟨⟨w, hwR⟩, ⟨Set.mem_univ _, fun ⟨z, hzS', hzw⟩ ↦
                hw.2 ⟨z.val, by simp [S, Finset.mem_coe.mp hzS'], induce_adj.mp hzw⟩⟩, rfl⟩
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              ((Set.ncard_image_of_injective _ Subtype.val_injective).trans_le hS'_dom)

end GreedyDomination

/-! ### 4. Quantitative Logarithmic Erdős Paradoxical Tournaments -/

section ParadoxicalLogarithmic

/-- **Quantitative logarithmic Erdős paradoxical tournaments**: there exists an explicit threshold
`n₀ : ℕ` such that for every `n ≥ n₀`, `Fin n` admits a `⌊Real.log n / 2⌋₊`-paradoxical
tournament. -/
theorem exists_paradoxical_floor_half_log :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ T : Digraph (Fin n),
      T.IsTournament ∧ T.IsParadoxical ⌊Real.log n / 2⌋₊ := by
  refine ⟨max 4 ⌈Real.exp 20⌉₊, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_exp : Real.exp 20 ≤ (n : ℝ) :=
    (Nat.le_ceil (Real.exp 20)).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set y : ℝ := Real.log (n : ℝ) / 2
  set m : ℕ := ⌊y⌋₊
  have hy10 : 10 ≤ y := by
    have hlog : (20 : ℝ) ≤ Real.log (n : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hn_exp
    dsimp only [y]; linarith
  have hy_nonneg : 0 ≤ y := by linarith
  have hexp_y : Real.exp y = Real.sqrt (n : ℝ) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq hn_pos.le (Real.exp_nonneg y), sq, ← Real.exp_add]
    have h2y : y + y = Real.log (n : ℝ) := by dsimp only [y]; ring
    rw [h2y, Real.exp_log hn_pos]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h4y2_lt_sqrt : 4 * y ^ 2 < Real.sqrt (n : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp y hy_nonneg 4
    rw [hexp_y, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at hpow
    have hy2 : 100 ≤ y ^ 2 := by
      have := mul_le_mul hy10 hy10 (by norm_num) hy_nonneg; rw [← sq] at this; linarith
    have h96y2 : 96 * y ^ 2 < y ^ 2 * y ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have hy4 : y ^ 4 = y ^ 2 * y ^ 2 := by ring
    linarith
  have hm_le_y : (m : ℝ) ≤ y := Nat.floor_le hy_nonneg
  have h2m_le_sqrt : (2 : ℝ) ^ m ≤ Real.sqrt (n : ℝ) := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_le_e m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ Real.exp y := Real.exp_le_exp.mpr hm_le_y
      _ = Real.sqrt (n : ℝ) := hexp_y
  have hsqrt_le_half_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
    have h4n : 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by exact_mod_cast hn4 : (4 : ℝ) ≤ n) hn_pos.le
      rwa [← sq] at this
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith
    linarith [le_of_sq_le_sq hsq hn_pos.le]
  have hm_le_half_n : (m : ℝ) ≤ (n : ℝ) / 2 :=
    hm_le_y.trans ((by rw [← hexp_y]; linarith [Real.add_one_le_exp y] :
      y ≤ Real.sqrt (n : ℝ)).trans hsqrt_le_half_n)
  have hm_le_n : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ (n : ℝ))
  refine exists_isTournament_and_isParadoxical_of_exp_lt_one (V := Fin n) (k := m) ?_
  rw [Fintype.card_fin]
  have hchoose_le : (n.choose m : ℝ) ≤ Real.exp (2 * y ^ 2) := by
    have h1 : (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
      have hnat : n.choose m * 1 ≤ n.choose m * m.factorial :=
        Nat.mul_le_mul_left _ (Nat.factorial_pos m)
      rw [mul_one, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose] at hnat
      exact_mod_cast hnat.trans (Nat.descFactorial_le_pow n m)
    have h2 : (n : ℝ) ^ m = Real.exp ((m : ℝ) * (2 * y)) := by
      have hlog : Real.log (n : ℝ) = 2 * y := by dsimp only [y]; ring
      conv_lhs => rw [← Real.exp_log hn_pos, hlog, ← Real.exp_natCast_mul]
    rw [h2] at h1
    have hm2y : (m : ℝ) * (2 * y) ≤ 2 * y ^ 2 :=
      (mul_le_mul_of_nonneg_right hm_le_y (by linarith)).trans_eq (by ring)
    exact h1.trans (Real.exp_le_exp.mpr hm2y)
  have hexp_arg : 2 * y ^ 2 < (2 : ℝ) ^ (-(m : ℤ)) * ((n - m : ℕ) : ℝ) := by
    have hinv : (Real.sqrt (n : ℝ))⁻¹ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast]; exact inv_anti₀ (by positivity) h2m_le_sqrt
    have hsub : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub hm_le_n]; linarith
    have hmul : (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / 2) = Real.sqrt (n : ℝ) / 2 := by
      calc (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / 2)
          = (Real.sqrt (n : ℝ))⁻¹ * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / 2) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = Real.sqrt (n : ℝ) / 2 := by field_simp [hsqrt_pos.ne']
    have hprod := mul_le_mul hinv hsub (by positivity) (by positivity)
    rw [hmul] at hprod; linarith
  calc (n.choose m : ℝ) * Real.exp (-(2 : ℝ) ^ (-(m : ℤ)) * ((n - m : ℕ) : ℝ))
      ≤ Real.exp (2 * y ^ 2) * Real.exp (-(2 : ℝ) ^ (-(m : ℤ)) * ((n - m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hchoose_le (Real.exp_nonneg _)
    _ = Real.exp (2 * y ^ 2 + -(2 : ℝ) ^ (-(m : ℤ)) * ((n - m : ℕ) : ℝ)) := (Real.exp_add _ _).symm
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

end ParadoxicalLogarithmic

/-! ### 5. Tournament Chromatic Continuity under Arc Reversal and Vertex Partitions -/

section ChromaticContinuity
variable {V : Type*}

/-- Single-arc reversal preserves and reflects the tournament property. -/
@[simp] theorem isTournament_reverseArc_iff {D : Digraph V} {u v : V} :
    (D.reverseArc u v).IsTournament ↔ D.IsTournament := by
  rw [isTournament_iff, isTournament_iff, isOrientationOf_reverseArc_iff]

/-- Reversing a single pair in a tournament yields a tournament. -/
theorem IsTournament.reverseArc {T : Digraph V} (hT : T.IsTournament) (u v : V) :
    (T.reverseArc u v).IsTournament :=
  isTournament_reverseArc_iff.mpr hT

private lemma isAcyclic_induce_of_subsingleton {D : Digraph V} (hD : D.IsLoopless) {S : Set V}
    (hS : S.Subsingleton) : (D.induce S).IsAcyclic := by
  intro x hx
  obtain ⟨y, hxy, -⟩ := Relation.TransGen.head'_iff.mp hx
  have hEq : x.val = y.val := hS x.property y.property
  have hadj : D.Adj x.val y.val := induce_adj.mp hxy
  exact hD.not_adj_self x.val (hEq ▸ hadj)

/-- **Single-arc reversal chromatic continuity**: reversing any single pair `(u, v)` in a finite
tournament `T` increases its chromatic number by at most `1`. -/
theorem IsTournament.chromaticNumber_reverseArc_le_add_one [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (u v : V) :
    (T.reverseArc u v).chromaticNumber ≤ T.chromaticNumber + 1 := by
  classical
  obtain ⟨c, hc⟩ := hT.chromaticNumber_le_iff_acyclicColorable.mp le_rfl
  rw [(hT.reverseArc u v).chromaticNumber_le_iff_acyclicColorable]
  let c' : V → Fin (T.chromaticNumber + 1) :=
    fun x ↦ if x = u then Fin.last T.chromaticNumber else (c x).castSucc
  refine ⟨c', fun a ↦ ?_⟩
  refine Fin.lastCases ?_ (fun b ↦ ?_) a
  · have hmem_last : ∀ x, c' x = Fin.last T.chromaticNumber → x = u := fun x hx ↦ by
      by_contra hne
      simp only [c', ite_eq_right hne] at hx
      exact Fin.castSucc_ne_last (c x) hx
    exact isAcyclic_induce_of_subsingleton (hT.reverseArc u v).isLoopless
      fun x hx y hy ↦ (hmem_last x hx).trans (hmem_last y hy).symm
  · have hmem : ∀ x : c' ⁻¹' {b.castSucc}, x.val ≠ u ∧ c x.val = b := fun x ↦ by
      have hx' : c' x.val = b.castSucc := x.property
      by_cases hxu : x.val = u
      · simp only [c', ite_eq_left hxu] at hx'
        exact (Fin.castSucc_ne_last b hx'.symm).elim
      · simp only [c', ite_eq_right hxu] at hx'
        exact ⟨hxu, Fin.castSucc_injective _ hx'⟩
    let φ : ((T.reverseArc u v).induce (c' ⁻¹' {b.castSucc})).Hom (T.induce (c ⁻¹' {b})) :=
      ⟨fun x ↦ ⟨x.val, (hmem x).2⟩, fun {x y} hxy ↦ induce_adj.mpr <|
        (reverseArc_adj_of_ne (fun h ↦ (hmem x).1 h.1) (fun h ↦ (hmem y).1 h.2)).mp
          (induce_adj.mp hxy)⟩
    exact φ.isAcyclic_of_codomain (hc b)

/-- **Subadditivity under vertex covers**: if `A ∪ B = Set.univ` in a finite tournament `T`, then
`T.chromaticNumber ≤ (T.induce A).chromaticNumber + (T.induce B).chromaticNumber`. -/
theorem IsTournament.chromaticNumber_le_add_of_union [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {A B : Set V} (hAB : A ∪ B = Set.univ) :
    T.chromaticNumber ≤ (T.induce A).chromaticNumber + (T.induce B).chromaticNumber := by
  classical
  set kA := (T.induce A).chromaticNumber; set kB := (T.induce B).chromaticNumber
  obtain ⟨cA, hcA⟩ := (hT.induce A).chromaticNumber_le_iff_acyclicColorable.mp le_rfl
  obtain ⟨cB, hcB⟩ := (hT.induce B).chromaticNumber_le_iff_acyclicColorable.mp le_rfl
  rw [hT.chromaticNumber_le_iff_acyclicColorable]
  have hmemB : ∀ {v : V}, v ∉ A → v ∈ B := fun {v} hvA ↦
    ((Set.mem_union v A B).mp (hAB.symm ▸ Set.mem_univ v)).resolve_left hvA
  let c : V → Fin (kA + kB) := fun v ↦
    if hv : v ∈ A then Fin.castAdd kB (cA ⟨v, hv⟩) else Fin.natAdd kA (cB ⟨v, hmemB hv⟩)
  refine ⟨c, fun a ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a⟩
  · have hmem : ∀ x : c ⁻¹' {Fin.castAdd kB i}, ∃ hxA : x.val ∈ A, cA ⟨x.val, hxA⟩ = i := fun x ↦ by
      have hx' : c x.val = Fin.castAdd kB i := x.property
      by_cases hxA : x.val ∈ A
      · simp only [c, dite_eq_left hxA] at hx'; exact ⟨hxA, Fin.castAdd_injective kA kB hx'⟩
      · simp only [c, dite_eq_right hxA] at hx'
        have hlt := i.isLt; have heq := congrArg Fin.val hx'
        simp only [Fin.val_natAdd, Fin.val_castAdd] at heq; omega
    let φ : (T.induce (c ⁻¹' {Fin.castAdd kB i})).Hom ((T.induce A).induce (cA ⁻¹' {i})) :=
      ⟨fun x ↦ ⟨⟨x.val, (hmem x).1⟩, (hmem x).2⟩, fun {x y} hxy ↦ by
        have h1 : T.Adj x.val y.val := induce_adj.mp hxy; exact induce_adj.mpr (induce_adj.mpr h1)⟩
    exact φ.isAcyclic_of_codomain (hcA i)
  · have hmem : ∀ x : c ⁻¹' {Fin.natAdd kA j}, ∃ hxB : x.val ∈ B, cB ⟨x.val, hxB⟩ = j := fun x ↦ by
      have hx' : c x.val = Fin.natAdd kA j := x.property
      by_cases hxA : x.val ∈ A
      · simp only [c, dite_eq_left hxA] at hx'
        have hlt := (cA ⟨x.val, hxA⟩).isLt; have heq := congrArg Fin.val hx'
        simp only [Fin.val_castAdd, Fin.val_natAdd] at heq; omega
      · simp only [c, dite_eq_right hxA] at hx'
        exact ⟨hmemB hxA, Fin.natAdd_injective kB kA hx'⟩
    let φ : (T.induce (c ⁻¹' {Fin.natAdd kA j})).Hom ((T.induce B).induce (cB ⁻¹' {j})) :=
      ⟨fun x ↦ ⟨⟨x.val, (hmem x).1⟩, (hmem x).2⟩, fun {x y} hxy ↦ by
        have h1 : T.Adj x.val y.val := induce_adj.mp hxy; exact induce_adj.mpr (induce_adj.mpr h1)⟩
    exact φ.isAcyclic_of_codomain (hcB j)

/-- **One-vertex insertion chromatic continuity**: inserting a vertex `v` into `S` in a finite
tournament `T` increases `(T.induce S).chromaticNumber` by at most `1`. -/
theorem IsTournament.chromaticNumber_induce_insert_le_add_one [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (S : Set V) (v : V) :
    (T.induce (insert v S)).chromaticNumber ≤ (T.induce S).chromaticNumber + 1 := by
  classical
  set k := (T.induce S).chromaticNumber
  obtain ⟨c, hc⟩ := (hT.induce S).chromaticNumber_le_iff_acyclicColorable.mp le_rfl
  rw [(hT.induce (insert v S)).chromaticNumber_le_iff_acyclicColorable]
  let c' : ↥(insert v S) → Fin (k + 1) :=
    fun x ↦ if hx : x.val ∈ S then (c ⟨x.val, hx⟩).castSucc else Fin.last k
  refine ⟨c', fun a ↦ Fin.lastCases ?_ (fun b ↦ ?_) a⟩
  · have hmem_last : ∀ x : ↥(insert v S), c' x = Fin.last k → x.val = v := fun x hx ↦ by
      by_cases hxS : x.val ∈ S
      · simp only [c', dite_eq_left hxS] at hx
        exact (Fin.castSucc_ne_last (c ⟨x.val, hxS⟩) hx).elim
      · exact (Set.mem_insert_iff.mp x.property).resolve_right hxS
    exact isAcyclic_induce_of_subsingleton (hT.induce (insert v S)).isLoopless
      fun x hx y hy ↦ Subtype.ext ((hmem_last x hx).trans (hmem_last y hy).symm)
  · have hmem : ∀ x : c' ⁻¹' {b.castSucc}, ∃ hxS : x.val.val ∈ S, c ⟨x.val.val, hxS⟩ = b :=
      fun x ↦ by
      have hx' : c' x.val = b.castSucc := x.property
      by_cases hxS : x.val.val ∈ S
      · simp only [c', dite_eq_left hxS] at hx'; exact ⟨hxS, Fin.castSucc_injective _ hx'⟩
      · simp only [c', dite_eq_right hxS] at hx'; exact (Fin.castSucc_ne_last b hx'.symm).elim
    let φ : ((T.induce (insert v S)).induce (c' ⁻¹' {b.castSucc})).Hom
        ((T.induce S).induce (c ⁻¹' {b})) :=
      ⟨fun x ↦ ⟨⟨x.val.val, (hmem x).1⟩, (hmem x).2⟩, fun {x y} hxy ↦ by
        have h1 : (T.induce (insert v S)).Adj x.val y.val := induce_adj.mp hxy
        have h2 : T.Adj x.val.val y.val.val := induce_adj.mp h1
        exact induce_adj.mpr (induce_adj.mpr h2)⟩
    exact φ.isAcyclic_of_codomain (hc b)

private lemma exists_eq_of_step_le_one {f : ℕ → ℕ} {a m : ℕ}
    (h0 : f 0 ≤ a) (hm : a ≤ f m) (hstep : ∀ j < m, f (j + 1) ≤ f j + 1) :
    ∃ i ≤ m, f i = a := by
  induction m with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hm⟩
  | succ m ih =>
    by_cases ha : a ≤ f m
    · obtain ⟨i, hi, hfi⟩ := ih ha fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
      exact ⟨i, hi.trans (Nat.le_succ m), hfi⟩
    · have hle := hstep m (Nat.lt_succ_self m); exact ⟨m + 1, le_rfl, by omega⟩

/-- **Chromatic vertex-partition theorem**: whenever `a + b ≤ T.chromaticNumber` in a finite
tournament `T`, the vertex set partitions into disjoint subsets `A, B` covering `Set.univ` with
`a ≤ (T.induce A).chromaticNumber` and `b ≤ (T.induce B).chromaticNumber`. -/
theorem IsTournament.exists_partition_chromaticNumber_ge [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {a b : ℕ} (hab : a + b ≤ T.chromaticNumber) :
    ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧
      a ≤ (T.induce A).chromaticNumber ∧ b ≤ (T.induce B).chromaticNumber := by
  cases nonempty_fintype V
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let P : ℕ → Set V := fun i ↦ {v : V | (e.symm v).val < i}
  let f : ℕ → ℕ := fun i ↦ (T.induce (P i)).chromaticNumber
  have hf0 : f 0 = 0 := by
    have hP0 : P 0 = ∅ := by ext v; simp [P]
    have _ : IsEmpty (P 0) := by rw [hP0]; infer_instance
    exact chromaticNumber_of_isEmpty _
  have hfn : f n = T.chromaticNumber := by
    have hPn : P n = Set.univ := by ext v; simp [P, n]
    let φ : (T.induce (P n)).Iso T :=
      ⟨⟨fun x ↦ x.val, fun v ↦ ⟨v, hPn.symm ▸ Set.mem_univ v⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ induce_adj.symm⟩
    exact φ.chromaticNumber_eq
  have hstep : ∀ j < n, f (j + 1) ≤ f j + 1 := fun j hj ↦ by
    have hPins : P (j + 1) = insert (e ⟨j, hj⟩) (P j) := by
      ext v; simp only [P, Set.mem_ofPred_eq, Set.mem_insert_iff]
      refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (fun heq ↦ by simp [heq]) (fun hv ↦ by omega)⟩
      by_cases hjeq : (e.symm v).val = j
      · exact .inl (by simpa using congrArg e (Fin.ext hjeq : e.symm v = ⟨j, hj⟩))
      · exact .inr (by omega)
    dsimp only [f]; rw [hPins]
    exact hT.chromaticNumber_induce_insert_le_add_one (P j) (e ⟨j, hj⟩)
  obtain ⟨i, -, hfi⟩ := exists_eq_of_step_le_one (f := f) (a := a) (m := n)
    (by omega) (by omega) hstep
  refine ⟨P i, (P i)ᶜ, disjoint_compl_right, Set.union_compl_self (P i), le_of_eq hfi.symm, ?_⟩
  have hsub := hT.chromaticNumber_le_add_of_union (Set.union_compl_self (P i))
  have hPi : (T.induce (P i)).chromaticNumber = a := hfi
  omega

end ChromaticContinuity
end Digraph

namespace SimpleGraph
section BackedgeChromaticIVT
variable {V : Type*}

/-- The backedge tournament of the empty simple graph `⊥` under `l` is `Digraph.ofLinearOrder l`.
-/
@[simp] theorem backedgeTournament_bot (l : LinearOrder V) :
    (⊥ : SimpleGraph V).backedgeTournament l = Digraph.ofLinearOrder l := by
  ext u v; simp [backedgeTournament_adj, Digraph.ofLinearOrder_adj]

/-- Deleting an edge `s(u, v)` from `G` reverses the corresponding arc `(u, v)` in
`G.backedgeTournament l`. -/
theorem backedgeTournament_deleteEdges_singleton {G : SimpleGraph V} (l : LinearOrder V)
    {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).backedgeTournament l =
      (G.backedgeTournament l).reverseArc u v := by
  ext x y
  by_cases hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Digraph.reverseArc_adj_left_right, backedgeTournament_adj, backedgeTournament_adj,
        deleteEdges_adj]
      simp [huv.symm]
    · rw [Digraph.reverseArc_adj_right_left, backedgeTournament_adj, backedgeTournament_adj,
        deleteEdges_adj, Sym2.eq_swap]
      simp [huv]
  · push Not at hxy
    have hne : s(x, y) ≠ s(u, v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy.1 rfl rfl
      · exact hxy.2 rfl rfl
    rw [Digraph.reverseArc_adj_of_ne (fun ⟨h1, h2⟩ ↦ hxy.1 h1 h2) (fun ⟨h1, h2⟩ ↦ hxy.2 h1 h2),
      backedgeTournament_adj, backedgeTournament_adj, deleteEdges_adj]
    simp [hne]

/-- **Backedge tournament chromatic intermediate-value theorem**: on a finite nonempty vertex type
`V` with linear order `l`, for any simple graph `G` and every integer `k` with
`1 ≤ k ≤ (G.backedgeTournament l).chromaticNumber`, there exists a spanning subgraph `H ≤ G` with
`(H.backedgeTournament l).chromaticNumber = k`. -/
theorem exists_le_chromaticNumber_backedgeTournament_eq [Finite V] [Nonempty V]
    {G : SimpleGraph V} (l : LinearOrder V) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ (G.backedgeTournament l).chromaticNumber) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (H.backedgeTournament l).chromaticNumber = k := by
  suffices hind : ∀ m : ℕ, ∀ G : SimpleGraph V, G.edgeSet.ncard = m →
      k ≤ (G.backedgeTournament l).chromaticNumber →
      ∃ H : SimpleGraph V, H ≤ G ∧ (H.backedgeTournament l).chromaticNumber = k by
    exact hind G.edgeSet.ncard G rfl hk
  intro m; induction m with
  | zero =>
    intro G hcard _
    have hempty : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite G.edgeSet)).mp hcard
    have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      exact fun huv ↦ by have hmem : s(u, v) ∈ G.edgeSet := huv; rwa [hempty] at hmem
    subst hbot
    have hchi : ((⊥ : SimpleGraph V).backedgeTournament l).chromaticNumber = 1 := by
      rw [backedgeTournament_bot]
      exact (Digraph.isTournament_ofLinearOrder l).chromaticNumber_eq_one_of_isTrans
        (Digraph.isTrans_ofLinearOrder l)
    exact ⟨⊥, le_rfl, by omega⟩
  | succ m ih =>
    intro G hcard hle
    by_cases heq : (G.backedgeTournament l).chromaticNumber = k
    · exact ⟨G, le_rfl, heq⟩
    · obtain ⟨e, he⟩ : G.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite G.edgeSet)).mp (by omega)
      induction e using Sym2.ind with
      | _ u v =>
        let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
        have hG'_edge : G'.edgeSet = G.edgeSet \ {s(u, v)} := by
          ext e'; simp [G', edgeSet_deleteEdges]
        have hG'_card : G'.edgeSet.ncard = m := by
          have hadd := Set.ncard_sdiff_singleton_add_one he (Set.toFinite G.edgeSet)
          rw [← hG'_edge, hcard] at hadd; omega
        have hstep : (G.backedgeTournament l).chromaticNumber ≤
            (G'.backedgeTournament l).chromaticNumber + 1 := by
          have hrev : (G'.backedgeTournament l).reverseArc u v = G.backedgeTournament l := by
            rw [backedgeTournament_deleteEdges_singleton l he, Digraph.reverseArc_reverseArc]
          rw [← hrev]
          exact (G'.isTournament_backedgeTournament l).chromaticNumber_reverseArc_le_add_one u v
        obtain ⟨H, hHG', hHchi⟩ := ih G' hG'_card (by omega)
        exact ⟨H, hHG'.trans (G.deleteEdges_le {s(u, v)}), hHchi⟩

end BackedgeChromaticIVT
end SimpleGraph

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

namespace Digraph
section FinThreeWitnesses

private lemma sum_indicator_barycenter_ge_half {S : Set (Fin 3)} {a b : Fin 3}
    (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) :
    (1 / 2 : ℝ) ≤ ∑ v : Fin 3, S.indicator
      (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights v := by
  let w := Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)
  have hle : ∑ v ∈ ({a, b} : Finset (Fin 3)), S.indicator w.weights v ≤
      ∑ v : Fin 3, S.indicator w.weights v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
      Set.indicator_nonneg (fun x _ ↦ w.weights_nonneg x) v
  rw [Finset.sum_pair hab, Set.indicator_of_mem ha, Set.indicator_of_mem hb] at hle
  simp only [w, Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_fin,
    Nat.cast_ofNat] at hle
  linarith

private lemma sum_indicator_single_eq {S : Set (Fin 3)} {a : Fin 3} :
    ∑ v : Fin 3, S.indicator (Convexity.StdSimplex.single (R := ℝ) a).weights v =
      S.indicator (1 : Fin 3 → ℝ) a := by
  rw [Finset.sum_eq_single a]
  · by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha,
        Convexity.StdSimplex.weights_single, Finsupp.single_eq_same, Pi.one_apply]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  · intro b _ hba
    by_cases hb : b ∈ S
    · rw [Set.indicator_of_mem hb, Convexity.StdSimplex.weights_single,
        Finsupp.single_eq_of_ne hba]
    · exact Set.indicator_of_notMem hb _
  · exact fun ha ↦ (ha (Finset.mem_univ a)).elim

/-- Positive and negative Fisher–Ryan weight witnesses on `Fin 3`: on `cycTournamentFinThree`,
the uniform barycenter achieves weight `2 / 3 ≥ 1 / 2` on every closed in- and out-neighborhood
while `StdSimplex.single 0` fails at `u = 2`; on `ofLinearOrder (Fin 3)`, `StdSimplex.single 0`
achieves weight `1 ≥ 1 / 2` on every closed in-neighborhood while `StdSimplex.single 2` fails at
`u = 0`. -/
theorem exists_fin_three_fisher_ryan_witness :
    (∀ u : Fin 3, (1 / 2 : ℝ) ≤
        ∑ v : Fin 3, (cycTournamentFinThree.closedInNeighborhood u).indicator
          (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights v) ∧
    (∀ u : Fin 3, (1 / 2 : ℝ) ≤
        ∑ v : Fin 3, (cycTournamentFinThree.closedOutNeighborhood u).indicator
          (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights v) ∧
    ¬ ((1 / 2 : ℝ) ≤
        ∑ v : Fin 3, (cycTournamentFinThree.closedInNeighborhood 2).indicator
          (Convexity.StdSimplex.single (R := ℝ) (0 : Fin 3)).weights v) ∧
    (∀ u : Fin 3, (1 / 2 : ℝ) ≤
        ∑ v : Fin 3,
          ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).closedInNeighborhood u).indicator
            (Convexity.StdSimplex.single (R := ℝ) (0 : Fin 3)).weights v) ∧
    ¬ ((1 / 2 : ℝ) ≤
        ∑ v : Fin 3,
          ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).closedInNeighborhood 0).indicator
            (Convexity.StdSimplex.single (R := ℝ) (2 : Fin 3)).weights v) := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, ?_, fun u ↦ ?_, ?_⟩
  · fin_cases u
    · exact sum_indicator_barycenter_ge_half (a := 0) (b := 2) (by decide) (by simp) (by simp)
    · exact sum_indicator_barycenter_ge_half (a := 0) (b := 1) (by decide) (by simp) (by simp)
    · exact sum_indicator_barycenter_ge_half (a := 1) (b := 2) (by decide) (by simp) (by simp)
  · fin_cases u
    · exact sum_indicator_barycenter_ge_half (a := 0) (b := 1) (by decide) (by simp) (by simp)
    · exact sum_indicator_barycenter_ge_half (a := 1) (b := 2) (by decide) (by simp) (by simp)
    · exact sum_indicator_barycenter_ge_half (a := 2) (b := 0) (by decide) (by simp) (by simp)
  · rw [sum_indicator_single_eq, Set.indicator_of_notMem (by simp)]; norm_num
  · rw [sum_indicator_single_eq, Set.indicator_of_mem (by fin_cases u <;> simp), Pi.one_apply]
    norm_num
  · rw [sum_indicator_single_eq, Set.indicator_of_notMem (by simp)]; norm_num

/-- Positive and negative greedy dominating-set witnesses on `Fin 3`: in `cycTournamentFinThree`,
`S = {0, 1}` achieves `(Set.univ \ outImage S).ncard = 1` with `S.card = 2 ≤ ⌈log₂ 3⌉₊`, whereas no
singleton `{v}` leaves at most `1` vertex outside its out-image; in `ofLinearOrder (Fin 3)`, the
singleton `{0}` already leaves only `{0}` outside its out-image. -/
theorem exists_fin_three_greedy_domination_witness :
    (({0, 1} : Finset (Fin 3)).card ≤ ⌈Real.logb 2 (Fintype.card (Fin 3))⌉₊ ∧
      (Set.univ \
        cycTournamentFinThree.outImage (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).ncard = 1) ∧
    (∀ v : Fin 3,
      ¬ (Set.univ \
          cycTournamentFinThree.outImage (({v} : Finset (Fin 3)) : Set (Fin 3))).ncard ≤ 1) ∧
    (Set.univ \ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outImage
      (({0} : Finset (Fin 3)) : Set (Fin 3))).ncard = 1 := by
  refine ⟨⟨by simpa using two_le_ceil_logb_two (n := Fintype.card (Fin 3)) (by decide), ?_⟩,
    fun v ↦ ?_, ?_⟩
  · have heq : Set.univ \
        cycTournamentFinThree.outImage (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) = {0} := by
      ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_singleton]
  · have hpair : ∃ a b : Fin 3, a ≠ b ∧
        Set.univ \ cycTournamentFinThree.outImage (({v} : Finset (Fin 3)) : Set (Fin 3)) =
          {a, b} := by
      fin_cases v
      · exact ⟨0, 2, by decide, by ext x; fin_cases x <;> simp⟩
      · exact ⟨0, 1, by decide, by ext x; fin_cases x <;> simp⟩
      · exact ⟨1, 2, by decide, by ext x; fin_cases x <;> simp⟩
    obtain ⟨a, b, hab, heq⟩ := hpair
    rw [heq, Set.ncard_pair hab]; decide
  · have heq : Set.univ \ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outImage
        (({0} : Finset (Fin 3)) : Set (Fin 3)) = {0} := by
      ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_singleton]

/-- Concrete chromatic continuity, partition, and backedge witnesses on `Fin 3`:
reversing `(2, 0)` in `cycTournamentFinThree` yields `ofLinearOrder (Fin 3)` (shifting
`chromaticNumber` from `2` to `1`, and conversely from `1` to `2`); `{0}` and `{1, 2}` partition
`Fin 3` into two chromatic-number-`1` subtournaments of `cycTournamentFinThree`; and the
single-edge backedge graph `SimpleGraph.fromEdgeSet {s(0, 2)}` realizes `cycTournamentFinThree`
with chromatic number `2` above `⊥` with chromatic number `1`. -/
theorem exists_fin_three_chromatic_continuity_witness :
    cycTournamentFinThree.reverseArc 2 0 = ofLinearOrder (inferInstance : LinearOrder (Fin 3)) ∧
    cycTournamentFinThree.chromaticNumber = 2 ∧
    (cycTournamentFinThree.reverseArc 2 0).chromaticNumber = 1 ∧
    (Disjoint ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) ∧
      ({0} : Set (Fin 3)) ∪ ({1, 2} : Set (Fin 3)) = Set.univ ∧
      (cycTournamentFinThree.induce ({0} : Set (Fin 3))).chromaticNumber = 1 ∧
      (cycTournamentFinThree.induce ({1, 2} : Set (Fin 3))).chromaticNumber = 1) ∧
    (∃ G : SimpleGraph (Fin 3),
      (G.backedgeTournament (inferInstance : LinearOrder (Fin 3))).chromaticNumber = 2 ∧
      ((⊥ : SimpleGraph (Fin 3)).backedgeTournament
        (inferInstance : LinearOrder (Fin 3))).chromaticNumber = 1 ∧
      (⊥ : SimpleGraph (Fin 3)) ≤ G) := by
  have hrev : cycTournamentFinThree.reverseArc 2 0 =
      ofLinearOrder (inferInstance : LinearOrder (Fin 3)) := by
    ext u v; fin_cases u <;> fin_cases v <;> simp
  have hchi_lin : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).chromaticNumber = 1 :=
    (isTournament_ofLinearOrder _).chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)
  have htrans0 : IsTrans ({0} : Set (Fin 3))
      (cycTournamentFinThree.induce ({0} : Set (Fin 3))).Adj :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ _ hxy _ ↦ (isTournament_cycTournamentFinThree.isLoopless.not_adj_self 0
      (by have h : cycTournamentFinThree.Adj x y := induce_adj.mp hxy
          rwa [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at h)).elim⟩
  have htrans12 : IsTrans ({1, 2} : Set (Fin 3))
      (cycTournamentFinThree.induce ({1, 2} : Set (Fin 3))).Adj :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz ↦ by
      rw [induce_adj] at hxy hyz ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp_all⟩
  have _ : Nonempty ({0} : Set (Fin 3)) := ⟨⟨0, Set.mem_singleton 0⟩⟩
  have _ : Nonempty ({1, 2} : Set (Fin 3)) := ⟨⟨1, by simp⟩⟩
  refine ⟨hrev, chromaticNumber_cycTournamentFinThree, by rw [hrev, hchi_lin],
    ⟨by simp, by ext x; fin_cases x <;> simp,
      (isTournament_cycTournamentFinThree.induce _).chromaticNumber_eq_one_of_isTrans htrans0,
      (isTournament_cycTournamentFinThree.induce _).chromaticNumber_eq_one_of_isTrans htrans12⟩,
    ⟨SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}, ?_, by rw [SimpleGraph.backedgeTournament_bot,
      hchi_lin], bot_le⟩⟩
  have hbt : (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}).backedgeTournament
      (inferInstance : LinearOrder (Fin 3)) = cycTournamentFinThree := by
    ext u v; fin_cases u <;> fin_cases v <;> simp
  rw [hbt, chromaticNumber_cycTournamentFinThree]

end FinThreeWitnesses
end Digraph
