module

public import PaperLib.Combinatorics.Digraph.KDomination.Basic
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Digraph.RobustCriteria
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Upper Bound on Directed $k$-Domination

Average and median degree invariants for finite directed graphs (`Digraph V`) and the
probabilistic upper bound on the directed $k$-domination number $\gamma_k(D)$ via random
vertex selection with alteration:

1. **Average and median degree invariants**:
   `Digraph.averageOutDegree`, `Digraph.averageInDegree`,
   `Digraph.averageOutDegree_eq_averageInDegree`, `Digraph.minInDegree_le_averageInDegree`,
   `Digraph.averageInDegree_le_maxInDegree`, `Digraph.medianInDegree` (via
   `Digraph.sortedInDegreeSeq`), odd/even cardinality formulas, min/max bounds, isomorphism
   invariance, and the simple-graph minimum-degree bridge
   `SimpleGraph.minInDegree_toDigraph_eq_minDegree`.
2. **Probabilistic upper bound on $\gamma_k(D)$**:
   `Digraph.probDomUpperBound`, `Digraph.probDomOptimalProb`,
   `Digraph.probDomOptimalProb_mem_Ioo`, `Digraph.probDomUpperBound_at_optimalProb`,
   `Digraph.probDomUpperBound_optimal_le` (algebraic convexity via `geom_sum₂_mul`),
   `Digraph.kDominationNumber_le_probDomUpperBound` (proved using
   `ProbabilityTheory.setBernoulli` and the alteration $X \cup (V \setminus C_k(D, X))$), and
   the optimized bound `Digraph.kDominationNumber_le_probBound`.
3. **Simple-graph specialization**:
   `SimpleGraph.kDominationNumber_le_probBound` for finite simple graphs with
   $1 \le k \le \delta(G)$.
4. **Concrete witnesses and looplessness sharpness**:
   `Digraph.cycleFinThree_probBound_witness` ($\gamma_1(\vec{C}_3) = 2 \le 9 / 4$),
   `Digraph.completeLooplessFinFour_probBound_witness`
   ($\gamma_2(K_4^{\leftrightarrow}) = 2 \le 28 / 9$), and
   `Digraph.topUnit_not_isLoopless_probBound_counterexample` showing that `Digraph.IsLoopless`
   cannot be omitted.

## Main declarations

- `Digraph.averageOutDegree`, `Digraph.averageInDegree`,
  `Digraph.averageOutDegree_eq_averageInDegree`, `Digraph.minInDegree_le_averageInDegree`,
  `Digraph.averageInDegree_le_maxInDegree`, `Digraph.Iso.averageOutDegree_eq`,
  `Digraph.Iso.averageInDegree_eq`
- `Digraph.medianInDegree`, `Digraph.medianInDegree_of_odd`, `Digraph.medianInDegree_of_even`,
  `Digraph.minInDegree_le_medianInDegree`, `Digraph.medianInDegree_le_maxInDegree`,
  `Digraph.Iso.medianInDegree_eq`, `SimpleGraph.minInDegree_toDigraph_eq_minDegree`
- `Digraph.probDomUpperBound`, `Digraph.probDomOptimalProb`,
  `Digraph.probDomOptimalProb_mem_Ioo`, `Digraph.probDomUpperBound_at_optimalProb`,
  `Digraph.probDomUpperBound_optimal_le`, `Digraph.kDominationNumber_le_probDomUpperBound`,
  `Digraph.kDominationNumber_le_probBound`
- `SimpleGraph.kDominationNumber_le_probBound`
- `Digraph.cycleFinThree_probBound_witness`,
  `Digraph.completeLooplessFinFour_probBound_witness`,
  `Digraph.topUnit_not_isLoopless_probBound_counterexample`

## References

* Lukas Dijkstra, Andrei Gagarin, Padraig Corcoran, Rhyd Lewis, *Greedy and randomized
  heuristics for optimization of k-domination models in digraphs and road networks*,
  arXiv:2409.04226 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Digraph

/-! ### 1. Average and Median Degree Invariants -/

section DegreeStats

variable {V W : Type*}

/-- The average out-degree `(∑ v, D.outDegree v) / Fintype.card V` of a finite digraph `D`
(returning `0` when `V` is empty). -/
noncomputable def averageOutDegree [Fintype V] (D : Digraph V) : ℝ :=
  (∑ v : V, (D.outDegree v : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `Digraph.averageOutDegree`. -/
lemma averageOutDegree_def [Fintype V] (D : Digraph V) :
    D.averageOutDegree = (∑ v : V, (D.outDegree v : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- Digraph isomorphisms preserve average out-degree. -/
theorem Iso.averageOutDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.averageOutDegree = E.averageOutDegree := by
  rw [averageOutDegree_def, averageOutDegree_def, Fintype.card_congr φ.toEquiv,
    ← φ.toEquiv.sum_comp (fun w ↦ (E.outDegree w : ℝ))]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ congrArg Nat.cast (φ.outDegree_eq v).symm

/-- The average in-degree `(∑ v, D.inDegree v) / Fintype.card V` of a finite digraph `D`
(returning `0` when `V` is empty). -/
noncomputable def averageInDegree [Fintype V] (D : Digraph V) : ℝ :=
  (∑ v : V, (D.inDegree v : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `Digraph.averageInDegree`. -/
lemma averageInDegree_def [Fintype V] (D : Digraph V) :
    D.averageInDegree = (∑ v : V, (D.inDegree v : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- The average out-degree of `D.reverse` equals the average in-degree of `D`. -/
@[simp] theorem averageOutDegree_reverse [Fintype V] (D : Digraph V) :
    D.reverse.averageOutDegree = D.averageInDegree := by
  simp only [averageOutDegree_def, averageInDegree_def, outDegree_reverse]

/-- The average in-degree of `D.reverse` equals the average out-degree of `D`. -/
@[simp] theorem averageInDegree_reverse [Fintype V] (D : Digraph V) :
    D.reverse.averageInDegree = D.averageOutDegree := by
  simp only [averageOutDegree_def, averageInDegree_def, inDegree_reverse]

/-- The empty digraph `⊥` has average in-degree `0`. -/
@[simp] theorem averageInDegree_bot [Fintype V] :
    (⊥ : Digraph V).averageInDegree = 0 := by
  rw [averageInDegree_def]
  simp_rw [inDegree_bot]
  simp

/-- Digraph isomorphisms preserve average in-degree. -/
theorem Iso.averageInDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.averageInDegree = E.averageInDegree := by
  simpa only [averageOutDegree_reverse] using
    Iso.averageOutDegree_eq (⟨φ.toEquiv, φ.map_rel_iff'⟩ : D.reverse.Iso E.reverse)

/-- By directed handshaking, the average out-degree and average in-degree of any finite
digraph are equal. -/
theorem averageOutDegree_eq_averageInDegree [Fintype V] (D : Digraph V) :
    D.averageOutDegree = D.averageInDegree := by
  rw [averageOutDegree_def, averageInDegree_def, ← Nat.cast_sum, ← Nat.cast_sum,
    D.sum_outDegree_eq_sum_inDegree]

/-- The empty digraph `⊥` has average out-degree `0`. -/
@[simp] theorem averageOutDegree_bot [Fintype V] :
    (⊥ : Digraph V).averageOutDegree = 0 := by
  rw [averageOutDegree_eq_averageInDegree, averageInDegree_bot]

/-- On a nonempty finite vertex type, the minimum in-degree is at most the average in-degree. -/
theorem minInDegree_le_averageInDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    (D.minInDegree : ℝ) ≤ D.averageInDegree := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageInDegree_def, le_div_iff₀ hn]
  calc
    (D.minInDegree : ℝ) * (Fintype.card V : ℝ)
        = ∑ _v : V, (D.minInDegree : ℝ) := by simp [mul_comm]
    _ ≤ ∑ v : V, (D.inDegree v : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (D.minInDegree_le v)

/-- On a nonempty finite vertex type, the average in-degree is at most the maximum in-degree. -/
theorem averageInDegree_le_maxInDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    D.averageInDegree ≤ (D.maxInDegree : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageInDegree_def, div_le_iff₀ hn]
  calc
    ∑ v : V, (D.inDegree v : ℝ)
        ≤ ∑ _v : V, (D.maxInDegree : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (D.inDegree_le_maxInDegree v)
    _ = (D.maxInDegree : ℝ) * (Fintype.card V : ℝ) := by simp [mul_comm]

/-- The median in-degree of a finite digraph `D`, defined from `D.sortedInDegreeSeq` as the
average of the two middle order statistics when `0 < Fintype.card V` and `0` when
`Fintype.card V = 0`. -/
noncomputable def medianInDegree [Fintype V] (D : Digraph V) : ℝ :=
  if h : 0 < Fintype.card V then
    ((D.sortedInDegreeSeq ⟨(Fintype.card V - 1) / 2, by omega⟩ : ℝ) +
      (D.sortedInDegreeSeq ⟨Fintype.card V / 2, by omega⟩ : ℝ)) / 2
  else 0

/-- Definitional unfolding of `Digraph.medianInDegree`. -/
lemma medianInDegree_def [Fintype V] (D : Digraph V) :
    D.medianInDegree =
      if h : 0 < Fintype.card V then
        ((D.sortedInDegreeSeq ⟨(Fintype.card V - 1) / 2, by omega⟩ : ℝ) +
          (D.sortedInDegreeSeq ⟨Fintype.card V / 2, by omega⟩ : ℝ)) / 2
      else 0 := rfl

/-- Positive-cardinality formula for `Digraph.medianInDegree`. -/
theorem medianInDegree_of_pos [Fintype V] (D : Digraph V) (hpos : 0 < Fintype.card V) :
    D.medianInDegree =
      ((D.sortedInDegreeSeq ⟨(Fintype.card V - 1) / 2, by omega⟩ : ℝ) +
        (D.sortedInDegreeSeq ⟨Fintype.card V / 2, by omega⟩ : ℝ)) / 2 := by
  rw [medianInDegree_def]
  split_ifs
  rfl

/-- On an empty vertex type, `Digraph.medianInDegree` is `0`. -/
@[simp] theorem medianInDegree_of_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) :
    D.medianInDegree = 0 := by
  rw [medianInDegree_def]
  split_ifs with h
  · exfalso; simp at h
  · rfl

/-- The empty digraph `⊥` has median in-degree `0`. -/
@[simp] theorem medianInDegree_bot [Fintype V] :
    (⊥ : Digraph V).medianInDegree = 0 := by
  rw [medianInDegree_def]
  split_ifs <;> simp

/-- When `Fintype.card V` is odd, `D.medianInDegree` equals the middle entry
`D.sortedInDegreeSeq ⟨Fintype.card V / 2, _⟩`. -/
theorem medianInDegree_of_odd [Fintype V] (D : Digraph V) (hodd : Odd (Fintype.card V)) :
    D.medianInDegree =
      (D.sortedInDegreeSeq
        ⟨Fintype.card V / 2, by obtain ⟨m, hm⟩ := id hodd; omega⟩ : ℝ) := by
  obtain ⟨m, hm⟩ := id hodd
  have hpos : 0 < Fintype.card V := by omega
  rw [medianInDegree_of_pos D hpos]
  have hidx : (⟨(Fintype.card V - 1) / 2, by omega⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V / 2, by obtain ⟨m, hm⟩ := id hodd; omega⟩ := by
    apply Fin.ext
    dsimp only
    omega
  rw [hidx]
  ring

/-- When `Fintype.card V` is even and positive, `D.medianInDegree` is the midpoint of entries
`Fintype.card V / 2 - 1` and `Fintype.card V / 2` in `D.sortedInDegreeSeq`. -/
theorem medianInDegree_of_even [Fintype V] [Nonempty V] (D : Digraph V)
    (heven : Even (Fintype.card V)) :
    D.medianInDegree =
      ((D.sortedInDegreeSeq ⟨Fintype.card V / 2 - 1, by
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega⟩ : ℝ) +
        (D.sortedInDegreeSeq ⟨Fintype.card V / 2, by
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega⟩ : ℝ)) /
        2 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [medianInDegree_of_pos D hpos]
  obtain ⟨m, hm⟩ := id heven
  have hidx : (⟨(Fintype.card V - 1) / 2, by omega⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V / 2 - 1, by
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        omega⟩ := by
    apply Fin.ext
    dsimp only
    omega
  rw [hidx]

private lemma minInDegree_le_sortedInDegreeSeq [Fintype V] (D : Digraph V)
    (i : Fin (Fintype.card V)) : D.minInDegree ≤ D.sortedInDegreeSeq i := by
  rw [sortedInDegreeSeq_def, sortedOutDegreeSeq_def]
  simp only [Function.comp_apply, outDegree_reverse]
  exact D.minInDegree_le _

private lemma sortedInDegreeSeq_le_maxInDegree [Fintype V] (D : Digraph V)
    (i : Fin (Fintype.card V)) : D.sortedInDegreeSeq i ≤ D.maxInDegree := by
  rw [sortedInDegreeSeq_def, sortedOutDegreeSeq_def]
  simp only [Function.comp_apply, outDegree_reverse]
  exact D.inDegree_le_maxInDegree _

/-- On a nonempty finite vertex type, `D.minInDegree ≤ D.medianInDegree`. -/
theorem minInDegree_le_medianInDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    (D.minInDegree : ℝ) ≤ D.medianInDegree := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [medianInDegree_of_pos D hpos]
  have h1 : (D.minInDegree : ℝ) ≤
      (D.sortedInDegreeSeq ⟨(Fintype.card V - 1) / 2, by omega⟩ : ℝ) :=
    Nat.cast_le.mpr (D.minInDegree_le_sortedInDegreeSeq _)
  have h2 : (D.minInDegree : ℝ) ≤
      (D.sortedInDegreeSeq ⟨Fintype.card V / 2, by omega⟩ : ℝ) :=
    Nat.cast_le.mpr (D.minInDegree_le_sortedInDegreeSeq _)
  linarith

/-- On a nonempty finite vertex type, `D.medianInDegree ≤ D.maxInDegree`. -/
theorem medianInDegree_le_maxInDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    D.medianInDegree ≤ (D.maxInDegree : ℝ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [medianInDegree_of_pos D hpos]
  have h1 : (D.sortedInDegreeSeq ⟨(Fintype.card V - 1) / 2, by omega⟩ : ℝ) ≤
      (D.maxInDegree : ℝ) :=
    Nat.cast_le.mpr (D.sortedInDegreeSeq_le_maxInDegree _)
  have h2 : (D.sortedInDegreeSeq ⟨Fintype.card V / 2, by omega⟩ : ℝ) ≤
      (D.maxInDegree : ℝ) :=
    Nat.cast_le.mpr (D.sortedInDegreeSeq_le_maxInDegree _)
  linarith

/-- Digraph isomorphisms preserve median in-degree. -/
theorem Iso.medianInDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.medianInDegree = E.medianInDegree := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  rw [medianInDegree_def, medianInDegree_def]
  split_ifs with hV hW hW
  · have h1 := φ.sortedInDegreeSeq_eq ⟨(Fintype.card V - 1) / 2, by omega⟩
    have h2 := φ.sortedInDegreeSeq_eq ⟨Fintype.card V / 2, by omega⟩
    have hc1 : (⟨(Fintype.card V - 1) / 2, by omega⟩ : Fin (Fintype.card V)).cast hcard =
        ⟨(Fintype.card W - 1) / 2, by omega⟩ := Fin.ext (by simp [hcard])
    have hc2 : (⟨Fintype.card V / 2, by omega⟩ : Fin (Fintype.card V)).cast hcard =
        ⟨Fintype.card W / 2, by omega⟩ := Fin.ext (by simp [hcard])
    rw [hc1] at h1
    rw [hc2] at h2
    rw [h1, h2]
  · exfalso; exact hW (hcard ▸ hV)
  · exfalso; exact hV (hcard.symm ▸ hW)
  · rfl

end DegreeStats

end Digraph

namespace SimpleGraph

/-- The vertex in-degree of `G.toDigraph` equals `G.degree v`. -/
@[simp] theorem inDegree_toDigraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.toDigraph.inDegree v = G.degree v := by
  rw [← Digraph.outDegree_reverse, reverse_toDigraph, outDegree_toDigraph]

/-- The minimum in-degree of `G.toDigraph` equals the minimum degree `G.minDegree`. -/
theorem minInDegree_toDigraph_eq_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.toDigraph.minInDegree = G.minDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Digraph.minInDegree_def, Set.range_eq_empty_iff.mpr hV, Nat.sInf_empty,
      G.minDegree_of_subsingleton]
  · refine le_antisymm
      (G.le_minDegree_of_forall_le_degree _ fun v ↦
        inDegree_toDigraph G v ▸ G.toDigraph.minInDegree_le v)
      (Digraph.le_minInDegree_iff.mpr fun v ↦
        (inDegree_toDigraph G v).symm ▸ G.minDegree_le_degree v)

end SimpleGraph

namespace Digraph

/-! ### 2. Probabilistic Upper Bound on Directed $k$-Domination -/

section ProbabilisticBound

variable {V : Type*}

/-- Expected-size upper-bound function
`n * (p + choose δ (k - 1) * (1 - p) ^ (δ - k + 2))` arising from random vertex selection at
probability `p` followed by greedy completion on uncovered vertices. -/
def probDomUpperBound (n δ k : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * (p + (δ.choose (k - 1) : ℝ) * (1 - p) ^ (δ - k + 2))

/-- Definitional unfolding of `Digraph.probDomUpperBound`. -/
lemma probDomUpperBound_def (n δ k : ℕ) (p : ℝ) :
    probDomUpperBound n δ k p =
      (n : ℝ) * (p + (δ.choose (k - 1) : ℝ) * (1 - p) ^ (δ - k + 2)) := rfl

/-- On `n = 0` vertices, `probDomUpperBound 0 δ k p = 0`. -/
@[simp] theorem probDomUpperBound_zero (δ k : ℕ) (p : ℝ) :
    probDomUpperBound 0 δ k p = 0 := by
  simp [probDomUpperBound_def]

/-- Optimal sampling probability minimizing `probDomUpperBound n δ k p` over `p ∈ [0, 1]` when
`1 ≤ k ≤ δ`. -/
noncomputable def probDomOptimalProb (δ k : ℕ) : ℝ :=
  1 - 1 / (((δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ))) ^
    (1 / ((δ - k + 1 : ℕ) : ℝ)))

/-- Definitional unfolding of `Digraph.probDomOptimalProb`. -/
lemma probDomOptimalProb_def (δ k : ℕ) :
    probDomOptimalProb δ k =
      1 - 1 / (((δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ))) ^
        (1 / ((δ - k + 1 : ℕ) : ℝ))) := rfl

private lemma one_lt_rpow_optimal_denom {δ k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ δ) :
    1 < ((δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ))) ^
      (1 / ((δ - k + 1 : ℕ) : ℝ)) := by
  have hc : (1 : ℝ) ≤ (δ.choose (k - 1) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
  have hm : (1 : ℝ) ≤ ((δ - k + 1 : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (by omega)
  have hbase : 1 < (δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ)) := by
    nlinarith
  have hexp : 0 < 1 / ((δ - k + 1 : ℕ) : ℝ) := by positivity
  exact Real.one_lt_rpow hbase hexp

/-- Whenever `1 ≤ k ≤ δ`, the optimal sampling probability `probDomOptimalProb δ k` lies strictly
between `0` and `1`. -/
theorem probDomOptimalProb_mem_Ioo {δ k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ δ) :
    probDomOptimalProb δ k ∈ Set.Ioo 0 1 := by
  have hR : 1 < ((δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ))) ^
      (1 / ((δ - k + 1 : ℕ) : ℝ)) :=
    one_lt_rpow_optimal_denom hk1 hkδ
  have hdiv_pos : 0 < 1 / (((δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ))) ^
      (1 / ((δ - k + 1 : ℕ) : ℝ))) := by positivity
  have hdiv_lt : 1 / (((δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ))) ^
      (1 / ((δ - k + 1 : ℕ) : ℝ))) < 1 :=
    (div_lt_one (by positivity)).mpr hR
  rw [Set.mem_Ioo, probDomOptimalProb_def]
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_probDomOptimalProb_pow {δ k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ δ) :
    (1 - probDomOptimalProb δ k) ^ (δ - k + 1) =
      1 / ((δ.choose (k - 1) : ℝ) * (1 + ((δ - k + 1 : ℕ) : ℝ))) := by
  set m : ℕ := δ - k + 1
  set B : ℝ := (δ.choose (k - 1) : ℝ) * (1 + (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := by
    have hc : (0 : ℝ) < (δ.choose (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hsub : 1 - probDomOptimalProb δ k = 1 / (B ^ (1 / (m : ℝ))) := by
    rw [probDomOptimalProb_def]
    ring
  rw [hsub, one_div_pow, ← Real.rpow_natCast (B ^ (1 / (m : ℝ))) m,
    ← Real.rpow_mul hB_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]

/-- Exact closed-form evaluation of `probDomUpperBound n δ k` at `probDomOptimalProb δ k` when
`1 ≤ k ≤ δ`. -/
theorem probDomUpperBound_at_optimalProb (n : ℕ) {δ k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ δ) :
    probDomUpperBound n δ k (probDomOptimalProb δ k) =
      (1 - ((δ - k + 1 : ℕ) : ℝ) /
        (((δ.choose (k - 1) : ℝ) ^ (1 / ((δ - k + 1 : ℕ) : ℝ))) *
          ((1 + ((δ - k + 1 : ℕ) : ℝ)) ^ (1 + 1 / ((δ - k + 1 : ℕ) : ℝ))))) *
        (n : ℝ) := by
  set m : ℕ := δ - k + 1
  set c : ℝ := (δ.choose (k - 1) : ℝ)
  set q : ℝ := 1 - probDomOptimalProb δ k
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m_pos : 0 < 1 + (m : ℝ) := by positivity
  have hmul_rpow : (c * (1 + (m : ℝ))) ^ (1 / (m : ℝ)) =
      c ^ (1 / (m : ℝ)) * (1 + (m : ℝ)) ^ (1 / (m : ℝ)) :=
    Real.mul_rpow hc_pos.le h1m_pos.le
  have hrpow_succ : (1 + (m : ℝ)) ^ (1 + 1 / (m : ℝ)) =
      (1 + (m : ℝ)) * (1 + (m : ℝ)) ^ (1 / (m : ℝ)) := by
    rw [Real.rpow_add h1m_pos, Real.rpow_one]
  have hq_eq : q = 1 / (c ^ (1 / (m : ℝ)) * (1 + (m : ℝ)) ^ (1 / (m : ℝ))) := by
    dsimp [q]
    rw [probDomOptimalProb_def, hmul_rpow]
    ring
  have hexp_eq : δ - k + 2 = m + 1 := by omega
  have hpow_m : q ^ m = 1 / (c * (1 + (m : ℝ))) :=
    one_sub_probDomOptimalProb_pow hk1 hkδ
  have hsecond : c * q ^ (m + 1) =
      1 / (c ^ (1 / (m : ℝ)) * (1 + (m : ℝ)) ^ (1 + 1 / (m : ℝ))) := by
    rw [pow_succ, ← mul_assoc, hpow_m, hq_eq, hrpow_succ]
    field_simp
  have hfirst : probDomOptimalProb δ k =
      1 - (1 + (m : ℝ)) / (c ^ (1 / (m : ℝ)) * (1 + (m : ℝ)) ^ (1 + 1 / (m : ℝ))) := by
    have hpq : probDomOptimalProb δ k = 1 - q := by ring
    rw [hpq, hq_eq, hrpow_succ]
    field_simp
  rw [probDomUpperBound_def, hexp_eq]
  change (n : ℝ) * (probDomOptimalProb δ k + c * q ^ (m + 1)) =
    (1 - (m : ℝ) / (c ^ (1 / (m : ℝ)) * (1 + (m : ℝ)) ^ (1 + 1 / (m : ℝ)))) * (n : ℝ)
  rw [hfirst, hsecond]
  ring

/-- Global optimality of `probDomOptimalProb δ k` on `{p : ℝ | p ≤ 1}` for `1 ≤ k ≤ δ`, proved
algebraically via `geom_sum₂_mul`. -/
theorem probDomUpperBound_optimal_le (n : ℕ) {δ k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ δ)
    {p : ℝ} (hp : p ≤ 1) :
    probDomUpperBound n δ k (probDomOptimalProb δ k) ≤ probDomUpperBound n δ k p := by
  rw [probDomUpperBound_def, probDomUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  set m : ℕ := δ - k + 1
  set c : ℝ := (δ.choose (k - 1) : ℝ)
  set pStar : ℝ := probDomOptimalProb δ k
  set q : ℝ := 1 - p
  set qStar : ℝ := 1 - pStar
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp
  have hqStar_pos : 0 < qStar := sub_pos.mpr (probDomOptimalProb_mem_Ioo hk1 hkδ).2
  have hexp_eq : δ - k + 2 = m + 1 := by omega
  rw [hexp_eq]
  change pStar + c * qStar ^ (m + 1) ≤ p + c * q ^ (m + 1)
  have hgeom : (∑ i ∈ Finset.range (m + 1), q ^ i * qStar ^ (m + 1 - 1 - i)) * (q - qStar) =
      q ^ (m + 1) - qStar ^ (m + 1) :=
    geom_sum₂_mul q qStar (m + 1)
  set S : ℝ := ∑ i ∈ Finset.range (m + 1), q ^ i * qStar ^ (m + 1 - 1 - i)
  have hdiff : (p + c * q ^ (m + 1)) - (pStar + c * qStar ^ (m + 1)) =
      (q - qStar) * (c * S - 1) := by
    have hp_eq : p = 1 - q := by ring
    have hpStar_eq : pStar = 1 - qStar := by ring
    have hpow_diff : q ^ (m + 1) - qStar ^ (m + 1) = S * (q - qStar) := hgeom.symm
    calc
      (p + c * q ^ (m + 1)) - (pStar + c * qStar ^ (m + 1))
          = c * (q ^ (m + 1) - qStar ^ (m + 1)) - (q - qStar) := by
            rw [hp_eq, hpStar_eq]; ring
      _ = c * (S * (q - qStar)) - (q - qStar) := by rw [hpow_diff]
      _ = (q - qStar) * (c * S - 1) := by ring
  have hcrit : c * ((m + 1 : ℕ) : ℝ) * qStar ^ m = 1 := by
    have hpow := one_sub_probDomOptimalProb_pow hk1 hkδ
    change c * ((m + 1 : ℕ) : ℝ) * qStar ^ m = 1
    rw [hpow]
    have h1m : ((m + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
    have h1m_pos : 0 < 1 + (m : ℝ) := by positivity
    have hc_ne : (δ.choose (k - 1) : ℝ) ≠ 0 := hc_pos.ne'
    rw [h1m]
    dsimp [c, m]
    field_simp [hc_ne]
  have hprod_nonneg : 0 ≤ (q - qStar) * (c * S - 1) := by
    rcases le_total qStar q with hle | hge
    · have hS_ge : ((m + 1 : ℕ) : ℝ) * qStar ^ m ≤ S := by
        calc
          ((m + 1 : ℕ) : ℝ) * qStar ^ m
              = ∑ _i ∈ Finset.range (m + 1), qStar ^ m := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ S := Finset.sum_le_sum fun i hi ↦ by
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hexp_i : m + 1 - 1 - i = m - i := by omega
            rw [hexp_i]
            calc
              qStar ^ m = qStar ^ i * qStar ^ (m - i) := by
                rw [← pow_add, Nat.add_sub_cancel' him]
              _ ≤ q ^ i * qStar ^ (m - i) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hqStar_pos.le hle i)
                  (pow_nonneg hqStar_pos.le _)
      have hcS : 1 ≤ c * S := by
        calc
          1 = c * ((m + 1 : ℕ) : ℝ) * qStar ^ m := hcrit.symm
          _ = c * (((m + 1 : ℕ) : ℝ) * qStar ^ m) := by ring
          _ ≤ c * S := mul_le_mul_of_nonneg_left hS_ge hc_pos.le
      exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hcS)
    · have hS_le : S ≤ ((m + 1 : ℕ) : ℝ) * qStar ^ m := by
        calc
          S ≤ ∑ _i ∈ Finset.range (m + 1), qStar ^ m := Finset.sum_le_sum fun i hi ↦ by
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hexp_i : m + 1 - 1 - i = m - i := by omega
            rw [hexp_i]
            calc
              q ^ i * qStar ^ (m - i) ≤ qStar ^ i * qStar ^ (m - i) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hge i)
                  (pow_nonneg hqStar_pos.le _)
              _ = qStar ^ m := by rw [← pow_add, Nat.add_sub_cancel' him]
          _ = ((m + 1 : ℕ) : ℝ) * qStar ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcS : c * S ≤ 1 := by
        calc
          c * S ≤ c * (((m + 1 : ℕ) : ℝ) * qStar ^ m) :=
            mul_le_mul_of_nonneg_left hS_le hc_pos.le
          _ = c * ((m + 1 : ℕ) : ℝ) * qStar ^ m := by ring
          _ = 1 := hcrit
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge) (sub_nonpos.mpr hcS)
  linarith

private lemma kDominationNumber_le_card_add_uncovered [Fintype V] (D : Digraph V) (k : ℕ)
    (X : Set V) [DecidablePred (· ∈ X)] [DecidablePred (· ∈ D.kCoveredSet k X)] :
    (D.kDominationNumber k : ℝ) ≤
      (∑ v : V, if v ∈ X then (1 : ℝ) else 0) +
        (∑ v : V, if v ∉ D.kCoveredSet k X then (1 : ℝ) else 0) := by
  classical
  let Xf : Finset V := X.toFinset
  let Y : Finset V := Xf ∪ (Finset.univ \ D.kCoveredFinset k Xf)
  have hY : D.IsKDominatingFinset k Y := by
    rw [isKDominatingFinset_iff]
    intro v
    by_cases hv : v ∈ D.kCoveredFinset k Xf
    · rcases (mem_kCoveredFinset_iff (D := D)).mp hv with hvX | hcard
      · exact .inl (Finset.mem_union_left _ hvX)
      · exact .inr (hcard.trans (Finset.card_le_card
          (Finset.inter_subset_inter_left Finset.subset_union_left)))
    · exact .inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
  have hle : D.kDominationNumber k ≤ Y.card := D.kDominationNumber_le_of_isKDominatingFinset hY
  have hcardY : Y.card ≤ Xf.card + (Finset.univ \ D.kCoveredFinset k Xf).card :=
    Finset.card_union_le _ _
  have hXf_sum : (Xf.card : ℝ) = ∑ v : V, if v ∈ X then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext v
    simp [Xf]
  have huncov_sum : ((Finset.univ \ D.kCoveredFinset k Xf).card : ℝ) =
      ∑ v : V, if v ∉ D.kCoveredSet k X then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.mem_coe, coe_kCoveredFinset, Set.coe_toFinset]
  have hreal : (D.kDominationNumber k : ℝ) ≤
      (Xf.card : ℝ) + ((Finset.univ \ D.kCoveredFinset k Xf).card : ℝ) := by
    exact_mod_cast hle.trans hcardY
  linarith

private lemma sum_ite_measureReal_eq [Fintype V]
    (μ : MeasureTheory.Measure (Set V)) [MeasureTheory.IsProbabilityMeasure μ]
    (P : Set V → Prop) [DecidablePred P] :
    (∑ X ∈ (Set.univ : Set (Set V)).toFinset, if P X then μ.real {X} else 0) =
      μ.real {X : Set V | P X} := by
  classical
  let Ω : Finset (Set V) := (Set.univ : Set (Set V)).toFinset
  rw [← Finset.sum_filter]
  have hmeas : ∀ X ∈ Ω.filter P, MeasurableSet ({X} : Set (Set V)) := fun X _ ↦ by simp
  have hdisj : ((Ω.filter P : Finset (Set V)) : Set (Set V)).PairwiseDisjoint
      (fun X ↦ ({X} : Set (Set V))) := fun X _ Y _ hXY ↦
    Set.disjoint_singleton.mpr hXY
  rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  congr 1
  ext X
  simp [Ω]

private lemma setBernoulli_real_not_mem_kCoveredSet_le [Fintype V] (D : Digraph V)
    (hD : D.IsLoopless) {k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ D.minInDegree)
    (pI : unitInterval) (v : V) :
    (ProbabilityTheory.setBernoulli (Set.univ : Set V) pI).real
        {X : Set V | v ∉ D.kCoveredSet k X} ≤
      (D.minInDegree.choose (k - 1) : ℝ) * (1 - (pI : ℝ)) ^ (D.minInDegree - k + 2) := by
  classical
  set δ : ℕ := D.minInDegree
  set μ : MeasureTheory.Measure (Set V) :=
    ProbabilityTheory.setBernoulli (Set.univ : Set V) pI
  have hδ_le : δ ≤ (D.inNbrFinset v).card := by
    rw [D.card_inNbrFinset_eq]
    exact D.minInDegree_le v
  obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq hδ_le
  have hvS : v ∉ S := fun hv ↦ hD.not_adj_self v (mem_inNbrFinset_iff.mp (hSN hv))
  set m : ℕ := δ - k + 1
  let ℱ : Finset (Finset V) := S.powersetCard m
  have hsub : {X : Set V | v ∉ D.kCoveredSet k X} ⊆
      ⋃ T ∈ ℱ, {X : Set V | Disjoint ((insert v T : Finset V) : Set V) X} := by
    intro X hX
    rw [Set.mem_ofPred_eq, mem_kCoveredSet_iff, not_or] at hX
    rcases hX with ⟨hvX, hcard_not⟩
    let Xf : Finset V := X.toFinset
    have hXf_coe : (Xf : Set V) = X := Set.coe_toFinset X
    have hvXf : v ∉ Xf := fun hv ↦ hvX (hXf_coe ▸ hv)
    have hcard_lt : (D.inNbrFinset v ∩ Xf).card < k := by
      by_contra hge
      push Not at hge
      apply hcard_not
      rw [← coe_inNbrFinset, ← hXf_coe, ← Finset.coe_inter,
        Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact hge
    have hSX_le : (S ∩ Xf).card ≤ k - 1 := by
      have hle := Finset.card_le_card (Finset.inter_subset_inter_right (u := Xf) hSN)
      omega
    have hsdiff_ge : m ≤ (S \ Xf).card := by
      have hsplit := Finset.card_sdiff_add_card_inter S Xf
      rw [hScard] at hsplit
      omega
    obtain ⟨T, hTsdiff, hTcard⟩ := Finset.exists_subset_card_eq hsdiff_ge
    have hTS : T ⊆ S := hTsdiff.trans Finset.sdiff_subset
    have hTℱ : T ∈ ℱ := Finset.mem_powersetCard.mpr ⟨hTS, hTcard⟩
    have hdisj_f : Disjoint (insert v T) Xf :=
      Finset.disjoint_insert_left.mpr
        ⟨hvXf, Finset.disjoint_of_subset_left hTsdiff disjoint_sdiff_self_left⟩
    refine Set.mem_iUnion₂.mpr ⟨T, hTℱ, ?_⟩
    rw [Set.mem_ofPred_eq, ← hXf_coe, Finset.disjoint_coe]
    exact hdisj_f
  have hmono : μ.real {X : Set V | v ∉ D.kCoveredSet k X} ≤
      μ.real (⋃ T ∈ ℱ, {X : Set V | Disjoint ((insert v T : Finset V) : Set V) X}) :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_mono hsub)
  have hunion : μ.real (⋃ T ∈ ℱ, {X : Set V | Disjoint ((insert v T : Finset V) : Set V) X}) ≤
      ∑ T ∈ ℱ, μ.real {X : Set V | Disjoint ((insert v T : Finset V) : Set V) X} :=
    MeasureTheory.measureReal_biUnion_finset_le ℱ _
  have hterm : ∀ T ∈ ℱ,
      μ.real {X : Set V | Disjoint ((insert v T : Finset V) : Set V) X} =
        (1 - (pI : ℝ)) ^ (δ - k + 2) := fun T hT ↦ by
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hvT : v ∉ T := fun hv ↦ hvS (hTS hv)
    have hcard_ins : (insert v T).card = δ - k + 2 := by
      rw [Finset.card_insert_of_notMem hvT, hTcard]
    rw [ProbabilityTheory.setBernoulli_real_disjoint_finset pI (Set.subset_univ _), hcard_ins]
  have hℱ_card : (ℱ.card : ℝ) = (δ.choose (k - 1) : ℝ) := by
    rw [Finset.card_powersetCard, hScard]
    have hsymm : δ.choose m = δ.choose (k - 1) := by
      have hm_sub : δ - (k - 1) = m := by omega
      rw [← hm_sub, Nat.choose_symm (by omega)]
    exact_mod_cast hsymm
  calc
    μ.real {X : Set V | v ∉ D.kCoveredSet k X}
        ≤ ∑ T ∈ ℱ, μ.real {X : Set V | Disjoint ((insert v T : Finset V) : Set V) X} :=
          hmono.trans hunion
    _ = ∑ _T ∈ ℱ, (1 - (pI : ℝ)) ^ (δ - k + 2) := Finset.sum_congr rfl hterm
    _ = (δ.choose (k - 1) : ℝ) * (1 - (pI : ℝ)) ^ (δ - k + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hℱ_card]

/-- **Probabilistic upper bound on directed $k$-domination (parametric form)**: if `D` is a
loopless finite digraph and `1 ≤ k ≤ D.minInDegree`, then for every `p ∈ [0, 1]`,
`D.kDominationNumber k ≤ probDomUpperBound (Fintype.card V) D.minInDegree k p`. -/
theorem kDominationNumber_le_probDomUpperBound [Fintype V] (D : Digraph V)
    (hD : D.IsLoopless) {k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ D.minInDegree)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (D.kDominationNumber k : ℝ) ≤ probDomUpperBound (Fintype.card V) D.minInDegree k p := by
  classical
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  let μ : MeasureTheory.Measure (Set V) :=
    ProbabilityTheory.setBernoulli (Set.univ : Set V) pI
  let Ω : Finset (Set V) := (Set.univ : Set (Set V)).toFinset
  have hpI_coe : (pI : ℝ) = p := rfl
  have hsum_one : ∑ X ∈ Ω, μ.real {X} = 1 := by
    have h := sum_ite_measureReal_eq μ (fun _ : Set V ↦ True)
    simpa [Ω, MeasureTheory.measureReal_def] using h
  have hX_bound : ∀ X : Set V,
      (D.kDominationNumber k : ℝ) * μ.real {X} ≤
        ((∑ v : V, if v ∈ X then (1 : ℝ) else 0) +
          (∑ v : V, if v ∉ D.kCoveredSet k X then (1 : ℝ) else 0)) * μ.real {X} := fun X ↦
    mul_le_mul_of_nonneg_right (D.kDominationNumber_le_card_add_uncovered k X)
      MeasureTheory.measureReal_nonneg
  have hsum_le : (D.kDominationNumber k : ℝ) ≤
      (∑ v : V, μ.real {X : Set V | v ∈ X}) +
        (∑ v : V, μ.real {X : Set V | v ∉ D.kCoveredSet k X}) := by
    calc
      (D.kDominationNumber k : ℝ)
          = (D.kDominationNumber k : ℝ) * (∑ X ∈ Ω, μ.real {X}) := by rw [hsum_one, mul_one]
      _ = ∑ X ∈ Ω, (D.kDominationNumber k : ℝ) * μ.real {X} := by rw [Finset.mul_sum]
      _ ≤ ∑ X ∈ Ω, ((∑ v : V, if v ∈ X then (1 : ℝ) else 0) +
            (∑ v : V, if v ∉ D.kCoveredSet k X then (1 : ℝ) else 0)) * μ.real {X} :=
          Finset.sum_le_sum fun X _ ↦ hX_bound X
      _ = (∑ X ∈ Ω, ∑ v : V, if v ∈ X then μ.real {X} else 0) +
            (∑ X ∈ Ω, ∑ v : V, if v ∉ D.kCoveredSet k X then μ.real {X} else 0) := by
          simp_rw [add_mul, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
      _ = (∑ v : V, ∑ X ∈ Ω, if v ∈ X then μ.real {X} else 0) +
            (∑ v : V, ∑ X ∈ Ω, if v ∉ D.kCoveredSet k X then μ.real {X} else 0) := by
          rw [Finset.sum_comm (s := Ω), Finset.sum_comm (s := Ω)]
      _ = (∑ v : V, μ.real {X : Set V | v ∈ X}) +
            (∑ v : V, μ.real {X : Set V | v ∉ D.kCoveredSet k X}) := by
          rw [Finset.sum_congr rfl fun v _ ↦ sum_ite_measureReal_eq μ (fun X ↦ v ∈ X),
            Finset.sum_congr rfl fun v _ ↦
              sum_ite_measureReal_eq μ (fun X ↦ v ∉ D.kCoveredSet k X)]
  have hmem_prob : ∀ v : V, μ.real {X : Set V | v ∈ X} = p := fun v ↦ by
    have hset : {X : Set V | v ∈ X} = {X : Set V | (({v} : Finset V) : Set V) ⊆ X} := by
      ext X
      change v ∈ X ↔ (({v} : Finset V) : Set V) ⊆ X
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
    rw [hset, ProbabilityTheory.setBernoulli_real_subset_finset pI (Set.subset_univ _),
      Finset.card_singleton, pow_one, hpI_coe]
  have huncov_prob : ∀ v : V,
      μ.real {X : Set V | v ∉ D.kCoveredSet k X} ≤
        (D.minInDegree.choose (k - 1) : ℝ) * (1 - p) ^ (D.minInDegree - k + 2) := fun v ↦ by
    simpa only [hpI_coe] using
      setBernoulli_real_not_mem_kCoveredSet_le D hD hk1 hkδ pI v
  calc
    (D.kDominationNumber k : ℝ)
        ≤ (∑ v : V, μ.real {X : Set V | v ∈ X}) +
            (∑ v : V, μ.real {X : Set V | v ∉ D.kCoveredSet k X}) := hsum_le
    _ ≤ (∑ _v : V, p) +
          (∑ _v : V, (D.minInDegree.choose (k - 1) : ℝ) * (1 - p) ^ (D.minInDegree - k + 2)) :=
        add_le_add (Finset.sum_le_sum fun v _ ↦ (hmem_prob v).le)
          (Finset.sum_le_sum fun v _ ↦ huncov_prob v)
    _ = probDomUpperBound (Fintype.card V) D.minInDegree k p := by
        rw [probDomUpperBound_def, Finset.sum_const, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- **Probabilistic upper bound on directed $k$-domination (optimized form)**: for any loopless
finite digraph `D` and `1 ≤ k ≤ D.minInDegree` (writing `δ = D.minInDegree`),
`D.kDominationNumber k ≤ probDomUpperBound (Fintype.card V) δ k (probDomOptimalProb δ k)`. -/
theorem kDominationNumber_le_probBound [Fintype V] (D : Digraph V) (hD : D.IsLoopless)
    {k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ D.minInDegree) :
    (D.kDominationNumber k : ℝ) ≤
      (1 - ((D.minInDegree - k + 1 : ℕ) : ℝ) /
        (((D.minInDegree.choose (k - 1) : ℝ) ^
            (1 / ((D.minInDegree - k + 1 : ℕ) : ℝ))) *
          ((1 + ((D.minInDegree - k + 1 : ℕ) : ℝ)) ^
            (1 + 1 / ((D.minInDegree - k + 1 : ℕ) : ℝ))))) *
        (Fintype.card V : ℝ) := by
  have hmem := probDomOptimalProb_mem_Ioo hk1 hkδ
  have hbound := D.kDominationNumber_le_probDomUpperBound hD hk1 hkδ hmem.1.le hmem.2.le
  rwa [probDomUpperBound_at_optimalProb (Fintype.card V) hk1 hkδ] at hbound

end ProbabilisticBound

end Digraph

/-! ### 3. Simple-Graph Specialization -/

namespace SimpleGraph

/-- **Probabilistic upper bound on undirected $k$-domination**: for any finite simple graph `G`
and `1 ≤ k ≤ G.minDegree` (writing `δ = G.minDegree`),
`G.kDominationNumber k ≤ probDomUpperBound (Fintype.card V) δ k (probDomOptimalProb δ k)`. -/
theorem kDominationNumber_le_probBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hkδ : k ≤ G.minDegree) :
    (G.kDominationNumber k : ℝ) ≤
      (1 - ((G.minDegree - k + 1 : ℕ) : ℝ) /
        (((G.minDegree.choose (k - 1) : ℝ) ^
            (1 / ((G.minDegree - k + 1 : ℕ) : ℝ))) *
          ((1 + ((G.minDegree - k + 1 : ℕ) : ℝ)) ^
            (1 + 1 / ((G.minDegree - k + 1 : ℕ) : ℝ))))) *
        (Fintype.card V : ℝ) := by
  rw [kDominationNumber_def, ← G.minInDegree_toDigraph_eq_minDegree]
  exact G.toDigraph.kDominationNumber_le_probBound G.isLoopless_toDigraph hk1
    (G.minInDegree_toDigraph_eq_minDegree ▸ hkδ)

end SimpleGraph

/-! ### 4. Concrete Witnesses and Looplessness Sharpness -/

namespace Digraph

section Witnesses

private lemma probBound_eval_one_one :
    (1 - ((1 - 1 + 1 : ℕ) : ℝ) /
      (((Nat.choose 1 (1 - 1) : ℝ) ^ (1 / ((1 - 1 + 1 : ℕ) : ℝ))) *
        ((1 + ((1 - 1 + 1 : ℕ) : ℝ)) ^ (1 + 1 / ((1 - 1 + 1 : ℕ) : ℝ))))) = 3 / 4 := by
  norm_num

private lemma probBound_eval_three_two :
    (1 - ((3 - 2 + 1 : ℕ) : ℝ) /
      (((Nat.choose 3 (2 - 1) : ℝ) ^ (1 / ((3 - 2 + 1 : ℕ) : ℝ))) *
        ((1 + ((3 - 2 + 1 : ℕ) : ℝ)) ^ (1 + 1 / ((3 - 2 + 1 : ℕ) : ℝ))))) = 7 / 9 := by
  have hpow : (3 : ℝ) ^ (1 / (2 : ℝ)) * (3 : ℝ) ^ (1 + 1 / (2 : ℝ)) = 9 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have h1 : ((3 - 2 + 1 : ℕ) : ℝ) = 2 := by norm_num
  have h2 : (Nat.choose 3 (2 - 1) : ℝ) = 3 := by norm_num
  rw [h1, h2]
  have h3 : (1 + (2 : ℝ)) = 3 := by norm_num
  rw [h3, hpow]
  norm_num

/-- Concrete witness on the directed $3$-cycle `cycleFinThree`: it is loopless with
`minInDegree = 1`, `γ₁(C₃) = 2`, and the probabilistic bound at `k = 1` evaluates to `9 / 4`. -/
theorem cycleFinThree_probBound_witness :
    cycleFinThree.IsLoopless ∧
      cycleFinThree.minInDegree = 1 ∧
      cycleFinThree.kDominationNumber 1 = 2 ∧
      (cycleFinThree.kDominationNumber 1 : ℝ) ≤
        (1 - ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ) /
          (((cycleFinThree.minInDegree.choose (1 - 1) : ℝ) ^
            (1 / ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ))) *
            ((1 + ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ)) ^
              (1 + 1 / ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ))))) *
          (Fintype.card (Fin 3) : ℝ) ∧
      (1 - ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ) /
        (((cycleFinThree.minInDegree.choose (1 - 1) : ℝ) ^
          (1 / ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ))) *
          ((1 + ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ)) ^
            (1 + 1 / ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ))))) *
        (Fintype.card (Fin 3) : ℝ) = 9 / 4 := by
  have hloop : cycleFinThree.IsLoopless := fun v hv ↦ by
    fin_cases v <;> simp at hv
  have hin_set : ∀ v : Fin 3, cycleFinThree.inNbrFinset v = {v - 1} := fun v ↦ by
    ext u
    rw [mem_inNbrFinset_iff, cycleFinThree_adj, Finset.mem_singleton]
    fin_cases v <;> fin_cases u <;> decide
  have hin : ∀ v : Fin 3, cycleFinThree.inDegree v = 1 := fun v ↦ by
    rw [← cycleFinThree.card_inNbrFinset_eq, hin_set v, Finset.card_singleton]
  have hmin : cycleFinThree.minInDegree = 1 :=
    le_antisymm (hin 0 ▸ cycleFinThree.minInDegree_le 0)
      (le_minInDegree_iff.mpr fun v ↦ (hin v).ge)
  have hdom : cycleFinThree.kDominationNumber 1 = 2 := kDominationNumber_cycleFinThree_one
  have hrhs : (1 - ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ) /
      (((cycleFinThree.minInDegree.choose (1 - 1) : ℝ) ^
        (1 / ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ))) *
        ((1 + ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ)) ^
          (1 + 1 / ((cycleFinThree.minInDegree - 1 + 1 : ℕ) : ℝ))))) *
      (Fintype.card (Fin 3) : ℝ) = 9 / 4 := by
    rw [hmin, Fintype.card_fin, probBound_eval_one_one]
    norm_num
  refine ⟨hloop, hmin, hdom, ?_, hrhs⟩
  rw [hdom, hrhs]
  norm_num

/-- Concrete $2$-domination witness on the loopless complete digraph
`(⊤ : Digraph (Fin 4)).loopless`: it is loopless with `minInDegree = 3`, `γ₂(K₄↔) = 2`, and the
probabilistic bound at `k = 2` evaluates to `28 / 9`. -/
theorem completeLooplessFinFour_probBound_witness :
    let D : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
    D.IsLoopless ∧
      D.minInDegree = 3 ∧
      D.kDominationNumber 2 = 2 ∧
      (D.kDominationNumber 2 : ℝ) ≤
        (1 - ((D.minInDegree - 2 + 1 : ℕ) : ℝ) /
          (((D.minInDegree.choose (2 - 1) : ℝ) ^
            (1 / ((D.minInDegree - 2 + 1 : ℕ) : ℝ))) *
            ((1 + ((D.minInDegree - 2 + 1 : ℕ) : ℝ)) ^
              (1 + 1 / ((D.minInDegree - 2 + 1 : ℕ) : ℝ))))) *
          (Fintype.card (Fin 4) : ℝ) ∧
      (1 - ((D.minInDegree - 2 + 1 : ℕ) : ℝ) /
        (((D.minInDegree.choose (2 - 1) : ℝ) ^
          (1 / ((D.minInDegree - 2 + 1 : ℕ) : ℝ))) *
          ((1 + ((D.minInDegree - 2 + 1 : ℕ) : ℝ)) ^
            (1 + 1 / ((D.minInDegree - 2 + 1 : ℕ) : ℝ))))) *
        (Fintype.card (Fin 4) : ℝ) = 28 / 9 := by
  classical
  intro D
  have hloop : D.IsLoopless := isLoopless_loopless ⊤
  have hin_set : ∀ v : Fin 4, D.inNbrFinset v = Finset.univ.erase v := fun v ↦ by
    ext u
    simp only [mem_inNbrFinset_iff, loopless_adj, top_adj, true_and,
      Finset.mem_erase, Finset.mem_univ, and_true, D]
  have hin : ∀ v : Fin 4, D.inDegree v = 3 := fun v ↦ by
    rw [← D.card_inNbrFinset_eq, hin_set v,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hmin : D.minInDegree = 3 :=
    le_antisymm (hin 0 ▸ D.minInDegree_le 0) (le_minInDegree_iff.mpr fun v ↦ (hin v).ge)
  have hdom_le : D.kDominationNumber 2 ≤ 2 := by
    have hX : D.IsKDominatingFinset 2 ({0, 1} : Finset (Fin 4)) := by
      rw [isKDominatingFinset_iff]
      intro v
      rw [hin_set v]
      fin_cases v
      · exact .inl (by simp)
      · exact .inl (by simp)
      · exact .inr (by decide)
      · exact .inr (by decide)
    exact (D.kDominationNumber_le_of_isKDominatingFinset hX).trans_eq (by decide)
  have hdom_ge : 2 ≤ D.kDominationNumber 2 := by
    obtain ⟨X, hX, hcard⟩ := D.exists_isKDominatingFinset_card_eq_kDominationNumber 2
    rw [← hcard]
    by_contra hlt
    have hle : X.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · obtain rfl := Finset.card_eq_zero.mp h0
      have hv0 := (isKDominatingFinset_iff.mp hX) 0
      simp at hv0
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hv := (isKDominatingFinset_iff.mp hX) (a + 1)
      have hnot : a + 1 ∉ ({a} : Finset (Fin 4)) := by
        fin_cases a <;> decide
      have hcard_le : (D.inNbrFinset (a + 1) ∩ {a}).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton a)
      rcases hv with hmem | h2
      · exact hnot hmem
      · omega
  have hdom : D.kDominationNumber 2 = 2 := le_antisymm hdom_le hdom_ge
  have hrhs : (1 - ((D.minInDegree - 2 + 1 : ℕ) : ℝ) /
      (((D.minInDegree.choose (2 - 1) : ℝ) ^
        (1 / ((D.minInDegree - 2 + 1 : ℕ) : ℝ))) *
        ((1 + ((D.minInDegree - 2 + 1 : ℕ) : ℝ)) ^
          (1 + 1 / ((D.minInDegree - 2 + 1 : ℕ) : ℝ))))) *
      (Fintype.card (Fin 4) : ℝ) = 28 / 9 := by
    rw [hmin, Fintype.card_fin, probBound_eval_three_two]
    norm_num
  refine ⟨hloop, hmin, hdom, ?_, hrhs⟩
  rw [hdom, hrhs]
  norm_num

/-- Sharpness counterexample for `Digraph.IsLoopless`: the looped complete digraph
`(⊤ : Digraph Unit)` fails `IsLoopless`, has `minInDegree = 1` and `γ₁(⊤) = 1`, while the
probabilistic bound formula at `k = 1` evaluates to `3 / 4 < 1`. -/
theorem topUnit_not_isLoopless_probBound_counterexample :
    ¬ (⊤ : Digraph Unit).IsLoopless ∧
      (⊤ : Digraph Unit).minInDegree = 1 ∧
      (⊤ : Digraph Unit).kDominationNumber 1 = 1 ∧
      (1 - (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ) /
        ((((⊤ : Digraph Unit).minInDegree.choose (1 - 1) : ℝ) ^
          (1 / (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ))) *
          ((1 + (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ)) ^
            (1 + 1 / (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ))))) *
        (Fintype.card Unit : ℝ) = 3 / 4 ∧
      ¬ ((⊤ : Digraph Unit).kDominationNumber 1 : ℝ) ≤
        (1 - (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ) /
          ((((⊤ : Digraph Unit).minInDegree.choose (1 - 1) : ℝ) ^
            (1 / (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ))) *
            ((1 + (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ)) ^
              (1 + 1 / (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ))))) *
          (Fintype.card Unit : ℝ) := by
  have hnloop : ¬ (⊤ : Digraph Unit).IsLoopless := fun h ↦ h.not_adj_self () trivial
  have hmin : (⊤ : Digraph Unit).minInDegree = 1 :=
    le_antisymm
      (by simpa [Fintype.card_unit] using (⊤ : Digraph Unit).minInDegree_le ())
      (le_minInDegree_iff.mpr fun v ↦ by simp [inDegree_top])
  have hdom : (⊤ : Digraph Unit).kDominationNumber 1 = 1 :=
    le_antisymm
      (by simpa [Fintype.card_unit] using (⊤ : Digraph Unit).kDominationNumber_le_card 1)
      ((⊤ : Digraph Unit).one_le_kDominationNumber_of_nonempty le_rfl)
  have hrhs : (1 - (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ) /
      ((((⊤ : Digraph Unit).minInDegree.choose (1 - 1) : ℝ) ^
        (1 / (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ))) *
        ((1 + (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ)) ^
          (1 + 1 / (((⊤ : Digraph Unit).minInDegree - 1 + 1 : ℕ) : ℝ))))) *
      (Fintype.card Unit : ℝ) = 3 / 4 := by
    rw [hmin, Fintype.card_unit, probBound_eval_one_one]
    norm_num
  refine ⟨hnloop, hmin, hdom, hrhs, ?_⟩
  rw [hdom, hrhs]
  norm_num

end Witnesses

end Digraph
