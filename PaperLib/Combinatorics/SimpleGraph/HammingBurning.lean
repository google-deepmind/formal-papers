module

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Closed Hamming Balls, Sphere Packing, Hypercube Burning, and Rook-Graph Witnesses

This module bridges graph burning (`PaperLib.Combinatorics.SimpleGraph.GraphBurning`)
and Hamming / hypercube graphs (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`), formalizing
the closed-ball volume, sphere-packing, general-index binary hypercube burning, and small finite
realization results:

1. **Closed Hamming balls, volumes, and sphere packing**: identifications of
   `SimpleGraph.closedBallFinset` on `SimpleGraph.hammingGraph`, `SimpleGraph.uniformHammingGraph`,
   `SimpleGraph.indexedHypercubeGraph`, and `SimpleGraph.hypercubeGraph` with
   `TauCeti.hammingBall`, center-independent binomial-sum cardinality formulas, and pairwise
   disjoint closed-$k$-ball sphere-packing inequalities in $H(I, A)$.
2. **Binary antipodal covering and hypercube burning upper bounds**: closed-ball antipodal
   coverings $\Gamma_b(x) \cup \Gamma_{b - 1}(\bar{x}) = \{0, 1\}^I$, the general-index antipodal
   burning sequence `SimpleGraph.indexedHypercubeAntipodalSeq`, and the burning upper bound
   $\beta(Q_I) \le \lceil |I| / 2 \rceil + 1$ in $\mathbb{N}$ and $\mathbb{Z}$ across
   `SimpleGraph.indexedHypercubeGraph`, `SimpleGraph.hammingGraph ι (Fin 2)`, and
   `SimpleGraph.hypercubeGraph`.
3. **Small Hamming and hypercube separation witnesses**: explicit Gray-code graph isomorphisms
   $H(2, 2) \simeq_g C_4$ and $Q_2 \simeq_g C_4$ with closed $1$-balls of size $3$ and
   $\beta(Q_2) = \beta(H(2, 2)) = 2$, contrasted with the $3 \times 3$ rook's graph isomorphism
   $H(2, 3) \simeq_g K_3 \mathbin{\square} K_3$ having $9$ vertices, degree $4$, diameter $2$,
   row and column triangles, closed $1$-balls of size $5$, two-round burned union at most $6 < 9$,
   and exact burning number $\beta(H(2, 3)) = 3$.

## Main declarations

- `SimpleGraph.closedBallFinset_hammingGraph_eq_hammingBall`,
  `SimpleGraph.closedBallFinset_uniformHammingGraph_eq_hammingBall`,
  `SimpleGraph.closedBallFinset_indexedHypercubeGraph_eq_hammingBall`,
  `SimpleGraph.closedBallFinset_hypercubeGraph_eq_hammingBall`
- `SimpleGraph.card_closedBallFinset_hammingGraph`,
  `SimpleGraph.card_closedBallFinset_hammingGraph_eq_sum`,
  `SimpleGraph.card_closedBallFinset_uniformHammingGraph`,
  `SimpleGraph.card_closedBallFinset_uniformHammingGraph_eq_sum`,
  `SimpleGraph.card_closedBallFinset_indexedHypercubeGraph_eq_sum`,
  `SimpleGraph.card_closedBallFinset_hypercubeGraph`,
  `SimpleGraph.card_closedBallFinset_hypercubeGraph_eq_sum`,
  `SimpleGraph.mul_sum_le_pow_of_pairwise_disjoint_closedBallFinset_hammingGraph`,
  `SimpleGraph.card_mul_sum_le_pow_of_pairwiseDisjoint_closedBallFinset_hammingGraph`
- `SimpleGraph.closedBallFinset_union_compl_hammingGraph_fin_two`,
  `SimpleGraph.closedBallFinset_union_not_indexedHypercubeGraph`,
  `SimpleGraph.indexedHypercubeAntipodalSeq`,
  `SimpleGraph.isBurningSeq_indexedHypercubeAntipodalSeq`,
  `SimpleGraph.burningNumber_indexedHypercubeGraph_le`,
  `SimpleGraph.burningNumber_hammingGraph_fin_two_le`,
  `SimpleGraph.burningNumber_hypercubeGraph_le`
- `SimpleGraph.uniformHammingGraphTwoTwoIsoCycleGraphFour`,
  `SimpleGraph.hypercubeGraphTwoIsoCycleGraphFour`,
  `SimpleGraph.burningNumber_hypercubeGraph_two`,
  `SimpleGraph.burningNumber_uniformHammingGraph_two_two`,
  `SimpleGraph.uniformHammingGraphTwoThreeIsoBoxProdTop`,
  `SimpleGraph.diam_uniformHammingGraph_two_three`,
  `SimpleGraph.burningNumber_uniformHammingGraph_two_three`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Closed Hamming Balls, Binomial Volumes, and Sphere-Packing Bounds -/

section ClosedBallsAndPacking

/-- In `SimpleGraph.hammingGraph ι α`, the closed metric ball `closedBallFinset x k` coincides with
the closed Hamming ball `TauCeti.hammingBall x k`. -/
@[simp]
theorem closedBallFinset_hammingGraph_eq_hammingBall {ι α : Type*} [Fintype ι] [Fintype α]
    [Fintype (ι → α)] [DecidableEq α] (x : ι → α) (k : ℕ) :
    (hammingGraph ι α).closedBallFinset x k = TauCeti.hammingBall x k := by
  rw [← Finset.coe_inj, coe_closedBallFinset_eq_ball_succ, ball_succ_hammingGraph]

/-- In the uniform $q$-ary Hamming graph $H(n, q)$, `closedBallFinset x k` coincides with
`TauCeti.hammingBall x k`. -/
@[simp]
theorem closedBallFinset_uniformHammingGraph_eq_hammingBall {n q : ℕ}
    (x : Fin n → Fin q) (k : ℕ) :
    (uniformHammingGraph n q).closedBallFinset x k = TauCeti.hammingBall x k := by
  rw [uniformHammingGraph_eq_hammingGraph, closedBallFinset_hammingGraph_eq_hammingBall]

/-- In the indexed binary hypercube graph $Q_I$ (`SimpleGraph.indexedHypercubeGraph ι`),
`closedBallFinset x k` coincides with `TauCeti.hammingBall x k`. -/
@[simp]
theorem closedBallFinset_indexedHypercubeGraph_eq_hammingBall {ι : Type*} [Fintype ι]
    [Fintype (ι → Bool)] (x : ι → Bool) (k : ℕ) :
    (indexedHypercubeGraph ι).closedBallFinset x k = TauCeti.hammingBall x k := by
  rw [indexedHypercubeGraph_eq_hammingGraph, closedBallFinset_hammingGraph_eq_hammingBall]

/-- In the $n$-dimensional Boolean hypercube graph $Q_n$, `closedBallFinset x k` coincides with
`TauCeti.hammingBall x k`. -/
@[simp]
theorem closedBallFinset_hypercubeGraph_eq_hammingBall {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    (hypercubeGraph n).closedBallFinset x k = TauCeti.hammingBall x k := by
  rw [hypercubeGraph_eq_hammingGraph, closedBallFinset_hammingGraph_eq_hammingBall]

/-- Every closed metric ball of radius `k` in `SimpleGraph.hammingGraph ι α` has cardinality
`TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) k`. -/
@[simp]
theorem card_closedBallFinset_hammingGraph {ι α : Type*} [Fintype ι] [Fintype α]
    [Fintype (ι → α)] (x : ι → α) (k : ℕ) :
    ((hammingGraph ι α).closedBallFinset x k).card =
      TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) k := by
  classical
  have h : (hammingGraph ι α).closedBallFinset x k = TauCeti.hammingBall x k := by
    convert closedBallFinset_hammingGraph_eq_hammingBall x k
  rw [h, TauCeti.card_hammingBall]

/-- Explicit binomial sum for closed-ball cardinalities in `SimpleGraph.hammingGraph ι α`:
$|\Gamma_k(x)| = \sum_{j = 0}^k \binom{|I|}{j} (|A| - 1)^j$. -/
theorem card_closedBallFinset_hammingGraph_eq_sum {ι α : Type*} [Fintype ι] [Fintype α]
    [Fintype (ι → α)] (x : ι → α) (k : ℕ) :
    ((hammingGraph ι α).closedBallFinset x k).card =
      ∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j := by
  rw [card_closedBallFinset_hammingGraph, TauCeti.hammingBallVolume_def]

/-- Center-independence of closed-ball cardinalities in `SimpleGraph.hammingGraph ι α`. -/
theorem card_closedBallFinset_hammingGraph_eq_of_centers {ι α : Type*}
    [Fintype (ι → α)] (x y : ι → α) (k : ℕ) :
    ((hammingGraph ι α).closedBallFinset x k).card =
      ((hammingGraph ι α).closedBallFinset y k).card := by
  classical
  let e : hammingGraph ι α ≃g hammingGraph ι α :=
    piHammingGraphCongr (Equiv.refl ι) fun i ↦ Equiv.swap (x i) (y i)
  have hex : e x = y := funext fun i ↦ Equiv.swap_apply_left (x i) (y i)
  simpa [hex] using (e.card_closedBallFinset x k).symm

/-- Every closed metric ball of radius `k` in $H(n, q)$ has cardinality
`TauCeti.hammingBallVolume q n k`. -/
theorem card_closedBallFinset_uniformHammingGraph {n q : ℕ} (x : Fin n → Fin q) (k : ℕ) :
    ((uniformHammingGraph n q).closedBallFinset x k).card = TauCeti.hammingBallVolume q n k := by
  simp

/-- Explicit binomial sum formula for closed-ball cardinalities in $H(n, q)$:
$|\Gamma_k(x)| = \sum_{i = 0}^k (q - 1)^i \binom{n}{i}$. -/
theorem card_closedBallFinset_uniformHammingGraph_eq_sum {n q : ℕ}
    (x : Fin n → Fin q) (k : ℕ) :
    ((uniformHammingGraph n q).closedBallFinset x k).card =
      ∑ i ∈ Finset.range (k + 1), (q - 1) ^ i * n.choose i := by
  rw [card_closedBallFinset_uniformHammingGraph, TauCeti.hammingBallVolume_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Center-independence of closed-ball cardinalities in $H(n, q)$:
$|\Gamma_k(x)| = |\Gamma_k(y)|$ for all centers $x, y \in [q]^n$ and radii $k \in \mathbb{N}$. -/
theorem card_closedBallFinset_uniformHammingGraph_eq_of_centers {n q : ℕ}
    (x y : Fin n → Fin q) (k : ℕ) :
    ((uniformHammingGraph n q).closedBallFinset x k).card =
      ((uniformHammingGraph n q).closedBallFinset y k).card := by
  simp

/-- Every closed metric ball of radius `k` in `SimpleGraph.indexedHypercubeGraph ι` has cardinality
$\sum_{j = 0}^k \binom{|I|}{j}$. -/
theorem card_closedBallFinset_indexedHypercubeGraph_eq_sum {ι : Type*} [Fintype ι]
    [Fintype (ι → Bool)] (x : ι → Bool) (k : ℕ) :
    ((indexedHypercubeGraph ι).closedBallFinset x k).card =
      ∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j := by
  rw [indexedHypercubeGraph_eq_hammingGraph, card_closedBallFinset_hammingGraph_eq_sum]
  simp

/-- Every closed metric ball of radius `k` in the hypercube graph $Q_n$ has cardinality
`TauCeti.hammingBallVolume 2 n k`. -/
theorem card_closedBallFinset_hypercubeGraph {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    ((hypercubeGraph n).closedBallFinset x k).card = TauCeti.hammingBallVolume 2 n k := by
  simp

/-- Explicit binomial sum for closed-ball cardinalities in the hypercube graph $Q_n$:
$|\Gamma_k(x)| = \sum_{j = 0}^k \binom{n}{j}$. -/
theorem card_closedBallFinset_hypercubeGraph_eq_sum {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    ((hypercubeGraph n).closedBallFinset x k).card =
      ∑ j ∈ Finset.range (k + 1), n.choose j := by
  rw [hypercubeGraph_eq_indexedHypercubeGraph, card_closedBallFinset_indexedHypercubeGraph_eq_sum,
    Fintype.card_fin]

/-- **Sphere-packing bound for $M$ pairwise disjoint closed $k$-balls** in
`SimpleGraph.hammingGraph ι α`: any `M`-indexed family of pairwise disjoint closed `k`-balls has
total volume $M \sum_{j = 0}^k \binom{|I|}{j} (|A| - 1)^j \le |A|^{|I|}$. -/
theorem mul_sum_le_pow_of_pairwise_disjoint_closedBallFinset_hammingGraph {ι α : Type*}
    [Fintype ι] [Fintype α] [Fintype (ι → α)] {M k : ℕ} {f : Fin M → ι → α}
    (hdisj : Pairwise fun a b ↦
      Disjoint ((hammingGraph ι α).closedBallFinset (f a) k)
        ((hammingGraph ι α).closedBallFinset (f b) k)) :
    M * ∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  have hinst : ‹Fintype (ι → α)› = Pi.instFintype := Subsingleton.elim _ _
  subst hinst
  have hdisj_set :
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint fun a ↦
        (hammingGraph ι α).closedBallFinset (f a) k := fun a _ b _ hab ↦ hdisj hab
  have hcard :
      (Finset.univ.biUnion fun a : Fin M ↦ (hammingGraph ι α).closedBallFinset (f a) k).card =
        M * ∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j := by
    rw [Finset.card_biUnion hdisj_set]
    simp [TauCeti.hammingBallVolume_def]
  have hcard_univ : (Finset.univ : Finset (ι → α)).card = Fintype.card α ^ Fintype.card ι := by
    simp
  rw [← hcard, ← hcard_univ]
  exact Finset.card_le_univ _

/-- Finset-center form of the closed-$k$-ball sphere-packing bound in
`SimpleGraph.hammingGraph ι α`. -/
theorem card_mul_sum_le_pow_of_pairwiseDisjoint_closedBallFinset_hammingGraph {ι α : Type*}
    [Fintype ι] [Fintype α] [Fintype (ι → α)] {C : Finset (ι → α)} {k : ℕ}
    (hdisj : (C : Set (ι → α)).PairwiseDisjoint fun c ↦
      (hammingGraph ι α).closedBallFinset c k) :
    C.card * ∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  have h := mul_sum_le_pow_of_pairwise_disjoint_closedBallFinset_hammingGraph
    (M := C.card) (k := k) (f := fun a ↦ (C.equivFin.symm a : ι → α))
    (fun a b hab ↦ hdisj (C.equivFin.symm a).property (C.equivFin.symm b).property fun heq ↦
      hab (C.equivFin.symm.injective (Subtype.ext heq)))
  exact h

end ClosedBallsAndPacking

/-! ### Binary Antipodal Covering and General-Index Hypercube Burning Upper Bound -/

section BinaryAntipodalBurning

private lemma ceil_card_div_two_eq (m : ℕ) : ⌈(m : ℝ) / 2⌉₊ = (m + 1) / 2 := by
  refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
  · have hle : m ≤ 2 * ((m + 1) / 2) := by omega
    have hreal : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hlt : 2 * ((m + 1) / 2 - 1) < m := by omega
      have hreal : ((((m + 1) / 2 - 1 : ℕ) : ℝ)) < (m : ℝ) / 2 := by
        have hcast : 2 * ((((m + 1) / 2 - 1 : ℕ) : ℝ)) < (m : ℝ) := by exact_mod_cast hlt
        linarith
      have hceil : (m + 1) / 2 - 1 < ⌈(m : ℝ) / 2⌉₊ := Nat.lt_ceil.mpr hreal
      omega

/-- Binary antipodal closed-ball covering in `SimpleGraph.hammingGraph ι (Fin 2)`: for any center
`x : ι → Fin 2` and radius `b` with `⌈|ι| / 2⌉₊ ≤ b`, the closed `b`-ball around `x` and the closed
`(b - 1)`-ball around its antipode `fun i ↦ 1 - x i` cover `Finset.univ`. -/
theorem closedBallFinset_union_compl_hammingGraph_fin_two {ι : Type*} [Fintype ι]
    [Fintype (ι → Fin 2)] (x : ι → Fin 2) {b : ℕ} (hb : ⌈(Fintype.card ι : ℝ) / 2⌉₊ ≤ b) :
    (hammingGraph ι (Fin 2)).closedBallFinset x b ∪
      (hammingGraph ι (Fin 2)).closedBallFinset (fun i ↦ 1 - x i) (b - 1) = Finset.univ := by
  classical
  have hinst : ‹Fintype (ι → Fin 2)› = Pi.instFintype := Subsingleton.elim _ _
  subst hinst
  rw [closedBallFinset_hammingGraph_eq_hammingBall, closedBallFinset_hammingGraph_eq_hammingBall]
  rw [ceil_card_div_two_eq] at hb
  exact hammingBall_union_compl_eq_univ x hb

/-- Binary antipodal closed-ball covering in `SimpleGraph.indexedHypercubeGraph ι`: for any center
`x : ι → Bool` and radius `b` with `⌈|ι| / 2⌉₊ ≤ b`, the closed `b`-ball around `x` and the closed
`(b - 1)`-ball around `fun i ↦ !x i` cover `Finset.univ`. -/
theorem closedBallFinset_union_not_indexedHypercubeGraph {ι : Type*} [Fintype ι]
    [Fintype (ι → Bool)] (x : ι → Bool) {b : ℕ} (hb : ⌈(Fintype.card ι : ℝ) / 2⌉₊ ≤ b) :
    (indexedHypercubeGraph ι).closedBallFinset x b ∪
      (indexedHypercubeGraph ι).closedBallFinset (fun i ↦ !x i) (b - 1) = Finset.univ := by
  classical
  have hinst : ‹Fintype (ι → Bool)› = Pi.instFintype := Subsingleton.elim _ _
  subst hinst
  rw [closedBallFinset_indexedHypercubeGraph_eq_hammingBall,
    closedBallFinset_indexedHypercubeGraph_eq_hammingBall]
  rw [ceil_card_div_two_eq] at hb
  exact hammingBall_union_not_eq_univ x hb

/-- Antipodal burning sequence of length `b + 1` on `SimpleGraph.indexedHypercubeGraph ι`, starting
at `x` in round `0`, choosing its bitwise negation `fun i ↦ !x i` in round `1`, and repeating `x`
thereafter. -/
def indexedHypercubeAntipodalSeq {ι : Type*} (x : ι → Bool) (b : ℕ) (k : Fin (b + 1)) :
    ι → Bool :=
  if k.val = 0 then x else if k.val = 1 then fun i ↦ !x i else x

/-- Definitional expansion of `SimpleGraph.indexedHypercubeAntipodalSeq`. -/
theorem indexedHypercubeAntipodalSeq_def {ι : Type*} (x : ι → Bool) (b : ℕ) (k : Fin (b + 1)) :
    indexedHypercubeAntipodalSeq x b k =
      if k.val = 0 then x else if k.val = 1 then fun i ↦ !x i else x :=
  rfl

/-- Round `0` of `SimpleGraph.indexedHypercubeAntipodalSeq x b` equals `x`. -/
@[simp, grind =]
theorem indexedHypercubeAntipodalSeq_zero {ι : Type*} (x : ι → Bool) (b : ℕ) :
    indexedHypercubeAntipodalSeq x b 0 = x :=
  rfl

/-- When `1 ≤ b`, round `1` of `SimpleGraph.indexedHypercubeAntipodalSeq x b` equals
`fun i ↦ !x i`. -/
theorem indexedHypercubeAntipodalSeq_one {ι : Type*} (x : ι → Bool) {b : ℕ} (hb : 1 ≤ b) :
    indexedHypercubeAntipodalSeq x b ⟨1, Nat.lt_succ_of_le hb⟩ = fun i ↦ !x i :=
  rfl

/-- For `2 ≤ k.val`, `SimpleGraph.indexedHypercubeAntipodalSeq x b k` equals `x`. -/
theorem indexedHypercubeAntipodalSeq_of_two_le {ι : Type*} (x : ι → Bool) {b : ℕ}
    {k : Fin (b + 1)} (hk : 2 ≤ k.val) :
    indexedHypercubeAntipodalSeq x b k = x := by
  simp [indexedHypercubeAntipodalSeq_def, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]

/-- Whenever `⌈|ι| / 2⌉₊ ≤ b`, `SimpleGraph.indexedHypercubeAntipodalSeq x b` burns
`SimpleGraph.indexedHypercubeGraph ι` in `b + 1` rounds. -/
theorem isBurningSeq_indexedHypercubeAntipodalSeq {ι : Type*} [Fintype ι] [Fintype (ι → Bool)]
    (x : ι → Bool) {b : ℕ} (hb : ⌈(Fintype.card ι : ℝ) / 2⌉₊ ≤ b) :
    (indexedHypercubeGraph ι).IsBurningSeq (b + 1) (indexedHypercubeAntipodalSeq x b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · rw [ceil_card_div_two_eq] at hb
    have hcard : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    refine isBurningSeq_succ_iff.mpr fun y ↦ ⟨0, ?_⟩
    have hy : y = x := Subsingleton.elim y x
    simp [hy]
  · rw [isBurningSeq_succ_iff]
    intro y
    have hy : y ∈ (indexedHypercubeGraph ι).closedBallFinset x b ∪
        (indexedHypercubeGraph ι).closedBallFinset (fun i ↦ !x i) (b - 1) := by
      rw [closedBallFinset_union_not_indexedHypercubeGraph x hb]
      exact Finset.mem_univ y
    rcases Finset.mem_union.mp hy with hy0 | hy1
    · exact ⟨0, by simpa using mem_closedBallFinset.mp hy0⟩
    · refine ⟨⟨1, Nat.lt_succ_of_le hb_pos⟩, ?_⟩
      rw [indexedHypercubeAntipodalSeq_one x hb_pos]
      exact mem_closedBallFinset.mp hy1

/-- Constructive antipodal upper bound on the burning number of the indexed hypercube $Q_I$:
$\beta(Q_I) \le \lceil |I| / 2 \rceil_+ + 1$ for every finite index type `ι`. -/
theorem burningNumber_indexedHypercubeGraph_le (ι : Type*) [Fintype ι] [Fintype (ι → Bool)] :
    (indexedHypercubeGraph ι).burningNumber ≤ ⌈(Fintype.card ι : ℝ) / 2⌉₊ + 1 :=
  burningNumber_le_of_isBurningSeq
    (isBurningSeq_indexedHypercubeAntipodalSeq (fun _ ↦ false) le_rfl)

/-- Integer-ceiling form of `SimpleGraph.burningNumber_indexedHypercubeGraph_le`. -/
theorem coe_burningNumber_indexedHypercubeGraph_le (ι : Type*) [Fintype ι] [Fintype (ι → Bool)] :
    ((indexedHypercubeGraph ι).burningNumber : ℤ) ≤ ⌈(Fintype.card ι : ℝ) / 2⌉ + 1 := by
  rw [← Int.natCast_ceil_eq_ceil (by positivity)]
  exact_mod_cast burningNumber_indexedHypercubeGraph_le ι

/-- Constructive antipodal upper bound on the burning number of
`SimpleGraph.hammingGraph ι (Fin 2)`:
$\beta(H(I, [2])) \le \lceil |I| / 2 \rceil_+ + 1$ for every finite index type `ι`. -/
theorem burningNumber_hammingGraph_fin_two_le (ι : Type*) [Fintype ι] [Fintype (ι → Fin 2)] :
    (hammingGraph ι (Fin 2)).burningNumber ≤ ⌈(Fintype.card ι : ℝ) / 2⌉₊ + 1 := by
  classical
  have hinst : ‹Fintype (ι → Fin 2)› = Pi.instFintype := Subsingleton.elim _ _
  subst hinst
  rw [(hammingGraphFinTwoIsoIndexedHypercubeGraph ι).burningNumber_eq]
  exact burningNumber_indexedHypercubeGraph_le ι

/-- Integer-ceiling form of `SimpleGraph.burningNumber_hammingGraph_fin_two_le`. -/
theorem coe_burningNumber_hammingGraph_fin_two_le (ι : Type*) [Fintype ι] [Fintype (ι → Fin 2)] :
    ((hammingGraph ι (Fin 2)).burningNumber : ℤ) ≤ ⌈(Fintype.card ι : ℝ) / 2⌉ + 1 := by
  rw [← Int.natCast_ceil_eq_ceil (by positivity)]
  exact_mod_cast burningNumber_hammingGraph_fin_two_le ι

/-- Constructive antipodal upper bound $\beta(Q_n) \le \lceil n / 2 \rceil_+ + 1$ on
`SimpleGraph.hypercubeGraph n`. -/
theorem burningNumber_hypercubeGraph_le (n : ℕ) :
    (hypercubeGraph n).burningNumber ≤ ⌈(n : ℝ) / 2⌉₊ + 1 := by
  simpa [hypercubeGraph_eq_indexedHypercubeGraph] using
    burningNumber_indexedHypercubeGraph_le (Fin n)

end BinaryAntipodalBurning

/-! ### Small Hamming and Hypercube Witnesses ($Q_2 \cong C_4$, $H(2, 3) \cong K_3 \square K_3$) -/

section SmallRealizationWitnesses

/-- Explicit Gray-code graph isomorphism $H(2, 2) \simeq_g C_4$ mapping
`((0, 0), (1, 0), (1, 1), (0, 1))` to `(0, 1, 2, 3)` in `SimpleGraph.cycleGraph 4`. -/
def uniformHammingGraphTwoTwoIsoCycleGraphFour : uniformHammingGraph 2 2 ≃g cycleGraph 4 where
  toEquiv :=
    { toFun := fun x ↦
        match x 0, x 1 with
        | 0, 0 => 0
        | 1, 0 => 1
        | 1, 1 => 2
        | 0, 1 => 3
      invFun := fun
        | 0 => ![0, 0]
        | 1 => ![1, 0]
        | 2 => ![1, 1]
        | 3 => ![0, 1]
      left_inv := by intro x; revert x; decide
      right_inv := by intro k; revert k; decide }
  map_rel_iff' {x y} := by
    rw [uniformHammingGraph_adj_iff_hammingDist_eq_one, cycleGraph_adj]
    revert x y
    decide

/-- Explicit Gray-code graph isomorphism $Q_2 \simeq_g C_4$ between the $2$-cube and the
$4$-cycle. -/
def hypercubeGraphTwoIsoCycleGraphFour : hypercubeGraph 2 ≃g cycleGraph 4 :=
  (uniformHammingGraphTwoIsoHypercubeGraph 2).symm.trans uniformHammingGraphTwoTwoIsoCycleGraphFour

/-- Every closed $1$-ball in `SimpleGraph.uniformHammingGraph 2 2` has cardinality `3`. -/
theorem card_closedBallFinset_uniformHammingGraph_two_two_one (x : Fin 2 → Fin 2) :
    ((uniformHammingGraph 2 2).closedBallFinset x 1).card = 3 := by
  rw [card_closedBallFinset_uniformHammingGraph_eq_sum]
  decide

/-- Every closed $1$-ball in `SimpleGraph.hypercubeGraph 2` has cardinality `3`. -/
theorem card_closedBallFinset_hypercubeGraph_two_one (x : Fin 2 → Bool) :
    ((hypercubeGraph 2).closedBallFinset x 1).card = 3 := by
  rw [card_closedBallFinset_hypercubeGraph_eq_sum]
  decide

/-- Antipodal two-ball covering $B_{\mathrm{H}}((0, 0), 1) \cup B_{\mathrm{H}}((1, 1), 0) =
\{0, 1\}^2$ on `SimpleGraph.hypercubeGraph 2`. -/
theorem closedBallFinset_antipodal_hypercubeGraph_two :
    (hypercubeGraph 2).closedBallFinset (fun _ ↦ false) 1 ∪
      (hypercubeGraph 2).closedBallFinset (fun _ ↦ true) 0 = Finset.univ := by
  simpa using closedBallFinset_union_not_indexedHypercubeGraph
    (ι := Fin 2) (fun _ ↦ false) (b := 1) (by rw [Fintype.card_fin, ceil_card_div_two_eq])

/-- Exact burning number $\beta(Q_2) = 2$ on the $2$-dimensional hypercube graph. -/
theorem burningNumber_hypercubeGraph_two : (hypercubeGraph 2).burningNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have h := burningNumber_hypercubeGraph_le 2
    rw [ceil_card_div_two_eq] at h
    exact h
  · refine lt_burningNumber_iff.mpr fun x hx ↦ ?_
    rw [isBurningSeq_one_iff] at hx
    have h := congr_fun (hx fun i ↦ !(x 0 i)) 0
    simp at h

/-- Exact burning number $\beta(H(2, 2)) = 2$ on the $4$-vertex binary Hamming graph. -/
theorem burningNumber_uniformHammingGraph_two_two :
    (uniformHammingGraph 2 2).burningNumber = 2 := by
  rw [(uniformHammingGraphTwoIsoHypercubeGraph 2).burningNumber_eq,
    burningNumber_hypercubeGraph_two]

/-- Explicit graph isomorphism $H(2, 3) \simeq_g K_3 \mathbin{\square} K_3$ identifying the ternary
Hamming graph `SimpleGraph.uniformHammingGraph 2 3` with the $3 \times 3$ rook's graph. -/
def uniformHammingGraphTwoThreeIsoBoxProdTop :
    uniformHammingGraph 2 3 ≃g (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := finTwoArrowEquiv (Fin 3)
  map_rel_iff' {x y} := by
    rw [boxProd_adj, top_adj, top_adj, uniformHammingGraph_adj_iff_hammingDist_eq_one]
    revert x y
    decide

/-- The $3 \times 3$ rook's graph `SimpleGraph.uniformHammingGraph 2 3` is $4$-regular. -/
theorem isRegularOfDegree_uniformHammingGraph_two_three :
    (uniformHammingGraph 2 3).IsRegularOfDegree 4 :=
  isRegularOfDegree_uniformHammingGraph 2 3

/-- The $3 \times 3$ rook's graph `SimpleGraph.uniformHammingGraph 2 3` has diameter `2`. -/
theorem diam_uniformHammingGraph_two_three : (uniformHammingGraph 2 3).diam = 2 := by
  have : Nonempty (Fin 2 → Fin 3) := ⟨fun _ ↦ 0⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := (uniformHammingGraph 2 3).exists_dist_eq_diam
    rw [← huv, dist_uniformHammingGraph]
    exact (hammingDist_le_card_fintype (x := u) (y := v)).trans_eq (Fintype.card_fin 2)
  · have hconn : (uniformHammingGraph 2 3).Connected :=
      connected_uniformHammingGraph 2 (by decide)
    have hne : (uniformHammingGraph 2 3).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    have hd : (uniformHammingGraph 2 3).dist (fun _ ↦ 0) (fun _ ↦ 1) = 2 := by
      rw [dist_uniformHammingGraph]; decide
    exact hd.symm.trans_le (dist_le_diam hne)

/-- Every horizontal row `{x | x 1 = c}` in `SimpleGraph.uniformHammingGraph 2 3` is a $3$-clique
(triangle). -/
theorem isThreeClique_row_uniformHammingGraph_two_three (c : Fin 3) :
    (uniformHammingGraph 2 3).IsNClique 3 (Finset.univ.filter fun x : Fin 2 → Fin 3 ↦ x 1 = c) := by
  revert c
  decide

/-- Every vertical column `{x | x 0 = r}` in `SimpleGraph.uniformHammingGraph 2 3` is a $3$-clique
(triangle). -/
theorem isThreeClique_col_uniformHammingGraph_two_three (r : Fin 3) :
    (uniformHammingGraph 2 3).IsNClique 3 (Finset.univ.filter fun x : Fin 2 → Fin 3 ↦ x 0 = r) := by
  revert r
  decide

/-- Every closed $1$-ball in `SimpleGraph.uniformHammingGraph 2 3` has cardinality `5`. -/
theorem card_closedBallFinset_uniformHammingGraph_two_three_one (x : Fin 2 → Fin 3) :
    ((uniformHammingGraph 2 3).closedBallFinset x 1).card = 5 := by
  rw [card_closedBallFinset_uniformHammingGraph_eq_sum]
  decide

/-- Every closed $2$-ball in `SimpleGraph.uniformHammingGraph 2 3` covers all $9$ vertices. -/
theorem closedBallFinset_uniformHammingGraph_two_three_two (x : Fin 2 → Fin 3) :
    (uniformHammingGraph 2 3).closedBallFinset x 2 = Finset.univ := by
  rw [closedBallFinset_uniformHammingGraph_eq_hammingBall]
  exact TauCeti.hammingBall_eq_univ_of_le x (by simp)

/-- Any union $\Gamma_1(x_0) \cup \Gamma_0(x_1)$ in `SimpleGraph.uniformHammingGraph 2 3` has
cardinality at most `6` (strictly smaller than `|[3]^2| = 9`). -/
theorem card_union_closedBallFinset_uniformHammingGraph_two_three_le_six
    (x₀ x₁ : Fin 2 → Fin 3) :
    ((uniformHammingGraph 2 3).closedBallFinset x₀ 1 ∪
      (uniformHammingGraph 2 3).closedBallFinset x₁ 0).card ≤ 6 := by
  calc
    ((uniformHammingGraph 2 3).closedBallFinset x₀ 1 ∪
        (uniformHammingGraph 2 3).closedBallFinset x₁ 0).card
      ≤ ((uniformHammingGraph 2 3).closedBallFinset x₀ 1).card +
          ((uniformHammingGraph 2 3).closedBallFinset x₁ 0).card := Finset.card_union_le _ _
    _ = 5 + 1 := by
      rw [card_closedBallFinset_uniformHammingGraph_two_three_one, closedBallFinset_zero,
        Finset.card_singleton]
    _ = 6 := rfl

/-- Exact burning number $\beta(H(2, 3)) = 3$ on the $3 \times 3$ rook's graph. -/
theorem burningNumber_uniformHammingGraph_two_three :
    (uniformHammingGraph 2 3).burningNumber = 3 := by
  refine le_antisymm ?_ ?_
  · refine burningNumber_le_of_isBurningSeq (x := fun _ : Fin 3 ↦ (0 : Fin 2 → Fin 3)) ?_
    rw [isBurningSeq_succ_iff]
    intro y
    have hy : y ∈ (uniformHammingGraph 2 3).closedBallFinset 0 2 := by
      rw [closedBallFinset_uniformHammingGraph_two_three_two]
      exact Finset.mem_univ y
    exact ⟨0, by simpa using mem_closedBallFinset.mp hy⟩
  · refine lt_burningNumber_iff.mpr fun x hx ↦ ?_
    have hcard := card_burnedFinset_succ_le_sum (G := uniformHammingGraph 2 3) 1 x
    rw [Fin.sum_univ_two] at hcard
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.sub_self,
      card_closedBallFinset_uniformHammingGraph_two_three_one, closedBallFinset_zero,
      Finset.card_singleton] at hcard
    have hburn : (uniformHammingGraph 2 3).burnedFinset 2 x = Finset.univ := hx
    rw [hburn] at hcard
    have huniv : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by decide
    omega

end SmallRealizationWitnesses

end SimpleGraph
