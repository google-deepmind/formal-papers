module

public import PaperLib.Combinatorics.SimpleGraph.Bigraphic.Basic

import PaperLib.Data.Fin.DescendingSort
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Interval-Bigraphic Degree Sequences and the Garg--Goel--Tripathi Characterization

This module develops the theory of interval-bigraphic degree-sequence pairs
`([a_i, b_i]_{i < m}; [c_j, d_j]_{j < n})` with `a b : Fin m → ℕ` and `c d : Fin n → ℕ`,
generalizing `PaperLib.SimpleGraph.IsBigraphic` from exact vertex degrees to prescribed degree
intervals and proving the Garg--Goel--Tripathi interval realization theorem via an integral
maximum-flow / minimum-cut reduction on a six-layer auxiliary circulation network built on
`TauCeti.Flow` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definition and realization equivalences (`PaperLib.SimpleGraph.IsIntervalBigraphic`)**:
   realization by a bipartite simple graph on `Fin m ⊕ Fin n` (`isIntervalBigraphic_def`,
   `isIntervalBigraphic_iff`, `isIntervalBigraphic_iff_exists_degree`), reduction to bounded
   exact bigraphic pairs (`isIntervalBigraphic_iff_exists_isBigraphic`,
   `isIntervalBigraphic_self_iff`), transport to arbitrary vertex types `V` with disjoint vertex
   enumerations (`isIntervalBigraphic_iff_exists_bipartite_simpleGraph`), and equivalence with
   `{0, 1}`-valued matrices whose row and column sums lie in the prescribed intervals
   (`isIntervalBigraphic_iff_exists_isZeroOneValued`).
2. **Basic invariances, monotonicity, and necessary bounds**:
   zero lower bounds (`isIntervalBigraphic_zero_lower`), left-right symmetry
   (`isIntervalBigraphic_swap_iff`), permutation invariance on both parts
   (`isIntervalBigraphic_comp_perm_left_iff`, `isIntervalBigraphic_comp_perm_right_iff`),
   interval-widening monotonicity (`IsIntervalBigraphic.mono`), interval order and part-size
   bounds (`IsIntervalBigraphic.lower_le_upper_left`, `IsIntervalBigraphic.lower_le_upper_right`,
   `IsIntervalBigraphic.lower_le_right_card`, `IsIntervalBigraphic.lower_le_left_card`), and
   subset-sum conjugate inequalities (`IsIntervalBigraphic.sum_le_sum_min_right`,
   `IsIntervalBigraphic.sum_le_sum_min_left`).
3. **Garg--Goel--Tripathi interval bigraphic theorem and exact specialization**:
   arbitrary subset-sum characterization (`isIntervalBigraphic_iff_forall_subset`), general
   descending-rearrangement prefix-sum characterization
   (`isIntervalBigraphic_iff_prefixSum_sortDesc_le_sum_min`), antitone prefix-sum
   characterizations (`isIntervalBigraphic_iff_prefixSum_le_sum_min`,
   `isIntervalBigraphic_iff_forall_Icc_sum_le_sum_min`), and symmetric subset-sum specialization
   recovering `PaperLib.SimpleGraph.IsBigraphic` without a separate sum-balance hypothesis
   (`isBigraphic_iff_forall_subset_left_and_right`).

## Main declarations

* `PaperLib.SimpleGraph.IsIntervalBigraphic`, `PaperLib.SimpleGraph.isIntervalBigraphic_def`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff_exists_isBigraphic`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_self_iff`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff_exists_degree`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff_exists_bipartite_simpleGraph`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff_exists_isZeroOneValued`
* `PaperLib.SimpleGraph.isIntervalBigraphic_zero_lower`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_swap_iff`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_comp_perm_left_iff`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_comp_perm_right_iff`,
  `PaperLib.SimpleGraph.IsIntervalBigraphic.mono`,
  `PaperLib.SimpleGraph.IsIntervalBigraphic.lower_le_upper_left`,
  `PaperLib.SimpleGraph.IsIntervalBigraphic.lower_le_upper_right`,
  `PaperLib.SimpleGraph.IsIntervalBigraphic.lower_le_right_card`,
  `PaperLib.SimpleGraph.IsIntervalBigraphic.lower_le_left_card`,
  `PaperLib.SimpleGraph.IsIntervalBigraphic.sum_le_sum_min_right`,
  `PaperLib.SimpleGraph.IsIntervalBigraphic.sum_le_sum_min_left`
* `PaperLib.SimpleGraph.isIntervalBigraphic_iff_forall_subset`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff_prefixSum_sortDesc_le_sum_min`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff_prefixSum_le_sum_min`,
  `PaperLib.SimpleGraph.isIntervalBigraphic_iff_forall_Icc_sum_le_sum_min`,
  `PaperLib.SimpleGraph.isBigraphic_iff_forall_subset_left_and_right`

## References

* A. Garg, A. Goel, and A. Tripathi, *Constructive extensions of two results on graphic sequences*,
  Discrete Applied Mathematics 159 (2011), no. 17, 2170–2174, doi:10.1016/j.dam.2011.06.017.
* D. Gale, *A theorem on flows in networks*, Pacific Journal of Mathematics 7 (1957), no. 2,
  1073–1082, doi:10.2140/pjm.1957.7.1073.
* H. J. Ryser, *Combinatorial Properties of Matrices of Zeros and Ones*, Canadian Journal of
  Mathematics 9 (1957), 371–377, doi:10.4153/cjm-1957-044-3.
* C. Berge, *Hypergraphs - Combinatorics of Finite Sets*, North-Holland, 1989,
  ISBN:9780444874894, doi:10.1016/s0924-6509(08)x7007-2.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, ISBN:3540617876,
  doi:10.1007/978-3-642-59101-3.
* Jiyun Guo, Yuqin Zhang, *Optimal conditions for $(L_1;L_2)$ to be forcibly bigraphic*,
  arXiv:2104.13068 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Definition and realization equivalences -/

section DefinitionAndEquivalences

/-- A pair of degree-interval sequences `([a_i, b_i]_{i < m}; [c_j, d_j]_{j < n})` with
`a b : Fin m → ℕ` and `c d : Fin n → ℕ` is *interval-bigraphic* if there exists a simple graph `G`
on `Fin m ⊕ Fin n` that is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr` whose
vertex degrees lie in `[a i, b i]` on the left and `[c j, d j]` on the right. -/
def IsIntervalBigraphic {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin m ⊕ Fin n),
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ i : Fin m, a i ≤ (G.neighborSet (.inl i)).ncard ∧ (G.neighborSet (.inl i)).ncard ≤ b i) ∧
      (∀ j : Fin n, c j ≤ (G.neighborSet (.inr j)).ncard ∧ (G.neighborSet (.inr j)).ncard ≤ d j)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsIntervalBigraphic`. -/
lemma isIntervalBigraphic_def {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsIntervalBigraphic a b c d ↔
      ∃ G : SimpleGraph (Fin m ⊕ Fin n),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          (∀ i : Fin m,
            a i ≤ (G.neighborSet (.inl i)).ncard ∧ (G.neighborSet (.inl i)).ncard ≤ b i) ∧
          (∀ j : Fin n,
            c j ≤ (G.neighborSet (.inr j)).ncard ∧ (G.neighborSet (.inr j)).ncard ≤ d j) :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsIntervalBigraphic`. -/
@[grind =]
lemma isIntervalBigraphic_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsIntervalBigraphic a b c d ↔
      ∃ G : SimpleGraph (Fin m ⊕ Fin n),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          (∀ i : Fin m,
            a i ≤ (G.neighborSet (.inl i)).ncard ∧ (G.neighborSet (.inl i)).ncard ≤ b i) ∧
          (∀ j : Fin n,
            c j ≤ (G.neighborSet (.inr j)).ncard ∧ (G.neighborSet (.inr j)).ncard ≤ d j) :=
  Iff.rfl

/-- `IsIntervalBigraphic a b c d` holds if and only if there exists a bigraphic degree-sequence
pair `(p, q)` with `a i ≤ p i ≤ b i` for all `i` and `c j ≤ q j ≤ d j` for all `j`. -/
theorem isIntervalBigraphic_iff_exists_isBigraphic {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsIntervalBigraphic a b c d ↔
      ∃ (p : Fin m → ℕ) (q : Fin n → ℕ),
        (∀ i, a i ≤ p i ∧ p i ≤ b i) ∧ (∀ j, c j ≤ q j ∧ q j ≤ d j) ∧ IsBigraphic p q := by
  constructor
  · rintro ⟨G, hbip, hab, hcd⟩
    refine ⟨fun i ↦ (G.neighborSet (.inl i)).ncard, fun j ↦ (G.neighborSet (.inr j)).ncard,
      hab, hcd, ?_⟩
    rw [isBigraphic_def]
    exact ⟨G, hbip, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨p, q, hp, hq, hbig⟩
    obtain ⟨G, hbip, hGp, hGq⟩ := (isBigraphic_def p q).mp hbig
    refine ⟨G, hbip, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hGp i]
      exact hp i
    · rw [hGq j]
      exact hq j

/-- Singleton degree intervals `[p i, p i]` and `[q j, q j]` are interval-bigraphic if and only if
`(p, q)` is bigraphic. -/
@[simp, grind =]
theorem isIntervalBigraphic_self_iff {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsIntervalBigraphic p p q q ↔ IsBigraphic p q := by
  rw [isIntervalBigraphic_iff_exists_isBigraphic]
  constructor
  · rintro ⟨p', q', hp', hq', hbig⟩
    have hp_eq : p' = p := funext fun i ↦ le_antisymm (hp' i).2 (hp' i).1
    have hq_eq : q' = q := funext fun j ↦ le_antisymm (hq' j).2 (hq' j).1
    rwa [← hp_eq, ← hq_eq]
  · intro hbig
    exact ⟨p, q, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩, hbig⟩

/-- `IsIntervalBigraphic a b c d` is equivalent to the existence of a bipartite simple graph on
`Fin m ⊕ Fin n` with decidable adjacency whose `_root_.SimpleGraph.degree` lies in `[a i, b i]`
on the left and `[c j, d j]` on the right. -/
theorem isIntervalBigraphic_iff_exists_degree {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsIntervalBigraphic a b c d ↔
      ∃ (G : SimpleGraph (Fin m ⊕ Fin n)) (_ : DecidableRel G.Adj),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          (∀ i : Fin m, a i ≤ G.degree (.inl i) ∧ G.degree (.inl i) ≤ b i) ∧
          (∀ j : Fin n, c j ≤ G.degree (.inr j) ∧ G.degree (.inr j) ≤ d j) := by
  constructor
  · rintro ⟨G, hbip, hab, hcd⟩
    classical
    refine ⟨G, inferInstance, hbip, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← G.ncard_neighborSet]
      exact hab i
    · rw [← G.ncard_neighborSet]
      exact hcd j
  · rintro ⟨G, _, hbip, hab, hcd⟩
    refine ⟨G, hbip, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [G.ncard_neighborSet]
      exact hab i
    · rw [G.ncard_neighborSet]
      exact hcd j

/-- `IsIntervalBigraphic a b c d` is equivalent to realizability on an arbitrary vertex type `V`
equipped with disjoint injective vertex enumerations `x : Fin m ↪ V` and `y : Fin n ↪ V` via a
graph bipartite between `Set.range x` and `Set.range y`. -/
theorem isIntervalBigraphic_iff_exists_bipartite_simpleGraph {m n : ℕ} {V : Type*}
    (x : Fin m ↪ V) (y : Fin n ↪ V) (hxy : Disjoint (Set.range x) (Set.range y))
    (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsIntervalBigraphic a b c d ↔
      ∃ G : SimpleGraph V,
        G.IsBipartiteWith (Set.range x) (Set.range y) ∧
          (∀ i : Fin m, a i ≤ (G.neighborSet (x i)).ncard ∧ (G.neighborSet (x i)).ncard ≤ b i) ∧
          (∀ j : Fin n, c j ≤ (G.neighborSet (y j)).ncard ∧ (G.neighborSet (y j)).ncard ≤ d j) := by
  rw [isIntervalBigraphic_iff_exists_isBigraphic]
  constructor
  · rintro ⟨p, q, hp, hq, hbig⟩
    obtain ⟨G, hbip, hGp, hGq⟩ :=
      (isBigraphic_iff_exists_bipartite_simpleGraph x y hxy p q).mp hbig
    refine ⟨G, hbip, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hGp i]
      exact hp i
    · rw [hGq j]
      exact hq j
  · rintro ⟨G, hbip, hab, hcd⟩
    refine ⟨fun i ↦ (G.neighborSet (x i)).ncard, fun j ↦ (G.neighborSet (y j)).ncard,
      hab, hcd, ?_⟩
    rw [isBigraphic_iff_exists_bipartite_simpleGraph x y hxy]
    exact ⟨G, hbip, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `IsIntervalBigraphic a b c d` holds if and only if there exists a `{0, 1}`-valued `m × n`
matrix over `ℕ` whose row sums lie in `[a i, b i]` and column sums lie in `[c j, d j]`. -/
theorem isIntervalBigraphic_iff_exists_isZeroOneValued {m n : ℕ}
    (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsIntervalBigraphic a b c d ↔
      ∃ A : Matrix (Fin m) (Fin n) ℕ,
        A.IsZeroOneValued ∧
          (∀ i : Fin m, a i ≤ A.rowSum i ∧ A.rowSum i ≤ b i) ∧
          (∀ j : Fin n, c j ≤ A.colSum j ∧ A.colSum j ≤ d j) := by
  rw [isIntervalBigraphic_iff_exists_isBigraphic]
  constructor
  · rintro ⟨p, q, hp, hq, hbig⟩
    obtain ⟨A, hA, rfl, rfl⟩ := (isBigraphic_iff_exists_isZeroOneValued p q).mp hbig
    exact ⟨A, hA, hp, hq⟩
  · rintro ⟨A, hA, hrow, hcol⟩
    refine ⟨A.rowSum, A.colSum, hrow, hcol, ?_⟩
    rw [isBigraphic_iff_exists_isZeroOneValued]
    exact ⟨A, hA, rfl, rfl⟩

end DefinitionAndEquivalences

/-! ### 2. Basic invariances, monotonicity, and necessary bounds -/

section BasicProperties

/-- Any degree-interval pair with zero lower bounds `(0, b)` and `(0, d)` is interval-bigraphic
(realized by the empty graph). -/
@[simp]
theorem isIntervalBigraphic_zero_lower {m n : ℕ} (b : Fin m → ℕ) (d : Fin n → ℕ) :
    IsIntervalBigraphic (0 : Fin m → ℕ) b (0 : Fin n → ℕ) d := by
  rw [isIntervalBigraphic_iff_exists_isBigraphic]
  exact ⟨0, 0, fun _ ↦ ⟨le_rfl, Nat.zero_le _⟩, fun _ ↦ ⟨le_rfl, Nat.zero_le _⟩, isBigraphic_zero⟩

/-- Swapping the left and right degree-interval pairs preserves interval-bigraphicity. -/
theorem isIntervalBigraphic_swap_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsIntervalBigraphic a b c d ↔ IsIntervalBigraphic c d a b := by
  rw [isIntervalBigraphic_iff_exists_isBigraphic, isIntervalBigraphic_iff_exists_isBigraphic]
  constructor
  · rintro ⟨p, q, hp, hq, hbig⟩
    exact ⟨q, p, hq, hp, (isBigraphic_swap_iff p q).mp hbig⟩
  · rintro ⟨q, p, hq, hp, hbig⟩
    exact ⟨p, q, hp, hq, (isBigraphic_swap_iff p q).mpr hbig⟩

/-- Permuting the left degree-interval bounds by a common permutation preserves
interval-bigraphicity. -/
@[simp, grind =]
theorem isIntervalBigraphic_comp_perm_left_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin m)) :
    IsIntervalBigraphic (a ∘ σ) (b ∘ σ) c d ↔ IsIntervalBigraphic a b c d := by
  rw [isIntervalBigraphic_iff_exists_isBigraphic, isIntervalBigraphic_iff_exists_isBigraphic]
  constructor
  · rintro ⟨p, q, hp, hq, hbig⟩
    refine ⟨p ∘ σ.symm, q, fun i ↦ ?_, hq, ?_⟩
    · simpa using hp (σ.symm i)
    · rwa [isBigraphic_comp_perm_left_iff]
  · rintro ⟨p, q, hp, hq, hbig⟩
    refine ⟨p ∘ σ, q, fun i ↦ hp (σ i), hq, ?_⟩
    rwa [isBigraphic_comp_perm_left_iff]

/-- Permuting the right degree-interval bounds by a common permutation preserves
interval-bigraphicity. -/
@[simp, grind =]
theorem isIntervalBigraphic_comp_perm_right_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (τ : Equiv.Perm (Fin n)) :
    IsIntervalBigraphic a b (c ∘ τ) (d ∘ τ) ↔ IsIntervalBigraphic a b c d := by
  rw [isIntervalBigraphic_swap_iff, isIntervalBigraphic_comp_perm_left_iff,
    isIntervalBigraphic_swap_iff]

/-- Widening the degree intervals (shrinking lower bounds and growing upper bounds) preserves
interval-bigraphicity. -/
theorem IsIntervalBigraphic.mono {m n : ℕ} {a a' b b' : Fin m → ℕ} {c c' d d' : Fin n → ℕ}
    (h : IsIntervalBigraphic a b c d)
    (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b i ≤ b' i)
    (hc : ∀ j, c' j ≤ c j) (hd : ∀ j, d j ≤ d' j) :
    IsIntervalBigraphic a' b' c' d' := by
  rw [isIntervalBigraphic_iff_exists_isBigraphic] at h ⊢
  obtain ⟨p, q, hp, hq, hbig⟩ := h
  exact ⟨p, q, fun i ↦ ⟨(ha i).trans (hp i).1, (hp i).2.trans (hb i)⟩,
    fun j ↦ ⟨(hc j).trans (hq j).1, (hq j).2.trans (hd j)⟩, hbig⟩

/-- In any interval-bigraphic tuple, every left lower bound is at most the corresponding upper
bound. -/
theorem IsIntervalBigraphic.lower_le_upper_left {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : IsIntervalBigraphic a b c d) (i : Fin m) : a i ≤ b i := by
  obtain ⟨p, _, hp, _, _⟩ := (isIntervalBigraphic_iff_exists_isBigraphic a b c d).mp h
  exact (hp i).1.trans (hp i).2

/-- In any interval-bigraphic tuple, every right lower bound is at most the corresponding upper
bound. -/
theorem IsIntervalBigraphic.lower_le_upper_right {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : IsIntervalBigraphic a b c d) (j : Fin n) : c j ≤ d j :=
  ((isIntervalBigraphic_swap_iff a b c d).mp h).lower_le_upper_left j

/-- Every left lower degree bound in an interval-bigraphic tuple is at most the right part size
`n`. -/
theorem IsIntervalBigraphic.lower_le_right_card {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : IsIntervalBigraphic a b c d) (i : Fin m) : a i ≤ n := by
  obtain ⟨p, _, hp, _, hbig⟩ := (isIntervalBigraphic_iff_exists_isBigraphic a b c d).mp h
  exact (hp i).1.trans (hbig.le_right_card i)

/-- Every right lower degree bound in an interval-bigraphic tuple is at most the left part size
`m`. -/
theorem IsIntervalBigraphic.lower_le_left_card {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : IsIntervalBigraphic a b c d) (j : Fin n) : c j ≤ m :=
  ((isIntervalBigraphic_swap_iff a b c d).mp h).lower_le_right_card j

/-- Necessity inequality on right subsets: if `(a, b; c, d)` is interval-bigraphic, then for every
subset `J : Finset (Fin n)`, `∑ j ∈ J, c j ≤ ∑ i, min (b i) J.card`. -/
theorem IsIntervalBigraphic.sum_le_sum_min_right {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : IsIntervalBigraphic a b c d) (J : Finset (Fin n)) :
    ∑ j ∈ J, c j ≤ ∑ i, min (b i) J.card := by
  obtain ⟨p, q, hp, hq, hbig⟩ := (isIntervalBigraphic_iff_exists_isBigraphic a b c d).mp h
  calc ∑ j ∈ J, c j
      ≤ ∑ j ∈ J, q j := sum_le_sum fun j _ ↦ (hq j).1
    _ ≤ ∑ i, min (p i) J.card := hbig.sum_le_sum_min_right J
    _ ≤ ∑ i, min (b i) J.card := sum_le_sum fun i _ ↦ min_le_min_right J.card (hp i).2

/-- Necessity inequality on left subsets: if `(a, b; c, d)` is interval-bigraphic, then for every
subset `I : Finset (Fin m)`, `∑ i ∈ I, a i ≤ ∑ j, min (d j) I.card`. -/
theorem IsIntervalBigraphic.sum_le_sum_min_left {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : IsIntervalBigraphic a b c d) (I : Finset (Fin m)) :
    ∑ i ∈ I, a i ≤ ∑ j, min (d j) I.card :=
  ((isIntervalBigraphic_swap_iff a b c d).mp h).sum_le_sum_min_right I

end BasicProperties

/-! ### 3. Auxiliary six-layer circulation network and Garg--Goel--Tripathi theorem -/

section AuxiliaryFlowNetwork

private inductive IntervalFlowVertex (m n : ℕ) : Type
  | superSource
  | src
  | sink
  | row (i : Fin m)
  | col (j : Fin n)
  | superSink
  deriving DecidableEq

private def intervalFlowVertexEquiv (m n : ℕ) :
    IntervalFlowVertex m n ≃ Unit ⊕ Unit ⊕ Unit ⊕ Fin m ⊕ Fin n ⊕ Unit where
  toFun
    | .superSource => .inl ()
    | .src => .inr (.inl ())
    | .sink => .inr (.inr (.inl ()))
    | .row i => .inr (.inr (.inr (.inl i)))
    | .col j => .inr (.inr (.inr (.inr (.inl j))))
    | .superSink => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl () => .superSource
    | .inr (.inl ()) => .src
    | .inr (.inr (.inl ())) => .sink
    | .inr (.inr (.inr (.inl i))) => .row i
    | .inr (.inr (.inr (.inr (.inl j)))) => .col j
    | .inr (.inr (.inr (.inr (.inr ())))) => .superSink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | i | j | ⟨⟩ <;> rfl

private instance instFintypeIntervalFlowVertex (m n : ℕ) : Fintype (IntervalFlowVertex m n) :=
  Fintype.ofEquiv _ (intervalFlowVertexEquiv m n).symm

private lemma sum_intervalFlowVertex {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (g : IntervalFlowVertex m n → M) :
    ∑ v : IntervalFlowVertex m n, g v =
      g .superSource + g .src + g .sink +
        (∑ i : Fin m, g (.row i)) + (∑ j : Fin n, g (.col j)) + g .superSink := by
  rw [← (intervalFlowVertexEquiv m n).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

private abbrev IntervalFlowArrow (m n : ℕ) :
    IntervalFlowVertex m n → IntervalFlowVertex m n → Type
  | .superSource, .row _ | .superSource, .sink
  | .src, .superSink | .src, .row _
  | .sink, .src
  | .row _, .col _
  | .col _, .superSink | .col _, .sink => PUnit
  | _, _ => PEmpty

private instance instFintypeIntervalFlowArrow (m n : ℕ) :
    ∀ u v : IntervalFlowVertex m n, Fintype (IntervalFlowArrow m n u v)
  | .superSource, .row _ | .superSource, .sink
  | .src, .superSink | .src, .row _
  | .sink, .src
  | .row _, .col _
  | .col _, .superSink | .col _, .sink => inferInstanceAs (Fintype PUnit)
  | .superSource, .superSource | .superSource, .src
  | .superSource, .col _ | .superSource, .superSink
  | .src, .superSource | .src, .src | .src, .sink | .src, .col _
  | .sink, .superSource | .sink, .sink | .sink, .row _ | .sink, .col _ | .sink, .superSink
  | .row _, .superSource | .row _, .src | .row _, .sink | .row _, .row _ | .row _, .superSink
  | .col _, .superSource | .col _, .src | .col _, .row _ | .col _, .col _
  | .superSink, _ => inferInstanceAs (Fintype PEmpty)

private instance instDecidableEqIntervalFlowArrow (m n : ℕ) :
    ∀ u v : IntervalFlowVertex m n, DecidableEq (IntervalFlowArrow m n u v)
  | .superSource, .row _ | .superSource, .sink
  | .src, .superSink | .src, .row _
  | .sink, .src
  | .row _, .col _
  | .col _, .superSink | .col _, .sink => inferInstanceAs (DecidableEq PUnit)
  | .superSource, .superSource | .superSource, .src
  | .superSource, .col _ | .superSource, .superSink
  | .src, .superSource | .src, .src | .src, .sink | .src, .col _
  | .sink, .superSource | .sink, .sink | .sink, .row _ | .sink, .col _ | .sink, .superSink
  | .row _, .superSource | .row _, .src | .row _, .sink | .row _, .row _ | .row _, .superSink
  | .col _, .superSource | .col _, .src | .col _, .row _ | .col _, .col _
  | .superSink, _ => inferInstanceAs (DecidableEq PEmpty)

private lemma sum_intervalFlowArrow_out_superSource {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : ∀ v, IntervalFlowArrow m n .superSource v → M) :
    (∑ v, ∑ e, h v e) = (∑ i : Fin m, h (.row i) PUnit.unit) + h .sink PUnit.unit := by
  simp [sum_intervalFlowVertex, add_comm]

private lemma sum_intervalFlowArrow_out_src {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : ∀ v, IntervalFlowArrow m n .src v → M) :
    (∑ v, ∑ e, h v e) = (∑ i : Fin m, h (.row i) PUnit.unit) + h .superSink PUnit.unit := by
  simp [sum_intervalFlowVertex]

private lemma sum_intervalFlowArrow_out_sink {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : ∀ v, IntervalFlowArrow m n .sink v → M) :
    (∑ v, ∑ e, h v e) = h .src PUnit.unit := by
  simp [sum_intervalFlowVertex]

private lemma sum_intervalFlowArrow_out_row {m n : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin m)
    (h : ∀ v, IntervalFlowArrow m n (.row i) v → M) :
    (∑ v, ∑ e, h v e) = ∑ j : Fin n, h (.col j) PUnit.unit := by
  simp [sum_intervalFlowVertex]

private lemma sum_intervalFlowArrow_out_col {m n : ℕ} {M : Type*} [AddCommMonoid M] (j : Fin n)
    (h : ∀ v, IntervalFlowArrow m n (.col j) v → M) :
    (∑ v, ∑ e, h v e) = h .sink PUnit.unit + h .superSink PUnit.unit := by
  simp [sum_intervalFlowVertex]

private lemma sum_intervalFlowArrow_out_superSink {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : ∀ v, IntervalFlowArrow m n .superSink v → M) : (∑ v, ∑ e, h v e) = 0 := by
  simp

private lemma sum_sum_intervalFlowArrow {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : ∀ u v : IntervalFlowVertex m n, IntervalFlowArrow m n u v → M) :
    (∑ u : IntervalFlowVertex m n, ∑ v : IntervalFlowVertex m n,
      ∑ e : IntervalFlowArrow m n u v, h u v e) =
      (∑ i : Fin m, h .superSource (.row i) PUnit.unit) + h .superSource .sink PUnit.unit +
      ((∑ i : Fin m, h .src (.row i) PUnit.unit) + h .src .superSink PUnit.unit) +
      h .sink .src PUnit.unit +
      (∑ i : Fin m, ∑ j : Fin n, h (.row i) (.col j) PUnit.unit) +
      ((∑ j : Fin n, h (.col j) .sink PUnit.unit) +
        ∑ j : Fin n, h (.col j) .superSink PUnit.unit) := by
  rw [sum_intervalFlowVertex, sum_intervalFlowArrow_out_superSource,
    sum_intervalFlowArrow_out_src, sum_intervalFlowArrow_out_sink,
    sum_intervalFlowArrow_out_superSink]
  simp only [sum_intervalFlowArrow_out_row, sum_intervalFlowArrow_out_col, sum_add_distrib,
    add_zero]

private lemma sum_intervalFlowArrow_in_superSource {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : ∀ u, IntervalFlowArrow m n u .superSource → M) : (∑ u, ∑ e, h u e) = 0 := by
  simp [sum_intervalFlowVertex]

private lemma sum_intervalFlowArrow_in_row {m n : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin m)
    (h : ∀ u, IntervalFlowArrow m n u (.row i) → M) :
    (∑ u, ∑ e, h u e) = h .superSource PUnit.unit + h .src PUnit.unit := by
  simp [sum_intervalFlowVertex]

private lemma sum_intervalFlowArrow_in_col {m n : ℕ} {M : Type*} [AddCommMonoid M] (j : Fin n)
    (h : ∀ u, IntervalFlowArrow m n u (.col j) → M) :
    (∑ u, ∑ e, h u e) = ∑ i : Fin m, h (.row i) PUnit.unit := by
  simp [sum_intervalFlowVertex]

private lemma sum_intervalFlowArrow_in_superSink {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : ∀ u, IntervalFlowArrow m n u .superSink → M) :
    (∑ u, ∑ e, h u e) = h .src PUnit.unit + ∑ j : Fin n, h (.col j) PUnit.unit := by
  simp [sum_intervalFlowVertex]

private def intervalFlowCap {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    TauCeti.Assignment (IntervalFlowArrow m n) ℤ := fun ⦃u v⦄ e ↦
  match u, v, e with
  | .superSource, .row i, _ => (a i : ℤ)
  | .superSource, .sink, _ => ∑ j : Fin n, (c j : ℤ)
  | .src, .superSink, _ => ∑ i : Fin m, (a i : ℤ)
  | .src, .row i, _ => ((b i - a i : ℕ) : ℤ)
  | .sink, .src, _ => ((∑ i : Fin m, b i + ∑ j : Fin n, c j : ℕ) : ℤ)
  | .row _, .col _, _ => 1
  | .col j, .superSink, _ => (c j : ℤ)
  | .col j, .sink, _ => ((d j - c j : ℕ) : ℤ)

@[simp] private lemma intervalFlowCap_superSource_row {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (i : Fin m) :
    intervalFlowCap a b c d (x := .superSource) (y := .row i) PUnit.unit = (a i : ℤ) := rfl

@[simp] private lemma intervalFlowCap_superSource_sink {m n : ℕ} (a b : Fin m → ℕ)
    (c d : Fin n → ℕ) :
    intervalFlowCap a b c d (x := .superSource) (y := .sink) PUnit.unit =
      ∑ j : Fin n, (c j : ℤ) := rfl

@[simp] private lemma intervalFlowCap_src_superSink {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    intervalFlowCap a b c d (x := .src) (y := .superSink) PUnit.unit =
      ∑ i : Fin m, (a i : ℤ) := rfl

@[simp] private lemma intervalFlowCap_src_row {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (i : Fin m) :
    intervalFlowCap a b c d (x := .src) (y := .row i) PUnit.unit = ((b i - a i : ℕ) : ℤ) := rfl

@[simp] private lemma intervalFlowCap_sink_src {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    intervalFlowCap a b c d (x := .sink) (y := .src) PUnit.unit =
      ((∑ i : Fin m, b i + ∑ j : Fin n, c j : ℕ) : ℤ) := rfl

@[simp] private lemma intervalFlowCap_row_col {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (i : Fin m) (j : Fin n) :
    intervalFlowCap a b c d (x := .row i) (y := .col j) PUnit.unit = 1 := rfl

@[simp] private lemma intervalFlowCap_col_superSink {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (j : Fin n) :
    intervalFlowCap a b c d (x := .col j) (y := .superSink) PUnit.unit = (c j : ℤ) := rfl

@[simp] private lemma intervalFlowCap_col_sink {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (j : Fin n) :
    intervalFlowCap a b c d (x := .col j) (y := .sink) PUnit.unit = ((d j - c j : ℕ) : ℤ) := rfl

private lemma intervalFlowCap_nonneg {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    0 ≤ intervalFlowCap a b c d := by
  intro u v e; change 0 ≤ intervalFlowCap a b c d e
  cases u <;> cases v <;> cases e <;> dsimp only [intervalFlowCap] <;> positivity

private lemma sum_ite_row_notMem {m n : ℕ} (S : Finset (IntervalFlowVertex m n)) (w : Fin m → ℤ) :
    (∑ i : Fin m, if IntervalFlowVertex.row i ∉ S then w i else 0) =
      ∑ i ∈ (univ.filter fun i : Fin m ↦ IntervalFlowVertex.row i ∈ S)ᶜ, w i := by
  rw [← sum_filter]; congr 1; ext i; simp

private lemma sum_ite_col_mem {m n : ℕ} (S : Finset (IntervalFlowVertex m n)) (w : Fin n → ℤ) :
    (∑ j : Fin n, if IntervalFlowVertex.col j ∈ S then w j else 0) =
      ∑ j ∈ univ.filter fun j : Fin n ↦ IntervalFlowVertex.col j ∈ S, w j := by
  rw [← sum_filter]

private lemma arrowSum_intervalFlowCap_cut {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    {S : Finset (IntervalFlowVertex m n)} (hs : .superSource ∈ S) (ht : .superSink ∉ S) :
    let I' : Finset (Fin m) := univ.filter fun i : Fin m ↦ IntervalFlowVertex.row i ∈ S
    let J' : Finset (Fin n) := univ.filter fun j : Fin n ↦ IntervalFlowVertex.col j ∈ S
    TauCeti.arrowSum (intervalFlowCap a b c d) S Sᶜ =
      (∑ i ∈ I'ᶜ, (a i : ℤ)) +
      (if .sink ∉ S then ∑ j : Fin n, (c j : ℤ) else 0) +
      ((if .src ∈ S then ∑ i ∈ I'ᶜ, ((b i - a i : ℕ) : ℤ) else 0) +
        (if .src ∈ S then ∑ i : Fin m, (a i : ℤ) else 0)) +
      (if .sink ∈ S ∧ .src ∉ S then ((∑ i : Fin m, b i + ∑ j : Fin n, c j : ℕ) : ℤ) else 0) +
      (I'.card * J'ᶜ.card : ℤ) +
      ((if .sink ∉ S then ∑ j ∈ J', ((d j - c j : ℕ) : ℤ) else 0) +
        ∑ j ∈ J', (c j : ℤ)) := by
  dsimp only
  set I' : Finset (Fin m) := univ.filter fun i : Fin m ↦ IntervalFlowVertex.row i ∈ S
  set J' : Finset (Fin n) := univ.filter fun j : Fin n ↦ IntervalFlowVertex.col j ∈ S
  rw [TauCeti.arrowSum_eq_sum_ite, sum_sum_intervalFlowArrow]
  simp only [mem_compl, hs, ht, not_false_eq_true, true_and, and_true,
    intervalFlowCap_superSource_row, intervalFlowCap_superSource_sink,
    intervalFlowCap_src_row, intervalFlowCap_src_superSink, intervalFlowCap_sink_src,
    intervalFlowCap_row_col, intervalFlowCap_col_sink, intervalFlowCap_col_superSink]
  have hsrc_part :
      (∑ i : Fin m,
          if IntervalFlowVertex.src ∈ S ∧ IntervalFlowVertex.row i ∉ S
            then ((b i - a i : ℕ) : ℤ) else 0) =
        if IntervalFlowVertex.src ∈ S then ∑ i ∈ I'ᶜ, ((b i - a i : ℕ) : ℤ) else 0 := by
    by_cases hsrc : IntervalFlowVertex.src ∈ S
    · simp only [hsrc, true_and, ↓reduceIte]
      exact sum_ite_row_notMem S _
    · simp [hsrc]
  have hmid :
      (∑ i : Fin m, ∑ j : Fin n,
          if IntervalFlowVertex.row i ∈ S ∧ IntervalFlowVertex.col j ∉ S then (1 : ℤ) else 0) =
        (I'.card * J'ᶜ.card : ℤ) := by
    have hinner (i : Fin m) :
        (∑ j : Fin n,
          if IntervalFlowVertex.row i ∈ S ∧ IntervalFlowVertex.col j ∉ S then (1 : ℤ) else 0) =
          if i ∈ I' then (J'ᶜ.card : ℤ) else 0 := by
      by_cases hi : IntervalFlowVertex.row i ∈ S
      · have hi' : i ∈ I' := by simp [I', hi]
        simp only [hi, hi', true_and, ↓reduceIte, ← sum_filter]
        have hcol : (univ.filter fun j : Fin n ↦ IntervalFlowVertex.col j ∉ S) = J'ᶜ := by
          ext j; simp [J']
        rw [hcol, sum_const, nsmul_eq_mul, mul_one]
      · have hi' : i ∉ I' := by simp [I', hi]
        simp [hi, hi']
    simp_rw [hinner, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hsink_part :
      (∑ j : Fin n,
          if IntervalFlowVertex.col j ∈ S ∧ IntervalFlowVertex.sink ∉ S
            then ((d j - c j : ℕ) : ℤ) else 0) =
        if IntervalFlowVertex.sink ∉ S then ∑ j ∈ J', ((d j - c j : ℕ) : ℤ) else 0 := by
    by_cases hsink : IntervalFlowVertex.sink ∈ S
    · simp [hsink]
    · simp only [hsink, not_false_eq_true, and_true, ↓reduceIte]
      exact sum_ite_col_mem S _
  rw [sum_ite_row_notMem, hsrc_part, hmid, hsink_part, sum_ite_col_mem]

private lemma intervalFlow_cut_lower_bound {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (hcb : ∀ J : Finset (Fin n), ∑ j ∈ J, c j ≤ ∑ i, min (b i) J.card)
    (had : ∀ I : Finset (Fin m), ∑ i ∈ I, a i ≤ ∑ j, min (d j) I.card)
    {S : Finset (IntervalFlowVertex m n)} (hs : .superSource ∈ S) (ht : .superSink ∉ S) :
    (∑ i : Fin m, (a i : ℤ)) + ∑ j : Fin n, (c j : ℤ) ≤
      TauCeti.arrowSum (intervalFlowCap a b c d) S Sᶜ := by
  rw [arrowSum_intervalFlowCap_cut a b c d hs ht]
  set I' : Finset (Fin m) := univ.filter fun i : Fin m ↦ IntervalFlowVertex.row i ∈ S
  set J' : Finset (Fin n) := univ.filter fun j : Fin n ↦ IntervalFlowVertex.col j ∈ S
  by_cases hsrc : IntervalFlowVertex.src ∈ S <;> by_cases hsink : IntervalFlowVertex.sink ∈ S
  · simp only [hsrc, hsink, not_true_eq_false, and_false, ↓reduceIte, add_zero, zero_add]
    have hab_sum : (∑ i ∈ I'ᶜ, (a i : ℤ)) + ∑ i ∈ I'ᶜ, ((b i - a i : ℕ) : ℤ) =
        ∑ i ∈ I'ᶜ, (b i : ℤ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have hi := hab i; omega
    have hJ : ∑ j ∈ J'ᶜ, c j ≤ ∑ i ∈ I'ᶜ, b i + I'.card * J'ᶜ.card := by
      calc ∑ j ∈ J'ᶜ, c j
          ≤ ∑ i : Fin m, min (b i) J'ᶜ.card := hcb J'ᶜ
        _ = ∑ i ∈ I', min (b i) J'ᶜ.card + ∑ i ∈ I'ᶜ, min (b i) J'ᶜ.card :=
            (sum_add_sum_compl I' _).symm
        _ ≤ I'.card * J'ᶜ.card + ∑ i ∈ I'ᶜ, b i := by
            refine add_le_add ?_ (sum_le_sum fun i _ ↦ min_le_left _ _)
            calc ∑ i ∈ I', min (b i) J'ᶜ.card
                ≤ ∑ _i ∈ I', J'ᶜ.card := sum_le_sum fun _ _ ↦ min_le_right _ _
              _ = I'.card * J'ᶜ.card := by simp
        _ = ∑ i ∈ I'ᶜ, b i + I'.card * J'ᶜ.card := add_comm _ _
    have hJZ : (∑ j ∈ J'ᶜ, (c j : ℤ)) ≤ (∑ i ∈ I'ᶜ, (b i : ℤ)) + (I'.card * J'ᶜ.card : ℤ) := by
      exact_mod_cast hJ
    have hc_split := (sum_add_sum_compl J' (fun j ↦ (c j : ℤ))).symm
    omega
  · simp only [hsrc, hsink, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
      add_zero]
    have h1 : 0 ≤ ∑ i ∈ I'ᶜ, (a i : ℤ) := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have h2 : 0 ≤ ∑ i ∈ I'ᶜ, ((b i - a i : ℕ) : ℤ) := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have h3 : 0 ≤ (I'.card * J'ᶜ.card : ℤ) := by positivity
    have h4 : 0 ≤ ∑ j ∈ J', ((d j - c j : ℕ) : ℤ) := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have h5 : 0 ≤ ∑ j ∈ J', (c j : ℤ) := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    omega
  · simp only [hsrc, hsink, not_false_eq_true, not_true_eq_false, and_self, ↓reduceIte, add_zero]
    have hab_le : (∑ i : Fin m, (a i : ℤ)) ≤ ∑ i : Fin m, (b i : ℤ) :=
      sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hab i)
    have hM : ((∑ i : Fin m, b i + ∑ j : Fin n, c j : ℕ) : ℤ) =
        (∑ i : Fin m, (b i : ℤ)) + ∑ j : Fin n, (c j : ℤ) := by
      simp [Nat.cast_sum]
    have h1 : 0 ≤ ∑ i ∈ I'ᶜ, (a i : ℤ) := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have h2 : 0 ≤ (I'.card * J'ᶜ.card : ℤ) := by positivity
    have h3 : 0 ≤ ∑ j ∈ J', (c j : ℤ) := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    omega
  · simp only [hsrc, hsink, not_false_eq_true, false_and, ↓reduceIte, add_zero]
    have hcd_sum : (∑ j ∈ J', ((d j - c j : ℕ) : ℤ)) + ∑ j ∈ J', (c j : ℤ) =
        ∑ j ∈ J', (d j : ℤ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      have hj := hcd j
      omega
    have hI : ∑ i ∈ I', a i ≤ ∑ j ∈ J', d j + I'.card * J'ᶜ.card := by
      calc ∑ i ∈ I', a i
          ≤ ∑ j : Fin n, min (d j) I'.card := had I'
        _ = ∑ j ∈ J', min (d j) I'.card + ∑ j ∈ J'ᶜ, min (d j) I'.card :=
            (sum_add_sum_compl J' _).symm
        _ ≤ ∑ j ∈ J', d j + I'.card * J'ᶜ.card := by
            refine add_le_add (sum_le_sum fun j _ ↦ min_le_left _ _) ?_
            calc ∑ j ∈ J'ᶜ, min (d j) I'.card
                ≤ ∑ _j ∈ J'ᶜ, I'.card := sum_le_sum fun _ _ ↦ min_le_right _ _
              _ = I'.card * J'ᶜ.card := by simp [mul_comm]
    have hIZ : (∑ i ∈ I', (a i : ℤ)) ≤ (∑ j ∈ J', (d j : ℤ)) + (I'.card * J'ᶜ.card : ℤ) := by
      exact_mod_cast hI
    have ha_split := (sum_add_sum_compl I' (fun i ↦ (a i : ℤ))).symm
    omega

private lemma exists_zeroOneMatrix_of_intervalFlow {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (f : TauCeti.Flow (intervalFlowCap a b c d) .superSource .superSink)
    (hval : f.val = (∑ i : Fin m, (a i : ℤ)) + ∑ j : Fin n, (c j : ℤ)) :
    ∃ A : Matrix (Fin m) (Fin n) ℕ,
      A.IsZeroOneValued ∧
        (∀ i : Fin m, a i ≤ A.rowSum i ∧ A.rowSum i ≤ b i) ∧
        (∀ j : Fin n, c j ≤ A.colSum j ∧ A.colSum j ≤ d j) := by
  have hsrc_sum : (∑ i : Fin m, f.toFun (x := .superSource) (y := .row i) .unit) +
      f.toFun (x := .superSource) (y := .sink) .unit =
      (∑ i : Fin m, (a i : ℤ)) + ∑ j : Fin n, (c j : ℤ) := by
    have hex := f.excessAt_source
    rw [TauCeti.excessAt_def, sum_intervalFlowArrow_in_superSource,
      sum_intervalFlowArrow_out_superSource, zero_sub, hval] at hex
    exact neg_inj.mp hex
  have hsrc_row_le (i : Fin m) : f.toFun (x := .superSource) (y := .row i) .unit ≤ (a i : ℤ) :=
    f.le_upper (x := .superSource) (y := .row i) .unit
  have hsrc_sink_le : f.toFun (x := .superSource) (y := .sink) .unit ≤ ∑ j : Fin n, (c j : ℤ) :=
    f.le_upper (x := .superSource) (y := .sink) .unit
  have hsrc_rows_sum_le :
      ∑ i : Fin m, f.toFun (x := .superSource) (y := .row i) .unit ≤ ∑ i : Fin m, (a i : ℤ) :=
    sum_le_sum fun i _ ↦ hsrc_row_le i
  have hsrc_rows_eq :
      ∑ i : Fin m, f.toFun (x := .superSource) (y := .row i) .unit = ∑ i : Fin m, (a i : ℤ) := by
    omega
  have hsrc_row_eq (i : Fin m) : f.toFun (x := .superSource) (y := .row i) .unit = (a i : ℤ) :=
    (sum_eq_sum_iff_of_le fun i' _ ↦ hsrc_row_le i').mp hsrc_rows_eq i (mem_univ i)
  have hsink_sum : f.toFun (x := .src) (y := .superSink) .unit +
      ∑ j : Fin n, f.toFun (x := .col j) (y := .superSink) .unit =
      (∑ i : Fin m, (a i : ℤ)) + ∑ j : Fin n, (c j : ℤ) := by
    have hex := hval
    rw [TauCeti.BoundedFlow.val_def, TauCeti.excessAt_def,
      sum_intervalFlowArrow_in_superSink, sum_intervalFlowArrow_out_superSink, sub_zero] at hex
    exact hex
  have hsrc_ss_le : f.toFun (x := .src) (y := .superSink) .unit ≤ ∑ i : Fin m, (a i : ℤ) :=
    f.le_upper (x := .src) (y := .superSink) .unit
  have hcol_ss_le (j : Fin n) : f.toFun (x := .col j) (y := .superSink) .unit ≤ (c j : ℤ) :=
    f.le_upper (x := .col j) (y := .superSink) .unit
  have hcols_ss_sum_le :
      ∑ j : Fin n, f.toFun (x := .col j) (y := .superSink) .unit ≤ ∑ j : Fin n, (c j : ℤ) :=
    sum_le_sum fun j _ ↦ hcol_ss_le j
  have hcols_ss_eq :
      ∑ j : Fin n, f.toFun (x := .col j) (y := .superSink) .unit = ∑ j : Fin n, (c j : ℤ) := by
    omega
  have hcol_ss_eq (j : Fin n) : f.toFun (x := .col j) (y := .superSink) .unit = (c j : ℤ) :=
    (sum_eq_sum_iff_of_le fun j' _ ↦ hcol_ss_le j').mp hcols_ss_eq j (mem_univ j)
  let A : Matrix (Fin m) (Fin n) ℕ :=
    Matrix.of fun i j ↦ (f.toFun (x := .row i) (y := .col j) .unit).toNat
  have hA_cast (i : Fin m) (j : Fin n) :
      (A i j : ℤ) = f.toFun (x := .row i) (y := .col j) .unit :=
    Int.toNat_of_nonneg (f.nonneg (x := .row i) (y := .col j) .unit)
  refine ⟨A, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hlo := f.nonneg (x := .row i) (y := .col j) .unit
    have hhi : f.toFun (x := .row i) (y := .col j) .unit ≤ 1 :=
      f.le_upper (x := .row i) (y := .col j) .unit
    have hc := hA_cast i j
    omega
  · have hcons := f.conserve (.row i) (by simp) (by simp)
    rw [TauCeti.excessAt_def, sum_intervalFlowArrow_in_row,
      sum_intervalFlowArrow_out_row] at hcons
    have hrowZ : (A.rowSum i : ℤ) = ∑ j : Fin n, f.toFun (x := .row i) (y := .col j) .unit := by
      rw [Matrix.rowSum_apply, Nat.cast_sum]
      exact sum_congr rfl fun j _ ↦ hA_cast i j
    have hlo := f.nonneg (x := .src) (y := .row i) .unit
    have hhi : f.toFun (x := .src) (y := .row i) .unit ≤ ((b i - a i : ℕ) : ℤ) :=
      f.le_upper (x := .src) (y := .row i) .unit
    have hab_i := hab i
    have hsr := hsrc_row_eq i
    omega
  · have hcons := f.conserve (.col j) (by simp) (by simp)
    rw [TauCeti.excessAt_def, sum_intervalFlowArrow_in_col,
      sum_intervalFlowArrow_out_col] at hcons
    have hcolZ : (A.colSum j : ℤ) = ∑ i : Fin m, f.toFun (x := .row i) (y := .col j) .unit := by
      rw [Matrix.colSum_apply, Nat.cast_sum]
      exact sum_congr rfl fun i _ ↦ hA_cast i j
    have hlo := f.nonneg (x := .col j) (y := .sink) .unit
    have hhi : f.toFun (x := .col j) (y := .sink) .unit ≤ ((d j - c j : ℕ) : ℤ) :=
      f.le_upper (x := .col j) (y := .sink) .unit
    have hcd_j := hcd j
    have hcs := hcol_ss_eq j
    omega

/-- **Garg--Goel--Tripathi Interval Bigraphic Theorem (subset-sum form)**:
assuming `a i ≤ b i` for all `i` and `c j ≤ d j` for all `j`, the degree-interval tuple
`(a, b; c, d)` is interval-bigraphic if and only if
`∑ j ∈ J, c j ≤ ∑ i, min (b i) J.card` for every `J : Finset (Fin n)` and
`∑ i ∈ I, a i ≤ ∑ j, min (d j) I.card` for every `I : Finset (Fin m)`. -/
theorem isIntervalBigraphic_iff_forall_subset {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j) :
    IsIntervalBigraphic a b c d ↔
      (∀ J : Finset (Fin n), ∑ j ∈ J, c j ≤ ∑ i, min (b i) J.card) ∧
        (∀ I : Finset (Fin m), ∑ i ∈ I, a i ≤ ∑ j, min (d j) I.card) := by
  constructor
  · intro h
    exact ⟨h.sum_le_sum_min_right, h.sum_le_sum_min_left⟩
  · rintro ⟨hcb, had⟩
    rw [isIntervalBigraphic_iff_exists_isZeroOneValued]
    obtain ⟨f, S, hs, ht, hfS⟩ := TauCeti.Flow.exists_val_eq_arrowSum
      (show (IntervalFlowVertex.superSource : IntervalFlowVertex m n) ≠ .superSink by simp)
      (intervalFlowCap_nonneg a b c d)
    have hval_le : f.val ≤ (∑ i : Fin m, (a i : ℤ)) + ∑ j : Fin n, (c j : ℤ) := by
      have hcut := f.val_le_arrowSum (S := {.superSource}) (by simp) (by simp)
      rw [arrowSum_intervalFlowCap_cut a b c d (by simp) (by simp)] at hcut
      have hIempty :
          (univ.filter fun i : Fin m ↦
            IntervalFlowVertex.row i ∈ ({.superSource} : Finset (IntervalFlowVertex m n))) = ∅ := by
        ext i
        simp
      have hJempty :
          (univ.filter fun j : Fin n ↦
            IntervalFlowVertex.col j ∈ ({.superSource} : Finset (IntervalFlowVertex m n))) = ∅ := by
        ext j
        simp
      simpa [hIempty, hJempty] using hcut
    have hval_ge : (∑ i : Fin m, (a i : ℤ)) + ∑ j : Fin n, (c j : ℤ) ≤ f.val := by
      rw [hfS]
      exact intervalFlow_cut_lower_bound hab hcd hcb had hs ht
    exact exists_zeroOneMatrix_of_intervalFlow hab hcd f (le_antisymm hval_le hval_ge)

private lemma forall_subset_sum_le_sum_min_iff_prefixSum_descendingSort {m n : ℕ}
    (u : Fin n → ℕ) (v : Fin m → ℕ) :
    (∀ J : Finset (Fin n), ∑ j ∈ J, u j ≤ ∑ i : Fin m, min (v i) J.card) ↔
      ∀ t ≤ n, TauCeti.prefixSum t (Tuple.descendingSort u) ≤ ∑ i : Fin m, min (v i) t := by
  constructor
  · intro h t ht
    let emb : Fin t ↪ Fin n := (Fin.castLEEmb ht).trans (Tuple.sortDesc u).toEmbedding
    let J : Finset (Fin n) := univ.map emb
    have hcard : J.card = t := by simp [J]
    have hsumJ : ∑ j ∈ J, u j = TauCeti.prefixSum t (Tuple.descendingSort u) := by
      rw [TauCeti.prefixSum_eq_sum_castLE ht, sum_map]
      refine sum_congr rfl fun k _ ↦ ?_
      simp [emb, Tuple.descendingSort_apply]
    simpa only [hsumJ, hcard] using h J
  · intro h J
    have hcard : J.card ≤ n := by simpa using card_le_univ J
    exact (Tuple.sum_finset_le_prefixSum_descendingSort u J).trans (h J.card hcard)

/-- **Garg--Goel--Tripathi Interval Bigraphic Theorem (descending-rearrangement prefix-sum form)**:
assuming `a i ≤ b i` and `c j ≤ d j`, `(a, b; c, d)` is interval-bigraphic if and only if all
prefix sums of `c ∘ Tuple.sortDesc c` and `a ∘ Tuple.sortDesc a` are bounded by the corresponding
conjugate sums of `b` and `d`. -/
theorem isIntervalBigraphic_iff_prefixSum_sortDesc_le_sum_min {m n : ℕ}
    {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j) :
    IsIntervalBigraphic a b c d ↔
      (∀ t, 1 ≤ t → t ≤ n →
          TauCeti.prefixSum t (c ∘ Tuple.sortDesc c) ≤ ∑ i, min (b i) t) ∧
        (∀ s, 1 ≤ s → s ≤ m →
          TauCeti.prefixSum s (a ∘ Tuple.sortDesc a) ≤ ∑ j, min (d j) s) := by
  rw [isIntervalBigraphic_iff_forall_subset hab hcd,
    forall_subset_sum_le_sum_min_iff_prefixSum_descendingSort c b,
    forall_subset_sum_le_sum_min_iff_prefixSum_descendingSort a d,
    Tuple.descendingSort_def, Tuple.descendingSort_def]
  refine and_congr ⟨fun h t _ htn ↦ h t htn, fun h t htn ↦ ?_⟩
    ⟨fun h s _ hsm ↦ h s hsm, fun h s hsm ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · exact h t htpos htn
  · rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp
    · exact h s hspos hsm

/-- **Garg--Goel--Tripathi Interval Bigraphic Theorem (antitone prefix-sum form)**:
assuming `a i ≤ b i`, `c j ≤ d j`, `Antitone a`, and `Antitone c`, `(a, b; c, d)` is
interval-bigraphic if and only if `TauCeti.prefixSum t c ≤ ∑ i, min (b i) t` for all `t ≤ n` and
`TauCeti.prefixSum s a ≤ ∑ j, min (d j) s` for all `s ≤ m`. -/
theorem isIntervalBigraphic_iff_prefixSum_le_sum_min {m n : ℕ}
    {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (ha : Antitone a) (hc : Antitone c) :
    IsIntervalBigraphic a b c d ↔
      (∀ t ≤ n, TauCeti.prefixSum t c ≤ ∑ i, min (b i) t) ∧
        (∀ s ≤ m, TauCeti.prefixSum s a ≤ ∑ j, min (d j) s) := by
  rw [isIntervalBigraphic_iff_forall_subset hab hcd,
    forall_subset_sum_le_sum_min_iff_prefixSum_descendingSort c b,
    forall_subset_sum_le_sum_min_iff_prefixSum_descendingSort a d,
    Tuple.descendingSort_eq_self_iff_antitone.mpr hc,
    Tuple.descendingSort_eq_self_iff_antitone.mpr ha]

/-- **Garg--Goel--Tripathi Interval Bigraphic Theorem (positive-length prefix-sum form)**:
assuming `a i ≤ b i`, `c j ≤ d j`, `Antitone a`, and `Antitone c`, `(a, b; c, d)` is
interval-bigraphic if and only if `TauCeti.prefixSum t c ≤ ∑ i, min (b i) t` for all `1 ≤ t ≤ n`
and `TauCeti.prefixSum s a ≤ ∑ j, min (d j) s` for all `1 ≤ s ≤ m`. -/
theorem isIntervalBigraphic_iff_forall_Icc_sum_le_sum_min {m n : ℕ}
    {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (ha : Antitone a) (hc : Antitone c) :
    IsIntervalBigraphic a b c d ↔
      (∀ t, 1 ≤ t → t ≤ n → TauCeti.prefixSum t c ≤ ∑ i, min (b i) t) ∧
        (∀ s, 1 ≤ s → s ≤ m → TauCeti.prefixSum s a ≤ ∑ j, min (d j) s) := by
  rw [isIntervalBigraphic_iff_prefixSum_le_sum_min hab hcd ha hc]
  refine and_congr ⟨fun h t _ htn ↦ h t htn, fun h t htn ↦ ?_⟩
    ⟨fun h s _ hsm ↦ h s hsm, fun h s hsm ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · exact h t htpos htn
  · rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp
    · exact h s hspos hsm

/-- **Exact bigraphic specialization of Garg--Goel--Tripathi**:
`(p, q)` is bigraphic if and only if both one-sided subset-sum conjugate inequalities hold (with
the sum balance `∑ i, p i = ∑ j, q j` forced automatically). -/
theorem isBigraphic_iff_forall_subset_left_and_right {m n : ℕ}
    (p : Fin m → ℕ) (q : Fin n → ℕ) :
    IsBigraphic p q ↔
      (∀ J : Finset (Fin n), ∑ j ∈ J, q j ≤ ∑ i, min (p i) J.card) ∧
        (∀ I : Finset (Fin m), ∑ i ∈ I, p i ≤ ∑ j, min (q j) I.card) := by
  rw [← isIntervalBigraphic_self_iff,
    isIntervalBigraphic_iff_forall_subset (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)]

end AuxiliaryFlowNetwork

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

-- Non-degenerate positive witness on `Fin 2 × Fin 2` with strictly proper intervals and unequal
-- lower sums (`3 ≠ 2`).
example :
    ∃ (a b c d : Fin 2 → ℕ),
      Antitone a ∧ Antitone c ∧
        (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧
        (∀ i, a i < b i) ∧ (∀ j, c j < d j) ∧
        (∑ i, a i ≠ ∑ j, c j) ∧ IsIntervalBigraphic a b c d := by
  let a : Fin 2 → ℕ := ![2, 1]
  let b : Fin 2 → ℕ := ![3, 2]
  let c : Fin 2 → ℕ := ![1, 1]
  let d : Fin 2 → ℕ := ![2, 2]
  have ha : Antitone a := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have hc : Antitone c := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [c]
  have hab_lt : ∀ i, a i < b i := fun i ↦ by fin_cases i <;> simp [a, b]
  have hcd_lt : ∀ j, c j < d j := fun j ↦ by fin_cases j <;> simp [c, d]
  have hab : ∀ i, a i ≤ b i := fun i ↦ (hab_lt i).le
  have hcd : ∀ j, c j ≤ d j := fun j ↦ (hcd_lt j).le
  refine ⟨a, b, c, d, ha, hc, hab, hcd, hab_lt, hcd_lt,
    by simp [a, c, Fin.sum_univ_two], ?_⟩
  rw [isIntervalBigraphic_iff_prefixSum_le_sum_min hab hcd ha hc]
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · interval_cases t <;>
      simp [b, c, TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]
  · interval_cases s <;>
      simp [a, d, TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]

-- Positive witness on `Fin 2 × Fin 3` with unequal lower sums (`4 ≠ 3`) and upper bounds
-- exceeding opposite part sizes (`b 0 = 4 > 3` and `d 0 = 3 > 2`).
example :
    let a : Fin 2 → ℕ := ![2, 2]
    let b : Fin 2 → ℕ := ![4, 2]
    let c : Fin 3 → ℕ := ![2, 1, 0]
    let d : Fin 3 → ℕ := ![3, 2, 1]
    Antitone a ∧ Antitone c ∧
      (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧
      3 < b 0 ∧ 2 < d 0 ∧ (∑ i, a i ≠ ∑ j, c j) ∧ IsIntervalBigraphic a b c d := by
  dsimp only
  have ha : Antitone (![2, 2] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc : Antitone (![2, 1, 0] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hab : ∀ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i ≤ (![4, 2] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> simp
  have hcd : ∀ j : Fin 3, (![2, 1, 0] : Fin 3 → ℕ) j ≤ (![3, 2, 1] : Fin 3 → ℕ) j := fun j ↦ by
    fin_cases j <;> simp
  refine ⟨ha, hc, hab, hcd, by simp, by simp,
    by simp [Fin.sum_univ_two, Fin.sum_univ_three], ?_⟩
  rw [isIntervalBigraphic_iff_prefixSum_le_sum_min hab hcd ha hc]
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · interval_cases t <;>
      simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two, Fin.sum_univ_three]
  · interval_cases s <;>
      simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two, Fin.sum_univ_three]

-- Sharp negative witness on `Fin 2 × Fin 2` isolating failure at the single `t = 1` prefix bound.
example :
    let a : Fin 2 → ℕ := ![1, 0]
    let b : Fin 2 → ℕ := ![2, 0]
    let c : Fin 2 → ℕ := ![2, 0]
    let d : Fin 2 → ℕ := ![2, 2]
    Antitone a ∧ Antitone c ∧
      (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧
      (∀ i, b i ≤ 2) ∧ (∀ j, d j ≤ 2) ∧
      (∀ s ≤ 2, TauCeti.prefixSum s a ≤ ∑ j, min (d j) s) ∧
      (TauCeti.prefixSum 2 c ≤ ∑ i, min (b i) 2) ∧
      ¬ (TauCeti.prefixSum 1 c ≤ ∑ i, min (b i) 1) ∧
      ¬ IsIntervalBigraphic a b c d := by
  dsimp only
  have ha : Antitone (![1, 0] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc : Antitone (![2, 0] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hab : ∀ i : Fin 2, (![1, 0] : Fin 2 → ℕ) i ≤ (![2, 0] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> simp
  have hcd : ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≤ (![2, 2] : Fin 2 → ℕ) j := fun j ↦ by
    fin_cases j <;> simp
  have ht1 : ¬ (TauCeti.prefixSum 1 (![2, 0] : Fin 2 → ℕ) ≤
      ∑ i : Fin 2, min ((![2, 0] : Fin 2 → ℕ) i) 1) := by
    simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]
  refine ⟨ha, hc, hab, hcd, fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp,
    fun s hs ↦ ?_, ?_, ht1, ?_⟩
  · interval_cases s <;>
      simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]
  · simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]
  · rw [isIntervalBigraphic_iff_prefixSum_le_sum_min hab hcd ha hc]
    intro h
    exact ht1 (h.1 1 (by omega))

end Witnesses

end PaperLib.SimpleGraph
