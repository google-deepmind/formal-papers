module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Petersen Graphs, Dihedral Symmetries, and Closed-Form Distances

This module constructs the generalized Petersen graph `SimpleGraph.generalizedPetersenGraph n k`
on `ZMod n ⊕ ZMod n` (with outer-rim vertices `.inl i` and inner-star vertices `.inr i`) and
develops its foundational structural, symmetry, and metric theory:

1. **Construction, adjacency API, and modular neighbor distinctness**:
   `SimpleGraph.generalizedPetersenGraph`, `@[simp, grind =]` adjacency characterizations on outer,
   inner, and spoke pairs, decidability of adjacency, the rational parameter equivalence
   `SimpleGraph.two_mul_lt_iff_cast_lt_half`, modular neighbor distinctness on `ZMod n`, and
   explicit edge constructors (`SimpleGraph.generalizedPetersenGraph_adj_outer_add`,
   `SimpleGraph.generalizedPetersenGraph_adj_outer_sub`,
   `SimpleGraph.generalizedPetersenGraph_adj_inner_add`,
   `SimpleGraph.generalizedPetersenGraph_adj_inner_sub`,
   `SimpleGraph.generalizedPetersenGraph_adj_spoke`).
2. **Vertex count, connectedness, cubic regularity, and base distances**:
   vertex cardinality `SimpleGraph.card_generalizedPetersenVertex` (`2 * n` for `1 ≤ n`),
   connectedness `SimpleGraph.connected_generalizedPetersenGraph` (`1 ≤ n`), explicit
   `neighborSet` formulas and `ncard = 3` (`SimpleGraph.neighborSet_generalizedPetersenGraph_inl`,
   `SimpleGraph.neighborSet_generalizedPetersenGraph_inr`,
   `SimpleGraph.ncard_neighborSet_generalizedPetersenGraph`), cubic regularity
   `SimpleGraph.isRegularOfDegree_generalizedPetersenGraph`, base distances
   `SimpleGraph.dist_generalizedPetersenGraph_spoke`,
   `SimpleGraph.dist_generalizedPetersenGraph_inl_inr_one`,
   `SimpleGraph.dist_generalizedPetersenGraph_inl_inr_neg_k`, and the diameter lower bound
   `SimpleGraph.two_le_diam_generalizedPetersenGraph`.
3. **Dihedral automorphisms and distance-`1` / distance-`2` orbit reductions**:
   cyclic shifts `SimpleGraph.gpShift`, reflection `SimpleGraph.gpReflect`, dihedral involutive
   swaps `SimpleGraph.gpDihedralSwap`, adjacent-pair orbit classification
   `SimpleGraph.gp_adj_orbits`, and distance-`2` pair orbit classification
   `SimpleGraph.gp_dist_eq_two_orbits`.
4. **Closed-form shortest-path distances in the quadratic regime**
   **(`2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`)**:
   step-cost functions `SimpleGraph.gpStepCost`, `SimpleGraph.gpMixedDist`, and
   `SimpleGraph.gpPureInnerDist`, exact closed-form distance formulas
   `SimpleGraph.dist_generalizedPetersenGraph_inl_zero_inl`,
   `SimpleGraph.dist_generalizedPetersenGraph_inl_zero_inr`,
   `SimpleGraph.dist_generalizedPetersenGraph_inr_zero_inl`, and
   `SimpleGraph.dist_generalizedPetersenGraph_inr_zero_inr` (with shifted variants), and exact
   diameter evaluations `SimpleGraph.diam_generalizedPetersenGraph_five_two` (`GP(5, 2)`) and
   `SimpleGraph.diam_generalizedPetersenGraph_six_two` (`GP(6, 2)`).

## Main declarations

- `SimpleGraph.generalizedPetersenGraph`, `SimpleGraph.generalizedPetersenGraph_adj_def`,
  `SimpleGraph.generalizedPetersenGraph_adj_inl_inl`,
  `SimpleGraph.generalizedPetersenGraph_adj_inr_inr`,
  `SimpleGraph.generalizedPetersenGraph_adj_inl_inr`,
  `SimpleGraph.generalizedPetersenGraph_adj_inr_inl`,
  `SimpleGraph.two_mul_lt_iff_cast_lt_half`
- `SimpleGraph.zmod_one_ne_zero`, `SimpleGraph.zmod_two_ne_zero`,
  `SimpleGraph.zmod_add_one_ne_self`, `SimpleGraph.zmod_sub_one_ne_self`,
  `SimpleGraph.zmod_add_one_ne_sub_one`, `SimpleGraph.zmod_natCast_ne_zero`,
  `SimpleGraph.zmod_two_mul_natCast_ne_zero`, `SimpleGraph.zmod_add_natCast_ne_self`,
  `SimpleGraph.zmod_sub_natCast_ne_self`, `SimpleGraph.zmod_add_natCast_ne_sub_natCast`
- `SimpleGraph.generalizedPetersenGraph_adj_outer_add`,
  `SimpleGraph.generalizedPetersenGraph_adj_outer_sub`,
  `SimpleGraph.generalizedPetersenGraph_adj_inner_add`,
  `SimpleGraph.generalizedPetersenGraph_adj_inner_sub`,
  `SimpleGraph.generalizedPetersenGraph_adj_spoke`
- `SimpleGraph.card_generalizedPetersenVertex`,
  `SimpleGraph.connected_generalizedPetersenGraph`,
  `SimpleGraph.neighborSet_generalizedPetersenGraph_inl`,
  `SimpleGraph.neighborSet_generalizedPetersenGraph_inr`,
  `SimpleGraph.ncard_neighborSet_generalizedPetersenGraph`,
  `SimpleGraph.isRegularOfDegree_generalizedPetersenGraph`,
  `SimpleGraph.dist_generalizedPetersenGraph_spoke`,
  `SimpleGraph.dist_generalizedPetersenGraph_spoke_symm`,
  `SimpleGraph.dist_generalizedPetersenGraph_inl_inr_one`,
  `SimpleGraph.dist_generalizedPetersenGraph_inl_inr_neg_k`,
  `SimpleGraph.two_le_diam_generalizedPetersenGraph`
- `SimpleGraph.gpShift`, `SimpleGraph.gpReflect`, `SimpleGraph.gpDihedralSwap`,
  `SimpleGraph.gp_adj_orbits`, `SimpleGraph.gp_dist_eq_two_orbits`
- `SimpleGraph.gpStepCost`, `SimpleGraph.gpMixedDist`, `SimpleGraph.gpPureInnerDist`,
  `SimpleGraph.dist_generalizedPetersenGraph_inl_zero_inl`,
  `SimpleGraph.dist_generalizedPetersenGraph_inl_zero_inr`,
  `SimpleGraph.dist_generalizedPetersenGraph_inr_zero_inl`,
  `SimpleGraph.dist_generalizedPetersenGraph_inr_zero_inr`,
  `SimpleGraph.dist_generalizedPetersenGraph_inl_add_inl`,
  `SimpleGraph.dist_generalizedPetersenGraph_inl_add_inr`,
  `SimpleGraph.dist_generalizedPetersenGraph_inr_add_inl`,
  `SimpleGraph.dist_generalizedPetersenGraph_inr_add_inr`,
  `SimpleGraph.diam_generalizedPetersenGraph_five_two`,
  `SimpleGraph.diam_generalizedPetersenGraph_six_two`

## References

* Gang Ma, Jianfeng Wang, Sandi Klavžar, *On $\{1,2\}$-distance-balancedness of generalized
  Petersen graphs*, arXiv:2407.02635 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition, Adjacency API, and Neighbor Distinctness -/

section DefinitionAndAdjacency

/-- The **generalized Petersen graph** $\mathrm{GP}(n, k)$ on `ZMod n ⊕ ZMod n`, where `.inl i`
represents the $i$-th outer-rim vertex $u_i$ and `.inr i` represents the $i$-th inner-star
vertex $v_i$. Outer vertices `.inl i` and `.inl j` are adjacent iff `i ≠ j` and `j = i + 1` or
`i = j + 1`; inner vertices `.inr i` and `.inr j` are adjacent iff `i ≠ j` and `j = i + k` or
`i = j + k`; and `.inl i` is adjacent to `.inr j` iff `i = j`. -/
def generalizedPetersenGraph (n k : ℕ) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
    | .inr i, .inr j => i ≠ j ∧ (j = i + (k : ZMod n) ∨ i = j + (k : ZMod n))
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (i | i) h <;> exact h.1 rfl⟩

/-- Defining characterization of adjacency in `SimpleGraph.generalizedPetersenGraph`. -/
theorem generalizedPetersenGraph_adj_def (n k : ℕ) (x y : ZMod n ⊕ ZMod n) :
    (generalizedPetersenGraph n k).Adj x y ↔
      match x, y with
      | .inl i, .inl j => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
      | .inr i, .inr j => i ≠ j ∧ (j = i + (k : ZMod n) ∨ i = j + (k : ZMod n))
      | .inl i, .inr j => i = j
      | .inr i, .inl j => i = j :=
  Iff.rfl

@[simp, grind =]
theorem generalizedPetersenGraph_adj_inl_inl {n k : ℕ} (i j : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inl i) (.inl j) ↔
      i ≠ j ∧ (j = i + 1 ∨ i = j + 1) :=
  Iff.rfl

@[simp, grind =]
theorem generalizedPetersenGraph_adj_inr_inr {n k : ℕ} (i j : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inr i) (.inr j) ↔
      i ≠ j ∧ (j = i + (k : ZMod n) ∨ i = j + (k : ZMod n)) :=
  Iff.rfl

@[simp, grind =]
theorem generalizedPetersenGraph_adj_inl_inr {n k : ℕ} (i j : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inl i) (.inr j) ↔ i = j :=
  Iff.rfl

@[simp, grind =]
theorem generalizedPetersenGraph_adj_inr_inl {n k : ℕ} (i j : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inr i) (.inl j) ↔ i = j :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.generalizedPetersenGraph n k` for all `n k : ℕ`. -/
instance instDecidableRelGeneralizedPetersenGraphAdj (n k : ℕ) :
    DecidableRel (generalizedPetersenGraph n k).Adj := fun x y ↦
  match x, y with
  | .inl i, .inl j => decidable_of_iff _ (generalizedPetersenGraph_adj_inl_inl i j).symm
  | .inr i, .inr j => decidable_of_iff _ (generalizedPetersenGraph_adj_inr_inr i j).symm
  | .inl i, .inr j => decidable_of_iff _ (generalizedPetersenGraph_adj_inl_inr i j).symm
  | .inr i, .inl j => decidable_of_iff _ (generalizedPetersenGraph_adj_inr_inl i j).symm

/-- For natural numbers `n` and `k`, `2 * k < n` holds if and only if `(k : ℚ) < (n : ℚ) / 2`. -/
theorem two_mul_lt_iff_cast_lt_half {n k : ℕ} :
    2 * k < n ↔ (k : ℚ) < (n : ℚ) / 2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]
  exact_mod_cast Iff.rfl

/-- For `3 ≤ n`, `(1 : ZMod n)` is nonzero. -/
theorem zmod_one_ne_zero {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero

/-- For `3 ≤ n`, `(2 : ZMod n)` is nonzero. -/
theorem zmod_two_ne_zero {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ← Nat.cast_ofNat, ZMod.val_natCast_of_lt (by omega)] at hval
  omega

/-- For `3 ≤ n`, `i + 1 ≠ i` in `ZMod n`. -/
theorem zmod_add_one_ne_self {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro h
  exact zmod_one_ne_zero hn (add_left_cancel (h.trans (add_zero i).symm))

/-- For `3 ≤ n`, `i - 1 ≠ i` in `ZMod n`. -/
theorem zmod_sub_one_ne_self {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i - 1 ≠ i := by
  intro h
  have h' : i = i + 1 := by
    calc i = i - 1 + 1 := (sub_add_cancel i 1).symm
    _ = i + 1 := by rw [h]
  exact zmod_add_one_ne_self hn i h'.symm

/-- For `3 ≤ n`, `i + 1 ≠ i - 1` in `ZMod n`. -/
theorem zmod_add_one_ne_sub_one {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    have := sub_eq_zero.mpr h
    calc (2 : ZMod n) = 1 + 1 := by norm_num
      _ = i + 1 - (i - 1) := by ring
      _ = 0 := this
  exact zmod_two_ne_zero hn h2

/-- For `1 ≤ k` and `2 * k < n`, `(k : ZMod n)` is nonzero. -/
theorem zmod_natCast_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) : (k : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
  omega

/-- For `1 ≤ k` and `2 * k < n`, `2 * (k : ZMod n)` is nonzero. -/
theorem zmod_two_mul_natCast_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) :
    2 * (k : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hcast : ((2 * k : ℕ) : ZMod n) = 0 := by push_cast; exact h
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt hnk] at hval
  omega

/-- For `1 ≤ k` and `2 * k < n`, `i + (k : ZMod n) ≠ i`. -/
theorem zmod_add_natCast_ne_self {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) (i : ZMod n) :
    i + (k : ZMod n) ≠ i := by
  intro h
  exact zmod_natCast_ne_zero hk hnk (add_left_cancel (h.trans (add_zero i).symm))

/-- For `1 ≤ k` and `2 * k < n`, `i - (k : ZMod n) ≠ i`. -/
theorem zmod_sub_natCast_ne_self {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) (i : ZMod n) :
    i - (k : ZMod n) ≠ i := by
  intro h
  have h' : i = i + (k : ZMod n) := by
    calc i = i - (k : ZMod n) + (k : ZMod n) := (sub_add_cancel i _).symm
      _ = i + (k : ZMod n) := by rw [h]
  exact zmod_add_natCast_ne_self hk hnk i h'.symm

/-- For `1 ≤ k` and `2 * k < n`, `i + (k : ZMod n) ≠ i - (k : ZMod n)`. -/
theorem zmod_add_natCast_ne_sub_natCast {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) (i : ZMod n) :
    i + (k : ZMod n) ≠ i - (k : ZMod n) := by
  intro h
  have h2 : 2 * (k : ZMod n) = 0 := by
    calc 2 * (k : ZMod n) = i + (k : ZMod n) - (i - (k : ZMod n)) := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact zmod_two_mul_natCast_ne_zero hk hnk h2

/-- Forward outer-rim edge `.inl i ~ .inl (i + 1)` in `GP(n, k)` for `3 ≤ n`. -/
theorem generalizedPetersenGraph_adj_outer_add {n k : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inl i) (.inl (i + 1)) :=
  ⟨(zmod_add_one_ne_self hn i).symm, Or.inl rfl⟩

/-- Backward outer-rim edge `.inl i ~ .inl (i - 1)` in `GP(n, k)` for `3 ≤ n`. -/
theorem generalizedPetersenGraph_adj_outer_sub {n k : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inl i) (.inl (i - 1)) :=
  ⟨(zmod_sub_one_ne_self hn i).symm, Or.inr (sub_add_cancel i 1).symm⟩

/-- Forward inner-star edge `.inr i ~ .inr (i + k)` in `GP(n, k)` for `1 ≤ k` and `2 * k < n`. -/
theorem generalizedPetersenGraph_adj_inner_add {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (i : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inr i) (.inr (i + (k : ZMod n))) :=
  ⟨(zmod_add_natCast_ne_self hk hnk i).symm, Or.inl rfl⟩

/-- Backward inner-star edge `.inr i ~ .inr (i - k)` in `GP(n, k)` for `1 ≤ k` and `2 * k < n`. -/
theorem generalizedPetersenGraph_adj_inner_sub {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (i : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inr i) (.inr (i - (k : ZMod n))) :=
  ⟨(zmod_sub_natCast_ne_self hk hnk i).symm, Or.inr (sub_add_cancel i _).symm⟩

/-- Spoke edge `.inl i ~ .inr i` in `GP(n, k)`. -/
theorem generalizedPetersenGraph_adj_spoke {n k : ℕ} (i : ZMod n) :
    (generalizedPetersenGraph n k).Adj (.inl i) (.inr i) :=
  rfl

end DefinitionAndAdjacency

/-! ### 2. Vertex Cardinality, Connectedness, Cubic Regularity, and Base Distances -/

section BasicStructure

/-- For `1 ≤ n`, the vertex type `ZMod n ⊕ ZMod n` of `GP(n, k)` has cardinality `2 * n`. -/
theorem card_generalizedPetersenVertex {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (ZMod n ⊕ ZMod n) = 2 * n := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_sum, Nat.card_zmod, two_mul]

private lemma reachable_inl_zero_inl_natCast {n k : ℕ} :
    ∀ m : ℕ, (generalizedPetersenGraph n k).Reachable (.inl 0) (.inl (m : ZMod n))
  | 0 => by simp
  | m + 1 => by
    by_cases h : (m : ZMod n) = ((m + 1 : ℕ) : ZMod n)
    · rw [← h]
      exact reachable_inl_zero_inl_natCast m
    · refine (reachable_inl_zero_inl_natCast m).trans (Adj.reachable ?_)
      refine ⟨h, Or.inl ?_⟩
      push_cast
      rfl

/-- For `1 ≤ n` and any `k : ℕ`, `GP(n, k)` is connected. -/
theorem connected_generalizedPetersenGraph {n k : ℕ} (hn : 1 ≤ n) :
    (generalizedPetersenGraph n k).Connected := by
  have : NeZero n := ⟨by omega⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl 0, ?_⟩
  rintro (i | i)
  · rw [← ZMod.natCast_zmod_val i]
    exact reachable_inl_zero_inl_natCast i.val
  · rw [← ZMod.natCast_zmod_val i]
    exact (reachable_inl_zero_inl_natCast i.val).trans
      (generalizedPetersenGraph_adj_spoke _).reachable

/-- For `3 ≤ n`, the neighbor set of `.inl i` in `GP(n, k)` is
`{.inl (i + 1), .inl (i - 1), .inr i}`. -/
theorem neighborSet_generalizedPetersenGraph_inl {n k : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    (generalizedPetersenGraph n k).neighborSet (.inl i) =
      {.inl (i + 1), .inl (i - 1), .inr i} := by
  ext w
  rcases w with j | j
  · simp only [mem_neighborSet, generalizedPetersenGraph_adj_inl_inl, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (add_sub_cancel_right j 1).symm
    · rintro (rfl | rfl)
      · exact ⟨(zmod_add_one_ne_self hn i).symm, Or.inl rfl⟩
      · exact ⟨(zmod_sub_one_ne_self hn i).symm, Or.inr (sub_add_cancel i 1).symm⟩
  · simp [eq_comm]

/-- For `1 ≤ k` and `2 * k < n`, the neighbor set of `.inr i` in `GP(n, k)` is
`{.inr (i + k), .inr (i - k), .inl i}`. -/
theorem neighborSet_generalizedPetersenGraph_inr {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (i : ZMod n) :
    (generalizedPetersenGraph n k).neighborSet (.inr i) =
      {.inr (i + (k : ZMod n)), .inr (i - (k : ZMod n)), .inl i} := by
  ext w
  rcases w with j | j
  · simp [eq_comm]
  · simp only [mem_neighborSet, generalizedPetersenGraph_adj_inr_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, or_false]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (add_sub_cancel_right j _).symm
    · rintro (rfl | rfl)
      · exact ⟨(zmod_add_natCast_ne_self hk hnk i).symm, Or.inl rfl⟩
      · exact ⟨(zmod_sub_natCast_ne_self hk hnk i).symm, Or.inr (sub_add_cancel i _).symm⟩

/-- For `3 ≤ n`, `1 ≤ k`, and `2 * k < n`, every vertex of `GP(n, k)` has `ncard`-degree `3`. -/
theorem ncard_neighborSet_generalizedPetersenGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hnk : 2 * k < n) (v : ZMod n ⊕ ZMod n) :
    ((generalizedPetersenGraph n k).neighborSet v).ncard = 3 := by
  rcases v with i | i
  · rw [neighborSet_generalizedPetersenGraph_inl hn i, Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp
    · simp [zmod_add_one_ne_sub_one hn i]
  · rw [neighborSet_generalizedPetersenGraph_inr hk hnk i, Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp
    · simp [zmod_add_natCast_ne_sub_natCast hk hnk i]

/-- For `3 ≤ n`, `1 ≤ k`, and `2 * k < n`, `GP(n, k)` is `3`-regular (cubic). -/
theorem isRegularOfDegree_generalizedPetersenGraph {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).IsRegularOfDegree 3 := by
  intro v
  rw [← ncard_neighborSet]
  exact ncard_neighborSet_generalizedPetersenGraph hn hk hnk v

/-- Each spoke `(.inl i, .inr i)` in `GP(n, k)` has shortest-path distance `1`. -/
@[simp, grind =]
theorem dist_generalizedPetersenGraph_spoke {n k : ℕ} (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inl i) (.inr i) = 1 :=
  dist_eq_one_iff_adj.mpr (generalizedPetersenGraph_adj_spoke i)

@[simp, grind =]
theorem dist_generalizedPetersenGraph_spoke_symm {n k : ℕ} (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr i) (.inl i) = 1 :=
  dist_eq_one_iff_adj.mpr (generalizedPetersenGraph_adj_spoke i).symm

/-- For `3 ≤ n`, the distance between `.inl 0` and `.inr 1` in `GP(n, k)` is `2`. -/
theorem dist_generalizedPetersenGraph_inl_inr_one {n k : ℕ} (hn : 3 ≤ n) :
    (generalizedPetersenGraph n k).dist (.inl 0) (.inr 1) = 2 := by
  have hedist : (generalizedPetersenGraph n k).edist (.inl 0) (.inr 1) = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by simp, ?_, ⟨.inl 1, ?_⟩⟩
    · simp [(zmod_one_ne_zero hn).symm]
    · rw [mem_commonNeighbors]
      refine ⟨?_, (generalizedPetersenGraph_adj_spoke 1).symm⟩
      simpa using generalizedPetersenGraph_adj_outer_add (k := k) hn 0
  rw [dist, hedist]
  rfl

/-- For `1 ≤ k` and `2 * k < n`, the distance between `.inl 0` and `.inr (-(k : ZMod n))` in
`GP(n, k)` is `2`. -/
theorem dist_generalizedPetersenGraph_inl_inr_neg_k {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).dist (.inl 0) (.inr (-(k : ZMod n))) = 2 := by
  have hedist : (generalizedPetersenGraph n k).edist (.inl 0) (.inr (-(k : ZMod n))) = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by simp, ?_, ⟨.inr 0, ?_⟩⟩
    · simp [zmod_natCast_ne_zero hk hnk]
    · rw [mem_commonNeighbors]
      refine ⟨generalizedPetersenGraph_adj_spoke 0, ?_⟩
      simpa using (generalizedPetersenGraph_adj_inner_sub hk hnk 0).symm
  rw [dist, hedist]
  rfl

/-- For `3 ≤ n`, the diameter of `GP(n, k)` is at least `2`. -/
theorem two_le_diam_generalizedPetersenGraph {n k : ℕ} (hn : 3 ≤ n) :
    2 ≤ (generalizedPetersenGraph n k).diam := by
  have : NeZero n := ⟨by omega⟩
  have hconn := connected_generalizedPetersenGraph (k := k) (by omega : 1 ≤ n)
  have htop : (generalizedPetersenGraph n k).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  calc 2 = (generalizedPetersenGraph n k).dist (.inl 0) (.inr 1) :=
        (dist_generalizedPetersenGraph_inl_inr_one hn).symm
    _ ≤ (generalizedPetersenGraph n k).diam := dist_le_diam htop

end BasicStructure

/-! ### 3. Dihedral Automorphisms and Distance-`1` / Distance-`2` Orbit Classification -/

section DihedralAutomorphisms

/-- Cyclic shift automorphism of `GP(n, k)` translating both outer and inner indices by `a`. -/
def gpShift (n k : ℕ) (a : ZMod n) :
    generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k where
  toFun := Sum.map (· + a) (· + a)
  invFun := Sum.map (· - a) (· - a)
  left_inv x := by rcases x with i | i <;> simp
  right_inv x := by rcases x with i | i <;> simp
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, generalizedPetersenGraph_adj_inl_inl]
      refine ⟨fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (congrArg (· + a) h), ?_⟩,
        fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (add_right_cancel h), ?_⟩⟩
      · rcases hor with h | h
        · exact Or.inl (add_right_cancel (by linear_combination h))
        · exact Or.inr (add_right_cancel (by linear_combination h))
      · rcases hor with rfl | rfl
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
    · simp
    · simp
    · simp only [Equiv.coe_fn_mk, Sum.map_inr, generalizedPetersenGraph_adj_inr_inr]
      refine ⟨fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (congrArg (· + a) h), ?_⟩,
        fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (add_right_cancel h), ?_⟩⟩
      · rcases hor with h | h
        · exact Or.inl (add_right_cancel (by linear_combination h))
        · exact Or.inr (add_right_cancel (by linear_combination h))
      · rcases hor with rfl | rfl
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)

@[simp, grind =]
theorem gpShift_apply_inl {n k : ℕ} (a i : ZMod n) :
    gpShift n k a (.inl i) = .inl (i + a) :=
  rfl

@[simp, grind =]
theorem gpShift_apply_inr {n k : ℕ} (a i : ZMod n) :
    gpShift n k a (.inr i) = .inr (i + a) :=
  rfl

@[simp]
theorem gpShift_symm {n k : ℕ} (a : ZMod n) :
    (gpShift n k a).symm = gpShift n k (-a) := by
  ext (i | i) <;> simp [Iso.symm, gpShift, sub_eq_add_neg]

/-- Dihedral reflection automorphism of `GP(n, k)` negating both outer and inner indices. -/
def gpReflect (n k : ℕ) :
    generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k where
  toFun := Sum.map Neg.neg Neg.neg
  invFun := Sum.map Neg.neg Neg.neg
  left_inv x := by rcases x with i | i <;> simp
  right_inv x := by rcases x with i | i <;> simp
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, generalizedPetersenGraph_adj_inl_inl]
      refine ⟨fun ⟨hne, hor⟩ ↦ ⟨mt (congrArg Neg.neg) hne, ?_⟩,
        fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (neg_inj.mp h), ?_⟩⟩
      · rcases hor with h | h
        · exact Or.inr (by linear_combination h)
        · exact Or.inl (by linear_combination h)
      · rcases hor with rfl | rfl
        · exact Or.inr (by ring)
        · exact Or.inl (by ring)
    · simp
    · simp
    · simp only [Equiv.coe_fn_mk, Sum.map_inr, generalizedPetersenGraph_adj_inr_inr]
      refine ⟨fun ⟨hne, hor⟩ ↦ ⟨mt (congrArg Neg.neg) hne, ?_⟩,
        fun ⟨hne, hor⟩ ↦ ⟨fun h ↦ hne (neg_inj.mp h), ?_⟩⟩
      · rcases hor with h | h
        · exact Or.inr (by linear_combination h)
        · exact Or.inl (by linear_combination h)
      · rcases hor with rfl | rfl
        · exact Or.inr (by ring)
        · exact Or.inl (by ring)

@[simp, grind =]
theorem gpReflect_apply_inl {n k : ℕ} (i : ZMod n) :
    gpReflect n k (.inl i) = .inl (-i) :=
  rfl

@[simp, grind =]
theorem gpReflect_apply_inr {n k : ℕ} (i : ZMod n) :
    gpReflect n k (.inr i) = .inr (-i) :=
  rfl

@[simp]
theorem gpReflect_symm (n k : ℕ) :
    (gpReflect n k).symm = gpReflect n k := by
  ext (i | i) <;> rfl

/-- Involutive dihedral swap automorphism `(gpReflect n k).trans (gpShift n k a)` mapping
`.inl i ↦ .inl (a - i)` and `.inr i ↦ .inr (a - i)`. -/
def gpDihedralSwap (n k : ℕ) (a : ZMod n) :
    generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k :=
  (gpReflect n k).trans (gpShift n k a)

/-- Defining relation for `SimpleGraph.gpDihedralSwap`. -/
theorem gpDihedralSwap_def (n k : ℕ) (a : ZMod n) :
    gpDihedralSwap n k a = (gpReflect n k).trans (gpShift n k a) :=
  rfl

@[simp, grind =]
theorem gpDihedralSwap_apply_inl {n k : ℕ} (a i : ZMod n) :
    gpDihedralSwap n k a (.inl i) = .inl (a - i) := by
  simp [gpDihedralSwap, sub_eq_neg_add]

@[simp, grind =]
theorem gpDihedralSwap_apply_inr {n k : ℕ} (a i : ZMod n) :
    gpDihedralSwap n k a (.inr i) = .inr (a - i) := by
  simp [gpDihedralSwap, sub_eq_neg_add]

@[simp]
theorem gpDihedralSwap_symm {n k : ℕ} (a : ZMod n) :
    (gpDihedralSwap n k a).symm = gpDihedralSwap n k a := by
  ext (i | i) <;> simp [gpDihedralSwap, Iso.symm, gpShift, gpReflect, sub_eq_add_neg, add_comm]

/-- Dihedral orbit classification of adjacent pairs in `GP(n, k)`: every edge `x ~ y` either
admits an automorphism swapping `x` and `y`, or admits an automorphism mapping `{x, y}` to the
spoke `{.inl 0, .inr 0}`. -/
theorem gp_adj_orbits {n k : ℕ} {x y : ZMod n ⊕ ZMod n}
    (h : (generalizedPetersenGraph n k).Adj x y) :
    (∃ φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k, φ x = y ∧ φ y = x) ∨
      (∃ φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k,
        (φ x = .inl 0 ∧ φ y = .inr 0) ∨ (φ y = .inl 0 ∧ φ x = .inr 0)) := by
  rcases x with i | i <;> rcases y with j | j
  · refine Or.inl ⟨gpDihedralSwap n k (i + j), ?_, ?_⟩ <;> simp
  · rw [generalizedPetersenGraph_adj_inl_inr] at h
    subst h
    exact Or.inr ⟨gpShift n k (-i), Or.inl (by simp)⟩
  · rw [generalizedPetersenGraph_adj_inr_inl] at h
    subst h
    exact Or.inr ⟨gpShift n k (-i), Or.inr (by simp)⟩
  · refine Or.inl ⟨gpDihedralSwap n k (i + j), ?_, ?_⟩ <;> simp

private lemma gp_mixed_dist_two_aux {n k : ℕ} {i j : ZMod n}
    (h : (generalizedPetersenGraph n k).dist (.inl i) (.inr j) = 2) :
    ∃ φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k,
      (φ (.inl i) = .inl 0 ∧ φ (.inr j) = .inr 1) ∨
        (φ (.inl i) = .inl 0 ∧ φ (.inr j) = .inr (-(k : ZMod n))) := by
  have hedist : (generalizedPetersenGraph n k).edist (.inl i) (.inr j) = 2 := by
    have hne_top : (generalizedPetersenGraph n k).edist (.inl i) (.inr j) ≠ ⊤ := by
      intro htop
      rw [dist, htop, ENat.toNat_top] at h
      omega
    rw [← ENat.natCast_toNat hne_top, ← dist, h]
    rfl
  obtain ⟨_, _, z, hz⟩ := edist_eq_two_iff.mp hedist
  rw [mem_commonNeighbors] at hz
  rcases z with m | m
  · have hjm : j = m := hz.2
    subst hjm
    rcases hz.1.2 with hij | hji
    · refine ⟨gpShift n k (-i), Or.inl ⟨by simp, ?_⟩⟩
      simp [hij, add_assoc]
    · refine ⟨gpDihedralSwap n k i, Or.inl ⟨by simp, ?_⟩⟩
      simp [hji]
  · have him : i = m := hz.1
    subst him
    rcases hz.2.2 with hij | hji
    · refine ⟨gpShift n k (-i), Or.inr ⟨by simp, ?_⟩⟩
      simp only [gpShift_apply_inr, Sum.inr.injEq, hij]
      ring
    · refine ⟨gpDihedralSwap n k i, Or.inr ⟨by simp, ?_⟩⟩
      simp [hji]

/-- Dihedral orbit classification of pairs at distance `2` in `GP(n, k)`: every pair `(x, y)`
satisfying `dist x y = 2` either admits an automorphism swapping `x` and `y`, or admits an
automorphism mapping `(x, y)` (up to swapping the two components) to `(.inl 0, .inr 1)` or
`(.inl 0, .inr (-k))`. -/
theorem gp_dist_eq_two_orbits {n k : ℕ} {x y : ZMod n ⊕ ZMod n}
    (h : (generalizedPetersenGraph n k).dist x y = 2) :
    (∃ φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k, φ x = y ∧ φ y = x) ∨
      (∃ φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k,
        (φ x = .inl 0 ∧ φ y = .inr 1) ∨ (φ y = .inl 0 ∧ φ x = .inr 1) ∨
          (φ x = .inl 0 ∧ φ y = .inr (-(k : ZMod n))) ∨
          (φ y = .inl 0 ∧ φ x = .inr (-(k : ZMod n)))) := by
  rcases x with i | i <;> rcases y with j | j
  · refine Or.inl ⟨gpDihedralSwap n k (i + j), ?_, ?_⟩ <;> simp
  · obtain ⟨φ, hφ | hφ⟩ := gp_mixed_dist_two_aux h
    · exact Or.inr ⟨φ, Or.inl hφ⟩
    · exact Or.inr ⟨φ, Or.inr (Or.inr (Or.inl hφ))⟩
  · rw [dist_comm] at h
    obtain ⟨φ, hφ | hφ⟩ := gp_mixed_dist_two_aux h
    · exact Or.inr ⟨φ, Or.inr (Or.inl hφ)⟩
    · exact Or.inr ⟨φ, Or.inr (Or.inr (Or.inr hφ))⟩
  · refine Or.inl ⟨gpDihedralSwap n k (i + j), ?_, ?_⟩ <;> simp

end DihedralAutomorphisms

/-! ### 4. Closed-Form Shortest-Path Distances for `2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n` -/

section ClosedFormDistances

/-- One-sided combined outer-rim and inner-star step cost to reach residue `y : ℕ` using step
sizes `±1` and `±k`: `min (y / k + y % k) (y / k + 1 + (k - y % k))`. -/
def gpStepCost (k y : ℕ) : ℕ :=
  min (y / k + y % k) (y / k + 1 + (k - y % k))

/-- Defining equation for `SimpleGraph.gpStepCost`. -/
theorem gpStepCost_def (k y : ℕ) :
    gpStepCost k y = min (y / k + y % k) (y / k + 1 + (k - y % k)) :=
  rfl

@[simp, grind =]
theorem gpStepCost_zero_right (k : ℕ) : gpStepCost k 0 = 0 := by
  simp [gpStepCost]

/-- Two-sided mixed-ring step cost in `GP(n, k)` between index `0` and index `x < n`:
`min (gpStepCost k x) (gpStepCost k (n - x))`. -/
def gpMixedDist (n k x : ℕ) : ℕ :=
  min (gpStepCost k x) (gpStepCost k (n - x))

/-- Defining equation for `SimpleGraph.gpMixedDist`. -/
theorem gpMixedDist_def (n k x : ℕ) :
    gpMixedDist n k x = min (gpStepCost k x) (gpStepCost k (n - x)) :=
  rfl

@[simp, grind =]
theorem gpMixedDist_zero_right (n k : ℕ) : gpMixedDist n k 0 = 0 := by
  simp [gpMixedDist]

/-- Pure inner-ring step cost in `GP(n, k)` between `.inr 0` and `.inr x` without using spokes,
defaulting to `n` on branches not divisible by `k`. -/
def gpPureInnerDist (n k x : ℕ) : ℕ :=
  min (if x % k = 0 then x / k else n) (if (n - x) % k = 0 then (n - x) / k else n)

/-- Defining equation for `SimpleGraph.gpPureInnerDist`. -/
theorem gpPureInnerDist_def (n k x : ℕ) :
    gpPureInnerDist n k x =
      min (if x % k = 0 then x / k else n) (if (n - x) % k = 0 then (n - x) / k else n) :=
  rfl

@[simp, grind =]
theorem gpPureInnerDist_zero_right (n k : ℕ) : gpPureInnerDist n k 0 = 0 := by
  simp [gpPureInnerDist]

/-! #### Upper-bound geodesic walk helpers -/

private lemma dist_outer_add_le {n k : ℕ} (hn : 3 ≤ n) (a : ZMod n) :
    ∀ m : ℕ, (generalizedPetersenGraph n k).dist (.inl a) (.inl (a + (m : ZMod n))) ≤ m
  | 0 => by simp
  | m + 1 => by
    have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
    have hadj := generalizedPetersenGraph_adj_outer_add (k := k) hn (a + (m : ZMod n))
    have heq : a + ((m + 1 : ℕ) : ZMod n) = a + (m : ZMod n) + 1 := by push_cast; ring
    rw [heq]
    calc (generalizedPetersenGraph n k).dist (.inl a) (.inl (a + (m : ZMod n) + 1))
        ≤ (generalizedPetersenGraph n k).dist (.inl a) (.inl (a + (m : ZMod n))) +
            (generalizedPetersenGraph n k).dist (.inl (a + (m : ZMod n)))
              (.inl (a + (m : ZMod n) + 1)) := hconn.dist_triangle
      _ ≤ m + 1 := Nat.add_le_add (dist_outer_add_le hn a m)
          (le_of_eq (dist_eq_one_iff_adj.mpr hadj))

private lemma dist_outer_sub_le {n k : ℕ} (hn : 3 ≤ n) (a : ZMod n) (m : ℕ) :
    (generalizedPetersenGraph n k).dist (.inl a) (.inl (a - (m : ZMod n))) ≤ m := by
  have h := dist_outer_add_le (k := k) hn (a - (m : ZMod n)) m
  rw [sub_add_cancel, dist_comm] at h
  exact h

private lemma dist_inner_add_le {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) (a : ZMod n) :
    ∀ m : ℕ,
      (generalizedPetersenGraph n k).dist (.inr a) (.inr (a + (m : ZMod n) * (k : ZMod n))) ≤ m
  | 0 => by simp
  | m + 1 => by
    have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
    have hadj := generalizedPetersenGraph_adj_inner_add hk hnk (a + (m : ZMod n) * (k : ZMod n))
    have heq : a + ((m + 1 : ℕ) : ZMod n) * (k : ZMod n) =
        a + (m : ZMod n) * (k : ZMod n) + (k : ZMod n) := by push_cast; ring
    rw [heq]
    calc (generalizedPetersenGraph n k).dist (.inr a)
          (.inr (a + (m : ZMod n) * (k : ZMod n) + (k : ZMod n)))
        ≤ (generalizedPetersenGraph n k).dist (.inr a)
            (.inr (a + (m : ZMod n) * (k : ZMod n))) +
          (generalizedPetersenGraph n k).dist (.inr (a + (m : ZMod n) * (k : ZMod n)))
            (.inr (a + (m : ZMod n) * (k : ZMod n) + (k : ZMod n))) := hconn.dist_triangle
      _ ≤ m + 1 := Nat.add_le_add (dist_inner_add_le hk hnk a m)
          (le_of_eq (dist_eq_one_iff_adj.mpr hadj))

private lemma dist_inl_zero_inr_natCast_le_stepCost {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (y : ℕ) :
    (generalizedPetersenGraph n k).dist (.inl 0) (.inr (y : ZMod n)) ≤ gpStepCost k y + 1 := by
  have hn3 : 3 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  let q := y / k
  let r := y % k
  have hdiv : q * k + r = y := by
    dsimp [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod y k
  have hr_lt : r < k := Nat.mod_lt y (by omega)
  have hb1 : (generalizedPetersenGraph n k).dist (.inl 0) (.inr (y : ZMod n)) ≤ q + r + 1 := by
    have hy : (y : ZMod n) = (r : ZMod n) + (q : ZMod n) * (k : ZMod n) := by
      rw [← hdiv]; push_cast; ring
    rw [hy]
    calc (generalizedPetersenGraph n k).dist (.inl 0)
          (.inr ((r : ZMod n) + (q : ZMod n) * (k : ZMod n)))
        ≤ (generalizedPetersenGraph n k).dist (.inl 0) (.inl (r : ZMod n)) +
            (generalizedPetersenGraph n k).dist (.inl (r : ZMod n))
              (.inr ((r : ZMod n) + (q : ZMod n) * (k : ZMod n))) := hconn.dist_triangle
      _ ≤ r + ((generalizedPetersenGraph n k).dist (.inl (r : ZMod n)) (.inr (r : ZMod n)) +
            (generalizedPetersenGraph n k).dist (.inr (r : ZMod n))
              (.inr ((r : ZMod n) + (q : ZMod n) * (k : ZMod n)))) := by
          gcongr
          · simpa using dist_outer_add_le (k := k) hn3 0 r
          · exact hconn.dist_triangle
      _ ≤ r + (1 + q) := by
          gcongr
          · simp
          · exact dist_inner_add_le hk1 hnk (r : ZMod n) q
      _ = q + r + 1 := by omega
  have hb2 : (generalizedPetersenGraph n k).dist (.inl 0) (.inr (y : ZMod n)) ≤
      q + 1 + (k - r) + 1 := by
    let r' := k - r
    have hdiv' : y + r' = (q + 1) * k := by
      dsimp [r']
      rw [add_one_mul]
      omega
    have hy : (y : ZMod n) =
        (0 - (r' : ZMod n)) + ((q + 1 : ℕ) : ZMod n) * (k : ZMod n) := by
      have hcast : ((y + r' : ℕ) : ZMod n) = (((q + 1) * k : ℕ) : ZMod n) :=
        congrArg Nat.cast hdiv'
      push_cast at hcast ⊢
      linear_combination hcast
    rw [hy]
    calc (generalizedPetersenGraph n k).dist (.inl 0)
          (.inr ((0 - (r' : ZMod n)) + ((q + 1 : ℕ) : ZMod n) * (k : ZMod n)))
        ≤ (generalizedPetersenGraph n k).dist (.inl 0) (.inl (0 - (r' : ZMod n))) +
            (generalizedPetersenGraph n k).dist (.inl (0 - (r' : ZMod n)))
              (.inr ((0 - (r' : ZMod n)) + ((q + 1 : ℕ) : ZMod n) * (k : ZMod n))) :=
          hconn.dist_triangle
      _ ≤ r' + ((generalizedPetersenGraph n k).dist (.inl (0 - (r' : ZMod n)))
            (.inr (0 - (r' : ZMod n))) +
            (generalizedPetersenGraph n k).dist (.inr (0 - (r' : ZMod n)))
              (.inr ((0 - (r' : ZMod n)) + ((q + 1 : ℕ) : ZMod n) * (k : ZMod n)))) := by
          gcongr
          · exact dist_outer_sub_le (k := k) hn3 0 r'
          · exact hconn.dist_triangle
      _ ≤ r' + (1 + (q + 1)) := by
          gcongr
          · simp
          · exact dist_inner_add_le hk1 hnk (0 - (r' : ZMod n)) (q + 1)
      _ = q + 1 + (k - r) + 1 := by dsimp [r']; omega
  rw [gpStepCost_def]
  change _ ≤ min (q + r) (q + 1 + (k - r)) + 1
  omega

private lemma zmod_neg_natCast_sub {n x : ℕ} (hx : x ≤ n) :
    -(((n - x : ℕ) : ZMod n)) = (x : ZMod n) := by
  have h : ((n - x + x : ℕ) : ZMod n) = (n : ZMod n) := congrArg Nat.cast (Nat.sub_add_cancel hx)
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination -h

private lemma dist_inl_zero_inr_le_mixed {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hx : x < n) :
    (generalizedPetersenGraph n k).dist (.inl 0) (.inr (x : ZMod n)) ≤
      gpMixedDist n k x + 1 := by
  have h1 := dist_inl_zero_inr_natCast_le_stepCost hk hnk x
  have h2 : (generalizedPetersenGraph n k).dist (.inl 0) (.inr (x : ZMod n)) ≤
      gpStepCost k (n - x) + 1 := by
    have href := (gpReflect n k).dist_eq (.inl 0) (.inr ((n - x : ℕ) : ZMod n))
    simp only [gpReflect_apply_inl, neg_zero, gpReflect_apply_inr,
      zmod_neg_natCast_sub hx.le] at href
    rw [href]
    exact dist_inl_zero_inr_natCast_le_stepCost hk hnk (n - x)
  rw [gpMixedDist_def]
  omega

private lemma dist_inr_zero_inl_eq_inl_zero_inr {n k : ℕ} (z : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr 0) (.inl z) =
      (generalizedPetersenGraph n k).dist (.inl 0) (.inr z) := by
  have h := (gpDihedralSwap n k z).dist_eq (.inr 0) (.inl z)
  simp only [gpDihedralSwap_apply_inr, sub_zero, gpDihedralSwap_apply_inl, sub_self] at h
  rw [← h, dist_comm]

/-! #### Lower-bound walk decomposition and integer step-cost lemmas -/

private def gpIdx {n : ℕ} : ZMod n ⊕ ZMod n → ZMod n
  | .inl i => i
  | .inr i => i

private def gpIsInner {n : ℕ} : ZMod n ⊕ ZMod n → Bool
  | .inl _ => false
  | .inr _ => true

private lemma walk_decomposition {n k : ℕ} {u v : ZMod n ⊕ ZMod n}
    (p : (generalizedPetersenGraph n k).Walk u v) :
    ∃ (A B C : ℕ) (a b : ℤ),
      p.length = A + B + C ∧
      a.natAbs ≤ A ∧
      b.natAbs ≤ B ∧
      gpIdx v = gpIdx u + (a : ZMod n) + (b : ZMod n) * (k : ZMod n) ∧
      (gpIsInner u = false ∧ gpIsInner v = false ∧ 1 ≤ B → 2 ≤ C) ∧
      (gpIsInner u ≠ gpIsInner v → 1 ≤ C) ∧
      (gpIsInner u = true ∧ gpIsInner v = true ∧ 1 ≤ A → 2 ≤ C) := by
  induction p with
  | nil =>
    exact ⟨0, 0, 0, 0, 0, by simp, by simp, by simp, by simp,
      fun ⟨_, _, h⟩ ↦ by omega, fun h ↦ (h rfl).elim, fun ⟨_, _, h⟩ ↦ by omega⟩
  | @cons u w v hadj q ih =>
    obtain ⟨A', B', C', a', b', hlen, ha', hb', hidx, hc_out, hc_opp, hc_in⟩ := ih
    rcases u with i | i <;> rcases w with j | j
    · rcases hadj.2 with rfl | rfl
      · refine ⟨A' + 1, B', C', a' + 1, b', by simp [hlen]; omega, ?_, hb', ?_,
          hc_out, hc_opp, fun ⟨h, _, _⟩ ↦ by simp [gpIsInner] at h⟩
        · have := Int.natAbs_add_le a' 1; omega
        · simp only [gpIdx, Int.cast_add, Int.cast_one] at hidx ⊢
          linear_combination hidx
      · refine ⟨A' + 1, B', C', a' - 1, b', by simp [hlen]; omega, ?_, hb', ?_,
          hc_out, hc_opp, fun ⟨h, _, _⟩ ↦ by simp [gpIsInner] at h⟩
        · have := Int.natAbs_sub_le a' 1; omega
        · simp only [gpIdx, Int.cast_sub, Int.cast_one] at hidx ⊢
          linear_combination hidx
    · simp only [generalizedPetersenGraph_adj_inl_inr] at hadj
      subst hadj
      refine ⟨A', B', C' + 1, a', b', by simp [hlen]; omega, ha', hb', hidx, ?_,
        fun _ ↦ by omega, fun ⟨h, _, _⟩ ↦ by simp [gpIsInner] at h⟩
      rintro ⟨_, hv, _⟩
      have h1 : 1 ≤ C' := hc_opp (by rw [hv]; simp [gpIsInner])
      omega
    · simp only [generalizedPetersenGraph_adj_inr_inl] at hadj
      subst hadj
      refine ⟨A', B', C' + 1, a', b', by simp [hlen]; omega, ha', hb', hidx,
        fun ⟨h, _, _⟩ ↦ by simp [gpIsInner] at h, fun _ ↦ by omega, ?_⟩
      rintro ⟨_, hv, _⟩
      have h1 : 1 ≤ C' := hc_opp (by rw [hv]; simp [gpIsInner])
      omega
    · rcases hadj.2 with rfl | rfl
      · refine ⟨A', B' + 1, C', a', b' + 1, by simp [hlen]; omega, ha', ?_, ?_,
          fun ⟨h, _, _⟩ ↦ by simp [gpIsInner] at h, hc_opp, hc_in⟩
        · have := Int.natAbs_add_le b' 1; omega
        · simp only [gpIdx, Int.cast_add, Int.cast_one] at hidx ⊢
          linear_combination hidx
      · refine ⟨A', B' + 1, C', a', b' - 1, by simp [hlen]; omega, ha', ?_, ?_,
          fun ⟨h, _, _⟩ ↦ by simp [gpIsInner] at h, hc_opp, hc_in⟩
        · have := Int.natAbs_sub_le b' 1; omega
        · simp only [gpIdx, Int.cast_sub, Int.cast_one] at hidx ⊢
          linear_combination hidx

private lemma gpStepCost_le_natAbs_add_of_eq {k y : ℕ} (hk : 1 ≤ k) {a b : ℤ}
    (h : a + (k : ℤ) * b = (y : ℤ)) :
    gpStepCost k y ≤ a.natAbs + b.natAbs := by
  let q := y / k
  let r := y % k
  have hdiv : (y : ℤ) = (q : ℤ) * (k : ℤ) + (r : ℤ) := by
    have := (Nat.div_add_mod y k).symm
    dsimp [q, r]
    linarith [congrArg (Nat.cast (R := ℤ)) this]
  have hr_le : r ≤ k := (Nat.mod_lt y (by omega)).le
  rw [gpStepCost_def]
  change min (q + r) (q + 1 + (k - r)) ≤ a.natAbs + b.natAbs
  by_cases hbq : b ≤ (q : ℤ)
  · have hmul : (q : ℤ) - b ≤ ((q : ℤ) - b) * (k : ℤ) := by
      nlinarith
    have hab : (q : ℤ) + (r : ℤ) ≤ a + b := by linarith
    have hab_abs : a + b ≤ (a.natAbs : ℤ) + (b.natAbs : ℤ) := by
      linarith [Int.le_natAbs (a := a), Int.le_natAbs (a := b)]
    omega
  · have hbq' : (q : ℤ) + 1 ≤ b := by omega
    have hmul : 0 ≤ (b - ((q : ℤ) + 1)) * (k : ℤ) := by nlinarith
    have hna : ((k - r : ℕ) : ℤ) ≤ -a := by
      have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Int.ofNat_sub hr_le
      linarith
    have hab_abs : -a + b ≤ (a.natAbs : ℤ) + (b.natAbs : ℤ) := by omega
    omega

private lemma gpStepCost_le_natAbs_add {k y : ℕ} (hk : 1 ≤ k) {a b : ℤ}
    (h : (a + (k : ℤ) * b).natAbs = y) :
    gpStepCost k y ≤ a.natAbs + b.natAbs := by
  rcases Int.natAbs_eq (a + (k : ℤ) * b) with hpos | hneg
  · rw [h] at hpos
    exact gpStepCost_le_natAbs_add_of_eq hk hpos
  · rw [h] at hneg
    have h' : (-a) + (k : ℤ) * (-b) = (y : ℤ) := by linarith
    simpa using gpStepCost_le_natAbs_add_of_eq hk h'

private lemma gpStepCost_lt_div_of_sq_add_le {k x y : ℕ} (hk : 2 ≤ k) (h : k ^ 2 + x ≤ y) :
    gpStepCost k x < y / k := by
  have hk_pos : 0 < k := by omega
  have hdiv : k + x / k ≤ y / k := by
    have h1 : (k * k + x) / k ≤ y / k := Nat.div_le_div_right (by simpa [sq] using h)
    rwa [Nat.mul_add_div hk_pos] at h1
  have hrem : x % k < k := Nat.mod_lt x hk_pos
  have hsc : gpStepCost k x ≤ x / k + x % k := min_le_left _ _
  omega

private lemma gpMixedDist_le_natAbs_add {n k x : ℕ} (hk : 2 ≤ k) (hsq : k ^ 2 ≤ n) (hx : x < n)
    {a b : ℤ} (hmod : (a : ZMod n) + (b : ZMod n) * (k : ZMod n) = (x : ZMod n)) :
    gpMixedDist n k x ≤ a.natAbs + b.natAbs := by
  have hcast : ((a + (k : ℤ) * b : ℤ) : ZMod n) = ((x : ℤ) : ZMod n) := by
    push_cast
    linear_combination hmod
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  let m' : ℤ := -m
  have heq : a + (k : ℤ) * b = m' * (n : ℤ) + (x : ℤ) := by
    dsimp [m']; linarith
  let y := (a + (k : ℤ) * b).natAbs
  have hsc : gpStepCost k y ≤ a.natAbs + b.natAbs :=
    gpStepCost_le_natAbs_add (by omega) rfl
  by_cases hm0 : m' = 0
  · have hy : y = x := by
      dsimp [y]; rw [heq, hm0]; simp
    rw [hy] at hsc
    exact (min_le_left _ _).trans hsc
  · by_cases hm1 : m' = -1
    · have hy : y = n - x := by
        have hneg : a + (k : ℤ) * b = -(((n - x : ℕ) : ℤ)) := by
          rw [heq, hm1, Int.ofNat_sub hx.le]
          ring
        dsimp [y]
        rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hy] at hsc
      exact (min_le_right _ _).trans hsc
    · by_cases hmp : 1 ≤ m'
      · have hpos : ((k ^ 2 : ℕ) : ℤ) + (x : ℤ) ≤ a + (k : ℤ) * b := by
          have : (1 : ℤ) * (n : ℤ) ≤ m' * (n : ℤ) :=
            mul_le_mul_of_nonneg_right hmp (by positivity)
          have hsq' : ((k ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hsq
          linarith
        have hy_ge : k ^ 2 + x ≤ y := by
          dsimp [y]
          omega
        have hlt := gpStepCost_lt_div_of_sq_add_le hk hy_ge
        have hdiv_le : y / k ≤ gpStepCost k y := by
          rw [gpStepCost_def]
          omega
        exact le_trans (min_le_left _ _) (by omega)
      · have hm2 : m' ≤ -2 := by omega
        have hneg_ge : ((k ^ 2 : ℕ) : ℤ) + ((n - x : ℕ) : ℤ) ≤ -(a + (k : ℤ) * b) := by
          have hsub : ((n - x : ℕ) : ℤ) = (n : ℤ) - (x : ℤ) := Int.ofNat_sub hx.le
          have hmn : (n : ℤ) ≤ (-m' - 1) * (n : ℤ) := by
            have : (1 : ℤ) ≤ -m' - 1 := by omega
            nlinarith
          have hsq' : ((k ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hsq
          linarith
        have hy_ge : k ^ 2 + (n - x) ≤ y := by
          dsimp [y]
          omega
        have hlt := gpStepCost_lt_div_of_sq_add_le hk hy_ge
        have hdiv_le : y / k ≤ gpStepCost k y := by
          rw [gpStepCost_def]
          omega
        exact le_trans (min_le_right _ _) (by omega)

private lemma gpStepCost_add_two_le_of_sq_add_le_mul {k y : ℕ} {b : ℤ} (hk : 2 ≤ k)
    (h : ((k ^ 2 + y : ℕ) : ℤ) ≤ (k : ℤ) * b) :
    gpStepCost k y + 2 ≤ b.natAbs := by
  let q := y / k
  let r := y % k
  have hdiv : (y : ℤ) = (q : ℤ) * (k : ℤ) + (r : ℤ) := by
    have := (Nat.div_add_mod y k).symm
    dsimp [q, r]
    linarith [congrArg (Nat.cast (R := ℤ)) this]
  have hr_lt : r < k := Nat.mod_lt y (by omega)
  have hsc : gpStepCost k y ≤ q + r := min_le_left _ _
  have hsq : ((k ^ 2 + y : ℕ) : ℤ) = ((q : ℤ) + (k : ℤ)) * (k : ℤ) + (r : ℤ) := by
    push_cast
    linarith
  by_cases hr0 : r = 0
  · have hmul : ((q : ℤ) + (k : ℤ)) * (k : ℤ) ≤ b * (k : ℤ) := by
      rw [hr0] at hsq
      linarith
    have hqb : (q : ℤ) + (k : ℤ) ≤ b := le_of_mul_le_mul_right hmul (by omega)
    have hbnat : (q : ℤ) + (k : ℤ) ≤ (b.natAbs : ℤ) := hqb.trans (Int.le_natAbs (a := b))
    omega
  · have hr1 : 1 ≤ r := by omega
    have hmul : ((q : ℤ) + (k : ℤ)) * (k : ℤ) < b * (k : ℤ) := by linarith
    have hqb : (q : ℤ) + (k : ℤ) < b := lt_of_mul_lt_mul_right hmul (by omega)
    have hbnat : (q : ℤ) + (k : ℤ) + 1 ≤ (b.natAbs : ℤ) := by
      linarith [Int.le_natAbs (a := b)]
    omega

private lemma pure_inner_or_mixed_le_natAbs {n k x : ℕ} (hk : 2 ≤ k) (hsq : k ^ 2 ≤ n)
    (hx : x < n) {b : ℤ} (hmod : (b : ZMod n) * (k : ZMod n) = (x : ZMod n)) :
    min (gpPureInnerDist n k x) (gpMixedDist n k x + 2) ≤ b.natAbs := by
  have hcast : (((k : ℤ) * b : ℤ) : ZMod n) = ((x : ℤ) : ZMod n) := by
    push_cast
    linear_combination hmod
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  let m' : ℤ := -m
  have heq : (k : ℤ) * b = m' * (n : ℤ) + (x : ℤ) := by
    dsimp [m']; linarith
  by_cases hm0 : m' = 0
  · rw [hm0, zero_mul, zero_add] at heq
    have hb_nonneg : 0 ≤ b := by nlinarith
    have hb_eq : x = k * b.natAbs := by
      have : (k : ℤ) * (b.natAbs : ℤ) = (x : ℤ) := by
        rw [Int.natAbs_of_nonneg hb_nonneg]
        exact heq
      exact_mod_cast this.symm
    have hrem : x % k = 0 := by rw [hb_eq, Nat.mul_mod_right]
    have hdiv : x / k = b.natAbs := by rw [hb_eq, Nat.mul_div_right _ (by omega)]
    refine le_trans (min_le_left _ _) ?_
    rw [gpPureInnerDist_def]
    simp [hrem, hdiv]
  · by_cases hm1 : m' = -1
    · have heq' : (k : ℤ) * (-b) = ((n - x : ℕ) : ℤ) := by
        rw [hm1] at heq
        rw [Int.ofNat_sub hx.le]
        linarith
      have hb_nonneg : 0 ≤ -b := by nlinarith
      have hb_eq : n - x = k * b.natAbs := by
        have : (k : ℤ) * ((-b).natAbs : ℤ) = ((n - x : ℕ) : ℤ) := by
          rw [Int.natAbs_of_nonneg hb_nonneg]
          exact heq'
        have hnat : k * (-b).natAbs = n - x := by exact_mod_cast this
        simpa using hnat.symm
      have hrem : (n - x) % k = 0 := by rw [hb_eq, Nat.mul_mod_right]
      have hdiv : (n - x) / k = b.natAbs := by rw [hb_eq, Nat.mul_div_right _ (by omega)]
      refine le_trans (min_le_left _ _) ?_
      rw [gpPureInnerDist_def]
      simp [hrem, hdiv]
    · by_cases hmp : 1 ≤ m'
      · have hle : ((k ^ 2 + x : ℕ) : ℤ) ≤ (k : ℤ) * b := by
          have : (1 : ℤ) * (n : ℤ) ≤ m' * (n : ℤ) :=
            mul_le_mul_of_nonneg_right hmp (by positivity)
          have hsq' : ((k ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hsq
          push_cast
          linarith
        have h1 := gpStepCost_add_two_le_of_sq_add_le_mul hk hle
        refine le_trans (min_le_right _ _) ?_
        have : gpMixedDist n k x ≤ gpStepCost k x := min_le_left _ _
        omega
      · have hm2 : m' ≤ -2 := by omega
        have hle : ((k ^ 2 + (n - x) : ℕ) : ℤ) ≤ (k : ℤ) * (-b) := by
          have hsub : ((n - x : ℕ) : ℤ) = (n : ℤ) - (x : ℤ) := Int.ofNat_sub hx.le
          have hmn : (n : ℤ) ≤ (-m' - 1) * (n : ℤ) := by
            have : (1 : ℤ) ≤ -m' - 1 := by omega
            nlinarith
          have hsq' : ((k ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hsq
          push_cast
          linarith
        have h1 := gpStepCost_add_two_le_of_sq_add_le_mul hk hle
        rw [Int.natAbs_neg] at h1
        refine le_trans (min_le_right _ _) ?_
        have : gpMixedDist n k x ≤ gpStepCost k (n - x) := min_le_right _ _
        omega

/-! #### Main closed-form shortest-path theorems -/

/-- Closed-form shortest-path distance in `GP(n, k)` between `.inl 0` and `.inr x` when
`2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`, and `x < n`. -/
theorem dist_generalizedPetersenGraph_inl_zero_inr {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) :
    (generalizedPetersenGraph n k).dist (.inl 0) (.inr (x : ZMod n)) =
      gpMixedDist n k x + 1 := by
  apply le_antisymm (dist_inl_zero_inr_le_mixed hk hnk hx)
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inl 0) (.inr (x : ZMod n))
  obtain ⟨A, B, C, a, b, hlen, ha, hb, hidx, _, hc_opp, _⟩ := walk_decomposition p
  simp only [gpIdx, zero_add] at hidx
  have hC : 1 ≤ C := hc_opp (by simp [gpIsInner])
  have hAB : gpMixedDist n k x ≤ A + B :=
    (gpMixedDist_le_natAbs_add hk hsq hx hidx.symm).trans (Nat.add_le_add ha hb)
  omega

/-- Closed-form shortest-path distance in `GP(n, k)` between `.inr 0` and `.inl x` when
`2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`, and `x < n`. -/
theorem dist_generalizedPetersenGraph_inr_zero_inl {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) :
    (generalizedPetersenGraph n k).dist (.inr 0) (.inl (x : ZMod n)) =
      gpMixedDist n k x + 1 := by
  rw [dist_inr_zero_inl_eq_inl_zero_inr,
    dist_generalizedPetersenGraph_inl_zero_inr hk hnk hsq hx]

/-- Closed-form shortest-path distance in `GP(n, k)` between `.inl 0` and `.inl x` when
`2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`, and `x < n`. -/
theorem dist_generalizedPetersenGraph_inl_zero_inl {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) :
    (generalizedPetersenGraph n k).dist (.inl 0) (.inl (x : ZMod n)) =
      min (min x (n - x)) (gpMixedDist n k x + 2) := by
  have hn3 : 3 ≤ n := by omega
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  apply le_antisymm
  · refine le_min (le_min ?_ ?_) ?_
    · simpa using dist_outer_add_le (k := k) hn3 0 x
    · have hsub := dist_outer_sub_le (k := k) hn3 0 (n - x)
      simpa [zmod_neg_natCast_sub hx.le] using hsub
    · calc (generalizedPetersenGraph n k).dist (.inl 0) (.inl (x : ZMod n))
          ≤ (generalizedPetersenGraph n k).dist (.inl 0) (.inr (x : ZMod n)) +
              (generalizedPetersenGraph n k).dist (.inr (x : ZMod n)) (.inl (x : ZMod n)) :=
            hconn.dist_triangle
        _ = (gpMixedDist n k x + 1) + 1 := by
            rw [dist_generalizedPetersenGraph_inl_zero_inr hk hnk hsq hx,
              dist_generalizedPetersenGraph_spoke_symm]
        _ = gpMixedDist n k x + 2 := by omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inl 0) (.inl (x : ZMod n))
    obtain ⟨A, B, C, a, b, hlen, ha, hb, hidx, hc_out, _, _⟩ := walk_decomposition p
    simp only [gpIdx, zero_add] at hidx
    by_cases hB : 1 ≤ B
    · have hC : 2 ≤ C := hc_out ⟨rfl, rfl, hB⟩
      have hAB : gpMixedDist n k x ≤ A + B :=
        (gpMixedDist_le_natAbs_add hk hsq hx hidx.symm).trans (Nat.add_le_add ha hb)
      have : min (min x (n - x)) (gpMixedDist n k x + 2) ≤ gpMixedDist n k x + 2 :=
        min_le_right _ _
      omega
    · have hB0 : B = 0 := by omega
      have hb0 : b = 0 := Int.natAbs_eq_zero.mp (by omega)
      subst hb0
      simp only [Int.cast_zero, zero_mul, add_zero] at hidx
      have hcast : (a : ZMod n) = ((x : ℤ) : ZMod n) := by simpa using hidx.symm
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
      have hmin_a : min x (n - x) ≤ a.natAbs := by
        by_cases hm_le : m ≤ 0
        · have : (x : ℤ) ≤ a := by nlinarith
          have : (x : ℤ) ≤ (a.natAbs : ℤ) := this.trans (Int.le_natAbs (a := a))
          omega
        · have hm_pos : 1 ≤ m := by omega
          have hna : ((n - x : ℕ) : ℤ) ≤ -a := by
            rw [Int.ofNat_sub hx.le]
            nlinarith
          omega
      have : min (min x (n - x)) (gpMixedDist n k x + 2) ≤ min x (n - x) := min_le_left _ _
      omega

/-- Closed-form shortest-path distance in `GP(n, k)` between `.inr 0` and `.inr x` when
`2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`, and `x < n`. -/
theorem dist_generalizedPetersenGraph_inr_zero_inr {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) :
    (generalizedPetersenGraph n k).dist (.inr 0) (.inr (x : ZMod n)) =
      min (gpPureInnerDist n k x) (gpMixedDist n k x + 2) := by
  have hk1 : 1 ≤ k := by omega
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  apply le_antisymm
  · have hmix_ub : (generalizedPetersenGraph n k).dist (.inr 0) (.inr (x : ZMod n)) ≤
        gpMixedDist n k x + 2 := by
      calc (generalizedPetersenGraph n k).dist (.inr 0) (.inr (x : ZMod n))
          ≤ (generalizedPetersenGraph n k).dist (.inr 0) (.inl 0) +
              (generalizedPetersenGraph n k).dist (.inl 0) (.inr (x : ZMod n)) :=
            hconn.dist_triangle
        _ = 1 + (generalizedPetersenGraph n k).dist (.inl 0) (.inr (x : ZMod n)) := by
            rw [dist_generalizedPetersenGraph_spoke_symm]
        _ ≤ 1 + (gpMixedDist n k x + 1) := Nat.add_le_add_left
            (dist_inl_zero_inr_le_mixed hk hnk hx) 1
        _ = gpMixedDist n k x + 2 := by omega
    have hn_ub : (generalizedPetersenGraph n k).dist (.inr 0) (.inr (x : ZMod n)) ≤ n := by
      have hout : (generalizedPetersenGraph n k).dist (.inl 0) (.inl (x : ZMod n)) ≤
          min x (n - x) := by
        rw [dist_generalizedPetersenGraph_inl_zero_inl hk hnk hsq hx]
        exact min_le_left _ _
      have hvia : (generalizedPetersenGraph n k).dist (.inr 0) (.inr (x : ZMod n)) ≤
          1 + (min x (n - x) + 1) := by
        calc (generalizedPetersenGraph n k).dist (.inr 0) (.inr (x : ZMod n))
            ≤ (generalizedPetersenGraph n k).dist (.inr 0) (.inl 0) +
                ((generalizedPetersenGraph n k).dist (.inl 0) (.inl (x : ZMod n)) +
                  (generalizedPetersenGraph n k).dist (.inl (x : ZMod n)) (.inr (x : ZMod n))) :=
              hconn.dist_triangle.trans (Nat.add_le_add_left hconn.dist_triangle _)
          _ = 1 + ((generalizedPetersenGraph n k).dist (.inl 0) (.inl (x : ZMod n)) + 1) := by
              rw [dist_generalizedPetersenGraph_spoke_symm, dist_generalizedPetersenGraph_spoke]
          _ ≤ 1 + (min x (n - x) + 1) := Nat.add_le_add_left (Nat.add_le_add_right hout 1) 1
      omega
    refine le_min ?_ hmix_ub
    rw [gpPureInnerDist_def]
    refine le_min ?_ ?_
    · split_ifs with hmod
      · have hx_eq : x = (x / k) * k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
        have hstep := dist_inner_add_le hk1 hnk 0 (x / k)
        have hcast : (0 : ZMod n) + ((x / k : ℕ) : ZMod n) * (k : ZMod n) = (x : ZMod n) := by
          conv_rhs => rw [hx_eq]
          push_cast
          ring
        rwa [hcast] at hstep
      · exact hn_ub
    · split_ifs with hmod
      · have hnx_eq : n - x = ((n - x) / k) * k :=
          (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
        have href := (gpReflect n k).dist_eq (.inr 0) (.inr ((n - x : ℕ) : ZMod n))
        simp only [gpReflect_apply_inr, neg_zero, zmod_neg_natCast_sub hx.le] at href
        rw [href]
        have hstep := dist_inner_add_le hk1 hnk 0 ((n - x) / k)
        have hcast :
            (0 : ZMod n) + (((n - x) / k : ℕ) : ZMod n) * (k : ZMod n) =
              ((n - x : ℕ) : ZMod n) := by
          conv_rhs => rw [hnx_eq]
          push_cast
          ring
        rwa [hcast] at hstep
      · exact hn_ub
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inr 0) (.inr (x : ZMod n))
    obtain ⟨A, B, C, a, b, hlen, ha, hb, hidx, _, _, hc_in⟩ := walk_decomposition p
    simp only [gpIdx, zero_add] at hidx
    by_cases hC2 : 2 ≤ C
    · have hAB : gpMixedDist n k x ≤ A + B :=
        (gpMixedDist_le_natAbs_add hk hsq hx hidx.symm).trans (Nat.add_le_add ha hb)
      have : min (gpPureInnerDist n k x) (gpMixedDist n k x + 2) ≤ gpMixedDist n k x + 2 :=
        min_le_right _ _
      omega
    · by_cases hA : 1 ≤ A
      · exact absurd (hc_in ⟨rfl, rfl, hA⟩) hC2
      · have hA0 : A = 0 := by omega
        have ha0 : a = 0 := Int.natAbs_eq_zero.mp (by omega)
        subst ha0
        simp only [Int.cast_zero, zero_add] at hidx
        have hpb := pure_inner_or_mixed_le_natAbs hk hsq hx hidx.symm
        omega

/-- Shifted closed-form distance in `GP(n, k)` between `.inl i` and `.inl (i + x)`. -/
theorem dist_generalizedPetersenGraph_inl_add_inl {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inl i) (.inl (i + (x : ZMod n))) =
      min (min x (n - x)) (gpMixedDist n k x + 2) := by
  have h := (gpShift n k i).dist_eq (.inl 0) (.inl (x : ZMod n))
  simp only [gpShift_apply_inl, zero_add] at h
  rw [add_comm (x : ZMod n) i] at h
  rw [h, dist_generalizedPetersenGraph_inl_zero_inl hk hnk hsq hx]

/-- Shifted closed-form distance in `GP(n, k)` between `.inl i` and `.inr (i + x)`. -/
theorem dist_generalizedPetersenGraph_inl_add_inr {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inl i) (.inr (i + (x : ZMod n))) =
      gpMixedDist n k x + 1 := by
  have h := (gpShift n k i).dist_eq (.inl 0) (.inr (x : ZMod n))
  simp only [gpShift_apply_inl, gpShift_apply_inr, zero_add] at h
  rw [add_comm (x : ZMod n) i] at h
  rw [h, dist_generalizedPetersenGraph_inl_zero_inr hk hnk hsq hx]

/-- Shifted closed-form distance in `GP(n, k)` between `.inr i` and `.inl (i + x)`. -/
theorem dist_generalizedPetersenGraph_inr_add_inl {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr i) (.inl (i + (x : ZMod n))) =
      gpMixedDist n k x + 1 := by
  have h := (gpShift n k i).dist_eq (.inr 0) (.inl (x : ZMod n))
  simp only [gpShift_apply_inr, gpShift_apply_inl, zero_add] at h
  rw [add_comm (x : ZMod n) i] at h
  rw [h, dist_generalizedPetersenGraph_inr_zero_inl hk hnk hsq hx]

/-- Shifted closed-form distance in `GP(n, k)` between `.inr i` and `.inr (i + x)`. -/
theorem dist_generalizedPetersenGraph_inr_add_inr {n k x : ℕ} (hk : 2 ≤ k) (hnk : 2 * k < n)
    (hsq : k ^ 2 ≤ n) (hx : x < n) (i : ZMod n) :
    (generalizedPetersenGraph n k).dist (.inr i) (.inr (i + (x : ZMod n))) =
      min (gpPureInnerDist n k x) (gpMixedDist n k x + 2) := by
  have h := (gpShift n k i).dist_eq (.inr 0) (.inr (x : ZMod n))
  simp only [gpShift_apply_inr, zero_add] at h
  rw [add_comm (x : ZMod n) i] at h
  rw [h, dist_generalizedPetersenGraph_inr_zero_inr hk hnk hsq hx]

/-! #### Concrete Diameter Evaluations on `GP(5, 2)` and `GP(6, 2)` -/

private lemma dist_generalizedPetersenGraph_le_of_zero {n k d : ℕ} (hn : 1 ≤ n)
    (huu : ∀ x < n, (generalizedPetersenGraph n k).dist (.inl 0) (.inl (x : ZMod n)) ≤ d)
    (huv : ∀ x < n, (generalizedPetersenGraph n k).dist (.inl 0) (.inr (x : ZMod n)) ≤ d)
    (hvv : ∀ x < n, (generalizedPetersenGraph n k).dist (.inr 0) (.inr (x : ZMod n)) ≤ d)
    (u v : ZMod n ⊕ ZMod n) :
    (generalizedPetersenGraph n k).dist u v ≤ d := by
  have : NeZero n := ⟨by omega⟩
  rcases u with i | i <;> rcases v with j | j
  · have h := (gpShift n k (-i)).dist_eq (.inl i) (.inl j)
    simp only [gpShift_apply_inl, add_neg_cancel] at h
    rw [← h, ← ZMod.natCast_zmod_val (j + -i)]
    exact huu _ (ZMod.val_lt _)
  · have h := (gpShift n k (-i)).dist_eq (.inl i) (.inr j)
    simp only [gpShift_apply_inl, gpShift_apply_inr, add_neg_cancel] at h
    rw [← h, ← ZMod.natCast_zmod_val (j + -i)]
    exact huv _ (ZMod.val_lt _)
  · rw [dist_comm]
    have h := (gpShift n k (-j)).dist_eq (.inl j) (.inr i)
    simp only [gpShift_apply_inl, gpShift_apply_inr, add_neg_cancel] at h
    rw [← h, ← ZMod.natCast_zmod_val (i + -j)]
    exact huv _ (ZMod.val_lt _)
  · have h := (gpShift n k (-i)).dist_eq (.inr i) (.inr j)
    simp only [gpShift_apply_inr, add_neg_cancel] at h
    rw [← h, ← ZMod.natCast_zmod_val (j + -i)]
    exact hvv _ (ZMod.val_lt _)

private lemma diam_generalizedPetersenGraph_le_of_dist_le {n k d : ℕ} (hn : 1 ≤ n)
    (h : ∀ u v, (generalizedPetersenGraph n k).dist u v ≤ d) :
    (generalizedPetersenGraph n k).diam ≤ d := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, v, huv⟩ := (generalizedPetersenGraph n k).exists_dist_eq_diam
  rw [← huv]
  exact h u v

/-- The classical Petersen graph `GP(5, 2)` has exact diameter `2`. -/
theorem diam_generalizedPetersenGraph_five_two :
    (generalizedPetersenGraph 5 2).diam = 2 := by
  apply le_antisymm ?_ (two_le_diam_generalizedPetersenGraph (by decide))
  refine diam_generalizedPetersenGraph_le_of_dist_le (by decide)
    (dist_generalizedPetersenGraph_le_of_zero (by decide) ?_ ?_ ?_)
  · intro x hx
    rw [dist_generalizedPetersenGraph_inl_zero_inl (by decide) (by decide) (by decide) hx]
    interval_cases x <;> decide
  · intro x hx
    rw [dist_generalizedPetersenGraph_inl_zero_inr (by decide) (by decide) (by decide) hx]
    interval_cases x <;> decide
  · intro x hx
    rw [dist_generalizedPetersenGraph_inr_zero_inr (by decide) (by decide) (by decide) hx]
    interval_cases x <;> decide

/-- The Dürer graph `GP(6, 2)` has exact diameter `4`. -/
theorem diam_generalizedPetersenGraph_six_two :
    (generalizedPetersenGraph 6 2).diam = 4 := by
  apply le_antisymm
  · refine diam_generalizedPetersenGraph_le_of_dist_le (by decide)
      (dist_generalizedPetersenGraph_le_of_zero (by decide) ?_ ?_ ?_)
    · intro x hx
      rw [dist_generalizedPetersenGraph_inl_zero_inl (by decide) (by decide) (by decide) hx]
      interval_cases x <;> decide
    · intro x hx
      rw [dist_generalizedPetersenGraph_inl_zero_inr (by decide) (by decide) (by decide) hx]
      interval_cases x <;> decide
    · intro x hx
      rw [dist_generalizedPetersenGraph_inr_zero_inr (by decide) (by decide) (by decide) hx]
      interval_cases x <;> decide
  · have : NeZero 6 := inferInstance
    have hconn := connected_generalizedPetersenGraph (n := 6) (k := 2) (by decide)
    have htop : (generalizedPetersenGraph 6 2).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    calc 4 = (generalizedPetersenGraph 6 2).dist (.inr 0) (.inr ((3 : ℕ) : ZMod 6)) := by
          rw [dist_generalizedPetersenGraph_inr_zero_inr (by decide) (by decide) (by decide)
            (by decide : 3 < 6)]
          decide
      _ ≤ (generalizedPetersenGraph 6 2).diam := dist_le_diam htop

end ClosedFormDistances

end SimpleGraph
