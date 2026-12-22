module

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Basic Feasible Solutions, Polyhedral Extreme Points, and Carathéodory Purification

This module develops the algebraic and polyhedral theory of basic feasible solutions and basic
optimal solutions for linear programs over linearly ordered fields `K`, forming the geometric
backbone of simplex bases and Dantzig–Wolfe column generation:

1. **Positive-coordinate support (`posCoords`) and unit simplex**: finite support `{j | 0 < x j}`
   of strictly positive entries, vanishing criteria and positive/convex-combination support union
   on the nonnegative orthant, unit-simplex coordinate bounds and nonemptiness, bidirectional
   singleton-support and extreme-point characterizations on the unit simplex, and block cardinality
   additivity under `Sum.elim`.
2. **Basic feasible and basic optimal solutions (`IsBasicFeasible`, `IsBasicOptimal`)**: column
   linear independence over `{j // 0 < x j}`, nullspace characterization (`A *ᵥ w = 0` on the
   positive support implies `w = 0`), and basic optimality.
3. **Polyhedral extreme-point equivalence, rank sparsity, and binomial bounds**: equivalence
   between `IsBasicFeasible A b x`, membership in
   `Set.extremePoints K {x | IsPrimalFeasible A b x}`, and midpoint extremality; rank and
   dimension sparsity `(posCoords x).card ≤ A.rank ≤ min (Fintype.card m) (Fintype.card n)`;
   injectivity of `posCoords` on basic feasible solutions; and finiteness with explicit binomial
   sum and `2 ^ Fintype.card n` cardinality bounds.
4. **Carathéodory purification and the fundamental theorem of LP**: single-step nullspace support
   reduction (`exists_purification_step_of_not_isBasicFeasible`), strong-induction purification
   under support-restricted or global objective lower bounds
   (`exists_isBasicFeasible_subset_of_bddBelow_on_posCoords`,
   `exists_isBasicFeasible_subset_of_bddBelow`), basic feasibility from primal feasibility
   (`exists_isBasicFeasible_of_isPrimalFeasible`), purification of primal optimal solutions
   (`exists_isBasicOptimal_of_isPrimalOptimal`), and attainment of a basic optimal solution under
   boundedness below (`exists_isBasicOptimal_of_bddBelow`).
5. **Mixed equality/inequality slack bijection, tight-row sparsity, and LP attainment**: mixed
   primal feasibility (`IsMixedPrimalFeasible`), standard-form surplus matrix (`mixedSlackMatrix`),
   extreme-point equivalence (`mem_extremePoints_mixedFeasible_iff`), joint primal-plus-surplus and
   tight-inequality row sparsity (`card_posCoords_add_slack_le_of_mem_extremePoints_mixedFeasible`,
   `card_posCoords_le_of_mem_extremePoints_mixedFeasible`,
   `card_posCoords_le_add_tight_of_mem_extremePoints_mixedFeasible`), finiteness, and attainment of
   an extreme-point minimizer (`exists_mem_extremePoints_mixedFeasible_isMinOn_of_bddBelow`).
6. **Nontrivial `Fin 2` / `Fin 3` benchmarks**: separation between primal feasibility and basic
   feasibility on the unit simplex, and sharpness witnesses attaining `(posCoords x).card = 2`.

## Main declarations

- `PaperLib.LinearProgramming.posCoords`,
  `PaperLib.LinearProgramming.posCoords_eq_empty_iff_of_nonneg`,
  `PaperLib.LinearProgramming.posCoords_smul_add_smul`,
  `PaperLib.LinearProgramming.posCoords_one_sub_smul_add_smul`,
  `PaperLib.LinearProgramming.posCoords_nonempty_of_sum_pos`,
  `PaperLib.LinearProgramming.posCoords_nonempty_of_sum_eq_one`,
  `PaperLib.LinearProgramming.le_one_of_nonneg_of_sum_eq_one`,
  `PaperLib.LinearProgramming.eq_one_of_card_posCoords_eq_one`,
  `PaperLib.LinearProgramming.sum_smul_eq_of_card_posCoords_eq_one`,
  `PaperLib.LinearProgramming.posCoords_single_one`,
  `PaperLib.LinearProgramming.card_posCoords_eq_one_iff_existsUnique_eq_one`,
  `PaperLib.LinearProgramming.card_posCoords_eq_one_iff_existsUnique_single`,
  `PaperLib.LinearProgramming.mem_extremePoints_unitSimplex_iff`,
  `PaperLib.LinearProgramming.extremePoints_unitSimplex_eq_range_single`,
  `PaperLib.LinearProgramming.card_posCoords_sumElim`.
- `PaperLib.LinearProgramming.IsBasicFeasible`,
  `PaperLib.LinearProgramming.isBasicFeasible_iff_ker_zero`,
  `PaperLib.LinearProgramming.IsBasicOptimal`.
- `PaperLib.LinearProgramming.isBasicFeasible_iff_mem_extremePoints`,
  `PaperLib.LinearProgramming.isBasicFeasible_iff_midpoint_extreme`,
  `PaperLib.LinearProgramming.IsBasicFeasible.card_posCoords_le_rank`,
  `PaperLib.LinearProgramming.rank_le_min_card`,
  `PaperLib.LinearProgramming.IsBasicFeasible.card_posCoords_le_min`,
  `PaperLib.LinearProgramming.IsBasicFeasible.card_posCoords_le`,
  `PaperLib.LinearProgramming.card_posCoords_le_of_mem_extremePoints`,
  `PaperLib.LinearProgramming.injOn_posCoords_setOf_isBasicFeasible`,
  `PaperLib.LinearProgramming.finite_setOf_isBasicFeasible`,
  `PaperLib.LinearProgramming.ncard_setOf_isBasicFeasible_le`,
  `PaperLib.LinearProgramming.ncard_setOf_isBasicFeasible_le_two_pow`,
  `PaperLib.LinearProgramming.finite_extremePoints_setOf_isPrimalFeasible`,
  `PaperLib.LinearProgramming.ncard_extremePoints_setOf_isPrimalFeasible_le`,
  `PaperLib.LinearProgramming.ncard_extremePoints_setOf_isPrimalFeasible_le_two_pow`.
- `PaperLib.LinearProgramming.exists_purification_step_of_not_isBasicFeasible`,
  `PaperLib.LinearProgramming.exists_isBasicFeasible_subset_of_bddBelow_on_posCoords`,
  `PaperLib.LinearProgramming.exists_isBasicFeasible_subset_of_bddBelow`,
  `PaperLib.LinearProgramming.exists_isBasicFeasible_of_isPrimalFeasible`,
  `PaperLib.LinearProgramming.exists_isBasicOptimal_of_isPrimalOptimal`,
  `PaperLib.LinearProgramming.exists_isBasicOptimal_of_bddBelow`.
- `PaperLib.LinearProgramming.IsMixedPrimalFeasible`,
  `PaperLib.LinearProgramming.mixedSlackMatrix`,
  `PaperLib.LinearProgramming.isPrimalFeasible_mixedSlackMatrix_iff`,
  `PaperLib.LinearProgramming.mem_extremePoints_mixedFeasible_iff`,
  `PaperLib.LinearProgramming.card_posCoords_add_slack_le_of_mem_extremePoints_mixedFeasible`,
  `PaperLib.LinearProgramming.card_posCoords_le_of_mem_extremePoints_mixedFeasible`,
  `PaperLib.LinearProgramming.card_posCoords_le_add_tight_of_mem_extremePoints_mixedFeasible`,
  `PaperLib.LinearProgramming.finite_extremePoints_mixedFeasible`,
  `PaperLib.LinearProgramming.exists_mem_extremePoints_mixedFeasible_isMinOn_of_bddBelow`.

## References

* Nagisa Sugishita, Andreas Grothey, Ken McKinnon, *Primal heuristics for Dantzig-Wolfe
  decomposition for unit commitment*, arXiv:2110.12531 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open LinearProgramming

namespace PaperLib.LinearProgramming

/-! ### 1. Positive-coordinate support (`posCoords`) -/

section PosCoordsBasic
variable {n K : Type*} [Fintype n]

/-- Finite set of coordinates `j : n` where `0 < x j`. -/
noncomputable def posCoords [Zero K] [LT K] (x : n → K) : Finset n :=
  @Finset.filter n (fun j ↦ 0 < x j) (Classical.decPred _) Finset.univ

lemma posCoords_def [Zero K] [LT K] (x : n → K) :
    posCoords x = @Finset.filter n (fun j ↦ 0 < x j) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] lemma mem_posCoords_iff [Zero K] [LT K] {x : n → K} {j : n} :
    j ∈ posCoords x ↔ 0 < x j := by
  simp [posCoords_def]

@[simp] lemma posCoords_zero [Zero K] [Preorder K] : posCoords (0 : n → K) = ∅ := by
  ext j
  simp

/-- For a coordinatewise nonnegative vector `x`, `j ∈ posCoords x` holds iff `x j ≠ 0`. -/
theorem mem_posCoords_iff_ne_zero_of_nonneg [Zero K] [PartialOrder K] {x : n → K}
    (hx : ∀ j, 0 ≤ x j) {j : n} : j ∈ posCoords x ↔ x j ≠ 0 := by
  rw [mem_posCoords_iff]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hx j) hne.symm⟩

/-- For a coordinatewise nonnegative vector `x`, `j ∉ posCoords x` holds iff `x j = 0`. -/
theorem notMem_posCoords_iff_eq_zero_of_nonneg [Zero K] [PartialOrder K] {x : n → K}
    (hx : ∀ j, 0 ≤ x j) {j : n} : j ∉ posCoords x ↔ x j = 0 := by
  rw [mem_posCoords_iff_ne_zero_of_nonneg hx, not_not]

/-- For a coordinatewise nonnegative vector `x`, `posCoords x = ∅` if and only if `x = 0`. -/
theorem posCoords_eq_empty_iff_of_nonneg [Zero K] [PartialOrder K] {x : n → K}
    (hx : ∀ j, 0 ≤ x j) : posCoords x = ∅ ↔ x = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ funext fun j ↦ (notMem_posCoords_iff_eq_zero_of_nonneg hx).mp (h j), ?_⟩
  rintro rfl j
  simp

/-- If `posCoords x` has cardinality `1`, then there is a unique index `j` with `0 < x j`. -/
theorem existsUnique_pos_of_card_posCoords_eq_one [Zero K] [LT K] {x : n → K}
    (hcard : (posCoords x).card = 1) : ∃! j, 0 < x j := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j, ?_, fun k hk ↦ ?_⟩
  · exact mem_posCoords_iff.mp (hj ▸ Finset.mem_singleton_self j)
  · have hk' : k ∈ posCoords x := mem_posCoords_iff.mpr hk
    exact Finset.mem_singleton.mp (hj ▸ hk')

/-- If `x` is coordinatewise nonnegative, `(posCoords x).card = 1`, and `0 < x j`, then every
other coordinate `k ≠ j` vanishes. -/
theorem eq_zero_of_card_posCoords_eq_one [Zero K] [PartialOrder K] {x : n → K} {j k : n}
    (hx : ∀ i, 0 ≤ x i) (hcard : (posCoords x).card = 1) (hj : 0 < x j) (hk : k ≠ j) :
    x k = 0 := by
  obtain ⟨j₀, _, huniq⟩ := existsUnique_pos_of_card_posCoords_eq_one hcard
  have hjj₀ : j = j₀ := huniq j hj
  rw [← notMem_posCoords_iff_eq_zero_of_nonneg hx, mem_posCoords_iff]
  intro hpos
  exact hk ((huniq k hpos).trans hjj₀.symm)

end PosCoordsBasic

section PosCoordsSum
variable {n K : Type*} [Fintype n]

/-- For a coordinatewise nonnegative vector `x`, summing `x` over `posCoords x` agrees with the
full sum over `n`. -/
theorem sum_posCoords_eq_sum_of_nonneg [AddCommMonoid K] [PartialOrder K] {x : n → K}
    (hx : ∀ j, 0 ≤ x j) : ∑ j ∈ posCoords x, x j = ∑ j, x j :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ hj ↦
    (notMem_posCoords_iff_eq_zero_of_nonneg hx).mp hj

/-- If `x` is coordinatewise nonnegative and `0 < ∑ j, x j`, then `posCoords x` is nonempty. -/
theorem posCoords_nonempty_of_sum_pos [AddCommMonoid K] [PartialOrder K] {x : n → K}
    (hx : ∀ j, 0 ≤ x j) (hsum : 0 < ∑ j, x j) : (posCoords x).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro hemp
  rw [(posCoords_eq_empty_iff_of_nonneg hx).mp hemp] at hsum
  simp at hsum

/-- If `x` is coordinatewise nonnegative and `0 < ∑ j, x j`, then `1 ≤ (posCoords x).card`. -/
theorem one_le_card_posCoords_of_sum_pos [AddCommMonoid K] [PartialOrder K] {x : n → K}
    (hx : ∀ j, 0 ≤ x j) (hsum : 0 < ∑ j, x j) : 1 ≤ (posCoords x).card :=
  (posCoords_nonempty_of_sum_pos hx hsum).card_pos

/-- Over a nontrivial ordered semiring, any nonnegative vector summing to `1` has nonempty
`posCoords`. -/
theorem posCoords_nonempty_of_sum_eq_one [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [Nontrivial K] {x : n → K} (hx : ∀ j, 0 ≤ x j) (hsum : ∑ j, x j = 1) :
    (posCoords x).Nonempty :=
  posCoords_nonempty_of_sum_pos hx (hsum.symm ▸ zero_lt_one)

/-- Over a nontrivial ordered semiring, any nonnegative vector summing to `1` satisfies
`1 ≤ (posCoords x).card`. -/
theorem one_le_card_posCoords_of_sum_eq_one [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [Nontrivial K] {x : n → K} (hx : ∀ j, 0 ≤ x j) (hsum : ∑ j, x j = 1) :
    1 ≤ (posCoords x).card :=
  (posCoords_nonempty_of_sum_eq_one hx hsum).card_pos

/-- Every coordinate of a nonnegative vector summing to `1` is bounded above by `1`. -/
theorem le_one_of_nonneg_of_sum_eq_one [AddCommMonoid K] [One K] [PartialOrder K]
    [IsOrderedAddMonoid K] {x : n → K} (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 1) (j : n) :
    x j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hx k) (Finset.mem_univ j)).trans_eq hsum

/-- If `x` is coordinatewise nonnegative with `∑ k, x k = 1` and `(posCoords x).card = 1`, then
its unique positive coordinate `j` (`0 < x j`) satisfies `x j = 1`. -/
theorem eq_one_of_card_posCoords_eq_one [AddCommMonoid K] [One K] [PartialOrder K] {x : n → K}
    {j : n} (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 1) (hcard : (posCoords x).card = 1)
    (hj : 0 < x j) : x j = 1 :=
  (Finset.sum_eq_single j
    (fun _ _ hkj ↦ eq_zero_of_card_posCoords_eq_one hx hcard hj hkj)
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ j)))).symm.trans hsum

/-- For a coordinatewise nonnegative scalar vector `x`, the linear combination over `posCoords x`
equals the full linear combination over `n`. -/
theorem sum_posCoords_smul_eq_sum_of_nonneg {V : Type*} [Semiring K] [PartialOrder K]
    [AddCommMonoid V] [Module K V] {x : n → K} (hx : ∀ j, 0 ≤ x j) (v : n → V) :
    ∑ j ∈ posCoords x, x j • v j = ∑ j, x j • v j :=
  Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
    rw [(notMem_posCoords_iff_eq_zero_of_nonneg hx).mp hk, zero_smul]

/-- If `x` is coordinatewise nonnegative with `∑ k, x k = 1`, `(posCoords x).card = 1`, and
`0 < x j`, then `∑ k, x k • v k = v j` in any `K`-module `V`. -/
theorem sum_smul_eq_of_card_posCoords_eq_one {V : Type*} [Semiring K] [PartialOrder K]
    [AddCommMonoid V] [Module K V] {x : n → K} {j : n} (hx : ∀ k, 0 ≤ x k)
    (hsum : ∑ k, x k = 1) (hcard : (posCoords x).card = 1) (hj : 0 < x j) (v : n → V) :
    ∑ k, x k • v k = v j := by
  rw [Finset.sum_eq_single j]
  · rw [eq_one_of_card_posCoords_eq_one hx hsum hcard hj, one_smul]
  · intro k _ hkj
    rw [eq_zero_of_card_posCoords_eq_one hx hcard hj hkj, zero_smul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-- Positive-coordinate support of a positive linear combination `a • y + b • z` (`0 < a`, `0 < b`)
of coordinatewise nonnegative vectors `y, z` equals `posCoords y ∪ posCoords z`. -/
theorem posCoords_smul_add_smul [DecidableEq n] [Semiring K] [PartialOrder K]
    [IsStrictOrderedRing K] {y z : n → K} {a b : K} (hy : ∀ j, 0 ≤ y j) (hz : ∀ j, 0 ≤ z j)
    (ha : 0 < a) (hb : 0 < b) :
    posCoords (a • y + b • z) = posCoords y ∪ posCoords z := by
  ext j
  simp only [mem_posCoords_iff, Finset.mem_union, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro hpos
    by_cases hy0 : y j = 0
    · rw [hy0, mul_zero, zero_add] at hpos
      by_cases hz0 : z j = 0
      · rw [hz0, mul_zero] at hpos
        exact False.elim (lt_irrefl 0 hpos)
      · exact Or.inr (lt_of_le_of_ne (hz j) (Ne.symm hz0))
    · exact Or.inl (lt_of_le_of_ne (hy j) (Ne.symm hy0))
  · rintro (hyj | hzj)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hyj) (mul_nonneg hb.le (hz j))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hy j)) (mul_pos hb hzj)

/-- Positive-coordinate support of a strict convex combination `(1 - t) • y + t • z` (`0 < t < 1`)
of coordinatewise nonnegative vectors `y, z` equals `posCoords y ∪ posCoords z`. -/
theorem posCoords_one_sub_smul_add_smul [DecidableEq n] [Ring K] [PartialOrder K]
    [IsStrictOrderedRing K] {y z : n → K} {t : K} (hy : ∀ j, 0 ≤ y j) (hz : ∀ j, 0 ≤ z j)
    (ht0 : 0 < t) (ht1 : t < 1) :
    posCoords ((1 - t) • y + t • z) = posCoords y ∪ posCoords z :=
  posCoords_smul_add_smul hy hz (sub_pos.mpr ht1) ht0

/-- Over a nontrivial ordered semiring, the standard basis vector `Pi.single j 1` has
positive-coordinate support `{j}`. -/
@[simp] theorem posCoords_single_one [DecidableEq n] [Semiring K] [PartialOrder K]
    [IsOrderedRing K] [Nontrivial K] (j : n) :
    posCoords (Pi.single j (1 : K)) = {j} := by
  ext k
  rw [mem_posCoords_iff, Finset.mem_singleton]
  obtain rfl | hkj := eq_or_ne k j
  · simp [zero_lt_one]
  · simp [hkj]

/-- On the unit simplex, `(posCoords x).card = 1` holds if and only if there exists a unique
coordinate `j` with `x j = 1` and `x k = 0` for all `k ≠ j`. -/
theorem card_posCoords_eq_one_iff_existsUnique_eq_one [Semiring K] [PartialOrder K]
    [IsOrderedRing K] [Nontrivial K] {x : n → K} (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 1) :
    (posCoords x).card = 1 ↔ ∃! j : n, x j = 1 ∧ ∀ k ≠ j, x k = 0 := by
  constructor
  · intro hcard
    obtain ⟨j, hj, huniq⟩ := existsUnique_pos_of_card_posCoords_eq_one hcard
    refine ⟨j, ⟨eq_one_of_card_posCoords_eq_one hx hsum hcard hj,
      fun k hkj ↦ eq_zero_of_card_posCoords_eq_one hx hcard hj hkj⟩, fun j' ⟨hj'1, _⟩ ↦ ?_⟩
    exact huniq j' (by dsimp only; rw [hj'1]; exact zero_lt_one)
  · rintro ⟨j, ⟨hj1, hj0⟩, _⟩
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext k
    rw [mem_posCoords_iff, Finset.mem_singleton]
    by_cases hkj : k = j
    · subst hkj
      simp [hj1, zero_lt_one]
    · simp [hj0 k hkj, hkj]

/-- On the unit simplex, `(posCoords x).card = 1` holds if and only if there exists a unique
coordinate `j` such that `x = Pi.single j 1`. -/
theorem card_posCoords_eq_one_iff_existsUnique_single [DecidableEq n] [Semiring K]
    [PartialOrder K] [IsOrderedRing K] [Nontrivial K] {x : n → K} (hx : ∀ k, 0 ≤ x k)
    (hsum : ∑ k, x k = 1) :
    (posCoords x).card = 1 ↔ ∃! j : n, x = Pi.single j 1 := by
  rw [card_posCoords_eq_one_iff_existsUnique_eq_one hx hsum]
  refine existsUnique_congr fun j ↦ ?_
  constructor
  · rintro ⟨hj1, hj0⟩
    ext k
    obtain rfl | hkj := eq_or_ne k j
    · simp [hj1]
    · simp [hj0 k hkj, hkj]
  · rintro rfl
    exact ⟨Pi.single_eq_same j 1, fun k hkj ↦ Pi.single_eq_of_ne hkj 1⟩

end PosCoordsSum

section PosCoordsSumElim

private lemma card_posCoords_eq_card_subtype {α K : Type*} [Fintype α] [Zero K] [LT K]
    (v : α → K) :
    (posCoords v).card = @Fintype.card {a : α // 0 < v a} (by classical infer_instance) := by
  classical
  exact (Fintype.card_of_subtype (posCoords v) fun _ ↦ mem_posCoords_iff).symm

/-- Cardinality of `posCoords` on a block vector `Sum.elim x s` splits as the sum of block
cardinalities. -/
@[simp] theorem card_posCoords_sumElim {n₁ n₂ K : Type*} [Fintype n₁] [Fintype n₂] [Zero K] [LT K]
    (x : n₁ → K) (s : n₂ → K) :
    (posCoords (Sum.elim x s)).card = (posCoords x).card + (posCoords s).card := by
  classical
  rw [card_posCoords_eq_card_subtype (Sum.elim x s), card_posCoords_eq_card_subtype x,
    card_posCoords_eq_card_subtype s, ← Fintype.card_sum]
  exact Fintype.card_congr
    { toFun := fun k ↦ match k with
        | ⟨.inl j, hj⟩ => .inl ⟨j, hj⟩
        | ⟨.inr i, hi⟩ => .inr ⟨i, hi⟩
      invFun := fun k ↦ match k with
        | .inl ⟨j, hj⟩ => ⟨.inl j, hj⟩
        | .inr ⟨i, hi⟩ => ⟨.inr i, hi⟩
      left_inv := by rintro ⟨j | i, _⟩ <;> rfl
      right_inv := by rintro (⟨j, _⟩ | ⟨i, _⟩) <;> rfl }

end PosCoordsSumElim

/-! ### 2. Basic feasible and basic optimal solutions -/

section BasicDefs
variable {m n K : Type*} [Fintype n] [CommRing K] [PartialOrder K]

/-- A vector `x` is a *basic feasible solution* of the standard-form LP `A *ᵥ x = b, x ≥ 0` if `x`
is primal feasible and the columns of `A` indexed by `{j : n // 0 < x j}` are linearly independent
over `K`. -/
def IsBasicFeasible (A : Matrix m n K) (b : m → K) (x : n → K) : Prop :=
  IsPrimalFeasible A b x ∧ LinearIndependent K (fun j : {j : n // 0 < x j} ↦ fun i : m ↦ A i j.val)

lemma isBasicFeasible_def (A : Matrix m n K) (b : m → K) (x : n → K) :
    IsBasicFeasible A b x =
      (IsPrimalFeasible A b x ∧
        LinearIndependent K (fun j : {j : n // 0 < x j} ↦ fun i : m ↦ A i j.val)) := by rfl

variable {A : Matrix m n K} {b : m → K} {c x : n → K}

@[simp, grind =] lemma isBasicFeasible_iff :
    IsBasicFeasible A b x ↔
      IsPrimalFeasible A b x ∧
        LinearIndependent K (fun j : {j : n // 0 < x j} ↦ fun i : m ↦ A i j.val) := .rfl

/-- Every basic feasible solution is primal feasible. -/
theorem IsBasicFeasible.isPrimalFeasible (hx : IsBasicFeasible A b x) :
    IsPrimalFeasible A b x := hx.1

/-- The columns of `A` indexed by the strictly positive coordinates of a basic feasible solution
are linearly independent. -/
theorem IsBasicFeasible.linearIndependent (hx : IsBasicFeasible A b x) :
    LinearIndependent K (fun j : {j : n // 0 < x j} ↦ fun i : m ↦ A i j.val) := hx.2

/-- **Nullspace characterization of basic feasibility**: `x` is basic feasible if and only if `x`
is primal feasible and the only vector `w : n → K` in `ker (A *ᵥ ·)` vanishing wherever `x j = 0`
is `w = 0`. -/
theorem isBasicFeasible_iff_ker_zero :
    IsBasicFeasible A b x ↔
      IsPrimalFeasible A b x ∧ ∀ w : n → K, A *ᵥ w = 0 → (∀ j, x j = 0 → w j = 0) → w = 0 := by
  classical
  rw [isBasicFeasible_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli w hAw hw0
    have hw_sub : ∑ j : {j : n // 0 < x j}, w j.val • (fun i : m ↦ A i j.val) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsum : ∑ j : {j : n // 0 < x j}, w j.val * A i j.val = ∑ j : n, A i j * w j := by
        rw [← Finset.sum_subtype (posCoords x) (fun _ ↦ mem_posCoords_iff)
          (fun j ↦ w j * A i j)]
        calc ∑ j ∈ posCoords x, w j * A i j
            = ∑ j ∈ posCoords x, A i j * w j :=
              Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          _ = ∑ j : n, A i j * w j :=
              Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
                rw [hw0 j ((notMem_posCoords_iff_eq_zero_of_nonneg hx.nonneg).mp hj), mul_zero]
      exact hsum.trans (congrFun hAw i)
    have hzero := hli (fun j ↦ w j.val) hw_sub
    ext j
    by_cases hj : 0 < x j
    · exact hzero ⟨j, hj⟩
    · exact hw0 j ((notMem_posCoords_iff_eq_zero_of_nonneg hx.nonneg).mp
        (mt mem_posCoords_iff.mp hj))
  · intro hker g hg
    let w : n → K := fun j ↦ if hj : 0 < x j then g ⟨j, hj⟩ else 0
    have hw0 : ∀ j, x j = 0 → w j = 0 := fun j hxj ↦ by
      simp [w, hxj]
    have hAw : A *ᵥ w = 0 := by
      ext i
      have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
      calc (A *ᵥ w) i
          = ∑ j : n, A i j * w j := rfl
        _ = ∑ j ∈ posCoords x, A i j * w j :=
            (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
              have hj' : ¬ 0 < x j := mt mem_posCoords_iff.mpr hj
              simp [w, hj']).symm
        _ = ∑ j : {j : n // 0 < x j}, g j * A i j.val := by
            rw [Finset.sum_subtype (posCoords x) (fun _ ↦ mem_posCoords_iff)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [w, j.property, mul_comm]
        _ = 0 := hgi
    have hw := hker w hAw hw0
    intro j
    have hwj := congrFun hw j.val
    simpa [w, j.property] using hwj

/-- A vector `x` is a *basic optimal solution* of `min {c ⬝ᵥ x | A *ᵥ x = b, x ≥ 0}` if `x` is
both primal optimal and basic feasible. -/
def IsBasicOptimal (A : Matrix m n K) (b : m → K) (c : n → K) (x : n → K) : Prop :=
  IsPrimalOptimal A b c x ∧ IsBasicFeasible A b x

lemma isBasicOptimal_def (A : Matrix m n K) (b : m → K) (c : n → K) (x : n → K) :
    IsBasicOptimal A b c x = (IsPrimalOptimal A b c x ∧ IsBasicFeasible A b x) := by rfl

@[simp, grind =] lemma isBasicOptimal_iff :
    IsBasicOptimal A b c x ↔ IsPrimalOptimal A b c x ∧ IsBasicFeasible A b x := .rfl

/-- Every basic optimal solution is primal optimal. -/
theorem IsBasicOptimal.isPrimalOptimal (hx : IsBasicOptimal A b c x) :
    IsPrimalOptimal A b c x := hx.1

/-- Every basic optimal solution is basic feasible. -/
theorem IsBasicOptimal.isBasicFeasible (hx : IsBasicOptimal A b c x) :
    IsBasicFeasible A b x := hx.2

/-- Every basic optimal solution is primal feasible. -/
theorem IsBasicOptimal.isPrimalFeasible (hx : IsBasicOptimal A b c x) :
    IsPrimalFeasible A b x := hx.2.isPrimalFeasible

end BasicDefs

/-! ### 3. Equivalence with polyhedral extreme points and cardinality bounds -/

section ExtremePointsAndFiniteness

/-- Injectivity of `posCoords` on `{x | IsBasicFeasible A b x}`: two basic feasible solutions with
the same positive-coordinate support are equal. -/
theorem injOn_posCoords_setOf_isBasicFeasible {m n K : Type*} [Fintype n] [CommRing K]
    [PartialOrder K] (A : Matrix m n K) (b : m → K) :
    Set.InjOn posCoords {x : n → K | IsBasicFeasible A b x} := by
  intro x hx y hy hpos
  have hker := (isBasicFeasible_iff_ker_zero.mp hx).2 (x - y)
  have hAxy : A *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hx.isPrimalFeasible.mulVec_eq, hy.isPrimalFeasible.mulVec_eq, sub_self]
  have hxy0 : ∀ j, x j = 0 → (x - y) j = 0 := fun j hxj ↦ by
    have hnot : j ∉ posCoords y := hpos ▸
      (notMem_posCoords_iff_eq_zero_of_nonneg hx.isPrimalFeasible.nonneg).mpr hxj
    have hyj : y j = 0 :=
      (notMem_posCoords_iff_eq_zero_of_nonneg hy.isPrimalFeasible.nonneg).mp hnot
    simp [hxj, hyj]
  exact sub_eq_zero.mp (hker hAxy hxy0)

/-- The set `{x : n → K | IsBasicFeasible A b x}` of basic feasible solutions is finite. -/
theorem finite_setOf_isBasicFeasible {m n K : Type*} [Fintype n] [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) : {x : n → K | IsBasicFeasible A b x}.Finite := by
  classical
  exact Set.Finite.of_injOn (f := posCoords) (fun _ _ ↦ Set.mem_univ _)
    (injOn_posCoords_setOf_isBasicFeasible A b) Set.finite_univ

/-- **Rank sparsity bound for basic feasible solutions**: over a field, any basic feasible
solution of `A *ᵥ x = b, x ≥ 0` has at most `A.rank` strictly positive coordinates. -/
theorem IsBasicFeasible.card_posCoords_le_rank {m n K : Type*} [Fintype n] [Field K]
    [PartialOrder K] {A : Matrix m n K} {b : m → K} {x : n → K} (hx : IsBasicFeasible A b x) :
    (posCoords x).card ≤ A.rank := by
  classical
  have hmem : ∀ j : n, (fun i : m ↦ A i j) ∈ LinearMap.range A.mulVecLin := fun j ↦
    ⟨Pi.single j 1, Matrix.mulVec_single_one A j⟩
  let v : {j : n // 0 < x j} → LinearMap.range A.mulVecLin :=
      fun j ↦ ⟨fun i ↦ A i j.val, hmem j.val⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (LinearMap.range A.mulVecLin).subtype hx.linearIndependent
  rw [card_posCoords_eq_card_subtype x, ← Matrix.finrank_range_mulVecLin]
  exact hli.fintype_card_le_finrank

/-- The rank of an `m × n` matrix is bounded above by `min (Fintype.card m) (Fintype.card n)`. -/
theorem rank_le_min_card {m n K : Type*} [Fintype m] [Fintype n] [CommSemiring K]
    [StrongRankCondition K] (A : Matrix m n K) :
    A.rank ≤ min (Fintype.card m) (Fintype.card n) :=
  le_min A.rank_le_card_height A.rank_le_card_width

/-- Every basic feasible solution of `A *ᵥ x = b, x ≥ 0` over a field has at most
`min (Fintype.card m) (Fintype.card n)` strictly positive coordinates. -/
theorem IsBasicFeasible.card_posCoords_le_min {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    [PartialOrder K] {A : Matrix m n K} {b : m → K} {x : n → K} (hx : IsBasicFeasible A b x) :
    (posCoords x).card ≤ min (Fintype.card m) (Fintype.card n) :=
  hx.card_posCoords_le_rank.trans (rank_le_min_card A)

/-- **Sparsity bound for basic feasible solutions**: over a field, any basic feasible solution of
`A *ᵥ x = b, x ≥ 0` has at most `Fintype.card m` strictly positive coordinates. -/
theorem IsBasicFeasible.card_posCoords_le {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    [PartialOrder K] {A : Matrix m n K} {b : m → K} {x : n → K} (hx : IsBasicFeasible A b x) :
    (posCoords x).card ≤ Fintype.card m :=
  hx.card_posCoords_le_min.trans (min_le_left _ _)

/-- **Binomial-sum cardinality bound on basic feasible solutions**: over a field, the number of
basic feasible solutions of `A *ᵥ x = b, x ≥ 0` is at most
`∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1), (Fintype.card n).choose k`. -/
theorem ncard_setOf_isBasicFeasible_le {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    [PartialOrder K] (A : Matrix m n K) (b : m → K) :
    {x : n → K | IsBasicFeasible A b x}.ncard ≤
      ∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
        (Fintype.card n).choose k := by
  classical
  have hfin := finite_setOf_isBasicFeasible A b
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let B : Finset (Finset n) :=
    (Finset.range (min (Fintype.card m) (Fintype.card n) + 1)).biUnion
      fun k ↦ Finset.powersetCard k (Finset.univ : Finset n)
  have hmaps : Set.MapsTo posCoords (hfin.toFinset : Set (n → K)) (B : Set (Finset n)) := by
    intro x hx
    have hx' : IsBasicFeasible A b x := hfin.mem_toFinset.mp hx
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨(posCoords x).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hx'.card_posCoords_le_min),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩)
  have hinj : Set.InjOn posCoords (hfin.toFinset : Set (n → K)) :=
    (injOn_posCoords_setOf_isBasicFeasible A b).mono fun x hx ↦ hfin.mem_toFinset.mp hx
  calc hfin.toFinset.card
      ≤ B.card := Finset.card_le_card_of_injOn posCoords hmaps hinj
    _ ≤ ∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
          (Finset.powersetCard k (Finset.univ : Finset n)).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
          (Fintype.card n).choose k := by
        simp [Finset.card_powersetCard]

/-- The number of basic feasible solutions of `A *ᵥ x = b, x ≥ 0` is at most
`2 ^ Fintype.card n`. -/
theorem ncard_setOf_isBasicFeasible_le_two_pow {m n K : Type*} [Fintype n] [CommRing K]
    [PartialOrder K] (A : Matrix m n K) (b : m → K) :
    {x : n → K | IsBasicFeasible A b x}.ncard ≤ 2 ^ Fintype.card n := by
  classical
  have hfin := finite_setOf_isBasicFeasible A b
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hinj : Set.InjOn posCoords (hfin.toFinset : Set (n → K)) :=
    (injOn_posCoords_setOf_isBasicFeasible A b).mono fun x hx ↦ hfin.mem_toFinset.mp hx
  calc hfin.toFinset.card
      ≤ (Finset.univ : Finset (Finset n)).card :=
        Finset.card_le_card_of_injOn posCoords (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
          hinj
    _ = 2 ^ Fintype.card n := by simp

section PolyhedronBridge
variable {m n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def stdPolyFunctional (A : Matrix m n K) : (m ⊕ m) ⊕ n → Module.Dual K (n → K)
  | .inl (.inl i) => (LinearMap.proj i).comp (Matrix.mulVecLin A)
  | .inl (.inr i) => -((LinearMap.proj i).comp (Matrix.mulVecLin A))
  | .inr j => LinearMap.proj j

private def stdPolyRhs (b : m → K) : (m ⊕ m) ⊕ n → K :=
  Sum.elim (Sum.elim b (-b)) 0

private lemma setOf_isPrimalFeasible_eq_polyhedron (A : Matrix m n K) (b : m → K) :
    {x : n → K | IsPrimalFeasible A b x} =
      TauCeti.polyhedron (stdPolyFunctional A) (stdPolyRhs b) := by
  ext x
  rw [Set.mem_ofPred_eq, TauCeti.mem_polyhedron, isPrimalFeasible_iff]
  constructor
  · rintro ⟨hAx, hx0⟩ ((i | i) | j)
    · simp [stdPolyFunctional, stdPolyRhs, hAx]
    · simp [stdPolyFunctional, stdPolyRhs, hAx]
    · simpa [stdPolyFunctional, stdPolyRhs] using hx0 j
  · intro h
    refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun j ↦ ?_⟩
    · have hi := h (.inl (.inr i))
      simp only [stdPolyFunctional, stdPolyRhs, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Matrix.mulVecLin_apply, neg_le_neg_iff] at hi
      exact hi
    · simpa [stdPolyFunctional, stdPolyRhs] using h (.inl (.inl i))
    · simpa [stdPolyFunctional, stdPolyRhs] using h (.inr j)

/-- The standard-form feasible region `{x : n → K | IsPrimalFeasible A b x}` is convex. -/
theorem convex_setOf_isPrimalFeasible (A : Matrix m n K) (b : m → K) :
    Convex K {x : n → K | IsPrimalFeasible A b x} := by
  rw [setOf_isPrimalFeasible_eq_polyhedron]
  exact TauCeti.convex_polyhedron

/-- **Equivalence between basic feasible solutions and polyhedral extreme points**: over a linearly
ordered field `K` with finitely many equality constraints `m`, `x` is a basic feasible solution of
`A *ᵥ x = b, x ≥ 0` if and only if `x` is an extreme point of `{x | IsPrimalFeasible A b x}`. -/
theorem isBasicFeasible_iff_mem_extremePoints [Finite m] {A : Matrix m n K} {b : m → K}
    {x : n → K} :
    IsBasicFeasible A b x ↔ x ∈ Set.extremePoints K {x : n → K | IsPrimalFeasible A b x} := by
  have hpoly := setOf_isPrimalFeasible_eq_polyhedron A b
  rw [hpoly, TauCeti.mem_extremePoints_polyhedron_iff, ← hpoly, Set.mem_ofPred_eq,
    isBasicFeasible_iff_ker_zero]
  refine and_congr_right fun hx ↦ ⟨fun hker w hw ↦ hker w ?_ ?_, fun hker w hAw hw0 ↦ hker w ?_⟩
  · ext i
    have hact : Sum.inl (Sum.inl i) ∈
        TauCeti.activeSet (stdPolyFunctional A) (stdPolyRhs b) x := by
      simp [TauCeti.mem_activeSet, stdPolyFunctional, stdPolyRhs, hx.mulVec_eq]
    simpa [stdPolyFunctional] using hw _ hact
  · intro j hxj
    have hact : Sum.inr j ∈ TauCeti.activeSet (stdPolyFunctional A) (stdPolyRhs b) x := by
      simp [TauCeti.mem_activeSet, stdPolyFunctional, stdPolyRhs, hxj]
    simpa [stdPolyFunctional] using hw _ hact
  · rintro ((i | i) | j) hj
    · simp [stdPolyFunctional, hAw]
    · simp [stdPolyFunctional, hAw]
    · simp only [TauCeti.mem_activeSet, stdPolyFunctional, stdPolyRhs, Sum.elim_inr,
        Pi.zero_apply, LinearMap.proj_apply] at hj
      simpa [stdPolyFunctional] using hw0 j hj

/-- **Midpoint extremality characterization of basic feasible solutions**: over a linearly ordered
field `K`, `x` is a basic feasible solution of `A *ᵥ x = b, x ≥ 0` if and only if `x` is primal
feasible and is not the midpoint `(1 / 2) • (y + z)` of any distinct primal feasible pair
`y, z`. -/
theorem isBasicFeasible_iff_midpoint_extreme {A : Matrix m n K} {b : m → K} {x : n → K} :
    IsBasicFeasible A b x ↔
      IsPrimalFeasible A b x ∧
        ∀ y z, IsPrimalFeasible A b y → IsPrimalFeasible A b z →
          x = (1 / 2 : K) • (y + z) → y = x ∧ z = x := by
  classical
  rw [isBasicFeasible_iff_ker_zero]
  refine and_congr_right fun hx ↦ ⟨fun hker y z hy hz hxyz ↦ ?_, fun hmid w hAw hw0 ↦ ?_⟩
  · have hhalf : (0 : K) < 1 / 2 := by norm_num
    have hsplit : x = (1 / 2 : K) • y + (1 / 2 : K) • z := by rw [hxyz, smul_add]
    have hsupp : posCoords x = posCoords y ∪ posCoords z := by
      rw [hsplit]
      exact posCoords_smul_add_smul hy.nonneg hz.nonneg hhalf hhalf
    have hAy_z : A *ᵥ (y - z) = 0 := by
      rw [Matrix.mulVec_sub, hy.mulVec_eq, hz.mulVec_eq, sub_self]
    have hyz0 : ∀ j, x j = 0 → (y - z) j = 0 := fun j hxj ↦ by
      have hnot : j ∉ posCoords x :=
        (notMem_posCoords_iff_eq_zero_of_nonneg hx.nonneg).mpr hxj
      rw [hsupp, Finset.mem_union, not_or] at hnot
      have hyj : y j = 0 := (notMem_posCoords_iff_eq_zero_of_nonneg hy.nonneg).mp hnot.1
      have hzj : z j = 0 := (notMem_posCoords_iff_eq_zero_of_nonneg hz.nonneg).mp hnot.2
      simp [hyj, hzj]
    have hyz : y = z := sub_eq_zero.mp (hker (y - z) hAy_z hyz0)
    subst hyz
    have hx_eq : x = y := by
      ext j
      have hj := congrFun hxyz j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj
      linarith
    exact ⟨hx_eq.symm, hx_eq.symm⟩
  · let S : K := ∑ j : n, |w j| / x j
    have hterm : ∀ j : n, 0 ≤ |w j| / x j := fun j ↦ div_nonneg (abs_nonneg _) (hx.nonneg j)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hterm j
    let ε : K := (1 + S)⁻¹
    have hε0 : 0 < ε := inv_pos.mpr (by linarith)
    have hbound : ∀ j : n, ε * |w j| ≤ x j := fun j ↦ by
      rcases (hx.nonneg j).eq_or_lt with hxj | hxj
      · rw [hw0 j hxj.symm]
        simp [← hxj]
      · have hle : |w j| / x j ≤ S :=
          Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ j)
        rw [div_le_iff₀ hxj] at hle
        rw [inv_mul_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg (w j)]
    have hy : IsPrimalFeasible A b (x + ε • w) := by
      rw [isPrimalFeasible_iff]
      refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.mulVec_eq, hAw, smul_zero,
        add_zero], fun j ↦ ?_⟩
      have hb_j := hbound j
      have habs : |ε * w j| = ε * |w j| := by rw [abs_mul, abs_of_pos hε0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [neg_abs_le (ε * w j)]
    have hz : IsPrimalFeasible A b (x - ε • w) := by
      rw [isPrimalFeasible_iff]
      refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx.mulVec_eq, hAw, smul_zero,
        sub_zero], fun j ↦ ?_⟩
      have hb_j := hbound j
      have habs : |ε * w j| = ε * |w j| := by rw [abs_mul, abs_of_pos hε0]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [le_abs_self (ε * w j)]
    have hmid_eq : x = (1 / 2 : K) • ((x + ε • w) + (x - ε • w)) := by
      ext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      linarith
    have hyx : x + ε • w = x := (hmid _ _ hy hz hmid_eq).1
    exact (smul_eq_zero.mp (add_eq_left.mp hyx)).resolve_left hε0.ne'

/-- Every extreme point of `{x | IsPrimalFeasible A b x}` has at most `Fintype.card m` strictly
positive coordinates. -/
theorem card_posCoords_le_of_mem_extremePoints [Fintype m] {A : Matrix m n K} {b : m → K}
    {x : n → K} (hx : x ∈ Set.extremePoints K {x : n → K | IsPrimalFeasible A b x}) :
    (posCoords x).card ≤ Fintype.card m :=
  (isBasicFeasible_iff_mem_extremePoints.mpr hx).card_posCoords_le

/-- The set of extreme points of `{x : n → K | IsPrimalFeasible A b x}` is finite. -/
theorem finite_extremePoints_setOf_isPrimalFeasible [Finite m] (A : Matrix m n K) (b : m → K) :
    (Set.extremePoints K {x : n → K | IsPrimalFeasible A b x}).Finite := by
  convert finite_setOf_isBasicFeasible A b using 1
  ext x
  exact isBasicFeasible_iff_mem_extremePoints.symm

/-- **Binomial-sum cardinality bound on standard-form extreme points**: the polyhedron
`{x : n → K | IsPrimalFeasible A b x}` has at most
`∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1), (Fintype.card n).choose k`
extreme points. -/
theorem ncard_extremePoints_setOf_isPrimalFeasible_le [Fintype m] (A : Matrix m n K) (b : m → K) :
    (Set.extremePoints K {x : n → K | IsPrimalFeasible A b x}).ncard ≤
      ∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
        (Fintype.card n).choose k := by
  have hEq : Set.extremePoints K {x : n → K | IsPrimalFeasible A b x} =
      {x : n → K | IsBasicFeasible A b x} := by
    ext x
    exact isBasicFeasible_iff_mem_extremePoints.symm
  rw [hEq]
  exact ncard_setOf_isBasicFeasible_le A b

/-- The standard-form feasible polyhedron `{x : n → K | IsPrimalFeasible A b x}` has at most
`2 ^ Fintype.card n` extreme points. -/
theorem ncard_extremePoints_setOf_isPrimalFeasible_le_two_pow [Finite m]
    (A : Matrix m n K) (b : m → K) :
    (Set.extremePoints K {x : n → K | IsPrimalFeasible A b x}).ncard ≤ 2 ^ Fintype.card n := by
  have hEq : Set.extremePoints K {x : n → K | IsPrimalFeasible A b x} =
      {x : n → K | IsBasicFeasible A b x} := by
    ext x
    exact isBasicFeasible_iff_mem_extremePoints.symm
  rw [hEq]
  exact ncard_setOf_isBasicFeasible_le_two_pow A b

end PolyhedronBridge

section UnitSimplexExtreme
variable {n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A vector `x` is an extreme point of the unit simplex
`{x : n → K | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}` if and only if there exists a unique coordinate
`j` with `x j = 1` and `x k = 0` for all `k ≠ j`. -/
theorem mem_extremePoints_unitSimplex_iff {x : n → K} :
    x ∈ Set.extremePoints K {x : n → K | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} ↔
      ∃! j : n, x j = 1 ∧ ∀ k ≠ j, x k = 0 := by
  let A : Matrix Unit n K := Matrix.of fun _ _ ↦ 1
  let b : Unit → K := fun _ ↦ 1
  have hset : {y : n → K | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1} = {y : n → K | IsPrimalFeasible A b y} :=
    by ext y; simp [A, b, isPrimalFeasible_iff, funext_iff, Matrix.mulVec, dotProduct, and_comm]
  rw [hset, ← isBasicFeasible_iff_mem_extremePoints]
  constructor
  · intro hbfs
    have hfeas : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 := by
      have hx := hbfs.isPrimalFeasible
      exact ⟨hx.nonneg, by simpa [A, b, Matrix.mulVec, dotProduct] using congrFun hx.mulVec_eq ()⟩
    have hcard : (posCoords x).card = 1 :=
      le_antisymm (by simpa using hbfs.card_posCoords_le)
        (one_le_card_posCoords_of_sum_eq_one hfeas.1 hfeas.2)
    exact (card_posCoords_eq_one_iff_existsUnique_eq_one hfeas.1 hfeas.2).mp hcard
  · rintro ⟨j, ⟨hj1, hj0⟩, _⟩
    rw [isBasicFeasible_iff_ker_zero]
    have hsum : ∑ k, x k = 1 := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ hj0 k hkj)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ j)))]
      exact hj1
    have hx0 : ∀ k, 0 ≤ x k := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; exact hj1.symm ▸ zero_le_one
      · exact (hj0 k hkj).symm ▸ le_rfl
    refine ⟨⟨funext fun _ ↦ by simpa [A, b, Matrix.mulVec, dotProduct] using hsum, hx0⟩,
      fun w hAw hw0 ↦ ?_⟩
    have hw_other : ∀ k ≠ j, w k = 0 := fun k hkj ↦ hw0 k (hj0 k hkj)
    have hAw0 := congrFun hAw ()
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply] at hAw0
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ hw_other k hkj)
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ j)))] at hAw0
    ext k
    by_cases hkj : k = j
    · subst hkj; exact hAw0
    · exact hw_other k hkj

/-- The extreme points of the unit simplex `{x : n → K | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}` are
precisely the standard basis vectors `Set.range fun j : n ↦ Pi.single j 1`. -/
theorem extremePoints_unitSimplex_eq_range_single [DecidableEq n] :
    Set.extremePoints K {x : n → K | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} =
      Set.range fun j : n ↦ Pi.single j (1 : K) := by
  ext x
  rw [mem_extremePoints_unitSimplex_iff, Set.mem_range]
  constructor
  · rintro ⟨j, ⟨hj1, hj0⟩, _⟩
    refine ⟨j, funext fun k ↦ ?_⟩
    obtain rfl | hkj := eq_or_ne k j
    · simp [hj1]
    · simp [hj0 k hkj, hkj]
  · rintro ⟨j, rfl⟩
    refine ⟨j, ⟨Pi.single_eq_same j 1, fun k hkj ↦ Pi.single_eq_of_ne hkj 1⟩,
      fun j' ⟨hj'1, _⟩ ↦ ?_⟩
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hj'1
    exact zero_ne_one hj'1

end UnitSimplexExtreme
end ExtremePointsAndFiniteness

/-! ### 4. Carathéodory purification and the fundamental theorem of linear programming -/

section Purification
variable {m n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma exists_neg_coord_of_dotProduct_neg {A : Matrix m n K} {b : m → K} {c x₀ d : n → K}
    (hx₀ : IsPrimalFeasible A b x₀)
    (hbdd : ∃ L : K, ∀ x', IsPrimalFeasible A b x' → posCoords x' ⊆ posCoords x₀ → L ≤ c ⬝ᵥ x')
    (hAd : A *ᵥ d = 0) (hd0 : ∀ j, x₀ j = 0 → d j = 0) (hcd : c ⬝ᵥ d < 0) : ∃ j, d j < 0 := by
  by_contra! hd_nonneg
  obtain ⟨L, hL⟩ := hbdd
  have hδ : 0 < -(c ⬝ᵥ d) := neg_pos.mpr hcd
  let t : K := max 0 ((c ⬝ᵥ x₀ - L + 1) / -(c ⬝ᵥ d))
  have ht0 : 0 ≤ t := le_max_left _ _
  have hfeas : IsPrimalFeasible A b (x₀ + t • d) := by
    rw [isPrimalFeasible_iff]
    refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx₀.mulVec_eq, hAd, smul_zero, add_zero],
      fun j ↦ add_nonneg (hx₀.nonneg j) (mul_nonneg ht0 (hd_nonneg j))⟩
  have hsub : posCoords (x₀ + t • d) ⊆ posCoords x₀ := fun j hj ↦ by
    by_contra hj0
    have hxj0 : x₀ j = 0 := (notMem_posCoords_iff_eq_zero_of_nonneg hx₀.nonneg).mp hj0
    have hdj0 : d j = 0 := hd0 j hxj0
    exact (mem_posCoords_iff.mp hj).ne' (by simp [hxj0, hdj0])
  have hlow := hL (x₀ + t • d) hfeas hsub
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hlow
  have hdiv : (c ⬝ᵥ x₀ - L + 1) / -(c ⬝ᵥ d) ≤ t := le_max_right _ _
  have hmul : c ⬝ᵥ x₀ - L + 1 ≤ t * -(c ⬝ᵥ d) := (div_le_iff₀ hδ).mp hdiv
  linarith

private lemma exists_purification_direction {A : Matrix m n K} {b : m → K} {c x₀ : n → K}
    (hx₀ : IsPrimalFeasible A b x₀)
    (hbdd : ∃ L : K, ∀ x', IsPrimalFeasible A b x' → posCoords x' ⊆ posCoords x₀ → L ≤ c ⬝ᵥ x')
    (hnot : ¬ IsBasicFeasible A b x₀) :
    ∃ d : n → K, A *ᵥ d = 0 ∧ (∀ j, x₀ j = 0 → d j = 0) ∧ c ⬝ᵥ d ≤ 0 ∧ ∃ j, d j < 0 := by
  rw [isBasicFeasible_iff_ker_zero, not_and] at hnot
  have hex := hnot hx₀
  push Not at hex
  obtain ⟨w, hAw, hw0, hw_ne⟩ := hex
  obtain ⟨w₁, hAw₁, hw₁0, hw₁_ne, hcw₁⟩ :
      ∃ w₁ : n → K, A *ᵥ w₁ = 0 ∧ (∀ j, x₀ j = 0 → w₁ j = 0) ∧ w₁ ≠ 0 ∧ c ⬝ᵥ w₁ ≤ 0 := by
    by_cases hpos : 0 < c ⬝ᵥ w
    · exact ⟨-w, by rw [Matrix.mulVec_neg, hAw, neg_zero], fun j hxj ↦ by simp [hw0 j hxj],
        neg_ne_zero.mpr hw_ne, by rw [dotProduct_neg]; linarith⟩
    · exact ⟨w, hAw, hw0, hw_ne, le_of_not_gt hpos⟩
  rcases hcw₁.lt_or_eq with hlt | heq
  · exact ⟨w₁, hAw₁, hw₁0, hlt.le, exists_neg_coord_of_dotProduct_neg hx₀ hbdd hAw₁ hw₁0 hlt⟩
  · obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hw₁_ne
    by_cases hpos : 0 < w₁ j₁
    · exact ⟨-w₁, by rw [Matrix.mulVec_neg, hAw₁, neg_zero], fun j hxj ↦ by simp [hw₁0 j hxj],
        by rw [dotProduct_neg, heq, neg_zero], j₁, neg_lt_zero.mpr hpos⟩
    · exact ⟨w₁, hAw₁, hw₁0, heq.le, j₁, lt_of_le_of_ne (le_of_not_gt hpos) hj₁⟩

private lemma exists_purification_step {A : Matrix m n K} {b : m → K} {c x₀ d : n → K}
    (hx₀ : IsPrimalFeasible A b x₀) (hAd : A *ᵥ d = 0) (hd0 : ∀ j, x₀ j = 0 → d j = 0)
    (hcd : c ⬝ᵥ d ≤ 0) (hd_neg : ∃ j, d j < 0) :
    ∃ x₁ : n → K, IsPrimalFeasible A b x₁ ∧ posCoords x₁ ⊂ posCoords x₀ ∧
      (posCoords x₁).card < (posCoords x₀).card ∧ c ⬝ᵥ x₁ ≤ c ⬝ᵥ x₀ := by
  classical
  let S : Finset n := Finset.univ.filter fun j ↦ d j < 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hd_neg
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨jStar, hjStarS, hjStarMin⟩ :=
    Finset.exists_min_image S (fun j ↦ x₀ j / -d j) hS
  have hdjStar : d jStar < 0 := (Finset.mem_filter.mp hjStarS).2
  have hneg_pos : 0 < -d jStar := neg_pos.mpr hdjStar
  have hxjStar_ne : x₀ jStar ≠ 0 := fun h0 ↦ hdjStar.ne (hd0 jStar h0)
  have hxjStar_pos : 0 < x₀ jStar := lt_of_le_of_ne (hx₀.nonneg jStar) hxjStar_ne.symm
  let tStar : K := x₀ jStar / -d jStar
  have htStar_pos : 0 < tStar := div_pos hxjStar_pos hneg_pos
  let x₁ : n → K := x₀ + tStar • d
  have hx₁_feas : IsPrimalFeasible A b x₁ := by
    rw [isPrimalFeasible_iff]
    refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx₀.mulVec_eq, hAd, smul_zero, add_zero],
      fun j ↦ ?_⟩
    simp only [x₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_ge (d j) 0 with hdj | hdj
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
      have hle : tStar ≤ x₀ j / -d j := hjStarMin j hjS
      have hmul : tStar * -d j ≤ x₀ j := (le_div_iff₀ (neg_pos.mpr hdj)).mp hle
      linarith
    · exact add_nonneg (hx₀.nonneg j) (mul_nonneg htStar_pos.le hdj)
  have hsub : posCoords x₁ ⊆ posCoords x₀ := fun j hj ↦ by
    by_contra hj0
    have hxj0 : x₀ j = 0 := (notMem_posCoords_iff_eq_zero_of_nonneg hx₀.nonneg).mp hj0
    have hdj0 : d j = 0 := hd0 j hxj0
    have hx₁j : x₁ j = 0 := by simp [x₁, hxj0, hdj0]
    exact (mem_posCoords_iff.mp hj).ne' hx₁j
  have hjStar_in : jStar ∈ posCoords x₀ := mem_posCoords_iff.mpr hxjStar_pos
  have hjStar_out : jStar ∉ posCoords x₁ := by
    rw [mem_posCoords_iff]
    have hx₁jStar : x₁ jStar = 0 := by
      simp only [x₁, tStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcancel : x₀ jStar / -d jStar * -d jStar = x₀ jStar :=
        div_mul_cancel₀ (x₀ jStar) hneg_pos.ne'
      linarith
    simp [hx₁jStar]
  have hssub : posCoords x₁ ⊂ posCoords x₀ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hjStar_out (hEq ▸ hjStar_in)⟩
  have hobj : c ⬝ᵥ x₁ ≤ c ⬝ᵥ x₀ := by
    simp only [x₁, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos htStar_pos.le hcd]
  exact ⟨x₁, hx₁_feas, hssub, Finset.card_lt_card hssub, hobj⟩

/-- **Single-step nullspace support reduction**: over any linearly ordered field `K`, if `x₀` is
primal feasible for `A *ᵥ x = b, x ≥ 0` but not basic feasible, and `c ⬝ᵥ ·` is bounded below on
the support-restricted face `{x' | IsPrimalFeasible A b x' ∧ posCoords x' ⊆ posCoords x₀}`, then
there exists a primal feasible `x₁` with `posCoords x₁ ⊂ posCoords x₀`,
`(posCoords x₁).card < (posCoords x₀).card`, and `c ⬝ᵥ x₁ ≤ c ⬝ᵥ x₀`. -/
theorem exists_purification_step_of_not_isBasicFeasible {A : Matrix m n K} {b : m → K}
    {c x₀ : n → K} (hx₀ : IsPrimalFeasible A b x₀)
    (hbdd : ∃ L : K, ∀ x', IsPrimalFeasible A b x' → posCoords x' ⊆ posCoords x₀ → L ≤ c ⬝ᵥ x')
    (hnot : ¬ IsBasicFeasible A b x₀) :
    ∃ x₁ : n → K, IsPrimalFeasible A b x₁ ∧ posCoords x₁ ⊂ posCoords x₀ ∧
      (posCoords x₁).card < (posCoords x₀).card ∧ c ⬝ᵥ x₁ ≤ c ⬝ᵥ x₀ := by
  obtain ⟨d, hAd, hd0, hcd, hd_neg⟩ := exists_purification_direction hx₀ hbdd hnot
  exact exists_purification_step hx₀ hAd hd0 hcd hd_neg

/-- **Support-restricted Carathéodory purification**: over any linearly ordered field `K`, if `x₀`
is primal feasible for `A *ᵥ x = b, x ≥ 0` and `c ⬝ᵥ ·` is bounded below on the support-restricted
face `{x' | IsPrimalFeasible A b x' ∧ posCoords x' ⊆ posCoords x₀}`, then there exists a basic
feasible solution `x` with `posCoords x ⊆ posCoords x₀` and `c ⬝ᵥ x ≤ c ⬝ᵥ x₀`. -/
theorem exists_isBasicFeasible_subset_of_bddBelow_on_posCoords {A : Matrix m n K} {b : m → K}
    {c x₀ : n → K} (hx₀ : IsPrimalFeasible A b x₀)
    (hbdd : ∃ L : K, ∀ x', IsPrimalFeasible A b x' → posCoords x' ⊆ posCoords x₀ → L ≤ c ⬝ᵥ x') :
    ∃ x, IsBasicFeasible A b x ∧ posCoords x ⊆ posCoords x₀ ∧ c ⬝ᵥ x ≤ c ⬝ᵥ x₀ := by
  suffices ∀ k (y : n → K), (posCoords y).card = k → IsPrimalFeasible A b y →
      (∃ L : K, ∀ x', IsPrimalFeasible A b x' → posCoords x' ⊆ posCoords y → L ≤ c ⬝ᵥ x') →
      ∃ x, IsBasicFeasible A b x ∧ posCoords x ⊆ posCoords y ∧ c ⬝ᵥ x ≤ c ⬝ᵥ y from
    this (posCoords x₀).card x₀ rfl hx₀ hbdd
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hk hy hbdd_y
    by_cases hbfs : IsBasicFeasible A b y
    · exact ⟨y, hbfs, Finset.Subset.refl _, le_rfl⟩
    · obtain ⟨y₁, hy₁, hssub₁, hcard₁, hobj₁⟩ :=
        exists_purification_step_of_not_isBasicFeasible hy hbdd_y hbfs
      obtain ⟨L, hL⟩ := hbdd_y
      have hbdd₁ : ∃ L : K, ∀ x', IsPrimalFeasible A b x' →
          posCoords x' ⊆ posCoords y₁ → L ≤ c ⬝ᵥ x' :=
        ⟨L, fun x' hx' hsub' ↦ hL x' hx' (hsub'.trans hssub₁.subset)⟩
      obtain ⟨x, hx, hsub, hobj⟩ := ih (posCoords y₁).card (hk ▸ hcard₁) y₁ rfl hy₁ hbdd₁
      exact ⟨x, hx, hsub.trans hssub₁.subset, hobj.trans hobj₁⟩

/-- **Carathéodory purification under bounded objective**: over any linearly ordered field `K`, if
`x₀` is primal feasible for `A *ᵥ x = b, x ≥ 0` and `c ⬝ᵥ ·` is bounded below on the primal
feasible region, then there exists a basic feasible solution `x` with `posCoords x ⊆ posCoords x₀`
and `c ⬝ᵥ x ≤ c ⬝ᵥ x₀`. -/
theorem exists_isBasicFeasible_subset_of_bddBelow {A : Matrix m n K} {b : m → K} {c x₀ : n → K}
    (hx₀ : IsPrimalFeasible A b x₀)
    (hbdd : ∃ L : K, ∀ x', IsPrimalFeasible A b x' → L ≤ c ⬝ᵥ x') :
    ∃ x, IsBasicFeasible A b x ∧ posCoords x ⊆ posCoords x₀ ∧ c ⬝ᵥ x ≤ c ⬝ᵥ x₀ := by
  obtain ⟨L, hL⟩ := hbdd
  exact exists_isBasicFeasible_subset_of_bddBelow_on_posCoords hx₀ ⟨L, fun x' hx' _ ↦ hL x' hx'⟩

/-- **Existence of a basic feasible solution from primal feasibility**: every nonempty
standard-form LP feasible region contains a basic feasible solution whose positive support is
contained in that of the given feasible point `x₀`. -/
theorem exists_isBasicFeasible_of_isPrimalFeasible {A : Matrix m n K} {b : m → K} {x₀ : n → K}
    (hx₀ : IsPrimalFeasible A b x₀) :
    ∃ x, IsBasicFeasible A b x ∧ posCoords x ⊆ posCoords x₀ := by
  obtain ⟨x, hx, hsub, _⟩ :=
    exists_isBasicFeasible_subset_of_bddBelow (c := 0) hx₀ ⟨0, fun x' _ ↦ by simp⟩
  exact ⟨x, hx, hsub⟩

/-- **Purification of primal optimal solutions**: every primal optimal solution `x₀` admits a basic
optimal solution `x` with `posCoords x ⊆ posCoords x₀` and `c ⬝ᵥ x = c ⬝ᵥ x₀`. -/
theorem exists_isBasicOptimal_of_isPrimalOptimal {A : Matrix m n K} {b : m → K} {c x₀ : n → K}
    (hx₀ : IsPrimalOptimal A b c x₀) :
    ∃ x, IsBasicOptimal A b c x ∧ posCoords x ⊆ posCoords x₀ ∧ c ⬝ᵥ x = c ⬝ᵥ x₀ := by
  obtain ⟨x, hbfs, hsub, hle⟩ :=
    exists_isBasicFeasible_subset_of_bddBelow hx₀.isPrimalFeasible
      ⟨c ⬝ᵥ x₀, fun _ hx' ↦ hx₀.le_dotProduct hx'⟩
  have heq : c ⬝ᵥ x = c ⬝ᵥ x₀ := le_antisymm hle (hx₀.le_dotProduct hbfs.isPrimalFeasible)
  exact ⟨x, ⟨⟨hbfs.isPrimalFeasible, fun _ hx' ↦ heq.trans_le (hx₀.le_dotProduct hx')⟩, hbfs⟩,
    hsub, heq⟩

/-- **Fundamental theorem of linear programming**: over any linearly ordered field `K`, if a
standard-form LP has a primal feasible point and its objective is bounded below on the feasible
region, then it attains a basic optimal solution. -/
theorem exists_isBasicOptimal_of_bddBelow {A : Matrix m n K} {b : m → K} {c x₀ : n → K}
    (hx₀ : IsPrimalFeasible A b x₀)
    (hbdd : ∃ L : K, ∀ x', IsPrimalFeasible A b x' → L ≤ c ⬝ᵥ x') :
    ∃ x, IsBasicOptimal A b c x := by
  have hfin := finite_setOf_isBasicFeasible A b
  obtain ⟨x₁, hx₁, _⟩ := exists_isBasicFeasible_of_isPrimalFeasible hx₀
  have hne : hfin.toFinset.Nonempty := ⟨x₁, hfin.mem_toFinset.mpr hx₁⟩
  obtain ⟨xStar, hxStarMem, hxStarMin⟩ := Finset.exists_min_image hfin.toFinset (c ⬝ᵥ ·) hne
  have hxStarBfs : IsBasicFeasible A b xStar := hfin.mem_toFinset.mp hxStarMem
  refine ⟨xStar, ⟨hxStarBfs.isPrimalFeasible, fun x' hx' ↦ ?_⟩, hxStarBfs⟩
  obtain ⟨x'', hx''Bfs, _, hle⟩ := exists_isBasicFeasible_subset_of_bddBelow hx' hbdd
  exact (hxStarMin x'' (hfin.mem_toFinset.mpr hx''Bfs)).trans hle

end Purification

/-! ### 5. Mixed equality + inequality slack bijection and extreme-point sparsity -/

section MixedFeasibleDefs
variable {m₁ m₂ n K : Type*}

/-- Primal feasibility for a mixed equality/inequality linear system:
`A_eq *ᵥ x = b_eq`, `b_ge ≤ A_ge *ᵥ x`, and `0 ≤ x j` for all `j`. -/
def IsMixedPrimalFeasible [Fintype n] [CommSemiring K] [PartialOrder K]
    (A_eq : Matrix m₁ n K) (b_eq : m₁ → K) (A_ge : Matrix m₂ n K) (b_ge : m₂ → K)
    (x : n → K) : Prop :=
  A_eq *ᵥ x = b_eq ∧ b_ge ≤ A_ge *ᵥ x ∧ ∀ j, 0 ≤ x j

lemma isMixedPrimalFeasible_def [Fintype n] [CommSemiring K] [PartialOrder K]
    (A_eq : Matrix m₁ n K) (b_eq : m₁ → K) (A_ge : Matrix m₂ n K) (b_ge : m₂ → K)
    (x : n → K) :
    IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x =
      (A_eq *ᵥ x = b_eq ∧ b_ge ≤ A_ge *ᵥ x ∧ ∀ j, 0 ≤ x j) := by rfl

@[grind =] lemma isMixedPrimalFeasible_iff [Fintype n] [CommSemiring K] [PartialOrder K]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K} :
    IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x ↔
      A_eq *ᵥ x = b_eq ∧ b_ge ≤ A_ge *ᵥ x ∧ ∀ j, 0 ≤ x j := .rfl

/-- Equality constraints `A_eq *ᵥ x = b_eq` of a mixed primal feasible vector. -/
theorem IsMixedPrimalFeasible.mulVec_eq [Fintype n] [CommSemiring K] [PartialOrder K]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K}
    (hx : IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x) : A_eq *ᵥ x = b_eq := hx.1

/-- Inequality constraints `b_ge ≤ A_ge *ᵥ x` of a mixed primal feasible vector. -/
theorem IsMixedPrimalFeasible.le_mulVec [Fintype n] [CommSemiring K] [PartialOrder K]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K}
    (hx : IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x) : b_ge ≤ A_ge *ᵥ x := hx.2.1

/-- Coordinatewise nonnegativity `0 ≤ x j` of a mixed primal feasible vector. -/
theorem IsMixedPrimalFeasible.nonneg [Fintype n] [CommSemiring K] [PartialOrder K]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K}
    (hx : IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x) (j : n) : 0 ≤ x j := hx.2.2 j

/-- Standard-form constraint matrix on `(m₁ ⊕ m₂) × (n ⊕ m₂)` encoding `A_eq *ᵥ x = b_eq` on
`Sum.inl` rows and `A_ge *ᵥ x - s = b_ge` on `Sum.inr` rows. -/
noncomputable def mixedSlackMatrix [Ring K]
    (A_eq : Matrix m₁ n K) (A_ge : Matrix m₂ n K) : Matrix (m₁ ⊕ m₂) (n ⊕ m₂) K :=
  let _ := Classical.decEq m₂
  Matrix.of fun r c ↦
    match r, c with
    | .inl i, .inl j => A_eq i j
    | .inl _, .inr _ => 0
    | .inr i, .inl j => A_ge i j
    | .inr i, .inr i' => if i = i' then (-1 : K) else 0

lemma mixedSlackMatrix_def [Ring K] (A_eq : Matrix m₁ n K) (A_ge : Matrix m₂ n K) :
    mixedSlackMatrix A_eq A_ge =
      @Matrix.of (m₁ ⊕ m₂) (n ⊕ m₂) K fun r c ↦
        match r, c with
        | .inl i, .inl j => A_eq i j
        | .inl _, .inr _ => 0
        | .inr i, .inl j => A_ge i j
        | .inr i, .inr i' => @ite _ (i = i') (Classical.decEq m₂ i i') (-1 : K) 0 := by rfl

@[simp, grind =] lemma mixedSlackMatrix_inl_inl [Ring K] (A_eq : Matrix m₁ n K)
    (A_ge : Matrix m₂ n K) (i : m₁) (j : n) :
    mixedSlackMatrix A_eq A_ge (.inl i) (.inl j) = A_eq i j := by rfl

@[simp, grind =] lemma mixedSlackMatrix_inl_inr [Ring K] (A_eq : Matrix m₁ n K)
    (A_ge : Matrix m₂ n K) (i : m₁) (i' : m₂) :
    mixedSlackMatrix A_eq A_ge (.inl i) (.inr i') = 0 := by rfl

@[simp, grind =] lemma mixedSlackMatrix_inr_inl [Ring K] (A_eq : Matrix m₁ n K)
    (A_ge : Matrix m₂ n K) (i : m₂) (j : n) :
    mixedSlackMatrix A_eq A_ge (.inr i) (.inl j) = A_ge i j := by rfl

@[simp] lemma mixedSlackMatrix_inr_inr_self [Ring K] (A_eq : Matrix m₁ n K)
    (A_ge : Matrix m₂ n K) (i : m₂) :
    mixedSlackMatrix A_eq A_ge (.inr i) (.inr i) = -1 := by
  simp [mixedSlackMatrix_def]

lemma mixedSlackMatrix_inr_inr_of_ne [Ring K] (A_eq : Matrix m₁ n K)
    (A_ge : Matrix m₂ n K) {i i' : m₂} (h : i ≠ i') :
    mixedSlackMatrix A_eq A_ge (.inr i) (.inr i') = 0 := by
  simp [mixedSlackMatrix_def, h]

/-- Action of `mixedSlackMatrix A_eq A_ge` on the equality-constraint block `Sum.inl`. -/
@[simp] theorem mixedSlackMatrix_mulVec_inl [Fintype m₂] [Fintype n] [CommRing K]
    (A_eq : Matrix m₁ n K) (A_ge : Matrix m₂ n K) (z : n ⊕ m₂ → K) (i : m₁) :
    (mixedSlackMatrix A_eq A_ge *ᵥ z) (.inl i) = (A_eq *ᵥ fun j ↦ z (.inl j)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of `mixedSlackMatrix A_eq A_ge` on the inequality-constraint block `Sum.inr`. -/
@[simp] theorem mixedSlackMatrix_mulVec_inr [Fintype m₂] [Fintype n] [CommRing K]
    (A_eq : Matrix m₁ n K) (A_ge : Matrix m₂ n K) (z : n ⊕ m₂ → K) (i : m₂) :
    (mixedSlackMatrix A_eq A_ge *ᵥ z) (.inr i) =
      (A_ge *ᵥ fun j ↦ z (.inl j)) i - z (.inr i) := by
  classical
  simp [mixedSlackMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Action of `mixedSlackMatrix A_eq A_ge` on `Sum.elim x s`. -/
@[simp] theorem mixedSlackMatrix_mulVec_sumElim [Fintype m₂] [Fintype n] [CommRing K]
    (A_eq : Matrix m₁ n K) (A_ge : Matrix m₂ n K) (x : n → K) (s : m₂ → K) :
    mixedSlackMatrix A_eq A_ge *ᵥ Sum.elim x s = Sum.elim (A_eq *ᵥ x) (A_ge *ᵥ x - s) := by
  ext (i | i) <;> simp

/-- **Standard-form slack equivalence for mixed systems**: `Sum.elim x s` is primal feasible for
`mixedSlackMatrix A_eq A_ge` with right-hand side `Sum.elim b_eq b_ge` if and only if `x` is mixed
primal feasible and `s = A_ge *ᵥ x - b_ge`. -/
theorem isPrimalFeasible_mixedSlackMatrix_iff [Fintype m₂] [Fintype n] [CommRing K]
    [PartialOrder K] [IsOrderedRing K] {A_eq : Matrix m₁ n K} {b_eq : m₁ → K}
    {A_ge : Matrix m₂ n K} {b_ge s : m₂ → K} {x : n → K} :
    IsPrimalFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge) (Sum.elim x s) ↔
      IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x ∧ s = A_ge *ᵥ x - b_ge := by
  rw [isPrimalFeasible_iff, mixedSlackMatrix_mulVec_sumElim, isMixedPrimalFeasible_iff, Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hEq, hx0, hs0⟩
    have hEq1 : A_eq *ᵥ x = b_eq := funext fun i ↦ by simpa using congrFun hEq (.inl i)
    have hEq2 : A_ge *ᵥ x - s = b_ge := funext fun i ↦ by simpa using congrFun hEq (.inr i)
    have hs : s = A_ge *ᵥ x - b_ge := by rw [← hEq2, sub_sub_cancel]
    refine ⟨⟨hEq1, fun i ↦ ?_, hx0⟩, hs⟩
    have hsi := hs0 i
    rw [hs, Pi.sub_apply, sub_nonneg] at hsi
    exact hsi
  · rintro ⟨⟨hEq1, hGe, hx0⟩, rfl⟩
    refine ⟨?_, hx0, fun i ↦ sub_nonneg.mpr (hGe i)⟩
    ext (i | i)
    · exact congrFun hEq1 i
    · simp

end MixedFeasibleDefs

section MixedExtremePoints
variable {m₁ m₂ n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Mixed extreme-point bijection**: for finitely many equality and inequality constraints over a
linearly ordered field `K`, `x` is an extreme point of `{x | IsMixedPrimalFeasible ...}` if and
only if `Sum.elim x (A_ge *ᵥ x - b_ge)` is a basic feasible solution of the standard-form surplus
system `mixedSlackMatrix A_eq A_ge`. -/
theorem mem_extremePoints_mixedFeasible_iff [Finite m₁] [Fintype m₂] {A_eq : Matrix m₁ n K}
    {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K} :
    x ∈ Set.extremePoints K {x : n → K | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x} ↔
      IsBasicFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge)
        (Sum.elim x (A_ge *ᵥ x - b_ge)) := by
  rw [isBasicFeasible_iff_mem_extremePoints, mem_extremePoints_iff_left, mem_extremePoints_iff_left]
  let φ : (n → K) → (n ⊕ m₂ → K) := fun y ↦ Sum.elim y (A_ge *ᵥ y - b_ge)
  have hφ_feas : ∀ y, IsPrimalFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge) (φ y) ↔
      IsMixedPrimalFeasible A_eq b_eq A_ge b_ge y := fun y ↦
    isPrimalFeasible_mixedSlackMatrix_iff.trans (and_iff_left rfl)
  have hφ_eta : ∀ z, IsPrimalFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge) z →
      IsMixedPrimalFeasible A_eq b_eq A_ge b_ge (fun j ↦ z (.inl j)) ∧
        z = φ (fun j ↦ z (.inl j)) := fun z hz ↦ by
    have hsplit : z = Sum.elim (fun j ↦ z (.inl j)) (fun i ↦ z (.inr i)) := by
      ext (j | i) <;> rfl
    rw [hsplit, isPrimalFeasible_mixedSlackMatrix_iff] at hz
    exact ⟨hz.1, hsplit.trans (by rw [hz.2])⟩
  refine ⟨fun ⟨hx, hext⟩ ↦ ⟨(hφ_feas x).mpr hx, fun z₁ hz₁ z₂ hz₂ hseg ↦ ?_⟩,
    fun ⟨hφx, hext⟩ ↦ ⟨(hφ_feas x).mp hφx, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩⟩
  · obtain ⟨hx₁, hz₁_eq⟩ := hφ_eta z₁ hz₁
    obtain ⟨hx₂, _⟩ := hφ_eta z₂ hz₂
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hseg_x : x ∈ openSegment K (fun j ↦ z₁ (.inl j)) (fun j ↦ z₂ (.inl j)) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext j
      simpa [φ] using congrFun hcomb (.inl j)
    rw [hz₁_eq, hext _ hx₁ _ hx₂ hseg_x]
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hseg_φ : φ (a • x₁ + b • x₂) ∈ openSegment K (φ x₁) (φ x₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext (j | i)
      · simp [φ]
      · simp only [φ, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
        linear_combination -b_ge i * hab
    have hEq := hext _ ((hφ_feas x₁).mpr hx₁) _ ((hφ_feas x₂).mpr hx₂) hseg_φ
    ext j
    simpa [φ] using congrFun hEq (Sum.inl j)

/-- **Joint primal-plus-surplus sparsity bound for mixed extreme points**: for any extreme point `x`
of `{x | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}`, the number of positive primal coordinates
plus the number of strictly slack inequality rows is at most `Fintype.card m₁ + Fintype.card m₂`. -/
theorem card_posCoords_add_slack_le_of_mem_extremePoints_mixedFeasible [Fintype m₁] [Fintype m₂]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K}
    (hx : x ∈ Set.extremePoints K {x : n → K | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}) :
    (posCoords x).card + (posCoords (A_ge *ᵥ x - b_ge)).card ≤
      Fintype.card m₁ + Fintype.card m₂ := by
  have hbfs := mem_extremePoints_mixedFeasible_iff.mp hx
  simpa [card_posCoords_sumElim, Fintype.card_sum] using hbfs.card_posCoords_le

/-- **Primal sparsity bound for mixed extreme points**: any extreme point `x` of
`{x | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}` has at most
`Fintype.card m₁ + Fintype.card m₂` strictly positive coordinates. -/
theorem card_posCoords_le_of_mem_extremePoints_mixedFeasible [Fintype m₁] [Fintype m₂]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K}
    (hx : x ∈ Set.extremePoints K {x : n → K | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}) :
    (posCoords x).card ≤ Fintype.card m₁ + Fintype.card m₂ :=
  (Nat.le_add_right _ _).trans (card_posCoords_add_slack_le_of_mem_extremePoints_mixedFeasible hx)

/-- **Tight-inequality row sparsity bound for mixed extreme points**: for any extreme point `x` of
`{x | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}`, the number of strictly positive coordinates of
`x` is at most `Fintype.card m₁` plus the number of tight inequality rows `(A_ge *ᵥ x) i = b_ge i`.
-/
theorem card_posCoords_le_add_tight_of_mem_extremePoints_mixedFeasible [Fintype m₁] [Fintype m₂]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K} {x : n → K}
    (hx : x ∈ Set.extremePoints K {x : n → K | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}) :
    (posCoords x).card ≤
      Fintype.card m₁ + (Finset.univ.filter fun i ↦ (A_ge *ᵥ x) i = b_ge i).card := by
  have hx_feas : IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x := extremePoints_subset hx
  have hnonneg : ∀ i : m₂, 0 ≤ (A_ge *ᵥ x - b_ge) i := fun i ↦
    sub_nonneg.mpr (hx_feas.le_mulVec i)
  have hslack : posCoords (A_ge *ᵥ x - b_ge) =
      Finset.univ.filter fun i ↦ ¬ (A_ge *ᵥ x) i = b_ge i := by
    ext i
    rw [mem_posCoords_iff_ne_zero_of_nonneg hnonneg, Finset.mem_filter]
    simp [Pi.sub_apply, sub_eq_zero]
  have hpart : (Finset.univ.filter fun i ↦ (A_ge *ᵥ x) i = b_ge i).card +
      (posCoords (A_ge *ᵥ x - b_ge)).card = Fintype.card m₂ := by
    rw [hslack, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hle := card_posCoords_add_slack_le_of_mem_extremePoints_mixedFeasible hx
  lia

/-- The set of extreme points of `{x | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}` is finite. -/
theorem finite_extremePoints_mixedFeasible [Finite m₁] [Finite m₂] (A_eq : Matrix m₁ n K)
    (b_eq : m₁ → K) (A_ge : Matrix m₂ n K) (b_ge : m₂ → K) :
    (Set.extremePoints K {x : n → K | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}).Finite := by
  let _ := Fintype.ofFinite m₂
  refine Set.Finite.of_injOn (f := fun x ↦ Sum.elim x (A_ge *ᵥ x - b_ge))
    (fun x hx ↦ mem_extremePoints_mixedFeasible_iff.mp hx)
    (fun x₁ _ x₂ _ hEq ↦ funext fun j ↦ congrFun hEq (.inl j))
    (finite_setOf_isBasicFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge))

/-- **Extreme-point attainment for mixed linear programs**: over any linearly ordered field `K`, if
`{x | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x}` is nonempty and `c ⬝ᵥ ·` is bounded below on
it, then `c ⬝ᵥ ·` attains its minimum at an extreme point of the mixed feasible region. -/
theorem exists_mem_extremePoints_mixedFeasible_isMinOn_of_bddBelow [Finite m₁] [Finite m₂]
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ge : Matrix m₂ n K} {b_ge : m₂ → K}
    {c x₀ : n → K} (hx₀ : IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x₀)
    (hbdd : ∃ L : K, ∀ x', IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x' → L ≤ c ⬝ᵥ x') :
    ∃ xStar ∈ Set.extremePoints K {x : n → K | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x},
      ∀ x', IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x' → c ⬝ᵥ xStar ≤ c ⬝ᵥ x' := by
  let _ := Fintype.ofFinite m₂
  have hz₀ : IsPrimalFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge)
      (Sum.elim x₀ (A_ge *ᵥ x₀ - b_ge)) :=
    isPrimalFeasible_mixedSlackMatrix_iff.mpr ⟨hx₀, rfl⟩
  obtain ⟨L, hL⟩ := hbdd
  have hbdd_z : ∃ L : K, ∀ z : n ⊕ m₂ → K,
      IsPrimalFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge) z →
        L ≤ Sum.elim c (0 : m₂ → K) ⬝ᵥ z := by
    refine ⟨L, fun z hz ↦ ?_⟩
    have hsplit : z = Sum.elim (fun j ↦ z (.inl j)) (fun i ↦ z (.inr i)) := by
      ext (j | i) <;> rfl
    rw [hsplit] at hz ⊢
    have hxz := (isPrimalFeasible_mixedSlackMatrix_iff.mp hz).1
    simpa [dotProduct, Fintype.sum_sum_type] using hL (fun j ↦ z (.inl j)) hxz
  obtain ⟨zStar, hzStar⟩ := exists_isBasicOptimal_of_bddBelow hz₀ hbdd_z
  let xStar : n → K := fun j ↦ zStar (.inl j)
  have hzStar_split : zStar = Sum.elim xStar (fun i ↦ zStar (.inr i)) := by
    ext (j | i) <;> rfl
  have hzStar_feas := hzStar.isPrimalFeasible
  rw [hzStar_split, isPrimalFeasible_mixedSlackMatrix_iff] at hzStar_feas
  have hzStar_eq : zStar = Sum.elim xStar (A_ge *ᵥ xStar - b_ge) :=
    hzStar_split.trans (by rw [hzStar_feas.2])
  have hxStar_ext :
      xStar ∈ Set.extremePoints K {x : n → K | IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x} := by
    rw [mem_extremePoints_mixedFeasible_iff, ← hzStar_eq]
    exact hzStar.isBasicFeasible
  refine ⟨xStar, hxStar_ext, fun x' hx' ↦ ?_⟩
  have hz' : IsPrimalFeasible (mixedSlackMatrix A_eq A_ge) (Sum.elim b_eq b_ge)
      (Sum.elim x' (A_ge *ᵥ x' - b_ge)) :=
    isPrimalFeasible_mixedSlackMatrix_iff.mpr ⟨hx', rfl⟩
  have hle := hzStar.isPrimalOptimal.le_dotProduct hz'
  rw [hzStar_eq] at hle
  simpa [dotProduct, Fintype.sum_sum_type] using hle

end MixedExtremePoints

/-! ### 6. Nontrivial benchmark and sharpness witnesses -/

section Witnesses

/-- On the 1-simplex `{x : Fin 2 → ℝ | x 0 + x 1 = 1, x ≥ 0}`, the vertex `(1, 0)` is basic
feasible with `(posCoords _).card = 1`, whereas the interior midpoint `(1/2, 1/2)` is primal
feasible yet not basic feasible. -/
theorem isBasicFeasible_simplex_vertex_and_not_midpoint_fin2 :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let v : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let mid : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsBasicFeasible A b v ∧ (posCoords v).card = 1 ∧
      IsPrimalFeasible A b mid ∧ ¬ IsBasicFeasible A b mid := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let v : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let mid : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hv_feas : IsPrimalFeasible A b v := by
    rw [isPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num [v]⟩
    fin_cases i
    norm_num [A, b, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_bfs : IsBasicFeasible A b v := by
    rw [isBasicFeasible_iff_ker_zero]
    refine ⟨hv_feas, fun w hAw hw0 ↦ ?_⟩
    have hw1 : w 1 = 0 := hw0 1 (by simp [v])
    have hAw0 := congrFun hAw 0
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Fin.sum_univ_two, hw1,
      add_zero, Pi.zero_apply] at hAw0
    ext j
    fin_cases j
    · exact hAw0
    · exact hw1
  have hv_card : (posCoords v).card = 1 := by
    have hpos : posCoords v = {0} := by
      ext j
      fin_cases j <;> simp [v]
    rw [hpos, Finset.card_singleton]
  have hmid_feas : IsPrimalFeasible A b mid := by
    rw [isPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, fun _ ↦ by norm_num [mid]⟩
    fin_cases i
    norm_num [A, b, mid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmid_not_bfs : ¬ IsBasicFeasible A b mid := by
    intro hbfs
    have hle := hbfs.card_posCoords_le
    have hmid_pos : posCoords mid = Finset.univ := by
      ext j
      simp [mid]
    rw [hmid_pos] at hle
    norm_num at hle
  exact ⟨hv_bfs, hv_card, hmid_feas, hmid_not_bfs⟩

/-- Sharpness of `IsBasicFeasible.card_posCoords_le` at `m = Fin 2`, `n = Fin 3`: on the coupled
system `x 0 + x 2 = 1`, `x 1 + x 2 = 1`, `x ≥ 0`, the point `(1, 1, 0)` is basic feasible and
attains `(posCoords x).card = Fintype.card (Fin 2) = 2`, whereas `(1/2, 1/2, 1/2)` is primal
feasible yet not basic feasible. -/
theorem exists_isBasicFeasible_card_posCoords_eq_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (x y : Fin 3 → ℝ),
      IsBasicFeasible A b x ∧ (posCoords x).card = Fintype.card (Fin 2) ∧
        IsPrimalFeasible A b y ∧ ¬ IsBasicFeasible A b y := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 0 else 1) else (if j = 0 then 0 else 1)
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 3 → ℝ := fun j ↦ if j = 2 then 0 else 1
  let y : Fin 3 → ℝ := fun _ ↦ 1 / 2
  refine ⟨A, b, x, y, ?_, ?_, ?_, ?_⟩
  · rw [isBasicFeasible_iff_ker_zero]
    refine ⟨⟨funext fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num [x]⟩, fun w hAw hw0 ↦ ?_⟩
    · fin_cases i <;> norm_num [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have hw2 : w 2 = 0 := hw0 2 (by simp [x])
      have h0 := congrFun hAw 0
      have h1 := congrFun hAw 1
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
        ↓reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq, one_mul, zero_mul, add_zero, zero_add,
        hw2, Pi.zero_apply] at h0 h1
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact hw2
  · have hpos : posCoords x = {0, 1} := by
      ext j
      fin_cases j <;> simp [x]
    rw [hpos]
    decide
  · rw [isPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, fun _ ↦ by norm_num [y]⟩
    fin_cases i <;> norm_num [A, b, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro hbfs
    have hle := hbfs.card_posCoords_le
    have hy_pos : posCoords y = Finset.univ := by
      ext j
      simp [y]
    rw [hy_pos] at hle
    norm_num at hle

end Witnesses

end PaperLib.LinearProgramming
