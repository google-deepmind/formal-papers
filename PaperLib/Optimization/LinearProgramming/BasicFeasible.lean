module

public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.BasicFeasible
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Basic Feasible Solutions, Matrix Tucker Theorem, and Minimal Infeasibility

This module develops three foundational pillars of combinatorial linear programming over arbitrary
linearly ordered fields `K` (and commutative or ordered semirings/rings where field division or
total order is not required):

1. **Basic solutions, basic feasible solutions, and Carathéodory–Adler attainment
   (`namespace LinearProgramming`)**: `IsBasicSolution`, equivalence with
   `PaperLib.LinearProgramming.IsBasicFeasible` (`IsBasicFeasible.isBasicSolution`,
   `isBasicFeasible_iff_isBasicSolution_and_nonneg`), nullspace characterization
   (`isBasicSolution_iff_eq_zero_of_mulVec_eq_zero`), support uniqueness
   (`eq_of_isBasicSolution_of_support_subset`), support cardinality bounds (`card_support_le`,
   `ncard_support_le`), finiteness of basic solutions over any commutative ring without finiteness
   of the row index (`finite_setOf_isBasicSolution`), and direct finite-induction
   Carathéodory–Adler basic feasible attainment without strong LP duality
   (`exists_isBasicFeasible_dotProduct_le_of_bddBelow`,
   `exists_isBasicFeasible_and_isPrimalOptimal_of_bddBelow`,
   `isLeast_basicFeasible_and_primalFeasible`).
2. **Matrix and skew-symmetric Tucker theorems (`namespace Matrix`)**: matrix Tucker's lemma and
   theorem (`Matrix.exists_tucker_lemma_at`, `Matrix.exists_tucker_pair`), and skew-symmetric
   Tucker's lemma and theorem
   (`Matrix.exists_nonneg_mulVec_nonpos_sub_pos_at_of_transpose_eq_neg`,
   `Matrix.exists_nonneg_mulVec_nonpos_sub_pos_of_transpose_eq_neg`).
3. **Minimally infeasible linear systems (`namespace Matrix`)**: `IsMinimallyInfeasibleEq`,
   `IsMinimallyInfeasibleIneq`, `IsMinimallyInfeasibleMixed`, the pure linear-algebraic Fredholm
   alternative (`Matrix.not_exists_mulVec_eq_iff`), uniqueness of equality dual certificates
   (`IsMinimallyInfeasibleEq.existsUnique_vecMul_eq_zero_and_dotProduct_eq_neg_one`), the
   Conforti–Di Summa–Zambelli theorem (`IsMinimallyInfeasibleIneq.isMinimallyInfeasibleMixed`,
   `IsMinimallyInfeasibleIneq.isMinimallyInfeasibleEq`,
   `IsMinimallyInfeasibleIneq.exists_gt_and_forall_ne_eq`), and Adler's unique strictly positive
   dual certificate
   (`IsMinimallyInfeasibleIneq.exists_pos_vecMul_eq_zero_and_dotProduct_eq_neg_one`,
   `IsMinimallyInfeasibleIneq.existsUnique_pos_vecMul_eq_zero_and_dotProduct_eq_neg_one`).

## Main declarations

- `LinearProgramming.IsBasicSolution`,
  `LinearProgramming.IsBasicFeasible.isBasicSolution`,
  `LinearProgramming.isBasicFeasible_iff_isBasicSolution_and_nonneg`,
  `LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero`,
  `LinearProgramming.eq_of_isBasicSolution_of_support_subset`,
  `LinearProgramming.finite_setOf_isBasicSolution`,
  `LinearProgramming.IsBasicSolution.card_support_le`,
  `LinearProgramming.IsBasicSolution.ncard_support_le`,
  `LinearProgramming.exists_isBasicFeasible_dotProduct_le_of_bddBelow`,
  `LinearProgramming.exists_isBasicFeasible_and_isPrimalOptimal_of_bddBelow`,
  `LinearProgramming.isLeast_basicFeasible_and_primalFeasible`.
- `Matrix.exists_tucker_lemma_at`, `Matrix.exists_tucker_pair`,
  `Matrix.exists_nonneg_mulVec_nonpos_sub_pos_at_of_transpose_eq_neg`,
  `Matrix.exists_nonneg_mulVec_nonpos_sub_pos_of_transpose_eq_neg`.
- `Matrix.IsMinimallyInfeasibleIneq`, `Matrix.IsMinimallyInfeasibleEq`,
  `Matrix.IsMinimallyInfeasibleMixed`, `Matrix.not_exists_mulVec_eq_iff`,
  `Matrix.IsMinimallyInfeasibleEq.existsUnique_vecMul_eq_zero_and_dotProduct_eq_neg_one`,
  `Matrix.IsMinimallyInfeasibleIneq.isMinimallyInfeasibleMixed`,
  `Matrix.IsMinimallyInfeasibleIneq.isMinimallyInfeasibleEq`,
  `Matrix.IsMinimallyInfeasibleIneq.exists_gt_and_forall_ne_eq`,
  `Matrix.IsMinimallyInfeasibleIneq.exists_pos_vecMul_eq_zero_and_dotProduct_eq_neg_one`,
  `Matrix.IsMinimallyInfeasibleIneq.existsUnique_pos_vecMul_eq_zero_and_dotProduct_eq_neg_one`.

## References

* Bernhard von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### 1. Basic solutions, basic feasible solutions, and Carathéodory–Adler attainment -/

section BasicSolutionDefs
variable {m n R : Type*} [Fintype n] [Semiring R]

/-- A vector `x : n → R` is a *basic solution* to `A *ᵥ x = b` if `A *ᵥ x = b` and the columns of
`A` indexed by `{j : n // x j ≠ 0}` are `R`-linearly independent in `m → R`. -/
def IsBasicSolution (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  A *ᵥ x = b ∧ LinearIndependent R (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.val)

lemma isBasicSolution_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsBasicSolution A b x =
      (A *ᵥ x = b ∧ LinearIndependent R (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.val)) := rfl

variable {A : Matrix m n R} {b : m → R} {x : n → R}

@[simp, grind =] lemma isBasicSolution_iff :
    IsBasicSolution A b x ↔
      A *ᵥ x = b ∧ LinearIndependent R (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.val) := .rfl

/-- Every basic solution satisfies `A *ᵥ x = b`. -/
theorem IsBasicSolution.mulVec_eq (hx : IsBasicSolution A b x) : A *ᵥ x = b := hx.1

/-- Active columns of `A` on `{j : n // x j ≠ 0}` are `R`-linearly independent. -/
theorem IsBasicSolution.linearIndependent (hx : IsBasicSolution A b x) :
    LinearIndependent R (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.val) := hx.2

end BasicSolutionDefs

section BasicSolutionRing
variable {m n R : Type*} [Fintype n] [CommRing R] {A : Matrix m n R} {b : m → R} {x y : n → R}

private lemma linearIndependent_support_iff_eq_zero_of_mulVec_eq_zero :
    LinearIndependent R (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.val) ↔
      ∀ z : n → R, A *ᵥ z = 0 → (∀ j, z j ≠ 0 → x j ≠ 0) → z = 0 := by
  classical
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hli z hAz hsupp ↦ funext fun j ↦ ?_, fun h g hg j ↦ ?_⟩
  · by_cases hj : x j ≠ 0
    · refine hli (fun k ↦ z k.val) (funext fun i ↦ ?_) ⟨j, hj⟩
      have hsum : ∑ k : {k : n // x k ≠ 0}, z k.val * A i k.val = ∑ k : n, A i k * z k := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun k ↦ x k ≠ 0) (fun k ↦ by simp)
          (fun k ↦ z k * A i k), Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · exact mul_comm _ _
        · push Not at hk
          have hzk : z k = 0 := by_contra fun hzk ↦ hsupp k hzk hk
          simp [hzk]
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum] using
        congrFun hAz i
    · push Not at hj
      exact by_contra fun hzj ↦ hsupp j hzj hj
  · let z : n → R := fun k ↦ if hk : x k ≠ 0 then g ⟨k, hk⟩ else 0
    have hz : z = 0 := by
      refine h z (funext fun i ↦ ?_) (fun k hzk ↦ by by_contra hk; simp [z, hk] at hzk)
      have hsum : ∑ k : n, A i k * z k = ∑ k : {k : n // x k ≠ 0}, g k * A i k.val := by
        have hfilt : ∑ k : n, A i k * z k =
            ∑ k ∈ Finset.univ.filter (fun k ↦ x k ≠ 0), A i k * z k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk
          · rfl
          · simp [z, hk]
        rw [hfilt, Finset.sum_subtype (p := fun k ↦ x k ≠ 0)
          (Finset.univ.filter fun k ↦ x k ≠ 0) (fun k ↦ by simp) (fun k ↦ A i k * z k)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [z, k.property, mul_comm]
      simpa [Matrix.mulVec, dotProduct, hsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hg i
    simpa [z, j.property] using congrFun hz j.val

/-- Nullspace characterization of `IsBasicSolution` over any commutative ring `R`. -/
theorem isBasicSolution_iff_eq_zero_of_mulVec_eq_zero :
    IsBasicSolution A b x ↔
      A *ᵥ x = b ∧ ∀ z : n → R, A *ᵥ z = 0 → (∀ j, z j ≠ 0 → x j ≠ 0) → z = 0 := by
  rw [isBasicSolution_iff, linearIndependent_support_iff_eq_zero_of_mulVec_eq_zero]

/-- **Uniqueness of basic solutions on their support**: over any commutative ring `R`, if `x` is a
basic solution to `A *ᵥ x = b` and `A *ᵥ y = b` with `{j | y j ≠ 0} ⊆ {j | x j ≠ 0}`, then `x = y`.
-/
theorem eq_of_isBasicSolution_of_support_subset (hx : IsBasicSolution A b x) (hy : A *ᵥ y = b)
    (hsupp : ∀ j, y j ≠ 0 → x j ≠ 0) : x = y := by
  have hz0 : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hx.mulVec_eq, hy, sub_self]
  refine sub_eq_zero.mp ((isBasicSolution_iff_eq_zero_of_mulVec_eq_zero.mp hx).2 (x - y) hz0 ?_)
  intro j hxy hxj
  have hyj : y j = 0 := by_contra fun hyj ↦ hsupp j hyj hxj
  exact hxy (by simp [hxj, hyj])

/-- **Finiteness of basic solutions**: over any commutative ring `R` and finite column index type
`n`, `{x : n → R | IsBasicSolution A b x}` is finite. -/
theorem finite_setOf_isBasicSolution (A : Matrix m n R) (b : m → R) :
    {x : n → R | IsBasicSolution A b x}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x : n → R ↦ {j : n | x j ≠ 0})
    (Set.toFinite _) fun x hx y hy hEq ↦ ?_
  exact eq_of_isBasicSolution_of_support_subset hx hy.mulVec_eq fun j hyj ↦
    (Set.ext_iff.mp hEq j).mpr hyj

end BasicSolutionRing

section BasicSolutionField
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]
  {A : Matrix m n K} {b : m → K} {x : n → K}

/-- Over a field `K` with decidable equality, the finite support filter of any basic solution `x` to
`A *ᵥ x = b` has cardinality at most `Fintype.card m`. -/
theorem IsBasicSolution.card_support_le [DecidableEq K] (hx : IsBasicSolution A b x) :
    (Finset.univ.filter fun j : n ↦ x j ≠ 0).card ≤ Fintype.card m := by
  have hcard := hx.linearIndependent.fintype_card_le_finrank
  rwa [Fintype.card_subtype, Module.finrank_pi] at hcard

/-- Over a field `K`, the support `{j : n | x j ≠ 0}` of any basic solution `x` to `A *ᵥ x = b` has
cardinality (`Set.ncard`) at most `Fintype.card m`. -/
theorem IsBasicSolution.ncard_support_le (hx : IsBasicSolution A b x) :
    {j : n | x j ≠ 0}.ncard ≤ Fintype.card m := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  exact hx.card_support_le

end BasicSolutionField

section BasicFeasibleBridge
variable {m n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
  {A : Matrix m n R} {b : m → R} {c x : n → R}

/-- Every basic feasible solution is a basic solution. -/
theorem IsBasicFeasible.isBasicSolution (hx : PaperLib.LinearProgramming.IsBasicFeasible A b x) :
    IsBasicSolution A b x :=
  ⟨hx.isPrimalFeasible.mulVec_eq,
    (linearIndependent_equiv (Equiv.subtypeEquivRight fun j ↦
      ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne' (hx.isPrimalFeasible.nonneg j) hne⟩)).mp
      hx.linearIndependent⟩

/-- Equivalence between `PaperLib.LinearProgramming.IsBasicFeasible A b x` and
`IsBasicSolution A b x ∧ ∀ j, 0 ≤ x j`. -/
theorem isBasicFeasible_iff_isBasicSolution_and_nonneg :
    PaperLib.LinearProgramming.IsBasicFeasible A b x ↔ IsBasicSolution A b x ∧ ∀ j, 0 ≤ x j :=
  ⟨fun hx ↦ ⟨IsBasicFeasible.isBasicSolution hx, hx.isPrimalFeasible.nonneg⟩,
    fun ⟨hx, h0⟩ ↦ PaperLib.LinearProgramming.isBasicFeasible_iff.mpr
      ⟨⟨hx.mulVec_eq, h0⟩,
        (linearIndependent_equiv (Equiv.subtypeEquivRight fun j ↦
          ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne' (h0 j) hne⟩)).mpr hx.linearIndependent⟩⟩

/-- Whenever `x` is both basic feasible and primal optimal, `c ⬝ᵥ x` is the least element of both
the basic feasible objective image and the primal feasible objective image. -/
theorem isLeast_basicFeasible_and_primalFeasible
    (hx : PaperLib.LinearProgramming.IsBasicFeasible A b x) (hopt : IsPrimalOptimal A b c x) :
    IsLeast ((c ⬝ᵥ ·) '' {x' | PaperLib.LinearProgramming.IsBasicFeasible A b x'})
        (c ⬝ᵥ x) ∧
      IsLeast ((c ⬝ᵥ ·) '' {x' | IsPrimalFeasible A b x'}) (c ⬝ᵥ x) :=
  ⟨⟨⟨x, hx, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hopt.le_dotProduct hx'.isPrimalFeasible⟩,
    ⟨⟨x, hx.isPrimalFeasible, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hopt.le_dotProduct hx'⟩⟩

end BasicFeasibleBridge

section CaratheodoryAdler
variable {m n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Carathéodory–Adler basic feasible attainment with objective bound** (proved directly by finite
induction on support cardinality without strong LP duality): over any linearly ordered field `K`, if
`c ⬝ᵥ x'` is bounded below over primal feasible `x'`, then every primal feasible `x` admits a basic
feasible `x*` with `c ⬝ᵥ x* ≤ c ⬝ᵥ x` and `{j | x* j ≠ 0} ⊆ {j | x j ≠ 0}`. -/
theorem exists_isBasicFeasible_dotProduct_le_of_bddBelow
    {A : Matrix m n K} {b : m → K} {c x : n → K}
    (hbdd : ∃ lb : K, ∀ x', IsPrimalFeasible A b x' → lb ≤ c ⬝ᵥ x')
    (hx : IsPrimalFeasible A b x) :
    ∃ xStar : n → K, PaperLib.LinearProgramming.IsBasicFeasible A b xStar ∧ c ⬝ᵥ xStar ≤ c ⬝ᵥ x ∧
      ∀ j, xStar j ≠ 0 → x j ≠ 0 := by
  classical
  set k := (Finset.univ.filter fun j : n ↦ x j ≠ 0).card with hk_def
  clear_value k
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    subst hk_def
    by_cases hli : LinearIndependent K (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.val)
    · exact ⟨x, isBasicFeasible_iff_isBasicSolution_and_nonneg.mpr ⟨⟨hx.mulVec_eq, hli⟩, hx.nonneg⟩,
        le_rfl, fun _ h ↦ h⟩
    · rw [linearIndependent_support_iff_eq_zero_of_mulVec_eq_zero] at hli
      push Not at hli
      obtain ⟨z₀, hAz₀, hsupp₀, hz₀⟩ := hli
      have hz_ex : ∃ z : n → K,
          A *ᵥ z = 0 ∧ (∀ j, z j ≠ 0 → x j ≠ 0) ∧ 0 ≤ c ⬝ᵥ z ∧ ∃ j, 0 < z j := by
        have hpos_of_cz_pos : ∀ w : n → K, A *ᵥ w = 0 → 0 < c ⬝ᵥ w → ∃ j, 0 < w j := by
          intro w hAw hcw
          by_contra hno; push Not at hno
          obtain ⟨lb, hlb⟩ := hbdd
          let α : K := max 0 ((c ⬝ᵥ x - lb + 1) / (c ⬝ᵥ w))
          have hfeas' : IsPrimalFeasible A b (x - α • w) :=
            ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx.mulVec_eq, hAw, smul_zero, sub_zero],
              fun j ↦ sub_nonneg.mpr <|
                (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (hno j)).trans (hx.nonneg j)⟩
          have hmul : c ⬝ᵥ x - lb + 1 ≤ α * (c ⬝ᵥ w) := (div_le_iff₀ hcw).mp (le_max_right _ _)
          have hobj : c ⬝ᵥ (x - α • w) = c ⬝ᵥ x - α * (c ⬝ᵥ w) := by
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          linarith [hlb (x - α • w) hfeas']
        rcases lt_trichotomy (c ⬝ᵥ z₀) 0 with hlt | heq | hgt
        · exact ⟨-z₀, by rw [Matrix.mulVec_neg, hAz₀, neg_zero],
            fun j hj ↦ hsupp₀ j (neg_ne_zero.mp hj),
            by rw [dotProduct_neg]; exact (neg_pos.mpr hlt).le,
            hpos_of_cz_pos (-z₀) (by rw [Matrix.mulVec_neg, hAz₀, neg_zero])
              (by rw [dotProduct_neg]; exact neg_pos.mpr hlt)⟩
        · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz₀
          rcases lt_or_gt_of_ne hj₀ with hneg | hpos
          · exact ⟨-z₀, by rw [Matrix.mulVec_neg, hAz₀, neg_zero],
              fun j hj ↦ hsupp₀ j (neg_ne_zero.mp hj),
              by rw [dotProduct_neg, heq, neg_zero], j₀, neg_pos.mpr hneg⟩
          · exact ⟨z₀, hAz₀, hsupp₀, heq.ge, j₀, hpos⟩
        · exact ⟨z₀, hAz₀, hsupp₀, hgt.le, hpos_of_cz_pos z₀ hAz₀ hgt⟩
      obtain ⟨z, hAz, hsupp, hcz, j_pos, hj_pos⟩ := hz_ex
      let P : Finset n := Finset.univ.filter fun j ↦ 0 < z j
      obtain ⟨j₁, hj₁P, hmin⟩ := P.exists_min_image (fun j ↦ x j / z j)
        ⟨j_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ j_pos, hj_pos⟩⟩
      have hzj₁ : 0 < z j₁ := (Finset.mem_filter.mp hj₁P).2
      have hxj₁_ne : x j₁ ≠ 0 := hsupp j₁ hzj₁.ne'
      let α : K := x j₁ / z j₁
      have hα_nonneg : 0 ≤ α := (div_pos ((hx.nonneg j₁).lt_of_ne' hxj₁_ne) hzj₁).le
      let x' : n → K := x - α • z
      have hx'_feas : IsPrimalFeasible A b x' := by
        refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx.mulVec_eq, hAz, smul_zero,
          sub_zero], fun j ↦ ?_⟩
        change 0 ≤ x j - α * z j
        by_cases hzj : 0 < z j
        · exact sub_nonneg.mpr
            ((le_div_iff₀ hzj).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩)))
        · push Not at hzj
          exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hα_nonneg hzj).trans (hx.nonneg j))
      have hx'_obj : c ⬝ᵥ x' ≤ c ⬝ᵥ x := by
        change c ⬝ᵥ (x - α • z) ≤ c ⬝ᵥ x
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        exact sub_le_self _ (mul_nonneg hα_nonneg hcz)
      have hx'_supp : ∀ j, x' j ≠ 0 → x j ≠ 0 := fun j hxj' hxj ↦ by
        have hzj : z j = 0 := by_contra fun hzj ↦ hsupp j hzj hxj
        exact hxj' (by simp [x', hxj, hzj])
      have hx'_j₁ : x' j₁ = 0 := by
        change x j₁ - (x j₁ / z j₁) * z j₁ = 0
        rw [div_mul_cancel₀ _ hzj₁.ne', sub_self]
      have hcard_lt : (Finset.univ.filter fun j : n ↦ x' j ≠ 0).card <
          (Finset.univ.filter fun j : n ↦ x j ≠ 0).card :=
        Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hx'_supp j (Finset.mem_filter.mp hj).2⟩).mpr
          ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hxj₁_ne⟩, by simp [hx'_j₁]⟩
      obtain ⟨xStar, hxStar, hobjStar, hsuppStar⟩ := ih _ hcard_lt hx'_feas rfl
      exact ⟨xStar, hxStar, hobjStar.trans hx'_obj, fun j hj ↦ hx'_supp j (hsuppStar j hj)⟩

/-- **Fundamental theorem of linear programming (basic optimal attainment without strong duality)**:
over any linearly ordered field `K`, if a standard-form LP is primal feasible and bounded below,
there exists `x*` that is simultaneously basic feasible and primal optimal. -/
theorem exists_isBasicFeasible_and_isPrimalOptimal_of_bddBelow
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbdd : ∃ lb : K, ∀ x', IsPrimalFeasible A b x' → lb ≤ c ⬝ᵥ x') :
    ∃ xStar : n → K,
      PaperLib.LinearProgramming.IsBasicFeasible A b xStar ∧ IsPrimalOptimal A b c xStar := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨x₁, hx₁, -⟩ :=
    PaperLib.LinearProgramming.exists_isBasicFeasible_of_isPrimalFeasible hx₀
  have hfin := PaperLib.LinearProgramming.finite_setOf_isBasicFeasible A b
  obtain ⟨xStar, hxStarMem, hmin⟩ := hfin.toFinset.exists_min_image (fun x ↦ c ⬝ᵥ x)
    ⟨x₁, hfin.mem_toFinset.mpr hx₁⟩
  have hxStar : PaperLib.LinearProgramming.IsBasicFeasible A b xStar :=
    hfin.mem_toFinset.mp hxStarMem
  refine ⟨xStar, hxStar, hxStar.isPrimalFeasible, fun x' hx' ↦ ?_⟩
  obtain ⟨x'', hx'', hle, -⟩ := exists_isBasicFeasible_dotProduct_le_of_bddBelow hbdd hx'
  exact (hmin x'' (hfin.mem_toFinset.mpr hx'')).trans hle

end CaratheodoryAdler

end LinearProgramming

/-! ### 2. Matrix Tucker theorem and skew-symmetric Tucker theorem -/

namespace Matrix

section MatrixTucker
variable {m n k K : Type*} [Fintype m] [Fintype n] [Fintype k]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Matrix Tucker's key lemma**: for any `A : Matrix m n K` and `j₀ : n`, there exist `x : n → K`
and `y : m → K` with `0 ≤ x`, `A *ᵥ x = 0`, `0 ≤ y ᵥ* A`, and `0 < x j₀ + (y ᵥ* A) j₀`. -/
theorem exists_tucker_lemma_at (A : Matrix m n K) (j₀ : n) :
    ∃ (x : n → K) (y : m → K),
      0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 ≤ y ᵥ* A ∧ 0 < x j₀ + (y ᵥ* A) j₀ := by
  classical
  obtain ⟨x, φ, hx0, hsum, hφ0, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := K)
      (fun j : n ↦ fun i : m ↦ A i j) j₀
  let y : m → K := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ j : n, φ (fun i ↦ A i j) = (y ᵥ* A) j := fun j ↦ by
    conv_lhs => rw [pi_eq_sum_univ' (fun i : m ↦ A i j)]
    simp [y, vecMul, dotProduct, mul_comm]
  refine ⟨x, y, hx0, funext fun i ↦ ?_, fun j ↦ hφ_eq j ▸ hφ0 j, hφ_eq j₀ ▸ hpos⟩
  simpa [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    congrFun hsum i

/-- **Matrix Tucker's theorem**: for any `A : Matrix m n K`, there exist `x : n → K` and
`y : m → K` with `0 ≤ x`, `A *ᵥ x = 0`, `0 ≤ y ᵥ* A`, and `∀ j, 0 < x j + (y ᵥ* A) j`. -/
theorem exists_tucker_pair (A : Matrix m n K) :
    ∃ (x : n → K) (y : m → K),
      0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 ≤ y ᵥ* A ∧ ∀ j, 0 < x j + (y ᵥ* A) j := by
  classical
  obtain ⟨x, φ, hx0, hsum, hφ0, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K)
      (fun j : n ↦ fun i : m ↦ A i j)
  let y : m → K := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ j : n, φ (fun i ↦ A i j) = (y ᵥ* A) j := fun j ↦ by
    conv_lhs => rw [pi_eq_sum_univ' (fun i : m ↦ A i j)]
    simp [y, vecMul, dotProduct, mul_comm]
  refine ⟨x, y, hx0, funext fun i ↦ ?_, fun j ↦ hφ_eq j ▸ hφ0 j, fun j ↦ hφ_eq j ▸ hpos j⟩
  simpa [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    congrFun hsum i

/-- **Per-index skew-symmetric Tucker theorem**: for `B : Matrix k k K` with `Bᵀ = -B` and `i₀ : k`,
there exists `z : k → K` with `0 ≤ z`, `B *ᵥ z ≤ 0`, and `0 < z i₀ - (B *ᵥ z) i₀`. -/
theorem exists_nonneg_mulVec_nonpos_sub_pos_at_of_transpose_eq_neg
    {B : Matrix k k K} (hB : Bᵀ = -B) (i₀ : k) :
    ∃ z : k → K, 0 ≤ z ∧ B *ᵥ z ≤ 0 ∧ 0 < z i₀ - (B *ᵥ z) i₀ := by
  classical
  let M : Matrix k (k ⊕ k) K := Matrix.of fun r c ↦
    match c with
    | .inl i => if r = i then 1 else 0
    | .inr i => B r i
  obtain ⟨w, y, hw0, hMw, hyM, hpos⟩ := exists_tucker_lemma_at M (.inr i₀)
  let s : k → K := fun i ↦ w (.inl i)
  let x : k → K := fun i ↦ w (.inr i)
  have hs0 : ∀ i, 0 ≤ s i := fun i ↦ hw0 (.inl i)
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ hw0 (.inr i)
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by simpa [M, vecMul, dotProduct] using hyM (.inl i)
  have hyB : ∀ i, 0 ≤ (y ᵥ* B) i := fun i ↦ by simpa [M, vecMul, dotProduct] using hyM (.inr i)
  have hBx : B *ᵥ x = -s := funext fun r ↦ by
    have hr := congrFun hMw r
    simp only [M, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hr
    dsimp only [s, x, mulVec, dotProduct, Pi.neg_apply]
    linarith
  have hBy : B *ᵥ y = -(y ᵥ* B) := by
    have h1 : Bᵀ *ᵥ y = y ᵥ* B := mulVec_transpose B y
    rw [hB, neg_mulVec] at h1
    exact neg_eq_iff_eq_neg.mp h1
  refine ⟨x + y, fun i ↦ add_nonneg (hx0 i) (hy0 i), fun i ↦ ?_, ?_⟩
  · simp only [mulVec_add, hBx, hBy, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    linarith [hs0 i, hyB i]
  · have hpos' : 0 < x i₀ + (y ᵥ* B) i₀ := by simpa [x, M, vecMul, dotProduct] using hpos
    simp only [mulVec_add, hBx, hBy, Pi.add_apply, Pi.neg_apply]
    linarith [hy0 i₀, hs0 i₀]

/-- **Skew-symmetric Tucker theorem**: for `B : Matrix k k K` with `Bᵀ = -B`, there exists
`z : k → K` with `0 ≤ z`, `B *ᵥ z ≤ 0`, and `∀ i, 0 < z i - (B *ᵥ z) i`. -/
theorem exists_nonneg_mulVec_nonpos_sub_pos_of_transpose_eq_neg
    {B : Matrix k k K} (hB : Bᵀ = -B) :
    ∃ z : k → K, 0 ≤ z ∧ B *ᵥ z ≤ 0 ∧ ∀ i, 0 < z i - (B *ᵥ z) i := by
  choose z hz0 hBz hpos using exists_nonneg_mulVec_nonpos_sub_pos_at_of_transpose_eq_neg hB
  refine ⟨∑ j : k, z j, Finset.sum_nonneg fun j _ ↦ hz0 j, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [mulVec_sum, Finset.sum_apply]
    exact Finset.sum_nonpos fun j _ ↦ hBz j i
  · rw [mulVec_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_pos'
      (fun j _ ↦ sub_nonneg.mpr ((hBz j i).trans (hz0 j i)))
      ⟨i, Finset.mem_univ i, hpos i⟩

end MatrixTucker

end Matrix

/-! ### 3. Minimally infeasible linear systems and Conforti–Di Summa–Zambelli theorem -/

namespace Matrix

section MinimallyInfeasibleDefs
variable {m n R : Type*} [Fintype n] [Semiring R]

/-- An equality system `A *ᵥ x = b` is *minimally infeasible* if it has no solution `x : n → R`, yet
omitting any single row `i : m` produces a feasible equality subsystem. -/
def IsMinimallyInfeasibleEq (A : Matrix m n R) (b : m → R) : Prop :=
  (¬ ∃ x : n → R, A *ᵥ x = b) ∧ ∀ i : m, ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k = b k

lemma isMinimallyInfeasibleEq_def (A : Matrix m n R) (b : m → R) :
    A.IsMinimallyInfeasibleEq b =
      ((¬ ∃ x : n → R, A *ᵥ x = b) ∧ ∀ i : m, ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k = b k) := rfl

@[simp, grind =] lemma isMinimallyInfeasibleEq_iff {A : Matrix m n R} {b : m → R} :
    A.IsMinimallyInfeasibleEq b ↔
      (¬ ∃ x : n → R, A *ᵥ x = b) ∧ ∀ i : m, ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k = b k := .rfl

/-- Infeasibility `¬ ∃ x, A *ᵥ x = b` of a minimally infeasible equality system. -/
theorem IsMinimallyInfeasibleEq.not_exists_mulVec_eq {A : Matrix m n R} {b : m → R}
    (h : A.IsMinimallyInfeasibleEq b) : ¬ ∃ x : n → R, A *ᵥ x = b := h.1

/-- Feasibility when omitting row `i` in a minimally infeasible equality system. -/
theorem IsMinimallyInfeasibleEq.exists_forall_ne_eq {A : Matrix m n R} {b : m → R}
    (h : A.IsMinimallyInfeasibleEq b) (i : m) :
    ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k = b k := h.2 i

/-- Any minimally infeasible equality system has a nonempty row index type `m`. -/
theorem IsMinimallyInfeasibleEq.nonempty {A : Matrix m n R} {b : m → R}
    (h : A.IsMinimallyInfeasibleEq b) : Nonempty m := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  exact h.not_exists_mulVec_eq ⟨0, Subsingleton.elim _ _⟩

variable [LE R]

/-- An inequality system `A *ᵥ x ≤ b` is *minimally infeasible* if it has no solution `x : n → R`,
yet omitting any single inequality `i : m` produces a feasible subsystem. -/
def IsMinimallyInfeasibleIneq (A : Matrix m n R) (b : m → R) : Prop :=
  (¬ ∃ x : n → R, A *ᵥ x ≤ b) ∧ ∀ i : m, ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k ≤ b k

lemma isMinimallyInfeasibleIneq_def (A : Matrix m n R) (b : m → R) :
    A.IsMinimallyInfeasibleIneq b =
      ((¬ ∃ x : n → R, A *ᵥ x ≤ b) ∧ ∀ i : m, ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k ≤ b k) := rfl

@[simp, grind =] lemma isMinimallyInfeasibleIneq_iff {A : Matrix m n R} {b : m → R} :
    A.IsMinimallyInfeasibleIneq b ↔
      (¬ ∃ x : n → R, A *ᵥ x ≤ b) ∧ ∀ i : m, ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k ≤ b k := .rfl

/-- Infeasibility `¬ ∃ x, A *ᵥ x ≤ b` of a minimally infeasible inequality system. -/
theorem IsMinimallyInfeasibleIneq.not_exists_mulVec_le {A : Matrix m n R} {b : m → R}
    (h : A.IsMinimallyInfeasibleIneq b) : ¬ ∃ x : n → R, A *ᵥ x ≤ b := h.1

/-- Feasibility when omitting row `i` in a minimally infeasible inequality system. -/
theorem IsMinimallyInfeasibleIneq.exists_forall_ne_le {A : Matrix m n R} {b : m → R}
    (h : A.IsMinimallyInfeasibleIneq b) (i : m) :
    ∃ x : n → R, ∀ k : m, k ≠ i → (A *ᵥ x) k ≤ b k := h.2 i

/-- Any minimally infeasible inequality system has a nonempty row index type `m`. -/
theorem IsMinimallyInfeasibleIneq.nonempty {A : Matrix m n R} {b : m → R}
    (h : A.IsMinimallyInfeasibleIneq b) : Nonempty m := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  exact h.not_exists_mulVec_le ⟨0, fun i ↦ hempty.elim i⟩

/-- A mixed equality–inequality system (equalities on `R_eq`, inequalities outside `R_eq`) is
*minimally infeasible* if it is infeasible yet omitting any single row `i : m` is feasible. -/
def IsMinimallyInfeasibleMixed (R_eq : Set m) (A : Matrix m n R) (b : m → R) : Prop :=
  (¬ ∃ x : n → R, (∀ k ∈ R_eq, (A *ᵥ x) k = b k) ∧ ∀ k ∉ R_eq, (A *ᵥ x) k ≤ b k) ∧
    ∀ i : m, ∃ x : n → R,
      (∀ k ∈ R_eq, k ≠ i → (A *ᵥ x) k = b k) ∧ ∀ k ∉ R_eq, k ≠ i → (A *ᵥ x) k ≤ b k

lemma isMinimallyInfeasibleMixed_def (R_eq : Set m) (A : Matrix m n R) (b : m → R) :
    A.IsMinimallyInfeasibleMixed R_eq b =
      ((¬ ∃ x : n → R, (∀ k ∈ R_eq, (A *ᵥ x) k = b k) ∧ ∀ k ∉ R_eq, (A *ᵥ x) k ≤ b k) ∧
        ∀ i : m, ∃ x : n → R,
          (∀ k ∈ R_eq, k ≠ i → (A *ᵥ x) k = b k) ∧ ∀ k ∉ R_eq, k ≠ i → (A *ᵥ x) k ≤ b k) := rfl

@[simp, grind =] lemma isMinimallyInfeasibleMixed_iff {R_eq : Set m} {A : Matrix m n R}
    {b : m → R} :
    A.IsMinimallyInfeasibleMixed R_eq b ↔
      (¬ ∃ x : n → R, (∀ k ∈ R_eq, (A *ᵥ x) k = b k) ∧ ∀ k ∉ R_eq, (A *ᵥ x) k ≤ b k) ∧
        ∀ i : m, ∃ x : n → R,
          (∀ k ∈ R_eq, k ≠ i → (A *ᵥ x) k = b k) ∧ ∀ k ∉ R_eq, k ≠ i → (A *ᵥ x) k ≤ b k := .rfl

/-- Infeasibility of a minimally infeasible mixed system. -/
theorem IsMinimallyInfeasibleMixed.not_exists_mixed {R_eq : Set m} {A : Matrix m n R} {b : m → R}
    (h : A.IsMinimallyInfeasibleMixed R_eq b) :
    ¬ ∃ x : n → R, (∀ k ∈ R_eq, (A *ᵥ x) k = b k) ∧ ∀ k ∉ R_eq, (A *ᵥ x) k ≤ b k := h.1

/-- Single-row omission feasibility of a minimally infeasible mixed system. -/
theorem IsMinimallyInfeasibleMixed.exists_forall_ne_mixed {R_eq : Set m} {A : Matrix m n R}
    {b : m → R} (h : A.IsMinimallyInfeasibleMixed R_eq b) (i : m) :
    ∃ x : n → R, (∀ k ∈ R_eq, k ≠ i → (A *ᵥ x) k = b k) ∧
      ∀ k ∉ R_eq, k ≠ i → (A *ᵥ x) k ≤ b k := h.2 i

theorem isMinimallyInfeasibleMixed_empty {A : Matrix m n R} {b : m → R} :
    A.IsMinimallyInfeasibleMixed ∅ b ↔ A.IsMinimallyInfeasibleIneq b := by
  simp [isMinimallyInfeasibleMixed_iff, isMinimallyInfeasibleIneq_iff, Pi.le_def]

theorem isMinimallyInfeasibleMixed_univ {A : Matrix m n R} {b : m → R} :
    A.IsMinimallyInfeasibleMixed Set.univ b ↔ A.IsMinimallyInfeasibleEq b := by
  simp [isMinimallyInfeasibleMixed_iff, isMinimallyInfeasibleEq_iff, funext_iff]

end MinimallyInfeasibleDefs

section FredholmField
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]

/-- **Fredholm solvability alternative**: over any field `K`, `A *ᵥ x = b` has no solution
`x : n → K` if and only if there exists `y : m → K` with `y ᵥ* A = 0` and `y ⬝ᵥ b = -1`. -/
theorem not_exists_mulVec_eq_iff (A : Matrix m n K) (b : m → K) :
    (¬ ∃ x : n → K, A *ᵥ x = b) ↔ ∃ y : m → K, y ᵥ* A = 0 ∧ y ⬝ᵥ b = -1 := by
  classical
  refine ⟨fun hno ↦ ?_, fun ⟨y, hyA, hyb⟩ ⟨x, hx⟩ ↦ ?_⟩
  · let S : Submodule K (m → K) := LinearMap.range A.mulVecLin
    have hnb : S.mkQ (-b) ≠ 0 := fun h0 ↦ by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, neg_mem_iff] at h0
      obtain ⟨x, hx⟩ := h0; exact hno ⟨x, hx⟩
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hnb
    let ψ : Module.Dual K (m → K) := φ.comp S.mkQ
    let y : m → K := fun i ↦ ψ (Pi.single i 1)
    have hψ : ∀ v : m → K, y ⬝ᵥ v = ψ v := fun v ↦ by
      conv_rhs => rw [pi_eq_sum_univ' v]
      simp [y, dotProduct, mul_comm]
    refine ⟨y, funext fun j ↦ ?_, ?_⟩
    · have hj : A *ᵥ Pi.single j 1 ∈ S := ⟨Pi.single j 1, rfl⟩
      have h0 : ψ (A *ᵥ Pi.single j 1) = 0 := by
        simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero S).mpr hj, map_zero]
      have hv : (y ᵥ* A) j = y ⬝ᵥ (A *ᵥ Pi.single j 1) := by rw [dotProduct_mulVec]; simp
      rw [hv, hψ, h0]; rfl
    · rw [hψ]
      have hb : ψ (-b) = 1 := hφ
      rw [map_neg] at hb; exact neg_eq_iff_eq_neg.mp hb
  · have h0 : y ⬝ᵥ b = 0 := by rw [← hx, dotProduct_mulVec, hyA, zero_dotProduct]
    exact one_ne_zero (neg_eq_zero.mp (h0 ▸ hyb).symm)

private lemma mul_sub_eq_one_of_forall_ne_eq {A : Matrix m n K} {b y : m → K} {x : n → K} {i : m}
    (hyA : y ᵥ* A = 0) (hyb : y ⬝ᵥ b = -1) (hx : ∀ k : m, k ≠ i → (A *ᵥ x) k = b k) :
    y i * ((A *ᵥ x) i - b i) = 1 := by
  have h1 : y ⬝ᵥ (A *ᵥ x - b) = 1 := by
    rw [dotProduct_sub, dotProduct_mulVec, hyA, zero_dotProduct, hyb, sub_neg_eq_add, zero_add]
  have h2 : y ⬝ᵥ (A *ᵥ x - b) = y i * ((A *ᵥ x) i - b i) := by
    rw [dotProduct, Finset.sum_eq_single i]
    · rfl
    · intro k _ hki; simp [hx k hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  exact h2.symm.trans h1

/-- For a minimally infeasible equality system `A *ᵥ x = b` over a field `K`, there exists a unique
certificate `y : m → K` satisfying `y ᵥ* A = 0` and `y ⬝ᵥ b = -1`. -/
theorem IsMinimallyInfeasibleEq.existsUnique_vecMul_eq_zero_and_dotProduct_eq_neg_one
    {A : Matrix m n K} {b : m → K} (h : A.IsMinimallyInfeasibleEq b) :
    ∃! y : m → K, y ᵥ* A = 0 ∧ y ⬝ᵥ b = -1 := by
  classical
  obtain ⟨y, hyA, hyb⟩ := (not_exists_mulVec_eq_iff A b).mp h.not_exists_mulVec_eq
  refine ⟨y, ⟨hyA, hyb⟩, fun y' ⟨hy'A, hy'b⟩ ↦ funext fun i ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.exists_forall_ne_eq i
  have hdiff_ne : (A *ᵥ x) i - b i ≠ 0 := fun h0 ↦
    h.not_exists_mulVec_eq
      ⟨x, funext fun k ↦ if hk : k = i then hk ▸ sub_eq_zero.mp h0 else hx k hk⟩
  exact mul_right_cancel₀ hdiff_ne
    ((mul_sub_eq_one_of_forall_ne_eq hy'A hy'b hx).trans
      (mul_sub_eq_one_of_forall_ne_eq hyA hyb hx).symm)

end FredholmField

section ConfortiDiSummaZambelli
variable {m n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Matrix m n K} {b : m → K}

/-- **Conforti–Di Summa–Zambelli theorem (mixed systems)**: over any linearly ordered field `K` and
finite row index type `m`, if `A *ᵥ x ≤ b` is minimally infeasible, then `A` is minimally infeasible
for every mixed equality–inequality specification `R_eq : Set m`. -/
theorem IsMinimallyInfeasibleIneq.isMinimallyInfeasibleMixed [Finite m]
    (hmin : A.IsMinimallyInfeasibleIneq b) (R_eq : Set m) :
    A.IsMinimallyInfeasibleMixed R_eq b := by
  classical
  cases nonempty_fintype m
  suffices hall : ∀ (c : ℕ) (S : Finset m), S.card = c →
      A.IsMinimallyInfeasibleMixed (S : Set m) b by
    simpa using hall R_eq.toFinset.card R_eq.toFinset rfl
  intro c
  induction c with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero.mp hS, Finset.coe_empty, isMinimallyInfeasibleMixed_empty]
    exact hmin
  | succ c ih =>
    intro S₁ hS₁
    have hpos_card : 0 < S₁.card := by omega
    obtain ⟨h, hhS₁⟩ := Finset.card_pos.mp hpos_card
    let S : Finset m := S₁.erase h
    have hhS : h ∉ S := Finset.notMem_erase h S₁
    have hS₁_eq : insert h S = S₁ := Finset.insert_erase hhS₁
    have hScard : S.card = c := by
      have hcard := Finset.card_erase_add_one hhS₁
      dsimp only [S]; omega
    have hS_min := ih S hScard
    rw [← hS₁_eq]
    refine ⟨fun ⟨x, hxEq, hxLe⟩ ↦ hmin.not_exists_mulVec_le ⟨x, fun r ↦ ?_⟩, fun j ↦ ?_⟩
    · by_cases hr : r ∈ ((insert h S : Finset m) : Set m)
      · exact (hxEq r hr).le
      · exact hxLe r hr
    · by_cases hjh : j = h
      · subst hjh
        obtain ⟨x, hxEq, hxLe⟩ := hS_min.exists_forall_ne_mixed j
        refine ⟨x, fun r hr hne ↦ hxEq r ?_ hne, fun r hr hne ↦ hxLe r ?_ hne⟩
        · rcases Finset.mem_insert.mp hr with rfl | hrS
          · exact False.elim (hne rfl)
          · exact hrS
        · exact fun hrS ↦ hr (Finset.mem_insert_of_mem hrS)
      · by_cases hjS : j ∈ S
        · let S' : Finset m := insert h (S.erase j)
          have hhS' : h ∉ S.erase j := fun hh ↦ hhS (Finset.mem_of_mem_erase hh)
          have hS'card : S'.card = c := by
            dsimp only [S']
            rw [Finset.card_insert_of_notMem hhS']
            have := Finset.card_erase_add_one hjS
            omega
          obtain ⟨x, hxEq, hxLe⟩ := (ih S' hS'card).exists_forall_ne_mixed j
          refine ⟨x, fun r hr hne ↦ hxEq r ?_ hne, fun r hr hne ↦ hxLe r ?_ hne⟩
          · rcases Finset.mem_insert.mp hr with rfl | hrS
            · exact Finset.mem_insert_self r _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hrS⟩)
          · intro hrS'
            apply hr
            rcases Finset.mem_insert.mp hrS' with rfl | hrErase
            · exact Finset.mem_insert_self r S
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hrErase)
        · obtain ⟨xh, hxhEq, hxhLe⟩ := hS_min.exists_forall_ne_mixed h
          have hxh_gt : b h < (A *ᵥ xh) h := by
            by_contra hle; push Not at hle
            refine hS_min.not_exists_mixed ⟨xh, fun r hr ↦ hxhEq r hr fun hrh ↦ hhS (hrh ▸ hr),
              fun r hr ↦ if hrh : r = h then hrh ▸ hle else hxhLe r hr hrh⟩
          obtain ⟨xj, hxjEq, hxjLe⟩ := hS_min.exists_forall_ne_mixed j
          rcases (hxjLe h hhS (Ne.symm hjh)).eq_or_lt with hxj_eq | hxj_lt
          · refine ⟨xj, fun r hr hne ↦ ?_, fun r hr hne ↦ ?_⟩
            · rcases Finset.mem_insert.mp hr with rfl | hrS
              · exact hxj_eq
              · exact hxjEq r hrS hne
            · exact hxjLe r (fun hrS ↦ hr (Finset.mem_insert_of_mem hrS)) hne
          · let denom : K := (A *ᵥ xh) h - (A *ᵥ xj) h
            have hdenom_pos : 0 < denom := sub_pos.mpr (hxj_lt.trans hxh_gt)
            let θ : K := (b h - (A *ᵥ xj) h) / denom
            have hθ_nonneg : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxj_lt.le) hdenom_pos.le
            have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr <|
              (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
            let x : n → K := (1 - θ) • xj + θ • xh
            have hAx : ∀ r : m, (A *ᵥ x) r = (1 - θ) * (A *ᵥ xj) r + θ * (A *ᵥ xh) r := fun r ↦ by
              simp [x, mulVec_add, mulVec_smul]
            refine ⟨x, fun r hr hne ↦ ?_, fun r hr hne ↦ ?_⟩
            · rw [hAx r]
              rcases Finset.mem_insert.mp hr with rfl | hrS
              · have hcancel : θ * denom = b r - (A *ᵥ xj) r := div_mul_cancel₀ _ hdenom_pos.ne'
                dsimp [denom] at hcancel; linarith
              · rw [hxjEq r hrS hne, hxhEq r hrS fun hrh ↦ hhS (hrh ▸ hrS)]; ring
            · rw [hAx r]
              have hrS : r ∉ (S : Set m) := fun hrS ↦ hr (Finset.mem_insert_of_mem hrS)
              have hrh : r ≠ h := fun hrh ↦ hr (hrh ▸ Finset.mem_insert_self h S)
              calc (1 - θ) * (A *ᵥ xj) r + θ * (A *ᵥ xh) r
                  ≤ (1 - θ) * b r + θ * b r := add_le_add
                    (mul_le_mul_of_nonneg_left (hxjLe r hrS hne) h1θ_nonneg)
                    (mul_le_mul_of_nonneg_left (hxhLe r hrS hrh) hθ_nonneg)
                _ = b r := by ring

/-- **Conforti–Di Summa–Zambelli theorem, part (i)**: if `A *ᵥ x ≤ b` is minimally infeasible over a
linearly ordered field `K`, then `A *ᵥ x = b` is minimally infeasible. -/
theorem IsMinimallyInfeasibleIneq.isMinimallyInfeasibleEq [Finite m]
    (hmin : A.IsMinimallyInfeasibleIneq b) : A.IsMinimallyInfeasibleEq b :=
  isMinimallyInfeasibleMixed_univ.mp (hmin.isMinimallyInfeasibleMixed Set.univ)

/-- **Conforti–Di Summa–Zambelli theorem, part (ii)**: if `A *ᵥ x ≤ b` is minimally infeasible over
a linearly ordered field `K`, then for every `i : m` there exists `x : n → K` with
`b i < (A *ᵥ x) i` and `∀ k ≠ i, (A *ᵥ x) k = b k`. -/
theorem IsMinimallyInfeasibleIneq.exists_gt_and_forall_ne_eq [Finite m]
    (hmin : A.IsMinimallyInfeasibleIneq b) (i : m) :
    ∃ x : n → K, b i < (A *ᵥ x) i ∧ ∀ k : m, k ≠ i → (A *ᵥ x) k = b k := by
  classical
  obtain ⟨x, hx⟩ := hmin.isMinimallyInfeasibleEq.exists_forall_ne_eq i
  refine ⟨x, ?_, hx⟩
  by_contra hle; push Not at hle
  exact hmin.not_exists_mulVec_le ⟨x, fun k ↦ if hki : k = i then hki ▸ hle else (hx k hki).le⟩

/-- **Adler's strict dual certificate**: if `A *ᵥ x ≤ b` is minimally infeasible over a linearly
ordered field `K`, there exists `y : m → K` with `(∀ i, 0 < y i) ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b = -1`
(proved directly via the Fredholm alternative and single-row reversal without Farkas). -/
theorem IsMinimallyInfeasibleIneq.exists_pos_vecMul_eq_zero_and_dotProduct_eq_neg_one [Fintype m]
    (hmin : A.IsMinimallyInfeasibleIneq b) :
    ∃ y : m → K, (∀ i, 0 < y i) ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b = -1 := by
  obtain ⟨y, hyA, hyb⟩ :=
    (not_exists_mulVec_eq_iff A b).mp hmin.isMinimallyInfeasibleEq.not_exists_mulVec_eq
  refine ⟨y, fun i ↦ ?_, hyA, hyb⟩
  obtain ⟨x, hgt, hx⟩ := hmin.exists_gt_and_forall_ne_eq i
  have hprod : 0 < y i * ((A *ᵥ x) i - b i) := by
    rw [mul_sub_eq_one_of_forall_ne_eq hyA hyb hx]; exact zero_lt_one
  exact pos_of_mul_pos_left hprod (sub_nonneg.mpr hgt.le)

/-- Uniqueness refinement of Adler's strict dual certificate. -/
theorem IsMinimallyInfeasibleIneq.existsUnique_pos_vecMul_eq_zero_and_dotProduct_eq_neg_one
    [Fintype m] (hmin : A.IsMinimallyInfeasibleIneq b) :
    ∃! y : m → K, (∀ i, 0 < y i) ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b = -1 := by
  obtain ⟨y, hypos, hyA, hyb⟩ := hmin.exists_pos_vecMul_eq_zero_and_dotProduct_eq_neg_one
  obtain ⟨_, _, huniq⟩ :=
    hmin.isMinimallyInfeasibleEq.existsUnique_vecMul_eq_zero_and_dotProduct_eq_neg_one
  exact ⟨y, ⟨hypos, hyA, hyb⟩, fun y' ⟨_, hy'A, hy'b⟩ ↦
    (huniq y' ⟨hy'A, hy'b⟩).trans (huniq y ⟨hyA, hyb⟩).symm⟩

end ConfortiDiSummaZambelli

end Matrix

/-! ### 4. Nontrivial `Fin 2` non-vacuity and separation witnesses -/

namespace LinearProgramming

section Witnesses

/-- Positive `Fin 2` witness for `IsBasicSolution` (basic yet not basic feasible). -/
theorem exists_isBasicSolution_fin2 :
    ∃ x : Fin 2 → ℝ, IsBasicSolution (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] x :=
  ⟨![1, -1], isBasicSolution_iff_eq_zero_of_mulVec_eq_zero.mpr
    ⟨by simp, fun _ hAz _ ↦ by simpa using hAz⟩⟩

/-- Negative `Fin 2` witness for `IsBasicSolution` (satisfies `A *ᵥ x = b`, yet non-basic). -/
theorem exists_not_isBasicSolution_fin2 :
    ∃ x : Fin 2 → ℝ, ¬ IsBasicSolution (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2) x := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hli := (isBasicSolution_iff_eq_zero_of_mulVec_eq_zero.mp h).2 ![1, -1]
    (funext fun i ↦ by fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun _ _ ↦ one_ne_zero)
  have h0 := congrFun hli 0; norm_num at h0

/-- Positive `Fin 2` witness for `IsBasicFeasible` on the rank-1 system `x₀ + x₁ = 2`. -/
theorem exists_isBasicFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, PaperLib.LinearProgramming.IsBasicFeasible
      (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2) x := by
  refine ⟨![2, 0], isBasicFeasible_iff_isBasicSolution_and_nonneg.mpr ⟨⟨funext fun i ↦ by
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two], ?_⟩,
    fun j ↦ by fin_cases j <;> norm_num⟩⟩
  rw [linearIndependent_support_iff_eq_zero_of_mulVec_eq_zero]
  intro z hAz hsupp
  have hz1 : z 1 = 0 := by_contra fun hz1 ↦ hsupp 1 hz1 rfl
  have hz0 : z 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz1] using congrFun hAz 0
  ext j; fin_cases j <;> assumption

/-- Negative `Fin 2` witness for `IsBasicFeasible` (primal feasible yet non-basic). -/
theorem exists_not_isBasicFeasible_fin2 :
    ∃ x : Fin 2 → ℝ, ¬ PaperLib.LinearProgramming.IsBasicFeasible
      (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2) x := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hbs : IsBasicSolution (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2) (fun _ ↦ 1) :=
    (isBasicFeasible_iff_isBasicSolution_and_nonneg.mp h).1
  have hli := (isBasicSolution_iff_eq_zero_of_mulVec_eq_zero.mp hbs).2 ![1, -1]
    (funext fun i ↦ by fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun _ _ ↦ one_ne_zero)
  have h0 := congrFun hli 0; norm_num at h0

end Witnesses

end LinearProgramming

namespace Matrix

section Witnesses

/-- Positive `Fin 2` witness for `Matrix.IsMinimallyInfeasibleIneq`. -/
theorem exists_isMinimallyInfeasibleIneq_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), A.IsMinimallyInfeasibleIneq b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  refine ⟨A, ![0, -1], fun ⟨x, hx⟩ ↦ ?_, fun i ↦ ?_⟩
  · have h0 := hx 0; have h1 := hx 1
    simp only [A, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Fin.isValue, ↓reduceIte,
      one_mul, Matrix.cons_val_zero, (show (1 : Fin 2) ≠ 0 by decide), neg_mul,
      Matrix.cons_val_one] at h0 h1
    linarith
  · fin_cases i
    · exact ⟨![1, 0], fun k hk ↦ by
        fin_cases k
        · exact False.elim (hk rfl)
        · norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨![0, 0], fun k hk ↦ by
        fin_cases k
        · norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
        · exact False.elim (hk rfl)⟩

/-- Negative `Fin 2` witness for `Matrix.IsMinimallyInfeasibleIneq` (infeasible yet non-minimal). -/
theorem exists_not_isMinimallyInfeasibleIneq_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), ¬ A.IsMinimallyInfeasibleIneq b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, ![-1, 0], fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.exists_forall_ne_le 1
  have h0 : (0 : ℝ) ≤ -1 := by simpa [A, mulVec, dotProduct] using hx 0 (by decide)
  linarith

/-- Positive `Fin 2` witness for `Matrix.IsMinimallyInfeasibleEq`. -/
theorem exists_isMinimallyInfeasibleEq_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), A.IsMinimallyInfeasibleEq b := by
  obtain ⟨A, b, h⟩ := exists_isMinimallyInfeasibleIneq_fin2
  exact ⟨A, b, h.isMinimallyInfeasibleEq⟩

/-- Negative `Fin 2` witness for `Matrix.IsMinimallyInfeasibleEq` (infeasible yet non-minimal). -/
theorem exists_not_isMinimallyInfeasibleEq_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), ¬ A.IsMinimallyInfeasibleEq b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, ![-1, 0], fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.exists_forall_ne_eq 1
  have h0 : (0 : ℝ) = -1 := by simpa [A, mulVec, dotProduct] using hx 0 (by decide)
  norm_num at h0

/-- Positive `Fin 2` witness for `Matrix.IsMinimallyInfeasibleMixed` with `R_eq = {0}`. -/
theorem exists_isMinimallyInfeasibleMixed_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      A.IsMinimallyInfeasibleMixed ({0} : Set (Fin 2)) b := by
  obtain ⟨A, b, h⟩ := exists_isMinimallyInfeasibleIneq_fin2
  exact ⟨A, b, h.isMinimallyInfeasibleMixed {0}⟩

/-- Negative `Fin 2` witness for `Matrix.IsMinimallyInfeasibleMixed` with `R_eq = {1}`. -/
theorem exists_not_isMinimallyInfeasibleMixed_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      ¬ A.IsMinimallyInfeasibleMixed ({1} : Set (Fin 2)) b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, ![-1, 0], fun h ↦ ?_⟩
  obtain ⟨x, _, hxLe⟩ := h.exists_forall_ne_mixed 1
  have h0 : (0 : ℝ) ≤ -1 := by simpa [A, mulVec, dotProduct] using hxLe 0 (by simp) (by decide)
  linarith

end Witnesses

end Matrix
