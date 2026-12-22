module

public import PaperLib.Combinatorics.Young.DominanceKostka
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule

import TauCeti.Combinatorics.Young.BenderKnuth

/-!
# Integer Kostka Matrix, Unitriangular Inverse, and Dominance Monotonicity

This module develops the integer Kostka transition matrix `K_n` indexed by partitions of `n`, its
unitriangular inverse `K_n⁻¹` over `ℤ`, the resulting inverse Young's rule for irreducible Specht
characters of `S_n`, and the dominance monotonicity of Kostka numbers `K_{α, γ} ≤ K_{α, ν}` whenever
`γ` dominates `ν`:

1. **Integer Kostka matrix and unitriangular inverse over `ℤ` (`Nat.Partition.kostkaMatrix`,
   `Nat.Partition.invKostkaMatrix`)**: `kostkaMatrix n` has `(α, β)`-entry `(kostkaNumber α β : ℤ)`,
   ones on the diagonal, and zeros whenever `¬ α.Dominates β`. Using a strictly dominance-monotone
   double partial-sum statistic bounded by `n * (n + 1)`, we prove `(kostkaMatrix n - 1) ^ (n *
   (n + 1) + 1) = 0`, deduce `IsUnit (kostkaMatrix n)` and `IsUnit (kostkaMatrix n).det` via the
   truncated geometric series, and establish unitriangularity (`invKostkaMatrix_self` and
   `invKostkaMatrix_eq_zero_of_not_dominates`) of `invKostkaMatrix n = (kostkaMatrix n)⁻¹`.
2. **Inverse Young's rule for Specht characters
   (`Nat.Partition.spechtChar_eq_sum_invKostkaMatrix_mul_char_permutationModule`,
   `Nat.Partition.spechtChar_eq_sum_dominates_invKostkaMatrix_mul_char_permutationModule`)**:
   inverting `TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar` expresses every
   irreducible Specht character `χ^ν` as an integer linear combination of Young permutation
   characters `ψ^γ` supported on partitions `γ` dominating `ν`.
3. **Content-permutation invariance, two-coordinate squeeze monotonicity, and dominance
   monotonicity (`YoungDiagram.diagramKostkaNumber_comp_swap`,
   `YoungDiagram.diagramKostkaNumber_comp_perm_fin`, `YoungDiagram.diagramKostkaNumber_squeeze_le`,
   `Nat.Partition.kostkaNumber_le_of_dominates`)**: Bender-Knuth involutions yield invariance of
   `diagramKostkaNumber μ w` under arbitrary transpositions of letters (and permutations of finite
   prefixes). Conjugating `(i, j)` to `(0, 1)` and recutting row `0` at `a` yields an explicit
   injection proving `K_{μ, w[i ↦ a+1, j ↦ b-1]} ≤ K_{μ, w[i ↦ a, j ↦ b]}` for `1 ≤ b ≤ a`, and
   iterating Brylawski single-unit raising/lowering steps proves `K_{α, γ} ≤ K_{α, ν}` whenever
   `γ.Dominates ν`.
4. **Concrete `n = 3` witnesses (`Nat.Partition.kostkaMatrix_three_witnesses`)**: verifies the
   negative off-diagonal inverse entry `K_3⁻¹([3], [2, 1]) = -1` and strict dominance monotonicity
   `K_{[2, 1], [2, 1]} < K_{[2, 1], [1, 1, 1]}`.

## Main declarations

- `Nat.Partition.kostkaMatrix`, `Nat.Partition.kostkaMatrix_def`,
  `Nat.Partition.kostkaMatrix_apply`, `Nat.Partition.kostkaMatrix_self`,
  `Nat.Partition.kostkaMatrix_eq_zero_of_not_dominates`,
  `Nat.Partition.kostkaMatrix_sub_one_pow_eq_zero`,
  `Nat.Partition.isNilpotent_kostkaMatrix_sub_one`, `Nat.Partition.isUnit_kostkaMatrix`,
  `Nat.Partition.isUnit_det_kostkaMatrix`:
  integer Kostka matrix, strict nilpotency of `kostkaMatrix n - 1`, and invertibility over `ℤ`.
- `Nat.Partition.invKostkaMatrix`, `Nat.Partition.invKostkaMatrix_def`,
  `Nat.Partition.invKostkaMatrix_eq_sum_pow`, `Nat.Partition.kostkaMatrix_mul_invKostkaMatrix`,
  `Nat.Partition.invKostkaMatrix_mul_kostkaMatrix`, `Nat.Partition.invKostkaMatrix_self`,
  `Nat.Partition.invKostkaMatrix_eq_zero_of_not_dominates`:
  inverse Kostka matrix over `ℤ`, Neumann-series expansion, two-sided inverse identities, and
  dominance unitriangularity.
- `Nat.Partition.spechtChar_eq_sum_invKostkaMatrix_mul_char_permutationModule`,
  `Nat.Partition.spechtChar_eq_sum_dominates_invKostkaMatrix_mul_char_permutationModule`:
  inverse Young's rule expanding Specht characters in permutation module characters.
- `YoungDiagram.diagramKostkaNumber_comp_swap_succ`, `YoungDiagram.diagramKostkaNumber_comp_swap`,
  `YoungDiagram.diagramKostkaNumber_comp_perm_fin`, `YoungDiagram.diagramKostkaNumber_squeeze_le`,
  `Nat.Partition.kostkaNumber_le_of_dominates`, `Nat.Partition.kostkaMatrix_le_of_dominates`:
  content-permutation invariance, two-coordinate squeeze monotonicity, and dominance monotonicity
  of Kostka numbers.
- `Nat.Partition.kostkaMatrix_three_witnesses`:
  concrete `n = 3` inverse-entry and strict-monotonicity witnesses.

## References

* Ernesto Vallejo, Pedro David Sánchez Salazar, *On the computation of Kronecker coefficients I:
  column-row polytopes*, arXiv:2510.16278 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Nat.Partition

open TauCeti
open YoungDiagram (ofPartition)

/-! ### Part 1: Integer Kostka matrix and unitriangular inverse over `ℤ` -/

/-- The **integer Kostka matrix** `K_n` indexed by partitions of `n`, whose `(α, β)`-entry is the
Kostka number `(kostkaNumber α β : ℤ)`. -/
noncomputable def kostkaMatrix (n : ℕ) : Matrix n.Partition n.Partition ℤ :=
  Matrix.of fun α β ↦ (kostkaNumber α β : ℤ)

/-- Defining `Matrix.of` formula for `Nat.Partition.kostkaMatrix`. -/
theorem kostkaMatrix_def (n : ℕ) :
    kostkaMatrix n = Matrix.of fun α β ↦ (kostkaNumber α β : ℤ) :=
  (rfl)

/-- Entry evaluation for `Nat.Partition.kostkaMatrix`. -/
@[simp, grind =]
theorem kostkaMatrix_apply (n : ℕ) (α β : n.Partition) :
    kostkaMatrix n α β = (kostkaNumber α β : ℤ) :=
  (rfl)

/-- Diagonal entries of the integer Kostka matrix equal `1`. -/
theorem kostkaMatrix_self {n : ℕ} (α : n.Partition) : kostkaMatrix n α α = 1 := by
  rw [kostkaMatrix_apply, kostkaNumber_self, Nat.cast_one]

/-- Off the dominance order, the integer Kostka matrix vanishes: `K_{α, β} = 0` unless `α`
dominates `β`. -/
theorem kostkaMatrix_eq_zero_of_not_dominates {n : ℕ} {α β : n.Partition} (h : ¬α.Dominates β) :
    kostkaMatrix n α β = 0 := by
  rw [kostkaMatrix_apply, kostkaNumber_eq_zero_of_not_dominates h, Nat.cast_zero]

section NilpotencyHelpers

/-- Sum of the first `n + 1` partial row-length sums of `ofPartition α`, strictly monotone along
strict dominance on `n.Partition` and bounded above by `n * (n + 1)`. -/
private def domStat {n : ℕ} (α : n.Partition) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range k, (ofPartition α).rowLen i

private theorem sum_range_rowLen_ofPartition_le {n : ℕ} (α : n.Partition) (k : ℕ) :
    ∑ i ∈ Finset.range k, (ofPartition α).rowLen i ≤ n := by
  rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (YoungDiagram.card_ofPartition α)

private theorem domStat_le {n : ℕ} (α : n.Partition) : domStat α ≤ n * (n + 1) := by
  calc
    domStat α ≤ ∑ _k ∈ Finset.range (n + 1), n :=
      Finset.sum_le_sum fun k _ ↦ sum_range_rowLen_ofPartition_le α k
    _ = (n + 1) * n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = n * (n + 1) := Nat.mul_comm _ _

private theorem domStat_lt_of_dominates_of_ne {n : ℕ} {α β : n.Partition}
    (hdom : α.Dominates β) (hne : α ≠ β) : domStat β < domStat α := by
  have hdom' := YoungDiagram.dominates_iff.mp (YoungDiagram.dominates_ofPartition_iff.mpr hdom)
  have hle : ∀ k ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range k, (ofPartition β).rowLen i ≤
        ∑ i ∈ Finset.range k, (ofPartition α).rowLen i := fun k _ ↦ hdom' k
  refine Finset.sum_lt_sum hle ?_
  by_contra! hall
  have hEq : ∀ k ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range k, (ofPartition β).rowLen i =
        ∑ i ∈ Finset.range k, (ofPartition α).rowLen i :=
    fun k hk ↦ le_antisymm (hle k hk) (hall k hk)
  refine hne (YoungDiagram.ofPartition_injective
    (YoungDiagram.rowLen_injective (funext fun i ↦ ?_)))
  rcases lt_or_ge i n with hi | hi
  · have h1 := hEq i (Finset.mem_range.mpr (by omega))
    have h2 := hEq (i + 1) (Finset.mem_range.mpr (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h1] at h2
    omega
  · have hcolα : (ofPartition α).colLen 0 ≤ i := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact α.card_parts_le.trans hi
    have hcolβ : (ofPartition β).colLen 0 ≤ i := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact β.card_parts_le.trans hi
    rw [YoungDiagram.rowLen_eq_zero_iff.mpr hcolα,
      YoungDiagram.rowLen_eq_zero_iff.mpr hcolβ]

private theorem sub_one_ne_zero_imp {n : ℕ} {α β : n.Partition}
    (h : (kostkaMatrix n - 1) α β ≠ 0) :
    domStat β + 1 ≤ domStat α ∧ α.Dominates β := by
  rw [Matrix.sub_apply] at h
  by_cases hab : α = β
  · subst hab
    rw [kostkaMatrix_self, Matrix.one_apply_eq, sub_self] at h
    exact absurd rfl h
  · rw [Matrix.one_apply_ne hab, sub_zero] at h
    have hdom : α.Dominates β := by
      by_contra hnd
      exact h (kostkaMatrix_eq_zero_of_not_dominates hnd)
    exact ⟨domStat_lt_of_dominates_of_ne hdom hab, hdom⟩

private theorem sub_one_pow_ne_zero_imp {n : ℕ} :
    ∀ {m : ℕ} {α β : n.Partition},
      ((kostkaMatrix n - 1) ^ m) α β ≠ 0 → domStat β + m ≤ domStat α ∧ α.Dominates β
  | 0, α, β, h => by
    rw [pow_zero] at h
    by_cases hab : α = β
    · subst hab
      exact ⟨by omega, dominates_refl α⟩
    · exact absurd (Matrix.one_apply_ne hab) h
  | m + 1, α, β, h => by
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := sub_one_pow_ne_zero_imp (left_ne_zero_of_mul hγ)
    have h2 := sub_one_ne_zero_imp (right_ne_zero_of_mul hγ)
    exact ⟨by omega, h1.2.trans h2.2⟩

private theorem neg_pow_eq_zsmul {R : Type*} [Ring R] (x : R) :
    ∀ m : ℕ, (-x) ^ m = (-1 : ℤ) ^ m • x ^ m
  | 0 => by simp
  | m + 1 => by
    have hm : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
    rw [pow_succ, pow_succ x, neg_pow_eq_zsmul x m, mul_neg, smul_mul_assoc, hm, neg_smul]

private theorem one_add_mul_sum_neg_pow {R : Type*} [Ring R] (x : R) :
    ∀ N : ℕ, (1 + x) * (∑ k ∈ Finset.range N, (-x) ^ k) = 1 - (-x) ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_add_mul_sum_neg_pow x N, add_mul, one_mul,
      pow_succ, mul_neg, ← (Commute.refl x).neg_right.pow_right N]
    abel

private theorem sum_neg_pow_mul_one_add {R : Type*} [Ring R] (x : R) :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, (-x) ^ k) * (1 + x) = 1 - (-x) ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, add_mul, sum_neg_pow_mul_one_add x N, mul_add, mul_one,
      pow_succ, mul_neg]
    abel

end NilpotencyHelpers

/-- **Strict dominance nilpotency of `kostkaMatrix n - 1`.** Every nonzero step in a product of
`kostkaMatrix n - 1` strictly drops `domStat ≤ n * (n + 1)`, so the `(n * (n + 1) + 1)`-st power
vanishes identically. -/
theorem kostkaMatrix_sub_one_pow_eq_zero (n : ℕ) :
    (kostkaMatrix n - 1) ^ (n * (n + 1) + 1) = 0 := by
  ext α β
  rw [Matrix.zero_apply]
  by_contra hne
  have h := (sub_one_pow_ne_zero_imp hne).1
  have hle := domStat_le α
  omega

/-- The strictly dominance-triangular part `kostkaMatrix n - 1` is nilpotent in
`Matrix n.Partition n.Partition ℤ`. -/
theorem isNilpotent_kostkaMatrix_sub_one (n : ℕ) : IsNilpotent (kostkaMatrix n - 1) :=
  ⟨n * (n + 1) + 1, kostkaMatrix_sub_one_pow_eq_zero n⟩

/-- The integer Kostka matrix `kostkaMatrix n` is a two-sided unit over `ℤ`. -/
theorem isUnit_kostkaMatrix (n : ℕ) : IsUnit (kostkaMatrix n) := by
  set U : Matrix n.Partition n.Partition ℤ := kostkaMatrix n - 1
  set N : ℕ := n * (n + 1) + 1
  set S : Matrix n.Partition n.Partition ℤ := ∑ k ∈ Finset.range N, (-U) ^ k
  have hUN : (-U) ^ N = 0 := by
    rw [neg_pow_eq_zsmul, kostkaMatrix_sub_one_pow_eq_zero n, smul_zero]
  have h1U : 1 + U = kostkaMatrix n := add_sub_cancel 1 (kostkaMatrix n)
  have hmulR : kostkaMatrix n * S = 1 := by
    rw [← h1U, one_add_mul_sum_neg_pow U N, hUN, sub_zero]
  have hmulL : S * kostkaMatrix n = 1 := by
    rw [← h1U, sum_neg_pow_mul_one_add U N, hUN, sub_zero]
  exact ⟨⟨kostkaMatrix n, S, hmulR, hmulL⟩, rfl⟩

/-- The determinant of `kostkaMatrix n` is a unit in `ℤ`. -/
theorem isUnit_det_kostkaMatrix (n : ℕ) : IsUnit (kostkaMatrix n).det :=
  (kostkaMatrix n).isUnit_iff_isUnit_det.mp (isUnit_kostkaMatrix n)

/-- The **inverse integer Kostka matrix** `K_n⁻¹` over `ℤ`, defined as the nonsingular matrix
inverse `(kostkaMatrix n)⁻¹`. -/
noncomputable def invKostkaMatrix (n : ℕ) : Matrix n.Partition n.Partition ℤ :=
  (kostkaMatrix n)⁻¹

/-- Defining nonsingular-inverse formula for `Nat.Partition.invKostkaMatrix`. -/
theorem invKostkaMatrix_def (n : ℕ) : invKostkaMatrix n = (kostkaMatrix n)⁻¹ :=
  (rfl)

/-- Right-inverse identity `K_n * K_n⁻¹ = 1` over `ℤ`. -/
@[simp]
theorem kostkaMatrix_mul_invKostkaMatrix (n : ℕ) :
    kostkaMatrix n * invKostkaMatrix n = 1 := by
  rw [invKostkaMatrix_def]
  exact Matrix.mul_nonsing_inv (kostkaMatrix n) (isUnit_det_kostkaMatrix n)

/-- Left-inverse identity `K_n⁻¹ * K_n = 1` over `ℤ`. -/
@[simp]
theorem invKostkaMatrix_mul_kostkaMatrix (n : ℕ) :
    invKostkaMatrix n * kostkaMatrix n = 1 := by
  rw [invKostkaMatrix_def]
  exact Matrix.nonsing_inv_mul (kostkaMatrix n) (isUnit_det_kostkaMatrix n)

/-- Truncated Neumann-series expansion of `invKostkaMatrix n` in powers of `-(kostkaMatrix n - 1)`.
-/
theorem invKostkaMatrix_eq_sum_pow (n : ℕ) :
    invKostkaMatrix n =
      ∑ k ∈ Finset.range (n * (n + 1) + 1), (-(kostkaMatrix n - 1)) ^ k := by
  set U : Matrix n.Partition n.Partition ℤ := kostkaMatrix n - 1
  set N : ℕ := n * (n + 1) + 1
  set S : Matrix n.Partition n.Partition ℤ := ∑ k ∈ Finset.range N, (-U) ^ k
  have hUN : (-U) ^ N = 0 := by
    rw [neg_pow_eq_zsmul, kostkaMatrix_sub_one_pow_eq_zero n, smul_zero]
  have hmulR : kostkaMatrix n * S = 1 := by
    rw [← add_sub_cancel 1 (kostkaMatrix n), one_add_mul_sum_neg_pow U N, hUN, sub_zero]
  calc
    invKostkaMatrix n = invKostkaMatrix n * 1 := (mul_one _).symm
    _ = invKostkaMatrix n * (kostkaMatrix n * S) := by rw [hmulR]
    _ = (invKostkaMatrix n * kostkaMatrix n) * S := (mul_assoc _ _ _).symm
    _ = 1 * S := by rw [invKostkaMatrix_mul_kostkaMatrix]
    _ = S := one_mul S

/-- Diagonal entries of `invKostkaMatrix n` equal `1`. -/
@[simp]
theorem invKostkaMatrix_self {n : ℕ} (α : n.Partition) : invKostkaMatrix n α α = 1 := by
  rw [invKostkaMatrix_eq_sum_pow, Matrix.sum_apply, Finset.sum_range_succ', pow_zero,
    Matrix.one_apply_eq]
  suffices hzero : ∑ k ∈ Finset.range (n * (n + 1)),
      ((-(kostkaMatrix n - 1)) ^ (k + 1)) α α = 0 by
    rw [hzero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [neg_pow_eq_zsmul, Matrix.smul_apply]
  suffices hk0 : ((kostkaMatrix n - 1) ^ (k + 1)) α α = 0 by
    rw [hk0, smul_zero]
  by_contra hne
  have h := (sub_one_pow_ne_zero_imp hne).1
  omega

/-- **Unitriangular vanishing of the inverse Kostka matrix.** If `α` does not dominate `β`, then
`invKostkaMatrix n α β = 0`. -/
theorem invKostkaMatrix_eq_zero_of_not_dominates {n : ℕ} {α β : n.Partition}
    (h : ¬α.Dominates β) : invKostkaMatrix n α β = 0 := by
  rw [invKostkaMatrix_eq_sum_pow, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [neg_pow_eq_zsmul, Matrix.smul_apply]
  suffices hk0 : ((kostkaMatrix n - 1) ^ k) α β = 0 by
    rw [hk0, smul_zero]
  by_contra hne
  exact h (sub_one_pow_ne_zero_imp hne).2

/-! ### Part 2: Inverse Young's rule for Specht characters -/

/-- **Inverse Young's rule for characters.** Every irreducible Specht character `χ^ν` of `S_n`
expands over `ℚ` as `∑ γ, K_n⁻¹(γ, ν) ψ^γ`, where `ψ^γ` is the character of the Young permutation
module `M^γ`. -/
theorem spechtChar_eq_sum_invKostkaMatrix_mul_char_permutationModule {n : ℕ} (ν : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    (spechtChar ν σ : ℚ) =
      ∑ γ : n.Partition,
        (invKostkaMatrix n γ ν : ℚ) * (permutationModule (R := ℚ) γ).ρ.character σ := by
  symm
  calc
    ∑ γ : n.Partition,
        (invKostkaMatrix n γ ν : ℚ) * (permutationModule (R := ℚ) γ).ρ.character σ
        = ∑ γ : n.Partition, (invKostkaMatrix n γ ν : ℚ) *
            ∑ l : n.Partition, (kostkaNumber l γ : ℚ) * (spechtChar l σ : ℚ) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar]
    _ = ∑ l : n.Partition,
          (∑ γ : n.Partition, (kostkaMatrix n l γ : ℚ) * (invKostkaMatrix n γ ν : ℚ)) *
            (spechtChar l σ : ℚ) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, kostkaMatrix_apply, Int.cast_natCast]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    _ = ∑ l : n.Partition,
          (((kostkaMatrix n * invKostkaMatrix n) l ν : ℤ) : ℚ) * (spechtChar l σ : ℚ) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, Int.cast_sum]
          simp only [Int.cast_mul]
    _ = (spechtChar ν σ : ℚ) := by
          rw [kostkaMatrix_mul_invKostkaMatrix, Finset.sum_eq_single ν]
          · rw [Matrix.one_apply_eq, Int.cast_one, one_mul]
          · intro l _ hlν
            rw [Matrix.one_apply_ne hlν, Int.cast_zero, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ ν) hmem

/-- **Dominance-triangular inverse Young's rule for characters.** In the expansion of `χ^ν` into
Young permutation characters `ψ^γ`, all terms with `¬ γ.Dominates ν` vanish, restricting the sum to
`{γ | γ.Dominates ν}`. -/
theorem spechtChar_eq_sum_dominates_invKostkaMatrix_mul_char_permutationModule {n : ℕ}
    (ν : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtChar ν σ : ℚ) =
      ∑ γ ∈ Finset.univ.filter (·.Dominates ν),
        (invKostkaMatrix n γ ν : ℚ) * (permutationModule (R := ℚ) γ).ρ.character σ := by
  rw [spechtChar_eq_sum_invKostkaMatrix_mul_char_permutationModule ν σ]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun γ _ hnot ↦ ?_).symm
  have hnd : ¬γ.Dominates ν := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hd⟩)
  rw [invKostkaMatrix_eq_zero_of_not_dominates hnd, Int.cast_zero, zero_mul]

end Nat.Partition

/-! ### Part 3: Content-permutation invariance, squeeze monotonicity, and dominance monotonicity -/

namespace YoungDiagram

open TauCeti

/-- **Adjacent transposition invariance of diagram Kostka numbers.** The Bender-Knuth involution at
`v` bijects tableaux of shape `μ` and content `w ∘ Equiv.swap v (v + 1)` with those of content `w`.
-/
theorem diagramKostkaNumber_comp_swap_succ (μ : YoungDiagram) (w : ℕ → ℕ) (v : ℕ) :
    diagramKostkaNumber μ (w ∘ Equiv.swap v (v + 1)) = diagramKostkaNumber μ w := by
  rw [diagramKostkaNumber_def, diagramKostkaNumber_def]
  refine Nat.card_congr
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T.benderKnuth v, funext fun x ↦ by
        rw [SemistandardYoungTableau.content_benderKnuth, congrFun hT, Function.comp_apply,
          Equiv.swap_apply_self]⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T.benderKnuth v, funext fun x ↦ by
        rw [SemistandardYoungTableau.content_benderKnuth, congrFun hT, Function.comp_apply]⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (SemistandardYoungTableau.benderKnuth_benderKnuth T v)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (SemistandardYoungTableau.benderKnuth_benderKnuth T v) }

private theorem diagramKostkaNumber_comp_swap_add (μ : YoungDiagram) (i : ℕ) :
    ∀ (d : ℕ) (w : ℕ → ℕ),
      diagramKostkaNumber μ (w ∘ Equiv.swap i (i + d + 1)) = diagramKostkaNumber μ w
  | 0, w => diagramKostkaNumber_comp_swap_succ μ w i
  | d + 1, w => by
    have hswap : ⇑(Equiv.swap i (i + (d + 1) + 1)) =
        (⇑(Equiv.swap (i + d + 1) (i + d + 2)) ∘ ⇑(Equiv.swap i (i + d + 1))) ∘
          ⇑(Equiv.swap (i + d + 1) (i + d + 2)) := by
      funext x
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> omega
    have hcomp : w ∘ ⇑(Equiv.swap i (i + (d + 1) + 1)) =
        ((w ∘ ⇑(Equiv.swap (i + d + 1) (i + d + 2))) ∘ ⇑(Equiv.swap i (i + d + 1))) ∘
          ⇑(Equiv.swap (i + d + 1) (i + d + 2)) := by
      rw [hswap]; rfl
    rw [hcomp, diagramKostkaNumber_comp_swap_succ, diagramKostkaNumber_comp_swap_add μ i d,
      diagramKostkaNumber_comp_swap_succ]

/-- **Transposition invariance of diagram Kostka numbers.** Swapping any two coordinates `i` and `j`
of a weight function `w : ℕ → ℕ` leaves `diagramKostkaNumber μ w` unchanged. -/
theorem diagramKostkaNumber_comp_swap (μ : YoungDiagram) (w : ℕ → ℕ) (i j : ℕ) :
    diagramKostkaNumber μ (w ∘ Equiv.swap i j) = diagramKostkaNumber μ w := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    exact diagramKostkaNumber_comp_swap_add μ i d w
  · simp
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
    rw [Equiv.swap_comm]
    exact diagramKostkaNumber_comp_swap_add μ j d w

/-- **Finite-prefix permutation invariance of diagram Kostka numbers.** Extending any finite weight
tuple `τ : Fin r → ℕ` by `0` outside `Fin r`, precomposing `τ` by any permutation
`σ : Equiv.Perm (Fin r)` leaves `diagramKostkaNumber μ` invariant. -/
theorem diagramKostkaNumber_comp_perm_fin {r : ℕ} (μ : YoungDiagram) (τ : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) :
    diagramKostkaNumber μ (fun k ↦ if h : k < r then (τ ∘ σ) ⟨k, h⟩ else 0) =
      diagramKostkaNumber μ (fun k ↦ if h : k < r then τ ⟨k, h⟩ else 0) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing τ with
  | one => rfl
  | swap_mul f x y _ ih =>
    have hassoc : (fun k ↦ if h : k < r then (τ ∘ ⇑(Equiv.swap x y * f)) ⟨k, h⟩ else 0) =
        fun k ↦ if h : k < r then ((τ ∘ ⇑(Equiv.swap x y)) ∘ ⇑f) ⟨k, h⟩ else 0 := rfl
    have hswap : (fun k ↦ if h : k < r then (τ ∘ ⇑(Equiv.swap x y)) ⟨k, h⟩ else 0) =
        (fun k ↦ if h : k < r then τ ⟨k, h⟩ else 0) ∘ ⇑(Equiv.swap (x : ℕ) (y : ℕ)) := by
      funext k
      simp only [Function.comp_apply]
      rcases eq_or_ne k (x : ℕ) with rfl | hkx
      · simp [x.isLt, y.isLt]
      rcases eq_or_ne k (y : ℕ) with rfl | hky
      · simp [x.isLt, y.isLt]
      · rw [Equiv.swap_apply_of_ne_of_ne hkx hky]
        split_ifs with hk
        · have hx' : (⟨k, hk⟩ : Fin r) ≠ x := fun h ↦ hkx (congrArg Fin.val h)
          have hy' : (⟨k, hk⟩ : Fin r) ≠ y := fun h ↦ hky (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hx' hy']
        · rfl
    rw [hassoc, ih (τ ∘ ⇑(Equiv.swap x y)), hswap, diagramKostkaNumber_comp_swap]

section SqueezeHelpers

private theorem rowCountLt_zero_eq_zero {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (r : ℕ) : T.rowCountLt r 0 = 0 := by
  have hlt := T.lt_rowCountLt_iff (i := r) (j := 0) (x := 0)
  by_contra hne
  have hpos : 0 < T.rowCountLt r 0 := Nat.pos_of_ne_zero hne
  have hlen : 0 < μ.rowLen r := hpos.trans_le (T.rowCountLt_le_rowLen r 0)
  exact Nat.not_lt_zero _ ((hlt hlen).mp hpos)

private theorem rowCountLt_succ_one_eq_zero {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (r : ℕ) : T.rowCountLt (r + 1) 1 = 0 :=
  Nat.le_zero.mp ((T.rowCountLt_succ_le r 0).trans_eq (rowCountLt_zero_eq_zero T r))

private theorem rowCountLt_add_two_two_eq_zero {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (r : ℕ) : T.rowCountLt (r + 2) 2 = 0 :=
  Nat.le_zero.mp ((T.rowCountLt_succ_le (r + 1) 1).trans_eq (rowCountLt_succ_one_eq_zero T r))

private theorem content_zero_eq_rowCountLt {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.content 0 = T.rowCountLt 0 1 := by
  rw [SemistandardYoungTableau.content_eq_sum T 0]
  cases hM : μ.colLen 0 with
  | zero =>
    simpa using (T.rowCountLt_eq_zero_of_colLen_le hM.le 1).symm
  | succ m =>
    rw [Finset.sum_range_succ', rowCountLt_zero_eq_zero, Nat.sub_zero]
    suffices hz : ∑ k ∈ Finset.range m, (T.rowCountLt (k + 1) 1 - T.rowCountLt (k + 1) 0) = 0 by
      rw [hz, zero_add]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [rowCountLt_succ_one_eq_zero, Nat.zero_sub]

private theorem content_one_eq_rowCountLt {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.content 1 = (T.rowCountLt 0 2 - T.rowCountLt 0 1) + T.rowCountLt 1 2 := by
  rw [SemistandardYoungTableau.content_succ_eq_sum T 0]
  rcases hM : μ.colLen 0 with _ | _ | m
  · have h02 := T.rowCountLt_eq_zero_of_colLen_le hM.le 2
    have h01 := T.rowCountLt_eq_zero_of_colLen_le hM.le 1
    have h12 := T.rowCountLt_eq_zero_of_colLen_le (hM.le.trans (Nat.zero_le 1)) 2
    simp [h02, h01, h12]
  · have h12 := T.rowCountLt_eq_zero_of_colLen_le hM.le 2
    simp [h12]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', rowCountLt_succ_one_eq_zero, Nat.sub_zero]
    suffices hz : ∑ k ∈ Finset.range m, (T.rowCountLt (k + 2) 2 - T.rowCountLt (k + 2) 1) = 0 by
      rw [hz, zero_add, add_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [rowCountLt_add_two_two_eq_zero, Nat.zero_sub]

private theorem diagramKostkaNumber_squeeze_zero_one_le (μ : YoungDiagram) (w : ℕ → ℕ)
    {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
    diagramKostkaNumber μ (Function.update (Function.update w 0 (a + 1)) 1 (b - 1)) ≤
      diagramKostkaNumber μ (Function.update (Function.update w 0 a) 1 b) := by
  classical
  set w₁ := Function.update (Function.update w 0 (a + 1)) 1 (b - 1)
  set w₂ := Function.update (Function.update w 0 a) 1 b
  have hw₁0 : w₁ 0 = a + 1 := by simp [w₁]
  have hw₁1 : w₁ 1 = b - 1 := by simp [w₁]
  have hw₂0 : w₂ 0 = a := by simp [w₂]
  have hw₂1 : w₂ 1 = b := by simp [w₂]
  have hw_gt : ∀ x : ℕ, x ≠ 0 → x ≠ 1 → w₁ x = w₂ x := fun x hx0 hx1 ↦ by simp [w₁, w₂, hx0, hx1]
  set cut_a : ℕ → ℕ := fun r ↦ if r = 0 then a else 0
  set cut_orig : ℕ → ℕ := fun r ↦ if r = 0 then a + 1 else 0
  have hcut_a : ∀ T : {T : SemistandardYoungTableau μ // ⇑T.content = w₁},
      T.val.IsCut 0 cut_a := by
    rintro ⟨T, hT⟩
    have h0 : T.rowCountLt 0 1 = a + 1 := by
      rw [← content_zero_eq_rowCountLt, congrFun hT 0, hw₁0]
    have h1 : (T.rowCountLt 0 2 - T.rowCountLt 0 1) + T.rowCountLt 1 2 = b - 1 := by
      rw [← content_one_eq_rowCountLt, congrFun hT 1, hw₁1]
    have h02 : a + 1 ≤ T.rowCountLt 0 2 := h0 ▸ T.rowCountLt_mono 0 (by decide)
    refine
      { le_cut := fun r ↦ by rw [rowCountLt_zero_eq_zero]; exact Nat.zero_le _
        cut_le := fun r ↦ by
          rcases r with _ | r
          · dsimp [cut_a]; omega
          · dsimp [cut_a]; exact Nat.zero_le _
        succ_le_cut := fun r ↦ by
          rcases r with _ | r
          · dsimp [cut_a]; omega
          · dsimp [cut_a]; rw [rowCountLt_add_two_two_eq_zero]
        cut_succ_le := fun r ↦ by dsimp [cut_a]; exact Nat.zero_le _ }
  have hcontent_recut : ∀ T : {T : SemistandardYoungTableau μ // ⇑T.content = w₁},
      ⇑(T.val.recut 0 cut_a (hcut_a T)).content = w₂ := by
    intro T
    have hT0 : T.val.content 0 = a + 1 := (congrFun T.property 0).trans hw₁0
    have hT1 : T.val.content 1 = b - 1 := (congrFun T.property 1).trans hw₁1
    have hc0 : (T.val.recut 0 cut_a (hcut_a T)).content 0 = a := by
      rw [content_zero_eq_rowCountLt, T.val.rowCountLt_recut_succ (hcut_a T) 0]
      rfl
    have hc_add : (T.val.recut 0 cut_a (hcut_a T)).content 0 +
        (T.val.recut 0 cut_a (hcut_a T)).content 1 = T.val.content 0 + T.val.content 1 :=
      T.val.content_recut_add (hcut_a T)
    rw [hc0, hT0, hT1] at hc_add
    funext x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact hc0.trans hw₂0.symm
    rcases eq_or_ne x 1 with rfl | hx1
    · rw [hw₂1]; omega
    · rw [T.val.content_recut_of_ne (hcut_a T) hx0 hx1, congrFun T.property x, hw_gt x hx0 hx1]
  let φ : {T : SemistandardYoungTableau μ // ⇑T.content = w₁} →
      {T : SemistandardYoungTableau μ // ⇑T.content = w₂} :=
    fun T ↦ ⟨T.val.recut 0 cut_a (hcut_a T), hcontent_recut T⟩
  have hφ_inj : Function.Injective φ := by
    intro T₁ T₂ hEq
    have hval : T₁.val.recut 0 cut_a (hcut_a T₁) = T₂.val.recut 0 cut_a (hcut_a T₂) :=
      congrArg Subtype.val hEq
    have hrow_eq : ∀ T : {T : SemistandardYoungTableau μ // ⇑T.content = w₁},
        (fun r ↦ T.val.rowCountLt r 1) = cut_orig := fun T ↦ funext fun r ↦ by
      rcases r with _ | r
      · dsimp [cut_orig]; rw [← content_zero_eq_rowCountLt, congrFun T.property 0, hw₁0]
      · dsimp [cut_orig]; exact rowCountLt_succ_one_eq_zero T.val r
    have hcut_orig₁ : T₁.val.IsCut 0 cut_orig := hrow_eq T₁ ▸ T₁.val.isCut_rowCountLt 0
    have hcut_orig₂ : T₂.val.IsCut 0 cut_orig := hrow_eq T₂ ▸ T₂.val.isCut_rowCountLt 0
    have hrec₁ : (T₁.val.recut 0 cut_a (hcut_a T₁)).recut 0 cut_orig
        ((hcut_a T₁).recut hcut_orig₁) = T₁.val := by
      rw [SemistandardYoungTableau.recut_recut]
      simpa [hrow_eq T₁] using T₁.val.recut_rowCountLt 0
    have hrec₂ : (T₂.val.recut 0 cut_a (hcut_a T₂)).recut 0 cut_orig
        ((hcut_a T₂).recut hcut_orig₂) = T₂.val := by
      rw [SemistandardYoungTableau.recut_recut]
      simpa [hrow_eq T₂] using T₂.val.recut_rowCountLt 0
    refine Subtype.ext ?_
    rw [← hrec₁, ← hrec₂]
    ext r c
    simp [hval]
  let _ : Fintype {T : SemistandardYoungTableau μ // ⇑T.content = w₁} := Fintype.ofFinite _
  let _ : Fintype {T : SemistandardYoungTableau μ // ⇑T.content = w₂} := Fintype.ofFinite _
  rw [diagramKostkaNumber_def, diagramKostkaNumber_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective φ hφ_inj

end SqueezeHelpers

/-- **Two-coordinate squeeze monotonicity of diagram Kostka numbers.** For distinct letters `i ≠ j`
and multiplicities `1 ≤ b ≤ a`, squeezing `(a + 1, b - 1)` inward to `(a, b)` weakly increases the
Kostka number `diagramKostkaNumber μ`. -/
theorem diagramKostkaNumber_squeeze_le (μ : YoungDiagram) (w : ℕ → ℕ) {i j : ℕ} (hij : i ≠ j)
    {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
    diagramKostkaNumber μ (Function.update (Function.update w i (a + 1)) j (b - 1)) ≤
      diagramKostkaNumber μ (Function.update (Function.update w i a) j b) := by
  set s₁ : Equiv.Perm ℕ := Equiv.swap 0 i
  set k : ℕ := s₁ j
  have hk0 : k ≠ 0 := fun hk ↦ by
    have h1 : s₁ (s₁ j) = s₁ 0 := congrArg s₁ hk
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1; exact hij h1.symm
  set s₂ : Equiv.Perm ℕ := Equiv.swap 1 k
  set e : Equiv.Perm ℕ := s₂.trans s₁
  have he0 : e 0 = i := by
    change s₁ (Equiv.swap 1 k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk0.symm, Equiv.swap_apply_left]
  have he1 : e 1 = j := by
    change s₁ (Equiv.swap 1 k 1) = j; rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
  have hupd : ∀ u v : ℕ, (Function.update (Function.update w i u) j v) ∘ ⇑e =
      Function.update (Function.update (w ∘ ⇑e) 0 u) 1 v := fun u v ↦ funext fun x ↦ by
    simp only [Function.comp_apply]
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [he0, Function.update_of_ne hij, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
    rcases eq_or_ne x 1 with rfl | hx1
    · rw [he1, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hx1 (e.injective (h.trans he1.symm))),
        Function.update_of_ne (fun h ↦ hx0 (e.injective (h.trans he0.symm))),
        Function.update_of_ne hx1, Function.update_of_ne hx0, Function.comp_apply]
  have hperm : ∀ w' : ℕ → ℕ, diagramKostkaNumber μ (w' ∘ ⇑e) = diagramKostkaNumber μ w' :=
    fun w' ↦ (diagramKostkaNumber_comp_swap μ (w' ∘ ⇑s₁) 1 k).trans
      (diagramKostkaNumber_comp_swap μ w' 0 i)
  rw [← hperm (Function.update (Function.update w i (a + 1)) j (b - 1)),
    ← hperm (Function.update (Function.update w i a) j b), hupd (a + 1) (b - 1), hupd a b]
  exact diagramKostkaNumber_squeeze_zero_one_le μ (w ∘ ⇑e) hb hab

end YoungDiagram

namespace Nat.Partition

open TauCeti
open YoungDiagram (ofPartition)

section BrylawskiHelpers

private theorem antitone_update_sub_add {g : ℕ → ℕ} (hg : Antitone g) {m j₀ : ℕ} (hmj : m < j₀)
    (hgap : g j₀ + 2 ≤ g m) (hprev : m + 1 < j₀ → g j₀ + 1 ≤ g (j₀ - 1))
    (hnext : m + 1 < j₀ → g (m + 1) + 1 ≤ g m) :
    Antitone (Function.update (Function.update g m (g m - 1)) j₀ (g j₀ + 1)) := by
  set g' := Function.update (Function.update g m (g m - 1)) j₀ (g j₀ + 1)
  have hg'_m : g' m = g m - 1 := by simp [g', hmj.ne]
  have hg'_j₀ : g' j₀ = g j₀ + 1 := by simp [g']
  have hg'_ot : ∀ r, r ≠ m → r ≠ j₀ → g' r = g r := fun r hrm hrj ↦ by simp [g', hrm, hrj]
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hkj1 : k + 1 = j₀
  · by_cases hkm : k = m
    · rw [hkj1, hkm, hg'_j₀, hg'_m]; omega
    · have hlt : m + 1 < j₀ := by omega
      have hpr := hprev hlt
      have hkeq : j₀ - 1 = k := by omega
      rw [hkeq] at hpr
      rw [hkj1, hg'_j₀, hg'_ot k hkm (by omega)]
      exact hpr
  · by_cases hkj0 : k = j₀
    · have hle : g (j₀ + 1) ≤ g j₀ := hg (by omega : j₀ ≤ j₀ + 1)
      rw [hkj0, hg'_j₀, hg'_ot (j₀ + 1) (by omega) (by omega)]; omega
    · by_cases hkm1 : k + 1 = m
      · have hle : g m ≤ g k := hg (by omega : k ≤ m)
        rw [hkm1, hg'_m, hg'_ot k (by omega) hkj0]; omega
      · by_cases hkm0 : k = m
        · have hnx := hnext (by omega : m + 1 < j₀)
          rw [hkm0, hg'_m, hg'_ot (m + 1) (by omega) (by omega)]; omega
        · rw [hg'_ot (k + 1) hkm1 hkj1, hg'_ot k hkm0 hkj0]
          exact hg (by omega : k ≤ k + 1)

private theorem sum_range_update_sub_add (g : ℕ → ℕ) {m j₀ : ℕ} (hmj : m < j₀) (hgm : 1 ≤ g m)
    (k : ℕ) :
    ∑ r ∈ Finset.range k, Function.update (Function.update g m (g m - 1)) j₀ (g j₀ + 1) r =
      if m < k ∧ k ≤ j₀ then (∑ r ∈ Finset.range k, g r) - 1
      else ∑ r ∈ Finset.range k, g r := by
  set g' := Function.update (Function.update g m (g m - 1)) j₀ (g j₀ + 1)
  have hg'_m : g' m = g m - 1 := by simp [g', hmj.ne]
  have hg'_j₀ : g' j₀ = g j₀ + 1 := by simp [g']
  have hg'_ot : ∀ r, r ≠ m → r ≠ j₀ → g' r = g r := fun r hrm hrj ↦ by simp [g', hrm, hrj]
  rcases le_or_gt k m with hkm | hmk
  · rw [ite_eq_right (by omega)]
    exact Finset.sum_congr rfl fun r hr ↦
      hg'_ot r (by have := Finset.mem_range.mp hr; omega)
        (by have := Finset.mem_range.mp hr; omega)
  · rcases le_or_gt k j₀ with hkj | hjk
    · rw [ite_eq_left ⟨hmk, hkj⟩]
      have hs1 := Finset.sum_erase_add (Finset.range k) g' (Finset.mem_range.mpr hmk)
      have hs2 := Finset.sum_erase_add (Finset.range k) g (Finset.mem_range.mpr hmk)
      have her : ∑ r ∈ (Finset.range k).erase m, g' r = ∑ r ∈ (Finset.range k).erase m, g r :=
        Finset.sum_congr rfl fun r hr ↦ hg'_ot r (Finset.ne_of_mem_erase hr)
          (by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hr); omega)
      rw [her, hg'_m] at hs1
      omega
    · rw [ite_eq_right (by omega)]
      have hs1 := Finset.sum_erase_add (Finset.range k) g' (Finset.mem_range.mpr hmk)
      have hs2 := Finset.sum_erase_add (Finset.range k) g (Finset.mem_range.mpr hmk)
      have hs3 := Finset.sum_erase_add ((Finset.range k).erase m) g'
        (Finset.mem_erase.mpr ⟨hmj.ne.symm, Finset.mem_range.mpr hjk⟩)
      have hs4 := Finset.sum_erase_add ((Finset.range k).erase m) g
        (Finset.mem_erase.mpr ⟨hmj.ne.symm, Finset.mem_range.mpr hjk⟩)
      have her : ∑ r ∈ ((Finset.range k).erase m).erase j₀, g' r =
          ∑ r ∈ ((Finset.range k).erase m).erase j₀, g r :=
        Finset.sum_congr rfl fun r hr ↦ hg'_ot r
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)
      rw [her, hg'_j₀] at hs3
      rw [hg'_m] at hs1
      omega

private theorem exists_brylawski_step {n : ℕ} {γ ν : n.Partition}
    (hdom : γ.Dominates ν) (hne : γ ≠ ν) :
    ∃ ξ : n.Partition,
      domStat ξ < domStat γ ∧ ξ.Dominates ν ∧
        ∀ α : n.Partition, kostkaNumber α γ ≤ kostkaNumber α ξ := by
  classical
  set g : ℕ → ℕ := (ofPartition γ).rowLen
  set v : ℕ → ℕ := (ofPartition ν).rowLen
  have hg_zero : ∀ r ≥ n, g r = 0 := fun r hr ↦ YoungDiagram.rowLen_eq_zero_iff.mpr
    (by rw [YoungDiagram.colLen_zero_ofPartition]; exact γ.card_parts_le.trans hr)
  have hv_zero : ∀ r ≥ n, v r = 0 := fun r hr ↦ YoungDiagram.rowLen_eq_zero_iff.mpr
    (by rw [YoungDiagram.colLen_zero_ofPartition]; exact ν.card_parts_le.trans hr)
  have hg_sum : ∑ r ∈ Finset.range n, g r = n := by
    rw [← YoungDiagram.card_eq_sum_range_rowLen (ofPartition γ)
      (by rw [YoungDiagram.colLen_zero_ofPartition]; exact γ.card_parts_le),
      YoungDiagram.card_ofPartition]
  have hv_sum : ∑ r ∈ Finset.range n, v r = n := by
    rw [← YoungDiagram.card_eq_sum_range_rowLen (ofPartition ν)
      (by rw [YoungDiagram.colLen_zero_ofPartition]; exact ν.card_parts_le),
      YoungDiagram.card_ofPartition]
  have hdom' : ∀ k : ℕ, ∑ i ∈ Finset.range k, v i ≤ ∑ i ∈ Finset.range k, g i :=
    YoungDiagram.dominates_iff.mp (YoungDiagram.dominates_ofPartition_iff.mpr hdom)
  have hex_diff : ∃ r, g r ≠ v r := by
    by_contra! hall
    exact hne (YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext hall)))
  set i₀ : ℕ := Nat.find hex_diff
  have hi₀_ne : g i₀ ≠ v i₀ := Nat.find_spec hex_diff
  have hi₀_min : ∀ r < i₀, g r = v r := fun r hr ↦ not_not.mp (Nat.find_min hex_diff hr)
  have hi₀_lt_n : i₀ < n := by
    by_contra hge
    exact hi₀_ne ((hg_zero i₀ (Nat.not_lt.mp hge)).trans (hv_zero i₀ (Nat.not_lt.mp hge)).symm)
  have hi₀_gt : v i₀ < g i₀ := by
    have h1 := hdom' (i₀ + 1)
    have hsum_eq : ∑ r ∈ Finset.range i₀, v r = ∑ r ∈ Finset.range i₀, g r :=
      Finset.sum_congr rfl fun r hr ↦ (hi₀_min r (Finset.mem_range.mp hr)).symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq] at h1
    omega
  have hex_j : ∃ j, i₀ < j ∧ j < n ∧ g j < v j := by
    by_contra! hall
    have hlt : ∑ r ∈ Finset.range n, v r < ∑ r ∈ Finset.range n, g r := by
      refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨i₀, Finset.mem_range.mpr hi₀_lt_n, hi₀_gt⟩
      rcases lt_trichotomy r i₀ with hri | rfl | hri
      · exact (hi₀_min r hri).symm.le
      · exact hi₀_gt.le
      · exact hall r hri (Finset.mem_range.mp hr)
    omega
  set j₀ : ℕ := Nat.find hex_j
  have hj₀_spec : i₀ < j₀ ∧ j₀ < n ∧ g j₀ < v j₀ := Nat.find_spec hex_j
  obtain ⟨hi₀_j₀, hj₀_lt_n, hj₀_lt⟩ := hj₀_spec
  have hj₀_min : ∀ r, i₀ ≤ r → r < j₀ → v r ≤ g r := fun r hir hrj ↦ by
    rcases eq_or_lt_of_le hir with rfl | hlt
    · exact hi₀_gt.le
    · have hnot := Nat.find_min hex_j hrj
      push Not at hnot
      exact hnot hlt (hrj.trans hj₀_lt_n)
  set m : ℕ := Nat.findGreatest (fun r ↦ v r < g r) (j₀ - 1)
  have hm_lt_j₀ : m < j₀ := by have := Nat.findGreatest_le (P := fun r ↦ v r < g r) (j₀ - 1); omega
  have hm_gt : v m < g m :=
    Nat.findGreatest_spec (P := fun r ↦ v r < g r) (by omega : i₀ ≤ j₀ - 1) hi₀_gt
  have hi₀_le_m : i₀ ≤ m := by
    by_contra hlt; have := hi₀_min m (Nat.lt_of_not_le hlt); omega
  have hm_eq_between : ∀ r, m < r → r < j₀ → g r = v r := fun r hmr hrj ↦ by
    have hle := hj₀_min r (hi₀_le_m.trans hmr.le) hrj
    have hnot := Nat.findGreatest_is_greatest (P := fun r ↦ v r < g r) hmr (by omega)
    omega
  have hv_anti : Antitone v := fun _ _ h ↦ (ofPartition ν).rowLen_anti _ _ h
  have hg_anti : Antitone g := fun _ _ h ↦ (ofPartition γ).rowLen_anti _ _ h
  have hgap : g j₀ + 2 ≤ g m := by have := hv_anti hm_lt_j₀.le; omega
  set g' : ℕ → ℕ := Function.update (Function.update g m (g m - 1)) j₀ (g j₀ + 1)
  have hg'_anti : Antitone g' := antitone_update_sub_add hg_anti hm_lt_j₀ hgap
    (fun hlt ↦ by
      have h1 := hm_eq_between (j₀ - 1) (by omega) (by omega)
      have h2 : v j₀ ≤ v (j₀ - 1) := hv_anti (by omega)
      omega)
    (fun hlt ↦ by
      have h1 := hm_eq_between (m + 1) (Nat.lt_succ_self m) hlt
      have h2 : v (m + 1) ≤ v m := hv_anti (by omega)
      omega)
  have hg'_anti_fin : Antitone (fun r : Fin n ↦ g' r) := hg'_anti.comp_monotone fun _ _ h ↦ h
  let D' : YoungDiagram := YoungDiagram.ofRowLensFin (fun r : Fin n ↦ g' r) hg'_anti_fin
  have hD'_row : D'.rowLen = g' := by
    funext r
    by_cases hr : r < n
    · exact YoungDiagram.rowLen_ofRowLensFin (fun i : Fin n ↦ g' i) hg'_anti_fin ⟨r, hr⟩
    · refine (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le
        (fun i : Fin n ↦ g' i) hg'_anti_fin (Nat.not_lt.mp hr)).trans ?_
      simp only [g', Function.update_of_ne (by omega : r ≠ j₀),
        Function.update_of_ne (by omega : r ≠ m), hg_zero r (Nat.not_lt.mp hr)]
  have hg'_sum : ∀ k, ∑ r ∈ Finset.range k, g' r =
      if m < k ∧ k ≤ j₀ then (∑ r ∈ Finset.range k, g r) - 1 else ∑ r ∈ Finset.range k, g r :=
    sum_range_update_sub_add g hm_lt_j₀ (by omega)
  have hD'_card : D'.card = n := by
    refine (YoungDiagram.card_ofRowLensFin (fun i : Fin n ↦ g' i) hg'_anti_fin).trans ?_
    rw [Fin.sum_univ_eq_sum_range g' n, hg'_sum n, ite_eq_right (by omega), hg_sum]
  let ξ : n.Partition := D'.toPartition hD'_card
  have hξ_row : (ofPartition ξ).rowLen = g' := by
    rw [YoungDiagram.ofPartition_toPartition, hD'_row]
  have hγ_dom_ξ : γ.Dominates ξ := by
    rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
    intro k; rw [hξ_row, hg'_sum k]
    change (if m < k ∧ k ≤ j₀ then (∑ r ∈ Finset.range k, g r) - 1
      else ∑ r ∈ Finset.range k, g r) ≤ ∑ r ∈ Finset.range k, g r
    split_ifs <;> omega
  have hγ_ne_ξ : γ ≠ ξ := by
    intro hEq
    have hm_eq := congrFun (congrArg (fun p : n.Partition ↦ (ofPartition p).rowLen) hEq) m
    rw [hξ_row] at hm_eq
    change g m = g' m at hm_eq
    have hg'm : g' m = g m - 1 := by simp [g', hm_lt_j₀.ne]
    omega
  have hξ_dom_ν : ξ.Dominates ν := by
    rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
    intro k; rw [hξ_row, hg'_sum k]
    change ∑ r ∈ Finset.range k, v r ≤
      if m < k ∧ k ≤ j₀ then (∑ r ∈ Finset.range k, g r) - 1 else ∑ r ∈ Finset.range k, g r
    split_ifs with hk
    · have hlt : ∑ r ∈ Finset.range k, v r < ∑ r ∈ Finset.range k, g r := by
        refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨m, Finset.mem_range.mpr hk.1, hm_gt⟩
        rcases lt_or_ge r i₀ with hri | hri
        · exact (hi₀_min r hri).symm.le
        · exact hj₀_min r hri ((Finset.mem_range.mp hr).trans_le hk.2)
      omega
    · exact hdom' k
  refine ⟨ξ, domStat_lt_of_dominates_of_ne hγ_dom_ξ hγ_ne_ξ, hξ_dom_ν, fun α ↦ ?_⟩
  rw [kostkaNumber_def, kostkaNumber_def, hξ_row]
  have hg_wide : (ofPartition γ).rowLen =
      Function.update (Function.update g' m ((g m - 1) + 1)) j₀ ((g j₀ + 1) - 1) :=
    funext fun r ↦ by
      rcases eq_or_ne r j₀ with rfl | hrj
      · rw [Function.update_self]; change g j₀ = (g j₀ + 1) - 1; omega
      rcases eq_or_ne r m with rfl | hrm
      · rw [Function.update_of_ne hrj, Function.update_self]; change g m = (g m - 1) + 1; omega
      · rw [Function.update_of_ne hrj, Function.update_of_ne hrm]
        simp only [g', Function.update_of_ne hrj, Function.update_of_ne hrm]; rfl
  have hg'_sq : g' = Function.update (Function.update g' m (g m - 1)) j₀ (g j₀ + 1) :=
    funext fun r ↦ by
      rcases eq_or_ne r j₀ with rfl | hrj
      · simp [g']
      rcases eq_or_ne r m with rfl | hrm <;> simp [g', *]
  conv_lhs => rw [hg_wide]
  conv_rhs => rw [hg'_sq]
  exact (ofPartition α).diagramKostkaNumber_squeeze_le g' hm_lt_j₀.ne (Nat.succ_pos _) (by omega)

private theorem kostkaNumber_le_of_dominates_aux {n : ℕ} (α : n.Partition) :
    ∀ (d : ℕ) {γ ν : n.Partition},
      domStat γ - domStat ν ≤ d → γ.Dominates ν → kostkaNumber α γ ≤ kostkaNumber α ν
  | 0, γ, ν, hd, hdom => by
    rcases eq_or_ne γ ν with rfl | hne
    · exact le_rfl
    · have := domStat_lt_of_dominates_of_ne hdom hne; omega
  | d + 1, γ, ν, hd, hdom => by
    rcases eq_or_ne γ ν with rfl | hne
    · exact le_rfl
    · obtain ⟨ξ, hstat, hξν, hle⟩ := exists_brylawski_step hdom hne
      have hν_le_ξ : domStat ν ≤ domStat ξ := by
        rcases eq_or_ne ξ ν with rfl | hne'
        · exact le_rfl
        · exact (domStat_lt_of_dominates_of_ne hξν hne').le
      exact (hle α).trans (kostkaNumber_le_of_dominates_aux α d (by omega) hξν)

end BrylawskiHelpers

/-- **Dominance monotonicity of Kostka numbers.** For a fixed shape `α ⊢ n` and contents `γ, ν ⊢ n`,
if `γ` dominates `ν`, then `kostkaNumber α γ ≤ kostkaNumber α ν`. -/
theorem kostkaNumber_le_of_dominates {n : ℕ} (α : n.Partition) {γ ν : n.Partition}
    (hdom : γ.Dominates ν) : kostkaNumber α γ ≤ kostkaNumber α ν :=
  kostkaNumber_le_of_dominates_aux α (domStat γ - domStat ν) le_rfl hdom

/-- Dominance monotonicity for entries of the integer Kostka matrix `kostkaMatrix n`. -/
theorem kostkaMatrix_le_of_dominates {n : ℕ} (α : n.Partition) {γ ν : n.Partition}
    (hdom : γ.Dominates ν) : kostkaMatrix n α γ ≤ kostkaMatrix n α ν := by
  rw [kostkaMatrix_apply, kostkaMatrix_apply]
  exact Int.ofNat_le.mpr (kostkaNumber_le_of_dominates α hdom)

/-! ### Part 4: Concrete `n = 3` witnesses -/

section ThreeWitnesses

private theorem mem_ofPartition_twoRow_three_one (i j : ℕ) :
    (i, j) ∈ ofPartition (Nat.Partition.twoRow 3 1 (by decide)) ↔
      (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j = 0) := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases i with _ | _ | i
  · rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega
  · rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega
  · rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two]; simp

private theorem cells_ofPartition_twoRow_three_one :
    (ofPartition (Nat.Partition.twoRow 3 1 (by decide))).cells = {(0, 0), (0, 1), (1, 0)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_ofPartition_twoRow_three_one]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private theorem rowLen_ofPartition_ones_three (k : ℕ) :
    (ofPartition (Nat.Partition.ones 3)).rowLen k = if k < 3 then 1 else 0 := by
  have hsort : (Nat.Partition.ones 3).parts.sort (· ≥ ·) = [1, 1, 1] := by
    change (Nat.Partition.ones 3).parts.sort (· ≥ ·) = List.replicate 3 1
    rw [List.eq_replicate_iff, Multiset.length_sort, Nat.Partition.ones_parts,
      Multiset.card_replicate]
    refine ⟨rfl, fun x hx ↦ ?_⟩
    rw [Multiset.mem_sort] at hx
    exact Multiset.eq_of_mem_replicate hx
  rw [YoungDiagram.rowLen_ofPartition, hsort]
  rcases k with _ | _ | _ | k <;> simp

private def mkTwoRowThreeSSYT (a b : ℕ) (hb : 0 < b) :
    SemistandardYoungTableau (ofPartition (Nat.Partition.twoRow 3 1 (by decide))) where
  entry i j := if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 0 then b else 0
  row_weak' {i j₁ j₂} hj hcell := by
    rcases (mem_ofPartition_twoRow_three_one i j₂).mp hcell with ⟨rfl, hj₂⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ : j₁ = 0 ∧ j₂ = 1 := by omega
      simp
    · exact absurd hj (Nat.not_lt_zero _)
  col_strict' {i₁ i₂ j} hi hcell := by
    rcases (mem_ofPartition_twoRow_three_one i₂ j).mp hcell with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact absurd hi (Nat.not_lt_zero _)
    · obtain rfl : i₁ = 0 := by omega
      simpa using hb
  zeros' {i j} hnot := by
    split_ifs with h1 h2
    · exact absurd ((mem_ofPartition_twoRow_three_one i j).mpr (.inl ⟨h1.1, by omega⟩)) hnot
    · exact absurd ((mem_ofPartition_twoRow_three_one i j).mpr (.inr h2)) hnot
    · rfl

private theorem content_mkTwoRowThreeSSYT {a b : ℕ} (hb : 0 < b)
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) :
    ⇑(mkTwoRowThreeSSYT a b hb).content = (ofPartition (Nat.Partition.ones 3)).rowLen := by
  funext k
  rw [SemistandardYoungTableau.content_apply, cells_ofPartition_twoRow_three_one,
    rowLen_ofPartition_ones_three]
  change (({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).filter fun c ↦
    (if c.1 = 0 ∧ c.2 = 1 then a else if c.1 = 1 ∧ c.2 = 0 then b else 0) = k).card =
      if k < 3 then 1 else 0
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases k with _ | _ | _ | k
     · decide
     · decide
     · decide
     · rw [ite_eq_right (by omega : ¬ (k + 3 < 3)), Finset.card_eq_zero,
         Finset.filter_eq_empty_iff]
       intro c _ hEq; split_ifs at hEq <;> omega)

/-- **Concrete `n = 3` witnesses for `invKostkaMatrix` and strict Kostka monotonicity.**
At `n = 3`:
- `invKostkaMatrix 3 [3] [2, 1] = -1`, witnessing negative integer entries in `K_3⁻¹`;
- `kostkaNumber [2, 1] [2, 1] < kostkaNumber [2, 1] [1, 1, 1]` (`1 < 2`), witnessing strict
  dominance monotonicity along `[2, 1] ▹ [1, 1, 1]`. -/
theorem kostkaMatrix_three_witnesses :
    invKostkaMatrix 3 (Nat.Partition.indiscrete 3) (Nat.Partition.twoRow 3 1 (by decide)) = -1 ∧
      kostkaNumber (Nat.Partition.twoRow 3 1 (by decide)) (Nat.Partition.twoRow 3 1 (by decide)) <
        kostkaNumber (Nat.Partition.twoRow 3 1 (by decide)) (Nat.Partition.ones 3) := by
  set p3 : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
  set p21 : (3 : ℕ).Partition := Nat.Partition.twoRow 3 1 (by decide)
  set p111 : (3 : ℕ).Partition := Nat.Partition.ones 3
  have hp3_eq : p3 = Nat.Partition.twoRow 3 0 (by decide) :=
    (Nat.Partition.twoRow_zero 3 (by decide)).symm
  have hp3_ne_p21 : p3 ≠ p21 := fun h ↦ by
    have hinj := Nat.Partition.twoRow_inj (hp3_eq.symm.trans h); omega
  refine ⟨?_, ?_⟩
  · have hmul : (invKostkaMatrix 3 * kostkaMatrix 3) p3 p21 =
        (1 : Matrix (3 : ℕ).Partition (3 : ℕ).Partition ℤ) p3 p21 := by
      rw [invKostkaMatrix_mul_kostkaMatrix]
    rw [Matrix.mul_apply, Matrix.one_apply_ne hp3_ne_p21] at hmul
    have hpair : ∑ γ : (3 : ℕ).Partition, invKostkaMatrix 3 p3 γ * kostkaMatrix 3 γ p21 =
        invKostkaMatrix 3 p3 p3 * kostkaMatrix 3 p3 p21 +
          invKostkaMatrix 3 p3 p21 * kostkaMatrix 3 p21 p21 := by
      rw [← Finset.sum_pair
        (f := fun γ : (3 : ℕ).Partition ↦ invKostkaMatrix 3 p3 γ * kostkaMatrix 3 γ p21)
        hp3_ne_p21]
      refine (Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hk0 : kostkaNumber γ p21 = 0 := by
        refine kostkaNumber_twoRow_eq_zero_of_not (by decide) ?_
        rintro ⟨j, hj, rfl⟩
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact hnot.1 hp3_eq.symm
        · exact hnot.2 rfl
      rw [kostkaMatrix_apply, hk0, Nat.cast_zero, mul_zero]
    rw [hpair, invKostkaMatrix_self, kostkaMatrix_self, mul_one, one_mul,
      kostkaMatrix_apply, kostkaNumber_three_witnesses.1, Nat.cast_one] at hmul
    omega
  · rw [kostkaNumber_self]
    let T₁ := mkTwoRowThreeSSYT 1 2 (by decide)
    let T₂ := mkTwoRowThreeSSYT 2 1 (by decide)
    have hT₁ := content_mkTwoRowThreeSSYT (by decide) (.inl ⟨rfl, rfl⟩)
    have hT₂ := content_mkTwoRowThreeSSYT (by decide) (.inr ⟨rfl, rfl⟩)
    have hne : (⟨T₁, hT₁⟩ : {T : SemistandardYoungTableau (ofPartition p21) //
        ⇑T.content = (ofPartition p111).rowLen}) ≠ ⟨T₂, hT₂⟩ := by
      intro hEq
      have h01 : T₁ 0 1 = T₂ 0 1 := congrFun (congrFun (congrArg (fun x ↦ x.val.entry) hEq) 0) 1
      change (1 : ℕ) = 2 at h01
      omega
    let _ : Fintype {T : SemistandardYoungTableau (ofPartition p21) //
        ⇑T.content = (ofPartition p111).rowLen} := Fintype.ofFinite _
    rw [kostkaNumber_def, diagramKostkaNumber_def, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩, hne⟩

end ThreeWitnesses

end Nat.Partition
