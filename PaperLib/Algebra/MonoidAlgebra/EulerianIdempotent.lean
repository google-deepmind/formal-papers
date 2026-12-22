module

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Finset.Interval

/-!
# Symmetric-Group Descents, Eulerian Idempotents, and Loday's Cyclic Norm Identity

This module develops the symmetric-group Eulerian idempotent theory inside
`MonoidAlgebra ℚ (Equiv.Perm (Fin n))` (generalizing descent strata, descent sums, cyclic norms,
and inversion duality to arbitrary semirings and commutative semirings), directly reusing
`Equiv.Perm.descentSet` and `Equiv.Perm.descentCount` from
`PaperLib.Combinatorics.Derangements.Excedance`.

## Main declarations

- **Descent slices, cyclic shifts, and circular descents (`Equiv.Perm`)**:
  `permDescentSlice`, `descentCount_eq_zero_iff`, `permDescentSlice_one_eq_singleton_one`,
  `disjoint_permDescentSlice`, `biUnion_permDescentSlice_eq_univ`; `cyclePerm`,
  `cyclePerm_pow_apply`, `cyclePerm_pow_card`, `IsCircDescentAt`, `circDescentSet`,
  `circDescentCount`, `circDescentSlice`, `descentSet_eq_circDescentSet_erase_last`,
  `circDescentCount_mul_cyclePerm`, `circDescentCount_cyclePerm_mul`; `embedPermSucc`,
  `circDescentCount_embedPermSucc`, `rightCosetEquiv`, `leftCosetEquiv`,
  `descentCount_mul_cyclePerm_pow`, `card_filter_embedPermSucc_mul_cyclePerm_pow_eq`,
  `card_filter_embedPermSucc_mul_cyclePerm_pow_eq_succ`,
  `descentCount_embedPermSucc_mul_cyclePerm_pow_mem`.
- **Descent sums, cyclic norm, and commutation (`MonoidAlgebra`)**:
  `descentSum`, `circDescentSum`, `cyclicNorm`, `embedPermSuccAlgHom`,
  `embedPermSuccAlgHom_descentSum_mul_cyclicNorm`,
  `cyclicNorm_mul_embedPermSuccAlgHom_descentSum`,
  `embedPermSuccAlgHom_descentSum_mul_cyclicNorm_comm`, `descentSum_mul_cyclicNorm`,
  `descentSum_mul_cyclicNorm_eq_cyclicNorm_mul`.
- **Worpitzky polynomials and Eulerian idempotents (`MonoidAlgebra`)**:
  `worpitzkyPoly`, `worpitzkyCoeff`, `worpitzkyPoly_natDegree_le`, `worpitzkyPoly_eval_zero`,
  `worpitzkyPoly_eval_one`, `worpitzkyPoly_cyclic_recurrence`,
  `worpitzkyCoeff_cyclic_recurrence`, `eulerianIdempotent`, `sum_eulerianIdempotent_eq_one`,
  `eulerianIdempotent_mul_cyclicNorm`, `eulerianIdempotent_mul_cyclicNorm_eq_cyclicNorm_mul`.
- **Inversion anti-automorphism and dual idempotents (`MonoidAlgebra`)**:
  `invLinearEquiv`, `invLinearEquiv_mul`, `invLinearEquiv_cyclicNorm`, `invEulerianIdempotent`,
  `sum_invEulerianIdempotent_eq_one`, `cyclicNorm_mul_invEulerianIdempotent`,
  `cyclicNorm_mul_invEulerianIdempotent_eq_mul_cyclicNorm`.
- **Explicit small-`n` computations and witnesses**:
  `Equiv.Perm.exists_isCircDescentAt`, `Equiv.Perm.exists_not_isCircDescentAt`, complete
  orthogonal idempotent verification at `n = 2`, explicit expansions at `n = 1, 2, 3`, and
  non-vanishing witness `eulerianIdempotent_three_two_mul_cyclicNorm_ne_zero`.
-/

@[expose] public section

namespace Equiv.Perm

/-! ### 1. Descent strata `S_{n, k}` -/

section DescentSlice

/-- The descent stratum `S_{n, k}` of permutations `σ : Perm (Fin n)` with `k - 1` descents,
defined as `{σ : Perm (Fin n) | σ.descentCount + 1 = k}`. -/
def permDescentSlice (n k : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount + 1 = k

/-- Definitional expansion of `permDescentSlice`. -/
theorem permDescentSlice_def (n k : ℕ) :
    permDescentSlice n k = Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount + 1 = k := rfl

@[simp, grind =] theorem mem_permDescentSlice_iff {n k : ℕ} {σ : Perm (Fin n)} :
    σ ∈ permDescentSlice n k ↔ σ.descentCount + 1 = k := by simp [permDescentSlice_def]

@[simp, grind =] theorem permDescentSlice_zero (n : ℕ) : permDescentSlice n 0 = ∅ := by
  ext σ; simp

/-- For `1 ≤ n` and `n < k`, no permutation on `Fin n` has `k - 1` descents. -/
theorem permDescentSlice_eq_empty_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    permDescentSlice n k = ∅ := by
  ext σ
  simp only [mem_permDescentSlice_iff, Finset.notMem_empty, iff_false]
  have hle := σ.descentCount_le_pred
  omega

/-- A permutation on `Fin n` has zero descents if and only if it is the identity permutation. -/
theorem descentCount_eq_zero_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ.descentCount = 0 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases n with _ | m
  · exact Subsingleton.elim σ 1
  · rw [descentCount_succ_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    have hstep : ∀ j : Fin m, (σ j.castSucc : ℕ) < (σ j.succ : ℕ) := fun j ↦ by
      have hnot : ¬ (σ j.succ < σ j.castSucc) := h (Finset.mem_univ j)
      exact lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦
        Fin.castSucc_lt_succ.ne (σ.injective (Fin.ext heq))
    have hle : ∀ i : Fin (m + 1), (i : ℕ) ≤ (σ i : ℕ) := fun i ↦ by
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep j))
    have hsum : ∑ i : Fin (m + 1), (σ i : ℕ) = ∑ i : Fin (m + 1), (i : ℕ) :=
      Equiv.sum_comp σ (fun i : Fin (m + 1) ↦ (i : ℕ))
    ext i
    exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum.symm i
      (Finset.mem_univ i)).symm

/-- For every `n : ℕ`, the slice `S_{n, 1}` of permutations with zero descents is `{1}`. -/
@[simp] theorem permDescentSlice_one_eq_singleton_one (n : ℕ) :
    permDescentSlice n 1 = {1} := by ext σ; simp [descentCount_eq_zero_iff]

/-- Distinct descent slices are disjoint. -/
theorem disjoint_permDescentSlice {n k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    _root_.Disjoint (permDescentSlice n k₁) (permDescentSlice n k₂) := by
  rw [Finset.disjoint_left]
  intro σ h₁ h₂
  rw [mem_permDescentSlice_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- The slices `S_{n, k}` for `1 ≤ k ≤ n` partition `Perm (Fin n)` when `1 ≤ n`. -/
theorem biUnion_permDescentSlice_eq_univ {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).biUnion (permDescentSlice n) = Finset.univ := by
  ext σ
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_permDescentSlice_iff, Finset.mem_univ,
    iff_true]
  exact ⟨σ.descentCount + 1, ⟨by omega, by have := σ.descentCount_le_pred; omega⟩, rfl⟩

end DescentSlice

/-! ### 2. Cyclic shifts, circular descents, and `embedPermSucc` -/

section CycleAndCircDescent

/-- The cyclic right-shift permutation `i ↦ i + 1` on `Fin n`, matching `finRotate n`. -/
def cyclePerm (n : ℕ) : Perm (Fin n) := finRotate n

/-- Definitional expansion of `cyclePerm`. -/
theorem cyclePerm_def (n : ℕ) : cyclePerm n = finRotate n := rfl

@[simp] theorem cyclePerm_zero : cyclePerm 0 = 1 := rfl

@[simp] theorem cyclePerm_one : cyclePerm 1 = 1 := Subsingleton.elim _ _

@[simp, grind =] theorem cyclePerm_apply {n : ℕ} (i : Fin (n + 1)) :
    cyclePerm (n + 1) i = i + 1 := finRotate_apply i

@[simp, grind =] theorem cyclePerm_symm_apply {n : ℕ} (i : Fin (n + 1)) :
    (cyclePerm (n + 1)).symm i = i - 1 := finRotate_symm_apply i

/-- Iterating `cyclePerm (n + 1)` by `k : Fin (n + 1)` shifts every index by `+ k`. -/
theorem cyclePerm_pow_apply {n : ℕ} (k i : Fin (n + 1)) :
    (cyclePerm (n + 1) ^ k.val) i = i + k := by
  rw [cyclePerm_def, Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply]

/-- `cyclePerm n` has order dividing `n`: `cyclePerm n ^ n = 1` for all `n : ℕ`. -/
@[simp] theorem cyclePerm_pow_card (n : ℕ) : cyclePerm n ^ n = 1 := by
  rcases n with _ | m
  · simp
  · ext i
    have hpow : (cyclePerm (m + 1) ^ m) i = i + Fin.last m :=
      cyclePerm_pow_apply (Fin.last m) i
    rw [pow_succ', Perm.mul_apply, hpow, cyclePerm_apply, add_assoc,
      show Fin.last m + (1 : Fin (m + 1)) = 0 from by
        rw [← finRotate_apply, finRotate_last], add_zero, Perm.one_apply]

/-- Inversion formula for powers of `cyclePerm (n + 1)` indexed by `Fin (n + 1)`. -/
theorem cyclePerm_pow_inv {n : ℕ} (i : Fin (n + 1)) :
    (cyclePerm (n + 1) ^ i.val)⁻¹ = cyclePerm (n + 1) ^ (-i).val := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  ext x
  rw [Perm.mul_apply, cyclePerm_pow_apply, cyclePerm_pow_apply, add_assoc, add_neg_cancel,
    add_zero, Perm.one_apply]

/-- A permutation `σ : Perm (Fin n)` has a circular descent at `i : Fin n` if
`σ (cyclePerm n i) < σ i`. -/
def IsCircDescentAt {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  σ (cyclePerm n i) < σ i

@[simp, grind =] theorem isCircDescentAt_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsCircDescentAt i ↔ σ (cyclePerm n i) < σ i := Iff.rfl

/-- Decidability of `IsCircDescentAt`. -/
@[instance_reducible]
def instDecidablePredIsCircDescentAt {n : ℕ} (σ : Perm (Fin n)) :
    DecidablePred σ.IsCircDescentAt :=
  fun i ↦ inferInstanceAs (Decidable (σ (cyclePerm n i) < σ i))

attribute [local instance] instDecidablePredIsCircDescentAt

/-- The circular descent finset `{i : Fin n | σ (cyclePerm n i) < σ i}`. -/
def circDescentSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsCircDescentAt := instDecidablePredIsCircDescentAt σ
  Finset.univ.filter σ.IsCircDescentAt

/-- Definitional expansion of `circDescentSet`. -/
theorem circDescentSet_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.circDescentSet = Finset.univ.filter σ.IsCircDescentAt := rfl

@[simp, grind =] theorem mem_circDescentSet_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.circDescentSet ↔ σ (cyclePerm n i) < σ i := by simp [circDescentSet_def]

@[simp, grind =] theorem circDescentSet_zero (σ : Perm (Fin 0)) : σ.circDescentSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem circDescentSet_one (σ : Perm (Fin 1)) : σ.circDescentSet = ∅ := by
  ext i; simp

/-- The circular descent count `|circDescentSet σ|`. -/
def circDescentCount {n : ℕ} (σ : Perm (Fin n)) : ℕ := σ.circDescentSet.card

/-- Definitional expansion of `circDescentCount`. -/
theorem circDescentCount_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.circDescentCount = σ.circDescentSet.card := rfl

@[simp, grind =] theorem circDescentCount_zero (σ : Perm (Fin 0)) : σ.circDescentCount = 0 := by
  simp [circDescentCount_def]

@[simp, grind =] theorem circDescentCount_one (σ : Perm (Fin 1)) : σ.circDescentCount = 0 := by
  simp [circDescentCount_def]

/-- The circular descent slice `{σ : Perm (Fin n) | σ.circDescentCount = k}`. -/
def circDescentSlice (n k : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.circDescentCount = k

/-- Definitional expansion of `circDescentSlice`. -/
theorem circDescentSlice_def (n k : ℕ) :
    circDescentSlice n k = Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.circDescentCount = k := rfl

@[simp, grind =] theorem mem_circDescentSlice_iff {n k : ℕ} {σ : Perm (Fin n)} :
    σ ∈ circDescentSlice n k ↔ σ.circDescentCount = k := by simp [circDescentSlice_def]

/-- Linear descents are obtained from circular descents by erasing `Fin.last n`. -/
theorem descentSet_eq_circDescentSet_erase_last {n : ℕ} (σ : Perm (Fin (n + 1))) :
    σ.descentSet = σ.circDescentSet.erase (Fin.last n) := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  rw [Finset.mem_erase, castSucc_mem_descentSet_iff, mem_circDescentSet_iff]
  have hne : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  have hrot : cyclePerm (n + 1) j.castSucc = j.succ := by
    rw [cyclePerm_def]; exact finRotate_of_lt j.isLt
  simp [hne, hrot]

/-- Comparing `circDescentCount` and `descentCount` via the wrap-around position `Fin.last n`. -/
theorem circDescentCount_eq_descentCount_add_ite {n : ℕ} (σ : Perm (Fin (n + 1))) :
    σ.circDescentCount =
      σ.descentCount + if Fin.last n ∈ σ.circDescentSet then 1 else 0 := by
  rw [circDescentCount_def, descentCount_def, descentSet_eq_circDescentSet_erase_last]
  split_ifs with h
  · rw [Finset.card_erase_add_one h]
  · rw [Finset.erase_eq_of_notMem h, add_zero]

/-- Right multiplication by `cyclePerm n` shifts circular descents via `cyclePerm n`. -/
theorem mem_circDescentSet_mul_cyclePerm_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ (σ * cyclePerm n).circDescentSet ↔ cyclePerm n i ∈ σ.circDescentSet := by
  simp [Perm.mul_apply]

/-- Right multiplication by `cyclePerm n ^ k` shifts circular descents via `cyclePerm n ^ k`. -/
theorem mem_circDescentSet_mul_cyclePerm_pow_iff {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) (i : Fin n) :
    i ∈ (σ * cyclePerm n ^ k).circDescentSet ↔ (cyclePerm n ^ k) i ∈ σ.circDescentSet := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, ih (σ * cyclePerm n), mem_circDescentSet_mul_cyclePerm_iff,
      Perm.mul_apply]

/-- Right-invariance of `circDescentCount` under `cyclePerm n`. -/
@[simp] theorem circDescentCount_mul_cyclePerm {n : ℕ} (σ : Perm (Fin n)) :
    (σ * cyclePerm n).circDescentCount = σ.circDescentCount := by
  rw [circDescentCount_def, circDescentCount_def]
  have hmap : (σ * cyclePerm n).circDescentSet.map (cyclePerm n).toEmbedding =
      σ.circDescentSet := by
    ext j
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨by rintro ⟨i, hi, rfl⟩; exact (mem_circDescentSet_mul_cyclePerm_iff σ i).mp hi,
      fun hj ↦ ⟨(cyclePerm n)⁻¹ j, ?_, by simp⟩⟩
    rw [mem_circDescentSet_mul_cyclePerm_iff]
    simpa using hj
  rw [← hmap, Finset.card_map]

/-- Right-invariance of `circDescentCount` under any power `cyclePerm n ^ k`. -/
@[simp] theorem circDescentCount_mul_cyclePerm_pow {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) :
    (σ * cyclePerm n ^ k).circDescentCount = σ.circDescentCount := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, circDescentCount_mul_cyclePerm, ih]

/-- Left-invariance of `circDescentCount` under `cyclePerm n`: shifting values cyclically by `+1`
drops the circular descent at `σ⁻¹ (Fin.last _)` and creates one at `(cyclePerm n)⁻¹ (σ⁻¹ last)`,
preserving cardinality. -/
@[simp] theorem circDescentCount_cyclePerm_mul {n : ℕ} (σ : Perm (Fin n)) :
    (cyclePerm n * σ).circDescentCount = σ.circDescentCount := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    let last : Fin (m + 2) := Fin.last (m + 1)
    let τ : Perm (Fin (m + 2)) := cyclePerm (m + 2)
    let i₀ : Fin (m + 2) := σ.symm last
    have hτ_ne : ∀ x : Fin (m + 2), τ x ≠ x := fun x h ↦ by
      have h1 : x + 1 = x := by rw [← cyclePerm_apply]; exact h
      have h2 : (1 : Fin (m + 2)) = 0 := by
        have := congrArg (fun z ↦ z - x) h1; simp at this
      exact absurd (congrArg Fin.val h2) (by simp)
    have hτ_symm_ne : τ.symm i₀ ≠ i₀ := fun h ↦
      hτ_ne (τ.symm i₀) (by rw [τ.apply_symm_apply]; exact h.symm)
    have hσi₀ : σ i₀ = last := σ.apply_symm_apply last
    have hi₀_mem : i₀ ∈ σ.circDescentSet := by
      rw [mem_circDescentSet_iff, hσi₀]
      exact Fin.lt_last_iff_ne_last.mpr fun h ↦ hτ_ne i₀ (σ.injective (h.trans hσi₀.symm))
    have hpre_not : τ.symm i₀ ∉ σ.circDescentSet := by
      rw [mem_circDescentSet_iff]
      change ¬ σ (τ (τ.symm i₀)) < σ (τ.symm i₀)
      rw [τ.apply_symm_apply, hσi₀]
      exact not_lt_of_ge (Fin.le_last _)
    have hτlast : τ last = 0 := finRotate_last
    have hset : (τ * σ).circDescentSet = insert (τ.symm i₀) (σ.circDescentSet.erase i₀) := by
      ext i
      rw [Finset.mem_insert, Finset.mem_erase, mem_circDescentSet_iff, mem_circDescentSet_iff,
        Perm.mul_apply, Perm.mul_apply]
      change (τ (σ (τ i)) < τ (σ i)) ↔ (i = τ.symm i₀ ∨ i ≠ i₀ ∧ σ (τ i) < σ i)
      by_cases h1 : i = τ.symm i₀
      · subst h1
        have hne : σ (τ.symm i₀) ≠ last := fun h ↦ hτ_symm_ne (σ.injective (h.trans hσi₀.symm))
        rw [τ.apply_symm_apply, hσi₀, hτlast]
        have hpos : (0 : Fin (m + 2)) < τ (σ (τ.symm i₀)) :=
          Fin.pos_iff_ne_zero.mpr fun hz ↦ hne (τ.injective (hz.trans hτlast.symm))
        exact iff_of_true hpos (Or.inl rfl)
      · by_cases h2 : i = i₀
        · subst h2
          rw [hσi₀, hτlast]
          exact iff_of_false (Fin.not_lt_zero _) (by simp [h1])
        · have hne1 : σ i ≠ last := fun h ↦ h2 (σ.injective (h.trans hσi₀.symm))
          have hne2 : σ (τ i) ≠ last := fun h ↦
            h1 ((Equiv.symm_apply_eq τ).mpr (σ.injective (h.trans hσi₀.symm)).symm).symm
          have hv1 : (τ (σ i) : ℕ) = (σ i : ℕ) + 1 := coe_finRotate_of_ne_last hne1
          have hv2 : (τ (σ (τ i)) : ℕ) = (σ (τ i) : ℕ) + 1 := coe_finRotate_of_ne_last hne2
          simp only [h1, h2, ne_eq, not_false_eq_true, true_and, false_or, Fin.lt_def, hv1, hv2]
          omega
    rw [circDescentCount_def, circDescentCount_def]
    change (τ * σ).circDescentSet.card = σ.circDescentSet.card
    rw [hset, Finset.card_insert_of_notMem (fun hm ↦ hpre_not (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_add_one hi₀_mem]

/-- Left-invariance of `circDescentCount` under any power `cyclePerm n ^ k`. -/
@[simp] theorem circDescentCount_cyclePerm_pow_mul {n : ℕ} (k : ℕ) (σ : Perm (Fin n)) :
    (cyclePerm n ^ k * σ).circDescentCount = σ.circDescentCount := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, circDescentCount_cyclePerm_mul, ih]

/-- The canonical subgroup embedding `S_n →* S_{n+1}` fixing `0` and acting via `Fin.succ` on
`1, ..., n`. -/
def embedPermSucc (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 1)) where
  toFun ρ :=
    { toFun := Fin.cases 0 (fun j ↦ (ρ j).succ)
      invFun := Fin.cases 0 (fun j ↦ (ρ⁻¹ j).succ)
      left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
  map_one' := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  map_mul' _ _ := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

@[simp, grind =] theorem embedPermSucc_apply_zero {n : ℕ} (ρ : Perm (Fin n)) :
    embedPermSucc n ρ 0 = 0 := rfl

@[simp, grind =] theorem embedPermSucc_apply_succ {n : ℕ} (ρ : Perm (Fin n)) (j : Fin n) :
    embedPermSucc n ρ j.succ = (ρ j).succ := rfl

/-- `embedPermSucc n` is injective. -/
theorem embedPermSucc_injective (n : ℕ) : Function.Injective (embedPermSucc n) := by
  intro ρ₁ ρ₂ h
  ext j
  have hj := congrArg (fun π : Perm (Fin (n + 1)) ↦ (π j.succ : ℕ)) h
  simpa using hj

/-- For `n = m + 1`, the circular descent set of `embedPermSucc (m + 1) ρ` consists of
`Fin.last (m + 1)` together with `ρ.descentSet` shifted by `Fin.succEmb`. -/
theorem circDescentSet_embedPermSucc {m : ℕ} (ρ : Perm (Fin (m + 1))) :
    (embedPermSucc (m + 1) ρ).circDescentSet =
      insert (Fin.last (m + 1)) (ρ.descentSet.map (Fin.succEmb (m + 1))) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hrot : cyclePerm (m + 2) 0 = (0 : Fin (m + 1)).succ := by
      rw [cyclePerm_apply]; rfl
    simp [hrot, Fin.succ_ne_zero]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hrot : cyclePerm (m + 2) (Fin.last (m + 1)) = 0 := finRotate_last
      rw [hlast, mem_circDescentSet_iff, hrot, embedPermSucc_apply_zero, ← hlast,
        embedPermSucc_apply_succ, Finset.mem_insert]
      exact iff_of_true (Fin.succ_pos _) (Or.inl (Fin.succ_last m))
    · have hne : k.castSucc.succ ≠ Fin.last (m + 1) := fun h ↦
        (Fin.castSucc_lt_last k).ne (Fin.succ_inj.mp (h.trans (Fin.succ_last m).symm))
      have hrot : cyclePerm (m + 2) k.castSucc.succ = k.succ.succ := by
        rw [cyclePerm_def]; exact finRotate_of_lt (Nat.succ_lt_succ k.isLt)
      simp only [mem_circDescentSet_iff, hrot, embedPermSucc_apply_succ, Fin.succ_lt_succ_iff,
        Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.coe_succEmb, Fin.succ_inj,
        exists_eq_right, castSucc_mem_descentSet_iff]

/-- For `1 ≤ n`, embedding `ρ : Perm (Fin n)` yields `circDescentCount = ρ.descentCount + 1`. -/
theorem circDescentCount_embedPermSucc {n : ℕ} (hn : 1 ≤ n) (ρ : Perm (Fin n)) :
    (embedPermSucc n ρ).circDescentCount = ρ.descentCount + 1 := by
  rcases n with _ | m
  · omega
  · rw [circDescentCount_def, circDescentSet_embedPermSucc,
      Finset.card_insert_of_notMem, Finset.card_map, descentCount_def]
    simp only [Finset.mem_map, Fin.coe_succEmb, not_exists, not_and]
    intro x hx heq
    exact not_mem_descentSet_last ρ ((Fin.succ_inj.mp (heq.trans (Fin.succ_last m).symm)) ▸ hx)

/-! ### 3. Right- and left-coset bijections and exact descent-shift counts -/

/-- The right-coset bijection `Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))` sending
`(ρ, k) ↦ embedPermSucc n ρ * cyclePerm (n + 1) ^ k.val`. -/
noncomputable def rightCosetEquiv (n : ℕ) :
    Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun p : Perm (Fin n) × Fin (n + 1) ↦ embedPermSucc n p.1 * cyclePerm (n + 1) ^ p.2.val) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨ρ₁, k₁⟩ ⟨ρ₂, k₂⟩ h ↦ ?_, ?_⟩
    · have h0 : (embedPermSucc n ρ₁ * cyclePerm (n + 1) ^ k₁.val) (-k₁) =
          (embedPermSucc n ρ₂ * cyclePerm (n + 1) ^ k₂.val) (-k₁) := congrArg (· (-k₁)) h
      simp only [Perm.mul_apply, cyclePerm_pow_apply, neg_add_cancel,
        embedPermSucc_apply_zero] at h0
      have hk0 : -k₁ + k₂ = 0 := by
        have h' : embedPermSucc n ρ₂ (-k₁ + k₂) = embedPermSucc n ρ₂ 0 := h0.symm
        exact (embedPermSucc n ρ₂).injective h'
      have hk : k₁ = k₂ := by
        simpa [add_assoc] using congrArg (k₁ + ·) hk0.symm
      subst hk
      exact Prod.ext (embedPermSucc_injective n (mul_right_cancel h)) rfl
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ, mul_comm]

@[simp, grind =] theorem rightCosetEquiv_apply {n : ℕ} (ρ : Perm (Fin n)) (k : Fin (n + 1)) :
    rightCosetEquiv n (ρ, k) = embedPermSucc n ρ * cyclePerm (n + 1) ^ k.val := rfl

/-- The left-coset bijection `Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))` sending
`(k, ρ) ↦ cyclePerm (n + 1) ^ k.val * embedPermSucc n ρ`. -/
noncomputable def leftCosetEquiv (n : ℕ) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun p : Fin (n + 1) × Perm (Fin n) ↦ cyclePerm (n + 1) ^ p.1.val * embedPermSucc n p.2) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨k₁, ρ₁⟩ ⟨k₂, ρ₂⟩ h ↦ ?_, ?_⟩
    · have h0 : (cyclePerm (n + 1) ^ k₁.val * embedPermSucc n ρ₁) 0 =
          (cyclePerm (n + 1) ^ k₂.val * embedPermSucc n ρ₂) 0 := congrArg (· 0) h
      simp only [Perm.mul_apply, embedPermSucc_apply_zero, cyclePerm_pow_apply, zero_add] at h0
      subst h0
      exact Prod.ext rfl (embedPermSucc_injective n (mul_left_cancel h))
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]

@[simp, grind =] theorem leftCosetEquiv_apply {n : ℕ} (k : Fin (n + 1)) (ρ : Perm (Fin n)) :
    leftCosetEquiv n (k, ρ) = cyclePerm (n + 1) ^ k.val * embedPermSucc n ρ := rfl

/-- For `1 ≤ n`, every `σ : Perm (Fin (n + 1))` has `1 ≤ σ.circDescentCount ≤ n`. -/
theorem one_le_circDescentCount_and_le {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin (n + 1))) :
    1 ≤ σ.circDescentCount ∧ σ.circDescentCount ≤ n := by
  obtain ⟨⟨ρ, k⟩, rfl⟩ := (rightCosetEquiv n).surjective σ
  rw [rightCosetEquiv_apply, circDescentCount_mul_cyclePerm_pow,
    circDescentCount_embedPermSucc hn]
  have := ρ.descentCount_le_pred
  omega

/-- Exact descent count of `σ * cyclePerm (n + 1) ^ k` determined by whether the rotated last
position lies in `σ.circDescentSet`. -/
theorem descentCount_mul_cyclePerm_pow {n : ℕ} (σ : Perm (Fin (n + 1))) (k : ℕ) :
    (σ * cyclePerm (n + 1) ^ k).descentCount =
      if (cyclePerm (n + 1) ^ k) (Fin.last n) ∈ σ.circDescentSet
      then σ.circDescentCount - 1 else σ.circDescentCount := by
  have h := circDescentCount_eq_descentCount_add_ite (σ * cyclePerm (n + 1) ^ k)
  simp only [circDescentCount_mul_cyclePerm_pow, mem_circDescentSet_mul_cyclePerm_pow_iff] at h
  split_ifs at h ⊢ <;> omega

private theorem card_filter_cyclePerm_pow_last_mem {n : ℕ} (S : Finset (Fin (n + 1))) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      (cyclePerm (n + 1) ^ i.val) (Fin.last n) ∈ S).card = S.card := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.addLeft (Fin.last n)
  have hmap : (Finset.univ.filter fun i : Fin (n + 1) ↦
      (cyclePerm (n + 1) ^ i.val) (Fin.last n) ∈ S).map e.toEmbedding = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, e, Equiv.coe_addLeft, cyclePerm_pow_apply]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
      fun hx ↦ ⟨x - Fin.last n, by simpa [add_comm] using hx, add_sub_cancel _ _⟩⟩
  calc _ = ((Finset.univ.filter fun i : Fin (n + 1) ↦
        (cyclePerm (n + 1) ^ i.val) (Fin.last n) ∈ S).map e.toEmbedding).card :=
        (Finset.card_map _).symm
    _ = S.card := congrArg Finset.card hmap

/-- Among the `n + 1` right cyclic shifts of `σ : Perm (Fin (n + 1))` (`1 ≤ n`), exactly
`σ.circDescentCount` shifts have `descentCount = σ.circDescentCount - 1`. -/
theorem card_filter_descentCount_mul_cyclePerm_pow_pred {n : ℕ} (hn : 1 ≤ n)
    (σ : Perm (Fin (n + 1))) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      (σ * cyclePerm (n + 1) ^ i.val).descentCount = σ.circDescentCount - 1).card =
      σ.circDescentCount := by
  have hpos : 1 ≤ σ.circDescentCount := (one_le_circDescentCount_and_le hn σ).1
  have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦
      (σ * cyclePerm (n + 1) ^ i.val).descentCount = σ.circDescentCount - 1) =
      Finset.univ.filter fun i : Fin (n + 1) ↦
        (cyclePerm (n + 1) ^ i.val) (Fin.last n) ∈ σ.circDescentSet := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, descentCount_mul_cyclePerm_pow]
    by_cases hmem : (cyclePerm (n + 1) ^ i.val) (Fin.last n) ∈ σ.circDescentSet
    · simp [hmem]
    · simp [hmem]; omega
  rw [hfilt, card_filter_cyclePerm_pow_last_mem, circDescentCount_def]

/-- Among the `n + 1` right cyclic shifts of `σ : Perm (Fin (n + 1))` (`1 ≤ n`), exactly
`n + 1 - σ.circDescentCount` shifts have `descentCount = σ.circDescentCount`. -/
theorem card_filter_descentCount_mul_cyclePerm_pow_eq {n : ℕ} (hn : 1 ≤ n)
    (σ : Perm (Fin (n + 1))) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      (σ * cyclePerm (n + 1) ^ i.val).descentCount = σ.circDescentCount).card =
      n + 1 - σ.circDescentCount := by
  have hpos : 1 ≤ σ.circDescentCount := (one_le_circDescentCount_and_le hn σ).1
  have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦
      (σ * cyclePerm (n + 1) ^ i.val).descentCount = σ.circDescentCount) =
      (Finset.univ.filter fun i : Fin (n + 1) ↦
        (cyclePerm (n + 1) ^ i.val) (Fin.last n) ∈ σ.circDescentSet)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      descentCount_mul_cyclePerm_pow]
    by_cases hmem : (cyclePerm (n + 1) ^ i.val) (Fin.last n) ∈ σ.circDescentSet
    · simp [hmem]; omega
    · simp [hmem]
  rw [hfilt, Finset.card_compl, Fintype.card_fin, card_filter_cyclePerm_pow_last_mem,
    circDescentCount_def]

/-- Right-coset descent shift count (unchanged): for `1 ≤ n` and `ρ : Perm (Fin n)`, exactly
`ρ.descentCount + 1` cyclic shifts have descent count `ρ.descentCount`. -/
theorem card_filter_embedPermSucc_mul_cyclePerm_pow_eq {n : ℕ} (hn : 1 ≤ n) (ρ : Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      (embedPermSucc n ρ * cyclePerm (n + 1) ^ i.val).descentCount = ρ.descentCount).card =
      ρ.descentCount + 1 := by
  simpa [circDescentCount_embedPermSucc hn ρ] using
    card_filter_descentCount_mul_cyclePerm_pow_pred hn (embedPermSucc n ρ)

/-- Right-coset descent shift count (incremented): for `1 ≤ n` and `ρ : Perm (Fin n)`, exactly
`n - ρ.descentCount` cyclic shifts have descent count `ρ.descentCount + 1`. -/
theorem card_filter_embedPermSucc_mul_cyclePerm_pow_eq_succ {n : ℕ} (hn : 1 ≤ n)
    (ρ : Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      (embedPermSucc n ρ * cyclePerm (n + 1) ^ i.val).descentCount = ρ.descentCount + 1).card =
      n - ρ.descentCount := by
  have h := card_filter_descentCount_mul_cyclePerm_pow_eq hn (embedPermSucc n ρ)
  rw [circDescentCount_embedPermSucc hn ρ] at h
  simpa [Nat.add_sub_add_right] using h

/-- Every cyclic shift of `embedPermSucc n ρ` (`1 ≤ n`) has descent count `ρ.descentCount` or
`ρ.descentCount + 1`. -/
theorem descentCount_embedPermSucc_mul_cyclePerm_pow_mem {n : ℕ} (hn : 1 ≤ n) (ρ : Perm (Fin n))
    (k : ℕ) :
    (embedPermSucc n ρ * cyclePerm (n + 1) ^ k).descentCount = ρ.descentCount ∨
      (embedPermSucc n ρ * cyclePerm (n + 1) ^ k).descentCount = ρ.descentCount + 1 := by
  rw [descentCount_mul_cyclePerm_pow, circDescentCount_embedPermSucc hn ρ]
  split_ifs <;> simp

/-- Non-vacuity witness for `IsCircDescentAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_isCircDescentAt : ∃ (σ : Perm (Fin 2)) (i : Fin 2), σ.IsCircDescentAt i :=
  ⟨1, 1, by rw [isCircDescentAt_iff]; decide⟩

/-- Non-tautology witness for `IsCircDescentAt` on the nontrivial carrier `Fin 2`. -/
theorem exists_not_isCircDescentAt : ∃ (σ : Perm (Fin 2)) (i : Fin 2), ¬ σ.IsCircDescentAt i :=
  ⟨1, 0, by rw [isCircDescentAt_iff]; decide⟩

end CycleAndCircDescent

end Equiv.Perm

/-! ### 4. Descent sums, cyclic norm, and commutation in `MonoidAlgebra` -/

namespace MonoidAlgebra

section DescentSums

variable (R : Type*) [Semiring R]

/-- The descent sum `l_n^k = ∑_{σ ∈ S_{n, k}} σ` in `MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
noncomputable def descentSum (n k : ℕ) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ σ ∈ Equiv.Perm.permDescentSlice n k, single σ (1 : R)

/-- Definitional expansion of `descentSum`. -/
theorem descentSum_def (n k : ℕ) :
    descentSum R n k = ∑ σ ∈ Equiv.Perm.permDescentSlice n k, single σ (1 : R) := rfl

@[simp, grind =] theorem coeff_descentSum (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    (descentSum R n k).coeff σ = if σ.descentCount + 1 = k then (1 : R) else 0 := by
  classical
  simp [descentSum_def, coeff_sum, Finsupp.single_apply]

@[simp, grind =] theorem descentSum_zero (n : ℕ) : descentSum R n 0 = 0 := by
  simp [descentSum_def]

/-- For `1 ≤ n` and `n < k`, `descentSum R n k = 0`. -/
theorem descentSum_eq_zero_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    descentSum R n k = 0 := by
  rw [descentSum_def, Equiv.Perm.permDescentSlice_eq_empty_of_gt hn hk, Finset.sum_empty]

@[simp] theorem descentSum_one_eq_one (n : ℕ) : descentSum R n 1 = 1 := by
  rw [descentSum_def, Equiv.Perm.permDescentSlice_one_eq_singleton_one, Finset.sum_singleton]; rfl

/-- Summing `descentSum R n k` over `1 ≤ k ≤ n` recovers `∑ σ, single σ 1`. -/
theorem sum_descentSum_eq_sum_univ {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, descentSum R n k = ∑ σ : Equiv.Perm (Fin n), single σ (1 : R) := by
  simp_rw [descentSum_def]
  rw [← Finset.sum_biUnion, Equiv.Perm.biUnion_permDescentSlice_eq_univ hn]
  intro _ _ _ _ hne; exact Equiv.Perm.disjoint_permDescentSlice hne

/-- The circular descent sum `∑_{σ : circDescentCount σ = k} σ` in `R[S_n]`. -/
noncomputable def circDescentSum (n k : ℕ) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ σ ∈ Equiv.Perm.circDescentSlice n k, single σ (1 : R)

/-- Definitional expansion of `circDescentSum`. -/
theorem circDescentSum_def (n k : ℕ) :
    circDescentSum R n k = ∑ σ ∈ Equiv.Perm.circDescentSlice n k, single σ (1 : R) := rfl

@[simp, grind =] theorem coeff_circDescentSum (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    (circDescentSum R n k).coeff σ = if σ.circDescentCount = k then (1 : R) else 0 := by
  classical
  simp [circDescentSum_def, coeff_sum, Finsupp.single_apply]

/-- The cyclic norm `N_n = ∑_{i=0}^{n-1} (cyclePerm n)^i` in `R[S_n]`. -/
noncomputable def cyclicNorm (n : ℕ) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ i ∈ Finset.range n, single (Equiv.Perm.cyclePerm n ^ i) (1 : R)

/-- Definitional expansion of `cyclicNorm`. -/
theorem cyclicNorm_def (n : ℕ) :
    cyclicNorm R n = ∑ i ∈ Finset.range n, single (Equiv.Perm.cyclePerm n ^ i) (1 : R) := rfl

/-- Indexing `cyclicNorm` over `Fin n`. -/
theorem cyclicNorm_eq_sum_fin (n : ℕ) :
    cyclicNorm R n = ∑ i : Fin n, single (Equiv.Perm.cyclePerm n ^ i.val) (1 : R) := by
  rw [cyclicNorm_def,
    Fin.sum_univ_eq_sum_range (fun i ↦ single (Equiv.Perm.cyclePerm n ^ i) (1 : R))]

@[simp] theorem cyclicNorm_zero : cyclicNorm R 0 = 0 := by simp [cyclicNorm_def]

@[simp] theorem cyclicNorm_one : cyclicNorm R 1 = 1 := by simp [cyclicNorm_def, one_def]

end DescentSums

section EmbedAndIntertwining

variable (R : Type*) [CommSemiring R]

/-- The `R`-algebra embedding `R[S_n] →ₐ[R] R[S_{n+1}]` induced by `embedPermSucc n`. -/
noncomputable def embedPermSuccAlgHom (n : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin (n + 1))) :=
  mapDomainAlgHom R R (Equiv.Perm.embedPermSucc n)

/-- Definitional expansion of `embedPermSuccAlgHom`. -/
theorem embedPermSuccAlgHom_def (n : ℕ) :
    embedPermSuccAlgHom R n = mapDomainAlgHom R R (Equiv.Perm.embedPermSucc n) := rfl

@[simp, grind =] theorem embedPermSuccAlgHom_single (n : ℕ) (ρ : Equiv.Perm (Fin n)) (r : R) :
    embedPermSuccAlgHom R n (single ρ r) = single (Equiv.Perm.embedPermSucc n ρ) r := by
  simp [embedPermSuccAlgHom_def]

/-- Right-coset factorization: for `1 ≤ n`, `ι(l_n^k) * N_{n+1} = circDescentSum R (n+1) k`. -/
theorem embedPermSuccAlgHom_descentSum_mul_cyclicNorm {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    embedPermSuccAlgHom R n (descentSum R n k) * cyclicNorm R (n + 1) =
      circDescentSum R (n + 1) k := by
  classical
  rw [descentSum_def, map_sum, cyclicNorm_eq_sum_fin, Finset.sum_mul]
  simp_rw [embedPermSuccAlgHom_single, Finset.mul_sum, single_mul_single, mul_one]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ Equiv.Perm.rightCosetEquiv n p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨ρ, i⟩ hp
    simp only [Finset.mem_product, Equiv.Perm.mem_permDescentSlice_iff, Finset.mem_univ,
      and_true] at hp
    simp [Equiv.Perm.circDescentCount_embedPermSucc hn, hp]
  · intro _ _ _ _ h; exact (Equiv.Perm.rightCosetEquiv n).injective h
  · intro σ hσ
    obtain ⟨⟨ρ, i⟩, rfl⟩ := (Equiv.Perm.rightCosetEquiv n).surjective σ
    rw [Equiv.Perm.mem_circDescentSlice_iff, Equiv.Perm.rightCosetEquiv_apply,
      Equiv.Perm.circDescentCount_mul_cyclePerm_pow,
      Equiv.Perm.circDescentCount_embedPermSucc hn] at hσ
    exact ⟨(ρ, i), by simp [hσ], rfl⟩

/-- Left-coset factorization: for `1 ≤ n`, `N_{n+1} * ι(l_n^k) = circDescentSum R (n+1) k`. -/
theorem cyclicNorm_mul_embedPermSuccAlgHom_descentSum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    cyclicNorm R (n + 1) * embedPermSuccAlgHom R n (descentSum R n k) =
      circDescentSum R (n + 1) k := by
  classical
  rw [descentSum_def, map_sum, cyclicNorm_eq_sum_fin, Finset.sum_mul]
  simp_rw [embedPermSuccAlgHom_single, Finset.mul_sum, single_mul_single, mul_one]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ Equiv.Perm.leftCosetEquiv n p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨i, ρ⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, Equiv.Perm.mem_permDescentSlice_iff,
      true_and] at hp
    simp [Equiv.Perm.circDescentCount_embedPermSucc hn, hp]
  · intro _ _ _ _ h; exact (Equiv.Perm.leftCosetEquiv n).injective h
  · intro σ hσ
    obtain ⟨⟨i, ρ⟩, rfl⟩ := (Equiv.Perm.leftCosetEquiv n).surjective σ
    rw [Equiv.Perm.mem_circDescentSlice_iff, Equiv.Perm.leftCosetEquiv_apply,
      Equiv.Perm.circDescentCount_cyclePerm_pow_mul,
      Equiv.Perm.circDescentCount_embedPermSucc hn] at hσ
    exact ⟨(i, ρ), by simp [hσ], rfl⟩

/-- For every `n, k : ℕ` and commutative semiring `R`, `ι(l_n^k)` commutes with `N_{n+1}`. -/
theorem embedPermSuccAlgHom_descentSum_mul_cyclicNorm_comm (n k : ℕ) :
    embedPermSuccAlgHom R n (descentSum R n k) * cyclicNorm R (n + 1) =
      cyclicNorm R (n + 1) * embedPermSuccAlgHom R n (descentSum R n k) := by
  rcases n with _ | m
  · simp [cyclicNorm_one]
  · rw [embedPermSuccAlgHom_descentSum_mul_cyclicNorm R (Nat.succ_pos m),
      cyclicNorm_mul_embedPermSuccAlgHom_descentSum R (Nat.succ_pos m)]

private theorem coeff_sum_single_mul_cyclicNorm {n : ℕ}
    (S : Finset (Equiv.Perm (Fin (n + 1)))) (σ : Equiv.Perm (Fin (n + 1))) :
    ((∑ π ∈ S, single π (1 : R)) * cyclicNorm R (n + 1)).coeff σ =
      ((Finset.univ.filter fun i : Fin (n + 1) ↦
        σ * Equiv.Perm.cyclePerm (n + 1) ^ i.val ∈ S).card : R) := by
  classical
  rw [cyclicNorm_eq_sum_fin, Finset.sum_mul]
  simp_rw [Finset.mul_sum, single_mul_single, mul_one]
  rw [coeff_sum, sum_apply]
  simp_rw [coeff_sum, sum_apply, coeff_single, Finsupp.single_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (n + 1),
      (∑ π ∈ S, if σ = π * Equiv.Perm.cyclePerm (n + 1) ^ i.val then (1 : R) else 0) =
      if σ * Equiv.Perm.cyclePerm (n + 1) ^ (-i).val ∈ S then (1 : R) else 0 := fun i ↦ by
    have heq : ∀ π, (σ = π * Equiv.Perm.cyclePerm (n + 1) ^ i.val) ↔
        (σ * Equiv.Perm.cyclePerm (n + 1) ^ (-i).val = π) := fun π ↦ by
      rw [← Equiv.Perm.cyclePerm_pow_inv, mul_inv_eq_iff_eq_mul]
    simp_rw [heq, Finset.sum_ite_eq]
  simp_rw [hinner]
  rw [← Equiv.sum_comp (Equiv.neg (Fin (n + 1)))]
  simp only [Equiv.neg_apply, neg_neg, Finset.sum_boole]

/-- **Descent-sum intertwining identity**: for any commutative semiring `R`, `1 ≤ n`, and `1 ≤ k`,
`l_{n+1}^k * N_{n+1} = k • (ι(l_n^k) * N_{n+1}) + (n + 1 - (k - 1)) • (ι(l_n^{k-1}) * N_{n+1})`. -/
theorem descentSum_mul_cyclicNorm {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) :
    descentSum R (n + 1) k * cyclicNorm R (n + 1) =
      (k : R) • (embedPermSuccAlgHom R n (descentSum R n k) * cyclicNorm R (n + 1)) +
        ((n + 1 - (k - 1) : ℕ) : R) •
          (embedPermSuccAlgHom R n (descentSum R n (k - 1)) * cyclicNorm R (n + 1)) := by
  rw [embedPermSuccAlgHom_descentSum_mul_cyclicNorm R hn k,
    embedPermSuccAlgHom_descentSum_mul_cyclicNorm R hn (k - 1)]
  ext σ
  rw [descentSum_def, coeff_sum_single_mul_cyclicNorm, coeff_add, add_apply,
    coeff_smul_apply, coeff_smul_apply, coeff_circDescentSum, coeff_circDescentSum]
  simp only [Equiv.Perm.mem_permDescentSlice_iff, smul_eq_mul]
  have hbd := Equiv.Perm.one_le_circDescentCount_and_le hn σ
  have hk_ne : k ≠ k - 1 := by omega
  by_cases hkc : σ.circDescentCount = k
  · have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦
        (σ * Equiv.Perm.cyclePerm (n + 1) ^ i.val).descentCount + 1 = k) =
        Finset.univ.filter fun i : Fin (n + 1) ↦
          (σ * Equiv.Perm.cyclePerm (n + 1) ^ i.val).descentCount = σ.circDescentCount - 1 := by
      ext i; simp; omega
    rw [hfilt, Equiv.Perm.card_filter_descentCount_mul_cyclePerm_pow_pred hn σ, hkc]
    simp [hk_ne]
  · by_cases hkc1 : σ.circDescentCount = k - 1
    · have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦
          (σ * Equiv.Perm.cyclePerm (n + 1) ^ i.val).descentCount + 1 = k) =
          Finset.univ.filter fun i : Fin (n + 1) ↦
            (σ * Equiv.Perm.cyclePerm (n + 1) ^ i.val).descentCount = σ.circDescentCount := by
        ext i; simp; omega
      rw [hfilt, Equiv.Perm.card_filter_descentCount_mul_cyclePerm_pow_eq hn σ, hkc1]
      simp [hk_ne.symm]
    · have hempty : (Finset.univ.filter fun i : Fin (n + 1) ↦
          (σ * Equiv.Perm.cyclePerm (n + 1) ^ i.val).descentCount + 1 = k) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [Equiv.Perm.descentCount_mul_cyclePerm_pow]
        split_ifs <;> omega
      rw [hempty, Finset.card_empty]
      simp [hkc, hkc1]

/-- Equivalent form of `descentSum_mul_cyclicNorm` with `cyclicNorm` on the left. -/
theorem descentSum_mul_cyclicNorm_eq_cyclicNorm_mul {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) :
    descentSum R (n + 1) k * cyclicNorm R (n + 1) =
      (k : R) • (cyclicNorm R (n + 1) * embedPermSuccAlgHom R n (descentSum R n k)) +
        ((n + 1 - (k - 1) : ℕ) : R) •
          (cyclicNorm R (n + 1) * embedPermSuccAlgHom R n (descentSum R n (k - 1))) := by
  rw [descentSum_mul_cyclicNorm R hn hk1,
    embedPermSuccAlgHom_descentSum_mul_cyclicNorm_comm,
    embedPermSuccAlgHom_descentSum_mul_cyclicNorm_comm]

end EmbedAndIntertwining

/-! ### 5. Worpitzky polynomials and coefficients -/

section Worpitzky

/-- The Worpitzky polynomial `binom(X - j + n, n) = (n!)⁻¹ * ∏_{r=0}^{n-1} (X + n - j - r)`
in `Polynomial ℚ`. -/
noncomputable def worpitzkyPoly (n j : ℕ) : Polynomial ℚ :=
  ((n.factorial : ℚ)⁻¹) •
    ∏ r ∈ Finset.range n, (Polynomial.X + Polynomial.C ((n : ℚ) - (j : ℚ) - (r : ℚ)))

/-- Definitional expansion of `worpitzkyPoly`. -/
theorem worpitzkyPoly_def (n j : ℕ) :
    worpitzkyPoly n j = ((n.factorial : ℚ)⁻¹) •
      ∏ r ∈ Finset.range n, (Polynomial.X + Polynomial.C ((n : ℚ) - (j : ℚ) - (r : ℚ))) := rfl

@[simp] theorem worpitzkyPoly_zero (j : ℕ) : worpitzkyPoly 0 j = 1 := by
  simp [worpitzkyPoly_def]

/-- Pointwise evaluation of `worpitzkyPoly n j` at `x : ℚ`. -/
theorem worpitzkyPoly_eval (n j : ℕ) (x : ℚ) :
    (worpitzkyPoly n j).eval x =
      (n.factorial : ℚ)⁻¹ * ∏ r ∈ Finset.range n, (x + (n : ℚ) - (j : ℚ) - (r : ℚ)) := by
  rw [worpitzkyPoly_def, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring

/-- `worpitzkyPoly n j` has `natDegree ≤ n`. -/
theorem worpitzkyPoly_natDegree_le (n j : ℕ) : (worpitzkyPoly n j).natDegree ≤ n := by
  rw [worpitzkyPoly_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le (Finset.range n)
    (fun r : ℕ ↦ Polynomial.X + Polynomial.C ((n : ℚ) - (j : ℚ) - (r : ℚ)))).trans ?_
  refine le_of_eq ?_
  have h : ∀ r ∈ Finset.range n,
      (Polynomial.X + Polynomial.C ((n : ℚ) - (j : ℚ) - (r : ℚ))).natDegree = 1 :=
    fun r _ ↦ Polynomial.natDegree_X_add_C _
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The `p`-th coefficient `a_n^{p, j}` of `worpitzkyPoly n j`. -/
noncomputable def worpitzkyCoeff (n p j : ℕ) : ℚ := (worpitzkyPoly n j).coeff p

/-- Definitional expansion of `worpitzkyCoeff`. -/
theorem worpitzkyCoeff_def (n p j : ℕ) :
    worpitzkyCoeff n p j = (worpitzkyPoly n j).coeff p := rfl

/-- `worpitzkyCoeff n p j` vanishes whenever `n < p`. -/
theorem worpitzkyCoeff_eq_zero_of_gt {n p j : ℕ} (hp : n < p) : worpitzkyCoeff n p j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (worpitzkyPoly_natDegree_le n j) hp)

/-- For `1 ≤ j ≤ n`, `worpitzkyPoly n j` vanishes at `0`. -/
theorem worpitzkyPoly_eval_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (worpitzkyPoly n j).eval 0 = 0 := by
  rw [worpitzkyPoly_eval]
  have hmem : n - j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hprod : ∏ r ∈ Finset.range n, (0 + (n : ℚ) - (j : ℚ) - (r : ℚ)) = 0 :=
    Finset.prod_eq_zero hmem (by rw [Nat.cast_sub hjn]; ring)
  rw [hprod, mul_zero]

/-- For `1 ≤ j ≤ n`, the constant coefficient `worpitzkyCoeff n 0 j` is `0`. -/
theorem worpitzkyCoeff_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    worpitzkyCoeff n 0 j = 0 := by
  rw [worpitzkyCoeff_def, Polynomial.coeff_zero_eq_eval_zero, worpitzkyPoly_eval_zero hj1 hjn]

private lemma prod_range_sub_eq_factorial (n : ℕ) :
    ∏ r ∈ Finset.range n, ((n - r : ℕ) : ℚ) = (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero]
    simp only [Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- For `1 ≤ j ≤ n`, evaluating `worpitzkyPoly n j` at `1` yields `1` if `j = 1` and `0` else. -/
theorem worpitzkyPoly_eval_one {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (worpitzkyPoly n j).eval 1 = if j = 1 then 1 else 0 := by
  rw [worpitzkyPoly_eval]
  split_ifs with h
  · subst h
    have hprod : ∏ r ∈ Finset.range n, (1 + (n : ℚ) - ((1 : ℕ) : ℚ) - (r : ℚ)) =
        (n.factorial : ℚ) := by
      have hsub : ∀ r ∈ Finset.range n,
          (1 + (n : ℚ) - ((1 : ℕ) : ℚ) - (r : ℚ)) = ((n - r : ℕ) : ℚ) := fun r hr ↦ by
        rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hr)), Nat.cast_one]; ring
      rw [Finset.prod_congr rfl hsub, prod_range_sub_eq_factorial]
    rw [hprod, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · have hmem : n + 1 - j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hprod : ∏ r ∈ Finset.range n, (1 + (n : ℚ) - (j : ℚ) - (r : ℚ)) = 0 :=
      Finset.prod_eq_zero hmem
        (by rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring)
    rw [hprod, mul_zero]

/-- For `1 ≤ j ≤ n`, `∑_{p=1}^n a_n^{p, j} = if j = 1 then 1 else 0`. -/
theorem sum_worpitzkyCoeff_eq_ite {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ p ∈ Finset.Icc 1 n, worpitzkyCoeff n p j = if j = 1 then 1 else 0 := by
  have hsum : ∑ p ∈ Finset.range (n + 1), (worpitzkyPoly n j).coeff p =
      (worpitzkyPoly n j).eval 1 := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (worpitzkyPoly_natDegree_le n j)
      (Nat.lt_succ_self n))]; simp
  rw [← worpitzkyPoly_eval_one hj1 hjn, ← hsum, Finset.sum_range_succ',
    show (worpitzkyPoly n j).coeff 0 = worpitzkyCoeff n 0 j from rfl,
    worpitzkyCoeff_zero hj1 hjn, add_zero]
  refine Finset.sum_bij (fun p _ ↦ p - 1)
    (fun p hp ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hp; omega))
    (fun p₁ hp₁ p₂ hp₂ h ↦ by rw [Finset.mem_Icc] at hp₁ hp₂; omega)
    (fun p hp ↦ ⟨p + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hp; omega⟩,
      by omega⟩)
    (fun p hp ↦ by rw [Finset.mem_Icc] at hp; rw [Nat.sub_add_cancel hp.1, worpitzkyCoeff_def])

/-- Factorization step `worpitzkyPoly (n + 1) j` via `worpitzkyPoly n j`. -/
theorem worpitzkyPoly_succ_same (n j : ℕ) :
    worpitzkyPoly (n + 1) j =
      ((n + 1 : ℚ)⁻¹ • (Polynomial.X + Polynomial.C ((n : ℚ) + 1 - (j : ℚ)))) *
        worpitzkyPoly n j := by
  rw [worpitzkyPoly_def, worpitzkyPoly_def, Finset.prod_range_succ']
  have hshift : ∀ r ∈ Finset.range n,
      (Polynomial.X + Polynomial.C (((n + 1 : ℕ) : ℚ) - (j : ℚ) - ((r + 1 : ℕ) : ℚ))) =
        Polynomial.X + Polynomial.C ((n : ℚ) - (j : ℚ) - (r : ℚ)) := fun r _ ↦ by
    congr 2; push_cast; ring
  have h0 : Polynomial.X + Polynomial.C (((n + 1 : ℕ) : ℚ) - (j : ℚ) - ((0 : ℕ) : ℚ)) =
      Polynomial.X + Polynomial.C ((n : ℚ) + 1 - (j : ℚ)) := by congr 2; push_cast; ring
  rw [Finset.prod_congr rfl hshift, h0, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  push_cast
  simp only [map_mul]
  ring

/-- Factorization step `worpitzkyPoly (n + 1) (j + 1)` via `worpitzkyPoly n j`. -/
theorem worpitzkyPoly_succ_succ (n j : ℕ) :
    worpitzkyPoly (n + 1) (j + 1) =
      ((n + 1 : ℚ)⁻¹ • (Polynomial.X - Polynomial.C (j : ℚ))) * worpitzkyPoly n j := by
  rw [worpitzkyPoly_def, worpitzkyPoly_def, Finset.prod_range_succ]
  have hshift : ∀ r ∈ Finset.range n,
      (Polynomial.X + Polynomial.C (((n + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ) - (r : ℚ))) =
        Polynomial.X + Polynomial.C ((n : ℚ) - (j : ℚ) - (r : ℚ)) := fun r _ ↦ by
    congr 2; push_cast; ring
  have hn : Polynomial.X + Polynomial.C (((n + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ) - (n : ℚ)) =
      Polynomial.X - Polynomial.C (j : ℚ) := by
    rw [show (((n + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ) - (n : ℚ)) = -(j : ℚ) by push_cast; ring,
      map_neg, ← sub_eq_add_neg]
  rw [Finset.prod_congr rfl hshift, hn, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  push_cast
  simp only [map_mul]
  ring

/-- **Key Worpitzky binomial recurrence**: for all `n : ℕ` and `j ≤ n + 1`,
`j • worpitzkyPoly (n + 1) j + (n + 1 - j) • worpitzkyPoly (n + 1) (j + 1) =
  X * worpitzkyPoly n j`. -/
theorem worpitzkyPoly_cyclic_recurrence {n j : ℕ} (hjn : j ≤ n + 1) :
    (j : ℚ) • worpitzkyPoly (n + 1) j +
        ((n + 1 - j : ℕ) : ℚ) • worpitzkyPoly (n + 1) (j + 1) =
      Polynomial.X * worpitzkyPoly n j := by
  rw [worpitzkyPoly_succ_same, worpitzkyPoly_succ_succ, ← smul_mul_assoc, ← smul_mul_assoc,
    ← add_mul]
  congr 1
  have hcast : ((n + 1 - j : ℕ) : ℚ) = (n : ℚ) + 1 - (j : ℚ) := by
    rw [Nat.cast_sub hjn, Nat.cast_add, Nat.cast_one]
  have hinv : ((n : ℚ) + 1) * ((n : ℚ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [hcast]
  simp only [Polynomial.smul_eq_C_mul]
  have hlin : Polynomial.C ((j : ℚ)) * (Polynomial.C ((n : ℚ) + 1)⁻¹ *
        (Polynomial.X + Polynomial.C ((n : ℚ) + 1 - (j : ℚ)))) +
      Polynomial.C ((n : ℚ) + 1 - (j : ℚ)) * (Polynomial.C ((n : ℚ) + 1)⁻¹ *
        (Polynomial.X - Polynomial.C (j : ℚ))) =
      Polynomial.C (((n : ℚ) + 1) * ((n : ℚ) + 1)⁻¹) * Polynomial.X := by
    simp only [map_mul, map_add, map_sub, map_one]; ring
  rw [hlin, hinv, map_one, one_mul]

/-- Coefficient-level form of `worpitzkyPoly_cyclic_recurrence` for `j ≤ n + 1` and `1 ≤ p`. -/
theorem worpitzkyCoeff_cyclic_recurrence {n p j : ℕ} (hjn : j ≤ n + 1) (hp : 1 ≤ p) :
    (j : ℚ) * worpitzkyCoeff (n + 1) p j +
        ((n + 1 - j : ℕ) : ℚ) * worpitzkyCoeff (n + 1) p (j + 1) =
      worpitzkyCoeff n (p - 1) j := by
  have h := congrArg (fun f : Polynomial ℚ ↦ f.coeff p) (worpitzkyPoly_cyclic_recurrence hjn)
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
  rcases p with _ | q
  · omega
  · simpa [worpitzkyCoeff_def, Polynomial.coeff_X_mul] using h

end Worpitzky

/-! ### 6. Eulerian idempotents and Loday's intertwining theorem -/

section EulerianIdempotents

/-- The `p`-th Eulerian idempotent `e_n^{(p)} = ∑_{j=1}^n a_n^{p, j} l_n^j` in `ℚ[S_n]`. -/
noncomputable def eulerianIdempotent (n p : ℕ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ j ∈ Finset.Icc 1 n, worpitzkyCoeff n p j • descentSum ℚ n j

/-- Definitional expansion of `eulerianIdempotent`. -/
theorem eulerianIdempotent_def (n p : ℕ) :
    eulerianIdempotent n p =
      ∑ j ∈ Finset.Icc 1 n, worpitzkyCoeff n p j • descentSum ℚ n j := rfl

/-- For every `n : ℕ`, the `p = 0` Eulerian idempotent vanishes. -/
@[simp] theorem eulerianIdempotent_zero (n : ℕ) : eulerianIdempotent n 0 = 0 := by
  rw [eulerianIdempotent_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [worpitzkyCoeff_zero hj.1 hj.2, zero_smul]

/-- For `n < p`, `eulerianIdempotent n p = 0`. -/
theorem eulerianIdempotent_eq_zero_of_gt {n p : ℕ} (hp : n < p) :
    eulerianIdempotent n p = 0 := by
  rw [eulerianIdempotent_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [worpitzkyCoeff_eq_zero_of_gt hp, zero_smul]

@[simp] theorem eulerianIdempotent_one_one : eulerianIdempotent 1 1 = 1 := by
  rw [eulerianIdempotent_def]
  have h1 : worpitzkyCoeff 1 1 1 = 1 := by simp [worpitzkyCoeff_def, worpitzkyPoly_def]
  simp [h1]

/-- **Partition of unity**: for every `n ≥ 1`, `∑_{p=1}^n e_n^{(p)} = 1`. -/
theorem sum_eulerianIdempotent_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.Icc 1 n, eulerianIdempotent n p = 1 := by
  simp_rw [eulerianIdempotent_def]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      (∑ p ∈ Finset.Icc 1 n, worpitzkyCoeff n p j • descentSum ℚ n j) =
        if j = 1 then (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) else 0 := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    rw [← Finset.sum_smul, sum_worpitzkyCoeff_eq_ite hj.1 hj.2]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hn]

/-- The embedded Eulerian idempotent `ι(e_n^{(p)})` commutes with `N_{n+1}` for all `n, p : ℕ`. -/
theorem embedPermSuccAlgHom_eulerianIdempotent_mul_cyclicNorm_comm (n p : ℕ) :
    embedPermSuccAlgHom ℚ n (eulerianIdempotent n p) * cyclicNorm ℚ (n + 1) =
      cyclicNorm ℚ (n + 1) * embedPermSuccAlgHom ℚ n (eulerianIdempotent n p) := by
  simp_rw [eulerianIdempotent_def, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [embedPermSuccAlgHom_descentSum_mul_cyclicNorm_comm]

/-- **Loday's intertwining theorem** (right-norm form): for all `n ≥ 1` and `p ≥ 1`,
`e_{n+1}^{(p)} * N_{n+1} = ι(e_n^{(p-1)}) * N_{n+1}`. -/
theorem eulerianIdempotent_mul_cyclicNorm {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    eulerianIdempotent (n + 1) p * cyclicNorm ℚ (n + 1) =
      embedPermSuccAlgHom ℚ n (eulerianIdempotent n (p - 1)) * cyclicNorm ℚ (n + 1) := by
  rw [eulerianIdempotent_def, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
      (worpitzkyCoeff (n + 1) p k • descentSum ℚ (n + 1) k) * cyclicNorm ℚ (n + 1) =
        (worpitzkyCoeff (n + 1) p k * (k : ℚ)) •
            (embedPermSuccAlgHom ℚ n (descentSum ℚ n k) * cyclicNorm ℚ (n + 1)) +
          (worpitzkyCoeff (n + 1) p k * ((n + 1 - (k - 1) : ℕ) : ℚ)) •
            (embedPermSuccAlgHom ℚ n (descentSum ℚ n (k - 1)) * cyclicNorm ℚ (n + 1)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rw [smul_mul_assoc, descentSum_mul_cyclicNorm ℚ hn hk.1, smul_add, smul_smul, smul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum1 : ∑ k ∈ Finset.Icc 1 (n + 1),
      (worpitzkyCoeff (n + 1) p k * (k : ℚ)) •
        (embedPermSuccAlgHom ℚ n (descentSum ℚ n k) * cyclicNorm ℚ (n + 1)) =
      ∑ j ∈ Finset.Icc 1 n,
        ((j : ℚ) * worpitzkyCoeff (n + 1) p j) •
          (embedPermSuccAlgHom ℚ n (descentSum ℚ n j) * cyclicNorm ℚ (n + 1)) := by
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      descentSum_eq_zero_of_gt ℚ hn (Nat.lt_succ_self n), map_zero, zero_mul, smul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hsum2 : ∑ k ∈ Finset.Icc 1 (n + 1),
      (worpitzkyCoeff (n + 1) p k * ((n + 1 - (k - 1) : ℕ) : ℚ)) •
        (embedPermSuccAlgHom ℚ n (descentSum ℚ n (k - 1)) * cyclicNorm ℚ (n + 1)) =
      ∑ j ∈ Finset.Icc 1 n,
        (((n + 1 - j : ℕ) : ℚ) * worpitzkyCoeff (n + 1) p (j + 1)) •
          (embedPermSuccAlgHom ℚ n (descentSum ℚ n j) * cyclicNorm ℚ (n + 1)) := by
    have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, descentSum_zero, map_zero, zero_mul,
      smul_zero, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hj; omega),
        by omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k), mul_comm])
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  have hcomb : ∀ j ∈ Finset.Icc 1 n,
      ((j : ℚ) * worpitzkyCoeff (n + 1) p j) •
          (embedPermSuccAlgHom ℚ n (descentSum ℚ n j) * cyclicNorm ℚ (n + 1)) +
        (((n + 1 - j : ℕ) : ℚ) * worpitzkyCoeff (n + 1) p (j + 1)) •
          (embedPermSuccAlgHom ℚ n (descentSum ℚ n j) * cyclicNorm ℚ (n + 1)) =
        worpitzkyCoeff n (p - 1) j •
          (embedPermSuccAlgHom ℚ n (descentSum ℚ n j) * cyclicNorm ℚ (n + 1)) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    rw [← add_smul, worpitzkyCoeff_cyclic_recurrence (by omega) hp]
  rw [Finset.sum_congr rfl hcomb, eulerianIdempotent_def, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_mul_assoc]

/-- **Loday's literal intertwining identity `(4.6.6.2)`**: for all `n ≥ 1` and `p ≥ 1`,
`e_{n+1}^{(p)} * N_{n+1} = N_{n+1} * ι(e_n^{(p-1)})`. -/
theorem eulerianIdempotent_mul_cyclicNorm_eq_cyclicNorm_mul {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    eulerianIdempotent (n + 1) p * cyclicNorm ℚ (n + 1) =
      cyclicNorm ℚ (n + 1) * embedPermSuccAlgHom ℚ n (eulerianIdempotent n (p - 1)) := by
  rw [eulerianIdempotent_mul_cyclicNorm hn hp,
    embedPermSuccAlgHom_eulerianIdempotent_mul_cyclicNorm_comm]

end EulerianIdempotents

/-! ### 7. Inversion anti-automorphism and dual Eulerian idempotents -/

section InversionDuality

variable (R : Type*) [Semiring R] (G : Type*) [Group G]

/-- The group-inversion linear involution `g ↦ g⁻¹` on `MonoidAlgebra R G`. -/
noncomputable def invLinearEquiv : MonoidAlgebra R G ≃ₗ[R] MonoidAlgebra R G where
  toFun := mapDomain (·⁻¹)
  map_add' := mapDomain_add (·⁻¹)
  map_smul' _ _ := by ext g; simp [mapDomain, Finsupp.mapDomain_smul]
  invFun := mapDomain (·⁻¹)
  left_inv x := by
    ext g; simp only [mapDomain, coeff_ofCoeff]
    rw [← Finsupp.mapDomain_comp, show ((·⁻¹ : G → G) ∘ (·⁻¹ : G → G)) = id from funext inv_inv,
      Finsupp.mapDomain_id]
  right_inv x := by
    ext g; simp only [mapDomain, coeff_ofCoeff]
    rw [← Finsupp.mapDomain_comp, show ((·⁻¹ : G → G) ∘ (·⁻¹ : G → G)) = id from funext inv_inv,
      Finsupp.mapDomain_id]

/-- Definitional expansion of `invLinearEquiv`. -/
theorem invLinearEquiv_def (x : MonoidAlgebra R G) :
    invLinearEquiv R G x = mapDomain (·⁻¹) x := rfl

@[simp, grind =] theorem invLinearEquiv_single (g : G) (r : R) :
    invLinearEquiv R G (single g r) = single g⁻¹ r := by simp [invLinearEquiv_def]

@[simp, grind =] theorem coeff_invLinearEquiv (x : MonoidAlgebra R G) (g : G) :
    (invLinearEquiv R G x).coeff g = x.coeff g⁻¹ :=
  Finsupp.mapDomain_equiv_apply (f := Equiv.inv G) x.coeff g

@[simp] theorem invLinearEquiv_symm : (invLinearEquiv R G).symm = invLinearEquiv R G := rfl

@[simp] theorem invLinearEquiv_invLinearEquiv (x : MonoidAlgebra R G) :
    invLinearEquiv R G (invLinearEquiv R G x) = x := (invLinearEquiv R G).left_inv x

@[simp] theorem invLinearEquiv_one : invLinearEquiv R G 1 = 1 := by simp [one_def]

end InversionDuality

section InversionDualityPerm

variable (R : Type*) [Semiring R]

/-- `invLinearEquiv` fixes `cyclicNorm R n`. -/
@[simp] theorem invLinearEquiv_cyclicNorm (n : ℕ) :
    invLinearEquiv R (Equiv.Perm (Fin n)) (cyclicNorm R n) = cyclicNorm R n := by
  rcases n with _ | m
  · simp
  · rw [cyclicNorm_eq_sum_fin, map_sum]
    simp_rw [invLinearEquiv_single, Equiv.Perm.cyclePerm_pow_inv]
    exact Equiv.sum_comp (Equiv.neg (Fin (m + 1)))
      (fun i : Fin (m + 1) ↦ single (Equiv.Perm.cyclePerm (m + 1) ^ i.val) (1 : R))

end InversionDualityPerm

section InversionDualityComm

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, `invLinearEquiv` is an anti-automorphism:
`inv (x * y) = inv y * inv x`. -/
theorem invLinearEquiv_mul {G : Type*} [Group G] (x y : MonoidAlgebra R G) :
    invLinearEquiv R G (x * y) = invLinearEquiv R G y * invLinearEquiv R G x := by
  have hsingle : ∀ (a : G) (r : R) (z : MonoidAlgebra R G),
      invLinearEquiv R G (single a r * z) = invLinearEquiv R G z * single a⁻¹ r := fun a r z ↦ by
    induction z using MonoidAlgebra.induction with
    | zero => simp
    | single_add b s z _ _ ih =>
      rw [mul_add, map_add, map_add, add_mul, ih, single_mul_single, invLinearEquiv_single,
        invLinearEquiv_single, single_mul_single, mul_inv_rev, mul_comm r s]
  induction x using MonoidAlgebra.induction with
  | zero => simp
  | single_add a r x _ _ ih =>
    rw [add_mul, map_add, map_add, mul_add, ih, hsingle, invLinearEquiv_single]

/-- `invLinearEquiv` commutes with `embedPermSuccAlgHom`. -/
theorem invLinearEquiv_embedPermSuccAlgHom (n : ℕ) (x : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    invLinearEquiv R (Equiv.Perm (Fin (n + 1))) (embedPermSuccAlgHom R n x) =
      embedPermSuccAlgHom R n (invLinearEquiv R (Equiv.Perm (Fin n)) x) := by
  induction x using MonoidAlgebra.induction with
  | zero => simp
  | single_add _ _ _ _ _ ih => simp [map_add, ih]

end InversionDualityComm

section InvEulerianIdempotents

/-- The dual (inversion-conjugate) Eulerian idempotent `invLinearEquiv (eulerianIdempotent n p)`,
weighted by the descent count of `σ⁻¹`. -/
noncomputable def invEulerianIdempotent (n p : ℕ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  invLinearEquiv ℚ (Equiv.Perm (Fin n)) (eulerianIdempotent n p)

/-- Definitional expansion of `invEulerianIdempotent`. -/
theorem invEulerianIdempotent_def (n p : ℕ) :
    invEulerianIdempotent n p = invLinearEquiv ℚ (Equiv.Perm (Fin n)) (eulerianIdempotent n p) :=
  rfl

@[simp] theorem invEulerianIdempotent_zero (n : ℕ) : invEulerianIdempotent n 0 = 0 := by
  simp [invEulerianIdempotent_def]

/-- For `n < p`, `invEulerianIdempotent n p = 0`. -/
theorem invEulerianIdempotent_eq_zero_of_gt {n p : ℕ} (hp : n < p) :
    invEulerianIdempotent n p = 0 := by
  simp [invEulerianIdempotent_def, eulerianIdempotent_eq_zero_of_gt hp]

@[simp] theorem invEulerianIdempotent_one_one : invEulerianIdempotent 1 1 = 1 := by
  simp [invEulerianIdempotent_def]

/-- Partition of unity for `invEulerianIdempotent`: `∑_{p=1}^n ẽ_n^{(p)} = 1` for `n ≥ 1`. -/
theorem sum_invEulerianIdempotent_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.Icc 1 n, invEulerianIdempotent n p = 1 := by
  simp_rw [invEulerianIdempotent_def]
  rw [← map_sum, sum_eulerianIdempotent_eq_one hn, invLinearEquiv_one]

/-- Dual intertwining identity (left-norm form):
`N_{n+1} * ẽ_{n+1}^{(p)} = N_{n+1} * ι(ẽ_n^{(p-1)})`. -/
theorem cyclicNorm_mul_invEulerianIdempotent {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    cyclicNorm ℚ (n + 1) * invEulerianIdempotent (n + 1) p =
      cyclicNorm ℚ (n + 1) * embedPermSuccAlgHom ℚ n (invEulerianIdempotent n (p - 1)) := by
  have h := congrArg (invLinearEquiv ℚ (Equiv.Perm (Fin (n + 1))))
    (eulerianIdempotent_mul_cyclicNorm hn hp)
  rwa [invLinearEquiv_mul, invLinearEquiv_mul, invLinearEquiv_cyclicNorm,
    invLinearEquiv_embedPermSuccAlgHom] at h

/-- Dual intertwining identity (cross-sided form):
`N_{n+1} * ẽ_{n+1}^{(p)} = ι(ẽ_n^{(p-1)}) * N_{n+1}`. -/
theorem cyclicNorm_mul_invEulerianIdempotent_eq_mul_cyclicNorm {n p : ℕ} (hn : 1 ≤ n)
    (hp : 1 ≤ p) :
    cyclicNorm ℚ (n + 1) * invEulerianIdempotent (n + 1) p =
      embedPermSuccAlgHom ℚ n (invEulerianIdempotent n (p - 1)) * cyclicNorm ℚ (n + 1) := by
  have h := congrArg (invLinearEquiv ℚ (Equiv.Perm (Fin (n + 1))))
    (eulerianIdempotent_mul_cyclicNorm_eq_cyclicNorm_mul hn hp)
  rwa [invLinearEquiv_mul, invLinearEquiv_mul, invLinearEquiv_cyclicNorm,
    invLinearEquiv_embedPermSuccAlgHom] at h

end InvEulerianIdempotents

/-! ### 8. Explicit small-`n` computations and non-vacuity witnesses -/

section SmallComputations

private lemma worpitzkyCoeff_two :
    worpitzkyCoeff 2 1 1 = 1 / 2 ∧ worpitzkyCoeff 2 1 2 = -1 / 2 ∧
    worpitzkyCoeff 2 2 1 = 1 / 2 ∧ worpitzkyCoeff 2 2 2 = 1 / 2 := by
  have h1 : worpitzkyPoly 2 1 = (1 / 2 : ℚ) • (Polynomial.X ^ 2 + Polynomial.X) := by
    simp only [worpitzkyPoly_def, Nat.factorial, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, Polynomial.smul_eq_C_mul]; norm_num; ring
  have h2 : worpitzkyPoly 2 2 = (1 / 2 : ℚ) • (Polynomial.X ^ 2 - Polynomial.X) := by
    simp only [worpitzkyPoly_def, Nat.factorial, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, Polynomial.smul_eq_C_mul]; norm_num; ring
  simp only [worpitzkyCoeff_def, h1, h2, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul]; norm_num

private lemma permDescentSlice_two_two :
    Equiv.Perm.permDescentSlice 2 2 = {Equiv.swap (0 : Fin 2) 1} := by
  ext σ
  simp only [Equiv.Perm.mem_permDescentSlice_iff, Finset.mem_singleton]
  have h1 : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
    fin_cases σ
    · left; decide
    · right; decide
  rcases h1 with rfl | rfl
  · exact iff_of_false (by decide) (by decide)
  · rw [Equiv.Perm.descentCount_succ_eq_card_filter]; decide

/-- Explicit formula `e_2^{(1)} = (1/2) • (1 - swap 0 1)` in `ℚ[S_2]`. -/
theorem eulerianIdempotent_two_one :
    eulerianIdempotent 2 1 =
      (1 / 2 : ℚ) • (1 - single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ)) := by
  have h2 := worpitzkyCoeff_two
  rw [eulerianIdempotent_def, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide), descentSum_one_eq_one, descentSum_def,
    permDescentSlice_two_two, Finset.sum_singleton, h2.1, h2.2.1, smul_sub,
    show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by norm_num, neg_smul, sub_eq_add_neg]

/-- Explicit formula `e_2^{(2)} = (1/2) • (1 + swap 0 1)` in `ℚ[S_2]`. -/
theorem eulerianIdempotent_two_two :
    eulerianIdempotent 2 2 =
      (1 / 2 : ℚ) • (1 + single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ)) := by
  have h2 := worpitzkyCoeff_two
  rw [eulerianIdempotent_def, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide), descentSum_one_eq_one, descentSum_def,
    permDescentSlice_two_two, Finset.sum_singleton, h2.2.2.1, h2.2.2.2, smul_add]

private lemma single_swap_fin2_sq :
    single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ) *
      single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ) = 1 := by
  rw [single_mul_single, Equiv.swap_mul_self, mul_one, ← one_def]

/-- `e_2^{(1)}` is idempotent. -/
theorem eulerianIdempotent_two_one_mul_self :
    eulerianIdempotent 2 1 * eulerianIdempotent 2 1 = eulerianIdempotent 2 1 := by
  rw [eulerianIdempotent_two_one, smul_mul_smul_comm]
  set s := single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ)
  have hsq : (1 - s) * (1 - s) = (2 : ℚ) • (1 - s) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, single_swap_fin2_sq]; ext σ; simp; ring
  rw [hsq, smul_smul]; norm_num

/-- `e_2^{(2)}` is idempotent. -/
theorem eulerianIdempotent_two_two_mul_self :
    eulerianIdempotent 2 2 * eulerianIdempotent 2 2 = eulerianIdempotent 2 2 := by
  rw [eulerianIdempotent_two_two, smul_mul_smul_comm]
  set s := single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ)
  have hsq : (1 + s) * (1 + s) = (2 : ℚ) • (1 + s) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, single_swap_fin2_sq]; ext σ; simp; ring
  rw [hsq, smul_smul]; norm_num

/-- `e_2^{(1)}` and `e_2^{(2)}` are orthogonal (`e₁ * e₂ = 0`). -/
theorem eulerianIdempotent_two_one_mul_two :
    eulerianIdempotent 2 1 * eulerianIdempotent 2 2 = 0 := by
  rw [eulerianIdempotent_two_one, eulerianIdempotent_two_two, smul_mul_smul_comm]
  set s := single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ)
  have hmul : (1 - s) * (1 + s) = 0 := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, single_swap_fin2_sq]; ext σ; simp; ring
  rw [hmul, smul_zero]

/-- `e_2^{(2)}` and `e_2^{(1)}` are orthogonal (`e₂ * e₁ = 0`). -/
theorem eulerianIdempotent_two_two_mul_one :
    eulerianIdempotent 2 2 * eulerianIdempotent 2 1 = 0 := by
  rw [eulerianIdempotent_two_one, eulerianIdempotent_two_two, smul_mul_smul_comm]
  set s := single (Equiv.swap (0 : Fin 2) 1) (1 : ℚ)
  have hmul : (1 + s) * (1 - s) = 0 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, single_swap_fin2_sq]; ext σ; simp
  rw [hmul, smul_zero]

/-- Partition of unity at `n = 2`: `e_2^{(1)} + e_2^{(2)} = 1`. -/
theorem eulerianIdempotent_two_add :
    eulerianIdempotent 2 1 + eulerianIdempotent 2 2 = 1 := by
  have h := sum_eulerianIdempotent_eq_one (n := 2) (by decide)
  rwa [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)] at h

/-- Non-vanishing witness: `e_2^{(1)} ≠ 0`. -/
theorem eulerianIdempotent_two_one_ne_zero : eulerianIdempotent 2 1 ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 2)) ↦ x.coeff 1) h
  rw [eulerianIdempotent_two_one] at hc
  simp [show Equiv.swap (0 : Fin 2) 1 ≠ 1 by decide] at hc

/-- Non-vanishing witness: `e_2^{(2)} ≠ 0`. -/
theorem eulerianIdempotent_two_two_ne_zero : eulerianIdempotent 2 2 ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 2)) ↦ x.coeff 1) h
  rw [eulerianIdempotent_two_two] at hc
  simp [show Equiv.swap (0 : Fin 2) 1 ≠ 1 by decide] at hc

private lemma worpitzkyCoeff_three_vals :
    (worpitzkyCoeff 3 1 1 = 1 / 3 ∧ worpitzkyCoeff 3 1 2 = -1 / 6 ∧ worpitzkyCoeff 3 1 3 = 1 / 3) ∧
    (worpitzkyCoeff 3 2 1 = 1 / 2 ∧ worpitzkyCoeff 3 2 2 = 0 ∧ worpitzkyCoeff 3 2 3 = -1 / 2) ∧
    (worpitzkyCoeff 3 3 1 = 1 / 6 ∧ worpitzkyCoeff 3 3 2 = 1 / 6 ∧
      worpitzkyCoeff 3 3 3 = 1 / 6) := by
  have h1 : worpitzkyPoly 3 1 =
      (1 / 6 : ℚ) • (Polynomial.X ^ 3 + (3 : ℚ) • Polynomial.X ^ 2 + (2 : ℚ) • Polynomial.X) := by
    simp only [worpitzkyPoly_def, Nat.factorial, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, Polynomial.smul_eq_C_mul]; norm_num; simp only [map_ofNat]; ring
  have h2 : worpitzkyPoly 3 2 = (1 / 6 : ℚ) • (Polynomial.X ^ 3 - Polynomial.X) := by
    simp only [worpitzkyPoly_def, Nat.factorial, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, Polynomial.smul_eq_C_mul]; norm_num; ring
  have h3 : worpitzkyPoly 3 3 =
      (1 / 6 : ℚ) • (Polynomial.X ^ 3 - (3 : ℚ) • Polynomial.X ^ 2 + (2 : ℚ) • Polynomial.X) := by
    simp only [worpitzkyPoly_def, Nat.factorial, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, Polynomial.smul_eq_C_mul]; norm_num; simp only [map_ofNat]; ring
  simp only [worpitzkyCoeff_def, h1, h2, h3, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    smul_eq_mul]; norm_num

/-- Explicit expansion of `e_3^{(1)}` in `ℚ[S_3]` in terms of descent sums. -/
theorem eulerianIdempotent_three_one :
    eulerianIdempotent 3 1 =
      (1 / 3 : ℚ) • descentSum ℚ 3 1 + (-1 / 6 : ℚ) • descentSum ℚ 3 2 +
        (1 / 3 : ℚ) • descentSum ℚ 3 3 := by
  have hv := worpitzkyCoeff_three_vals.1
  rw [eulerianIdempotent_def, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), hv.1, hv.2.1, hv.2.2, add_assoc]

/-- Explicit expansion of `e_3^{(2)}` in `ℚ[S_3]` in terms of descent sums. -/
theorem eulerianIdempotent_three_two :
    eulerianIdempotent 3 2 =
      (1 / 2 : ℚ) • descentSum ℚ 3 1 + (-1 / 2 : ℚ) • descentSum ℚ 3 3 := by
  have hv := worpitzkyCoeff_three_vals.2.1
  rw [eulerianIdempotent_def, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), hv.1, hv.2.1, hv.2.2,
    zero_smul, zero_add]

/-- Explicit expansion of `e_3^{(3)}` in `ℚ[S_3]` in terms of descent sums. -/
theorem eulerianIdempotent_three_three :
    eulerianIdempotent 3 3 =
      (1 / 6 : ℚ) • (descentSum ℚ 3 1 + descentSum ℚ 3 2 + descentSum ℚ 3 3) := by
  have hv := worpitzkyCoeff_three_vals.2.2
  rw [eulerianIdempotent_def, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), hv.1, hv.2.1, hv.2.2]
  simp only [smul_add, add_assoc]

/-- Partition of unity at `n = 3`: `e_3^{(1)} + e_3^{(2)} + e_3^{(3)} = 1`. -/
theorem eulerianIdempotent_three_sum :
    eulerianIdempotent 3 1 + eulerianIdempotent 3 2 + eulerianIdempotent 3 3 = 1 := by
  have h := sum_eulerianIdempotent_eq_one (n := 3) (by decide)
  rwa [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), ← add_assoc] at h

/-- Explicit Loday intertwining check at `n = 3, p = 2`. -/
theorem eulerianIdempotent_three_two_mul_cyclicNorm :
    eulerianIdempotent 3 2 * cyclicNorm ℚ 3 =
      embedPermSuccAlgHom ℚ 2 (eulerianIdempotent 2 1) * cyclicNorm ℚ 3 :=
  eulerianIdempotent_mul_cyclicNorm (n := 2) (p := 2) (by decide) (by decide)

/-- Non-vacuity witness showing `e_3^{(2)} * N_3 ≠ 0` in `ℚ[S_3]`. -/
theorem eulerianIdempotent_three_two_mul_cyclicNorm_ne_zero :
    eulerianIdempotent 3 2 * cyclicNorm ℚ 3 ≠ 0 := by
  rw [eulerianIdempotent_three_two_mul_cyclicNorm, eulerianIdempotent_two_one, map_smul, map_sub,
    map_one, embedPermSuccAlgHom_single, smul_mul_assoc, sub_mul, one_mul]
  intro h
  have hc := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ↦ x.coeff 1) h
  rw [coeff_smul_apply, coeff_sub, sub_apply, coeff_zero, zero_apply,
    smul_eq_mul] at hc
  have h1 : (cyclicNorm ℚ 3).coeff 1 = 1 := by
    rw [cyclicNorm_eq_sum_fin, coeff_sum, sum_apply]
    have hval : (∑ i : Fin 3, (single (Equiv.Perm.cyclePerm 3 ^ i.val) (1 : ℚ)).coeff 1) =
        ∑ i : Fin 3, if Equiv.Perm.cyclePerm 3 ^ i.val = 1 then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [coeff_single, Finsupp.single_apply]
        exact if_congr eq_comm rfl rfl
    rw [hval, Fin.sum_univ_three]
    simp [show Equiv.Perm.cyclePerm 3 ≠ 1 by decide,
      show Equiv.Perm.cyclePerm 3 ^ (2 : ℕ) ≠ 1 by decide]
  have h2 : (single (Equiv.Perm.embedPermSucc 2 (Equiv.swap (0 : Fin 2) 1)) (1 : ℚ) *
      cyclicNorm ℚ 3).coeff 1 = 0 := by
    rw [cyclicNorm_eq_sum_fin, Finset.mul_sum, coeff_sum, sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [single_mul_single, mul_one, coeff_single, Finsupp.single_apply, ite_eq_right]
    fin_cases i <;> decide
  rw [h1, h2] at hc; norm_num at hc

end SmallComputations

end MonoidAlgebra
