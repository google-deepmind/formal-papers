module

public import PaperLib.LinearAlgebra.StructuredTensor.HTensor

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Nekrasov Matrices, Nekrasov Tensors, and Nekrasov Z-Tensors

Reusable theory for Nekrasov matrices (`Matrix.IsNekrasovMatrix`), Nekrasov Z-matrices
(`Matrix.IsNekrasovZMatrix`), Nekrasov tensors (`CubicTensor.IsNekrasovTensor`), Nekrasov
Z-tensors (`CubicTensor.IsNekrasovZTensor`), the explicit diagonal scaling transformation `T W` to
weak diagonal dominance, and the rowwise Z-nonnegative decomposition `T = B⁺ + C`.

## Main declarations

* Matrix Nekrasov theory: `Matrix.nekrasovLambda`, `Matrix.IsNekrasovMatrix`,
  `Matrix.IsNekrasovZMatrix`, `Matrix.IsNekrasovMatrix.isHMatrix`,
  `Matrix.IsNekrasovZMatrix.isNonsingularMMatrix`.
* Tensor Nekrasov functionals and classes: `CubicTensor.nekrasovLambda`,
  `CubicTensor.nekrasovLambda_apply`, `CubicTensor.nekrasovLambda_zero`,
  `CubicTensor.nekrasovLambda_nonneg`, `CubicTensor.IsNekrasovTensor`,
  `CubicTensor.IsNekrasovZTensor`, `CubicTensor.IsNormStrictlyDiagDominant.isNekrasovTensor`,
  `CubicTensor.isNekrasovTensor_two_iff_isNekrasovMatrix`,
  `CubicTensor.isNekrasovZTensor_two_iff_isNekrasovZMatrix`.
* Zhang–Bu (2018) and Deb–Das (2022) main theorems:
  `CubicTensor.IsNekrasovTensor.isNonsingularHTensor`,
  `CubicTensor.IsNekrasovTensor.isPTensor_of_even_pos_diag`,
  `CubicTensor.IsNekrasovZTensor.isPTensor`,
  `CubicTensor.IsNekrasovZTensor.nonempty_and_isCompact_tcpSolutionSet`,
  `CubicTensor.nekrasovDiagScale`,
  `CubicTensor.IsNekrasovTensor.isDiagDominant_scaleTail_nekrasovDiagScale`,
  `CubicTensor.IsNekrasovZTensor.isZTensor_scaleTail_nekrasovDiagScale`.
* Rowwise `B⁺ + C` decomposition (`bPlus`, `cNonneg`): `CubicTensor.rowMaxOffDiag`,
  `CubicTensor.bPlus`, `CubicTensor.cNonneg`, `CubicTensor.bPlus_add_cNonneg`,
  `CubicTensor.isZTensor_bPlus`, `CubicTensor.isNonneg_cNonneg`,
  `CubicTensor.IsZTensor.bPlus_eq_self`, `CubicTensor.IsZTensor.cNonneg_eq_zero`,
  `CubicTensor.IsNekrasovTensor.bPlus_isNekrasovZTensor`.
* Concrete non-vacuity and separation witnesses on `Fin 2`.

## References

* R. Deb, A. K. Das, *Complementarity Problem With Nekrasov $Z$ tensor*, arXiv:2212.13444 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### Section 1: Nekrasov matrices and Nekrasov Z-matrices -/

/-- Recursive Nekrasov row functional `Λᵢ(M)` for `M : Matrix (Fin n) (Fin n) R`. -/
noncomputable def nekrasovLambda {n : ℕ} {R : Type*} [Norm R] (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : ℝ :=
  (∑ j : Fin n, if _ : j.val < i.val then
    ‖M i j‖ * (nekrasovLambda M j / ‖M j j‖) else 0) +
  ∑ j : Fin n, if i.val < j.val then ‖M i j‖ else 0
termination_by i.val
decreasing_by exact ‹j.val < i.val›

/-- Exact recurrence equation for `Matrix.nekrasovLambda`. -/
theorem nekrasovLambda_apply {n : ℕ} {R : Type*} [Norm R] (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) :
    M.nekrasovLambda i =
      (∑ j : Fin n, if j.val < i.val then
        ‖M i j‖ * (M.nekrasovLambda j / ‖M j j‖) else 0) +
      ∑ j : Fin n, if i.val < j.val then ‖M i j‖ else 0 := by
  conv_lhs => rw [nekrasovLambda]
  rfl

/-- Definitional expansion of `Matrix.nekrasovLambda`. -/
theorem nekrasovLambda_def {n : ℕ} {R : Type*} [Norm R] (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) :
    M.nekrasovLambda i =
      (∑ j : Fin n, if j.val < i.val then
        ‖M i j‖ * (M.nekrasovLambda j / ‖M j j‖) else 0) +
      ∑ j : Fin n, if i.val < j.val then ‖M i j‖ else 0 :=
  nekrasovLambda_apply M i

/-- At `i = 0`, `M.nekrasovLambda 0` equals `M.offDiagRowSum 0`. -/
theorem nekrasovLambda_zero {n : ℕ} {R : Type*} [Norm R] (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) R) :
    M.nekrasovLambda ⟨0, hn⟩ = M.offDiagRowSum ⟨0, hn⟩ := by
  rw [nekrasovLambda_apply, offDiagRowSum_def]
  have h0 : ∑ j : Fin n, (if j.val < 0 then
      ‖M ⟨0, hn⟩ j‖ * (M.nekrasovLambda j / ‖M j j‖) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h0, zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))
  simp [hpos]

/-- Every Nekrasov matrix functional is nonnegative when norms are nonnegative. -/
theorem nekrasovLambda_nonneg {n : ℕ} {R : Type*} [SeminormedAddCommGroup R]
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) : 0 ≤ M.nekrasovLambda i := by
  suffices h : ∀ k (hk : k < n), 0 ≤ M.nekrasovLambda ⟨k, hk⟩ from h i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [nekrasovLambda_apply]
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
    · split_ifs with hlt
      · exact mul_nonneg (norm_nonneg _) (div_nonneg (ih j.val hlt j.isLt) (norm_nonneg _))
      · exact le_rfl
    · split_ifs <;> positivity

/-- A square matrix `M : Matrix (Fin n) (Fin n) R` is a **Nekrasov matrix** if
`M.nekrasovLambda i < ‖M i i‖` for every `i : Fin n`. -/
def IsNekrasovMatrix {n : ℕ} {R : Type*} [Norm R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i : Fin n, M.nekrasovLambda i < ‖M i i‖

/-- Definitional expansion of `Matrix.IsNekrasovMatrix`. -/
theorem isNekrasovMatrix_def {n : ℕ} {R : Type*} [Norm R] (M : Matrix (Fin n) (Fin n) R) :
    M.IsNekrasovMatrix = (∀ i : Fin n, M.nekrasovLambda i < ‖M i i‖) := rfl

/-- Characterization of `Matrix.IsNekrasovMatrix`. -/
@[simp, grind =] theorem isNekrasovMatrix_iff {n : ℕ} {R : Type*} [Norm R]
    (M : Matrix (Fin n) (Fin n) R) :
    M.IsNekrasovMatrix ↔ ∀ i : Fin n, M.nekrasovLambda i < ‖M i i‖ := Iff.rfl

/-- Diagonal entries of a Nekrasov matrix have strictly positive norm. -/
theorem IsNekrasovMatrix.norm_diag_pos {n : ℕ} {R : Type*} [SeminormedAddCommGroup R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsNekrasovMatrix) (i : Fin n) : 0 < ‖M i i‖ :=
  (M.nekrasovLambda_nonneg i).trans_lt (hM i)

/-- Diagonal entries of a Nekrasov matrix over a normed group are nonzero. -/
theorem IsNekrasovMatrix.diag_ne_zero {n : ℕ} {R : Type*} [NormedAddCommGroup R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsNekrasovMatrix) (i : Fin n) : M i i ≠ 0 :=
  norm_pos_iff.mp (hM.norm_diag_pos i)

/-- A real square matrix `M` is a **Nekrasov Z-matrix** if it is both a Nekrasov matrix and a
Z-matrix. -/
def IsNekrasovZMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsNekrasovMatrix ∧ M.IsZMatrix

/-- Definitional expansion of `Matrix.IsNekrasovZMatrix`. -/
theorem isNekrasovZMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsNekrasovZMatrix = (M.IsNekrasovMatrix ∧ M.IsZMatrix) := rfl

/-- Characterization of `Matrix.IsNekrasovZMatrix`. -/
@[simp, grind =] theorem isNekrasovZMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsNekrasovZMatrix ↔ M.IsNekrasovMatrix ∧ M.IsZMatrix := Iff.rfl

/-- Every Nekrasov Z-matrix is a Nekrasov matrix. -/
theorem IsNekrasovZMatrix.isNekrasovMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsNekrasovZMatrix) : M.IsNekrasovMatrix := hM.1

/-- Every Nekrasov Z-matrix is a Z-matrix. -/
theorem IsNekrasovZMatrix.isZMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsNekrasovZMatrix) : M.IsZMatrix := hM.2

end Matrix

namespace CubicTensor

/-! ### Private analytic and product helpers for Zhang–Bu scaling -/

private lemma rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow hp_pos.ne']
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [Real.zero_rpow hp_pos.ne']
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ (a / (a + b)) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab_pos)
      ((div_le_one hab_pos).mpr (by linarith)) hp1
  have hb_le : b / (a + b) ≤ (b / (a + b)) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab_pos)
      ((div_le_one hab_pos).mpr (by linarith)) hp1
  rw [Real.div_rpow ha hab_pos.le] at ha_le
  rw [Real.div_rpow hb hab_pos.le] at hb_le
  have h1 : (1 : ℝ) ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
    calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab_pos.ne']
      _ ≤ a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := add_le_add ha_le hb_le
      _ = (a ^ p + b ^ p) / (a + b) ^ p := by ring
  exact (one_le_div (Real.rpow_pos_of_pos hab_pos p)).mp h1

private lemma prod_add_sub_prod_le {ι : Type*} (t : Finset ι) {u v : ι → ℝ} {B : ℝ}
    (hu0 : ∀ k ∈ t, 0 ≤ u k) (hu1 : ∀ k ∈ t, u k ≤ 1) (hv0 : ∀ k ∈ t, 0 ≤ v k)
    (hvB : ∀ k ∈ t, v k ≤ B) (hB : 0 ≤ B) :
    ∏ k ∈ t, (u k + v k) - ∏ k ∈ t, u k ≤ (t.card : ℝ) * B * (1 + B) ^ t.card := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have hus0 : ∀ k ∈ s, 0 ≤ u k := fun k hk ↦ hu0 k (Finset.mem_insert_of_mem hk)
    have hus1 : ∀ k ∈ s, u k ≤ 1 := fun k hk ↦ hu1 k (Finset.mem_insert_of_mem hk)
    have hvs0 : ∀ k ∈ s, 0 ≤ v k := fun k hk ↦ hv0 k (Finset.mem_insert_of_mem hk)
    have hvsB : ∀ k ∈ s, v k ≤ B := fun k hk ↦ hvB k (Finset.mem_insert_of_mem hk)
    have ihs := ih hus0 hus1 hvs0 hvsB
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has,
      Nat.cast_add, Nat.cast_one]
    have hua0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have hua1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have hva0 : 0 ≤ v a := hv0 a (Finset.mem_insert_self a s)
    have hvaB : v a ≤ B := hvB a (Finset.mem_insert_self a s)
    have hP_le : ∏ k ∈ s, (u k + v k) ≤ (1 + B) ^ s.card := by
      calc ∏ k ∈ s, (u k + v k) ≤ ∏ _k ∈ s, (1 + B) :=
            Finset.prod_le_prod₀ (fun k hk ↦ add_nonneg (hus0 k hk) (hvs0 k hk))
              fun k hk ↦ add_le_add (hus1 k hk) (hvsB k hk)
        _ = (1 + B) ^ s.card := by simp
    have hP_nn : 0 ≤ ∏ k ∈ s, (u k + v k) :=
      Finset.prod_nonneg fun k hk ↦ add_nonneg (hus0 k hk) (hvs0 k hk)
    have hdiff_nn : 0 ≤ ∏ k ∈ s, (u k + v k) - ∏ k ∈ s, u k := sub_nonneg.mpr
      (Finset.prod_le_prod₀ hus0 fun k hk ↦ le_add_of_nonneg_right (hvs0 k hk))
    have h1B : 1 ≤ 1 + B := by linarith
    have hpow_le : (1 + B) ^ s.card ≤ (1 + B) ^ (s.card + 1) :=
      pow_le_pow_right₀ h1B (Nat.le_succ s.card)
    have ht1 : v a * ∏ k ∈ s, (u k + v k) ≤ B * (1 + B) ^ (s.card + 1) :=
      (mul_le_mul hvaB hP_le hP_nn hB).trans
        (mul_le_mul_of_nonneg_left hpow_le hB)
    have ht2 : u a * (∏ k ∈ s, (u k + v k) - ∏ k ∈ s, u k) ≤
        (s.card : ℝ) * B * (1 + B) ^ (s.card + 1) := by
      have hmul := mul_le_mul hua1 ihs hdiff_nn zero_le_one
      rw [one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (Nat.cast_nonneg _) hB))
    have hid : (u a + v a) * ∏ k ∈ s, (u k + v k) - u a * ∏ k ∈ s, u k =
        v a * ∏ k ∈ s, (u k + v k) + u a * (∏ k ∈ s, (u k + v k) - ∏ k ∈ s, u k) := by ring
    rw [hid]
    linarith [show B * (1 + B) ^ (s.card + 1) + (s.card : ℝ) * B * (1 + B) ^ (s.card + 1) =
      ((s.card : ℝ) + 1) * B * (1 + B) ^ (s.card + 1) by ring]

/-! ### Section 2: Nekrasov tensors and Nekrasov Z-tensors -/

section TensorDefsNorm
variable {m n : ℕ} {R : Type*} [Norm R]

/-- Recursive Nekrasov row functional `Λᵢ(A)` for a cubic tensor `A : CubicTensor m n R`. -/
noncomputable def nekrasovLambda (A : CubicTensor m n R) (i : Fin n) : ℝ :=
  if hm : 0 < m then
    ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
        if ∀ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (idx s).val < i.val then
          ‖A idx‖ * ∏ s : Fin m,
            if _ : s ≠ ⟨0, hm⟩ ∧ (idx s).val < i.val then
              (nekrasovLambda A (idx s) /
                ‖A (fun _ ↦ idx s)‖) ^ ((1 : ℝ) / ((m : ℝ) - 1))
            else 1
        else ‖A idx‖
      else 0
  else 0
termination_by i.val
decreasing_by exact ‹s ≠ ⟨0, hm⟩ ∧ (idx s).val < i.val›.2

/-- Exact recurrence formula for `CubicTensor.nekrasovLambda` when `0 < m`. -/
theorem nekrasovLambda_apply (hm : 0 < m) (A : CubicTensor m n R) (i : Fin n) :
    A.nekrasovLambda i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
        if ∀ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (idx s).val < i.val then
          ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            (A.nekrasovLambda (idx s) /
              ‖A (fun _ ↦ idx s)‖) ^ ((1 : ℝ) / ((m : ℝ) - 1))
        else ‖A idx‖
      else 0 := by
  conv_lhs => rw [nekrasovLambda]
  simp only [hm, ↓reduceDIte]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs with h0 hlt
  · congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceDIte, one_mul]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hsne : s ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp hs).1
    have hslt : (idx s).val < i.val := hlt s hs
    simp [hsne, hslt]
  · rfl
  · rfl

/-- Definitional expansion of `CubicTensor.nekrasovLambda`. -/
theorem nekrasovLambda_def (A : CubicTensor m n R) (i : Fin n) :
    A.nekrasovLambda i = if hm : 0 < m then
      ∑ idx : Fin m → Fin n,
        if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
          if ∀ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (idx s).val < i.val then
            ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
              (A.nekrasovLambda (idx s) /
                ‖A (fun _ ↦ idx s)‖) ^ ((1 : ℝ) / ((m : ℝ) - 1))
          else ‖A idx‖
        else 0
    else 0 := by
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]; exact nekrasovLambda_apply hm A i
  · conv_lhs => rw [nekrasovLambda]
    simp [hm]

/-- At `m = 0`, `A.nekrasovLambda i` is `0`. -/
@[simp] theorem nekrasovLambda_zero_order (A : CubicTensor 0 n R) (i : Fin n) :
    A.nekrasovLambda i = 0 := by
  rw [nekrasovLambda_def]; simp

/-- At `i = 0` (`2 ≤ m`), `A.nekrasovLambda 0` equals `A.offDiagRowNormSum 0`. -/
theorem nekrasovLambda_zero (hm : 2 ≤ m) (hn : 0 < n) (A : CubicTensor m n R) :
    A.nekrasovLambda ⟨0, hn⟩ = A.offDiagRowNormSum ⟨0, hn⟩ := by
  have hpos : 0 < m := by omega
  rw [nekrasovLambda_apply hpos, offDiagRowNormSum_apply_of_pos hpos]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs with h0 hlt
  · exfalso
    have h1 : (⟨1, hm⟩ : Fin m) ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m) :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.one_ne_zero, Finset.mem_univ _⟩
    exact Nat.not_lt_zero _ (hlt ⟨1, hm⟩ h1)
  · rfl
  · rfl

/-- A cubic tensor `A : CubicTensor m n R` is a **Nekrasov tensor** if
`A.nekrasovLambda i < ‖A (fun _ ↦ i)‖` for every `i : Fin n`. -/
def IsNekrasovTensor (A : CubicTensor m n R) : Prop :=
  ∀ i : Fin n, A.nekrasovLambda i < ‖A (fun _ ↦ i)‖

/-- Definitional expansion of `CubicTensor.IsNekrasovTensor`. -/
theorem isNekrasovTensor_def (A : CubicTensor m n R) :
    A.IsNekrasovTensor = (∀ i : Fin n, A.nekrasovLambda i < ‖A (fun _ ↦ i)‖) := rfl

/-- Characterization of `CubicTensor.IsNekrasovTensor`. -/
@[simp, grind =] theorem isNekrasovTensor_iff (A : CubicTensor m n R) :
    A.IsNekrasovTensor ↔ ∀ i : Fin n, A.nekrasovLambda i < ‖A (fun _ ↦ i)‖ := Iff.rfl

end TensorDefsNorm

section TensorDefsSeminormed
variable {m n : ℕ} {R : Type*} [SeminormedAddCommGroup R]

/-- Nonnegativity of `A.nekrasovLambda i` under `[SeminormedAddCommGroup R]`. -/
theorem nekrasovLambda_nonneg (A : CubicTensor m n R) (i : Fin n) :
    0 ≤ A.nekrasovLambda i := by
  by_cases hm : 0 < m
  · suffices h : ∀ k (hk : k < n), 0 ≤ A.nekrasovLambda ⟨k, hk⟩ from h i.val i.isLt
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [nekrasovLambda_apply hm]
      refine Finset.sum_nonneg fun idx _ ↦ ?_
      split_ifs with h0 hlt
      · refine mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun s hs ↦ ?_)
        exact Real.rpow_nonneg (div_nonneg (ih (idx s).val (hlt s hs) (idx s).isLt)
          (norm_nonneg _)) _
      · exact norm_nonneg _
      · exact le_rfl
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- Diagonal entries of a Nekrasov tensor have strictly positive norm. -/
theorem IsNekrasovTensor.norm_diag_pos {A : CubicTensor m n R}
    (hA : A.IsNekrasovTensor) (i : Fin n) : 0 < ‖A (fun _ ↦ i)‖ :=
  (A.nekrasovLambda_nonneg i).trans_lt (hA i)

/-- Every norm strictly diagonally dominant tensor of order `2 ≤ m` is a Nekrasov tensor. -/
theorem IsNormStrictlyDiagDominant.isNekrasovTensor (hm : 2 ≤ m)
    {A : CubicTensor m n R} (hA : A.IsNormStrictlyDiagDominant) : A.IsNekrasovTensor := by
  have hpos : 0 < m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  have hp_pos : 0 < (1 : ℝ) / ((m : ℝ) - 1) := one_div_pos.mpr hm1_pos
  have hle : ∀ k (hk : k < n), A.nekrasovLambda ⟨k, hk⟩ ≤ A.offDiagRowNormSum ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [nekrasovLambda_apply hpos, offDiagRowNormSum_apply_of_pos hpos]
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      split_ifs with h0 hlt
      · refine mul_le_of_le_one_right (norm_nonneg _) ?_
        refine Finset.prod_le_one₀ (fun s _ ↦ Real.rpow_nonneg
          (div_nonneg (A.nekrasovLambda_nonneg _) (norm_nonneg _)) _) fun s hs ↦ ?_
        have hs_lt := hlt s hs
        have hΛ_lt : A.nekrasovLambda (idx s) < ‖A (fun _ ↦ idx s)‖ :=
          (ih (idx s).val hs_lt (idx s).isLt).trans_lt (hA (idx s))
        have hd_pos : 0 < ‖A (fun _ ↦ idx s)‖ := hA.norm_diag_pos (idx s)
        exact Real.rpow_le_one (div_nonneg (A.nekrasovLambda_nonneg _) hd_pos.le)
          ((div_le_one hd_pos).mpr hΛ_lt.le) hp_pos.le
      · exact le_rfl
      · exact le_rfl
  exact fun i ↦ (hle i.val i.isLt).trans_lt (hA i)

/-- Order-2 correspondence: `A.nekrasovLambda i` equals `A.toMatrix.nekrasovLambda i`. -/
theorem nekrasovLambda_two_eq (A : CubicTensor 2 n R) (i : Fin n) :
    A.nekrasovLambda i = A.toMatrix.nekrasovLambda i := by
  suffices h : ∀ k (hk : k < n), A.nekrasovLambda ⟨k, hk⟩ = A.toMatrix.nekrasovLambda ⟨k, hk⟩ from
    h i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let i : Fin n := ⟨k, hk⟩
    rw [nekrasovLambda_apply (by decide : 0 < 2), Matrix.nekrasovLambda_apply]
    let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
      { toFun := fun idx ↦ (idx 0, idx 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun idx ↦ funext fun s ↦ by fin_cases s <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hcond (a b : Fin n) : ((![a, b] : Fin 2 → Fin n) 0 = i ∧ ![a, b] ≠ fun _ ↦ i) ↔
        (a = i ∧ b ≠ i) := by
      constructor
      · rintro ⟨rfl, hne⟩; exact ⟨rfl, fun hb ↦ hne (funext fun s ↦ by fin_cases s <;> simp [hb])⟩
      · rintro ⟨rfl, hne⟩; exact ⟨rfl, fun h ↦ hne (by simpa using congrFun h 1)⟩
    have hsum_eq :
        (∑ a : Fin n, ∑ b : Fin n,
          if e.symm (a, b) 0 = i ∧ e.symm (a, b) ≠ fun _ ↦ i then
            if ∀ s ∈ Finset.univ.erase (0 : Fin 2), (e.symm (a, b) s).val < k then
              ‖A (e.symm (a, b))‖ * ∏ s ∈ Finset.univ.erase (0 : Fin 2),
                (A.nekrasovLambda (e.symm (a, b) s) /
                  ‖A (fun _ ↦ e.symm (a, b) s)‖) ^ ((1 : ℝ) / ((2 : ℝ) - 1))
            else ‖A (e.symm (a, b))‖
          else 0) =
        ∑ j : Fin n, if j ≠ i then
          if j.val < k then ‖A.toMatrix i j‖ * (A.toMatrix.nekrasovLambda j / ‖A.toMatrix j j‖)
          else ‖A.toMatrix i j‖ else 0 := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (if (![i, j] : Fin 2 → Fin n) 0 = i ∧ ![i, j] ≠ fun _ ↦ i then
            if ∀ s ∈ Finset.univ.erase (0 : Fin 2), ((![i, j] : Fin 2 → Fin n) s).val < k then
              ‖A ![i, j]‖ * ∏ s ∈ Finset.univ.erase (0 : Fin 2),
                (A.nekrasovLambda ((![i, j] : Fin 2 → Fin n) s) /
                  ‖A (fun _ ↦ (![i, j] : Fin 2 → Fin n) s)‖) ^ ((1 : ℝ) / ((2 : ℝ) - 1))
            else ‖A ![i, j]‖
          else 0) = _
        simp only [hcond i j, herase, true_and]
        refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
        simp only [Finset.mem_singleton, forall_eq, Matrix.cons_val_one,
          Matrix.cons_val_zero, Finset.prod_singleton, toMatrix_apply]
        refine ite_congr rfl (fun hlt ↦ ?_) (fun _ ↦ rfl)
        have hIH : A.nekrasovLambda j = A.toMatrix.nekrasovLambda j := ih j.val hlt j.isLt
        have hconst : (fun _ : Fin 2 ↦ j) = ![j, j] :=
          funext fun s ↦ by fin_cases s <;> rfl
        rw [show ((1 : ℝ) / ((2 : ℝ) - 1)) = 1 by norm_num, Real.rpow_one, hIH, hconst]
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by
          change (if ![a, b] 0 = i ∧ ![a, b] ≠ fun _ ↦ i then _ else 0) = 0
          simp [ha]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    simp only [h0, Nat.cast_ofNat]
    rw [hsum_eq]
    have hpart : ∀ j : Fin n,
        (if j ≠ i then
          if j.val < k then ‖A.toMatrix i j‖ * (A.toMatrix.nekrasovLambda j / ‖A.toMatrix j j‖)
          else ‖A.toMatrix i j‖ else 0) =
        (if j.val < k then ‖A.toMatrix i j‖ * (A.toMatrix.nekrasovLambda j / ‖A.toMatrix j j‖)
          else 0) +
        (if k < j.val then ‖A.toMatrix i j‖ else 0) := fun j ↦ by
      rcases lt_trichotomy j.val k with hlt | heq | hgt
      · have hne : j ≠ i := Fin.ne_of_val_ne hlt.ne
        simp [hne, hlt, Nat.not_lt_of_gt hlt]
      · have hjeq : j = i := Fin.ext heq
        simp [hjeq, i]
      · have hne : j ≠ i := Fin.ne_of_val_ne hgt.ne'
        simp [hne, Nat.not_lt_of_gt hgt, hgt]
    simp_rw [hpart, Finset.sum_add_distrib]
    rfl

/-- Order-2 correspondence: `A.IsNekrasovTensor` coincides with `A.toMatrix.IsNekrasovMatrix`. -/
theorem isNekrasovTensor_two_iff_isNekrasovMatrix (A : CubicTensor 2 n R) :
    A.IsNekrasovTensor ↔ A.toMatrix.IsNekrasovMatrix := by
  simp only [isNekrasovTensor_iff, Matrix.isNekrasovMatrix_iff, nekrasovLambda_two_eq]
  refine forall_congr' fun i ↦ ?_
  have hconst : (fun _ : Fin 2 ↦ i) = ![i, i] := funext fun s ↦ by fin_cases s <;> rfl
  rw [toMatrix_apply, hconst]

end TensorDefsSeminormed

section TensorDefsNormed
variable {m n : ℕ} {R : Type*} [NormedAddCommGroup R]

/-- Diagonal entries of a Nekrasov tensor over a normed group are nonzero. -/
theorem IsNekrasovTensor.diag_ne_zero {A : CubicTensor m n R}
    (hA : A.IsNekrasovTensor) (i : Fin n) : A (fun _ ↦ i) ≠ 0 :=
  norm_pos_iff.mp (hA.norm_diag_pos i)

/-- Equivalence with the textbook definition stating `A (fun _ ↦ i) ≠ 0` explicitly. -/
theorem isNekrasovTensor_iff_diag_ne_zero (A : CubicTensor m n R) :
    A.IsNekrasovTensor ↔
      (∀ i : Fin n, A (fun _ ↦ i) ≠ 0) ∧ ∀ i : Fin n, A.nekrasovLambda i < ‖A (fun _ ↦ i)‖ :=
  ⟨fun h ↦ ⟨h.diag_ne_zero, h⟩, fun h ↦ h.2⟩

end TensorDefsNormed

section TensorDefsReal
variable {m n : ℕ}

/-- A real cubic tensor `A` is a **Nekrasov Z-tensor** if it is both a Nekrasov tensor and a
Z-tensor. -/
def IsNekrasovZTensor (A : CubicTensor m n ℝ) : Prop :=
  A.IsNekrasovTensor ∧ A.IsZTensor

/-- Definitional expansion of `CubicTensor.IsNekrasovZTensor`. -/
theorem isNekrasovZTensor_def (A : CubicTensor m n ℝ) :
    A.IsNekrasovZTensor = (A.IsNekrasovTensor ∧ A.IsZTensor) := rfl

/-- Characterization of `CubicTensor.IsNekrasovZTensor`. -/
@[simp, grind =] theorem isNekrasovZTensor_iff (A : CubicTensor m n ℝ) :
    A.IsNekrasovZTensor ↔ A.IsNekrasovTensor ∧ A.IsZTensor := Iff.rfl

/-- Every Nekrasov Z-tensor is a Nekrasov tensor. -/
theorem IsNekrasovZTensor.isNekrasovTensor {A : CubicTensor m n ℝ}
    (hA : A.IsNekrasovZTensor) : A.IsNekrasovTensor := hA.1

/-- Every Nekrasov Z-tensor is a Z-tensor. -/
theorem IsNekrasovZTensor.isZTensor {A : CubicTensor m n ℝ}
    (hA : A.IsNekrasovZTensor) : A.IsZTensor := hA.2

/-- Order-2 correspondence: `A.IsNekrasovZTensor` coincides with `A.toMatrix.IsNekrasovZMatrix`.
-/
theorem isNekrasovZTensor_two_iff_isNekrasovZMatrix (A : CubicTensor 2 n ℝ) :
    A.IsNekrasovZTensor ↔ A.toMatrix.IsNekrasovZMatrix := by
  rw [isNekrasovZTensor_iff, Matrix.isNekrasovZMatrix_iff,
    isNekrasovTensor_two_iff_isNekrasovMatrix, isZTensor_two_iff_forall_ne, Matrix.isZMatrix_iff]
  refine and_congr_right fun _ ↦ ?_
  simp [toMatrix_apply]

end TensorDefsReal

/-! ### Section 3: Zhang–Bu (2018) and Deb–Das (2022) main theorems -/

section MainTheorems
variable {m n : ℕ}

/-- Every Nekrasov tensor of order `2 ≤ m` is a nonsingular H-tensor (Zhang–Bu 2018). -/
theorem IsNekrasovTensor.isNonsingularHTensor {R : Type*} [SeminormedAddCommGroup R]
    (hm : 2 ≤ m) {A : CubicTensor m n R} (hA : A.IsNekrasovTensor) : A.IsNonsingularHTensor := by
  rw [isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant hm,
    isQuasiStrictlyDiagDominant_iff_of_pos (by omega)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨finZeroElim, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hpos : 0 < m := by omega
    let p : ℝ := 1 / ((m : ℝ) - 1)
    have hm1_cast : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
    have hp_pos : 0 < p := by positivity
    have hp_le : p ≤ 1 := div_le_one_of_le₀ hm1_cast (by positivity)
    let d : Fin n → ℝ := fun j ↦ ‖A (fun _ ↦ j)‖
    have hd_pos : ∀ j, 0 < d j := fun j ↦ hA.norm_diag_pos j
    let Λ : Fin n → ℝ := A.nekrasovLambda
    have hΛ_nn : ∀ j, 0 ≤ Λ j := A.nekrasovLambda_nonneg
    have hΛ_lt : ∀ j, Λ j < d j := hA
    let δ : Fin n → ℝ → ℝ := fun j ε ↦ ε ^ (m ^ (n - j.val))
    let w : ℝ → Fin n → ℝ := fun ε j ↦ ((Λ j + δ j ε) / d j) ^ p
    have hδ_pos : ∀ {ε : ℝ}, 0 < ε → ∀ j, 0 < δ j ε := fun hε j ↦ pow_pos hε _
    have hδ_lim : ∀ j : Fin n, Tendsto (fun ε : ℝ ↦ δ j ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun j ↦ by
      have hne : m ^ (n - j.val) ≠ 0 := pow_ne_zero _ (by omega)
      simpa [δ, zero_pow hne] using
        ((continuous_pow (m ^ (n - j.val))).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hp_lim : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont := (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp_pos.le)).tendsto
      simpa [Real.zero_rpow hp_pos.ne'] using hcont.mono_left nhdsWithin_le_nhds
    have hev_Ioc : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε h0 h1
      exact ⟨h0, h1.le⟩
    have hev_lt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin n, δ j ε < d j - Λ j :=
      eventually_all.mpr fun j ↦
        (hδ_lim j).eventually (gt_mem_nhds (sub_pos.mpr (hΛ_lt j)))
    let D : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ (d j)⁻¹ ^ p)
    have hD_pos : 0 < D := by
      have h0 : 0 < (d ⟨0, hn⟩)⁻¹ ^ p := Real.rpow_pos_of_pos (inv_pos.mpr (hd_pos _)) p
      exact h0.trans_le (Finset.le_sup' (fun j : Fin n ↦ (d j)⁻¹ ^ p) (Finset.mem_univ ⟨0, hn⟩))
    have hD_ge : ∀ j : Fin n, (d j)⁻¹ ^ p ≤ D := fun j ↦
      Finset.le_sup' (fun j : Fin n ↦ (d j)⁻¹ ^ p) (Finset.mem_univ j)
    let rowBound : Fin n → ℝ := fun i ↦
      ((m - 1 : ℕ) : ℝ) * D * ∑ idx : Fin m → Fin n, ‖A idx‖
    have hrow_lim : ∀ i : Fin n,
        Tendsto (fun ε : ℝ ↦ rowBound i * ε ^ p * (1 + D * ε ^ p) ^ (m - 1))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := fun i ↦ by
      simpa using (tendsto_const_nhds.mul hp_lim).mul
        (((tendsto_const_nhds.add (tendsto_const_nhds.mul hp_lim)).pow (m - 1)))
    have hev_row : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ i : Fin n, rowBound i * ε ^ p * (1 + D * ε ^ p) ^ (m - 1) < 1 :=
      eventually_all.mpr fun i ↦ (hrow_lim i).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨ε, ⟨hε_pos, hε_le⟩, hδ_bound, hrow_bound⟩ :=
      (hev_Ioc.and (hev_lt.and hev_row)).exists
    have hw_pos : ∀ j : Fin n, 0 < w ε j := fun j ↦
      Real.rpow_pos_of_pos (div_pos (add_pos_of_nonneg_of_pos (hΛ_nn j) (hδ_pos hε_pos j))
        (hd_pos j)) p
    have hw_lt_one : ∀ j : Fin n, w ε j < 1 := fun j ↦ by
      refine Real.rpow_lt_one (div_nonneg (add_nonneg (hΛ_nn j) (hδ_pos hε_pos j).le)
        (hd_pos j).le) ((div_lt_one (hd_pos j)).mpr ?_) hp_pos
      linarith [hδ_bound j]
    have hw_pow : ∀ j : Fin n, w ε j ^ (m - 1) = (Λ j + δ j ε) / d j := fun j ↦ by
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
      have harg : 0 < (Λ j + δ j ε) / d j :=
        div_pos (add_pos_of_nonneg_of_pos (hΛ_nn j) (hδ_pos hε_pos j)) (hd_pos j)
      dsimp only [w, p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul harg.le, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one, one_div_mul_cancel hm1_ne, Real.rpow_one]
    refine ⟨w ε, hw_pos, fun i ↦ ?_⟩
    have hdiag_eq : d i * w ε i ^ (m - 1) = Λ i + δ i ε := by
      rw [hw_pow i, mul_div_cancel₀ _ (hd_pos i).ne']
    have hsplit_Λ : Λ i = ∑ idx : Fin m → Fin n,
        if idx ⟨0, hpos⟩ = i ∧ idx ≠ fun _ ↦ i then
          if ∀ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), (idx s).val < i.val then
            ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), (Λ (idx s) / d (idx s)) ^ p
          else ‖A idx‖
        else 0 := nekrasovLambda_apply hpos A i
    have hterm_le : ∀ idx : Fin m → Fin n,
        (if idx ⟨0, hpos⟩ = i ∧ idx ≠ fun _ ↦ i then
          ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), w ε (idx s)
        else 0) -
        (if idx ⟨0, hpos⟩ = i ∧ idx ≠ fun _ ↦ i then
          if ∀ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), (idx s).val < i.val then
            ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), (Λ (idx s) / d (idx s)) ^ p
          else ‖A idx‖
        else 0) ≤
        ‖A idx‖ * ((m - 1 : ℕ) : ℝ) * (D * δ i ε * ε ^ p) * (1 + D * ε ^ p) ^ (m - 1) := by
      intro idx
      by_cases hcond : idx ⟨0, hpos⟩ = i ∧ idx ≠ fun _ ↦ i
      · by_cases hlt : ∀ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), (idx s).val < i.val
        · split_ifs
          let t : Finset (Fin m) := Finset.univ.erase ⟨0, hpos⟩
          have ht_card : t.card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          let u : Fin m → ℝ := fun s ↦ (Λ (idx s) / d (idx s)) ^ p
          let v : Fin m → ℝ := fun s ↦ (δ (idx s) ε / d (idx s)) ^ p
          have hu0 : ∀ s ∈ t, 0 ≤ u s := fun s _ ↦
            Real.rpow_nonneg (div_nonneg (hΛ_nn _) (hd_pos _).le) p
          have hu1 : ∀ s ∈ t, u s ≤ 1 := fun s _ ↦
            Real.rpow_le_one (div_nonneg (hΛ_nn _) (hd_pos _).le)
              ((div_le_one (hd_pos _)).mpr (hΛ_lt _).le) hp_pos.le
          have hv0 : ∀ s ∈ t, 0 ≤ v s := fun s _ ↦
            Real.rpow_nonneg (div_nonneg (hδ_pos hε_pos _).le (hd_pos _).le) p
          have hw_le_uv : ∀ s ∈ t, w ε (idx s) ≤ u s + v s := fun s _ ↦ by
            have hadd : (Λ (idx s) + δ (idx s) ε) / d (idx s) =
                Λ (idx s) / d (idx s) + δ (idx s) ε / d (idx s) := add_div _ _ _
            change ((Λ (idx s) + δ (idx s) ε) / d (idx s)) ^ p ≤ _
            rw [hadd]
            exact rpow_add_le_add_rpow (div_nonneg (hΛ_nn _) (hd_pos _).le)
              (div_nonneg (hδ_pos hε_pos _).le (hd_pos _).le) hp_pos.le hp_le
          have hvB : ∀ s ∈ t, v s ≤ D * δ i ε * ε ^ p := fun s hs ↦ by
            have hslt : (idx s).val < i.val := hlt s hs
            have hnsub : n - i.val + 1 ≤ n - (idx s).val := by have := i.isLt; omega
            have hm_mul : m * m ^ (n - i.val) ≤ m ^ (n - (idx s).val) := by
              calc m * m ^ (n - i.val) = m ^ (n - i.val + 1) := by rw [pow_succ']
                _ ≤ m ^ (n - (idx s).val) := Nat.pow_le_pow_right (by omega) hnsub
            have hexp_le : ((m ^ (n - i.val) : ℕ) : ℝ) + p ≤
                ((m ^ (n - (idx s).val) : ℕ) : ℝ) * p := by
              have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
              rw [← mul_le_mul_iff_left₀ hm_sub]
              have hL : (((m ^ (n - i.val) : ℕ) : ℝ) + p) * ((m : ℝ) - 1) =
                  ((m : ℝ) - 1) * ((m ^ (n - i.val) : ℕ) : ℝ) + 1 := by
                dsimp only [p]; field_simp [hm_sub.ne']
              have hR : (((m ^ (n - (idx s).val) : ℕ) : ℝ) * p) * ((m : ℝ) - 1) =
                  ((m ^ (n - (idx s).val) : ℕ) : ℝ) := by
                dsimp only [p]; field_simp [hm_sub.ne']
              rw [hL, hR]
              have hpow1 : 1 ≤ m ^ (n - i.val) := Nat.one_le_pow _ _ (by omega)
              have hnat : (m - 1) * m ^ (n - i.val) + 1 ≤ m ^ (n - (idx s).val) := by
                have heq : m * m ^ (n - i.val) = (m - 1) * m ^ (n - i.val) + m ^ (n - i.val) := by
                  cases m with | zero => omega | succ m' => simp [add_mul]
                omega
              have hcast : (((m - 1) * m ^ (n - i.val) + 1 : ℕ) : ℝ) ≤
                  ((m ^ (n - (idx s).val) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
              simpa [Nat.cast_sub (by omega : 1 ≤ m)] using hcast
            have hδ_rpow : (δ (idx s) ε) ^ p ≤ δ i ε * ε ^ p := by
              dsimp only [δ]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le,
                ← Real.rpow_natCast ε (m ^ (n - i.val)), ← Real.rpow_add hε_pos]
              exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le hexp_le
            have hdiv_eq : v s = (d (idx s))⁻¹ ^ p * (δ (idx s) ε) ^ p := by
              dsimp only [v]
              rw [div_eq_mul_inv, Real.mul_rpow (hδ_pos hε_pos _).le (inv_pos.mpr (hd_pos _)).le,
                mul_comm]
            rw [hdiv_eq, mul_assoc]
            exact mul_le_mul (hD_ge (idx s)) hδ_rpow (Real.rpow_nonneg (hδ_pos hε_pos _).le p)
              hD_pos.le
          have hB_nn : 0 ≤ D * δ i ε * ε ^ p :=
            mul_nonneg (mul_nonneg hD_pos.le (hδ_pos hε_pos i).le) (Real.rpow_nonneg hε_pos.le p)
          have hprod_le := prod_add_sub_prod_le t hu0 hu1 hv0 hvB hB_nn
          have hprod_w : ∏ s ∈ t, w ε (idx s) ≤ ∏ s ∈ t, (u s + v s) :=
            Finset.prod_le_prod₀ (fun s _ ↦ (hw_pos _).le) hw_le_uv
          have hδi_le : δ i ε ≤ 1 := pow_le_one₀ hε_pos.le hε_le
          have hpowB : (1 + D * δ i ε * ε ^ p) ^ (m - 1) ≤ (1 + D * ε ^ p) ^ (m - 1) := by
            refine pow_le_pow_left₀ (by linarith) ?_ (m - 1)
            nlinarith [mul_nonneg hD_pos.le (Real.rpow_nonneg hε_pos.le p)]
          calc ‖A idx‖ * ∏ s ∈ t, w ε (idx s) - ‖A idx‖ * ∏ s ∈ t, u s
              = ‖A idx‖ * (∏ s ∈ t, w ε (idx s) - ∏ s ∈ t, u s) := by ring
            _ ≤ ‖A idx‖ * (∏ s ∈ t, (u s + v s) - ∏ s ∈ t, u s) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_w _) (norm_nonneg _)
            _ ≤ ‖A idx‖ * ((t.card : ℝ) * (D * δ i ε * ε ^ p) * (1 + D * δ i ε * ε ^ p) ^ t.card) :=
                mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
            _ ≤ ‖A idx‖ *
                  (((m - 1 : ℕ) : ℝ) * (D * δ i ε * ε ^ p) * (1 + D * ε ^ p) ^ (m - 1)) := by
                rw [ht_card]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpowB (mul_nonneg (Nat.cast_nonneg _) hB_nn))
                  (norm_nonneg _)
            _ = ‖A idx‖ * ((m - 1 : ℕ) : ℝ) * (D * δ i ε * ε ^ p) * (1 + D * ε ^ p) ^ (m - 1) := by
                ring
        · split_ifs
          have hprod_le1 : ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), w ε (idx s) ≤ 1 :=
            Finset.prod_le_one₀ (fun s _ ↦ (hw_pos _).le) fun s _ ↦ (hw_lt_one _).le
          have hnonpos : ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), w ε (idx s) -
              ‖A idx‖ ≤ 0 := sub_nonpos.mpr (mul_le_of_le_one_right (norm_nonneg _) hprod_le1)
          refine hnonpos.trans ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg hD_pos.le (hδ_pos hε_pos i).le)
              (Real.rpow_nonneg hε_pos.le p)))
            (pow_nonneg (by positivity) _)
      · split_ifs
        rw [sub_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg hD_pos.le (hδ_pos hε_pos i).le)
            (Real.rpow_nonneg hε_pos.le p)))
          (pow_nonneg (by positivity) _)
    have hsum_sub :
        (∑ idx : Fin m → Fin n,
          if idx ⟨0, hpos⟩ = i ∧ idx ≠ fun _ ↦ i then
            ‖A idx‖ * ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin m), w ε (idx s)
          else 0) - Λ i < δ i ε := by
      rw [hsplit_Λ, ← Finset.sum_sub_distrib]
      calc (∑ idx : Fin m → Fin n, _)
          ≤ ∑ idx : Fin m → Fin n,
              ‖A idx‖ * ((m - 1 : ℕ) : ℝ) * (D * δ i ε * ε ^ p) * (1 + D * ε ^ p) ^ (m - 1) :=
              Finset.sum_le_sum fun idx _ ↦ hterm_le idx
        _ = δ i ε * (rowBound i * ε ^ p * (1 + D * ε ^ p) ^ (m - 1)) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
              dsimp only [rowBound]; ring
        _ < δ i ε * 1 := mul_lt_mul_of_pos_left (hrow_bound i) (hδ_pos hε_pos i)
        _ = δ i ε := mul_one _
    linarith [hdiag_eq]

/-- Every even-order (`2 ≤ m`) Nekrasov tensor with strictly positive diagonal entries is a
P-tensor (generalizing Deb–Das 2022 from Nekrasov Z-tensors to all Nekrasov tensors). -/
theorem IsNekrasovTensor.isPTensor_of_even_pos_diag (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNekrasovTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) :
    A.IsPTensor :=
  (hA.isNonsingularHTensor hm).isPTensor he hm hdiag

/-- Every even-order (`2 ≤ m`) Nekrasov Z-tensor with strictly positive diagonal entries is a
P-tensor (Deb–Das 2022). -/
theorem IsNekrasovZTensor.isPTensor (he : Even m) (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsNekrasovZTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) : A.IsPTensor :=
  hA.isNekrasovTensor.isPTensor_of_even_pos_diag he hm hdiag

/-- Every even-order (`2 ≤ m`) Nekrasov Z-tensor with positive diagonal entries yields a nonempty
compact TCP solution set `Complementarity.tcpSolutionSet A q` for every `q : Fin n → ℝ`. -/
theorem IsNekrasovZTensor.nonempty_and_isCompact_tcpSolutionSet (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNekrasovZTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i))
    (q : Fin n → ℝ) :
    (Complementarity.tcpSolutionSet A q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet A q) :=
  (hA.isPTensor he hm hdiag).nonempty_and_isCompact_tcpSolutionSet hm q

/-- The explicit Deb–Das diagonal scaling vector `wᵢ = (Λᵢ(A) / |A (i, …, i)|)^{1/(m - 1)}`. -/
noncomputable def nekrasovDiagScale {R : Type*} [Norm R] (A : CubicTensor m n R) : Fin n → ℝ :=
  fun i ↦ (A.nekrasovLambda i / ‖A (fun _ ↦ i)‖) ^ ((1 : ℝ) / ((m : ℝ) - 1))

/-- Definitional expansion of `CubicTensor.nekrasovDiagScale`. -/
theorem nekrasovDiagScale_def {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.nekrasovDiagScale =
      fun i ↦ (A.nekrasovLambda i / ‖A (fun _ ↦ i)‖) ^ ((1 : ℝ) / ((m : ℝ) - 1)) := rfl

@[simp, grind =] theorem nekrasovDiagScale_apply {R : Type*} [Norm R] (A : CubicTensor m n R)
    (i : Fin n) :
    A.nekrasovDiagScale i =
      (A.nekrasovLambda i / ‖A (fun _ ↦ i)‖) ^ ((1 : ℝ) / ((m : ℝ) - 1)) := rfl

/-- When `A` is real with nonnegative diagonal entries, `‖A (i, …, i)‖` simplifies to
`A (i, …, i)`. -/
theorem nekrasovDiagScale_apply_of_diag_nonneg {A : CubicTensor m n ℝ}
    (hdiag : ∀ i, 0 ≤ A (fun _ ↦ i)) (i : Fin n) :
    A.nekrasovDiagScale i =
      (A.nekrasovLambda i / A (fun _ ↦ i)) ^ ((1 : ℝ) / ((m : ℝ) - 1)) := by
  rw [nekrasovDiagScale_apply, Real.norm_eq_abs, abs_of_nonneg (hdiag i)]

/-- Nonnegativity of `A.nekrasovDiagScale i`. -/
theorem nekrasovDiagScale_nonneg {R : Type*} [SeminormedAddCommGroup R] (A : CubicTensor m n R)
    (i : Fin n) : 0 ≤ A.nekrasovDiagScale i :=
  Real.rpow_nonneg (div_nonneg (A.nekrasovLambda_nonneg i) (norm_nonneg _)) _

/-- Diagonal entry of `A.scaleTail A.nekrasovDiagScale` equals `A.nekrasovLambda i` when `2 ≤ m`
and `0 < A (fun _ ↦ i)`. -/
theorem scaleTail_nekrasovDiagScale_apply_const (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hdiag : ∀ i, 0 < A (fun _ ↦ i)) (i : Fin n) :
    (A.scaleTail A.nekrasovDiagScale) (fun _ ↦ i) = A.nekrasovLambda i := by
  have hpos : 0 < m := by omega
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  rw [scaleTail_apply_const hpos, nekrasovDiagScale_apply_of_diag_nonneg fun j ↦ (hdiag j).le]
  have hpow : ((A.nekrasovLambda i / A (fun _ ↦ i)) ^ ((1 : ℝ) / ((m : ℝ) - 1))) ^ (m - 1) =
      A.nekrasovLambda i / A (fun _ ↦ i) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (A.nekrasovLambda_nonneg i) (hdiag i).le),
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, one_div_mul_cancel hm1_ne, Real.rpow_one]
  rw [hpow, mul_div_cancel₀ _ (hdiag i).ne']

/-- For any Nekrasov tensor `A` of order `2 ≤ m` with strictly positive diagonal entries,
`A.scaleTail A.nekrasovDiagScale` is weakly diagonally dominant (generalizing Deb–Das 2022). -/
theorem IsNekrasovTensor.isDiagDominant_scaleTail_nekrasovDiagScale (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNekrasovTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) :
    (A.scaleTail A.nekrasovDiagScale).IsDiagDominant := by
  have hpos : 0 < m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  have hp_pos : 0 < (1 : ℝ) / ((m : ℝ) - 1) := one_div_pos.mpr hm1_pos
  rw [isDiagDominant_iff]; intro i
  rw [scaleTail_nekrasovDiagScale_apply_const hm hdiag, offDiagRowAbsSum_scaleTail hpos,
    nekrasovLambda_apply hpos]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  split_ifs with h0 hlt
  · simp only [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg _)
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [abs_of_nonneg (A.nekrasovDiagScale_nonneg _),
      nekrasovDiagScale_apply_of_diag_nonneg (fun j ↦ (hdiag j).le), abs_of_pos (hdiag _)]
  · simp only [Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine Finset.prod_le_one₀ (fun s _ ↦ abs_nonneg _) fun s _ ↦ ?_
    rw [abs_of_nonneg (A.nekrasovDiagScale_nonneg _),
      nekrasovDiagScale_apply_of_diag_nonneg (fun j ↦ (hdiag j).le)]
    exact Real.rpow_le_one (div_nonneg (A.nekrasovLambda_nonneg _) (hdiag _).le)
      ((div_le_one (hdiag _)).mpr (by
        have hlt_norm := (hA (idx s)).le
        rwa [Real.norm_eq_abs, abs_of_pos (hdiag _)] at hlt_norm)) hp_pos.le
  · exact le_rfl

/-- Scaling a Z-tensor by `A.nekrasovDiagScale` preserves the Z-tensor property. -/
theorem IsZTensor.scaleTail_nekrasovDiagScale {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) :
    (A.scaleTail A.nekrasovDiagScale).IsZTensor :=
  isZTensor_scaleTail hZ A.nekrasovDiagScale_nonneg

/-- For any Nekrasov Z-tensor `A` of order `2 ≤ m` with strictly positive diagonal entries,
`A.scaleTail A.nekrasovDiagScale` is a diagonally dominant Z-tensor (Deb–Das 2022). -/
theorem IsNekrasovZTensor.isDiagDominant_and_isZTensor_scaleTail_nekrasovDiagScale (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNekrasovZTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) :
    (A.scaleTail A.nekrasovDiagScale).IsDiagDominant ∧
      (A.scaleTail A.nekrasovDiagScale).IsZTensor :=
  ⟨hA.isNekrasovTensor.isDiagDominant_scaleTail_nekrasovDiagScale hm hdiag,
    hA.isZTensor.scaleTail_nekrasovDiagScale⟩

end MainTheorems

/-! ### Section 4: Rowwise `B⁺ + C` decomposition of real cubic tensors -/

section BPlusDecomposition
variable {m n : ℕ}

/-- The nonnegative maximum off-diagonal entry `rᵢ⁺ = max {0, A idx | idx 0 = i, idx ≠ i⋯i}` of
row `i` of `A : CubicTensor m n ℝ` (zero when `m = 0`). -/
noncomputable def rowMaxOffDiag (A : CubicTensor m n ℝ) (i : Fin n) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨fun _ ↦ i, Finset.mem_univ _⟩
      fun idx : Fin m → Fin n ↦ if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then max 0 (A idx) else 0
  else 0

/-- Definitional expansion of `CubicTensor.rowMaxOffDiag`. -/
theorem rowMaxOffDiag_def (A : CubicTensor m n ℝ) (i : Fin n) :
    A.rowMaxOffDiag i = if hm : 0 < m then
      Finset.univ.sup' ⟨fun _ ↦ i, Finset.mem_univ _⟩
        fun idx : Fin m → Fin n ↦ if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then max 0 (A idx) else 0
    else 0 := rfl

/-- Explicit supremum formula for `rowMaxOffDiag` when `0 < m`. -/
theorem rowMaxOffDiag_apply_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n) :
    A.rowMaxOffDiag i = Finset.univ.sup' ⟨fun _ ↦ i, Finset.mem_univ _⟩
      fun idx : Fin m → Fin n ↦ if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then max 0 (A idx) else 0 := by
  simp only [rowMaxOffDiag_def, hm, ↓reduceDIte]

/-- Every `rowMaxOffDiag A i` is nonnegative. -/
theorem rowMaxOffDiag_nonneg (A : CubicTensor m n ℝ) (i : Fin n) : 0 ≤ A.rowMaxOffDiag i := by
  by_cases hm : 0 < m
  · rw [rowMaxOffDiag_apply_of_pos hm]
    have hmem := Finset.le_sup' (f := fun idx : Fin m → Fin n ↦
        if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then max 0 (A idx) else 0)
      (Finset.mem_univ (fun _ : Fin m ↦ i))
    simpa using hmem
  · simp [rowMaxOffDiag_def, hm]

/-- Every off-diagonal entry in row `i` is bounded above by `A.rowMaxOffDiag i`. -/
theorem le_rowMaxOffDiag_of_ne_const (hm : 0 < m) (A : CubicTensor m n ℝ) {i : Fin n}
    {idx : Fin m → Fin n} (h0 : idx ⟨0, hm⟩ = i) (hne : idx ≠ fun _ ↦ i) :
    A idx ≤ A.rowMaxOffDiag i := by
  rw [rowMaxOffDiag_apply_of_pos hm]
  have hle := Finset.le_sup' (f := fun idx : Fin m → Fin n ↦
      if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then max 0 (A idx) else 0)
    (Finset.mem_univ idx)
  simpa [h0, hne] using (le_max_right 0 (A idx)).trans (by simpa [h0, hne] using hle)

/-- For a Z-tensor, `rowMaxOffDiag A i` vanishes everywhere. -/
theorem IsZTensor.rowMaxOffDiag_eq_zero {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) (i : Fin n) :
    A.rowMaxOffDiag i = 0 := by
  by_cases hm : 0 < m
  · refine le_antisymm ?_ (A.rowMaxOffDiag_nonneg i)
    rw [rowMaxOffDiag_apply_of_pos hm]
    refine Finset.sup'_le _ _ fun idx _ ↦ ?_
    split_ifs with h
    · exact max_le le_rfl (hZ.apply_le_zero_of_ne_const h.1 h.2)
    · exact le_rfl
  · simp [rowMaxOffDiag_def, hm]

/-- The Z-tensor part `B⁺` in the Deb–Das decomposition `A = B⁺ + C`, defined entrywise by
`A idx - A.rowMaxOffDiag (idx 0)` when `0 < m` (and `A` when `m = 0`). -/
noncomputable def bPlus (A : CubicTensor m n ℝ) : CubicTensor m n ℝ :=
  if hm : 0 < m then fun idx ↦ A idx - A.rowMaxOffDiag (idx ⟨0, hm⟩) else A

/-- Definitional expansion of `CubicTensor.bPlus`. -/
theorem bPlus_def (A : CubicTensor m n ℝ) :
    A.bPlus = if hm : 0 < m then fun idx ↦ A idx - A.rowMaxOffDiag (idx ⟨0, hm⟩) else A := rfl

@[simp, grind =] theorem bPlus_apply (hm : 0 < m) (A : CubicTensor m n ℝ) (idx : Fin m → Fin n) :
    A.bPlus idx = A idx - A.rowMaxOffDiag (idx ⟨0, hm⟩) := by
  simp [bPlus_def, hm]

/-- The nonnegative row-constant part `C` in `A = B⁺ + C`, defined by `A.rowMaxOffDiag (idx 0)`
when `0 < m` (and `0` when `m = 0`). -/
noncomputable def cNonneg (A : CubicTensor m n ℝ) : CubicTensor m n ℝ :=
  if hm : 0 < m then fun idx ↦ A.rowMaxOffDiag (idx ⟨0, hm⟩) else (0 : CubicTensor m n ℝ)

/-- Definitional expansion of `CubicTensor.cNonneg`. -/
theorem cNonneg_def (A : CubicTensor m n ℝ) :
    A.cNonneg =
      if hm : 0 < m then fun idx ↦ A.rowMaxOffDiag (idx ⟨0, hm⟩) else (0 : CubicTensor m n ℝ) :=
  rfl

@[simp, grind =] theorem cNonneg_apply (hm : 0 < m) (A : CubicTensor m n ℝ) (idx : Fin m → Fin n) :
    A.cNonneg idx = A.rowMaxOffDiag (idx ⟨0, hm⟩) := by
  simp [cNonneg_def, hm]

/-- Additive decomposition identity `A.bPlus + A.cNonneg = A`. -/
theorem bPlus_add_cNonneg (A : CubicTensor m n ℝ) : A.bPlus + A.cNonneg = A := by
  funext idx; by_cases hm : 0 < m
  · simp [bPlus_apply hm, cNonneg_apply hm]
  · simp [bPlus_def, cNonneg_def, hm]

/-- In the rowwise decomposition `A = A.bPlus + A.cNonneg`, `A.bPlus` is always a Z-tensor
(Deb–Das 2022). -/
theorem isZTensor_bPlus (A : CubicTensor m n ℝ) : A.bPlus.IsZTensor := by
  by_cases hm : 0 < m
  · rw [isZTensor_iff]; intro idx j k hjk
    rw [bPlus_apply hm, sub_nonpos]
    have hne : idx ≠ fun _ ↦ idx ⟨0, hm⟩ := fun h ↦
      hjk ((congrFun h j).trans (congrFun h k).symm)
    exact A.le_rowMaxOffDiag_of_ne_const hm rfl hne
  · have hm0 : m = 0 := by omega
    subst hm0; intro idx ⟨j, _⟩; exact Fin.elim0 j

/-- In the rowwise decomposition `A = A.bPlus + A.cNonneg`, `A.cNonneg` is always entrywise
nonnegative (Deb–Das 2022). -/
theorem isNonneg_cNonneg (A : CubicTensor m n ℝ) : Hypermatrix.IsNonneg A.cNonneg := by
  intro idx; by_cases hm : 0 < m
  · rw [cNonneg_apply hm]; exact A.rowMaxOffDiag_nonneg _
  · simp [cNonneg_def, hm]

/-- For a Z-tensor `A`, `A.bPlus = A`. -/
theorem IsZTensor.bPlus_eq_self {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) : A.bPlus = A := by
  funext idx; by_cases hm : 0 < m
  · simp [bPlus_apply hm, hZ.rowMaxOffDiag_eq_zero]
  · simp [bPlus_def, hm]

/-- For a Z-tensor `A`, `A.cNonneg = 0`. -/
theorem IsZTensor.cNonneg_eq_zero {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) : A.cNonneg = 0 := by
  funext idx; by_cases hm : 0 < m
  · simp [cNonneg_apply hm, hZ.rowMaxOffDiag_eq_zero]
  · simp [cNonneg_def, hm]

/-- If `A.bPlus` is a Nekrasov tensor, then `A.bPlus` is a Nekrasov Z-tensor (Deb–Das 2022). -/
theorem IsNekrasovTensor.bPlus_isNekrasovZTensor {A : CubicTensor m n ℝ}
    (hB : A.bPlus.IsNekrasovTensor) : A.bPlus.IsNekrasovZTensor :=
  ⟨hB, isZTensor_bPlus A⟩

/-- Every Nekrasov Z-tensor `A` satisfies `A.bPlus.IsNekrasovTensor` (with `A.bPlus = A` and
`A.cNonneg = 0`, Deb–Das 2022). -/
theorem IsNekrasovZTensor.bPlus_isNekrasovTensor {A : CubicTensor m n ℝ}
    (hA : A.IsNekrasovZTensor) : A.bPlus.IsNekrasovTensor := by
  rw [hA.isZTensor.bPlus_eq_self]; exact hA.isNekrasovTensor

end BPlusDecomposition

/-! ### Section 5: Concrete non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

private theorem nekrasov_two_example_helper :
    (ofMatrix (Matrix.of ![![(4 : ℝ), -2], ![-3, 2]])).IsNekrasovZTensor ∧
      (ofMatrix (Matrix.of ![![(4 : ℝ), -2], ![-3, 2]])).IsNonsingularHTensor ∧
      (ofMatrix (Matrix.of ![![(4 : ℝ), -2], ![-3, 2]])).IsPTensor ∧
      ¬ (ofMatrix (Matrix.of ![![(4 : ℝ), -2], ![-3, 2]])).IsDiagDominant := by
  let A : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![(4 : ℝ), -2], ![-3, 2]])
  have hZ : A.IsZTensor := by
    rw [isZTensor_two_iff_forall_ne]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hM : A.toMatrix.IsNekrasovMatrix := by
    rw [Matrix.isNekrasovMatrix_iff]
    have h0 : A.toMatrix.nekrasovLambda 0 = 2 := by
      rw [Matrix.nekrasovLambda_apply]
      simp [Fin.sum_univ_two, A]
    have h1 : A.toMatrix.nekrasovLambda 1 = 3 * (2 / 4) := by
      rw [Matrix.nekrasovLambda_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      have h00 : A.toMatrix 0 0 = 4 := rfl
      have h10 : A.toMatrix 1 0 = -3 := rfl
      have hlt01 : (0 : Fin 2).val < (1 : Fin 2).val := by decide
      have hlt11 : ¬ (1 : Fin 2).val < (1 : Fin 2).val := by decide
      have hgt0 : ¬ (1 : Fin 2).val < (0 : Fin 2).val := by decide
      simp only [hlt01, hlt11, hgt0, ↓reduceIte, h0, h00, h10]
      norm_num
    intro i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · rw [h0]; norm_num [A]
    · rw [h1]; norm_num [A]
  have hNek : A.IsNekrasovTensor := (isNekrasovTensor_two_iff_isNekrasovMatrix A).mpr hM
  have hNZ : A.IsNekrasovZTensor := ⟨hNek, hZ⟩
  have hH : A.IsNonsingularHTensor := hNek.isNonsingularHTensor (le_refl 2)
  have hP : A.IsPTensor := hNZ.isPTensor (by decide) (le_refl 2) fun i ↦ by
    fin_cases i <;> simp [A]
  have hnotDD : ¬ A.IsDiagDominant := fun h ↦ by
    have h1 := h 1
    rw [offDiagRowAbsSum_two_eq_offDiagRowSum, toMatrix_ofMatrix, Matrix.offDiagRowSum_def,
      show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton] at h1
    norm_num [A] at h1
  exact ⟨hNZ, hH, hP, hnotDD⟩

/-- Order-2 non-diagonally-dominant Nekrasov Z-tensor `[[4, -2], [-3, 2]]` on `Fin 2`. -/
def nekrasovZNonDDWitness2 : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![4, -2], ![-3, 2]])

/-- Definitional expansion of `CubicTensor.nekrasovZNonDDWitness2`. -/
theorem nekrasovZNonDDWitness2_def :
    nekrasovZNonDDWitness2 = ofMatrix (Matrix.of ![![4, -2], ![-3, 2]]) := rfl

@[simp, grind =] theorem nekrasovZNonDDWitness2_apply (idx : Fin 2 → Fin 2) :
    nekrasovZNonDDWitness2 idx = (![![(4 : ℝ), -2], ![-3, 2]]) (idx 0) (idx 1) := rfl

/-- `nekrasovZNonDDWitness2` is a Nekrasov Z-tensor, nonsingular H-tensor, and P-tensor, yet is
not diagonally dominant (row 1 has `3 > 2`). -/
theorem nekrasovZNonDDWitness2_properties :
    nekrasovZNonDDWitness2.IsNekrasovZTensor ∧ nekrasovZNonDDWitness2.IsNonsingularHTensor ∧
      nekrasovZNonDDWitness2.IsPTensor ∧ ¬ nekrasovZNonDDWitness2.IsDiagDominant :=
  nekrasov_two_example_helper

/-- Strict containment witness: `[[3, 1], [1, 3]]` is not a Z-tensor, yet its `bPlus` part
(`diagonal ![2, 2]`) is a Nekrasov Z-tensor. -/
theorem exists_bPlus_isNekrasovTensor_not_isZTensor :
    ∃ A : CubicTensor 2 2 ℝ, A.bPlus.IsNekrasovTensor ∧ ¬ A.IsZTensor := by
  let A : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![3, 1], ![1, 3]])
  have hnotZ : ¬ A.IsZTensor := fun h ↦ by
    have h01 := h ![0, 1] ⟨0, 1, by decide⟩; norm_num [A] at h01
  have hr : ∀ i : Fin 2, A.rowMaxOffDiag i = 1 := fun i ↦ by
    rw [rowMaxOffDiag_apply_of_pos (by decide : 0 < 2)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
      have hidx : idx = ![idx 0, idx 1] := funext fun s ↦ by fin_cases s <;> rfl
      rw [hidx]
      generalize ha : idx 0 = a; generalize hb : idx 1 = b
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [A, funext_iff, Fin.forall_fin_succ, h01, h10]
    · have hmem : (![i, 1 - i] : Fin 2 → Fin 2) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.le_sup' (f := fun idx : Fin 2 → Fin 2 ↦
          if idx 0 = i ∧ idx ≠ fun _ ↦ i then max 0 (A idx) else 0) hmem
      fin_cases i <;> simp [A, show (![(0 : Fin 2), 1] : Fin 2 → Fin 2) ≠ fun _ ↦ 0 by
          intro h; simpa using congrFun h 1,
        show (![(1 : Fin 2), 0] : Fin 2 → Fin 2) ≠ fun _ ↦ 1 by
          intro h; simpa using congrFun h 1] at hle ⊢ <;> linarith
  have hb : A.bPlus = diagonal (m := 2) ![2, 2] := by
    funext idx; rw [bPlus_apply (by decide : 0 < 2), hr (idx ⟨0, by decide⟩)]
    have hidx : idx = ![idx 0, idx 1] := funext fun s ↦ by fin_cases s <;> rfl
    rw [hidx]
    generalize ha : idx 0 = a; generalize hb' : idx 1 = b
    fin_cases a <;> fin_cases b <;> simp [A, diagonal_apply] <;> norm_num
  have hDD : (diagonal (m := 2) ![(2 : ℝ), 2]).IsNormStrictlyDiagDominant := fun i ↦ by
    rw [offDiagRowNormSum_eq_offDiagRowAbsSum, offDiagRowAbsSum_diagonal,
      diagonal_apply_const (by decide : 0 < 2)]
    fin_cases i <;> norm_num
  exact ⟨A, hb ▸ hDD.isNekrasovTensor (le_refl 2), hnotZ⟩

end Witnesses

end CubicTensor

/-! ### Section 6: Matrix Nekrasov theorem via order-2 bridge -/

namespace Matrix

/-- **Matrix Nekrasov theorem**: every Nekrasov matrix `M : Matrix (Fin n) (Fin n) R` over a
seminormed abelian group is an H-matrix. -/
theorem IsNekrasovMatrix.isHMatrix {n : ℕ} {R : Type*} [SeminormedAddCommGroup R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsNekrasovMatrix) : M.IsHMatrix := by
  have hT : (CubicTensor.ofMatrix M).IsNekrasovTensor := by
    rw [CubicTensor.isNekrasovTensor_two_iff_isNekrasovMatrix, CubicTensor.toMatrix_ofMatrix]
    exact hM
  have hH := hT.isNonsingularHTensor (le_refl 2)
  rw [CubicTensor.isNonsingularHTensor_two_iff_isHMatrix, CubicTensor.toMatrix_ofMatrix] at hH
  exact hH

/-- Every real Nekrasov Z-matrix with nonnegative diagonal entries is a nonsingular M-matrix. -/
theorem IsNekrasovZMatrix.isNonsingularMMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsNekrasovZMatrix) (hdiag : ∀ i, 0 ≤ M i i) :
    M.IsNonsingularMMatrix :=
  (Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hM.isZMatrix hdiag).mp
    hM.isNekrasovMatrix.isHMatrix

end Matrix
