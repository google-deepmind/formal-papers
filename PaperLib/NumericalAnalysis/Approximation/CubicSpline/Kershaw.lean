module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Kershaw's Alternating Inverse Bounds for Unit-Split Tridiagonal Matrices

This module defines the `m × m` unit-split diagonal-two tridiagonal matrix
`CubicSpline.kershawMatrix lam mu` and develops its diagonal dominance, invertibility, and sharp
entrywise inverse bounds via forward and backward Thomas continued-fraction recurrences:

1. **Matrix definition and row expansion**: `CubicSpline.kershawMatrix`, entry characterizations
   (`kershawMatrix_diag`, `kershawMatrix_superdiag`, `kershawMatrix_subdiag`,
   `kershawMatrix_of_far`), and row-wise matrix-vector action `kershawMatrix_mulVec`.
2. **Diagonal dominance and Varah `ℓ_∞` stability**: uniform unit row diagonal-dominance margin,
   strict row diagonal dominance, unit status and determinant nonvanishing, and the `ℓ_∞` operator
   norm bound `‖A⁻¹ *ᵥ y‖ ≤ ‖y‖`.
3. **Thomas continued-fraction sequences and Kershaw inverse bounds**: forward and backward
   continued-fraction sequences `thomasForward` and `thomasBackward` bounded in `[0, 1 / 2]`,
   diagonal enclosure `1 / 2 ≤ A⁻¹ j j ≤ 2 / 3`, adjacent-row geometric decay and cancellation for
   both `i < j` and `j < i`, weak and strict alternating sign inequalities with exponential decay
   `0 ≤ (-1) ^ (i - j) * A⁻¹ i j ≤ (2 / 3) * 2 ^ (-|i - j|)`, and a `2 × 2` zero-weight
   sharpness witness showing strict positivity can fail when an off-diagonal weight vanishes.

## Main declarations

* `CubicSpline.kershawMatrix`, `CubicSpline.kershawMatrix_def`, `CubicSpline.kershawMatrix_mulVec`
* `CubicSpline.one_le_rowDomMargin_kershawMatrix`,
  `CubicSpline.isStrictlyRowDiagDominant_kershawMatrix`, `CubicSpline.isUnit_kershawMatrix`,
  `CubicSpline.det_kershawMatrix_ne_zero`, `CubicSpline.norm_inv_kershawMatrix_mulVec_le`
* `CubicSpline.thomasForward`, `CubicSpline.thomasBackward`
* `CubicSpline.half_le_inv_kershawMatrix_diag`, `CubicSpline.inv_kershawMatrix_diag_le`,
  `CubicSpline.exists_ratio_inv_kershawMatrix_of_lt`,
  `CubicSpline.abs_inv_kershawMatrix_le_half_succ`,
  `CubicSpline.abs_inv_kershawMatrix_add_succ_le`,
  `CubicSpline.exists_ratio_inv_kershawMatrix_of_gt`,
  `CubicSpline.abs_inv_kershawMatrix_le_half_pred`,
  `CubicSpline.abs_inv_kershawMatrix_pred_add_le`,
  `CubicSpline.inv_kershawMatrix_sign_nonneg`, `CubicSpline.inv_kershawMatrix_sign_le`,
  `CubicSpline.abs_inv_kershawMatrix_le`, `CubicSpline.inv_kershawMatrix_sign_pos`,
  `CubicSpline.exists_inv_kershawMatrix_eq_zero_of_nonneg`

## References

* Antonio Baeza, Dionisio F. Yáñez, *A note on some bounds between cubic spline interpolants
  depending on the boundary conditions: Application to a monotonicity property*,
  arXiv:2402.01324 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CubicSpline

open scoped Matrix

/-! ### Kershaw tridiagonal matrix and row action -/

section MatrixDef

/-- The `m × m` unit-split diagonal-two tridiagonal matrix with diagonal entries `2`,
superdiagonal entries `mu i` at `(i, i + 1)`, and subdiagonal entries `lam i` at `(i, i - 1)`. -/
def kershawMatrix {m : ℕ} (lam mu : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if j.val = i.val + 1 then mu i
    else if i.val = j.val + 1 then lam i
    else 0

/-- Definitional expansion of `CubicSpline.kershawMatrix`. -/
theorem kershawMatrix_def {m : ℕ} (lam mu : Fin m → ℝ) :
    kershawMatrix lam mu = Matrix.of fun i j ↦
      if i = j then 2
      else if j.val = i.val + 1 then mu i
      else if i.val = j.val + 1 then lam i
      else 0 := rfl

/-- Entrywise expansion of `CubicSpline.kershawMatrix`. -/
theorem kershawMatrix_apply {m : ℕ} (lam mu : Fin m → ℝ) (i j : Fin m) :
    kershawMatrix lam mu i j =
      if i = j then 2
      else if j.val = i.val + 1 then mu i
      else if i.val = j.val + 1 then lam i
      else 0 := rfl

/-- Diagonal entries of `CubicSpline.kershawMatrix` equal `2`. -/
@[simp, grind =] theorem kershawMatrix_diag {m : ℕ} (lam mu : Fin m → ℝ) (i : Fin m) :
    kershawMatrix lam mu i i = 2 := by
  simp [kershawMatrix_apply]

/-- Superdiagonal entries `(i, j)` with `j.val = i.val + 1` equal `mu i`. -/
@[simp, grind =] theorem kershawMatrix_superdiag {m : ℕ} (lam mu : Fin m → ℝ) {i j : Fin m}
    (hij : j.val = i.val + 1) : kershawMatrix lam mu i j = mu i := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rw [kershawMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]

/-- Subdiagonal entries `(i, j)` with `i.val = j.val + 1` equal `lam i`. -/
@[simp, grind =] theorem kershawMatrix_subdiag {m : ℕ} (lam mu : Fin m → ℝ) {i j : Fin m}
    (hij : i.val = j.val + 1) : kershawMatrix lam mu i j = lam i := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hsup : j.val ≠ i.val + 1 := by omega
  rw [kershawMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hsup), ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]

/-- Entries of `CubicSpline.kershawMatrix` outside the main, super-, and sub-diagonals are `0`. -/
@[simp, grind =] theorem kershawMatrix_of_far {m : ℕ} (lam mu : Fin m → ℝ) {i j : Fin m}
    (hne : i ≠ j) (hsup : j.val ≠ i.val + 1) (hsub : i.val ≠ j.val + 1) :
    kershawMatrix lam mu i j = 0 := by
  rw [kershawMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hsup), ite_eq_right_iff.mpr (fun h ↦ absurd h hsub)]

private lemma kershawMatrix_eq_split {m : ℕ} (lam mu : Fin m → ℝ) (i j : Fin m) :
    kershawMatrix lam mu i j =
      (if 0 < i.val then
          if j = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ then lam i else 0
        else 0) +
        (if j = i then 2 else 0) +
        (if hi₁ : i.val + 1 < m then if j = ⟨i.val + 1, hi₁⟩ then mu i else 0 else 0) := by
  have ht1 : (if 0 < i.val then
      if j = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ then lam i else 0
      else 0) = if i.val = j.val + 1 then lam i else 0 := by
    by_cases hsub : i.val = j.val + 1
    · have h0 : 0 < i.val := by omega
      have hj : j = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsub))]
      split_ifs; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub h))]
      split_ifs with h0 hj
      · exfalso; have hv := congrArg Fin.val hj; dsimp at hv; omega
      · rfl
      · rfl
  have ht3 : (if hi₁ : i.val + 1 < m then
      if j = ⟨i.val + 1, hi₁⟩ then mu i else 0 else 0) =
      if j.val = i.val + 1 then mu i else 0 := by
    by_cases hsup : j.val = i.val + 1
    · have h1 : i.val + 1 < m := hsup ▸ j.isLt
      have hj : j = ⟨i.val + 1, h1⟩ := Fin.ext hsup
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsup))]
      split_ifs; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsup h))]
      split_ifs with h1 hj
      · exfalso; have hv := congrArg Fin.val hj; dsimp at hv; omega
      · rfl
      · rfl
  rw [ht1, ht3]
  by_cases hij : i = j
  · subst hij
    have hnsup : i.val ≠ i.val + 1 := by omega
    rw [kershawMatrix_diag, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnsup h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnsup h))]
    ring
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
    by_cases hsup : j.val = i.val + 1
    · have hnsub : i.val ≠ j.val + 1 := by omega
      rw [kershawMatrix_superdiag lam mu hsup,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnsub h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsup))]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsup h))]
      by_cases hsub : i.val = j.val + 1
      · rw [kershawMatrix_subdiag lam mu hsub, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsub))]
        ring
      · rw [kershawMatrix_of_far lam mu hij hsup hsub,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub h))]
        ring

/-- Row-wise expansion of `kershawMatrix lam mu *ᵥ x` at row `i : Fin m`. -/
theorem kershawMatrix_mulVec {m : ℕ} (lam mu : Fin m → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    (kershawMatrix lam mu *ᵥ x) i =
      (if 0 < i.val then
          lam i * x ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
        else 0) +
        2 * x i +
        (if hi₁ : i.val + 1 < m then mu i * x ⟨i.val + 1, hi₁⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin m, kershawMatrix lam mu i j * x j =
      (if 0 < i.val then
          if j = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ then
            lam i * x j
          else 0
        else 0) +
        (if j = i then 2 * x j else 0) +
        (if hi₁ : i.val + 1 < m then if j = ⟨i.val + 1, hi₁⟩ then mu i * x j else 0 else 0) :=
    fun j ↦ by rw [kershawMatrix_eq_split]; split_ifs <;> ring
  simp only [hpt, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · split_ifs <;> simp [Finset.sum_ite_eq']
    · rw [Finset.sum_ite_eq']; simp
  · split_ifs <;> simp [Finset.sum_ite_eq']

end MatrixDef

/-! ### Diagonal dominance, invertibility, and Varah `ℓ_∞` stability -/

section DiagDominance

/-- Every row of `kershawMatrix lam mu` has diagonal-dominance margin at least `1` when
`0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1` for all `i`. -/
theorem one_le_rowDomMargin_kershawMatrix {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i : Fin m) : 1 ≤ (kershawMatrix lam mu).rowDomMargin i := by
  have hdiag : ‖kershawMatrix lam mu i i‖ = 2 := by
    rw [kershawMatrix_diag, Real.norm_of_nonneg (by norm_num)]
  have hoff_le : (kershawMatrix lam mu).offDiagRowSum i ≤ lam i + mu i := by
    rw [Matrix.offDiagRowSum_def]
    let f : Fin m → ℝ := fun j ↦
      (if 0 < i.val then
          if j = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ then lam i else 0
        else 0) +
        (if hi₁ : i.val + 1 < m then if j = ⟨i.val + 1, hi₁⟩ then mu i else 0 else 0)
    have hpt : ∀ j ∈ Finset.univ.erase i, ‖kershawMatrix lam mu i j‖ = f j := fun j hj ↦ by
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [kershawMatrix_eq_split, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
      refine Real.norm_of_nonneg (add_nonneg ?_ ?_)
      · split_ifs <;> simp [hlam i]
      · split_ifs <;> simp [hmu i]
    calc
      ∑ j ∈ Finset.univ.erase i, ‖kershawMatrix lam mu i j‖
          = ∑ j ∈ Finset.univ.erase i, f j := Finset.sum_congr rfl hpt
      _ ≤ ∑ j : Fin m, f j := by
        refine Finset.sum_le_univ_sum_of_nonneg fun j ↦ ?_
        dsimp [f]; split_ifs <;> linarith [hlam i, hmu i]
      _ ≤ lam i + mu i := by
        dsimp [f]; rw [Finset.sum_add_distrib]
        gcongr
        · split_ifs <;> simp [Finset.sum_ite_eq', hlam i]
        · split_ifs <;> simp [Finset.sum_ite_eq', hmu i]
  rw [Matrix.rowDomMargin_def, hdiag]; linarith [hsum i]

/-- Under `0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1`, `kershawMatrix lam mu` is strictly
row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_kershawMatrix {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1) :
    (kershawMatrix lam mu).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr
    fun i ↦ zero_lt_one.trans_le (one_le_rowDomMargin_kershawMatrix hlam hmu hsum i)

/-- Under `0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1`, `kershawMatrix lam mu` is a unit in
`Matrix (Fin m) (Fin m) ℝ`. -/
theorem isUnit_kershawMatrix {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1) :
    IsUnit (kershawMatrix lam mu) :=
  Matrix.isUnit_of_pos_le_rowDomMargin one_pos (one_le_rowDomMargin_kershawMatrix hlam hmu hsum)

/-- Under `0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1`, `kershawMatrix lam mu` has nonzero
determinant. -/
theorem det_kershawMatrix_ne_zero {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1) :
    (kershawMatrix lam mu).det ≠ 0 :=
  (isStrictlyRowDiagDominant_kershawMatrix hlam hmu hsum).det_ne_zero

/-- Varah's `ℓ_∞` inverse stability bound: under `0 ≤ lam i`, `0 ≤ mu i`, and
`lam i + mu i = 1`, `‖(kershawMatrix lam mu)⁻¹ *ᵥ y‖ ≤ ‖y‖` for every `y : Fin m → ℝ`. -/
theorem norm_inv_kershawMatrix_mulVec_le {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (y : Fin m → ℝ) : ‖(kershawMatrix lam mu)⁻¹ *ᵥ y‖ ≤ ‖y‖ := by
  simpa only [inv_one, one_mul] using
    Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin one_pos
      (one_le_rowDomMargin_kershawMatrix hlam hmu hsum) y

end DiagDominance

/-! ### Thomas continued-fraction sequences and reversal symmetry -/

section ThomasSequences

/-- Forward Thomas continued-fraction sequence `p_0 = mu 0 / 2` and
`p_i = mu i / (2 - lam i * p_{i - 1})` for `0 < i < m`. -/
noncomputable def thomasForward {m : ℕ} (lam mu : Fin m → ℝ) (i : Fin m) : ℝ :=
  Nat.rec
    (motive := fun k ↦ k < m → ℝ)
    (fun h ↦ mu ⟨0, h⟩ / 2)
    (fun k rec hk ↦ mu ⟨k + 1, hk⟩ / (2 - lam ⟨k + 1, hk⟩ * rec (Nat.lt_of_succ_lt hk)))
    i.val
    i.isLt

/-- Initial value of the forward Thomas sequence:
`thomasForward lam mu ⟨0, hm⟩ = mu ⟨0, hm⟩ / 2`. -/
theorem thomasForward_zero {m : ℕ} (lam mu : Fin m → ℝ) (hm : 0 < m) :
    thomasForward lam mu ⟨0, hm⟩ = mu ⟨0, hm⟩ / 2 := rfl

/-- Recurrence step of the forward Thomas sequence at index `k + 1 < m`. -/
theorem thomasForward_succ {m : ℕ} (lam mu : Fin m → ℝ) {k : ℕ} (hk : k + 1 < m) :
    thomasForward lam mu ⟨k + 1, hk⟩ =
      mu ⟨k + 1, hk⟩ /
        (2 - lam ⟨k + 1, hk⟩ * thomasForward lam mu ⟨k, Nat.lt_of_succ_lt hk⟩) := rfl

private lemma thomasForward_mem_Icc_aux {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1) :
    ∀ k (hk : k < m), thomasForward lam mu ⟨k, hk⟩ ∈ Set.Icc (0 : ℝ) (1 / 2)
  | 0, hk => by
    have hmu0 : 0 ≤ mu ⟨0, hk⟩ := hmu ⟨0, hk⟩
    have hle1 : mu ⟨0, hk⟩ ≤ 1 := by linarith [hlam ⟨0, hk⟩, hsum ⟨0, hk⟩]
    rw [thomasForward_zero]
    exact ⟨by linarith, by linarith⟩
  | k + 1, hk => by
    have ih := thomasForward_mem_Icc_aux hlam hmu hsum k (Nat.lt_of_succ_lt hk)
    have hl : 0 ≤ lam ⟨k + 1, hk⟩ := hlam ⟨k + 1, hk⟩
    have hr : 0 ≤ mu ⟨k + 1, hk⟩ := hmu ⟨k + 1, hk⟩
    have hs : lam ⟨k + 1, hk⟩ + mu ⟨k + 1, hk⟩ = 1 := hsum ⟨k + 1, hk⟩
    set p := thomasForward lam mu ⟨k, Nat.lt_of_succ_lt hk⟩
    set d := 2 - lam ⟨k + 1, hk⟩ * p
    have hprod : lam ⟨k + 1, hk⟩ * p ≤ (1 / 2) * lam ⟨k + 1, hk⟩ := by
      nlinarith [ih.1, ih.2]
    have hd_pos : 3 / 2 ≤ d := by dsimp [d]; linarith
    have hd_double : 2 * mu ⟨k + 1, hk⟩ ≤ d := by dsimp [d]; linarith
    rw [thomasForward_succ]
    refine ⟨div_nonneg hr (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    linarith

/-- Under `0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1`, every entry of `thomasForward lam mu`
lies in `[0, 1 / 2]`. -/
theorem thomasForward_mem_Icc {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i : Fin m) : thomasForward lam mu i ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  thomasForward_mem_Icc_aux hlam hmu hsum i.val i.isLt

/-- Under `0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1`, if `0 < mu i` then
`0 < thomasForward lam mu i`. -/
theorem thomasForward_pos {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i : Fin m} (hmu_i : 0 < mu i) : 0 < thomasForward lam mu i := by
  cases hi : i.val with
  | zero =>
    have hi_eq : i = ⟨0, hi ▸ i.isLt⟩ := Fin.ext hi
    rw [hi_eq, thomasForward_zero, ← hi_eq]; linarith
  | succ k =>
    have hk : k + 1 < m := hi ▸ i.isLt
    have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext hi
    have hprev := thomasForward_mem_Icc hlam hmu hsum ⟨k, Nat.lt_of_succ_lt hk⟩
    have hl : 0 ≤ lam ⟨k + 1, hk⟩ := hlam ⟨k + 1, hk⟩
    have hs : lam ⟨k + 1, hk⟩ + mu ⟨k + 1, hk⟩ = 1 := hsum ⟨k + 1, hk⟩
    have hr : 0 ≤ mu ⟨k + 1, hk⟩ := hmu ⟨k + 1, hk⟩
    have hprod : lam ⟨k + 1, hk⟩ * thomasForward lam mu ⟨k, Nat.lt_of_succ_lt hk⟩ ≤
        (1 / 2) * lam ⟨k + 1, hk⟩ := by nlinarith [hprev.1, hprev.2]
    have hd_pos : 0 < 2 - lam ⟨k + 1, hk⟩ * thomasForward lam mu ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      linarith
    rw [hi_eq, thomasForward_succ]
    refine div_pos ?_ hd_pos; simpa [hi_eq] using hmu_i

/-- Backward Thomas continued-fraction sequence `q_{m - 1} = lam (m - 1) / 2` and
`q_i = lam i / (2 - mu i * q_{i + 1})` for `0 ≤ i < m - 1`, realized via index reversal. -/
noncomputable def thomasBackward {m : ℕ} (lam mu : Fin m → ℝ) (i : Fin m) : ℝ :=
  thomasForward (fun r ↦ mu r.rev) (fun r ↦ lam r.rev) i.rev

/-- Definitional expansion of `CubicSpline.thomasBackward`. -/
theorem thomasBackward_def {m : ℕ} (lam mu : Fin m → ℝ) (i : Fin m) :
    thomasBackward lam mu i = thomasForward (fun r ↦ mu r.rev) (fun r ↦ lam r.rev) i.rev := rfl

/-- Terminal value of the backward Thomas sequence:
`thomasBackward lam mu ⟨m - 1, _⟩ = lam ⟨m - 1, _⟩ / 2`. -/
theorem thomasBackward_last {m : ℕ} (lam mu : Fin m → ℝ) (hm : 0 < m) :
    thomasBackward lam mu ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
      lam ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ / 2 := by
  have hrev0 : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).rev = ⟨0, hm⟩ := by
    apply Fin.ext; simp only [Fin.val_rev]; omega
  have hrev_last : (⟨0, hm⟩ : Fin m).rev = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
    apply Fin.ext; simp only [Fin.val_rev]
  rw [thomasBackward_def, hrev0, thomasForward_zero, hrev_last]

/-- Backward recurrence step of `CubicSpline.thomasBackward` at index `i` with `i + 1 < m`. -/
theorem thomasBackward_lt {m : ℕ} (lam mu : Fin m → ℝ) {i : ℕ} (hi₁ : i + 1 < m) :
    thomasBackward lam mu ⟨i, Nat.lt_of_succ_lt hi₁⟩ =
      lam ⟨i, Nat.lt_of_succ_lt hi₁⟩ /
        (2 - mu ⟨i, Nat.lt_of_succ_lt hi₁⟩ * thomasBackward lam mu ⟨i + 1, hi₁⟩) := by
  let d := m - 1 - (i + 1)
  have hd : d + 1 < m := by dsimp [d]; omega
  have hrev_i : (⟨i, Nat.lt_of_succ_lt hi₁⟩ : Fin m).rev = ⟨d + 1, hd⟩ := by
    apply Fin.ext; simp only [Fin.val_rev, d]; omega
  have hrev_i1 : (⟨i + 1, hi₁⟩ : Fin m).rev = ⟨d, Nat.lt_of_succ_lt hd⟩ := by
    apply Fin.ext; simp only [Fin.val_rev, d]; omega
  have hrev_d1 : (⟨d + 1, hd⟩ : Fin m).rev = ⟨i, Nat.lt_of_succ_lt hi₁⟩ := by
    apply Fin.ext; simp only [Fin.val_rev, d]; omega
  rw [thomasBackward_def, thomasBackward_def, hrev_i, hrev_i1, thomasForward_succ, hrev_d1]

/-- Under `0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1`, every entry of `thomasBackward lam mu`
lies in `[0, 1 / 2]`. -/
theorem thomasBackward_mem_Icc {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i : Fin m) : thomasBackward lam mu i ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  thomasForward_mem_Icc (fun r ↦ hmu r.rev) (fun r ↦ hlam r.rev)
    (fun r ↦ by rw [add_comm]; exact hsum r.rev) i.rev

/-- Under `0 ≤ lam i`, `0 ≤ mu i`, and `lam i + mu i = 1`, if `0 < lam i` then
`0 < thomasBackward lam mu i`. -/
theorem thomasBackward_pos {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i : Fin m} (hlam_i : 0 < lam i) : 0 < thomasBackward lam mu i :=
  thomasForward_pos (fun r ↦ hmu r.rev) (fun r ↦ hlam r.rev)
    (fun r ↦ by rw [add_comm]; exact hsum r.rev) (by simpa using hlam_i)

private lemma kershawMatrix_submatrix_rev {m : ℕ} (lam mu : Fin m → ℝ) :
    (kershawMatrix lam mu).submatrix Fin.revPerm Fin.revPerm =
      kershawMatrix (fun r ↦ mu r.rev) (fun r ↦ lam r.rev) := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.revPerm_apply, kershawMatrix_apply]
  have h1 : i.rev = j.rev ↔ i = j := Fin.rev_inj
  have h2 : j.rev.val = i.rev.val + 1 ↔ i.val = j.val + 1 := by simp only [Fin.val_rev]; omega
  have h3 : i.rev.val = j.rev.val + 1 ↔ j.val = i.val + 1 := by simp only [Fin.val_rev]; omega
  by_cases hij : i = j
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (h1.mpr hij))),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij))]
  · have hij_rev : i.rev ≠ j.rev := mt h1.mp hij
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij_rev h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    by_cases hsup : j.val = i.val + 1
    · have hsub_rev : i.rev.val = j.rev.val + 1 := h3.mpr hsup
      have hsup_rev : j.rev.val ≠ i.rev.val + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsup_rev h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsub_rev)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsup))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsup h))]
      by_cases hsub : i.val = j.val + 1
      · have hsup_rev : j.rev.val = i.rev.val + 1 := h2.mpr hsub
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsup_rev)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsub))]
      · have hsup_rev : j.rev.val ≠ i.rev.val + 1 := mt h2.mp hsub
        have hsub_rev : i.rev.val ≠ j.rev.val + 1 := mt h3.mp hsup
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsup_rev h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub_rev h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub h))]

private lemma inv_kershawMatrix_rev {m : ℕ} (lam mu : Fin m → ℝ) (i j : Fin m) :
    (kershawMatrix lam mu)⁻¹ i j =
      (kershawMatrix (fun r ↦ mu r.rev) (fun r ↦ lam r.rev))⁻¹ i.rev j.rev := by
  have h : (kershawMatrix (fun r ↦ mu r.rev) (fun r ↦ lam r.rev))⁻¹ =
      (kershawMatrix lam mu)⁻¹.submatrix Fin.revPerm Fin.revPerm := by
    rw [← kershawMatrix_submatrix_rev, Matrix.inv_submatrix_equiv]
  have hij := congr_fun (congr_fun h i.rev) j.rev
  simpa [Matrix.submatrix_apply] using hij.symm

end ThomasSequences

/-! ### Kershaw's inverse bounds -/

section KershawBounds

private lemma kershawMatrix_mulVec_inv_col {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i j : Fin m) :
    (kershawMatrix lam mu *ᵥ fun r ↦ (kershawMatrix lam mu)⁻¹ r j) i =
      if i = j then 1 else 0 := by
  have hdet : IsUnit (kershawMatrix lam mu).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kershawMatrix hlam hmu hsum)
  have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv _ hdet) i) j
  rw [Matrix.mulVec, dotProduct]
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

private lemma inv_kershawMatrix_eq_neg_thomasForward_mul {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {j : Fin m} :
    ∀ (i : ℕ) (hi : i < m) (hij : i < j.val),
      (kershawMatrix lam mu)⁻¹ ⟨i, hi⟩ j =
        -thomasForward lam mu ⟨i, hi⟩ *
          (kershawMatrix lam mu)⁻¹ ⟨i + 1, Nat.lt_of_le_of_lt hij j.isLt⟩ j
  | 0, hi, hij => by
    have hrow := kershawMatrix_mulVec_inv_col hlam hmu hsum ⟨0, hi⟩ j
    have hne : (⟨0, hi⟩ : Fin m) ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hi1 : (0 : ℕ) + 1 < m := Nat.lt_of_le_of_lt hij j.isLt
    rw [kershawMatrix_mulVec] at hrow
    simp only [hne, ↓reduceIte, lt_self_iff_false, zero_add, hi1, ↓reduceDIte] at hrow
    rw [thomasForward_zero]; linarith
  | k + 1, hk1, hk1j => by
    have hk : k < m := Nat.lt_of_succ_lt hk1
    have hkj : k < j.val := Nat.lt_of_succ_lt hk1j
    have ih := inv_kershawMatrix_eq_neg_thomasForward_mul hlam hmu hsum k hk hkj
    have hrow := kershawMatrix_mulVec_inv_col hlam hmu hsum ⟨k + 1, hk1⟩ j
    have hne : (⟨k + 1, hk1⟩ : Fin m) ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hk2 : (k + 1) + 1 < m := Nat.lt_of_le_of_lt hk1j j.isLt
    rw [kershawMatrix_mulVec] at hrow
    simp only [hne, ↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel, hk2, ↓reduceDIte] at hrow
    have hmem := thomasForward_mem_Icc hlam hmu hsum ⟨k, hk⟩
    have hl : 0 ≤ lam ⟨k + 1, hk1⟩ := hlam ⟨k + 1, hk1⟩
    have hr : 0 ≤ mu ⟨k + 1, hk1⟩ := hmu ⟨k + 1, hk1⟩
    have hs : lam ⟨k + 1, hk1⟩ + mu ⟨k + 1, hk1⟩ = 1 := hsum ⟨k + 1, hk1⟩
    have hprod : lam ⟨k + 1, hk1⟩ * thomasForward lam mu ⟨k, hk⟩ ≤
        (1 / 2) * lam ⟨k + 1, hk1⟩ := by nlinarith [hmem.1, hmem.2]
    set d := 2 - lam ⟨k + 1, hk1⟩ * thomasForward lam mu ⟨k, hk⟩
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hlin : d * (kershawMatrix lam mu)⁻¹ ⟨k + 1, hk1⟩ j =
        -mu ⟨k + 1, hk1⟩ * (kershawMatrix lam mu)⁻¹ ⟨k + 2, hk2⟩ j := by
      have ih' : (kershawMatrix lam mu)⁻¹ ⟨k, hk⟩ j =
          -thomasForward lam mu ⟨k, hk⟩ * (kershawMatrix lam mu)⁻¹ ⟨k + 1, hk1⟩ j := ih
      dsimp [d]; rw [ih'] at hrow; linarith
    rw [thomasForward_succ]
    have hdiv : (kershawMatrix lam mu)⁻¹ ⟨k + 1, hk1⟩ j =
        (-mu ⟨k + 1, hk1⟩ * (kershawMatrix lam mu)⁻¹ ⟨k + 2, hk2⟩ j) / d :=
      eq_div_of_mul_eq hd_pos.ne' (by simpa [mul_comm] using hlin)
    rw [hdiv]; ring

/-- For `i.val < j.val` (with `hi : i.val + 1 < m`), there exists `p ∈ [0, 1 / 2]` (with `0 < p`
whenever `0 < mu i`) such that `(kershawMatrix lam mu)⁻¹ i j = -p * (kershawMatrix lam mu)⁻¹
⟨i.val + 1, hi⟩ j`. -/
theorem exists_ratio_inv_kershawMatrix_of_lt {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i j : Fin m} (hi : i.val + 1 < m) (hij : i.val < j.val) :
    ∃ p ∈ Set.Icc (0 : ℝ) (1 / 2), (0 < mu i → 0 < p) ∧
      (kershawMatrix lam mu)⁻¹ i j = -p * (kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j :=
  ⟨thomasForward lam mu i, thomasForward_mem_Icc hlam hmu hsum i,
    fun hmu_i ↦ thomasForward_pos hlam hmu hsum hmu_i,
    by simpa using inv_kershawMatrix_eq_neg_thomasForward_mul hlam hmu hsum i.val i.isLt hij⟩

/-- Adjacent-row geometric decay for `i.val < j.val`:
`|(kershawMatrix lam mu)⁻¹ i j| ≤ (1 / 2) * |(kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j|`. -/
theorem abs_inv_kershawMatrix_le_half_succ {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i j : Fin m} (hi : i.val + 1 < m) (hij : i.val < j.val) :
    |(kershawMatrix lam mu)⁻¹ i j| ≤
      (1 / 2) * |(kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j| := by
  obtain ⟨p, hp, _, heq⟩ := exists_ratio_inv_kershawMatrix_of_lt hlam hmu hsum hi hij
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hp.1]
  exact mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)

/-- Adjacent-row cancellation for `i.val < j.val`:
`|(kershawMatrix lam mu)⁻¹ i j + (kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j| ≤
|(kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j|`. -/
theorem abs_inv_kershawMatrix_add_succ_le {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i j : Fin m} (hi : i.val + 1 < m) (hij : i.val < j.val) :
    |(kershawMatrix lam mu)⁻¹ i j + (kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j| ≤
      |(kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j| := by
  obtain ⟨p, hp, _, heq⟩ := exists_ratio_inv_kershawMatrix_of_lt hlam hmu hsum hi hij
  rw [heq, show -p * (kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j +
      (kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j =
      (1 - p) * (kershawMatrix lam mu)⁻¹ ⟨i.val + 1, hi⟩ j by ring,
    abs_mul, abs_of_nonneg (by linarith [hp.1, hp.2])]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hp.1, hp.2])

/-- For `j.val < i.val`, there exists `q ∈ [0, 1 / 2]` (with `0 < q` whenever `0 < lam i`) such
that `(kershawMatrix lam mu)⁻¹ i j = -q * (kershawMatrix lam mu)⁻¹ ⟨i.val - 1, _⟩ j`. -/
theorem exists_ratio_inv_kershawMatrix_of_gt {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i j : Fin m} (hji : j.val < i.val) :
    ∃ q ∈ Set.Icc (0 : ℝ) (1 / 2), (0 < lam i → 0 < q) ∧
      (kershawMatrix lam mu)⁻¹ i j =
        -q * (kershawMatrix lam mu)⁻¹
          ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ j := by
  have hi_rev : i.rev.val + 1 < m := by simp only [Fin.val_rev]; omega
  have hij_rev : i.rev.val < j.rev.val := by simp only [Fin.val_rev]; omega
  obtain ⟨q, hq_mem, hq_pos, heq⟩ := exists_ratio_inv_kershawMatrix_of_lt
    (fun r ↦ hmu r.rev) (fun r ↦ hlam r.rev) (fun r ↦ by rw [add_comm]; exact hsum r.rev)
    hi_rev hij_rev
  have hrev_pred : (⟨i.rev.val + 1, hi_rev⟩ : Fin m) =
      (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ : Fin m).rev := by
    apply Fin.ext; simp only [Fin.val_rev]; omega
  rw [hrev_pred, ← inv_kershawMatrix_rev, ← inv_kershawMatrix_rev] at heq
  refine ⟨q, hq_mem, fun hlam_i ↦ hq_pos (by simpa using hlam_i), heq⟩

/-- Adjacent-row geometric decay for `j.val < i.val`:
`|(kershawMatrix lam mu)⁻¹ i j| ≤ (1 / 2) * |(kershawMatrix lam mu)⁻¹ ⟨i.val - 1, _⟩ j|`. -/
theorem abs_inv_kershawMatrix_le_half_pred {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i j : Fin m} (hji : j.val < i.val) :
    |(kershawMatrix lam mu)⁻¹ i j| ≤
      (1 / 2) * |(kershawMatrix lam mu)⁻¹
        ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ j| := by
  obtain ⟨q, hq, _, heq⟩ := exists_ratio_inv_kershawMatrix_of_gt hlam hmu hsum hji
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hq.1]
  exact mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _)

/-- Adjacent-row cancellation for `j.val < i.val`:
`|(kershawMatrix lam mu)⁻¹ ⟨i.val - 1, _⟩ j + (kershawMatrix lam mu)⁻¹ i j| ≤
|(kershawMatrix lam mu)⁻¹ ⟨i.val - 1, _⟩ j|`. -/
theorem abs_inv_kershawMatrix_pred_add_le {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    {i j : Fin m} (hji : j.val < i.val) :
    |(kershawMatrix lam mu)⁻¹
        ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ j +
        (kershawMatrix lam mu)⁻¹ i j| ≤
      |(kershawMatrix lam mu)⁻¹
        ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ j| := by
  obtain ⟨q, hq, _, heq⟩ := exists_ratio_inv_kershawMatrix_of_gt hlam hmu hsum hji
  set z := (kershawMatrix lam mu)⁻¹
    ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ j
  rw [heq, show z + -q * z = (1 - q) * z by ring,
    abs_mul, abs_of_nonneg (by linarith [hq.1, hq.2])]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hq.1, hq.2])

private lemma inv_kershawMatrix_diag_bounds {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (j : Fin m) :
    (1 : ℝ) / 2 ≤ (kershawMatrix lam mu)⁻¹ j j ∧ (kershawMatrix lam mu)⁻¹ j j ≤ 2 / 3 := by
  have hrow := kershawMatrix_mulVec_inv_col hlam hmu hsum j j
  rw [kershawMatrix_mulVec] at hrow
  simp only [↓reduceIte] at hrow
  have hterm0 : ∃ alpha : ℝ, 0 ≤ alpha ∧ alpha ≤ (1 / 2) * lam j ∧
      (if 0 < j.val then
          lam j * (kershawMatrix lam mu)⁻¹
            ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ j
        else 0) = -alpha * (kershawMatrix lam mu)⁻¹ j j := by
    by_cases hj₀ : 0 < j.val
    · have hi_succ : (j.val - 1) + 1 < m := by omega
      have hij : (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ : Fin m).val <
          j.val := by dsimp; omega
      obtain ⟨p, hp, _, heq⟩ := exists_ratio_inv_kershawMatrix_of_lt hlam hmu hsum hi_succ hij
      have hsucc_eq : (⟨(⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ :
          Fin m).val + 1, hi_succ⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hsucc_eq] at heq
      refine ⟨lam j * p, mul_nonneg (hlam j) hp.1, by nlinarith [hlam j, hp.2], ?_⟩
      simp only [hj₀, ↓reduceIte, heq]; ring
    · refine ⟨0, le_rfl, by nlinarith [hlam j], ?_⟩; simp [hj₀]
  have hterm1 : ∃ beta : ℝ, 0 ≤ beta ∧ beta ≤ (1 / 2) * mu j ∧
      (if hj₁ : j.val + 1 < m then
          mu j * (kershawMatrix lam mu)⁻¹ ⟨j.val + 1, hj₁⟩ j
        else 0) = -beta * (kershawMatrix lam mu)⁻¹ j j := by
    by_cases hj₁ : j.val + 1 < m
    · have hji : j.val < (⟨j.val + 1, hj₁⟩ : Fin m).val := by simp
      obtain ⟨q, hq, _, heq⟩ := exists_ratio_inv_kershawMatrix_of_gt hlam hmu hsum hji
      have hpred_eq : (⟨(⟨j.val + 1, hj₁⟩ : Fin m).val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hj₁⟩ : Fin m) = j := Fin.ext (by simp)
      rw [hpred_eq] at heq
      refine ⟨mu j * q, mul_nonneg (hmu j) hq.1, by nlinarith [hmu j, hq.2], ?_⟩
      simp only [hj₁, ↓reduceDIte, heq]; ring
    · refine ⟨0, le_rfl, by nlinarith [hmu j], ?_⟩; simp [hj₁]
  obtain ⟨alpha, ha0, ha1, h0⟩ := hterm0
  obtain ⟨beta, hb0, hb1, h1⟩ := hterm1
  rw [h0, h1] at hrow
  set d := 2 - alpha - beta
  have hd_eq : d * (kershawMatrix lam mu)⁻¹ j j = 1 := by dsimp [d]; linarith
  have hd_low : 3 / 2 ≤ d := by dsimp [d]; linarith [hsum j]
  have hd_high : d ≤ 2 := by dsimp [d]; linarith
  have hdiag_nonneg : 0 ≤ (kershawMatrix lam mu)⁻¹ j j := by
    by_contra! hneg
    have : d * (kershawMatrix lam mu)⁻¹ j j < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Diagonal lower enclosure `(1 : ℝ) / 2 ≤ (kershawMatrix lam mu)⁻¹ j j`. -/
theorem half_le_inv_kershawMatrix_diag {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (j : Fin m) : (1 : ℝ) / 2 ≤ (kershawMatrix lam mu)⁻¹ j j :=
  (inv_kershawMatrix_diag_bounds hlam hmu hsum j).1

/-- Diagonal upper enclosure `(kershawMatrix lam mu)⁻¹ j j ≤ 2 / 3`. -/
theorem inv_kershawMatrix_diag_le {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (j : Fin m) : (kershawMatrix lam mu)⁻¹ j j ≤ 2 / 3 :=
  (inv_kershawMatrix_diag_bounds hlam hmu hsum j).2

private lemma neg_one_zpow_sub_one (k : ℤ) : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, div_neg, div_one]

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  have hmul : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul, zpow_ofNat]; norm_num
  rw [zpow_neg]; exact (eq_inv_of_mul_eq_one_right hmul).symm

private lemma inv_kershawMatrix_sign_le_of_le {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1) :
    ∀ (d : ℕ) (i j : Fin m), i.val + d = j.val →
      0 ≤ (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j ∧
      (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j ≤
        (2 / 3 : ℝ) * (2 : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℤ)) ∧
      ((∀ r, 0 < mu r) →
        0 < (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j)
  | 0, i, j, hd => by
    have hij : i = j := Fin.ext (by omega)
    subst hij
    have hdiag := inv_kershawMatrix_diag_bounds hlam hmu hsum i
    simp only [sub_self, zpow_zero, one_mul, Int.natAbs_zero, Nat.cast_zero, neg_zero, mul_one]
    exact ⟨by linarith [hdiag.1], hdiag.2, fun _ ↦ by linarith [hdiag.1]⟩
  | d + 1, i, j, hd => by
    have hi : i.val + 1 < m := by omega
    have hij : i.val < j.val := by omega
    let i' : Fin m := ⟨i.val + 1, hi⟩
    have hd' : i'.val + d = j.val := by dsimp [i']; omega
    obtain ⟨hnn', hle', hpos'⟩ := inv_kershawMatrix_sign_le_of_le hlam hmu hsum d i' j hd'
    obtain ⟨p, hp_mem, hp_pos, heq⟩ :=
      exists_ratio_inv_kershawMatrix_of_lt hlam hmu hsum hi hij
    have hexp : (i : ℤ) - (j : ℤ) = ((i' : ℤ) - (j : ℤ)) - 1 := by dsimp [i']; omega
    have hval : (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j =
        p * ((-1 : ℝ) ^ ((i' : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i' j) := by
      rw [hexp, neg_one_zpow_sub_one, heq]; ring
    have habs : ((i : ℤ) - (j : ℤ)).natAbs = ((i' : ℤ) - (j : ℤ)).natAbs + 1 := by
      dsimp [i']; omega
    have hpow : (2 : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℤ)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(((i' : ℤ) - (j : ℤ)).natAbs : ℤ)) := by
      rw [habs, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [hval]; exact mul_nonneg hp_mem.1 hnn'
    · rw [hval, hpow]
      have hmul := mul_le_mul hp_mem.2 hle' hnn' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    · intro hmu_pos; rw [hval]; exact mul_pos (hp_pos (hmu_pos i)) (hpos' hmu_pos)

private lemma inv_kershawMatrix_sign_all {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i j : Fin m) :
    0 ≤ (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j ∧
    (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j ≤
      (2 / 3 : ℝ) * (2 : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℤ)) ∧
    ((∀ r, 0 < lam r) → (∀ r, 0 < mu r) →
      0 < (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j) := by
  by_cases hij : i.val ≤ j.val
  · obtain ⟨h1, h2, h3⟩ :=
      inv_kershawMatrix_sign_le_of_le hlam hmu hsum (j.val - i.val) i j (by omega)
    exact ⟨h1, h2, fun _ hmu_pos ↦ h3 hmu_pos⟩
  · have hji : j.val < i.val := by omega
    have hrev_le : i.rev.val + (j.rev.val - i.rev.val) = j.rev.val := by
      simp only [Fin.val_rev]; omega
    obtain ⟨h1, h2, h3⟩ := inv_kershawMatrix_sign_le_of_le
      (fun r ↦ hmu r.rev) (fun r ↦ hlam r.rev) (fun r ↦ by rw [add_comm]; exact hsum r.rev)
      (j.rev.val - i.rev.val) i.rev j.rev hrev_le
    have hexp : (i.rev : ℤ) - (j.rev : ℤ) = -((i : ℤ) - (j : ℤ)) := by
      simp only [Fin.val_rev]; omega
    rw [hexp, neg_one_zpow_neg, ← inv_kershawMatrix_rev] at h1 h2 h3
    rw [Int.natAbs_neg] at h2
    exact ⟨h1, h2, fun hlam_pos _ ↦ h3 fun r ↦ hlam_pos r.rev⟩

/-- Weak sign alternation: `0 ≤ (-1) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j`. -/
theorem inv_kershawMatrix_sign_nonneg {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i j : Fin m) :
    0 ≤ (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j :=
  (inv_kershawMatrix_sign_all hlam hmu hsum i j).1

/-- Signed exponential decay:
`(-1) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j ≤ (2 / 3) * 2 ^ (-|i - j|)`. -/
theorem inv_kershawMatrix_sign_le {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i j : Fin m) :
    (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j ≤
      (2 / 3) * (2 : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℤ)) :=
  (inv_kershawMatrix_sign_all hlam hmu hsum i j).2.1

/-- Absolute exponential decay:
`|(kershawMatrix lam mu)⁻¹ i j| ≤ (2 / 3) * 2 ^ (-|i - j|)`. -/
theorem abs_inv_kershawMatrix_le {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i j : Fin m) :
    |(kershawMatrix lam mu)⁻¹ i j| ≤
      (2 / 3) * (2 : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℤ)) := by
  have hnn := inv_kershawMatrix_sign_nonneg hlam hmu hsum i j
  have hle := inv_kershawMatrix_sign_le hlam hmu hsum i j
  have hsq : ((-1 : ℝ) ^ ((i : ℤ) - (j : ℤ))) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]; norm_num
  have habs_sgn : |(-1 : ℝ) ^ ((i : ℤ) - (j : ℤ))| = 1 := by
    nlinarith [sq_abs ((-1 : ℝ) ^ ((i : ℤ) - (j : ℤ))),
      abs_nonneg ((-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)))]
  calc
    |(kershawMatrix lam mu)⁻¹ i j|
        = |(-1 : ℝ) ^ ((i : ℤ) - (j : ℤ))| * |(kershawMatrix lam mu)⁻¹ i j| := by
      rw [habs_sgn, one_mul]
    _ = |(-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j| := (abs_mul _ _).symm
    _ = (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j := abs_of_nonneg hnn
    _ ≤ (2 / 3) * (2 : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℤ)) := hle

/-- Strict sign alternation when all off-diagonal weights are strictly positive:
`0 < (-1) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j`. -/
theorem inv_kershawMatrix_sign_pos {m : ℕ} {lam mu : Fin m → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hsum : ∀ i, lam i + mu i = 1)
    (i j : Fin m) :
    0 < (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (kershawMatrix lam mu)⁻¹ i j :=
  (inv_kershawMatrix_sign_all (fun r ↦ (hlam r).le) (fun r ↦ (hmu r).le) hsum i j).2.2
    hlam hmu

/-- Boundary sharpness at zero weight: for `m = 2`, `lam = ![1, 1 / 2]`, and `mu = ![0, 1 / 2]`,
every weight is nonnegative with `lam i + mu i = 1`, yet `(kershawMatrix lam mu)⁻¹ 0 1 = 0`. -/
theorem exists_inv_kershawMatrix_eq_zero_of_nonneg :
    ∃ (lam mu : Fin 2 → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ mu i) ∧ (∀ i, lam i + mu i = 1) ∧
        (kershawMatrix lam mu)⁻¹ 0 1 = 0 := by
  let lam : Fin 2 → ℝ := ![1, 1 / 2]
  let mu : Fin 2 → ℝ := ![0, 1 / 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![-1 / 8, 1 / 2]]
  have hmul : kershawMatrix lam mu * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, kershawMatrix_apply, lam, mu, B]
    norm_num
  have hinv : (kershawMatrix lam mu)⁻¹ = B := Matrix.inv_eq_right_inv hmul
  refine ⟨lam, mu, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [lam]
  · intro i; fin_cases i <;> norm_num [mu]
  · intro i; fin_cases i <;> norm_num [lam, mu]
  · rw [hinv]; simp [B]

end KershawBounds

end CubicSpline
