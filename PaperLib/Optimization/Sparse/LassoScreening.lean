/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Sparse.TikhonovLasso

/-!
# KKT Subdifferential Optimality, Screening, and Orthogonal Support Recovery for Weighted Lasso

First-order subdifferential (KKT) optimality, safe zero-feature screening, closed-form
diagonal-Gram soft-thresholding minimizers, and deterministic noisy exact support and sign recovery
for the finite-dimensional weighted Lasso objective
$F_0(z) = \frac{1}{2}\|y - A z\|_2^2 + \sum_{j \in n} w_j |z_j|$ (`Optimization.weightedLassoObj`,
`Optimization.IsWeightedLassoMin`), bridging directly to `Matrix.lassoObjective` /
`Matrix.IsLassoMinimizer` (`PaperLib.Statistics.HighDimensional.SparseRegression`) and
`Real.softThreshold` (`PaperLib.Statistics.HighDimensional.SoftThresholding`).

## Main declarations

* `Optimization.IsWeightedLassoKKT`, `Optimization.isWeightedLassoKKT_def`,
  `Optimization.isWeightedLassoKKT_iff`, `Optimization.isWeightedLassoKKT_iff_sign`,
  `Optimization.isWeightedLassoMin_iff_isWeightedLassoKKT`,
  `Optimization.lassoObjective_eq_mul_weightedLassoObj`,
  `Optimization.card_mul_lassoObjective_eq_weightedLassoObj`,
  `Optimization.isLassoMinimizer_iff_isWeightedLassoMin`,
  `Optimization.isLassoMinimizer_iff_isWeightedLassoKKT`.
* `Optimization.abs_transpose_mulVec_sub_le_of_isWeightedLassoKKT`,
  `Optimization.abs_transpose_mulVec_sub_le_of_isWeightedLassoMin`,
  `Optimization.eq_zero_of_isWeightedLassoMin_of_abs_lt`,
  `Optimization.transpose_mulVec_sub_eq_mul_sign_of_ne_zero`,
  `Optimization.abs_transpose_mulVec_sub_eq_of_ne_zero`, `Optimization.isWeightedLassoMin_zero_iff`,
  `Optimization.eq_zero_of_isLassoMinimizer_of_abs_lt`.
* `Optimization.diagonalGramSoftThreshold`, `Optimization.diagonalGramSoftThreshold_def`,
  `Optimization.diagonalGramSoftThreshold_apply`,
  `Optimization.diagonalGramSoftThreshold_eq_softThreshold_div`,
  `Optimization.diagonalGramSoftThreshold_eq_zero_iff`,
  `Optimization.diagonalGramSoftThreshold_pos_iff`,
  `Optimization.diagonalGramSoftThreshold_neg_iff`,
  `Optimization.diagonalGramSoftThreshold_ne_zero_iff`,
  `Optimization.isWeightedLassoMin_iff_eq_diagonalGramSoftThreshold`,
  `Optimization.isWeightedLassoMin_diagonalGramSoftThreshold`,
  `Optimization.eq_diagonalGramSoftThreshold_of_isWeightedLassoMin`,
  `Optimization.existsUnique_isWeightedLassoMin_of_diagonal_gram`.
* `Optimization.abs_transpose_mulVec_add_le_of_eq_zero`,
  `Optimization.lt_abs_transpose_mulVec_add_of_add_lt`,
  `Optimization.abs_transpose_mulVec_add_lt_of_eq_zero`,
  `Optimization.eq_zero_of_isWeightedLassoMin_add_of_eq_zero`,
  `Optimization.mul_pos_of_isWeightedLassoMin_add_of_lt`,
  `Optimization.ne_zero_of_isWeightedLassoMin_add_of_lt`,
  `Optimization.sign_eq_of_isWeightedLassoMin_add_of_lt`,
  `Optimization.support_eq_and_sign_eq_of_isWeightedLassoMin`,
  `Optimization.existsUnique_isWeightedLassoMin_subset_and_active`,
  `Optimization.existsUnique_isWeightedLassoMin_support_eq`.
* `Optimization.exists_isWeightedLassoMin_support_recovery_fin2`,
  `Optimization.exists_not_isWeightedLassoKKT_fin2`.

## References

* Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan Liu, Hongying Liu, *Learned Interpretable Residual
  Extragradient ISTA for Sparse Coding*, arXiv:2106.11970 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Matrix

namespace Optimization

/-! ### Private scalar helpers -/

private lemma softThreshold_add_eq_self_iff {τ x g : ℝ} (hτ : 0 ≤ τ) :
    Real.softThreshold τ (x + g) = x ↔
      (x = 0 → |g| ≤ τ) ∧ (0 < x → g = τ) ∧ (x < 0 → g = -τ) := by
  constructor
  · intro h
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [hx, zero_add] at h; exact (Real.softThreshold_eq_zero_iff hτ).mp h
    · have hgt : τ < x + g := (Real.softThreshold_pos_iff hτ).mp (h.symm ▸ hx)
      rw [Real.softThreshold_of_ge hτ hgt.le] at h; linarith
    · have hlt : x + g < -τ := (Real.softThreshold_neg_iff hτ).mp (h.symm ▸ hx)
      rw [Real.softThreshold_of_le_neg hτ hlt.le] at h; linarith
  · rintro ⟨hz, hp, hn⟩
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hg := hn hx; rw [Real.softThreshold_of_le_neg hτ (by linarith)]; linarith
    · rw [zero_add]; exact (Real.softThreshold_eq_zero_iff hτ).mpr (hz rfl)
    · have hg := hp hx; rw [Real.softThreshold_of_ge hτ (by linarith)]; linarith

private lemma softThreshold_div_of_nonneg {lam x c : ℝ} (hc : 0 ≤ c) :
    Real.softThreshold (lam / c) (x / c) = Real.softThreshold lam x / c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [Real.softThreshold_def, Real.softThreshold_def, sub_div, ← sub_div, ← neg_div, ← sub_div]
    have hmax : ∀ u : ℝ, max (u / c) 0 = max u 0 / c := fun u ↦ by
      rcases le_total u 0 with hu | hu
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hu hc_pos.le),
          max_eq_right hu, zero_div]
      · rw [max_eq_left (div_nonneg hu hc_pos.le), max_eq_left hu]
    rw [hmax (x - lam), hmax (-x - lam)]

private lemma sign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) : Real.sign a = Real.sign b := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb]
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb]

/-! ### 1. KKT subdifferential optimality and `Matrix.IsLassoMinimizer` bridge -/

section KKTOptimality

variable {m n : Type*} [Fintype m] [Fintype n]

/-- First-order KKT subdifferential optimality predicate for `weightedLassoObj`: at `zHat`, the
residual dual correlation $r = A^\top(y - A \hat{z})$ lies in the coordinatewise subdifferential
$\partial (\sum_j w_j |\cdot|)$ at `zHat`. -/
def IsWeightedLassoKKT (A : Matrix m n ℝ) (y : m → ℝ) (w zHat : n → ℝ) : Prop :=
  ∀ j : n,
    (zHat j = 0 → |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| ≤ w j) ∧
      (0 < zHat j → (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = w j) ∧
      (zHat j < 0 → (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = -w j)

/-- Definitional unfolding of `Optimization.IsWeightedLassoKKT`. -/
theorem isWeightedLassoKKT_def (A : Matrix m n ℝ) (y : m → ℝ) (w zHat : n → ℝ) :
    IsWeightedLassoKKT A y w zHat =
      (∀ j : n,
        (zHat j = 0 → |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| ≤ w j) ∧
          (0 < zHat j → (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = w j) ∧
          (zHat j < 0 → (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = -w j)) := rfl

section
variable {A : Matrix m n ℝ} {y : m → ℝ} {w zHat : n → ℝ}

@[simp, grind =]
theorem isWeightedLassoKKT_iff :
    IsWeightedLassoKKT A y w zHat ↔
      ∀ j : n,
        (zHat j = 0 → |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| ≤ w j) ∧
          (0 < zHat j → (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = w j) ∧
          (zHat j < 0 → (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = -w j) := Iff.rfl

/-- Signed characterization of `IsWeightedLassoKKT`: inactive coordinates satisfy
$|(A^\top(y - A \hat{z}))_j| \le w_j$, while nonzero coordinates satisfy
$(A^\top(y - A \hat{z}))_j = w_j \, \mathrm{sign}(\hat{z}_j)$. -/
theorem isWeightedLassoKKT_iff_sign :
    IsWeightedLassoKKT A y w zHat ↔
      ∀ j : n,
        (zHat j = 0 → |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| ≤ w j) ∧
          (zHat j ≠ 0 → (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = w j * Real.sign (zHat j)) := by
  refine forall_congr' fun j ↦ ⟨fun ⟨h0, hp, hn⟩ ↦ ⟨h0, fun hne ↦ ?_⟩,
    fun ⟨h0, hne⟩ ↦ ⟨h0, fun hp ↦ ?_, fun hn ↦ ?_⟩⟩
  · rcases hne.lt_or_gt with hlt | hgt
    · rw [Real.sign_of_neg hlt, mul_neg_one, hn hlt]
    · rw [Real.sign_of_pos hgt, mul_one, hp hgt]
  · simpa [Real.sign_of_pos hp] using hne hp.ne'
  · simpa [Real.sign_of_neg hn] using hne hn.ne

/-- Exact KKT subdifferential optimality equivalence for `IsWeightedLassoMin`: when $0 \le w_j$ for
all $j$, `zHat` globally minimizes `weightedLassoObj A y w` iff it satisfies
`IsWeightedLassoKKT A y w zHat`. -/
theorem isWeightedLassoMin_iff_isWeightedLassoKKT (hw : ∀ j, 0 ≤ w j) :
    IsWeightedLassoMin A y w zHat ↔ IsWeightedLassoKKT A y w zHat := by
  rw [← isTikhonovWeightedLassoMin_zero_kappa_iff (W := (0 : Matrix (Fin 0) n ℝ)) (d := 0),
    isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq (t := 1) le_rfl hw one_pos,
    tikhonovIstaStep_def, tikhonovSmoothGrad_zero_kappa, one_smul, one_smul, funext_iff]
  have hneg : zHat - Aᵀ *ᵥ (A *ᵥ zHat - y) = zHat + Aᵀ *ᵥ (y - A *ᵥ zHat) := by
    rw [show A *ᵥ zHat - y = -(y - A *ᵥ zHat) by abel, Matrix.mulVec_neg, sub_neg_eq_add]
  rw [hneg]
  exact forall_congr' fun j ↦ by
    simpa only [vecSoftThreshold_apply, Pi.add_apply] using softThreshold_add_eq_self_iff (hw j)
end

/-- Rescaling identity relating `Matrix.lassoObjective` to `Optimization.weightedLassoObj` when the
sample index type $m$ is nonempty. -/
theorem lassoObjective_eq_mul_weightedLassoObj [Nonempty m] (A : Matrix m n ℝ) (y : m → ℝ)
    (lam : ℝ) (z : n → ℝ) :
    PaperLib.Matrix.lassoObjective A y lam z =
      (1 / (Fintype.card m : ℝ)) *
        weightedLassoObj A y (fun _ ↦ (Fintype.card m : ℝ) * lam) z := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PaperLib.Matrix.lassoObjective_def, weightedLassoObj_def, PaperLib.Matrix.vecL2NormSq_def,
    PaperLib.Matrix.vecL1Norm_def]
  simp only [Pi.sub_apply, ← Finset.mul_sum]
  field_simp [hm]

/-- Cleared-denominator identity relating `Matrix.lassoObjective` and
`Optimization.weightedLassoObj` for nonempty sample index type $m$. -/
theorem card_mul_lassoObjective_eq_weightedLassoObj [Nonempty m] (A : Matrix m n ℝ) (y : m → ℝ)
    (lam : ℝ) (z : n → ℝ) :
    (Fintype.card m : ℝ) * PaperLib.Matrix.lassoObjective A y lam z =
      weightedLassoObj A y (fun _ ↦ (Fintype.card m : ℝ) * lam) z := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [lassoObjective_eq_mul_weightedLassoObj, ← mul_assoc, mul_one_div_cancel hm, one_mul]

/-- Exact minimizer equivalence bridging `Matrix.IsLassoMinimizer` and
`Optimization.IsWeightedLassoMin` for nonempty sample index type $m$. -/
theorem isLassoMinimizer_iff_isWeightedLassoMin [Nonempty m] {A : Matrix m n ℝ} {y : m → ℝ}
    {lam : ℝ} {zHat : n → ℝ} :
    PaperLib.Matrix.IsLassoMinimizer A y lam zHat ↔
      IsWeightedLassoMin A y (fun _ ↦ (Fintype.card m : ℝ) * lam) zHat := by
  have hm : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [PaperLib.Matrix.isLassoMinimizer_iff, isWeightedLassoMin_iff]
  refine forall_congr' fun z ↦ ?_
  rw [← card_mul_lassoObjective_eq_weightedLassoObj, ← card_mul_lassoObjective_eq_weightedLassoObj,
    mul_le_mul_iff_right₀ hm]

/-- Exact KKT optimality characterization of `Matrix.IsLassoMinimizer` for nonempty sample index
type $m$ and nonnegative penalty $\lambda \ge 0$. -/
theorem isLassoMinimizer_iff_isWeightedLassoKKT [Nonempty m] {A : Matrix m n ℝ} {y : m → ℝ}
    {lam : ℝ} {zHat : n → ℝ} (hlam : 0 ≤ lam) :
    PaperLib.Matrix.IsLassoMinimizer A y lam zHat ↔
      IsWeightedLassoKKT A y (fun _ ↦ (Fintype.card m : ℝ) * lam) zHat :=
  isLassoMinimizer_iff_isWeightedLassoMin.trans <|
    isWeightedLassoMin_iff_isWeightedLassoKKT fun _ ↦ mul_nonneg (Nat.cast_nonneg _) hlam

end KKTOptimality

/-! ### 2. Dual feasibility, safe zero-feature screening, and zero-minimizer criterion -/

section Screening

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {y : m → ℝ} {w zHat : n → ℝ}

/-- Dual feasibility from KKT optimality at coordinate $j$: if `IsWeightedLassoKKT A y w zHat`
and $0 \le w_j$, then $|(A^\top(y - A \hat{z}))_j| \le w_j$. -/
theorem abs_transpose_mulVec_sub_le_of_isWeightedLassoKKT
    (hkkt : IsWeightedLassoKKT A y w zHat) {j : n} (hwj : 0 ≤ w j) :
    |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| ≤ w j := by
  obtain ⟨h0, hp, hn⟩ := (isWeightedLassoKKT_iff.mp hkkt) j
  rcases lt_trichotomy (zHat j) 0 with hlt | heq | hgt
  · rw [hn hlt, abs_neg, abs_of_nonneg hwj]
  · exact h0 heq
  · rw [hp hgt, abs_of_nonneg hwj]

/-- Dual feasibility at any global weighted Lasso minimizer: for nonnegative weights $w$,
$|(A^\top(y - A \hat{z}))_j| \le w_j$ for every coordinate $j$. -/
theorem abs_transpose_mulVec_sub_le_of_isWeightedLassoMin
    (hw : ∀ i, 0 ≤ w i) (hmin : IsWeightedLassoMin A y w zHat) (j : n) :
    |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| ≤ w j :=
  abs_transpose_mulVec_sub_le_of_isWeightedLassoKKT
    ((isWeightedLassoMin_iff_isWeightedLassoKKT hw).mp hmin) (hw j)

/-- Safe zero-feature screening rule: if `zHat` minimizes `weightedLassoObj A y w` with nonnegative
weights $w$ and $|(A^\top(y - A \hat{z}))_j| < w_j$, then $\hat{z}_j = 0$. -/
theorem eq_zero_of_isWeightedLassoMin_of_abs_lt
    (hw : ∀ i, 0 ≤ w i) (hmin : IsWeightedLassoMin A y w zHat) {j : n}
    (hlt : |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| < w j) : zHat j = 0 := by
  obtain ⟨_, hp, hn⟩ := (isWeightedLassoKKT_iff.mp
    ((isWeightedLassoMin_iff_isWeightedLassoKKT hw).mp hmin)) j
  rcases lt_trichotomy (zHat j) 0 with hneg | heq | hpos
  · rw [hn hneg, abs_neg, abs_of_nonneg (hw j)] at hlt; exact (lt_irrefl _ hlt).elim
  · exact heq
  · rw [hp hpos, abs_of_nonneg (hw j)] at hlt; exact (lt_irrefl _ hlt).elim

/-- Active-set signed correlation saturation: at any weighted Lasso minimizer with nonnegative
weights $w$, every nonzero coordinate satisfies
$(A^\top(y - A \hat{z}))_j = w_j \, \mathrm{sign}(\hat{z}_j)$. -/
theorem transpose_mulVec_sub_eq_mul_sign_of_ne_zero
    (hw : ∀ i, 0 ≤ w i) (hmin : IsWeightedLassoMin A y w zHat) {j : n} (hne : zHat j ≠ 0) :
    (Aᵀ *ᵥ (y - A *ᵥ zHat)) j = w j * Real.sign (zHat j) :=
  (isWeightedLassoKKT_iff_sign.mp
    ((isWeightedLassoMin_iff_isWeightedLassoKKT hw).mp hmin) j).2 hne

/-- Active-set correlation saturation: at any weighted Lasso minimizer with nonnegative weights $w$,
every nonzero coordinate satisfies $|(A^\top(y - A \hat{z}))_j| = w_j$. -/
theorem abs_transpose_mulVec_sub_eq_of_ne_zero
    (hw : ∀ i, 0 ≤ w i) (hmin : IsWeightedLassoMin A y w zHat) {j : n} (hne : zHat j ≠ 0) :
    |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| = w j := by
  rw [transpose_mulVec_sub_eq_mul_sign_of_ne_zero hw hmin hne, abs_mul, abs_of_nonneg (hw j)]
  rcases Real.sign_apply_eq_of_ne_zero (zHat j) hne with hs | hs <;> simp [hs]

/-- Exact zero-minimizer criterion: for nonnegative weights $w$, the zero vector is a global
minimizer of `weightedLassoObj A y w` iff $|(A^\top y)_j| \le w_j$ for every $j$. -/
theorem isWeightedLassoMin_zero_iff (hw : ∀ j, 0 ≤ w j) :
    IsWeightedLassoMin A y w 0 ↔ ∀ j : n, |(Aᵀ *ᵥ y) j| ≤ w j := by
  rw [isWeightedLassoMin_iff_isWeightedLassoKKT hw, isWeightedLassoKKT_iff]; simp

/-- Safe zero-feature screening rule for `Matrix.IsLassoMinimizer`: if $m$ is nonempty,
$\lambda \ge 0$, `zHat` minimizes `A.lassoObjective y lam`, and
$|(A^\top(y - A \hat{z}))_j| < |m| \lambda$, then $\hat{z}_j = 0$. -/
theorem eq_zero_of_isLassoMinimizer_of_abs_lt [Nonempty m] {lam : ℝ} (hlam : 0 ≤ lam)
    (hmin : PaperLib.Matrix.IsLassoMinimizer A y lam zHat) {j : n}
    (hlt : |(Aᵀ *ᵥ (y - A *ᵥ zHat)) j| < (Fintype.card m : ℝ) * lam) : zHat j = 0 :=
  eq_zero_of_isWeightedLassoMin_of_abs_lt (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) hlam)
    (isLassoMinimizer_iff_isWeightedLassoMin.mp hmin) hlt

end Screening

/-! ### 3. Closed-form soft-thresholding minimizer under diagonal Gram matrices -/

section DiagonalGram

variable {m n : Type*} [Fintype m]

/-- Closed-form soft-thresholding estimator $\hat{z}_j = S_{w_j}((A^\top y)_j) / d_j$ for a design
matrix with diagonal Gram matrix $A^\top A = \mathrm{diag}(d)$. -/
def diagonalGramSoftThreshold (A : Matrix m n ℝ) (d : n → ℝ) (y : m → ℝ) (w : n → ℝ) : n → ℝ :=
  fun j ↦ Real.softThreshold (w j) ((Aᵀ *ᵥ y) j) / d j

/-- Definitional unfolding of `Optimization.diagonalGramSoftThreshold`. -/
theorem diagonalGramSoftThreshold_def (A : Matrix m n ℝ) (d : n → ℝ) (y : m → ℝ) (w : n → ℝ) :
    diagonalGramSoftThreshold A d y w =
      fun j ↦ Real.softThreshold (w j) ((Aᵀ *ᵥ y) j) / d j := rfl

@[simp, grind =]
theorem diagonalGramSoftThreshold_apply (A : Matrix m n ℝ) (d : n → ℝ) (y : m → ℝ) (w : n → ℝ)
    (j : n) :
    diagonalGramSoftThreshold A d y w j = Real.softThreshold (w j) ((Aᵀ *ᵥ y) j) / d j := rfl

/-- Equivalent rescaled soft-thresholding formula for $0 \le d_j$. -/
theorem diagonalGramSoftThreshold_eq_softThreshold_div (A : Matrix m n ℝ) {d : n → ℝ} (y : m → ℝ)
    (w : n → ℝ) {j : n} (hdj : 0 ≤ d j) :
    diagonalGramSoftThreshold A d y w j =
      Real.softThreshold (w j / d j) ((Aᵀ *ᵥ y) j / d j) := by
  rw [diagonalGramSoftThreshold_apply, softThreshold_div_of_nonneg hdj]

/-- Coordinatewise zero (deadzone) characterization of `diagonalGramSoftThreshold` ($d_j > 0$,
$w_j \ge 0$). -/
theorem diagonalGramSoftThreshold_eq_zero_iff (A : Matrix m n ℝ) {d : n → ℝ} (y : m → ℝ)
    {w : n → ℝ} {j : n} (hdj : 0 < d j) (hwj : 0 ≤ w j) :
    diagonalGramSoftThreshold A d y w j = 0 ↔ |(Aᵀ *ᵥ y) j| ≤ w j := by
  rw [diagonalGramSoftThreshold_apply, div_eq_zero_iff, or_iff_left hdj.ne',
    Real.softThreshold_eq_zero_iff hwj]

/-- Coordinatewise strict positivity characterization of `diagonalGramSoftThreshold` ($d_j > 0$,
$w_j \ge 0$). -/
theorem diagonalGramSoftThreshold_pos_iff (A : Matrix m n ℝ) {d : n → ℝ} (y : m → ℝ)
    {w : n → ℝ} {j : n} (hdj : 0 < d j) (hwj : 0 ≤ w j) :
    0 < diagonalGramSoftThreshold A d y w j ↔ w j < (Aᵀ *ᵥ y) j := by
  rw [diagonalGramSoftThreshold_apply, div_pos_iff_of_pos_right hdj,
    Real.softThreshold_pos_iff hwj]

/-- Coordinatewise strict negativity characterization of `diagonalGramSoftThreshold` ($d_j > 0$,
$w_j \ge 0$). -/
theorem diagonalGramSoftThreshold_neg_iff (A : Matrix m n ℝ) {d : n → ℝ} (y : m → ℝ)
    {w : n → ℝ} {j : n} (hdj : 0 < d j) (hwj : 0 ≤ w j) :
    diagonalGramSoftThreshold A d y w j < 0 ↔ (Aᵀ *ᵥ y) j < -w j := by
  rw [diagonalGramSoftThreshold_apply, div_lt_iff₀ hdj, zero_mul, Real.softThreshold_neg_iff hwj]

/-- Coordinatewise nonzero (active-set) characterization of `diagonalGramSoftThreshold`
($d_j > 0$, $w_j \ge 0$). -/
theorem diagonalGramSoftThreshold_ne_zero_iff (A : Matrix m n ℝ) {d : n → ℝ} (y : m → ℝ)
    {w : n → ℝ} {j : n} (hdj : 0 < d j) (hwj : 0 ≤ w j) :
    diagonalGramSoftThreshold A d y w j ≠ 0 ↔ w j < |(Aᵀ *ᵥ y) j| := by
  rw [ne_eq, diagonalGramSoftThreshold_eq_zero_iff A y hdj hwj, not_le]

section DiagonalGramOptimality

variable [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {d w : n → ℝ}

private lemma transpose_mulVec_sub_of_diagonal_gram (hG : Aᵀ * A = Matrix.diagonal d)
    (y : m → ℝ) (z : n → ℝ) (j : n) :
    (Aᵀ *ᵥ (y - A *ᵥ z)) j = (Aᵀ *ᵥ y) j - d j * z j := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hG, Pi.sub_apply, Matrix.mulVec_diagonal]

/-- Necessary and sufficient closed-form characterization of weighted Lasso minimizers under a
positive diagonal Gram matrix $A^\top A = \mathrm{diag}(d)$ ($d_j > 0$, $w_j \ge 0$). -/
theorem isWeightedLassoMin_iff_eq_diagonalGramSoftThreshold {y : m → ℝ} {zHat : n → ℝ}
    (hG : Aᵀ * A = Matrix.diagonal d) (hd : ∀ j, 0 < d j) (hw : ∀ j, 0 ≤ w j) :
    IsWeightedLassoMin A y w zHat ↔ zHat = diagonalGramSoftThreshold A d y w := by
  rw [isWeightedLassoMin_iff_isWeightedLassoKKT hw, isWeightedLassoKKT_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [transpose_mulVec_sub_of_diagonal_gram hG y zHat j, diagonalGramSoftThreshold_apply]
  have hdj : 0 < d j := hd j
  have hsc := softThreshold_add_eq_self_iff (τ := w j) (x := d j * zHat j)
    (g := (Aᵀ *ᵥ y) j - d j * zHat j) (hw j)
  rw [add_sub_cancel] at hsc
  have h0 : d j * zHat j = 0 ↔ zHat j = 0 := mul_eq_zero.trans (or_iff_right hdj.ne')
  have hp : 0 < d j * zHat j ↔ 0 < zHat j := mul_pos_iff_of_pos_left hdj
  have hn : d j * zHat j < 0 ↔ zHat j < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hdj h⟩
  rw [h0, hp, hn] at hsc
  rw [← hsc, eq_div_iff hdj.ne', mul_comm, eq_comm]

/-- Closed-form optimality of `diagonalGramSoftThreshold` under a positive diagonal Gram matrix
$A^\top A = \mathrm{diag}(d)$ ($d_j > 0$, $w_j \ge 0$). -/
theorem isWeightedLassoMin_diagonalGramSoftThreshold (y : m → ℝ)
    (hG : Aᵀ * A = Matrix.diagonal d) (hd : ∀ j, 0 < d j) (hw : ∀ j, 0 ≤ w j) :
    IsWeightedLassoMin A y w (diagonalGramSoftThreshold A d y w) :=
  (isWeightedLassoMin_iff_eq_diagonalGramSoftThreshold hG hd hw).mpr rfl

/-- Uniqueness of the weighted Lasso minimizer under a positive diagonal Gram matrix
$A^\top A = \mathrm{diag}(d)$ ($d_j > 0$, $w_j \ge 0$). -/
theorem eq_diagonalGramSoftThreshold_of_isWeightedLassoMin {y : m → ℝ} {zHat : n → ℝ}
    (hG : Aᵀ * A = Matrix.diagonal d) (hd : ∀ j, 0 < d j) (hw : ∀ j, 0 ≤ w j)
    (hmin : IsWeightedLassoMin A y w zHat) : zHat = diagonalGramSoftThreshold A d y w :=
  (isWeightedLassoMin_iff_eq_diagonalGramSoftThreshold hG hd hw).mp hmin

/-- Existence and uniqueness of the global weighted Lasso minimizer under a positive diagonal Gram
matrix $A^\top A = \mathrm{diag}(d)$ ($d_j > 0$, $w_j \ge 0$). -/
theorem existsUnique_isWeightedLassoMin_of_diagonal_gram (y : m → ℝ)
    (hG : Aᵀ * A = Matrix.diagonal d) (hd : ∀ j, 0 < d j) (hw : ∀ j, 0 ≤ w j) :
    ∃! zHat : n → ℝ, IsWeightedLassoMin A y w zHat :=
  ⟨diagonalGramSoftThreshold A d y w,
    isWeightedLassoMin_diagonalGramSoftThreshold y hG hd hw,
    fun _ h ↦ eq_diagonalGramSoftThreshold_of_isWeightedLassoMin hG hd hw h⟩

end DiagonalGramOptimality

end DiagonalGram

/-! ### 4. Noisy exact support and sign recovery under diagonal Gram matrices -/

section SupportRecovery

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {A : Matrix m n ℝ} {d zTrue : n → ℝ} {noise : m → ℝ}

private lemma transpose_mulVec_add_of_diagonal_gram (hG : Aᵀ * A = Matrix.diagonal d)
    (zTrue : n → ℝ) (noise : m → ℝ) (j : n) :
    (Aᵀ *ᵥ (A *ᵥ zTrue + noise)) j = d j * zTrue j + (Aᵀ *ᵥ noise) j := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hG, Pi.add_apply, Matrix.mulVec_diagonal]

/-- Dual-correlation noise bound on an inactive true coordinate under a diagonal Gram matrix. -/
theorem abs_transpose_mulVec_add_le_of_eq_zero (hG : Aᵀ * A = Matrix.diagonal d)
    {δ : ℝ} {j : n} (hz : zTrue j = 0) (hnoise : |(Aᵀ *ᵥ noise) j| ≤ δ) :
    |(Aᵀ *ᵥ (A *ᵥ zTrue + noise)) j| ≤ δ := by
  rw [transpose_mulVec_add_of_diagonal_gram hG, hz, mul_zero, zero_add]; exact hnoise

/-- Dual-correlation signal lower bound on an active coordinate under a diagonal Gram matrix. -/
theorem lt_abs_transpose_mulVec_add_of_add_lt (hG : Aᵀ * A = Matrix.diagonal d)
    {τ : ℝ} {j : n} (hdj : 0 < d j) (hsig : τ + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j|) :
    τ < |(Aᵀ *ᵥ (A *ᵥ zTrue + noise)) j| := by
  rw [transpose_mulVec_add_of_diagonal_gram hG]
  have htri := abs_add_le (d j * zTrue j + (Aᵀ *ᵥ noise) j) (-(Aᵀ *ᵥ noise) j)
  rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_pos hdj] at htri
  linarith

/-- Dual-correlation feature separation under a diagonal Gram matrix: an inactive coordinate $j$
with $z^*_j = 0$ and $|(A^\top \eta)_j| \le \delta$ has strictly smaller dual correlation than any
active coordinate $i$ with $d_i > 0$ and $\delta + |(A^\top \eta)_i| < d_i |z^*_i|$. -/
theorem abs_transpose_mulVec_add_lt_of_eq_zero (hG : Aᵀ * A = Matrix.diagonal d) {δ : ℝ} {j i : n}
    (hz : zTrue j = 0) (hnoise_j : |(Aᵀ *ᵥ noise) j| ≤ δ) (hdi : 0 < d i)
    (hsig_i : δ + |(Aᵀ *ᵥ noise) i| < d i * |zTrue i|) :
    |(Aᵀ *ᵥ (A *ᵥ zTrue + noise)) j| < |(Aᵀ *ᵥ (A *ᵥ zTrue + noise)) i| :=
  (abs_transpose_mulVec_add_le_of_eq_zero hG hz hnoise_j).trans_lt
    (lt_abs_transpose_mulVec_add_of_add_lt hG hdi hsig_i)

section MinimizerRecovery

variable {w zHat : n → ℝ}

/-- Exact false-feature elimination under a positive diagonal Gram matrix: if $z^*_j = 0$ and
$|(A^\top \eta)_j| \le w_j$, then $\hat{z}_j = 0$. -/
theorem eq_zero_of_isWeightedLassoMin_add_of_eq_zero (hG : Aᵀ * A = Matrix.diagonal d)
    (hd : ∀ k, 0 < d k) (hw : ∀ k, 0 ≤ w k)
    (hmin : IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat) {j : n}
    (hz : zTrue j = 0) (hnoise : |(Aᵀ *ᵥ noise) j| ≤ w j) : zHat j = 0 := by
  rw [eq_diagonalGramSoftThreshold_of_isWeightedLassoMin hG hd hw hmin,
    diagonalGramSoftThreshold_eq_zero_iff A _ (hd j) (hw j)]
  exact abs_transpose_mulVec_add_le_of_eq_zero hG hz hnoise

/-- Exact signed signal preservation under a positive diagonal Gram matrix: if
$w_j + |(A^\top \eta)_j| < d_j |z^*_j|$, then $0 < \hat{z}_j z^*_j$. -/
theorem mul_pos_of_isWeightedLassoMin_add_of_lt (hG : Aᵀ * A = Matrix.diagonal d)
    (hd : ∀ k, 0 < d k) (hw : ∀ k, 0 ≤ w k)
    (hmin : IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat) {j : n}
    (hsig : w j + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j|) : 0 < zHat j * zTrue j := by
  rw [eq_diagonalGramSoftThreshold_of_isWeightedLassoMin hG hd hw hmin]
  have hcorr := transpose_mulVec_add_of_diagonal_gram hG zTrue noise j
  have ⟨he_low, he_high⟩ := abs_le.mp (le_rfl : |(Aᵀ *ᵥ noise) j| ≤ |(Aᵀ *ᵥ noise) j|)
  rcases lt_trichotomy (zTrue j) 0 with hneg | hzero | hpos
  · rw [abs_of_neg hneg] at hsig
    exact mul_pos_of_neg_of_neg
      ((diagonalGramSoftThreshold_neg_iff A _ (hd j) (hw j)).mpr (by linarith)) hneg
  · rw [hzero, abs_zero, mul_zero] at hsig; linarith [hw j, abs_nonneg ((Aᵀ *ᵥ noise) j)]
  · rw [abs_of_pos hpos] at hsig
    exact mul_pos ((diagonalGramSoftThreshold_pos_iff A _ (hd j) (hw j)).mpr (by linarith)) hpos

/-- Nonzero recovery on active coordinates under a positive diagonal Gram matrix. -/
theorem ne_zero_of_isWeightedLassoMin_add_of_lt (hG : Aᵀ * A = Matrix.diagonal d)
    (hd : ∀ k, 0 < d k) (hw : ∀ k, 0 ≤ w k)
    (hmin : IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat) {j : n}
    (hsig : w j + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j|) : zHat j ≠ 0 := fun h0 ↦ by
  have hpos := mul_pos_of_isWeightedLassoMin_add_of_lt hG hd hw hmin hsig
  rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos

/-- Exact sign recovery on active coordinates under a positive diagonal Gram matrix: if
$w_j + |(A^\top \eta)_j| < d_j |z^*_j|$, then $\mathrm{sign}(\hat{z}_j) = \mathrm{sign}(z^*_j)$. -/
theorem sign_eq_of_isWeightedLassoMin_add_of_lt (hG : Aᵀ * A = Matrix.diagonal d)
    (hd : ∀ k, 0 < d k) (hw : ∀ k, 0 ≤ w k)
    (hmin : IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat) {j : n}
    (hsig : w j + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j|) :
    Real.sign (zHat j) = Real.sign (zTrue j) :=
  sign_eq_of_mul_pos (mul_pos_of_isWeightedLassoMin_add_of_lt hG hd hw hmin hsig)

/-- Exact support and sign recovery for any weighted Lasso minimizer under a positive diagonal
Gram matrix: if $z^*$ vanishes outside $S$, $|(A^\top \eta)_j| \le w_j$ for $j \notin S$, and
$w_j + |(A^\top \eta)_j| < d_j |z^*_j|$ for $j \in S$, then $\{j \mid \hat{z}_j \ne 0\} = S$,
$\mathrm{sign}(\hat{z}_j) = \mathrm{sign}(z^*_j)$ for all $j$, and $\hat{z}_j z^*_j > 0$ for all
$j \in S$. -/
theorem support_eq_and_sign_eq_of_isWeightedLassoMin {S : Set n} (hG : Aᵀ * A = Matrix.diagonal d)
    (hd : ∀ j, 0 < d j) (hw : ∀ j, 0 ≤ w j) (hS_out : ∀ j ∉ S, zTrue j = 0)
    (hnoise : ∀ j ∉ S, |(Aᵀ *ᵥ noise) j| ≤ w j)
    (hactive : ∀ j ∈ S, w j + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j|)
    (hmin : IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat) :
    {j : n | zHat j ≠ 0} = S ∧
      (∀ j : n, Real.sign (zHat j) = Real.sign (zTrue j)) ∧
      (∀ j ∈ S, 0 < zHat j * zTrue j) := by
  refine ⟨?_, ?_, fun j hj ↦ mul_pos_of_isWeightedLassoMin_add_of_lt hG hd hw hmin (hactive j hj)⟩
  · ext j; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hne ↦ by_contra fun hjS ↦ hne (eq_zero_of_isWeightedLassoMin_add_of_eq_zero hG hd hw
      hmin (hS_out j hjS) (hnoise j hjS)),
      fun hjS ↦ ne_zero_of_isWeightedLassoMin_add_of_lt hG hd hw hmin (hactive j hjS)⟩
  · intro j
    by_cases hjS : j ∈ S
    · exact sign_eq_of_isWeightedLassoMin_add_of_lt hG hd hw hmin (hactive j hjS)
    · rw [eq_zero_of_isWeightedLassoMin_add_of_eq_zero hG hd hw hmin (hS_out j hjS) (hnoise j hjS),
        hS_out j hjS]

/-- Existence and uniqueness of a weighted Lasso minimizer eliminating all coordinates outside $S$
while retaining every strongly active coordinate $j \in T$ with exact sign. -/
theorem existsUnique_isWeightedLassoMin_subset_and_active {S T : Set n}
    (hG : Aᵀ * A = Matrix.diagonal d) (hd : ∀ j, 0 < d j) (hw : ∀ j, 0 ≤ w j)
    (hS_out : ∀ j ∉ S, zTrue j = 0) (hnoise : ∀ j ∉ S, |(Aᵀ *ᵥ noise) j| ≤ w j)
    (hactive : ∀ j ∈ T, w j + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j|) :
    ∃! zHat : n → ℝ,
      IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat ∧ {j : n | zHat j ≠ 0} ⊆ S ∧
        (∀ j ∈ T, zHat j ≠ 0 ∧ Real.sign (zHat j) = Real.sign (zTrue j) ∧
          0 < zHat j * zTrue j) := by
  let zHat := diagonalGramSoftThreshold A d (A *ᵥ zTrue + noise) w
  have hmin : IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat :=
    isWeightedLassoMin_diagonalGramSoftThreshold _ hG hd hw
  refine ⟨zHat, ⟨hmin, fun j hj ↦ by_contra fun hjS ↦
      hj (eq_zero_of_isWeightedLassoMin_add_of_eq_zero hG hd hw hmin
        (hS_out j hjS) (hnoise j hjS)),
    fun j hj ↦ ⟨ne_zero_of_isWeightedLassoMin_add_of_lt hG hd hw hmin (hactive j hj),
      sign_eq_of_isWeightedLassoMin_add_of_lt hG hd hw hmin (hactive j hj),
      mul_pos_of_isWeightedLassoMin_add_of_lt hG hd hw hmin (hactive j hj)⟩⟩,
    fun _ hz ↦ eq_diagonalGramSoftThreshold_of_isWeightedLassoMin hG hd hw hz.1⟩

/-- Combined existence, uniqueness, and exact support-and-sign recovery theorem for weighted Lasso
under a positive diagonal Gram matrix $A^\top A = \mathrm{diag}(d)$. -/
theorem existsUnique_isWeightedLassoMin_support_eq {S : Set n} (hG : Aᵀ * A = Matrix.diagonal d)
    (hd : ∀ j, 0 < d j) (hw : ∀ j, 0 ≤ w j) (hS_out : ∀ j ∉ S, zTrue j = 0)
    (hnoise : ∀ j ∉ S, |(Aᵀ *ᵥ noise) j| ≤ w j)
    (hactive : ∀ j ∈ S, w j + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j|) :
    ∃! zHat : n → ℝ,
      IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat ∧ {j : n | zHat j ≠ 0} = S ∧
        (∀ j : n, Real.sign (zHat j) = Real.sign (zTrue j)) ∧
        (∀ j ∈ S, 0 < zHat j * zTrue j) := by
  let zHat := diagonalGramSoftThreshold A d (A *ᵥ zTrue + noise) w
  have hmin : IsWeightedLassoMin A (A *ᵥ zTrue + noise) w zHat :=
    isWeightedLassoMin_diagonalGramSoftThreshold _ hG hd hw
  obtain ⟨hsupp, hsign, hmul⟩ :=
    support_eq_and_sign_eq_of_isWeightedLassoMin hG hd hw hS_out hnoise hactive hmin
  exact ⟨zHat, ⟨hmin, hsupp, hsign, hmul⟩,
    fun _ hz ↦ eq_diagonalGramSoftThreshold_of_isWeightedLassoMin hG hd hw hz.1⟩

end MinimizerRecovery

end SupportRecovery

/-! ### 5. Domain-authentic non-vacuity witnesses on `Fin 2` -/

section Witnesses

private lemma witness_gram_fin2 :
    (Matrix.diagonal (![2, 1] : Fin 2 → ℝ))ᵀ * Matrix.diagonal ![2, 1] =
      Matrix.diagonal ![4, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private lemma witness_noise_zero :
    ((Matrix.diagonal (![2, 1] : Fin 2 → ℝ))ᵀ *ᵥ (![1 / 4, 1 / 2] : Fin 2 → ℝ)) 0 = 1 / 2 := by
  rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]; norm_num

private lemma witness_noise_one :
    ((Matrix.diagonal (![2, 1] : Fin 2 → ℝ))ᵀ *ᵥ (![1 / 4, 1 / 2] : Fin 2 → ℝ)) 1 = 1 / 2 := by
  rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]; norm_num

/-- Positive non-vacuity witness on `Fin 2 → ℝ` with diagonal Gram matrix $\mathrm{diag}(4, 1)$:
given $A = \mathrm{diag}(2, 1)$, $z^* = (3, 0)$, $\eta = (1/4, 1/2)$, and $w = (1, 1)$, the unique
minimizer $\hat{z} = (23/8, 0)$ satisfies both `IsWeightedLassoMin` and `IsWeightedLassoKKT`,
recovers the exact support $\{0\}$ and signs of $z^*$, shrinks active feature $0$ strictly below
$3$, and screens inactive feature $1$ to $0$ despite nonzero noise. -/
theorem exists_isWeightedLassoMin_support_recovery_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let d : Fin 2 → ℝ := ![4, 1]
    let zTrue : Fin 2 → ℝ := ![3, 0]
    let noise : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let y : Fin 2 → ℝ := A *ᵥ zTrue + noise
    let w : Fin 2 → ℝ := ![1, 1]
    let zHat : Fin 2 → ℝ := ![23 / 8, 0]
    Nontrivial (Fin 2 → ℝ) ∧ Aᵀ * A = Matrix.diagonal d ∧
      IsWeightedLassoMin A y w zHat ∧ IsWeightedLassoKKT A y w zHat ∧
      {j : Fin 2 | zHat j ≠ 0} = {0} ∧
      (∀ j : Fin 2, Real.sign (zHat j) = Real.sign (zTrue j)) ∧ zHat 0 ≠ zTrue 0 := by
  intro A d zTrue noise y w zHat
  have hG : Aᵀ * A = Matrix.diagonal d := witness_gram_fin2
  have hd : ∀ j : Fin 2, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hw : ∀ j : Fin 2, 0 ≤ w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hzHat_eq : zHat = diagonalGramSoftThreshold A d y w := by
    funext j; rw [diagonalGramSoftThreshold_apply, transpose_mulVec_add_of_diagonal_gram hG]
    fin_cases j
    · change (23 / 8 : ℝ) = Real.softThreshold 1 (4 * 3 + (Aᵀ *ᵥ noise) 0) / 4
      rw [witness_noise_zero, show (4 : ℝ) * 3 + 1 / 2 = 25 / 2 by norm_num,
        Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    · change (0 : ℝ) = Real.softThreshold 1 (1 * 0 + (Aᵀ *ᵥ noise) 1) / 1
      rw [witness_noise_one, show (1 : ℝ) * 0 + 1 / 2 = 1 / 2 by norm_num,
        Real.softThreshold_of_abs_le (by norm_num)]; norm_num
  have hmin : IsWeightedLassoMin A y w zHat :=
    (isWeightedLassoMin_iff_eq_diagonalGramSoftThreshold hG hd hw).mpr hzHat_eq
  have hS_out : ∀ j : Fin 2, j ∉ ({0} : Set (Fin 2)) → zTrue j = 0 := fun j hj ↦ by
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  have hnoise : ∀ j : Fin 2, j ∉ ({0} : Set (Fin 2)) → |(Aᵀ *ᵥ noise) j| ≤ w j := fun j hj ↦ by
    fin_cases j
    · exact (hj rfl).elim
    · change |(Aᵀ *ᵥ noise) 1| ≤ 1; rw [witness_noise_one]; norm_num
  have hactive : ∀ j : Fin 2, j ∈ ({0} : Set (Fin 2)) →
      w j + |(Aᵀ *ᵥ noise) j| < d j * |zTrue j| := fun j hj ↦ by
    have hj0 : j = 0 := hj; subst hj0; change 1 + |(Aᵀ *ᵥ noise) 0| < 4 * |3|
    rw [witness_noise_zero]; norm_num
  obtain ⟨hsupp, hsign, _⟩ :=
    support_eq_and_sign_eq_of_isWeightedLassoMin hG hd hw hS_out hnoise hactive hmin
  exact ⟨inferInstance, hG, hmin, (isWeightedLassoMin_iff_isWeightedLassoKKT hw).mp hmin,
    hsupp, hsign, by norm_num [zHat, zTrue]⟩

/-- Negative witness on `Fin 2 → ℝ` for the diagonal-Gram instance $A = \mathrm{diag}(2, 1)$,
$z^* = (3, 0)$, $\eta = (1/4, 1/2)$, $w = (1, 1)$: neither the zero vector $0$ nor the unshrunk true
signal $z^*$ satisfies `IsWeightedLassoKKT` or `IsWeightedLassoMin`. -/
theorem exists_not_isWeightedLassoKKT_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let zTrue : Fin 2 → ℝ := ![3, 0]
    let noise : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let y : Fin 2 → ℝ := A *ᵥ zTrue + noise
    let w : Fin 2 → ℝ := ![1, 1]
    Nontrivial (Fin 2 → ℝ) ∧ ¬ IsWeightedLassoKKT A y w 0 ∧ ¬ IsWeightedLassoMin A y w 0 ∧
      ¬ IsWeightedLassoKKT A y w zTrue ∧ ¬ IsWeightedLassoMin A y w zTrue := by
  intro A zTrue noise y w
  have hw : ∀ j : Fin 2, 0 ≤ w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hnot_kkt0 : ¬ IsWeightedLassoKKT A y w 0 := fun hk ↦ by
    have h0 := ((isWeightedLassoKKT_iff.mp hk) 0).1 rfl
    rw [Matrix.mulVec_zero, sub_zero,
      transpose_mulVec_add_of_diagonal_gram witness_gram_fin2 zTrue noise 0,
      witness_noise_zero] at h0
    simp only [zTrue, w, Matrix.cons_val_zero] at h0; norm_num at h0
  have hnot_kktT : ¬ IsWeightedLassoKKT A y w zTrue := fun hk ↦ by
    have hp := ((isWeightedLassoKKT_iff.mp hk) 0).2.1 (by norm_num [zTrue])
    rw [show y - A *ᵥ zTrue = noise from add_sub_cancel_left _ _, witness_noise_zero] at hp
    simp only [w, Matrix.cons_val_zero] at hp; norm_num at hp
  exact ⟨inferInstance, hnot_kkt0,
    fun hm ↦ hnot_kkt0 ((isWeightedLassoMin_iff_isWeightedLassoKKT hw).mp hm),
    hnot_kktT, fun hm ↦ hnot_kktT ((isWeightedLassoMin_iff_isWeightedLassoKKT hw).mp hm)⟩

end Witnesses

end Optimization
