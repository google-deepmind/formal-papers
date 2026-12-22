/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Data.Matrix.EntropicTransport

/-!
# Transport Polytope Rounding for Approximate Plans

Given finite index types `ι` and `κ`, a nonnegative matrix `P : Matrix ι κ ℝ`, and balanced
nonnegative target marginals `r : ι → ℝ` and `c : κ → ℝ` (`∑ i, r i = ∑ j, c j`), the
Altschuler–Weed–Rigollet rounding algorithm converts `P` into a feasible transportation plan
`Matrix.altschulerRound P r c ∈ Matrix.transportPolytope r c` in three elementary steps:

1. **Row clamping** (`Matrix.altschulerFirstScale`): multiply each row `i` by
   `Matrix.altschulerRowScale P r i = min (r i / ∑ j, P i j) 1` (with `1` when `∑ j, P i j ≤ r i`),
   ensuring row sums equal `min (∑ j, P i j) (r i) ≤ r i`.
2. **Column clamping** (`Matrix.altschulerSecondScale`): multiply each column `j` of the row-scaled
   matrix by `Matrix.altschulerColScale`, ensuring both row sums `≤ r` and column sums `≤ c`.
3. **Rank-one residual redistribution** (`Matrix.altschulerRound`): distribute the residual marginal
   deficits `er i = r i - ∑ j, F i j` and `ec j = c j - ∑ i, F i j` via `er i * ec j / ∑ i', er i'`
   when the total deficit is nonzero (leaving `F` unchanged when `∑ i', er i' = 0`).

The rounded plan satisfies the sharp $\ell_1$ perturbation estimate
`∑ i, ∑ j, |P i j - P.altschulerRound r c i j| ≤`
`(∑ i, |∑ j, P i j - r i|) + 2 * ∑ j, |∑ i, P i j - c j|`,
and hence the symmetric bound `2 * ((∑ i, |∑ j, P i j - r i|) + ∑ j, |∑ i, P i j - c j|)`
and the linear pairing estimate against any cost matrix `W` in the elementwise sup norm.

## Main declarations

* `Matrix.altschulerRowScale`, `Matrix.altschulerFirstScale`, `Matrix.altschulerColScale`,
  `Matrix.altschulerSecondScale`, `Matrix.altschulerRound`: definitions and evaluation lemmas.
* `Matrix.altschulerRowScale_nonneg`, `Matrix.altschulerRowScale_le_one`,
  `Matrix.altschulerFirstScale_nonneg`, `Matrix.altschulerFirstScale_le`,
  `Matrix.sum_altschulerFirstScale_row_eq_min`, `Matrix.sum_altschulerFirstScale_row_le`,
  `Matrix.altschulerColScale_nonneg`, `Matrix.altschulerColScale_le_one`,
  `Matrix.altschulerSecondScale_nonneg`, `Matrix.altschulerSecondScale_le`,
  `Matrix.sum_altschulerSecondScale_row_le`, `Matrix.sum_altschulerSecondScale_col_le`.
* `Matrix.altschulerRound_nonneg`, `Matrix.altschulerRound_hasMarginals`,
  `Matrix.altschulerRound_mem_transportPolytope`, `Matrix.altschulerRound_eq_of_hasMarginals`,
  `Matrix.altschulerRound_not_mem_transportPolytope_of_sum_ne`.
* `Matrix.sum_abs_sub_altschulerRound_le_row_add_two_col`,
  `Matrix.sum_abs_sub_altschulerRound_le`, `Matrix.abs_sum_mul_sub_altschulerRound_le`.

## References

* Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi, H. Vincent Poor, et al., *Fast Computation of
  Optimal Transport via Entropy-Regularized Extragradient Methods*, arXiv:2301.13006 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Private scalar clamping helpers -/

private lemma scaleFactor_nonneg {s t : ℝ} (ht : 0 ≤ t) :
    0 ≤ if s ≤ t then 1 else t / s := by
  split_ifs with h
  · exact zero_le_one
  · exact div_nonneg ht (ht.trans (not_le.mp h).le)

private lemma scaleFactor_le_one {s t : ℝ} (ht : 0 ≤ t) :
    (if s ≤ t then 1 else t / s) ≤ 1 := by
  split_ifs with h
  · exact le_rfl
  · have hs : 0 < s := ht.trans_lt (not_le.mp h)
    exact div_le_one_of_le₀ (not_le.mp h).le hs.le

private lemma scaleFactor_mul_eq_min {s t : ℝ} (ht : 0 ≤ t) :
    (if s ≤ t then 1 else t / s) * s = min s t := by
  split_ifs with h
  · simp [min_eq_left h]
  · have hs : s ≠ 0 := (ht.trans_lt (not_le.mp h)).ne'
    rw [div_mul_cancel₀ _ hs, min_eq_right (not_le.mp h).le]

private lemma sub_add_two_mul_sub_min_eq_abs (a b : ℝ) :
    (b - a) + 2 * (a - min a b) = |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

private lemma sub_min_le_abs_of_le {x y z : ℝ} (hxy : x ≤ y) :
    x - min x z ≤ |y - z| := by
  rcases le_total x z with h | h
  · rw [min_eq_left h, sub_self]
    exact abs_nonneg _
  · rw [min_eq_right h]
    exact (sub_le_sub_right hxy z).trans (le_abs_self _)

/-! ### Row clamping step -/

section RowScale

variable {ι κ : Type*} [Fintype κ]

/-- Row clamping multiplier for Altschuler–Weed–Rigollet rounding: `1` when the `i`-th row sum of
`P` is at most `r i`, and `r i / ∑ j, P i j` otherwise. -/
noncomputable def altschulerRowScale (P : Matrix ι κ ℝ) (r : ι → ℝ) (i : ι) : ℝ :=
  if ∑ j, P i j ≤ r i then 1 else r i / ∑ j, P i j

/-- Definitional equation for `Matrix.altschulerRowScale`. -/
theorem altschulerRowScale_def (P : Matrix ι κ ℝ) (r : ι → ℝ) :
    altschulerRowScale P r = fun i ↦ if ∑ j, P i j ≤ r i then 1 else r i / ∑ j, P i j :=
  by rfl

/-- Entrywise evaluation of `Matrix.altschulerRowScale`. -/
@[simp, grind =]
theorem altschulerRowScale_apply (P : Matrix ι κ ℝ) (r : ι → ℝ) (i : ι) :
    altschulerRowScale P r i = if ∑ j, P i j ≤ r i then 1 else r i / ∑ j, P i j :=
  by rfl

/-- First (row-clamping) step of Altschuler–Weed–Rigollet rounding: scales row `i` of `P` by
`Matrix.altschulerRowScale P r i`. -/
noncomputable def altschulerFirstScale (P : Matrix ι κ ℝ) (r : ι → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ altschulerRowScale P r i * P i j

/-- Definitional equation for `Matrix.altschulerFirstScale`. -/
theorem altschulerFirstScale_def (P : Matrix ι κ ℝ) (r : ι → ℝ) :
    altschulerFirstScale P r = Matrix.of fun i j ↦ altschulerRowScale P r i * P i j :=
  by rfl

/-- Entrywise evaluation of `Matrix.altschulerFirstScale`. -/
@[simp, grind =]
theorem altschulerFirstScale_apply (P : Matrix ι κ ℝ) (r : ι → ℝ) (i : ι) (j : κ) :
    altschulerFirstScale P r i j = altschulerRowScale P r i * P i j :=
  by rfl

/-- When the target row marginals are nonnegative, the row clamping multipliers are nonnegative. -/
theorem altschulerRowScale_nonneg (P : Matrix ι κ ℝ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (i : ι) :
    0 ≤ P.altschulerRowScale r i :=
  scaleFactor_nonneg (hr i)

/-- When the target row marginals are nonnegative, the row clamping multipliers are at most `1`. -/
theorem altschulerRowScale_le_one (P : Matrix ι κ ℝ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (i : ι) :
    P.altschulerRowScale r i ≤ 1 :=
  scaleFactor_le_one (hr i)

/-- For a nonnegative matrix `P` and nonnegative target row marginals `r`, the row-clamped matrix
`P.altschulerFirstScale r` has nonnegative entries. -/
theorem altschulerFirstScale_nonneg {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (i : ι) (j : κ) :
    0 ≤ P.altschulerFirstScale r i j :=
  mul_nonneg (altschulerRowScale_nonneg P hr i) (hP i j)

/-- For a nonnegative matrix `P` and nonnegative target row marginals `r`, the row-clamped matrix
`P.altschulerFirstScale r` is entrywise at most `P`. -/
theorem altschulerFirstScale_le {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (i : ι) (j : κ) :
    P.altschulerFirstScale r i j ≤ P i j :=
  mul_le_of_le_one_left (hP i j) (altschulerRowScale_le_one P hr i)

/-- The `i`-th row sum of `P.altschulerFirstScale r` equals `min (∑ j, P i j) (r i)` whenever
the target row marginals are nonnegative. -/
theorem sum_altschulerFirstScale_row_eq_min (P : Matrix ι κ ℝ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (i : ι) :
    ∑ j, P.altschulerFirstScale r i j = min (∑ j, P i j) (r i) := by
  simp only [altschulerFirstScale_apply, ← Finset.mul_sum, altschulerRowScale_apply]
  exact scaleFactor_mul_eq_min (hr i)

/-- Each row sum of `P.altschulerFirstScale r` is at most the target marginal `r i` whenever
`r` is nonnegative. -/
theorem sum_altschulerFirstScale_row_le (P : Matrix ι κ ℝ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (i : ι) :
    ∑ j, P.altschulerFirstScale r i j ≤ r i :=
  (sum_altschulerFirstScale_row_eq_min P hr i).trans_le (min_le_right _ _)

end RowScale

/-! ### Column clamping step -/

section ColScale

variable {ι κ : Type*} [Fintype ι]

/-- Column clamping multiplier for Altschuler–Weed–Rigollet rounding: `1` when the `j`-th column
sum of `F` is at most `c j`, and `c j / ∑ i, F i j` otherwise. -/
noncomputable def altschulerColScale (F : Matrix ι κ ℝ) (c : κ → ℝ) (j : κ) : ℝ :=
  if ∑ i, F i j ≤ c j then 1 else c j / ∑ i, F i j

/-- Definitional equation for `Matrix.altschulerColScale`. -/
theorem altschulerColScale_def (F : Matrix ι κ ℝ) (c : κ → ℝ) :
    altschulerColScale F c = fun j ↦ if ∑ i, F i j ≤ c j then 1 else c j / ∑ i, F i j :=
  by rfl

/-- Entrywise evaluation of `Matrix.altschulerColScale`. -/
@[simp, grind =]
theorem altschulerColScale_apply (F : Matrix ι κ ℝ) (c : κ → ℝ) (j : κ) :
    altschulerColScale F c j = if ∑ i, F i j ≤ c j then 1 else c j / ∑ i, F i j :=
  by rfl

/-- When the target column marginals are nonnegative, the column clamping multipliers are
nonnegative. -/
theorem altschulerColScale_nonneg (F : Matrix ι κ ℝ) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (j : κ) :
    0 ≤ F.altschulerColScale c j :=
  scaleFactor_nonneg (hc j)

/-- When the target column marginals are nonnegative, the column clamping multipliers are at most
`1`. -/
theorem altschulerColScale_le_one (F : Matrix ι κ ℝ) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (j : κ) :
    F.altschulerColScale c j ≤ 1 :=
  scaleFactor_le_one (hc j)

end ColScale

/-! ### Second clamping step and residual redistribution -/

section Round

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Second (column-clamping) step of Altschuler–Weed–Rigollet rounding: scales each column `j` of
`P.altschulerFirstScale r` by `Matrix.altschulerColScale (P.altschulerFirstScale r) c j`. -/
noncomputable def altschulerSecondScale (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦
    altschulerFirstScale P r i j * altschulerColScale (altschulerFirstScale P r) c j

/-- Definitional equation for `Matrix.altschulerSecondScale`. -/
theorem altschulerSecondScale_def (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    altschulerSecondScale P r c = Matrix.of fun i j ↦
      altschulerFirstScale P r i j * altschulerColScale (altschulerFirstScale P r) c j :=
  by rfl

/-- Entrywise evaluation of `Matrix.altschulerSecondScale`. -/
@[simp, grind =]
theorem altschulerSecondScale_apply (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (i : ι) (j : κ) :
    altschulerSecondScale P r c i j =
      altschulerFirstScale P r i j * altschulerColScale (altschulerFirstScale P r) c j :=
  by rfl

/-- Altschuler–Weed–Rigollet rounding of `P : Matrix ι κ ℝ` onto the transport polytope with
marginals `(r, c)`. -/
noncomputable def altschulerRound (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦
    let F := altschulerSecondScale P r c
    let er := fun i' ↦ r i' - ∑ j', F i' j'
    let ec := fun j' ↦ c j' - ∑ i', F i' j'
    let m := ∑ i', er i'
    if m = 0 then F i j else F i j + er i * ec j / m

/-- Definitional equation for `Matrix.altschulerRound`. -/
theorem altschulerRound_def (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    altschulerRound P r c = Matrix.of fun i j ↦
      let F := altschulerSecondScale P r c
      let er := fun i' ↦ r i' - ∑ j', F i' j'
      let ec := fun j' ↦ c j' - ∑ i', F i' j'
      let m := ∑ i', er i'
      if m = 0 then F i j else F i j + er i * ec j / m :=
  by rfl

/-- Entrywise evaluation of `Matrix.altschulerRound`. -/
@[grind =]
theorem altschulerRound_apply (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (i : ι) (j : κ) :
    altschulerRound P r c i j =
      let F := altschulerSecondScale P r c
      let er := fun i' ↦ r i' - ∑ j', F i' j'
      let ec := fun j' ↦ c j' - ∑ i', F i' j'
      let m := ∑ i', er i'
      if m = 0 then F i j else F i j + er i * ec j / m :=
  by rfl

/-- For a nonnegative matrix `P` and nonnegative target marginals `r` and `c`,
`P.altschulerSecondScale r c` has nonnegative entries. -/
theorem altschulerSecondScale_nonneg {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (i : ι) (j : κ) :
    0 ≤ P.altschulerSecondScale r c i j :=
  mul_nonneg (altschulerFirstScale_nonneg hP hr i j) (altschulerColScale_nonneg _ hc j)

/-- For a nonnegative matrix `P` and nonnegative target marginals `r` and `c`,
`P.altschulerSecondScale r c` is entrywise at most `P.altschulerFirstScale r`. -/
theorem altschulerSecondScale_le_firstScale {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (i : ι) (j : κ) :
    P.altschulerSecondScale r c i j ≤ P.altschulerFirstScale r i j :=
  mul_le_of_le_one_right (altschulerFirstScale_nonneg hP hr i j)
    (altschulerColScale_le_one _ hc j)

/-- For a nonnegative matrix `P` and nonnegative target marginals `r` and `c`,
`P.altschulerSecondScale r c` is entrywise at most `P`. -/
theorem altschulerSecondScale_le {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (i : ι) (j : κ) :
    P.altschulerSecondScale r c i j ≤ P i j :=
  (altschulerSecondScale_le_firstScale hP hr hc i j).trans (altschulerFirstScale_le hP hr i j)

/-- Each row sum of `P.altschulerSecondScale r c` is at most `r i`. -/
theorem sum_altschulerSecondScale_row_le {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (i : ι) :
    ∑ j, P.altschulerSecondScale r c i j ≤ r i :=
  (Finset.sum_le_sum fun j _ ↦ altschulerSecondScale_le_firstScale hP hr hc i j).trans
    (sum_altschulerFirstScale_row_le P hr i)

/-- The `j`-th column sum of `P.altschulerSecondScale r c` equals
`min (∑ i, P.altschulerFirstScale r i j) (c j)` whenever `c` is nonnegative. -/
theorem sum_altschulerSecondScale_col_eq_min (P : Matrix ι κ ℝ) (r : ι → ℝ)
    {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (j : κ) :
    ∑ i, P.altschulerSecondScale r c i j = min (∑ i, P.altschulerFirstScale r i j) (c j) := by
  simp only [altschulerSecondScale_apply, ← Finset.sum_mul, altschulerColScale_apply]
  rw [mul_comm]
  exact scaleFactor_mul_eq_min (hc j)

/-- Each column sum of `P.altschulerSecondScale r c` is at most `c j`. -/
theorem sum_altschulerSecondScale_col_le (P : Matrix ι κ ℝ) (r : ι → ℝ)
    {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (j : κ) :
    ∑ i, P.altschulerSecondScale r c i j ≤ c j :=
  (sum_altschulerSecondScale_col_eq_min P r hc j).trans_le (min_le_right _ _)

private lemma sum_sub_sum_altschulerSecondScale_col_eq
    (P : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hmass : ∑ i, r i = ∑ j, c j) :
    (∑ j, (c j - ∑ i, P.altschulerSecondScale r c i j)) =
      ∑ i, (r i - ∑ j, P.altschulerSecondScale r c i j) := by
  simp only [Finset.sum_sub_distrib, ← hmass]
  rw [Finset.sum_comm]

/-- The rounded matrix dominates `P.altschulerSecondScale r c` entrywise when `P`, `r`, and `c` are
nonnegative. -/
theorem altschulerSecondScale_le_altschulerRound {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (i : ι) (j : κ) :
    P.altschulerSecondScale r c i j ≤ P.altschulerRound r c i j := by
  rw [altschulerRound_apply]
  dsimp only
  split_ifs with hm
  · exact le_rfl
  · have her : ∀ i', 0 ≤ r i' - ∑ j', P.altschulerSecondScale r c i' j' :=
      fun i' ↦ sub_nonneg.2 (sum_altschulerSecondScale_row_le hP hr hc i')
    have hec : 0 ≤ c j - ∑ i', P.altschulerSecondScale r c i' j :=
      sub_nonneg.2 (sum_altschulerSecondScale_col_le P r hc j)
    have hm0 : 0 ≤ ∑ i', (r i' - ∑ j', P.altschulerSecondScale r c i' j') :=
      Finset.sum_nonneg fun i' _ ↦ her i'
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (her i) hec) hm0)

/-- Entrywise nonnegativity of `P.altschulerRound r c` for nonnegative `P`, `r`, and `c`. -/
theorem altschulerRound_nonneg {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (i : ι) (j : κ) :
    0 ≤ P.altschulerRound r c i j :=
  (altschulerSecondScale_nonneg hP hr hc i j).trans
    (altschulerSecondScale_le_altschulerRound hP hr hc i j)

/-- For a nonnegative matrix `P` and balanced nonnegative marginals `r` and `c`,
`P.altschulerRound r c` has exact row sums `r` and column sums `c`. -/
theorem altschulerRound_hasMarginals {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) :
    HasMarginals (P.altschulerRound r c) r c := by
  set F := P.altschulerSecondScale r c
  let er : ι → ℝ := fun i ↦ r i - ∑ j, F i j
  let ec : κ → ℝ := fun j ↦ c j - ∑ i, F i j
  let m : ℝ := ∑ i, er i
  have her : ∀ i, 0 ≤ er i := fun i ↦ sub_nonneg.2 (sum_altschulerSecondScale_row_le hP hr hc i)
  have hec : ∀ j, 0 ≤ ec j := fun j ↦ sub_nonneg.2 (sum_altschulerSecondScale_col_le P r hc j)
  have hsum_ec : ∑ j, ec j = m := sum_sub_sum_altschulerSecondScale_col_eq P r c hmass
  refine (hasMarginals_def _ r c).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [altschulerRound_apply]
    change ∑ j, (if m = 0 then F i j else F i j + er i * ec j / m) = r i
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      have her0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ her i').1 hm i (Finset.mem_univ i)
      linarith [show er i = r i - ∑ j, F i j from rfl]
    · simp only [hm, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        hsum_ec]
      rw [mul_div_cancel_right₀ _ hm]
      simp [er]
  · simp only [altschulerRound_apply]
    change ∑ i, (if m = 0 then F i j else F i j + er i * ec j / m) = c j
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      have hec0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hec j').1
        (hsum_ec.trans hm) j (Finset.mem_univ j)
      linarith [show ec j = c j - ∑ i, F i j from rfl]
    · simp only [hm, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      rw [show (∑ i, er i) = m from rfl, mul_div_cancel_left₀ _ hm]
      simp [ec]

/-- For a nonnegative matrix `P` and balanced nonnegative marginals `r` and `c`,
`P.altschulerRound r c` belongs to `Matrix.transportPolytope r c`. -/
theorem altschulerRound_mem_transportPolytope {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) :
    P.altschulerRound r c ∈ transportPolytope r c :=
  mem_transportPolytope.2
    ⟨altschulerRound_nonneg hP hr hc, altschulerRound_hasMarginals hP hr hc hmass⟩

/-- If `P` already has marginals `(r, c)`, then Altschuler–Weed–Rigollet rounding leaves `P`
unchanged. -/
theorem altschulerRound_eq_of_hasMarginals {P : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hP : HasMarginals P r c) :
    P.altschulerRound r c = P := by
  obtain ⟨hrP, hcP⟩ := (hasMarginals_def P r c).1 hP
  have h1 : P.altschulerFirstScale r = P := by
    ext i j
    simp only [altschulerFirstScale_apply, altschulerRowScale_apply, hrP i, le_rfl, ↓reduceIte,
      one_mul]
  have h2 : P.altschulerSecondScale r c = P := by
    ext i j
    simp only [altschulerSecondScale_apply, h1, altschulerColScale_apply, hcP j, le_rfl,
      ↓reduceIte, mul_one]
  ext i j
  simp only [altschulerRound_apply, h2, hrP, sub_self, Finset.sum_const_zero, ↓reduceIte]

/-! ### Exact $\ell_1$ perturbation bounds -/

/-- Asymmetric $\ell_1$ perturbation bound for Altschuler–Weed–Rigollet rounding: the total
entrywise $\ell_1$ change `∑ i, ∑ j, |P i j - P.altschulerRound r c i j|` is bounded by
`(∑ i, |∑ j, P i j - r i|) + 2 * ∑ j, |∑ i, P i j - c j|`. -/
theorem sum_abs_sub_altschulerRound_le_row_add_two_col {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) :
    ∑ i, ∑ j, |P i j - P.altschulerRound r c i j| ≤
      (∑ i, |∑ j, P i j - r i|) + 2 * ∑ j, |∑ i, P i j - c j| := by
  set F' := P.altschulerFirstScale r
  set F'' := P.altschulerSecondScale r c
  set Q := P.altschulerRound r c
  have hQmarg : HasMarginals Q r c := altschulerRound_hasMarginals hP hr hc hmass
  have hsumQ : ∑ i, ∑ j, Q i j = ∑ i, r i :=
    Finset.sum_congr rfl fun i _ ↦ ((hasMarginals_def Q r c).1 hQmarg).1 i
  have hcell (i : ι) (j : κ) :
      |P i j - Q i j| ≤ (P i j - F'' i j) + (Q i j - F'' i j) := by
    have h1 : |P i j - F'' i j| = P i j - F'' i j :=
      abs_of_nonneg (sub_nonneg.2 (altschulerSecondScale_le hP hr hc i j))
    have h2 : |F'' i j - Q i j| = Q i j - F'' i j := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.2 (altschulerSecondScale_le_altschulerRound hP hr hc i j))
    calc
      |P i j - Q i j| = |(P i j - F'' i j) + (F'' i j - Q i j)| := by ring_nf
      _ ≤ |P i j - F'' i j| + |F'' i j - Q i j| := abs_add_le _ _
      _ = (P i j - F'' i j) + (Q i j - F'' i j) := by rw [h1, h2]
  have hstep1 :
      ∑ i, ∑ j, |P i j - Q i j| ≤
        (∑ i, ∑ j, P i j) + (∑ i, r i) - 2 * ∑ i, ∑ j, F'' i j := by
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcell i j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumQ] at hle
    linarith
  have hsplit :
      (∑ i, ∑ j, P i j) + (∑ i, r i) - 2 * ∑ i, ∑ j, F'' i j =
        (∑ i, ((r i - ∑ j, P i j) + 2 * (∑ j, P i j - ∑ j, F' i j))) +
          2 * ∑ j, (∑ i, F' i j - ∑ i, F'' i j) := by
    have hF' : ∑ i, ∑ j, F' i j = ∑ j, ∑ i, F' i j := Finset.sum_comm
    have hF'' : ∑ i, ∑ j, F'' i j = ∑ j, ∑ i, F'' i j := Finset.sum_comm
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hrow :
      ∑ i, ((r i - ∑ j, P i j) + 2 * (∑ j, P i j - ∑ j, F' i j)) =
        ∑ i, |∑ j, P i j - r i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_altschulerFirstScale_row_eq_min P hr i]
    exact sub_add_two_mul_sub_min_eq_abs _ _
  have hcol :
      ∑ j, (∑ i, F' i j - ∑ i, F'' i j) ≤ ∑ j, |∑ i, P i j - c j| := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sum_altschulerSecondScale_col_eq_min P r hc j]
    exact sub_min_le_abs_of_le (Finset.sum_le_sum fun i _ ↦ altschulerFirstScale_le hP hr i j)
  linarith

/-- Symmetric $\ell_1$ perturbation bound for Altschuler–Weed–Rigollet rounding: the total
entrywise $\ell_1$ change `∑ i, ∑ j, |P i j - P.altschulerRound r c i j|` is bounded by
`2 * ((∑ i, |∑ j, P i j - r i|) + ∑ j, |∑ i, P i j - c j|)`. -/
theorem sum_abs_sub_altschulerRound_le {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) :
    ∑ i, ∑ j, |P i j - P.altschulerRound r c i j| ≤
      2 * ((∑ i, |∑ j, P i j - r i|) + ∑ j, |∑ i, P i j - c j|) := by
  have h := sum_abs_sub_altschulerRound_le_row_add_two_col hP hr hc hmass
  have hnonneg : 0 ≤ ∑ i, |∑ j, P i j - r i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  linarith

section ElementwiseNorm

open scoped Matrix.Norms.Elementwise

/-- Linear pairing perturbation bound for Altschuler–Weed–Rigollet rounding against any real matrix
`W` equipped with the elementwise supremum norm `‖W‖`. -/
theorem abs_sum_mul_sub_altschulerRound_le {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) (W : Matrix ι κ ℝ) :
    |∑ i, ∑ j, W i j * P.altschulerRound r c i j - ∑ i, ∑ j, W i j * P i j| ≤
      ‖W‖ * (2 * ((∑ i, |∑ j, P i j - r i|) + ∑ j, |∑ i, P i j - c j|)) := by
  set Q := P.altschulerRound r c
  have hdiff :
      ∑ i, ∑ j, W i j * Q i j - ∑ i, ∑ j, W i j * P i j =
        ∑ i, ∑ j, W i j * (Q i j - P i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  have htri :
      |∑ i, ∑ j, W i j * (Q i j - P i j)| ≤ ∑ i, ∑ j, |W i j| * |P i j - Q i j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_sub_comm (Q i j) (P i j)]
  have hW :
      ∑ i, ∑ j, |W i j| * |P i j - Q i j| ≤ ‖W‖ * ∑ i, ∑ j, |P i j - Q i j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_norm W) (abs_nonneg _)
  exact (htri.trans hW).trans
    (mul_le_mul_of_nonneg_left (sum_abs_sub_altschulerRound_le hP hr hc hmass) (norm_nonneg W))

end ElementwiseNorm

/-! ### Infeasibility under unbalanced marginals -/

/-- Whenever target row and column total masses fail to match (`∑ i, r i ≠ ∑ j, c j`),
`P.altschulerRound r c` cannot belong to `Matrix.transportPolytope r c`. -/
theorem altschulerRound_not_mem_transportPolytope_of_sum_ne (P : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hmass : ∑ i, r i ≠ ∑ j, c j) :
    P.altschulerRound r c ∉ transportPolytope r c :=
  fun h ↦ hmass (mem_transportPolytope.1 h).2.sum_eq

end Round

end Matrix
