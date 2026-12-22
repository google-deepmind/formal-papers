/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Damped Stochastic Matrices, Stationary Distributions, and Truncated Power Series

Finite-dimensional `ℓ¹` contraction theory, damped resolvent invertibility, Nemirovski–Nesterov
truncated damped power series, and positive-part quadratic perturbation bounds for column-stochastic
matrices (`Matrix.colStochastic ℝ ι` from `Mathlib.LinearAlgebra.Matrix.Stochastic`).

## Main declarations

- `Matrix.l1Norm`, `Matrix.l2Norm_le_l1Norm`, `Matrix.norm_toLp_two_le_l1Norm`,
  `Matrix.IsProbVec`, `Matrix.IsProbVec.mulVec_of_mem_colStochastic`,
  `Matrix.IsProbVec.vecMul_of_mem_rowStochastic`, `Matrix.IsProbVec.convexComb`,
  `Matrix.exists_isProbVec_fin_two`, `Matrix.exists_not_isProbVec_fin_two`.
- `Matrix.l1Norm_mulVec_le_of_mem_colStochastic`,
  `Matrix.l1Norm_mulVec_eq_of_mem_colStochastic_of_nonneg`,
  `Matrix.l1Norm_pow_mulVec_le_of_mem_colStochastic`,
  `Matrix.isUnit_one_sub_smul_of_mem_colStochastic`,
  `Matrix.dampedStationaryDist`, `Matrix.IsDampedStationary`,
  `Matrix.isDampedStationary_iff_eq_dampedStationaryDist`,
  `Matrix.isDampedStationary_dampedStationaryDist`,
  `Matrix.existsUnique_isDampedStationary`,
  `Matrix.isProbVec_dampedStationaryDist`,
  `Matrix.l1Norm_dampedStationaryDist_eq_one`,
  `Matrix.exists_dampedStationaryDist_fin_two_witness`,
  `Matrix.not_isUnit_one_sub_colStochastic_at_zero`.
- `Matrix.dampedPowerSum`, `Matrix.truncatedDampedSeries`,
  `Matrix.one_sub_smul_mulVec_dampedPowerSum`,
  `Matrix.dampedPowerSum_eq_dampedStationaryDist_sub`,
  `Matrix.isProbVec_truncatedDampedSeries`,
  `Matrix.l1Norm_truncatedDampedSeries_eq_one`,
  `Matrix.l1Norm_dampedPowerSum_sub_dampedStationaryDist_le`,
  `Matrix.l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le`,
  `Matrix.l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le_of_log_le`,
  `Matrix.l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le_of_log_le_nat`,
  `Matrix.tendsto_truncatedDampedSeries`.
- `Matrix.posPartVec`, `Matrix.posPartSqNorm`, `Matrix.abs_max_zero_sub_max_zero_le`,
  `Matrix.abs_posPartSqNorm_sub_le`,
  `Matrix.l2Norm_mulVec_le_of_row_sq_sum_le`,
  `Matrix.l2Norm_mulVec_le_l1Norm_of_row_sq_sum_le`.
-/

@[expose] public section

open Filter

namespace Matrix

/-! ### Finite `ℓ¹` norm and probability vectors -/

section L1NormAndProbVec

variable {ι : Type*} [Fintype ι]

/-- The finite `ℓ¹` norm `∑ i, |x i|` of a real vector `x : ι → ℝ`. -/
def l1Norm (x : ι → ℝ) : ℝ :=
  ∑ i, |x i|

/-- Definitional formula for `Matrix.l1Norm`. -/
theorem l1Norm_def (x : ι → ℝ) : l1Norm x = ∑ i, |x i| :=
  rfl

/-- The `ℓ¹` norm of the zero vector is `0`. -/
@[simp, grind =]
theorem l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by
  simp [l1Norm_def]

/-- The `ℓ¹` norm is invariant under negation. -/
@[simp, grind =]
theorem l1Norm_neg (x : ι → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

/-- Positive homogeneity of the `ℓ¹` norm: `l1Norm (c • x) = |c| * l1Norm x`. -/
@[simp, grind =]
theorem l1Norm_smul (c : ℝ) (x : ι → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp [l1Norm_def, abs_mul, Finset.mul_sum]

/-- The `ℓ¹` norm is always nonnegative. -/
theorem l1Norm_nonneg (x : ι → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ¹` norm vanishes if and only if the vector is zero. -/
@[simp, grind =]
theorem l1Norm_eq_zero {x : ι → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [funext_iff]

/-- Triangle inequality for `Matrix.l1Norm`. -/
theorem l1Norm_add_le (x y : ι → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Difference triangle inequality for `Matrix.l1Norm`. -/
theorem l1Norm_sub_le (x y : ι → ℝ) : l1Norm (x - y) ≤ l1Norm x + l1Norm y := by
  simpa only [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le x (-y)

/-- Symmetry of `ℓ¹` distance: `l1Norm (x - y) = l1Norm (y - x)`. -/
theorem l1Norm_sub_comm (x y : ι → ℝ) : l1Norm (x - y) = l1Norm (y - x) := by
  rw [← l1Norm_neg, neg_sub]

/-- Finite-sum triangle inequality for `Matrix.l1Norm`. -/
theorem l1Norm_sum_le {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    l1Norm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, l1Norm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

/-- For an entrywise nonnegative vector, `Matrix.l1Norm x = ∑ i, x i`. -/
theorem l1Norm_eq_sum_of_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    l1Norm x = ∑ i, x i :=
  Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

/-- The Euclidean `ℓ²` norm is bounded above by the `ℓ¹` norm:
`√(∑ i, (x i) ^ 2) ≤ l1Norm x`. -/
theorem l2Norm_le_l1Norm (x : ι → ℝ) : √(∑ i, (x i) ^ 2) ≤ l1Norm x := by
  refine Real.sqrt_le_iff.mpr ⟨l1Norm_nonneg x, ?_⟩
  rw [l1Norm_def, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  calc
    (x i) ^ 2 = |x i| * |x i| := by rw [← sq, sq_abs]
    _ ≤ ∑ j : ι, |x i| * |x j| :=
      Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
        (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

/-- Norm comparison between `EuclideanSpace ℝ ι` and `Matrix.l1Norm`. -/
theorem norm_toLp_two_le_l1Norm (x : ι → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ≤ l1Norm x := by
  rw [EuclideanSpace.norm_eq]
  simpa only [WithLp.toLp_ofLp, Real.norm_eq_abs, sq_abs] using l2Norm_le_l1Norm x

/-- A real vector `v : ι → ℝ` on a finite index set is a probability vector if all entries are
nonnegative and sum to `1`. -/
def IsProbVec (v : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

/-- Definitional unfolding of `Matrix.IsProbVec`. -/
theorem isProbVec_def (v : ι → ℝ) : IsProbVec v ↔ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsProbVec`. -/
@[simp, grind =]
theorem isProbVec_iff {v : ι → ℝ} : IsProbVec v ↔ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 :=
  Iff.rfl

/-- Every coordinate of a probability vector is nonnegative. -/
theorem IsProbVec.nonneg {v : ι → ℝ} (hv : IsProbVec v) (i : ι) : 0 ≤ v i :=
  hv.1 i

/-- The coordinates of a probability vector sum to `1`. -/
theorem IsProbVec.sum_eq_one {v : ι → ℝ} (hv : IsProbVec v) : ∑ i, v i = 1 :=
  hv.2

/-- Every coordinate of a probability vector is at most `1`. -/
theorem IsProbVec.le_one {v : ι → ℝ} (hv : IsProbVec v) (i : ι) : v i ≤ 1 := by
  rw [← hv.sum_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ hv.nonneg j) (Finset.mem_univ i)

/-- Every probability vector has unit `ℓ¹` norm. -/
theorem IsProbVec.l1Norm_eq_one {v : ι → ℝ} (hv : IsProbVec v) : l1Norm v = 1 := by
  rw [l1Norm_eq_sum_of_nonneg hv.nonneg, hv.sum_eq_one]

/-- Every probability vector has Euclidean norm at most `1`. -/
theorem IsProbVec.norm_toLp_two_le_one {v : ι → ℝ} (hv : IsProbVec v) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ≤ 1 :=
  (norm_toLp_two_le_l1Norm v).trans_eq hv.l1Norm_eq_one

/-- Multiplying a column-stochastic matrix on the right by a probability vector yields a
probability vector. -/
theorem IsProbVec.mulVec_of_mem_colStochastic [DecidableEq ι] {P : Matrix ι ι ℝ}
    {v : ι → ℝ} (hv : IsProbVec v) (hP : P ∈ colStochastic ℝ ι) : IsProbVec (P *ᵥ v) :=
  ⟨nonneg_mulVec_of_mem_colStochastic hP hv.nonneg,
    (sum_mulVec_of_mem_colStochastic hP).trans hv.sum_eq_one⟩

/-- Multiplying a row-stochastic matrix on the left by a probability vector yields a probability
vector. -/
theorem IsProbVec.vecMul_of_mem_rowStochastic [DecidableEq ι] {P : Matrix ι ι ℝ}
    {v : ι → ℝ} (hv : IsProbVec v) (hP : P ∈ rowStochastic ℝ ι) :
    IsProbVec (v ᵥ* P) := by
  refine ⟨nonneg_vecMul_of_mem_rowStochastic hP hv.nonneg, ?_⟩
  have hdot : (v ᵥ* P) ⬝ᵥ 1 = 1 :=
    vecMul_dotProduct_one_eq_one_rowStochastic hP (by simpa [dotProduct] using hv.sum_eq_one)
  simpa [dotProduct] using hdot

/-- A convex combination of two probability vectors is a probability vector. -/
theorem IsProbVec.convexComb {u v : ι → ℝ} (hu : IsProbVec u) (hv : IsProbVec v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsProbVec (a • u + b • v) := by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.nonneg i)) (mul_nonneg hb (hv.nonneg i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.sum_eq_one, hv.sum_eq_one, mul_one, hab]

/-- Non-vacuity witness on the nontrivial type `Fin 2`: `(1/2, 1/2)` is a probability vector. -/
theorem exists_isProbVec_fin_two : ∃ v : Fin 2 → ℝ, IsProbVec v :=
  ⟨fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num, by simp⟩

/-- Non-tautology witness on the nontrivial type `Fin 2`: `0` is not a probability vector. -/
theorem exists_not_isProbVec_fin_two : ∃ v : Fin 2 → ℝ, ¬ IsProbVec v :=
  ⟨0, fun h ↦ by simpa using h.sum_eq_one⟩

end L1NormAndProbVec

/-! ### Column-stochastic `ℓ¹` contraction and damped resolvent -/

section DampedStationaryDef

variable {ι : Type*} [Fintype ι]

/-- A vector `π : ι → ℝ` is a damped stationary vector for `(α, π₀, P)` if it satisfies
the damped PageRank fixed-point equation `π = α • π₀ + (1 - α) • (P *ᵥ π)`. -/
def IsDampedStationary (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ) (π : ι → ℝ) :
    Prop :=
  π = α • π₀ + (1 - α) • (P *ᵥ π)

/-- Definitional unfolding of `Matrix.IsDampedStationary`. -/
theorem isDampedStationary_def (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ)
    (π : ι → ℝ) :
    IsDampedStationary α π₀ P π ↔ π = α • π₀ + (1 - α) • (P *ᵥ π) :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsDampedStationary`. -/
@[simp, grind =]
theorem isDampedStationary_iff {α : ℝ} {π₀ : ι → ℝ} {P : Matrix ι ι ℝ}
    {π : ι → ℝ} :
    IsDampedStationary α π₀ P π ↔ π = α • π₀ + (1 - α) • (P *ᵥ π) :=
  Iff.rfl

end DampedStationaryDef

section DampedResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Column-stochastic matrices are nonexpansive in the `ℓ¹` norm:
`l1Norm (P *ᵥ x) ≤ l1Norm x`. -/
theorem l1Norm_mulVec_le_of_mem_colStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) (x : ι → ℝ) : l1Norm (P *ᵥ x) ≤ l1Norm x := by
  calc
    l1Norm (P *ᵥ x) = ∑ i, |∑ j, P i j * x j| := by simp only [l1Norm_def, mulVec, dotProduct]
    _ ≤ ∑ i, ∑ j, |P i j * x j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, P i j * |x j| := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (nonneg_of_mem_colStochastic hP)]
    _ = ∑ j, (∑ i, P i j) * |x j| := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ = l1Norm x := by
      simp_rw [sum_col_of_mem_colStochastic hP, one_mul, l1Norm_def]

/-- On entrywise nonnegative vectors, column-stochastic matrices preserve the `ℓ¹` norm
exactly. -/
theorem l1Norm_mulVec_eq_of_mem_colStochastic_of_nonneg {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    l1Norm (P *ᵥ x) = l1Norm x := by
  rw [l1Norm_eq_sum_of_nonneg (nonneg_mulVec_of_mem_colStochastic hP hx),
    sum_mulVec_of_mem_colStochastic hP, l1Norm_eq_sum_of_nonneg hx]

/-- Every power of a column-stochastic matrix is nonexpansive in the `ℓ¹` norm. -/
theorem l1Norm_pow_mulVec_le_of_mem_colStochastic {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) (k : ℕ) (x : ι → ℝ) :
    l1Norm ((P ^ k) *ᵥ x) ≤ l1Norm x :=
  l1Norm_mulVec_le_of_mem_colStochastic (Submonoid.pow_mem (colStochastic ℝ ι) hP k) x

/-- **Damped resolvent invertibility**: for any damping parameter `0 < α ≤ 1` and any
column-stochastic matrix `P`, the damped resolvent matrix `1 - (1 - α) • P` is invertible. -/
theorem isUnit_one_sub_smul_of_mem_colStochastic {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) :
    IsUnit ((1 : Matrix ι ι ℝ) - (1 - α) • P) := by
  refine mulVec_injective_iff_isUnit.mp ?_
  intro x y hxy
  have hker : ((1 : Matrix ι ι ℝ) - (1 - α) • P) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  have hfix : x - y = (1 - α) • (P *ᵥ (x - y)) :=
    sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec, smul_mulVec] using hker)
  have hle : l1Norm (x - y) ≤ (1 - α) * l1Norm (x - y) := by
    calc
      l1Norm (x - y) = l1Norm ((1 - α) • (P *ᵥ (x - y))) := by rw [← hfix]
      _ = (1 - α) * l1Norm (P *ᵥ (x - y)) := by rw [l1Norm_smul, abs_of_nonneg (by linarith)]
      _ ≤ (1 - α) * l1Norm (x - y) :=
        mul_le_mul_of_nonneg_left (l1Norm_mulVec_le_of_mem_colStochastic hP (x - y)) (by linarith)
  have hzero : l1Norm (x - y) = 0 := by nlinarith [l1Norm_nonneg (x - y)]
  exact sub_eq_zero.mp (l1Norm_eq_zero.mp hzero)

/-- The damped stationary distribution `α • ((1 - (1 - α) • P)⁻¹ *ᵥ π₀)` for damping
parameter `α`, teleportation vector `π₀`, and transition matrix `P`. -/
noncomputable def dampedStationaryDist (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ) :
    ι → ℝ :=
  α • (((1 : Matrix ι ι ℝ) - (1 - α) • P)⁻¹ *ᵥ π₀)

/-- Definitional formula for `Matrix.dampedStationaryDist`. -/
theorem dampedStationaryDist_def (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ) :
    dampedStationaryDist α π₀ P =
      α • (((1 : Matrix ι ι ℝ) - (1 - α) • P)⁻¹ *ᵥ π₀) :=
  rfl

/-- For `0 < α ≤ 1` and `P ∈ colStochastic ℝ ι`, a vector satisfies the damped fixed-point
equation if and only if it equals `Matrix.dampedStationaryDist α π₀ P`. -/
theorem isDampedStationary_iff_eq_dampedStationaryDist {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1) {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    (π₀ π : ι → ℝ) :
    IsDampedStationary α π₀ P π ↔ π = dampedStationaryDist α π₀ P := by
  set M : Matrix ι ι ℝ := 1 - (1 - α) • P
  have hdet : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isUnit_one_sub_smul_of_mem_colStochastic hα_pos hα_le hP)
  have hM_mul : ∀ v : ι → ℝ, M *ᵥ v = v - (1 - α) • (P *ᵥ v) := fun v ↦ by
    simp [M, sub_mulVec, one_mulVec, smul_mulVec]
  refine ⟨fun hfix ↦ ?_, fun heq ↦ ?_⟩
  · have hMπ : M *ᵥ π = α • π₀ := by
      rw [hM_mul]
      exact sub_eq_of_eq_add (isDampedStationary_iff.mp hfix)
    rw [dampedStationaryDist_def, ← mulVec_smul, ← hMπ, mulVec_mulVec,
      nonsing_inv_mul M hdet, one_mulVec]
  · rw [isDampedStationary_iff, heq, dampedStationaryDist_def]
    have hMπ : M *ᵥ (α • (M⁻¹ *ᵥ π₀)) = α • π₀ := by
      rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
    rw [hM_mul] at hMπ
    exact eq_add_of_sub_eq hMπ

/-- `Matrix.dampedStationaryDist α π₀ P` satisfies the damped stationary fixed-point
equation. -/
theorem isDampedStationary_dampedStationaryDist {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (π₀ : ι → ℝ) :
    IsDampedStationary α π₀ P (dampedStationaryDist α π₀ P) :=
  (isDampedStationary_iff_eq_dampedStationaryDist hα_pos hα_le hP π₀ _).mpr rfl

/-- Existence and uniqueness of the damped stationary vector for `0 < α ≤ 1` and
`P ∈ colStochastic ℝ ι`. -/
theorem existsUnique_isDampedStationary {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (π₀ : ι → ℝ) :
    ∃! π : ι → ℝ, IsDampedStationary α π₀ P π :=
  ⟨dampedStationaryDist α π₀ P,
    isDampedStationary_dampedStationaryDist hα_pos hα_le hP π₀,
    fun π hπ ↦
      (isDampedStationary_iff_eq_dampedStationaryDist hα_pos hα_le hP π₀ π).mp hπ⟩

/-! ### Truncated damped power series and `ℓ¹` approximation bounds -/

/-- The unnormalized degree-`N` damped power sum
`α • ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀)`. -/
def dampedPowerSum (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ) (N : ℕ) : ι → ℝ :=
  α • ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀)

/-- Definitional formula for `Matrix.dampedPowerSum`. -/
theorem dampedPowerSum_def (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ) (N : ℕ) :
    dampedPowerSum α π₀ P N =
      α • ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀) :=
  rfl

/-- At `N = 0`, `Matrix.dampedPowerSum` equals `α • π₀`. -/
@[simp, grind =]
theorem dampedPowerSum_zero (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ) :
    dampedPowerSum α π₀ P 0 = α • π₀ := by
  simp [dampedPowerSum_def]

/-- The Nemirovski–Nesterov normalized truncated damped power series
`(α / (1 - (1 - α) ^ (N + 1))) • ∑ i < N + 1, (1 - α) ^ i • ((P ^ i) *ᵥ π₀)`. -/
noncomputable def truncatedDampedSeries (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ)
    (N : ℕ) : ι → ℝ :=
  (α / (1 - (1 - α) ^ (N + 1))) •
    ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀)

/-- Definitional formula for `Matrix.truncatedDampedSeries`. -/
theorem truncatedDampedSeries_def (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ) (N : ℕ) :
    truncatedDampedSeries α π₀ P N =
      (α / (1 - (1 - α) ^ (N + 1))) •
        ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀) :=
  rfl

/-- Relation between `Matrix.truncatedDampedSeries` and `Matrix.dampedPowerSum`. -/
theorem truncatedDampedSeries_eq_inv_smul_dampedPowerSum (α : ℝ) (π₀ : ι → ℝ)
    (P : Matrix ι ι ℝ) (N : ℕ) :
    truncatedDampedSeries α π₀ P N =
      (1 - (1 - α) ^ (N + 1))⁻¹ • dampedPowerSum α π₀ P N := by
  rw [truncatedDampedSeries_def, dampedPowerSum_def, smul_smul, div_eq_inv_mul]

/-- Exact telescoping identity for the damped resolvent applied to `Matrix.dampedPowerSum`. -/
theorem one_sub_smul_mulVec_dampedPowerSum (α : ℝ) (π₀ : ι → ℝ) (P : Matrix ι ι ℝ)
    (N : ℕ) :
    ((1 : Matrix ι ι ℝ) - (1 - α) • P) *ᵥ dampedPowerSum α π₀ P N =
      α • (π₀ - (1 - α) ^ (N + 1) • ((P ^ (N + 1)) *ᵥ π₀)) := by
  set S : ι → ℝ := ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀)
  have htele :
      S - (1 - α) • (P *ᵥ S) = π₀ - (1 - α) ^ (N + 1) • ((P ^ (N + 1)) *ᵥ π₀) := by
    have hPS : (1 - α) • (P *ᵥ S) =
        ∑ i ∈ Finset.range (N + 1), (1 - α) ^ (i + 1) • ((P ^ (i + 1)) *ᵥ π₀) := by
      simp only [S, mulVec_sum, Finset.smul_sum, mulVec_smul, mulVec_mulVec, smul_smul,
        pow_succ']
    rw [hPS]
    have hsplit : ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀) =
        π₀ + ∑ i ∈ Finset.range N, (1 - α) ^ (i + 1) • ((P ^ (i + 1)) *ᵥ π₀) := by
      rw [Finset.sum_range_succ', pow_zero, pow_zero, one_mulVec, one_smul, add_comm]
    have hshift :
        ∑ i ∈ Finset.range (N + 1), (1 - α) ^ (i + 1) • ((P ^ (i + 1)) *ᵥ π₀) =
          (∑ i ∈ Finset.range N, (1 - α) ^ (i + 1) • ((P ^ (i + 1)) *ᵥ π₀)) +
            (1 - α) ^ (N + 1) • ((P ^ (N + 1)) *ᵥ π₀) :=
      Finset.sum_range_succ _ N
    rw [show S = ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i • ((P ^ i) *ᵥ π₀) from rfl,
      hsplit, hshift]
    abel
  rw [dampedPowerSum_def, mulVec_smul, sub_mulVec, one_mulVec, smul_mulVec, htele]

private lemma one_sub_pow_pos_of_pos_of_le_one {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (N : ℕ) : 0 < 1 - (1 - α) ^ (N + 1) := by
  have hpow_lt : (1 - α) ^ (N + 1) < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero N)
  linarith

private lemma geom_sum_one_sub_eq {α : ℝ} (hα_ne : α ≠ 0) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (1 - α) ^ i = (1 - (1 - α) ^ (N + 1)) / α := by
  have h := geom_sum_mul_neg (1 - α) (N + 1)
  have hsub : 1 - (1 - α) = α := by ring
  rw [hsub] at h
  exact (eq_div_iff hα_ne).mpr h

private lemma inv_one_sub_smul_comm_pow {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (k : ℕ) :
    ((1 : Matrix ι ι ℝ) - (1 - α) • P)⁻¹ * P ^ k =
      P ^ k * ((1 : Matrix ι ι ℝ) - (1 - α) • P)⁻¹ := by
  set M : Matrix ι ι ℝ := 1 - (1 - α) • P
  have hdet : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isUnit_one_sub_smul_of_mem_colStochastic hα_pos hα_le hP)
  have hcomm : M * P ^ k = P ^ k * M := by
    simp only [M, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm, pow_mul_comm']
  calc
    M⁻¹ * P ^ k = M⁻¹ * (P ^ k * (M * M⁻¹)) := by
      rw [mul_nonsing_inv M hdet, Matrix.mul_one]
    _ = M⁻¹ * ((P ^ k * M) * M⁻¹) := by rw [Matrix.mul_assoc]
    _ = M⁻¹ * ((M * P ^ k) * M⁻¹) := by rw [← hcomm]
    _ = (M⁻¹ * M) * (P ^ k * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = P ^ k * M⁻¹ := by rw [nonsing_inv_mul M hdet, Matrix.one_mul]

/-- Exact remainder formula for `Matrix.dampedPowerSum`:
`dampedPowerSum α π₀ P N = π - (1 - α) ^ (N + 1) • ((P ^ (N + 1)) *ᵥ π)` for
`π = dampedStationaryDist α π₀ P`. -/
theorem dampedPowerSum_eq_dampedStationaryDist_sub {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (π₀ : ι → ℝ) (N : ℕ) :
    dampedPowerSum α π₀ P N =
      dampedStationaryDist α π₀ P -
        (1 - α) ^ (N + 1) • ((P ^ (N + 1)) *ᵥ dampedStationaryDist α π₀ P) := by
  set M : Matrix ι ι ℝ := 1 - (1 - α) • P
  have hdet : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isUnit_one_sub_smul_of_mem_colStochastic hα_pos hα_le hP)
  have htele := congr_arg (M⁻¹ *ᵥ ·) (one_sub_smul_mulVec_dampedPowerSum α π₀ P N)
  rw [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec] at htele
  rw [htele, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec,
    inv_one_sub_smul_comm_pow hα_pos hα_le hP (N + 1), ← mulVec_mulVec, smul_sub,
    dampedStationaryDist_def, mulVec_smul, smul_comm α ((1 - α) ^ (N + 1))]

/-- When `π₀` is a probability vector, `Matrix.dampedPowerSum α π₀ P N` is entrywise
nonnegative with coordinate sum `1 - (1 - α) ^ (N + 1)`. -/
private lemma dampedPowerSum_nonneg_and_sum {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) {π₀ : ι → ℝ}
    (hπ₀ : IsProbVec π₀) (N : ℕ) :
    (∀ i, 0 ≤ dampedPowerSum α π₀ P N i) ∧
      ∑ i, dampedPowerSum α π₀ P N i = 1 - (1 - α) ^ (N + 1) := by
  have hterm_prob : ∀ k : ℕ, IsProbVec ((P ^ k) *ᵥ π₀) := fun k ↦
    hπ₀.mulVec_of_mem_colStochastic (Submonoid.pow_mem (colStochastic ℝ ι) hP k)
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [dampedPowerSum_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg hα_pos.le (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_nonneg (by linarith) k) ((hterm_prob k).nonneg i))
  · simp only [dampedPowerSum_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner :
        ∑ k ∈ Finset.range (N + 1), ∑ i : ι, (1 - α) ^ k * ((P ^ k) *ᵥ π₀) i =
          ∑ k ∈ Finset.range (N + 1), (1 - α) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, (hterm_prob k).sum_eq_one, mul_one]
    rw [hinner, geom_sum_one_sub_eq hα_pos.ne', mul_div_cancel₀ _ hα_pos.ne']

/-- The normalized truncated damped power series is a probability vector whenever `0 < α ≤ 1`,
`P ∈ colStochastic ℝ ι`, and `π₀` is a probability vector. -/
theorem isProbVec_truncatedDampedSeries {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) {π₀ : ι → ℝ}
    (hπ₀ : IsProbVec π₀) (N : ℕ) :
    IsProbVec (truncatedDampedSeries α π₀ P N) := by
  have hden : 0 < 1 - (1 - α) ^ (N + 1) := one_sub_pow_pos_of_pos_of_le_one hα_pos hα_le N
  have ⟨hnn, hsum⟩ := dampedPowerSum_nonneg_and_sum hα_pos hα_le hP hπ₀ N
  rw [truncatedDampedSeries_eq_inv_smul_dampedPowerSum]
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hden.le) (hnn i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hden.ne']

/-- Every normalized truncated damped series vector has unit `ℓ¹` norm. -/
theorem l1Norm_truncatedDampedSeries_eq_one {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) {π₀ : ι → ℝ}
    (hπ₀ : IsProbVec π₀) (N : ℕ) :
    l1Norm (truncatedDampedSeries α π₀ P N) = 1 :=
  (isProbVec_truncatedDampedSeries hα_pos hα_le hP hπ₀ N).l1Norm_eq_one

private lemma tendsto_one_sub_pow_succ_zero {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ (1 - α) ^ (N + 1)) atTop (nhds 0) :=
  (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 - α by linarith)
      (show (1 : ℝ) - α < 1 by linarith))

private lemma tendsto_dampedPowerSum {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (π₀ : ι → ℝ) :
    Tendsto (fun N : ℕ ↦ dampedPowerSum α π₀ P N) atTop
      (nhds (dampedStationaryDist α π₀ P)) := by
  have hcoord : ∀ i : ι, Tendsto (fun N : ℕ ↦ dampedPowerSum α π₀ P N i) atTop
      (nhds (dampedStationaryDist α π₀ P i)) := fun i ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : ∀ N : ℕ,
        ‖dampedPowerSum α π₀ P N i - dampedStationaryDist α π₀ P i‖ ≤
          (1 - α) ^ (N + 1) * l1Norm (dampedStationaryDist α π₀ P) := fun N ↦ by
      rw [dampedPowerSum_eq_dampedStationaryDist_sub hα_pos hα_le hP π₀ N, Pi.sub_apply,
        sub_sub_cancel_left, norm_neg, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
      calc
        |((P ^ (N + 1)) *ᵥ dampedStationaryDist α π₀ P) i|
            ≤ l1Norm ((P ^ (N + 1)) *ᵥ dampedStationaryDist α π₀ P) := by
          rw [l1Norm_def]
          exact Finset.single_le_sum
            (f := fun j ↦ |((P ^ (N + 1)) *ᵥ dampedStationaryDist α π₀ P) j|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
        _ ≤ l1Norm (dampedStationaryDist α π₀ P) :=
          l1Norm_pow_mulVec_le_of_mem_colStochastic hP (N + 1) _
    have hrhs :
        Tendsto (fun N : ℕ ↦ (1 - α) ^ (N + 1) * l1Norm (dampedStationaryDist α π₀ P))
          atTop (nhds 0) := by
      simpa using (tendsto_one_sub_pow_succ_zero hα_pos hα_le).mul_const
        (l1Norm (dampedStationaryDist α π₀ P))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hupper hrhs
  exact tendsto_pi_nhds.mpr hcoord

/-- **Probability-vector preservation**: for `0 < α ≤ 1`, `P ∈ colStochastic ℝ ι`, and a
probability vector `π₀`, the unique damped stationary distribution
`dampedStationaryDist α π₀ P` is a probability vector. -/
theorem isProbVec_dampedStationaryDist {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) {π₀ : ι → ℝ}
    (hπ₀ : IsProbVec π₀) :
    IsProbVec (dampedStationaryDist α π₀ P) := by
  have htend := tendsto_dampedPowerSum hα_pos hα_le hP π₀
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : Tendsto (fun N : ℕ ↦ dampedPowerSum α π₀ P N i) atTop
        (nhds (dampedStationaryDist α π₀ P i)) :=
      (tendsto_pi_nhds.mp htend) i
    exact ge_of_tendsto' hi fun N ↦ (dampedPowerSum_nonneg_and_sum hα_pos hα_le hP hπ₀ N).1 i
  · have hsum_cont : Continuous (fun v : ι → ℝ ↦ ∑ i, v i) := by fun_prop
    have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ i, dampedPowerSum α π₀ P N i) atTop
        (nhds (∑ i, dampedStationaryDist α π₀ P i)) :=
      (hsum_cont.tendsto _).comp htend
    have hval_tend : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (1 - α) ^ (N + 1)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_sub_pow_succ_zero hα_pos hα_le)
    have hsum_eq : (fun N : ℕ ↦ ∑ i, dampedPowerSum α π₀ P N i) =
        fun N : ℕ ↦ 1 - (1 - α) ^ (N + 1) :=
      funext fun N ↦ (dampedPowerSum_nonneg_and_sum hα_pos hα_le hP hπ₀ N).2
    rw [hsum_eq] at hsum_tend
    exact tendsto_nhds_unique hsum_tend hval_tend

/-- The damped stationary distribution has unit `ℓ¹` norm. -/
theorem l1Norm_dampedStationaryDist_eq_one {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) {π₀ : ι → ℝ}
    (hπ₀ : IsProbVec π₀) :
    l1Norm (dampedStationaryDist α π₀ P) = 1 :=
  (isProbVec_dampedStationaryDist hα_pos hα_le hP hπ₀).l1Norm_eq_one

/-- Geometric `ℓ¹` error bound for the unnormalized damped power sum:
`l1Norm (dampedPowerSum α π₀ P N - dampedStationaryDist α π₀ P) ≤ (1 - α) ^ (N + 1)`. -/
theorem l1Norm_dampedPowerSum_sub_dampedStationaryDist_le {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1) {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {π₀ : ι → ℝ} (hπ₀ : IsProbVec π₀) (N : ℕ) :
    l1Norm (dampedPowerSum α π₀ P N - dampedStationaryDist α π₀ P) ≤
      (1 - α) ^ (N + 1) := by
  rw [dampedPowerSum_eq_dampedStationaryDist_sub hα_pos hα_le hP π₀ N,
    sub_sub_cancel_left, l1Norm_neg, l1Norm_smul, abs_of_nonneg (pow_nonneg (by linarith) _)]
  calc
    (1 - α) ^ (N + 1) * l1Norm ((P ^ (N + 1)) *ᵥ dampedStationaryDist α π₀ P)
        ≤ (1 - α) ^ (N + 1) * l1Norm (dampedStationaryDist α π₀ P) :=
      mul_le_mul_of_nonneg_left
        (l1Norm_pow_mulVec_le_of_mem_colStochastic hP (N + 1) _) (pow_nonneg (by linarith) _)
    _ = (1 - α) ^ (N + 1) := by
      rw [l1Norm_dampedStationaryDist_eq_one hα_pos hα_le hP hπ₀, mul_one]

/-- **Nemirovski–Nesterov geometric `ℓ¹` error bound** for the normalized truncated damped
power series:
`l1Norm (truncatedDampedSeries α π₀ P N - π) ≤ 2 * (1 - α) ^ (N + 1)` for
`π = dampedStationaryDist α π₀ P`. -/
theorem l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1) {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {π₀ : ι → ℝ} (hπ₀ : IsProbVec π₀) (N : ℕ) :
    l1Norm (truncatedDampedSeries α π₀ P N - dampedStationaryDist α π₀ P) ≤
      2 * (1 - α) ^ (N + 1) := by
  set s := dampedPowerSum α π₀ P N
  set t := truncatedDampedSeries α π₀ P N
  set π := dampedStationaryDist α π₀ P
  set q := (1 - α) ^ (N + 1)
  have hq_nn : 0 ≤ q := pow_nonneg (by linarith) _
  have hden : 0 < 1 - q := one_sub_pow_pos_of_pos_of_le_one hα_pos hα_le N
  have hts : t - s = q • t := by
    have ht_eq : t = (1 - q)⁻¹ • s :=
      truncatedDampedSeries_eq_inv_smul_dampedPowerSum α π₀ P N
    have hsmul : (1 - q) • t = s := by
      rw [ht_eq, smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
    rw [← hsmul, sub_smul, one_smul, sub_sub_cancel]
  have hsplit : t - π = (t - s) + (s - π) := by abel
  calc
    l1Norm (t - π) ≤ l1Norm (t - s) + l1Norm (s - π) := by
      rw [hsplit]; exact l1Norm_add_le _ _
    _ = q * l1Norm t + l1Norm (s - π) := by rw [hts, l1Norm_smul, abs_of_nonneg hq_nn]
    _ ≤ q * 1 + q := add_le_add
      (le_of_eq (by rw [l1Norm_truncatedDampedSeries_eq_one hα_pos hα_le hP hπ₀]))
      (l1Norm_dampedPowerSum_sub_dampedStationaryDist_le hα_pos hα_le hP hπ₀ N)
    _ = 2 * q := by ring

/-- **Logarithmic truncation complexity (`N + 1` form)**: if
`Real.log (2 / Δ) / α ≤ (N : ℝ) + 1`, then
`l1Norm (truncatedDampedSeries α π₀ P N - dampedStationaryDist α π₀ P) ≤ Δ`. -/
theorem l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le_of_log_le {α Δ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hΔ : 0 < Δ) {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) {π₀ : ι → ℝ} (hπ₀ : IsProbVec π₀) {N : ℕ}
    (hN : Real.log (2 / Δ) / α ≤ (N : ℝ) + 1) :
    l1Norm (truncatedDampedSeries α π₀ P N - dampedStationaryDist α π₀ P) ≤ Δ := by
  refine (l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le
    hα_pos hα_le hP hπ₀ N).trans ?_
  have h1 : 1 - α ≤ Real.exp (-α) := by
    have := Real.add_one_le_exp (-α)
    linarith
  have h2 : (1 - α) ^ (N + 1) ≤ Real.exp (-α * ((N : ℝ) + 1)) := by
    calc
      (1 - α) ^ (N + 1) ≤ (Real.exp (-α)) ^ (N + 1) :=
        pow_le_pow_left₀ (by linarith) h1 (N + 1)
      _ = Real.exp (((N + 1 : ℕ) : ℝ) * (-α)) := (Real.exp_natCast_mul (N + 1) (-α)).symm
      _ = Real.exp (-α * ((N : ℝ) + 1)) := by push_cast; ring_nf
  have h3 : -α * ((N : ℝ) + 1) ≤ -Real.log (2 / Δ) := by
    have hmul : Real.log (2 / Δ) ≤ α * ((N : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left hN hα_pos.le
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
    linarith
  calc
    2 * (1 - α) ^ (N + 1) ≤ 2 * Real.exp (-α * ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 2 * Real.exp (-Real.log (2 / Δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by norm_num)
    _ = Δ := by
      rw [Real.exp_neg, Real.exp_log (div_pos two_pos hΔ)]
      field_simp

/-- **Logarithmic truncation complexity (`N` form)**: if `Real.log (2 / Δ) / α ≤ (N : ℝ)`,
then `l1Norm (truncatedDampedSeries α π₀ P N - dampedStationaryDist α π₀ P) ≤ Δ`. -/
theorem l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le_of_log_le_nat {α Δ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hΔ : 0 < Δ) {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) {π₀ : ι → ℝ} (hπ₀ : IsProbVec π₀) {N : ℕ}
    (hN : Real.log (2 / Δ) / α ≤ (N : ℝ)) :
    l1Norm (truncatedDampedSeries α π₀ P N - dampedStationaryDist α π₀ P) ≤ Δ :=
  l1Norm_truncatedDampedSeries_sub_dampedStationaryDist_le_of_log_le hα_pos hα_le hΔ hP hπ₀
    (hN.trans (by linarith))

/-- Convergence of the normalized truncated damped power series to `dampedStationaryDist α π₀ P`
as `N → ∞`. -/
theorem tendsto_truncatedDampedSeries {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (π₀ : ι → ℝ) :
    Tendsto (fun N : ℕ ↦ truncatedDampedSeries α π₀ P N) atTop
      (nhds (dampedStationaryDist α π₀ P)) := by
  have hden : Tendsto (fun N : ℕ ↦ (1 - (1 - α) ^ (N + 1))⁻¹) atTop (nhds (1 : ℝ)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (1 - α) ^ (N + 1)) atTop (nhds (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_sub_pow_succ_zero hα_pos hα_le)
    simpa using h1.inv₀ one_ne_zero
  have hsmul := hden.smul (tendsto_dampedPowerSum hα_pos hα_le hP π₀)
  simpa only [truncatedDampedSeries_eq_inv_smul_dampedPowerSum, one_smul] using hsmul

/-- Concrete nontrivial `2 × 2` witness: with damping `α = 1/2`, column-stochastic swap matrix
`P`, and `π₀ = (1, 0)`, the damped stationary distribution is `(2/3, 1/3)` and is a probability
vector. -/
theorem exists_dampedStationaryDist_fin_two_witness :
    ∃ (α : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (π₀ : Fin 2 → ℝ),
      0 < α ∧ α < 1 ∧ P ∈ colStochastic ℝ (Fin 2) ∧ IsProbVec π₀ ∧
        IsProbVec (dampedStationaryDist α π₀ P) ∧
        dampedStationaryDist α π₀ P 0 = 2 / 3 ∧
        dampedStationaryDist α π₀ P 1 = 1 / 3 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then 0 else 1
  let π₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3
  have hP : P ∈ colStochastic ℝ (Fin 2) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ by by_cases h : i = j <;> simp [P, h], fun j ↦ ?_⟩
    fin_cases j <;> simp [P]
  have hπ₀ : IsProbVec π₀ := ⟨fun i ↦ by fin_cases i <;> simp [π₀], by simp [π₀]⟩
  have hfix : IsDampedStationary (1 / 2) π₀ P π := by
    rw [isDampedStationary_iff]
    ext i
    fin_cases i <;> simp [π, π₀, P, mulVec, dotProduct] <;> norm_num
  have hstat : π = dampedStationaryDist (1 / 2) π₀ P :=
    (isDampedStationary_iff_eq_dampedStationaryDist (by norm_num) (by norm_num) hP π₀ π).mp hfix
  refine ⟨1 / 2, P, π₀, by norm_num, by norm_num, hP, hπ₀,
    isProbVec_dampedStationaryDist (by norm_num) (by norm_num) hP hπ₀, ?_, ?_⟩
  · rw [← hstat]; simp [π]
  · rw [← hstat]; simp [π]

/-- Hypothesis-sharpness counterexample at `α = 0`: for every nonempty finite index set `ι` and
every `P ∈ colStochastic ℝ ι`, `1 - (1 - 0) • P = 1 - P` is never a unit. -/
theorem not_isUnit_one_sub_colStochastic_at_zero [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ colStochastic ℝ ι) :
    ¬ IsUnit ((1 : Matrix ι ι ℝ) - (1 - (0 : ℝ)) • P) := by
  intro hu
  have hdet : IsUnit ((1 : Matrix ι ι ℝ) - P).det := by
    simpa using ((1 : Matrix ι ι ℝ) - (1 - (0 : ℝ)) • P).isUnit_iff_isUnit_det.mp hu
  have hvec : (1 : ι → ℝ) ᵥ* ((1 : Matrix ι ι ℝ) - P) = 0 := by
    rw [vecMul_sub, vecMul_one, one_vecMul_of_mem_colStochastic hP, sub_self]
  have h1 : (1 : ι → ℝ) = 0 := by
    have hmul := congr_arg (· ᵥ* ((1 : Matrix ι ι ℝ) - P)⁻¹) hvec
    rw [vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one, zero_vecMul] at hmul
    exact hmul
  have h0 := congr_fun h1 (Classical.arbitrary ι)
  simp at h0

end DampedResolvent

/-! ### Positive-part quadratic perturbation and row-bounded matrix operator bounds -/

section PosPartVec

variable {ι : Type*}

/-- Entrywise positive-part projection `(posPartVec x) i = max (x i) 0`. -/
def posPartVec (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (x i) 0

/-- Definitional formula for `Matrix.posPartVec`. -/
theorem posPartVec_def (x : ι → ℝ) : posPartVec x = fun i ↦ max (x i) 0 :=
  rfl

/-- Coordinate evaluation of `Matrix.posPartVec`. -/
@[simp, grind =]
theorem posPartVec_apply (x : ι → ℝ) (i : ι) : posPartVec x i = max (x i) 0 :=
  rfl

/-- The positive part of the zero vector is zero. -/
@[simp, grind =]
theorem posPartVec_zero : posPartVec (0 : ι → ℝ) = 0 := by
  ext i; simp

/-- Every coordinate of `Matrix.posPartVec x` is nonnegative. -/
theorem posPartVec_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ posPartVec x i :=
  le_max_right (x i) 0

end PosPartVec

section PosPartAndRowBounded

variable {ι κ : Type*} [Fintype ι]

/-- Squared `ℓ²` norm of the positive part of `x`: `∑ i, (max (x i) 0) ^ 2`. -/
def posPartSqNorm (x : ι → ℝ) : ℝ :=
  ∑ i, (max (x i) 0) ^ 2

/-- Definitional formula for `Matrix.posPartSqNorm`. -/
theorem posPartSqNorm_def (x : ι → ℝ) : posPartSqNorm x = ∑ i, (max (x i) 0) ^ 2 :=
  rfl

/-- `Matrix.posPartSqNorm` of the zero vector is `0`. -/
@[simp, grind =]
theorem posPartSqNorm_zero : posPartSqNorm (0 : ι → ℝ) = 0 := by
  simp [posPartSqNorm_def]

/-- `Matrix.posPartSqNorm` is always nonnegative. -/
theorem posPartSqNorm_nonneg (x : ι → ℝ) : 0 ≤ posPartSqNorm x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `Matrix.posPartSqNorm` equals the sum of squared coordinates of `Matrix.posPartVec`. -/
theorem posPartSqNorm_eq_sum_posPartVec_sq (x : ι → ℝ) :
    posPartSqNorm x = ∑ i, (posPartVec x i) ^ 2 :=
  rfl

/-- Nonexpansiveness of the positive-part map `t ↦ max t 0`: `|max a 0 - max b 0| ≤ |a - b|`. -/
theorem abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| :=
  abs_max_sub_max_le_abs a b 0

/-- **Positive-part quadratic perturbation bound**:
`|posPartSqNorm u - posPartSqNorm v| ≤ √(∑ i, (u i - v i) ^ 2) * (√(∑ i, (u i) ^ 2) +
√(∑ i, (v i) ^ 2))`. -/
theorem abs_posPartSqNorm_sub_le (u v : ι → ℝ) :
    |posPartSqNorm u - posPartSqNorm v| ≤
      √(∑ i, (u i - v i) ^ 2) * (√(∑ i, (u i) ^ 2) + √(∑ i, (v i) ^ 2)) := by
  have hmax_le_abs : ∀ t : ℝ, max t 0 ≤ |t| := fun t ↦ max_le (le_abs_self t) (abs_nonneg t)
  have hdiff : posPartSqNorm u - posPartSqNorm v =
      ∑ i, (max (u i) 0 - max (v i) 0) * (max (u i) 0 + max (v i) 0) := by
    rw [posPartSqNorm_def, posPartSqNorm_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : ∀ i : ι,
      |(max (u i) 0 - max (v i) 0) * (max (u i) 0 + max (v i) 0)| ≤
        |u i - v i| * |u i| + |u i - v i| * |v i| := fun i ↦ by
    have hsum_nn : 0 ≤ max (u i) 0 + max (v i) 0 :=
      add_nonneg (le_max_right (u i) 0) (le_max_right (v i) 0)
    rw [abs_mul, abs_of_nonneg hsum_nn]
    calc
      |max (u i) 0 - max (v i) 0| * (max (u i) 0 + max (v i) 0)
          ≤ |u i - v i| * (|u i| + |v i|) :=
        mul_le_mul (abs_max_zero_sub_max_zero_le (u i) (v i))
          (add_le_add (hmax_le_abs (u i)) (hmax_le_abs (v i))) hsum_nn (abs_nonneg _)
      _ = |u i - v i| * |u i| + |u i - v i| * |v i| := mul_add _ _ _
  have hcs_u : ∑ i, |u i - v i| * |u i| ≤
      √(∑ i, (u i - v i) ^ 2) * √(∑ i, (u i) ^ 2) := by
    simpa only [sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |u i - v i|) (fun i ↦ |u i|)
  have hcs_v : ∑ i, |u i - v i| * |v i| ≤
      √(∑ i, (u i - v i) ^ 2) * √(∑ i, (v i) ^ 2) := by
    simpa only [sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |u i - v i|) (fun i ↦ |v i|)
  calc
    |posPartSqNorm u - posPartSqNorm v|
        ≤ ∑ i, |(max (u i) 0 - max (v i) 0) * (max (u i) 0 + max (v i) 0)| := by
          rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|u i - v i| * |u i| + |u i - v i| * |v i|) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i, |u i - v i| * |u i|) + ∑ i, |u i - v i| * |v i| := Finset.sum_add_distrib
    _ ≤ √(∑ i, (u i - v i) ^ 2) * √(∑ i, (u i) ^ 2) +
          √(∑ i, (u i - v i) ^ 2) * √(∑ i, (v i) ^ 2) := add_le_add hcs_u hcs_v
    _ = √(∑ i, (u i - v i) ^ 2) * (√(∑ i, (u i) ^ 2) + √(∑ i, (v i) ^ 2)) :=
      (mul_add _ _ _).symm

/-- **Row-bounded `ℓ² → ℓ²` operator bound**: if every row of `A : Matrix κ ι ℝ` has
squared `ℓ²` norm at most `c` (`0 ≤ c`), then
`√(∑ k, ((A *ᵥ x) k) ^ 2) ≤ √(c * Fintype.card κ) * √(∑ j, (x j) ^ 2)`. -/
theorem l2Norm_mulVec_le_of_row_sq_sum_le [Fintype κ] {A : Matrix κ ι ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hrow : ∀ k : κ, ∑ j : ι, (A k j) ^ 2 ≤ c) (x : ι → ℝ) :
    √(∑ k, ((A *ᵥ x) k) ^ 2) ≤ √(c * Fintype.card κ) * √(∑ j, (x j) ^ 2) := by
  have hx_nn : 0 ≤ ∑ j : ι, (x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ∑ k : κ, ((A *ᵥ x) k) ^ 2 ≤ (c * Fintype.card κ) * ∑ j : ι, (x j) ^ 2 := by
    calc
      ∑ k : κ, ((A *ᵥ x) k) ^ 2
          ≤ ∑ k : κ, (∑ j : ι, (A k j) ^ 2) * (∑ j : ι, (x j) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A k) x
      _ ≤ ∑ _k : κ, c * (∑ j : ι, (x j) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hrow k) hx_nn
      _ = (c * Fintype.card κ) * ∑ j : ι, (x j) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [← Real.sqrt_mul (mul_nonneg hc (Nat.cast_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- **Row-bounded `ℓ¹ → ℓ²` operator bound**: if every row of `A : Matrix κ ι ℝ` has
squared `ℓ²` norm at most `c` (`0 ≤ c`), then
`√(∑ k, ((A *ᵥ x) k) ^ 2) ≤ √(c * Fintype.card κ) * l1Norm x`. -/
theorem l2Norm_mulVec_le_l1Norm_of_row_sq_sum_le [Fintype κ] {A : Matrix κ ι ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hrow : ∀ k : κ, ∑ j : ι, (A k j) ^ 2 ≤ c) (x : ι → ℝ) :
    √(∑ k, ((A *ᵥ x) k) ^ 2) ≤ √(c * Fintype.card κ) * l1Norm x :=
  (l2Norm_mulVec_le_of_row_sq_sum_le hc hrow x).trans
    (mul_le_mul_of_nonneg_left (l2Norm_le_l1Norm x) (Real.sqrt_nonneg _))

end PosPartAndRowBounded

end Matrix
