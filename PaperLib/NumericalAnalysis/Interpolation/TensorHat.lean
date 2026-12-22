module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Multidimensional $\mathbb{Q}_1$ Tensor-Product Hat Interpolation

This module develops reusable multidimensional regular-grid $\mathbb{Q}_1$ tensor-product hat
(multilinear) interpolation on `ι → ℝ` for any finite index type `[Fintype ι]`, together with
coordinate splitting along `e : ι₁ ⊕ ι₂ ≃ ι` and `Fin (r + s)`.

## Main declarations

- **1D hat (`hat1D`)**: `hat1D`, `hat1D_nonneg`, `hat1D_le_one`, `hat1D_neg`, `hat1D_zero`,
  `hat1D_eq_zero_iff`, `hat1D_eq_zero_of_one_le_abs`, `hat1D_pos_iff`, `hat1D_ne_zero_iff`,
  `hat1D_eq_one_sub_abs_of_abs_le_one`, `support_hat1D`, `tsupport_hat1D`, `abs_hat1D_sub_le`,
  `lipschitzWith_hat1D`, `continuous_hat1D`, `hat1D_intCast`,
  `hat1D_sub_floor_add_floor_add_one`, `floor_mul_hat1D_add`,
  `hat1D_sub_int_eq_zero_of_not_mem_pair`.
- **Grid nodes & tensor hat**: `gridNode`, `gridNode_add`, `gridNode_injective`, `tensorHat`,
  `tensorHat_nonneg`, `tensorHat_le_one`, `tensorHat_zero`, `tensorHat_neg`, `tensorHat_pos_iff`,
  `tensorHat_ne_zero_iff`, `tensorHat_eq_zero_of_exists_one_le_abs`, `tensorHat_comp_equiv`,
  `abs_tensorHat_sub_le_sum`, `lipschitzWith_tensorHat`, `continuous_tensorHat`, `gridTensorHat`,
  `gridTensorHat_eq_tensorHat`, `gridTensorHat_nonneg`, `gridTensorHat_le_one`,
  `gridTensorHat_pos_iff`, `gridTensorHat_eq_zero_of_abs_ge`, `gridTensorHat_eq_zero_of_dist_ge`,
  `support_gridTensorHat`, `tsupport_gridTensorHat_subset`, `gridTensorHat_gridNode_self`,
  `gridTensorHat_gridNode_of_ne`, `gridTensorHat_gridNode`, `abs_gridTensorHat_sub_le`,
  `lipschitzWith_gridTensorHat`, `continuous_gridTensorHat`.
- **Active cell & partition of unity**: `activeGridCell`, `mem_activeGridCell_iff`,
  `card_activeGridCell`, `floor_mem_activeGridCell`, `activeGridCell_nonempty`,
  `mem_activeGridCell_gridNode`, `gridTensorHat_eq_zero_of_not_mem_activeGridCell`,
  `abs_gridNode_sub_le_of_mem_activeGridCell`, `dist_gridNode_le_of_mem_activeGridCell`,
  `sum_activeGridCell_gridTensorHat`, `sum_gridTensorHat_of_subset`, `hasSum_gridTensorHat`,
  `summable_gridTensorHat`, `tsum_gridTensorHat`, `sum_activeGridCell_gridTensorHat_mul_coord`,
  `sum_activeGridCell_gridTensorHat_smul_gridNode`.
- **Interpolant (`gridTensorInterp`)**: `gridTensorInterp`, `gridTensorInterp_eq_sum_of_subset`,
  `hasSum_gridTensorHat_mul`, `summable_gridTensorHat_mul`, `gridTensorInterp_eq_tsum`,
  `gridTensorInterp_zero`, `gridTensorInterp_add`, `gridTensorInterp_smul`,
  `gridTensorInterp_sub`, `gridTensorInterp_gridNode`, `gridTensorInterp_const`,
  `gridTensorInterp_coord`, `gridTensorInterp_linearMap`, `gridTensorInterp_affineMap`,
  `gridTensorInterp_mono`, `gridTensorInterp_le_of_le`, `gridTensorInterp_mem_Icc`,
  `abs_gridTensorInterp_sub_le`, `abs_gridTensorInterp_le`, `continuous_gridTensorInterp`,
  `abs_gridTensorInterp_sub_le_of_lip`, `abs_gridTensorInterp_sub_le_of_lipschitzWith`.
- **Tensor splitting**: `joinCoords`, `joinCoords_split`, `coordSplitEquiv`,
  `gridNode_joinCoords`, `tensorHat_joinCoords`, `gridTensorHat_joinCoords`,
  `gridTensorHat_split`, `activeGridCell_joinCoords`, `gridTensorInterp_joinCoords`,
  `gridTensorInterp_joinCoords_nested`, `gridTensorInterp_joinCoords_gridNode`,
  `joinCoords_finSumFinEquiv`, `gridTensorHat_append`, `activeGridCell_append`,
  `gridTensorInterp_append`, `gridTensorInterp_append_gridNode`.
- **Witnesses**: `gridTensorInterp_witness_fin2_bilinear`,
  `gridTensorHat_sharpness_step_zero`, `gridTensorHat_sharpness_step_neg`.

## References

* Jian-Feng Cai, Jae Kyu Choi, Ke Wei, *Approximation Theory of Total Variation Minimization for
  Data Completion*, arXiv:2207.07473 (2022) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.NumericalAnalysis

section Hat1D

/-- One-dimensional piecewise linear hat function `t ↦ max (1 - |t|) 0`. -/
def hat1D (t : ℝ) : ℝ := max (1 - |t|) 0

lemma hat1D_def (t : ℝ) : hat1D t = max (1 - |t|) 0 := by rfl

/-- The one-dimensional hat function is nonnegative everywhere. -/
theorem hat1D_nonneg (t : ℝ) : 0 ≤ hat1D t := le_max_right _ _

/-- The one-dimensional hat function is bounded above by `1`. -/
theorem hat1D_le_one (t : ℝ) : hat1D t ≤ 1 :=
  max_le (by linarith [abs_nonneg t]) zero_le_one

/-- Symmetry (evenness) of the one-dimensional hat function. -/
@[simp, grind =]
theorem hat1D_neg (t : ℝ) : hat1D (-t) = hat1D t := by simp [hat1D_def]

/-- Value of the one-dimensional hat function at the origin. -/
@[simp, grind =]
theorem hat1D_zero : hat1D 0 = 1 := by simp [hat1D_def]

/-- `hat1D t = 0` if and only if `1 ≤ |t|`. -/
theorem hat1D_eq_zero_iff {t : ℝ} : hat1D t = 0 ↔ 1 ≤ |t| := by
  rw [hat1D_def, max_eq_right_iff]
  constructor <;> intro h <;> linarith

/-- `hat1D t = 0` whenever `1 ≤ |t|`. -/
theorem hat1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : hat1D t = 0 :=
  hat1D_eq_zero_iff.mpr ht

/-- `0 < hat1D t` if and only if `|t| < 1`. -/
theorem hat1D_pos_iff {t : ℝ} : 0 < hat1D t ↔ |t| < 1 := by
  rw [hat1D_def, lt_max_iff]
  simp [sub_pos]

/-- `hat1D t ≠ 0` if and only if `|t| < 1`. -/
theorem hat1D_ne_zero_iff {t : ℝ} : hat1D t ≠ 0 ↔ |t| < 1 := by
  rw [ne_eq, hat1D_eq_zero_iff, not_le]

/-- Explicit formula `hat1D t = 1 - |t|` on the closed unit interval `|t| ≤ 1`. -/
theorem hat1D_eq_one_sub_abs_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : hat1D t = 1 - |t| := by
  rw [hat1D_def, max_eq_left]
  linarith

/-- The open support of `hat1D` is the open interval `(-1, 1)`. -/
theorem support_hat1D : Function.support hat1D = Set.Ioo (-1 : ℝ) 1 := by
  ext t
  rw [Function.mem_support, hat1D_ne_zero_iff, abs_lt, Set.mem_Ioo]

/-- The topological support of `hat1D` is the closed interval `[-1, 1]`. -/
theorem tsupport_hat1D : tsupport hat1D = Set.Icc (-1 : ℝ) 1 := by
  rw [tsupport, support_hat1D, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- `hat1D` is `1`-Lipschitz in absolute value. -/
theorem abs_hat1D_sub_le (s t : ℝ) : |hat1D s - hat1D t| ≤ |s - t| := by
  have h1 : |max (1 - |s|) 0 - max (1 - |t|) 0| ≤ |(1 - |s|) - (1 - |t|)| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |(1 - |s|) - (1 - |t|)| = abs (|s| - |t|) := by
    rw [show (1 - |s|) - (1 - |t|) = -(|s| - |t|) by ring, abs_neg]
  exact h1.trans (h2.le.trans (abs_abs_sub_abs_le_abs_sub s t))

/-- `hat1D` is `1`-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_hat1D : LipschitzWith 1 hat1D := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simpa [Real.dist_eq] using abs_hat1D_sub_le s t

/-- Continuity of `hat1D`. -/
theorem continuous_hat1D : Continuous hat1D := lipschitzWith_hat1D.continuous

/-- Kronecker-delta identity for `hat1D` at integer arguments. -/
@[simp, grind =]
theorem hat1D_intCast (z : ℤ) : hat1D (z : ℝ) = if z = 0 then 1 else 0 := by
  split_ifs with hz
  · subst hz; simp
  · exact hat1D_eq_zero_of_one_le_abs (by exact_mod_cast Int.one_le_abs hz)

private lemma hat1D_sub_floor_eq (x : ℝ) :
    hat1D (x - (⌊x⌋ : ℝ)) = 1 - (x - (⌊x⌋ : ℝ)) := by
  have hlo : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hhi : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have habs : |x - (⌊x⌋ : ℝ)| = x - (⌊x⌋ : ℝ) := abs_of_nonneg (by linarith)
  rw [hat1D_eq_one_sub_abs_of_abs_le_one (by linarith), habs]

private lemma hat1D_sub_floor_add_one_eq (x : ℝ) :
    hat1D (x - ((⌊x⌋ : ℝ) + 1)) = x - (⌊x⌋ : ℝ) := by
  have hlo : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hhi : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have habs : |x - ((⌊x⌋ : ℝ) + 1)| = ((⌊x⌋ : ℝ) + 1) - x := by
    rw [abs_of_neg (by linarith)]; ring
  rw [hat1D_eq_one_sub_abs_of_abs_le_one (by linarith), habs]
  ring

/-- Univariate partition of unity on the active cell `{⌊x⌋, ⌊x⌋ + 1}`. -/
theorem hat1D_sub_floor_add_floor_add_one (x : ℝ) :
    hat1D (x - (⌊x⌋ : ℝ)) + hat1D (x - ((⌊x⌋ : ℝ) + 1)) = 1 := by
  rw [hat1D_sub_floor_eq, hat1D_sub_floor_add_one_eq]; ring

/-- Univariate linear coordinate reproduction on `{⌊x⌋, ⌊x⌋ + 1}`. -/
theorem floor_mul_hat1D_add (x : ℝ) :
    (⌊x⌋ : ℝ) * hat1D (x - (⌊x⌋ : ℝ)) +
      ((⌊x⌋ : ℝ) + 1) * hat1D (x - ((⌊x⌋ : ℝ) + 1)) = x := by
  rw [hat1D_sub_floor_eq, hat1D_sub_floor_add_one_eq]; ring

/-- Vanishing of `hat1D (x - z)` for every integer `z ∉ {⌊x⌋, ⌊x⌋ + 1}`. -/
theorem hat1D_sub_int_eq_zero_of_not_mem_pair {x : ℝ} {z : ℤ}
    (hz0 : z ≠ ⌊x⌋) (hz1 : z ≠ ⌊x⌋ + 1) : hat1D (x - (z : ℝ)) = 0 := by
  have hlo : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hhi : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  refine hat1D_eq_zero_of_one_le_abs ?_
  by_cases hlt : z < ⌊x⌋
  · have hle : (z : ℝ) ≤ (⌊x⌋ : ℝ) - 1 := by exact_mod_cast (show z ≤ ⌊x⌋ - 1 by omega)
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hge : (⌊x⌋ : ℝ) + 2 ≤ (z : ℝ) := by exact_mod_cast (show ⌊x⌋ + 2 ≤ z by omega)
    rw [abs_of_neg (by linarith)]; linarith

end Hat1D

section GridNode

variable {ι : Type*}

/-- Regular lattice node `i ↦ (z i : ℝ) * Δx` in `ι → ℝ` for mesh step `Δx` and index `z`. -/
def gridNode (Δx : ℝ) (z : ι → ℤ) : ι → ℝ := fun i ↦ (z i : ℝ) * Δx

lemma gridNode_def (Δx : ℝ) (z : ι → ℤ) : gridNode Δx z = fun i ↦ (z i : ℝ) * Δx := by rfl

@[simp, grind =]
lemma gridNode_apply (Δx : ℝ) (z : ι → ℤ) (i : ι) : gridNode Δx z i = (z i : ℝ) * Δx := by rfl

@[simp, grind =]
lemma gridNode_zero (Δx : ℝ) : gridNode (ι := ι) Δx 0 = 0 := by
  ext i; simp [gridNode_apply]

/-- Additivity of `gridNode Δx` with respect to lattice indices. -/
theorem gridNode_add (Δx : ℝ) (z w : ι → ℤ) :
    gridNode Δx (z + w) = gridNode Δx z + gridNode Δx w := by
  ext i; simp [gridNode_apply, add_mul]

/-- Injectivity of `gridNode Δx` for any nonzero mesh step `Δx ≠ 0`. -/
theorem gridNode_injective {Δx : ℝ} (hΔx : Δx ≠ 0) :
    Function.Injective (gridNode (ι := ι) Δx) := by
  intro z w h
  ext i
  exact Int.cast_injective (mul_right_cancel₀ hΔx (congr_fun h i))

end GridNode

section TensorHat

variable {ι : Type*} [Fintype ι]

/-- Unscaled multidimensional tensor-product hat function `y ↦ ∏ i, hat1D (y i)`. -/
def tensorHat (y : ι → ℝ) : ℝ := ∏ i : ι, hat1D (y i)

lemma tensorHat_def (y : ι → ℝ) : tensorHat y = ∏ i : ι, hat1D (y i) := by rfl

/-- Nonnegativity of `tensorHat`. -/
theorem tensorHat_nonneg (y : ι → ℝ) : 0 ≤ tensorHat y :=
  Finset.prod_nonneg fun i _ ↦ hat1D_nonneg (y i)

/-- Upper bound `tensorHat y ≤ 1`. -/
theorem tensorHat_le_one (y : ι → ℝ) : tensorHat y ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ hat1D_nonneg (y i)) (fun i _ ↦ hat1D_le_one (y i))

/-- Value of `tensorHat` at the origin. -/
@[simp, grind =]
theorem tensorHat_zero : tensorHat (0 : ι → ℝ) = 1 := by simp [tensorHat_def]

/-- Even symmetry of `tensorHat`. -/
@[simp, grind =]
theorem tensorHat_neg (y : ι → ℝ) : tensorHat (-y) = tensorHat y := by simp [tensorHat_def]

/-- Strict positivity of `tensorHat y` holds iff every coordinate satisfies `|y i| < 1`. -/
theorem tensorHat_pos_iff (y : ι → ℝ) : 0 < tensorHat y ↔ ∀ i, |y i| < 1 := by
  rw [tensorHat_def]
  constructor
  · intro hpos i
    by_contra h
    push Not at h
    have h0 : ∏ j : ι, hat1D (y j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hat1D_eq_zero_of_one_le_abs h)
    linarith
  · intro hall
    exact Finset.prod_pos fun i _ ↦ hat1D_pos_iff.mpr (hall i)

/-- Nonvanishing of `tensorHat y` holds iff every coordinate satisfies `|y i| < 1`. -/
theorem tensorHat_ne_zero_iff (y : ι → ℝ) : tensorHat y ≠ 0 ↔ ∀ i, |y i| < 1 := by
  rw [← tensorHat_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (tensorHat_nonneg y) h.symm, ne_of_gt⟩

/-- `tensorHat y = 0` if some coordinate satisfies `1 ≤ |y i|`. -/
theorem tensorHat_eq_zero_of_exists_one_le_abs {y : ι → ℝ} (h : ∃ i, 1 ≤ |y i|) :
    tensorHat y = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hat1D_eq_zero_of_one_le_abs hi)

/-- Reindexing invariance of `tensorHat` under an equivalence of index sets. -/
theorem tensorHat_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (y : ι₂ → ℝ) : tensorHat (y ∘ e) = tensorHat y := by
  simpa [tensorHat_def] using
    Fintype.prod_equiv e (fun i ↦ hat1D (y (e i))) (fun j ↦ hat1D (y j)) (fun _ ↦ rfl)

private lemma abs_prod_sub_prod_le {α : Type*} (s : Finset α) (a b : α → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have ha0' := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have ha1' := fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)
    have hb0' := fun i hi ↦ hb0 i (Finset.mem_insert_of_mem hi)
    have hb1' := fun i hi ↦ hb1 i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk,
      show a k * ∏ i ∈ t, a i - b k * ∏ i ∈ t, b i =
        (a k - b k) * ∏ i ∈ t, a i + b k * (∏ i ∈ t, a i - ∏ i ∈ t, b i) by ring]
    have hpa0 : 0 ≤ ∏ i ∈ t, a i := Finset.prod_nonneg ha0'
    have hpa1 : ∏ i ∈ t, a i ≤ 1 := Finset.prod_le_one₀ ha0' ha1'
    have hbk0 : 0 ≤ b k := hb0 k (Finset.mem_insert_self k t)
    have hbk1 : b k ≤ 1 := hb1 k (Finset.mem_insert_self k t)
    calc |(a k - b k) * ∏ i ∈ t, a i + b k * (∏ i ∈ t, a i - ∏ i ∈ t, b i)|
        ≤ |(a k - b k) * ∏ i ∈ t, a i| + |b k * (∏ i ∈ t, a i - ∏ i ∈ t, b i)| := abs_add_le _ _
      _ = |a k - b k| * (∏ i ∈ t, a i) + b k * |∏ i ∈ t, a i - ∏ i ∈ t, b i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpa0, abs_of_nonneg hbk0]
      _ ≤ |a k - b k| * 1 + 1 * |∏ i ∈ t, a i - ∏ i ∈ t, b i| := by gcongr
      _ ≤ |a k - b k| + ∑ i ∈ t, |a i - b i| := by
          simpa using add_le_add_left (ih ha0' ha1' hb0' hb1') |a k - b k|

/-- `ℓ¹` difference estimate for `tensorHat`. -/
theorem abs_tensorHat_sub_le_sum (y w : ι → ℝ) :
    |tensorHat y - tensorHat w| ≤ ∑ i : ι, |y i - w i| := by
  calc |tensorHat y - tensorHat w|
      ≤ ∑ i : ι, |hat1D (y i) - hat1D (w i)| :=
        abs_prod_sub_prod_le Finset.univ (fun i ↦ hat1D (y i)) (fun i ↦ hat1D (w i))
          (fun _ _ ↦ hat1D_nonneg _) (fun _ _ ↦ hat1D_le_one _)
          (fun _ _ ↦ hat1D_nonneg _) (fun _ _ ↦ hat1D_le_one _)
    _ ≤ ∑ i : ι, |y i - w i| := Finset.sum_le_sum fun i _ ↦ abs_hat1D_sub_le (y i) (w i)

/-- `tensorHat` is `|ι|`-Lipschitz with respect to the sup-norm metric on `ι → ℝ`. -/
theorem lipschitzWith_tensorHat :
    LipschitzWith (Fintype.card ι : NNReal) (tensorHat (ι := ι)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y w
  rw [Real.dist_eq]
  calc |tensorHat y - tensorHat w|
      ≤ ∑ i : ι, |y i - w i| := abs_tensorHat_sub_le_sum y w
    _ ≤ ∑ _ : ι, dist y w := Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.dist_eq] using dist_le_pi_dist y w i
    _ = (Fintype.card ι : NNReal) * dist y w := by simp

/-- Continuity of `tensorHat`. -/
theorem continuous_tensorHat : Continuous (tensorHat (ι := ι)) :=
  lipschitzWith_tensorHat.continuous

/-- Scaled regular-grid tensor-product hat basis function centered at node `z` with mesh step `Δx`:
`x ↦ ∏ i, hat1D ((x i - (z i : ℝ) * Δx) / Δx)`. -/
noncomputable def gridTensorHat (Δx : ℝ) (z : ι → ℤ) (x : ι → ℝ) : ℝ :=
  ∏ i : ι, hat1D ((x i - (z i : ℝ) * Δx) / Δx)

lemma gridTensorHat_def (Δx : ℝ) (z : ι → ℤ) (x : ι → ℝ) :
    gridTensorHat Δx z x = ∏ i : ι, hat1D ((x i - (z i : ℝ) * Δx) / Δx) := by rfl

/-- Expression of `gridTensorHat` in terms of `tensorHat` and `gridNode`. -/
theorem gridTensorHat_eq_tensorHat (Δx : ℝ) (z : ι → ℤ) (x : ι → ℝ) :
    gridTensorHat Δx z x = tensorHat (fun i ↦ (x i - gridNode Δx z i) / Δx) := by rfl

/-- Nonnegativity of `gridTensorHat`. -/
theorem gridTensorHat_nonneg (Δx : ℝ) (z : ι → ℤ) (x : ι → ℝ) : 0 ≤ gridTensorHat Δx z x :=
  tensorHat_nonneg _

/-- Upper bound `gridTensorHat Δx z x ≤ 1`. -/
theorem gridTensorHat_le_one (Δx : ℝ) (z : ι → ℤ) (x : ι → ℝ) : gridTensorHat Δx z x ≤ 1 :=
  tensorHat_le_one _

/-- For `Δx > 0`, `gridTensorHat Δx z x > 0` iff `|x i - (z i : ℝ) * Δx| < Δx` for all `i`. -/
theorem gridTensorHat_pos_iff {Δx : ℝ} (hΔx : 0 < Δx) (z : ι → ℤ) (x : ι → ℝ) :
    0 < gridTensorHat Δx z x ↔ ∀ i, |x i - (z i : ℝ) * Δx| < Δx := by
  rw [gridTensorHat_eq_tensorHat, tensorHat_pos_iff]
  refine forall_congr' fun i ↦ ?_
  rw [gridNode_apply, abs_div, abs_of_pos hΔx, div_lt_one hΔx]

/-- For `Δx > 0`, `gridTensorHat Δx z x = 0` if some coordinate has distance at least `Δx`. -/
theorem gridTensorHat_eq_zero_of_abs_ge {Δx : ℝ} (hΔx : 0 < Δx)
    {z : ι → ℤ} {x : ι → ℝ} {i : ι} (hi : Δx ≤ |x i - (z i : ℝ) * Δx|) :
    gridTensorHat Δx z x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) (hat1D_eq_zero_of_one_le_abs ?_)
  rw [abs_div, abs_of_pos hΔx, one_le_div hΔx]
  exact hi

/-- For `Δx > 0`, `gridTensorHat Δx z x = 0` whenever `dist x (gridNode Δx z) ≥ Δx`. -/
theorem gridTensorHat_eq_zero_of_dist_ge {Δx : ℝ} (hΔx : 0 < Δx)
    {z : ι → ℤ} {x : ι → ℝ} (hdist : Δx ≤ dist x (gridNode Δx z)) :
    gridTensorHat Δx z x = 0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne (gridTensorHat_nonneg Δx z x) (Ne.symm hne)
  have hlt : dist x (gridNode Δx z) < Δx := by
    rw [dist_pi_lt_iff hΔx]
    intro i
    simpa [Real.dist_eq, gridNode_apply] using (gridTensorHat_pos_iff hΔx z x).mp hpos i
  linarith

/-- For `Δx > 0`, the open support of `gridTensorHat Δx z` is the open `ℓ^∞` ball of radius `Δx`. -/
theorem support_gridTensorHat {Δx : ℝ} (hΔx : 0 < Δx) (z : ι → ℤ) :
    Function.support (gridTensorHat Δx z) = Metric.ball (gridNode Δx z) Δx := by
  ext x
  rw [Function.mem_support, Metric.mem_ball, dist_pi_lt_iff hΔx]
  constructor
  · intro hne i
    have hpos := lt_of_le_of_ne (gridTensorHat_nonneg Δx z x) (Ne.symm hne)
    simpa [Real.dist_eq, gridNode_apply] using (gridTensorHat_pos_iff hΔx z x).mp hpos i
  · intro hlt
    exact ne_of_gt ((gridTensorHat_pos_iff hΔx z x).mpr fun i ↦ by
      simpa [Real.dist_eq, gridNode_apply] using hlt i)

/-- For `Δx > 0`, the topological support of `gridTensorHat Δx z` lies in the closed ball of
radius `Δx` around `gridNode Δx z`. -/
theorem tsupport_gridTensorHat_subset {Δx : ℝ} (hΔx : 0 < Δx) (z : ι → ℤ) :
    tsupport (gridTensorHat Δx z) ⊆ Metric.closedBall (gridNode Δx z) Δx := by
  rw [tsupport, support_gridTensorHat hΔx]
  exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall

/-- Diagonal lattice value: `gridTensorHat Δx z (gridNode Δx z) = 1` for every `Δx`. -/
@[simp, grind =]
theorem gridTensorHat_gridNode_self (Δx : ℝ) (z : ι → ℤ) :
    gridTensorHat Δx z (gridNode Δx z) = 1 := by
  simp [gridTensorHat_def, gridNode_apply]

/-- Off-diagonal lattice vanishing: `gridTensorHat Δx z (gridNode Δx w) = 0` for `z ≠ w` and
`Δx ≠ 0`. -/
theorem gridTensorHat_gridNode_of_ne {Δx : ℝ} (hΔx : Δx ≠ 0) {z w : ι → ℤ} (hzw : z ≠ w) :
    gridTensorHat Δx z (gridNode Δx w) = 0 := by
  have ⟨i, hi⟩ : ∃ i, z i ≠ w i := by
    by_contra h; push Not at h; exact hzw (funext h)
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hfrac : ((w i : ℝ) * Δx - (z i : ℝ) * Δx) / Δx = ((w i - z i : ℤ) : ℝ) := by
    rw [← sub_mul, mul_div_cancel_right₀ _ hΔx]; push_cast; rfl
  rw [gridNode_apply, hfrac, hat1D_intCast, ite_eq_right (sub_ne_zero.mpr (Ne.symm hi))]

/-- Kronecker-delta identity on the regular lattice for any nonzero mesh step `Δx ≠ 0`. -/
theorem gridTensorHat_gridNode {Δx : ℝ} (hΔx : Δx ≠ 0) (z w : ι → ℤ) [Decidable (z = w)] :
    gridTensorHat Δx z (gridNode Δx w) = if z = w then 1 else 0 := by
  split_ifs with hzw
  · subst hzw; exact gridTensorHat_gridNode_self Δx z
  · exact gridTensorHat_gridNode_of_ne hΔx hzw

/-- Explicit Lipschitz difference bound for `gridTensorHat Δx z` when `Δx > 0`. -/
theorem abs_gridTensorHat_sub_le {Δx : ℝ} (hΔx : 0 < Δx) (z : ι → ℤ) (x y : ι → ℝ) :
    |gridTensorHat Δx z x - gridTensorHat Δx z y| ≤
      (Fintype.card ι : ℝ) / Δx * dist x y := by
  calc |gridTensorHat Δx z x - gridTensorHat Δx z y|
      ≤ ∑ i : ι, |(x i - (z i : ℝ) * Δx) / Δx - (y i - (z i : ℝ) * Δx) / Δx| :=
        abs_tensorHat_sub_le_sum _ _
    _ = ∑ i : ι, |x i - y i| / Δx := Finset.sum_congr rfl fun i _ ↦ by
        rw [← sub_div, show (x i - (z i : ℝ) * Δx) - (y i - (z i : ℝ) * Δx) = x i - y i by ring,
          abs_div, abs_of_pos hΔx]
    _ ≤ ∑ _ : ι, dist x y / Δx := Finset.sum_le_sum fun i _ ↦ by
        gcongr; simpa [Real.dist_eq] using dist_le_pi_dist x y i
    _ = (Fintype.card ι : ℝ) / Δx * dist x y := by simp [div_mul_eq_mul_div, mul_div_assoc]

/-- For `Δx > 0`, `gridTensorHat Δx z` is `(|ι| / Δx)`-Lipschitz. -/
theorem lipschitzWith_gridTensorHat {Δx : ℝ} (hΔx : 0 < Δx) (z : ι → ℤ) :
    LipschitzWith ((Fintype.card ι : NNReal) / Real.toNNReal Δx) (gridTensorHat Δx z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal Δx hΔx.le]
  exact abs_gridTensorHat_sub_le hΔx z x y

/-- Continuity of `x ↦ gridTensorHat Δx z x` for every `Δx` and lattice index `z`. -/
theorem continuous_gridTensorHat (Δx : ℝ) (z : ι → ℤ) : Continuous (gridTensorHat Δx z) := by
  unfold gridTensorHat
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have hi : Continuous fun x : ι → ℝ ↦ (x i - (z i : ℝ) * Δx) / Δx := by
    fun_prop
  exact continuous_hat1D.comp hi

end TensorHat

section ActiveCellAndPartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The active hypercube cell of `2 ^ |ι|` lattice indices surrounding `x` at spacing `Δx`:
all `z : ι → ℤ` with `z i ∈ {⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1}` for each coordinate `i`. -/
noncomputable def activeGridCell (Δx : ℝ) (x : ι → ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i ↦ {⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1}

lemma activeGridCell_def (Δx : ℝ) (x : ι → ℝ) :
    activeGridCell Δx x = Fintype.piFinset fun i ↦ {⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1} := by rfl

/-- Membership characterization for `activeGridCell`. -/
theorem mem_activeGridCell_iff {Δx : ℝ} {x : ι → ℝ} {z : ι → ℤ} :
    z ∈ activeGridCell Δx x ↔ ∀ i, z i = ⌊x i / Δx⌋ ∨ z i = ⌊x i / Δx⌋ + 1 := by
  simp [activeGridCell_def, Fintype.mem_piFinset]

/-- Cardinality of `activeGridCell Δx x` is `2 ^ Fintype.card ι`. -/
theorem card_activeGridCell (Δx : ℝ) (x : ι → ℝ) :
    (activeGridCell Δx x).card = 2 ^ Fintype.card ι := by
  rw [activeGridCell_def, Fintype.card_piFinset]
  have hpair : ∀ i : ι, ({⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1} : Finset ℤ).card = 2 :=
    fun i ↦ Finset.card_pair (by omega)
  simp [hpair]

/-- The floor corner `i ↦ ⌊x i / Δx⌋` lies in `activeGridCell Δx x`. -/
theorem floor_mem_activeGridCell (Δx : ℝ) (x : ι → ℝ) :
    (fun i ↦ ⌊x i / Δx⌋) ∈ activeGridCell Δx x := by simp [mem_activeGridCell_iff]

/-- `activeGridCell Δx x` is always nonempty. -/
theorem activeGridCell_nonempty (Δx : ℝ) (x : ι → ℝ) : (activeGridCell Δx x).Nonempty :=
  ⟨fun i ↦ ⌊x i / Δx⌋, floor_mem_activeGridCell Δx x⟩

/-- For `Δx ≠ 0`, a lattice index `z` lies in the active cell of its own node `gridNode Δx z`. -/
theorem mem_activeGridCell_gridNode {Δx : ℝ} (hΔx : Δx ≠ 0) (z : ι → ℤ) :
    z ∈ activeGridCell Δx (gridNode Δx z) := by
  rw [mem_activeGridCell_iff]
  intro i; left
  rw [gridNode_apply, mul_div_cancel_right₀ _ hΔx, Int.floor_intCast]

/-- For `Δx > 0`, `gridTensorHat Δx z x = 0` whenever `z ∉ activeGridCell Δx x`. -/
theorem gridTensorHat_eq_zero_of_not_mem_activeGridCell {Δx : ℝ} (hΔx : 0 < Δx)
    {z : ι → ℤ} {x : ι → ℝ} (hz : z ∉ activeGridCell Δx x) :
    gridTensorHat Δx z x = 0 := by
  rw [mem_activeGridCell_iff] at hz; push Not at hz
  obtain ⟨i, hi0, hi1⟩ := hz
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [show (x i - (z i : ℝ) * Δx) / Δx = x i / Δx - (z i : ℝ) by
    rw [sub_div, mul_div_cancel_right₀ _ hΔx.ne']]
  exact hat1D_sub_int_eq_zero_of_not_mem_pair hi0 hi1

/-- Coordinatewise distance bound `|gridNode Δx z i - x i| ≤ Δx` for active cell vertices. -/
theorem abs_gridNode_sub_le_of_mem_activeGridCell {Δx : ℝ} (hΔx : 0 < Δx)
    {z : ι → ℤ} {x : ι → ℝ} (hz : z ∈ activeGridCell Δx x) (i : ι) :
    |gridNode Δx z i - x i| ≤ Δx := by
  have hmul_le : (⌊x i / Δx⌋ : ℝ) * Δx ≤ x i := (le_div_iff₀ hΔx).mp (Int.floor_le _)
  have hmul_gt : x i < ((⌊x i / Δx⌋ : ℝ) + 1) * Δx :=
    (div_lt_iff₀ hΔx).mp (Int.lt_floor_add_one _)
  rw [gridNode_apply]
  rcases (mem_activeGridCell_iff.mp hz) i with h0 | h1
  · rw [h0, abs_of_nonpos (by linarith)]; linarith
  · rw [h1]; push_cast; rw [abs_of_pos (by linarith)]; linarith

/-- For `Δx > 0`, every vertex `z ∈ activeGridCell Δx x` satisfies
`dist (gridNode Δx z) x ≤ Δx` in the sup-norm metric. -/
theorem dist_gridNode_le_of_mem_activeGridCell {Δx : ℝ} (hΔx : 0 < Δx)
    {z : ι → ℤ} {x : ι → ℝ} (hz : z ∈ activeGridCell Δx x) :
    dist (gridNode Δx z) x ≤ Δx := by
  rw [dist_pi_le_iff hΔx.le]
  intro i
  simpa [Real.dist_eq] using abs_gridNode_sub_le_of_mem_activeGridCell hΔx hz i

private lemma sum_pair_hat1D_scaled {Δx : ℝ} (hΔx : 0 < Δx) (u : ℝ) :
    ∑ k ∈ ({⌊u / Δx⌋, ⌊u / Δx⌋ + 1} : Finset ℤ),
      hat1D ((u - (k : ℝ) * Δx) / Δx) = 1 := by
  rw [Finset.sum_pair (by omega : ⌊u / Δx⌋ ≠ ⌊u / Δx⌋ + 1)]
  rw [show (u - (⌊u / Δx⌋ : ℝ) * Δx) / Δx = u / Δx - (⌊u / Δx⌋ : ℝ) by
      rw [sub_div, mul_div_cancel_right₀ _ hΔx.ne'],
    show (u - ((⌊u / Δx⌋ + 1 : ℤ) : ℝ) * Δx) / Δx = u / Δx - ((⌊u / Δx⌋ : ℝ) + 1) by
      rw [sub_div, mul_div_cancel_right₀ _ hΔx.ne']; push_cast; rfl]
  exact hat1D_sub_floor_add_floor_add_one (u / Δx)

private lemma sum_pair_hat1D_scaled_mul {Δx : ℝ} (hΔx : 0 < Δx) (u : ℝ) :
    ∑ k ∈ ({⌊u / Δx⌋, ⌊u / Δx⌋ + 1} : Finset ℤ),
      hat1D ((u - (k : ℝ) * Δx) / Δx) * ((k : ℝ) * Δx) = u := by
  rw [Finset.sum_pair (by omega : ⌊u / Δx⌋ ≠ ⌊u / Δx⌋ + 1)]
  rw [show (u - (⌊u / Δx⌋ : ℝ) * Δx) / Δx = u / Δx - (⌊u / Δx⌋ : ℝ) by
      rw [sub_div, mul_div_cancel_right₀ _ hΔx.ne'],
    show (u - ((⌊u / Δx⌋ + 1 : ℤ) : ℝ) * Δx) / Δx = u / Δx - ((⌊u / Δx⌋ : ℝ) + 1) by
      rw [sub_div, mul_div_cancel_right₀ _ hΔx.ne']; push_cast; rfl]
  push_cast
  calc hat1D (u / Δx - (⌊u / Δx⌋ : ℝ)) * ((⌊u / Δx⌋ : ℝ) * Δx) +
        hat1D (u / Δx - ((⌊u / Δx⌋ : ℝ) + 1)) * (((⌊u / Δx⌋ : ℝ) + 1) * Δx)
      = ((⌊u / Δx⌋ : ℝ) * hat1D (u / Δx - (⌊u / Δx⌋ : ℝ)) +
          ((⌊u / Δx⌋ : ℝ) + 1) * hat1D (u / Δx - ((⌊u / Δx⌋ : ℝ) + 1))) * Δx := by ring
    _ = (u / Δx) * Δx := by rw [floor_mul_hat1D_add (u / Δx)]
    _ = u := div_mul_cancel₀ u hΔx.ne'

/-- Partition of unity over `activeGridCell Δx x` for `Δx > 0`. -/
theorem sum_activeGridCell_gridTensorHat {Δx : ℝ} (hΔx : 0 < Δx) (x : ι → ℝ) :
    ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x = 1 := by
  have hprod := (Finset.prod_univ_sum (fun i : ι ↦ ({⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1} : Finset ℤ))
    (fun i k ↦ hat1D ((x i - (k : ℝ) * Δx) / Δx))).symm
  rw [activeGridCell_def]
  change ∑ z ∈ Fintype.piFinset fun i ↦ ({⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1} : Finset ℤ),
    ∏ i : ι, hat1D ((x i - (z i : ℝ) * Δx) / Δx) = 1
  rw [hprod]
  exact Finset.prod_eq_one fun i _ ↦ sum_pair_hat1D_scaled hΔx (x i)

/-- Partition of unity over any finite set `S` containing `activeGridCell Δx x`. -/
theorem sum_gridTensorHat_of_subset {Δx : ℝ} (hΔx : 0 < Δx) {x : ι → ℝ} {S : Finset (ι → ℤ)}
    (hS : activeGridCell Δx x ⊆ S) :
    ∑ z ∈ S, gridTensorHat Δx z x = 1 := by
  rw [← Finset.sum_subset hS]
  · exact sum_activeGridCell_gridTensorHat hΔx x
  · exact fun z _ hz ↦ gridTensorHat_eq_zero_of_not_mem_activeGridCell hΔx hz

omit [DecidableEq ι] in
/-- Unconditional `HasSum` partition of unity over the lattice `ι → ℤ`. -/
theorem hasSum_gridTensorHat {Δx : ℝ} (hΔx : 0 < Δx) (x : ι → ℝ) :
    HasSum (fun z : ι → ℤ ↦ gridTensorHat Δx z x) 1 := by
  classical
  rw [← sum_activeGridCell_gridTensorHat hΔx x]
  exact hasSum_sum_of_ne_finset_zero fun z hz ↦
    gridTensorHat_eq_zero_of_not_mem_activeGridCell hΔx hz

omit [DecidableEq ι] in
/-- Summability of `z ↦ gridTensorHat Δx z x` over `ι → ℤ` for `Δx > 0`. -/
theorem summable_gridTensorHat {Δx : ℝ} (hΔx : 0 < Δx) (x : ι → ℝ) :
    Summable (fun z : ι → ℤ ↦ gridTensorHat Δx z x) :=
  (hasSum_gridTensorHat hΔx x).summable

omit [DecidableEq ι] in
/-- Series (`tsum`) partition of unity over `ι → ℤ` for `Δx > 0`. -/
theorem tsum_gridTensorHat {Δx : ℝ} (hΔx : 0 < Δx) (x : ι → ℝ) :
    ∑' z : ι → ℤ, gridTensorHat Δx z x = 1 :=
  (hasSum_gridTensorHat hΔx x).tsum_eq

/-- Affine coordinate reproduction over `activeGridCell`:
`∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * ((z i₀ : ℝ) * Δx) = x i₀`. -/
theorem sum_activeGridCell_gridTensorHat_mul_coord {Δx : ℝ} (hΔx : 0 < Δx)
    (x : ι → ℝ) (i₀ : ι) :
    ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * ((z i₀ : ℝ) * Δx) = x i₀ := by
  let f : ι → ℤ → ℝ := fun i k ↦
    if i = i₀ then hat1D ((x i - (k : ℝ) * Δx) / Δx) * ((k : ℝ) * Δx)
    else hat1D ((x i - (k : ℝ) * Δx) / Δx)
  have hprod : ∀ z : ι → ℤ,
      gridTensorHat Δx z x * ((z i₀ : ℝ) * Δx) = ∏ i : ι, f i (z i) := fun z ↦ by
    rw [gridTensorHat_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (z i)) (Finset.mem_univ i₀)]
    have herase : ∏ i ∈ Finset.univ.erase i₀, f i (z i) =
        ∏ i ∈ Finset.univ.erase i₀, hat1D ((x i - (z i : ℝ) * Δx) / Δx) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [f, Finset.ne_of_mem_erase hi]
    rw [herase]; simp only [f, ↓reduceIte]; ring
  simp_rw [hprod]
  have hps := (Finset.prod_univ_sum (fun i : ι ↦ ({⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1} : Finset ℤ)) f).symm
  rw [activeGridCell_def, hps, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hother : ∏ i ∈ Finset.univ.erase i₀,
      ∑ k ∈ ({⌊x i / Δx⌋, ⌊x i / Δx⌋ + 1} : Finset ℤ), f i k = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp only [f, Finset.ne_of_mem_erase hi, ↓reduceIte]
      exact sum_pair_hat1D_scaled hΔx (x i)
  rw [hother, mul_one]; simp only [f, ↓reduceIte]
  exact sum_pair_hat1D_scaled_mul hΔx (x i₀)

/-- Vector-valued affine reproduction:
`∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x • gridNode Δx z = x`. -/
theorem sum_activeGridCell_gridTensorHat_smul_gridNode {Δx : ℝ} (hΔx : 0 < Δx) (x : ι → ℝ) :
    ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x • gridNode Δx z = x := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridNode_apply]
  exact sum_activeGridCell_gridTensorHat_mul_coord hΔx x i

end ActiveCellAndPartition

section Interpolant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multilinear $\mathbb{Q}_1$ regular-grid interpolant of nodal values `φ : (ι → ℤ) → ℝ`. -/
noncomputable def gridTensorInterp (Δx : ℝ) (φ : (ι → ℤ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * φ z

lemma gridTensorInterp_def (Δx : ℝ) (φ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx φ x = ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * φ z := by rfl

/-- Equality with the finite sum over any `S` containing `activeGridCell Δx x`. -/
theorem gridTensorInterp_eq_sum_of_subset {Δx : ℝ} (hΔx : 0 < Δx) (φ : (ι → ℤ) → ℝ)
    {x : ι → ℝ} {S : Finset (ι → ℤ)} (hS : activeGridCell Δx x ⊆ S) :
    gridTensorInterp Δx φ x = ∑ z ∈ S, gridTensorHat Δx z x * φ z := by
  rw [gridTensorInterp_def]
  exact Finset.sum_subset hS fun z _ hz ↦ by
    rw [gridTensorHat_eq_zero_of_not_mem_activeGridCell hΔx hz, zero_mul]

/-- Unconditional `HasSum` expansion of `gridTensorInterp Δx φ x` over `ι → ℤ`. -/
theorem hasSum_gridTensorHat_mul {Δx : ℝ} (hΔx : 0 < Δx) (φ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    HasSum (fun z : ι → ℤ ↦ gridTensorHat Δx z x * φ z) (gridTensorInterp Δx φ x) := by
  rw [gridTensorInterp_def]
  exact hasSum_sum_of_ne_finset_zero fun z hz ↦ by
    rw [gridTensorHat_eq_zero_of_not_mem_activeGridCell hΔx hz, zero_mul]

omit [DecidableEq ι] in
/-- Summability of `z ↦ gridTensorHat Δx z x * φ z` over `ι → ℤ` for `Δx > 0`. -/
theorem summable_gridTensorHat_mul {Δx : ℝ} (hΔx : 0 < Δx) (φ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    Summable (fun z : ι → ℤ ↦ gridTensorHat Δx z x * φ z) := by
  classical
  exact (hasSum_gridTensorHat_mul hΔx φ x).summable

/-- Series (`tsum`) formula for `gridTensorInterp Δx φ x`. -/
theorem gridTensorInterp_eq_tsum {Δx : ℝ} (hΔx : 0 < Δx) (φ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx φ x = ∑' z : ι → ℤ, gridTensorHat Δx z x * φ z :=
  (hasSum_gridTensorHat_mul hΔx φ x).tsum_eq.symm

/-- Interpolating the zero grid function gives zero. -/
@[simp, grind =]
theorem gridTensorInterp_zero (Δx : ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx (0 : (ι → ℤ) → ℝ) x = 0 := by
  simp [gridTensorInterp_def]

/-- Additivity of `gridTensorInterp` in the nodal data. -/
theorem gridTensorInterp_add (Δx : ℝ) (φ ψ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx (φ + ψ) x = gridTensorInterp Δx φ x + gridTensorInterp Δx ψ x := by
  simp [gridTensorInterp_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `gridTensorInterp` in the nodal data. -/
theorem gridTensorInterp_smul (Δx c : ℝ) (φ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx (c • φ) x = c * gridTensorInterp Δx φ x := by
  rw [gridTensorInterp_def, gridTensorInterp_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [smul_eq_mul]; ring

/-- Difference identity for `gridTensorInterp`. -/
theorem gridTensorInterp_sub (Δx : ℝ) (φ ψ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx (φ - ψ) x = gridTensorInterp Δx φ x - gridTensorInterp Δx ψ x := by
  simp [gridTensorInterp_def, mul_sub, Finset.sum_sub_distrib]

/-- Nodal interpolation property: `gridTensorInterp Δx φ (gridNode Δx z) = φ z` for `Δx > 0`. -/
theorem gridTensorInterp_gridNode {Δx : ℝ} (hΔx : 0 < Δx) (φ : (ι → ℤ) → ℝ) (z : ι → ℤ) :
    gridTensorInterp Δx φ (gridNode Δx z) = φ z := by
  rw [gridTensorInterp_def, Finset.sum_eq_single z]
  · rw [gridTensorHat_gridNode_self, one_mul]
  · exact fun w _ hwz ↦ by rw [gridTensorHat_gridNode_of_ne hΔx.ne' hwz, zero_mul]
  · exact fun hnot ↦ absurd (mem_activeGridCell_gridNode hΔx.ne' z) hnot

/-- Exact reproduction of constant functions for `Δx > 0`. -/
theorem gridTensorInterp_const {Δx : ℝ} (hΔx : 0 < Δx) (c : ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx (fun _ ↦ c) x = c := by
  rw [gridTensorInterp_def, ← Finset.sum_mul, sum_activeGridCell_gridTensorHat hΔx, one_mul]

/-- Exact reproduction of coordinate functions for `Δx > 0`. -/
theorem gridTensorInterp_coord {Δx : ℝ} (hΔx : 0 < Δx) (i : ι) (x : ι → ℝ) :
    gridTensorInterp Δx (fun z ↦ (z i : ℝ) * Δx) x = x i :=
  sum_activeGridCell_gridTensorHat_mul_coord hΔx x i

/-- Exact reproduction of any linear functional `L : (ι → ℝ) →ₗ[ℝ] ℝ` for `Δx > 0`. -/
theorem gridTensorInterp_linearMap {Δx : ℝ} (hΔx : 0 < Δx) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx (fun z ↦ L (gridNode Δx z)) x = L x := by
  rw [gridTensorInterp_def]
  calc ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * L (gridNode Δx z)
      = ∑ z ∈ activeGridCell Δx x, L (gridTensorHat Δx z x • gridNode Δx z) :=
        Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, smul_eq_mul]
    _ = L (∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x • gridNode Δx z) := (map_sum ..).symm
    _ = L x := by rw [sum_activeGridCell_gridTensorHat_smul_gridNode hΔx x]

/-- Exact reproduction of any affine functional `A : (ι → ℝ) →ᵃ[ℝ] ℝ` for `Δx > 0`. -/
theorem gridTensorInterp_affineMap {Δx : ℝ} (hΔx : 0 < Δx) (A : (ι → ℝ) →ᵃ[ℝ] ℝ) (x : ι → ℝ) :
    gridTensorInterp Δx (fun z ↦ A (gridNode Δx z)) x = A x := by
  have hrepr : ∀ y : ι → ℝ, A y = A.linear y + A 0 := fun y ↦ by
    simpa [vadd_eq_add] using A.map_vadd (0 : ι → ℝ) y
  have hfun : (fun z ↦ A (gridNode Δx z)) =
      (fun z ↦ A.linear (gridNode Δx z)) + (fun _ ↦ A 0) :=
    funext fun z ↦ hrepr (gridNode Δx z)
  rw [hfun, gridTensorInterp_add, gridTensorInterp_linearMap hΔx A.linear x,
    gridTensorInterp_const hΔx (A 0) x, ← hrepr x]

/-- Local monotonicity of `gridTensorInterp` on the active cell. -/
theorem gridTensorInterp_mono {Δx : ℝ} {φ ψ : (ι → ℤ) → ℝ} {x : ι → ℝ}
    (h : ∀ z ∈ activeGridCell Δx x, φ z ≤ ψ z) :
    gridTensorInterp Δx φ x ≤ gridTensorInterp Δx ψ x :=
  Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left (h z hz) (gridTensorHat_nonneg Δx z x)

/-- Global monotonicity of `gridTensorInterp`. -/
theorem gridTensorInterp_le_of_le (Δx : ℝ) {φ ψ : (ι → ℤ) → ℝ} (h : φ ≤ ψ) (x : ι → ℝ) :
    gridTensorInterp Δx φ x ≤ gridTensorInterp Δx ψ x :=
  gridTensorInterp_mono fun z _ ↦ h z

/-- Discrete maximum/minimum principle (convex-hull enclosure) for `gridTensorInterp`. -/
theorem gridTensorInterp_mem_Icc {Δx m M : ℝ} (hΔx : 0 < Δx) {φ : (ι → ℤ) → ℝ} {x : ι → ℝ}
    (h : ∀ z ∈ activeGridCell Δx x, φ z ∈ Set.Icc m M) :
    gridTensorInterp Δx φ x ∈ Set.Icc m M := by
  refine ⟨?_, ?_⟩
  · calc m = gridTensorInterp Δx (fun _ ↦ m) x := (gridTensorInterp_const hΔx m x).symm
      _ ≤ gridTensorInterp Δx φ x := gridTensorInterp_mono fun z hz ↦ (h z hz).1
  · calc gridTensorInterp Δx φ x
        ≤ gridTensorInterp Δx (fun _ ↦ M) x := gridTensorInterp_mono fun z hz ↦ (h z hz).2
      _ = M := gridTensorInterp_const hΔx M x

/-- Local `ℓ^∞` nonexpansivity of `gridTensorInterp`. -/
theorem abs_gridTensorInterp_sub_le {Δx M : ℝ} (hΔx : 0 < Δx) (φ ψ : (ι → ℤ) → ℝ) (x : ι → ℝ)
    (hM : ∀ z ∈ activeGridCell Δx x, |φ z - ψ z| ≤ M) :
    |gridTensorInterp Δx φ x - gridTensorInterp Δx ψ x| ≤ M := by
  rw [← gridTensorInterp_sub, gridTensorInterp_def]
  calc |∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * (φ z - ψ z)|
      ≤ ∑ z ∈ activeGridCell Δx x, |gridTensorHat Δx z x * (φ z - ψ z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * |φ z - ψ z| :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg (gridTensorHat_nonneg Δx z x)]
    _ ≤ ∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x * M :=
        Finset.sum_le_sum fun z hz ↦
          mul_le_mul_of_nonneg_left (hM z hz) (gridTensorHat_nonneg Δx z x)
    _ = (∑ z ∈ activeGridCell Δx x, gridTensorHat Δx z x) * M := (Finset.sum_mul ..).symm
    _ = M := by rw [sum_activeGridCell_gridTensorHat hΔx, one_mul]

/-- Local `ℓ^∞` bound for `gridTensorInterp`. -/
theorem abs_gridTensorInterp_le {Δx M : ℝ} (hΔx : 0 < Δx) (φ : (ι → ℤ) → ℝ) (x : ι → ℝ)
    (hM : ∀ z ∈ activeGridCell Δx x, |φ z| ≤ M) :
    |gridTensorInterp Δx φ x| ≤ M := by
  simpa using abs_gridTensorInterp_sub_le hΔx φ 0 x (by simpa using hM)

/-- Continuity of `x ↦ gridTensorInterp Δx φ x` for every grid function `φ` when `Δx > 0`. -/
theorem continuous_gridTensorInterp {Δx : ℝ} (hΔx : 0 < Δx) (φ : (ι → ℤ) → ℝ) :
    Continuous (gridTensorInterp Δx φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let S : Finset (ι → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc (⌊x₀ i / Δx⌋ - 1) (⌊x₀ i / Δx⌋ + 2)
  have heq : ∀ x ∈ Metric.ball x₀ Δx,
      gridTensorInterp Δx φ x = ∑ z ∈ S, gridTensorHat Δx z x * φ z := fun x hx ↦ by
    refine gridTensorInterp_eq_sum_of_subset hΔx φ fun z hz ↦ ?_
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hdist : |x i - x₀ i| < Δx := by
      rw [Metric.mem_ball, dist_pi_lt_iff hΔx] at hx
      simpa [Real.dist_eq] using hx i
    have hdiv := abs_lt.mp (show |x i / Δx - x₀ i / Δx| < 1 by
      rw [← sub_div, abs_div, abs_of_pos hΔx, div_lt_one hΔx]; exact hdist)
    have hlo0 : (⌊x₀ i / Δx⌋ : ℝ) ≤ x₀ i / Δx := Int.floor_le _
    have hhi0 : x₀ i / Δx < (⌊x₀ i / Δx⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl_ge : ⌊x₀ i / Δx⌋ - 1 ≤ ⌊x i / Δx⌋ := by
      rw [Int.le_floor]; push_cast; linarith
    have hfl_le : ⌊x i / Δx⌋ ≤ ⌊x₀ i / Δx⌋ + 1 := by
      have := Int.floor_lt.mpr (show x i / Δx < ((⌊x₀ i / Δx⌋ + 2 : ℤ) : ℝ) by
        push_cast; linarith)
      omega
    rcases (mem_activeGridCell_iff.mp hz) i with h0 | h1 <;> omega
  have hcontS : Continuous fun x : ι → ℝ ↦ ∑ z ∈ S, gridTensorHat Δx z x * φ z :=
    continuous_finsetSum S fun z _ ↦ (continuous_gridTensorHat Δx z).mul continuous_const
  refine hcontS.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hΔx] with x hx
  exact (heq x hx).symm

/-- First-order `O(Δx)` interpolation error for any function satisfying a real Lipschitz bound
`|f y - f x| ≤ L * dist y x` with `0 ≤ L`. -/
theorem abs_gridTensorInterp_sub_le_of_lip {Δx L : ℝ} (hΔx : 0 < Δx) (hL : 0 ≤ L)
    {f : (ι → ℝ) → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * dist x y) (x : ι → ℝ) :
    |gridTensorInterp Δx (f ∘ gridNode Δx) x - f x| ≤ L * Δx := by
  have hconst : f x = gridTensorInterp Δx (fun _ ↦ f x) x :=
    (gridTensorInterp_const hΔx (f x) x).symm
  rw [hconst]
  refine abs_gridTensorInterp_sub_le hΔx (f ∘ gridNode Δx) (fun _ ↦ f x) x fun z hz ↦ ?_
  calc |f (gridNode Δx z) - f x|
      ≤ L * dist (gridNode Δx z) x := hf (gridNode Δx z) x
    _ ≤ L * Δx := mul_le_mul_of_nonneg_left (dist_gridNode_le_of_mem_activeGridCell hΔx hz) hL

/-- First-order `O(Δx)` interpolation error for a `LipschitzWith L` function. -/
theorem abs_gridTensorInterp_sub_le_of_lipschitzWith {Δx : ℝ} (hΔx : 0 < Δx) {L : NNReal}
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith L f) (x : ι → ℝ) :
    |gridTensorInterp Δx (f ∘ gridNode Δx) x - f x| ≤ (L : ℝ) * Δx :=
  abs_gridTensorInterp_sub_le_of_lip hΔx L.coe_nonneg
    (fun u v ↦ by simpa [Real.dist_eq] using hf.dist_le_mul u v) x

end Interpolant

section TensorSplitting

variable {ι₁ ι₂ ι α : Type*}

/-- Join two coordinate tuples `x₁ : ι₁ → α` and `x₂ : ι₂ → α` along an equivalence
`e : ι₁ ⊕ ι₂ ≃ ι`. -/
def joinCoords (e : ι₁ ⊕ ι₂ ≃ ι) (x₁ : ι₁ → α) (x₂ : ι₂ → α) : ι → α :=
  Sum.elim x₁ x₂ ∘ e.symm

lemma joinCoords_def (e : ι₁ ⊕ ι₂ ≃ ι) (x₁ : ι₁ → α) (x₂ : ι₂ → α) :
    joinCoords e x₁ x₂ = Sum.elim x₁ x₂ ∘ e.symm := by rfl

@[simp, grind =]
lemma joinCoords_inl (e : ι₁ ⊕ ι₂ ≃ ι) (x₁ : ι₁ → α) (x₂ : ι₂ → α) (i₁ : ι₁) :
    joinCoords e x₁ x₂ (e (Sum.inl i₁)) = x₁ i₁ := by simp [joinCoords_def]

@[simp, grind =]
lemma joinCoords_inr (e : ι₁ ⊕ ι₂ ≃ ι) (x₁ : ι₁ → α) (x₂ : ι₂ → α) (i₂ : ι₂) :
    joinCoords e x₁ x₂ (e (Sum.inr i₂)) = x₂ i₂ := by simp [joinCoords_def]

/-- Reconstructing `x : ι → α` by splitting and rejoining along `e : ι₁ ⊕ ι₂ ≃ ι`. -/
@[simp]
theorem joinCoords_split (e : ι₁ ⊕ ι₂ ≃ ι) (x : ι → α) :
    joinCoords e (fun i₁ ↦ x (e (Sum.inl i₁))) (fun i₂ ↦ x (e (Sum.inr i₂))) = x := by
  ext i
  cases h : e.symm i with
  | inl i₁ =>
    have hi : e (Sum.inl i₁) = i := by rw [← h, e.apply_symm_apply]
    simp [joinCoords_def, h, hi]
  | inr i₂ =>
    have hi : e (Sum.inr i₂) = i := by rw [← h, e.apply_symm_apply]
    simp [joinCoords_def, h, hi]

/-- Explicit equivalence between `(ι₁ → α) × (ι₂ → α)` and `ι → α` induced by `e : ι₁ ⊕ ι₂ ≃ ι`. -/
def coordSplitEquiv (e : ι₁ ⊕ ι₂ ≃ ι) : (ι₁ → α) × (ι₂ → α) ≃ (ι → α) where
  toFun p := joinCoords e p.1 p.2
  invFun x := (fun i₁ ↦ x (e (Sum.inl i₁)), fun i₂ ↦ x (e (Sum.inr i₂)))
  left_inv p := by ext i <;> simp
  right_inv x := joinCoords_split e x

@[simp, grind =]
lemma coordSplitEquiv_apply (e : ι₁ ⊕ ι₂ ≃ ι) (p : (ι₁ → α) × (ι₂ → α)) :
    coordSplitEquiv e p = joinCoords e p.1 p.2 := by rfl

@[simp, grind =]
lemma coordSplitEquiv_symm_apply (e : ι₁ ⊕ ι₂ ≃ ι) (x : ι → α) :
    (coordSplitEquiv e).symm x =
      (fun i₁ ↦ x (e (Sum.inl i₁)), fun i₂ ↦ x (e (Sum.inr i₂))) := by rfl

/-- Regular grid nodes commute with `joinCoords`. -/
theorem gridNode_joinCoords (e : ι₁ ⊕ ι₂ ≃ ι) (Δx : ℝ) (z₁ : ι₁ → ℤ) (z₂ : ι₂ → ℤ) :
    gridNode Δx (joinCoords e z₁ z₂) = joinCoords e (gridNode Δx z₁) (gridNode Δx z₂) := by
  ext i; cases h : e.symm i <;> simp [gridNode_apply, joinCoords_def, h]

/-- Tensor-product factorization of `tensorHat` along `e : ι₁ ⊕ ι₂ ≃ ι`. -/
theorem tensorHat_joinCoords [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) (y₁ : ι₁ → ℝ) (y₂ : ι₂ → ℝ) :
    tensorHat (joinCoords e y₁ y₂) = tensorHat y₁ * tensorHat y₂ := by
  rw [← tensorHat_comp_equiv e (joinCoords e y₁ y₂), tensorHat_def, Fintype.prod_sum_type]
  simp [tensorHat_def]

/-- Tensor-product factorization of `gridTensorHat` on joined coordinates. -/
theorem gridTensorHat_joinCoords [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) (Δx : ℝ) (z₁ : ι₁ → ℤ) (z₂ : ι₂ → ℤ)
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    gridTensorHat Δx (joinCoords e z₁ z₂) (joinCoords e x₁ x₂) =
      gridTensorHat Δx z₁ x₁ * gridTensorHat Δx z₂ x₂ := by
  rw [gridTensorHat_eq_tensorHat, gridNode_joinCoords]
  have hfun : (fun i ↦ (joinCoords e x₁ x₂ i -
        joinCoords e (gridNode Δx z₁) (gridNode Δx z₂) i) / Δx) =
      joinCoords e (fun i₁ ↦ (x₁ i₁ - gridNode Δx z₁ i₁) / Δx)
        (fun i₂ ↦ (x₂ i₂ - gridNode Δx z₂ i₂) / Δx) := by
    ext i; cases h : e.symm i <;> simp [joinCoords_def, h]
  rw [hfun, tensorHat_joinCoords]; rfl

/-- Tensor-product splitting of `gridTensorHat` for arbitrary `z : ι → ℤ` and `x : ι → ℝ`. -/
theorem gridTensorHat_split [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) (Δx : ℝ) (z : ι → ℤ) (x : ι → ℝ) :
    gridTensorHat Δx z x =
      gridTensorHat Δx (fun i₁ ↦ z (e (Sum.inl i₁))) (fun i₁ ↦ x (e (Sum.inl i₁))) *
      gridTensorHat Δx (fun i₂ ↦ z (e (Sum.inr i₂))) (fun i₂ ↦ x (e (Sum.inr i₂))) := by
  conv_lhs => rw [← joinCoords_split e z, ← joinCoords_split e x]
  exact gridTensorHat_joinCoords e Δx _ _ _ _

/-- Product decomposition of `activeGridCell` under `coordSplitEquiv e`. -/
theorem activeGridCell_joinCoords [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) (Δx : ℝ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    activeGridCell Δx (joinCoords e x₁ x₂) =
      (activeGridCell Δx x₁ ×ˢ activeGridCell Δx x₂).map (coordSplitEquiv e).toEmbedding := by
  ext z
  rw [mem_activeGridCell_iff, Finset.mem_map]
  constructor
  · intro hz
    refine ⟨(coordSplitEquiv e).symm z, ?_, (coordSplitEquiv e).apply_symm_apply z⟩
    rw [Finset.mem_product, mem_activeGridCell_iff, mem_activeGridCell_iff]
    exact ⟨fun i₁ ↦ by simpa using hz (e (Sum.inl i₁)),
           fun i₂ ↦ by simpa using hz (e (Sum.inr i₂))⟩
  · rintro ⟨⟨z₁, z₂⟩, hmem, rfl⟩ i
    rw [Finset.mem_product, mem_activeGridCell_iff, mem_activeGridCell_iff] at hmem
    cases h : e.symm i with
    | inl i₁ => simpa [coordSplitEquiv_apply, joinCoords_def, h] using hmem.1 i₁
    | inr i₂ => simpa [coordSplitEquiv_apply, joinCoords_def, h] using hmem.2 i₂

/-- Fubini factorization of `gridTensorInterp` along `e : ι₁ ⊕ ι₂ ≃ ι`. -/
theorem gridTensorInterp_joinCoords [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) (Δx : ℝ) (φ : (ι → ℤ) → ℝ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    gridTensorInterp Δx φ (joinCoords e x₁ x₂) =
      ∑ z₁ ∈ activeGridCell Δx x₁, gridTensorHat Δx z₁ x₁ *
        (∑ z₂ ∈ activeGridCell Δx x₂, gridTensorHat Δx z₂ x₂ * φ (joinCoords e z₁ z₂)) := by
  rw [gridTensorInterp_def, activeGridCell_joinCoords e, Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  simp only [Equiv.toEmbedding_apply, coordSplitEquiv_apply, gridTensorHat_joinCoords]; ring

/-- Nested interpolant factorization along `e : ι₁ ⊕ ι₂ ≃ ι`. -/
theorem gridTensorInterp_joinCoords_nested [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) (Δx : ℝ) (φ : (ι → ℤ) → ℝ) (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    gridTensorInterp Δx φ (joinCoords e x₁ x₂) =
      gridTensorInterp Δx
        (fun z₁ ↦ gridTensorInterp Δx (fun z₂ ↦ φ (joinCoords e z₁ z₂)) x₂) x₁ :=
  gridTensorInterp_joinCoords e Δx φ x₁ x₂

/-- Nodal reduction in the first factor: when `x₁ = gridNode Δx z₁` and `Δx > 0`,
`gridTensorInterp` reduces to lower-dimensional interpolation over the second block. -/
theorem gridTensorInterp_joinCoords_gridNode [Fintype ι₂] [Fintype ι]
    [DecidableEq ι₂] [DecidableEq ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) {Δx : ℝ} (hΔx : 0 < Δx)
    (φ : (ι → ℤ) → ℝ) (z₁ : ι₁ → ℤ) (x₂ : ι₂ → ℝ) :
    gridTensorInterp Δx φ (joinCoords e (gridNode Δx z₁) x₂) =
      gridTensorInterp Δx (fun z₂ ↦ φ (joinCoords e z₁ z₂)) x₂ := by
  have : Finite ι₁ := Finite.of_injective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  classical
  rw [gridTensorInterp_joinCoords_nested e, gridTensorInterp_gridNode hΔx]

/-- `joinCoords finSumFinEquiv` coincides with `Fin.append` on `Fin (r + s)`. -/
theorem joinCoords_finSumFinEquiv {r s : ℕ} (x₁ : Fin r → α) (x₂ : Fin s → α) :
    joinCoords finSumFinEquiv x₁ x₂ = Fin.append x₁ x₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [joinCoords_def, Fin.append_left]
  · simp [joinCoords_def, Fin.append_right]

/-- Specialization of `gridTensorHat` factorization to `Fin.append` on `Fin (r + s)`. -/
theorem gridTensorHat_append {r s : ℕ} (Δx : ℝ)
    (z₁ : Fin r → ℤ) (z₂ : Fin s → ℤ) (x₁ : Fin r → ℝ) (x₂ : Fin s → ℝ) :
    gridTensorHat Δx (Fin.append z₁ z₂) (Fin.append x₁ x₂) =
      gridTensorHat Δx z₁ x₁ * gridTensorHat Δx z₂ x₂ := by
  rw [← joinCoords_finSumFinEquiv, ← joinCoords_finSumFinEquiv]
  exact gridTensorHat_joinCoords finSumFinEquiv Δx z₁ z₂ x₁ x₂

/-- Product decomposition of `activeGridCell` for `Fin.append` on `Fin (r + s)`. -/
theorem activeGridCell_append {r s : ℕ} (Δx : ℝ) (x₁ : Fin r → ℝ) (x₂ : Fin s → ℝ) :
    activeGridCell Δx (Fin.append x₁ x₂) =
      (activeGridCell Δx x₁ ×ˢ activeGridCell Δx x₂).map
        (coordSplitEquiv finSumFinEquiv).toEmbedding := by
  rw [← joinCoords_finSumFinEquiv]
  exact activeGridCell_joinCoords finSumFinEquiv Δx x₁ x₂

/-- Fubini factorization of `gridTensorInterp` for `Fin.append` on `Fin (r + s)`. -/
theorem gridTensorInterp_append {r s : ℕ} (Δx : ℝ) (φ : (Fin (r + s) → ℤ) → ℝ)
    (x₁ : Fin r → ℝ) (x₂ : Fin s → ℝ) :
    gridTensorInterp Δx φ (Fin.append x₁ x₂) =
      ∑ z₁ ∈ activeGridCell Δx x₁, gridTensorHat Δx z₁ x₁ *
        (∑ z₂ ∈ activeGridCell Δx x₂, gridTensorHat Δx z₂ x₂ * φ (Fin.append z₁ z₂)) := by
  rw [← joinCoords_finSumFinEquiv, gridTensorInterp_joinCoords finSumFinEquiv]
  simp_rw [joinCoords_finSumFinEquiv]

/-- Nodal reduction of `gridTensorInterp` for `Fin.append` when the first block is a grid node. -/
theorem gridTensorInterp_append_gridNode {r s : ℕ} {Δx : ℝ} (hΔx : 0 < Δx)
    (φ : (Fin (r + s) → ℤ) → ℝ) (z₁ : Fin r → ℤ) (x₂ : Fin s → ℝ) :
    gridTensorInterp Δx φ (Fin.append (gridNode Δx z₁) x₂) =
      gridTensorInterp Δx (fun z₂ ↦ φ (Fin.append z₁ z₂)) x₂ := by
  rw [← joinCoords_finSumFinEquiv, gridTensorInterp_joinCoords_gridNode finSumFinEquiv hΔx]
  simp_rw [joinCoords_finSumFinEquiv]

end TensorSplitting

section Witnesses

/-- Explicit evaluation of `gridTensorInterp` on `Fin 2` for the bilinear nodal function
`z ↦ (z 0 : ℝ) * (z 1 : ℝ)` at `(1 / 2, 1 / 4)` and at node `(2, 3)` with `Δx = 1`. -/
theorem gridTensorInterp_witness_fin2_bilinear :
    gridTensorInterp (ι := Fin 2) 1 (fun z ↦ (z 0 : ℝ) * (z 1 : ℝ))
      (fun i ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 4) = 1 / 8 ∧
    gridTensorInterp (ι := Fin 2) 1 (fun z ↦ (z 0 : ℝ) * (z 1 : ℝ))
      (gridNode 1 (fun i ↦ if i = 0 then (2 : ℤ) else 3)) = 6 := by
  constructor
  · have hx : Fin.append (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) =
        fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 4 := by
      ext i
      fin_cases i
      · change Fin.append (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ : Fin 1 ↦ (1 / 4 : ℝ))
          (Fin.castAdd 1 0) = (1 / 2 : ℝ)
        exact Fin.append_left _ _ 0
      · change Fin.append (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ : Fin 1 ↦ (1 / 4 : ℝ))
          (Fin.natAdd 1 0) = (1 / 4 : ℝ)
        exact Fin.append_right _ _ 0
    rw [← hx, gridTensorInterp_append (r := 1) (s := 1)]
    have hcell : ∀ (u : ℝ), activeGridCell (ι := Fin 1) 1 (fun _ ↦ u) =
        {fun _ ↦ ⌊u⌋, fun _ ↦ ⌊u⌋ + 1} := fun u ↦ by
      ext z
      rw [mem_activeGridCell_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, div_one]
      constructor
      · intro hz
        rcases hz 0 with h0 | h1
        · left; ext i; fin_cases i; exact h0
        · right; ext i; fin_cases i; exact h1
      · rintro (rfl | rfl) i <;> simp
    have hf1 : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have hf2 : (⌊(1 / 4 : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have hcell1 : activeGridCell (ι := Fin 1) 1 (fun _ ↦ (1 / 2 : ℝ)) =
        {fun _ ↦ (0 : ℤ), fun _ ↦ (1 : ℤ)} := by rw [hcell, hf1]; rfl
    have hcell2 : activeGridCell (ι := Fin 1) 1 (fun _ ↦ (1 / 4 : ℝ)) =
        {fun _ ↦ (0 : ℤ), fun _ ↦ (1 : ℤ)} := by rw [hcell, hf2]; rfl
    have hne : (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ (fun _ : Fin 1 ↦ (1 : ℤ)) := fun hc ↦ by
      have := congr_fun hc 0; omega
    rw [hcell1, hcell2, Finset.sum_pair hne]
    simp only [Finset.sum_pair hne, gridTensorHat_def, Fin.prod_univ_one, hat1D_def]
    have ha : ∀ a b : ℤ,
        Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (0 : Fin 2) = a ∧
        Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (1 : Fin 2) = b := fun a b ↦
      ⟨by change Fin.append _ _ (Fin.castAdd 1 0) = a; exact Fin.append_left _ _ 0,
       by change Fin.append _ _ (Fin.natAdd 1 0) = b; exact Fin.append_right _ _ 0⟩
    simp only [(ha 0 0).1, (ha 0 0).2, (ha 0 1).1, (ha 0 1).2,
      (ha 1 0).1, (ha 1 0).2, (ha 1 1).1, (ha 1 1).2]
    norm_num
  · rw [gridTensorInterp_gridNode one_pos]; norm_num

/-- Sharpness witness at `Δx = 0`: both the Kronecker delta and the partition of unity fail when
the guard `0 < Δx` is dropped. -/
theorem gridTensorHat_sharpness_step_zero :
    gridTensorHat (ι := Fin 2) 0 (fun _ ↦ 0) (gridNode 0 (fun _ ↦ 1)) = 1 ∧
    ∑ z ∈ activeGridCell (ι := Fin 2) 0 (0 : Fin 2 → ℝ),
      gridTensorHat (ι := Fin 2) 0 z 0 = 4 := by
  constructor
  · simp [gridTensorHat_def]
  · have hconst : ∀ z ∈ activeGridCell (ι := Fin 2) 0 (0 : Fin 2 → ℝ),
        gridTensorHat (ι := Fin 2) 0 z 0 = 1 := fun _ _ ↦ by simp [gridTensorHat_def]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_activeGridCell]; norm_num

/-- Sharpness witness at `Δx = -1`: the distance vanishing bound `Δx ≤ dist x (gridNode Δx z) →
gridTensorHat Δx z x = 0` fails when `0 < Δx` is dropped. -/
theorem gridTensorHat_sharpness_step_neg :
    (-1 : ℝ) ≤ dist (0 : Fin 2 → ℝ) (gridNode (-1) (fun _ ↦ 0)) ∧
    gridTensorHat (ι := Fin 2) (-1) (fun _ ↦ 0) 0 = 1 := by
  constructor
  · simp [gridNode_def]
  · simp [gridTensorHat_def]

end Witnesses

end PaperLib.NumericalAnalysis
