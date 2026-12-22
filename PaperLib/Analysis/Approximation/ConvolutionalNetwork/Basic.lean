module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Geometry.Neuromanifold.Convolution.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# One-Dimensional Convolutions, Toeplitz Polynomials, and Expansive Deep Convolutional Networks

Foundational theory for 1-D expansive and contracting convolutions, their structured Toeplitz
matrix and univariate polynomial representations, and the expansive deep convolutional neural
network (`EDCNN`) architecture on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* 1-D convolutions and Toeplitz matrices (`ConvolutionalNetwork`):
  `expansiveConv`, `expansiveConvLinearMap`, `expansiveToeplitz`,
  `expansiveConv_eq_mulVec_toeplitz`, `expansiveToeplitz_isToeplitz`, `deltaFilter`,
  `expansiveConv_deltaFilter`, `contractingConv`, `contractingToeplitz`,
  `contractingToeplitz_isToeplitz`, `contractingConv_eq_mulVec_toeplitz`,
  `contractingConv_eq_tauCeti_convolution`, `contractingToeplitz_eq_tauCeti_convolutionMatrix`.
* Polynomial isomorphism (`ConvolutionalNetwork`):
  `vecToPoly`, `filterToPoly`, `coeff_vecToPoly`, `coeff_filterToPoly`,
  `natDegree_vecToPoly_lt`, `natDegree_vecToPoly_eq_zero_or_lt`, `natDegree_filterToPoly_le`,
  `vecToPoly_add`, `vecToPoly_smul`, `vecToPoly_injective`, `vecToPoly_expansiveConv`.
* Expansive deep convolutional networks (`ConvolutionalNetwork.EDCNN`):
  `EDCNN.Params`, `EDCNN.Params.zero`, `EDCNN.freeParamCount`, `EDCNN.neuronCount`,
  `EDCNN.sigmaFinEquiv`, `EDCNN.biasFlatEquiv`, `EDCNN.flatten`, `EDCNN.unflatten`,
  `EDCNN.flattenEquiv`, `EDCNN.hiddenState`, `EDCNN.eval`, `EDCNN.continuous_eval`,
  `EDCNN.measurable_eval`, `EDCNN.continuous_eval_uncurry`, `EDCNN.mlpSpec`,
  `EDCNN.toMLPParams`, `EDCNN.eval_eq_mlpSpec_realize`, `EDCNN.hypothesisSpace`,
  `EDCNN.const_mem_hypothesisSpace`, `EDCNN.hypothesisSpace_subset_succ`,
  `EDCNN.hypothesisSpace_mono`.
* Non-vacuity and sharpness witnesses (`ConvolutionalNetwork`, `ConvolutionalNetwork.EDCNN`):
  `witness_expansiveConv_fin2`, `witness_contractingConv_tauCeti`,
  `witness_vecToPoly_expansiveConv`, `EDCNN.witness_counts_fin2`,
  `EDCNN.witness_const_mem_hypothesisSpace_fin2`, `EDCNN.witness_nonconst_realized_fin2`,
  `EDCNN.witness_not_const_mem_hypothesisSpace_depth_zero`,
  `EDCNN.witness_not_const_mem_hypothesisSpace_zero_zero`,
  `EDCNN.witness_not_hypothesisSpace_zero_subset_one`.

## References

* Shao-Bo Lin, Kaidong Wang, Yao Wang, Ding-Xuan Zhou, *Universal Consistency of Deep
  Convolutional Neural Networks*, arXiv:2106.12498 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ConvolutionalNetwork

private lemma sum_fin_ite_val {n : ℕ} {α : Type*} [AddCommMonoid α]
    (m : ℕ) (hm : m < n) (f : Fin n → α) :
    (∑ i : Fin n, if i.val = m then f i else 0) = f ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro i _ hne
    have hne' : i.val ≠ m := fun h ↦ hne (Fin.ext h)
    simp [hne']
  · simp

private lemma sum_fin_ite_val_eq_zero {n : ℕ} {α : Type*} [AddCommMonoid α]
    (m : ℕ) (hm : ¬ m < n) (f : Fin n → α) :
    (∑ i : Fin n, if i.val = m then f i else 0) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := i.isLt
  have hne : i.val ≠ m := by omega
  simp [hne]

/-! ### 1. 1-D Expansive and Contracting Convolutions and Toeplitz Matrices -/

section Convolution

noncomputable section

/-- Zero-padded 1-D expansive convolution `(w * v)` of filter `w : Fin (s + 1) → ℝ` with input
vector `v : Fin D → ℝ`, producing a vector in `Fin (D + s) → ℝ`. -/
def expansiveConv {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) : Fin (D + s) → ℝ :=
  fun j : Fin (D + s) ↦ ∑ ℓ : Fin D,
    if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
      w ⟨j.val - ℓ.val, by omega⟩ * v ℓ
    else 0

/-- Definitional equation for `expansiveConv`. -/
theorem expansiveConv_def {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    expansiveConv w v = fun j : Fin (D + s) ↦ ∑ ℓ : Fin D,
      if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
        w ⟨j.val - ℓ.val, by omega⟩ * v ℓ
      else 0 := rfl

/-- Coordinatewise evaluation formula for `expansiveConv`. -/
@[simp, grind =]
theorem expansiveConv_apply {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) (j : Fin (D + s)) :
    expansiveConv w v j = ∑ ℓ : Fin D,
      if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
        w ⟨j.val - ℓ.val, by omega⟩ * v ℓ
      else 0 := rfl

/-- Zero filter produces zero under expansive convolution. -/
@[simp, grind =]
theorem expansiveConv_zero_left {D s : ℕ} (v : Fin D → ℝ) :
    expansiveConv (0 : Fin (s + 1) → ℝ) v = 0 := by funext j; simp

/-- Zero input vector produces zero under expansive convolution. -/
@[simp, grind =]
theorem expansiveConv_zero_right {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    expansiveConv w (0 : Fin D → ℝ) = 0 := by funext j; simp

/-- Additivity of `expansiveConv` in the filter argument. -/
theorem expansiveConv_add_left {D s : ℕ} (w₁ w₂ : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    expansiveConv (w₁ + w₂) v = expansiveConv w₁ v + expansiveConv w₂ v := by
  funext j
  simp only [expansiveConv_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> ring

/-- Additivity of `expansiveConv` in the input vector. -/
theorem expansiveConv_add_right {D s : ℕ} (w : Fin (s + 1) → ℝ) (v₁ v₂ : Fin D → ℝ) :
    expansiveConv w (v₁ + v₂) = expansiveConv w v₁ + expansiveConv w v₂ := by
  funext j
  simp only [expansiveConv_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> ring

/-- Scalar homogeneity of `expansiveConv` in the filter argument. -/
theorem expansiveConv_smul_left {D s : ℕ} (c : ℝ) (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    expansiveConv (c • w) v = c • expansiveConv w v := by
  funext j
  simp only [expansiveConv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> ring

/-- Scalar homogeneity of `expansiveConv` in the input vector. -/
theorem expansiveConv_smul_right {D s : ℕ} (w : Fin (s + 1) → ℝ) (c : ℝ) (v : Fin D → ℝ) :
    expansiveConv w (c • v) = c • expansiveConv w v := by
  funext j
  simp only [expansiveConv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> ring

/-- Unit impulse filter `(1, 0, …, 0) : Fin (s + 1) → ℝ` for expansive convolution. -/
def deltaFilter (s : ℕ) : Fin (s + 1) → ℝ :=
  fun r : Fin (s + 1) ↦ if r.val = 0 then 1 else 0

/-- Definitional equation for `deltaFilter`. -/
theorem deltaFilter_def (s : ℕ) :
    deltaFilter s = fun r : Fin (s + 1) ↦ if r.val = 0 then 1 else 0 := rfl

/-- Coordinatewise evaluation of `deltaFilter`. -/
@[simp, grind =]
theorem deltaFilter_apply (s : ℕ) (r : Fin (s + 1)) :
    deltaFilter s r = if r.val = 0 then 1 else 0 := rfl

/-- Expansive convolution with `deltaFilter s` zero-pads `v : Fin D → ℝ` to length `D + s`. -/
theorem expansiveConv_deltaFilter {D s : ℕ} (v : Fin D → ℝ) (j : Fin (D + s)) :
    expansiveConv (deltaFilter s) v j = if hj : j.val < D then v ⟨j.val, hj⟩ else 0 := by
  rw [expansiveConv_apply]
  have hterm : ∀ ℓ : Fin D,
      (if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
        deltaFilter s ⟨j.val - ℓ.val, by omega⟩ * v ℓ else 0) =
      if ℓ.val = j.val then v ℓ else 0 := fun ℓ ↦ by
    split_ifs with h1 h2 h2
    · have hz : j.val - ℓ.val = 0 := by omega
      simp [deltaFilter_apply, hz]
    · have hnz : j.val - ℓ.val ≠ 0 := by omega
      simp [deltaFilter_apply, hnz]
    · exfalso; omega
    · rfl
  simp_rw [hterm]
  by_cases hj : j.val < D
  · simp only [hj, ↓reduceDIte]; exact sum_fin_ite_val j.val hj v
  · simp only [hj, ↓reduceDIte]; exact sum_fin_ite_val_eq_zero j.val hj v

/-- Expansive convolution as an `ℝ`-linear map `(Fin D → ℝ) →ₗ[ℝ] (Fin (D + s) → ℝ)`. -/
def expansiveConvLinearMap {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    (Fin D → ℝ) →ₗ[ℝ] (Fin (D + s) → ℝ) where
  toFun := expansiveConv w
  map_add' := expansiveConv_add_right w
  map_smul' := expansiveConv_smul_right w

/-- Definitional equation for `expansiveConvLinearMap`. -/
theorem expansiveConvLinearMap_def {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    (expansiveConvLinearMap w : (Fin D → ℝ) → (Fin (D + s) → ℝ)) = expansiveConv w := rfl

/-- Evaluation of `expansiveConvLinearMap`. -/
@[simp, grind =]
theorem expansiveConvLinearMap_apply {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    expansiveConvLinearMap w v = expansiveConv w v := rfl

/-- The `(D + s) × D` zero-padded Toeplitz matrix representing `expansiveConv w`. -/
def expansiveToeplitz {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    Matrix (Fin (D + s)) (Fin D) ℝ :=
  Matrix.of fun (j : Fin (D + s)) (ℓ : Fin D) ↦
    if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
      w ⟨j.val - ℓ.val, by omega⟩
    else 0

/-- Definitional equation for `expansiveToeplitz`. -/
theorem expansiveToeplitz_def {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    expansiveToeplitz (D := D) w = Matrix.of fun (j : Fin (D + s)) (ℓ : Fin D) ↦
      if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
        w ⟨j.val - ℓ.val, by omega⟩
      else 0 := rfl

/-- Entry formula for `expansiveToeplitz`. -/
@[simp, grind =]
theorem expansiveToeplitz_apply {D s : ℕ} (w : Fin (s + 1) → ℝ)
    (j : Fin (D + s)) (ℓ : Fin D) :
    expansiveToeplitz w j ℓ =
      if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
        w ⟨j.val - ℓ.val, by omega⟩
      else 0 := rfl

/-- Entry of `expansiveToeplitz` inside the active band `ℓ ≤ j ≤ ℓ + s`. -/
theorem expansiveToeplitz_apply_of_le {D s : ℕ} (w : Fin (s + 1) → ℝ)
    {j : Fin (D + s)} {ℓ : Fin D} (hle : ℓ.val ≤ j.val) (hs : j.val - ℓ.val ≤ s) :
    expansiveToeplitz w j ℓ = w ⟨j.val - ℓ.val, Nat.lt_succ_of_le hs⟩ := by
  simp [expansiveToeplitz_apply, hle, hs]

/-- Entry of `expansiveToeplitz` above the main diagonal (`j < ℓ`) vanishes. -/
theorem expansiveToeplitz_apply_of_lt {D s : ℕ} (w : Fin (s + 1) → ℝ)
    {j : Fin (D + s)} {ℓ : Fin D} (hlt : j.val < ℓ.val) :
    expansiveToeplitz w j ℓ = 0 := by
  simp [expansiveToeplitz_apply, Nat.not_le.mpr hlt]

/-- Entry of `expansiveToeplitz` below the `s`-th subdiagonal (`s < j - ℓ`) vanishes. -/
theorem expansiveToeplitz_apply_of_sub_gt {D s : ℕ} (w : Fin (s + 1) → ℝ)
    {j : Fin (D + s)} {ℓ : Fin D} (hgt : s < j.val - ℓ.val) :
    expansiveToeplitz w j ℓ = 0 := by
  simp [expansiveToeplitz_apply, Nat.not_le.mpr hgt]

/-- Toeplitz constant-diagonal property: `expansiveToeplitz w j ℓ` depends only on `j - ℓ`
(encoded by `(j₁ : ℕ) + (ℓ₂ : ℕ) = (j₂ : ℕ) + (ℓ₁ : ℕ)`). -/
theorem expansiveToeplitz_isToeplitz {D s : ℕ} (w : Fin (s + 1) → ℝ)
    {j₁ j₂ : Fin (D + s)} {ℓ₁ ℓ₂ : Fin D}
    (h : j₁.val + ℓ₂.val = j₂.val + ℓ₁.val) :
    expansiveToeplitz w j₁ ℓ₁ = expansiveToeplitz w j₂ ℓ₂ := by
  simp only [expansiveToeplitz_apply]
  split_ifs with h₁ h₂ h₂
  · congr 1; ext; dsimp; omega
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- Expansive convolution equals multiplication by `expansiveToeplitz w`. -/
theorem expansiveConv_eq_mulVec_toeplitz {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    expansiveConv w v = (expansiveToeplitz w).mulVec v := by
  funext j
  simp only [expansiveConv_apply, Matrix.mulVec, dotProduct, expansiveToeplitz_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> ring

/-- Unpadded 1-D contracting (valid) convolution of filter `w : Fin (s + 1) → ℝ` with input
`v : Fin D → ℝ`, producing a vector in `Fin (D - s) → ℝ`. -/
def contractingConv {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) : Fin (D - s) → ℝ :=
  fun j : Fin (D - s) ↦ ∑ r : Fin (s + 1),
    w r * v ⟨j.val + r.val, by have hj := j.isLt; have hr := r.isLt; omega⟩

/-- Definitional equation for `contractingConv`. -/
theorem contractingConv_def {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    contractingConv w v = fun j : Fin (D - s) ↦ ∑ r : Fin (s + 1),
      w r * v ⟨j.val + r.val, by have hj := j.isLt; have hr := r.isLt; omega⟩ := rfl

/-- Coordinatewise evaluation formula for `contractingConv`. -/
@[simp, grind =]
theorem contractingConv_apply {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ)
    (j : Fin (D - s)) :
    contractingConv w v j = ∑ r : Fin (s + 1),
      w r * v ⟨j.val + r.val, by have hj := j.isLt; have hr := r.isLt; omega⟩ := rfl

/-- Zero filter produces zero under contracting convolution. -/
@[simp, grind =]
theorem contractingConv_zero_left {D s : ℕ} (v : Fin D → ℝ) :
    contractingConv (0 : Fin (s + 1) → ℝ) v = 0 := by funext j; simp

/-- Zero input vector produces zero under contracting convolution. -/
@[simp, grind =]
theorem contractingConv_zero_right {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    contractingConv w (0 : Fin D → ℝ) = 0 := by funext j; simp

/-- The `(D - s) × D` Toeplitz matrix representing `contractingConv w`. -/
def contractingToeplitz {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    Matrix (Fin (D - s)) (Fin D) ℝ :=
  Matrix.of fun (j : Fin (D - s)) (ℓ : Fin D) ↦
    if h : j.val ≤ ℓ.val ∧ ℓ.val - j.val ≤ s then
      w ⟨ℓ.val - j.val, by omega⟩
    else 0

/-- Definitional equation for `contractingToeplitz`. -/
theorem contractingToeplitz_def {D s : ℕ} (w : Fin (s + 1) → ℝ) :
    contractingToeplitz (D := D) w = Matrix.of fun (j : Fin (D - s)) (ℓ : Fin D) ↦
      if h : j.val ≤ ℓ.val ∧ ℓ.val - j.val ≤ s then
        w ⟨ℓ.val - j.val, by omega⟩
      else 0 := rfl

/-- Entry formula for `contractingToeplitz`. -/
@[simp, grind =]
theorem contractingToeplitz_apply {D s : ℕ} (w : Fin (s + 1) → ℝ)
    (j : Fin (D - s)) (ℓ : Fin D) :
    contractingToeplitz w j ℓ =
      if h : j.val ≤ ℓ.val ∧ ℓ.val - j.val ≤ s then
        w ⟨ℓ.val - j.val, by omega⟩
      else 0 := rfl

/-- Toeplitz constant-diagonal property for `contractingToeplitz`. -/
theorem contractingToeplitz_isToeplitz {D s : ℕ} (w : Fin (s + 1) → ℝ)
    {j₁ j₂ : Fin (D - s)} {ℓ₁ ℓ₂ : Fin D}
    (h : j₁.val + ℓ₂.val = j₂.val + ℓ₁.val) :
    contractingToeplitz w j₁ ℓ₁ = contractingToeplitz w j₂ ℓ₂ := by
  simp only [contractingToeplitz_apply]
  split_ifs with h₁ h₂ h₂
  · congr 1; ext; dsimp; omega
  · exfalso; omega
  · exfalso; omega
  · rfl

private lemma contractingToeplitz_entry_eq_sum {D s : ℕ} (w : Fin (s + 1) → ℝ)
    (j : Fin (D - s)) (ℓ : Fin D) :
    contractingToeplitz w j ℓ =
      ∑ r : Fin (s + 1), if r.val = ℓ.val - j.val ∧ j.val ≤ ℓ.val then w r else 0 := by
  rw [contractingToeplitz_apply]
  by_cases h : j.val ≤ ℓ.val ∧ ℓ.val - j.val ≤ s
  · simp only [h, and_self, ↓reduceDIte, and_true]
    exact (sum_fin_ite_val (ℓ.val - j.val) (by omega) w).symm
  · simp only [h, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr := r.isLt
    have hnot : ¬ (r.val = ℓ.val - j.val ∧ j.val ≤ ℓ.val) := by omega
    simp [hnot]

/-- Contracting convolution equals multiplication by `contractingToeplitz w`. -/
theorem contractingConv_eq_mulVec_toeplitz {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    contractingConv w v = (contractingToeplitz w).mulVec v := by
  funext j
  simp only [Matrix.mulVec, dotProduct, contractingConv_apply]
  calc
    (∑ r : Fin (s + 1), w r * v ⟨j.val + r.val, by have hj := j.isLt; have hr := r.isLt; omega⟩)
      = ∑ r : Fin (s + 1), ∑ ℓ : Fin D,
          if ℓ.val = j.val + r.val then w r * v ℓ else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hj := j.isLt; have hr := r.isLt
        exact (sum_fin_ite_val (j.val + r.val) (by omega) (fun ℓ ↦ w r * v ℓ)).symm
    _ = ∑ ℓ : Fin D, ∑ r : Fin (s + 1),
          (if r.val = ℓ.val - j.val ∧ j.val ≤ ℓ.val then w r else 0) * v ℓ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with h1 h2 h2
        · ring
        · exfalso; omega
        · exfalso; omega
        · ring
    _ = ∑ ℓ : Fin D, contractingToeplitz w j ℓ * v ℓ := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [← Finset.sum_mul, ← contractingToeplitz_entry_eq_sum w j ℓ]

/-- When `s < D`, `contractingConv` coincides with `TauCeti.Neuromanifold.convolution` at
stride `1` and filter length `s + 1`. -/
theorem contractingConv_eq_tauCeti_convolution {D s : ℕ} (hs : s < D)
    (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    contractingConv w v =
      TauCeti.Neuromanifold.convolution (n := D) (k := s + 1) (s := 1) (m := D - s)
        (by omega) w v := by
  funext j
  rw [contractingConv_apply, TauCeti.Neuromanifold.convolution_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 2; ext; simp

/-- When `s < D`, `contractingToeplitz` coincides with
`TauCeti.Neuromanifold.convolutionMatrix` at stride `1` and filter length `s + 1`. -/
theorem contractingToeplitz_eq_tauCeti_convolutionMatrix {D s : ℕ} (hs : s < D)
    (w : Fin (s + 1) → ℝ) :
    contractingToeplitz w =
      TauCeti.Neuromanifold.convolutionMatrix (n := D) (k := s + 1) (s := 1) (m := D - s)
        (by omega) w := by
  ext j ℓ
  rw [contractingToeplitz_entry_eq_sum w j ℓ, TauCeti.Neuromanifold.convolutionMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hiff : ℓ = TauCeti.Neuromanifold.convolutionIndex
      (n := D) (k := s + 1) (s := 1) (m := D - s) (by omega) j r ↔
      r.val = ℓ.val - j.val ∧ j.val ≤ ℓ.val := by
    rw [Fin.ext_iff, TauCeti.Neuromanifold.convolutionIndex_val, one_mul]
    omega
  by_cases h : r.val = ℓ.val - j.val ∧ j.val ≤ ℓ.val
  · have h' : ℓ = TauCeti.Neuromanifold.convolutionIndex
        (n := D) (k := s + 1) (s := 1) (m := D - s) (by omega) j r := hiff.mpr h
    simp [h']
  · have h' : ℓ ≠ TauCeti.Neuromanifold.convolutionIndex
        (n := D) (k := s + 1) (s := 1) (m := D - s) (by omega) j r := mt hiff.mp h
    simp [h, h']

end

end Convolution

/-! ### 2. Polynomial Isomorphism -/

section PolynomialIsomorphism

noncomputable section

/-- Polynomial representation `∑ ℓ : Fin D, C (v ℓ) * X ^ ℓ.val` of a vector `v : Fin D → ℝ`. -/
def vecToPoly {D : ℕ} (v : Fin D → ℝ) : Polynomial ℝ :=
  ∑ ℓ : Fin D, Polynomial.C (v ℓ) * Polynomial.X ^ ℓ.val

/-- Polynomial representation `∑ r : Fin (s + 1), C (w r) * X ^ r.val` of a filter
`w : Fin (s + 1) → ℝ`. -/
def filterToPoly {s : ℕ} (w : Fin (s + 1) → ℝ) : Polynomial ℝ :=
  ∑ r : Fin (s + 1), Polynomial.C (w r) * Polynomial.X ^ r.val

/-- Definitional equation for `vecToPoly`. -/
theorem vecToPoly_def {D : ℕ} (v : Fin D → ℝ) :
    vecToPoly v = ∑ ℓ : Fin D, Polynomial.C (v ℓ) * Polynomial.X ^ ℓ.val := rfl

/-- Definitional equation for `filterToPoly`. -/
theorem filterToPoly_def {s : ℕ} (w : Fin (s + 1) → ℝ) :
    filterToPoly w = ∑ r : Fin (s + 1), Polynomial.C (w r) * Polynomial.X ^ r.val := rfl

/-- `filterToPoly w` is `vecToPoly w` at length `s + 1`. -/
theorem filterToPoly_eq_vecToPoly {s : ℕ} (w : Fin (s + 1) → ℝ) :
    filterToPoly w = vecToPoly w := rfl

/-- Coefficient extraction formula for `vecToPoly`. -/
@[simp, grind =]
theorem coeff_vecToPoly {D : ℕ} (v : Fin D → ℝ) (k : ℕ) :
    (vecToPoly v).coeff k = if hk : k < D then v ⟨k, hk⟩ else 0 := by
  rw [vecToPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow, eq_comm (a := k)]
  by_cases hk : k < D
  · simp only [hk, ↓reduceDIte]; exact sum_fin_ite_val k hk v
  · simp only [hk, ↓reduceDIte]; exact sum_fin_ite_val_eq_zero k hk v

/-- Coefficient of `vecToPoly v` at an index `k < D`. -/
theorem coeff_vecToPoly_of_lt {D : ℕ} (v : Fin D → ℝ) {k : ℕ} (hk : k < D) :
    (vecToPoly v).coeff k = v ⟨k, hk⟩ := by simp [hk]

/-- Coefficient of `vecToPoly v` vanishes at indices `k ≥ D`. -/
theorem coeff_vecToPoly_of_ge {D : ℕ} (v : Fin D → ℝ) {k : ℕ} (hk : D ≤ k) :
    (vecToPoly v).coeff k = 0 := by simp [Nat.not_lt.mpr hk]

/-- Coefficient extraction formula for `filterToPoly`. -/
@[simp, grind =]
theorem coeff_filterToPoly {s : ℕ} (w : Fin (s + 1) → ℝ) (k : ℕ) :
    (filterToPoly w).coeff k = if hk : k < s + 1 then w ⟨k, hk⟩ else 0 :=
  coeff_vecToPoly w k

/-- Coefficient of `filterToPoly w` at an index `k ≤ s`. -/
theorem coeff_filterToPoly_of_le {s : ℕ} (w : Fin (s + 1) → ℝ) {k : ℕ} (hk : k ≤ s) :
    (filterToPoly w).coeff k = w ⟨k, Nat.lt_succ_of_le hk⟩ := by simp [Nat.lt_succ_of_le hk]

/-- Coefficient of `filterToPoly w` vanishes for `s < k`. -/
theorem coeff_filterToPoly_of_gt {s : ℕ} (w : Fin (s + 1) → ℝ) {k : ℕ} (hk : s < k) :
    (filterToPoly w).coeff k = 0 := by simp [Nat.not_lt.mpr (Nat.succ_le_of_lt hk)]

/-- For `0 < D`, `vecToPoly v` has `natDegree` strictly less than `D`. -/
theorem natDegree_vecToPoly_lt {D : ℕ} (hD : 0 < D) (v : Fin D → ℝ) :
    (vecToPoly v).natDegree < D := by
  have hle : (vecToPoly v).natDegree ≤ D - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact coeff_vecToPoly_of_ge v (by omega)
  omega

/-- Without positivity on `D`, either `vecToPoly v = 0` or `(vecToPoly v).natDegree < D`. -/
theorem natDegree_vecToPoly_eq_zero_or_lt {D : ℕ} (v : Fin D → ℝ) :
    vecToPoly v = 0 ∨ (vecToPoly v).natDegree < D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · left; ext k; simp
  · right; exact natDegree_vecToPoly_lt hD v

/-- `filterToPoly w` has `natDegree` at most `s`. -/
theorem natDegree_filterToPoly_le {s : ℕ} (w : Fin (s + 1) → ℝ) :
    (filterToPoly w).natDegree ≤ s := by
  have hlt := natDegree_vecToPoly_lt (Nat.zero_lt_succ s) w
  rw [← filterToPoly_eq_vecToPoly] at hlt
  omega

/-- Zero vector maps to the zero polynomial. -/
@[simp, grind =]
theorem vecToPoly_zero (D : ℕ) : vecToPoly (0 : Fin D → ℝ) = 0 := by ext k; simp

/-- `vecToPoly` is additive. -/
@[simp, grind =]
theorem vecToPoly_add {D : ℕ} (u v : Fin D → ℝ) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  ext k; by_cases hk : k < D <;> simp [hk]

/-- `vecToPoly` preserves scalar multiplication. -/
@[simp, grind =]
theorem vecToPoly_smul {D : ℕ} (c : ℝ) (v : Fin D → ℝ) :
    vecToPoly (c • v) = c • vecToPoly v := by
  ext k; by_cases hk : k < D <;> simp [hk]

/-- `vecToPoly` is injective on `Fin D → ℝ`. -/
theorem vecToPoly_injective (D : ℕ) : Function.Injective (vecToPoly (D := D)) := by
  intro u v huv
  funext k
  simpa using congrArg (fun p : Polynomial ℝ ↦ p.coeff k.val) huv

/-- Zero filter maps to the zero polynomial. -/
@[simp, grind =]
theorem filterToPoly_zero (s : ℕ) : filterToPoly (0 : Fin (s + 1) → ℝ) = 0 :=
  vecToPoly_zero (s + 1)

/-- `filterToPoly` is additive. -/
@[simp, grind =]
theorem filterToPoly_add {s : ℕ} (w₁ w₂ : Fin (s + 1) → ℝ) :
    filterToPoly (w₁ + w₂) = filterToPoly w₁ + filterToPoly w₂ :=
  vecToPoly_add w₁ w₂

/-- `filterToPoly` preserves scalar multiplication. -/
@[simp, grind =]
theorem filterToPoly_smul {s : ℕ} (c : ℝ) (w : Fin (s + 1) → ℝ) :
    filterToPoly (c • w) = c • filterToPoly w :=
  vecToPoly_smul c w

/-- `filterToPoly` is injective on `Fin (s + 1) → ℝ`. -/
theorem filterToPoly_injective (s : ℕ) : Function.Injective (filterToPoly (s := s)) :=
  vecToPoly_injective (s + 1)

/-- Expansive convolution corresponds to multiplication of univariate polynomials for all
`D, s : ℕ`. -/
theorem vecToPoly_expansiveConv {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ) :
    vecToPoly (expansiveConv w v) = filterToPoly w * vecToPoly v := by
  ext j
  have hrhs : (filterToPoly w * vecToPoly v).coeff j =
      ∑ ℓ : Fin D,
        if h : ℓ.val ≤ j ∧ j - ℓ.val ≤ s then w ⟨j - ℓ.val, by omega⟩ * v ℓ else 0 := by
    rw [filterToPoly_def, vecToPoly_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hterm : ∀ r : Fin (s + 1),
        (Polynomial.C (w r) * Polynomial.X ^ r.val *
          (Polynomial.C (v ℓ) * Polynomial.X ^ ℓ.val)).coeff j =
        if r.val = j - ℓ.val ∧ ℓ.val ≤ j then w r * v ℓ else 0 := fun r ↦ by
      have hmul : Polynomial.C (w r) * Polynomial.X ^ r.val *
            (Polynomial.C (v ℓ) * Polynomial.X ^ ℓ.val) =
          Polynomial.C (w r * v ℓ) * Polynomial.X ^ (r.val + ℓ.val) := by
        rw [Polynomial.C_mul, pow_add]; ring
      rw [hmul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    simp_rw [hterm]
    by_cases h : ℓ.val ≤ j ∧ j - ℓ.val ≤ s
    · simp only [h, and_self, ↓reduceDIte, and_true]
      exact sum_fin_ite_val (j - ℓ.val) (by omega) (fun r ↦ w r * v ℓ)
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr := r.isLt
      have hnot : ¬ (r.val = j - ℓ.val ∧ ℓ.val ≤ j) := by omega
      simp [hnot]
  rw [hrhs, coeff_vecToPoly]
  by_cases hj : j < D + s
  · simp only [hj, ↓reduceDIte, expansiveConv_apply]
  · simp only [hj, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hℓ := ℓ.isLt
    have hnot : ¬ (ℓ.val ≤ j ∧ j - ℓ.val ≤ s) := by omega
    simp only [hnot, ↓reduceDIte]

end

end PolynomialIsomorphism

/-! ### 3. Expansive Deep Convolutional Neural Network (`EDCNN`) Architecture -/

namespace EDCNN

/-- Parameter tuple of a depth-`L` expansive deep convolutional neural network (`EDCNN`) with
input dimension `d` and filter shift parameter `s` (filter length `s + 1`): convolutional filters
`filters`, layer biases `biases`, and linear readout weights `outWeights`. -/
@[ext]
structure Params (d L s : ℕ) where
  /-- Convolutional filters `w_k : Fin (s + 1) → ℝ` at layer `k : Fin L`. -/
  filters : Fin L → Fin (s + 1) → ℝ
  /-- Hidden-layer bias vectors `b_k ∈ ℝ^{d + (k + 1) * s}` at layer `k : Fin L`. -/
  biases : (k : Fin L) → Fin (d + (k.val + 1) * s) → ℝ
  /-- Final linear readout vector `a_L ∈ ℝ^{d + L * s}`. -/
  outWeights : Fin (d + L * s) → ℝ

namespace Params

/-- All-zero parameters for an `EDCNN` of input dimension `d`, depth `L`, and filter order `s`. -/
def zero (d L s : ℕ) : Params d L s where
  filters := 0
  biases := 0
  outWeights := 0

@[simp, grind =] theorem zero_filters (d L s : ℕ) : (Params.zero d L s).filters = 0 := rfl

@[simp, grind =] theorem zero_biases (d L s : ℕ) : (Params.zero d L s).biases = 0 := rfl

@[simp, grind =] theorem zero_outWeights (d L s : ℕ) : (Params.zero d L s).outWeights = 0 := rfl

/-- Canonical `Inhabited` instance for `EDCNN.Params d L s`, witnessed by `Params.zero d L s`. -/
instance instInhabitedParams (d L s : ℕ) : Inhabited (Params d L s) := ⟨Params.zero d L s⟩

end Params

/-- Total number of free scalar parameters `n_{L,s}` in an `EDCNN` with `L` convolutional layers,
filter order `s` (length `s + 1`), and input dimension `d`:
`(s + 1) * L + (d + L * s) + ∑ k ∈ Finset.range L, (d + (k + 1) * s)`. -/
def freeParamCount (L s d : ℕ) : ℕ :=
  (s + 1) * L + (d + L * s) + ∑ k ∈ Finset.range L, (d + (k + 1) * s)

/-- Definitional equation for `EDCNN.freeParamCount`. -/
theorem freeParamCount_def (L s d : ℕ) :
    freeParamCount L s d =
      (s + 1) * L + (d + L * s) + ∑ k ∈ Finset.range L, (d + (k + 1) * s) := rfl

/-- Depth-zero `EDCNN` has `d` free parameters (the linear readout weights). -/
@[simp]
theorem freeParamCount_zero (s d : ℕ) : freeParamCount 0 s d = d := by simp [freeParamCount_def]

/-- Recurrence for `EDCNN.freeParamCount` upon adding a convolutional layer. -/
theorem freeParamCount_succ (L s d : ℕ) :
    freeParamCount (L + 1) s d =
      freeParamCount L s d + (s + 1) + s + (d + (L + 1) * s) := by
  simp only [freeParamCount_def, Finset.sum_range_succ]; ring

/-- Total number of neurons `d_{L,s}` (input, hidden, and output scalar unit) in an `EDCNN` with
`L` convolutional layers, filter order `s`, and input dimension `d`:
`1 + d + ∑ k ∈ Finset.range L, (d + (k + 1) * s)`. -/
def neuronCount (L s d : ℕ) : ℕ :=
  1 + d + ∑ k ∈ Finset.range L, (d + (k + 1) * s)

/-- Definitional equation for `EDCNN.neuronCount`. -/
theorem neuronCount_def (L s d : ℕ) :
    neuronCount L s d = 1 + d + ∑ k ∈ Finset.range L, (d + (k + 1) * s) := rfl

/-- Depth-zero `EDCNN` has `1 + d` neurons. -/
@[simp]
theorem neuronCount_zero (s d : ℕ) : neuronCount 0 s d = 1 + d := by simp [neuronCount_def]

/-- Recurrence for `EDCNN.neuronCount` upon adding a convolutional layer. -/
theorem neuronCount_succ (L s d : ℕ) :
    neuronCount (L + 1) s d = neuronCount L s d + (d + (L + 1) * s) := by
  simp only [neuronCount_def, Finset.sum_range_succ]; ring

/-- `neuronCount L s d` is always positive. -/
theorem neuronCount_pos (L s d : ℕ) : 0 < neuronCount L s d := by rw [neuronCount_def]; omega

/-- Canonical equivalence `(Σ k : Fin L, Fin (m k)) ≃ Fin (∑ k ∈ Finset.range L, m k)`
flattening a dependent tuple of `Fin (m k)` coordinates into a contiguous `Fin` index. -/
def sigmaFinEquiv (m : ℕ → ℕ) :
    (L : ℕ) → (Σ k : Fin L, Fin (m k)) ≃ Fin (∑ k ∈ Finset.range L, m k)
  | 0 =>
    { toFun := fun ⟨k, _⟩ ↦ k.elim0
      invFun := fun i ↦ i.elim0
      left_inv := fun ⟨k, _⟩ ↦ k.elim0
      right_inv := fun i ↦ i.elim0 }
  | L + 1 =>
    let eCast :
        Fin ((∑ k ∈ Finset.range L, m k) + m L) ≃ Fin (∑ k ∈ Finset.range (L + 1), m k) :=
      finCongr (Finset.sum_range_succ m L).symm
    let eSum : (Σ k : Fin L, Fin (m k)) ⊕ Fin (m L) ≃
        Fin ((∑ k ∈ Finset.range L, m k) + m L) :=
      (Equiv.sumCongr (sigmaFinEquiv m L) (Equiv.refl _)).trans finSumFinEquiv
    let eSigma : (Σ k : Fin (L + 1), Fin (m k)) ≃ (Σ k : Fin L, Fin (m k)) ⊕ Fin (m L) :=
      { toFun := fun ⟨k, r⟩ ↦
          if hk : k.val < L then Sum.inl ⟨⟨k.val, hk⟩, r⟩
          else Sum.inr (r.cast (congrArg m (show k.val = L by have hk' := k.isLt; omega)))
        invFun := Sum.elim (fun ⟨k', r'⟩ ↦ ⟨k'.castSucc, r'⟩) (fun r ↦ ⟨Fin.last L, r⟩)
        left_inv := fun ⟨k, r⟩ ↦ by
          by_cases hk : k.val < L
          · simp [hk]
          · simp only [hk, ↓reduceDIte, Sum.elim_inr]
            have hk' := k.isLt
            have hfin : Fin.last L = k := Fin.ext (by simp; omega)
            subst hfin; rfl
        right_inv := fun x ↦ by
          rcases x with ⟨k', r'⟩ | r
          · simp [k'.isLt]
          · simp }
    (eSigma.trans eSum).trans eCast

/-- Flattening bijection for the hidden-layer bias coordinates of an `EDCNN`. -/
def biasFlatEquiv (d L s : ℕ) :
    (Σ k : Fin L, Fin (d + (k.val + 1) * s)) ≃ Fin (∑ k ∈ Finset.range L, (d + (k + 1) * s)) :=
  sigmaFinEquiv (fun k ↦ d + (k + 1) * s) L

section Flattening

variable {d L s : ℕ}

/-- Flatten `θ : Params d L s` into a vector in `Fin (freeParamCount L s d) → ℝ`: filters first,
then output readout weights, then layer biases. -/
def flatten (θ : Params d L s) : Fin (freeParamCount L s d) → ℝ :=
  Fin.append
    (Fin.append
      (fun idx ↦ θ.filters (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1)
      θ.outWeights)
    (fun idx ↦ let p := (biasFlatEquiv d L s).symm idx; θ.biases p.1 p.2)

/-- Definitional equation for `EDCNN.flatten`. -/
theorem flatten_def (θ : Params d L s) :
    flatten θ = Fin.append
      (Fin.append
        (fun idx ↦ θ.filters (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1)
        θ.outWeights)
      (fun idx ↦ let p := (biasFlatEquiv d L s).symm idx; θ.biases p.1 p.2) := rfl

/-- Unflatten a coordinate vector `p : Fin (freeParamCount L s d) → ℝ` into `Params d L s`. -/
def unflatten (p : Fin (freeParamCount L s d) → ℝ) : Params d L s where
  filters k r :=
    p (Fin.castAdd (∑ j ∈ Finset.range L, (d + (j + 1) * s))
      (Fin.castAdd (d + L * s) (finProdFinEquiv (r, k))))
  biases k j :=
    p (Fin.natAdd ((s + 1) * L + (d + L * s)) (biasFlatEquiv d L s ⟨k, j⟩))
  outWeights j :=
    p (Fin.castAdd (∑ k ∈ Finset.range L, (d + (k + 1) * s)) (Fin.natAdd ((s + 1) * L) j))

@[simp, grind =]
theorem unflatten_filters (p : Fin (freeParamCount L s d) → ℝ) (k : Fin L) (r : Fin (s + 1)) :
    (unflatten p).filters k r =
      p (Fin.castAdd (∑ j ∈ Finset.range L, (d + (j + 1) * s))
        (Fin.castAdd (d + L * s) (finProdFinEquiv (r, k)))) := rfl

@[simp, grind =]
theorem unflatten_biases (p : Fin (freeParamCount L s d) → ℝ) (k : Fin L)
    (j : Fin (d + (k.val + 1) * s)) :
    (unflatten p).biases k j =
      p (Fin.natAdd ((s + 1) * L + (d + L * s)) (biasFlatEquiv d L s ⟨k, j⟩)) := rfl

@[simp, grind =]
theorem unflatten_outWeights (p : Fin (freeParamCount L s d) → ℝ) (j : Fin (d + L * s)) :
    (unflatten p).outWeights j =
      p (Fin.castAdd (∑ k ∈ Finset.range L, (d + (k + 1) * s))
        (Fin.natAdd ((s + 1) * L) j)) := rfl

@[simp, grind =]
theorem unflatten_flatten (θ : Params d L s) : unflatten (flatten θ) = θ := by
  ext k r
  · rw [unflatten_filters, flatten_def, Fin.append_left, Fin.append_left]; simp
  · rw [unflatten_biases, flatten_def, Fin.append_right]
    rw [(biasFlatEquiv d L s).symm_apply_apply]
  · rw [unflatten_outWeights, flatten_def, Fin.append_left, Fin.append_right]

@[simp, grind =]
theorem flatten_unflatten (p : Fin (freeParamCount L s d) → ℝ) : flatten (unflatten p) = p := by
  funext idx
  refine Fin.addCases (fun idx₁ ↦ ?_) (fun idx₂ ↦ ?_) idx
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx₁
    · rw [flatten_def, Fin.append_left, Fin.append_left, unflatten_filters]
      simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    · rw [flatten_def, Fin.append_left, Fin.append_right, unflatten_outWeights]
  · rw [flatten_def, Fin.append_right, unflatten_biases]; simp

/-- Explicit flattening equivalence `Params d L s ≃ (Fin (freeParamCount L s d) → ℝ)`. -/
def flattenEquiv (d L s : ℕ) : Params d L s ≃ (Fin (freeParamCount L s d) → ℝ) where
  toFun := flatten
  invFun := unflatten
  left_inv := unflatten_flatten
  right_inv := flatten_unflatten

@[simp, grind =]
theorem flattenEquiv_apply (θ : Params d L s) : flattenEquiv d L s θ = flatten θ := rfl

@[simp, grind =]
theorem flattenEquiv_symm_apply (p : Fin (freeParamCount L s d) → ℝ) :
    (flattenEquiv d L s).symm p = unflatten p := rfl

@[simp, grind =]
theorem flatten_zero (d L s : ℕ) : flatten (Params.zero d L s) = 0 := by
  have hun : unflatten (0 : Fin (freeParamCount L s d) → ℝ) = Params.zero d L s := by ext <;> rfl
  rw [← hun, flatten_unflatten]

end Flattening

/-! ### 4. Forward Pass, Regularity, Measurability, and `TauCeti` MLP Bridge -/

section Evaluation

noncomputable section

variable {d L s : ℕ}

/-- Layer-by-layer hidden activations of an `EDCNN` with ReLU nonlinearity `t ↦ max 0 t`:
`hiddenState θ x 0 = x.ofLp ∘ Fin.cast ...`, and `hiddenState θ x k.succ` applies
`expansiveConv (θ.filters k)`, adds `θ.biases k`, and applies `max 0 ·` coordinatewise. -/
def hiddenState (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d)) :
    (k : Fin (L + 1)) → Fin (d + k.val * s) → ℝ :=
  Fin.induction (x.ofLp ∘ Fin.cast (by simp)) fun k h j ↦
    max 0 (expansiveConv (θ.filters k) h
      (j.cast (by rw [Fin.val_succ, Fin.val_castSucc, Nat.succ_mul, Nat.add_assoc])) +
      θ.biases k j)

/-- Input layer (`k = 0`) of `hiddenState` is the input coordinate vector `x.ofLp`. -/
@[simp]
theorem hiddenState_zero (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d)) :
    hiddenState θ x 0 = x.ofLp ∘ Fin.cast (by simp) :=
  Fin.induction_zero ..

/-- Recursive layer transition equation for `hiddenState`. -/
@[simp]
theorem hiddenState_succ (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d)) (k : Fin L) :
    hiddenState θ x k.succ = fun j ↦
      max 0 (expansiveConv (θ.filters k) (hiddenState θ x k.castSucc)
        (j.cast (by rw [Fin.val_castSucc, Nat.succ_mul, Nat.add_assoc])) +
        θ.biases k j) :=
  Fin.induction_succ ..

/-- Every ReLU hidden-layer activation (`k ≥ 1`, written `k.succ`) is entrywise nonnegative. -/
theorem hiddenState_nonneg (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d)) (k : Fin L)
    (j : Fin (d + (k.val + 1) * s)) : 0 ≤ hiddenState θ x k.succ j := by
  rw [hiddenState_succ]; exact le_max_left 0 _

private lemma hiddenState_cast (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d))
    {a b : Fin (L + 1)} (hab : a = b) (j : Fin (d + a.val * s)) :
    hiddenState θ x a j = hiddenState θ x b (j.cast (by rw [hab])) := by subst hab; rfl

/-- Scalar output of an `EDCNN` with parameters `θ : Params d L s` on `x ∈ ℝ^d`:
`eval θ x = ∑ j : Fin (d + L * s), θ.outWeights j * hiddenState θ x (Fin.last L) j`. -/
def eval (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin (d + L * s), θ.outWeights j * hiddenState θ x (Fin.last L) j

/-- Definitional equation for `EDCNN.eval`. -/
theorem eval_def (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d)) :
    eval θ x = ∑ j : Fin (d + L * s), θ.outWeights j * hiddenState θ x (Fin.last L) j := rfl

/-- Zero parameters realize the zero function. -/
@[simp, grind =]
theorem eval_zero (x : EuclideanSpace ℝ (Fin d)) :
    eval (Params.zero d L s) x = 0 := by simp [eval_def]

/-- A depth-zero `EDCNN` computes the linear readout `∑ j, θ.outWeights (j.cast _) * x.ofLp j`. -/
theorem eval_depth_zero (θ : Params d 0 s) (x : EuclideanSpace ℝ (Fin d)) :
    eval θ x = ∑ j : Fin d, θ.outWeights (j.cast (by simp)) * x.ofLp j := by
  rw [eval_def]
  have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
  symm
  refine Finset.sum_equiv (Fin.castOrderIso (by simp)).toEquiv (by simp) fun j _ ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
  rw [hiddenState_cast θ x hlast, hiddenState_zero]
  rfl

private lemma continuous_hiddenState_uncurry (d L s : ℕ) (k : Fin (L + 1))
    (j : Fin (d + k.val * s)) :
    Continuous (fun p : (Fin (freeParamCount L s d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      hiddenState ((flattenEquiv d L s).symm p.1) p.2 k j) := by
  induction k using Fin.induction with
  | zero =>
    have hc :
        (fun p : (Fin (freeParamCount L s d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
          hiddenState ((flattenEquiv d L s).symm p.1) p.2 0 j) =
        fun p ↦ p.2.ofLp (j.cast (by simp)) := by
      funext p; simp only [hiddenState_zero, Function.comp_apply]
    rw [hc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _).comp continuous_snd
  | succ k ih =>
    simp_rw [hiddenState_succ, expansiveConv_apply]
    refine continuous_const.max (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun ℓ _ ↦ ?_
      by_cases h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s
      · simp only [Fin.val_cast, h, and_self, ↓reduceDIte]
        have hf : Continuous (fun p : (Fin (freeParamCount L s d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
            ((flattenEquiv d L s).symm p.1).filters k ⟨j.val - ℓ.val, by omega⟩) := by
          simp only [flattenEquiv_symm_apply, unflatten_filters]
          exact (continuous_apply _).comp continuous_fst
        exact hf.mul (ih ℓ)
      · simp only [Fin.val_cast, h, ↓reduceDIte]
        exact continuous_const
    · simp only [flattenEquiv_symm_apply, unflatten_biases]
      exact (continuous_apply _).comp continuous_fst

/-- Joint continuity of `EDCNN.eval` in flattened parameters and input `x ∈ ℝ^d`. -/
theorem continuous_eval_uncurry (d L s : ℕ) :
    Continuous (fun p : (Fin (freeParamCount L s d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      eval ((flattenEquiv d L s).symm p.1) p.2) := by
  simp_rw [eval_def]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ ?_
  · simp only [flattenEquiv_symm_apply, unflatten_outWeights]
    exact (continuous_apply _).comp continuous_fst
  · exact continuous_hiddenState_uncurry d L s (Fin.last L) j

/-- For any fixed parameter tuple `θ : Params d L s`, `EDCNN.eval θ` is continuous on `ℝ^d`. -/
theorem continuous_eval (θ : Params d L s) : Continuous (eval θ) := by
  have heq : eval θ = fun x ↦ eval ((flattenEquiv d L s).symm (flattenEquiv d L s θ)) x := by
    funext x; simp
  rw [heq]
  exact (continuous_eval_uncurry d L s).comp (continuous_const.prodMk continuous_id)

/-- For any fixed parameter tuple `θ : Params d L s`, `EDCNN.eval θ` is Borel measurable on
`ℝ^d`. -/
theorem measurable_eval (θ : Params d L s) : Measurable (eval θ) :=
  (continuous_eval θ).measurable

/-- The `TauCeti.Neuromanifold.MLPSpec` of depth `L + 1` corresponding to an `EDCNN` with input
dimension `d`, `L` ReLU convolutional hidden layers, and linear scalar readout. -/
def mlpSpec (d L s : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) where
  width k := if k.val ≤ L then d + k.val * s else 1
  activation _ t := max 0 t

/-- Input width of `EDCNN.mlpSpec d L s` equals `d`. -/
@[simp]
theorem mlpSpec_width_zero (d L s : ℕ) : (mlpSpec d L s).width 0 = d := by simp [mlpSpec]

/-- Hidden-layer widths `k.castSucc` (`k : Fin (L + 1)`) of `EDCNN.mlpSpec d L s` equal
`d + (k : ℕ) * s`. -/
@[simp]
theorem mlpSpec_width_castSucc (d L s : ℕ) (k : Fin (L + 1)) :
    (mlpSpec d L s).width k.castSucc = d + k.val * s := by
  have hk : k.val ≤ L := Nat.lt_succ_iff.mp k.isLt
  simp [mlpSpec, hk]

/-- Output width of `EDCNN.mlpSpec d L s` equals `1`. -/
@[simp]
theorem mlpSpec_width_last (d L s : ℕ) :
    (mlpSpec d L s).width (Fin.last (L + 1)) = 1 := by simp [mlpSpec]

/-- Every hidden activation of `EDCNN.mlpSpec d L s` is scalar ReLU `t ↦ max 0 t`. -/
@[simp]
theorem mlpSpec_activation (d L s : ℕ) (j : Fin L) :
    (mlpSpec d L s).activation j = fun t : ℝ ↦ max 0 t := rfl

/-- Hidden-layer successor width formula for `i : Fin (L + 1)` with `i.val < L`. -/
theorem mlpSpec_width_succ_of_lt (d L s : ℕ) {i : Fin (L + 1)} (hi : i.val < L) :
    (mlpSpec d L s).width i.succ = d + (i.val + 1) * s := by
  have hle : i.val + 1 ≤ L := hi
  simp [mlpSpec, hle]

/-- Embed `EDCNN` parameters `θ : Params d L s` into `(mlpSpec d L s).Parameters` using
`expansiveToeplitz` matrices at convolutional layers `0, …, L - 1` and `θ.outWeights` as the
linear readout layer. -/
def toMLPParams (θ : Params d L s) : (mlpSpec d L s).Parameters := fun i ↦
  if hi : i.val < L then
    let k : Fin L := ⟨i, hi⟩
    (Matrix.of fun r c ↦
        expansiveToeplitz (θ.filters k)
          (r.cast (by rw [mlpSpec_width_succ_of_lt d L s hi, Nat.succ_mul, Nat.add_assoc]))
          (c.cast (mlpSpec_width_castSucc d L s i)),
      fun r ↦ θ.biases k (r.cast (mlpSpec_width_succ_of_lt d L s hi)))
  else
    (Matrix.of fun _ c ↦
        θ.outWeights (c.cast (by
          have heq : i.val = L := by have := i.isLt; omega
          rw [mlpSpec_width_castSucc d L s i, heq])),
      0)

private lemma evalPrefix_cast {K : Type*} [NonUnitalNonAssocSemiring K] {M : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec K M) (ψ : A.Parameters) (x : Fin (A.width 0) → K)
    {a b : Fin (M + 1)} (hab : a = b) (r : Fin (A.width a)) :
    A.evalPrefix ψ x a r = A.evalPrefix ψ x b (r.cast (congrArg A.width hab)) := by subst hab; rfl

/-- Each `hiddenState θ x k` agrees with the `k`-th `MLPSpec.evalPrefix` of `toMLPParams θ`. -/
theorem hiddenState_eq_mlpSpec_evalPrefix (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin (L + 1)) (j : Fin (d + k.val * s)) :
    hiddenState θ x k j =
      (mlpSpec d L s).evalPrefix (toMLPParams θ)
        (x.ofLp ∘ Fin.cast (mlpSpec_width_zero d L s)) k.castSucc
        (j.cast (mlpSpec_width_castSucc d L s k).symm) := by
  induction k using Fin.induction with
  | zero =>
    rw [hiddenState_zero, evalPrefix_cast (mlpSpec d L s) (toMLPParams θ) _ Fin.castSucc_zero,
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
    rfl
  | succ k ih =>
    have hsucc : (k.succ.castSucc : Fin (L + 2)) = k.castSucc.succ := by ext; simp
    rw [evalPrefix_cast (mlpSpec d L s) (toMLPParams θ) _ hsucc,
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ,
      TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc, mlpSpec_activation, hiddenState_succ]
    dsimp only
    congr 1
    have hlt : k.castSucc.val < L := k.isLt
    have hmul :
        (Matrix.mulVec (toMLPParams θ k.castSucc).1
          ((mlpSpec d L s).evalPrefix (toMLPParams θ)
            (x.ofLp ∘ Fin.cast (mlpSpec_width_zero d L s)) k.castSucc.castSucc))
          ((j.cast (mlpSpec_width_castSucc d L s k.succ).symm).cast
            (congrArg (mlpSpec d L s).width hsucc)) =
        expansiveConv (θ.filters k) (hiddenState θ x k.castSucc)
          (j.cast (by rw [Fin.val_succ, Fin.val_castSucc, Nat.succ_mul, Nat.add_assoc])) := by
      rw [expansiveConv_eq_mulVec_toeplitz]
      simp only [Matrix.mulVec, dotProduct]
      have hcast_eq : (toMLPParams θ k.castSucc).1 =
          Matrix.of fun r c ↦
            expansiveToeplitz (θ.filters k)
              (r.cast (by
                rw [mlpSpec_width_succ_of_lt d L s hlt, Fin.val_castSucc, Nat.succ_mul,
                  Nat.add_assoc]))
              (c.cast (mlpSpec_width_castSucc d L s k.castSucc)) := by
        simp [toMLPParams]
      rw [hcast_eq]
      refine Finset.sum_equiv (Fin.castOrderIso (mlpSpec_width_castSucc d L s k.castSucc)).toEquiv
        (by simp) (fun c _ ↦ ?_)
      simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Matrix.of_apply]
      have hid := ih (c.cast (mlpSpec_width_castSucc d L s k.castSucc))
      have hcast_eval :
          (mlpSpec d L s).evalPrefix (toMLPParams θ)
            (x.ofLp ∘ Fin.cast (mlpSpec_width_zero d L s)) k.castSucc.castSucc c =
          hiddenState θ x k.castSucc (c.cast (mlpSpec_width_castSucc d L s k.castSucc)) := by
        rw [hid]
        exact congrArg _ (Fin.ext (by simp))
      rw [hcast_eval]
      congr 2
    have hbias :
        (toMLPParams θ k.castSucc).2
          ((j.cast (mlpSpec_width_castSucc d L s k.succ).symm).cast
            (congrArg (mlpSpec d L s).width hsucc)) =
          θ.biases k j := by
      simp only [toMLPParams, hlt, ↓reduceDIte]
      exact congrArg (θ.biases k) (Fin.ext (by simp))
    rw [hmul, hbias]

/-- `EDCNN.eval θ x` equals the single output coordinate of
`TauCeti.Neuromanifold.MLPSpec.realize` for `mlpSpec d L s` and `toMLPParams θ`. -/
theorem eval_eq_mlpSpec_realize (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d)) :
    eval θ x =
      (mlpSpec d L s).realize (toMLPParams θ)
        (x.ofLp ∘ Fin.cast (mlpSpec_width_zero d L s))
        ⟨0, by rw [mlpSpec_width_last]; exact Nat.zero_lt_one⟩ := by
  rw [TauCeti.Neuromanifold.MLPSpec.realize_succ, eval_def]
  have hbias :
      (toMLPParams θ (Fin.last L)).2
        ⟨0, by rw [Fin.succ_last, mlpSpec_width_last]; exact Nat.zero_lt_one⟩ = 0 := by
    simp [toMLPParams]
  have hw : (toMLPParams θ (Fin.last L)).1 =
      Matrix.of fun _ c ↦
        θ.outWeights
          (c.cast (by rw [mlpSpec_width_castSucc d L s (Fin.last L), Fin.val_last])) := by
    simp [toMLPParams]
  simp only [Pi.add_apply, hbias, add_zero, Matrix.mulVec, dotProduct, hw, Matrix.of_apply]
  symm
  refine Finset.sum_equiv (Fin.castOrderIso (by
      rw [mlpSpec_width_castSucc d L s (Fin.last L), Fin.val_last])).toEquiv
    (by simp) (fun c _ ↦ ?_)
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
  have hp := hiddenState_eq_mlpSpec_evalPrefix θ x (Fin.last L)
    (c.cast (by rw [mlpSpec_width_castSucc d L s (Fin.last L), Fin.val_last]))
  have hcast_prefix :
      (mlpSpec d L s).evalPrefix (toMLPParams θ)
        (x.ofLp ∘ Fin.cast (mlpSpec_width_zero d L s)) (Fin.last L).castSucc c =
      hiddenState θ x (Fin.last L)
        (c.cast (by rw [mlpSpec_width_castSucc d L s (Fin.last L), Fin.val_last])) := by
    rw [hp]
    exact congrArg _ (Fin.ext (by simp))
  rw [hcast_prefix]

end

end Evaluation

/-! ### 5. Hypothesis Space, Constants, and Depth Monotonicity -/

section HypothesisSpace

noncomputable section

/-- The `EDCNN` hypothesis space `ℋ_{L,s}` of functions `EuclideanSpace ℝ (Fin d) → ℝ` realizable
by depth-`L` expansive deep convolutional networks with filter order `s`. -/
def hypothesisSpace (d L s : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Set.range (fun θ : Params d L s ↦ eval θ)

/-- Definitional equation for `EDCNN.hypothesisSpace`. -/
theorem hypothesisSpace_def (d L s : ℕ) :
    hypothesisSpace d L s = Set.range (fun θ : Params d L s ↦ eval θ) := rfl

/-- Membership characterization for `EDCNN.hypothesisSpace`. -/
@[simp, grind =]
theorem mem_hypothesisSpace_iff {d L s : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ hypothesisSpace d L s ↔ ∃ θ : Params d L s, eval θ = f :=
  Iff.rfl

/-- Every realized network belongs to its hypothesis space. -/
theorem eval_mem_hypothesisSpace {d L s : ℕ} (θ : Params d L s) :
    eval θ ∈ hypothesisSpace d L s := ⟨θ, rfl⟩

/-- The zero function belongs to `EDCNN.hypothesisSpace d L s` for all `d, L, s`. -/
theorem zero_mem_hypothesisSpace (d L s : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ hypothesisSpace d L s :=
  ⟨Params.zero d L s, funext eval_zero⟩

/-- Scaling an `EDCNN` function by a scalar preserves `EDCNN.hypothesisSpace d L s`. -/
theorem smul_mem_hypothesisSpace {d L s : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ hypothesisSpace d L s) (c : ℝ) : c • f ∈ hypothesisSpace d L s := by
  rcases hf with ⟨θ, rfl⟩
  refine ⟨⟨θ.filters, θ.biases, c • θ.outWeights⟩, funext fun x ↦ ?_⟩
  dsimp only
  simp only [Pi.smul_apply, smul_eq_mul, eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : hiddenState ⟨θ.filters, θ.biases, c • θ.outWeights⟩ x (Fin.last L) j =
      hiddenState θ x (Fin.last L) j := by
    have hall : ∀ (k : Fin (L + 1)) (i : Fin (d + k.val * s)),
        hiddenState ⟨θ.filters, θ.biases, c • θ.outWeights⟩ x k i = hiddenState θ x k i := by
      intro k
      induction k using Fin.induction with
      | zero => intro i; simp [hiddenState_zero]
      | succ k ih =>
        intro i; simp only [hiddenState_succ]
        have hprev : hiddenState ⟨θ.filters, θ.biases, c • θ.outWeights⟩ x k.castSucc =
            hiddenState θ x k.castSucc := funext ih
        rw [hprev]
    exact hall (Fin.last L) j
  rw [hs]; ring

/-- For `1 ≤ L` and `0 < d + L * s` (equivalently `0 < d ∨ 0 < s`), every constant function
`fun _ ↦ c` belongs to `EDCNN.hypothesisSpace d L s`. -/
theorem const_mem_hypothesisSpace {d L s : ℕ} (hL : 1 ≤ L) (hdim : 0 < d + L * s) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ hypothesisSpace d L s := by
  let θ : Params d L s :=
    { filters := 0
      biases := fun _ _ ↦ 1
      outWeights := fun j ↦ if j.val = 0 then c else 0 }
  refine ⟨θ, funext fun x ↦ ?_⟩
  dsimp only
  have hlast : (Fin.last L : Fin (L + 1)) = (⟨L - 1, by omega⟩ : Fin L).succ := by
    ext; simp [Nat.sub_add_cancel hL]
  have hhid : ∀ j : Fin (d + L * s), hiddenState θ x (Fin.last L) j = 1 := by
    intro j; rw [hiddenState_cast θ x hlast, hiddenState_succ]; simp [θ]
  rw [eval_def]
  have huniq : ∀ j ∈ (Finset.univ : Finset (Fin (d + L * s))), j ≠ ⟨0, hdim⟩ →
      θ.outWeights j * hiddenState θ x (Fin.last L) j = 0 := by
    intro j _ hne; have hj0 : j.val ≠ 0 := fun hz ↦ hne (Fin.ext hz); simp [θ, hj0]
  rw [Finset.sum_eq_single ⟨0, hdim⟩ huniq (fun hmem ↦ False.elim (hmem (Finset.mem_univ _))),
    hhid ⟨0, hdim⟩]
  simp [θ]

private def padLastLayer {d L s : ℕ} (θ : Params d L s) : Params d (L + 1) s where
  filters := Fin.lastCases (deltaFilter s) θ.filters
  biases := Fin.lastCases 0 θ.biases
  outWeights j := if hj : j.val < d + L * s then θ.outWeights ⟨j.val, hj⟩ else 0

private lemma hiddenState_padLastLayer {d L s : ℕ} (θ : Params d L s)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (L + 1)) (j : Fin (d + k.val * s)) :
    hiddenState (padLastLayer θ) x k.castSucc j = hiddenState θ x k j := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hsucc : (k.succ.castSucc : Fin (L + 2)) = k.castSucc.succ := by ext; simp
    rw [hiddenState_cast (padLastLayer θ) x hsucc, hiddenState_succ, hiddenState_succ]
    dsimp only
    have hf : (padLastLayer θ).filters k.castSucc = θ.filters k := by simp [padLastLayer]
    have hb : (padLastLayer θ).biases k.castSucc = θ.biases k := by
      simp [padLastLayer, Fin.lastCases_castSucc]
    have hprev : hiddenState (padLastLayer θ) x k.castSucc.castSucc =
        hiddenState θ x k.castSucc := funext ih
    rw [hf, hb, hprev]
    congr 2

/-- One-step depth monotonicity for `1 ≤ L`: `hypothesisSpace d L s ⊆ hypothesisSpace d (L + 1) s`,
obtained by inserting a ReLU-invariant identity layer (`deltaFilter s` and zero bias) and
zero-padding `outWeights`. -/
theorem hypothesisSpace_subset_succ {d L s : ℕ} (hL : 1 ≤ L) :
    hypothesisSpace d L s ⊆ hypothesisSpace d (L + 1) s := by
  rintro f ⟨θ, rfl⟩
  refine ⟨padLastLayer θ, funext fun x ↦ ?_⟩
  dsimp only
  rw [eval_def, eval_def]
  have hlast_succ : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ := by ext; simp
  have hdim_le : d + L * s ≤ d + (L + 1) * s := by rw [Nat.succ_mul]; omega
  have hsub :
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb hdim_le),
        (padLastLayer θ).outWeights j * hiddenState (padLastLayer θ) x (Fin.last (L + 1)) j =
      ∑ j : Fin (d + (L + 1) * s),
        (padLastLayer θ).outWeights j * hiddenState (padLastLayer θ) x (Fin.last (L + 1)) j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hmem ↦ ?_
    have hge : d + L * s ≤ j.val := by
      by_contra hlt; push Not at hlt
      exact hmem (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [padLastLayer, Nat.not_lt.mpr hge]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : (padLastLayer θ).outWeights (Fin.castLEEmb hdim_le j) = θ.outWeights j := by
    simp [padLastLayer, j.isLt]
  have hhs :
      hiddenState (padLastLayer θ) x (Fin.last (L + 1)) (Fin.castLEEmb hdim_le j) =
        hiddenState θ x (Fin.last L) j := by
    rw [hiddenState_cast (padLastLayer θ) x hlast_succ, hiddenState_succ]
    dsimp only
    have hf : (padLastLayer θ).filters (Fin.last L) = deltaFilter s := by simp [padLastLayer]
    have hb : (padLastLayer θ).biases (Fin.last L) = 0 := by simp [padLastLayer]
    rw [hf, hb, Pi.zero_apply, add_zero]
    have hprev : hiddenState (padLastLayer θ) x (Fin.last L).castSucc =
        hiddenState θ x (Fin.last L) := funext (hiddenState_padLastLayer θ x (Fin.last L))
    rw [hprev, expansiveConv_deltaFilter]
    simp only [Fin.val_cast, Fin.castLEEmb_apply, Fin.val_castLE, Fin.val_castSucc, Fin.val_last,
      j.isLt, ↓reduceDIte]
    have hlast_prev : (Fin.last L : Fin (L + 1)) = (⟨L - 1, by omega⟩ : Fin L).succ := by
      ext; simp [Nat.sub_add_cancel hL]
    have hnonneg : 0 ≤ hiddenState θ x (Fin.last L) j := by
      rw [hiddenState_cast θ x hlast_prev]
      exact hiddenState_nonneg θ x ⟨L - 1, by omega⟩ _
    exact max_eq_right hnonneg
  rw [hw, hhs]

/-- Depth monotonicity of `EDCNN` hypothesis spaces: for `1 ≤ L ≤ L'`,
`hypothesisSpace d L s ⊆ hypothesisSpace d L' s`. -/
theorem hypothesisSpace_mono {d L L' s : ℕ} (hL : 1 ≤ L) (hLL' : L ≤ L') :
    hypothesisSpace d L s ⊆ hypothesisSpace d L' s := by
  induction hLL' with
  | refl => exact Set.Subset.rfl
  | @step m hm ih => exact ih.trans (hypothesisSpace_subset_succ (hL.trans hm))

end

end HypothesisSpace

end EDCNN

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

noncomputable section

/-- Non-vacuity witness for `expansiveConv` at `D = 2, s = 2`:
`![1, 2, 3] * ![1, 2] = ![1, 4, 7, 6]`. -/
theorem witness_expansiveConv_fin2 :
    expansiveConv (![1, 2, 3] : Fin 3 → ℝ) (![1, 2] : Fin 2 → ℝ) = ![1, 4, 7, 6] := by
  funext j
  fin_cases j <;> simp [expansiveConv_apply, Fin.sum_univ_two] <;> norm_num

/-- Non-vacuity witness bridging `contractingConv` and `TauCeti.Neuromanifold.convolution` at
`D = 4, s = 2`. -/
theorem witness_contractingConv_tauCeti :
    contractingConv (![1, 2, 3] : Fin 3 → ℝ) (![1, 2, 3, 4] : Fin 4 → ℝ) = ![14, 20] ∧
      contractingConv (![1, 2, 3] : Fin 3 → ℝ) (![1, 2, 3, 4] : Fin 4 → ℝ) =
        TauCeti.Neuromanifold.convolution (n := 4) (k := 3) (s := 1) (m := 2) (by omega)
          ![1, 2, 3] ![1, 2, 3, 4] := by
  refine ⟨?_, contractingConv_eq_tauCeti_convolution (by omega) _ _⟩
  funext j
  fin_cases j <;> simp [contractingConv_apply, Fin.sum_univ_three] <;> norm_num

/-- Non-vacuity witness for `vecToPoly_expansiveConv` at `D = 2, s = 2`. -/
theorem witness_vecToPoly_expansiveConv :
    vecToPoly (expansiveConv (![1, 2, 3] : Fin 3 → ℝ) (![1, 2] : Fin 2 → ℝ)) =
        filterToPoly (![1, 2, 3] : Fin 3 → ℝ) * vecToPoly (![1, 2] : Fin 2 → ℝ) ∧
      filterToPoly (![1, 2, 3] : Fin 3 → ℝ) * vecToPoly (![1, 2] : Fin 2 → ℝ) =
        Polynomial.C 1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 7 * Polynomial.X ^ 2 +
          Polynomial.C 6 * Polynomial.X ^ 3 := by
  refine ⟨vecToPoly_expansiveConv _ _, ?_⟩
  rw [← vecToPoly_expansiveConv, witness_expansiveConv_fin2, vecToPoly_def, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

namespace EDCNN

/-- Concrete parameter and neuron counts at `d = 2, L = 1, s = 2`: `n_{1,2} = 11` and
`d_{1,2} = 7`. -/
theorem witness_counts_fin2 :
    freeParamCount 1 2 2 = 11 ∧ neuronCount 1 2 2 = 7 := by
  norm_num [freeParamCount_def, neuronCount_def]

/-- Non-vacuity witness for `const_mem_hypothesisSpace` on `EuclideanSpace ℝ (Fin 2)` at
`d = 2, L = 1, s = 2`. -/
theorem witness_const_mem_hypothesisSpace_fin2 :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (5 : ℝ)) ∈ hypothesisSpace 2 1 2 :=
  const_mem_hypothesisSpace (by omega) (by omega) 5

/-- Non-constant realized function witness in `EDCNN.hypothesisSpace 2 1 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_nonconst_realized_fin2 :
    ∃ θ : Params 2 1 2,
      eval θ ∈ hypothesisSpace 2 1 2 ∧
        eval θ (WithLp.toLp 2 ![0, 0]) ≠ eval θ (WithLp.toLp 2 ![1, 0]) := by
  let θ : Params 2 1 2 :=
    { filters := fun _ ↦ ![1, 0, 0]
      biases := 0
      outWeights := ![1, 0, 0, 0] }
  refine ⟨θ, eval_mem_hypothesisSpace θ, ?_⟩
  have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hhs : ∀ x, hiddenState θ x (Fin.last 1) 0 = max 0 (x.ofLp 0) := fun x ↦ by
    rw [hiddenState_cast θ x h1, hiddenState_succ]
    simp [expansiveConv_apply, θ]
  have h0 : eval θ (WithLp.toLp 2 ![0, 0]) = 0 := by
    rw [eval_def, Fin.sum_univ_four, hhs]
    simp [θ]
  have h2 : eval θ (WithLp.toLp 2 ![1, 0]) = 1 := by
    rw [eval_def, Fin.sum_univ_four, hhs]
    simp [θ]
  rw [h0, h2]; norm_num

/-- Sharpness witness for `1 ≤ L` in `const_mem_hypothesisSpace`: at `L = 0`, nonzero constants
cannot be realized because depth-zero `EDCNN` functions vanish at `0`. -/
theorem witness_not_const_mem_hypothesisSpace_depth_zero :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∉ hypothesisSpace 2 0 2 := by
  rintro ⟨θ, hθ⟩
  have h0 := congrFun hθ 0
  dsimp only at h0
  rw [eval_depth_zero] at h0
  simp at h0

/-- Sharpness witness for `0 < d + L * s` in `const_mem_hypothesisSpace`: at `d = 0, s = 0`,
no nonzero constant is in `hypothesisSpace 0 1 0`. -/
theorem witness_not_const_mem_hypothesisSpace_zero_zero :
    (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) ∉ hypothesisSpace 0 1 0 := by
  rintro ⟨θ, hθ⟩
  have h0 := congrFun hθ 0
  dsimp only at h0
  simp [eval_def] at h0

/-- Sharpness witness for `1 ≤ L` in `hypothesisSpace_mono`: at `d = 1, s = 0`,
`hypothesisSpace 1 0 0` is not contained in `hypothesisSpace 1 1 0` (the identity coordinate map
takes both `1` and `-1`, whereas every 1-neuron ReLU function has constant sign). -/
theorem witness_not_hypothesisSpace_zero_subset_one :
    ¬ (hypothesisSpace 1 0 0 ⊆ hypothesisSpace 1 1 0) := by
  intro hsub
  let θ₀ : Params 1 0 0 :=
    { filters := Fin.elim0
      biases := fun k ↦ k.elim0
      outWeights := ![1] }
  have hmem : eval θ₀ ∈ hypothesisSpace 1 1 0 := hsub (eval_mem_hypothesisSpace θ₀)
  rcases hmem with ⟨θ₁, hθ₁⟩
  have heq_pos := congrFun hθ₁ (WithLp.toLp 2 ![1])
  have heq_neg := congrFun hθ₁ (WithLp.toLp 2 ![-1])
  dsimp only at heq_pos heq_neg
  have hv_pos : eval θ₀ (WithLp.toLp 2 ![1]) = 1 := by simp [eval_depth_zero, θ₀]
  have hv_neg : eval θ₀ (WithLp.toLp 2 ![-1]) = -1 := by simp [eval_depth_zero, θ₀]
  rw [hv_pos] at heq_pos
  rw [hv_neg] at heq_neg
  have hnonneg : ∀ x, 0 ≤ hiddenState θ₁ x (Fin.last 1) 0 := fun x ↦
    hiddenState_nonneg θ₁ x 0 0
  have hpos_val : eval θ₁ (WithLp.toLp 2 ![1]) =
      θ₁.outWeights 0 * hiddenState θ₁ (WithLp.toLp 2 ![1]) (Fin.last 1) 0 := by simp [eval_def]
  have hneg_val : eval θ₁ (WithLp.toLp 2 ![-1]) =
      θ₁.outWeights 0 * hiddenState θ₁ (WithLp.toLp 2 ![-1]) (Fin.last 1) 0 := by simp [eval_def]
  rw [hpos_val] at heq_pos
  rw [hneg_val] at heq_neg
  rcases le_total 0 (θ₁.outWeights 0) with hw | hw
  · have hle : θ₁.outWeights 0 * hiddenState θ₁ (WithLp.toLp 2 ![-1]) (Fin.last 1) 0 ≥ 0 :=
      mul_nonneg hw (hnonneg _)
    linarith
  · have hle : θ₁.outWeights 0 * hiddenState θ₁ (WithLp.toLp 2 ![1]) (Fin.last 1) 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hw (hnonneg _)
    linarith

end EDCNN

end

end Witnesses

end ConvolutionalNetwork
