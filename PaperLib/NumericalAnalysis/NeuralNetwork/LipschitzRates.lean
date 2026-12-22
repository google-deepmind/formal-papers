module

public import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzApproximation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Box Rescaling and Quantitative ReLU Approximation Rates for Lipschitz Maps

This module rescales the everywhere-uniform unit-cube ReLU approximators of
`LipschitzApproximation` and `ShiftedGridWeights` to arbitrary symmetric closed boxes
`[-M, M]^d` (`d ≥ 1`, `M > 0`), bridges Lipschitz continuity between `EuclideanSpace ℝ (Fin d)`
and `Fin d → ℝ`, and establishes explicit quantitative depth and parameter-count rate theorems
for multi-output Lipschitz functions.

## Main declarations

* `NeuralNetwork.boxToCubeMap`, `NeuralNetwork.cubeToBoxMap`,
  `NeuralNetwork.ANN.boxToCubeAffine`, `NeuralNetwork.ANN.rescaleFromBox`:
  affine rescaling between `[-M, M]^d` and `[0, 1]^d` preserving network depth, hidden widths,
  strict dimension positivity, and parameter count.
* `NeuralNetwork.lipschitzWith_toLp`, `NeuralNetwork.closedEuclidBox_subset_closedBall`,
  `NeuralNetwork.lipschitzOnWith_toLp_of_closedEuclidBox`,
  `NeuralNetwork.lipschitzOnWith_toLp_of_closedEuclidBox_sqrt`,
  `NeuralNetwork.lipschitzOnWith_toLp_of_closedBall`: Euclidean-to-coordinate Lipschitz bridges.
* `NeuralNetwork.ANN.scaledInterp1DRelu`, `NeuralNetwork.ANN.scaledLipschitzApproxRelu`:
  box-rescaled scalar ReLU approximators for `d = 1` and general `d ≥ 1`.
* `NeuralNetwork.ANN.lipRateDepthConst`, `NeuralNetwork.ANN.lipRateParamConst`,
  `NeuralNetwork.ANN.exists_ann_lipschitz_approx_coordBox`,
  `NeuralNetwork.ANN.exists_packed_ann_lipschitz_approx_coordBox`,
  `NeuralNetwork.ANN.exists_ann_lipschitz_approx_euclidBox`: multi-output quantitative ReLU
  approximation rate theorems with logarithmic depth and polynomial parameter bounds.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace NeuralNetwork

/-! ### Affine Box Rescaling Between `[-M, M]^d` and `[0, 1]^d` -/

/-- Affine map `x ↦ (1 / (2 * M)) • x + 1 / 2` sending `closedCoordBox d M` onto
`unitCoordCube d`. -/
noncomputable def boxToCubeMap {d : ℕ} (M : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (1 / (2 * M)) * x i + 1 / 2

lemma boxToCubeMap_def {d : ℕ} (M : ℝ) (x : Fin d → ℝ) :
    boxToCubeMap M x = fun i ↦ (1 / (2 * M)) * x i + 1 / 2 := by rfl

@[simp, grind =] lemma boxToCubeMap_apply {d : ℕ} (M : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    boxToCubeMap M x i = (1 / (2 * M)) * x i + 1 / 2 := by rfl

/-- Inverse affine map `u ↦ 2 * M * (u - 1 / 2)` sending `unitCoordCube d` onto
`closedCoordBox d M`. -/
noncomputable def cubeToBoxMap {d : ℕ} (M : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ 2 * M * (u i - 1 / 2)

lemma cubeToBoxMap_def {d : ℕ} (M : ℝ) (u : Fin d → ℝ) :
    cubeToBoxMap M u = fun i ↦ 2 * M * (u i - 1 / 2) := by rfl

@[simp, grind =] lemma cubeToBoxMap_apply {d : ℕ} (M : ℝ) (u : Fin d → ℝ) (i : Fin d) :
    cubeToBoxMap M u i = 2 * M * (u i - 1 / 2) := by rfl

lemma cubeToBoxMap_boxToCubeMap {d : ℕ} {M : ℝ} (hM : M ≠ 0) (x : Fin d → ℝ) :
    cubeToBoxMap M (boxToCubeMap M x) = x := by
  ext i
  rw [cubeToBoxMap_apply, boxToCubeMap_apply]
  field_simp [hM]
  ring

lemma boxToCubeMap_cubeToBoxMap {d : ℕ} {M : ℝ} (hM : M ≠ 0) (u : Fin d → ℝ) :
    boxToCubeMap M (cubeToBoxMap M u) = u := by
  ext i
  rw [boxToCubeMap_apply, cubeToBoxMap_apply]
  field_simp [hM]
  ring

lemma boxToCubeMap_mem_unitCoordCube {d : ℕ} {M : ℝ} (hM : 0 < M) {x : Fin d → ℝ}
    (hx : x ∈ closedCoordBox d M) : boxToCubeMap M x ∈ unitCoordCube d := by
  rw [mem_unitCoordCube_iff]
  rw [mem_closedCoordBox_iff] at hx
  intro i
  rcases hx i with ⟨hlo, hhi⟩
  have hinv : 0 < 1 / (2 * M) := by positivity
  rw [boxToCubeMap_apply]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo hinv.le
    have h0 : 1 / (2 * M) * (-M) + 1 / 2 = 0 := by field_simp [hM.ne']; ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hhi hinv.le
    have h0 : 1 / (2 * M) * M + 1 / 2 = 1 := by field_simp [hM.ne']; ring
    linarith

lemma cubeToBoxMap_mem_closedCoordBox {d : ℕ} {M : ℝ} (hM : 0 ≤ M) {u : Fin d → ℝ}
    (hu : u ∈ unitCoordCube d) : cubeToBoxMap M u ∈ closedCoordBox d M := by
  rw [mem_closedCoordBox_iff]
  rw [mem_unitCoordCube_iff] at hu
  intro i
  rcases hu i with ⟨h0, h1⟩
  rw [cubeToBoxMap_apply]
  constructor <;> nlinarith

lemma mem_closedCoordBox_iff_boxToCubeMap_mem_unitCoordCube {d : ℕ} {M : ℝ} (hM : 0 < M)
    {x : Fin d → ℝ} : x ∈ closedCoordBox d M ↔ boxToCubeMap M x ∈ unitCoordCube d :=
  ⟨boxToCubeMap_mem_unitCoordCube hM, fun hx ↦ by
    rw [← cubeToBoxMap_boxToCubeMap hM.ne' x]
    exact cubeToBoxMap_mem_closedCoordBox hM.le hx⟩

lemma cubeToBoxMap_lipschitzWith {d : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith (2 * M).toNNReal (cubeToBoxMap (d := d) M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.coe_toNNReal (2 * M) (by positivity), dist_eq_norm,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, cubeToBoxMap_apply, cubeToBoxMap_apply, Real.norm_eq_abs]
  have hdiff : 2 * M * (u i - 1 / 2) - 2 * M * (v i - 1 / 2) = 2 * M * (u i - v i) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [Real.dist_eq, dist_eq_norm] using norm_le_pi_norm (u - v) i

lemma cubeToBoxMap_lipschitzOnWith {d : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith (2 * M).toNNReal (cubeToBoxMap (d := d) M) (unitCoordCube d) :=
  (cubeToBoxMap_lipschitzWith hM).lipschitzOnWith

private lemma norm_sub_zero_le_of_mem_closedCoordBox {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {x : Fin d → ℝ} (hx : x ∈ closedCoordBox d M) : dist x 0 ≤ M := by
  rw [mem_closedCoordBox_iff] at hx
  rw [dist_zero_right, pi_norm_le_iff_of_nonneg hM]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact hx i

namespace ANN

/-- Single-layer affine network `x ↦ (1 / (2 * M)) • x + 1 / 2` mapping `[-M, M]^d` onto
`[0, 1]^d`. -/
noncomputable def boxToCubeAffine (d : ℕ) (M : ℝ) : ANN :=
  affineANN ((1 / (2 * M)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ 1 / 2)

lemma boxToCubeAffine_def (d : ℕ) (M : ℝ) :
    boxToCubeAffine d M =
      affineANN ((1 / (2 * M)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ 1 / 2) := by rfl

@[simp, grind =] lemma inDim_boxToCubeAffine (d : ℕ) (M : ℝ) :
    (boxToCubeAffine d M).inDim = d := by rfl

@[simp, grind =] lemma outDim_boxToCubeAffine (d : ℕ) (M : ℝ) :
    (boxToCubeAffine d M).outDim = d := by rfl

@[simp, grind =] lemma length_boxToCubeAffine (d : ℕ) (M : ℝ) :
    (boxToCubeAffine d M).length = 1 := by rfl

@[simp, grind =] lemma dims_boxToCubeAffine (d : ℕ) (M : ℝ) :
    (boxToCubeAffine d M).dims = [d, d] := by rfl

@[simp, grind =] lemma hasPosDims_boxToCubeAffine (d : ℕ) (M : ℝ) :
    (boxToCubeAffine d M).HasPosDims ↔ 0 < d := by
  rw [boxToCubeAffine_def, hasPosDims_affineANN, and_self]

@[simp, grind =] lemma realizeAt_boxToCubeAffine (d : ℕ) (M : ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (boxToCubeAffine d M).realizeAt a (inDim_boxToCubeAffine d M)
      (outDim_boxToCubeAffine d M) x = boxToCubeMap M x := by
  ext i
  rw [realizeAt_apply]
  have hgen : ∀ (Γ : ANN)
      (hΓ : Γ = affineANN ((1 / (2 * M)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ ↦ 1 / 2))
      (hin : Γ.inDim = d) (hout : Γ.outDim = d),
      Γ.realize a (castVec hin x) (i.cast hout.symm) = boxToCubeMap M x i := by
    intro Γ hΓ hin hout
    subst hΓ
    have hcast : castVec hin x = x := rfl
    rw [hcast]
    change (affineANN ((1 / (2 * M)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ 1 / 2)).realize a x (i.cast hout.symm) = boxToCubeMap M x i
    rw [realize_affineANN, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [boxToCubeMap_apply]
  exact hgen (boxToCubeAffine d M) (boxToCubeAffine_def d M)
    (inDim_boxToCubeAffine d M) (outDim_boxToCubeAffine d M)

/-- Pre-compose `Φ` (`Φ.inDim = d`) with `boxToCubeAffine d M`, merging into layer `0` so depth,
layer dimensions, strict positivity, and parameter count are preserved identically. -/
noncomputable def rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) : ANN :=
  Φ.comp (boxToCubeAffine d M) (h.trans (outDim_boxToCubeAffine d M).symm)

lemma rescaleFromBox_def (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) :
    rescaleFromBox d M Φ h =
      Φ.comp (boxToCubeAffine d M) (h.trans (outDim_boxToCubeAffine d M).symm) := by rfl

@[simp, grind =] lemma inDim_rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) :
    (rescaleFromBox d M Φ h).inDim = d := by
  rw [rescaleFromBox_def, inDim_comp, inDim_boxToCubeAffine]

@[simp, grind =] lemma outDim_rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) :
    (rescaleFromBox d M Φ h).outDim = Φ.outDim := by
  rw [rescaleFromBox_def, outDim_comp]

@[simp, grind =] lemma length_rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) :
    (rescaleFromBox d M Φ h).length = Φ.length := by
  rw [rescaleFromBox_def, length_comp, length_boxToCubeAffine]
  have := Φ.one_le_length
  omega

@[simp, grind =] theorem dims_rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) :
    (rescaleFromBox d M Φ h).dims = Φ.dims := by
  rw [rescaleFromBox_def, dims_comp, dims_boxToCubeAffine]
  have hhead : Φ.dims.head Φ.dims_ne_nil = d := Φ.chain.head_dims.trans h
  simpa [hhead] using List.cons_head_tail Φ.dims_ne_nil

@[simp, grind =] lemma dimAt_rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d)
    (k : ℕ) : (rescaleFromBox d M Φ h).dimAt k = Φ.dimAt k :=
  dimAt_eq_of_dims_eq (dims_rescaleFromBox d M Φ h) k

@[simp, grind =] lemma paramCount_rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) :
    (rescaleFromBox d M Φ h).paramCount = Φ.paramCount :=
  paramCount_eq_of_dims_eq (dims_rescaleFromBox d M Φ h)

lemma hasPosDims_rescaleFromBox {d : ℕ} (hd : 0 < d) (M : ℝ) {Φ : ANN} (h : Φ.inDim = d)
    (hΦ : Φ.HasPosDims) : (rescaleFromBox d M Φ h).HasPosDims := by
  rw [rescaleFromBox_def]
  exact hasPosDims_comp _ hΦ ((hasPosDims_boxToCubeAffine d M).mpr hd)

theorem realizeAt_rescaleFromBox (d : ℕ) (M : ℝ) (Φ : ANN) (h : Φ.inDim = d) (a : ℝ → ℝ)
    {hout : ℕ} (hΦout : Φ.outDim = hout) (x : Fin d → ℝ) :
    (rescaleFromBox d M Φ h).realizeAt a (inDim_rescaleFromBox d M Φ h)
        ((outDim_rescaleFromBox d M Φ h).trans hΦout) x =
      Φ.realizeAt a h hΦout (boxToCubeMap M x) := by
  have hgen : ∀ (Ψ : ANN)
      (hΨ : Ψ = Φ.comp (boxToCubeAffine d M) (h.trans (outDim_boxToCubeAffine d M).symm))
      (hin : Ψ.inDim = d) (hout' : Ψ.outDim = hout),
      Ψ.realizeAt a hin hout' x = Φ.realizeAt a h hΦout (boxToCubeMap M x) := by
    intro Ψ hΨ hin hout'
    subst hΨ
    rw [realizeAt_comp _ _ _ a (inDim_boxToCubeAffine d M) (outDim_boxToCubeAffine d M) h
      hΦout x, realizeAt_boxToCubeAffine]
  exact hgen _ (rescaleFromBox_def d M Φ h) _ _

end ANN

/-! ### Euclidean and Coordinate Lipschitz Bridges -/

lemma norm_toLp_le_sqrt_mul_norm {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt d * ‖x‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : Fin d, ‖(WithLp.toLp 2 x) i‖ ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin d, ‖(WithLp.toLp 2 x) i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_le_pi_norm x i) 2
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖(WithLp.toLp 2 x) i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]

/-- The canonical embedding `WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)` is
`Real.sqrt d`-Lipschitz. -/
lemma lipschitzWith_toLp {d : ℕ} :
    LipschitzWith (Real.sqrt d).toNNReal
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg d), dist_eq_norm, dist_eq_norm]
  simpa [WithLp.toLp_sub] using norm_toLp_le_sqrt_mul_norm (x - y)

lemma closedEuclidBox_subset_closedEuclidBox_sqrt {d : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    closedEuclidBox d M ⊆ closedEuclidBox d (Real.sqrt d * M) := by
  intro x hx
  rw [mem_closedEuclidBox_iff] at hx ⊢
  intro i
  cases d with
  | zero => exact i.elim0
  | succ d' =>
    have hsqrt : (1 : ℝ) ≤ Real.sqrt ((d' + 1 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos d')
    have hMle : M ≤ Real.sqrt ((d' + 1 : ℕ) : ℝ) * M := by nlinarith
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

lemma closedEuclidBox_subset_closedBall {d : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    closedEuclidBox d M ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * M) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖x‖ ≤ Real.sqrt d * ‖x.ofLp‖ := norm_toLp_le_sqrt_mul_norm x.ofLp
    _ ≤ Real.sqrt d * M := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg d)
      rw [pi_norm_le_iff_of_nonneg hM]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      exact (mem_closedEuclidBox_iff.mp hx) i

lemma lipschitzOnWith_toLp_of_closedEuclidBox {d : ℕ} {M : ℝ} {E : Type*} [PseudoMetricSpace E]
    {Lg : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : LipschitzOnWith Lg f (closedEuclidBox d M)) :
    LipschitzOnWith ((Real.sqrt d).toNNReal * Lg) (fun x ↦ f (WithLp.toLp 2 x))
      (closedCoordBox d M) := by
  rw [mul_comm]
  exact hf.comp (lipschitzWith_toLp (d := d)).lipschitzOnWith fun _ hx ↦ by
    rw [mem_closedEuclidBox_iff]
    exact mem_closedCoordBox_iff.mp hx

lemma lipschitzOnWith_toLp_of_closedEuclidBox_sqrt {d : ℕ} {M : ℝ} (hM : 0 ≤ M) {E : Type*}
    [PseudoMetricSpace E] {Lg : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : LipschitzOnWith Lg f (closedEuclidBox d (Real.sqrt d * M))) :
    LipschitzOnWith ((Real.sqrt d).toNNReal * Lg) (fun x ↦ f (WithLp.toLp 2 x))
      (closedCoordBox d M) :=
  lipschitzOnWith_toLp_of_closedEuclidBox
    (hf.mono (closedEuclidBox_subset_closedEuclidBox_sqrt hM))

lemma lipschitzOnWith_toLp_of_closedBall {d : ℕ} {M : ℝ} (hM : 0 ≤ M) {E : Type*}
    [PseudoMetricSpace E] {Lg : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : LipschitzOnWith Lg f
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * M))) :
    LipschitzOnWith ((Real.sqrt d).toNNReal * Lg) (fun x ↦ f (WithLp.toLp 2 x))
      (closedCoordBox d M) :=
  lipschitzOnWith_toLp_of_closedEuclidBox (hf.mono (closedEuclidBox_subset_closedBall hM))

/-! ### Scaled Scalar Lipschitz Approximators on `[-M, M]^d` (`d ≥ 1`) -/

namespace ANN

/-- Depth-`2` box-rescaled univariate ReLU piecewise-linear interpolation network on `[-M, M]`
with hidden width `K` and parameter count `3 * K + 1`. -/
noncomputable def scaledInterp1DRelu (K : ℕ) (M : ℝ) (f : (Fin 1 → ℝ) → ℝ) : ANN :=
  rescaleFromBox 1 M (interp1DRelu K fun t ↦ f (fun _ ↦ 2 * M * (t - 1 / 2)))
    (inDim_interp1DRelu K _)

lemma scaledInterp1DRelu_def (K : ℕ) (M : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    scaledInterp1DRelu K M f =
      rescaleFromBox 1 M (interp1DRelu K fun t ↦ f (fun _ ↦ 2 * M * (t - 1 / 2)))
        (inDim_interp1DRelu K _) := by rfl

@[simp, grind =] lemma inDim_scaledInterp1DRelu (K : ℕ) (M : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    (scaledInterp1DRelu K M f).inDim = 1 := by
  rw [scaledInterp1DRelu_def, inDim_rescaleFromBox]

@[simp, grind =] lemma outDim_scaledInterp1DRelu (K : ℕ) (M : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    (scaledInterp1DRelu K M f).outDim = 1 := by
  rw [scaledInterp1DRelu_def, outDim_rescaleFromBox, outDim_interp1DRelu]

@[simp, grind =] lemma length_scaledInterp1DRelu (K : ℕ) (M : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    (scaledInterp1DRelu K M f).length = 2 := by
  rw [scaledInterp1DRelu_def, length_rescaleFromBox, length_interp1DRelu]

lemma paramCount_scaledInterp1DRelu (K : ℕ) (M : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    (scaledInterp1DRelu K M f).paramCount = 3 * K + 1 := by
  rw [scaledInterp1DRelu_def, paramCount_rescaleFromBox, paramCount_interp1DRelu]

lemma hasPosDims_scaledInterp1DRelu {K : ℕ} (hK : 1 ≤ K) (M : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    (scaledInterp1DRelu K M f).HasPosDims := by
  rw [scaledInterp1DRelu_def]
  exact hasPosDims_rescaleFromBox Nat.zero_lt_one M _ (hasPosDims_interp1DRelu hK _)

/-- Sharp `O(M * Lg / K)` uniform error bound for `ANN.scaledInterp1DRelu` on `[-M, M]`. -/
theorem abs_realizeAt_scaledInterp1DRelu_sub_le {K : ℕ} (hK : 1 ≤ K) {M : ℝ} (hM : 0 < M)
    {f : (Fin 1 → ℝ) → ℝ} {Lg : ℝ≥0} (hf : LipschitzOnWith Lg f (closedCoordBox 1 M))
    {x : Fin 1 → ℝ} (hx : x ∈ closedCoordBox 1 M) :
    |(scaledInterp1DRelu K M f).realizeAt relu (inDim_scaledInterp1DRelu K M f)
        (outDim_scaledInterp1DRelu K M f) x 0 - f x| ≤
      M * (Lg : ℝ) / (K : ℝ) := by
  let φ : ℝ → ℝ := fun t ↦ f (fun _ ↦ 2 * M * (t - 1 / 2))
  have hphi_lip : LipschitzOnWith ((2 * M).toNNReal * Lg) φ (Set.Icc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    have ht1u : (fun _ : Fin 1 ↦ t₁) ∈ unitCoordCube 1 := by
      rw [mem_unitCoordCube_iff]; intro _; exact ht₁
    have ht2u : (fun _ : Fin 1 ↦ t₂) ∈ unitCoordCube 1 := by
      rw [mem_unitCoordCube_iff]; intro _; exact ht₂
    have hx1 : cubeToBoxMap M (fun _ : Fin 1 ↦ t₁) ∈ closedCoordBox 1 M :=
      cubeToBoxMap_mem_closedCoordBox hM.le ht1u
    have hx2 : cubeToBoxMap M (fun _ : Fin 1 ↦ t₂) ∈ closedCoordBox 1 M :=
      cubeToBoxMap_mem_closedCoordBox hM.le ht2u
    have heq1 : φ t₁ = f (cubeToBoxMap M (fun _ : Fin 1 ↦ t₁)) := rfl
    have heq2 : φ t₂ = f (cubeToBoxMap M (fun _ : Fin 1 ↦ t₂)) := rfl
    have hdist : dist (cubeToBoxMap M (fun _ : Fin 1 ↦ t₁))
        (cubeToBoxMap M (fun _ : Fin 1 ↦ t₂)) ≤ (2 * M) * dist t₁ t₂ := by
      have hcb := (cubeToBoxMap_lipschitzWith (d := 1) hM.le).dist_le_mul
        (fun _ : Fin 1 ↦ t₁) (fun _ : Fin 1 ↦ t₂)
      rw [Real.coe_toNNReal _ (by positivity)] at hcb
      have hpi : dist (fun _ : Fin 1 ↦ t₁) (fun _ : Fin 1 ↦ t₂) = dist t₁ t₂ := by
        rw [dist_eq_norm,
          show (fun _ : Fin 1 ↦ t₁) - (fun _ : Fin 1 ↦ t₂) = fun _ : Fin 1 ↦ t₁ - t₂ from rfl,
          pi_norm_const, Real.norm_eq_abs, Real.dist_eq]
      rwa [hpi] at hcb
    rw [heq1, heq2, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    calc dist (f (cubeToBoxMap M (fun _ ↦ t₁))) (f (cubeToBoxMap M (fun _ ↦ t₂)))
        ≤ (Lg : ℝ) * dist (cubeToBoxMap M (fun _ ↦ t₁)) (cubeToBoxMap M (fun _ ↦ t₂)) :=
          hf.dist_le_mul _ hx1 _ hx2
      _ ≤ (Lg : ℝ) * ((2 * M) * dist t₁ t₂) := mul_le_mul_of_nonneg_left hdist Lg.coe_nonneg
      _ = 2 * M * (Lg : ℝ) * dist t₁ t₂ := by ring
  have hreal : (scaledInterp1DRelu K M f).realizeAt relu (inDim_scaledInterp1DRelu K M f)
      (outDim_scaledInterp1DRelu K M f) x 0 =
      Real.reluInterp1D 0 1 K φ (boxToCubeMap M x 0) := by
    have h1 := congrFun (realizeAt_rescaleFromBox 1 M (interp1DRelu K φ) (inDim_interp1DRelu K φ)
      relu (outDim_interp1DRelu K φ) x) 0
    have h2 : (interp1DRelu K φ).realizeAt relu (inDim_interp1DRelu K φ)
        (outDim_interp1DRelu K φ) (boxToCubeMap M x) 0 =
        Real.reluInterp1D 0 1 K φ (boxToCubeMap M x 0) := by
      have hbox : boxToCubeMap M x = ![boxToCubeMap M x 0] := by
        ext i; fin_cases i; rfl
      conv_lhs => rw [hbox]
      exact realizeAt_interp1DRelu_eq_reluInterp1D K φ (boxToCubeMap M x 0)
    exact h1.trans h2
  have ht : boxToCubeMap M x 0 ∈ Set.Icc (0 : ℝ) 1 :=
    (mem_unitCoordCube_iff.mp (boxToCubeMap_mem_unitCoordCube hM hx)) 0
  have hfx : f x = φ (boxToCubeMap M x 0) := by
    have hinv := cubeToBoxMap_boxToCubeMap hM.ne' x
    have hconst : (fun _ : Fin 1 ↦ 2 * M * (boxToCubeMap M x 0 - 1 / 2)) = x := by
      ext i; fin_cases i
      exact (congrFun hinv 0)
    exact congrArg f hconst.symm
  have herr := Real.abs_sub_reluInterp1D_le_of_lipschitzOnWith zero_lt_one hK hphi_lip ht
  rw [hreal, abs_sub_comm, hfx]
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), sub_zero, mul_one] at herr
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have heq : 2 * M * (Lg : ℝ) / (2 * (K : ℝ)) = M * (Lg : ℝ) / (K : ℝ) := by
    field_simp [hKpos.ne']
  linarith

/-- Box-rescaled multivariate Lipschitz approximation network on `[-M, M]^d` (`d ≥ 1`). -/
noncomputable def scaledLipschitzApproxRelu (d K m : ℕ) (M B : ℝ)
    (f : (Fin d → ℝ) → ℝ) : ANN :=
  rescaleFromBox d M
    (lipschitzApproxRelu d K m B (f 0) (fun u ↦ f (cubeToBoxMap M u) - f 0))
    (inDim_lipschitzApproxRelu d K m B _ _)

lemma scaledLipschitzApproxRelu_def (d K m : ℕ) (M B : ℝ) (f : (Fin d → ℝ) → ℝ) :
    scaledLipschitzApproxRelu d K m M B f =
      rescaleFromBox d M
        (lipschitzApproxRelu d K m B (f 0) (fun u ↦ f (cubeToBoxMap M u) - f 0))
        (inDim_lipschitzApproxRelu d K m B _ _) := by rfl

@[simp, grind =] lemma inDim_scaledLipschitzApproxRelu (d K m : ℕ) (M B : ℝ)
    (f : (Fin d → ℝ) → ℝ) : (scaledLipschitzApproxRelu d K m M B f).inDim = d := by
  rw [scaledLipschitzApproxRelu_def, inDim_rescaleFromBox]

@[simp, grind =] lemma outDim_scaledLipschitzApproxRelu (d K m : ℕ) (M B : ℝ)
    (f : (Fin d → ℝ) → ℝ) : (scaledLipschitzApproxRelu d K m M B f).outDim = 1 := by
  rw [scaledLipschitzApproxRelu_def, outDim_rescaleFromBox, outDim_lipschitzApproxRelu]

lemma length_scaledLipschitzApproxRelu (d K m : ℕ) (M B : ℝ) (f : (Fin d → ℝ) → ℝ) :
    (scaledLipschitzApproxRelu d K m M B f).length = lipschitzMidLength d m + m + 1 := by
  rw [scaledLipschitzApproxRelu_def, length_rescaleFromBox, length_lipschitzApproxRelu]

lemma hasPosDims_scaledLipschitzApproxRelu {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (m : ℕ)
    (M B : ℝ) (f : (Fin d → ℝ) → ℝ) : (scaledLipschitzApproxRelu d K m M B f).HasPosDims := by
  rw [scaledLipschitzApproxRelu_def]
  exact hasPosDims_rescaleFromBox hd M _ (hasPosDims_lipschitzApproxRelu hd hK m B _ _)

theorem paramCount_scaledLipschitzApproxRelu_le {d K : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (m : ℕ)
    (M B : ℝ) (f : (Fin d → ℝ) → ℝ) :
    (scaledLipschitzApproxRelu d K m M B f).paramCount ≤
      (16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
        (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10)) * (K ^ d + m + 1) := by
  rw [scaledLipschitzApproxRelu_def, paramCount_rescaleFromBox]
  exact paramCount_lipschitzApproxRelu_le hd hK m B _ _

/-- Everywhere-uniform error bound for `ANN.scaledLipschitzApproxRelu` on `closedCoordBox d M`. -/
theorem abs_realizeAt_scaledLipschitzApproxRelu_sub_le {d K m : ℕ} (hK : 1 ≤ K)
    {M B : ℝ} (hM : 0 < M) (hB1 : 1 ≤ B) {f : (Fin d → ℝ) → ℝ} {Lg : ℝ≥0}
    (hf_lip : LipschitzOnWith Lg f (closedCoordBox d M)) (hMB : M * (Lg : ℝ) ≤ B)
    {x : Fin d → ℝ} (hx : x ∈ closedCoordBox d M) :
    |(scaledLipschitzApproxRelu d K m M B f).realizeAt relu
        (inDim_scaledLipschitzApproxRelu d K m M B f)
        (outDim_scaledLipschitzApproxRelu d K m M B f) x 0 - f x| ≤
      2 * M * (Lg : ℝ) / (K : ℝ) +
        (2 : ℝ) ^ d * (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := by
  let g : (Fin d → ℝ) → ℝ := fun u ↦ f (cubeToBoxMap M u) - f 0
  have hg_lip : LipschitzOnWith (Lg * (2 * M).toNNReal) g (unitCoordCube d) := by
    have hcomp : LipschitzOnWith (Lg * (2 * M).toNNReal) (fun u ↦ f (cubeToBoxMap M u))
        (unitCoordCube d) :=
      hf_lip.comp (cubeToBoxMap_lipschitzOnWith hM.le) fun _ hu ↦
        cubeToBoxMap_mem_closedCoordBox hM.le hu
    rw [lipschitzOnWith_iff_dist_le_mul] at hcomp ⊢
    intro u hu v hv
    simpa [g, Real.dist_eq] using hcomp u hu v hv
  have h0box : (0 : Fin d → ℝ) ∈ closedCoordBox d M := by
    rw [mem_closedCoordBox_iff]; intro _; simp only [Pi.zero_apply]; exact ⟨by linarith, hM.le⟩
  have hg_bd : ∀ u ∈ unitCoordCube d, |g u| ≤ B := fun u hu ↦ by
    have hcu := cubeToBoxMap_mem_closedCoordBox hM.le hu
    have hle := hf_lip.dist_le_mul (cubeToBoxMap M u) hcu 0 h0box
    rw [Real.dist_eq] at hle
    have hdn := norm_sub_zero_le_of_mem_closedCoordBox hM.le hcu
    calc |g u| = |f (cubeToBoxMap M u) - f 0| := rfl
      _ ≤ (Lg : ℝ) * dist (cubeToBoxMap M u) 0 := hle
      _ ≤ (Lg : ℝ) * M := mul_le_mul_of_nonneg_left hdn Lg.coe_nonneg
      _ ≤ B := by linarith
  have hreal : (scaledLipschitzApproxRelu d K m M B f).realizeAt relu
      (inDim_scaledLipschitzApproxRelu d K m M B f)
      (outDim_scaledLipschitzApproxRelu d K m M B f) x 0 =
      (lipschitzApproxRelu d K m B (f 0) g).realizeAt relu
        (inDim_lipschitzApproxRelu d K m B (f 0) g)
        (outDim_lipschitzApproxRelu d K m B (f 0) g) (boxToCubeMap M x) 0 :=
    congrFun (realizeAt_rescaleFromBox d M (lipschitzApproxRelu d K m B (f 0) g)
      (inDim_lipschitzApproxRelu d K m B (f 0) g) relu
      (outDim_lipschitzApproxRelu d K m B (f 0) g) x) 0
  have hfg : f 0 + g (boxToCubeMap M x) = f x := by
    dsimp only [g]
    rw [cubeToBoxMap_boxToCubeMap hM.ne' x]
    ring
  have herr := abs_realizeAt_lipschitzApproxRelu_sub_le (m := m) hK hB1 (f 0) hg_lip hg_bd
    (boxToCubeMap_mem_unitCoordCube hM hx)
  rw [hreal, ← hfg]
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)] at herr
  calc _ ≤ (Lg : ℝ) * (2 * M) / (K : ℝ) +
          (2 : ℝ) ^ d * (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := herr
    _ = 2 * M * (Lg : ℝ) / (K : ℝ) +
          (2 : ℝ) ^ d * (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := by ring

/-! ### Quantitative Multi-Output Lipschitz Approximation Rate Theorems -/

/-- Dimension-only depth prefactor `C_L(d) = (2d + 10)(3d + 5)` for quantitative deep ReLU
Lipschitz approximation rates. -/
noncomputable def lipRateDepthConst (d : ℕ) : ℝ :=
  (2 * (d : ℝ) + 10) * (3 * (d : ℝ) + 5)

lemma lipRateDepthConst_pos (d : ℕ) : 0 < lipRateDepthConst d := by
  rw [lipRateDepthConst]; positivity

/-- Dimension-only parameter-count prefactor `C_r(d)` for quantitative deep ReLU Lipschitz
approximation rates. -/
noncomputable def lipRateParamConst (d : ℕ) : ℝ :=
  ((16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
    (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10)) * (4 ^ d + 3 * d + 5) : ℕ)

lemma lipRateParamConst_pos (d : ℕ) : 0 < lipRateParamConst d := by
  rw [lipRateParamConst]
  exact_mod_cast Nat.mul_pos
    (Nat.add_pos_right _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (by omega)))
    (Nat.add_pos_right _ (by decide))

private lemma nat_add_one_le_two_pow : ∀ d : ℕ, d + 1 ≤ 2 ^ d
  | 0 => by norm_num
  | d + 1 => by
    have ih := nat_add_one_le_two_pow d
    calc d + 2 ≤ 2 * (d + 1) := by omega
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by ring

private lemma one_lt_log_four : 1 < Real.log 4 := by
  have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private lemma log_four_le_three : Real.log 4 ≤ 3 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private lemma inv_four_pow_lt_of_log_le {m : ℕ} {Y : ℝ} (hY : 0 < Y)
    (hm : Real.log Y ≤ (m : ℝ)) : (4⁻¹ : ℝ) ^ (m + 1) < 1 / Y := by
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hpow : (4⁻¹ : ℝ) ^ (m + 1) = Real.exp (-((m + 1 : ℕ) : ℝ) * Real.log 4) := by
    rw [inv_eq_one_div, one_div, ← Real.rpow_natCast, Real.inv_rpow h4pos.le,
      ← Real.rpow_neg h4pos.le, Real.rpow_def_of_pos h4pos]
    congr 1; ring
  have hlog_lt : Real.log Y < ((m + 1 : ℕ) : ℝ) * Real.log 4 := by
    have hm1 : Real.log Y < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmul := mul_lt_mul_of_pos_left one_lt_log_four
      (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
    linarith
  rw [hpow]
  calc Real.exp (-((m + 1 : ℕ) : ℝ) * Real.log 4)
      < Real.exp (-Real.log Y) := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 / Y := by rw [Real.exp_neg, Real.exp_log hY, one_div]

private lemma paramCount_parallelize_extension_le {d outDim L : ℕ} (houtDim : 1 ≤ outDim)
    (hL1 : 1 ≤ L) (Φ : Fin outDim → ANN) (hL : ∀ j, (Φ j).length = L)
    (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1)
    (W : ℕ → ℕ) (hW : ∀ j k, k ≤ L → (Φ j).dimAt k ≤ W k) :
    ((parallelizeConstInOut L d 1 Φ hL hin hout).comp (extensionANN d outDim)
        (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])).paramCount ≤
      outDim ^ 2 * ∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) := by
  set Ψ := (parallelizeConstInOut L d 1 Φ hL hin hout).comp (extensionANN d outDim)
    (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])
  have hΨlen : Ψ.length = L := by
    rw [length_comp, length_parallelizeConstInOut hL1, length_extensionANN]; omega
  have hΨdim : ∀ k ≤ L, Ψ.dimAt k ≤ outDim * W k := fun k hk ↦ by
    cases k with
    | zero =>
      rw [dimAt_zero, inDim_comp, inDim_extensionANN]
      have h0 : d ≤ W 0 := by
        have := hW ⟨0, houtDim⟩ 0 (Nat.zero_le L)
        rwa [dimAt_zero, hin ⟨0, houtDim⟩] at this
      calc d ≤ outDim * d := Nat.le_mul_of_pos_left d houtDim
        _ ≤ outDim * W 0 := Nat.mul_le_mul_left outDim h0
    | succ k' =>
      rw [dimAt_comp, length_extensionANN, ite_eq_right (by omega),
        show k' + 1 + 1 - 1 = k' + 1 by omega,
        dimAt_parallelizeConstInOut hL1 d 1 Φ hL hin hout hk]
      calc ∑ j : Fin outDim, (Φ j).dimAt (k' + 1)
          ≤ ∑ _j : Fin outDim, W (k' + 1) := Finset.sum_le_sum fun j _ ↦ hW j (k' + 1) hk
        _ = outDim * W (k' + 1) := by simp
  rw [paramCount_eq_sum_dimAt, hΨlen, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h1 := hΨdim (k + 1) (by omega)
  have h2 : Ψ.dimAt k + 1 ≤ outDim * (W k + 1) := by
    have := hΨdim k (by omega)
    calc Ψ.dimAt k + 1 ≤ outDim * W k + outDim := Nat.add_le_add this houtDim
      _ = outDim * (W k + 1) := by ring
  calc Ψ.dimAt (k + 1) * (Ψ.dimAt k + 1)
      ≤ (outDim * W (k + 1)) * (outDim * (W k + 1)) := Nat.mul_le_mul h1 h2
    _ = outDim ^ 2 * (W (k + 1) * (W k + 1)) := by ring

private lemma realizeAt_vectorANN_comp_scalarMul_rescale {d : ℕ} (c S M : ℝ) (Ψ : ANN)
    (hΨin : Ψ.inDim = d) (hΨout : Ψ.outDim = 1)
    (hcomp : (vectorANN ![c]).inDim = (scalarMul S (rescaleFromBox d M Ψ hΨin)).outDim)
    (hin : ((vectorANN ![c]).comp (scalarMul S (rescaleFromBox d M Ψ hΨin)) hcomp).inDim = d)
    (hout : ((vectorANN ![c]).comp (scalarMul S (rescaleFromBox d M Ψ hΨin)) hcomp).outDim = 1)
    (x : Fin d → ℝ) :
    ((vectorANN ![c]).comp (scalarMul S (rescaleFromBox d M Ψ hΨin)) hcomp).realizeAt
        relu hin hout x 0 =
      S * Ψ.realizeAt relu hΨin hΨout (boxToCubeMap M x) 0 + c := by
  have hgen : ∀ (Γ : ANN)
      (hΓ : Γ = (vectorANN ![c]).comp (scalarMul S (rescaleFromBox d M Ψ hΨin)) hcomp)
      (hin' : Γ.inDim = d) (hout' : Γ.outDim = 1),
      Γ.realizeAt relu hin' hout' x 0 =
        S * Ψ.realizeAt relu hΨin hΨout (boxToCubeMap M x) 0 + c := by
    intro Γ hΓ hin' hout'
    subst hΓ
    rw [realizeAt_comp _ _ _ relu (by rw [inDim_scalarMul, inDim_rescaleFromBox])
      (by rw [outDim_scalarMul, outDim_rescaleFromBox, hΨout])
      (inDim_vectorANN ![c]) (outDim_vectorANN ![c]) x]
    rw [realizeAt_apply]
    have h1 := congrFun (realize_vectorANN ![c] relu
      (castVec (inDim_vectorANN ![c]) ((scalarMul S (rescaleFromBox d M Ψ hΨin)).realizeAt relu
        (by rw [inDim_scalarMul, inDim_rescaleFromBox])
        (by rw [outDim_scalarMul, outDim_rescaleFromBox, hΨout]) x))) (0 : Fin 1)
    have h2 : (scalarMul S (rescaleFromBox d M Ψ hΨin)).realizeAt relu
        (by rw [inDim_scalarMul, inDim_rescaleFromBox])
        (by rw [outDim_scalarMul, outDim_rescaleFromBox, hΨout]) x 0 =
        S * Ψ.realizeAt relu hΨin hΨout (boxToCubeMap M x) 0 := by
      have hs := congrFun (realizeAt_scalarMul S (rescaleFromBox d M Ψ hΨin) relu
        (inDim_rescaleFromBox d M Ψ hΨin)
        (by rw [outDim_rescaleFromBox, hΨout]) x) 0
      rw [Pi.smul_apply, smul_eq_mul,
        congrFun (realizeAt_rescaleFromBox d M Ψ hΨin relu hΨout x) 0] at hs
      exact hs
    have h0cast : ((0 : Fin 1).cast (outDim_vectorANN ![c]).symm) = (0 : Fin 1) := rfl
    have hrv : (vectorANN ![c]).realize relu (castVec (inDim_vectorANN ![c])
        ((scalarMul S (rescaleFromBox d M Ψ hΨin)).realizeAt relu
          (by rw [inDim_scalarMul, inDim_rescaleFromBox])
          (by rw [outDim_scalarMul, outDim_rescaleFromBox, hΨout]) x))
        ((0 : Fin 1).cast (outDim_vectorANN ![c]).symm) =
        ((scalarMul S (rescaleFromBox d M Ψ hΨin)).realizeAt relu
          (by rw [inDim_scalarMul, inDim_rescaleFromBox])
          (by rw [outDim_scalarMul, outDim_rescaleFromBox, hΨout]) x) 0 + c := by
      rw [h0cast]
      exact h1
    rw [hrv, h2]
  exact hgen _ rfl hin hout

private lemma exists_equal_length_lipschitz_approx {d outDim : ℕ} (hd : 1 ≤ d)
    {M Lg delta : ℝ} (hM : 0 < M) (hLg : 0 ≤ Lg) (hdelta : 0 < delta)
    {F : (Fin d → ℝ) → (Fin outDim → ℝ)}
    (hF : ∀ j : Fin outDim, LipschitzOnWith Lg.toNNReal (fun x ↦ F x j) (closedCoordBox d M)) :
    ∃ (L : ℕ) (Φ : Fin outDim → ANN) (W : ℕ → ℕ),
      1 ≤ L ∧
      (∀ j, (Φ j).length = L) ∧
      (∀ j, (Φ j).inDim = d) ∧
      (∀ j, (Φ j).outDim = 1) ∧
      (∀ j, (Φ j).HasPosDims) ∧
      (∀ j k, k ≤ L → (Φ j).dimAt k ≤ W k) ∧
      (∀ x ∈ closedCoordBox d M, ∀ (hin : ∀ j, (Φ j).inDim = d)
        (hout : ∀ j, (Φ j).outDim = 1),
        ∑ j : Fin outDim, ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2 <
          delta ^ 2) ∧
      ((L : ℝ) ≤ lipRateDepthConst d *
        (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) ∧
      ((∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) : ℕ) : ℝ) ≤
        lipRateParamConst d * (M * (Lg + 1) * Real.sqrt outDim / delta + 1) ^ d *
          (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1) := by
  set S : ℝ := M * Lg
  set T : ℝ := M * (Lg + 1) * Real.sqrt outDim / delta
  have hS0 : 0 ≤ S := mul_nonneg hM.le hLg
  have hT0 : 0 ≤ T := by positivity
  have hT1 : (1 : ℝ) ≤ T + 1 := by linarith
  have hlog0 : 0 ≤ Real.log (T + 1) := Real.log_nonneg hT1
  have hlog1 : (1 : ℝ) ≤ Real.log (T + 1) + 1 := by linarith
  have hpow1 : (1 : ℝ) ≤ (T + 1) ^ d := one_le_pow₀ hT1
  have h0box : (0 : Fin d → ℝ) ∈ closedCoordBox d M := by
    rw [mem_closedCoordBox_iff]; intro _; simp only [Pi.zero_apply]; exact ⟨by linarith, hM.le⟩
  by_cases hsmall : S * Real.sqrt outDim < delta
  · let Φ : Fin outDim → ANN := fun j ↦ affineANN (0 : Matrix (Fin 1) (Fin d) ℝ) ![F 0 j]
    let W : ℕ → ℕ := fun k ↦ if k = 0 then d else 1
    refine ⟨1, Φ, W, le_rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [hasPosDims_affineANN]; exact ⟨hd, Nat.one_pos⟩
    · intro j k hk
      cases k with
      | zero => simp [W, Φ]
      | succ k' =>
        have hk1 : k' = 0 := by omega
        subst hk1
        simp only [W, Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have hlen1 : (Φ j).length = 1 := length_affineANN _ _
        rw [← hlen1, dimAt_length, outDim_affineANN, hlen1]
    · intro x hx hin hout
      have herr_j : ∀ j : Fin outDim,
          ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2 ≤ S ^ 2 := fun j ↦ by
        have hval : (Φ j).realizeAt relu (hin j) (hout j) x 0 = F 0 j := by
          rw [realizeAt_apply]
          have h1 := congrFun (realize_affineANN (0 : Matrix (Fin 1) (Fin d) ℝ) ![F 0 j] relu
            (castVec (hin j) x)) ((0 : Fin 1).cast (hout j).symm)
          rw [Matrix.zero_mulVec, zero_add] at h1
          exact h1
        have hlip := (hF j).dist_le_mul 0 h0box x hx
        rw [Real.dist_eq, Real.coe_toNNReal Lg hLg] at hlip
        have hdn : dist (0 : Fin d → ℝ) x ≤ M := by
          rw [dist_comm]; exact norm_sub_zero_le_of_mem_closedCoordBox hM.le hx
        have habs : |(Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j| ≤ S := by
          rw [hval]
          exact hlip.trans ((mul_le_mul_of_nonneg_left hdn hLg).trans_eq (mul_comm Lg M))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs] at hsq
      calc ∑ j : Fin outDim, ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2
          ≤ ∑ _j : Fin outDim, S ^ 2 := Finset.sum_le_sum fun j _ ↦ herr_j j
        _ = (outDim : ℝ) * S ^ 2 := by simp
        _ = (S * Real.sqrt outDim) ^ 2 := by
          calc (outDim : ℝ) * S ^ 2
              = S ^ 2 * Real.sqrt outDim ^ 2 := by
                rw [Real.sq_sqrt (Nat.cast_nonneg outDim)]; ring
            _ = (S * Real.sqrt outDim) ^ 2 := (mul_pow S (Real.sqrt outDim) 2).symm
        _ < delta ^ 2 := by nlinarith [mul_nonneg hS0 (Real.sqrt_nonneg outDim)]
    · have hCL1 : (1 : ℝ) ≤ lipRateDepthConst d := by
        rw [lipRateDepthConst]; nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
      calc ((1 : ℕ) : ℝ) = 1 := by norm_num
        _ ≤ lipRateDepthConst d * 1 := by linarith
        _ ≤ lipRateDepthConst d * (Real.log (T + 1) + 1) :=
          mul_le_mul_of_nonneg_left hlog1 (lipRateDepthConst_pos d).le
    · have hsumW : ∑ k ∈ Finset.range 1, W (k + 1) * (W k + 1) = d + 1 := by
        simp [W]
      have hCr : ((d + 1 : ℕ) : ℝ) ≤ lipRateParamConst d := by
        rw [lipRateParamConst]
        norm_cast
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        have h1 : d + 1 ≤ (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) := by
          calc d + 1 ≤ 2 * d + 10 := by omega
            _ ≤ 1 * (2 * d + 10) := by ring_nf; rfl
            _ ≤ (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) :=
              Nat.mul_le_mul_right _ (Nat.one_le_pow 2 _ (Nat.succ_pos _))
        calc d + 1 ≤ (16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
              (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10)) := by omega
          _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ (by decide))
      rw [hsumW]
      calc ((d + 1 : ℕ) : ℝ) ≤ lipRateParamConst d * 1 * 1 := by linarith
        _ ≤ lipRateParamConst d * (T + 1) ^ d * (Real.log (T + 1) + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (lipRateParamConst_pos d).le)
            hlog1 zero_le_one
            (mul_nonneg (lipRateParamConst_pos d).le (pow_nonneg (by positivity) d))
  · push Not at hsmall
    have hSpos : 0 < S := by
      by_contra h0
      have hS0' : S = 0 := le_antisymm (le_of_not_gt h0) hS0
      rw [hS0', zero_mul] at hsmall
      linarith
    have hout_pos : 0 < outDim := by
      by_contra h0
      have hout0 : outDim = 0 := by omega
      rw [hout0] at hsmall
      simp at hsmall
      linarith
    have hsqrt_out : 0 < Real.sqrt outDim := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hout_pos)
    set R : ℝ := S * Real.sqrt outDim / delta
    have hR1 : 1 ≤ R := (one_le_div hdelta).mpr hsmall
    have hRT : R ≤ T := by
      dsimp only [R, T, S]
      refine div_le_div_of_nonneg_right ?_ hdelta.le
      exact mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_out.le
    rcases Nat.eq_or_lt_of_le hd with rfl | hd2
    · set K : ℕ := Nat.ceil (2 * R) + 1
      have hK1 : 1 ≤ K := by omega
      have hK_gt : 2 * R < (K : ℝ) := by
        have hc := Nat.le_ceil (2 * R)
        push_cast [K]; linarith
      have hK_le : (K : ℝ) ≤ 2 * (T + 1) := by
        have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * R)
        push_cast [K]; linarith
      let Φ : Fin outDim → ANN := fun j ↦ scaledInterp1DRelu K M (fun x ↦ F x j)
      let W : ℕ → ℕ := fun k ↦ if k = 1 then K else 1
      refine ⟨2, Φ, W, by omega, fun j ↦ length_scaledInterp1DRelu K M _,
        fun _ ↦ inDim_scaledInterp1DRelu K M _, fun _ ↦ outDim_scaledInterp1DRelu K M _,
        fun _ ↦ hasPosDims_scaledInterp1DRelu hK1 M _, ?_, ?_, ?_, ?_⟩
      · intro j k hk
        cases k with
        | zero => simp [W, Φ]
        | succ k' =>
          cases k' with
          | zero =>
            simp only [zero_add, W, ↓reduceIte, Φ, scaledInterp1DRelu_def,
              dimAt_rescaleFromBox, dimAt_interp1DRelu_one, le_rfl]
          | succ k'' =>
            have hk2 : k'' = 0 := by omega
            subst hk2
            simp only [W, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceAdd]
            rw [← length_scaledInterp1DRelu K M (fun x ↦ F x j), dimAt_length,
              outDim_scaledInterp1DRelu]
      · intro x hx hin hout
        have herr_j : ∀ j : Fin outDim,
            ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2 <
              delta ^ 2 / (outDim : ℝ) := fun j ↦ by
          have h1 := abs_realizeAt_scaledInterp1DRelu_sub_le hK1 hM (hF j) hx
          have h2 : M * (Lg : ℝ) / (K : ℝ) < delta / Real.sqrt outDim := by
            have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
            calc M * (Lg : ℝ) / (K : ℝ) = S / (K : ℝ) := rfl
              _ < S / (2 * R) := div_lt_div_of_pos_left hSpos (by positivity) hK_gt
              _ = delta / (2 * Real.sqrt outDim) := by
                dsimp only [R]; field_simp [hdelta.ne', hSpos.ne', hsqrt_out.ne']
              _ < delta / Real.sqrt outDim := by
                have hd2 : delta / (2 * Real.sqrt outDim) = (delta / Real.sqrt outDim) / 2 := by
                  ring
                linarith [div_pos hdelta hsqrt_out]
          have habs : |(Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j| <
              delta / Real.sqrt outDim := by
            have hproof : (Φ j).realizeAt relu (hin j) (hout j) x 0 =
                (scaledInterp1DRelu K M (fun y ↦ F y j)).realizeAt relu
                  (inDim_scaledInterp1DRelu K M _) (outDim_scaledInterp1DRelu K M _) x 0 := rfl
            rw [hproof]
            have h1' : |(scaledInterp1DRelu K M (fun y ↦ F y j)).realizeAt relu
                (inDim_scaledInterp1DRelu K M _) (outDim_scaledInterp1DRelu K M _) x 0 -
                F x j| ≤ M * (Lg : ℝ) / (K : ℝ) := by
              simpa [Real.coe_toNNReal Lg hLg] using h1
            linarith
          have hsq := pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
          rw [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg outDim)] at hsq
          exact hsq
        have hsum_lt := Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hout_pos⟩⟩) (fun j _ ↦ herr_j j)
        calc ∑ j : Fin outDim, ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2
            < ∑ _j : Fin outDim, delta ^ 2 / (outDim : ℝ) := hsum_lt
          _ = delta ^ 2 := by
            have hout_ne : (outDim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hout_pos.ne'
            simp [mul_div_cancel₀ _ hout_ne]
      · have hCL2 : (2 : ℝ) ≤ lipRateDepthConst 1 := by rw [lipRateDepthConst]; norm_num
        calc (2 : ℝ) ≤ lipRateDepthConst 1 * 1 := by linarith
          _ ≤ lipRateDepthConst 1 * (Real.log (T + 1) + 1) :=
            mul_le_mul_of_nonneg_left hlog1 (lipRateDepthConst_pos 1).le
      · have hsumW : ∑ k ∈ Finset.range 2, W (k + 1) * (W k + 1) = 3 * K + 1 := by
          simp [Finset.sum_range_succ, W]; ring
        have hCr7 : (7 : ℝ) ≤ lipRateParamConst 1 := by
          rw [lipRateParamConst]; norm_num
        rw [hsumW]
        calc ((3 * K + 1 : ℕ) : ℝ) = 3 * (K : ℝ) + 1 := by push_cast; ring
          _ ≤ 3 * (2 * (T + 1)) + (T + 1) := by linarith
          _ = 7 * (T + 1) := by ring
          _ ≤ lipRateParamConst 1 * (T + 1) ^ 1 * (Real.log (T + 1) + 1) := by
            rw [pow_one]
            calc 7 * (T + 1) ≤ lipRateParamConst 1 * (T + 1) * 1 := by
                  nlinarith [hT1]
              _ ≤ lipRateParamConst 1 * (T + 1) * (Real.log (T + 1) + 1) :=
                  mul_le_mul_of_nonneg_left hlog1 (by positivity)
    · set A : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) + 2)
      have hApos : 0 < A := by positivity
      set K : ℕ := Nat.ceil (4 * R) + 1
      set m : ℕ := Nat.ceil (Real.log (2 * A * R + 1))
      have hK1 : 1 ≤ K := by omega
      have hK_gt : 4 * R < (K : ℝ) := by
        have hc := Nat.le_ceil (4 * R)
        push_cast [K]; linarith
      have hK_le : (K : ℝ) ≤ 4 * (T + 1) := by
        have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * R)
        push_cast [K]; linarith
      have hY1 : 1 < 2 * A * R + 1 := by nlinarith
      have hlogY0 : 0 ≤ Real.log (2 * A * R + 1) := Real.log_nonneg hY1.le
      have hm_ge : Real.log (2 * A * R + 1) ≤ (m : ℝ) := Nat.le_ceil _
      have hm_lt : (m : ℝ) < Real.log (2 * A * R + 1) + 1 := Nat.ceil_lt_add_one hlogY0
      have hA_pow : 2 * A ≤ 4 ^ (d + 1) := by
        have hnat : 2 * (2 ^ d * (2 * d + 2)) ≤ 4 ^ (d + 1) := by
          have h2pow := nat_add_one_le_two_pow d
          calc 2 * (2 ^ d * (2 * d + 2)) = 4 * 2 ^ d * (d + 1) := by ring
            _ ≤ 4 * 2 ^ d * 2 ^ d := Nat.mul_le_mul_left _ h2pow
            _ = 4 * (2 ^ d) ^ 2 := by ring
            _ = 4 * 4 ^ d := by
              congr 1; rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
            _ = 4 ^ (d + 1) := by ring
        have hnat_r : ((2 * (2 ^ d * (2 * d + 2)) : ℕ) : ℝ) ≤ ((4 ^ (d + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hnat_r
        simpa [A] using hnat_r
      have hY_le : 2 * A * R + 1 ≤ (4 : ℝ) ^ (d + 1) * (T + 1) := by
        have h1 : 1 ≤ 2 * A := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.le_self_pow (by omega) 2
          dsimp only [A]; nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
        calc 2 * A * R + 1 ≤ 2 * A * T + 2 * A := by nlinarith
          _ = 2 * A * (T + 1) := by ring
          _ ≤ (4 : ℝ) ^ (d + 1) * (T + 1) := mul_le_mul_of_nonneg_right hA_pow (by positivity)
      have hm1_le : (m : ℝ) + 1 ≤ (3 * (d : ℝ) + 5) * (Real.log (T + 1) + 1) := by
        have hlog_le : Real.log (2 * A * R + 1) ≤ Real.log ((4 : ℝ) ^ (d + 1) * (T + 1)) :=
          Real.log_le_log (by linarith) hY_le
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
        have h4d : ((d + 1 : ℕ) : ℝ) * Real.log 4 ≤ 3 * ((d : ℝ) + 1) := by
          have h := mul_le_mul_of_nonneg_left log_four_le_three
            (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
          push_cast
          linarith
        have hbound : Real.log (2 * A * R + 1) + 2 ≤ 3 * (d : ℝ) + 5 + Real.log (T + 1) := by
          linarith
        nlinarith [hbound, hlog0]
      set L := lipschitzMidLength d m + m + 1
      let g : Fin outDim → (Fin d → ℝ) → ℝ :=
        fun j u ↦ S⁻¹ * (F (cubeToBoxMap M u) j - F 0 j)
      let Φ : Fin outDim → ANN := fun j ↦
        (vectorANN ![F 0 j]).comp
          (scalarMul S (rescaleFromBox d M (lipschitzApproxRelu d K m 1 0 (g j))
            (inDim_lipschitzApproxRelu d K m 1 0 (g j))))
          (by rw [inDim_vectorANN, outDim_scalarMul, outDim_rescaleFromBox,
            outDim_lipschitzApproxRelu])
      let W : ℕ → ℕ := fun k ↦
        let W₀ := Nat.sqrt ((K + 1) ^ d) + 1
        if k = 0 then d else if k < 8 then 2 ^ d * (6 * d * (K + 1) + 4 * W₀ + 4 * d + 14)
        else if k < L then 2 ^ d * (2 * d + 12) else if k = L then 1 else 0
      have hL_len : ∀ j, (Φ j).length = L := fun j ↦ by
        simp only [Φ]
        refine (length_eq_of_dims_eq (dims_vectorANN_comp _ _ _)).trans ?_
        rw [length_scalarMul, length_rescaleFromBox, length_lipschitzApproxRelu]
      have hL1 : 1 ≤ L := by have := eight_le_lipschitzMidLength d m; dsimp only [L]; omega
      have hd2' : 2 ≤ d := hd2
      have hPhi_dim : ∀ j k, k ≤ L → (Φ j).dimAt k ≤ W k := fun j k hk ↦ by
        simp only [Φ, dimAt_vectorANN_comp, dimAt_scalarMul, dimAt_rescaleFromBox]
        cases k with
        | zero =>
          rw [dimAt_zero, inDim_lipschitzApproxRelu]
          simp [W]
        | succ k' =>
          by_cases hk8 : k' + 1 < 8
          · simp only [W, Nat.succ_ne_zero, ↓reduceIte, hk8]
            exact dimAt_lipschitzApproxRelu_lt_eight d K m 1 0 (g j) (Nat.succ_pos k') hk8
          · by_cases hkL : k' + 1 < L
            · simp only [W, Nat.succ_ne_zero, ↓reduceIte, hk8, hkL]
              exact dimAt_lipschitzApproxRelu_ge_eight d K m 1 0 (g j) (by omega)
                (by rw [length_lipschitzApproxRelu]; exact hkL)
            · have hk_eq : k' + 1 = L := by omega
              have hW_eq : W (k' + 1) = 1 := by
                simp only [W, Nat.succ_ne_zero, ↓reduceIte, hk8, hkL]
                exact ite_eq_left_iff.mpr fun h ↦ absurd hk_eq h
              have hlen : (lipschitzApproxRelu d K m 1 0 (g j)).length = L :=
                length_lipschitzApproxRelu d K m 1 0 (g j)
              rw [hW_eq, hk_eq, ← hlen, dimAt_length, outDim_lipschitzApproxRelu]
      refine ⟨L, Φ, W, hL1, hL_len, fun _ ↦ rfl, fun _ ↦ rfl, ?_, hPhi_dim, ?_, ?_, ?_⟩
      · intro j
        refine hasPosDims_comp _ ((hasPosDims_vectorANN ![F 0 j]).mpr Nat.one_pos) ?_
        rw [hasPosDims_scalarMul]
        exact hasPosDims_rescaleFromBox hd M _ (hasPosDims_lipschitzApproxRelu hd hK1 m 1 0 (g j))
      · intro x hx hin hout
        have herr_j : ∀ j : Fin outDim,
            ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2 <
              delta ^ 2 / (outDim : ℝ) := fun j ↦ by
          have hg_lip : LipschitzOnWith (2 : ℝ≥0) (g j) (unitCoordCube d) := by
            rw [lipschitzOnWith_iff_dist_le_mul]
            intro u hu v hv
            have hcu := cubeToBoxMap_mem_closedCoordBox hM.le hu
            have hcv := cubeToBoxMap_mem_closedCoordBox hM.le hv
            have hFuv := (hF j).dist_le_mul _ hcu _ hcv
            have hcb := (cubeToBoxMap_lipschitzOnWith (d := d) hM.le).dist_le_mul u hu v hv
            rw [Real.coe_toNNReal _ hLg] at hFuv
            rw [Real.coe_toNNReal _ (by positivity)] at hcb
            rw [Real.dist_eq] at hFuv ⊢
            have hdiff : g j u - g j v =
                S⁻¹ * (F (cubeToBoxMap M u) j - F (cubeToBoxMap M v) j) := by
              dsimp only [g]; ring
            rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
            have hLg_ne : Lg ≠ 0 := by
              intro h0; dsimp only [S] at hSpos
              rw [h0, mul_zero] at hSpos; exact lt_irrefl 0 hSpos
            have hinv : S⁻¹ * Lg * (2 * M) = 2 := by
              dsimp only [S]; field_simp [hM.ne', hLg_ne]
            calc S⁻¹ * |F (cubeToBoxMap M u) j - F (cubeToBoxMap M v) j|
                ≤ S⁻¹ * (Lg * dist (cubeToBoxMap M u) (cubeToBoxMap M v)) :=
                  mul_le_mul_of_nonneg_left hFuv (inv_nonneg.mpr hSpos.le)
              _ ≤ S⁻¹ * (Lg * (2 * M * dist u v)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcb hLg)
                    (inv_nonneg.mpr hSpos.le)
              _ = (S⁻¹ * Lg * (2 * M)) * dist u v := by ring
              _ = ((2 : ℝ≥0) : ℝ) * dist u v := by rw [hinv]; norm_num
          have hg_bd : ∀ u ∈ unitCoordCube d, |g j u| ≤ 1 := fun u hu ↦ by
            have hcu := cubeToBoxMap_mem_closedCoordBox hM.le hu
            have hle := (hF j).dist_le_mul _ hcu 0 h0box
            rw [Real.dist_eq, Real.coe_toNNReal Lg hLg] at hle
            have hdn := norm_sub_zero_le_of_mem_closedCoordBox hM.le hcu
            dsimp only [g]
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
            calc S⁻¹ * |F (cubeToBoxMap M u) j - F 0 j|
                ≤ S⁻¹ * (Lg * dist (cubeToBoxMap M u) 0) :=
                  mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hSpos.le)
              _ ≤ S⁻¹ * (Lg * M) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdn hLg)
                    (inv_nonneg.mpr hSpos.le)
              _ = 1 := by dsimp only [S]; rw [mul_comm Lg M, inv_mul_cancel₀ hSpos.ne']
          have happ := abs_realizeAt_lipschitzApproxRelu_sub_le (m := m) hK1 (le_refl (1 : ℝ)) 0
            hg_lip hg_bd (boxToCubeMap_mem_unitCoordCube hM hx)
          have hreal := realizeAt_vectorANN_comp_scalarMul_rescale (F 0 j) S M
            (lipschitzApproxRelu d K m 1 0 (g j)) (inDim_lipschitzApproxRelu d K m 1 0 (g j))
            (outDim_lipschitzApproxRelu d K m 1 0 (g j))
            (by rw [inDim_vectorANN, outDim_scalarMul, outDim_rescaleFromBox,
              outDim_lipschitzApproxRelu])
            (hin j) (hout j) x
          have hfx_eq : S * g j (boxToCubeMap M x) + F 0 j = F x j := by
            dsimp only [g]
            rw [cubeToBoxMap_boxToCubeMap hM.ne' x]
            have hmul : S * (S⁻¹ * (F x j - F 0 j)) = F x j - F 0 j := by
              rw [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul]
            linarith
          have hdiff_eq : (Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j =
              S * ((lipschitzApproxRelu d K m 1 0 (g j)).realizeAt relu
                (inDim_lipschitzApproxRelu d K m 1 0 (g j))
                (outDim_lipschitzApproxRelu d K m 1 0 (g j)) (boxToCubeMap M x) 0 -
                (0 + g j (boxToCubeMap M x))) := by
            change ((vectorANN ![F 0 j]).comp _ _).realizeAt relu (hin j) (hout j) x 0 -
              F x j = _
            rw [hreal, ← hfx_eq]
            ring
          have hK_term : (2 : ℝ) / (K : ℝ) < 1 / (2 * R) := by
            calc (2 : ℝ) / (K : ℝ) < 2 / (4 * R) :=
                  div_lt_div_of_pos_left two_pos (by positivity) hK_gt
              _ = 1 / (2 * R) := by ring
          have hm_term : A * (4⁻¹ : ℝ) ^ (m + 1) < 1 / (2 * R) := by
            have hpow_lt := inv_four_pow_lt_of_log_le
              (by linarith : 0 < 2 * A * R + 1) hm_ge
            have h1 : A * (4⁻¹ : ℝ) ^ (m + 1) < A * (1 / (2 * A * R + 1)) :=
              mul_lt_mul_of_pos_left hpow_lt hApos
            have h2 : A * (1 / (2 * A * R + 1)) ≤ 1 / (2 * R) := by
              have hr : A * (1 / (2 * A * R)) = 1 / (2 * R) := by
                field_simp [hApos.ne', (by linarith : 0 < R).ne']
              calc A * (1 / (2 * A * R + 1))
                  ≤ A * (1 / (2 * A * R)) := by
                    refine mul_le_mul_of_nonneg_left ?_ hApos.le
                    exact one_div_le_one_div_of_le (by positivity) (by linarith)
                _ = 1 / (2 * R) := hr
            linarith
          have habs_lt : |(Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j| <
              delta / Real.sqrt outDim := by
            rw [hdiff_eq, abs_mul, abs_of_pos hSpos]
            have hA_eq : (2 : ℝ) ^ d * (2 * (1 : ℝ) ^ 2 + 2 * (d : ℝ) * 1) = A := by
              dsimp only [A]; ring
            have happ' : |(lipschitzApproxRelu d K m 1 0 (g j)).realizeAt relu
                (inDim_lipschitzApproxRelu d K m 1 0 (g j))
                (outDim_lipschitzApproxRelu d K m 1 0 (g j)) (boxToCubeMap M x) 0 -
                (0 + g j (boxToCubeMap M x))| ≤ 2 / (K : ℝ) + A * (4⁻¹ : ℝ) ^ (m + 1) := by
              calc _ ≤ ((2 : ℝ≥0) : ℝ) / (K : ℝ) +
                      (2 : ℝ) ^ d * (2 * (1 : ℝ) ^ 2 + 2 * (d : ℝ) * 1) *
                        (4⁻¹ : ℝ) ^ (m + 1) := happ
                _ = 2 / (K : ℝ) + A * (4⁻¹ : ℝ) ^ (m + 1) := by rw [hA_eq]; norm_num
            have hhalf_sum : 1 / (2 * R) + 1 / (2 * R) = 1 / R := by ring
            have hsum_lt : 2 / (K : ℝ) + A * (4⁻¹ : ℝ) ^ (m + 1) < 1 / R := by linarith
            calc S * |(lipschitzApproxRelu d K m 1 0 (g j)).realizeAt relu
                  (inDim_lipschitzApproxRelu d K m 1 0 (g j))
                  (outDim_lipschitzApproxRelu d K m 1 0 (g j)) (boxToCubeMap M x) 0 -
                  (0 + g j (boxToCubeMap M x))|
                ≤ S * (2 / (K : ℝ) + A * (4⁻¹ : ℝ) ^ (m + 1)) :=
                  mul_le_mul_of_nonneg_left happ' hSpos.le
              _ < S * (1 / R) := mul_lt_mul_of_pos_left hsum_lt hSpos
              _ = delta / Real.sqrt outDim := by
                  dsimp only [R]; field_simp [hdelta.ne', hSpos.ne', hsqrt_out.ne']
          have hsq := pow_lt_pow_left₀ habs_lt (abs_nonneg _) two_ne_zero
          rw [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg outDim)] at hsq
          exact hsq
        have hsum_lt := Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hout_pos⟩⟩) (fun j _ ↦ herr_j j)
        calc ∑ j : Fin outDim, ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2
            < ∑ _j : Fin outDim, delta ^ 2 / (outDim : ℝ) := hsum_lt
          _ = delta ^ 2 := by
            have hout_ne : (outDim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hout_pos.ne'
            simp [mul_div_cancel₀ _ hout_ne]
      · have hL_nat : L ≤ (2 * d + 10) * (m + 1) := by
          have := lipschitzMidLength_le d m; dsimp only [L]; nlinarith
        calc (L : ℝ) ≤ ((2 * d + 10 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hL_nat
          _ = (2 * (d : ℝ) + 10) * ((m : ℝ) + 1) := by push_cast; ring
          _ ≤ (2 * (d : ℝ) + 10) * ((3 * (d : ℝ) + 5) * (Real.log (T + 1) + 1)) :=
              mul_le_mul_of_nonneg_left hm1_le (by positivity)
          _ = lipRateDepthConst d * (Real.log (T + 1) + 1) := by rw [lipRateDepthConst]; ring
      · have hL8 : 8 ≤ L := by have := eight_le_lipschitzMidLength d m; dsimp only [L]; omega
        have hsum_nat := sum_dimAt_le_of_lipschitzApprox_bound hd2' hK1 m W
          (by simp [W])
          (fun k hk1 hk8 ↦ by
            dsimp only [W]
            simp only [show k ≠ 0 by omega, hk8, ↓reduceIte, le_rfl])
          (fun k hk8 hkL ↦ by
            dsimp only [W, L]
            simp only [show k ≠ 0 by omega, show ¬ k < 8 by omega, hkL, ↓reduceIte, le_rfl])
          (by
            have hL8' : 8 ≤ lipschitzMidLength d m + m + 1 := hL8
            dsimp only [W, L]
            simp only [show lipschitzMidLength d m + m + 1 ≠ 0 by omega,
              show ¬ lipschitzMidLength d m + m + 1 < 8 by omega,
              lt_irrefl, ↓reduceIte, le_rfl])
        have hsum_real : ((∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) : ℕ) : ℝ) ≤
            ((16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
              (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) : ℕ) : ℝ) *
              ((K : ℝ) ^ d + (m : ℝ) + 1) := by
          have hcast : ((∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) : ℕ) : ℝ) ≤
              (((16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
                (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10)) * (K ^ d + m + 1) : ℕ) : ℝ) := by
            exact_mod_cast hsum_nat
          push_cast at hcast ⊢
          linarith
        have hKd : (K : ℝ) ^ d ≤ (4 : ℝ) ^ d * (T + 1) ^ d * (Real.log (T + 1) + 1) := by
          calc (K : ℝ) ^ d ≤ (4 * (T + 1)) ^ d := pow_le_pow_left₀ (by positivity) hK_le d
            _ = (4 : ℝ) ^ d * (T + 1) ^ d := mul_pow 4 (T + 1) d
            _ ≤ (4 : ℝ) ^ d * (T + 1) ^ d * (Real.log (T + 1) + 1) := by
                nth_rw 1 [← mul_one ((4 : ℝ) ^ d * (T + 1) ^ d)]
                exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
        have hm1' : (m : ℝ) + 1 ≤
            (3 * (d : ℝ) + 5) * (T + 1) ^ d * (Real.log (T + 1) + 1) := by
          calc (m : ℝ) + 1 ≤ (3 * (d : ℝ) + 5) * (Real.log (T + 1) + 1) := hm1_le
            _ = (3 * (d : ℝ) + 5) * 1 * (Real.log (T + 1) + 1) := by ring
            _ ≤ (3 * (d : ℝ) + 5) * (T + 1) ^ d * (Real.log (T + 1) + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
        have hKdm : (K : ℝ) ^ d + (m : ℝ) + 1 ≤
            ((4 ^ d + 3 * d + 5 : ℕ) : ℝ) * (T + 1) ^ d * (Real.log (T + 1) + 1) := by
          push_cast
          linarith
        have hCr_eq : lipRateParamConst d =
            ((16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
              (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) : ℕ) : ℝ) *
              ((4 ^ d + 3 * d + 5 : ℕ) : ℝ) := by
          rw [lipRateParamConst]
          push_cast
          rfl
        calc ((∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) : ℕ) : ℝ)
            ≤ ((16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
                (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) : ℕ) : ℝ) *
                ((K : ℝ) ^ d + (m : ℝ) + 1) := hsum_real
          _ ≤ ((16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
                (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) : ℕ) : ℝ) *
                (((4 ^ d + 3 * d + 5 : ℕ) : ℝ) * (T + 1) ^ d * (Real.log (T + 1) + 1)) :=
              mul_le_mul_of_nonneg_left hKdm (by positivity)
          _ = lipRateParamConst d * (T + 1) ^ d * (Real.log (T + 1) + 1) := by
              rw [hCr_eq]; ring

/-- Multi-output quantitative ReLU approximation theorem on `closedCoordBox d M = [-M, M]^d` for
all `1 ≤ d`, giving `outDim` scalar ReLU networks with logarithmic depth and polynomial
parameter count. -/
theorem exists_ann_lipschitz_approx_coordBox {d outDim : ℕ} (hd : 1 ≤ d)
    {M Lg delta : ℝ} (hM : 0 < M) (hLg : 0 ≤ Lg) (hdelta : 0 < delta)
    {F : (Fin d → ℝ) → (Fin outDim → ℝ)}
    (hF : ∀ j : Fin outDim, LipschitzOnWith Lg.toNNReal (fun x ↦ F x j) (closedCoordBox d M)) :
    ∃ Φ : Fin outDim → ANN,
      (∀ j, (Φ j).inDim = d) ∧
      (∀ j, (Φ j).outDim = 1) ∧
      (∀ j, (Φ j).HasPosDims) ∧
      (∀ x ∈ closedCoordBox d M, ∀ (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1),
        ∑ j : Fin outDim, ((Φ j).realizeAt relu (hin j) (hout j) x 0 - F x j) ^ 2 <
          delta ^ 2) ∧
      (∀ j, ((Φ j).length : ℝ) ≤ lipRateDepthConst d *
        (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) ∧
      (∀ j, ((Φ j).paramCount : ℝ) ≤ lipRateParamConst d *
        (M * (Lg + 1) * Real.sqrt outDim / delta + 1) ^ d *
          (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) := by
  rcases exists_equal_length_lipschitz_approx hd hM hLg hdelta hF with
    ⟨L, Φ, W, _, hL, hin, hout, hpos, hW, herr, hdepth, hparam⟩
  refine ⟨Φ, hin, hout, hpos, herr, fun j ↦ by rw [hL j]; exact hdepth, fun j ↦ ?_⟩
  have hp_nat : (Φ j).paramCount ≤ ∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) := by
    rw [paramCount_eq_sum_dimAt, hL j]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact Nat.mul_le_mul (hW j (k + 1) (by omega)) (Nat.succ_le_succ (hW j k (by omega)))
  exact le_trans (by exact_mod_cast hp_nat) hparam

/-- Packed single-network multi-output quantitative ReLU approximation theorem on
`closedCoordBox d M = [-M, M]^d` for `1 ≤ d` and `1 ≤ outDim`. -/
theorem exists_packed_ann_lipschitz_approx_coordBox {d outDim : ℕ} (hd : 1 ≤ d)
    (houtDim : 1 ≤ outDim) {M Lg delta : ℝ} (hM : 0 < M) (hLg : 0 ≤ Lg) (hdelta : 0 < delta)
    {F : (Fin d → ℝ) → (Fin outDim → ℝ)}
    (hF : ∀ j : Fin outDim, LipschitzOnWith Lg.toNNReal (fun x ↦ F x j) (closedCoordBox d M)) :
    ∃ Ψ : ANN,
      Ψ.inDim = d ∧
      Ψ.outDim = outDim ∧
      Ψ.HasPosDims ∧
      (∀ x ∈ closedCoordBox d M, ∀ (hin : Ψ.inDim = d) (hout : Ψ.outDim = outDim),
        ∑ j : Fin outDim, (Ψ.realizeAt relu hin hout x j - F x j) ^ 2 < delta ^ 2) ∧
      ((Ψ.length : ℝ) ≤ lipRateDepthConst d *
        (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) ∧
      ((Ψ.paramCount : ℝ) ≤ (outDim : ℝ) ^ 2 * lipRateParamConst d *
        (M * (Lg + 1) * Real.sqrt outDim / delta + 1) ^ d *
          (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) := by
  rcases exists_equal_length_lipschitz_approx hd hM hLg hdelta hF with
    ⟨L, Φ, W, hL1, hL, hin, hout, hpos, hW, herr, hdepth, hparam⟩
  set P := parallelizeConstInOut L d 1 Φ hL hin hout
  set Ψ := P.comp (extensionANN d outDim)
    (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])
  have hΨin : Ψ.inDim = d := by rw [inDim_comp, inDim_extensionANN]
  have hΨout : Ψ.outDim = outDim := by
    rw [outDim_comp, outDim_parallelizeConstInOut, mul_one]
  have hPpos : P.HasPosDims := by
    rw [hasPosDims_iff, length_parallelizeConstInOut hL1]
    intro k hk
    rw [dimAt_parallelizeConstInOut hL1 d 1 Φ hL hin hout hk]
    have hj0 := (hasPosDims_iff (Φ ⟨0, houtDim⟩)).mp (hpos ⟨0, houtDim⟩) k
      (by rw [hL]; exact hk)
    exact lt_of_lt_of_le hj0
      (Finset.single_le_sum (f := fun j ↦ (Φ j).dimAt k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, houtDim⟩ : Fin outDim)))
  have hEpos : (extensionANN d outDim).HasPosDims := by
    rw [extensionANN_def, hasPosDims_matrixANN]
    exact ⟨hd, Nat.mul_pos houtDim hd⟩
  have hΨpos : Ψ.HasPosDims := hasPosDims_comp _ hPpos hEpos
  have hΨlen : Ψ.length = L := by
    rw [length_comp, length_parallelizeConstInOut hL1, length_extensionANN]; omega
  refine ⟨Ψ, hΨin, hΨout, hΨpos, ?_, by rw [hΨlen]; exact hdepth, ?_⟩
  · intro x hx hinΨ houtΨ
    have hreal : ∀ j : Fin outDim,
        Ψ.realizeAt relu hinΨ houtΨ x j = (Φ j).realizeAt relu (hin j) (hout j) x 0 :=
      fun j ↦ by
        have hgen : ∀ (Γ : ANN)
            (hΓ : Γ = P.comp (extensionANN d outDim)
              (by rw [inDim_parallelizeConstInOut, outDim_extensionANN]))
            (hinΓ : Γ.inDim = d) (houtΓ : Γ.outDim = outDim),
            Γ.realizeAt relu hinΓ houtΓ x j =
              (Φ j).realizeAt relu (hin j) (hout j) x 0 := by
          intro Γ hΓ hinΓ houtΓ
          subst hΓ
          rw [realizeAt_apply]
          have hcast_in : castVec hinΓ x = x := rfl
          have hcast_mid : ∀ h : P.inDim = (extensionANN d outDim).outDim,
              castVec h (concatVec (fun _ : Fin outDim ↦ x)) =
                concatVec (fun _ : Fin outDim ↦ x) := fun _ ↦ rfl
          rw [hcast_in, realize_comp_extensionANN, hcast_mid,
            realize_parallelizeConstInOut L d 1 Φ hL hin hout relu (fun _ : Fin outDim ↦ x)]
          have hidx : j.cast houtΓ.symm = finProdFinEquiv (j, (0 : Fin 1)) := by
            apply Fin.ext
            change j.val = (finProdFinEquiv (j, (0 : Fin 1))).val
            simp [finProdFinEquiv_apply_val]
          rw [hidx, concatVec_apply]
        exact hgen _ rfl hinΨ houtΨ
    simp only [hreal]
    exact herr x hx hin hout
  · have hp_le := paramCount_parallelize_extension_le houtDim hL1 Φ hL hin hout W hW
    have hp_real : (Ψ.paramCount : ℝ) ≤
        (outDim : ℝ) ^ 2 * ((∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hp_le
    calc (Ψ.paramCount : ℝ)
        ≤ (outDim : ℝ) ^ 2 * ((∑ k ∈ Finset.range L, W (k + 1) * (W k + 1) : ℕ) : ℝ) := hp_real
      _ ≤ (outDim : ℝ) ^ 2 * (lipRateParamConst d *
            (M * (Lg + 1) * Real.sqrt outDim / delta + 1) ^ d *
              (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) :=
          mul_le_mul_of_nonneg_left hparam (by positivity)
      _ = (outDim : ℝ) ^ 2 * lipRateParamConst d *
            (M * (Lg + 1) * Real.sqrt outDim / delta + 1) ^ d *
              (Real.log (M * (Lg + 1) * Real.sqrt outDim / delta + 1) + 1) := by ring

/-- Multi-output quantitative ReLU approximation theorem for Euclidean-Lipschitz maps on
`closedEuclidBox d M ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
theorem exists_ann_lipschitz_approx_euclidBox {d outDim : ℕ} (hd : 1 ≤ d)
    {M Lg delta : ℝ} (hM : 0 < M) (hLg : 0 ≤ Lg) (hdelta : 0 < delta)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin outDim)}
    (hF : LipschitzOnWith Lg.toNNReal F (closedEuclidBox d M)) :
    ∃ Φ : Fin outDim → ANN,
      (∀ j, (Φ j).inDim = d) ∧
      (∀ j, (Φ j).outDim = 1) ∧
      (∀ j, (Φ j).HasPosDims) ∧
      (∀ x ∈ closedEuclidBox d M, ∀ (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1),
        ‖WithLp.toLp 2 (fun j ↦ (Φ j).realizeAt relu (hin j) (hout j) x.ofLp 0) - F x‖ <
          delta) ∧
      (∀ j, ((Φ j).length : ℝ) ≤ lipRateDepthConst d *
        (Real.log (M * (Real.sqrt d * Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) ∧
      (∀ j, ((Φ j).paramCount : ℝ) ≤ lipRateParamConst d *
        (M * (Real.sqrt d * Lg + 1) * Real.sqrt outDim / delta + 1) ^ d *
          (Real.log (M * (Real.sqrt d * Lg + 1) * Real.sqrt outDim / delta + 1) + 1)) := by
  have hcomp_lip := lipschitzOnWith_toLp_of_closedEuclidBox hF
  have hcoord_lip : ∀ j : Fin outDim,
      LipschitzOnWith (Real.sqrt d * Lg).toNNReal
        (fun x : Fin d → ℝ ↦ F (WithLp.toLp 2 x) j) (closedCoordBox d M) := fun j ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h1 := hcomp_lip.dist_le_mul x hx y hy
    have hproj : dist (F (WithLp.toLp 2 x) j) (F (WithLp.toLp 2 y) j) ≤
        dist (F (WithLp.toLp 2 x)) (F (WithLp.toLp 2 y)) := by
      rw [Real.dist_eq, dist_eq_norm]
      simpa using PiLp.norm_apply_le (F (WithLp.toLp 2 x) - F (WithLp.toLp 2 y)) j
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg d),
      Real.coe_toNNReal _ hLg] at h1
    rw [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg d) hLg)]
    exact le_trans hproj h1
  rcases exists_ann_lipschitz_approx_coordBox hd hM (mul_nonneg (Real.sqrt_nonneg d) hLg)
      hdelta hcoord_lip with ⟨Φ, hin, hout, hpos, herr, hdepth, hparam⟩
  refine ⟨Φ, hin, hout, hpos, ?_, hdepth, hparam⟩
  intro x hx hin' hout'
  have hx' : x.ofLp ∈ closedCoordBox d M := by
    rw [mem_closedCoordBox_iff]
    exact mem_closedEuclidBox_iff.mp hx
  have hsq : ‖WithLp.toLp 2 (fun j ↦ (Φ j).realizeAt relu (hin' j) (hout' j) x.ofLp 0) -
      F x‖ ^ 2 < delta ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa [Real.norm_eq_abs, sq_abs] using herr x.ofLp hx' hin' hout'
  exact (sq_lt_sq₀ (norm_nonneg _) hdelta.le).mp hsq

/-! ### Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for `ANN.scaledInterp1DRelu` on `[-2, 2]`: exact parameter count
`13`, depth `2`, strictly positive widths, and uniform error `≤ 1 / 2`. -/
theorem exists_scaledInterp1DRelu_witness :
    ∃ Φ : ANN,
      Φ.inDim = 1 ∧
      Φ.outDim = 1 ∧
      Φ.length = 2 ∧
      Φ.paramCount = 13 ∧
      Φ.HasPosDims ∧
      ∀ x ∈ closedCoordBox 1 2, ∀ (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
        |Φ.realizeAt relu hin hout x 0 - x 0| ≤ 1 / 2 := by
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  have hf : LipschitzOnWith (1 : ℝ).toNNReal f (closedCoordBox 1 2) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [Real.coe_toNNReal _ zero_le_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [f] using norm_le_pi_norm (x - y) 0
  refine ⟨scaledInterp1DRelu 4 2 f, inDim_scaledInterp1DRelu 4 2 f,
    outDim_scaledInterp1DRelu 4 2 f, length_scaledInterp1DRelu 4 2 f,
    paramCount_scaledInterp1DRelu 4 2 f, hasPosDims_scaledInterp1DRelu (by decide) 2 f, ?_⟩
  intro x hx hin hout
  have herr := abs_realizeAt_scaledInterp1DRelu_sub_le (K := 4) (by decide)
    (by norm_num : (0 : ℝ) < 2) hf hx
  rw [Real.coe_toNNReal _ zero_le_one] at herr
  norm_num at herr
  exact herr

/-- Concrete non-vacuity witness for `ANN.exists_ann_lipschitz_approx_coordBox` in dimension
`d = 2` on `[-1, 1]^2` for `F(x) = (x_0, -x_1)` with `δ = 1 / 2`. -/
theorem exists_ann_lipschitz_approx_coordBox_witness :
    ∃ Φ : Fin 2 → ANN,
      (∀ j, (Φ j).inDim = 2) ∧
      (∀ j, (Φ j).outDim = 1) ∧
      (∀ j, (Φ j).HasPosDims) ∧
      (∀ x ∈ closedCoordBox 2 1, ∀ (hin : ∀ j, (Φ j).inDim = 2) (hout : ∀ j, (Φ j).outDim = 1),
        ∑ j : Fin 2, ((Φ j).realizeAt relu (hin j) (hout j) x 0 -
          (![x 0, -x 1] : Fin 2 → ℝ) j) ^ 2 < (1 / 2 : ℝ) ^ 2) ∧
      (∀ j, ((Φ j).length : ℝ) ≤ lipRateDepthConst 2 *
        (Real.log (1 * (1 + 1) * Real.sqrt 2 / (1 / 2) + 1) + 1)) ∧
      (∀ j, ((Φ j).paramCount : ℝ) ≤ lipRateParamConst 2 *
        (1 * (1 + 1) * Real.sqrt 2 / (1 / 2) + 1) ^ 2 *
          (Real.log (1 * (1 + 1) * Real.sqrt 2 / (1 / 2) + 1) + 1)) := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, -x 1]
  have hF : ∀ j : Fin 2,
      LipschitzOnWith (1 : ℝ).toNNReal (fun x ↦ F x j) (closedCoordBox 2 1) := fun j ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [Real.coe_toNNReal _ zero_le_one, one_mul, Real.dist_eq, dist_eq_norm]
    fin_cases j
    · simpa [F] using norm_le_pi_norm (x - y) 0
    · change |F x 1 - F y 1| ≤ ‖x - y‖
      have hsub : F x 1 - F y 1 = -(x 1 - y 1) := by simp [F]; ring
      rw [hsub, abs_neg]
      simpa using norm_le_pi_norm (x - y) 1
  exact exists_ann_lipschitz_approx_coordBox (by decide) one_pos zero_le_one (by norm_num) hF

end ANN

end NeuralNetwork
