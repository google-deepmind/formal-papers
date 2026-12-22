module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FinCases

/-!
# Random Fourier Features and Neural Network Fourier-Embedding Calculus

This module develops reusable infrastructure for deterministic and random Fourier feature
embeddings (`m ↦ (cos(B m), sin(B m))`), shift-invariant cosine kernels, Gaussian Bochner
unbiasedness for radial basis function (RBF) kernels, smooth composition of Fourier embeddings
with feedforward artificial neural networks (`NeuralNetwork.ANN`), Glorot initialization
scales, and entrywise matrix magnitude criteria.

## Main declarations

- **Fourier feature mapping**:
  `NeuralNetwork.fourierFeatureMap`, `NeuralNetwork.fourierFeatureEuclid`,
  `NeuralNetwork.fourierFeatureMap_castAdd`, `NeuralNetwork.fourierFeatureMap_natAdd`,
  `NeuralNetwork.fourierFeatureMap_zero`, `NeuralNetwork.ofLp_fourierFeatureEuclid`.
- **Spherical norm and shift-invariant cosine kernel**:
  `NeuralNetwork.sum_sq_fourierFeatureMap`, `NeuralNetwork.norm_fourierFeatureEuclid`,
  `NeuralNetwork.dotProduct_fourierFeatureMap`, `NeuralNetwork.inner_fourierFeatureEuclid`,
  `NeuralNetwork.fourierFeatureKernel`, `NeuralNetwork.fourierFeatureKernel_eq_zero_of_zero`,
  `NeuralNetwork.fourierFeatureKernel_self`, `NeuralNetwork.abs_fourierFeatureKernel_le_one`,
  `NeuralNetwork.fourierFeatureKernel_comm`, `NeuralNetwork.fourierFeatureKernel_add_right`.
- **Gaussian random Fourier feature unbiasedness (Bochner / RBF kernel)**:
  `NeuralNetwork.integral_cos_dotProduct_gaussian`,
  `NeuralNetwork.integral_fourierFeatureKernel_gaussian`,
  `NeuralNetwork.integral_fourierFeatureKernel_gaussian_euclid`.
- **Smoothness (`ContDiff`) and composition with `NeuralNetwork.ANN`**:
  `NeuralNetwork.contDiff_fourierFeatureMap`, `NeuralNetwork.contDiff_fourierFeatureEuclid`,
  `NeuralNetwork.fourierANNRealize`, `NeuralNetwork.fourierANNRealizeScalar`,
  `NeuralNetwork.fourierANNRealizeEuclidScalar`, `NeuralNetwork.contDiff_fourierANNRealize`,
  `NeuralNetwork.contDiff_fourierANNRealizeScalar`,
  `NeuralNetwork.contDiff_fourierANNRealizeEuclidScalar`,
  `NeuralNetwork.contDiff_fourierANNRealizeScalar_tanh`,
  `NeuralNetwork.contDiff_fourierANNRealizeEuclidScalar_tanh`.
- **Glorot initialization constants and matrix magnitude criteria**:
  `NeuralNetwork.glorotVariance`, `NeuralNetwork.glorotUniformBound`,
  `NeuralNetwork.glorotVariance_pos`, `NeuralNetwork.glorotUniformBound_pos`,
  `NeuralNetwork.glorotUniformBound_sq`, `NeuralNetwork.matrixMaxAbs`,
  `NeuralNetwork.matrixMeanAbs`, `NeuralNetwork.matrixMaxAbs_nonneg`,
  `NeuralNetwork.matrixMeanAbs_nonneg`, `NeuralNetwork.matrixMeanAbs_le_matrixMaxAbs`,
  `NeuralNetwork.matrixMaxAbs_eq_zero_iff`, `NeuralNetwork.matrixMeanAbs_eq_zero_iff`.
- **Non-vacuity and sharpness witnesses**:
  `NeuralNetwork.exists_fourierANN_witness`.

## References

* Omid Khosravi, Mehdi Tatari, *Characteristic-Based Physics-Informed Neural Networks for
  Advection Equations with a Focus on Discontinuous Solutions*, arXiv:2601.20978 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace NeuralNetwork

/-! ### 1. Fourier Feature Mapping -/

section FourierFeatureMap

/-- Deterministic/random Fourier feature map `γ_B : ℝ^d → ℝ^{2 D}` associated with a frequency
matrix `B ∈ ℝ^{D × d}`, sending `m` to `(cos((B m)_0), ..., cos((B m)_{D-1}),
sin((B m)_0), ..., sin((B m)_{D-1}))` indexed on `Fin (2 * D)`. -/
noncomputable def fourierFeatureMap {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m : Fin d → ℝ) : Fin (2 * D) → ℝ :=
  fun i ↦
    if h : i.val < D then
      Real.cos ((B.mulVec m) ⟨i.val, h⟩)
    else
      Real.sin ((B.mulVec m) ⟨i.val - D, by omega⟩)

/-- Definitional expansion of `NeuralNetwork.fourierFeatureMap`. -/
lemma fourierFeatureMap_def {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m : Fin d → ℝ) :
    fourierFeatureMap B m = fun i ↦
      if h : i.val < D then
        Real.cos ((B.mulVec m) ⟨i.val, h⟩)
      else
        Real.sin ((B.mulVec m) ⟨i.val - D, by omega⟩) :=
  rfl

/-- Pointwise evaluation of `fourierFeatureMap` on `Fin (2 * D)`. -/
lemma fourierFeatureMap_apply {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m : Fin d → ℝ)
    (i : Fin (2 * D)) :
    fourierFeatureMap B m i =
      if h : i.val < D then
        Real.cos ((B.mulVec m) ⟨i.val, h⟩)
      else
        Real.sin ((B.mulVec m) ⟨i.val - D, by omega⟩) :=
  rfl

/-- Cosine-block evaluation of `fourierFeatureMap` on the first `D` coordinates via
`Fin.castAdd`. -/
@[simp, grind =]
lemma fourierFeatureMap_castAdd {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m : Fin d → ℝ)
    (i : Fin D) :
    fourierFeatureMap B m ((Fin.castAdd D i).cast (Nat.two_mul D).symm) =
      Real.cos ((B.mulVec m) i) := by
  simp [fourierFeatureMap_def, i.isLt]

/-- Sine-block evaluation of `fourierFeatureMap` on the second `D` coordinates via `Fin.addNat`. -/
@[simp, grind =]
lemma fourierFeatureMap_natAdd {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m : Fin d → ℝ)
    (i : Fin D) :
    fourierFeatureMap B m ((i.addNat D).cast (Nat.two_mul D).symm) =
      Real.sin ((B.mulVec m) i) := by
  simp [fourierFeatureMap_def]

/-- Cosine-block evaluation of `fourierFeatureMap` for any index `i : Fin (2 * D)` with
`i.1 < D`. -/
lemma fourierFeatureMap_of_lt {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m : Fin d → ℝ)
    {i : Fin (2 * D)} (hi : i.val < D) :
    fourierFeatureMap B m i = Real.cos ((B.mulVec m) ⟨i.val, hi⟩) := by
  simp [fourierFeatureMap_def, hi]

/-- Sine-block evaluation of `fourierFeatureMap` for any index `i : Fin (2 * D)` with `D ≤ i.1`. -/
lemma fourierFeatureMap_of_ge {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m : Fin d → ℝ)
    {i : Fin (2 * D)} (hi : D ≤ i.val) :
    fourierFeatureMap B m i = Real.sin ((B.mulVec m) ⟨i.val - D, by omega⟩) := by
  have hnot : ¬ i.val < D := not_lt.mpr hi
  simp [fourierFeatureMap_def, hnot]

/-- At `m = 0`, `fourierFeatureMap B 0` equals `1` on the first `D` coordinates and `0` on the
remaining `D` coordinates. -/
@[simp, grind =]
lemma fourierFeatureMap_zero {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (i : Fin (2 * D)) :
    fourierFeatureMap B 0 i = if i.val < D then 1 else 0 := by
  by_cases hi : i.val < D <;> simp [fourierFeatureMap_def, hi]

/-- Euclidean Fourier feature map `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 * D))`
transporting `fourierFeatureMap B` to Euclidean `L²` spaces. -/
noncomputable def fourierFeatureEuclid {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (2 * D)) :=
  WithLp.toLp 2 (fourierFeatureMap B m.ofLp)

/-- Definitional expansion of `NeuralNetwork.fourierFeatureEuclid`. -/
lemma fourierFeatureEuclid_def {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureEuclid B m = WithLp.toLp 2 (fourierFeatureMap B m.ofLp) :=
  rfl

@[simp, grind =]
lemma ofLp_fourierFeatureEuclid {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) :
    (fourierFeatureEuclid B m).ofLp = fourierFeatureMap B m.ofLp :=
  rfl

lemma fourierFeatureEuclid_apply {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (i : Fin (2 * D)) :
    fourierFeatureEuclid B m i = fourierFeatureMap B m.ofLp i :=
  rfl

end FourierFeatureMap

/-! ### 2. Spherical Norm and Shift-Invariant Cosine Kernel -/

section SphericalNormAndKernel

private lemma sum_two_mul_fin {M : Type*} [AddCommMonoid M] {D : ℕ} (f : Fin (2 * D) → M) :
    (∑ i : Fin (2 * D), f i) =
      (∑ i : Fin D, f ((Fin.castAdd D i).cast (Nat.two_mul D).symm)) +
        ∑ i : Fin D, f ((i.addNat D).cast (Nat.two_mul D).symm) := by
  rw [← Fin.sum_congr' f (Nat.two_mul D).symm, Fin.sum_univ_add]
  simp only [Fin.natAdd_eq_addNat]

/-- Every Fourier feature vector `fourierFeatureMap B m` lies on the sphere of squared `ℓ²` radius
`D`: `∑ i : Fin (2 * D), (fourierFeatureMap B m i) ^ 2 = (D : ℝ)`. -/
@[simp]
theorem sum_sq_fourierFeatureMap {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m : Fin d → ℝ) :
    (∑ i : Fin (2 * D), (fourierFeatureMap B m i) ^ 2) = (D : ℝ) := by
  rw [sum_two_mul_fin, ← Finset.sum_add_distrib]
  simp_rw [fourierFeatureMap_castAdd, fourierFeatureMap_natAdd, Real.cos_sq_add_sin_sq]
  simp

/-- The Euclidean `L²` norm of `fourierFeatureEuclid B m` is constantly `√D`. -/
@[simp, grind =]
theorem norm_fourierFeatureEuclid {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) :
    ‖fourierFeatureEuclid B m‖ = Real.sqrt (D : ℝ) := by
  have hsq : ‖fourierFeatureEuclid B m‖ ^ 2 = (D : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_sq_fourierFeatureMap B m.ofLp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Shift-invariant trigonometric identity for the dot product of two Fourier feature vectors:
`fourierFeatureMap B m₁ ⬝ᵥ fourierFeatureMap B m₂ = ∑ i : Fin D, cos ((B *ᵥ (m₁ - m₂)) i)`. -/
theorem dotProduct_fourierFeatureMap {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m₁ m₂ : Fin d → ℝ) :
    dotProduct (fourierFeatureMap B m₁) (fourierFeatureMap B m₂) =
      ∑ i : Fin D, Real.cos ((B.mulVec (m₁ - m₂)) i) := by
  change (∑ i : Fin (2 * D), fourierFeatureMap B m₁ i * fourierFeatureMap B m₂ i) = _
  rw [sum_two_mul_fin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fourierFeatureMap_castAdd, fourierFeatureMap_castAdd, fourierFeatureMap_natAdd,
    fourierFeatureMap_natAdd, Matrix.mulVec_sub, Pi.sub_apply, Real.cos_sub]

/-- Real Euclidean inner product of two Fourier feature embeddings equals the sum of cosines of the
frequency-projected difference `B *ᵥ (m₁ - m₂)`. -/
theorem inner_fourierFeatureEuclid {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪fourierFeatureEuclid B m₁, fourierFeatureEuclid B m₂⟫ =
      ∑ i : Fin D, Real.cos ((B.mulVec (m₁.ofLp - m₂.ofLp)) i) := by
  rw [PiLp.inner_apply]
  simp only [ofLp_fourierFeatureEuclid, RCLike.inner_apply, conj_trivial]
  rw [show (∑ i : Fin (2 * D), fourierFeatureMap B m₂.ofLp i * fourierFeatureMap B m₁.ofLp i) =
      dotProduct (fourierFeatureMap B m₁.ofLp) (fourierFeatureMap B m₂.ofLp) by
    simp [dotProduct, mul_comm]]
  exact dotProduct_fourierFeatureMap B m₁.ofLp m₂.ofLp

/-- Normalized empirical Fourier feature kernel
`K_B(m₁, m₂) = (fourierFeatureMap B m₁ ⬝ᵥ fourierFeatureMap B m₂) / D`.
When `D = 0`, real division totalizes `0 / 0 = 0` (`fourierFeatureKernel_eq_zero_of_zero`);
genuine unit-diagonal normalization holds for `0 < D` (`fourierFeatureKernel_self`). -/
noncomputable def fourierFeatureKernel {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m₁ m₂ : Fin d → ℝ) : ℝ :=
  dotProduct (fourierFeatureMap B m₁) (fourierFeatureMap B m₂) / (D : ℝ)

/-- Definitional expansion of `NeuralNetwork.fourierFeatureKernel`. -/
lemma fourierFeatureKernel_def {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (m₁ m₂ : Fin d → ℝ) :
    fourierFeatureKernel B m₁ m₂ =
      dotProduct (fourierFeatureMap B m₁) (fourierFeatureMap B m₂) / (D : ℝ) :=
  rfl

/-- Explicit cosine-sum expansion of `fourierFeatureKernel`. -/
theorem fourierFeatureKernel_eq_sum_cos {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m₁ m₂ : Fin d → ℝ) :
    fourierFeatureKernel B m₁ m₂ =
      (∑ i : Fin D, Real.cos ((B.mulVec (m₁ - m₂)) i)) / (D : ℝ) := by
  rw [fourierFeatureKernel_def, dotProduct_fourierFeatureMap]

/-- Degenerate `D = 0` behavior: `fourierFeatureKernel` totalizes to `0` when `D = 0`. -/
@[simp, grind =]
theorem fourierFeatureKernel_eq_zero_of_zero {d : ℕ} (B : Matrix (Fin 0) (Fin d) ℝ)
    (m₁ m₂ : Fin d → ℝ) :
    fourierFeatureKernel B m₁ m₂ = 0 := by
  simp [fourierFeatureKernel_def]

/-- Unit-diagonal normalization: for `0 < D`, `fourierFeatureKernel B m m = 1`. -/
theorem fourierFeatureKernel_self {D d : ℕ} (hD : 0 < D) (B : Matrix (Fin D) (Fin d) ℝ)
    (m : Fin d → ℝ) :
    fourierFeatureKernel B m m = 1 := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [fourierFeatureKernel_eq_sum_cos, sub_self, Matrix.mulVec_zero]
  simp [hDr]

/-- Symmetry of `fourierFeatureKernel`. -/
theorem fourierFeatureKernel_comm {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m₁ m₂ : Fin d → ℝ) :
    fourierFeatureKernel B m₁ m₂ = fourierFeatureKernel B m₂ m₁ := by
  rw [fourierFeatureKernel_def, fourierFeatureKernel_def, dotProduct_comm]

/-- Translation invariance of `fourierFeatureKernel`: shifting both inputs by `c` leaves the kernel
unchanged. -/
@[simp, grind =]
theorem fourierFeatureKernel_add_right {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m₁ m₂ c : Fin d → ℝ) :
    fourierFeatureKernel B (m₁ + c) (m₂ + c) = fourierFeatureKernel B m₁ m₂ := by
  rw [fourierFeatureKernel_eq_sum_cos, fourierFeatureKernel_eq_sum_cos, add_sub_add_right_eq_sub]

/-- Every value of `fourierFeatureKernel` lies in `[-1, 1]` (for all `D`, including `D = 0`). -/
theorem abs_fourierFeatureKernel_le_one {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (m₁ m₂ : Fin d → ℝ) :
    |fourierFeatureKernel B m₁ m₂| ≤ 1 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    rw [fourierFeatureKernel_eq_sum_cos, abs_div, abs_of_pos hDpos, div_le_one hDpos]
    calc
      |∑ i : Fin D, Real.cos ((B.mulVec (m₁ - m₂)) i)|
        ≤ ∑ i : Fin D, |Real.cos ((B.mulVec (m₁ - m₂)) i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.abs_cos_le_one _
      _ = (D : ℝ) := by simp

end SphericalNormAndKernel

/-! ### 3. Gaussian Random Fourier Feature Unbiasedness (Bochner / RBF Kernel) -/

section GaussianUnbiasedness

private lemma continuous_dotProduct_const {d : ℕ} (z : Fin d → ℝ) :
    Continuous fun b : Fin d → ℝ ↦ dotProduct b z := by
  change Continuous fun b : Fin d → ℝ ↦ ∑ j : Fin d, b j * z j
  fun_prop

/-- Bochner identity for an isotropic `d`-dimensional Gaussian frequency vector: if the coordinates
of `b : Fin d → ℝ` are independent `gaussianReal 0 v` random variables (`v : ℝ≥0`), then
`𝔼[cos (b ⬝ᵥ z)] = exp (-v * ∑ j, z j ^ 2 / 2)`. -/
theorem integral_cos_dotProduct_gaussian {d : ℕ} (v : ℝ≥0) (z : Fin d → ℝ) :
    ∫ b : Fin d → ℝ, Real.cos (dotProduct b z)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) =
      Real.exp (-(v : ℝ) * (∑ j : Fin d, z j ^ 2) / 2) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  let t : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  have hcf := charFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 v) t
  have hmap : charFun (μ.map (WithLp.toLp 2)) t =
      ∫ b : Fin d → ℝ, Complex.exp (((dotProduct b z : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFun_apply, ← MeasurableEquiv.coe_toLp, integral_map_equiv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
    dsimp only
    have hinner : ⟪(MeasurableEquiv.toLp 2 (Fin d → ℝ)) b, t⟫ = dotProduct b z := by
      simp [t, PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner]
  have hprod : (∏ j : Fin d, charFun (gaussianReal 0 v) (t j)) =
      ((Real.exp (-(v : ℝ) * (∑ j : Fin d, z j ^ 2) / 2) : ℝ) : ℂ) := by
    simp_rw [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [← Complex.exp_sum, Complex.ofReal_exp]
    congr 1
    have hsum : (∑ j : Fin d, -((v : ℂ) * (z j : ℂ) ^ 2 / 2)) =
        ((-(v : ℝ) * (∑ j : Fin d, z j ^ 2) / 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact hsum
  have hint_cexp : Integrable
      (fun b : Fin d → ℝ ↦ Complex.exp (((dotProduct b z : ℝ) : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun b ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_dotProduct_const z)).mul
          continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ b : Fin d → ℝ,
      (Complex.exp (((dotProduct b z : ℝ) : ℂ) * Complex.I)).re ∂μ) =
      Real.exp (-(v : ℝ) * (∑ j : Fin d, z j ^ 2) / 2) := by
    have h1 := congrArg Complex.re (hmap.symm.trans (hcf.trans hprod))
    have hre_int := integral_re hint_cexp
    simp only [RCLike.re_to_complex] at hre_int
    rwa [← hre_int, Complex.ofReal_re] at h1
  simpa only [Complex.exp_ofReal_mul_I_re] using hre

/-- Unbiasedness of the empirical random Fourier feature kernel: when `0 < D` and the `D` rows of
`B` are drawn independently from `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v)`, the expected
kernel `𝔼[fourierFeatureKernel (Matrix.of B) m₁ m₂]` equals the exact Gaussian RBF kernel
`exp (-v * ∑ j, (m₁ j - m₂ j) ^ 2 / 2)`. -/
theorem integral_fourierFeatureKernel_gaussian {D d : ℕ} (hD : 0 < D) (v : ℝ≥0)
    (m₁ m₂ : Fin d → ℝ) :
    ∫ B : Fin D → Fin d → ℝ, fourierFeatureKernel (Matrix.of B) m₁ m₂
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) =
      Real.exp (-(v : ℝ) * (∑ j : Fin d, (m₁ j - m₂ j) ^ 2) / 2) := by
  let rowMeas : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  have hcos_cont : Continuous fun b : Fin d → ℝ ↦ Real.cos (dotProduct b (m₁ - m₂)) :=
    Real.continuous_cos.comp (continuous_dotProduct_const (m₁ - m₂))
  have hrow_int : ∀ i : Fin D,
      Integrable (fun B : Fin D → Fin d → ℝ ↦ Real.cos (dotProduct (B i) (m₁ - m₂)))
        (Measure.pi fun _ : Fin D ↦ rowMeas) := by
    intro i
    exact integrable_comp_eval (X := fun _ : Fin D ↦ Fin d → ℝ) (E := ℝ)
      (μ := fun _ : Fin D ↦ rowMeas) (i := i)
      (f := fun b : Fin d → ℝ ↦ Real.cos (dotProduct b (m₁ - m₂)))
      (Integrable.of_bound hcos_cont.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun b ↦ by simpa using Real.abs_cos_le_one _))
  have hrew : (fun B : Fin D → Fin d → ℝ ↦ fourierFeatureKernel (Matrix.of B) m₁ m₂) =
      fun B ↦ (∑ i : Fin D, Real.cos (dotProduct (B i) (m₁ - m₂))) / (D : ℝ) := by
    ext B
    rw [fourierFeatureKernel_eq_sum_cos]
    rfl
  change ∫ B, fourierFeatureKernel (Matrix.of B) m₁ m₂
    ∂(Measure.pi fun _ : Fin D ↦ rowMeas) = _
  rw [hrew, integral_div, integral_finsetSum Finset.univ fun i _ ↦ hrow_int i]
  have hterm : ∀ i : Fin D,
      (∫ B : Fin D → Fin d → ℝ, Real.cos (dotProduct (B i) (m₁ - m₂))
        ∂(Measure.pi fun _ : Fin D ↦ rowMeas)) =
        Real.exp (-(v : ℝ) * (∑ j : Fin d, (m₁ j - m₂ j) ^ 2) / 2) := by
    intro i
    rw [integral_comp_eval (X := fun _ : Fin D ↦ Fin d → ℝ) (E := ℝ)
      (μ := fun _ : Fin D ↦ rowMeas) (i := i) hcos_cont.aestronglyMeasurable]
    exact integral_cos_dotProduct_gaussian v (m₁ - m₂)
  simp_rw [hterm]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp [hDr]

/-- Euclidean-norm formulation of Gaussian random Fourier feature unbiasedness: for `0 < D` and
`m₁, m₂ : EuclideanSpace ℝ (Fin d)`, the expected empirical Fourier feature kernel equals
`exp (-v * ‖m₁ - m₂‖ ^ 2 / 2)`. -/
theorem integral_fourierFeatureKernel_gaussian_euclid {D d : ℕ} (hD : 0 < D) (v : ℝ≥0)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    ∫ B : Fin D → Fin d → ℝ, fourierFeatureKernel (Matrix.of B) m₁.ofLp m₂.ofLp
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) =
      Real.exp (-(v : ℝ) * ‖m₁ - m₂‖ ^ 2 / 2) := by
  rw [integral_fourierFeatureKernel_gaussian hD v m₁.ofLp m₂.ofLp, EuclideanSpace.real_norm_sq_eq]
  rfl

end GaussianUnbiasedness

/-! ### 4. Smoothness (`ContDiff`) and Composition with `NeuralNetwork.ANN` -/

section SmoothnessAndANN

private lemma contDiff_mulVec_coord {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ) (r : Fin D)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun m : Fin d → ℝ ↦ (B.mulVec m) r) := by
  change ContDiff ℝ k fun m : Fin d → ℝ ↦ ∑ j : Fin d, B r j * m j
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)

/-- The Fourier feature map `fourierFeatureMap B` is `ContDiff ℝ k` for every regularity order `k`
(in particular `C^∞` for `k = ⊤`). -/
theorem contDiff_fourierFeatureMap {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fourierFeatureMap B) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases hi : i.val < D
  · have hcoord : (fun m : Fin d → ℝ ↦ fourierFeatureMap B m i) =
        fun m ↦ Real.cos ((B.mulVec m) ⟨i.val, hi⟩) := by
      ext m
      exact fourierFeatureMap_of_lt B m hi
    rw [hcoord]
    exact (contDiff_mulVec_coord B ⟨i.val, hi⟩).cos
  · have hge : D ≤ i.val := not_lt.mp hi
    have hcoord : (fun m : Fin d → ℝ ↦ fourierFeatureMap B m i) =
        fun m ↦ Real.sin ((B.mulVec m) ⟨i.val - D, by omega⟩) := by
      ext m
      exact fourierFeatureMap_of_ge B m hge
    rw [hcoord]
    exact (contDiff_mulVec_coord B ⟨i.val - D, by omega⟩).sin

/-- The Euclidean Fourier feature map `fourierFeatureEuclid B` is `ContDiff ℝ k` for every
regularity order `k`. -/
theorem contDiff_fourierFeatureEuclid {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fourierFeatureEuclid B) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((contDiff_fourierFeatureMap B).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Vector realization `(Fin d → ℝ) → (Fin n → ℝ)` of a Fourier-feature neural network obtained by
precomposing `Φ : ANN` (`Φ.inDim = 2 * D`, `Φ.outDim = n`) with `fourierFeatureMap B`. -/
noncomputable def fourierANNRealize {D d n : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = n)
    (m : Fin d → ℝ) : Fin n → ℝ :=
  Φ.realizeAt a hin hout (fourierFeatureMap B m)

/-- Definitional expansion of `NeuralNetwork.fourierANNRealize`. -/
lemma fourierANNRealize_def {D d n : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = n)
    (m : Fin d → ℝ) :
    fourierANNRealize B Φ a hin hout m = Φ.realizeAt a hin hout (fourierFeatureMap B m) :=
  rfl

@[simp, grind =]
lemma fourierANNRealize_apply {D d n : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = n)
    (m : Fin d → ℝ) (j : Fin n) :
    fourierANNRealize B Φ a hin hout m j = Φ.realizeAt a hin hout (fourierFeatureMap B m) j :=
  rfl

/-- Scalar realization `(Fin d → ℝ) → ℝ` of a Fourier-feature neural network with `Φ.inDim = 2 * D`
and `Φ.outDim = 1`. -/
noncomputable def fourierANNRealizeScalar {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1)
    (m : Fin d → ℝ) : ℝ :=
  fourierANNRealize B Φ a hin hout m 0

/-- Definitional expansion of `NeuralNetwork.fourierANNRealizeScalar`. -/
lemma fourierANNRealizeScalar_def {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1)
    (m : Fin d → ℝ) :
    fourierANNRealizeScalar B Φ a hin hout m = fourierANNRealize B Φ a hin hout m 0 :=
  rfl

@[simp, grind =]
lemma fourierANNRealizeScalar_apply {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1)
    (m : Fin d → ℝ) :
    fourierANNRealizeScalar B Φ a hin hout m =
      Φ.realizeAt a hin hout (fourierFeatureMap B m) 0 :=
  rfl

/-- Euclidean scalar realization `EuclideanSpace ℝ (Fin d) → ℝ` of a Fourier-feature neural network
with `Φ.inDim = 2 * D` and `Φ.outDim = 1`. -/
noncomputable def fourierANNRealizeEuclidScalar {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1)
    (m : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fourierANNRealizeScalar B Φ a hin hout m.ofLp

/-- Definitional expansion of `NeuralNetwork.fourierANNRealizeEuclidScalar`. -/
lemma fourierANNRealizeEuclidScalar_def {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1)
    (m : EuclideanSpace ℝ (Fin d)) :
    fourierANNRealizeEuclidScalar B Φ a hin hout m =
      fourierANNRealizeScalar B Φ a hin hout m.ofLp :=
  rfl

@[simp, grind =]
lemma fourierANNRealizeEuclidScalar_apply {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1)
    (m : EuclideanSpace ℝ (Fin d)) :
    fourierANNRealizeEuclidScalar B Φ a hin hout m =
      Φ.realizeEuclidScalar a hin hout (fourierFeatureEuclid B m) :=
  rfl

/-- If the scalar activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then `fourierANNRealize B Φ a hin hout`
is `ContDiff ℝ k`. -/
theorem contDiff_fourierANNRealize {D d n : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = n) :
    ContDiff ℝ k (fourierANNRealize B Φ a hin hout) :=
  (Φ.contDiff_realizeAt ha hin hout).comp (contDiff_fourierFeatureMap B)

/-- If the scalar activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then
`fourierANNRealizeScalar B Φ a hin hout` is `ContDiff ℝ k`. -/
theorem contDiff_fourierANNRealizeScalar {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (fourierANNRealizeScalar B Φ a hin hout) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (contDiff_fourierANNRealize B Φ ha hin hout)

/-- If the scalar activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then
`fourierANNRealizeEuclidScalar B Φ a hin hout` is `ContDiff ℝ k`. -/
theorem contDiff_fourierANNRealizeEuclidScalar {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (fourierANNRealizeEuclidScalar B Φ a hin hout) :=
  (contDiff_fourierANNRealizeScalar B Φ ha hin hout).comp (PiLp.contDiff_ofLp (p := 2))

/-- Every `Real.tanh`-activated scalar Fourier-feature network realization
`fourierANNRealizeScalar B Φ Real.tanh hin hout` is smooth (`ContDiff ℝ k` for every `k`). -/
theorem contDiff_fourierANNRealizeScalar_tanh {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) {k : WithTop ℕ∞} (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (fourierANNRealizeScalar B Φ Real.tanh hin hout) :=
  contDiff_fourierANNRealizeScalar B Φ contDiff_tanh hin hout

/-- Every `Real.tanh`-activated Euclidean scalar Fourier-feature network realization
`fourierANNRealizeEuclidScalar B Φ Real.tanh hin hout` is smooth (`ContDiff ℝ k` for every `k`). -/
theorem contDiff_fourierANNRealizeEuclidScalar_tanh {D d : ℕ} (B : Matrix (Fin D) (Fin d) ℝ)
    (Φ : ANN) {k : WithTop ℕ∞} (hin : Φ.inDim = 2 * D) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (fourierANNRealizeEuclidScalar B Φ Real.tanh hin hout) :=
  contDiff_fourierANNRealizeEuclidScalar B Φ contDiff_tanh hin hout

end SmoothnessAndANN

/-! ### 5. Glorot Initialization Constants and Matrix Magnitude Criteria -/

section GlorotAndMatrixMagnitude

/-- Glorot (Xavier) normal initialization variance `2 / (nIn + nOut)` for an affine layer with
fan-in `nIn` and fan-out `nOut`. When `nIn + nOut = 0`, real division totalizes `2 / 0 = 0`;
strict positivity holds whenever `0 < nIn + nOut` (`glorotVariance_pos`). -/
noncomputable def glorotVariance (nIn nOut : ℕ) : ℝ :=
  2 / ((nIn : ℝ) + nOut)

/-- Definitional expansion of `NeuralNetwork.glorotVariance`. -/
lemma glorotVariance_def (nIn nOut : ℕ) :
    glorotVariance nIn nOut = 2 / ((nIn : ℝ) + nOut) :=
  rfl

/-- Glorot (Xavier) uniform initialization half-width `√(6 / (nIn + nOut))` for an affine layer
with fan-in `nIn` and fan-out `nOut`. -/
noncomputable def glorotUniformBound (nIn nOut : ℕ) : ℝ :=
  Real.sqrt (6 / ((nIn : ℝ) + nOut))

/-- Definitional expansion of `NeuralNetwork.glorotUniformBound`. -/
lemma glorotUniformBound_def (nIn nOut : ℕ) :
    glorotUniformBound nIn nOut = Real.sqrt (6 / ((nIn : ℝ) + nOut)) :=
  rfl

@[simp, grind =]
lemma glorotVariance_zero_zero : glorotVariance 0 0 = 0 := by
  simp [glorotVariance_def]

@[simp, grind =]
lemma glorotUniformBound_zero_zero : glorotUniformBound 0 0 = 0 := by
  simp [glorotUniformBound_def]

lemma glorotVariance_nonneg (nIn nOut : ℕ) : 0 ≤ glorotVariance nIn nOut := by
  rw [glorotVariance_def]
  positivity

lemma glorotUniformBound_nonneg (nIn nOut : ℕ) : 0 ≤ glorotUniformBound nIn nOut :=
  Real.sqrt_nonneg _

/-- When `0 < nIn + nOut`, `glorotVariance nIn nOut` is strictly positive. -/
theorem glorotVariance_pos {nIn nOut : ℕ} (h : 0 < nIn + nOut) :
    0 < glorotVariance nIn nOut := by
  have hsum : (0 : ℝ) < (nIn : ℝ) + nOut := by exact_mod_cast h
  rw [glorotVariance_def]
  exact div_pos zero_lt_two hsum

/-- When `0 < nIn + nOut`, `glorotUniformBound nIn nOut` is strictly positive. -/
theorem glorotUniformBound_pos {nIn nOut : ℕ} (h : 0 < nIn + nOut) :
    0 < glorotUniformBound nIn nOut := by
  have hsum : (0 : ℝ) < (nIn : ℝ) + nOut := by exact_mod_cast h
  rw [glorotUniformBound_def]
  exact Real.sqrt_pos.mpr (div_pos (by norm_num) hsum)

/-- Exact relation between the uniform `[-a, a]` Glorot bound and the Glorot variance:
`(glorotUniformBound nIn nOut) ^ 2 = 3 * glorotVariance nIn nOut` (matching `Var(Unif[-a, a]) =
a^2 / 3`). -/
theorem glorotUniformBound_sq (nIn nOut : ℕ) :
    glorotUniformBound nIn nOut ^ 2 = 3 * glorotVariance nIn nOut := by
  have hnonneg : 0 ≤ 6 / ((nIn : ℝ) + nOut) := by positivity
  rw [glorotUniformBound_def, glorotVariance_def, Real.sq_sqrt hnonneg]
  ring

/-- Maximum entrywise absolute value `max_{(i, j)} |B i j|` of a matrix on nonempty finite index
types `ι` and `κ`. -/
noncomputable def matrixMaxAbs {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ |B p.1 p.2|)

/-- Definitional expansion of `NeuralNetwork.matrixMaxAbs`. -/
lemma matrixMaxAbs_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) :
    matrixMaxAbs B = Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ |B p.1 p.2|) :=
  rfl

/-- Mean entrywise absolute value `(∑ i, ∑ j, |B i j|) / (|ι| * |κ|)` of a matrix on finite index
types `ι` and `κ`. When `ι` or `κ` is empty, real division totalizes this quantity to `0`. -/
noncomputable def matrixMeanAbs {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) : ℝ :=
  (∑ i : ι, ∑ j : κ, |B i j|) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))

/-- Definitional expansion of `NeuralNetwork.matrixMeanAbs`. -/
lemma matrixMeanAbs_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) :
    matrixMeanAbs B =
      (∑ i : ι, ∑ j : κ, |B i j|) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) :=
  rfl

/-- Every entrywise magnitude `|B i j|` is bounded above by `matrixMaxAbs B`. -/
theorem abs_entry_le_matrixMaxAbs {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |B i j| ≤ matrixMaxAbs B :=
  Finset.le_sup' (fun p : ι × κ ↦ |B p.1 p.2|) (Finset.mem_univ (i, j))

/-- Upper-bound characterization of `matrixMaxAbs`. -/
theorem matrixMaxAbs_le_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) {c : ℝ} :
    matrixMaxAbs B ≤ c ↔ ∀ i j, |B i j| ≤ c := by
  rw [matrixMaxAbs_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- `matrixMaxAbs` is always nonnegative. -/
theorem matrixMaxAbs_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) :
    0 ≤ matrixMaxAbs B := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact (abs_nonneg _).trans (abs_entry_le_matrixMaxAbs B i₀ j₀)

@[simp, grind =]
lemma matrixMaxAbs_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] :
    matrixMaxAbs (0 : Matrix ι κ ℝ) = 0 := by
  simp [matrixMaxAbs_def]

/-- `matrixMeanAbs` is always nonnegative. -/
theorem matrixMeanAbs_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) :
    0 ≤ matrixMeanAbs B := by
  rw [matrixMeanAbs_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

@[simp, grind =]
lemma matrixMeanAbs_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    matrixMeanAbs (0 : Matrix ι κ ℝ) = 0 := by
  simp [matrixMeanAbs_def]

/-- On nonempty finite index types `ι` and `κ`, the mean entrywise absolute value is at most the
maximum entrywise absolute value: `matrixMeanAbs B ≤ matrixMaxAbs B`. -/
theorem matrixMeanAbs_le_matrixMaxAbs {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) :
    matrixMeanAbs B ≤ matrixMaxAbs B := by
  have hci : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hck : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprod : (0 : ℝ) < (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) := mul_pos hci hck
  rw [matrixMeanAbs_def, div_le_iff₀ hprod]
  calc
    (∑ i : ι, ∑ j : κ, |B i j|)
      ≤ ∑ _i : ι, ∑ _j : κ, matrixMaxAbs B :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_entry_le_matrixMaxAbs B i j
    _ = matrixMaxAbs B * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- On nonempty finite index types, `matrixMaxAbs B = 0` if and only if `B = 0`. -/
@[simp, grind =]
theorem matrixMaxAbs_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) :
    matrixMaxAbs B = 0 ↔ B = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, matrixMaxAbs_zero]⟩
  ext i j
  exact abs_nonpos_iff.mp (h ▸ abs_entry_le_matrixMaxAbs B i j)

/-- On nonempty finite index types, `matrixMeanAbs B = 0` if and only if `B = 0`. -/
@[simp, grind =]
theorem matrixMeanAbs_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (B : Matrix ι κ ℝ) :
    matrixMeanAbs B = 0 ↔ B = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, matrixMeanAbs_zero]⟩
  have hci : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fintype.card_pos (α := ι))).ne'
  have hck : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fintype.card_pos (α := κ))).ne'
  have hprod : (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ≠ 0 := mul_ne_zero hci hck
  rw [matrixMeanAbs_def, div_eq_zero_iff, or_iff_left hprod,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _] at h
  ext i j
  have hi := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hi
  exact abs_eq_zero.mp (hi j (Finset.mem_univ j))

end GlorotAndMatrixMagnitude

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def witnessFreqMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then Real.pi else 0

private def witnessInput : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else 0

private def witnessHiddenLayer : AffineLayer 4 2 where
  weight := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  bias := fun _ ↦ 0

private def witnessOutLayer : AffineLayer 2 1 where
  weight := Matrix.of fun _ _ ↦ 1
  bias := fun _ ↦ 0

private def witnessFourierANN : ANN :=
  ⟨4, 1, ANNChain.cons witnessHiddenLayer (ANNChain.single witnessOutLayer)⟩

/-- Joint intended-domain non-vacuity and sharpness witness for Fourier-feature neural networks:
there exist a nonzero frequency matrix `B : Matrix (Fin 2) (Fin 2) ℝ`, a witness point
`m : Fin 2 → ℝ`, and a nontrivial depth-2 `Real.tanh` network `Φ : ANN` with `Φ.inDim = 4`,
`Φ.outDim = 1`, and `Φ.HasPosDims` such that:
1. `‖fourierFeatureEuclid B (WithLp.toLp 2 m)‖ = √2`,
2. `fourierFeatureKernel B m m = 1`,
3. `fourierFeatureKernel B 0 m ≠ 1` (confirming non-constant frequency separation),
4. `0 < matrixMeanAbs B` and `matrixMeanAbs B < matrixMaxAbs B` (strict magnitude separation),
5. `fourierANNRealizeScalar B Φ Real.tanh _ _ 0 ≠ fourierANNRealizeScalar B Φ Real.tanh _ _ m`
   (nontrivial non-constant network realization),
6. `ContDiff ℝ ⊤ (fourierANNRealizeScalar B Φ Real.tanh _ _)`. -/
theorem exists_fourierANN_witness :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin 2 → ℝ) (Φ : ANN)
      (hin : Φ.inDim = 4) (hout : Φ.outDim = 1),
      B ≠ 0 ∧
      Φ.length = 2 ∧
      Φ.HasPosDims ∧
      ‖fourierFeatureEuclid B (WithLp.toLp 2 m)‖ = Real.sqrt 2 ∧
      fourierFeatureKernel B m m = 1 ∧
      fourierFeatureKernel B 0 m ≠ 1 ∧
      0 < matrixMeanAbs B ∧
      matrixMeanAbs B < matrixMaxAbs B ∧
      fourierANNRealizeScalar B Φ Real.tanh hin hout 0 ≠
        fourierANNRealizeScalar B Φ Real.tanh hin hout m ∧
      ContDiff ℝ ⊤ (fourierANNRealizeScalar B Φ Real.tanh hin hout) := by
  have hBne : witnessFreqMatrix ≠ 0 := by
    intro h0
    have h00 : witnessFreqMatrix 0 0 = 0 := by rw [h0]; rfl
    simp [witnessFreqMatrix, Real.pi_ne_zero] at h00
  have hbm0 : (witnessFreqMatrix.mulVec witnessInput) 0 = Real.pi := by
    simp [witnessFreqMatrix, witnessInput, Matrix.mulVec, dotProduct]
  have hbm1 : (witnessFreqMatrix.mulVec witnessInput) 1 = 0 := by
    simp [witnessFreqMatrix, witnessInput, Matrix.mulVec, dotProduct]
  have hker0 : fourierFeatureKernel witnessFreqMatrix 0 witnessInput = 0 := by
    rw [fourierFeatureKernel_eq_sum_cos, Fin.sum_univ_two]
    have hm0 : (witnessFreqMatrix.mulVec ((0 : Fin 2 → ℝ) - witnessInput)) 0 = -Real.pi := by
      simp [witnessFreqMatrix, witnessInput, Matrix.mulVec, dotProduct]
    have hm1 : (witnessFreqMatrix.mulVec ((0 : Fin 2 → ℝ) - witnessInput)) 1 = 0 := by
      simp [witnessFreqMatrix, witnessInput, Matrix.mulVec, dotProduct]
    rw [hm0, hm1, Real.cos_neg, Real.cos_pi, Real.cos_zero]
    norm_num
  have hmean : matrixMeanAbs witnessFreqMatrix = Real.pi / 2 := by
    have h00 : |witnessFreqMatrix 0 0| = Real.pi := by
      simp [witnessFreqMatrix, abs_of_pos Real.pi_pos]
    have h01 : |witnessFreqMatrix 0 1| = 0 := by simp [witnessFreqMatrix]
    have h10 : |witnessFreqMatrix 1 0| = 0 := by simp [witnessFreqMatrix]
    have h11 : |witnessFreqMatrix 1 1| = Real.pi := by
      simp [witnessFreqMatrix, abs_of_pos Real.pi_pos]
    rw [matrixMeanAbs_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hmax : matrixMaxAbs witnessFreqMatrix = Real.pi := by
    refine le_antisymm ((matrixMaxAbs_le_iff _).mpr fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;>
        simp [witnessFreqMatrix, abs_of_pos Real.pi_pos, Real.pi_pos.le]
    · calc
        Real.pi = |witnessFreqMatrix 0 0| := by
          simp [witnessFreqMatrix, abs_of_pos Real.pi_pos]
        _ ≤ matrixMaxAbs witnessFreqMatrix := abs_entry_le_matrixMaxAbs _ 0 0
  have heval0 :
      fourierANNRealizeScalar witnessFreqMatrix witnessFourierANN Real.tanh rfl rfl 0 =
        2 * Real.tanh 1 := by
    simp only [fourierANNRealizeScalar_apply, ANN.realizeAt_rfl, witnessFourierANN,
      ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_apply, witnessOutLayer, witnessHiddenLayer, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.of_apply, add_zero, multidimAct_apply,
      fourierFeatureMap_zero, Fin.isValue, Fin.val_zero, Fin.val_one]
    norm_num
    ring
  have hevalm :
      fourierANNRealizeScalar witnessFreqMatrix witnessFourierANN Real.tanh rfl rfl witnessInput =
        0 := by
    have hf0 : fourierFeatureMap witnessFreqMatrix witnessInput 0 = -1 := by
      rw [fourierFeatureMap_of_lt _ _ (by decide : (0 : Fin 4).val < 2)]
      exact hbm0 ▸ Real.cos_pi
    have hf1 : fourierFeatureMap witnessFreqMatrix witnessInput 1 = 1 := by
      rw [fourierFeatureMap_of_lt _ _ (by decide : (1 : Fin 4).val < 2)]
      exact hbm1 ▸ Real.cos_zero
    simp only [fourierANNRealizeScalar_apply, ANN.realizeAt_rfl, witnessFourierANN,
      ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_apply, witnessOutLayer, witnessHiddenLayer, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.of_apply, add_zero, multidimAct_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, hf0, hf1]
    norm_num [Real.tanh_neg]
  have htanh1_pos : 0 < Real.tanh 1 := by
    have hsinh1 : 0 < Real.sinh 1 := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh1 (Real.cosh_pos 1)
  refine ⟨witnessFreqMatrix, witnessInput, witnessFourierANN, rfl, rfl,
    hBne, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessFourierANN]
  · simpa using norm_fourierFeatureEuclid witnessFreqMatrix (WithLp.toLp 2 witnessInput)
  · exact fourierFeatureKernel_self (by decide) witnessFreqMatrix witnessInput
  · rw [hker0]
    exact zero_ne_one
  · rw [hmean]
    exact half_pos Real.pi_pos
  · rw [hmean, hmax]
    exact half_lt_self Real.pi_pos
  · rw [heval0, hevalm]
    linarith
  · exact contDiff_fourierANNRealizeScalar_tanh witnessFreqMatrix witnessFourierANN rfl rfl

end Witnesses

end NeuralNetwork
