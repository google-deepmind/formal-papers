/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Resampling.DataThinning.Basic

/-!
# Multi-Fold Gaussian Data Thinning and Gaussian Data Fission

Multi-fold Gaussian data thinning into `K` marginally independent folds with degenerate conditional
multivariate Gaussian law given the fold sum, leave-one-fold-out training sums, residual linear
and squared covariances, and Gaussian data fission with its exact linear equivalence to half-split
Gaussian data thinning, proved under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.DataThinning.multifoldThinningMeasure`: joint `K`-fold Gaussian thinning law
  `N_K((θ/K) 1, (d/K) I_K)`.
- `ProbabilityTheory.DataThinning.multifoldSum`, `ProbabilityTheory.DataThinning.multifoldTrain`:
  fold total `Y = ∑ k, Y^{(k)}` and leave-one-fold-out training sum `Y^{(-k)} = Y - Y^{(k)}`.
- `ProbabilityTheory.DataThinning.centeringMatrix`,
  `ProbabilityTheory.DataThinning.multifoldCovMatrix`,
  `ProbabilityTheory.DataThinning.multifoldResidual`: centering projection
  `C_K = I_K - K⁻¹ 1 1ᵀ`, conditional covariance matrix `(d / K) C_K`, and residual vector.
- `ProbabilityTheory.DataThinning.dataFissionMeasure`,
  `ProbabilityTheory.DataThinning.dataFissionTrain`,
  `ProbabilityTheory.DataThinning.dataFissionTest`,
  `ProbabilityTheory.DataThinning.fissionToThinning`: Gaussian data fission product measure,
  training/test splits, and affine equivalence map to half-split (`ε = 1 / 2`) data thinning.

## Main results

- `ProbabilityTheory.DataThinning.hasLaw_sum_mul_multivariateGaussian`: univariate Gaussian law
  of any linear functional of a multivariate Gaussian random vector.
- `ProbabilityTheory.DataThinning.hasLaw_multifoldFold`,
  `ProbabilityTheory.DataThinning.iIndepFun_multifoldFolds`,
  `ProbabilityTheory.DataThinning.hasLaw_multifoldSum`,
  `ProbabilityTheory.DataThinning.hasLaw_multifoldTrain`,
  `ProbabilityTheory.DataThinning.indepFun_multifoldTrain_fold`: marginal Gaussian laws and
  independence properties of multi-fold splits and leave-one-fold-out training totals.
- `ProbabilityTheory.DataThinning.hasLaw_multifoldResidual`,
  `ProbabilityTheory.DataThinning.indepFun_multifoldSum_multifoldResidual`,
  `ProbabilityTheory.DataThinning.condDistrib_multifoldFolds`,
  `ProbabilityTheory.DataThinning.covariance_multifoldResidual`,
  `ProbabilityTheory.DataThinning.covariance_sq_multifoldResidual`: independence of centered fold
  residuals from the total, degenerate conditional Gaussian law of the folds given the sum, and
  negative linear covariance `-d / K^2` vs. positive squared covariance `2 * d^2 / K^4`.
- `ProbabilityTheory.DataThinning.hasLaw_dataFissionTrain`,
  `ProbabilityTheory.DataThinning.hasLaw_dataFissionTest`,
  `ProbabilityTheory.DataThinning.covariance_dataFission`,
  `ProbabilityTheory.DataThinning.condDistrib_dataFission`,
  `ProbabilityTheory.DataThinning.map_dataFission_eq_thinning_half`: marginal laws, covariance,
  conditional distribution, and exact pushforward equivalence with half-split Gaussian data
  thinning.

## References

- A. Neufeld, A. Dharamshi, L. L. Gao, and D. Witten, *Data thinning for convolution-closed
  distributions*, 2023, `arXiv:2301.07276`.
- A. Dharamshi, A. Neufeld, K. Motwani, L. L. Gao, D. Witten, and J. Bien, *Generalized Data
  Thinning Using Sufficient Statistics*, J. Amer. Statist. Assoc., 2025,
  `doi:10.1080/01621459.2024.2353948`.
- J. Leiner, B. Duan, L. Wasserman, and A. Ramdas, *Data Fission: Splitting a Single Data Point*,
  J. Amer. Statist. Assoc., 2025, `doi:10.1080/01621459.2023.2270748`.
- D. García Rasines and G. A. Young, *Splitting strategies for post-selection inference*,
  Biometrika, 2023, `doi:10.1093/biomet/asac070`.
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, Springer, 2005,
  `doi:10.1007/0-387-27605-x`.
* Sho Kawano, Paul A. Parker, Zehang Richard Li, *On Data Thinning for Model Validation in Small
  Area Estimation*, arXiv:2604.04141 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory.DataThinning

/-! ### Part 1: Linear Functionals of Multivariate Gaussians -/

section LinearFunctionalHelper

/-- Any linear combination `∑ i, w i * Z i` of coordinates of a multivariate Gaussian vector
`Z ∼ N(m, S)` with `S` positive semidefinite is univariate Gaussian with mean `∑ i, w i * m i`
and variance `∑ i, ∑ j, w i * S i j * w j`. -/
theorem hasLaw_sum_mul_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian m S) P)
    (w : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i : ι, w i * Z ω i)
      (gaussianReal (∑ i : ι, w i * m i) (∑ i : ι, ∑ j : ι, w i * S i j * w j).toNNReal) P := by
  let L : Matrix (Fin 1) ι ℝ := Matrix.of fun _ i ↦ w i
  have hL_aff := map_affine_multivariateGaussian m hS L 0
  have hLS : (L * S * L.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same L
  have hL_meas :
      Measurable (fun x : EuclideanSpace ℝ ι ↦
        L.toEuclideanLin x + (0 : EuclideanSpace ℝ (Fin 1))) := by
    fun_prop
  have hLin_law : HasLaw (fun ω ↦ L.toEuclideanLin (Z ω) + 0)
      (multivariateGaussian (L.toEuclideanLin m + 0) (L * S * L.transpose)) P :=
    (⟨hL_meas.aemeasurable, hL_aff⟩ :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x + 0)
        (multivariateGaussian (L.toEuclideanLin m + 0) (L * S * L.transpose))
        (multivariateGaussian m S)).comp hZ
  have heval := (measurePreserving_eval_multivariateGaussian hLS
    (μ := L.toEuclideanLin m + 0) (i := (0 : Fin 1))).fun_comp_hasLaw hLin_law
  have hfun_eq : (fun ω ↦ (L.toEuclideanLin (Z ω) + (0 : EuclideanSpace ℝ (Fin 1))) 0) =
      fun ω ↦ ∑ i : ι, w i * Z ω i := by
    ext ω
    simp [L, Matrix.mulVec, dotProduct]
  have hm_eq : (L.toEuclideanLin m + (0 : EuclideanSpace ℝ (Fin 1))) 0 = ∑ i : ι, w i * m i := by
    simp [L, Matrix.mulVec, dotProduct]
  have hv_eq : (L * S * L.transpose) 0 0 = ∑ i : ι, ∑ j : ι, w i * S i j * w j := by
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hm_eq, hv_eq, hfun_eq] at heval
  exact heval

end LinearFunctionalHelper

private lemma sum_ite_eq_zero {K : ℕ} (k : Fin K) (f : Fin K → ℝ) :
    (∑ j : Fin K, if j = k then (0 : ℝ) else f j) = ∑ j ∈ Finset.univ.erase k, f j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = k then (0 : ℝ) else f j)
    (Finset.mem_univ k)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [Finset.ne_of_mem_erase hj]

/-! ### Part 2: Multi-Fold Gaussian Data Thinning -/

section MultifoldThinning

/-- Joint multivariate Gaussian law of `K` independent equal-variance folds `Y^{(k)} ∼ N(θ/K, d/K)`
on `EuclideanSpace ℝ (Fin K)`. -/
@[expose] def multifoldThinningMeasure (K : ℕ) (θ d : ℝ) : Measure (EuclideanSpace ℝ (Fin K)) :=
  multivariateGaussian (WithLp.toLp 2 fun _ : Fin K ↦ θ / K)
    ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ))

lemma multifoldThinningMeasure_def (K : ℕ) (θ d : ℝ) :
    multifoldThinningMeasure K θ d =
      multivariateGaussian (WithLp.toLp 2 fun _ : Fin K ↦ θ / K)
        ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)) := rfl

instance isProbabilityMeasure_multifoldThinningMeasure (K : ℕ) (θ d : ℝ) :
    IsProbabilityMeasure (multifoldThinningMeasure K θ d) := by
  rw [multifoldThinningMeasure]
  infer_instance

/-- Total observation `Y = ∑ k, Y^{(k)}` across all `K` folds. -/
@[expose] def multifoldSum {K : ℕ} (y : EuclideanSpace ℝ (Fin K)) : ℝ := ∑ k : Fin K, y k

@[simp]
lemma multifoldSum_apply {K : ℕ} (y : EuclideanSpace ℝ (Fin K)) :
    multifoldSum y = ∑ k : Fin K, y k := rfl

@[fun_prop]
lemma measurable_multifoldSum {K : ℕ} : Measurable (multifoldSum (K := K)) := by
  change Measurable fun y : EuclideanSpace ℝ (Fin K) ↦ ∑ k : Fin K, y k
  fun_prop

/-- Leave-one-fold-out training sum `Y^{(-k)} = Y - Y^{(k)}` for held-out fold `k`. -/
@[expose] def multifoldTrain {K : ℕ} (k : Fin K) (y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  multifoldSum y - y k

@[simp]
lemma multifoldTrain_apply {K : ℕ} (k : Fin K) (y : EuclideanSpace ℝ (Fin K)) :
    multifoldTrain k y = multifoldSum y - y k := rfl

@[fun_prop]
lemma measurable_multifoldTrain {K : ℕ} (k : Fin K) : Measurable (multifoldTrain k) := by
  change Measurable fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldSum y - y k
  fun_prop

/-- Leave-one-fold-out training sum expressed over `Finset.univ.erase k`. -/
lemma multifoldTrain_eq_sum_erase {K : ℕ} (k : Fin K) (y : EuclideanSpace ℝ (Fin K)) :
    multifoldTrain k y = ∑ j ∈ Finset.univ.erase k, y j := by
  rw [multifoldTrain_apply, multifoldSum_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ y j) (Finset.mem_univ k)]
  ring

/-- Centering projection matrix `C_K = I_K - K⁻¹ 1 1ᵀ` mapping `Y^{(1:K)}` to
`Y^{(1:K)} - (Y/K) 1`. -/
@[expose] def centeringMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  1 - (K : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1

@[simp]
lemma centeringMatrix_apply {K : ℕ} (k j : Fin K) :
    centeringMatrix K k j = (if k = j then 1 else 0) - (K : ℝ)⁻¹ := by
  simp [centeringMatrix, Matrix.one_apply]

/-- Symmetry of the centering matrix `C_K`. -/
lemma centeringMatrix_transpose (K : ℕ) :
    (centeringMatrix K).transpose = centeringMatrix K := by
  ext k j
  simp [eq_comm]

/-- Idempotence of the centering matrix `C_K` for `K ≥ 1`. -/
lemma centeringMatrix_mul_self {K : ℕ} (hK : 1 ≤ K) :
    centeringMatrix K * centeringMatrix K = centeringMatrix K := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext k j
  simp only [Matrix.mul_apply, centeringMatrix_apply]
  have hsum : (∑ r : Fin K, ((if k = r then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
      ((if r = j then (1 : ℝ) else 0) - (K : ℝ)⁻¹)) =
      (if k = j then (1 : ℝ) else 0) - 2 * (K : ℝ)⁻¹ + (K : ℝ) * ((K : ℝ)⁻¹ * (K : ℝ)⁻¹) := by
    have hexp : ∀ r : Fin K,
        ((if k = r then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
          ((if r = j then (1 : ℝ) else 0) - (K : ℝ)⁻¹) =
        (if k = r then (if r = j then (1 : ℝ) else 0) else 0) -
          (K : ℝ)⁻¹ * (if k = r then (1 : ℝ) else 0) -
          (K : ℝ)⁻¹ * (if r = j then (1 : ℝ) else 0) +
          (K : ℝ)⁻¹ * (K : ℝ)⁻¹ := fun r ↦ by
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  field_simp
  ring

/-- Positive semidefiniteness of the centering matrix `C_K` for `K ≥ 1`. -/
lemma centeringMatrix_posSemidef {K : ℕ} (hK : 1 ≤ K) :
    (centeringMatrix K).PosSemidef := by
  have hmul : centeringMatrix K = Matrix.conjTranspose (centeringMatrix K) * centeringMatrix K := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, centeringMatrix_transpose,
      centeringMatrix_mul_self hK]
  rw [hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self (centeringMatrix K)

/-- Conditional covariance matrix `(d / K) • (I_K - K⁻¹ 1 1ᵀ)` of multi-fold splits given `Y`. -/
@[expose] def multifoldCovMatrix (K : ℕ) (d : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (d / K) • centeringMatrix K

lemma multifoldCovMatrix_def (K : ℕ) (d : ℝ) :
    multifoldCovMatrix K d = (d / K) • centeringMatrix K := rfl

/-- Positive semidefiniteness of `multifoldCovMatrix K d` for `K ≥ 1` and `d ≥ 0`. -/
lemma multifoldCovMatrix_posSemidef {K : ℕ} (hK : 1 ≤ K) {d : ℝ} (hd : 0 ≤ d) :
    (multifoldCovMatrix K d).PosSemidef :=
  (centeringMatrix_posSemidef hK).smul (div_nonneg hd (Nat.cast_nonneg K))

/-- Centered residual vector `e = Y^{(1:K)} - (Y / K) 1`. -/
@[expose] def multifoldResidual {K : ℕ} (y : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  (centeringMatrix K).toEuclideanLin y

@[simp]
lemma multifoldResidual_apply {K : ℕ} (y : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    multifoldResidual y k = y k - multifoldSum y / K := by
  change ((centeringMatrix K).toEuclideanLin y) k = _
  simp [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

@[fun_prop]
lemma measurable_multifoldResidual {K : ℕ} : Measurable (multifoldResidual (K := K)) := by
  change Measurable fun y : EuclideanSpace ℝ (Fin K) ↦ (centeringMatrix K).toEuclideanLin y
  fun_prop

/-- Decomposition of `y` into its constant mean vector `(multifoldSum y / K) 1` and centered
residual `multifoldResidual y`. -/
lemma multifoldSum_div_add_multifoldResidual {K : ℕ} (y : EuclideanSpace ℝ (Fin K)) :
    (WithLp.toLp 2 fun _ : Fin K ↦ multifoldSum y / K) + multifoldResidual y = y := by
  ext k
  simp [multifoldResidual_apply]

/-- Product-measure representation of `multifoldThinningMeasure`. -/
theorem multifoldThinningMeasure_eq_map_pi (K : ℕ) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    multifoldThinningMeasure K θ d =
      (Measure.pi fun _ : Fin K ↦ gaussianReal (θ / K) (d / K).toNNReal).map
        (WithLp.toLp 2) := by
  let s : ℝ := Real.sqrt (d / K)
  let m₀ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun _ : Fin K ↦ θ / K
  have hdK : 0 ≤ d / K := div_nonneg hd (Nat.cast_nonneg K)
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K)) :=
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable
  have hmeas_map : multifoldThinningMeasure K θ d =
      (multivariateGaussian 0 (1 : Matrix (Fin K) (Fin K) ℝ)).map (fun z ↦ m₀ + s • z) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
      Matrix.PosSemidef.one m₀ s
    have hs2 : s ^ 2 = d / K := Real.sq_sqrt hdK
    simpa [multifoldThinningMeasure, m₀, hs2] using h.symm
  have hstd_map : (multivariateGaussian 0 (1 : Matrix (Fin K) (Fin K) ℝ)).map
      (fun z ↦ m₀ + s • z) =
      (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1).map
        ((fun z : EuclideanSpace ℝ (Fin K) ↦ m₀ + s • z) ∘ WithLp.toLp 2) := by
    rw [multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin K)),
      Measure.map_map (by fun_prop) hmeas_toLp]
    rfl
  let step : Fin K → ℝ → ℝ := fun _ x ↦ θ / K + s * x
  have hcomp : ((fun z : EuclideanSpace ℝ (Fin K) ↦ m₀ + s • z) ∘ WithLp.toLp 2) =
      (WithLp.toLp 2) ∘ fun (z : Fin K → ℝ) (k : Fin K) ↦ step k (z k) := by
    ext z k
    simp [m₀, step]
  have hstep_meas : ∀ k : Fin K, Measurable (step k) := fun _ ↦ by
    change Measurable fun x : ℝ ↦ θ / K + s * x
    fun_prop
  have hpi_map : (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1).map
      (fun (z : Fin K → ℝ) (k : Fin K) ↦ step k (z k)) =
      Measure.pi fun _ : Fin K ↦ gaussianReal (θ / K) (d / K).toNNReal := by
    rw [Measure.pi_map_pi fun k ↦ (hstep_meas k).aemeasurable]
    congr 1
    funext k
    change (gaussianReal 0 1).map (fun x : ℝ ↦ θ / K + s * x) = _
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hdK, NNReal.coe_one, mul_one,
      Real.coe_toNNReal _ hdK]
  have hpi_toLp : (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1).map
      ((WithLp.toLp 2) ∘ fun (z : Fin K → ℝ) (k : Fin K) ↦ step k (z k)) =
      (Measure.pi fun _ : Fin K ↦ gaussianReal (θ / K) (d / K).toNNReal).map
        (WithLp.toLp 2) := by
    rw [← Measure.map_map hmeas_toLp (by fun_prop), hpi_map]
  rw [hmeas_map, hstd_map, hcomp, hpi_toLp]

/-- Each fold `Y^{(k)}` has marginal Gaussian law `N(θ / K, d / K)`. -/
theorem hasLaw_multifoldFold (K : ℕ) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) (k : Fin K) :
    HasLaw (fun y : EuclideanSpace ℝ (Fin K) ↦ y k)
      (gaussianReal (θ / K) (d / K).toNNReal) (multifoldThinningMeasure K θ d) := by
  have hS : ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg hd (Nat.cast_nonneg K))
  have hid : HasLaw id (multifoldThinningMeasure K θ d) (multifoldThinningMeasure K θ d) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := (measurePreserving_eval_multivariateGaussian hS
    (μ := WithLp.toLp 2 fun _ : Fin K ↦ θ / K) (i := k)).fun_comp_hasLaw hid
  simpa [multifoldThinningMeasure] using h

/-- All `K` folds `Y^{(1)}, ..., Y^{(K)}` are mutually independent under
`multifoldThinningMeasure`. -/
theorem iIndepFun_multifoldFolds (K : ℕ) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    iIndepFun (fun (k : Fin K) (y : EuclideanSpace ℝ (Fin K)) ↦ y k)
      (multifoldThinningMeasure K θ d) := by
  rw [multifoldThinningMeasure_eq_map_pi K θ hd]
  let μ : Fin K → Measure ℝ := fun _ ↦ gaussianReal (θ / K) (d / K).toNNReal
  have hind : iIndepFun (fun (k : Fin K) (z : Fin K → ℝ) ↦ z k) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K)) :=
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable
  have hpre : WithLp.toLp 2 ⁻¹'
      (⋂ i ∈ S, (fun y : EuclideanSpace ℝ (Fin K) ↦ y i) ⁻¹' sets i) =
      ⋂ i ∈ S, (fun z : Fin K → ℝ ↦ z i) ⁻¹' sets i := by
    ext z
    simp
  have hmeas_iInter : MeasurableSet
      (⋂ i ∈ S, (fun y : EuclideanSpace ℝ (Fin K) ↦ y i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦
      (hsets i hi).preimage (EuclideanSpace.proj i).continuous.measurable
  rw [Measure.map_apply hmeas_toLp hmeas_iInter, hpre, hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hmeas_i : MeasurableSet ((fun y : EuclideanSpace ℝ (Fin K) ↦ y i) ⁻¹' sets i) :=
    (hsets i hi).preimage (EuclideanSpace.proj i).continuous.measurable
  rw [Measure.map_apply hmeas_toLp hmeas_i]
  rfl

/-- Marginal law of the fold sum `Y = ∑ k, Y^{(k)}` is `N(θ, d)` for `K ≥ 1`. -/
theorem hasLaw_multifoldSum {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    HasLaw (multifoldSum (K := K)) (gaussianReal θ d.toNNReal)
      (multifoldThinningMeasure K θ d) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS : ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg hd (Nat.cast_nonneg K))
  have hid : HasLaw id (multifoldThinningMeasure K θ d) (multifoldThinningMeasure K θ d) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := hasLaw_sum_mul_multivariateGaussian hS hid (fun _ : Fin K ↦ 1)
  have hfun : (fun y : EuclideanSpace ℝ (Fin K) ↦ ∑ i : Fin K, (1 : ℝ) * (id y) i) =
      multifoldSum := by
    ext y
    simp
  have hm : (∑ i : Fin K, (1 : ℝ) * (WithLp.toLp 2 fun _ : Fin K ↦ θ / K) i) = θ := by
    simp [mul_div_cancel₀ _ hK_ne]
  have hv : (∑ i : Fin K, ∑ j : Fin K,
      (1 : ℝ) * ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)) i j * 1) = d := by
    simp [Matrix.one_apply, mul_div_cancel₀ _ hK_ne]
  rw [hfun, hm, hv] at h
  exact h

/-- Marginal law of the leave-one-fold-out training sum `Y^{(-k)} = Y - Y^{(k)}` is
`N(((K - 1) / K) * θ, ((K - 1) / K) * d)` for `K ≥ 1`. -/
theorem hasLaw_multifoldTrain {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) (k : Fin K) :
    HasLaw (multifoldTrain k)
      (gaussianReal (((K : ℝ) - 1) / K * θ) (((K : ℝ) - 1) / K * d).toNNReal)
      (multifoldThinningMeasure K θ d) := by
  have hS : ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg hd (Nat.cast_nonneg K))
  have hid : HasLaw id (multifoldThinningMeasure K θ d) (multifoldThinningMeasure K θ d) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let w : Fin K → ℝ := fun j ↦ if j = k then 0 else 1
  have h := hasLaw_sum_mul_multivariateGaussian hS hid w
  have hcard : ((Finset.univ.erase k).card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
      Nat.cast_sub hK, Nat.cast_one]
  have hfun : (fun y : EuclideanSpace ℝ (Fin K) ↦ ∑ j : Fin K, w j * (id y) j) =
      multifoldTrain k := by
    ext y
    rw [multifoldTrain_eq_sum_erase]
    have hite : ∀ j : Fin K, w j * (id y) j = if j = k then 0 else y j := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp [w]
      · simp [w, hjk]
    simp_rw [hite, sum_ite_eq_zero]
  have hm : (∑ j : Fin K, w j * (WithLp.toLp 2 fun _ : Fin K ↦ θ / K) j) =
      ((K : ℝ) - 1) / K * θ := by
    have hite : ∀ j : Fin K, w j * (WithLp.toLp 2 fun _ : Fin K ↦ θ / K) j =
        if j = k then 0 else θ / K := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp [w]
      · simp [w, hjk]
    simp_rw [hite, sum_ite_eq_zero, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hv : (∑ i : Fin K, ∑ j : Fin K,
      w i * ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)) i j * w j) =
      ((K : ℝ) - 1) / K * d := by
    have hdiag : ∀ i : Fin K,
        (∑ j : Fin K, w i * ((d / K) * (if i = j then (1 : ℝ) else 0)) * w j) =
          if i = k then 0 else d / K := fun i ↦ by
      have hterm : ∀ j : Fin K,
          w i * ((d / K) * (if i = j then (1 : ℝ) else 0)) * w j =
            if i = j then w i * (d / K) * w i else 0 := fun j ↦ by
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hik : i = k
      · subst hik
        simp [w]
      · simp [w, hik]
    simp_rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hdiag,
      sum_ite_eq_zero, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  rw [hfun, hm, hv] at h
  exact h

/-- Marginal independence between the leave-one-fold-out training total `Y^{(-k)}` and held-out
fold `Y^{(k)}`. -/
theorem indepFun_multifoldTrain_fold (K : ℕ) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) (k : Fin K) :
    IndepFun (multifoldTrain k) (fun y : EuclideanSpace ℝ (Fin K) ↦ y k)
      (multifoldThinningMeasure K θ d) := by
  have hS : ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg hd (Nat.cast_nonneg K))
  have hid : HasLaw id (multifoldThinningMeasure K θ d) (multifoldThinningMeasure K θ d) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let A : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ j ↦ if j = k then 0 else 1
  let B : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ j ↦ if k = j then 1 else 0
  have hcross : A * ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)) * B.transpose = 0 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.of_apply, A, B, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk, Ne.symm hjk]
  have hind := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hid A B).mpr hcross
  have hA : multifoldTrain k = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
      (fun y : EuclideanSpace ℝ (Fin K) ↦ A.toEuclideanLin y) := by
    ext y
    rw [multifoldTrain_eq_sum_erase]
    simp only [Function.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, A]
    have hite : ∀ j : Fin K, (if j = k then (0 : ℝ) else 1) * y j = if j = k then 0 else y j :=
      fun j ↦ by
        by_cases hjk : j = k
        · subst hjk
          simp
        · simp [hjk]
    simp_rw [hite, sum_ite_eq_zero]
  have hB : (fun y : EuclideanSpace ℝ (Fin K) ↦ y k) =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
        (fun y : EuclideanSpace ℝ (Fin K) ↦ B.toEuclideanLin y) := by
    ext y
    simp [B, Matrix.mulVec, dotProduct]
  rw [hA, hB]
  exact hind.comp (by fun_prop) (by fun_prop)

/-- The centered residual vector `e = Y^{(1:K)} - (Y / K) 1` has degenerate centered multivariate
Gaussian law `N_K(0, (d / K) (I_K - K⁻¹ 1 1ᵀ))`. -/
theorem hasLaw_multifoldResidual {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    HasLaw (multifoldResidual (K := K)) (multivariateGaussian 0 (multifoldCovMatrix K d))
      (multifoldThinningMeasure K θ d) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS : ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg hd (Nat.cast_nonneg K))
  have haff := map_affine_multivariateGaussian
    (WithLp.toLp 2 fun _ : Fin K ↦ θ / K) hS (centeringMatrix K) 0
  have hmean :
      (centeringMatrix K).toEuclideanLin (WithLp.toLp 2 fun _ : Fin K ↦ θ / K) + 0 = 0 := by
    ext k
    simp [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    field_simp
    ring
  have hcov : centeringMatrix K * ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)) *
      (centeringMatrix K).transpose = multifoldCovMatrix K d := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, centeringMatrix_transpose,
      centeringMatrix_mul_self hK]
    rfl
  have hres_eq : (fun x : EuclideanSpace ℝ (Fin K) ↦ (centeringMatrix K).toEuclideanLin x + 0) =
      multifoldResidual := by
    ext x k
    simp [multifoldResidual]
  rw [hmean, hcov, hres_eq] at haff
  exact ⟨measurable_multifoldResidual.aemeasurable, haff⟩

/-- The fold sum `Y` and centered residual vector `e` are independent under
`multifoldThinningMeasure`. -/
theorem indepFun_multifoldSum_multifoldResidual {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    IndepFun (multifoldSum (K := K)) (multifoldResidual (K := K))
      (multifoldThinningMeasure K θ d) := by
  have hS : ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg hd (Nat.cast_nonneg K))
  have hid : HasLaw id (multifoldThinningMeasure K θ d) (multifoldThinningMeasure K θ d) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let A : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin K) (Fin K) ℝ := centeringMatrix K
  have hcross : A * ((d / K) • (1 : Matrix (Fin K) (Fin K) ℝ)) * B.transpose = 0 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.of_apply, A, B, centeringMatrix_apply, Matrix.zero_apply]
    have hdiag : ∀ j : Fin K,
        (∑ x : Fin K, 1 * ((d / K) * (if x = j then (1 : ℝ) else 0))) *
          ((if c = j then (1 : ℝ) else 0) - (K : ℝ)⁻¹) =
          (if c = j then d / K else 0) - (d / K) * (K : ℝ)⁻¹ := fun j ↦ by
      have hrow : (∑ x : Fin K, (1 : ℝ) * ((d / K) * (if x = j then (1 : ℝ) else 0))) = d / K := by
        have ht : ∀ x : Fin K, (1 : ℝ) * ((d / K) * (if x = j then (1 : ℝ) else 0)) =
            if j = x then d / K else 0 := fun x ↦ by
          by_cases hxj : x = j
          · subst hxj
            simp
          · simp [hxj, Ne.symm hxj]
        simp_rw [ht]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hrow]
      by_cases hcj : c = j
      · subst hcj
        simp
        ring
      · simp [hcj]
    simp_rw [hdiag]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  have hind := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hid A B).mpr hcross
  have hA : (multifoldSum (K := K)) = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
      (fun y : EuclideanSpace ℝ (Fin K) ↦ A.toEuclideanLin y) := by
    ext y
    simp [A, Matrix.mulVec, dotProduct]
  rw [hA]
  exact hind.comp (by fun_prop) measurable_id

/-- Regular conditional distribution of the `K` folds `(Y^{(1)}, ..., Y^{(K)})` given `Y = s` is
the degenerate multivariate Gaussian `N_K((s/K) 1, (d/K)(I_K - K⁻¹ 1 1ᵀ))`. -/
theorem condDistrib_multifoldFolds {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    condDistrib id (multifoldSum (K := K)) (multifoldThinningMeasure K θ d) =ᵐ[
        (multifoldThinningMeasure K θ d).map (multifoldSum (K := K))]
      fun s ↦ multivariateGaussian (WithLp.toLp 2 fun _ : Fin K ↦ s / K)
        (multifoldCovMatrix K d) := by
  let P := multifoldThinningMeasure K θ d
  let f : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun s e ↦ (WithLp.toLp 2 fun _ : Fin K ↦ s / K) + e
  have hf : Measurable (Function.uncurry f) := by
    change Measurable fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦
      (WithLp.toLp 2 fun _ : Fin K ↦ p.1 / K) + p.2
    fun_prop
  have hid_eq : (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) =
      fun y ↦ f (multifoldSum y) (multifoldResidual y) := by
    ext y k
    simp [f, multifoldResidual_apply]
  rw [hid_eq]
  have hcd := condDistrib_comp_of_indepFun measurable_multifoldSum measurable_multifoldResidual
    (indepFun_multifoldSum_multifoldResidual hK θ hd) hf
  filter_upwards [hcd] with s hs
  change (condDistrib (fun y ↦ f (multifoldSum y) (multifoldResidual y)) multifoldSum P) s = _
  rw [hs, (hasLaw_multifoldResidual hK θ hd).map_eq]
  have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
    (multifoldCovMatrix_posSemidef hK hd) (WithLp.toLp 2 fun _ : Fin K ↦ s / K) 1
  simpa [f] using haff

/-- Pairwise covariance between distinct centered fold residuals:
`Cov[e^{(k)}, e^{(j)}] = -d / K^2` for `k ≠ j`. -/
theorem covariance_multifoldResidual {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {k j : Fin K} (hkj : k ≠ j) :
    cov[fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y k,
        fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y j;
        multifoldThinningMeasure K θ d] = -d / (K : ℝ) ^ 2 := by
  let P := multifoldThinningMeasure K θ d
  have hres := hasLaw_multifoldResidual hK θ hd
  have hS := multifoldCovMatrix_posSemidef hK hd
  have hcov_map :
      cov[fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y k,
          fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y j; P] =
        cov[fun z : EuclideanSpace ℝ (Fin K) ↦ z k,
            fun z : EuclideanSpace ℝ (Fin K) ↦ z j;
            multivariateGaussian 0 (multifoldCovMatrix K d)] := by
    rw [← hres.map_eq,
      covariance_map (by fun_prop) (by fun_prop) measurable_multifoldResidual.aemeasurable]
    rfl
  rw [hcov_map, covariance_eval_multivariateGaussian hS k j]
  simp only [multifoldCovMatrix, Matrix.smul_apply, centeringMatrix_apply, smul_eq_mul, hkj,
    ↓reduceIte, zero_sub]
  ring

/-- Pairwise covariance between squares of distinct centered fold residuals:
`Cov[(e^{(k)})^2, (e^{(j)})^2] = 2 * d^2 / K^4` for `k ≠ j`. -/
theorem covariance_sq_multifoldResidual {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    {k j : Fin K} (hkj : k ≠ j) :
    cov[fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y k ^ 2,
        fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y j ^ 2;
        multifoldThinningMeasure K θ d] = 2 * d ^ 2 / (K : ℝ) ^ 4 := by
  have hres := hasLaw_multifoldResidual hK θ hd
  have hS := multifoldCovMatrix_posSemidef hK hd
  rw [covariance_sq_of_hasLaw_multivariateGaussian hS hres k j]
  simp only [multifoldCovMatrix, Matrix.smul_apply, centeringMatrix_apply, smul_eq_mul, hkj,
    ↓reduceIte, zero_sub]
  ring

end MultifoldThinning

/-! ### Part 3: Gaussian Data Fission and Equivalence with Half-Split Data Thinning -/

section GaussianDataFission

/-- Joint product probability measure `(y, e) ∼ N(θ, d) ⊗ N(0, d)` for Gaussian data fission. -/
@[expose] def dataFissionMeasure (θ d : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal θ d.toNNReal).prod (gaussianReal 0 d.toNNReal)

lemma dataFissionMeasure_def (θ d : ℝ) :
    dataFissionMeasure θ d = (gaussianReal θ d.toNNReal).prod (gaussianReal 0 d.toNNReal) := rfl

instance isProbabilityMeasure_dataFissionMeasure (θ d : ℝ) :
    IsProbabilityMeasure (dataFissionMeasure θ d) := by
  rw [dataFissionMeasure]
  infer_instance

/-- Perturbed training observation `Y^{DF,(1)} = y + e` under Gaussian data fission. -/
@[expose] def dataFissionTrain (p : ℝ × ℝ) : ℝ := p.1 + p.2

@[simp]
lemma dataFissionTrain_apply (p : ℝ × ℝ) : dataFissionTrain p = p.1 + p.2 := rfl

@[fun_prop]
lemma measurable_dataFissionTrain : Measurable dataFissionTrain := by
  change Measurable fun p : ℝ × ℝ ↦ p.1 + p.2
  fun_prop

/-- Original test observation `Y^{DF,(2)} = y` retained under Gaussian data fission. -/
@[expose] def dataFissionTest (p : ℝ × ℝ) : ℝ := p.1

@[simp]
lemma dataFissionTest_apply (p : ℝ × ℝ) : dataFissionTest p = p.1 := rfl

@[fun_prop]
lemma measurable_dataFissionTest : Measurable dataFissionTest := measurable_fst

/-- Invertible linear map `(u₁, u₂) ↦ ((1/2) u₁, u₂ - (1/2) u₁)` transforming Gaussian data
fission splits into `ε = 1/2` Gaussian data thinning splits. -/
@[expose] def fissionToThinning (u : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * u.1, u.2 - (1 / 2 : ℝ) * u.1)

@[simp]
lemma fissionToThinning_apply (u : ℝ × ℝ) :
    fissionToThinning u = ((1 / 2 : ℝ) * u.1, u.2 - (1 / 2 : ℝ) * u.1) := rfl

@[fun_prop]
lemma measurable_fissionToThinning : Measurable fissionToThinning := by
  change Measurable fun u : ℝ × ℝ ↦ ((1 / 2 : ℝ) * u.1, u.2 - (1 / 2 : ℝ) * u.1)
  fun_prop

private lemma hasLaw_dataFission_fst (θ d : ℝ) :
    HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal θ d.toNNReal) (dataFissionMeasure θ d) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    change ((gaussianReal θ d.toNNReal).prod (gaussianReal 0 d.toNNReal)).map Prod.fst = _
    rw [Measure.map_fst_prod]
    simp

private lemma hasLaw_dataFission_snd (θ d : ℝ) :
    HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal 0 d.toNNReal) (dataFissionMeasure θ d) where
  aemeasurable := measurable_snd.aemeasurable
  map_eq := by
    change ((gaussianReal θ d.toNNReal).prod (gaussianReal 0 d.toNNReal)).map Prod.snd = _
    rw [Measure.map_snd_prod]
    simp

/-- Marginal law of the data-fission test observation: `Y^{DF,(2)} ∼ N(θ, d)`. -/
theorem hasLaw_dataFissionTest (θ d : ℝ) :
    HasLaw dataFissionTest (gaussianReal θ d.toNNReal) (dataFissionMeasure θ d) :=
  hasLaw_dataFission_fst θ d

/-- Marginal law of the data-fission training observation: `Y^{DF,(1)} ∼ N(θ, 2 d)`. -/
theorem hasLaw_dataFissionTrain (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    HasLaw dataFissionTrain (gaussianReal θ (2 * d).toNNReal) (dataFissionMeasure θ d) where
  aemeasurable := measurable_dataFissionTrain.aemeasurable
  map_eq := by
    let P := dataFissionMeasure θ d
    have hind : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ p.2) P :=
      indepFun_prod₀ aemeasurable_id aemeasurable_id
    have hadd := hind.hasLaw_add (hasLaw_dataFission_fst θ d) (hasLaw_dataFission_snd θ d)
    rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
    change Measure.map ((fun p : ℝ × ℝ ↦ p.1) + fun p : ℝ × ℝ ↦ p.2) P = _
    rw [hadd.map_eq]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal d hd, Real.coe_toNNReal (2 * d) (by linarith)]
    ring

/-- Covariance between `Y^{DF,(1)} = y + e` and `Y^{DF,(2)} = y` is `d`. -/
theorem covariance_dataFission (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    cov[dataFissionTrain, dataFissionTest; dataFissionMeasure θ d] = d := by
  let P := dataFissionMeasure θ d
  have h1 := hasLaw_dataFission_fst θ d
  have h2 := hasLaw_dataFission_snd θ d
  have h1_mem : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 P :=
    h1.memLp (memLp_id_gaussianReal' (μ := θ) (v := d.toNNReal) 2 ENNReal.ofNat_ne_top)
  have h2_mem : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 P :=
    h2.memLp (memLp_id_gaussianReal' (μ := 0) (v := d.toNNReal) 2 ENNReal.ofNat_ne_top)
  have hind : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ p.2) P :=
    indepFun_prod₀ aemeasurable_id aemeasurable_id
  have hcov21 : cov[fun p : ℝ × ℝ ↦ p.2, fun p : ℝ × ℝ ↦ p.1; P] = 0 :=
    (covariance_comm _ _).trans (hind.covariance_eq_zero h1_mem h2_mem)
  have hvar1 : Var[fun p : ℝ × ℝ ↦ p.1; P] = d := by
    rw [h1.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal d hd]
  change cov[(fun p : ℝ × ℝ ↦ p.1) + (fun p : ℝ × ℝ ↦ p.2), fun p : ℝ × ℝ ↦ p.1; P] = d
  rw [covariance_add_left h1_mem h2_mem h1_mem, covariance_self h1_mem.aemeasurable,
    hvar1, hcov21, add_zero]

private lemma prod_gaussianReal_eq_map_stdGaussian (μ₁ v₁ μ₂ v₂ : ℝ)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    (gaussianReal μ₁ v₁.toNNReal).prod (gaussianReal μ₂ v₂.toNNReal) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (μ₁ + Real.sqrt v₁ * z 0, μ₂ + Real.sqrt v₂ * z 1)) := by
  let P := (gaussianReal μ₁ v₁.toNNReal).prod (gaussianReal μ₂ v₂.toNNReal)
  let f0 : ℝ → ℝ := fun x ↦ μ₁ + Real.sqrt v₁ * x
  let f1 : ℝ → ℝ := fun x ↦ μ₂ + Real.sqrt v₂ * x
  have hf0_meas : Measurable f0 := measurable_const.add (measurable_const.mul measurable_id)
  have hf1_meas : Measurable f1 := measurable_const.add (measurable_const.mul measurable_id)
  have hf0_map : (gaussianReal 0 1).map f0 = gaussianReal μ₁ v₁.toNNReal := by
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_mk, Real.sq_sqrt hv₁, Real.coe_toNNReal v₁ hv₁]
  have hf1_map : (gaussianReal 0 1).map f1 = gaussianReal μ₂ v₂.toNNReal := by
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_mk, Real.sq_sqrt hv₂, Real.coe_toNNReal v₂ hv₂]
  let g : Fin 2 → ℝ → ℝ := fun i ↦ if i = 0 then f0 else f1
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    fin_cases i
    · exact hf0_meas
    · exact hf1_meas
  let μ₂m : Fin 2 → Measure ℝ := fun i ↦ (gaussianReal 0 1).map (g i)
  have hpi_map : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (fun x i ↦ g i (x i)) =
      Measure.pi μ₂m :=
    Measure.pi_map_pi fun i ↦ (hg_meas i).aemeasurable
  have hpair_eq : (Measure.pi μ₂m).map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ) = P := by
    rw [(measurePreserving_piFinTwo μ₂m).map_eq]
    simp [μ₂m, g, hf0_map, hf1_map, P]
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
  have hmap_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (μ₁ + Real.sqrt v₁ * z 0, μ₂ + Real.sqrt v₂ * z 1)) :=
    (measurable_const.add (measurable_const.mul
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable)).prodMk
      (measurable_const.add (measurable_const.mul
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable))
  have hpi_meas : Measurable (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ g i (x i)) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (hg_meas i).comp (measurable_pi_apply i)
  change P = _
  rw [multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hmap_meas hmeas_toLp, ← hpair_eq, ← hpi_map,
    Measure.map_map (MeasurableEquiv.measurable _) hpi_meas]
  refine congrArg (fun h ↦ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map h) ?_
  ext x
  · simp [g, f0]
  · simp [g, f1]

/-- Regular conditional distribution of `Y^{DF,(2)} = y` given `Y^{DF,(1)} = y₁` under Gaussian
data fission: `Y^{DF,(2)} | Y^{DF,(1)} = y₁ ∼ N((y₁ + θ) / 2, d / 2)`. -/
theorem condDistrib_dataFission (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    condDistrib dataFissionTest dataFissionTrain (dataFissionMeasure θ d) =ᵐ[
        (dataFissionMeasure θ d).map dataFissionTrain]
      fun y₁ ↦ gaussianReal ((y₁ + θ) / 2) (d / 2).toNNReal := by
  let P := dataFissionMeasure θ d
  let V : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hV_meas : Measurable V := by
    change Measurable fun p : ℝ × ℝ ↦ p.1 - p.2
    fun_prop
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 fun i ↦ if i = 0 then dataFissionTrain p else V p
  have hφ_meas : Measurable φ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ θ
  let S : Matrix (Fin 2) (Fin 2) ℝ := (2 * d) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (by linarith)
  -- Step 1: Identify the joint law of `(Y^{DF,(1)}, V)` where `V = y - e`.
  have hφ_law : HasLaw φ (multivariateGaussian m S) P := by
    refine ⟨hφ_meas.aemeasurable, ?_⟩
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then Real.sqrt d else if j = 0 then Real.sqrt d else -Real.sqrt d
    have hL_aff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      Matrix.PosSemidef.one L m
    have hLmean : L.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) + m = m := by simp
    have hLcov : L * 1 * L.transpose = S := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [L, S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Real.sq_sqrt hd]
    rw [hLmean, hLcov] at hL_aff
    change Measure.map φ (dataFissionMeasure θ d) = _
    rw [dataFissionMeasure, prod_gaussianReal_eq_map_stdGaussian θ d 0 d hd hd,
      Measure.map_map hφ_meas (by fun_prop), ← hL_aff]
    refine congrArg (fun h ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map h) ?_
    ext z i
    fin_cases i <;>
      simp [φ, L, m, V, dataFissionTrain, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  -- Step 2: Deduce `Y^{DF,(1)} ⊥ V` and the marginal law `V ∼ N(θ, 2 d)`.
  have hind_UV : IndepFun dataFissionTrain V P := by
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
    have hcross : A * S * B.transpose = 0 := by
      ext r c
      fin_cases r
      fin_cases c
      simp [A, B, S, Matrix.mul_apply]
    have h := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hφ_law A B).mpr hcross
    have hA : dataFissionTrain = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
        (fun p ↦ A.toEuclideanLin (φ p)) := by
      ext p
      simp [A, φ, Matrix.mulVec, dotProduct]
    have hB : V = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
        (fun p ↦ B.toEuclideanLin (φ p)) := by
      ext p
      simp [B, φ, Matrix.mulVec, dotProduct]
    rw [hA, hB]
    exact h.comp (by fun_prop) (by fun_prop)
  have hV_law : P.map V = gaussianReal θ (2 * d).toNNReal := by
    have h := (measurePreserving_eval_multivariateGaussian
      hS (μ := m) (i := (1 : Fin 2))).fun_comp_hasLaw hφ_law
    have hV_eq : V = fun ω ↦ (φ ω) 1 := by
      ext p
      simp [φ]
    rw [hV_eq]
    simpa [m, S] using h.map_eq
  -- Step 3: Disintegrate `Y^{DF,(2)} = (Y^{DF,(1)} + V) / 2` given `Y^{DF,(1)}`.
  let g : ℝ → ℝ → ℝ := fun y₁ v ↦ (y₁ + v) / 2
  have hg : Measurable (Function.uncurry g) := by
    change Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2
    fun_prop
  have htest_eq : dataFissionTest = fun p ↦ g (dataFissionTrain p) (V p) := by
    ext p
    simp only [dataFissionTest_apply, g, dataFissionTrain_apply, V]
    ring
  rw [htest_eq]
  have hcd := condDistrib_comp_of_indepFun measurable_dataFissionTrain hV_meas hind_UV hg
  filter_upwards [hcd] with y₁ hy₁
  change (condDistrib (fun p ↦ g (dataFissionTrain p) (V p)) dataFissionTrain P) y₁ = _
  have haff : g y₁ = fun v : ℝ ↦ (y₁ / 2) + (1 / 2 : ℝ) * v := by
    ext v
    simp only [g]
    ring
  rw [hy₁, hV_law, haff, gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal (2 * d) (by linarith),
      Real.coe_toNNReal (d / 2) (by linarith)]
    ring

/-- The invertible linear transformation `fissionToThinning` carries the joint law of Gaussian
data fission `(Y^{DF,(1)}, Y^{DF,(2)})` identically onto the joint law of `ε = 1 / 2` Gaussian
data thinning `(Y^{(1)}, Y^{(2)})`. -/
theorem map_dataFission_eq_thinning_half (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ((dataFissionMeasure θ d).map fun p ↦ (dataFissionTrain p, dataFissionTest p)).map
        fissionToThinning =
      (thinningBaseMeasure θ d d (1 / 2)).map
        fun p ↦ (thinningTrain (1 / 2) p, thinningTest (1 / 2) p) := by
  -- Step 1: Embed `ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)` so multivariate affine closure applies.
  let ψ : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ WithLp.toLp 2 fun i ↦ if i = 0 then q.1 else q.2
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    ext
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
      simpa [ψ] using h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
      simpa [ψ] using h1
  have hψ_meas : Measurable ψ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  suffices h :
      (((dataFissionMeasure θ d).map fun p ↦ (dataFissionTrain p, dataFissionTest p)).map
        fissionToThinning).map ψ =
      ((thinningBaseMeasure θ d d (1 / 2)).map
        fun p ↦ (thinningTrain (1 / 2) p, thinningTest (1 / 2) p)).map ψ by
    ext s hs
    have hpre_L : ψ ⁻¹' (ψ '' s) = s := Set.preimage_image_eq s hψ_inj
    let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (MeasurableEquiv.piFinTwo fun _ ↦ ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    have hψ_eq : ψ = e := by
      ext q i
      fin_cases i <;> rfl
    have hmeas_im : MeasurableSet (ψ '' s) := by
      rw [hψ_eq]
      exact e.measurableEmbedding.measurableSet_image.mpr hs
    have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ (ψ '' s)) h
    rw [Measure.map_apply hψ_meas hmeas_im, Measure.map_apply hψ_meas hmeas_im, hpre_L] at heval
    exact heval
  -- Step 2: Show both pushforwards equal `N_2((θ/2) 1, (d/2) I_2)`.
  let mTarget : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ θ / 2
  let STarget : Matrix (Fin 2) (Fin 2) ℝ := (d / 2) • 1
  have hL_df :
      (((dataFissionMeasure θ d).map fun p ↦ (dataFissionTrain p, dataFissionTest p)).map
        fissionToThinning).map ψ = multivariateGaussian mTarget STarget := by
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then Real.sqrt d / 2 else if j = 0 then Real.sqrt d / 2 else -Real.sqrt d / 2
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      Matrix.PosSemidef.one L mTarget
    have hcov : L * 1 * L.transpose = STarget := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [L, STarget, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Real.sq_sqrt hd]
    rw [map_zero, zero_add, hcov] at haff
    rw [Measure.map_map hψ_meas measurable_fissionToThinning,
      Measure.map_map (hψ_meas.comp measurable_fissionToThinning) (by fun_prop),
      dataFissionMeasure, prod_gaussianReal_eq_map_stdGaussian θ d 0 d hd hd,
      Measure.map_map (by fun_prop) (by fun_prop), ← haff]
    refine congrArg (fun h ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map h) ?_
    ext z i
    fin_cases i <;>
      simp [ψ, L, mTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hR_th :
      ((thinningBaseMeasure θ d d (1 / 2)).map
        fun p ↦ (thinningTrain (1 / 2) p, thinningTest (1 / 2) p)).map ψ =
      multivariateGaussian mTarget STarget := by
    let vW : ℝ := (1 / 2 : ℝ) * (1 - 1 / 2) * d
    have hvW : 0 ≤ vW := by
      dsimp [vW]
      linarith
    have hth_eq : thinningBaseMeasure θ d d (1 / 2) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
          (fun z : EuclideanSpace ℝ (Fin 2) ↦
            (θ + Real.sqrt d * z 0, 0 + Real.sqrt vW * z 1)) :=
      prod_gaussianReal_eq_map_stdGaussian θ d 0 vW hd hvW
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.sqrt d / 2 else Real.sqrt vW)
        else (if j = 0 then Real.sqrt d / 2 else -Real.sqrt vW)
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      Matrix.PosSemidef.one L mTarget
    have hcov : L * 1 * L.transpose = STarget := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [L, STarget, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        rw [Real.sq_sqrt hd, Real.sq_sqrt hvW] <;> dsimp [vW] <;> ring
    rw [map_zero, zero_add, hcov] at haff
    rw [Measure.map_map hψ_meas (by fun_prop), hth_eq,
      Measure.map_map (hψ_meas.comp (by fun_prop)) (by fun_prop), ← haff]
    refine congrArg (fun h ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map h) ?_
    ext z i
    fin_cases i <;>
      simp [ψ, L, mTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hL_df, hR_th]

end GaussianDataFission

end ProbabilityTheory.DataThinning
