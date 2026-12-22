module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Chen–Goldstein–Shao Gaussian Hölder Inequality and Correlated Sub-Gaussian Concentration

Pure-formalization under standard Lean axioms of the Chen–Goldstein–Shao (2015) Gaussian Hölder
inequality for arbitrary
multivariate Gaussian laws `multivariateGaussian μ S` (`S.PosSemidef`, possibly singular), together
with PSD dominance criteria, correlated sub-Gaussian MGF and Hoeffding–Chernoff concentration
bounds, and `Fin 2` sharpness witnesses.

## Main declarations

- `Matrix.posSemidef_diagonal_sub_of_rowSum_le`, `Matrix.posSemidef_smul_one_sub_of_rowSum_le`,
  `Matrix.posSemidef_smul_one_sub_of_opNorm_le`,
  `Matrix.posSemidef_diagonal_mul_sub_of_rowSum_le`,
  `Matrix.posSemidef_diagonal_mul_sub_of_opNorm_le`: PSD dominance from row sums and `ℓ²` norm.
- `ProbabilityTheory.integrable_prod_of_multivariateGaussian`,
  `ProbabilityTheory.integral_prod_le_prod_rpow_of_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.integrable_prod_of_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.integral_prod_le_prod_rpow_of_multivariateGaussian`:
  Chen–Goldstein–Shao Gaussian Hölder integrability and inequality.
- `ProbabilityTheory.hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian`,
  `ProbabilityTheory.mgf_sum_sub_mean_le_of_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.mgf_sum_sub_mean_le_of_multivariateGaussian`,
  `ProbabilityTheory.measureReal_sum_sub_mean_ge_le_of_multivariateGaussian`,
  `ProbabilityTheory.measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian`,
  `ProbabilityTheory.measureReal_abs_sum_sub_mean_ge_le_of_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.measureReal_sum_sub_mean_ge_le_of_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sum_sub_mean_ge_le_of_multivariateGaussian`:
  correlated Gaussian Hoeffding–Chernoff MGF and empirical tail bounds.
- `ProbabilityTheory.exists_nontrivial_gaussian_holder_sharpness_witness`: independent and singular
  perfectly correlated `Fin 2` equality and failure witnesses.

## References

* Percy S. Zhai, Maggie Cheng, Wei Biao Wu, *Valid and Efficient Split Conformal Regression for
  Time Series*, arXiv:2609.33866 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Convolution ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal Topology
open scoped RealInnerProductSpace Matrix

/-! ### Positive-semidefinite dominance helpers -/

namespace Matrix

section PSDDominance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} {c : ℝ}

/-- **Gershgorin row-sum PSD dominance**: if `S : Matrix ι ι ℝ` is symmetric (`S.IsHermitian`) and
every row satisfies `∑ j, |S i j| ≤ d i`, then `Matrix.diagonal d - S` is positive semidefinite. -/
theorem posSemidef_diagonal_sub_of_rowSum_le (hS : S.IsHermitian) {d : ι → ℝ}
    (hd : ∀ i, ∑ j, |S i j| ≤ d i) : (Matrix.diagonal d - S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_diagonal_of_self_adjoint d (by ext; simp)).sub hS, fun v ↦ ?_⟩
  have hsym (i j : ι) : S j i = S i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.eq i) j
  rw [show star v ⬝ᵥ (Matrix.diagonal d - S) *ᵥ v =
      ∑ i, d i * v i ^ 2 - ∑ i, ∑ j, S i j * (v i * v j) by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diagonal_apply]; ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring, sub_nonneg]
  have hle1 : ∑ i, ∑ j, S i j * (v i * v j) ≤ ∑ i, ∑ j, |S i j| * ((v i ^ 2 + v j ^ 2) / 2) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      ((by rw [← abs_mul]; exact le_abs_self _ : S i j * (v i * v j) ≤ |S i j| * |v i * v j|).trans
        (mul_le_mul_of_nonneg_left (by
          rw [abs_mul]; nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)])
          (abs_nonneg _)))
  have hsplit : ∑ i, ∑ j, |S i j| * ((v i ^ 2 + v j ^ 2) / 2) =
      (∑ i, (∑ j, |S i j|) * v i ^ 2) / 2 + (∑ j, (∑ i, |S i j|) * v j ^ 2) / 2 := by
    simp_rw [show ∀ i j, |S i j| * ((v i ^ 2 + v j ^ 2) / 2) =
      |S i j| * v i ^ 2 / 2 + |S i j| * v j ^ 2 / 2 from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    congr 2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  have hsym_sum : ∑ j, (∑ i, |S i j|) * v j ^ 2 = ∑ i, (∑ j, |S i j|) * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (· * v i ^ 2) <|
      Finset.sum_congr rfl fun j _ ↦ by rw [hsym]
  have hbound : ∑ i, (∑ j, |S i j|) * v i ^ 2 ≤ ∑ i, d i * v i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  linarith

/-- Uniform row-sum PSD dominance: if `S.IsHermitian` and `∀ i, ∑ j, |S i j| ≤ c`, then
`(c • 1 - S).PosSemidef`. -/
theorem posSemidef_smul_one_sub_of_rowSum_le (hS : S.IsHermitian)
    (hc : ∀ i, ∑ j, |S i j| ≤ c) : (c • (1 : Matrix ι ι ℝ) - S).PosSemidef := by
  rw [← show Matrix.diagonal (fun _ : ι ↦ c) = c • (1 : Matrix ι ι ℝ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  exact posSemidef_diagonal_sub_of_rowSum_le hS hc

/-- **Operator-norm PSD dominance**: if `S : Matrix ι ι ℝ` is symmetric (`S.IsHermitian`) and
`‖S‖ ≤ c` (in the Euclidean `ℓ²` operator norm), then `(c • 1 - S).PosSemidef`. -/
theorem posSemidef_smul_one_sub_of_opNorm_le (hS : S.IsHermitian) (hc : ‖S‖ ≤ c) :
    (c • (1 : Matrix ι ι ℝ) - S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(by simp [Matrix.IsHermitian] : (c • (1 : Matrix ι ι ℝ)).IsHermitian).sub hS, fun v ↦ ?_⟩
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  rw [show star v ⬝ᵥ (c • (1 : Matrix ι ι ℝ) - S) *ᵥ v =
      c * ‖x‖ ^ 2 - ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq,
      show v ⬝ᵥ v = ∑ i, v i ^ 2 by simp [dotProduct, sq],
      show ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ = v ⬝ᵥ S *ᵥ v by
        simp [x, PiLp.inner_apply, dotProduct, mul_comm]], sub_nonneg]
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ ≤ ‖S‖ * ‖x‖ :=
    Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) S ▸ (Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm x
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans <|
    (mul_le_mul_of_nonneg_left hop (norm_nonneg x)).trans <|
      (by ring : ‖x‖ * (‖S‖ * ‖x‖) = ‖S‖ * ‖x‖ ^ 2).trans_le
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- Unit-diagonal correlation specialization of `posSemidef_diagonal_sub_of_rowSum_le`. -/
theorem posSemidef_diagonal_mul_sub_of_rowSum_le (hS : S.IsHermitian)
    (hdiag : ∀ i, S i i = 1) (hc : ∀ i, ∑ j, |S i j| ≤ c) :
    (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef := by
  simpa [hdiag] using posSemidef_diagonal_sub_of_rowSum_le hS hc

/-- Unit-diagonal correlation specialization of `posSemidef_smul_one_sub_of_opNorm_le`. -/
theorem posSemidef_diagonal_mul_sub_of_opNorm_le (hS : S.IsHermitian)
    (hdiag : ∀ i, S i i = 1) (hc : ‖S‖ ≤ c) :
    (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef := by
  rw [show Matrix.diagonal (fun i ↦ c * S i i) = c • (1 : Matrix ι ι ℝ) by
    ext i j; simp [hdiag, Matrix.diagonal_apply, Matrix.one_apply]]
  exact posSemidef_smul_one_sub_of_opNorm_le hS hc

end PSDDominance

end Matrix

/-! ### Heat-flow monotonicity for smooth strictly positive observables -/

namespace ProbabilityTheory

section HeatFlowHelpers

private lemma integral_coord_mul_eq_integral_deriv_pi_gaussianReal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F G : (ι → ℝ) → ℝ} {M B : ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_bdd : ∀ z, |F z| ≤ M) (hG_bdd : ∀ z, |G z| ≤ B) (k : ι)
    (hderiv : ∀ z s, HasDerivAt (fun u ↦ F (Function.update z k u)) (G (Function.update z k s)) s) :
    ∫ z, z k * F z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ z, G z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1; set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  have hmp : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 k q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) k
  have hupd_cont : Continuous (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 k q.2) :=
    continuous_fst.update k continuous_snd
  have hLHS_int : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * F (Function.update q.1 k q.2))
      (μ.prod γ) := (((integrable_abs_gaussianReal 0 1).comp_snd (μ := μ)).const_mul M).mono'
    (continuous_snd.mul (hF_cont.comp hupd_cont)).aestronglyMeasurable (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hF_bdd _) (abs_nonneg _))
  have hRHS_int : Integrable (fun q : (ι → ℝ) × ℝ ↦ G (Function.update q.1 k q.2)) (μ.prod γ) :=
    (integrable_const B).mono' (hG_cont.comp hupd_cont).aestronglyMeasurable
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hG_bdd _)
  have hmp_lhs : ∫ z, z k * F z ∂μ =
      ∫ q : (ι → ℝ) × ℝ, q.2 * F (Function.update q.1 k q.2) ∂(μ.prod γ) := by
    have hφ : Continuous (fun z : ι → ℝ ↦ z k * F z) := (continuous_apply k).mul hF_cont
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable]; simp
  have hmp_rhs : ∫ z, G z ∂μ = ∫ q : (ι → ℝ) × ℝ, G (Function.update q.1 k q.2) ∂(μ.prod γ) := by
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hG_cont.aestronglyMeasurable]
  rw [hmp_lhs, hmp_rhs, integral_prod _ hLHS_int, integral_prod _ hRHS_int]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  have hder_eq : deriv (fun s : ℝ ↦ F (Function.update z k s)) =
      fun t ↦ G (Function.update z k t) := funext fun t ↦ (hderiv z t).deriv
  have hslice_upd : Continuous (fun t : ℝ ↦ Function.update z k t) :=
    continuous_const.update k continuous_id
  rw [integral_mul_eq_integral_deriv_gaussianReal (fun s ↦ F (Function.update z k s))
    (fun t ↦ (hderiv z t).differentiableAt)
    (((integrable_abs_gaussianReal 0 1).const_mul M).mono'
      (continuous_id.mul (hF_cont.comp hslice_upd)).aestronglyMeasurable (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hF_bdd _) (abs_nonneg _)))
    (by rw [hder_eq]
        exact (integrable_const B).mono' (hG_cont.comp hslice_upd).aestronglyMeasurable
          (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hG_bdd _)), hder_eq]

private def heatFlow (v : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, h (x + Real.sqrt v * y) ∂gaussianReal 0 1
private lemma heatFlow_zero (h : ℝ → ℝ) (x : ℝ) : heatFlow 0 h x = h x := by simp [heatFlow]
private lemma integrable_heatFlow_arg {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (v x : ℝ) :
    Integrable (fun y ↦ h (x + Real.sqrt v * y)) (gaussianReal 0 1) :=
  Integrable.of_bound (hh.comp (by fun_prop)).aestronglyMeasurable M
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
private lemma le_heatFlow_of_le {h : ℝ → ℝ} {c M : ℝ} (hh : Continuous h) (hM : ∀ z, |h z| ≤ M)
    (hc : ∀ z, c ≤ h z) (v x : ℝ) : c ≤ heatFlow v h x :=
  (by simp : c = ∫ _y, c ∂gaussianReal 0 1).trans_le
    (integral_mono (integrable_const c) (integrable_heatFlow_arg hh hM v x) fun _ ↦ hc _)
private lemma abs_heatFlow_le {h : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (v x : ℝ) :
    |heatFlow v h x| ≤ M := by
  simpa [heatFlow, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun y ↦ h (x + Real.sqrt v * y))
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
private lemma continuous_heatFlow_uncurry {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) : Continuous (fun p : ℝ × ℝ ↦ heatFlow p.1 h p.2) :=
  continuous_of_dominated (bound := fun _ ↦ M)
    (fun _ ↦ (hh.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
    (integrable_const M) (.of_forall fun _ ↦ hh.comp (by fun_prop))
private lemma hasDerivAt_heatFlow_x {h : ℝ → ℝ} {M M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁) (v x : ℝ) :
    HasDerivAt (fun u ↦ heatFlow v h u) (heatFlow v (deriv h) x) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun u y ↦ h (u + Real.sqrt v * y)) (F' := fun u y ↦ deriv h (u + Real.sqrt v * y))
    (x₀ := x) (bound := fun _ ↦ M₁) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_heatFlow_arg hh.continuous hM v x)
    (((hh.continuous_deriv le_rfl).comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun _ _ _ ↦ by simpa [Real.norm_eq_abs] using hM₁ _) (integrable_const M₁)
    (.of_forall fun y u _ ↦ ((hh.differentiable one_ne_zero _).hasDerivAt.comp u
      ((hasDerivAt_id u).add_const (Real.sqrt v * y))).congr_deriv (mul_one _))).2

private lemma hasDerivAt_heatFlow_interp {h : ℝ → ℝ} {M M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁)
    (hh : ContDiff ℝ 2 h) (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁)
    (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) {v : ℝ} (hv : 0 ≤ v) (a : ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r ↦ heatFlow (r * v) h (Real.sqrt (1 - r) * a))
      ((v / 2) * heatFlow (s * v) (deriv (deriv h)) (Real.sqrt (1 - s) * a) -
        (1 / (2 * Real.sqrt (1 - s))) * a *
          heatFlow (s * v) (deriv h) (Real.sqrt (1 - s) * a)) s := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hX_d {r : ℝ} (hr : 0 < 1 - r) : HasDerivAt (fun w ↦ Real.sqrt (1 - w) * a)
      (-(1 / (2 * Real.sqrt (1 - r))) * a) r := by
    have h1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) r := (hasDerivAt_id r).const_sub (1 : ℝ)
    exact ((h1.sqrt hr.ne').mul_const a).congr_deriv (by ring)
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [show (fun r ↦ heatFlow (r * 0) h (Real.sqrt (1 - r) * a)) =
      fun r ↦ h (Real.sqrt (1 - r) * a) from funext fun r ↦ by simp [heatFlow]]
    refine ((hh1.differentiable one_ne_zero _).hasDerivAt.comp s (hX_d (sub_pos.mpr hs.2)))
      |>.congr_deriv ?_; simp [heatFlow]; ring
  let δ₁ : ℝ := s / 2; let δ₂ : ℝ := (1 + s) / 2
  have hδ₁ : 0 < δ₁ := half_pos hs.1; have hδ₂ : δ₂ < 1 := by dsimp [δ₂]; linarith [hs.2]
  let C₁ : ℝ := M₁ * (|a| / (2 * Real.sqrt (1 - δ₂)))
  let C₂ : ℝ := M₁ * (v / (2 * Real.sqrt (δ₁ * v)))
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun r y ↦ h (Real.sqrt (1 - r) * a + Real.sqrt (r * v) * y))
    (F' := fun r y ↦ deriv h (Real.sqrt (1 - r) * a + Real.sqrt (r * v) * y) *
      (-(1 / (2 * Real.sqrt (1 - r))) * a + v / (2 * Real.sqrt (r * v)) * y))
    (x₀ := s) (bound := fun y ↦ C₁ + C₂ * |y|) (s := Ioo δ₁ δ₂)
    (Ioo_mem_nhds (by dsimp [δ₁]; linarith [hs.1]) (by dsimp [δ₂]; linarith [hs.2]))
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_heatFlow_arg hh.continuous hM (s * v) (Real.sqrt (1 - s) * a))
    ((((hh1.continuous_deriv le_rfl).comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun y r hr ↦ by
      have hr1 : 0 < r := hδ₁.trans hr.1; have hr2 : 0 < 1 - r := sub_pos.mpr (hr.2.trans hδ₂)
      have h1δ2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
      have hsq1 : Real.sqrt (1 - δ₂) ≤ Real.sqrt (1 - r) := Real.sqrt_le_sqrt (by linarith [hr.2])
      have hsq2 : Real.sqrt (δ₁ * v) ≤ Real.sqrt (r * v) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hr.1.le hv_pos.le)
      have harg_le : |-(1 / (2 * Real.sqrt (1 - r))) * a + v / (2 * Real.sqrt (r * v)) * y| ≤
          |a| / (2 * Real.sqrt (1 - δ₂)) + v / (2 * Real.sqrt (δ₁ * v)) * |y| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_div, abs_one,
            abs_of_pos (by positivity : 0 < 2 * Real.sqrt (1 - r)), one_div_mul_eq_div]; gcongr
        · rw [abs_mul, abs_div, abs_of_pos hv_pos,
            abs_of_pos (by positivity : 0 < 2 * Real.sqrt (r * v))]; gcongr
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hM₁ _) harg_le (abs_nonneg _) hM₁_nn).trans_eq (by dsimp [C₁, C₂]; ring))
    ((integrable_const C₁).add ((integrable_abs_gaussianReal 0 1).const_mul C₂))
    (.of_forall fun y r hr ↦ by
      have h1 : HasDerivAt (fun w ↦ w * v) v r := by simpa using (hasDerivAt_id r).mul_const v
      have hR_r : HasDerivAt (fun w ↦ Real.sqrt (w * v) * y) (v / (2 * Real.sqrt (r * v)) * y) r :=
        ((h1.sqrt (mul_pos (hδ₁.trans hr.1) hv_pos).ne').mul_const y).congr_deriv (by ring)
      exact (hh1.differentiable one_ne_zero _).hasDerivAt.comp r
        ((hX_d (sub_pos.mpr (hr.2.trans hδ₂))).add hR_r))).2).congr_deriv ?_
  rw [show (fun y ↦ deriv h (Real.sqrt (1 - s) * a + Real.sqrt (s * v) * y) *
      (-(1 / (2 * Real.sqrt (1 - s))) * a + v / (2 * Real.sqrt (s * v)) * y)) =
      fun y ↦ (-(1 / (2 * Real.sqrt (1 - s))) * a) *
        deriv h (Real.sqrt (1 - s) * a + Real.sqrt (s * v) * y) + (v / (2 * Real.sqrt (s * v))) *
          (y * deriv h (Real.sqrt (1 - s) * a + Real.sqrt (s * v) * y)) from
      funext fun _ ↦ by ring,
    integral_add ((integrable_heatFlow_arg (hh1.continuous_deriv le_rfl) hM₁ (s * v) _).const_mul _)
      ((((integrable_abs_gaussianReal 0 1).const_mul M₁).mono' (by fun_prop) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _))).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_mul_comp_affine_gaussianReal (hh.deriv' (n := 1)) hM₁ hM₂]
  have hsv_ne : Real.sqrt (s * v) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hs.1 hv_pos)).ne'
  simp only [heatFlow]; field_simp [hsv_ne]; ring

private lemma heatFlow_zero_eq_integral_gaussianReal {h : ℝ → ℝ} (hh : Continuous h)
    {s : ℝ} (hs : 0 ≤ s) : heatFlow s h 0 = ∫ y, h y ∂gaussianReal 0 s.toNNReal := by
  have hmap : (gaussianReal 0 1).map (fun y ↦ Real.sqrt s * y) = gaussianReal 0 s.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; apply NNReal.eq; simp [Real.sq_sqrt hs, Real.coe_toNNReal s hs]
  rw [heatFlow, ← hmap, integral_map (by fun_prop) hh.aestronglyMeasurable]; simp

private lemma hasDerivAt_finset_prod_div {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) (hne : ∀ i ∈ s, f i x ≠ 0) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) ((∏ i ∈ s, f i x) * ∑ i ∈ s, f' i / f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a t ha ih =>
    rw [show (fun r ↦ ∏ i ∈ insert a t, f i r) = fun r ↦ f a r * ∏ i ∈ t, f i r from
      funext fun _ ↦ Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a t)).mul (ih
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)))).congr_deriv
      (by field_simp [hne a (Finset.mem_insert_self a t)])

private lemma integral_multivariateGaussian_zero_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {F : (ι → ℝ) → ℝ} (hF : Continuous F) :
    ∫ x, F (fun i ↦ x i) ∂(multivariateGaussian 0 S) =
      ∫ z, F ((CFC.sqrt S) *ᵥ z) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  let G : EuclideanSpace ℝ ι → ℝ := fun x ↦ F (fun i ↦ x i)
  have hG : Continuous G := hF.comp (continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous)
  change ∫ x, G x ∂_ = _
  rw [integral_map (by fun_prop) hG.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [G, Function.comp_apply]; simp

private structure SmoothHeatData (ι : Type*) [Fintype ι] [DecidableEq ι] where
  (S A : Matrix ι ι ℝ) (p : ι → ℝ) (h : ι → ℝ → ℝ) (ε M M₁ M₂ : ℝ)
  (hS : S.PosSemidef) (hA_entry : ∀ i j, ∑ k, A i k * A j k = S i j) (hp : ∀ i, 0 < p i)
  (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
  (hε : 0 < ε) (hM_pos : 0 < M) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
  (hh : ∀ i, ContDiff ℝ 2 (h i)) (hlow : ∀ i z, ε ≤ h i z) (hM : ∀ i z, |h i z| ≤ M)
  (hM₁ : ∀ i z, |deriv (h i) z| ≤ M₁) (hM₂ : ∀ i z, |deriv (deriv (h i)) z| ≤ M₂)

namespace SmoothHeatData
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private def X (D : SmoothHeatData ι) (t : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (1 - t) * (D.A *ᵥ z) i
private def u (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : ℝ :=
  heatFlow (t * D.S i i) (D.h i) (D.X t z i)
private def u₁ (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : ℝ :=
  heatFlow (t * D.S i i) (deriv (D.h i)) (D.X t z i)
private def u₂ (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : ℝ :=
  heatFlow (t * D.S i i) (deriv (deriv (D.h i))) (D.X t z i)
private def Ψ (D : SmoothHeatData ι) (t : ℝ) (z : ι → ℝ) : ℝ := ∏ i, (D.u i t z) ^ (1 / D.p i)
private def w (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : ℝ :=
  D.u₁ i t z / (D.p i * D.u i t z)
private def BΨ (D : SmoothHeatData ι) : ℝ := ∏ i : ι, D.M ^ (1 / D.p i)
private def Ψ' (D : SmoothHeatData ι) (s : ℝ) (z : ι → ℝ) : ℝ := D.Ψ s z * ∑ i,
  ((D.S i i / (2 * D.p i)) * (D.u₂ i s z / D.u i s z) -
    (1 / (2 * Real.sqrt (1 - s))) * (D.A *ᵥ z) i * D.w i s z)
private def ibpIntegrand (D : SmoothHeatData ι) (t : ℝ) (i k : ι) (z : ι → ℝ) : ℝ :=
  D.Ψ t z * ((D.A i k / D.p i) * (D.u₂ i t z / D.u i t z) -
    D.p i * D.A i k * (D.w i t z) ^ 2 + ∑ j, D.A j k * D.w j t z * D.w i t z)
private lemma u_low (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : D.ε ≤ D.u i t z :=
  le_heatFlow_of_le (D.hh i).continuous (D.hM i) (D.hlow i) _ _
private lemma u_pos (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : 0 < D.u i t z :=
  D.hε.trans_le (D.u_low i t z)
private lemma u_abs (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : |D.u i t z| ≤ D.M :=
  abs_heatFlow_le (D.hM i) _ _
private lemma u₁_abs (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : |D.u₁ i t z| ≤ D.M₁ :=
  abs_heatFlow_le (D.hM₁ i) _ _
private lemma u₂_abs (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) : |D.u₂ i t z| ≤ D.M₂ :=
  abs_heatFlow_le (D.hM₂ i) _ _
private lemma BΨ_pos (D : SmoothHeatData ι) : 0 < D.BΨ :=
  Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos D.hM_pos _
private lemma Ψ_pos (D : SmoothHeatData ι) (t : ℝ) (z : ι → ℝ) : 0 < D.Ψ t z :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (D.u_pos i t z) _
private lemma Ψ_le (D : SmoothHeatData ι) (t : ℝ) (z : ι → ℝ) : |D.Ψ t z| ≤ D.BΨ := by
  rw [abs_of_pos (D.Ψ_pos t z)]
  exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos (D.u_pos i t z) _).le) fun i _ ↦
    Real.rpow_le_rpow (D.u_pos i t z).le ((le_abs_self _).trans (D.u_abs i t z))
      (div_nonneg zero_le_one (D.hp i).le)
private lemma w_bdd (D : SmoothHeatData ι) (i : ι) (t : ℝ) (z : ι → ℝ) :
    |D.w i t z| ≤ D.M₁ / (D.p i * D.ε) := by
  dsimp [w]; rw [abs_div, abs_mul, abs_of_pos (D.hp i), abs_of_pos (D.u_pos i t z)]
  exact div_le_div₀ D.hM₁_nn (D.u₁_abs i t z) (mul_pos (D.hp i) D.hε)
    (mul_le_mul_of_nonneg_left (D.u_low i t z) (D.hp i).le)
private lemma continuous_Az (D : SmoothHeatData ι) (i : ι) :
    Continuous (fun z : ι → ℝ ↦ (D.A *ᵥ z) i) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)
private lemma continuous_u (D : SmoothHeatData ι) (i : ι) (t : ℝ) : Continuous (D.u i t) :=
  (continuous_heatFlow_uncurry (D.hh i).continuous (D.hM i)).comp
    (continuous_const.prodMk (continuous_const.mul (D.continuous_Az i)))
private lemma continuous_u₁ (D : SmoothHeatData ι) (i : ι) (t : ℝ) : Continuous (D.u₁ i t) :=
  (continuous_heatFlow_uncurry (((D.hh i).of_le one_le_two).continuous_deriv le_rfl)
    (D.hM₁ i)).comp (continuous_const.prodMk (continuous_const.mul (D.continuous_Az i)))
private lemma continuous_u₂ (D : SmoothHeatData ι) (i : ι) (t : ℝ) : Continuous (D.u₂ i t) :=
  (continuous_heatFlow_uncurry (((D.hh i).deriv' (n := 1)).continuous_deriv le_rfl)
    (D.hM₂ i)).comp (continuous_const.prodMk (continuous_const.mul (D.continuous_Az i)))
private lemma continuous_Ψ (D : SmoothHeatData ι) (t : ℝ) : Continuous (D.Ψ t) :=
  continuous_finsetProd _ fun i _ ↦
    Continuous.rpow (D.continuous_u i t) continuous_const fun z ↦ Or.inl (D.u_pos i t z).ne'
private lemma continuous_w (D : SmoothHeatData ι) (i : ι) (t : ℝ) : Continuous (D.w i t) :=
  (D.continuous_u₁ i t).div (continuous_const.mul (D.continuous_u i t))
    fun z ↦ mul_ne_zero (D.hp i).ne' (D.u_pos i t z).ne'
private lemma continuous_ibpIntegrand (D : SmoothHeatData ι) (t : ℝ) (i k : ι) :
    Continuous (D.ibpIntegrand t i k) :=
  (D.continuous_Ψ t).mul (((continuous_const.mul ((D.continuous_u₂ i t).div (D.continuous_u i t)
      fun z ↦ (D.u_pos i t z).ne')).sub (continuous_const.mul ((D.continuous_w i t).pow 2))).add
    (continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (D.continuous_w j t)).mul
      (D.continuous_w i t)))
private lemma abs_ibpIntegrand_le (D : SmoothHeatData ι) (t : ℝ) (i k : ι) (z : ι → ℝ) :
    |D.ibpIntegrand t i k z| ≤ D.BΨ * (|D.A i k| / D.p i * (D.M₂ / D.ε) +
      D.p i * |D.A i k| * (D.M₁ / (D.p i * D.ε)) ^ 2 +
      ∑ j, |D.A j k| * (D.M₁ / (D.p j * D.ε)) * (D.M₁ / (D.p i * D.ε))) := by
  dsimp only [ibpIntegrand]; rw [abs_mul]
  refine mul_le_mul (D.Ψ_le t z) ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ?_ ?_)) ?_)) (abs_nonneg _) D.BΨ_pos.le
  · rw [abs_mul, abs_div, abs_of_pos (D.hp i), abs_div, abs_of_pos (D.u_pos i t z)]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ D.hM₂_nn (D.u₂_abs i t z) D.hε (D.u_low i t z))
      (div_nonneg (abs_nonneg _) (D.hp i).le)
  · rw [abs_mul, abs_mul, abs_of_pos (D.hp i), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (D.w_bdd i t z) 2)
      (mul_nonneg (D.hp i).le (abs_nonneg _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (D.w_bdd j t z) (abs_nonneg _)) (D.w_bdd i t z)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg D.hM₁_nn (mul_pos (D.hp j) D.hε).le))

private lemma ibp_coord (D : SmoothHeatData ι) (t : ℝ) (i k : ι) :
    ∫ z, z k * (D.Ψ t z * D.w i t z) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Real.sqrt (1 - t) *
        ∫ z, D.ibpIntegrand t i k z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let F : (ι → ℝ) → ℝ := fun z ↦ D.Ψ t z * D.w i t z
  let G : (ι → ℝ) → ℝ := fun z ↦ Real.sqrt (1 - t) * D.ibpIntegrand t i k z
  have hF_bdd (z : ι → ℝ) : |F z| ≤ D.BΨ * (D.M₁ / (D.p i * D.ε)) := by
    rw [abs_mul]; exact mul_le_mul (D.Ψ_le t z) (D.w_bdd i t z) (abs_nonneg _) D.BΨ_pos.le
  have hG_bdd (z : ι → ℝ) : |G z| ≤ Real.sqrt (1 - t) *
      (D.BΨ * (|D.A i k| / D.p i * (D.M₂ / D.ε) + D.p i * |D.A i k| * (D.M₁ / (D.p i * D.ε)) ^ 2 +
        ∑ j, |D.A j k| * (D.M₁ / (D.p j * D.ε)) * (D.M₁ / (D.p i * D.ε)))) := by
    dsimp only [G]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (D.abs_ibpIntegrand_le t i k z) (Real.sqrt_nonneg _)
  have hderiv (z : ι → ℝ) (s : ℝ) :
      HasDerivAt (fun r ↦ F (Function.update z k r)) (G (Function.update z k s)) s := by
    let z' : ι → ℝ := Function.update z k s
    have hX_dk (j : ι) : HasDerivAt (fun r ↦ D.X t (Function.update z k r) j)
        (Real.sqrt (1 - t) * D.A j k) s := by
      rw [show (fun r ↦ D.X t (Function.update z k r) j) = fun r ↦ Real.sqrt (1 - t) *
          (D.A j k * r + ∑ m ∈ Finset.univ.erase k, D.A j m * z m) from funext fun r ↦ by
        dsimp only [X]; congr 1; simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
        congr 1; exact Finset.sum_congr rfl fun m hm ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]]
      exact ((((hasDerivAt_id s).const_mul (D.A j k)).add_const _).const_mul
        (Real.sqrt (1 - t))).congr_deriv (by ring)
    have hu_dk (j : ι) : HasDerivAt (fun r ↦ D.u j t (Function.update z k r))
        (Real.sqrt (1 - t) * D.A j k * D.u₁ j t z') s :=
      ((hasDerivAt_heatFlow_x ((D.hh j).of_le one_le_two) (D.hM j) (D.hM₁ j)
        (t * D.S j j) (D.X t z' j)).comp s (hX_dk j)).congr_deriv (by dsimp only [u₁]; ring)
    have hu₁_dk : HasDerivAt (fun r ↦ D.u₁ i t (Function.update z k r))
        (Real.sqrt (1 - t) * D.A i k * D.u₂ i t z') s :=
      ((hasDerivAt_heatFlow_x ((D.hh i).deriv' (n := 1)) (D.hM₁ i) (D.hM₂ i)
        (t * D.S i i) (D.X t z' i)).comp s (hX_dk i)).congr_deriv (by dsimp only [u₂]; ring)
    have hΨ_dk : HasDerivAt (fun r ↦ D.Ψ t (Function.update z k r))
        (Real.sqrt (1 - t) * D.Ψ t z' * ∑ j, D.A j k * D.w j t z') s := by
      refine (hasDerivAt_finset_prod_div
        (fun j _ ↦ (hu_dk j).rpow_const (Or.inl (D.u_pos j t z').ne'))
        (fun j _ ↦ (Real.rpow_pos_of_pos (D.u_pos j t z') _).ne')).congr_deriv ?_
      change D.Ψ t z' * ∑ j, ((Real.sqrt (1 - t) * D.A j k * D.u₁ j t z') * (1 / D.p j) *
          (D.u j t z') ^ (1 / D.p j - 1)) / (D.u j t z') ^ (1 / D.p j) =
        Real.sqrt (1 - t) * D.Ψ t z' * ∑ j, D.A j k * D.w j t z'
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrpow : (D.u j t z') ^ (1 / D.p j - 1) / (D.u j t z') ^ (1 / D.p j) =
          (D.u j t z')⁻¹ := by
        rw [← Real.rpow_sub (D.u_pos j t z'), sub_sub_cancel_left, Real.rpow_neg_one]
      calc D.Ψ t z' * (((Real.sqrt (1 - t) * D.A j k * D.u₁ j t z') * (1 / D.p j) *
              (D.u j t z') ^ (1 / D.p j - 1)) / (D.u j t z') ^ (1 / D.p j))
          = D.Ψ t z' * ((1 / D.p j) * ((D.u j t z') ^ (1 / D.p j - 1) /
              (D.u j t z') ^ (1 / D.p j)) * (Real.sqrt (1 - t) * D.A j k * D.u₁ j t z')) := by ring
        _ = Real.sqrt (1 - t) * (D.Ψ t z' * (D.A j k * D.w j t z')) := by
              rw [hrpow]; dsimp only [w]; field_simp [(D.u_pos j t z').ne', (D.hp j).ne']
    have hw_dk : HasDerivAt (fun r ↦ D.w i t (Function.update z k r))
        (Real.sqrt (1 - t) * ((D.A i k / D.p i) * (D.u₂ i t z' / D.u i t z') -
          D.p i * D.A i k * (D.w i t z') ^ 2)) s := by
      refine (hu₁_dk.div ((hu_dk i).const_mul (D.p i))
        (mul_ne_zero (D.hp i).ne' (D.u_pos i t z').ne')).congr_deriv ?_
      change (Real.sqrt (1 - t) * D.A i k * D.u₂ i t z' * (D.p i * D.u i t z') -
          D.u₁ i t z' * (D.p i * (Real.sqrt (1 - t) * D.A i k * D.u₁ i t z'))) /
          (D.p i * D.u i t z') ^ 2 =
        Real.sqrt (1 - t) * (D.A i k / D.p i * (D.u₂ i t z' / D.u i t z') -
          D.p i * D.A i k * (D.u₁ i t z' / (D.p i * D.u i t z')) ^ 2)
      field_simp [(D.u_pos i t z').ne', (D.hp i).ne']
    refine (hΨ_dk.mul hw_dk).congr_deriv ?_
    change (Real.sqrt (1 - t) * D.Ψ t z' * ∑ j, D.A j k * D.w j t z') * D.w i t z' +
        D.Ψ t z' * (Real.sqrt (1 - t) *
          (D.A i k / D.p i * (D.u₂ i t z' / D.u i t z') - D.p i * D.A i k * (D.w i t z') ^ 2)) =
      Real.sqrt (1 - t) * D.ibpIntegrand t i k z'
    dsimp only [ibpIntegrand]; rw [mul_assoc (Real.sqrt (1 - t) * D.Ψ t z'), Finset.sum_mul]; ring
  have hF_cont : Continuous F := (D.continuous_Ψ t).mul (D.continuous_w i t)
  have hG_cont : Continuous G := continuous_const.mul (D.continuous_ibpIntegrand t i k)
  simpa only [F, G, integral_const_mul] using
    integral_coord_mul_eq_integral_deriv_pi_gaussianReal hF_cont hG_cont hF_bdd hG_bdd k hderiv

private lemma hasDerivAt_Φ (D : SmoothHeatData ι) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r ↦ ∫ z, D.Ψ r z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1))
      (∫ z, D.Ψ' t z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) t := by
  let μπ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hΨ_deriv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (z : ι → ℝ) :
      HasDerivAt (fun r ↦ D.Ψ r z) (D.Ψ' s z) s := by
    refine (hasDerivAt_finset_prod_div (fun i _ ↦
        (hasDerivAt_heatFlow_interp D.hM₁_nn (D.hh i) (D.hM i) (D.hM₁ i) (D.hM₂ i)
          (D.hS.diag_nonneg (i := i)) ((D.A *ᵥ z) i) hs).rpow_const
          (Or.inl (D.u_pos i s z).ne'))
      (fun i _ ↦ (Real.rpow_pos_of_pos (D.u_pos i s z) _).ne')).congr_deriv ?_
    change D.Ψ s z * ∑ i, (((D.S i i / 2) * D.u₂ i s z -
        (1 / (2 * Real.sqrt (1 - s))) * (D.A *ᵥ z) i * D.u₁ i s z) * (1 / D.p i) *
        (D.u i s z) ^ (1 / D.p i - 1)) / (D.u i s z) ^ (1 / D.p i) = D.Ψ' s z
    dsimp only [Ψ', w]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrpow : (D.u i s z) ^ (1 / D.p i - 1) / (D.u i s z) ^ (1 / D.p i) = (D.u i s z)⁻¹ := by
      rw [← Real.rpow_sub (D.u_pos i s z), sub_sub_cancel_left, Real.rpow_neg_one]
    calc _ = (1 / D.p i) * ((D.u i s z) ^ (1 / D.p i - 1) / (D.u i s z) ^ (1 / D.p i)) *
            ((D.S i i / 2) * D.u₂ i s z -
              (1 / (2 * Real.sqrt (1 - s))) * (D.A *ᵥ z) i * D.u₁ i s z) := by ring
      _ = D.S i i / (2 * D.p i) * (D.u₂ i s z / D.u i s z) -
            1 / (2 * Real.sqrt (1 - s)) * (D.A *ᵥ z) i * (D.u₁ i s z / (D.p i * D.u i s z)) := by
          rw [hrpow]; field_simp [(D.u_pos i s z).ne', (D.hp i).ne']
  have hΨ'_cont : Continuous (D.Ψ' t) :=
    (D.continuous_Ψ t).mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_const.mul ((D.continuous_u₂ i t).div (D.continuous_u i t)
        fun z ↦ (D.u_pos i t z).ne')).sub
        ((continuous_const.mul (D.continuous_Az i)).mul (D.continuous_w i t)))
  let δ₁ : ℝ := t / 2; let δ₂ : ℝ := (1 + t) / 2
  have hδ₁ : 0 < δ₁ := half_pos ht.1; have hδ₂ : δ₂ < 1 := by dsimp [δ₂]; linarith [ht.2]
  let K₀ : ℝ := D.BΨ * ∑ i, (D.S i i / (2 * D.p i) * (D.M₂ / D.ε))
  let K₁ : ι → ℝ := fun k ↦
    D.BΨ * ∑ i, (|D.A i k| / (2 * Real.sqrt (1 - δ₂)) * (D.M₁ / (D.p i * D.ε)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μπ) (F := D.Ψ) (F' := D.Ψ')
    (x₀ := t) (bound := fun z ↦ K₀ + ∑ k, K₁ k * |z k|) (s := Ioo δ₁ δ₂)
    (Ioo_mem_nhds (by dsimp [δ₁]; linarith [ht.1]) (by dsimp [δ₂]; linarith [ht.2]))
    (.of_forall fun r ↦ (D.continuous_Ψ r).aestronglyMeasurable)
    (Integrable.of_bound (D.continuous_Ψ t).aestronglyMeasurable D.BΨ
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using D.Ψ_le t z))
    hΨ'_cont.aestronglyMeasurable
    (.of_forall fun z s hs ↦ by
      have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans hδ₂)
      have h1δ2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
      have hsq : Real.sqrt (1 - δ₂) ≤ Real.sqrt (1 - s) := Real.sqrt_le_sqrt (by linarith [hs.2])
      rw [Real.norm_eq_abs]; dsimp only [Ψ']; rw [abs_mul]
      have hsum_le : |∑ i, (D.S i i / (2 * D.p i) * (D.u₂ i s z / D.u i s z) -
          1 / (2 * Real.sqrt (1 - s)) * (D.A *ᵥ z) i * D.w i s z)| ≤
          ∑ i, (D.S i i / (2 * D.p i) * (D.M₂ / D.ε)) +
            ∑ i, ∑ k, |D.A i k| / (2 * Real.sqrt (1 - δ₂)) * (D.M₁ / (D.p i * D.ε)) * |z k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          (abs_sub _ _).trans (add_le_add ?_ ?_)).trans_eq Finset.sum_add_distrib)
        · rw [abs_mul, abs_div, abs_of_nonneg (D.hS.diag_nonneg (i := i)),
            abs_of_pos (mul_pos zero_lt_two (D.hp i)), abs_div, abs_of_pos (D.u_pos i s z)]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ D.hM₂_nn (D.u₂_abs i s z) D.hε (D.u_low i s z))
            (div_nonneg (D.hS.diag_nonneg (i := i)) (mul_pos zero_lt_two (D.hp i)).le)
        · rw [abs_mul, abs_mul, abs_div, abs_one,
            abs_of_pos (by positivity : 0 < 2 * Real.sqrt (1 - s))]
          have hAz : |(D.A *ᵥ z) i| ≤ ∑ k, |D.A i k| * |z k| := by
            simpa [Matrix.mulVec, dotProduct, abs_mul] using
              Finset.abs_sum_le_sum_abs (fun k ↦ D.A i k * z k) Finset.univ
          calc 1 / (2 * Real.sqrt (1 - s)) * |(D.A *ᵥ z) i| * |D.w i s z|
              ≤ 1 / (2 * Real.sqrt (1 - δ₂)) * (∑ k, |D.A i k| * |z k|) *
                  (D.M₁ / (D.p i * D.ε)) := by gcongr; exact D.w_bdd i s z
            _ = ∑ k, |D.A i k| / (2 * Real.sqrt (1 - δ₂)) * (D.M₁ / (D.p i * D.ε)) * |z k| := by
                rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      refine (mul_le_mul (D.Ψ_le s z) hsum_le (abs_nonneg _) D.BΨ_pos.le).trans_eq ?_
      rw [mul_add, Finset.sum_comm]; congr 1; dsimp only [K₁]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    ((integrable_const K₀).add (integrable_finsetSum _ fun k _ ↦
      ((measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) k)
        |>.integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)).const_mul (K₁ k)))
    (.of_forall fun z s hs ↦ hΨ_deriv ⟨hδ₁.trans hs.1, hs.2.trans hδ₂⟩ z)).2

private lemma integral_Ψ'_nonneg (D : SmoothHeatData ι) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ ∫ z, D.Ψ' t z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μπ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hint_first_s : Integrable (fun z ↦ ∑ i, D.Ψ t z *
      ((D.S i i / (2 * D.p i)) * (D.u₂ i t z / D.u i t z))) μπ :=
    integrable_finsetSum _ fun i _ ↦ Integrable.of_bound ((D.continuous_Ψ t).mul
      (continuous_const.mul ((D.continuous_u₂ i t).div (D.continuous_u i t)
        fun z ↦ (D.u_pos i t z).ne'))).aestronglyMeasurable
      (D.BΨ * (D.S i i / (2 * D.p i) * (D.M₂ / D.ε))) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg D.hS.diag_nonneg,
          abs_of_pos (mul_pos zero_lt_two (D.hp i)), abs_div, abs_of_pos (D.u_pos i t z)]
        exact mul_le_mul (D.Ψ_le t z) (mul_le_mul_of_nonneg_left
          (div_le_div₀ D.hM₂_nn (D.u₂_abs i t z) D.hε (D.u_low i t z))
          (div_nonneg D.hS.diag_nonneg (mul_pos zero_lt_two (D.hp i)).le))
          (mul_nonneg (div_nonneg D.hS.diag_nonneg (mul_pos zero_lt_two (D.hp i)).le)
            (div_nonneg (abs_nonneg _) (D.u_pos i t z).le)) D.BΨ_pos.le)
  have hint_zk (i k : ι) : Integrable (fun z ↦ z k * (D.Ψ t z * D.w i t z)) μπ :=
    (((measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) k)
      |>.integrable_comp_of_integrable (integrable_abs_gaussianReal 0 1)).const_mul
      (D.BΨ * (D.M₁ / (D.p i * D.ε)))).mono'
      ((continuous_apply k).mul ((D.continuous_Ψ t).mul (D.continuous_w i t))).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (D.BΨ * _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (D.Ψ_le t z) (D.w_bdd i t z) (abs_nonneg _) D.BΨ_pos.le) (abs_nonneg _))
  have hint_ibp (i k : ι) : Integrable (D.ibpIntegrand t i k) μπ :=
    Integrable.of_bound (D.continuous_ibpIntegrand t i k).aestronglyMeasurable _
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using D.abs_ibpIntegrand_le t i k z)
  have h1t_sq_ne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  have hquad_eq : ∫ z, D.Ψ' t z ∂μπ = (1 / 2 : ℝ) * ∫ z, D.Ψ t z *
      (∑ i, D.p i * D.S i i * (D.w i t z) ^ 2 -
        ∑ i, ∑ j, D.S i j * D.w i t z * D.w j t z) ∂μπ := by
    rw [show (fun z ↦ D.Ψ' t z) = fun z ↦
        ∑ i, (D.Ψ t z * ((D.S i i / (2 * D.p i)) * (D.u₂ i t z / D.u i t z))) -
        ∑ i, ∑ k, ((D.A i k / (2 * Real.sqrt (1 - t))) * (z k * (D.Ψ t z * D.w i t z))) from
        funext fun z ↦ by
          dsimp only [Ψ']; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_sub]; congr 1
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring,
      integral_sub hint_first_s (integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun k _ ↦ (hint_zk i k).const_mul _),
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ (hint_zk i k).const_mul _]
    have hsecond : ∑ i, ∫ z, (∑ k, (D.A i k / (2 * Real.sqrt (1 - t))) *
          (z k * (D.Ψ t z * D.w i t z))) ∂μπ =
        ∫ z, (∑ i, ∑ k, (D.A i k / 2) * D.ibpIntegrand t i k z) ∂μπ := by
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun k _ ↦ (hint_ibp i k).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_finsetSum _ fun k _ ↦ (hint_zk i k).const_mul _,
          integral_finsetSum _ fun k _ ↦ (hint_ibp i k).const_mul _]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [integral_const_mul, D.ibp_coord t i k, integral_const_mul, ← mul_assoc,
            show (D.A i k / (2 * Real.sqrt (1 - t))) * Real.sqrt (1 - t) = D.A i k / 2 by
              field_simp [h1t_sq_ne]]
    rw [hsecond, ← integral_sub hint_first_s (integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun k _ ↦ (hint_ibp i k).const_mul _), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hinner (i : ι) : ∑ k, (D.A i k / 2) * D.ibpIntegrand t i k z =
        D.Ψ t z * ((D.S i i / (2 * D.p i)) * (D.u₂ i t z / D.u i t z)) -
        (1 / 2 : ℝ) * D.Ψ t z * (D.p i * D.S i i * (D.w i t z) ^ 2) +
        (1 / 2 : ℝ) * D.Ψ t z * ∑ j, D.S i j * D.w i t z * D.w j t z := by
      simp_rw [show ∀ k, (D.A i k / 2) * D.ibpIntegrand t i k z =
          ((D.A i k * D.A i k) * (D.Ψ t z * ((1 / (2 * D.p i)) * (D.u₂ i t z / D.u i t z))) -
           (D.A i k * D.A i k) * ((1 / 2 : ℝ) * D.Ψ t z * (D.p i * (D.w i t z) ^ 2))) +
          ∑ j, (D.A i k * D.A j k) * ((1 / 2 : ℝ) * D.Ψ t z * (D.w i t z * D.w j t z)) from
        fun k ↦ by
          dsimp only [ibpIntegrand]; rw [mul_add, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun j _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, D.hA_entry i i]
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, D.hA_entry i]
      rw [show ∑ j, D.S i j * ((1 / 2 : ℝ) * D.Ψ t z * (D.w i t z * D.w j t z)) =
          (1 / 2 : ℝ) * D.Ψ t z * ∑ j, D.S i j * D.w i t z * D.w j t z by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hquad_eq]
  refine mul_nonneg (by norm_num) (integral_nonneg fun z ↦ mul_nonneg (D.Ψ_pos t z).le ?_)
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp D.hdom).2 (fun i ↦ D.w i t z)
  rwa [show star (fun i ↦ D.w i t z) ⬝ᵥ (Matrix.diagonal (fun i ↦ D.p i * D.S i i) - D.S) *ᵥ
      (fun i ↦ D.w i t z) =
      ∑ i, D.p i * D.S i i * (D.w i t z) ^ 2 - ∑ i, ∑ j, D.S i j * D.w i t z * D.w j t z by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.diagonal_apply]; ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring] at hpsd

end SmoothHeatData

/-- Smooth strictly positive bounded case of the Chen–Goldstein–Shao Gaussian Hölder inequality. -/
private theorem gaussian_holder_smooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    {h : ι → ℝ → ℝ} {ε M M₁ M₂ : ℝ} (hε : 0 < ε) (hM_pos : 0 < M)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hlow : ∀ i z, ε ≤ h i z) (hM : ∀ i z, |h i z| ≤ M)
    (hM₁ : ∀ i z, |deriv (h i) z| ≤ M₁) (hM₂ : ∀ i z, |deriv (deriv (h i)) z| ≤ M₂) :
    ∫ x, (∏ i, (h i (x i)) ^ (1 / p i)) ∂(multivariateGaussian 0 S) ≤
      ∏ i, (∫ y, h i y ∂gaussianReal 0 (S i i).toNNReal) ^ (1 / p i) := by
  let A : Matrix ι ι ℝ := CFC.sqrt S
  have hA_symm : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hA_entry (i j : ι) : ∑ k, A i k * A j k = S i j := by
    have h1 := congr_fun (congr_fun (CFC.sqrt_mul_sqrt_self S hS.nonneg) i) j
    rw [Matrix.mul_apply] at h1
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h1
    rw [show A j k = A k j by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA_symm k) j]
  let D : SmoothHeatData ι := ⟨S, A, p, h, ε, M, M₁, M₂, hS, hA_entry, hp, hdom, hε, hM_pos,
    hM₁_nn, hM₂_nn, hh, hlow, hM, hM₁, hM₂⟩
  let Φ : ℝ → ℝ := fun t ↦ ∫ z, D.Ψ t z ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)
  have hΨ_cont : Continuous (fun q : ℝ × (ι → ℝ) ↦ D.Ψ q.1 q.2) :=
    continuous_finsetProd _ fun i _ ↦ Continuous.rpow
      ((continuous_heatFlow_uncurry (hh i).continuous (hM i)).comp
        ((continuous_fst.mul continuous_const).prodMk
          ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).mul
            ((D.continuous_Az i).comp continuous_snd))))
      continuous_const fun q ↦ Or.inl (D.u_pos i q.1 q.2).ne'
  have hΦ_cont : Continuous Φ := continuous_of_dominated (bound := fun _ ↦ D.BΨ)
    (fun _ ↦ (hΨ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ↦ .of_forall fun z ↦ by simpa [Real.norm_eq_abs] using D.Ψ_le t z)
    (integrable_const D.BΨ)
    (.of_forall fun _ ↦ hΨ_cont.comp (continuous_id.prodMk continuous_const))
  have h01 : Φ 0 ≤ Φ 1 := (monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hΦ_cont.continuousOn
      (fun t ht ↦ (D.hasDerivAt_Φ
        (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(D.hasDerivAt_Φ (by simpa [interior_Icc] using ht)).deriv]
                     exact D.integral_Ψ'_nonneg (by simpa [interior_Icc] using ht)))
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hΦ0 : Φ 0 = ∫ x, (∏ i, (h i (x i)) ^ (1 / p i)) ∂(multivariateGaussian 0 S) := by
    rw [integral_multivariateGaussian_zero_eq_pi (F := fun z : ι → ℝ ↦ ∏ i, (h i (z i)) ^ (1 / p i))
      (continuous_finsetProd _ fun i _ ↦ Continuous.rpow
        ((hh i).continuous.comp (continuous_apply i)) continuous_const fun z ↦
          Or.inl (hε.trans_le (hlow i (z i))).ne')]
    dsimp only [Φ, SmoothHeatData.Ψ, SmoothHeatData.u, SmoothHeatData.X, D, A]; simp [heatFlow_zero]
  have hΦ1 : Φ 1 = ∏ i, (∫ y, h i y ∂gaussianReal 0 (S i i).toNNReal) ^ (1 / p i) := by
    dsimp only [Φ, SmoothHeatData.Ψ, SmoothHeatData.u, SmoothHeatData.X, D]
    simp only [sub_self, Real.sqrt_zero, zero_mul, integral_const, probReal_univ, one_smul]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [one_mul, heatFlow_zero_eq_integral_gaussianReal (hh i).continuous (hS.diag_nonneg)]
  linarith

end HeatFlowHelpers

/-! ### Approximation chain and the Chen–Goldstein–Shao Gaussian Hölder inequality -/

section GaussianHolderMain

private lemma measurable_euclid_eval {ι : Type*} [Finite ι] (i : ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private lemma abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hpt1 : |∏ i ∈ t, a i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))]
      exact (Finset.prod_le_prod₀ (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))).trans_eq Finset.prod_const_one
    have hbj1 : |b j| ≤ 1 := (abs_of_nonneg (hb0 j (Finset.mem_insert_self j t))).trans_le
      (hb1 j (Finset.mem_insert_self j t))
    have hih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb1 i (Finset.mem_insert_of_mem hi))
    calc |a j * ∏ i ∈ t, a i - b j * ∏ i ∈ t, b i|
        = |(a j - b j) * (∏ i ∈ t, a i) + b j * (∏ i ∈ t, a i - ∏ i ∈ t, b i)| := by ring_nf
      _ ≤ |a j - b j| * |∏ i ∈ t, a i| + |b j| * |∏ i ∈ t, a i - ∏ i ∈ t, b i| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |a j - b j| * 1 + 1 * ∑ i ∈ t, |a i - b i| := by gcongr
      _ = |a j - b j| + ∑ i ∈ t, |a i - b i| := by ring

private lemma abs_rpow_sub_rpow_le_on_Icc {ε M q : ℝ} (hε : 0 < ε) (hq : 0 < q)
    {x y : ℝ} (hx : x ∈ Icc ε M) (hy : y ∈ Icc ε M) :
    |x ^ q - y ^ q| ≤ (q * max (ε ^ (q - 1)) (M ^ (q - 1))) * |x - y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc ε M) (f := fun z : ℝ ↦ z ^ q) (f' := fun z : ℝ ↦ q * z ^ (q - 1))
    (fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (hε.trans_le hz.1).ne')).hasDerivWithinAt)
    (fun z hz ↦ by
      have hz_pos : 0 < z := hε.trans_le hz.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ hq.le
      rcases le_or_gt (1 : ℝ) q with hq1 | hq1
      · exact le_max_of_le_right (Real.rpow_le_rpow hz_pos.le hz.2 (sub_nonneg.mpr hq1))
      · refine le_max_of_le_left ?_
        rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg hz_pos.le, Real.rpow_neg hε.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hε _) (Real.rpow_le_rpow hε.le hz.1 (by linarith)))
    (convex_Icc ε M) hy hx

private lemma integrable_of_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℝ → ℝ}
    {ε M : ℝ} (hε : 0 < ε) (hk_m : Measurable k) (hk_I : ∀ y, k y ∈ Icc ε M) :
    Integrable k ν :=
  Integrable.of_bound hk_m.aestronglyMeasurable M (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hε.trans_le (hk_I y).1)]; exact (hk_I y).2)

private lemma exists_smooth_approx_L1_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} {ε M δ : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) (hδ : 0 < δ)
    (hh_meas : Measurable h) (hh_Icc : ∀ x, h x ∈ Icc ε M) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∀ x, ε / 2 ≤ g x) ∧ (∀ x, |g x| ≤ M + ε / 2) ∧
      (∃ M₁ ≥ 0, ∀ x, |deriv g x| ≤ M₁) ∧ (∃ M₂ ≥ 0, ∀ x, |deriv (deriv g) x| ≤ M₂) ∧
      ∫ x, |g x - h x| ∂ν ≤ δ := by
  have hh_int : Integrable h ν := integrable_of_mem_Icc hε hh_meas hh_Icc
  obtain ⟨g₀, hg₀_supp, hg₀_int_sub, hg₀_cont, hg₀_int⟩ :=
    hh_int.exists_hasCompactSupport_integral_sub_le (half_pos hδ)
  let ψ : ℝ → ℝ := fun x ↦ max 0 (min (M - ε) (g₀ x - ε))
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min (hg₀_cont.sub continuous_const))
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hg₀_supp.isCompact fun x hx ↦ by
      by_contra hx0; apply hx; dsimp only [ψ]; rw [image_eq_zero_of_notMem_tsupport hx0, zero_sub]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let η : ℝ := min (ε / 2) (δ / 2)
  obtain ⟨r, hr, hψ_osc⟩ := Metric.uniformContinuous_iff.mp
    (hψ_supp.uniformContinuous_of_continuous hψ_cont) η (lt_min (half_pos hε) (half_pos hδ))
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ_s : ℝ → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hψs_supp : HasCompactSupport ψ_s := HasCompactSupport.convolution
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) φ.hasCompactSupport_normed hψ_supp
  have hψs_dist (x : ℝ) : |ψ_s x - ψ x| ≤ η := by
    simpa [Real.dist_eq] using φ.dist_normed_convolution_le hψ_cont.aestronglyMeasurable
      fun y hy ↦ (hψ_osc hy).le
  let g : ℝ → ℝ := fun x ↦ ψ_s x + ε
  have hg_c2 : ContDiff ℝ 2 g :=
    ((φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hψ_cont.locallyIntegrable (μ := volume))).of_le (WithTop.coe_le_coe.mpr le_top)).add
      contDiff_const
  have hg_low (x : ℝ) : ε / 2 ≤ g x := by
    have := abs_sub_le_iff.mp (hψs_dist x); have : η ≤ ε / 2 := min_le_left _ _
    have : 0 ≤ ψ x := le_max_left _ _; dsimp [g]; linarith
  have hg_up (x : ℝ) : |g x| ≤ M + ε / 2 := by
    have := abs_sub_le_iff.mp (hψs_dist x); have : η ≤ ε / 2 := min_le_left _ _
    have : ψ x ≤ M - ε := max_le (sub_nonneg.mpr hεM) (min_le_left _ _)
    rw [abs_of_pos ((half_pos hε).trans_le (hg_low x))]; dsimp [g]; linarith
  have hd1_supp : HasCompactSupport (deriv g) := by
    rw [show deriv g = deriv ψ_s from funext fun _ ↦ deriv_add_const ε]; exact hψs_supp.deriv
  obtain ⟨C₁, hC₁⟩ := hd1_supp.exists_bound_of_continuous
    ((hg_c2.of_le one_le_two).continuous_deriv le_rfl)
  obtain ⟨C₂, hC₂⟩ := hd1_supp.deriv.exists_bound_of_continuous
    ((hg_c2.deriv' (n := 1)).continuous_deriv le_rfl)
  refine ⟨g, hg_c2, hg_low, hg_up,
    ⟨max C₁ 0, le_max_right _ _, fun x ↦
      (by simpa [Real.norm_eq_abs] using hC₁ x : |deriv g x| ≤ C₁).trans (le_max_left _ _)⟩,
    ⟨max C₂ 0, le_max_right _ _, fun x ↦
      (by simpa [Real.norm_eq_abs] using hC₂ x : |deriv (deriv g) x| ≤ C₂).trans
        (le_max_left _ _)⟩, ?_⟩
  have hclamp (x : ℝ) : |(ψ x + ε) - h x| ≤ |g₀ x - h x| := by
    have hhx := hh_Icc x; dsimp only [ψ]
    rcases le_total (g₀ x - ε) 0 with hle | hge
    · rw [min_eq_right (hle.trans (sub_nonneg.mpr hεM)), max_eq_left hle, zero_add,
        abs_of_nonpos (by linarith [hhx.1]), abs_of_nonpos (by linarith [hhx.1])]; linarith
    · rw [max_eq_right (le_min (sub_nonneg.mpr hεM) hge)]
      rcases le_total (M - ε) (g₀ x - ε) with hMle | hMge
      · rw [min_eq_left hMle, show M - ε + ε - h x = M - h x by ring,
          abs_of_nonneg (sub_nonneg.mpr hhx.2), abs_of_nonneg (by linarith [hhx.2])]; linarith
      · rw [min_eq_right hMge, sub_add_cancel]
  have hint_hg0 : Integrable (fun x ↦ |h x - g₀ x|) ν := by
    simpa [Real.norm_eq_abs] using (hh_int.sub hg₀_int).norm
  calc ∫ x, |g x - h x| ∂ν
      ≤ ∫ x, (η + |h x - g₀ x|) ∂ν := integral_mono
        (((Integrable.of_bound hg_c2.continuous.aestronglyMeasurable (M + ε / 2)
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_up x)).sub hh_int).norm)
        ((integrable_const η).add hint_hg0)
        fun x ↦ (show |g x - h x| = |(ψ_s x - ψ x) + ((ψ x + ε) - h x)| by dsimp [g]; ring_nf) ▸
          ((abs_add_le _ _).trans (add_le_add (hψs_dist x) (hclamp x))).trans_eq
            (by rw [abs_sub_comm])
    _ = η + ∫ x, ‖h x - g₀ x‖ ∂ν := by
        rw [integral_add (integrable_const η) hint_hg0]; simp [Real.norm_eq_abs]
    _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_right _ _) hg₀_int_sub
    _ = δ := add_halves δ

private lemma abs_integral_prod_rpow_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {g h : ι → ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM_pos : 0 < M)
    (hg_meas : ∀ i, Measurable (g i)) (hh_meas : ∀ i, Measurable (h i))
    (hg_Icc : ∀ i x, g i x ∈ Icc ε M) (hh_Icc : ∀ i x, h i x ∈ Icc ε M) :
    |∫ x, (∏ i, (g i (x i)) ^ (1 / p i)) ∂(multivariateGaussian 0 S) -
      ∫ x, (∏ i, (h i (x i)) ^ (1 / p i)) ∂(multivariateGaussian 0 S)| ≤
      (∏ i : ι, M ^ (1 / p i)) * ∑ i,
        ((1 / p i) * max (ε ^ (1 / p i - 1)) (M ^ (1 / p i - 1)) / M ^ (1 / p i)) *
          ∫ y, |g i y - h i y| ∂gaussianReal 0 (S i i).toNNReal := by
  let γS := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let ν : ι → Measure ℝ := fun i ↦ gaussianReal 0 (S i i).toNNReal
  let C_fac : ι → ℝ := fun i ↦ M ^ (1 / p i)
  let L : ι → ℝ := fun i ↦ (1 / p i) * max (ε ^ (1 / p i - 1)) (M ^ (1 / p i - 1))
  have hC_pos (i : ι) : 0 < C_fac i := Real.rpow_pos_of_pos hM_pos _
  let C_prod : ℝ := ∏ i : ι, C_fac i
  have hbound_int {k : ι → ℝ → ℝ} (hk_m : ∀ i, Measurable (k i)) (hk_I : ∀ i x, k i x ∈ Icc ε M) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, (k i (x i)) ^ (1 / p i)) γS :=
    Integrable.of_bound (Finset.measurable_prod _ fun i _ ↦
      ((hk_m i).comp (measurable_euclid_eval i)).pow_const _).aestronglyMeasurable C_prod
      (.of_forall fun x ↦ by
        have hnn (i : ι) : 0 ≤ (k i (x i)) ^ (1 / p i) :=
          Real.rpow_nonneg (hε.trans_le (hk_I i _).1).le _
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hnn i)]
        exact Finset.prod_le_prod₀ (fun i _ ↦ hnn i) fun i _ ↦
          Real.rpow_le_rpow (hε.trans_le (hk_I i _).1).le (hk_I i _).2
            (div_nonneg zero_le_one (hp i).le))
  rw [← integral_sub (hbound_int hg_meas hg_Icc) (hbound_int hh_meas hh_Icc)]
  have hpt (x : EuclideanSpace ℝ ι) :
      |(∏ i, (g i (x i)) ^ (1 / p i)) - ∏ i, (h i (x i)) ^ (1 / p i)| ≤
        C_prod * ∑ i, (L i / C_fac i) * |g i (x i) - h i (x i)| := by
    let a : ι → ℝ := fun i ↦ (g i (x i)) ^ (1 / p i) / C_fac i
    let b : ι → ℝ := fun i ↦ (h i (x i)) ^ (1 / p i) / C_fac i
    have hunit {k : ι → ℝ → ℝ} (hk_I : ∀ i y, k i y ∈ Icc ε M) (i : ι) :
        0 ≤ (k i (x i)) ^ (1 / p i) / C_fac i ∧ (k i (x i)) ^ (1 / p i) / C_fac i ≤ 1 :=
      ⟨div_nonneg (Real.rpow_nonneg (hε.trans_le (hk_I i _).1).le _) (hC_pos i).le,
       (div_le_one (hC_pos i)).mpr (Real.rpow_le_rpow (hε.trans_le (hk_I i _).1).le
         (hk_I i _).2 (div_nonneg zero_le_one (hp i).le))⟩
    rw [show (∏ i, (g i (x i)) ^ (1 / p i)) - ∏ i, (h i (x i)) ^ (1 / p i) =
          C_prod * ((∏ i, a i) - ∏ i, b i) by
        dsimp only [C_prod, a, b]
        rw [mul_sub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ (mul_div_cancel₀ _ (hC_pos i).ne').symm,
      abs_mul, abs_of_pos (Finset.prod_pos fun i _ ↦ hC_pos i)]
    refine mul_le_mul_of_nonneg_left ((abs_prod_sub_prod_le_sum Finset.univ
      (fun i _ ↦ (hunit hg_Icc i).1) (fun i _ ↦ (hunit hg_Icc i).2)
      (fun i _ ↦ (hunit hh_Icc i).1) (fun i _ ↦ (hunit hh_Icc i).2)).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (Finset.prod_pos fun i _ ↦ hC_pos i).le
    dsimp only [a, b]
    rw [← sub_div, abs_div, abs_of_pos (hC_pos i), div_mul_eq_mul_div, mul_comm (L i)]
    refine div_le_div_of_nonneg_right ?_ (hC_pos i).le; rw [mul_comm]
    exact abs_rpow_sub_rpow_le_on_Icc hε (div_pos one_pos (hp i)) (hg_Icc i _) (hh_Icc i _)
  have hmp (i : ι) : MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ x i) γS (ν i) := by
    simpa [γS, ν] using measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hint_coord (i : ι) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ (L i / C_fac i) * |g i (x i) - h i (x i)|) γS :=
    ((hmp i).integrable_comp_of_integrable ((integrable_of_mem_Icc hε (hg_meas i) (hg_Icc i)).sub
      (integrable_of_mem_Icc hε (hh_meas i) (hh_Icc i))).norm).const_mul _
  calc |∫ x, ((∏ i, (g i (x i)) ^ (1 / p i)) - ∏ i, (h i (x i)) ^ (1 / p i)) ∂γS|
      ≤ ∫ x, |(∏ i, (g i (x i)) ^ (1 / p i)) - ∏ i, (h i (x i)) ^ (1 / p i)| ∂γS := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := γS) (fun x ↦ (∏ i, (g i (x i)) ^ (1 / p i)) - ∏ i, (h i (x i)) ^ (1 / p i))
    _ ≤ ∫ x, (C_prod * ∑ i, (L i / C_fac i) * |g i (x i) - h i (x i)|) ∂γS :=
        integral_mono ((hbound_int hg_meas hg_Icc).sub (hbound_int hh_meas hh_Icc)).norm
          ((integrable_finsetSum _ fun i _ ↦ hint_coord i).const_mul C_prod) hpt
    _ = C_prod * ∑ i, (L i / C_fac i) * ∫ y, |g i y - h i y| ∂(ν i) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_const_mul]; congr 1
        rw [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable (by
          simpa [Real.norm_eq_abs] using ((hg_meas i).sub (hh_meas i)).norm.aestronglyMeasurable)]

private theorem gaussian_holder_bounded_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    {h : ι → ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (hh_meas : ∀ i, Measurable (h i)) (hh_Icc : ∀ i x, h i x ∈ Icc ε M) :
    ∫ x, (∏ i, (h i (x i)) ^ (1 / p i)) ∂(multivariateGaussian 0 S) ≤
      ∏ i, (∫ y, h i y ∂gaussianReal 0 (S i i).toNNReal) ^ (1 / p i) := by
  let ν : ι → Measure ℝ := fun i ↦ gaussianReal 0 (S i i).toNNReal
  let M' : ℝ := M + ε / 2; have hM'_pos : 0 < M' := by dsimp [M']; linarith
  have hε2 : 0 < ε / 2 := half_pos hε
  have hex (n : ℕ) (i : ι) : ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∀ x, ε / 2 ≤ g x) ∧
      (∀ x, |g x| ≤ M') ∧ (∃ M₁ ≥ 0, ∀ x, |deriv g x| ≤ M₁) ∧
      (∃ M₂ ≥ 0, ∀ x, |deriv (deriv g) x| ≤ M₂) ∧
      ∫ x, |g x - h i x| ∂(ν i) ≤ 1 / ((n : ℝ) + 1) :=
    exists_smooth_approx_L1_Icc hε hεM (by positivity) (hh_meas i) (hh_Icc i)
  choose g hg_c2 hg_low hg_up hg_d1 hg_d2 hg_L1 using hex
  choose M₁ hM₁_nn hM₁ using hg_d1; choose M₂ hM₂_nn hM₂ using hg_d2
  have h1n_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto (b := atTop) (f := fun n : ℕ ↦
      ∫ x, (∏ i, (g n i (x i)) ^ (1 / p i)) ∂(multivariateGaussian 0 S))
    (g := fun n : ℕ ↦ ∏ i, (∫ y, g n i y ∂(ν i)) ^ (1 / p i)) ?_ ?_ (Eventually.of_forall fun n ↦
      gaussian_holder_smooth hS hp hdom hε2 hM'_pos
        (Finset.sum_nonneg fun j _ ↦ hM₁_nn n j) (Finset.sum_nonneg fun j _ ↦ hM₂_nn n j)
        (hg_c2 n) (hg_low n) (hg_up n)
        (fun i z ↦ (hM₁ n i z).trans
          (Finset.single_le_sum (fun j _ ↦ hM₁_nn n j) (Finset.mem_univ i)))
        (fun i z ↦ (hM₂ n i z).trans
          (Finset.single_le_sum (fun j _ ↦ hM₂_nn n j) (Finset.mem_univ i))))
  · let K_tot : ℝ := (∏ i : ι, M' ^ (1 / p i)) * ∑ i,
      ((1 / p i) * max ((ε / 2) ^ (1 / p i - 1)) (M' ^ (1 / p i - 1)) / M' ^ (1 / p i))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [mul_zero] using h1n_tend.const_mul K_tot)
    rw [Real.norm_eq_abs]
    refine (abs_integral_prod_rpow_sub_le hS hp hε2 hM'_pos
      (fun i ↦ (hg_c2 n i).continuous.measurable) hh_meas
      (fun i x ↦ ⟨hg_low n i x, (le_abs_self _).trans (hg_up n i x)⟩)
      (fun i x ↦ ⟨by linarith [(hh_Icc i x).1],
        (hh_Icc i x).2.trans (by dsimp [M']; linarith)⟩)).trans ?_
    calc _ ≤ (∏ i : ι, M' ^ (1 / p i)) * ∑ i,
            ((1 / p i) * max ((ε / 2) ^ (1 / p i - 1)) (M' ^ (1 / p i - 1)) / M' ^ (1 / p i)) *
              (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hg_L1 n i) (div_nonneg
              (mul_nonneg (div_nonneg zero_le_one (hp i).le)
                (le_max_of_le_left (Real.rpow_nonneg hε2.le _))) (Real.rpow_nonneg hM'_pos.le _)))
            (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg hM'_pos.le _)
      _ = K_tot * (1 / ((n : ℝ) + 1)) := by dsimp [K_tot]; rw [← Finset.sum_mul, mul_assoc]
  · refine tendsto_finsetProd _ fun i _ ↦ ?_
    have hh_int : Integrable (h i) (ν i) := integrable_of_mem_Icc hε (hh_meas i) (hh_Icc i)
    have hint_pos : 0 < ∫ y, h i y ∂(ν i) :=
      hε.trans_le ((by simp : ε = ∫ _y, ε ∂(ν i)).trans_le
        (integral_mono (integrable_const ε) hh_int fun y ↦ (hh_Icc i y).1))
    refine (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hint_pos.ne')).tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        h1n_tend)
    rw [← integral_sub (Integrable.of_bound (hg_c2 n i).continuous.aestronglyMeasurable M'
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_up n i y)) hh_int]
    exact (norm_integral_le_integral_norm _).trans (by simpa [Real.norm_eq_abs] using hg_L1 n i)

private theorem gaussian_holder_bounded_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    {f : ι → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i x, 0 ≤ f i x) (hf_le : ∀ i x, f i x ≤ K) :
    ∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 S) ≤
      ∏ i, (∫ y, (f i y) ^ (p i) ∂gaussianReal 0 (S i i).toNNReal) ^ (1 / p i) := by
  let h : ℕ → ι → ℝ → ℝ := fun n i x ↦ (f i x) ^ (p i) + 1 / ((n : ℝ) + 1)
  let M_sup : ℝ := 1 + ∑ i : ι, K ^ (p i)
  have h_nn (n : ℕ) (i : ι) (y : ℝ) : 0 ≤ h n i y :=
    add_nonneg (Real.rpow_nonneg (hf_nn i y) (p i)) (by positivity)
  have h_le_M (n : ℕ) (i : ι) (y : ℝ) : h n i y ≤ M_sup := by
    have h1 : (f i y) ^ (p i) ≤ ∑ j : ι, K ^ (p j) :=
      (Real.rpow_le_rpow (hf_nn i y) (hf_le i y) (hp i).le).trans
        (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg hK _) (Finset.mem_univ i))
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    dsimp [h, M_sup]; linarith
  have h1n_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto (b := atTop)
    (f := fun n : ℕ ↦ ∫ x, (∏ i, (h n i (x i)) ^ (1 / p i)) ∂(multivariateGaussian 0 S))
    (g := fun n : ℕ ↦ ∏ i, (∫ y, h n i y ∂gaussianReal 0 (S i i).toNNReal) ^ (1 / p i))
    (tendsto_integral_of_dominated_convergence (fun _ ↦ ∏ i : ι, M_sup ^ (1 / p i))
      (fun n ↦ (Finset.measurable_prod _ fun i _ ↦
        ((((hf_meas i).comp (measurable_euclid_eval i)).pow_const _).add
          measurable_const).pow_const _).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
          Real.rpow_nonneg (h_nn n i _) _)]
        exact Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (h_nn n i _) _) fun i _ ↦
          Real.rpow_le_rpow (h_nn n i _) (h_le_M n i _) (div_nonneg zero_le_one (hp i).le))
      (.of_forall fun x ↦ tendsto_finsetProd _ fun i _ ↦ by
        rw [show f i (x i) = ((f i (x i)) ^ (p i)) ^ (1 / p i) by
          rw [← Real.rpow_mul (hf_nn i (x i)), mul_one_div_cancel (hp i).ne', Real.rpow_one]]
        exact (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inr (div_pos one_pos (hp i)))).tendsto.comp
          (by simpa [h] using tendsto_const_nhds.add h1n_tend)))
    (tendsto_finsetProd _ fun i _ ↦ by
      have hfp_int : Integrable (fun y ↦ (f i y) ^ (p i)) (gaussianReal 0 (S i i).toNNReal) :=
        Integrable.of_bound ((hf_meas i).pow_const _).aestronglyMeasurable (K ^ (p i))
          (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_nn i y) _)]
            exact Real.rpow_le_rpow (hf_nn i y) (hf_le i y) (hp i).le)
      have hint_eq (n : ℕ) : ∫ y, h n i y ∂gaussianReal 0 (S i i).toNNReal =
          (∫ y, (f i y) ^ (p i) ∂gaussianReal 0 (S i i).toNNReal) + 1 / ((n : ℝ) + 1) := by
        dsimp only [h]; rw [integral_add hfp_int (integrable_const _)]; simp
      simp_rw [hint_eq]
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inr (div_pos one_pos (hp i)))).tendsto.comp
        (by simpa using tendsto_const_nhds.add h1n_tend))
    (Eventually.of_forall fun n ↦
      gaussian_holder_bounded_pos (ε := 1 / ((n : ℝ) + 1)) (M := M_sup) hS hp hdom (by positivity)
        (by have : 0 ≤ ∑ i : ι, K ^ (p i) := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg hK _
            have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            dsimp [M_sup]; linarith)
        (fun i ↦ ((hf_meas i).pow_const _).add measurable_const)
        fun i x ↦ ⟨by dsimp [h]; linarith [Real.rpow_nonneg (hf_nn i x) (p i)], h_le_M n i x⟩)

private theorem lintegral_prod_le_of_multivariateGaussian_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    {f : ι → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x)
    (hf_int : ∀ i, Integrable (fun y ↦ (f i y) ^ (p i)) (gaussianReal 0 (S i i).toNNReal)) :
    ∫⁻ x, ENNReal.ofReal (∏ i, f i (x i)) ∂(multivariateGaussian 0 S) ≤
      ENNReal.ofReal
        (∏ i, (∫ y, (f i y) ^ (p i) ∂gaussianReal 0 (S i i).toNNReal) ^ (1 / p i)) := by
  let fn : ℕ → ι → ℝ → ℝ := fun n i y ↦ min (f i y) (n : ℝ)
  have hfn_nn (n : ℕ) (i : ι) (y : ℝ) : 0 ≤ fn n i y := le_min (hf_nn i y) (Nat.cast_nonneg n)
  have hmono : Monotone (fun n : ℕ ↦ fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (∏ i, fn n i (x i))) := fun m n hmn x ↦
    ENNReal.ofReal_le_ofReal <| Finset.prod_le_prod₀ (fun i _ ↦ hfn_nn m i _)
      (fun i _ ↦ min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hsup (x : EuclideanSpace ℝ ι) :
      (⨆ n : ℕ, ENNReal.ofReal (∏ i, fn n i (x i))) = ENNReal.ofReal (∏ i, f i (x i)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i : ι, f i (x i))
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal <| Finset.prod_le_prod₀
      (fun i _ ↦ hfn_nn n i _) (fun i _ ↦ min_le_left _ _)) ?_
    rw [show (∏ i, f i (x i)) = ∏ i, fn N i (x i) from Finset.prod_congr rfl fun i _ ↦
      (min_eq_left ((Finset.single_le_sum (fun j _ ↦ hf_nn j _)
        (Finset.mem_univ i)).trans hN)).symm]
    exact le_iSup (fun n : ℕ ↦ ENNReal.ofReal (∏ i, fn n i (x i))) N
  have hfn_meas (n : ℕ) :
      Measurable (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (∏ i, fn n i (x i))) :=
    (Finset.measurable_prod _ fun i _ ↦
      ((hf_meas i).comp (measurable_euclid_eval i)).min measurable_const).ennreal_ofReal
  rw [lintegral_congr fun x ↦ (hsup x).symm, lintegral_iSup hfn_meas hmono]
  refine iSup_le fun n ↦ ?_
  have hfn_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, fn n i (x i))
      (multivariateGaussian 0 S) :=
    Integrable.of_bound (Finset.measurable_prod _ fun i _ ↦
      ((hf_meas i).comp (measurable_euclid_eval i)).min measurable_const).aestronglyMeasurable
      ((n : ℝ) ^ Fintype.card ι) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hfn_nn n i _)]
        exact (Finset.prod_le_prod₀ (fun i _ ↦ hfn_nn n i _)
          fun i _ ↦ min_le_right _ _).trans_eq (by rw [Finset.prod_const, Finset.card_univ]))
  rw [← ofReal_integral_eq_lintegral_ofReal hfn_int
    (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hfn_nn n i _)]
  refine ENNReal.ofReal_le_ofReal ((gaussian_holder_bounded_nonneg hS hp hdom (Nat.cast_nonneg n)
    (fun i ↦ (hf_meas i).min measurable_const) (hfn_nn n) (fun i y ↦ min_le_right _ _)).trans ?_)
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (integral_nonneg fun y ↦
    Real.rpow_nonneg (hfn_nn n i y) _) _) fun i _ ↦ Real.rpow_le_rpow (integral_nonneg fun y ↦
      Real.rpow_nonneg (hfn_nn n i y) _) ?_ (div_nonneg zero_le_one (hp i).le)
  exact integral_mono ((hf_int i).mono'
    (((hf_meas i).min measurable_const).pow_const _).aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hfn_nn n i y) _)]
      exact Real.rpow_le_rpow (hfn_nn n i y) (min_le_left _ _) (hp i).le))
    (hf_int i) fun y ↦ Real.rpow_le_rpow (hfn_nn n i y) (min_le_left _ _) (hp i).le

section GaussianHolderPublic

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
variable {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {p : ι → ℝ} {f : ι → ℝ → ℝ}

private lemma integrable_shift_gaussianReal {μ : ℝ} {v : ℝ≥0} {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g (gaussianReal μ v)) :
    Integrable (fun y ↦ g (y + μ)) (gaussianReal 0 v) := by
  have hmap : (gaussianReal 0 v).map (fun y ↦ y + μ) = gaussianReal μ v := by
    simpa using gaussianReal_map_add_const (μ := 0) (v := v) μ
  rwa [← hmap, integrable_map_measure hg_meas.aestronglyMeasurable (by fun_prop)] at hg_int

/-- **Integrability under the Gaussian Hölder condition**: for `S.PosSemidef`, exponents `0 < p i`
with `(diagonal (fun i ↦ p i * S i i) - S).PosSemidef`, and measurable nonnegative `f i` with
`f i ^ (p i)` marginally integrable, `x ↦ ∏ i, f i (x i)` is integrable under
`multivariateGaussian μ S`. -/
theorem integrable_prod_of_multivariateGaussian (hS : S.PosSemidef) (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x)
    (hf_int : ∀ i, Integrable (fun y ↦ (f i y) ^ (p i)) (gaussianReal (μ i) (S i i).toNNReal)) :
    Integrable (fun x ↦ ∏ i, f i (x i)) (multivariateGaussian μ S) := by
  have hshift : multivariateGaussian μ S = (multivariateGaussian 0 S).map (fun x ↦ x + μ) := by
    simpa using (map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS 1 μ).symm
  have hadd_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ x + μ) := measurable_id.add_const μ
  have hF_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (hf_meas i).comp (measurable_euclid_eval i)
  rw [hshift, integrable_map_measure hF_meas.aestronglyMeasurable hadd_meas.aemeasurable,
    show ((fun x : EuclideanSpace ℝ ι ↦ ∏ i, f i (x i)) ∘ fun x ↦ x + μ) =
      fun x ↦ ∏ i, f i (x i + μ i) from funext fun x ↦ Finset.prod_congr rfl fun i _ ↦ by
        rw [PiLp.add_apply]]
  refine ⟨(Finset.measurable_prod _ fun i _ ↦
    ((hf_meas i).comp (measurable_id.add measurable_const)).comp
      (measurable_euclid_eval i)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i _)]
  exact (lintegral_prod_le_of_multivariateGaussian_zero hS hp hdom
    (fun i ↦ (hf_meas i).comp (measurable_id.add measurable_const)) (fun i _ ↦ hf_nn i _)
    fun i ↦ integrable_shift_gaussianReal ((hf_meas i).pow_const _) (hf_int i)).trans_lt
    ENNReal.ofReal_lt_top

/-- **Chen–Goldstein–Shao (2015) Gaussian Hölder inequality**: for `S.PosSemidef` (possibly
singular), `μ : EuclideanSpace ℝ ι`, `0 < p i` with
`(diagonal (fun i ↦ p i * S i i) - S).PosSemidef`, and measurable nonnegative `f i` with
`f i ^ (p i)` marginally integrable, the joint product integral is bounded by the product of
marginal `L^{p_i}` norms. -/
theorem integral_prod_le_prod_rpow_of_multivariateGaussian (hS : S.PosSemidef) (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x)
    (hf_int : ∀ i, Integrable (fun y ↦ (f i y) ^ (p i)) (gaussianReal (μ i) (S i i).toNNReal)) :
    ∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian μ S) ≤
      ∏ i, (∫ y, (f i y) ^ (p i) ∂gaussianReal (μ i) (S i i).toNNReal) ^ (1 / p i) := by
  let f₀ : ι → ℝ → ℝ := fun i y ↦ f i (y + μ i)
  have hf₀_meas (i : ι) : Measurable (f₀ i) := (hf_meas i).comp (measurable_id.add measurable_const)
  have hadd_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ x + μ) := measurable_id.add_const μ
  have hF_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (hf_meas i).comp (measurable_euclid_eval i)
  have hLHS : ∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian μ S) =
      ∫ x, (∏ i, f₀ i (x i)) ∂(multivariateGaussian 0 S) := by
    rw [show multivariateGaussian μ S = (multivariateGaussian 0 S).map (fun x ↦ x + μ) by
        simpa using (map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS 1 μ).symm,
      integral_map hadd_meas.aemeasurable hF_meas.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦
      Finset.prod_congr rfl fun i _ ↦ by dsimp only [f₀]; rw [PiLp.add_apply])
  have hRHS : (∏ i, (∫ y, (f i y) ^ (p i) ∂gaussianReal (μ i) (S i i).toNNReal) ^ (1 / p i)) =
      ∏ i, (∫ y, (f₀ i y) ^ (p i) ∂gaussianReal 0 (S i i).toNNReal) ^ (1 / p i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [← (by simpa using gaussianReal_map_add_const (μ := 0) (v := (S i i).toNNReal) (μ i) :
          (gaussianReal 0 (S i i).toNNReal).map (fun y ↦ y + μ i) =
            gaussianReal (μ i) (S i i).toNNReal),
        integral_map (by fun_prop) ((hf_meas i).pow_const _).aestronglyMeasurable]
  rw [hLHS, hRHS, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i _)
    (Finset.measurable_prod _ fun i _ ↦
      (hf₀_meas i).comp (measurable_euclid_eval i)).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
    lintegral_prod_le_of_multivariateGaussian_zero hS hp hdom hf₀_meas (fun i _ ↦ hf_nn i _)
      fun i ↦ integrable_shift_gaussianReal ((hf_meas i).pow_const _) (hf_int i)).trans_eq <|
    ENNReal.toReal_ofReal <| Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg
      (integral_nonneg fun y ↦ Real.rpow_nonneg (hf_nn i _) _) _

/-- `HasLaw` version of `integrable_prod_of_multivariateGaussian`. -/
theorem HasLaw.integrable_prod_of_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x)
    (hf_int : ∀ i, Integrable (fun y ↦ (f i y) ^ (p i)) (gaussianReal (μ i) (S i i).toNNReal)) :
    Integrable (fun ω ↦ ∏ i, f i (X ω i)) P :=
  hX.integrable_comp
    (ProbabilityTheory.integrable_prod_of_multivariateGaussian hS hp hdom hf_meas hf_nn hf_int)

/-- **`HasLaw` Chen–Goldstein–Shao Gaussian Hölder inequality**. -/
theorem HasLaw.integral_prod_le_prod_rpow_of_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (hp : ∀ i, 0 < p i)
    (hdom : (Matrix.diagonal (fun i ↦ p i * S i i) - S).PosSemidef)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x)
    (hf_int : ∀ i, Integrable (fun y ↦ (f i y) ^ (p i)) (gaussianReal (μ i) (S i i).toNNReal)) :
    ∫ ω, (∏ i, f i (X ω i)) ∂P ≤
      ∏ i, (∫ y, (f i y) ^ (p i) ∂gaussianReal (μ i) (S i i).toNNReal) ^ (1 / p i) :=
  (show ∫ ω, (∏ i, f i (X ω i)) ∂P = ∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian μ S) from
    hX.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ ∏ i, f i (x i))
      (Finset.measurable_prod _ fun i _ ↦
        (hf_meas i).comp (measurable_euclid_eval i)).aestronglyMeasurable) ▸
    ProbabilityTheory.integral_prod_le_prod_rpow_of_multivariateGaussian
      hS hp hdom hf_meas hf_nn hf_int

end GaussianHolderPublic
end GaussianHolderMain

/-! ### Correlated Gaussian MGF and Hoeffding–Chernoff concentration -/

section CorrelatedSubGaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
variable {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
variable {c x : ℝ} {g : ι → ℝ → ℝ} {a b : ι → ℝ}

/-- `HasSubgaussianMGF` for the centered sum `∑ i, (g i (x i) - E[g i (X_i)])` under
`multivariateGaussian μ S`, with variance proxy `(c * (∑ i, (b i - a i) ^ 2) / 4).toNNReal`. -/
theorem hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian (hS : S.PosSemidef) (hc : 0 < c)
    (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, a i ≤ g i y ∧ g i y ≤ b i) :
    HasSubgaussianMGF
      (fun x : EuclideanSpace ℝ ι ↦
        ∑ i, (g i (x i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal))
      (c * (∑ i, (b i - a i) ^ 2) / 4).toNNReal (multivariateGaussian μ S) := by
  let ν : ι → Measure ℝ := fun i ↦ gaussianReal (μ i) (S i i).toNNReal
  let m : ι → ℝ := fun i ↦ ∫ y, g i y ∂(ν i)
  have hsubG (i : ι) : HasSubgaussianMGF (fun y ↦ g i y - m i) ((‖b i - a i‖₊ / 2) ^ 2) (ν i) :=
    hasSubgaussianMGF_of_mem_Icc (hg_meas i).aemeasurable (.of_forall fun y ↦ hg_Icc i y)
  have hf_pow (t : ℝ) (i : ι) (y : ℝ) :
      (Real.exp (t * (g i y - m i))) ^ c = Real.exp ((c * t) * (g i y - m i)) := by
    rw [← Real.exp_mul]; ring_nf
  have hf_int (t : ℝ) (i : ι) : Integrable (fun y ↦ (Real.exp (t * (g i y - m i))) ^ c) (ν i) := by
    simpa only [hf_pow] using (hsubG i).integrable_exp_mul (c * t)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [show (fun x : EuclideanSpace ℝ ι ↦ Real.exp (t * ∑ i, (g i (x i) - m i))) =
        fun x ↦ ∏ i, Real.exp (t * (g i (x i) - m i)) from
      funext fun x ↦ by rw [Finset.mul_sum, Real.exp_sum]]
    exact integrable_prod_of_multivariateGaussian hS (fun _ ↦ hc) hdom
      (fun i ↦ ((hg_meas i).sub measurable_const).const_mul t |>.exp)
      (fun _ _ ↦ (Real.exp_pos _).le) (hf_int t)
  · calc ∫ x, Real.exp (t * ∑ i, (g i (x i) - m i)) ∂(multivariateGaussian μ S)
        = ∫ x, (∏ i, Real.exp (t * (g i (x i) - m i))) ∂(multivariateGaussian μ S) :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Finset.mul_sum, Real.exp_sum])
      _ ≤ ∏ i, (∫ y, (Real.exp (t * (g i y - m i))) ^ c ∂(ν i)) ^ (1 / c) :=
          integral_prod_le_prod_rpow_of_multivariateGaussian hS (fun _ ↦ hc) hdom
            (fun i ↦ ((hg_meas i).sub measurable_const).const_mul t |>.exp)
            (fun _ _ ↦ (Real.exp_pos _).le) (hf_int t)
      _ ≤ ∏ i, Real.exp (t ^ 2 * c * (b i - a i) ^ 2 / 8) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _) _) fun i _ ↦ ?_
          simp_rw [hf_pow]
          have hmgf : ∫ y, Real.exp ((c * t) * (g i y - m i)) ∂(ν i) ≤
              Real.exp (c ^ 2 * t ^ 2 * (b i - a i) ^ 2 / 8) :=
            ((hsubG i).mgf_le (c * t)).trans_eq (by
              congr 1; push_cast; rw [div_pow, Real.norm_eq_abs, sq_abs]; ring)
          exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf
            (div_nonneg zero_le_one hc.le)).trans_eq (by
              rw [← Real.exp_mul]; congr 1; field_simp [hc.ne'])
      _ = Real.exp (↑(c * (∑ i, (b i - a i) ^ 2) / 4).toNNReal * t ^ 2 / 2) := by
          rw [← Real.exp_sum, Real.coe_toNNReal _ (div_nonneg (mul_nonneg hc.le
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity))]
          congr 1; simp_rw [mul_div_assoc (t ^ 2 * c), ← Finset.mul_sum, ← Finset.sum_div]; ring

/-- **Correlated Gaussian Hoeffding MGF bound**: if `S.PosSemidef`, each `g i : ℝ → ℝ` is
measurable in `[a i, b i]`, and `0 < c` satisfies `(diagonal (fun i ↦ c * S i i) - S).PosSemidef`,
then for every `t : ℝ`, `E[exp (t * ∑ i, (g i (X_i) - E[g i (X_i)]))] ≤
exp (t ^ 2 * c * (∑ i, (b i - a i) ^ 2) / 8)`. -/
theorem mgf_sum_sub_mean_le_of_multivariateGaussian (hS : S.PosSemidef) (hc : 0 < c)
    (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, a i ≤ g i y ∧ g i y ≤ b i) (t : ℝ) :
    ∫ x, Real.exp (t * ∑ i, (g i (x i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal))
        ∂(multivariateGaussian μ S) ≤
      Real.exp (t ^ 2 * c * (∑ i, (b i - a i) ^ 2) / 8) :=
  ((hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian hS hc hdom hg_meas hg_Icc).mgf_le
    t).trans_eq <| by
      congr 1; rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg hc.le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity))]; ring

/-- `HasLaw` version of `hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian`. -/
theorem HasLaw.hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (hc : 0 < c)
    (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, a i ≤ g i y ∧ g i y ≤ b i) :
    HasSubgaussianMGF
      (fun ω ↦ ∑ i, (g i (X ω i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal))
      (c * (∑ i, (b i - a i) ^ 2) / 4).toNNReal P :=
  HasSubgaussianMGF.of_map
    (X := fun x : EuclideanSpace ℝ ι ↦
      ∑ i, (g i (x i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal))
    (Y := X) hX.aemeasurable (hX.map_eq ▸
      ProbabilityTheory.hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian
        hS hc hdom hg_meas hg_Icc)

/-- **`HasLaw` correlated Gaussian Hoeffding MGF bound**. -/
theorem HasLaw.mgf_sum_sub_mean_le_of_multivariateGaussian
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (hc : 0 < c)
    (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, a i ≤ g i y ∧ g i y ≤ b i) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ i, (g i (X ω i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal)) ∂P ≤
      Real.exp (t ^ 2 * c * (∑ i, (b i - a i) ^ 2) / 8) :=
  ((hX.hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian
    hS hc hdom hg_meas hg_Icc).mgf_le t).trans_eq <| by
      congr 1; rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg hc.le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity))]; ring

/-- **Upper-tail Hoeffding–Chernoff concentration** for `[0, 1]`-valued observables of `X`. -/
theorem HasLaw.measureReal_sum_sub_mean_ge_le_of_multivariateGaussian [Nonempty ι]
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (hc : 0 < c)
    (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1) (hx : 0 ≤ x) :
    P.real {ω | (Fintype.card ι : ℝ) * x ≤
        ∑ i, (g i (X ω i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal)} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * x ^ 2 / c) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ((hX.hasSubgaussianMGF_sum_sub_mean_of_multivariateGaussian hS hc hdom hg_meas
    (a := fun _ ↦ 0) (b := fun _ ↦ 1) hg_Icc).measure_ge_le (mul_nonneg hn_pos.le hx)).trans_eq ?_
  congr 1; rw [show (∑ _i : ι, ((1 : ℝ) - 0) ^ 2) = (Fintype.card ι : ℝ) by simp,
    Real.coe_toNNReal _ (by positivity)]; field_simp [hc.ne', hn_pos.ne']; ring

/-- **Lower-tail Hoeffding–Chernoff concentration** for `[0, 1]`-valued observables of `X`. -/
theorem HasLaw.measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian [Nonempty ι]
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (hc : 0 < c)
    (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1) (hx : 0 ≤ x) :
    P.real {ω | ∑ i, (g i (X ω i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal) ≤
        -(Fintype.card ι : ℝ) * x} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * x ^ 2 / c) := by
  let g' : ι → ℝ → ℝ := fun i y ↦ 1 - g i y
  refine le_of_eq_of_le (congrArg P.real (Set.ext fun ω ↦ ?_))
    (hX.measureReal_sum_sub_mean_ge_le_of_multivariateGaussian hS hc hdom (g := g')
      (fun i ↦ measurable_const.sub (hg_meas i))
      (fun i y ↦ ⟨sub_nonneg.mpr (hg_Icc i y).2, sub_le_self 1 (hg_Icc i y).1⟩) hx)
  have hmean (i : ι) : ∫ y, g' i y ∂gaussianReal (μ i) (S i i).toNNReal =
      1 - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal := by
    rw [show g' i = fun y ↦ 1 - g i y from rfl, integral_sub (integrable_const 1)
      (Integrable.of_bound (hg_meas i).aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_Icc i y).1]; exact (hg_Icc i y).2))]; simp
  have hsum : (∑ i, (g' i (X ω i) - ∫ y, g' i y ∂gaussianReal (μ i) (S i i).toNNReal)) =
      -∑ i, (g i (X ω i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hmean i]; dsimp [g']; ring
  simp only [Set.mem_ofPred_eq, hsum]; constructor <;> intro h <;> linarith

/-- **Two-sided Hoeffding–Chernoff concentration** for `[0, 1]`-valued observables of `X`. -/
theorem HasLaw.measureReal_abs_sum_sub_mean_ge_le_of_multivariateGaussian [Nonempty ι]
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) (hc : 0 < c)
    (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1) (hx : 0 ≤ x) :
    P.real {ω | (Fintype.card ι : ℝ) * x ≤
        |∑ i, (g i (X ω i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal)|} ≤
      2 * Real.exp (-2 * (Fintype.card ι : ℝ) * x ^ 2 / c) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ ∑ i, (g i (X ω i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal)
  have hsub : {ω | (Fintype.card ι : ℝ) * x ≤ |Z ω|} ⊆
      {ω | (Fintype.card ι : ℝ) * x ≤ Z ω} ∪ {ω | Z ω ≤ -(Fintype.card ι : ℝ) * x} := fun ω hω ↦
    (le_abs.mp (Set.mem_ofPred_eq.mp hω)).imp id fun h2 ↦ by change Z ω ≤ _; linarith
  have := hX.measureReal_sum_sub_mean_ge_le_of_multivariateGaussian hS hc hdom hg_meas hg_Icc hx
  have := hX.measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian hS hc hdom hg_meas hg_Icc hx
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Measure-level upper-tail Hoeffding–Chernoff concentration on `multivariateGaussian μ S`. -/
theorem measureReal_sum_sub_mean_ge_le_of_multivariateGaussian [Nonempty ι]
    (hS : S.PosSemidef) (hc : 0 < c) (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1) (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {z | (Fintype.card ι : ℝ) * x ≤
        ∑ i, (g i (z i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal)} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * x ^ 2 / c) :=
  (HasLaw.id (μ := multivariateGaussian μ S)).measureReal_sum_sub_mean_ge_le_of_multivariateGaussian
    hS hc hdom hg_meas hg_Icc hx

/-- Measure-level lower-tail Hoeffding–Chernoff concentration on `multivariateGaussian μ S`. -/
theorem measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian [Nonempty ι]
    (hS : S.PosSemidef) (hc : 0 < c) (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1) (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {z | ∑ i, (g i (z i) -
        ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal) ≤ -(Fintype.card ι : ℝ) * x} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * x ^ 2 / c) :=
  (HasLaw.id (μ := multivariateGaussian μ S))
    |>.measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian hS hc hdom hg_meas hg_Icc hx

/-- Measure-level two-sided Hoeffding–Chernoff concentration on `multivariateGaussian μ S`. -/
theorem measureReal_abs_sum_sub_mean_ge_le_of_multivariateGaussian [Nonempty ι]
    (hS : S.PosSemidef) (hc : 0 < c) (hdom : (Matrix.diagonal (fun i ↦ c * S i i) - S).PosSemidef)
    (hg_meas : ∀ i, Measurable (g i)) (hg_Icc : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1) (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {z | (Fintype.card ι : ℝ) * x ≤
        |∑ i, (g i (z i) - ∫ y, g i y ∂gaussianReal (μ i) (S i i).toNNReal)|} ≤
      2 * Real.exp (-2 * (Fintype.card ι : ℝ) * x ^ 2 / c) :=
  (HasLaw.id (μ := multivariateGaussian μ S))
    |>.measureReal_abs_sum_sub_mean_ge_le_of_multivariateGaussian hS hc hdom hg_meas hg_Icc hx

end CorrelatedSubGaussian

/-! ### Non-vacuity and sharpness witnesses -/

section SharpnessWitnesses

/-- **Non-vacuity and sharpness witness** on `Fin 2` (`Nontrivial (Fin 2)`): exact equality on
independent `S₁ = 1` at `p = (1, 1)` (`1 / 4 = 1 / 4`), exact equality on singular perfectly
correlated `J₂` at `p = (2, 2)` (`1 / 2 = 1 / 2`), and strict failure on `J₂` at `p = (1, 1)`
(`1 / 4 < 1 / 2`) for `f_i = 1_{(-∞, 0]}`. -/
theorem exists_nontrivial_gaussian_holder_sharpness_witness :
    ∃ (S₁ J₂ : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → ℝ → ℝ),
      S₁.PosSemidef ∧ (Matrix.diagonal (fun i ↦ 1 * S₁ i i) - S₁).PosSemidef ∧
      (∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 S₁) =
        ∏ i, (∫ y, (f i y) ^ (1 : ℝ) ∂gaussianReal 0 (S₁ i i).toNNReal) ^ (1 / (1 : ℝ))) ∧
      J₂.PosSemidef ∧ (Matrix.diagonal (fun i ↦ 2 * J₂ i i) - J₂).PosSemidef ∧
      (∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 J₂) =
        ∏ i, (∫ y, (f i y) ^ (2 : ℝ) ∂gaussianReal 0 (J₂ i i).toNNReal) ^ (1 / (2 : ℝ))) ∧
      (∏ i, (∫ y, (f i y) ^ (1 : ℝ) ∂gaussianReal 0 (J₂ i i).toNNReal) ^ (1 / (1 : ℝ)) <
        ∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 J₂)) := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let ind : ℝ → ℝ := (Iic (0 : ℝ)).indicator 1; let f : Fin 2 → ℝ → ℝ := fun _ ↦ ind
  have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Iic
  have hind_int : ∫ y, ind y ∂gaussianReal 0 1 = 1 / 2 := by
    rw [integral_indicator_one measurableSet_Iic, ← cdf_eq_real,
      cdf_gaussianReal_self 0 one_ne_zero]
  have hind_rpow (q : ℝ) (hq : 0 < q) (y : ℝ) : (ind y) ^ q = ind y := by
    by_cases hy : y ∈ Iic (0 : ℝ) <;> simp [ind, hy, Real.zero_rpow hq.ne']
  have hF_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ hind_meas.comp (measurable_euclid_eval i)
  have hS₁_lhs : ∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 S₁) = 1 / 4 := by
    rw [show S₁ = 1 from rfl, show multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2) by
      simpa using multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 2)),
      integral_map (WithLp.measurable_toLp 2 _).aemeasurable hF_meas.aestronglyMeasurable]
    simp only [Fin.prod_univ_two, f]
    have hmp := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).symm
    have hmul_meas : Measurable (fun z : Fin 2 → ℝ ↦ ind (z 0) * ind (z 1)) :=
      (hind_meas.comp (measurable_pi_apply 0)).mul (hind_meas.comp (measurable_pi_apply 1))
    change ∫ z : Fin 2 → ℝ, ind (z 0) * ind (z 1) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 1 / 4
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmul_meas.aestronglyMeasurable]
    simp only [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_zero, Fin.cons_one]
    rw [integral_prod_mul (f := ind) (g := ind), hind_int]; norm_num
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hLL : L * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Lᵀ = J₂ := by
    ext i j; simp [L, J₂, Matrix.mul_apply]
  have hJ₂_psd : J₂.PosSemidef := by
    rw [← hLL, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hJ₂_lhs : ∫ x, (∏ i, f i (x i)) ∂(multivariateGaussian 0 J₂) = 1 / 2 := by
    have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one L 0
    simp only [map_zero, add_zero, hLL] at hmap
    have hL_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ L.toEuclideanLin x) :=
      L.toEuclideanLin.toContinuousLinearMap.measurable
    rw [← hmap, integral_map hL_meas.aemeasurable hF_meas.aestronglyMeasurable]
    have hLz (z : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) : (L.toEuclideanLin z) i = z 0 := by
      change (L *ᵥ z.ofLp) i = z.ofLp 0; simp [L, Matrix.mulVec, dotProduct]
    rw [integral_congr_ae (g := fun z : EuclideanSpace ℝ (Fin 1) ↦ ind (z 0)) (.of_forall fun z ↦ by
      simp only [Fin.prod_univ_two, f, hLz]
      by_cases hz : z 0 ∈ Iic (0 : ℝ) <;> simp [ind, hz])]
    have hmp0 := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one (i := 0)
    rw [← hind_int, ← (by simpa using hmp0.map_eq :
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = gaussianReal 0 1),
      integral_map hmp0.measurable.aemeasurable hind_meas.aestronglyMeasurable]
  refine ⟨S₁, J₂, f, Matrix.PosSemidef.one,
    by rw [show Matrix.diagonal (fun i : Fin 2 ↦ 1 * S₁ i i) - S₁ = 0 by
      ext i j; simp [S₁, Matrix.one_apply]]; exact Matrix.PosSemidef.zero,
    by rw [hS₁_lhs]; simp only [Fin.prod_univ_two, S₁, Matrix.one_apply_eq, Real.toNNReal_one,
      div_one, Real.rpow_one, f, hind_int]; norm_num,
    hJ₂_psd, Matrix.posSemidef_diagonal_sub_of_rowSum_le hJ₂_psd.isHermitian fun i ↦ by simp [J₂],
    by rw [hJ₂_lhs]; simp only [Fin.prod_univ_two, J₂, Matrix.of_apply, Real.toNNReal_one, f]
       simp_rw [hind_rpow 2 two_pos, hind_int]
       rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num,
    by rw [hJ₂_lhs]; simp only [Fin.prod_univ_two, J₂, Matrix.of_apply, Real.toNNReal_one, div_one,
      Real.rpow_one, f, hind_int]; norm_num⟩

end SharpnessWitnesses

end ProbabilityTheory
