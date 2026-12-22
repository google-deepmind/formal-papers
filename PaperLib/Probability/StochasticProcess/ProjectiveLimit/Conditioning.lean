module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Additive Gaussian Convolution and Gaussian Process Bayesian Disintegration

This module develops additive Gaussian Markov kernel convolution and extends canonical
multivariate Gaussian conditioning
(from `TauCeti.Probability.Distributions.Gaussian.Conditional.Basic`)
via Dynkin's $\pi$-$\lambda$ theorem to path-space Bayesian disintegration of canonical Gaussian
processes under both noise-free and additive-Gaussian noisy observations, and proves equivalence
between sequential rank-one and batch matrix updates:

1. **Additive Gaussian Kernel Convolution**:
   `ProbabilityTheory.additiveGaussRealKernel` and
   `ProbabilityTheory.additiveGaussRealKernel_comp_gaussianReal`.
2. **Gaussian Process Bayesian Conditioning (Noise-Free and Noisy)**:
   `ProbabilityTheory.gpCondMean`, `ProbabilityTheory.gpCondCov`,
   `ProbabilityTheory.isCovarianceKernel_gpCondCov`, `ProbabilityTheory.gpCondKernel`,
   `ProbabilityTheory.additiveGaussEvalKernel`,
   `ProbabilityTheory.additiveGaussEvalKernel_comp_gaussianProcessLaw`,
   `ProbabilityTheory.lintegral_additiveGaussEvalKernel_gaussianProcessLaw`, and
   `ProbabilityTheory.lintegral_deterministic_eval_gaussianProcessLaw`.
3. **Sequential Recursive versus Batch Matrix Updates**:
   `ProbabilityTheory.gpSeqCov`, `ProbabilityTheory.gpSeqMean`, `ProbabilityTheory.gpBatchCov`,
   `ProbabilityTheory.gpBatchMean`, `ProbabilityTheory.gpSeqCov_eq_gpBatchCov`,
   `ProbabilityTheory.gpSeqMean_eq_gpBatchMean`, and
   `ProbabilityTheory.isCovarianceKernel_gpBatchCov`.
4. **Concrete Nontrivial Witnesses**:
   `ProbabilityTheory.gpCondCov_self_pos_of_pos`, `ProbabilityTheory.gpCond_linearKernel_witness`,
   and `ProbabilityTheory.gpSeq_eq_gpBatch_twoPoint_witness`.

## Main declarations

* `ProbabilityTheory.additiveGaussRealKernel`, `ProbabilityTheory.additiveGaussRealKernel_def`,
  `ProbabilityTheory.additiveGaussRealKernel_apply`,
  `ProbabilityTheory.additiveGaussRealKernel_comp_gaussianReal`.
* `ProbabilityTheory.gpCondMean`, `ProbabilityTheory.gpCondMean_def`,
  `ProbabilityTheory.gpCondCov`, `ProbabilityTheory.gpCondCov_def`,
  `ProbabilityTheory.gpCondMean_self_zero`, `ProbabilityTheory.gpCondCov_self_zero`,
  `ProbabilityTheory.isCovarianceKernel_gpCondCov`,
  `ProbabilityTheory.measurable_gaussianProcessLaw_gpCond`,
  `ProbabilityTheory.gpCondKernel`, `ProbabilityTheory.gpCondKernel_def`,
  `ProbabilityTheory.gpCondKernel_apply`,
  `ProbabilityTheory.additiveGaussEvalKernel`, `ProbabilityTheory.additiveGaussEvalKernel_def`,
  `ProbabilityTheory.additiveGaussEvalKernel_apply`,
  `ProbabilityTheory.additiveGaussEvalKernel_zero`,
  `ProbabilityTheory.additiveGaussEvalKernel_comp_gaussianProcessLaw`,
  `ProbabilityTheory.lintegral_additiveGaussEvalKernel_gaussianProcessLaw`,
  `ProbabilityTheory.lintegral_deterministic_eval_gaussianProcessLaw`.
* `ProbabilityTheory.gpSeqCov`, `ProbabilityTheory.gpSeqMean`,
  `ProbabilityTheory.gpBatchCov`, `ProbabilityTheory.gpBatchCov_def`,
  `ProbabilityTheory.gpBatchMean`, `ProbabilityTheory.gpBatchMean_def`,
  `ProbabilityTheory.gpSeqCov_eq_gpBatchCov`, `ProbabilityTheory.gpSeqMean_eq_gpBatchMean`,
  `ProbabilityTheory.isCovarianceKernel_gpBatchCov`.
* `ProbabilityTheory.gpCondCov_self_pos_of_pos`, `ProbabilityTheory.gpCond_linearKernel_witness`,
  `ProbabilityTheory.gpSeq_eq_gpBatch_twoPoint_witness`.

## References

* Jared Culbertson, Kirk Sturtz, *Bayesian machine learning via category theory*,
  arXiv:1312.1445 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open Complex Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Additive Gaussian Markov kernel convolution -/

section GaussianConvolution

/-- Additive real Gaussian Markov kernel `y ↦ gaussianReal y v` with noise variance `v : ℝ≥0`. -/
noncomputable def additiveGaussRealKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  Kernel.mk (fun y ↦ gaussianReal y v)
    (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))

/-- Unfolded definition of `additiveGaussRealKernel`. -/
theorem additiveGaussRealKernel_def (v : ℝ≥0) :
    additiveGaussRealKernel v =
      Kernel.mk (fun y ↦ gaussianReal y v)
        (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)) := rfl

/-- Evaluation of `additiveGaussRealKernel v` at `y : ℝ`. -/
@[simp, grind =]
theorem additiveGaussRealKernel_apply (v : ℝ≥0) (y : ℝ) :
    additiveGaussRealKernel v y = gaussianReal y v := rfl

/-- `additiveGaussRealKernel v` is a Markov kernel. -/
instance instIsMarkovKernelAdditiveGaussRealKernel (v : ℝ≥0) :
    IsMarkovKernel (additiveGaussRealKernel v) where
  isProbabilityMeasure y := by rw [additiveGaussRealKernel_apply]; infer_instance

/-- **Gaussian Kernel Convolution**: composing `additiveGaussRealKernel v` with `gaussianReal m u`
yields `gaussianReal m (u + v)`. -/
theorem additiveGaussRealKernel_comp_gaussianReal (m : ℝ) (u v : ℝ≥0) :
    additiveGaussRealKernel v ∘ₘ gaussianReal m u = gaussianReal m (u + v) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← Measure.snd_compProd, Measure.snd, charFun_apply,
    integral_map measurable_snd.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hint : Integrable (fun p : ℝ × ℝ ↦ cexp (⟪p.2, t⟫ * I))
      (gaussianReal m u ⊗ₘ additiveGaussRealKernel v) :=
    (integrable_const (1 : ℝ)).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p ↦ by simp only [Complex.norm_exp_ofReal_mul_I, norm_one, le_rfl])
  rw [Measure.integral_compProd hint]
  have hinner : ∀ y : ℝ, ∫ z, cexp (⟪z, t⟫ * I) ∂(additiveGaussRealKernel v y) =
      cexp (-((v : ℂ) * (t : ℂ) ^ 2 / 2)) * cexp (⟪y, t⟫ * I) := fun y ↦ by
    rw [← charFun_apply, additiveGaussRealKernel_apply, charFun_gaussianReal, ← Complex.exp_add]
    congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul, ← charFun_apply, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1; push_cast; ring

end GaussianConvolution

/-! ### Gaussian process Bayesian conditioning (unified noise-free and noisy) -/

section GaussianProcessConditioning

variable {T : Type*}

private lemma inv_of_unique_apply (c : ℝ) : (Matrix.of fun _ _ : Unit ↦ c)⁻¹ () () = c⁻¹ := by
  by_cases hc : c = 0
  · subst hc
    rw [show (Matrix.of fun _ _ : Unit ↦ (0 : ℝ)) = 0 by ext i j; rfl, Matrix.inv_zero]; simp
  · have hdet : IsUnit (Matrix.of fun _ _ : Unit ↦ c).det := by
      rw [Matrix.det_unique]; exact isUnit_iff_ne_zero.mpr hc
    have hmul := congrFun (congrFun
      (Matrix.mul_nonsing_inv (Matrix.of fun _ _ : Unit ↦ c) hdet) ()) ()
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul

private noncomputable def unitEuclidEquiv : EuclideanSpace ℝ Unit ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Unit → ℝ)).symm.trans (MeasurableEquiv.funUnique Unit ℝ)

private lemma inner_sumEquivProd_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ (ι ⊕ κ)) :
    ⟪EuclideanSpace.sumEquivProd.symm (u, v), t⟫ =
      ⟪u, (EuclideanSpace.sumEquivProd t).1⟫ + ⟪v, (EuclideanSpace.sumEquivProd t).2⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]
  rfl

private def gpBlockMat (K : T → T → ℝ) (x : T) (τ : ℝ) (I : Finset T) :
    Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.of fun i j : I ↦ K i j) (Matrix.of fun (i : I) (_ : Unit) ↦ K i x)
    (Matrix.of fun (_ : Unit) (j : I) ↦ K x j) (Matrix.of fun _ _ : Unit ↦ K x x + τ)

/-- Posterior mean function of a Gaussian process `(m, K)` conditioned on observing `y` at `x` with
additive noise variance `τ ≥ 0`. -/
noncomputable def gpCondMean (m : T → ℝ) (K : T → T → ℝ) (x : T) (τ y : ℝ) (z : T) : ℝ :=
  m z + (K z x / (K x x + τ)) * (y - m x)

/-- Definitional expansion of `gpCondMean`. -/
theorem gpCondMean_def (m : T → ℝ) (K : T → T → ℝ) (x : T) (τ y : ℝ) (z : T) :
    gpCondMean m K x τ y z = m z + (K z x / (K x x + τ)) * (y - m x) := rfl

/-- Posterior covariance kernel of a Gaussian process with prior covariance `K` conditioned at `x`
with additive noise variance `τ ≥ 0`. -/
noncomputable def gpCondCov (K : T → T → ℝ) (x : T) (τ : ℝ) (w z : T) : ℝ :=
  K w z - K w x * K x z / (K x x + τ)

/-- Definitional expansion of `gpCondCov`. -/
theorem gpCondCov_def (K : T → T → ℝ) (x : T) (τ : ℝ) (w z : T) :
    gpCondCov K x τ w z = K w z - K w x * K x z / (K x x + τ) := rfl

/-- Under noise-free conditioning (`τ = 0`) with `K x x ≠ 0`, `gpCondMean m K x 0 y x = y`. -/
@[simp]
theorem gpCondMean_self_zero (m : T → ℝ) (K : T → T → ℝ) {x : T} (hx : K x x ≠ 0) (y : ℝ) :
    gpCondMean m K x 0 y x = y := by
  simp [gpCondMean, div_self hx]

/-- Under noise-free conditioning (`τ = 0`) with `K x x ≠ 0`, `gpCondCov K x 0 x x = 0`. -/
@[simp]
theorem gpCondCov_self_zero (K : T → T → ℝ) {x : T} (hx : K x x ≠ 0) :
    gpCondCov K x 0 x x = 0 := by
  rw [gpCondCov, add_zero, mul_div_cancel_right₀ _ hx, sub_self]

private lemma posSemidef_gpBlockMat {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : T) {τ : ℝ} (hτ : 0 ≤ τ) (I : Finset T) : (gpBlockMat K x τ I).PosSemidef := by
  classical
  let J : Finset T := insert x I
  let g : I ⊕ Unit → J := Sum.elim (fun i ↦ ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
    (fun _ ↦ ⟨x, Finset.mem_insert_self x I⟩)
  let N : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ := Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ : Unit ↦ τ)
  have hN : N.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext a b; cases a <;> cases b <;> simp [N, Matrix.conjTranspose_apply]
    · have hquad : star v ⬝ᵥ N *ᵥ v = τ * (v (Sum.inr ())) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, star_trivial,
          N, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, Fintype.sum_unique, mul_zero]; ring
      rw [hquad]; exact mul_nonneg hτ (sq_nonneg _)
  have heq : gpBlockMat K x τ I = (Matrix.of fun a b : J ↦ K a b).submatrix g g + N := by
    ext a b; cases a <;> cases b <;> simp [gpBlockMat, g, N]
  exact heq ▸ ((hK J).submatrix g).add hN

private lemma posDef_gpBlockMat_submatrix_inr (K : T → T → ℝ) (x : T) {τ : ℝ}
    (hpos : 0 < K x x + τ) (I : Finset T) :
    ((gpBlockMat K x τ I).submatrix Sum.inr Sum.inr).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext a b; simp [gpBlockMat, Matrix.conjTranspose_apply]
  · have hv0 : v () ≠ 0 := fun h ↦ hv (by ext u; cases u; exact h)
    have hq : star v ⬝ᵥ ((gpBlockMat K x τ I).submatrix Sum.inr Sum.inr) *ᵥ v =
        (K x x + τ) * (v ()) ^ 2 := by
      simp [gpBlockMat, dotProduct, Matrix.mulVec]; ring
    rw [hq]; exact mul_pos hpos (sq_pos_of_ne_zero hv0)

private lemma gpBlock_gaussianCondCov_eq (K : T → T → ℝ) (x : T) {τ : ℝ} (hpos : 0 < K x x + τ)
    (I : Finset T) :
    (gpBlockMat K x τ I).gaussianCondCov = Matrix.of fun i j : I ↦ gpCondCov K x τ i j := by
  have hsub : (gpBlockMat K x τ I).submatrix Sum.inr Sum.inr =
      Matrix.of fun _ _ : Unit ↦ K x x + τ := by ext a b; rfl
  rw [Matrix.gaussianCondCov_of_posDef (posDef_gpBlockMat_submatrix_inr K x hpos I), hsub]
  ext i j
  simp only [gpBlockMat, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.of_apply, Fintype.sum_unique, PUnit.default_eq_unit,
    inv_of_unique_apply, gpCondCov, div_eq_mul_inv]
  ring

/-- **Positive Semidefiniteness of the GP Posterior Covariance Kernel**: whenever `K` is a
covariance kernel, `0 ≤ τ`, and `0 < K x x + τ`, `gpCondCov K x τ` is a covariance kernel. -/
theorem isCovarianceKernel_gpCondCov {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    {x : T} {τ : ℝ} (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) :
    IsCovarianceKernel (gpCondCov K x τ) := fun I ↦ by
  classical
  rw [← gpBlock_gaussianCondCov_eq K x hpos I]
  exact (posSemidef_gpBlockMat hK x hτ I).gaussianCondCov

/-- Measurability of `y ↦ gaussianProcessLaw (gpCondMean m K x τ y) (gpCondCov K x τ) _` as a map
`ℝ → Measure (T → ℝ)` via Dynkin's $\pi$-$\lambda$ criterion on `measurableCylinders`. -/
theorem measurable_gaussianProcessLaw_gpCond (m : T → ℝ) (K : T → T → ℝ)
    (hK : IsCovarianceKernel K) (x : T) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) :
    Measurable (fun y : ℝ ↦ gaussianProcessLaw (gpCondMean m K x τ y) (gpCondCov K x τ)
      (isCovarianceKernel_gpCondCov hK hτ hpos)) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders fun s hs ↦ ?_
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  simp_rw [gaussianProcessLaw_cylinder _ _ _ I hS, gaussianProjectiveFamily_def,
    Measure.map_apply (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable hS]
  have hmean : Measurable (fun y : ℝ ↦ toLp 2 (I.restrict (gpCondMean m K x τ y))) := by
    refine (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp (Measurable.of_eval fun i ↦ ?_)
    simp only [Finset.restrict_def, gpCondMean]; fun_prop
  exact (Measure.measurable_coe ((MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable hS)).comp
    (measurable_multivariateGaussian.comp (hmean.prodMk measurable_const))

/-- **Gaussian Process Conditional Markov Kernel**: maps an observed value `y : ℝ` at `x` with
noise variance `τ ≥ 0` (`0 < K x x + τ`) to the posterior Gaussian process law on `T → ℝ`. -/
noncomputable def gpCondKernel (m : T → ℝ) (K : T → T → ℝ) (hK : IsCovarianceKernel K)
    (x : T) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) : Kernel ℝ (T → ℝ) :=
  Kernel.mk (fun y ↦ gaussianProcessLaw (gpCondMean m K x τ y) (gpCondCov K x τ)
    (isCovarianceKernel_gpCondCov hK hτ hpos))
    (measurable_gaussianProcessLaw_gpCond m K hK x τ hτ hpos)

/-- Unfolded definition of `gpCondKernel`. -/
theorem gpCondKernel_def (m : T → ℝ) (K : T → T → ℝ) (hK : IsCovarianceKernel K)
    (x : T) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) :
    gpCondKernel m K hK x τ hτ hpos =
      Kernel.mk (fun y ↦ gaussianProcessLaw (gpCondMean m K x τ y) (gpCondCov K x τ)
        (isCovarianceKernel_gpCondCov hK hτ hpos))
        (measurable_gaussianProcessLaw_gpCond m K hK x τ hτ hpos) := rfl

/-- Evaluation of `gpCondKernel` at `y : ℝ`. -/
@[simp, grind =]
theorem gpCondKernel_apply (m : T → ℝ) (K : T → T → ℝ) (hK : IsCovarianceKernel K)
    (x : T) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) (y : ℝ) :
    gpCondKernel m K hK x τ hτ hpos y =
      gaussianProcessLaw (gpCondMean m K x τ y) (gpCondCov K x τ)
        (isCovarianceKernel_gpCondCov hK hτ hpos) := rfl

/-- `gpCondKernel` is a Markov kernel. -/
instance instIsMarkovKernelGpCondKernel (m : T → ℝ) (K : T → T → ℝ) (hK : IsCovarianceKernel K)
    (x : T) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) :
    IsMarkovKernel (gpCondKernel m K hK x τ hτ hpos) where
  isProbabilityMeasure y := by rw [gpCondKernel_apply]; infer_instance

/-- Additive Gaussian observation kernel on path space `T → ℝ`, sending `f` to
`gaussianReal (f x) v`. -/
noncomputable def additiveGaussEvalKernel (x : T) (v : ℝ≥0) : Kernel (T → ℝ) ℝ :=
  (additiveGaussRealKernel v).comap (fun f : T → ℝ ↦ f x) (measurable_pi_apply x)

/-- Unfolded definition of `additiveGaussEvalKernel`. -/
theorem additiveGaussEvalKernel_def (x : T) (v : ℝ≥0) :
    additiveGaussEvalKernel x v =
      (additiveGaussRealKernel v).comap (fun f : T → ℝ ↦ f x) (measurable_pi_apply x) := rfl

/-- Evaluation of `additiveGaussEvalKernel x v` at `f : T → ℝ`. -/
@[simp, grind =]
theorem additiveGaussEvalKernel_apply (x : T) (v : ℝ≥0) (f : T → ℝ) :
    additiveGaussEvalKernel x v f = gaussianReal (f x) v := rfl

/-- Zero noise specializes `additiveGaussEvalKernel x 0` to deterministic evaluation at `x`. -/
@[simp]
theorem additiveGaussEvalKernel_zero (x : T) :
    additiveGaussEvalKernel x 0 =
      Kernel.deterministic (fun g : T → ℝ ↦ g x) (measurable_pi_apply x) := by
  ext f s hs
  rw [additiveGaussEvalKernel_apply, gaussianReal_zero_var, Kernel.deterministic_apply]

/-- `additiveGaussEvalKernel x v` is a Markov kernel. -/
instance instIsMarkovKernelAdditiveGaussEvalKernel (x : T) (v : ℝ≥0) :
    IsMarkovKernel (additiveGaussEvalKernel x v) where
  isProbabilityMeasure f := by rw [additiveGaussEvalKernel_apply]; infer_instance

/-- **Marginal Observation Law**: pushing `gaussianProcessLaw m K hK` through
`additiveGaussEvalKernel x v` produces `gaussianReal (m x) ((K x x).toNNReal + v)`. -/
theorem additiveGaussEvalKernel_comp_gaussianProcessLaw (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : T) (v : ℝ≥0) :
    additiveGaussEvalKernel x v ∘ₘ gaussianProcessLaw m K hK =
      gaussianReal (m x) ((K x x).toNNReal + v) := by
  have hcomp : additiveGaussEvalKernel x v ∘ₘ gaussianProcessLaw m K hK =
      additiveGaussRealKernel v ∘ₘ ((gaussianProcessLaw m K hK).map (fun f ↦ f x)) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map ((additiveGaussRealKernel v).measurable_coe hs) (measurable_pi_apply x)]
    rfl
  rw [hcomp, map_eval_gaussianProcessLaw, additiveGaussRealKernel_comp_gaussianReal]

private lemma gp_noisy_proj_law [DecidableEq T] (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : T) (v : ℝ≥0) (I : Finset T) :
    let J := insert x I; let hxJ : x ∈ J := Finset.mem_insert_self x I
    let hIJ : I ⊆ J := Finset.subset_insert x I
    let κ_eval := (additiveGaussRealKernel v).comap
      (fun w : EuclideanSpace ℝ J ↦ w.ofLp ⟨x, hxJ⟩) (by fun_prop)
    ((multivariateGaussian (toLp 2 (J.restrict m)) (Matrix.of fun i j : J ↦ K i j)) ⊗ₘ κ_eval).map
        (fun p ↦ EuclideanSpace.sumEquivProd.symm
          (EuclideanSpace.restrict₂ hIJ p.1, unitEuclidEquiv.symm p.2)) =
      multivariateGaussian
        (EuclideanSpace.sumEquivProd.symm
          (toLp 2 (I.restrict m), toLp 2 (fun _ : Unit ↦ m x)))
        (gpBlockMat K x v I) := by
  intro J hxJ hIJ κ_eval
  let μ_J := toLp 2 (J.restrict m)
  let K_J : Matrix J J ℝ := Matrix.of fun i j ↦ K i j
  let φ : EuclideanSpace ℝ J × ℝ → EuclideanSpace ℝ (I ⊕ Unit) := fun p ↦
    EuclideanSpace.sumEquivProd.symm (EuclideanSpace.restrict₂ hIJ p.1, unitEuclidEquiv.symm p.2)
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := I) (κ := Unit)).symm.continuous.measurable.comp
      (((EuclideanSpace.restrict₂ hIJ).continuous.measurable.comp measurable_fst).prodMk
        (unitEuclidEquiv.symm.measurable.comp measurable_snd))
  let A : Matrix (I ⊕ Unit) J ℝ := Matrix.of fun a j ↦ match a with
    | Sum.inl i => if j = ⟨i.val, hIJ i.property⟩ then 1 else 0
    | Sum.inr () => if j = ⟨x, hxJ⟩ then 1 else 0
  have hAw : ∀ w : EuclideanSpace ℝ J, Matrix.toEuclideanLin A w =
      EuclideanSpace.sumEquivProd.symm
        (EuclideanSpace.restrict₂ hIJ w, unitEuclidEquiv.symm (w.ofLp ⟨x, hxJ⟩)) := fun w ↦ by
    ext a; cases a with
    | inl i => simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    | inr u =>
      cases u
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; rfl
  have hAμ : Matrix.toEuclideanLin A μ_J =
      EuclideanSpace.sumEquivProd.symm
        (toLp 2 (I.restrict m), toLp 2 (fun _ : Unit ↦ m x)) := by
    rw [hAw]; ext a; cases a <;> simp [μ_J, unitEuclidEquiv]
  have hAK : A * K_J * Aᵀ + Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ : Unit ↦ (v : ℝ)) =
      gpBlockMat K x v I := by
    ext a b; cases a <;> cases b <;> simp [A, K_J, gpBlockMat, Matrix.mul_apply]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hφ_meas.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)),
    charFun_multivariateGaussian (posSemidef_gpBlockMat hK x v.coe_nonneg I)]
  have hint : Integrable (fun p : EuclideanSpace ℝ J × ℝ ↦ cexp (⟪φ p, t⟫ * Complex.I))
      (multivariateGaussian μ_J K_J ⊗ₘ κ_eval) :=
    (integrable_const (1 : ℝ)).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p ↦ by simp only [Complex.norm_exp_ofReal_mul_I, norm_one, le_rfl])
  rw [Measure.integral_compProd hint]
  let t₁ := (EuclideanSpace.sumEquivProd t).1
  let s := ((EuclideanSpace.sumEquivProd t).2).ofLp ()
  have hinner : ∀ w : EuclideanSpace ℝ J, ∫ y, cexp (⟪φ (w, y), t⟫ * Complex.I) ∂(κ_eval w) =
      cexp (-((v : ℂ) * (s : ℂ) ^ 2 / 2)) *
        cexp (⟪Matrix.toEuclideanLin A w, t⟫ * Complex.I) := fun w ↦ by
    have hsplit : ∀ y : ℝ, cexp (⟪φ (w, y), t⟫ * Complex.I) =
        cexp (⟪EuclideanSpace.restrict₂ hIJ w, t₁⟫ * Complex.I) *
          cexp (⟪y, s⟫ * Complex.I) := fun y ↦ by
      rw [← Complex.exp_add]; congr 1
      change (⟪EuclideanSpace.sumEquivProd.symm
        (EuclideanSpace.restrict₂ hIJ w, unitEuclidEquiv.symm y), t⟫ : ℂ) * Complex.I = _
      rw [inner_sumEquivProd_symm]
      have h2 : ⟪unitEuclidEquiv.symm y, (EuclideanSpace.sumEquivProd t).2⟫ = ⟪y, s⟫ := by
        simp [PiLp.inner_apply, unitEuclidEquiv, s]
      rw [h2]; push_cast; ring
    simp_rw [hsplit]; rw [integral_const_mul, ← charFun_apply]
    change cexp (⟪EuclideanSpace.restrict₂ hIJ w, t₁⟫ * Complex.I) *
        charFun (gaussianReal (w.ofLp ⟨x, hxJ⟩) v) s = _
    rw [charFun_gaussianReal, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hAw_t : ⟪Matrix.toEuclideanLin A w, t⟫ =
        ⟪EuclideanSpace.restrict₂ hIJ w, t₁⟫ + w.ofLp ⟨x, hxJ⟩ * s := by
      rw [hAw, inner_sumEquivProd_symm]
      have h2 : ⟪unitEuclidEquiv.symm (w.ofLp ⟨x, hxJ⟩), (EuclideanSpace.sumEquivProd t).2⟫ =
          w.ofLp ⟨x, hxJ⟩ * s := by
        simp [PiLp.inner_apply, unitEuclidEquiv, s, mul_comm]
      rw [h2]
    rw [hAw_t]; push_cast; ring
  simp_rw [hinner]; rw [integral_const_mul]
  have hmapA : (multivariateGaussian μ_J K_J).map (fun w ↦ Matrix.toEuclideanLin A w + 0) =
      multivariateGaussian (Matrix.toEuclideanLin A μ_J + 0) (A * K_J * A.transpose) :=
    TauCeti.Probability.map_affine_multivariateGaussian μ_J (hK J) A 0
  simp only [add_zero] at hmapA
  have hintA : ∫ w, cexp (⟪Matrix.toEuclideanLin A w, t⟫ * Complex.I)
        ∂(multivariateGaussian μ_J K_J) =
      charFun (multivariateGaussian
        (EuclideanSpace.sumEquivProd.symm
          (toLp 2 (I.restrict m), toLp 2 (fun _ : Unit ↦ m x)))
        (A * K_J * Aᵀ)) t := by
    rw [← hAμ, ← hmapA, charFun_apply,
      integral_map (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.measurable.aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))]
  have hAKA : (A * K_J * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hK J).mul_mul_conjTranspose_same A
  rw [hintA, charFun_multivariateGaussian hAKA, ← Complex.exp_add]; congr 1
  have hquad : t.ofLp ⬝ᵥ gpBlockMat K x v I *ᵥ t.ofLp =
      t.ofLp ⬝ᵥ (A * K_J * Aᵀ) *ᵥ t.ofLp + (v : ℝ) * s ^ 2 := by
    rw [← hAK, Matrix.add_mulVec, dotProduct_add]; congr 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Fintype.sum_unique, mul_zero, s]
    change (t.ofLp (Sum.inr ())) * ((v : ℝ) * t.ofLp (Sum.inr ())) =
      (v : ℝ) * (((EuclideanSpace.sumEquivProd t).2).ofLp ()) ^ 2
    have hts : ((EuclideanSpace.sumEquivProd t).2).ofLp () = t.ofLp (Sum.inr ()) := rfl
    rw [hts]; ring
  rw [hquad]; push_cast; ring

private lemma gp_cylinder_disintegration (m : T → ℝ) {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : T) (v : ℝ≥0) (hpos : 0 < K x x + (v : ℝ)) (I : Finset T)
    {S : Set (I → ℝ)} (hS : MeasurableSet S) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ f in cylinder I S, additiveGaussEvalKernel x v f B ∂(gaussianProcessLaw m K hK) =
      ∫⁻ y in B, gpCondKernel m K hK x v v.coe_nonneg hpos y (cylinder I S)
        ∂(gaussianReal (m x) ((K x x).toNNReal + v)) := by
  classical
  let e_I := (MeasurableEquiv.toLp 2 (I → ℝ)).symm
  let μ₁ := toLp 2 (I.restrict m); let μ₂ := toLp 2 (fun _ : Unit ↦ m x)
  let μ_blk : EuclideanSpace ℝ (I ⊕ Unit) := EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)
  let S_blk : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ := gpBlockMat K x v I
  have hS_blk : S_blk.PosSemidef := posSemidef_gpBlockMat hK x v.coe_nonneg I
  have hS₂₂_pd : (S_blk.submatrix Sum.inr Sum.inr).PosDef :=
    posDef_gpBlockMat_submatrix_inr K x hpos I
  have hS₂₂_psd : (S_blk.submatrix Sum.inr Sum.inr).PosSemidef := hS₂₂_pd.posSemidef
  let E_set : Set (EuclideanSpace ℝ (I ⊕ Unit)) :=
    EuclideanSpace.sumEquivProd ⁻¹' ((e_I ⁻¹' S) ×ˢ (unitEuclidEquiv ⁻¹' B))
  have hE_meas : MeasurableSet E_set :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := I) (κ := Unit)).continuous.measurable
      ((e_I.measurable hS).prod (unitEuclidEquiv.measurable hB))
  have h_eu_map :
      (multivariateGaussian (EuclideanSpace.sumEquivProd μ_blk).2
        (S_blk.submatrix Sum.inr Sum.inr)).map unitEuclidEquiv =
        gaussianReal (m x) ((K x x).toNNReal + v) := by
    have hnn : (K x x + (v : ℝ)).toNNReal = (K x x).toNNReal + v := by
      ext; simp [max_eq_left (hK.diag_nonneg x), max_eq_left hpos.le]
    have hμ₂ : (EuclideanSpace.sumEquivProd μ_blk).2 = μ₂ := by
      simp [μ_blk]
    have heu : ⇑unitEuclidEquiv = fun z : EuclideanSpace ℝ Unit ↦ z.ofLp () := rfl
    rw [hμ₂, heu]
    simpa [μ₂, S_blk, gpBlockMat, hnn] using
      (measurePreserving_eval_multivariateGaussian (μ := μ₂) hS₂₂_psd (i := ())).map_eq
  have h_cond_eq : ∀ z : EuclideanSpace ℝ Unit,
      gpCondKernel m K hK x v v.coe_nonneg hpos (unitEuclidEquiv z) (cylinder I S) =
        μ_blk.gaussianCondKernel S_blk z (e_I ⁻¹' S) := fun z ↦ by
    rw [gpCondKernel_apply, gaussianProcessLaw_cylinder _ _ _ I hS, gaussianProjectiveFamily_def,
      Measure.map_apply e_I.measurable hS, EuclideanSpace.gaussianCondKernel_apply]
    have hmean : toLp 2 (I.restrict (gpCondMean m K x v (unitEuclidEquiv z))) =
        μ_blk.gaussianCondMean S_blk z := by
      have hsub : S_blk.submatrix Sum.inr Sum.inr = Matrix.of fun _ _ : Unit ↦ K x x + (v : ℝ) := by
        ext a b; rfl
      rw [EuclideanSpace.gaussianCondMean_of_posDef μ_blk hS₂₂_pd z, hsub]
      have hμ_blk : EuclideanSpace.sumEquivProd μ_blk = (μ₁, μ₂) := by simp [μ_blk]
      rw [hμ_blk]
      ext i
      simp only [WithLp.ofLp_add, Finset.restrict_def, gpCondMean, μ₁, μ₂, S_blk, gpBlockMat,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, PUnit.default_eq_unit, inv_of_unique_apply,
        Fintype.sum_unique, unitEuclidEquiv, MeasurableEquiv.trans_apply,
        MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.funUnique_apply, WithLp.ofLp_sub,
        Pi.sub_apply, Pi.add_apply, div_eq_mul_inv]
    rw [hmean, gpBlock_gaussianCondCov_eq K x hpos I]
  have hRHS : ∫⁻ y in B, gpCondKernel m K hK x v v.coe_nonneg hpos y (cylinder I S)
        ∂(gaussianReal (m x) ((K x x).toNNReal + v)) =
      (multivariateGaussian μ_blk S_blk) E_set := by
    rw [← h_eu_map, setLIntegral_map hB ((gpCondKernel m K hK x v v.coe_nonneg hpos).measurable_coe
      (hS.cylinder I)) unitEuclidEquiv.measurable]
    simp_rw [h_cond_eq]
    rw [← Measure.compProd_apply_prod (unitEuclidEquiv.measurable hB) (e_I.measurable hS),
      ← EuclideanSpace.map_snd_fst_multivariateGaussian μ_blk hS_blk,
      Measure.map_apply (by fun_prop) ((unitEuclidEquiv.measurable hB).prod (e_I.measurable hS))]
    congr 1; ext z; simp [E_set, and_comm]
  let J := insert x I; have hxJ : x ∈ J := Finset.mem_insert_self x I
  have hIJ : I ⊆ J := Finset.subset_insert x I
  let κ_eval := (additiveGaussRealKernel v).comap
    (fun w : EuclideanSpace ℝ J ↦ w.ofLp ⟨x, hxJ⟩) (by fun_prop)
  let φ : EuclideanSpace ℝ J × ℝ → EuclideanSpace ℝ (I ⊕ Unit) := fun p ↦
    EuclideanSpace.sumEquivProd.symm (EuclideanSpace.restrict₂ hIJ p.1, unitEuclidEquiv.symm p.2)
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := I) (κ := Unit)).symm.continuous.measurable.comp
      (((EuclideanSpace.restrict₂ hIJ).continuous.measurable.comp measurable_fst).prodMk
        (unitEuclidEquiv.symm.measurable.comp measurable_snd))
  have hLHS : ∫⁻ f in cylinder I S, additiveGaussEvalKernel x v f B
        ∂(gaussianProcessLaw m K hK) =
      ((multivariateGaussian (toLp 2 (J.restrict m)) (Matrix.of fun i j : J ↦ K i j) ⊗ₘ
          κ_eval).map φ) E_set := by
    let SJ : Set (J → ℝ) := Finset.restrict₂ (π := fun _ : T ↦ ℝ) hIJ ⁻¹' S
    let g : (J → ℝ) → ℝ≥0∞ := fun w ↦ gaussianReal (w ⟨x, hxJ⟩) v B
    have hg : Measurable g :=
      ((additiveGaussRealKernel v).measurable_coe hB).comp (measurable_pi_apply (⟨x, hxJ⟩ : J))
    have hset_meas : MeasurableSet SJ := (Finset.measurable_restrict₂ hIJ) hS
    change ∫⁻ f in Finset.restrict (π := fun _ : T ↦ ℝ) J ⁻¹' SJ,
      additiveGaussEvalKernel x v f B ∂(gaussianProcessLaw m K hK) = _
    have hstep1 : ∫⁻ f in Finset.restrict (π := fun _ : T ↦ ℝ) J ⁻¹' SJ,
          additiveGaussEvalKernel x v f B ∂(gaussianProcessLaw m K hK) =
        ∫⁻ w in SJ, g w ∂(gaussianProjectiveFamily m K J) := by
      rw [← map_restrict_gaussianProcessLaw m K hK J,
        setLIntegral_map hset_meas hg (Finset.measurable_restrict J)]; rfl
    rw [hstep1, gaussianProjectiveFamily_def,
      setLIntegral_map hset_meas hg (MeasurableEquiv.toLp 2 (J → ℝ)).symm.measurable]
    change ∫⁻ w in EuclideanSpace.restrict₂ hIJ ⁻¹' (e_I ⁻¹' S),
      g ((MeasurableEquiv.toLp 2 (J → ℝ)).symm w) ∂_ = _
    have hgI_meas : MeasurableSet (EuclideanSpace.restrict₂ hIJ ⁻¹' (e_I ⁻¹' S)) :=
      (EuclideanSpace.restrict₂ hIJ).continuous.measurable (e_I.measurable hS)
    have hcomp_prod : ∫⁻ w in EuclideanSpace.restrict₂ hIJ ⁻¹' (e_I ⁻¹' S),
          g ((MeasurableEquiv.toLp 2 (J → ℝ)).symm w)
          ∂(multivariateGaussian (toLp 2 (J.restrict m)) (Matrix.of fun i j : J ↦ K i j)) =
        (multivariateGaussian (toLp 2 (J.restrict m)) (Matrix.of fun i j : J ↦ K i j) ⊗ₘ κ_eval)
          ((EuclideanSpace.restrict₂ hIJ ⁻¹' (e_I ⁻¹' S)) ×ˢ B) := by
      rw [Measure.compProd_apply_prod hgI_meas hB]; rfl
    rw [hcomp_prod, Measure.map_apply hφ_meas hE_meas]
    congr 1
  rw [hLHS, gp_noisy_proj_law m hK x v I, hRHS]

/-- **Noisy Gaussian Process Bayesian Disintegration**: for any covariance kernel `K`, location `x`,
noise variance `v : ℝ≥0` with `0 < K x x + v`, and measurable sets `A ⊆ (T → ℝ)`, `B ⊆ ℝ`,
integrating `additiveGaussEvalKernel x v` over `A` against the prior equals integrating
`gpCondKernel` over `B` against the marginal observation law
`gaussianReal (m x) ((K x x).toNNReal + v)`. -/
theorem lintegral_additiveGaussEvalKernel_gaussianProcessLaw (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : T) (v : ℝ≥0) (hpos : 0 < K x x + (v : ℝ))
    {A : Set (T → ℝ)} (hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ f in A, additiveGaussEvalKernel x v f B ∂(gaussianProcessLaw m K hK) =
      ∫⁻ y in B, gpCondKernel m K hK x v v.coe_nonneg hpos y A
        ∂(gaussianReal (m x) ((K x x).toNNReal + v)) := by
  let μ₁ := (gaussianProcessLaw m K hK).withDensity (fun f ↦ additiveGaussEvalKernel x v f B)
  let μ₂ := gpCondKernel m K hK x v v.coe_nonneg hpos ∘ₘ
    ((gaussianReal (m x) ((K x x).toNNReal + v)).restrict B)
  have hμ₁ : ∀ {s}, MeasurableSet s →
      μ₁ s = ∫⁻ f in s, additiveGaussEvalKernel x v f B ∂(gaussianProcessLaw m K hK) :=
    fun hs ↦ withDensity_apply _ hs
  have hμ₂ : ∀ {s}, MeasurableSet s → μ₂ s = ∫⁻ y in B,
      gpCondKernel m K hK x v v.coe_nonneg hpos y s ∂(gaussianReal (m x) ((K x x).toNNReal + v)) :=
    fun hs ↦ Measure.bind_apply hs (Kernel.aemeasurable _)
  have hμ₁_univ : μ₁ univ = gaussianReal (m x) ((K x x).toNNReal + v) B := by
    rw [hμ₁ MeasurableSet.univ, Measure.restrict_univ,
      ← Measure.bind_apply hB (Kernel.aemeasurable _)]
    exact congrArg (fun ν : Measure ℝ ↦ ν B)
      (additiveGaussEvalKernel_comp_gaussianProcessLaw m hK x v)
  have hμ₂_univ : μ₂ univ = gaussianReal (m x) ((K x x).toNNReal + v) B := by
    rw [hμ₂ MeasurableSet.univ]; simp only [measure_univ, setLIntegral_const, one_mul]
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨hμ₁_univ ▸ measure_lt_top _ _⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨hμ₂_univ ▸ measure_lt_top _ _⟩
  have hEq : μ₁ = μ₂ := by
    refine ext_of_generate_finite (measurableCylinders fun _ : T ↦ ℝ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_)
      (hμ₁_univ.trans hμ₂_univ.symm)
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
    rw [hμ₁ (hS.cylinder I), hμ₂ (hS.cylinder I)]
    exact gp_cylinder_disintegration m hK x v hpos I hS hB
  rw [← hμ₁ hA, hEq, hμ₂ hA]

/-- **Noise-Free Gaussian Process Bayesian Disintegration**: disintegrating
`gaussianProcessLaw m K hK` along coordinate evaluation `g ↦ g x` (`0 < K x x`) yields marginal
`gaussianReal (m x) (K x x).toNNReal` and conditional kernel `gpCondKernel m K hK x 0 le_rfl _`. -/
theorem lintegral_deterministic_eval_gaussianProcessLaw (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : T) (hpos : 0 < K x x)
    {A : Set (T → ℝ)} (hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ f in A, Kernel.deterministic (fun g : T → ℝ ↦ g x) (measurable_pi_apply x) f B
        ∂(gaussianProcessLaw m K hK) =
      ∫⁻ y in B, gpCondKernel m K hK x 0 le_rfl (by simpa using hpos) y A
        ∂(gaussianReal (m x) (K x x).toNNReal) := by
  have h := lintegral_additiveGaussEvalKernel_gaussianProcessLaw m hK x 0
    (by simpa using hpos) hA hB
  simpa only [additiveGaussEvalKernel_zero, NNReal.coe_zero, add_zero] using h

end GaussianProcessConditioning

/-! ### Sequential recursive update versus batch matrix Schur-complement update -/

section SequentialVsBatch

variable {T : Type*}

/-- Sequential (iterated rank-one) Gaussian process posterior covariance kernel over
`xs : Fin n → T` with noise variance `τ`. -/
noncomputable def gpSeqCov : ∀ {n : ℕ}, (T → T → ℝ) → (Fin n → T) → ℝ → T → T → ℝ
  | 0, K, _, _ => K
  | _ + 1, K, xs, τ => gpSeqCov (gpCondCov K (xs 0) τ) (fun i ↦ xs i.succ) τ

@[simp, grind =]
theorem gpSeqCov_zero (K : T → T → ℝ) (xs : Fin 0 → T) (τ : ℝ) : gpSeqCov K xs τ = K := rfl

@[simp]
theorem gpSeqCov_succ {n : ℕ} (K : T → T → ℝ) (xs : Fin (n + 1) → T) (τ : ℝ) :
    gpSeqCov K xs τ = gpSeqCov (gpCondCov K (xs 0) τ) (fun i ↦ xs i.succ) τ := rfl

/-- Sequential (iterated rank-one) Gaussian process posterior mean function over `(xs, ys)` with
noise variance `τ`. -/
noncomputable def gpSeqMean : ∀ {n : ℕ}, (T → ℝ) → (T → T → ℝ) → (Fin n → T) → (Fin n → ℝ) →
    ℝ → T → ℝ
  | 0, m, _, _, _, _ => m
  | _ + 1, m, K, xs, ys, τ =>
    gpSeqMean (gpCondMean m K (xs 0) τ (ys 0)) (gpCondCov K (xs 0) τ)
      (fun i ↦ xs i.succ) (fun i ↦ ys i.succ) τ

@[simp, grind =]
theorem gpSeqMean_zero (m : T → ℝ) (K : T → T → ℝ) (xs : Fin 0 → T) (ys : Fin 0 → ℝ) (τ : ℝ) :
    gpSeqMean m K xs ys τ = m := rfl

@[simp]
theorem gpSeqMean_succ {n : ℕ} (m : T → ℝ) (K : T → T → ℝ) (xs : Fin (n + 1) → T)
    (ys : Fin (n + 1) → ℝ) (τ : ℝ) :
    gpSeqMean m K xs ys τ =
      gpSeqMean (gpCondMean m K (xs 0) τ (ys 0)) (gpCondCov K (xs 0) τ)
        (fun i ↦ xs i.succ) (fun i ↦ ys i.succ) τ := rfl

/-- Batch matrix Gaussian process posterior covariance kernel using the regularized Gram inverse. -/
noncomputable def gpBatchCov {n : ℕ} (K : T → T → ℝ) (xs : Fin n → T) (τ : ℝ) (w z : T) : ℝ :=
  K w z - (fun i ↦ K w (xs i)) ⬝ᵥ
    ((Matrix.of fun i j ↦ K (xs i) (xs j)) + τ • 1)⁻¹ *ᵥ (fun i ↦ K (xs i) z)

/-- Definitional expansion of `gpBatchCov`. -/
theorem gpBatchCov_def {n : ℕ} (K : T → T → ℝ) (xs : Fin n → T) (τ : ℝ) (w z : T) :
    gpBatchCov K xs τ w z =
      K w z - (fun i ↦ K w (xs i)) ⬝ᵥ
        ((Matrix.of fun i j ↦ K (xs i) (xs j)) + τ • 1)⁻¹ *ᵥ (fun i ↦ K (xs i) z) := rfl

/-- Batch matrix Gaussian process posterior mean function using the regularized Gram inverse. -/
noncomputable def gpBatchMean {n : ℕ} (m : T → ℝ) (K : T → T → ℝ) (xs : Fin n → T)
    (ys : Fin n → ℝ) (τ : ℝ) (z : T) : ℝ :=
  m z + (fun i ↦ K z (xs i)) ⬝ᵥ
    ((Matrix.of fun i j ↦ K (xs i) (xs j)) + τ • 1)⁻¹ *ᵥ (fun i ↦ ys i - m (xs i))

/-- Definitional expansion of `gpBatchMean`. -/
theorem gpBatchMean_def {n : ℕ} (m : T → ℝ) (K : T → T → ℝ) (xs : Fin n → T)
    (ys : Fin n → ℝ) (τ : ℝ) (z : T) :
    gpBatchMean m K xs ys τ z =
      m z + (fun i ↦ K z (xs i)) ⬝ᵥ
        ((Matrix.of fun i j ↦ K (xs i) (xs j)) + τ • 1)⁻¹ *ᵥ (fun i ↦ ys i - m (xs i)) := rfl

private lemma bilinear_fromBlocks_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ ℝ} (B : Matrix ι₁ ι₂ ℝ)
    (D : Matrix ι₂ ι₂ ℝ) (hA_symm : Aᵀ = A) (hA : IsUnit A)
    (hS : IsUnit (D - Bᵀ * A⁻¹ * B)) (u₀ v₀ : ι₁ → ℝ) (u₁ v₁ : ι₂ → ℝ) :
    Sum.elim u₀ u₁ ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim v₀ v₁ =
      u₀ ⬝ᵥ A⁻¹ *ᵥ v₀ +
        (u₁ - (Bᵀ * A⁻¹) *ᵥ u₀) ⬝ᵥ (D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ (v₁ - (Bᵀ * A⁻¹) *ᵥ v₀) := by
  let _ : Invertible A := hA.invertible
  have hAinv : ⅟A = A⁻¹ := invOf_eq_nonsing_inv A
  let S : Matrix ι₂ ι₂ ℝ := D - Bᵀ * A⁻¹ * B
  let _ : Invertible (D - Bᵀ * ⅟A * B) := hAinv.symm ▸ hS.invertible
  let _ : Invertible (Matrix.fromBlocks A B Bᵀ D) := Matrix.fromBlocks₁₁Invertible A B Bᵀ D
  have hSinv : ⅟(D - Bᵀ * ⅟A * B) = S⁻¹ := by rw [invOf_eq_nonsing_inv, hAinv]
  have hblock_inv : (Matrix.fromBlocks A B Bᵀ D)⁻¹ =
      Matrix.fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * Bᵀ * A⁻¹) (-(A⁻¹ * B * S⁻¹))
        (-(S⁻¹ * Bᵀ * A⁻¹)) S⁻¹ := by
    rw [← invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq A B Bᵀ D, hSinv, hAinv]
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA_symm]
  have hBA_adj : ∀ w : ι₂ → ℝ, ((Bᵀ * A⁻¹) *ᵥ u₀) ⬝ᵥ w = u₀ ⬝ᵥ (A⁻¹ * B) *ᵥ w := fun w ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      hAinv_symm, Matrix.transpose_transpose, dotProduct_comm]
  rw [hblock_inv, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.neg_mulVec,
    dotProduct_add, dotProduct_neg, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hBA_adj,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, S]; ring

private def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv a := by cases a with | inl u => cases u; rfl | inr i => simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

private lemma dotProduct_submatrix_inv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ) (u v : β → ℝ) :
    u ⬝ᵥ M⁻¹ *ᵥ v = (u ∘ e) ⬝ᵥ (M.submatrix e e)⁻¹ *ᵥ (v ∘ e) := by
  rw [show (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e by simp [Matrix.inv_submatrix_equiv]]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]; exact Finset.sum_congr rfl fun a _ ↦ by rw [← e.sum_comp]

private lemma gpGram_submatrix_eq {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin (n + 1) → T) (τ : ℝ) :
    ((Matrix.of fun i j : Fin (n + 1) ↦ K (xs i) (xs j)) + τ • 1).submatrix
        (unitSumFinEquiv n) (unitSumFinEquiv n) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ K (xs 0) (xs 0) + τ)
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ K (xs 0) (xs j.succ))
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ K (xs 0) (xs j.succ))ᵀ
        ((Matrix.of fun i j : Fin n ↦ K (xs i.succ) (xs j.succ)) + τ • 1) := by
  ext a b; cases a with
  | inl u => cases u; cases b with
    | inl v => cases v; simp [unitSumFinEquiv]
    | inr j => simp [unitSumFinEquiv, (Fin.succ_ne_zero j).symm]
  | inr i => cases b with
    | inl v => cases v; simp [unitSumFinEquiv, Fin.succ_ne_zero, hK.symm]
    | inr j => simp [unitSumFinEquiv, Matrix.one_apply]

private lemma gpGram_schur_eq {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin (n + 1) → T) (τ : ℝ) :
    ((Matrix.of fun i j : Fin n ↦ K (xs i.succ) (xs j.succ)) + τ • 1) -
      (Matrix.of fun (_ : Unit) (j : Fin n) ↦ K (xs 0) (xs j.succ))ᵀ *
        (Matrix.of fun _ _ : Unit ↦ K (xs 0) (xs 0) + τ)⁻¹ *
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ K (xs 0) (xs j.succ)) =
      (Matrix.of fun i j : Fin n ↦ gpCondCov K (xs 0) τ (xs i.succ) (xs j.succ)) + τ • 1 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.smul_apply, PUnit.default_eq_unit, inv_of_unique_apply,
    Fintype.sum_unique, gpCondCov, div_eq_mul_inv, hK.symm (xs i.succ) (xs 0)]; ring

private lemma gpGram_succ_schur {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin (n + 1) → T) (τ : ℝ)
    (hpos : ((Matrix.of fun i j : Fin (n + 1) ↦ K (xs i) (xs j)) + τ • 1).PosDef) :
    0 < K (xs 0) (xs 0) + τ ∧
      ((Matrix.of fun i j : Fin n ↦
        gpCondCov K (xs 0) τ (xs i.succ) (xs j.succ)) + τ • 1).PosDef := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ K (xs 0) (xs 0) + τ
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ j ↦ K (xs 0) (xs j.succ)
  let D : Matrix (Fin n) (Fin n) ℝ := (Matrix.of fun i j ↦ K (xs i.succ) (xs j.succ)) + τ • 1
  have hblk_pd : (Matrix.fromBlocks A B Bᵀ D).PosDef :=
    gpGram_submatrix_eq hK xs τ ▸ hpos.submatrix (unitSumFinEquiv n).injective
  have hA_pd : A.PosDef :=
    (show A = (Matrix.fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl by ext i j; rfl) ▸
      hblk_pd.submatrix Sum.inl_injective
  let _ : Invertible A := hA_pd.isUnit.invertible
  have hS_unit : IsUnit (D - Bᵀ * A⁻¹ * B) := by
    rw [← invOf_eq_nonsing_inv A]
    exact (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := Bᵀ) (D := D)).mp
      hblk_pd.isUnit
  have hS_psd : (D - Bᵀ * A⁻¹ * B).PosSemidef := by
    have hblk_psd : (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hblk_pd.posSemidef
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.covariancePseudoInverse_of_posDef hA_pd] using
      hblk_psd.schur_complement₁₁_covariancePseudoInverse
  exact ⟨by simpa [A] using hA_pd.diag_pos (i := ()),
    gpGram_schur_eq hK xs τ ▸ hS_psd.posDef_iff_isUnit.mpr hS_unit⟩

private lemma gpStep_bilinear {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin (n + 1) → T) (τ : ℝ)
    (hpos : ((Matrix.of fun i j : Fin (n + 1) ↦ K (xs i) (xs j)) + τ • 1).PosDef)
    (u v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((Matrix.of fun i j : Fin (n + 1) ↦ K (xs i) (xs j)) + τ • 1)⁻¹ *ᵥ v =
      u 0 * v 0 / (K (xs 0) (xs 0) + τ) +
        (fun i : Fin n ↦ u i.succ - (K (xs i.succ) (xs 0) / (K (xs 0) (xs 0) + τ)) * u 0) ⬝ᵥ
          ((Matrix.of fun i j : Fin n ↦ gpCondCov K (xs 0) τ (xs i.succ) (xs j.succ)) + τ • 1)⁻¹ *ᵥ
          (fun i : Fin n ↦ v i.succ - (K (xs i.succ) (xs 0) / (K (xs 0) (xs 0) + τ)) * v 0) := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ K (xs 0) (xs 0) + τ
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ j ↦ K (xs 0) (xs j.succ)
  let D : Matrix (Fin n) (Fin n) ℝ := (Matrix.of fun i j ↦ K (xs i.succ) (xs j.succ)) + τ • 1
  obtain ⟨hdiag, hS_pd⟩ := gpGram_succ_schur hK xs τ hpos
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]; exact isUnit_iff_ne_zero.mpr hdiag.ne'
  have hu : u ∘ unitSumFinEquiv n = Sum.elim (fun _ : Unit ↦ u 0) (fun i : Fin n ↦ u i.succ) := by
    ext a; cases a with | inl u' => cases u'; rfl | inr i => rfl
  have hv : v ∘ unitSumFinEquiv n = Sum.elim (fun _ : Unit ↦ v 0) (fun i : Fin n ↦ v i.succ) := by
    ext a; cases a with | inl u' => cases u'; rfl | inr i => rfl
  rw [dotProduct_submatrix_inv (unitSumFinEquiv n) _ u v, gpGram_submatrix_eq hK xs τ, hu, hv,
    bilinear_fromBlocks_inv B D (by ext i j; rfl) hA_unit (gpGram_schur_eq hK xs τ ▸ hS_pd.isUnit),
    gpGram_schur_eq hK xs τ]
  congr 1
  · simp only [A, dotProduct, Matrix.mulVec, Fintype.sum_unique, PUnit.default_eq_unit,
      inv_of_unique_apply, div_eq_mul_inv]; ring
  · congr 1
    · ext i; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, B, A, Matrix.of_apply, PUnit.default_eq_unit, inv_of_unique_apply,
        Fintype.sum_unique, div_eq_mul_inv, hK.symm (xs i.succ) (xs 0)]
    · congr 1; ext i; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, B, A, Matrix.of_apply, PUnit.default_eq_unit, inv_of_unique_apply,
        Fintype.sum_unique, div_eq_mul_inv, hK.symm (xs i.succ) (xs 0)]

/-- **Sequential-versus-Batch Covariance Equivalence**: iterating `gpCondCov` over `(xs, τ)` agrees
with `gpBatchCov` whenever `K` is a covariance kernel, `0 ≤ τ`, and the regularized Gram matrix is
positive definite. -/
theorem gpSeqCov_eq_gpBatchCov {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin n → T) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpos : ((Matrix.of fun i j : Fin n ↦ K (xs i) (xs j)) + τ • 1).PosDef) (w z : T) :
    gpSeqCov K xs τ w z = gpBatchCov K xs τ w z := by
  induction n generalizing K with
  | zero => simp [gpSeqCov, gpBatchCov]
  | succ k ih =>
    obtain ⟨hdiag, hS_pd⟩ := gpGram_succ_schur hK xs τ hpos
    rw [gpSeqCov_succ, ih (isCovarianceKernel_gpCondCov hK hτ hdiag) (fun i ↦ xs i.succ) hS_pd,
      gpBatchCov_def, gpBatchCov_def,
      gpStep_bilinear hK xs τ hpos (fun i ↦ K w (xs i)) (fun i ↦ K (xs i) z)]
    have hu' : (fun i : Fin k ↦ gpCondCov K (xs 0) τ w (xs i.succ)) = (fun i : Fin k ↦
        K w (xs i.succ) - (K (xs i.succ) (xs 0) / (K (xs 0) (xs 0) + τ)) * K w (xs 0)) := by
      ext i; simp only [gpCondCov, hK.symm (xs i.succ) (xs 0)]; ring
    have hv' : (fun i : Fin k ↦ gpCondCov K (xs 0) τ (xs i.succ) z) = (fun i : Fin k ↦
        K (xs i.succ) z - (K (xs i.succ) (xs 0) / (K (xs 0) (xs 0) + τ)) * K (xs 0) z) := by
      ext i; simp only [gpCondCov]; ring
    rw [hu', hv', gpCondCov_def]; ring

/-- **Sequential-versus-Batch Mean Equivalence**: iterating `gpCondMean` and `gpCondCov` over
`(xs, ys, τ)` agrees with `gpBatchMean` whenever `K` is a covariance kernel, `0 ≤ τ`, and the
regularized Gram matrix is positive definite. -/
theorem gpSeqMean_eq_gpBatchMean {n : ℕ} (m : T → ℝ) {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin n → T) (ys : Fin n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpos : ((Matrix.of fun i j : Fin n ↦ K (xs i) (xs j)) + τ • 1).PosDef) (z : T) :
    gpSeqMean m K xs ys τ z = gpBatchMean m K xs ys τ z := by
  induction n generalizing m K with
  | zero => simp [gpSeqMean, gpBatchMean]
  | succ k ih =>
    obtain ⟨hdiag, hS_pd⟩ := gpGram_succ_schur hK xs τ hpos
    rw [gpSeqMean_succ, ih (gpCondMean m K (xs 0) τ (ys 0))
      (isCovarianceKernel_gpCondCov hK hτ hdiag) (fun i ↦ xs i.succ) (fun i ↦ ys i.succ) hS_pd,
      gpBatchMean_def, gpBatchMean_def,
      gpStep_bilinear hK xs τ hpos (fun i ↦ K z (xs i)) (fun i ↦ ys i - m (xs i))]
    have hu' : (fun i : Fin k ↦ gpCondCov K (xs 0) τ z (xs i.succ)) = (fun i : Fin k ↦
        K z (xs i.succ) - (K (xs i.succ) (xs 0) / (K (xs 0) (xs 0) + τ)) * K z (xs 0)) := by
      ext i; simp only [gpCondCov, hK.symm (xs i.succ) (xs 0)]; ring
    have hv' : (fun i : Fin k ↦ ys i.succ - gpCondMean m K (xs 0) τ (ys 0) (xs i.succ)) =
        (fun i : Fin k ↦ (ys i.succ - m (xs i.succ)) -
          (K (xs i.succ) (xs 0) / (K (xs 0) (xs 0) + τ)) * (ys 0 - m (xs 0))) := by
      ext i; simp only [gpCondMean]; ring
    rw [hu', hv', gpCondMean_def]; ring

private lemma isCovarianceKernel_gpSeqCov {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin n → T) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpos : ((Matrix.of fun i j : Fin n ↦ K (xs i) (xs j)) + τ • 1).PosDef) :
    IsCovarianceKernel (gpSeqCov K xs τ) := by
  induction n generalizing K with
  | zero => exact hK
  | succ k ih =>
    obtain ⟨hdiag, hS_pd⟩ := gpGram_succ_schur hK xs τ hpos
    exact ih (isCovarianceKernel_gpCondCov hK hτ hdiag) (fun i ↦ xs i.succ) hS_pd

/-- `gpBatchCov K xs τ` is a covariance kernel whenever `K` is a covariance kernel, `0 ≤ τ`, and
the regularized Gram matrix is positive definite. -/
theorem isCovarianceKernel_gpBatchCov {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (xs : Fin n → T) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpos : ((Matrix.of fun i j : Fin n ↦ K (xs i) (xs j)) + τ • 1).PosDef) :
    IsCovarianceKernel (gpBatchCov K xs τ) := by
  have heq : gpBatchCov K xs τ = gpSeqCov K xs τ := by
    ext w z; exact (gpSeqCov_eq_gpBatchCov hK xs hτ hpos w z).symm
  rw [heq]; exact isCovarianceKernel_gpSeqCov hK xs hτ hpos

end SequentialVsBatch

/-! ### Concrete nontrivial witnesses and noisy-versus-noiseless separation -/

section ConcreteWitnesses

/-- Whenever `0 < K x x` and `0 < τ`, noisy conditioning retains strictly positive posterior
variance at `x`, strictly separating `gpCondCov K x τ` from noise-free `gpCondCov K x 0`. -/
theorem gpCondCov_self_pos_of_pos {T : Type*} {K : T → T → ℝ} {x : T} {τ : ℝ}
    (hKxx : 0 < K x x) (hτ : 0 < τ) :
    0 < gpCondCov K x τ x x ∧ gpCondCov K x τ ≠ gpCondCov K x 0 := by
  have hden : 0 < K x x + τ := by linarith
  have hval : gpCondCov K x τ x x = K x x * τ / (K x x + τ) := by
    rw [gpCondCov]; field_simp [hden.ne']; ring
  refine ⟨by rw [hval]; positivity, fun h ↦ ?_⟩
  have h0 : gpCondCov K x τ x x = 0 := by rw [h, gpCondCov_self_zero K hKxx.ne']
  have hpos : 0 < gpCondCov K x τ x x := by rw [hval]; positivity
  linarith

/-- **Concrete Positive and Negative Witness on `ℝ`**: for `K s t = 1 + s * t` with zero prior
mean and observation `(1, 4)`, noise-free conditioning (`τ = 0`) yields exact posterior mean `6`,
variance `1 / 2` at `z = 2` (and exact interpolation `4`, variance `0` at `z = 1`), whereas noisy
conditioning (`τ = 1`) yields mean `4`, variance `2` at `z = 2` and positive variance `2 / 3` at
`z = 1`, strictly separating both the posterior formulas and `gpCondKernel`. -/
theorem gpCond_linearKernel_witness :
    let K : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t
    ∃ hK : IsCovarianceKernel K,
      gpCondMean 0 K 1 0 4 2 = 6 ∧ gpCondCov K 1 0 2 2 = 1 / 2 ∧
      gpCondMean 0 K 1 0 4 1 = 4 ∧ gpCondCov K 1 0 1 1 = 0 ∧
      gpCondMean 0 K 1 1 4 2 = 4 ∧ gpCondCov K 1 1 2 2 = 2 ∧ gpCondCov K 1 1 1 1 = 2 / 3 ∧
      gpCondKernel 0 K hK 1 1 zero_le_one (by norm_num [K]) 4 ≠
        gpCondKernel 0 K hK 1 0 le_rfl (by norm_num [K]) 4 := by
  let K : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t
  have hK : IsCovarianceKernel K := (isCovarianceKernel_const zero_le_one).add
    (by simpa [mul_comm] using isCovarianceKernel_inner (id : ℝ → ℝ))
  refine ⟨hK, by norm_num [K, gpCondMean], by norm_num [K, gpCondCov], by norm_num [K, gpCondMean],
    by norm_num [K, gpCondCov], by norm_num [K, gpCondMean], by norm_num [K, gpCondCov],
    by norm_num [K, gpCondCov], fun hEq ↦ ?_⟩
  have hmean := congrArg (fun μ : Measure (ℝ → ℝ) ↦ ∫ f, f 2 ∂μ) hEq
  simp only [gpCondKernel_apply, integral_eval_gaussianProcessLaw] at hmean
  norm_num [K, gpCondMean] at hmean

/-- **Concrete Two-Point Sequential-versus-Batch Witness on `ℝ`**: for `K s t = 1 + s * t` with
observations `(0, 2)` and `(1, 5)` and `τ = 0`, the Gram matrix is positive definite and sequential
and batch updates agree, yielding posterior mean `8` and posterior variance `0` at `z = 2`. -/
theorem gpSeq_eq_gpBatch_twoPoint_witness :
    let K : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t
    let xs : Fin 2 → ℝ := ![0, 1]; let ys : Fin 2 → ℝ := ![2, 5]
    IsCovarianceKernel K ∧
      ((Matrix.of fun i j : Fin 2 ↦ K (xs i) (xs j)) + (0 : ℝ) • 1).PosDef ∧
      gpSeqMean 0 K xs ys 0 2 = gpBatchMean 0 K xs ys 0 2 ∧ gpSeqMean 0 K xs ys 0 2 = 8 ∧
      gpSeqCov K xs 0 2 2 = gpBatchCov K xs 0 2 2 ∧ gpSeqCov K xs 0 2 2 = 0 := by
  let K : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t
  let xs : Fin 2 → ℝ := ![0, 1]; let ys : Fin 2 → ℝ := ![2, 5]
  have hK : IsCovarianceKernel K := (isCovarianceKernel_const zero_le_one).add
    (by simpa [mul_comm] using isCovarianceKernel_inner (id : ℝ → ℝ))
  have hpd : ((Matrix.of fun i j : Fin 2 ↦ K (xs i) (xs j)) + (0 : ℝ) • 1).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K, xs, Matrix.conjTranspose_apply]
    · have hquad : star v ⬝ᵥ
          ((Matrix.of fun i j : Fin 2 ↦ K (xs i) (xs j)) + (0 : ℝ) • 1) *ᵥ v =
          (v 0 + v 1) ^ 2 + (v 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, K, xs]; ring
      rw [hquad]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h.1, h.2]
      rcases hne with h0 | h1
      · by_cases hv1 : v 1 = 0
        · simp only [hv1, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact sq_pos_of_ne_zero h0
        · positivity
      · positivity
  exact ⟨hK, hpd, gpSeqMean_eq_gpBatchMean 0 hK xs ys le_rfl hpd 2,
    by norm_num [gpSeqMean, gpCondMean, gpCondCov, K, xs, ys],
    gpSeqCov_eq_gpBatchCov hK xs le_rfl hpd 2 2, by norm_num [gpSeqCov, gpCondCov, K, xs]⟩

end ConcreteWitnesses

end ProbabilityTheory
