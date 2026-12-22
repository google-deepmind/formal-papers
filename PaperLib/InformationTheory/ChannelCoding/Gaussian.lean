module

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Additive White Gaussian Noise Channels, Capacity–Cost Optimality, and CDF Curvature

This module develops additive white Gaussian noise (AWGN) channels in one and finite dimensions,
their product factorization, the single-letter Gaussian capacity–cost theorem, and the
convexity/concavity profile of the standard Gaussian cumulative distribution function:

1. **Univariate and multivariate AWGN transition kernels**: `InformationTheory.awgnKernelOne`
   (`x ↦ gaussianReal x N.toNNReal`) and `InformationTheory.awgnVectorKernel`
   (`x ↦ multivariateGaussian x ((N.toNNReal : ℝ) • 1)`), with `IsMarkovKernel` instances, exact
   Lebesgue densities (`gaussianPDFReal` and `(2 * π * N) ^ (-(n : ℝ) / 2) * exp (-‖y - x‖ ^ 2 /
   (2 * N))`), Gaussian convolution composition, and `Measure.pi` / `Measure.compProd`
   factorization with additive mutual information.
2. **Gaussian Channel Capacity–Cost Theorem**: `InformationTheory.mutualInfo_awgnKernelOne_le`
   proving `mutualInfo (P ⊗ₘ awgnKernelOne N) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Γ / N))`
   for any input probability measure `P` with `∫ x, x ^ 2 ∂P ≤ Γ`, together with exact attainment
   `InformationTheory.mutualInfo_awgnKernelOne_gaussianReal` at `P = gaussianReal 0 Γ.toNNReal` and
   strict-vs-equality witness `InformationTheory.exists_mutualInfo_awgnKernelOne_lt_and_eq`.
3. **Standard Gaussian CDF convexity and concavity**:
   `InformationTheory.convexOn_cdf_gaussianReal_zero_one_Iic`,
   `InformationTheory.strictConvexOn_cdf_gaussianReal_zero_one_Iic`,
   `InformationTheory.concaveOn_cdf_gaussianReal_zero_one_Ici`, and
   `InformationTheory.strictConcaveOn_cdf_gaussianReal_zero_one_Ici`.

## Main declarations

* `InformationTheory.awgnKernelOne`, `InformationTheory.awgnKernelOne_def`,
  `InformationTheory.awgnKernelOne_apply`, `InformationTheory.awgnKernelOne_eq_withDensity`,
  `InformationTheory.awgnKernelOne_comp_eq_conv`,
  `InformationTheory.awgnKernelOne_comp_gaussianReal`.
* `InformationTheory.awgnVectorKernel`, `InformationTheory.awgnVectorKernel_def`,
  `InformationTheory.awgnVectorKernel_apply`,
  `InformationTheory.awgnVectorKernel_eq_withDensity`,
  `InformationTheory.awgnVectorKernel_eq_map_pi`,
  `InformationTheory.compProd_awgnVectorKernel_map_eq_pi`,
  `InformationTheory.mutualInfo_compProd_awgnVectorKernel_pi`.
* `InformationTheory.mutualInfo_awgnKernelOne_le`,
  `InformationTheory.mutualInfo_awgnKernelOne_gaussianReal`,
  `InformationTheory.exists_mutualInfo_awgnKernelOne_lt_and_eq`.
* `InformationTheory.convexOn_cdf_gaussianReal_zero_one_Iic`,
  `InformationTheory.strictConvexOn_cdf_gaussianReal_zero_one_Iic`,
  `InformationTheory.concaveOn_cdf_gaussianReal_zero_one_Ici`,
  `InformationTheory.strictConcaveOn_cdf_gaussianReal_zero_one_Ici`.

## References

* Adeel Mahmood, Aaron B. Wagner, *Channel Coding for Gaussian Channels With Mean and Variance
  Constraints*, arXiv:2501.10953 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Univariate and vector AWGN transition kernels -/

section AwgnKernels

/-- The scalar additive white Gaussian noise (AWGN) channel kernel with noise variance `max N 0`,
mapping input `x : ℝ` to `gaussianReal x N.toNNReal`. -/
noncomputable def awgnKernelOne (N : ℝ) : Kernel ℝ ℝ where
  toFun x := gaussianReal x N.toNNReal
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

/-- Definitional unfolding of `InformationTheory.awgnKernelOne`. -/
lemma awgnKernelOne_def (N : ℝ) :
    awgnKernelOne N =
      ⟨fun x ↦ gaussianReal x N.toNNReal,
        measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩ := rfl

/-- Pointwise evaluation of `InformationTheory.awgnKernelOne`. -/
@[simp, grind =]
lemma awgnKernelOne_apply (N x : ℝ) :
    awgnKernelOne N x = gaussianReal x N.toNNReal := rfl

/-- Markov kernel instance for `InformationTheory.awgnKernelOne N`. -/
instance instIsMarkovKernelAwgnKernelOne (N : ℝ) : IsMarkovKernel (awgnKernelOne N) :=
  ⟨fun x ↦ by rw [awgnKernelOne_apply]; infer_instance⟩

/-- For positive noise variance `0 < N`, `awgnKernelOne N x` has Lebesgue density
`gaussianPDFReal x N.toNNReal`. -/
theorem awgnKernelOne_eq_withDensity {N : ℝ} (hN : 0 < N) (x : ℝ) :
    awgnKernelOne N x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal x N.toNNReal y)) := by
  have hne : N.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  rw [awgnKernelOne_apply, gaussianReal_of_var_ne_zero x hne, gaussianPDF_def]

/-- Pushing a measure `P` through `awgnKernelOne N` equals the convolution
`P ∗ gaussianReal 0 N.toNNReal`. -/
theorem awgnKernelOne_comp_eq_conv (P : Measure ℝ) (N : ℝ) :
    awgnKernelOne N ∘ₘ P = P ∗ gaussianReal 0 N.toNNReal := by
  ext s hs
  rw [Measure.bind_apply hs (awgnKernelOne N).aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add)]
  simp only [awgnKernelOne_apply]
  refine lintegral_congr fun x ↦ ?_
  conv_lhs => rw [← zero_add x, ← gaussianReal_map_const_add (μ := 0) (v := N.toNNReal) x]
  rw [Measure.map_apply (measurable_const_add x) hs]
  rfl

/-- Pushing a univariate Gaussian input `gaussianReal m v` through `awgnKernelOne N` yields
`gaussianReal m (v + N.toNNReal)`. -/
@[simp, grind =]
theorem awgnKernelOne_comp_gaussianReal (m : ℝ) (v : ℝ≥0) (N : ℝ) :
    awgnKernelOne N ∘ₘ gaussianReal m v = gaussianReal m (v + N.toNNReal) := by
  rw [awgnKernelOne_comp_eq_conv, gaussianReal_conv_gaussianReal, add_zero]

/-- The `n`-dimensional vector additive white Gaussian noise (AWGN) channel kernel with isotropic
noise variance `max N 0` per coordinate, mapping `x : EuclideanSpace ℝ (Fin n)` to
`multivariateGaussian x ((N.toNNReal : ℝ) • 1)`. -/
noncomputable def awgnVectorKernel (n : ℕ) (N : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun x := multivariateGaussian x ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  measurable' := measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)

/-- Definitional unfolding of `InformationTheory.awgnVectorKernel`. -/
lemma awgnVectorKernel_def (n : ℕ) (N : ℝ) :
    awgnVectorKernel n N =
      ⟨fun x ↦ multivariateGaussian x ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)),
        measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)⟩ := rfl

/-- Pointwise evaluation of `InformationTheory.awgnVectorKernel`. -/
@[simp, grind =]
lemma awgnVectorKernel_apply (n : ℕ) (N : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    awgnVectorKernel n N x =
      multivariateGaussian x ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Markov kernel instance for `InformationTheory.awgnVectorKernel n N`. -/
instance instIsMarkovKernelAwgnVectorKernel (n : ℕ) (N : ℝ) :
    IsMarkovKernel (awgnVectorKernel n N) :=
  ⟨fun x ↦ by rw [awgnVectorKernel_apply]; infer_instance⟩

/-- For positive noise variance `0 < N`, `awgnVectorKernel n N x` has Lebesgue density
`(2 * π * N) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * N))` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem awgnVectorKernel_eq_withDensity (n : ℕ) {N : ℝ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin n)) :
    awgnVectorKernel n N x = volume.withDensity (fun y ↦
      ENNReal.ofReal ((2 * π * N) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * N)))) := by
  let S : Matrix (Fin n) (Fin n) ℝ := (N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS_eq : S = N • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [S, Real.coe_toNNReal N hN.le]
  have hS : S.PosDef := by
    rw [hS_eq]
    exact Matrix.PosDef.one.smul hN
  rw [awgnVectorKernel_apply, multivariateGaussian_eq_withDensity hS x, multivariateGaussianPDF_def]
  refine withDensity_congr_ae (.of_forall fun y ↦ congrArg ENNReal.ofReal ?_)
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  have hSinv : S⁻¹ = N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hS_eq]
    have hmul : (N • (1 : Matrix (Fin n) (Fin n) ℝ)) * (N⁻¹ • 1) = 1 := by
      rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
    exact Matrix.inv_eq_right_inv hmul
  have hdet : S.det = N ^ n := by
    rw [hS_eq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hlin : S⁻¹.toEuclideanLin (y - x) = N⁻¹ • (y - x) := by
    rw [hSinv, map_smul]
    ext i
    simp
  have hinner : ⟪y - x, S⁻¹.toEuclideanLin (y - x)⟫ = ‖y - x‖ ^ 2 / N := by
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  have hpref : (2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (N ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * π * N) ^ (-(n : ℝ) / 2) := by
    rw [Fintype.card_fin, ← Real.rpow_natCast N n, ← Real.rpow_mul hN.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) hN.le]
  rw [hdet, hinner, mul_assoc, ← mul_assoc _ ((N ^ n) ^ (-(1 : ℝ) / 2)), hpref,
    show -(‖y - x‖ ^ 2 / N) / 2 = -‖y - x‖ ^ 2 / (2 * N) by ring]

/-- Pointwise coordinatewise product factorization of `awgnVectorKernel n N`:
`awgnVectorKernel n N x` is the `toLp 2` pushforward of the `n`-fold independent product of
`awgnKernelOne N (x i)`. -/
theorem awgnVectorKernel_eq_map_pi (n : ℕ) (N : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    awgnVectorKernel n N x =
      (Measure.pi fun i : Fin n ↦ awgnKernelOne N (x i)).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
  have hS : ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (NNReal.coe_nonneg N.toNNReal)
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin n)) ?_
  ext t
  have hmap_toLp :
      (Measure.pi fun i : Fin n ↦ awgnKernelOne N (x i)).map
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
        (Measure.pi fun i : Fin n ↦ awgnKernelOne N (x i)).map (WithLp.toLp 2) := rfl
  rw [awgnVectorKernel_apply, charFun_multivariateGaussian hS, hmap_toLp, charFun_pi]
  have hcf_lhs : (t.ofLp) ⬝ᵥ
      Matrix.mulVec ((N.toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) t.ofLp =
      ∑ i : Fin n, (N.toNNReal : ℝ) * (t i) ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (N.toNNReal : ℝ) * (t.ofLp i * t.ofLp i) = (N.toNNReal : ℝ) * (t i) ^ 2
    rw [sq]
  have hinner_tx : ⟪t, x⟫ = ∑ i : Fin n, t i * x i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner_tx, hcf_lhs]
  have hprod : ∏ i : Fin n, charFun (awgnKernelOne N (x i)) (t i) =
      ∏ i : Fin n, Complex.exp (Complex.ofReal (t i * x i) * Complex.I -
        Complex.ofReal ((N.toNNReal : ℝ) * (t i) ^ 2 / 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [awgnKernelOne_apply, charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [hprod, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Finset.sum_div]

private lemma lintegral_pi_prod_eq_prod :
    ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
      (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin n → ℝ, (∏ i, f i (x i)) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i
  | 0, _, _, _, _ => by simp
  | n + 1, μ, _, f, hf => by
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hsplit : ∀ a : ℝ × (Fin n → ℝ),
        (∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm a i)) =
          f 0 a.1 * ∏ j : Fin n, f j.succ (a.2 j) := fun a ↦ by
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
      rfl
    simp_rw [hsplit]
    let g : (Fin n → ℝ) → ℝ≥0∞ := fun y ↦ ∏ j : Fin n, f j.succ (y j)
    have hg : Measurable g :=
      Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    change ∫⁻ a : ℝ × (Fin n → ℝ), f 0 a.1 * g a.2
        ∂((μ 0).prod (Measure.pi fun j ↦ μ j.succ)) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      lintegral_pi_prod_eq_prod n (fun j ↦ μ j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Fin.prod_univ_succ]

/-- Composition-product bridge between `awgnVectorKernel n N` on `EuclideanSpace ℝ (Fin n)` and
the `n`-fold product of `P i ⊗ₘ awgnKernelOne N`. -/
theorem compProd_awgnVectorKernel_map_eq_pi {n : ℕ} (N : ℝ) (P : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    (((Measure.pi P).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))) ⊗ₘ awgnVectorKernel n N).map
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i : Fin n ↦ P i ⊗ₘ awgnKernelOne N := by
  have hm_map : Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ fun i ↦ (p.1 i, p.2 i)) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp
        measurable_fst)).prodMk
        ((measurable_pi_apply i).comp ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp
          measurable_snd))
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [Measure.map_apply hm_map (MeasurableSet.univ_pi hS),
    Measure.compProd_apply ((MeasurableSet.univ_pi hS).preimage hm_map),
    lintegral_map _ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable]
  swap
  · exact Kernel.measurable_kernel_prodMk_left ((MeasurableSet.univ_pi hS).preimage hm_map)
  have hinner : ∀ x : Fin n → ℝ,
      awgnVectorKernel n N (MeasurableEquiv.toLp 2 (Fin n → ℝ) x)
        (Prod.mk (MeasurableEquiv.toLp 2 (Fin n → ℝ) x) ⁻¹'
          ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            fun i ↦ (p.1 i, p.2 i)) ⁻¹' Set.univ.pi S)) =
      ∏ i : Fin n, awgnKernelOne N (x i) (Prod.mk (x i) ⁻¹' S i) := fun x ↦ by
    rw [awgnVectorKernel_eq_map_pi,
      Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable]
    swap
    · exact measurable_prodMk_left ((MeasurableSet.univ_pi hS).preimage hm_map)
    have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹'
        (Prod.mk (MeasurableEquiv.toLp 2 (Fin n → ℝ) x) ⁻¹'
          ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            fun i ↦ (p.1 i, p.2 i)) ⁻¹' Set.univ.pi S)) =
        Set.univ.pi (fun i ↦ Prod.mk (x i) ⁻¹' S i) := by
      ext y; simp [MeasurableEquiv.coe_toLp]
    rw [hpre, Measure.pi_pi]
    simp
  simp_rw [hinner]
  rw [lintegral_pi_prod_eq_prod n P _ fun i ↦
    Kernel.measurable_kernel_prodMk_left (κ := awgnKernelOne N) (hS i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.compProd_apply (hS i)]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Mutual information additivity over independent coordinate inputs on
`awgnVectorKernel n N`. -/
theorem mutualInfo_compProd_awgnVectorKernel_pi {n : ℕ} (N : ℝ) (P : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    mutualInfo
        (((Measure.pi P).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))) ⊗ₘ awgnVectorKernel n N) =
      ∑ i : Fin n, mutualInfo (P i ⊗ₘ awgnKernelOne N) := by
  let e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ (Fin n → ℝ × ℝ) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun z ↦
        (MeasurableEquiv.toLp 2 (Fin n → ℝ) (fun i ↦ (z i).1),
         MeasurableEquiv.toLp 2 (Fin n → ℝ) (fun i ↦ (z i).2))
      left_inv := fun ⟨x, y⟩ ↦ by ext i <;> simp
      right_inv := fun z ↦ by ext i <;> simp
      measurable_toFun := Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp
          measurable_fst)).prodMk
          ((measurable_pi_apply i).comp ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp
            measurable_snd))
      measurable_invFun :=
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i))).prodMk
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))) }
  let ρ := ((Measure.pi P).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))) ⊗ₘ awgnVectorKernel n N
  have hρ_map : ρ.map e = Measure.pi fun i : Fin n ↦ P i ⊗ₘ awgnKernelOne N :=
    compProd_awgnVectorKernel_map_eq_pi N P
  have hprod_map : (ρ.fst.prod ρ.snd).map e =
      Measure.pi fun i : Fin n ↦
        (P i ⊗ₘ awgnKernelOne N).fst.prod (P i ⊗ₘ awgnKernelOne N).snd := by
    have hm1 : Measurable (fun z : Fin n → ℝ × ℝ ↦ fun i ↦ (z i).1) :=
      Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    have hm2 : Measurable (fun z : Fin n → ℝ × ℝ ↦ fun i ↦ (z i).2) :=
      Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    have hfst : (ρ.map e).map (fun z i ↦ (z i).1) =
        Measure.pi fun i ↦ (P i ⊗ₘ awgnKernelOne N).fst := by
      rw [hρ_map]
      refine (Measure.pi_eq fun A hA ↦ ?_).symm
      rw [Measure.map_apply hm1 (MeasurableSet.univ_pi hA)]
      have hpreA : (fun z : Fin n → ℝ × ℝ ↦ fun i ↦ (z i).1) ⁻¹' Set.univ.pi A =
          Set.univ.pi (fun i ↦ A i ×ˢ Set.univ) := by ext z; simp
      rw [hpreA, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.fst_apply (hA i), Set.prod_univ]
    have hsnd : (ρ.map e).map (fun z i ↦ (z i).2) =
        Measure.pi fun i ↦ (P i ⊗ₘ awgnKernelOne N).snd := by
      rw [hρ_map]
      refine (Measure.pi_eq fun B hB ↦ ?_).symm
      rw [Measure.map_apply hm2 (MeasurableSet.univ_pi hB)]
      have hpreB : (fun z : Fin n → ℝ × ℝ ↦ fun i ↦ (z i).2) ⁻¹' Set.univ.pi B =
          Set.univ.pi (fun i ↦ Set.univ ×ˢ B i) := by ext z; simp
      rw [hpreB, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.snd_apply (hB i), Set.univ_prod]
    let eCoord : (EuclideanSpace ℝ (Fin n)) ≃ᵐ (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
    have hfst_map : ρ.fst.map eCoord = Measure.pi fun i ↦ (P i ⊗ₘ awgnKernelOne N).fst := by
      have hcomp : (fun z : Fin n → ℝ × ℝ ↦ fun i ↦ (z i).1) ∘ e = eCoord ∘ Prod.fst := rfl
      rw [← hfst, Measure.map_map hm1 e.measurable, hcomp,
        ← Measure.map_map eCoord.measurable measurable_fst]
      rfl
    have hsnd_map : ρ.snd.map eCoord = Measure.pi fun i ↦ (P i ⊗ₘ awgnKernelOne N).snd := by
      have hcomp : (fun z : Fin n → ℝ × ℝ ↦ fun i ↦ (z i).2) ∘ e = eCoord ∘ Prod.snd := rfl
      rw [← hsnd, Measure.map_map hm2 e.measurable, hcomp,
        ← Measure.map_map eCoord.measurable measurable_snd]
      rfl
    let ePair : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin n → ℝ × ℝ) :=
      { toFun := fun q i ↦ (q.1 i, q.2 i)
        invFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
        left_inv := fun ⟨x, y⟩ ↦ by ext i <;> rfl
        right_inv := fun z ↦ by ext i <;> rfl
        measurable_toFun := Measurable.of_eval fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
        measurable_invFun :=
          (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)) }
    have hcomp_e : (e : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → ℝ × ℝ) =
        ePair ∘ (eCoord.prodCongr eCoord) := rfl
    rw [hcomp_e, ← Measure.map_map ePair.measurable (eCoord.prodCongr eCoord).measurable,
      show ⇑(eCoord.prodCongr eCoord) = Prod.map ⇑eCoord ⇑eCoord from rfl,
      ← Measure.map_prod_map _ _ eCoord.measurable eCoord.measurable, hfst_map, hsnd_map]
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.map_apply ePair.measurable (MeasurableSet.univ_pi hS),
      Measure.prod_apply ((MeasurableSet.univ_pi hS).preimage ePair.measurable)]
    have hslice : ∀ x : Fin n → ℝ,
        (Measure.pi fun i ↦ (P i ⊗ₘ awgnKernelOne N).snd)
          (Prod.mk x ⁻¹' (ePair ⁻¹' Set.univ.pi S)) =
          ∏ i : Fin n, ((P i ⊗ₘ awgnKernelOne N).snd) (Prod.mk (x i) ⁻¹' S i) := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' (ePair ⁻¹' Set.univ.pi S) =
          Set.univ.pi (fun i ↦ Prod.mk (x i) ⁻¹' S i) := by ext y; simp [ePair]
      rw [hpre, Measure.pi_pi]
    simp_rw [hslice]
    rw [lintegral_pi_prod_eq_prod n _ _ fun i ↦
      measurable_measure_prodMk_left (hS i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.prod_apply (hS i)]
  rw [mutualInfo_def, ← klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) e, hρ_map, hprod_map,
    klDiv_pi_eq_sum]
  simp_rw [mutualInfo_def]

end AwgnKernels

/-! ### Gaussian Channel Capacity–Cost Theorem -/

section CapacityCost

/-- **Gaussian Channel Capacity–Cost Upper Bound**: for positive noise variance `N > 0`, power
constraint `Γ > 0`, and any input probability measure `P` on `ℝ` with `Integrable (fun x ↦ x ^ 2) P`
and `∫ x, x ^ 2 ∂P ≤ Γ`,
`mutualInfo (P ⊗ₘ awgnKernelOne N) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Γ / N))`. -/
theorem mutualInfo_awgnKernelOne_le {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP_int : Integrable (fun x : ℝ ↦ x ^ 2) P)
    (hP_pow : ∫ x : ℝ, x ^ 2 ∂P ≤ Γ) :
    mutualInfo (P ⊗ₘ awgnKernelOne N) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Γ / N)) := by
  let Q : Measure ℝ := gaussianReal 0 (Γ + N).toNNReal
  have hQ_ne : (Γ + N).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (add_pos hΓ hN)).ne'
  have hN_ne : N.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hle_kl : mutualInfo (P ⊗ₘ awgnKernelOne N) ≤ klDiv (P ⊗ₘ awgnKernelOne N) (P.prod Q) := by
    have h := mutualInfo_le_klDiv_fst_prod (P ⊗ₘ awgnKernelOne N) Q
    rwa [Measure.fst_compProd] at h
  have hkl_eq : klDiv (P ⊗ₘ awgnKernelOne N) (P.prod Q) =
      ∫⁻ x : ℝ, klDiv (gaussianReal x N.toNNReal) (gaussianReal 0 (Γ + N).toNNReal) ∂P := by
    rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    rfl
  have hkl_pt : ∀ x : ℝ,
      klDiv (gaussianReal x N.toNNReal) (gaussianReal 0 (Γ + N).toNNReal) =
        ENNReal.ofReal (2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1)) := fun x ↦ by
    rw [klDiv_gaussianReal x 0 hN_ne hQ_ne, Real.coe_toNNReal _ hN.le,
      Real.coe_toNNReal _ (add_pos hΓ hN).le, sub_zero]
  have hnn : ∀ x : ℝ,
      0 ≤ 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1) := fun x ↦ by
    have h1 := ENNReal.toReal_nonneg (a := klDiv (gaussianReal x N.toNNReal)
      (gaussianReal 0 (Γ + N).toNNReal))
    rwa [toReal_klDiv_gaussianReal x 0 hN_ne hQ_ne, Real.coe_toNNReal _ hN.le,
      Real.coe_toNNReal _ (add_pos hΓ hN).le, sub_zero] at h1
  have hint_kl : Integrable
      (fun x : ℝ ↦ 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1)) P := by
    have h1 : Integrable (fun x : ℝ ↦ (N + x ^ 2) / (Γ + N)) P :=
      ((integrable_const N).add hP_int).div_const (Γ + N)
    exact (((integrable_const (Real.log ((Γ + N) / N))).add h1).sub (integrable_const 1)).const_mul
      2⁻¹
  have hint_eq : ∫ x : ℝ, 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1) ∂P =
      2⁻¹ * (Real.log ((Γ + N) / N) + (N + ∫ x : ℝ, x ^ 2 ∂P) / (Γ + N) - 1) := by
    have hsplit :
        (fun x : ℝ ↦ 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1)) =
          fun x ↦ 2⁻¹ * (Real.log ((Γ + N) / N) + N / (Γ + N) - 1) +
            (2⁻¹ / (Γ + N)) * x ^ 2 := by
      ext x; ring
    rw [hsplit, integral_add (integrable_const _) (hP_int.const_mul _), integral_const,
      integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hle_real : 2⁻¹ * (Real.log ((Γ + N) / N) + (N + ∫ x : ℝ, x ^ 2 ∂P) / (Γ + N) - 1) ≤
      (1 / 2 : ℝ) * Real.log (1 + Γ / N) := by
    have hdiv : (N + ∫ x : ℝ, x ^ 2 ∂P) / (Γ + N) ≤ 1 := by
      rw [div_le_one (add_pos hΓ hN)]
      linarith
    have hlog_eq : Real.log ((Γ + N) / N) = Real.log (1 + Γ / N) := by
      congr 1; field_simp [hN.ne']; ring
    rw [hlog_eq]
    linarith
  calc mutualInfo (P ⊗ₘ awgnKernelOne N)
      ≤ klDiv (P ⊗ₘ awgnKernelOne N) (P.prod Q) := hle_kl
    _ = ∫⁻ x : ℝ, ENNReal.ofReal
          (2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1)) ∂P := by
        rw [hkl_eq]; simp_rw [hkl_pt]
    _ = ENNReal.ofReal
          (∫ x : ℝ, 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ hnn)).symm
    _ = ENNReal.ofReal
          (2⁻¹ * (Real.log ((Γ + N) / N) + (N + ∫ x : ℝ, x ^ 2 ∂P) / (Γ + N) - 1)) := by
        rw [hint_eq]
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Γ / N)) :=
        ENNReal.ofReal_le_ofReal hle_real

/-- **Gaussian Channel Capacity–Cost Attainment**: the zero-mean Gaussian input
`gaussianReal 0 Γ.toNNReal` attains equality in `mutualInfo_awgnKernelOne_le`:
`mutualInfo (gaussianReal 0 Γ.toNNReal ⊗ₘ awgnKernelOne N) =
  ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Γ / N))`. -/
theorem mutualInfo_awgnKernelOne_gaussianReal {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) :
    mutualInfo (gaussianReal 0 Γ.toNNReal ⊗ₘ awgnKernelOne N) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Γ / N)) := by
  let P : Measure ℝ := gaussianReal 0 Γ.toNNReal
  have hQ_ne : (Γ + N).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (add_pos hΓ hN)).ne'
  have hN_ne : N.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hsnd : (P ⊗ₘ awgnKernelOne N).snd = gaussianReal 0 (Γ + N).toNNReal := by
    rw [Measure.snd_compProd, awgnKernelOne_comp_gaussianReal]
    congr 1
    ext
    simp [NNReal.coe_add, Real.coe_toNNReal N hN.le, Real.coe_toNNReal Γ hΓ.le,
      Real.coe_toNNReal (Γ + N) (add_pos hΓ hN).le]
  rw [mutualInfo_def, Measure.fst_compProd, hsnd, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right]
  have hkl_pt : ∀ x : ℝ,
      klDiv (awgnKernelOne N x) (gaussianReal 0 (Γ + N).toNNReal) =
        ENNReal.ofReal (2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1)) := fun x ↦ by
    rw [awgnKernelOne_apply, klDiv_gaussianReal x 0 hN_ne hQ_ne, Real.coe_toNNReal _ hN.le,
      Real.coe_toNNReal _ (add_pos hΓ hN).le, sub_zero]
  have hnn : ∀ x : ℝ,
      0 ≤ 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1) := fun x ↦ by
    have h1 := ENNReal.toReal_nonneg (a := klDiv (gaussianReal x N.toNNReal)
      (gaussianReal 0 (Γ + N).toNNReal))
    rwa [toReal_klDiv_gaussianReal x 0 hN_ne hQ_ne, Real.coe_toNNReal _ hN.le,
      Real.coe_toNNReal _ (add_pos hΓ hN).le, sub_zero] at h1
  have hP_int : Integrable (fun x : ℝ ↦ x ^ 2) P :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint_kl : Integrable
      (fun x : ℝ ↦ 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1)) P := by
    have h1 : Integrable (fun x : ℝ ↦ (N + x ^ 2) / (Γ + N)) P :=
      ((integrable_const N).add hP_int).div_const (Γ + N)
    exact (((integrable_const (Real.log ((Γ + N) / N))).add h1).sub (integrable_const 1)).const_mul
      2⁻¹
  have hP_pow : ∫ x : ℝ, x ^ 2 ∂P = Γ := by
    rw [TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ hΓ.le]
    ring
  have hsplit :
      (fun x : ℝ ↦ 2⁻¹ * (Real.log ((Γ + N) / N) + (N + x ^ 2) / (Γ + N) - 1)) =
        fun x ↦ 2⁻¹ * (Real.log ((Γ + N) / N) + N / (Γ + N) - 1) +
          (2⁻¹ / (Γ + N)) * x ^ 2 := by
    ext x; ring
  simp_rw [Kernel.const_apply, hkl_pt]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ hnn), hsplit,
    integral_add (integrable_const _) (hP_int.const_mul _), integral_const,
    integral_const_mul, probReal_univ, smul_eq_mul, one_mul, hP_pow]
  congr 1
  have hlog_eq : Real.log ((Γ + N) / N) = Real.log (1 + Γ / N) := by
    congr 1; field_simp [hN.ne']; ring
  rw [hlog_eq]
  field_simp [(add_pos hΓ hN).ne']
  ring

/-- Non-vacuity witness for the Gaussian Channel Capacity–Cost Theorem: `Measure.dirac 0` satisfies
the power constraint strictly with zero mutual information (`< (1/2) * log (1 + Γ / N)`), while
`gaussianReal 0 Γ.toNNReal` attains exact positive capacity. -/
theorem exists_mutualInfo_awgnKernelOne_lt_and_eq :
    (0 < (1 / 2 : ℝ) * Real.log (1 + 1 / 1)) ∧
      mutualInfo (Measure.dirac 0 ⊗ₘ awgnKernelOne 1) <
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + 1 / 1)) ∧
      mutualInfo (gaussianReal 0 (1 : ℝ).toNNReal ⊗ₘ awgnKernelOne 1) =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + 1 / 1)) := by
  have hcap_pos : 0 < (1 / 2 : ℝ) * Real.log (1 + (1 : ℝ) / 1) := by
    have hlog : 0 < Real.log (1 + (1 : ℝ) / 1) := Real.log_pos (by norm_num)
    positivity
  have hdirac_zero : mutualInfo (Measure.dirac 0 ⊗ₘ awgnKernelOne 1) = 0 := by
    have hcomp : Measure.dirac (0 : ℝ) ⊗ₘ awgnKernelOne 1 =
        (Measure.dirac (0 : ℝ)).prod (gaussianReal 0 1) := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.prod_apply hs, lintegral_dirac, lintegral_dirac,
        awgnKernelOne_apply]
      simp [Real.toNNReal_one]
    rw [hcomp, mutualInfo_prod]
  refine ⟨hcap_pos, ?_, mutualInfo_awgnKernelOne_gaussianReal one_pos one_pos⟩
  rw [hdirac_zero]
  exact ENNReal.ofReal_pos.mpr hcap_pos

end CapacityCost

/-! ### Convexity and concavity of the standard Gaussian CDF -/

section CdfCurvature

private lemma deriv_cdf_gaussianReal_zero_one (x : ℝ) :
    deriv (cdf (gaussianReal 0 1)) x = gaussianPDFReal 0 1 x :=
  (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv

private lemma continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma strictAntiOn_gaussianPDFReal_zero_one_Ici :
    StrictAntiOn (gaussianPDFReal 0 1) (Ici 0) := fun x hx y _ hxy ↦ by
  have hsq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx two_ne_zero
  simp only [gaussianPDFReal_zero_one]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  linarith

private lemma strictMonoOn_gaussianPDFReal_zero_one_Iic :
    StrictMonoOn (gaussianPDFReal 0 1) (Iic 0) := fun x _ y hy hxy ↦ by
  have hneg : -y < -x := neg_lt_neg hxy
  have hny : 0 ≤ -y := neg_nonneg.mpr hy
  have hsq : y ^ 2 < x ^ 2 := by
    simpa [neg_sq] using pow_lt_pow_left₀ hneg hny two_ne_zero
  simp only [gaussianPDFReal_zero_one]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  linarith

/-- The standard Gaussian cumulative distribution function `cdf (gaussianReal 0 1)` is strictly
concave on `[0, ∞)`. -/
theorem strictConcaveOn_cdf_gaussianReal_zero_one_Ici :
    StrictConcaveOn ℝ (Ici 0) (cdf (gaussianReal 0 1)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    continuous_cdf_gaussianReal_zero_one.continuousOn ?_
  intro x hx y hy hxy
  rw [deriv_cdf_gaussianReal_zero_one, deriv_cdf_gaussianReal_zero_one]
  exact strictAntiOn_gaussianPDFReal_zero_one_Ici (interior_subset hx) (interior_subset hy) hxy

/-- The standard Gaussian cumulative distribution function `cdf (gaussianReal 0 1)` is concave
on `[0, ∞)`. -/
theorem concaveOn_cdf_gaussianReal_zero_one_Ici :
    ConcaveOn ℝ (Ici 0) (cdf (gaussianReal 0 1)) :=
  strictConcaveOn_cdf_gaussianReal_zero_one_Ici.concaveOn

/-- The standard Gaussian cumulative distribution function `cdf (gaussianReal 0 1)` is strictly
convex on `(-∞, 0]`. -/
theorem strictConvexOn_cdf_gaussianReal_zero_one_Iic :
    StrictConvexOn ℝ (Iic 0) (cdf (gaussianReal 0 1)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic 0)
    continuous_cdf_gaussianReal_zero_one.continuousOn ?_
  intro x hx y hy hxy
  rw [deriv_cdf_gaussianReal_zero_one, deriv_cdf_gaussianReal_zero_one]
  exact strictMonoOn_gaussianPDFReal_zero_one_Iic (interior_subset hx) (interior_subset hy) hxy

/-- The standard Gaussian cumulative distribution function `cdf (gaussianReal 0 1)` is convex
on `(-∞, 0]`. -/
theorem convexOn_cdf_gaussianReal_zero_one_Iic :
    ConvexOn ℝ (Iic 0) (cdf (gaussianReal 0 1)) :=
  strictConvexOn_cdf_gaussianReal_zero_one_Iic.convexOn

end CdfCurvature

end InformationTheory
