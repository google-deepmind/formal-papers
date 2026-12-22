module

public import PaperLib.Analysis.Fourier.Modulus
public import PaperLib.Analysis.Fourier.Summability.Kernels

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Convolution.Young

/-!
# Convolution Representations and Fejér / Abel–Poisson Convergence on `AddCircle T`

This module establishes the Haar-measure identities and convergence theorems for the periodic
summability kernels defined in `PaperLib.Analysis.Fourier.Summability.Kernels`: nonnegativity
of the Fejér kernel, exact Fourier coefficients and unit Haar mass of the Dirichlet, Fejér, and
Abel–Poisson kernels, convolution representations of the partial sums and means, the positive
approximate-identity engine on `AddCircle T`, and sup-norm and $L^p$ contractivity and boundary
approximation for Cesàro–Fejér means (`N → ∞`) and Abel–Poisson means (`r → 1⁻`, `𝓝[<] 1`).

## Main declarations

* `AddCircle.circleFejerKernel_re_nonneg`, `AddCircle.fourierCoeff_circleDirichletKernel`,
  `AddCircle.fourierCoeff_circleFejerKernel`, `AddCircle.fourierCoeff_circlePoissonKernel`,
  `AddCircle.integral_circleDirichletKernel`, `AddCircle.integral_circleFejerKernel`,
  `AddCircle.integral_circlePoissonKernel`: Fejér nonnegativity, kernel Fourier coefficients,
  and unit Haar mass.
* `AddCircle.circlePartialSum_eq_circleConv`, `AddCircle.circleCesaroMean_eq_circleConv`,
  `AddCircle.circlePoissonMean_eq_circleConv`: convolution representations of periodic partial
  sums and summability means.
* `AddCircle.continuous_circleCesaroMean`, `AddCircle.circleCesaroMeanContinuousMap`,
  `AddCircle.norm_circleCesaroMeanContinuousMap_le`, `AddCircle.tendstoUniformly_circleCesaroMean`,
  `AddCircle.tendsto_circleCesaroMeanContinuousMap`,
  `AddCircle.tendsto_norm_circleCesaroMeanContinuousMap_sub`,
  `AddCircle.eLpNorm_circleCesaroMean_le`, `AddCircle.tendsto_eLpNorm_circleCesaroMean_sub`,
  `AddCircle.circleCesaroMeanLp`, `AddCircle.norm_circleCesaroMeanLp_le`,
  `AddCircle.tendsto_circleCesaroMeanLp`, `AddCircle.tendsto_norm_circleCesaroMeanLp_sub`:
  Fejér contractivity and uniform / $L^p$ approximation.
* `AddCircle.continuous_circlePoissonMean`, `AddCircle.circlePoissonMeanContinuousMap`,
  `AddCircle.norm_circlePoissonMeanContinuousMap_le`,
  `AddCircle.tendstoUniformly_circlePoissonMean`,
  `AddCircle.tendsto_circlePoissonMeanContinuousMap`,
  `AddCircle.tendsto_norm_circlePoissonMeanContinuousMap_sub`,
  `AddCircle.eLpNorm_circlePoissonMean_le`, `AddCircle.tendsto_eLpNorm_circlePoissonMean_sub`,
  `AddCircle.circlePoissonMeanLp`, `AddCircle.norm_circlePoissonMeanLp_le`,
  `AddCircle.tendsto_circlePoissonMeanLp`, `AddCircle.tendsto_norm_circlePoissonMeanLp_sub`:
  Abel–Poisson contractivity and uniform / $L^p$ boundary convergence.

## References

* Diana Al Zareef, Ahmad El Hajj, Hassan Ibrahim, Antoine Zurek, *Convergence of a semi-explicit
  scheme for a one dimensional periodic nonlocal eikonal equation modeling dislocation
  dynamics*, arXiv:2501.18428 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal Topology

namespace AddCircle

private lemma summable_abs_pow_natAbs {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℤ ↦ |r| ^ k.natAbs :=
  Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one (abs_nonneg r) hr)
    (by simpa using summable_geometric_of_lt_one (abs_nonneg r) hr)

/-! ### 1. Kernel Fourier Coefficients, Unit Mass, and Convolution Representations -/

section KernelsHaar

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Nonnegativity `0 ≤ (circleFejerKernel N x).re` on `AddCircle T`. -/
theorem circleFejerKernel_re_nonneg (N : ℕ) (x : AddCircle T) :
    0 ≤ (circleFejerKernel N x).re := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change 0 ≤ (circleFejerKernel N (t : AddCircle T)).re
  by_cases hsin : Real.sin (Real.pi * t / T) = 0
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have ht : t = m • T := by
      rw [zsmul_eq_mul]; apply mul_left_cancel₀ Real.pi_ne_zero
      rw [show Real.pi * (m * T) = (m * Real.pi) * T by ring, hm]; field_simp [hT.out.ne']
    have hzero : (t : AddCircle T) = 0 := by rw [ht, AddCircle.coe_eq_zero_iff]; exact ⟨m, rfl⟩
    rw [hzero, circleFejerKernel_zero_right]; exact Nat.cast_nonneg N
  · rw [circleFejerKernel_coe_of_sin_ne_zero hN hsin, Complex.ofReal_re]; positivity

/-- Exact Fourier coefficients of `AddCircle.circleDirichletKernel N`. -/
theorem fourierCoeff_circleDirichletKernel (N : ℕ) (k : ℤ) :
    fourierCoeff (circleDirichletKernel (T := T) N) k =
      if k ∈ Finset.Icc (-(N : ℤ)) N then 1 else 0 := by
  have hfun : circleDirichletKernel (T := T) N =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fun x : AddCircle T ↦ fourier m x := by
    ext x; rw [circleDirichletKernel_def]; simp
  have hint : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
      Integrable (fun x : AddCircle T ↦ fourier m x) haarAddCircle :=
    fun m _ ↦ (fourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hfun, congr_fun (fourierCoeff_sum (Finset.Icc (-(N : ℤ)) N) _ hint) k, Finset.sum_apply]
  simp_rw [fourierCoeff_fourier, Pi.single_apply]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ absurd hk h)]; simp [hk]
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)]]; simp [hk]

/-- Exact Fourier coefficients of `AddCircle.circleFejerKernel N` for `1 ≤ N` (`0 < N`). -/
theorem fourierCoeff_circleFejerKernel {N : ℕ} (hN : 0 < N) (k : ℤ) :
    fourierCoeff (circleFejerKernel (T := T) N) k =
      ((max 0 (1 - |(k : ℝ)| / N) : ℝ) : ℂ) := by
  have hfun : circleFejerKernel (T := T) N =
      ∑ m ∈ Finset.Ioo (-(N : ℤ)) N,
        fun x : AddCircle T ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourier m x := by
    ext x; rw [circleFejerKernel_def]; simp
  have hint : ∀ m ∈ Finset.Ioo (-(N : ℤ)) N,
      Integrable (fun x : AddCircle T ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourier m x)
        haarAddCircle :=
    fun m _ ↦ (continuous_const.mul (fourier m).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hfun, congr_fun (fourierCoeff_sum (Finset.Ioo (-(N : ℤ)) N) _ hint) k, Finset.sum_apply]
  simp_rw [fourierCoeff_const_mul, fourierCoeff_fourier, Pi.single_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hk : k ∈ Finset.Ioo (-(N : ℤ)) N
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ absurd hk h)]
    simp only [↓reduceIte, mul_one]; rw [Finset.mem_Ioo] at hk
    have hlt : |(k : ℝ)| ≤ N := abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hN_pos).mpr hlt))]
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)]]
    rw [Finset.mem_Ioo] at hk
    have hge : (N : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.mpr (by omega)
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hN_pos).mpr hge)), Complex.ofReal_zero]

/-- Exact Fourier coefficients of `AddCircle.circlePoissonKernel r` for `|r| < 1`. -/
theorem fourierCoeff_circlePoissonKernel {r : ℝ} (hr : |r| < 1) (k : ℤ) :
    fourierCoeff (circlePoissonKernel (T := T) r) k = ((r ^ k.natAbs : ℝ) : ℂ) := by
  have hfun : circlePoissonKernel (T := T) r =
      fun x : AddCircle T ↦ ∑' m : ℤ, fourier m x • ((r ^ m.natAbs : ℝ) : ℂ) := by
    ext x; rw [circlePoissonKernel_of_abs_lt_one hr]
    exact tsum_congr fun m ↦ by simp [smul_eq_mul, mul_comm]
  have hsum : Summable fun m : ℤ ↦ ‖((r ^ m.natAbs : ℝ) : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_pow] using summable_abs_pow_natAbs hr
  rw [hfun, congr_fun (fourierCoeff_tsum_fourier_smul hsum) k]

/-- Unit Haar mass of `AddCircle.circleDirichletKernel N`. -/
theorem integral_circleDirichletKernel (N : ℕ) :
    ∫ x : AddCircle T, circleDirichletKernel N x ∂haarAddCircle = 1 := by
  simpa [fourierCoeff] using fourierCoeff_circleDirichletKernel (T := T) N 0

/-- Unit Haar mass of `AddCircle.circleFejerKernel N` for `1 ≤ N` (`0 < N`). -/
theorem integral_circleFejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ x : AddCircle T, circleFejerKernel N x ∂haarAddCircle = 1 := by
  simpa [fourierCoeff] using fourierCoeff_circleFejerKernel (T := T) hN 0

/-- Unit Haar mass of `AddCircle.circlePoissonKernel r` for `|r| < 1`. -/
theorem integral_circlePoissonKernel {r : ℝ} (hr : |r| < 1) :
    ∫ x : AddCircle T, circlePoissonKernel r x ∂haarAddCircle = 1 := by
  simpa [fourierCoeff] using fourierCoeff_circlePoissonKernel (T := T) hr 0

section ConvolutionRepresentations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Convolution representation of Fourier partial sums** for Haar-integrable `f`. -/
theorem circlePartialSum_eq_circleConv (N : ℕ) {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) :
    circlePartialSum N f x = circleConv (circleDirichletKernel N) f x := by
  rw [circleConv_apply, circleDirichletKernel_def]; simp_rw [Finset.sum_smul]
  rw [integral_finsetSum _ fun k _ ↦
    integrable_circleConv_slice_of_continuous_left (fourier k).continuous hf x]
  simp_rw [← circleConv_apply, circleConv_fourier_left]
  exact circlePartialSum_apply N f x

/-- **Convolution representation of Cesàro–Fejér means** for Haar-integrable `f`. -/
theorem circleCesaroMean_eq_circleConv (N : ℕ) {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) :
    circleCesaroMean N f x = circleConv (circleFejerKernel N) f x := by
  rw [circleCesaroMean_eq_sum, circleConv_apply, circleFejerKernel_def]; simp_rw [Finset.sum_smul]
  have hint : ∀ m ∈ Finset.Ioo (-(N : ℤ)) N,
      Integrable (fun y ↦ (((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourier m y) • f (x - y))
        haarAddCircle :=
    fun m _ ↦ integrable_circleConv_slice_of_continuous_left
      (continuous_const.mul (fourier m).continuous) hf x
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_smul, integral_smul, ← circleConv_apply, circleConv_fourier_left]

/-- **Convolution representation of Abel–Poisson means** for Haar-integrable `f`. -/
theorem circlePoissonMean_eq_circleConv (r : ℝ) {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) :
    circlePoissonMean r f x = circleConv (circlePoissonKernel r) f x := by
  by_cases hr : |r| < 1
  · rw [circlePoissonMean_of_abs_lt_one hr, circleConv_apply]
    have hpoint (y : AddCircle T) :
        circlePoissonKernel r y • f (x - y) =
          ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) • (fourier k y • f (x - y)) := by
      rw [circlePoissonKernel_of_abs_lt_one hr]
      have hclm := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f (x - y))).map_tsum
        (summable_circlePoissonKernel_term hr y)
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, mul_smul] at hclm
      exact hclm
    simp_rw [hpoint]
    have hint_k (k : ℤ) :
        Integrable (fun y ↦ ((r ^ k.natAbs : ℝ) : ℂ) • (fourier k y • f (x - y)))
          haarAddCircle :=
      (integrable_circleConv_slice_of_continuous_left (fourier k).continuous hf x).smul _
    have hsum_int : Summable fun k : ℤ ↦
        ∫ y, ‖((r ^ k.natAbs : ℝ) : ℂ) • (fourier k y • f (x - y))‖ ∂haarAddCircle := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_abs_pow_natAbs hr).mul_right (∫ y, ‖f (x - y)‖ ∂haarAddCircle))
      have heq (y : AddCircle T) :
          ‖((r ^ k.natAbs : ℝ) : ℂ) • (fourier k y • f (x - y))‖ =
            |r| ^ k.natAbs * ‖f (x - y)‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow, fourier_apply,
          Circle.norm_coe, one_mul]
      simp_rw [heq, integral_const_mul]; exact le_rfl
    rw [← integral_tsum_of_summable_integral_norm hint_k hsum_int]
    refine tsum_congr fun k ↦ ?_
    simp_rw [integral_smul, ← circleConv_apply, circleConv_fourier_left]
  · rw [circlePoissonMean_of_one_le_abs (not_lt.mp hr),
      funext (circlePoissonKernel_of_one_le_abs (T := T) (not_lt.mp hr))]
    simp

end ConvolutionRepresentations

/-! ### 2. Positive Approximate-Identity Engine on `AddCircle T` -/

private lemma norm_eq_re_of_im_zero_of_re_nonneg {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) :
    ‖z‖ = z.re := by
  have hz : (z.re : ℂ) = z := Complex.ext rfl him.symm
  conv_lhs => rw [← hz]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

private lemma integral_norm_le_one_of_re_nonneg_of_integral_le {k : AddCircle T → ℂ}
    (hk_im : ∀ x, (k x).im = 0) (hk_re : ∀ x, 0 ≤ (k x).re)
    (hk_int : (∫ x : AddCircle T, k x ∂haarAddCircle).re ≤ 1) (hk_cont : Continuous k) :
    ∫ x : AddCircle T, ‖k x‖ ∂haarAddCircle ≤ 1 := by
  have hk_intble : Integrable k haarAddCircle :=
    hk_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [funext fun x ↦ norm_eq_re_of_im_zero_of_re_nonneg (hk_im x) (hk_re x)]
  have hre_comm : ∫ x : AddCircle T, (k x).re ∂haarAddCircle =
      (∫ x : AddCircle T, k x ∂haarAddCircle).re := by
    simpa using (Complex.reCLM.integral_comp_comm hk_intble)
  exact hre_comm.trans_le hk_int

private lemma norm_circleConv_le_norm_of_kernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {k : AddCircle T → ℂ} (hk_cont : Continuous k) (hk_im : ∀ x, (k x).im = 0)
    (hk_re : ∀ x, 0 ≤ (k x).re) (hk_int : (∫ x : AddCircle T, k x ∂haarAddCircle).re ≤ 1)
    (f : C(AddCircle T, E)) (x : AddCircle T) : ‖circleConv k f x‖ ≤ ‖f‖ :=
  (norm_circleConv_le_of_norm_le (hk_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
    f.norm_coe_le_norm x).trans
    (mul_le_of_le_one_left (norm_nonneg f)
      (integral_norm_le_one_of_re_nonneg_of_integral_le hk_im hk_re hk_int hk_cont))

private lemma eLpNorm_circleConv_le_of_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : AddCircle T → ℂ} (hk_cont : Continuous k) (hk_im : ∀ x, (k x).im = 0)
    (hk_re : ∀ x, 0 ≤ (k x).re) (hk_int : (∫ x : AddCircle T, k x ∂haarAddCircle).re ≤ 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : AddCircle T → E} (hf : AEStronglyMeasurable f haarAddCircle) :
    eLpNorm (circleConv k f) p haarAddCircle ≤ eLpNorm f p haarAddCircle := by
  rw [circleConv_eq_convolution]
  have h1 : eLpNorm k 1 haarAddCircle ≤ 1 := by
    have hint : Integrable k haarAddCircle :=
      hk_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [eLpNorm_one_eq_lintegral_eNorm hk_cont.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    exact (ENNReal.ofReal_le_ofReal
      (integral_norm_le_one_of_re_nonneg_of_integral_le hk_im hk_re hk_int hk_cont)).trans_eq
      ENNReal.ofReal_one
  calc
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ, haarAddCircle] f) p haarAddCircle
        ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := E)‖ₑ * eLpNorm k 1 haarAddCircle *
            eLpNorm f p haarAddCircle :=
          MeasureTheory.eLpNorm_convolution_le _ hk_cont.aestronglyMeasurable hf hp
    _ ≤ 1 * 1 * eLpNorm f p haarAddCircle :=
          mul_le_mul' (mul_le_mul' ContinuousLinearMap.opENorm_lsmul_le h1) le_rfl
    _ = eLpNorm f p haarAddCircle := by simp

private lemma tendstoUniformly_circleConv_of_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {k : ι → AddCircle T → ℂ}
    (hk_cont : ∀ᶠ i in l, Continuous (k i)) (hk_im : ∀ᶠ i in l, ∀ x, (k i x).im = 0)
    (hk_re : ∀ᶠ i in l, ∀ x, 0 ≤ (k i x).re)
    (hk_mass : ∀ᶠ i in l, ∫ x : AddCircle T, k i x ∂haarAddCircle = 1)
    (hk_tail : ∀ δ > 0, ∀ η > 0, ∀ᶠ i in l, ∀ y : AddCircle T, δ ≤ ‖y‖ → ‖k i y‖ ≤ η)
    (f : C(AddCircle T, E)) :
    TendstoUniformly (fun i x ↦ circleConv (k i) f x) f l := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous)) (ε / 2) (half_pos hε)
  set η : ℝ := (ε / 4) / (2 * ‖f‖ + 1)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  filter_upwards [hk_cont, hk_im, hk_re, hk_mass, hk_tail δ hδ η hη] with
    i hci himi hrei hmi hti x
  rw [dist_comm, dist_eq_norm]
  have hint_k : Integrable (k i) haarAddCircle :=
    hci.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm_k1 : ∫ y : AddCircle T, ‖k i y‖ ∂haarAddCircle = 1 := by
    rw [funext fun y ↦ norm_eq_re_of_im_zero_of_re_nonneg (himi y) (hrei y)]
    have hre_comm : ∫ y : AddCircle T, (k i y).re ∂haarAddCircle =
        (∫ y : AddCircle T, k i y ∂haarAddCircle).re := by
      simpa using (Complex.reCLM.integral_comp_comm hint_k)
    rw [hre_comm, hmi, Complex.one_re]
  have hdiff : circleConv (k i) f x - f x =
      ∫ y : AddCircle T, k i y • (f (x - y) - f x) ∂haarAddCircle := by
    have hconst : circleConv (k i) (fun _ ↦ f x) x = f x := by
      rw [circleConv_const, hmi, one_smul]
    have hsub := congr_fun (circleConv_sub_right_of_continuous_left hci
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const (f x))) x
    rw [Pi.sub_apply, hconst, circleConv_apply] at hsub; exact hsub.symm
  rw [hdiff]
  have hbound : ‖∫ y : AddCircle T, k i y • (f (x - y) - f x) ∂haarAddCircle‖ ≤
      ∫ y : AddCircle T, ((ε / 2) * ‖k i y‖ + η * (2 * ‖f‖ + 1)) ∂haarAddCircle := by
    refine norm_integral_le_of_norm_le ((hint_k.norm.const_mul (ε / 2)).add (integrable_const _))
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul]
    rcases lt_or_ge ‖y‖ δ with hy | hy
    · have hfy : ‖f (x - y) - f x‖ ≤ ε / 2 := by
        rw [← dist_eq_norm]; exact (hdist (by simpa [dist_eq_norm] using hy)).le
      have h1 := mul_le_mul_of_nonneg_left hfy (norm_nonneg (k i y))
      linarith [mul_pos hη (by positivity : (0 : ℝ) < 2 * ‖f‖ + 1)]
    · have hfy : ‖f (x - y) - f x‖ ≤ 2 * ‖f‖ + 1 := by
        linarith [(norm_sub_le (f (x - y)) (f x)).trans
          (add_le_add (f.norm_coe_le_norm (x - y)) (f.norm_coe_le_norm x))]
      have h1 := mul_le_mul (hti y hy) hfy (norm_nonneg _) hη.le
      linarith [mul_nonneg (half_pos hε).le (norm_nonneg (k i y))]
  have hint_eval :
      ∫ y : AddCircle T, ((ε / 2) * ‖k i y‖ + η * (2 * ‖f‖ + 1)) ∂haarAddCircle =
        ε / 2 + ε / 4 := by
    rw [integral_add (hint_k.norm.const_mul (ε / 2)) (integrable_const _), integral_const_mul,
      hnorm_k1, mul_one, integral_const]
    simp only [probReal_univ, one_smul, η]; rw [div_mul_cancel₀ _ (by positivity)]
  linarith [hbound.trans_eq hint_eval]

private lemma tendsto_eLpNorm_circleConv_sub_of_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {k : ι → AddCircle T → ℂ}
    (hk_cont : ∀ᶠ i in l, Continuous (k i)) (hk_im : ∀ᶠ i in l, ∀ x, (k i x).im = 0)
    (hk_re : ∀ᶠ i in l, ∀ x, 0 ≤ (k i x).re)
    (hk_mass : ∀ᶠ i in l, ∫ x : AddCircle T, k i x ∂haarAddCircle = 1)
    (hk_tail : ∀ δ > 0, ∀ η > 0, ∀ᶠ i in l, ∀ y : AddCircle T, δ ≤ ‖y‖ → ‖k i y‖ ≤ η)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : AddCircle T → E}
    (hf : MemLp f p haarAddCircle) :
    Tendsto (fun i ↦ eLpNorm (circleConv (k i) f - f) p haarAddCircle) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hfin
  · exact Eventually.of_forall fun _ ↦ le_top
  set δ : ℝ := ε.toReal / 3
  have hδ_pos : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hfin) (by positivity)
  have hδ_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨g₀, hg_dist, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp_top hδ_ne
  let g : C(AddCircle T, E) := g₀.toContinuousMap
  have hfg_le : eLpNorm (f - ⇑g) p haarAddCircle ≤ ENNReal.ofReal δ := hg_dist
  have hfg_int : Integrable f haarAddCircle := hf.integrable hp
  have hg_int : Integrable g haarAddCircle :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hunif := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_circleConv_of_tail hk_cont hk_im hk_re hk_mass hk_tail g) δ hδ_pos
  filter_upwards [hk_cont, hk_im, hk_re, hk_mass, hunif] with i hci himi hrei hmi hgi
  have hdecomp : circleConv (k i) f - f =
      (circleConv (k i) (f - ⇑g) + (circleConv (k i) g - ⇑g)) - (f - ⇑g) := by
    rw [circleConv_sub_right_of_continuous_left hci hfg_int hg_int]
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; abel
  have hm2 : AEStronglyMeasurable (circleConv (k i) g - ⇑g) haarAddCircle :=
    ((continuous_circleConv_left hci hg_int).sub g.continuous).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (f - ⇑g) haarAddCircle :=
    hf.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable
  have h1 : eLpNorm (circleConv (k i) (f - ⇑g)) p haarAddCircle ≤ ENNReal.ofReal δ :=
    (eLpNorm_circleConv_le_of_kernel hci himi hrei (by rw [hmi, Complex.one_re]) hp hm3).trans
      hfg_le
  have h2 : eLpNorm (circleConv (k i) g - ⇑g) p haarAddCircle ≤ ENNReal.ofReal δ := by
    refine (eLpNorm_le_of_ae_bound (C := δ) hm2 (Eventually.of_forall fun x ↦ ?_)).trans ?_
    · rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]; exact (hgi x).le
    · simp [measure_univ]
  have hstep1 : eLpNorm (circleConv (k i) f - f) p haarAddCircle ≤
      eLpNorm (circleConv (k i) (f - ⇑g) + (circleConv (k i) g - ⇑g)) p haarAddCircle +
        eLpNorm (f - ⇑g) p haarAddCircle := by
    rw [hdecomp]
    exact eLpNorm_sub_le (f := circleConv (k i) (f - ⇑g) + (circleConv (k i) g - ⇑g))
      (g := f - ⇑g) hp
  have hstep2 :
      eLpNorm (circleConv (k i) (f - ⇑g) + (circleConv (k i) g - ⇑g)) p haarAddCircle ≤
        eLpNorm (circleConv (k i) (f - ⇑g)) p haarAddCircle +
          eLpNorm (circleConv (k i) g - ⇑g) p haarAddCircle :=
    eLpNorm_add_le (f := circleConv (k i) (f - ⇑g)) (g := circleConv (k i) g - ⇑g) hp
  have hsum : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ = ε := by
    rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
      ← ENNReal.ofReal_add (add_nonneg hδ_pos.le hδ_pos.le) hδ_pos.le]
    have h3 : δ + δ + δ = ε.toReal := by simp only [δ]; ring
    rw [h3, ENNReal.ofReal_toReal hfin]
  exact (hstep1.trans (add_le_add hstep2 le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) hfg_le).trans_eq hsum)

private lemma exists_lift_sin_sq_ge (y : AddCircle T) :
    ∃ t : ℝ, (t : AddCircle T) = y ∧ 4 * (‖y‖ / T) ^ 2 ≤ Real.sin (Real.pi * t / T) ^ 2 := by
  obtain ⟨t, ht_coe, ht_norm⟩ := exists_coe_eq_and_abs_eq_norm y
  have ht_le : |t| ≤ T / 2 :=
    ht_norm.trans_le (by simpa [abs_of_pos hT.out] using norm_le_half_period T hT.out.ne')
  refine ⟨t, ht_coe, ?_⟩
  have harg₁ : Real.pi * |t| / T ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hT.out]
    exact (mul_le_mul_of_nonneg_left ht_le Real.pi_pos.le).trans_eq (by ring)
  have hjordan := Real.mul_le_sin (by have := hT.out; positivity) harg₁
  rw [show 2 / Real.pi * (Real.pi * |t| / T) = 2 * (‖y‖ / T) by
    rw [ht_norm]; field_simp [Real.pi_ne_zero]] at hjordan
  have hsq_abs : Real.sin (Real.pi * |t| / T) ^ 2 = Real.sin (Real.pi * t / T) ^ 2 := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, mul_neg, neg_div]
  rw [← hsq_abs, show 4 * (‖y‖ / T) ^ 2 = (2 * (‖y‖ / T)) ^ 2 by ring]
  exact pow_le_pow_left₀ (by have := hT.out; positivity) hjordan 2

private lemma tail_circleFejerKernel {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ y : AddCircle T, δ ≤ ‖y‖ → ‖circleFejerKernel N y‖ ≤ η := by
  have hT_pos := hT.out
  set C : ℝ := T ^ 2 / (4 * δ ^ 2)
  have hlim : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hη)] with N hN hN_lt y hy
  obtain ⟨t, ht_coe, hsin⟩ := exists_lift_sin_sq_ge y
  have hid := congrArg Complex.re (mul_sin_sq_circleFejerKernel_coe (T := T) N t)
  rw [← ofReal_re_circleFejerKernel, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re] at hid
  have hsin_δ : 4 * (δ / T) ^ 2 ≤ Real.sin (Real.pi * t / T) ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hy hT_pos.le) 2) (by positivity)).trans hsin
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmul : (N : ℝ) * (4 * (δ / T) ^ 2) * ‖circleFejerKernel N y‖ ≤ 1 := by
    rw [← ht_coe, norm_eq_re_of_im_zero_of_re_nonneg (circleFejerKernel_im N _)
      (circleFejerKernel_re_nonneg N _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_δ hN_pos.le)
      (circleFejerKernel_re_nonneg N _)).trans (hid.trans_le (Real.sin_sq_le_one _))
  refine (((le_div_iff₀' (by positivity)).mpr hmul).trans_eq ?_).trans hN_lt.le
  simp only [C]; field_simp [hT_pos.ne', hδ.ne', hN_pos.ne']

private lemma tail_circlePoissonKernel {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ y : AddCircle T, δ ≤ ‖y‖ → ‖circlePoissonKernel r y‖ ≤ η := by
  have hT_pos := hT.out
  set D : ℝ := 8 * (δ / T) ^ 2
  have hD_pos : 0 < D := by positivity
  have hlim : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) / D) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ (1 - r ^ 2) / D := by fun_prop
    exact (show (1 - (1 : ℝ) ^ 2) / D = 0 by ring) ▸ (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num),
    hlim.eventually (gt_mem_nhds hη)] with r hr hr_lt y hy
  have habs_r : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨t, ht_coe, hsin⟩ := exists_lift_sin_sq_ge y
  rw [← ht_coe, norm_eq_re_of_im_zero_of_re_nonneg (circlePoissonKernel_im r _)
    (circlePoissonKernel_re_nonneg r _), circlePoissonKernel_coe_eq habs_r, Complex.ofReal_re]
  have hsin_δ : 4 * (δ / T) ^ 2 ≤ Real.sin (Real.pi * t / T) ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hy hT_pos.le) 2) (by positivity)).trans hsin
  set φ : ℝ := Real.pi * t / T
  have hcos : 1 - 2 * r * Real.cos (2 * Real.pi * t / T) + r ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin φ ^ 2 := by
    rw [show 2 * Real.pi * t / T = 2 * φ by simp only [φ]; ring, Real.cos_two_mul']
    linear_combination -2 * r * Real.sin_sq_add_cos_sq φ
  have hden_ge : D ≤ 1 - 2 * r * Real.cos (2 * Real.pi * t / T) + r ^ 2 := by
    rw [hcos]
    have hr_half : (1 / 2 : ℝ) ≤ r := hr.1.le
    have hprod : D ≤ 4 * r * Real.sin φ ^ 2 :=
      (show D = 4 * (1 / 2) * (4 * (δ / T) ^ 2) by simp only [D]; ring).le.trans (by gcongr)
    linarith [sq_nonneg (1 - r)]
  exact (div_le_div_of_nonneg_left (by nlinarith [hr.1, hr.2]) hD_pos hden_ge).trans hr_lt.le

end KernelsHaar

/-! ### 3. Fejér and Abel–Poisson Contractivity and Boundary Convergence -/

section FejerAndPoissonConvergence

variable {T : ℝ} [hT : Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Continuity of `AddCircle.circleCesaroMean N f` for any `f : AddCircle T → E`. -/
@[fun_prop] theorem continuous_circleCesaroMean (N : ℕ) (f : AddCircle T → E) :
    Continuous (circleCesaroMean N f) := by
  rw [funext (circleCesaroMean_eq_sum N f)]; fun_prop

/-- Bundled Cesàro–Fejér mean on `C(AddCircle T, E)`. -/
def circleCesaroMeanContinuousMap (N : ℕ) (f : C(AddCircle T, E)) : C(AddCircle T, E) :=
  ⟨circleCesaroMean N f, continuous_circleCesaroMean N f⟩

/-- Coercion of `AddCircle.circleCesaroMeanContinuousMap N f` to a function agrees with
`AddCircle.circleCesaroMean N f`. -/
@[simp, grind =] theorem coe_circleCesaroMeanContinuousMap (N : ℕ) (f : C(AddCircle T, E)) :
    ⇑(circleCesaroMeanContinuousMap N f) = circleCesaroMean N f := by rfl

private lemma integral_re_circleFejerKernel_le (N : ℕ) :
    (∫ x : AddCircle T, circleFejerKernel N x ∂haarAddCircle).re ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [integral_circleFejerKernel hN, Complex.one_re]

/-- **Sup-norm contractivity of Cesàro–Fejér means** on `C(AddCircle T, E)`. -/
theorem norm_circleCesaroMeanContinuousMap_le (N : ℕ) (f : C(AddCircle T, E)) :
    ‖circleCesaroMeanContinuousMap N f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro x
  rw [coe_circleCesaroMeanContinuousMap, circleCesaroMean_eq_circleConv N
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) x]
  exact norm_circleConv_le_norm_of_kernel (continuous_circleFejerKernel N) (circleFejerKernel_im N)
    (circleFejerKernel_re_nonneg N) (integral_re_circleFejerKernel_le N) f x

/-- **Fejér's Uniform Approximation Theorem** (`TendstoUniformly` form) on `C(AddCircle T, E)`. -/
theorem tendstoUniformly_circleCesaroMean [CompleteSpace E] (f : C(AddCircle T, E)) :
    TendstoUniformly (fun N ↦ circleCesaroMean N f) f atTop := by
  rw [show (fun N x ↦ circleCesaroMean N f x) = fun N x ↦ circleConv (circleFejerKernel N) f x from
    funext fun N ↦ funext (circleCesaroMean_eq_circleConv N
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)))]
  exact tendstoUniformly_circleConv_of_tail
    (Eventually.of_forall continuous_circleFejerKernel)
    (Eventually.of_forall circleFejerKernel_im)
    (Eventually.of_forall circleFejerKernel_re_nonneg)
    ((eventually_gt_atTop 0).mono fun _ hN ↦ integral_circleFejerKernel hN)
    (fun _ hδ _ hη ↦ tail_circleFejerKernel hδ hη) f

/-- **Fejér's Uniform Approximation Theorem** (`C(AddCircle T, E)` `Tendsto` form). -/
theorem tendsto_circleCesaroMeanContinuousMap [CompleteSpace E] (f : C(AddCircle T, E)) :
    Tendsto (fun N ↦ circleCesaroMeanContinuousMap N f) atTop (𝓝 f) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr (tendstoUniformly_circleCesaroMean f)

/-- **Fejér's Uniform Approximation Theorem** (sup-norm difference `Tendsto` form). -/
theorem tendsto_norm_circleCesaroMeanContinuousMap_sub [CompleteSpace E] (f : C(AddCircle T, E)) :
    Tendsto (fun N ↦ ‖circleCesaroMeanContinuousMap N f - f‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_circleCesaroMeanContinuousMap f)

/-- **$L^p$ contractivity of Cesàro–Fejér means** on `AddCircle T` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_circleCesaroMean_le {p : ℝ≥0∞} (hp : 1 ≤ p) (N : ℕ) {f : AddCircle T → E}
    (hf : MemLp f p haarAddCircle) :
    eLpNorm (circleCesaroMean N f) p haarAddCircle ≤ eLpNorm f p haarAddCircle := by
  rw [funext (circleCesaroMean_eq_circleConv N (hf.integrable hp))]
  exact eLpNorm_circleConv_le_of_kernel (continuous_circleFejerKernel N) (circleFejerKernel_im N)
    (circleFejerKernel_re_nonneg N) (integral_re_circleFejerKernel_le N) hp hf.aestronglyMeasurable

/-- **Fejér's $L^p$ Approximation Theorem** (`eLpNorm` form) for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_circleCesaroMean_sub [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {f : AddCircle T → E} (hf : MemLp f p haarAddCircle) :
    Tendsto (fun N ↦ eLpNorm (circleCesaroMean N f - f) p haarAddCircle) atTop (𝓝 0) := by
  simp_rw [fun N ↦ funext (circleCesaroMean_eq_circleConv N (hf.integrable hp))]
  exact tendsto_eLpNorm_circleConv_sub_of_tail
    (Eventually.of_forall continuous_circleFejerKernel)
    (Eventually.of_forall circleFejerKernel_im)
    (Eventually.of_forall circleFejerKernel_re_nonneg)
    ((eventually_gt_atTop 0).mono fun _ hN ↦ integral_circleFejerKernel hN)
    (fun _ hδ _ hη ↦ tail_circleFejerKernel hδ hη) hp hp_top hf

/-- Bundled Cesàro–Fejér mean on `Lp E p (haarAddCircle (T := T))`. -/
def circleCesaroMeanLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (f : Lp E p (haarAddCircle (T := T))) :
    Lp E p (haarAddCircle (T := T)) :=
  ContinuousMap.toLp p haarAddCircle ℂ ⟨circleCesaroMean N f, continuous_circleCesaroMean N f⟩

/-- Almost-everywhere evaluation of `AddCircle.circleCesaroMeanLp` on `AddCircle T`. -/
theorem coeFn_circleCesaroMeanLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp E p (haarAddCircle (T := T))) :
    ⇑(circleCesaroMeanLp p N f) =ᵐ[haarAddCircle] circleCesaroMean N f :=
  ContinuousMap.coeFn_toLp haarAddCircle ⟨circleCesaroMean N f, continuous_circleCesaroMean N f⟩

/-- **Bundled $L^p$ contractivity of Cesàro–Fejér means** for `1 ≤ p ≤ ∞`. -/
theorem norm_circleCesaroMeanLp_le (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (N : ℕ)
    (f : Lp E p (haarAddCircle (T := T))) : ‖circleCesaroMeanLp p N f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  rw [eLpNorm_congr_ae (coeFn_circleCesaroMeanLp p N f)]
  exact eLpNorm_circleCesaroMean_le hp.out N (Lp.memLp f)

/-- **Fejér's $L^p$ Approximation Theorem** (bundled `Lp` `Tendsto` form) for `1 ≤ p < ∞`. -/
theorem tendsto_circleCesaroMeanLp [CompleteSpace E] (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (f : Lp E p (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ circleCesaroMeanLp p N f) atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_circleCesaroMean_sub hp.out hp_top (Lp.memLp f)).congr fun N ↦
    eLpNorm_congr_ae ?_
  filter_upwards [coeFn_circleCesaroMeanLp p N f] with x hx; simp [hx]

/-- **Fejér's $L^p$ Approximation Theorem** (bundled `Lp` norm difference `Tendsto` form). -/
theorem tendsto_norm_circleCesaroMeanLp_sub [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (f : Lp E p (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ ‖circleCesaroMeanLp p N f - f‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_circleCesaroMeanLp p hp_top f)

/-- Continuity of `AddCircle.circlePoissonMean r f` when `f` is Haar-integrable. -/
theorem continuous_circlePoissonMean (r : ℝ) {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) : Continuous (circlePoissonMean r f) := by
  rw [funext (circlePoissonMean_eq_circleConv r hf)]
  exact continuous_circleConv_left (continuous_circlePoissonKernel r) hf

/-- Bundled Abel–Poisson mean on `C(AddCircle T, E)`. -/
def circlePoissonMeanContinuousMap (r : ℝ) (f : C(AddCircle T, E)) :
    C(AddCircle T, E) :=
  ⟨circlePoissonMean r f,
    continuous_circlePoissonMean r (f.continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))⟩

/-- Coercion of `AddCircle.circlePoissonMeanContinuousMap r f` to a function agrees with
`AddCircle.circlePoissonMean r f`. -/
@[simp, grind =] theorem coe_circlePoissonMeanContinuousMap (r : ℝ)
    (f : C(AddCircle T, E)) :
    ⇑(circlePoissonMeanContinuousMap r f) = circlePoissonMean r f := by rfl

private lemma integral_re_circlePoissonKernel_le (r : ℝ) :
    (∫ x : AddCircle T, circlePoissonKernel r x ∂haarAddCircle).re ≤ 1 := by
  by_cases hr : |r| < 1
  · rw [integral_circlePoissonKernel hr, Complex.one_re]
  · rw [funext (circlePoissonKernel_of_one_le_abs (T := T) (not_lt.mp hr))]; simp

/-- **Sup-norm contractivity of Abel–Poisson means** on `C(AddCircle T, E)` for all `r : ℝ`. -/
theorem norm_circlePoissonMeanContinuousMap_le (r : ℝ) (f : C(AddCircle T, E)) :
    ‖circlePoissonMeanContinuousMap r f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro x
  rw [coe_circlePoissonMeanContinuousMap, circlePoissonMean_eq_circleConv r
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) x]
  exact norm_circleConv_le_norm_of_kernel (continuous_circlePoissonKernel r)
    (circlePoissonKernel_im r) (circlePoissonKernel_re_nonneg r)
    (integral_re_circlePoissonKernel_le r) f x

/-- **Abel–Poisson Uniform Boundary Convergence** (`TendstoUniformly` form as `r → 1⁻`). -/
theorem tendstoUniformly_circlePoissonMean [CompleteSpace E] (f : C(AddCircle T, E)) :
    TendstoUniformly (fun r : ℝ ↦ circlePoissonMean r f) f (𝓝[<] 1) := by
  rw [show (fun (r : ℝ) x ↦ circlePoissonMean r f x) =
      fun r x ↦ circleConv (circlePoissonKernel r) f x from
    funext fun r ↦ funext (circlePoissonMean_eq_circleConv r
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)))]
  exact tendstoUniformly_circleConv_of_tail
    (Eventually.of_forall continuous_circlePoissonKernel)
    (Eventually.of_forall circlePoissonKernel_im)
    (Eventually.of_forall circlePoissonKernel_re_nonneg)
    (eventually_of_mem (Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num))
      fun _ hr ↦ integral_circlePoissonKernel (abs_lt.mpr hr))
    (fun _ hδ _ hη ↦ tail_circlePoissonKernel hδ hη) f

/-- **Abel–Poisson Uniform Boundary Convergence** (`C(AddCircle T, E)` `Tendsto` form). -/
theorem tendsto_circlePoissonMeanContinuousMap [CompleteSpace E] (f : C(AddCircle T, E)) :
    Tendsto (fun r : ℝ ↦ circlePoissonMeanContinuousMap r f) (𝓝[<] 1) (𝓝 f) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr (tendstoUniformly_circlePoissonMean f)

/-- **Abel–Poisson Uniform Boundary Convergence** (sup-norm difference `Tendsto` form). -/
theorem tendsto_norm_circlePoissonMeanContinuousMap_sub [CompleteSpace E] (f : C(AddCircle T, E)) :
    Tendsto (fun r : ℝ ↦ ‖circlePoissonMeanContinuousMap r f - f‖) (𝓝[<] 1) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_circlePoissonMeanContinuousMap f)

/-- **$L^p$ contractivity of Abel–Poisson means** on `AddCircle T` for `1 ≤ p ≤ ∞` and all
`r : ℝ`. -/
theorem eLpNorm_circlePoissonMean_le {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ)
    {f : AddCircle T → E} (hf : MemLp f p haarAddCircle) :
    eLpNorm (circlePoissonMean r f) p haarAddCircle ≤ eLpNorm f p haarAddCircle := by
  rw [funext (circlePoissonMean_eq_circleConv r (hf.integrable hp))]
  exact eLpNorm_circleConv_le_of_kernel (continuous_circlePoissonKernel r)
    (circlePoissonKernel_im r) (circlePoissonKernel_re_nonneg r)
    (integral_re_circlePoissonKernel_le r) hp hf.aestronglyMeasurable

/-- **Abel–Poisson $L^p$ Boundary Convergence** (`eLpNorm` form as `r → 1⁻`) for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_circlePoissonMean_sub [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {f : AddCircle T → E} (hf : MemLp f p haarAddCircle) :
    Tendsto (fun r : ℝ ↦ eLpNorm (circlePoissonMean r f - f) p haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  simp_rw [fun r ↦ funext (circlePoissonMean_eq_circleConv r (hf.integrable hp))]
  exact tendsto_eLpNorm_circleConv_sub_of_tail
    (Eventually.of_forall continuous_circlePoissonKernel)
    (Eventually.of_forall circlePoissonKernel_im)
    (Eventually.of_forall circlePoissonKernel_re_nonneg)
    (eventually_of_mem (Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num))
      fun _ hr ↦ integral_circlePoissonKernel (abs_lt.mpr hr))
    (fun _ hδ _ hη ↦ tail_circlePoissonKernel hδ hη) hp hp_top hf

/-- Bundled Abel–Poisson mean on `Lp E p (haarAddCircle (T := T))`. -/
def circlePoissonMeanLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (r : ℝ)
    (f : Lp E p (haarAddCircle (T := T))) : Lp E p (haarAddCircle (T := T)) :=
  ContinuousMap.toLp p haarAddCircle ℂ
    ⟨circlePoissonMean r f, continuous_circlePoissonMean r ((Lp.memLp f).integrable hp.out)⟩

/-- Almost-everywhere evaluation of `AddCircle.circlePoissonMeanLp` on `AddCircle T`. -/
theorem coeFn_circlePoissonMeanLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (r : ℝ)
    (f : Lp E p (haarAddCircle (T := T))) :
    ⇑(circlePoissonMeanLp p r f) =ᵐ[haarAddCircle] circlePoissonMean r f :=
  ContinuousMap.coeFn_toLp haarAddCircle
    ⟨circlePoissonMean r f, continuous_circlePoissonMean r ((Lp.memLp f).integrable hp.out)⟩

/-- **Bundled $L^p$ contractivity of Abel–Poisson means** for `1 ≤ p ≤ ∞` and all `r : ℝ`. -/
theorem norm_circlePoissonMeanLp_le (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (r : ℝ)
    (f : Lp E p (haarAddCircle (T := T))) : ‖circlePoissonMeanLp p r f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  rw [eLpNorm_congr_ae (coeFn_circlePoissonMeanLp p r f)]
  exact eLpNorm_circlePoissonMean_le hp.out r (Lp.memLp f)

/-- **Abel–Poisson $L^p$ Boundary Convergence** (bundled `Lp` `Tendsto` form as `r → 1⁻`) for
`1 ≤ p < ∞`. -/
theorem tendsto_circlePoissonMeanLp [CompleteSpace E] (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (f : Lp E p (haarAddCircle (T := T))) :
    Tendsto (fun r : ℝ ↦ circlePoissonMeanLp p r f) (𝓝[<] 1) (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_circlePoissonMean_sub hp.out hp_top (Lp.memLp f)).congr fun r ↦
    eLpNorm_congr_ae ?_
  filter_upwards [coeFn_circlePoissonMeanLp p r f] with x hx; simp [hx]

/-- **Abel–Poisson $L^p$ Boundary Convergence** (bundled `Lp` norm difference `Tendsto` form). -/
theorem tendsto_norm_circlePoissonMeanLp_sub [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (f : Lp E p (haarAddCircle (T := T))) :
    Tendsto (fun r : ℝ ↦ ‖circlePoissonMeanLp p r f - f‖) (𝓝[<] 1) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_circlePoissonMeanLp p hp_top f)

end FejerAndPoissonConvergence

end AddCircle
