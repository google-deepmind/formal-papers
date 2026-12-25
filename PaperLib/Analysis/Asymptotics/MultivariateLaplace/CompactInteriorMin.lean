module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Multivariate Laplace's Method at Nondegenerate Interior Minima

This module develops multivariate Laplace asymptotics for integrals of the form
$$\int_{A} \mathrm{e}^{-M f(t)} g(t)\,\mathrm{d}t$$
over measurable subsets $A \subseteq \mathbb{R}^d$ (modeled canonically as
`EuclideanSpace ℝ (Fin d)`), at a nondegenerate interior minimum $t_0 \in \mathrm{int}(A)$:

1. **Second-order Peano Taylor theorem for $C^2$ maps (`ContDiffAt.isLittleO_sub_taylor_two`)**:
   second-order little-$o$ Taylor expansion for arbitrary $C^2$ maps between real normed spaces,
   together with Hilbert-space gradient and Hessian-operator versions.
2. **Spectral diagonalization and determinant positivity**: connecting positive-definite symmetric
   linear operators on `EuclideanSpace ℝ (Fin d)` (`∀ v ≠ 0, 0 < ⟪T v, v⟫`) to strictly positive
   eigenvalues, diagonalized quadratic forms, and `0 < T.det`.
3. **Multivariate Laplace's method (`Asymptotics.tendsto_mvLaplace_interior_min` and
   `Asymptotics.isEquivalent_mvLaplace_interior_min`)**: Banach-space-valued limits and scalar
   asymptotic equivalences under general tail-gap and $M_0$-exponential-integrability hypotheses,
   plus `C^2` and compact-domain specializations
   (`Asymptotics.isEquivalent_mvLaplace_interior_min_of_isCompact`).
4. **Benchmark evaluation and sharpness counterexamples**: explicit $2$-dimensional Gaussian
   unit-ball asymptotics, unbounded non-integrability without tail gap, and amplitude
   discontinuity at the minimum.

## Main declarations

- `ContDiffAt.isLittleO_sub_hessianOperator`,
  `ContDiffAt.isLittleO_sub_hessianOperator_of_fderiv_eq_zero`: second-order Peano Taylor
  expansion for $C^2$ maps.
- `LinearMap.IsSymmetric.eigenvalues_pos_of_pos`, `LinearMap.IsSymmetric.det_pos_of_pos`,
  `LinearMap.IsSymmetric.inner_apply_eq_sum_eigenvalues`,
  `ContDiffAt.det_hessianOperator_pos_of_posDef`: spectral diagonalization and determinant
  positivity for positive-definite symmetric operators and Hessians.
- `Asymptotics.tendsto_mvLaplace_interior_min`, `Asymptotics.isEquivalent_mvLaplace_interior_min`,
  `Asymptotics.tendsto_mvLaplace_interior_min_of_contDiffAt`,
  `Asymptotics.isEquivalent_mvLaplace_interior_min_of_contDiffAt`,
  `Asymptotics.tendsto_mvLaplace_interior_min_of_isCompact`,
  `Asymptotics.isEquivalent_mvLaplace_interior_min_of_isCompact`: multivariate Laplace's method.
- `Asymptotics.isEquivalent_mvLaplace_closedBall_sq_two`,
  `Asymptotics.not_integrableOn_mvLaplace_without_tail_gap`,
  `Asymptotics.not_isEquivalent_mvLaplace_discontinuous`: benchmark and sharpness counterexamples.

## References

* Yihan Zhang, Shashank Vatedka, *Multiple Packing:Lower Bounds via Infinite Constellations*,
  arXiv:2211.04407 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Gradient Topology

/-! ### 1. Second-Order Peano Taylor Theorem for `C^2` Maps -/

namespace ContDiffAt

/-- **Second-order Peano Taylor theorem in Hilbert-space gradient / `hessianOperator` form.** -/
theorem isLittleO_sub_hessianOperator {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {t₀ : E} (hf : ContDiffAt ℝ 2 f t₀) :
    (fun t ↦ f t - f t₀ - inner ℝ (∇ f t₀) (t - t₀) -
        inner ℝ (TauCeti.hessianOperator f t₀ (t - t₀)) (t - t₀) / 2)
      =o[𝓝 t₀] fun t ↦ ‖t - t₀‖ ^ 2 := by
  refine hf.isLittleO_sub_taylor_two.congr_left fun t ↦ ?_
  rw [TauCeti.inner_hessianOperator_left, inner_gradient_left, smul_eq_mul, inv_mul_eq_div]

/-- **Second-order Peano Taylor theorem at a critical point in `hessianOperator` form.** -/
theorem isLittleO_sub_hessianOperator_of_fderiv_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {t₀ : E} (hf : ContDiffAt ℝ 2 f t₀) (hd : fderiv ℝ f t₀ = 0) :
    (fun t ↦ f t - f t₀ -
        inner ℝ (TauCeti.hessianOperator f t₀ (t - t₀)) (t - t₀) / 2)
      =o[𝓝 t₀] fun t ↦ ‖t - t₀‖ ^ 2 := by
  refine hf.isLittleO_sub_taylor_two.congr_left fun t ↦ ?_
  rw [hd, zero_apply, sub_zero, TauCeti.inner_hessianOperator_left,
    smul_eq_mul, inv_mul_eq_div]

end ContDiffAt

/-! ### 2. Positive-Definite Symmetric Operators and Determinant Positivity -/

namespace LinearMap.IsSymmetric

/-- Every spectral eigenvalue of a positive-definite symmetric linear operator on
`EuclideanSpace ℝ (Fin d)` is strictly positive. -/
theorem eigenvalues_pos_of_pos {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT : T.toLinearMap.IsSymmetric) (hpos : ∀ v ≠ 0, 0 < inner ℝ (T v) v) (i : Fin d) :
    0 < hT.eigenvalues finrank_euclideanSpace_fin i := by
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  have hne : b i ≠ 0 := b.orthonormal.ne_zero i
  have h1 := hpos (b i) hne
  have heig : T (b i) = hT.eigenvalues finrank_euclideanSpace_fin i • b i :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  rw [heig, real_inner_smul_left, b.inner_eq_one i, mul_one] at h1
  exact h1

/-- Orthogonal spectral diagonalization of the quadratic form `⟪T v, v⟫` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem inner_apply_eq_sum_eigenvalues {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT : T.toLinearMap.IsSymmetric) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (T v) v =
      ∑ i : Fin d, hT.eigenvalues finrank_euclideanSpace_fin i *
        ((hT.eigenvectorBasis finrank_euclideanSpace_fin).repr v i) ^ 2 := by
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  have hin : inner ℝ (T v) v = ∑ i : Fin d, b.repr (T v) i * b.repr v i := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  rw [hin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heig : b.repr (T v) i = hT.eigenvalues finrank_euclideanSpace_fin i * b.repr v i :=
    hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace_fin v i
  rw [heig]
  ring

/-- The determinant of a positive-definite symmetric operator on `EuclideanSpace ℝ (Fin d)` is
strictly positive. -/
theorem det_pos_of_pos {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT : T.toLinearMap.IsSymmetric) (hpos : ∀ v ≠ 0, 0 < inner ℝ (T v) v) :
    0 < T.det := by
  rw [ContinuousLinearMap.det, hT.det_eq_prod_eigenvalues finrank_euclideanSpace_fin]
  exact Finset.prod_pos fun i _ ↦ hT.eigenvalues_pos_of_pos hpos i

end LinearMap.IsSymmetric

namespace ContDiffAt

/-- For a `C^2` function on `EuclideanSpace ℝ (Fin d)` with positive-definite Hessian operator at
`t₀`, `(TauCeti.hessianOperator f t₀).det > 0`. -/
theorem det_hessianOperator_pos_of_posDef {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f t₀)
    (hpos : ∀ v ≠ 0, 0 < inner ℝ (TauCeti.hessianOperator f t₀ v) v) :
    0 < (TauCeti.hessianOperator f t₀).det :=
  (hf.isSelfAdjoint_hessianOperator).isSymmetric.det_pos_of_pos hpos

end ContDiffAt

/-! ### 3. Multivariate Laplace's Method at an Interior Minimum -/

namespace Asymptotics

section MultivarLaplace

private lemma integrableOn_exp_neg_mul_smul_euclid {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEMeasurable f (volume.restrict S)) {g : EuclideanSpace ℝ (Fin d) → E}
    {f₀ η M₀ M : ℝ} (hbound : ∀ t ∈ S, f₀ + η ≤ f t)
    (hint : IntegrableOn (fun t ↦ Real.exp (-M₀ * f t) • g t) S volume) (hM : M₀ ≤ M) :
    IntegrableOn (fun t ↦ Real.exp (-M * f t) • g t) S volume := by
  have hident : ∀ t, Real.exp (-M * f t) • g t =
      Real.exp (-(M - M₀) * f t) • (Real.exp (-M₀ * f t) • g t) := fun t ↦ by
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-M * f t) • g t) (volume.restrict S) := by
    simp_rw [hident]
    exact (Real.continuous_exp.measurable.comp_aemeasurable
      (hf.const_mul (-(M - M₀)))).aestronglyMeasurable.smul hint.aestronglyMeasurable
  refine Integrable.mono' (hint.norm.const_mul (Real.exp (-(M - M₀) * (f₀ + η)))) hmeas ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  rw [hident t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hbound t ht)
      (neg_nonpos.mpr (sub_nonneg.mpr hM)))) (norm_nonneg _)

private lemma norm_setIntegral_exp_neg_mul_smul_le_euclid {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEMeasurable f (volume.restrict S)) {g : EuclideanSpace ℝ (Fin d) → E}
    {f₀ η M₀ M : ℝ} (hbound : ∀ t ∈ S, f₀ + η ≤ f t)
    (hint : IntegrableOn (fun t ↦ Real.exp (-M₀ * f t) • g t) S volume) (hM : M₀ ≤ M) :
    ‖∫ t in S, Real.exp (-M * f t) • g t‖ ≤
      Real.exp (-(M - M₀) * (f₀ + η)) * ∫ t in S, ‖Real.exp (-M₀ * f t) • g t‖ := by
  have hint_M := integrableOn_exp_neg_mul_smul_euclid hS hf hbound hint hM
  calc ‖∫ t in S, Real.exp (-M * f t) • g t‖
      ≤ ∫ t in S, ‖Real.exp (-M * f t) • g t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in S, Real.exp (-(M - M₀) * (f₀ + η)) * ‖Real.exp (-M₀ * f t) • g t‖ := by
        refine integral_mono_ae hint_M.norm
          (hint.norm.const_mul (Real.exp (-(M - M₀) * (f₀ + η)))) ?_
        filter_upwards [ae_restrict_mem hS] with t ht
        have hident : Real.exp (-M * f t) • g t =
            Real.exp (-(M - M₀) * f t) • (Real.exp (-M₀ * f t) • g t) := by
          rw [smul_smul, ← Real.exp_add]; congr 2; ring
        rw [hident, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hbound t ht)
            (neg_nonpos.mpr (sub_nonneg.mpr hM)))) (norm_nonneg _)
    _ = Real.exp (-(M - M₀) * (f₀ + η)) * ∫ t in S, ‖Real.exp (-M₀ * f t) • g t‖ :=
        integral_const_mul _ _

private lemma tendsto_rpow_smul_exp_mul_setIntegral_zero_euclid {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEMeasurable f (volume.restrict S)) {g : EuclideanSpace ℝ (Fin d) → E}
    {f₀ η M₀ : ℝ} (hη : 0 < η) (hbound : ∀ t ∈ S, f₀ + η ≤ f t)
    (hint : IntegrableOn (fun t ↦ Real.exp (-M₀ * f t) • g t) S volume) (γ : ℝ) :
    Tendsto (fun M : ℝ ↦ (M ^ γ * Real.exp (M * f₀)) • ∫ t in S, Real.exp (-M * f t) • g t)
      atTop (𝓝 0) := by
  let I₀ : ℝ := ∫ t in S, ‖Real.exp (-M₀ * f t) • g t‖
  have hnorm_le : ∀ᶠ M : ℝ in atTop,
      ‖(M ^ γ * Real.exp (M * f₀)) • ∫ t in S, Real.exp (-M * f t) • g t‖ ≤
        Real.exp (M₀ * (f₀ + η)) * I₀ * (M ^ γ * Real.exp (-η * M)) := by
    filter_upwards [eventually_gt_atTop (max M₀ 0)] with M hM
    have hM0 : 0 < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hMM₀ : M₀ ≤ M := (le_max_left _ _).trans hM.le
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hM0.le _) (Real.exp_pos _).le)]
    calc M ^ γ * Real.exp (M * f₀) * ‖∫ t in S, Real.exp (-M * f t) • g t‖
        ≤ M ^ γ * Real.exp (M * f₀) *
            (Real.exp (-(M - M₀) * (f₀ + η)) * I₀) := by
          gcongr
          exact norm_setIntegral_exp_neg_mul_smul_le_euclid hS hf hbound hint hMM₀
      _ = Real.exp (M₀ * (f₀ + η)) * I₀ * (M ^ γ * Real.exp (-η * M)) := by
          have hexp : Real.exp (M * f₀) * Real.exp (-(M - M₀) * (f₀ + η)) =
              Real.exp (M₀ * (f₀ + η)) * Real.exp (-η * M) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc M ^ γ * Real.exp (M * f₀) * (Real.exp (-(M - M₀) * (f₀ + η)) * I₀)
              = M ^ γ * (Real.exp (M * f₀) * Real.exp (-(M - M₀) * (f₀ + η))) * I₀ := by ring
            _ = M ^ γ * (Real.exp (M₀ * (f₀ + η)) * Real.exp (-η * M)) * I₀ := by rw [hexp]
            _ = Real.exp (M₀ * (f₀ + η)) * I₀ * (M ^ γ * Real.exp (-η * M)) := by ring
  have hlim : Tendsto (fun M : ℝ ↦ Real.exp (M₀ * (f₀ + η)) * I₀ * (M ^ γ * Real.exp (-η * M)))
      atTop (𝓝 0) := by
    have ho : (fun M : ℝ ↦ (η * M) ^ γ) =o[atTop] fun M ↦ Real.exp (η * M) := by
      simpa [Function.comp_def] using
        (isLittleO_rpow_exp_atTop γ).comp_tendsto (tendsto_id.const_mul_atTop hη)
    have hq : Tendsto (fun M : ℝ ↦ M ^ γ * Real.exp (-η * M)) atTop (𝓝 0) := by
      have hscaled := ho.tendsto_div_nhds_zero.const_mul (η ^ (-γ))
      rw [mul_zero] at hscaled
      refine hscaled.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ ?_)
      dsimp only
      rw [Real.mul_rpow hη.le hM.le, Real.rpow_neg hη.le, neg_mul, Real.exp_neg]
      field_simp [(Real.rpow_pos_of_pos hη γ).ne']
    simpa [mul_zero] using hq.const_mul (Real.exp (M₀ * (f₀ + η)) * I₀)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le)

private lemma sqrt_mul_intervalIntegral_gaussian_zero {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    (∀ {M : ℝ}, 0 < M →
      Real.sqrt M * (∫ s in (-δ)..δ, Real.exp (-M * c * s ^ 2)) ≤ Real.sqrt (Real.pi / c)) ∧
      Tendsto (fun M : ℝ ↦ Real.sqrt M * ∫ s in (-δ)..δ, Real.exp (-M * c * s ^ 2))
        atTop (𝓝 (Real.sqrt (Real.pi / c))) := by
  have hident : ∀ {M : ℝ}, 0 < M →
      Real.sqrt M * (∫ s in (-δ)..δ, Real.exp (-M * c * s ^ 2)) =
        ∫ y in (-(Real.sqrt M * δ))..(Real.sqrt M * δ), Real.exp (-c * y ^ 2) := by
    intro M hM
    have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
    have hfun : ∀ s : ℝ, Real.exp (-M * c * s ^ 2) =
        Real.exp (-c * (Real.sqrt M * s) ^ 2) := fun s ↦ by
      congr 1; rw [mul_pow, Real.sq_sqrt hM.le]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_comp_mul_left (fun y ↦ Real.exp (-c * y ^ 2)) hs.ne',
      smul_eq_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  refine ⟨fun {M} hM ↦ ?_, ?_⟩
  · rw [hident hM]
    have hsδ : 0 < Real.sqrt M * δ := mul_pos (Real.sqrt_pos.mpr hM) hδ
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussian c]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hc)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  · have htop : Tendsto (fun M : ℝ ↦ Real.sqrt M * δ) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦
        (Real.sqrt_eq_rpow x).symm).atTop_mul_const hδ
    have hlim := intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hc)
      (tendsto_neg_atTop_atBot.comp htop) htop
    rw [integral_gaussian c] at hlim
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ (hident hM).symm)

private lemma diag_gaussian_cube_bounds {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) {δ : ℝ} (hδ : 0 < δ) :
    let Q := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) '' (Set.univ.pi fun _ ↦ Icc (-δ) δ)
    MeasurableSet Q ∧ IsCompact Q ∧
      (∀ {M : ℝ}, 0 < M →
        M ^ ((d : ℝ) / 2) * ∫ v in Q, Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2) ≤
          ∏ i : Fin d, Real.sqrt (Real.pi / lam i)) ∧
      Tendsto (fun M : ℝ ↦
        M ^ ((d : ℝ) / 2) * ∫ v in Q, Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2))
        atTop (𝓝 (∏ i : Fin d, Real.sqrt (Real.pi / lam i))) := by
  let Φ : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d))
  let C : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Icc (-δ) δ
  have hC_meas : MeasurableSet C := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hC_comp : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΦ_cont : Continuous (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) :=
    b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 _)
  have hQ_meas : MeasurableSet (Φ '' C) := Φ.measurableEmbedding.measurableSet_image.mpr hC_meas
  have hQ_comp : IsCompact (Φ '' C) := hC_comp.image hΦ_cont
  have hint_prod : ∀ M : ℝ,
      ∫ v in Φ '' C, Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2) =
        ∏ i : Fin d, ∫ s in (-δ)..δ, Real.exp (-M * lam i * s ^ 2) := fun M ↦ by
    rw [hΦ_mp.setIntegral_image_emb Φ.measurableEmbedding _ C]
    have hrepr : ∀ u : Fin d → ℝ, ∀ i : Fin d, b.repr (Φ u) i = u i := fun u i ↦ by
      simp [Φ]
    simp_rw [hrepr, ← integral_indicator hC_meas]
    have hind_prod : ∀ u : Fin d → ℝ,
        C.indicator (fun x ↦ Real.exp (-M * ∑ i : Fin d, lam i * (x i) ^ 2)) u =
          ∏ i : Fin d, (Icc (-δ) δ).indicator (fun s ↦ Real.exp (-M * lam i * s ^ 2)) (u i) := by
      intro u
      by_cases hu : u ∈ C
      · rw [Set.indicator_of_mem hu]
        have hu_i : ∀ i : Fin d, u i ∈ Icc (-δ) δ := fun i ↦ hu i trivial
        have hprod : (∏ i : Fin d, (Icc (-δ) δ).indicator
            (fun s ↦ Real.exp (-M * lam i * s ^ 2)) (u i)) =
            ∏ i : Fin d, Real.exp (-M * lam i * (u i) ^ 2) :=
          Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hu_i i) _
        rw [hprod, ← Real.exp_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Set.indicator_of_notMem hu]
        simp only [C, mem_univ_pi, not_forall] at hu
        obtain ⟨i₀, hi₀⟩ := hu
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
    simp_rw [hind_prod, integral_fintype_prod_volume_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  have hpow : ∀ {M : ℝ}, 0 < M → M ^ ((d : ℝ) / 2) = ∏ _ : Fin d, Real.sqrt M := fun {M} hM ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    congr 1; ring
  have hfactor : ∀ {M : ℝ}, 0 < M →
      M ^ ((d : ℝ) / 2) * ∫ v in Φ '' C, Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2) =
        ∏ i : Fin d, Real.sqrt M * ∫ s in (-δ)..δ, Real.exp (-M * lam i * s ^ 2) := fun hM ↦ by
    rw [hpow hM, hint_prod, Finset.prod_mul_distrib]
  refine ⟨hQ_meas, hQ_comp, fun {M} hM ↦ ?_, ?_⟩
  · change M ^ ((d : ℝ) / 2) * ∫ v in Φ '' C,
        Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2) ≤ _
    rw [hfactor hM]
    exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le))
      fun i _ ↦ (sqrt_mul_intervalIntegral_gaussian_zero hδ (hlam i)).1 hM
  · change Tendsto (fun M : ℝ ↦ M ^ ((d : ℝ) / 2) * ∫ v in Φ '' C,
        Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2)) atTop _
    have hlim : Tendsto (fun M : ℝ ↦
        ∏ i : Fin d, Real.sqrt M * ∫ s in (-δ)..δ, Real.exp (-M * lam i * s ^ 2))
        atTop (𝓝 (∏ i : Fin d, Real.sqrt (Real.pi / lam i))) :=
      tendsto_finsetProd Finset.univ fun i _ ↦
        (sqrt_mul_intervalIntegral_gaussian_zero hδ (hlam i)).2
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ (hfactor hM).symm)

private lemma rpow_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    have hfi : 0 ≤ f i := hf i (Finset.mem_cons.mpr (Or.inl rfl))
    have hfs : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_cons.mpr (Or.inr hj))
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow hfi hfs,
      ih fun j hj ↦ hf j (Finset.mem_cons.mpr (Or.inr hj))]

private lemma cube_diag_norm_bounds {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {δ : ℝ} :
    ∀ v ∈ (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) '' (Set.univ.pi fun _ ↦ Icc (-δ) δ),
      ‖v‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
  intro v hv
  rcases (Set.mem_image _ _ _).mp hv with ⟨u, hu, hu_eq⟩
  rw [← hu_eq, b.repr.symm.norm_map, PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin d, ‖(WithLp.toLp 2 u) i‖ ^ 2
      = ∑ i : Fin d, (u i) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _ : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hui := hu i trivial
        have habs : |u i| ≤ δ := abs_le.mpr hui
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (d : ℝ) * δ ^ 2 := by simp

private lemma diagCube_subset_ball {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hle : δ ≤ R / (2 * (Real.sqrt d + 1))) :
    (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) '' (Set.univ.pi fun _ ↦ Icc (-δ) δ) ⊆
      ball (0 : EuclideanSpace ℝ (Fin d)) R := by
  intro v hv
  rw [mem_ball, dist_zero_right]
  have hnsq : ‖v‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := cube_diag_norm_bounds b v hv
  have hnd : ‖v‖ ≤ Real.sqrt d * δ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hδ.le, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt hnsq
  have hδ_lt : (Real.sqrt d + 1) * δ < R := by
    calc (Real.sqrt d + 1) * δ
        ≤ (Real.sqrt d + 1) * (R / (2 * (Real.sqrt d + 1))) := by gcongr
      _ = R / 2 := by field_simp [(by positivity : Real.sqrt d + 1 ≠ 0)]
      _ < R := half_lt_self hR
  nlinarith [hδ.le, hnd]

private lemma ball_subset_diag_cube {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {δ : ℝ} :
    ball (0 : EuclideanSpace ℝ (Fin d)) δ ⊆
      (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) '' (Set.univ.pi fun _ ↦ Icc (-δ) δ) := by
  intro v hv
  refine ⟨fun i ↦ b.repr v i, fun i _ ↦ ?_, ?_⟩
  · rw [mem_Icc, ← abs_le]
    have hci : |b.repr v i| ≤ ‖b.repr v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr v) i
    rw [b.repr.norm_map] at hci
    rw [mem_ball, dist_zero_right] at hv
    exact hci.trans hv.le
  · apply b.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]

private lemma tendsto_mvLaplace_interior_min_scalar_one {d : ℕ}
    {b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hd : 0 < d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_tay : (fun v ↦ ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2)
      =o[𝓝 0] fun v ↦ ‖v‖ ^ 2) :
    ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      let Q := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) ''
        (Set.univ.pi fun _ ↦ Icc (-δ) δ)
      (∀ v ∈ Q, 0 ≤ ψ v) ∧
      (∀ v ∈ Q, v ≠ 0 → 0 < ψ v) ∧
      (AEMeasurable ψ (volume.restrict Q) →
        Tendsto (fun M : ℝ ↦ M ^ ((d : ℝ) / 2) * ∫ v in Q, Real.exp (-M * ψ v))
          atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (∏ i : Fin d, lam i)))) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  have hlamMin : 0 < lamMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  have hq_ge : ∀ v : EuclideanSpace ℝ (Fin d),
      lamMin * ‖v‖ ^ 2 ≤ ∑ i : Fin d, lam i * (b.repr v i) ^ 2 := by
    intro v
    have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, (b.repr v i) ^ 2 := by
      have hi : inner ℝ v v = ∑ i : Fin d, (b.repr v i) ^ 2 := by
        rw [← b.repr.inner_map_map, PiLp.inner_apply]
        simp [sq]
      rwa [real_inner_self_eq_norm_sq] at hi
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)
  obtain ⟨δ₁, hδ₁, hδ₁_bnd⟩ :=
    Metric.mem_nhds_iff.mp (hψ_tay.def (show (0 : ℝ) < lamMin / 4 by positivity))
  let δ₀ : ℝ := δ₁ / (2 * (Real.sqrt d + 1))
  have hδ₀ : 0 < δ₀ := div_pos hδ₁ (by positivity)
  refine ⟨δ₀, hδ₀, fun {δ} hδ hδ_le ↦ ?_⟩
  let Q := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) ''
    (Set.univ.pi fun _ ↦ Icc (-δ) δ)
  have hQ_sub : Q ⊆ ball 0 δ₁ := diagCube_subset_ball b hδ hδ₁ hδ_le
  have hQ_pos : ∀ v ∈ Q, 0 ≤ ψ v := fun v hv ↦ by
    have hb : ‖ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2‖ ≤ (lamMin / 4) * ‖v‖ ^ 2 := by
      simpa using hδ₁_bnd (hQ_sub hv)
    rw [Real.norm_eq_abs, abs_le] at hb
    linarith [hb.1, hq_ge v]
  have hQ_spos : ∀ v ∈ Q, v ≠ 0 → 0 < ψ v := fun v hv hne ↦ by
    have hb : ‖ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2‖ ≤ (lamMin / 4) * ‖v‖ ^ 2 := by
      simpa using hδ₁_bnd (hQ_sub hv)
    rw [Real.norm_eq_abs, abs_le] at hb
    have hnv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    nlinarith [hb.1, hq_ge v]
  refine ⟨hQ_pos, hQ_spos, fun hψ_meas ↦ ?_⟩
  let L₀ : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (∏ i : Fin d, lam i)
  have hL₀_eq : L₀ = ∏ i : Fin d, Real.sqrt (Real.pi / (lam i / 2)) := by
    have h2pi_pow : (2 * Real.pi) ^ ((d : ℝ) / 2) = ∏ _ : Fin d, Real.sqrt (2 * Real.pi) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hsqrt_prod : Real.sqrt (∏ i : Fin d, lam i) = ∏ i : Fin d, Real.sqrt (lam i) := by
      have heq := Real.sqrt_eq_rpow (∏ i : Fin d, lam i)
      rw [rpow_finset_prod _ (fun i _ ↦ (hlam i).le)] at heq
      simpa only [← Real.sqrt_eq_rpow] using heq
    rw [show L₀ = (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (∏ i : Fin d, lam i) from rfl,
      h2pi_pow, hsqrt_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.sqrt_div (by positivity), show (2 * Real.pi) / lam i = Real.pi / (lam i / 2) by
      field_simp [(hlam i).ne']]
  have hcont : ContinuousAt
      (fun r : ℝ ↦ ∏ i : Fin d, Real.sqrt (Real.pi / ((1 + r) / 2 * lam i))) 0 :=
    tendsto_finsetProd Finset.univ fun i _ ↦
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.div
          (((continuousAt_const.add continuousAt_id).div_const 2).mul_const (lam i))
          (by simp [(hlam i).ne']))).tendsto
  have hQ_meas := (diag_gaussian_cube_bounds b hlam hδ).1
  have hQ_comp := (diag_gaussian_cube_bounds b hlam hδ).2.1
  have hint_Q : ∀ {M : ℝ}, 0 ≤ M →
      IntegrableOn (fun v ↦ Real.exp (-M * ψ v)) Q volume := fun {M} hM ↦ by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hQ_comp.measure_lt_top.ne))
      (Real.continuous_exp.measurable.comp_aemeasurable
        (hψ_meas.const_mul _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ_meas] with v hv
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) (hQ_pos v hv)
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases le_or_gt u 0 with hu0 | hu0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have hint_low : IntegrableOn
          (fun v ↦ Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2)) Q volume :=
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2)).continuousOn.integrableOn_compact
          hQ_comp
      have hpos_low : 0 < ∫ v in Q, Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2) := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_low).mpr ?_
        have hsupp : Function.support
            (fun v ↦ Real.exp (-M * ∑ i : Fin d, lam i * (b.repr v i) ^ 2)) = univ := by
          ext v; simp
        rw [hsupp, univ_inter]
        exact lt_of_lt_of_le (measure_ball_pos volume 0 hδ) (measure_mono (ball_subset_diag_cube b))
      have hψ_le_full : ∀ v ∈ Q, ψ v ≤ ∑ i : Fin d, lam i * (b.repr v i) ^ 2 := fun v hv ↦ by
        have hb : ‖ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2‖ ≤ (lamMin / 4) * ‖v‖ ^ 2 := by
          simpa using hδ₁_bnd (hQ_sub hv)
        rw [Real.norm_eq_abs, abs_le] at hb
        linarith [hb.2, hq_ge v]
      have hpos : 0 < ∫ v in Q, Real.exp (-M * ψ v) :=
        lt_of_lt_of_le hpos_low (setIntegral_mono_on hint_low (hint_Q hM.le) hQ_meas fun v hv ↦
          Real.exp_le_exp.mpr (by nlinarith [hψ_le_full v hv]))
      exact hu0.trans_lt (mul_pos (Real.rpow_pos_of_pos hM _) hpos)
    · obtain ⟨r₀, hr₀, hr₀_bnd⟩ := Metric.continuousAt_iff.mp hcont ((L₀ - u) / 2)
        (half_pos (sub_pos.mpr hu))
      let r : ℝ := min (1 / 4) (r₀ / 2)
      have hr : 0 < r := lt_min (by norm_num) (half_pos hr₀)
      have hlt_plus : u < ∏ i : Fin d, Real.sqrt (Real.pi / ((1 + r) / 2 * lam i)) := by
        have hd0 := hr₀_bnd (x := r) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr]
          exact (min_le_right _ _).trans_lt (half_lt_self hr₀))
        have hzero : (∏ i : Fin d, Real.sqrt (Real.pi / ((1 + (0 : ℝ)) / 2 * lam i))) = L₀ := by
          rw [add_zero, hL₀_eq]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          congr 2; ring
        rw [Real.dist_eq, hzero] at hd0
        linarith [(abs_lt.mp hd0).1]
      have hr' : 0 < r * lamMin / 2 := by positivity
      obtain ⟨δ₂, hδ₂, hδ₂_bnd⟩ := Metric.mem_nhds_iff.mp (hψ_tay.def hr')
      let δ' : ℝ := min δ (δ₂ / (2 * (Real.sqrt d + 1)))
      have hδ' : 0 < δ' := lt_min hδ (div_pos hδ₂ (by positivity))
      let Q' := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) ''
        (Set.univ.pi fun _ ↦ Icc (-δ') δ')
      have hQ'_sub_Q : Q' ⊆ Q := by
        rintro v ⟨w, hw, rfl⟩
        refine ⟨w, fun i _ ↦ ?_, rfl⟩
        exact ⟨by linarith [min_le_left δ (δ₂ / (2 * (Real.sqrt d + 1))), (hw i trivial).1],
          (hw i trivial).2.trans (min_le_left _ _)⟩
      have hQ'_sub_ball : Q' ⊆ ball 0 δ₂ :=
        diagCube_subset_ball b hδ' hδ₂ (min_le_right _ _)
      have hψ_upper : ∀ v ∈ Q', ψ v ≤ ∑ i : Fin d, ((1 + r) / 2 * lam i) * (b.repr v i) ^ 2 := by
        intro v hv
        have hb : ‖ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2‖ ≤
            (r * lamMin / 2) * ‖v‖ ^ 2 := by
          simpa using hδ₂_bnd (hQ'_sub_ball hv)
        rw [Real.norm_eq_abs, abs_le] at hb
        have hsum_eq : ∑ i : Fin d, ((1 + r) / 2 * lam i) * (b.repr v i) ^ 2 =
            (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2 +
              r * ((∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2) := by
          rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        nlinarith [hb.2, hq_ge v, hsum_eq]
      let lamU : Fin d → ℝ := fun i ↦ (1 + r) / 2 * lam i
      have hlamU : ∀ i, 0 < lamU i := fun i ↦ mul_pos (by positivity) (hlam i)
      have hQ'g := diag_gaussian_cube_bounds b hlamU hδ'
      filter_upwards [eventually_gt_atTop (0 : ℝ), hQ'g.2.2.2.eventually (lt_mem_nhds hlt_plus)]
        with M hM hlow
      refine hlow.trans_le ?_
      have hU_cont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-M * ∑ i : Fin d, lamU i * (b.repr v i) ^ 2) := by fun_prop
      have hmono : ∫ v in Q', Real.exp (-M * ∑ i : Fin d, lamU i * (b.repr v i) ^ 2) ≤
          ∫ v in Q', Real.exp (-M * ψ v) :=
        setIntegral_mono_on (hU_cont.continuousOn.integrableOn_compact hQ'g.2.1)
          ((hint_Q hM.le).mono_set hQ'_sub_Q) hQ'g.1 fun v hv ↦
            Real.exp_le_exp.mpr (by nlinarith [hψ_upper v hv])
      have hsub_int : ∫ v in Q', Real.exp (-M * ψ v) ≤ ∫ v in Q, Real.exp (-M * ψ v) :=
        setIntegral_mono_set (hint_Q hM.le) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          hQ'_sub_Q.eventuallySubset
      exact mul_le_mul_of_nonneg_left (hmono.trans hsub_int) (Real.rpow_nonneg hM.le _)
  · obtain ⟨r₀, hr₀, hr₀_bnd⟩ := Metric.continuousAt_iff.mp hcont ((u - L₀) / 2)
      (half_pos (sub_pos.mpr hu))
    let r : ℝ := min (1 / 4) (r₀ / 2)
    have hr : 0 < r := lt_min (by norm_num) (half_pos hr₀)
    have h1r_pos : 0 < 1 - r := by have : r ≤ 1 / 4 := min_le_left _ _; linarith
    have hminus_lt : (∏ i : Fin d, Real.sqrt (Real.pi / ((1 - r) / 2 * lam i))) < u := by
      have hd0 := hr₀_bnd (x := -r) (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr]
        exact (min_le_right _ _).trans_lt (half_lt_self hr₀))
      have hzero : (∏ i : Fin d, Real.sqrt (Real.pi / ((1 + (0 : ℝ)) / 2 * lam i))) = L₀ := by
        rw [add_zero, hL₀_eq]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 2; ring
      rw [Real.dist_eq, hzero] at hd0
      have hneg := (abs_lt.mp hd0).2
      rw [← sub_eq_add_neg] at hneg
      linarith
    have hr' : 0 < r * lamMin / 2 := by positivity
    obtain ⟨δ₂, hδ₂, hδ₂_bnd⟩ := Metric.mem_nhds_iff.mp (hψ_tay.def hr')
    let δ' : ℝ := min (δ / 2) (δ₂ / (2 * (Real.sqrt d + 1)))
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (div_pos hδ₂ (by positivity))
    let Q' := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) ''
      (Set.univ.pi fun _ ↦ Icc (-δ') δ')
    have hQ'_sub_Q : Q' ⊆ Q := by
      rintro v ⟨w, hw, rfl⟩
      refine ⟨w, fun i _ ↦ ?_, rfl⟩
      exact ⟨by linarith [min_le_left (δ / 2) (δ₂ / (2 * (Real.sqrt d + 1))), (hw i trivial).1],
        (hw i trivial).2.trans ((min_le_left _ _).trans (half_lt_self hδ).le)⟩
    have hQ'_sub_ball : Q' ⊆ ball 0 δ₂ :=
      diagCube_subset_ball b hδ' hδ₂ (min_le_right _ _)
    have hψ_lower : ∀ v ∈ Q', ∑ i : Fin d, ((1 - r) / 2 * lam i) * (b.repr v i) ^ 2 ≤ ψ v := by
      intro v hv
      have hb : ‖ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2‖ ≤
          (r * lamMin / 2) * ‖v‖ ^ 2 := by
        simpa using hδ₂_bnd (hQ'_sub_ball hv)
      rw [Real.norm_eq_abs, abs_le] at hb
      have hsum_eq : ∑ i : Fin d, ((1 - r) / 2 * lam i) * (b.repr v i) ^ 2 =
          (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2 -
            r * ((∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2) := by
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      nlinarith [hb.1, hq_ge v, hsum_eq]
    let lamL : Fin d → ℝ := fun i ↦ (1 - r) / 2 * lam i
    have hlamL : ∀ i, 0 < lamL i := fun i ↦ mul_pos (half_pos h1r_pos) (hlam i)
    have hQ'g := diag_gaussian_cube_bounds b hlamL hδ'
    have hdiff_meas : MeasurableSet (Q \ Q') := hQ_meas.diff hQ'g.1
    have hball_Q' : ball (0 : EuclideanSpace ℝ (Fin d)) δ' ⊆ Q' := ball_subset_diag_cube b
    have htail_gap : ∀ v ∈ Q \ Q', 0 + (lamMin / 4) * δ' ^ 2 ≤ ψ v := fun v ⟨hvQ, hvQ'⟩ ↦ by
      have hv_ge : δ' ≤ ‖v‖ := by
        by_contra hlt
        exact hvQ' (hball_Q' (by simpa [mem_ball, dist_zero_right] using not_le.mp hlt))
      have hb : ‖ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2‖ ≤ (lamMin / 4) * ‖v‖ ^ 2 := by
        simpa using hδ₁_bnd (hQ_sub hvQ)
      rw [Real.norm_eq_abs, abs_le] at hb
      have hψ_ge : (lamMin / 4) * ‖v‖ ^ 2 ≤ ψ v := by linarith [hb.1, hq_ge v]
      have hsq : δ' ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [hδ'.le, hv_ge]
      linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ lamMin / 4)]
    have htail_int : IntegrableOn (fun v ↦ Real.exp (-0 * ψ v) • (1 : ℝ)) (Q \ Q') volume := by
      have h0 : IntegrableOn (fun v ↦ Real.exp (-0 * ψ v)) (Q \ Q') volume :=
        (hint_Q le_rfl).mono_set sdiff_subset
      exact h0.congr_fun (fun v _ ↦ by simp) hdiff_meas
    have htail_lim := tendsto_rpow_smul_exp_mul_setIntegral_zero_euclid hdiff_meas
      (hψ_meas.mono_set sdiff_subset) (by positivity : 0 < (lamMin / 4) * δ' ^ 2) htail_gap
      htail_int ((d : ℝ) / 2)
    have htail_lim' : Tendsto (fun M : ℝ ↦ M ^ ((d : ℝ) / 2) * ∫ v in Q \ Q', Real.exp (-M * ψ v))
        atTop (𝓝 0) := by
      refine htail_lim.congr fun M ↦ ?_
      simp [mul_zero]
    let gap : ℝ := u - ∏ i : Fin d, Real.sqrt (Real.pi / lamL i)
    have hgap : 0 < gap := sub_pos.mpr hminus_lt
    filter_upwards [eventually_gt_atTop (0 : ℝ), htail_lim'.eventually (gt_mem_nhds hgap)]
      with M hM htail_lt
    have hsplit : ∫ v in Q, Real.exp (-M * ψ v) =
        (∫ v in Q', Real.exp (-M * ψ v)) + ∫ v in Q \ Q', Real.exp (-M * ψ v) := by
      have hu_eq : Q' ∪ (Q \ Q') = Q := union_sdiff_cancel hQ'_sub_Q
      rw [← setIntegral_union disjoint_sdiff_self_right hdiff_meas
        ((hint_Q hM.le).mono_set hQ'_sub_Q) ((hint_Q hM.le).mono_set sdiff_subset), hu_eq]
    rw [hsplit, mul_add]
    have hL_cont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-M * ∑ i : Fin d, lamL i * (b.repr v i) ^ 2) := by fun_prop
    have hmain_le : M ^ ((d : ℝ) / 2) * ∫ v in Q', Real.exp (-M * ψ v) ≤
        ∏ i : Fin d, Real.sqrt (Real.pi / lamL i) := by
      have hmono : ∫ v in Q', Real.exp (-M * ψ v) ≤
          ∫ v in Q', Real.exp (-M * ∑ i : Fin d, lamL i * (b.repr v i) ^ 2) :=
        setIntegral_mono_on ((hint_Q hM.le).mono_set hQ'_sub_Q)
          (hL_cont.continuousOn.integrableOn_compact hQ'g.2.1) hQ'g.1 fun v hv ↦
            Real.exp_le_exp.mpr (by nlinarith [hψ_lower v hv])
      exact (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hM.le _)).trans (hQ'g.2.2.1 hM)
    dsimp [gap] at htail_lt
    linarith

/-- **Multivariate Laplace's Method at a Nondegenerate Interior Minimum (Banach-space-valued
Peano–Taylor form).** Let $A \subseteq \mathbb{R}^d$ (`d > 0`) be measurable with
$t_0 \in \mathrm{int}(A)$, let $f \colon \mathbb{R}^d \to \mathbb{R}$ admit a second-order Peano
expansion around $t_0$ with positive-definite symmetric Hessian operator $H$
(`∀ v ≠ 0, 0 < ⟪H v, v⟫`) and global uniform tail gap off every open neighborhood of $t_0$, and let
$g \colon \mathbb{R}^d \to E$ be continuous at $t_0$ with $\mathrm{e}^{-M_0 f} \cdot g$ Bochner
integrable on $A$ for some $M_0 \in \mathbb{R}$. Then
$$M^{d/2}\,\mathrm{e}^{M f(t_0)} \int_A \mathrm{e}^{-M f(t)} g(t)\,\mathrm{d}t
  \xrightarrow{M \to \infty} \frac{(2\pi)^{d/2}}{\sqrt{\det H}}\,g(t_0).$$ -/
theorem tendsto_mvLaplace_interior_min {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hd : 0 < d) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {t₀ : EuclideanSpace ℝ (Fin d)} (ht₀ : t₀ ∈ interior A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEMeasurable f (volume.restrict A))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH_symm : H.toLinearMap.IsSymmetric) (hH_pos : ∀ v ≠ 0, 0 < inner ℝ (H v) v)
    (hf_tay : (fun t ↦ f t - f t₀ - inner ℝ (H (t - t₀)) (t - t₀) / 2) =o[𝓝 t₀]
      fun t ↦ ‖t - t₀‖ ^ 2)
    (hf_gap : ∀ δ > 0, ∃ η > 0, ∀ t ∈ A, δ ≤ ‖t - t₀‖ → f t₀ + η ≤ f t)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_cont : ContinuousAt g t₀) {M₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-M₀ * f t) • g t) A volume) :
    Tendsto (fun M : ℝ ↦
        (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) • ∫ t in A, Real.exp (-M * f t) • g t)
      atTop (𝓝 (((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det) • g t₀)) := by
  let b := hH_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hH_symm.eigenvalues finrank_euclideanSpace_fin
  have hlam : ∀ i, 0 < lam i := fun i ↦ hH_symm.eigenvalues_pos_of_pos hH_pos i
  have hdet_eq : H.det = ∏ i : Fin d, lam i := by
    rw [ContinuousLinearMap.det, hH_symm.det_eq_prod_eigenvalues finrank_euclideanSpace_fin]
    rfl
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ f (t₀ + v) - f t₀
  have hψ_tay : (fun v ↦ ψ v - (∑ i : Fin d, lam i * (b.repr v i) ^ 2) / 2)
      =o[𝓝 0] fun v ↦ ‖v‖ ^ 2 := by
    have hcomp : Tendsto (fun v : EuclideanSpace ℝ (Fin d) ↦ t₀ + v) (𝓝 0) (𝓝 t₀) :=
      ((continuous_const_add t₀).continuousAt (x := 0)).tendsto.mono_right (by rw [add_zero])
    refine (hf_tay.comp_tendsto hcomp).congr' (Eventually.of_forall fun v ↦ ?_)
      (Eventually.of_forall fun v ↦ ?_)
    · dsimp only [Function.comp_apply, ψ]
      rw [add_sub_cancel_left, hH_symm.inner_apply_eq_sum_eigenvalues v]
    · simp
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := tendsto_mvLaplace_interior_min_scalar_one hlam hd hψ_tay
  obtain ⟨rA, hrA, hrA_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₀)
  let δ : ℝ := min δ₀ (rA / (2 * (Real.sqrt d + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hrA (by positivity))
  let Q₀ := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) '' (Set.univ.pi fun _ ↦ Icc (-δ) δ)
  let Q := (t₀ + ·) '' Q₀
  have hQ₀_sub_rA : Q₀ ⊆ ball 0 rA :=
    diagCube_subset_ball b hδ hrA (min_le_right _ _)
  have hQ_sub_A : Q ⊆ A := by
    rintro t ⟨v, hv, rfl⟩
    exact hrA_sub (by simpa [mem_ball, dist_eq_norm] using hQ₀_sub_rA hv)
  have hshift_mp : MeasurePreserving (t₀ + ·) volume volume :=
    measurePreserving_add_left volume t₀
  have hshift_emb : MeasurableEmbedding (t₀ + ·) :=
    (Homeomorph.addLeft t₀).toMeasurableEquiv.measurableEmbedding
  have hQ₀_meas : MeasurableSet Q₀ := (diag_gaussian_cube_bounds b hlam hδ).1
  have hQ₀_comp : IsCompact Q₀ := (diag_gaussian_cube_bounds b hlam hδ).2.1
  have hQ_meas : MeasurableSet Q := hshift_emb.measurableSet_image.mpr hQ₀_meas
  have hQ_comp : IsCompact Q := hQ₀_comp.image (continuous_const.add continuous_id)
  have hψ_meas : AEMeasurable ψ (volume.restrict Q₀) := by
    have hfQ : AEMeasurable f (volume.restrict Q) := hf_meas.mono_set hQ_sub_A
    have hf_sub : AEMeasurable (fun v ↦ f (t₀ + v)) (volume.restrict Q₀) := by
      rw [← (hshift_mp.restrict_image_emb hshift_emb Q₀).map_eq] at hfQ
      exact hfQ.comp_measurable (measurable_const_add t₀)
    exact hf_sub.sub_const _
  obtain ⟨hψ_nn, _, hψ_lim⟩ := hδ₀_spec hδ (min_le_left _ _)
  let C₀ : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det
  have hf_ge_Q : ∀ t ∈ Q, f t₀ ≤ f t := by
    rintro t ⟨v, hv, rfl⟩
    have := hψ_nn v hv
    dsimp [ψ] at this; linarith
  have hscalar_int_Q : ∀ {M : ℝ}, 0 ≤ M →
      IntegrableOn (fun t ↦ Real.exp (-M * (f t - f t₀))) Q volume := fun {M} hM ↦ by
    have hfQ : AEMeasurable f (volume.restrict Q) := hf_meas.mono_set hQ_sub_A
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hQ_comp.measure_lt_top.ne))
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((hfQ.sub_const _).const_mul _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ_meas] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) (sub_nonneg.mpr (hf_ge_Q t ht))
  have hscalar_int_Q' : ∀ {M : ℝ}, 0 ≤ M →
      IntegrableOn (fun t ↦ Real.exp (-M * f t)) Q volume := fun {M} hM ↦ by
    have heq : (fun t ↦ Real.exp (-M * f t)) =
        fun t ↦ Real.exp (-M * f t₀) * Real.exp (-M * (f t - f t₀)) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact (hscalar_int_Q hM).const_mul _
  have hg_meas : AEStronglyMeasurable g (volume.restrict A) := by
    have heq : g = fun t ↦ Real.exp (M₀ * f t) • (Real.exp (-M₀ * f t) • g t) := by
      ext t; rw [smul_smul, ← Real.exp_add, show M₀ * f t + -M₀ * f t = 0 by ring,
        Real.exp_zero, one_smul]
    rw [heq]
    exact (Real.continuous_exp.measurable.comp_aemeasurable
      (hf_meas.const_mul M₀)).aestronglyMeasurable.smul hint.aestronglyMeasurable
  obtain ⟨r₁, hr₁, hr₁_bnd⟩ :=
    Metric.mem_nhds_iff.mp (hf_tay.def (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨r₂, hr₂, hr₂_bnd⟩ := Metric.continuousAt_iff.mp hg_cont 1 zero_lt_one
  let δloc : ℝ := min δ (min r₁ r₂ / (2 * (Real.sqrt d + 1)))
  have hδloc : 0 < δloc := lt_min hδ (div_pos (lt_min hr₁ hr₂) (by positivity))
  let Qloc₀ := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) ''
    (Set.univ.pi fun _ ↦ Icc (-δloc) δloc)
  let Qloc := (t₀ + ·) '' Qloc₀
  have hQloc_sub_Q : Qloc ⊆ Q := by
    rintro t ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨b.repr.symm (WithLp.toLp 2 u), ⟨u, fun i _ ↦ ?_, rfl⟩, rfl⟩
    exact ⟨by linarith [min_le_left δ (min r₁ r₂ / (2 * (Real.sqrt d + 1))), (hu i trivial).1],
      (hu i trivial).2.trans (min_le_left _ _)⟩
  have hQloc_sub_r12 : Qloc ⊆ ball t₀ (min r₁ r₂) := by
    rintro t ⟨v, hv, rfl⟩
    simpa [mem_ball, dist_eq_norm] using
      diagCube_subset_ball b hδloc (lt_min hr₁ hr₂) (min_le_right _ _) hv
  have hQloc_meas : MeasurableSet Qloc :=
    hshift_emb.measurableSet_image.mpr (diag_gaussian_cube_bounds b hlam hδloc).1
  have hQloc_comp : IsCompact Qloc :=
    (diag_gaussian_cube_bounds b hlam hδloc).2.1.image (continuous_const.add continuous_id)
  have hg_bound_Qloc : ∀ t ∈ Qloc, ‖g t‖ ≤ ‖g t₀‖ + 1 := fun t ht ↦ by
    have hbt2 : t ∈ ball t₀ r₂ := (ball_subset_ball (min_le_right _ _)) (hQloc_sub_r12 ht)
    have hdg : dist (g t) (g t₀) < 1 := hr₂_bnd hbt2
    rw [dist_eq_norm] at hdg
    linarith [norm_sub_norm_le (g t) (g t₀)]
  have hg_int_Qloc : IntegrableOn g Qloc volume := by
    refine Integrable.mono'
      (integrableOn_const (C := ‖g t₀‖ + 1) (hs := hQloc_comp.measure_lt_top.ne))
      (hg_meas.mono_set (hQloc_sub_Q.trans hQ_sub_A)) ?_
    filter_upwards [ae_restrict_mem hQloc_meas] with t ht
    exact hg_bound_Qloc t ht
  have hexp_g_int_Qloc : ∀ {M : ℝ}, 0 ≤ M →
      IntegrableOn (fun t ↦ Real.exp (-M * f t) • g t) Qloc volume := fun {M} hM ↦ by
    have heq : (fun t ↦ Real.exp (-M * f t) • g t) =
        fun t ↦ Real.exp (-M * f t₀) • (Real.exp (-M * (f t - f t₀)) • g t) := by
      ext t; rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [heq]
    have hint_core : IntegrableOn (fun t ↦ Real.exp (-M * (f t - f t₀)) • g t) Qloc volume := by
      have hmeas_M : AEStronglyMeasurable (fun t ↦ Real.exp (-M * (f t - f t₀)) • g t)
          (volume.restrict Qloc) :=
        (Real.continuous_exp.measurable.comp_aemeasurable
          (((hf_meas.mono_set (hQloc_sub_Q.trans hQ_sub_A)).sub_const _).const_mul
            _)).aestronglyMeasurable.smul (hg_meas.mono_set (hQloc_sub_Q.trans hQ_sub_A))
      refine Integrable.mono' hg_int_Qloc.norm hmeas_M ?_
      filter_upwards [ae_restrict_mem hQloc_meas] with t ht
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle1 : Real.exp (-M * (f t - f t₀)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM)
          (sub_nonneg.mpr (hf_ge_Q t (hQloc_sub_Q ht))))
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    exact hint_core.smul (Real.exp (-M * f t₀))
  have hQloc_scalar : Tendsto (fun M : ℝ ↦
      M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀) * ∫ t in Qloc, Real.exp (-M * f t))
      atTop (𝓝 C₀) := by
    obtain ⟨_, _, hψloc_lim⟩ := hδ₀_spec hδloc ((min_le_left _ _).trans (min_le_left _ _))
    have hψloc_meas : AEMeasurable ψ (volume.restrict Qloc₀) := by
      have hfQ : AEMeasurable f (volume.restrict Qloc) :=
        hf_meas.mono_set (hQloc_sub_Q.trans hQ_sub_A)
      have hf_sub : AEMeasurable (fun v ↦ f (t₀ + v)) (volume.restrict Qloc₀) := by
        rw [← (hshift_mp.restrict_image_emb hshift_emb Qloc₀).map_eq] at hfQ
        exact hfQ.comp_measurable (measurable_const_add t₀)
      exact hf_sub.sub_const _
    change Tendsto _ atTop (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det))
    rw [hdet_eq]
    refine (hψloc_lim hψloc_meas).congr fun M ↦ ?_
    rw [hshift_mp.setIntegral_image_emb hshift_emb _ Qloc₀]
    dsimp only [ψ]
    have hconst : ∀ v : EuclideanSpace ℝ (Fin d),
        Real.exp (-M * (f (t₀ + v) - f t₀)) = Real.exp (M * f t₀) * Real.exp (-M * f (t₀ + v)) := by
      intro v; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hconst, integral_const_mul]
    ring
  have hscalar_int_Qloc : ∀ {M : ℝ}, 0 ≤ M →
      IntegrableOn (fun t ↦ Real.exp (-M * f t)) Qloc volume := fun hM ↦
    (hscalar_int_Q' hM).mono_set hQloc_sub_Q
  have hdiff_loc_meas : MeasurableSet (A \ Qloc) := hA.diff hQloc_meas
  obtain ⟨ηloc, hηloc, hηloc_gap⟩ := hf_gap δloc hδloc
  have hball_Qloc : ball t₀ δloc ⊆ Qloc := by
    intro t ht
    refine ⟨t - t₀, ball_subset_diag_cube b ?_, add_sub_cancel t₀ t⟩
    simpa [mem_ball, dist_eq_norm] using ht
  have hdiff_loc_gap : ∀ t ∈ A \ Qloc, f t₀ + ηloc ≤ f t := fun t ⟨htA, htQ⟩ ↦ by
    refine hηloc_gap t htA ?_
    by_contra hlt
    exact htQ (hball_Qloc (by simpa [mem_ball, dist_eq_norm] using not_le.mp hlt))
  have htail_full := tendsto_rpow_smul_exp_mul_setIntegral_zero_euclid hdiff_loc_meas
    (hf_meas.mono_set sdiff_subset) hηloc hdiff_loc_gap (hint.mono_set sdiff_subset) ((d : ℝ) / 2)
  have hrem_Qloc : Tendsto (fun M : ℝ ↦
      (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) •
        ∫ t in Qloc, Real.exp (-M * f t) • (g t - g t₀)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let θ : ℝ := (ε / 3) / (C₀ + 1)
    have hC₀_pos : 0 < C₀ + 1 := by
      have : 0 ≤ C₀ := by
        dsimp [C₀]
        exact div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
      linarith
    have hθ : 0 < θ := div_pos (by positivity) hC₀_pos
    obtain ⟨r₃, hr₃, hr₃_bnd⟩ := Metric.continuousAt_iff.mp hg_cont θ hθ
    let δ' : ℝ := min δloc (r₃ / (2 * (Real.sqrt d + 1)))
    have hδ' : 0 < δ' := lt_min hδloc (div_pos hr₃ (by positivity))
    let Q'₀ := (fun u : Fin d → ℝ ↦ b.repr.symm (WithLp.toLp 2 u)) ''
      (Set.univ.pi fun _ ↦ Icc (-δ') δ')
    let Q' := (t₀ + ·) '' Q'₀
    have hQ'_sub_Qloc : Q' ⊆ Qloc := by
      rintro t ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨b.repr.symm (WithLp.toLp 2 u), ⟨u, fun i _ ↦ ?_, rfl⟩, rfl⟩
      exact ⟨by linarith [min_le_left δloc (r₃ / (2 * (Real.sqrt d + 1))), (hu i trivial).1],
        (hu i trivial).2.trans (min_le_left _ _)⟩
    have hQ'_sub_r3 : Q' ⊆ ball t₀ r₃ := by
      rintro t ⟨v, hv, rfl⟩
      simpa [mem_ball, dist_eq_norm] using
        diagCube_subset_ball b hδ' hr₃ (min_le_right _ _) hv
    have hQ'_meas : MeasurableSet Q' :=
      hshift_emb.measurableSet_image.mpr (diag_gaussian_cube_bounds b hlam hδ').1
    have hQloc_diff_meas : MeasurableSet (Qloc \ Q') := hQloc_meas.diff hQ'_meas
    have hball_Q' : ball t₀ δ' ⊆ Q' := by
      intro t ht
      refine ⟨t - t₀, ball_subset_diag_cube b ?_, add_sub_cancel t₀ t⟩
      simpa [mem_ball, dist_eq_norm] using ht
    obtain ⟨η', hη', hη'_gap⟩ := hf_gap δ' hδ'
    have htail_Q'_gap : ∀ t ∈ Qloc \ Q', f t₀ + η' ≤ f t := fun t ⟨htQ, htQ'⟩ ↦ by
      refine hη'_gap t (hQ_sub_A (hQloc_sub_Q htQ)) ?_
      by_contra hlt
      exact htQ' (hball_Q' (by simpa [mem_ball, dist_eq_norm] using not_le.mp hlt))
    have hrem_int_Qloc : ∀ {M : ℝ}, 0 ≤ M →
        IntegrableOn (fun t ↦ Real.exp (-M * f t) • (g t - g t₀)) Qloc volume := fun {M} hM ↦ by
      have hsub : (fun t ↦ Real.exp (-M * f t) • (g t - g t₀)) =
          fun t ↦ Real.exp (-M * f t) • g t - Real.exp (-M * f t) • g t₀ := by
        ext t; exact smul_sub _ _ _
      rw [hsub]
      exact (hexp_g_int_Qloc hM).sub ((hscalar_int_Qloc hM).smul_const (g t₀))
    have hQloc_tail := tendsto_rpow_smul_exp_mul_setIntegral_zero_euclid hQloc_diff_meas
      (hf_meas.mono_set ((sdiff_subset.trans hQloc_sub_Q).trans hQ_sub_A)) hη' htail_Q'_gap
      (g := fun t ↦ g t - g t₀) (hrem_int_Qloc le_rfl |>.mono_set sdiff_subset) ((d : ℝ) / 2)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hQloc_scalar.eventually (gt_mem_nhds (lt_add_one C₀)),
      Metric.tendsto_nhds.mp hQloc_tail (ε / 2) (by positivity)] with M hM hscal htail
    rw [dist_zero_right]
    have hsplit_rem : ∫ t in Qloc, Real.exp (-M * f t) • (g t - g t₀) =
        (∫ t in Q', Real.exp (-M * f t) • (g t - g t₀)) +
          ∫ t in Qloc \ Q', Real.exp (-M * f t) • (g t - g t₀) := by
      have hu : Q' ∪ (Qloc \ Q') = Qloc := union_sdiff_cancel hQ'_sub_Qloc
      rw [← setIntegral_union disjoint_sdiff_self_right hQloc_diff_meas
        ((hrem_int_Qloc hM.le).mono_set hQ'_sub_Qloc)
        ((hrem_int_Qloc hM.le).mono_set sdiff_subset), hu]
    rw [hsplit_rem, smul_add]
    have htail_norm : ‖(M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) •
        ∫ t in Qloc \ Q', Real.exp (-M * f t) • (g t - g t₀)‖ < ε / 2 := by
      simpa [dist_zero_right] using htail
    have hmain_norm : ‖(M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) •
        ∫ t in Q', Real.exp (-M * f t) • (g t - g t₀)‖ < ε / 2 := by
      have hc_nn : 0 ≤ M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀) :=
        mul_nonneg (Real.rpow_nonneg hM.le _) (Real.exp_pos _).le
      rw [norm_smul, Real.norm_of_nonneg hc_nn]
      have hnorm_in : ‖∫ t in Q', Real.exp (-M * f t) • (g t - g t₀)‖ ≤
          θ * ∫ t in Q', Real.exp (-M * f t) := by
        calc ‖∫ t in Q', Real.exp (-M * f t) • (g t - g t₀)‖
            ≤ ∫ t in Q', ‖Real.exp (-M * f t) • (g t - g t₀)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Q', Real.exp (-M * f t) * θ :=
              setIntegral_mono_on ((hrem_int_Qloc hM.le).mono_set hQ'_sub_Qloc).norm
                (((hscalar_int_Qloc hM.le).mono_set hQ'_sub_Qloc).mul_const θ) hQ'_meas
                fun t ht ↦ by
                  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
                  exact mul_le_mul_of_nonneg_left
                    ((dist_eq_norm (g t) (g t₀) ▸ hr₃_bnd (hQ'_sub_r3 ht)).le) (Real.exp_pos _).le
          _ = θ * ∫ t in Q', Real.exp (-M * f t) := by
              rw [integral_mul_const, mul_comm]
      have hQ'_le_Qloc : ∫ t in Q', Real.exp (-M * f t) ≤ ∫ t in Qloc, Real.exp (-M * f t) :=
        setIntegral_mono_set (hscalar_int_Qloc hM.le)
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hQ'_sub_Qloc.eventuallySubset
      calc M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀) *
            ‖∫ t in Q', Real.exp (-M * f t) • (g t - g t₀)‖
          ≤ M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀) * (θ * ∫ t in Q', Real.exp (-M * f t)) :=
            mul_le_mul_of_nonneg_left hnorm_in hc_nn
        _ ≤ θ * (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀) * ∫ t in Qloc, Real.exp (-M * f t)) := by
            have := mul_le_mul_of_nonneg_left hQ'_le_Qloc (mul_nonneg hc_nn hθ.le)
            linarith
        _ < θ * (C₀ + 1) := mul_lt_mul_of_pos_left hscal hθ
        _ = ε / 3 := by dsimp [θ]; field_simp [hC₀_pos.ne']
        _ < ε / 2 := by linarith
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hQloc_full : Tendsto (fun M : ℝ ↦
      (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) • ∫ t in Qloc, Real.exp (-M * f t) • g t)
      atTop (𝓝 (C₀ • g t₀)) := by
    have hsum := (hQloc_scalar.smul_const (g t₀)).add hrem_Qloc
    rw [add_zero] at hsum
    refine hsum.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun M hM ↦ ?_)
    have hconst_int : IntegrableOn (fun t ↦ Real.exp (-M * f t) • g t₀) Qloc volume :=
      (hscalar_int_Qloc hM).smul_const _
    have hrem_int : IntegrableOn (fun t ↦ Real.exp (-M * f t) • (g t - g t₀)) Qloc volume := by
      have hsub : (fun t ↦ Real.exp (-M * f t) • (g t - g t₀)) =
          fun t ↦ Real.exp (-M * f t) • g t - Real.exp (-M * f t) • g t₀ := by
        ext t; exact smul_sub _ _ _
      rw [hsub]
      exact (hexp_g_int_Qloc hM).sub hconst_int
    dsimp only
    calc (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀) * ∫ t in Qloc, Real.exp (-M * f t)) • g t₀ +
          (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) •
            ∫ t in Qloc, Real.exp (-M * f t) • (g t - g t₀)
        = (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) •
            ((∫ t in Qloc, Real.exp (-M * f t) • g t₀) +
              ∫ t in Qloc, Real.exp (-M * f t) • (g t - g t₀)) := by
          rw [mul_smul, ← integral_smul_const, smul_add]
      _ = (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) • ∫ t in Qloc, Real.exp (-M * f t) • g t := by
          rw [← integral_add hconst_int hrem_int]
          congr 2
          ext t
          rw [← smul_add, add_sub_cancel]
  have hcomb := hQloc_full.add htail_full
  rw [add_zero] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop (max M₀ 0)).mono fun M hM ↦ ?_)
  have hM0 : 0 ≤ M := (le_max_right _ _).trans hM
  have hMM₀ : M₀ ≤ M := (le_max_left _ _).trans hM
  have hdiff_int := integrableOn_exp_neg_mul_smul_euclid hdiff_loc_meas
    (hf_meas.mono_set sdiff_subset) hdiff_loc_gap (hint.mono_set sdiff_subset) hMM₀
  have hu_eq : Qloc ∪ (A \ Qloc) = A := union_sdiff_cancel (hQloc_sub_Q.trans hQ_sub_A)
  dsimp only
  rw [← smul_add, ← setIntegral_union disjoint_sdiff_self_right hdiff_loc_meas
    (hexp_g_int_Qloc hM0) hdiff_int, hu_eq]

/-- **Multivariate Laplace's Method at a Nondegenerate Interior Minimum (scalar asymptotic
equivalence).** -/
theorem isEquivalent_mvLaplace_interior_min {d : ℕ} (hd : 0 < d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t₀ : EuclideanSpace ℝ (Fin d)}
    (ht₀ : t₀ ∈ interior A) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict A))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH_symm : H.toLinearMap.IsSymmetric) (hH_pos : ∀ v ≠ 0, 0 < inner ℝ (H v) v)
    (hf_tay : (fun t ↦ f t - f t₀ - inner ℝ (H (t - t₀)) (t - t₀) / 2) =o[𝓝 t₀]
      fun t ↦ ‖t - t₀‖ ^ 2)
    (hf_gap : ∀ δ > 0, ∃ η > 0, ∀ t ∈ A, δ ≤ ‖t - t₀‖ → f t₀ + η ≤ f t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : ContinuousAt g t₀) (hgt₀ : g t₀ ≠ 0) {M₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-M₀ * f t) * g t) A volume) :
    (fun M : ℝ ↦ ∫ t in A, Real.exp (-M * f t) * g t) ~[atTop]
      fun M ↦ g t₀ * ((2 * Real.pi / M) ^ ((d : ℝ) / 2) / Real.sqrt H.det) *
        Real.exp (-M * f t₀) := by
  have hlim := tendsto_mvLaplace_interior_min hd hA ht₀ hf_meas hH_symm hH_pos hf_tay hf_gap
    hg_cont (by simpa [smul_eq_mul] using hint)
  simp only [smul_eq_mul] at hlim
  have hdet_pos : 0 < H.det := hH_symm.det_pos_of_pos hH_pos
  have hC₀_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det :=
    div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hdet_pos)
  have hne : ∀ᶠ M : ℝ in atTop,
      g t₀ * ((2 * Real.pi / M) ^ ((d : ℝ) / 2) / Real.sqrt H.det) * Real.exp (-M * f t₀) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦
      mul_ne_zero (mul_ne_zero hgt₀ (div_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.sqrt_pos.mpr hdet_pos)).ne') (Real.exp_pos _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have hdiv := hlim.div_const (((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt H.det) * g t₀)
  rw [div_self (mul_ne_zero hC₀_pos.ne' hgt₀)] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [Real.div_rpow (by positivity) hM.le, show -M * f t₀ = -(M * f t₀) by ring, Real.exp_neg]
  field_simp [hgt₀, hC₀_pos.ne', (Real.rpow_pos_of_pos hM ((d : ℝ) / 2)).ne',
    (Real.sqrt_pos.mpr hdet_pos).ne', (Real.exp_pos (M * f t₀)).ne']

/-- **Multivariate Laplace's Method at a Nondegenerate Interior Minimum ($C^2$ Banach-space-valued
form).** -/
theorem tendsto_mvLaplace_interior_min_of_contDiffAt {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hd : 0 < d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {t₀ : EuclideanSpace ℝ (Fin d)} (ht₀ : t₀ ∈ interior A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEMeasurable f (volume.restrict A))
    (hf_c2 : ContDiffAt ℝ 2 f t₀) (hf_grad : fderiv ℝ f t₀ = 0)
    (hH_pos : ∀ v ≠ 0, 0 < inner ℝ (TauCeti.hessianOperator f t₀ v) v)
    (hf_gap : ∀ δ > 0, ∃ η > 0, ∀ t ∈ A, δ ≤ ‖t - t₀‖ → f t₀ + η ≤ f t)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_cont : ContinuousAt g t₀) {M₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-M₀ * f t) • g t) A volume) :
    Tendsto (fun M : ℝ ↦
        (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) • ∫ t in A, Real.exp (-M * f t) • g t)
      atTop (𝓝 (((2 * Real.pi) ^ ((d : ℝ) / 2) /
        Real.sqrt (TauCeti.hessianOperator f t₀).det) • g t₀)) :=
  tendsto_mvLaplace_interior_min hd hA ht₀ hf_meas
    (hf_c2.isSelfAdjoint_hessianOperator).isSymmetric hH_pos
    (hf_c2.isLittleO_sub_hessianOperator_of_fderiv_eq_zero hf_grad) hf_gap hg_cont hint

/-- **Multivariate Laplace's Method at a Nondegenerate Interior Minimum ($C^2$ scalar asymptotic
equivalence).** -/
theorem isEquivalent_mvLaplace_interior_min_of_contDiffAt {d : ℕ} (hd : 0 < d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t₀ : EuclideanSpace ℝ (Fin d)}
    (ht₀ : t₀ ∈ interior A) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict A)) (hf_c2 : ContDiffAt ℝ 2 f t₀)
    (hf_grad : fderiv ℝ f t₀ = 0)
    (hH_pos : ∀ v ≠ 0, 0 < inner ℝ (TauCeti.hessianOperator f t₀ v) v)
    (hf_gap : ∀ δ > 0, ∃ η > 0, ∀ t ∈ A, δ ≤ ‖t - t₀‖ → f t₀ + η ≤ f t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : ContinuousAt g t₀) (hgt₀ : g t₀ ≠ 0) {M₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-M₀ * f t) * g t) A volume) :
    (fun M : ℝ ↦ ∫ t in A, Real.exp (-M * f t) * g t) ~[atTop]
      fun M ↦ g t₀ * ((2 * Real.pi / M) ^ ((d : ℝ) / 2) /
        Real.sqrt (TauCeti.hessianOperator f t₀).det) * Real.exp (-M * f t₀) :=
  isEquivalent_mvLaplace_interior_min hd hA ht₀ hf_meas
    (hf_c2.isSelfAdjoint_hessianOperator).isSymmetric hH_pos
    (hf_c2.isLittleO_sub_hessianOperator_of_fderiv_eq_zero hf_grad) hf_gap hg_cont hgt₀ hint

private lemma hf_gap_of_isCompact {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_comp : IsCompact A) {t₀ : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f A) (hf_min : ∀ t ∈ A, t ≠ t₀ → f t₀ < f t) :
    ∀ δ > 0, ∃ η > 0, ∀ t ∈ A, δ ≤ ‖t - t₀‖ → f t₀ + η ≤ f t := by
  intro δ hδ
  let S : Set (EuclideanSpace ℝ (Fin d)) := A \ ball t₀ δ
  have hS_comp : IsCompact S := hA_comp.diff isOpen_ball
  by_cases hS : S.Nonempty
  · obtain ⟨t₁, ht₁S, ht₁_min⟩ := hS_comp.exists_isMinOn hS (hf_cont.mono sdiff_subset)
    have ht₁_ne : t₁ ≠ t₀ := by
      intro heq; subst heq
      exact ht₁S.2 (mem_ball_self hδ)
    refine ⟨f t₁ - f t₀, sub_pos.mpr (hf_min t₁ ht₁S.1 ht₁_ne), fun t htA hnt ↦ ?_⟩
    have htS : t ∈ S := ⟨htA, fun hball ↦ by
      rw [mem_ball, dist_eq_norm] at hball; linarith⟩
    have hle : f t₁ ≤ f t := ht₁_min htS
    linarith
  · refine ⟨1, zero_lt_one, fun t htA hnt ↦ ?_⟩
    rw [Set.not_nonempty_iff_eq_empty] at hS
    exfalso
    have htS : t ∈ S := ⟨htA, fun hball ↦ by
      rw [mem_ball, dist_eq_norm] at hball; linarith⟩
    rw [hS] at htS
    exact htS

/-- **Multivariate Laplace's Method on a Compact Domain ($C^2$ Banach-space-valued form).** When
`A` is compact, `f` is continuous on `A` with strict global minimum at an interior point `t₀`,
`C^2` at `t₀` with positive-definite Hessian operator, and `g` is integrable on `A` and continuous
at `t₀`, the global tail gap and exponential integrability follow automatically. -/
theorem tendsto_mvLaplace_interior_min_of_isCompact {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hd : 0 < d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_comp : IsCompact A) {t₀ : EuclideanSpace ℝ (Fin d)} (ht₀ : t₀ ∈ interior A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f A)
    (hf_min : ∀ t ∈ A, t ≠ t₀ → f t₀ < f t) (hf_c2 : ContDiffAt ℝ 2 f t₀)
    (hf_grad : fderiv ℝ f t₀ = 0)
    (hH_pos : ∀ v ≠ 0, 0 < inner ℝ (TauCeti.hessianOperator f t₀ v) v)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_int : IntegrableOn g A volume)
    (hg_cont : ContinuousAt g t₀) :
    Tendsto (fun M : ℝ ↦
        (M ^ ((d : ℝ) / 2) * Real.exp (M * f t₀)) • ∫ t in A, Real.exp (-M * f t) • g t)
      atTop (𝓝 (((2 * Real.pi) ^ ((d : ℝ) / 2) /
        Real.sqrt (TauCeti.hessianOperator f t₀).det) • g t₀)) := by
  have hA_meas : MeasurableSet A := hA_comp.measurableSet
  have hf_meas : AEMeasurable f (volume.restrict A) :=
    (hf_cont.aestronglyMeasurable hA_meas).aemeasurable
  have hint0 : IntegrableOn (fun t ↦ Real.exp (-0 * f t) • g t) A volume := by
    simpa using hg_int
  exact tendsto_mvLaplace_interior_min_of_contDiffAt hd hA_meas ht₀ hf_meas hf_c2 hf_grad hH_pos
    (hf_gap_of_isCompact hA_comp hf_cont hf_min) hg_cont hint0

/-- **Multivariate Laplace's Method on a Compact Domain ($C^2$ scalar asymptotic equivalence).** -/
theorem isEquivalent_mvLaplace_interior_min_of_isCompact {d : ℕ} (hd : 0 < d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_comp : IsCompact A) {t₀ : EuclideanSpace ℝ (Fin d)}
    (ht₀ : t₀ ∈ interior A) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f A)
    (hf_min : ∀ t ∈ A, t ≠ t₀ → f t₀ < f t) (hf_c2 : ContDiffAt ℝ 2 f t₀)
    (hf_grad : fderiv ℝ f t₀ = 0)
    (hH_pos : ∀ v ≠ 0, 0 < inner ℝ (TauCeti.hessianOperator f t₀ v) v)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_int : IntegrableOn g A volume)
    (hg_cont : ContinuousAt g t₀) (hgt₀ : g t₀ ≠ 0) :
    (fun M : ℝ ↦ ∫ t in A, Real.exp (-M * f t) * g t) ~[atTop]
      fun M ↦ g t₀ * ((2 * Real.pi / M) ^ ((d : ℝ) / 2) /
        Real.sqrt (TauCeti.hessianOperator f t₀).det) * Real.exp (-M * f t₀) := by
  have hA_meas : MeasurableSet A := hA_comp.measurableSet
  have hf_meas : AEMeasurable f (volume.restrict A) :=
    (hf_cont.aestronglyMeasurable hA_meas).aemeasurable
  have hint0 : IntegrableOn (fun t ↦ Real.exp (-0 * f t) * g t) A volume := by
    simpa using hg_int
  exact isEquivalent_mvLaplace_interior_min_of_contDiffAt hd hA_meas ht₀ hf_meas hf_c2 hf_grad
    hH_pos (hf_gap_of_isCompact hA_comp hf_cont hf_min) hg_cont hgt₀ hint0

/-! ### 4. Benchmark Evaluation and Sharpness Counterexamples -/

/-- **Two-dimensional Gaussian ball benchmark**:
$\int_{\overline{B}(0, 1) \subset \mathbb{R}^2} \mathrm{e}^{-M \|t\|^2}\,\mathrm{d}t \sim \pi / M$
as $M \to \infty$. -/
theorem isEquivalent_mvLaplace_closedBall_sq_two :
    (fun M : ℝ ↦ ∫ t in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Real.exp (-M * ‖t‖ ^ 2))
      ~[atTop] fun M ↦ Real.pi / M := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ ‖t‖ ^ 2
  have hA_comp : IsCompact A := isCompact_closedBall 0 1
  have ht₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact mem_ball_self zero_lt_one
  have hf_cont : ContinuousOn f A := (continuous_norm.pow 2).continuousOn
  have hf_min : ∀ t ∈ A, t ≠ 0 → f 0 < f t := fun t _ ht ↦ by
    simpa [f] using sq_pos_of_pos (norm_pos_iff.mpr ht)
  have h_quad_taylor : (fun t : EuclideanSpace ℝ (Fin 2) ↦
      f t - f 0 - inner ℝ ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) (t - 0))
        (t - 0) / 2) =o[𝓝 0] fun t ↦ ‖t - 0‖ ^ 2 := by
    convert isLittleO_zero (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖t - 0‖ ^ 2) (𝓝 0) with t
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hsymm :
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap.IsSymmetric := by
    intro u v
    simp [real_inner_smul_right, real_inner_comm]
  have hpos : ∀ v ≠ (0 : EuclideanSpace ℝ (Fin 2)),
      0 < inner ℝ (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) v) v :=
    fun v hv ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hdet : ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = 4 := by
    change LinearMap.det ((2 : ℝ) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))) = 4
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have hint2 : IntegrableOn (fun t ↦ Real.exp (-0 * f t) * (1 : ℝ)) A volume := by
    simpa using integrableOn_const (C := (1 : ℝ)) (hs := hA_comp.measure_lt_top.ne)
  have h := isEquivalent_mvLaplace_interior_min (d := 2) zero_lt_two hA_comp.measurableSet ht₀
    (hf_cont.aestronglyMeasurable hA_comp.measurableSet).aemeasurable hsymm hpos h_quad_taylor
    (hf_gap_of_isCompact hA_comp hf_cont hf_min) (g := fun _ ↦ (1 : ℝ)) continuousAt_const
    one_ne_zero hint2
  refine (h.congr_left (Eventually.of_forall fun M ↦ by simp only [mul_one]; rfl)).congr_right
    ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ ?_)
  dsimp only
  have h2d : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [hdet, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, h2d, Real.rpow_one]
  simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one, one_mul]
  field_simp [hM.ne']

/-- **Sharpness counterexample (tail gap / integrability)**: on `A = Set.univ` in dimension $1$
with `f t = 1 - exp (-‖t‖^2)` and `g = 1`, `f` has a strict nondegenerate global minimum at `0`
(`f 0 = 0`, `f''(0) = 2 > 0`), yet `f(t) ≤ 1` everywhere, so `exp (-M₀ * f t)` fails to be
integrable on `ℝ` for every `M₀ : ℝ`. -/
theorem not_integrableOn_mvLaplace_without_tail_gap :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ 1 - Real.exp (-‖t‖ ^ 2)
    (∀ t : EuclideanSpace ℝ (Fin 1), t ≠ 0 → f 0 < f t) ∧
      ∀ M₀ : ℝ, ¬ IntegrableOn (fun t ↦ Real.exp (-M₀ * f t)) Set.univ volume := by
  intro f
  refine ⟨fun t ht ↦ ?_, fun M₀ hint ↦ ?_⟩
  · have hpos : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero, sub_self, sub_pos, Real.exp_lt_one_iff]
    linarith
  · let c : ℝ := min (Real.exp (-M₀ * 1)) 1
    have hc : 0 < c := lt_min (Real.exp_pos _) zero_lt_one
    have hle : ∀ t : EuclideanSpace ℝ (Fin 1), c ≤ Real.exp (-M₀ * f t) := fun t ↦ by
      have hf_mem : f t ∈ Icc (0 : ℝ) 1 := by
        refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))), ?_⟩
        linarith [(Real.exp_pos (-‖t‖ ^ 2)).le]
      rcases le_or_gt 0 M₀ with hM₀ | hM₀
      · exact (min_le_left _ _).trans (Real.exp_le_exp.mpr (by nlinarith [hf_mem.2]))
      · exact (min_le_right _ _).trans (Real.one_le_exp (by nlinarith [hf_mem.1]))
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) Set.univ volume := by
      refine Integrable.mono' hint.norm (measurable_const.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle t
    rw [integrableOn_univ] at hconst_int
    have hfin : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) < ⊤ :=
      ((integrable_const_iff_isFiniteMeasure hc.ne').mp hconst_int).measure_univ_lt_top
    simp at hfin

/-- **Sharpness counterexample (continuity of amplitude at the minimum)**: on
`A = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)` with `f t = ‖t‖^2` and
`g t = if t = 0 then 2 else 1`, all regularity hypotheses on `A` and `f` hold, `g` is integrable
with `g 0 = 2`, yet Laplace's integral equals `∫ exp (-M * ‖t‖^2) ~ √(π / M)` rather than
`2 * √(π / M)`. -/
theorem not_isEquivalent_mvLaplace_discontinuous :
    let A : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ ‖t‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ if t = 0 then 2 else 1
    ¬ ((fun M : ℝ ↦ ∫ t in A, Real.exp (-M * f t) * g t) ~[atTop]
      fun M ↦ g 0 * ((2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2) * Real.exp (-M * f 0)) := by
  intro A f g h
  have hae : ∀ M : ℝ, ∫ t in A, Real.exp (-M * f t) * g t = ∫ t in A, Real.exp (-M * f t) := by
    intro M
    refine setIntegral_congr_ae (isClosed_closedBall.measurableSet) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 1)))]
      with t ht _
    have hne : t ≠ 0 := by simpa using ht
    simp [g, hne]
  have h1 : (fun M : ℝ ↦ ∫ t in A, Real.exp (-M * f t)) ~[atTop]
      fun M ↦ (2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2 := by
    have hA_comp : IsCompact A := isCompact_closedBall 0 1
    have ht₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior A := by
      rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero]
      exact mem_ball_self zero_lt_one
    have h_quad : (fun t : EuclideanSpace ℝ (Fin 1) ↦
        f t - f 0 - inner ℝ ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) (t - 0))
          (t - 0) / 2) =o[𝓝 0] fun t ↦ ‖t - 0‖ ^ 2 := by
      convert isLittleO_zero (fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖t - 0‖ ^ 2) (𝓝 0) with t
      simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hsymm : ((2 : ℝ) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).toLinearMap.IsSymmetric := by
      intro u v
      simp [real_inner_smul_right, real_inner_comm]
    have hpos : ∀ v ≠ (0 : EuclideanSpace ℝ (Fin 1)),
        0 < inner ℝ (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) v) v :=
      fun v hv ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have hdet : ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).det = 2 := by
      change LinearMap.det ((2 : ℝ) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin 1))) = 2
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
      norm_num
    have hint1 : IntegrableOn (fun t ↦ Real.exp (-0 * f t) * (1 : ℝ)) A volume := by
      simpa using integrableOn_const (C := (1 : ℝ)) (hs := hA_comp.measure_lt_top.ne)
    have heq := isEquivalent_mvLaplace_interior_min (d := 1) zero_lt_one hA_comp.measurableSet ht₀
      (f := f) ((continuous_norm.pow 2).continuousOn.aestronglyMeasurable
        hA_comp.measurableSet).aemeasurable
      hsymm hpos h_quad
      (hf_gap_of_isCompact hA_comp (continuous_norm.pow 2).continuousOn fun t _ ht ↦ by
        simpa [f] using sq_pos_of_pos (norm_pos_iff.mpr ht))
      (g := fun _ ↦ (1 : ℝ)) continuousAt_const one_ne_zero hint1
    refine (heq.congr_left (Eventually.of_forall fun M ↦ by simp only [mul_one])).congr_right
      (Eventually.of_forall fun M ↦ ?_)
    simp [f, hdet]
  have h2 : (fun M : ℝ ↦ ∫ t in A, Real.exp (-M * f t)) ~[atTop]
      fun M ↦ 2 * ((2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2) := by
    refine (h.congr_left (Eventually.of_forall hae)).congr_right (Eventually.of_forall fun M ↦ ?_)
    simp [g, f]
  have hne2 : ∀ᶠ M : ℝ in atTop, 2 * ((2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦
      mul_ne_zero two_ne_zero (div_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.sqrt_pos.mpr zero_lt_two)).ne'
  have htend : Tendsto ((fun M : ℝ ↦ (2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2) /
      fun M ↦ 2 * ((2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne2).mp (h1.symm.trans h2)
  have hratio : ((fun M : ℝ ↦ (2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2) /
      fun M ↦ 2 * ((2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2)) =ᶠ[atTop] fun _ ↦ (2⁻¹ : ℝ) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ by
      have hpos : 0 < (2 * Real.pi / M) ^ ((1 : ℝ) / 2) / Real.sqrt 2 :=
        div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr zero_lt_two)
      dsimp only [Pi.div_apply]
      field_simp [hpos.ne']
  have h12 : (1 : ℝ) = 2⁻¹ := tendsto_nhds_unique htend (tendsto_const_nhds.congr' hratio.symm)
  norm_num at h12

end MultivarLaplace

end Asymptotics
