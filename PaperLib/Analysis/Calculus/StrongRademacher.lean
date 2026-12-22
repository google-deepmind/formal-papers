/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Strong Rademacher Theorem and Lipschitz Closure of $C^1$ Maps

This module establishes the Strong Rademacher Theorem identifying the optimal Lipschitz seminorm
`Metric.lipschitzSeminorm f` with the $L^\infty$ essential supremum of the Fréchet derivative (and
gradient) with respect to any additive Haar measure on a finite-dimensional real normed (or inner
product) space, together with the closedness of $C^1(U)$ under Lipschitz seminorm convergence in
Banach spaces.

## Main declarations

* `norm_fderiv_le_lipschitzSeminorm`, `norm_gradient_le_lipschitzSeminorm`: pointwise operator-norm
  and gradient-norm bounds `‖fderiv ℝ f x‖ ≤ Metric.lipschitzSeminorm f` and
  `‖gradient f x‖ ≤ Metric.lipschitzSeminorm f` for every global Lipschitz map.
* `lipschitzWith_of_ae_norm_fderiv_le`, `lipschitzSeminorm_le_of_ae_norm_fderiv_le`,
  `lipschitzSeminorm_le_of_ae_norm_gradient_le`: global `LipschitzWith` and
  `Metric.lipschitzSeminorm` upper bounds from an almost-everywhere derivative or gradient norm
  bound with respect to an additive Haar measure, proved via smooth bump mollification and
  Hahn--Banach duality.
* `ofReal_lipschitzSeminorm_eq_eLpNormEssSup_fderiv`,
  `lipschitzSeminorm_eq_eLpNormEssSup_fderiv`,
  `ofReal_lipschitzSeminorm_eq_eLpNormEssSup_gradient`,
  `lipschitzSeminorm_eq_eLpNormEssSup_gradient`: the Strong Rademacher equalities
  `ENNReal.ofReal (Metric.lipschitzSeminorm f) = eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ` and
  `Metric.lipschitzSeminorm f = (eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ).toReal` (and their
  `gradient` counterparts on finite-dimensional real inner product spaces).
* `contDiffOn_one_of_tendsto_lipschitzSeminorm`,
  `tendsto_of_tendsto_lipschitzSeminorm_zero`,
  `contDiffOn_one_of_tendsto_lipschitzSeminorm_zero`,
  `contDiffOn_one_of_mem_lipschitzClosure`: closedness of `ContDiffOn ℝ 1 · U` (and uniform
  convergence of Fréchet derivatives on `U`) under `Metric.lipschitzSeminorm` convergence on open
  subsets `U` of real normed spaces into real Banach spaces.
* `isLipschitz_norm_euclideanFin2`, `lipschitzSeminorm_norm_euclideanFin2`,
  `eLpNormEssSup_gradient_norm_euclideanFin2`, `toReal_eLpNormEssSup_gradient_norm_euclideanFin2`,
  `not_contDiffOn_one_norm_euclideanFin2`,
  `not_mem_lipschitzClosure_contDiffOn_univ_norm_euclideanFin2`: nontrivial positive and negative
  witnesses for the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`.

## References

* Jameson Cahill, Joseph W. Iverson, Dustin G. Mixon, Nathan Willey, *Approximation theorems in
  bilipschitz invariant theory*, arXiv:2603.23643 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Measure Metric Set
open scoped Convolution ContDiff ENNReal NNReal Topology

section PointwiseBounds

/-- At every point `x`, the operator norm of the Fréchet derivative of a global Lipschitz map `f`
is bounded above by `Metric.lipschitzSeminorm f`. -/
theorem norm_fderiv_le_lipschitzSeminorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Metric.IsLipschitz f) (x : E) :
    ‖fderiv ℝ f x‖ ≤ Metric.lipschitzSeminorm f :=
  norm_fderiv_le_of_lipschitz ℝ hf.lipschitzWith_lipschitzSeminorm (x₀ := x)

private lemma norm_gradient_eq_norm_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- At every point `x` of a real Hilbert space, the norm of the gradient of a real-valued global
Lipschitz map `f` is bounded above by `Metric.lipschitzSeminorm f`. -/
theorem norm_gradient_le_lipschitzSeminorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : Metric.IsLipschitz f) (x : E) :
    ‖gradient f x‖ ≤ Metric.lipschitzSeminorm f := by
  rw [norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_lipschitzSeminorm hf x

end PointwiseBounds

section StrongRademacher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma lipschitzWith_of_ae_norm_fderiv_le_real
    {f : E → ℝ} (hf : Metric.IsLipschitz f) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ M) :
    LipschitzWith ⟨M, hM⟩ f := by
  have hfL := hf.lipschitzWith_lipschitzSeminorm
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let g : ℕ → E → ℝ := fun n ↦ (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hg_lip : ∀ n, LipschitzWith ⟨M, hM⟩ (g n) := by
    intro n
    have hsmooth : ContDiff ℝ ∞ (g n) :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hfL.continuous.locallyIntegrable
    refine lipschitzWith_of_nnNorm_fderiv_le (hsmooth.differentiable (by simp)) fun x ↦ ?_
    change ‖fderiv ℝ (g n) x‖ ≤ M
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
    rw [hfL.fderiv_normed_convolution_apply (ρ n) x v, convolution_def]
    have hline : ∀ᵐ z ∂μ, ‖lineDeriv ℝ f z v‖ ≤ M * ‖v‖ := by
      filter_upwards [hfL.ae_differentiableAt (μ := μ), hderiv] with z hzdiff hzbound
      rw [hzdiff.lineDeriv_eq_fderiv]
      exact ((fderiv ℝ f z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hzbound (norm_nonneg v))
    have hint : Integrable (fun y ↦ (ρ n).normed μ y * (M * ‖v‖)) μ :=
      (ρ n).integrable_normed.mul_const (M * ‖v‖)
    have hbound :
        ‖∫ y, ContinuousLinearMap.lsmul ℝ ℝ ((ρ n).normed μ y)
            (lineDeriv ℝ f (x - y) v) ∂μ‖ ≤
          ∫ y, (ρ n).normed μ y * (M * ‖v‖) ∂μ := by
      refine norm_integral_le_of_norm_le hint ?_
      filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant μ x).ae hline] with y hy
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg ((ρ n).nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left hy ((ρ n).nonneg_normed y)
    simpa only [integral_mul_const, (ρ n).integral_normed, one_mul] using hbound
  have hunif : TendstoUniformly g f atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := μ)
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hfL.uniformContinuous
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  exact le_of_tendsto ((hunif.tendsto_at x).dist (hunif.tendsto_at y))
    (Eventually.of_forall fun n ↦ (hg_lip n).dist_le_mul x y)

/-- If `f : E → F` is globally Lipschitz between finite-dimensional real normed spaces and
`‖fderiv ℝ f x‖ ≤ M` almost everywhere with respect to an additive Haar measure `μ` (`0 ≤ M`),
then `f` is globally `M`-Lipschitz (`LipschitzWith ⟨M, hM⟩ f`). -/
theorem lipschitzWith_of_ae_norm_fderiv_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : Metric.IsLipschitz f) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ M) :
    LipschitzWith ⟨M, hM⟩ f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (f x - f y)
  have hcomp_lip : Metric.IsLipschitz (ℓ ∘ f) := ℓ.lipschitzWith.isLipschitz.comp hf
  have hcomp_deriv : ∀ᵐ z ∂μ, ‖fderiv ℝ (ℓ ∘ f) z‖ ≤ M := by
    filter_upwards [hf.lipschitzWith_lipschitzSeminorm.ae_differentiableAt (μ := μ), hderiv]
      with z hzdiff hzbound
    rw [(ℓ.hasFDerivAt.comp z hzdiff.hasFDerivAt).fderiv]
    calc ‖ℓ.comp (fderiv ℝ f z)‖
      _ ≤ ‖ℓ‖ * ‖fderiv ℝ f z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * M := mul_le_mul hℓ_norm hzbound (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hℓ_lip := lipschitzWith_of_ae_norm_fderiv_le_real hcomp_lip hM hcomp_deriv
  calc dist (f x) (f y)
    _ = ‖f x - f y‖ := dist_eq_norm _ _
    _ = ℓ (f x - f y) := hℓ_apply.symm
    _ ≤ |ℓ (f x - f y)| := le_abs_self _
    _ = dist ((ℓ ∘ f) x) ((ℓ ∘ f) y) := by simp [Real.dist_eq, map_sub]
    _ ≤ M * dist x y := hℓ_lip.dist_le_mul x y

/-- If `f : E → F` is globally Lipschitz between finite-dimensional real normed spaces and
`‖fderiv ℝ f x‖ ≤ M` almost everywhere with respect to an additive Haar measure `μ` (`0 ≤ M`),
then `Metric.lipschitzSeminorm f ≤ M`. -/
theorem lipschitzSeminorm_le_of_ae_norm_fderiv_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : Metric.IsLipschitz f) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ M) :
    Metric.lipschitzSeminorm f ≤ M :=
  Metric.lipschitzSeminorm_le_coe (lipschitzWith_of_ae_norm_fderiv_le hf hM hderiv)

/-- **Strong Rademacher Theorem** (extended-nonnegative-real form): for any globally Lipschitz map
`f : E → F` between finite-dimensional real normed spaces and any additive Haar measure `μ` on `E`,
`ENNReal.ofReal (Metric.lipschitzSeminorm f) = eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ`. -/
theorem ofReal_lipschitzSeminorm_eq_eLpNormEssSup_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : Metric.IsLipschitz f) :
    ENNReal.ofReal (Metric.lipschitzSeminorm f) = eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ := by
  have hle : eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ ≤
      ENNReal.ofReal (Metric.lipschitzSeminorm f) :=
    eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (norm_fderiv_le_lipschitzSeminorm hf))
  have hne : eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ (eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ fderiv ℝ f x) (μ := μ)] with x hx
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal hne]
    exact hx
  have hge : Metric.lipschitzSeminorm f ≤ (eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ).toReal :=
    lipschitzSeminorm_le_of_ae_norm_fderiv_le hf ENNReal.toReal_nonneg hae
  exact le_antisymm ((ENNReal.ofReal_le_ofReal hge).trans_eq (ENNReal.ofReal_toReal hne)) hle

/-- **Strong Rademacher Theorem** (real-valued form): for any globally Lipschitz map `f : E → F`
between finite-dimensional real normed spaces and any additive Haar measure `μ` on `E`,
`Metric.lipschitzSeminorm f = (eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ).toReal`. -/
theorem lipschitzSeminorm_eq_eLpNormEssSup_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : Metric.IsLipschitz f) :
    Metric.lipschitzSeminorm f = (eLpNormEssSup (fun x ↦ fderiv ℝ f x) μ).toReal := by
  rw [← ofReal_lipschitzSeminorm_eq_eLpNormEssSup_fderiv (μ := μ) hf,
    ENNReal.toReal_ofReal (Metric.lipschitzSeminorm_nonneg f)]

end StrongRademacher

section StrongRademacherGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Gradient upper bound for `Metric.lipschitzSeminorm`: on a finite-dimensional real inner product
space with additive Haar measure `μ`, if `f : E → ℝ` is globally Lipschitz and `‖gradient f x‖ ≤ M`
`μ`-almost everywhere (`0 ≤ M`), then `Metric.lipschitzSeminorm f ≤ M`. -/
theorem lipschitzSeminorm_le_of_ae_norm_gradient_le
    {f : E → ℝ} (hf : Metric.IsLipschitz f) {M : ℝ} (hM : 0 ≤ M)
    (hgrad : ∀ᵐ x ∂μ, ‖gradient f x‖ ≤ M) :
    Metric.lipschitzSeminorm f ≤ M :=
  lipschitzSeminorm_le_of_ae_norm_fderiv_le hf hM <| by
    simpa only [norm_gradient_eq_norm_fderiv] using hgrad

/-- **Strong Rademacher Theorem for gradients** (extended-nonnegative-real form): on a
finite-dimensional real inner product space with additive Haar measure `μ`, every globally Lipschitz
map `f : E → ℝ` satisfies
`ENNReal.ofReal (Metric.lipschitzSeminorm f) = eLpNormEssSup (fun x ↦ gradient f x) μ`. -/
theorem ofReal_lipschitzSeminorm_eq_eLpNormEssSup_gradient
    {f : E → ℝ} (hf : Metric.IsLipschitz f) :
    ENNReal.ofReal (Metric.lipschitzSeminorm f) = eLpNormEssSup (fun x ↦ gradient f x) μ := by
  have hgrad : (fun x ↦ ‖gradient f x‖ₑ) = (fun x ↦ ‖fderiv ℝ f x‖ₑ) := by
    ext x
    simp only [eNorm, nnNorm, norm_gradient_eq_norm_fderiv]
  rw [eLpNormEssSup_eq_essSup_eNorm, hgrad, ← eLpNormEssSup_eq_essSup_eNorm]
  exact ofReal_lipschitzSeminorm_eq_eLpNormEssSup_fderiv hf

/-- **Strong Rademacher Theorem for gradients** (real-valued form): on a finite-dimensional real
inner product space with additive Haar measure `μ`, every globally Lipschitz map `f : E → ℝ`
satisfies `Metric.lipschitzSeminorm f = (eLpNormEssSup (fun x ↦ gradient f x) μ).toReal`. -/
theorem lipschitzSeminorm_eq_eLpNormEssSup_gradient
    {f : E → ℝ} (hf : Metric.IsLipschitz f) :
    Metric.lipschitzSeminorm f = (eLpNormEssSup (fun x ↦ gradient f x) μ).toReal := by
  rw [← ofReal_lipschitzSeminorm_eq_eLpNormEssSup_gradient (μ := μ) hf,
    ENNReal.toReal_ofReal (Metric.lipschitzSeminorm_nonneg f)]

end StrongRademacherGradient

section LipschitzClosureC1

/-- Pointwise convergence everywhere from `Metric.lipschitzSeminorm (f_n n - f) → 0` when all
maps vanish at `0`. -/
theorem tendsto_of_tendsto_lipschitzSeminorm_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f_n : ℕ → E → F} {f : E → F}
    (hsub : ∀ n, Metric.IsLipschitz (f_n n - f))
    (hf_n0 : ∀ n, f_n n 0 = 0) (hf0 : f 0 = 0)
    (hlip : Tendsto (fun n ↦ Metric.lipschitzSeminorm (f_n n - f)) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (by simpa using hlip.mul_const (dist x 0))
  simpa only [dist_eq_norm, Pi.sub_apply, hf_n0 n, hf0, sub_zero] using
    Metric.dist_le_lipschitzSeminorm_mul_dist (hsub n) x 0

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Closedness of $C^1(U)$ under Lipschitz seminorm convergence**: if `U : Set E` is open,
`f_n : ℕ → E → F` is a sequence of `ContDiffOn ℝ 1 · U` maps converging pointwise on `U` to `f`
such that `f_n n - f` is globally Lipschitz for every `n` and
`Metric.lipschitzSeminorm (f_n n - f) → 0` as `n → ∞`, then `f` is `ContDiffOn ℝ 1 f U` and
`fderiv ℝ (f_n n)` converges uniformly on `U` to `fderiv ℝ f`. -/
theorem contDiffOn_one_of_tendsto_lipschitzSeminorm
    {U : Set E} (hU : IsOpen U) {f_n : ℕ → E → F} {f : E → F}
    (hsub : ∀ n, Metric.IsLipschitz (f_n n - f))
    (hC1 : ∀ n, ContDiffOn ℝ 1 (f_n n) U)
    (hlim : ∀ x ∈ U, Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)))
    (hlip : Tendsto (fun n ↦ Metric.lipschitzSeminorm (f_n n - f)) atTop (𝓝 0)) :
    ContDiffOn ℝ 1 f U ∧ TendstoUniformlyOn (fun n ↦ fderiv ℝ (f_n n)) (fderiv ℝ f) atTop U := by
  have hdiff_n : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (f_n n) x := fun n x hx ↦
    ((hC1 n).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hcauchy : UniformCauchySeqOn (fun n ↦ fderiv ℝ (f_n n)) atTop U := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlip (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    have hm_lt : Metric.lipschitzSeminorm (f_n m - f) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (Metric.lipschitzSeminorm_nonneg _)] using hN m hm
    have hn_lt : Metric.lipschitzSeminorm (f_n n - f) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (Metric.lipschitzSeminorm_nonneg _)] using hN n hn
    have hmn_eq : f_n m - f_n n = (f_n m - f) - (f_n n - f) := by
      ext y
      simp [sub_sub_sub_cancel_right]
    have hmn_lip : Metric.IsLipschitz (f_n m - f_n n) := by
      rw [hmn_eq]
      exact (hsub m).sub (hsub n)
    calc dist (fderiv ℝ (f_n m) x) (fderiv ℝ (f_n n) x)
      _ = ‖fderiv ℝ (f_n m) x - fderiv ℝ (f_n n) x‖ := dist_eq_norm _ _
      _ = ‖fderiv ℝ (f_n m - f_n n) x‖ := by
        rw [← fderiv_sub (hdiff_n m x hx) (hdiff_n n x hx)]
      _ ≤ Metric.lipschitzSeminorm (f_n m - f_n n) :=
        norm_fderiv_le_lipschitzSeminorm hmn_lip x
      _ ≤ Metric.lipschitzSeminorm (f_n m - f) + Metric.lipschitzSeminorm (f_n n - f) := by
        rw [hmn_eq]
        exact Metric.lipschitzSeminorm_sub_le (hsub m) (hsub n)
      _ < ε / 2 + ε / 2 := add_lt_add hm_lt hn_lt
      _ = ε := add_halves ε
  have hpt : ∀ x ∈ U, ∃ L : E →L[ℝ] F, Tendsto (fun n ↦ fderiv ℝ (f_n n) x) atTop (𝓝 L) :=
    fun x hx ↦ cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hx)
  classical
  let g' : E → (E →L[ℝ] F) := fun x ↦ if hx : x ∈ U then Classical.choose (hpt x hx) else 0
  have hg'_lim : ∀ x ∈ U, Tendsto (fun n ↦ fderiv ℝ (f_n n) x) atTop (𝓝 (g' x)) := fun x hx ↦ by
    simpa only [g', dite_eq_left, hx] using Classical.choose_spec (hpt x hx)
  have hg'_unif : TendstoUniformlyOn (fun n ↦ fderiv ℝ (f_n n)) g' atTop U :=
    hcauchy.tendstoUniformlyOn_of_tendsto hg'_lim
  have hg'_cont : ContinuousOn g' U :=
    hg'_unif.continuousOn (Frequently.of_forall fun n ↦
      (hC1 n).continuousOn_fderiv_of_isOpen hU (by simp))
  have hf_has : ∀ x ∈ U, HasFDerivAt f (g' x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn hU hg'_unif
      (fun n y hy ↦ (hdiff_n n y hy).hasFDerivAt) hlim hx
  have hf_fderiv : ∀ x ∈ U, fderiv ℝ f x = g' x := fun x hx ↦ (hf_has x hx).fderiv
  refine ⟨?_, hg'_unif.congr_right fun x hx ↦ (hf_fderiv x hx).symm⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hf_has x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hg'_cont.congr fun x hx ↦ hf_fderiv x hx

/-- Origin-vanishing variant of `contDiffOn_one_of_tendsto_lipschitzSeminorm`: when `f_n n 0 = 0`
for all `n` and `f 0 = 0`, convergence `Metric.lipschitzSeminorm (f_n n - f) → 0` automatically
yields pointwise convergence everywhere, so `ContDiffOn ℝ 1 f U` and uniform convergence of
`fderiv ℝ (f_n n)` to `fderiv ℝ f` on `U` follow without assuming pointwise convergence. -/
theorem contDiffOn_one_of_tendsto_lipschitzSeminorm_zero
    {U : Set E} (hU : IsOpen U) {f_n : ℕ → E → F} {f : E → F}
    (hsub : ∀ n, Metric.IsLipschitz (f_n n - f))
    (hC1 : ∀ n, ContDiffOn ℝ 1 (f_n n) U)
    (hf_n0 : ∀ n, f_n n 0 = 0) (hf0 : f 0 = 0)
    (hlip : Tendsto (fun n ↦ Metric.lipschitzSeminorm (f_n n - f)) atTop (𝓝 0)) :
    ContDiffOn ℝ 1 f U ∧ TendstoUniformlyOn (fun n ↦ fderiv ℝ (f_n n)) (fderiv ℝ f) atTop U :=
  contDiffOn_one_of_tendsto_lipschitzSeminorm hU hsub hC1
    (fun x _ ↦ tendsto_of_tendsto_lipschitzSeminorm_zero hsub hf_n0 hf0 hlip x) hlip

/-- **Closedness of $C^1(U)$ in the Lipschitz seminorm topology on origin-vanishing maps**: if
`ℱ : Set (E → F)` consists of globally Lipschitz maps vanishing at `0` that are `ContDiffOn ℝ 1`
on an open set `U : Set E`, and `f : E → F` is globally Lipschitz, vanishes at `0`, and lies in
the `Metric.lipschitzSeminorm`-closure of `ℱ`, then `ContDiffOn ℝ 1 f U`. -/
theorem contDiffOn_one_of_mem_lipschitzClosure
    {U : Set E} (hU : IsOpen U) {ℱ : Set (E → F)}
    (hℱ_lip : ∀ g ∈ ℱ, Metric.IsLipschitz g)
    (hℱ_zero : ∀ g ∈ ℱ, g 0 = 0)
    (hℱ_C1 : ∀ g ∈ ℱ, ContDiffOn ℝ 1 g U)
    {f : E → F} (hf_lip : Metric.IsLipschitz f) (hf_zero : f 0 = 0)
    (hmem : ∀ ε > 0, ∃ g ∈ ℱ, Metric.lipschitzSeminorm (g - f) < ε) :
    ContDiffOn ℝ 1 f U := by
  choose g hg_mem hg_lt using fun n : ℕ ↦ hmem (1 / ((n : ℝ) + 1)) (by positivity)
  have hlip : Tendsto (fun n : ℕ ↦ Metric.lipschitzSeminorm (g n - f)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ Metric.lipschitzSeminorm_nonneg _) (fun n ↦ (hg_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact (contDiffOn_one_of_tendsto_lipschitzSeminorm_zero hU
    (fun n ↦ (hℱ_lip _ (hg_mem n)).sub hf_lip)
    (fun n ↦ hℱ_C1 _ (hg_mem n))
    (fun n ↦ hℱ_zero _ (hg_mem n)) hf_zero hlip).1

end LipschitzClosureC1

section Witnesses

/-- Positive witness: the Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is globally
Lipschitz. -/
theorem isLipschitz_norm_euclideanFin2 :
    Metric.IsLipschitz (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) :=
  lipschitzWith_one_norm.isLipschitz

/-- Positive witness: the Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` has optimal
Lipschitz seminorm equal to `1`. -/
theorem lipschitzSeminorm_norm_euclideanFin2 :
    Metric.lipschitzSeminorm (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) = 1 := by
  refine le_antisymm (by simpa using Metric.lipschitzSeminorm_le_coe lipschitzWith_one_norm) ?_
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  refine Metric.le_lipschitzSeminorm_of_mul_dist_le isLipschitz_norm_euclideanFin2
    (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (y := 0) ?_ ?_
  · simp [dist_zero_right, hnorm]
  · simp [dist_zero_right, hnorm]

/-- Positive witness (extended-real form): the $L^\infty$ essential supremum of the gradient of
`x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` with respect to Lebesgue volume equals `1`. -/
theorem eLpNormEssSup_gradient_norm_euclideanFin2 :
    eLpNormEssSup (fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x) volume = 1 := by
  rw [← ofReal_lipschitzSeminorm_eq_eLpNormEssSup_gradient (μ := volume)
    isLipschitz_norm_euclideanFin2, lipschitzSeminorm_norm_euclideanFin2, ENNReal.ofReal_one]

/-- Positive witness (real-valued form): the real essential supremum of the gradient norm of
`x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` with respect to Lebesgue volume equals `1`. -/
theorem toReal_eLpNormEssSup_gradient_norm_euclideanFin2 :
    (eLpNormEssSup (fun x ↦ gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x)
      volume).toReal = 1 := by
  rw [eLpNormEssSup_gradient_norm_euclideanFin2, ENNReal.toReal_one]

/-- Negative witness: the Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is not `C^1` on
`Set.univ` because it fails to be differentiable at the origin. -/
theorem not_contDiffOn_one_norm_euclideanFin2 :
    ¬ ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) Set.univ := by
  intro h
  have hdiff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 :=
    (h.differentiableOn (by simp) 0 (Set.mem_univ 0)).differentiableAt Filter.univ_mem
  exact not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 2)) hdiff

/-- Non-closure witness: the Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` cannot lie in
the `Metric.lipschitzSeminorm`-closure of any family of globally Lipschitz maps vanishing at `0`
that are `ContDiffOn ℝ 1` on `Set.univ`. -/
theorem not_mem_lipschitzClosure_contDiffOn_univ_norm_euclideanFin2
    {ℱ : Set (EuclideanSpace ℝ (Fin 2) → ℝ)}
    (hℱ_lip : ∀ g ∈ ℱ, Metric.IsLipschitz g)
    (hℱ_zero : ∀ g ∈ ℱ, g 0 = 0)
    (hℱ_C1 : ∀ g ∈ ℱ, ContDiffOn ℝ 1 g Set.univ) :
    ¬ ∀ ε > 0, ∃ g ∈ ℱ,
      Metric.lipschitzSeminorm (g - fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) < ε :=
  fun hmem ↦ not_contDiffOn_one_norm_euclideanFin2 <|
    contDiffOn_one_of_mem_lipschitzClosure isOpen_univ hℱ_lip hℱ_zero hℱ_C1
      isLipschitz_norm_euclideanFin2 norm_zero hmem

end Witnesses
