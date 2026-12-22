/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.JordanTest.Interval
public import PaperLib.Analysis.PDE.DirichletHeat.SpectralH2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Spectral $H^2((0, 1))$ Reconstruction and Pointwise Sine Series Convergence

Spectral reconstruction in `DirichletHeat.H2₀` for square-summable weighted sine coefficients,
uniform convergence on $[0, 1]$ under homogeneous Dirichlet boundary conditions, and pointwise
convergence on $[0, 1)$ (via Jordan's Dirichlet kernel theorem on the sawtooth profile) whenever
`h2Rep u ⟨0, _⟩ = 0`, together with pointwise nonconvergence at $x = 1$ when `h2Rep u ⟨1, _⟩ ≠ 0`.

## Main declarations

* `DirichletHeat.exists_h2_hasDirichletZeroBC_of_summable`,
  `DirichletHeat.tendstoUniformlyOn_sinePartialSum_h2Rep_of_hasDirichletZeroBC`,
  `DirichletHeat.tendsto_sinePartialSum_h2Rep_of_hasDirichletZeroBC`,
  `DirichletHeat.tendsto_sinePartialSum_h2Rep_of_left_zero`,
  `DirichletHeat.sinePartialSum_at_one_eq_zero`,
  `DirichletHeat.not_tendsto_sinePartialSum_at_one_of_ne_zero`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletHeat

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral TauCeti
open TauCeti.PDE (dirichletSineMode dirichletSineMode_apply dirichletSineMode_def
  deriv_dirichletSineMode isDirichletTestFun_dirichletSineMode
  unitIntervalSineHilbertBasis coeFn_unitIntervalSineHilbertBasis
  unitIntervalSineHilbertBasis_repr_eq_intervalIntegral)
open scoped ContDiff ENNReal InnerProductSpace Real

private lemma isFiniteMeasure_Ioo_zero_one :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma intervalIntegral_zero_one_eq_Ioo (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
  exact integral_congr_ae h

private lemma memLp_two_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM x (Ioo_subset_Icc_self hx))

private lemma inner_eq_intervalIntegral_zero_one (f g : L2₀) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma dirichletSineMode_zero (k : ℕ) : dirichletSineMode k 0 = 0 := by
  simp [dirichletSineMode_apply]

private lemma dirichletSineMode_one (k : ℕ) : dirichletSineMode k 1 = 0 := by
  rw [dirichletSineMode_apply, mul_one]; exact_mod_cast Real.sin_nat_mul_pi (k + 1)

private lemma coeFn_sum_sineBasis (a : ℕ → ℝ) (N : ℕ) :
    ((∑ k ∈ Finset.range N, a k • unitIntervalSineHilbertBasis k : L2₀) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ k ∈ Finset.range N, a k * (Real.sqrt 2 * dirichletSineMode k x) := by
  induction N with
  | zero =>
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).mono fun x hx ↦ by
      simpa using hx
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [ih, Lp.coeFn_add (∑ k ∈ Finset.range N, a k • unitIntervalSineHilbertBasis k)
        (a N • unitIntervalSineHilbertBasis N),
      Lp.coeFn_smul (a N) (unitIntervalSineHilbertBasis N),
      coeFn_unitIntervalSineHilbertBasis N] with x hx1 hx2 hx3 hx4
    rw [hx2, Pi.add_apply, hx1, hx3, Pi.smul_apply, smul_eq_mul, hx4]

private lemma continuous_dirichletSineMode (k : ℕ) : Continuous (dirichletSineMode k) := by
  simp_rw [dirichletSineMode_def]; fun_prop

private lemma summable_pi_mul_abs_of_eigenval_sq {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (dirichletHeatEigenval k * c k) ^ 2) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) * Real.pi * |c k| := by
  have hinv : Summable fun k : ℕ ↦ (dirichletHeatEigenval k)⁻¹ := by
    have h1 : Summable fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun n : ℕ ↦
        (1 : ℝ) / ((n : ℝ) ^ 2)) 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact (h1.mul_left ((Real.pi ^ 2)⁻¹)).congr fun k ↦ by
      rw [dirichletHeatEigenval_apply]; field_simp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) ((hinv.add hc).div_const 2)
  have hkp : 0 < ((k : ℝ) + 1) * Real.pi := by positivity
  have hle : (((k : ℝ) + 1) * Real.pi)⁻¹ * |dirichletHeatEigenval k * c k| ≤
      ((((k : ℝ) + 1) * Real.pi)⁻¹ ^ 2 + |dirichletHeatEigenval k * c k| ^ 2) / 2 := by
    linarith [two_mul_le_add_sq (((k : ℝ) + 1) * Real.pi)⁻¹ |dirichletHeatEigenval k * c k|]
  have hEq : (((k : ℝ) + 1) * Real.pi)⁻¹ * |dirichletHeatEigenval k * c k| =
      ((k : ℝ) + 1) * Real.pi * |c k| := by
    rw [abs_mul, abs_of_pos (dirichletHeatEigenval_pos k), dirichletHeatEigenval_apply]; field_simp
  rwa [hEq, show (((k : ℝ) + 1) * Real.pi)⁻¹ ^ 2 = (dirichletHeatEigenval k)⁻¹ by
    rw [dirichletHeatEigenval_apply, inv_pow], sq_abs] at hle

private lemma summable_abs_of_eigenval_sq {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (dirichletHeatEigenval k * c k) ^ 2) :
    Summable fun k : ℕ ↦ |c k| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ le_mul_of_one_le_left (abs_nonneg _)
    (by nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) k]))
    (summable_pi_mul_abs_of_eigenval_sq hc)

private lemma summable_sq_of_eigenval_sq {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (dirichletHeatEigenval k * c k) ^ 2) :
    Summable fun k : ℕ ↦ (c k) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (le_trans (by nlinarith [Real.two_le_pi])
      (pi_sq_le_dirichletHeatEigenval k)))) hc

private lemma tendstoUniformly_sineSeries {a : ℕ → ℝ} (ha : Summable fun k : ℕ ↦ |a k|) :
    TendstoUniformly (fun N x ↦ ∑ k ∈ Finset.range N, a k * (Real.sqrt 2 * dirichletSineMode k x))
      (fun x ↦ ∑' k : ℕ, a k * (Real.sqrt 2 * dirichletSineMode k x)) atTop := by
  refine tendstoUniformly_tsum_nat (ha.mul_left (Real.sqrt 2)) fun k x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg 2)
    (Real.abs_sin_le_one _)) (abs_nonneg _)) (le_of_eq (mul_comm _ _))

private lemma tendsto_intervalIntegral_mul_of_tendstoUniformly {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hUnif : TendstoUniformly F f atTop) (hF : ∀ N, Continuous (F N)) (hf : Continuous f)
    (hg : Continuous g) :
    Tendsto (fun N ↦ ∫ x in (0 : ℝ)..1, F N x * g x) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x * g x)) := by
  have hEv : ∀ᶠ N in atTop, ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      ‖F N x * g x‖ ≤ (|f x| + 1) * |g x| := by
    filter_upwards [(Metric.tendstoUniformly_iff.1 hUnif) 1 zero_lt_one] with N hN
    refine Eventually.of_forall fun x _ ↦ ?_
    have hd := hN x; rw [Real.dist_eq, abs_sub_comm] at hd
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_sub_abs_le_abs_sub (F N x) (f x)])
      (abs_nonneg _)
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun N ↦ ((hF N).mul hg).aestronglyMeasurable) hEv
    (((hf.abs.add continuous_const).mul hg.abs).intervalIntegrable 0 1)
    (Eventually.of_forall fun x _ ↦ (hUnif.tendsto_at x).mul_const _)

private lemma exists_h2_hasDirichletZeroBC_of_summable_aux {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (dirichletHeatEigenval k * c k) ^ 2) :
    ∃ u : H2₀, HasDirichletZeroBC u ∧
      (∀ k : ℕ, unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k = c k) ∧
      (∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), h2Rep u ⟨x, hx⟩ =
        ∑' k : ℕ, c k * (Real.sqrt 2 * dirichletSineMode k x)) := by
  let B := unitIntervalSineHilbertBasis
  have hcMem : Memℓp c 2 := (memℓp_gen_iff (by norm_num)).2 <| by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using
      summable_sq_of_eigenval_sq hc
  have hgMem : Memℓp (fun k : ℕ ↦ -dirichletHeatEigenval k * c k) 2 :=
    (memℓp_gen_iff (by norm_num)).2 <| by
      simpa only [Real.norm_eq_abs, neg_mul, abs_neg, ENNReal.toReal_ofNat, Real.rpow_two,
        sq_abs] using hc
  let cL2 : L2₀ := B.repr.symm ⟨c, hcMem⟩
  let gL2 : L2₀ := B.repr.symm ⟨fun k ↦ -dirichletHeatEigenval k * c k, hgMem⟩
  let S : ℕ → ℝ → ℝ := fun N x ↦ ∑ k ∈ Finset.range N, c k * (Real.sqrt 2 * dirichletSineMode k x)
  let S' : ℕ → ℝ → ℝ := fun N x ↦ ∑ k ∈ Finset.range N,
    c k * (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * x))
  let S'' : ℕ → ℝ → ℝ := fun N x ↦ ∑ k ∈ Finset.range N,
    (-dirichletHeatEigenval k * c k) * (Real.sqrt 2 * dirichletSineMode k x)
  let uFun : ℝ → ℝ := fun x ↦ ∑' k : ℕ, c k * (Real.sqrt 2 * dirichletSineMode k x)
  let vFun : ℝ → ℝ := fun x ↦ ∑' k : ℕ,
    c k * (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * x))
  have hS_cont : ∀ N, Continuous (S N) := fun N ↦ continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_const.mul (continuous_dirichletSineMode k))
  have hS'_cont : ∀ N, Continuous (S' N) := fun N ↦ continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))
  have hS''_cont : ∀ N, Continuous (S'' N) := fun N ↦ continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_const.mul (continuous_dirichletSineMode k))
  have hUnifS : TendstoUniformly S uFun atTop := tendstoUniformly_sineSeries
    (summable_abs_of_eigenval_sq hc)
  have hUnifS' : TendstoUniformly S' vFun atTop := by
    refine tendstoUniformly_tsum_nat
      ((summable_pi_mul_abs_of_eigenval_sq hc).mul_left (Real.sqrt 2)) fun k x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 1) * Real.pi)]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (Real.abs_cos_le_one _)) (abs_nonneg (c k))).trans (le_of_eq (by ring))
  have huCont : Continuous uFun := hUnifS.continuous (Eventually.of_forall hS_cont).frequently
  have hvCont : Continuous vFun := hUnifS'.continuous (Eventually.of_forall hS'_cont).frequently
  have hS_deriv : ∀ N x, HasDerivAt (S N) (S' N x) x := fun N x ↦ by
    have hsum := HasDerivAt.sum (u := Finset.range N) fun k _ ↦ by
      have hsin : HasDerivAt (dirichletSineMode k)
          (((k : ℝ) + 1) * Real.pi * Real.cos (((k : ℝ) + 1) * Real.pi * x)) x := by
        rw [← deriv_dirichletSineMode]
        exact ((isDirichletTestFun_dirichletSineMode k).1.differentiable (by norm_num) x).hasDerivAt
      exact (hsin.const_mul (Real.sqrt 2)).const_mul (c k)
    convert hsum using 1
    · ext y; simp [S]
    · simp [S', mul_assoc]
  have hS'_deriv : ∀ N x, HasDerivAt (S' N) (S'' N x) x := fun N x ↦ by
    have hsum := HasDerivAt.sum (u := Finset.range N) fun k _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ ((k : ℝ) + 1) * Real.pi * y)
          (((k : ℝ) + 1) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (((k : ℝ) + 1) * Real.pi)
      have hcos := (Real.hasDerivAt_cos _).comp x hlin
      exact (hcos.const_mul (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi))).const_mul (c k)
    convert hsum using 1
    · ext y; simp [S']
    · simp only [S'', dirichletSineMode_apply, dirichletHeatEigenval_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hIBP_limit : ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      (∫ x : ℝ, lineDeriv ℝ φ x 1 • uFun x = -∫ x : ℝ, φ x • vFun x) ∧
      (∫ x : ℝ, lineDeriv ℝ φ x 1 • vFun x = -∫ x : ℝ, φ x • (gL2 : ℝ → ℝ) x) := by
    intro φ hφ _ htsupp
    have hφ0 : ∀ x ∉ Ioo (0 : ℝ) 1, φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (htsupp h))
    have hdφ0 : ∀ x ∉ Ioo (0 : ℝ) 1, deriv φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (htsupp (tsupport_deriv_subset h)))
    have hline : ∀ x : ℝ, lineDeriv ℝ φ x 1 = deriv φ x := fun x ↦ by
      simp [((hφ.differentiable (by simp) x).hasDerivAt.hasFDerivAt.hasLineDerivAt
        (1 : ℝ)).lineDeriv]
    have hL_eq : ∀ f : ℝ → ℝ, ∫ x : ℝ, lineDeriv ℝ φ x 1 • f x =
        ∫ x in (0 : ℝ)..1, f x * deriv φ x := fun f ↦ by
      rw [intervalIntegral_zero_one_eq_Ioo,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 1)]
      · exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
          rw [hline x, smul_eq_mul, mul_comm]
      · exact fun x hx ↦ by rw [hline x, hdφ0 x hx, zero_smul]
    have hR_eq : ∀ f : ℝ → ℝ, ∫ x : ℝ, φ x • f x = ∫ x in (0 : ℝ)..1, f x * φ x := fun f ↦ by
      rw [intervalIntegral_zero_one_eq_Ioo,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 1)]
      · exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [smul_eq_mul, mul_comm]
      · exact fun x hx ↦ by rw [hφ0 x hx, zero_smul]
    have hφ_deriv : ∀ x, HasDerivAt φ (deriv φ x) x :=
      fun x ↦ (hφ.differentiable (by simp) x).hasDerivAt
    have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hIBP1 : ∀ N : ℕ, ∫ x in (0 : ℝ)..1, S N x * deriv φ x =
        -∫ x in (0 : ℝ)..1, S' N x * φ x := fun N ↦ by
      simpa [hφ0 0 (by simp), hφ0 1 (by simp)] using
        intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun x _ ↦ hS_deriv N x) (fun x _ ↦ hφ_deriv x) ((hS'_cont N).intervalIntegrable 0 1)
          (hdφ_cont.intervalIntegrable 0 1)
    have hIBP2 : ∀ N : ℕ, ∫ x in (0 : ℝ)..1, S' N x * deriv φ x =
        -∫ x in (0 : ℝ)..1, S'' N x * φ x := fun N ↦ by
      simpa [hφ0 0 (by simp), hφ0 1 (by simp)] using
        intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun x _ ↦ hS'_deriv N x) (fun x _ ↦ hφ_deriv x) ((hS''_cont N).intervalIntegrable 0 1)
          (hdφ_cont.intervalIntegrable 0 1)
    let φL2 : L2₀ := (memLp_two_Ioo_of_continuousOn hφ.continuous.continuousOn).toLp φ
    have hφL2 : (φL2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ :=
      (memLp_two_Ioo_of_continuousOn hφ.continuous.continuousOn).coeFn_toLp
    have hLim2R : Tendsto (fun N ↦ ∫ x in (0 : ℝ)..1, S'' N x * φ x) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, (gL2 : ℝ → ℝ) x * φ x)) := by
      have hEqN : ∀ N : ℕ, ∫ x in (0 : ℝ)..1, S'' N x * φ x =
          ⟪∑ k ∈ Finset.range N, (-dirichletHeatEigenval k * c k) • B k, φL2⟫_ℝ := fun N ↦ by
        rw [inner_eq_intervalIntegral_zero_one]
        refine intervalIntegral_congr_ae_Ioo ?_
        filter_upwards [coeFn_sum_sineBasis (fun k ↦ -dirichletHeatEigenval k * c k) N,
          hφL2] with x h1 h2
        rw [h1, h2]
      have hEqG : ∫ x in (0 : ℝ)..1, (gL2 : ℝ → ℝ) x * φ x = ⟪gL2, φL2⟫_ℝ := by
        rw [inner_eq_intervalIntegral_zero_one]
        exact intervalIntegral_congr_ae_Ioo (hφL2.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hEqG]
      exact Tendsto.congr (fun N ↦ (hEqN N).symm)
        ((continuous_id.inner continuous_const).continuousAt.tendsto.comp
          (B.hasSum_repr_symm ⟨fun k ↦ -dirichletHeatEigenval k * c k, hgMem⟩).tendsto_sum_nat)
    refine ⟨?_, ?_⟩
    · rw [hL_eq, hR_eq]
      exact tendsto_nhds_unique
        (tendsto_intervalIntegral_mul_of_tendstoUniformly hUnifS hS_cont huCont hdφ_cont)
        (((tendsto_intervalIntegral_mul_of_tendstoUniformly hUnifS' hS'_cont hvCont
          hφ.continuous).neg).congr fun N ↦ (hIBP1 N).symm)
    · rw [hL_eq, hR_eq]
      exact tendsto_nhds_unique
        (tendsto_intervalIntegral_mul_of_tendstoUniformly hUnifS' hS'_cont hvCont hdφ_cont)
        ((hLim2R.neg).congr fun N ↦ (hIBP2 N).symm)
  have hd1 : HasWeakLineDerivOn volume Ω₀ uFun vFun 1 :=
    (hasWeakLineDerivOn_iff (huCont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hvCont.continuousOn.locallyIntegrableOn measurableSet_Ioo)).2 fun φ hφ hsupp htsupp ↦
      (hIBP_limit hφ hsupp htsupp).1
  have hg_intOn : IntegrableOn (gL2 : ℝ → ℝ) (Ω₀ : Set ℝ) volume :=
    (Lp.memLp gL2).integrable one_le_two
  have hd2 : HasWeakLineDerivOn volume Ω₀ vFun (gL2 : ℝ → ℝ) 1 :=
    (hasWeakLineDerivOn_iff (hvCont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      hg_intOn.locallyIntegrableOn).2 fun φ hφ hsupp htsupp ↦ (hIBP_limit hφ hsupp htsupp).2
  obtain ⟨u, hu0, _, _⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_two_Ioo_of_continuousOn huCont.continuousOn)
    (memLp_two_Ioo_of_continuousOn hvCont.continuousOn) (Lp.memLp gL2) hd1 hd2
  have huRep : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), h2Rep u ⟨x, hx⟩ = uFun x := fun x hx ↦
    h2Rep_eq_of_continuousOn u huCont.continuousOn hu0 ⟨x, hx⟩
  have huBC : HasDirichletZeroBC u := by
    rw [hasDirichletZeroBC_iff, huRep 0 (by norm_num), huRep 1 (by norm_num)]
    simp only [uFun, dirichletSineMode_zero, dirichletSineMode_one, mul_zero, tsum_zero, and_self]
  have huRepr : ∀ k : ℕ, B.repr (Wkp.value 2 u) k = c k := fun k ↦ by
    have hL : Tendsto (fun N ↦ ⟪B k, ∑ m ∈ Finset.range N, c m • B m⟫_ℝ) atTop (𝓝 (c k)) := by
      have h0 : ⟪B k, cL2⟫_ℝ = c k := by simpa [cL2] using (B.repr_apply_apply cL2 k).symm
      rw [← h0]; exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp
        (B.hasSum_repr_symm ⟨c, hcMem⟩).tendsto_sum_nat
    have hR : Tendsto (fun N ↦ ⟪B k, ∑ m ∈ Finset.range N, c m • B m⟫_ℝ) atTop
        (𝓝 (B.repr (Wkp.value 2 u) k)) := by
      have hEqN : ∀ N : ℕ, ⟪B k, ∑ m ∈ Finset.range N, c m • B m⟫_ℝ =
          ∫ x in (0 : ℝ)..1, S N x * (Real.sqrt 2 * dirichletSineMode k x) := fun N ↦ by
        rw [inner_eq_intervalIntegral_zero_one]
        refine intervalIntegral_congr_ae_Ioo ?_
        filter_upwards [coeFn_sum_sineBasis c N,
          coeFn_unitIntervalSineHilbertBasis k] with x h1 h2
        rw [h1, h2, mul_comm]
      rw [show B.repr (Wkp.value 2 u) k =
          ∫ x in (0 : ℝ)..1, uFun x * (Real.sqrt 2 * dirichletSineMode k x) by
        rw [unitIntervalSineHilbertBasis_repr_eq_intervalIntegral,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral_congr_ae_Ioo (hu0.mono fun x hx ↦ by dsimp only; rw [hx]; ring)]
      exact Tendsto.congr (fun N ↦ (hEqN N).symm) (tendsto_intervalIntegral_mul_of_tendstoUniformly
        hUnifS hS_cont huCont (continuous_const.mul (continuous_dirichletSineMode k)))
    exact tendsto_nhds_unique hR hL
  exact ⟨u, huBC, huRepr, huRep⟩

/-- Spectral reconstruction in $H^2(0, 1)$: any sequence `c : ℕ → ℝ` with
$\sum_{k=0}^\infty \mu_k^2 c_k^2 < \infty$ is the Dirichlet Fourier sine coefficient sequence of
a unique element `u : H2₀` satisfying `DirichletHeat.HasDirichletZeroBC u`. -/
theorem exists_h2_hasDirichletZeroBC_of_summable {c : ℕ → ℝ}
    (hc : Summable fun k : ℕ ↦ (dirichletHeatEigenval k * c k) ^ 2) :
    ∃ u : H2₀, HasDirichletZeroBC u ∧
      ∀ k : ℕ, unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k = c k :=
  let ⟨u, huBC, huRepr, _⟩ := exists_h2_hasDirichletZeroBC_of_summable_aux hc
  ⟨u, huBC, huRepr⟩

/-- For any $u \in H^2(0, 1)$ satisfying `DirichletHeat.HasDirichletZeroBC`, the Dirichlet sine
partial sums converge uniformly on $[0, 1]$ to `DirichletHeat.h2Rep u`. -/
theorem tendstoUniformlyOn_sinePartialSum_h2Rep_of_hasDirichletZeroBC {u : H2₀}
    (hu : HasDirichletZeroBC u) :
    TendstoUniformlyOn (fun N x ↦ ∑ k ∈ Finset.range N,
        unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k *
          (Real.sqrt 2 * dirichletSineMode k x))
      (fun x ↦ h2Rep u (projIcc 0 1 zero_le_one x)) atTop (Icc (0 : ℝ) 1) := by
  let c := fun k ↦ unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k
  have hc : Summable fun k : ℕ ↦ (dirichletHeatEigenval k * c k) ^ 2 :=
    ((hasSum_eigenval_sq_mul_repr_sq_of_hasDirichletZeroBC hu).summable).congr fun k ↦ by
      dsimp only [c]; ring
  obtain ⟨w, _, hwRepr, hwRep⟩ := exists_h2_hasDirichletZeroBC_of_summable_aux hc
  have hwu : w = u :=
    Wkp.ext 2 (unitIntervalSineHilbertBasis.repr.injective (lp.ext (funext hwRepr)))
  subst hwu
  exact (tendstoUniformly_sineSeries
    (summable_abs_of_eigenval_sq hc)).tendstoUniformlyOn.congr_right
    fun x hx ↦ by rw [projIcc_of_mem zero_le_one hx, hwRep x hx]

/-- Pointwise convergence on $[0, 1]$ of the Dirichlet sine partial sums of `u : H2₀` under
`DirichletHeat.HasDirichletZeroBC`. -/
theorem tendsto_sinePartialSum_h2Rep_of_hasDirichletZeroBC {u : H2₀}
    (hu : HasDirichletZeroBC u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k *
          (Real.sqrt 2 * dirichletSineMode k x))
      atTop (𝓝 (h2Rep u ⟨x, hx⟩)) := by
  simpa only [projIcc_of_mem zero_le_one hx] using
    (tendstoUniformlyOn_sinePartialSum_h2Rep_of_hasDirichletZeroBC hu).tendsto_at hx

private lemma exists_unitCoordH2 :
    ∃ xH2 : H2₀, (∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), h2Rep xH2 ⟨x, hx⟩ = x) ∧
      h2SecondDerivLp xH2 = 0 := by
  have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hdd : iteratedDeriv 2 (id : ℝ → ℝ) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const']
  obtain ⟨xH2, hx0, _, hx2⟩ := Wkp.exists_two_of_contDiffOn
    (contDiff_id.contDiffOn.of_le le_top) (memLp_two_Ioo_of_continuousOn continuous_id.continuousOn)
    (hd ▸ memLp_two_Ioo_of_continuousOn continuous_const.continuousOn)
    (hdd ▸ memLp_two_Ioo_of_continuousOn continuous_const.continuousOn)
  refine ⟨xH2, fun x hx ↦ h2Rep_eq_of_continuousOn xH2 continuous_id.continuousOn hx0 ⟨x, hx⟩, ?_⟩
  ext1
  filter_upwards [coeFn_h2SecondDerivLp xH2, hx2,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1))] with t ht1 ht2 ht3
  rw [ht1, ht2, hdd, ht3]; rfl

private lemma symmetricFourierCosCoeff_id_eq_zero (n : ℕ) :
    AddCircle.symmetricFourierCosCoeff 1 id n = 0 := by
  rw [AddCircle.symmetricFourierCosCoeff_def]; simp only [id_eq, one_div, inv_one, one_mul]
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x ↦ x * Real.cos ((n : ℝ) * Real.pi * x / 1))
  have heq : (∫ x in (-1 : ℝ)..1, (-x) * Real.cos ((n : ℝ) * Real.pi * (-x) / 1)) =
      -∫ x in (-1 : ℝ)..1, x * Real.cos ((n : ℝ) * Real.pi * x / 1) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [mul_neg, neg_div, Real.cos_neg]; ring
  simp only [neg_neg] at hneg; linarith

private lemma symmetricFourierSinCoeff_id_succ (k : ℕ) :
    AddCircle.symmetricFourierSinCoeff 1 id (k + 1) =
      2 * ∫ x in (0 : ℝ)..1, x * dirichletSineMode k x := by
  rw [AddCircle.symmetricFourierSinCoeff_def]; simp only [id_eq, one_div, inv_one, one_mul]
  let f : ℝ → ℝ := fun x ↦ x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / 1)
  have hf_int : IntervalIntegrable f volume (-1) 1 := (continuous_id.mul (Real.continuous_sin.comp
    ((continuous_const.mul continuous_id).div_const 1))).intervalIntegrable (-1) 1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (uIcc_subset_uIcc_left (by norm_num : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1)))
    (hf_int.mono_set (uIcc_subset_uIcc_right (by norm_num : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1)))
  have hneg : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    simp only [neg_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [f]; rw [mul_neg, neg_div, Real.sin_neg]; ring
  have hsame : ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, x * dirichletSineMode k x :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [f]; rw [div_one, Nat.cast_add, Nat.cast_one, dirichletSineMode_apply]
  rw [← hsplit, hneg, hsame]; ring

/-- Pointwise convergence on $[0, 1)$ of the Dirichlet sine partial sums of any `u : H2₀` with
homogeneous left endpoint `h2Rep u ⟨0, _⟩ = 0` (regardless of the right value `h2Rep u ⟨1, _⟩`). -/
theorem tendsto_sinePartialSum_h2Rep_of_left_zero {u : H2₀}
    (hu0 : h2Rep u ⟨0, by norm_num⟩ = 0) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k *
          (Real.sqrt 2 * dirichletSineMode k x))
      atTop (𝓝 (h2Rep u ⟨x, Ico_subset_Icc_self hx⟩)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | _
  · simp only [dirichletSineMode_zero, mul_zero, Finset.sum_const_zero]
    rw [hu0]; exact tendsto_const_nhds
  obtain ⟨xH2, hxRep, _⟩ := exists_unitCoordH2
  let c₁ : ℝ := h2Rep u ⟨1, by norm_num⟩
  let v : H2₀ := u - c₁ • xH2
  have hvBC : HasDirichletZeroBC v := by
    rw [hasDirichletZeroBC_iff, h2Rep_sub, sub_apply, sub_apply,
      h2Rep_smul, smul_apply, smul_apply, hu0, hxRep 0 (by norm_num),
      hxRep 1 (by norm_num)]
    exact ⟨by ring, by dsimp [c₁]; ring⟩
  have hSum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k * (Real.sqrt 2 * dirichletSineMode k x) =
      (∑ k ∈ Finset.range N, unitIntervalSineHilbertBasis.repr (Wkp.value 2 v) k *
        (Real.sqrt 2 * dirichletSineMode k x)) +
      c₁ * AddCircle.symmetricFourierPartialSum 1 id N x := fun N ↦ by
    have hv_val : Wkp.value 2 v = Wkp.value 2 u - c₁ • Wkp.value 2 xH2 := by
      dsimp only [v]
      rw [← Wkp.valueL_apply 2, map_sub, map_smul, Wkp.valueL_apply, Wkp.valueL_apply]
    have hx_fourier : ∑ k ∈ Finset.range N,
        unitIntervalSineHilbertBasis.repr (Wkp.value 2 xH2) k *
          (Real.sqrt 2 * dirichletSineMode k x) =
        AddCircle.symmetricFourierPartialSum 1 id N x := by
      rw [AddCircle.symmetricFourierPartialSum_def]; dsimp only
      rw [symmetricFourierCosCoeff_id_eq_zero, zero_div, zero_add]
      have hterm : ∀ k : ℕ, unitIntervalSineHilbertBasis.repr (Wkp.value 2 xH2) k *
            (Real.sqrt 2 * dirichletSineMode k x) =
          AddCircle.symmetricFourierCosCoeff 1 id (k + 1) *
              Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x / 1) +
            AddCircle.symmetricFourierSinCoeff 1 id (k + 1) *
              Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / 1) := fun k ↦ by
        rw [symmetricFourierCosCoeff_id_eq_zero, zero_mul, zero_add,
          symmetricFourierSinCoeff_id_succ, div_one, Nat.cast_add, Nat.cast_one,
          ← dirichletSineMode_apply, unitIntervalSineHilbertBasis_repr_eq_intervalIntegral]
        have hint : ∫ u in (0 : ℝ)..1, dirichletSineMode k u * Wkp.value 2 xH2 u =
            ∫ u in (0 : ℝ)..1, u * dirichletSineMode k u := by
          refine intervalIntegral_congr_ae_Ioo ?_
          filter_upwards [h2Rep_ae_eq_value xH2, ae_restrict_mem measurableSet_Ioo] with t ht hmem
          rw [← ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem),
            hxRep t (Ioo_subset_Icc_self hmem), mul_comm]
        rw [hint]
        calc Real.sqrt 2 * (∫ u in (0 : ℝ)..1, u * dirichletSineMode k u) *
              (Real.sqrt 2 * dirichletSineMode k x)
            = (Real.sqrt 2 * Real.sqrt 2) * (∫ u in (0 : ℝ)..1, u * dirichletSineMode k u) *
                dirichletSineMode k x := by ring
          _ = 2 * (∫ u in (0 : ℝ)..1, u * dirichletSineMode k u) * dirichletSineMode k x := by
              rw [Real.mul_self_sqrt (by norm_num)]
      simp_rw [hterm]
      rw [← Nat.Ico_zero_eq_range]
      have hIco : Finset.Icc 1 N = Finset.Ico (0 + 1) (N + 1) := by ext m; simp
      rw [hIco, ← Finset.sum_Ico_add (fun n ↦
          AddCircle.symmetricFourierCosCoeff 1 id n * Real.cos ((n : ℝ) * Real.pi * x / 1) +
          AddCircle.symmetricFourierSinCoeff 1 id n * Real.sin ((n : ℝ) * Real.pi * x / 1))
        0 N 1]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm k 1]
    rw [← hx_fourier, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlin : unitIntervalSineHilbertBasis.repr (Wkp.value 2 v) k =
        unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k -
          c₁ * unitIntervalSineHilbertBasis.repr (Wkp.value 2 xH2) k := by
      rw [hv_val, map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hlin]; ring
  have ht1 := tendsto_sinePartialSum_h2Rep_of_hasDirichletZeroBC hvBC (Ico_subset_Icc_self hx)
  have ht2 := AddCircle.tendsto_symmetricFourierPartialSum_id_of_mem_Ioo zero_lt_one
    (show x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, hx.2⟩)
  have hlim : h2Rep v ⟨x, Ico_subset_Icc_self hx⟩ + c₁ * x =
      h2Rep u ⟨x, Ico_subset_Icc_self hx⟩ := by
    rw [h2Rep_sub, sub_apply, h2Rep_smul, smul_apply, smul_eq_mul,
      hxRep x (Ico_subset_Icc_self hx)]; ring
  rw [← hlim]
  exact (ht1.add (ht2.const_mul c₁)).congr fun N ↦ (hSum_eq N).symm

/-- Every Dirichlet sine partial sum of any `L2₀` function vanishes identically at `x = 1`. -/
theorem sinePartialSum_at_one_eq_zero (f : L2₀) (N : ℕ) :
    (∑ k ∈ Finset.range N, unitIntervalSineHilbertBasis.repr f k *
      (Real.sqrt 2 * dirichletSineMode k 1)) = 0 := by
  simp only [dirichletSineMode_one, mul_zero, Finset.sum_const_zero]

/-- If `h2Rep u ⟨1, _⟩ ≠ 0`, the Dirichlet sine partial sums of `u` do not converge to
`h2Rep u ⟨1, _⟩` at `x = 1`. -/
theorem not_tendsto_sinePartialSum_at_one_of_ne_zero {u : H2₀}
    (hne : h2Rep u ⟨1, by norm_num⟩ ≠ 0) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k *
          (Real.sqrt 2 * dirichletSineMode k 1))
      atTop (𝓝 (h2Rep u ⟨1, by norm_num⟩)) := by
  intro ht; simp_rw [sinePartialSum_at_one_eq_zero] at ht
  exact hne (tendsto_nhds_unique (f := fun _ : ℕ ↦ (0 : ℝ)) tendsto_const_nhds ht).symm

end DirichletHeat

end
