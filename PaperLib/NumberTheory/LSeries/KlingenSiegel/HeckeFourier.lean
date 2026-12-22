/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Algebra.Module.ZLattice.ChangeOfVariables
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Hecke's One-Dimensional Analytic Kernel and Dominated Lattice Poisson Summation

This module provides the two Fourier-analytic pillars used in Hecke and Siegel's proof of the
Klingen–Siegel theorem:

1. The one-dimensional Hecke kernel
   `PaperLib.KlingenSiegel.heckeKernel m s η = ∫ v : ℝ, (v + i)^(-2m) (v² + 1)^(-s) e^{-2πiηv} dv`
   together with its zero-frequency vanishing estimate (`norm_heckeKernel_zero_le`), uniform
   exponential decay on `s ∈ [0, 1]` via Cauchy contour shifting (`norm_heckeKernel_le_exp`),
   limit as `s → 0⁺` (`tendsto_heckeKernel_zero`), exact value at `s = 0` via Fourier inversion
   (`heckeKernel_zero_eq`), and affine change-of-variables scaling (`fourier_shifted_heckeKernel`).
2. Dominated lattice Poisson summation (`tsum_eq_tsum_dual_fourier_of_dominated`) for continuous
   integrable functions on a finite-dimensional real inner product space with locally uniformly
   dominated lattice translates and summable dual Fourier transform.

All theorems in this file are proved directly under standard Lean axioms.

## References

* E. Hecke, *Theorie der Eisensteinschen Reihen höherer Stufe und ihre Anwendung auf
  Funktionentheorie und Arithmetik*, Abh. Math. Sem. Univ. Hamburg **5** (1927), 199–224.
  DOI: `10.1007/BF02952521`.
* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*,
  Nachr. Akad. Wiss. Göttingen, II. Math.-Phys. Kl. (1969), no. 10, 87–102;
  reprinted in *Gesammelte Abhandlungen*, Vol. IV, Springer, 1979, pp. 82–97.
  DOI: `10.1007/978-3-642-61867-3_7`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer, 1999, Chapter VII, §9. DOI: `10.1007/978-3-662-03983-0`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton Mathematical Series 32, Princeton University Press, 1971, Chapter VII, Corollary 2.6.
  ISBN: `978-0-691-08078-9`.
* Diksha Rani Bansal, Bibekananda Maji, *A Number Field Analogue of Ramanujan's identity for
  $ζ(2m+1)$*, arXiv:2407.03660 (2024) (source licensed under CC BY 4.0).
-/

open Complex Filter Function MeasureTheory Metric Module Set Submodule Topology UnitAddTorus
open scoped FourierTransform Interval Real RealInnerProductSpace

public section

namespace PaperLib.KlingenSiegel

/-! ### One-dimensional Hecke kernel -/

/-- The one-dimensional Hecke Fourier kernel
`K_{m, s}(η) = ∫ v : ℝ, (v + i)^(-2m) * (v^2 + 1)^(-s) * exp (-2πiηv) dv`. -/
noncomputable def heckeKernel (m : ℕ) (s η : ℝ) : ℂ :=
  ∫ v : ℝ, ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) * (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) *
    cexp (-(2 * π * I * (η : ℂ) * (v : ℂ)))

/-! #### Elementary norm and integrability estimates -/

private lemma norm_ofReal_add_I_sq (v : ℝ) : ‖(v : ℂ) + I‖ ^ 2 = v ^ 2 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma norm_ofReal_add_I (v : ℝ) : ‖(v : ℂ) + I‖ = Real.sqrt (v ^ 2 + 1) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_ofReal_add_I_sq]

private lemma ofReal_add_I_ne_zero (v : ℝ) : (v : ℂ) + I ≠ 0 := by
  intro h
  have := congr_arg Complex.im h
  simp at this

private lemma rpow_sq_add_one_neg_le_one (v : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (v ^ 2 + 1 : ℝ) ^ (-s) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ v ^ 2 + 1 := by nlinarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hs)

private lemma norm_add_I_zpow_neg_two_mul (v : ℝ) (m : ℕ) :
    ‖((v : ℂ) + I) ^ (-(2 * (m : ℤ)))‖ = (v ^ 2 + 1) ^ (-(m : ℤ)) := by
  rw [norm_zpow, zpow_neg, zpow_neg, zpow_natCast,
    show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_mul,
    norm_ofReal_add_I_sq]

private lemma norm_add_I_zpow_neg_two_mul_le_inv (v : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ‖((v : ℂ) + I) ^ (-(2 * (m : ℤ)))‖ ≤ (v ^ 2 + 1)⁻¹ := by
  rw [norm_add_I_zpow_neg_two_mul, zpow_neg, zpow_natCast]
  have h1 : (1 : ℝ) ≤ v ^ 2 + 1 := by nlinarith
  have hpow : (v ^ 2 + 1 : ℝ) ^ (1 : ℕ) ≤ (v ^ 2 + 1) ^ m :=
    pow_le_pow_right₀ h1 hm
  rw [pow_one] at hpow
  exact inv_anti₀ (by positivity) hpow

private lemma integrable_inv_sq_add_one : Integrable (fun v : ℝ ↦ (v ^ 2 + 1)⁻¹) := by
  have h := integrable_inv_one_add_sq
  refine h.congr (Eventually.of_forall fun v ↦ by ring_nf)

private lemma integral_inv_sq_add_one : ∫ v : ℝ, (v ^ 2 + 1)⁻¹ = π := by
  rw [show (fun v : ℝ ↦ (v ^ 2 + 1)⁻¹) = (fun v : ℝ ↦ (1 + v ^ 2)⁻¹) by ext v; ring_nf]
  exact integral_univ_inv_one_add_sq

private lemma norm_heckeIntegrand_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) (η v : ℝ) :
    ‖((v : ℂ) + I) ^ (-(2 * (m : ℤ))) * (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) *
      cexp (-(2 * π * I * (η : ℂ) * (v : ℂ)))‖ ≤ (v ^ 2 + 1)⁻¹ := by
  have hexp : ‖cexp (-(2 * π * I * (η : ℂ) * (v : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-(2 * π * I * (η : ℂ) * (v : ℂ))).re = 0 := by simp
    rw [hre, Real.exp_zero]
  rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    ‖((v : ℂ) + I) ^ (-(2 * (m : ℤ)))‖ * (v ^ 2 + 1) ^ (-s)
        ≤ (v ^ 2 + 1)⁻¹ * 1 := by
          gcongr
          · exact norm_add_I_zpow_neg_two_mul_le_inv v hm
          · exact rpow_sq_add_one_neg_le_one v hs
    _ = (v ^ 2 + 1)⁻¹ := mul_one _

private lemma integrable_heckeIntegrand {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) (η : ℝ) :
    Integrable (fun v : ℝ ↦ ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) *
      (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) * cexp (-(2 * π * I * (η : ℂ) * (v : ℂ)))) := by
  refine integrable_inv_sq_add_one.mono' ?_ (Eventually.of_forall (norm_heckeIntegrand_le hm hs η))
  have hcont : Continuous (fun v : ℝ ↦ ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) *
      (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) * cexp (-(2 * π * I * (η : ℂ) * (v : ℂ)))) := by
    refine Continuous.mul (Continuous.mul ?_ ?_) (by fun_prop)
    · exact Continuous.zpow₀ (by fun_prop) _ fun v ↦ Or.inl (ofReal_add_I_ne_zero v)
    · exact Complex.continuous_ofReal.comp
        (Continuous.rpow_const (by fun_prop) fun v ↦ Or.inl (by positivity))
  exact hcont.aestronglyMeasurable

/-! #### Zero-frequency estimate `|K_{m,s}(0)| ≤ 2πs` -/

private lemma hasDerivAt_ofReal_add_I_zpow (v : ℝ) (n : ℤ) :
    HasDerivAt (fun x : ℝ ↦ ((x : ℂ) + I) ^ n) ((n : ℂ) * ((v : ℂ) + I) ^ (n - 1)) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + I) (1 : ℂ) v := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).add_const I
  have h2 : HasDerivAt (fun z : ℂ ↦ z ^ n) ((n : ℂ) * ((v : ℂ) + I) ^ (n - 1)) ((v : ℂ) + I) :=
    hasDerivAt_zpow n ((v : ℂ) + I) (Or.inl (ofReal_add_I_ne_zero v))
  simpa [Function.comp_def] using (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v h1

private lemma hasDerivAt_sq_add_one_rpow (v s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (((x ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ))
      ((-2 * s * v * (v ^ 2 + 1) ^ (-s - 1) : ℝ) : ℂ) v := by
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).add_const (1 : ℝ)
  have hrpow : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1 : ℝ) ^ (-s))
      (2 * v * (-s) * (v ^ 2 + 1) ^ (-s - 1)) v :=
    hbase.rpow_const (Or.inl (by positivity))
  have hreal : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1 : ℝ) ^ (-s))
      (-2 * s * v * (v ^ 2 + 1) ^ (-s - 1)) v := by
    convert hrpow using 1
    ring
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hreal

/-- **Zero-frequency estimate**: for every `m ≥ 1` and `s ≥ 0`, `‖K_{m, s}(0)‖ ≤ 2πs`. -/
theorem norm_heckeKernel_zero_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    ‖heckeKernel m s 0‖ ≤ 2 * π * s := by
  let c : ℂ := ((1 - 2 * (m : ℤ) : ℤ) : ℂ)
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, Int.cast_eq_zero]
    omega
  let F : ℝ → ℂ := fun v ↦
    c⁻¹ * (((v : ℂ) + I) ^ (1 - 2 * (m : ℤ)) * (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ))
  let R : ℝ → ℂ := fun v ↦
    c⁻¹ * (((v : ℂ) + I) ^ (1 - 2 * (m : ℤ)) *
      ((-2 * s * v * (v ^ 2 + 1) ^ (-s - 1) : ℝ) : ℂ))
  let G : ℝ → ℂ := fun v ↦
    ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) * (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ)
  have hderiv : ∀ v : ℝ, HasDerivAt F (G v + R v) v := by
    intro v
    have hd1 := hasDerivAt_ofReal_add_I_zpow v (1 - 2 * (m : ℤ))
    have hd2 := hasDerivAt_sq_add_one_rpow v s
    have hprod := (hd1.mul hd2).const_mul c⁻¹
    convert hprod using 1
    have hexp : (1 - 2 * (m : ℤ)) - 1 = -(2 * (m : ℤ)) := by ring
    simp only [G, R, c, hexp]
    have hne : ((1 - 2 * (m : ℤ) : ℤ) : ℂ) ≠ 0 := hc_ne
    field_simp [hne]
  have hR_bound : ∀ v : ℝ, ‖R v‖ ≤ 2 * s * (v ^ 2 + 1)⁻¹ := by
    intro v
    have hc_ge : (1 : ℝ) ≤ ‖c‖ := by
      have hc_eq : ‖c‖ = |(1 - 2 * (m : ℝ) : ℝ)| := by
        have : c = ((1 - 2 * (m : ℝ) : ℝ) : ℂ) := by
          simp only [c]
          push_cast
          rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hc_eq]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hpow_le : ‖((v : ℂ) + I) ^ (1 - 2 * (m : ℤ))‖ ≤ (Real.sqrt (v ^ 2 + 1))⁻¹ := by
      rw [norm_zpow, norm_ofReal_add_I]
      have hsq_ge : (1 : ℝ) ≤ Real.sqrt (v ^ 2 + 1) := by
        rw [Real.one_le_sqrt]
        nlinarith
      have hexp_le : (1 - 2 * (m : ℤ)) ≤ -1 := by omega
      have h1 : (Real.sqrt (v ^ 2 + 1)) ^ (1 - 2 * (m : ℤ)) ≤ (Real.sqrt (v ^ 2 + 1)) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ hsq_ge hexp_le
      simpa using h1
    have hv_le : |v| ≤ Real.sqrt (v ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrpow_le : (v ^ 2 + 1 : ℝ) ^ (-s - 1) ≤ (v ^ 2 + 1)⁻¹ := by
      have h1 : (1 : ℝ) ≤ v ^ 2 + 1 := by nlinarith
      have h2 : (v ^ 2 + 1 : ℝ) ^ (-s - 1) ≤ (v ^ 2 + 1 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      simpa [Real.rpow_neg_one] using h2
    have hcinv : ‖c⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hc_ge
    have hsqrt_pos : 0 < Real.sqrt (v ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hRnorm : ‖R v‖ = ‖c⁻¹‖ * (‖((v : ℂ) + I) ^ (1 - 2 * (m : ℤ))‖ *
        (2 * s * |v| * (v ^ 2 + 1) ^ (-s - 1))) := by
      simp only [R, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg hs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ v ^ 2 + 1) (-s - 1))]
    rw [hRnorm]
    calc
      ‖c⁻¹‖ * (‖((v : ℂ) + I) ^ (1 - 2 * (m : ℤ))‖ * (2 * s * |v| * (v ^ 2 + 1) ^ (-s - 1)))
          ≤ 1 * ((Real.sqrt (v ^ 2 + 1))⁻¹ * (2 * s * Real.sqrt (v ^ 2 + 1) * (v ^ 2 + 1)⁻¹)) := by
            gcongr
      _ = 2 * s * (v ^ 2 + 1)⁻¹ := by
            field_simp [hsqrt_pos.ne']
  have hR_int : Integrable R := by
    refine (integrable_inv_sq_add_one.const_mul (2 * s)).mono' ?_ (Eventually.of_forall hR_bound)
    have hcont : Continuous R := by
      refine Continuous.mul continuous_const (Continuous.mul ?_ ?_)
      · exact Continuous.zpow₀ (by fun_prop) _ fun v ↦ Or.inl (ofReal_add_I_ne_zero v)
      · exact Complex.continuous_ofReal.comp
          ((by fun_prop : Continuous fun v : ℝ ↦ -2 * s * v).mul
            (Continuous.rpow_const (by fun_prop) fun v ↦ Or.inl (by positivity)))
    exact hcont.aestronglyMeasurable
  have hG_int : Integrable G := by
    simpa [G] using integrable_heckeIntegrand hm hs 0
  have hF_bound : ∀ v : ℝ, ‖F v‖ ≤ ‖c⁻¹‖ * (Real.sqrt (v ^ 2 + 1))⁻¹ := by
    intro v
    have hpow_le : ‖((v : ℂ) + I) ^ (1 - 2 * (m : ℤ))‖ ≤ (Real.sqrt (v ^ 2 + 1))⁻¹ := by
      rw [norm_zpow, norm_ofReal_add_I]
      have hsq_ge : (1 : ℝ) ≤ Real.sqrt (v ^ 2 + 1) := by
        rw [Real.one_le_sqrt]
        nlinarith
      simpa using zpow_le_zpow_right₀ hsq_ge (show (1 - 2 * (m : ℤ)) ≤ -1 by omega)
    simp only [F, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ v ^ 2 + 1) (-s))]
    calc
      ‖c⁻¹‖ * (‖((v : ℂ) + I) ^ (1 - 2 * (m : ℤ))‖ * (v ^ 2 + 1) ^ (-s))
          ≤ ‖c⁻¹‖ * ((Real.sqrt (v ^ 2 + 1))⁻¹ * 1) := by
            gcongr
            exact rpow_sq_add_one_neg_le_one v hs
      _ = ‖c⁻¹‖ * (Real.sqrt (v ^ 2 + 1))⁻¹ := by rw [mul_one]
  have hsqrt_top : Tendsto (fun v : ℝ ↦ ‖c⁻¹‖ * (Real.sqrt (v ^ 2 + 1))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ v ^ 2 + 1) atTop atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun v : ℝ ↦ Real.sqrt (v ^ 2 + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp h1
    simpa using (tendsto_inv_atTop_zero.comp h2).const_mul ‖c⁻¹‖
  have hsqrt_bot : Tendsto (fun v : ℝ ↦ ‖c⁻¹‖ * (Real.sqrt (v ^ 2 + 1))⁻¹) atBot (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ v ^ 2 + 1) atBot atTop := by
      have hneg : Tendsto (fun v : ℝ ↦ (-v) ^ 2 + 1) atBot atTop :=
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds).comp
          Filter.tendsto_neg_atBot_atTop
      simpa [neg_sq] using hneg
    have h2 : Tendsto (fun v : ℝ ↦ Real.sqrt (v ^ 2 + 1)) atBot atTop :=
      Real.tendsto_sqrt_atTop.comp h1
    simpa using (tendsto_inv_atTop_zero.comp h2).const_mul ‖c⁻¹‖
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm hF_bound hsqrt_top
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm hF_bound hsqrt_bot
  have hftc : ∫ v : ℝ, (G v + R v) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv (hG_int.add hR_int) hF_bot hF_top
  have hG_eq : ∫ v : ℝ, G v = -(∫ v : ℝ, R v) := by
    rw [integral_add hG_int hR_int] at hftc
    exact eq_neg_of_add_eq_zero_left hftc
  have hker0 : heckeKernel m s 0 = ∫ v : ℝ, G v := by
    simp [heckeKernel, G]
  rw [hker0, hG_eq, norm_neg]
  calc
    ‖∫ v : ℝ, R v‖ ≤ ∫ v : ℝ, ‖R v‖ := norm_integral_le_integral_norm R
    _ ≤ ∫ v : ℝ, 2 * s * (v ^ 2 + 1)⁻¹ :=
      integral_mono hR_int.norm (integrable_inv_sq_add_one.const_mul (2 * s)) hR_bound
    _ = 2 * s * ∫ v : ℝ, (v ^ 2 + 1)⁻¹ := integral_const_mul _ _
    _ = 2 * π * s := by rw [integral_inv_sq_add_one]; ring

/-! #### Uniform exponential decay via Cauchy contour shift -/

private noncomputable def heckeHol (m : ℕ) (s η : ℝ) (z : ℂ) : ℂ :=
  (z + I) ^ (-(2 * (m : ℤ))) * (z ^ 2 + 1) ^ ((-s : ℝ) : ℂ) *
    cexp (-(2 * π * I * (η : ℂ) * z))

private lemma heckeHol_ofReal (m : ℕ) (s η v : ℝ) :
    heckeHol m s η (v : ℂ) = ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) *
      (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) * cexp (-(2 * π * I * (η : ℂ) * (v : ℂ))) := by
  simp only [heckeHol]
  congr 2
  have hpos : (0 : ℝ) ≤ v ^ 2 + 1 := by positivity
  have hcast : ((v : ℂ) ^ 2 + 1) = ((v ^ 2 + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_cpow hpos (-s)]

private lemma strip_sq_add_one_re_ge {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    (3 : ℝ) / 4 ≤ (z ^ 2 + 1).re := by
  have him2 : z.im ^ 2 ≤ 1 / 4 := by
    have := sq_abs z.im
    nlinarith [abs_nonneg z.im]
  have hre : (z ^ 2 + 1).re = z.re ^ 2 - z.im ^ 2 + 1 := by
    simp [sq, Complex.mul_re]
  rw [hre]
  nlinarith

private lemma strip_add_I_im_ge {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ (z + I).im := by
  have h := (abs_le.mp hz).1
  simp only [Complex.add_im, Complex.I_im]
  linarith

private lemma differentiableAt_heckeHol_of_abs_im_le (m : ℕ) (s η : ℝ) {z : ℂ}
    (hz : |z.im| ≤ 1 / 2) : DifferentiableAt ℂ (heckeHol m s η) z := by
  have hne1 : z + I ≠ 0 := by
    intro h
    have h0 := congr_arg Complex.im h
    rw [Complex.zero_im] at h0
    linarith [strip_add_I_im_ge hz]
  have hslit : z ^ 2 + 1 ∈ Complex.slitPlane :=
    Or.inl (by linarith [strip_sq_add_one_re_ge hz])
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w + I) ^ (-(2 * (m : ℤ)))) z :=
    (differentiableAt_zpow.mpr (Or.inl hne1)).comp z
      (differentiableAt_id.add (differentiableAt_const I))
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (w ^ 2 + 1) ^ ((-s : ℝ) : ℂ)) z :=
    ((differentiableAt_id.pow 2).add (differentiableAt_const 1)).cpow_const hslit
  have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (-(2 * π * I * (η : ℂ) * w))) z := by
    fun_prop
  exact (hd1.mul hd2).mul hd3

private lemma norm_heckeHol_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (η : ℝ) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖heckeHol m s η z‖ ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (z.re ^ 2 + 1 / 4)⁻¹ * Real.exp (2 * π * η * z.im) := by
  have hre_ge : (3 : ℝ) / 4 ≤ (z ^ 2 + 1).re := strip_sq_add_one_re_ge hz
  have hnorm_sq1 : (3 : ℝ) / 4 ≤ ‖z ^ 2 + 1‖ :=
    hre_ge.trans (Complex.re_le_norm _)
  have hne_sq1 : z ^ 2 + 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm_sq1
    linarith
  have hcpow : ‖(z ^ 2 + 1) ^ ((-s : ℝ) : ℂ)‖ ≤ 4 / 3 := by
    rw [Complex.norm_cpow_of_ne_zero hne_sq1]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    calc
      ‖z ^ 2 + 1‖ ^ (-s) ≤ (3 / 4 : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_sq1 (neg_nonpos.mpr hs0)
      _ = (4 / 3 : ℝ) ^ s := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        norm_num
      _ ≤ (4 / 3 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 4 / 3 := Real.rpow_one _
  have him_ge : (1 : ℝ) / 2 ≤ (z + I).im := strip_add_I_im_ge hz
  have hnorm_zI_sq : z.re ^ 2 + 1 / 4 ≤ ‖z + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : (z + I).re = z.re := by simp
    rw [this]
    nlinarith
  have hzpow : ‖(z + I) ^ (-(2 * (m : ℤ)))‖ ≤ (4 : ℝ) ^ (m - 1) * (z.re ^ 2 + 1 / 4)⁻¹ := by
    rw [norm_zpow, zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, ← inv_pow, pow_mul]
    have hpos : (0 : ℝ) < z.re ^ 2 + 1 / 4 := by positivity
    have hinv_le : (‖z + I‖ ^ 2)⁻¹ ≤ (z.re ^ 2 + 1 / 4)⁻¹ :=
      inv_anti₀ hpos hnorm_zI_sq
    have hpow_le : ((‖z + I‖ ^ 2)⁻¹) ^ m ≤ ((z.re ^ 2 + 1 / 4)⁻¹) ^ m :=
      pow_le_pow_left₀ (by positivity) hinv_le m
    have hge14 : (1 : ℝ) / 4 ≤ z.re ^ 2 + 1 / 4 := by nlinarith
    have hinv_le4 : (z.re ^ 2 + 1 / 4)⁻¹ ≤ 4 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hge14
      norm_num at this
      exact this
    calc
      (‖z + I‖⁻¹ ^ 2) ^ m = ((‖z + I‖ ^ 2)⁻¹) ^ m := by rw [inv_pow]
      _ ≤ ((z.re ^ 2 + 1 / 4)⁻¹) ^ m := hpow_le
      _ = ((z.re ^ 2 + 1 / 4)⁻¹) ^ (m - 1) * (z.re ^ 2 + 1 / 4)⁻¹ := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      _ ≤ (4 : ℝ) ^ (m - 1) * (z.re ^ 2 + 1 / 4)⁻¹ := by
        gcongr
  have hexp : ‖cexp (-(2 * π * I * (η : ℂ) * z))‖ = Real.exp (2 * π * η * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  simp only [heckeHol, norm_mul, hexp]
  calc
    ‖(z + I) ^ (-(2 * (m : ℤ)))‖ * ‖(z ^ 2 + 1) ^ ((-s : ℝ) : ℂ)‖ * Real.exp (2 * π * η * z.im)
        ≤ ((4 : ℝ) ^ (m - 1) * (z.re ^ 2 + 1 / 4)⁻¹) * (4 / 3) * Real.exp (2 * π * η * z.im) := by
          gcongr
    _ = (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (z.re ^ 2 + 1 / 4)⁻¹ * Real.exp (2 * π * η * z.im) := by
          ring

private lemma integrable_inv_sq_add_quarter : Integrable (fun v : ℝ ↦ (v ^ 2 + 1 / 4)⁻¹) := by
  refine (integrable_inv_sq_add_one.const_mul 4).mono' (by fun_prop)
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (0 : ℝ) < v ^ 2 + 1 / 4 := by positivity
  have h2 : (0 : ℝ) < v ^ 2 + 1 := by positivity
  rw [show (4 : ℝ) * (v ^ 2 + 1)⁻¹ = 4 / (v ^ 2 + 1) by ring, inv_eq_one_div,
    div_le_div_iff₀ h1 h2]
  nlinarith

private lemma integral_inv_sq_add_quarter : ∫ v : ℝ, (v ^ 2 + 1 / 4)⁻¹ = 2 * π := by
  have h1 : (fun v : ℝ ↦ (v ^ 2 + 1 / 4)⁻¹) = fun v : ℝ ↦ 4 * ((2 * v) ^ 2 + 1)⁻¹ := by
    ext v
    have hne : (2 * v) ^ 2 + 1 ≠ 0 := by positivity
    have hne' : v ^ 2 + 1 / 4 ≠ 0 := by positivity
    field_simp [hne, hne']
    ring
  rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) (2 : ℝ),
    integral_inv_sq_add_one]
  norm_num
  ring

/-- **Uniform exponential decay**: for every `m ≥ 1`, `s ∈ [0, 1]`, and `η ∈ ℝ`,
`‖K_{m, s}(η)‖ ≤ (8π / 3) * 4^(m - 1) * exp (-π |η|)`. -/
theorem norm_heckeKernel_le_exp {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (η : ℝ) :
    ‖heckeKernel m s η‖ ≤ (8 * π / 3) * (4 : ℝ) ^ (m - 1) * Real.exp (-π * |η|) := by
  let w₀ : ℝ := if 0 ≤ η then -(1 / 2) else 1 / 2
  have hw₀_abs : |w₀| = 1 / 2 := by
    simp only [w₀]
    split_ifs <;> norm_num
  have hηw₀ : 2 * π * η * w₀ = -π * |η| := by
    simp only [w₀]
    split_ifs with hη
    · rw [abs_of_nonneg hη]
      ring
    · rw [abs_of_neg (lt_of_not_ge hη)]
      ring
  have hηy_nonpos : ∀ y ∈ [[(0 : ℝ), w₀]], 2 * π * η * y ≤ 0 := by
    intro y hy
    simp only [w₀] at hy
    split_ifs at hy with hη
    · rw [uIcc_of_ge (by norm_num : -(1 / 2 : ℝ) ≤ 0)] at hy
      have hy0 : y ≤ 0 := hy.2
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg Real.two_pi_pos.le hη) hy0
    · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
      have hy0 : 0 ≤ y := hy.1
      have hη' : η < 0 := lt_of_not_ge hη
      have hprod : 2 * π * η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hη'.le
      exact mul_nonpos_of_nonpos_of_nonneg hprod hy0
  have hy_abs : ∀ y ∈ [[(0 : ℝ), w₀]], |y| ≤ 1 / 2 := by
    intro y hy
    simp only [w₀] at hy
    split_ifs at hy
    · rw [uIcc_of_ge (by norm_num : -(1 / 2 : ℝ) ≤ 0)] at hy
      exact abs_le.mpr ⟨hy.1, by linarith [hy.2]⟩
    · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
      exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hshift_int : Integrable (fun v : ℝ ↦ heckeHol m s η ((v : ℂ) + (w₀ : ℂ) * I)) := by
    let C : ℝ := (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * Real.exp (-π * |η|)
    refine (integrable_inv_sq_add_quarter.const_mul C).mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · have hcont : Continuous (fun v : ℝ ↦ heckeHol m s η ((v : ℂ) + (w₀ : ℂ) * I)) := by
        rw [continuous_iff_continuousAt]
        intro v
        have hdiff := differentiableAt_heckeHol_of_abs_im_le m s η (z := (v : ℂ) + (w₀ : ℂ) * I)
          (by simp [hw₀_abs])
        exact ContinuousAt.comp (g := heckeHol m s η)
          (f := fun x : ℝ ↦ (x : ℂ) + (w₀ : ℂ) * I) hdiff.continuousAt (by fun_prop)
      exact hcont.aestronglyMeasurable
    · have hle := norm_heckeHol_le hm hs0 hs1 η (z := (v : ℂ) + (w₀ : ℂ) * I) (by simp [hw₀_abs])
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at hle
      rw [hηw₀] at hle
      exact hle.trans_eq (by simp only [C]; ring)
  have hreal_int : Integrable (fun v : ℝ ↦ heckeHol m s η (v : ℂ)) := by
    simpa [heckeHol_ofReal] using integrable_heckeIntegrand hm hs0 η
  have hrect : ∀ R : ℝ,
      (∫ x : ℝ in (-R)..R, heckeHol m s η (x : ℂ)) -
      (∫ x : ℝ in (-R)..R, heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I)) +
      I • (∫ y : ℝ in (0 : ℝ)..w₀, heckeHol m s η ((R : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in (0 : ℝ)..w₀, heckeHol m s η ((-R : ℝ) + (y : ℂ) * I)) = 0 := by
    intro R
    let z₁ : ℂ := (-R : ℝ)
    let z₂ : ℂ := (R : ℂ) + (w₀ : ℂ) * I
    have hdiff : DifferentiableOn ℂ (heckeHol m s η) ([[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]) := by
      intro z hz
      have hzim : z.im ∈ [[(0 : ℝ), w₀]] := by
        simpa [z₁, z₂] using hz.2
      exact (differentiableAt_heckeHol_of_abs_im_le m s η (hy_abs z.im hzim)).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (heckeHol m s η) z₁ z₂ hdiff
    simpa [z₁, z₂] using hcauchy
  have hbot_tend : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, heckeHol m s η (x : ℂ))
      atTop (𝓝 (∫ x : ℝ, heckeHol m s η (x : ℂ))) :=
    intervalIntegral_tendsto_integral hreal_int tendsto_neg_atTop_atBot tendsto_id
  have htop_tend : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R,
      heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I))
      atTop (𝓝 (∫ x : ℝ, heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hshift_int tendsto_neg_atTop_atBot tendsto_id
  have hside_tend : ∀ sign : ℝ, |sign| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..w₀,
        heckeHol m s η (((sign * R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    intro sign hsign
    have hbd : ∀ R : ℝ,
        ‖∫ y : ℝ in (0 : ℝ)..w₀, heckeHol m s η (((sign * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          ((4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (R ^ 2 + 1 / 4)⁻¹) * (1 / 2) := by
      intro R
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ ↦ heckeHol m s η (((sign * R : ℝ) : ℂ) + (y : ℂ) * I))
        (a := (0 : ℝ)) (b := w₀) (C := (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (R ^ 2 + 1 / 4)⁻¹)
        (fun y hy ↦ by
          have hy' : y ∈ [[(0 : ℝ), w₀]] := Set.uIoc_subset_uIcc hy
          have h1 := norm_heckeHol_le hm hs0 hs1 η
            (z := ((sign * R : ℝ) : ℂ) + (y : ℂ) * I) (by simpa using hy_abs y hy')
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add] at h1
          have hsq : (sign * R) ^ 2 = R ^ 2 := by
            rw [mul_pow, ← sq_abs sign, hsign]
            ring
          rw [hsq] at h1
          have hexp1 : Real.exp (2 * π * η * y) ≤ 1 := Real.exp_le_one_iff.mpr (hηy_nonpos y hy')
          calc
            ‖heckeHol m s η (((sign * R : ℝ) : ℂ) + (y : ℂ) * I)‖
                ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (R ^ 2 + 1 / 4)⁻¹ *
                    Real.exp (2 * π * η * y) := h1
            _ ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (R ^ 2 + 1 / 4)⁻¹ * 1 := by gcongr
            _ = (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (R ^ 2 + 1 / 4)⁻¹ := mul_one _)
      simpa [sub_zero, hw₀_abs] using hle
    have hzero : Tendsto (fun R : ℝ ↦
        ((4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * (R ^ 2 + 1 / 4)⁻¹) * (1 / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ R ^ 2 + 1 / 4) atTop atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
      have h2 := tendsto_inv_atTop_zero.comp h1
      simpa using ((h2.const_mul ((4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1))).mul_const (1 / 2 : ℝ))
    exact squeeze_zero_norm hbd hzero
  have hright_tend : Tendsto (fun R : ℝ ↦
      I • ∫ y : ℝ in (0 : ℝ)..w₀, heckeHol m s η ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    have h := (hside_tend 1 (by norm_num)).const_smul I
    simpa using h
  have hleft_tend : Tendsto (fun R : ℝ ↦
      I • ∫ y : ℝ in (0 : ℝ)..w₀, heckeHol m s η ((-R : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    have h := (hside_tend (-1) (by norm_num)).const_smul I
    simpa using h
  have hsum_tend : Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in (-R)..R, heckeHol m s η (x : ℂ)) -
      (∫ x : ℝ in (-R)..R, heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I)) +
      I • (∫ y : ℝ in (0 : ℝ)..w₀, heckeHol m s η ((R : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in (0 : ℝ)..w₀, heckeHol m s η ((-R : ℝ) + (y : ℂ) * I)))
      atTop (𝓝 ((∫ x : ℝ, heckeHol m s η (x : ℂ)) -
        (∫ x : ℝ, heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I)))) := by
    simpa using ((hbot_tend.sub htop_tend).add hright_tend).sub hleft_tend
  have hconst_tend : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  have heq0 : (∫ x : ℝ, heckeHol m s η (x : ℂ)) -
      (∫ x : ℝ, heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I)) = 0 :=
    tendsto_nhds_unique hsum_tend (hconst_tend.congr fun R ↦ (hrect R).symm)
  have heq : heckeKernel m s η = ∫ x : ℝ, heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I) := by
    have h1 : heckeKernel m s η = ∫ x : ℝ, heckeHol m s η (x : ℂ) := by
      simp [heckeKernel, heckeHol_ofReal]
    rw [h1]
    exact sub_eq_zero.mp heq0
  rw [heq]
  let C : ℝ := (4 / 3 : ℝ) * (4 : ℝ) ^ (m - 1) * Real.exp (-π * |η|)
  calc
    ‖∫ x : ℝ, heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I)‖
        ≤ ∫ x : ℝ, ‖heckeHol m s η ((x : ℂ) + (w₀ : ℂ) * I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, C * (x ^ 2 + 1 / 4)⁻¹ := by
          refine integral_mono hshift_int.norm (integrable_inv_sq_add_quarter.const_mul C)
            fun x ↦ ?_
          have hle := norm_heckeHol_le hm hs0 hs1 η (z := (x : ℂ) + (w₀ : ℂ) * I)
            (by simp [hw₀_abs])
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add] at hle
          rw [hηw₀] at hle
          exact hle.trans_eq (by simp only [C]; ring)
    _ = C * ∫ x : ℝ, (x ^ 2 + 1 / 4)⁻¹ := integral_const_mul _ _
    _ = (8 * π / 3) * (4 : ℝ) ^ (m - 1) * Real.exp (-π * |η|) := by
          rw [integral_inv_sq_add_quarter]
          simp only [C]
          ring

/-! #### Limit as `s → 0⁺` -/

/-- For every `m ≥ 1` and `η ∈ ℝ`, `K_{m, s}(η) → K_{m, 0}(η)` as `s → 0⁺`. -/
theorem tendsto_heckeKernel_zero {m : ℕ} (hm : 1 ≤ m) (η : ℝ) :
    Tendsto (fun s : ℝ ↦ heckeKernel m s η) (𝓝[≥] 0) (𝓝 (heckeKernel m 0 η)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v : ℝ ↦ (v ^ 2 + 1)⁻¹) ?_ ?_
    integrable_inv_sq_add_one ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (integrable_heckeIntegrand hm hs η).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall (norm_heckeIntegrand_le hm hs η)
  · refine Eventually.of_forall fun v ↦ ?_
    have hrpow : Tendsto (fun s : ℝ ↦ (v ^ 2 + 1 : ℝ) ^ (-s)) (𝓝[≥] 0)
        (𝓝 ((v ^ 2 + 1 : ℝ) ^ (-(0 : ℝ)))) := by
      have hc : Continuous (fun s : ℝ ↦ (v ^ 2 + 1 : ℝ) ^ (-s)) :=
        Continuous.rpow (continuous_const) continuous_neg (fun _ ↦ Or.inl (by positivity))
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun s : ℝ ↦ ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) *
        (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) * cexp (-(2 * π * I * (η : ℂ) * (v : ℂ))))
        (𝓝[≥] 0)
        (𝓝 (((v : ℂ) + I) ^ (-(2 * (m : ℤ))) * (((v ^ 2 + 1 : ℝ) ^ (-(0 : ℝ)) : ℝ) : ℂ) *
          cexp (-(2 * π * I * (η : ℂ) * (v : ℂ))))) :=
      (((Complex.continuous_ofReal.tendsto _).comp hrpow).const_mul _).mul_const _
    exact hmul

/-! #### Exact value at `s = 0` via Fourier inversion -/

private lemma integrableOn_pow_mul_cexp_Ioi (k : ℕ) {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * cexp (-α * (t : ℂ))) (Ioi 0) := by
  have hnorm : ∀ t ∈ Ioi (0 : ℝ),
      ‖(t : ℂ) ^ k * cexp (-α * (t : ℂ))‖ = t ^ k * Real.exp (-α.re * t) := by
    intro t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), Complex.norm_exp]
    simp [Complex.mul_re]
  have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-α.re * t)) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one hα
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_one]
  refine hint_real.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hnorm t ht).le)
  have hcont : Continuous fun t : ℝ ↦ (t : ℂ) ^ k * cexp (-α * (t : ℂ)) := by fun_prop
  exact hcont.aestronglyMeasurable

private lemma integral_Ioi_pow_mul_cexp (k : ℕ) {α : ℂ} (hα : 0 < α.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-α * (t : ℂ)) =
      (k.factorial : ℂ) / α ^ (k + 1) := by
  have hα_ne : α ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hα
    exact lt_irrefl 0 hα
  induction k with
  | zero =>
    let F : ℝ → ℂ := fun t ↦ (-α)⁻¹ * cexp (-α * (t : ℂ))
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (cexp (-α * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -α * (x : ℂ)) (-α) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-α)
      have h2 := (h1.cexp).const_mul (-α)⁻¹
      convert h2 using 1
      field_simp [hα_ne]
    have hcont : ContinuousWithinAt F (Ici 0) 0 := (by fun_prop : Continuous F).continuousWithinAt
    have htop : Tendsto F atTop (𝓝 0) := by
      have hnorm : ∀ t : ℝ, ‖F t‖ = ‖(-α)⁻¹‖ * Real.exp (-α.re * t) := by
        intro t
        simp [F, Complex.norm_exp, Complex.mul_re]
      have ht : Tendsto (fun t : ℝ ↦ ‖(-α)⁻¹‖ * Real.exp (-α.re * t)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ -α.re * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖(-α)⁻¹‖
      exact squeeze_zero_norm (fun t ↦ (hnorm t).le) ht
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
      (by simpa using integrableOn_pow_mul_cexp_Ioi 0 hα) htop
    have hF0 : F 0 = -α⁻¹ := by simp [F]
    rw [hF0, zero_sub, neg_neg] at hftc
    simpa [one_div] using hftc
  | succ k ih =>
    let F : ℝ → ℂ := fun t ↦ (-α)⁻¹ * ((t : ℂ) ^ (k + 1) * cexp (-α * (t : ℂ)))
    let G : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (k + 1) * cexp (-α * (t : ℂ))
    let H : ℝ → ℂ := fun t ↦ (-α)⁻¹ * ((k + 1 : ℂ) * (t : ℂ) ^ k * cexp (-α * (t : ℂ)))
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (G t + H t) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1)) ((k + 1 : ℂ) * (t : ℂ) ^ k) t := by
        simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal
      have hd2 : HasDerivAt (fun x : ℝ ↦ cexp (-α * (x : ℂ))) (-α * cexp (-α * (t : ℂ))) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -α * (x : ℂ)) (-α) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-α)
        simpa [mul_comm] using h1.cexp
      have hprod := (hd1.mul hd2).const_mul (-α)⁻¹
      convert hprod using 1
      simp only [G, H]
      field_simp [hα_ne]
      ring
    have hcont : ContinuousWithinAt F (Ici 0) 0 := (by fun_prop : Continuous F).continuousWithinAt
    have htop : Tendsto F atTop (𝓝 0) := by
      have hnorm : ∀ᶠ t : ℝ in atTop, ‖F t‖ = ‖(-α)⁻¹‖ * (t ^ (k + 1) * Real.exp (-α.re * t)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp [F, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
          Complex.norm_exp, Complex.mul_re]
      have ht : Tendsto (fun t : ℝ ↦ t ^ (k + 1) * Real.exp (-α.re * t)) atTop (𝓝 0) := by
        have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
        have hlin : Tendsto (fun t : ℝ ↦ α.re * t) atTop atTop :=
          Tendsto.const_mul_atTop hα tendsto_id
        have hcomp := (h0.comp hlin).const_mul ((α.re ^ (k + 1))⁻¹)
        have hEq : (fun t : ℝ ↦ (α.re ^ (k + 1))⁻¹ * ((α.re * t) ^ (k + 1) *
            Real.exp (-(α.re * t)))) = (fun t : ℝ ↦ t ^ (k + 1) * Real.exp (-α.re * t)) := by
          ext t
          rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hα.ne'), one_mul,
            neg_mul]
        simpa [hEq] using hcomp
      have ht' := ht.const_mul ‖(-α)⁻¹‖
      rw [mul_zero] at ht'
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (ht'.congr' (hnorm.mono fun _ h ↦ h.symm))
    have hG_int : IntegrableOn G (Ioi 0) := integrableOn_pow_mul_cexp_Ioi (k + 1) hα
    have hH_int : IntegrableOn H (Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ ((-α)⁻¹ * (k + 1 : ℂ)) *
          ((t : ℂ) ^ k * cexp (-α * (t : ℂ)))) (Ioi 0) :=
        (integrableOn_pow_mul_cexp_Ioi k hα).const_mul ((-α)⁻¹ * (k + 1 : ℂ))
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [H]
      ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hG_int.add hH_int) htop
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_add hG_int hH_int] at hftc
    have hG_eq : ∫ t in Ioi (0 : ℝ), G t = -(∫ t in Ioi (0 : ℝ), H t) :=
      eq_neg_of_add_eq_zero_left hftc
    have hH_val : ∫ t in Ioi (0 : ℝ), H t =
        (-α)⁻¹ * (k + 1 : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-α * (t : ℂ)) := by
      have : H = fun t : ℝ ↦ ((-α)⁻¹ * (k + 1 : ℂ)) * ((t : ℂ) ^ k * cexp (-α * (t : ℂ))) := by
        ext t
        simp only [H]
        ring
      rw [this, integral_const_mul]
    rw [hG_eq, hH_val, ih]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hα_ne]
    ring

/-- **Exact value of the Hecke kernel at `s = 0`**: for `m ≥ 1`,
`K_{m, 0}(η) = ((2πi)^(2m) / (2m - 1)!) * η^(2m - 1) * exp (-2πη)` for `η > 0`, and `0`
for `η ≤ 0`. -/
theorem heckeKernel_zero_eq {m : ℕ} (hm : 1 ≤ m) (η : ℝ) :
    heckeKernel m 0 η =
      if 0 < η then
        ((2 * π * I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) * (η : ℂ) ^ (2 * m - 1) *
          cexp (-(2 * π * (η : ℂ)))
      else 0 := by
  let C : ℂ := (2 * π * I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)
  let f : ℝ → ℂ := fun x ↦
    if 0 < x then C * (x : ℂ) ^ (2 * m - 1) * cexp (-(2 * π * (x : ℂ))) else 0
  have h2m1_pos : 0 < 2 * m - 1 := by omega
  have hf_cont : Continuous f := by
    let g : ℝ → ℂ := fun x ↦ C * (x : ℂ) ^ (2 * m - 1) * cexp (-(2 * π * (x : ℂ)))
    have hpiece : Continuous g := by fun_prop
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy 0 x with hx | rfl | hx
    · refine hpiece.continuousAt.congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      have hy' : 0 < y := hy
      simp [f, g, hy']
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hpiece.continuousAt (x := 0)) ε hε
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hzero : g 0 = 0 := by simp [g, zero_pow h2m1_pos.ne']
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0]
      by_cases hy0 : 0 < y
      · have hfy : f y = g y := by simp [f, g, hy0]
        rw [hfy, ← hzero]
        exact hball hy
      · have hfy : f y = 0 := by simp [f, hy0]
        rw [hfy, dist_self]
        exact hε
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      have hy' : ¬ 0 < y := not_lt.mpr (le_of_lt hy)
      simp [f, hy']
  have hf_int : Integrable f := by
    have h1 : IntegrableOn (fun t : ℝ ↦ C * ((t : ℂ) ^ (2 * m - 1) * cexp (-(2 * π : ℂ) * (t : ℂ))))
        (Ioi 0) :=
      (integrableOn_pow_mul_cexp_Ioi (2 * m - 1) (α := (2 * π : ℂ))
        (by simpa using Real.two_pi_pos)).const_mul C
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · have hmem : x ∈ Ioi (0 : ℝ) := hx
      simp only [Set.indicator_of_mem hmem, f, hx, ↓reduceIte]
      ring_nf
    · simp [f, hx]
  have hfourier_eval : ∀ (sign : ℝ) (v : ℝ),
      ∫ x : ℝ, cexp ((sign : ℂ) * (2 * π * I * (v : ℂ) * (x : ℂ))) * f x =
        ((sign : ℂ) * (v : ℂ) + I) ^ (-(2 * (m : ℤ))) := by
    intro sign v
    have hind : (fun x : ℝ ↦ cexp ((sign : ℂ) * (2 * π * I * (v : ℂ) * (x : ℂ))) * f x) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ C * ((x : ℂ) ^ (2 * m - 1) *
          cexp (-(2 * π * (1 - (sign : ℂ) * (v : ℂ) * I)) * (x : ℂ)))) := by
      ext x
      by_cases hx : 0 < x
      · have hmem : x ∈ Ioi (0 : ℝ) := hx
        simp only [Set.indicator_of_mem hmem, f, hx, ↓reduceIte]
        have hexp : cexp ((sign : ℂ) * (2 * π * I * (v : ℂ) * (x : ℂ))) *
            cexp (-(2 * π * (x : ℂ))) =
            cexp (-(2 * π * (1 - (sign : ℂ) * (v : ℂ) * I)) * (x : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        calc
          cexp ((sign : ℂ) * (2 * π * I * (v : ℂ) * (x : ℂ))) *
              (C * (x : ℂ) ^ (2 * m - 1) * cexp (-(2 * π * (x : ℂ))))
              = C * ((x : ℂ) ^ (2 * m - 1) *
                (cexp ((sign : ℂ) * (2 * π * I * (v : ℂ) * (x : ℂ))) *
                  cexp (-(2 * π * (x : ℂ))))) := by ring
          _ = C * ((x : ℂ) ^ (2 * m - 1) *
                cexp (-(2 * π * (1 - (sign : ℂ) * (v : ℂ) * I)) * (x : ℂ))) := by rw [hexp]
      · simp [f, hx]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul]
    let α : ℂ := 2 * π * (1 - (sign : ℂ) * (v : ℂ) * I)
    have hα : 0 < α.re := by
      have : α.re = 2 * π := by
        simp [α, Complex.mul_re, Complex.mul_im]
      rw [this]
      exact Real.two_pi_pos
    rw [integral_Ioi_pow_mul_cexp (2 * m - 1) hα]
    have hα_eq : α = -(2 * π * I) * ((sign : ℂ) * (v : ℂ) + I) := by
      simp only [α]
      ring_nf
      simp [I_sq]
      ring
    have hfac_ne : ((2 * m - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have hsub : (2 * m - 1) + 1 = 2 * m := Nat.sub_add_cancel (by omega)
    rw [hsub, hα_eq, mul_pow, neg_pow, show (-1 : ℂ) ^ (2 * m) = 1 by
      rw [pow_mul]; norm_num, one_mul, zpow_neg,
      show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    simp only [C]
    field_simp [hfac_ne, h2pi_ne]
  have hFf : ∀ v : ℝ, 𝓕 f v = (-(v : ℂ) + I) ^ (-(2 * (m : ℤ))) := by
    intro v
    rw [Real.fourier_eq]
    have h1 := hfourier_eval (-1) v
    simpa [Circle.smul_def, Real.fourierChar_apply, mul_comm, mul_left_comm, mul_assoc] using h1
  have hFif : ∀ v : ℝ, 𝓕⁻ f v = ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) := by
    intro v
    rw [Real.fourierInv_eq]
    have h1 := hfourier_eval 1 v
    simpa [Circle.smul_def, Real.fourierChar_apply, mul_comm, mul_left_comm, mul_assoc] using h1
  have hFf_int : Integrable (𝓕 f) := by
    have h1 : Integrable (fun v : ℝ ↦ ((v : ℂ) + I) ^ (-(2 * (m : ℤ)))) := by
      simpa using integrable_heckeIntegrand hm (s := 0) le_rfl 0
    have h2 := h1.comp_neg
    refine h2.congr (Eventually.of_forall fun v ↦ ?_)
    simp [hFf]
  have hinv := hf_cont.fourier_fourierInv_eq hf_int hFf_int
  have hval : 𝓕 (𝓕⁻ f) η = f η := congr_fun hinv η
  have hker : heckeKernel m 0 η = 𝓕 (𝓕⁻ f) η := by
    rw [Real.fourier_eq]
    simp only [heckeKernel, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [hFif v, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply,
      conj_trivial]
    push_cast
    rw [mul_comm]
    congr 2
    ring
  rw [hker, hval]

/-! #### Affine change of variables -/

/-- **Affine scaling of the Hecke kernel**: for all `m : ℕ`, `s a ξ : ℝ`, and `b ≠ 0`,
`∫ t, (a + t + bi)^(-2m) ((a + t)^2 + b^2)^(-s) e^{-2πiξt} dt =
  e^{2πiξa} |b|^{1 - 2m - 2s} K_{m, s}(ξ b)`. -/
theorem fourier_shifted_heckeKernel (m : ℕ) (s a : ℝ) {b : ℝ} (hb : b ≠ 0) (ξ : ℝ) :
    ∫ t : ℝ, ((a + t : ℂ) + (b : ℂ) * I) ^ (-(2 * (m : ℤ))) *
      ((((a + t) ^ 2 + b ^ 2 : ℝ) ^ (-s) : ℝ) : ℂ) *
      cexp (-(2 * π * I * (ξ : ℂ) * (t : ℂ))) =
      cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
        ((|b| ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) * heckeKernel m s (ξ * b) := by
  let g : ℝ → ℂ := fun t ↦
    ((a + t : ℂ) + (b : ℂ) * I) ^ (-(2 * (m : ℤ))) *
      ((((a + t) ^ 2 + b ^ 2 : ℝ) ^ (-s) : ℝ) : ℂ) *
      cexp (-(2 * π * I * (ξ : ℂ) * (t : ℂ)))
  have h1 : ∫ t : ℝ, g t = |b| • ∫ v : ℝ, g (b * v + -a) := by
    have htrans : ∫ t : ℝ, g t = ∫ u : ℝ, g (u + -a) :=
      (integral_add_right_eq_self g (-a)).symm
    have hmul := Measure.integral_comp_mul_left (fun u : ℝ ↦ g (u + -a)) b
    rw [abs_inv] at hmul
    have hne : |b| ≠ 0 := abs_ne_zero.mpr hb
    rw [htrans]
    calc
      ∫ u : ℝ, g (u + -a) = |b| • (|b|⁻¹ • ∫ u : ℝ, g (u + -a)) := by
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      _ = |b| • ∫ v : ℝ, g (b * v + -a) := by rw [← hmul]
  rw [show (∫ t : ℝ, ((a + t : ℂ) + (b : ℂ) * I) ^ (-(2 * (m : ℤ))) *
      ((((a + t) ^ 2 + b ^ 2 : ℝ) ^ (-s) : ℝ) : ℂ) *
      cexp (-(2 * π * I * (ξ : ℂ) * (t : ℂ)))) = ∫ t : ℝ, g t from rfl, h1]
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hpoint : ∀ v : ℝ, g (b * v + -a) =
      (cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
        ((|b| ^ (-2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)) *
      (((v : ℂ) + I) ^ (-(2 * (m : ℤ))) * (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) *
        cexp (-(2 * π * I * ((ξ * b : ℝ) : ℂ) * (v : ℂ)))) := by
    intro v
    have hlin : (a : ℂ) + ((b * v + -a : ℝ) : ℂ) + (b : ℂ) * I = (b : ℂ) * ((v : ℂ) + I) := by
      push_cast
      ring
    have hzpow : ((b : ℂ) * ((v : ℂ) + I)) ^ (-(2 * (m : ℤ))) =
        ((|b| ^ (-2 * (m : ℝ)) : ℝ) : ℂ) * ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) := by
      rw [mul_zpow]
      congr 1
      have hbm : (b : ℂ) ^ (-(2 * (m : ℤ))) = (((|b| ^ (-(2 * (m : ℤ))) : ℝ) : ℂ)) := by
        rw [zpow_neg, zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, zpow_natCast, pow_mul, pow_mul]
        have hsq : (b : ℂ) ^ 2 = ((|b| : ℝ) : ℂ) ^ 2 := by
          exact_mod_cast (sq_abs b).symm
        push_cast
        rw [hsq]
      rw [hbm]
      congr 1
      rw [← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    have hquad : ((a + (b * v + -a)) ^ 2 + b ^ 2 : ℝ) ^ (-s) =
        |b| ^ (-2 * s) * (v ^ 2 + 1) ^ (-s) := by
      have hq : (a + (b * v + -a)) ^ 2 + b ^ 2 = |b| ^ 2 * (v ^ 2 + 1) := by
        rw [sq_abs]
        ring
      rw [hq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast |b| 2,
        ← Real.rpow_mul hb_pos.le]
      congr 1
      ring_nf
    have hexp : cexp (-(2 * π * I * (ξ : ℂ) * ((b * v + -a : ℝ) : ℂ))) =
        cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
          cexp (-(2 * π * I * ((ξ * b : ℝ) : ℂ) * (v : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hrpow_add : (|b| ^ (-2 * (m : ℝ)) : ℝ) * |b| ^ (-2 * s) =
        |b| ^ (-2 * (m : ℝ) - 2 * s) := by
      rw [← Real.rpow_add hb_pos]
      congr 1
      ring
    simp only [g, hlin, hzpow, hquad, hexp]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    calc
      ((|b| ^ (-2 * (m : ℝ)) : ℝ) : ℂ) * ((v : ℂ) + I) ^ (-(2 * (m : ℤ))) *
          ((|b| ^ (-2 * s) : ℝ) : ℂ) * (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) *
          cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
          cexp (-(2 * π * I * (ξ : ℂ) * (b : ℂ) * (v : ℂ)))
          = cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
              ((((|b| ^ (-2 * (m : ℝ)) : ℝ) * |b| ^ (-2 * s)) : ℝ) : ℂ) *
              (((v : ℂ) + I) ^ (-(2 * (m : ℤ))) * (((v ^ 2 + 1 : ℝ) ^ (-s) : ℝ) : ℂ) *
                cexp (-(2 * π * I * (ξ : ℂ) * (b : ℂ) * (v : ℂ)))) := by
            push_cast
            ring
      _ = _ := by
            rw [hrpow_add]
  simp_rw [hpoint]
  rw [integral_const_mul, Complex.real_smul, ← mul_assoc]
  have hcombine : ((|b| : ℝ) : ℂ) * (cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
      ((|b| ^ (-2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)) =
      cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) * ((|b| ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) := by
    have hr : |b| * |b| ^ (-2 * (m : ℝ) - 2 * s) = |b| ^ (1 - 2 * (m : ℝ) - 2 * s) := by
      calc
        |b| * |b| ^ (-2 * (m : ℝ) - 2 * s)
            = |b| ^ (1 : ℝ) * |b| ^ (-2 * (m : ℝ) - 2 * s) := by rw [Real.rpow_one]
        _ = |b| ^ (1 + (-2 * (m : ℝ) - 2 * s)) := (Real.rpow_add hb_pos _ _).symm
        _ = |b| ^ (1 - 2 * (m : ℝ) - 2 * s) := by congr 1; ring
    calc
      ((|b| : ℝ) : ℂ) * (cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
          ((|b| ^ (-2 * (m : ℝ) - 2 * s) : ℝ) : ℂ))
          = cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
              (((|b| * |b| ^ (-2 * (m : ℝ) - 2 * s)) : ℝ) : ℂ) := by
            push_cast
            ring
      _ = cexp (2 * π * I * (ξ : ℂ) * (a : ℂ)) *
            ((|b| ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) := by rw [hr]
  rw [hcombine]
  rfl

/-! ### Dominated lattice Poisson summation -/

section DominatedPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Orthonormal

variable {ι : Type*} [Fintype ι] (o : OrthonormalBasis ι ℝ E)

private noncomputable def toTorus (x : E) : UnitAddTorus ι :=
  fun i ↦ (o.repr x i : UnitAddCircle)

private theorem toTorus_def (x : E) :
    toTorus o x = fun i ↦ (o.repr x i : UnitAddCircle) := rfl

private theorem toTorus_eq_toTorus_iff {x y : E} :
    toTorus o x = toTorus o y ↔ x - y ∈ span ℤ (range o.toBasis) := by
  rw [o.toBasis.mem_span_iff_repr_mem ℤ]
  simp [toTorus, funext_iff, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]

private theorem toTorus_add (x : E) (ℓ : span ℤ (range o.toBasis)) :
    toTorus o (x + ℓ) = toTorus o x :=
  (toTorus_eq_toTorus_iff o).2 (by rw [add_sub_cancel_left]; exact ℓ.property)

private theorem isQuotientMap_toTorus : Topology.IsQuotientMap (toTorus o) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.comp
    ((EuclideanSpace.equiv ι ℝ).toHomeomorph.isQuotientMap.comp o.repr.toHomeomorph.isQuotientMap)

private noncomputable def latticeEquiv : (ι → ℤ) ≃ₗ[ℤ] span ℤ (range o.toBasis) :=
  (o.toBasis.restrictScalars ℤ).equivFun.symm

private theorem repr_latticeEquiv (n : ι → ℤ) (i : ι) :
    o.repr (latticeEquiv o n : E) i = n i := by
  rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ, latticeEquiv,
    ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp

private theorem mFourier_toTorus (n : ι → ℤ) (x : E) :
    mFourier n (toTorus o x) = 𝐞 ⟪x, (latticeEquiv o n : E)⟫ := by
  have h : ⟪x, (latticeEquiv o n : E)⟫ = ∑ i, o.repr x i * n i := by
    rw [← o.sum_inner_mul_inner]
    simp only [real_inner_comm _ x, ← o.repr_apply_apply, repr_latticeEquiv]
  rw [h, toTorus_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem mFourier_neg_toTorus (n : ι → ℤ) (x : E) :
    mFourier (-n) (toTorus o x) = 𝐞 (-⟪x, (latticeEquiv o n : E)⟫) := by
  rw [mFourier_toTorus, map_neg, Submodule.coe_neg, inner_neg_right]

private theorem continuous_tsum_of_dominated {f : E → ℂ} (hf_cont : Continuous f)
    (hdom : ∀ R : ℝ, ∃ u : span ℤ (range o.toBasis) → ℝ, Summable u ∧
      ∀ ℓ : span ℤ (range o.toBasis), ∀ x ∈ closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ) :
    Continuous (fun x : E ↦ ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨u, hu, hle⟩ := hdom (‖x₀‖ + 1)
  have hcontOn : ContinuousOn (fun x : E ↦ ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ))
      (closedBall (0 : E) (‖x₀‖ + 1)) :=
    continuousOn_tsum (fun ℓ ↦ (hf_cont.comp (continuous_id.add continuous_const)).continuousOn)
      hu (fun ℓ x hx ↦ hle ℓ x hx)
  exact hcontOn.continuousAt (closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball]))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def coords : E ≃ᵐ (ι → ℝ) :=
  o.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm

omit [FiniteDimensional ℝ E] in
private theorem coords_apply (x : E) : coords o x = ⇑(o.repr x) := rfl

private theorem measurePreserving_coords : MeasurePreserving (coords o) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).comp
    o.measurePreserving_measurableEquiv

private theorem coords_preimage_ae_eq_fundamentalDomain :
    coords o ⁻¹' {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
      ZSpan.fundamentalDomain o.toBasis := by
  have hcube : {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
      univ.pi fun _ : ι ↦ Ico (0 : ℝ) 1 := by
    have := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
    simpa [Set.pi, volume_pi] using this
  have hset : coords o ⁻¹' (univ.pi fun _ : ι ↦ Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain o.toBasis := by
    ext x
    simp only [mem_preimage, mem_univ_pi, coords_apply, ZSpan.mem_fundamentalDomain,
      o.coe_toBasis_repr_apply]
  rw [← hset]
  exact (measurePreserving_coords o).quasiMeasurePreserving.preimage_ae_eq hcube

private theorem tsum_eq_tsum_fourier_span_orthonormalBasis_of_dominated {f : E → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hdom : ∀ R : ℝ, ∃ u : span ℤ (range o.toBasis) → ℝ, Summable u ∧
      ∀ ℓ : span ℤ (range o.toBasis), ∀ x ∈ closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ)
    (hdual : Summable (fun m : span ℤ (range o.toBasis) ↦ 𝓕 f m)) (v : E) :
    ∑' ℓ : span ℤ (range o), f (v + ℓ) =
      ∑' m : span ℤ (range o), 𝓕 f m * cexp (2 * π * I * ⟪v, (m : E)⟫) := by
  let Paux : C(E, ℂ) :=
    ⟨fun x ↦ ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ),
      continuous_tsum_of_dominated o hf_cont hdom⟩
  have hfac : Function.FactorsThrough Paux (toTorus o) := fun x y h ↦ by
    obtain ⟨ℓ₀, rfl⟩ : ∃ ℓ₀ : span ℤ (range o.toBasis), y + ℓ₀ = x :=
      ⟨⟨x - y, (toTorus_eq_toTorus_iff o).1 h⟩, add_sub_cancel _ _⟩
    simp only [Paux, ContinuousMap.coe_mk, add_assoc]
    exact (Equiv.addLeft ℓ₀).tsum_eq fun ℓ ↦ f (y + ℓ)
  let P : C(UnitAddTorus ι, ℂ) :=
    (isQuotientMap_toTorus o).lift (f := ⟨toTorus o, (isQuotientMap_toTorus o).continuous⟩)
      Paux hfac
  have hP_apply : ∀ x : E, P (toTorus o x) = ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) := fun x ↦
    DFunLike.congr_fun ((isQuotientMap_toTorus o).lift_comp
      (f := ⟨toTorus o, (isQuotientMap_toTorus o).continuous⟩) Paux hfac) x
  have hmFourierCoeff_eq : ∀ n : ι → ℤ, mFourierCoeff P n = 𝓕 f (latticeEquiv o n) := by
    intro n
    have hstep1 : mFourierCoeff P n =
        ∫ x in ZSpan.fundamentalDomain o.toBasis,
          mFourier (-n) (toTorus o x) * ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) := by
      rw [mFourierCoeff_eq_integral _ n 0,
        ← (measurePreserving_coords o).setIntegral_preimage_emb (coords o).measurableEmbedding,
        setIntegral_congr_set (coords_preimage_ae_eq_fundamentalDomain o)]
      refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
      change mFourier (-n) (toTorus o x) • P (toTorus o x) = _
      rw [smul_eq_mul, hP_apply]
    have hstep2 : ∫ x in ZSpan.fundamentalDomain o.toBasis,
          mFourier (-n) (toTorus o x) * ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) =
        ∑' ℓ : span ℤ (range o.toBasis),
          ∫ x in ZSpan.fundamentalDomain o.toBasis, mFourier (-n) (toTorus o x) * f (x + ℓ) := by
      set D := ZSpan.fundamentalDomain o.toBasis
      have hD := ZSpan.fundamentalDomain_isBounded o.toBasis
      have hχ : Continuous fun x ↦ mFourier (-n) (toTorus o x) :=
        (mFourier (-n)).continuous.comp (isQuotientMap_toTorus o).continuous
      obtain ⟨R, hR⟩ := hD.subset_closedBall 0
      obtain ⟨u, hu, hle⟩ := hdom R
      have hint (ℓ : span ℤ (range o.toBasis)) :
          Integrable (fun x ↦ mFourier (-n) (toTorus o x) * f (x + ℓ)) (volume.restrict D) :=
        ((hχ.mul (hf_cont.comp (continuous_add_const _))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set hR
      have hsum : Summable fun ℓ : span ℤ (range o.toBasis) ↦
          ∫ x in D, ‖mFourier (-n) (toTorus o x) * f (x + ℓ)‖ := by
        refine Summable.of_nonneg_of_le (fun ℓ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun ℓ ↦ ?_) (hu.mul_right (volume.real D))
        have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := D)
          (f := fun x ↦ ‖mFourier (-n) (toTorus o x) * f (x + ℓ)‖) (C := u ℓ) hD.measure_lt_top
          fun x hx ↦ by simpa [mFourier_neg_toTorus] using hle ℓ x (hR hx)
        rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at this
      simp_rw [← tsum_mul_left]
      exact (integral_tsum_of_summable_integral_norm hint hsum).symm
    have : VAddInvariantMeasure (span ℤ (range o.toBasis)) E volume :=
      inferInstanceAs (VAddInvariantMeasure (span ℤ (range o.toBasis)).toAddSubgroup E volume)
    rw [hstep1, hstep2, Real.fourier_eq,
      (ZSpan.isAddFundamentalDomain o.toBasis volume).integral_eq_tsum'' _
        ((Real.fourierIntegral_convergent_iff _).2 hf_int)]
    congr 1 with ℓ
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
    simp only [Submodule.vadd_def, vadd_eq_add, Circle.smul_def, smul_eq_mul, add_comm (ℓ : E) x]
    rw [← mFourier_neg_toTorus, toTorus_add]
  have hcoeff_sum : Summable (mFourierCoeff P) := by
    convert (latticeEquiv o).toEquiv.summable_iff.2 hdual using 1
    ext n
    exact hmFourierCoeff_eq n
  have h := hasSum_mFourier_series_apply_of_summable hcoeff_sum (toTorus o v)
  rw [hP_apply] at h
  rw [← o.coe_toBasis, ← h.tsum_eq, ← (latticeEquiv o).toEquiv.tsum_eq]
  congr 1 with n
  rw [LinearEquiv.coe_toEquiv, hmFourierCoeff_eq, mFourier_toTorus, smul_eq_mul,
    Real.fourierChar_apply]
  congr 2
  push_cast
  ring

end Orthonormal

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Dominated lattice Poisson summation**: for a full lattice `L` in a finite-dimensional real
inner product space `E` and a continuous integrable function `f : E → ℂ` whose lattice translates
are locally uniformly dominated by a summable sequence and whose dual Fourier transform is summable
on `L^∨`,
`∑' ℓ : L, f (v + ℓ) = (covolume L)⁻¹ * ∑' m : L^∨, 𝓕 f m * exp (2πi ⟪v, m⟫)`. -/
theorem tsum_eq_tsum_dual_fourier_of_dominated {f : E → ℂ} (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hdom : ∀ R : ℝ, ∃ u : L → ℝ, Summable u ∧
      ∀ ℓ : L, ∀ x ∈ closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ)
    (hdual : Summable (fun m : ZLattice.dual L ↦ 𝓕 f m)) (v : E) :
    ∑' ℓ : L, f (v + ℓ) = (ZLattice.covolume L : ℂ)⁻¹ *
      ∑' m : ZLattice.dual L, 𝓕 f m * cexp (2 * π * I * ⟪v, (m : E)⟫) := by
  let o := stdOrthonormalBasis ℝ E
  obtain ⟨A, hA, hAd, hdet⟩ := ZLattice.exists_comap_span_orthonormalBasis_eq L o
  let eL : span ℤ (Set.range o) ≃ L := A.toEquiv.subtypeEquiv fun μ ↦ by simp [← hA]
  let eD : ZLattice.dual L ≃ span ℤ (Set.range o) :=
    (ContinuousLinearEquiv.adjointEquiv A).toEquiv.subtypeEquiv fun m ↦ by
      simp only [← hAd, ZLattice.mem_comap, ContinuousLinearMap.coe_coe, LinearEquiv.coe_toEquiv,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.adjointEquiv_apply]
  let g : E → ℂ := f ∘ A
  have hg_cont : Continuous g := hf_cont.comp A.continuous
  have hg_int : Integrable g := by
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E))
      A.toLinearEquiv.isUnit_det'.ne_zero
    have hmeas : AEMeasurable A (volume : Measure E) := A.continuous.measurable.aemeasurable
    have hint_map : Integrable f (Measure.map A volume) := by
      have hmap' : Measure.map A (volume : Measure E) =
          ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det|⁻¹ • volume := by
        simpa [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] using hmap
      rw [hmap']
      exact hf_int.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hint_map.aestronglyMeasurable hmeas).mp hint_map
  have hg_dom : ∀ R : ℝ, ∃ u : span ℤ (range o.toBasis) → ℝ, Summable u ∧
      ∀ μ : span ℤ (range o.toBasis), ∀ x ∈ closedBall (0 : E) R, ‖g (x + μ)‖ ≤ u μ := by
    intro R
    obtain ⟨u, hu, hle⟩ := hdom (‖(A : E →L[ℝ] E)‖ * max R 0)
    refine ⟨fun μ ↦ u (eL ⟨μ.val, by simpa [o.coe_toBasis] using μ.property⟩), ?_, fun μ x hx ↦ ?_⟩
    · let eL' : span ℤ (range o.toBasis) ≃ L :=
        (Equiv.subtypeEquivRight (by simp [o.coe_toBasis])).trans eL
      exact eL'.summable_iff.mpr hu
    · have hxnorm : ‖A x‖ ≤ ‖(A : E →L[ℝ] E)‖ * max R 0 := by
        have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have h2 : ‖x‖ ≤ max R 0 := h1.trans (le_max_left R 0)
        exact ((A : E →L[ℝ] E).le_opNorm x).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have hmem : A x ∈ closedBall (0 : E) (‖(A : E →L[ℝ] E)‖ * max R 0) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hxnorm
      have hmap : g (x + μ) =
        f (A x + (eL ⟨μ.val, by simpa [o.coe_toBasis] using μ.property⟩ : E)) := by
        simp [g, eL, map_add]
      rw [hmap]
      exact hle _ (A x) hmem
  have hg_dual : Summable (fun n : span ℤ (range o.toBasis) ↦ 𝓕 g n) := by
    let eD' : ZLattice.dual L ≃ span ℤ (range o.toBasis) :=
      eD.trans (Equiv.subtypeEquivRight (by simp [o.coe_toBasis]))
    rw [← eD'.summable_iff]
    have hEq : ((fun n : span ℤ (range o.toBasis) ↦ 𝓕 g n) ∘ eD') =
        fun m : ZLattice.dual L ↦ (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 f m := by
      ext m
      have hm : (eD' m : E) = ContinuousLinearMap.adjoint (A : E →L[ℝ] E) m := by
        simp only [eD', eD, Equiv.trans_apply, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv,
          ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.adjointEquiv_apply]
        rfl
      change 𝓕 g (eD' m) = _
      rw [hm, ContinuousLinearEquiv.fourier_comp, ContinuousLinearEquiv.adjoint_symm_adjoint_apply,
        hdet, Complex.real_smul]
      simp
    rw [hEq]
    exact hdual.mul_left _
  calc
    ∑' ℓ : L, f (v + ℓ) = ∑' μ : span ℤ (Set.range o), g (A.symm v + μ) := by
          rw [← eL.tsum_eq]
          simp [g, eL]
    _ = ∑' m : ZLattice.dual L, 𝓕 g (eD m) *
          cexp (2 * π * I * ⟪A.symm v, (eD m : E)⟫) := by
          rw [tsum_eq_tsum_fourier_span_orthonormalBasis_of_dominated o hg_cont hg_int hg_dom
            hg_dual]
          exact (eD.tsum_eq fun n ↦ 𝓕 g n * cexp (2 * π * I * ⟪A.symm v, (n : E)⟫)).symm
    _ = ∑' m : ZLattice.dual L, (ZLattice.covolume L : ℂ)⁻¹ *
          (𝓕 f m * cexp (2 * π * I * ⟪v, (m : E)⟫)) := by
          congr 1 with m
          have hm : (eD m : E) = ContinuousLinearMap.adjoint (A : E →L[ℝ] E) m := by
            simp only [eD, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv,
              ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.adjointEquiv_apply]
          simp [g, hm, ContinuousLinearEquiv.fourier_comp,
            ContinuousLinearEquiv.adjoint_symm_adjoint_apply,
            ContinuousLinearMap.adjoint_inner_right, ← hdet, Complex.real_smul, mul_assoc]
    _ = _ := tsum_mul_left

end DominatedPoisson

end PaperLib.KlingenSiegel
