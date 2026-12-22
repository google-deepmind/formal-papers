module

public import PaperLib.Probability.GammaBetaThinning.AffineLaplacePGF
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Exponential-Affine Conditional Laplace--PGF for Observation-Driven Negative Binomial Chains

Exact complex probability generating functions, right-half-plane contraction maps, backward affine
iterates, and exact multi-step conditional Laplace--PGF identities for observation-driven Negative
Binomial count chains arising from Gamma--Beta thinning:

1. **Complex Negative Binomial PGF**: `integral_pow_negativeBinomialMeasure` and
   `integral_pow_negativeBinomialMeasure_div_add`.
2. **Exponential-affine step maps and right half-plane contraction**: `affineStepF`, `affineStepG`,
   right half-plane invariance (`affineStepF_re_nonneg`, `affineStepG_re_nonneg`), complex
   differentiability (`hasDerivAt_affineStepF`), uniform Lipschitz and rate-perturbation bounds
   (`norm_affineStepF_sub_le`, `norm_affineStepF_beta_sub_le`, `norm_affineStepF_step_dist_le`),
   eventual uniform contraction (`exists_contraction_affineStepF`), and `norm_exp_neg_sub_le`.
3. **Backward iterates and limiting coefficients**: `iteratedAffineU`, `iteratedAffineB`,
   `iteratedAffineA`, `limitAffineA`, `limitAffineB`, uniform polydisk bounds
   (`exists_bound_iteratedAffineU`, `exists_bound_limitAffineA`), and uniform convergence
   (`tendsto_uniform_iteratedAffine`).
4. **Negative Binomial kernel and exact conditional Laplace--PGF**: `negativeBinomialKernel`,
   `condExp_comp_of_hasCondDistrib`, `stronglyMeasurable_affineShape`, `ae_nonneg_affineShape`,
   `integrable_prod_pow_mul_exp`, `condExp_pow_mul_exp_succ`, `condExp_prod_pow_mul_exp`,
   `condExp_prod_pow`, and `condExp_prod_pow_natural`.

## Main declarations

- `ProbabilityTheory.integral_pow_negativeBinomialMeasure`,
  `ProbabilityTheory.integral_pow_negativeBinomialMeasure_div_add`.
- `ProbabilityTheory.affineStepF`, `ProbabilityTheory.affineStepG`,
  `ProbabilityTheory.affineStepF_re_nonneg`, `ProbabilityTheory.affineStepG_re_nonneg`,
  `ProbabilityTheory.hasDerivAt_affineStepF`, `ProbabilityTheory.norm_affineStepF_sub_le`,
  `ProbabilityTheory.norm_affineStepF_beta_sub_le`,
  `ProbabilityTheory.norm_affineStepF_step_dist_le`,
  `ProbabilityTheory.exists_contraction_affineStepF`, `ProbabilityTheory.norm_exp_neg_sub_le`.
- `ProbabilityTheory.iteratedAffineU`, `ProbabilityTheory.iteratedAffineB`,
  `ProbabilityTheory.iteratedAffineA`, `ProbabilityTheory.limitAffineA`,
  `ProbabilityTheory.limitAffineB`, `ProbabilityTheory.exists_bound_iteratedAffineU`,
  `ProbabilityTheory.exists_bound_limitAffineA`, `ProbabilityTheory.tendsto_uniform_iteratedAffine`.
- `ProbabilityTheory.negativeBinomialKernel`, `ProbabilityTheory.condExp_comp_of_hasCondDistrib`,
  `ProbabilityTheory.stronglyMeasurable_affineShape`, `ProbabilityTheory.ae_nonneg_affineShape`,
  `ProbabilityTheory.integrable_prod_pow_mul_exp`, `ProbabilityTheory.condExp_pow_mul_exp_succ`,
  `ProbabilityTheory.condExp_prod_pow_mul_exp`, `ProbabilityTheory.condExp_prod_pow`,
  `ProbabilityTheory.condExp_prod_pow_natural`.

## References

* Jae Youn Ahn, Himchan Jeong, Yang Lu, Mario V. Wüthrich, *A Classification of
  Observation-Driven State-Space Count Models for Panel Data*, arXiv:2308.16058 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Complex Negative Binomial PGF -/

section ComplexNBPGF

/-- Complex probability generating function of `NB(r, p)` on `‖w‖ ≤ 1` (`0 ≤ r`, `0 < p ≤ 1`). -/
theorem integral_pow_negativeBinomialMeasure {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ k : ℕ, w ^ k ∂TauCeti.Probability.negativeBinomialMeasure r p =
      Complex.exp (-(r : ℂ) * Complex.log ((1 - (1 - (p : ℂ)) * w) / (p : ℂ))) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [TauCeti.Probability.negativeBinomialMeasure_zero hp hp1, integral_dirac]
    simp
  · let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr_pos.le hp hp1
    rw [integral_countable (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun k => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw))]
    simp_rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr_pos.le hp hp1,
      Complex.real_smul]
    set q : ℂ := (1 - (p : ℂ)) * w
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hq_norm : ‖q‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg h1p]
      exact (mul_le_mul_of_nonneg_left hw h1p).trans_lt (by linarith)
    have hsum := (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := (r : ℂ))
      hq_norm).mul_right ((p ^ r : ℝ) : ℂ)
    have hw_re : 0 < (1 - q).re := by change 0 < 1 - q.re; linarith [Complex.re_le_norm q]
    have hvalue := TauCeti.one_div_cpow_mul_ofReal_rpow
      (fun h => (not_lt_of_ge hw_re.le) (Complex.arg_eq_pi_iff.mp h).1) hp.le r
    set u : ℂ := (1 - q) / (p : ℂ)
    have hu_re : 0 < u.re := by
      rw [show u = (1 - q) * ((p⁻¹ : ℝ) : ℂ) by dsimp [u]; rw [div_eq_mul_inv, Complex.ofReal_inv],
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hw_re (inv_pos.mpr hp)
    have hpow_eq : ((p : ℂ) / (1 - q)) ^ (r : ℂ) = Complex.exp (-(r : ℂ) * Complex.log u) := by
      have hu_arg : u.arg ≠ Real.pi := fun h =>
        (not_lt_of_ge hu_re.le) (Complex.arg_eq_pi_iff.mp h).1
      rw [show (p : ℂ) / (1 - q) = u⁻¹ by dsimp [u]; rw [inv_div],
        Complex.inv_cpow u (r : ℂ) hu_arg,
        Complex.cpow_def_of_ne_zero (fun h0 => by simp [h0] at hu_re), ← Complex.exp_neg]
      ring_nf
    rw [hpow_eq] at hvalue; rw [← hvalue, ← hsum.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le k]
    have hmc : ((Ring.multichoose r k : ℝ) : ℂ) = Ring.multichoose (r : ℂ) k :=
      Ring.map_multichoose Complex.ofRealHom r k
    dsimp [q]; rw [mul_pow]; push_cast; rw [hmc]; ring

/-- Complex probability generating function of `NB(r, qb / (qb + lam))` on `‖w‖ ≤ 1`. -/
theorem integral_pow_negativeBinomialMeasure_div_add {r qb lam : ℝ}
    (hr : 0 ≤ r) (hqb : 0 < qb) (hlam : 0 < lam) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ k : ℕ, w ^ k ∂TauCeti.Probability.negativeBinomialMeasure r (qb / (qb + lam)) =
      Complex.exp (-(r : ℂ) * Complex.log (1 + (lam : ℂ) * (1 - w) / (qb : ℂ))) := by
  rw [integral_pow_negativeBinomialMeasure hr (div_pos hqb (add_pos hqb hlam))
    ((div_le_one (add_pos hqb hlam)).mpr (by linarith)) hw]
  congr 2
  have hqb_ne : (qb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqb.ne'
  have hden_ne : (qb : ℂ) + (lam : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (add_pos hqb hlam).ne'
  push_cast; field_simp [hqb_ne, hden_ne]; ring_nf

end ComplexNBPGF

/-! ### 2. Exponential-Affine Step Maps and Right Half-Plane Contraction -/

section AffineStepMaps

/-- Exponential-affine shape update map
`Ψ_{β, z}(u) = p q (u + log (1 + λ (1 - z e^{-u}) / (q β)))`. -/
@[expose] def affineStepF (p q lam β : ℝ) (z u : ℂ) : ℂ :=
  ((p * q : ℝ) : ℂ) *
    (u + Complex.log (1 + (lam : ℂ) * (1 - z * Complex.exp (-u)) / ((q * β : ℝ) : ℂ)))

theorem affineStepF_def (p q lam β : ℝ) (z u : ℂ) :
    affineStepF p q lam β z u = ((p * q : ℝ) : ℂ) *
      (u + Complex.log (1 + (lam : ℂ) * (1 - z * Complex.exp (-u)) / ((q * β : ℝ) : ℂ))) := rfl

/-- Exponential-affine constant-term update map
`Φ_{β, z}(u) = ((1 - p) / p) β Ψ_{β, z}(u)`. -/
@[expose] def affineStepG (p q lam β : ℝ) (z u : ℂ) : ℂ :=
  (((1 - p) / p * β : ℝ) : ℂ) * affineStepF p q lam β z u

theorem affineStepG_def (p q lam β : ℝ) (z u : ℂ) :
    affineStepG p q lam β z u = (((1 - p) / p * β : ℝ) : ℂ) * affineStepF p q lam β z u := rfl

@[simp, grind =]
theorem affineStepF_one_zero (p q lam β : ℝ) : affineStepF p q lam β 1 0 = 0 := by
  simp [affineStepF_def]

@[simp, grind =]
theorem affineStepG_one_zero (p q lam β : ℝ) : affineStepG p q lam β 1 0 = 0 := by
  simp [affineStepG_def]

private def stepInnerArg (q lam β : ℝ) (z u : ℂ) : ℂ :=
  1 + (lam : ℂ) * (1 - z * Complex.exp (-u)) / ((q * β : ℝ) : ℂ)

private lemma one_le_re_stepInnerArg {q lam β : ℝ} (hq0 : 0 < q) (hlam : 0 < lam)
    (hβ : 0 < β) {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : 0 ≤ u.re) :
    1 ≤ (stepInnerArg q lam β z u).re := by
  let c : ℝ := lam / (q * β)
  have hc0 : 0 ≤ c := by positivity
  rw [show stepInnerArg q lam β z u = 1 + (c : ℂ) * (1 - z * Complex.exp (-u)) by
      dsimp [stepInnerArg, c]; push_cast; ring,
    Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
  have hnorm_prod : ‖z * Complex.exp (-u)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    exact (mul_le_mul hz (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  linarith [mul_nonneg hc0 (sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm_prod))]

/-- Right half-plane invariance of `affineStepF`. -/
theorem affineStepF_re_nonneg {p q lam β : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hlam : 0 < lam)
    (hβ : 0 < β) {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : 0 ≤ u.re) :
    0 ≤ (affineStepF p q lam β z u).re := by
  rw [affineStepF_def]
  change 0 ≤ (((p * q : ℝ) : ℂ) * (u + Complex.log (stepInnerArg q lam β z u))).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (mul_nonneg hp0 hq0.le) ?_
  set ζ : ℂ := stepInnerArg q lam β z u
  have h1re : 1 ≤ ζ.re := one_le_re_stepInnerArg hq0 hlam hβ hz hu
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith [h1re.trans (Complex.re_le_norm ζ)])
  rw [show (u + Complex.log ζ).re = Real.log ‖Complex.exp u * ζ‖ by
    rw [Complex.add_re, Complex.log_re, ← Real.log_exp u.re,
      ← Real.log_mul (Real.exp_pos u.re).ne' (norm_ne_zero_iff.mpr hζ_ne),
      ← Complex.norm_exp, ← norm_mul]]
  refine Real.log_nonneg ?_
  let c : ℝ := lam / (q * β)
  have hc0 : 0 ≤ c := by positivity
  have hexp_mul : Complex.exp u * ζ = ((1 + c : ℝ) : ℂ) * Complex.exp u - (c : ℂ) * z := by
    have hmul : Complex.exp u * (z * Complex.exp (-u)) = z := by
      rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [show ζ = 1 + (c : ℂ) * (1 - z * Complex.exp (-u)) by
          dsimp [ζ, stepInnerArg, c]; push_cast; ring,
      show Complex.exp u * (1 + (c : ℂ) * (1 - z * Complex.exp (-u))) =
        ((1 + c : ℝ) : ℂ) * Complex.exp u - (c : ℂ) * (Complex.exp u * (z * Complex.exp (-u))) by
        push_cast; ring, hmul]
  have hrev := norm_sub_norm_le (((1 + c : ℝ) : ℂ) * Complex.exp u) ((c : ℂ) * z)
  rw [← hexp_mul] at hrev
  have hterm1 : 1 + c ≤ ‖((1 + c : ℝ) : ℂ) * Complex.exp u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hu)
  have hterm2 : ‖(c : ℂ) * z‖ ≤ c := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]; exact mul_le_of_le_one_right hc0 hz
  linarith

/-- Right half-plane invariance of `affineStepG`. -/
theorem affineStepG_re_nonneg {p q lam β : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hlam : 0 < lam) (hβ : 0 < β) {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : 0 ≤ u.re) :
    0 ≤ (affineStepG p q lam β z u).re := by
  rw [affineStepG_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (by positivity) (affineStepF_re_nonneg hp0.le hq0 hlam hβ hz hu)

/-- Complex derivative of `u ↦ affineStepF p q lam β z u` on `{u : ℂ | 0 ≤ u.re}`. -/
theorem hasDerivAt_affineStepF {p q lam β : ℝ} (hq0 : 0 < q) (hlam : 0 < lam) (hβ : 0 < β)
    {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : 0 ≤ u.re) :
    HasDerivAt (affineStepF p q lam β z)
      (((p * q * (q * β + lam) : ℝ) : ℂ) /
        (((q * β + lam : ℝ) : ℂ) - (lam : ℂ) * z * Complex.exp (-u))) u := by
  have hqb_ne : ((q * β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hq0 hβ).ne'
  have hsub : HasDerivAt (fun w : ℂ => 1 - z * Complex.exp (-w)) (z * Complex.exp (-u)) u := by
    have h1 : HasDerivAt (fun w : ℂ => z * Complex.exp (-w)) (z * (Complex.exp (-u) * -1)) u :=
      ((hasDerivAt_id u).neg.cexp).const_mul z
    exact ((hasDerivAt_const u (1 : ℂ)).sub h1).congr_deriv (by ring)
  have hzeta : HasDerivAt (stepInnerArg q lam β z)
      ((lam : ℂ) * (z * Complex.exp (-u)) / ((q * β : ℝ) : ℂ)) u :=
    (((hasDerivAt_const u (1 : ℂ)).add
      ((hsub.const_mul (lam : ℂ)).div_const ((q * β : ℝ) : ℂ))).congr_deriv
      (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [stepInnerArg])
  have h1re : 1 ≤ (stepInnerArg q lam β z u).re := one_le_re_stepInnerArg hq0 hlam hβ hz hu
  have hlog := hzeta.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (one_pos.trans_le h1re)))
  have hzeta_ne : stepInnerArg q lam β z u ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at h1re; linarith
  have hden_eq : ((q * β : ℝ) : ℂ) * stepInnerArg q lam β z u =
      ((q * β + lam : ℝ) : ℂ) - (lam : ℂ) * z * Complex.exp (-u) := by
    dsimp [stepInnerArg]; field_simp [hqb_ne]; push_cast; ring
  refine (((hasDerivAt_id u).add hlog).const_mul ((p * q : ℝ) : ℂ)).congr_deriv ?_
  calc ((p * q : ℝ) : ℂ) * (1 + ((lam : ℂ) * (z * Complex.exp (-u)) / ((q * β : ℝ) : ℂ)) /
        stepInnerArg q lam β z u)
      = ((p * q : ℝ) : ℂ) * ((((q * β : ℝ) : ℂ) * stepInnerArg q lam β z u +
          (lam : ℂ) * (z * Complex.exp (-u))) /
          (((q * β : ℝ) : ℂ) * stepInnerArg q lam β z u)) := by
        congr 1; field_simp [hqb_ne, hzeta_ne]
    _ = _ := by rw [hden_eq]; push_cast; ring

/-- Uniform Lipschitz estimate for `affineStepF p q lam β z` on `{u : ℂ | 0 ≤ u.re}`. -/
theorem norm_affineStepF_sub_le {p q lam β : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hlam : 0 < lam)
    (hβ : 0 < β) {z u₁ u₂ : ℂ} (hz : ‖z‖ ≤ 1) (hu₁ : 0 ≤ u₁.re) (hu₂ : 0 ≤ u₂.re) :
    ‖affineStepF p q lam β z u₁ - affineStepF p q lam β z u₂‖ ≤
      p * (q + lam / β) * ‖u₁ - u₂‖ := by
  let S : Set ℂ := {u : ℂ | 0 ≤ u.re}
  have hS_conv : Convex ℝ S := (convex_Ici (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hbound : ∀ u ∈ S, ‖deriv (affineStepF p q lam β z) u‖ ≤ p * (q + lam / β) := fun u hu => by
    rw [(hasDerivAt_affineStepF hq0 hlam hβ hz hu).deriv, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hden_ge : q * β ≤ ‖((q * β + lam : ℝ) : ℂ) - (lam : ℂ) * z * Complex.exp (-u)‖ := by
      have hrev := norm_sub_norm_le ((q * β + lam : ℝ) : ℂ) ((lam : ℂ) * z * Complex.exp (-u))
      have h1 : ‖((q * β + lam : ℝ) : ℂ)‖ = q * β + lam := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖(lam : ℂ) * z * Complex.exp (-u)‖ ≤ lam := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le,
          Complex.norm_exp, Complex.neg_re]
        calc lam * ‖z‖ * Real.exp (-u.re) ≤ lam * 1 * Real.exp 0 := by
              gcongr; exact neg_nonpos.mpr hu
          _ = lam := by simp
      linarith
    calc p * q * (q * β + lam) / ‖((q * β + lam : ℝ) : ℂ) - (lam : ℂ) * z * Complex.exp (-u)‖
        ≤ p * q * (q * β + lam) / (q * β) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hq0 hβ) hden_ge
      _ = p * (q + lam / β) := by field_simp [hq0.ne', hβ.ne']
  exact hS_conv.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hasDerivAt_affineStepF hq0 hlam hβ hz hu).differentiableAt) hbound hu₂ hu₁

/-- Uniform perturbation bound in `β` for `affineStepF` on `{u : ℂ | 0 ≤ u.re}` and `‖z‖ ≤ 1`. -/
theorem norm_affineStepF_beta_sub_le {p q lam β₁ β₂ : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q)
    (hlam : 0 < lam) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {z u : ℂ} (hz : ‖z‖ ≤ 1)
    (hu : 0 ≤ u.re) :
    ‖affineStepF p q lam β₁ z u - affineStepF p q lam β₂ z u‖ ≤
      2 * p * lam * |β₁⁻¹ - β₂⁻¹| := by
  let S₁ : Set ℂ := {w : ℂ | 1 ≤ w.re}
  have hS₁_conv : Convex ℝ S₁ := (convex_Ici (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hlog_lip :
      ‖Complex.log (stepInnerArg q lam β₁ z u) - Complex.log (stepInnerArg q lam β₂ z u)‖ ≤
        1 * ‖stepInnerArg q lam β₁ z u - stepInnerArg q lam β₂ z u‖ :=
    hS₁_conv.norm_image_sub_le_of_norm_deriv_le (f := Complex.log) (C := 1)
      (fun w hw => Complex.differentiableAt_log
        (Complex.mem_slitPlane_iff.mpr (Or.inl (one_pos.trans_le hw))))
      (fun w hw => by
        have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (one_pos.trans_le hw))
        rw [(Complex.hasDerivAt_log hslit).deriv, norm_inv]
        exact inv_le_one_of_one_le₀ (hw.trans (Complex.re_le_norm w)))
      (one_le_re_stepInnerArg hq0 hlam hβ₂ hz hu) (one_le_re_stepInnerArg hq0 hlam hβ₁ hz hu)
  rw [one_mul] at hlog_lip
  have hzeta_diff : stepInnerArg q lam β₁ z u - stepInnerArg q lam β₂ z u =
      ((lam / q * (β₁⁻¹ - β₂⁻¹) : ℝ) : ℂ) * (1 - z * Complex.exp (-u)) := by
    dsimp [stepInnerArg]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hq0.ne',
      Complex.ofReal_ne_zero.mpr hβ₁.ne', Complex.ofReal_ne_zero.mpr hβ₂.ne']; ring
  have h1z_norm : ‖1 - z * Complex.exp (-u)‖ ≤ 2 := by
    refine (norm_sub_le (1 : ℂ) _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_exp, Complex.neg_re]
    linarith [(mul_le_mul hz (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)]
  rw [show affineStepF p q lam β₁ z u - affineStepF p q lam β₂ z u = ((p * q : ℝ) : ℂ) *
      (Complex.log (stepInnerArg q lam β₁ z u) - Complex.log (stepInnerArg q lam β₂ z u)) by
      simp only [affineStepF_def, stepInnerArg]; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hp0 hq0.le)]
  calc p * q * ‖Complex.log (stepInnerArg q lam β₁ z u) - Complex.log (stepInnerArg q lam β₂ z u)‖
      ≤ p * q * ‖stepInnerArg q lam β₁ z u - stepInnerArg q lam β₂ z u‖ :=
        mul_le_mul_of_nonneg_left hlog_lip (mul_nonneg hp0 hq0.le)
    _ = p * q * (lam / q * |β₁⁻¹ - β₂⁻¹| * ‖1 - z * Complex.exp (-u)‖) := by
        rw [hzeta_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos hlam hq0)]
    _ ≤ p * q * (lam / q * |β₁⁻¹ - β₂⁻¹| * 2) := by gcongr
    _ = 2 * p * lam * |β₁⁻¹ - β₂⁻¹| := by field_simp [hq0.ne']

/-- Eventual uniform contraction of `affineStepF p q lam (β n) z` on `{u | 0 ≤ u.re}`. -/
theorem exists_contraction_affineStepF {p q lam : ℝ} {β : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    (hβ0 : 0 < β 0) (hβ : ∀ n, β (n + 1) = q * β n + lam) :
    ∃ pTilde : ℝ, p < pTilde ∧ pTilde < 1 ∧ ∃ t₀ : ℕ, ∀ n ≥ t₀,
      ∀ {z u₁ u₂ : ℂ}, ‖z‖ ≤ 1 → 0 ≤ u₁.re → 0 ≤ u₂.re →
        ‖affineStepF p q lam (β n) z u₁ - affineStepF p q lam (β n) z u₂‖ ≤
          pTilde * ‖u₁ - u₂‖ := by
  refine ⟨(1 + p) / 2, by linarith, by linarith, ?_⟩
  have hκ_lim : Tendsto (fun n => p * (q + lam / β n)) atTop (𝓝 p) := by
    have h1 := (tendsto_const_nhds (x := p)).mul ((tendsto_const_nhds (x := q)).add
      ((tendsto_const_nhds (x := lam)).div (tendsto_linear_decay_add hq0.le hq1 hβ)
        (div_pos hlam (sub_pos.mpr hq1)).ne'))
    have h2 : p * (q + lam / (lam / (1 - q))) = p := by
      field_simp [hlam.ne', (sub_pos.mpr hq1).ne']; ring
    rwa [h2] at h1
  obtain ⟨t₀, ht₀⟩ :=
    (hκ_lim.eventually (gt_mem_nhds (by linarith : p < (1 + p) / 2))).exists_forall_of_atTop
  exact ⟨t₀, fun n hn {z u₁ u₂} hz hu₁ hu₂ =>
    (norm_affineStepF_sub_le hp0.le hq0 hlam
      (pos_of_linear_decay_add hq0.le hq1 hβ0 hlam hβ n) hz hu₁ hu₂).trans
      (mul_le_mul_of_nonneg_right (ht₀ n hn).le (norm_nonneg _))⟩

/-- `u ↦ exp (-u)` is `1`-Lipschitz on the closed right half-plane `{u : ℂ | 0 ≤ u.re}`. -/
theorem norm_exp_neg_sub_le {u₁ u₂ : ℂ} (hu₁ : 0 ≤ u₁.re) (hu₂ : 0 ≤ u₂.re) :
    ‖Complex.exp (-u₁) - Complex.exp (-u₂)‖ ≤ ‖u₁ - u₂‖ := by
  let S : Set ℂ := {u : ℂ | 0 ≤ u.re}
  have hS_conv : Convex ℝ S := (convex_Ici (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hlip := hS_conv.norm_image_sub_le_of_norm_deriv_le (f := fun w : ℂ => Complex.exp (-w))
    (C := 1) (fun u _ => ((hasDerivAt_id u).neg.cexp).differentiableAt)
    (fun u hu => by
      have hd : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.cexp
      rw [hd.deriv, norm_neg, Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
    hu₂ hu₁
  rwa [one_mul] at hlip

end AffineStepMaps

/-! ### 3. Backward Iterates and Limiting Coefficients -/

section BackwardIterates

/-- Backward-iterated shape coefficient `u_{t, k}^{(0)}(z, u)` along rate sequence `β`. -/
@[expose] def iteratedAffineU (p q lam : ℝ) (β : ℕ → ℝ) (t : ℕ) : (k : ℕ) → (Fin k → ℂ) → ℂ → ℂ
  | 0, _, u => u
  | k + 1, z, u =>
      affineStepF p q lam (β t) (z 0) (iteratedAffineU p q lam β (t + 1) k (Fin.tail z) u)

/-- Backward-iterated constant coefficient `B_{t, k}^{(0)}(z, u)` along rate sequence `β`. -/
@[expose] def iteratedAffineB (p q lam : ℝ) (β : ℕ → ℝ) (t : ℕ) : (k : ℕ) → (Fin k → ℂ) → ℂ → ℂ
  | 0, _, _ => 0
  | k + 1, z, u =>
      affineStepG p q lam (β t) (z 0) (iteratedAffineU p q lam β (t + 1) k (Fin.tail z) u) +
        iteratedAffineB p q lam β (t + 1) k (Fin.tail z) u

/-- Multi-step shape coefficient `A_{t, k}(z) = u_{t, k}^{(0)}(z, 0)`. -/
@[expose] def iteratedAffineA (p q lam : ℝ) (β : ℕ → ℝ) (t k : ℕ) (z : Fin k → ℂ) : ℂ :=
  iteratedAffineU p q lam β t k z 0

/-- Stationary limiting shape coefficient `A_{∞, k}(z)` at `β_∞ = lam / (1 - q)`. -/
@[expose] def limitAffineA (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) : ℂ :=
  iteratedAffineA p q lam (fun _ => lam / (1 - q)) 0 k z

/-- Stationary limiting constant coefficient `B_{∞, k}(z)` at `β_∞ = lam / (1 - q)`. -/
@[expose] def limitAffineB (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) : ℂ :=
  iteratedAffineB p q lam (fun _ => lam / (1 - q)) 0 k z 0

theorem iteratedAffineA_def (p q lam : ℝ) (β : ℕ → ℝ) (t k : ℕ) (z : Fin k → ℂ) :
    iteratedAffineA p q lam β t k z = iteratedAffineU p q lam β t k z 0 := rfl

theorem limitAffineA_def (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    limitAffineA p q lam k z = iteratedAffineA p q lam (fun _ => lam / (1 - q)) 0 k z := rfl

theorem limitAffineB_def (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    limitAffineB p q lam k z = iteratedAffineB p q lam (fun _ => lam / (1 - q)) 0 k z 0 := rfl

@[simp] theorem iteratedAffineU_zero (p q lam : ℝ) (β : ℕ → ℝ) (t : ℕ) (z : Fin 0 → ℂ) (u : ℂ) :
    iteratedAffineU p q lam β t 0 z u = u := rfl

@[simp] theorem iteratedAffineU_succ (p q lam : ℝ) (β : ℕ → ℝ) (t k : ℕ)
    (z : Fin (k + 1) → ℂ) (u : ℂ) :
    iteratedAffineU p q lam β t (k + 1) z u =
      affineStepF p q lam (β t) (z 0) (iteratedAffineU p q lam β (t + 1) k (Fin.tail z) u) := rfl

@[simp] theorem iteratedAffineB_zero (p q lam : ℝ) (β : ℕ → ℝ) (t : ℕ) (z : Fin 0 → ℂ) (u : ℂ) :
    iteratedAffineB p q lam β t 0 z u = 0 := rfl

@[simp] theorem iteratedAffineB_succ (p q lam : ℝ) (β : ℕ → ℝ) (t k : ℕ)
    (z : Fin (k + 1) → ℂ) (u : ℂ) :
    iteratedAffineB p q lam β t (k + 1) z u =
      affineStepG p q lam (β t) (z 0) (iteratedAffineU p q lam β (t + 1) k (Fin.tail z) u) +
        iteratedAffineB p q lam β (t + 1) k (Fin.tail z) u := rfl

@[simp] theorem iteratedAffineA_zero (p q lam : ℝ) (β : ℕ → ℝ) (t : ℕ) (z : Fin 0 → ℂ) :
    iteratedAffineA p q lam β t 0 z = 0 := rfl

@[simp] theorem iteratedAffineA_succ (p q lam : ℝ) (β : ℕ → ℝ) (t k : ℕ)
    (z : Fin (k + 1) → ℂ) :
    iteratedAffineA p q lam β t (k + 1) z =
      affineStepF p q lam (β t) (z 0) (iteratedAffineA p q lam β (t + 1) k (Fin.tail z)) := rfl

@[simp] theorem iteratedAffineU_cast {p q lam : ℝ} {β : ℕ → ℝ} {t k₁ k₂ : ℕ} (h : k₁ = k₂)
    (z : Fin k₁ → ℂ) (u : ℂ) :
    iteratedAffineU p q lam β t k₂ (z ∘ Fin.cast h.symm) u =
      iteratedAffineU p q lam β t k₁ z u := by subst h; rfl

@[simp] theorem iteratedAffineA_cast {p q lam : ℝ} {β : ℕ → ℝ} {t k₁ k₂ : ℕ} (h : k₁ = k₂)
    (z : Fin k₁ → ℂ) :
    iteratedAffineA p q lam β t k₂ (z ∘ Fin.cast h.symm) =
      iteratedAffineA p q lam β t k₁ z := iteratedAffineU_cast h z 0

@[simp] theorem iteratedAffineB_cast {p q lam : ℝ} {β : ℕ → ℝ} {t k₁ k₂ : ℕ} (h : k₁ = k₂)
    (z : Fin k₁ → ℂ) (u : ℂ) :
    iteratedAffineB p q lam β t k₂ (z ∘ Fin.cast h.symm) u =
      iteratedAffineB p q lam β t k₁ z u := by subst h; rfl

private lemma iteratedAffineU_const_rate (p q lam βInf : ℝ) (t k : ℕ) (z : Fin k → ℂ) (u : ℂ) :
    iteratedAffineU p q lam (fun _ => βInf) t k z u =
      iteratedAffineU p q lam (fun _ => βInf) 0 k z u := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedAffineU_succ, iteratedAffineU_succ]
    congr 1; exact (ih (t + 1) (Fin.tail z)).trans (ih 1 (Fin.tail z)).symm

private lemma iteratedAffineB_const_rate (p q lam βInf : ℝ) (t k : ℕ) (z : Fin k → ℂ) (u : ℂ) :
    iteratedAffineB p q lam (fun _ => βInf) t k z u =
      iteratedAffineB p q lam (fun _ => βInf) 0 k z u := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedAffineB_succ, iteratedAffineB_succ,
      (iteratedAffineU_const_rate p q lam βInf (t + 1) k (Fin.tail z) u).trans
        (iteratedAffineU_const_rate p q lam βInf 1 k (Fin.tail z) u).symm,
      (ih (t + 1) (Fin.tail z)).trans (ih 1 (Fin.tail z)).symm]

@[simp] theorem limitAffineA_zero (p q lam : ℝ) (z : Fin 0 → ℂ) :
    limitAffineA p q lam 0 z = 0 := rfl

@[simp] theorem limitAffineA_succ (p q lam : ℝ) (k : ℕ) (z : Fin (k + 1) → ℂ) :
    limitAffineA p q lam (k + 1) z =
      affineStepF p q lam (lam / (1 - q)) (z 0) (limitAffineA p q lam k (Fin.tail z)) := by
  rw [limitAffineA_def, iteratedAffineA_succ, iteratedAffineA_def, iteratedAffineU_const_rate]; rfl

@[simp] theorem limitAffineB_zero (p q lam : ℝ) (z : Fin 0 → ℂ) :
    limitAffineB p q lam 0 z = 0 := rfl

@[simp] theorem limitAffineB_succ (p q lam : ℝ) (k : ℕ) (z : Fin (k + 1) → ℂ) :
    limitAffineB p q lam (k + 1) z =
      affineStepG p q lam (lam / (1 - q)) (z 0) (limitAffineA p q lam k (Fin.tail z)) +
        limitAffineB p q lam k (Fin.tail z) := by
  rw [limitAffineB_def, iteratedAffineB_succ, iteratedAffineU_const_rate,
    iteratedAffineB_const_rate]; rfl

private lemma snoc_zero_eq {α : Type*} (z : Fin 0 → α) (a : α) :
    Fin.snoc (α := fun _ => α) z a 0 = a := @Fin.snoc_last 0 (fun _ => α) a z

private lemma snoc_succ_zero {α : Type*} {k : ℕ} (z : Fin (k + 1) → α) (a : α) :
    Fin.snoc (α := fun _ => α) z a 0 = z 0 := by
  have h : Fin.snoc (α := fun _ => α) z a =
      Fin.cons (z 0) (Fin.snoc (α := fun _ => α) (Fin.tail z) a) := by
    conv_lhs => rw [← Fin.cons_self_tail z, ← Fin.cons_snoc_eq_snoc_cons]
  rw [h, Fin.cons_zero]

private lemma tail_snoc_succ {α : Type*} {k : ℕ} (z : Fin (k + 1) → α) (a : α) :
    Fin.tail (Fin.snoc (α := fun _ => α) z a) = Fin.snoc (α := fun _ => α) (Fin.tail z) a := by
  have h : Fin.snoc (α := fun _ => α) z a =
      Fin.cons (z 0) (Fin.snoc (α := fun _ => α) (Fin.tail z) a) := by
    conv_lhs => rw [← Fin.cons_self_tail z, ← Fin.cons_snoc_eq_snoc_cons]
  rw [h, Fin.tail_cons]

/-- Appending `1` to the argument of `iteratedAffineA` leaves it unchanged. -/
theorem iteratedAffineA_snoc_one (p q lam : ℝ) (β : ℕ → ℝ) (t k : ℕ) (z : Fin k → ℂ) :
    iteratedAffineA p q lam β t (k + 1) (Fin.snoc z 1) = iteratedAffineA p q lam β t k z := by
  induction k generalizing t with
  | zero => simp [snoc_zero_eq]
  | succ k ih =>
    rw [iteratedAffineA_succ, snoc_succ_zero, tail_snoc_succ, ih (t + 1), iteratedAffineA_succ]

/-- Appending `1` to the argument of `iteratedAffineB` at terminal parameter `0` leaves it
unchanged. -/
theorem iteratedAffineB_snoc_one (p q lam : ℝ) (β : ℕ → ℝ) (t k : ℕ) (z : Fin k → ℂ) :
    iteratedAffineB p q lam β t (k + 1) (Fin.snoc z 1) 0 =
      iteratedAffineB p q lam β t k z 0 := by
  induction k generalizing t with
  | zero => simp [snoc_zero_eq]
  | succ k ih =>
    rw [iteratedAffineB_succ, snoc_succ_zero, tail_snoc_succ]
    change affineStepG p q lam (β t) (z 0)
        (iteratedAffineA p q lam β (t + 1) (k + 1) (Fin.snoc (Fin.tail z) 1)) +
      iteratedAffineB p q lam β (t + 1) (k + 1) (Fin.snoc (Fin.tail z) 1) 0 = _
    rw [iteratedAffineA_snoc_one, ih (t + 1), iteratedAffineB_succ, iteratedAffineA_def]

/-- Appending `1` to the argument of `limitAffineA` leaves it unchanged. -/
theorem limitAffineA_snoc_one (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    limitAffineA p q lam (k + 1) (Fin.snoc z 1) = limitAffineA p q lam k z :=
  iteratedAffineA_snoc_one p q lam _ 0 k z

/-- Appending `1` to the argument of `limitAffineB` leaves it unchanged. -/
theorem limitAffineB_snoc_one (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    limitAffineB p q lam (k + 1) (Fin.snoc z 1) = limitAffineB p q lam k z :=
  iteratedAffineB_snoc_one p q lam _ 0 k z

/-- Prepending `1` to `limitAffineA` applies one stationary `affineStepF` iteration at `z = 1`. -/
theorem limitAffineA_cons_one (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    limitAffineA p q lam (k + 1) (Fin.cons 1 z) =
      affineStepF p q lam (lam / (1 - q)) 1 (limitAffineA p q lam k z) := by simp

/-- Prepending `1` to `limitAffineB` adds one stationary `affineStepG` increment at `z = 1`. -/
theorem limitAffineB_cons_one (p q lam : ℝ) (k : ℕ) (z : Fin k → ℂ) :
    limitAffineB p q lam (k + 1) (Fin.cons 1 z) =
      affineStepG p q lam (lam / (1 - q)) 1 (limitAffineA p q lam k z) +
        limitAffineB p q lam k z := by simp

/-- Right half-plane invariance of `iteratedAffineU`. -/
theorem iteratedAffineU_re_nonneg {p q lam : ℝ} {β : ℕ → ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q)
    (hlam : 0 < lam) (hβ : ∀ n, 0 < β n) (t k : ℕ) {z : Fin k → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ 1) {u : ℂ} (hu : 0 ≤ u.re) :
    0 ≤ (iteratedAffineU p q lam β t k z u).re := by
  induction k generalizing t with
  | zero => exact hu
  | succ k ih =>
    rw [iteratedAffineU_succ]
    exact affineStepF_re_nonneg hp0 hq0 hlam (hβ t) (hz 0) (ih (t + 1) fun j => hz j.succ)

/-- Right half-plane invariance of `iteratedAffineB`. -/
theorem iteratedAffineB_re_nonneg {p q lam : ℝ} {β : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hlam : 0 < lam) (hβ : ∀ n, 0 < β n) (t k : ℕ) {z : Fin k → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ 1) {u : ℂ} (hu : 0 ≤ u.re) :
    0 ≤ (iteratedAffineB p q lam β t k z u).re := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedAffineB_succ, Complex.add_re]
    exact add_nonneg (affineStepG_re_nonneg hp0 hp1 hq0 hlam (hβ t) (hz 0)
      (iteratedAffineU_re_nonneg hp0.le hq0 hlam hβ (t + 1) k (fun j => hz j.succ) hu))
      (ih (t + 1) fun j => hz j.succ)

/-- Right half-plane invariance of `iteratedAffineA`. -/
theorem iteratedAffineA_re_nonneg {p q lam : ℝ} {β : ℕ → ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q)
    (hlam : 0 < lam) (hβ : ∀ n, 0 < β n) (t k : ℕ) {z : Fin k → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ 1) : 0 ≤ (iteratedAffineA p q lam β t k z).re :=
  iteratedAffineU_re_nonneg hp0 hq0 hlam hβ t k hz le_rfl

/-- Right half-plane invariance of `limitAffineA`. -/
theorem limitAffineA_re_nonneg {p q lam : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (k : ℕ) {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    0 ≤ (limitAffineA p q lam k z).re :=
  iteratedAffineA_re_nonneg hp0 hq0 hlam (fun _ => div_pos hlam (sub_pos.mpr hq1)) 0 k hz

/-- Right half-plane invariance of `limitAffineB`. -/
theorem limitAffineB_re_nonneg {p q lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hlam : 0 < lam) (k : ℕ) {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    0 ≤ (limitAffineB p q lam k z).re :=
  iteratedAffineB_re_nonneg hp0 hp1 hq0 hlam (fun _ => div_pos hlam (sub_pos.mpr hq1)) 0 k hz le_rfl

private lemma norm_affineStepF_zero_le {p q lam β βMin : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q)
    (hlam : 0 < lam) (hβMin : 0 < βMin) (hβ : βMin ≤ β) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖affineStepF p q lam β w 0‖ ≤
      p * q * (Real.log (1 + 2 * lam / (q * βMin)) + Real.pi) := by
  have hβ_pos : 0 < β := hβMin.trans_le hβ
  rw [affineStepF_def, zero_add, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hp0 hq0.le)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0 hq0.le)
  set ζ : ℂ := stepInnerArg q lam β w 0
  have h1re : 1 ≤ ζ.re := one_le_re_stepInnerArg hq0 hlam hβ_pos hw le_rfl
  have hζ_norm_le : ‖ζ‖ ≤ 1 + 2 * lam / (q * βMin) := by
    dsimp [ζ, stepInnerArg]; simp only [neg_zero, Complex.exp_zero, mul_one]
    calc ‖1 + (lam : ℂ) * (1 - w) / ((q * β : ℝ) : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖(lam : ℂ) * (1 - w) / ((q * β : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = 1 + lam * ‖1 - w‖ / (q * β) := by
          rw [norm_one, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hlam.le, Real.norm_of_nonneg (mul_pos hq0 hβ_pos).le]
      _ ≤ 1 + lam * (1 + 1) / (q * βMin) := by
          gcongr; exact (norm_sub_le (1 : ℂ) w).trans (by rw [norm_one]; gcongr)
      _ = 1 + 2 * lam / (q * βMin) := by ring
  have hre_abs : |(Complex.log ζ).re| ≤ Real.log (1 + 2 * lam / (q * βMin)) := by
    rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg (h1re.trans (Complex.re_le_norm ζ)))]
    exact Real.log_le_log (one_pos.trans_le (h1re.trans (Complex.re_le_norm ζ))) hζ_norm_le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add hre_abs (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi ζ))

/-- Joint perturbation bound in `(β, u)` for `affineStepF` on `{u : ℂ | 0 ≤ u.re}` and `‖w‖ ≤ 1`. -/
theorem norm_affineStepF_step_dist_le {p q lam β βInf βMin : ℝ} (hp0 : 0 ≤ p)
    (hq0 : 0 < q) (hlam : 0 < lam) (hβMin : 0 < βMin) (hβ : βMin ≤ β)
    (hβInf : 0 < βInf) {w u uInf : ℂ} (hw : ‖w‖ ≤ 1) (hu : 0 ≤ u.re)
    (huInf : 0 ≤ uInf.re) :
    ‖affineStepF p q lam β w u - affineStepF p q lam βInf w uInf‖ ≤
      p * (q + lam / βMin) * ‖u - uInf‖ + 2 * p * lam * |β⁻¹ - βInf⁻¹| := by
  have hβ_pos : 0 < β := hβMin.trans_le hβ
  have h1 : ‖affineStepF p q lam β w u - affineStepF p q lam β w uInf‖ ≤
      p * (q + lam / βMin) * ‖u - uInf‖ :=
    (norm_affineStepF_sub_le hp0 hq0 hlam hβ_pos hw hu huInf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_left hlam.le hβMin hβ) q)
        hp0) (norm_nonneg _))
  calc ‖affineStepF p q lam β w u - affineStepF p q lam βInf w uInf‖
      = ‖(affineStepF p q lam β w u - affineStepF p q lam β w uInf) +
          (affineStepF p q lam β w uInf - affineStepF p q lam βInf w uInf)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add h1 (norm_affineStepF_beta_sub_le hp0 hq0 hlam hβ_pos hβInf hw huInf))

/-- Uniform upper bound on `‖iteratedAffineU p q lam β t k z 0‖` across all `t, k : ℕ` and
`z : Fin k → ℂ` in the closed unit polydisk `∀ j, ‖z j‖ ≤ 1`. -/
theorem exists_bound_iteratedAffineU {p q lam : ℝ} {β : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    (hβ0 : 0 < β 0) (hβ : ∀ n, β (n + 1) = q * β n + lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t k : ℕ) (z : Fin k → ℂ), (∀ j, ‖z j‖ ≤ 1) →
      ‖iteratedAffineU p q lam β t k z 0‖ ≤ C := by
  let βMin : ℝ := min (β 0) (lam / (1 - q))
  have hβMin : 0 < βMin := lt_min hβ0 (div_pos hlam (sub_pos.mpr hq1))
  have hβ_ge : ∀ n, βMin ≤ β n := fun n => (mem_Icc_of_linear_decay_add hq0.le hq1 hβ n).1
  have hβ_pos : ∀ n, 0 < β n := fun n => hβMin.trans_le (hβ_ge n)
  let M₀ : ℝ := p * q * (Real.log (1 + 2 * lam / (q * βMin)) + Real.pi)
  have hM₀ : 0 ≤ M₀ := mul_nonneg (mul_nonneg hp0.le hq0.le) (add_nonneg
    (Real.log_nonneg (by linarith [div_pos (mul_pos zero_lt_two hlam) (mul_pos hq0 hβMin)]))
    Real.pi_pos.le)
  obtain ⟨pTilde, hpT0, hpT1, t₀, ht₀⟩ :=
    exists_contraction_affineStepF hp0 hp1 hq0 hq1 hlam hβ0 hβ
  have hpT_nonneg : 0 ≤ pTilde := hp0.le.trans hpT0.le
  let M₁ : ℝ := M₀ / (1 - pTilde)
  have hM₁_nonneg : 0 ≤ M₁ := div_nonneg hM₀ (sub_pos.mpr hpT1).le
  have hM₁_eq : M₁ = pTilde * M₁ + M₀ := by dsimp [M₁]; field_simp [(sub_pos.mpr hpT1).ne']; ring
  have hM₁_rec : pTilde * M₁ + M₀ ≤ M₁ := hM₁_eq.symm.le
  let KStar : ℝ := max 1 (p * (q + lam / βMin))
  have hKStar1 : 1 ≤ KStar := le_max_left _ _
  have hKStar0 : 0 ≤ KStar := zero_le_one.trans hKStar1
  let B : ℕ → ℝ := fun d => KStar ^ d * (M₁ + (d : ℝ) * M₀)
  have hB_step : ∀ d, KStar * B d + M₀ ≤ B (d + 1) := fun d => by
    have hpow1 : 1 ≤ KStar ^ (d + 1) := one_le_pow₀ hKStar1
    have hmul : KStar * (KStar ^ d * (M₁ + (d : ℝ) * M₀)) =
        KStar ^ (d + 1) * (M₁ + (d : ℝ) * M₀) := by ring
    dsimp [B]; push_cast
    linarith [mul_le_mul_of_nonneg_right hpow1 hM₀, hmul]
  have hstep_all : ∀ (s : ℕ) {w u : ℂ}, ‖w‖ ≤ 1 → 0 ≤ u.re →
      ‖affineStepF p q lam (β s) w u‖ ≤ KStar * ‖u‖ + M₀ := fun s w u hw hu => by
    have h1 : ‖affineStepF p q lam (β s) w u - affineStepF p q lam (β s) w 0‖ ≤ KStar * ‖u‖ := by
      refine (norm_affineStepF_sub_le hp0.le hq0 hlam (hβ_pos s) hw hu le_rfl).trans ?_
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_div_of_nonneg_left hlam.le hβMin (hβ_ge s)) q)
        hp0.le).trans (le_max_right _ _)) (norm_nonneg u)
    calc ‖affineStepF p q lam (β s) w u‖
        = ‖(affineStepF p q lam (β s) w u - affineStepF p q lam (β s) w 0) +
            affineStepF p q lam (β s) w 0‖ := by ring_nf
      _ ≤ KStar * ‖u‖ + M₀ := (norm_add_le _ _).trans
          (add_le_add h1 (norm_affineStepF_zero_le hp0.le hq0 hlam hβMin (hβ_ge s) hw))
  have hmain : ∀ (k t : ℕ) (z : Fin k → ℂ), (∀ j, ‖z j‖ ≤ 1) →
      ‖iteratedAffineU p q lam β t k z 0‖ ≤ B (t₀ - t) := by
    intro k; induction k with
    | zero =>
      intro t z _; rw [iteratedAffineU_zero, norm_zero]
      exact mul_nonneg (pow_nonneg hKStar0 _) (by positivity)
    | succ k ih =>
      intro t z hz; rw [iteratedAffineU_succ]
      set u : ℂ := iteratedAffineU p q lam β (t + 1) k (Fin.tail z) 0
      have hu_re : 0 ≤ u.re := iteratedAffineU_re_nonneg hp0.le hq0 hlam hβ_pos (t + 1) k
        (fun j => hz j.succ) (by simp : (0 : ℝ) ≤ (0 : ℂ).re)
      have hu_le := ih (t + 1) (Fin.tail z) fun j => hz j.succ
      by_cases ht : t₀ ≤ t
      · rw [Nat.sub_eq_zero_of_le (ht.trans (Nat.le_succ t))] at hu_le
        rw [Nat.sub_eq_zero_of_le ht]
        simp only [B, pow_zero, CharP.cast_eq_zero, zero_mul, add_zero, one_mul] at hu_le ⊢
        have h1 : ‖affineStepF p q lam (β t) (z 0) u - affineStepF p q lam (β t) (z 0) 0‖ ≤
            pTilde * ‖u‖ := by
          simpa only [sub_zero] using ht₀ t ht (hz 0) hu_re (by simp : (0 : ℝ) ≤ (0 : ℂ).re)
        calc ‖affineStepF p q lam (β t) (z 0) u‖
            = ‖(affineStepF p q lam (β t) (z 0) u - affineStepF p q lam (β t) (z 0) 0) +
                affineStepF p q lam (β t) (z 0) 0‖ := by ring_nf
          _ ≤ pTilde * ‖u‖ + M₀ := (norm_add_le _ _).trans
              (add_le_add h1 (norm_affineStepF_zero_le hp0.le hq0 hlam hβMin (hβ_ge t) (hz 0)))
          _ ≤ pTilde * M₁ + M₀ := by gcongr
          _ ≤ M₁ := hM₁_rec
      · rw [show t₀ - t = (t₀ - (t + 1)) + 1 by omega]
        exact (hstep_all t (hz 0) hu_re).trans
          ((add_le_add_left (mul_le_mul_of_nonneg_left hu_le hKStar0) M₀).trans (hB_step _))
  exact ⟨B t₀, mul_nonneg (pow_nonneg hKStar0 _) (by positivity), fun t k z hz =>
    (hmain k t z hz).trans (mul_le_mul (pow_le_pow_right₀ hKStar1 (Nat.sub_le t₀ t))
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le t₀ t)) hM₀) M₁)
      (by positivity) (pow_nonneg hKStar0 _))⟩

/-- Uniform upper bound on `‖limitAffineA p q lam k z‖` across all `k : ℕ` and `z` in the
closed unit polydisk `∀ j, ‖z j‖ ≤ 1`. -/
theorem exists_bound_limitAffineA {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (z : Fin k → ℂ), (∀ j, ‖z j‖ ≤ 1) →
      ‖limitAffineA p q lam k z‖ ≤ C := by
  have hβInf : 0 < lam / (1 - q) := div_pos hlam (sub_pos.mpr hq1)
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedAffineU (β := fun _ => lam / (1 - q)) hp0 hp1 hq0 hq1
    hlam hβInf fun _ => by field_simp [(sub_pos.mpr hq1).ne']; ring
  exact ⟨C, hC0, fun k z hz => hC 0 k z hz⟩

private lemma mul_nonneg_lt_half {a M x ε : ℝ} (haM : a ≤ M) (hx0 : 0 ≤ x)
    (hM0 : 0 ≤ M) (hx : x < ε / (2 * (M + 1))) : a * x < ε / 2 := by
  rw [lt_div_iff₀ (by positivity)] at hx
  linarith [mul_le_mul_of_nonneg_right (by linarith : a ≤ M + 1) hx0]

private lemma tendsto_uniform_step_pair {α : Type*} {s : Set α} {p q lam : ℝ} {β : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    (hβ0 : 0 < β 0) (hβ : ∀ n, β (n + 1) = q * β n + lam)
    {w : α → ℂ} (hw : ∀ x ∈ s, ‖w x‖ ≤ 1) {u : ℕ → α → ℂ} {uInf : α → ℂ}
    (hu_re : ∀ t, ∀ x ∈ s, 0 ≤ (u t x).re) (huInf_re : ∀ x ∈ s, 0 ≤ (uInf x).re)
    {CInf : ℝ} (hCInf0 : 0 ≤ CInf)
    (huInf_bound : ∀ x ∈ s, ‖affineStepF p q lam (lam / (1 - q)) (w x) (uInf x)‖ ≤ CInf)
    (hu_unif : TendstoUniformlyOn u uInf atTop s) :
    TendstoUniformlyOn (fun t x => affineStepF p q lam (β t) (w x) (u t x))
      (fun x => affineStepF p q lam (lam / (1 - q)) (w x) (uInf x)) atTop s ∧
    TendstoUniformlyOn (fun t x => affineStepG p q lam (β t) (w x) (u t x))
      (fun x => affineStepG p q lam (lam / (1 - q)) (w x) (uInf x)) atTop s := by
  let βInf : ℝ := lam / (1 - q)
  have hβInf : 0 < βInf := div_pos hlam (sub_pos.mpr hq1)
  let βMin : ℝ := min (β 0) βInf
  let βMax : ℝ := max (β 0) βInf
  have hβMin : 0 < βMin := lt_min hβ0 hβInf
  have hβ_ge : ∀ n, βMin ≤ β n := fun n => (mem_Icc_of_linear_decay_add hq0.le hq1 hβ n).1
  have hβ_le : ∀ n, β n ≤ βMax := fun n => (mem_Icc_of_linear_decay_add hq0.le hq1 hβ n).2
  have hβ_pos : ∀ n, 0 < β n := fun n => hβMin.trans_le (hβ_ge n)
  let KStar : ℝ := p * (q + lam / βMin)
  have hβ_lim : Tendsto β atTop (𝓝 βInf) := tendsto_linear_decay_add hq0.le hq1 hβ
  have hβ_inv_lim : Tendsto (fun n => |(β n)⁻¹ - βInf⁻¹|) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp (hβ_lim.inv₀ hβInf.ne')
  have hβ_dist_lim : Tendsto (fun n => |β n - βInf|) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hβ_lim
  simp_rw [Metric.tendstoUniformlyOn_iff] at hu_unif ⊢
  have hF_unif : ∀ ε > 0, ∀ᶠ t in atTop, ∀ x ∈ s,
      dist (affineStepF p q lam βInf (w x) (uInf x))
        (affineStepF p q lam (β t) (w x) (u t x)) < ε := fun ε hε => by
    have hε1 : 0 < ε / (2 * (KStar + 1)) := by positivity
    have hε2 : 0 < ε / (2 * (2 * p * lam + 1)) := by positivity
    obtain ⟨T₁, hT₁⟩ := (hu_unif _ hε1).exists_forall_of_atTop
    obtain ⟨T₂, hT₂⟩ := (hβ_inv_lim.eventually (gt_mem_nhds hε2)).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨max T₁ T₂, fun t ht x hx => ?_⟩
    have hu_lt := hT₁ t ((le_max_left T₁ T₂).trans ht) x hx
    have hinv_lt := hT₂ t ((le_max_right T₁ T₂).trans ht)
    rw [dist_eq_norm, norm_sub_rev] at hu_lt ⊢
    linarith [norm_affineStepF_step_dist_le hp0.le hq0 hlam hβMin (hβ_ge t) hβInf (hw x hx)
        (hu_re t x hx) (huInf_re x hx),
      mul_nonneg_lt_half le_rfl (norm_nonneg _) (by positivity : 0 ≤ KStar) hu_lt,
      mul_nonneg_lt_half le_rfl (abs_nonneg _) (by positivity : 0 ≤ 2 * p * lam) hinv_lt]
  refine ⟨hF_unif, fun ε hε => ?_⟩
  let cFac : ℝ := (1 - p) / p
  have hcFac0 : 0 ≤ cFac := by positivity
  have hβMax0 : 0 ≤ βMax := hβInf.le.trans (le_max_right _ _)
  have hεF : 0 < ε / (2 * (cFac * βMax + 1)) := by positivity
  have hεβ : 0 < ε / (2 * (cFac * CInf + 1)) := by positivity
  obtain ⟨T₁, hT₁⟩ := (hF_unif _ hεF).exists_forall_of_atTop
  obtain ⟨T₂, hT₂⟩ := (hβ_dist_lim.eventually (gt_mem_nhds hεβ)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨max T₁ T₂, fun t ht x hx => ?_⟩
  have hF_lt := hT₁ t ((le_max_left T₁ T₂).trans ht) x hx
  have hβ_lt := hT₂ t ((le_max_right T₁ T₂).trans ht)
  rw [dist_eq_norm] at hF_lt ⊢
  set FInf : ℂ := affineStepF p q lam βInf (w x) (uInf x)
  set Ft : ℂ := affineStepF p q lam (β t) (w x) (u t x)
  rw [show affineStepG p q lam βInf (w x) (uInf x) - affineStepG p q lam (β t) (w x) (u t x) =
      ((cFac * (βInf - β t) : ℝ) : ℂ) * FInf + ((cFac * β t : ℝ) : ℂ) * (FInf - Ft) by
    simp only [affineStepG_def, cFac]
    change (((1 - p) / p * βInf : ℝ) : ℂ) * FInf - (((1 - p) / p * β t : ℝ) : ℂ) * Ft = _
    push_cast; ring]
  have h1 : ‖((cFac * (βInf - β t) : ℝ) : ℂ) * FInf‖ < ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcFac0, abs_sub_comm,
      mul_assoc, mul_comm |β t - βInf| ‖FInf‖, ← mul_assoc]
    exact mul_nonneg_lt_half (mul_le_mul_of_nonneg_left (huInf_bound x hx) hcFac0)
      (abs_nonneg _) (mul_nonneg hcFac0 hCInf0) hβ_lt
  have h2 : ‖((cFac * β t : ℝ) : ℂ) * (FInf - Ft)‖ < ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hcFac0 (hβ_pos t).le)]
    exact mul_nonneg_lt_half (mul_le_mul_of_nonneg_left (hβ_le t) hcFac0)
      (norm_nonneg _) (mul_nonneg hcFac0 hβMax0) hF_lt
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Uniform convergence of `iteratedAffineA` and `iteratedAffineB` on
`{z : Fin k → ℂ | ∀ j, ‖z j‖ ≤ 1}`. -/
theorem tendsto_uniform_iteratedAffine {p q lam : ℝ} {β : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    (hβ0 : 0 < β 0) (hβ : ∀ n, β (n + 1) = q * β n + lam) (k : ℕ) :
    TendstoUniformlyOn (fun t (z : Fin k → ℂ) => iteratedAffineA p q lam β t k z)
      (limitAffineA p q lam k) atTop {z : Fin k → ℂ | ∀ j, ‖z j‖ ≤ 1} ∧
    TendstoUniformlyOn (fun t (z : Fin k → ℂ) => iteratedAffineB p q lam β t k z 0)
      (limitAffineB p q lam k) atTop {z : Fin k → ℂ | ∀ j, ‖z j‖ ≤ 1} := by
  have hβ_pos : ∀ n, 0 < β n := fun n => pos_of_linear_decay_add hq0.le hq1 hβ0 hlam hβ n
  obtain ⟨CInf, hCInf0, hCInf⟩ := exists_bound_limitAffineA hp0 hp1 hq0 hq1 hlam
  induction k with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
    exact ⟨fun ε hε => Eventually.of_forall fun t z _ => by simp [hε],
      fun ε hε => Eventually.of_forall fun t z _ => by simp [hε]⟩
  | succ k ih =>
    rcases ih with ⟨ihA, ihB⟩
    have htail_unif : TendstoUniformlyOn
        (fun t (z : Fin (k + 1) → ℂ) => iteratedAffineA p q lam β (t + 1) k (Fin.tail z))
        (fun z => limitAffineA p q lam k (Fin.tail z)) atTop
        {z : Fin (k + 1) → ℂ | ∀ j, ‖z j‖ ≤ 1} := by
      rw [Metric.tendstoUniformlyOn_iff] at ihA ⊢; intro ε hε
      obtain ⟨T, hT⟩ := (ihA ε hε).exists_forall_of_atTop
      exact eventually_atTop.mpr ⟨T, fun t ht z hz =>
        hT (t + 1) (ht.trans (Nat.le_succ t)) (Fin.tail z) fun j => hz j.succ⟩
    have hstep := tendsto_uniform_step_pair hp0 hp1.le hq0 hq1 hlam hβ0 hβ
      (s := {z : Fin (k + 1) → ℂ | ∀ j, ‖z j‖ ≤ 1}) (w := fun z => z 0) (fun z hz => hz 0)
      (fun t z hz => iteratedAffineA_re_nonneg hp0.le hq0 hlam hβ_pos (t + 1) k fun j => hz j.succ)
      (fun z hz => limitAffineA_re_nonneg hp0.le hq0 hq1 hlam k fun j => hz j.succ)
      hCInf0 (fun z hz => by
        change ‖affineStepF p q lam (lam / (1 - q)) (z 0)
          (limitAffineA p q lam k (Fin.tail z))‖ ≤ CInf
        rw [← limitAffineA_succ]; exact hCInf (k + 1) z hz)
      htail_unif
    refine ⟨?_, ?_⟩
    · change TendstoUniformlyOn
        (fun t (z : Fin (k + 1) → ℂ) => iteratedAffineA p q lam β t (k + 1) z)
        (fun z => limitAffineA p q lam (k + 1) z) atTop {z : Fin (k + 1) → ℂ | ∀ j, ‖z j‖ ≤ 1}
      rw [show (fun z : Fin (k + 1) → ℂ => limitAffineA p q lam (k + 1) z) =
        (fun z => affineStepF p q lam (lam / (1 - q)) (z 0)
          (limitAffineA p q lam k (Fin.tail z))) from funext (limitAffineA_succ p q lam k)]
      exact hstep.1
    rw [Metric.tendstoUniformlyOn_iff] at ihB ⊢; intro ε hε
    obtain ⟨T₁, hT₁⟩ :=
      ((Metric.tendstoUniformlyOn_iff.mp hstep.2) (ε / 2) (by positivity)).exists_forall_of_atTop
    obtain ⟨T₂, hT₂⟩ := (ihB (ε / 2) (by positivity)).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨max T₁ T₂, fun t ht z hz => ?_⟩
    have h1 := hT₁ t ((le_max_left T₁ T₂).trans ht) z hz
    have h2 := hT₂ (t + 1) (((le_max_right T₁ T₂).trans ht).trans (Nat.le_succ t))
      (Fin.tail z) fun j => hz j.succ
    rw [dist_eq_norm] at h1 h2 ⊢
    change ‖affineStepG p q lam (lam / (1 - q)) (z 0) (limitAffineA p q lam k (Fin.tail z)) -
        affineStepG p q lam (β t) (z 0) (iteratedAffineA p q lam β (t + 1) k (Fin.tail z))‖ <
      ε / 2 at h1
    rw [limitAffineB_succ, iteratedAffineB_succ, ← iteratedAffineA_def]
    calc ‖(affineStepG p q lam (lam / (1 - q)) (z 0) (limitAffineA p q lam k (Fin.tail z)) +
          limitAffineB p q lam k (Fin.tail z)) -
        (affineStepG p q lam (β t) (z 0) (iteratedAffineA p q lam β (t + 1) k (Fin.tail z)) +
          iteratedAffineB p q lam β (t + 1) k (Fin.tail z) 0)‖
        = ‖(affineStepG p q lam (lam / (1 - q)) (z 0) (limitAffineA p q lam k (Fin.tail z)) -
            affineStepG p q lam (β t) (z 0)
              (iteratedAffineA p q lam β (t + 1) k (Fin.tail z))) +
            (limitAffineB p q lam k (Fin.tail z) -
              iteratedAffineB p q lam β (t + 1) k (Fin.tail z) 0)‖ := by ring_nf
      _ < ε / 2 + ε / 2 := (norm_add_le _ _).trans_lt (add_lt_add h1 h2)
      _ = ε := add_halves ε

end BackwardIterates

/-! ### 4. Exact Conditional Laplace-PGF -/

section ConditionalLaplacePGF

/-- Markov kernel mapping `r : ℝ` to `NB(max r 0, pNB)` on `ℕ`. -/
@[expose] def negativeBinomialKernel (pNB : ℝ) (hp0 : 0 < pNB) (hp1 : pNB ≤ 1) : Kernel ℝ ℕ where
  toFun r := TauCeti.Probability.negativeBinomialMeasure (max r 0) pNB
  measurable' := by
    rw [Measure.measurable_measure]; intro s hs
    simp_rw [fun r : ℝ => show TauCeti.Probability.negativeBinomialMeasure (max r 0) pNB s =
        ∑' k : ℕ, TauCeti.Probability.negativeBinomialMeasure (max r 0) pNB {k} *
          s.indicator 1 k by
      conv_lhs =>
        rw [← Measure.sum_smul_dirac (TauCeti.Probability.negativeBinomialMeasure (max r 0) pNB)]
      rw [Measure.sum_apply _ hs]; simp [Measure.dirac_apply' _ hs]]
    refine Measurable.tsum fun k => Measurable.mul_const ?_ _
    have hk_eq : ∀ r : ℝ, TauCeti.Probability.negativeBinomialMeasure (max r 0) pNB {k} =
        ENNReal.ofReal ((ascPochhammer ℝ k).eval (max r 0) / (k.factorial : ℝ) *
          Real.exp (Real.log pNB * max r 0) * (1 - pNB) ^ k) := fun r => by
      have := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (le_max_right r 0) hp0 hp1
      rw [← ENNReal.ofReal_toReal
          (@measure_ne_top ℕ _ (TauCeti.Probability.negativeBinomialMeasure (max r 0) pNB)
            inferInstance {k}),
        ← measureReal_def,
        TauCeti.Probability.negativeBinomialMeasure_real_singleton (le_max_right r 0) hp0 hp1 k,
        TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (le_max_right r 0) k,
        show Real.rpow pNB (max r 0) = Real.exp (Real.log pNB * max r 0) from
          Real.rpow_def_of_pos hp0 (max r 0)]
      congr 1
      have hsm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (max r 0) k
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hsm
      rw [← hsm]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    simp_rw [hk_eq]
    refine Measurable.ennreal_ofReal (Continuous.measurable (by fun_prop))

/-- Pointwise evaluation of `negativeBinomialKernel` at shape parameter `r`. -/
@[simp, grind =]
theorem negativeBinomialKernel_apply (pNB : ℝ) (hp0 : 0 < pNB) (hp1 : pNB ≤ 1) (r : ℝ) :
    negativeBinomialKernel pNB hp0 hp1 r =
      TauCeti.Probability.negativeBinomialMeasure (max r 0) pNB := rfl

/-- `negativeBinomialKernel` is a Markov kernel for all `0 < pNB ≤ 1`. -/
instance instIsMarkovKernelNegativeBinomialKernel (pNB : ℝ) (hp0 : 0 < pNB) (hp1 : pNB ≤ 1) :
    IsMarkovKernel (negativeBinomialKernel pNB hp0 hp1) :=
  ⟨fun r => TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (le_max_right r 0) hp0 hp1⟩

/-- Conditional expectation of a bounded function `g ∘ Y` given a sub-σ-algebra `m`
via a Markov conditional distribution kernel `κ`. -/
theorem condExp_comp_of_hasCondDistrib {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y)
    (g : ℕ → ℂ) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {κ : @Kernel Ω ℕ m inferInstance}
    [IsMarkovKernel κ] (hY_cond : @HasCondDistrib Ω Ω ℕ mΩ m _ Y id κ P)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, ‖g k‖ ≤ C) :
    P[fun ω => g (Y ω) | m] =ᵐ[P] fun ω => ∫ k : ℕ, g k ∂κ ω := by
  let f : Ω → ℂ := fun ω => ∫ k : ℕ, g k ∂κ ω
  have hg_int : ∀ ω, Integrable g (κ ω) := fun ω =>
    Integrable.of_bound (by fun_prop) C (Eventually.of_forall hg)
  have hsum_f : ∀ ω, HasSum (fun k : ℕ => ((κ ω).real {k} : ℂ) * g k) (f ω) := fun ω => by
    have hμ : κ ω = Measure.sum (fun k : ℕ => (κ ω) {k} • Measure.dirac k) :=
      (Measure.sum_smul_dirac (κ ω)).symm
    have hs := hasSum_integral_measure (hμ ▸ hg_int ω); rw [← hμ] at hs
    simpa [f, integral_smul_measure, integral_dirac, Complex.real_smul, measureReal_def] using hs
  have hf_sm : StronglyMeasurable[m] f :=
    stronglyMeasurable_of_tendsto atTop
      (fun N => by
        convert Finset.stronglyMeasurable_sum (Finset.range N) fun k _ =>
          have hmk : StronglyMeasurable[m] (fun ω => (κ ω {k}).toReal) :=
            (κ.measurable_coe (MeasurableSet.singleton k)).ennreal_toReal.stronglyMeasurable
          (Complex.continuous_ofReal.comp_stronglyMeasurable hmk).mul_const (g k)
        simp [measureReal_def])
      (tendsto_pi_nhds.mpr fun ω => (hsum_f ω).tendsto_sum_nat)
  have hf_int : Integrable f P := Integrable.of_bound (hf_sm.mono hm).aestronglyMeasurable C
    (Eventually.of_forall fun ω => (norm_integral_le_integral_norm g).trans
      ((integral_mono (hg_int ω).norm (integrable_const C) hg).trans (by simp)))
  have hgY_int : Integrable (fun ω => g (Y ω)) P := Integrable.of_bound
    ((measurable_of_countable g).comp hY).aestronglyMeasurable C
    (Eventually.of_forall fun ω => hg (Y ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hgY_int (fun _ _ _ => hf_int.integrableOn)
    ?_ hf_sm.aestronglyMeasurable).symm
  intro s hs _
  let Φ : Ω × ℕ → ℂ := fun p => s.indicator (fun _ => g p.2) p.1
  have hΦ_meas : @Measurable (Ω × ℕ) ℂ (m.prod inferInstance) _ Φ := by
    convert ((measurable_of_countable g).comp measurable_snd).indicator (hs.prod MeasurableSet.univ)
    ext ⟨ω, k⟩; by_cases hω : ω ∈ s <;> simp [Φ, hω]
  have hmap_meas : @Measurable Ω (Ω × ℕ) mΩ (m.prod inferInstance) (fun ω => (ω, Y ω)) :=
    (measurable_id'' hm).prodMk hY
  have hΦ_int_map :
      Integrable Φ (@Measure.map Ω (Ω × ℕ) mΩ (m.prod inferInstance) (fun ω => (ω, Y ω)) P) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable C (Eventually.of_forall fun p => by
      by_cases hp : p.1 ∈ s <;> simp [Φ, hp, hg, hC])
  have h_eq_map := hY_cond.map_eq; rw [← trim_eq_map hm] at h_eq_map
  change @Measure.map Ω (Ω × ℕ) mΩ (m.prod inferInstance) (fun ω => (ω, Y ω)) P =
    P.trim hm ⊗ₘ κ at h_eq_map
  have h_lhs : ∫ ω in s, g (Y ω) ∂P =
      ∫ p, Φ p ∂(@Measure.map Ω (Ω × ℕ) mΩ (m.prod inferInstance) (fun ω => (ω, Y ω)) P) := by
    rw [← integral_indicator (hm s hs),
      integral_map hmap_meas.aemeasurable hΦ_int_map.aestronglyMeasurable]; rfl
  have h_rhs : ∫ ω in s, f ω ∂P = ∫ p, Φ p ∂((P.trim hm) ⊗ₘ κ) := by
    rw [setIntegral_trim hm hf_sm hs, ← integral_indicator hs,
      Measure.integral_compProd (h_eq_map ▸ hΦ_int_map)]
    congr 1; ext ω; by_cases hω : ω ∈ s <;> simp [Φ, f, hω]
  rw [h_lhs, h_rhs, h_eq_map]

/-- Adaptedness (`StronglyMeasurable[ℱ t]`) of the affine shape recursion
`α (t + 1) = p * q * α t + q * (1 - p) * β t + Y (t + 1)`. -/
theorem stronglyMeasurable_affineShape {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {p q : ℝ} {β : ℕ → ℝ} {Y : ℕ → Ω → ℕ} (hY_adapt : Adapted ℱ Y)
    {α : ℕ → Ω → ℝ} (hα0 : StronglyMeasurable[ℱ 0] (α 0))
    (hα_rec : ∀ t ω, α (t + 1) ω = p * q * α t ω + q * (1 - p) * β t + (Y (t + 1) ω : ℝ))
    (t : ℕ) : StronglyMeasurable[ℱ t] (α t) := by
  induction t with
  | zero => exact hα0
  | succ t ih =>
    rw [show α (t + 1) = fun ω => (p * q * α t ω + q * (1 - p) * β t) + (Y (t + 1) ω : ℝ) from
      funext (hα_rec t)]
    exact (((ih.mono (ℱ.mono (Nat.le_succ t))).const_mul (p * q)).add_const _).add
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hY_adapt (t + 1))).stronglyMeasurable

/-- Almost-sure nonnegativity of the affine shape recursion `α t` for all `t : ℕ`. -/
theorem ae_nonneg_affineShape {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p q lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    {β : ℕ → ℝ} (hβ0 : 0 < β 0) (hβ : ∀ n, β (n + 1) = q * β n + lam)
    {Y : ℕ → Ω → ℕ} {α : ℕ → Ω → ℝ} (hα0 : ∀ᵐ ω ∂P, 0 ≤ α 0 ω)
    (hα_rec : ∀ t ω, α (t + 1) ω = p * q * α t ω + q * (1 - p) * β t + (Y (t + 1) ω : ℝ))
    (t : ℕ) : ∀ᵐ ω ∂P, 0 ≤ α t ω := by
  induction t with
  | zero => exact hα0
  | succ t ih =>
    have hβt : 0 < β t := pos_of_linear_decay_add hq0.le hq1 hβ0 hlam hβ t
    filter_upwards [ih] with ω hω
    rw [hα_rec t ω]; have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hnat : (0 : ℝ) ≤ (Y (t + 1) ω : ℝ) := Nat.cast_nonneg _; positivity

section ChainLaplace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {p q lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
  (hlam : 0 < lam) {β : ℕ → ℝ} (hβ0 : 0 < β 0) (hβ : ∀ n, β (n + 1) = q * β n + lam)
  {Y : ℕ → Ω → ℕ} (hY_adapt : Adapted ℱ Y)
  {α : ℕ → Ω → ℝ} (hα0_meas : StronglyMeasurable[ℱ 0] (α 0))
  (hα0_nonneg : ∀ᵐ ω ∂P, 0 ≤ α 0 ω)
  (hα_rec : ∀ t ω, α (t + 1) ω = p * q * α t ω + q * (1 - p) * β t + (Y (t + 1) ω : ℝ))
  {κ : (t : ℕ) → @Kernel Ω ℕ (ℱ t) inferInstance} [∀ t, IsMarkovKernel (κ t)]
  (hY_cond : ∀ t, @HasCondDistrib Ω Ω ℕ mΩ (ℱ t) _ (Y (t + 1)) id (κ t) P)
  (hκ_eq : ∀ t, ∀ᵐ ω ∂P, κ t ω = TauCeti.Probability.negativeBinomialMeasure
    (p * q * α t ω + q * (1 - p) * β t) (q * β t / (q * β t + lam)))

include hp0 hp1 hq0 hq1 hlam hβ0 hβ hY_adapt hα0_meas hα0_nonneg hα_rec

/-- Integrability of the bounded Laplace--PGF test function
`(∏ j, z j ^ Y (t + 1 + j)) * exp (-u * α (t + k))` on the closed unit polydisk and
right half-plane `0 ≤ u.re`. -/
theorem integrable_prod_pow_mul_exp (k t : ℕ) (z : Fin k → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    {u : ℂ} (hu : 0 ≤ u.re) :
    Integrable (fun ω => (∏ j : Fin k, z j ^ Y (t + 1 + j.val) ω) *
      Complex.exp (-u * (α (t + k) ω : ℂ))) P := by
  have hm : Measurable (fun ω => (∏ j : Fin k, z j ^ Y (t + 1 + j.val) ω) *
      Complex.exp (-u * (α (t + k) ω : ℂ))) :=
    (Finset.measurable_prod Finset.univ fun j _ =>
      (measurable_of_countable (fun n : ℕ => z j ^ n)).comp ((hY_adapt _).mono (ℱ.le _) le_rfl)).mul
      ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
        ((stronglyMeasurable_affineShape hY_adapt hα0_meas hα_rec _).mono (ℱ.le _)).measurable)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [ae_nonneg_affineShape hp0 hp1 hq0 hq1 hlam hβ0 hβ hα0_nonneg hα_rec (t + k)]
    with ω hω
  rw [norm_mul, norm_prod]
  have h1 : (∏ j : Fin k, ‖z j ^ Y (t + 1 + j.val) ω‖) ≤ 1 := Finset.prod_le_one₀
    (fun j _ => norm_nonneg _)
    (fun j _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz j))
  have h2 : ‖Complex.exp (-u * (α (t + k) ω : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hω)
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

include hY_cond hκ_eq

/-- One-step conditional Laplace--PGF transition identity for the observation-driven Gamma--Beta
thinning chain. -/
theorem condExp_pow_mul_exp_succ (t : ℕ) {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : 0 ≤ v.re) :
    P[fun ω => w ^ Y (t + 1) ω * Complex.exp (-v * (α (t + 1) ω : ℂ)) | ℱ t] =ᵐ[P]
      fun ω => Complex.exp (-affineStepF p q lam (β t) w v * (α t ω : ℂ) -
        affineStepG p q lam (β t) w v) := by
  let ν : Ω → ℝ := fun ω => p * q * α t ω + q * (1 - p) * β t
  let w' : ℂ := w * Complex.exp (-v)
  let pre : Ω → ℂ := fun ω => Complex.exp (-v * (ν ω : ℂ))
  have hw' : ‖w'‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    exact (mul_le_mul hw (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  rw [show (fun ω => w ^ Y (t + 1) ω * Complex.exp (-v * (α (t + 1) ω : ℂ))) =
      fun ω => pre ω * w' ^ Y (t + 1) ω by
    ext ω; rw [hα_rec t ω]
    change w ^ Y (t + 1) ω * Complex.exp (-v * ((ν ω + (Y (t + 1) ω : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-v * (ν ω : ℂ)) * (w * Complex.exp (-v)) ^ Y (t + 1) ω
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm (-v) (Y (t + 1) ω : ℂ), Complex.exp_natCast_mul, mul_pow]
    ring]
  have hpre_sm : StronglyMeasurable[ℱ t] pre :=
    (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).comp_stronglyMeasurable
      (((stronglyMeasurable_affineShape hY_adapt hα0_meas hα_rec t).const_mul (p * q)).add_const _)
  have hY_meas : Measurable (Y (t + 1)) := (hY_adapt (t + 1)).mono (ℱ.le (t + 1)) le_rfl
  have hg_int : Integrable (fun ω => w' ^ Y (t + 1) ω) P := Integrable.of_bound
    ((measurable_of_countable (fun k : ℕ => w' ^ k)).comp hY_meas).aestronglyMeasurable
    1 (Eventually.of_forall fun ω => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw')
  have hα_nn := ae_nonneg_affineShape hp0 hp1 hq0 hq1 hlam hβ0 hβ hα0_nonneg hα_rec t
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hβt : 0 < β t := pos_of_linear_decay_add hq0.le hq1 hβ0 hlam hβ t
  have hpre_bound : ∀ᵐ ω ∂P, ‖pre ω‖ ≤ 1 := by
    filter_upwards [hα_nn] with ω hω
    have hν0 : 0 ≤ ν ω := by dsimp [ν]; positivity
    change ‖Complex.exp (-v * (ν ω : ℂ))‖ ≤ 1
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hν0)
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (ℱ.le t) hpre_sm hg_int 1 hpre_bound
  change P[fun ω => pre ω * w' ^ Y (t + 1) ω | ℱ t] =ᵐ[P]
    fun ω => pre ω * P[fun ω' => w' ^ Y (t + 1) ω' | ℱ t] ω at hpull
  have hcond := condExp_comp_of_hasCondDistrib hY_meas (fun k : ℕ => w' ^ k) (ℱ.le t) (hY_cond t)
    zero_le_one (fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw')
  filter_upwards [hα_nn, hκ_eq t, hpull, hcond] with ω hω hκω hpullω hcondω
  rw [hpullω, hcondω, hκω]
  have hν0 : 0 ≤ ν ω := by dsimp [ν]; positivity
  rw [integral_pow_negativeBinomialMeasure_div_add hν0 (mul_pos hq0 hβt) hlam hw']
  dsimp [pre, w']; rw [← Complex.exp_add]; congr 1
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  dsimp [ν]; rw [affineStepG_def, affineStepF_def]; push_cast; field_simp [hp_ne]; ring

/-- Multi-step conditional Laplace--PGF formula for `(Y_{t+1}, ..., Y_{t+k}, α_{t+k})` given
`ℱ_t`. -/
theorem condExp_prod_pow_mul_exp (k t : ℕ) {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1)
    {u : ℂ} (hu : 0 ≤ u.re) :
    P[fun ω => (∏ j : Fin k, z j ^ Y (t + 1 + j.val) ω) *
        Complex.exp (-u * (α (t + k) ω : ℂ)) | ℱ t] =ᵐ[P]
      fun ω => Complex.exp (-iteratedAffineU p q lam β t k z u * (α t ω : ℂ) -
        iteratedAffineB p q lam β t k z u) := by
  have hβ_pos : ∀ n, 0 < β n := fun n => pos_of_linear_decay_add hq0.le hq1 hβ0 hlam hβ n
  induction k generalizing t with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, add_zero,
      iteratedAffineU_zero, iteratedAffineB_zero, sub_zero]
    have hsm : StronglyMeasurable[ℱ t] (fun ω => Complex.exp (-u * (α t ω : ℂ))) :=
      (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).comp_stronglyMeasurable
        (stronglyMeasurable_affineShape hY_adapt hα0_meas hα_rec t)
    have hint : Integrable (fun ω => Complex.exp (-u * (α t ω : ℂ))) P := by
      simpa using integrable_prod_pow_mul_exp hp0 hp1 hq0 hq1 hlam hβ0 hβ hY_adapt hα0_meas
        hα0_nonneg hα_rec 0 t z hz hu
    rw [condExp_of_stronglyMeasurable (ℱ.le t) hsm hint]
  | succ k ih =>
    let F : Ω → ℂ := fun ω => (∏ j : Fin k, (Fin.tail z) j ^ Y (t + 1 + 1 + j.val) ω) *
      Complex.exp (-u * (α (t + 1 + k) ω : ℂ))
    rw [show (fun ω => (∏ j : Fin (k + 1), z j ^ Y (t + 1 + j.val) ω) *
        Complex.exp (-u * (α (t + (k + 1)) ω : ℂ))) = fun ω => z 0 ^ Y (t + 1) ω * F ω by
      ext ω; rw [Fin.prod_univ_succ, mul_assoc]
      have hidx : ∀ j : Fin k, t + 1 + (j.val + 1) = t + 1 + 1 + j.val := fun j => by omega
      have hidx2 : t + (k + 1) = t + 1 + k := by omega
      simp only [Fin.val_zero, add_zero, Fin.tail, Fin.val_succ, F, hidx, hidx2]]
    have hF_int : Integrable F P := integrable_prod_pow_mul_exp hp0 hp1 hq0 hq1 hlam hβ0 hβ
      hY_adapt hα0_meas hα0_nonneg hα_rec k (t + 1) (Fin.tail z) (fun j => hz j.succ) hu
    have hZ_sm : StronglyMeasurable[ℱ (t + 1)] (fun ω => z 0 ^ Y (t + 1) ω) :=
      ((measurable_of_countable (fun n : ℕ => z 0 ^ n)).comp (hY_adapt (t + 1))).stronglyMeasurable
    have hZ_bound : ∀ᵐ ω ∂P, ‖z 0 ^ Y (t + 1) ω‖ ≤ 1 :=
      Eventually.of_forall fun ω => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz 0)
    have hpull1 := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le (t + 1)) hZ_sm hF_int 1 hZ_bound
    change P[fun ω => z 0 ^ Y (t + 1) ω * F ω | ℱ (t + 1)] =ᵐ[P]
      fun ω => z 0 ^ Y (t + 1) ω * P[F | ℱ (t + 1)] ω at hpull1
    have hih := ih (t + 1) (fun j => hz j.succ)
    change P[F | ℱ (t + 1)] =ᵐ[P]
      fun ω => Complex.exp (-iteratedAffineU p q lam β (t + 1) k (Fin.tail z) u *
        (α (t + 1) ω : ℂ) - iteratedAffineB p q lam β (t + 1) k (Fin.tail z) u) at hih
    set u₁ : ℂ := iteratedAffineU p q lam β (t + 1) k (Fin.tail z) u
    set B₁ : ℂ := iteratedAffineB p q lam β (t + 1) k (Fin.tail z) u
    have hu₁_re : 0 ≤ u₁.re :=
      iteratedAffineU_re_nonneg hp0.le hq0 hlam hβ_pos (t + 1) k (fun j => hz j.succ) hu
    have hstep := condExp_pow_mul_exp_succ hp0 hp1 hq0 hq1 hlam hβ0 hβ hY_adapt hα0_meas
      hα0_nonneg hα_rec hY_cond hκ_eq t (hz 0) hu₁_re
    have hinner_int :
        Integrable (fun ω => z 0 ^ Y (t + 1) ω * Complex.exp (-u₁ * (α (t + 1) ω : ℂ))) P := by
      simpa using integrable_prod_pow_mul_exp hp0 hp1 hq0 hq1 hlam hβ0 hβ hY_adapt hα0_meas
        hα0_nonneg hα_rec 1 t (fun _ => z 0) (fun _ => hz 0) hu₁_re
    have htower : P[fun ω => z 0 ^ Y (t + 1) ω * F ω | ℱ t] =ᵐ[P]
        P[P[fun ω => z 0 ^ Y (t + 1) ω * F ω | ℱ (t + 1)] | ℱ t] :=
      (condExp_condExp_of_le (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1))).symm
    have hcongr1 : P[P[fun ω => z 0 ^ Y (t + 1) ω * F ω | ℱ (t + 1)] | ℱ t] =ᵐ[P]
        P[fun ω => Complex.exp (-B₁) *
          (z 0 ^ Y (t + 1) ω * Complex.exp (-u₁ * (α (t + 1) ω : ℂ))) | ℱ t] := by
      refine condExp_congr_ae ?_; filter_upwards [hpull1, hih] with ω h1 h2
      rw [h1, h2]; dsimp [u₁, B₁]; rw [mul_left_comm, ← Complex.exp_add]; ring_nf
    have hpull_const := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le t) (stronglyMeasurable_const : StronglyMeasurable[ℱ t] (fun _ : Ω => Complex.exp (-B₁)))
      hinner_int ‖Complex.exp (-B₁)‖ (Eventually.of_forall fun _ => le_rfl)
    change P[fun ω => Complex.exp (-B₁) *
      (z 0 ^ Y (t + 1) ω * Complex.exp (-u₁ * (α (t + 1) ω : ℂ))) | ℱ t] =ᵐ[P]
      fun ω => Complex.exp (-B₁) *
        P[fun ω' => z 0 ^ Y (t + 1) ω' * Complex.exp (-u₁ * (α (t + 1) ω' : ℂ)) | ℱ t] ω
      at hpull_const
    filter_upwards [htower, hcongr1, hpull_const, hstep] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4, ← Complex.exp_add, iteratedAffineU_succ, iteratedAffineB_succ]
    congr 1; dsimp [u₁, B₁]; ring

/-- Multi-step conditional probability generating function of `(Y_{t+1}, ..., Y_{t+k})` given
`ℱ_t`. -/
theorem condExp_prod_pow (k t : ℕ) {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    P[fun ω => ∏ j : Fin k, z j ^ Y (t + 1 + j.val) ω | ℱ t] =ᵐ[P]
      fun ω => Complex.exp (-iteratedAffineA p q lam β t k z * (α t ω : ℂ) -
        iteratedAffineB p q lam β t k z 0) := by
  simpa [iteratedAffineA_def] using condExp_prod_pow_mul_exp hp0 hp1 hq0 hq1 hlam hβ0 hβ
    hY_adapt hα0_meas hα0_nonneg hα_rec hY_cond hκ_eq k t hz (by simp : (0 : ℝ) ≤ (0 : ℂ).re)

end ChainLaplace

/-- Multi-step conditional probability generating function with respect to the natural filtration
generated by `(Y_s)_{s ≥ 0}`. -/
theorem condExp_prod_pow_natural {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {p q lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam)
    {β : ℕ → ℝ} (hβ0 : 0 < β 0) (hβ : ∀ n, β (n + 1) = q * β n + lam)
    {Y : ℕ → Ω → ℕ} (hY_meas : ∀ s, Measurable (Y s))
    {α : ℕ → Ω → ℝ}
    (hα0_meas : StronglyMeasurable[Filtration.natural Y
      (fun s => (hY_meas s).stronglyMeasurable) 0] (α 0))
    (hα0_nonneg : ∀ᵐ ω ∂P, 0 ≤ α 0 ω)
    (hα_rec : ∀ t ω, α (t + 1) ω = p * q * α t ω + q * (1 - p) * β t + (Y (t + 1) ω : ℝ))
    {κ : (t : ℕ) →
      @Kernel Ω ℕ (Filtration.natural Y (fun s => (hY_meas s).stronglyMeasurable) t) inferInstance}
    [∀ t, IsMarkovKernel (κ t)]
    (hY_cond : ∀ t, @HasCondDistrib Ω Ω ℕ mΩ
      (Filtration.natural Y (fun s => (hY_meas s).stronglyMeasurable) t) _ (Y (t + 1)) id (κ t) P)
    (hκ_eq : ∀ t, ∀ᵐ ω ∂P, κ t ω = TauCeti.Probability.negativeBinomialMeasure
      (p * q * α t ω + q * (1 - p) * β t) (q * β t / (q * β t + lam)))
    (k t : ℕ) {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    P[fun ω => ∏ j : Fin k, z j ^ Y (t + 1 + j.val) ω |
        Filtration.natural Y (fun s => (hY_meas s).stronglyMeasurable) t] =ᵐ[P]
      fun ω => Complex.exp (-iteratedAffineA p q lam β t k z * (α t ω : ℂ) -
        iteratedAffineB p q lam β t k z 0) :=
  condExp_prod_pow hp0 hp1 hq0 hq1 hlam hβ0 hβ
    (fun s => measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun j (_ : j ≤ s) => MeasurableSpace.comap (Y j) inferInstance) s le_rfl))
    hα0_meas hα0_nonneg hα_rec hY_cond hκ_eq k t hz

end ConditionalLaplacePGF

end ProbabilityTheory
