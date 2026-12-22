module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Bivariate Gaussian Hermite Covariance Expansion

Unconditional Hermite covariance expansion for square-integrable functions of a correlated
standard bivariate Gaussian pair, sharp `L²` covariance bounds, and closed-form interval-indicator
Hermite coefficients.

## Main declarations

- **Gaussian Hermite coefficients**: `ProbabilityTheory.gaussianHermiteCoeff`,
  `gaussianHermiteCoeff_zero`, `gaussianHermiteCoeff_one`, `gaussianHermiteCoeff_const`,
  `gaussianHermiteCoeff_smul`, `gaussianHermiteCoeff_add`,
  `gaussianHermiteCoeff_eq_zero_of_even_odd`, `gaussianHermiteCoeff_indicator_Icc_succ`,
  `gaussianHermiteCoeff_indicator_Icc_one`, `gaussianHermiteCoeff_indicator_Ioo_one`,
  `gaussianHermiteCoeff_indicator_Ioc_one`, `gaussianHermiteCoeff_indicator_Ico_one`,
  `gaussianHermiteCoeff_indicator_Iic_one`, `gaussianHermiteCoeff_indicator_Icc_neg_self_one`,
  `gaussianHermiteCoeff_indicator_Icc_neg_self_two`.
- **Parseval variance identity**: `summable_gaussianHermiteCoeff_sq_div_factorial`,
  `tsum_gaussianHermiteCoeff_sq_div_factorial`, `tsum_succ_gaussianHermiteCoeff_sq_div_factorial`.
- **Standard bivariate Gaussian & multivariate bridge**: `ProbabilityTheory.bivariateStdGaussian`,
  `map_fst_bivariateStdGaussian`, `map_snd_bivariateStdGaussian`,
  `map_coordPair_multivariateGaussian_eq_bivariateStdGaussian`,
  `map_pair_multivariateGaussian_eq_bivariateStdGaussian`,
  `HasLaw.hasLaw_coordPair_bivariateStdGaussian`.
- **Unconditional covariance expansion**: `ProbabilityTheory.hasSum_gaussianHermiteCoeff_mul_pow`,
  `summable_gaussianHermiteCoeff_mul_pow`, `integral_mul_bivariateStdGaussian_eq_tsum`,
  `covariance_bivariateStdGaussian_eq_tsum`, `HasLaw.integral_mul_eq_tsum_gaussianHermiteCoeff`,
  `HasLaw.covariance_eq_tsum_gaussianHermiteCoeff`.
- **Sharp covariance bounds & witnesses**: `abs_covariance_bivariateStdGaussian_le`,
  `HasLaw.abs_covariance_le_abs_mul_sqrt_var`,
  `abs_covariance_bivariateStdGaussian_sub_first_term_le`,
  `HasLaw.abs_covariance_sub_first_term_le`,
  `abs_covariance_bivariateStdGaussian_le_sq_of_even`,
  `HasLaw.abs_covariance_le_sq_mul_sqrt_var_of_even`,
  `abs_covariance_bivariateStdGaussian_self_le_sq_of_even`,
  `HasLaw.abs_covariance_self_le_sq_mul_var_of_even`,
  `covariance_hermite_two_bivariateStdGaussian`, `exists_even_covariance_eq_sq_mul_var`,
  `exists_even_covariance_lt_abs_mul_var`, `exists_non_even_covariance_gt_sq_mul_var`.

## References

* Percy S. Zhai, Maggie Cheng, Wei Biao Wu, *Valid and Efficient Split Conformal Regression for
  Time Series*, arXiv:2609.33866 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian Hermite Coefficients -/

section HermiteCoeff

/-- The `k`-th unnormalized probabilists' Gaussian Hermite coefficient of `f : ℝ → ℝ`. -/
def gaussianHermiteCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x, f x * aeval x (Polynomial.hermite k) ∂(gaussianReal 0 1)

lemma gaussianHermiteCoeff_def (f : ℝ → ℝ) :
    gaussianHermiteCoeff f =
      fun k ↦ ∫ x, f x * aeval x (Polynomial.hermite k) ∂(gaussianReal 0 1) := rfl

@[grind =] lemma gaussianHermiteCoeff_apply (f : ℝ → ℝ) (k : ℕ) :
    gaussianHermiteCoeff f k =
      ∫ x, f x * aeval x (Polynomial.hermite k) ∂(gaussianReal 0 1) := rfl

/-- Functions agreeing almost everywhere under `gaussianReal 0 1` have equal coefficients. -/
theorem gaussianHermiteCoeff_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[gaussianReal 0 1] g) (k : ℕ) :
    gaussianHermiteCoeff f k = gaussianHermiteCoeff g k :=
  integral_congr_ae <| hfg.mono fun _ hx ↦ by dsimp only; rw [hx]

@[simp] lemma gaussianHermiteCoeff_zero (f : ℝ → ℝ) :
    gaussianHermiteCoeff f 0 = ∫ x, f x ∂(gaussianReal 0 1) := by simp [gaussianHermiteCoeff_apply]

@[simp] lemma gaussianHermiteCoeff_one (f : ℝ → ℝ) :
    gaussianHermiteCoeff f 1 = ∫ x, f x * x ∂(gaussianReal 0 1) := by
  simp [gaussianHermiteCoeff_apply]

@[simp] lemma gaussianHermiteCoeff_zero_fun (k : ℕ) : gaussianHermiteCoeff 0 k = 0 := by
  simp [gaussianHermiteCoeff_apply]

@[simp] lemma gaussianHermiteCoeff_neg (f : ℝ → ℝ) (k : ℕ) :
    gaussianHermiteCoeff (-f) k = -gaussianHermiteCoeff f k := by
  simp [gaussianHermiteCoeff_apply, integral_neg]

@[simp] lemma gaussianHermiteCoeff_smul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    gaussianHermiteCoeff (c • f) k = c * gaussianHermiteCoeff f k := by
  simp [gaussianHermiteCoeff_apply, mul_assoc, integral_const_mul]

@[simp] lemma gaussianHermiteCoeff_const (c : ℝ) (k : ℕ) :
    gaussianHermiteCoeff (fun _ ↦ c) k = if k = 0 then c else 0 := by
  rw [gaussianHermiteCoeff_apply, integral_const_mul]
  have h0 := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 k
  simp only [hermite_zero, map_one, one_mul] at h0; rw [h0]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- Additivity of `gaussianHermiteCoeff` under integrability of each weighted term. -/
theorem gaussianHermiteCoeff_add {f g : ℝ → ℝ} {k : ℕ}
    (hf : Integrable (fun x ↦ f x * aeval x (Polynomial.hermite k)) (gaussianReal 0 1))
    (hg : Integrable (fun x ↦ g x * aeval x (Polynomial.hermite k)) (gaussianReal 0 1)) :
    gaussianHermiteCoeff (f + g) k = gaussianHermiteCoeff f k + gaussianHermiteCoeff g k := by
  rw [gaussianHermiteCoeff_apply, gaussianHermiteCoeff_apply, gaussianHermiteCoeff_apply]
  simpa only [Pi.add_apply, add_mul] using integral_add hf hg

private lemma memLp_two_aeval_hermite (k : ℕ) :
    MemLp (fun x : ℝ ↦ aeval x (Polynomial.hermite k)) 2 (gaussianReal 0 1) := by
  simpa only [TauCeti.eval_hermiteℝ] using
    TauCeti.memLp_eval_gaussianReal 0 1 (TauCeti.hermiteℝ k) ENNReal.ofNat_ne_top

/-- Additivity of `gaussianHermiteCoeff` for square-integrable functions. -/
theorem gaussianHermiteCoeff_add_of_memLp {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) (k : ℕ) :
    gaussianHermiteCoeff (f + g) k = gaussianHermiteCoeff f k + gaussianHermiteCoeff g k :=
  gaussianHermiteCoeff_add (hf.integrable_mul (memLp_two_aeval_hermite k))
    (hg.integrable_mul (memLp_two_aeval_hermite k))

/-- Orthogonality: the `k`-th Gaussian Hermite coefficient of `H_m` is `k! · δ_{m, k}`. -/
@[simp] theorem gaussianHermiteCoeff_hermite (m k : ℕ) :
    gaussianHermiteCoeff (fun x ↦ aeval x (Polynomial.hermite m)) k =
      if m = k then (k.factorial : ℝ) else 0 :=
  TauCeti.integral_hermite_mul_hermite_gaussianReal m k

/-- Every odd-degree Gaussian Hermite coefficient of an even function vanishes. -/
theorem gaussianHermiteCoeff_eq_zero_of_even_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x)
    {k : ℕ} (hk : Odd k) : gaussianHermiteCoeff f k = 0 := by
  rw [gaussianHermiteCoeff_apply]
  have hodd : Function.Odd (fun x : ℝ ↦ f x * aeval x (Polynomial.hermite k)) := fun x ↦ by
    dsimp only; rw [hf x, Polynomial.hermite_aeval_neg, hk.neg_one_pow]; ring
  simpa [integral_id_gaussianReal] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 1) hodd

private lemma integral_indicator_gaussianReal_eq_setIntegral {s : Set ℝ} (hs : MeasurableSet s)
    (g : ℝ → ℝ) :
    ∫ x, s.indicator 1 x * g x ∂(gaussianReal 0 1) = ∫ x in s, g x * gaussianPDFReal 0 1 x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfn : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (s.indicator 1 x * g x)) =
      s.indicator (fun x : ℝ ↦ g x * gaussianPDFReal 0 1 x) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx, mul_comm]
  rw [hfn, integral_indicator hs]

/-- **Rodrigues FTC formula for interval indicators**: for `a ≤ b` and `k : ℕ`,
`gaussianHermiteCoeff (1_{[a, b]}) (k + 1) = H_k(a) φ(a) - H_k(b) φ(b)`. -/
theorem gaussianHermiteCoeff_indicator_Icc_succ {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    gaussianHermiteCoeff (Set.indicator (Set.Icc a b) 1) (k + 1) =
      aeval a (Polynomial.hermite k) * gaussianPDFReal 0 1 a -
        aeval b (Polynomial.hermite k) * gaussianPDFReal 0 1 b := by
  rw [gaussianHermiteCoeff_apply, integral_indicator_gaussianReal_eq_setIntegral measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ -(aeval t (Polynomial.hermite k) * gaussianPDFReal 0 1 t))
      (aeval x (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 x) x := fun x ↦ by
    have h2 : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    refine ((((Polynomial.hermite k).hasDerivAt_aeval x).mul h2).neg).congr_deriv ?_
    rw [Polynomial.hermite_succ]; simp only [map_sub, map_mul, aeval_X]; ring
  have hpoly : Continuous (fun x : ℝ ↦ aeval x (Polynomial.hermite (k + 1))) := by
    simpa only [← TauCeti.eval_hermiteℝ] using (TauCeti.hermiteℝ (k + 1)).continuous
  have hcont := hpoly.mul
    (show Continuous (gaussianPDFReal 0 1) by rw [gaussianPDFReal_def]; fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable a b)]; ring

private lemma gaussianHermiteCoeff_indicator_one_of_between {s : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs₁ : Set.Ioo a b ⊆ s) (hs₂ : s ⊆ Set.Icc a b) :
    gaussianHermiteCoeff (Set.indicator s 1) 1 = gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hsing (x : ℝ) : gaussianReal 0 1 {x} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  have hae : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ a ∧ x ≠ b :=
    (ae_iff.mpr (by simpa using hsing a)).and (ae_iff.mpr (by simpa using hsing b))
  have heq : Set.indicator s (1 : ℝ → ℝ) =ᵐ[gaussianReal 0 1] Set.indicator (Set.Icc a b) 1 := by
    filter_upwards [hae] with x ⟨hxa, hxb⟩
    by_cases hcc : x ∈ Set.Icc a b
    · simp [hcc, hs₁ ⟨lt_of_le_of_ne hcc.1 hxa.symm, lt_of_le_of_ne hcc.2 hxb⟩]
    · simp [hcc, show x ∉ s from fun h ↦ hcc (hs₂ h)]
  rw [gaussianHermiteCoeff_congr_ae heq 1]
  simpa using gaussianHermiteCoeff_indicator_Icc_succ hab 0

/-- First Gaussian Hermite coefficient of `1_{[a, b]}` (`a ≤ b`). -/
theorem gaussianHermiteCoeff_indicator_Icc_one {a b : ℝ} (hab : a ≤ b) :
    gaussianHermiteCoeff (Set.indicator (Set.Icc a b) 1) 1 =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b :=
  gaussianHermiteCoeff_indicator_one_of_between hab Set.Ioo_subset_Icc_self Subset.rfl

/-- First Gaussian Hermite coefficient of `1_{(a, b)}` (`a ≤ b`). -/
theorem gaussianHermiteCoeff_indicator_Ioo_one {a b : ℝ} (hab : a ≤ b) :
    gaussianHermiteCoeff (Set.indicator (Set.Ioo a b) 1) 1 =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b :=
  gaussianHermiteCoeff_indicator_one_of_between hab Subset.rfl Set.Ioo_subset_Icc_self

/-- First Gaussian Hermite coefficient of `1_{(a, b]}` (`a ≤ b`). -/
theorem gaussianHermiteCoeff_indicator_Ioc_one {a b : ℝ} (hab : a ≤ b) :
    gaussianHermiteCoeff (Set.indicator (Set.Ioc a b) 1) 1 =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b :=
  gaussianHermiteCoeff_indicator_one_of_between hab Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self

/-- First Gaussian Hermite coefficient of `1_{[a, b)}` (`a ≤ b`). -/
theorem gaussianHermiteCoeff_indicator_Ico_one {a b : ℝ} (hab : a ≤ b) :
    gaussianHermiteCoeff (Set.indicator (Set.Ico a b) 1) 1 =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b :=
  gaussianHermiteCoeff_indicator_one_of_between hab Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self

/-- First Gaussian Hermite coefficient of `1_{(-∞, b]}` equals `-φ(b)`. -/
theorem gaussianHermiteCoeff_indicator_Iic_one (b : ℝ) :
    gaussianHermiteCoeff (Set.indicator (Set.Iic b) 1) 1 = -gaussianPDFReal 0 1 b := by
  rw [gaussianHermiteCoeff_one, integral_indicator_gaussianReal_eq_setIntegral measurableSet_Iic]
  have hint : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) volume :=
    ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1
        ENNReal.one_ne_top).integrable le_rfl)).congr (Eventually.of_forall fun _ ↦ by
          simp [mul_comm])
  have hpdf_bot : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun x ↦ neg_sq x
    have hexp : Tendsto (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
        atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hsq.atTop_div_const zero_lt_two))).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    exact hexp.congr fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_one x).symm
  have hsub : Tendsto (fun a : ℝ ↦ gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b)
      atBot (𝓝 (-gaussianPDFReal 0 1 b)) := by
    simpa using hpdf_bot.sub (tendsto_const_nhds (x := gaussianPDFReal 0 1 b))
  refine tendsto_nhds_unique (MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume)
    (f := fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) b hint.integrableOn (a := id) tendsto_id)
    (hsub.congr' (eventually_le_atBot b |>.mono fun a hab ↦ ?_))
  have heq := gaussianHermiteCoeff_indicator_Icc_one hab
  rw [gaussianHermiteCoeff_one, integral_indicator_gaussianReal_eq_setIntegral measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at heq; exact heq.symm

/-- Every odd-degree Gaussian Hermite coefficient of `1_{[-s, s]}` vanishes. -/
theorem gaussianHermiteCoeff_indicator_Icc_neg_self_of_odd (s : ℝ) {k : ℕ} (hk : Odd k) :
    gaussianHermiteCoeff (Set.indicator (Set.Icc (-s) s) 1) k = 0 := by
  refine gaussianHermiteCoeff_eq_zero_of_even_odd (fun x ↦ ?_) hk
  have hmem : -x ∈ Set.Icc (-s) s ↔ x ∈ Set.Icc (-s) s := by
    simp only [Set.mem_Icc, neg_le_neg_iff, neg_le]; tauto
  by_cases hx : x ∈ Set.Icc (-s) s <;> simp [hx, hmem]

/-- The first Gaussian Hermite coefficient of `1_{[-s, s]}` vanishes by symmetry. -/
theorem gaussianHermiteCoeff_indicator_Icc_neg_self_one (s : ℝ) :
    gaussianHermiteCoeff (Set.indicator (Set.Icc (-s) s) 1) 1 = 0 :=
  gaussianHermiteCoeff_indicator_Icc_neg_self_of_odd s odd_one

/-- The second Gaussian Hermite coefficient of `1_{[-s, s]}` equals `-2 s φ(s)` for `s ≥ 0`. -/
theorem gaussianHermiteCoeff_indicator_Icc_neg_self_two {s : ℝ} (hs : 0 ≤ s) :
    gaussianHermiteCoeff (Set.indicator (Set.Icc (-s) s) 1) 2 = -2 * s * gaussianPDFReal 0 1 s := by
  have h := gaussianHermiteCoeff_indicator_Icc_succ (a := -s) (b := s) (by linarith) 1
  simp only [hermite_one, aeval_X, TauCeti.Probability.gaussianPDFReal_zero_neg] at h; linarith

end HermiteCoeff

/-! ### 2. Parseval Variance Identity -/

section Parseval

variable {f : ℝ → ℝ}

private lemma repr_toLp_eq_gaussianHermiteCoeff_div_sqrt (hf : MemLp f 2 (gaussianReal 0 1))
    (k : ℕ) :
    (TauCeti.gaussianHermiteHilbertBasis ℝ).repr (hf.toLp f) k =
      gaussianHermiteCoeff f k / Real.sqrt (k.factorial : ℝ) := by
  rw [TauCeti.gaussianHermiteHilbertBasis_repr_apply, gaussianHermiteCoeff_apply,
    div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

private lemma norm_sq_repr_toLp_eq (hf : MemLp f 2 (gaussianReal 0 1)) (k : ℕ) :
    ‖∫ x : ℝ, (algebraMap ℝ ℝ) (aeval x (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ)) *
        (hf.toLp f) x ∂(gaussianReal 0 1)‖ ^ 2 =
      gaussianHermiteCoeff f k ^ 2 / (k.factorial : ℝ) := by
  have hr := repr_toLp_eq_gaussianHermiteCoeff_div_sqrt hf k
  rw [TauCeti.gaussianHermiteHilbertBasis_repr_apply] at hr
  rw [hr, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg k.factorial)]

/-- Square-summability of normalized Gaussian Hermite coefficients for `f ∈ L²(N(0, 1))`. -/
theorem summable_gaussianHermiteCoeff_sq_div_factorial (hf : MemLp f 2 (gaussianReal 0 1)) :
    Summable (fun k : ℕ ↦ gaussianHermiteCoeff f k ^ 2 / (k.factorial : ℝ)) :=
  (TauCeti.summable_norm_sq_integral_hermite_mul_gaussianReal (hf.toLp f)).congr
    (norm_sq_repr_toLp_eq hf)

/-- **Parseval second-moment identity**: `∑' k, c_k(f)² / k! = ∫ x, f(x)² ∂N(0, 1)`. -/
theorem tsum_gaussianHermiteCoeff_sq_div_factorial (hf : MemLp f 2 (gaussianReal 0 1)) :
    ∑' k : ℕ, gaussianHermiteCoeff f k ^ 2 / (k.factorial : ℝ) =
      ∫ x, f x ^ 2 ∂(gaussianReal 0 1) := by
  have hnorm : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂(gaussianReal 0 1) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      (hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
  rw [← hnorm, ← TauCeti.tsum_norm_sq_integral_hermite_mul_gaussianReal (hf.toLp f)]
  exact tsum_congr fun k ↦ (norm_sq_repr_toLp_eq hf k).symm

/-- Square-summability of the positive-degree Gaussian Hermite coefficients. -/
theorem summable_succ_gaussianHermiteCoeff_sq_div_factorial (hf : MemLp f 2 (gaussianReal 0 1)) :
    Summable (fun k : ℕ ↦ gaussianHermiteCoeff f (k + 1) ^ 2 / ((k + 1).factorial : ℝ)) :=
  (summable_gaussianHermiteCoeff_sq_div_factorial hf).comp_injective Nat.succ_injective

/-- **Parseval variance identity**: `∑' k, c_{k+1}(f)² / (k+1)! = Var[f; gaussianReal 0 1]`. -/
theorem tsum_succ_gaussianHermiteCoeff_sq_div_factorial (hf : MemLp f 2 (gaussianReal 0 1)) :
    ∑' k : ℕ, gaussianHermiteCoeff f (k + 1) ^ 2 / ((k + 1).factorial : ℝ) =
      Var[f; gaussianReal 0 1] := by
  have hsplit := (summable_gaussianHermiteCoeff_sq_div_factorial hf).tsum_eq_zero_add
  rw [tsum_gaussianHermiteCoeff_sq_div_factorial hf, gaussianHermiteCoeff_zero,
    Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
  rw [variance_eq_sub hf]
  change _ = (∫ x, f x ^ 2 ∂(gaussianReal 0 1)) - (∫ x, f x ∂(gaussianReal 0 1)) ^ 2; linarith

end Parseval

/-! ### 3. Standard Bivariate Gaussian Law and Multivariate Bridge -/

section BivariateGaussian

private lemma sq_le_one_of_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : ρ ^ 2 ≤ 1 := by
  have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩)
  rwa [sq_abs] at hpow

private lemma strongDual_prod_apply (L : StrongDual ℝ (ℝ × ℝ)) (a b : ℝ) :
    L (a, b) = L (1, 0) * a + L (0, 1) * b := by
  have hab : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]

/-- The standard bivariate Gaussian measure on `ℝ × ℝ` with correlation `ρ`, realized as the law
of `(U, ρ U + √(1 - ρ²) V)` for independent `U, V ~ N(0, 1)`. -/
def bivariateStdGaussian (ρ : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))

lemma bivariateStdGaussian_def (ρ : ℝ) :
    bivariateStdGaussian ρ =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) := rfl

instance isProbabilityMeasure_bivariateStdGaussian (ρ : ℝ) :
    IsProbabilityMeasure (bivariateStdGaussian ρ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

@[simp] theorem bivariateStdGaussian_zero :
    bivariateStdGaussian 0 = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [bivariateStdGaussian_def]
  have hid : (fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ) * p.1 + Real.sqrt (1 - (0 : ℝ) ^ 2) * p.2)) = id := by
    ext p <;> simp
  rw [hid, Measure.map_id]

@[simp] theorem map_fst_bivariateStdGaussian (ρ : ℝ) :
    (bivariateStdGaussian ρ).map Prod.fst = gaussianReal 0 1 := by
  rw [bivariateStdGaussian_def, Measure.map_map measurable_fst (by fun_prop)]
  simp [Function.comp_def]

/-- `Prod.fst` is measure-preserving from `bivariateStdGaussian ρ` to `gaussianReal 0 1`. -/
theorem measurePreserving_fst_bivariateStdGaussian (ρ : ℝ) :
    MeasurePreserving Prod.fst (bivariateStdGaussian ρ) (gaussianReal 0 1) :=
  ⟨measurable_fst, map_fst_bivariateStdGaussian ρ⟩

/-- For `ρ ∈ [-1, 1]`, the second marginal of `bivariateStdGaussian ρ` is `gaussianReal 0 1`. -/
theorem map_snd_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdGaussian ρ).map Prod.snd = gaussianReal 0 1 := by
  have hcomb : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr (sq_le_one_of_mem_Icc hρ))]; ring
  rw [bivariateStdGaussian_def, Measure.map_map measurable_snd (by fun_prop)]
  exact TauCeti.Probability.gaussianReal_map_linear_combination ρ _ hcomb

/-- For `ρ ∈ [-1, 1]`, `Prod.snd` is measure-preserving to `gaussianReal 0 1`. -/
theorem measurePreserving_snd_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving Prod.snd (bivariateStdGaussian ρ) (gaussianReal 0 1) :=
  ⟨measurable_snd, map_snd_bivariateStdGaussian hρ⟩

/-- Dual characteristic function of `bivariateStdGaussian ρ` for `ρ ∈ [-1, 1]`. -/
theorem charFunDual_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (bivariateStdGaussian ρ) L =
      Complex.exp (-(((L (1, 0) : ℂ) ^ 2 + 2 * (ρ : ℂ) * (L (1, 0) : ℂ) * (L (0, 1) : ℂ) +
        (L (0, 1) : ℂ) ^ 2) / 2)) := by
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2); set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  have hσ2 : ρ ^ 2 + σ ^ 2 = 1 := by
    dsimp only [σ]; linarith [Real.sq_sqrt (sub_nonneg.mpr (sq_le_one_of_mem_Icc hρ))]
  rw [charFunDual_apply, bivariateStdGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  have hrhs : (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (p.1, ρ * p.1 + σ * p.2)) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑p.1 * Complex.I) *
        Complex.exp (↑(t₂ * σ) * ↑p.2 * Complex.I) := by
    ext p; rw [strongDual_prod_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hrhs, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun u : ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑u * Complex.I))
    (fun v : ℝ ↦ Complex.exp (↑(t₂ * σ) * ↑v * Complex.I)), ← charFun_apply_real,
    ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hquadC := congrArg Complex.ofReal (show (t₁ + t₂ * ρ) ^ 2 + (t₂ * σ) ^ 2 =
    t₁ ^ 2 + 2 * ρ * t₁ * t₂ + t₂ ^ 2 by linear_combination t₂ ^ 2 * hσ2)
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul]; push_cast at hquadC ⊢; linear_combination -hquadC / 2

/-- A `2 × 2` symmetric real matrix with unit diagonal and off-diagonal `ρ ∈ [-1, 1]` is PSD. -/
theorem posSemidef_fin2_of_unitDiag {S : Matrix (Fin 2) (Fin 2) ℝ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (h00 : S 0 0 = 1) (h11 : S 1 1 = 1)
    (h01 : S 0 1 = ρ) (h10 : S 1 0 = ρ) : S.PosSemidef := by
  have hρ2 := sq_le_one_of_mem_Icc hρ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]
  · simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, h00, h11, h01, h10]
    have hsq : x 0 * (1 * x 0 + ρ * x 1) + x 1 * (ρ * x 0 + 1 * x 1) =
        (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 := by ring
    rw [hsq]; nlinarith [sq_nonneg (x 0 + ρ * x 1), sq_nonneg (x 1)]

/-- Coordinate-pair bridge from `multivariateGaussian 0 S`: for any PSD `S` with
`S i i = 1` and `S j j = 1`, `(x i, x j)` has law `bivariateStdGaussian (S i j)`. -/
theorem map_coordPair_multivariateGaussian_eq_bivariateStdGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι} (hi : S i i = 1) (hj : S j j = 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun x ↦ (x i, x j)) =
      bivariateStdGaussian (S i j) := by
  have hsymm : S j i = S i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
  have hquad : ∀ a b : ℝ,
      let v : ι → ℝ := fun k ↦ (if k = i then a else 0) + (if k = j then b else 0)
      v ⬝ᵥ S *ᵥ v = a ^ 2 + 2 * S i j * a * b + b ^ 2 := fun a b ↦ by
    dsimp only; simp only [dotProduct, mulVec, add_mul, mul_add, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hi, hj, hsymm]; ring
  have hρ : S i j ∈ Set.Icc (-1 : ℝ) 1 := by
    have hge : ∀ c : ℝ, 0 ≤ 1 + 2 * S i j * c + c ^ 2 := fun c ↦ by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2
        (fun k ↦ (if k = i then (1 : ℝ) else 0) + (if k = j then c else 0))
      rw [star_trivial, hquad 1 c] at hv; linarith
    exact ⟨by linarith [hge 1], by linarith [hge (-1)]⟩
  apply Measure.ext_of_charFunDual; ext L
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  let v : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun k ↦ (if k = i then t₁ else 0) + (if k = j then t₂ else 0))
  have hlhs_fn : (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (↑(L (x i, x j)) * Complex.I)) =
      fun x : EuclideanSpace ℝ ι ↦ Complex.exp (↑(inner ℝ x v) * Complex.I) := by
    ext x; rw [strongDual_prod_apply]; congr 2
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, add_mul, ite_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop), hlhs_fn, ← charFun_apply,
    charFun_multivariateGaussian hS v, charFunDual_bivariateStdGaussian hρ L]
  congr 1; simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [congrArg Complex.ofReal (hquad t₁ t₂)]; push_cast; ring

/-- `2 × 2` bridge from `multivariateGaussian 0 S` to `bivariateStdGaussian ρ`. -/
theorem map_pair_multivariateGaussian_eq_bivariateStdGaussian
    {S : Matrix (Fin 2) (Fin 2) ℝ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (h00 : S 0 0 = 1) (h11 : S 1 1 = 1) (h01 : S 0 1 = ρ) (h10 : S 1 0 = ρ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).map (fun x ↦ (x 0, x 1)) =
      bivariateStdGaussian ρ := by
  simpa only [h01] using map_coordPair_multivariateGaussian_eq_bivariateStdGaussian
    (posSemidef_fin2_of_unitDiag hρ h00 h11 h01 h10) h00 h11

/-- `HasLaw` coordinate-pair extraction from a centered multivariate Gaussian vector. -/
theorem HasLaw.hasLaw_coordPair_bivariateStdGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    {i j : ι} (hi : S i i = 1) (hj : S j j = 1) :
    HasLaw (fun ω ↦ (Z ω i, Z ω j)) (bivariateStdGaussian (S i j)) P :=
  (⟨by fun_prop, map_coordPair_multivariateGaussian_eq_bivariateStdGaussian hS hi hj⟩ :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ (x i, x j)) (bivariateStdGaussian (S i j))
      (multivariateGaussian 0 S)).fun_comp hZ

end BivariateGaussian

/-! ### 4. Unconditional Bivariate Gaussian Hermite Covariance Expansion -/

section HermiteExpansion

private lemma inner_compMeasurePreserving_basis {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (m n : ℕ) :
    inner ℝ
      (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_bivariateStdGaussian ρ)
        (E := ℝ) (p := 2) (TauCeti.gaussianHermiteHilbertBasis ℝ m))
      (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (measurePreserving_snd_bivariateStdGaussian hρ)
        (E := ℝ) (p := 2) (TauCeti.gaussianHermiteHilbertBasis ℝ n)) =
      if m = n then ρ ^ m else 0 := by
  let mp₁ := measurePreserving_fst_bivariateStdGaussian ρ
  let mp₂ := measurePreserving_snd_bivariateStdGaussian hρ
  let u := Lp.compMeasurePreservingₗᵢ ℝ Prod.fst mp₁ (E := ℝ) (p := 2)
    (TauCeti.gaussianHermiteHilbertBasis ℝ m)
  let v := Lp.compMeasurePreservingₗᵢ ℝ Prod.snd mp₂ (E := ℝ) (p := 2)
    (TauCeti.gaussianHermiteHilbertBasis ℝ n)
  have h1 : ⇑u =ᵐ[bivariateStdGaussian ρ]
      fun p : ℝ × ℝ ↦ aeval p.1 (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ) :=
    (Lp.coeFn_compMeasurePreserving _ mp₁).trans <| by
      simpa only [Function.comp_def, Algebra.algebraMap_self, RingHom.id_apply] using
        mp₁.quasiMeasurePreserving.ae_eq_comp (TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ m)
  have h2 : ⇑v =ᵐ[bivariateStdGaussian ρ]
      fun p : ℝ × ℝ ↦ aeval p.2 (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ) :=
    (Lp.coeFn_compMeasurePreserving _ mp₂).trans <| by
      simpa only [Function.comp_def, Algebra.algebraMap_self, RingHom.id_apply] using
        mp₂.quasiMeasurePreserving.ae_eq_comp (TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ n)
  have hcongr : inner ℝ u v = (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
      ∫ p : ℝ × ℝ, aeval p.1 (Polynomial.hermite m) * aeval p.2 (Polynomial.hermite n)
        ∂(bivariateStdGaussian ρ) := by
    rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [h1, h2] with p hp₁ hp₂; rw [hp₁, hp₂, RCLike.inner_apply, conj_trivial]; ring
  change inner ℝ u v = _
  rw [hcongr, bivariateStdGaussian_def, integral_map (by fun_prop) (by fun_prop),
    integral_hermite_mul_correlated_gaussianReal hρ m n]
  split_ifs with hmn
  · subst hmn
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    rw [Real.mul_self_sqrt hfac.le, ← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul]
  · rw [mul_zero]

private lemma hasSum_toLp_gaussianHermite {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    HasSum (fun k : ℕ ↦
      (gaussianHermiteCoeff f k / Real.sqrt (k.factorial : ℝ)) •
        TauCeti.gaussianHermiteHilbertBasis ℝ k) (hf.toLp f) := by
  refine (TauCeti.hasSum_gaussianHermite_expansion (hf.toLp f)).congr_fun fun k ↦ ?_
  have hr := repr_toLp_eq_gaussianHermiteCoeff_div_sqrt hf k
  rw [TauCeti.gaussianHermiteHilbertBasis_repr_apply] at hr; rw [hr]

variable {f g : ℝ → ℝ} {ρ : ℝ}

/-- **Unconditional bivariate Gaussian Hermite `HasSum` expansion** for `f, g ∈ L²(N(0, 1))` and
`ρ ∈ [-1, 1]`. -/
theorem hasSum_gaussianHermiteCoeff_mul_pow
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦
      gaussianHermiteCoeff f k * gaussianHermiteCoeff g k / (k.factorial : ℝ) * ρ ^ k)
      (∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(bivariateStdGaussian ρ)) := by
  let mp₁ := measurePreserving_fst_bivariateStdGaussian ρ
  let mp₂ := measurePreserving_snd_bivariateStdGaussian hρ
  let I₁ := Lp.compMeasurePreservingₗᵢ ℝ Prod.fst mp₁ (E := ℝ) (p := 2)
  let I₂ := Lp.compMeasurePreservingₗᵢ ℝ Prod.snd mp₂ (E := ℝ) (p := 2)
  let u := hf.toLp f; let v := hg.toLp g
  have hstep1 : ∀ m : ℕ, inner ℝ (I₁ (TauCeti.gaussianHermiteHilbertBasis ℝ m)) (I₂ v) =
      gaussianHermiteCoeff g m / Real.sqrt (m.factorial : ℝ) * ρ ^ m := fun m ↦ by
    refine (((((hasSum_toLp_gaussianHermite hg).mapL I₂.toContinuousLinearMap).mapL
      (innerSL ℝ (I₁ (TauCeti.gaussianHermiteHilbertBasis ℝ m)))).congr_fun fun n ↦ ?_)).unique
      (hasSum_ite_eq m _)
    simp only [innerSL_apply_apply, map_smul, LinearIsometry.coe_toContinuousLinearMap, smul_eq_mul]
    rw [inner_compMeasurePreserving_basis hρ m n]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm, Ne.symm hnm]
  have hstep2 : HasSum (fun m : ℕ ↦
      gaussianHermiteCoeff f m * gaussianHermiteCoeff g m / (m.factorial : ℝ) * ρ ^ m)
      (inner ℝ (I₂ v) (I₁ u)) := by
    refine (((hasSum_toLp_gaussianHermite hf).mapL I₁.toContinuousLinearMap).mapL
      (innerSL ℝ (I₂ v))).congr_fun fun m ↦ ?_
    simp only [innerSL_apply_apply, map_smul, LinearIsometry.coe_toContinuousLinearMap, smul_eq_mul]
    rw [real_inner_comm, hstep1 m]
    have hsq : Real.sqrt (m.factorial : ℝ) ^ 2 = (m.factorial : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg m.factorial)
    field_simp; rw [hsq]; ring
  have hinner_eq : inner ℝ (I₂ v) (I₁ u) =
      ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(bivariateStdGaussian ρ) := by
    rw [L2.inner_def]
    have hu_ae : ⇑(I₁ u) =ᵐ[bivariateStdGaussian ρ] fun p : ℝ × ℝ ↦ f p.1 :=
      (Lp.coeFn_compMeasurePreserving u mp₁).trans
        (mp₁.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
    have hv_ae : ⇑(I₂ v) =ᵐ[bivariateStdGaussian ρ] fun p : ℝ × ℝ ↦ g p.2 :=
      (Lp.coeFn_compMeasurePreserving v mp₂).trans
        (mp₂.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hv_ae] with p hp₁ hp₂; rw [hp₁, hp₂, RCLike.inner_apply, conj_trivial]
  rwa [hinner_eq] at hstep2

/-- Summability of the bivariate Gaussian Hermite product series. -/
theorem summable_gaussianHermiteCoeff_mul_pow
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun k : ℕ ↦
      gaussianHermiteCoeff f k * gaussianHermiteCoeff g k / (k.factorial : ℝ) * ρ ^ k) :=
  (hasSum_gaussianHermiteCoeff_mul_pow hf hg hρ).summable

/-- **Unconditional bivariate Gaussian Hermite expectation expansion**. -/
theorem integral_mul_bivariateStdGaussian_eq_tsum
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(bivariateStdGaussian ρ) =
      ∑' k : ℕ,
        gaussianHermiteCoeff f k * gaussianHermiteCoeff g k / (k.factorial : ℝ) * ρ ^ k :=
  (hasSum_gaussianHermiteCoeff_mul_pow hf hg hρ).tsum_eq.symm

/-- **Unconditional bivariate Gaussian Hermite covariance expansion**. -/
theorem covariance_bivariateStdGaussian_eq_tsum
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ g p.2; bivariateStdGaussian ρ] =
      ∑' k : ℕ,
        gaussianHermiteCoeff f (k + 1) * gaussianHermiteCoeff g (k + 1) /
          ((k + 1).factorial : ℝ) * ρ ^ (k + 1) := by
  have mp₁ := measurePreserving_fst_bivariateStdGaussian ρ
  have mp₂ := measurePreserving_snd_bivariateStdGaussian hρ
  change cov[f ∘ Prod.fst, g ∘ Prod.snd; bivariateStdGaussian ρ] = _
  rw [covariance_eq_sub (hf.comp_measurePreserving mp₁) (hg.comp_measurePreserving mp₂)]
  have hm₁ : ∫ p : ℝ × ℝ, f p.1 ∂(bivariateStdGaussian ρ) = ∫ x, f x ∂(gaussianReal 0 1) := by
    have h := integral_map (μ := bivariateStdGaussian ρ) measurable_fst.aemeasurable
      (by rw [map_fst_bivariateStdGaussian]; exact hf.aestronglyMeasurable)
    rw [map_fst_bivariateStdGaussian] at h; exact h.symm
  have hm₂ : ∫ p : ℝ × ℝ, g p.2 ∂(bivariateStdGaussian ρ) = ∫ x, g x ∂(gaussianReal 0 1) := by
    have h := integral_map (μ := bivariateStdGaussian ρ) measurable_snd.aemeasurable
      (by rw [map_snd_bivariateStdGaussian hρ]; exact hg.aestronglyMeasurable)
    rw [map_snd_bivariateStdGaussian hρ] at h; exact h.symm
  change (∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(bivariateStdGaussian ρ)) -
      (∫ p : ℝ × ℝ, f p.1 ∂(bivariateStdGaussian ρ)) *
        (∫ p : ℝ × ℝ, g p.2 ∂(bivariateStdGaussian ρ)) = _
  rw [hm₁, hm₂, integral_mul_bivariateStdGaussian_eq_tsum hf hg hρ,
    (summable_gaussianHermiteCoeff_mul_pow hf hg hρ).tsum_eq_zero_add]
  simp only [gaussianHermiteCoeff_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one, add_sub_cancel_left]

section HasLawTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
  (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
  (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
  (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))

include hXY hρ hf hg

private lemma HasLaw.covariance_eq_bivariateStdGaussian :
    cov[fun ω ↦ f (X ω), fun ω ↦ g (Y ω); P] =
      cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ g p.2; bivariateStdGaussian ρ] := by
  have hf1 :=
    (hf.comp_measurePreserving (measurePreserving_fst_bivariateStdGaussian ρ)).aestronglyMeasurable
  have hg2 :=
    (hg.comp_measurePreserving (measurePreserving_snd_bivariateStdGaussian hρ)).aestronglyMeasurable
  have hmap := covariance_map_fun (μ := P) (Z := fun ω ↦ (X ω, Y ω))
    (X := fun p : ℝ × ℝ ↦ f p.1) (Y := fun p : ℝ × ℝ ↦ g p.2)
    (by rwa [hXY.map_eq]) (by rwa [hXY.map_eq]) hXY.aemeasurable
  rw [hXY.map_eq] at hmap; exact hmap.symm

/-- `HasLaw` transfer of the bivariate Gaussian Hermite expectation expansion. -/
theorem HasLaw.integral_mul_eq_tsum_gaussianHermiteCoeff :
    ∫ ω, f (X ω) * g (Y ω) ∂P =
      ∑' k : ℕ,
        gaussianHermiteCoeff f k * gaussianHermiteCoeff g k / (k.factorial : ℝ) * ρ ^ k := by
  have hf1 :=
    (hf.comp_measurePreserving (measurePreserving_fst_bivariateStdGaussian ρ)).aestronglyMeasurable
  have hg2 :=
    (hg.comp_measurePreserving (measurePreserving_snd_bivariateStdGaussian hρ)).aestronglyMeasurable
  have hcomp := hXY.integral_comp (f := fun p : ℝ × ℝ ↦ f p.1 * g p.2) (hf1.mul hg2)
  rw [Function.comp_def] at hcomp
  exact hcomp.trans (integral_mul_bivariateStdGaussian_eq_tsum hf hg hρ)

/-- `HasLaw` transfer of the bivariate Gaussian Hermite covariance expansion. -/
theorem HasLaw.covariance_eq_tsum_gaussianHermiteCoeff :
    cov[fun ω ↦ f (X ω), fun ω ↦ g (Y ω); P] =
      ∑' k : ℕ,
        gaussianHermiteCoeff f (k + 1) * gaussianHermiteCoeff g (k + 1) /
          ((k + 1).factorial : ℝ) * ρ ^ (k + 1) := by
  rw [hXY.covariance_eq_bivariateStdGaussian hρ hf hg]
  exact covariance_bivariateStdGaussian_eq_tsum hf hg hρ

end HasLawTransfer
end HermiteExpansion

/-! ### 5. Sharp General Covariance Bounds -/

section CovarianceBounds

private lemma abs_tsum_mul_le_mul_sqrt {a b w : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) (hw : ∀ k, |w k| ≤ C) :
    |∑' k : ℕ, a k * b k * w k| ≤ C * Real.sqrt ((∑' k : ℕ, a k ^ 2) * (∑' k : ℕ, b k ^ 2)) := by
  have hab_abs : Summable fun k ↦ |a k * b k| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      have h := two_mul_le_add_sq |a k| |b k|; rw [sq_abs, sq_abs] at h; rw [abs_mul]; linarith)
      ((ha.add hb).div_const 2)
  have hterm : Summable fun k ↦ |a k * b k * w k| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      rw [abs_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _))
      (hab_abs.mul_left C)
  have hcs : ∑' k : ℕ, |a k * b k| ≤ Real.sqrt ((∑' k : ℕ, a k ^ 2) * (∑' k : ℕ, b k ^ 2)) := by
    refine hab_abs.tsum_le_of_sum_le fun s ↦ Real.le_sqrt_of_sq_le ?_
    have h1 : (∑ k ∈ s, |a k * b k|) ^ 2 ≤ (∑ k ∈ s, a k ^ 2) * (∑ k ∈ s, b k ^ 2) := by
      simpa only [abs_mul, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ |a k|) (fun k ↦ |b k|)
    exact h1.trans <| mul_le_mul (ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  calc |∑' k : ℕ, a k * b k * w k|
      ≤ ∑' k : ℕ, |a k * b k * w k| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k ↦ a k * b k * w k)
          (by simpa only [Real.norm_eq_abs] using hterm)
    _ ≤ ∑' k : ℕ, C * |a k * b k| := hterm.tsum_le_tsum (fun k ↦ by
        rw [abs_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _))
        (hab_abs.mul_left C)
    _ = C * ∑' k : ℕ, |a k * b k| := tsum_mul_left
    _ ≤ C * Real.sqrt ((∑' k : ℕ, a k ^ 2) * (∑' k : ℕ, b k ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hC

private lemma abs_tsum_shift_gaussianHermiteCoeff_le {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (d : ℕ) (hd : 1 ≤ d) :
    |∑' k : ℕ, gaussianHermiteCoeff f (k + d) * gaussianHermiteCoeff g (k + d) /
        ((k + d).factorial : ℝ) * ρ ^ (k + d)| ≤
      |ρ| ^ d * Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  let a : ℕ → ℝ := fun k ↦ gaussianHermiteCoeff f (k + d) / Real.sqrt (((k + d).factorial : ℝ))
  let b : ℕ → ℝ := fun k ↦ gaussianHermiteCoeff g (k + d) / Real.sqrt (((k + d).factorial : ℝ))
  have hsq : ∀ (h : ℝ → ℝ) (k : ℕ),
      (gaussianHermiteCoeff h (k + d) / Real.sqrt (((k + d).factorial : ℝ))) ^ 2 =
        gaussianHermiteCoeff h (k + d) ^ 2 / ((k + d).factorial : ℝ) := fun _ _ ↦ by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hab : ∀ k : ℕ, a k * b k = gaussianHermiteCoeff f (k + d) *
      gaussianHermiteCoeff g (k + d) / ((k + d).factorial : ℝ) := fun _ ↦ by
    simp only [a, b, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsum : ∀ {h : ℝ → ℝ}, MemLp h 2 (gaussianReal 0 1) →
      Summable (fun k : ℕ ↦ gaussianHermiteCoeff h (k + d) ^ 2 / ((k + d).factorial : ℝ)) :=
    fun hh ↦ (summable_gaussianHermiteCoeff_sq_div_factorial hh).comp_injective
      (add_left_injective d)
  have hle : ∀ {h : ℝ → ℝ}, MemLp h 2 (gaussianReal 0 1) →
      ∑' k : ℕ, gaussianHermiteCoeff h (k + d) ^ 2 / ((k + d).factorial : ℝ) ≤
        Var[h; gaussianReal 0 1] := fun {h} hh ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [← tsum_succ_gaussianHermiteCoeff_sq_div_factorial hh]
    have hsp := (summable_succ_gaussianHermiteCoeff_sq_div_factorial hh).sum_add_tsum_nat_add m
    simp only [Nat.add_assoc] at hsp
    linarith [Finset.sum_nonneg (s := Finset.range m)
      (f := fun i ↦ gaussianHermiteCoeff h (i + 1) ^ 2 / ((i + 1).factorial : ℝ))
      fun _ _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)]
  have hbound := abs_tsum_mul_le_mul_sqrt (a := a) (b := b) (w := fun k ↦ ρ ^ (k + d))
    (pow_nonneg (abs_nonneg ρ) d) ((funext (hsq f)).symm ▸ hsum hf)
    ((funext (hsq g)).symm ▸ hsum hg) fun k ↦ by
      rw [abs_pow, pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg ρ) d)
        (pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩))
  have hsqrt : Real.sqrt ((∑' k : ℕ, a k ^ 2) * (∑' k : ℕ, b k ^ 2)) ≤
      Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
    simp only [a, b, hsq]
    exact Real.sqrt_le_sqrt (mul_le_mul (hle hf) (hle hg)
      (tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (variance_nonneg f (gaussianReal 0 1)))
  simpa only [hab] using hbound.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))

variable {f g : ℝ → ℝ} {ρ : ℝ}

/-- **Gebelein's covariance inequality** on `bivariateStdGaussian ρ`. -/
theorem abs_covariance_bivariateStdGaussian_le
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ g p.2; bivariateStdGaussian ρ]| ≤
      |ρ| * Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  rw [covariance_bivariateStdGaussian_eq_tsum hf hg hρ]
  simpa only [pow_one] using abs_tsum_shift_gaussianHermiteCoeff_le hf hg hρ 1 le_rfl

/-- **Quadratic remainder bound after the first Hermite term** on `bivariateStdGaussian ρ`. -/
theorem abs_covariance_bivariateStdGaussian_sub_first_term_le
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ g p.2; bivariateStdGaussian ρ] -
        gaussianHermiteCoeff f 1 * gaussianHermiteCoeff g 1 * ρ| ≤
      ρ ^ 2 * Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  have hs1 : Summable (fun k : ℕ ↦
      gaussianHermiteCoeff f (k + 1) * gaussianHermiteCoeff g (k + 1) /
        ((k + 1).factorial : ℝ) * ρ ^ (k + 1)) :=
    (summable_gaussianHermiteCoeff_mul_pow hf hg hρ).comp_injective Nat.succ_injective
  rw [covariance_bivariateStdGaussian_eq_tsum hf hg hρ, hs1.tsum_eq_zero_add]
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one, add_sub_cancel_left]
  simpa only [sq_abs] using abs_tsum_shift_gaussianHermiteCoeff_le hf hg hρ 2 (by omega)

/-- **Quadratic covariance bound when either function is even** on `bivariateStdGaussian ρ`. -/
theorem abs_covariance_bivariateStdGaussian_le_sq_of_even
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (heven : (∀ x, f (-x) = f x) ∨ (∀ x, g (-x) = g x)) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ g p.2; bivariateStdGaussian ρ]| ≤
      ρ ^ 2 * Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  have h1 : gaussianHermiteCoeff f 1 * gaussianHermiteCoeff g 1 * ρ = 0 := by
    rcases heven with hfe | hge
    · rw [gaussianHermiteCoeff_eq_zero_of_even_odd hfe odd_one, zero_mul, zero_mul]
    · rw [gaussianHermiteCoeff_eq_zero_of_even_odd hge odd_one, mul_zero, zero_mul]
  simpa only [h1, sub_zero] using abs_covariance_bivariateStdGaussian_sub_first_term_le hf hg hρ

/-- Same-function quadratic covariance bound for an even `f ∈ L²(N(0, 1))`. -/
theorem abs_covariance_bivariateStdGaussian_self_le_sq_of_even
    (hf : MemLp f 2 (gaussianReal 0 1)) (heven : ∀ x, f (-x) = f x)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ f p.2; bivariateStdGaussian ρ]| ≤
      ρ ^ 2 * Var[f; gaussianReal 0 1] := by
  simpa only [Real.sqrt_mul_self (variance_nonneg f (gaussianReal 0 1))] using
    abs_covariance_bivariateStdGaussian_le_sq_of_even hf hf (Or.inl heven) hρ

section HasLawBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
  (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
  (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)

include hXY hρ

/-- `HasLaw` form of Gebelein's `|ρ|` covariance bound. -/
theorem HasLaw.abs_covariance_le_abs_mul_sqrt_var
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    |cov[fun ω ↦ f (X ω), fun ω ↦ g (Y ω); P]| ≤
      |ρ| * Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  rw [hXY.covariance_eq_bivariateStdGaussian hρ hf hg]
  exact abs_covariance_bivariateStdGaussian_le hf hg hρ

/-- `HasLaw` form of the quadratic remainder bound after subtracting the first Hermite term. -/
theorem HasLaw.abs_covariance_sub_first_term_le
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    |cov[fun ω ↦ f (X ω), fun ω ↦ g (Y ω); P] -
        gaussianHermiteCoeff f 1 * gaussianHermiteCoeff g 1 * ρ| ≤
      ρ ^ 2 * Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  rw [hXY.covariance_eq_bivariateStdGaussian hρ hf hg]
  exact abs_covariance_bivariateStdGaussian_sub_first_term_le hf hg hρ

/-- `HasLaw` form of the quadratic covariance bound when either `f` or `g` is even. -/
theorem HasLaw.abs_covariance_le_sq_mul_sqrt_var_of_even
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (heven : (∀ x, f (-x) = f x) ∨ (∀ x, g (-x) = g x)) :
    |cov[fun ω ↦ f (X ω), fun ω ↦ g (Y ω); P]| ≤
      ρ ^ 2 * Real.sqrt (Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  rw [hXY.covariance_eq_bivariateStdGaussian hρ hf hg]
  exact abs_covariance_bivariateStdGaussian_le_sq_of_even hf hg heven hρ

/-- `HasLaw` same-function quadratic covariance bound for an even `f ∈ L²(N(0, 1))`. -/
theorem HasLaw.abs_covariance_self_le_sq_mul_var_of_even
    (hf : MemLp f 2 (gaussianReal 0 1)) (heven : ∀ x, f (-x) = f x) :
    |cov[fun ω ↦ f (X ω), fun ω ↦ f (Y ω); P]| ≤ ρ ^ 2 * Var[f; gaussianReal 0 1] := by
  simpa only [Real.sqrt_mul_self (variance_nonneg f (gaussianReal 0 1))] using
    hXY.abs_covariance_le_sq_mul_sqrt_var_of_even hρ hf hf (Or.inl heven)

end HasLawBounds
end CovarianceBounds

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma aeval_hermite_two (x : ℝ) : aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by
  rw [Polynomial.hermite_succ, Polynomial.hermite_one]; simp [sq]

private lemma covariance_hermite_succ_bivariateStdGaussian (m : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    cov[fun p : ℝ × ℝ ↦ aeval p.1 (Polynomial.hermite (m + 1)),
        fun p : ℝ × ℝ ↦ aeval p.2 (Polynomial.hermite (m + 1)); bivariateStdGaussian ρ] =
      ((m + 1).factorial : ℝ) * ρ ^ (m + 1) := by
  rw [covariance_bivariateStdGaussian_eq_tsum (memLp_two_aeval_hermite (m + 1))
    (memLp_two_aeval_hermite (m + 1)) hρ]
  have hterm : (fun k : ℕ ↦
      gaussianHermiteCoeff (fun x ↦ aeval x (Polynomial.hermite (m + 1))) (k + 1) *
        gaussianHermiteCoeff (fun x ↦ aeval x (Polynomial.hermite (m + 1))) (k + 1) /
          ((k + 1).factorial : ℝ) * ρ ^ (k + 1)) =
      fun k : ℕ ↦ if k = m then ((m + 1).factorial : ℝ) * ρ ^ (m + 1) else 0 := by
    ext k; rw [gaussianHermiteCoeff_hermite]
    by_cases hk : k = m
    · subst hk
      have hpos : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [↓reduceIte]; field_simp [hpos]
    · simp [hk, Ne.symm hk]
  rw [hterm, tsum_ite_eq]

/-- Exact variance of `H₂(x) = x² - 1` under `gaussianReal 0 1`. -/
theorem variance_hermite_two_gaussianReal :
    Var[fun x : ℝ ↦ x ^ 2 - 1; gaussianReal 0 1] = 2 := by
  have hfun : (fun x : ℝ ↦ x ^ 2 - 1) = fun x : ℝ ↦ aeval x (Polynomial.hermite 2) :=
    funext fun x ↦ (aeval_hermite_two x).symm
  rw [hfun, ← tsum_succ_gaussianHermiteCoeff_sq_div_factorial (memLp_two_aeval_hermite 2)]
  have hterm : (fun k : ℕ ↦
      gaussianHermiteCoeff (fun x ↦ aeval x (Polynomial.hermite 2)) (k + 1) ^ 2 /
        ((k + 1).factorial : ℝ)) = fun k : ℕ ↦ if k = 1 then (2 : ℝ) else 0 := by
    ext k; rw [gaussianHermiteCoeff_hermite]
    by_cases hk : k = 1
    · subst hk; norm_num [Nat.factorial]
    · have hne : (2 : ℕ) ≠ k + 1 := by omega
      simp [hk, hne]
  rw [hterm, tsum_ite_eq]

/-- Exact covariance of `H₂(X) = X² - 1` and `H₂(Y) = Y² - 1` under `bivariateStdGaussian ρ`. -/
theorem covariance_hermite_two_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    cov[fun p : ℝ × ℝ ↦ p.1 ^ 2 - 1, fun p : ℝ × ℝ ↦ p.2 ^ 2 - 1; bivariateStdGaussian ρ] =
      2 * ρ ^ 2 := by
  have h := covariance_hermite_succ_bivariateStdGaussian 1 hρ
  have hfac : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac] at h; simpa only [← aeval_hermite_two] using h

/-- Sharpness witness: equality in the even `ρ²` bound is attained by `x² - 1`. -/
theorem exists_even_covariance_eq_sq_mul_var {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ f : ℝ → ℝ, MemLp f 2 (gaussianReal 0 1) ∧ (∀ x, f (-x) = f x) ∧
      0 < Var[f; gaussianReal 0 1] ∧
      cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ f p.2; bivariateStdGaussian ρ] =
        ρ ^ 2 * Var[f; gaussianReal 0 1] := by
  refine ⟨fun x ↦ x ^ 2 - 1, by simpa only [aeval_hermite_two] using memLp_two_aeval_hermite 2,
    fun x ↦ by ring, by rw [variance_hermite_two_gaussianReal]; norm_num, ?_⟩
  rw [covariance_hermite_two_bivariateStdGaussian hρ, variance_hermite_two_gaussianReal]; ring

/-- Strict separation witness: for `0 < |ρ| < 1`, the even `ρ²` bound is attained by `x² - 1`
and strictly improves on Gebelein's `|ρ|` bound. -/
theorem exists_even_covariance_lt_abs_mul_var {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) :
    ∃ f : ℝ → ℝ, MemLp f 2 (gaussianReal 0 1) ∧ (∀ x, f (-x) = f x) ∧
      |cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ f p.2; bivariateStdGaussian ρ]| =
        ρ ^ 2 * Var[f; gaussianReal 0 1] ∧
      |cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ f p.2; bivariateStdGaussian ρ]| <
        |ρ| * Var[f; gaussianReal 0 1] := by
  have hρ : ρ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hρ1.le
  refine ⟨fun x ↦ x ^ 2 - 1, by simpa only [aeval_hermite_two] using memLp_two_aeval_hermite 2,
    fun x ↦ by ring, ?_, ?_⟩
  · rw [covariance_hermite_two_bivariateStdGaussian hρ, variance_hermite_two_gaussianReal,
      abs_of_nonneg (by positivity)]; ring
  · rw [covariance_hermite_two_bivariateStdGaussian hρ, variance_hermite_two_gaussianReal,
      abs_of_nonneg (by positivity)]; nlinarith [sq_abs ρ]

/-- Hypothesis-sharpness witness: dropping evenness breaks the `ρ²` bound for `0 < |ρ| < 1`. -/
theorem exists_non_even_covariance_gt_sq_mul_var {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) :
    ∃ f : ℝ → ℝ, MemLp f 2 (gaussianReal 0 1) ∧ ¬ (∀ x, f (-x) = f x) ∧
      ρ ^ 2 * Var[f; gaussianReal 0 1] <
        |cov[fun p : ℝ × ℝ ↦ f p.1, fun p : ℝ × ℝ ↦ f p.2; bivariateStdGaussian ρ]| := by
  have hcov : cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.2; bivariateStdGaussian ρ] = ρ := by
    simpa [hermite_one, aeval_X] using
      covariance_hermite_succ_bivariateStdGaussian 0 (abs_le.mp hρ1.le)
  refine ⟨fun x ↦ x, memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top, fun h ↦ by linarith [h 1], ?_⟩
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 1] = 1 := by simp
  rw [hcov, hvar, mul_one]; nlinarith [sq_abs ρ]

end Witnesses

end ProbabilityTheory
