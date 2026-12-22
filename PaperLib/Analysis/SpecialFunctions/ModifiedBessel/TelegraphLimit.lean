/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.TelegraphKernel

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics

/-!
# Hydrodynamic Diffusion Limits of One- and Two-Dimensional Telegraph Kernels

Pointwise convergence of Kac's one-dimensional telegraph kernel `Real.telegraphKernel` to the
Gaussian heat kernel under the parabolic scaling `v → ∞`, `μ / v ^ 2 → κ > 0`, together with
its two-dimensional rotated product specialization converging to a correlated bivariate Gaussian
transition density. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Real.tendsto_telegraphKernel_hydrodynamic`: Kac hydrodynamic scaling limit
  `telegraphKernel (μ i) (v i) t u → √(κ / (2 * π * t)) * exp (-(κ * u ^ 2 / (2 * t)))` as
  `v → ∞` and `μ / v ^ 2 → κ > 0`.
* `PaperLib.Real.tendsto_bivariate_telegraphKernel_hydrodynamic`: rotated 2D product
  `(1 / 2) * telegraphKernel (lam i * (1 - p)) (c i / 2) t ((x + y) / 2) *`
  `telegraphKernel (lam i * p) (c i / 2) t ((x - y) / 2)` converges to
  `√(p * (1 - p)) / (π * t) * exp (-((x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t)))`
  as `c → ∞` and `lam / c ^ 2 → 1` for `0 < p < 1` and `0 < t`.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer New York, 1983, `doi:10.1007/978-1-4612-5561-1`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  `doi:10.1090/gsm/019`.
* W. Jiang and Y. Lin, *Representation of exact solution for the time-fractional telegraph equation
  in the reproducing kernel space*, Commun. Nonlinear Sci. Numer. Simul. (2010),
  `doi:10.1016/j.cnsns.2010.12.019`.
* Manfred Marvin Marchione, Enzo Orsingher, *On a planar random motion with asymptotically
  correlated components*, arXiv:2408.01825 (2024) (source licensed under CC BY 4.0).

## Tags

telegraph kernel, modified Bessel function, Kac telegraph process, hydrodynamic limit, heat kernel
-/

public section

noncomputable section

open Filter Topology Real

namespace PaperLib.Real

private lemma cone_sqrt_eq {v t u : ℝ} (hv : 0 < v) (ht : 0 < t) :
    √((v * t) ^ 2 - u ^ 2) = v * t * √(1 - (u / (v * t)) ^ 2) := by
  have hvt : 0 < v * t := mul_pos hv ht
  rw [show (v * t) ^ 2 - u ^ 2 = (v * t) ^ 2 * (1 - (u / (v * t)) ^ 2) by
    field_simp [hvt.ne'], sqrt_mul (sq_nonneg _), sqrt_sq hvt.le]

private lemma cone_exp_arg_eq {μ v t u : ℝ} (hv : 0 < v) (ht : 0 < t) (hu : |u| < v * t) :
    μ * (t * √(1 - (u / (v * t)) ^ 2)) - μ * t =
      -((μ / v ^ 2) * u ^ 2) / (t * (√(1 - (u / (v * t)) ^ 2) + 1)) := by
  have hvt : 0 < v * t := mul_pos hv ht
  have hδ_lt : (u / (v * t)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos hvt)]
    nlinarith [sq_abs u, abs_nonneg u, hu, hvt]
  have hσ_pos : 0 < √(1 - (u / (v * t)) ^ 2) + 1 := by positivity
  have hrat : √(1 - (u / (v * t)) ^ 2) - 1 =
      -((u / (v * t)) ^ 2) / (√(1 - (u / (v * t)) ^ 2) + 1) := by
    rw [eq_div_iff hσ_pos.ne']
    linarith [sq_sqrt (sub_nonneg.mpr hδ_lt.le)]
  rw [show μ * (t * √(1 - (u / (v * t)) ^ 2)) - μ * t =
    μ * t * (√(1 - (u / (v * t)) ^ 2) - 1) by ring, hrat]
  field_simp [hv.ne', ht.ne', hσ_pos.ne']

private lemma telegraphKernel_eq_asymptotic_prod {μ v t u : ℝ}
    (hμ : 0 < μ) (hv : 0 < v) (ht : 0 < t) (hu : |u| < v * t) :
    let σ := √(1 - (u / (v * t)) ^ 2)
    let z := μ * (t * σ)
    let A₀ := √(2 * π * z) * exp (-z) * besselI 0 z
    let A₁ := √(2 * π * z) * exp (-z) * besselI 1 z
    √((μ / v ^ 2) / (2 * π * t * σ)) * exp (z - μ * t) * ((1 / 2 : ℝ) * (A₀ + σ⁻¹ * A₁)) =
      telegraphKernel μ v t u := by
  intro σ z A₀ A₁
  have hvt : 0 < v * t := mul_pos hv ht
  have hs_eq : √((v * t) ^ 2 - u ^ 2) = v * t * σ := cone_sqrt_eq hv ht
  have hz_eq : μ / v * √((v * t) ^ 2 - u ^ 2) = z := by
    dsimp only [z]
    rw [hs_eq]
    field_simp [hv.ne']
  have hs_pos : 0 < √((v * t) ^ 2 - u ^ 2) :=
    sqrt_pos.mpr (by nlinarith [sq_abs u, abs_nonneg u, hu, hvt])
  have hσ_pos : 0 < σ := by nlinarith [hs_pos, hs_eq, hvt]
  have hz_pos : 0 < z := mul_pos hμ (mul_pos ht hσ_pos)
  have hsqrt_z : √(2 * π * z) ≠ 0 :=
    (sqrt_pos.mpr (mul_pos (mul_pos two_pos pi_pos) hz_pos)).ne'
  have hpref_eq : √((μ / v ^ 2) / (2 * π * t * σ)) = μ / (v * √(2 * π * z)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [sq_sqrt (by positivity), div_pow, mul_pow,
      sq_sqrt (mul_pos (mul_pos two_pos pi_pos) hz_pos).le]
    dsimp only [z]
    field_simp [hv.ne', hμ.ne', ht.ne', hσ_pos.ne', pi_ne_zero]
  have hexp_cancel : exp (-z) * exp z = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hb0_eq : besselI 0 z = A₀ * exp z / √(2 * π * z) := by
    dsimp only [A₀]
    field_simp [hsqrt_z]
    linear_combination besselI 0 z * (-hexp_cancel)
  have hb1_eq : besselI 1 z = A₁ * exp z / √(2 * π * z) := by
    dsimp only [A₁]
    field_simp [hsqrt_z]
    linear_combination besselI 1 z * (-hexp_cancel)
  rw [telegraphKernel_def, hz_eq, hpref_eq, exp_sub, hb0_eq, hb1_eq, hs_eq, exp_neg (μ * t)]
  field_simp [hv.ne', ht.ne', hσ_pos.ne', hsqrt_z, (exp_pos z).ne', (exp_pos (μ * t)).ne']

/-- **Kac hydrodynamic scaling limit**: for fixed `0 < t`, `u : ℝ`, and `0 < κ`, along any filter
`l` along which `v → ∞` and `μ / v ^ 2 → κ` (whence also `μ → ∞`), `telegraphKernel (μ i) (v i) t u`
converges to the Gaussian heat kernel `√(κ / (2 * π * t)) * exp (-(κ * u ^ 2 / (2 * t)))`. -/
theorem tendsto_telegraphKernel_hydrodynamic {ι : Type*} {l : Filter ι} {μ v : ι → ℝ}
    {t κ : ℝ} (ht : 0 < t) (u : ℝ) (hκ : 0 < κ)
    (hv : Tendsto v l atTop) (hκ_lim : Tendsto (fun i ↦ μ i / v i ^ 2) l (𝓝 κ)) :
    Tendsto (fun i ↦ telegraphKernel (μ i) (v i) t u) l
      (𝓝 (√(κ / (2 * π * t)) * exp (-(κ * u ^ 2 / (2 * t))))) := by
  -- Step 1: Deduce `μ → ∞`, `δ := u / (v * t) → 0`, `σ := √(1 - δ ^ 2) → 1`, and `z → ∞`.
  have hv2_top : Tendsto (fun i ↦ v i ^ 2) l atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hv
  have hμ_top : Tendsto μ l atTop := by
    refine (hκ_lim.pos_mul_atTop hκ hv2_top).congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0] with i hvi
    exact div_mul_cancel₀ (μ i) (pow_ne_zero 2 hvi.ne')
  let δ : ι → ℝ := fun i ↦ u / (v i * t)
  let σ : ι → ℝ := fun i ↦ √(1 - δ i ^ 2)
  let z : ι → ℝ := fun i ↦ μ i * (t * σ i)
  let A₀ : ι → ℝ := fun i ↦ √(2 * π * z i) * exp (-z i) * besselI 0 (z i)
  let A₁ : ι → ℝ := fun i ↦ √(2 * π * z i) * exp (-z i) * besselI 1 (z i)
  have hδ_lim : Tendsto δ l (𝓝 0) := tendsto_const_nhds.div_atTop (hv.atTop_mul_const ht)
  have hσ_lim : Tendsto σ l (𝓝 1) := by
    have hsub : Tendsto (fun i ↦ 1 - δ i ^ 2) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_lim.pow 2)
    have hsqrt := (continuous_sqrt.tendsto 1).comp hsub
    rwa [sqrt_one] at hsqrt
  have hev_cone : ∀ᶠ i in l, 0 < v i ∧ 0 < μ i ∧ |u| < v i * t := by
    filter_upwards [hv.eventually_gt_atTop (|u| / t + 1), hμ_top.eventually_gt_atTop 0]
      with i hvi hμi
    have hvt_gt : |u| < v i * t := (div_lt_iff₀ ht).mp (by linarith)
    have hv_pos : 0 < v i := by
      have : 0 ≤ |u| / t := div_nonneg (abs_nonneg u) ht.le
      linarith
    exact ⟨hv_pos, hμi, hvt_gt⟩
  have hz_top : Tendsto z l atTop :=
    ((hμ_top.atTop_mul_const ht).atTop_mul_pos zero_lt_one hσ_lim).congr
      fun i ↦ by dsimp only [z]; ring
  -- Step 2: Apply the large-argument Bessel asymptotic to `I₀(z)` and `I₁(z)`.
  have hA₀ : Tendsto A₀ l (𝓝 1) := (tendsto_sqrt_mul_exp_neg_mul_besselI 0).comp hz_top
  have hA₁ : Tendsto A₁ l (𝓝 1) := (tendsto_sqrt_mul_exp_neg_mul_besselI 1).comp hz_top
  -- Step 3: Compute the limits of the exponent `z - μ * t`, prefactor, and Bessel combination.
  have hexp_arg : Tendsto (fun i ↦ z i - μ i * t) l (𝓝 (-(κ * u ^ 2 / (2 * t)))) := by
    have hnum : Tendsto (fun i ↦ -((μ i / v i ^ 2) * u ^ 2)) l (𝓝 (-(κ * u ^ 2))) :=
      (hκ_lim.mul_const (u ^ 2)).neg
    have hden : Tendsto (fun i ↦ t * (σ i + 1)) l (𝓝 (2 * t)) := by
      simpa [show t * (1 + 1) = 2 * t by ring] using
        (hσ_lim.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul t
    rw [← neg_div]
    refine (hnum.div hden (by positivity)).congr' (hev_cone.mono fun i hi ↦ ?_)
    exact (cone_exp_arg_eq hi.1 ht hi.2.2).symm
  have hpref_lim : Tendsto (fun i ↦ √((μ i / v i ^ 2) / (2 * π * t * σ i))) l
      (𝓝 √(κ / (2 * π * t))) := by
    have hden : Tendsto (fun i ↦ 2 * π * t * σ i) l (𝓝 (2 * π * t)) := by
      simpa using hσ_lim.const_mul (2 * π * t)
    exact continuous_sqrt.continuousAt.tendsto.comp (hκ_lim.div hden (by positivity))
  have hcomb_lim : Tendsto (fun i ↦ (1 / 2 : ℝ) * (A₀ i + (σ i)⁻¹ * A₁ i)) l (𝓝 1) := by
    have hinv : Tendsto (fun i ↦ (σ i)⁻¹) l (𝓝 1) := by simpa using hσ_lim.inv₀ one_ne_zero
    have hcomb := (hA₀.add (hinv.mul hA₁)).const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (1 + 1 * 1) = 1 by norm_num] at hcomb
  -- Step 4: Multiply the component limits and match `telegraphKernel` inside the light cone.
  have hall := (hpref_lim.mul (continuous_exp.continuousAt.tendsto.comp hexp_arg)).mul hcomb_lim
  rw [mul_one] at hall
  refine hall.congr' (hev_cone.mono fun i hi ↦ ?_)
  exact telegraphKernel_eq_asymptotic_prod hi.2.1 hi.1 ht hi.2.2

/-- **Bivariate rotated telegraph hydrodynamic limit**: for `0 < p < 1`, `0 < t`, and
`(x, y) : ℝ × ℝ`, along any filter `l` with `c → ∞` and `lam / c ^ 2 → 1`, the rotated product
`(1 / 2) * telegraphKernel (lam i * (1 - p)) (c i / 2) t ((x + y) / 2) *`
`telegraphKernel (lam i * p) (c i / 2) t ((x - y) / 2)` converges to the correlated bivariate
Gaussian transition density
`√(p * (1 - p)) / (π * t) * exp (-((x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t)))`. -/
theorem tendsto_bivariate_telegraphKernel_hydrodynamic {ι : Type*} {l : Filter ι}
    {lam c : ι → ℝ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t) (x y : ℝ)
    (hc : Tendsto c l atTop) (hlim : Tendsto (fun i ↦ lam i / c i ^ 2) l (𝓝 1)) :
    Tendsto (fun i ↦
        (1 / 2 : ℝ) *
          telegraphKernel (lam i * (1 - p)) (c i / 2) t ((x + y) / 2) *
          telegraphKernel (lam i * p) (c i / 2) t ((x - y) / 2)) l
      (𝓝 (√(p * (1 - p)) / (π * t) *
        exp (-((x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t))))) := by
  have hv_top : Tendsto (fun i ↦ c i / 2) l atTop :=
    hc.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hscale (q : ℝ) : Tendsto (fun i ↦ lam i * q / (c i / 2) ^ 2) l (𝓝 (4 * q)) := by
    simpa only [one_mul] using (hlim.mul_const (4 * q)).congr fun i ↦ by ring
  have hU := tendsto_telegraphKernel_hydrodynamic ht ((x + y) / 2)
    (mul_pos (by norm_num) (sub_pos.mpr hp1)) hv_top (hscale (1 - p))
  have hV := tendsto_telegraphKernel_hydrodynamic ht ((x - y) / 2)
    (mul_pos (by norm_num) hp0) hv_top (hscale p)
  have hprod := (hU.mul hV).const_mul (1 / 2 : ℝ)
  have hpref : (1 / 2 : ℝ) * (√(4 * (1 - p) / (2 * π * t)) * √(4 * p / (2 * π * t))) =
      √(p * (1 - p)) / (π * t) := by
    have ha : 0 ≤ 4 * (1 - p) / (2 * π * t) := div_nonneg (by linarith) (by positivity)
    rw [← sqrt_mul ha]
    have harg : 4 * (1 - p) / (2 * π * t) * (4 * p / (2 * π * t)) =
        (4 * (p * (1 - p))) / (π * t) ^ 2 := by
      field_simp [pi_ne_zero, ht.ne']; ring
    rw [harg, sqrt_div (by nlinarith [sub_pos.mpr hp1]), sqrt_mul (by norm_num),
      show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)],
      sqrt_sq (by positivity)]
    ring
  have hexp : exp (-(4 * (1 - p) * ((x + y) / 2) ^ 2 / (2 * t))) *
      exp (-(4 * p * ((x - y) / 2) ^ 2 / (2 * t))) =
      exp (-((x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t))) := by
    rw [← exp_add]
    congr 1
    field_simp [ht.ne']
    ring
  have hrhs : (1 / 2 : ℝ) *
        (√(4 * (1 - p) / (2 * π * t)) * exp (-(4 * (1 - p) * ((x + y) / 2) ^ 2 / (2 * t))) *
          (√(4 * p / (2 * π * t)) * exp (-(4 * p * ((x - y) / 2) ^ 2 / (2 * t))))) =
      √(p * (1 - p)) / (π * t) *
        exp (-((x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t))) := by
    calc (1 / 2 : ℝ) *
          (√(4 * (1 - p) / (2 * π * t)) * exp (-(4 * (1 - p) * ((x + y) / 2) ^ 2 / (2 * t))) *
            (√(4 * p / (2 * π * t)) * exp (-(4 * p * ((x - y) / 2) ^ 2 / (2 * t)))))
        = ((1 / 2 : ℝ) * (√(4 * (1 - p) / (2 * π * t)) * √(4 * p / (2 * π * t)))) *
            (exp (-(4 * (1 - p) * ((x + y) / 2) ^ 2 / (2 * t))) *
              exp (-(4 * p * ((x - y) / 2) ^ 2 / (2 * t)))) := by ring
      _ = √(p * (1 - p)) / (π * t) *
            exp (-((x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t))) := by
          rw [hpref, hexp]
  rw [hrhs] at hprod
  simpa only [mul_assoc] using hprod

end PaperLib.Real

end
