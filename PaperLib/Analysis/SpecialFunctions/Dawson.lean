module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Dawson

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Dawson Integrals and Logarithmic-Power Harmonic Sums

This module develops the real-analytic theory of Dijkstra's two-parameter generalized Dawson
integral
$$F(\lambda, p, x) = e^{-\lambda x^p} \int_0^x e^{\lambda u^p}\,du$$
(D. Dijkstra, *Mathematics of Computation* 31 (1977), 503--510) together with the classical
Dawson integral $D(x) = e^{-x^2} \int_0^x e^{u^2}\,du$ (defined via `TauCeti.dawson`) and the
associated discrete logarithmic-power harmonic-exponential sums
$$S_n(\lambda, p) = \sum_{k=1}^n \frac{1}{k} \exp\!\Bigl(-\lambda\bigl((\log(n + 1))^p
  - (\log(k + 1))^p\bigr)\Bigr).$$

## Main declarations

* `Real.genDawson`, `Real.dawson`, `Real.genDawson_def`, `Real.dawson_def`,
  `Real.ofReal_dawson`, `Real.genDawson_zero`, `Real.dawson_zero`, `Real.dawson_eq_genDawson`,
  `Real.dawson_neg`, `Real.genDawson_pos`, `Real.genDawson_nonneg`, `Real.genDawson_one`,
  `Real.genDawson_zero_lam`:
  definitions, origin values, classical correspondence on $[0, \infty)$, global odd parity of
  `Real.dawson`, positivity, and closed forms at $p = 1$ and $\lambda = 0$.
* `Real.hasDerivAt_genDawson`, `Real.hasDerivAt_dawson`, `Real.continuous_dawson`:
  first-order linear ordinary differential equations and global continuity of `Real.dawson`.
* `Real.tendsto_rpow_mul_genDawson`, `Real.genDawson_isBigO_rpow`,
  `Real.tendsto_rpow_mul_genDawson_zero_of_lt`, `Real.tendsto_genDawson_zero_of_one_lt`,
  `Real.tendsto_genDawson_one`, `Real.tendsto_genDawson_atTop_of_lt_one`,
  `Real.tendsto_genDawson_zero_iff`: sharp large-argument asymptotics of `Real.genDawson lam p`
  for all $\lambda > 0$ and $p > 0$, establishing the exact vanishing equivalence
  $\lim_{x \to +\infty} F(\lambda, p, x) = 0 \iff 1 < p$.
* `Real.dawson_pos`, `Real.dawson_neg_of_neg`, `Real.tendsto_mul_dawson_atTop`,
  `Real.tendsto_dawson_atTop`: classical Dawson sign and asymptotic witnesses.
* `Real.logPowHarmonicSum`, `Real.logPowHarmonicSum_def`, `Real.logPowHarmonicSum_zero`,
  `Real.logPowHarmonicSum_nonneg`, `Real.logPowHarmonicSum_isBigO_log_rpow`,
  `Real.tendsto_log_rpow_mul_logPowHarmonicSum_zero`,
  `Real.tendsto_logPowHarmonicSum_zero_of_one_lt`,
  `Real.exists_pos_eventually_le_logPowHarmonicSum_of_le_one`,
  `Real.not_tendsto_logPowHarmonicSum_zero_of_le_one`,
  `Real.pos_limsup_ereal_logPowHarmonicSum_of_le_one`,
  `Real.tendsto_logPowHarmonicSum_zero_iff`: discrete logarithmic-power harmonic-exponential
  sums, $\mathcal{O}((\log(n + 1))^{-(p - 1)})$ decay for $p > 1$, uniform positive lower bounds
  and positive $\limsup$ for $0 < p \le 1$, and the sharp vanishing equivalence
  $\lim_{n \to \infty} S_n(\lambda, p) = 0 \iff 1 < p$.

## References

* Ioannis Markou, *A simple consensus model for an increasing population of agents with i.i.d
  incoming opinions*, arXiv:2311.11774 (2023) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory Set Topology

namespace Real

/-! ### Definitions, basic properties, closed forms, and linear ODEs -/

/-- Dijkstra's generalized Dawson integral
$F(\lambda, p, x) = \exp(-\lambda x^p) \int_0^x \exp(\lambda u^p)\,du$. -/
@[expose]
noncomputable def genDawson (lam p x : ℝ) : ℝ :=
  Real.exp (-lam * x ^ p) * ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p)

/-- The classical Dawson integral $D(x) = \exp(-x^2) \int_0^x \exp(u^2)\,du$,
defined as the real part of `TauCeti.dawson (x : ℂ)`. -/
@[expose]
noncomputable def dawson (x : ℝ) : ℝ :=
  (TauCeti.dawson (x : ℂ)).re

/-- Definitional expansion of `Real.genDawson`. -/
theorem genDawson_def (lam p x : ℝ) :
    genDawson lam p x = Real.exp (-lam * x ^ p) * ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p) :=
  rfl

private lemma tauCeti_dawson_ofReal (x : ℝ) :
    TauCeti.dawson (x : ℂ) =
      ((Real.exp (-x ^ 2) * ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2) : ℝ) : ℂ) := by
  have hint : (∫ s in (0 : ℝ)..1, (x : ℂ) * Complex.exp (((s : ℂ) * x) ^ 2)) =
      ((∫ u in (0 : ℝ)..x, Real.exp (u ^ 2) : ℝ) : ℂ) := by
    have hpt : ∀ s : ℝ, (x : ℂ) * Complex.exp (((s : ℂ) * x) ^ 2) =
        ((x * Real.exp ((s * x) ^ 2) : ℝ) : ℂ) := fun s ↦ by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul]
    simp_rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    congr 1
    simpa only [smul_eq_mul, zero_mul, one_mul] using
      intervalIntegral.smul_integral_comp_mul_right (fun u : ℝ ↦ Real.exp (u ^ 2)) x
        (a := (0 : ℝ)) (b := 1)
  rw [TauCeti.dawson_def, hint]
  push_cast
  rfl

/-- Integral representation of `Real.dawson`. -/
theorem dawson_def (x : ℝ) :
    dawson x = Real.exp (-x ^ 2) * ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2) := by
  rw [dawson, tauCeti_dawson_ofReal, Complex.ofReal_re]

/-- On the real axis, `TauCeti.dawson` equals `(Real.dawson x : ℂ)`. -/
theorem ofReal_dawson (x : ℝ) : (dawson x : ℂ) = TauCeti.dawson x := by
  rw [dawson_def, tauCeti_dawson_ofReal]

/-- `Real.genDawson` vanishes at `x = 0`. -/
@[simp, grind =]
theorem genDawson_zero (lam p : ℝ) : genDawson lam p 0 = 0 := by
  simp [genDawson_def]

/-- `Real.dawson` vanishes at `x = 0`. -/
@[simp, grind =]
theorem dawson_zero : dawson 0 = 0 := by
  simp [dawson, TauCeti.dawson_zero]

/-- On `[0, ∞)`, `Real.dawson` agrees with `Real.genDawson 1 2`. -/
theorem dawson_eq_genDawson (x : ℝ) (hx : 0 ≤ x) : dawson x = genDawson 1 2 x := by
  rw [dawson_def, genDawson_def, neg_one_mul, Real.rpow_two,
    intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [one_mul, Real.rpow_two]

/-- `Real.dawson` is an odd function on `ℝ`. -/
@[simp, grind =]
theorem dawson_neg (x : ℝ) : dawson (-x) = -dawson x := by
  simp [dawson, TauCeti.dawson_neg]

private lemma continuous_exp_mul_rpow (lam : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun u : ℝ ↦ Real.exp (lam * u ^ p) :=
  Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const hp))

/-- Strict positivity of `Real.genDawson lam p x` for `0 < p` and `0 < x`. -/
theorem genDawson_pos {lam p x : ℝ} (hp : 0 < p) (hx : 0 < x) : 0 < genDawson lam p x := by
  rw [genDawson_def]
  refine mul_pos (Real.exp_pos _) ?_
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_exp_mul_rpow lam hp.le).intervalIntegrable 0 x)
    (fun u ↦ Real.exp_pos _) hx

/-- Nonnegativity of `Real.genDawson lam p x` for `0 ≤ p` and `0 ≤ x`. -/
theorem genDawson_nonneg {lam p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) : 0 ≤ genDawson lam p x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rcases hp.eq_or_lt with rfl | hp_pos
    · rw [genDawson_def, Real.rpow_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg hx_pos.le fun u _ ↦ (Real.exp_pos _).le)
    · exact (genDawson_pos hp_pos hx_pos).le

/-- Exact closed form of `Real.genDawson lam 1 x` for `lam ≠ 0` and all `x : ℝ`. -/
theorem genDawson_one {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    genDawson lam 1 x = (1 - Real.exp (-lam * x)) / lam := by
  rw [genDawson_def]
  have hint : ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ (1 : ℝ)) =
      (Real.exp (lam * x) - 1) / lam := by
    have hcongr : (fun u : ℝ ↦ Real.exp (lam * u ^ (1 : ℝ))) = fun u ↦ Real.exp (lam * u) := by
      funext u
      rw [Real.rpow_one]
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) / lam) (Real.exp (lam * u)) u := by
      intro u _
      have hmul : HasDerivAt (fun t : ℝ ↦ lam * t) lam u := by
        simpa using (hasDerivAt_id u).const_mul lam
      refine ((hmul.exp).div_const lam).congr_deriv ?_
      field_simp [hlam]
    have hcont : Continuous fun u : ℝ ↦ Real.exp (lam * u) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [Real.rpow_one, hint]
  have hexp : Real.exp (-lam * x) * Real.exp (lam * x) = 1 := by
    rw [← Real.exp_add, show -lam * x + lam * x = 0 by ring, Real.exp_zero]
  calc
    Real.exp (-lam * x) * ((Real.exp (lam * x) - 1) / lam)
        = (Real.exp (-lam * x) * Real.exp (lam * x) - Real.exp (-lam * x)) / lam := by ring
    _ = (1 - Real.exp (-lam * x)) / lam := by rw [hexp]

/-- Exact evaluation at `lam = 0`: `genDawson 0 p x = x` for `0 ≤ x` and `0 ≤ p`. -/
theorem genDawson_zero_lam {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) : genDawson 0 p x = x := by
  rw [genDawson_def, neg_zero, zero_mul, Real.exp_zero, one_mul]
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (0 * u ^ p)) volume 0 x :=
    (continuous_exp_mul_rpow 0 hp).intervalIntegrable 0 x
  have h1 : ∫ u in (0 : ℝ)..x, Real.exp (0 * u ^ p) ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hx hint (intervalIntegrable_const (μ := volume))
      fun u _ ↦ by simp
  have h2 : ∫ _ in (0 : ℝ)..x, (1 : ℝ) ≤ ∫ u in (0 : ℝ)..x, Real.exp (0 * u ^ p) :=
    intervalIntegral.integral_mono_on hx (intervalIntegrable_const (μ := volume)) hint
      fun u _ ↦ by simp
  have heq : ∫ u in (0 : ℝ)..x, Real.exp (0 * u ^ p) = ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
    le_antisymm h1 h2
  rw [heq, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- First-order linear ODE for `Real.genDawson`: for `0 < p` and `0 < x`,
`(genDawson lam p)'(x) = 1 - lam * p * x ^ (p - 1) * genDawson lam p x`. -/
theorem hasDerivAt_genDawson {lam p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (genDawson lam p) (1 - lam * p * x ^ (p - 1) * genDawson lam p x) x := by
  have hf_cont : Continuous fun u : ℝ ↦ Real.exp (lam * u ^ p) :=
    continuous_exp_mul_rpow lam hp.le
  have hI : HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, Real.exp (lam * u ^ p))
      (Real.exp (lam * x ^ p)) x :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * y ^ p))
      (Real.exp (-lam * x ^ p) * (-lam * (p * x ^ (p - 1)))) x :=
    (hrpow.const_mul (-lam)).exp
  have hprod : HasDerivAt (genDawson lam p)
      ((Real.exp (-lam * x ^ p) * (-lam * (p * x ^ (p - 1)))) *
        (∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p)) +
        Real.exp (-lam * x ^ p) * Real.exp (lam * x ^ p)) x :=
    hexp.mul hI
  refine hprod.congr_deriv ?_
  have hexp1 : Real.exp (-lam * x ^ p) * Real.exp (lam * x ^ p) = 1 := by
    rw [← Real.exp_add, show -lam * x ^ p + lam * x ^ p = 0 by ring, Real.exp_zero]
  rw [genDawson_def]
  linear_combination hexp1

/-- First-order linear ODE for `Real.dawson` everywhere on `ℝ`:
`dawson'(x) = 1 - 2 * x * dawson x`. -/
theorem hasDerivAt_dawson (x : ℝ) : HasDerivAt dawson (1 - 2 * x * dawson x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ TauCeti.dawson (t : ℂ))
      (1 - 2 * (x : ℂ) * TauCeti.dawson x) x :=
    (TauCeti.hasDerivAt_dawson (x : ℂ)).comp_ofReal
  have h2 : HasDerivAt dawson ((1 - 2 * (x : ℂ) * TauCeti.dawson x).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  refine h2.congr_deriv ?_
  have hmul : (2 * (x : ℂ) * TauCeti.dawson x).re = 2 * x * dawson x := by
    have hre : ((2 * x : ℝ) : ℂ) = 2 * (x : ℂ) := by push_cast; rfl
    rw [← hre, Complex.re_ofReal_mul, dawson]
  rw [Complex.sub_re, Complex.one_re, hmul]

/-- `Real.dawson` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_dawson : Continuous dawson :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_dawson x).continuousAt

/-! ### Large-argument asymptotics of `Real.genDawson` for `0 < lam` and `0 < p` -/

private noncomputable def dawsonAsympProfile (lam p u : ℝ) : ℝ :=
  (1 / (lam * p * u ^ (p - 1))) * Real.exp (lam * u ^ p)

private lemma dawsonAsympProfile_nonneg {lam p u : ℝ} (hlam : 0 < lam) (hp : 0 < p) (hu : 0 ≤ u) :
    0 ≤ dawsonAsympProfile lam p u := by
  rw [dawsonAsympProfile]
  positivity

private lemma hasDerivAt_dawsonAsympProfile {lam p u : ℝ} (hlam : 0 < lam) (hp : 1 < p)
    (hu : 0 < u) :
    HasDerivAt (dawsonAsympProfile lam p)
      ((1 - (p - 1) / (lam * p * u ^ p)) * Real.exp (lam * u ^ p)) u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hden_ne : lam * p * u ^ (p - 1) ≠ 0 := by positivity
  have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * u ^ (p - 1 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hden : HasDerivAt (fun t : ℝ ↦ lam * p * t ^ (p - 1))
      (lam * p * ((p - 1) * u ^ (p - 1 - 1))) u :=
    hpow1.const_mul (lam * p)
  have hinv : HasDerivAt (fun t : ℝ ↦ (lam * p * t ^ (p - 1))⁻¹)
      (-(lam * p * ((p - 1) * u ^ (p - 1 - 1))) / (lam * p * u ^ (p - 1)) ^ 2) u :=
    hden.inv hden_ne
  have hpowp : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t ^ p))
      (Real.exp (lam * u ^ p) * (lam * (p * u ^ (p - 1)))) u :=
    (hpowp.const_mul lam).exp
  have heq : dawsonAsympProfile lam p =
      (fun t : ℝ ↦ (lam * p * t ^ (p - 1))⁻¹) * fun t : ℝ ↦ Real.exp (lam * t ^ p) := by
    ext t
    simp [dawsonAsympProfile, one_div]
  have hprod := hinv.mul hexp
  rw [← heq] at hprod
  refine hprod.congr_deriv ?_
  have hup_ne : u ^ p ≠ 0 := (Real.rpow_pos_of_pos hu p).ne'
  have hup1_ne : u ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hu (p - 1)).ne'
  have hpow_div : u ^ (p - 1 - 1) / (u ^ (p - 1)) ^ 2 = (u ^ p)⁻¹ := by
    field_simp [hup_ne, hup1_ne]
    rw [← Real.rpow_add hu, sq, ← Real.rpow_add hu]
    congr 1
    ring
  have hterm1 : -(lam * p * ((p - 1) * u ^ (p - 1 - 1))) / (lam * p * u ^ (p - 1)) ^ 2 =
      -((p - 1) / (lam * p * u ^ p)) := by
    calc
      -(lam * p * ((p - 1) * u ^ (p - 1 - 1))) / (lam * p * u ^ (p - 1)) ^ 2
          = -((p - 1) / (lam * p) * (u ^ (p - 1 - 1) / (u ^ (p - 1)) ^ 2)) := by
            field_simp [hlam.ne', hp0.ne', hup1_ne]
      _ = -((p - 1) / (lam * p) * (u ^ p)⁻¹) := by rw [hpow_div]
      _ = -((p - 1) / (lam * p * u ^ p)) := by field_simp [hlam.ne', hp0.ne', hup_ne]
  have hterm2 : (lam * p * u ^ (p - 1))⁻¹ * (Real.exp (lam * u ^ p) * (lam * (p * u ^ (p - 1)))) =
      Real.exp (lam * u ^ p) := by
    field_simp [hlam.ne', hp0.ne', hup1_ne]
  rw [hterm1, mul_comm _ (Real.exp (lam * u ^ p)), hterm2]
  ring

private lemma tendsto_rpow_sub_one_mul_exp_neg_rpow {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    Tendsto (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-lam * x ^ p)) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmain : Tendsto (fun y : ℝ ↦ y ^ ((p - 1) / p) * Real.exp (-lam * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p - 1) / p) lam hlam
  have hcomp := hmain.comp (tendsto_rpow_atTop hp0)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, ← Real.rpow_mul hx, mul_div_cancel₀ _ hp0.ne']

private lemma exists_asymp_profile_deriv_bounds {lam p ε : ℝ} (hlam : 0 < lam) (hp : 1 < p)
    (hε0 : 0 < ε) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧
      ∀ u, u₀ ≤ u →
        (1 - ε) * Real.exp (lam * u ^ p) ≤
            (1 - (p - 1) / (lam * p * u ^ p)) * Real.exp (lam * u ^ p) ∧
          (1 - (p - 1) / (lam * p * u ^ p)) * Real.exp (lam * u ^ p) ≤ Real.exp (lam * u ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htop : Tendsto (fun u : ℝ ↦ u ^ p) atTop atTop := tendsto_rpow_atTop hp0
  obtain ⟨R, hR⟩ :=
    eventually_atTop.mp (htop.eventually (eventually_ge_atTop ((p - 1) / (lam * p * ε))))
  refine ⟨max 1 R, le_max_left _ _, fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left 1 R).trans hu
  have huR : R ≤ u := (le_max_right 1 R).trans hu
  have hup_pos : 0 < u ^ p := Real.rpow_pos_of_pos (zero_lt_one.trans_le hu1) p
  have hup_ge : (p - 1) / (lam * p * ε) ≤ u ^ p := hR u huR
  have hfrac_le : (p - 1) / (lam * p * u ^ p) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hup_ge (by positivity : 0 ≤ lam * p * ε)
    have hcancel : lam * p * ε * ((p - 1) / (lam * p * ε)) = p - 1 := by
      field_simp [hlam.ne', hp0.ne', hε0.ne']
    nlinarith [hcancel]
  have hfrac_nn : 0 ≤ (p - 1) / (lam * p * u ^ p) := by
    have hsub : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
    positivity
  have hexp_pos : 0 ≤ Real.exp (lam * u ^ p) := (Real.exp_pos _).le
  constructor <;> nlinarith

private lemma rpow_sub_one_mul_genDawson_bounds {lam p u₀ x ε : ℝ} (hlam : 0 < lam) (hp : 1 < p)
    (hu₀ : 0 < u₀) (hux : u₀ ≤ x)
    (hderiv_bounds : ∀ u, u₀ ≤ u →
      (1 - ε) * Real.exp (lam * u ^ p) ≤
          (1 - (p - 1) / (lam * p * u ^ p)) * Real.exp (lam * u ^ p) ∧
        (1 - (p - 1) / (lam * p * u ^ p)) * Real.exp (lam * u ^ p) ≤ Real.exp (lam * u ^ p))
    (hε1 : ε < 1) :
    1 / (lam * p) - dawsonAsympProfile lam p u₀ * (x ^ (p - 1) * Real.exp (-lam * x ^ p)) ≤
        x ^ (p - 1) * genDawson lam p x ∧
      x ^ (p - 1) * genDawson lam p x ≤
        1 / ((1 - ε) * lam * p) +
          ((∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) -
            dawsonAsympProfile lam p u₀ / (1 - ε)) * (x ^ (p - 1) * Real.exp (-lam * x ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hx : 0 < x := hu₀.trans_le hux
  let g' : ℝ → ℝ := fun u ↦ (1 - (p - 1) / (lam * p * u ^ p)) * Real.exp (lam * u ^ p)
  have hg_deriv : ∀ u ∈ Set.uIcc u₀ x, HasDerivAt (dawsonAsympProfile lam p) (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hux] at hu
    exact hasDerivAt_dawsonAsympProfile hlam hp (hu₀.trans_le hu.1)
  have hg'_cont : ContinuousOn g' (Set.uIcc u₀ x) := by
    rw [Set.uIcc_of_le hux]
    intro u hu
    have hu_pos : 0 < u := hu₀.trans_le hu.1
    have hden : lam * p * u ^ p ≠ 0 := by positivity
    have h1 : ContinuousAt (fun t : ℝ ↦ 1 - (p - 1) / (lam * p * t ^ p)) u :=
      continuousAt_const.sub (continuousAt_const.div
        (continuousAt_const.mul (Real.continuousAt_rpow_const u p (Or.inl hu_pos.ne'))) hden)
    exact (h1.mul ((continuous_exp_mul_rpow lam hp0.le).continuousAt)).continuousWithinAt
  have hg'_int : IntervalIntegrable g' volume u₀ x :=
    hg'_cont.intervalIntegrable
  have hftc : ∫ u in u₀..x, g' u = dawsonAsympProfile lam p x - dawsonAsympProfile lam p u₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
  have hf_cont : Continuous fun u : ℝ ↦ Real.exp (lam * u ^ p) :=
    continuous_exp_mul_rpow lam hp0.le
  have hf_int_ux : IntervalIntegrable (fun u : ℝ ↦ Real.exp (lam * u ^ p)) volume u₀ x :=
    hf_cont.intervalIntegrable u₀ x
  have hf_int_0u : IntervalIntegrable (fun u : ℝ ↦ Real.exp (lam * u ^ p)) volume 0 u₀ :=
    hf_cont.intervalIntegrable 0 u₀
  have hsplit : ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p) =
      (∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) + ∫ u in u₀..x, Real.exp (lam * u ^ p) :=
    (intervalIntegral.integral_add_adjacent_intervals hf_int_0u hf_int_ux).symm
  have hC0_nn : 0 ≤ ∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p) :=
    intervalIntegral.integral_nonneg hu₀.le fun u _ ↦ (Real.exp_pos _).le
  have hmono_lo : (1 - ε) * ∫ u in u₀..x, Real.exp (lam * u ^ p) ≤ ∫ u in u₀..x, g' u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hux (hf_int_ux.const_mul (1 - ε)) hg'_int
      fun u hu ↦ (hderiv_bounds u hu.1).1
  have hmono_hi : ∫ u in u₀..x, g' u ≤ ∫ u in u₀..x, Real.exp (lam * u ^ p) :=
    intervalIntegral.integral_mono_on hux hg'_int hf_int_ux fun u hu ↦ (hderiv_bounds u hu.1).2
  have hscale_pos : 0 ≤ x ^ (p - 1) * Real.exp (-lam * x ^ p) := by positivity
  have hgx_id :
      x ^ (p - 1) * Real.exp (-lam * x ^ p) * dawsonAsympProfile lam p x = 1 / (lam * p) := by
    rw [dawsonAsympProfile]
    have hexp1 : Real.exp (-lam * x ^ p) * Real.exp (lam * x ^ p) = 1 := by
      rw [← Real.exp_add, show -lam * x ^ p + lam * x ^ p = 0 by ring, Real.exp_zero]
    have hxp1_ne : x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hx (p - 1)).ne'
    calc
      x ^ (p - 1) * Real.exp (-lam * x ^ p) *
          (1 / (lam * p * x ^ (p - 1)) * Real.exp (lam * x ^ p))
          = (x ^ (p - 1) / (lam * p * x ^ (p - 1))) *
              (Real.exp (-lam * x ^ p) * Real.exp (lam * x ^ p)) := by ring
      _ = (1 / (lam * p)) * 1 := by
        rw [hexp1]
        congr 1
        field_simp [hlam.ne', hp0.ne', hxp1_ne]
      _ = 1 / (lam * p) := mul_one _
  have hprod_eq : x ^ (p - 1) * genDawson lam p x =
      (x ^ (p - 1) * Real.exp (-lam * x ^ p)) * ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p) := by
    rw [genDawson_def]
    ring
  rw [hprod_eq, hsplit]
  constructor
  · have hlo_int : dawsonAsympProfile lam p x - dawsonAsympProfile lam p u₀ ≤
        (∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) + ∫ u in u₀..x, Real.exp (lam * u ^ p) := by
      linarith [hftc, hmono_hi, hC0_nn]
    have hmul := mul_le_mul_of_nonneg_left hlo_int hscale_pos
    linarith [hgx_id]
  · have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    have hhi_int : ∫ u in u₀..x, Real.exp (lam * u ^ p) ≤
        dawsonAsympProfile lam p x / (1 - ε) - dawsonAsympProfile lam p u₀ / (1 - ε) := by
      rw [← sub_div, le_div_iff₀ h1e]
      linarith [hftc, hmono_lo]
    have hhi_tot : (∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) +
          ∫ u in u₀..x, Real.exp (lam * u ^ p) ≤
        dawsonAsympProfile lam p x / (1 - ε) +
          ((∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) -
            dawsonAsympProfile lam p u₀ / (1 - ε)) := by
      linarith [hhi_int]
    have hmul := mul_le_mul_of_nonneg_left hhi_tot hscale_pos
    have hgx_div : x ^ (p - 1) * Real.exp (-lam * x ^ p) * (dawsonAsympProfile lam p x / (1 - ε)) =
        1 / ((1 - ε) * lam * p) := by
      rw [← mul_div_assoc, hgx_id]
      field_simp [hlam.ne', hp0.ne', h1e.ne']
    rw [mul_add, mul_add, mul_comm (x ^ (p - 1) * Real.exp (-lam * x ^ p))
      ((∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) -
        dawsonAsympProfile lam p u₀ / (1 - ε))] at hmul
    linarith [hmul, hgx_div]

/-- Sharp large-argument normalization for `Real.genDawson lam p` with `1 < p` and `0 < lam`:
$\lim_{x \to +\infty} x^{p - 1} F(\lambda, p, x) = \frac{1}{\lambda p}$. -/
theorem tendsto_rpow_mul_genDawson {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    Tendsto (fun x : ℝ ↦ x ^ (p - 1) * genDawson lam p x) atTop (𝓝 (1 / (lam * p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (1 / 2) (δ * lam * p / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε < 1 := hε_half.trans_lt (by norm_num)
  have h1e_half : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
  have h1e_pos : 0 < 1 - ε := by linarith
  obtain ⟨u₀, hu₀1, hderiv_bounds⟩ := exists_asymp_profile_deriv_bounds hlam hp hε0
  have hu₀ : 0 < u₀ := zero_lt_one.trans_le hu₀1
  let A : ℝ := dawsonAsympProfile lam p u₀
  have hA_nn : 0 ≤ A := dawsonAsympProfile_nonneg hlam hp0 hu₀.le
  let B : ℝ := |(∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) - A / (1 - ε)|
  have hB_nn : 0 ≤ B := abs_nonneg _
  let M : ℝ := max (A + 1) (B + 1)
  have hM : 0 < M := lt_of_lt_of_le (by linarith [hA_nn]) (le_max_left _ _)
  have hdec := tendsto_rpow_sub_one_mul_exp_neg_rpow hlam hp
  rw [Metric.tendsto_atTop] at hdec
  obtain ⟨R, hR⟩ := hdec (δ / (2 * M)) (by positivity)
  refine ⟨max u₀ R, fun x hx ↦ ?_⟩
  have hux : u₀ ≤ x := (le_max_left u₀ R).trans hx
  have hRx : R ≤ x := (le_max_right u₀ R).trans hx
  have hx_pos : 0 < x := hu₀.trans_le hux
  have hscale_nn : 0 ≤ x ^ (p - 1) * Real.exp (-lam * x ^ p) :=
    mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.exp_pos _).le
  have hbounds := rpow_sub_one_mul_genDawson_bounds hlam hp hu₀ hux hderiv_bounds hε1
  have hsmall_raw := hR x hRx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hscale_nn] at hsmall_raw
  have hsmall : M * (x ^ (p - 1) * Real.exp (-lam * x ^ p)) < δ / 2 :=
    (mul_lt_mul_of_pos_left hsmall_raw hM).trans_eq (by field_simp [hM.ne'])
  have hA_term : A * (x ^ (p - 1) * Real.exp (-lam * x ^ p)) < δ / 2 := by
    have h1 : A ≤ M := (by linarith : A ≤ A + 1).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 hscale_nn).trans_lt hsmall
  have hB_term : ((∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) - A / (1 - ε)) *
      (x ^ (p - 1) * Real.exp (-lam * x ^ p)) < δ / 2 := by
    have h1 : (∫ u in (0 : ℝ)..u₀, Real.exp (lam * u ^ p)) - A / (1 - ε) ≤ B := le_abs_self _
    have h2 : B ≤ M := (by linarith [hB_nn] : B ≤ B + 1).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) hscale_nn).trans_lt hsmall
  have hε_gap : 1 / ((1 - ε) * lam * p) - 1 / (lam * p) ≤ δ / 2 := by
    have hdiff : 1 / ((1 - ε) * lam * p) - 1 / (lam * p) = ε / ((1 - ε) * lam * p) := by
      field_simp [h1e_pos.ne', hlam.ne', hp0.ne']
      ring
    have hε_bound : ε ≤ δ * lam * p / 4 := min_le_right _ _
    rw [hdiff, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1e_half (by positivity : 0 ≤ δ / 2 * (lam * p))]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hbounds.1, hbounds.2, hA_term, hB_term, hε_gap]

/-- Big-O decay `genDawson lam p =O[atTop] (fun x ↦ x ^ (-(p - 1)))` for `1 < p` and `0 < lam`. -/
theorem genDawson_isBigO_rpow {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    genDawson lam p =O[atTop] fun x : ℝ ↦ x ^ (-(p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htend := tendsto_rpow_mul_genDawson hlam hp
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨R, hR⟩ := htend 1 zero_lt_one
  refine Asymptotics.isBigO_iff.mpr ⟨1 / (lam * p) + 1, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 R)] with x hx
  have hx1 : 1 ≤ x := (le_max_left 1 R).trans hx
  have hxR : R ≤ x := (le_max_right 1 R).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hdist := hR x hxR
  rw [Real.dist_eq, abs_lt] at hdist
  have hgd_nn : 0 ≤ genDawson lam p x := genDawson_nonneg hp0.le hx0.le
  have hrpow_pos : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx0 (p - 1)
  have hnorm_gd : ‖genDawson lam p x‖ = genDawson lam p x := Real.norm_of_nonneg hgd_nn
  have hnorm_rpow : ‖x ^ (-(p - 1))‖ = (x ^ (p - 1))⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.norm_of_nonneg (inv_nonneg.mpr hrpow_pos.le)]
  rw [hnorm_gd, hnorm_rpow]
  have hle : x ^ (p - 1) * genDawson lam p x ≤ 1 / (lam * p) + 1 := by linarith
  calc
    genDawson lam p x = (x ^ (p - 1) * genDawson lam p x) * (x ^ (p - 1))⁻¹ := by
      field_simp [hrpow_pos.ne']
    _ ≤ (1 / (lam * p) + 1) * (x ^ (p - 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hrpow_pos.le)

/-- Sub-critical power moments of `Real.genDawson lam p` vanish at `+∞`:
for `0 < lam`, `1 < p`, and `β < p - 1`, `x ^ β * genDawson lam p x → 0`. -/
theorem tendsto_rpow_mul_genDawson_zero_of_lt {lam p β : ℝ} (hlam : 0 < lam) (hp : 1 < p)
    (hβ : β < p - 1) :
    Tendsto (fun x : ℝ ↦ x ^ β * genDawson lam p x) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(p - 1 - β))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hβ)
  have h2 := tendsto_rpow_mul_genDawson hlam hp
  have hmul : Tendsto (fun x : ℝ ↦ x ^ (-(p - 1 - β)) * (x ^ (p - 1) * genDawson lam p x))
      atTop (𝓝 (0 * (1 / (lam * p)))) :=
    h1.mul h2
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← mul_assoc, ← Real.rpow_add hx]
  congr 2
  ring

/-- For `0 < lam` and `1 < p`, `Real.genDawson lam p` vanishes at `+∞`. -/
theorem tendsto_genDawson_zero_of_one_lt {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    Tendsto (genDawson lam p) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_genDawson_zero_of_lt hlam hp (β := 0) (sub_pos.mpr hp)
  simpa only [Real.rpow_zero, one_mul] using h

/-- At the critical exponent `p = 1`, `Real.genDawson lam 1` converges to `1 / lam ≠ 0`
for `0 < lam`. -/
theorem tendsto_genDawson_one {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (genDawson lam 1) atTop (𝓝 (1 / lam)) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-lam * x)) atTop (𝓝 0) := by
    have hpos : Tendsto (fun x : ℝ ↦ lam * x) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hneg : Tendsto (fun x : ℝ ↦ -lam * x) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hpos).congr fun x ↦ by simp [neg_mul]
    exact Real.tendsto_exp_atBot.comp hneg
  have hlim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-lam * x)) / lam) atTop (𝓝 ((1 - 0) / lam)) :=
    (tendsto_const_nhds.sub hexp).div_const lam
  rw [sub_zero] at hlim
  exact hlim.congr fun x ↦ (genDawson_one hlam.ne' x).symm

/-- Sublinear divergence: for `0 < lam` and `0 < p < 1`, `Real.genDawson lam p` tends to `+∞`. -/
theorem tendsto_genDawson_atTop_of_lt_one {lam p : ℝ} (hlam : 0 < lam) (hp0 : 0 < p)
    (hp1 : p < 1) :
    Tendsto (genDawson lam p) atTop atTop := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let δ : ℝ → ℝ := fun x ↦ (x / 2) ^ (1 - p) / lam
  have hδ_top : Tendsto δ atTop atTop := by
    have hx2 : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
      tendsto_id.atTop_div_const zero_lt_two
    exact ((tendsto_rpow_atTop h1p).comp hx2).atTop_div_const hlam
  have hlower : ∀ᶠ x in atTop, δ x * Real.exp (-p) ≤ genDawson lam p x := by
    have hpow_top : Tendsto (fun x : ℝ ↦ (x / 2) ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp0).comp (tendsto_id.atTop_div_const zero_lt_two)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_atTop.mp hpow_top (1 / lam)] with x hx hx_pow
    have hx2_pos : 0 < x / 2 := half_pos hx
    have hδ_pos : 0 < δ x := div_pos (Real.rpow_pos_of_pos hx2_pos (1 - p)) hlam
    have hδ_le : δ x ≤ x / 2 := by
      have hlam_pow : 1 ≤ lam * (x / 2) ^ p := (div_le_iff₀' hlam).mp hx_pow
      have hmul : (x / 2) ^ (1 - p) * (x / 2) ^ p = x / 2 := by
        rw [← Real.rpow_add hx2_pos, sub_add_cancel, Real.rpow_one]
      have hle1 : (x / 2) ^ (1 - p) ≤ (x / 2) ^ (1 - p) * (lam * (x / 2) ^ p) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hx2_pos.le _) hlam_pow
      have heq : (x / 2) ^ (1 - p) * (lam * (x / 2) ^ p) = lam * (x / 2) := by
        rw [mul_left_comm, hmul]
      rw [heq] at hle1
      exact (div_le_iff₀' hlam).mpr hle1
    have hx_sub_pos : 0 < x - δ x := by linarith
    have hx2_le_sub : x / 2 ≤ x - δ x := by linarith
    have h_mvt : ∀ u ∈ Set.Icc (x - δ x) x, x ^ p - u ^ p ≤ p / lam := by
      intro u hu
      rcases hu.2.eq_or_lt with rfl | hux
      · simp only [sub_self]
        positivity
      · have hu_pos : 0 < u := hx_sub_pos.trans_le hu.1
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc u x) :=
          (Real.continuous_rpow_const hp0.le).continuousOn
        have hderiv : ∀ t ∈ Set.Ioo u x, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * t ^ (p - 1)) t :=
          fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hu_pos.trans ht.1).ne')
        obtain ⟨c, hc, hc_slope⟩ :=
          exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) _ hux hcont hderiv
        have hdiff : x ^ p - u ^ p = p * c ^ (p - 1) * (x - u) := by
          rw [hc_slope, div_mul_cancel₀ _ (sub_pos.mpr hux).ne']
        have hcpow : c ^ (p - 1) ≤ (x / 2) ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hx2_pos (hx2_le_sub.trans (hu.1.trans hc.1.le))
            (sub_nonpos.mpr hp1.le)
        have hxu : x - u ≤ δ x := by linarith [hu.1]
        have hprod1 : p * c ^ (p - 1) * (x - u) ≤ p * (x / 2) ^ (p - 1) * δ x :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcpow hp0.le) hxu (sub_nonneg.mpr hux.le)
            (by positivity)
        have hprod2 : p * (x / 2) ^ (p - 1) * δ x = p / lam := by
          have hpow1 : (x / 2) ^ (p - 1) * (x / 2) ^ (1 - p) = 1 := by
            rw [← Real.rpow_add hx2_pos, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
          calc
            p * (x / 2) ^ (p - 1) * ((x / 2) ^ (1 - p) / lam)
                = p * ((x / 2) ^ (p - 1) * (x / 2) ^ (1 - p)) / lam := by ring
            _ = p / lam := by rw [hpow1, mul_one]
        linarith [hdiff, hprod1, hprod2]
    have hf_cont : Continuous fun u : ℝ ↦ Real.exp (lam * u ^ p) :=
      continuous_exp_mul_rpow lam hp0.le
    have hsplit : ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p) =
        (∫ u in (0 : ℝ)..(x - δ x), Real.exp (lam * u ^ p)) +
          ∫ u in (x - δ x)..x, Real.exp (lam * u ^ p) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (x - δ x))
        (hf_cont.intervalIntegrable (x - δ x) x)).symm
    have hleft_nn : 0 ≤ ∫ u in (0 : ℝ)..(x - δ x), Real.exp (lam * u ^ p) :=
      intervalIntegral.integral_nonneg hx_sub_pos.le fun u _ ↦ (Real.exp_pos _).le
    have hright_ge : ∫ u in (x - δ x)..x, Real.exp (lam * u ^ p) ≥
        δ x * Real.exp (lam * x ^ p - p) := by
      have hconst : δ x * Real.exp (lam * x ^ p - p) =
          ∫ _ in (x - δ x)..x, Real.exp (lam * x ^ p - p) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, show x - (x - δ x) = δ x by ring]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hf_cont.intervalIntegrable (x - δ x) x) fun u hu ↦ ?_
      rw [Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left (h_mvt u hu) hlam.le
      rw [mul_div_cancel₀ _ hlam.ne'] at h1
      linarith
    have htot : δ x * Real.exp (lam * x ^ p - p) ≤ ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p) := by
      linarith [hsplit, hleft_nn, hright_ge]
    rw [genDawson_def]
    calc
      δ x * Real.exp (-p)
          = Real.exp (-lam * x ^ p) * (δ x * Real.exp (lam * x ^ p - p)) := by
            rw [mul_left_comm, ← Real.exp_add, show -lam * x ^ p + (lam * x ^ p - p) = -p by ring]
      _ ≤ Real.exp (-lam * x ^ p) * ∫ u in (0 : ℝ)..x, Real.exp (lam * u ^ p) :=
          mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le
  exact tendsto_atTop_mono' _ hlower (hδ_top.atTop_mul_const (Real.exp_pos (-p)))

/-- Complete threshold characterization: for `0 < lam` and `0 < p`,
`Real.genDawson lam p` tends to `0` at `+∞` if and only if `1 < p`. -/
theorem tendsto_genDawson_zero_iff {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    Tendsto (genDawson lam p) atTop (𝓝 0) ↔ 1 < p := by
  constructor
  · intro htend
    rcases lt_trichotomy p 1 with hp1 | rfl | hp1
    · exfalso
      have htop := tendsto_genDawson_atTop_of_lt_one hlam hp hp1
      have hlt : ∀ᶠ x in atTop, genDawson lam p x < 1 :=
        htend.eventually (gt_mem_nhds zero_lt_one)
      have hgt : ∀ᶠ x in atTop, 1 < genDawson lam p x := htop.eventually (eventually_gt_atTop 1)
      obtain ⟨x, hx1, hx2⟩ := (hlt.and hgt).exists
      linarith
    · exfalso
      have h1 := tendsto_nhds_unique htend (tendsto_genDawson_one hlam)
      exact (div_pos one_pos hlam).ne' h1.symm
    · exact hp1
  · exact tendsto_genDawson_zero_of_one_lt hlam

/-! ### Classical Dawson sign and asymptotic witnesses -/

/-- For `0 < x`, `0 < dawson x`. -/
theorem dawson_pos {x : ℝ} (hx : 0 < x) : 0 < dawson x := by
  rw [dawson_eq_genDawson x hx.le]
  exact genDawson_pos two_pos hx

/-- For `x < 0`, `dawson x < 0`. -/
theorem dawson_neg_of_neg {x : ℝ} (hx : x < 0) : dawson x < 0 := by
  have h := dawson_pos (neg_pos.mpr hx)
  rw [dawson_neg] at h
  linarith

/-- Classical Dawson asymptotic normalization: $\lim_{x \to +\infty} x D(x) = \frac{1}{2}$. -/
theorem tendsto_mul_dawson_atTop :
    Tendsto (fun x : ℝ ↦ x * dawson x) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_rpow_mul_genDawson (lam := 1) (p := 2) one_pos one_lt_two
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [dawson_eq_genDawson x hx]

/-- Classical Dawson vanishing at $+\infty$: $\lim_{x \to +\infty} D(x) = 0$. -/
theorem tendsto_dawson_atTop : Tendsto dawson atTop (𝓝 0) := by
  have h := tendsto_genDawson_zero_of_one_lt (lam := 1) (p := 2) one_pos one_lt_two
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [dawson_eq_genDawson x hx]

/-! ### Discrete logarithmic-power harmonic-exponential sums -/

/-- The discrete logarithmic-power harmonic-exponential sum
$$S_n(\lambda, p) = \sum_{k=1}^n \frac{1}{k} \exp\!\Bigl(-\lambda \bigl((\log(n + 1))^p -
  (\log(k + 1))^p\bigr)\Bigr).$$ -/
@[expose]
noncomputable def logPowHarmonicSum (lam p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (1 / (k : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log (k + 1)) ^ p))

/-- Definitional expansion of `Real.logPowHarmonicSum`. -/
theorem logPowHarmonicSum_def (lam p : ℝ) (n : ℕ) :
    logPowHarmonicSum lam p n =
      ∑ k ∈ Finset.Icc 1 n,
        (1 / (k : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log (k + 1)) ^ p)) :=
  rfl

/-- `Real.logPowHarmonicSum` vanishes at `n = 0`. -/
@[simp, grind =]
theorem logPowHarmonicSum_zero (lam p : ℝ) : logPowHarmonicSum lam p 0 = 0 := by
  simp [logPowHarmonicSum_def]

/-- `Real.logPowHarmonicSum lam p n` is nonnegative for all `lam, p : ℝ` and `n : ℕ`. -/
theorem logPowHarmonicSum_nonneg (lam p : ℝ) (n : ℕ) : 0 ≤ logPowHarmonicSum lam p n := by
  rw [logPowHarmonicSum_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le

private noncomputable def logPowIntegrand (lam p x : ℝ) : ℝ :=
  (1 / x) * Real.exp (lam * (Real.log x) ^ p)

private lemma logPowHarmonicSum_le_two_mul_shifted (lam p : ℝ) (n : ℕ) :
    logPowHarmonicSum lam p n ≤
      2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
        ∑ m ∈ Finset.Icc 2 (n + 1), logPowIntegrand lam p m := by
  rw [logPowHarmonicSum_def]
  have h1 : ∑ k ∈ Finset.Icc 1 n,
        (1 / (k : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log (k + 1)) ^ p)) ≤
      ∑ k ∈ Finset.Icc 1 n,
        2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
          ((1 / ((k : ℝ) + 1)) * Real.exp (lam * (Real.log (k + 1)) ^ p)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hk_recip : (1 : ℝ) / k ≤ 2 * (1 / ((k : ℝ) + 1)) := by
      rw [one_div, one_div, mul_comm 2 _, ← div_eq_inv_mul, inv_eq_one_div,
        div_le_div_iff₀ hk_pos (by positivity)]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      linarith
    have hexp_eq : Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log (k + 1)) ^ p)) =
        Real.exp (-lam * (Real.log (n + 1)) ^ p) * Real.exp (lam * (Real.log (k + 1)) ^ p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    calc
      1 / (k : ℝ) *
          (Real.exp (-lam * (Real.log (n + 1)) ^ p) * Real.exp (lam * (Real.log (k + 1)) ^ p))
          ≤ 2 * (1 / ((k : ℝ) + 1)) *
              (Real.exp (-lam * (Real.log (n + 1)) ^ p) *
                Real.exp (lam * (Real.log (k + 1)) ^ p)) :=
            mul_le_mul_of_nonneg_right hk_recip (by positivity)
      _ = 2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
            ((1 / ((k : ℝ) + 1)) * Real.exp (lam * (Real.log (k + 1)) ^ p)) := by ring
  refine h1.trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    simp [logPowIntegrand, Nat.cast_add, Nat.cast_one]

private lemma hasDerivAt_logPowIntegrand {lam p x : ℝ} (hx : 1 < x) :
    HasDerivAt (logPowIntegrand lam p)
      ((lam * p * (Real.log x) ^ (p - 1) - 1) / x ^ 2 * Real.exp (lam * (Real.log x) ^ p)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-1 / x ^ 2) x :=
    (hasDerivAt_id x).inv hx0.ne'
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have hpow : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ p) (p * (Real.log x) ^ (p - 1) * x⁻¹) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')).comp x hlog
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * (Real.log t) ^ p))
      (Real.exp (lam * (Real.log x) ^ p) * (lam * (p * (Real.log x) ^ (p - 1) * x⁻¹))) x :=
    (hpow.const_mul lam).exp
  have heq : logPowIntegrand lam p =
      (fun t : ℝ ↦ t⁻¹) * fun t : ℝ ↦ Real.exp (lam * (Real.log t) ^ p) := by
    ext t
    simp [logPowIntegrand, one_div]
  have hprod := h1.mul hexp
  rw [← heq] at hprod
  refine hprod.congr_deriv ?_
  field_simp [hx0.ne']
  ring

private lemma exists_logPowIntegrand_threshold {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      (∀ x : ℝ, (M₀ : ℝ) ≤ x → 1 < x ∧ 0 < Real.log x ∧
        1 ≤ lam * p * (Real.log x) ^ (p - 1) ∧
        (p - 1) / (lam * p * (Real.log x) ^ p) ≤ 1 / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop hp1).comp Real.tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp0).comp Real.tendsto_log_atTop
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (h1.eventually (eventually_ge_atTop (1 / (lam * p))))
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atTop.mp (h2.eventually (eventually_ge_atTop (2 * (p - 1) / (lam * p))))
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (max 2 R₁) R₂)
  refine ⟨M₀, ?_, fun x hx ↦ ?_⟩
  · have h2lt : (2 : ℝ) < M₀ := (lt_of_le_of_lt ((le_max_left 2 R₁).trans (le_max_left _ _)) hM₀)
    exact_mod_cast h2lt.le
  · have h2x : (2 : ℝ) < x :=
      ((lt_of_le_of_lt ((le_max_left 2 R₁).trans (le_max_left _ _)) hM₀)).trans_le hx
    have h1x : 1 < x := by linarith
    have hxR1 : R₁ ≤ x := ((le_max_right 2 R₁).trans (le_max_left _ _)).trans (hM₀.le.trans hx)
    have hxR2 : R₂ ≤ x := (le_max_right _ R₂).trans (hM₀.le.trans hx)
    have hlog_pos : 0 < Real.log x := Real.log_pos h1x
    have hlp1 : 1 ≤ lam * p * (Real.log x) ^ (p - 1) :=
      (div_le_iff₀' (by positivity)).mp (hR₁ x hxR1)
    have hlp2 : (p - 1) / (lam * p * (Real.log x) ^ p) ≤ 1 / 2 := by
      have hge := hR₂ x hxR2
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ lam * p)
      have hcancel : lam * p * (2 * (p - 1) / (lam * p)) = 2 * (p - 1) := by
        field_simp [hlam.ne', hp0.ne']
      nlinarith [hcancel]
    exact ⟨h1x, hlog_pos, hlp1, hlp2⟩

private lemma continuousOn_logPowIntegrand (lam p : ℝ) :
    ContinuousOn (logPowIntegrand lam p) (Set.Ioi 1) := by
  intro x (hx : 1 < x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hpow : ContinuousAt (fun t : ℝ ↦ (Real.log t) ^ p) x :=
    (Real.continuousAt_rpow_const (Real.log x) p (Or.inl hlog_pos.ne')).comp
      (Real.continuousAt_log hx0.ne')
  have h1 : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) / t) x :=
    continuousAt_const.div continuousAt_id hx0.ne'
  exact (h1.mul (Real.continuous_exp.continuousAt.comp
    (continuousAt_const.mul hpow))).continuousWithinAt

private lemma continuousOn_dawsonProfileLogDeriv {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    ContinuousOn
      (fun x : ℝ ↦ (1 - (p - 1) / (lam * p * (Real.log x) ^ p)) *
        Real.exp (lam * (Real.log x) ^ p) * (1 / x))
      (Set.Ioi 1) := by
  intro x (hx : 1 < x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hpow_c : ContinuousAt (fun t : ℝ ↦ (Real.log t) ^ p) x :=
    (Real.continuousAt_rpow_const (Real.log x) p (Or.inl hlog_pos.ne')).comp
      (Real.continuousAt_log hx0.ne')
  have hden_ne : lam * p * (Real.log x) ^ p ≠ 0 := by positivity
  have hfac : ContinuousAt (fun t : ℝ ↦ 1 - (p - 1) / (lam * p * (Real.log t) ^ p)) x :=
    continuousAt_const.sub (continuousAt_const.div (continuousAt_const.mul hpow_c) hden_ne)
  have hexp_c : ContinuousAt (fun t : ℝ ↦ Real.exp (lam * (Real.log t) ^ p)) x :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hpow_c)
  have hinv_c : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) / t) x :=
    continuousAt_const.div continuousAt_id hx0.ne'
  exact ((hfac.mul hexp_c).mul hinv_c).continuousWithinAt

private lemma monotoneOn_logPowIntegrand {lam p : ℝ} {M₀ : ℕ}
    (hM₀ : ∀ x : ℝ, (M₀ : ℝ) ≤ x → 1 < x ∧ 0 < Real.log x ∧
      1 ≤ lam * p * (Real.log x) ^ (p - 1) ∧
      (p - 1) / (lam * p * (Real.log x) ^ p) ≤ 1 / 2) :
    MonotoneOn (logPowIntegrand lam p) (Set.Ici (M₀ : ℝ)) := by
  have hcont : ContinuousOn (logPowIntegrand lam p) (Set.Ici (M₀ : ℝ)) :=
    (continuousOn_logPowIntegrand lam p).mono fun x hx ↦ (hM₀ x hx).1
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (M₀ : ℝ)) hcont
    (f' := fun x : ℝ ↦ (lam * p * (Real.log x) ^ (p - 1) - 1) / x ^ 2 *
      Real.exp (lam * (Real.log x) ^ p)) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_logPowIntegrand (hM₀ x hx.le).1).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_info := hM₀ x hx.le
    have hnum : 0 ≤ lam * p * (Real.log x) ^ (p - 1) - 1 := sub_nonneg.mpr hx_info.2.2.1
    positivity

private lemma integral_logPowIntegrand_le {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p)
    {M₀ n : ℕ} (hM₀ : ∀ x : ℝ, (M₀ : ℝ) ≤ x → 1 < x ∧ 0 < Real.log x ∧
      1 ≤ lam * p * (Real.log x) ^ (p - 1) ∧
      (p - 1) / (lam * p * (Real.log x) ^ p) ≤ 1 / 2) (hn_lt : M₀ < n + 1) :
    ∫ x in (M₀ : ℝ)..((n + 1 : ℕ) : ℝ), logPowIntegrand lam p x ≤
      2 * dawsonAsympProfile lam p (Real.log (n + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h_le_deriv : ∀ x ∈ Set.Icc (M₀ : ℝ) ((n + 1 : ℕ) : ℝ),
      logPowIntegrand lam p x ≤
        2 * ((1 - (p - 1) / (lam * p * (Real.log x) ^ p)) *
          Real.exp (lam * (Real.log x) ^ p) * (1 / x)) := by
    intro x hx
    have hinfo := hM₀ x hx.1
    have h12 : (1 / 2 : ℝ) ≤ 1 - (p - 1) / (lam * p * (Real.log x) ^ p) := by linarith [hinfo.2.2.2]
    have hexp_nn : 0 ≤ Real.exp (lam * (Real.log x) ^ p) := (Real.exp_pos _).le
    have hx_pos : 0 < x := zero_lt_one.trans hinfo.1
    rw [logPowIntegrand]
    calc
      1 / x * Real.exp (lam * (Real.log x) ^ p)
          = 2 * ((1 / 2 : ℝ) * Real.exp (lam * (Real.log x) ^ p) * (1 / x)) := by ring
      _ ≤ 2 * ((1 - (p - 1) / (lam * p * (Real.log x) ^ p)) *
            Real.exp (lam * (Real.log x) ^ p) * (1 / x)) := by gcongr
  have h_deriv_comp : ∀ x ∈ Set.uIcc (M₀ : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ ↦ dawsonAsympProfile lam p (Real.log t))
        ((1 - (p - 1) / (lam * p * (Real.log x) ^ p)) *
          Real.exp (lam * (Real.log x) ^ p) * (1 / x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by exact_mod_cast hn_lt.le)] at hx
    have hinfo := hM₀ x hx.1
    have hx0 : 0 < x := zero_lt_one.trans hinfo.1
    have hlog : HasDerivAt Real.log (1 / x) x := by
      simpa [one_div] using Real.hasDerivAt_log hx0.ne'
    exact (hasDerivAt_dawsonAsympProfile hlam hp hinfo.2.1).comp x hlog
  have h_sub_Ioi : Set.uIcc (M₀ : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ioi 1 := by
    rw [Set.uIcc_of_le (by exact_mod_cast hn_lt.le)]
    intro x hx
    exact (hM₀ x hx.1).1
  have h_integrand_cont : ContinuousOn (logPowIntegrand lam p)
      (Set.uIcc (M₀ : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    (continuousOn_logPowIntegrand lam p).mono h_sub_Ioi
  have h_single_cont : ContinuousOn
      (fun x : ℝ ↦ (1 - (p - 1) / (lam * p * (Real.log x) ^ p)) *
        Real.exp (lam * (Real.log x) ^ p) * (1 / x))
      (Set.uIcc (M₀ : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    (continuousOn_dawsonProfileLogDeriv hlam hp0).mono h_sub_Ioi
  have h_dcomp_cont : ContinuousOn
      (fun x : ℝ ↦ 2 * ((1 - (p - 1) / (lam * p * (Real.log x) ^ p)) *
        Real.exp (lam * (Real.log x) ^ p) * (1 / x)))
      (Set.uIcc (M₀ : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    continuousOn_const.mul h_single_cont
  have hm := intervalIntegral.integral_mono_on (by exact_mod_cast hn_lt.le)
    (h_integrand_cont.intervalIntegrable (μ := volume))
    (h_dcomp_cont.intervalIntegrable (μ := volume)) h_le_deriv
  have hftc : ∫ x in (M₀ : ℝ)..((n + 1 : ℕ) : ℝ),
        2 * ((1 - (p - 1) / (lam * p * (Real.log x) ^ p)) *
          Real.exp (lam * (Real.log x) ^ p) * (1 / x)) =
      2 * (dawsonAsympProfile lam p (Real.log ((n + 1 : ℕ) : ℝ)) -
        dawsonAsympProfile lam p (Real.log (M₀ : ℝ))) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv_comp
      (h_single_cont.intervalIntegrable (μ := volume))
  have hint_le := hm.trans_eq hftc
  have hgM_nn : 0 ≤ dawsonAsympProfile lam p (Real.log (M₀ : ℝ)) :=
    dawsonAsympProfile_nonneg hlam hp0 (hM₀ (M₀ : ℝ) le_rfl).2.1.le
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hle' : ∫ x in (M₀ : ℝ)..((n + 1 : ℕ) : ℝ), logPowIntegrand lam p x ≤
      2 * (dawsonAsympProfile lam p (Real.log (n + 1)) -
        dawsonAsympProfile lam p (Real.log (M₀ : ℝ))) := by
    simpa only [hcast] using hint_le
  linarith [hle', hgM_nn]

private lemma sum_Ico_le_integral_of_monotoneOn {f : ℝ → ℝ} {a : ℕ}
    (hf_mono : MonotoneOn f (Set.Ici (a : ℝ))) (hf_cont : ContinuousOn f (Set.Ici (a : ℝ))) :
    ∀ k : ℕ, a ≤ k → ∑ m ∈ Finset.Ico a k, f m ≤ ∫ x in (a : ℝ)..(k : ℝ), f x
  | 0, hk => by
    have ha : a = 0 := Nat.le_zero.mp hk
    subst ha
    simp
  | k + 1, hk => by
    rcases hk.eq_or_lt with h_eq | h_lt
    · rw [← h_eq, Finset.Ico_self, Finset.sum_empty, intervalIntegral.integral_same]
    · have hk' : a ≤ k := Nat.lt_succ_iff.mp h_lt
      have ih := sum_Ico_le_integral_of_monotoneOn hf_mono hf_cont k hk'
      have hak : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
      have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
      have ha_sub_k : Set.uIcc (a : ℝ) (k : ℝ) ⊆ Set.Ici (a : ℝ) := by
        rw [Set.uIcc_of_le hak]
        exact Set.Icc_subset_Ici_self
      have hk_sub_k1 : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Ici (a : ℝ) := by
        rw [Set.uIcc_of_le hk1]
        intro x hx
        exact hak.trans hx.1
      have hsplit : ∫ x in (a : ℝ)..((k + 1 : ℕ) : ℝ), f x =
          (∫ x in (a : ℝ)..(k : ℝ), f x) + ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hf_cont.mono ha_sub_k).intervalIntegrable)
          ((hf_cont.mono hk_sub_k1).intervalIntegrable)).symm
      have hstep : f k ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
        have hconst : f k = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f k := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast
          ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hk1 intervalIntegrable_const
          ((hf_cont.mono hk_sub_k1).intervalIntegrable) fun x hx ↦ ?_
        exact hf_mono hak (hak.trans hx.1) hx.1
      rw [Finset.sum_Ico_succ_top hk', hsplit]
      exact add_le_add ih hstep

private lemma logPowHarmonicSum_superlinear_upper {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    ∃ (M₀ : ℕ) (C₁ : ℝ), 2 ≤ M₀ ∧ 0 ≤ C₁ ∧
      ∀ n : ℕ, M₀ ≤ n →
        logPowHarmonicSum lam p n ≤
          2 * C₁ * Real.exp (-lam * (Real.log (n + 1)) ^ p) +
            4 / (lam * p * (Real.log (n + 1)) ^ (p - 1)) +
            2 / ((n : ℝ) + 1) := by
  obtain ⟨M₀, hM₀_ge2, hM₀⟩ := exists_logPowIntegrand_threshold hlam hp
  let C₁ : ℝ := ∑ m ∈ Finset.Ico 2 M₀, logPowIntegrand lam p m
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun m _ ↦ by
    rw [logPowIntegrand]
    positivity
  refine ⟨M₀, C₁, hM₀_ge2, hC₁_nn, fun n hn ↦ ?_⟩
  have hshift := logPowHarmonicSum_le_two_mul_shifted lam p n
  have hn_lt : M₀ < n + 1 := Nat.lt_succ_of_le hn
  have hsplit_sum : ∑ m ∈ Finset.Icc 2 (n + 1), logPowIntegrand lam p m =
      C₁ + (∑ m ∈ Finset.Ico M₀ (n + 1), logPowIntegrand lam p m) +
        logPowIntegrand lam p (n + 1) := by
    have hsplit1 : ∑ m ∈ Finset.Icc 2 (n + 1), logPowIntegrand lam p m =
        (∑ m ∈ Finset.Ico 2 (n + 1), logPowIntegrand lam p m) +
          logPowIntegrand lam p (n + 1) := by
      have hico : Finset.Ico 2 (n + 1) = Finset.Icc 2 n := rfl
      rw [hico, Finset.sum_Icc_succ_top (by omega)]
      push_cast
      rfl
    rw [hsplit1, ← Finset.sum_Ico_consecutive (f := fun m : ℕ ↦ logPowIntegrand lam p m)
      hM₀_ge2 hn_lt.le]
  have hcont_Ici : ContinuousOn (logPowIntegrand lam p) (Set.Ici (M₀ : ℝ)) :=
    (continuousOn_logPowIntegrand lam p).mono fun x hx ↦ (hM₀ x hx).1
  have hsum_le_int : ∑ m ∈ Finset.Ico M₀ (n + 1), logPowIntegrand lam p m ≤
      ∫ x in (M₀ : ℝ)..((n + 1 : ℕ) : ℝ), logPowIntegrand lam p x :=
    sum_Ico_le_integral_of_monotoneOn (monotoneOn_logPowIntegrand hM₀) hcont_Ici (n + 1) hn_lt.le
  have hint_ub := integral_logPowIntegrand_le hlam hp hM₀ hn_lt
  have hsum_ub : ∑ m ∈ Finset.Icc 2 (n + 1), logPowIntegrand lam p m ≤
      C₁ + 2 * dawsonAsympProfile lam p (Real.log (n + 1)) + logPowIntegrand lam p (n + 1) := by
    rw [hsplit_sum]
    have h1 : (∑ m ∈ Finset.Ico M₀ (n + 1), logPowIntegrand lam p m) ≤
        2 * dawsonAsympProfile lam p (Real.log (n + 1)) := hsum_le_int.trans hint_ub
    linarith [h1]
  have hexp_nn : 0 ≤ 2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) := by positivity
  have hmul_ub := mul_le_mul_of_nonneg_left hsum_ub hexp_nn
  have hprof_cancel : 2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
      (2 * dawsonAsympProfile lam p (Real.log (n + 1))) =
      4 / (lam * p * (Real.log (n + 1)) ^ (p - 1)) := by
    rw [dawsonAsympProfile]
    have hexp1 : Real.exp (-lam * (Real.log (n + 1)) ^ p) *
        Real.exp (lam * (Real.log (n + 1)) ^ p) = 1 := by
      rw [← Real.exp_add, show -lam * (Real.log (n + 1)) ^ p +
        lam * (Real.log (n + 1)) ^ p = 0 by ring, Real.exp_zero]
    calc
      2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
          (2 * (1 / (lam * p * (Real.log (n + 1)) ^ (p - 1)) *
            Real.exp (lam * (Real.log (n + 1)) ^ p)))
          = 4 / (lam * p * (Real.log (n + 1)) ^ (p - 1)) *
              (Real.exp (-lam * (Real.log (n + 1)) ^ p) *
                Real.exp (lam * (Real.log (n + 1)) ^ p)) := by ring
      _ = 4 / (lam * p * (Real.log (n + 1)) ^ (p - 1)) := by rw [hexp1, mul_one]
  have hlast_cancel : 2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
      logPowIntegrand lam p (n + 1) = 2 / ((n : ℝ) + 1) := by
    rw [logPowIntegrand]
    have hexp1 : Real.exp (-lam * (Real.log (n + 1)) ^ p) *
        Real.exp (lam * (Real.log ((n : ℝ) + 1)) ^ p) = 1 := by
      rw [← Real.exp_add, show -lam * (Real.log (n + 1)) ^ p +
        lam * (Real.log ((n : ℝ) + 1)) ^ p = 0 by ring, Real.exp_zero]
    calc
      2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
          (1 / ((n : ℝ) + 1) * Real.exp (lam * (Real.log ((n : ℝ) + 1)) ^ p))
          = (2 / ((n : ℝ) + 1)) *
              (Real.exp (-lam * (Real.log (n + 1)) ^ p) *
                Real.exp (lam * (Real.log ((n : ℝ) + 1)) ^ p)) := by ring
      _ = 2 / ((n : ℝ) + 1) := by rw [hexp1, mul_one]
  calc
    logPowHarmonicSum lam p n
        ≤ 2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
            ∑ m ∈ Finset.Icc 2 (n + 1), logPowIntegrand lam p m := hshift
    _ ≤ 2 * Real.exp (-lam * (Real.log (n + 1)) ^ p) *
          (C₁ + 2 * dawsonAsympProfile lam p (Real.log (n + 1)) +
            logPowIntegrand lam p (n + 1)) := hmul_ub
    _ = 2 * C₁ * Real.exp (-lam * (Real.log (n + 1)) ^ p) +
          4 / (lam * p * (Real.log (n + 1)) ^ (p - 1)) +
          2 / ((n : ℝ) + 1) := by
        rw [mul_add, mul_add, hprof_cancel, hlast_cancel]
        ring

private lemma tendsto_log_nat_add_one_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Big-O logarithmic decay of `Real.logPowHarmonicSum lam p` when `1 < p` and `0 < lam`:
`logPowHarmonicSum lam p =O[atTop] (fun n : ℕ ↦ (Real.log (n + 1)) ^ (-(p - 1)))`. -/
theorem logPowHarmonicSum_isBigO_log_rpow {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    logPowHarmonicSum lam p =O[atTop] fun n : ℕ ↦ (Real.log (n + 1)) ^ (-(p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨M₀, C₁, hM₀2, hC₁_nn, hbound⟩ := logPowHarmonicSum_superlinear_upper hlam hp
  have h1 : Tendsto (fun n : ℕ ↦
      (Real.log (n + 1)) ^ (p - 1) * Real.exp (-lam * (Real.log (n + 1)) ^ p)) atTop (𝓝 0) :=
    (tendsto_rpow_sub_one_mul_exp_neg_rpow hlam hp).comp tendsto_log_nat_add_one_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (Real.log (n + 1)) ^ (p - 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hlog := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p - 1) 1 zero_lt_one).comp
      tendsto_log_nat_add_one_atTop
    refine hlog.congr' ?_
    filter_upwards with n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Function.comp_apply, neg_one_mul, Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]
  have h1_ev : ∀ᶠ n : ℕ in atTop,
      2 * C₁ * ((Real.log (n + 1)) ^ (p - 1) * Real.exp (-lam * (Real.log (n + 1)) ^ p)) ≤ 1 :=
    (h1.const_mul (2 * C₁)).eventually (Iic_mem_nhds (by simp))
  have h2_ev : ∀ᶠ n : ℕ in atTop,
      2 * ((Real.log (n + 1)) ^ (p - 1) / ((n : ℝ) + 1)) ≤ 1 :=
    (h2.const_mul 2).eventually (Iic_mem_nhds (by simp))
  refine Asymptotics.isBigO_iff.mpr ⟨4 / (lam * p) + 2, ?_⟩
  filter_upwards [eventually_ge_atTop (max M₀ 1), h1_ev, h2_ev] with n hn h1n h2n
  have hnM : M₀ ≤ n := (le_max_left M₀ 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right M₀ 1).trans hn
  have hlog_pos : 0 < Real.log (n + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hrpow_pos : 0 < (Real.log (n + 1)) ^ (p - 1) := Real.rpow_pos_of_pos hlog_pos (p - 1)
  have hnorm_lhs : ‖logPowHarmonicSum lam p n‖ = logPowHarmonicSum lam p n :=
    Real.norm_of_nonneg (logPowHarmonicSum_nonneg lam p n)
  have hnorm_rhs : ‖(Real.log (n + 1)) ^ (-(p - 1))‖ = ((Real.log (n + 1)) ^ (p - 1))⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le, Real.norm_of_nonneg (inv_nonneg.mpr hrpow_pos.le)]
  rw [hnorm_lhs, hnorm_rhs]
  have hub := hbound n hnM
  have hmul : (Real.log (n + 1)) ^ (p - 1) * logPowHarmonicSum lam p n ≤ 4 / (lam * p) + 2 := by
    have hstep := mul_le_mul_of_nonneg_left hub hrpow_pos.le
    have hmid : (Real.log (n + 1)) ^ (p - 1) *
        (4 / (lam * p * (Real.log (n + 1)) ^ (p - 1))) = 4 / (lam * p) := by
      field_simp [hlam.ne', hp0.ne', hrpow_pos.ne']
    have hleft : (Real.log (n + 1)) ^ (p - 1) *
        (2 * C₁ * Real.exp (-lam * (Real.log (n + 1)) ^ p)) =
        2 * C₁ * ((Real.log (n + 1)) ^ (p - 1) * Real.exp (-lam * (Real.log (n + 1)) ^ p)) := by
      ring
    have hright : (Real.log (n + 1)) ^ (p - 1) * (2 / ((n : ℝ) + 1)) =
        2 * ((Real.log (n + 1)) ^ (p - 1) / ((n : ℝ) + 1)) := by
      ring
    linarith [hstep, hmid, hleft, hright, h1n, h2n]
  calc
    logPowHarmonicSum lam p n
        = ((Real.log (n + 1)) ^ (p - 1) * logPowHarmonicSum lam p n) *
            ((Real.log (n + 1)) ^ (p - 1))⁻¹ := by
          field_simp [hrpow_pos.ne']
    _ ≤ (4 / (lam * p) + 2) * ((Real.log (n + 1)) ^ (p - 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hrpow_pos.le)

/-- Sub-critical logarithmic power moments of `Real.logPowHarmonicSum lam p` vanish as
`n → ∞`: for `0 < lam`, `1 < p`, and `β < p - 1`,
`(Real.log (n + 1)) ^ β * logPowHarmonicSum lam p n → 0`. -/
theorem tendsto_log_rpow_mul_logPowHarmonicSum_zero {lam p β : ℝ} (hlam : 0 < lam) (hp : 1 < p)
    (hβ : β < p - 1) :
    Tendsto (fun n : ℕ ↦ (Real.log (n + 1)) ^ β * logPowHarmonicSum lam p n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (logPowHarmonicSum_isBigO_log_rpow hlam hp).bound
  have hC_nn : 0 ≤ C := by
    obtain ⟨n, hn⟩ := (eventually_ge_atTop 1).and hC |>.exists
    have hnorm := hn.2
    exact nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans hnorm) (by
        have hpos : 0 < (Real.log ((n : ℝ) + 1)) ^ (-(p - 1)) :=
          Real.rpow_pos_of_pos (Real.log_pos (by
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
            linarith)) _
        rw [Real.norm_of_nonneg hpos.le]
        exact hpos)
  have htop : Tendsto (fun n : ℕ ↦ C * (Real.log (n + 1)) ^ (-(p - 1 - β))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp tendsto_log_nat_add_one_atTop
    simpa [mul_zero] using h1.const_mul C
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
    exact mul_nonneg (Real.rpow_nonneg hlog_nn β) (logPowHarmonicSum_nonneg lam p n)
  · filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
    have hsum_le : logPowHarmonicSum lam p n ≤ C * (Real.log (n + 1)) ^ (-(p - 1)) := by
      rwa [Real.norm_of_nonneg (logPowHarmonicSum_nonneg lam p n),
        Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _)] at hCn
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hlog_pos.le β)
    refine hmul.trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hlog_pos]
    congr 2
    ring

/-- For `0 < lam` and `1 < p`, `Real.logPowHarmonicSum lam p n → 0` as `n → ∞`. -/
theorem tendsto_logPowHarmonicSum_zero_of_one_lt {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) :
    Tendsto (logPowHarmonicSum lam p) atTop (𝓝 0) := by
  have h := tendsto_log_rpow_mul_logPowHarmonicSum_zero hlam hp (β := 0) (sub_pos.mpr hp)
  simpa only [Real.rpow_zero, one_mul] using h

private lemma logPowHarmonicSum_window_lower {lam p : ℝ} (n : ℕ) (hn : 5 ≤ n) :
    ∑ m ∈ Finset.Icc ((n + 3) / 2) (n + 1),
        (1 / (m : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log m) ^ p)) ≤
      logPowHarmonicSum lam p n := by
  rw [logPowHarmonicSum_def]
  have hsub : Finset.Icc ((n + 3) / 2) (n + 1) ⊆ Finset.Icc 2 (n + 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have h_le_shift :
      ∑ m ∈ Finset.Icc 2 (n + 1),
          (1 / (m : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log m) ^ p)) ≤
        ∑ k ∈ Finset.Icc 1 n,
          (1 / (k : ℝ)) *
            Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log (k + 1)) ^ p)) := by
    have hbij :
        ∑ m ∈ Finset.Icc 2 (n + 1),
            (1 / (m : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log m) ^ p)) =
          ∑ k ∈ Finset.Icc 1 n,
            (1 / ((k : ℝ) + 1)) *
              Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log (k + 1)) ^ p)) := by
      refine (Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_).symm
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; simp [Nat.cast_add, Nat.cast_one]
    rw [hbij]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact one_div_le_one_div_of_le hk_pos (by linarith)
  have h_win :
      ∑ m ∈ Finset.Icc ((n + 3) / 2) (n + 1),
          (1 / (m : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log m) ^ p)) ≤
        ∑ m ∈ Finset.Icc 2 (n + 1),
          (1 / (m : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log m) ^ p)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
      mul_nonneg (by positivity) (Real.exp_pos _).le
  exact h_win.trans h_le_shift

private lemma window_card_mul_inv_ge_half (n : ℕ) :
    (1 / 2 : ℝ) ≤
      ((Finset.Icc ((n + 3) / 2) (n + 1)).card : ℝ) * (1 / ((n : ℝ) + 1)) := by
  have hcard : (Finset.Icc ((n + 3) / 2) (n + 1)).card = n + 2 - (n + 3) / 2 := by
    rw [Nat.card_Icc]
  have h2 : n + 1 ≤ 2 * (n + 2 - (n + 3) / 2) := by omega
  have h2r : (n : ℝ) + 1 ≤ 2 * ((Finset.Icc ((n + 3) / 2) (n + 1)).card : ℝ) := by
    rw [hcard]
    exact_mod_cast h2
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_one_div, le_div_iff₀ hn1]
  linarith

private lemma log_sub_log_le_log_two {n m : ℕ} (hm0 : 0 < m) (hle : n + 1 ≤ 2 * m) :
    Real.log ((n : ℝ) + 1) - Real.log m ≤ Real.log 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn_le_2m : (n : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hle
  rw [← Real.log_div (by positivity) hm_pos.ne']
  exact Real.log_le_log (by positivity) ((div_le_iff₀ hm_pos).mpr (by linarith))

private lemma logPowHarmonicSum_ge_of_window_gap {lam p C : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : 5 ≤ n)
    (hgap : ∀ m ∈ Finset.Icc ((n + 3) / 2) (n + 1),
      (Real.log (n + 1)) ^ p - (Real.log m) ^ p ≤ C) :
    (1 / 2 : ℝ) * Real.exp (-lam * C) ≤ logPowHarmonicSum lam p n := by
  have hwin := logPowHarmonicSum_window_lower (lam := lam) (p := p) n hn
  have hterm : ∀ m ∈ Finset.Icc ((n + 3) / 2) (n + 1),
      (1 / ((n : ℝ) + 1)) * Real.exp (-lam * C) ≤
        (1 / (m : ℝ)) * Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log m) ^ p)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    have hm_le : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm.2
    have hexp : Real.exp (-lam * C) ≤
        Real.exp (-lam * ((Real.log (n + 1)) ^ p - (Real.log m) ^ p)) := by
      rw [Real.exp_le_exp]
      have hgp := hgap m (Finset.mem_Icc.mpr hm)
      nlinarith
    exact mul_le_mul (one_div_le_one_div_of_le hm_pos hm_le) hexp
      (Real.exp_pos _).le (by positivity)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hhalf := mul_le_mul_of_nonneg_right (window_card_mul_inv_ge_half n)
    (Real.exp_pos (-lam * C)).le
  linarith [hwin, hsum, hhalf, show ((Finset.Icc ((n + 3) / 2) (n + 1)).card : ℝ) *
      (1 / ((n : ℝ) + 1) * Real.exp (-lam * C)) =
      (((Finset.Icc ((n + 3) / 2) (n + 1)).card : ℝ) * (1 / ((n : ℝ) + 1))) *
        Real.exp (-lam * C) by ring]

/-- For `0 < lam` and `0 < p ≤ 1`, `Real.logPowHarmonicSum lam p n` stays uniformly bounded
below by a strictly positive constant for all sufficiently large `n`. -/
theorem exists_pos_eventually_le_logPowHarmonicSum_of_le_one {lam p : ℝ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ c > 0, ∀ᶠ n in atTop, c ≤ logPowHarmonicSum lam p n := by
  rcases hp1.eq_or_lt with rfl | hp_lt
  · refine ⟨(1 / 2 : ℝ) * Real.exp (-lam * Real.log 2), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 5] with n hn
    refine logPowHarmonicSum_ge_of_window_gap hlam hn fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Real.rpow_one, Real.rpow_one]
    exact log_sub_log_le_log_two (by omega) (by omega)
  · have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    let C₀ : ℝ := p * (Real.log 3) ^ (p - 1) * Real.log 2
    refine ⟨(1 / 2 : ℝ) * Real.exp (-lam * C₀), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 5] with n hn
    refine logPowHarmonicSum_ge_of_window_gap hlam hn fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hm_ge3 : 3 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm_le : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm.2
    have hlog3_le_m : Real.log 3 ≤ Real.log m :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm_ge3)
    have hlog_m_le_n : Real.log m ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hm_pos hm_le
    have hlog_gap := log_sub_log_le_log_two (by omega : 0 < m) (by omega : n + 1 ≤ 2 * m)
    rcases hlog_m_le_n.eq_or_lt with h_eq | h_lt
    · rw [h_eq, sub_self]
      have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      dsimp [C₀]
      positivity
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc (Real.log m) (Real.log (n + 1))) :=
        (Real.continuous_rpow_const hp0.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo (Real.log m) (Real.log (n + 1)),
          HasDerivAt (fun t : ℝ ↦ t ^ p) (p * t ^ (p - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const
          (Or.inl (hlog3_pos.trans (hlog3_le_m.trans_lt ht.1)).ne')
      obtain ⟨c, hc, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) _ h_lt hcont hderiv
      have hdiff : (Real.log (n + 1)) ^ p - (Real.log m) ^ p =
          p * c ^ (p - 1) * (Real.log (n + 1) - Real.log m) := by
        rw [hc_slope, div_mul_cancel₀ _ (sub_pos.mpr h_lt).ne']
      have hcpow : c ^ (p - 1) ≤ (Real.log 3) ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hlog3_pos (hlog3_le_m.trans hc.1.le)
          (sub_nonpos.mpr hp_lt.le)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hcpow hp0.le) hlog_gap
        (sub_nonneg.mpr h_lt.le) (by positivity)
      linarith [hdiff, h1]

/-- For `0 < lam` and `0 < p ≤ 1`, `Real.logPowHarmonicSum lam p` does not tend to `0`. -/
theorem not_tendsto_logPowHarmonicSum_zero_of_le_one {lam p : ℝ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ Tendsto (logPowHarmonicSum lam p) atTop (𝓝 0) := by
  intro htend
  obtain ⟨c, hc, h_ev⟩ := exists_pos_eventually_le_logPowHarmonicSum_of_le_one hlam hp0 hp1
  have hlt : ∀ᶠ n in atTop, logPowHarmonicSum lam p n < c := htend.eventually (gt_mem_nhds hc)
  obtain ⟨n, hn1, hn2⟩ := (h_ev.and hlt).exists
  linarith

/-- For `0 < lam` and `0 < p ≤ 1`, the `EReal` limit superior of `Real.logPowHarmonicSum lam p`
is strictly positive. -/
theorem pos_limsup_ereal_logPowHarmonicSum_of_le_one {lam p : ℝ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (0 : EReal) < Filter.limsup (fun n ↦ (logPowHarmonicSum lam p n : EReal)) atTop := by
  obtain ⟨c, hc, h_ev⟩ := exists_pos_eventually_le_logPowHarmonicSum_of_le_one hlam hp0 hp1
  have hfreq : ∃ᶠ n in atTop, (c : EReal) ≤ (logPowHarmonicSum lam p n : EReal) :=
    (h_ev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn).frequently
  exact (EReal.coe_pos.mpr hc).trans_le (le_limsup_of_frequently_le hfreq)

/-- Complete threshold characterization for `Real.logPowHarmonicSum`: for `0 < lam` and `0 < p`,
`Real.logPowHarmonicSum lam p n → 0` as `n → ∞` if and only if `1 < p`. -/
theorem tendsto_logPowHarmonicSum_zero_iff {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    Tendsto (logPowHarmonicSum lam p) atTop (𝓝 0) ↔ 1 < p := by
  constructor
  · intro htend
    by_contra hnot
    exact not_tendsto_logPowHarmonicSum_zero_of_le_one hlam hp (not_lt.mp hnot) htend
  · exact tendsto_logPowHarmonicSum_zero_of_one_lt hlam

end Real
