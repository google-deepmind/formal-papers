module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Function Antiderivatives, Tilted Gaussian Integrals, and Symmetric Error Ratios

This module develops closed-form interval and improper real integrals of tilted Gaussians, an
explicit antiderivative for the real error function `TauCeti.Real.erf`, and sharp bounds and
asymptotic limits for the symmetric error-function ratio
$\mathrm{symmetricErfRatio}(u, v) = (\mathrm{erf}(u + v) + \mathrm{erf}(u - v)) /
(2\,\mathrm{erf}(u))$.

## Main declarations

* `Real.erfPrimitive`, `Real.erfPrimitive_def`, `Real.hasDerivAt_erfPrimitive`,
  `Real.integral_erf`: closed-form antiderivative $u\,\mathrm{erf}(u) + \pi^{-1/2} e^{-u^2}$ and
  fundamental-theorem-of-calculus evaluation $\int_a^b \mathrm{erf}(u)\,du$.
* `Real.integral_Icc_exp_linear_sub_sq`: symmetric interval integral
  $\int_{-L}^{L} e^{a x - c x^2}\,dx$ ($c > 0$, $L \ge 0$) in terms of `TauCeti.Real.erf`.
* `Real.integrable_exp_linear_sub_sq`, `Real.integral_exp_linear_sub_sq`: global integrability and
  value $\sqrt{\pi / c}\,e^{a^2 / (4 c)}$ of $\int_{\mathbb{R}} e^{a x - c x^2}\,dx$ ($c > 0$).
* `Real.symmetricErfRatio`, `Real.symmetricErfRatio_def`, `Real.symmetricErfRatio_neg_right`,
  `Real.symmetricErfRatio_zero_right`, `Real.symmetricErfRatio_pos`,
  `Real.symmetricErfRatio_le_one`, `Real.symmetricErfRatio_lt_one_of_ne`,
  `Real.tendsto_symmetricErfRatio_atTop_left`, `Real.tendsto_symmetricErfRatio_atTop_right`,
  `Real.tendsto_symmetricErfRatio_nhds_zero_right`: positivity, global upper bound by $1$, strict
  contraction off $v = 0$, and asymptotic limits.
* `Real.symmetricErfRatio_one_zero`, `Real.symmetricErfRatio_one_one_lt_one`,
  `Real.integral_erf_zero_one`: concrete non-tautology and evaluation witnesses.

## References

* Matteo Colangeli, Antonio Di Francesco, Lamberto Rondoni, *Finite reservoirs and
  irreversibility corrections to Hamiltonian systems statistics*, arXiv:2305.14922 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

open TauCeti.Real

/-! ### 1. Antiderivative of `TauCeti.Real.erf` -/

/-- Closed-form antiderivative `u * erf u + (1 / √π) * exp (-u ^ 2)` of `TauCeti.Real.erf`. -/
def erfPrimitive (u : ℝ) : ℝ :=
  u * erf u + (1 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))

/-- Defining equation for `Real.erfPrimitive`. -/
theorem erfPrimitive_def (u : ℝ) :
    erfPrimitive u = u * erf u + (1 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) := by rfl

/-- Pointwise derivative of `Real.erfPrimitive`: `(d/du) erfPrimitive u = erf u`. -/
theorem hasDerivAt_erfPrimitive (u : ℝ) : HasDerivAt erfPrimitive (erf u) u := by
  have h1 : HasDerivAt (fun t ↦ t * erf t)
      (1 * erf u + u * (2 / Real.sqrt Real.pi * Real.exp (-u ^ 2))) u :=
    (hasDerivAt_id u).mul (hasDerivAt_erf u)
  have h2 : HasDerivAt (fun t ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(t ^ 2)))
      ((1 / Real.sqrt Real.pi) * (Real.exp (-(u ^ 2)) * (-(2 * u)))) u := by
    have hpow : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).fun_neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (Real.exp (-(u ^ 2)) * (-(2 * u))) u :=
      HasDerivAt.exp hpow
    exact HasDerivAt.const_mul (1 / Real.sqrt Real.pi) hexp
  refine (h1.add h2).congr_deriv ?_
  ring

/-- Fundamental Theorem of Calculus evaluation of `∫ u in a..b, erf u`. -/
theorem integral_erf (a b : ℝ) :
    ∫ u in a..b, erf u = erfPrimitive b - erfPrimitive a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_erfPrimitive u) (continuous_erf.intervalIntegrable a b)

/-! ### 2. Tilted Gaussian Integrals on Symmetric Intervals and `ℝ` -/

private lemma integral_Icc_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ x in a..b, Real.exp (-c * x ^ 2) =
      Real.sqrt Real.pi / (2 * Real.sqrt c) *
        (erf (Real.sqrt c * b) - erf (Real.sqrt c * a)) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsub : (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) =
      fun x : ℝ ↦ Real.exp (-(Real.sqrt c * x) ^ 2) := by
    ext x; rw [mul_pow, Real.sq_sqrt hc.le, neg_mul]
  rw [hsub, intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-u ^ 2)) hsc.ne']
  have hsplit : ∫ u in (Real.sqrt c * a)..(Real.sqrt c * b), Real.exp (-u ^ 2) =
      (∫ u in (0 : ℝ)..(Real.sqrt c * b), Real.exp (-u ^ 2)) -
        ∫ u in (0 : ℝ)..(Real.sqrt c * a), Real.exp (-u ^ 2) :=
    (intervalIntegral.integral_interval_sub_left
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2)).intervalIntegrable _ _)).symm
  have herf : ∀ z : ℝ, ∫ u in (0 : ℝ)..z, Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 * erf z :=
    fun z ↦ by rw [erf_def]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hsplit, herf, herf, smul_eq_mul]
  field_simp [hsc.ne']

/-- Exact symmetric interval integral of a tilted Gaussian: for `0 < c` and any `a, L : ℝ`,
`∫ x in (-L)..L, exp (a * x - c * x ^ 2) = (√(π / c) / 2) * exp (a ^ 2 / (4 * c)) *`
`(erf (√c * L + a / (2 * √c)) + erf (√c * L - a / (2 * √c)))`. -/
theorem integral_Icc_exp_linear_sub_sq {c : ℝ} (hc : 0 < c) (a L : ℝ) :
    ∫ x in (-L)..L, Real.exp (a * x - c * x ^ 2) =
      Real.sqrt (Real.pi / c) / 2 * Real.exp (a ^ 2 / (4 * c)) *
        (erf (Real.sqrt c * L + a / (2 * Real.sqrt c)) +
          erf (Real.sqrt c * L - a / (2 * Real.sqrt c))) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hc_ne : c ≠ 0 := hc.ne'
  set shift : ℝ := a / (2 * c)
  have hcomp : ∀ x : ℝ, a * x - c * x ^ 2 = a ^ 2 / (4 * c) + (-c * (x - shift) ^ 2) := fun x ↦ by
    dsimp [shift]; field_simp; ring
  have hrew : (fun x : ℝ ↦ Real.exp (a * x - c * x ^ 2)) =
      fun x : ℝ ↦ Real.exp (a ^ 2 / (4 * c)) * Real.exp (-c * (x - shift) ^ 2) := by
    ext x; rw [hcomp x, Real.exp_add]
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) shift,
    integral_Icc_exp_neg_mul_sq hc (-L - shift) (L - shift)]
  have harg1 : Real.sqrt c * (L - shift) = Real.sqrt c * L - a / (2 * Real.sqrt c) := by
    dsimp [shift]
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    rw [mul_sub, show Real.sqrt c * (a / (2 * c)) = a / (2 * Real.sqrt c) by
      calc Real.sqrt c * (a / (2 * c))
          = Real.sqrt c * (a / (2 * (Real.sqrt c * Real.sqrt c))) := by rw [hsq]
        _ = a / (2 * Real.sqrt c) := by field_simp [hsc.ne']]
  have harg2 : Real.sqrt c * (-L - shift) = -(Real.sqrt c * L + a / (2 * Real.sqrt c)) := by
    dsimp [shift]
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    rw [mul_sub, mul_neg, show Real.sqrt c * (a / (2 * c)) = a / (2 * Real.sqrt c) by
      calc Real.sqrt c * (a / (2 * c))
          = Real.sqrt c * (a / (2 * (Real.sqrt c * Real.sqrt c))) := by rw [hsq]
        _ = a / (2 * Real.sqrt c) := by field_simp [hsc.ne']]
    ring
  rw [harg1, harg2, erf_neg, sub_neg_eq_add, add_comm (erf (Real.sqrt c * L - _)),
    Real.sqrt_div Real.pi_pos.le]
  ring

/-- Global Lebesgue integrability of `x ↦ exp (a * x - c * x ^ 2)` for `0 < c`. -/
theorem integrable_exp_linear_sub_sq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x - c * x ^ 2)) := by
  set shift : ℝ := a / (2 * c)
  have hc_ne : c ≠ 0 := hc.ne'
  have hcomp : (fun x : ℝ ↦ Real.exp (a * x - c * x ^ 2)) =
      fun x : ℝ ↦ Real.exp (a ^ 2 / (4 * c)) * Real.exp (-c * (x - shift) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    dsimp [shift]; field_simp; ring
  rw [hcomp]
  exact ((integrable_exp_neg_mul_sq hc).comp_sub_right shift).const_mul _

/-- Global Lebesgue integral of a tilted Gaussian on `ℝ`: for `0 < c`,
`∫ x : ℝ, exp (a * x - c * x ^ 2) = √(π / c) * exp (a ^ 2 / (4 * c))`. -/
theorem integral_exp_linear_sub_sq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x : ℝ, Real.exp (a * x - c * x ^ 2) =
      Real.sqrt (Real.pi / c) * Real.exp (a ^ 2 / (4 * c)) := by
  set shift : ℝ := a / (2 * c)
  have hc_ne : c ≠ 0 := hc.ne'
  have hcomp : (fun x : ℝ ↦ Real.exp (a * x - c * x ^ 2)) =
      fun x : ℝ ↦ Real.exp (a ^ 2 / (4 * c)) * Real.exp (-c * (x - shift) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    dsimp [shift]; field_simp; ring
  rw [hcomp, integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-c * y ^ 2)),
    integral_gaussian c, mul_comm]

/-! ### 3. Symmetric Error-Function Ratio and Sharp Contraction Bounds -/

/-- The normalized symmetric error-function ratio
`(erf (u + v) + erf (u - v)) / (2 * erf u)`. -/
def symmetricErfRatio (u v : ℝ) : ℝ :=
  (erf (u + v) + erf (u - v)) / (2 * erf u)

/-- Defining formula for `Real.symmetricErfRatio`. -/
theorem symmetricErfRatio_def (u v : ℝ) :
    symmetricErfRatio u v = (erf (u + v) + erf (u - v)) / (2 * erf u) := by rfl

/-- Even symmetry in the shift argument `v`: `symmetricErfRatio u (-v) = symmetricErfRatio u v`. -/
@[simp]
theorem symmetricErfRatio_neg_right (u v : ℝ) :
    symmetricErfRatio u (-v) = symmetricErfRatio u v := by
  rw [symmetricErfRatio_def, symmetricErfRatio_def, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

/-- Zero-shift evaluation: for `0 < u`, `symmetricErfRatio u 0 = 1`. -/
@[simp]
theorem symmetricErfRatio_zero_right {u : ℝ} (hu : 0 < u) :
    symmetricErfRatio u 0 = 1 := by
  have herf : erf u ≠ 0 := (erf_pos hu).ne'
  rw [symmetricErfRatio_def, add_zero, sub_zero, ← two_mul, div_self (mul_ne_zero two_ne_zero herf)]

/-- Strict positivity of `Real.symmetricErfRatio` for all `0 < u` and arbitrary `v : ℝ`. -/
theorem symmetricErfRatio_pos {u : ℝ} (hu : 0 < u) (v : ℝ) :
    0 < symmetricErfRatio u v := by
  have hnum : 0 < erf (u + v) + erf (u - v) := by
    have hlt : v - u < u + v := by linarith
    have hmono := strictMono_erf hlt
    rw [show v - u = -(u - v) by ring, erf_neg] at hmono
    linarith
  have hden : 0 < 2 * erf u := mul_pos two_pos (erf_pos hu)
  rw [symmetricErfRatio_def]
  exact div_pos hnum hden

private lemma symmetricErfRatio_num_deriv (u t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ erf (u + s) + erf (u - s))
      (2 / Real.sqrt Real.pi * (Real.exp (-(u + t) ^ 2) - Real.exp (-(u - t) ^ 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ erf (u + s))
      (2 / Real.sqrt Real.pi * Real.exp (-(u + t) ^ 2) * 1) t :=
    (hasDerivAt_erf (u + t)).comp t ((hasDerivAt_id t).const_add u)
  have h2 : HasDerivAt (fun s : ℝ ↦ erf (u - s))
      (2 / Real.sqrt Real.pi * Real.exp (-(u - t) ^ 2) * (-1)) t :=
    (hasDerivAt_erf (u - t)).comp t ((hasDerivAt_id t).const_sub u)
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma symmetricErfRatio_num_strictAntiOn {u : ℝ} (hu : 0 < u) :
    StrictAntiOn (fun s : ℝ ↦ erf (u + s) + erf (u - s)) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact ((continuous_erf.comp (continuous_const.add continuous_id)).add
      (continuous_erf.comp (continuous_const.sub continuous_id))).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    rw [(symmetricErfRatio_num_deriv u t).deriv]
    have hlt : (u - t) ^ 2 < (u + t) ^ 2 := by nlinarith
    have hexp : Real.exp (-(u + t) ^ 2) < Real.exp (-(u - t) ^ 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hpi : 0 < 2 / Real.sqrt Real.pi := by positivity
    nlinarith

/-- Global upper bound `symmetricErfRatio u v ≤ 1` for all `0 < u` and every `v : ℝ`. -/
theorem symmetricErfRatio_le_one {u : ℝ} (hu : 0 < u) (v : ℝ) :
    symmetricErfRatio u v ≤ 1 := by
  have hpos : ∀ {w : ℝ}, 0 ≤ w → symmetricErfRatio u w ≤ 1 := by
    intro w hw
    rcases hw.eq_or_lt with rfl | hw_pos
    · exact (symmetricErfRatio_zero_right hu).le
    have hanti := (symmetricErfRatio_num_strictAntiOn hu).antitoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw_pos.le) hw_pos.le
    have hden : 0 < 2 * erf u := mul_pos two_pos (erf_pos hu)
    rw [symmetricErfRatio_def, div_le_one hden]
    calc erf (u + w) + erf (u - w) ≤ erf (u + 0) + erf (u - 0) := hanti
      _ = 2 * erf u := by ring_nf
  by_cases hv : 0 ≤ v
  · exact hpos hv
  · rw [← symmetricErfRatio_neg_right]
    exact hpos (by linarith)

/-- Strict contraction `symmetricErfRatio u v < 1` whenever `0 < u` and `v ≠ 0`. -/
theorem symmetricErfRatio_lt_one_of_ne {u v : ℝ} (hu : 0 < u) (hv : v ≠ 0) :
    symmetricErfRatio u v < 1 := by
  have hpos : ∀ {w : ℝ}, 0 < w → symmetricErfRatio u w < 1 := by
    intro w hw_pos
    have hanti := symmetricErfRatio_num_strictAntiOn hu
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw_pos.le) hw_pos
    have hden : 0 < 2 * erf u := mul_pos two_pos (erf_pos hu)
    rw [symmetricErfRatio_def, div_lt_one hden]
    calc erf (u + w) + erf (u - w) < erf (u + 0) + erf (u - 0) := hanti
      _ = 2 * erf u := by ring_nf
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · rw [← symmetricErfRatio_neg_right]
    exact hpos (neg_pos.mpr hv_neg)
  · exact absurd rfl hv
  · exact hpos hv_pos

/-- Large-cutoff recovery: for fixed `v : ℝ`, `symmetricErfRatio u v → 1` as `u → +∞`. -/
theorem tendsto_symmetricErfRatio_atTop_left (v : ℝ) :
    Tendsto (fun u : ℝ ↦ symmetricErfRatio u v) atTop (𝓝 1) := by
  have hp : Tendsto (fun u : ℝ ↦ erf (u + v)) atTop (𝓝 1) :=
    tendsto_erf_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hm : Tendsto (fun u : ℝ ↦ erf (u - v)) atTop (𝓝 1) :=
    tendsto_erf_atTop.comp (by
      simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -v)))
  have hden : Tendsto (fun u : ℝ ↦ 2 * erf u) atTop (𝓝 2) := by
    simpa using tendsto_erf_atTop.const_mul 2
  have h : Tendsto (fun u : ℝ ↦ (erf (u + v) + erf (u - v)) / (2 * erf u))
      atTop (𝓝 ((1 + 1) / 2)) := (hp.add hm).div hden two_ne_zero
  norm_num at h
  simpa [symmetricErfRatio_def] using h

/-- Large-shift decay: for fixed `0 < u`, `symmetricErfRatio u v → 0` as `v → +∞`. -/
theorem tendsto_symmetricErfRatio_atTop_right {u : ℝ} (_hu : 0 < u) :
    Tendsto (fun v : ℝ ↦ symmetricErfRatio u v) atTop (𝓝 0) := by
  have hp : Tendsto (fun v : ℝ ↦ erf (u + v)) atTop (𝓝 1) :=
    tendsto_erf_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hm : Tendsto (fun v : ℝ ↦ erf (u - v)) atTop (𝓝 (-1)) :=
    tendsto_erf_atBot.comp (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)
  have hnum : Tendsto (fun v : ℝ ↦ erf (u + v) + erf (u - v)) atTop (𝓝 0) := by
    simpa using hp.add hm
  have h := hnum.div_const (2 * erf u)
  simpa [symmetricErfRatio_def] using h

/-- Small-shift limit: for fixed `0 < u`, `symmetricErfRatio u v → 1` as `v → 0`. -/
theorem tendsto_symmetricErfRatio_nhds_zero_right {u : ℝ} (hu : 0 < u) :
    Tendsto (fun v : ℝ ↦ symmetricErfRatio u v) (𝓝 0) (𝓝 1) := by
  have hcont : Continuous fun v : ℝ ↦ symmetricErfRatio u v :=
    ((continuous_erf.comp (continuous_const.add continuous_id)).add
      (continuous_erf.comp (continuous_const.sub continuous_id))).div_const _
  simpa [symmetricErfRatio_zero_right hu] using hcont.tendsto 0

/-! ### 4. Concrete Evaluation and Non-Tautology Witnesses -/

/-- Evaluation witness at `u = 1, v = 0`: `symmetricErfRatio 1 0 = 1`. -/
theorem symmetricErfRatio_one_zero : symmetricErfRatio 1 0 = 1 :=
  symmetricErfRatio_zero_right one_pos

/-- Strict contraction witness at `u = 1, v = 1`: `symmetricErfRatio 1 1 < 1`. -/
theorem symmetricErfRatio_one_one_lt_one : symmetricErfRatio 1 1 < 1 :=
  symmetricErfRatio_lt_one_of_ne one_pos one_ne_zero

/-- Concrete evaluation witness: `∫ u in 0..1, erf u = erf 1 + (exp (-1) - 1) / √π`. -/
theorem integral_erf_zero_one :
    ∫ u in (0 : ℝ)..1, erf u = erf 1 + (Real.exp (-1) - 1) / Real.sqrt Real.pi := by
  rw [integral_erf, erfPrimitive_def, erfPrimitive_def]
  simp only [one_mul, one_pow, zero_mul, erf_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero,
    zero_add]
  ring

end Real

end
