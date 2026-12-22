module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Gaussian `Lᵖ` Norms of Normalized Hermite Polynomials

For the standard real Gaussian measure `γ = gaussianReal 0 1`, the normalized probabilists'
Hermite polynomials `h_d(x) = H_d(x) / √(d!)` form an orthonormal family in `L²(γ)`. This module
develops the `Lᵖ(γ)` norm API for `h_d` and establishes Larsson-Cohn's asymptotic lower bound
`liminf_{d → ∞} ‖h_d‖_{L^q(γ)}^{1/d} ≥ √(q - 1)` for every `q > 1` using only elementary Hölder
duality, Gaussian integration by parts
(`TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal`), and an elementary inductive
Stirling upper bound for `d!`.

Testing `h_d` against the unit-mean exponential martingale tilt `x ↦ exp (t * x - t ^ 2 / 2)`
gives the exact generating identity `∫ H_d(x) exp (t * x - t ^ 2 / 2) dγ = t ^ d` for all `d : ℕ`
and `t : ℝ`. Applying Hölder's inequality with conjugate exponents `(q, q / (q - 1))` yields
`|t| ^ d / √(d!) * exp (-t ^ 2 / (2 * (q - 1))) ≤ ‖h_d‖_{L^q(γ)}` for every `t : ℝ`. Optimizing
at `t = √((q - 1) * d)` produces the exact non-asymptotic bound
`(q - 1) ^ (d / 2) * √(d ^ d * exp (-d) / d!) ≤ ‖h_d‖_{L^q(γ)}`, and combining with the
elementary Stirling upper bound `d! ≤ e * d * (d / e) ^ d` (`d ≥ 1`) gives
`(q - 1) ^ (d / 2) / √(e * d) ≤ ‖h_d‖_{L^q(γ)}`. Taking `d`-th roots yields the sharp `liminf`
lower bound `√(q - 1)` and, whenever an upper bound `‖h_d‖_{L^q(γ)} ≤ (q - 1) ^ (d / 2)` holds
eventually (e.g., from Nelson's hypercontractivity for `q ≥ 2`), the exact root-scale limit
`‖h_d‖_{L^q(γ)}^{1/d} → √(q - 1)`.

## Main declarations

- `ProbabilityTheory.normHermite`: normalized probabilists' Hermite polynomial
  `x ↦ Polynomial.aeval x (Polynomial.hermite d) / √(d!)`.
- `ProbabilityTheory.normHermite_def`, `ProbabilityTheory.normHermite_eq_eval_hermiteℝ`,
  `ProbabilityTheory.normHermite_zero`, `ProbabilityTheory.normHermite_one`,
  `ProbabilityTheory.normHermite_neg`, `ProbabilityTheory.continuous_normHermite`,
  `ProbabilityTheory.stronglyMeasurable_normHermite`,
  `ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal`,
  `ProbabilityTheory.integrable_abs_normHermite_rpow_gaussianReal`,
  `ProbabilityTheory.memLp_normHermite_gaussianReal`: algebraic, regularity, orthonormality, and
  `Lᵖ(γ)` integrability API for `normHermite`.
- `ProbabilityTheory.normHermiteLpNorm`: the `Lᵖ(γ)` norm
  `(∫ x, |normHermite d x| ^ p ∂gaussianReal 0 1) ^ (1 / p)`.
- `ProbabilityTheory.normHermiteLpNorm_def`, `ProbabilityTheory.normHermiteLpNorm_eq_lpNorm`,
  `ProbabilityTheory.normHermiteLpNorm_nonneg`, `ProbabilityTheory.normHermiteLpNorm_rpow`,
  `ProbabilityTheory.normHermiteLpNorm_zero_deg`, `ProbabilityTheory.normHermiteLpNorm_two_eq_one`,
  `ProbabilityTheory.normHermiteLpNorm_pos`, `ProbabilityTheory.normHermiteLpNorm_mono`: core norm
  properties and monotonicity in the exponent `p`.
- `ProbabilityTheory.integral_exp_shift_gaussianReal`: closed-form Gaussian integral of the tilted
  exponential power `x ↦ exp (r * (t * x - t ^ 2 / 2))`.
- `ProbabilityTheory.integral_hermite_mul_exp_gaussianReal`,
  `ProbabilityTheory.integral_normHermite_mul_exp_gaussianReal`: Gaussian shift-exponential
  generating identities for `Polynomial.hermite` and `normHermite`.
- `ProbabilityTheory.abs_pow_mul_exp_neg_le_normHermiteLpNorm`,
  `ProbabilityTheory.pow_mul_exp_neg_le_normHermiteLpNorm`,
  `ProbabilityTheory.rpow_mul_sqrt_le_normHermiteLpNorm`: exact Hölder lower bounds for all
  `q > 1`, `t : ℝ`, and `d : ℕ`.
- `ProbabilityTheory.factorial_le_exp_mul_pow_div_exp`: elementary Stirling upper bound
  `d! ≤ e * d * (d / e) ^ d` for `d ≥ 1`.
- `ProbabilityTheory.rpow_div_sqrt_le_normHermiteLpNorm`: explicit polynomial-factor lower bound
  `(q - 1) ^ (d / 2) / √(e * d) ≤ normHermiteLpNorm q d` for `q > 1` and `d ≥ 1`.
- `ProbabilityTheory.tendsto_rpow_div_sqrt_rpow_one_div`,
  `ProbabilityTheory.eventually_lt_normHermiteLpNorm_rpow_one_div`,
  `ProbabilityTheory.le_liminf_normHermiteLpNorm_rpow_one_div`,
  `ProbabilityTheory.tendsto_normHermiteLpNorm_rpow_one_div_of_le`: root-scale asymptotics and
  squeeze theorem establishing Larsson-Cohn's `liminf` lower bound `√(q - 1)`.
- `ProbabilityTheory.normHermiteLpNorm_two_three`, `ProbabilityTheory.normHermiteLpNorm_one_one`,
  `ProbabilityTheory.normHermiteLpNorm_one_one_lt_one`,
  `ProbabilityTheory.normHermiteLpNorm_four_one`,
  `ProbabilityTheory.one_lt_normHermiteLpNorm_four_one`,
  `ProbabilityTheory.factorial_le_exp_mul_pow_div_exp_eq_one`,
  `ProbabilityTheory.not_factorial_le_exp_mul_pow_div_exp_zero`: concrete non-vacuity and
  sharpness witnesses.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Real
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Normalized probabilists' Hermite polynomials -/

/-- The `d`-th normalized probabilists' Hermite polynomial `h_d(x) = H_d(x) / √(d!)`, normalized
to have unit `L²` norm under the standard real Gaussian distribution `gaussianReal 0 1`. -/
noncomputable def normHermite (d : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite d) / Real.sqrt (d.factorial : ℝ)

/-- Unfolding identity for `normHermite` in terms of `Polynomial.aeval`. -/
theorem normHermite_def (d : ℕ) (x : ℝ) :
    normHermite d x = Polynomial.aeval x (Polynomial.hermite d) / Real.sqrt (d.factorial : ℝ) :=
  rfl

/-- Evaluation of `normHermite` expressed via the real-cast polynomial `TauCeti.hermiteℝ`. -/
theorem normHermite_eq_eval_hermiteℝ (d : ℕ) (x : ℝ) :
    normHermite d x = (TauCeti.hermiteℝ d).eval x / Real.sqrt (d.factorial : ℝ) := by
  rw [normHermite_def, TauCeti.eval_hermiteℝ]

/-- The degree-0 normalized Hermite polynomial is identically `1`. -/
@[simp, grind =]
theorem normHermite_zero (x : ℝ) : normHermite 0 x = 1 := by
  simp [normHermite_def]

/-- The degree-1 normalized Hermite polynomial is the identity `x`. -/
@[simp, grind =]
theorem normHermite_one (x : ℝ) : normHermite 1 x = x := by
  simp [normHermite_def]

/-- Parity of the normalized Hermite polynomial: `h_d(-x) = (-1)^d h_d(x)`. -/
theorem normHermite_neg (d : ℕ) (x : ℝ) :
    normHermite d (-x) = (-1) ^ d * normHermite d x := by
  rw [normHermite_def, normHermite_def, Polynomial.hermite_aeval_neg, mul_div_assoc]

/-- Each normalized Hermite polynomial `normHermite d` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_normHermite (d : ℕ) : Continuous (normHermite d) := by
  have h : normHermite d = fun x ↦ (TauCeti.hermiteℝ d).eval x / Real.sqrt (d.factorial : ℝ) :=
    funext (normHermite_eq_eval_hermiteℝ d)
  rw [h]
  exact (TauCeti.hermiteℝ d).continuous.div_const _

/-- Each normalized Hermite polynomial `normHermite d` is strongly measurable on `ℝ`. -/
@[fun_prop]
theorem stronglyMeasurable_normHermite (d : ℕ) : StronglyMeasurable (normHermite d) :=
  (continuous_normHermite d).stronglyMeasurable

/-- Orthonormality of `normHermite` with respect to `gaussianReal 0 1`. -/
theorem integral_normHermite_mul_normHermite_gaussianReal (m n : ℕ) :
    ∫ x : ℝ, normHermite m x * normHermite n x ∂gaussianReal 0 1 = if m = n then 1 else 0 := by
  have hfacm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hcongr :
      (fun x : ℝ ↦ normHermite m x * normHermite n x) =
        fun x : ℝ ↦ (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
          (Polynomial.aeval x (Polynomial.hermite m) *
            Polynomial.aeval x (Polynomial.hermite n)) := by
    funext x; rw [normHermite_def, normHermite_def]; ring
  rw [hcongr, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with h
  · subst h
    rw [Real.mul_self_sqrt hfacm.le, inv_mul_cancel₀ hfacm.ne']
  · simp

private lemma integrable_abs_eval_rpow_gaussianReal (q : ℝ[X]) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ℝ ↦ |q.eval x| ^ p) (gaussianReal 0 1) := by
  let k : ℕ := ⌈p⌉₊
  have hpow : Integrable (fun x : ℝ ↦ (q ^ k).eval x) (gaussianReal 0 1) :=
    TauCeti.integrable_eval_of_forall_integrable_pow (TauCeti.integrable_pow_gaussianReal 0 1) _
  have hdom : Integrable (fun x : ℝ ↦ (1 : ℝ) + |(q ^ k).eval x|) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).add hpow.norm
  have hcont : Continuous (fun x : ℝ ↦ |q.eval x| ^ p) :=
    (q.continuous.abs).rpow_const fun _ ↦ Or.inr hp
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Polynomial.eval_pow, abs_pow]
  rcases le_or_gt |q.eval x| 1 with hx | hx
  · have h1 : |q.eval x| ^ p ≤ 1 :=
      (Real.rpow_le_rpow (abs_nonneg _) hx hp).trans_eq (Real.one_rpow p)
    linarith [pow_nonneg (abs_nonneg (q.eval x)) k]
  · have h2 : |q.eval x| ^ p ≤ |q.eval x| ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (Nat.le_ceil p)
    linarith

/-- For every `p ≥ 0` and degree `d`, `|normHermite d x| ^ p` is integrable under
`gaussianReal 0 1`. -/
theorem integrable_abs_normHermite_rpow_gaussianReal {p : ℝ} (hp : 0 ≤ p) (d : ℕ) :
    Integrable (fun x : ℝ ↦ |normHermite d x| ^ p) (gaussianReal 0 1) := by
  have hc : (0 : ℝ) ≤ Real.sqrt (d.factorial : ℝ) := Real.sqrt_nonneg _
  have hfun : (fun x : ℝ ↦ |normHermite d x| ^ p) =
      fun x : ℝ ↦ (Real.sqrt (d.factorial : ℝ) ^ p)⁻¹ * |(TauCeti.hermiteℝ d).eval x| ^ p := by
    funext x
    rw [normHermite_eq_eval_hermiteℝ, abs_div, abs_of_nonneg hc,
      Real.div_rpow (abs_nonneg _) hc p, div_eq_inv_mul]
  rw [hfun]
  exact (integrable_abs_eval_rpow_gaussianReal (TauCeti.hermiteℝ d) hp).const_mul _

/-- Every normalized Hermite polynomial `normHermite d` belongs to `Lᵖ(gaussianReal 0 1)` for every
finite exponent `p ≠ ⊤`. -/
theorem memLp_normHermite_gaussianReal (d : ℕ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (normHermite d) p (gaussianReal 0 1) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact memLp_zero_iff.mpr
      ⟨(stronglyMeasurable_normHermite d).aestronglyMeasurable, measure_lt_top _ _⟩
  · rw [← integrable_norm_rpow_iff (stronglyMeasurable_normHermite d).aestronglyMeasurable hp0 hp]
    simpa only [Real.norm_eq_abs] using
      integrable_abs_normHermite_rpow_gaussianReal ENNReal.toReal_nonneg d

/-! ### `Lᵖ(γ)` norms of normalized Hermite polynomials -/

/-- The `Lᵖ(γ)` norm of the `d`-th normalized probabilists' Hermite polynomial under the standard
real Gaussian measure `γ = gaussianReal 0 1`:
`normHermiteLpNorm p d = (∫ x, |normHermite d x| ^ p ∂gaussianReal 0 1) ^ (1 / p)`. -/
noncomputable def normHermiteLpNorm (p : ℝ) (d : ℕ) : ℝ :=
  (∫ x : ℝ, |normHermite d x| ^ p ∂gaussianReal 0 1) ^ (1 / p)

/-- Unfolding identity for `normHermiteLpNorm`. -/
theorem normHermiteLpNorm_def (p : ℝ) (d : ℕ) :
    normHermiteLpNorm p d = (∫ x : ℝ, |normHermite d x| ^ p ∂gaussianReal 0 1) ^ (1 / p) :=
  rfl

/-- For `p > 0`, `normHermiteLpNorm p d` coincides with Mathlib's real-valued `MeasureTheory.lpNorm`
at exponent `ENNReal.ofReal p`. -/
theorem normHermiteLpNorm_eq_lpNorm {p : ℝ} (hp : 0 < p) (d : ℕ) :
    normHermiteLpNorm p d = lpNorm (normHermite d) (ENNReal.ofReal p) (gaussianReal 0 1) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  rw [normHermiteLpNorm_def, lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top
    (stronglyMeasurable_normHermite d).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
  simp only [Real.norm_eq_abs]

/-- `normHermiteLpNorm p d` is nonnegative for all real `p` and `d : ℕ`. -/
theorem normHermiteLpNorm_nonneg (p : ℝ) (d : ℕ) : 0 ≤ normHermiteLpNorm p d :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Raising `normHermiteLpNorm p d` to the `p`-th power recovers the `p`-th absolute moment
for every `p > 0`. -/
theorem normHermiteLpNorm_rpow {p : ℝ} (hp : 0 < p) (d : ℕ) :
    normHermiteLpNorm p d ^ p = ∫ x : ℝ, |normHermite d x| ^ p ∂gaussianReal 0 1 := by
  have hint : 0 ≤ ∫ x : ℝ, |normHermite d x| ^ p ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [normHermiteLpNorm_def, ← Real.rpow_mul hint, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- At degree `0`, `normHermiteLpNorm p 0 = 1` for every real `p`. -/
@[simp, grind =]
theorem normHermiteLpNorm_zero_deg (p : ℝ) : normHermiteLpNorm p 0 = 1 := by
  simp [normHermiteLpNorm_def]

/-- Orthonormal normalization: `normHermiteLpNorm 2 d = 1` for every degree `d`. -/
@[simp, grind =]
theorem normHermiteLpNorm_two_eq_one (d : ℕ) : normHermiteLpNorm 2 d = 1 := by
  rw [normHermiteLpNorm_def]
  have hsq : (fun x : ℝ ↦ |normHermite d x| ^ (2 : ℝ)) =
      fun x : ℝ ↦ normHermite d x * normHermite d x := by
    funext x; rw [Real.rpow_two, sq_abs, sq]
  rw [hsq, integral_normHermite_mul_normHermite_gaussianReal]
  simp

/-- Every normalized Hermite polynomial has strictly positive `Lᵖ(γ)` norm for `p > 0`. -/
theorem normHermiteLpNorm_pos {p : ℝ} (hp : 0 < p) (d : ℕ) : 0 < normHermiteLpNorm p d := by
  refine lt_of_le_of_ne (normHermiteLpNorm_nonneg p d) fun hzero ↦ ?_
  have hlp : lpNorm (normHermite d) (ENNReal.ofReal p) (gaussianReal 0 1) = 0 := by
    rw [← normHermiteLpNorm_eq_lpNorm hp d, hzero.symm]
  have hmem := memLp_normHermite_gaussianReal d (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hae : normHermite d =ᵐ[gaussianReal 0 1] 0 :=
    (lpNorm_eq_zero hmem (by simp [hp])).mp hlp
  have hsq : ∫ x : ℝ, normHermite d x * normHermite d x ∂gaussianReal 0 1 = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hae.mono fun x hx ↦ by simp [hx])]
    exact integral_zero _ _
  have hone := integral_normHermite_mul_normHermite_gaussianReal d d
  simp only [↓reduceIte] at hone
  linarith

/-- Monotonicity of `normHermiteLpNorm p d` in the exponent `p` for `0 < p ≤ q`. -/
theorem normHermiteLpNorm_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (d : ℕ) :
    normHermiteLpNorm p d ≤ normHermiteLpNorm q d := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rw [normHermiteLpNorm_eq_lpNorm hp d, normHermiteLpNorm_eq_lpNorm hq d,
    ← toReal_eLpNorm, ← toReal_eLpNorm]
  have hmemq : MemLp (normHermite d) (ENNReal.ofReal q) (gaussianReal 0 1) :=
    memLp_normHermite_gaussianReal d ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono hmemq.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))

/-! ### Shifted exponential Gaussian integrals and Hermite generating identity -/

private lemma exp_shift_eq_const_mul (r t x : ℝ) :
    Real.exp (r * (t * x - t ^ 2 / 2)) = Real.exp (-(r * t ^ 2 / 2)) * Real.exp ((r * t) * x) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma integrable_exp_shift_gaussianReal (r t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (r * (t * x - t ^ 2 / 2))) (gaussianReal 0 1) := by
  simp_rw [exp_shift_eq_const_mul]
  exact (integrable_exp_mul_gaussianReal (r * t)).const_mul _

/-- Closed-form expectation of the `r`-th power of the exponential martingale tilt under the
standard Gaussian measure: `∫ exp (r * (t * x - t ^ 2 / 2)) dγ = exp (r * (r - 1) * t ^ 2 / 2)`. -/
theorem integral_exp_shift_gaussianReal (r t : ℝ) :
    ∫ x : ℝ, Real.exp (r * (t * x - t ^ 2 / 2)) ∂gaussianReal 0 1 =
      Real.exp (r * (r - 1) * t ^ 2 / 2) := by
  simp_rw [exp_shift_eq_const_mul]
  rw [integral_const_mul]
  have hmgf : ∫ x : ℝ, Real.exp ((r * t) * x) ∂gaussianReal 0 1 =
      Real.exp ((r * t) ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (r * t)
  rw [hmgf, ← Real.exp_add]
  congr 1; ring

private lemma memLp_exp_shift_gaussianReal (t : ℝ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun x : ℝ ↦ Real.exp (t * x - t ^ 2 / 2)) p (gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (t * x - t ^ 2 / 2)) := by fun_prop
  by_cases hp0 : p = 0
  · subst hp0
    exact memLp_zero_iff.mpr ⟨hcont.aestronglyMeasurable, measure_lt_top _ _⟩
  · rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable hp0 hp]
    have hfun : (fun x : ℝ ↦ ‖Real.exp (t * x - t ^ 2 / 2)‖ ^ p.toReal) =
        fun x : ℝ ↦ Real.exp (p.toReal * (t * x - t ^ 2 / 2)) := by
      funext x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
    rw [hfun]
    exact integrable_exp_shift_gaussianReal p.toReal t

private lemma integrable_aeval_mul_exp_shift (p : ℤ[X]) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Polynomial.aeval x p * Real.exp (t * x - t ^ 2 / 2))
      (gaussianReal 0 1) := by
  have heq : (fun x : ℝ ↦ Polynomial.aeval x p) =
      fun x : ℝ ↦ (p.map (Int.castRingHom ℝ)).eval x := by
    funext x
    rw [Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  have hp : MemLp (fun x : ℝ ↦ Polynomial.aeval x p) 2 (gaussianReal 0 1) := by
    rw [heq]
    exact TauCeti.memLp_eval_gaussianReal 0 1 (p.map (Int.castRingHom ℝ)) ENNReal.ofNat_ne_top
  exact hp.integrable_mul (memLp_exp_shift_gaussianReal (p := 2) t ENNReal.ofNat_ne_top)

/-- Gaussian shift-exponential generating identity for the probabilists' Hermite polynomials:
`∫ x, H_d(x) * exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1 = t ^ d`. -/
theorem integral_hermite_mul_exp_gaussianReal (d : ℕ) (t : ℝ) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite d) * Real.exp (t * x - t ^ 2 / 2)
        ∂gaussianReal 0 1 = t ^ d := by
  induction d with
  | zero =>
    simpa [Polynomial.hermite_zero] using integral_exp_shift_gaussianReal 1 t
  | succ d ih =>
    let f : ℝ → ℝ := fun x ↦
      Polynomial.aeval x (Polynomial.hermite d) * Real.exp (t * x - t ^ 2 / 2)
    have hderiv : ∀ x : ℝ, HasDerivAt f
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite d)) *
            Real.exp (t * x - t ^ 2 / 2) +
          t * (Polynomial.aeval x (Polynomial.hermite d) *
            Real.exp (t * x - t ^ 2 / 2))) x := fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ t * y - t ^ 2 / 2) t x := by
        simpa using ((hasDerivAt_id x).const_mul t).sub_const (t ^ 2 / 2)
      convert ((Polynomial.hermite d).hasDerivAt_aeval x).mul hlin.exp using 1
      ring
    have hder_eq : deriv f = fun x ↦
        Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite d)) *
            Real.exp (t * x - t ^ 2 / 2) +
          t * (Polynomial.aeval x (Polynomial.hermite d) *
            Real.exp (t * x - t ^ 2 / 2)) :=
      funext fun x ↦ (hderiv x).deriv
    have hxf : Integrable (fun x : ℝ ↦ x * f x) (gaussianReal 0 1) :=
      (integrable_aeval_mul_exp_shift (Polynomial.X * Polynomial.hermite d) t).congr
        (ae_of_all _ fun x ↦ by simp only [f, map_mul, Polynomial.aeval_X]; ring)
    have ht1 : Integrable (fun x : ℝ ↦
        Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite d)) *
          Real.exp (t * x - t ^ 2 / 2)) (gaussianReal 0 1) :=
      integrable_aeval_mul_exp_shift (Polynomial.derivative (Polynomial.hermite d)) t
    have ht2 : Integrable (fun x : ℝ ↦
        t * (Polynomial.aeval x (Polynomial.hermite d) *
          Real.exp (t * x - t ^ 2 / 2))) (gaussianReal 0 1) :=
      (integrable_aeval_mul_exp_shift (Polynomial.hermite d) t).const_mul t
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal f
      (fun x ↦ (hderiv x).differentiableAt) hxf (by rw [hder_eq]; exact ht1.add ht2)
    rw [hder_eq, integral_add ht1 ht2, integral_const_mul] at hibp
    have hstep :
        (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (d + 1)) *
            Real.exp (t * x - t ^ 2 / 2)) =
          fun x : ℝ ↦ x * f x -
            Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite d)) *
              Real.exp (t * x - t ^ 2 / 2) := by
      funext x
      rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]
      simp only [f]; ring
    rw [hstep, integral_sub hxf ht1, hibp, add_sub_cancel_left, ih, pow_succ']

/-- Normalized Gaussian shift-exponential generating identity:
`∫ x, normHermite d x * exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1 = t ^ d / √(d!)`. -/
theorem integral_normHermite_mul_exp_gaussianReal (d : ℕ) (t : ℝ) :
    ∫ x : ℝ, normHermite d x * Real.exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1 =
      t ^ d / Real.sqrt (d.factorial : ℝ) := by
  have hfun : (fun x : ℝ ↦ normHermite d x * Real.exp (t * x - t ^ 2 / 2)) =
      fun x : ℝ ↦ (Real.sqrt (d.factorial : ℝ))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite d) * Real.exp (t * x - t ^ 2 / 2)) := by
    funext x; rw [normHermite_def]; ring
  rw [hfun, integral_const_mul, integral_hermite_mul_exp_gaussianReal, inv_mul_eq_div]

/-! ### Exact Hölder lower bounds -/

/-- Exact Hölder lower bound in absolute-value form for `normHermiteLpNorm q d` tested against the
exponential tilt at any real parameter `t`: for every `q > 1` and `d : ℕ`,
`|t| ^ d / √(d!) * exp (-t ^ 2 / (2 * (q - 1))) ≤ normHermiteLpNorm q d`. -/
theorem abs_pow_mul_exp_neg_le_normHermiteLpNorm {q : ℝ} (hq : 1 < q) (t : ℝ) (d : ℕ) :
    |t| ^ d / Real.sqrt (d.factorial : ℝ) * Real.exp (-t ^ 2 / (2 * (q - 1))) ≤
      normHermiteLpNorm q d := by
  set p : ℝ := Real.conjExponent q with hp_def
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hp_pos : 0 < p := hpq.symm.pos
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have h_le_abs :
      |t| ^ d / Real.sqrt (d.factorial : ℝ) ≤
        ∫ x : ℝ, |normHermite d x| * Real.exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1 := by
    have habs : |t| ^ d / Real.sqrt (d.factorial : ℝ) =
        |∫ x : ℝ, normHermite d x * Real.exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1| := by
      rw [integral_normHermite_mul_exp_gaussianReal, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
    rw [habs]
    calc |∫ x : ℝ, normHermite d x * Real.exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1|
      _ ≤ ∫ x : ℝ, |normHermite d x * Real.exp (t * x - t ^ 2 / 2)| ∂gaussianReal 0 1 :=
        abs_integral_le_integral_abs
      _ = ∫ x : ℝ, |normHermite d x| * Real.exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1 := by
        congr 1; funext x; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun x ↦ abs_nonneg (normHermite d x))
    (ae_of_all _ fun x ↦ (Real.exp_pos (t * x - t ^ 2 / 2)).le)
    (memLp_normHermite_gaussianReal d ENNReal.ofReal_ne_top).norm
    (memLp_exp_shift_gaussianReal t ENNReal.ofReal_ne_top)
  have h_exp_norm :
      (∫ x : ℝ, Real.exp (t * x - t ^ 2 / 2) ^ p ∂gaussianReal 0 1) ^ (1 / p) =
        Real.exp (t ^ 2 / (2 * (q - 1))) := by
    have hfun : (fun x : ℝ ↦ Real.exp (t * x - t ^ 2 / 2) ^ p) =
        fun x : ℝ ↦ Real.exp (p * (t * x - t ^ 2 / 2)) := by
      funext x; rw [← Real.exp_mul, mul_comm]
    rw [hfun, integral_exp_shift_gaussianReal, ← Real.exp_mul]
    congr 1
    have hp_sub : p - 1 = (q - 1)⁻¹ := by
      rw [hp_def, Real.conjExponent]; field_simp [hq1_pos.ne']; ring
    calc p * (p - 1) * t ^ 2 / 2 * (1 / p)
      _ = (p - 1) * t ^ 2 / 2 := by field_simp [hp_pos.ne']
      _ = t ^ 2 / (2 * (q - 1)) := by rw [hp_sub]; field_simp [hq1_pos.ne']
  have hbound : |t| ^ d / Real.sqrt (d.factorial : ℝ) ≤
      normHermiteLpNorm q d * Real.exp (t ^ 2 / (2 * (q - 1))) := by
    calc |t| ^ d / Real.sqrt (d.factorial : ℝ)
      _ ≤ ∫ x : ℝ, |normHermite d x| * Real.exp (t * x - t ^ 2 / 2) ∂gaussianReal 0 1 := h_le_abs
      _ ≤ (∫ x : ℝ, |normHermite d x| ^ q ∂gaussianReal 0 1) ^ (1 / q) *
            (∫ x : ℝ, Real.exp (t * x - t ^ 2 / 2) ^ p ∂gaussianReal 0 1) ^ (1 / p) := hholder
      _ = normHermiteLpNorm q d * Real.exp (t ^ 2 / (2 * (q - 1))) := by
        rw [← normHermiteLpNorm_def, h_exp_norm]
  calc |t| ^ d / Real.sqrt (d.factorial : ℝ) * Real.exp (-t ^ 2 / (2 * (q - 1)))
    _ ≤ (normHermiteLpNorm q d * Real.exp (t ^ 2 / (2 * (q - 1)))) *
          Real.exp (-t ^ 2 / (2 * (q - 1))) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = normHermiteLpNorm q d := by
      rw [mul_assoc, ← Real.exp_add, show t ^ 2 / (2 * (q - 1)) + -t ^ 2 / (2 * (q - 1)) = 0
        by ring, Real.exp_zero, mul_one]

/-- Exact Hölder lower bound for `normHermiteLpNorm q d` tested against the exponential tilt at
any parameter `t : ℝ`: for every `q > 1` and `d : ℕ`,
`t ^ d / √(d!) * exp (-t ^ 2 / (2 * (q - 1))) ≤ normHermiteLpNorm q d`. -/
theorem pow_mul_exp_neg_le_normHermiteLpNorm {q : ℝ} (hq : 1 < q) (t : ℝ) (d : ℕ) :
    t ^ d / Real.sqrt (d.factorial : ℝ) * Real.exp (-t ^ 2 / (2 * (q - 1))) ≤
      normHermiteLpNorm q d := by
  have hle : t ^ d ≤ |t| ^ d := by rw [← abs_pow]; exact le_abs_self (t ^ d)
  calc t ^ d / Real.sqrt (d.factorial : ℝ) * Real.exp (-t ^ 2 / (2 * (q - 1)))
    _ ≤ |t| ^ d / Real.sqrt (d.factorial : ℝ) * Real.exp (-t ^ 2 / (2 * (q - 1))) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    _ ≤ normHermiteLpNorm q d := abs_pow_mul_exp_neg_le_normHermiteLpNorm hq t d

/-- Optimized Hölder lower bound obtained by setting `t = √((q - 1) * d)`:
for every `q > 1` and `d : ℕ`,
`(q - 1) ^ (d / 2) * √(d ^ d * exp (-d) / d!) ≤ normHermiteLpNorm q d`. -/
theorem rpow_mul_sqrt_le_normHermiteLpNorm {q : ℝ} (hq : 1 < q) (d : ℕ) :
    (q - 1) ^ ((d : ℝ) / 2) * Real.sqrt ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) ≤
      normHermiteLpNorm q d := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  set t : ℝ := Real.sqrt ((q - 1) * (d : ℝ)) with ht_def
  have h := pow_mul_exp_neg_le_normHermiteLpNorm hq t d
  have hsq : t ^ 2 = (q - 1) * (d : ℝ) :=
    Real.sq_sqrt (mul_nonneg hq1_pos.le (Nat.cast_nonneg d))
  have hexp_eq : Real.exp (-t ^ 2 / (2 * (q - 1))) = Real.sqrt (Real.exp (-(d : ℝ))) := by
    have harg : -t ^ 2 / (2 * (q - 1)) = -(d : ℝ) / 2 := by rw [hsq]; field_simp [hq1_pos.ne']
    rw [harg, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hpow_eq : t ^ d = (q - 1) ^ ((d : ℝ) / 2) * Real.sqrt ((d : ℝ) ^ d) := by
    rw [ht_def, Real.sqrt_mul hq1_pos.le, mul_pow]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq1_pos.le]; congr 1; ring
    · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_mul (Nat.cast_nonneg d), mul_comm]
  have hsqrt_prod :
      Real.sqrt ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) =
        Real.sqrt ((d : ℝ) ^ d) * Real.sqrt (Real.exp (-(d : ℝ))) /
          Real.sqrt (d.factorial : ℝ) := by
    rw [Real.sqrt_div (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (Real.exp_pos _).le),
      Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg d) _)]
  have hlhs :
      t ^ d / Real.sqrt (d.factorial : ℝ) * Real.exp (-t ^ 2 / (2 * (q - 1))) =
        (q - 1) ^ ((d : ℝ) / 2) *
          Real.sqrt ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) := by
    rw [hpow_eq, hexp_eq, hsqrt_prod]; ring
  rwa [hlhs] at h

/-! ### Elementary Stirling upper bound and explicit polynomial-factor lower bound -/

/-- Elementary Stirling upper bound: for every integer `d ≥ 1`,
`d! ≤ e * d * (d / e) ^ d`. -/
theorem factorial_le_exp_mul_pow_div_exp {d : ℕ} (hd : 1 ≤ d) :
    (d.factorial : ℝ) ≤ Real.exp 1 * (d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep_base : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
      have h := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
      have heq : -(1 / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      rwa [heq] at h
    have hstep_pow : ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) ≤ (Real.exp 1)⁻¹ := by
      calc ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1)
        _ ≤ Real.exp (-(1 / ((k : ℝ) + 1))) ^ (k + 1) :=
          pow_le_pow_left₀ (div_nonneg hk_pos.le hk1_pos.le) hstep_base (k + 1)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-(1 / ((k : ℝ) + 1)))) := by rw [← exp_natCast_mul]
        _ = Real.exp (-1) := by congr 1; push_cast; field_simp [hk1_pos.ne']
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have he_le : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
      have hinv := inv_anti₀ (pow_pos (div_pos hk_pos hk1_pos) (k + 1)) hstep_pow
      rw [inv_inv, ← inv_pow, inv_div] at hinv
      exact hinv
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hrhs_eq :
        Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) =
          (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) *
            (((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by
      rw [div_pow, div_pow, div_pow, pow_succ (Real.exp 1), pow_succ (k : ℝ)]
      field_simp [he_pos.ne', hk_pos.ne']
    push_cast
    rw [hfac]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
      _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = Real.exp 1 * (((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by ring
      _ ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) *
            (((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_right he_le (by positivity)
      _ = Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := hrhs_eq.symm

/-- Explicit polynomial-factor lower bound on `normHermiteLpNorm q d`:
for every `q > 1` and `d ≥ 1`,
`(q - 1) ^ (d / 2) / √(e * d) ≤ normHermiteLpNorm q d`. -/
theorem rpow_div_sqrt_le_normHermiteLpNorm {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 1 ≤ d) :
    (q - 1) ^ ((d : ℝ) / 2) / Real.sqrt (Real.exp 1 * (d : ℝ)) ≤ normHermiteLpNorm q d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
  have hpow_eq : (d : ℝ) ^ d * Real.exp (-(d : ℝ)) = ((d : ℝ) / Real.exp 1) ^ d := by
    rw [div_pow, div_eq_mul_inv, ← inv_pow, ← Real.exp_neg, ← exp_natCast_mul]
    simp
  have hratio :
      1 / (Real.exp 1 * (d : ℝ)) ≤ (d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ) := by
    rw [hpow_eq, div_le_div_iff₀ (mul_pos he_pos hd_pos) hfac_pos, one_mul]
    linarith [factorial_le_exp_mul_pow_div_exp hd]
  have hsqrt_le :
      1 / Real.sqrt (Real.exp 1 * (d : ℝ)) ≤
        Real.sqrt ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) := by
    calc 1 / Real.sqrt (Real.exp 1 * (d : ℝ))
      _ = Real.sqrt (1 / (Real.exp 1 * (d : ℝ))) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) :=
        Real.sqrt_le_sqrt hratio
  calc (q - 1) ^ ((d : ℝ) / 2) / Real.sqrt (Real.exp 1 * (d : ℝ))
    _ = (q - 1) ^ ((d : ℝ) / 2) * (1 / Real.sqrt (Real.exp 1 * (d : ℝ))) := by ring
    _ ≤ (q - 1) ^ ((d : ℝ) / 2) *
          Real.sqrt ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg (sub_pos.mpr hq).le _)
    _ ≤ normHermiteLpNorm q d := rpow_mul_sqrt_le_normHermiteLpNorm hq d

/-! ### Root-scale asymptotics and Larsson-Cohn lower bound -/

/-- The `d`-th root of the explicit lower bound `(q - 1) ^ (d / 2) / √(e * d)` converges to
`√(q - 1)` as `d → ∞`, for every `q > 1`. -/
theorem tendsto_rpow_div_sqrt_rpow_one_div {q : ℝ} (hq : 1 < q) :
    Tendsto
      (fun d : ℕ ↦ ((q - 1) ^ ((d : ℝ) / 2) / Real.sqrt (Real.exp 1 * (d : ℝ))) ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt (q - 1))) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hlog : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (2 * (d : ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 2 0 1 two_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, pow_one, add_zero] using h
  have hinv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (2 * (d : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun d : ℕ ↦ (2 * (d : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    simpa only [one_div] using h
  have harg : Tendsto (fun d : ℕ ↦ (1 + Real.log (d : ℝ)) / (2 * (d : ℝ))) atTop (𝓝 0) := by
    have hsum := hinv.add hlog
    rw [add_zero] at hsum
    exact hsum.congr fun d ↦ by ring
  have hden :
      Tendsto (fun d : ℕ ↦ Real.exp ((1 + Real.log (d : ℝ)) / (2 * (d : ℝ)))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp harg
    rw [Real.exp_zero] at h
    exact h
  have hquot :
      Tendsto (fun d : ℕ ↦ Real.sqrt (q - 1) / Real.exp ((1 + Real.log (d : ℝ)) / (2 * (d : ℝ))))
        atTop (𝓝 (Real.sqrt (q - 1))) := by
    have h : Tendsto (fun d : ℕ ↦ Real.sqrt (q - 1) /
        Real.exp ((1 + Real.log (d : ℝ)) / (2 * (d : ℝ)))) atTop (𝓝 (Real.sqrt (q - 1) / 1)) :=
      tendsto_const_nhds.div hden one_ne_zero
    rwa [div_one] at h
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hnum_eq : ((q - 1) ^ ((d : ℝ) / 2)) ^ (1 / (d : ℝ)) = Real.sqrt (q - 1) := by
    rw [← Real.rpow_mul hq1_pos.le, Real.sqrt_eq_rpow]
    congr 1; field_simp [hd_pos.ne']
  have hden_eq :
      (Real.sqrt (Real.exp 1 * (d : ℝ))) ^ (1 / (d : ℝ)) =
        Real.exp ((1 + Real.log (d : ℝ)) / (2 * (d : ℝ))) := by
    have hprod_pos : 0 < Real.exp 1 * (d : ℝ) := mul_pos he_pos hd_pos
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hprod_pos.le, Real.rpow_def_of_pos hprod_pos,
      Real.log_mul he_pos.ne' hd_pos.ne', Real.log_exp]
    congr 1; ring
  rw [Real.div_rpow (Real.rpow_nonneg hq1_pos.le _) (Real.sqrt_nonneg _) _, hnum_eq, hden_eq]

/-- Larsson-Cohn's asymptotic lower bound (eventual threshold form): for every `q > 1` and
`c < √(q - 1)`, eventually `c < normHermiteLpNorm q d ^ (1 / d)`. -/
theorem eventually_lt_normHermiteLpNorm_rpow_one_div {q c : ℝ} (hq : 1 < q)
    (hc : c < Real.sqrt (q - 1)) :
    ∀ᶠ d : ℕ in atTop, c < normHermiteLpNorm q d ^ (1 / (d : ℝ)) := by
  have h_ev := (tendsto_rpow_div_sqrt_rpow_one_div hq).eventually (Ioi_mem_nhds hc)
  filter_upwards [h_ev, eventually_ge_atTop 1] with d hdc hd
  have hbase_nonneg :
      0 ≤ (q - 1) ^ ((d : ℝ) / 2) / Real.sqrt (Real.exp 1 * (d : ℝ)) :=
    div_nonneg (Real.rpow_nonneg (sub_pos.mpr hq).le _) (Real.sqrt_nonneg _)
  exact lt_of_lt_of_le hdc
    (Real.rpow_le_rpow hbase_nonneg (rpow_div_sqrt_le_normHermiteLpNorm hq hd) (by positivity))

/-- Guarded `Filter.liminf` formulation of Larsson-Cohn's lower bound: whenever
`d ↦ normHermiteLpNorm q d ^ (1 / d)` is eventually bounded above, its `liminf` is at least
`√(q - 1)`. -/
theorem le_liminf_normHermiteLpNorm_rpow_one_div {q : ℝ} (hq : 1 < q)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun d : ℕ ↦ normHermiteLpNorm q d ^ (1 / (d : ℝ)))) :
    Real.sqrt (q - 1) ≤ liminf (fun d : ℕ ↦ normHermiteLpNorm q d ^ (1 / (d : ℝ))) atTop := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hc : Real.sqrt (q - 1) - ε / 2 < Real.sqrt (q - 1) := by linarith
  have hle : Real.sqrt (q - 1) - ε / 2 ≤
      liminf (fun d : ℕ ↦ normHermiteLpNorm q d ^ (1 / (d : ℝ))) atTop := by
    refine le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
    filter_upwards [eventually_lt_normHermiteLpNorm_rpow_one_div hq hc] with d hd using hd.le
  linarith

/-- Squeeze theorem for the root-scale limit: for `q > 1`, if eventually
`normHermiteLpNorm q d ≤ (q - 1) ^ (d / 2)` (e.g., by Gaussian hypercontractivity when `q ≥ 2`),
then `normHermiteLpNorm q d ^ (1 / d) → √(q - 1)` as `d → ∞`. -/
theorem tendsto_normHermiteLpNorm_rpow_one_div_of_le {q : ℝ} (hq : 1 < q)
    (hle : ∀ᶠ d : ℕ in atTop, normHermiteLpNorm q d ≤ (q - 1) ^ ((d : ℝ) / 2)) :
    Tendsto (fun d : ℕ ↦ normHermiteLpNorm q d ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt (q - 1))) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_rpow_div_sqrt_rpow_one_div hq)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hbase_nonneg :
        0 ≤ (q - 1) ^ ((d : ℝ) / 2) / Real.sqrt (Real.exp 1 * (d : ℝ)) :=
      div_nonneg (Real.rpow_nonneg hq1_pos.le _) (Real.sqrt_nonneg _)
    exact Real.rpow_le_rpow hbase_nonneg (rpow_div_sqrt_le_normHermiteLpNorm hq hd) (by positivity)
  · filter_upwards [hle, eventually_ge_atTop 1] with d hd_le hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    calc normHermiteLpNorm q d ^ (1 / (d : ℝ))
      _ ≤ ((q - 1) ^ ((d : ℝ) / 2)) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (normHermiteLpNorm_nonneg q d) hd_le (by positivity)
      _ = Real.sqrt (q - 1) := by
        rw [← Real.rpow_mul hq1_pos.le, Real.sqrt_eq_rpow]
        congr 1; field_simp [hd_pos.ne']

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Concrete `L²` normalization witness at degree `3`: `‖h_3‖_{L²(γ)} = 1`. -/
theorem normHermiteLpNorm_two_three : normHermiteLpNorm 2 3 = 1 :=
  normHermiteLpNorm_two_eq_one 3

/-- Exact `L¹(γ)` norm at degree `1`: `‖h_1‖_{L¹(γ)} = √(2 / π)`. -/
theorem normHermiteLpNorm_one_one : normHermiteLpNorm 1 1 = Real.sqrt (2 / Real.pi) := by
  rw [normHermiteLpNorm_def, div_one, Real.rpow_one]
  have hfun : (fun x : ℝ ↦ |normHermite 1 x| ^ (1 : ℝ)) = fun x : ℝ ↦ |x| := by funext x; simp
  rw [hfun]
  simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- Strict contraction witness below `p = 2`: `‖h_1‖_{L¹(γ)} < 1`, showing `normHermiteLpNorm` is
not identically `1` for `p < 2`. -/
theorem normHermiteLpNorm_one_one_lt_one : normHermiteLpNorm 1 1 < 1 := by
  rw [normHermiteLpNorm_one_one, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- Exact `L⁴(γ)` norm at degree `1`: `‖h_1‖_{L⁴(γ)} = 3 ^ (1 / 4)` since `∫ x ^ 4 dγ = 3`. -/
theorem normHermiteLpNorm_four_one : normHermiteLpNorm 4 1 = (3 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [normHermiteLpNorm_def]
  have hfun : (fun x : ℝ ↦ |normHermite 1 x| ^ (4 : ℝ)) = fun x : ℝ ↦ (x - 0) ^ 4 := by
    funext x
    rw [normHermite_one, sub_zero, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
    ring
  rw [hfun]
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  simp only [NNReal.coe_one, one_pow, mul_one] at h4
  rw [h4]

/-- Strict expansion witness above `p = 2`: `1 < ‖h_1‖_{L⁴(γ)}`, showing `normHermiteLpNorm` grows
strictly past `1` for `p > 2`. -/
theorem one_lt_normHermiteLpNorm_four_one : 1 < normHermiteLpNorm 4 1 := by
  rw [normHermiteLpNorm_four_one]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- Equality witness for `factorial_le_exp_mul_pow_div_exp` at the base case `d = 1`. -/
theorem factorial_le_exp_mul_pow_div_exp_eq_one :
    ((1 : ℕ).factorial : ℝ) = Real.exp 1 * (1 : ℝ) * ((1 : ℝ) / Real.exp 1) ^ 1 := by
  simp

/-- Sharpness witness for `factorial_le_exp_mul_pow_div_exp`: the hypothesis `1 ≤ d` cannot be
dropped, as the bound fails at `d = 0`. -/
theorem not_factorial_le_exp_mul_pow_div_exp_zero :
    ¬ ((0 : ℕ).factorial : ℝ) ≤ Real.exp 1 * (0 : ℝ) * ((0 : ℝ) / Real.exp 1) ^ 0 := by
  norm_num

end ProbabilityTheory
