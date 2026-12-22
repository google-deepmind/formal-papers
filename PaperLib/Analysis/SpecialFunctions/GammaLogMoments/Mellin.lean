module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ZetaValues

/-!
# Logarithmic Moments of the Gamma Function and Apéry Constant Bounds

This module establishes the Lebesgue integrability and Mellin differentiation under the integral
sign for the logarithmic-power Gamma kernels $t^{s - 1} (\log t)^m e^{-t}$ on $(0, \infty)$,
identifies the $m$-th derivative $\Gamma^{(m)}(s)$ with the $m$-th logarithmic moment of the
Gamma integrand for all $s > 0$ and $m \in \mathbb{N}$, evaluates the exact closed forms at $s = 1$
and $s = 2$ for orders $0 \le m \le 3$ in terms of $\gamma$, $\pi^2$, and $\zeta(3)$, and derives
tight rational bounds for Apéry's constant $\zeta(3)$.

## Main declarations

- `Real.integrableOn_rpow_mul_log_pow_exp_neg_Ioi`: Lebesgue integrability of
  $t \mapsto t^{s - 1} (\log t)^m e^{-t}$ on $(0, \infty)$ for all $m \in \mathbb{N}$ and $s > 0$.
- `Real.hasDerivAt_integral_rpow_log_pow_exp_neg`: Mellin differentiation under the integral sign
  with respect to $s > 0$.
- `Real.mellin_iteratedDeriv_Gamma_eq_integral`: identity
  $\Gamma^{(m)}(s) = \int_0^\infty t^{s - 1} (\log t)^m e^{-t}\,\mathrm{d}t$ for $s > 0$.
- `Real.tetragamma_one_eq_neg_two_zeta_three`, `Real.iteratedDeriv_one_Gamma_of_pos`,
  `Real.iteratedDeriv_two_Gamma_of_pos`, `Real.iteratedDeriv_three_Gamma_of_pos`: tetragamma value
  $\psi^{(2)}(1) = -2\zeta(3)$ and explicit expressions for $\Gamma'$, $\Gamma''$, and $\Gamma'''$
  on $(0, \infty)$.
- `Real.integral_exp_neg_Ioi`, `Real.integral_id_mul_exp_neg_Ioi`,
  `Real.integral_log_mul_exp_neg_Ioi`, `Real.integral_log_sq_mul_exp_neg_Ioi`,
  `Real.integral_log_cube_mul_exp_neg_Ioi`, `Real.integral_id_mul_log_mul_exp_neg_Ioi`,
  `Real.integral_id_mul_log_sq_mul_exp_neg_Ioi`,
  `Real.integral_id_mul_log_cube_mul_exp_neg_Ioi`: exact closed-form integrals at $s = 1$ and
  $s = 2$.
- `Real.one_lt_riemannZeta_three`, `Real.riemannZeta_three_lt`,
  `Real.six_mul_riemannZeta_three_lt_pi_sq`, `Real.two_mul_riemannZeta_three_lt_pi_sq`: rational
  enclosure $1 < \zeta(3) < 65 / 54$ via telescoping tail majorization and comparisons with $\pi^2$.

## References

* Enes Makalic, Daniel F. Schmidt, *Asymptotic theory and first-order bias of the
  Wallace--Freeman estimator*, arXiv:2604.01568 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Mellin integrability and differentiation under the integral sign -/

private def logPowExpNeg (m : ℕ) (t : ℝ) : ℝ := (log t) ^ m * exp (-t)

private theorem continuousOn_logPowExpNeg (m : ℕ) : ContinuousOn (logPowExpNeg m) (Ioi 0) := by
  refine ContinuousOn.mul ?_ (continuous_exp.comp continuous_neg).continuousOn
  exact (continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).pow m

private theorem locallyIntegrableOn_logPowExpNeg (m : ℕ) :
    LocallyIntegrableOn (logPowExpNeg m) (Ioi 0) :=
  (continuousOn_logPowExpNeg m).locallyIntegrableOn measurableSet_Ioi

private theorem isBigO_logPowExpNeg_atTop (m : ℕ) (a : ℝ) :
    logPowExpNeg m =O[atTop] (· ^ (-a)) := by
  induction m generalizing a with
  | zero =>
    have h0 := (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-a)).isBigO
    refine h0.congr_left fun t ↦ ?_
    simp [logPowExpNeg]
  | succ m ih =>
    have h1 := isBigO_rpow_top_log_smul (a := a + 1) (b := a) (by linarith) (ih (a + 1))
    refine h1.congr_left fun t ↦ ?_
    simp only [logPowExpNeg, smul_eq_mul, pow_succ]
    ring

private theorem isBigO_logPowExpNeg_nhdsGT (m : ℕ) {b : ℝ} (hb : 0 < b) :
    logPowExpNeg m =O[𝓝[>] 0] (· ^ (-b)) := by
  induction m generalizing b with
  | zero =>
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hexp : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith [ht.1])
    have hrpow : (1 : ℝ) ≤ t ^ (-b) := by
      simpa using rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (show -b ≤ 0 by linarith)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by dsimp [logPowExpNeg]; positivity),
      abs_of_nonneg (rpow_nonneg ht.1.le (-b))]
    dsimp [logPowExpNeg]
    simpa using hexp.trans hrpow
  | succ m ih =>
    have h1 := isBigO_rpow_zero_log_smul (a := b / 2) (b := b) (by linarith)
      (ih (b := b / 2) (half_pos hb))
    refine h1.congr_left fun t ↦ ?_
    simp only [logPowExpNeg, smul_eq_mul, pow_succ]
    ring

/-- For every `m : ℕ` and `s > 0`, the logarithmic-power Gamma kernel
`t ↦ t ^ (s - 1) * (Real.log t) ^ m * Real.exp (-t)` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_log_pow_exp_neg_Ioi (m : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * (log t) ^ m * exp (-t)) (Set.Ioi 0) := by
  have hint := mellin_convergent_of_isBigO_scalar (locallyIntegrableOn_logPowExpNeg m)
    (isBigO_logPowExpNeg_atTop m (s + 1)) (by linarith)
    (isBigO_logPowExpNeg_nhdsGT m (half_pos hs)) (by linarith)
  exact hint.congr_fun (fun t _ ↦ by dsimp [logPowExpNeg]; ring) measurableSet_Ioi

private theorem mellin_logPowExpNeg_re (k : ℕ) (u : ℝ) :
    (mellin (fun t : ℝ ↦ ((logPowExpNeg k t : ℝ) : ℂ)) (u : ℂ)).re =
      ∫ t in Set.Ioi 0, t ^ (u - 1) * (log t) ^ k * exp (-t) := by
  rw [mellin]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ ((u : ℂ) - 1) • ((logPowExpNeg k t : ℝ) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ),
        algebraMap ℝ ℂ (t ^ (u - 1) * (log t) ^ k * exp (-t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
      ← Complex.ofReal_mul, Complex.coe_algebraMap]
    congr 1
    dsimp [logPowExpNeg]
    ring
  rw [hcongr, integral_ofReal]
  simp

/-- For every `m : ℕ` and `s > 0`, differentiating `u ↦ ∫ t in Set.Ioi 0, t ^ (u - 1) *
(Real.log t) ^ m * Real.exp (-t)` under the integral sign at `s` yields
`∫ t in Set.Ioi 0, t ^ (s - 1) * (Real.log t) ^ (m + 1) * Real.exp (-t)`. -/
theorem hasDerivAt_integral_rpow_log_pow_exp_neg (m : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in Set.Ioi 0, t ^ (u - 1) * (log t) ^ m * exp (-t))
      (∫ t in Set.Ioi 0, t ^ (s - 1) * (log t) ^ (m + 1) * exp (-t)) s := by
  let fC : ℝ → ℂ := fun t ↦ ((logPowExpNeg m t : ℝ) : ℂ)
  have hfcC : LocallyIntegrableOn fC (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_logPowExpNeg m)).locallyIntegrableOn measurableSet_Ioi
  have hf_top : fC =O[atTop] (· ^ (-(s + 1))) := by
    rw [← Asymptotics.isBigO_norm_left]
    simp_rw [fC, Complex.norm_real, Asymptotics.isBigO_norm_left]
    exact isBigO_logPowExpNeg_atTop m (s + 1)
  have hf_bot : fC =O[𝓝[>] 0] (· ^ (-(s / 2))) := by
    rw [← Asymptotics.isBigO_norm_left]
    simp_rw [fC, Complex.norm_real, Asymptotics.isBigO_norm_left]
    exact isBigO_logPowExpNeg_nhdsGT m (half_pos hs)
  have hmellin := (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ) (s := (s : ℂ)) hfcC hf_top
    (by simp) hf_bot (by simpa using half_lt_self hs)).2
  have hreal := hmellin.real_of_complex
  have hfun : (fun u : ℝ ↦ (mellin fC (u : ℂ)).re) =
      fun u : ℝ ↦ ∫ t in Set.Ioi 0, t ^ (u - 1) * (log t) ^ m * exp (-t) :=
    funext (mellin_logPowExpNeg_re m)
  have hderiv : (mellin (fun t : ℝ ↦ log t • fC t) (s : ℂ)).re =
      ∫ t in Set.Ioi 0, t ^ (s - 1) * (log t) ^ (m + 1) * exp (-t) := by
    have hcongr : (fun t : ℝ ↦ log t • fC t) =
        fun t : ℝ ↦ ((logPowExpNeg (m + 1) t : ℝ) : ℂ) := by
      ext t
      rw [Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      dsimp [logPowExpNeg]
      rw [pow_succ]
      ring
    rw [hcongr, mellin_logPowExpNeg_re (m + 1) s]
  rwa [hfun, hderiv] at hreal

/-- **Logarithmic moment representation of higher derivatives of `Real.Gamma`**: for every
`m : ℕ` and `s > 0`, `iteratedDeriv m Real.Gamma s = ∫ t in Set.Ioi 0, t ^ (s - 1) *
(Real.log t) ^ m * Real.exp (-t)`. -/
theorem mellin_iteratedDeriv_Gamma_eq_integral (m : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv m Gamma s = ∫ t in Set.Ioi 0, t ^ (s - 1) * (log t) ^ m * exp (-t) := by
  induction m generalizing s with
  | zero =>
    rw [iteratedDeriv_zero, Gamma_eq_integral hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [mul_comm]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m Gamma =ᶠ[𝓝 s]
        fun u : ℝ ↦ ∫ t in Set.Ioi 0, t ^ (u - 1) * (log t) ^ m * exp (-t) :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ ih hu
    rw [hev.deriv_eq, (hasDerivAt_integral_rpow_log_pow_exp_neg m hs).deriv]

/-! ### Higher derivatives of `Real.Gamma` and closed-form integrals at `s = 1` and `s = 2` -/

private theorem hasSum_one_div_nat_add_one_cube :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 3) (riemannZeta 3).re := by
  have hgt1 : 1 < 3 := by norm_num
  have hS : Summable fun k : ℕ ↦ (1 : ℂ) / (k : ℂ) ^ 3 :=
    Summable.of_norm (by simp [norm_pow])
  have hre := Complex.hasSum_re hS.hasSum
  have hz : riemannZeta 3 = ∑' k : ℕ, (1 : ℂ) / (k : ℂ) ^ 3 := by
    simpa using zeta_nat_eq_tsum_of_gt_one hgt1
  rw [← hz] at hre
  have hshift := (hasSum_nat_add_iff' 1).mpr hre
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, Complex.zero_re, sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  have hc : (1 : ℂ) / (((k + 1 : ℕ) : ℂ)) ^ 3 =
      (((1 : ℝ) / ((k : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, Complex.ofReal_re]

/-- **Tetragamma value at `1`**: `ψ^{(2)}(1) = -2 ζ(3)`. -/
theorem tetragamma_one_eq_neg_two_zeta_three : polygamma 2 1 = -2 * (riemannZeta 3).re := by
  have hpg := hasSum_polygamma_of_pos (m := 2) (by norm_num) zero_lt_one
  have hzeta := (hasSum_one_div_nat_add_one_cube.mul_left (-2 : ℝ)).congr_fun
    (g := fun k : ℕ ↦ (-1 : ℝ) ^ (2 + 1) * ((Nat.factorial 2 : ℕ) : ℝ) / (1 + (k : ℝ)) ^ (2 + 1))
    fun k ↦ by
      norm_num [Nat.factorial]
      ring
  exact hpg.unique hzeta

private theorem hasDerivAt_polygamma_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (polygamma m) (polygamma (m + 1) x) x := by
  have hd := (differentiableAt_polygamma m fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
  rwa [← polygamma_succ m x] at hd

private theorem hasDerivAt_Gamma_mul_polygamma_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt Gamma (Gamma x * polygamma 0 x) x := by
  have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := (differentiableAt_Gamma hne).hasDerivAt
  have hdig : deriv Gamma x = Gamma x * polygamma 0 x := by
    rw [polygamma_zero, digamma_def, logDeriv_apply,
      mul_div_cancel₀ _ (Gamma_pos_of_pos hx).ne']
  rwa [hdig] at hd

/-- First derivative of `Real.Gamma` on `(0, ∞)`: `Γ'(x) = Γ(x) ψ(x)`. -/
theorem iteratedDeriv_one_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 1 Gamma x = Gamma x * polygamma 0 x := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_Gamma_mul_polygamma_zero hx).deriv

/-- Second derivative of `Real.Gamma` on `(0, ∞)`:
`Γ''(x) = Γ(x) (ψ(x)^2 + ψ^{(1)}(x))`. -/
theorem iteratedDeriv_two_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 Gamma x = Gamma x * (polygamma 0 x ^ 2 + polygamma 1 x) := by
  rw [iteratedDeriv_succ]
  have hev : iteratedDeriv 1 Gamma =ᶠ[𝓝 x] Gamma * polygamma 0 :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hu ↦ iteratedDeriv_one_Gamma_of_pos hu
  have hd := (hasDerivAt_Gamma_mul_polygamma_zero hx).mul (hasDerivAt_polygamma_of_pos 0 hx)
  rw [hev.deriv_eq, hd.deriv]
  ring

/-- Third derivative of `Real.Gamma` on `(0, ∞)`:
`Γ'''(x) = Γ(x) (ψ(x)^3 + 3 ψ(x) ψ^{(1)}(x) + ψ^{(2)}(x))`. -/
theorem iteratedDeriv_three_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 Gamma x =
      Gamma x * (polygamma 0 x ^ 3 + 3 * polygamma 0 x * polygamma 1 x + polygamma 2 x) := by
  rw [iteratedDeriv_succ]
  have hev : iteratedDeriv 2 Gamma =ᶠ[𝓝 x]
      Gamma * (fun u : ℝ ↦ polygamma 0 u ^ 2 + polygamma 1 u) :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hu ↦ iteratedDeriv_two_Gamma_of_pos hu
  have hpoly : HasDerivAt (fun u : ℝ ↦ polygamma 0 u ^ 2 + polygamma 1 u)
      (2 * polygamma 0 x ^ (2 - 1) * polygamma 1 x + polygamma 2 x) x :=
    ((hasDerivAt_polygamma_of_pos 0 hx).pow 2).add (hasDerivAt_polygamma_of_pos 1 hx)
  have hd := (hasDerivAt_Gamma_mul_polygamma_zero hx).mul hpoly
  rw [hev.deriv_eq, hd.deriv]
  ring

private theorem Gamma_two_eq_one : Gamma 2 = 1 := by
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial 1]
  norm_num

private theorem polygamma_zero_one : polygamma 0 1 = -eulerMascheroniConstant := by
  rw [polygamma_zero, digamma_one]

private theorem polygamma_zero_two : polygamma 0 2 = 1 - eulerMascheroniConstant := by
  rw [polygamma_zero, show (2 : ℝ) = 1 + 1 by norm_num,
    digamma_apply_add_one fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m], digamma_one]
  ring

private theorem polygamma_one_two : polygamma 1 2 = Real.pi ^ 2 / 6 - 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, polygamma_add_one_of_pos le_rfl zero_lt_one,
    polygamma_one_one]
  norm_num
  ring

private theorem polygamma_two_two : polygamma 2 2 = -2 * (riemannZeta 3).re + 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, polygamma_add_one_of_pos (by norm_num) zero_lt_one,
    tetragamma_one_eq_neg_two_zeta_three]
  norm_num

/-- Zeroth exponential moment on `(0, ∞)`: `∫_{t > 0} e^{-t} dt = 1`. -/
theorem integral_exp_neg_Ioi : ∫ t in Set.Ioi (0 : ℝ), exp (-t) = 1 := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 0 zero_lt_one).symm
  rw [iteratedDeriv_zero, Gamma_one] at hint
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
  simp

/-- First exponential moment on `(0, ∞)`: `∫_{t > 0} t e^{-t} dt = 1`. -/
theorem integral_id_mul_exp_neg_Ioi : ∫ t in Set.Ioi (0 : ℝ), t * exp (-t) = 1 := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 0 (by norm_num : (0 : ℝ) < 2)).symm
  rw [iteratedDeriv_zero, Gamma_two_eq_one] at hint
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, pow_zero, mul_one]

/-- First logarithmic-exponential moment on `(0, ∞)`: `∫_{t > 0} log t e^{-t} dt = -γ`. -/
theorem integral_log_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), log t * exp (-t) = -eulerMascheroniConstant := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 1 zero_lt_one).symm
  rw [iteratedDeriv_one_Gamma_of_pos zero_lt_one, Gamma_one, polygamma_zero_one, one_mul] at hint
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
  simp

/-- Second logarithmic-exponential moment on `(0, ∞)`:
`∫_{t > 0} (log t)^2 e^{-t} dt = γ^2 + π^2 / 6`. -/
theorem integral_log_sq_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), log t ^ 2 * exp (-t) =
      eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 2 zero_lt_one).symm
  rw [iteratedDeriv_two_Gamma_of_pos zero_lt_one, Gamma_one, polygamma_zero_one,
    polygamma_one_one] at hint
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), log t ^ 2 * exp (-t) =
      1 * ((-eulerMascheroniConstant) ^ 2 + Real.pi ^ 2 / 6) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
    simp
  rw [hcongr]
  ring

/-- Third logarithmic-exponential moment on `(0, ∞)`:
`∫_{t > 0} (log t)^3 e^{-t} dt = -(γ^3 + γ π^2 / 2 + 2 ζ(3))`. -/
theorem integral_log_cube_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), log t ^ 3 * exp (-t) =
      -(eulerMascheroniConstant ^ 3 + eulerMascheroniConstant * Real.pi ^ 2 / 2 +
        2 * (riemannZeta 3).re) := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 3 zero_lt_one).symm
  rw [iteratedDeriv_three_Gamma_of_pos zero_lt_one, Gamma_one, polygamma_zero_one,
    polygamma_one_one, tetragamma_one_eq_neg_two_zeta_three] at hint
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), log t ^ 3 * exp (-t) =
      1 * ((-eulerMascheroniConstant) ^ 3 + 3 * (-eulerMascheroniConstant) * (Real.pi ^ 2 / 6) +
        -2 * (riemannZeta 3).re) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
    simp
  rw [hcongr]
  ring

/-- Shifted first logarithmic-exponential moment on `(0, ∞)`:
`∫_{t > 0} t log t e^{-t} dt = 1 - γ`. -/
theorem integral_id_mul_log_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), t * log t * exp (-t) = 1 - eulerMascheroniConstant := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 1 (by norm_num : (0 : ℝ) < 2)).symm
  rw [iteratedDeriv_one_Gamma_of_pos (by norm_num : (0 : ℝ) < 2), Gamma_two_eq_one,
    polygamma_zero_two, one_mul] at hint
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, pow_one]

/-- Shifted second logarithmic-exponential moment on `(0, ∞)`:
`∫_{t > 0} t (log t)^2 e^{-t} dt = (1 - γ)^2 + π^2 / 6 - 1`. -/
theorem integral_id_mul_log_sq_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), t * log t ^ 2 * exp (-t) =
      (1 - eulerMascheroniConstant) ^ 2 + Real.pi ^ 2 / 6 - 1 := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 2 (by norm_num : (0 : ℝ) < 2)).symm
  rw [iteratedDeriv_two_Gamma_of_pos (by norm_num : (0 : ℝ) < 2), Gamma_two_eq_one,
    polygamma_zero_two, polygamma_one_two] at hint
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t * log t ^ 2 * exp (-t) =
      1 * ((1 - eulerMascheroniConstant) ^ 2 + (Real.pi ^ 2 / 6 - 1)) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
  rw [hcongr]
  ring

/-- Shifted third logarithmic-exponential moment on `(0, ∞)`:
`∫_{t > 0} t (log t)^3 e^{-t} dt = (1 - γ)^3 + 3(1 - γ)(π^2 / 6 - 1) - 2 ζ(3) + 2`. -/
theorem integral_id_mul_log_cube_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), t * log t ^ 3 * exp (-t) =
      (1 - eulerMascheroniConstant) ^ 3 +
        3 * (1 - eulerMascheroniConstant) * (Real.pi ^ 2 / 6 - 1) - 2 * (riemannZeta 3).re + 2 := by
  have hint := (mellin_iteratedDeriv_Gamma_eq_integral 3 (by norm_num : (0 : ℝ) < 2)).symm
  rw [iteratedDeriv_three_Gamma_of_pos (by norm_num : (0 : ℝ) < 2), Gamma_two_eq_one,
    polygamma_zero_two, polygamma_one_two, polygamma_two_two] at hint
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t * log t ^ 3 * exp (-t) =
      1 * ((1 - eulerMascheroniConstant) ^ 3 +
        3 * (1 - eulerMascheroniConstant) * (Real.pi ^ 2 / 6 - 1) +
        (-2 * (riemannZeta 3).re + 2)) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hint
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
  rw [hcongr]
  ring

/-! ### Rational bounds on Apéry's constant `ζ(3)` and comparison with `π^2` -/

/-- Strict lower bound `1 < ζ(3)` for Apéry's constant. -/
theorem one_lt_riemannZeta_three : 1 < (riemannZeta 3).re := by
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  refine hasSum_lt (i := 1) (fun k ↦ ?_) (by norm_num) h0 hasSum_one_div_nat_add_one_cube
  split_ifs with hk
  · subst hk; norm_num
  · positivity

private theorem inv_succ_cube_lt_telescoping {k : ℕ} (hk : 3 ≤ k) :
    (1 : ℝ) / ((k : ℝ) + 1) ^ 3 <
      (1 / 2 : ℝ) * (1 / ((k : ℝ) * ((k : ℝ) + 1)) -
        1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hden2 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hdiff : ((k : ℝ) + 1) ^ 3 - (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) = (k : ℝ) + 1 := by
    ring
  have hlt_den : (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) < ((k : ℝ) + 1) ^ 3 := by linarith
  have heq : (1 / 2 : ℝ) * (1 / ((k : ℝ) * ((k : ℝ) + 1)) -
      1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) =
      1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    push_cast
    field_simp
    ring
  rw [heq]
  exact one_div_lt_one_div_of_lt hden2 hlt_den

private theorem hasSum_telescoping_tail :
    HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) *
      (1 / (((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 1)) -
        1 / (((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) + 1)))) (1 / 24) := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * ((n : ℝ) + 1))
  have hnn : ∀ m : ℕ, 0 ≤ (1 / 2 : ℝ) * (g (m + 3) - g (m + 4)) := by
    intro m
    have hlt := inv_succ_cube_lt_telescoping (by omega : 3 ≤ m + 3)
    have hpos : (0 : ℝ) < 1 / (((m + 3 : ℕ) : ℝ) + 1) ^ 3 := by positivity
    exact (hpos.trans hlt).le
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum (N : ℕ) : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) * (g (m + 3) - g (m + 4)) =
      (1 / 2 : ℝ) * (g 3 - g (N + 3)) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub := Finset.sum_range_sub' (fun m ↦ g (m + 3)) N
    simpa [add_assoc] using hsub
  simp_rw [hsum]
  have hlim : Tendsto (fun N : ℕ ↦ g (N + 3)) atTop (𝓝 0) := by
    have hn : Tendsto (fun N : ℕ ↦ ((N + 3 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_add_atTop_iff_nat 3).mpr tendsto_natCast_atTop_atTop
    have hinv1 : Tendsto (fun N : ℕ ↦ (((N + 3 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hn
    have hinv2 : Tendsto (fun N : ℕ ↦ (((N + 3 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 hn)
    have hmul : Tendsto (fun N : ℕ ↦ (((N + 3 : ℕ) : ℝ))⁻¹ * (((N + 3 : ℕ) : ℝ) + 1)⁻¹)
        atTop (𝓝 (0 * 0)) := hinv1.mul hinv2
    rw [mul_zero] at hmul
    exact hmul.congr fun N ↦ by dsimp [g]; rw [one_div, mul_inv]
  have hval : (1 / 2 : ℝ) * (g 3 - 0) = 1 / 24 := by
    dsimp [g]
    norm_num
  have htend := ((tendsto_const_nhds (x := g 3)).sub hlim).const_mul (1 / 2 : ℝ)
  rwa [hval] at htend

/-- Tight rational upper bound `ζ(3) < 65 / 54` obtained by splitting off the first three terms
`1 + 1 / 8 + 1 / 27 = 251 / 216` and bounding the tail by the telescoping series
`1 / (k + 1)^3 < (1 / 2) (1 / (k(k + 1)) - 1 / ((k + 1)(k + 2)))` for `k ≥ 3`. -/
theorem riemannZeta_three_lt : (riemannZeta 3).re < 65 / 54 := by
  have htail := (hasSum_nat_add_iff' 3).mpr hasSum_one_div_nat_add_one_cube
  have hpart : ∑ k ∈ Finset.range 3, (1 : ℝ) / ((k : ℝ) + 1) ^ 3 = 251 / 216 := by
    norm_num [Finset.sum_range_succ]
  rw [hpart] at htail
  have hlt : ∀ m : ℕ, (1 : ℝ) / (((m + 3 : ℕ) : ℝ) + 1) ^ 3 <
      (1 / 2 : ℝ) * (1 / (((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 1)) -
        1 / (((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) + 1))) := fun m ↦
    inv_succ_cube_lt_telescoping (by omega : 3 ≤ m + 3)
  have hlt_sum := hasSum_lt (i := 0) (fun m ↦ (hlt m).le) (hlt 0) htail hasSum_telescoping_tail
  linarith

/-- Sharp comparison `6 ζ(3) < π^2`. -/
theorem six_mul_riemannZeta_three_lt_pi_sq : 6 * (riemannZeta 3).re < Real.pi ^ 2 := by
  have h1 : 6 * (riemannZeta 3).re < 6 * (65 / 54) := by linarith [riemannZeta_three_lt]
  have h2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [pi_gt_three]
  linarith

/-- Comparison `2 ζ(3) < π^2`. -/
theorem two_mul_riemannZeta_three_lt_pi_sq : 2 * (riemannZeta 3).re < Real.pi ^ 2 := by
  linarith [one_lt_riemannZeta_three, six_mul_riemannZeta_three_lt_pi_sq]

end Real
