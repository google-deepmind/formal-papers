module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Piecewise Negative-Drift Conditional Exponential Moment Bounds

This module develops the discrete-time piecewise negative-drift conditional exponential moment
bound of Hajek and Neely for adapted real-valued processes with almost surely bounded increments
that experience negative conditional drift above a threshold:

1. **Bernstein tilt, contraction factor, and stationary bound parameters**
   (`ProbabilityTheory.piecewiseDriftTilt`, `ProbabilityTheory.piecewiseDriftFactor`,
   `ProbabilityTheory.piecewiseDriftBound`) together with positivity, range, and algebraic
   cancellation lemmas.
2. **Padé–Bernstein exponential inequalities**
   (`ProbabilityTheory.exp_le_one_add_add_sq_div_two_mul_one_sub_div_three`,
   `ProbabilityTheory.exp_mul_le_one_add_mul_add_bernstein`): elementary calculus proof of
   $\exp(u) \le 1 + u + \frac{u^2}{2(1 - u/3)}$ for all $u < 3$ and its two-sided bounded-step
   consequence.
3. **One-step contraction and multi-step geometric unrolling**
   (`ProbabilityTheory.integrable_exp_piecewiseDriftTilt_of_step_bdd`,
   `ProbabilityTheory.condExp_exp_piecewise_drift_step_le`,
   `ProbabilityTheory.condExp_exp_piecewise_drift_le`,
   `ProbabilityTheory.integral_exp_piecewise_drift_le`).

## Main declarations

* `ProbabilityTheory.piecewiseDriftTilt`, `ProbabilityTheory.piecewiseDriftFactor`,
  `ProbabilityTheory.piecewiseDriftBound`
* `ProbabilityTheory.exp_le_one_add_add_sq_div_two_mul_one_sub_div_three`,
  `ProbabilityTheory.exp_mul_le_one_add_mul_add_bernstein`
* `ProbabilityTheory.integrable_exp_piecewiseDriftTilt_of_step_bdd`,
  `ProbabilityTheory.condExp_exp_piecewise_drift_step_le`,
  `ProbabilityTheory.condExp_exp_piecewise_drift_le`,
  `ProbabilityTheory.integral_exp_piecewise_drift_le`

## References

* Michael J. Neely, *Adaptive Optimization for Stochastic Renewal Systems*, arXiv:2401.07170
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set

namespace ProbabilityTheory

/-! ### Bernstein tilt, contraction factor, and asymptotic bound parameters -/

section Parameters

/-- Bernstein exponential tilt parameter $\eta(c, \beta) = \frac{\beta}{c^2 + c\beta/3}$ tuned to
balance bounded increments $|Z_{t+1} - Z_t| \le c$ against negative drift $-\beta$. -/
noncomputable def piecewiseDriftTilt (c β : ℝ) : ℝ :=
  β / (c ^ 2 + c * β / 3)

/-- Definitional expansion of `ProbabilityTheory.piecewiseDriftTilt`. -/
theorem piecewiseDriftTilt_def (c β : ℝ) :
    piecewiseDriftTilt c β = β / (c ^ 2 + c * β / 3) := by
  rfl

/-- At zero negative drift ($\beta = 0$), the Bernstein tilt vanishes. -/
@[simp]
theorem piecewiseDriftTilt_zero_right (c : ℝ) : piecewiseDriftTilt c 0 = 0 := by
  rw [piecewiseDriftTilt_def]
  simp

/-- One-step exponential moment contraction factor
$\rho(c, \beta) = 1 - \frac{1}{2}\eta(c, \beta)\beta$ on the negative-drift region. -/
noncomputable def piecewiseDriftFactor (c β : ℝ) : ℝ :=
  1 - piecewiseDriftTilt c β * β / 2

/-- Definitional expansion of `ProbabilityTheory.piecewiseDriftFactor`. -/
theorem piecewiseDriftFactor_def (c β : ℝ) :
    piecewiseDriftFactor c β = 1 - piecewiseDriftTilt c β * β / 2 := by
  rfl

/-- At zero negative drift ($\beta = 0$), the contraction factor equals $1$. -/
@[simp]
theorem piecewiseDriftFactor_zero_right (c : ℝ) : piecewiseDriftFactor c 0 = 1 := by
  rw [piecewiseDriftFactor_def]
  simp

/-- Asymptotic conditional exponential moment bound
$D(c, \beta, \lambda) = \frac{(e^{\eta c} - \rho)e^{\eta\lambda}}{1 - \rho}$ for a process with
increment bound $c$, negative drift $-\beta$ above $\lambda$, and tilt $\eta = \eta(c, \beta)$. -/
noncomputable def piecewiseDriftBound (c β lam : ℝ) : ℝ :=
  (Real.exp (piecewiseDriftTilt c β * c) - piecewiseDriftFactor c β) *
    Real.exp (piecewiseDriftTilt c β * lam) / (1 - piecewiseDriftFactor c β)

/-- Definitional expansion of `ProbabilityTheory.piecewiseDriftBound`. -/
theorem piecewiseDriftBound_def (c β lam : ℝ) :
    piecewiseDriftBound c β lam =
      (Real.exp (piecewiseDriftTilt c β * c) - piecewiseDriftFactor c β) *
        Real.exp (piecewiseDriftTilt c β * lam) / (1 - piecewiseDriftFactor c β) := by
  rfl

/-- At threshold $\lambda = 0$, the exponential threshold factor in `piecewiseDriftBound`
evaluates to $1$. -/
@[simp]
theorem piecewiseDriftBound_zero (c β : ℝ) :
    piecewiseDriftBound c β 0 =
      (Real.exp (piecewiseDriftTilt c β * c) - piecewiseDriftFactor c β) /
        (1 - piecewiseDriftFactor c β) := by
  rw [piecewiseDriftBound_def]
  simp

/-- For $c > 0$ and $\beta > 0$, the Bernstein tilt `piecewiseDriftTilt c β` is strictly
positive. -/
theorem piecewiseDriftTilt_pos {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    0 < piecewiseDriftTilt c β := by
  rw [piecewiseDriftTilt_def]
  positivity

/-- For $c > 0$ and $\beta > 0$, the scaled tilt satisfies `piecewiseDriftTilt c β * c < 3`,
placing `piecewiseDriftTilt c β * c` strictly inside the domain of the Padé–Bernstein bound. -/
theorem piecewiseDriftTilt_mul_lt_three {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    piecewiseDriftTilt c β * c < 3 := by
  rw [piecewiseDriftTilt_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos hc]

/-- Exact cancellation identity equating the Bernstein quadratic remainder at
$\eta = \mathrm{piecewiseDriftTilt}(c, \beta)$ to half the linear drift term $\eta\beta / 2$. -/
theorem piecewiseDriftTilt_sq_mul_div_eq {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    piecewiseDriftTilt c β ^ 2 * c ^ 2 / (2 * (1 - piecewiseDriftTilt c β * c / 3)) =
      piecewiseDriftTilt c β * β / 2 := by
  have hlt : piecewiseDriftTilt c β * c < 3 := piecewiseDriftTilt_mul_lt_three hc hβ
  have hden1 : c ^ 2 + c * β / 3 ≠ 0 := by positivity
  have hden2 : 2 * (1 - piecewiseDriftTilt c β * c / 3) ≠ 0 := by linarith
  rw [piecewiseDriftTilt_def] at hden2 ⊢
  field_simp
  ring

/-- When $0 < \beta \le c$, the contraction factor `piecewiseDriftFactor c β` is strictly
positive. -/
theorem piecewiseDriftFactor_pos {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (hβc : β ≤ c) :
    0 < piecewiseDriftFactor c β := by
  rw [piecewiseDriftFactor_def, piecewiseDriftTilt_def]
  have hden : 0 < c ^ 2 + c * β / 3 := by positivity
  have hsub : β / (c ^ 2 + c * β / 3) * β / 2 < 1 := by
    rw [div_mul_eq_mul_div, div_div, div_lt_one (by positivity)]
    nlinarith
  linarith

/-- For $c > 0$ and $\beta > 0$, the contraction factor satisfies
`piecewiseDriftFactor c β < 1`. -/
theorem piecewiseDriftFactor_lt_one {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    piecewiseDriftFactor c β < 1 := by
  rw [piecewiseDriftFactor_def]
  have hpos : 0 < piecewiseDriftTilt c β * β / 2 := by
    have := piecewiseDriftTilt_pos hc hβ
    positivity
  linarith

/-- For $c > 0$ and $\beta > 0$, `piecewiseDriftFactor c β` is strictly smaller than the
worst-case one-step amplification `Real.exp (piecewiseDriftTilt c β * c)`. -/
theorem piecewiseDriftFactor_lt_exp {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    piecewiseDriftFactor c β < Real.exp (piecewiseDriftTilt c β * c) := by
  have hlt1 : piecewiseDriftFactor c β < 1 := piecewiseDriftFactor_lt_one hc hβ
  have hexp : 1 < Real.exp (piecewiseDriftTilt c β * c) :=
    Real.one_lt_exp_iff.mpr (mul_pos (piecewiseDriftTilt_pos hc hβ) hc)
  exact hlt1.trans hexp

/-- For $c > 0$, $\beta > 0$, and every threshold `lam : ℝ`, the asymptotic bound
`piecewiseDriftBound c β lam` is strictly positive. -/
theorem piecewiseDriftBound_pos {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (lam : ℝ) :
    0 < piecewiseDriftBound c β lam := by
  rw [piecewiseDriftBound_def]
  have hnum1 : 0 < Real.exp (piecewiseDriftTilt c β * c) - piecewiseDriftFactor c β :=
    sub_pos.mpr (piecewiseDriftFactor_lt_exp hc hβ)
  have hnum2 : 0 < Real.exp (piecewiseDriftTilt c β * lam) := Real.exp_pos _
  have hden : 0 < 1 - piecewiseDriftFactor c β :=
    sub_pos.mpr (piecewiseDriftFactor_lt_one hc hβ)
  exact div_pos (mul_pos hnum1 hnum2) hden

end Parameters

/-! ### Padé–Bernstein exponential inequalities -/

section BernsteinInequality

private lemma nonneg_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : f 0 = 0) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hd x).deriv]
      exact hf' x (le_of_lt (by simpa [interior_Ici] using hx))
  intro x hx
  simpa only [hf0] using hmono (mem_Ici.mpr le_rfl) hx hx

private lemma nonneg_Iic_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : f 0 = 0) (hf' : ∀ x, x ≤ 0 → f' x ≤ 0) : ∀ x ∈ Iic (0 : ℝ), 0 ≤ f x := by
  have hanti := antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hd x).deriv]
      exact hf' x (le_of_lt (by simpa [interior_Iic] using hx))
  intro x hx
  simpa only [hf0] using hanti hx (mem_Iic.mpr le_rfl) hx

private lemma pade_bernstein_num_nonneg (u : ℝ) :
    0 ≤ 2 + 4 / 3 * u + 1 / 3 * u ^ 2 - (2 - 2 / 3 * u) * Real.exp u := by
  let φ : ℝ → ℝ := fun x ↦ 2 + 4 / 3 * x + 1 / 3 * x ^ 2 - (2 - 2 / 3 * x) * Real.exp x
  let φ₁ : ℝ → ℝ := fun x ↦ 4 / 3 + 2 / 3 * x - (4 / 3 - 2 / 3 * x) * Real.exp x
  let φ₂ : ℝ → ℝ := fun x ↦ 2 / 3 - (2 / 3 - 2 / 3 * x) * Real.exp x
  let φ₃ : ℝ → ℝ := fun x ↦ 2 / 3 * x * Real.exp x
  have hd₂ : ∀ x, HasDerivAt φ₂ (φ₃ x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 / 3 - 2 / 3 * t) (-(2 / 3)) x :=
      ((hasDerivAt_const x (2 / 3 : ℝ)).sub
        ((hasDerivAt_id x).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
    exact ((hasDerivAt_const x (2 / 3 : ℝ)).sub (hlin.mul (Real.hasDerivAt_exp x))).congr_deriv
      (by dsimp only [φ₃]; ring)
  have hd₁ : ∀ x, HasDerivAt φ₁ (φ₂ x) x := fun x ↦ by
    have hlin1 : HasDerivAt (fun t : ℝ ↦ 4 / 3 + 2 / 3 * t) (2 / 3) x :=
      ((hasDerivAt_const x (4 / 3 : ℝ)).add
        ((hasDerivAt_id x).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
    have hlin2 : HasDerivAt (fun t : ℝ ↦ 4 / 3 - 2 / 3 * t) (-(2 / 3)) x :=
      ((hasDerivAt_const x (4 / 3 : ℝ)).sub
        ((hasDerivAt_id x).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
    exact (hlin1.sub (hlin2.mul (Real.hasDerivAt_exp x))).congr_deriv (by dsimp only [φ₂]; ring)
  have hd₀ : ∀ x, HasDerivAt φ (φ₁ x) x := fun x ↦ by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 2 + 4 / 3 * t + 1 / 3 * t ^ 2) (4 / 3 + 2 / 3 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 + 4 / 3 * t) (4 / 3) x :=
        ((hasDerivAt_const x (2 : ℝ)).add
          ((hasDerivAt_id x).const_mul (4 / 3 : ℝ))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 / 3 * t ^ 2) (2 / 3 * x) x := by
        have hsq : (fun t : ℝ ↦ 1 / 3 * t ^ 2) = fun t : ℝ ↦ 1 / 3 * (t * t) := by ext t; ring
        rw [hsq]
        exact (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 3 : ℝ)).congr_deriv
          (by simp; ring)
      exact h1.add h2
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 - 2 / 3 * t) (-(2 / 3)) x :=
      ((hasDerivAt_const x (2 : ℝ)).sub
        ((hasDerivAt_id x).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
    exact (hpoly.sub (hlin.mul (Real.hasDerivAt_exp x))).congr_deriv (by dsimp only [φ₁]; ring)
  have hφ₂_pos := nonneg_Ici_of_hasDerivAt hd₂ (by norm_num [φ₂]) fun x hx ↦ by
    dsimp only [φ₃]; positivity
  have hφ₁_pos := nonneg_Ici_of_hasDerivAt hd₁ (by norm_num [φ₁]) fun x hx ↦ hφ₂_pos x hx
  have hφ_pos := nonneg_Ici_of_hasDerivAt hd₀ (by norm_num [φ]) fun x hx ↦ hφ₁_pos x hx
  have hφ₂_neg := nonneg_Iic_of_hasDerivAt_nonpos hd₂ (by norm_num [φ₂]) fun x hx ↦
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos x).le
  have hφ₁_neg : ∀ x ∈ Iic (0 : ℝ), φ₁ x ≤ 0 := by
    have h := nonneg_Iic_of_hasDerivAt_nonpos (f := fun x ↦ -φ₁ x) (f' := fun x ↦ -φ₂ x)
      (fun x ↦ (hd₁ x).neg) (by norm_num [φ₁]) fun x hx ↦ neg_nonpos.mpr (hφ₂_neg x hx)
    exact fun x hx ↦ neg_nonneg.mp (h x hx)
  have hφ_neg := nonneg_Iic_of_hasDerivAt_nonpos hd₀ (by norm_num [φ]) fun x hx ↦ hφ₁_neg x hx
  rcases le_total 0 u with hu | hu
  · exact hφ_pos u hu
  · exact hφ_neg u hu

/-- **Padé–Bernstein exponential inequality**: for every real $u < 3$,
$\exp(u) \le 1 + u + \frac{u^2}{2(1 - u/3)}$. -/
theorem exp_le_one_add_add_sq_div_two_mul_one_sub_div_three {u : ℝ} (hu : u < 3) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - u / 3)) := by
  have hden : 0 < 2 * (1 - u / 3) := by linarith
  have hnum := pade_bernstein_num_nonneg u
  rw [← sub_nonneg]
  have heq : 1 + u + u ^ 2 / (2 * (1 - u / 3)) - Real.exp u =
      (2 + 4 / 3 * u + 1 / 3 * u ^ 2 - (2 - 2 / 3 * u) * Real.exp u) / (2 * (1 - u / 3)) := by
    field_simp [hden.ne']
    ring
  rw [heq]
  exact div_nonneg hnum hden.le

/-- **Bounded-increment Bernstein exponential bound**: if $0 \le c$, $0 \le \eta$, $\eta c < 3$,
and $|x| \le c$, then $\exp(\eta x) \le 1 + \eta x + \frac{\eta^2 c^2}{2(1 - \eta c / 3)}$. -/
theorem exp_mul_le_one_add_mul_add_bernstein {x c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hηc : η * c < 3) (hx : |x| ≤ c) :
    Real.exp (η * x) ≤ 1 + η * x + η ^ 2 * c ^ 2 / (2 * (1 - η * c / 3)) := by
  have hxc : x ≤ c := le_of_abs_le hx
  have hηx_le : η * x ≤ η * c := mul_le_mul_of_nonneg_left hxc hη
  have hηx_lt : η * x < 3 := hηx_le.trans_lt hηc
  have hpade := exp_le_one_add_add_sq_div_two_mul_one_sub_div_three hηx_lt
  have hx_sq : x ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hc])
  have hnum : (η * x) ^ 2 ≤ η ^ 2 * c ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hx_sq (sq_nonneg η)
  have hd1 : 0 < 2 * (1 - η * c / 3) := by linarith
  have hd2 : 0 < 2 * (1 - η * x / 3) := by linarith
  have hd_le : 2 * (1 - η * c / 3) ≤ 2 * (1 - η * x / 3) := by linarith
  have hfrac : (η * x) ^ 2 / (2 * (1 - η * x / 3)) ≤ η ^ 2 * c ^ 2 / (2 * (1 - η * c / 3)) := by
    rw [div_le_div_iff₀ hd2 hd1]
    exact mul_le_mul hnum hd_le hd1.le (by positivity)
  linarith

end BernsteinInequality

/-! ### Conditional exponential moment contraction and multi-step unrolling -/

section ConditionalDrift

/-- If $\exp(\eta Z_0)$ is integrable for $\eta = \mathrm{piecewiseDriftTilt}(c, \beta)$ with
$c > 0$ and $\beta > 0$, $Z_1$ is a.e. strongly measurable, and $|Z_1 - Z_0| \le c$ a.e., then
$\exp(\eta Z_1)$ is integrable. -/
theorem integrable_exp_piecewiseDriftTilt_of_step_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z₀ Z₁ : Ω → ℝ} {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hZ0_int : Integrable (fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z₀ ω)) P)
    (hZ1_meas : AEStronglyMeasurable[mΩ] Z₁ P)
    (hstep_bdd : ∀ᵐ ω ∂P, |Z₁ ω - Z₀ ω| ≤ c) :
    Integrable (fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z₁ ω)) P := by
  set η := piecewiseDriftTilt c β
  have hη : 0 < η := piecewiseDriftTilt_pos hc hβ
  refine (hZ0_int.const_mul (Real.exp (η * c))).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hZ1_meas.const_mul η)) ?_
  filter_upwards [hstep_bdd] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle : Z₁ ω - Z₀ ω ≤ c := le_of_abs_le hω
  nlinarith

/-- **One-step piecewise negative-drift conditional exponential moment bound**: if $Z_0$ is
strongly $m$-measurable with $\exp(\eta Z_0) \in L^1(P)$, $|Z_1 - Z_0| \le c$ $P$-a.e., and
$P[Z_1 - Z_0 \mid m] \le -\beta$ $P$-a.e. on $\{\lambda \le Z_0\}$, then
$P[\exp(\eta Z_1) \mid m] \le \rho \exp(\eta Z_0) + (1 - \rho) D$ $P$-a.e., where
$\eta = \mathrm{piecewiseDriftTilt}(c, \beta)$, $\rho = \mathrm{piecewiseDriftFactor}(c, \beta)$,
and $D = \mathrm{piecewiseDriftBound}(c, \beta, \lambda)$. -/
theorem condExp_exp_piecewise_drift_step_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z₀ Z₁ : Ω → ℝ} {c β lam : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hZ0_meas : StronglyMeasurable[m] Z₀)
    (hZ0_int : Integrable (fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z₀ ω)) P)
    (hZ1_meas : AEStronglyMeasurable[mΩ] Z₁ P)
    (hstep_bdd : ∀ᵐ ω ∂P, |Z₁ ω - Z₀ ω| ≤ c)
    (hdrift : ∀ᵐ ω ∂P, lam ≤ Z₀ ω → P[fun ω' ↦ Z₁ ω' - Z₀ ω' | m] ω ≤ -β) :
    P[fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z₁ ω) | m] ≤ᵐ[P]
      fun ω ↦ piecewiseDriftFactor c β * Real.exp (piecewiseDriftTilt c β * Z₀ ω) +
        (1 - piecewiseDriftFactor c β) * piecewiseDriftBound c β lam := by
  set η := piecewiseDriftTilt c β
  set ρ := piecewiseDriftFactor c β
  set B := piecewiseDriftBound c β lam
  have hη : 0 < η := piecewiseDriftTilt_pos hc hβ
  have hηc : η * c < 3 := piecewiseDriftTilt_mul_lt_three hc hβ
  have hsq : η ^ 2 * c ^ 2 / (2 * (1 - η * c / 3)) = η * β / 2 :=
    piecewiseDriftTilt_sq_mul_div_eq hc hβ
  have hρ_lt1 : ρ < 1 := piecewiseDriftFactor_lt_one hc hβ
  have hρ_exp : ρ < Real.exp (η * c) := piecewiseDriftFactor_lt_exp hc hβ
  have hB_pos : 0 < B := piecewiseDriftBound_pos hc hβ lam
  have h1ρB : (1 - ρ) * B = (Real.exp (η * c) - ρ) * Real.exp (η * lam) := by
    dsimp only [B]
    rw [piecewiseDriftBound_def, mul_div_cancel₀ _ (sub_ne_zero.mpr hρ_lt1.ne')]
  let D : Ω → ℝ := fun ω ↦ Z₁ ω - Z₀ ω
  let f : Ω → ℝ := fun ω ↦ Real.exp (η * Z₀ ω)
  let g : Ω → ℝ := fun ω ↦ Real.exp (η * D ω)
  have hZ0_aemeas : AEStronglyMeasurable[mΩ] Z₀ P := (hZ0_meas.mono hm).aestronglyMeasurable
  have hD_meas : AEStronglyMeasurable[mΩ] D P := hZ1_meas.sub hZ0_aemeas
  have hD_int : Integrable D P :=
    (integrable_const c).mono' hD_meas (hstep_bdd.mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  have hg_int : Integrable g P := by
    refine (integrable_const (Real.exp (η * c))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hD_meas.const_mul η)) ?_
    filter_upwards [hstep_bdd] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_abs_le hω) hη.le)
  have hf_meas : StronglyMeasurable[m] f :=
    Real.continuous_exp.comp_stronglyMeasurable (hZ0_meas.const_mul η)
  have hZ1_int : Integrable (fun ω ↦ Real.exp (η * Z₁ ω)) P :=
    integrable_exp_piecewiseDriftTilt_of_step_bdd hc hβ hZ0_int hZ1_meas hstep_bdd
  have hfg_eq : f * g = fun ω ↦ Real.exp (η * Z₁ ω) := by
    ext ω
    simp only [Pi.mul_apply, f, g, D, ← Real.exp_add]
    congr 1
    ring
  have hpull : P[fun ω ↦ Real.exp (η * Z₁ ω) | m] =ᵐ[P] f * P[g | m] := by
    rw [← hfg_eq]
    exact condExp_mul_of_stronglyMeasurable_left hf_meas (hfg_eq.symm ▸ hZ1_int) hg_int
  have hg_bern_ae : g ≤ᵐ[P] (fun _ ↦ 1 + η * β / 2) + fun ω ↦ η * D ω := by
    filter_upwards [hstep_bdd] with ω hω
    simp only [Pi.add_apply]
    have hb := exp_mul_le_one_add_mul_add_bernstein hc.le hη.le hηc hω
    linarith
  have hg_cond_bern : P[g | m] ≤ᵐ[P] fun ω ↦ (1 + η * β / 2) + η * P[D | m] ω := by
    have hmono := condExp_mono (m := m) hg_int
      ((integrable_const (1 + η * β / 2)).add (hD_int.const_mul η)) hg_bern_ae
    have hlin : P[(fun _ ↦ 1 + η * β / 2) + fun ω ↦ η * D ω | m] =ᵐ[P]
        fun ω ↦ (1 + η * β / 2) + η * P[D | m] ω := by
      filter_upwards [condExp_add (m := m) (integrable_const (1 + η * β / 2)) (hD_int.const_mul η),
        condExp_smul η D m] with ω hadd hsmul
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
      rw [hadd, condExp_const hm]
      exact congrArg ((1 + η * β / 2) + ·) hsmul
    exact hmono.trans_eq hlin
  have hg_cond_max : P[g | m] ≤ᵐ[P] fun _ ↦ Real.exp (η * c) := by
    have hle : g ≤ᵐ[P] fun _ ↦ Real.exp (η * c) := by
      filter_upwards [hstep_bdd] with ω hω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_abs_le hω) hη.le)
    refine (condExp_mono (m := m) hg_int (integrable_const _) hle).trans_eq ?_
    rw [condExp_const hm]
  filter_upwards [hpull, hg_cond_bern, hg_cond_max, hdrift] with ω hpullω hbernω hmaxω hdriftω
  rw [hpullω, Pi.mul_apply]
  have hf_pos : 0 < f ω := Real.exp_pos _
  by_cases hω : lam ≤ Z₀ ω
  · have hd : P[D | m] ω ≤ -β := hdriftω hω
    have hg_le_ρ : P[g | m] ω ≤ ρ := by
      have hηd : η * P[D | m] ω ≤ -(η * β) := by nlinarith
      have hρ_eq : ρ = 1 - η * β / 2 := piecewiseDriftFactor_def c β
      linarith
    have hmul : f ω * P[g | m] ω ≤ ρ * f ω := by nlinarith
    have hadd_pos : 0 < (1 - ρ) * B := mul_pos (sub_pos.mpr hρ_lt1) hB_pos
    linarith
  · push Not at hω
    have hf_le : f ω ≤ Real.exp (η * lam) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hη.le)
    have hmul1 : f ω * P[g | m] ω ≤ f ω * Real.exp (η * c) :=
      mul_le_mul_of_nonneg_left hmaxω hf_pos.le
    have hmul2 : (Real.exp (η * c) - ρ) * f ω ≤ (Real.exp (η * c) - ρ) * Real.exp (η * lam) :=
      mul_le_mul_of_nonneg_left hf_le (sub_pos.mpr hρ_exp).le
    linarith

private lemma integrable_exp_piecewiseDriftTilt_of_filtration
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {c β : ℝ} {k₀ k : ℕ}
    (hc : 0 < c) (hβ : 0 < β)
    (hZ_meas : ∀ j, k₀ ≤ j → j ≤ k → StronglyMeasurable[ℱ j] (Z j))
    (hZ0_int : Integrable (fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z k₀ ω)) P)
    (hstep_bdd : ∀ j, k₀ ≤ j → j < k → ∀ᵐ ω ∂P, |Z (j + 1) ω - Z j ω| ≤ c) :
    ∀ j, k₀ ≤ j → j ≤ k → Integrable (fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z j ω)) P := by
  intro j hj0
  induction j, hj0 using Nat.le_induction with
  | base => intro _; exact hZ0_int
  | succ m hm ih =>
    intro hmk
    exact integrable_exp_piecewiseDriftTilt_of_step_bdd hc hβ (ih (by omega))
      ((hZ_meas (m + 1) (by omega) hmk).mono (ℱ.le (m + 1))).aestronglyMeasurable
      (hstep_bdd m hm (by omega))

/-- **Multi-step piecewise negative-drift conditional exponential moment bound**: for an adapted
process $(Z_j)_{k_0 \le j \le k}$ on a filtered probability space with $|Z_{j+1} - Z_j| \le c$
a.e. and $P[Z_{j+1} - Z_j \mid \mathcal{F}_j] \le -\beta$ a.e. on $\{\lambda \le Z_j\}$ for
$0 < \beta \le c$,
$P[\exp(\eta Z_k) \mid \mathcal{F}_{k_0}] \le D + (\exp(\eta Z_{k_0}) - D)\rho^{k - k_0}$
$P$-a.e. -/
theorem condExp_exp_piecewise_drift_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {c β lam : ℝ} {k₀ k : ℕ}
    (hc : 0 < c) (hβ : 0 < β) (hβc : β ≤ c) (hk : k₀ ≤ k)
    (hZ_meas : ∀ j, k₀ ≤ j → j ≤ k → StronglyMeasurable[ℱ j] (Z j))
    (hZ0_int : Integrable (fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z k₀ ω)) P)
    (hstep_bdd : ∀ j, k₀ ≤ j → j < k → ∀ᵐ ω ∂P, |Z (j + 1) ω - Z j ω| ≤ c)
    (hdrift : ∀ j, k₀ ≤ j → j < k →
      ∀ᵐ ω ∂P, lam ≤ Z j ω → P[fun ω' ↦ Z (j + 1) ω' - Z j ω' | ℱ j] ω ≤ -β) :
    P[fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z k ω) | ℱ k₀] ≤ᵐ[P]
      fun ω ↦ piecewiseDriftBound c β lam +
        (Real.exp (piecewiseDriftTilt c β * Z k₀ ω) - piecewiseDriftBound c β lam) *
          piecewiseDriftFactor c β ^ (k - k₀) := by
  set η := piecewiseDriftTilt c β
  set ρ := piecewiseDriftFactor c β
  set B := piecewiseDriftBound c β lam
  have hρ_pos : 0 < ρ := piecewiseDriftFactor_pos hc hβ hβc
  have : IsFiniteMeasure (P.trim (ℱ.le k₀)) := isFiniteMeasure_trim (ℱ.le k₀)
  revert hZ_meas hstep_bdd hdrift
  induction k, hk using Nat.le_induction with
  | base =>
    intro hZ_meas _ _
    have hf_sm : StronglyMeasurable[ℱ k₀] (fun ω ↦ Real.exp (η * Z k₀ ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable ((hZ_meas k₀ le_rfl le_rfl).const_mul η)
    have heq := condExp_of_stronglyMeasurable (ℱ.le k₀) hf_sm hZ0_int
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [congrFun heq ω, Nat.sub_self, pow_zero]
    linarith
  | succ m hm ih =>
    intro hZ_meas hstep_bdd hdrift
    have : IsFiniteMeasure (P.trim (ℱ.le m)) := isFiniteMeasure_trim (ℱ.le m)
    have hZm_int : Integrable (fun ω ↦ Real.exp (η * Z m ω)) P :=
      integrable_exp_piecewiseDriftTilt_of_filtration hc hβ hZ_meas hZ0_int hstep_bdd
        m hm (by omega)
    have h_ih := ih (fun j hj0 hjm ↦ hZ_meas j hj0 (by omega))
      (fun j hj0 hjm ↦ hstep_bdd j hj0 (by omega))
      (fun j hj0 hjm ↦ hdrift j hj0 (by omega))
    have h_step : P[fun ω ↦ Real.exp (η * Z (m + 1) ω) | ℱ m] ≤ᵐ[P]
        (fun ω ↦ ρ * Real.exp (η * Z m ω)) + fun _ ↦ (1 - ρ) * B :=
      (condExp_exp_piecewise_drift_step_le (m := ℱ m) (ℱ.le m) (lam := lam) hc hβ
        (hZ_meas m hm (by omega)) hZm_int
        ((hZ_meas (m + 1) (by omega) le_rfl).mono (ℱ.le (m + 1))).aestronglyMeasurable
        (hstep_bdd m hm (Nat.lt_succ_self m)) (hdrift m hm (Nat.lt_succ_self m))).mono
        fun _ hω ↦ hω
    have h_tower : P[P[fun ω ↦ Real.exp (η * Z (m + 1) ω) | ℱ m] | ℱ k₀] =ᵐ[P]
        P[fun ω ↦ Real.exp (η * Z (m + 1) ω) | ℱ k₀] :=
      condExp_condExp_of_le (ℱ.mono hm) (ℱ.le m)
    have h_mono := condExp_mono (m := ℱ k₀) integrable_condExp
      ((hZm_int.const_mul ρ).add (integrable_const ((1 - ρ) * B))) h_step
    have h_lin : P[(fun ω ↦ ρ * Real.exp (η * Z m ω)) + fun _ ↦ (1 - ρ) * B | ℱ k₀] =ᵐ[P]
        fun ω ↦ ρ * P[fun ω' ↦ Real.exp (η * Z m ω') | ℱ k₀] ω + (1 - ρ) * B := by
      filter_upwards [condExp_add (m := ℱ k₀) (hZm_int.const_mul ρ)
        (integrable_const ((1 - ρ) * B)),
        condExp_smul ρ (fun ω ↦ Real.exp (η * Z m ω)) (ℱ k₀)] with ω hadd hsmul
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
      rw [hadd, condExp_const (ℱ.le k₀)]
      exact congrArg (· + (1 - ρ) * B) hsmul
    have hsub_succ : m + 1 - k₀ = m - k₀ + 1 := Nat.succ_sub hm
    filter_upwards [h_tower, h_mono, h_lin, h_ih] with ω htow hmon hlinω hihω
    have hmul : ρ * P[fun ω' ↦ Real.exp (η * Z m ω') | ℱ k₀] ω ≤
        ρ * (B + (Real.exp (η * Z k₀ ω) - B) * ρ ^ (m - k₀)) :=
      mul_le_mul_of_nonneg_left hihω hρ_pos.le
    have halg : ρ * (B + (Real.exp (η * Z k₀ ω) - B) * ρ ^ (m - k₀)) + (1 - ρ) * B =
        B + (Real.exp (η * Z k₀ ω) - B) * (ρ ^ (m - k₀) * ρ) := by ring
    rw [← htow, hsub_succ, pow_succ]
    linarith

/-- **Unconditional multi-step piecewise negative-drift exponential moment bound**: integrating
`condExp_exp_piecewise_drift_le` yields
$\int \exp(\eta Z_k)\,dP \le D + (\int \exp(\eta Z_{k_0})\,dP - D)\rho^{k - k_0}$. -/
theorem integral_exp_piecewise_drift_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {c β lam : ℝ} {k₀ k : ℕ}
    (hc : 0 < c) (hβ : 0 < β) (hβc : β ≤ c) (hk : k₀ ≤ k)
    (hZ_meas : ∀ j, k₀ ≤ j → j ≤ k → StronglyMeasurable[ℱ j] (Z j))
    (hZ0_int : Integrable (fun ω ↦ Real.exp (piecewiseDriftTilt c β * Z k₀ ω)) P)
    (hstep_bdd : ∀ j, k₀ ≤ j → j < k → ∀ᵐ ω ∂P, |Z (j + 1) ω - Z j ω| ≤ c)
    (hdrift : ∀ j, k₀ ≤ j → j < k →
      ∀ᵐ ω ∂P, lam ≤ Z j ω → P[fun ω' ↦ Z (j + 1) ω' - Z j ω' | ℱ j] ω ≤ -β) :
    ∫ ω, Real.exp (piecewiseDriftTilt c β * Z k ω) ∂P ≤
      piecewiseDriftBound c β lam +
        ((∫ ω, Real.exp (piecewiseDriftTilt c β * Z k₀ ω) ∂P) - piecewiseDriftBound c β lam) *
          piecewiseDriftFactor c β ^ (k - k₀) := by
  have hcond := condExp_exp_piecewise_drift_le hc hβ hβc hk hZ_meas hZ0_int hstep_bdd hdrift
  set η := piecewiseDriftTilt c β
  set ρ := piecewiseDriftFactor c β
  set B := piecewiseDriftBound c β lam
  have hsub_int : Integrable (fun ω ↦ Real.exp (η * Z k₀ ω) - B) P :=
    hZ0_int.sub (integrable_const B)
  have hrhs_int : Integrable (fun ω ↦ B + (Real.exp (η * Z k₀ ω) - B) * ρ ^ (k - k₀)) P :=
    (integrable_const B).add (hsub_int.mul_const (ρ ^ (k - k₀)))
  have hint_le := integral_mono_ae integrable_condExp hrhs_int hcond
  rw [integral_condExp (ℱ.le k₀)] at hint_le
  have h1 := integral_add (integrable_const B) (hsub_int.mul_const (ρ ^ (k - k₀)))
  have h2 := integral_mul_const (ρ ^ (k - k₀)) (fun ω ↦ Real.exp (η * Z k₀ ω) - B) (μ := P)
  have h3 := integral_sub hZ0_int (integrable_const B)
  simp only [integral_const, probReal_univ, one_smul] at h1 h3
  rw [h1, h2, h3] at hint_le
  exact hint_le

end ConditionalDrift

end ProbabilityTheory
