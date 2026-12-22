module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Complex-Order Riemann–Liouville Fractional Integrals

Develops the $[0, 2\pi)$-branch complex argument and power together with complex-order
Riemann–Liouville fractional integrals on both real intervals $[c, x] \subset \mathbb{R}$ and
directed complex segments $[c, x] \subset \mathbb{C}$:
1. The $[0, 2\pi)$-normalized argument `Complex.argZeroTwoPi` and branch power
   `Complex.cpowArgZeroTwoPi`, with $[0, 2\pi)$ range bounds, special values, positive real
   scaling, exponent additivity, natural-power agreement, and entire exponent dependence.
2. Real-interval complex-order Riemann–Liouville integrals `MeasureTheory.complexRLIntegral` for
   $\mathrm{Re}(\nu) < 0$: linearity, congruence, Cauchy repeated integration, real-order
   compatibility with `MeasureTheory.riemannLiouvilleIntegral`, unit-interval scaling, interval
   integrability, continuity on $[c, T]$, Euler Beta power rules, order-analyticity on
   $\{\nu \in \mathbb{C} \mid \mathrm{Re}(\nu) < 0\}$, and Fubini composition with ordinary
   integration.
3. Complex-segment Riemann–Liouville integrals `Complex.complexSegmentRLIntegral` along
   $y = c + t(x - c)$ ($t \in [0, 1]$), branch factorization, ray scaling, linearity, congruence,
   real-endpoint agreement, and analyticity in $\nu$ on
   $\{\nu \in \mathbb{C} \mid \mathrm{Re}(\nu) < 0\}$.

## Main declarations

- `Complex.argZeroTwoPi`, `Complex.cpowArgZeroTwoPi`: $[0, 2\pi)$-branch argument and power,
  with `Complex.argZeroTwoPi_mem_Ico`, `Complex.cpowArgZeroTwoPi_ofReal_mul`,
  `Complex.cpowArgZeroTwoPi_add`, `Complex.cpowArgZeroTwoPi_natCast`, and
  `Complex.analyticOnNhd_cpowArgZeroTwoPi_right`.
- `MeasureTheory.complexRLIntegral`, `MeasureTheory.complexRLIntegral_neg_succ_nat`,
  `MeasureTheory.complexRLIntegral_neg_ofReal_eq_riemannLiouvilleIntegral`,
  `MeasureTheory.intervalIntegrable_cpow_mul_of_continuousOn`,
  `MeasureTheory.continuousOn_complexRLIntegral`, `MeasureTheory.complexRLIntegral_sub_cpow`,
  `MeasureTheory.complexRLIntegral_const`, `MeasureTheory.analyticOnNhd_complexRLIntegral_order`,
  `MeasureTheory.complexRLIntegral_comp_integral`, `MeasureTheory.integral_complexRLIntegral`:
  real-interval complex-order Riemann–Liouville fractional integral.
- `Complex.complexSegmentRLIntegral`,
  `Complex.complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_integral`,
  `Complex.complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit`,
  `Complex.complexSegmentRLIntegral_ray_apply`,
  `Complex.complexSegmentRLIntegral_ofReal_eq_complexRLIntegral`,
  `Complex.analyticOnNhd_complexSegmentRLIntegral_order`: complex-segment fractional integral.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Normalized $[0, 2\pi)$-Branch Argument and Complex Power -/

namespace Complex

/-- Complex argument normalized to the half-open interval $[0, 2\pi)$. -/
noncomputable def argZeroTwoPi (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Definitional unfolding of `Complex.argZeroTwoPi`. -/
lemma argZeroTwoPi_def (z : ℂ) :
    argZeroTwoPi z = if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi := rfl

/-- `Complex.argZeroTwoPi z` is always nonnegative. -/
theorem argZeroTwoPi_nonneg (z : ℂ) : 0 ≤ argZeroTwoPi z := by
  rw [argZeroTwoPi_def]; split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

/-- `Complex.argZeroTwoPi z` is strictly less than $2\pi$. -/
theorem argZeroTwoPi_lt_two_pi (z : ℂ) : argZeroTwoPi z < 2 * Real.pi := by
  rw [argZeroTwoPi_def]; split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith [not_le.mp h]

/-- `Complex.argZeroTwoPi z` lies in $[0, 2\pi)$. -/
theorem argZeroTwoPi_mem_Ico (z : ℂ) : argZeroTwoPi z ∈ Ico (0 : ℝ) (2 * Real.pi) :=
  ⟨argZeroTwoPi_nonneg z, argZeroTwoPi_lt_two_pi z⟩

@[simp, grind =]
theorem argZeroTwoPi_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : argZeroTwoPi (x : ℂ) = 0 := by
  rw [argZeroTwoPi_def, Complex.arg_ofReal_of_nonneg hx, ite_eq_left le_rfl]

@[simp, grind =]
theorem argZeroTwoPi_zero : argZeroTwoPi 0 = 0 := by
  simpa using argZeroTwoPi_ofReal_of_nonneg (le_refl (0 : ℝ))

@[simp, grind =]
theorem argZeroTwoPi_one : argZeroTwoPi 1 = 0 := by
  simpa using argZeroTwoPi_ofReal_of_nonneg zero_le_one

@[simp, grind =]
theorem argZeroTwoPi_neg_one : argZeroTwoPi (-1) = Real.pi := by
  rw [argZeroTwoPi_def, Complex.arg_neg_one, ite_eq_left Real.pi_pos.le]

@[simp, grind =]
theorem argZeroTwoPi_I : argZeroTwoPi Complex.I = Real.pi / 2 := by
  rw [argZeroTwoPi_def, Complex.arg_I, ite_eq_left (by positivity)]

@[simp, grind =]
theorem argZeroTwoPi_neg_I : argZeroTwoPi (-Complex.I) = 3 * Real.pi / 2 := by
  rw [argZeroTwoPi_def, Complex.arg_neg_I, ite_eq_right (by linarith [Real.pi_pos])]
  ring

/-- When `0 ≤ z.arg`, `Complex.argZeroTwoPi z` coincides with `Complex.arg z`. -/
theorem argZeroTwoPi_eq_arg_of_nonneg {z : ℂ} (hz : 0 ≤ z.arg) : argZeroTwoPi z = z.arg := by
  rw [argZeroTwoPi_def, ite_eq_left hz]

/-- When `z.arg < 0`, `Complex.argZeroTwoPi z = z.arg + 2 * Real.pi`. -/
theorem argZeroTwoPi_eq_arg_add_two_pi_of_neg {z : ℂ} (hz : z.arg < 0) :
    argZeroTwoPi z = z.arg + 2 * Real.pi := by
  rw [argZeroTwoPi_def, ite_eq_right (not_le.mpr hz)]

/-- For negative real $x < 0$, `Complex.argZeroTwoPi (x : ℂ) = Real.pi`. -/
theorem argZeroTwoPi_ofReal_of_neg {x : ℝ} (hx : x < 0) : argZeroTwoPi (x : ℂ) = Real.pi := by
  rw [argZeroTwoPi_def, Complex.arg_ofReal_of_neg hx, ite_eq_left Real.pi_pos.le]

/-- Multiplying by a positive real scalar leaves `Complex.argZeroTwoPi` invariant. -/
theorem argZeroTwoPi_ofReal_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    argZeroTwoPi ((r : ℂ) * z) = argZeroTwoPi z := by
  simp only [argZeroTwoPi_def, Complex.arg_ofReal_mul hr z]

/-- Complex power $z_{[0, 2\pi)}^\nu = \exp(\nu (\log \|z\| + i \arg_{[0, 2\pi)}(z)))$ using the
$[0, 2\pi)$ argument branch (and $0^\nu$ at $z = 0$). -/
noncomputable def cpowArgZeroTwoPi (z ν : ℂ) : ℂ :=
  if z = 0 then (0 : ℂ) ^ ν
  else Complex.exp (ν * ((Real.log ‖z‖ : ℂ) + Complex.I * (argZeroTwoPi z : ℂ)))

/-- Definitional unfolding of `Complex.cpowArgZeroTwoPi`. -/
lemma cpowArgZeroTwoPi_def (z ν : ℂ) :
    cpowArgZeroTwoPi z ν =
      if z = 0 then (0 : ℂ) ^ ν
      else Complex.exp (ν * ((Real.log ‖z‖ : ℂ) + Complex.I * (argZeroTwoPi z : ℂ))) := rfl

@[simp, grind =]
theorem cpowArgZeroTwoPi_zero_exp (z : ℂ) : cpowArgZeroTwoPi z 0 = 1 := by
  rw [cpowArgZeroTwoPi_def]; split_ifs <;> simp

@[simp, grind =]
theorem cpowArgZeroTwoPi_zero_base (ν : ℂ) : cpowArgZeroTwoPi 0 ν = (0 : ℂ) ^ ν := by
  rw [cpowArgZeroTwoPi_def, ite_eq_left rfl]

/-- For positive real $x > 0$, `cpowArgZeroTwoPi (x : ℂ) ν = (x : ℂ) ^ ν`. -/
theorem cpowArgZeroTwoPi_ofReal_of_pos {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    cpowArgZeroTwoPi (x : ℂ) ν = (x : ℂ) ^ ν := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [cpowArgZeroTwoPi_def, ite_eq_right hx_ne, argZeroTwoPi_ofReal_of_nonneg hx.le,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_of_nonneg hx.le,
    Complex.cpow_def_of_ne_zero hx_ne, Complex.ofReal_log hx.le, mul_comm]

/-- For nonnegative real $x \ge 0$, `cpowArgZeroTwoPi (x : ℂ) ν = (x : ℂ) ^ ν`. -/
theorem cpowArgZeroTwoPi_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) (ν : ℂ) :
    cpowArgZeroTwoPi (x : ℂ) ν = (x : ℂ) ^ ν := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [cpowArgZeroTwoPi_def]
  · exact cpowArgZeroTwoPi_ofReal_of_pos hpos ν

@[simp, grind =]
theorem cpowArgZeroTwoPi_one_base (ν : ℂ) : cpowArgZeroTwoPi 1 ν = 1 := by
  simpa using cpowArgZeroTwoPi_ofReal_of_pos zero_lt_one ν

/-- Positive real scaling law: for $r > 0$,
`cpowArgZeroTwoPi (r * z) ν = (r : ℂ) ^ ν * cpowArgZeroTwoPi z ν`. -/
theorem cpowArgZeroTwoPi_ofReal_mul {r : ℝ} (hr : 0 < r) (z ν : ℂ) :
    cpowArgZeroTwoPi ((r : ℂ) * z) ν = (r : ℂ) ^ ν * cpowArgZeroTwoPi z ν := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  by_cases hz : z = 0
  · subst hz
    by_cases hν : ν = 0
    · subst hν; simp
    · simp [cpowArgZeroTwoPi_def, Complex.zero_cpow hν]
  · have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero hr_ne hz
    rw [cpowArgZeroTwoPi_def, ite_eq_right hrz, cpowArgZeroTwoPi_def, ite_eq_right hz,
      argZeroTwoPi_ofReal_mul hr z, norm_mul, Complex.norm_of_nonneg hr.le,
      Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz), Complex.ofReal_add,
      Complex.cpow_def_of_ne_zero hr_ne, Complex.ofReal_log hr.le, ← Complex.exp_add]
    congr 1; ring

/-- Exponent additivity for `cpowArgZeroTwoPi` at nonzero base $z \ne 0$. -/
theorem cpowArgZeroTwoPi_add {z : ℂ} (hz : z ≠ 0) (μ ν : ℂ) :
    cpowArgZeroTwoPi z (μ + ν) = cpowArgZeroTwoPi z μ * cpowArgZeroTwoPi z ν := by
  rw [cpowArgZeroTwoPi_def, ite_eq_right hz, cpowArgZeroTwoPi_def, ite_eq_right hz,
    cpowArgZeroTwoPi_def, ite_eq_right hz, ← Complex.exp_add, add_mul]

/-- At natural exponents $n \in \mathbb{N}$, `cpowArgZeroTwoPi z (n : ℂ) = z ^ n`. -/
theorem cpowArgZeroTwoPi_natCast (z : ℂ) (n : ℕ) :
    cpowArgZeroTwoPi z (n : ℂ) = z ^ n := by
  by_cases hz : z = 0
  · subst hz; simp [cpowArgZeroTwoPi_def, Complex.cpow_natCast]
  · rw [cpowArgZeroTwoPi_def, ite_eq_right hz, exp_natCast_mul]
    congr 1
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz)]
    have hexp_arg : Complex.exp (Complex.I * (argZeroTwoPi z : ℂ)) =
        Complex.exp ((z.arg : ℂ) * Complex.I) := by
      rw [argZeroTwoPi_def]; split_ifs
      · rw [mul_comm]
      · push_cast
        rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one, mul_comm]
    rw [hexp_arg, Complex.norm_mul_exp_arg_mul_I]

@[simp, grind =]
theorem cpowArgZeroTwoPi_one_exp (z : ℂ) : cpowArgZeroTwoPi z 1 = z := by
  simpa using cpowArgZeroTwoPi_natCast z 1

/-- Explicit exponential formula for `cpowArgZeroTwoPi z ν` at $z \ne 0$. -/
theorem cpowArgZeroTwoPi_of_ne_zero {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    cpowArgZeroTwoPi z ν =
      Complex.exp (ν * ((Real.log ‖z‖ : ℂ) + Complex.I * (argZeroTwoPi z : ℂ))) := by
  rw [cpowArgZeroTwoPi_def, ite_eq_right hz]

/-- On the upper half-plane $0 \le \arg(z)$, `cpowArgZeroTwoPi z ν` coincides with `z ^ ν`. -/
theorem cpowArgZeroTwoPi_eq_cpow_of_arg_nonneg {z : ℂ} (hz : 0 ≤ z.arg) (ν : ℂ) :
    cpowArgZeroTwoPi z ν = z ^ ν := by
  by_cases h0 : z = 0
  · subst h0; simp
  · rw [cpowArgZeroTwoPi_of_ne_zero h0, argZeroTwoPi_eq_arg_of_nonneg hz,
      Complex.cpow_def_of_ne_zero h0, Complex.log]
    congr 1; ring

/-- For nonzero $z \ne 0$, `cpowArgZeroTwoPi z ν` is nonzero. -/
theorem cpowArgZeroTwoPi_ne_zero {z : ℂ} (hz : z ≠ 0) (ν : ℂ) : cpowArgZeroTwoPi z ν ≠ 0 := by
  rw [cpowArgZeroTwoPi_def, ite_eq_right hz]; exact Complex.exp_ne_zero _

/-- For nonzero $z \ne 0$, the exponent map $\nu \mapsto z_{[0, 2\pi)}^\nu$ is entire. -/
theorem differentiable_cpowArgZeroTwoPi_right {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ ↦ cpowArgZeroTwoPi z ν) := by
  have heq : (fun ν : ℂ ↦ cpowArgZeroTwoPi z ν) =
      fun ν : ℂ ↦ Complex.exp (ν * ((Real.log ‖z‖ : ℂ) + Complex.I * (argZeroTwoPi z : ℂ))) :=
    funext fun ν ↦ by rw [cpowArgZeroTwoPi_def, ite_eq_right hz]
  rw [heq]; fun_prop

/-- For nonzero $z \ne 0$, $\nu \mapsto z_{[0, 2\pi)}^\nu$ is analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_cpowArgZeroTwoPi_right {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ cpowArgZeroTwoPi z ν) Set.univ :=
  (differentiable_cpowArgZeroTwoPi_right hz).differentiableOn.analyticOnNhd isOpen_univ

end Complex

/-! ### Real-Interval Complex-Order Riemann–Liouville Fractional Integral -/

namespace MeasureTheory

/-- Complex-order left-sided Riemann–Liouville fractional integral on a real interval $[c, x]$:
$D_{c+}^\nu f(x) = \frac{1}{\Gamma(-\nu)} \int_c^x (x - y)^{-\nu - 1} f(y)\,\mathrm{d}y$. -/
noncomputable def complexRLIntegral (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) : ℂ :=
  (Complex.Gamma (-ν))⁻¹ * ∫ y : ℝ in c..x, ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y

/-- Definitional unfolding of `MeasureTheory.complexRLIntegral`. -/
lemma complexRLIntegral_def (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexRLIntegral ν c x f =
      (Complex.Gamma (-ν))⁻¹ * ∫ y : ℝ in c..x, ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y := rfl

@[simp, grind =]
theorem complexRLIntegral_self (ν : ℂ) (c : ℝ) (f : ℝ → ℂ) : complexRLIntegral ν c c f = 0 := by
  simp [complexRLIntegral_def]

@[simp, grind =]
theorem complexRLIntegral_zero (ν : ℂ) (c x : ℝ) : complexRLIntegral ν c x 0 = 0 := by
  simp [complexRLIntegral_def]

/-- Homogeneity of `complexRLIntegral` under left complex multiplication. -/
theorem complexRLIntegral_const_mul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexRLIntegral ν c x (fun y ↦ a * f y) = a * complexRLIntegral ν c x f := by
  rw [complexRLIntegral_def, complexRLIntegral_def, ← mul_assoc, mul_comm a, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- Homogeneity of `complexRLIntegral` under complex scalar multiplication. -/
theorem complexRLIntegral_const_smul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexRLIntegral ν c x (a • f) = a • complexRLIntegral ν c x f :=
  complexRLIntegral_const_mul ν c x a f

@[simp, grind =]
theorem complexRLIntegral_neg (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexRLIntegral ν c x (-f) = -complexRLIntegral ν c x f := by
  simpa using complexRLIntegral_const_smul ν c x (-1) f

/-- Additivity of `complexRLIntegral` for interval-integrable RL integrands. -/
theorem complexRLIntegral_add {ν : ℂ} {c x : ℝ} {f g : ℝ → ℂ}
    (hf : IntervalIntegrable (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y) volume c x)
    (hg : IntervalIntegrable (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-ν - 1) * g y) volume c x) :
    complexRLIntegral ν c x (fun y ↦ f y + g y) =
      complexRLIntegral ν c x f + complexRLIntegral ν c x g := by
  simp only [complexRLIntegral_def, mul_add]
  rw [intervalIntegral.integral_add hf hg, mul_add]

/-- Subtractivity of `complexRLIntegral` for interval-integrable RL integrands. -/
theorem complexRLIntegral_sub {ν : ℂ} {c x : ℝ} {f g : ℝ → ℂ}
    (hf : IntervalIntegrable (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y) volume c x)
    (hg : IntervalIntegrable (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-ν - 1) * g y) volume c x) :
    complexRLIntegral ν c x (fun y ↦ f y - g y) =
      complexRLIntegral ν c x f - complexRLIntegral ν c x g := by
  simp only [complexRLIntegral_def, mul_sub]
  rw [intervalIntegral.integral_sub hf hg, mul_sub]

/-- Congruence of `complexRLIntegral ν c x f` on $(c, x)$ when $c \le x$. -/
theorem complexRLIntegral_congr_Ioo {ν : ℂ} {c x : ℝ} {f g : ℝ → ℂ} (hcx : c ≤ x)
    (h : EqOn f g (Ioo c x)) : complexRLIntegral ν c x f = complexRLIntegral ν c x g := by
  rw [complexRLIntegral_def, complexRLIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr_uIoo fun y hy ↦ ?_
  rw [uIoo_of_le hcx] at hy; rw [h hy]

/-- Congruence of `complexRLIntegral ν c x f` on $[c, x]$ when $c \le x$. -/
theorem complexRLIntegral_congr_Icc {ν : ℂ} {c x : ℝ} {f g : ℝ → ℂ} (hcx : c ≤ x)
    (h : EqOn f g (Icc c x)) : complexRLIntegral ν c x f = complexRLIntegral ν c x g :=
  complexRLIntegral_congr_Ioo hcx (h.mono Ioo_subset_Icc_self)

@[simp, grind =]
theorem complexRLIntegral_neg_one (c x : ℝ) (f : ℝ → ℂ) :
    complexRLIntegral (-1) c x f = ∫ y : ℝ in c..x, f y := by
  simp [complexRLIntegral_def, Complex.Gamma_one]

/-- Cauchy repeated-integration formula at $\nu = -(n + 1)$:
$D_{c+}^{-(n + 1)} f(x) = \frac{1}{n!} \int_c^x (x - y)^n f(y)\,\mathrm{d}y$. -/
theorem complexRLIntegral_neg_succ_nat (n : ℕ) (c x : ℝ) (f : ℝ → ℂ) :
    complexRLIntegral (-((n + 1 : ℕ) : ℂ)) c x f =
      ((n.factorial : ℂ))⁻¹ * ∫ y : ℝ in c..x, ((x - y : ℝ) : ℂ) ^ n * f y := by
  rw [complexRLIntegral_def, neg_neg, Nat.cast_add, Nat.cast_one,
    Complex.Gamma_nat_eq_factorial]
  congr 1
  exact intervalIntegral.integral_congr fun y _ ↦ by
    rw [add_sub_cancel_right, Complex.cpow_natCast]

/-- Compatibility with real-order `MeasureTheory.riemannLiouvilleIntegral` for $c \le x$. -/
theorem complexRLIntegral_neg_ofReal_eq_riemannLiouvilleIntegral {α c x : ℝ} (hcx : c ≤ x)
    (f : ℝ → ℂ) :
    complexRLIntegral (-(α : ℂ)) c x f = riemannLiouvilleIntegral α c f x := by
  rw [complexRLIntegral_def, riemannLiouvilleIntegral_def, neg_neg,
    intervalIntegral.integral_of_le hcx, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hxy : 0 < x - y := sub_pos.mpr hy.2
  rw [Complex.real_smul, Complex.ofReal_div, Complex.Gamma_ofReal, div_eq_mul_inv,
    Complex.ofReal_cpow hxy.le]
  push_cast; ring

/-- Unit-interval change of variables for `complexRLIntegral` when $c < x$. -/
theorem complexRLIntegral_eq_cpow_mul_unit (ν : ℂ) {c x : ℝ} (hcx : c < x) (f : ℝ → ℂ) :
    complexRLIntegral ν c x f =
      (Complex.Gamma (-ν))⁻¹ * ((x - c : ℝ) : ℂ) ^ (-ν) *
        ∫ t : ℝ in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + t * (x - c)) := by
  set L : ℝ := x - c
  have hL : 0 < L := sub_pos.mpr hcx
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [complexRLIntegral_def]
  have hsub := intervalIntegral.integral_comp_add_left
    (f := fun u : ℝ ↦ ((x - u : ℝ) : ℂ) ^ (-ν - 1) * f u) c (a := 0) (b := L)
  rw [add_zero, add_sub_cancel c x] at hsub
  have hmul := intervalIntegral.integral_comp_mul_right
    (f := fun u : ℝ ↦ ((x - (c + u) : ℝ) : ℂ) ^ (-ν - 1) * f (c + u)) (a := 0) (b := 1) hL.ne'
  simp only [zero_mul, one_mul] at hmul
  have hstep : ∫ y : ℝ in c..x, ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y =
      (L : ℂ) * ∫ t : ℝ in (0 : ℝ)..1, ((L * (1 - t) : ℝ) : ℂ) ^ (-ν - 1) * f (c + t * L) := by
    have hsm : (L : ℝ) • ∫ t : ℝ in (0 : ℝ)..1,
          ((x - (c + t * L) : ℝ) : ℂ) ^ (-ν - 1) * f (c + t * L) =
        ∫ u : ℝ in (0 : ℝ)..L, ((x - (c + u) : ℝ) : ℂ) ^ (-ν - 1) * f (c + u) := by
      rw [hmul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    rw [← hsub, ← Complex.real_smul, ← hsm]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [show x - (c + t * L) = L * (1 - t) by dsimp [L]; ring]
  have hpow : (L : ℂ) ^ (-ν) = (L : ℂ) * (L : ℂ) ^ (-ν - 1) := by
    calc (L : ℂ) ^ (-ν) = (L : ℂ) ^ ((1 : ℂ) + (-ν - 1)) := by congr 1; ring
      _ = (L : ℂ) ^ (1 : ℂ) * (L : ℂ) ^ (-ν - 1) := Complex.cpow_add _ _ hL_ne
      _ = (L : ℂ) * (L : ℂ) ^ (-ν - 1) := by rw [Complex.cpow_one]
  rw [hstep, mul_assoc, hpow, mul_assoc (L : ℂ)]
  congr 2; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le zero_le_one] at ht
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [← Complex.cpowArgZeroTwoPi_ofReal_of_pos (mul_pos hL h1t), Complex.ofReal_mul,
    Complex.cpowArgZeroTwoPi_ofReal_mul hL, Complex.cpowArgZeroTwoPi_ofReal_of_pos h1t]; ring

/-- Unit-interval form of `complexRLIntegral` valid for all $c \le x$ when
$\mathrm{Re}(\nu) < 0$. -/
theorem complexRLIntegral_eq_cpow_mul_unit_of_le {ν : ℂ} (hν : ν.re < 0) {c x : ℝ} (hcx : c ≤ x)
    (f : ℝ → ℂ) :
    complexRLIntegral ν c x f =
      (Complex.Gamma (-ν))⁻¹ * ((x - c : ℝ) : ℂ) ^ (-ν) *
        ∫ t : ℝ in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + t * (x - c)) := by
  rcases hcx.eq_or_lt with rfl | hlt
  · have hne : -ν ≠ 0 := fun h ↦ by simp [neg_eq_zero.mp h] at hν
    simp [Complex.zero_cpow hne]
  · exact complexRLIntegral_eq_cpow_mul_unit ν hlt f

private lemma continuousOn_ofReal_sub_cpow_Ioo (z : ℂ) (c x : ℝ) :
    ContinuousOn (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ z) (Ioo c x) :=
  continuousOn_of_forall_continuousAt fun y (hy : y ∈ Ioo c x) ↦
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ z) (f := fun t : ℝ ↦ ((x - t : ℝ) : ℂ))
      (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hy.2))) (by fun_prop)

/-- Interval integrability of $(x - y)^{-\nu - 1} f(y)$ on $[c, x]$ for $\mathrm{Re}(\nu) < 0$,
$c \le x$, and $f$ continuous on $[c, x]$. -/
theorem intervalIntegrable_cpow_mul_of_continuousOn {ν : ℂ} {c x : ℝ} {f : ℝ → ℂ}
    (hν : ν.re < 0) (hcx : c ≤ x) (hf : ContinuousOn f (Icc c x)) :
    IntervalIntegrable (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y) volume c x := by
  rcases hcx.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have h1 : IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ (-ν.re - 1)) volume c x := by
      have h0 := intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := x - c) (r := -ν.re - 1) (by linarith)
      simpa [sub_self] using (h0.comp_sub_left x).symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le]
    refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp h1).mul_const M).mono'
      (((continuousOn_ofReal_sub_cpow_Ioo (-ν - 1) c x).mul
        (hf.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hy.2),
      show (-ν - 1).re = -ν.re - 1 by simp]
    exact mul_le_mul_of_nonneg_left (hM y (Ioo_subset_Icc_self hy))
      (Real.rpow_nonneg (sub_pos.mpr hy.2).le _)

/-- Continuity of $x \mapsto D_{c+}^\nu f(x)$ on $[c, T]$ for $\mathrm{Re}(\nu) < 0$ and $f$
continuous on $[c, T]$. -/
theorem continuousOn_complexRLIntegral {ν : ℂ} {c T : ℝ} {f : ℝ → ℂ}
    (hν : ν.re < 0) (hf : ContinuousOn f (Icc c T)) :
    ContinuousOn (fun x : ℝ ↦ complexRLIntegral ν c x f) (Icc c T) := by
  rcases le_or_gt T c with hle | hlt
  · exact (continuousOn_singleton _ _).mono fun y (hy : y ∈ Icc c T) ↦
      le_antisymm (hy.2.trans hle) hy.1
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hdom : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-ν.re - 1) * M) (Ioo 0 1) := by
      have h0 := intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := 1) (r := -ν.re - 1) (by linarith)
      have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-ν.re - 1)) volume 0 1 := by
        simpa [sub_self] using (h0.comp_sub_left 1).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1).mul_const M
    have hcont_int : ContinuousOn
        (fun x : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1,
          ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + t * (x - c))) (Icc c T) := fun x₀ hx₀ ↦ by
      refine MeasureTheory.continuousWithinAt_of_dominated
        (bound := fun t ↦ (1 - t) ^ (-ν.re - 1) * M) ?_ ?_ hdom ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ((continuousOn_ofReal_sub_cpow_Ioo (-ν - 1) 0 1).mul
          (hf.comp (by fun_prop) fun t ht ↦
            ⟨by nlinarith [ht.1, hx.1], by nlinarith [ht.2, hx.1, hx.2]⟩)).aestronglyMeasurable
          measurableSet_Ioo
      · filter_upwards [self_mem_nhdsWithin] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2),
          show (-ν - 1).re = -ν.re - 1 by simp]
        exact mul_le_mul_of_nonneg_left
          (hM _ ⟨by nlinarith [ht.1, hx.1], by nlinarith [ht.2, hx.1, hx.2]⟩)
          (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact continuousWithinAt_const.mul ((hf _ ⟨by nlinarith [ht.1, hx₀.1],
          by nlinarith [ht.2, hx₀.1, hx₀.2]⟩).comp (by fun_prop) fun x hx ↦
            ⟨by nlinarith [ht.1, hx.1], by nlinarith [ht.2, hx.1, hx.2]⟩)
    have hcont_pow : ContinuousOn (fun x : ℝ ↦ ((x - c : ℝ) : ℂ) ^ (-ν)) (Icc c T) :=
      (Complex.continuous_ofReal_cpow_const (by simp; linarith)).continuousOn.comp
        (by fun_prop) (mapsTo_univ _ _)
    refine (((continuousOn_const (c := (Complex.Gamma (-ν))⁻¹)).mul hcont_pow).mul
      hcont_int).congr fun x hx ↦ ?_
    rw [complexRLIntegral_eq_cpow_mul_unit_of_le hν hx.1,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rfl

/-- Euler Beta power rule for `complexRLIntegral`: for $\mathrm{Re}(\nu) < 0$,
$\mathrm{Re}(b) > -1$, and $c < x$,
$D_{c+}^\nu((y \mapsto (y - c)^b))(x) = \frac{\Gamma(b + 1)}{\Gamma(b - \nu + 1)}
(x - c)^{b - \nu}$. -/
theorem complexRLIntegral_sub_cpow {ν b : ℂ} {c x : ℝ}
    (hν : ν.re < 0) (hb : -1 < b.re) (hcx : c < x) :
    complexRLIntegral ν c x (fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ b) =
      (Complex.Gamma (b + 1) / Complex.Gamma (b - ν + 1)) * ((x - c : ℝ) : ℂ) ^ (b - ν) := by
  have hL : 0 < x - c := sub_pos.mpr hcx
  have hL_ne : ((x - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [complexRLIntegral_eq_cpow_mul_unit ν hcx]
  have hint : ∫ t : ℝ in (0 : ℝ)..1,
        ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * ((c + t * (x - c) - c : ℝ) : ℂ) ^ b =
      ((x - c : ℝ) : ℂ) ^ b * Complex.betaIntegral (b + 1) (-ν) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    rw [show c + t * (x - c) - c = t * (x - c) by ring,
      ← Complex.cpowArgZeroTwoPi_ofReal_of_pos (mul_pos ht.1 hL), Complex.ofReal_mul,
      Complex.cpowArgZeroTwoPi_ofReal_mul ht.1, Complex.cpowArgZeroTwoPi_ofReal_of_pos hL,
      add_sub_cancel_right, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hint, Complex.betaIntegral_eq_Gamma_mul_div (b + 1) (-ν)
    (by simp; linarith) (by simp; linarith), show b + 1 + -ν = b - ν + 1 by ring]
  have hΓ : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpow : ((x - c : ℝ) : ℂ) ^ (-ν) * ((x - c : ℝ) : ℂ) ^ b =
      ((x - c : ℝ) : ℂ) ^ (b - ν) := by
    rw [← Complex.cpow_add _ _ hL_ne]; congr 1; ring
  calc (Complex.Gamma (-ν))⁻¹ * ((x - c : ℝ) : ℂ) ^ (-ν) *
        (((x - c : ℝ) : ℂ) ^ b * (Complex.Gamma (b + 1) * Complex.Gamma (-ν) /
          Complex.Gamma (b - ν + 1)))
      = ((Complex.Gamma (-ν))⁻¹ * Complex.Gamma (-ν)) *
          (Complex.Gamma (b + 1) / Complex.Gamma (b - ν + 1)) *
          (((x - c : ℝ) : ℂ) ^ (-ν) * ((x - c : ℝ) : ℂ) ^ b) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hΓ, one_mul, hpow]

/-- Evaluation of `complexRLIntegral` on a constant function $a \in \mathbb{C}$ for
$\mathrm{Re}(\nu) < 0$ and $c \le x$. -/
theorem complexRLIntegral_const {ν : ℂ} (hν : ν.re < 0) {c x : ℝ} (hcx : c ≤ x) (a : ℂ) :
    complexRLIntegral ν c x (fun _ ↦ a) =
      ((x - c : ℝ) : ℂ) ^ (-ν) / Complex.Gamma (1 - ν) * a := by
  rcases hcx.eq_or_lt with rfl | hlt
  · have hne : -ν ≠ 0 := fun h ↦ by simp [neg_eq_zero.mp h] at hν
    simp [Complex.zero_cpow hne]
  · have h := complexRLIntegral_sub_cpow (b := 0) hν (by norm_num) hlt
    simp only [Complex.cpow_zero, zero_add, Complex.Gamma_one, zero_sub] at h
    have hmul := complexRLIntegral_const_mul ν c x a (fun _ ↦ (1 : ℂ))
    simp only [mul_one] at hmul
    rw [hmul, h, show -ν + 1 = 1 - ν by ring, one_div, inv_mul_eq_div, mul_comm]

private lemma abs_log_mul_rpow_le {u ε p : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hε : 0 < ε) :
    |Real.log u| * u ^ p ≤ ε⁻¹ * u ^ (p - ε) := by
  rw [abs_of_neg (Real.log_neg hu0 hu1)]
  have hneg_log : -Real.log u ≤ ε⁻¹ * u ^ (-ε) := by
    rw [inv_mul_eq_div, le_div_iff₀ hε]
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (-ε))
    rw [Real.log_rpow hu0 (-ε)] at this; linarith
  calc -Real.log u * u ^ p ≤ (ε⁻¹ * u ^ (-ε)) * u ^ p :=
        mul_le_mul_of_nonneg_right hneg_log (Real.rpow_nonneg hu0.le _)
    _ = ε⁻¹ * u ^ (p - ε) := by rw [mul_assoc, ← Real.rpow_add hu0]; congr 2; ring

private lemma differentiableOn_integral_unit_cpow_mul {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 1)) :
    DifferentiableOn ℂ
      (fun ν : ℂ ↦ ∫ t : ℝ in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * g t)
      {ν : ℂ | ν.re < 0} := fun ν₀ (hν₀ : ν₀.re < 0) ↦ by
  set δ : ℝ := -ν₀.re / 2; set ε : ℝ := -ν₀.re / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let F : ℂ → ℝ → ℂ := fun ν t ↦ ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * g t
  let F' : ℂ → ℝ → ℂ := fun ν t ↦
    -(Real.log (1 - t) : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * g t
  let bound : ℝ → ℝ := fun t ↦ ε⁻¹ * M * (1 - t) ^ (-ν₀.re / 4 - 1)
  have hbound_int : IntegrableOn bound (Ioo (0 : ℝ) 1) := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-ν₀.re / 4 - 1)) volume 0 1 := by
      simpa [sub_self] using
        (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := 1) (r := -ν₀.re / 4 - 1) (by linarith)).comp_sub_left 1 |>.symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1).const_mul _
  have hderiv : HasDerivAt (fun ν : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1, F ν t)
      (∫ t in Ioo (0 : ℝ) 1, F' ν₀ t) ν₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ν₀ hδ)
      ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Eventually.of_forall fun ν ↦
        ((continuousOn_ofReal_sub_cpow_Ioo (-ν - 1) 0 1).mul
          (hg.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegrable_cpow_mul_of_continuousOn hν₀ zero_le_one hg)
    · have hlog_cont : ContinuousOn (fun t : ℝ ↦ -(Real.log (1 - t) : ℂ)) (Ioo 0 1) :=
        continuousOn_of_forall_continuousAt fun t (ht : t ∈ Ioo 0 1) ↦
          (ContinuousAt.comp (g := Real.log) (f := fun s : ℝ ↦ 1 - s)
            (Real.continuousAt_log (sub_pos.mpr ht.2).ne') (by fun_prop)).ofReal.neg
      exact ((hlog_cont.mul (continuousOn_ofReal_sub_cpow_Ioo (-ν₀ - 1) 0 1)).mul
        (hg.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht ν hν
      have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t1 : 1 - t < 1 := by linarith [ht.1]
      have hre_le : ν.re ≤ ν₀.re / 2 := by
        have hlt := (abs_lt.mp ((Complex.abs_re_le_norm (ν - ν₀)).trans_lt
          (by simpa [dist_eq_norm] using hν))).2
        dsimp [δ] at hlt; linarith
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos h1t0]
      calc |Real.log (1 - t)| * (1 - t) ^ (-ν - 1).re * ‖g t‖
          ≤ |Real.log (1 - t)| * (1 - t) ^ (-ν₀.re / 2 - 1) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge h1t0 h1t1.le (by simp; linarith)) (abs_nonneg _))
              (hM t (Ioo_subset_Icc_self ht)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg h1t0.le _))
        _ ≤ (ε⁻¹ * (1 - t) ^ (-ν₀.re / 2 - 1 - ε)) * M :=
            mul_le_mul_of_nonneg_right (abs_log_mul_rpow_le h1t0 h1t1 hε) hM0
        _ = ε⁻¹ * M * (1 - t) ^ (-ν₀.re / 4 - 1) := by
            rw [show -ν₀.re / 2 - 1 - ε = -ν₀.re / 4 - 1 by dsimp [ε]; ring]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht ν _
      have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
      refine (((by simpa using (hasDerivAt_id ν).neg.sub_const 1 :
        HasDerivAt (fun w : ℂ ↦ -w - 1) (-1) ν).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr h1t0.ne'))).mul_const (g t)).congr_deriv ?_
      dsimp only [F']; rw [Complex.ofReal_log h1t0.le]; ring
  have heq : (fun ν : ℂ ↦ ∫ t : ℝ in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * g t) =
      fun ν : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1, F ν t :=
    funext fun ν ↦ by rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [heq]; exact hderiv.differentiableAt.differentiableWithinAt

/-- Complex-analyticity of $\nu \mapsto D_{c+}^\nu f(x)$ on $\{\nu \in \mathbb{C} \mid
\mathrm{Re}(\nu) < 0\}$ for $c \le x$ and $f$ continuous on $[c, x]$. -/
theorem analyticOnNhd_complexRLIntegral_order {c x : ℝ} {f : ℝ → ℂ} (hcx : c ≤ x)
    (hf : ContinuousOn f (Icc c x)) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ complexRLIntegral ν c x f) {ν : ℂ | ν.re < 0} := by
  have hopen : IsOpen {ν : ℂ | ν.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  rcases hcx.eq_or_lt with rfl | hlt
  · simp only [complexRLIntegral_self]; exact analyticOnNhd_const
  · refine DifferentiableOn.analyticOnNhd ?_ hopen
    have hg : ContinuousOn (fun t : ℝ ↦ f (c + t * (x - c))) (Icc 0 1) :=
      hf.comp (by fun_prop) fun t ht ↦ ⟨by nlinarith [ht.1, hlt], by nlinarith [ht.2, hlt]⟩
    have hL_ne : ((x - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne'
    have hdiff_G : DifferentiableOn ℂ (fun ν : ℂ ↦ (Complex.Gamma (-ν))⁻¹) {ν : ℂ | ν.re < 0} :=
      (Complex.differentiable_one_div_Gamma.comp differentiable_neg).differentiableOn
    have hdiff_pow : DifferentiableOn ℂ (fun ν : ℂ ↦ ((x - c : ℝ) : ℂ) ^ (-ν))
        {ν : ℂ | ν.re < 0} := fun ν _ ↦
      ((hasDerivAt_id ν).neg.const_cpow (Or.inl hL_ne)).differentiableAt.differentiableWithinAt
    refine ((hdiff_G.mul hdiff_pow).mul (differentiableOn_integral_unit_cpow_mul hg)).congr
      fun ν _ ↦ complexRLIntegral_eq_cpow_mul_unit ν hlt f

private lemma integral_sub_cpow_Ioo {α : ℂ} (hα : α.re < 0) {u x : ℝ} (hux : u < x) :
    (∫ y in Ioo u x, ((x - y : ℝ) : ℂ) ^ (-α - 1)) = (-α)⁻¹ * ((x - u : ℝ) : ℂ) ^ (-α) := by
  have h1 := complexRLIntegral_const hα hux.le (1 : ℂ)
  rw [complexRLIntegral_def, intervalIntegral.integral_of_le hux.le,
    integral_Ioc_eq_integral_Ioo] at h1
  simp only [mul_one] at h1
  have hα_ne : -α ≠ 0 := fun h ↦ by simp [neg_eq_zero.mp h] at hα
  have hG_ne : Complex.Gamma (-α) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hmul := congr_arg (Complex.Gamma (-α) * ·) h1
  rw [mul_inv_cancel_left₀ hG_ne, show 1 - α = -α + 1 by ring,
    Complex.Gamma_add_one (-α) hα_ne] at hmul
  rw [hmul]; field_simp [hα_ne, hG_ne]

private lemma integral_sub_cpow_left_Ioo {α : ℂ} (hα : α.re < 0) {u x : ℝ} (hux : u < x) :
    (∫ y in Ioo u x, ((y - u : ℝ) : ℂ) ^ (-α - 1)) = (-α)⁻¹ * ((x - u : ℝ) : ℂ) ^ (-α) := by
  have h1 := complexRLIntegral_sub_cpow (ν := -1) (b := -α - 1)
    (by norm_num) (by simp; linarith) hux
  rw [complexRLIntegral_neg_one, intervalIntegral.integral_of_le hux.le,
    integral_Ioc_eq_integral_Ioo, sub_add_cancel, sub_neg_eq_add, sub_add_cancel] at h1
  have hα_ne : -α ≠ 0 := fun h ↦ by simp [neg_eq_zero.mp h] at hα
  have hG_ne : Complex.Gamma (-α) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [h1, Complex.Gamma_add_one (-α) hα_ne]; field_simp [hα_ne, hG_ne]

/-- Fubini composition of `complexRLIntegral` with inner ordinary integration:
for $\mathrm{Re}(\alpha) < 0$, $c \le x$, and $h$ continuous on $[c, x]$,
$D_{c+}^\alpha\!\bigl(y \mapsto \int_c^y h(u)\,\mathrm{d}u\bigr)(x) = D_{c+}^{\alpha - 1} h(x)$. -/
theorem complexRLIntegral_comp_integral {α : ℂ} {c x : ℝ} {h : ℝ → ℂ}
    (hα : α.re < 0) (hcx : c ≤ x) (hh : ContinuousOn h (Icc c x)) :
    complexRLIntegral α c x (fun y ↦ ∫ u : ℝ in c..y, h u) = complexRLIntegral (α - 1) c x h := by
  rcases hcx.eq_or_lt with rfl | hlt
  · simp
  · let m : Measure ℝ := volume.restrict (Ioo c x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℂ := S.indicator fun p ↦ ((x - p.1 : ℝ) : ℂ) ^ (-α - 1) * h p.2
    have h1 : Integrable (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-α - 1)) m := by
      have h1' : Integrable (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-α - 1) * (1 : ℂ)) m :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp
          (intervalIntegrable_cpow_mul_of_continuousOn hα hlt.le (f := fun _ ↦ (1 : ℂ))
            continuousOn_const)
      exact h1'.congr (Eventually.of_forall fun y ↦ mul_one _)
    have hK_int : Integrable K (m.prod m) :=
      (h1.mul_prod (hh.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).indicator hS
    have hlhs : ∫ y in Ioo c x, ((x - y : ℝ) : ℂ) ^ (-α - 1) * (∫ u : ℝ in c..y, h u) =
        ∫ y, ∫ u, K (y, u) ∂m ∂m := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hy.2.le),
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases huy : u < y
      · simp [K, S, huy, indicator_of_mem (show u ∈ Ioo c y from ⟨hu.1, huy⟩)]
      · simp [K, S, huy]
    have hrhs : ∫ u, ∫ y, K (y, u) ∂m ∂m =
        (-α)⁻¹ * ∫ u in Ioo c x, ((x - u : ℝ) : ℂ) ^ (-α) * h u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hslice : ∫ y, K (y, u) ∂m =
          ∫ y, (Ioo u x).indicator (fun y ↦ ((x - y : ℝ) : ℂ) ^ (-α - 1) * h u) y ∂m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        by_cases huy : u < y
        · simp [K, S, huy, indicator_of_mem (show y ∈ Ioo u x from ⟨huy, hy.2⟩)]
        · simp [K, S, huy]
      rw [hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
        integral_mul_const, integral_sub_cpow_Ioo hα hu.2]; ring
    have hα_ne : -α ≠ 0 := fun h ↦ by simp [neg_eq_zero.mp h] at hα
    rw [complexRLIntegral_def, complexRLIntegral_def, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, hlhs, integral_integral_swap (f := fun y u ↦ K (y, u)) hK_int,
      hrhs, intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      show -(α - 1) = -α + 1 by ring, show -α + 1 - 1 = -α by ring,
      Complex.Gamma_add_one (-α) hα_ne, mul_inv]; ring

/-- Fubini composition of outer ordinary integration with `complexRLIntegral`:
for $\mathrm{Re}(\alpha) < 0$, $c \le x$, and $h$ continuous on $[c, x]$,
$\int_c^x D_{c+}^\alpha h(y)\,\mathrm{d}y = D_{c+}^{\alpha - 1} h(x)$. -/
theorem integral_complexRLIntegral {α : ℂ} {c x : ℝ} {h : ℝ → ℂ}
    (hα : α.re < 0) (hcx : c ≤ x) (hh : ContinuousOn h (Icc c x)) :
    (∫ y : ℝ in c..x, complexRLIntegral α c y h) = complexRLIntegral (α - 1) c x h := by
  rcases hcx.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    let m : Measure ℝ := volume.restrict (Ioo c x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℂ := S.indicator fun p ↦ ((p.1 - p.2 : ℝ) : ℂ) ^ (-α - 1) * h p.2
    have hK_meas : AEStronglyMeasurable K (m.prod m) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ ((p.1 - p.2 : ℝ) : ℂ) ^ (-α - 1) :=
        (Complex.measurable_ofReal.comp (measurable_fst.sub measurable_snd)).pow_const _
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.2) (m.prod m) := by
        rw [Measure.prod_restrict]
        exact ((hh.mono Ioo_subset_Icc_self).comp continuousOn_snd
          fun _ (hp : _ ∈ Ioo c x ×ˢ Ioo c x) ↦ hp.2).aestronglyMeasurable
          (measurableSet_Ioo.prod measurableSet_Ioo)
      exact hm1.aestronglyMeasurable.mul hm2
    have hK_int : Integrable K (m.prod m) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hint : Integrable ((Ioo u x).indicator fun y ↦
            ((y - u : ℝ) : ℂ) ^ (-α - 1) * h u) m := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
          have hc' : IntervalIntegrable (fun y : ℝ ↦ (y - u) ^ (-α.re - 1)) volume u x := by
            simpa [sub_self] using
              (intervalIntegral.intervalIntegrable_rpow'
                (a := 0) (b := x - u) (r := -α.re - 1) (by linarith)).comp_sub_right u
          refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp hc').mul_const
            ‖h u‖).mono' ((((Complex.measurable_ofReal.comp
              (measurable_id.sub measurable_const)).pow_const _).mul
                measurable_const).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hy.1),
            show (-α - 1).re = -α.re - 1 by simp]
        refine hint.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        by_cases huy : u < y
        · simp [K, S, huy, indicator_of_mem (show y ∈ Ioo u x from ⟨huy, hy.2⟩)]
        · simp [K, S, huy]
      · have : IsFiniteMeasure m := ⟨by simp [m]⟩
        have hswap_meas : AEStronglyMeasurable (fun u : ℝ ↦ ∫ y, ‖K (y, u)‖ ∂m) m :=
          (hK_meas.norm.comp_quasiMeasurePreserving
            Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
        refine (integrable_const (M * ((x - c) ^ (-α.re) / (-α.re)))).mono' hswap_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hslice : ∫ y, ‖K (y, u)‖ ∂m = ‖h u‖ * ∫ y in Ioo u x, (y - u) ^ (-α.re - 1) := by
          have h1 : ∫ y, ‖K (y, u)‖ ∂m =
              ∫ y, (Ioo u x).indicator (fun y ↦ ‖h u‖ * (y - u) ^ (-α.re - 1)) y ∂m := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            by_cases huy : u < y
            · rw [indicator_of_mem (show y ∈ Ioo u x from ⟨huy, hy.2⟩)]
              dsimp only [K]
              rw [indicator_of_mem (show (y, u) ∈ S from huy), norm_mul,
                Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr huy),
                show (-α - 1).re = -α.re - 1 by simp, mul_comm]
            · simp [K, S, huy]
          rw [h1, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le), integral_const_mul]
        have hval : ∫ y in Ioo u x, (y - u) ^ (-α.re - 1) = (x - u) ^ (-α.re) / (-α.re) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
            intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (-α.re - 1)) u, sub_self,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith),
            sub_zero]
        rw [hslice, hval]
        have hpos : 0 < -α.re := neg_pos.mpr hα
        exact mul_le_mul (hM u (Ioo_subset_Icc_self hu))
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (sub_pos.mpr hu.2).le (by linarith [hu.1]) hpos.le) hpos.le)
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) hpos.le)
          ((norm_nonneg (h u)).trans (hM u (Ioo_subset_Icc_self hu)))
    have hlhs : ∫ y in Ioo c x, (∫ u : ℝ in c..y, ((y - u : ℝ) : ℂ) ^ (-α - 1) * h u) =
        ∫ y, ∫ u, K (y, u) ∂m ∂m := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
        ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hy.2.le),
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases huy : u < y
      · simp [K, S, huy, indicator_of_mem (show u ∈ Ioo c y from ⟨hu.1, huy⟩)]
      · simp [K, S, huy]
    have hrhs : ∫ u, ∫ y, K (y, u) ∂m ∂m =
        (-α)⁻¹ * ∫ u in Ioo c x, ((x - u : ℝ) : ℂ) ^ (-α) * h u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hslice : ∫ y, K (y, u) ∂m =
          ∫ y, (Ioo u x).indicator (fun y ↦ ((y - u : ℝ) : ℂ) ^ (-α - 1) * h u) y ∂m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        by_cases huy : u < y
        · simp [K, S, huy, indicator_of_mem (show y ∈ Ioo u x from ⟨huy, hy.2⟩)]
        · simp [K, S, huy]
      rw [hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
        integral_mul_const, integral_sub_cpow_left_Ioo hα hu.2]; ring
    have hα_ne : -α ≠ 0 := fun h ↦ by simp [neg_eq_zero.mp h] at hα
    simp_rw [complexRLIntegral_def]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, hlhs, integral_integral_swap (f := fun y u ↦ K (y, u)) hK_int,
      hrhs, intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      show -(α - 1) = -α + 1 by ring, show -α + 1 - 1 = -α by ring,
      Complex.Gamma_add_one (-α) hα_ne, mul_inv]; ring

end MeasureTheory

/-! ### Complex-Segment Riemann–Liouville Fractional Integral -/

namespace Complex

/-- Complex-order Riemann–Liouville fractional integral along the directed segment
$[c, x] \subset \mathbb{C}$ with branch $\arg(x - c) \in [0, 2\pi)$. -/
noncomputable def complexSegmentRLIntegral (ν c x : ℂ) (f : ℂ → ℂ) : ℂ :=
  if x = c then 0
  else (Complex.Gamma (-ν))⁻¹ * cpowArgZeroTwoPi (x - c) (-ν) *
    ∫ t : ℝ in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c))

/-- Definitional unfolding of `Complex.complexSegmentRLIntegral`. -/
lemma complexSegmentRLIntegral_def (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν c x f =
      if x = c then 0
      else (Complex.Gamma (-ν))⁻¹ * cpowArgZeroTwoPi (x - c) (-ν) *
        ∫ t : ℝ in (0 : ℝ)..1,
          ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c)) := rfl

@[simp, grind =]
theorem complexSegmentRLIntegral_self (ν c : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν c c f = 0 := by simp [complexSegmentRLIntegral_def]

@[simp, grind =]
theorem complexSegmentRLIntegral_zero (ν c x : ℂ) :
    complexSegmentRLIntegral ν c x 0 = 0 := by simp [complexSegmentRLIntegral_def]

/-- Branch-factorized formula for `complexSegmentRLIntegral` when $x \ne c$. -/
theorem complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_integral
    {ν c x : ℂ} (hxc : x ≠ c) (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν c x f =
      (Complex.Gamma (-ν))⁻¹ * cpowArgZeroTwoPi (x - c) (-ν) *
        ∫ t : ℝ in (0 : ℝ)..1,
          ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c)) := by
  rw [complexSegmentRLIntegral_def, ite_eq_right hxc]

/-- Reduction of `complexSegmentRLIntegral` to a unit-interval `complexRLIntegral`. -/
theorem complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit
    {ν c x : ℂ} (hxc : x ≠ c) (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν c x f =
      cpowArgZeroTwoPi (x - c) (-ν) *
        complexRLIntegral ν 0 1 (fun t : ℝ ↦ f (c + (t : ℂ) * (x - c))) := by
  rw [complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_integral hxc, complexRLIntegral_def]; ring

/-- Ray scaling law for `complexSegmentRLIntegral` when $x \ne c$ and $s \ge 0$. -/
theorem complexSegmentRLIntegral_ray_apply {μ c x : ℂ} (hxc : x ≠ c) (f : ℂ → ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    complexSegmentRLIntegral μ c (c + (s : ℂ) * (x - c)) f =
      cpowArgZeroTwoPi (x - c) (-μ) *
        complexRLIntegral μ 0 s (fun t : ℝ ↦ f (c + (t : ℂ) * (x - c))) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  · have hzs : c + (s : ℂ) * (x - c) ≠ c := fun h ↦
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (sub_ne_zero.mpr hxc)
        (by linear_combination h)
    rw [complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_integral hzs,
      complexRLIntegral_eq_cpow_mul_unit μ hs_pos,
      show c + (s : ℂ) * (x - c) - c = (s : ℂ) * (x - c) by ring,
      cpowArgZeroTwoPi_ofReal_mul hs_pos, sub_zero]
    have hint : ∫ t : ℝ in (0 : ℝ)..1,
          ((1 - t : ℝ) : ℂ) ^ (-μ - 1) * f (c + (t : ℂ) * ((s : ℂ) * (x - c))) =
        ∫ t : ℝ in (0 : ℝ)..1,
          ((1 - t : ℝ) : ℂ) ^ (-μ - 1) * f (c + ((0 + t * s : ℝ) : ℂ) * (x - c)) :=
      intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring_nf
    rw [hint]; ring

/-- Homogeneity of `complexSegmentRLIntegral` under left complex multiplication. -/
theorem complexSegmentRLIntegral_const_mul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν c x (fun z ↦ a * f z) = a * complexSegmentRLIntegral ν c x f := by
  by_cases hxc : x = c
  · subst hxc; simp
  · rw [complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit hxc,
      complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit hxc,
      complexRLIntegral_const_mul]; ring

/-- Homogeneity of `complexSegmentRLIntegral` under complex scalar multiplication. -/
theorem complexSegmentRLIntegral_const_smul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν c x (a • f) = a • complexSegmentRLIntegral ν c x f :=
  complexSegmentRLIntegral_const_mul ν c x a f

@[simp, grind =]
theorem complexSegmentRLIntegral_neg (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν c x (-f) = -complexSegmentRLIntegral ν c x f := by
  simpa using complexSegmentRLIntegral_const_smul ν c x (-1) f

/-- Additivity of `complexSegmentRLIntegral`. -/
theorem complexSegmentRLIntegral_add {ν c x : ℂ} {f g : ℂ → ℂ}
    (hf : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c))) volume 0 1)
    (hg : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * g (c + (t : ℂ) * (x - c))) volume 0 1) :
    complexSegmentRLIntegral ν c x (fun z ↦ f z + g z) =
      complexSegmentRLIntegral ν c x f + complexSegmentRLIntegral ν c x g := by
  by_cases hxc : x = c
  · subst hxc; simp
  · simp_rw [complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit hxc]
    rw [complexRLIntegral_add hf hg, mul_add]

/-- Subtractivity of `complexSegmentRLIntegral`. -/
theorem complexSegmentRLIntegral_sub {ν c x : ℂ} {f g : ℂ → ℂ}
    (hf : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c))) volume 0 1)
    (hg : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * g (c + (t : ℂ) * (x - c))) volume 0 1) :
    complexSegmentRLIntegral ν c x (fun z ↦ f z - g z) =
      complexSegmentRLIntegral ν c x f - complexSegmentRLIntegral ν c x g := by
  by_cases hxc : x = c
  · subst hxc; simp
  · simp_rw [complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit hxc]
    rw [complexRLIntegral_sub hf hg, mul_sub]

/-- Congruence of `complexSegmentRLIntegral ν c x f` along the segment $[c, x]$. -/
theorem complexSegmentRLIntegral_congr {ν c x : ℂ} {f g : ℂ → ℂ}
    (h : EqOn f g (segment ℝ c x)) :
    complexSegmentRLIntegral ν c x f = complexSegmentRLIntegral ν c x g := by
  by_cases hxc : x = c
  · subst hxc; simp
  · simp_rw [complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit hxc]
    congr 1
    refine complexRLIntegral_congr_Icc zero_le_one fun t ht ↦ h ?_
    rw [segment_eq_image']; exact ⟨t, ht, by simp [Complex.real_smul]⟩

/-- Agreement of `complexSegmentRLIntegral` with `MeasureTheory.complexRLIntegral` on $c \le x$. -/
theorem complexSegmentRLIntegral_ofReal_eq_complexRLIntegral {ν : ℂ} {c x : ℝ} (hcx : c ≤ x)
    (f : ℂ → ℂ) :
    complexSegmentRLIntegral ν (c : ℂ) (x : ℂ) f =
      complexRLIntegral ν c x (fun y : ℝ ↦ f (y : ℂ)) := by
  rcases hcx.eq_or_lt with rfl | hlt
  · simp
  · have hxc : (x : ℂ) ≠ (c : ℂ) := Complex.ofReal_injective.ne hlt.ne'
    rw [complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_integral hxc,
      complexRLIntegral_eq_cpow_mul_unit ν hlt, ← Complex.ofReal_sub,
      cpowArgZeroTwoPi_ofReal_of_pos (sub_pos.mpr hlt)]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; rfl

/-- Analyticity of $\nu \mapsto \mathrm{complexSegmentRLIntegral}\,\nu\,c\,x\,f$ on
$\{\nu \in \mathbb{C} \mid \mathrm{Re}(\nu) < 0\}$ for $f$ continuous on $[c, x]$. -/
theorem analyticOnNhd_complexSegmentRLIntegral_order {c x : ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (segment ℝ c x)) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ complexSegmentRLIntegral ν c x f) {ν : ℂ | ν.re < 0} := by
  by_cases hxc : x = c
  · subst hxc; simp only [complexSegmentRLIntegral_self]; exact analyticOnNhd_const
  · have hopen : IsOpen {ν : ℂ | ν.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hg : ContinuousOn (fun t : ℝ ↦ f (c + (t : ℂ) * (x - c))) (Icc 0 1) :=
      hf.comp (by fun_prop) fun t ht ↦ by
        rw [segment_eq_image']; exact ⟨t, ht, by simp [Complex.real_smul]⟩
    have hpow : AnalyticOnNhd ℂ (fun ν : ℂ ↦ cpowArgZeroTwoPi (x - c) (-ν)) {ν : ℂ | ν.re < 0} :=
      fun ν _ ↦ (analyticOnNhd_cpowArgZeroTwoPi_right (sub_ne_zero.mpr hxc) (-ν)
        (mem_univ _)).comp analyticAt_id.neg
    refine (hpow.mul (analyticOnNhd_complexRLIntegral_order zero_le_one hg)).congr hopen
      fun ν _ ↦ (complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit hxc f).symm

end Complex
