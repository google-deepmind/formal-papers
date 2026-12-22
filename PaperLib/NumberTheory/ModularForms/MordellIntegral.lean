module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Mordell Integrals and Zwegers' Non-Holomorphic Completion `R(u; τ)`

This module develops Mordell's integral
$$h(u; \tau) = \int_{\mathbb{R}} \frac{e^{\pi i x^2 \tau - 2\pi x u}}{\cosh(\pi x)}\,dx$$
for $u \in \mathbb{C}$ and $\tau \in \mathbb{H}$, together with Zwegers' non-holomorphic
completion function $R(u; \tau)$ (using `TauCeti.Real.erf`), their quasi-periodic transformation
laws, uniqueness via Liouville's theorem, and Zwegers' modular $S$-transformation relating
$R(u/\tau; -1/\tau)$ to $R(u; \tau)$ and $h(u; \tau)$.

## Main declarations

- `ModularForm.mordellIntegrand`, `ModularForm.mordellIntegral`: definition, integrability,
  evenness (`mordellIntegral_neg`), and entireness in $u$ (`differentiable_mordellIntegral`).
- `ModularForm.mordellIntegral_add_one`, `ModularForm.mordellIntegral_add_tau`: the two Mordell
  functional equations under $u \mapsto u + 1$ and $u \mapsto u + \tau$.
- `ModularForm.eq_zero_of_differentiable_quasiperiodic_pow`,
  `ModularForm.eq_zero_of_differentiable_quasiperiodic`,
  `ModularForm.eq_zero_of_differentiable_quasiperiodic_scale`,
  `ModularForm.mordellIntegral_unique`: Liouville uniqueness for entire quasi-periodic functions
  via powers of `UpperHalfPlane.jacobiOddTheta`.
- `ModularForm.zwegersE`, `ModularForm.zwegersRTerm`, `ModularForm.zwegersR`: Zwegers' normalized
  error function $E(x) = \mathrm{erf}(\sqrt{\pi}\,x)$ and non-holomorphic completion $R(u; \tau)$,
  with summability, evenness, elliptic quasi-periodicity, and $T$-transformation.
- `ModularForm.zwegersR_S_transform`, `ModularForm.zwegersR_add_S_transform`: Zwegers' modular
  $S$-transformation expressing $e^{\pi i u^2 / \tau} (-i\tau)^{-1/2} R(u/\tau; -1/\tau)$ as
  $-R(u; \tau) + h(u; \tau)$.
- `ModularForm.two_mul_zwegersR_zero_I`, `ModularForm.mordellIntegral_zero_I_re_pos`,
  `ModularForm.mordellIntegral_zero_I_ne_zero`, `ModularForm.zwegersR_zero_I_ne_zero`: concrete
  non-vacuity witnesses at $u = 0$, $\tau = i$.

## References

* G. Shibukawa, S. Tsuchimi, *A generalization of Zwegers' multivariable $μ$-function*,
  arXiv:2503.11955 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate MatrixGroups Real UpperHalfPlane

namespace ModularForm

/-! ### 1. The Mordell Integral and Its Analytic Properties -/

/-- The integrand of Mordell's integral at `(u, τ)` evaluated at `x : ℝ`:
`cexp (π * I * x ^ 2 * τ - 2 * π * x * u) / Real.cosh (π * x)`. -/
def mordellIntegrand (u : ℂ) (τ : ℍ) (x : ℝ) : ℂ :=
  cexp (π * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * π * (x : ℂ) * u) / (Real.cosh (π * x) : ℂ)

/-- Defining formula for `ModularForm.mordellIntegrand`. -/
theorem mordellIntegrand_def (u : ℂ) (τ : ℍ) (x : ℝ) :
    mordellIntegrand u τ x =
      cexp (π * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * π * (x : ℂ) * u) /
        (Real.cosh (π * x) : ℂ) := by
  rw [mordellIntegrand]

private lemma exp_neg_mul_sq_add_mul_abs_le {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    Real.exp (-a * x ^ 2 + b * |x|) ≤
      Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * x ^ 2) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (a / 2) * (|x| - b / a) ^ 2 := mul_nonneg (half_pos ha).le (sq_nonneg _)
  have ha0 : a ≠ 0 := ha.ne'
  have hid : (a / 2) * (|x| - b / a) ^ 2 =
      b ^ 2 / (2 * a) + -(a / 2) * x ^ 2 - (-a * x ^ 2 + b * |x|) := by
    ring_nf; rw [sq_abs]; field_simp; ring
  linarith

private lemma integrable_exp_neg_mul_sq_add_mul_abs {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 + b * |x|)) := by
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul
    (Real.exp (b ^ 2 / (2 * a)))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_neg_mul_sq_add_mul_abs_le ha b x

private lemma integrable_abs_mul_exp_neg_mul_sq_add_mul_abs {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : ℝ ↦ |x| * Real.exp (-a * x ^ 2 + b * |x|)) := by
  have hbase : Integrable (fun x : ℝ ↦ |x| * Real.exp (-(a / 2) * x ^ 2)) := by
    refine (integrable_mul_exp_neg_mul_sq (half_pos ha)).norm.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  refine (hbase.const_mul (Real.exp (b ^ 2 / (2 * a)))).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (Real.exp_pos _).le)]
  have hle := mul_le_mul_of_nonneg_left (exp_neg_mul_sq_add_mul_abs_le ha b x) (abs_nonneg x)
  linarith

private lemma norm_mordellIntegrand_le (u : ℂ) (τ : ℍ) (x : ℝ) :
    ‖mordellIntegrand u τ x‖ ≤ Real.exp (-(π * τ.im) * x ^ 2 + (2 * π * ‖u‖) * |x|) := by
  rw [mordellIntegrand_def, norm_div, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  refine (div_le_self (Real.exp_pos _).le (Real.one_le_cosh (π * x))).trans
    (Real.exp_le_exp.mpr ?_)
  have hre : (π * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * π * (x : ℂ) * u).re =
      -(π * τ.im) * x ^ 2 - 2 * π * x * u.re := by
    simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, sq]; ring
  rw [hre]
  have h1 : -(x * u.re) ≤ |x| * ‖u‖ := (neg_le_abs _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) (abs_nonneg x))
  nlinarith [Real.pi_pos]

/-- For every `u : ℂ` and `τ : ℍ`, `mordellIntegrand u τ` is integrable on `ℝ`. -/
theorem integrable_mordellIntegrand (u : ℂ) (τ : ℍ) :
    Integrable (fun x : ℝ ↦ mordellIntegrand u τ x) := by
  refine (integrable_exp_neg_mul_sq_add_mul_abs (mul_pos Real.pi_pos τ.im_pos)
    (2 * π * ‖u‖)).mono' ?_ (ae_of_all _ (norm_mordellIntegrand_le u τ))
  refine Continuous.aestronglyMeasurable ?_; unfold mordellIntegrand
  exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

/-- Mordell's integral
`h(u; τ) = ∫ x : ℝ, exp(π i x^2 τ - 2π x u) / cosh(π x) dx` for `u : ℂ` and `τ : ℍ`. -/
def mordellIntegral (u : ℂ) (τ : ℍ) : ℂ :=
  ∫ x : ℝ, mordellIntegrand u τ x

/-- Defining integral formula for `ModularForm.mordellIntegral`. -/
theorem mordellIntegral_def (u : ℂ) (τ : ℍ) :
    mordellIntegral u τ =
      ∫ x : ℝ, cexp (π * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * π * (x : ℂ) * u) /
        (Real.cosh (π * x) : ℂ) := by
  rw [mordellIntegral]; simp_rw [mordellIntegrand_def]

/-- Expression for `ModularForm.mordellIntegral` using `Complex.cosh (π * (x : ℂ))`. -/
theorem mordellIntegral_eq_complex_cosh (u : ℂ) (τ : ℍ) :
    mordellIntegral u τ =
      ∫ x : ℝ, cexp (π * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * π * (x : ℂ) * u) /
        Complex.cosh (π * (x : ℂ)) := by
  rw [mordellIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [Complex.ofReal_cosh, Complex.ofReal_mul])

/-- Mordell's integral is even in `u`: `mordellIntegral (-u) τ = mordellIntegral u τ`. -/
@[simp]
theorem mordellIntegral_neg (u : ℂ) (τ : ℍ) :
    mordellIntegral (-u) τ = mordellIntegral u τ := by
  rw [mordellIntegral_def, mordellIntegral_def, ← MeasureTheory.integral_neg_eq_self]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [Complex.ofReal_neg, mul_neg, neg_sq, neg_mul, neg_neg, Real.cosh_neg])

/-- For fixed `τ : ℍ`, `u ↦ mordellIntegral u τ` is entire on `ℂ`. -/
theorem differentiable_mordellIntegral (τ : ℍ) :
    Differentiable ℂ (fun u ↦ mordellIntegral u τ) := by
  intro u₀
  let S : ℝ := ‖u₀‖ + 1
  let bound : ℝ → ℝ :=
    fun x ↦ 2 * π * |x| * Real.exp (-(π * τ.im) * x ^ 2 + (2 * π * S) * |x|)
  have hbound_int : Integrable bound :=
    ((integrable_abs_mul_exp_neg_mul_sq_add_mul_abs (mul_pos Real.pi_pos τ.im_pos)
      (2 * π * S)).const_mul (2 * π)).congr (ae_of_all _ fun x ↦ by simp [bound]; ring)
  let F' : ℂ → ℝ → ℂ := fun u x ↦ (-2 * π * (x : ℂ)) * mordellIntegrand u τ x
  have hF'_meas : AEStronglyMeasurable (F' u₀) volume := by
    refine Continuous.aestronglyMeasurable ?_; unfold F' mordellIntegrand
    exact (by fun_prop : Continuous fun x : ℝ ↦ (-2 * π * (x : ℂ))).mul
      (Continuous.div (by fun_prop) (by fun_prop) fun x ↦
        Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  have h_bound : ∀ᵐ x ∂volume, ∀ u ∈ Metric.ball u₀ 1, ‖F' u x‖ ≤ bound x := by
    refine ae_of_all _ fun x u hu ↦ ?_
    have huS : ‖u‖ ≤ S := by
      rw [Metric.mem_ball, dist_eq_norm] at hu; linarith [norm_sub_norm_le u u₀]
    calc ‖F' u x‖ = 2 * π * |x| * ‖mordellIntegrand u τ x‖ := by
          rw [norm_mul, show (-2 : ℂ) * π * (x : ℂ) = (((-2 * π * x : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_neg (by linarith [Real.pi_pos]), abs_of_pos Real.pi_pos]; ring
      _ ≤ 2 * π * |x| * Real.exp (-(π * τ.im) * x ^ 2 + (2 * π * ‖u‖) * |x|) :=
          mul_le_mul_of_nonneg_left (norm_mordellIntegrand_le u τ x) (by positivity)
      _ ≤ bound x := by dsimp [bound]; gcongr
  have h_diff : ∀ᵐ x ∂volume, ∀ u ∈ Metric.ball u₀ 1,
      HasDerivAt (fun w ↦ mordellIntegrand w τ x) (F' u x) u := by
    refine ae_of_all _ fun x u _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ π * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * π * (x : ℂ) * w)
        (-2 * π * (x : ℂ)) u := by
      convert ((hasDerivAt_id u).const_mul (2 * π * (x : ℂ))).const_sub
        (π * I * (x : ℂ) ^ 2 * (τ : ℂ)) using 1 <;> [ext w; ring]; rfl
    convert hlin.cexp.div_const (Real.cosh (π * x) : ℂ) using 1
    · ext w; exact (mordellIntegrand_def w τ x).symm
    · dsimp [F']; rw [mordellIntegrand_def, div_eq_mul_inv]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ one_pos)
    (Eventually.of_forall fun u ↦ (integrable_mordellIntegrand u τ).aestronglyMeasurable)
    (integrable_mordellIntegrand u₀ τ) hF'_meas h_bound hbound_int h_diff).2.differentiableAt

/-! ### 2. Functional Equations of the Mordell Integral -/

/-- The principal half-power `z ^ (1 / 2 : ℂ)` coincides with `Complex.sqrt z` for all `z : ℂ`. -/
theorem cpow_half_eq_sqrt (z : ℂ) : z ^ (1 / 2 : ℂ) = Complex.sqrt z := by
  rw [Complex.sqrt, one_div]

/-- For every `τ : ℍ`, `(-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = Complex.sqrt (-I * (τ : ℂ))`. -/
theorem cpow_half_neg_I_mul_eq_sqrt (τ : ℍ) :
    (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = Complex.sqrt (-I * (τ : ℂ)) :=
  cpow_half_eq_sqrt _

/-- First Mordell functional equation under `u ↦ u + 1`:
`h(u; τ) + h(u + 1; τ) = (2 / (-I * τ) ^ (1 / 2)) * exp(π i / τ * (u + 1 / 2)^2)`. -/
theorem mordellIntegral_add_one (u : ℂ) (τ : ℍ) :
    mordellIntegral u τ + mordellIntegral (u + 1) τ =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * cexp (π * I / (τ : ℂ) * (u + 1 / 2) ^ 2) := by
  rw [mordellIntegral, mordellIntegral,
    ← integral_add (integrable_mordellIntegrand u τ) (integrable_mordellIntegrand (u + 1) τ)]
  have hsum : ∀ x : ℝ, mordellIntegrand u τ x + mordellIntegrand (u + 1) τ x =
      2 * cexp ((π * I * (τ : ℂ)) * (x : ℂ) ^ 2 + (-2 * π * (u + 1 / 2)) * (x : ℂ) + 0) := by
    intro x
    have hcosh_ne : (Real.cosh (π * x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hcosh_eq : cexp (π * (x : ℂ)) + cexp (-π * (x : ℂ)) = 2 * (Real.cosh (π * x) : ℂ) := by
      rw [Complex.ofReal_cosh, Complex.ofReal_mul, Complex.two_cosh]; ring_nf
    rw [mordellIntegrand_def, mordellIntegrand_def, ← add_div, div_eq_iff hcosh_ne]
    calc _ = cexp (π * I * (τ : ℂ) * (x : ℂ) ^ 2 - 2 * π * (u + 1 / 2) * (x : ℂ)) *
            (cexp (π * (x : ℂ)) + cexp (-π * (x : ℂ))) := by
          rw [mul_add (cexp _), ← Complex.exp_add, ← Complex.exp_add]; congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [hcosh_eq]; simp only [add_zero]; ring
  simp_rw [hsum, MeasureTheory.integral_const_mul]
  have hb : (π * I * (τ : ℂ)).re < 0 := by
    rw [show (π * I * (τ : ℂ)).re = -(π * τ.im) by simp [Complex.mul_re]]
    linarith [mul_pos Real.pi_pos τ.im_pos]
  rw [integral_cexp_quadratic hb (-2 * π * (u + 1 / 2)) 0]
  have harg : (-I * (τ : ℂ)).arg ≠ π := (Complex.mem_slitPlane_iff_arg.mp
    (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using τ.im_pos)))).1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcpow : ((π : ℂ) / -(π * I * (τ : ℂ))) ^ (1 / 2 : ℂ) =
      1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
    have hdiv : (π : ℂ) / -(π * I * (τ : ℂ)) = (-I * (τ : ℂ))⁻¹ := by
      rw [show -(π * I * (τ : ℂ)) = (π : ℂ) * (-I * (τ : ℂ)) by ring]; field_simp [hpi]
    rw [hdiv, Complex.inv_cpow _ _ harg, ← one_div]
  have hexp : cexp ((0 : ℂ) - (-2 * π * (u + 1 / 2)) ^ 2 / (4 * (π * I * (τ : ℂ)))) =
      cexp (π * I / (τ : ℂ) * (u + 1 / 2) ^ 2) := by
    have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    congr 1; field_simp; ring_nf; simp [Complex.I_sq]; ring
  rw [hcpow, hexp]; ring

private lemma cosh_pi_mul_ne_zero_of_im_mem_Icc {z : ℂ} (hz : z.im ∈ Icc (0 : ℝ) 1)
    (hz0 : z ≠ I / 2) : Complex.cosh (π * z) ≠ 0 := by
  intro hcosh
  have hsum0 : cexp (π * z) + cexp (-(π * z)) = 0 := by rw [← Complex.two_cosh, hcosh, mul_zero]
  have hexp : cexp (2 * (π * z) - π * I) = 1 := by
    have h2 : cexp (2 * (π * z)) = -1 := by
      rw [two_mul, Complex.exp_add]
      conv_lhs => arg 1; rw [eq_neg_of_add_eq_zero_left hsum0]
      rw [neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [Complex.exp_sub, h2, Complex.exp_pi_mul_I, div_self (by norm_num)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hk' : (z : ℂ) = ((k : ℂ) + 1 / 2) * I := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    linear_combination (1 / 2 : ℂ) * hk
  have him : z.im = (k : ℝ) + 1 / 2 := by rw [hk']; simp
  have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith [him ▸ hz.1] : (-1 : ℝ) < k)
  have hk_lt : k < 1 := by exact_mod_cast (by linarith [him ▸ hz.2] : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  apply hz0; rw [hk', hk0]; simp [div_eq_mul_inv]; ring

private lemma norm_cosh_pi_add_mul_I_ge {x y : ℝ} (hx : 1 ≤ |x|) :
    (1 / 2 : ℝ) ≤ ‖Complex.cosh (π * ((x : ℂ) + (y : ℂ) * I))‖ := by
  have hre : (π * ((x : ℂ) + (y : ℂ) * I)).re = π * x := by simp
  rw [show ‖Complex.cosh (π * ((x : ℂ) + (y : ℂ) * I))‖ =
      ‖cexp (π * ((x : ℂ) + (y : ℂ) * I)) + cexp (-(π * ((x : ℂ) + (y : ℂ) * I)))‖ / 2 by
    rw [← Complex.two_cosh, norm_mul, Complex.norm_ofNat]; ring]
  rcases le_or_gt 0 x with hx0 | hx0
  · have htri := norm_sub_norm_le (cexp (π * ((x : ℂ) + (y : ℂ) * I)))
      (-cexp (-(π * ((x : ℂ) + (y : ℂ) * I))))
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_exp, Complex.neg_re, hre] at htri
    have hpx : 1 ≤ π * x := by
      nlinarith [Real.pi_gt_three, show 1 ≤ x by simpa [abs_of_nonneg hx0] using hx]
    linarith [Real.add_one_le_exp (π * x), Real.exp_le_one_iff.mpr (by linarith : -(π * x) ≤ 0)]
  · have htri := norm_sub_norm_le (cexp (-(π * ((x : ℂ) + (y : ℂ) * I))))
      (-cexp (π * ((x : ℂ) + (y : ℂ) * I)))
    simp only [sub_neg_eq_add, norm_neg, add_comm, Complex.norm_exp, Complex.neg_re, hre] at htri
    have hpx : 1 ≤ -(π * x) := by
      nlinarith [Real.pi_gt_three, show 1 ≤ -x by simpa [abs_of_neg hx0] using hx]
    linarith [Real.add_one_le_exp (-(π * x)), Real.exp_le_one_iff.mpr (by linarith : π * x ≤ 0)]

private lemma mordell_rect_vert_bound (u : ℂ) (τ : ℍ) {x y : ℝ}
    (hx : 1 ≤ |x|) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖cexp (π * I * ((x : ℂ) + (y : ℂ) * I) ^ 2 * (τ : ℂ) -
        2 * π * ((x : ℂ) + (y : ℂ) * I) * u) /
      Complex.cosh (π * ((x : ℂ) + (y : ℂ) * I))‖ ≤
      2 * Real.exp (-(π * τ.im) * x ^ 2 + 2 * π * (|τ.re| + |u.re|) * |x| +
        (π * τ.im + 2 * π * |u.im|)) := by
  rw [norm_div, Complex.norm_exp]
  have hnum_le : (π * I * ((x : ℂ) + (y : ℂ) * I) ^ 2 * (τ : ℂ) -
        2 * π * ((x : ℂ) + (y : ℂ) * I) * u).re ≤ -(π * τ.im) * x ^ 2 +
        2 * π * (|τ.re| + |u.re|) * |x| + (π * τ.im + 2 * π * |u.im|) := by
    have hre : (π * I * ((x : ℂ) + (y : ℂ) * I) ^ 2 * (τ : ℂ) -
        2 * π * ((x : ℂ) + (y : ℂ) * I) * u).re = -(π * τ.im) * x ^ 2 -
        2 * π * (y * τ.re + u.re) * x + (π * τ.im * y ^ 2 + 2 * π * y * u.im) := by
      simp [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, sq]
      ring
    rw [hre]
    have hy0 : 0 ≤ y := hy.1; have hy1 : y ≤ 1 := hy.2
    have habs : |y * τ.re + u.re| ≤ |τ.re| + |u.re| := (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_of_le_one_left (abs_nonneg _) hy1) le_rfl)
    have hprod : -((y * τ.re + u.re) * x) ≤ (|τ.re| + |u.re|) * |x| :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg x))
    have hlin1 : -(2 * π * (y * τ.re + u.re) * x) ≤ 2 * π * (|τ.re| + |u.re|) * |x| := by
      nlinarith [Real.pi_pos]
    have hlin2 : π * τ.im * y ^ 2 ≤ π * τ.im := by
      nlinarith [mul_pos Real.pi_pos τ.im_pos, show y ^ 2 ≤ 1 by nlinarith]
    have hyu : y * u.im ≤ |u.im| := (le_abs_self _).trans
      (by rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_of_le_one_left (abs_nonneg _) hy1)
    nlinarith [Real.pi_pos]
  refine (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hnum_le) (by norm_num)
    (norm_cosh_pi_add_mul_I_ge hx)).trans_eq (by ring)

/-- Second Mordell functional equation under `u ↦ u + τ`:
`h(u; τ) + exp(-2π i u - π i τ) * h(u + τ; τ) = 2 * exp(-π i u - π i τ / 4)`. -/
theorem mordellIntegral_add_tau (u : ℂ) (τ : ℍ) :
    mordellIntegral u τ + cexp (-2 * π * I * u - π * I * (τ : ℂ)) * mordellIntegral (u + τ) τ =
      2 * cexp (-π * I * u - π * I * (τ : ℂ) / 4) := by
  let N : ℂ → ℂ := fun z ↦ cexp (π * I * z ^ 2 * (τ : ℂ) - 2 * π * z * u)
  let D : ℂ → ℂ := fun z ↦ Complex.cosh (π * z)
  let z₀ : ℂ := I / 2
  let F : ℂ → ℂ := fun z ↦ N z / dslope D z₀ z
  have hz₀_re : z₀.re = 0 := by simp [z₀]
  have hz₀_im : z₀.im = 1 / 2 := by simp [z₀]
  have hN_diff : Differentiable ℂ N := (((differentiable_pow 2).const_mul (π * I)).mul_const
    (τ : ℂ) |>.sub ((differentiable_id.const_mul (2 * (π : ℂ))).mul_const u)).cexp
  have hD_diff : Differentiable ℂ D :=
    Complex.differentiable_cosh.comp (differentiable_id.const_mul _)
  have hDz₀ : D z₀ = 0 := by
    simp only [D, z₀]
    rw [show (π : ℂ) * (I / 2) = (((Real.pi / 2 : ℝ) : ℂ)) * I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hD_deriv : HasDerivAt D (π * I) z₀ := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (π : ℂ) * z) π z₀ := by
      simpa using (hasDerivAt_id z₀).const_mul (π : ℂ)
    convert (Complex.hasDerivAt_cosh ((π : ℂ) * z₀)).comp z₀ h1 using 1
    · ext z; rfl
    · rw [show (π : ℂ) * z₀ = (((Real.pi / 2 : ℝ) : ℂ)) * I by dsimp [z₀]; push_cast; ring,
        Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, one_mul]
      ring
  have hdslope_ne : ∀ z : ℂ, z.im ∈ Icc (0 : ℝ) 1 → dslope D z₀ z ≠ 0 := fun z hz ↦ by
    by_cases hzz : z = z₀
    · subst hzz; rw [dslope_same, hD_deriv.deriv]; simp [Real.pi_ne_zero, I_ne_zero]
    · rw [dslope_of_ne _ hzz, slope_def_field, hDz₀, sub_zero]
      exact div_ne_zero (cosh_pi_mul_ne_zero_of_im_mem_Icc hz hzz) (sub_ne_zero.mpr hzz)
  have hF_inv_eq : ∀ z : ℂ, z ≠ z₀ → (z - z₀)⁻¹ • F z = N z / D z := fun z hzz ↦ by
    simp only [F, smul_eq_mul, dslope_of_ne _ hzz, slope_def_field, hDz₀, sub_zero]
    rw [div_div_eq_mul_div, mul_comm (N z), mul_div_assoc,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hzz)]
  let rectInt : ℝ → ℂ := fun R ↦
    (∫ x : ℝ in (-R)..R, N (x : ℂ) / D (x : ℂ)) -
      (∫ x : ℝ in (-R)..R, N ((x : ℂ) + I) / D ((x : ℂ) + I)) +
      I * (∫ y : ℝ in (0 : ℝ)..1, N ((R : ℂ) + (y : ℂ) * I) / D ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (0 : ℝ)..1, N ((-R : ℂ) + (y : ℂ) * I) / D ((-R : ℂ) + (y : ℂ) * I))
  have hrect_eq : ∀ R : ℝ, 0 < R →
      rectInt R = 2 * cexp (-π * I * u - π * I * (τ : ℂ) / 4) := fun R hR ↦ by
    have hcauchy := Complex.integral_boundary_rect_sub_inv_smul (F := F)
      (a := -R) (b := R) (c := 0) (d := 1) (s₀ := z₀)
      (by linarith [hz₀_re]) (by linarith [hz₀_re]) (by linarith [hz₀_im])
      (by linarith [hz₀_im]) fun z hz ↦
      (hN_diff z).div ((hD_diff.analyticAt z).dslope z₀).differentiableAt (hdslope_ne z hz.2)
    have hb0 : ∀ x : ℝ, ((x : ℂ) + ((0 : ℝ) : ℂ) * I - z₀)⁻¹ • F ((x : ℂ) + ((0 : ℝ) : ℂ) * I) =
        N (x : ℂ) / D (x : ℂ) := fun x ↦ by
      simpa using hF_inv_eq _ fun h ↦ by have := congrArg Complex.im h; simp [hz₀_im] at this
    have hb1 : ∀ x : ℝ, ((x : ℂ) + ((1 : ℝ) : ℂ) * I - z₀)⁻¹ • F ((x : ℂ) + ((1 : ℝ) : ℂ) * I) =
        N ((x : ℂ) + I) / D ((x : ℂ) + I) := fun x ↦ by
      simpa using hF_inv_eq _ fun h ↦ by have := congrArg Complex.im h; simp [hz₀_im] at this
    have hvr : ∀ y : ℝ, ((R : ℂ) + (y : ℂ) * I - z₀)⁻¹ • F ((R : ℂ) + (y : ℂ) * I) =
        N ((R : ℂ) + (y : ℂ) * I) / D ((R : ℂ) + (y : ℂ) * I) := fun y ↦
      hF_inv_eq _ fun h ↦ by have := congrArg Complex.re h; simp [hz₀_re] at this; linarith
    have hvl : ∀ y : ℝ, (((-R : ℝ) : ℂ) + (y : ℂ) * I - z₀)⁻¹ •
        F (((-R : ℝ) : ℂ) + (y : ℂ) * I) =
        N ((-R : ℂ) + (y : ℂ) * I) / D ((-R : ℂ) + (y : ℂ) * I) := fun y ↦ by
      simpa [Complex.ofReal_neg] using hF_inv_eq _ fun h ↦ by
        have := congrArg Complex.re h; simp [hz₀_re] at this; linarith
    simp_rw [hb0, hb1, hvr, hvl] at hcauchy
    have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
    have hrhs : (2 * (π : ℂ) * I) • F z₀ = 2 * cexp (-π * I * u - π * I * (τ : ℂ) / 4) := by
      simp only [F, smul_eq_mul, dslope_same, hD_deriv.deriv]
      have hpi_I : (π : ℂ) * I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
      rw [show 2 * (π : ℂ) * I * (N z₀ / (π * I)) = 2 * N z₀ by field_simp [hpi_I]]
      dsimp [N, z₀]; congr 2; linear_combination (π * I * (τ : ℂ) / 4) * hI2
    simpa [rectInt, smul_eq_mul] using hcauchy.trans hrhs
  have hbot : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, N (x : ℂ) / D (x : ℂ))
      atTop (𝓝 (mordellIntegral u τ)) := by
    rw [mordellIntegral_eq_complex_cosh]
    exact intervalIntegral_tendsto_integral ((integrable_mordellIntegrand u τ).congr
      (ae_of_all _ fun x ↦ by simp [mordellIntegrand_def, N, D, Complex.ofReal_cosh,
        Complex.ofReal_mul])) tendsto_neg_atTop_atBot tendsto_id
  have htop_eq : ∀ x : ℝ, N ((x : ℂ) + I) / D ((x : ℂ) + I) =
      -cexp (-2 * π * I * u - π * I * (τ : ℂ)) * mordellIntegrand (u + τ) τ x := fun x ↦ by
    have hD_add : D ((x : ℂ) + I) = -(Real.cosh (π * x) : ℂ) := by
      simp only [D, mul_add]
      rw [Complex.cosh_add_pi_mul_I, Complex.ofReal_cosh, Complex.ofReal_mul]
    have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
    have hN_add : N ((x : ℂ) + I) = cexp (-2 * π * I * u - π * I * (τ : ℂ)) *
        cexp (π * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * π * (x : ℂ) * (u + τ)) := by
      simp only [N, ← Complex.exp_add]; congr 1
      linear_combination (2 * π * (x : ℂ) * (τ : ℂ) + π * I * (τ : ℂ)) * hI2
    rw [hD_add, hN_add, mordellIntegrand_def]; ring
  have htop : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, N ((x : ℂ) + I) / D ((x : ℂ) + I))
      atTop (𝓝 (-cexp (-2 * π * I * u - π * I * (τ : ℂ)) * mordellIntegral (u + τ) τ)) := by
    simp_rw [htop_eq, intervalIntegral.integral_const_mul]; rw [mordellIntegral]
    exact (intervalIntegral_tendsto_integral (integrable_mordellIntegrand (u + τ) τ)
      tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have h_vert_decay : ∀ s : ℝ, (s = 1 ∨ s = -1) → Tendsto (fun R : ℝ ↦
      ∫ y : ℝ in (0 : ℝ)..1, N ((s * R : ℂ) + (y : ℂ) * I) / D ((s * R : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := fun s hs ↦ by
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    let env : ℝ → ℝ := fun R ↦ 2 * Real.exp (-(π * τ.im) * R ^ 2 +
      2 * π * (|τ.re| + |u.re|) * R + (π * τ.im + 2 * π * |u.im|))
    have henv : Tendsto env atTop (𝓝 0) := by
      have hlin : Tendsto (fun R : ℝ ↦
          R * (-(π * τ.im) * R + 2 * π * (|τ.re| + |u.re|))) atTop atBot :=
        tendsto_id.atTop_mul_atBot₀ (Tendsto.atBot_add ((tendsto_const_mul_atBot_of_neg
          (by linarith [mul_pos Real.pi_pos τ.im_pos])).mpr tendsto_id) tendsto_const_nhds)
      have hexp_lim : Tendsto (fun R : ℝ ↦ -(π * τ.im) * R ^ 2 + 2 * π * (|τ.re| + |u.re|) * R +
          (π * τ.im + 2 * π * |u.im|)) atTop atBot := by
        convert hlin.atBot_add (tendsto_const_nhds (x := π * τ.im + 2 * π * |u.im|)) using 1
        ext R; ring
      simpa [env] using (Real.tendsto_exp_atBot.comp hexp_lim).const_mul 2
    refine squeeze_zero_norm' ?_ henv
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 ≤ R := by linarith
    have habs_sR : 1 ≤ |s * R| := by rwa [abs_mul, habs_s, one_mul, abs_of_nonneg hR0]
    have hnorm_le : ∀ y ∈ uIoc (0 : ℝ) 1,
        ‖N ((s * R : ℂ) + (y : ℂ) * I) / D ((s * R : ℂ) + (y : ℂ) * I)‖ ≤ env R := fun y hy ↦ by
      simpa [env, N, D, mul_pow, hs2, abs_mul, habs_s, abs_of_nonneg hR0] using
        mordell_rect_vert_bound u τ habs_sR
          (Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hy))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hnorm_le
  have hconst : Tendsto rectInt atTop (𝓝 (2 * cexp (-π * I * u - π * I * (τ : ℂ) / 4))) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨1, fun R hR ↦ (hrect_eq R (by linarith)).symm⟩)
  linear_combination tendsto_nhds_unique (((hbot.sub htop).add (by
    simpa using (h_vert_decay 1 (Or.inl rfl)).const_mul I)).sub (by
    simpa [neg_mul] using (h_vert_decay (-1) (Or.inr rfl)).const_mul I)) hconst

/-! ### 3. Quasi-Periodic Uniqueness via Liouville's Theorem -/

/-- General Liouville uniqueness for entire quasi-periodic functions: if `g : ℂ → ℂ` is entire,
`g (u + 1) = ε₁ * g u` with `ε₁ ^ 2 = 1`, and `g (u + ω) = c₂ * exp(2π i m u + b) * g u`
for some `m > 0`, `ω : ℍ`, `c₂ ≠ 0`, `b : ℂ`, then `g ≡ 0`. -/
theorem eq_zero_of_differentiable_quasiperiodic_pow {m : ℕ} (hm : 0 < m) {ω : ℍ}
    {ε₁ c₂ b : ℂ} (hε₁ : ε₁ ^ 2 = 1) (hc₂ : c₂ ≠ 0) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h1 : ∀ u : ℂ, g (u + 1) = ε₁ * g u)
    (h2 : ∀ u : ℂ, g (u + (ω : ℂ)) = c₂ * cexp (2 * π * I * (m : ℂ) * u + b) * g u) :
    ∀ u : ℂ, g u = 0 := by
  let denomC : ℂ := 2 * π * I * (m : ℂ)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdenomC : denomC ≠ 0 := by simp [denomC, Real.pi_ne_zero, I_ne_zero, hm.ne']
  let rhsC : ℂ := (c₂ * (-1 : ℂ) ^ m * cexp (b - π * I * (m : ℂ) * (ω : ℂ)))⁻¹
  have hrhsC : rhsC ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero hc₂ (pow_ne_zero _ (by norm_num)))
    (Complex.exp_ne_zero _))
  let c : ℂ := Complex.log rhsC / denomC
  have hc_exp : cexp (2 * π * I * (m : ℂ) * c) = rhsC := by
    rw [show 2 * π * I * (m : ℂ) * c = Complex.log rhsC by
      dsimp [c, denomC]; field_simp [hdenomC, hmC]]
    exact Complex.exp_log hrhsC
  let G : ℂ → ℂ := fun u ↦ g u * (ω.jacobiOddTheta (u - c)) ^ m
  have hG_diff : Differentiable ℂ G := hg.mul (((UpperHalfPlane.differentiable_jacobiOddTheta
    ω).comp (differentiable_id.sub (differentiable_const c))).pow m)
  have hG_one : ∀ u : ℂ, G (u + 1) = (ε₁ * (-1 : ℂ) ^ m) * G u := fun u ↦ by
    rw [show G (u + 1) = g (u + 1) * (ω.jacobiOddTheta (u - c + 1)) ^ m by
        simp [G, add_sub_right_comm],
      UpperHalfPlane.jacobiOddTheta_add_one, h1 u, neg_eq_neg_one_mul, mul_pow]
    dsimp [G]; ring
  have hG_two : ∀ u : ℂ, G (u + 2) = G u := fun u ↦ by
    rw [show u + 2 = (u + 1) + 1 by ring, hG_one, hG_one, ← mul_assoc,
      show (ε₁ * (-1 : ℂ) ^ m) * (ε₁ * (-1 : ℂ) ^ m) = ε₁ ^ 2 * ((-1 : ℂ) ^ m) ^ 2 by ring,
      hε₁, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul, one_mul]
  have hG_ω : ∀ u : ℂ, G (u + (ω : ℂ)) = G u := fun u ↦ by
    have hθ := UpperHalfPlane.jacobiOddTheta_add_tau ω (u - c)
    simp only [G, add_sub_right_comm, h2 u, hθ]
    have hpow : (-cexp (-π * I * (ω : ℂ) - 2 * π * I * (u - c)) *
        ω.jacobiOddTheta (u - c)) ^ m =
        (-1 : ℂ) ^ m * cexp (-π * I * (m : ℂ) * (ω : ℂ) - 2 * π * I * (m : ℂ) * (u - c)) *
          (ω.jacobiOddTheta (u - c)) ^ m := by
      rw [neg_mul, neg_eq_neg_one_mul, ← mul_assoc, mul_pow, mul_pow, ← exp_natCast_mul]
      congr 2; congr 1; ring
    have hmult : c₂ * cexp (2 * π * I * (m : ℂ) * u + b) * ((-1 : ℂ) ^ m *
        cexp (-π * I * (m : ℂ) * (ω : ℂ) - 2 * π * I * (m : ℂ) * (u - c))) = 1 := by
      rw [mul_mul_mul_comm, ← Complex.exp_add, show (2 * π * I * (m : ℂ) * u + b) +
          (-π * I * (m : ℂ) * (ω : ℂ) - 2 * π * I * (m : ℂ) * (u - c)) =
          (b - π * I * (m : ℂ) * (ω : ℂ)) + 2 * π * I * (m : ℂ) * c by ring,
        Complex.exp_add, hc_exp, ← mul_assoc]
      simpa [rhsC] using inv_mul_cancel₀ hrhsC
    rw [hpow]; linear_combination (g u * ω.jacobiOddTheta (u - c) ^ m) * hmult
  let ω' : ℍ := ⟨(ω : ℂ) / 2, by simpa using half_pos ω.im_pos⟩
  let H : ℂ → ℂ := fun v ↦ G (2 * v)
  have hH_diff : Differentiable ℂ H := hG_diff.comp (differentiable_id.const_mul 2)
  have hH_per : ∀ w ∈ ω'.periodPair.lattice, Function.Periodic H w := fun w hw ↦ by
    obtain ⟨a, d, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    have hH_ω' : Function.Periodic H (ω' : ℂ) := fun v ↦ by
      simpa [H, show 2 * (v + (ω' : ℂ)) = 2 * v + (ω : ℂ) by dsimp [ω']; ring] using hG_ω (2 * v)
    exact Function.Periodic.int_mul_add_int_mul hH_ω'
      (fun v ↦ by simpa [H, mul_add] using hG_two (2 * v)) a d
  have hG_zero : ∀ u : ℂ, G u = 0 := fun u ↦ by
    have h0 : H (c / 2) = 0 := by simp [H, G, mul_div_cancel₀ _ (two_ne_zero' ℂ), hm.ne']
    have heq := hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic ω'.periodPair.lattice H hH_diff.continuous
        fun y w hw ↦ hH_per w hw y).isBounded (u / 2) (c / 2)
    simpa [H, mul_div_cancel₀ _ (two_ne_zero' ℂ)] using heq.trans h0
  have h_off : ∀ u : ℂ, u - c ∉ ω.periodPair.lattice → g u = 0 := fun u hu ↦
    (mul_eq_zero.mp (hG_zero u)).resolve_right
      (pow_ne_zero m (mt (UpperHalfPlane.jacobiOddTheta_eq_zero_iff ω (u - c)).mp hu))
  intro u
  have hcont : Tendsto (fun z : ℂ ↦ z - c) (𝓝[≠] u) (𝓝[≠] (u - c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz ↦
        Set.mem_compl_singleton_iff.mpr fun h ↦
          Set.mem_compl_singleton_iff.mp hz (by linear_combination h)))
  exact tendsto_nhds_unique ((hg u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((hcont.eventually
      (ω.periodPair.eventually_notMem_lattice (u - c))).mono fun z hz ↦ (h_off z hz).symm))

/-- Liouville uniqueness for entire quasi-periodic functions of index `1`:
if `g` is entire with `g (u + 1) = -g u` and `g (u + τ) = -cexp(2π i u + π i τ) * g u`,
then `g ≡ 0`. -/
theorem eq_zero_of_differentiable_quasiperiodic {τ : ℍ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h1 : ∀ u : ℂ, g (u + 1) = -g u)
    (h2 : ∀ u : ℂ, g (u + (τ : ℂ)) = -cexp (2 * π * I * u + π * I * (τ : ℂ)) * g u) :
    ∀ u : ℂ, g u = 0 :=
  eq_zero_of_differentiable_quasiperiodic_pow (m := 1) one_pos (ω := τ)
    (ε₁ := -1) (c₂ := -1) (b := π * I * (τ : ℂ)) (by norm_num) (by norm_num) hg
    (fun u ↦ by simpa using h1 u) (fun u ↦ by simpa using h2 u)

/-- Scaled-period Liouville uniqueness: if `g : ℂ → ℂ` is entire, `N > 0`,
`g (u + N) = ε₁ * g u` with `ε₁ ^ 2 = 1`, and `g (u + N * ω) = c₂ * exp(2π i u + b) * g u`
with `c₂ ≠ 0`, then `g ≡ 0`. -/
theorem eq_zero_of_differentiable_quasiperiodic_scale {N : ℕ} (hN : 0 < N) {ω : ℍ}
    {ε₁ c₂ b : ℂ} (hε₁ : ε₁ ^ 2 = 1) (hc₂ : c₂ ≠ 0) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h1 : ∀ u : ℂ, g (u + (N : ℂ)) = ε₁ * g u)
    (h2 : ∀ u : ℂ, g (u + (N : ℂ) * (ω : ℂ)) = c₂ * cexp (2 * π * I * u + b) * g u) :
    ∀ u : ℂ, g u = 0 := by
  let f : ℂ → ℂ := fun v ↦ g ((N : ℂ) * v)
  have hf_zero := eq_zero_of_differentiable_quasiperiodic_pow hN hε₁ hc₂
    (hg.comp (differentiable_id.const_mul (N : ℂ)))
    (fun v ↦ by simpa [f, mul_add] using h1 ((N : ℂ) * v))
    (fun v ↦ by simpa [f, mul_add, mul_assoc, mul_left_comm] using h2 ((N : ℂ) * v))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  intro u
  simpa [f, mul_div_cancel₀ _ hN0] using hf_zero (u / (N : ℂ))

/-- Uniqueness characterization of `ModularForm.mordellIntegral`: any entire function `f : ℂ → ℂ`
satisfying both Mordell functional equations coincides with `u ↦ mordellIntegral u τ`. -/
theorem mordellIntegral_unique {τ : ℍ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ u : ℂ, f u + f (u + 1) =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * cexp (π * I / (τ : ℂ) * (u + 1 / 2) ^ 2))
    (h2 : ∀ u : ℂ, f u + cexp (-2 * π * I * u - π * I * (τ : ℂ)) * f (u + (τ : ℂ)) =
      2 * cexp (-π * I * u - π * I * (τ : ℂ) / 4)) :
    ∀ u : ℂ, f u = mordellIntegral u τ := by
  let g : ℂ → ℂ := fun u ↦ f u - mordellIntegral u τ
  have hg_1 : ∀ u : ℂ, g (u + 1) = -g u := fun u ↦ eq_neg_of_add_eq_zero_right
    (by dsimp [g]; linear_combination h1 u - mordellIntegral_add_one u τ)
  have hg_τ : ∀ u : ℂ, g (u + (τ : ℂ)) = -cexp (2 * π * I * u + π * I * (τ : ℂ)) * g u := by
    intro u
    have heq : cexp (-2 * π * I * u - π * I * (τ : ℂ)) * g (u + (τ : ℂ)) = -g u :=
      eq_neg_of_add_eq_zero_right
        (by dsimp [g]; linear_combination h2 u - mordellIntegral_add_tau u τ)
    calc g (u + (τ : ℂ))
        = cexp (2 * π * I * u + π * I * (τ : ℂ)) *
            (cexp (-2 * π * I * u - π * I * (τ : ℂ)) * g (u + (τ : ℂ))) := by
          rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
      _ = -cexp (2 * π * I * u + π * I * (τ : ℂ)) * g u := by rw [heq]; ring
  intro u
  exact sub_eq_zero.mp (eq_zero_of_differentiable_quasiperiodic
    (hf.sub (differentiable_mordellIntegral τ)) hg_1 hg_τ u)

/-! ### 4. Zwegers' Error Function `zwegersE` and Completion Series `zwegersR` -/

/-- Zwegers' normalized error function `E(x) = TauCeti.Real.erf (√π * x)`. -/
def zwegersE (x : ℝ) : ℝ :=
  TauCeti.Real.erf (Real.sqrt π * x)

/-- Defining formula for `ModularForm.zwegersE`. -/
theorem zwegersE_def (x : ℝ) : zwegersE x = TauCeti.Real.erf (Real.sqrt π * x) := by
  rw [zwegersE]

/-- Integral representation `E(x) = 2 * ∫ t in 0..x, exp (-π * t ^ 2)`. -/
theorem zwegersE_eq_integral (x : ℝ) :
    zwegersE x = 2 * ∫ t in (0 : ℝ)..x, Real.exp (-π * t ^ 2) := by
  rw [zwegersE_def, TauCeti.Real.erf_def]
  have hsc := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := x)
    (c := Real.sqrt π) (f := fun t : ℝ ↦ Real.exp (-t ^ 2))
  simp only [mul_zero] at hsc
  rw [← hsc, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring_nf

/-- `zwegersE` vanishes at `0`. -/
@[simp]
theorem zwegersE_zero : zwegersE 0 = 0 := by simp [zwegersE_def]

/-- `zwegersE` is odd: `zwegersE (-x) = -zwegersE x`. -/
@[simp]
theorem zwegersE_neg (x : ℝ) : zwegersE (-x) = -zwegersE x := by simp [zwegersE_def, mul_neg]

/-- Derivative of `zwegersE`: `HasDerivAt zwegersE (2 * Real.exp (-π * x ^ 2)) x`. -/
theorem hasDerivAt_zwegersE (x : ℝ) :
    HasDerivAt zwegersE (2 * Real.exp (-π * x ^ 2)) x := by
  convert (TauCeti.Real.hasDerivAt_erf (Real.sqrt π * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (Real.sqrt π)) using 1
  · ext t; exact (zwegersE_def t).symm
  · have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp [hsqrt]

/-- `zwegersE` is differentiable on `ℝ`. -/
theorem differentiable_zwegersE : Differentiable ℝ zwegersE := fun x ↦
  (hasDerivAt_zwegersE x).differentiableAt

/-- `zwegersE` is continuous on `ℝ`. -/
theorem continuous_zwegersE : Continuous zwegersE := differentiable_zwegersE.continuous

/-- `zwegersE` takes values strictly inside `(-1, 1)`. -/
theorem abs_zwegersE_lt_one (x : ℝ) : |zwegersE x| < 1 := by
  rw [zwegersE_def]; exact TauCeti.Real.abs_erf_lt_one _

/-- `zwegersE x → 1` as `x → +∞`. -/
theorem tendsto_zwegersE_atTop : Tendsto zwegersE atTop (𝓝 1) :=
  (TauCeti.Real.tendsto_erf_atTop.comp
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos))).congr
    fun x ↦ (zwegersE_def x).symm

/-- `zwegersE x → -1` as `x → -∞`. -/
theorem tendsto_zwegersE_atBot : Tendsto zwegersE atBot (𝓝 (-1)) :=
  (TauCeti.Real.tendsto_erf_atBot.comp
    (tendsto_id.const_mul_atBot (Real.sqrt_pos.mpr Real.pi_pos))).congr
    fun x ↦ (zwegersE_def x).symm

private lemma one_sub_zwegersE_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - zwegersE x ≤ Real.exp (-π * x ^ 2) := by
  have hstep : ∀ R : ℝ, x ≤ R → zwegersE R - zwegersE x ≤ Real.exp (-π * x ^ 2) := fun R hxR ↦ by
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.exp (-π * t ^ 2)) volume a b :=
      fun a b ↦ (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-π * t ^ 2)).intervalIntegrable a b
    have hdiff : zwegersE R - zwegersE x = 2 * ∫ t in x..R, Real.exp (-π * t ^ 2) := by
      rw [zwegersE_eq_integral R, zwegersE_eq_integral x, ← mul_sub]
      congr 1; linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x R)]
    have hshift : ∫ t in x..R, Real.exp (-π * t ^ 2) =
        ∫ s in (0 : ℝ)..(R - x), Real.exp (-π * (s + x) ^ 2) := by
      convert (intervalIntegral.integral_comp_add_right
        (fun t : ℝ ↦ Real.exp (-π * t ^ 2)) x (a := 0) (b := R - x)).symm using 2 <;> ring_nf
    have hmono : ∫ s in (0 : ℝ)..(R - x), Real.exp (-π * (s + x) ^ 2) ≤
        ∫ s in (0 : ℝ)..(R - x), Real.exp (-π * x ^ 2) * Real.exp (-π * s ^ 2) := by
      refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hxR)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-π * (s + x) ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp (-π * x ^ 2) * Real.exp (-π * s ^ 2)).intervalIntegrable _ _) fun s hs ↦ ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : (s + x) ^ 2 ≥ s ^ 2 + x ^ 2 := by nlinarith [hs.1, hx]
      nlinarith [Real.pi_pos]
    have hrhs : 2 * ∫ s in (0 : ℝ)..(R - x), Real.exp (-π * x ^ 2) * Real.exp (-π * s ^ 2) =
        Real.exp (-π * x ^ 2) * zwegersE (R - x) := by
      rw [intervalIntegral.integral_const_mul, zwegersE_eq_integral (R - x)]; ring
    rw [hdiff, hshift]
    refine (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans ?_
    rw [hrhs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_lt.mp (abs_zwegersE_lt_one _)).2.le
  exact le_of_tendsto (tendsto_zwegersE_atTop.sub_const (zwegersE x))
    (eventually_atTop.mpr ⟨x, hstep⟩)

/-- The `n`-th term of Zwegers' non-holomorphic completion `R(u; τ)`. -/
def zwegersRTerm (n : ℤ) (u : ℂ) (τ : ℍ) : ℂ :=
  (((if 0 ≤ n then (1 : ℝ) else -1) -
      zwegersE (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im))) : ℂ) *
    (-1 : ℂ) ^ n *
    cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))

/-- Defining formula for `ModularForm.zwegersRTerm`. -/
theorem zwegersRTerm_def (n : ℤ) (u : ℂ) (τ : ℍ) :
    zwegersRTerm n u τ =
      (((if 0 ≤ n then (1 : ℝ) else -1) -
          zwegersE (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im))) : ℂ) *
        (-1 : ℂ) ^ n *
        cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
  rw [zwegersRTerm]

private lemma norm_exp_zwegers_arg_mul_norm_cexp_eq (n : ℤ) (u : ℂ) (τ : ℍ) :
    Real.exp (-π * (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2) *
      ‖cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ =
      Real.exp (-2 * π * u.im ^ 2 / τ.im) *
        Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 - 2 * π * u.im * ((n : ℝ) + 1 / 2)) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]; congr 1
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hc1 : (n : ℂ) + 1 / 2 = (ν : ℂ) := by dsimp [ν]; push_cast; ring
  have hre : (-2 * π * I * ((n : ℂ) + 1 / 2) * u -
      π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)).re = 2 * π * ν * u.im + π * τ.im * ν ^ 2 := by
    rw [hc1]; simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, sq]; ring
  rw [hre, mul_pow, Real.sq_sqrt (by linarith [τ.im_pos])]; field_simp [τ.im_ne_zero]; ring

private lemma abs_sgn_sub_zwegersE_le_exp {s x : ℝ} (hs : s = 1 ∨ s = -1) (hsx : 0 ≤ s * x) :
    |s - zwegersE x| ≤ Real.exp (-π * x ^ 2) := by
  have hb := abs_lt.mp (abs_zwegersE_lt_one x)
  rcases hs with rfl | rfl
  · rw [abs_of_nonneg (by linarith [hb.2])]
    exact one_sub_zwegersE_le_exp_of_nonneg (by linarith : 0 ≤ x)
  · rw [show (-1 : ℝ) - zwegersE x = -(1 - zwegersE (-x)) by rw [zwegersE_neg]; ring,
      abs_neg, abs_of_nonneg (by rw [zwegersE_neg]; linarith [hb.1])]
    simpa [neg_sq] using one_sub_zwegersE_le_exp_of_nonneg (by linarith : 0 ≤ -x)

private lemma norm_zwegersRTerm_le (n : ℤ) (u : ℂ) (τ : ℍ) :
    ‖zwegersRTerm n u τ‖ ≤
      2 * Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 - 2 * π * u.im * ((n : ℝ) + 1 / 2)) := by
  rw [zwegersRTerm_def, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  set ν : ℝ := (n : ℝ) + 1 / 2; set a : ℝ := u.im / τ.im
  set s : ℝ := if 0 ≤ n then (1 : ℝ) else -1
  set argE : ℝ := (ν + a) * Real.sqrt (2 * τ.im)
  have hτpos : 0 < τ.im := τ.im_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * τ.im) := Real.sqrt_pos.mpr (by linarith)
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs_ν : 0 < s * ν := by
    dsimp [s, ν]; split_ifs with hn
    · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (Int.not_le.mp hn)
      linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with h1 | h1 <;> rw [h1] <;> norm_num
  by_cases hsign : 0 ≤ s * argE
  · calc _ ≤ Real.exp (-π * argE ^ 2) *
            ‖cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ :=
          mul_le_mul_of_nonneg_right (abs_sgn_sub_zwegersE_le_exp hs hsign) (norm_nonneg _)
      _ = Real.exp (-2 * π * u.im ^ 2 / τ.im) *
            Real.exp (-π * τ.im * ν ^ 2 - 2 * π * u.im * ν) :=
          norm_exp_zwegers_arg_mul_norm_cexp_eq n u τ
      _ ≤ 2 * Real.exp (-π * τ.im * ν ^ 2 - 2 * π * u.im * ν) :=
          mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (by nlinarith [Real.pi_pos, sq_nonneg u.im]) hτpos.le)).trans (by norm_num))
            (Real.exp_pos _).le
  · push Not at hsign
    have hs_arg : s * (ν + a) < 0 := by
      rw [show s * argE = (s * (ν + a)) * Real.sqrt (2 * τ.im) by dsimp [argE]; ring] at hsign
      exact (mul_neg_iff.mp hsign).elim (fun h ↦ absurd h.2 (not_lt_of_gt hsqrt_pos)) (fun h ↦ h.1)
    have hs1 : |s| = 1 := by rcases hs with h1 | h1 <;> rw [h1] <;> norm_num
    have hcoef : |s - zwegersE argE| ≤ 2 :=
      (abs_sub s _).trans (by linarith [abs_zwegersE_lt_one argE, hs1])
    have hexp_norm :
        ‖cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ =
          Real.exp (2 * π * ν * u.im + π * τ.im * ν ^ 2) := by
      rw [Complex.norm_exp]; congr 1
      rw [show (n : ℂ) + 1 / 2 = (ν : ℂ) by dsimp [ν]; push_cast; ring]
      simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, sq]; ring
    have hexp_le : 2 * π * ν * u.im + π * τ.im * ν ^ 2 ≤
        -π * τ.im * ν ^ 2 - 2 * π * u.im * ν := by
      have hdiff : (2 * π * ν * u.im + π * τ.im * ν ^ 2) - (-π * τ.im * ν ^ 2 - 2 * π * u.im * ν) =
          2 * π * τ.im * (s * ν) * (s * (ν + 2 * a)) := by
        rw [show 2 * π * τ.im * (s * ν) * (s * (ν + 2 * a)) =
            2 * π * τ.im * s ^ 2 * ν * (ν + 2 * a) by ring, hs2]
        dsimp [a]; field_simp [hτpos.ne']; ring
      have hneg : s * (ν + 2 * a) < 0 := by
        linarith [show s * (ν + 2 * a) = 2 * (s * (ν + a)) - s * ν by ring]
      have hprod : 2 * π * τ.im * (s * ν) * (s * (ν + 2 * a)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by positivity) hτpos.le) hs_ν.le) hneg.le
      linarith
    rw [hexp_norm]
    exact mul_le_mul hcoef (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by norm_num)

private lemma summable_abs_half_shift_exp_bound (S : ℝ) (τ : ℍ) (k : ℕ) :
    Summable fun n : ℤ ↦ |(n : ℝ) + 1 / 2| ^ k *
        Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2|) := by
  set S' : ℝ := max S 0
  have hS : 0 ≤ S' := le_max_right S 0
  have habs : ∀ n : ℤ, |(n : ℝ) + 1 / 2| ≤ |(n : ℝ)| + 1 := fun n ↦
    (abs_add_le _ _).trans (by norm_num)
  have hexp_le : ∀ n : ℤ,
      Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2|) ≤
        Real.exp (2 * π * S') *
          Real.exp (-π * (τ.im * (n : ℝ) ^ 2 - 2 * (τ.im / 2 + S') * |(n : ℝ)|)) := fun n ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : ((n : ℝ) + 1 / 2) ^ 2 ≥ (n : ℝ) ^ 2 - |(n : ℝ)| := by nlinarith [neg_abs_le (n : ℝ)]
    have h1 : 2 * π * S * |(n : ℝ) + 1 / 2| ≤ 2 * π * S' * |(n : ℝ)| + 2 * π * S' := by
      have hS' : 2 * π * S ≤ 2 * π * S' := by gcongr; exact le_max_left S 0
      linarith [mul_le_mul hS' (habs n) (abs_nonneg _) (mul_nonneg (by positivity) hS)]
    have h2 : -π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 ≤ -π * τ.im * (n : ℝ) ^ 2 + π * τ.im * |(n : ℝ)| :=
      by nlinarith [mul_pos Real.pi_pos τ.im_pos]
    linarith
  have hsum0 := summable_pow_mul_jacobiTheta₂_term_bound (τ.im / 2 + S') τ.im_pos 0
  have hsumk := summable_pow_mul_jacobiTheta₂_term_bound (τ.im / 2 + S') τ.im_pos k
  have hdom : Summable fun n : ℤ ↦
      Real.exp (2 * π * S') * ((2 : ℝ) ^ (k - 1) * ((|(n : ℝ)| ^ k + 1) *
        Real.exp (-π * (τ.im * (n : ℝ) ^ 2 - 2 * (τ.im / 2 + S') * |(n : ℝ)|)))) :=
    ((((hsumk.add (by simpa using hsum0)).congr fun n ↦ by simp only [Int.cast_abs]; ring).mul_left
      ((2 : ℝ) ^ (k - 1))).mul_left (Real.exp (2 * π * S')))
  refine hdom.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hpow : (|(n : ℝ)| + 1) ^ k ≤ (2 : ℝ) ^ (k - 1) * (|(n : ℝ)| ^ k + 1) := by
    simpa using add_pow_le (abs_nonneg (n : ℝ)) zero_le_one k
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (habs n) k) (hexp_le n)
    (Real.exp_pos _).le (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)

/-- The defining series of `ModularForm.zwegersR` is summable (in fact, absolutely) for all
`u : ℂ` and `τ : ℍ`. -/
theorem summable_zwegersR (u : ℂ) (τ : ℍ) :
    Summable (fun n : ℤ ↦ zwegersRTerm n u τ) := by
  refine ((summable_abs_half_shift_exp_bound |u.im| τ 0).mul_left 2).of_norm_bounded fun n ↦ ?_
  refine (norm_zwegersRTerm_le n u τ).trans ?_
  have h1 : -2 * π * u.im * ((n : ℝ) + 1 / 2) ≤ 2 * π * |u.im| * |(n : ℝ) + 1 / 2| := by
    have := neg_le_abs (u.im * ((n : ℝ) + 1 / 2)); rw [abs_mul] at this; nlinarith [Real.pi_pos]
  simp only [pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- Zwegers' non-holomorphic completion function `R(u; τ) = ∑' n : ℤ, zwegersRTerm n u τ`. -/
def zwegersR (u : ℂ) (τ : ℍ) : ℂ :=
  ∑' n : ℤ, zwegersRTerm n u τ

/-- Defining series formula for `ModularForm.zwegersR`. -/
theorem zwegersR_def (u : ℂ) (τ : ℍ) :
    zwegersR u τ =
      ∑' n : ℤ, (((if 0 ≤ n then (1 : ℝ) else -1) -
          zwegersE (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im))) : ℂ) *
        (-1 : ℂ) ^ n *
        cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
  rw [zwegersR]; simp_rw [zwegersRTerm_def]

/-- `zwegersR` is even in `u`: `zwegersR (-u) τ = zwegersR u τ`. -/
@[simp]
theorem zwegersR_neg (u : ℂ) (τ : ℍ) :
    zwegersR (-u) τ = zwegersR u τ := by
  rw [zwegersR, zwegersR, ← ((Equiv.neg ℤ).trans (Equiv.subRight 1)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  have hn_cast : (((-n - 1 : ℤ) : ℝ) + 1 / 2 + (-u).im / τ.im) =
      -((n : ℝ) + 1 / 2 + u.im / τ.im) := by push_cast; simp; ring
  have hif : (if 0 ≤ -n - 1 then (1 : ℝ) else -1) = -(if 0 ≤ n then (1 : ℝ) else -1) := by
    split_ifs <;> first | omega | norm_num
  have hzpow : (-1 : ℂ) ^ (-n - 1) = -((-1 : ℂ) ^ n) := by
    rw [show (-n - 1 : ℤ) = -(n + 1) by ring, zpow_neg, ← inv_zpow, inv_neg, inv_one,
      zpow_add₀ (by norm_num), zpow_one]; ring
  have hexp : -2 * π * I * (((-n - 1 : ℤ) : ℂ) + 1 / 2) * (-u) -
      π * I * (((-n - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
      -2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) := by
    push_cast; ring
  rw [zwegersRTerm_def, zwegersRTerm_def, hn_cast, neg_mul, zwegersE_neg, hif, hzpow, hexp]
  push_cast; ring

/-- Translation of `u` by `1` negates `zwegersR`: `zwegersR (u + 1) τ = -zwegersR u τ`. -/
theorem zwegersR_add_one (u : ℂ) (τ : ℍ) :
    zwegersR (u + 1) τ = -zwegersR u τ := by
  rw [zwegersR, zwegersR, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [zwegersRTerm_def, zwegersRTerm_def]
  have hexp : cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * (u + 1) -
      π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
      -cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    rw [show -2 * π * I * ((n : ℂ) + 1 / 2) * (u + 1) - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
        (-(π * I) - (n : ℂ) * (2 * π * I)) +
          (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
      Complex.exp_add, Complex.exp_sub, Complex.exp_neg_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, div_one, neg_one_mul]
  rw [show (u + 1).im = u.im by simp, hexp]; ring

/-- Quasi-periodicity of `zwegersR` under `u ↦ u + τ`:
`R(u + τ; τ) = -exp(2π i u + π i τ) * R(u; τ) + 2 * exp(π i u + 3π i τ / 4)`. -/
theorem zwegersR_add_tau (u : ℂ) (τ : ℍ) :
    zwegersR (u + (τ : ℂ)) τ =
      -cexp (2 * π * I * u + π * I * (τ : ℂ)) * zwegersR u τ +
        2 * cexp (π * I * u + 3 * π * I * (τ : ℂ) / 4) := by
  let E : ℂ := cexp (2 * π * I * u + π * I * (τ : ℂ))
  have hsum2 : Summable fun n : ℤ ↦ E * zwegersRTerm (n + 1) u τ :=
    ((summable_zwegersR u τ).comp_injective (add_left_injective 1)).mul_left E
  have hdiff : ∀ n : ℤ, zwegersRTerm n (u + (τ : ℂ)) τ + E * zwegersRTerm (n + 1) u τ =
      if n = -1 then 2 * cexp (π * I * u + 3 * π * I * (τ : ℂ) / 4) else 0 := fun n ↦ by
    have him : ((n : ℝ) + 1 / 2 + (u + (τ : ℂ)).im / τ.im) * Real.sqrt (2 * τ.im) =
        (((n + 1 : ℤ) : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im) := by
      simp only [Complex.add_im, UpperHalfPlane.coe_im, Int.cast_add, Int.cast_one]
      field_simp [τ.im_ne_zero]; ring
    have hexp : cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * (u + (τ : ℂ)) -
        π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
        E * cexp (-2 * π * I * (((n + 1 : ℤ) : ℂ) + 1 / 2) * u -
          π * I * (((n + 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
      dsimp [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hzpow : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    rw [zwegersRTerm_def, zwegersRTerm_def, him, hexp, hzpow]
    by_cases hn1 : n = -1
    · subst hn1; simp only [↓reduceIte, Int.reduceAdd, Int.cast_zero, zero_add]; norm_num
      trans 2 * (E * cexp (-2 * π * I * (1 / 2 : ℂ) * u - π * I * (1 / 2 : ℂ) ^ 2 * (τ : ℂ)))
      · ring
      · dsimp [E]; rw [← Complex.exp_add]; congr 2; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
      have hiff : (0 ≤ n + 1) ↔ (0 ≤ n) := by omega
      rw [show (if 0 ≤ n + 1 then (1 : ℝ) else -1) = if 0 ≤ n then 1 else -1 by simp [hiff]]; ring
  have htsum : (∑' n : ℤ, zwegersRTerm n (u + (τ : ℂ)) τ) +
      (∑' n : ℤ, E * zwegersRTerm (n + 1) u τ) =
      2 * cexp (π * I * u + 3 * π * I * (τ : ℂ) / 4) := by
    rw [← (summable_zwegersR _ _).tsum_add hsum2]; simp_rw [hdiff]; exact tsum_ite_eq (-1 : ℤ) _
  have hreindex : ∑' n : ℤ, E * zwegersRTerm (n + 1) u τ = E * zwegersR u τ := by
    rw [tsum_mul_left, zwegersR]; congr 1
    simpa [Equiv.coe_addRight] using (Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ zwegersRTerm n u τ)
  rw [show ∑' n : ℤ, zwegersRTerm n (u + (τ : ℂ)) τ = zwegersR (u + (τ : ℂ)) τ from rfl,
    hreindex] at htsum
  linear_combination htsum

/-- Modular `T`-transformation of `zwegersR`:
`zwegersR u (ModularGroup.T • τ) = cexp (-π * I / 4) * zwegersR u τ`. -/
theorem zwegersR_add_one_tau (u : ℂ) (τ : ℍ) :
    zwegersR u (ModularGroup.T • τ) = cexp (-π * I / 4) * zwegersR u τ := by
  rw [zwegersR, zwegersR, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have him : (ModularGroup.T • τ).im = τ.im := by
    rw [← UpperHalfPlane.coe_im, ModularGroup.coe_T_smul]; simp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n ^ 2 + n = 2 * k := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
  have hexp : cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u -
      π * I * ((n : ℂ) + 1 / 2) ^ 2 * ((ModularGroup.T • τ : ℍ) : ℂ)) =
      cexp (-π * I / 4) * cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u -
        π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    rw [ModularGroup.coe_T_smul, ← Complex.exp_add]
    have hexp_k : cexp (-π * I * ((n : ℂ) ^ 2 + (n : ℂ))) = 1 := by
      rw [show (n : ℂ) ^ 2 + (n : ℂ) = 2 * (k : ℂ) by exact_mod_cast hk,
        show -π * I * (2 * (k : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    calc _ = cexp (-π * I * ((n : ℂ) ^ 2 + (n : ℂ))) * cexp (-π * I / 4 +
            (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; ring
      _ = _ := by rw [hexp_k, one_mul]
  rw [zwegersRTerm_def, zwegersRTerm_def, him, hexp]; ring

/-- Translation `τ ↦ τ + 1` on `zwegersR` in explicit `UpperHalfPlane` constructor form. -/
theorem zwegersR_mk_add_one (u : ℂ) (τ : ℍ) (hτ : 0 < ((τ : ℂ) + 1).im) :
    zwegersR u ⟨(τ : ℂ) + 1, hτ⟩ = cexp (-π * I / 4) * zwegersR u τ := by
  rw [show (⟨(τ : ℂ) + 1, hτ⟩ : ℍ) = ModularGroup.T • τ from
    UpperHalfPlane.ext (ModularGroup.coe_T_smul τ).symm]
  exact zwegersR_add_one_tau u τ

/-! ### 5. Zwegers' Modular $S$-Transformation Relating `zwegersR` and `mordellIntegral` -/

private lemma jacobiOddTheta_S_transform (τ₀ : ℍ) (z : ℂ) :
    (ModularGroup.S • τ₀).jacobiOddTheta (z / (τ₀ : ℂ)) =
      -I * (-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / (τ₀ : ℂ)) *
        τ₀.jacobiOddTheta z := by
  have hτ₀ : (τ₀ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ₀
  have hpow_ne : (-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ₀)
  set w : ℂ := z + ((τ₀ : ℂ) - 1) / 2
  have hI_exp : cexp (π * I / 2) = I := by
    rw [show π * I / 2 = (((Real.pi / 2 : ℝ) : ℂ)) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hθ_rel : τ₀.jacobiOddTheta z = I / (-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ) *
      cexp (-π * I * z ^ 2 / (τ₀ : ℂ)) * (ModularGroup.S • τ₀).jacobiOddTheta (z / (τ₀ : ℂ)) := by
    rw [UpperHalfPlane.jacobiOddTheta_def, UpperHalfPlane.jacobiOddTheta_def,
      ModularGroup.coe_S_smul τ₀,
      show z + (1 + (τ₀ : ℂ)) / 2 = w + 1 by dsimp [w]; ring, jacobiTheta₂_add_left,
      jacobiTheta₂_functional_equation w (τ₀ : ℂ),
      show z / (τ₀ : ℂ) + (1 + (-1 / (τ₀ : ℂ))) / 2 = w / (τ₀ : ℂ) by
        dsimp [w]; field_simp [hτ₀]; ring]
    have harg : (π * I * (τ₀ : ℂ) / 4 + π * I * (z + 1 / 2)) + (-π * I * w ^ 2 / (τ₀ : ℂ)) =
        π * I / 2 + (-π * I * z ^ 2 / (τ₀ : ℂ) +
          (π * I * (-1 / (τ₀ : ℂ)) / 4 + π * I * (z / (τ₀ : ℂ) + 1 / 2))) := by
      dsimp [w]; field_simp [hτ₀]; ring
    calc _ = (1 / (-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ)) * (cexp (π * I * (τ₀ : ℂ) / 4 +
            π * I * (z + 1 / 2)) * cexp (-π * I * w ^ 2 / (τ₀ : ℂ))) *
            jacobiTheta₂ (w / (τ₀ : ℂ)) (-1 / (τ₀ : ℂ)) := by ring
      _ = (1 / (-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ)) * cexp ((π * I * (τ₀ : ℂ) / 4 +
            π * I * (z + 1 / 2)) + (-π * I * w ^ 2 / (τ₀ : ℂ))) *
            jacobiTheta₂ (w / (τ₀ : ℂ)) (-1 / (τ₀ : ℂ)) := by rw [← Complex.exp_add]
      _ = _ := by rw [harg, Complex.exp_add, Complex.exp_add, hI_exp]; ring
  rw [hθ_rel]
  have hcancel : -I * (-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / (τ₀ : ℂ)) *
      (I / (-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ) * cexp (-π * I * z ^ 2 / (τ₀ : ℂ))) = 1 := by
    calc _ = (-I * I) * (((-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ)) / ((-I * (τ₀ : ℂ)) ^ (1 / 2 : ℂ))) *
          (cexp (π * I * z ^ 2 / (τ₀ : ℂ)) * cexp (-π * I * z ^ 2 / (τ₀ : ℂ))) := by ring
      _ = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg, div_self hpow_ne, ← Complex.exp_add,
          show π * I * z ^ 2 / (τ₀ : ℂ) + -π * I * z ^ 2 / (τ₀ : ℂ) = 0 by ring,
          Complex.exp_zero]; ring
  rw [← mul_assoc, hcancel, one_mul]

private lemma dbar_zwegersR_term_eq (n : ℤ) (u : ℂ) (τ : ℍ) :
    -I * (Real.sqrt (2 / τ.im) : ℂ) *
        ((Real.exp (-π * (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ n *
          cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) =
      ((Real.sqrt (2 / τ.im) : ℂ) * cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ))) *
        (-cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * ((UpperHalfPlane.J • τ : ℍ) : ℂ) +
          2 * π * I * ((n : ℂ) + 1 / 2) * (-star u + 1 / 2))) := by
  have hI_pow : cexp (2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n * I := by
    rw [show 2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ) =
        (n : ℂ) * (π * I) + π * I / 2 by ring, Complex.exp_add]
    have h_n : cexp ((n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show (-1 : ℂ) ^ (k + k) = 1 by rw [← two_mul, zpow_mul]; simp,
          show ((k + k : ℤ) : ℂ) * (π * I) = (k : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      · rw [show (-1 : ℂ) ^ (2 * k + 1) = -1 by rw [zpow_add₀ (by norm_num), zpow_mul]; simp,
          show ((2 * k + 1 : ℤ) : ℂ) * (π * I) = (k : ℂ) * (2 * π * I) + π * I by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    have hI2 : cexp (π * I / 2) = I := by
      rw [show π * I / 2 = (((Real.pi / 2 : ℝ) : ℂ)) * I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [h_n, hI2]
  have hc2 : (Real.sqrt (2 * τ.im) : ℂ) ^ 2 = 2 * (τ.im : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith [τ.im_pos])]; push_cast; ring
  have hquad : ((-π * (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2 : ℝ) : ℂ) +
      (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
      (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ)) +
        (π * I * ((n : ℂ) + 1 / 2) ^ 2 * ((UpperHalfPlane.J • τ : ℍ) : ℂ) -
          2 * π * I * ((n : ℂ) + 1 / 2) * star u) := by
    have hconj : ∀ z : ℂ, (starRingEnd ℂ) z = (z.re : ℂ) - (z.im : ℂ) * I := fun z ↦ by
      apply Complex.ext <;> simp
    have hu_eq : u = (u.re : ℂ) + (u.im : ℂ) * I := (Complex.re_add_im u).symm
    have hτ_eq : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * I := (Complex.re_add_im (τ : ℂ)).symm
    rw [UpperHalfPlane.coe_J_smul, Complex.star_def, hconj, hconj]
    conv_lhs => arg 2; rw [hu_eq, hτ_eq]
    push_cast; simp only [mul_pow]; rw [hc2]
    have hτc0 : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp [hτc0]; ring_nf; simp only [Complex.I_sq]; ring
  rw [Complex.ofReal_exp]
  calc _ = (Real.sqrt (2 / τ.im) : ℂ) * (-I * (-1 : ℂ) ^ n) *
          (cexp ((-π * (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2 : ℝ) : ℂ) *
            cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) :=
        by ring
    _ = (Real.sqrt (2 / τ.im) : ℂ) * (-cexp (2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ))) *
          (cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ)) *
            cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * ((UpperHalfPlane.J • τ : ℍ) : ℂ) -
              2 * π * I * ((n : ℂ) + 1 / 2) * star u)) := by
        rw [show -I * (-1 : ℂ) ^ n = -cexp (2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ)) by
            rw [hI_pow]; ring, ← Complex.exp_add, hquad, Complex.exp_add]
    _ = ((Real.sqrt (2 / τ.im) : ℂ) * cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ))) *
          (-(cexp (2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ)) *
            cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * ((UpperHalfPlane.J • τ : ℍ) : ℂ) -
              2 * π * I * ((n : ℂ) + 1 / 2) * star u))) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; congr 1; ring

private def zwegersRDeriv (n : ℤ) (w : ℂ) (τ : ℍ) : ℂ →L[ℝ] ℂ :=
  let A : ℝ := (if 0 ≤ n then (1 : ℝ) else -1) -
    zwegersE (((n : ℝ) + 1 / 2 + w.im / τ.im) * Real.sqrt (2 * τ.im))
  let B : ℂ := (-1 : ℂ) ^ n *
    cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * w - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))
  let dB : ℂ := (-2 * π * I * ((n : ℂ) + 1 / 2)) * B
  let kA : ℂ := ((-(2 * Real.sqrt (2 / τ.im) *
    Real.exp (-π * (((n : ℝ) + 1 / 2 + w.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2)) : ℝ) : ℂ) * B
  ContinuousLinearMap.mul ℝ ℂ ((A : ℂ) * dB) + Complex.imCLM.smulRight kA

private lemma hasFDerivAt_zwegersRTerm (n : ℤ) (w : ℂ) (τ : ℍ) :
    HasFDerivAt (fun z ↦ zwegersRTerm n z τ) (zwegersRDeriv n w τ) w := by
  let c : ℝ := Real.sqrt (2 * τ.im)
  have hc_div : c / τ.im = Real.sqrt (2 / τ.im) :=
    ((Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr <| by
      rw [← sq, div_pow, show c ^ 2 = 2 * τ.im from Real.sq_sqrt (by positivity)]
      field_simp [τ.im_ne_zero]).symm
  have hA_arg : HasFDerivAt (fun z : ℂ ↦ ((n : ℝ) + 1 / 2 + z.im / τ.im) * c)
      (Real.sqrt (2 / τ.im) • Complex.imCLM) w := by
    have hz := (((Complex.imCLM.hasFDerivAt (x := w)).mul_const (τ.im)⁻¹).const_add
      ((n : ℝ) + 1 / 2)).mul_const c
    refine (hz.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [div_eq_mul_inv])).congr_fderiv ?_
    ext z; simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [← hc_div, div_eq_mul_inv]; ring
  have hE_comp : HasFDerivAt (fun z : ℂ ↦ zwegersE (((n : ℝ) + 1 / 2 + z.im / τ.im) * c))
      ((2 * Real.sqrt (2 / τ.im) *
        Real.exp (-π * (((n : ℝ) + 1 / 2 + w.im / τ.im) * c) ^ 2)) • Complex.imCLM) w := by
    refine ((hasDerivAt_zwegersE _).hasFDerivAt.comp w hA_arg).congr_fderiv ?_
    ext z; simp only [ContinuousLinearMap.comp_apply, smul_apply,
      Complex.imCLM_apply, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]; ring
  have hA_cplx : HasFDerivAt (fun z : ℂ ↦ (((if 0 ≤ n then (1 : ℝ) else -1) -
        zwegersE (((n : ℝ) + 1 / 2 + z.im / τ.im) * c) : ℝ) : ℂ))
      (Complex.imCLM.smulRight ((-(2 * Real.sqrt (2 / τ.im) *
        Real.exp (-π * (((n : ℝ) + 1 / 2 + w.im / τ.im) * c) ^ 2)) : ℝ) : ℂ)) w := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp w
      (hE_comp.const_sub (if 0 ≤ n then (1 : ℝ) else -1))).congr_fderiv ?_
    ext z; simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]; ring
  have hB_cplx : HasFDerivAt (fun z : ℂ ↦ (-1 : ℂ) ^ n *
        cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * z - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)))
      (ContinuousLinearMap.mul ℝ ℂ ((-2 * π * I * ((n : ℂ) + 1 / 2)) * ((-1 : ℂ) ^ n *
        cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * w - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)))))
      w := by
    have hlin : HasDerivAt (fun z : ℂ ↦ -2 * π * I * ((n : ℂ) + 1 / 2) * z -
        π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) (-2 * π * I * ((n : ℂ) + 1 / 2)) w := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id w).const_mul
        (-2 * π * I * ((n : ℂ) + 1 / 2))).sub_const (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))
    refine ((hlin.cexp.const_mul ((-1 : ℂ) ^ n)).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext z; simp; ring
  refine ((hA_cplx.mul hB_cplx).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    rw [zwegersRTerm_def]; dsimp [c]; push_cast; ring)).congr_fderiv ?_
  ext z; simp [zwegersRDeriv, c, ContinuousLinearMap.smulRight_apply, Complex.real_smul]; ring

private lemma norm_zwegersRDeriv_le (n : ℤ) (w : ℂ) (τ : ℍ) {S : ℝ} (hw : |w.im| ≤ S) :
    ‖zwegersRDeriv n w τ‖ ≤ (4 * π * |(n : ℝ) + 1 / 2| + 2 * Real.sqrt (2 / τ.im)) *
      Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2|) := by
  have hquad_le : -π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 - 2 * π * w.im * ((n : ℝ) + 1 / 2) ≤
      -π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2| := by
    have h1 := neg_le_abs (w.im * ((n : ℝ) + 1 / 2)); rw [abs_mul] at h1
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hw (abs_nonneg ((n : ℝ) + 1 / 2))]
  let A : ℝ := (if 0 ≤ n then (1 : ℝ) else -1) -
    zwegersE (((n : ℝ) + 1 / 2 + w.im / τ.im) * Real.sqrt (2 * τ.im))
  let B : ℂ := (-1 : ℂ) ^ n *
    cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * w - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))
  let dB : ℂ := (-2 * π * I * ((n : ℂ) + 1 / 2)) * B
  let kA : ℂ := ((-(2 * Real.sqrt (2 / τ.im) *
    Real.exp (-π * (((n : ℝ) + 1 / 2 + w.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2)) : ℝ) : ℂ) * B
  have h_op1 : ‖ContinuousLinearMap.mul ℝ ℂ ((A : ℂ) * dB)‖ ≤ 4 * π * |(n : ℝ) + 1 / 2| *
      Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2|) := by
    have hle : ‖ContinuousLinearMap.mul ℝ ℂ ((A : ℂ) * dB)‖ ≤ ‖(A : ℂ) * dB‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        simp [ContinuousLinearMap.mul_apply']
    have hdB_eq : ‖(A : ℂ) * dB‖ = 2 * π * |(n : ℝ) + 1 / 2| * ‖zwegersRTerm n w τ‖ := by
      dsimp [dB]; rw [show (A : ℂ) * ((-2 * π * I * ((n : ℂ) + 1 / 2)) * B) =
          (((-2 * π * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) * I * ((A : ℂ) * B) by push_cast; ring,
        show (A : ℂ) * B = zwegersRTerm n w τ by
          dsimp [A, B]; rw [zwegersRTerm_def]; push_cast; ring,
        norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_neg (by linarith [Real.pi_pos])]; ring
    have hterm_le : ‖zwegersRTerm n w τ‖ ≤
        2 * Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2|) :=
      (norm_zwegersRTerm_le n w τ).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad_le) (by norm_num))
    refine (hle.trans_eq hdB_eq).trans ?_
    exact (mul_le_mul_of_nonneg_left hterm_le (by positivity)).trans_eq (by ring)
  have h_op2 : ‖Complex.imCLM.smulRight kA‖ ≤ 2 * Real.sqrt (2 / τ.im) *
      Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2|) := by
    have hle : ‖Complex.imCLM.smulRight kA‖ ≤ ‖kA‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        simpa [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm] using
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (norm_nonneg kA)
    have hkA_norm : ‖kA‖ = 2 * Real.sqrt (2 / τ.im) *
        (Real.exp (-π * (((n : ℝ) + 1 / 2 + w.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2) *
          ‖cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * w -
            π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖) := by
      dsimp [kA, B]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, norm_neg, norm_one,
        one_zpow, one_mul, abs_neg, abs_of_nonneg (by positivity)]; ring
    have hexp_le1 : Real.exp (-2 * π * w.im ^ 2 / τ.im) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg w.im]) τ.im_pos.le)
    refine hle.trans ?_; rw [hkA_norm, norm_exp_zwegers_arg_mul_norm_cexp_eq]
    simpa [one_mul] using mul_le_mul_of_nonneg_left
      (mul_le_mul hexp_le1 (Real.exp_le_exp.mpr hquad_le) (Real.exp_pos _).le zero_le_one)
      (by positivity : 0 ≤ 2 * Real.sqrt (2 / τ.im))
  exact (norm_add_le _ _).trans ((add_le_add h_op1 h_op2).trans_eq (by ring))

private lemma zwegersRDeriv_cr (n : ℤ) (u : ℂ) (τ : ℍ) :
    (2 : ℂ)⁻¹ * (zwegersRDeriv n u τ 1 + I * zwegersRDeriv n u τ I) =
      ((Real.sqrt (2 / τ.im) : ℂ) * cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ))) *
        (-cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * ((UpperHalfPlane.J • τ : ℍ) : ℂ) +
          2 * π * I * ((n : ℂ) + 1 / 2) * (-star u + 1 / 2))) := by
  have hIsq : (1 : ℂ) + Complex.I ^ 2 = 0 := by rw [Complex.I_sq]; ring
  have hcr : (2 : ℂ)⁻¹ * (zwegersRDeriv n u τ 1 + I * zwegersRDeriv n u τ I) =
      -I * (Real.sqrt (2 / τ.im) : ℂ) *
        ((Real.exp (-π * (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) ^ 2) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ n *
          cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) := by
    simp only [zwegersRDeriv, add_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.one_im, Complex.I_im,
      zero_smul, one_smul, mul_one, add_zero]
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    set A : ℂ := (((if 0 ≤ n then (1 : ℝ) else -1) -
      zwegersE (((n : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) : ℝ) : ℂ)
    set B : ℂ := (-1 : ℂ) ^ n *
      cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))
    linear_combination (A * (-2 * π * I * ((n : ℂ) + 1 / 2) * B) * (2 : ℂ)⁻¹) * hIsq
  exact hcr.trans (dbar_zwegersR_term_eq n u τ)

private lemma dbar_zwegersR (u : ℂ) (τ : ℍ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ zwegersR w τ) u ∧
      TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ zwegersR w τ) u 1 =
        (Real.sqrt (2 / τ.im) : ℂ) * cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ)) *
          (UpperHalfPlane.J • τ).jacobiOddTheta (star u) := by
  let S : ℝ := |u.im| + 1; let s : Set ℂ := {w : ℂ | |w.im| < S}
  have hs_open : IsOpen s :=
    (continuous_abs.comp Complex.continuous_im).isOpen_preimage _ isOpen_Iio
  have hs_pre : IsPreconnected s := by
    rw [show s = {c : ℂ | -S < c.im} ∩ {c : ℂ | c.im < S} by ext w; simp [s, abs_lt]]
    exact ((convex_halfSpace_im_gt (-S)).inter (convex_halfSpace_im_lt S)).isPreconnected
  have hus : u ∈ s := by simp [s, S]
  let bound : ℤ → ℝ := fun n ↦ (4 * π * |(n : ℝ) + 1 / 2| + 2 * Real.sqrt (2 / τ.im)) *
    Real.exp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * S * |(n : ℝ) + 1 / 2|)
  have hbound_sum : Summable bound :=
    (((summable_abs_half_shift_exp_bound S τ 1).mul_left (4 * π)).add
      ((summable_abs_half_shift_exp_bound S τ 0).mul_left (2 * Real.sqrt (2 / τ.im)))).congr
      fun n ↦ by simp [bound]; ring
  have hFderiv : HasFDerivAt (fun w : ℂ ↦ zwegersR w τ) (∑' n : ℤ, zwegersRDeriv n u τ) u := by
    rw [show (fun w : ℂ ↦ zwegersR w τ) = fun w ↦ ∑' n : ℤ, zwegersRTerm n w τ by
      ext w; rw [zwegersR]]
    exact hasFDerivAt_tsum_of_isPreconnected hbound_sum hs_open hs_pre
      (fun n w _ ↦ hasFDerivAt_zwegersRTerm n w τ)
      (fun n w hw ↦ norm_zwegersRDeriv_le n w τ (hw : |w.im| < S).le)
      hus (summable_zwegersR u τ) hus
  have hsum_f' : Summable (fun n : ℤ ↦ zwegersRDeriv n u τ) :=
    hbound_sum.of_norm_bounded fun n ↦ norm_zwegersRDeriv_le n u τ (hus : |u.im| < S).le
  refine ⟨hFderiv.differentiableAt, ?_⟩
  rw [TauCeti.conjWirtingerDeriv_apply, hFderiv.fderiv]; simp only [smul_eq_mul, mul_one]
  have h1 : HasSum (fun n : ℤ ↦ zwegersRDeriv n u τ 1) ((∑' n : ℤ, zwegersRDeriv n u τ) 1) :=
    hsum_f'.hasSum.map (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) (ContinuousLinearMap.continuous _)
  have hI : HasSum (fun n : ℤ ↦ zwegersRDeriv n u τ I) ((∑' n : ℤ, zwegersRDeriv n u τ) I) :=
    hsum_f'.hasSum.map (ContinuousLinearMap.apply ℝ ℂ I) (ContinuousLinearMap.continuous _)
  have hθ := ((UpperHalfPlane.hasSum_jacobiOddTheta (UpperHalfPlane.J • τ) (-star u)).neg).mul_left
    ((Real.sqrt (2 / τ.im) : ℂ) * cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ)))
  rw [UpperHalfPlane.jacobiOddTheta_neg, neg_neg] at hθ
  exact ((h1.add (hI.mul_left I)).mul_left (2 : ℂ)⁻¹).unique
    (hθ.congr_fun fun n ↦ zwegersRDeriv_cr n u τ)

private lemma clm_real_conj_cr (T : ℂ →L[ℝ] ℂ) (c : ℂ) :
    T c + I * T (I * c) = star c * (T 1 + I * T I) := by
  have hc : c = (c.re : ℝ) • (1 : ℂ) + (c.im : ℝ) • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im c).symm
  have hIc : I * c = (-c.im : ℝ) • (1 : ℂ) + (c.re : ℝ) • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hsc : star c = (c.re : ℂ) - (c.im : ℂ) * I := by apply Complex.ext <;> simp
  have hTc : T c = (c.re : ℂ) * T 1 + (c.im : ℂ) * T I := by
    conv_lhs => rw [hc]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hTIc : T (I * c) = -(c.im : ℂ) * T 1 + (c.re : ℂ) * T I := by
    conv_lhs => rw [hIc]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
  have hIsq : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  rw [hTc, hTIc, hsc]; linear_combination ((c.im : ℂ) * T I) * hIsq

private lemma differentiable_zwegersR_add_S_transform (τ : ℍ) :
    Differentiable ℂ (fun u : ℂ ↦
      zwegersR u τ + cexp (π * I * u ^ 2 / (τ : ℂ)) / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        zwegersR (u / (τ : ℂ)) (ModularGroup.S • τ)) := by
  let τ' : ℍ := ModularGroup.S • τ
  let P : ℂ → ℂ := fun u ↦ cexp (π * I * u ^ 2 / (τ : ℂ)) / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  let G : ℂ → ℂ := fun u ↦ zwegersR (u / (τ : ℂ)) τ'
  have hP_diff : Differentiable ℂ P :=
    ((((differentiable_pow 2).const_mul (π * I)).div_const (τ : ℂ)).cexp).div_const _
  intro u
  have hR1 := dbar_zwegersR u τ; have hR2 := dbar_zwegersR (u / (τ : ℂ)) τ'
  let T : ℂ →L[ℝ] ℂ := fderiv ℝ (fun z : ℂ ↦ zwegersR z τ') (u / (τ : ℂ))
  let Mdiv : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (τ : ℂ)⁻¹
  have hdiv_fderiv : HasFDerivAt (fun w : ℂ ↦ w / (τ : ℂ)) Mdiv u :=
    (((hasDerivAt_id u).div_const (τ : ℂ)).hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext v; simp [Mdiv, ContinuousLinearMap.mul_apply', div_eq_mul_inv, mul_comm])
  have hG_fderiv : HasFDerivAt G (T.comp Mdiv) u := by
    simpa only [Function.comp_def] using hR2.1.hasFDerivAt.comp u hdiv_fderiv
  have hG_diff : DifferentiableAt ℝ G u := hG_fderiv.differentiableAt
  have hP_diff_real : DifferentiableAt ℝ P u := (hP_diff u).restrictScalars ℝ
  refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
    (hR1.1.add (hP_diff_real.mul hG_diff))).mpr ?_
  have hG_dbar : TauCeti.conjWirtingerDeriv G u 1 = star (τ : ℂ)⁻¹ *
      TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ zwegersR z τ') (u / (τ : ℂ)) 1 := by
    rw [TauCeti.conjWirtingerDeriv_apply, hG_fderiv.fderiv, TauCeti.conjWirtingerDeriv_apply]
    simp only [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_one,
      show Mdiv 1 = (τ : ℂ)⁻¹ by simp [Mdiv, ContinuousLinearMap.mul_apply'],
      show Mdiv I = I * (τ : ℂ)⁻¹ by simp [Mdiv, ContinuousLinearMap.mul_apply', mul_comm],
      clm_real_conj_cr T (τ : ℂ)⁻¹]; ring
  rw [TauCeti.conjWirtingerDeriv_add hR1.1 (hP_diff_real.mul hG_diff), add_apply,
    show (P * G : ℂ → ℂ) = fun y ↦ P y * G y from rfl,
    TauCeti.conjWirtingerDeriv_fun_mul hP_diff_real hG_diff, add_apply, smul_apply, smul_apply,
    (hP_diff u).conjWirtingerDeriv_eq_zero, zero_apply, smul_zero, add_zero,
    smul_eq_mul, hG_dbar, hR1.2, hR2.2]
  have hJS : UpperHalfPlane.J • τ' = ModularGroup.S • (UpperHalfPlane.J • τ) := UpperHalfPlane.ext
    (by rw [UpperHalfPlane.coe_J_smul, ModularGroup.coe_S_smul, ModularGroup.coe_S_smul,
      UpperHalfPlane.coe_J_smul]; simp only [map_div₀, map_neg, map_one, neg_div_neg_eq]; ring)
  have hθS : (UpperHalfPlane.J • τ').jacobiOddTheta (star (u / (τ : ℂ))) =
      I * star ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * star (cexp (π * I * u ^ 2 / (τ : ℂ))) *
        (UpperHalfPlane.J • τ).jacobiOddTheta (star u) := by
    rw [hJS, show star (u / (τ : ℂ)) = (-star u) / ((UpperHalfPlane.J • τ : ℍ) : ℂ) by
        simp only [UpperHalfPlane.coe_J_smul, Complex.star_def, map_div₀, neg_div_neg_eq],
      jacobiOddTheta_S_transform (UpperHalfPlane.J • τ) (-star u),
      UpperHalfPlane.jacobiOddTheta_neg]
    have harg : (-I * (τ : ℂ)).arg ≠ π := (Complex.mem_slitPlane_iff_arg.mp
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using τ.im_pos)))).1
    have hstar_base : -I * ((UpperHalfPlane.J • τ : ℍ) : ℂ) = star (-I * (τ : ℂ)) := by
      rw [UpperHalfPlane.coe_J_smul, star_mul', star_neg, Complex.star_def, Complex.conj_I]; ring
    have hcpow_star : (star (-I * (τ : ℂ))) ^ (1 / 2 : ℂ) = star ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) :=
      by simp only [Complex.star_def]; rw [Complex.conj_cpow _ _ harg,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have hexp_star : cexp (π * I * (-star u) ^ 2 / ((UpperHalfPlane.J • τ : ℍ) : ℂ)) =
        star (cexp (π * I * u ^ 2 / (τ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [UpperHalfPlane.coe_J_smul, map_div₀, map_mul, map_pow,
        Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hstar_base, hcpow_star, hexp_star]; ring
  have hS_im : τ'.im = τ.im / Complex.normSq (τ : ℂ) := by
    rw [← UpperHalfPlane.coe_im, ModularGroup.coe_S_smul, neg_div, one_div, Complex.neg_im,
      Complex.inv_im, UpperHalfPlane.coe_im]; ring
  have hsqrt_S : Real.sqrt (2 / τ'.im) =
      Real.sqrt (Complex.normSq (τ : ℂ)) * Real.sqrt (2 / τ.im) := by
    rw [hS_im, div_div_eq_mul_div, mul_comm 2, mul_div_assoc,
      Real.sqrt_mul (Complex.normSq_nonneg _)]
  set s : ℂ := (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  have hbase_ne : -I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (UpperHalfPlane.ne_zero τ)
  have hs_ne : s ≠ 0 := by
    dsimp [s]; rw [Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hbase_ne
  have hs_sq : s ^ 2 = -I * (τ : ℂ) := by
    dsimp [s]; rw [sq, ← Complex.cpow_add _ _ hbase_ne, add_halves, Complex.cpow_one]
  have hs_mul_conj : s * star s = (Real.sqrt (Complex.normSq (τ : ℂ)) : ℂ) := by
    have hsq : Complex.normSq s ^ 2 = Complex.normSq (τ : ℂ) := by
      rw [sq, ← Complex.normSq_mul, ← sq, hs_sq, Complex.normSq_mul]; simp [Complex.normSq_I]
    rw [Complex.star_def, Complex.mul_conj,
      (Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mpr
        (by simpa [sq] using hsq.symm)]
  have hstar_τ_ne : star (τ : ℂ) ≠ 0 := star_ne_zero.mpr (UpperHalfPlane.ne_zero τ)
  have halg : (star s / s) * ((Real.sqrt (Complex.normSq (τ : ℂ)) : ℂ) / star (τ : ℂ)) = I := by
    rw [← hs_mul_conj]
    calc _ = (star s) ^ 2 / star (τ : ℂ) := by field_simp [hs_ne, hstar_τ_ne]
      _ = star (s ^ 2) / star (τ : ℂ) := by rw [← star_pow]
      _ = (I * star (τ : ℂ)) / star (τ : ℂ) := by
          rw [hs_sq, star_mul', star_neg, Complex.star_def, Complex.conj_I]; ring
      _ = I := mul_div_cancel_right₀ I hstar_τ_ne
  have hexp_comb : cexp (π * I * u ^ 2 / (τ : ℂ)) * star (cexp (π * I * u ^ 2 / (τ : ℂ))) *
      cexp (-2 * π * ((u / (τ : ℂ)).im : ℂ) ^ 2 / (τ'.im : ℂ)) =
      cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [show π * I * u ^ 2 / (τ : ℂ) + (starRingEnd ℂ) (π * I * u ^ 2 / (τ : ℂ)) =
        ((2 * (π * I * u ^ 2 / (τ : ℂ)).re : ℝ) : ℂ) by rw [Complex.add_conj], hS_im]
    have hre_num : (π * I * u ^ 2 / (τ : ℂ)).re =
        π * (τ.im * (u.re ^ 2 - u.im ^ 2) - 2 * τ.re * u.re * u.im) / Complex.normSq (τ : ℂ) := by
      have h1 : (π * I * u ^ 2).re = -2 * π * u.re * u.im := by
        simp [sq, Complex.mul_re, Complex.mul_im]; ring
      have h2 : (π * I * u ^ 2).im = π * (u.re ^ 2 - u.im ^ 2) := by
        simp [sq, Complex.mul_re, Complex.mul_im]
      rw [Complex.div_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, h1, h2]; ring
    have him_div : (u / (τ : ℂ)).im = (u.im * τ.re - u.re * τ.im) / Complex.normSq (τ : ℂ) := by
      rw [Complex.div_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    rw [hre_num, him_div]
    have hr0 : (Complex.normSq (τ : ℂ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero τ)).ne'
    have hτ0 : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
    push_cast; field_simp [hr0, hτ0]
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; push_cast; ring
  rw [show P u = cexp (π * I * u ^ 2 / (τ : ℂ)) / s from rfl, star_inv₀, hθS, hsqrt_S,
    Complex.ofReal_mul]
  calc _ = (Real.sqrt (2 / τ.im) : ℂ) * (UpperHalfPlane.J • τ).jacobiOddTheta (star u) *
          (cexp (-2 * π * ((u.im : ℂ) ^ 2) / (τ.im : ℂ)) +
            I * ((star s / s) * ((Real.sqrt (Complex.normSq (τ : ℂ)) : ℂ) / star (τ : ℂ))) *
              (cexp (π * I * u ^ 2 / (τ : ℂ)) * star (cexp (π * I * u ^ 2 / (τ : ℂ))) *
                cexp (-2 * π * ((u / (τ : ℂ)).im : ℂ) ^ 2 / (τ'.im : ℂ)))) := by ring
    _ = _ := by rw [halg, hexp_comb, Complex.I_mul_I]; ring

/-- Zwegers' modular $S$-transformation (additive form):
`R(u; τ) + exp(π i u^2 / τ) / (-i τ)^(1/2) * R(u / τ; -1 / τ) = h(u; τ)`. -/
theorem zwegersR_add_S_transform (u : ℂ) (τ : ℍ) :
    zwegersR u τ +
      cexp (π * I * u ^ 2 / (τ : ℂ)) / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        zwegersR (u / (τ : ℂ)) (ModularGroup.S • τ) =
      mordellIntegral u τ := by
  let τ' : ℍ := ModularGroup.S • τ
  let F : ℂ → ℂ := fun w ↦ zwegersR w τ + cexp (π * I * w ^ 2 / (τ : ℂ)) /
    (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * zwegersR (w / (τ : ℂ)) τ'
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hS_coe : (τ' : ℂ) = -1 / (τ : ℂ) := ModularGroup.coe_S_smul τ
  have h1 : ∀ w : ℂ, F w + F (w + 1) =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * cexp (π * I / (τ : ℂ) * (w + 1 / 2) ^ 2) := fun w ↦ by
    have hshift : (w + 1) / (τ : ℂ) = w / (τ : ℂ) - (τ' : ℂ) := by
      rw [hS_coe]; field_simp [hτ0]; ring
    have hR_shift : zwegersR (w / (τ : ℂ) - (τ' : ℂ)) τ' =
        -cexp (-2 * π * I * (w / (τ : ℂ)) + π * I * (τ' : ℂ)) * zwegersR (w / (τ : ℂ)) τ' +
          2 * cexp (-π * I * (w / (τ : ℂ)) + 3 * π * I * (τ' : ℂ) / 4) := by
      have hsub := zwegersR_add_tau (-(w / (τ : ℂ))) τ'
      rw [zwegersR_neg, show -(w / (τ : ℂ)) + (τ' : ℂ) = -(w / (τ : ℂ) - (τ' : ℂ)) by ring,
        zwegersR_neg] at hsub
      convert hsub using 2 <;> [ring_nf; ring_nf]
    have hcexp1 : cexp (π * I * (w + 1) ^ 2 / (τ : ℂ)) *
        (-cexp (-2 * π * I * (w / (τ : ℂ)) + π * I * (τ' : ℂ))) =
        -cexp (π * I * w ^ 2 / (τ : ℂ)) := by
      rw [mul_neg, ← Complex.exp_add, hS_coe]; congr 2; field_simp [hτ0]; ring
    have hcexp2 : cexp (π * I * (w + 1) ^ 2 / (τ : ℂ)) *
        (2 * cexp (-π * I * (w / (τ : ℂ)) + 3 * π * I * (τ' : ℂ) / 4)) =
        2 * cexp (π * I / (τ : ℂ) * (w + 1 / 2) ^ 2) := by
      rw [mul_left_comm, ← Complex.exp_add, hS_coe]; congr 2; field_simp [hτ0]; ring
    dsimp [F]; rw [zwegersR_add_one w τ, hshift, hR_shift, mul_add]
    linear_combination (zwegersR (w / (τ : ℂ)) τ' / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * hcexp1 +
      (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * hcexp2
  have h2 : ∀ w : ℂ, F w + cexp (-2 * π * I * w - π * I * (τ : ℂ)) * F (w + (τ : ℂ)) =
      2 * cexp (-π * I * w - π * I * (τ : ℂ) / 4) := fun w ↦ by
    have hshift : (w + (τ : ℂ)) / (τ : ℂ) = w / (τ : ℂ) + 1 := by field_simp [hτ0]
    have hcexp1 : cexp (-2 * π * I * w - π * I * (τ : ℂ)) *
        cexp (π * I * (w + (τ : ℂ)) ^ 2 / (τ : ℂ)) = cexp (π * I * w ^ 2 / (τ : ℂ)) := by
      rw [← Complex.exp_add]; field_simp [hτ0]; ring
    have hcexp2 : cexp (-2 * π * I * w - π * I * (τ : ℂ)) *
        (2 * cexp (π * I * w + 3 * π * I * (τ : ℂ) / 4)) =
        2 * cexp (-π * I * w - π * I * (τ : ℂ) / 4) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    have hcexp3 : cexp (-2 * π * I * w - π * I * (τ : ℂ)) *
        (-cexp (2 * π * I * w + π * I * (τ : ℂ))) = -1 := by
      rw [mul_neg, ← Complex.exp_add]; ring_nf; simp
    dsimp [F]; rw [zwegersR_add_tau w τ, hshift, zwegersR_add_one _ τ']
    linear_combination (zwegersR w τ) * hcexp3 + hcexp2 -
      (zwegersR (w / (τ : ℂ)) τ' / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * hcexp1
  exact mordellIntegral_unique (differentiable_zwegersR_add_S_transform τ) h1 h2 u

/-- Zwegers' modular $S$-transformation:
`exp(π i u^2 / τ) / (-i τ)^(1/2) * R(u / τ; -1 / τ) = -R(u; τ) + h(u; τ)`. -/
theorem zwegersR_S_transform (u : ℂ) (τ : ℍ) :
    cexp (π * I * u ^ 2 / (τ : ℂ)) / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
      zwegersR (u / (τ : ℂ)) (ModularGroup.S • τ) =
      -zwegersR u τ + mordellIntegral u τ := by
  linear_combination zwegersR_add_S_transform u τ

/-! ### 6. Concrete Non-Vacuity Witnesses at `u = 0`, `τ = i` -/

/-- At `u = 0` and `τ = i`, `2 * zwegersR 0 i = mordellIntegral 0 i`. -/
theorem two_mul_zwegersR_zero_I :
    2 * zwegersR 0 UpperHalfPlane.I = mordellIntegral 0 UpperHalfPlane.I := by
  have h := zwegersR_add_S_transform 0 UpperHalfPlane.I
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_S_smul, UpperHalfPlane.coe_I]; simp [div_eq_mul_inv]
  have hbase : (-I * (UpperHalfPlane.I : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    rw [UpperHalfPlane.coe_I, neg_mul, Complex.I_mul_I, neg_neg, Complex.one_cpow]
  rw [hSI, hbase] at h; simpa [zero_div, div_one, two_mul] using h

/-- The real part of `mordellIntegral 0 i` is strictly positive. -/
theorem mordellIntegral_zero_I_re_pos :
    0 < (mordellIntegral 0 UpperHalfPlane.I).re := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-π * x ^ 2) / Real.cosh (π * x)
  have hIsq : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  have hint_eq : ∀ x : ℝ,
      cexp (π * I * (x : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ) - 2 * π * (x : ℂ) * 0) /
        (Real.cosh (π * x) : ℂ) = (f x : ℂ) := fun x ↦ by
    dsimp [f]
    rw [mul_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_exp]
    congr 2; push_cast; linear_combination (π * (x : ℂ) ^ 2) * hIsq
  have hf_eq : mordellIntegral 0 UpperHalfPlane.I = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
    rw [mordellIntegral_def]; simp_rw [hint_eq]; exact integral_ofReal
  have hf_cont : Continuous f :=
    Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (Real.cosh_pos _).ne'
  have hf_int : Integrable f volume :=
    (integrable_mordellIntegrand 0 UpperHalfPlane.I).norm.congr (ae_of_all _ fun x ↦ by
      dsimp only
      rw [mordellIntegrand_def, UpperHalfPlane.coe_I, mul_zero, sub_zero, norm_div,
        Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.cosh_pos (π * x)),
        show π * I * (x : ℂ) ^ 2 * I = ((-π * x ^ 2 : ℝ) : ℂ) by
          push_cast; linear_combination (π * (x : ℂ) ^ 2) * hIsq, Complex.ofReal_re])
  rw [hf_eq, Complex.ofReal_re]
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int
    (fun x ↦ div_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
    (x := (0 : ℝ)) (ne_of_gt (div_pos (Real.exp_pos _) (Real.cosh_pos _)))

/-- Non-vanishing witness: `mordellIntegral 0 i ≠ 0`. -/
theorem mordellIntegral_zero_I_ne_zero : mordellIntegral 0 UpperHalfPlane.I ≠ 0 := by
  intro h; have hre : (mordellIntegral 0 UpperHalfPlane.I).re = 0 := by rw [h]; simp
  linarith [mordellIntegral_zero_I_re_pos]

/-- Non-vanishing witness: `zwegersR 0 i ≠ 0`. -/
theorem zwegersR_zero_I_ne_zero : zwegersR 0 UpperHalfPlane.I ≠ 0 := by
  intro h; apply mordellIntegral_zero_I_ne_zero; rw [← two_mul_zwegersR_zero_I, h, mul_zero]

end ModularForm
