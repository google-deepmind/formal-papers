module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fourier Transforms, Moments, and Cosine Inversions of Hyperbolic Secant Powers

This module develops the Fourier transforms, derivative recurrences, even polynomial moments, and
half-line Fourier cosine inversions of powers of hyperbolic secant $x \mapsto (\cosh x)^{-1}$ on
$\mathbb{R}$ under standard Lean axioms:

1. **Integrability**: global integrability of $|x|^m (\cosh x)^{-n}$, $x^m (\cosh x)^{-n}$,
   $(\cosh x)^{-n} e^{i k x}$, and $\tanh x (\cosh x)^{-n} e^{i k x}$ for $m \in \mathbb{N}$ and
   $n \ge 1$.
2. **Base contour integrals ($n = 1, 2$)**: rectangle contour integration on
   $[-R, R] \times [0, \pi]$ around $i \pi / 2$ evaluates
   $\int_{\mathbb{R}} (\cosh x)^{-1} e^{i k x}\,dx = \pi / \cosh(\pi k / 2)$,
   $\int_{\mathbb{R}} (\cosh x)^{-1}\,dx = \pi$, and
   $\int_{\mathbb{R}} (\cosh x)^{-2} e^{i k x}\,dx = \pi k / \sinh(\pi k / 2)$ for $k \ne 0$.
3. **Integration-by-parts recurrences**: global integration by parts expresses the Fourier
   transforms of $\tanh x (\cosh x)^{-n}$ and $(\cosh x)^{-(n + 2)}$ in terms of $(\cosh x)^{-n}$
   for all $n \ge 1$, yielding closed forms up to $n = 6$ and
   $\int_{\mathbb{R}} (\cosh x)^{-4}\,dx = 4 / 3$.
4. **Polynomial moments**: parametric differentiation at $k = 0$ gives
   $\int_{\mathbb{R}} x^2 (\cosh x)^{-1}\,dx = \pi^3 / 4$,
   $\int_{\mathbb{R}} x^2 (\cosh x)^{-2}\,dx = \pi^2 / 6$, and
   $\int_{\mathbb{R}} x^4 (\cosh x)^{-2}\,dx = 7 \pi^4 / 120$.
5. **Fourier cosine inversions**: Fourier inversion on $\mathbb{R}$ yields
   $\int_0^\infty \cos(q x) / \cosh(\pi q / 2)\,dq = (\cosh x)^{-1}$ and
   $\int_0^\infty q \cos(q x) / \sinh(\pi q / 2)\,dq = (\cosh x)^{-2}$.

## Main declarations

* `Real.integrable_abs_pow_mul_inv_cosh_pow`, `Real.integrable_pow_mul_inv_cosh_pow`,
  `Real.integrable_inv_cosh_pow_mul_cexp`, `Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp`.
* `Real.integral_inv_cosh_mul_cexp`, `Real.integral_inv_cosh`, `Real.integral_inv_cosh_mul_cos`,
  `Real.integral_inv_cosh_sq_mul_cexp`, `Real.integral_inv_cosh_sq`,
  `Real.integral_inv_cosh_sq_mul_cos`.
* `Real.integral_tanh_mul_inv_cosh_pow_mul_cexp`, `Real.integral_inv_cosh_pow_add_two_mul_cexp`,
  `Real.integral_inv_cosh_cube_mul_cexp`, `Real.integral_inv_cosh_pow_four_mul_cexp`,
  `Real.integral_inv_cosh_pow_four_eq`, `Real.integral_inv_cosh_pow_five_mul_cexp`,
  `Real.integral_inv_cosh_pow_six_mul_cexp`.
* `Real.integral_sq_mul_inv_cosh`, `Real.integral_sq_mul_inv_cosh_sq`,
  `Real.integral_pow_four_mul_inv_cosh_sq`.
* `Real.integral_Ioi_cos_div_cosh_pi_half`, `Real.integral_Ioi_mul_cos_div_sinh_pi_half`.

## References

* S. Navarro-Obregón, L. M. Nieto, J. M. Queiruga, *Inclusion of radiation in the CCM approach
  of the $ϕ^4$ model*, arXiv:2305.00497 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform Interval RealInnerProductSpace Topology

namespace Real

/-! ### 1. Exponential Decay and Global Integrability -/

private lemma inv_cosh_le_two_mul_exp_neg_abs (x : ℝ) :
    (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-|x|) := by
  have hexp_le : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg hx]; linarith [Real.exp_pos x]
  rw [inv_le_iff_one_le_mul₀' (Real.cosh_pos x)]
  have h1 : Real.exp |x| * Real.exp (-|x|) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (by linarith : (1 : ℝ) ≤ (Real.exp |x| / 2) * (2 * Real.exp (-|x|))).trans
    (mul_le_mul_of_nonneg_right hexp_le (by positivity))

private lemma inv_cosh_pow_le_two_pow_mul_exp (n : ℕ) (x : ℝ) :
    (Real.cosh x)⁻¹ ^ n ≤ (2 : ℝ) ^ n * Real.exp (-((n : ℝ) * |x|)) := by
  calc (Real.cosh x)⁻¹ ^ n
      ≤ (2 * Real.exp (-|x|)) ^ n :=
        pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos x).le)
          (inv_cosh_le_two_mul_exp_neg_abs x) n
    _ = (2 : ℝ) ^ n * Real.exp (-((n : ℝ) * |x|)) := by
        rw [mul_pow, ← exp_natCast_mul]; ring_nf

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  simpa [abs_of_pos (Real.cosh_pos x)] using
    sq_le_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq x] : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2)

/-- For every $m \in \mathbb{N}$ and $n \ge 1$, $x \mapsto |x|^m (\cosh x)^{-n}$ is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_abs_pow_mul_inv_cosh_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ |x| ^ m * (Real.cosh x)⁻¹ ^ n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  set c : ℝ := (n : ℝ) / 2
  have hc : 0 < c := half_pos hn_pos
  set K : ℝ := (2 : ℝ) ^ n * (m.factorial : ℝ) * c⁻¹ ^ m
  refine ((TauCeti.integrable_exp_neg_mul_abs hc).const_mul K).mono'
    (((continuous_abs.pow m).mul
      ((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow n)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc0 : 0 ≤ (Real.cosh x)⁻¹ := inv_nonneg.mpr (Real.cosh_pos x).le
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow := Real.pow_div_factorial_le_exp (c * |x|) (by positivity) m
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hxm : |x| ^ m ≤ (m.factorial : ℝ) * c⁻¹ ^ m * Real.exp (c * |x|) := by
    have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (m.factorial : ℝ) * c⁻¹ ^ m)
    have hcm : c⁻¹ ^ m * c ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
    have hcancel : (m.factorial : ℝ) * c⁻¹ ^ m * ((c * |x|) ^ m / (m.factorial : ℝ)) =
        |x| ^ m := by rw [mul_pow]; field_simp [hfac]; linear_combination |x| ^ m * hcm
    linarith
  have hexp : Real.exp (c * |x|) * Real.exp (-((n : ℝ) * |x|)) = Real.exp (-(c * |x|)) := by
    rw [← Real.exp_add]; congr 1; simp only [c]; ring
  calc |x| ^ m * (Real.cosh x)⁻¹ ^ n
      ≤ ((m.factorial : ℝ) * c⁻¹ ^ m * Real.exp (c * |x|)) *
          ((2 : ℝ) ^ n * Real.exp (-((n : ℝ) * |x|))) :=
        mul_le_mul hxm (inv_cosh_pow_le_two_pow_mul_exp n x) (pow_nonneg hc0 n) (by positivity)
    _ = K * Real.exp (-(c * |x|)) := by
        linear_combination (2 : ℝ) ^ n * (m.factorial : ℝ) * c⁻¹ ^ m * hexp

/-- For every $m \in \mathbb{N}$ and $n \ge 1$, $x \mapsto x^m (\cosh x)^{-n}$ is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_pow_mul_inv_cosh_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ x ^ m * (Real.cosh x)⁻¹ ^ n) := by
  refine (integrable_abs_pow_mul_inv_cosh_pow m hn).mono'
    (((continuous_pow m).mul
      ((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow n)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le) n)]

private lemma norm_cexp_I_mul_real_mul_real (k x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- For every $n \ge 1$ and $k \in \mathbb{R}$, the complex Fourier integrand
$x \mapsto (\cosh x)^{-n} e^{i k x}$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_inv_cosh_pow_mul_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Integrable (fun x : ℝ ↦
      ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hbase : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ n) := by
    simpa using integrable_abs_pow_mul_inv_cosh_pow 0 hn
  refine hbase.mono'
    (((Complex.continuous_ofReal.comp
      (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne')).pow n).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_cexp_I_mul_real_mul_real, mul_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le)]

/-- For every $n \ge 1$ and $k \in \mathbb{R}$,
$x \mapsto \tanh x (\cosh x)^{-n} e^{i k x}$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_tanh_mul_inv_cosh_pow_mul_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Integrable (fun x : ℝ ↦ (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hbase : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ n) := by
    simpa using integrable_abs_pow_mul_inv_cosh_pow 0 hn
  refine hbase.mono'
    (((Complex.continuous_ofReal.comp Real.continuous_tanh).mul
      ((Complex.continuous_ofReal.comp
        (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne')).pow n)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc : 0 ≤ (Real.cosh x)⁻¹ := inv_nonneg.mpr (Real.cosh_pos x).le
  rw [norm_mul, norm_mul, norm_cexp_I_mul_real_mul_real, mul_one, Complex.norm_real,
    Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_left (pow_nonneg hc n) (abs_tanh_le_one x)

/-! ### 2. Base Contour Integrals ($n = 1$ and $n = 2$) -/

private lemma integral_boundary_rect_inv_sub {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * Complex.I - p)⁻¹) -
      (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hfr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle (hp.1.1.trans hp.1.2).le (hp.2.1.trans hp.2.2).le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hpc1 := Complex.isPiecewiseC1On_rectBoundary z w
  have hcont : ContinuousOn (Complex.rectBoundary z w) (Set.uIcc 0 4) := hpc1.continuousOn
  have havoid : ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ p := fun t _ h ↦
    hfr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hf_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
    hpc1.intervalIntegrable_deriv
  have hwind := TauCeti.Contour.windingNumber_rectBoundary_eq_one hp
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hf_int] at hwind
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hmul := congrArg (fun c : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) * c) hwind
    rwa [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, mul_one] at hmul
  have hcont_f : ContinuousOn (fun u : ℂ ↦ (u - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦
      hfr (by simp only [Pi.sub_apply, id_eq, sub_eq_zero] at h0; rwa [← h0])
  have hrect := Complex.integral_rectBoundary hcont_f
  have hcomm : (∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) t • (Complex.rectBoundary z w t - p)⁻¹) =
      ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t := by
    congr 1; ext t; simp [smul_eq_mul, mul_comm]
  rw [hcomm, hint_eq] at hrect
  simpa [smul_eq_mul] using hrect.symm

private lemma integral_boundary_rect_inv_sub_sq {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (z.im : ℂ) * Complex.I - p) ^ 2)⁻¹) -
      (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (w.im : ℂ) * Complex.I - p) ^ 2)⁻¹) +
      Complex.I * (∫ y : ℝ in z.im..w.im, (((w.re : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) -
      Complex.I * (∫ y : ℝ in z.im..w.im, (((z.re : ℂ) + (y : ℂ) * Complex.I - p) ^ 2)⁻¹) =
      0 := by
  have hfr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle (hp.1.1.trans hp.1.2).le (hp.2.1.trans hp.2.2).le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hseg {a b : ℝ} {γ : ℝ → ℂ} {c : ℂ} (hcont : Continuous γ) (hγ : ∀ t, HasDerivAt γ c t)
      (hne : ∀ t ∈ uIcc a b, γ t - p ≠ 0) :
      c * (∫ t in a..b, ((γ t - p) ^ 2)⁻¹) = (-(γ b - p)⁻¹) - (-(γ a - p)⁻¹) := by
    have hd : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -(γ s - p)⁻¹) (c * ((γ t - p) ^ 2)⁻¹) t := fun t ht ↦
      ((((hγ t).sub_const p).inv (hne t ht)).neg).congr_deriv (by ring)
    have hi : IntervalIntegrable (fun t : ℝ ↦ c * ((γ t - p) ^ 2)⁻¹) volume a b :=
      (continuousOn_const.mul (((hcont.sub continuous_const).pow 2).continuousOn.inv₀
        fun t ht ↦ pow_ne_zero 2 (hne t ht))).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hh (y : ℝ) (hy : y = z.im ∨ y = w.im) := hseg (a := z.re) (b := w.re)
    (γ := fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) (c := 1)
    (Complex.continuous_ofReal.add continuous_const)
    (fun t ↦ by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I)))
    (fun t ht h0 ↦ hfr (by
      rw [← sub_eq_zero.mp h0, Complex.frontier_rectangle]
      exact Or.inl ⟨by simpa using ht, by simpa using hy⟩))
  have hv (x : ℝ) (hx : x = z.re ∨ x = w.re) := hseg (a := z.im) (b := w.im)
    (γ := fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) (c := Complex.I)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (fun t ↦ by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (x : ℂ))
    (fun t ht h0 ↦ hfr (by
      rw [← sub_eq_zero.mp h0, Complex.frontier_rectangle]
      exact Or.inr ⟨by simpa using hx, by simpa using ht⟩))
  simp only [one_mul] at hh
  rw [hh z.im (Or.inl rfl), hh w.im (Or.inr rfl), hv w.re (Or.inr rfl), hv z.re (Or.inl rfl)]
  ring

private lemma integral_boundary_rect_eq_of_double_pole {f : ℂ → ℂ} {z w p r₁ r₂ L : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u)
    (htend : Tendsto (fun u ↦ f u - (r₂ * ((u - p) ^ 2)⁻¹ + r₁ * (u - p)⁻¹)) (𝓝[≠] p) (𝓝 L)) :
    (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * Complex.I)) -
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * r₁ := by
  have hre_le : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have him_le : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  have hfr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle hre_le him_le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  set P : ℂ → ℂ := fun u ↦ r₂ * ((u - p) ^ 2)⁻¹ + r₁ * (u - p)⁻¹
  set g : ℂ → ℂ := fun u ↦ if u = p then L else f u - P u
  have hP_diff : ∀ {u : ℂ}, u ≠ p → DifferentiableAt ℂ P u := fun {u} hup ↦ by
    have hsub : DifferentiableAt ℂ (fun v : ℂ ↦ v - p) u :=
      differentiableAt_id.sub (differentiableAt_const p)
    exact ((differentiableAt_const r₂).mul ((hsub.pow 2).inv
      (pow_ne_zero 2 (sub_ne_zero.mpr hup)))).add
      ((differentiableAt_const r₁).mul (hsub.inv (sub_ne_zero.mpr hup)))
  have hg_cont : ContinuousOn g (Complex.Rectangle z w) := by
    intro u hu
    by_cases hup : u = p
    · subst hup
      refine ContinuousAt.continuousWithinAt ?_
      have hgu : g u = L := by simp [g]
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hgu]
      exact htend.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
        simp [g, P, Set.mem_compl_singleton_iff.mp hv])
    · exact (((hdiff u hu hup).sub (hP_diff hup)).continuousAt.congr
        (Filter.eventually_of_mem (IsOpen.mem_nhds isOpen_ne hup) fun v (hv : v ≠ p) ↦ by
          simp [g, hv])).continuousWithinAt
  have hrect_zero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g z w ({p} : Set ℂ) (Set.countable_singleton p)
    (by simpa [Complex.Rectangle, Set.uIcc_of_le hre_le, Set.uIcc_of_le him_le] using hg_cont)
    (fun u hu ↦ by
      have ⟨hu_in, hup⟩ : u ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im ∧ u ≠ p := by
        simpa [Set.uIoo, min_eq_left hre_le, max_eq_right hre_le,
          min_eq_left him_le, max_eq_right him_le] using hu
      have hu_rect : u ∈ Complex.Rectangle z w :=
        interior_subset (by rwa [Complex.interior_rectangle hre_le him_le])
      exact ((hdiff u hu_rect hup).sub (hP_diff hup)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (IsOpen.mem_nhds isOpen_ne hup) fun v (hv : v ≠ p) ↦ by
          simp [g, hv]))
  have hedge {a b : ℝ} {γ : ℝ → ℂ} (hγ : Continuous γ)
      (hmem : ∀ t ∈ uIcc a b, γ t ∈ frontier (Complex.Rectangle z w)) :
      (∫ t in a..b, f (γ t)) = (∫ t in a..b, g (γ t)) +
        r₂ * (∫ t in a..b, ((γ t - p) ^ 2)⁻¹) + r₁ * (∫ t in a..b, (γ t - p)⁻¹) := by
    have hne : ∀ t ∈ uIcc a b, γ t ≠ p := fun t ht h ↦ hfr (h ▸ hmem t ht)
    have hg_i : IntervalIntegrable (fun t ↦ g (γ t)) volume a b :=
      (hg_cont.comp hγ.continuousOn fun t ht ↦
        (Complex.isClosed_rectangle z w).closure_subset
          (frontier_subset_closure (hmem t ht))).intervalIntegrable
    have h1_i : IntervalIntegrable (fun t ↦ (γ t - p)⁻¹) volume a b :=
      ((hγ.sub continuous_const).continuousOn.inv₀
        fun t ht ↦ sub_ne_zero.mpr (hne t ht)).intervalIntegrable
    have h2_i : IntervalIntegrable (fun t ↦ ((γ t - p) ^ 2)⁻¹) volume a b :=
      (((hγ.sub continuous_const).pow 2).continuousOn.inv₀
        fun t ht ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hne t ht))).intervalIntegrable
    have hcongr : (∫ t in a..b, f (γ t)) = ∫ t in a..b,
        (g (γ t) + r₂ * ((γ t - p) ^ 2)⁻¹ + r₁ * (γ t - p)⁻¹) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        simp only [g, P]; split_ifs with h
        · exact absurd h (hne t ht)
        · ring
    rw [hcongr, intervalIntegral.integral_add (hg_i.add (h2_i.const_mul r₂)) (h1_i.const_mul r₁),
      intervalIntegral.integral_add hg_i (h2_i.const_mul r₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hh (y : ℝ) (hy : y = z.im ∨ y = w.im) := hedge (a := z.re) (b := w.re)
    (γ := fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
    (Complex.continuous_ofReal.add continuous_const) (fun x hx ↦ by
      rw [Complex.frontier_rectangle]
      refine Or.inl (Complex.mem_reProdIm.mpr ⟨?_, ?_⟩)
      · simpa using hx
      · simpa using hy)
  have hv (x : ℝ) (hx : x = z.re ∨ x = w.re) := hedge (a := z.im) (b := w.im)
    (γ := fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (fun y hy ↦ by
      rw [Complex.frontier_rectangle]
      refine Or.inr (Complex.mem_reProdIm.mpr ⟨?_, ?_⟩)
      · simpa using hx
      · simpa using hy)
  rw [hh z.im (Or.inl rfl), hh w.im (Or.inr rfl), hv w.re (Or.inr rfl), hv z.re (Or.inl rfl)]
  linear_combination hrect_zero + r₂ * integral_boundary_rect_inv_sub_sq hp +
    r₁ * integral_boundary_rect_inv_sub hp

private lemma ccosh_ne_zero_of_im_mem_Icc {u : ℂ} (h0 : 0 ≤ u.im) (hpi : u.im ≤ Real.pi)
    (hne : u ≠ ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) :
    Complex.cosh u ≠ 0 := by
  intro hc
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff] at hc
  rcases hc with ⟨m, hm⟩
  have him : (u * Complex.I).im = (((2 * (m : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ).im := by
    exact_mod_cast congrArg Complex.im hm
  have hre : (u * Complex.I).re = (((2 * (m : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ).re := by
    exact_mod_cast congrArg Complex.re hm
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    Complex.ofReal_im, Complex.mul_re, zero_sub, Complex.ofReal_re] at him hre
  have hm_lo : (-2 : ℤ) ≤ 2 * m + 1 := by
    exact_mod_cast (by nlinarith [Real.pi_pos] : (-2 : ℝ) ≤ 2 * (m : ℝ) + 1)
  have hm_hi : 2 * m + 1 ≤ 0 := by
    exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (m : ℝ) + 1 ≤ 0)
  have hm_eq : m = -1 := by omega
  apply hne
  apply Complex.ext
  · simpa using him
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
    rw [hm_eq] at hre; push_cast at hre; linarith

private lemma abs_sinh_le_norm_ccosh (x y : ℝ) :
    |Real.sinh x| ≤ ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hn1 : ‖Complex.exp z‖ = Real.exp x := by rw [Complex.norm_exp]; simp [z]
  have hn2 : ‖Complex.exp (-z)‖ = Real.exp (-x) := by rw [Complex.norm_exp]; simp [z]
  have h1 : Real.exp x - Real.exp (-x) ≤ ‖Complex.exp z + Complex.exp (-z)‖ := by
    simpa [hn1, hn2] using norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
  have h2 : Real.exp (-x) - Real.exp x ≤ ‖Complex.exp z + Complex.exp (-z)‖ := by
    simpa [hn1, hn2, add_comm] using norm_sub_norm_le (Complex.exp (-z)) (-Complex.exp z)
  rw [Real.sinh_eq, Complex.cosh, abs_div, show |(2 : ℝ)| = 2 by norm_num, norm_div,
    Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, h1⟩) two_pos.le

private lemma ccosh_add_pi_I (u : ℂ) :
    Complex.cosh (u + (Real.pi : ℂ) * Complex.I) = -Complex.cosh u := by
  rw [Complex.cosh_add]
  have hc : Complex.cosh ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [← Complex.cos_mul_I, show (Real.pi : ℂ) * Complex.I * Complex.I = -(Real.pi : ℂ) by
      rw [mul_assoc, Complex.I_mul_I]; ring, Complex.cos_neg, ← Complex.ofReal_cos, Real.cos_pi]
    simp
  have hs : Complex.sinh ((Real.pi : ℂ) * Complex.I) = 0 := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi]; simp
  rw [hc, hs]; ring

private lemma ccosh_pi_div_two_I_add (w : ℂ) :
    Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.I + w) = Complex.I * Complex.sinh w := by
  rw [Complex.cosh_add]
  have hc : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [← Complex.cos_mul_I, show (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * Complex.I =
      -((Real.pi / 2 : ℝ) : ℂ) by rw [mul_assoc, Complex.I_mul_I]; ring,
      Complex.cos_neg, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hs : Complex.sinh (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  rw [hc, hs]; ring

private lemma tendsto_vert_edge_inv_cosh_pow (k : ℝ) {n : ℕ} (hn : 1 ≤ n) (sgn : ℝ)
    (hsgn : |sgn| = 1) :
    Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..Real.pi,
      Complex.exp (Complex.I * (k : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
        Complex.cosh (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ n) atTop (𝓝 0) := by
  set M : ℝ := Real.exp (|k| * Real.pi)
  have hsinh_top : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop.atTop_div_const two_pos).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.sinh_eq]
    linarith [Real.exp_le_one_iff.mpr (by linarith : -R ≤ 0)]
  have hlim : Tendsto (fun R : ℝ ↦ M * |Real.pi - 0| / Real.sinh R ^ n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := M * |Real.pi - 0|)).div_atTop
      ((tendsto_pow_atTop (Nat.ne_zero_of_lt hn)).comp hsinh_top)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hsinh_pos : 0 < Real.sinh R := Real.sinh_pos_iff.mpr (by linarith)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M / Real.sinh R ^ n)
    fun y hy ↦ ?_).trans_eq (by ring)
  rw [uIoc_of_le Real.pi_pos.le] at hy
  have hre : (Complex.I * (k : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -k * y := by
    simp [mul_add, ← mul_assoc]
  have hexp : ‖Complex.exp
      (Complex.I * (k : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M := by
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg, abs_of_pos hy.1]
    exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg k)
  have hcosh : Real.sinh R ≤ ‖Complex.cosh (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have h1 := abs_sinh_le_norm_ccosh (sgn * R) y
    rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
    · simpa [abs_of_pos hsinh_pos] using h1
    · simpa [Real.sinh_neg, abs_of_pos hsinh_pos] using h1
  rw [norm_div, norm_pow]
  exact div_le_div₀ (by positivity) hexp (pow_pos hsinh_pos n)
    (pow_le_pow_left₀ hsinh_pos.le hcosh n)

private lemma strip_contour_formula {f : ℂ → ℂ} {α r₁ r₂ L : ℂ}
    (hf_int : Integrable (fun x : ℝ ↦ f (x : ℂ)))
    (htop : ∀ x : ℝ, f ((x : ℂ) + (Real.pi : ℂ) * Complex.I) = α * f (x : ℂ))
    (hdiff : ∀ u : ℂ, 0 ≤ u.im → u.im ≤ Real.pi →
      u ≠ ((Real.pi / 2 : ℝ) : ℂ) * Complex.I → DifferentiableAt ℂ f u)
    (htend : Tendsto (fun u ↦ f u -
      (r₂ * ((u - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹ +
        r₁ * (u - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)⁻¹))
      (𝓝[≠] (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 L))
    (hv_pos : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..Real.pi,
      f ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0))
    (hv_neg : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..Real.pi,
      f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    (1 - α) * (∫ x : ℝ, f (x : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I * r₁ := by
  set p : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hrect : ∀ R : ℝ, 0 < R →
      (1 - α) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) * Complex.I * r₁ := by
    intro R hR
    set z : ℂ := ((-R : ℝ) : ℂ)
    set w : ℂ := (R : ℂ) + (Real.pi : ℂ) * Complex.I
    have hp_in : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
      simp only [p, z, w, Complex.mem_reProdIm, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
        Complex.add_re, add_zero, Complex.mul_im, Complex.add_im, zero_add, mem_Ioo]
      exact ⟨⟨by linarith, hR⟩, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩⟩
    have hbd := integral_boundary_rect_eq_of_double_pole hp_in (fun u hu hup ↦ by
      have him : u.im ∈ Icc 0 Real.pi := by
        simpa [z, w, uIcc_of_le Real.pi_pos.le] using hu.2
      exact hdiff u him.1 him.2 hup) htend
    simp only [z, w, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hbd
    have hbot : (∫ x : ℝ in (-R)..R, f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
        ∫ x : ℝ in (-R)..R, f (x : ℂ) := by simp
    have htop' : (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) =
        α * ∫ x : ℝ in (-R)..R, f (x : ℂ) := by
      simp_rw [htop, intervalIntegral.integral_const_mul]
    rw [hbot, htop'] at hbd
    linear_combination hbd
  have hint_tend := MeasureTheory.intervalIntegral_tendsto_integral hf_int
    tendsto_neg_atTop_atBot tendsto_id
  have hlhs : Tendsto (fun R : ℝ ↦
      (1 - α) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 ((1 - α) * ∫ x : ℝ, f (x : ℂ))) := by
    simpa using ((hint_tend.const_mul (1 - α)).add (hv_pos.const_mul Complex.I)).sub
      (hv_neg.const_mul Complex.I)
  exact tendsto_nhds_unique hlhs (tendsto_const_nhds.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (hrect R hR).symm))

private lemma dslope_sinh_expansion :
    ∃ h₁ h₃ : ℂ → ℂ, Continuous h₁ ∧ Continuous h₃ ∧ h₁ 0 = 1 ∧
      ∀ w : ℂ, Complex.sinh w = w * h₁ w ∧ h₁ w = 1 + w ^ 2 * h₃ w := by
  let h₁ : ℂ → ℂ := dslope Complex.sinh 0
  have hh₁_diff : Differentiable ℂ h₁ := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr
      Complex.differentiable_sinh.differentiableOn
  have hh₁_zero : h₁ 0 = 1 := by simp [h₁, dslope_same, Complex.deriv_sinh]
  have hh₁_even : ∀ w : ℂ, h₁ (-w) = h₁ w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · simp [h₁, dslope_of_ne _ hw, dslope_of_ne _ (neg_ne_zero.mpr hw), Complex.sinh_neg,
        slope_def_field]
  have hderiv_h₁ : deriv h₁ 0 = 0 := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ h₁ (-w)) (-deriv h₁ 0) 0 :=
      ((hh₁_diff.differentiableAt (x := -(0 : ℂ))).hasDerivAt.comp (0 : ℂ)
        (hasDerivAt_id (0 : ℂ)).neg).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun w : ℂ ↦ h₁ (-w)) (deriv h₁ 0) 0 := by
      simpa [funext hh₁_even] using (hh₁_diff.differentiableAt (x := 0)).hasDerivAt
    linear_combination -(hd1.unique hd2) / 2
  let h₂ : ℂ → ℂ := dslope h₁ 0
  have hh₂_diff : Differentiable ℂ h₂ := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr hh₁_diff.differentiableOn
  have hh₂_zero : h₂ 0 = 0 := by simp [h₂, dslope_same, hderiv_h₁]
  let h₃ : ℂ → ℂ := dslope h₂ 0
  have hh₃_diff : Differentiable ℂ h₃ := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr hh₂_diff.differentiableOn
  refine ⟨h₁, h₃, hh₁_diff.continuous, hh₃_diff.continuous, hh₁_zero, fun w ↦ ⟨?_, ?_⟩⟩
  · have h := sub_smul_dslope Complex.sinh 0 w
    simp only [sub_zero, Complex.sinh_zero, smul_eq_mul] at h; exact h.symm
  · have ha := sub_smul_dslope h₁ 0 w
    have hb := sub_smul_dslope h₂ 0 w
    simp only [sub_zero, hh₁_zero, hh₂_zero, smul_eq_mul] at ha hb
    change w * h₂ w = h₁ w - 1 at ha; change w * h₃ w = h₂ w at hb
    linear_combination -ha - w * hb

private lemma dslope_cexp_expansion (k : ℝ) :
    ∃ e₁ e₂ : ℂ → ℂ, Continuous e₁ ∧ Continuous e₂ ∧
      ∀ w : ℂ, Complex.exp (Complex.I * (k : ℂ) * w) = 1 + w * e₁ w ∧
        Complex.exp (Complex.I * (k : ℂ) * w) =
          1 + Complex.I * (k : ℂ) * w + w ^ 2 * e₂ w := by
  let E : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (k : ℂ) * w)
  have hE_diff : Differentiable ℂ E := ((differentiable_const _).mul differentiable_id).cexp
  have hE_deriv : deriv E 0 = Complex.I * (k : ℂ) := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (Complex.I * (k : ℂ))).cexp).deriv
  let e₁ : ℂ → ℂ := dslope E 0
  have he₁_diff : Differentiable ℂ e₁ := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr hE_diff.differentiableOn
  let e₂ : ℂ → ℂ := dslope e₁ 0
  have he₂_diff : Differentiable ℂ e₂ := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr he₁_diff.differentiableOn
  refine ⟨e₁, e₂, he₁_diff.continuous, he₂_diff.continuous, fun w ↦ ?_⟩
  have ha := sub_smul_dslope E 0 w
  have hb := sub_smul_dslope e₁ 0 w
  simp only [E, e₁, sub_zero, mul_zero, Complex.exp_zero, dslope_same, hE_deriv,
    smul_eq_mul] at ha hb
  change w * e₁ w = E w - 1 at ha; change w * e₂ w = e₁ w - Complex.I * (k : ℂ) at hb
  exact ⟨by linear_combination -ha, by linear_combination -ha - w * hb⟩

private lemma cexp_pi_div_two_I_add (k : ℝ) (w : ℂ) :
    Complex.exp (Complex.I * (k : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I + w)) =
      (Real.exp (-(Real.pi * k / 2)) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * w) := by
  rw [mul_add, Complex.exp_add, show Complex.I * (k : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) *
      Complex.I) = ((-(Real.pi * k / 2) : ℝ) : ℂ) by
    calc _ = (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring, Complex.ofReal_exp]

private lemma cexp_add_pi_I (k x : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) =
      (Real.exp (-(Real.pi * k)) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [mul_add, Complex.exp_add, mul_comm, show Complex.I * (k : ℂ) * ((Real.pi : ℂ) *
      Complex.I) = ((-(Real.pi * k) : ℝ) : ℂ) by
    calc _ = (k : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring, Complex.ofReal_exp]

/-- The Fourier integral of hyperbolic secant:
$\int_{\mathbb{R}} (\cosh x)^{-1} e^{i k x}\,dx = \pi / \cosh(\pi k / 2)$ for all
$k \in \mathbb{R}$. -/
theorem integral_inv_cosh_mul_cexp (k : ℝ) :
    (∫ x : ℝ, ((Real.cosh x)⁻¹ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi / Real.cosh (Real.pi * k / 2) : ℝ) : ℂ) := by
  set p : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  set c : ℂ := (Real.exp (-(Real.pi * k / 2)) : ℂ)
  set f : ℂ → ℂ := fun u ↦ Complex.exp (Complex.I * (k : ℂ) * u) / Complex.cosh u
  rcases dslope_sinh_expansion with ⟨h₁, h₃, hh₁_cont, hh₃_cont, hh₁_zero, hsinh⟩
  rcases dslope_cexp_expansion k with ⟨e₁, _, he₁_cont, _, hexp⟩
  let q : ℂ → ℂ := fun u ↦ (c / Complex.I) * (e₁ (u - p) - (u - p) * h₃ (u - p)) / h₁ (u - p)
  have hsub : Continuous (fun u : ℂ ↦ u - p) := continuous_id.sub continuous_const
  have hq_cont : ContinuousAt q p :=
    ((continuous_const.mul ((he₁_cont.comp hsub).sub
      (hsub.mul (hh₃_cont.comp hsub)))).continuousAt).div
      (hh₁_cont.comp hsub).continuousAt (by simp [hh₁_zero])
  have htend : Tendsto (fun u ↦ f u - (0 * ((u - p) ^ 2)⁻¹ + (c / Complex.I) * (u - p)⁻¹))
      (𝓝[≠] p) (𝓝 (q p)) := by
    have hp0 : h₁ (p - p) ≠ 0 := by rw [sub_self, hh₁_zero]; exact one_ne_zero
    have hnhds : ∀ᶠ u in 𝓝[≠] p, u ≠ p ∧ h₁ (u - p) ≠ 0 :=
      eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem
        ((isOpen_ne.preimage (hh₁_cont.comp hsub)).mem_nhds hp0) fun u hu hup ↦ ⟨hup, hu⟩)
    refine (hq_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hnhds.mono fun u ⟨hup, hh1⟩ ↦ ?_)
    set w : ℂ := u - p
    have hw : w ≠ 0 := sub_ne_zero.mpr hup
    have hfu : f u = c * Complex.exp (Complex.I * (k : ℂ) * w) / (Complex.I * (w * h₁ w)) := by
      dsimp only [f]
      rw [show u = p + w by simp [w], cexp_pi_div_two_I_add, ccosh_pi_div_two_I_add, (hsinh w).1]
    change q u = f u - (0 * (w ^ 2)⁻¹ + (c / Complex.I) * w⁻¹)
    have hqu : q u = (c / Complex.I) * (e₁ w - w * h₃ w) / h₁ w := rfl
    rw [hqu, hfu, zero_mul, zero_add]
    have hnum : Complex.exp (Complex.I * (k : ℂ) * w) - h₁ w = w * (e₁ w - w * h₃ w) := by
      linear_combination (hexp w).1 - (hsinh w).2
    field_simp [hw, hh1, Complex.I_ne_zero]
    rw [show Complex.I * w * (k : ℂ) = Complex.I * (k : ℂ) * w by ring]
    linear_combination c * hnum.symm
  have hf_eq : (fun x : ℝ ↦ f (x : ℂ)) = fun x : ℝ ↦
      ((Real.cosh x)⁻¹ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext x; simp [f, Complex.ofReal_cosh, div_eq_inv_mul, mul_comm]
  have hcont_eq := strip_contour_formula (f := f) (α := -(Real.exp (-(Real.pi * k)) : ℂ))
    (by rw [hf_eq]; simpa using integrable_inv_cosh_pow_mul_cexp le_rfl k)
    (fun x ↦ by simp only [f, ccosh_add_pi_I, cexp_add_pi_I]; ring)
    (fun u h0 hpi hup ↦ (((differentiableAt_const _).mul differentiableAt_id).cexp).div
      Complex.differentiable_cosh.differentiableAt (ccosh_ne_zero_of_im_mem_Icc h0 hpi hup))
    htend (by simpa [f] using tendsto_vert_edge_inv_cosh_pow k le_rfl 1 (by simp))
    (by simpa [f] using tendsto_vert_edge_inv_cosh_pow k le_rfl (-1) (by simp))
  rw [hf_eq] at hcont_eq
  have hden_eq : 1 + Real.exp (-(Real.pi * k)) =
      2 * Real.exp (-(Real.pi * k / 2)) * Real.cosh (Real.pi * k / 2) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(Real.pi * k / 2)) * Real.exp (Real.pi * k / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-(Real.pi * k / 2)) * Real.exp (-(Real.pi * k / 2)) =
        Real.exp (-(Real.pi * k)) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hden_ne : (1 - -(Real.exp (-(Real.pi * k)) : ℂ)) ≠ 0 := by
    rw [sub_neg_eq_add]
    exact_mod_cast (by positivity : 0 < 1 + Real.exp (-(Real.pi * k))).ne'
  apply mul_left_cancel₀ hden_ne
  rw [hcont_eq]
  have hrhs : 2 * (Real.pi : ℂ) * Complex.I * (c / Complex.I) =
      ((2 * Real.pi * Real.exp (-(Real.pi * k / 2)) : ℝ) : ℂ) := by
    simp only [c]; field_simp [Complex.I_ne_zero]; push_cast; ring
  have hreal : (1 + Real.exp (-(Real.pi * k))) * (Real.pi / Real.cosh (Real.pi * k / 2)) =
      2 * Real.pi * Real.exp (-(Real.pi * k / 2)) := by
    rw [hden_eq]; field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne']
  rw [hrhs, sub_neg_eq_add]
  exact_mod_cast hreal.symm

private lemma re_ofReal_mul_cexp_I (a k x : ℝ) :
    ((a : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re = a * Real.cos (k * x) := by
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]

/-- The real cosine Fourier integral of hyperbolic secant:
$\int_{\mathbb{R}} (\cosh x)^{-1} \cos(k x)\,dx = \pi / \cosh(\pi k / 2)$ for all
$k \in \mathbb{R}$. -/
theorem integral_inv_cosh_mul_cos (k : ℝ) :
    (∫ x : ℝ, (Real.cosh x)⁻¹ * Real.cos (k * x)) = Real.pi / Real.cosh (Real.pi * k / 2) := by
  have h := congrArg Complex.re (integral_inv_cosh_mul_cexp k)
  have hint := integrable_inv_cosh_pow_mul_cexp (n := 1) le_rfl k
  simp only [pow_one, Complex.ofReal_inv] at hint
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, Complex.ofReal_re] at h
  simp only [Complex.reCLM_apply, ← Complex.ofReal_inv] at h
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (re_ofReal_mul_cexp_I (Real.cosh x)⁻¹ k x).symm)).trans h

/-- Total integral of hyperbolic secant on $\mathbb{R}$:
$\int_{\mathbb{R}} (\cosh x)^{-1}\,dx = \pi$. -/
theorem integral_inv_cosh : (∫ x : ℝ, (Real.cosh x)⁻¹) = Real.pi := by
  simpa using integral_inv_cosh_mul_cos 0

private lemma sinh_ne_zero_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.sinh u ≠ 0 := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact (Real.sinh_neg_iff.mpr hlt).ne
  · exact (Real.sinh_pos_iff.mpr hgt).ne'

private lemma sinh_mul_integral_inv_cosh_sq_mul_cexp (k : ℝ) :
    (Real.sinh (Real.pi * k / 2) : ℂ) *
      (∫ x : ℝ, (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi * k : ℝ) : ℂ) := by
  set p : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  set c : ℂ := (Real.exp (-(Real.pi * k / 2)) : ℂ)
  set f : ℂ → ℂ := fun u ↦ Complex.exp (Complex.I * (k : ℂ) * u) / Complex.cosh u ^ 2
  rcases dslope_sinh_expansion with ⟨h₁, h₃, hh₁_cont, hh₃_cont, hh₁_zero, hsinh⟩
  rcases dslope_cexp_expansion k with ⟨_, e₂, _, he₂_cont, hexp⟩
  let q : ℂ → ℂ := fun u ↦
    c * ((1 + Complex.I * (k : ℂ) * (u - p)) *
      (2 * h₃ (u - p) + (u - p) ^ 2 * h₃ (u - p) ^ 2) - e₂ (u - p)) / h₁ (u - p) ^ 2
  have hsub : Continuous (fun u : ℂ ↦ u - p) := continuous_id.sub continuous_const
  have hq_cont : ContinuousAt q p :=
    (continuous_const.mul ((((continuous_const.add (continuous_const.mul hsub)).mul
      ((continuous_const.mul (hh₃_cont.comp hsub)).add
        ((hsub.pow 2).mul ((hh₃_cont.comp hsub).pow 2)))).sub
      (he₂_cont.comp hsub)))).continuousAt.div
      ((hh₁_cont.comp hsub).pow 2).continuousAt (by simp [hh₁_zero])
  have htend : Tendsto (fun u ↦ f u -
      ((-c) * ((u - p) ^ 2)⁻¹ + (-Complex.I * (k : ℂ) * c) * (u - p)⁻¹))
      (𝓝[≠] p) (𝓝 (q p)) := by
    have hp0 : h₁ (p - p) ≠ 0 := by rw [sub_self, hh₁_zero]; exact one_ne_zero
    have hnhds : ∀ᶠ u in 𝓝[≠] p, u ≠ p ∧ h₁ (u - p) ≠ 0 :=
      eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem
        ((isOpen_ne.preimage (hh₁_cont.comp hsub)).mem_nhds hp0) fun u hu hup ↦ ⟨hup, hu⟩)
    refine (hq_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hnhds.mono fun u ⟨hup, hh1⟩ ↦ ?_)
    set w : ℂ := u - p
    have hw : w ≠ 0 := sub_ne_zero.mpr hup
    have hfu : f u = c * Complex.exp (Complex.I * (k : ℂ) * w) / (-(w ^ 2 * h₁ w ^ 2)) := by
      dsimp only [f]
      rw [show u = p + w by simp [w], cexp_pi_div_two_I_add, ccosh_pi_div_two_I_add, (hsinh w).1,
        show (Complex.I * (w * h₁ w)) ^ 2 = -(w ^ 2 * h₁ w ^ 2) by
          calc _ = (Complex.I * Complex.I) * (w ^ 2 * h₁ w ^ 2) := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring]
    change q u = f u - ((-c) * (w ^ 2)⁻¹ + (-Complex.I * (k : ℂ) * c) * w⁻¹)
    have hqu : q u = c * ((1 + Complex.I * (k : ℂ) * w) *
        (2 * h₃ w + w ^ 2 * h₃ w ^ 2) - e₂ w) / h₁ w ^ 2 := rfl
    rw [hqu, hfu]
    have hhw_sq : h₁ w ^ 2 = (1 + w ^ 2 * h₃ w) ^ 2 := by rw [(hsinh w).2]
    have hnum : (1 + Complex.I * (k : ℂ) * w) * h₁ w ^ 2 -
        Complex.exp (Complex.I * (k : ℂ) * w) =
        w ^ 2 * ((1 + Complex.I * (k : ℂ) * w) * (2 * h₃ w + w ^ 2 * h₃ w ^ 2) - e₂ w) := by
      linear_combination (1 + Complex.I * (k : ℂ) * w) * hhw_sq - (hexp w).2
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have hh12 : h₁ w ^ 2 ≠ 0 := pow_ne_zero 2 hh1
    field_simp [hw, hw2, hh1, hh12]
    linear_combination -c * hnum
  have hf_eq : (fun x : ℝ ↦ f (x : ℂ)) = fun x : ℝ ↦
      (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext x; simp only [f]; push_cast; ring
  have hcont_eq := strip_contour_formula (f := f) (α := (Real.exp (-(Real.pi * k)) : ℂ))
    (by rw [hf_eq]; simpa using integrable_inv_cosh_pow_mul_cexp (by decide : 1 ≤ 2) k)
    (fun x ↦ by simp only [f, ccosh_add_pi_I, cexp_add_pi_I]; ring)
    (fun u h0 hpi hup ↦ (((differentiableAt_const _).mul differentiableAt_id).cexp).div
      (Complex.differentiable_cosh.differentiableAt.pow 2)
      (pow_ne_zero 2 (ccosh_ne_zero_of_im_mem_Icc h0 hpi hup)))
    htend (by simpa [f] using tendsto_vert_edge_inv_cosh_pow k (by decide : 1 ≤ 2) 1 (by simp))
    (by simpa [f] using tendsto_vert_edge_inv_cosh_pow k (by decide : 1 ≤ 2) (-1) (by simp))
  rw [hf_eq] at hcont_eq
  have hden_eq : 1 - Real.exp (-(Real.pi * k)) =
      2 * Real.exp (-(Real.pi * k / 2)) * Real.sinh (Real.pi * k / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(Real.pi * k / 2)) * Real.exp (Real.pi * k / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-(Real.pi * k / 2)) * Real.exp (-(Real.pi * k / 2)) =
        Real.exp (-(Real.pi * k)) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hexp2_ne : ((2 * Real.exp (-(Real.pi * k / 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 2 * Real.exp (-(Real.pi * k / 2))).ne'
  apply mul_left_cancel₀ hexp2_ne
  calc ((2 * Real.exp (-(Real.pi * k / 2)) : ℝ) : ℂ) *
        ((Real.sinh (Real.pi * k / 2) : ℂ) * _)
      = (1 - (Real.exp (-(Real.pi * k)) : ℂ)) * _ := by
          rw [show (1 : ℂ) - (Real.exp (-(Real.pi * k)) : ℂ) =
            ((1 - Real.exp (-(Real.pi * k)) : ℝ) : ℂ) by push_cast; rfl, hden_eq]
          push_cast; ring
    _ = 2 * (Real.pi : ℂ) * Complex.I * (-Complex.I * (k : ℂ) * c) := hcont_eq
    _ = ((2 * Real.exp (-(Real.pi * k / 2)) : ℝ) : ℂ) * ((Real.pi * k : ℝ) : ℂ) := by
          calc _ = -(2 * (Real.pi : ℂ) * (k : ℂ) * c * (Complex.I * Complex.I)) := by ring
            _ = _ := by rw [Complex.I_mul_I]; simp only [c]; push_cast; ring

/-- The Fourier integral of squared hyperbolic secant away from zero frequency:
$\int_{\mathbb{R}} (\cosh x)^{-2} e^{i k x}\,dx = \pi k / \sinh(\pi k / 2)$ for $k \ne 0$. -/
theorem integral_inv_cosh_sq_mul_cexp {k : ℝ} (hk : k ≠ 0) :
    (∫ x : ℝ, (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi * k / Real.sinh (Real.pi * k / 2) : ℝ) : ℂ) := by
  have hsinh_ne : Real.sinh (Real.pi * k / 2) ≠ 0 :=
    sinh_ne_zero_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hk) two_ne_zero)
  apply mul_left_cancel₀ (by exact_mod_cast hsinh_ne : (Real.sinh (Real.pi * k / 2) : ℂ) ≠ 0)
  rw [sinh_mul_integral_inv_cosh_sq_mul_cexp k]
  exact_mod_cast (mul_div_cancel₀ (Real.pi * k) hsinh_ne).symm

/-- Total integral of squared hyperbolic secant on $\mathbb{R}$:
$\int_{\mathbb{R}} (\cosh x)^{-2}\,dx = 2$. -/
theorem integral_inv_cosh_sq : (∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2) = 2 := by
  simpa [one_div, inv_pow] using TauCeti.integral_one_div_cosh_sq

private lemma sinh_mul_integral_inv_cosh_sq_mul_cos (k : ℝ) :
    Real.sinh (Real.pi * k / 2) * (∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 * Real.cos (k * x)) =
      Real.pi * k := by
  have h := congrArg Complex.re (sinh_mul_integral_inv_cosh_sq_mul_cexp k)
  have hint : Integrable (fun x : ℝ ↦ (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
    simpa using integrable_inv_cosh_pow_mul_cexp (by decide : 1 ≤ 2) k
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h
  refine Eq.trans ?_ h
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (re_ofReal_mul_cexp_I ((Real.cosh x)⁻¹ ^ 2) k x).symm)

/-- The real cosine Fourier integral of squared hyperbolic secant:
$\int_{\mathbb{R}} (\cosh x)^{-2} \cos(k x)\,dx = \pi k / \sinh(\pi k / 2)$ for $k \ne 0$. -/
theorem integral_inv_cosh_sq_mul_cos {k : ℝ} (hk : k ≠ 0) :
    (∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 * Real.cos (k * x)) =
      Real.pi * k / Real.sinh (Real.pi * k / 2) := by
  have hsinh_ne : Real.sinh (Real.pi * k / 2) ≠ 0 :=
    sinh_ne_zero_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hk) two_ne_zero)
  rw [eq_div_iff hsinh_ne, mul_comm]
  exact sinh_mul_integral_inv_cosh_sq_mul_cos k

/-! ### 3. Integration-by-Parts Recurrences and Higher Powers -/

private lemma hasDerivAt_inv_cosh_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ n)
      (-(n : ℝ) * Real.tanh x * (Real.cosh x)⁻¹ ^ n) x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hasDerivAt_const x (1 : ℝ)
  · refine ((Real.hasDerivAt_inv_cosh x).pow n).congr_deriv ?_
    have hsub : (Real.cosh x)⁻¹ ^ (n - 1) * (Real.cosh x)⁻¹ = (Real.cosh x)⁻¹ ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    linear_combination -(n : ℝ) * Real.tanh x * hsub

private lemma ibp_cexp {u u' : ℝ → ℂ} (k : ℝ) (hu : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (huv : Integrable (fun x : ℝ ↦ u x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))))
    (hu'v : Integrable (fun x : ℝ ↦ u' x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) :
    (Complex.I * (k : ℂ)) *
      (∫ x : ℝ, u x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      -(∫ x : ℝ, u' x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let v' : ℝ → ℂ := fun x ↦ Complex.I * (k : ℂ) * v x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦
    (((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp).congr_deriv
      (by simp [v, v', mul_comm])
  have huv' : Integrable (u * v') := by
    have : u * v' = fun x ↦ (Complex.I * (k : ℂ)) * (u x * v x) := by ext x; simp [v']; ring
    rw [this]; exact huv.const_mul _
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hu x) hv huv' hu'v huv
  rw [← hibp, ← integral_const_mul]
  congr 1; ext x; simp [v, v']; ring

/-- Integration-by-parts identity relating $\int_{\mathbb{R}} \tanh x (\cosh x)^{-n} e^{i k x}\,dx$
to $\int_{\mathbb{R}} (\cosh x)^{-n} e^{i k x}\,dx$ for every $n \ge 1$ and $k \in \mathbb{R}$. -/
theorem integral_tanh_mul_inv_cosh_pow_mul_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    (∫ x : ℝ, (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      (Complex.I * (k : ℂ) / (n : ℂ)) *
        ∫ x : ℝ, ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  have hibp := ibp_cexp (u := fun x ↦ ((Real.cosh x)⁻¹ ^ n : ℂ))
    (u' := fun x ↦ -(n : ℂ) * ((Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ))) k
    (fun x ↦ by
      convert (hasDerivAt_inv_cosh_pow n x).ofReal_comp using 1
      · ext y; push_cast; rfl
      · push_cast; ring)
    (integrable_inv_cosh_pow_mul_cexp hn k)
    (by
      have : (fun x : ℝ ↦ -(n : ℂ) * ((Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
          fun x ↦ -(n : ℂ) * ((Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by ext x; ring
      rw [this]; exact (integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k).const_mul _)
  have hrhs : -(∫ x : ℝ, -(n : ℂ) * ((Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      (n : ℂ) * ∫ x : ℝ, (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [← integral_neg, ← integral_const_mul]; congr 1; ext x; ring
  rw [hrhs] at hibp
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn)
  apply mul_left_cancel₀ hn_ne
  rw [← hibp]; field_simp [hn_ne]

/-- Two-step integration-by-parts recurrence for the Fourier transform of $(\cosh x)^{-n}$ for
every $n \ge 1$ and $k \in \mathbb{R}$. -/
theorem integral_inv_cosh_pow_add_two_mul_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ (n + 2) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      (((k ^ 2 + (n : ℝ) ^ 2) / ((n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) *
        ∫ x : ℝ, ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  let u' : ℝ → ℂ := fun x ↦
    ((n : ℂ) + 1) * ((Real.cosh x)⁻¹ ^ (n + 2) : ℂ) - (n : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ)
  have hibp := ibp_cexp (u := fun x ↦ (Real.tanh x : ℂ) * ((Real.cosh x)⁻¹ ^ n : ℂ)) (u' := u') k
    (fun x ↦ by
      have hd_r : HasDerivAt (fun y : ℝ ↦ Real.tanh y * (Real.cosh y)⁻¹ ^ n)
          (((n : ℝ) + 1) * (Real.cosh x)⁻¹ ^ (n + 2) - (n : ℝ) * (Real.cosh x)⁻¹ ^ n) x := by
        refine ((Real.hasDerivAt_tanh x).mul (hasDerivAt_inv_cosh_pow n x)).congr_deriv ?_
        have hsq := Real.one_sub_tanh_sq x
        rw [one_div, ← inv_pow] at hsq
        have ht2 : Real.tanh x ^ 2 = 1 - (Real.cosh x)⁻¹ ^ 2 := by linarith
        rw [pow_add, one_div, ← inv_pow]
        calc (Real.cosh x)⁻¹ ^ 2 * (Real.cosh x)⁻¹ ^ n +
              Real.tanh x * (-(n : ℝ) * Real.tanh x * (Real.cosh x)⁻¹ ^ n)
            = (Real.cosh x)⁻¹ ^ 2 * (Real.cosh x)⁻¹ ^ n -
                (n : ℝ) * (Real.tanh x ^ 2) * (Real.cosh x)⁻¹ ^ n := by ring
          _ = (Real.cosh x)⁻¹ ^ 2 * (Real.cosh x)⁻¹ ^ n -
                (n : ℝ) * (1 - (Real.cosh x)⁻¹ ^ 2) * (Real.cosh x)⁻¹ ^ n := by rw [ht2]
          _ = ((n : ℝ) + 1) * ((Real.cosh x)⁻¹ ^ n * (Real.cosh x)⁻¹ ^ 2) -
                (n : ℝ) * (Real.cosh x)⁻¹ ^ n := by ring
      convert hd_r.ofReal_comp using 1
      · ext y; push_cast; rfl
      · simp only [u']; push_cast; ring)
    (integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k)
    (by
      have : (fun x : ℝ ↦ u' x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
          fun x ↦ ((n : ℂ) + 1) * (((Real.cosh x)⁻¹ ^ (n + 2) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
            (n : ℂ) * (((Real.cosh x)⁻¹ ^ n : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by ext x; simp [u']; ring
      rw [this]
      exact ((integrable_inv_cosh_pow_mul_cexp (by omega) k).const_mul _).sub
        ((integrable_inv_cosh_pow_mul_cexp hn k).const_mul _))
  set In : ℂ := ∫ x : ℝ, ((Real.cosh x)⁻¹ ^ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  set In2 : ℂ := ∫ x : ℝ, ((Real.cosh x)⁻¹ ^ (n + 2) : ℂ) *
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  rw [integral_tanh_mul_inv_cosh_pow_mul_cexp hn k] at hibp
  have hrhs : (∫ x : ℝ, u' x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((n : ℂ) + 1) * In2 - (n : ℂ) * In := by
    have : (fun x : ℝ ↦ u' x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
        fun x ↦ ((n : ℂ) + 1) * (((Real.cosh x)⁻¹ ^ (n + 2) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
          (n : ℂ) * (((Real.cosh x)⁻¹ ^ n : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by ext x; simp [u']; ring
    rw [this, integral_sub ((integrable_inv_cosh_pow_mul_cexp (by omega) k).const_mul _)
      ((integrable_inv_cosh_pow_mul_cexp hn k).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hrhs, show (Complex.I * (k : ℂ)) * ((Complex.I * (k : ℂ) / (n : ℂ)) * In) =
      -((k : ℂ) ^ 2 / (n : ℂ)) * In by
    calc _ = (Complex.I * Complex.I) * ((k : ℂ) ^ 2 / (n : ℂ)) * In := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring] at hibp
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn)
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  apply mul_left_cancel₀ hn1_ne
  have hlin : ((n : ℂ) + 1) * In2 = ((k : ℂ) ^ 2 / (n : ℂ) + (n : ℂ)) * In := by
    linear_combination hibp
  rw [hlin, ← mul_assoc]
  congr 1; push_cast; field_simp [hn_ne, hn1_ne]

/-- Closed-form Fourier integral of $(\cosh x)^{-3}$ for all $k \in \mathbb{R}$. -/
theorem integral_inv_cosh_cube_mul_cexp (k : ℝ) :
    (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ 3 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi * (k ^ 2 + 1) / (2 * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ) := by
  have hrec := integral_inv_cosh_pow_add_two_mul_cexp (n := 1) le_rfl k
  simp only [pow_one, Nat.cast_one, one_add_one_eq_two] at hrec
  rw [show (3 : ℕ) = 1 + 2 by rfl, hrec]
  simp only [Complex.ofReal_inv]
  rw [integral_inv_cosh_mul_cexp k]
  have hreal : ((k ^ 2 + 1 ^ 2) / (1 * 2)) * (Real.pi / Real.cosh (Real.pi * k / 2)) =
      Real.pi * (k ^ 2 + 1) / (2 * Real.cosh (Real.pi * k / 2)) := by
    field_simp [(Real.cosh_pos _).ne']
  exact_mod_cast hreal

/-- Closed-form Fourier integral of $(\cosh x)^{-4}$ away from zero frequency ($k \ne 0$). -/
theorem integral_inv_cosh_pow_four_mul_cexp {k : ℝ} (hk : k ≠ 0) :
    (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ 4 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi * k * (k ^ 2 + 4) / (6 * Real.sinh (Real.pi * k / 2)) : ℝ) : ℂ) := by
  rw [integral_inv_cosh_pow_add_two_mul_cexp (n := 2) (by decide) k,
    show (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ 2 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi * k / Real.sinh (Real.pi * k / 2) : ℝ) : ℂ) by
        simpa using integral_inv_cosh_sq_mul_cexp hk]
  have hs : Real.sinh (Real.pi * k / 2) ≠ 0 :=
    sinh_ne_zero_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hk) two_ne_zero)
  have hreal : ((k ^ 2 + (2 : ℝ) ^ 2) / ((2 : ℝ) * ((2 : ℝ) + 1))) *
      (Real.pi * k / Real.sinh (Real.pi * k / 2)) =
      Real.pi * k * (k ^ 2 + 4) / (6 * Real.sinh (Real.pi * k / 2)) := by
    field_simp [hs]; ring
  exact_mod_cast hreal

/-- Total integral of fourth-power hyperbolic secant on $\mathbb{R}$:
$\int_{\mathbb{R}} (\cosh x)^{-4}\,dx = 4 / 3$. -/
theorem integral_inv_cosh_pow_four_eq : (∫ x : ℝ, (Real.cosh x)⁻¹ ^ 4) = 4 / 3 := by
  have hrec := congrArg Complex.re
    (integral_inv_cosh_pow_add_two_mul_cexp (n := 2) (by decide) 0)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hrec
  have hre {m : ℕ} (hm : 1 ≤ m) :
      (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ m : ℂ)).re = ∫ x : ℝ, (Real.cosh x)⁻¹ ^ m := by
    have hint : Integrable (fun x : ℝ ↦ ((Real.cosh x)⁻¹ ^ m : ℂ)) := by
      simpa using integrable_inv_cosh_pow_mul_cexp hm 0
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Complex.reCLM_apply]
    have : ((Real.cosh x)⁻¹ ^ m : ℂ) = (((Real.cosh x)⁻¹ ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre (by decide : 1 ≤ 4), hre (by decide : 1 ≤ 2), integral_inv_cosh_sq] at hrec
  norm_num at hrec ⊢; exact hrec

/-- Closed-form Fourier integral of $(\cosh x)^{-5}$ for all $k \in \mathbb{R}$. -/
theorem integral_inv_cosh_pow_five_mul_cexp (k : ℝ) :
    (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ 5 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) / (24 * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ) := by
  rw [integral_inv_cosh_pow_add_two_mul_cexp (n := 3) (by decide) k,
    integral_inv_cosh_cube_mul_cexp k]
  have hreal : ((k ^ 2 + (3 : ℝ) ^ 2) / ((3 : ℝ) * ((3 : ℝ) + 1))) *
      (Real.pi * (k ^ 2 + 1) / (2 * Real.cosh (Real.pi * k / 2))) =
      Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) / (24 * Real.cosh (Real.pi * k / 2)) := by
    field_simp [(Real.cosh_pos _).ne']; ring
  exact_mod_cast hreal

/-- Closed-form Fourier integral of $(\cosh x)^{-6}$ away from zero frequency ($k \ne 0$). -/
theorem integral_inv_cosh_pow_six_mul_cexp {k : ℝ} (hk : k ≠ 0) :
    (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ 6 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((Real.pi * k * (k ^ 2 + 4) * (k ^ 2 + 16) /
        (120 * Real.sinh (Real.pi * k / 2)) : ℝ) : ℂ) := by
  rw [integral_inv_cosh_pow_add_two_mul_cexp (n := 4) (by decide) k,
    integral_inv_cosh_pow_four_mul_cexp hk]
  have hs : Real.sinh (Real.pi * k / 2) ≠ 0 :=
    sinh_ne_zero_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hk) two_ne_zero)
  have hreal : ((k ^ 2 + (4 : ℝ) ^ 2) / ((4 : ℝ) * ((4 : ℝ) + 1))) *
      (Real.pi * k * (k ^ 2 + 4) / (6 * Real.sinh (Real.pi * k / 2))) =
      Real.pi * k * (k ^ 2 + 4) * (k ^ 2 + 16) / (120 * Real.sinh (Real.pi * k / 2)) := by
    field_simp [hs]; ring
  exact_mod_cast hreal

/-! ### 4. Polynomial Moments via Parametric Differentiation -/

private lemma hasDerivAt_integral_mul_cos {w : ℝ → ℝ} (hw : Integrable w)
    (hxw : Integrable (fun x : ℝ ↦ |x| * |w x|)) (k : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ, w x * Real.cos (t * x))
      (∫ x : ℝ, -(x * w x) * Real.sin (k * x)) k := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x : ℝ ↦ w x * Real.cos (t * x))
    (F' := fun t x : ℝ ↦ -(x * w x) * Real.sin (t * x))
    (bound := fun x : ℝ ↦ |x| * |w x|) (s := univ) (x₀ := k) univ_mem
    (Filter.Eventually.of_forall fun t ↦ hw.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (hw.norm.mono' (hw.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
    (((continuous_id.aestronglyMeasurable.mul hw.aestronglyMeasurable).neg).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
    hxw
    (Filter.Eventually.of_forall fun x t _ ↦
      ((((hasDerivAt_id t).mul_const x).cos).const_mul (w x)).congr_deriv
        (by simp only [id]; ring))
  exact h.2

private lemma hasDerivAt_integral_mul_sin {w : ℝ → ℝ} (hw : Integrable w)
    (hxw : Integrable (fun x : ℝ ↦ |x| * |w x|)) (k : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ, w x * Real.sin (t * x))
      (∫ x : ℝ, (x * w x) * Real.cos (k * x)) k := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x : ℝ ↦ w x * Real.sin (t * x))
    (F' := fun t x : ℝ ↦ (x * w x) * Real.cos (t * x))
    (bound := fun x : ℝ ↦ |x| * |w x|) (s := univ) (x₀ := k) univ_mem
    (Filter.Eventually.of_forall fun t ↦ hw.aestronglyMeasurable.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (hw.norm.mono' (hw.aestronglyMeasurable.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))
    ((continuous_id.aestronglyMeasurable.mul hw.aestronglyMeasurable).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    hxw
    (Filter.Eventually.of_forall fun x t _ ↦
      ((((hasDerivAt_id t).mul_const x).sin).const_mul (w x)).congr_deriv
        (by simp only [id]; ring))
  exact h.2

private lemma integrable_abs_mul_pow_inv_cosh_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ |x| * |x ^ m * (Real.cosh x)⁻¹ ^ n|) :=
  (integrable_abs_pow_mul_inv_cosh_pow (m + 1) hn).congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; symm
    rw [abs_mul, abs_pow, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le) n),
      pow_succ', mul_assoc])

/-- Exact second moment of hyperbolic secant:
$\int_{\mathbb{R}} x^2 (\cosh x)^{-1}\,dx = \pi^3 / 4$. -/
theorem integral_sq_mul_inv_cosh :
    (∫ x : ℝ, x ^ 2 * (Real.cosh x)⁻¹) = Real.pi ^ 3 / 4 := by
  set a : ℝ := Real.pi / 2
  let C₁ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, (Real.cosh x)⁻¹ * Real.cos (k * x)
  let D₁ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, -(x * (Real.cosh x)⁻¹) * Real.sin (k * x)
  have hC₁_deriv : ∀ k : ℝ, HasDerivAt C₁ (D₁ k) k := fun k ↦
    hasDerivAt_integral_mul_cos
      (by simpa using integrable_pow_mul_inv_cosh_pow 0 (n := 1) le_rfl)
      (by simpa using integrable_abs_mul_pow_inv_cosh_pow 0 (n := 1) le_rfl) k
  have hD₁_deriv0 : HasDerivAt D₁ (-(∫ x : ℝ, x ^ 2 * (Real.cosh x)⁻¹)) 0 := by
    refine (hasDerivAt_integral_mul_sin (w := fun x : ℝ ↦ -(x * (Real.cosh x)⁻¹))
      (by simpa using (integrable_pow_mul_inv_cosh_pow 1 (n := 1) le_rfl).neg)
      (by simpa [abs_neg] using integrable_abs_mul_pow_inv_cosh_pow 1 (n := 1) le_rfl) 0
      ).congr_deriv ?_
    simp only [zero_mul, Real.cos_zero, mul_one, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hC₁_eq : ∀ k : ℝ, C₁ k = Real.pi * (Real.cosh (a * k))⁻¹ := fun k ↦ by
    simp only [C₁, integral_inv_cosh_mul_cos, div_eq_mul_inv, a]; ring_nf
  have hD₁_eq : ∀ k : ℝ, D₁ k = -(Real.pi * a) * Real.tanh (a * k) * (Real.cosh (a * k))⁻¹ := by
    intro k
    have hu : HasDerivAt (fun t : ℝ ↦ a * t) a k := by simpa using (hasDerivAt_id k).const_mul a
    have hrhs : HasDerivAt (fun t : ℝ ↦ Real.pi * (Real.cosh (a * t))⁻¹)
        (-(Real.pi * a) * Real.tanh (a * k) * (Real.cosh (a * k))⁻¹) k := by
      refine (((Real.hasDerivAt_inv_cosh (a * k)).comp k hu).const_mul Real.pi).congr_deriv ?_
      ring
    have hlhs : HasDerivAt (fun t : ℝ ↦ Real.pi * (Real.cosh (a * t))⁻¹) (D₁ k) k := by
      simpa [funext hC₁_eq] using hC₁_deriv k
    exact hlhs.unique hrhs
  have hD₁_rhs0 : HasDerivAt D₁ (-(Real.pi * a ^ 2)) 0 := by
    rw [funext hD₁_eq]
    have hu : HasDerivAt (fun t : ℝ ↦ a * t) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have ht : HasDerivAt (fun t : ℝ ↦ Real.tanh (a * t)) a 0 :=
      ((Real.hasDerivAt_tanh (a * 0)).comp 0 hu).congr_deriv (by simp)
    have hc : HasDerivAt (fun t : ℝ ↦ (Real.cosh (a * t))⁻¹) 0 0 :=
      ((Real.hasDerivAt_inv_cosh (a * 0)).comp 0 hu).congr_deriv (by simp)
    exact ((ht.const_mul (-(Real.pi * a))).mul hc).congr_deriv (by simp; ring)
  have heq := hD₁_deriv0.unique hD₁_rhs0
  simp only [a] at heq
  linarith

private lemma moments_inv_cosh_sq_aux :
    (∫ x : ℝ, x ^ 2 * (Real.cosh x)⁻¹ ^ 2) = Real.pi ^ 2 / 6 ∧
      (∫ x : ℝ, x ^ 4 * (Real.cosh x)⁻¹ ^ 2) = 7 * Real.pi ^ 4 / 120 := by
  set a : ℝ := Real.pi / 2
  have ha : 0 < a := half_pos Real.pi_pos
  let c₀ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 * Real.cos (k * x)
  let c₁ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, -(x * (Real.cosh x)⁻¹ ^ 2) * Real.sin (k * x)
  let c₂ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, -(x ^ 2 * (Real.cosh x)⁻¹ ^ 2) * Real.cos (k * x)
  let c₃ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, (x ^ 3 * (Real.cosh x)⁻¹ ^ 2) * Real.sin (k * x)
  let c₄ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, (x ^ 4 * (Real.cosh x)⁻¹ ^ 2) * Real.cos (k * x)
  let c₅ : ℝ → ℝ := fun k ↦ ∫ x : ℝ, -(x ^ 5 * (Real.cosh x)⁻¹ ^ 2) * Real.sin (k * x)
  have hn2 : 1 ≤ 2 := by decide
  have hc₀' : ∀ k : ℝ, HasDerivAt c₀ (c₁ k) k := fun k ↦
    hasDerivAt_integral_mul_cos (by simpa using integrable_pow_mul_inv_cosh_pow 0 hn2)
      (by simpa using integrable_abs_mul_pow_inv_cosh_pow 0 hn2) k
  have hc₁' : ∀ k : ℝ, HasDerivAt c₁ (c₂ k) k := fun k ↦
    (hasDerivAt_integral_mul_sin (w := fun x ↦ -(x * (Real.cosh x)⁻¹ ^ 2))
      (by simpa using (integrable_pow_mul_inv_cosh_pow 1 hn2).neg)
      (by simpa [abs_neg] using integrable_abs_mul_pow_inv_cosh_pow 1 hn2) k).congr_deriv
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring))
  have hc₂' : ∀ k : ℝ, HasDerivAt c₂ (c₃ k) k := fun k ↦
    (hasDerivAt_integral_mul_cos (w := fun x ↦ -(x ^ 2 * (Real.cosh x)⁻¹ ^ 2))
      (by simpa using (integrable_pow_mul_inv_cosh_pow 2 hn2).neg)
      (by simpa [abs_neg] using integrable_abs_mul_pow_inv_cosh_pow 2 hn2) k).congr_deriv
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring))
  have hc₃' : ∀ k : ℝ, HasDerivAt c₃ (c₄ k) k := fun k ↦
    (hasDerivAt_integral_mul_sin (integrable_pow_mul_inv_cosh_pow 3 hn2)
      (integrable_abs_mul_pow_inv_cosh_pow 3 hn2) k).congr_deriv
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring))
  have hc₄' : ∀ k : ℝ, HasDerivAt c₄ (c₅ k) k := fun k ↦
    (hasDerivAt_integral_mul_cos (integrable_pow_mul_inv_cosh_pow 4 hn2)
      (integrable_abs_mul_pow_inv_cosh_pow 4 hn2) k).congr_deriv
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring))
  let S : ℝ → ℝ := fun k ↦ Real.sinh (a * k)
  let K : ℝ → ℝ := fun k ↦ Real.cosh (a * k)
  have hS' : ∀ k : ℝ, HasDerivAt S (a * K k) k := fun k ↦
    ((Real.hasDerivAt_sinh (a * k)).comp k
      (by simpa using (hasDerivAt_id k).const_mul a)).congr_deriv (by simp [K]; ring)
  have hK' : ∀ k : ℝ, HasDerivAt K (a * S k) k := fun k ↦
    ((Real.hasDerivAt_cosh (a * k)).comp k
      (by simpa using (hasDerivAt_id k).const_mul a)).congr_deriv (by simp [S]; ring)
  let H₀ : ℝ → ℝ := fun k ↦ S k * c₀ k
  let H₁ : ℝ → ℝ := fun k ↦ a * K k * c₀ k + S k * c₁ k
  let H₂ : ℝ → ℝ := fun k ↦ a ^ 2 * S k * c₀ k + 2 * a * K k * c₁ k + S k * c₂ k
  let H₃ : ℝ → ℝ := fun k ↦
    a ^ 3 * K k * c₀ k + 3 * a ^ 2 * S k * c₁ k + 3 * a * K k * c₂ k + S k * c₃ k
  let H₄ : ℝ → ℝ := fun k ↦
    a ^ 4 * S k * c₀ k + 4 * a ^ 3 * K k * c₁ k + 6 * a ^ 2 * S k * c₂ k +
      4 * a * K k * c₃ k + S k * c₄ k
  let H₅ : ℝ → ℝ := fun k ↦
    a ^ 5 * K k * c₀ k + 5 * a ^ 4 * S k * c₁ k + 10 * a ^ 3 * K k * c₂ k +
      10 * a ^ 2 * S k * c₃ k + 5 * a * K k * c₄ k + S k * c₅ k
  have hH₀_eq : ∀ k : ℝ, H₀ k = Real.pi * k := fun k ↦ by
    dsimp only [H₀, S, c₀]
    rw [show a * k = Real.pi * k / 2 by simp only [a]; ring]
    exact sinh_mul_integral_inv_cosh_sq_mul_cos k
  have hH₁_eq : ∀ k : ℝ, H₁ k = Real.pi := fun k ↦ by
    have hl : HasDerivAt H₀ (H₁ k) k := ((hS' k).mul (hc₀' k)).congr_deriv (by simp [H₁])
    rw [funext hH₀_eq] at hl
    exact hl.unique (by simpa using (hasDerivAt_id k).const_mul Real.pi)
  have hH₂_eq : ∀ k : ℝ, H₂ k = 0 := fun k ↦ by
    have hl : HasDerivAt H₁ (H₂ k) k :=
      ((((hK' k).const_mul a).mul (hc₀' k)).add ((hS' k).mul (hc₁' k))).congr_deriv
        (by simp [H₂]; ring)
    rw [funext hH₁_eq] at hl; exact hl.unique (hasDerivAt_const k Real.pi)
  have hH₃_eq : ∀ k : ℝ, H₃ k = 0 := fun k ↦ by
    have hl : HasDerivAt H₂ (H₃ k) k :=
      (((((hS' k).const_mul (a ^ 2)).mul (hc₀' k)).add
        (((hK' k).const_mul (2 * a)).mul (hc₁' k))).add ((hS' k).mul (hc₂' k))).congr_deriv
        (by simp [H₃]; ring)
    rw [funext hH₂_eq] at hl; exact hl.unique (hasDerivAt_const k 0)
  have hH₄_eq : ∀ k : ℝ, H₄ k = 0 := fun k ↦ by
    have hl : HasDerivAt H₃ (H₄ k) k :=
      ((((((hK' k).const_mul (a ^ 3)).mul (hc₀' k)).add
        (((hS' k).const_mul (3 * a ^ 2)).mul (hc₁' k))).add
        (((hK' k).const_mul (3 * a)).mul (hc₂' k))).add ((hS' k).mul (hc₃' k))).congr_deriv
        (by simp [H₄]; ring)
    rw [funext hH₃_eq] at hl; exact hl.unique (hasDerivAt_const k 0)
  have hH₅_zero : H₅ 0 = 0 := by
    have hl : HasDerivAt H₄ (H₅ 0) 0 :=
      (((((((hS' 0).const_mul (a ^ 4)).mul (hc₀' 0)).add
        (((hK' 0).const_mul (4 * a ^ 3)).mul (hc₁' 0))).add
        (((hS' 0).const_mul (6 * a ^ 2)).mul (hc₂' 0))).add
        (((hK' 0).const_mul (4 * a)).mul (hc₃' 0))).add ((hS' 0).mul (hc₄' 0))).congr_deriv
        (by simp [H₅]; ring)
    rw [funext hH₄_eq] at hl; exact hl.unique (hasDerivAt_const 0 0)
  have hc₀_0 : c₀ 0 = 2 := by simpa [c₀] using integral_inv_cosh_sq
  have hc₂_0 : c₂ 0 = -(∫ x : ℝ, x ^ 2 * (Real.cosh x)⁻¹ ^ 2) := by
    simp [c₂, integral_neg]
  have hc₄_0 : c₄ 0 = ∫ x : ℝ, x ^ 4 * (Real.cosh x)⁻¹ ^ 2 := by simp [c₄]
  have hS0 : S 0 = 0 := by simp [S]
  have hK0 : K 0 = 1 := by simp [K]
  have h30 := hH₃_eq 0
  simp only [H₃, hS0, hK0, hc₀_0, hc₂_0] at h30
  have hm2 : (∫ x : ℝ, x ^ 2 * (Real.cosh x)⁻¹ ^ 2) = Real.pi ^ 2 / 6 := by
    have hlin : 3 * a * ((∫ x : ℝ, x ^ 2 * (Real.cosh x)⁻¹ ^ 2) - Real.pi ^ 2 / 6) = 0 := by
      simp only [a] at h30 ⊢; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (by linarith))
  simp only [H₅, hS0, hK0, hc₀_0, hc₂_0, hc₄_0, hm2] at hH₅_zero
  have hm4 : (∫ x : ℝ, x ^ 4 * (Real.cosh x)⁻¹ ^ 2) = 7 * Real.pi ^ 4 / 120 := by
    have hlin : 5 * a *
        ((∫ x : ℝ, x ^ 4 * (Real.cosh x)⁻¹ ^ 2) - 7 * Real.pi ^ 4 / 120) = 0 := by
      simp only [a] at hH₅_zero ⊢; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (by linarith))
  exact ⟨hm2, hm4⟩

/-- Exact second moment of squared hyperbolic secant:
$\int_{\mathbb{R}} x^2 (\cosh x)^{-2}\,dx = \pi^2 / 6$. -/
theorem integral_sq_mul_inv_cosh_sq :
    (∫ x : ℝ, x ^ 2 * (Real.cosh x)⁻¹ ^ 2) = Real.pi ^ 2 / 6 :=
  moments_inv_cosh_sq_aux.1

/-- Exact fourth moment of squared hyperbolic secant:
$\int_{\mathbb{R}} x^4 (\cosh x)^{-2}\,dx = 7 \pi^4 / 120$. -/
theorem integral_pow_four_mul_inv_cosh_sq :
    (∫ x : ℝ, x ^ 4 * (Real.cosh x)⁻¹ ^ 2) = 7 * Real.pi ^ 4 / 120 :=
  moments_inv_cosh_sq_aux.2

/-! ### 5. Half-Line Fourier Cosine Inversion Formulas -/

private lemma fourier_ofReal_eq_integral_cexp (f : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun v : ℝ ↦ (f v : ℂ)) ξ =
      ∫ v : ℝ, (f v : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (v : ℂ)) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

private lemma fourier_cos_inversion_Ioi {f h : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f) (hh_int : Integrable h) (hh_even : ∀ q : ℝ, h (-q) = h q)
    (hF_ae : 𝓕 (fun v : ℝ ↦ (f v : ℂ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((Real.pi * h (2 * Real.pi * ξ) : ℝ) : ℂ)) (x : ℝ) :
    (∫ q in Set.Ioi (0 : ℝ), h q * Real.cos (q * x)) = f x := by
  let fc : ℝ → ℂ := fun v ↦ (f v : ℂ)
  let g : ℝ → ℝ := fun ξ ↦ Real.pi * h (2 * Real.pi * ξ)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hg_int : Integrable g :=
    (hh_int.comp_mul_left' h2pi.ne').const_mul Real.pi
  have hF_int : Integrable (𝓕 fc) :=
    (Complex.ofRealCLM.integrable_comp hg_int).congr hF_ae.symm
  have hinv := Continuous.fourierInv_fourier_eq
    (Complex.continuous_ofReal.comp hf_cont) (Complex.ofRealCLM.integrable_comp hf_int) hF_int
  have hinv_ae : 𝓕⁻ (𝓕 fc) x = 𝓕⁻ (fun ξ : ℝ ↦ (g ξ : ℂ)) x := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hF_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hint_cexp : Integrable (fun ξ : ℝ ↦
      (g ξ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) * (ξ : ℂ))) := by
    refine hg_int.norm.mono'
      ((Complex.ofRealCLM.integrable_comp hg_int).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_cexp_I_mul_real_mul_real, mul_one, Complex.norm_real]
  have hinv_re : (𝓕⁻ (fun ξ : ℝ ↦ (g ξ : ℂ)) x).re =
      ∫ ξ : ℝ, g ξ * Real.cos (2 * Real.pi * ξ * x) := by
    have heq : 𝓕⁻ (fun ξ : ℝ ↦ (g ξ : ℂ)) x = ∫ ξ : ℝ, (g ξ : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) * (ξ : ℂ)) := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [mul_comm]; congr 2; push_cast; ring
    rw [heq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_cexp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, re_ofReal_mul_cexp_I]
    congr 2; ring
  have hinv_x : (𝓕⁻ (𝓕 fc) x).re = f x := by
    have hx := congrArg Complex.re (congrFun hinv x)
    change (𝓕⁻ (𝓕 fc) x).re = (f x : ℂ).re at hx
    simpa using hx
  rw [hinv_ae, hinv_re] at hinv_x
  let hc : ℝ → ℝ := fun q ↦ h q * Real.cos (q * x)
  have hhc_int : Integrable hc := hh_int.norm.mono'
    (hh_int.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ by
      simp only [hc, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hscale := MeasureTheory.Measure.integral_comp_mul_left hc (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi), smul_eq_mul] at hscale
  have hrew : (∫ ξ : ℝ, g ξ * Real.cos (2 * Real.pi * ξ * x)) =
      Real.pi * ∫ ξ : ℝ, hc (2 * Real.pi * ξ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by simp only [g, hc]; ring)
  rw [hrew, hscale] at hinv_x
  have hfull : (∫ q : ℝ, hc q) = 2 * f x := by
    have : Real.pi * ((2 * Real.pi)⁻¹ * ∫ q : ℝ, hc q) = (1 / 2 : ℝ) * ∫ q : ℝ, hc q := by
      field_simp [Real.pi_ne_zero]
    linarith
  have huniv : (∫ q : ℝ, hc q) = (∫ q in Iic (0 : ℝ), hc q) + ∫ q in Ioi (0 : ℝ), hc q :=
    (intervalIntegral.integral_Iic_add_Ioi hhc_int.integrableOn hhc_int.integrableOn).symm
  have hic : (∫ q in Iic (0 : ℝ), hc q) = ∫ q in Ioi (0 : ℝ), hc q := by
    rw [setIntegral_congr_fun measurableSet_Iic fun q _ ↦
      (by simp [hc, hh_even q] : hc (-q) = hc q).symm, integral_comp_neg_Iic, neg_zero]
  linarith

/-- Half-line Fourier cosine inversion recovering hyperbolic secant:
$\int_0^\infty \cos(q x) / \cosh(\pi q / 2)\,dq = (\cosh x)^{-1}$ for all $x \in \mathbb{R}$. -/
theorem integral_Ioi_cos_div_cosh_pi_half (x : ℝ) :
    (∫ q in Set.Ioi (0 : ℝ), Real.cos (q * x) / Real.cosh (Real.pi * q / 2)) =
      (Real.cosh x)⁻¹ := by
  have ha : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hh_int : Integrable (fun q : ℝ ↦ (Real.cosh (Real.pi * q / 2))⁻¹) := by
    refine ((TauCeti.integrable_exp_neg_mul_abs ha).const_mul 2).mono'
      ((Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const 2)).inv₀
        fun q ↦ (Real.cosh_pos _).ne').aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
    simpa [show Real.pi * q / 2 = (Real.pi / 2) * q by ring, abs_mul, abs_of_pos ha] using
      inv_cosh_le_two_mul_exp_neg_abs (Real.pi * q / 2)
  have h := fourier_cos_inversion_Ioi (f := fun v ↦ (Real.cosh v)⁻¹)
    (h := fun q ↦ (Real.cosh (Real.pi * q / 2))⁻¹)
    (Real.continuous_cosh.inv₀ fun v ↦ (Real.cosh_pos v).ne')
    (by simpa using integrable_pow_mul_inv_cosh_pow 0 (n := 1) le_rfl) hh_int
    (fun q ↦ by simp [mul_neg, neg_div, Real.cosh_neg])
    (Filter.Eventually.of_forall fun ξ ↦ by
      rw [fourier_ofReal_eq_integral_cexp]
      simp only [Complex.ofReal_inv]
      rw [integral_inv_cosh_mul_cexp]
      congr 1; rw [show Real.pi * (-2 * Real.pi * ξ) / 2 = -(Real.pi ^ 2 * ξ) by ring,
        Real.cosh_neg, show Real.pi * (2 * Real.pi * ξ) / 2 = Real.pi ^ 2 * ξ by ring]
      ring) x
  simpa [div_eq_inv_mul, mul_comm] using h

private lemma integrable_div_sinh_pi_half :
    Integrable (fun q : ℝ ↦ q / Real.sinh (Real.pi * q / 2)) := by
  set a : ℝ := Real.pi / 2
  have ha : 1 ≤ a := by simp only [a]; linarith [Real.pi_gt_three]
  have ha_pos : 0 < a := by linarith
  set M : ℝ := max (Real.exp 1 / a) 8
  refine ((TauCeti.integrable_exp_neg_mul_abs (half_pos zero_lt_one)).const_mul M).mono'
    (measurable_id.div (Real.continuous_sinh.comp
      ((continuous_const.mul continuous_id).div_const 2)).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [show Real.pi * q / 2 = a * q by simp only [a]; ring]
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [zero_div, norm_zero]
    have hM : 0 ≤ M := le_max_of_le_right (by norm_num)
    positivity
  · have hq_pos : 0 < |q| := abs_pos.mpr hq
    have hu_pos : 0 < a * |q| := mul_pos ha_pos hq_pos
    have habs_sinh : |Real.sinh (a * q)| = Real.sinh (a * |q|) := by
      rcases lt_or_gt_of_ne hq with hlt | hgt
      · rw [abs_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ha_pos hlt)),
          abs_of_neg hlt, mul_neg, Real.sinh_neg]
      · rw [abs_of_pos hgt, abs_of_pos (Real.sinh_pos_iff.mpr (by nlinarith))]
    rw [Real.norm_eq_abs, abs_div, habs_sinh]
    rcases le_or_gt |q| 1 with hle1 | hgt1
    · have hsh : a * |q| ≤ Real.sinh (a * |q|) := by
        have hint_le := intervalIntegral.integral_mono_on hu_pos.le
          (intervalIntegrable_const (μ := volume))
          (Real.continuous_cosh.intervalIntegrable 0 (a * |q|)) fun t _ ↦ Real.one_le_cosh t
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ Real.hasDerivAt_sinh t)
          (Real.continuous_cosh.intervalIntegrable 0 (a * |q|))
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
          Real.sinh_zero] at hint_le h2
        linarith
      have hdiv : |q| / Real.sinh (a * |q|) ≤ 1 / a := by
        rw [div_le_div_iff₀ (Real.sinh_pos_iff.mpr hu_pos) ha_pos]; linarith
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(1 / 2 * |q|)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc |q| / Real.sinh (a * |q|)
          = (|q| / Real.sinh (a * |q|)) * 1 := (mul_one _).symm
        _ ≤ (1 / a) * (Real.exp 1 * Real.exp (-(1 / 2 * |q|))) :=
            mul_le_mul hdiv hexp1 zero_le_one (by positivity)
        _ = (Real.exp 1 / a) * Real.exp (-(1 / 2 * |q|)) := by ring
        _ ≤ M * Real.exp (-(1 / 2 * |q|)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hu_gt1 : 1 < a * |q| := by nlinarith
      have hexp_ge2 : 2 ≤ Real.exp (a * |q|) :=
        (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr hu_gt1.le)
      have hsh_ge : Real.exp |q| / 4 ≤ Real.sinh (a * |q|) := by
        rw [Real.sinh_eq]
        linarith [Real.exp_le_one_iff.mpr (by linarith : -(a * |q|) ≤ 0),
          Real.exp_le_exp.mpr (by nlinarith : |q| ≤ a * |q|)]
      have hq_le : |q| ≤ 2 * Real.exp (1 / 2 * |q|) := by
        linarith [Real.add_one_le_exp (1 / 2 * |q|)]
      calc |q| / Real.sinh (a * |q|)
          ≤ (2 * Real.exp (1 / 2 * |q|)) / (Real.exp |q| / 4) :=
            div_le_div₀ (by positivity) hq_le (by positivity) hsh_ge
        _ = 8 * Real.exp (-(1 / 2 * |q|)) := by
            rw [show Real.exp |q| = Real.exp (1 / 2 * |q|) * Real.exp (1 / 2 * |q|) by
              rw [← Real.exp_add]; congr 1; ring, Real.exp_neg]
            field_simp [(Real.exp_pos (1 / 2 * |q|)).ne']; ring
        _ ≤ M * Real.exp (-(1 / 2 * |q|)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Half-line Fourier cosine inversion recovering squared hyperbolic secant:
$\int_0^\infty q \cos(q x) / \sinh(\pi q / 2)\,dq = (\cosh x)^{-2}$ for all
$x \in \mathbb{R}$. -/
theorem integral_Ioi_mul_cos_div_sinh_pi_half (x : ℝ) :
    (∫ q in Set.Ioi (0 : ℝ), q * Real.cos (q * x) / Real.sinh (Real.pi * q / 2)) =
      (Real.cosh x)⁻¹ ^ 2 := by
  have h := fourier_cos_inversion_Ioi (f := fun v ↦ (Real.cosh v)⁻¹ ^ 2)
    (h := fun q ↦ q / Real.sinh (Real.pi * q / 2))
    ((Real.continuous_cosh.inv₀ fun v ↦ (Real.cosh_pos v).ne').pow 2)
    (by simpa using integrable_pow_mul_inv_cosh_pow 0 (n := 2) (by decide))
    integrable_div_sinh_pi_half
    (fun q ↦ by simp only [mul_neg, neg_div, Real.sinh_neg, div_neg, neg_neg])
    (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ
      have hk_ne : -2 * Real.pi * ξ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
      rw [fourier_ofReal_eq_integral_cexp, integral_inv_cosh_sq_mul_cexp hk_ne]
      congr 1
      rw [show Real.pi * (-2 * Real.pi * ξ) / 2 = -(Real.pi ^ 2 * ξ) by ring, Real.sinh_neg,
        show Real.pi * (2 * Real.pi * ξ) / 2 = Real.pi ^ 2 * ξ by ring]
      ring) x
  simpa [div_mul_eq_mul_div] using h

end Real
