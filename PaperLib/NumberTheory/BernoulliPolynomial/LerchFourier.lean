module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Shifted Bilateral Lerch–Fourier Series and Periodic Bernoulli Fourier Analysis

Principal-branch complex power bounds on $\mathbb{R} \setminus \{0\}$, the shifted bilateral
Lerch–Fourier series $L_s(x, c)$ (`Bernoulli.lerchFourier`) on $\{\mathrm{Re}(s) > 1\}$, Fourier
kernel integrals, periodic Bernoulli Fourier expansions ($k \ge 2$) and $B_2$ convolution, and
pointwise convergence of $k = 1$ symmetric partial sums (`Bernoulli.lerchFourierSymmSum`).

## Main declarations

- `Bernoulli.neg_one_cpow_eq_exp`, `Bernoulli.neg_one_cpow_neg_eq_exp`,
  `Bernoulli.ofReal_neg_cpow_of_pos`, `Bernoulli.one_div_ofReal_neg_cpow_of_pos`,
  `Bernoulli.two_pi_I_cpow_ne_zero`, `Bernoulli.norm_one_div_ofReal_cpow_le`
- `Bernoulli.lerchFourierTerm`, `Bernoulli.lerchFourierSeries`, `Bernoulli.lerchFourier`,
  `Bernoulli.lerchFourierMajorant`, `Bernoulli.lerchFourierStripMajorant`,
  `Bernoulli.tendstoUniformly_lerchFourierTerm`, `Bernoulli.norm_lerchFourierTerm_intCast_le`,
  `Bernoulli.continuousOn_lerchFourierSeries`, `Bernoulli.differentiableOn_lerchFourierSeries`,
  `Bernoulli.continuousOn_lerchFourier`, `Bernoulli.differentiableOn_lerchFourier`,
  `Bernoulli.continuous_lerchFourier_mul_exp`
- `Bernoulli.integral_lerchFourier_mul_exp_eq_ite`,
  `Bernoulli.neg_cpow_div_gamma_mul_integral_lerchFourier`,
  `Bernoulli.integral_lerchFourier_mul_exp_of_add_ne_zero`,
  `Bernoulli.integral_lerchFourier_mul_exp_of_mem_int_add`,
  `Bernoulli.integral_lerchFourier_intCast`, `Bernoulli.integral_aeval_bernoulli_mul_exp`,
  `Bernoulli.integral_bernoulliFun_mul_exp`,
  `Bernoulli.neg_two_pi_I_mul_integral_aeval_bernoulli_one_mul_exp`
- `Bernoulli.hasSum_exp_div_intCast_pow`, `Bernoulli.lerchFourier_natCast_eq_bernoulliFun_fract`,
  `Bernoulli.lerchFourier_natCast_eq_periodicBernoulli`, `Bernoulli.lerchFourier_two_zero_zero`,
  `Bernoulli.lerchFourier_two_half_zero`, `Bernoulli.aeval_bernoulli_two_mul_one_sub`,
  `Bernoulli.integral_aeval_bernoulli_two_mul_one_sub`,
  `Bernoulli.integral_exp_mul_aeval_bernoulli_two_mul_one_sub`,
  `Bernoulli.scaled_integral_exp_mul_aeval_bernoulli_two_mul_one_sub`
- `Bernoulli.lerchFourierSymmSum`, `Bernoulli.lerchFourierSymmSum_eq_sin_sum`,
  `Bernoulli.tendsto_lerchFourierSymmSum`

## References

* Serkan Araci, Mehmet Acikgoz, Aynur Gursul, *Analytic Continuation of weighted q-Genocchi
  numbers and polynomials*, arXiv:1204.1996 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Real Interval Topology Polynomial

namespace Bernoulli

/-- Under $\arg(-1) = \pi$, $(-1)^s = e^{\pi i s}$ for every $s \in \mathbb{C}$. -/
theorem neg_one_cpow_eq_exp (s : ℂ) : (-1 : ℂ) ^ s = Complex.exp (π * I * s) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero), log_neg_one]

/-- Under $\arg(-1) = \pi$, $(-1)^{-s} = e^{-\pi i s}$ for every $s \in \mathbb{C}$. -/
theorem neg_one_cpow_neg_eq_exp (s : ℂ) : (-1 : ℂ) ^ (-s) = Complex.exp (-π * I * s) := by
  rw [neg_one_cpow_eq_exp, mul_neg, neg_mul, neg_mul]

/-- For $x > 0$ in $\mathbb{R}$ and $s \in \mathbb{C}$, $(-x)^s = x^s (-1)^s$. -/
theorem ofReal_neg_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((-x : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (-1 : ℂ) ^ s := by
  rw [show ((-x : ℝ) : ℂ) = (x : ℂ) * (-1 : ℂ) by push_cast; ring,
    Complex.ofReal_mul_cpow hx.le (-1 : ℂ) s]

/-- For $x > 0$ in $\mathbb{R}$ and $s \in \mathbb{C}$, $1 / (-x)^s = (-1)^{-s} (1 / x^s)$. -/
theorem one_div_ofReal_neg_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    1 / ((-x : ℝ) : ℂ) ^ s = (-1 : ℂ) ^ (-s) * (1 / (x : ℂ) ^ s) := by
  rw [ofReal_neg_cpow_of_pos hx s, cpow_neg]; ring

/-- For every $s \in \mathbb{C}$, $(2 \pi i)^s$ is nonzero. -/
theorem two_pi_I_cpow_ne_zero (s : ℂ) : (2 * (π : ℂ) * I) ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl two_pi_I_ne_zero)

/-- Bound $\|1 / y^s\| \le e^{\pi |\mathrm{Im}(s)|} / |y|^{\mathrm{Re}(s)}$ for $y \ne 0$. -/
theorem norm_one_div_ofReal_cpow_le {y : ℝ} (hy : y ≠ 0) (s : ℂ) :
    ‖(1 : ℂ) / (y : ℂ) ^ s‖ ≤ Real.exp (π * |s.im|) / |y| ^ s.re := by
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have hpos : 0 < |y| ^ s.re := Real.rpow_pos_of_pos (abs_pos.mpr hy) s.re
  rw [norm_div, norm_one, Complex.norm_cpow_of_ne_zero hyC, Complex.norm_real, Real.norm_eq_abs,
    one_div_div]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hpos.le
  calc (y : ℂ).arg * s.im ≤ |(y : ℂ).arg * s.im| := le_abs_self _
    _ = |(y : ℂ).arg| * |s.im| := abs_mul _ _
    _ ≤ π * |s.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)

/-- The $n$-th summand $e^{2 \pi i (n + c) x} / (n + c)^s$ ($0$ if $n + c = 0$). -/
noncomputable def lerchFourierTerm (s : ℂ) (x c : ℝ) (n : ℤ) : ℂ := if (n : ℝ) + c = 0 then 0
  else Complex.exp (2 * (π : ℂ) * I * ((((n : ℝ) + c) * x : ℝ) : ℂ)) /
    (((n : ℝ) + c : ℝ) : ℂ) ^ s

/-- Definitional unfolding of `Bernoulli.lerchFourierTerm`. -/
theorem lerchFourierTerm_def (s : ℂ) (x c : ℝ) (n : ℤ) :
    lerchFourierTerm s x c n =
      if (n : ℝ) + c = 0 then 0
      else Complex.exp (2 * (π : ℂ) * I * ((((n : ℝ) + c) * x : ℝ) : ℂ)) /
        (((n : ℝ) + c : ℝ) : ℂ) ^ s := rfl

/-- Evaluation of `Bernoulli.lerchFourierTerm` when $n + c = 0$. -/
@[simp, grind =] theorem lerchFourierTerm_of_add_eq_zero (s : ℂ) (x : ℝ) {c : ℝ} {n : ℤ}
    (h : (n : ℝ) + c = 0) : lerchFourierTerm s x c n = 0 := by rw [lerchFourierTerm, ite_eq_left h]

/-- Evaluation of `Bernoulli.lerchFourierTerm` when $n + c \ne 0$. -/
theorem lerchFourierTerm_of_add_ne_zero (s : ℂ) (x : ℝ) {c : ℝ} {n : ℤ} (h : (n : ℝ) + c ≠ 0) :
    lerchFourierTerm s x c n =
      Complex.exp (2 * (π : ℂ) * I * ((((n : ℝ) + c) * x : ℝ) : ℂ)) /
        (((n : ℝ) + c : ℝ) : ℂ) ^ s := by rw [lerchFourierTerm, ite_eq_right h]

/-- Unnormalized bilateral series $\sum_{n + c \ne 0} e^{2 \pi i (n + c) x} / (n + c)^s$. -/
noncomputable def lerchFourierSeries (s : ℂ) (x c : ℝ) : ℂ := ∑' n : ℤ, lerchFourierTerm s x c n

/-- Definitional unfolding of `Bernoulli.lerchFourierSeries`. -/
theorem lerchFourierSeries_def (s : ℂ) (x c : ℝ) :
    lerchFourierSeries s x c = ∑' n : ℤ, lerchFourierTerm s x c n := rfl

/-- Subtype series bridge for `Bernoulli.lerchFourierSeries`. -/
theorem tsum_subtype_eq_lerchFourierSeries (s : ℂ) (x c : ℝ) :
    (∑' n : {n : ℤ // (n : ℝ) + c ≠ 0},
      Complex.exp (2 * (π : ℂ) * I * ((((n.val : ℝ) + c) * x : ℝ) : ℂ)) /
        (((n.val : ℝ) + c : ℝ) : ℂ) ^ s) = lerchFourierSeries s x c := by
  have h1 : (∑' n : {n : ℤ // (n : ℝ) + c ≠ 0},
        Complex.exp (2 * (π : ℂ) * I * ((((n.val : ℝ) + c) * x : ℝ) : ℂ)) /
          (((n.val : ℝ) + c : ℝ) : ℂ) ^ s) =
      ∑' n : {n : ℤ | (n : ℝ) + c ≠ 0}, lerchFourierTerm s x c n.val :=
    tsum_congr fun n ↦ (lerchFourierTerm_of_add_ne_zero s x n.property).symm
  rw [h1, tsum_subtype {n : ℤ | (n : ℝ) + c ≠ 0} (lerchFourierTerm s x c), lerchFourierSeries]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : (n : ℝ) + c = 0
  · rw [Set.indicator_of_notMem (by simp [hn]), lerchFourierTerm_of_add_eq_zero s x hn]
  · exact Set.indicator_of_mem hn _

/-- Normalized Lerch–Fourier series $L_s(x, c) = -\frac{\Gamma(s+1)}{(2\pi i)^s} S_s(x,c)$. -/
noncomputable def lerchFourier (s : ℂ) (x c : ℝ) : ℂ :=
  -Complex.Gamma (s + 1) / (2 * (π : ℂ) * I) ^ s * lerchFourierSeries s x c

/-- Definitional unfolding of `Bernoulli.lerchFourier`. -/
theorem lerchFourier_def (s : ℂ) (x c : ℝ) :
    lerchFourier s x c =
      -Complex.Gamma (s + 1) / (2 * (π : ℂ) * I) ^ s * lerchFourierSeries s x c := rfl

/-- Real positive-exponent majorant $|n + c|^{-\sigma}$ (for $n + c \ne 0$, and $0$ at $0$). -/
noncomputable def lerchFourierMajorant (σ c : ℝ) (n : ℤ) : ℝ :=
  if (n : ℝ) + c = 0 then 0 else 1 / |(n : ℝ) + c| ^ σ

/-- Definitional unfolding of `Bernoulli.lerchFourierMajorant`. -/
theorem lerchFourierMajorant_def (σ c : ℝ) (n : ℤ) :
    lerchFourierMajorant σ c n = if (n : ℝ) + c = 0 then 0 else 1 / |(n : ℝ) + c| ^ σ := rfl

/-- Evaluation of `Bernoulli.lerchFourierMajorant` when $n + c = 0$. -/
@[simp, grind =] theorem lerchFourierMajorant_of_add_eq_zero (σ : ℝ) {c : ℝ} {n : ℤ}
    (h : (n : ℝ) + c = 0) : lerchFourierMajorant σ c n = 0 := by
  rw [lerchFourierMajorant, ite_eq_left h]

private lemma lerchFourierMajorant_nonneg (σ c : ℝ) (n : ℤ) : 0 ≤ lerchFourierMajorant σ c n := by
  rw [lerchFourierMajorant_def]; split_ifs <;> positivity

/-- For $\sigma > 1$ and $c \in \mathbb{R}$, `Bernoulli.lerchFourierMajorant` is summable. -/
theorem summable_lerchFourierMajorant {σ : ℝ} (hσ : 1 < σ) (c : ℝ) :
    Summable (lerchFourierMajorant σ c) := by
  refine Summable.of_nonneg_of_le (fun n ↦ lerchFourierMajorant_nonneg σ c n) (fun n ↦ ?_)
    ((Real.summable_one_div_int_add_rpow c σ).mpr hσ)
  rw [lerchFourierMajorant_def]; split_ifs <;> [positivity; exact le_rfl]

/-- Uniform $x$-independent termwise majorant bound for `Bernoulli.lerchFourierTerm`. -/
theorem norm_lerchFourierTerm_le (s : ℂ) (x c : ℝ) (n : ℤ) :
    ‖lerchFourierTerm s x c n‖ ≤ Real.exp (π * |s.im|) * lerchFourierMajorant s.re c n := by
  by_cases h : (n : ℝ) + c = 0
  · simp [lerchFourierTerm_of_add_eq_zero s x h, lerchFourierMajorant_of_add_eq_zero _ h]
  · rw [lerchFourierTerm_of_add_ne_zero s x h, lerchFourierMajorant_def, ite_eq_right h, norm_div,
      Complex.norm_exp_two_pi_mul_I_mul_ofReal, mul_one_div,
      show (1 : ℝ) / ‖(((n : ℝ) + c : ℝ) : ℂ) ^ s‖ =
        ‖(1 : ℂ) / (((n : ℝ) + c : ℝ) : ℂ) ^ s‖ by simp]
    exact norm_one_div_ofReal_cpow_le h s

/-- Absolute summability of `Bernoulli.lerchFourierTerm` when $\mathrm{Re}(s) > 1$. -/
theorem summable_norm_lerchFourierTerm {s : ℂ} (hs : 1 < s.re) (x c : ℝ) :
    Summable (fun n : ℤ ↦ ‖lerchFourierTerm s x c n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_lerchFourierTerm_le s x c)
    ((summable_lerchFourierMajorant hs c).mul_left _)

/-- Summability of `Bernoulli.lerchFourierTerm` in $\mathbb{C}$ when $\mathrm{Re}(s) > 1$. -/
theorem summable_lerchFourierTerm {s : ℂ} (hs : 1 < s.re) (x c : ℝ) :
    Summable (lerchFourierTerm s x c) := (summable_norm_lerchFourierTerm hs x c).of_norm

/-- Uniform convergence on $\mathbb{R}$ of `lerchFourierTerm` sums when $\mathrm{Re}(s) > 1$. -/
theorem tendstoUniformly_lerchFourierTerm {s : ℂ} (hs : 1 < s.re) (c : ℝ) :
    TendstoUniformly (fun (t : Finset ℤ) (x : ℝ) ↦ ∑ n ∈ t, lerchFourierTerm s x c n)
      (fun x : ℝ ↦ lerchFourierSeries s x c) Filter.atTop :=
  tendstoUniformly_tsum (f := fun n x ↦ lerchFourierTerm s x c n)
    ((summable_lerchFourierMajorant hs c).mul_left _) (fun n x ↦ norm_lerchFourierTerm_le s x c n)

/-- Bound on `lerchFourierTerm` at $c \in \mathbb{Z}$ when $\sigma_0 \le \mathrm{Re}(s)$. -/
theorem norm_lerchFourierTerm_intCast_le {σ₀ : ℝ} {s : ℂ} (hσ₀ : σ₀ ≤ s.re) (x : ℝ) (c n : ℤ) :
    ‖lerchFourierTerm s x (c : ℝ) n‖ ≤
      Real.exp (π * |s.im|) * lerchFourierMajorant σ₀ (c : ℝ) n := by
  refine (norm_lerchFourierTerm_le s x (c : ℝ) n).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  by_cases h : (n : ℝ) + (c : ℝ) = 0; · simp [h]
  have hnc : n + c ≠ 0 := fun h0 ↦ h (by exact_mod_cast h0)
  have hge1 : (1 : ℝ) ≤ |(n : ℝ) + (c : ℝ)| := by exact_mod_cast Int.one_le_abs hnc
  rw [lerchFourierMajorant_def, lerchFourierMajorant_def, ite_eq_right h, ite_eq_right h]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (abs_pos.mpr h) σ₀)
    (Real.rpow_le_rpow_of_exponent_le hge1 hσ₀)

/-- Two-sided vertical-strip majorant $e^{\pi B} \max(|n + c|^{-\sigma_0}, |n + c|^{-\sigma_1})$. -/
noncomputable def lerchFourierStripMajorant (σ₀ σ₁ B c : ℝ) (n : ℤ) : ℝ :=
  Real.exp (π * B) * max (lerchFourierMajorant σ₀ c n) (lerchFourierMajorant σ₁ c n)

/-- Evaluation rule for `Bernoulli.lerchFourierStripMajorant`. -/
@[simp, grind =] theorem lerchFourierStripMajorant_apply (σ₀ σ₁ B c : ℝ) (n : ℤ) :
    lerchFourierStripMajorant σ₀ σ₁ B c n =
      Real.exp (π * B) * max (lerchFourierMajorant σ₀ c n) (lerchFourierMajorant σ₁ c n) := rfl

/-- For $\sigma_0 > 1$ and $\sigma_1 > 1$, `Bernoulli.lerchFourierStripMajorant` is summable. -/
theorem summable_lerchFourierStripMajorant {σ₀ σ₁ : ℝ} (hσ₀ : 1 < σ₀) (hσ₁ : 1 < σ₁) (B c : ℝ) :
    Summable (lerchFourierStripMajorant σ₀ σ₁ B c) := by
  refine Summable.mul_left _ (Summable.of_nonneg_of_le
    (fun n ↦ le_trans (lerchFourierMajorant_nonneg σ₀ c n) (le_max_left _ _))
    (fun n ↦ max_le_add_of_nonneg (lerchFourierMajorant_nonneg σ₀ c n)
      (lerchFourierMajorant_nonneg σ₁ c n))
    ((summable_lerchFourierMajorant hσ₀ c).add (summable_lerchFourierMajorant hσ₁ c)))

/-- Uniform vertical-strip majorant bound for `Bernoulli.lerchFourierTerm`. -/
theorem norm_lerchFourierTerm_le_stripMajorant {σ₀ σ₁ B : ℝ} {s : ℂ} (hσ₀ : σ₀ ≤ s.re)
    (hσ₁ : s.re ≤ σ₁) (hB : |s.im| ≤ B) (x c : ℝ) (n : ℤ) :
    ‖lerchFourierTerm s x c n‖ ≤ lerchFourierStripMajorant σ₀ σ₁ B c n := by
  refine (norm_lerchFourierTerm_le s x c n).trans ?_
  rw [lerchFourierStripMajorant_apply]
  refine mul_le_mul (Real.exp_le_exp.mpr (by gcongr)) ?_
    (lerchFourierMajorant_nonneg s.re c n) (Real.exp_nonneg _)
  by_cases h : (n : ℝ) + c = 0; · simp [h]
  have hpos : 0 < |(n : ℝ) + c| := abs_pos.mpr h
  rw [lerchFourierMajorant_def, lerchFourierMajorant_def, lerchFourierMajorant_def,
    ite_eq_right h, ite_eq_right h, ite_eq_right h]
  rcases le_or_gt 1 |(n : ℝ) + c| with hge1 | hlt1
  · exact le_trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos σ₀)
      (Real.rpow_le_rpow_of_exponent_le hge1 hσ₀)) (le_max_left _ _)
  · exact le_trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos σ₁)
      (Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le hσ₁)) (le_max_right _ _)

private lemma isOpen_lerchStripSet (σ₀ σ₁ B : ℝ) :
    IsOpen {s : ℂ | σ₀ < s.re ∧ s.re < σ₁ ∧ |s.im| < B} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))

private lemma continuous_lerchFourierTerm (c : ℝ) (n : ℤ) :
    Continuous (fun p : ℂ × ℝ ↦ lerchFourierTerm p.1 p.2 c n) := by
  by_cases h : (n : ℝ) + c = 0
  · simp only [lerchFourierTerm_of_add_eq_zero _ _ h]; exact continuous_const
  · simp only [lerchFourierTerm_of_add_ne_zero _ _ h]
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h)]
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_ofReal.comp (continuous_const.mul continuous_snd)))).div
      (Complex.continuous_exp.comp (continuous_const.mul continuous_fst))
      (fun _ ↦ Complex.exp_ne_zero _)

private lemma differentiable_lerchFourierTerm_left (x c : ℝ) (n : ℤ) :
    Differentiable ℂ (fun s : ℂ ↦ lerchFourierTerm s x c n) := by
  by_cases h : (n : ℝ) + c = 0
  · simp only [lerchFourierTerm_of_add_eq_zero _ x h]; exact differentiable_const 0
  · simp only [lerchFourierTerm_of_add_ne_zero _ x h]
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h)]
    exact (differentiable_const _).div
      ((differentiable_id.const_mul _).cexp) (fun _ ↦ Complex.exp_ne_zero _)

/-- Joint continuity of `lerchFourierSeries` on $\{\mathrm{Re}(s) > 1\} \times \mathbb{R}$. -/
theorem continuousOn_lerchFourierSeries (c : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ lerchFourierSeries p.1 p.2 c) {p : ℂ × ℝ | 1 < p.1.re} := by
  intro p₀ hp₀; have hs₀ : 1 < p₀.1.re := hp₀
  let V : Set ℂ := {s : ℂ | (1 + p₀.1.re) / 2 < s.re ∧ s.re < p₀.1.re + 1 ∧
    |s.im| < |p₀.1.im| + 1}
  have hW_open : IsOpen (Prod.fst ⁻¹' V : Set (ℂ × ℝ)) :=
    (isOpen_lerchStripSet _ _ _).preimage continuous_fst
  have hp₀W : p₀ ∈ (Prod.fst ⁻¹' V : Set (ℂ × ℝ)) := ⟨by linarith, by linarith, by linarith⟩
  have hcontW : ContinuousOn (fun p : ℂ × ℝ ↦ lerchFourierSeries p.1 p.2 c) (Prod.fst ⁻¹' V) :=
    continuousOn_tsum (fun n ↦ (continuous_lerchFourierTerm c n).continuousOn)
      (summable_lerchFourierStripMajorant (by linarith) (by linarith) _ c)
      fun n p hp ↦ norm_lerchFourierTerm_le_stripMajorant hp.1.le hp.2.1.le hp.2.2.le p.2 c n
  exact (hcontW.continuousAt (hW_open.mem_nhds hp₀W)).continuousWithinAt

/-- Complex differentiability of `s ↦ lerchFourierSeries s x c` on $\{\mathrm{Re}(s) > 1\}$. -/
theorem differentiableOn_lerchFourierSeries (x c : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ lerchFourierSeries s x c) {s : ℂ | 1 < s.re} := by
  intro s₀ hs₀; have hs₀' : 1 < s₀.re := hs₀
  let V : Set ℂ := {s : ℂ | (1 + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1 ∧ |s.im| < |s₀.im| + 1}
  have hV_open : IsOpen V := isOpen_lerchStripSet _ _ _
  have hs₀V : s₀ ∈ V := ⟨by linarith, by linarith, by linarith⟩
  have hdiffV : DifferentiableOn ℂ (fun s : ℂ ↦ lerchFourierSeries s x c) V :=
    differentiableOn_tsum_of_summable_norm
      (summable_lerchFourierStripMajorant (by linarith) (by linarith) _ c)
      (fun n ↦ (differentiable_lerchFourierTerm_left x c n).differentiableOn) hV_open
      (fun n s hs ↦ norm_lerchFourierTerm_le_stripMajorant hs.1.le hs.2.1.le hs.2.2.le x c n)
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

private lemma differentiableOn_lerchPrefactor :
    DifferentiableOn ℂ (fun s : ℂ ↦ -Complex.Gamma (s + 1) / (2 * (π : ℂ) * I) ^ s)
      {s : ℂ | 1 < s.re} := by
  intro s₀ hs₀; have hs₀' : 1 < s₀.re := hs₀
  have hgam : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + 1)) s₀ := by
    refine (Complex.differentiableAt_Gamma (s₀ + 1) fun m hEq ↦ ?_).comp s₀
      (differentiableAt_id.add (differentiableAt_const 1))
    have hre := congr_arg Complex.re hEq
    simp only [add_re, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * (π : ℂ) * I) ^ s) s₀ := by
    rw [funext (cpow_def_of_ne_zero two_pi_I_ne_zero)]; exact (differentiableAt_id.const_mul _).cexp
  exact (hgam.neg.div hpow (two_pi_I_cpow_ne_zero s₀)).differentiableWithinAt

/-- Holomorphicity of $s \mapsto L_s(x, c)$ on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1\}$. -/
theorem differentiableOn_lerchFourier (x c : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ lerchFourier s x c) {s : ℂ | 1 < s.re} :=
  differentiableOn_lerchPrefactor.mul (differentiableOn_lerchFourierSeries x c)

/-- Joint continuity of $(s, x) \mapsto L_s(x, c)$ on $\{\mathrm{Re}(s) > 1\} \times \mathbb{R}$. -/
theorem continuousOn_lerchFourier (c : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ lerchFourier p.1 p.2 c) {p : ℂ × ℝ | 1 < p.1.re} :=
  (differentiableOn_lerchPrefactor.continuousOn.comp continuous_fst.continuousOn
    fun _ hp ↦ hp).mul (continuousOn_lerchFourierSeries c)

/-- Continuity of $x \mapsto L_s(x, c)$ on $\mathbb{R}$ when $\mathrm{Re}(s) > 1$. -/
@[fun_prop] theorem continuous_lerchFourier_right {s : ℂ} (hs : 1 < s.re) (c : ℝ) :
    Continuous (fun x : ℝ ↦ lerchFourier s x c) := by
  rw [← continuousOn_univ]
  exact (continuousOn_lerchFourier c).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ ↦ hs

/-- Continuity of $x \mapsto L_s(x, c) e^{-2\pi i y x}$ when $\mathrm{Re}(s) > 1$. -/
theorem continuous_lerchFourier_mul_exp {s : ℂ} (hs : 1 < s.re) (c y : ℝ) :
    Continuous
      (fun x : ℝ ↦ lerchFourier s x c * Complex.exp (-2 * (π : ℂ) * I * ((y * x : ℝ) : ℂ))) :=
  (continuous_lerchFourier_right hs c).mul (by fun_prop)

/-- For $\mathrm{Re}(s) > 1$, $x \mapsto L_s(x, c)$ is interval-integrable on $[a, b]$. -/
theorem intervalIntegrable_lerchFourier {s : ℂ} (hs : 1 < s.re) (c a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ lerchFourier s x c) volume a b :=
  (continuous_lerchFourier_right hs c).intervalIntegrable a b

/-- Interval integrability of $x \mapsto L_s(x, c) e^{-2\pi i y x}$ for $\mathrm{Re}(s) > 1$. -/
theorem intervalIntegrable_lerchFourier_mul_exp {s : ℂ} (hs : 1 < s.re) (c y a b : ℝ) :
    IntervalIntegrable
      (fun x : ℝ ↦ lerchFourier s x c * Complex.exp (-2 * (π : ℂ) * I * ((y * x : ℝ) : ℂ)))
      volume a b := (continuous_lerchFourier_mul_exp hs c y).intervalIntegrable a b

/-- Integer shift invariance of `Bernoulli.lerchFourierSeries` in $c$. -/
@[simp, grind =] theorem lerchFourierSeries_add_intCast (s : ℂ) (x c : ℝ) (m : ℤ) :
    lerchFourierSeries s x (c + (m : ℝ)) = lerchFourierSeries s x c := by
  rw [lerchFourierSeries, lerchFourierSeries, ← (Equiv.subRight m).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.subRight_apply, lerchFourierTerm, lerchFourierTerm, Int.cast_sub,
    show (n : ℝ) - (m : ℝ) + (c + (m : ℝ)) = (n : ℝ) + c by ring]

/-- Shift invariance $L_s(x, c + m) = L_s(x, c)$ for $m \in \mathbb{Z}$. -/
@[simp, grind =] theorem lerchFourier_add_intCast (s : ℂ) (x c : ℝ) (m : ℤ) :
    lerchFourier s x (c + (m : ℝ)) = lerchFourier s x c := by
  rw [lerchFourier, lerchFourier, lerchFourierSeries_add_intCast]

/-- For every integer $m \in \mathbb{Z}$, $L_s(x, m) = L_s(x, 0)$. -/
theorem lerchFourier_intCast_eq_zero_right (s : ℂ) (x : ℝ) (m : ℤ) :
    lerchFourier s x (m : ℝ) = lerchFourier s x 0 := by simpa using lerchFourier_add_intCast s x 0 m

/-- Quasiperiodicity $L_s(x + m, c) = e^{2 \pi i c m} L_s(x, c)$ for $m \in \mathbb{Z}$. -/
theorem lerchFourier_add_intCast_left (s : ℂ) (x c : ℝ) (m : ℤ) :
    lerchFourier s (x + (m : ℝ)) c =
      Complex.exp (2 * (π : ℂ) * I * ((c * (m : ℝ) : ℝ) : ℂ)) * lerchFourier s x c := by
  have hterm : ∀ n : ℤ, lerchFourierTerm s (x + (m : ℝ)) c n =
      Complex.exp (2 * (π : ℂ) * I * ((c * (m : ℝ) : ℝ) : ℂ)) * lerchFourierTerm s x c n := by
    intro n; by_cases h : (n : ℝ) + c = 0
    · simp [lerchFourierTerm_of_add_eq_zero _ _ h]
    · rw [lerchFourierTerm_of_add_ne_zero _ _ h, lerchFourierTerm_of_add_ne_zero _ _ h,
        show 2 * (π : ℂ) * I * ((((n : ℝ) + c) * (x + (m : ℝ)) : ℝ) : ℂ) =
          (((n * m : ℤ) : ℂ) * (2 * (π : ℂ) * I)) + (2 * (π : ℂ) * I * ((c * (m : ℝ) : ℝ) : ℂ)) +
            (2 * (π : ℂ) * I * ((((n : ℝ) + c) * x : ℝ) : ℂ)) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, mul_div_assoc]
  rw [lerchFourier, lerchFourier, lerchFourierSeries, lerchFourierSeries]; simp_rw [hterm]
  rw [tsum_mul_left]; ring

/-- Unit-step quasiperiodicity $L_s(x + 1, c) = e^{2 \pi i c} L_s(x, c)$. -/
theorem lerchFourier_add_one_left (s : ℂ) (x c : ℝ) :
    lerchFourier s (x + 1) c = Complex.exp (2 * (π : ℂ) * I * (c : ℂ)) * lerchFourier s x c := by
  simpa using lerchFourier_add_intCast_left s x c 1

/-- Integer periodicity $L_s(x + m, c) = L_s(x, c)$ when $c, m \in \mathbb{Z}$. -/
theorem lerchFourier_add_intCast_left_of_intCast (s : ℂ) (x : ℝ) (m c : ℤ) :
    lerchFourier s (x + (m : ℝ)) (c : ℝ) = lerchFourier s x (c : ℝ) := by
  rw [lerchFourier_add_intCast_left,
    show 2 * (π : ℂ) * I * (((c : ℝ) * (m : ℝ) : ℝ) : ℂ) =
      ((c * m : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- When $c \in \mathbb{Z}$, $x \mapsto L_s(x, c)$ is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_lerchFourier_intCast (s : ℂ) (c : ℤ) :
    Function.Periodic (fun x : ℝ ↦ lerchFourier s x (c : ℝ)) 1 := fun x ↦ by
  simpa using lerchFourier_add_intCast_left_of_intCast s x 1 c

/-- Fractional-part invariance $L_s(\{x\}, c) = L_s(x, c)$ whenever $c \in \mathbb{Z}$. -/
theorem lerchFourier_fract_intCast (s : ℂ) (x : ℝ) (c : ℤ) :
    lerchFourier s (Int.fract x) (c : ℝ) = lerchFourier s x (c : ℝ) := by
  conv_rhs => rw [← Int.fract_add_floor x]
  exact (lerchFourier_add_intCast_left_of_intCast s (Int.fract x) ⌊x⌋ c).symm

private lemma integral_exp_two_pi_I_int_mul (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  rw [ite_eq_right hk,
    integral_exp_mul_complex (mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.mpr hk))]
  simp only [ofReal_one, mul_one, mul_comm (2 * (π : ℂ) * I) (k : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma integral_lerchFourierSeries_mul_exp {s : ℂ} (hs : 1 < s.re) (c : ℝ) (m : ℤ) :
    (∫ x in (0 : ℝ)..1, lerchFourierSeries s x c *
        Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) =
      if (m : ℝ) + c = 0 then 0 else 1 / (((m : ℝ) + c : ℝ) : ℂ) ^ s := by
  let F : ℤ → ℝ → ℂ := fun n x ↦
    lerchFourierTerm s x c n * Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))
  have hcontF : ∀ n : ℤ, Continuous (F n) := fun n ↦
    (((continuous_lerchFourierTerm c n).comp (continuous_const.prodMk continuous_id)).mul
      (by fun_prop))
  have hbound : ∀ (n : ℤ) (x : ℝ),
      ‖F n x‖ ≤ Real.exp (π * |s.im|) * lerchFourierMajorant s.re c n := fun n x ↦ by
    dsimp only [F]; rw [norm_mul, show
      ‖Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))‖ = 1 by
      rw [show -2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ) =
        2 * (π : ℂ) * I * ((-(((m : ℝ) + c) * x) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_two_pi_mul_I_mul_ofReal], mul_one]
    exact norm_lerchFourierTerm_le s x c n
  have hhasSum : HasSum (fun n : ℤ ↦ ∫ x in (0 : ℝ)..1, F n x)
      (∫ x in (0 : ℝ)..1, lerchFourierSeries s x c *
        Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ Real.exp (π * |s.im|) * lerchFourierMajorant s.re c n)
      (fun n ↦ (hcontF n).aestronglyMeasurable)
      (fun n ↦ Filter.Eventually.of_forall fun x _ ↦ hbound n x)
      (Filter.Eventually.of_forall fun _ _ ↦ (summable_lerchFourierMajorant hs c).mul_left _)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ ↦ (summable_lerchFourierTerm hs x c).hasSum.mul_right _)
  have hterm : ∀ n : ℤ, (∫ x in (0 : ℝ)..1, F n x) =
      if n = m then (if (m : ℝ) + c = 0 then 0 else 1 / (((m : ℝ) + c : ℝ) : ℂ) ^ s) else 0 := by
    intro n; dsimp only [F]
    by_cases hnc : (n : ℝ) + c = 0
    · simp only [lerchFourierTerm_of_add_eq_zero s _ hnc, zero_mul, intervalIntegral.integral_zero]
      rcases eq_or_ne n m with rfl | hnm; · simp [hnc]
      · simp [hnm]
    · have hfun : (fun x : ℝ ↦ lerchFourierTerm s x c n *
          Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) =
          fun x : ℝ ↦ (1 / (((n : ℝ) + c : ℝ) : ℂ) ^ s) *
            Complex.exp (2 * (π : ℂ) * I * ((n - m : ℤ) : ℂ) * (x : ℂ)) := by
        ext x; rw [lerchFourierTerm_of_add_ne_zero s x hnc, div_mul_eq_mul_div, div_eq_inv_mul,
          one_div, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int_mul (n - m)]
      rcases eq_or_ne n m with rfl | hnm; · simp [hnc]
      · simp [sub_eq_zero.not.mpr hnm, hnm]
  simp_rw [hterm] at hhasSum
  exact ((hasSum_ite_eq m _).unique hhasSum).symm

/-- Fourier kernel integral of `Bernoulli.lerchFourier` for $\mathrm{Re}(s) > 1$. -/
theorem integral_lerchFourier_mul_exp_eq_ite {s : ℂ} (hs : 1 < s.re) (c : ℝ) (m : ℤ) :
    (∫ x in (0 : ℝ)..1, lerchFourier s x c *
        Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) =
      if (m : ℝ) + c = 0 then 0
      else -Complex.Gamma (s + 1) /
        ((2 * (π : ℂ) * I) ^ s * (((m : ℝ) + c : ℝ) : ℂ) ^ s) := by
  have hpull : (fun x : ℝ ↦ lerchFourier s x c *
        Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) =
      fun x : ℝ ↦ (-Complex.Gamma (s + 1) / (2 * (π : ℂ) * I) ^ s) *
        (lerchFourierSeries s x c *
          Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) := by
    ext x; rw [lerchFourier_def, mul_assoc]
  rw [hpull, intervalIntegral.integral_const_mul, integral_lerchFourierSeries_mul_exp hs c m]
  split_ifs; · simp
  ring

/-- Normalized Fourier kernel integral recovering $(m + c)^{-s}$ for $\mathrm{Re}(s) > 1$. -/
theorem neg_cpow_div_gamma_mul_integral_lerchFourier {s : ℂ} (hs : 1 < s.re) (c : ℝ) (m : ℤ) :
    -(2 * (π : ℂ) * I) ^ s / Complex.Gamma (s + 1) *
        (∫ x in (0 : ℝ)..1, lerchFourier s x c *
          Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) =
      if (m : ℝ) + c = 0 then 0 else 1 / (((m : ℝ) + c : ℝ) : ℂ) ^ s := by
  rw [integral_lerchFourier_mul_exp_eq_ite hs c m]
  split_ifs with hmc; · simp
  have hgam : Complex.Gamma (s + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [add_re]; linarith)
  have hpi := two_pi_I_cpow_ne_zero s
  field_simp [hgam, hpi]

/-- Fourier integral formula for $(m + c)^{-s}$ when $\mathrm{Re}(s) > 1$ and $m + c \ne 0$. -/
theorem integral_lerchFourier_mul_exp_of_add_ne_zero {s : ℂ} (hs : 1 < s.re) {c : ℝ} {m : ℤ}
    (hmc : (m : ℝ) + c ≠ 0) :
    -(2 * (π : ℂ) * I) ^ s / Complex.Gamma (s + 1) *
        (∫ x in (0 : ℝ)..1, lerchFourier s x c *
          Complex.exp (-2 * (π : ℂ) * I * ((((m : ℝ) + c) * x : ℝ) : ℂ))) =
      1 / (((m : ℝ) + c : ℝ) : ℂ) ^ s := by
  rw [neg_cpow_div_gamma_mul_integral_lerchFourier hs c m, ite_eq_right hmc]

/-- Coset Fourier integral formula for $y^{-s}$ ($\mathrm{Re}(s) > 1$, $y \in \mathbb{Z}+c$). -/
theorem integral_lerchFourier_mul_exp_of_mem_int_add {s : ℂ} (hs : 1 < s.re) {y c : ℝ}
    (hyc : ∃ m : ℤ, y = (m : ℝ) + c) (hy : y ≠ 0) :
    -(2 * (π : ℂ) * I) ^ s / Complex.Gamma (s + 1) *
        (∫ x in (0 : ℝ)..1,
          lerchFourier s x c * Complex.exp (-2 * (π : ℂ) * I * ((y * x : ℝ) : ℂ))) =
      1 / (y : ℂ) ^ s := by
  rcases hyc with ⟨m, rfl⟩; exact integral_lerchFourier_mul_exp_of_add_ne_zero hs hy

/-- Mean-value vanishing $\int_0^1 L_s(x, c)\, \mathrm{d}x = 0$ for $c \in \mathbb{Z}$. -/
theorem integral_lerchFourier_intCast {s : ℂ} (hs : 1 < s.re) (c : ℤ) :
    (∫ x in (0 : ℝ)..1, lerchFourier s x (c : ℝ)) = 0 := by
  have h0 : ((-c : ℤ) : ℝ) + (c : ℝ) = 0 := by push_cast; ring
  have hid := integral_lerchFourier_mul_exp_eq_ite hs (c : ℝ) (-c)
  simpa only [h0, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ite_true] using hid

/-- `IntervalIntegrable` on $[0, 1]$ for the $n$-th Fourier integrand of $B_k(x)$. -/
theorem intervalIntegrable_aeval_bernoulli_mul_exp (k : ℕ) (n : ℤ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) *
        Complex.exp (-2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ))) volume 0 1 := by
  simp_rw [← ofReal_bernoulliFun_eq_aeval]
  exact ((Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).mul
    (by fun_prop)).intervalIntegrable 0 1

/-- Unit-interval Fourier integral of $B_k(x)$ for $k \ge 1$ and $n \in \mathbb{Z}$. -/
theorem integral_aeval_bernoulli_mul_exp {k : ℕ} (hk : k ≠ 0) (n : ℤ) :
    (∫ x in (0 : ℝ)..1, Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) *
        Complex.exp (-2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ))) =
      if n = 0 then 0 else -(k.factorial : ℂ) / (2 * (π : ℂ) * I * (n : ℂ)) ^ k := by
  have hcoeff := bernoulliFourierCoeff_eq hk n
  dsimp only [bernoulliFourierCoeff] at hcoeff
  rw [AddCircle.fourierCoeffOn_eq_integral] at hcoeff
  simp only [sub_zero, one_div, inv_one, one_smul] at hcoeff
  have hint : (∫ x in (0 : ℝ)..1, Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) *
        Complex.exp (-2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ))) =
      -(k.factorial : ℂ) / (2 * (π : ℂ) * I * (n : ℂ)) ^ k := by
    rw [← hcoeff]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← ofReal_bernoulliFun_eq_aeval, smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply]
    congr 2; push_cast; simp only [sub_zero, div_one]; ring
  rw [hint]; split_ifs with hn; · subst hn; simp [zero_pow hk]
  · rfl

private lemma integral_aeval_bernoulli_eq_zero {k : ℕ} (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..1, Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k)) = 0 := by
  simpa using integral_aeval_bernoulli_mul_exp hk 0

/-- Normalized Fourier integral representation of $n^{-k}$ against `bernoulliFun` on $[0, 1]$. -/
theorem integral_bernoulliFun_mul_exp {k : ℕ} (hk : k ≠ 0) (n : ℤ) :
    -(2 * (π : ℂ) * I) ^ k / (k.factorial : ℂ) *
        (∫ x in (0 : ℝ)..1,
          (bernoulliFun k x : ℂ) * Complex.exp (-2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ))) =
      if n = 0 then 0 else 1 / (n : ℂ) ^ k := by
  simp_rw [ofReal_bernoulliFun_eq_aeval]
  rw [integral_aeval_bernoulli_mul_exp hk n]
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [ite_eq_right hn, ite_eq_right hn, mul_pow]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpi : (2 * (π : ℂ) * I) ^ k ≠ 0 := pow_ne_zero k two_pi_I_ne_zero
  have hn' : (n : ℂ) ^ k ≠ 0 := pow_ne_zero k (Int.cast_ne_zero.mpr hn)
  field_simp [hfac, hpi, hn']; ring

/-- First Bernoulli polynomial Fourier coefficient identity for $n \ne 0$. -/
theorem neg_two_pi_I_mul_integral_aeval_bernoulli_one_mul_exp {n : ℤ} (hn : n ≠ 0) :
    (-2 * (π : ℂ) * I) *
        (∫ x in (0 : ℝ)..1, Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 1) *
          Complex.exp (-2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ))) =
      1 / (n : ℂ) := by
  rw [integral_aeval_bernoulli_mul_exp one_ne_zero n, ite_eq_right hn]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one]
  have h2pi : (2 : ℂ) * π * I ≠ 0 := two_pi_I_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  field_simp [h2pi, hnC]

private lemma aeval_bernoulli_one_sub (k : ℕ) (y : ℂ) :
    Polynomial.aeval (1 - y) (Polynomial.bernoulli k) =
      (-1 : ℂ) ^ k * Polynomial.aeval y (Polynomial.bernoulli k) := by
  simpa [Polynomial.aeval_comp] using
    congr_arg (Polynomial.aeval y) (Polynomial.bernoulli_comp_one_sub_X k)

/-- Pointwise Fourier series expansion of $B_k(x - \lfloor x \rfloor)$ for $k \ge 2$. -/
theorem hasSum_exp_div_intCast_pow {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    HasSum
      (fun n : {n : ℤ // n ≠ 0} ↦
        Complex.exp (2 * (π : ℂ) * I * ((n : ℤ) : ℂ) * (x : ℂ)) / ((n : ℤ) : ℂ) ^ k)
      (-(2 * (π : ℂ) * I) ^ k / (k.factorial : ℂ) * (bernoulliFun k (Int.fract x) : ℂ)) := by
  have hmem : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hsum := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hk hmem
  have hsupp : Function.support
      (fun n : ℤ ↦ 1 / (n : ℂ) ^ k * AddCircle.fourier n ((Int.fract x : ℝ) : UnitAddCircle)) ⊆
      {n : ℤ | n ≠ 0} := by
    intro n hn; rw [Set.mem_ofPred]; rintro rfl
    exact hn (by simp [zero_pow (by omega : k ≠ 0)])
  refine ((hasSum_subtype_iff_of_support_subset hsupp).mpr hsum).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [AddCircle.fourier_coe_apply, one_div_mul_eq_div]; simp only [ofReal_one, div_one]; congr 1
  have hdecomp : (x : ℂ) = ((Int.fract x : ℝ) : ℂ) + (⌊x⌋ : ℂ) :=
    mod_cast (Int.fract_add_floor x).symm
  have hexp : 2 * (π : ℂ) * I * ((n : ℤ) : ℂ) * (x : ℂ) =
      2 * (π : ℂ) * I * ((n : ℤ) : ℂ) * ((Int.fract x : ℝ) : ℂ) +
        (((n : ℤ) * ⌊x⌋ : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
    rw [hdecomp]; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_assoc, mul_assoc]

/-- At $k \ge 2$ and $c \in \mathbb{Z}$, $L_k(x, c) = B_k(\{x\})$. -/
theorem lerchFourier_natCast_eq_bernoulliFun_fract {k : ℕ} (hk : 2 ≤ k) (x : ℝ) (c : ℤ) :
    lerchFourier (k : ℂ) x (c : ℝ) = (bernoulliFun k (Int.fract x) : ℂ) := by
  rw [lerchFourier_intCast_eq_zero_right, lerchFourier_def, lerchFourierSeries_def]
  have hsupp : Function.support (lerchFourierTerm (k : ℂ) x 0) ⊆ {n : ℤ | n ≠ 0} := by
    intro n hn; rw [Set.mem_ofPred]; rintro rfl; exact hn (by simp [lerchFourierTerm])
  have hsub : HasSum (fun n : {n : ℤ | n ≠ 0} ↦ lerchFourierTerm (k : ℂ) x 0 (n : ℤ))
      (-(2 * (π : ℂ) * I) ^ k / (k.factorial : ℂ) * (bernoulliFun k (Int.fract x) : ℂ)) := by
    refine (hasSum_exp_div_intCast_pow hk x).congr_fun fun n ↦ ?_
    have hnR : ((n : ℤ) : ℝ) + 0 ≠ 0 := by rw [add_zero]; exact Int.cast_ne_zero.mpr n.property
    rw [lerchFourierTerm_of_add_ne_zero (k : ℂ) x hnR]
    simp [Complex.cpow_natCast, mul_assoc]
  have hhasSum := (hasSum_subtype_iff_of_support_subset hsupp).mp hsub
  rw [hhasSum.tsum_eq, Complex.Gamma_nat_eq_factorial, Complex.cpow_natCast]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2pi : (2 * (π : ℂ) * I) ^ k ≠ 0 := pow_ne_zero k two_pi_I_ne_zero
  field_simp [hfac, h2pi]

/-- Bridge identifying $L_k(x, c)$ ($k \ge 2, c \in \mathbb{Z}$) with `Real.periodicBernoulli`. -/
theorem lerchFourier_natCast_eq_periodicBernoulli {k : ℕ} (hk : 2 ≤ k) (x : ℝ) (c : ℤ) :
    lerchFourier (k : ℂ) x (c : ℝ) = (Real.periodicBernoulli k x : ℂ) := by
  rw [lerchFourier_natCast_eq_bernoulliFun_fract hk x c,
    Real.periodicBernoulli_eq_bernoulliFun_fract (fun h ↦ by omega)]

/-- Special-value evaluation $L_2(0, 0) = 1 / 6$. -/
theorem lerchFourier_two_zero_zero : lerchFourier 2 0 0 = (1 / 6 : ℂ) := by
  have h := lerchFourier_natCast_eq_bernoulliFun_fract (k := 2) (by decide) 0 0
  simp only [Nat.cast_ofNat, Int.cast_zero, Int.fract_zero, bernoulliFun_two] at h
  rw [h]; push_cast; norm_num

/-- Midpoint special-value evaluation $L_2(1 / 2, 0) = -1 / 12$. -/
theorem lerchFourier_two_half_zero : lerchFourier 2 (1 / 2 : ℝ) 0 = (-1 / 12 : ℂ) := by
  have h := lerchFourier_natCast_eq_bernoulliFun_fract (k := 2) (by decide) (1 / 2 : ℝ) 0
  have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  simp only [Nat.cast_ofNat, Int.cast_zero, hfr, bernoulliFun_two] at h
  rw [h]; push_cast; norm_num

/-- Identity $B_2(z) B_2(1 - z) = B_4(z) + \frac{1}{3} B_2(z) + \frac{1}{180}$ on $\mathbb{C}$. -/
theorem aeval_bernoulli_two_mul_one_sub (z : ℂ) :
    Polynomial.aeval z (Polynomial.bernoulli 2) *
        Polynomial.aeval (1 - z) (Polynomial.bernoulli 2) =
      Polynomial.aeval z (Polynomial.bernoulli 4) +
        (1 / 3 : ℂ) * Polynomial.aeval z (Polynomial.bernoulli 2) + (1 / 180 : ℂ) := by
  rw [aeval_bernoulli_one_sub 2 z]
  have h2 : Polynomial.aeval z (Polynomial.bernoulli 2) = z ^ 2 - z + (1 / 6 : ℂ) := by
    simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [bernoulli_two, bernoulli_one, bernoulli_zero]; norm_num [Nat.choose]; ring
  have h4 : Polynomial.aeval z (Polynomial.bernoulli 4) =
      z ^ 4 - 2 * z ^ 3 + z ^ 2 - (1 / 30 : ℂ) := by
    simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three,
      bernoulli_two, bernoulli_one, bernoulli_zero]
    norm_num [Nat.choose]; ring
  rw [h2, h4]; ring

/-- `IntervalIntegrable` on $[0, 1]$ for the $B_2(x) B_2(1 - x)$ Fourier convolution integrand. -/
theorem intervalIntegrable_exp_mul_aeval_bernoulli_two_conv (m : ℤ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ)) *
        Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2) *
        Polynomial.aeval (1 - (x : ℂ)) (Polynomial.bernoulli 2)) volume 0 1 := by
  have hfn : (fun x : ℝ ↦ Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ)) *
        Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2) *
        Polynomial.aeval (1 - (x : ℂ)) (Polynomial.bernoulli 2)) =
      fun x : ℝ ↦ Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ)) *
        (bernoulliFun 2 x : ℂ) * (bernoulliFun 2 (1 - x) : ℂ) := by
    ext x; rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_bernoulliFun_eq_aeval, ← ofReal_bernoulliFun_eq_aeval]
  rw [hfn]
  exact ((((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ))).mul
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 2))).mul
    (Complex.continuous_ofReal.comp ((continuous_bernoulliFun 2).comp
      (by fun_prop))))).intervalIntegrable 0 1

/-- Zero-frequency integral $\int_0^1 B_2(x) B_2(1 - x)\,\mathrm{d}x = \frac{1}{180}$. -/
theorem integral_aeval_bernoulli_two_mul_one_sub :
    (∫ x in (0 : ℝ)..1, Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2) *
        Polynomial.aeval (1 - (x : ℂ)) (Polynomial.bernoulli 2)) = (1 / 180 : ℂ) := by
  simp_rw [aeval_bernoulli_two_mul_one_sub]
  have hint4 : IntervalIntegrable
      (fun x : ℝ ↦ Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 4)) volume 0 1 := by
    simpa using intervalIntegrable_aeval_bernoulli_mul_exp 4 0
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2)) volume 0 1 := by
    simpa using intervalIntegrable_aeval_bernoulli_mul_exp 2 0
  rw [intervalIntegral.integral_add (hint4.add (hint2.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add hint4 (hint2.const_mul _), intervalIntegral.integral_const_mul,
    integral_aeval_bernoulli_eq_zero (by decide : 4 ≠ 0),
    integral_aeval_bernoulli_eq_zero (by decide : 2 ≠ 0)]
  simp

/-- Fourier convolution integral of $B_2(x) B_2(1 - x)$ on $[0, 1]$ for $m \ne 0$. -/
theorem integral_exp_mul_aeval_bernoulli_two_mul_one_sub {m : ℤ} (hm : m ≠ 0) :
    (∫ x in (0 : ℝ)..1, Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ)) *
        Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2) *
        Polynomial.aeval (1 - (x : ℂ)) (Polynomial.bernoulli 2)) =
      2 / (3 * (2 * (π : ℂ) * (m : ℂ)) ^ 2) - 24 / (2 * (π : ℂ) * (m : ℂ)) ^ 4 := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ))
  have hfn : (fun x : ℝ ↦ e x * Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2) *
        Polynomial.aeval (1 - (x : ℂ)) (Polynomial.bernoulli 2)) =
      fun x : ℝ ↦ (Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 4) * e x +
        (1 / 3 : ℂ) * (Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2) * e x)) +
          (1 / 180 : ℂ) * e x := by
    ext x; rw [mul_assoc, aeval_bernoulli_two_mul_one_sub]; ring
  have hint4 := intervalIntegrable_aeval_bernoulli_mul_exp 4 m
  have hint2 := intervalIntegrable_aeval_bernoulli_mul_exp 2 m
  have hint0 : IntervalIntegrable (fun x : ℝ ↦ (1 / 180 : ℂ) * e x) volume 0 1 :=
    Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 1
  rw [hfn, intervalIntegral.integral_add (hint4.add (hint2.const_mul _)) hint0,
    intervalIntegral.integral_add hint4 (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_aeval_bernoulli_mul_exp (by decide : 4 ≠ 0) m,
    integral_aeval_bernoulli_mul_exp (by decide : 2 ≠ 0) m,
    ite_eq_right hm, ite_eq_right hm]
  have he0 : (∫ x in (0 : ℝ)..1, e x) = 0 := by
    have he_eq : e = fun x : ℝ ↦ Complex.exp (2 * (π : ℂ) * I * ((-m : ℤ) : ℂ) * (x : ℂ)) := by
      ext x; dsimp only [e]; congr 1; push_cast; ring
    rw [he_eq, integral_exp_two_pi_I_int_mul (-m), ite_eq_right (neg_ne_zero.mpr hm)]
  rw [he0, mul_zero, add_zero]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hi4 : (2 * (π : ℂ) * I * (m : ℂ)) ^ 4 = (2 * (π : ℂ) * (m : ℂ)) ^ 4 := by
    rw [show 2 * (π : ℂ) * I * (m : ℂ) = I * (2 * (π : ℂ) * (m : ℂ)) by ring, mul_pow,
      show I ^ 4 = 1 by norm_num, one_mul]
  have hi2 : (2 * (π : ℂ) * I * (m : ℂ)) ^ 2 = -(2 * (π : ℂ) * (m : ℂ)) ^ 2 := by
    rw [show 2 * (π : ℂ) * I * (m : ℂ) = I * (2 * (π : ℂ) * (m : ℂ)) by ring, mul_pow, I_sq,
      neg_one_mul]
  rw [show (Nat.factorial 4 : ℂ) = 24 by norm_num [Nat.factorial],
    show (Nat.factorial 2 : ℂ) = 2 by norm_num [Nat.factorial], hi4, hi2]
  field_simp [hpi, hmC]; ring

/-- Scaled Mordell–Tornheim $B_2$ convolution identity for $m \in \mathbb{Z} \setminus \{0\}$. -/
theorem scaled_integral_exp_mul_aeval_bernoulli_two_mul_one_sub {m : ℤ} (hm : m ≠ 0) :
    ((2 * (π : ℂ) * I) ^ 2 / (Nat.factorial 2 : ℂ)) ^ 2 *
        (∫ x in (0 : ℝ)..1, Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ)) *
          Polynomial.aeval (x : ℂ) (Polynomial.bernoulli 2) *
          Polynomial.aeval (1 - (x : ℂ)) (Polynomial.bernoulli 2)) =
      2 * (π : ℂ) ^ 2 / (3 * (m : ℂ) ^ 2) - 6 / (m : ℂ) ^ 4 := by
  rw [integral_exp_mul_aeval_bernoulli_two_mul_one_sub hm]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hpref : (((2 : ℂ) * π * I) ^ 2 / 2) ^ 2 = 4 * (π : ℂ) ^ 4 := by
    rw [show ((2 : ℂ) * π * I) ^ 2 / 2 = I ^ 2 * (2 * (π : ℂ) ^ 2) by ring, I_sq]; ring
  rw [show (Nat.factorial 2 : ℂ) = 2 by norm_num [Nat.factorial], hpref]
  field_simp [hpi, hmC]; ring

/-- Symmetric partial sum $-\frac{1}{2 \pi i} \sum_{1 \le |m| \le M} \frac{e^{2 \pi i m x}}{m}$. -/
noncomputable def lerchFourierSymmSum (M : ℕ) (x : ℝ) : ℂ := -(1 / (2 * (π : ℂ) * I)) *
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
      Complex.exp (2 * (π : ℂ) * I * (((m : ℝ) * x : ℝ) : ℂ)) / (m : ℂ)

/-- Definitional unfolding of `Bernoulli.lerchFourierSymmSum`. -/
theorem lerchFourierSymmSum_def (M : ℕ) (x : ℝ) :
    lerchFourierSymmSum M x =
      -(1 / (2 * (π : ℂ) * I)) *
        ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0,
          Complex.exp (2 * (π : ℂ) * I * (((m : ℝ) * x : ℝ) : ℂ)) / (m : ℂ) := rfl

/-- At $M = 0$, `Bernoulli.lerchFourierSymmSum` vanishes. -/
@[simp, grind =] theorem lerchFourierSymmSum_zero_left (x : ℝ) : lerchFourierSymmSum 0 x = 0 := by
  simp [lerchFourierSymmSum]

/-- Sine-series form $-\sum_{m = 1}^M \frac{\sin(2 \pi m x)}{\pi m}$ of `lerchFourierSymmSum`. -/
theorem lerchFourierSymmSum_eq_sin_sum (M : ℕ) (x : ℝ) :
    lerchFourierSymmSum M x =
      (((-(∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * x) / (π * (m : ℝ))) : ℝ)) : ℂ) := by
  induction M with
  | zero => simp [lerchFourierSymmSum]
  | succ M ih =>
    have hset : (Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).erase 0 =
        insert ((M + 1 : ℕ) : ℤ)
          (insert (-((M + 1 : ℕ) : ℤ)) ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((M + 1 : ℕ) : ℤ) ∉
        insert (-((M + 1 : ℕ) : ℤ)) ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega
    have hnot2 : -((M + 1 : ℕ) : ℤ) ∉ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hstep : lerchFourierSymmSum (M + 1) x = lerchFourierSymmSum M x +
        (-(1 / (2 * (π : ℂ) * I)) *
          (Complex.exp (2 * (π : ℂ) * I * (((M + 1 : ℕ) : ℝ) * x : ℝ)) / ((M + 1 : ℕ) : ℂ) +
            Complex.exp (2 * (π : ℂ) * I * ((-((M + 1 : ℕ) : ℝ)) * x : ℝ)) /
              (-((M + 1 : ℕ) : ℂ)))) := by
      rw [lerchFourierSymmSum, hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        lerchFourierSymmSum]; simp only [Int.cast_neg, Int.cast_natCast]; ring
    rw [hstep, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]
    set θ : ℝ := 2 * π * ((M + 1 : ℕ) : ℝ) * x
    have hexp_pos : Complex.exp (2 * (π : ℂ) * I * (((M + 1 : ℕ) : ℝ) * x : ℝ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
      rw [show 2 * (π : ℂ) * I * (((M + 1 : ℕ) : ℝ) * x : ℝ) = (θ : ℂ) * I by
        dsimp [θ]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp_neg : Complex.exp (2 * (π : ℂ) * I * ((-((M + 1 : ℕ) : ℝ)) * x : ℝ)) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
      rw [show 2 * (π : ℂ) * I * ((-((M + 1 : ℕ) : ℝ)) * x : ℝ) = -(θ : ℂ) * I by
        dsimp [θ]; push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hm_ne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnew : -(1 / (2 * (π : ℂ) * I)) *
        (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) / ((M + 1 : ℕ) : ℂ) +
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I) / (-((M + 1 : ℕ) : ℂ))) =
        -((Real.sin θ / (π * ((M + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast; field_simp [hm_ne, hpi_ne, I_ne_zero]; ring
    rw [hexp_pos, hexp_neg, hnew, ofReal_neg, ofReal_neg, ofReal_add]; dsimp [θ]; ring

/-- At every integer $z \in \mathbb{Z}$, the $M$-th symmetric partial sum vanishes. -/
@[simp, grind =] theorem lerchFourierSymmSum_intCast (M : ℕ) (z : ℤ) :
    lerchFourierSymmSum M (z : ℝ) = 0 := by
  rw [lerchFourierSymmSum_eq_sin_sum]
  have hzero : ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * (z : ℝ)) / (π * (m : ℝ)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [show 2 * π * (m : ℝ) * (z : ℝ) = ((2 * (m : ℤ) * z : ℤ) : ℝ) * π by push_cast; ring,
        Real.sin_int_mul_pi, zero_div]
  simp [hzero]

/-- Whenever $\{x\} = 0$, the $M$-th symmetric partial sum vanishes. -/
theorem lerchFourierSymmSum_of_fract_eq_zero (M : ℕ) {x : ℝ} (hx : Int.fract x = 0) :
    lerchFourierSymmSum M x = 0 := by
  rw [show x = (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x], lerchFourierSymmSum_intCast]

private lemma sin_mul_sum_two_cos (M : ℕ) (t : ℝ) :
    Real.sin (π * t) * (∑ m ∈ Finset.Icc 1 M, 2 * Real.cos (2 * π * (m : ℝ) * t)) =
      Real.sin ((2 * (M : ℝ) + 1) * π * t) - Real.sin (π * t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), mul_add, ih,
      show (2 * ((M + 1 : ℕ) : ℝ) + 1) * π * t = 2 * π * ((M + 1 : ℕ) : ℝ) * t + π * t by
        push_cast; ring,
      show (2 * (M : ℝ) + 1) * π * t = 2 * π * ((M + 1 : ℕ) : ℝ) * t - π * t by
        push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring

private lemma tendsto_lerchFourierSymmSum_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun M : ℕ ↦ lerchFourierSymmSum M y) Filter.atTop
      (nhds (bernoulliFun 1 y : ℂ)) := by
  rcases hy with ⟨hy0, hy1⟩
  have hsin_ne : ∀ t ∈ [[(1 / 2 : ℝ), y]], Real.sin (π * t) ≠ 0 := fun t ht ↦ by
    rw [Set.mem_uIcc] at ht
    have ht0 : 0 < t := by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ht1 : t < 1 := by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
      (by nlinarith [Real.pi_pos])).ne'
  let g : ℝ → ℝ := fun t ↦ (Real.sin (π * t))⁻¹
  let g' : ℝ → ℝ := fun t ↦ -(π * Real.cos (π * t)) / (Real.sin (π * t)) ^ 2
  have hg_cont : ContinuousOn g [[(1 / 2 : ℝ), y]] := ContinuousOn.inv₀ (by fun_prop) hsin_ne
  have hg'_cont : ContinuousOn g' [[(1 / 2 : ℝ), y]] :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      (fun t ht ↦ pow_ne_zero 2 (hsin_ne t ht))
  have hg_deriv : ∀ t ∈ Ioo (min (1 / 2 : ℝ) y) (max (1 / 2 : ℝ) y),
      HasDerivAt g (g' t) t := fun t ht ↦
    (((Real.hasDerivAt_sin (π * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul π)).inv
      (hsin_ne t (Ioo_subset_Icc_self ht))).congr_deriv (by dsimp [g']; ring)
  rcases isCompact_uIcc.exists_bound_of_continuousOn hg'_cont with ⟨K, hK⟩
  have hK_nn : 0 ≤ K := le_trans (norm_nonneg _) (hK (1 / 2) left_mem_uIcc)
  have hident : ∀ M : ℕ,
      -(∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * y) / (π * (m : ℝ))) =
        (y - 1 / 2) - ∫ t in (1 / 2 : ℝ)..y, g t * Real.sin ((2 * (M : ℝ) + 1) * π * t) := by
    intro M
    have hterm_int : ∀ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * y) / (π * (m : ℝ)) =
          ∫ t in (1 / 2 : ℝ)..y, 2 * Real.cos (2 * π * (m : ℝ) * t) := fun m hm ↦ by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (2 * π * (m : ℝ) * s) / (π * (m : ℝ)))
          (2 * Real.cos (2 * π * (m : ℝ) * t)) t := fun t ↦
        (((Real.hasDerivAt_sin _).comp t
          (by simpa using (hasDerivAt_id' t).const_mul (2 * π * (m : ℝ)))).div_const
          (π * (m : ℝ))).congr_deriv (by have hpi := Real.pi_ne_zero; field_simp [hpi, hm_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        show 2 * π * (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) * π by ring,
        Real.sin_nat_mul_pi, zero_div, sub_zero]
    rw [Finset.sum_congr rfl hterm_int, ← intervalIntegral.integral_finsetSum
      (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcongr : ∫ t in (1 / 2 : ℝ)..y, (∑ m ∈ Finset.Icc 1 M, 2 * Real.cos (2 * π * (m : ℝ) * t))
        = ∫ t in (1 / 2 : ℝ)..y, (-1 + g t * Real.sin ((2 * (M : ℝ) + 1) * π * t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hne := hsin_ne t ht; apply mul_left_cancel₀ hne
      dsimp [g]; rw [sin_mul_sum_two_cos M t, mul_add, mul_neg, mul_one, ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul]; ring
    have hint_g : IntervalIntegrable (fun t ↦ g t * Real.sin ((2 * (M : ℝ) + 1) * π * t))
        volume (1 / 2 : ℝ) y :=
      (hg_cont.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_g,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hrem_tendsto : Filter.Tendsto
      (fun M : ℕ ↦ ∫ t in (1 / 2 : ℝ)..y, g t * Real.sin ((2 * (M : ℝ) + 1) * π * t))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm
      (a := fun M : ℕ ↦ (‖g y‖ + ‖g (1 / 2)‖ + K * |y - 1 / 2|) / ((2 * (M : ℝ) + 1) * π))
      (fun M ↦ ?_) ?_
    · set ω : ℝ := (2 * (M : ℝ) + 1) * π
      have hω_pos : 0 < ω := by dsimp [ω]; positivity
      let v : ℝ → ℝ := fun t ↦ -Real.cos (ω * t) / ω
      have hv_deriv : ∀ t ∈ Ioo (min (1 / 2 : ℝ) y) (max (1 / 2 : ℝ) y),
          HasDerivAt v (Real.sin (ω * t)) t := fun t _ ↦
        (((Real.hasDerivAt_cos (ω * t)).comp t
          (by simpa using (hasDerivAt_id' t).const_mul ω)).neg.div_const ω).congr_deriv
          (by field_simp [hω_pos.ne'])
      rw [integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hg_cont
        (Continuous.continuousOn (by dsimp [v]; fun_prop)) hg_deriv hv_deriv
        hg'_cont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hv_bound : ∀ t : ℝ, ‖v t‖ ≤ 1 / ω := fun t ↦ by
        rw [Real.norm_eq_abs]; dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hω_pos]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one (ω * t)) hω_pos.le
      have hpt : ∀ t ∈ uIoc (1 / 2 : ℝ) y, ‖g' t * v t‖ ≤ K * (1 / ω) := fun t ht ↦ by
        rw [norm_mul]
        exact mul_le_mul (hK t (Ioc_subset_Icc_self ht)) (hv_bound t) (norm_nonneg _) hK_nn
      have hint_bound : ‖∫ t in (1 / 2 : ℝ)..y, g' t * v t‖ ≤ K * |y - 1 / 2| * (1 / ω) :=
        (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by ring)
      calc ‖g y * v y - g (1 / 2) * v (1 / 2) - ∫ t in (1 / 2 : ℝ)..y, g' t * v t‖
        _ ≤ (‖g y * v y‖ + ‖g (1 / 2) * v (1 / 2)‖) + K * |y - 1 / 2| * (1 / ω) :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hint_bound)
        _ ≤ (‖g y‖ * (1 / ω) + ‖g (1 / 2)‖ * (1 / ω)) + K * |y - 1 / 2| * (1 / ω) := by
            rw [norm_mul, norm_mul]; gcongr; exacts [hv_bound y, hv_bound (1 / 2)]
        _ = (‖g y‖ + ‖g (1 / 2)‖ + K * |y - 1 / 2|) / ω := by ring
    · exact tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const Real.pi_pos
        (tendsto_atTop_add_const_right _ 1
          (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)))
  have hreal : Filter.Tendsto
      (fun M : ℕ ↦ -(∑ m ∈ Finset.Icc 1 M, Real.sin (2 * π * (m : ℝ) * y) / (π * (m : ℝ))))
      Filter.atTop (nhds (bernoulliFun 1 y)) := by
    simp_rw [hident, bernoulliFun_one]; simpa using tendsto_const_nhds.sub hrem_tendsto
  exact ((Complex.continuous_ofReal.tendsto _).comp hreal).congr
    fun M ↦ (lerchFourierSymmSum_eq_sin_sum M y).symm

/-- For $\{x\} \ne 0$, `Bernoulli.lerchFourierSymmSum` converges to $B_1(\{x\}) = \{x\} - 1 / 2$. -/
theorem tendsto_lerchFourierSymmSum_of_fract_ne_zero {x : ℝ} (hx : Int.fract x ≠ 0) :
    Filter.Tendsto (fun M : ℕ ↦ lerchFourierSymmSum M x) Filter.atTop
      (nhds (bernoulliFun 1 (Int.fract x) : ℂ)) := by
  have hper : ∀ M : ℕ, lerchFourierSymmSum M x = lerchFourierSymmSum M (Int.fract x) := fun M ↦ by
    rw [lerchFourierSymmSum_eq_sin_sum, lerchFourierSymmSum_eq_sin_sum]
    congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← Int.fract_add_floor x]
    rw [show 2 * π * (m : ℝ) * (Int.fract x + (⌊x⌋ : ℝ)) =
      2 * π * (m : ℝ) * Int.fract x + ((m : ℤ) * ⌊x⌋ : ℤ) * (2 * π) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  simp_rw [hper]
  exact tendsto_lerchFourierSymmSum_of_mem_Ioo
    ⟨lt_of_le_of_ne (Int.fract_nonneg x) hx.symm, Int.fract_lt_one x⟩

/-- Pointwise convergence of `Bernoulli.lerchFourierSymmSum` to `Real.periodicBernoulli 1 x`. -/
theorem tendsto_lerchFourierSymmSum (x : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ lerchFourierSymmSum M x) Filter.atTop
      (nhds (Real.periodicBernoulli 1 x : ℂ)) := by
  by_cases hx : Int.fract x = 0
  · simp_rw [lerchFourierSymmSum_of_fract_eq_zero _ hx]
    rw [Real.periodicBernoulli_one_of_fract_eq_zero hx, ofReal_zero]
    exact tendsto_const_nhds
  · rw [Real.periodicBernoulli_of_fract_ne_zero 1 hx]
    exact tendsto_lerchFourierSymmSum_of_fract_ne_zero hx

end Bernoulli
