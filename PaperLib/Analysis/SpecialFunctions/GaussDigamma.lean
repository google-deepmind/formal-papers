module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Gauss's Digamma Theorem, Log-Sine Fourier Series, and Hyperbolic Laplace Integrals

This module develops four classical pillars around the digamma function, finite trigonometric sums,
and hyperbolic Laplace integrals:

1. **Boundary Abel theorem for $-\mathrm{Log}(1 - e^{i\theta})$ on $(0, 2\pi)$**: uniform
   summation-by-parts tail bounds on the unit circle, exact identification of
   $-\mathrm{Log}(1 - e^{i\theta}) = -\log(2\sin(\theta/2)) + i(\pi - \theta)/2$, and pointwise
   convergence of the Fourier cosine series of $-\log(2\sin(\theta/2))$ and Fourier sine series of
   $(\pi - \theta)/2$.
2. **Discrete root-of-unity trigonometric sums and orthogonality**: finite sums of complex
   exponentials, cosines, and sines at rational multiples of $2\pi$, discrete cosine orthogonality
   on $\{0, \dots, n - 1\}$, and the closed form of $\sum_{l=1}^{n-1} \sin(\pi r l / n)$.
3. **Gauss's digamma theorem, Euler's finite sine product, and Malmsten's log-Gamma formula**:
   real reflection and duplication formulas for `Real.digamma`, Euler's product
   $\prod_{\nu=1}^{n-1} 2\sin(\pi\nu/n) = n$, Gauss's evaluation of $\psi(l/n)$ ($1 \le l < n$) in
   both $\log(2\sin(\pi\nu/n))$ and $\log(\sin(\pi\nu/n))$ forms, and Malmsten's cosine log-Gamma
   sum.
4. **Hyperbolic sine and cosine ratio Laplace integrals**: integrability and closed-form evaluation
   of $\int_0^\infty e^{-\alpha x} \sinh(\mu x)/\sinh(m x)\,dx$ (Gradshteyn--Ryzhik 3.541.2) and
   $\int_0^\infty e^{-\alpha x} \cosh(\beta x)/\cosh(b x)\,dx$ on $\mathrm{Re}(b) > 0$,
   $\mathrm{Re}(\alpha + b \mp \beta) > 0$, with real specializations and boundary
   non-integrability.

## Main declarations

* `Complex.one_sub_exp_mul_I_eq`, `Complex.neg_log_one_sub_exp_mul_I`,
  `Complex.norm_neg_log_one_sub_exp_mul_I_sub_sum_le`, `Complex.tendsto_sum_exp_mul_I_div_succ`,
  `Real.tendsto_sum_cos_div_succ`, `Real.tendsto_sum_sin_div_succ`.
* `Complex.sum_exp_two_pi_mul_I_div_eq_ite`, `Real.sum_cos_two_pi_mul_div_eq_ite`,
  `Real.sum_sin_two_pi_mul_div_eq_zero`, `Real.sum_cos_mul_cos_two_pi_int_div`,
  `Real.sum_cos_mul_cos_two_pi_div`, `Real.sum_sin_pi_mul_div_eq`.
* `Real.digamma_one_sub`, `Real.digamma_two_mul`, `Real.sum_log_two_mul_sin_pi_div`,
  `Real.prod_two_mul_sin_pi_div`, `Real.digamma_nat_div_eq_log_two_sin`,
  `Real.digamma_rat_eq_gauss`, `Real.sum_cos_two_pi_mul_log_Gamma_div`.
* `Complex.integrableOn_exp_neg_mul_sinh_div_sinh`, `Complex.integral_exp_neg_mul_sinh_div_sinh`,
  `Complex.integrableOn_exp_neg_mul_cosh_div_cosh`, `Complex.integral_exp_neg_mul_cosh_div_cosh`,
  `Real.integrableOn_exp_neg_mul_sinh_div_sinh`, `Real.integral_exp_neg_mul_sinh_div_sinh`,
  `Real.integrableOn_exp_neg_mul_cosh_div_cosh`, `Real.integral_exp_neg_mul_cosh_div_cosh`,
  `Real.not_integrableOn_exp_neg_mul_cosh_div_cosh_of_add_le_zero`,
  `Real.not_integrableOn_exp_neg_mul_cosh_div_cosh_of_sub_le_zero`.

## References

* Iaroslav V. Blagouchine, *On a generalization of Watson's trigonometric sum (on Dowker's sum
  of order one half)*, arXiv:2407.19223 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

private lemma tendsto_finset_sum_aux {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {l : Filter α} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Boundary Abel theorem and Fourier series of $-\log(2\sin(\theta/2))$ -/

section LogSineFourier

private lemma sum_Ico_smul_sub_eq {a : ℕ → ℝ} {S : ℕ → ℂ} (M m : ℕ) :
    ∑ k ∈ Finset.Ico M (M + m + 1), a k • (S (k + 1) - S k) =
      a (M + m) • S (M + m + 1) - a M • S M +
        ∑ k ∈ Finset.Ico M (M + m), (a k - a (k + 1)) • S (k + 1) := by
  induction m with
  | zero => simp [smul_sub]
  | succ m ih =>
    rw [show M + (m + 1) + 1 = (M + m + 1) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : M ≤ M + m + 1), ih,
      show M + (m + 1) = (M + m) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right M m)]
    simp only [smul_sub, sub_smul]; abel

private lemma sum_Ico_diff_eq (a : ℕ → ℝ) (M m : ℕ) :
    ∑ k ∈ Finset.Ico M (M + m), (a k - a (k + 1)) = a M - a (M + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show M + (m + 1) = (M + m) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right M m), ih]
    ring

private lemma norm_sum_Ico_smul_sub_le {a : ℕ → ℝ} {S : ℕ → ℂ} {B : ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_anti : Antitone a) (hB : 0 ≤ B)
    (hS : ∀ n, ‖S n‖ ≤ B) {M N : ℕ} (hMN : M ≤ N) :
    ‖∑ k ∈ Finset.Ico M N, a k • (S (k + 1) - S k)‖ ≤ 2 * a M * B := by
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (ha_nonneg M)) hB
  · obtain ⟨m, rfl⟩ : ∃ m, N = M + m + 1 := ⟨N - M - 1, by omega⟩
    rw [sum_Ico_smul_sub_eq]
    have hdiff (k : ℕ) : 0 ≤ a k - a (k + 1) := sub_nonneg.mpr (ha_anti (Nat.le_succ k))
    have h1 : ‖a (M + m) • S (M + m + 1) - a M • S M‖ ≤ a (M + m) * B + a M * B := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha_nonneg _),
        Real.norm_of_nonneg (ha_nonneg _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hS _) (ha_nonneg _))
        (mul_le_mul_of_nonneg_left (hS _) (ha_nonneg _))
    have h2 : ‖∑ k ∈ Finset.Ico M (M + m), (a k - a (k + 1)) • S (k + 1)‖ ≤
        (a M - a (M + m)) * B := by
      refine (norm_sum_le _ _).trans ?_
      rw [← sum_Ico_diff_eq a M m, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hdiff k)]
      exact mul_le_mul_of_nonneg_left (hS _) (hdiff k)
    linarith [norm_add_le (a (M + m) • S (M + m + 1) - a M • S M)
      (∑ k ∈ Finset.Ico M (M + m), (a k - a (k + 1)) • S (k + 1))]

namespace Complex

/-- Polar-trigonometric factorization $1 - e^{i\theta} = 2\sin(\theta/2)\,e^{i(\theta - \pi)/2}$
for every real angle $\theta$. -/
theorem one_sub_exp_mul_I_eq (θ : ℝ) :
    1 - exp ((θ : ℂ) * I) =
      (2 * Real.sin (θ / 2) : ℂ) * exp ((((θ - π) / 2 : ℝ) : ℂ) * I) := by
  rw [show (2 * Real.sin (θ / 2) : ℂ) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) by push_cast; rfl]
  have hcos : Real.cos ((θ - π) / 2) = Real.sin (θ / 2) := by
    rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
  have hsin : Real.sin ((θ - π) / 2) = -Real.cos (θ / 2) := by
    rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  apply Complex.ext
  · simp only [sub_re, one_re, exp_ofReal_mul_I_re, mul_re, ofReal_re, ofReal_im,
      exp_ofReal_mul_I_im]
    rw [hcos, hhalf]; ring
  · simp only [sub_im, one_im, exp_ofReal_mul_I_im, zero_sub, mul_im, ofReal_re, ofReal_im,
      exp_ofReal_mul_I_re]
    rw [hsin, h2]; ring

private lemma sin_half_pos_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma one_sub_exp_mul_I_mem_slitPlane {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) :
    1 - exp ((θ : ℂ) * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  simp only [sub_re, one_re, exp_ofReal_mul_I_re]
  have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hhalf]
  exact mul_pos zero_lt_two (sq_pos_of_pos (sin_half_pos_of_Ioo h0 h2pi))

/-- Principal complex logarithm of $1 - e^{i\theta}$ for $0 < \theta < 2\pi$:
$-\mathrm{Log}(1 - e^{i\theta}) = -\log(2\sin(\theta/2)) + i(\pi - \theta)/2$. -/
theorem neg_log_one_sub_exp_mul_I {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) :
    -log (1 - exp ((θ : ℂ) * I)) =
      (-Real.log (2 * Real.sin (θ / 2)) : ℂ) + (((π - θ) / 2 : ℝ) : ℂ) * I := by
  have hpos : 0 < 2 * Real.sin (θ / 2) := mul_pos zero_lt_two (sin_half_pos_of_Ioo h0 h2pi)
  rw [one_sub_exp_mul_I_eq θ,
    show (2 * Real.sin (θ / 2) : ℂ) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) by push_cast; rfl,
    log_ofReal_mul hpos (exp_ne_zero _),
    log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  push_cast; ring

private lemma norm_sum_range_exp_mul_I_le {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, exp ((θ : ℂ) * I) ^ (j + 1)‖ ≤ (Real.sin (θ / 2))⁻¹ := by
  set ζ : ℂ := exp ((θ : ℂ) * I)
  have hsin : 0 < Real.sin (θ / 2) := sin_half_pos_of_Ioo h0 h2pi
  have hnorm1 : ‖1 - ζ‖ = 2 * Real.sin (θ / 2) := by
    rw [one_sub_exp_mul_I_eq θ,
      show (2 * Real.sin (θ / 2) : ℂ) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_exp_ofReal_mul_I, mul_one]
  have hζ1 : ζ ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hnorm1; linarith
  have hsum : ∑ j ∈ Finset.range n, ζ ^ (j + 1) = ζ * (ζ ^ n - 1) / (ζ - 1) := by
    simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hζ1, mul_div_assoc]
  rw [hsum, norm_div, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_sub_rev ζ 1, hnorm1]
  have hnum : ‖ζ ^ n - 1‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    rw [norm_pow, norm_exp_ofReal_mul_I, one_pow, norm_one]; norm_num
  calc ‖ζ ^ n - 1‖ / (2 * Real.sin (θ / 2))
      ≤ 2 / (2 * Real.sin (θ / 2)) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.sin (θ / 2))⁻¹ := by field_simp [hsin.ne']

private lemma norm_neg_log_one_sub_mul_exp_sub_sum_le {θ r : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ‖-log (1 - (r : ℂ) * exp ((θ : ℂ) * I)) -
        ∑ k ∈ Finset.range M, ((r : ℂ) * exp ((θ : ℂ) * I)) ^ (k + 1) / ((k : ℂ) + 1)‖ ≤
      2 / (Real.sin (θ / 2) * ((M : ℝ) + 1)) := by
  set ζ : ℂ := exp ((θ : ℂ) * I)
  set z : ℂ := (r : ℂ) * ζ
  have hsin : 0 < Real.sin (θ / 2) := sin_half_pos_of_Ioo h0 h2pi
  let a : ℕ → ℝ := fun k ↦ r ^ (k + 1) / ((k : ℝ) + 1)
  let S : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range n, ζ ^ (j + 1)
  have ha_nonneg (k : ℕ) : 0 ≤ a k := div_nonneg (pow_nonneg hr0 _) (by positivity)
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [a]
    rw [pow_succ]
    refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hr0 _) hr1.le)
      (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (pow_nonneg hr0 _) (by positivity)
      (by push_cast; linarith)
  have hIco {N : ℕ} (hMN : M ≤ N) :
      ‖∑ k ∈ Finset.range N, z ^ (k + 1) / ((k : ℂ) + 1) -
          ∑ k ∈ Finset.range M, z ^ (k + 1) / ((k : ℂ) + 1)‖ ≤
        2 / (Real.sin (θ / 2) * ((M : ℝ) + 1)) := by
    rw [← Finset.sum_Ico_eq_sub _ hMN]
    have hterm (k : ℕ) : z ^ (k + 1) / ((k : ℂ) + 1) = a k • (S (k + 1) - S k) := by
      have hS_sub : S (k + 1) - S k = ζ ^ (k + 1) := by
        simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
      rw [hS_sub, Complex.real_smul]; dsimp only [z, a]; rw [mul_pow]; push_cast; ring
    simp_rw [hterm]
    have haM : a M ≤ 1 / ((M : ℝ) + 1) :=
      div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1.le) (by positivity)
    calc ‖∑ k ∈ Finset.Ico M N, a k • (S (k + 1) - S k)‖
        ≤ 2 * a M * (Real.sin (θ / 2))⁻¹ :=
          norm_sum_Ico_smul_sub_le ha_nonneg ha_anti (inv_nonneg.mpr hsin.le)
            (norm_sum_range_exp_mul_I_le h0 h2pi) hMN
      _ ≤ 2 * (1 / ((M : ℝ) + 1)) * (Real.sin (θ / 2))⁻¹ := by gcongr
      _ = 2 / (Real.sin (θ / 2) * ((M : ℝ) + 1)) := by field_simp [hsin.ne']
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr0, norm_exp_ofReal_mul_I, mul_one]; exact hr1
  exact le_of_tendsto (((hasSum_taylorSeries_neg_log' hz).tendsto_sum_nat.sub_const _).norm)
    (eventually_atTop.mpr ⟨M, fun _ hMN ↦ hIco hMN⟩)

/-- Quantitative partial-sum error bound for the boundary logarithmic series on the unit circle:
for $0 < \theta < 2\pi$ and every $M \in \mathbb{N}$,
$\bigl|-\mathrm{Log}(1 - e^{i\theta}) - \sum_{k=0}^{M-1} e^{i(k+1)\theta}/(k+1)\bigr|
  \le 2 / (\sin(\theta/2)(M + 1))$. -/
theorem norm_neg_log_one_sub_exp_mul_I_sub_sum_le {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π)
    (M : ℕ) :
    ‖-log (1 - exp ((θ : ℂ) * I)) -
        ∑ k ∈ Finset.range M, exp ((((k + 1 : ℝ) * θ : ℝ) : ℂ) * I) / ((k : ℂ) + 1)‖ ≤
      2 / (Real.sin (θ / 2) * ((M : ℝ) + 1)) := by
  set ζ : ℂ := exp ((θ : ℂ) * I)
  have hpow (k : ℕ) : exp ((((k + 1 : ℝ) * θ : ℝ) : ℂ) * I) = ζ ^ (k + 1) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  let r : ℕ → ℝ := fun j ↦ 1 - ((j : ℝ) + 2)⁻¹
  have hr0 (j : ℕ) : 0 ≤ r j := by
    have : ((j : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    dsimp only [r]; linarith
  have hr1 (j : ℕ) : r j < 1 := by
    have : 0 < ((j : ℝ) + 2)⁻¹ := by positivity
    dsimp only [r]; linarith
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).congr
        fun _ ↦ rfl
    simpa only [r, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hrc : Tendsto (fun j : ℕ ↦ (r j : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    (continuous_ofReal.continuousAt.tendsto.comp hr_tend).congr fun _ ↦ rfl
  have hlog_tend : Tendsto (fun j : ℕ ↦ -log (1 - (r j : ℂ) * ζ)) atTop (𝓝 (-log (1 - ζ))) := by
    have harg : Tendsto (fun j : ℕ ↦ 1 - (r j : ℂ) * ζ) atTop (𝓝 (1 - ζ)) := by
      simpa only [one_mul] using (tendsto_const_nhds (x := (1 : ℂ))).sub (hrc.mul_const ζ)
    exact (((continuousAt_clog (one_sub_exp_mul_I_mem_slitPlane h0 h2pi)).tendsto.comp
      harg).neg).congr fun _ ↦ rfl
  have hsum_tend : Tendsto
      (fun j : ℕ ↦ ∑ k ∈ Finset.range M, ((r j : ℂ) * ζ) ^ (k + 1) / ((k : ℂ) + 1)) atTop
      (𝓝 (∑ k ∈ Finset.range M, ζ ^ (k + 1) / ((k : ℂ) + 1))) := by
    refine tendsto_finset_sum_aux _ fun k _ ↦ ?_
    simpa only [one_mul] using (((hrc.mul_const ζ).pow (k + 1)).div_const ((k : ℂ) + 1))
  exact le_of_tendsto (hlog_tend.sub hsum_tend).norm
    (Eventually.of_forall fun j ↦
      norm_neg_log_one_sub_mul_exp_sub_sum_le h0 h2pi (hr0 j) (hr1 j) M)

/-- Pointwise convergence of the logarithmic series on the punctured unit circle: for
$0 < \theta < 2\pi$, $\sum_{k=0}^{M-1} e^{i(k+1)\theta}/(k+1) \to -\mathrm{Log}(1 - e^{i\theta})$
as $M \to \infty$. -/
theorem tendsto_sum_exp_mul_I_div_succ {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M,
        exp ((((k + 1 : ℝ) * θ : ℝ) : ℂ) * I) / ((k : ℂ) + 1))
      atTop (𝓝 (-log (1 - exp ((θ : ℂ) * I)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsin : 0 < Real.sin (θ / 2) := sin_half_pos_of_Ioo h0 h2pi
  have hmaj : Tendsto (fun M : ℕ ↦ 2 / (Real.sin (θ / 2) * ((M : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ Real.sin (θ / 2) * ((M : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hsin
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hinv : Tendsto (fun M : ℕ ↦ (Real.sin (θ / 2) * ((M : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp h1).congr fun _ ↦ rfl
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hmaj
  rw [norm_sub_rev]
  exact norm_neg_log_one_sub_exp_mul_I_sub_sum_le h0 h2pi M

end Complex

namespace Real

/-- Fourier cosine series of $-\log(2\sin(\theta/2))$: for $0 < \theta < 2\pi$,
$\sum_{k=0}^{M-1} \cos((k+1)\theta)/(k+1) \to -\log(2\sin(\theta/2))$ as $M \to \infty$. -/
theorem tendsto_sum_cos_div_succ {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, cos ((k + 1 : ℝ) * θ) / ((k : ℝ) + 1))
      atTop (𝓝 (-log (2 * sin (θ / 2)))) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (Complex.tendsto_sum_exp_mul_I_div_succ h0 h2pi)
  rw [Function.comp_def, Complex.neg_log_one_sub_exp_mul_I h0 h2pi] at hc
  convert hc using 1
  · ext M
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  · simp

/-- Fourier sine series of $(\pi - \theta)/2$: for $0 < \theta < 2\pi$,
$\sum_{k=0}^{M-1} \sin((k+1)\theta)/(k+1) \to (\pi - \theta)/2$ as $M \to \infty$. -/
theorem tendsto_sum_sin_div_succ {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, sin ((k + 1 : ℝ) * θ) / ((k : ℝ) + 1))
      atTop (𝓝 ((π - θ) / 2)) := by
  have hc := Complex.continuous_im.continuousAt.tendsto.comp
    (Complex.tendsto_sum_exp_mul_I_div_succ h0 h2pi)
  rw [Function.comp_def, Complex.neg_log_one_sub_exp_mul_I h0 h2pi] at hc
  convert hc using 1
  · ext M
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]
  · simp

end Real

end LogSineFourier

/-! ### Part 2: Discrete cosine/sine orthogonality and finite trigonometric sums -/

namespace Complex

/-- Orthogonality of $n$-th roots of unity: for $n > 0$ and $m \in \mathbb{Z}$,
$\sum_{l=0}^{n-1} e^{2\pi i m l / n}$ equals $n$ if $n \mid m$ and $0$ otherwise. -/
theorem sum_exp_two_pi_mul_I_div_eq_ite {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ l ∈ Finset.range n, exp (2 * π * I * (m : ℂ) * (l : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set ζ : ℂ := exp (2 * π * I * (m : ℂ) / (n : ℂ))
  have hterm (l : ℕ) : exp (2 * π * I * (m : ℂ) * (l : ℂ) / (n : ℂ)) = ζ ^ l := by
    rw [← exp_natCast_mul]; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := exp_eq_one_iff.mpr ⟨q, by push_cast; field_simp [hnc]⟩
    simp [hζ1]
  · have hζ1 : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := exp_eq_one_iff.mp h1
      have hmul : (m : ℂ) = (n : ℂ) * (q : ℂ) := by
        apply mul_left_cancel₀ two_pi_I_ne_zero
        linear_combination (div_eq_iff hnc).mp hq
      exact hdvd ⟨q, by exact_mod_cast hmul⟩
    have hζn : ζ ^ n = 1 := by
      rw [← exp_natCast_mul, exp_eq_one_iff]; exact ⟨m, by field_simp [hnc]⟩
    rw [geom_sum_eq hζ1, hζn, sub_self, zero_div]

end Complex

namespace Real

/-- Finite cosine sum over residue classes modulo $n$: for $n > 0$ and $m \in \mathbb{Z}$,
$\sum_{l=0}^{n-1} \cos(2\pi m l / n)$ equals $n$ if $n \mid m$ and $0$ otherwise. -/
theorem sum_cos_two_pi_mul_div_eq_ite {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ l ∈ Finset.range n, cos (2 * π * (m : ℝ) * (l : ℝ) / (n : ℝ)) =
      if (n : ℤ) ∣ m then (n : ℝ) else 0 := by
  have h := congr_arg Complex.re (Complex.sum_exp_two_pi_mul_I_div_eq_ite hn m)
  rw [Complex.re_sum] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (2 * π * Complex.I * (m : ℂ) * (l : ℂ) / (n : ℂ)) =
        (((2 * π * (m : ℝ) * (l : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  · split_ifs <;> simp

/-- Finite sine sum over a full period modulo $n$: for every $n \in \mathbb{N}$ and
$m \in \mathbb{Z}$, $\sum_{l=0}^{n-1} \sin(2\pi m l / n) = 0$. -/
theorem sum_sin_two_pi_mul_div_eq_zero (n : ℕ) (m : ℤ) :
    ∑ l ∈ Finset.range n, sin (2 * π * (m : ℝ) * (l : ℝ) / (n : ℝ)) = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h := congr_arg Complex.im (Complex.sum_exp_two_pi_mul_I_div_eq_ite hn m)
    rw [Complex.im_sum] at h
    convert h using 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show (2 * π * Complex.I * (m : ℂ) * (l : ℂ) / (n : ℂ)) =
          (((2 * π * (m : ℝ) * (l : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    · split_ifs <;> simp

/-- Discrete cosine product sum for general integer frequencies $a, b \in \mathbb{Z}$ and
$n > 0$. -/
theorem sum_cos_mul_cos_two_pi_int_div {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    ∑ ν ∈ Finset.range n,
        cos (2 * π * (ν : ℝ) * (a : ℝ) / (n : ℝ)) * cos (2 * π * (ν : ℝ) * (b : ℝ) / (n : ℝ)) =
      (n : ℝ) / 2 *
        ((if (n : ℤ) ∣ a - b then 1 else 0) + (if (n : ℤ) ∣ a + b then 1 else 0)) := by
  have hprod (ν : ℕ) :
      cos (2 * π * (ν : ℝ) * (a : ℝ) / (n : ℝ)) * cos (2 * π * (ν : ℝ) * (b : ℝ) / (n : ℝ)) =
        (cos (2 * π * ((a - b : ℤ) : ℝ) * (ν : ℝ) / (n : ℝ)) +
          cos (2 * π * ((a + b : ℤ) : ℝ) * (ν : ℝ) / (n : ℝ))) / 2 := by
    have h1 : 2 * π * ((a - b : ℤ) : ℝ) * (ν : ℝ) / (n : ℝ) =
        2 * π * (ν : ℝ) * (a : ℝ) / (n : ℝ) - 2 * π * (ν : ℝ) * (b : ℝ) / (n : ℝ) := by
      push_cast; ring
    have h2 : 2 * π * ((a + b : ℤ) : ℝ) * (ν : ℝ) / (n : ℝ) =
        2 * π * (ν : ℝ) * (a : ℝ) / (n : ℝ) + 2 * π * (ν : ℝ) * (b : ℝ) / (n : ℝ) := by
      push_cast; ring
    rw [h1, h2, cos_sub, cos_add]; ring
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_add_distrib, sum_cos_two_pi_mul_div_eq_ite hn]
  split_ifs <;> ring

/-- Discrete cosine orthogonality on $\{1, \dots, n - 1\}$: for $1 \le k < n$ and $1 \le l < n$,
$\sum_{\nu=0}^{n-1} \cos(2\pi\nu k/n)\cos(2\pi\nu l/n)
  = \frac{n}{2}(\delta_{k,l} + \delta_{k,n-l})$. -/
theorem sum_cos_mul_cos_two_pi_div {n k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hl1 : 1 ≤ l)
    (hln : l < n) :
    ∑ ν ∈ Finset.range n,
        cos (2 * π * (ν : ℝ) * (k : ℝ) / (n : ℝ)) * cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) =
      (n : ℝ) / 2 * ((if k = l then 1 else 0) + (if k = n - l then 1 else 0)) := by
  have hn : 0 < n := by omega
  have h := sum_cos_mul_cos_two_pi_int_div hn (k : ℤ) (l : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h]
  have hdvd_sub : ((n : ℤ) ∣ (k : ℤ) - (l : ℤ)) ↔ k = l := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hkl ↦ by subst hkl; simp⟩
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (k : ℤ) - (l : ℤ) ≤ -(n : ℤ) := by nlinarith
        omega
      · have : (n : ℤ) ≤ (k : ℤ) - (l : ℤ) := by nlinarith
        omega
    subst hq0; omega
  have hdvd_add : ((n : ℤ) ∣ (k : ℤ) + (l : ℤ)) ↔ k = n - l := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hkl ↦ ⟨1, by omega⟩⟩
    have hq1 : q = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hle | hge
      · have : (k : ℤ) + (l : ℤ) ≤ 0 := by nlinarith
        omega
      · have : 2 * (n : ℤ) ≤ (k : ℤ) + (l : ℤ) := by nlinarith
        omega
    subst hq1; omega
  simp only [hdvd_sub, hdvd_add]

/-- Closed form of $\sum_{l=1}^{n-1} \sin(\pi r l / n)$ for $n > 0$ and $r \in \mathbb{N}$:
it equals $\cot(\pi r / (2n))$ when $r$ is odd and $0$ when $r$ is even. -/
theorem sum_sin_pi_mul_div_eq {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∑ l ∈ Finset.Icc 1 (n - 1), sin (π * (r : ℝ) * (l : ℝ) / (n : ℝ)) =
      if Odd r then cot (π * (r : ℝ) / (2 * (n : ℝ))) else 0 := by
  have hrange : ∑ l ∈ Finset.Icc 1 (n - 1), sin (π * (r : ℝ) * (l : ℝ) / (n : ℝ)) =
      ∑ l ∈ Finset.range n, sin (π * (r : ℝ) * (l : ℝ) / (n : ℝ)) := by
    have heq : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn)]; simp
  rw [hrange]
  split_ifs with hodd
  · set α : ℝ := π * (r : ℝ) / (2 * (n : ℝ))
    set ζ : ℂ := Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)
    have hζ_re : ζ.re = 1 - 2 * sin α ^ 2 := by
      rw [Complex.exp_ofReal_mul_I_re, cos_two_mul, cos_sq']; ring
    have hζ_im : ζ.im = 2 * sin α * cos α := by
      rw [Complex.exp_ofReal_mul_I_im, sin_two_mul]
    have hζn : ζ ^ n = -1 := by
      obtain ⟨m, rfl⟩ := hodd
      rw [← Complex.exp_natCast_mul]
      have hexp : (n : ℂ) * (((2 * α : ℝ) : ℂ) * Complex.I) =
          π * Complex.I + (m : ℂ) * (2 * π * Complex.I) := by
        dsimp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
      rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_eq_one_iff.mpr ⟨m, by push_cast; rfl⟩, mul_one]
    have hζ1 : ζ ≠ 1 := fun h ↦ by rw [h, one_pow] at hζn; norm_num at hζn
    have hsinα : sin α ≠ 0 := fun hs0 ↦ hζ1 <| Complex.ext
      (by rw [hζ_re, hs0]; norm_num) (by rw [hζ_im, hs0]; norm_num)
    have hgeom : ∑ l ∈ Finset.range n, ζ ^ l = 1 + Complex.I * (cot α : ℂ) := by
      rw [geom_sum_eq hζ1, hζn, div_eq_iff (sub_ne_zero.mpr hζ1), cot_eq_cos_div_sin]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.one_re, Complex.one_im,
          Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hζ_re, hζ_im]
        have hsq := sin_sq_add_cos_sq α
        field_simp [hsinα]; linear_combination 2 * sin α * hsq
      · simp only [Complex.sub_re, Complex.sub_im, Complex.neg_im, Complex.one_re, Complex.one_im,
          Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hζ_re, hζ_im]
        field_simp [hsinα]; ring
    have him := congr_arg Complex.im hgeom
    rw [Complex.im_sum] at him
    convert him using 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_natCast_mul,
        show (l : ℂ) * (((2 * α : ℝ) : ℂ) * Complex.I) =
          (((π * (r : ℝ) * (l : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by
          dsimp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne'],
        Complex.exp_ofReal_mul_I_im]
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add]
  · rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, rfl⟩ := hodd
    convert sum_sin_two_pi_mul_div_eq_zero n (m : ℤ) using 2 with l
    congr 1; push_cast; ring

end Real

/-! ### Part 3: Gauss's digamma theorem, Euler's sine product, and Malmsten's formula -/

namespace Real

private lemma ofReal_cot (x : ℝ) : (cot x : ℂ) = Complex.cot (x : ℂ) := by
  simp [cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin]

/-- Euler's reflection formula for `Real.digamma`: for $x \notin \mathbb{Z}$,
$\psi(1 - x) = \psi(x) + \pi \cot(\pi x)$. -/
theorem digamma_one_sub {x : ℝ} (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    digamma (1 - x) = digamma x + π * cot (π * x) := by
  apply Complex.ofReal_injective
  have hxc : ∀ n : ℤ, (x : ℂ) ≠ (n : ℂ) := fun n hn ↦ hx n (by exact_mod_cast hn)
  rw [Complex.ofReal_add, Complex.ofReal_mul, ofReal_cot, ← Complex.digamma_ofReal,
    ← Complex.digamma_ofReal]
  push_cast
  exact Complex.digamma_one_sub hxc

/-- Legendre's duplication formula for `Real.digamma`: when $2x \notin -\mathbb{N}$,
$\psi(2x) = \frac{1}{2}(\psi(x) + \psi(x + 1/2)) + \log 2$. -/
theorem digamma_two_mul {x : ℝ} (hx : ∀ m : ℕ, 2 * x ≠ -(m : ℝ)) :
    digamma (2 * x) = (1 / 2) * (digamma x + digamma (x + 1 / 2)) + log 2 := by
  apply Complex.ofReal_injective
  have hxc : ∀ m : ℕ, 2 * (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ hx m (by exact_mod_cast hm)
  push_cast
  rw [← Complex.digamma_ofReal, ← Complex.digamma_ofReal, ← Complex.digamma_ofReal,
    Complex.ofReal_log zero_le_two]
  simpa using Complex.digamma_two_mul hxc

private lemma tendsto_gaussSeries_real {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + x)))
      atTop (𝓝 (digamma x + eulerMascheroniConstant)) := by
  have hs : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congr_arg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := (Complex.summable_gaussSeries (x : ℂ)).hasSum.tendsto_sum_nat
  have hval := Complex.digamma_eq_gaussSeries hs
  rw [Complex.digamma_ofReal] at hval
  have htsum : ∑' m : ℕ, (1 / ((m : ℂ) + 1) - 1 / ((x : ℂ) + (m : ℂ))) =
      ((digamma x + eulerMascheroniConstant : ℝ) : ℂ) := by
    push_cast; linear_combination -hval
  rw [htsum] at hc
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hc
  convert hre using 1
  · ext M
    rw [Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hterm : 1 / ((m : ℂ) + 1) - 1 / ((x : ℂ) + (m : ℂ)) =
        (((1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + x)) : ℝ) : ℂ) := by
      push_cast; rw [add_comm (x : ℂ)]
    rw [hterm, Complex.ofReal_re]

private lemma sum_range_mul_indicator_mod {n : ℕ} (hn : 0 < n) {r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ n) (M : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n * M), (if (n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) - (r : ℤ) then f k else 0) =
      ∑ m ∈ Finset.range M, f (n * m + r - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single (r - 1)]
    · have hdvd : (n : ℤ) ∣ ((n * M + (r - 1) + 1 : ℕ) : ℤ) - (r : ℤ) := ⟨(M : ℤ), by omega⟩
      rw [ite_eq_left hdvd]; congr 1; omega
    · intro j hj hne
      rw [ite_eq_right]
      rintro ⟨q, hq⟩
      simp only [Finset.mem_range] at hj
      push_cast at hq
      have hqM : q = (M : ℤ) := by
        by_contra hneM
        rcases lt_or_gt_of_ne hneM with hlt | hgt
        · have : (q + 1) * (n : ℤ) ≤ (M : ℤ) * (n : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          nlinarith
        · have : ((M : ℤ) + 1) * (n : ℤ) ≤ q * (n : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          nlinarith
      subst hqM; omega
    · intro habs
      exact absurd (Finset.mem_range.mpr (by omega : r - 1 < n)) habs

private lemma tendsto_harmonic_diff_mul {n : ℕ} (hn : 0 < n) :
    Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1)) -
        ∑ k ∈ Finset.range (n * M), 1 / ((k : ℝ) + 1))
      atTop (𝓝 (-log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hharm (K : ℕ) : ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) = (harmonic K : ℝ) := by
    simp [harmonic, Rat.cast_sum]
  simp_rw [hharm]
  have hdiff := tendsto_harmonic_sub_log.sub
    (tendsto_harmonic_sub_log.comp (Filter.Tendsto.const_mul_atTop' hn tendsto_id))
  refine (hdiff.sub_const (log (n : ℝ))).congr' ?_ |>.trans (by simp)
  filter_upwards [eventually_gt_atTop 0] with M hM
  simp only [Function.comp_apply, id_eq, Nat.cast_mul,
    log_mul hn_pos.ne' (Nat.cast_pos.mpr hM).ne']
  ring

private lemma tendsto_cos_series_subseq {n ν : ℕ} (hν1 : 1 ≤ ν) (hνn : ν ≤ n - 1) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (n * M),
        cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) / ((k : ℝ) + 1))
      atTop (𝓝 (-log (2 * sin (π * (ν : ℝ) / (n : ℝ))))) := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hθ0 : 0 < 2 * π * (ν : ℝ) / (n : ℝ) :=
    div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr hν1)) hn_pos
  have hθ2pi : 2 * π * (ν : ℝ) / (n : ℝ) < 2 * π := by
    rw [div_lt_iff₀ hn_pos]
    have : (ν : ℝ) < n := by exact_mod_cast (show ν < n by omega)
    nlinarith [pi_pos]
  simpa [Function.comp_def, show 2 * π * (ν : ℝ) / (n : ℝ) / 2 = π * (ν : ℝ) / (n : ℝ) by ring]
    using (tendsto_sum_cos_div_succ hθ0 hθ2pi).comp
      (Filter.Tendsto.const_mul_atTop' hn0 tendsto_id)

/-- Logarithmic form of Euler's finite sine product: for $n > 0$,
$\sum_{\nu=1}^{n-1} \log(2\sin(\pi\nu/n)) = \log n$. -/
theorem sum_log_two_mul_sin_pi_div {n : ℕ} (hn : 0 < n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1), log (2 * sin (π * (ν : ℝ) / (n : ℝ))) = log (n : ℝ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · simp
  · have hnc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hIcc_erase : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by
      ext ν; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    have hfinite (M : ℕ) :
        ∑ ν ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.range (n * M),
            cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) / ((k : ℝ) + 1) =
          (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1)) -
            ∑ k ∈ Finset.range (n * M), 1 / ((k : ℝ) + 1) := by
      rw [Finset.sum_comm]
      have hinner (k : ℕ) :
          ∑ ν ∈ Finset.Icc 1 (n - 1),
              cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) / ((k : ℝ) + 1) =
            (if (n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) - (n : ℤ) then (n : ℝ) / ((k : ℝ) + 1) else 0) -
              1 / ((k : ℝ) + 1) := by
        rw [← Finset.sum_div, hIcc_erase]
        have hall := sum_cos_two_pi_mul_div_eq_ite hn ((k + 1 : ℕ) : ℤ)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn)] at hall
        have h0 : cos (2 * π * (((k + 1 : ℕ) : ℤ) : ℝ) * ((0 : ℕ) : ℝ) / (n : ℝ)) = 1 := by simp
        rw [h0] at hall
        have hcongr : ∑ x ∈ (Finset.range n).erase 0,
            cos ((k + 1 : ℝ) * (2 * π * (x : ℝ) / (n : ℝ))) =
            ∑ x ∈ (Finset.range n).erase 0,
              cos (2 * π * (((k + 1 : ℕ) : ℤ) : ℝ) * (x : ℝ) / (n : ℝ)) :=
          Finset.sum_congr rfl fun x _ ↦ by congr 1; push_cast; ring
        rw [hcongr]
        simp only [dvd_sub_self_right]
        split_ifs with hdvd
        · rw [ite_eq_left hdvd] at hall
          have hval : ∑ x ∈ (Finset.range n).erase 0,
              cos (2 * π * (((k + 1 : ℕ) : ℤ) : ℝ) * (x : ℝ) / (n : ℝ)) = (n : ℝ) - 1 := by
            linarith
          rw [hval, sub_div]
        · rw [ite_eq_right hdvd] at hall
          have hval : ∑ x ∈ (Finset.range n).erase 0,
              cos (2 * π * (((k + 1 : ℕ) : ℤ) : ℝ) * (x : ℝ) / (n : ℝ)) = -1 := by linarith
          rw [hval]; ring
      simp_rw [hinner, Finset.sum_sub_distrib,
        sum_range_mul_indicator_mod hn hn le_rfl M (fun k ↦ (n : ℝ) / ((k : ℝ) + 1))]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.cast_sub (by omega : 1 ≤ n * m + n)]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hnc, hm1]; ring
    have htend_lhs := tendsto_finset_sum_aux (Finset.Icc 1 (n - 1)) fun ν hν ↦
      tendsto_cos_series_subseq (Finset.mem_Icc.mp hν).1 (Finset.mem_Icc.mp hν).2
    have htend_rhs := tendsto_harmonic_diff_mul hn
    simp_rw [← hfinite] at htend_rhs
    have heq := tendsto_nhds_unique htend_lhs htend_rhs
    rw [Finset.sum_neg_distrib] at heq
    linarith

/-- Euler's finite sine product: for every positive integer $n$,
$\prod_{\nu=1}^{n-1} 2\sin(\pi\nu/n) = n$. -/
theorem prod_two_mul_sin_pi_div {n : ℕ} (hn : 0 < n) :
    ∏ ν ∈ Finset.Icc 1 (n - 1), (2 * sin (π * (ν : ℝ) / (n : ℝ))) = (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : ∀ ν ∈ Finset.Icc 1 (n - 1), 0 < 2 * sin (π * (ν : ℝ) / (n : ℝ)) := fun ν hν ↦ by
    simp only [Finset.mem_Icc] at hν
    have hlt : π * (ν : ℝ) / (n : ℝ) < π := by
      rw [div_lt_iff₀ hn_pos]
      have : (ν : ℝ) < n := by exact_mod_cast (show ν < n by omega)
      nlinarith [pi_pos]
    exact mul_pos zero_lt_two
      (sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos (Nat.cast_pos.mpr hν.1)) hn_pos) hlt)
  have hlog := sum_log_two_mul_sin_pi_div hn
  rw [← log_prod (fun ν hν ↦ (hpos ν hν).ne')] at hlog
  exact log_injOn_pos (Finset.prod_pos hpos) hn_pos hlog

private lemma sum_cos_two_pi_mul_log_two_sin_eq {n l : ℕ} (hn : 2 ≤ n) (hl1 : 1 ≤ l)
    (hln : l < n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (2 * sin (π * (ν : ℝ) / (n : ℝ))) =
      (digamma ((l : ℝ) / (n : ℝ)) + digamma (1 - (l : ℝ) / (n : ℝ))) / 2 +
        eulerMascheroniConstant + log (n : ℝ) := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hnc : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hIcc_erase : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by
    ext ν; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  have hinner_k (k : ℕ) :
      ∑ ν ∈ Finset.Icc 1 (n - 1),
          cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) =
        (n : ℝ) / 2 *
          ((if (n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) - (l : ℤ) then 1 else 0) +
            (if (n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) - ((n - l : ℕ) : ℤ) then 1 else 0)) - 1 := by
    rw [hIcc_erase]
    have hall := sum_cos_mul_cos_two_pi_int_div hn0 ((k + 1 : ℕ) : ℤ) (l : ℤ)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn0)] at hall
    have h0 : cos (2 * π * ((0 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℤ) : ℝ) / (n : ℝ)) *
        cos (2 * π * ((0 : ℕ) : ℝ) * ((l : ℤ) : ℝ) / (n : ℝ)) = 1 := by simp
    rw [h0] at hall
    have hcongr : ∑ ν ∈ (Finset.range n).erase 0,
        cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
          cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) =
        ∑ ν ∈ (Finset.range n).erase 0,
          cos (2 * π * (ν : ℝ) * (((k + 1 : ℕ) : ℤ) : ℝ) / (n : ℝ)) *
            cos (2 * π * (ν : ℝ) * ((l : ℤ) : ℝ) / (n : ℝ)) :=
      Finset.sum_congr rfl fun ν _ ↦ by
        rw [mul_comm]; congr 1; congr 1; push_cast; ring
    rw [hcongr]
    have hdvd2 : ((n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) - ((n - l : ℕ) : ℤ)) ↔
        ((n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) + (l : ℤ)) := by
      have hsub : ((k + 1 : ℕ) : ℤ) - ((n - l : ℕ) : ℤ) =
          (((k + 1 : ℕ) : ℤ) + (l : ℤ)) - (n : ℤ) := by omega
      rw [hsub, dvd_sub_self_right]
    simp only [hdvd2]; linarith
  have hfinite (M : ℕ) :
      ∑ ν ∈ Finset.Icc 1 (n - 1),
          cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            ∑ k ∈ Finset.range (n * M),
              cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) / ((k : ℝ) + 1) =
        -(1 / 2) * (∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + (l : ℝ) / (n : ℝ)))) -
          (1 / 2) * (∑ m ∈ Finset.range M,
            (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + (1 - (l : ℝ) / (n : ℝ))))) +
          ((∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1)) -
            ∑ k ∈ Finset.range (n * M), 1 / ((k : ℝ) + 1)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hstep (k : ℕ) :
        ∑ ν ∈ Finset.Icc 1 (n - 1),
            cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              (cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) / ((k : ℝ) + 1)) =
          (1 / 2) * (if (n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) - (l : ℤ) then (n : ℝ) / ((k : ℝ) + 1)
            else 0) +
          (1 / 2) * (if (n : ℤ) ∣ ((k + 1 : ℕ) : ℤ) - ((n - l : ℕ) : ℤ) then
            (n : ℝ) / ((k : ℝ) + 1) else 0) - 1 / ((k : ℝ) + 1) := by
      have hdiv : ∑ ν ∈ Finset.Icc 1 (n - 1),
          cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
            (cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ))) / ((k : ℝ) + 1)) =
          (∑ ν ∈ Finset.Icc 1 (n - 1),
            cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
              cos ((k + 1 : ℝ) * (2 * π * (ν : ℝ) / (n : ℝ)))) / ((k : ℝ) + 1) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc ..).symm
      rw [hdiv, hinner_k k]; split_ifs <;> ring
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_range_mul_indicator_mod hn0 hl1 hln.le M (fun k ↦ (n : ℝ) / ((k : ℝ) + 1)),
      sum_range_mul_indicator_mod hn0 (by omega : 1 ≤ n - l) (by omega : n - l ≤ n) M
        (fun k ↦ (n : ℝ) / ((k : ℝ) + 1))]
    have ht1 (m : ℕ) : (n : ℝ) / (((n * m + l - 1 : ℕ) : ℝ) + 1) =
        1 / ((m : ℝ) + (l : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n * m + l), Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hl_pos : 0 < (l : ℝ) := Nat.cast_pos.mpr hl1
      have hden : (m : ℝ) + (l : ℝ) / (n : ℝ) ≠ 0 := by positivity
      have hnml : (n : ℝ) * (m : ℝ) + (l : ℝ) ≠ 0 := by positivity
      field_simp [hnc, hden, hnml]; ring
    have ht2 (m : ℕ) : (n : ℝ) / (((n * m + (n - l) - 1 : ℕ) : ℝ) + 1) =
        1 / ((m : ℝ) + (1 - (l : ℝ) / (n : ℝ))) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n * m + (n - l)), Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hln.le, Nat.cast_one]
      have hnl_pos : 0 < (n : ℝ) - (l : ℝ) := sub_pos.mpr (mod_cast hln)
      have h1l : 0 < 1 - (l : ℝ) / (n : ℝ) := sub_pos.mpr ((div_lt_one hn_pos).mpr (mod_cast hln))
      have hden : (m : ℝ) + (1 - (l : ℝ) / (n : ℝ)) ≠ 0 := by positivity
      have hnml : (n : ℝ) * (m : ℝ) + ((n : ℝ) - (l : ℝ)) ≠ 0 := by positivity
      field_simp [hnc, hden, hnml]; ring
    simp_rw [ht1, ht2, Finset.sum_sub_distrib]; ring
  have htend_lhs := tendsto_finset_sum_aux (Finset.Icc 1 (n - 1)) fun ν hν ↦
    (tendsto_cos_series_subseq (Finset.mem_Icc.mp hν).1 (Finset.mem_Icc.mp hν).2).const_mul
      (cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)))
  have hx1 : 0 < (l : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hl1) hn_pos
  have hx2 : 0 < 1 - (l : ℝ) / (n : ℝ) := sub_pos.mpr ((div_lt_one hn_pos).mpr (mod_cast hln))
  have htend_rhs :=
    (((tendsto_gaussSeries_real hx1).const_mul (-(1 / 2 : ℝ))).sub
      ((tendsto_gaussSeries_real hx2).const_mul (1 / 2 : ℝ))).add
      (tendsto_harmonic_diff_mul hn0)
  simp_rw [← hfinite] at htend_rhs
  have heq := tendsto_nhds_unique htend_lhs htend_rhs
  simp_rw [mul_neg, Finset.sum_neg_distrib] at heq
  linarith

/-- **Gauss's digamma theorem** ($\log(2\sin(\pi\nu/n))$ form): for $n \ge 2$ and $1 \le l < n$,
$$\psi\left(\frac{l}{n}\right) = -\gamma - \log n - \frac{\pi}{2}\cot\left(\frac{\pi l}{n}\right)
  + \sum_{\nu=1}^{n-1} \cos\left(\frac{2\pi\nu l}{n}\right)\log\left(2\sin\frac{\pi\nu}{n}\right).$$
-/
theorem digamma_nat_div_eq_log_two_sin {n l : ℕ} (hn : 2 ≤ n) (hl1 : 1 ≤ l) (hln : l < n) :
    digamma ((l : ℝ) / (n : ℝ)) =
      -eulerMascheroniConstant - log (n : ℝ) - π / 2 * cot (π * (l : ℝ) / (n : ℝ)) +
        ∑ ν ∈ Finset.Icc 1 (n - 1),
          cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (2 * sin (π * (ν : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnonint (m : ℤ) : (l : ℝ) / (n : ℝ) ≠ (m : ℝ) := fun hm ↦ by
    have h0 : 0 < (l : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hl1) hn_pos
    have h1 : (l : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (mod_cast hln)
    rw [hm] at h0 h1
    have hm0 : (0 : ℤ) < m := mod_cast h0
    have hm1 : m < (1 : ℤ) := mod_cast h1
    omega
  have hrefl := digamma_one_sub hnonint
  have heven := sum_cos_two_pi_mul_log_two_sin_eq hn hl1 hln
  rw [show π * ((l : ℝ) / (n : ℝ)) = π * (l : ℝ) / (n : ℝ) by ring] at hrefl
  linarith

private lemma sum_Icc_cos_two_pi_eq_neg_one {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1), cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) = -1 := by
  have hn0 : 0 < n := by omega
  have hIcc : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by
    ext ν; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  have hall := sum_cos_two_pi_mul_div_eq_ite hn0 (l : ℤ)
  have hndvd : ¬ ((n : ℤ) ∣ (l : ℤ)) := fun ⟨q, hq⟩ ↦ by
    rcases le_or_gt q 0 with hle | hgt
    · have : (l : ℤ) ≤ 0 := by nlinarith
      omega
    · have : (n : ℤ) ≤ (l : ℤ) := by nlinarith
      omega
  rw [ite_eq_right hndvd, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn0)] at hall
  have h0 : cos (2 * π * ((l : ℤ) : ℝ) * ((0 : ℕ) : ℝ) / (n : ℝ)) = 1 := by simp
  rw [h0] at hall
  rw [hIcc, show ∑ ν ∈ (Finset.range n).erase 0, cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) =
      ∑ ν ∈ (Finset.range n).erase 0, cos (2 * π * ((l : ℤ) : ℝ) * (ν : ℝ) / (n : ℝ)) from
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; push_cast; ring]
  linarith

/-- **Gauss's digamma theorem**: for $n \ge 2$ and $1 \le l < n$,
$$\psi\left(\frac{l}{n}\right) = -\gamma - \log(2n) - \frac{\pi}{2}\cot\left(\frac{\pi l}{n}\right)
  + \sum_{\nu=1}^{n-1} \cos\left(\frac{2\pi\nu l}{n}\right)\log\left(\sin\frac{\pi\nu}{n}\right).$$
-/
theorem digamma_rat_eq_gauss {n l : ℕ} (hn : 2 ≤ n) (hl1 : 1 ≤ l) (hln : l < n) :
    digamma ((l : ℝ) / (n : ℝ)) =
      -eulerMascheroniConstant - log (2 * (n : ℝ)) - π / 2 * cot (π * (l : ℝ) / (n : ℝ)) +
        ∑ ν ∈ Finset.Icc 1 (n - 1),
          cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (sin (π * (ν : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [digamma_nat_div_eq_log_two_sin hn hl1 hln, log_mul two_ne_zero hn_pos.ne']
  have hsplit : ∑ ν ∈ Finset.Icc 1 (n - 1),
      cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (2 * sin (π * (ν : ℝ) / (n : ℝ))) =
      log 2 * (∑ ν ∈ Finset.Icc 1 (n - 1), cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ))) +
        ∑ ν ∈ Finset.Icc 1 (n - 1),
          cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (sin (π * (ν : ℝ) / (n : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    simp only [Finset.mem_Icc] at hν
    have hlt : π * (ν : ℝ) / (n : ℝ) < π := by
      rw [div_lt_iff₀ hn_pos]
      have : (ν : ℝ) < n := by exact_mod_cast (show ν < n by omega)
      nlinarith [pi_pos]
    have hsin : 0 < sin (π * (ν : ℝ) / (n : ℝ)) :=
      sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos (Nat.cast_pos.mpr hν.1)) hn_pos) hlt
    rw [log_mul two_ne_zero hsin.ne']; ring
  rw [hsplit, sum_Icc_cos_two_pi_eq_neg_one hl1 hln]; ring

/-- **Malmsten's finite cosine log-Gamma formula**: for $n \ge 2$ and $1 \le l < n$,
$$\sum_{\nu=1}^{n-1} \cos\left(\frac{2\pi\nu l}{n}\right)\log\Gamma\left(\frac{\nu}{n}\right)
  = -\frac{\gamma + \log(2\pi n)}{2}
    - \frac{\psi(l/n) + \psi(1 - l/n)}{4}.$$ -/
theorem sum_cos_two_pi_mul_log_Gamma_div {n l : ℕ} (hn : 2 ≤ n) (hl1 : 1 ≤ l) (hln : l < n) :
    ∑ ν ∈ Finset.Icc 1 (n - 1),
        cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (Gamma ((ν : ℝ) / (n : ℝ))) =
      -(eulerMascheroniConstant + log (2 * π * (n : ℝ))) / 2 -
        (digamma ((l : ℝ) / (n : ℝ)) + digamma (1 - (l : ℝ) / (n : ℝ))) / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnc : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hrefl_log : ∀ ν ∈ Finset.Icc 1 (n - 1),
      log (sin (π * (ν : ℝ) / (n : ℝ))) =
        log π - log (Gamma ((ν : ℝ) / (n : ℝ))) - log (Gamma (1 - (ν : ℝ) / (n : ℝ))) :=
    fun ν hν ↦ by
      simp only [Finset.mem_Icc] at hν
      have hx0 : 0 < (ν : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hν.1) hn_pos
      have hx1 : 0 < 1 - (ν : ℝ) / (n : ℝ) :=
        sub_pos.mpr ((div_lt_one hn_pos).mpr (mod_cast (show ν < n by omega)))
      have hG1 : 0 < Gamma ((ν : ℝ) / (n : ℝ)) := Gamma_pos_of_pos hx0
      have hG2 : 0 < Gamma (1 - (ν : ℝ) / (n : ℝ)) := Gamma_pos_of_pos hx1
      have hlt : π * (ν : ℝ) / (n : ℝ) < π := by
        rw [div_lt_iff₀ hn_pos]
        have : (ν : ℝ) < n := by exact_mod_cast (show ν < n by omega)
        nlinarith [pi_pos]
      have hsin : 0 < sin (π * (ν : ℝ) / (n : ℝ)) :=
        sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos (Nat.cast_pos.mpr hν.1)) hn_pos) hlt
      have heuler := Gamma_mul_Gamma_one_sub ((ν : ℝ) / (n : ℝ))
      rw [show π * ((ν : ℝ) / (n : ℝ)) = π * (ν : ℝ) / (n : ℝ) by ring] at heuler
      have hsin_eq : sin (π * (ν : ℝ) / (n : ℝ)) =
          π / (Gamma ((ν : ℝ) / (n : ℝ)) * Gamma (1 - (ν : ℝ) / (n : ℝ))) := by
        rw [eq_div_iff (mul_ne_zero hG1.ne' hG2.ne'), mul_comm]
        exact (eq_div_iff hsin.ne').mp heuler
      rw [hsin_eq, log_div pi_pos.ne' (mul_pos hG1 hG2).ne', log_mul hG1.ne' hG2.ne']; ring
  have hsymm : ∑ ν ∈ Finset.Icc 1 (n - 1),
      cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (Gamma (1 - (ν : ℝ) / (n : ℝ))) =
      ∑ ν ∈ Finset.Icc 1 (n - 1),
        cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (Gamma ((ν : ℝ) / (n : ℝ))) := by
    refine Finset.sum_bij (fun ν _ ↦ n - ν)
      (fun ν hν ↦ by simp only [Finset.mem_Icc] at hν ⊢; omega)
      (fun _ h₁ _ h₂ heq ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
      (fun ν hν ↦ ⟨n - ν, by simp only [Finset.mem_Icc] at hν ⊢; omega,
        by simp only [Finset.mem_Icc] at hν; omega⟩) fun ν hν ↦ ?_
    simp only [Finset.mem_Icc] at hν
    have hle : ν ≤ n := by omega
    rw [Nat.cast_sub hle,
      show 2 * π * ((n : ℝ) - (ν : ℝ)) * (l : ℝ) / (n : ℝ) =
        -(2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) + (l : ℕ) * (2 * π) by field_simp [hnc]; ring,
      cos_add_nat_mul_two_pi, cos_neg, show 1 - (ν : ℝ) / (n : ℝ) = ((n : ℝ) - (ν : ℝ)) / (n : ℝ)
        by field_simp [hnc]]
  have hsin_sum : ∑ ν ∈ Finset.Icc 1 (n - 1),
      cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (sin (π * (ν : ℝ) / (n : ℝ))) =
      -log π - 2 * ∑ ν ∈ Finset.Icc 1 (n - 1),
        cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (Gamma ((ν : ℝ) / (n : ℝ))) := by
    rw [Finset.sum_congr rfl fun ν hν ↦ by rw [hrefl_log ν hν]]
    have hlin : ∑ ν ∈ Finset.Icc 1 (n - 1), cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
        (log π - log (Gamma ((ν : ℝ) / (n : ℝ))) - log (Gamma (1 - (ν : ℝ) / (n : ℝ)))) =
        log π * (∑ ν ∈ Finset.Icc 1 (n - 1), cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ))) -
          (∑ ν ∈ Finset.Icc 1 (n - 1),
            cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (Gamma ((ν : ℝ) / (n : ℝ)))) -
          ∑ ν ∈ Finset.Icc 1 (n - 1),
            cos (2 * π * (ν : ℝ) * (l : ℝ) / (n : ℝ)) * log (Gamma (1 - (ν : ℝ) / (n : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, sum_Icc_cos_two_pi_eq_neg_one hl1 hln, hsymm]; ring
  have heven := sum_cos_two_pi_mul_log_two_sin_eq hn hl1 hln
  have hg := digamma_rat_eq_gauss hn hl1 hln
  have hg2 := digamma_nat_div_eq_log_two_sin hn hl1 hln
  rw [log_mul two_ne_zero hn_pos.ne'] at hg
  have hlog2pin : log (2 * π * (n : ℝ)) = log 2 + log π + log (n : ℝ) := by
    rw [log_mul (mul_ne_zero two_ne_zero pi_pos.ne') hn_pos.ne', log_mul two_ne_zero pi_pos.ne']
  rw [hlog2pin]
  linarith

end Real

/-! ### Part 4: Hyperbolic sine and cosine ratio Laplace transforms -/

namespace Complex

private lemma sinh_mul_ofReal_ne_zero {m : ℂ} (hm : 0 < m.re) {x : ℝ} (hx : 0 < x) :
    sinh (m * (x : ℂ)) ≠ 0 := by
  intro h0
  rw [sinh, div_eq_zero_iff, sub_eq_zero] at h0
  rcases h0 with heq | h2
  · have hnorm : Real.exp (m.re * x) = Real.exp (-(m.re * x)) := by
      simpa [norm_exp, mul_re] using congr_arg norm heq
    have hre := Real.exp_injective hnorm
    nlinarith
  · norm_num at h2

private lemma cosh_mul_ofReal_ne_zero {b : ℂ} (hb : 0 < b.re) {x : ℝ} (hx : 0 < x) :
    cosh (b * (x : ℂ)) ≠ 0 := by
  intro h0
  rw [cosh, div_eq_zero_iff, add_eq_zero_iff_eq_neg] at h0
  rcases h0 with heq | h2
  · have hnorm : Real.exp (b.re * x) = Real.exp (-(b.re * x)) := by
      simpa [norm_exp, mul_re] using congr_arg norm heq
    have hre := Real.exp_injective hnorm
    nlinarith
  · norm_num at h2

private lemma one_sub_exp_neg_two_mul_norm_ge {m : ℂ} (hm : 0 < m.re) {x : ℝ} (hx : 1 ≤ x) :
    1 - Real.exp (-2 * m.re) ≤ ‖1 - exp (-2 * m * (x : ℂ))‖ := by
  have hnorm : ‖exp (-2 * m * (x : ℂ))‖ = Real.exp (-2 * m.re * x) := by
    rw [norm_exp]; congr 1; simp [mul_assoc]
  have hle : Real.exp (-2 * m.re * x) ≤ Real.exp (-2 * m.re) := Real.exp_le_exp.mpr (by nlinarith)
  calc 1 - Real.exp (-2 * m.re) ≤ 1 - ‖exp (-2 * m * (x : ℂ))‖ := by linarith
    _ ≤ ‖1 - exp (-2 * m * (x : ℂ))‖ := by simpa using norm_sub_norm_le (1 : ℂ) _

private lemma exp_neg_mul_sinh_div_sinh_eq_exp_ratio {α μ m : ℂ} {x : ℝ} :
    exp (-α * (x : ℂ)) * (sinh (μ * (x : ℂ)) / sinh (m * (x : ℂ))) =
      (exp (-(α + m - μ) * (x : ℂ)) - exp (-(α + m + μ) * (x : ℂ))) /
        (1 - exp (-2 * m * (x : ℂ))) := by
  rw [sinh, sinh, div_div_div_cancel_right₀ two_ne_zero]
  have hnum : exp (-α * (x : ℂ)) * (exp (μ * (x : ℂ)) - exp (-(μ * (x : ℂ)))) =
      exp (m * (x : ℂ)) *
        (exp (-(α + m - μ) * (x : ℂ)) - exp (-(α + m + μ) * (x : ℂ))) := by
    simp_rw [mul_sub, ← exp_add]; congr 1 <;> congr 1 <;> ring
  have hden : exp (m * (x : ℂ)) - exp (-(m * (x : ℂ))) =
      exp (m * (x : ℂ)) * (1 - exp (-2 * m * (x : ℂ))) := by
    rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
  rw [mul_div_assoc', hnum, hden, mul_div_mul_left _ _ (exp_ne_zero _)]

private lemma tendsto_sinh_div_ofReal_zero (c : ℂ) :
    Tendsto (fun x : ℝ ↦ sinh (c * (x : ℂ)) / (x : ℂ)) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun z : ℂ ↦ sinh (c * z)) c 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ c * z) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have hexp := (hlin.cexp.sub hlin.neg.cexp).div_const (2 : ℂ)
    simpa [sinh] using hexp
  refine hd.comp_ofReal.tendsto_slope_zero.congr' (Eventually.of_forall fun x ↦ ?_)
  simp [Complex.real_smul, div_eq_inv_mul]

/-- Integrability of the hyperbolic sine ratio Laplace integrand
$x \mapsto e^{-\alpha x} \sinh(\mu x)/\sinh(m x)$ on $(0, \infty)$ for $\mathrm{Re}(m) > 0$,
$\mathrm{Re}(\alpha + m - \mu) > 0$, and $\mathrm{Re}(\alpha + m + \mu) > 0$. -/
theorem integrableOn_exp_neg_mul_sinh_div_sinh {α μ m : ℂ} (hm : 0 < m.re)
    (h1 : 0 < (α + m - μ).re) (h2 : 0 < (α + m + μ).re) :
    IntegrableOn (fun x : ℝ ↦ exp (-α * (x : ℂ)) * (sinh (μ * (x : ℂ)) / sinh (m * (x : ℂ))))
      (Ioi 0) := by
  set F : ℝ → ℂ := fun x ↦ exp (-α * (x : ℂ)) * (sinh (μ * (x : ℂ)) / sinh (m * (x : ℂ)))
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hx ↦ lt_or_ge x 1 |>.imp (fun hlt ↦ ⟨hx, hlt⟩) id,
      fun h ↦ h.elim And.left (lt_of_lt_of_le zero_lt_one)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · let G : ℝ → ℂ := fun x ↦ if x = 0 then μ / m else F x
    have hG_cont : ContinuousOn G (Icc 0 1) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_iff_punctured_nhds]
        simp only [G, ↓reduceIte]
        have hdiv : Tendsto (fun y : ℝ ↦ (sinh (μ * (y : ℂ)) / (y : ℂ)) /
            (sinh (m * (y : ℂ)) / (y : ℂ))) (𝓝[≠] 0) (𝓝 (μ / m)) :=
          (tendsto_sinh_div_ofReal_zero μ).div (tendsto_sinh_div_ofReal_zero m) hm0
        have hexp : Tendsto (fun y : ℝ ↦ exp (-α * (y : ℂ))) (𝓝[≠] 0) (𝓝 1) := by
          have hc : Continuous (fun y : ℝ ↦ exp (-α * (y : ℂ))) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        refine (hexp.mul hdiv |>.congr' ?_).trans (by simp)
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [mem_compl_iff, mem_singleton_iff] at hy
        rw [ite_eq_right hy]
        dsimp only [F]
        rw [div_div_div_cancel_right₀ (ofReal_ne_zero.mpr hy)]
      · have hF_cont : ContinuousAt F x :=
          ContinuousAt.mul (by fun_prop)
            (ContinuousAt.div (by fun_prop) (by fun_prop) (sinh_mul_ofReal_ne_zero hm hxpos))
        refine (hF_cont.congr ?_).continuousWithinAt
        filter_upwards [eventually_gt_nhds hxpos] with y hy
        simp [G, hy.ne']
    exact ((hG_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by simp [G, hx.1.ne']) measurableSet_Ioo
  · have hden_pos : 0 < 1 - Real.exp (-2 * m.re) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hi1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(α + m - μ).re * x)) (Ici 1) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h1) 0).mono_set fun _ hx ↦
        lt_of_lt_of_le zero_lt_one hx
    have hi2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(α + m + μ).re * x)) (Ici 1) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h2) 0).mono_set fun _ hx ↦
        lt_of_lt_of_le zero_lt_one hx
    have hcont : ContinuousOn F (Ici 1) :=
      ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx ↦
        sinh_mul_ofReal_ne_zero hm (lt_of_lt_of_le zero_lt_one hx))
    refine ((hi1.add hi2).const_mul (1 - Real.exp (-2 * m.re))⁻¹).mono'
      (hcont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    dsimp only [F]
    rw [exp_neg_mul_sinh_div_sinh_eq_exp_ratio, norm_div]
    have hnum_le : ‖exp (-(α + m - μ) * (x : ℂ)) - exp (-(α + m + μ) * (x : ℂ))‖ ≤
        Real.exp (-(α + m - μ).re * x) + Real.exp (-(α + m + μ).re * x) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp, norm_exp]; simp
    calc ‖exp (-(α + m - μ) * (x : ℂ)) - exp (-(α + m + μ) * (x : ℂ))‖ /
            ‖1 - exp (-2 * m * (x : ℂ))‖
        ≤ (Real.exp (-(α + m - μ).re * x) + Real.exp (-(α + m + μ).re * x)) /
            (1 - Real.exp (-2 * m.re)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos (one_sub_exp_neg_two_mul_norm_ge hm hx)
      _ = (1 - Real.exp (-2 * m.re))⁻¹ *
            (Real.exp (-(α + m - μ).re * x) + Real.exp (-(α + m + μ).re * x)) := by ring

/-- **Gradshteyn--Ryzhik 3.541.2** (complex parameter form): for $\mathrm{Re}(m) > 0$,
$\mathrm{Re}(\alpha + m - \mu) > 0$, and $\mathrm{Re}(\alpha + m + \mu) > 0$,
$$\int_0^\infty e^{-\alpha x}\frac{\sinh(\mu x)}{\sinh(m x)}\,dx
  = \frac{1}{2m}\left(\psi\left(\frac{1}{2} + \frac{\alpha + \mu}{2m}\right)
    - \psi\left(\frac{1}{2} + \frac{\alpha - \mu}{2m}\right)\right).$$ -/
theorem integral_exp_neg_mul_sinh_div_sinh {α μ m : ℂ} (hm : 0 < m.re)
    (h1 : 0 < (α + m - μ).re) (h2 : 0 < (α + m + μ).re) :
    ∫ x in Ioi (0 : ℝ), exp (-α * (x : ℂ)) * (sinh (μ * (x : ℂ)) / sinh (m * (x : ℂ))) =
      (1 / (2 * m)) *
        (digamma (1 / 2 + (α + μ) / (2 * m)) - digamma (1 / 2 + (α - μ) / (2 * m))) := by
  set F : ℝ → ℂ := fun x ↦ exp (-α * (x : ℂ)) * (sinh (μ * (x : ℂ)) / sinh (m * (x : ℂ)))
  have hF_int : IntegrableOn F (Ioi 0) := integrableOn_exp_neg_mul_sinh_div_sinh hm h1 h2
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have h2m : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm0
  let u : ℂ := 1 / 2 + (α - μ) / (2 * m)
  let v : ℂ := 1 / 2 + (α + μ) / (2 * m)
  have hu_eq : 2 * m * u = α + m - μ := by dsimp only [u]; field_simp [h2m]; ring
  have hv_eq : 2 * m * v = α + m + μ := by dsimp only [v]; field_simp [h2m]; ring
  have hnonpole {w : ℂ} (hw : 0 < (2 * m * w).re) (k : ℕ) : w ≠ -(k : ℂ) := fun hk ↦ by
    have hre : (2 * m * -(k : ℂ)).re = -2 * (k : ℝ) * m.re := by simp [mul_assoc]; ring
    rw [hk, hre] at hw; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hu_reg : ∀ k : ℕ, u ≠ -(k : ℂ) := hnonpole (hu_eq.symm ▸ h1)
  have hv_reg : ∀ k : ℕ, v ≠ -(k : ℂ) := hnonpole (hv_eq.symm ▸ h2)
  have hexp_eval {w : ℂ} (hw : 0 < (2 * m * w).re) (hw_reg : ∀ k : ℕ, w ≠ -(k : ℂ)) (k : ℕ) :
      IntegrableOn (fun x : ℝ ↦ exp (-(2 * m * (w + k)) * (x : ℂ))) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), exp (-(2 * m * (w + k)) * (x : ℂ)) = (1 / (2 * m)) * (1 / (w + k)) := by
    have hre : (-(2 * m * (w + k))).re < 0 := by
      rw [mul_add, neg_re, add_re]
      have hk_re : (2 * m * (k : ℂ)).re = 2 * (k : ℝ) * m.re := by simp [mul_assoc]; ring
      rw [hk_re]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
    rw [integral_exp_mul_complex_Ioi hre 0, ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
    field_simp [h2m, show w + (k : ℂ) ≠ 0 from fun h ↦ hw_reg k (eq_neg_of_add_eq_zero_left h)]
  have htu := hexp_eval (hu_eq.symm ▸ h1) hu_reg
  have htv := hexp_eval (hv_eq.symm ▸ h2) hv_reg
  have hrem_bound (N : ℕ) : ∀ᵐ (x : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
      ‖exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x‖ ≤ ‖F x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, norm_exp]
    have hre : (-2 * (N : ℂ) * m * (x : ℂ)).re = -2 * (N : ℝ) * m.re * x := by simp [mul_assoc]
    rw [hre]
    have hnn : 0 ≤ 2 * (N : ℝ) * m.re * x := mul_nonneg (mul_nonneg (by positivity) hm.le) hx.le
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hdecomp (N : ℕ) : ∫ x in Ioi (0 : ℝ), F x =
      (1 / (2 * m)) * (∑ k ∈ Finset.range N, (1 / (u + k) - 1 / (v + k))) +
        ∫ x in Ioi (0 : ℝ), exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x := by
    have hrem_int : IntegrableOn (fun x : ℝ ↦ exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x) (Ioi 0) :=
      hF_int.norm.mono' (((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioi).mul hF_int.aestronglyMeasurable) (hrem_bound N)
    let g : ℕ → ℝ → ℂ := fun k x ↦
      exp (-(2 * m * (u + k)) * (x : ℂ)) - exp (-(2 * m * (v + k)) * (x : ℂ))
    have hsum_int : IntegrableOn (fun x : ℝ ↦ ∑ k ∈ Finset.range N, g k x) (Ioi 0) :=
      integrable_finsetSum (Finset.range N) fun k _ ↦ (htu k).1.sub (htv k).1
    have hpt : ∀ x ∈ Ioi (0 : ℝ), F x =
        (∑ k ∈ Finset.range N, g k x) + exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x := fun x hx ↦ by
      set q : ℂ := exp (-2 * m * (x : ℂ))
      have hq1 : q ≠ 1 := fun hq ↦ by
        have hnorm : ‖q‖ < 1 := by
          rw [norm_exp]
          have : (-2 * m * (x : ℂ)).re = -2 * m.re * x := by simp [mul_assoc]
          rw [this]; exact Real.exp_lt_one_iff.mpr (by nlinarith [mem_Ioi.mp hx])
        rw [hq, norm_one] at hnorm; exact lt_irrefl 1 hnorm
      have hgeom : (1 - q)⁻¹ = (∑ k ∈ Finset.range N, q ^ k) + q ^ N * (1 - q)⁻¹ := by
        rw [geom_sum_eq hq1]
        have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
        have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
        field_simp [h1q, hq1']; ring
      have hqN : q ^ N = exp (-2 * (N : ℂ) * m * (x : ℂ)) := by
        rw [← exp_natCast_mul]; congr 1; ring
      have hFx : F x = (exp (-(α + m - μ) * (x : ℂ)) - exp (-(α + m + μ) * (x : ℂ))) * (1 - q)⁻¹ :=
        exp_neg_mul_sinh_div_sinh_eq_exp_ratio.trans (div_eq_mul_inv _ _)
      calc F x = (exp (-(α + m - μ) * (x : ℂ)) - exp (-(α + m + μ) * (x : ℂ))) *
              ((∑ k ∈ Finset.range N, q ^ k) + q ^ N * (1 - q)⁻¹) :=
            hFx.trans (congr_arg _ hgeom)
        _ = (exp (-(α + m - μ) * (x : ℂ)) - exp (-(α + m + μ) * (x : ℂ))) *
              (∑ k ∈ Finset.range N, q ^ k) + exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x := by
            rw [mul_add, hqN, hFx]; ring
        _ = (∑ k ∈ Finset.range N, g k x) + exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hqk : q ^ k = exp (-2 * (k : ℂ) * m * (x : ℂ)) := by
              rw [← exp_natCast_mul]; congr 1; ring
            dsimp only [g]
            rw [hqk, sub_mul, ← exp_add, ← exp_add]
            congr 1 <;> congr 1
            · rw [← hu_eq]; ring
            · rw [← hv_eq]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hsum_int hrem_int,
      integral_finsetSum (Finset.range N) (f := g) fun k _ ↦ (htu k).1.sub (htv k).1]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [integral_sub (htu k).1 (htv k).1, (htu k).2, (htv k).2, mul_sub]
  have hrem_tend : Tendsto
      (fun N : ℕ ↦ ∫ x in Ioi (0 : ℝ), exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x) atTop (𝓝 0) := by
    have hdct := tendsto_integral_of_dominated_convergence
      (F := fun (N : ℕ) (x : ℝ) ↦ exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x)
      (f := fun _ : ℝ ↦ (0 : ℂ)) (fun x ↦ ‖F x‖)
      (fun N ↦ ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioi).mul hF_int.aestronglyMeasurable)
      hF_int.norm hrem_bound <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_eq (N : ℕ) : ‖exp (-2 * (N : ℂ) * m * (x : ℂ)) * F x‖ =
            Real.exp (-(2 * m.re * x) * (N : ℝ)) * ‖F x‖ := by
          have hre : (-2 * (N : ℂ) * m * (x : ℂ)).re = -2 * (N : ℝ) * m.re * x := by
            simp [mul_assoc]
          rw [norm_mul, norm_exp, hre]; congr 2; ring
        simp_rw [hnorm_eq]
        have hrate : 0 < 2 * m.re * x := mul_pos (mul_pos zero_lt_two hm) hx
        have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (-(2 * m.re * x) * (N : ℝ))) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
            (neg_lt_zero.mpr hrate) tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl
        simpa using hexp0.mul_const ‖F x‖
    simpa using hdct
  have hsum_tend : Tendsto
      (fun N : ℕ ↦ (1 / (2 * m)) * ∑ k ∈ Finset.range N, (1 / (u + k) - 1 / (v + k))) atTop
      (𝓝 ((1 / (2 * m)) * (digamma v - digamma u))) := by
    have hrew (N : ℕ) : ∑ k ∈ Finset.range N, (1 / (u + k) - 1 / (v + k)) =
        (∑ k ∈ Finset.range N, (1 / ((k : ℂ) + 1) - 1 / (v + k))) -
          ∑ k ∈ Finset.range N, (1 / ((k : ℂ) + 1) - 1 / (u + k)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hrew]
    have hdiff := ((summable_gaussSeries v).hasSum.tendsto_sum_nat.sub
      (summable_gaussSeries u).hasSum.tendsto_sum_nat).const_mul (1 / (2 * m))
    convert hdiff using 2
    rw [digamma_eq_gaussSeries hv_reg, digamma_eq_gaussSeries hu_reg]; ring
  have h0 := hsum_tend.add hrem_tend
  rw [add_zero] at h0
  exact tendsto_nhds_unique tendsto_const_nhds (h0.congr fun N ↦ (hdecomp N).symm)

private lemma cosh_div_cosh_eq_sinh_sum {b β : ℂ} {x : ℝ} (hb : 0 < b.re) (hx : 0 < x) :
    cosh (β * (x : ℂ)) / cosh (b * (x : ℂ)) =
      sinh ((b + β) * (x : ℂ)) / sinh (2 * b * (x : ℂ)) +
        sinh ((b - β) * (x : ℂ)) / sinh (2 * b * (x : ℂ)) := by
  have hsb : sinh (b * (x : ℂ)) ≠ 0 := sinh_mul_ofReal_ne_zero hb hx
  have hden : sinh (2 * b * (x : ℂ)) = 2 * sinh (b * (x : ℂ)) * cosh (b * (x : ℂ)) := by
    rw [show 2 * b * (x : ℂ) = 2 * (b * (x : ℂ)) by ring, sinh_two_mul]
  have hnum : sinh ((b + β) * (x : ℂ)) + sinh ((b - β) * (x : ℂ)) =
      2 * sinh (b * (x : ℂ)) * cosh (β * (x : ℂ)) := by
    rw [add_mul, sub_mul, sinh_add, sinh_sub]; ring
  rw [← add_div, hnum, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hsb)]

/-- Integrability of the hyperbolic cosine ratio Laplace integrand
$x \mapsto e^{-\alpha x} \cosh(\beta x)/\cosh(b x)$ on $(0, \infty)$ for $\mathrm{Re}(b) > 0$,
$\mathrm{Re}(\alpha + b - \beta) > 0$, and $\mathrm{Re}(\alpha + b + \beta) > 0$. -/
theorem integrableOn_exp_neg_mul_cosh_div_cosh {α b β : ℂ} (hb : 0 < b.re)
    (h1 : 0 < (α + b - β).re) (h2 : 0 < (α + b + β).re) :
    IntegrableOn (fun x : ℝ ↦ exp (-α * (x : ℂ)) * (cosh (β * (x : ℂ)) / cosh (b * (x : ℂ))))
      (Ioi 0) := by
  have h2b : 0 < (2 * b).re := by simp; linarith
  have h2a : 0 < (α + 2 * b + (b + β)).re := by
    have h2b_re : (2 * b).re = 2 * b.re := by simp
    rw [show α + 2 * b + (b + β) = (α + b + β) + 2 * b by ring, add_re, h2b_re]; linarith
  have h2b' : 0 < (α + 2 * b + (b - β)).re := by
    have h2b_re : (2 * b).re = 2 * b.re := by simp
    rw [show α + 2 * b + (b - β) = (α + b - β) + 2 * b by ring, add_re, h2b_re]; linarith
  have ha1 := integrableOn_exp_neg_mul_sinh_div_sinh (α := α) (μ := b + β) (m := 2 * b) h2b
    (by rw [show α + 2 * b - (b + β) = α + b - β by ring]; exact h1) h2a
  have ha2 := integrableOn_exp_neg_mul_sinh_div_sinh (α := α) (μ := b - β) (m := 2 * b) h2b
    (by rw [show α + 2 * b - (b - β) = α + b + β by ring]; exact h2) h2b'
  refine (ha1.add ha2).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  rw [← mul_add, cosh_div_cosh_eq_sinh_sum hb hx]

/-- Four-digamma evaluation of the hyperbolic cosine ratio Laplace integral: for
$\mathrm{Re}(b) > 0$, $\mathrm{Re}(\alpha + b - \beta) > 0$, and
$\mathrm{Re}(\alpha + b + \beta) > 0$,
$$\int_0^\infty e^{-\alpha x}\frac{\cosh(\beta x)}{\cosh(b x)}\,dx
  = \frac{1}{4b}\left(\psi\left(\frac{3}{4} + \frac{\alpha + \beta}{4b}\right)
    - \psi\left(\frac{1}{4} + \frac{\alpha - \beta}{4b}\right)
    + \psi\left(\frac{3}{4} + \frac{\alpha - \beta}{4b}\right)
    - \psi\left(\frac{1}{4} + \frac{\alpha + \beta}{4b}\right)\right).$$ -/
theorem integral_exp_neg_mul_cosh_div_cosh {α b β : ℂ} (hb : 0 < b.re)
    (h1 : 0 < (α + b - β).re) (h2 : 0 < (α + b + β).re) :
    ∫ x in Ioi (0 : ℝ), exp (-α * (x : ℂ)) * (cosh (β * (x : ℂ)) / cosh (b * (x : ℂ))) =
      (1 / (4 * b)) *
        (digamma (3 / 4 + (α + β) / (4 * b)) - digamma (1 / 4 + (α - β) / (4 * b)) +
          digamma (3 / 4 + (α - β) / (4 * b)) - digamma (1 / 4 + (α + β) / (4 * b))) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have h2b : 0 < (2 * b).re := by simp; linarith
  have h2b_re : (2 * b).re = 2 * b.re := by simp
  have h1a : 0 < (α + 2 * b - (b + β)).re := by
    rw [show α + 2 * b - (b + β) = α + b - β by ring]; exact h1
  have h2a : 0 < (α + 2 * b + (b + β)).re := by
    rw [show α + 2 * b + (b + β) = (α + b + β) + 2 * b by ring, add_re, h2b_re]; linarith
  have h1b : 0 < (α + 2 * b - (b - β)).re := by
    rw [show α + 2 * b - (b - β) = α + b + β by ring]; exact h2
  have h2b' : 0 < (α + 2 * b + (b - β)).re := by
    rw [show α + 2 * b + (b - β) = (α + b - β) + 2 * b by ring, add_re, h2b_re]; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦
        exp (-α * (x : ℂ)) * (sinh ((b + β) * (x : ℂ)) / sinh (2 * b * (x : ℂ))) +
          exp (-α * (x : ℂ)) * (sinh ((b - β) * (x : ℂ)) / sinh (2 * b * (x : ℂ))))
      (fun x hx ↦ by dsimp only; rw [← mul_add, cosh_div_cosh_eq_sinh_sum hb hx]),
    integral_add (integrableOn_exp_neg_mul_sinh_div_sinh h2b h1a h2a)
      (integrableOn_exp_neg_mul_sinh_div_sinh h2b h1b h2b'),
    integral_exp_neg_mul_sinh_div_sinh h2b h1a h2a,
    integral_exp_neg_mul_sinh_div_sinh h2b h1b h2b']
  rw [show 1 / 2 + (α + (b + β)) / (2 * (2 * b)) = 3 / 4 + (α + β) / (4 * b) by
        field_simp [hb0]; ring,
    show 1 / 2 + (α - (b + β)) / (2 * (2 * b)) = 1 / 4 + (α - β) / (4 * b) by
        field_simp [hb0]; ring,
    show 1 / 2 + (α + (b - β)) / (2 * (2 * b)) = 3 / 4 + (α - β) / (4 * b) by
        field_simp [hb0]; ring,
    show 1 / 2 + (α - (b - β)) / (2 * (2 * b)) = 1 / 4 + (α + β) / (4 * b) by
        field_simp [hb0]; ring]
  field_simp [hb0]; ring

end Complex

namespace Real

/-- Real integrability of $x \mapsto e^{-\alpha x}\sinh(\mu x)/\sinh(m x)$ on $(0, \infty)$ for
$m > 0$, $\alpha + m - \mu > 0$, and $\alpha + m + \mu > 0$. -/
theorem integrableOn_exp_neg_mul_sinh_div_sinh {α μ m : ℝ} (hm : 0 < m)
    (h1 : 0 < α + m - μ) (h2 : 0 < α + m + μ) :
    IntegrableOn (fun x : ℝ ↦ exp (-α * x) * (sinh (μ * x) / sinh (m * x))) (Ioi 0) := by
  have hc := Complex.integrableOn_exp_neg_mul_sinh_div_sinh (α := (α : ℂ)) (μ := (μ : ℂ))
    (m := (m : ℂ)) (by simpa using hm) (by simpa using h1) (by simpa using h2)
  exact (Complex.reCLM.integrable_comp hc).congr <| Eventually.of_forall fun x ↦ by
    simp only [Complex.reCLM_apply]; norm_cast

/-- **Gradshteyn--Ryzhik 3.541.2** (real form): for $m > 0$, $\alpha + m - \mu > 0$, and
$\alpha + m + \mu > 0$,
$$\int_0^\infty e^{-\alpha x}\frac{\sinh(\mu x)}{\sinh(m x)}\,dx
  = \frac{1}{2m}\left(\psi\left(\frac{1}{2} + \frac{\alpha + \mu}{2m}\right)
    - \psi\left(\frac{1}{2} + \frac{\alpha - \mu}{2m}\right)\right).$$ -/
theorem integral_exp_neg_mul_sinh_div_sinh {α μ m : ℝ} (hm : 0 < m)
    (h1 : 0 < α + m - μ) (h2 : 0 < α + m + μ) :
    ∫ x in Ioi (0 : ℝ), exp (-α * x) * (sinh (μ * x) / sinh (m * x)) =
      (1 / (2 * m)) *
        (digamma (1 / 2 + (α + μ) / (2 * m)) - digamma (1 / 2 + (α - μ) / (2 * m))) := by
  have hint := Complex.integrableOn_exp_neg_mul_sinh_div_sinh (α := (α : ℂ)) (μ := (μ : ℂ))
    (m := (m : ℂ)) (by simpa using hm) (by simpa using h1) (by simpa using h2)
  have hval := congr_arg Complex.re
    (Complex.integral_exp_neg_mul_sinh_div_sinh (α := (α : ℂ)) (μ := (μ : ℂ))
      (m := (m : ℂ)) (by simpa using hm) (by simpa using h1) (by simpa using h2))
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm] at hval
  convert hval using 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    norm_cast
  · have hrhs : (1 / (2 * (m : ℂ))) *
        (Complex.digamma (1 / 2 + ((α : ℂ) + (μ : ℂ)) / (2 * (m : ℂ))) -
          Complex.digamma (1 / 2 + ((α : ℂ) - (μ : ℂ)) / (2 * (m : ℂ)))) =
        (((1 / (2 * m)) * (digamma (1 / 2 + (α + μ) / (2 * m)) -
          digamma (1 / 2 + (α - μ) / (2 * m))) : ℝ) : ℂ) := by
      push_cast; rw [← Complex.digamma_ofReal, ← Complex.digamma_ofReal]; push_cast; rfl
    rw [hrhs, Complex.ofReal_re]

/-- Real integrability of $x \mapsto e^{-\alpha x}\cosh(\beta x)/\cosh(b x)$ on $(0, \infty)$ for
$b > 0$, $\alpha + b - \beta > 0$, and $\alpha + b + \beta > 0$. -/
theorem integrableOn_exp_neg_mul_cosh_div_cosh {α b β : ℝ} (hb : 0 < b)
    (h1 : 0 < α + b - β) (h2 : 0 < α + b + β) :
    IntegrableOn (fun x : ℝ ↦ exp (-α * x) * (cosh (β * x) / cosh (b * x))) (Ioi 0) := by
  have hc := Complex.integrableOn_exp_neg_mul_cosh_div_cosh (α := (α : ℂ)) (b := (b : ℂ))
    (β := (β : ℂ)) (by simpa using hb) (by simpa using h1) (by simpa using h2)
  exact (Complex.reCLM.integrable_comp hc).congr <| Eventually.of_forall fun x ↦ by
    simp only [Complex.reCLM_apply]; norm_cast

/-- Four-digamma evaluation of the real hyperbolic cosine ratio Laplace integral: for $b > 0$,
$\alpha + b - \beta > 0$, and $\alpha + b + \beta > 0$,
$$\int_0^\infty e^{-\alpha x}\frac{\cosh(\beta x)}{\cosh(b x)}\,dx
  = \frac{1}{4b}\left(\psi\left(\frac{3}{4} + \frac{\alpha + \beta}{4b}\right)
    - \psi\left(\frac{1}{4} + \frac{\alpha - \beta}{4b}\right)
    + \psi\left(\frac{3}{4} + \frac{\alpha - \beta}{4b}\right)
    - \psi\left(\frac{1}{4} + \frac{\alpha + \beta}{4b}\right)\right).$$ -/
theorem integral_exp_neg_mul_cosh_div_cosh {α b β : ℝ} (hb : 0 < b)
    (h1 : 0 < α + b - β) (h2 : 0 < α + b + β) :
    ∫ x in Ioi (0 : ℝ), exp (-α * x) * (cosh (β * x) / cosh (b * x)) =
      (1 / (4 * b)) *
        (digamma (3 / 4 + (α + β) / (4 * b)) - digamma (1 / 4 + (α - β) / (4 * b)) +
          digamma (3 / 4 + (α - β) / (4 * b)) - digamma (1 / 4 + (α + β) / (4 * b))) := by
  have hint := Complex.integrableOn_exp_neg_mul_cosh_div_cosh (α := (α : ℂ)) (b := (b : ℂ))
    (β := (β : ℂ)) (by simpa using hb) (by simpa using h1) (by simpa using h2)
  have hval := congr_arg Complex.re
    (Complex.integral_exp_neg_mul_cosh_div_cosh (α := (α : ℂ)) (b := (b : ℂ))
      (β := (β : ℂ)) (by simpa using hb) (by simpa using h1) (by simpa using h2))
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm] at hval
  convert hval using 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    norm_cast
  · have hrhs : (1 / (4 * (b : ℂ))) *
        (Complex.digamma (3 / 4 + ((α : ℂ) + (β : ℂ)) / (4 * (b : ℂ))) -
          Complex.digamma (1 / 4 + ((α : ℂ) - (β : ℂ)) / (4 * (b : ℂ))) +
          Complex.digamma (3 / 4 + ((α : ℂ) - (β : ℂ)) / (4 * (b : ℂ))) -
          Complex.digamma (1 / 4 + ((α : ℂ) + (β : ℂ)) / (4 * (b : ℂ)))) =
        (((1 / (4 * b)) *
          (digamma (3 / 4 + (α + β) / (4 * b)) - digamma (1 / 4 + (α - β) / (4 * b)) +
            digamma (3 / 4 + (α - β) / (4 * b)) -
            digamma (1 / 4 + (α + β) / (4 * b))) : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.digamma_ofReal, ← Complex.digamma_ofReal,
        ← Complex.digamma_ofReal, ← Complex.digamma_ofReal]
      push_cast; rfl
    rw [hrhs, Complex.ofReal_re]

/-- Sharpness of the condition $\alpha + b + \beta > 0$: whenever $b > 0$ and
$\alpha + b + \beta \le 0$ (even if $\alpha + b - \beta > 0$, e.g. $\alpha = 1, b = 1, \beta = -3$),
$x \mapsto e^{-\alpha x}\cosh(\beta x)/\cosh(b x)$ is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_exp_neg_mul_cosh_div_cosh_of_add_le_zero {α b β : ℝ} (hb : 0 < b)
    (hle : α + b + β ≤ 0) :
    ¬ IntegrableOn (fun x : ℝ ↦ exp (-α * x) * (cosh (β * x) / cosh (b * x))) (Ioi 0) := by
  intro hint
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioi 0) := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_of_nonneg (by norm_num)]
    have hcb_le : cosh (b * x) ≤ exp (b * x) := by
      rw [cosh_eq]; linarith [exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx] : -(b * x) ≤ b * x)]
    have hcβ_ge : exp (-β * x) / 2 ≤ cosh (β * x) := by
      rw [cosh_eq, show -β * x = -(β * x) by ring]; linarith [exp_pos (β * x)]
    have hexp_ge : 1 ≤ exp (-(α + b + β) * x) := one_le_exp (by nlinarith [mem_Ioi.mp hx])
    calc (1 / 2 : ℝ) ≤ (1 / 2) * exp (-(α + b + β) * x) := by linarith
      _ = exp (-α * x) * ((exp (-β * x) / 2) / exp (b * x)) := by
          rw [show -(α + b + β) * x = -α * x + (-β * x - b * x) by ring, exp_add, exp_sub]; ring
      _ ≤ exp (-α * x) * (cosh (β * x) / cosh (b * x)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (cosh_pos _).le hcβ_ge (cosh_pos _) hcb_le)
            (exp_nonneg _)
  rw [integrableOn_const_iff] at hconst
  rcases hconst with hzero | hfin
  · norm_num at hzero
  · exact absurd hfin (by simp)

/-- Sharpness of the condition $\alpha + b - \beta > 0$: whenever $b > 0$ and
$\alpha + b - \beta \le 0$, $x \mapsto e^{-\alpha x}\cosh(\beta x)/\cosh(b x)$ is not integrable on
$(0, \infty)$. -/
theorem not_integrableOn_exp_neg_mul_cosh_div_cosh_of_sub_le_zero {α b β : ℝ} (hb : 0 < b)
    (hle : α + b - β ≤ 0) :
    ¬ IntegrableOn (fun x : ℝ ↦ exp (-α * x) * (cosh (β * x) / cosh (b * x))) (Ioi 0) := by
  have hneg := not_integrableOn_exp_neg_mul_cosh_div_cosh_of_add_le_zero (α := α) hb (β := -β)
    (by linarith)
  simpa only [neg_mul, cosh_neg] using hneg

end Real
