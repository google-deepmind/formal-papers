module

public import PaperLib.Probability.GaussianTail.LogConcavity

import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cubic Moment Inversion for Gaussian Tails (Bentkus–Kalosha–van Zuijlen Lemma)

This module formalizes the cubic ($\alpha = 3$) moment-inversion inequality for real Gaussian
distributions (Lemma 1.1 of Bentkus, Kalosha, and van Zuijlen, 2006), building directly on the
strict log-concavity of `ProbabilityTheory.gaussianQ` from
`PaperLib.Probability.GaussianTail.LogConcavity`.

For a standard normal variable $Y \sim \mathcal{N}(0, 1)$, strict concavity of $\log Q$ yields the
global exponential tangent envelope $Q(u) \le Q(x)\,\exp\bigl((\log Q)'(x)(u - x)\bigr)$. Writing
the shifted cubic call expectation $\mathbb{E}[(Y - h)_+^3]$ as the layer-cake integral
$\int_h^\infty 3(u - h)^2 Q(u)\,\mathrm{d}u$ and choosing the explicit threshold
$h^*(x) = x + 3 / (\log Q)'(x) < x$ yields
$$
  \inf_{h < x} \frac{\mathbb{E}[(Y - h)_+^3]}{(x - h)^3} \le \frac{2 e^3}{9}\,Q(x).
$$
We extend this bound via standardization (and an explicit three-regime Dirac analysis at zero
variance) to arbitrary random variables $Z \sim \mathcal{N}(m, v)$ on general probability spaces,
derive both the infimum form and the centered symmetric $|Z|$-tail bound for $m = 0, x \ge 0$, and
verify non-vacuity, failure of unshifted ($h = 0$) Markov at $x = 1$, and sharpness of the
prefactor against $1$ and $2$.

## Main declarations

- `ProbabilityTheory.logGaussianQ_le_add_logGaussianQDeriv_mul`,
  `ProbabilityTheory.gaussianQ_le_mul_exp_logGaussianQDeriv`,
  `ProbabilityTheory.gaussianQ_lt_mul_exp_logGaussianQDeriv`: global log-concavity tangent upper
  bounds for `ProbabilityTheory.logGaussianQ` and `ProbabilityTheory.gaussianQ`.
- `ProbabilityTheory.integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integrableOn_Ioi_three_mul_sq_mul_gaussianQ`,
  `ProbabilityTheory.integral_posPart_sub_pow_three_gaussianReal_eq`: integrability of
  $(Z - h)_+^3$ under arbitrary Gaussian laws and Tonelli layer-cake representation of
  $\mathbb{E}_{Y \sim \mathcal{N}(0, 1)}[(Y - h)_+^3]$.
- `ProbabilityTheory.integrableOn_Ioi_three_mul_sq_mul_exp_neg`,
  `ProbabilityTheory.integral_Ioi_three_mul_sq_mul_exp_neg`,
  `ProbabilityTheory.integral_posPart_sub_cube_div_le_gaussianQ`,
  `ProbabilityTheory.exists_lt_integral_posPart_sub_cube_div_le_gaussianReal_zero_one`: exact
  exponential-polynomial integral $\int_h^\infty 3(u - h)^2 e^{-\lambda(u - h)}\,\mathrm{d}u
  = 6/\lambda^3$ and the standard Gaussian cubic inversion theorem.
- `ProbabilityTheory.exists_lt_integral_posPart_sub_cube_div_le_gaussianReal`,
  `ProbabilityTheory.bddBelow_integral_posPart_sub_cube_div`,
  `ProbabilityTheory.sInf_integral_posPart_sub_cube_div_le_gaussianReal`: general Gaussian cubic
  inversion theorem for arbitrary `HasLaw Z (gaussianReal m v) P` (covering both $v > 0$ and
  $v = 0$) and its infimum formulation.
- `ProbabilityTheory.exists_lt_integral_even_cubic_div_le_gaussianReal`,
  `ProbabilityTheory.bddBelow_integral_even_cubic_div`,
  `ProbabilityTheory.sInf_integral_even_cubic_div_le_gaussianReal`: symmetric centered Gaussian
  cubic inversion theorems for $|Z|$ and $x \ge 0$ with $f_h(t) = (t - h)_+^3 + (-t - h)_+^3$.
- `ProbabilityTheory.exists_nontrivial_cubicInversion_witness`,
  `ProbabilityTheory.cubicInversion_markov_zero_fails_at_one`,
  `ProbabilityTheory.not_exists_lt_cubicInversion_const_one`,
  `ProbabilityTheory.sInf_even_cubic_div_dirac_zero_eq_two`: non-vacuity witness at $x = 1$,
  failure of the unshifted $h = 0$ cubic Markov bound at $x = 1$, impossibility of prefactor $1$
  for $\mathcal{N}(1, 0)$ at $x = 0$, and exact infimum $2$ for the symmetric Dirac mass at $0$.

## References

* Tomas Juškevičius, Matas Šileikis, *Concentration inequalities for vector-valued martingales*,
  arXiv:2610.31449 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

/-! ### Global log-concavity tangent bound for the Gaussian tail -/

/-- Global concave tangent upper bound for `ProbabilityTheory.logGaussianQ`:
for all $u, x \in \mathbb{R}$, $\log Q(u) \le \log Q(x) + (\log Q)'(x)\,(u - x)$. -/
theorem logGaussianQ_le_add_logGaussianQDeriv_mul (u x : ℝ) :
    logGaussianQ u ≤ logGaussianQ x + logGaussianQDeriv x * (u - x) := by
  rcases lt_trichotomy u x with hux | rfl | hxu
  · have hslope := strictConcaveOn_logGaussianQ.concaveOn.le_slope_of_hasDerivAt
      (Set.mem_univ u) (Set.mem_univ x) hux (hasDerivAt_logGaussianQ x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hux)] at hslope
    linarith
  · simp
  · have hslope := strictConcaveOn_logGaussianQ.concaveOn.slope_le_of_hasDerivAt
      (Set.mem_univ x) (Set.mem_univ u) hxu (hasDerivAt_logGaussianQ x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxu)] at hslope
    linarith

/-- Global log-concavity tangent upper bound for `ProbabilityTheory.gaussianQ`:
for all $u, x \in \mathbb{R}$, $Q(u) \le Q(x)\,\exp\bigl((\log Q)'(x)\,(u - x)\bigr)$. -/
theorem gaussianQ_le_mul_exp_logGaussianQDeriv (u x : ℝ) :
    gaussianQ u ≤ gaussianQ x * Real.exp (logGaussianQDeriv x * (u - x)) := by
  have h := Real.exp_le_exp.mpr (logGaussianQ_le_add_logGaussianQDeriv_mul u x)
  rwa [Real.exp_add, exp_logGaussianQ, exp_logGaussianQ] at h

/-- Strict log-concavity tangent upper bound for `ProbabilityTheory.gaussianQ` away from $x$:
for all $u \ne x$, $Q(u) < Q(x)\,\exp\bigl((\log Q)'(x)\,(u - x)\bigr)$. -/
theorem gaussianQ_lt_mul_exp_logGaussianQDeriv {u x : ℝ} (hux : u ≠ x) :
    gaussianQ u < gaussianQ x * Real.exp (logGaussianQDeriv x * (u - x)) := by
  have hlog : logGaussianQ u < logGaussianQ x + logGaussianQDeriv x * (u - x) := by
    rcases lt_or_gt_of_ne hux with hlt | hgt
    · have hslope := strictConcaveOn_logGaussianQ.lt_slope_of_hasDerivAt
        (Set.mem_univ u) (Set.mem_univ x) hlt (hasDerivAt_logGaussianQ x)
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hslope
      linarith
    · have hslope := strictConcaveOn_logGaussianQ.slope_lt_of_hasDerivAt
        (Set.mem_univ x) (Set.mem_univ u) hgt (hasDerivAt_logGaussianQ x)
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hslope
      linarith
  have h := Real.exp_lt_exp.mpr hlog
  rwa [Real.exp_add, exp_logGaussianQ, exp_logGaussianQ] at h

/-! ### Cubic positive-part integrability and Tonelli layer-cake representation -/

/-- For any real Gaussian random variable $Z \sim \mathcal{N}(m, v)$ and any shift
$h \in \mathbb{R}$, the shifted cubic positive part $\max(Z - h, 0)^3$ is integrable. -/
theorem integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal m v) P) (h : ℝ) :
    Integrable (fun ω ↦ max (Z ω - h) 0 ^ 3) P := by
  have hid : MemLp (id : ℝ → ℝ) ((3 : ℕ) : ℝ≥0∞) (gaussianReal m v) := by
    simpa using memLp_id_gaussianReal' (μ := m) (v := v) (3 : ℕ) (by simp)
  have hpow : Integrable (fun y : ℝ ↦ ‖y‖ ^ 3) (gaussianReal m v) :=
    hid.integrable_norm_pow (by norm_num)
  have hdom : Integrable (fun y : ℝ ↦ 4 * (‖y‖ ^ 3 + |h| ^ 3)) (gaussianReal m v) :=
    (hpow.add (integrable_const (|h| ^ 3))).const_mul 4
  have hpos : Integrable (fun y : ℝ ↦ max (y - h) 0 ^ 3) (gaussianReal m v) := by
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) 3), Real.norm_eq_abs]
    have hle : max (y - h) 0 ≤ |y| + |h| :=
      max_le ((le_abs_self _).trans ((abs_sub y h).trans (by linarith [abs_nonneg h])))
        (by positivity)
    have hcube : max (y - h) 0 ^ 3 ≤ (|y| + |h|) ^ 3 :=
      pow_le_pow_left₀ (le_max_right _ _) hle 3
    have hfour : (|y| + |h|) ^ 3 ≤ 4 * (|y| ^ 3 + |h| ^ 3) := by
      nlinarith [mul_nonneg (sq_nonneg (|y| - |h|)) (add_nonneg (abs_nonneg y) (abs_nonneg h))]
    exact hcube.trans hfour
  exact hZ.integrable_comp hpos

private lemma setLIntegral_Ioi_ite_three_mul_sq (h y : ℝ) :
    ∫⁻ u in Set.Ioi h, (if u < y then ENNReal.ofReal (3 * (u - h) ^ 2) else 0) =
      ENNReal.ofReal (max (y - h) 0 ^ 3) := by
  rcases le_or_gt y h with hyh | hhy
  · rw [max_eq_right (sub_nonpos.mpr hyh), zero_pow (by norm_num), ENNReal.ofReal_zero]
    have hae : (fun u : ℝ ↦ if u < y then ENNReal.ofReal (3 * (u - h) ^ 2) else 0) =ᵐ[
        volume.restrict (Set.Ioi h)] 0 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (hyh.trans hu.le))
    rw [lintegral_congr_ae hae]
    simp only [Pi.zero_apply, lintegral_zero]
  · have hae : (fun u : ℝ ↦ if u < y then ENNReal.ofReal (3 * (u - h) ^ 2) else 0) =ᵐ[
        volume.restrict (Set.Ioi h)]
        (Set.Ioo h y).indicator (fun u ↦ ENNReal.ofReal (3 * (u - h) ^ 2)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : h < u) ↦ ?_
      by_cases huy : u < y
      · simp [Set.mem_Ioo.mpr ⟨hu, huy⟩, huy]
      · simp [huy, Set.mem_Ioo]
    rw [lintegral_congr_ae hae, setLIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, restrict_Ioo_eq_restrict_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
        (ae_of_all _ fun _ ↦ by positivity),
      ← intervalIntegral.integral_of_le hhy.le]
    have hderiv : ∀ u ∈ Set.uIcc h y, HasDerivAt (fun t : ℝ ↦ (t - h) ^ 3)
        (3 * (u - h) ^ 2) u := fun u _ ↦ by
      refine (((hasDerivAt_id' u).sub_const h).pow 3).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) h y), sub_self, zero_pow (by norm_num),
      sub_zero, max_eq_left (sub_nonneg.mpr hhy.le)]

private lemma lintegral_posPart_sub_pow_three_gaussianReal_eq (h : ℝ) :
    ∫⁻ y, ENNReal.ofReal (max (y - h) 0 ^ 3) ∂gaussianReal 0 1 =
      ∫⁻ u in Set.Ioi h, ENNReal.ofReal (3 * (u - h) ^ 2 * gaussianQ u) := by
  have hrewrite :
      (fun y : ℝ ↦ ENNReal.ofReal (max (y - h) 0 ^ 3)) =
        fun y : ℝ ↦ ∫⁻ u in Set.Ioi h,
          (if u < y then ENNReal.ofReal (3 * (u - h) ^ 2) else 0) :=
    funext fun y ↦ (setLIntegral_Ioi_ite_three_mul_sq h y).symm
  rw [hrewrite]
  have hm : AEMeasurable
      (Function.uncurry fun y u : ℝ ↦
        if u < y then ENNReal.ofReal (3 * (u - h) ^ 2) else 0)
      ((gaussianReal 0 1).prod (volume.restrict (Set.Ioi h))) := by
    refine (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (by fun_prop) measurable_const).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hind :
      (fun y : ℝ ↦ if u < y then ENNReal.ofReal (3 * (u - h) ^ 2) else 0) =
        (Set.Ioi u).indicator (fun _ ↦ ENNReal.ofReal (3 * (u - h) ^ 2)) := by
    funext y
    by_cases huy : u < y
    · simp [Set.mem_Ioi.mpr huy, huy]
    · simp [huy]
  rw [hind, lintegral_indicator_const measurableSet_Ioi,
    ← ofReal_measureReal (measure_ne_top (gaussianReal 0 1) _),
    ← gaussianQ_eq_measureReal_Ioi, ← ENNReal.ofReal_mul (by positivity)]

/-- For every $h \in \mathbb{R}$, the layer-cake integrand $u \mapsto 3(u - h)^2 Q(u)$ is
Lebesgue integrable on $(h, \infty)$. -/
theorem integrableOn_Ioi_three_mul_sq_mul_gaussianQ (h : ℝ) :
    IntegrableOn (fun u : ℝ ↦ 3 * (u - h) ^ 2 * gaussianQ u) (Set.Ioi h) := by
  have hint_lhs : Integrable (fun y : ℝ ↦ max (y - h) 0 ^ 3) (gaussianReal 0 1) :=
    integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal HasLaw.id h
  have hlt_top : ∫⁻ u in Set.Ioi h, ENNReal.ofReal (3 * (u - h) ^ 2 * gaussianQ u) < ⊤ := by
    rw [← lintegral_posPart_sub_pow_three_gaussianReal_eq,
      ← ofReal_integral_eq_lintegral_ofReal hint_lhs
        (ae_of_all _ fun y ↦ pow_nonneg (le_max_right _ _) 3)]
    exact ENNReal.ofReal_lt_top
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun u ↦ ?_) hlt_top
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (by positivity) (gaussianQ_nonneg u))]

/-- **Cubic layer-cake identity for the standard Gaussian**: for every $h \in \mathbb{R}$,
$\mathbb{E}_{Y \sim \mathcal{N}(0, 1)}[(Y - h)_+^3] =
\int_h^\infty 3(u - h)^2 Q(u)\,\mathrm{d}u$. -/
theorem integral_posPart_sub_pow_three_gaussianReal_eq (h : ℝ) :
    ∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 0 1 =
      ∫ u in Set.Ioi h, 3 * (u - h) ^ 2 * gaussianQ u := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ pow_nonneg (le_max_right _ _) 3)
      (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ mul_nonneg (by positivity) (gaussianQ_nonneg u)) (by fun_prop),
    lintegral_posPart_sub_pow_three_gaussianReal_eq]

/-! ### Exponential-polynomial evaluation and standard Gaussian cubic inversion -/

private noncomputable def cubicExpAntideriv (h lam u : ℝ) : ℝ :=
  -(3 * (u - h) ^ 2 * lam ^ 2 + 6 * (u - h) * lam + 6) / lam ^ 3 * Real.exp (-lam * (u - h))

private lemma hasDerivAt_cubicExpAntideriv (h : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    HasDerivAt (cubicExpAntideriv h lam) (3 * (u - h) ^ 2 * Real.exp (-lam * (u - h))) u := by
  have hpoly :
      HasDerivAt (fun t : ℝ ↦ -(3 * (t - h) ^ 2 * lam ^ 2 + 6 * (t - h) * lam + 6) / lam ^ 3)
        (-(3 * (2 * (u - h) ^ 1 * 1) * lam ^ 2 + 6 * 1 * lam) / lam ^ 3) u := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - h) ^ 2) (2 * (u - h) ^ 1 * 1) u :=
      ((hasDerivAt_id' u).sub_const h).pow 2
    have hlin : HasDerivAt (fun t : ℝ ↦ t - h) 1 u := (hasDerivAt_id' u).sub_const h
    exact (((((hsq.const_mul 3).mul_const (lam ^ 2)).fun_add
      ((hlin.const_mul 6).mul_const lam)).add_const 6).fun_neg).div_const (lam ^ 3)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * (t - h)))
      (-lam * Real.exp (-lam * (u - h))) u := by
    have harg : HasDerivAt (fun t : ℝ ↦ -lam * (t - h)) (-lam) u := by
      simpa using ((hasDerivAt_id' u).sub_const h).const_mul (-lam)
    exact harg.exp.congr_deriv (by ring)
  refine (hpoly.fun_mul hexp).congr_deriv ?_
  field_simp [hlam]
  ring

private lemma tendsto_cubicExpAntideriv_atTop (h : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (cubicExpAntideriv h lam) atTop (𝓝 0) := by
  have hsub : Tendsto (fun u : ℝ ↦ u - h) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + h, fun u hu ↦ by linarith⟩
  have harg : Tendsto (fun u : ℝ ↦ lam * (u - h)) atTop atTop :=
    hsub.const_mul_atTop hlam
  have h2 : Tendsto (fun u : ℝ ↦ (lam * (u - h)) ^ 2 * Real.exp (-(lam * (u - h)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp harg
  have h1 : Tendsto (fun u : ℝ ↦ (lam * (u - h)) ^ 1 * Real.exp (-(lam * (u - h)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp harg
  have h0 : Tendsto (fun u : ℝ ↦ (lam * (u - h)) ^ 0 * Real.exp (-(lam * (u - h)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp harg
  have hsum :
      Tendsto
        (fun u : ℝ ↦
          -(3 / lam ^ 3) * ((lam * (u - h)) ^ 2 * Real.exp (-(lam * (u - h)))) -
            (6 / lam ^ 3) * ((lam * (u - h)) ^ 1 * Real.exp (-(lam * (u - h)))) -
            (6 / lam ^ 3) * ((lam * (u - h)) ^ 0 * Real.exp (-(lam * (u - h)))))
        atTop (𝓝 (-(3 / lam ^ 3) * 0 - (6 / lam ^ 3) * 0 - (6 / lam ^ 3) * 0)) :=
    ((tendsto_const_nhds.mul h2).sub (tendsto_const_nhds.mul h1)).sub (tendsto_const_nhds.mul h0)
  simp only [mul_zero, sub_zero] at hsum
  refine hsum.congr fun u ↦ ?_
  dsimp only [cubicExpAntideriv]
  rw [show -lam * (u - h) = -(lam * (u - h)) by ring]
  field_simp [hlam.ne']
  ring

/-- For every $h \in \mathbb{R}$ and $\lambda > 0$, the exponential-polynomial kernel
$u \mapsto 3(u - h)^2 e^{-\lambda(u - h)}$ is integrable on $(h, \infty)$. -/
theorem integrableOn_Ioi_three_mul_sq_mul_exp_neg (h : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ ↦ 3 * (u - h) ^ 2 * Real.exp (-lam * (u - h))) (Set.Ioi h) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun u _ ↦ hasDerivAt_cubicExpAntideriv h hlam.ne' u)
    (fun u _ ↦ by positivity)
    (tendsto_cubicExpAntideriv_atTop h hlam)

/-- Exact exponential-polynomial evaluation: for every $h \in \mathbb{R}$ and $\lambda > 0$,
$\int_h^\infty 3(u - h)^2 e^{-\lambda(u - h)}\,\mathrm{d}u = 6 / \lambda^3$. -/
theorem integral_Ioi_three_mul_sq_mul_exp_neg (h : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ u in Set.Ioi h, 3 * (u - h) ^ 2 * Real.exp (-lam * (u - h)) = 6 / lam ^ 3 := by
  have heval := integral_Ioi_of_hasDerivAt_of_nonneg' (a := h)
    (fun u _ ↦ hasDerivAt_cubicExpAntideriv h hlam.ne' u)
    (fun u _ ↦ by positivity)
    (tendsto_cubicExpAntideriv_atTop h hlam)
  rw [heval]
  dsimp only [cubicExpAntideriv]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  field_simp [hlam.ne']
  ring

/-- Explicit-threshold Bentkus–Kalosha–van Zuijlen cubic inversion bound for the standard normal
distribution: at $h = x + 3 / (\log Q)'(x) < x$,
$\mathbb{E}_{Y \sim \mathcal{N}(0, 1)}[(Y - h)_+^3] / (x - h)^3 \le \frac{2 e^3}{9}\,Q(x)$. -/
theorem integral_posPart_sub_cube_div_le_gaussianQ (x : ℝ) :
    (∫ y, max (y - (x + 3 / logGaussianQDeriv x)) 0 ^ 3 ∂gaussianReal 0 1) /
        (x - (x + 3 / logGaussianQDeriv x)) ^ 3 ≤
      (2 * Real.exp 3 / 9) * gaussianQ x := by
  set lam : ℝ := -logGaussianQDeriv x
  have hlam : 0 < lam := neg_pos.mpr (logGaussianQDeriv_neg x)
  set h : ℝ := x + 3 / logGaussianQDeriv x
  have hh_eq : h = x - 3 / lam := by
    dsimp only [h, lam]
    ring
  have hmono :
      ∫ u in Set.Ioi h, 3 * (u - h) ^ 2 * gaussianQ u ≤
        ∫ u in Set.Ioi h,
          (gaussianQ x * Real.exp 3) * (3 * (u - h) ^ 2 * Real.exp (-lam * (u - h))) := by
    refine setIntegral_mono_on (integrableOn_Ioi_three_mul_sq_mul_gaussianQ h)
      ((integrableOn_Ioi_three_mul_sq_mul_exp_neg h hlam).const_mul _) measurableSet_Ioi
      fun u _ ↦ ?_
    have hq := gaussianQ_le_mul_exp_logGaussianQDeriv u x
    have hexp : logGaussianQDeriv x * (u - x) = 3 + -lam * (u - h) := by
      have hxh : x - h = 3 / lam := by rw [hh_eq]; ring
      rw [show u - x = (u - h) - (x - h) by ring, mul_sub,
        show logGaussianQDeriv x = -lam from by simp [lam], hxh]
      field_simp [hlam.ne']
      ring
    rw [hexp, Real.exp_add] at hq
    have hcoef : 0 ≤ 3 * (u - h) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq hcoef]
  rw [integral_posPart_sub_pow_three_gaussianReal_eq h]
  have hint_rhs :
      ∫ u in Set.Ioi h,
          (gaussianQ x * Real.exp 3) * (3 * (u - h) ^ 2 * Real.exp (-lam * (u - h))) =
        (gaussianQ x * Real.exp 3) * (6 / lam ^ 3) := by
    rw [integral_const_mul, integral_Ioi_three_mul_sq_mul_exp_neg h hlam]
  have hint_le :
      ∫ u in Set.Ioi h, 3 * (u - h) ^ 2 * gaussianQ u ≤
        (gaussianQ x * Real.exp 3) * (6 / lam ^ 3) :=
    hmono.trans_eq hint_rhs
  have hxh : x - h = 3 / lam := by rw [hh_eq]; ring
  have hxh_pos : 0 < (x - h) ^ 3 := pow_pos (by rw [hxh]; positivity) 3
  refine (div_le_div_of_nonneg_right hint_le hxh_pos.le).trans_eq ?_
  rw [hxh]
  field_simp [hlam.ne']
  ring

/-- **Standard Gaussian cubic inversion theorem** (Bentkus–Kalosha–van Zuijlen Lemma 1.1,
$\alpha = 3$): for every $x \in \mathbb{R}$, there exists $h < x$ such that
$\mathbb{E}_{Y \sim \mathcal{N}(0, 1)}[(Y - h)_+^3] / (x - h)^3 \le \frac{2 e^3}{9}\,Q(x)$. -/
theorem exists_lt_integral_posPart_sub_cube_div_le_gaussianReal_zero_one (x : ℝ) :
    ∃ h < x,
      (∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 0 1) / (x - h) ^ 3 ≤
        (2 * Real.exp 3 / 9) * gaussianQ x := by
  refine ⟨x + 3 / logGaussianQDeriv x, ?_, integral_posPart_sub_cube_div_le_gaussianQ x⟩
  have hneg : 3 / logGaussianQDeriv x < 0 :=
    div_neg_of_pos_of_neg (by norm_num) (logGaussianQDeriv_neg x)
  linarith

/-! ### General and symmetric Gaussian cubic inversion theorems -/

private lemma exp_three_gt_125_div_8 : (125 : ℝ) / 8 < Real.exp 3 := by
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
  rw [hexp3]
  have hpow : (5 / 2 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
  linarith [show (5 / 2 : ℝ) ^ 3 = 125 / 8 by norm_num]

private lemma measureReal_Ici_eq_Ioi_of_nullSingleton (μ : Measure ℝ) [NullSingletonClass μ]
    (x : ℝ) : μ.real (Set.Ici x) = μ.real (Set.Ioi x) := by
  have hsing : μ {x} = 0 := measure_singleton x
  have hle1 : μ (Set.Ioi x) ≤ μ (Set.Ici x) := measure_mono Set.Ioi_subset_Ici_self
  have hle2 : μ (Set.Ici x) ≤ μ (Set.Ioi x) := by
    calc
      μ (Set.Ici x) ≤ μ (Set.Ioi x ∪ {x}) := measure_mono fun y (hy : x ≤ y) ↦ by
        rcases lt_or_eq_of_le hy with h | rfl <;> simp [*]
      _ ≤ μ (Set.Ioi x) + μ {x} := measure_union_le _ _
      _ = μ (Set.Ioi x) := by rw [hsing, add_zero]
  rw [measureReal_def, measureReal_def, le_antisymm hle2 hle1]

private lemma measureReal_Ici_gaussianReal_zero_one (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ici x) = gaussianQ x := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [measureReal_Ici_eq_Ioi_of_nullSingleton, gaussianQ_eq_measureReal_Ioi]

/-- **General real Gaussian cubic inversion theorem**: for any random variable $Z$ with law
$\mathcal{N}(m, v)$ ($m \in \mathbb{R}$, $v \ge 0$, including the degenerate Dirac case $v = 0$)
and any threshold $x \in \mathbb{R}$, there exists $h < x$ such that
$\mathbb{E}[(Z - h)_+^3] / (x - h)^3 \le \frac{2 e^3}{9}\,P(Z \ge x)$. -/
theorem exists_lt_integral_posPart_sub_cube_div_le_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal m v) P) (x : ℝ) :
    ∃ h < x,
      (∫ ω, max (Z ω - h) 0 ^ 3 ∂P) / (x - h) ^ 3 ≤
        (2 * Real.exp 3 / 9) * P.real {ω | x ≤ Z ω} := by
  by_cases hv : v = 0
  · subst v
    have hZ_dirac : HasLaw Z (Measure.dirac m) P := by
      simpa only [gaussianReal_zero_var] using hZ
    have hae : Z =ᵐ[P] fun _ ↦ m := hZ_dirac.ae_eq_of_dirac
    have hP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
    have hint_eq : ∀ h : ℝ, ∫ ω, max (Z ω - h) 0 ^ 3 ∂P = max (m - h) 0 ^ 3 := fun h ↦ by
      have hae_pow : (fun ω ↦ max (Z ω - h) 0 ^ 3) =ᵐ[P] fun _ ↦ max (m - h) 0 ^ 3 :=
        hae.mono fun ω hω ↦ by dsimp only; dsimp only at hω; rw [hω]
      rw [integral_congr_ae hae_pow, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, one_mul]
    have htail : P.real {ω | x ≤ Z ω} = if x ≤ m then 1 else 0 := by
      rw [hZ_dirac.measureReal_eq (p := fun y : ℝ ↦ x ≤ y) measurableSet_Ici,
        show {y : ℝ | x ≤ y} = Set.Ici x from rfl,
        measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
      by_cases hxm : x ≤ m <;> simp [hxm]
    have hexp3 := exp_three_gt_125_div_8
    rcases lt_trichotomy x m with hlt | rfl | hgt
    · refine ⟨x - 3 * (m - x), by linarith, ?_⟩
      have h1 : (if x ≤ m then (1 : ℝ) else 0) = 1 := by simp [hlt.le]
      rw [hint_eq, htail, h1, mul_one]
      have hmh : 0 ≤ m - (x - 3 * (m - x)) := by linarith
      rw [max_eq_left hmh]
      have hdiv : (m - (x - 3 * (m - x))) ^ 3 / (x - (x - 3 * (m - x))) ^ 3 = 64 / 27 := by
        have hne : m - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne]
        ring
      linarith
    · refine ⟨x - 1, by linarith, ?_⟩
      have h1 : (if x ≤ x then (1 : ℝ) else 0) = 1 := by simp
      rw [hint_eq, htail, h1, mul_one]
      norm_num
      linarith
    · refine ⟨m, hgt, ?_⟩
      have h0 : (if x ≤ m then (1 : ℝ) else 0) = 0 := by simp [hgt]
      rw [hint_eq, htail, h0, mul_zero]
      simp
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    set s : ℝ := Real.sqrt (v : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
    let Z₀ : Ω → ℝ := fun ω ↦ (Z ω - m) / s
    let x₀ : ℝ := (x - m) / s
    have hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P := by
      have h1 : HasLaw (fun ω ↦ Z ω - m) (gaussianReal 0 v) P := by
        simpa only [sub_self] using gaussianReal_sub_const hZ m
      have h2 := gaussianReal_div_const h1 s
      have hvar : v / NNReal.mk (s ^ 2) (sq_nonneg s) = 1 := by
        apply NNReal.eq
        simp [s, Real.sq_sqrt hv_pos.le, hv_pos.ne']
      simpa only [zero_div, hvar] using h2
    obtain ⟨h₀, hh₀, hbound⟩ :=
      exists_lt_integral_posPart_sub_cube_div_le_gaussianReal_zero_one x₀
    refine ⟨m + s * h₀, ?_, ?_⟩
    · have hm : s * h₀ < s * x₀ := mul_lt_mul_of_pos_left hh₀ hs_pos
      have hsx : s * x₀ = x - m := by
        dsimp only [x₀]
        field_simp [hs_pos.ne']
      linarith
    · have htail_eq : P.real {ω | x ≤ Z ω} = gaussianQ x₀ := by
        have hset : {ω | x ≤ Z ω} = {ω | x₀ ≤ Z₀ ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Z₀, x₀]
          exact (sub_le_sub_iff_right m).symm.trans (div_le_div_iff_of_pos_right hs_pos).symm
        rw [hset, hZ₀.measureReal_eq (p := fun y : ℝ ↦ x₀ ≤ y) measurableSet_Ici]
        exact measureReal_Ici_gaussianReal_zero_one x₀
      have hint_eq :
          ∫ ω, max (Z ω - (m + s * h₀)) 0 ^ 3 ∂P =
            s ^ 3 * ∫ y, max (y - h₀) 0 ^ 3 ∂gaussianReal 0 1 := by
        have hfun :
            (fun ω : Ω ↦ max (Z ω - (m + s * h₀)) 0 ^ 3) =
              fun ω : Ω ↦ s ^ 3 * max (Z₀ ω - h₀) 0 ^ 3 := by
          funext ω
          have hlin : Z ω - (m + s * h₀) = s * (Z₀ ω - h₀) := by
            dsimp only [Z₀]
            field_simp [hs_pos.ne']
            ring
          have hmax : max (s * (Z₀ ω - h₀)) 0 = s * max (Z₀ ω - h₀) 0 := by
            rcases le_total (Z₀ ω - h₀) 0 with hle | hle
            · rw [max_eq_right hle, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle),
                mul_zero]
            · rw [max_eq_left hle, max_eq_left (mul_nonneg hs_pos.le hle)]
          rw [hlin, hmax, mul_pow]
        rw [hfun, integral_const_mul, ← hZ₀.integral_comp (by fun_prop)]
        rfl
      have hden_eq : (x - (m + s * h₀)) ^ 3 = s ^ 3 * (x₀ - h₀) ^ 3 := by
        have hlin : x - (m + s * h₀) = s * (x₀ - h₀) := by
          dsimp only [x₀]
          field_simp [hs_pos.ne']
          ring
        rw [hlin, mul_pow]
      rw [hint_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero 3 hs_pos.ne'), htail_eq]
      exact hbound

/-- Lower boundedness of the shifted cubic-moment quotient over $h \in (-\infty, x)$, ensuring that
`sInf` is totalization-safe on $\mathbb{R}$. -/
theorem bddBelow_integral_posPart_sub_cube_div {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (x : ℝ) :
    BddBelow ((fun h ↦ (∫ ω, max (Z ω - h) 0 ^ 3 ∂P) / (x - h) ^ 3) '' Set.Iio x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (le_max_right _ _) 3)
    (pow_nonneg (sub_nonneg.mpr (Set.mem_Iio.mp hh).le) 3)

/-- **Infimum form of the general Gaussian cubic inversion theorem**: for any
$Z \sim \mathcal{N}(m, v)$ and any $x \in \mathbb{R}$,
$\inf_{h < x} \mathbb{E}[(Z - h)_+^3] / (x - h)^3 \le \frac{2 e^3}{9}\,P(Z \ge x)$. -/
theorem sInf_integral_posPart_sub_cube_div_le_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal m v) P) (x : ℝ) :
    sInf ((fun h ↦ (∫ ω, max (Z ω - h) 0 ^ 3 ∂P) / (x - h) ^ 3) '' Set.Iio x) ≤
      (2 * Real.exp 3 / 9) * P.real {ω | x ≤ Z ω} := by
  obtain ⟨h, hh, hle⟩ := exists_lt_integral_posPart_sub_cube_div_le_gaussianReal hZ x
  exact (csInf_le (bddBelow_integral_posPart_sub_cube_div P Z x) ⟨h, hh, rfl⟩).trans hle

/-- **Symmetric centered Gaussian cubic inversion theorem**: for any centered Gaussian random
variable $Z \sim \mathcal{N}(0, v)$ ($v \ge 0$) and any $x \ge 0$, there exists $h < x$ such that
$\mathbb{E}[(Z - h)_+^3 + (-Z - h)_+^3] / (x - h)^3 \le \frac{2 e^3}{9}\,P(|Z| \ge x)$. -/
theorem exists_lt_integral_even_cubic_div_le_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    ∃ h < x,
      (∫ ω, (max (Z ω - h) 0 ^ 3 + max (-Z ω - h) 0 ^ 3) ∂P) / (x - h) ^ 3 ≤
        (2 * Real.exp 3 / 9) * P.real {ω | x ≤ |Z ω|} := by
  by_cases hv : v = 0
  · subst v
    have hZ_dirac : HasLaw Z (Measure.dirac 0) P := by
      simpa only [gaussianReal_zero_var] using hZ
    have hae : Z =ᵐ[P] fun _ ↦ 0 := hZ_dirac.ae_eq_of_dirac
    have hP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · refine ⟨-1, by norm_num, ?_⟩
      have hae_int :
          (fun ω ↦ max (Z ω - (-1)) 0 ^ 3 + max (-Z ω - (-1)) 0 ^ 3) =ᵐ[P] fun _ ↦ (2 : ℝ) :=
        hae.mono fun ω hω ↦ by simp [hω]; norm_num
      have hset : {ω | (0 : ℝ) ≤ |Z ω|} = Set.univ := by
        ext ω
        simp [abs_nonneg]
      rw [integral_congr_ae hae_int, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, one_mul, hset, measureReal_def, measure_univ,
        ENNReal.toReal_one, mul_one]
      norm_num
      linarith [exp_three_gt_125_div_8]
    · refine ⟨0, hx_pos, ?_⟩
      have hae_int :
          (fun ω ↦ max (Z ω - 0) 0 ^ 3 + max (-Z ω - 0) 0 ^ 3) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        hae.mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hae_int, integral_zero, zero_div]
      positivity
  · have hnegZ : HasLaw (-Z) (gaussianReal 0 v) P := by
      simpa only [neg_zero] using gaussianReal_neg hZ
    obtain ⟨h, hh, hbound⟩ := exists_lt_integral_posPart_sub_cube_div_le_gaussianReal hZ x
    refine ⟨h, hh, ?_⟩
    have hi1 : Integrable (fun ω ↦ max (Z ω - h) 0 ^ 3) P :=
      integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal hZ h
    have hi2 : Integrable (fun ω ↦ max (-Z ω - h) 0 ^ 3) P :=
      integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal hnegZ h
    have hint_neg : ∫ ω, max (-Z ω - h) 0 ^ 3 ∂P = ∫ ω, max (Z ω - h) 0 ^ 3 ∂P := by
      have h1 : ∫ ω, max ((-Z) ω - h) 0 ^ 3 ∂P =
          ∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 0 v :=
        hnegZ.integral_comp (f := fun y : ℝ ↦ max (y - h) 0 ^ 3) (by fun_prop)
      have h2 : ∫ ω, max (Z ω - h) 0 ^ 3 ∂P =
          ∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 0 v :=
        hZ.integral_comp (f := fun y : ℝ ↦ max (y - h) 0 ^ 3) (by fun_prop)
      exact h1.trans h2.symm
    have hint_sum :
        ∫ ω, (max (Z ω - h) 0 ^ 3 + max (-Z ω - h) 0 ^ 3) ∂P =
          2 * ∫ ω, max (Z ω - h) 0 ^ 3 ∂P := by
      rw [integral_add hi1 hi2, hint_neg, two_mul]
    have htail_sym : 2 * P.real {ω | x ≤ Z ω} = P.real {ω | x ≤ |Z ω|} := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · have hP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
        have hset : {ω | (0 : ℝ) ≤ |Z ω|} = Set.univ := by
          ext ω
          simp [abs_nonneg]
        have hhalf : P.real {ω | (0 : ℝ) ≤ Z ω} = 1 / 2 := by
          rw [hZ.measureReal_eq (p := fun y : ℝ ↦ (0 : ℝ) ≤ y) measurableSet_Ici]
          have := nullSingletonClass_gaussianReal (μ := 0) hv
          change (gaussianReal 0 v).real (Set.Ici 0) = 1 / 2
          rw [measureReal_Ici_eq_Ioi_of_nullSingleton,
            TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv 0,
            sub_zero, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        rw [hhalf, hset, measureReal_def, measure_univ, ENNReal.toReal_one]
        norm_num
      · have hm_abs : MeasurableSet {y : ℝ | x ≤ |y|} :=
          measurableSet_Ici.preimage continuous_abs.measurable
        rw [hZ.measureReal_eq (p := fun y : ℝ ↦ x ≤ |y|) hm_abs,
          hZ.measureReal_eq (p := fun y : ℝ ↦ x ≤ y) measurableSet_Ici]
        have hunion : {y : ℝ | x ≤ |y|} = Set.Ici x ∪ Set.Iic (-x) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs']
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) Or.inl,
            fun h ↦ h.elim Or.inr (fun h1 ↦ Or.inl (by linarith))⟩
        have hdisj : Disjoint (Set.Ici x) (Set.Iic (-x)) := by
          rw [Set.disjoint_iff]
          intro y ⟨hy1, hy2⟩
          rw [Set.mem_Ici] at hy1
          rw [Set.mem_Iic] at hy2
          linarith
        have hneg_tail : (gaussianReal 0 v).real (Set.Iic (-x)) =
            (gaussianReal 0 v).real (Set.Ici x) := by
          change (gaussianReal 0 v).real {y : ℝ | y ≤ -x} = (gaussianReal 0 v).real {y : ℝ | x ≤ y}
          rw [← hnegZ.measureReal_eq (p := fun y : ℝ ↦ y ≤ -x) measurableSet_Iic,
            ← hZ.measureReal_eq (p := fun y : ℝ ↦ x ≤ y) measurableSet_Ici]
          congr 1
          ext ω
          simp only [Set.mem_ofPred_eq, Pi.neg_apply]
          exact neg_le_neg_iff
        rw [hunion, measureReal_union hdisj measurableSet_Iic, hneg_tail, two_mul]
        rfl
    rw [hint_sum, mul_div_assoc, ← htail_sym]
    linarith

/-- Lower boundedness of the symmetric even-cubic quotient over $h \in (-\infty, x)$, ensuring
that `sInf` is totalization-safe on $\mathbb{R}$. -/
theorem bddBelow_integral_even_cubic_div {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (x : ℝ) :
    BddBelow
      ((fun h ↦ (∫ ω, (max (Z ω - h) 0 ^ 3 + max (-Z ω - h) 0 ^ 3) ∂P) / (x - h) ^ 3) ''
        Set.Iio x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  refine div_nonneg (integral_nonneg fun _ ↦ add_nonneg ?_ ?_)
    (pow_nonneg (sub_nonneg.mpr (Set.mem_Iio.mp hh).le) 3)
  · exact pow_nonneg (le_max_right _ _) 3
  · exact pow_nonneg (le_max_right _ _) 3

/-- **Infimum form of the symmetric centered Gaussian cubic inversion theorem**: for any centered
Gaussian $Z \sim \mathcal{N}(0, v)$ and any $x \ge 0$,
$\inf_{h < x} \mathbb{E}[(Z - h)_+^3 + (-Z - h)_+^3] / (x - h)^3 \le
\frac{2 e^3}{9}\,P(|Z| \ge x)$. -/
theorem sInf_integral_even_cubic_div_le_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    sInf ((fun h ↦ (∫ ω, (max (Z ω - h) 0 ^ 3 + max (-Z ω - h) 0 ^ 3) ∂P) /
        (x - h) ^ 3) '' Set.Iio x) ≤
      (2 * Real.exp 3 / 9) * P.real {ω | x ≤ |Z ω|} := by
  obtain ⟨h, hh, hle⟩ := exists_lt_integral_even_cubic_div_le_gaussianReal hZ hx
  exact (csInf_le (bddBelow_integral_even_cubic_div P Z x) ⟨h, hh, rfl⟩).trans hle

/-! ### Non-vacuity, baseline Markov failure, and prefactor sharpness -/

/-- Non-vacuity witness for the Gaussian cubic inversion theorem: for $Y \sim \mathcal{N}(0, 1)$ at
$x = 1$, there exists $h < 1$ with strictly positive ratio, nontrivial tail probability
$0 < P(Y \ge 1) < 1$, and the cubic inversion bound holding. -/
theorem exists_nontrivial_cubicInversion_witness :
    ∃ h < (1 : ℝ),
      0 < (∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 0 1) / (1 - h) ^ 3 ∧
      (∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 0 1) / (1 - h) ^ 3 ≤
        (2 * Real.exp 3 / 9) * (gaussianReal 0 1).real {y | 1 ≤ y} ∧
      0 < (gaussianReal 0 1).real {y | 1 ≤ y} ∧
      (gaussianReal 0 1).real {y | 1 ≤ y} < 1 := by
  obtain ⟨h, hh, hbound⟩ :=
    exists_lt_integral_posPart_sub_cube_div_le_gaussianReal (HasLaw.id (μ := gaussianReal 0 1)) 1
  have htail_eq : (gaussianReal 0 1).real {y | 1 ≤ y} = gaussianQ 1 :=
    measureReal_Ici_gaussianReal_zero_one 1
  have hint_pos : 0 < ∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 0 1 := by
    rw [integral_posPart_sub_pow_three_gaussianReal_eq h]
    have hconst_pos : 0 < 3 * gaussianQ (h + 2) := mul_pos (by norm_num) (gaussianQ_pos (h + 2))
    have hsub : Set.Ioc (h + 1) (h + 2) ⊆ Set.Ioi h := by
      intro u hu
      rw [Set.mem_Ioc] at hu
      rw [Set.mem_Ioi]
      linarith [hu.1]
    have hmon :
        ∫ u in Set.Ioc (h + 1) (h + 2), 3 * gaussianQ (h + 2) ≤
          ∫ u in Set.Ioc (h + 1) (h + 2), 3 * (u - h) ^ 2 * gaussianQ u := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((integrableOn_Ioi_three_mul_sq_mul_gaussianQ h).mono_set hsub) measurableSet_Ioc
        fun u hu ↦ ?_
      have hu1 : 1 ≤ u - h := by
        rw [Set.mem_Ioc] at hu
        linarith [hu.1]
      have hsq : 1 ≤ (u - h) ^ 2 := by nlinarith
      have hq : gaussianQ (h + 2) ≤ gaussianQ u := by
        rw [Set.mem_Ioc] at hu
        exact antitone_gaussianQ hu.2
      nlinarith [gaussianQ_nonneg (h + 2)]
    have hset_le :
        ∫ u in Set.Ioc (h + 1) (h + 2), 3 * (u - h) ^ 2 * gaussianQ u ≤
          ∫ u in Set.Ioi h, 3 * (u - h) ^ 2 * gaussianQ u :=
      setIntegral_mono_set (integrableOn_Ioi_three_mul_sq_mul_gaussianQ h)
        (ae_of_all _ fun u ↦ mul_nonneg (by positivity) (gaussianQ_nonneg u))
        (Eventually.of_forall hsub)
    have hval : ∫ u in Set.Ioc (h + 1) (h + 2), 3 * gaussianQ (h + 2) = 3 * gaussianQ (h + 2) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
      norm_num
    linarith
  refine ⟨h, hh, div_pos hint_pos (pow_pos (sub_pos.mpr hh) 3), hbound, ?_, ?_⟩
  · rw [htail_eq]; exact gaussianQ_pos 1
  · rw [htail_eq]; exact gaussianQ_lt_one 1

/-- **Necessity of threshold shifting**: for $Y \sim \mathcal{N}(0, 1)$ at $x = 1$, the unshifted
($h = 0$) cubic Markov bound strictly exceeds the cubic inversion right-hand side
$\frac{2 e^3}{9}\,P(Y \ge 1)$. -/
theorem cubicInversion_markov_zero_fails_at_one :
    (2 * Real.exp 3 / 9) * (gaussianReal 0 1).real {y | 1 ≤ y} <
      (∫ y, max (y - 0) 0 ^ 3 ∂gaussianReal 0 1) / (1 - 0) ^ 3 := by
  have htail : (gaussianReal 0 1).real {y | 1 ≤ y} = gaussianQ 1 :=
    measureReal_Ici_gaussianReal_zero_one 1
  have hsz : gaussianQ 1 < (2 / 3) * Real.exp (-1 / 2) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h1 := gaussianQ_lt_szarekWerner (x := 1) (by norm_num)
    have hpdf : gaussianPDFReal 0 1 1 = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      norm_num
    have hden : (3 * (1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 + 8)) = 6 := by
      have hs9 : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by
        rw [show (1 : ℝ) ^ 2 + 8 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    rw [hpdf, hden] at h1
    linarith
  have hexp52 : Real.exp (5 / 2 : ℝ) < 27 / 2 := by
    have hexp1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow5 : Real.exp (5 / 2 : ℝ) ^ 2 < (27 / 2 : ℝ) ^ 2 := by
      calc
        Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp 5 := by
          rw [sq, ← Real.exp_add]
          norm_num
        _ = Real.exp 1 ^ 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
        _ < (272 / 100 : ℝ) ^ 5 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
        _ < (27 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.exp_pos (5 / 2 : ℝ)]
  have hrhs_lt : (2 * Real.exp 3 / 9) * gaussianQ 1 < 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hpos_sp : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have h1 :
        (2 * Real.exp 3 / 9) * gaussianQ 1 <
          (2 * Real.exp 3 / 9) * ((2 / 3) * Real.exp (-1 / 2) * (Real.sqrt (2 * Real.pi))⁻¹) :=
      mul_lt_mul_of_pos_left hsz (by positivity)
    have h2 :
        (2 * Real.exp 3 / 9) * ((2 / 3) * Real.exp (-1 / 2) * (Real.sqrt (2 * Real.pi))⁻¹) =
          (4 / 27) * Real.exp (5 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hexp_mul : Real.exp 3 * Real.exp (-1 / 2) = Real.exp (5 / 2 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      calc
        (2 * Real.exp 3 / 9) * ((2 / 3) * Real.exp (-1 / 2) * (Real.sqrt (2 * Real.pi))⁻¹)
            = (4 / 27) * (Real.exp 3 * Real.exp (-1 / 2)) * (Real.sqrt (2 * Real.pi))⁻¹ := by ring
        _ = (4 / 27) * Real.exp (5 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hexp_mul]
    have h3 : (4 / 27) * Real.exp (5 / 2 : ℝ) < 2 := by linarith
    calc
      (2 * Real.exp 3 / 9) * gaussianQ 1
          < (4 / 27) * Real.exp (5 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := h1.trans_eq h2
      _ < 2 * (Real.sqrt (2 * Real.pi))⁻¹ := mul_lt_mul_of_pos_right h3 hpos_sp
  have hlhs_eq :
      (∫ y, max (y - 0) 0 ^ 3 ∂gaussianReal 0 1) / (1 - 0) ^ 3 =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp only [sub_zero, one_pow, div_one]
    have hi1 : Integrable (fun y : ℝ ↦ max y 0 ^ 3) (gaussianReal 0 1) := by
      simpa using integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal
        (HasLaw.id (μ := gaussianReal 0 1)) 0
    have hneg_law : HasLaw (fun y : ℝ ↦ -y) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg.aemeasurable, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
    have hi2 : Integrable (fun y : ℝ ↦ max (-y) 0 ^ 3) (gaussianReal 0 1) := by
      simpa using integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal hneg_law 0
    have hint_neg :
        ∫ y, max (-y) 0 ^ 3 ∂gaussianReal 0 1 = ∫ y, max y 0 ^ 3 ∂gaussianReal 0 1 := by
      have hc := hneg_law.integral_comp (f := fun y : ℝ ↦ max y 0 ^ 3) (by fun_prop)
      simpa only [Function.comp_def] using hc
    have hsum_abs :
        (fun y : ℝ ↦ max y 0 ^ 3 + max (-y) 0 ^ 3) = fun y : ℝ ↦ |y| ^ 3 := by
      funext y
      rcases le_total 0 y with hy | hy
      · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), zero_pow (by norm_num), add_zero,
          abs_of_nonneg hy]
      · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_pow (by norm_num), zero_add,
          abs_of_nonpos hy]
    have hmom3 : ∫ y, |y| ^ 3 ∂gaussianReal 0 1 = 4 * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hm := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 3
      simp only [sub_zero, NNReal.coe_one, mul_one, Nat.cast_ofNat] at hm
      have hgam : Real.Gamma (((3 : ℝ) + 1) / 2) = 1 := by
        rw [show ((3 : ℝ) + 1) / 2 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      have hrpow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hm, hgam, hrpow, mul_one]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hsp : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul zero_le_two Real.pi
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [hsp, mul_inv, div_eq_mul_inv]
      field_simp [hs2_ne, hsp_ne]
      nlinarith [hsq2]
    have h2eq : 2 * ∫ y, max y 0 ^ 3 ∂gaussianReal 0 1 = 4 * (Real.sqrt (2 * Real.pi))⁻¹ := by
      calc
        2 * ∫ y, max y 0 ^ 3 ∂gaussianReal 0 1
            = ∫ y, max y 0 ^ 3 ∂gaussianReal 0 1 + ∫ y, max (-y) 0 ^ 3 ∂gaussianReal 0 1 := by
              rw [hint_neg, two_mul]
        _ = ∫ y, (max y 0 ^ 3 + max (-y) 0 ^ 3) ∂gaussianReal 0 1 :=
              (integral_add hi1 hi2).symm
        _ = ∫ y, |y| ^ 3 ∂gaussianReal 0 1 := by rw [hsum_abs]
        _ = 4 * (Real.sqrt (2 * Real.pi))⁻¹ := hmom3
    linarith
  rw [htail, hlhs_eq]
  exact hrhs_lt

/-- **Prefactor sharpness against $1$**: for the degenerate Gaussian $\mathcal{N}(1, 0) = \delta_1$
at $x = 0$, no threshold $h < 0$ achieves prefactor $1$. -/
theorem not_exists_lt_cubicInversion_const_one :
    ¬ ∃ h < (0 : ℝ),
      (∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 1 0) / (0 - h) ^ 3 ≤
        1 * (gaussianReal 1 0).real {y | 0 ≤ y} := by
  rintro ⟨h, hh, hle⟩
  have h1 : (gaussianReal 1 0).real {y | 0 ≤ y} = 1 := by
    rw [gaussianReal_zero_var, show {y : ℝ | 0 ≤ y} = Set.Ici 0 from rfl,
      measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
    simp
  have hint : ∫ y, max (y - h) 0 ^ 3 ∂gaussianReal 1 0 = (1 - h) ^ 3 := by
    rw [gaussianReal_zero_var, integral_dirac, max_eq_left (by linarith)]
  rw [h1, mul_one, hint, zero_sub] at hle
  have hnum : (-h) ^ 3 < (1 - h) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have hgt : 1 < (1 - h) ^ 3 / (-h) ^ 3 := (one_lt_div (pow_pos (by linarith) 3)).mpr hnum
  linarith

/-- **Symmetric prefactor lower bound $C \ge 2$**: for the centered Dirac law
$\mathcal{N}(0, 0) = \delta_0$ at $x = 0$, the infimum of the symmetric cubic quotient equals $2$,
showing that no constant strictly less than $2$ (and in particular not $1$) can replace
$2 e^3 / 9$ in the centered symmetric cubic inversion inequality. -/
theorem sInf_even_cubic_div_dirac_zero_eq_two :
    sInf ((fun h ↦
      (∫ y, (max (y - h) 0 ^ 3 + max (-y - h) 0 ^ 3) ∂gaussianReal 0 0) /
        (0 - h) ^ 3) '' Set.Iio 0) = 2 := by
  have himg :
      (fun h ↦ (∫ y, (max (y - h) 0 ^ 3 + max (-y - h) 0 ^ 3) ∂gaussianReal 0 0) /
          (0 - h) ^ 3) '' Set.Iio 0 = {2} := by
    ext z
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hpos : 0 < -h := neg_pos.mpr hh
      rw [gaussianReal_zero_var, integral_dirac]
      simp only [zero_sub, neg_zero, max_eq_left hpos.le]
      field_simp [hh.ne]
      ring
    · rintro rfl
      refine ⟨-1, by norm_num, ?_⟩
      rw [gaussianReal_zero_var, integral_dirac]
      norm_num
  rw [himg, csInf_singleton]

end ProbabilityTheory

end
