module

public import PaperLib.NumberTheory.LSeries.Continuation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.SumCoeff

import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The Dirichlet Eta Function: Analytic Continuation, Entirety, Zeros, and Mellin Transform

This module defines the Dirichlet eta function (also called the alternating zeta function)
$\eta(s) = \left(1 - 2^{1 - s}\right) \zeta(s) \qquad (s \neq 1), \qquad \eta(1) = \log 2,$
on the entire complex plane $\mathbb{C}$ and establishes its fundamental analytic, series,
zero-locus, and Mellin--Fourier properties:
* pole cancellation $\lim_{s \to 1,\, s \neq 1} (1 - 2^{1 - s})\zeta(s) = \log 2$, entirety of
  $\eta$ on $\mathbb{C}$ via Riemann's removable singularity theorem, and identification with
  `LSeries.entireExtension (fun n ↦ (-1 : ℂ) ^ (n + 1))`;
* special values $\eta(1) = \log 2$, $\eta(0) = 1 / 2$, trivial-zero inheritance
  $\eta(-2(n + 1)) = 0$, Schwarz reflection symmetry $\eta(\overline{s}) = \overline{\eta(s)}$,
  real-axis reality $\mathrm{Im}\,\eta(\sigma) = 0$, the `LSeries`, partial-summation integral,
  and convergent alternating Dirichlet series representations on $\mathrm{Re}(s) > 0$,
  and strict positivity $\mathrm{Re}\,\eta(\sigma) > 0$ for all real $\sigma > 0$;
* characterization of the zeros of the auxiliary factor $1 - 2^{1 - s}$ as the arithmetic
  progression $s_k = 1 + i\frac{2\pi k}{\log 2}$ ($k \in \mathbb{Z}$) on the vertical line
  $\mathrm{Re}(s) = 1$, where $\eta(s_k) = 0 \iff k \neq 0$ while $\zeta(s_k) \neq 0$;
* the complete zero-locus dictionary between $\eta(s)$ and $\zeta(s)$ across $\mathbb{C}$ (including
  coincidence of zeros off $\mathrm{Re}(s) = 1$, on $\mathrm{Re}(s) < 1$, and classification on
  $\mathrm{Re}(s) = 1$), pointwise quotient recovery $\zeta(s) = \eta(s) / (1 - 2^{1 - s})$ when
  $1 - 2^{1 - s} \neq 0$, and removable-singularity punctured-limit recovery
  $\lim_{z \to s,\, z \neq s} \frac{\eta(z)}{1 - 2^{1 - z}} = \zeta(s)$ for all $s \neq 1$;
* the Fermi--Dirac Mellin transform evaluation
  $\int_0^\infty t^{s-1} (e^{xt} + 1)^{-1}\,\mathrm{d}t = x^{-s}\,\Gamma(s)\,\eta(s)$ for
  $\mathrm{Re}(s) > 0$ and $x > 0$, and the $L^1(\mathbb{R})$ integrability and $C^\infty$ Fourier
  transform of the exponential pullback kernel `fermiMellinKernel`.

## Main declarations

- `dirichletEta`: the Dirichlet eta function $\eta : \mathbb{C} \to \mathbb{C}$.
- `dirichletEta_one`, `dirichletEta_eq_of_ne_one`, `dirichletEta_zero`,
  `dirichletEta_neg_two_mul_nat_add_one`, `dirichletEta_conj`, `dirichletEta_ofReal_im`: evaluation,
  special values, trivial zeros, and Schwarz reflection symmetry.
- `hasDerivAt_one_sub_two_cpow_one`, `tendsto_one_sub_two_cpow_div_sub_one`,
  `tendsto_one_sub_two_cpow_mul_riemannZeta_nhdsNE_one`: derivative of $z \mapsto 1 - 2^{1 - z}$ at
  $1$ and pole cancellation at $s = 1$.
- `differentiable_dirichletEta`, `continuous_dirichletEta`, `analyticOnNhd_dirichletEta`,
  `analyticAt_dirichletEta`, `dirichletEta_eq_entireExtension`: entirety, analyticity of $\eta$ on
  $\mathbb{C}$, and identification with `LSeries.entireExtension`.
- `LSeries_neg_one_pow_add_one_eq_dirichletEta`, `dirichletEta_eq_tsum_of_one_lt_re`,
  `tendsto_dirichletEta_sum_range_of_re_pos`, `dirichletEta_eq_mul_integral_of_ne_one`,
  `dirichletEta_ofReal_re_pos`: bridges to `TauCeti` and alternating series convergence on
  $\mathrm{Re}(s) > 0$.
- `dirichletEtaLineZero`: the vertical-line points $s_k = 1 + i\frac{2\pi k}{\log 2}$
  ($k \in \mathbb{Z}$).
- `one_sub_two_cpow_eq_zero_iff`, `dirichletEta_dirichletEtaLineZero_eq_zero_iff`,
  `riemannZeta_dirichletEtaLineZero_ne_zero`: characterization of the zeros of $1 - 2^{1 - s}$ and
  behavior of $\eta$ and $\zeta$ at $s_k$.
- `dirichletEta_eq_zero_iff_riemannZeta_eq_zero_of_re_ne_one`,
  `dirichletEta_eq_zero_iff_riemannZeta_eq_zero_of_re_lt_one`,
  `dirichletEta_eq_zero_iff_exists_lineZero_of_re_eq_one`, `riemannZeta_eq_div_dirichletEta`,
  `tendsto_dirichletEta_div_one_sub_two_cpow_nhdsNE`: zero-locus dictionary and
  removable-singularity quotient recovery.
- `integral_Ioi_cpow_sub_one_div_exp_add_one`, `fermiMellinKernel`,
  `fermiMellinKernel_def`, `integrable_fermiMellinKernel`,
  `fourier_fermiMellinKernel`, `contDiff_fourier_fermiMellinKernel`: Fermi--Dirac
  Mellin transform and exponential pullback kernel.

## References

- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, ISBN `0-19-853369-1`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  DOI `10.1007/978-3-662-28579-4`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Cambridge University Press,
  2006, DOI `10.1017/cbo9780511618314`.
- H. M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Cambridge University Press,
  2021.
- J. Sondow, "Analytic continuation of Riemann's zeta function and values at negative integers via
  Euler's transformation of series", *Proc. Amer. Math. Soc.* 120(2) (1994), 421–424.
- J. M. Borwein, D. M. Bradley, and R. E. Crandall, "Computational strategies for the Riemann zeta
  function", *J. Comput. Appl. Math.* 121(1–2) (2000), 247–296.
-/

public section

namespace PaperLib.DirichletEta

section AnalyticDefinition

open Complex Filter Finset
open scoped Topology ComplexOrder

/-- The Dirichlet eta function (alternating zeta function) $\eta : \mathbb{C} \to \mathbb{C}$,
defined by $\eta(s) = (1 - 2^{1 - s})\zeta(s)$ for $s \neq 1$ and extended across the simple pole
of $\zeta(s)$ at $s = 1$ by $\eta(1) = \log 2$. -/
@[expose] noncomputable def dirichletEta : ℂ → ℂ :=
  Function.update (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2)

/-- Explicit `Function.update` formula for `dirichletEta`. -/
theorem dirichletEta_def :
    dirichletEta =
      Function.update (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2) :=
  rfl

/-- At $s = 1$, the Dirichlet eta function takes the value $\eta(1) = \log 2$. -/
@[simp, grind =]
theorem dirichletEta_one : dirichletEta 1 = Real.log 2 := by
  simp [dirichletEta]

/-- The value of the Dirichlet eta function at $s = 1$ is nonzero. -/
theorem dirichletEta_one_ne_zero : dirichletEta 1 ≠ 0 := by
  rw [dirichletEta_one, ne_eq, ofReal_eq_zero]
  exact (Real.log_pos one_lt_two).ne'

/-- The real part of $\eta(1)$ equals $\log 2$. -/
theorem dirichletEta_one_re : (dirichletEta 1).re = Real.log 2 := by
  rw [dirichletEta_one, ofReal_re]

/-- The imaginary part of $\eta(1)$ is $0$. -/
theorem dirichletEta_one_im : (dirichletEta 1).im = 0 := by
  rw [dirichletEta_one, ofReal_im]

/-- The real part of $\eta(1)$ is strictly positive. -/
theorem dirichletEta_one_pos : 0 < (dirichletEta 1).re := by
  rw [dirichletEta_one_re]
  exact Real.log_pos one_lt_two

/-- For any complex number $s \neq 1$, the Dirichlet eta function satisfies the functional relation
$\eta(s) = (1 - 2^{1 - s})\zeta(s)$. -/
theorem dirichletEta_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  simp [dirichletEta, hs]

/-- At $s = 0$, the Dirichlet eta function takes the value $\eta(0) = 1 / 2$. -/
theorem dirichletEta_zero : dirichletEta 0 = 1 / 2 := by
  rw [dirichletEta_eq_of_ne_one zero_ne_one, riemannZeta_zero]
  norm_num

/-- For every natural number $n$, the Dirichlet eta function vanishes at the trivial negative even
integer zero $-2(n + 1)$ of the Riemann zeta function. -/
theorem dirichletEta_neg_two_mul_nat_add_one (n : ℕ) :
    dirichletEta (-2 * (n + 1)) = 0 := by
  have hne : (-2 * ((n : ℂ) + 1)) ≠ 1 := by
    have hcast : (-2 * ((n : ℂ) + 1)) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    intro h
    have hre : -2 * ((n : ℝ) + 1) = 1 := by exact_mod_cast h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hre, hn]
  rw [dirichletEta_eq_of_ne_one hne, riemannZeta_neg_two_mul_nat_add_one n, mul_zero]

/-- Schwarz reflection symmetry for the Dirichlet eta function:
$\eta(\overline{s}) = \overline{\eta(s)}$ for every $s \in \mathbb{C}$. -/
@[simp]
theorem dirichletEta_conj (s : ℂ) :
    dirichletEta (starRingEnd ℂ s) = starRingEnd ℂ (dirichletEta s) := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [map_one, dirichletEta_one, conj_ofReal]
  · have hsc : starRingEnd ℂ s ≠ 1 := by
      intro h
      apply hs
      simpa using congrArg (starRingEnd ℂ) h
    have h2real : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have harg : (2 : ℂ).arg ≠ Real.pi := by
      rw [h2real, arg_ofReal_of_nonneg zero_le_two]
      exact Real.pi_ne_zero.symm
    have hpow : (2 : ℂ) ^ (1 - starRingEnd ℂ s) = starRingEnd ℂ ((2 : ℂ) ^ (1 - s)) := by
      have hsub : (1 : ℂ) - starRingEnd ℂ s = starRingEnd ℂ (1 - s) := by simp
      have hconj2 : starRingEnd ℂ (2 : ℂ) = 2 := by rw [h2real, conj_ofReal]
      rw [hsub, cpow_conj _ _ harg, hconj2]
    rw [dirichletEta_eq_of_ne_one hsc, dirichletEta_eq_of_ne_one hs, hpow, riemannZeta_conj,
      map_mul, map_sub, map_one]

/-- For every real number $\sigma \in \mathbb{R}$, the value $\eta(\sigma)$ has zero imaginary
part. -/
theorem dirichletEta_ofReal_im (σ : ℝ) : (dirichletEta σ).im = 0 := by
  have h := dirichletEta_conj (σ : ℂ)
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.mp h.symm

/-- The entire function $z \mapsto 1 - 2^{1 - z}$ has complex derivative $\log 2$ at $z = 1$. -/
theorem hasDerivAt_one_sub_two_cpow_one :
    HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) (Real.log 2) 1 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z)) (-Complex.log 2) 1 := by
    simpa [sub_self] using h1.const_cpow (c := (2 : ℂ)) (.inl two_ne_zero)
  have h3 : HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) (Complex.log 2) 1 := by
    simpa using h2.const_sub (1 : ℂ)
  rwa [← ofReal_ofNat, ← ofReal_log zero_le_two] at h3

/-- As $s \to 1$ with $s \neq 1$, the difference quotient $(1 - 2^{1 - s}) / (s - 1)$ converges to
$\log 2$. -/
theorem tendsto_one_sub_two_cpow_div_sub_one :
    Tendsto (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) / (s - 1)) (𝓝[≠] 1) (𝓝 (Real.log 2)) := by
  have h := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_one_sub_two_cpow_one
  refine h.congr fun s ↦ ?_
  simp [slope_def_field]

/-- **Pole cancellation at $s = 1$**: the simple pole of $\zeta(s)$ at $s = 1$ is canceled by the
simple zero of $1 - 2^{1 - s}$, so $(1 - 2^{1 - s})\zeta(s) \to \log 2$ as $s \to 1$ with
$s \neq 1$. -/
theorem tendsto_one_sub_two_cpow_mul_riemannZeta_nhdsNE_one :
    Tendsto (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) (𝓝[≠] 1) (𝓝 (Real.log 2)) := by
  have h := tendsto_one_sub_two_cpow_div_sub_one.mul riemannZeta_residue_one
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  calc
    (1 - (2 : ℂ) ^ (1 - s)) / (s - 1) * ((s - 1) * riemannZeta s) =
        (1 - (2 : ℂ) ^ (1 - s)) / (s - 1) * (s - 1) * riemannZeta s := by ring
    _ = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by rw [div_mul_cancel₀ _ hs']

/-- For any complex number $s \neq 1$, `dirichletEta` is complex differentiable at $s$. -/
theorem differentiableAt_dirichletEta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ dirichletEta s := by
  apply DifferentiableAt.congr_of_eventuallyEq
  · exact (((differentiableAt_id.const_sub (1 : ℂ)).const_cpow (.inl two_ne_zero)).const_sub
      (1 : ℂ)).mul (differentiableAt_riemannZeta hs)
  · filter_upwards [eventually_ne_nhds hs] with z hz using dirichletEta_eq_of_ne_one hz

/-- The Dirichlet eta function is continuous at $s = 1$. -/
theorem continuousAt_dirichletEta_one : ContinuousAt dirichletEta 1 :=
  continuousAt_update_same.mpr tendsto_one_sub_two_cpow_mul_riemannZeta_nhdsNE_one

/-- The Dirichlet eta function is complex analytic at $s = 1$. -/
theorem analyticAt_dirichletEta_one : AnalyticAt ℂ dirichletEta 1 := by
  refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    continuousAt_dirichletEta_one
  filter_upwards [self_mem_nhdsWithin] with z hz using differentiableAt_dirichletEta_of_ne_one hz

/-- The Dirichlet eta function is an entire function (complex differentiable on all of
$\mathbb{C}$). -/
theorem differentiable_dirichletEta : Differentiable ℂ dirichletEta := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · exact analyticAt_dirichletEta_one.differentiableAt
  · exact differentiableAt_dirichletEta_of_ne_one hs

/-- The Dirichlet eta function is continuous on $\mathbb{C}$. -/
theorem continuous_dirichletEta : Continuous dirichletEta :=
  differentiable_dirichletEta.continuous

/-- The Dirichlet eta function is complex analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_dirichletEta : AnalyticOnNhd ℂ dirichletEta Set.univ :=
  differentiable_dirichletEta.differentiableOn.analyticOnNhd isOpen_univ

/-- For every $s \in \mathbb{C}$, the Dirichlet eta function is complex analytic at $s$. -/
theorem analyticAt_dirichletEta (s : ℂ) : AnalyticAt ℂ dirichletEta s :=
  analyticOnNhd_dirichletEta s (Set.mem_univ s)

/-- On the half-plane $\mathrm{Re}(s) > 1$, the alternating Dirichlet `LSeries` with coefficients
$(-1)^{n + 1}$ equals `dirichletEta s`. -/
theorem LSeries_neg_one_pow_add_one_eq_dirichletEta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (-1 : ℂ) ^ (n + 1)) s = dirichletEta s := by
  have hs₁ : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hs, dirichletEta_eq_of_ne_one hs₁]

/-- On the right half-plane $\mathrm{Re}(s) > 0$ away from $s = 1$, `dirichletEta s` equals the
partial-summation integral $s \int_1^\infty (\sum_{1 \le k \le \lfloor t \rfloor} (-1)^{k + 1})
t^{-(s + 1)}\,dt$. -/
theorem dirichletEta_eq_mul_integral_of_ne_one {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    dirichletEta s =
      s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (-1 : ℂ) ^ (k + 1)) *
        (t : ℂ) ^ (-(s + 1)) := by
  rw [dirichletEta_eq_of_ne_one hs₁]
  exact TauCeti.one_sub_two_cpow_mul_riemannZeta_eq_mul_integral hs hs₁

/-- For every positive real number $\sigma > 0$, the real part of $\eta(\sigma)$ is strictly
positive. -/
theorem dirichletEta_ofReal_re_pos {σ : ℝ} (h₀ : 0 < σ) : 0 < (dirichletEta σ).re := by
  rcases lt_trichotomy σ 1 with hlt | rfl | hgt
  · have hs₁ : (σ : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
    have h2 : (2 : ℂ) ^ (1 - (σ : ℂ)) = ((2 : ℝ) ^ (1 - σ) : ℝ) := by
      rw [ofReal_cpow zero_le_two, ofReal_ofNat, ofReal_sub, ofReal_one]
    have hζ : riemannZeta σ < 0 := TauCeti.riemannZeta_lt_zero h₀ hlt
    have hζ_re : (riemannZeta σ).re < 0 := by simpa using (Complex.lt_def.mp hζ).1
    have hc : 1 - (2 : ℝ) ^ (1 - σ) < 0 :=
      sub_neg.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hlt))
    rw [dirichletEta_eq_of_ne_one hs₁, h2,
      show (1 : ℂ) - (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) = ((1 - (2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) by
        push_cast; rfl,
      re_ofReal_mul]
    exact mul_pos_of_neg_of_neg hc hζ_re
  · simpa using dirichletEta_one_pos
  · have hs₁ : (σ : ℂ) ≠ 1 := by exact_mod_cast hgt.ne'
    have h2 : (2 : ℂ) ^ (1 - (σ : ℂ)) = ((2 : ℝ) ^ (1 - σ) : ℝ) := by
      rw [ofReal_cpow zero_le_two, ofReal_ofNat, ofReal_sub, ofReal_one]
    have hc : 0 < 1 - (2 : ℝ) ^ (1 - σ) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hgt))
    rw [dirichletEta_eq_of_ne_one hs₁, h2,
      show (1 : ℂ) - (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) = ((1 - (2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) by
        push_cast; rfl,
      re_ofReal_mul]
    exact mul_pos hc (riemannZeta_re_pos_of_one_lt hgt)

end AnalyticDefinition

section LineZeros

open Complex

/-- For $k \in \mathbb{Z}$, the point $s_k = 1 + i\frac{2\pi k}{\log 2}$ on the vertical line
$\mathrm{Re}(s) = 1$ at which the factor $1 - 2^{1 - s}$ vanishes. -/
@[expose] noncomputable def dirichletEtaLineZero (k : ℤ) : ℂ :=
  1 + Complex.I * (2 * Real.pi * k / Real.log 2)

/-- Explicit formula for `dirichletEtaLineZero k`. -/
theorem dirichletEtaLineZero_def (k : ℤ) :
    dirichletEtaLineZero k = 1 + Complex.I * (2 * Real.pi * k / Real.log 2) :=
  rfl

/-- The real part of $s_k = 1 + i\frac{2\pi k}{\log 2}$ is $1$. -/
@[simp, grind =]
theorem dirichletEtaLineZero_re (k : ℤ) : (dirichletEtaLineZero k).re = 1 := by
  have h : (2 * (Real.pi : ℂ) * (k : ℂ) / (Real.log 2 : ℂ)) =
      ((2 * Real.pi * k / Real.log 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [dirichletEtaLineZero, h]
  simp only [add_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero, add_zero]

/-- The imaginary part of $s_k = 1 + i\frac{2\pi k}{\log 2}$ is $\frac{2\pi k}{\log 2}$. -/
@[simp, grind =]
theorem dirichletEtaLineZero_im (k : ℤ) :
    (dirichletEtaLineZero k).im = 2 * Real.pi * k / Real.log 2 := by
  have h : (2 * (Real.pi : ℂ) * (k : ℂ) / (Real.log 2 : ℂ)) =
      ((2 * Real.pi * k / Real.log 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [dirichletEtaLineZero, h]
  simp only [add_im, one_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, zero_add]

/-- At $k = 0$, the vertical-line point $s_0$ equals $1$. -/
@[simp, grind =]
theorem dirichletEtaLineZero_zero : dirichletEtaLineZero 0 = 1 := by
  simp [dirichletEtaLineZero]

/-- At $k = 1$, the vertical-line point $s_1$ equals $1 + i\frac{2\pi}{\log 2}$. -/
theorem dirichletEtaLineZero_one :
    dirichletEtaLineZero 1 = 1 + Complex.I * (2 * Real.pi / Real.log 2) := by
  simp [dirichletEtaLineZero]

/-- Negating the integer index conjugates the vertical-line point:
$s_{-k} = \overline{s_k}$ for every $k \in \mathbb{Z}$. -/
@[simp]
theorem dirichletEtaLineZero_neg (k : ℤ) :
    dirichletEtaLineZero (-k) = starRingEnd ℂ (dirichletEtaLineZero k) := by
  apply Complex.ext
  · simp
  · simp [neg_div, mul_neg]

/-- The map $k \mapsto s_k = 1 + i\frac{2\pi k}{\log 2}$ is injective on $\mathbb{Z}$. -/
theorem dirichletEtaLineZero_injective : Function.Injective dirichletEtaLineZero := by
  intro k m hkm
  have him := congrArg Complex.im hkm
  simp only [dirichletEtaLineZero_im] at him
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h1 : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * (m : ℝ) :=
    (div_left_inj₀ hlog).mp him
  exact Int.cast_injective (mul_left_cancel₀ hpi h1)

/-- Two vertical-line points $s_k$ and $s_m$ are equal if and only if $k = m$. -/
@[simp, grind =]
theorem dirichletEtaLineZero_inj {k m : ℤ} :
    dirichletEtaLineZero k = dirichletEtaLineZero m ↔ k = m :=
  dirichletEtaLineZero_injective.eq_iff

/-- The vertical-line point $s_k$ equals $1$ if and only if $k = 0$. -/
@[simp, grind =]
theorem dirichletEtaLineZero_eq_one_iff {k : ℤ} :
    dirichletEtaLineZero k = 1 ↔ k = 0 := by
  rw [← dirichletEtaLineZero_zero, dirichletEtaLineZero_inj]

/-- At every vertical-line point $s_k = 1 + i\frac{2\pi k}{\log 2}$, the factor $1 - 2^{1 - s}$
vanishes. -/
@[simp, grind =]
theorem one_sub_two_cpow_dirichletEtaLineZero (k : ℤ) :
    1 - (2 : ℂ) ^ (1 - dirichletEtaLineZero k) = 0 := by
  have hlog : (Real.log 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  rw [sub_eq_zero, eq_comm, cpow_def_of_ne_zero two_ne_zero, ← ofReal_ofNat,
    ← ofReal_log zero_le_two]
  have hexp : (Real.log 2 : ℂ) * (1 - dirichletEtaLineZero k) =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [dirichletEtaLineZero, Int.cast_neg]
    calc
      (Real.log 2 : ℂ) * (1 - (1 + Complex.I * (2 * Real.pi * k / Real.log 2))) =
          -Complex.I * (2 * Real.pi * k) * ((Real.log 2 : ℂ) / (Real.log 2 : ℂ)) := by ring
      _ = -Complex.I * (2 * Real.pi * k) * 1 := by rw [div_self hlog]
      _ = -(k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hexp]
  exact exp_eq_one_iff.mpr ⟨-k, rfl⟩

/-- The factor $1 - 2^{1 - s}$ vanishes at $s \in \mathbb{C}$ if and only if
$s = s_k = 1 + i\frac{2\pi k}{\log 2}$ for some $k \in \mathbb{Z}$. -/
theorem one_sub_two_cpow_eq_zero_iff {s : ℂ} :
    1 - (2 : ℂ) ^ (1 - s) = 0 ↔ ∃ k : ℤ, s = dirichletEtaLineZero k := by
  constructor
  · intro h
    have hlog : (Real.log 2 : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
    have hpow : (2 : ℂ) ^ (1 - s) = 1 := by
      simpa [eq_comm] using sub_eq_zero.mp h
    rw [cpow_def_of_ne_zero two_ne_zero, ← ofReal_ofNat, ← ofReal_log zero_le_two,
      exp_eq_one_iff] at hpow
    obtain ⟨n, hn⟩ := hpow
    refine ⟨-n, ?_⟩
    simp only [dirichletEtaLineZero, Int.cast_neg]
    have h1 : 1 - s = (n : ℂ) * (2 * Real.pi * Complex.I) / (Real.log 2 : ℂ) :=
      eq_div_of_mul_eq hlog (by linear_combination hn)
    calc
      s = 1 - (1 - s) := by ring
      _ = 1 - (n : ℂ) * (2 * Real.pi * Complex.I) / (Real.log 2 : ℂ) := by rw [h1]
      _ = 1 + Complex.I * (2 * Real.pi * -(n : ℂ) / (Real.log 2 : ℂ)) := by ring
  · rintro ⟨k, rfl⟩
    exact one_sub_two_cpow_dirichletEtaLineZero k

/-- Every zero of the factor $1 - 2^{1 - s}$ lies on the vertical line $\mathrm{Re}(s) = 1$. -/
theorem re_eq_one_of_one_sub_two_cpow_eq_zero {s : ℂ} (h : 1 - (2 : ℂ) ^ (1 - s) = 0) :
    s.re = 1 := by
  obtain ⟨k, rfl⟩ := one_sub_two_cpow_eq_zero_iff.mp h
  exact dirichletEtaLineZero_re k

/-- If $\mathrm{Re}(s) \neq 1$, then the factor $1 - 2^{1 - s}$ is nonzero. -/
theorem one_sub_two_cpow_ne_zero_of_re_ne_one {s : ℂ} (hs : s.re ≠ 1) :
    1 - (2 : ℂ) ^ (1 - s) ≠ 0 :=
  mt re_eq_one_of_one_sub_two_cpow_eq_zero hs

/-- For every nonzero integer $k \neq 0$, the vertical-line point $s_k$ is a zero of
`dirichletEta`. -/
theorem dirichletEta_dirichletEtaLineZero_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    dirichletEta (dirichletEtaLineZero k) = 0 := by
  have hne : dirichletEtaLineZero k ≠ 1 := dirichletEtaLineZero_eq_one_iff.not.mpr hk
  rw [dirichletEta_eq_of_ne_one hne, one_sub_two_cpow_dirichletEtaLineZero, zero_mul]

/-- At the vertical-line point $s_k$, the Dirichlet eta function vanishes if and only if
$k \neq 0$. -/
@[simp, grind =]
theorem dirichletEta_dirichletEtaLineZero_eq_zero_iff (k : ℤ) :
    dirichletEta (dirichletEtaLineZero k) = 0 ↔ k ≠ 0 := by
  constructor
  · rintro h rfl
    rw [dirichletEtaLineZero_zero] at h
    exact dirichletEta_one_ne_zero h
  · exact dirichletEta_dirichletEtaLineZero_of_ne_zero

/-- At $s_1 = 1 + i\frac{2\pi}{\log 2}$, the Dirichlet eta function vanishes. -/
@[simp]
theorem dirichletEta_dirichletEtaLineZero_one : dirichletEta (dirichletEtaLineZero 1) = 0 :=
  dirichletEta_dirichletEtaLineZero_of_ne_zero one_ne_zero

/-- At every vertical-line point $s_k = 1 + i\frac{2\pi k}{\log 2}$ ($k \in \mathbb{Z}$), the
Riemann zeta function is nonzero. -/
theorem riemannZeta_dirichletEtaLineZero_ne_zero (k : ℤ) :
    riemannZeta (dirichletEtaLineZero k) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp)

end LineZeros

section ZetaZeroAndQuotientRelations

open Complex Filter
open scoped Topology

/-- For any complex number $s \neq 1$, `dirichletEta s` vanishes if and only if either
$1 - 2^{1 - s} = 0$ or `riemannZeta s = 0`. -/
theorem dirichletEta_eq_zero_iff_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = 0 ↔ 1 - (2 : ℂ) ^ (1 - s) = 0 ∨ riemannZeta s = 0 := by
  rw [dirichletEta_eq_of_ne_one hs, mul_eq_zero]

/-- If `dirichletEta s = 0` for $s \in \mathbb{C}$, then either `riemannZeta s = 0` or
$1 - 2^{1 - s} = 0$. -/
theorem riemannZeta_eq_zero_or_one_sub_two_cpow_eq_zero_of_dirichletEta_eq_zero {s : ℂ}
    (h : dirichletEta s = 0) :
    riemannZeta s = 0 ∨ 1 - (2 : ℂ) ^ (1 - s) = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact absurd h dirichletEta_one_ne_zero
  · exact ((dirichletEta_eq_zero_iff_of_ne_one hs).mp h).symm

/-- Every zero of the Riemann zeta function is also a zero of the Dirichlet eta function. -/
theorem dirichletEta_eq_zero_of_riemannZeta_eq_zero {s : ℂ} (h : riemannZeta s = 0) :
    dirichletEta s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact absurd h riemannZeta_one_ne_zero
  · exact (dirichletEta_eq_zero_iff_of_ne_one hs).mpr (.inr h)

/-- Off the vertical line $\mathrm{Re}(s) = 1$, the Dirichlet eta function and the Riemann zeta
function have the exact same zeros. -/
theorem dirichletEta_eq_zero_iff_riemannZeta_eq_zero_of_re_ne_one {s : ℂ} (hs : s.re ≠ 1) :
    dirichletEta s = 0 ↔ riemannZeta s = 0 := by
  have hs1 : s ≠ 1 := fun h ↦ hs (by simp [h])
  rw [dirichletEta_eq_zero_iff_of_ne_one hs1]
  exact or_iff_right (one_sub_two_cpow_ne_zero_of_re_ne_one hs)

/-- On the vertical line $\mathrm{Re}(s) = 1$, `dirichletEta s` vanishes if and only if
$s = s_k = 1 + i\frac{2\pi k}{\log 2}$ for some nonzero integer $k \neq 0$. -/
theorem dirichletEta_eq_zero_iff_exists_lineZero_of_re_eq_one {s : ℂ} (hs : s.re = 1) :
    dirichletEta s = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ s = dirichletEtaLineZero k := by
  constructor
  · intro h
    rcases riemannZeta_eq_zero_or_one_sub_two_cpow_eq_zero_of_dirichletEta_eq_zero h with hζ | h2
    · exact absurd hζ (riemannZeta_ne_zero_of_one_le_re hs.ge)
    · obtain ⟨k, rfl⟩ := one_sub_two_cpow_eq_zero_iff.mp h2
      exact ⟨k, (dirichletEta_dirichletEtaLineZero_eq_zero_iff k).mp h, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact dirichletEta_dirichletEtaLineZero_of_ne_zero hk

/-- Whenever $1 - 2^{1 - s} \neq 0$, the Riemann zeta function is recovered by the pointwise
quotient $\zeta(s) = \eta(s) / (1 - 2^{1 - s})$. -/
theorem riemannZeta_eq_div_dirichletEta {s : ℂ} (hs : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    riemannZeta s = dirichletEta s / (1 - (2 : ℂ) ^ (1 - s)) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact hs (by simp)
  rw [dirichletEta_eq_of_ne_one hs1, mul_div_cancel_left₀ _ hs]

/-- For every $s \in \mathbb{C}$, the factor $1 - 2^{1 - z}$ is nonzero on a punctured neighborhood
of $s$ because the zeros $s_k$ of $1 - 2^{1 - z}$ are isolated. -/
theorem eventually_one_sub_two_cpow_ne_zero_nhdsNE (s : ℂ) :
    ∀ᶠ z : ℂ in 𝓝[≠] s, 1 - (2 : ℂ) ^ (1 - z) ≠ 0 := by
  by_cases hs0 : 1 - (2 : ℂ) ^ (1 - s) = 0
  · obtain ⟨k₀, rfl⟩ := one_sub_two_cpow_eq_zero_iff.mp hs0
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc : 0 < 2 * Real.pi / Real.log 2 := div_pos (mul_pos zero_lt_two Real.pi_pos) hlog
    have hU_open :
        IsOpen {z : ℂ | |z.im - (dirichletEtaLineZero k₀).im| < 2 * Real.pi / Real.log 2} :=
      isOpen_lt (continuous_abs.comp (continuous_im.sub continuous_const)) continuous_const
    have hsU : dirichletEtaLineZero k₀ ∈
        {z : ℂ | |z.im - (dirichletEtaLineZero k₀).im| < 2 * Real.pi / Real.log 2} := by
      change |(dirichletEtaLineZero k₀).im - (dirichletEtaLineZero k₀).im| <
        2 * Real.pi / Real.log 2
      simpa using hc
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hsU), self_mem_nhdsWithin] with z hzU hzs
      h0
    change |z.im - (dirichletEtaLineZero k₀).im| < 2 * Real.pi / Real.log 2 at hzU
    obtain ⟨k, rfl⟩ := one_sub_two_cpow_eq_zero_iff.mp h0
    have him : (dirichletEtaLineZero k).im - (dirichletEtaLineZero k₀).im =
        (2 * Real.pi / Real.log 2) * ((k - k₀ : ℤ) : ℝ) := by
      simp only [dirichletEtaLineZero_im, Int.cast_sub]
      ring
    rw [him, abs_mul, abs_of_pos hc] at hzU
    have hlt1 : |((k - k₀ : ℤ) : ℝ)| < 1 := by
      have hmul : (2 * Real.pi / Real.log 2) * |((k - k₀ : ℤ) : ℝ)| <
          (2 * Real.pi / Real.log 2) * 1 := by linarith
      exact lt_of_mul_lt_mul_left hmul hc.le
    have hk_eq : k = k₀ := by
      have h1 : |k - k₀| < (1 : ℤ) := by exact_mod_cast hlt1
      rw [abs_lt] at h1
      omega
    exact hzs (congrArg dirichletEtaLineZero hk_eq)
  · have hcont : ContinuousAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) s :=
      (((differentiableAt_id.const_sub (1 : ℂ)).const_cpow (.inl two_ne_zero)).const_sub
        (1 : ℂ)).continuousAt
    exact (hcont.eventually_ne hs0).filter_mono nhdsWithin_le_nhds

/-- For every complex number $s \neq 1$, the quotient $\eta(z) / (1 - 2^{1 - z})$ converges to
$\zeta(s)$ along the punctured neighborhood filter `𝓝[≠] s`. -/
theorem tendsto_dirichletEta_div_one_sub_two_cpow_nhdsNE {s : ℂ} (hs : s ≠ 1) :
    Tendsto (fun z : ℂ ↦ dirichletEta z / (1 - (2 : ℂ) ^ (1 - z))) (𝓝[≠] s)
      (𝓝 (riemannZeta s)) := by
  have hzeta : Tendsto riemannZeta (𝓝[≠] s) (𝓝 (riemannZeta s)) :=
    (differentiableAt_riemannZeta hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hzeta.congr' ?_
  filter_upwards [eventually_one_sub_two_cpow_ne_zero_nhdsNE s] with z hz
  exact riemannZeta_eq_div_dirichletEta hz

/-- At each vertical-line zero $s_k$ ($k \neq 0$) of $1 - 2^{1 - s}$, the simple zero of
`dirichletEta` cancels the simple pole of $(1 - 2^{1 - z})^{-1}$ so that
$\lim_{z \to s_k,\, z \neq s_k} \eta(z) / (1 - 2^{1 - z}) = \zeta(s_k)$. -/
theorem tendsto_dirichletEta_div_one_sub_two_cpow_dirichletEtaLineZero {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun z : ℂ ↦ dirichletEta z / (1 - (2 : ℂ) ^ (1 - z)))
      (𝓝[≠] dirichletEtaLineZero k) (𝓝 (riemannZeta (dirichletEtaLineZero k))) :=
  tendsto_dirichletEta_div_one_sub_two_cpow_nhdsNE
    (dirichletEtaLineZero_eq_one_iff.not.mpr hk)

/-- At every vertical-line point $s_k$ ($k \in \mathbb{Z}$), literal pointwise division
$\eta(s_k) / (1 - 2^{1 - s_k})$ evaluates to $0$ (by Mathlib's `z / 0 = 0` convention) and is
therefore unequal to $\zeta(s_k) \neq 0$, showing that the hypothesis $1 - 2^{1 - s} \neq 0$ in
`riemannZeta_eq_div_dirichletEta` is sharp. -/
theorem dirichletEta_div_one_sub_two_cpow_dirichletEtaLineZero_ne_riemannZeta (k : ℤ) :
    dirichletEta (dirichletEtaLineZero k) /
        (1 - (2 : ℂ) ^ (1 - dirichletEtaLineZero k)) ≠
      riemannZeta (dirichletEtaLineZero k) := by
  rw [one_sub_two_cpow_dirichletEtaLineZero k, div_zero]
  exact (riemannZeta_dirichletEtaLineZero_ne_zero k).symm

/-- Non-vacuity witness: there exists a complex number $s \in \mathbb{C}$ at which
`dirichletEta s = 0`. -/
theorem exists_dirichletEta_eq_zero : ∃ s : ℂ, dirichletEta s = 0 :=
  ⟨dirichletEtaLineZero 1, dirichletEta_dirichletEtaLineZero_one⟩

/-- Non-tautology witness: there exists a complex number $s \in \mathbb{C}$ at which
`dirichletEta s ≠ 0`. -/
theorem exists_dirichletEta_ne_zero : ∃ s : ℂ, dirichletEta s ≠ 0 :=
  ⟨1, dirichletEta_one_ne_zero⟩

end ZetaZeroAndQuotientRelations

section ContinuationSeriesAndMellin

open Complex Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff

/-- `dirichletEta` coincides identically on $\mathbb{C}$ with the canonical entire extension
`LSeries.entireExtension (fun n ↦ (-1 : ℂ) ^ (n + 1))`. -/
theorem dirichletEta_eq_entireExtension :
    dirichletEta = LSeries.entireExtension (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) := by
  ext s
  rcases eq_or_ne s 1 with rfl | hs
  · rw [dirichletEta_one, LSeries.entireExtension_neg_one_pow_add_one_one]
  · rw [dirichletEta_eq_of_ne_one hs, LSeries.entireExtension_neg_one_pow_add_one_of_ne_one hs]

/-- On the open half-plane $\mathrm{Re}(s) < 1$, `dirichletEta s` vanishes if and only if
`riemannZeta s` vanishes. -/
theorem dirichletEta_eq_zero_iff_riemannZeta_eq_zero_of_re_lt_one {s : ℂ} (hre1 : s.re < 1) :
    dirichletEta s = 0 ↔ riemannZeta s = 0 :=
  dirichletEta_eq_zero_iff_riemannZeta_eq_zero_of_re_ne_one hre1.ne

/-- For `1 < s.re`, `dirichletEta s` equals the alternating Dirichlet series
$\sum_{n=0}^\infty (-1)^n / (n + 1)^s$. -/
theorem dirichletEta_eq_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s = ∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [dirichletEta_eq_of_ne_one hs1, ← tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hs]
  refine tsum_congr fun n ↦ ?_
  rw [dirichletEtaTerm_def]

/-- For every `s : ℂ` with `0 < s.re`, the partial sums $\sum_{n=0}^{N-1} (-1)^n / (n + 1)^s$
converge to `dirichletEta s` as $N \to \infty$. -/
theorem tendsto_dirichletEta_sum_range_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
      atTop (𝓝 (dirichletEta s)) := by
  have htend :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, dirichletEtaTerm s n)
        atTop (𝓝 (dirichletEta s)) := by
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [dirichletEta_one]
      exact tendsto_sum_dirichletEtaTerm_one
    · rw [dirichletEta_eq_of_ne_one hs1]
      exact tendsto_sum_dirichletEtaTerm_of_ne_one hs hs1
  refine htend.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dirichletEtaTerm_def]

private lemma hasSum_one_div_exp_add_one {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * Real.exp (-((n : ℝ) + 1) * t))
      (1 / (Real.exp t + 1 : ℂ)) := by
  have habs : |-Real.exp (-t)| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-t) * (-Real.exp (-t)) ^ n)
      (Real.exp (-t) * (1 - (-Real.exp (-t)))⁻¹) :=
    (hasSum_geometric_of_abs_lt_one habs).mul_left (Real.exp (-t))
  have hval : Real.exp (-t) * (1 - (-Real.exp (-t)))⁻¹ = 1 / (Real.exp t + 1) := by
    rw [Real.exp_neg, sub_neg_eq_add, one_div, ← mul_inv]
    congr 1
    rw [mul_add, mul_one, mul_inv_cancel₀ (Real.exp_pos t).ne', add_comm]
  have hterm : (fun n : ℕ ↦ Real.exp (-t) * (-Real.exp (-t)) ^ n) =
      fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) * t) := by
    ext n
    rw [neg_pow, mul_left_comm, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hterm, hval] at hgeom
  simpa [Complex.ofReal_exp] using Complex.ofRealCLM.hasSum hgeom

private lemma locallyIntegrableOn_one_div_exp_add_one :
    LocallyIntegrableOn (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) (Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℂ) / ((Real.exp t + 1 : ℝ) : ℂ)) := by
    refine continuous_const.div (Complex.continuous_ofReal.comp (by fun_prop)) fun t ↦ ?_
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have heq : (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) =
      fun t : ℝ ↦ (1 : ℂ) / ((Real.exp t + 1 : ℝ) : ℂ) := by
    ext t
    simp
  rw [heq]
  exact hcont.locallyIntegrable.locallyIntegrableOn _

private lemma isBigO_atTop_one_div_exp_add_one :
    (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) =O[atTop] fun t : ℝ ↦ Real.exp (-1 * t) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ ?_)
  have hden_pos : (0 : ℝ) < Real.exp t + 1 := by positivity
  have hcoe : (Real.exp t + 1 : ℂ) = ((Real.exp t + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [one_div, hcoe, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, neg_one_mul, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos t) (by linarith)

private lemma isBigO_nhdsGT_one_div_exp_add_one :
    (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) =O[𝓝[>] 0] (· ^ (-0 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (eventually_mem_nhdsWithin.mono fun t _ ↦ ?_)
  have hden_ge : (1 : ℝ) ≤ Real.exp t + 1 := by linarith [Real.exp_pos t]
  have hcoe : (Real.exp t + 1 : ℂ) = ((Real.exp t + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [one_div, hcoe, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, one_mul]
  exact inv_le_one_of_one_le₀ hden_ge

private lemma mellin_one_div_exp_add_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) s = Complex.Gamma s * dirichletEta s := by
  have hm := hasSum_mellin (a := fun n : ℕ ↦ (-1 : ℂ) ^ n) (p := fun n : ℕ ↦ (n : ℝ) + 1)
    (F := fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ))
    (fun n ↦ Or.inr (by positivity)) (zero_lt_one.trans hs)
    (fun t ht ↦ hasSum_one_div_exp_add_one ht) ?_
  · rw [← hm.tsum_eq, dirichletEta_eq_tsum_of_one_lt_re hs, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    push_cast
    rw [mul_div_assoc]
  · simp only [norm_pow, norm_neg, norm_one, one_pow]
    have h_rpow : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re)) := by
      simpa using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1))
    refine h_rpow.congr fun n ↦ ?_
    rw [Real.rpow_neg (by positivity), inv_eq_one_div]

private lemma mellin_one_div_exp_add_one_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) s = Complex.Gamma s * dirichletEta s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let M : ℂ → ℂ := mellin (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ))
  let G : ℂ → ℂ := fun z ↦ Complex.Gamma z * dirichletEta z
  have hM_diff : DifferentiableOn ℂ M {z : ℂ | 0 < z.re} := fun z hz ↦
    (mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one locallyIntegrableOn_one_div_exp_add_one
      isBigO_atTop_one_div_exp_add_one isBigO_nhdsGT_one_div_exp_add_one hz).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := by
    intro z hz
    have hz_pos : 0 < z.re := hz
    have hΓ : DifferentiableAt ℂ Complex.Gamma z := by
      refine Complex.differentiableAt_Gamma z fun m hm ↦ ?_
      have hre : z.re = -(m : ℝ) := by simpa using congr_arg Complex.re hm
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (hΓ.mul (differentiable_dirichletEta z)).differentiableWithinAt
  have hev : M =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact mellin_one_div_exp_add_one_of_one_lt_re hz
  exact (hM_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hG_diff.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs

/-- Mellin transform identity
$\int_0^\infty \frac{t^{s-1}}{e^{xt} + 1}\,\mathrm{d}t = x^{-s}\,\Gamma(s)\,\eta(s)$
for every $s \in \mathbb{C}$ with $\mathrm{Re} s > 0$ and every real $x > 0$. -/
theorem integral_Ioi_cpow_sub_one_div_exp_add_one {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * t) + 1) =
      (x : ℂ) ^ (-s) * Complex.Gamma s * dirichletEta s := by
  have hcomp := mellin_comp_mul_left (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) s hx
  rw [mellin_one_div_exp_add_one_of_re_pos hs] at hcomp
  have hlhs : mellin (fun t : ℝ ↦ (1 : ℂ) / (Real.exp (x * t) + 1 : ℂ)) s =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * t) + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, mul_one_div, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [← hlhs, hcomp, smul_eq_mul, mul_assoc]

/-- The exponential pullback kernel $K_\delta(u) = e^{\delta u} / (e^{e^u} + 1)$ on $\mathbb{R}$,
arising from the logarithmic change of variables $t = e^u$ in the Fermi--Dirac Mellin integral. -/
@[expose] noncomputable def fermiMellinKernel (δ : ℝ) (u : ℝ) : ℂ :=
  ((Real.exp (δ * u) / (Real.exp (Real.exp u) + 1) : ℝ) : ℂ)

/-- Function-level unfolding of `fermiMellinKernel`. -/
theorem fermiMellinKernel_def (δ : ℝ) :
    fermiMellinKernel δ = fun u : ℝ ↦ ((Real.exp (δ * u) / (Real.exp (Real.exp u) + 1) : ℝ) : ℂ) :=
  rfl

private lemma exp_smul_cpow_sub_one_div_exp_add_one (δ ξ u : ℝ) :
    |Real.exp u| • ((Real.exp u : ℂ) ^ (((δ : ℂ) - 2 * Real.pi * ξ * Complex.I) - 1) /
        (Complex.exp (Real.exp u) + 1)) =
      Real.fourierChar (-(u * ξ)) • fermiMellinKernel δ u := by
  set s : ℂ := (δ : ℂ) - 2 * Real.pi * ξ * Complex.I
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, ← mul_div_assoc]
  have hpow1 : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ (s - 1) = (Real.exp u : ℂ) ^ s := by
    have hne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    conv_lhs => enter [1]; rw [← Complex.cpow_one (Real.exp u : ℂ)]
    rw [← Complex.cpow_add _ _ hne, add_sub_cancel]
  have hpow2 : (Real.exp u : ℂ) ^ s =
      (Real.fourierChar (-(u * ξ)) : ℂ) * (Real.exp (δ * u) : ℂ) := by
    have hne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos u).le,
      Real.log_exp, Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [s, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  rw [hpow1, hpow2]
  simp only [fermiMellinKernel, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_exp,
    Complex.ofReal_one, mul_div_assoc]
  rfl

private lemma integrableOn_fermi_mellin_Ioi {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) / (Complex.exp t + 1)) (Ioi 0) := by
  have hconv : MellinConvergent (fun t : ℝ ↦ (1 : ℂ) / (Real.exp t + 1 : ℂ)) s :=
    mellinConvergent_of_isBigO_rpow_exp zero_lt_one locallyIntegrableOn_one_div_exp_add_one
      isBigO_atTop_one_div_exp_add_one isBigO_nhdsGT_one_div_exp_add_one hs
  refine hconv.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, mul_one_div, Complex.ofReal_exp]

/-- For every $\delta > 0$, the exponential pullback kernel
$K_\delta(u) = e^{\delta u} / (e^{e^u} + 1)$ is Lebesgue-integrable on $\mathbb{R}$. -/
theorem integrable_fermiMellinKernel {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fermiMellinKernel δ) volume := by
  have hs : 0 < ((δ : ℂ) - 2 * Real.pi * (0 : ℝ) * Complex.I).re := by simp [hδ]
  have hint : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (((δ : ℂ) - 2 * Real.pi * (0 : ℝ) * Complex.I) - 1) /
        (Complex.exp t + 1)) (Real.exp '' univ) := by
    rw [Set.image_univ, Real.range_exp]
    exact integrableOn_fermi_mellin_Ioi hs
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    integrableOn_univ] at hint
  refine hint.congr (.of_forall fun u ↦ ?_)
  dsimp only
  rw [exp_smul_cpow_sub_one_div_exp_add_one δ 0 u]
  simp

/-- The Fourier transform of `fermiMellinKernel δ` ($\delta > 0$) is given by
$(\mathcal{F} K_\delta)(\xi) = \Gamma(\delta - 2\pi i \xi)\,\eta(\delta - 2\pi i \xi)$. -/
theorem fourier_fermiMellinKernel {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (fermiMellinKernel δ) ξ =
      Complex.Gamma ((δ : ℂ) - 2 * Real.pi * ξ * Complex.I) *
        dirichletEta ((δ : ℂ) - 2 * Real.pi * ξ * Complex.I) := by
  set s : ℂ := (δ : ℂ) - 2 * Real.pi * ξ * Complex.I
  have hs : 0 < s.re := by simp [s, hδ]
  rw [Real.fourier_real_eq]
  have hchg := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) / (Complex.exp t + 1))
  rw [Set.image_univ, Real.range_exp, setIntegral_univ] at hchg
  have heval := integral_Ioi_cpow_sub_one_div_exp_add_one hs zero_lt_one
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at heval
  calc
    ∫ u : ℝ, Real.fourierChar (-(u * ξ)) • fermiMellinKernel δ u
      = ∫ u : ℝ, |Real.exp u| •
          ((Real.exp u : ℂ) ^ (s - 1) / (Complex.exp (Real.exp u) + 1)) := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        exact (exp_smul_cpow_sub_one_div_exp_add_one δ ξ u).symm
    _ = ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp t + 1) := hchg.symm
    _ = Complex.Gamma s * dirichletEta s := heval

/-- For every $\delta > 0$, the Fourier transform of `fermiMellinKernel δ` is $C^\infty$
smooth on $\mathbb{R}$. -/
theorem contDiff_fourier_fermiMellinKernel {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (𝓕 (fermiMellinKernel δ)) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let γ : ℝ → ℂ := fun ξ ↦ (δ : ℂ) - (2 * Real.pi : ℂ) * Complex.ofRealCLM ξ * Complex.I
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    contDiff_const.sub ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  have hΓ_diff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    have hz_pos : 0 < z.re := hz
    have hΓ : DifferentiableAt ℂ Complex.Gamma z := by
      refine Complex.differentiableAt_Gamma z fun m hm ↦ ?_
      have hre : z.re = -(m : ℝ) := by simpa using congr_arg Complex.re hm
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hΓ.differentiableWithinAt
  have hΓ_smooth : ContDiffOn ℝ ∞ Complex.Gamma {z : ℂ | 0 < z.re} :=
    ((hΓ_diff.analyticOnNhd hopen).contDiffOn hopen.uniqueDiffOn).restrict_scalars ℝ
  have hη_smooth : ContDiff ℝ ∞ dirichletEta :=
    (differentiable_dirichletEta.contDiff (n := ∞)).restrict_scalars ℝ
  have hprod : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Complex.Gamma (γ ξ) * dirichletEta (γ ξ)) :=
    (hΓ_smooth.comp_contDiff hγ_smooth fun ξ ↦ by simp [γ, hδ]).mul (hη_smooth.comp hγ_smooth)
  have heq : 𝓕 (fermiMellinKernel δ) = fun ξ : ℝ ↦ Complex.Gamma (γ ξ) * dirichletEta (γ ξ) := by
    ext ξ
    exact fourier_fermiMellinKernel hδ ξ
  rwa [heq]

end ContinuationSeriesAndMellin

end PaperLib.DirichletEta
