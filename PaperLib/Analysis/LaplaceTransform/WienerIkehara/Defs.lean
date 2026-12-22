module

public import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Bandlimited Tauberian Kernel and Laplace–Fourier Bridge

This module constructs the normalized unit-mass bandlimited Schwartz Tauberian kernel $\Psi$, its
rescaled family $\Psi_R(v) := R\Psi(R v)$, and its compactly supported $C^1$ Fourier symbol
$\widehat{\Psi}$, and establishes the Fubini Laplace–Fourier identity, sequential Beppo-Levi
boundary passage, compact-interval Riemann–Lebesgue vanishing, and strip continuity passage
underlying the Wiener–Ikehara and Ikehara–Delange Tauberian theorems.

## Main declarations

- `LaplaceTransform.tauberianKernel`, `LaplaceTransform.tauberianKernelScale`,
  `LaplaceTransform.tauberianSymbol`: unit-mass non-negative Schwartz kernel, rescaled family,
  and compactly supported $C^1$ Fourier transform.
- `LaplaceTransform.tauberianKernelScale_eq_fourierIntegral`,
  `LaplaceTransform.tendsto_setIntegral_tauberianKernelScale_Icc`: Fourier inversion representation
  and concentration on $[-\eta, \eta]$ as $R \to +\infty$.
- `LaplaceTransform.laplace_tauberianKernelScale_eq_fourierIntegral`: Fubini Laplace–Fourier
  identity on $(0, \infty) \times [-R, R]$.
- `LaplaceTransform.integrableOn_of_exp_damped_tendsto`,
  `LaplaceTransform.integral_eq_of_exp_damped_tendsto`: sequential Beppo-Levi boundary passage as
  $\sigma_n \downarrow 0^+$.
- `LaplaceTransform.tendsto_intervalIntegral_fourier_atTop`,
  `LaplaceTransform.tendsto_boundary_strip_integral`: compact-interval Riemann–Lebesgue vanishing
  and boundary strip continuity passage.

## References

* N. Wiener (1932), Tauberian theorems, Annals of Mathematics 33(1), 1-100 (classical foundation
  for Tauberian kernels)
* S. Ikehara (1931), An extension of Landau's theorem in the analytical theory of numbers, J.
  Math. Phys. 10, 1-12 (Wiener-Ikehara Tauberian theorem)
* H. Delange (1954), Généralisation du théorème de Ikehara, Ann. Sci. Éc. Norm. Supér. 71(3),
  213-242 (Ikehara-Delange theorem cited in module docstring)
* J. Korevaar (2004), Tauberian Theory: A Century of Developments, Springer (standard textbook
  presentation of smooth bandlimited kernel proofs)
* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BandlimitedTauberianKernel

open Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace LaplaceTransform

/-- Unit-mass non-negative Schwartz Tauberian kernel $\Psi(v) := w_1(v) / \int_{\mathbb{R}} w_1$,
normalized from `LaplaceTransform.bandlimitedWeight1D`. -/
noncomputable def tauberianKernel (v : ℝ) : ℝ :=
  bandlimitedWeight1D v / ∫ t : ℝ, bandlimitedWeight1D t

/-- Rescaled unit-mass Schwartz Tauberian kernel $\Psi_R(v) := R \Psi(R v)$ for bandwidth
parameter $R \in \mathbb{R}$. -/
noncomputable def tauberianKernelScale (R v : ℝ) : ℝ :=
  R * tauberianKernel (R * v)

/-- Fourier transform $\widehat{\Psi}(u) := (\mathcal{F}\Psi)(u) = \int_{\mathbb{R}} \Psi(v)
\mathrm{e}^{-2\pi \mathrm{i} u v}\,\mathrm{d}v$ of `LaplaceTransform.tauberianKernel`. -/
noncomputable def tauberianSymbol (u : ℝ) : ℂ :=
  𝓕 (fun v : ℝ ↦ (tauberianKernel v : ℂ)) u

/-- Unfolding lemma for `LaplaceTransform.tauberianKernel`. -/
lemma tauberianKernel_def :
    tauberianKernel = fun v : ℝ ↦ bandlimitedWeight1D v / ∫ t : ℝ, bandlimitedWeight1D t :=
  rfl

/-- Unfolding lemma for `LaplaceTransform.tauberianKernelScale`. -/
lemma tauberianKernelScale_def (R : ℝ) :
    tauberianKernelScale R = fun v : ℝ ↦ R * tauberianKernel (R * v) :=
  rfl

/-- Unfolding lemma for `LaplaceTransform.tauberianSymbol`. -/
lemma tauberianSymbol_def :
    tauberianSymbol = fun u : ℝ ↦ 𝓕 (fun v : ℝ ↦ (tauberianKernel v : ℂ)) u :=
  rfl

/-- Pointwise evaluation of `LaplaceTransform.tauberianKernel`. -/
@[grind =]
lemma tauberianKernel_apply (v : ℝ) :
    tauberianKernel v = bandlimitedWeight1D v / ∫ t : ℝ, bandlimitedWeight1D t :=
  rfl

/-- Pointwise evaluation of `LaplaceTransform.tauberianKernelScale`. -/
@[grind =]
lemma tauberianKernelScale_apply (R v : ℝ) :
    tauberianKernelScale R v = R * tauberianKernel (R * v) :=
  rfl

/-- At bandwidth $R = 0$, the rescaled Tauberian kernel `LaplaceTransform.tauberianKernelScale`
vanishes identically. -/
@[simp, grind =]
lemma tauberianKernelScale_zero_left (v : ℝ) :
    tauberianKernelScale 0 v = 0 := by
  simp [tauberianKernelScale_apply]

/-- Pointwise evaluation of `LaplaceTransform.tauberianSymbol`. -/
@[grind =]
lemma tauberianSymbol_apply (u : ℝ) :
    tauberianSymbol u = 𝓕 (fun v : ℝ ↦ (tauberianKernel v : ℂ)) u :=
  rfl

/-- The normalized Tauberian kernel $\Psi$ is non-negative everywhere on $\mathbb{R}$. -/
theorem tauberianKernel_nonneg (v : ℝ) : 0 ≤ tauberianKernel v :=
  div_nonneg (bandlimitedWeight1D_nonneg v) integral_bandlimitedWeight1D_pos.le

/-- The normalized Tauberian kernel $\Psi$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_tauberianKernel : Continuous tauberianKernel :=
  continuous_bandlimitedWeight1D.div_const _

/-- The normalized Tauberian kernel $\Psi$ is integrable on $\mathbb{R}$. -/
theorem integrable_tauberianKernel : Integrable tauberianKernel :=
  integrable_bandlimitedWeight1D.div_const _

/-- The normalized Tauberian kernel $\Psi$ has total integral $1$ over $\mathbb{R}$. -/
@[simp, grind =]
theorem integral_tauberianKernel : (∫ v : ℝ, tauberianKernel v) = 1 := by
  simp_rw [tauberianKernel_apply]
  rw [integral_div, div_self integral_bandlimitedWeight1D_pos.ne']

/-- Rapid polynomial decay of $\Psi$: for every real exponent $E \in \mathbb{R}$, there exists
$C > 0$ such that $\Psi(v) \le C (1 + |v|)^{-E}$ for all $v \in \mathbb{R}$. -/
theorem tauberianKernel_decay (E : ℝ) :
    ∃ C > 0, ∀ v : ℝ, tauberianKernel v ≤ C * (1 + |v|) ^ (-E) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := bandlimitedWeight1D_decay E
  have hI : 0 < ∫ t : ℝ, bandlimitedWeight1D t := integral_bandlimitedWeight1D_pos
  refine ⟨C₀ / ∫ t : ℝ, bandlimitedWeight1D t, div_pos hC₀_pos hI, fun v ↦ ?_⟩
  rw [tauberianKernel_apply, div_mul_eq_mul_div, mul_comm C₀]
  exact div_le_div_of_nonneg_right (by linarith [hC₀ v]) hI.le

/-- For every real exponent $s \in \mathbb{R}$, the polynomially weighted kernel
$v \mapsto \Psi(v) (1 + |v|)^s$ is integrable on $\mathbb{R}$. -/
theorem integrable_tauberianKernel_mul_rpow (s : ℝ) :
    Integrable (fun v : ℝ ↦ tauberianKernel v * (1 + |v|) ^ s) := by
  have h : (fun v : ℝ ↦ tauberianKernel v * (1 + |v|) ^ s) =
      fun v : ℝ ↦ bandlimitedPower1D s v / ∫ t : ℝ, bandlimitedWeight1D t := by
    ext v
    rw [tauberianKernel_apply, bandlimitedPower1D_apply, div_mul_eq_mul_div]
  rw [h]
  exact (integrable_bandlimitedPower1D s).div_const _

private lemma integrable_tauberianKernel_ofReal :
    Integrable (fun v : ℝ ↦ (tauberianKernel v : ℂ)) :=
  Complex.ofRealCLM.integrable_comp integrable_tauberianKernel

private lemma integrable_mul_tauberianKernel_ofReal :
    Integrable (fun v : ℝ ↦ v • (tauberianKernel v : ℂ)) := by
  have hdom : Integrable (fun v : ℝ ↦ tauberianKernel v * (1 + |v|) ^ (1 : ℝ)) :=
    integrable_tauberianKernel_mul_rpow 1
  refine hdom.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
  · exact (continuous_id.smul
      (Complex.continuous_ofReal.comp continuous_tauberianKernel)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (tauberianKernel_nonneg v), Real.rpow_one, mul_comm |v|]
    exact mul_le_mul_of_nonneg_left (by linarith) (tauberianKernel_nonneg v)

/-- At frequency $u = 0$, the Fourier symbol $\widehat{\Psi}(0)$ equals $1$. -/
@[simp, grind =]
theorem tauberianSymbol_zero : tauberianSymbol 0 = 1 := by
  rw [tauberianSymbol_apply, Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hcomm := (Complex.ofRealCLM.integral_comp_comm integrable_tauberianKernel).symm
  simp_rw [Complex.ofRealCLM_apply] at hcomm
  rw [← hcomm, integral_tauberianKernel, Complex.ofReal_one]

/-- The Fourier symbol $\widehat{\Psi}(u)$ vanishes for all $|u| \ge 1$. -/
theorem tauberianSymbol_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) :
    tauberianSymbol u = 0 := by
  rw [tauberianSymbol_apply, Real.fourier_real_eq_integral_exp_smul]
  have hcongr : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * u) * Complex.I) •
      (tauberianKernel v : ℂ)) =
      fun v : ℝ ↦ ((∫ t : ℝ, bandlimitedWeight1D t : ℝ) : ℂ)⁻¹ *
        ((bandlimitedWeight1D v : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * u * v)) := by
    ext v
    rw [smul_eq_mul, tauberianKernel_apply, Complex.ofReal_div, div_eq_mul_inv]
    have hexp : (↑(-2 * Real.pi * v * u) * Complex.I : ℂ) =
        -2 * Real.pi * Complex.I * u * v := by
      push_cast
      ring
    rw [hexp]
    ring
  rw [hcongr, integral_const_mul, fourierIntegral_bandlimitedWeight1D_eq_zero hu, mul_zero]

/-- The Fourier symbol $\widehat{\Psi}$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_tauberianSymbol : Continuous tauberianSymbol :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) integrable_tauberianKernel_ofReal

/-- The Fourier symbol $\widehat{\Psi}$ has compact support contained in $[-1, 1]$ and is
therefore integrable on $\mathbb{R}$. -/
theorem integrable_tauberianSymbol : Integrable tauberianSymbol := by
  refine continuous_tauberianSymbol.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) 1) isCompact_Icc
    fun u hu ↦ ?_
  rw [Function.mem_support] at hu
  by_contra hnot
  apply hu
  apply tauberianSymbol_eq_zero_of_one_le_abs
  rw [mem_Icc, not_and_or] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

/-- For every $u \in \mathbb{R}$, $\widehat{\Psi}$ has derivative
$(\mathcal{F}(v \mapsto (-2\pi \mathrm{i} v)\Psi(v)))(u)$ at $u$. -/
theorem hasDerivAt_tauberianSymbol (u : ℝ) :
    HasDerivAt tauberianSymbol
      (𝓕 (fun v : ℝ ↦ (-2 * Real.pi * Complex.I * v) • (tauberianKernel v : ℂ)) u) u :=
  Real.hasDerivAt_fourier integrable_tauberianKernel_ofReal
    integrable_mul_tauberianKernel_ofReal u

/-- The derivative of $\widehat{\Psi}$ is continuous on $\mathbb{R}$. -/
theorem continuous_deriv_tauberianSymbol : Continuous (deriv tauberianSymbol) := by
  have heq : deriv tauberianSymbol =
      𝓕 (fun v : ℝ ↦ (-2 * Real.pi * Complex.I * v) • (tauberianKernel v : ℂ)) := by
    ext u
    exact (hasDerivAt_tauberianSymbol u).deriv
  rw [heq]
  refine VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) ?_
  have hrew : (fun v : ℝ ↦ (-2 * Real.pi * Complex.I * v) • (tauberianKernel v : ℂ)) =
      fun v : ℝ ↦ (-2 * Real.pi * Complex.I) * (v • (tauberianKernel v : ℂ)) := by
    ext v
    rw [smul_eq_mul, Complex.real_smul]
    ring
  rw [hrew]
  exact integrable_mul_tauberianKernel_ofReal.const_mul _

/-- For $R \ge 0$, the rescaled Tauberian kernel $\Psi_R$ is non-negative everywhere. -/
theorem tauberianKernelScale_nonneg {R : ℝ} (hR : 0 ≤ R) (v : ℝ) :
    0 ≤ tauberianKernelScale R v :=
  mul_nonneg hR (tauberianKernel_nonneg (R * v))

/-- The rescaled Tauberian kernel $\Psi_R$ is continuous in $v$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_tauberianKernelScale (R : ℝ) : Continuous (tauberianKernelScale R) :=
  continuous_const.mul (continuous_tauberianKernel.comp (continuous_const.mul continuous_id))

/-- For $R > 0$, the rescaled Tauberian kernel $\Psi_R$ is integrable on $\mathbb{R}$. -/
theorem integrable_tauberianKernelScale {R : ℝ} (hR : 0 < R) :
    Integrable (tauberianKernelScale R) :=
  (integrable_tauberianKernel.comp_mul_left' hR.ne').const_mul R

/-- For $R > 0$, the rescaled Tauberian kernel $\Psi_R$ has total integral $1$ over
$\mathbb{R}$. -/
@[simp, grind =]
theorem integral_tauberianKernelScale {R : ℝ} (hR : 0 < R) :
    (∫ v : ℝ, tauberianKernelScale R v) = 1 := by
  simp_rw [tauberianKernelScale_apply]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_inv, abs_of_pos hR, smul_eq_mul,
    integral_tauberianKernel, mul_one, mul_inv_cancel₀ hR.ne']

/-- Fourier inversion representation of $\Psi_R(v)$ for $R > 0$:
$\Psi_R(v) = \int_{-R}^R \widehat{\Psi}(u / R) \mathrm{e}^{2\pi \mathrm{i} u v}\,\mathrm{d}u.$ -/
theorem tauberianKernelScale_eq_fourierIntegral {R : ℝ} (hR : 0 < R) (v : ℝ) :
    (tauberianKernelScale R v : ℂ) =
      ∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * v) := by
  have hinv := congr_fun
    ((Complex.continuous_ofReal.comp continuous_tauberianKernel).fourierInv_fourier_eq
      integrable_tauberianKernel_ofReal integrable_tauberianSymbol) (R * v)
  dsimp only [Function.comp_apply] at hinv
  have hinv2 : (tauberianKernel (R * v) : ℂ) =
      ∫ w : ℝ, tauberianSymbol w *
        Complex.exp (2 * Real.pi * Complex.I * w * (R * v)) := by
    rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    congr 1 with w
    rw [smul_eq_mul, tauberianSymbol_apply, mul_comm]
    congr 2
    push_cast
    ring
  have hsupp : (∫ w : ℝ, tauberianSymbol w *
      Complex.exp (2 * Real.pi * Complex.I * w * (R * v))) =
      ∫ w in (-1 : ℝ)..1, tauberianSymbol w *
        Complex.exp (2 * Real.pi * Complex.I * w * (R * v)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ w : ℝ, (w ∈ Ioc (-1 : ℝ) 1 ↔ |w| < 1) := by
      have hdiff : ({(-1 : ℝ), 1} : Set ℝ).Countable := by simp
      filter_upwards [hdiff.ae_notMem volume] with w hw
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw
      rw [mem_Ioc, abs_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hw.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
    filter_upwards [hae] with w hw
    by_cases hlt : |w| < 1
    · rw [indicator_of_mem (hw.mpr hlt)]
    · rw [indicator_of_notMem (mt hw.mp hlt),
        tauberianSymbol_eq_zero_of_one_le_abs (not_lt.mp hlt), zero_mul]
  rw [tauberianKernelScale_apply, Complex.ofReal_mul, hinv2, hsupp]
  have hchg := intervalIntegral.integral_comp_div
    (fun w : ℝ ↦ tauberianSymbol w * Complex.exp (2 * Real.pi * Complex.I * w * (R * v)))
    hR.ne' (a := -R) (b := R)
  rw [neg_div, div_self hR.ne', Complex.real_smul] at hchg
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [← hchg]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 2
  push_cast
  field_simp [hR_ne]

/-- Concentration of $\Psi_R$ near $0$: for every $\eta > 0$,
$\lim_{R \to +\infty} \int_{[-\eta, \eta]} \Psi_R(v)\,\mathrm{d}v = 1$. -/
theorem tendsto_setIntegral_tauberianKernelScale_Icc {η : ℝ} (hη : 0 < η) :
    Tendsto (fun R : ℝ ↦ ∫ v in Icc (-η) η, tauberianKernelScale R v) atTop (𝓝 1) := by
  have hlim : Tendsto (fun R : ℝ ↦ ∫ u in (-R * η)..(R * η), tauberianKernel u)
      atTop (𝓝 (∫ u : ℝ, tauberianKernel u)) := by
    refine intervalIntegral_tendsto_integral integrable_tauberianKernel ?_ ?_
    · simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hη tendsto_id)
    · exact Filter.Tendsto.atTop_mul_const hη tendsto_id
  rw [integral_tauberianKernel] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hle : -η ≤ η := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  simp_rw [tauberianKernelScale_apply]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ hR.ne', smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hR.ne', one_mul, mul_neg, neg_mul]

end LaplaceTransform

end BandlimitedTauberianKernel

section LaplaceFourierBridge

open Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace LaplaceTransform

/-- Uniform boundedness of $\Psi_R$ on $\mathbb{R}$ for every fixed $R \in \mathbb{R}$. -/
lemma bounded_tauberianKernelScale (R : ℝ) :
    ∃ B ≥ 0, ∀ v : ℝ, |tauberianKernelScale R v| ≤ B := by
  obtain ⟨C, hC_pos, hC⟩ := tauberianKernel_decay 0
  refine ⟨|R| * C, by positivity, fun v ↦ ?_⟩
  rw [tauberianKernelScale_apply, abs_mul, abs_of_nonneg (tauberianKernel_nonneg _)]
  have hv := hC (R * v)
  rw [neg_zero, Real.rpow_zero, mul_one] at hv
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg R)

/-- If $x \mapsto \mathrm{e}^{-\sigma x} f(x)$ is integrable on $(0, \infty)$, then
$x \mapsto \mathrm{e}^{-\sigma x} f(x) \Psi_R(T - x)$ is integrable on $(0, \infty)$ for all
$R, T \in \mathbb{R}$. -/
lemma integrableOn_exp_neg_mul_tauberianKernelScale {f : ℝ → ℝ} {σ : ℝ}
    (hf : IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0)) (R T : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x * tauberianKernelScale R (T - x))
      (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := bounded_tauberianKernelScale R
  have hcont : Continuous (fun x : ℝ ↦ tauberianKernelScale R (T - x)) :=
    (continuous_tauberianKernelScale R).comp (continuous_const.sub continuous_id)
  refine (hf.norm.const_mul B).mono'
    (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB (T - x)) (abs_nonneg _)

/-- Fubini Laplace–Fourier identity: for $R > 0$ and any $f : \mathbb{R} \to \mathbb{R}$ with
$x \mapsto \mathrm{e}^{-\sigma x} f(x)$ integrable on $(0, \infty)$,
$\int_0^\infty \mathrm{e}^{-\sigma x} f(x) \Psi_R(T - x)\,\mathrm{d}x =
  \int_{-R}^R \widehat{\Psi}(u / R) \mathrm{e}^{2\pi \mathrm{i} u T}
    \left(\int_0^\infty f(x) \mathrm{e}^{-(\sigma + 2\pi \mathrm{i} u) x}\,\mathrm{d}x\right)
    \mathrm{d}u.$ -/
theorem laplace_tauberianKernelScale_eq_fourierIntegral {f : ℝ → ℝ} {σ R : ℝ}
    (hf : IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0)) (hR : 0 < R) (T : ℝ) :
    ((∫ x in Ioi 0, Real.exp (-σ * x) * f x * tauberianKernelScale R (T - x) : ℝ) : ℂ) =
      ∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        ∫ x in Ioi 0, (f x : ℂ) *
          Complex.exp (-((σ : ℂ) + 2 * Real.pi * Complex.I * u) * x) := by
  let μ₁ : Measure ℝ := volume.restrict (Ioi 0)
  let μ₂ : Measure ℝ := volume.restrict (Ioc (-R) R)
  let H : ℝ → ℝ → ℂ := fun x u ↦
    ((Real.exp (-σ * x) * f x : ℝ) : ℂ) *
      (tauberianSymbol (u / R) * Complex.exp (2 * Real.pi * Complex.I * u * (T - x)))
  have hle : -R ≤ R := by linarith
  have h_prod : Integrable (Function.uncurry H) (μ₁.prod μ₂) := by
    have hg1 : Integrable (fun x : ℝ ↦ ‖Real.exp (-σ * x) * f x‖) μ₁ := hf.norm
    have hg2 : Integrable (fun u : ℝ ↦ ‖tauberianSymbol (u / R)‖) μ₂ := by
      have hc : Continuous (fun u : ℝ ↦ ‖tauberianSymbol (u / R)‖) :=
        (continuous_tauberianSymbol.comp (continuous_id.div_const R)).norm
      exact hc.integrableOn_Ioc
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        ‖Real.exp (-σ * p.1) * f p.1‖ * ‖tauberianSymbol (p.2 / R)‖) (μ₁.prod μ₂) :=
      hg1.mul_prod hg2
    have hmeas1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ((Real.exp (-σ * p.1) * f p.1 : ℝ) : ℂ)) (μ₁.prod μ₂) :=
      (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable.comp_fst
    have hmeas2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ tauberianSymbol (p.2 / R) *
          Complex.exp (2 * Real.pi * Complex.I * p.2 * (T - p.1))) (μ₁.prod μ₂) :=
      (Continuous.aestronglyMeasurable (by fun_prop))
    refine hdom.mono' (hmeas1.mul hmeas2) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * p.2 * (T - p.1))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * p.2 * (T - p.1) =
          ↑(2 * Real.pi * p.2 * (T - p.1)) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, Complex.norm_real, hexp_norm, mul_one]
  calc
    ((∫ x in Ioi 0, Real.exp (-σ * x) * f x * tauberianKernelScale R (T - x) : ℝ) : ℂ) =
      ∫ x in Ioi 0, ((Real.exp (-σ * x) * f x : ℝ) : ℂ) *
        (tauberianKernelScale R (T - x) : ℂ) := by
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
        (integrableOn_exp_neg_mul_tauberianKernelScale hf R T)]
      congr 1 with x
      simp [Complex.ofReal_mul]
    _ = ∫ x, (∫ u, H x u ∂μ₂) ∂μ₁ := by
      congr 1 with x
      rw [tauberianKernelScale_eq_fourierIntegral hR (T - x),
        intervalIntegral.integral_of_le hle, ← integral_const_mul]
      congr 1 with u
      simp [H, Complex.ofReal_sub]
    _ = ∫ u, (∫ x, H x u ∂μ₁) ∂μ₂ := MeasureTheory.integral_integral_swap h_prod
    _ = ∫ u in (-R)..R, tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) *
          ∫ x in Ioi 0, (f x : ℂ) *
            Complex.exp (-((σ : ℂ) + 2 * Real.pi * Complex.I * u) * x) := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [H]
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      have hexp : Complex.exp (↑(-σ * x)) *
          Complex.exp (2 * Real.pi * Complex.I * u * (T - x)) =
          Complex.exp (2 * Real.pi * Complex.I * u * T) *
            Complex.exp (-((σ : ℂ) + 2 * Real.pi * Complex.I * u) * x) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (↑(-σ * x)) * (f x : ℂ) *
            (tauberianSymbol (u / R) * Complex.exp (2 * Real.pi * Complex.I * u * (T - x))) =
          tauberianSymbol (u / R) * (f x : ℂ) *
            (Complex.exp (↑(-σ * x)) * Complex.exp (2 * Real.pi * Complex.I * u * (T - x))) := by
          ring
        _ = tauberianSymbol (u / R) * Complex.exp (2 * Real.pi * Complex.I * u * T) *
              ((f x : ℂ) * Complex.exp (-((σ : ℂ) + 2 * Real.pi * Complex.I * u) * x)) := by
          rw [hexp]
          ring

/-- If complexified exponentially damped real integrals converge to $Z \in \mathbb{C}$, then
$\mathrm{Im}\,Z = 0$. -/
theorem im_eq_zero_of_exp_damped_tendsto {g : ℝ → ℝ} {δ : ℝ} {Z : ℂ}
    (hlim : Tendsto (fun n : ℕ ↦
      ((∫ x in Ioi 0, Real.exp (-(δ / ((n : ℝ) + 2)) * x) * g x : ℝ) : ℂ)) atTop (𝓝 Z)) :
    Z.im = 0 := by
  have him_lim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 Z.im) := by
    simpa only [Function.comp_def, Complex.ofReal_im] using
      (Complex.continuous_im.tendsto Z).comp hlim
  exact (tendsto_nhds_unique tendsto_const_nhds him_lim).symm

/-- If $g \ge 0$ on $(0, \infty)$ and complexified exponentially damped integrals converge to
$Z \in \mathbb{C}$, then $\mathrm{Re}\,Z \ge 0$. -/
theorem re_nonneg_of_exp_damped_tendsto {g : ℝ → ℝ} {δ : ℝ} {Z : ℂ}
    (hg_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (hlim : Tendsto (fun n : ℕ ↦
      ((∫ x in Ioi 0, Real.exp (-(δ / ((n : ℝ) + 2)) * x) * g x : ℝ) : ℂ)) atTop (𝓝 Z)) :
    0 ≤ Z.re := by
  have hre_lim : Tendsto (fun n : ℕ ↦
      ∫ x in Ioi 0, Real.exp (-(δ / ((n : ℝ) + 2)) * x) * g x) atTop (𝓝 Z.re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto Z).comp hlim
  exact ge_of_tendsto' hre_lim fun n ↦ setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg (Real.exp_pos _).le (hg_nonneg x hx)

private lemma lintegral_ofReal_eq_of_exp_damped_tendsto {g : ℝ → ℝ} {δ : ℝ} {Z : ℂ}
    (hδ : 0 < δ) (hg_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (hg_int : ∀ σ ∈ Ioo 0 δ, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * g x) (Ioi 0))
    (hlim : Tendsto (fun n : ℕ ↦
      ((∫ x in Ioi 0, Real.exp (-(δ / ((n : ℝ) + 2)) * x) * g x : ℝ) : ℂ)) atTop (𝓝 Z)) :
    (∫⁻ x in Ioi 0, ENNReal.ofReal (g x)) = ENNReal.ofReal Z.re := by
  let σ : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hσ_mem : ∀ n : ℕ, σ n ∈ Ioo 0 δ := fun n ↦
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hσ_anti : Antitone σ := fun m n hmn ↦
    div_le_div_of_nonneg_left hδ.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)
  have hσ_lim : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [σ, Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  have hre_lim : Tendsto (fun n : ℕ ↦ ∫ x in Ioi 0, Real.exp (-σ n * x) * g x)
      atTop (𝓝 Z.re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto Z).comp hlim
  let Fn : ℕ → ℝ → ENNReal := fun n x ↦ ENNReal.ofReal (Real.exp (-σ n * x) * g x)
  have h_mct : Tendsto (fun n : ℕ ↦ ∫⁻ x in Ioi 0, Fn n x) atTop
      (𝓝 (∫⁻ x in Ioi 0, ENNReal.ofReal (g x))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hg_int (σ n) (hσ_mem n)).aestronglyMeasurable.aemeasurable) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx m n hmn
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hσ_anti hmn, mem_Ioi.mp hx])) (hg_nonneg x hx))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-σ n * x)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, neg_mul, zero_mul, neg_zero, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp ((hσ_lim.neg).mul_const x)
      simpa only [one_mul] using hexp.mul_const (g x)
  have h_lint_eq : ∀ n : ℕ, (∫⁻ x in Ioi 0, Fn n x) =
      ENNReal.ofReal (∫ x in Ioi 0, Real.exp (-σ n * x) * g x) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hg_int (σ n) (hσ_mem n))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.exp_pos _).le (hg_nonneg x hx))).symm
  have h_ofReal_lim : Tendsto (fun n : ℕ ↦ ∫⁻ x in Ioi 0, Fn n x) atTop
      (𝓝 (ENNReal.ofReal Z.re)) := by
    simp_rw [h_lint_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hre_lim
  exact tendsto_nhds_unique h_mct h_ofReal_lim

/-- Sequential Beppo-Levi integrability as $\sigma_n \downarrow 0^+$: if $g \ge 0$ on $(0, \infty)$,
$x \mapsto \mathrm{e}^{-\sigma x} g(x)$ is integrable on $(0, \infty)$ for all
$\sigma \in (0, \delta)$, and the complexified damped integrals along $\sigma_n = \delta / (n + 2)$
converge to $Z \in \mathbb{C}$, then $g$ is integrable on $(0, \infty)$. -/
theorem integrableOn_of_exp_damped_tendsto {g : ℝ → ℝ} {δ : ℝ} {Z : ℂ}
    (hδ : 0 < δ) (hg_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (hg_int : ∀ σ ∈ Ioo 0 δ, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * g x) (Ioi 0))
    (hlim : Tendsto (fun n : ℕ ↦
      ((∫ x in Ioi 0, Real.exp (-(δ / ((n : ℝ) + 2)) * x) * g x : ℝ) : ℂ)) atTop (𝓝 Z)) :
    IntegrableOn g (Ioi 0) := by
  have hσ0 : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    have heq : g = fun x : ℝ ↦ Real.exp (δ / 2 * x) * (Real.exp (-(δ / 2) * x) * g x) := by
      ext x; rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hg_int (δ / 2) hσ0).aestronglyMeasurable
  refine ⟨hg_meas, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (∫⁻ x in Ioi 0, ‖g x‖ₑ) = ∫⁻ x in Ioi 0, ENNReal.ofReal (g x) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ Real.eNorm_eq_ofReal (hg_nonneg x hx)
  rw [hnorm, lintegral_ofReal_eq_of_exp_damped_tendsto hδ hg_nonneg hg_int hlim]
  exact ENNReal.ofReal_lt_top

/-- Sequential Beppo-Levi integral evaluation as $\sigma_n \downarrow 0^+$: if $g \ge 0$ on
$(0, \infty)$, $x \mapsto \mathrm{e}^{-\sigma x} g(x)$ is integrable on $(0, \infty)$ for all
$\sigma \in (0, \delta)$, and the complexified damped integrals along $\sigma_n = \delta / (n + 2)$
converge to $Z \in \mathbb{C}$, then $\int_0^\infty g(x)\,\mathrm{d}x = Z$. -/
theorem integral_eq_of_exp_damped_tendsto {g : ℝ → ℝ} {δ : ℝ} {Z : ℂ}
    (hδ : 0 < δ) (hg_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (hg_int : ∀ σ ∈ Ioo 0 δ, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * g x) (Ioi 0))
    (hlim : Tendsto (fun n : ℕ ↦
      ((∫ x in Ioi 0, Real.exp (-(δ / ((n : ℝ) + 2)) * x) * g x : ℝ) : ℂ)) atTop (𝓝 Z)) :
    ((∫ x in Ioi 0, g x : ℝ) : ℂ) = Z := by
  have hg_int0 := integrableOn_of_exp_damped_tendsto hδ hg_nonneg hg_int hlim
  have hg_val : ∫ x in Ioi 0, g x = Z.re := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg) hg_int0.aestronglyMeasurable,
      lintegral_ofReal_eq_of_exp_damped_tendsto hδ hg_nonneg hg_int hlim,
      ENNReal.toReal_ofReal (re_nonneg_of_exp_damped_tendsto hg_nonneg hlim)]
  apply Complex.ext
  · rw [Complex.ofReal_re, hg_val]
  · rw [Complex.ofReal_im, im_eq_zero_of_exp_damped_tendsto hlim]

/-- Compact-interval Riemann–Lebesgue lemma: for any $R > 0$ and any $\Phi : \mathbb{R} \to
\mathbb{C}$, $\lim_{T \to +\infty} \int_{-R}^R \Phi(u) \mathrm{e}^{2\pi \mathrm{i} u T}\,\mathrm{d}u
= 0$. -/
lemma tendsto_intervalIntegral_fourier_atTop {R : ℝ} (hR : 0 < R) (Φ : ℝ → ℂ) :
    Tendsto (fun T : ℝ ↦
      ∫ u in (-R)..R, Φ u * Complex.exp (2 * Real.pi * Complex.I * u * T)) atTop (𝓝 0) := by
  let ψ : ℝ → ℂ := indicator (Ioc (-R) R) Φ
  have hcocomp : Tendsto (fun T : ℝ ↦ -T) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_neg_atTop_atBot.mono_right le_sup_left
  have hrl : Tendsto (fun T : ℝ ↦ 𝓕 ψ (-T)) atTop (𝓝 0) :=
    (Real.zero_at_infty_fourier ψ).comp hcocomp
  refine hrl.congr fun T ↦ ?_
  have hle : -R ≤ R := by linarith
  rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le hle,
    ← integral_indicator measurableSet_Ioc]
  congr 1 with u
  by_cases hu : u ∈ Ioc (-R) R
  · simp only [ψ, indicator_of_mem hu, smul_eq_mul, mul_comm (Φ u)]
    congr 2
    push_cast
    ring
  · simp [ψ, indicator_of_notMem hu]

/-- Boundary continuity passage on $[-R, R]$: if $Q : \mathbb{C} \to \mathbb{C}$ is continuous on
$\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z \le \delta\}$ ($\delta > 0$) and $\sigma_n \in
[0, \delta]$ tends to $0$, then the weighted boundary integral along $\mathrm{Re}\,z = \sigma_n$
converges to the integral along $\mathrm{i}\mathbb{R}$. -/
lemma tendsto_boundary_strip_integral {Q : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hQ : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ}) {σ : ℕ → ℝ}
    (hσ_mem : ∀ n, σ n ∈ Icc 0 δ) (hσ_lim : Tendsto σ atTop (𝓝 0)) (T : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        Q ((σ n : ℂ) + 2 * Real.pi * Complex.I * u))
      atTop
      (𝓝 (∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        Q (2 * Real.pi * Complex.I * u))) := by
  have hle : -R ≤ R := by linarith
  simp_rw [intervalIntegral.integral_of_le hle]
  let Kset : Set ℂ :=
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + 2 * Real.pi * Complex.I * p.2) '' (Icc 0 δ ×ˢ Icc (-R) R)
  have hK_compact : IsCompact Kset :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hK_sub : Kset ⊆ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} := by
    rintro _ ⟨⟨s, u⟩, ⟨hs, _⟩, rfl⟩
    have hre : ((s : ℂ) + 2 * Real.pi * Complex.I * u).re = s := by simp
    exact ⟨hre.symm ▸ hs.1, hre.symm ▸ hs.2⟩
  obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn (hQ.mono hK_sub)
  have hdom : IntegrableOn
      (fun u : ℝ ↦ ‖tauberianSymbol (u / R)‖ * max B 0) (Ioc (-R) R) := by
    have hc : Continuous (fun u : ℝ ↦ ‖tauberianSymbol (u / R)‖ * max B 0) :=
      ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).norm).mul continuous_const
    exact hc.integrableOn_Ioc
  refine tendsto_integral_of_dominated_convergence
    (fun u ↦ ‖tauberianSymbol (u / R)‖ * max B 0) ?_ hdom ?_ ?_
  · intro n
    have hc : ContinuousOn (fun u : ℝ ↦ tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        Q ((σ n : ℂ) + 2 * Real.pi * Complex.I * u)) (Icc (-R) R) := by
      refine ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).continuousOn.mul
        (Continuous.continuousOn (by fun_prop))).mul ?_
      refine hQ.comp (Continuous.continuousOn (by fun_prop)) fun u _ ↦ ?_
      have hre : ((σ n : ℂ) + 2 * Real.pi * Complex.I * u).re = σ n := by simp
      exact ⟨hre.symm ▸ (hσ_mem n).1, hre.symm ▸ (hσ_mem n).2⟩
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hQ_mem : (σ n : ℂ) + 2 * Real.pi * Complex.I * u ∈ Kset :=
      ⟨(σ n, u), ⟨hσ_mem n, Ioc_subset_Icc_self hu⟩, rfl⟩
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * u * T)‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * u * T =
          ↑(2 * Real.pi * u * T) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp_norm, mul_one]
    exact mul_le_mul_of_nonneg_left ((hB _ hQ_mem).trans (le_max_left B 0)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    refine Filter.Tendsto.mul tendsto_const_nhds ?_
    have hz_mem : (2 * Real.pi * Complex.I * u : ℂ) ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ} := by
      have hre : (2 * (Real.pi : ℂ) * Complex.I * u).re = 0 := by simp
      exact ⟨hre.symm ▸ le_rfl, hre.symm ▸ hδ.le⟩
    have hseq : Tendsto (fun n : ℕ ↦ (σ n : ℂ) + 2 * Real.pi * Complex.I * u) atTop
        (𝓝[{z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ}] (2 * Real.pi * Complex.I * u)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · simpa only [Function.comp_def, Complex.ofReal_zero, zero_add] using
          ((Complex.continuous_ofReal.tendsto 0).comp hσ_lim).add tendsto_const_nhds
      · have hre : ((σ n : ℂ) + 2 * Real.pi * Complex.I * u).re = σ n := by simp
        exact ⟨hre.symm ▸ (hσ_mem n).1, hre.symm ▸ (hσ_mem n).2⟩
    exact (hQ _ hz_mem).tendsto.comp hseq

end LaplaceTransform

end LaplaceFourierBridge
