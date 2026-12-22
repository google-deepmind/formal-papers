module

public import PaperLib.Analysis.ODE.Hayes
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Fundamental Solution, Variation of Constants, and Linearized Stability for Scalar Delay Equations

Constructs the Bellman--Cooke / Hale--Verduyn Lunel fundamental solution $X(t)$ for autonomous
scalar constant-delay differential equations
$$x'(t) = a x(t) + b x(t - \tau), \qquad \tau \ge 0,$$
when every characteristic root of $\Delta_{a,b,\tau}(z) = z - a - b e^{-\tau z}$ lies in the
open left half-plane $\mathrm{Re}(z) < 0$. Establishes the spectral abscissa gap and resolvent
lower bound, constructs $X$ with exponential decay via shifted Bromwich contour inversion, proves
the variation-of-constants representation for forced linear equations, and deduces the Principle
of Linearized Stability (Lyapunov asymptotic stability of the zero equilibrium) for nonlinear
scalar delay equations $x'(t) = f(x(t), x(t - \tau))$.

## Main declarations

* Spectral gap: `ODE.exists_spectralGap_hayesCharFun`.
* Fundamental solution: `ODE.exists_expDecay_scalarDelayFundamental`.
* Variation of constants: `ODE.scalarDelay_variation_of_constants`.
* Principle of Linearized Stability: `ODE.nonlinearScalarDelay_lyapunovStableOn`,
  `ODE.nonlinearScalarDelay_lyapunovStable_zero`.
* Concrete witnesses: `ODE.exists_expDecay_scalarDelayFundamental_unit_zero_neg_one`,
  `ODE.nonlinearScalarDelay_lyapunovStable_zero_unit_delay_damped`,
  `ODE.not_forall_re_neg_hayesCharFun_unit_zero_neg_pi_div_two`.

## References

* Prajakta Rajmane, Jayvant Patade, M. T. Gophane, *Existence and Uniqueness Theorems for
  Differential Equations with Proportional Delay*, arXiv:2303.09543 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace ODE

/-! ### 1. Spectral Abscissa Gap and Resolvent Lower Bound -/

section SpectralGap

private lemma continuous_hayesCharFun (a b τ : ℝ) : Continuous (hayesCharFun a b τ) := by
  have h : hayesCharFun a b τ =
      fun z : ℂ ↦ z - (a : ℂ) - (b : ℂ) * Complex.exp (-(τ : ℂ) * z) := by
    ext z; simp [hayesCharFun_apply]
  rw [h]
  exact (continuous_id.sub continuous_const).sub
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))

private lemma norm_shift_add_ge {c₀ σ₁ : ℝ} (hσ₁ : -c₀ < σ₁) :
    ∃ c > 0, ∀ z : ℂ, σ₁ ≤ z.re → c * (1 + ‖z‖) ≤ ‖z + (c₀ : ℂ)‖ := by
  set δ : ℝ := σ₁ + c₀
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set K : ℝ := (1 + |c₀|) / δ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / K, by positivity, fun z hz ↦ ?_⟩
  have hge : δ ≤ ‖z + (c₀ : ℂ)‖ := by
    calc δ ≤ z.re + c₀ := by dsimp [δ]; linarith
      _ = (z + (c₀ : ℂ)).re := by simp
      _ ≤ |(z + (c₀ : ℂ)).re| := le_abs_self _
      _ ≤ ‖z + (c₀ : ℂ)‖ := Complex.abs_re_le_norm _
  have hle : 1 + ‖z‖ ≤ K * ‖z + (c₀ : ℂ)‖ := by
    have hnz : ‖z‖ ≤ ‖z + (c₀ : ℂ)‖ + |c₀| := by
      have hdecomp : z = (z + (c₀ : ℂ)) - (c₀ : ℂ) := by ring
      calc ‖z‖ = ‖(z + (c₀ : ℂ)) - (c₀ : ℂ)‖ := congrArg norm hdecomp
        _ ≤ ‖z + (c₀ : ℂ)‖ + ‖(c₀ : ℂ)‖ := norm_sub_le _ _
        _ = ‖z + (c₀ : ℂ)‖ + |c₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 + |c₀| = ((1 + |c₀|) / δ) * δ := by field_simp
    have h2 : ((1 + |c₀|) / δ) * δ ≤ ((1 + |c₀|) / δ) * ‖z + (c₀ : ℂ)‖ := by gcongr
    have hK_eq : K = (1 + |c₀|) / δ + 1 := rfl
    rw [hK_eq]
    linarith
  rw [one_div, inv_mul_le_iff₀ hK]
  exact hle

private lemma norm_le_of_hayesCharFun_eq_zero {a b τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ}
    (hz : hayesCharFun a b τ z = 0) (hre : -1 ≤ z.re) :
    ‖z‖ ≤ |a| + |b| * Real.exp τ := by
  have heq : z = (a : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z) := by
    rw [hayesCharFun_apply] at hz; linear_combination hz
  calc ‖z‖
      = ‖(a : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ := congrArg norm heq
    _ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ := norm_add_le _ _
    _ = |a| + |b| * Real.exp ((-(τ : ℂ) * z).re) := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp]
    _ ≤ |a| + |b| * Real.exp τ := by
        have hre_le : (-(τ : ℂ) * z).re ≤ τ := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
          nlinarith
        gcongr

private lemma exists_spectralGap_tau_zero {a b : ℝ}
    (hroots : ∀ z : ℂ, hayesCharFun a b 0 z = 0 → z.re < 0) :
    ∃ σ₀ < 0, (∀ z : ℂ, σ₀ ≤ z.re → hayesCharFun a b 0 z ≠ 0) ∧
      ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ c > 0, ∀ z : ℂ, σ₁ ≤ z.re →
        c * (1 + ‖z‖) ≤ ‖hayesCharFun a b 0 z‖ := by
  have hab_neg : a + b < 0 := by
    have h0 : hayesCharFun a b 0 ((a + b : ℝ) : ℂ) = 0 := by
      simp [hayesCharFun_apply]
    simpa using hroots _ h0
  refine ⟨(a + b) / 2, by linarith, ?_, ?_⟩
  · intro z hz hzero
    have hre : (hayesCharFun a b 0 z).re = z.re - (a + b) := by
      simp [hayesCharFun_apply]; ring
    rw [hzero, Complex.zero_re] at hre
    linarith
  · intro σ₁ hσ₁
    obtain ⟨c, hc, hb⟩ := norm_shift_add_ge (c₀ := -(a + b)) (by linarith)
    refine ⟨c, hc, fun z hz ↦ ?_⟩
    have hchar : hayesCharFun a b 0 z = z + ((-(a + b) : ℝ) : ℂ) := by
      simp [hayesCharFun_apply]; ring
    rw [hchar]
    exact hb z hz

private lemma exists_spectralGap_tau_pos {a b τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, hayesCharFun a b τ z = 0 → z.re < 0) :
    ∃ σ₀ < 0, (∀ z : ℂ, σ₀ ≤ z.re → hayesCharFun a b τ z ≠ 0) ∧
      ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ c > 0, ∀ z : ℂ, σ₁ ≤ z.re →
        c * (1 + ‖z‖) ≤ ‖hayesCharFun a b τ z‖ := by
  set R₀ : ℝ := |a| + |b| * Real.exp τ
  set Z : Set ℂ :=
    (Metric.closedBall (0 : ℂ) R₀ ∩ {z : ℂ | -1 ≤ z.re}) ∩ {z : ℂ | hayesCharFun a b τ z = 0}
  have hZ_comp : IsCompact Z :=
    ((isCompact_closedBall (0 : ℂ) R₀).inter_right
      (isClosed_le continuous_const Complex.continuous_re)).inter_right
      (isClosed_eq (continuous_hayesCharFun a b τ) continuous_const)
  have hgap : ∃ σ₀ < 0, ∀ z : ℂ, σ₀ ≤ z.re → hayesCharFun a b τ z ≠ 0 := by
    by_cases hZ : Z.Nonempty
    · obtain ⟨z₀, hz₀, hmax⟩ := hZ_comp.exists_isMaxOn hZ Complex.continuous_re.continuousOn
      have hz₀_lt : z₀.re < 0 := hroots z₀ hz₀.2
      have hz₀_ge : -1 ≤ z₀.re := hz₀.1.2
      refine ⟨z₀.re / 2, by linarith, fun z hz hzero ↦ ?_⟩
      have hre_ge : -1 ≤ z.re := by linarith
      have hz_mem : z ∈ Z := ⟨⟨mem_closedBall_zero_iff.mpr
        (norm_le_of_hayesCharFun_eq_zero hτ.le hzero hre_ge), hre_ge⟩, hzero⟩
      have hle : z.re ≤ z₀.re := hmax hz_mem
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hZ
      refine ⟨-1 / 2, by norm_num, fun z hz hzero ↦ ?_⟩
      have hre_ge : -1 ≤ z.re := by linarith
      have hz_mem : z ∈ Z := ⟨⟨mem_closedBall_zero_iff.mpr
        (norm_le_of_hayesCharFun_eq_zero hτ.le hzero hre_ge), hre_ge⟩, hzero⟩
      rw [hZ] at hz_mem
      exact hz_mem
  obtain ⟨σ₀, hσ₀_neg, hno_root⟩ := hgap
  refine ⟨σ₀, hσ₀_neg, hno_root, fun σ₁ hσ₁ ↦ ?_⟩
  set M₁ : ℝ := |a| + |b| * Real.exp (-σ₁ * τ) + 1
  have hM₁ : 1 ≤ M₁ := by
    dsimp [M₁]
    linarith [abs_nonneg a, mul_nonneg (abs_nonneg b) (Real.exp_pos (-σ₁ * τ)).le]
  set R : ℝ := 2 * M₁
  have hlarge : ∀ z : ℂ, σ₁ ≤ z.re → R ≤ ‖z‖ →
      (1 / 3 : ℝ) * (1 + ‖z‖) ≤ ‖hayesCharFun a b τ z‖ := by
    intro z hz hR
    have hrem : ‖(a : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ≤ R / 2 := by
      calc ‖(a : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖
          ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ := norm_add_le _ _
        _ = |a| + |b| * Real.exp ((-(τ : ℂ) * z).re) := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_exp]
        _ ≤ |a| + |b| * Real.exp (-σ₁ * τ) := by
            have hre_le : (-(τ : ℂ) * z).re ≤ -σ₁ * τ := by
              simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
                Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
              nlinarith
            gcongr
        _ ≤ R / 2 := by dsimp [R, M₁]; linarith
    have hsub : ‖z‖ / 2 ≤ ‖hayesCharFun a b τ z‖ := by
      have htri := norm_sub_norm_le z ((a : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z))
      have hrew : z - ((a : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)) =
          hayesCharFun a b τ z := by
        simp [hayesCharFun_apply]; ring
      rw [hrew] at htri
      linarith
    linarith
  set K₁ : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | σ₁ ≤ z.re}
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  by_cases hK₁ : K₁.Nonempty
  · let φ : ℂ → ℝ := fun z ↦ ‖hayesCharFun a b τ z‖ / (1 + ‖z‖)
    have hφ_cont : Continuous φ :=
      (continuous_norm.comp (continuous_hayesCharFun a b τ)).div
        (continuous_const.add continuous_norm) (fun z ↦ by positivity)
    obtain ⟨zₘ, hzₘ, hmin⟩ := hK₁_comp.exists_isMinOn hK₁ hφ_cont.continuousOn
    have hφ_pos : 0 < φ zₘ := by
      have hne : hayesCharFun a b τ zₘ ≠ 0 := hno_root zₘ (hσ₁.le.trans hzₘ.2)
      exact div_pos (norm_pos_iff.mpr hne) (by positivity)
    refine ⟨min (1 / 3) (φ zₘ), lt_min (by norm_num) hφ_pos, fun z hz ↦ ?_⟩
    by_cases hR : R ≤ ‖z‖
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hlarge z hz hR)
    · push Not at hR
      have hz_mem : z ∈ K₁ := ⟨mem_closedBall_zero_iff.mpr hR.le, hz⟩
      have hle : φ zₘ ≤ φ z := hmin hz_mem
      have hmul : φ zₘ * (1 + ‖z‖) ≤ ‖hayesCharFun a b τ z‖ :=
        (le_div_iff₀ (by positivity)).mp hle
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hmul
  · rw [Set.not_nonempty_iff_eq_empty] at hK₁
    refine ⟨1 / 3, by norm_num, fun z hz ↦ ?_⟩
    have hR : R ≤ ‖z‖ := by
      by_contra hlt
      push Not at hlt
      have hz_mem : z ∈ K₁ := ⟨mem_closedBall_zero_iff.mpr hlt.le, hz⟩
      rw [hK₁] at hz_mem
      exact hz_mem
    exact hlarge z hz hR

/-- **Spectral Abscissa Gap and Resolvent Lower Bound**: if every root of the characteristic
quasipolynomial $\Delta_{a,b,\tau}(z) = z - a - b e^{-\tau z}$ ($\tau \ge 0$) has strictly
negative real part, then there exists a spectral gap $\sigma_0 < 0$ such that
$\Delta_{a,b,\tau}(z) \ne 0$ for all $\mathrm{Re}(z) \ge \sigma_0$, and on every right
half-plane $\mathrm{Re}(z) \ge \sigma_1 > \sigma_0$ one has the uniform resolvent lower bound
$c(1 + \|z\|) \le \|\Delta_{a,b,\tau}(z)\|$. -/
theorem exists_spectralGap_hayesCharFun {a b τ : ℝ} (hτ : 0 ≤ τ)
    (hroots : ∀ z : ℂ, hayesCharFun a b τ z = 0 → z.re < 0) :
    ∃ σ₀ < 0, (∀ z : ℂ, σ₀ ≤ z.re → hayesCharFun a b τ z ≠ 0) ∧
      ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ c > 0, ∀ z : ℂ, σ₁ ≤ z.re →
        c * (1 + ‖z‖) ≤ ‖hayesCharFun a b τ z‖ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact exists_spectralGap_tau_zero hroots
  · exact exists_spectralGap_tau_pos hτ_pos hroots

end SpectralGap

/-! ### 2. Bromwich Inversion of $(z + c_0)^{-2}$ via Laplace Uniqueness -/

section BromwichSecondOrderKernel

private noncomputable def dampedExpZero (c₀ t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-c₀ * t) else 0

private noncomputable def dampedExpOne (c₀ t : ℝ) : ℝ :=
  if 0 ≤ t then t * Real.exp (-c₀ * t) else 0

private lemma dampedExpZero_of_neg {c₀ t : ℝ} (ht : t < 0) : dampedExpZero c₀ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private lemma dampedExpZero_of_nonneg {c₀ t : ℝ} (ht : 0 ≤ t) :
    dampedExpZero c₀ t = Real.exp (-c₀ * t) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma dampedExpOne_of_neg {c₀ t : ℝ} (ht : t < 0) : dampedExpOne c₀ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private lemma dampedExpOne_of_nonneg {c₀ t : ℝ} (ht : 0 ≤ t) :
    dampedExpOne c₀ t = t * Real.exp (-c₀ * t) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma dampedExpOne_eq (c₀ t : ℝ) : dampedExpOne c₀ t = max 0 t * Real.exp (-c₀ * t) := by
  by_cases ht : 0 ≤ t
  · rw [dampedExpOne_of_nonneg ht, max_eq_right ht]
  · push Not at ht
    rw [dampedExpOne_of_neg ht, max_eq_left ht.le, zero_mul]

private lemma continuous_dampedExpOne (c₀ : ℝ) : Continuous (dampedExpOne c₀) := by
  have heq : dampedExpOne c₀ = fun t ↦ max 0 t * Real.exp (-c₀ * t) := funext (dampedExpOne_eq c₀)
  rw [heq]
  exact (continuous_const.max continuous_id).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma continuousOn_dampedExpZero (c₀ : ℝ) : ContinuousOn (dampedExpZero c₀) (Set.Ici 0) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.congr
    (fun _ ht ↦ dampedExpZero_of_nonneg ht)

private lemma hasDerivAt_dampedExpZero {c₀ t : ℝ} (ht : 0 < t) :
    HasDerivAt (dampedExpZero c₀) (-c₀ * dampedExpZero c₀ t) t := by
  have h1 : HasDerivAt (fun s ↦ Real.exp (-c₀ * s)) (-c₀ * Real.exp (-c₀ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-c₀)).exp
  rw [dampedExpZero_of_nonneg ht.le]
  exact h1.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ dampedExpZero_of_nonneg hs.le)

private lemma hasDerivAt_dampedExpOne {c₀ t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (dampedExpOne c₀) (dampedExpZero c₀ t - c₀ * dampedExpOne c₀ t) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [dampedExpZero_of_neg hneg, dampedExpOne_of_neg hneg, mul_zero, sub_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun s hs ↦ dampedExpOne_of_neg hs)
  · have h1 : HasDerivAt (fun s ↦ s * Real.exp (-c₀ * s))
        (1 * Real.exp (-c₀ * t) + t * (-c₀ * Real.exp (-c₀ * t))) t :=
      (hasDerivAt_id t).mul (by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-c₀)).exp)
    have hval : 1 * Real.exp (-c₀ * t) + t * (-c₀ * Real.exp (-c₀ * t)) =
        dampedExpZero c₀ t - c₀ * dampedExpOne c₀ t := by
      rw [dampedExpZero_of_nonneg hpos.le, dampedExpOne_of_nonneg hpos.le]; ring
    exact hval ▸ h1.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ dampedExpOne_of_nonneg hs.le)

private lemma hasHalfPlaneDecay_inv_add_sq (c₀ : ℝ) :
    HasHalfPlaneDecay (-c₀) 0 (fun z : ℂ ↦ 1 / (z + (c₀ : ℂ)) ^ 2) := by
  refine ⟨?_, ?_⟩
  · refine (differentiableOn_const (1 : ℂ)).div
      (((differentiable_id (𝕜 := ℂ)).add (differentiable_const (c₀ : ℂ))).differentiableOn.pow 2)
      fun z hz ↦ ?_
    have hne : (z + (c₀ : ℂ)).re ≠ 0 := by have hlt : -c₀ < z.re := hz; simp; linarith
    exact pow_ne_zero 2 fun h0 ↦ hne (by rw [h0, Complex.zero_re])
  · intro σ₁ hσ₁
    obtain ⟨c, hc, hb⟩ := norm_shift_add_ge hσ₁
    refine ⟨1 / c ^ 2, by positivity, fun z hz ↦ ?_⟩
    have hpos : 0 < c * (1 + ‖z‖) := mul_pos hc (by positivity)
    have hsq : c ^ 2 * (1 + ‖z‖) ^ 2 ≤ ‖z + (c₀ : ℂ)‖ ^ 2 := by
      calc c ^ 2 * (1 + ‖z‖) ^ 2 = (c * (1 + ‖z‖)) ^ 2 := by ring
        _ ≤ ‖z + (c₀ : ℂ)‖ ^ 2 := pow_le_pow_left₀ hpos.le (hb z hz) 2
    rw [norm_div, norm_one, norm_pow, div_div,
      one_div_le_one_div (pow_pos (hpos.trans_le (hb z hz)) 2) (by positivity)]
    exact hsq

private lemma integrableOn_and_integral_Ioi_mul_exp_neg {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-α * t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t * Real.exp (-α * t)) = 1 / α ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -(t / α + 1 / α ^ 2) * Real.exp (-α * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-α * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ -(s / α + 1 / α ^ 2)) (-(1 / α)) t :=
      (((hasDerivAt_id t).div_const α).add_const (1 / α ^ 2)).neg
    have h2 : HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
    convert h1.mul h2 using 1; field_simp [hα.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto ((fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) ∘ fun t : ℝ ↦ α * t) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hα)
    have ht2 : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    have hcomb := (ht1.const_mul (-(1 / α ^ 2))).sub (ht2.const_mul (1 / α ^ 2))
    simp only [mul_zero, sub_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    dsimp [F, Function.comp]
    rw [pow_one, show -α * t = -(α * t) by ring]; field_simp [hα.ne']; ring
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-α * t)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun t ht ↦ hderiv t (Ioi_subset_Ici_self ht))
      (fun t ht ↦ mul_nonneg ht.le (Real.exp_pos _).le) htend
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp [F]

private lemma exists_exp_bound_dampedExpOne {c₀ σ : ℝ} (hσ : -c₀ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |dampedExpOne c₀ t| ≤ C * Real.exp (σ * t) := by
  set δ : ℝ := σ + c₀
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ t * Real.exp (-δ * t)) atTop (𝓝 0) := by
    have h1 : Tendsto ((fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) ∘ fun t : ℝ ↦ δ * t) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hδ)
    have h2 := h1.const_mul (1 / δ)
    simp only [mul_zero] at h2
    refine h2.congr fun t ↦ ?_
    dsimp [Function.comp]
    rw [pow_one]
    have hexp : -δ * t = -(δ * t) := by ring
    rw [hexp]
    field_simp [hδ.ne']
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  set R' : ℝ := max R 0
  have hcont : ContinuousOn (fun t : ℝ ↦ t * Real.exp (-δ * t)) (Icc 0 R') :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, by positivity, fun t ht ↦ ?_⟩
  rw [dampedExpOne_of_nonneg ht, abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le)]
  have hsplit : t * Real.exp (-c₀ * t) = (t * Real.exp (-δ * t)) * Real.exp (σ * t) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [δ]
    ring
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases htR : t ≤ R'
  · have hb := hM t ⟨ht, htR⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le)] at hb
    exact hb.trans (le_max_left M 1)
  · push Not at htR
    have hb := hR t ((le_max_left R 0).trans htR.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le)] at hb
    exact hb.le.trans (le_max_right M 1)

private lemma intervalIntegral_sq_eq_zero_imp {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 1))
    (hsq : (∫ u in (0 : ℝ)..1, (ψ u) ^ 2) = 0) : ∀ u ∈ Icc (0 : ℝ) 1, ψ u = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀, hne⟩ := hnot
  set m : ℝ := (ψ u₀) ^ 2 / 2
  have hm : 0 < m := half_pos (sq_pos_of_ne_zero hne)
  have hcont_sq : ContinuousOn (fun u ↦ (ψ u) ^ 2) (Icc 0 1) := hcont.pow 2
  have hnhds : (fun u ↦ (ψ u) ^ 2) ⁻¹' Ioi m ∈ 𝓝[Icc (0 : ℝ) 1] u₀ :=
    (hcont_sq u₀ hu₀).preimage_mem_nhdsWithin
      (Ioi_mem_nhds (by change m < (ψ u₀) ^ 2; dsimp [m]; linarith [sq_pos_of_ne_zero hne]))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  set a : ℝ := max 0 (u₀ - δ / 2)
  set b : ℝ := min 1 (u₀ + δ / 2)
  have hab : a < b := by
    have h1 : 0 < min 1 (u₀ + δ / 2) := lt_min zero_lt_one (by linarith [hu₀.1])
    have h2 : u₀ - δ / 2 < min 1 (u₀ + δ / 2) :=
      lt_min (by linarith [hu₀.2]) (by linarith)
    exact max_lt h1 h2
  have hsub : Icc a b ⊆ Metric.ball u₀ δ ∩ Icc 0 1 := by
    intro u hu
    refine ⟨Metric.mem_ball.mpr ?_, ⟨(le_max_left 0 _).trans hu.1, hu.2.trans (min_le_left 1 _)⟩⟩
    rw [Real.dist_eq, abs_lt]
    have ha : u₀ - δ / 2 ≤ u := (le_max_right 0 _).trans hu.1
    have hb : u ≤ u₀ + δ / 2 := hu.2.trans (min_le_right 1 _)
    constructor <;> linarith
  have hge_m : ∀ u ∈ Icc a b, m ≤ (ψ u) ^ 2 := fun u hu ↦ (hball (hsub hu)).out.le
  have hint_ab : IntervalIntegrable (fun u ↦ (ψ u) ^ 2) volume a b :=
    (hcont_sq.mono (fun u hu ↦ (hsub hu).2)).intervalIntegrable_of_Icc hab.le
  have hint_01 : IntegrableOn (fun u ↦ (ψ u) ^ 2) (Ioc 0 1) :=
    (hcont_sq.pow 1).integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.congr_fun
      (fun _ _ ↦ pow_one _) measurableSet_Ioc
  have hmono1 : (∫ u in a..b, (ψ u) ^ 2) ≤ ∫ u in (0 : ℝ)..1, (ψ u) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set hint_01 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun u hu ↦ ⟨(le_max_left 0 _).trans_lt hu.1,
        hu.2.trans (min_le_left 1 _)⟩)
  have hmono2 : m * (b - a) ≤ ∫ u in a..b, (ψ u) ^ 2 := by
    have hconst : (∫ _ in a..b, m) = m * (b - a) := by simp [smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint_ab hge_m
  have hpos : 0 < m * (b - a) := mul_pos hm (sub_pos.mpr hab)
  linarith

private lemma intervalIntegral_poly_mul_eq_zero {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 1))
    (hmom : ∀ n : ℕ, (∫ u in (0 : ℝ)..1, u ^ n * ψ u) = 0) (P : Polynomial ℝ) :
    (∫ u in (0 : ℝ)..1, P.eval u * ψ u) = 0 := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have hint1 : IntervalIntegrable (fun u ↦ p.eval u * ψ u) volume 0 1 :=
      (p.continuous.continuousOn.mul hcont).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun u ↦ q.eval u * ψ u) volume 0 1 :=
      (q.continuous.continuousOn.mul hcont).intervalIntegrable_of_Icc zero_le_one
    simp only [Polynomial.eval_add, add_mul]
    rw [intervalIntegral.integral_add hint1 hint2, hp, hq, add_zero]
  · intro n c
    have hint : IntervalIntegrable (fun u ↦ u ^ n * ψ u) volume 0 1 :=
      ((continuous_pow n).continuousOn.mul hcont).intervalIntegrable_of_Icc zero_le_one
    simp only [Polynomial.eval_monomial, mul_assoc]
    rw [intervalIntegral.integral_const_mul, hmom n, mul_zero]

private lemma eqOn_zero_of_moment_eq_zero {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 1))
    (hmom : ∀ n : ℕ, (∫ u in (0 : ℝ)..1, u ^ n * ψ u) = 0) :
    ∀ u ∈ Icc (0 : ℝ) 1, ψ u = 0 := by
  refine intervalIntegral_sq_eq_zero_imp hcont ?_
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M' : ℝ := max M 1
  have hM' : 0 < M' := by positivity
  let ψC : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict ψ, hcont.domRestrict⟩
  have hle_eps : ∀ ε > 0, |(∫ u in (0 : ℝ)..1, (ψ u) ^ 2)| ≤ ε := by
    intro ε hε
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 ψC (ε / M') (div_pos hε hM')
    have hdiff : ∀ u ∈ Icc (0 : ℝ) 1, |ψ u - P.eval u| ≤ ε / M' := by
      intro u hu
      have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Icc 0 1) - ψC) ⟨u, hu⟩
      simp only [ψC, FunLike.coe_sub, Pi.sub_apply, Polynomial.toContinuousMapOn_apply,
        ContinuousMap.coe_mk, Set.domRestrict_apply, Real.norm_eq_abs] at h1
      rw [abs_sub_comm] at h1
      exact h1.trans hP.le
    have hint_sq : IntervalIntegrable (fun u ↦ (ψ u) ^ 2) volume 0 1 :=
      (hcont.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hint_p : IntervalIntegrable (fun u ↦ P.eval u * ψ u) volume 0 1 :=
      (P.continuous.continuousOn.mul hcont).intervalIntegrable_of_Icc zero_le_one
    have heq : (∫ u in (0 : ℝ)..1, (ψ u) ^ 2) =
        ∫ u in (0 : ℝ)..1, (ψ u - P.eval u) * ψ u := by
      have hsub : (fun u ↦ (ψ u - P.eval u) * ψ u) =
          fun u ↦ (ψ u) ^ 2 - P.eval u * ψ u := by ext u; ring
      rw [hsub, intervalIntegral.integral_sub hint_sq hint_p,
        intervalIntegral_poly_mul_eq_zero hcont hmom P, sub_zero]
    rw [heq, ← Real.norm_eq_abs]
    calc ‖∫ u in (0 : ℝ)..1, (ψ u - P.eval u) * ψ u‖
        ≤ (ε / M' * M') * |1 - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
          rw [uIoc_of_le zero_le_one] at hu
          have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hdiff u hu') ((hM u hu').trans (le_max_left M 1))
            (abs_nonneg _) (div_nonneg hε.le hM'.le)
      _ = ε := by simp [div_mul_cancel₀ _ hM'.ne']
  have hzero : |(∫ u in (0 : ℝ)..1, (ψ u) ^ 2)| = 0 := by
    by_contra hne
    have hpos : 0 < |(∫ u in (0 : ℝ)..1, (ψ u) ^ 2)| := abs_pos.mpr (abs_ne_zero.mp hne)
    have := hle_eps (|(∫ u in (0 : ℝ)..1, (ψ u) ^ 2)| / 2) (half_pos hpos)
    linarith
  exact abs_eq_zero.mp hzero

private lemma bromwichHalfPlaneReal_inv_add_sq {c₀ σ : ℝ} (hσ : -c₀ < σ) (t : ℝ) :
    bromwichHalfPlaneReal σ (fun z : ℂ ↦ 1 / (z + (c₀ : ℂ)) ^ 2) t = dampedExpOne c₀ t := by
  let F₂ : ℂ → ℂ := fun z ↦ 1 / (z + (c₀ : ℂ)) ^ 2
  have hF₂ : HasHalfPlaneDecay (-c₀) 0 F₂ := hasHalfPlaneDecay_inv_add_sq c₀
  by_cases ht : t ≤ 0
  · rw [bromwichHalfPlaneReal_eq_zero_of_nonpos hF₂ hσ ht]
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [dampedExpOne_of_neg hlt]
    · rw [dampedExpOne_of_nonneg le_rfl, zero_mul]
  · push Not at ht
    let d : ℝ → ℝ := fun s ↦ bromwichHalfPlaneReal σ F₂ s - dampedExpOne c₀ s
    have hd_cont : Continuous d :=
      (continuous_bromwichHalfPlaneReal hF₂ hσ).sub (continuous_dampedExpOne c₀)
    obtain ⟨C₁, hC₁, hb₁⟩ := exists_norm_bromwichHalfPlane_le_mul_exp hF₂ hσ
    obtain ⟨C₂, hC₂, hb₂⟩ := exists_exp_bound_dampedExpOne hσ
    have hd_bound : ∀ s : ℝ, 0 ≤ s → |d s| ≤ (C₁ + C₂) * Real.exp (σ * s) := by
      intro s hs
      have hb1s : |bromwichHalfPlaneReal σ F₂ s| ≤ C₁ * Real.exp (σ * s) :=
        (Complex.abs_re_le_norm _).trans (hb₁ s)
      calc |d s| ≤ |bromwichHalfPlaneReal σ F₂ s| + |dampedExpOne c₀ s| := abs_sub _ _
        _ ≤ C₁ * Real.exp (σ * s) + C₂ * Real.exp (σ * s) := add_le_add hb1s (hb₂ s hs)
        _ = (C₁ + C₂) * Real.exp (σ * s) := by ring
    have hlap_zero : ∀ r : ℝ, σ < r → (∫ s in Ioi (0 : ℝ), Real.exp (-r * s) * d s) = 0 := by
      intro r hr
      have hr' : -c₀ < r := hσ.trans hr
      have h1 := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hF₂ hσ hr'
      have hre : (F₂ (r : ℂ)).re = 1 / (r + c₀) ^ 2 := by
        dsimp [F₂]
        have heq : (1 : ℂ) / ((r : ℂ) + (c₀ : ℂ)) ^ 2 = ((1 / (r + c₀) ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [heq, Complex.ofReal_re]
      rw [hre] at h1
      obtain ⟨hint', hval'⟩ := integrableOn_and_integral_Ioi_mul_exp_neg (by linarith : 0 < r + c₀)
      have hcongr : EqOn (fun s ↦ Real.exp (-r * s) * dampedExpOne c₀ s)
          (fun s ↦ s * Real.exp (-(r + c₀) * s)) (Ioi 0) := by
        intro s (hs : s ∈ Ioi 0)
        dsimp only
        rw [dampedExpOne_of_nonneg hs.le]
        calc Real.exp (-r * s) * (s * Real.exp (-c₀ * s))
            = s * (Real.exp (-r * s) * Real.exp (-c₀ * s)) := by ring
          _ = s * Real.exp (-(r + c₀) * s) := by rw [← Real.exp_add]; congr 2; ring
      have h2 : (∫ s in Ioi (0 : ℝ), Real.exp (-r * s) * dampedExpOne c₀ s) = 1 / (r + c₀) ^ 2 := by
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hval']
      have hint1 : IntegrableOn (fun s ↦ Real.exp (-r * s) * bromwichHalfPlaneReal σ F₂ s)
          (Ioi 0) := integrableOn_exp_neg_mul_bromwichHalfPlaneReal hF₂ hσ hr'
      have hint2 : IntegrableOn (fun s ↦ Real.exp (-r * s) * dampedExpOne c₀ s) (Ioi 0) :=
        hint'.congr_fun hcongr.symm measurableSet_Ioi
      have hsub : (fun s ↦ Real.exp (-r * s) * d s) =
          fun s ↦ Real.exp (-r * s) * bromwichHalfPlaneReal σ F₂ s -
            Real.exp (-r * s) * dampedExpOne c₀ s := by
        ext s; dsimp [d]; ring
      rw [hsub, integral_sub hint1 hint2, h1, h2, sub_self]
    set r₀ : ℝ := max 1 (σ + 2)
    have hr₀_geσ : σ + 2 ≤ r₀ := le_max_right 1 (σ + 2)
    let ψ : ℝ → ℝ := fun u ↦ if 0 < u then u ^ (r₀ - 1) * d (-Real.log u) else 0
    have hψ_pos : ∀ {u : ℝ}, 0 < u → ψ u = u ^ (r₀ - 1) * d (-Real.log u) :=
      fun hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
    have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · have hzero : ψ 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)
        rw [ContinuousWithinAt, hzero, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        set B : ℝ := max (C₁ + C₂) 1
        have hB : 0 < B := by positivity
        refine ⟨min (ε / B) 1, lt_min (div_pos hε hB) zero_lt_one, fun u' hu' hdist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hdist
        rcases eq_or_lt_of_le hu'.1 with rfl | hu'_pos
        · simp [hzero, hε]
        · rw [abs_of_pos hu'_pos] at hdist
          rw [Real.dist_eq, sub_zero, hψ_pos hu'_pos, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hu'_pos _)]
          have hlog_nonneg : 0 ≤ -Real.log u' :=
            neg_nonneg.mpr (Real.log_nonpos hu'_pos.le hu'.2)
          have hdb : |d (-Real.log u')| ≤ B * Real.exp (σ * (-Real.log u')) :=
            (hd_bound _ hlog_nonneg).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          have hexp_eq : Real.exp (σ * (-Real.log u')) = u' ^ (-σ) := by
            rw [Real.rpow_def_of_pos hu'_pos]
            congr 1; ring
          rw [hexp_eq] at hdb
          have hrpow_mul : u' ^ (r₀ - 1) * (B * u' ^ (-σ)) = B * u' ^ (r₀ - 1 - σ) := by
            calc u' ^ (r₀ - 1) * (B * u' ^ (-σ))
                = B * (u' ^ (r₀ - 1) * u' ^ (-σ)) := by ring
              _ = B * u' ^ (r₀ - 1 - σ) := by
                  rw [← Real.rpow_add hu'_pos, ← sub_eq_add_neg]
          have hp_ge1 : 1 ≤ r₀ - 1 - σ := by linarith
          have hrpow_le : u' ^ (r₀ - 1 - σ) ≤ u' := by
            calc u' ^ (r₀ - 1 - σ) ≤ u' ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hu'_pos hu'.2 hp_ge1
              _ = u' := Real.rpow_one u'
          calc u' ^ (r₀ - 1) * |d (-Real.log u')|
              ≤ u' ^ (r₀ - 1) * (B * u' ^ (-σ)) :=
                mul_le_mul_of_nonneg_left hdb (Real.rpow_pos_of_pos hu'_pos _).le
            _ = B * u' ^ (r₀ - 1 - σ) := hrpow_mul
            _ ≤ B * u' := mul_le_mul_of_nonneg_left hrpow_le hB.le
            _ < B * (ε / B) := mul_lt_mul_of_pos_left
                (lt_of_lt_of_le hdist (min_le_left _ _)) hB
            _ = ε := by field_simp [hB.ne']
      · have hc : ContinuousAt (fun x : ℝ ↦ x ^ (r₀ - 1) * d (-Real.log x)) u :=
          (Real.continuousAt_rpow_const _ _ (Or.inl hu_pos.ne')).mul
            (hd_cont.continuousAt.comp (Real.continuousAt_log hu_pos.ne').neg)
        exact hc.continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hu_pos))
            fun x hx ↦ hψ_pos hx) (hψ_pos hu_pos)
    have hmom : ∀ n : ℕ, (∫ u in (0 : ℝ)..1, u ^ n * ψ u) = 0 := by
      intro n
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have himg : (fun s : ℝ ↦ Real.exp (-s)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
        ext u
        simp only [mem_image, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
        · rintro ⟨hu0, hu1⟩
          refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
          rw [neg_neg, Real.exp_log hu0]
      have hderiv : ∀ s ∈ Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) (Ioi 0) s := by
        intro s _
        simpa using ((hasDerivAt_id s).neg.exp).hasDerivWithinAt
      have hinj : InjOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) :=
        fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
      have hcongr : EqOn
          (fun s : ℝ ↦ |-Real.exp (-s)| • ((Real.exp (-s)) ^ n * ψ (Real.exp (-s))))
          (fun s : ℝ ↦ Real.exp (-(r₀ + (n : ℝ)) * s) * d s) (Ioi 0) := by
        intro s _
        dsimp only
        have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
        rw [smul_eq_mul, abs_neg, abs_of_pos hexp_pos, hψ_pos hexp_pos, Real.log_exp, neg_neg]
        have hp1 : (Real.exp (-s)) ^ n = Real.exp (-(n : ℝ) * s) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        have hp2 : (Real.exp (-s)) ^ (r₀ - 1) = Real.exp (-(r₀ - 1) * s) := by
          rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp]; congr 1; ring
        rw [hp1, hp2]
        calc Real.exp (-s) * (Real.exp (-(n : ℝ) * s) * (Real.exp (-(r₀ - 1) * s) * d s))
            = (Real.exp (-s) * Real.exp (-(n : ℝ) * s) * Real.exp (-(r₀ - 1) * s)) * d s := by ring
          _ = Real.exp (-(r₀ + (n : ℝ)) * s) * d s := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact hlap_zero (r₀ + (n : ℝ)) (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    have hψ_zero := eqOn_zero_of_moment_eq_zero hψ_cont hmom
    have hu_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).le⟩
    have h0 := hψ_zero (Real.exp (-t)) hu_mem
    rw [hψ_pos (Real.exp_pos (-t)), Real.log_exp, neg_neg] at h0
    have hdt : d t = 0 :=
      (mul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos (Real.exp_pos (-t)) _).ne'
    exact sub_eq_zero.mp hdt

private lemma bromwichHalfPlaneReal_cexp_neg_mul (σ τ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    bromwichHalfPlaneReal σ (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * z) * F z) t =
      bromwichHalfPlaneReal σ F (t - τ) := by
  simp only [bromwichHalfPlaneReal_def, bromwichHalfPlane_def, verticalLineIntegral_def]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

end BromwichSecondOrderKernel

/-! ### 3. Exponentially Decaying Fundamental Solution -/

section FundamentalSolution

private lemma hasHalfPlaneDecay_cexp_neg_mul {σ₀ τ : ℝ} {m : ℕ} {F : ℂ → ℂ} (hτ : 0 ≤ τ)
    (hF : HasHalfPlaneDecay σ₀ m F) :
    HasHalfPlaneDecay σ₀ m (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * z) * F z) := by
  refine ⟨(Complex.differentiable_exp.comp
    ((differentiable_const (-(τ : ℂ))).mul differentiable_id)).differentiableOn.mul hF.1,
    fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  refine ⟨C * Real.exp (-τ * σ₁), mul_nonneg hC (Real.exp_pos _).le, fun z hz ↦ ?_⟩
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(τ : ℂ) * z).re ≤ -τ * σ₁ := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    nlinarith
  calc Real.exp ((-(τ : ℂ) * z).re) * ‖F z‖
      ≤ Real.exp (-τ * σ₁) * (C / (1 + ‖z‖) ^ (m + 2)) :=
        mul_le_mul (Real.exp_le_exp.mpr hre) (hb z hz) (norm_nonneg _) (Real.exp_pos _).le
    _ = (C * Real.exp (-τ * σ₁)) / (1 + ‖z‖) ^ (m + 2) := by ring

private lemma hasHalfPlaneDecay_resolventRem {a b τ σ₀ : ℝ} (hτ : 0 < τ)
    (hno : ∀ z : ℂ, σ₀ ≤ z.re → hayesCharFun a b τ z ≠ 0)
    (hres : ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ c > 0, ∀ z : ℂ, σ₁ ≤ z.re →
      c * (1 + ‖z‖) ≤ ‖hayesCharFun a b τ z‖) :
    HasHalfPlaneDecay σ₀ 1 (fun z : ℂ ↦
      ((1 - σ₀ + a : ℝ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)) ^ 2 /
        ((z + ((1 - σ₀ : ℝ) : ℂ)) ^ 2 * hayesCharFun a b τ z)) := by
  set c₀ : ℝ := 1 - σ₀
  have hc₀_gt : -c₀ < σ₀ := by dsimp [c₀]; linarith
  have hdiff_char : Differentiable ℂ (hayesCharFun a b τ) := by
    have heq : hayesCharFun a b τ =
        fun z : ℂ ↦ z - (a : ℂ) - (b : ℂ) * Complex.exp (-(τ : ℂ) * z) := by
      ext z; simp [hayesCharFun_apply]
    rw [heq]
    exact (differentiable_id.sub (differentiable_const (a : ℂ))).sub
      ((differentiable_const (b : ℂ)).mul
        (Complex.differentiable_exp.comp ((differentiable_const (-(τ : ℂ))).mul differentiable_id)))
  refine ⟨?_, ?_⟩
  · refine DifferentiableOn.div ?_ ?_ fun z hz ↦ ?_
    · exact (((differentiable_const ((c₀ + a : ℝ) : ℂ)).add
        ((differentiable_const (b : ℂ)).mul
          (Complex.differentiable_exp.comp
            ((differentiable_const (-(τ : ℂ))).mul differentiable_id)))).pow 2).differentiableOn
    · exact (((differentiable_id.add (differentiable_const (c₀ : ℂ))).pow 2).mul
        hdiff_char).differentiableOn
    · refine mul_ne_zero (pow_ne_zero 2 fun h0 ↦ ?_) (hno z hz.le)
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hlt : σ₀ < z.re := hz
      linarith
  · intro σ₁ hσ₁
    obtain ⟨c₁, hc₁, hb₁⟩ := norm_shift_add_ge (hc₀_gt.trans hσ₁)
    obtain ⟨c₂, hc₂, hb₂⟩ := hres σ₁ hσ₁
    set Cnum : ℝ := |c₀ + a| + |b| * Real.exp (-τ * σ₁)
    have hCnum : 0 ≤ Cnum := by
      dsimp [Cnum]
      linarith [abs_nonneg (c₀ + a), mul_nonneg (abs_nonneg b) (Real.exp_pos (-τ * σ₁)).le]
    set Cden : ℝ := c₁ ^ 2 * c₂
    have hCden : 0 < Cden := by positivity
    refine ⟨Cnum ^ 2 / Cden, by positivity, fun z hz ↦ ?_⟩
    have hnum_le : ‖((c₀ + a : ℝ) : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ≤ Cnum := by
      calc ‖((c₀ + a : ℝ) : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖
          ≤ ‖((c₀ + a : ℝ) : ℂ)‖ + ‖(b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ := norm_add_le _ _
        _ = |c₀ + a| + |b| * Real.exp ((-(τ : ℂ) * z).re) := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_exp]
        _ ≤ Cnum := by
            have hre : (-(τ : ℂ) * z).re ≤ -τ * σ₁ := by
              simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
                Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
              nlinarith
            dsimp [Cnum]
            gcongr
    have hpos1 : 0 < 1 + ‖z‖ := by positivity
    have hden_ge : Cden * (1 + ‖z‖) ^ 3 ≤
        ‖(z + (c₀ : ℂ)) ^ 2 * hayesCharFun a b τ z‖ := by
      rw [norm_mul, norm_pow]
      have hsq1 : c₁ ^ 2 * (1 + ‖z‖) ^ 2 ≤ ‖z + (c₀ : ℂ)‖ ^ 2 := by
        calc c₁ ^ 2 * (1 + ‖z‖) ^ 2 = (c₁ * (1 + ‖z‖)) ^ 2 := by ring
          _ ≤ ‖z + (c₀ : ℂ)‖ ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hc₁.le hpos1.le) (hb₁ z hz) 2
      calc Cden * (1 + ‖z‖) ^ 3
          = (c₁ ^ 2 * (1 + ‖z‖) ^ 2) * (c₂ * (1 + ‖z‖)) := by dsimp [Cden]; ring
        _ ≤ ‖z + (c₀ : ℂ)‖ ^ 2 * ‖hayesCharFun a b τ z‖ :=
            mul_le_mul hsq1 (hb₂ z hz) (mul_nonneg hc₂.le hpos1.le) (sq_nonneg _)
    rw [norm_div, norm_pow]
    calc ‖((c₀ + a : ℝ) : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ^ 2 /
            ‖(z + (c₀ : ℂ)) ^ 2 * hayesCharFun a b τ z‖
        ≤ Cnum ^ 2 / (Cden * (1 + ‖z‖) ^ 3) :=
          div_le_div₀ (sq_nonneg Cnum) (pow_le_pow_left₀ (norm_nonneg _) hnum_le 2)
            (mul_pos hCden (pow_pos hpos1 3)) hden_ge
      _ = (Cnum ^ 2 / Cden) / (1 + ‖z‖) ^ (1 + 2) := by field_simp

private lemma exists_expDecay_scalarDelayFundamental_tau_zero {a b : ℝ}
    (hroots : ∀ z : ℂ, hayesCharFun a b 0 z = 0 → z.re < 0) :
    ∃ (X : ℝ → ℝ) (M γ : ℝ), 0 < M ∧ 0 < γ ∧
      (∀ t < 0, X t = 0) ∧ X 0 = 1 ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t : ℝ, 0 < t → t ≠ 0 → HasDerivAt X (a * X t + b * X (t - 0)) t) ∧
      ∀ t : ℝ, 0 ≤ t → |X t| ≤ M * Real.exp (-γ * t) := by
  have hab_neg : a + b < 0 := by
    have h0 : hayesCharFun a b 0 ((a + b : ℝ) : ℂ) = 0 := by simp [hayesCharFun_apply]
    simpa using hroots _ h0
  refine ⟨fun t ↦ if 0 ≤ t then Real.exp ((a + b) * t) else 0, 1, -(a + b),
    zero_lt_one, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)
  · exact ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h) |>.trans (by simp)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.congr
      fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  · intro t ht _
    have h1 : HasDerivAt (fun s ↦ Real.exp ((a + b) * s))
        ((a + b) * Real.exp ((a + b) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (a + b)).exp
    have hval : (a + b) * Real.exp ((a + b) * t) =
        a * (if 0 ≤ t then Real.exp ((a + b) * t) else 0) +
          b * (if 0 ≤ t - 0 then Real.exp ((a + b) * (t - 0)) else 0) := by
      rw [sub_zero, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
      ring
    exact hval ▸ h1.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
        fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.le h)
  · intro t ht
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos (Real.exp_pos _), one_mul, neg_neg]

private lemma exists_expDecay_scalarDelayFundamental_tau_pos {a b τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, hayesCharFun a b τ z = 0 → z.re < 0) :
    ∃ (X : ℝ → ℝ) (M γ : ℝ), 0 < M ∧ 0 < γ ∧
      (∀ t < 0, X t = 0) ∧ X 0 = 1 ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t : ℝ, 0 < t → t ≠ τ → HasDerivAt X (a * X t + b * X (t - τ)) t) ∧
      ∀ t : ℝ, 0 ≤ t → |X t| ≤ M * Real.exp (-γ * t) := by
  obtain ⟨σ₀, hσ₀_neg, hno, hres⟩ := exists_spectralGap_hayesCharFun hτ.le hroots
  set σ : ℝ := σ₀ / 2
  have hσ_gt : σ₀ < σ := by dsimp [σ]; linarith
  have hσ_neg : σ < 0 := by dsimp [σ]; linarith
  set c₀ : ℝ := 1 - σ₀
  have hc₀_lt : -c₀ < σ := by dsimp [c₀, σ]; linarith
  let N : ℂ → ℂ := fun z ↦ ((c₀ + a : ℝ) : ℂ) + (b : ℂ) * Complex.exp (-(τ : ℂ) * z)
  let Φ : ℂ → ℂ := fun z ↦ N z ^ 2 / ((z + (c₀ : ℂ)) ^ 2 * hayesCharFun a b τ z)
  have hΦ : HasHalfPlaneDecay σ₀ 1 Φ := hasHalfPlaneDecay_resolventRem hτ hno hres
  have hΦ0 : HasHalfPlaneDecay σ₀ 0 Φ := hΦ.mono_order zero_le_one
  let g : ℝ → ℝ := bromwichHalfPlaneReal σ Φ
  let X : ℝ → ℝ := fun t ↦
    dampedExpZero c₀ t + (c₀ + a) * dampedExpOne c₀ t + b * dampedExpOne c₀ (t - τ) + g t
  have hX_neg : ∀ t < 0, X t = 0 := by
    intro t ht
    dsimp [X, g]
    rw [dampedExpZero_of_neg ht, dampedExpOne_of_neg ht,
      dampedExpOne_of_neg (by linarith : t - τ < 0),
      bromwichHalfPlaneReal_eq_zero_of_nonpos hΦ0 hσ_gt ht.le]
    ring
  have hX_zero : X 0 = 1 := by
    dsimp [X, g]
    rw [dampedExpZero_of_nonneg le_rfl, dampedExpOne_of_nonneg le_rfl,
      dampedExpOne_of_neg (by linarith : 0 - τ < 0),
      bromwichHalfPlaneReal_eq_zero_of_nonpos hΦ0 hσ_gt le_rfl]
    simp
  have hX_cont : ContinuousOn X (Set.Ici 0) := by
    refine (((continuousOn_dampedExpZero c₀).add
      ((continuous_const.mul (continuous_dampedExpOne c₀)).continuousOn)).add
      ((continuous_const.mul ((continuous_dampedExpOne c₀).comp
        (continuous_id.sub continuous_const))).continuousOn)).add
      (continuous_bromwichHalfPlaneReal hΦ0 hσ_gt).continuousOn
  have hX_deriv : ∀ t : ℝ, 0 < t → t ≠ τ → HasDerivAt X (a * X t + b * X (t - τ)) t := by
    intro t ht htτ
    have hd0 : HasDerivAt (dampedExpZero c₀) (-c₀ * dampedExpZero c₀ t) t :=
      hasDerivAt_dampedExpZero ht
    have hd1 : HasDerivAt (dampedExpOne c₀) (dampedExpZero c₀ t - c₀ * dampedExpOne c₀ t) t :=
      hasDerivAt_dampedExpOne ht.ne'
    have hd1_shift : HasDerivAt (fun s ↦ dampedExpOne c₀ (s - τ))
        (dampedExpZero c₀ (t - τ) - c₀ * dampedExpOne c₀ (t - τ)) t := by
      have h := (hasDerivAt_dampedExpOne (c₀ := c₀) (sub_ne_zero.mpr htτ)).comp t
        ((hasDerivAt_id' t).sub_const τ)
      rw [mul_one] at h; exact h
    have hdg : HasDerivAt g (bromwichHalfPlaneReal σ (fun z : ℂ ↦ z * Φ z) t) t := by
      have hcd := contDiff_bromwichHalfPlaneReal hΦ hσ_gt
      have h1 := iteratedDeriv_bromwichHalfPlaneReal hΦ hσ_gt (k := 1) le_rfl t
      simp only [iteratedDeriv_one, pow_one] at h1
      rw [← h1]; exact (hcd.differentiable (by simp) t).hasDerivAt
    have hΦ_z : HasHalfPlaneDecay σ₀ 0 (fun z : ℂ ↦ z * Φ z) := hΦ.mul_id
    have hΦ_shift : HasHalfPlaneDecay σ₀ 0 (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * z) * Φ z) :=
      hasHalfPlaneDecay_cexp_neg_mul hτ.le hΦ0
    have hg_shift : g (t - τ) =
        bromwichHalfPlaneReal σ (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * z) * Φ z) t :=
      (bromwichHalfPlaneReal_cexp_neg_mul σ τ Φ t).symm
    have hg_comb : bromwichHalfPlaneReal σ (fun z : ℂ ↦ z * Φ z) t - a * g t - b * g (t - τ) =
        bromwichHalfPlaneReal σ (fun z : ℂ ↦ hayesCharFun a b τ z * Φ z) t := by
      rw [hg_shift]
      have h1 := bromwichHalfPlaneReal_sub t hΦ_z (hΦ0.const_mul (a : ℂ)) hσ_gt
      have h2 := bromwichHalfPlaneReal_sub t (hΦ_z.sub (hΦ0.const_mul (a : ℂ)))
        (hΦ_shift.const_mul (b : ℂ)) hσ_gt
      rw [bromwichHalfPlaneReal_ofReal_mul σ a Φ t] at h1
      rw [bromwichHalfPlaneReal_ofReal_mul σ b
        (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * z) * Φ z) t] at h2
      have hfun : (fun z : ℂ ↦ z * Φ z - (a : ℂ) * Φ z -
          (b : ℂ) * (Complex.exp (-(τ : ℂ) * z) * Φ z)) =
          fun z : ℂ ↦ hayesCharFun a b τ z * Φ z := by
        ext z; simp [hayesCharFun_apply]; ring
      rw [hfun] at h2; linarith
    let F₂ : ℂ → ℂ := fun z ↦ 1 / (z + (c₀ : ℂ)) ^ 2
    have hF₂ : HasHalfPlaneDecay σ₀ 0 F₂ :=
      (hasHalfPlaneDecay_inv_add_sq c₀).mono_abscissa (by dsimp [c₀]; linarith)
    have hF₂_τ : HasHalfPlaneDecay σ₀ 0 (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * z) * F₂ z) :=
      hasHalfPlaneDecay_cexp_neg_mul hτ.le hF₂
    have hF₂_2τ : HasHalfPlaneDecay σ₀ 0
        (fun z : ℂ ↦ Complex.exp (-((2 * τ : ℝ) : ℂ) * z) * F₂ z) :=
      hasHalfPlaneDecay_cexp_neg_mul (by linarith) hF₂
    have hline_eq : ∀ y : ℝ,
        (fun z : ℂ ↦ hayesCharFun a b τ z * Φ z) ((σ : ℂ) + (y : ℂ) * Complex.I) =
          (((c₀ + a) ^ 2 : ℝ) : ℂ) * F₂ ((σ : ℂ) + (y : ℂ) * Complex.I) +
            ((2 * b * (c₀ + a) : ℝ) : ℂ) *
              (Complex.exp (-(τ : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I)) *
                F₂ ((σ : ℂ) + (y : ℂ) * Complex.I)) +
            ((b ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-((2 * τ : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I)) *
                F₂ ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      intro y
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hchar_ne : hayesCharFun a b τ z ≠ 0 := hno z (by simp [z, hσ_gt.le])
      change hayesCharFun a b τ z * (N z ^ 2 / ((z + (c₀ : ℂ)) ^ 2 * hayesCharFun a b τ z)) = _
      rw [mul_div_assoc', mul_comm ((z + (c₀ : ℂ)) ^ 2), mul_div_mul_left _ _ hchar_ne]
      dsimp only [N, F₂]
      rw [show Complex.exp (-((2 * τ : ℝ) : ℂ) * z) = Complex.exp (-(τ : ℂ) * z) ^ 2 by
        rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; ring
    have hker_eval : bromwichHalfPlaneReal σ (fun z : ℂ ↦ hayesCharFun a b τ z * Φ z) t =
        (c₀ + a) ^ 2 * dampedExpOne c₀ t + 2 * b * (c₀ + a) * dampedExpOne c₀ (t - τ) +
          b ^ 2 * dampedExpOne c₀ (t - 2 * τ) := by
      have hcongr : bromwichHalfPlaneReal σ (fun z : ℂ ↦ hayesCharFun a b τ z * Φ z) t =
          bromwichHalfPlaneReal σ (fun z : ℂ ↦
            (((c₀ + a) ^ 2 : ℝ) : ℂ) * F₂ z +
              ((2 * b * (c₀ + a) : ℝ) : ℂ) * (Complex.exp (-(τ : ℂ) * z) * F₂ z) +
              ((b ^ 2 : ℝ) : ℂ) * (Complex.exp (-((2 * τ : ℝ) : ℂ) * z) * F₂ z)) t := by
        rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def]
        exact congrArg Complex.re (bromwichHalfPlane_congr t hline_eq)
      rw [hcongr, bromwichHalfPlaneReal_add t
          ((hF₂.const_mul (((c₀ + a) ^ 2 : ℝ) : ℂ)).add
            (hF₂_τ.const_mul ((2 * b * (c₀ + a) : ℝ) : ℂ)))
          (hF₂_2τ.const_mul ((b ^ 2 : ℝ) : ℂ)) hσ_gt,
        bromwichHalfPlaneReal_add t (hF₂.const_mul (((c₀ + a) ^ 2 : ℝ) : ℂ))
          (hF₂_τ.const_mul ((2 * b * (c₀ + a) : ℝ) : ℂ)) hσ_gt,
        bromwichHalfPlaneReal_ofReal_mul, bromwichHalfPlaneReal_ofReal_mul,
        bromwichHalfPlaneReal_ofReal_mul,
        bromwichHalfPlaneReal_cexp_neg_mul σ τ F₂ t,
        bromwichHalfPlaneReal_cexp_neg_mul σ (2 * τ) F₂ t,
        bromwichHalfPlaneReal_inv_add_sq hc₀_lt t,
        bromwichHalfPlaneReal_inv_add_sq hc₀_lt (t - τ),
        bromwichHalfPlaneReal_inv_add_sq hc₀_lt (t - 2 * τ)]
    have hX_shift : X (t - τ) =
        dampedExpZero c₀ (t - τ) + (c₀ + a) * dampedExpOne c₀ (t - τ) +
          b * dampedExpOne c₀ (t - 2 * τ) + g (t - τ) := by dsimp [X]; ring_nf
    have htot := ((hd0.add (hd1.const_mul (c₀ + a))).add (hd1_shift.const_mul b)).add hdg
    convert htot using 1; rw [hX_shift]; dsimp [X]; linarith [hg_comb, hker_eval]
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_exp_bound_dampedExpOne hc₀_lt
  obtain ⟨Cg, hCg, hbg⟩ := exists_norm_bromwichHalfPlane_le_mul_exp hΦ0 hσ_gt
  set γ : ℝ := -σ
  have hγ : 0 < γ := by dsimp [γ]; linarith
  set M : ℝ := 1 + |c₀ + a| * C₁ + |b| * (C₁ * Real.exp (γ * τ)) + Cg + 1
  have hM : 0 < M := by
    dsimp [M]; linarith [mul_nonneg (abs_nonneg (c₀ + a)) hC₁,
      mul_nonneg (abs_nonneg b) (mul_nonneg hC₁ (Real.exp_pos (γ * τ)).le)]
  refine ⟨X, M, γ, hM, hγ, hX_neg, hX_zero, hX_cont, hX_deriv, fun t ht ↦ ?_⟩
  have h0_le : |dampedExpZero c₀ t| ≤ 1 * Real.exp (-γ * t) := by
    rw [dampedExpZero_of_nonneg ht, abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr (by dsimp [γ, c₀, σ]; nlinarith)
  have h1_le : |(c₀ + a) * dampedExpOne c₀ t| ≤ (|c₀ + a| * C₁) * Real.exp (-γ * t) := by
    rw [abs_mul]
    calc |c₀ + a| * |dampedExpOne c₀ t| ≤ |c₀ + a| * (C₁ * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hb₁ t ht) (abs_nonneg _)
      _ = (|c₀ + a| * C₁) * Real.exp (-γ * t) := by dsimp [γ]; rw [neg_neg, mul_assoc]
  have h1s_le : |b * dampedExpOne c₀ (t - τ)| ≤
      (|b| * (C₁ * Real.exp (γ * τ))) * Real.exp (-γ * t) := by
    rw [abs_mul, mul_assoc (|b|)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
    by_cases htτ : 0 ≤ t - τ
    · calc |dampedExpOne c₀ (t - τ)| ≤ C₁ * Real.exp (σ * (t - τ)) := hb₁ (t - τ) htτ
        _ = (C₁ * Real.exp (γ * τ)) * Real.exp (-γ * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [γ]; ring
    · push Not at htτ
      rw [dampedExpOne_of_neg htτ, abs_zero]
      exact mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hg_le : |g t| ≤ Cg * Real.exp (-γ * t) := by
    have h1 := (Complex.abs_re_le_norm (bromwichHalfPlane σ Φ t)).trans (hbg t)
    dsimp [g, γ, bromwichHalfPlaneReal_def] at h1 ⊢; simpa [neg_neg] using h1
  dsimp [X]
  have htri1 := abs_add_le
    (dampedExpZero c₀ t + (c₀ + a) * dampedExpOne c₀ t + b * dampedExpOne c₀ (t - τ)) (g t)
  have htri2 := abs_add_le
    (dampedExpZero c₀ t + (c₀ + a) * dampedExpOne c₀ t) (b * dampedExpOne c₀ (t - τ))
  have htri3 := abs_add_le (dampedExpZero c₀ t) ((c₀ + a) * dampedExpOne c₀ t)
  have hexp_pos : 0 ≤ Real.exp (-γ * t) := (Real.exp_pos _).le
  dsimp [M]; nlinarith

/-- **Existence and Exponential Decay of the Scalar Delay Fundamental Solution**: if $\tau \ge 0$
and every root of $\Delta_{a,b,\tau}(z) = z - a - b e^{-\tau z}$ lies in the open left
half-plane $\mathrm{Re}(z) < 0$, then there exist a fundamental solution $X : \mathbb{R} \to
\mathbb{R}$ and constants $M, \gamma > 0$ such that $X(t) = 0$ for $t < 0$, $X(0) = 1$, $X$ is
continuous on $[0, \infty)$, $X'(t) = a X(t) + b X(t - \tau)$ for all $t > 0$ with $t \ne \tau$,
and $|X(t)| \le M e^{-\gamma t}$ for all $t \ge 0$. -/
theorem exists_expDecay_scalarDelayFundamental {a b τ : ℝ} (hτ : 0 ≤ τ)
    (hroots : ∀ z : ℂ, hayesCharFun a b τ z = 0 → z.re < 0) :
    ∃ (X : ℝ → ℝ) (M γ : ℝ), 0 < M ∧ 0 < γ ∧
      (∀ t < 0, X t = 0) ∧ X 0 = 1 ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t : ℝ, 0 < t → t ≠ τ → HasDerivAt X (a * X t + b * X (t - τ)) t) ∧
      ∀ t : ℝ, 0 ≤ t → |X t| ≤ M * Real.exp (-γ * t) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact exists_expDecay_scalarDelayFundamental_tau_zero hroots
  · exact exists_expDecay_scalarDelayFundamental_tau_pos hτ_pos hroots

end FundamentalSolution

/-! ### 4. Variation-of-Constants Formula -/

section VariationOfConstants

private lemma intervalIntegral_shifted_zero_of_ge {X y : ℝ → ℝ} {t τ s : ℝ}
    (hX_neg : ∀ r < 0, X r = 0) (hs : t - τ ≤ s) :
    ∫ u in (t - τ)..s, X (t - u - τ) * y u = 0 := by
  have hcongr : EqOn (fun u ↦ X (t - u - τ) * y u) (fun _ ↦ 0) (Ioc (t - τ) s) := fun u hu ↦ by
    simp [hX_neg (t - u - τ) (by linarith [hu.1])]
  rw [intervalIntegral.integral_of_le hs, setIntegral_congr_fun measurableSet_Ioc hcongr,
    MeasureTheory.integral_zero]

private lemma continuousOn_shifted_kernel_mul {X y : ℝ → ℝ} {t₀ t τ : ℝ} (hτ : 0 ≤ τ)
    (hX_cont : ContinuousOn X (Set.Ici 0)) (hy_cont : ContinuousOn y (Set.Icc (t₀ - τ) t)) :
    ContinuousOn (fun u ↦ X (t - u - τ) * y u) (Set.Icc (t₀ - τ) (t - τ)) :=
  (hX_cont.comp ((continuous_const.sub continuous_id).sub continuous_const).continuousOn
    fun u hu ↦ show 0 ≤ t - u - τ by linarith [hu.2]).mul
    (hy_cont.mono (Set.Icc_subset_Icc_right (by linarith)))

private lemma intervalIntegrable_shifted_kernel_mul {X y : ℝ → ℝ} {t₀ t τ a b : ℝ} (hτ : 0 ≤ τ)
    (hX_cont : ContinuousOn X (Set.Ici 0)) (hy_cont : ContinuousOn y (Set.Icc (t₀ - τ) t))
    (ha1 : t₀ - τ ≤ a) (ha2 : a ≤ t - τ) (hb1 : t₀ - τ ≤ b) (hb2 : b ≤ t - τ) :
    IntervalIntegrable (fun u ↦ X (t - u - τ) * y u) volume a b := by
  refine ((continuousOn_shifted_kernel_mul hτ hX_cont hy_cont).mono ?_).intervalIntegrable
  intro u hu; simp only [Set.mem_uIcc] at hu
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma shifted_window_integral_eq {X y : ℝ → ℝ} {t₀ t τ s : ℝ} (hτ : 0 ≤ τ)
    (hX_neg : ∀ r < 0, X r = 0) (hX_cont : ContinuousOn X (Set.Ici 0))
    (hy_cont : ContinuousOn y (Set.Icc (t₀ - τ) t)) (hst0 : t₀ ≤ s) (hst : s ≤ t) :
    (∫ u in (s - τ)..s, X (t - u - τ) * y u) =
      (if s ≤ t - τ then ∫ u in (t - τ)..s, X (t - u - τ) * y u else 0) -
        (∫ u in (t - τ)..(s - τ), X (t - u - τ) * y u) := by
  have hsτ1 : t₀ - τ ≤ s - τ := by linarith
  have hsτ2 : s - τ ≤ t - τ := by linarith
  by_cases hs : s ≤ t - τ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_shifted_kernel_mul hτ hX_cont hy_cont hsτ1 hsτ2 (by linarith) hs)
      (intervalIntegrable_shifted_kernel_mul hτ hX_cont hy_cont (by linarith) hs (by linarith)
        le_rfl)
    have hsym1 := intervalIntegral.integral_symm (a := t - τ) (b := s)
      (μ := volume) (f := fun u ↦ X (t - u - τ) * y u)
    have hsym2 := intervalIntegral.integral_symm (a := t - τ) (b := s - τ)
      (μ := volume) (f := fun u ↦ X (t - u - τ) * y u)
    linarith
  · push Not at hs
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs), zero_sub,
      ← intervalIntegral.integral_symm]
    have hi2 : IntervalIntegrable (fun u ↦ X (t - u - τ) * y u) volume (t - τ) s :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hs.le] at hu
          simp [hX_neg (t - u - τ) (by linarith [hu.1])]))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_shifted_kernel_mul hτ hX_cont hy_cont hsτ1 hsτ2 (by linarith) le_rfl) hi2,
      intervalIntegral_shifted_zero_of_ge hX_neg hs.le, add_zero]

private lemma continuousOn_shifted_window_integral {X y : ℝ → ℝ} {t₀ t τ : ℝ} (hτ : 0 ≤ τ)
    (hX_neg : ∀ r < 0, X r = 0) (hX_cont : ContinuousOn X (Set.Ici 0))
    (hy_cont : ContinuousOn y (Set.Icc (t₀ - τ) t)) (ht : t₀ ≤ t) :
    ContinuousOn (fun s ↦ ∫ u in (s - τ)..s, X (t - u - τ) * y u) (Set.Icc t₀ t) := by
  set φ : ℝ → ℝ := fun u ↦ X (t - u - τ) * y u
  set P : ℝ → ℝ := fun w ↦ ∫ u in (t - τ)..w, φ u
  have hP_cont : ContinuousOn P (Set.Icc (t₀ - τ) (t - τ)) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_shifted_kernel_mul hτ hX_cont hy_cont le_rfl
        (show t₀ - τ ≤ t - τ by linarith) (by linarith) le_rfl) Set.right_mem_uIcc
    rwa [Set.uIcc_of_le (show t₀ - τ ≤ t - τ by linarith)] at h
  have hsub2 : MapsTo (fun s ↦ s - τ) (Set.Icc t₀ t) (Set.Icc (t₀ - τ) (t - τ)) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub1 : MapsTo id (Set.Icc t₀ t ∩ Set.Iic (t - τ)) (Set.Icc (t₀ - τ) (t - τ)) :=
    fun s hs ↦ ⟨by change t₀ - τ ≤ s; linarith [hs.1.1], hs.2⟩
  have hc1 : ContinuousOn (fun s ↦ ∫ u in (s - τ)..s, φ u) (Set.Icc t₀ t ∩ Set.Iic (t - τ)) :=
    ((hP_cont.comp continuousOn_id hsub1).sub
      (hP_cont.comp (continuous_id.sub continuous_const).continuousOn
        (hsub2.mono_left Set.inter_subset_left))).congr fun s hs ↦ by
      dsimp only [Pi.sub_apply, Function.comp_apply, id_eq, P, φ]
      have hsle : s ≤ t - τ := hs.2
      rw [shifted_window_integral_eq hτ hX_neg hX_cont hy_cont hs.1.1 hs.1.2,
        ite_eq_left_iff.mpr fun h ↦ absurd hsle h]
  have hc2 : ContinuousOn (fun s ↦ ∫ u in (s - τ)..s, φ u) (Set.Icc t₀ t ∩ Set.Ici (t - τ)) :=
    ((hP_cont.comp (continuous_id.sub continuous_const).continuousOn
      (hsub2.mono_left Set.inter_subset_left)).neg).congr fun s hs ↦ by
      dsimp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply, id_eq, P, φ]
      rw [shifted_window_integral_eq hτ hX_neg hX_cont hy_cont hs.1.1 hs.1.2]
      split_ifs with hle
      · rw [le_antisymm hle hs.2, intervalIntegral.integral_same, zero_sub]
      · exact zero_sub _
  have hunion : Set.Icc t₀ t =
      (Set.Icc t₀ t ∩ Set.Iic (t - τ)) ∪ (Set.Icc t₀ t ∩ Set.Ici (t - τ)) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, Set.mem_Ici, Set.mem_union]
    exact ⟨fun hs ↦ (le_total s (t - τ)).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ ⟨hs, h⟩),
      by rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs⟩
  rw [hunion]
  exact hc1.union_of_isClosed hc2 (isClosed_Icc.inter isClosed_Iic)
    (isClosed_Icc.inter isClosed_Ici)

private lemma hasDerivAt_shifted_window_integral {X y : ℝ → ℝ} {t₀ t τ s : ℝ} (hτ : 0 ≤ τ)
    (hX_neg : ∀ r < 0, X r = 0) (hX_cont : ContinuousOn X (Set.Ici 0))
    (hy_cont : ContinuousOn y (Set.Icc (t₀ - τ) t)) (hts : t₀ < s) (hst : s < t)
    (hne : s ≠ t - τ) :
    HasDerivAt (fun r ↦ ∫ u in (r - τ)..r, X (t - u - τ) * y u)
      (X (t - s - τ) * y s - X (t - s) * y (s - τ)) s := by
  set φ : ℝ → ℝ := fun u ↦ X (t - u - τ) * y u
  set P : ℝ → ℝ := fun w ↦ ∫ u in (t - τ)..w, φ u
  have hφ_cont := continuousOn_shifted_kernel_mul hτ hX_cont hy_cont
  have hP_deriv : ∀ w ∈ Set.Ioo (t₀ - τ) (t - τ), HasDerivAt P (φ w) w := fun w hw ↦
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_shifted_kernel_mul hτ hX_cont hy_cont hw.1.le hw.2.le
        (by linarith) le_rfl).symm
      ((hφ_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w hw)
      (hφ_cont.continuousAt (Icc_mem_nhds hw.1 hw.2))
  have hP_sub : HasDerivAt (fun r ↦ P (r - τ)) (φ (s - τ) * 1) s := by
    have h := (hP_deriv (s - τ) ⟨by linarith, by linarith⟩).comp s ((hasDerivAt_id' s).sub_const τ)
    exact h
  have hφ_sub : φ (s - τ) = X (t - s) * y (s - τ) := by dsimp [φ]; congr 2; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun r ↦ ∫ u in (r - τ)..r, φ u) =ᶠ[𝓝 s] fun r ↦ P r - P (r - τ) := by
      filter_upwards [Ioo_mem_nhds hts hlt] with r hr
      rw [shifted_window_integral_eq hτ hX_neg hX_cont hy_cont hr.1.le (by linarith [hr.2]),
        ite_eq_left_iff.mpr fun h ↦ absurd hr.2.le h]
    refine (((hP_deriv s ⟨by linarith, hlt⟩).sub hP_sub).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hφ_sub, mul_one]
  · have hev : (fun r ↦ ∫ u in (r - τ)..r, φ u) =ᶠ[𝓝 s] fun r ↦ -P (r - τ) := by
      filter_upwards [Ioo_mem_nhds (max_lt hts hgt) hst] with r hr
      have hr0 : t₀ ≤ r := (le_max_left _ _).trans hr.1.le
      have hrtτ : t - τ < r := (le_max_right _ _).trans_lt hr.1
      rw [shifted_window_integral_eq hτ hX_neg hX_cont hy_cont hr0 hr.2.le,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hrtτ), zero_sub]
    refine (hP_sub.neg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hφ_sub, hX_neg (t - s - τ) (by linarith)]; ring

/-- **Variation-of-Constants Formula for Forced Scalar Delay Equations**: if $X$ is the
fundamental solution of $x'(t) = a x(t) + b x(t - \tau)$ ($\tau \ge 0$) and $y$ is continuous on
$[t_0 - \tau, t]$ and satisfies $y'(s) = a y(s) + b y(s - \tau) + g(s)$ on $(t_0, t)$ for
$t_0 \le t$ with $g$ continuous on $[t_0, t]$, then
$$y(t) = X(t - t_0) y(t_0) + b \int_{t_0 - \tau}^{t_0} X(t - u - \tau) y(u)\,du
  + \int_{t_0}^{t} X(t - s) g(s)\,ds.$$ -/
theorem scalarDelay_variation_of_constants {a b τ t₀ t : ℝ} (hτ : 0 ≤ τ) (ht : t₀ ≤ t)
    {X y g : ℝ → ℝ}
    (hX_neg : ∀ s < 0, X s = 0) (hX0 : X 0 = 1) (hX_cont : ContinuousOn X (Set.Ici 0))
    (hX_deriv : ∀ s : ℝ, 0 < s → s ≠ τ → HasDerivAt X (a * X s + b * X (s - τ)) s)
    (hy_cont : ContinuousOn y (Set.Icc (t₀ - τ) t)) (hg_cont : ContinuousOn g (Set.Icc t₀ t))
    (hy_deriv : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt y (a * y s + b * y (s - τ) + g s) s) :
    y t = X (t - t₀) * y t₀ + b * (∫ u in (t₀ - τ)..t₀, X (t - u - τ) * y u) +
      ∫ s in t₀..t, X (t - s) * g s := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [sub_self, hX0, one_mul, intervalIntegral.integral_same,
      intervalIntegral_shifted_zero_of_ge hX_neg (hs := show t₀ - τ ≤ t₀ by linarith),
      mul_zero, add_zero, add_zero]
  · set H : ℝ → ℝ := fun s ↦ X (t - s) * y s + b * (∫ u in (s - τ)..s, X (t - u - τ) * y u)
    set F' : ℝ → ℝ := fun s ↦ X (t - s) * g s
    have hX_shift_cont : ContinuousOn (fun s ↦ X (t - s)) (Set.Icc t₀ t) :=
      hX_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦ sub_nonneg.mpr hs.2
    have hH_cont : ContinuousOn H (Set.Icc t₀ t) :=
      (hX_shift_cont.mul (hy_cont.mono (Set.Icc_subset_Icc_left (by linarith)))).add
        (continuousOn_const.mul
          (continuousOn_shifted_window_integral hτ hX_neg hX_cont hy_cont ht))
    have hF'_int : IntervalIntegrable F' volume t₀ t :=
      (hX_shift_cont.mul hg_cont).intervalIntegrable_of_Icc ht
    have hH_deriv : ∀ s ∈ Set.Ioo t₀ t, s ≠ t - τ → HasDerivAt H (F' s) s := by
      intro s hs hne
      have hdX : HasDerivAt (fun r ↦ X (t - r)) ((a * X (t - s) + b * X (t - s - τ)) * (-1)) s :=
        (hX_deriv (t - s) (sub_pos.mpr hs.2) (fun h ↦ hne (by linarith))).comp s
          ((hasDerivAt_id s).const_sub t)
      have hdI := hasDerivAt_shifted_window_integral hτ hX_neg hX_cont hy_cont hs.1 hs.2 hne
      refine ((hdX.mul (hy_deriv s hs)).add (hdI.const_mul b)).congr_deriv ?_
      dsimp [F']; ring
    have hftc : ∫ s in t₀..t, F' s = H t - H t₀ := by
      rcases le_or_gt (t - τ) t₀ with hle | hgt
      · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hH_cont
          (fun s hs ↦ hH_deriv s hs (by linarith [hs.1])) hF'_int
      · have hle2 : t - τ ≤ t := by linarith
        have hi1 : IntervalIntegrable F' volume t₀ (t - τ) :=
          hF'_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hgt.le, hle2⟩)))
        have hi2 : IntervalIntegrable F' volume (t - τ) t :=
          hF'_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hgt.le, hle2⟩)))
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le
          (hH_cont.mono (Set.Icc_subset_Icc_right hle2))
          (fun s hs ↦ hH_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 hle2⟩ hs.2.ne) hi1
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle2
          (hH_cont.mono (Set.Icc_subset_Icc_left hgt.le))
          (fun s hs ↦ hH_deriv s ⟨lt_of_lt_of_le hgt hs.1.le, hs.2⟩ hs.1.ne') hi2
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]; ring
    have hHt : H t = y t := by
      change X (t - t) * y t + b * (∫ u in (t - τ)..t, X (t - u - τ) * y u) = y t
      rw [sub_self, hX0, one_mul,
        intervalIntegral_shifted_zero_of_ge hX_neg (hs := show t - τ ≤ t by linarith),
        mul_zero, add_zero]
    rw [hHt] at hftc
    dsimp [H, F'] at hftc ⊢
    linarith

end VariationOfConstants

/-! ### 5. Principle of Linearized Stability and Concrete Witnesses -/

section NonlinearLyapunovStability

private lemma exists_linearization_remainder_bound {f : ℝ → ℝ → ℝ}
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : f 0 0 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₁ > 0, ContinuousOn (Function.uncurry f) (Metric.closedBall (0, 0) r₁) ∧
      ∀ u v : ℝ, |u| ≤ r₁ → |v| ≤ r₁ →
        |f u v - deriv (fun u' ↦ f u' 0) 0 * u - deriv (fun v' ↦ f 0 v') 0 * v| ≤
          η * (|u| + |v|) := by
  obtain ⟨U, hU_open, h0_mem, hU_cd⟩ := hf_smooth.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hU_cd
  obtain ⟨r_cont, hr_cont, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (0, 0) h0_mem
  have hcont_ball := hU_cd.continuousOn.mono hball_sub
  set L : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (Function.uncurry f) (0, 0)
  have hL : HasFDerivAt (Function.uncurry f) L (0, 0) :=
    (hf_smooth.differentiableAt one_ne_zero).hasFDerivAt
  have ha : deriv (fun u' ↦ f u' 0) 0 = L (1, 0) := by
    have h1 := (HasFDerivAt.comp (f := fun u' : ℝ ↦ (u', (0 : ℝ))) (0 : ℝ) hL
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 :=
        ℝ) (0 : ℝ) (0 : ℝ)))).hasDerivAt
    exact (by simpa [Function.comp_def] using h1 : HasDerivAt (fun u' ↦ f u' 0) (L (1, 0)) 0).deriv
  have hb : deriv (fun v' ↦ f 0 v') 0 = L (0, 1) := by
    have h1 := (hL.comp (0 : ℝ) ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hasFDerivAt_id (0 : ℝ)))).hasDerivAt
    exact (by simpa [Function.comp_def] using h1 : HasDerivAt (fun v' ↦ f 0 v') (L (0, 1)) 0).deriv
  have hL_eval : ∀ u v : ℝ,
      L (u, v) = deriv (fun u' ↦ f u' 0) 0 * u + deriv (fun v' ↦ f 0 v') 0 * v := fun u v ↦ by
    have hp : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb]; ring
  have hlittle := hL.isLittleO.def (half_pos hη)
  rw [Metric.eventually_nhds_iff] at hlittle
  obtain ⟨r_lin, hr_lin, hbound⟩ := hlittle
  set r₁ : ℝ := min (r_cont / 2) (r_lin / 2)
  have hr₁ : 0 < r₁ := lt_min (half_pos hr_cont) (half_pos hr_lin)
  refine ⟨r₁, hr₁, hcont_ball.mono (Metric.closedBall_subset_ball
    ((min_le_left _ _).trans_lt (half_lt_self hr_cont))), fun u v hu hv ↦ ?_⟩
  have hnorm_le : ‖(u, v)‖ ≤ r₁ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hu hv
  have hdist : dist (u, v) (0, 0) < r_lin := by
    rw [← Prod.zero_eq_mk, dist_zero_right]
    exact hnorm_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_lin))
  have hb0 := hbound hdist
  simp only [Function.uncurry_apply_pair, hf0, Prod.mk_sub_mk, sub_zero, Real.norm_eq_abs] at hb0
  rw [sub_sub, ← hL_eval u v]
  have hnorm_sum : ‖(u, v)‖ ≤ |u| + |v| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg v)) (le_add_of_nonneg_left (abs_nonneg u))
  calc |f u v - L (u, v)| ≤ η / 2 * ‖(u, v)‖ := hb0
    _ ≤ η * (|u| + |v|) := by nlinarith [norm_nonneg (u, v)]

private lemma exit_time_abs_lt_of_variation_of_constants {b τ t₀ sStar M γ r δ : ℝ}
    (hτ : 0 ≤ τ) (hts : t₀ < sStar) (hM : 0 < M) (hγ : 0 < γ) (hr : 0 < r)
    {X y g : ℝ → ℝ}
    (hX_neg : ∀ s < 0, X s = 0)
    (hX_bound : ∀ s : ℝ, 0 ≤ s → |X s| ≤ M * Real.exp (-γ * s))
    (hy_init : ∀ s ≤ t₀, |y s| < δ)
    (hδ_bound : M * (1 + |b| * τ * Real.exp (γ * τ)) * δ ≤ r / 2)
    (hg_int : IntervalIntegrable (fun s ↦ X (sStar - s) * g s) volume t₀ sStar)
    (hg_bound : ∀ s ∈ Set.Icc t₀ sStar, |g s| ≤ (γ / (2 * M)) * r)
    (hvoc : y sStar = X (sStar - t₀) * y t₀ + b * (∫ u in (t₀ - τ)..t₀, X (sStar - u - τ) * y u) +
      ∫ s in t₀..sStar, X (sStar - s) * g s) :
    |y sStar| < r := by
  have hterm1 : |X (sStar - t₀) * y t₀| ≤ M * δ := by
    rw [abs_mul]
    have hX1 : |X (sStar - t₀)| ≤ M := by
      calc |X (sStar - t₀)| ≤ M * Real.exp (-γ * (sStar - t₀)) := hX_bound _ (by linarith)
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hM.le
        _ = M := mul_one M
    exact mul_le_mul hX1 (hy_init t₀ le_rfl).le (abs_nonneg _) hM.le
  have hterm2 : |b * (∫ u in (t₀ - τ)..t₀, X (sStar - u - τ) * y u)| ≤
      (M * |b| * τ * Real.exp (γ * τ)) * δ := by
    rw [abs_mul]
    have hint_le : |∫ u in (t₀ - τ)..t₀, X (sStar - u - τ) * y u| ≤
        (M * Real.exp (γ * τ) * δ) * τ := by
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t₀ - τ) (b := t₀) (C := M * Real.exp (γ * τ) * δ)
        (f := fun u ↦ X (sStar - u - τ) * y u) fun u hu ↦ ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ t₀ - (t₀ - τ) by linarith)] at hconst
        convert hconst using 2; ring
      · rw [uIoc_of_le (by linarith)] at hu; rw [Real.norm_eq_abs, abs_mul]
        have hXu : |X (sStar - u - τ)| ≤ M * Real.exp (γ * τ) := by
          rcases lt_or_ge (sStar - u - τ) 0 with hneg | hpos
          · rw [hX_neg _ hneg, abs_zero]; positivity
          · calc |X (sStar - u - τ)| ≤ M * Real.exp (-γ * (sStar - u - τ)) := hX_bound _ hpos
              _ ≤ M * Real.exp (γ * τ) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.2])) hM.le
        exact mul_le_mul hXu (hy_init u hu.2).le (abs_nonneg _) (by positivity)
    calc |b| * |∫ u in (t₀ - τ)..t₀, X (sStar - u - τ) * y u|
        ≤ |b| * ((M * Real.exp (γ * τ) * δ) * τ) := mul_le_mul_of_nonneg_left hint_le (abs_nonneg b)
      _ = (M * |b| * τ * Real.exp (γ * τ)) * δ := by ring
  have hterm3 : |∫ s in t₀..sStar, X (sStar - s) * g s| < r / 2 := by
    have habs_int := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := fun s ↦ X (sStar - s) * g s) hts.le
    have hker_int : IntervalIntegrable (fun s ↦ (r / 2) * (γ * Real.exp (-γ * (sStar - s))))
        volume t₀ sStar := Continuous.intervalIntegrable (by fun_prop) _ _
    have hmono : (∫ s in t₀..sStar, |X (sStar - s) * g s|) ≤
        ∫ s in t₀..sStar, (r / 2) * (γ * Real.exp (-γ * (sStar - s))) := by
      refine intervalIntegral.integral_mono_on hts.le hg_int.abs hker_int fun s hs ↦ ?_
      rw [abs_mul]
      calc |X (sStar - s)| * |g s|
          ≤ (M * Real.exp (-γ * (sStar - s))) * ((γ / (2 * M)) * r) :=
            mul_le_mul (hX_bound _ (by linarith [hs.2])) (hg_bound s hs) (abs_nonneg _)
              (by positivity)
        _ = (r / 2) * (γ * Real.exp (-γ * (sStar - s))) := by field_simp
    have hftc : (∫ s in t₀..sStar, (r / 2) * (γ * Real.exp (-γ * (sStar - s)))) =
        (r / 2) * (1 - Real.exp (-γ * (sStar - t₀))) := by
      have hd : ∀ s ∈ Set.uIcc t₀ sStar,
          HasDerivAt (fun u ↦ (r / 2) * Real.exp (-γ * (sStar - u)))
            ((r / 2) * (γ * Real.exp (-γ * (sStar - s)))) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u ↦ -γ * (sStar - u)) γ s := by
          simpa using ((hasDerivAt_id s).const_sub sStar).const_mul (-γ)
        simpa [mul_assoc, mul_left_comm, mul_comm] using (h1.exp).const_mul (r / 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hker_int]; simp [sub_self]; ring
    have hexp_pos : 0 < Real.exp (-γ * (sStar - t₀)) := Real.exp_pos _
    calc |∫ s in t₀..sStar, X (sStar - s) * g s|
        ≤ (r / 2) * (1 - Real.exp (-γ * (sStar - t₀))) := habs_int.trans (hmono.trans_eq hftc)
      _ < (r / 2) * 1 := mul_lt_mul_of_pos_left (by linarith) (half_pos hr)
      _ = r / 2 := mul_one _
  have htri : |y sStar| ≤ |X (sStar - t₀) * y t₀| +
      |b * (∫ u in (t₀ - τ)..t₀, X (sStar - u - τ) * y u)| +
      |∫ s in t₀..sStar, X (sStar - s) * g s| := by
    rw [hvoc]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith [show M * δ + (M * |b| * τ * Real.exp (γ * τ)) * δ =
    M * (1 + |b| * τ * Real.exp (γ * τ)) * δ by ring]

private lemma nonlinearScalarDelay_lyapunovStable_uniform {f : ℝ → ℝ → ℝ} {τ t₀ : ℝ} (hτ : 0 ≤ τ)
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : f 0 0 = 0)
    (hroots : ∀ z : ℂ, hayesCharFun (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) τ z = 0 →
      z.re < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ T : ℝ, ∀ y : ℝ → ℝ, ContinuousOn y (Set.Iic t₀ ∪ Set.Ioo t₀ T) →
      (∀ t ∈ Set.Ioo t₀ T, HasDerivAt y (f (y t) (y (t - τ))) t) →
      (∀ s ≤ t₀, |y s| < δ) → ∀ t ∈ Set.Ico t₀ T, |y t| < ε := by
  set a : ℝ := deriv (fun u ↦ f u 0) 0
  set b : ℝ := deriv (fun v ↦ f 0 v) 0
  obtain ⟨X, M, γ, hM, hγ, hX_neg, hX0, hX_cont, hX_deriv, hX_bound⟩ :=
    exists_expDecay_scalarDelayFundamental hτ hroots
  obtain ⟨r₁, hr₁, hf_cont, hf_rem⟩ :=
    exists_linearization_remainder_bound hf_smooth hf0 (show 0 < γ / (4 * M) by positivity)
  set C₀ : ℝ := M * (1 + |b| * τ * Real.exp (γ * τ)) + 1
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]; linarith [mul_nonneg hM.le (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (abs_nonneg b) hτ) (Real.exp_pos (γ * τ)).le))]
  intro ε hε
  set r : ℝ := min ε r₁
  have hr : 0 < r := lt_min hε hr₁
  refine ⟨r / (2 * C₀), by positivity, fun T y hy_cont hy_deriv hy_init t ht ↦ ?_⟩
  by_contra hge; push Not at hge
  have hy_cont_Icc : ContinuousOn y (Set.Icc (t₀ - τ) t) := hy_cont.mono fun u hu ↦
    (le_or_gt u t₀).imp id fun hgt ↦ ⟨hgt, hu.2.trans_lt ht.2⟩
  have hy_cont_t : ContinuousOn y (Set.Icc t₀ t) :=
    hy_cont_Icc.mono (Set.Icc_subset_Icc_left (by linarith))
  set S : Set ℝ := Set.Icc t₀ t ∩ {s : ℝ | r ≤ |y s|}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, (min_le_left ε r₁).trans hge⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((continuous_abs.comp_continuousOn hy_cont_t).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) Set.inter_subset_left
  set sStar : ℝ := sInf S
  have hsStar_mem : sStar ∈ S := hS_comp.sInf_mem hS_ne
  have hδ_lt_r : r / (2 * C₀) < r := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hts : t₀ < sStar := by
    rcases eq_or_lt_of_le hsStar_mem.1.1 with heq | hlt
    · exfalso; exact not_lt_of_ge hsStar_mem.2 ((heq ▸ hy_init t₀ le_rfl).trans hδ_lt_r)
    · exact hlt
  have hy_cont_sStar : ContinuousOn y (Set.Icc (t₀ - τ) sStar) :=
    hy_cont_Icc.mono (Set.Icc_subset_Icc_right hsStar_mem.1.2)
  have hy_on_0 : ContinuousOn y (Set.Icc t₀ sStar) :=
    hy_cont_sStar.mono (Set.Icc_subset_Icc_left (by linarith))
  have hy_le_r : ∀ s ≤ sStar, |y s| ≤ r := by
    intro s hs
    rcases le_or_gt s t₀ with hle0 | hgt0
    · exact ((hy_init s hle0).trans hδ_lt_r).le
    · rcases eq_or_lt_of_le hs with rfl | hlt_s
      · have hcl : sStar ∈ closure (Set.Ioo t₀ sStar) := by
          rw [closure_Ioo hts.ne]; exact Set.right_mem_Icc.mpr hts.le
        have hT_closed : IsClosed (Set.Icc t₀ sStar ∩ (fun u ↦ |y u|) ⁻¹' Set.Iic r) :=
          (continuous_abs.comp_continuousOn hy_on_0).preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Iic
        have hsub : Set.Ioo t₀ sStar ⊆ Set.Icc t₀ sStar ∩ (fun u ↦ |y u|) ⁻¹' Set.Iic r :=
          fun u hu ↦ ⟨Set.Ioo_subset_Icc_self hu, by
            by_contra hgt_r
            simp only [Set.mem_preimage, Set.mem_Iic, not_le] at hgt_r
            exact not_le_of_gt hu.2 (csInf_le hS_comp.bddBelow
              ⟨⟨hu.1.le, hu.2.le.trans hsStar_mem.1.2⟩, hgt_r.le⟩)⟩
        exact (hT_closed.closure_subset_iff.mpr hsub hcl).2
      · by_contra hgt_r; push Not at hgt_r
        exact not_le_of_gt hlt_s (csInf_le hS_comp.bddBelow
          ⟨⟨hgt0.le, hlt_s.le.trans hsStar_mem.1.2⟩, hgt_r.le⟩)
  set g : ℝ → ℝ := fun s ↦ f (y s) (y (s - τ)) - a * y s - b * y (s - τ)
  have hg_cont : ContinuousOn g (Set.Icc t₀ sStar) := by
    have hy_on_shift : ContinuousOn (fun s ↦ y (s - τ)) (Set.Icc t₀ sStar) :=
      hy_cont_sStar.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmap : MapsTo (fun s ↦ (y s, y (s - τ))) (Set.Icc t₀ sStar)
        (Metric.closedBall (0, 0) r₁) := fun s hs ↦ by
      rw [Metric.mem_closedBall, ← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le (hy_le_r s hs.2) (hy_le_r (s - τ) (by linarith [hs.2]))).trans
        (min_le_right ε r₁)
    exact ((hf_cont.comp (hy_on_0.prodMk hy_on_shift) hmap).sub
      (continuousOn_const.mul hy_on_0)).sub (continuousOn_const.mul hy_on_shift)
  have hvoc := scalarDelay_variation_of_constants hτ hts.le hX_neg hX0 hX_cont hX_deriv
    hy_cont_sStar hg_cont fun s hs ↦ by
      convert hy_deriv s ⟨hs.1, by linarith [hs.2, hsStar_mem.1.2, ht.2]⟩ using 1
      dsimp [g, a, b]; ring
  have hg_int : IntervalIntegrable (fun s ↦ X (sStar - s) * g s) volume t₀ sStar :=
    ((hX_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun s (hs : s ∈ Set.Icc t₀ sStar) ↦ sub_nonneg.mpr hs.2).mul
      hg_cont).intervalIntegrable_of_Icc hts.le
  have hg_bound : ∀ s ∈ Set.Icc t₀ sStar, |g s| ≤ (γ / (2 * M)) * r := fun s hs ↦ by
    calc |g s| ≤ (γ / (4 * M)) * (|y s| + |y (s - τ)|) :=
          hf_rem (y s) (y (s - τ)) ((hy_le_r s hs.2).trans (min_le_right ε r₁))
            ((hy_le_r (s - τ) (by linarith [hs.2])).trans (min_le_right ε r₁))
      _ ≤ (γ / (4 * M)) * (r + r) :=
          mul_le_mul_of_nonneg_left (add_le_add (hy_le_r s hs.2)
            (hy_le_r (s - τ) (by linarith [hs.2]))) (by positivity)
      _ = (γ / (2 * M)) * r := by ring
  have hδ_bound : M * (1 + |b| * τ * Real.exp (γ * τ)) * (r / (2 * C₀)) ≤ r / 2 := by
    calc M * (1 + |b| * τ * Real.exp (γ * τ)) * (r / (2 * C₀))
        ≤ C₀ * (r / (2 * C₀)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)
      _ = r / 2 := by field_simp
  exact not_lt_of_ge hsStar_mem.2 (exit_time_abs_lt_of_variation_of_constants hτ hts hM hγ hr
    hX_neg hX_bound hy_init hδ_bound hg_int hg_bound hvoc)

/-- **Principle of Linearized Stability on Half-Open Horizons**: under the hypotheses of
`nonlinearScalarDelay_lyapunovStable_zero`, for every $\varepsilon > 0$ there exists $\delta > 0$
such that any solution $y$ continuous on $(-\infty, t_0] \cup (t_0, T)$ and satisfying
$y'(t) = f(y(t), y(t - \tau))$ on $(t_0, T)$ with $\sup_{s \le t_0} |y(s)| < \delta$ satisfies
$|y(t)| < \varepsilon$ for all $t \in [t_0, T)$. -/
theorem nonlinearScalarDelay_lyapunovStableOn {f : ℝ → ℝ → ℝ} {τ t₀ T : ℝ} (hτ : 0 ≤ τ)
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : f 0 0 = 0)
    (hroots : ∀ z : ℂ, hayesCharFun (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) τ z = 0 →
      z.re < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ, ContinuousOn y (Set.Iic t₀ ∪ Set.Ioo t₀ T) →
      (∀ t ∈ Set.Ioo t₀ T, HasDerivAt y (f (y t) (y (t - τ))) t) →
      (∀ s ≤ t₀, |y s| < δ) → ∀ t ∈ Set.Ico t₀ T, |y t| < ε := fun ε hε ↦ by
  obtain ⟨δ, hδ, hstab⟩ := nonlinearScalarDelay_lyapunovStable_uniform hτ hf_smooth hf0 hroots ε hε
  exact ⟨δ, hδ, hstab T⟩

/-- **Principle of Linearized Stability for Scalar Delay Differential Equations**:
suppose $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is $C^1$ near $(0, 0)$ with
$f(0, 0) = 0$, $\tau \ge 0$, and every root of the linearized characteristic quasipolynomial
$\Delta_{a,b,\tau}(z) = z - a - b e^{-\tau z}$ ($a = \partial_1 f(0, 0)$,
$b = \partial_2 f(0, 0)$) lies strictly in the open left half-plane $\mathrm{Re}(z) < 0$.
Then the zero equilibrium of $y'(t) = f(y(t), y(t - \tau))$ is Lyapunov stable: for every
$\varepsilon > 0$, there exists $\delta > 0$ such that any continuous solution $y : \mathbb{R} \to
\mathbb{R}$ on $(t_0, \infty)$ with $\sup_{s \le t_0} |y(s)| < \delta$ satisfies
$|y(t)| < \varepsilon$ for all $t \ge t_0$. -/
theorem nonlinearScalarDelay_lyapunovStable_zero {f : ℝ → ℝ → ℝ} {τ t₀ : ℝ} (hτ : 0 ≤ τ)
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : f 0 0 = 0)
    (hroots : ∀ z : ℂ, hayesCharFun (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) τ z = 0 →
      z.re < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ, Continuous y →
      (∀ t > t₀, HasDerivAt y (f (y t) (y (t - τ))) t) →
      (∀ s ≤ t₀, |y s| < δ) → ∀ t ≥ t₀, |y t| < ε := fun ε hε ↦ by
  obtain ⟨δ, hδ, hstab⟩ := nonlinearScalarDelay_lyapunovStable_uniform hτ hf_smooth hf0 hroots ε hε
  exact ⟨δ, hδ, fun y hy_cont hy_deriv hy_init t ht ↦
    hstab (t + 1) y hy_cont.continuousOn (fun s hs ↦ hy_deriv s hs.1) hy_init t
      ⟨ht, lt_add_one t⟩⟩

/-- Concrete delay-dependent fundamental solution witness at $(a, b, \tau) = (0, -1, 1)$
($x'(t) = -x(t - 1)$): every root of $z + e^{-z} = 0$ lies strictly in the open left
half-plane, so an exponentially decaying fundamental solution exists. -/
theorem exists_expDecay_scalarDelayFundamental_unit_zero_neg_one :
    ∃ (X : ℝ → ℝ) (M γ : ℝ), 0 < M ∧ 0 < γ ∧
      (∀ t < 0, X t = 0) ∧ X 0 = 1 ∧ ContinuousOn X (Set.Ici 0) ∧
      (∀ t : ℝ, 0 < t → t ≠ 1 → HasDerivAt X (0 * X t + (-1) * X (t - 1)) t) ∧
      ∀ t : ℝ, 0 ≤ t → |X t| ≤ M * Real.exp (-γ * t) :=
  exists_expDecay_scalarDelayFundamental zero_le_one fun z hz ↦
    re_neg_of_hayesUnitCharFun_zero_neg_one (by simpa [hayesCharFun_one] using hz)

/-- Concrete nonlinear stability witness for the unit-delay damped system
$y'(t) = -2 y(t) + y(t - 1)$ ($\tau = 1$): since $|1| + (-2) = -1 < 0$, the zero equilibrium
is Lyapunov stable. -/
theorem nonlinearScalarDelay_lyapunovStable_zero_unit_delay_damped (t₀ : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ, Continuous y →
      (∀ t > t₀, HasDerivAt y (-2 * y t + y (t - 1)) t) →
      (∀ s ≤ t₀, |y s| < δ) → ∀ t ≥ t₀, |y t| < ε := by
  refine nonlinearScalarDelay_lyapunovStable_zero (f := fun u v ↦ -2 * u + v) (t₀ := t₀)
    zero_le_one ?_ (by norm_num) ?_
  · have hlin : Function.uncurry (fun u v : ℝ ↦ -2 * u + v) =
        fun p : ℝ × ℝ ↦ -2 * p.1 + p.2 := rfl
    rw [hlin]
    exact ((contDiff_const.mul contDiff_fst).add contDiff_snd).contDiffAt
  · intro z hz
    have ha : deriv (fun u : ℝ ↦ -2 * u + (0 : ℝ)) 0 = -2 := by
      have hd : HasDerivAt (fun u : ℝ ↦ -2 * u + (0 : ℝ)) (-2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).add_const (0 : ℝ)
      exact hd.deriv
    have hb : deriv (fun v : ℝ ↦ -2 * (0 : ℝ) + v) 0 = 1 := by
      have hd : HasDerivAt (fun v : ℝ ↦ -2 * (0 : ℝ) + v) (1 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (-2 * (0 : ℝ))
      exact hd.deriv
    rw [ha, hb] at hz
    exact re_neg_of_hayesCharFun_eq_zero_of_abs_add_neg (by norm_num) zero_lt_one hz

/-- Hopf-boundary sharpness witness at $(a, b, \tau) = (0, -\pi/2, 1)$: $z = i \pi / 2$ is a
purely imaginary characteristic root of $\Delta_{0, -\pi/2, 1}(z) = 0$ with $\mathrm{Re}(z) = 0$,
so the open left half-plane root condition fails. -/
theorem not_forall_re_neg_hayesCharFun_unit_zero_neg_pi_div_two :
    hayesCharFun 0 (-Real.pi / 2) 1 (Complex.I * (Real.pi / 2 : ℝ)) = 0 ∧
      ¬ ∀ z : ℂ, hayesCharFun 0 (-Real.pi / 2) 1 z = 0 → z.re < 0 := by
  simpa [hayesCharFun_one] using hayesUnitCharFun_zero_neg_pi_div_two_root

end NonlinearLyapunovStability

end ODE
