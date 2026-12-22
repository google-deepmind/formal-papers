module

public import PaperLib.Analysis.ODE.Hill.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# High-Frequency Asymptotics and Spectral Separation for Hill's Equation

This module develops high-frequency asymptotic formulas and spectral separation bounds for
the real Hill equation $-y'' + q(x) y = \lambda y$ on $[0, 1]$ with real integrable potential
$q \in L^1([0, 1])$.

## Main declarations

* `ODE.hillHalfMode`: half-integer Fourier modes $e^{i \pi N x}$ ($N \in \mathbb{Z}$) on $[0, 1]$,
  recovering periodic modes for even $N$ and antiperiodic modes for odd $N$.
* `ODE.norm_hillTheta_le_two`, `ODE.norm_mul_hillPhi_le_two`: uniform high-frequency bounds on
  canonical fundamental solutions $\theta(x; s^2)$ and $s \varphi(x; s^2)$.
* `ODE.tendsto_mul_hillTheta_sub_cos_atTop`, `ODE.tendsto_mul_hillPhi_sub_sin_atTop`,
  `ODE.tendsto_mul_hillPhiDeriv_sub_cos_atTop`: first-order high-frequency asymptotics of the
  canonical fundamental solutions at $x = 1$.
* `ODE.tendsto_hillDiscriminant_asymptotic`, `ODE.hillDiscriminant_asymptotic_mean_zero`:
  second-order high-frequency asymptotic expansion of the Hill discriminant
  $\Delta(q, s^2)$ as $s \to +\infty$.
* `ODE.tendsto_hillDirichletEig_sub_atTop`, `ODE.tendsto_hillPeriodicEig_odd_sub_atTop`,
  `ODE.tendsto_hillPeriodicEig_even_sub_atTop`, `ODE.tendsto_hillAntiperiodicEig_even_sub_atTop`,
  `ODE.tendsto_hillAntiperiodicEig_odd_sub_atTop`, `ODE.tendsto_hillGapLength_atTop`:
  eigenvalue asymptotics $D_k = (k+1)^2 \pi^2 + \int_0^1 q + o(1)$, paired periodic and
  antiperiodic eigenvalue asymptotics, and vanishing instability gap lengths $g_n(q) \to 0$.
* `ODE.abs_mul_sub_ge_sub_one`, `ODE.abs_sub_shift_sq_pi_ge`,
  `ODE.abs_mul_sub_lt_abs_sub_shift_sq_pi`: non-resonant spectral separation lower bounds.

## References

* Alp Arslan Kıraç, *Some inverse problems associated with Hill operator*, arXiv:1504.06547
  (2015) (source licensed under CC-PDDC).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Interval Real Topology

namespace ODE

/-! ### 1. Half-Integer Fourier Modes and Riemann–Lebesgue Helpers -/

section HalfModes

/-- Normalized half-integer Fourier mode `e^{i π N x}` on `[0, 1]` for `N : ℤ`.
For even `N = 2 * k`, this agrees with the periodic mode `fourier k (x : AddCircle 1)`. -/
@[expose] noncomputable def hillHalfMode (N : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (N : ℂ) * x)

/-- Definitional unfolding of `ODE.hillHalfMode`. -/
theorem hillHalfMode_def (N : ℤ) (x : ℝ) :
    hillHalfMode N x = Complex.exp (Complex.I * Real.pi * (N : ℂ) * x) := rfl

@[simp]
theorem hillHalfMode_zero (x : ℝ) : hillHalfMode 0 x = 1 := by
  simp [hillHalfMode_def]

@[simp]
theorem hillHalfMode_neg (N : ℤ) (x : ℝ) :
    hillHalfMode (-N) x = star (hillHalfMode N x) := by
  rw [hillHalfMode_def, hillHalfMode_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring

@[simp]
theorem norm_hillHalfMode (N : ℤ) (x : ℝ) : ‖hillHalfMode N x‖ = 1 := by
  rw [hillHalfMode_def, Complex.norm_exp]
  have hre : (Complex.I * (Real.pi : ℂ) * (N : ℂ) * (x : ℂ)).re = 0 := by
    norm_cast; simp
  rw [hre, Real.exp_zero]

@[simp]
theorem hillHalfMode_eval_zero (N : ℤ) : hillHalfMode N 0 = 1 := by
  simp [hillHalfMode_def]

@[simp]
theorem hillHalfMode_one (N : ℤ) : hillHalfMode N 1 = (-1 : ℂ) ^ N := by
  rw [hillHalfMode_def, Complex.ofReal_one, mul_one,
    show Complex.I * (Real.pi : ℂ) * (N : ℂ) = (N : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

theorem hillHalfMode_add (M N : ℤ) (x : ℝ) :
    hillHalfMode (M + N) x = hillHalfMode M x * hillHalfMode N x := by
  simp only [hillHalfMode_def, ← Complex.exp_add, Int.cast_add]
  congr 1; ring

theorem hillHalfMode_sub (M N : ℤ) (x : ℝ) :
    hillHalfMode (M - N) x = hillHalfMode M x * hillHalfMode (-N) x := by
  simpa [sub_eq_add_neg] using hillHalfMode_add M (-N) x

@[simp]
theorem hillHalfMode_two_mul_eq_fourier (k : ℤ) (x : ℝ) :
    hillHalfMode (2 * k) x = AddCircle.fourier k (x : AddCircle (1 : ℝ)) := by
  rw [hillHalfMode_def, AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

end HalfModes

section RiemannLebesgueAndTriangle

private lemma intervalIntegrable_ofReal {q : ℝ → ℝ} {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) :
    IntervalIntegrable (fun x ↦ (q x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩

private lemma tendsto_cocompact_comp_continuous {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {l : Filter ι} {φ : X → Y} (hφ : Continuous φ) {f : ι → X}
    (hf : Tendsto (φ ∘ f) l (cocompact Y)) : Tendsto f l (cocompact X) := by
  rw [hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  filter_upwards [(hasBasis_cocompact.tendsto_right_iff.1 hf) (φ '' K) (hK.image hφ)] with i hi
  exact fun hmem ↦ hi ⟨f i, hmem, rfl⟩

private lemma tendsto_intervalIntegral_mul_cexp_cocompact {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} :
    Tendsto (fun s : ℝ ↦ ∫ t in a..b, f t * Complex.exp (Complex.I * s * t))
      (cocompact ℝ) (𝓝 0) := by
  let g : ℝ → ℂ := (Ioc a b).indicator f
  have hscale : Tendsto (fun s : ℝ ↦ -s / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    refine tendsto_cocompact_comp_continuous (continuous_const.mul continuous_id :
      Continuous fun w : ℝ ↦ (-2 * Real.pi) * w) ?_
    refine (tendsto_id : Tendsto id (cocompact ℝ) (cocompact ℝ)).congr fun s ↦ ?_
    dsimp [Function.comp_apply]; field_simp
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hscale).congr fun s ↦ ?_
  rw [Function.comp_apply, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioc a b
  · simp only [g, indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [mul_comm (Complex.exp _) (f t)]; congr 2; push_cast; field_simp
  · simp [g, indicator_of_notMem ht]

private lemma tendsto_integral_Icc_real_mul_cexp_atTop {q : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (Complex.I * (c * s) * t))
      atTop (𝓝 0) := by
  have hscale : Tendsto (fun s : ℝ ↦ c * s) atTop (cocompact ℝ) := by
    refine tendsto_cocompact_comp_continuous (continuous_const.mul continuous_id :
      Continuous fun w : ℝ ↦ c⁻¹ * w) ?_
    exact (tendsto_id.mono_right atTop_le_cocompact).congr fun s ↦ by
      dsimp [Function.comp_apply]; field_simp
  exact ((tendsto_intervalIntegral_mul_cexp_cocompact (f := fun t ↦ (q t : ℂ)) zero_le_one).comp
    hscale).congr fun s ↦ by simp [Function.comp_apply, Complex.ofReal_mul]

private lemma tendsto_re_im_of_cexp {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {φ : ℝ → ℝ → ℝ} (hφ_c : ∀ s, Continuous fun t ↦ φ s t)
    (hcexp : Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1,
      (q t : ℂ) * Complex.exp (↑(φ s t) * Complex.I)) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.cos (φ s t)) atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.sin (φ s t)) atTop (𝓝 0) := by
  have hint : ∀ s, IntervalIntegrable
      (fun t ↦ (q t : ℂ) * Complex.exp (↑(φ s t) * Complex.I)) volume 0 1 := fun s ↦
    (intervalIntegrable_ofReal hq).mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hcongr (L : ℂ →L[ℝ] ℝ) (f : ℝ → ℝ → ℝ)
      (hf : ∀ s t, L ((q t : ℂ) * Complex.exp (↑(φ s t) * Complex.I)) = q t * f s t) :
      Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, q t * f s t) atTop (𝓝 0) := by
    have hL := (L.continuous.tendsto 0).comp hcexp
    rw [map_zero] at hL
    refine hL.congr fun s ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← L.intervalIntegral_comp_comm (hint s)]
    exact intervalIntegral.integral_congr fun t _ ↦ hf s t
  refine ⟨hcongr Complex.reCLM (fun s t ↦ Real.cos (φ s t)) fun s t ↦ ?_,
    hcongr Complex.imCLM (fun s t ↦ Real.sin (φ s t)) fun s t ↦ ?_⟩
  · rw [Complex.exp_mul_I]
    simp [Complex.reCLM_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  · rw [Complex.exp_mul_I]
    simp [Complex.imCLM_apply, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma tendsto_integral_Icc_real_mul_cos_sin_sub_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.cos (s * (1 - 2 * t))) atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.sin (s * (1 - 2 * t))) atTop (𝓝 0) := by
  have h2 := tendsto_integral_Icc_real_mul_cexp_atTop (q := q) (by norm_num : (-2 : ℝ) ≠ 0)
  have hcexp : Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1,
      (q t : ℂ) * Complex.exp (↑(s * (1 - 2 * t)) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun s ↦ ?_) (by simpa only [norm_zero] using h2.norm)
    have heq : (∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (↑(s * (1 - 2 * t)) * Complex.I)) =
        Complex.exp (↑s * Complex.I) *
          ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (Complex.I * ((-2 : ℝ) * s) * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have hre : ((s : ℂ) * Complex.I).re = 0 := by simp
    rw [heq, norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
  exact tendsto_re_im_of_cexp hq (fun s ↦ by fun_prop) hcexp

private lemma tendsto_integral_Icc_real_mul_cos_sub_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.cos (s * (1 - 2 * t))) atTop (𝓝 0) :=
  (tendsto_integral_Icc_real_mul_cos_sin_sub_atTop hq).1

private lemma tendsto_integral_Icc_real_mul_sin_sub_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.sin (s * (1 - 2 * t))) atTop (𝓝 0) :=
  (tendsto_integral_Icc_real_mul_cos_sin_sub_atTop hq).2

private lemma integrable_triangle_phase {F : ℝ × ℝ → ℂ} (hFi : Integrable F volume) (s : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ F p * Complex.exp (Complex.I * s * (1 - 2 * p.1 + 2 * p.2)))
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  have heq : (fun p : ℝ × ℝ ↦ F p * Complex.exp (Complex.I * s * (1 - 2 * p.1 + 2 * p.2))) =
      fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * s * (1 - 2 * p.1 + 2 * p.2)) * F p := by
    ext p; ring
  rw [heq]
  refine hFi.bdd_mul (c := 1) ?_ (.of_forall fun p ↦ ?_)
  · exact (Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).aestronglyMeasurable
  · have hre : (Complex.I * (s : ℂ) * (1 - 2 * p.1 + 2 * p.2)).re = 0 := by norm_cast; simp
    rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integral_triangle_phase_eq {q : ℝ → ℝ} (s : ℝ) :
    let S : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1 ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
    let F : ℝ × ℝ → ℂ := S.indicator fun p ↦ ((q p.1 * q p.2 : ℝ) : ℂ)
    let G : ℝ × ℝ → ℂ := fun p ↦ F p * Complex.exp (Complex.I * s * (1 - 2 * p.1 + 2 * p.2))
    (∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ u : ℝ, G (t, u)) = ∫ u in (0 : ℝ)..t,
        ((q t * q u : ℝ) : ℂ) * Complex.exp (Complex.I * s * (1 - 2 * t + 2 * u))) ∧
    (∀ t ∉ Ioc (0 : ℝ) 1, (∫ u : ℝ, G (t, u)) = 0) := by
  intro S F G
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [intervalIntegral.integral_of_le ht.1.le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc 0 t)
      fun u hu ↦ ?_).symm.trans (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_)
    · have hmem : (t, u) ∉ S := fun h ↦ hu ⟨h.1.2.1, h.2⟩
      simp [G, F, indicator_of_notMem hmem]
    · have hmem : (t, u) ∈ S := ⟨⟨ht, hu.1, hu.2.trans ht.2⟩, hu.2⟩
      simp [G, F, indicator_of_mem hmem]
  · have h0 : (fun u ↦ G (t, u)) = 0 := by
      ext u
      have hmem : (t, u) ∉ S := fun h ↦ ht h.1.1
      simp [G, F, indicator_of_notMem hmem]
    simp [h0]

private lemma tendsto_integral_triangle_mul_cos_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1,
      ∫ u in (0 : ℝ)..t, q t * q u * Real.cos (s * (1 - 2 * t + 2 * u))) atTop (𝓝 0) := by
  let S : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1 ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_le measurable_snd measurable_fst)
  let F : ℝ × ℝ → ℂ := S.indicator fun p ↦ ((q p.1 * q p.2 : ℝ) : ℂ)
  have hqIoc : IntegrableOn q (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hq
  have hFi : Integrable F volume := by
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ q p.1 * q p.2) (Ioc 0 1 ×ˢ Ioc 0 1) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hqIoc.mul_prod hqIoc
    exact (integrable_indicator_iff hSm).2
      (Complex.ofRealCLM.integrable_comp (hprod.mono_set inter_subset_left))
  let Fpi : (Fin 2 → ℝ) → ℂ := fun x ↦ F (MeasurableEquiv.finTwoArrow x)
  let D : StrongDual ℝ (Fin 2 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let w : ℝ → StrongDual ℝ (Fin 2 → ℝ) := fun s ↦ (s / Real.pi) • D
  have hw : Tendsto w atTop (cocompact (StrongDual ℝ (Fin 2 → ℝ))) := by
    refine tendsto_cocompact_comp_continuous
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)).continuous ?_
    exact ((tendsto_id.atTop_div_const Real.pi_pos).mono_right atTop_le_cocompact).congr
      fun s ↦ by simp [w, D]
  have hrl := (tendsto_integral_exp_smul_cocompact Fpi (volume : Measure (Fin 2 → ℝ))).comp hw
  have hnorm : Tendsto (fun s : ℝ ↦
      ‖∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t,
        ((q t * q u : ℝ) : ℂ) * Complex.exp (Complex.I * s * (1 - 2 * t + 2 * u))‖)
      atTop (𝓝 0) := by
    refine ((continuous_norm.tendsto 0).comp hrl).congr (fun s ↦ ?_) |>.mono_right (by simp)
    dsimp only [Function.comp_apply]
    have hmul : ‖Complex.exp (Complex.I * s) *
        ∫ x : Fin 2 → ℝ, Real.fourierChar (-(w s x)) • Fpi x‖ =
        ‖∫ x : Fin 2 → ℝ, Real.fourierChar (-(w s x)) • Fpi x‖ := by
      have hre : (Complex.I * (s : ℂ)).re = 0 := by simp
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
    rw [← hmul, ← integral_const_mul]; congr 1
    let G : ℝ × ℝ → ℂ := fun p ↦ F p * Complex.exp (Complex.I * s * (1 - 2 * p.1 + 2 * p.2))
    have heq_pi : (fun x : Fin 2 → ℝ ↦
        Complex.exp (Complex.I * s) * (Real.fourierChar (-(w s x)) • Fpi x)) =
        fun x ↦ G (MeasurableEquiv.finTwoArrow x) := by
      ext x
      simp only [G, Fpi, MeasurableEquiv.finTwoArrow_apply, Circle.smul_def, Real.fourierChar_apply,
        smul_eq_mul, w, D, smul_apply, sub_apply, ContinuousLinearMap.proj_apply]
      rw [← mul_assoc, ← Complex.exp_add, mul_comm _ (F (x 0, x 1))]
      congr 2; push_cast; field_simp; ring
    obtain ⟨h_in, h_out⟩ := integral_triangle_phase_eq (q := q) s
    rw [heq_pi, (volume_preserving_finTwoArrow ℝ).integral_comp' G, Measure.volume_eq_prod,
      MeasureTheory.integral_prod G (integrable_triangle_phase hFi s),
      intervalIntegral.integral_of_le zero_le_one]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc 0 1)
      h_out).symm.trans (setIntegral_congr_fun measurableSet_Ioc h_in)
  have hre := (Complex.continuous_re.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 hnorm)
  refine hre.congr (fun s ↦ ?_) |>.mono_right (by simp)
  dsimp only [Function.comp_apply]
  have houter : IntervalIntegrable (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t,
      ((q t * q u : ℝ) : ℂ) * Complex.exp (Complex.I * s * (1 - 2 * t + 2 * u))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((integrable_triangle_phase hFi s).integral_prod_left.integrableOn.congr_fun
        (integral_triangle_phase_eq (q := q) s).1 measurableSet_Ioc)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm houter]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hinner : IntervalIntegrable (fun u : ℝ ↦
      ((q t * q u : ℝ) : ℂ) * Complex.exp (Complex.I * s * (1 - 2 * t + 2 * u))) volume 0 t := by
    have hqu : IntervalIntegrable (fun u ↦ ((q t * q u : ℝ) : ℂ)) volume 0 t := by
      simpa [Complex.ofReal_mul] using (intervalIntegrable_ofReal (hq.mono_set
        (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)))).const_mul
        (q t : ℂ)
    exact hqu.mul_continuousOn (by fun_prop)
  rw [← Complex.reCLM.intervalIntegral_comp_comm hinner]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have harg : (Complex.I * (s : ℂ) * (1 - 2 * t + 2 * u)) =
      ((s * (1 - 2 * t + 2 * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one]
  ring

private lemma integral_triangle_mul_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t, q t * q u) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, q t) ^ 2 := by
  let P : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, q u
  have hP_ac : AbsolutelyContinuousOnInterval P 0 1 :=
    hq.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hP_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt P (q t) t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hq] with t ht hmem
    exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
  have hP2_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ P x * P x) (2 * (P t * q t)) t := by
    filter_upwards [hP_deriv] with t ht hmem
    exact ((ht hmem).mul (ht hmem)).congr_deriv (by ring)
  have hftc := (hP_ac.mul hP_ac).integral_eq_sub_of_ae_hasDerivAt hP2_deriv
  have hP0 : P 0 = 0 := intervalIntegral.integral_same
  simp only [Pi.mul_apply, hP0, ← sq] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  have hcongr : (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t, q t * q u) =
      ∫ t in (0 : ℝ)..1, P t * q t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, mul_comm]
  rw [hcongr]
  linarith

end RiemannLebesgueAndTriangle

/-! ### 2. High-Frequency Fundamental Solution and Discriminant Asymptotics -/

section FundamentalSolutionAsymptotics

private lemma hillVoc_sup_bound {q y y' : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {s : ℝ} (hs : 0 < s) (hs_ge : 2 * ∫ t in (0 : ℝ)..1, |q t| ≤ s)
    (h : IsRealHillSolOn q (s ^ 2) y y' 0 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, |y t| ≤ 2 * (|y 0| + |y' 0| / s) := by
  let Q₁ : ℝ := ∫ u in (0 : ℝ)..1, |q u|
  let C₀ : ℝ := |y 0| + |y' 0| / s
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) h.continuousOn.abs
  let M : ℝ := |y t₀|
  have hM_ge : ∀ t ∈ Icc (0 : ℝ) 1, |y t| ≤ M := fun t ht ↦ hmax ht
  have hvoc := h.eq_voc_trig hs.ne' hq ht₀
  simp only [sub_zero] at hvoc
  have hi : IntervalIntegrable (fun u ↦ Real.sin (s * (t₀ - u)) * q u * y u) volume 0 t₀ :=
    ((hq.mono_set (by rw [uIcc_of_le ht₀.1, uIcc_of_le zero_le_one]
                      exact Icc_subset_Icc_right ht₀.2)).mul_continuousOn
      (h.continuousOn.mono (by rw [uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2))
      |>.continuousOn_mul (Continuous.continuousOn (f := fun u ↦ Real.sin (s * (t₀ - u)))
        (by fun_prop))).congr fun u _ ↦ by ring
  have hi_bd : IntervalIntegrable (fun u ↦ |q u| * M) volume 0 t₀ :=
    (hq.abs.mono_set (by rw [uIcc_of_le ht₀.1, uIcc_of_le zero_le_one]
                         exact Icc_subset_Icc_right ht₀.2)).mul_const M
  have hint_le : |∫ u in (0 : ℝ)..t₀, Real.sin (s * (t₀ - u)) * q u * y u| ≤ Q₁ * M := by
    calc |∫ u in (0 : ℝ)..t₀, Real.sin (s * (t₀ - u)) * q u * y u|
        ≤ ∫ u in (0 : ℝ)..t₀, |Real.sin (s * (t₀ - u)) * q u * y u| :=
          intervalIntegral.abs_integral_le_integral_abs ht₀.1
      _ ≤ ∫ u in (0 : ℝ)..t₀, |q u| * M := by
          refine intervalIntegral.integral_mono_on ht₀.1 hi.abs hi_bd fun u hu ↦ ?_
          rw [abs_mul, abs_mul]
          calc |Real.sin (s * (t₀ - u))| * |q u| * |y u| ≤ 1 * |q u| * M := by
                  gcongr; exacts [Real.abs_sin_le_one _, hM_ge u ⟨hu.1, hu.2.trans ht₀.2⟩]
            _ = |q u| * M := by ring
      _ = (∫ u in (0 : ℝ)..t₀, |q u|) * M := intervalIntegral.integral_mul_const _ _
      _ ≤ Q₁ * M := by
          gcongr; exact intervalIntegral.integral_mono_interval le_rfl ht₀.1 ht₀.2
            (Eventually.of_forall fun _ ↦ abs_nonneg _) hq.abs
  have hM_le : M ≤ C₀ + (Q₁ / s) * M := by
    have htri : M ≤ |y 0 * Real.cos (s * t₀)| + |(y' 0 / s) * Real.sin (s * t₀)| +
        |(∫ u in (0 : ℝ)..t₀, Real.sin (s * (t₀ - u)) * q u * y u) / s| := by
      rw [show M = |y t₀| from rfl, hvoc]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h1 : |y 0 * Real.cos (s * t₀)| ≤ |y 0| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |(y' 0 / s) * Real.sin (s * t₀)| ≤ |y' 0| / s := by
      rw [abs_mul, abs_div, abs_of_pos hs]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hs.le) (Real.abs_sin_le_one _)
    have h3 : |(∫ u in (0 : ℝ)..t₀, Real.sin (s * (t₀ - u)) * q u * y u) / s| ≤ (Q₁ / s) * M := by
      rw [abs_div, abs_of_pos hs]
      exact (div_le_div_of_nonneg_right hint_le hs.le).trans (le_of_eq (by ring))
    dsimp only [C₀]; linarith
  have hqs : Q₁ / s ≤ 1 / 2 := (div_le_iff₀ hs).2 (by linarith)
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hM2 : M ≤ 2 * C₀ := by nlinarith
  exact fun t ht ↦ (hM_ge t ht).trans hM2

/-- Uniform high-frequency bound `|hillTheta q (s ^ 2) t| ≤ 2` on `[0, 1]` when
`2 * ∫₀¹ |q| ≤ s` and `0 < s`. -/
theorem norm_hillTheta_le_two {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) {s : ℝ}
    (hs : 0 < s) (hs_ge : 2 * ∫ t in (0 : ℝ)..1, |q t| ≤ s) :
    ∀ t ∈ Icc (0 : ℝ) 1, |hillTheta q (s ^ 2) t| ≤ 2 := fun t ht ↦ by
  simpa [hillTheta_zero, hillThetaDeriv_zero] using
    hillVoc_sup_bound hq hs hs_ge (isRealHillSolOn_hillTheta hq (s ^ 2)) t ht

/-- Uniform high-frequency bound `|s * hillPhi q (s ^ 2) t| ≤ 2` on `[0, 1]` when
`2 * ∫₀¹ |q| ≤ s` and `0 < s`. -/
theorem norm_mul_hillPhi_le_two {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) {s : ℝ}
    (hs : 0 < s) (hs_ge : 2 * ∫ t in (0 : ℝ)..1, |q t| ≤ s) :
    ∀ t ∈ Icc (0 : ℝ) 1, |s * hillPhi q (s ^ 2) t| ≤ 2 := fun t ht ↦ by
  simpa [hillPhi_zero, hillPhiDeriv_zero, abs_of_pos hs, div_self hs.ne'] using
    hillVoc_sup_bound hq hs hs_ge ((isRealHillSolOn_hillPhi hq (s ^ 2)).const_mul s) t ht

private lemma voc_operator_bound {q f : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (hf : ContinuousOn f (Icc 0 1)) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ B)
    {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ker : ℝ → ℝ → ℝ)
    (hker_c : Continuous fun u ↦ ker t u) (hker_le : ∀ u, |ker t u| ≤ 1) :
    |(∫ u in (0 : ℝ)..t, ker t u * q u * f u) / s| ≤
      ((∫ u in (0 : ℝ)..1, |q u|) / s) * B := by
  have hi : IntervalIntegrable (fun u ↦ ker t u * q u * f u) volume 0 t :=
    ((hq.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
                      exact Icc_subset_Icc_right ht.2)).mul_continuousOn
      (hf.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
      |>.continuousOn_mul hker_c.continuousOn).congr fun u _ ↦ by ring
  have hi_bd : IntervalIntegrable (fun u ↦ |q u| * B) volume 0 t :=
    (hq.abs.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
                         exact Icc_subset_Icc_right ht.2)).mul_const B
  rw [abs_div, abs_of_pos hs]
  calc |∫ u in (0 : ℝ)..t, ker t u * q u * f u| / s
      ≤ (∫ u in (0 : ℝ)..t, |ker t u * q u * f u|) / s :=
        div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs ht.1) hs.le
    _ ≤ (∫ u in (0 : ℝ)..t, |q u| * B) / s := by
        refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on ht.1 hi.abs hi_bd
          fun u hu ↦ ?_) hs.le
        rw [abs_mul, abs_mul]
        calc |ker t u| * |q u| * |f u| ≤ 1 * |q u| * B := by
                gcongr; exacts [hker_le u, hB u ⟨hu.1, hu.2.trans ht.2⟩]
          _ = |q u| * B := by ring
    _ = ((∫ u in (0 : ℝ)..t, |q u|) / s) * B := by
        rw [intervalIntegral.integral_mul_const]; ring
    _ ≤ ((∫ u in (0 : ℝ)..1, |q u|) / s) * B := by
        have hB_nn : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0 (left_mem_Icc.mpr zero_le_one))
        gcongr; exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hq.abs

private lemma continuousOn_sin_voc {q f : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (hf : ContinuousOn f (Icc 0 1)) (s : ℝ) :
    ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * f u) (Icc 0 1) := by
  have hi_c : IntervalIntegrable (fun u ↦ Real.cos (s * u) * q u * f u) volume 0 1 :=
    ((hq.mul_continuousOn (by simpa using hf)).continuousOn_mul
      (Continuous.continuousOn (f := fun u ↦ Real.cos (s * u)) (by fun_prop))).congr
      fun u _ ↦ by ring
  have hi_s : IntervalIntegrable (fun u ↦ Real.sin (s * u) * q u * f u) volume 0 1 :=
    ((hq.mul_continuousOn (by simpa using hf)).continuousOn_mul
      (Continuous.continuousOn (f := fun u ↦ Real.sin (s * u)) (by fun_prop))).congr
      fun u _ ↦ by ring
  have hc_prim : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, Real.cos (s * u) * q u * f u)
      (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one (α := ℝ))] using
      (hi_c.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hs_prim : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, Real.sin (s * u) * q u * f u)
      (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one (α := ℝ))] using
      (hi_s.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  refine (((by fun_prop : Continuous fun t ↦ Real.sin (s * t)).continuousOn.mul hc_prim).sub
    ((by fun_prop : Continuous fun t ↦ Real.cos (s * t)).continuousOn.mul hs_prim)).congr
    fun t ht ↦ ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hi_c.mono_set hsub).const_mul _)
      ((hi_s.mono_set hsub).const_mul _)]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [show s * (t - u) = s * t - s * u by ring, Real.sin_sub]; ring

private lemma hillVoc_first_order_error {q y y' f₀ : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {s : ℝ} (hs : 0 < s)
    (hs_ge : 2 * ∫ t in (0 : ℝ)..1, |q t| ≤ s) (h : IsRealHillSolOn q (s ^ 2) y y' 0 1)
    (hf₀ : ∀ t, f₀ t = y 0 * Real.cos (s * t) + (y' 0 / s) * Real.sin (s * t))
    (hB : |y 0| + |y' 0| / s ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |y t - f₀ t| ≤ 2 * ((∫ u in (0 : ℝ)..1, |q u|) / s) := by
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1, |y u| ≤ 2 := fun u hu ↦
    (hillVoc_sup_bound hq hs hs_ge h u hu).trans (by linarith)
  have hvoc := h.eq_voc_trig hs.ne' hq ht
  simp only [sub_zero] at hvoc
  rw [hf₀ t, show y t - (y 0 * Real.cos (s * t) + y' 0 / s * Real.sin (s * t)) =
    (∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * y u) / s by linarith]
  linarith [voc_operator_bound hq h.continuousOn hbd hs ht
    (fun t u ↦ Real.sin (s * (t - u))) (by fun_prop) (fun u ↦ Real.abs_sin_le_one _)]

private lemma hillVoc_second_order_error {q y y' f₀ : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {s : ℝ} (hs : 0 < s)
    (hs_ge : 2 * ∫ t in (0 : ℝ)..1, |q t| ≤ s) (h : IsRealHillSolOn q (s ^ 2) y y' 0 1)
    (hf₀ : ∀ t, f₀ t = y 0 * Real.cos (s * t) + (y' 0 / s) * Real.sin (s * t))
    (hB : |y 0| + |y' 0| / s ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |y t - f₀ t - (∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * f₀ u) / s| ≤
      2 * ((∫ u in (0 : ℝ)..1, |q u|) / s) ^ 2 := by
  have hvoc := h.eq_voc_trig hs.ne' hq ht
  simp only [sub_zero] at hvoc
  have hf₀_c : Continuous f₀ := by
    have : f₀ = fun t ↦ y 0 * Real.cos (s * t) + (y' 0 / s) * Real.sin (s * t) := funext hf₀
    rw [this]; fun_prop
  have hi_ker : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      IntervalIntegrable (fun u ↦ Real.sin (s * (t - u)) * q u * g u) volume 0 t := fun g hg ↦
    ((hq.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
                      exact Icc_subset_Icc_right ht.2)).mul_continuousOn
      (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)) |>.continuousOn_mul
      (Continuous.continuousOn (f := fun u ↦ Real.sin (s * (t - u))) (by fun_prop))).congr
      fun u _ ↦ by ring
  have hdiff_int : (∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * y u) -
      (∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * f₀ u) =
      ∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * (y u - f₀ u) := by
    rw [← intervalIntegral.integral_sub (hi_ker y h.continuousOn) (hi_ker f₀ hf₀_c.continuousOn)]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [show y t - f₀ t - (∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * f₀ u) / s =
      (∫ u in (0 : ℝ)..t, Real.sin (s * (t - u)) * q u * (y u - f₀ u)) / s by
      rw [← hdiff_int, hf₀ t]; linear_combination hvoc]
  have hbd := voc_operator_bound hq (h.continuousOn.sub hf₀_c.continuousOn)
    (fun u hu ↦ hillVoc_first_order_error hq hs hs_ge h hf₀ hB hu) hs ht
    (fun t u ↦ Real.sin (s * (t - u))) (by fun_prop) (fun u ↦ Real.abs_sin_le_one _)
  dsimp only [Pi.sub_apply] at hbd
  linarith [show ((∫ u in (0 : ℝ)..1, |q u|) / s) * (2 * ((∫ u in (0 : ℝ)..1, |q u|) / s)) =
    2 * ((∫ u in (0 : ℝ)..1, |q u|) / s) ^ 2 by ring]

private lemma tendsto_first_order_remainder {q : ℝ → ℝ} {y y' f₀ : ℝ → ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1)
    (hy : ∀ᶠ s in atTop, IsRealHillSolOn q (s ^ 2) (y s) (y' s) 0 1)
    (hf₀ : ∀ s t, f₀ s t = y s 0 * Real.cos (s * t) + (y' s 0 / s) * Real.sin (s * t))
    (hB : ∀ᶠ s in atTop, |y s 0| + |y' s 0| / s ≤ 1)
    (ker : ℝ → ℝ → ℝ) (hker_c : ∀ s, Continuous fun u ↦ ker s u)
    (hker_le : ∀ s u, |ker s u| ≤ 1) :
    Tendsto (fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, ker s u * q u * (y s u - f₀ s u)) atTop (𝓝 0) := by
  let Q₁ : ℝ := ∫ u in (0 : ℝ)..1, |q u|
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun s : ℝ ↦ 2 * Q₁ ^ 2 / s) atTop (𝓝 0))
  filter_upwards [hy, hB, eventually_gt_atTop (max 0 (2 * Q₁))] with s hys hBs hs_gt
  have hs : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs_gt
  have hs_ge : 2 * Q₁ ≤ s := (le_max_right 0 (2 * Q₁)).trans hs_gt.le
  have hf₀_c : Continuous (f₀ s) := by
    have : f₀ s = fun t ↦ y s 0 * Real.cos (s * t) + (y' s 0 / s) * Real.sin (s * t) :=
      funext (hf₀ s)
    rw [this]; fun_prop
  have hbd := voc_operator_bound hq (hys.continuousOn.sub hf₀_c.continuousOn)
    (fun u hu ↦ hillVoc_first_order_error hq hs hs_ge hys (hf₀ s) hBs hu)
    hs (right_mem_Icc.mpr zero_le_one) (fun _ u ↦ ker s u) (hker_c s) (hker_le s)
  rw [abs_div, abs_of_pos hs] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd hs.le
  rw [mul_div_cancel₀ _ hs.ne'] at hmul; rw [Real.norm_eq_abs]
  calc |∫ u in (0 : ℝ)..1, ker s u * q u * (y s u - f₀ s u)|
      ≤ s * ((Q₁ / s) * (2 * (Q₁ / s))) := hmul
    _ = 2 * Q₁ ^ 2 / s := by field_simp

private lemma tendsto_ker_q_sol_split {q : ℝ → ℝ} {y y' f₀ : ℝ → ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1)
    (hy : ∀ᶠ s in atTop, IsRealHillSolOn q (s ^ 2) (y s) (y' s) 0 1)
    (hf₀ : ∀ s t, f₀ s t = y s 0 * Real.cos (s * t) + (y' s 0 / s) * Real.sin (s * t))
    (hB : ∀ᶠ s in atTop, |y s 0| + |y' s 0| / s ≤ 1)
    (ker : ℝ → ℝ → ℝ) (hker_c : ∀ s, Continuous fun u ↦ ker s u)
    (hker_le : ∀ s u, |ker s u| ≤ 1)
    (main lhs corr : ℝ → ℝ) (hmain_rl : Tendsto main atTop (𝓝 0))
    (hlhs : ∀ᶠ s in atTop, lhs s = ∫ u in (0 : ℝ)..1, ker s u * q u * y s u)
    (htrig : ∀ᶠ s in atTop,
      (∫ u in (0 : ℝ)..1, ker s u * q u * f₀ s u) = corr s + main s) :
    Tendsto (fun s ↦ lhs s - corr s) atTop (𝓝 0) := by
  refine (((tendsto_first_order_remainder hq hy hf₀ hB ker hker_c hker_le).add hmain_rl).congr'
    ?_).mono_right (by simp)
  filter_upwards [hy, hlhs, htrig] with s hys hl hs_tr
  have hf₀_c : Continuous (f₀ s) := by
    have : f₀ s = fun t ↦ y s 0 * Real.cos (s * t) + (y' s 0 / s) * Real.sin (s * t) :=
      funext (hf₀ s)
    rw [this]; fun_prop
  have hker_q : IntervalIntegrable (fun u ↦ ker s u * q u) volume 0 1 :=
    (hq.mul_continuousOn (hker_c s).continuousOn).congr fun u _ ↦ mul_comm _ _
  have hi1 : IntervalIntegrable (fun u ↦ ker s u * q u * (y s u - f₀ s u)) volume 0 1 :=
    hker_q.mul_continuousOn (by
      rw [uIcc_of_le zero_le_one]; exact hys.continuousOn.sub hf₀_c.continuousOn)
  have hi2 : IntervalIntegrable (fun u ↦ ker s u * q u * f₀ s u) volume 0 1 :=
    hker_q.mul_continuousOn hf₀_c.continuousOn
  have hsum : (∫ u in (0 : ℝ)..1, ker s u * q u * (y s u - f₀ s u)) +
      (∫ u in (0 : ℝ)..1, ker s u * q u * f₀ s u) = lhs s := by
    rw [← intervalIntegral.integral_add hi1 hi2, hl]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  linarith

/-- First-order high-frequency asymptotic for `hillTheta q (s ^ 2) 1`:
`s * (hillTheta q (s ^ 2) 1 - Real.cos s) - (1 / 2) * Real.sin s * ∫ t in (0 : ℝ)..1, q t → 0`. -/
theorem tendsto_mul_hillTheta_sub_cos_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ s * (hillTheta q (s ^ 2) 1 - Real.cos s) -
      (1 / 2) * Real.sin s * ∫ t in (0 : ℝ)..1, q t) atTop (𝓝 0) := by
  have hrl := (tendsto_integral_Icc_real_mul_sin_sub_atTop hq).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hrl
  refine tendsto_ker_q_sol_split hq
    (Eventually.of_forall fun s ↦ isRealHillSolOn_hillTheta hq (s ^ 2))
    (fun _ _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp)
    (fun s u ↦ Real.sin (s * (1 - u))) (fun _ ↦ by fun_prop) (fun _ _ ↦ Real.abs_sin_le_one _)
    (fun s ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, q u * Real.sin (s * (1 - 2 * u)))
    (fun s ↦ s * (hillTheta q (s ^ 2) 1 - Real.cos s))
    (fun s ↦ (1 / 2) * Real.sin s * ∫ u in (0 : ℝ)..1, q u) hrl ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hvoc := (isRealHillSolOn_hillTheta hq (s ^ 2)).eq_voc_trig hs.ne' hq
      (right_mem_Icc.mpr zero_le_one)
    simp only [hillTheta_zero, hillThetaDeriv_zero, sub_zero, mul_one, one_mul, zero_div,
      zero_mul, add_zero] at hvoc
    rw [show hillTheta q (s ^ 2) 1 - Real.cos s =
      (∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * hillTheta q (s ^ 2) u) / s by linarith]
    field_simp
  · filter_upwards with s
    have hq_sin : IntervalIntegrable (fun u ↦ q u * Real.sin (s * (1 - 2 * u))) volume 0 1 :=
      hq.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hq.const_mul _) (hq_sin.const_mul _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [hillTheta_zero, hillThetaDeriv_zero, one_mul, zero_div, zero_mul, add_zero]
    have hprod := Real.two_mul_sin_mul_cos (s * (1 - u)) (s * u)
    rw [show s * (1 - u) + s * u = s by ring, show s * (1 - u) - s * u = s * (1 - 2 * u) by ring]
      at hprod
    linear_combination (q u / 2) * hprod

/-- First-order high-frequency asymptotic for `s * hillPhi q (s ^ 2) 1`:
`s * (s * hillPhi q (s ^ 2) 1 - Real.sin s) + (1 / 2) * Real.cos s * ∫ t in (0 : ℝ)..1, q t → 0`. -/
theorem tendsto_mul_hillPhi_sub_sin_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ s * (s * hillPhi q (s ^ 2) 1 - Real.sin s) +
      (1 / 2) * Real.cos s * ∫ t in (0 : ℝ)..1, q t) atTop (𝓝 0) := by
  have hrl := (tendsto_integral_Icc_real_mul_cos_sub_atTop hq).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hrl
  refine (tendsto_ker_q_sol_split hq
    (Eventually.of_forall fun s ↦ (isRealHillSolOn_hillPhi hq (s ^ 2)).const_mul s)
    (fun _ _ ↦ rfl) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      simp [hillPhi_zero, hillPhiDeriv_zero, abs_of_pos hs, div_self hs.ne'])
    (fun s u ↦ Real.sin (s * (1 - u))) (fun _ ↦ by fun_prop) (fun _ _ ↦ Real.abs_sin_le_one _)
    (fun s ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, q u * Real.cos (s * (1 - 2 * u)))
    (fun s ↦ s * (s * hillPhi q (s ^ 2) 1 - Real.sin s))
    (fun s ↦ -(1 / 2) * Real.cos s * ∫ u in (0 : ℝ)..1, q u) hrl ?_ ?_).congr
    fun s ↦ by ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hvoc := ((isRealHillSolOn_hillPhi hq (s ^ 2)).const_mul s).eq_voc_trig hs.ne' hq
      (right_mem_Icc.mpr zero_le_one)
    simp only [hillPhi_zero, hillPhiDeriv_zero, mul_zero, mul_one, div_self hs.ne',
      sub_zero, zero_mul, zero_add, one_mul] at hvoc
    rw [show s * hillPhi q (s ^ 2) 1 - Real.sin s =
      (∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * (s * hillPhi q (s ^ 2) u)) / s by
        linarith]
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hq_cos : IntervalIntegrable (fun u ↦ q u * Real.cos (s * (1 - 2 * u))) volume 0 1 :=
      hq.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hq.const_mul _) (hq_cos.const_mul _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [hillPhi_zero, hillPhiDeriv_zero, mul_zero, mul_one, div_self hs.ne',
      zero_mul, zero_add, one_mul]
    have hprod := Real.two_mul_sin_mul_sin (s * (1 - u)) (s * u)
    rw [show s * (1 - u) - s * u = s * (1 - 2 * u) by ring, show s * (1 - u) + s * u = s by ring]
      at hprod
    linear_combination (q u / 2) * hprod

/-- First-order high-frequency asymptotic for `hillPhiDeriv q (s ^ 2) 1`:
`s * (hillPhiDeriv q (s ^ 2) 1 - Real.cos s) - (1 / 2) * Real.sin s * ∫₀¹ q → 0`. -/
theorem tendsto_mul_hillPhiDeriv_sub_cos_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ s * (hillPhiDeriv q (s ^ 2) 1 - Real.cos s) -
      (1 / 2) * Real.sin s * ∫ t in (0 : ℝ)..1, q t) atTop (𝓝 0) := by
  have hrl := ((tendsto_integral_Icc_real_mul_sin_sub_atTop hq).const_mul (1 / 2 : ℝ)).neg
  rw [mul_zero, neg_zero] at hrl
  refine tendsto_ker_q_sol_split hq
    (Eventually.of_forall fun s ↦ (isRealHillSolOn_hillPhi hq (s ^ 2)).const_mul s)
    (fun _ _ ↦ rfl) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      simp [hillPhi_zero, hillPhiDeriv_zero, abs_of_pos hs, div_self hs.ne'])
    (fun s u ↦ Real.cos (s * (1 - u))) (fun _ ↦ by fun_prop) (fun _ _ ↦ Real.abs_cos_le_one _)
    (fun s ↦ -(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, q u * Real.sin (s * (1 - 2 * u)))
    (fun s ↦ s * (hillPhiDeriv q (s ^ 2) 1 - Real.cos s))
    (fun s ↦ (1 / 2) * Real.sin s * ∫ u in (0 : ℝ)..1, q u)
    (by simpa [neg_mul] using hrl) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hvoc := (isRealHillSolOn_hillPhi hq (s ^ 2)).deriv_eq_voc_trig s hq
      (right_mem_Icc.mpr zero_le_one)
    simp only [hillPhi_zero, hillPhiDeriv_zero, mul_zero, zero_mul, mul_one,
      sub_zero, zero_add] at hvoc
    rw [show hillPhiDeriv q (s ^ 2) 1 - Real.cos s =
      ∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * hillPhi q (s ^ 2) u by linarith,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hq_sin : IntervalIntegrable (fun u ↦ q u * Real.sin (s * (1 - 2 * u))) volume 0 1 :=
      hq.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hq.const_mul _) (hq_sin.const_mul _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [hillPhi_zero, hillPhiDeriv_zero, mul_zero, mul_one, div_self hs.ne',
      zero_mul, zero_add, one_mul]
    have hprod := Real.two_mul_sin_mul_cos (s * u) (s * (1 - u))
    rw [show s * u + s * (1 - u) = s by ring,
      show s * u - s * (1 - u) = -(s * (1 - 2 * u)) by ring, Real.sin_neg] at hprod
    linear_combination (q u / 2) * hprod

private lemma discriminant_I_sum_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (s : ℝ) :
    let fθ : ℝ → ℝ := fun u ↦ Real.cos (s * u)
    let fφ : ℝ → ℝ := fun u ↦ Real.sin (s * u)
    let Iθ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, Real.sin (s * (u - v)) * q v * fθ v
    let Iφ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, Real.sin (s * (u - v)) * q v * fφ v
    (∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * Iθ u) +
      (∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * Iφ u) =
      (1 / 2) * (∫ u in (0 : ℝ)..1,
        ∫ v in (0 : ℝ)..u, q u * q v * Real.cos (s * (1 - 2 * u + 2 * v))) -
      (1 / 4) * Real.cos s * (∫ u in (0 : ℝ)..1, q u) ^ 2 := by
  intro fθ fφ Iθ Iφ
  have hi_sin : IntervalIntegrable (fun u ↦ Real.sin (s * (1 - u)) * q u * Iθ u) volume 0 1 :=
    (hq.continuousOn_mul (Continuous.continuousOn (f := fun u ↦ Real.sin (s * (1 - u)))
      (by fun_prop))).mul_continuousOn
      ((continuousOn_sin_voc hq (Continuous.continuousOn (f := fθ) (by fun_prop)) s).mono
        (by simp))
  have hi_cos : IntervalIntegrable (fun u ↦ Real.cos (s * (1 - u)) * q u * Iφ u) volume 0 1 :=
    (hq.continuousOn_mul (Continuous.continuousOn (f := fun u ↦ Real.cos (s * (1 - u)))
      (by fun_prop))).mul_continuousOn
      ((continuousOn_sin_voc hq (Continuous.continuousOn (f := fφ) (by fun_prop)) s).mono
        (by simp))
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
      Real.sin (s * (1 - u)) * q u * Iθ u + Real.cos (s * (1 - u)) * q u * Iφ u =
        (1 / 2) * (∫ v in (0 : ℝ)..u, q u * q v * Real.cos (s * (1 - 2 * u + 2 * v))) -
          (1 / 2) * Real.cos s * ∫ v in (0 : ℝ)..u, q u * q v := fun u hu ↦ by
    have hq_u : IntervalIntegrable q volume 0 u := hq.mono_set (by
      rw [uIcc_of_le hu.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hu.2)
    have hiv1 : IntervalIntegrable
        (fun v ↦ Real.sin (s * (1 - u)) * q u * (Real.sin (s * (u - v)) * q v * fθ v))
        volume 0 u :=
      ((hq_u.mul_continuousOn (Continuous.continuousOn (f := fun v ↦
        Real.sin (s * (u - v)) * fθ v) (by fun_prop))).const_mul
        (Real.sin (s * (1 - u)) * q u)).congr fun _ _ ↦ by ring
    have hiv2 : IntervalIntegrable
        (fun v ↦ Real.cos (s * (1 - u)) * q u * (Real.sin (s * (u - v)) * q v * fφ v))
        volume 0 u :=
      ((hq_u.mul_continuousOn (Continuous.continuousOn (f := fun v ↦
        Real.sin (s * (u - v)) * fφ v) (by fun_prop))).const_mul
        (Real.cos (s * (1 - u)) * q u)).congr fun _ _ ↦ by ring
    have hia : IntervalIntegrable
        (fun v ↦ (1 / 2) * (q u * q v * Real.cos (s * (1 - 2 * u + 2 * v)))) volume 0 u :=
      ((hq_u.mul_continuousOn (Continuous.continuousOn (f := fun v ↦
        Real.cos (s * (1 - 2 * u + 2 * v))) (by fun_prop))).const_mul
        ((1 / 2) * q u)).congr fun _ _ ↦ by ring
    have hib : IntervalIntegrable (fun v ↦ (1 / 2) * Real.cos s * (q u * q v)) volume 0 u :=
      (hq_u.const_mul _).const_mul _
    dsimp only [Iθ, Iφ]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hiv1 hiv2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hia hib]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hsin_sum : Real.sin (s * (1 - u)) * fθ v + Real.cos (s * (1 - u)) * fφ v =
        Real.sin (s * (1 - u + v)) := by
      dsimp only [fθ, fφ]
      rw [show s * (1 - u + v) = s * (1 - u) + s * v by ring, Real.sin_add]
    have hsin_prod := Real.two_mul_sin_mul_sin (s * (u - v)) (s * (1 - u + v))
    rw [show s * (u - v) - s * (1 - u + v) = -(s * (1 - 2 * u + 2 * v)) by ring,
      Real.cos_neg, show s * (u - v) + s * (1 - u + v) = s by ring] at hsin_prod
    have h2 : Real.sin (s * (u - v)) * (Real.sin (s * (1 - u)) * fθ v +
        Real.cos (s * (1 - u)) * fφ v) =
        (1 / 2) * Real.cos (s * (1 - 2 * u + 2 * v)) - (1 / 2) * Real.cos s := by
      linear_combination Real.sin (s * (u - v)) * hsin_sum + (1 / 2 : ℝ) * hsin_prod
    linear_combination q u * q v * h2
  have hP_c : ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, q v) [[0, 1]] := by
    simpa using (hq.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have h_tri_int : IntervalIntegrable
      (fun u ↦ (1 / 2) * Real.cos s * ∫ v in (0 : ℝ)..u, q u * q v) volume 0 1 :=
    ((hq.mul_continuousOn hP_c).const_mul ((1 / 2) * Real.cos s)).congr fun u _ ↦ by
      rw [intervalIntegral.integral_const_mul]
  have h_cos_int : IntervalIntegrable (fun u ↦ (1 / 2) * ∫ v in (0 : ℝ)..u,
      q u * q v * Real.cos (s * (1 - 2 * u + 2 * v))) volume 0 1 := by
    refine ((hi_sin.add hi_cos).add h_tri_int).congr fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu; linarith [hpt u (Ioc_subset_Icc_self hu)]
  rw [← intervalIntegral.integral_add hi_sin hi_cos,
    intervalIntegral.integral_congr (fun u hu ↦ hpt u (by rwa [uIcc_of_le zero_le_one] at hu)),
    intervalIntegral.integral_sub h_cos_int h_tri_int,
    intervalIntegral.integral_const_mul (1 / 2 : ℝ),
    intervalIntegral.integral_const_mul ((1 / 2) * Real.cos s), integral_triangle_mul_eq hq]
  ring

/-- Second-order high-frequency asymptotic of the Hill discriminant `hillDiscriminant q (s ^ 2)`:
`s ^ 2 * (Δ(q, s ^ 2) - 2 cos s - (sin s / s) * ∫₀¹ q) + (1 / 4) * cos s * (∫₀¹ q) ^ 2 → 0`
as `s → +∞`. -/
theorem tendsto_hillDiscriminant_asymptotic {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ s ^ 2 * (hillDiscriminant q (s ^ 2) - 2 * Real.cos s -
      (Real.sin s / s) * ∫ t in (0 : ℝ)..1, q t) +
      (1 / 4) * Real.cos s * (∫ t in (0 : ℝ)..1, q t) ^ 2) atTop (𝓝 0) := by
  let Q₁ : ℝ := ∫ u in (0 : ℝ)..1, |q u|
  have htri := (tendsto_integral_triangle_mul_cos_atTop hq).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at htri
  have hR_zero : Tendsto (fun s : ℝ ↦ s ^ 2 * (hillDiscriminant q (s ^ 2) - 2 * Real.cos s -
      (Real.sin s / s) * ∫ t in (0 : ℝ)..1, q t) +
      (1 / 4) * Real.cos s * (∫ t in (0 : ℝ)..1, q t) ^ 2 -
      (1 / 2) * ∫ t in (0 : ℝ)..1,
        ∫ u in (0 : ℝ)..t, q t * q u * Real.cos (s * (1 - 2 * t + 2 * u))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun s : ℝ ↦ 4 * Q₁ ^ 3 / s) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (max 0 (2 * Q₁))] with s hs_gt
    have hs : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs_gt
    have hs_ge : 2 * Q₁ ≤ s := (le_max_right 0 (2 * Q₁)).trans hs_gt.le
    have hθ_sol := isRealHillSolOn_hillTheta hq (s ^ 2)
    have hφ_sol := (isRealHillSolOn_hillPhi hq (s ^ 2)).const_mul s
    have hθ_voc := hθ_sol.eq_voc_trig hs.ne' hq (right_mem_Icc.mpr zero_le_one)
    have hφ_voc := (isRealHillSolOn_hillPhi hq (s ^ 2)).deriv_eq_voc_trig s hq
      (right_mem_Icc.mpr zero_le_one)
    simp only [hillTheta_zero, hillThetaDeriv_zero, hillPhi_zero, hillPhiDeriv_zero, sub_zero,
      mul_one, one_mul, zero_div, zero_mul, add_zero] at hθ_voc hφ_voc
    let fθ : ℝ → ℝ := fun u ↦ Real.cos (s * u)
    let fφ : ℝ → ℝ := fun u ↦ Real.sin (s * u)
    let Iθ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, Real.sin (s * (u - v)) * q v * fθ v
    let Iφ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, Real.sin (s * (u - v)) * q v * fφ v
    let eθ : ℝ → ℝ := fun u ↦ hillTheta q (s ^ 2) u - fθ u - Iθ u / s
    let eφ : ℝ → ℝ := fun u ↦ s * hillPhi q (s ^ 2) u - fφ u - Iφ u / s
    have hIθ_c : ContinuousOn Iθ (Icc 0 1) := continuousOn_sin_voc hq (by fun_prop) s
    have hIφ_c : ContinuousOn Iφ (Icc 0 1) := continuousOn_sin_voc hq (by fun_prop) s
    have heθ_c : ContinuousOn eθ (Icc 0 1) :=
      (hθ_sol.continuousOn.sub (by fun_prop)).sub (hIθ_c.div_const s)
    have heφ_c : ContinuousOn eφ (Icc 0 1) :=
      ((continuousOn_const.mul (isRealHillSolOn_hillPhi hq (s ^ 2)).continuousOn).sub
        (by fun_prop)).sub (hIφ_c.div_const s)
    have hker1 := voc_operator_bound hq heθ_c (fun u hu ↦ by
      simpa [eθ, Iθ] using hillVoc_second_order_error hq hs hs_ge hθ_sol
        (fun t ↦ by simp [fθ]) (by simp) hu)
      hs (right_mem_Icc.mpr zero_le_one) (fun _ u ↦ Real.sin (s * (1 - u))) (by fun_prop)
      (fun u ↦ Real.abs_sin_le_one _)
    have hker2 := voc_operator_bound hq heφ_c (fun u hu ↦ by
      simpa [eφ, Iφ, div_self hs.ne'] using hillVoc_second_order_error hq hs hs_ge hφ_sol
        (fun t ↦ by simp [fφ, div_self hs.ne']) (by simp [abs_of_pos hs, div_self hs.ne']) hu)
      hs (right_mem_Icc.mpr zero_le_one) (fun _ u ↦ Real.cos (s * (1 - u))) (by fun_prop)
      (fun u ↦ Real.abs_cos_le_one _)
    have hi_int : ∀ (ker g : ℝ → ℝ), Continuous ker → ContinuousOn g (Icc 0 1) →
        IntervalIntegrable (fun u ↦ ker u * q u * g u) volume 0 1 := fun ker g hk hg ↦
      ((hq.continuousOn_mul (hg.mono (by simp))).continuousOn_mul hk.continuousOn).congr
        fun _ _ ↦ by ring
    have h_split : ∀ (ker sol f I e : ℝ → ℝ), Continuous ker → Continuous f →
        ContinuousOn I (Icc 0 1) → ContinuousOn e (Icc 0 1) →
        (∀ u, sol u = f u + I u / s + e u) →
        (∫ u in (0 : ℝ)..1, ker u * q u * sol u) =
          (∫ u in (0 : ℝ)..1, ker u * q u * f u) +
            (∫ u in (0 : ℝ)..1, ker u * q u * I u) / s +
            ∫ u in (0 : ℝ)..1, ker u * q u * e u := fun ker sol f I e hk hf hI he hsol ↦ by
      have ha := hi_int ker f hk hf.continuousOn
      have hb := hi_int ker (fun u ↦ I u / s) hk (hI.div_const s)
      rw [show (∫ u in (0 : ℝ)..1, ker u * q u * I u) / s =
          ∫ u in (0 : ℝ)..1, ker u * q u * (I u / s) by
          rw [← intervalIntegral.integral_div]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
        ← intervalIntegral.integral_add ha hb,
        ← intervalIntegral.integral_add (ha.add hb) (hi_int ker e hk he)]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [hsol u]; ring
    have hθ_split := h_split (fun u ↦ Real.sin (s * (1 - u))) (hillTheta q (s ^ 2)) fθ Iθ eθ
      (by fun_prop) (by fun_prop) hIθ_c heθ_c (fun u ↦ by dsimp only [eθ]; ring)
    have hφ_split := h_split (fun u ↦ Real.cos (s * (1 - u))) (fun u ↦ s * hillPhi q (s ^ 2) u)
      fφ Iφ eφ (by fun_prop) (by fun_prop) hIφ_c heφ_c (fun u ↦ by dsimp only [eφ]; ring)
    have h1_sum : (∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * fθ u) +
        (∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * fφ u) =
        Real.sin s * ∫ u in (0 : ℝ)..1, q u := by
      rw [← intervalIntegral.integral_add (hi_int _ _ (by fun_prop) (by fun_prop))
        (hi_int _ _ (by fun_prop) (by fun_prop)), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hsin : Real.sin s = Real.sin (s * (1 - u)) * Real.cos (s * u) +
          Real.cos (s * (1 - u)) * Real.sin (s * u) := by rw [← Real.sin_add]; congr 1; ring
      dsimp only [fθ, fφ]; linear_combination -(q u) * hsin
    have hΔ_eq : s ^ 2 * (hillDiscriminant q (s ^ 2) - 2 * Real.cos s -
        (Real.sin s / s) * ∫ t in (0 : ℝ)..1, q t) +
        (1 / 4) * Real.cos s * (∫ t in (0 : ℝ)..1, q t) ^ 2 -
        (1 / 2) * ∫ t in (0 : ℝ)..1,
          ∫ u in (0 : ℝ)..t, q t * q u * Real.cos (s * (1 - 2 * t + 2 * u)) =
        s * ((∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * eθ u) +
          ∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * eφ u) := by
      have hθ1 : s * (hillTheta q (s ^ 2) 1 - Real.cos s) =
          ∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * hillTheta q (s ^ 2) u := by
        rw [hθ_voc]; field_simp; ring
      have hφ1 : s * (hillPhiDeriv q (s ^ 2) 1 - Real.cos s) =
          ∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * (s * hillPhi q (s ^ 2) u) := by
        rw [show hillPhiDeriv q (s ^ 2) 1 - Real.cos s =
          ∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * hillPhi q (s ^ 2) u by linarith,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hillDiscriminant_def, show s ^ 2 * (hillTheta q (s ^ 2) 1 + hillPhiDeriv q (s ^ 2) 1 -
          2 * Real.cos s - (Real.sin s / s) * ∫ t in (0 : ℝ)..1, q t) =
          s * (s * (hillTheta q (s ^ 2) 1 - Real.cos s) +
            s * (hillPhiDeriv q (s ^ 2) 1 - Real.cos s) - Real.sin s * ∫ t in (0 : ℝ)..1, q t) by
          field_simp; ring, hθ1, hφ1, hθ_split, hφ_split]
      have hmul : s * (((∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * fθ u) +
          (∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * Iθ u) / s +
          ∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * eθ u) +
          ((∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * fφ u) +
          (∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * Iφ u) / s +
          ∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * eφ u) -
          Real.sin s * ∫ t in (0 : ℝ)..1, q t) =
          s * ((∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * fθ u) +
            (∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * fφ u) -
            Real.sin s * ∫ t in (0 : ℝ)..1, q t) +
          ((∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * Iθ u) +
            (∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * Iφ u)) +
          s * ((∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * eθ u) +
            ∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * eφ u) := by
        field_simp; ring
      rw [hmul, h1_sum, sub_self, mul_zero, zero_add]
      linarith [discriminant_I_sum_eq hq s]
    rw [hΔ_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    rw [abs_div, abs_of_pos hs] at hker1 hker2
    have hk_bd : ∀ {x : ℝ}, |x| / s ≤ Q₁ / s * (2 * (Q₁ / s) ^ 2) → |x| ≤ 2 * Q₁ ^ 3 / s ^ 2 :=
      fun {x} hx ↦ by
        have hm := mul_le_mul_of_nonneg_left hx hs.le
        rw [mul_div_cancel₀ _ hs.ne'] at hm
        calc |x| ≤ s * (Q₁ / s * (2 * (Q₁ / s) ^ 2)) := hm
          _ = 2 * Q₁ ^ 3 / s ^ 2 := by field_simp
    calc s * |(∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * eθ u) +
          ∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * eφ u|
        ≤ s * (|∫ u in (0 : ℝ)..1, Real.sin (s * (1 - u)) * q u * eθ u| +
          |∫ u in (0 : ℝ)..1, Real.cos (s * (1 - u)) * q u * eφ u|) := by
            gcongr; exact abs_add_le _ _
      _ ≤ s * (2 * Q₁ ^ 3 / s ^ 2 + 2 * Q₁ ^ 3 / s ^ 2) := by
            gcongr; exacts [hk_bd hker1, hk_bd hker2]
      _ = 4 * Q₁ ^ 3 / s := by field_simp; ring
  simpa only [add_zero] using (hR_zero.add htri).congr fun s ↦ by ring

/-- Second-order high-frequency asymptotic of `hillDiscriminant q (s ^ 2)` when `q` has
mean zero (`∫₀¹ q = 0`): `s ^ 2 * (hillDiscriminant q (s ^ 2) - 2 * Real.cos s) → 0`. -/
theorem hillDiscriminant_asymptotic_mean_zero {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (h0 : ∫ t in (0 : ℝ)..1, q t = 0) :
    Tendsto (fun s : ℝ ↦ s ^ 2 * (hillDiscriminant q (s ^ 2) - 2 * Real.cos s))
      atTop (𝓝 0) := by
  simpa [h0] using tendsto_hillDiscriminant_asymptotic hq

end FundamentalSolutionAsymptotics

/-! ### 3. Dirichlet, Periodic, and Antiperiodic Eigenvalue Asymptotics -/

section EigenvalueAsymptotics

private lemma jordan_abs_le_half_pi_mul_abs_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |x| ≤ (Real.pi / 2) * |Real.sin x| := by
  have hj := Real.mul_le_sin (abs_nonneg x) hx
  rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (hx.trans (by linarith [Real.pi_pos]))] at hj
  have h1 := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  rwa [← mul_assoc, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp, one_mul] at h1

private lemma hillDirichletEig_sqrt_sub_le {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, |Real.sqrt (hillDirichletEig q k) - ((k : ℝ) + 1) * Real.pi| ≤
      Real.pi / 2 ∧ (∀ s : ℝ, s = Real.sqrt (hillDirichletEig q k) →
        0 < s ∧ |Real.sin s| ≤ 2 * (∫ t in (0 : ℝ)..1, |q t|) / s ∧
        |s - ((k : ℝ) + 1) * Real.pi| ≤ (Real.pi / 2) * |Real.sin s|) := by
  let Q₁ : ℝ := ∫ t in (0 : ℝ)..1, |q t|
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (2 * Q₁ / Real.pi ^ 2) (4 * Q₁ / Real.pi))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hk_cast : (K₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hlt1 : 2 * Q₁ / Real.pi ^ 2 < (k : ℝ) := (le_max_left _ _).trans_lt (hK₀.trans_le hk_cast)
  have hlt2 : 4 * Q₁ / Real.pi < (k : ℝ) := (le_max_right _ _).trans_lt (hK₀.trans_le hk_cast)
  have hk_cond : Q₁ < (Real.pi / 2) * (((k : ℝ) + 1 / 2) * Real.pi) := by
    have hmul := (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hlt1; nlinarith [Real.pi_pos]
  obtain ⟨hlo, hhi⟩ := hillDirichletEig_mem_Ioo_large hq hk_cond
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlo_s : ((k : ℝ) + 1 / 2) * Real.pi < Real.sqrt (hillDirichletEig q k) :=
    (Real.lt_sqrt (by positivity)).2 hlo
  have hhi_s : Real.sqrt (hillDirichletEig q k) < ((k : ℝ) + 3 / 2) * Real.pi :=
    (Real.sqrt_lt' (by positivity)).2 hhi
  have hsub_bd : |Real.sqrt (hillDirichletEig q k) - ((k : ℝ) + 1) * Real.pi| ≤ Real.pi / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨hsub_bd, fun s hs_eq ↦ ?_⟩; subst hs_eq
  have hs_pos : 0 < Real.sqrt (hillDirichletEig q k) := lt_trans (by positivity) hlo_s
  have hs_sq : (Real.sqrt (hillDirichletEig q k)) ^ 2 = hillDirichletEig q k :=
    Real.sq_sqrt (le_of_lt ((sq_nonneg _).trans_lt hlo))
  have hvoc := ((isRealHillSolOn_hillPhi hq (Real.sqrt (hillDirichletEig q k) ^ 2)).const_mul
    (Real.sqrt (hillDirichletEig q k))).eq_voc_trig hs_pos.ne' hq (right_mem_Icc.mpr zero_le_one)
  have hvoc' : Real.sqrt (hillDirichletEig q k) * hillPhi q (hillDirichletEig q k) 1 =
      Real.sin (Real.sqrt (hillDirichletEig q k)) +
        (∫ u in (0 : ℝ)..1, Real.sin (Real.sqrt (hillDirichletEig q k) * (1 - u)) * q u *
          (Real.sqrt (hillDirichletEig q k) * hillPhi q (hillDirichletEig q k) u)) /
          Real.sqrt (hillDirichletEig q k) := by
    simpa [hs_sq, hillPhi_zero, hillPhiDeriv_zero, div_self hs_pos.ne'] using hvoc
  have hQ₁_ge : 2 * Q₁ ≤ Real.sqrt (hillDirichletEig q k) := by
    have hmul : 4 * Q₁ < (k : ℝ) * Real.pi := (div_lt_iff₀ hpi).mp hlt2
    linarith [show 0 ≤ ((k : ℝ) + 1 / 2) * Real.pi - (k : ℝ) * Real.pi by nlinarith]
  have hsin_eq : Real.sin (Real.sqrt (hillDirichletEig q k)) =
      -(∫ u in (0 : ℝ)..1, Real.sin (Real.sqrt (hillDirichletEig q k) * (1 - u)) * q u *
        (Real.sqrt (hillDirichletEig q k) * hillPhi q (hillDirichletEig q k) u)) /
        Real.sqrt (hillDirichletEig q k) := by
    rw [hillPhi_hillDirichletEig hq k, mul_zero] at hvoc'; rw [neg_div]; linarith
  have hker_bd := voc_operator_bound hq
    (continuousOn_const.mul (isRealHillSolOn_hillPhi hq _).continuousOn)
    (fun u hu ↦ by simpa [Real.norm_eq_abs, hs_sq] using
      norm_mul_hillPhi_le_two hq hs_pos hQ₁_ge u hu)
    hs_pos (right_mem_Icc.mpr zero_le_one)
    (fun _ u ↦ Real.sin (Real.sqrt (hillDirichletEig q k) * (1 - u))) (by fun_prop)
    (fun u ↦ Real.abs_sin_le_one _)
  have hsin_le : |Real.sin (Real.sqrt (hillDirichletEig q k))| ≤
      2 * Q₁ / Real.sqrt (hillDirichletEig q k) := by
    rw [hsin_eq, neg_div, abs_neg]
    exact hker_bd.trans (le_of_eq (by ring))
  let δ : ℝ := Real.sqrt (hillDirichletEig q k) - ((k : ℝ) + 1) * Real.pi
  have hsin_abs : |Real.sin (Real.sqrt (hillDirichletEig q k))| = |Real.sin δ| := by
    rw [show Real.sqrt (hillDirichletEig q k) = δ + ((k + 1 : ℕ) : ℝ) * Real.pi by
        dsimp only [δ]; push_cast; ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact ⟨hs_pos, hsin_le, by simpa only [δ, hsin_abs] using
    jordan_abs_le_half_pi_mul_abs_sin hsub_bd⟩

private lemma tendsto_sin_sub_self_mul {s δ : ℕ → ℝ} {L : ℝ}
    (hs_top : Tendsto s atTop atTop) (h_lim : Tendsto (fun m ↦ s m * Real.sin (δ m)) atTop (𝓝 L))
    (h_bd : ∃ M₀ : ℕ, ∀ m ≥ M₀, 0 < s m ∧ |δ m| ≤ Real.pi / 2) :
    Tendsto (fun m ↦ s m * δ m) atTop (𝓝 L) := by
  obtain ⟨M₀, hM₀⟩ := h_bd
  have h_prod_bd : ∀ᶠ m in atTop, |s m * Real.sin (δ m)| ≤ |L| + 1 := by
    filter_upwards [h_lim.eventually (Metric.ball_mem_nhds L one_pos)] with m hm
    have hm' : |s m * Real.sin (δ m) - L| < 1 := by simpa [Real.dist_eq] using hm
    calc |s m * Real.sin (δ m)| = |(s m * Real.sin (δ m) - L) + L| := by ring_nf
      _ ≤ |s m * Real.sin (δ m) - L| + |L| := abs_add_le _ _
      _ ≤ |L| + 1 := by linarith
  have h_diff : Tendsto (fun m ↦ s m * (δ m - Real.sin (δ m))) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun m ↦ (Real.pi / 2 * (|L| + 1)) ^ 3 / (6 * s m ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_top).const_mul_atTop (by norm_num))
    refine squeeze_zero_norm' ?_ h_inv
    filter_upwards [h_prod_bd, eventually_ge_atTop M₀] with m hbd hm
    obtain ⟨hs_pos, hδ_bd⟩ := hM₀ m hm
    have hs_delta_bd : s m * |δ m| ≤ Real.pi / 2 * (|L| + 1) :=
      calc s m * |δ m| ≤ s m * (Real.pi / 2 * |Real.sin (δ m)|) := by
              gcongr; exact jordan_abs_le_half_pi_mul_abs_sin hδ_bd
        _ = Real.pi / 2 * |s m * Real.sin (δ m)| := by rw [abs_mul, abs_of_pos hs_pos]; ring
        _ ≤ Real.pi / 2 * (|L| + 1) := by gcongr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
    calc s m * |δ m - Real.sin (δ m)| ≤ s m * (|δ m| ^ 3 / 6) := by
            gcongr; exact Real.abs_sub_sin_le (δ m)
      _ = (s m * |δ m|) ^ 3 / (6 * s m ^ 2) := by field_simp
      _ ≤ (Real.pi / 2 * (|L| + 1)) ^ 3 / (6 * s m ^ 2) := by gcongr
  simpa using (h_lim.add h_diff).congr fun m ↦ by ring

/-- **Dirichlet eigenvalue asymptotic**:
`hillDirichletEig q k - (((k + 1) * π)^2 + ∫₀¹ q) → 0` as `k → ∞`. -/
theorem tendsto_hillDirichletEig_sub_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun k : ℕ ↦
      hillDirichletEig q k - ((((k : ℝ) + 1) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t))
      atTop (𝓝 0) := by
  let Q₁ : ℝ := ∫ t in (0 : ℝ)..1, |q t|
  let Q₀ : ℝ := ∫ t in (0 : ℝ)..1, q t
  let s : ℕ → ℝ := fun k ↦ Real.sqrt (hillDirichletEig q k)
  let δ : ℕ → ℝ := fun k ↦ s k - ((k : ℝ) + 1) * Real.pi
  have hs_top : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_hillDirichletEig_atTop hq)
  obtain ⟨K₀, hK₀⟩ := hillDirichletEig_sqrt_sub_le hq
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hs_top :
      Tendsto (fun k : ℕ ↦ Real.pi * Q₁ / s k) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hsub := (hK₀ k hk).2 (s k) rfl
    rw [Real.norm_eq_abs]
    calc |δ k| ≤ (Real.pi / 2) * |Real.sin (s k)| := hsub.2.2
      _ ≤ (Real.pi / 2) * (2 * Q₁ / s k) := by gcongr; exact hsub.2.1
      _ = Real.pi * Q₁ / s k := by ring
  have h_sin_s_eq : Tendsto (fun k : ℕ ↦ s k * Real.sin (s k) -
      (1 / 2) * Real.cos (s k) * Q₀) atTop (𝓝 0) := by
    refine ((tendsto_mul_hillPhi_sub_sin_atTop hq).comp hs_top).neg.congr' ?_ |>.mono_right
      (by simp)
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hs_pos : 0 < s k := ((hK₀ k hk).2 (s k) rfl).1
    have hsq : s k ^ 2 = hillDirichletEig q k := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hs_pos))
    dsimp only [Function.comp_apply, Pi.neg_apply, Q₀]
    rw [hsq, hillPhi_hillDirichletEig hq k]; ring
  have hsq_k : ∀ k : ℕ, ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_one_sq, one_pow]
  have h_cos_shift : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.cos (s k)) atTop (𝓝 1) := by
    refine ((Real.continuous_cos.continuousAt.tendsto.comp hδ_zero).congr fun k ↦ ?_).mono_right
      (by simp)
    dsimp only [Function.comp_apply]
    rw [show s k = δ k + ((k + 1 : ℕ) : ℝ) * Real.pi by dsimp only [δ]; push_cast; ring,
      Real.cos_add_nat_mul_pi]; linear_combination -Real.cos (δ k) * hsq_k k
  have h_s_sin_δ : Tendsto (fun k : ℕ ↦ s k * Real.sin (δ k)) atTop (𝓝 ((1 / 2) * Q₀)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) *
        (s k * Real.sin (s k) - (1 / 2) * Real.cos (s k) * Q₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa [Real.norm_eq_abs] using h_sin_s_eq.norm)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; norm_num
    refine ((h1.add (h_cos_shift.const_mul ((1 / 2) * Q₀))).congr fun k ↦ ?_).mono_right (by simp)
    have hsin : (-1 : ℝ) ^ (k + 1) * Real.sin (s k) = Real.sin (δ k) := by
      rw [show s k = δ k + ((k + 1 : ℕ) : ℝ) * Real.pi by dsimp only [δ]; push_cast; ring,
        Real.sin_add_nat_mul_pi]; linear_combination Real.sin (δ k) * hsq_k k
    calc (-1 : ℝ) ^ (k + 1) * (s k * Real.sin (s k) - (1 / 2) * Real.cos (s k) * Q₀) +
          (1 / 2) * Q₀ * ((-1 : ℝ) ^ (k + 1) * Real.cos (s k))
        = s k * ((-1 : ℝ) ^ (k + 1) * Real.sin (s k)) := by ring
      _ = s k * Real.sin (δ k) := by rw [hsin]
  have h1 := tendsto_sin_sub_self_mul hs_top h_s_sin_δ
    ⟨K₀, fun k hk ↦ ⟨((hK₀ k hk).2 (s k) rfl).1, (hK₀ k hk).1⟩⟩
  have h2 : Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 1) * Real.pi / s k) atTop (𝓝 2) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - δ k / s k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_zero.div_atTop hs_top)
    refine (h0.const_add (1 : ℝ)).congr' ?_ |>.mono_right (by norm_num)
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hs_pos : 0 < s k := ((hK₀ k hk).2 (s k) rfl).1; dsimp only [δ]; field_simp; ring
  have h_prod := h1.mul h2; rw [show (1 / 2 * Q₀) * 2 = Q₀ by ring] at h_prod
  refine (h_prod.sub (tendsto_const_nhds (x := Q₀))).congr' ?_ |>.mono_right (by simp)
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hs_pos : 0 < s k := ((hK₀ k hk).2 (s k) rfl).1
  have hsq : s k ^ 2 = hillDirichletEig q k := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hs_pos))
  dsimp only [δ, Q₀]; rw [← hsq]; field_simp; ring

private lemma tendsto_eig_bracketed_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {e : ℕ → ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hlo : ∀ᶠ m : ℕ in atTop, hillDirichletEig q (2 * m + k₀ - 2) ≤ e m)
    (hhi : ∀ᶠ m : ℕ in atTop, e m ≤ hillDirichletEig q (2 * m + k₀))
    (hΔ : ∀ m : ℕ, hillDiscriminant q (e m) = 2 * (-1 : ℝ) ^ k₀) :
    Tendsto (fun m : ℕ ↦ e m - ((((2 * m + k₀ : ℕ) : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t))
      atTop (𝓝 0) := by
  let Q₀ : ℝ := ∫ t in (0 : ℝ)..1, q t
  let N : ℕ → ℕ := fun m ↦ 2 * m + k₀
  have hN2 : Tendsto (fun m ↦ N m - 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun B ↦ ⟨B + 1, fun m hm ↦ by dsimp only [N]; omega⟩
  have hN0 : Tendsto N atTop atTop :=
    tendsto_atTop_atTop.2 fun B ↦ ⟨B, fun m hm ↦ by dsimp only [N]; omega⟩
  have hD_top : Tendsto (fun m ↦ hillDirichletEig q (N m - 2)) atTop atTop :=
    (tendsto_hillDirichletEig_atTop hq).comp hN2
  have he_top : Tendsto e atTop atTop := by
    rw [tendsto_atTop_atTop] at hD_top ⊢; intro B
    obtain ⟨M₁, hM₁⟩ := hD_top B; obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hlo
    exact ⟨max M₁ M₂, fun m hm ↦ (hM₁ m (le_trans (le_max_left _ _) hm)).trans
      (hM₂ m (le_trans (le_max_right _ _) hm))⟩
  let s : ℕ → ℝ := fun m ↦ Real.sqrt (e m)
  have hs_top : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp he_top
  have hD_sub : Tendsto (fun m ↦
      hillDirichletEig q (N m - 2) - (((N m : ℝ) - 1) * Real.pi) ^ 2) atTop (𝓝 Q₀) := by
    refine (((tendsto_hillDirichletEig_sub_atTop hq).comp hN2).add
      (tendsto_const_nhds (x := Q₀))).congr' ?_ |>.mono_right (by simp)
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp only [Function.comp_apply, N, Q₀]
    rw [show ((2 * m + k₀ - 2 : ℕ) : ℝ) + 1 = ((2 * m + k₀ : ℕ) : ℝ) - 1 by
      have : 2 ≤ 2 * m + k₀ := by omega
      push_cast [Nat.cast_sub this]; ring]; ring
  have hD_above : Tendsto (fun m ↦
      hillDirichletEig q (N m) - (((N m : ℝ) + 1) * Real.pi) ^ 2) atTop (𝓝 Q₀) := by
    refine (((tendsto_hillDirichletEig_sub_atTop hq).comp hN0).add
      (tendsto_const_nhds (x := Q₀))).congr' ?_ |>.mono_right (by simp)
    filter_upwards with m; dsimp only [Function.comp_apply, N, Q₀]; ring
  have hΔ_div_s2 : Tendsto (fun m : ℕ ↦ hillDiscriminant q (e m) - 2 * Real.cos (s m))
      atTop (𝓝 0) := by
    have h2 := ((tendsto_hillDiscriminant_asymptotic hq).comp hs_top).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_top)
    have h_sin : Tendsto (fun m : ℕ ↦ (Real.sin (s m) / s m) * Q₀) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hs_top :
        Tendsto (fun m : ℕ ↦ |Q₀| / s m) atTop (𝓝 0))
      filter_upwards [hs_top.eventually_gt_atTop 0] with m hm
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hm]
      calc |Real.sin (s m)| / s m * |Q₀| ≤ 1 / s m * |Q₀| := by gcongr; exact Real.abs_sin_le_one _
        _ = |Q₀| / s m := by ring
    have h_cos : Tendsto (fun m : ℕ ↦ ((1 / 4 : ℝ) * Real.cos (s m) * Q₀ ^ 2) / s m ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_top) :
        Tendsto (fun m : ℕ ↦ (Q₀ ^ 2 / 4) / s m ^ 2) atTop (𝓝 0))
      filter_upwards [hs_top.eventually_gt_atTop 0] with m hm
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hm), abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg (sq_nonneg Q₀)]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.abs_cos_le_one (s m)])
        (sq_pos_of_pos hm).le
    refine ((h2.sub h_cos).add h_sin).congr' ?_ |>.mono_right (by simp)
    filter_upwards [hs_top.eventually_gt_atTop 0] with m hm
    have hsq : s m ^ 2 = e m := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hm))
    have he_ne : e m ≠ 0 := hsq ▸ (sq_pos_of_pos hm).ne'
    dsimp only [Function.comp_apply, Q₀]; rw [hsq]; field_simp; ring
  let δ : ℕ → ℝ := fun m ↦ s m - (N m : ℝ) * Real.pi
  have hsq_k₀ : ((-1 : ℝ) ^ k₀) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k₀ 2, pow_mul, neg_one_sq, one_pow]
  have hcos_shift : ∀ m : ℕ, Real.cos (δ m) = (-1 : ℝ) ^ k₀ * Real.cos (s m) ∧
      Real.sin (δ m) = (-1 : ℝ) ^ k₀ * Real.sin (s m) := fun m ↦ by
    have hpow : (-1 : ℝ) ^ (N m) = (-1 : ℝ) ^ k₀ := by
      dsimp only [N]; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hsub : s m = δ m + ((N m : ℕ) : ℝ) * Real.pi := by dsimp only [δ]; ring
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [hsub, Real.cos_add_nat_mul_pi, hpow]
      linear_combination -Real.cos (δ m) * hsq_k₀
    · conv_rhs => rw [hsub, Real.sin_add_nat_mul_pi, hpow]
      linear_combination -Real.sin (δ m) * hsq_k₀
  have hcos1 : Tendsto (fun m : ℕ ↦ Real.cos (δ m)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦
        (-1 : ℝ) ^ k₀ * (hillDiscriminant q (e m) - 2 * Real.cos (s m))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_) (by simpa [Real.norm_eq_abs] using hΔ_div_s2.norm)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 / 2 : ℝ))).congr
      (fun m ↦ ?_) |>.mono_right (by simp)
    rw [hΔ m, (hcos_shift m).1]
    calc 1 - 1 / 2 * ((-1 : ℝ) ^ k₀ * (2 * (-1 : ℝ) ^ k₀ - 2 * Real.cos (s m)))
        = 1 - ((-1 : ℝ) ^ k₀) ^ 2 + (-1 : ℝ) ^ k₀ * Real.cos (s m) := by ring
      _ = (-1 : ℝ) ^ k₀ * Real.cos (s m) := by rw [hsq_k₀, sub_self, zero_add]
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, ∀ m ≥ M₀, 0 < s m ∧ s m ^ 2 = e m ∧ |δ m| ≤ Real.pi / 4 := by
    have hN_top : Tendsto (fun m : ℕ ↦ (N m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hN0
    have hlo_b : ∀ᶠ m in atTop,
        (((N m : ℝ) - 3 / 2) * Real.pi) ^ 2 < hillDirichletEig q (N m - 2) := by
      have hlin : Tendsto (fun m : ℕ ↦
          (((N m : ℝ) - 1) * Real.pi) ^ 2 - (((N m : ℝ) - 3 / 2) * Real.pi) ^ 2) atTop atTop :=
        ((hN_top.const_mul_atTop (sq_pos_of_pos Real.pi_pos)).atTop_add
          (tendsto_const_nhds (x := -5 * Real.pi ^ 2 / 4))).congr fun m ↦ by ring
      filter_upwards [(hlin.atTop_add hD_sub).eventually_gt_atTop 0] with m hm; linarith
    have hhi_b : ∀ᶠ m in atTop,
        hillDirichletEig q (N m) < (((N m : ℝ) + 3 / 2) * Real.pi) ^ 2 := by
      have hlin : Tendsto (fun m : ℕ ↦
          (((N m : ℝ) + 3 / 2) * Real.pi) ^ 2 - (((N m : ℝ) + 1) * Real.pi) ^ 2) atTop atTop :=
        ((hN_top.const_mul_atTop (sq_pos_of_pos Real.pi_pos)).atTop_add
          (tendsto_const_nhds (x := 5 * Real.pi ^ 2 / 4))).congr fun m ↦ by ring
      filter_upwards [(hlin.atTop_add hD_above.neg).eventually_gt_atTop 0] with m hm; linarith
    have hcos_lt_one : Real.cos (Real.pi / 4) < 1 := by
      rw [Real.cos_pi_div_four]
      exact (div_lt_one (by norm_num : (0 : ℝ) < 2)).mpr
        (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
    refine eventually_atTop.mp ?_
    filter_upwards [hlo_b, hhi_b, hlo, hhi, hcos1.eventually (lt_mem_nhds hcos_lt_one),
      eventually_ge_atTop 1] with m hm_lo hm_hi hlo_m hhi_m hcos hm1
    have hN3 : (3 : ℝ) ≤ N m := by exact_mod_cast (by dsimp only [N]; omega : 3 ≤ N m)
    have h_pos_lo : (0 : ℝ) < ((N m : ℝ) - 3 / 2) * Real.pi := by nlinarith [Real.pi_pos]
    have hs_lo : ((N m : ℝ) - 3 / 2) * Real.pi < s m :=
      (Real.lt_sqrt h_pos_lo.le).2 (hm_lo.trans_le hlo_m)
    have hs_hi : s m < ((N m : ℝ) + 3 / 2) * Real.pi :=
      (Real.sqrt_lt' (by positivity)).2 (hhi_m.trans_lt hm_hi)
    have hs_pos : 0 < s m := lt_trans h_pos_lo hs_lo
    refine ⟨hs_pos, Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hs_pos)), ?_⟩
    have h_abs_lt_pi : |δ m| < Real.pi := by
      rw [abs_lt]; constructor
      · by_contra hle; push Not at hle
        have h1 : Real.cos (δ m) = Real.cos (δ m + 2 * Real.pi) := (Real.cos_add_two_pi _).symm
        have hlo1 : Real.pi / 2 ≤ δ m + 2 * Real.pi := by dsimp only [δ] at hs_lo ⊢; linarith
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hlo1 (by linarith),
          show 0 < Real.cos (Real.pi / 4) by rw [Real.cos_pi_div_four]; positivity]
      · by_contra hge; push Not at hge
        have h1 : Real.cos (δ m) = Real.cos (2 * Real.pi - δ m) := (Real.cos_two_pi_sub _).symm
        have hlo1 : Real.pi / 2 ≤ 2 * Real.pi - δ m := by dsimp only [δ] at hs_hi ⊢; linarith
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hlo1 (by linarith),
          show 0 < Real.cos (Real.pi / 4) by rw [Real.cos_pi_div_four]; positivity]
    exact ((Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, h_abs_lt_pi.le⟩).mp (by simpa only [Real.cos_abs] using hcos)).le
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have h_sin_sq : Tendsto (fun m : ℕ ↦ (Real.sin (δ m / 2)) ^ 2) atTop (𝓝 0) := by
      refine (((tendsto_const_nhds (x := (1 : ℝ))).sub hcos1).const_mul (1 / 2 : ℝ)).congr'
        ?_ |>.mono_right (by simp)
      filter_upwards with m
      have hcos2 := Real.cos_two_mul (δ m / 2); rw [show 2 * (δ m / 2) = δ m by ring] at hcos2
      linarith [Real.sin_sq_add_cos_sq (δ m / 2)]
    have h_sin_half : Tendsto (fun m : ℕ ↦ |Real.sin (δ m / 2)|) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp h_sin_sq).congr
        fun m ↦ by rw [Function.comp_apply, Real.sqrt_sq_eq_abs]
    refine squeeze_zero_norm' ?_ (by simpa using h_sin_half.const_mul Real.pi)
    filter_upwards [eventually_ge_atTop M₀] with m hm
    have hδ_bd := (hM₀ m hm).2.2
    have hhalf : |δ m / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [Real.pi_pos])
    have hj := Real.mul_le_sin (abs_nonneg (δ m / 2)) hhalf
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (hhalf.trans (by linarith [Real.pi_pos])),
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
    rw [Real.norm_eq_abs]
    calc |δ m| = Real.pi * (2 / Real.pi * (|δ m| / 2)) := by field_simp
      _ ≤ Real.pi * |Real.sin (δ m / 2)| := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
  have h_prod_to_0 : Tendsto (fun m : ℕ ↦
      (-1 : ℝ) ^ k₀ * (s m ^ 2 * (2 * (-1 : ℝ) ^ k₀ - 2 * Real.cos (s m) -
        (Real.sin (s m) / s m) * Q₀) + (1 / 4) * Real.cos (s m) * Q₀ ^ 2)) atTop (𝓝 0) := by
    have hs2 := (tendsto_hillDiscriminant_asymptotic hq).comp hs_top
    refine squeeze_zero_norm' ?_ (by simpa [Real.norm_eq_abs] using hs2.norm)
    filter_upwards [eventually_ge_atTop M₀] with m hm
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      (hM₀ m hm).2.1, hΔ m]; simp [Q₀]
  have h_sq_zero : Tendsto (fun m : ℕ ↦
      (2 * s m * Real.sin (δ m / 2) - (Q₀ / 2) * Real.cos (δ m / 2)) ^ 2) atTop (𝓝 0) := by
    have h_sin_half_sq : Tendsto (fun m : ℕ ↦
        (1 / 4 : ℝ) * Q₀ ^ 2 * Real.sin (δ m / 2) ^ 2) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sin.continuousAt.tendsto.comp
        (hδ_zero.div_const 2)).pow 2).const_mul ((1 / 4 : ℝ) * Q₀ ^ 2)
    refine ((h_prod_to_0.add h_sin_half_sq).congr' ?_).mono_right (by simp)
    filter_upwards [eventually_ge_atTop M₀] with m hm
    have hs_pos := (hM₀ m hm).1; obtain ⟨hc, hs⟩ := hcos_shift m
    have h1 := Real.sin_two_mul (δ m / 2); have h2 := Real.cos_two_mul (δ m / 2)
    rw [show 2 * (δ m / 2) = δ m by ring] at h1 h2
    have hid := Real.sin_sq_add_cos_sq (δ m / 2)
    have h_inner : (-1 : ℝ) ^ k₀ * (s m ^ 2 * (2 * (-1 : ℝ) ^ k₀ - 2 * Real.cos (s m) -
          Real.sin (s m) / s m * Q₀) + 1 / 4 * Real.cos (s m) * Q₀ ^ 2) =
        2 * s m ^ 2 * (((-1 : ℝ) ^ k₀) ^ 2 - (-1 : ℝ) ^ k₀ * Real.cos (s m)) -
          s m * ((-1 : ℝ) ^ k₀ * Real.sin (s m)) * Q₀ +
          1 / 4 * ((-1 : ℝ) ^ k₀ * Real.cos (s m)) * Q₀ ^ 2 := by field_simp
    rw [h_inner, hsq_k₀, ← hc, ← hs]
    linear_combination -2 * s m ^ 2 * h2 - 4 * s m ^ 2 * hid - s m * Q₀ * h1 +
      (1 / 4 : ℝ) * Q₀ ^ 2 * (h2 + hid)
  have h_signed_zero : Tendsto (fun m : ℕ ↦
      2 * s m * Real.sin (δ m / 2) - (Q₀ / 2) * Real.cos (δ m / 2)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by
      simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp h_sq_zero).congr
        fun m ↦ by rw [Function.comp_apply, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs])
  have h_cos_half : Tendsto (fun m : ℕ ↦ (Q₀ / 2) * Real.cos (δ m / 2)) atTop (𝓝 (Q₀ / 2)) := by
    simpa using (Real.continuous_cos.continuousAt.tendsto.comp (hδ_zero.div_const 2)).const_mul
      (Q₀ / 2)
  have h_2s_sin : Tendsto (fun m : ℕ ↦ (2 * s m) * Real.sin (δ m / 2)) atTop (𝓝 (Q₀ / 2)) :=
    (h_signed_zero.add h_cos_half).congr' (Eventually.of_forall fun m ↦ by ring) |>.mono_right
      (by simp)
  have h_s_delta : Tendsto (fun m : ℕ ↦ s m * δ m) atTop (𝓝 (Q₀ / 2)) :=
    (tendsto_sin_sub_self_mul (hs_top.const_mul_atTop zero_lt_two) h_2s_sin
      ⟨M₀, fun m hm ↦ ⟨by linarith [(hM₀ m hm).1], by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
          (by linarith [(hM₀ m hm).2.2, Real.pi_pos])⟩⟩).congr fun m ↦ by ring
  have h_ratio_2 : Tendsto (fun m : ℕ ↦ 1 + (N m : ℝ) * Real.pi / s m) atTop (𝓝 2) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - δ m / s m) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_zero.div_atTop hs_top)
    refine (h0.const_add (1 : ℝ)).congr' ?_ |>.mono_right (by norm_num)
    filter_upwards [eventually_ge_atTop M₀] with m hm
    have hs_pos := (hM₀ m hm).1; dsimp only [δ]; field_simp; ring
  have h_prod := h_s_delta.mul h_ratio_2
  rw [show (Q₀ / 2) * 2 = Q₀ by ring] at h_prod
  refine (h_prod.sub (tendsto_const_nhds (x := Q₀))).congr' ?_ |>.mono_right (by simp)
  filter_upwards [eventually_ge_atTop M₀] with m hm
  have hs_pos := (hM₀ m hm).1
  dsimp only [δ, N, Q₀]; rw [← (hM₀ m hm).2.1]; field_simp; ring

/-- **Odd periodic eigenvalue asymptotic**:
`hillPeriodicEig q (2 * m + 1) - (((2 * m + 2) * π)^2 + ∫₀¹ q) → 0`. -/
theorem tendsto_hillPeriodicEig_odd_sub_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun m : ℕ ↦ hillPeriodicEig q (2 * m + 1) -
      ((((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t)) atTop (𝓝 0) :=
  tendsto_eig_bracketed_atTop hq (k₀ := 2) (by norm_num)
    (Eventually.of_forall fun m ↦ (hillDirichletEig_lt_hillPeriodicEig_odd hq m).le)
    (Eventually.of_forall fun m ↦ (hillPeriodicEig_odd_le_hillDirichletEig hq m).trans
      (strictMono_hillDirichletEig hq (by omega)).le)
    (fun m ↦ by rw [hillDiscriminant_hillPeriodicEig hq (2 * m + 1)]; norm_num)

/-- **Even periodic eigenvalue asymptotic**:
`hillPeriodicEig q (2 * m + 2) - (((2 * m + 2) * π)^2 + ∫₀¹ q) → 0`. -/
theorem tendsto_hillPeriodicEig_even_sub_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun m : ℕ ↦ hillPeriodicEig q (2 * m + 2) -
      ((((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t)) atTop (𝓝 0) :=
  tendsto_eig_bracketed_atTop hq (k₀ := 2) (by norm_num)
    (Eventually.of_forall fun m ↦ (strictMono_hillDirichletEig hq (by omega)).le.trans
      (hillDirichletEig_le_hillPeriodicEig_even hq m))
    (Eventually.of_forall fun m ↦ (hillPeriodicEig_even_lt_hillDirichletEig hq m).le)
    (fun m ↦ by rw [hillDiscriminant_hillPeriodicEig hq (2 * m + 2)]; norm_num)

/-- **Even antiperiodic eigenvalue asymptotic**:
`hillAntiperiodicEig q (2 * m) - (((2 * m + 1) * π)^2 + ∫₀¹ q) → 0`. -/
theorem tendsto_hillAntiperiodicEig_even_sub_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun m : ℕ ↦ hillAntiperiodicEig q (2 * m) -
      ((((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t)) atTop (𝓝 0) :=
  tendsto_eig_bracketed_atTop hq (k₀ := 1) (by norm_num)
    (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have h1 := hillDirichletEig_le_hillPeriodicEig_even hq k
      have h2 := hillPeriodicEig_even_lt_hillAntiperiodicEig_even hq k
      rw [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
      exact h1.trans h2.le)
    (Eventually.of_forall fun m ↦ (hillAntiperiodicEig_even_le_hillDirichletEig hq m).trans
      (strictMono_hillDirichletEig hq (by omega)).le)
    (fun m ↦ by rw [hillDiscriminant_hillAntiperiodicEig hq (2 * m)]; norm_num)

/-- **Odd antiperiodic eigenvalue asymptotic**:
`hillAntiperiodicEig q (2 * m + 1) - (((2 * m + 1) * π)^2 + ∫₀¹ q) → 0`. -/
theorem tendsto_hillAntiperiodicEig_odd_sub_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun m : ℕ ↦ hillAntiperiodicEig q (2 * m + 1) -
      ((((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t)) atTop (𝓝 0) :=
  tendsto_eig_bracketed_atTop hq (k₀ := 1) (by norm_num)
    (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact ((strictMono_hillDirichletEig hq).monotone (by omega : 2 * m + 1 - 2 ≤ 2 * m)).trans
        (hillDirichletEig_le_hillAntiperiodicEig_odd hq m))
    (Eventually.of_forall fun m ↦ (hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd hq m).le.trans
      (hillPeriodicEig_odd_le_hillDirichletEig hq m))
    (fun m ↦ by rw [hillDiscriminant_hillAntiperiodicEig hq (2 * m + 1)]; norm_num)

/-- **Vanishing of instability gap lengths**: `hillGapLength q n → 0` as `n → ∞`. -/
theorem tendsto_hillGapLength_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (hillGapLength q) atTop (𝓝 0) := by
  have hodd : Tendsto (fun m : ℕ ↦ hillGapLength q (2 * m + 1)) atTop (𝓝 0) := by
    have h := (tendsto_hillAntiperiodicEig_odd_sub_atTop hq).sub
      (tendsto_hillAntiperiodicEig_even_sub_atTop hq)
    rw [sub_self] at h
    exact h.congr fun m ↦ by rw [hillGapLength_odd]; ring
  have heven : Tendsto (fun m : ℕ ↦ hillGapLength q (2 * m + 2)) atTop (𝓝 0) := by
    have h := (tendsto_hillPeriodicEig_even_sub_atTop hq).sub
      (tendsto_hillPeriodicEig_odd_sub_atTop hq)
    rw [sub_self] at h
    exact h.congr fun m ↦ by rw [hillGapLength_even]; ring
  rw [Metric.tendsto_atTop] at hodd heven ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hodd ε hε
  obtain ⟨M₂, hM₂⟩ := heven ε hε
  refine ⟨2 * max M₁ M₂ + 1, fun n hn ↦ ?_⟩
  rcases n with _ | n'
  · omega
  · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
    · exact hM₁ m (by omega)
    · exact hM₂ m (by omega)

end EigenvalueAsymptotics

/-! ### 4. Non-Resonant Spectral Separation Lower Bounds -/

section SpectralSeparation

/-- Algebraic separation bound for `|k * (N - k)|` (`N ≥ 1`, `k ≠ 0`, `k ≠ N`):
`((N : ℝ) - 1) ≤ |k * (N - k)|`. -/
theorem abs_mul_sub_ge_sub_one {N : ℕ} (hN : 1 ≤ N) {k : ℤ} (hk0 : k ≠ 0) (hkN : k ≠ N) :
    ((N : ℝ) - 1) ≤ |(k : ℝ) * ((N : ℝ) - k)| := by
  have hint : (N : ℤ) - 1 ≤ |k * ((N : ℤ) - k)| := by
    rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · have h1 : (1 : ℤ) ≤ -k := by omega
      have h2 : (N : ℤ) + 1 ≤ (N : ℤ) - k := by omega
      have hprod : (N : ℤ) + 1 ≤ (-k) * ((N : ℤ) - k) := by nlinarith
      rw [abs_of_neg (by nlinarith)]; linarith
    · rcases lt_or_gt_of_ne hkN with hk_lt | hk_gt
      · have h1 : (1 : ℤ) ≤ k := by omega
        have h2 : (1 : ℤ) ≤ (N : ℤ) - k := by omega
        have h3 : 0 ≤ (k - 1) * ((N : ℤ) - k - 1) := by nlinarith
        rw [abs_of_pos (by nlinarith)]; linarith
      · have h1 : (N : ℤ) + 1 ≤ k := by omega
        have h2 : (1 : ℤ) ≤ k - (N : ℤ) := by omega
        have hprod : (N : ℤ) + 1 ≤ k * (k - (N : ℤ)) := by nlinarith
        rw [abs_of_neg (by nlinarith)]; linarith
  have hreal : (((N : ℤ) - 1 : ℤ) : ℝ) ≤ (|k * ((N : ℤ) - k)| : ℝ) := by exact_mod_cast hint
  push_cast at hreal; exact hreal

/-- Non-resonant spectral separation lower bound when `|λ - (N π)²| ≤ c`:
`(π² / 2) * |(k : ℝ) * (N - k)| ≤ |λ - ((N - k) π)²|` whenever `k ≠ 0, 2N` and `N` is large. -/
theorem abs_sub_shift_sq_pi_ge {N : ℕ} (hN : 1 ≤ N) {lam c : ℝ} (_hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ Real.pi ^ 2 * ((N : ℝ) - 1)) {k : ℤ} (hk0 : k ≠ 0) (hk2N : k ≠ 2 * N) :
    (Real.pi ^ 2 / 2) * |(k : ℝ) * (2 * (N : ℝ) - k)| ≤
      |lam - (((N : ℝ) - k) * Real.pi) ^ 2| := by
  have hdiff_eq : ((N : ℝ) * Real.pi) ^ 2 - (((N : ℝ) - k) * Real.pi) ^ 2 =
      Real.pi ^ 2 * ((k : ℝ) * (2 * (N : ℝ) - k)) := by ring
  have h2N := abs_mul_sub_ge_sub_one (N := 2 * N) (by omega) hk0 (by exact_mod_cast hk2N)
  push_cast at h2N
  have h1 : ((N : ℝ) - 1) ≤ |(k : ℝ) * (2 * (N : ℝ) - k)| := by linarith
  have hc_half : c ≤ (Real.pi ^ 2 / 2) * |(k : ℝ) * (2 * (N : ℝ) - k)| :=
    (by linarith : c ≤ (Real.pi ^ 2 / 2) * ((N : ℝ) - 1)).trans (by gcongr)
  have htri : |((N : ℝ) * Real.pi) ^ 2 - (((N : ℝ) - k) * Real.pi) ^ 2| -
      |lam - ((N : ℝ) * Real.pi) ^ 2| ≤ |lam - (((N : ℝ) - k) * Real.pi) ^ 2| := by
    have h := abs_sub_abs_le_abs_sub (((N : ℝ) * Real.pi) ^ 2 - (((N : ℝ) - k) * Real.pi) ^ 2)
      (((N : ℝ) * Real.pi) ^ 2 - lam)
    rw [show (((N : ℝ) * Real.pi) ^ 2 - (((N : ℝ) - k) * Real.pi) ^ 2) -
        (((N : ℝ) * Real.pi) ^ 2 - lam) = lam - (((N : ℝ) - k) * Real.pi) ^ 2 by ring,
      abs_sub_comm (((N : ℝ) * Real.pi) ^ 2) lam] at h
    linarith
  rw [hdiff_eq, abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos)] at htri
  linarith

/-- Strict spectral separation: for `k ≠ 0, 2N`, the non-resonant denominator strictly dominates
`|λ - (N π)²|` once `2 |λ - (N π)²| < (π² / 2) (2N - 1)`. -/
theorem abs_mul_sub_lt_abs_sub_shift_sq_pi {N : ℕ} (hN : 1 ≤ N) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi) ^ 2| ≤ c)
    (hc_bd : 4 * c < Real.pi ^ 2 * ((N : ℝ) - 1)) {k : ℤ} (hk0 : k ≠ 0) (hk2N : k ≠ 2 * N) :
    |lam - ((N : ℝ) * Real.pi) ^ 2| < |lam - (((N : ℝ) - k) * Real.pi) ^ 2| := by
  have hge := abs_sub_shift_sq_pi_ge hN hc hlam (by linarith) hk0 hk2N
  have h2N := abs_mul_sub_ge_sub_one (N := 2 * N) (by omega) hk0 (by exact_mod_cast hk2N)
  push_cast at h2N
  have hN1 : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  have h1 : ((N : ℝ) - 1) ≤ |(k : ℝ) * (2 * (N : ℝ) - k)| := by linarith
  have hc_lt : c < (Real.pi ^ 2 / 2) * |(k : ℝ) * (2 * (N : ℝ) - k)| :=
    calc c < (Real.pi ^ 2 / 4) * ((N : ℝ) - 1) := by linarith
      _ ≤ (Real.pi ^ 2 / 2) * ((N : ℝ) - 1) := by nlinarith [sq_pos_of_pos Real.pi_pos]
      _ ≤ (Real.pi ^ 2 / 2) * |(k : ℝ) * (2 * (N : ℝ) - k)| := by gcongr
  linarith

end SpectralSeparation

end ODE
