module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth Compactly Supported Averaging Kernels and Oscillatory Damping Factors

Smooth compactly supported temporal averaging kernels and their high-frequency Fourier damping
estimates:

1. **Normalized smooth bump kernel `avgBump`**: constructed from `expNegInvGlue (1 / 4 - s ^ 2)`
   (`avgBumpRaw`), equal to `ρ₀⁻¹ exp (((s - 1/2)(s + 1/2))⁻¹)` on `(-1 / 2, 1 / 2)` and `0`
   outside, with positivity on `(-1 / 2, 1 / 2)`, evenness (`avgBump_even`), `C^∞` regularity
   (`contDiff_avgBump`), unit total integral (`integral_avgBump`, `integral_scaled_avgBump`), and
   vanishing boundary derivatives of every order (`iteratedDeriv_avgBump_boundary`).
2. **Oscillatory damping factor `avgDamping`**: the complex kernel integral
   `δ(ω, η) = η⁻¹ ∫_{-η/2}^{η/2} ρ(s / η) exp (i ω s) ds` (`1` for `η ≤ 0`), proving unit bound
   `‖avgDamping ω η‖ ≤ 1` (`norm_avgDamping_le_one`), `avgDamping 0 η = 1`, evenness and reality
   (`avgDamping_neg_freq`, `avgDamping_conj_eq`), and arbitrary-order decay
   `‖avgDamping ω η‖ ≤ avgDampingConst k / (|ω| * η) ^ k` (`norm_avgDamping_le_pow`) by repeated
   integration by parts.

## Main declarations

- `NumericalAnalysis.avgBumpRaw`, `NumericalAnalysis.avgBumpMass`, `NumericalAnalysis.avgBump`,
  `NumericalAnalysis.integral_avgBump`, `NumericalAnalysis.integral_scaled_avgBump`,
  `NumericalAnalysis.iteratedDeriv_avgBump_boundary`.
- `NumericalAnalysis.avgDamping`, `NumericalAnalysis.avgDamping_eq_normalized`,
  `NumericalAnalysis.norm_avgDamping_le_one`, `NumericalAnalysis.avgDamping_zero_freq`,
  `NumericalAnalysis.avgDamping_neg_freq`, `NumericalAnalysis.avgDamping_conj_eq`,
  `NumericalAnalysis.avgDampingConst`, `NumericalAnalysis.norm_avgDamping_le_pow`.

## References

* Juliane Rosemeier, Terry Haut, Beth Wingate, *Multi-level Parareal algorithm with Averaging
  for Oscillatory Problems*, arXiv:2211.17239 (2022) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace NumericalAnalysis

/-! ### Part 1: Smooth Compactly Supported Filter Kernel -/

section BumpKernel

/-- Unnormalized smooth bump kernel `s ↦ expNegInvGlue (1 / 4 - s ^ 2)`, equal to
`exp (1 / ((s - 1 / 2) * (s + 1 / 2)))` on `(-1 / 2, 1 / 2)` and `0` outside. -/
@[expose]
public noncomputable def avgBumpRaw (s : ℝ) : ℝ := expNegInvGlue (1 / 4 - s ^ 2)

public lemma avgBumpRaw_def (s : ℝ) : avgBumpRaw s = expNegInvGlue (1 / 4 - s ^ 2) := rfl

public lemma avgBumpRaw_nonneg (s : ℝ) : 0 ≤ avgBumpRaw s := expNegInvGlue.nonneg _

public lemma avgBumpRaw_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 2 ≤ |s|) : avgBumpRaw s = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  have hsq : (1 / 4 : ℝ) ≤ s ^ 2 := by
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ |s| ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
      _ = s ^ 2 := sq_abs s
  linarith

public lemma avgBumpRaw_pos_of_abs_lt {s : ℝ} (hs : |s| < 1 / 2) : 0 < avgBumpRaw s := by
  refine expNegInvGlue.pos_of_pos ?_
  have hsq : s ^ 2 < 1 / 4 := by
    calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      _ < (1 / 2) ^ 2 := pow_lt_pow_left₀ hs (abs_nonneg s) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith

public lemma avgBumpRaw_even (s : ℝ) : avgBumpRaw (-s) = avgBumpRaw s := by
  simp [avgBumpRaw_def]

public lemma avgBumpRaw_eq_exp_of_abs_lt {s : ℝ} (hs : |s| < 1 / 2) :
    avgBumpRaw s = Real.exp (1 / ((s - 1 / 2) * (s + 1 / 2))) := by
  have hsq : s ^ 2 < 1 / 4 := by
    calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      _ < (1 / 2) ^ 2 := pow_lt_pow_left₀ hs (abs_nonneg s) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hpos : 0 < 1 / 4 - s ^ 2 := by linarith
  simp only [avgBumpRaw_def, expNegInvGlue, hpos.not_ge, ↓reduceIte]
  congr 1
  rw [one_div, ← inv_neg]
  ring

@[fun_prop]
public theorem contDiff_avgBumpRaw {n : ℕ∞} : ContDiff ℝ n avgBumpRaw :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

@[fun_prop]
public theorem continuous_avgBumpRaw : Continuous avgBumpRaw :=
  (contDiff_avgBumpRaw (n := 0)).continuous

/-- Normalization mass `∫ s in (-1 / 2)..(1 / 2), avgBumpRaw s` of `avgBumpRaw`. -/
@[expose]
public noncomputable def avgBumpMass : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), avgBumpRaw s

public lemma avgBumpMass_def : avgBumpMass = ∫ s in (-1 / 2 : ℝ)..(1 / 2), avgBumpRaw s := rfl

public theorem avgBumpMass_pos : 0 < avgBumpMass := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_avgBumpRaw.intervalIntegrable _ _) (fun x hx ↦ ?_) (by norm_num)
  exact avgBumpRaw_pos_of_abs_lt (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- Normalized smooth compactly supported averaging kernel `ρ(s)` on `(-1 / 2, 1 / 2)`. -/
@[expose]
public noncomputable def avgBump (s : ℝ) : ℝ := avgBumpMass⁻¹ * avgBumpRaw s

public lemma avgBump_def (s : ℝ) : avgBump s = avgBumpMass⁻¹ * avgBumpRaw s := rfl

public theorem avgBump_nonneg (s : ℝ) : 0 ≤ avgBump s :=
  mul_nonneg (inv_nonneg.mpr avgBumpMass_pos.le) (avgBumpRaw_nonneg s)

public theorem avgBump_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 2 ≤ |s|) : avgBump s = 0 := by
  rw [avgBump_def, avgBumpRaw_eq_zero_of_abs_ge hs, mul_zero]

public theorem avgBump_pos_of_abs_lt {s : ℝ} (hs : |s| < 1 / 2) : 0 < avgBump s :=
  mul_pos (inv_pos.mpr avgBumpMass_pos) (avgBumpRaw_pos_of_abs_lt hs)

@[simp, grind =]
public theorem avgBump_even (s : ℝ) : avgBump (-s) = avgBump s := by
  simp [avgBump_def, avgBumpRaw_even]

@[fun_prop]
public theorem contDiff_avgBump {n : ℕ∞} : ContDiff ℝ n avgBump :=
  contDiff_const.mul contDiff_avgBumpRaw

@[fun_prop]
public theorem continuous_avgBump : Continuous avgBump :=
  (contDiff_avgBump (n := 0)).continuous

/-- Unit total integral `∫ s in (-1 / 2)..(1 / 2), avgBump s = 1`. -/
public theorem integral_avgBump : ∫ s in (-1 / 2 : ℝ)..(1 / 2), avgBump s = 1 := by
  simp only [avgBump_def, intervalIntegral.integral_const_mul, ← avgBumpMass_def]
  exact inv_mul_cancel₀ avgBumpMass_pos.ne'

/-- Scaled unit-mass identity `(1 / η) * ∫ s in (-η / 2)..(η / 2), avgBump (s / η) = 1`
for any `0 < η`. -/
public theorem integral_scaled_avgBump {η : ℝ} (hη : 0 < η) :
    (1 / η) * ∫ s in (-η / 2)..(η / 2), avgBump (s / η) = 1 := by
  have hsub : ∫ s in (-η / 2)..(η / 2), avgBump (s / η) =
      η * ∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u := by
    have h := intervalIntegral.integral_comp_div (f := avgBump) hη.ne'
      (a := -η / 2) (b := η / 2)
    rw [show (-η / 2) / η = (-1 / 2 : ℝ) by field_simp [hη.ne'],
      show (η / 2) / η = (1 / 2 : ℝ) by field_simp [hη.ne'], smul_eq_mul] at h
    exact h
  rw [hsub, integral_avgBump, mul_one, one_div, inv_mul_cancel₀ hη.ne']

/-- Every derivative of `avgBump` vanishes at the support endpoints `±1 / 2`. -/
public theorem iteratedDeriv_avgBump_boundary (k : ℕ) :
    iteratedDeriv k avgBump (-1 / 2) = 0 ∧ iteratedDeriv k avgBump (1 / 2) = 0 := by
  have hcont : Continuous (iteratedDeriv k avgBump) :=
    (contDiff_avgBump (n := (⊤ : ℕ∞))).continuous_iteratedDeriv (m := k) (mod_cast le_top)
  have hzero_on : ∀ {x : ℝ}, 1 / 2 < |x| → iteratedDeriv k avgBump x = 0 := by
    intro x hx
    have hnhds : avgBump =ᶠ[𝓝 x] 0 := by
      have hmem : {y : ℝ | 1 / 2 < |y|} ∈ 𝓝 x :=
        isOpen_lt continuous_const continuous_abs |>.mem_nhds hx
      refine Eventually.mono hmem fun y hy ↦ avgBump_eq_zero_of_abs_ge hy.le
    simpa using hnhds.iteratedDeriv_eq k
  refine ⟨?_, ?_⟩
  · have hleft : Tendsto (iteratedDeriv k avgBump) (𝓝[<] (-1 / 2 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' <| Eventually.mono self_mem_nhdsWithin fun x hx ↦
        (hzero_on (by
          have hx' : x < -1 / 2 := hx
          rw [abs_of_neg (by linarith)]; linarith)).symm
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hleft
  · have hright : Tendsto (iteratedDeriv k avgBump) (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' <| Eventually.mono self_mem_nhdsWithin fun x hx ↦
        (hzero_on (by
          have hx' : 1 / 2 < x := hx
          rw [abs_of_pos (by linarith)]; linarith)).symm
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hright

end BumpKernel

/-! ### Part 2: High-Frequency Oscillatory Damping Factor -/

section OscillatoryDamping

/-- Smooth-window oscillatory damping factor
`η⁻¹ ∫_{-η/2}^{η/2} ρ(s / η) exp (i ω s) ds` for `0 < η`, and `1` for `η ≤ 0`. -/
@[expose]
public noncomputable def avgDamping (ω η : ℝ) : ℂ :=
  if 0 < η then
    (1 / (η : ℂ)) *
      ∫ s in (-η / 2)..(η / 2),
        (avgBump (s / η) : ℂ) * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))
  else 1

public lemma avgDamping_def (ω η : ℝ) :
    avgDamping ω η =
      if 0 < η then
        (1 / (η : ℂ)) *
          ∫ s in (-η / 2)..(η / 2),
            (avgBump (s / η) : ℂ) * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))
      else 1 := rfl

/-- Normalized coordinate representation of `avgDamping ω η` on `[-1 / 2, 1 / 2]` for `0 < η`. -/
public theorem avgDamping_eq_normalized {ω η : ℝ} (hη : 0 < η) :
    avgDamping ω η =
      ∫ σ in (-1 / 2 : ℝ)..(1 / 2),
        (avgBump σ : ℂ) * Complex.exp (Complex.I * ((ω * η * σ : ℝ) : ℂ)) := by
  simp only [avgDamping_def, hη, ↓reduceIte]
  let g : ℝ → ℂ := fun u ↦ (avgBump u : ℂ) * Complex.exp (Complex.I * ((ω * η * u : ℝ) : ℂ))
  have hcomp := intervalIntegral.integral_comp_div (f := g) hη.ne' (a := -η / 2) (b := η / 2)
  have harg : ∀ s : ℝ, g (s / η) =
      (avgBump (s / η) : ℂ) * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)) := fun s ↦ by
    dsimp only [g]
    rw [show ω * η * (s / η) = ω * s by field_simp [hη.ne']]
  simp only [harg] at hcomp
  rw [show (-η / 2) / η = (-1 / 2 : ℝ) by field_simp [hη.ne'],
    show (η / 2) / η = (1 / 2 : ℝ) by field_simp [hη.ne']] at hcomp
  rw [hcomp, Complex.real_smul, ← mul_assoc, one_div,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hη.ne'), one_mul]

/-- Universal unit bound `‖avgDamping ω η‖ ≤ 1`. -/
public theorem norm_avgDamping_le_one (ω η : ℝ) : ‖avgDamping ω η‖ ≤ 1 := by
  by_cases hη : 0 < η
  · rw [avgDamping_eq_normalized hη]
    have hle : ∀ σ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        ‖(avgBump σ : ℂ) * Complex.exp (Complex.I * ((ω * η * σ : ℝ) : ℂ))‖ ≤ avgBump σ := by
      intro σ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (avgBump_nonneg σ),
        show Complex.I * ((ω * η * σ : ℝ) : ℂ) = ((ω * η * σ : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hbound : IntervalIntegrable avgBump volume (-1 / 2 : ℝ) (1 / 2) :=
      continuous_avgBump.intervalIntegrable _ _
    have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num) (Eventually.of_forall hle) hbound
    exact hint.trans_eq (by simpa [one_div] using integral_avgBump)
  · simp only [avgDamping_def, hη, ↓reduceIte, norm_one, le_refl]

/-- Zero-frequency evaluation `avgDamping 0 η = 1`. -/
@[simp]
public theorem avgDamping_zero_freq (η : ℝ) : avgDamping 0 η = 1 := by
  by_cases hη : 0 < η
  · rw [avgDamping_eq_normalized hη]
    have hrew : (fun σ : ℝ ↦
        (avgBump σ : ℂ) * Complex.exp (Complex.I * ((0 * η * σ : ℝ) : ℂ))) =
        fun σ : ℝ ↦ ((avgBump σ : ℝ) : ℂ) := by
      ext σ; simp
    rw [hrew, intervalIntegral.integral_ofReal, integral_avgBump, Complex.ofReal_one]
  · simp only [avgDamping_def, hη, ↓reduceIte]

/-- Frequency-reflection symmetry `avgDamping (-ω) η = avgDamping ω η`. -/
public theorem avgDamping_neg_freq (ω η : ℝ) : avgDamping (-ω) η = avgDamping ω η := by
  by_cases hη : 0 < η
  · rw [avgDamping_eq_normalized hη, avgDamping_eq_normalized hη]
    have hcomp := @intervalIntegral.integral_comp_neg ℂ _ _ (-1 / 2 : ℝ) (1 / 2)
      (fun σ : ℝ ↦ (avgBump σ : ℂ) * Complex.exp (Complex.I * ((ω * η * σ : ℝ) : ℂ)))
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hcomp
    calc ∫ σ in (-1 / 2 : ℝ)..(1 / 2),
            (avgBump σ : ℂ) * Complex.exp (Complex.I * ((-ω * η * σ : ℝ) : ℂ))
        = ∫ σ in (-1 / 2 : ℝ)..(1 / 2),
            (avgBump (-σ) : ℂ) * Complex.exp (Complex.I * ((ω * η * (-σ) : ℝ) : ℂ)) := by
          refine intervalIntegral.integral_congr fun σ _ ↦ ?_
          rw [avgBump_even]; congr 3; push_cast; ring
      _ = ∫ σ in (-1 / 2 : ℝ)..(1 / 2),
            (avgBump σ : ℂ) * Complex.exp (Complex.I * ((ω * η * σ : ℝ) : ℂ)) := hcomp
  · simp [avgDamping_def, hη]

/-- Reality of the oscillatory damping factor: `starRingEnd ℂ (avgDamping ω η) = avgDamping ω η`. -/
public theorem avgDamping_conj_eq (ω η : ℝ) :
    starRingEnd ℂ (avgDamping ω η) = avgDamping ω η := by
  by_cases hη : 0 < η
  · nth_rw 1 [← avgDamping_neg_freq ω η]
    rw [avgDamping_eq_normalized hη, avgDamping_eq_normalized hη,
      ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
    congr 2; push_cast; ring
  · simp [avgDamping_def, hη]

/-- Integration-by-parts constant `∫ σ in (-1 / 2)..(1 / 2), ‖iteratedDeriv k avgBump σ‖`
controlling order-`k` high-frequency damping. -/
@[expose]
public noncomputable def avgDampingConst (k : ℕ) : ℝ :=
  ∫ σ in (-1 / 2 : ℝ)..(1 / 2), ‖iteratedDeriv k avgBump σ‖

public lemma avgDampingConst_nonneg (k : ℕ) : 0 ≤ avgDampingConst k :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _

private lemma hasDerivAt_iteratedDeriv_avgBump (k : ℕ) (σ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.ofReal (iteratedDeriv k avgBump x))
      (Complex.ofReal (iteratedDeriv (k + 1) avgBump σ)) σ := by
  have hcd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) avgBump := contDiff_avgBump
  have hdiff : Differentiable ℝ (iteratedDeriv k avgBump) :=
    (contDiff_nat_iff_iteratedDeriv.mp (by exact_mod_cast hcd)).2 k (Nat.lt_succ_self k)
  have hd : HasDerivAt (iteratedDeriv k avgBump) (iteratedDeriv (k + 1) avgBump σ) σ := by
    rw [iteratedDeriv_succ]; exact (hdiff σ).hasDerivAt
  exact hd.ofReal_comp

private lemma avgDamping_ibp_iter (k : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    ∫ σ in (-1 / 2 : ℝ)..(1 / 2),
        (avgBump σ : ℂ) * Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ)) =
      (-(Complex.I * (θ : ℂ))⁻¹) ^ k *
        ∫ σ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.ofReal (iteratedDeriv k avgBump σ) *
            Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, pow_succ, mul_assoc]
    congr 1
    let c : ℂ := Complex.I * (θ : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
    let u : ℝ → ℂ := fun σ ↦ Complex.ofReal (iteratedDeriv k avgBump σ)
    let u' : ℝ → ℂ := fun σ ↦ Complex.ofReal (iteratedDeriv (k + 1) avgBump σ)
    let v : ℝ → ℂ := fun σ ↦ c⁻¹ * Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ))
    let v' : ℝ → ℂ := fun σ ↦ Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ))
    have hu : ∀ σ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt u (u' σ) σ :=
      fun σ _ ↦ hasDerivAt_iteratedDeriv_avgBump k σ
    have hv : ∀ σ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt v (v' σ) σ := by
      intro σ _
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * ((θ * x : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ)) * (Complex.I * (θ : ℂ))) σ := by
        have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * ((θ * x : ℝ) : ℂ))
            (Complex.I * (θ : ℂ)) σ := by
          have := ((hasDerivAt_id' σ).const_mul θ).ofReal_comp.const_mul Complex.I
          simpa using this
        exact hlin.cexp
      convert hexp.const_mul c⁻¹ using 1
      dsimp only [v', c]; rw [mul_left_comm, inv_mul_cancel₀ hc, mul_one]
    have hcont_k1 : Continuous (iteratedDeriv (k + 1) avgBump) :=
      (contDiff_avgBump (n := (⊤ : ℕ∞))).continuous_iteratedDeriv (m := k + 1) (mod_cast le_top)
    have hu' : IntervalIntegrable u' volume (-1 / 2 : ℝ) (1 / 2) :=
      (Complex.continuous_ofReal.comp hcont_k1).intervalIntegrable _ _
    have hv' : IntervalIntegrable v' volume (-1 / 2 : ℝ) (1 / 2) := by
      have : Continuous v' := by dsimp only [v']; fun_prop
      exact this.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hbd := iteratedDeriv_avgBump_boundary k
    have hbd1 : u (1 / 2) = 0 := by dsimp only [u]; rw [hbd.2, Complex.ofReal_zero]
    have hbd0 : u (-1 / 2) = 0 := by dsimp only [u]; rw [hbd.1, Complex.ofReal_zero]
    rw [hbd1, hbd0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hrew : (fun σ ↦ u' σ * v σ) =
        fun σ ↦ c⁻¹ * (u' σ * Complex.exp (Complex.I * ((θ * σ : ℝ) : ℂ))) := by
      ext σ; dsimp only [v]; ring
    rw [hrew, intervalIntegral.integral_const_mul] at hibp
    calc ∫ x in (-1 / 2 : ℝ)..(1 / 2), u x * v' x
        = -(c⁻¹ * ∫ x in (-1 / 2 : ℝ)..(1 / 2),
            u' x * Complex.exp (Complex.I * ((θ * x : ℝ) : ℂ))) := hibp
      _ = -(Complex.I * (θ : ℂ))⁻¹ *
            ∫ x in (-1 / 2 : ℝ)..(1 / 2),
              Complex.ofReal (iteratedDeriv (k + 1) avgBump x) *
                Complex.exp (Complex.I * ((θ * x : ℝ) : ℂ)) := by
          dsimp only [u', c]; ring

/-- Super-polynomial decay bound `‖avgDamping ω η‖ ≤ avgDampingConst k / (|ω| * η) ^ k`
for all `k : ℕ`, `ω ≠ 0`, and `0 < η`. -/
public theorem norm_avgDamping_le_pow {ω η : ℝ} (hω : ω ≠ 0) (hη : 0 < η) (k : ℕ) :
    ‖avgDamping ω η‖ ≤ avgDampingConst k / (|ω| * η) ^ k := by
  have hθ : ω * η ≠ 0 := mul_ne_zero hω hη.ne'
  rw [avgDamping_eq_normalized hη, avgDamping_ibp_iter k hθ, norm_mul, norm_pow, norm_neg,
    norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos hη, inv_pow, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by positivity) k)
  have hcont_k : Continuous (iteratedDeriv k avgBump) :=
    (contDiff_avgBump (n := (⊤ : ℕ∞))).continuous_iteratedDeriv (m := k) (mod_cast le_top)
  have hle : ∀ σ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      ‖Complex.ofReal (iteratedDeriv k avgBump σ) *
          Complex.exp (Complex.I * ((ω * η * σ : ℝ) : ℂ))‖ ≤
        ‖iteratedDeriv k avgBump σ‖ := by
    intro σ _
    rw [norm_mul, Complex.norm_real,
      show Complex.I * ((ω * η * σ : ℝ) : ℂ) = ((ω * η * σ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  exact intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num) (Eventually.of_forall hle)
    (hcont_k.norm.intervalIntegrable _ _)

end OscillatoryDamping

end NumericalAnalysis
