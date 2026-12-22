/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hill.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory Prüfer Phase for Hill Equations

Carathéodory Prüfer phase `α(q, lam, x)` and polar amplitude-phase representation for the Hill
equation `-y'' + q(x) y = λ y` with real integrable potential `q ∈ L¹([0, 1])`:

1. **Carathéodory Prüfer phase**: `ODE.hillPruferRhs`, `ODE.hillPruferAngle`, spatial continuity
   and absolute continuity, polar reconstruction of `(hillPhi q lam, hillPhiDeriv q lam)` with
   positive amplitude `ODE.hillPruferAmp`, and zero characterization
   `ODE.hillPhi_eq_zero_iff_hillPruferAngle`.
2. **Upward crossing, `λ`-monotonicity, and low-`λ` bound**: strict upward crossing at every
   `k * π` (`ODE.hillPruferAngle_gt_mul_pi_of_ge`), positivity `0 < hillPruferAngle q lam x` for
   `x ∈ (0, 1]`, parameter continuity and strict monotonicity (`ODE.continuous_hillPruferAngle`,
   `ODE.strictMono_hillPruferAngle`), and sub-`π` bound below `-(∫₀¹ |q|)²`
   (`ODE.hillPruferAngle_lt_pi_of_lt`).

## Main declarations

* `ODE.hillPruferRhs`, `ODE.hillPruferAngle`, `ODE.hillPruferAmp`,
  `ODE.hillPruferAngle_zero`, `ODE.continuousOn_hillPruferAngle`,
  `ODE.absolutelyContinuousOnInterval_hillPruferAngle`, `ODE.hillPruferAngle_eq_integral`,
  `ODE.ae_hasDerivAt_hillPruferAngle`, `ODE.hillPhi_sq_add_deriv_sq_pos`, `ODE.hillPruferAmp_pos`,
  `ODE.hillPhi_eq_polar`, `ODE.hillPhiDeriv_eq_polar`,
  `ODE.hillPhi_eq_zero_iff_sin_hillPruferAngle`, `ODE.hillPhi_eq_zero_iff_hillPruferAngle`.
* `ODE.hillPruferAngle_gt_mul_pi_of_ge`, `ODE.hillPruferAngle_pos`,
  `ODE.strictMono_hillPruferAngle_at`, `ODE.strictMono_hillPruferAngle`,
  `ODE.continuous_hillPruferAngle`, `ODE.hillPruferAngle_lt_pi_of_lt`.

## References

* Alp Arslan Kıraç, *Some inverse problems associated with Hill operator*, arXiv:1504.06547
  (2015) (source licensed under CC-PDDC).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

section Helpers

private lemma sin_sq_sub_sin_sq_eq (α β : ℝ) :
    Real.sin α ^ 2 - Real.sin β ^ 2 = Real.sin (α + β) * Real.sin (α - β) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination Real.sin β ^ 2 * Real.cos_sq_add_sin_sq α -
    Real.sin α ^ 2 * Real.cos_sq_add_sin_sq β

private lemma abs_sin_sq_sub_sin_sq_le (α β : ℝ) :
    |Real.sin α ^ 2 - Real.sin β ^ 2| ≤ |α - β| := by
  rw [sin_sq_sub_sin_sq_eq, abs_mul]
  have h1 : |Real.sin (α + β)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (α - β)| ≤ |α - β| := by
    simpa using Real.abs_sin_sub_sin_le (α - β) 0
  calc |Real.sin (α + β)| * |Real.sin (α - β)|
      ≤ 1 * |α - β| := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = |α - β| := one_mul _

private lemma cos_sq_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    Real.cos (θ + (k : ℝ) * Real.pi) ^ 2 = Real.cos θ ^ 2 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, neg_sq, ih]
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, Real.cos_sub_pi, neg_sq, ih]

private lemma sin_sq_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    Real.sin (θ + (k : ℝ) * Real.pi) ^ 2 = Real.sin θ ^ 2 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, neg_sq, ih]
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, Real.sin_sub_pi, neg_sq, ih]

private lemma one_half_le_cos_sq_of_abs_sub_le {x : ℝ} {k : ℤ}
    (hx : |x - (k : ℝ) * Real.pi| ≤ Real.pi / 4) : 1 / 2 ≤ Real.cos x ^ 2 := by
  have hcos : Real.cos x ^ 2 = Real.cos (x - (k : ℝ) * Real.pi) ^ 2 := by
    simpa [sub_add_cancel] using cos_sq_add_int_mul_pi (x - (k : ℝ) * Real.pi) k
  rw [hcos, ← Real.cos_abs (x - (k : ℝ) * Real.pi)]
  have hpi4 : |x - (k : ℝ) * Real.pi| ∈ Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg _, hx.trans (by linarith [Real.pi_pos])⟩
  have hpi4_mem : Real.pi / 4 ∈ Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hle : Real.cos (Real.pi / 4) ≤ Real.cos |x - (k : ℝ) * Real.pi| :=
    Real.strictAntiOn_cos.antitoneOn hpi4 hpi4_mem hx
  have hpos : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  calc 1 / 2 = (Real.sqrt 2 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    _ = Real.cos (Real.pi / 4) ^ 2 := by rw [Real.cos_pi_div_four]
    _ ≤ Real.cos |x - (k : ℝ) * Real.pi| ^ 2 := by nlinarith

private lemma sin_sq_le_sub_sq {x : ℝ} (k : ℤ) :
    Real.sin x ^ 2 ≤ (x - (k : ℝ) * Real.pi) ^ 2 := by
  have hsin : Real.sin x ^ 2 = Real.sin (x - (k : ℝ) * Real.pi) ^ 2 := by
    simpa [sub_add_cancel] using sin_sq_add_int_mul_pi (x - (k : ℝ) * Real.pi) k
  have hle : |Real.sin (x - (k : ℝ) * Real.pi)| ≤ |x - (k : ℝ) * Real.pi| := by
    simpa using Real.abs_sin_sub_sin_le (x - (k : ℝ) * Real.pi) 0
  rw [hsin, ← sq_abs (Real.sin _), ← sq_abs (x - (k : ℝ) * Real.pi)]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

private lemma integral_sub_abs_small_of_mem_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Icc a b)) {c : ℝ} (hc : c ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, |t - c| ≤ δ → |∫ s in c..t, f s| ≤ ε := by
  have hfi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf
  have hcont : ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hab])
    rwa [uIcc_of_le hab] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont c hc ε hε
  refine ⟨δ / 2, by positivity, fun t ht htd ↦ ?_⟩
  have hdist : dist t c < δ := by rw [Real.dist_eq]; linarith
  have hdiff : dist (∫ s in a..t, f s) (∫ s in a..c, f s) < ε := hball t ht hdist
  have hadd : ∫ s in c..t, f s = (∫ s in a..t, f s) - ∫ s in a..c, f s := by
    have h1 := hfi.mono_set (uIcc_subset_uIcc (a₁ := c) (b₁ := t)
      (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]))
    have h2 := hfi.mono_set (uIcc_subset_uIcc (a₁ := a) (b₁ := c)
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab) (by rwa [uIcc_of_le hab]))
    linarith [intervalIntegral.integral_add_adjacent_intervals h2 h1]
  rw [hadd]
  exact (Real.dist_eq _ _ ▸ hdiff).le

end Helpers

/-! ### 1. Carathéodory Prüfer Phase and Polar Representation -/

section PruferPhase

/-- Right-hand side of the Carathéodory Prüfer angle ODE:
`α'(t) = cos²(α) + (lam - q(t)) sin²(α)`. -/
@[expose] noncomputable def hillPruferRhs (q : ℝ → ℝ) (lam t α : ℝ) : ℝ :=
  Real.cos α ^ 2 + (lam - q t) * Real.sin α ^ 2

/-- Definitional unfolding of `ODE.hillPruferRhs`. -/
theorem hillPruferRhs_def (q : ℝ → ℝ) (lam t α : ℝ) :
    hillPruferRhs q lam t α = Real.cos α ^ 2 + (lam - q t) * Real.sin α ^ 2 := rfl

private lemma isCaratheodoryLipschitzOn_hillPruferRhs (q : ℝ → ℝ) (lam : ℝ)
    (hq : IntervalIntegrable q volume 0 1) :
    IsCaratheodoryLipschitzOn (hillPruferRhs q lam) 0 1 (fun t ↦ 1 + |lam - q t|) := by
  have hqI : IntegrableOn q (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
  have hlqI : IntegrableOn (fun t ↦ lam - q t) (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hqI
  refine ⟨zero_le_one, (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hlqI.norm,
    Eventually.of_forall fun _ ↦ by positivity, fun α ↦ ?_, ?_, Eventually.of_forall fun t α β ↦ ?_⟩
  · exact aestronglyMeasurable_const.add (hlqI.aestronglyMeasurable.mul_const _)
  · simp [hillPruferRhs]
  · have hcos : Real.cos α ^ 2 - Real.cos β ^ 2 = -(Real.sin α ^ 2 - Real.sin β ^ 2) := by
      linear_combination Real.cos_sq_add_sin_sq α - Real.cos_sq_add_sin_sq β
    have hdiff : hillPruferRhs q lam t α - hillPruferRhs q lam t β =
        (lam - q t - 1) * (Real.sin α ^ 2 - Real.sin β ^ 2) := by
      simp only [hillPruferRhs_def]; linear_combination hcos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul]
    calc |lam - q t - 1| * |Real.sin α ^ 2 - Real.sin β ^ 2|
        ≤ (1 + |lam - q t|) * |α - β| := by
          refine mul_le_mul ?_ (abs_sin_sq_sub_sin_sq_le α β) (abs_nonneg _) (by positivity)
          calc |lam - q t - 1| ≤ |lam - q t| + |1| := abs_sub _ _
            _ = 1 + |lam - q t| := by rw [abs_one, add_comm]

/-- Carathéodory Prüfer angle `α(q, lam, x)` solving `α(0) = 0` and
`α'(x) = cos²(α(x)) + (lam - q(x)) sin²(α(x))` on `[0, 1]`. -/
noncomputable def hillPruferAngle (q : ℝ → ℝ) (lam x : ℝ) : ℝ := by
  classical
  exact if hq : IntervalIntegrable q volume 0 1 then
    (isCaratheodoryLipschitzOn_hillPruferRhs q lam hq).forwardSol 0 x
  else 0

private lemma hillPruferAngle_eq_forwardSol {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) :
    hillPruferAngle q lam = (isCaratheodoryLipschitzOn_hillPruferRhs q lam hq).forwardSol 0 := by
  ext x; unfold hillPruferAngle; rw [dite_eq_left hq]

@[simp, grind =]
theorem hillPruferAngle_zero (q : ℝ → ℝ) (lam : ℝ) : hillPruferAngle q lam 0 = 0 := by
  by_cases hq : IntervalIntegrable q volume 0 1
  · rw [hillPruferAngle_eq_forwardSol hq]
    exact (isCaratheodoryLipschitzOn_hillPruferRhs q lam hq).forwardSol_initial 0
  · unfold hillPruferAngle; rw [dite_eq_right hq]

/-- Spatial continuity of `hillPruferAngle q lam` on `[0, 1]`. -/
theorem continuousOn_hillPruferAngle {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    ContinuousOn (hillPruferAngle q lam) (Icc 0 1) := by
  rw [hillPruferAngle_eq_forwardSol hq]
  exact (isCaratheodoryLipschitzOn_hillPruferRhs q lam hq).continuousOn_forwardSol 0

/-- Absolute continuity of `hillPruferAngle q lam` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_hillPruferAngle {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    AbsolutelyContinuousOnInterval (hillPruferAngle q lam) 0 1 := by
  rw [hillPruferAngle_eq_forwardSol hq]
  exact
    (isCaratheodoryLipschitzOn_hillPruferRhs q lam hq).absolutelyContinuousOnInterval_forwardSol 0

/-- Integral equation satisfied by `hillPruferAngle q lam` on `[0, 1]`. -/
theorem hillPruferAngle_eq_integral {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hillPruferAngle q lam t =
      ∫ s in (0 : ℝ)..t,
        Real.cos (hillPruferAngle q lam s) ^ 2 +
          (lam - q s) * Real.sin (hillPruferAngle q lam s) ^ 2 := by
  rw [hillPruferAngle_eq_forwardSol hq]
  simpa [hillPruferRhs_def] using
    (isCaratheodoryLipschitzOn_hillPruferRhs q lam hq).forwardSol_eq_add_intervalIntegral 0 t ht

/-- Almost-everywhere Prüfer phase ODE on `[0, 1]`. -/
theorem ae_hasDerivAt_hillPruferAngle {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 1),
      HasDerivAt (hillPruferAngle q lam) (hillPruferRhs q lam t (hillPruferAngle q lam t)) t := by
  rw [hillPruferAngle_eq_forwardSol hq]
  exact (isCaratheodoryLipschitzOn_hillPruferRhs q lam hq).ae_hasDerivAt_forwardSol 0

/-- Polar radius amplitude `ρ(x) = √(φ(x)² + φ'(x)²)` of `hillPhi q lam`. -/
@[expose] noncomputable def hillPruferAmp (q : ℝ → ℝ) (lam x : ℝ) : ℝ :=
  Real.sqrt (hillPhi q lam x ^ 2 + hillPhiDeriv q lam x ^ 2)

/-- Definitional unfolding of `ODE.hillPruferAmp`. -/
theorem hillPruferAmp_def (q : ℝ → ℝ) (lam x : ℝ) :
    hillPruferAmp q lam x = Real.sqrt (hillPhi q lam x ^ 2 + hillPhiDeriv q lam x ^ 2) := rfl

/-- Positivity of `hillPhi q lam x ^ 2 + hillPhiDeriv q lam x ^ 2` on `[0, 1]`. -/
theorem hillPhi_sq_add_deriv_sq_pos {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < hillPhi q lam x ^ 2 + hillPhiDeriv q lam x ^ 2 := by
  by_contra hle; push Not at hle
  have h0 : hillPhi q lam x = 0 ∧ hillPhiDeriv q lam x = 0 := by
    have ha : hillPhi q lam x ^ 2 = 0 := by nlinarith [sq_nonneg (hillPhiDeriv q lam x)]
    have hb : hillPhiDeriv q lam x ^ 2 = 0 := by nlinarith [sq_nonneg (hillPhi q lam x)]
    exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩
  have hw := (isRealHillSolOn_hillTheta hq lam).wronskian_eq_const
    (isRealHillSolOn_hillPhi hq lam) hq hx
  simp only [hillTheta_zero, hillPhiDeriv_zero, mul_one, hillThetaDeriv_zero, hillPhi_zero,
    mul_zero, sub_zero, h0.1, h0.2] at hw
  norm_num at hw

/-- Polar radius `hillPruferAmp q lam x` is strictly positive on `[0, 1]`. -/
theorem hillPruferAmp_pos {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < hillPruferAmp q lam x :=
  Real.sqrt_pos.mpr (hillPhi_sq_add_deriv_sq_pos hq lam hx)

private lemma hillPhi_mul_cos_sub_deriv_mul_sin_eq_zero {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi q lam x * Real.cos (hillPruferAngle q lam x) -
      hillPhiDeriv q lam x * Real.sin (hillPruferAngle q lam x) = 0 := by
  let α := hillPruferAngle q lam
  let φ := hillPhi q lam
  let φ' := hillPhiDeriv q lam
  let u : ℝ → ℝ := fun t ↦ φ t * Real.cos (α t) - φ' t * Real.sin (α t)
  let g : ℝ → ℝ := fun t ↦ -(1 - lam + q t) * Real.sin (α t) * Real.cos (α t)
  have hφ_sol := isRealHillSolOn_hillPhi hq lam
  have hα_ac := absolutelyContinuousOnInterval_hillPruferAngle hq lam
  have hcos_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (α t)) 0 1 :=
    hα_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_cos.contDiffAt
  have hsin_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (α t)) 0 1 :=
    hα_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_sin.contDiffAt
  have hu_ac : AbsolutelyContinuousOnInterval u 0 1 :=
    ((hφ_sol.absolutelyContinuousOnInterval hq).mul hcos_ac).sub
      ((hφ_sol.absolutelyContinuousOnInterval_deriv hq).mul hsin_ac)
  have hu_c : ContinuousOn u (Icc 0 1) := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hu_ac.continuousOn
  have hqI : IntegrableOn q (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
  have h1 : IntegrableOn (fun t ↦ -(1 - lam + q t)) (Icc 0 1) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hqI).neg
  have hgI : IntegrableOn (fun t ↦ |g t|) (Icc 0 1) := by
    have hc : ContinuousOn (fun t ↦ Real.sin (α t) * Real.cos (α t)) (Icc 0 1) :=
      (Real.continuous_sin.comp_continuousOn (continuousOn_hillPruferAngle hq lam)).mul
        (Real.continuous_cos.comp_continuousOn (continuousOn_hillPruferAngle hq lam))
    have hmul : IntegrableOn g (Icc 0 1) := by
      simpa only [g, mul_assoc] using h1.mul_continuousOn hc isCompact_Icc
    exact hmul.norm
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 1), HasDerivAt u (g t * u t) t := by
    filter_upwards [hφ_sol.ae_hasDerivAt hq, hφ_sol.ae_hasDerivAt_deriv hq,
      ae_hasDerivAt_hillPruferAngle hq lam] with t hφd hφ'd hαd
    have hcd := (Real.hasDerivAt_cos (α t)).comp t hαd
    have hsd := (Real.hasDerivAt_sin (α t)).comp t hαd
    refine ((hφd.mul hcd).sub (hφ'd.mul hsd)).congr_deriv ?_
    dsimp only [g, u, hillPruferRhs_def, Function.comp_apply]
    linear_combination -(φ' t * Real.cos (α t) + (lam - q t) * φ t * Real.sin (α t)) *
      (Real.cos_sq_add_sin_sq (α t))
  have hgu_int : IntegrableOn (fun t ↦ g t * u t) (Icc 0 1) := by
    have hsc : ContinuousOn (fun t ↦ Real.sin (α t) * Real.cos (α t) * u t) (Icc 0 1) :=
      ((Real.continuous_sin.comp_continuousOn (continuousOn_hillPruferAngle hq lam)).mul
        (Real.continuous_cos.comp_continuousOn (continuousOn_hillPruferAngle hq lam))).mul hu_c
    simpa only [g, mul_assoc] using h1.mul_continuousOn hsc isCompact_Icc
  have hint_eq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hgu_int).mp ⟨hu_ac, hderiv⟩
  have hu0 : u 0 = 0 := by simp [u, φ, φ', α]
  have hgr : ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ 0 + ∫ s in (0 : ℝ)..t, |g s| * |u s| := by
    intro t ht
    have heq : u t = ∫ s in (0 : ℝ)..t, g s * u s := by simpa [hu0] using hint_eq t ht
    rw [heq, zero_add]
    calc |∫ s in (0 : ℝ)..t, g s * u s|
        ≤ ∫ s in (0 : ℝ)..t, |g s * u s| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ = ∫ s in (0 : ℝ)..t, |g s| * |u s| :=
          intervalIntegral.integral_congr fun s _ ↦ abs_mul _ _
  have hbd := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_c.abs hgI
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hgr x hx
  rw [zero_mul] at hbd
  exact abs_nonpos_iff.mp hbd

private lemma hillPhi_sin_add_deriv_cos_eq_amp {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi q lam x * Real.sin (hillPruferAngle q lam x) +
      hillPhiDeriv q lam x * Real.cos (hillPruferAngle q lam x) = hillPruferAmp q lam x := by
  let α := hillPruferAngle q lam
  let φ := hillPhi q lam
  let φ' := hillPhiDeriv q lam
  let v : ℝ → ℝ := fun t ↦ φ t * Real.sin (α t) + φ' t * Real.cos (α t)
  have hsq : ∀ t ∈ Icc (0 : ℝ) 1, v t ^ 2 = φ t ^ 2 + φ' t ^ 2 := fun t ht ↦ by
    have hu := hillPhi_mul_cos_sub_deriv_mul_sin_eq_zero hq lam ht
    dsimp only [v, φ, φ', α] at hu ⊢
    have hu2 : (hillPhi q lam t * Real.cos (hillPruferAngle q lam t) -
        hillPhiDeriv q lam t * Real.sin (hillPruferAngle q lam t)) ^ 2 = 0 := by
      rw [hu, zero_pow two_ne_zero]
    linear_combination (hillPhi q lam t ^ 2 + hillPhiDeriv q lam t ^ 2) *
      Real.cos_sq_add_sin_sq (hillPruferAngle q lam t) - hu2
  have hv_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < v t := by
    have hv_c : ContinuousOn v (Icc 0 1) := by
      have hφ_c := (isRealHillSolOn_hillPhi hq lam).continuousOn
      have hφ'_c := (isRealHillSolOn_hillPhi hq lam).continuousOn_deriv
      have hα_c := continuousOn_hillPruferAngle hq lam
      exact (hφ_c.mul (Real.continuous_sin.comp_continuousOn hα_c)).add
        (hφ'_c.mul (Real.continuous_cos.comp_continuousOn hα_c))
    have hv0 : v 0 = 1 := by simp [v, φ, φ', α]
    have hv_ne : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 := fun t ht hvt ↦ by
      have h := hsq t ht
      rw [hvt, zero_pow two_ne_zero] at h
      exact (hillPhi_sq_add_deriv_sq_pos hq lam ht).ne h
    intro t ht
    by_contra hle; push Not at hle
    have hlt : v t < 0 := lt_of_le_of_ne hle (hv_ne t ht)
    obtain ⟨s, hs, hvs⟩ := intermediate_value_Icc' ht.1 (hv_c.mono (Icc_subset_Icc_right ht.2))
      ⟨hlt.le, by linarith⟩
    exact hv_ne s ⟨hs.1, hs.2.trans ht.2⟩ hvs
  rw [hillPruferAmp_def, ← hsq x hx, Real.sqrt_sq (hv_pos x hx).le]

/-- **Polar representation** of `hillPhi q lam`:
`hillPhi q lam x = hillPruferAmp q lam x * Real.sin (hillPruferAngle q lam x)`. -/
theorem hillPhi_eq_polar {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi q lam x = hillPruferAmp q lam x * Real.sin (hillPruferAngle q lam x) := by
  have hu := hillPhi_mul_cos_sub_deriv_mul_sin_eq_zero hq lam hx
  have hv := hillPhi_sin_add_deriv_cos_eq_amp hq lam hx
  linear_combination Real.cos (hillPruferAngle q lam x) * hu +
    Real.sin (hillPruferAngle q lam x) * hv -
    hillPhi q lam x * Real.cos_sq_add_sin_sq (hillPruferAngle q lam x)

/-- **Polar representation** of `hillPhiDeriv q lam`:
`hillPhiDeriv q lam x = hillPruferAmp q lam x * Real.cos (hillPruferAngle q lam x)`. -/
theorem hillPhiDeriv_eq_polar {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhiDeriv q lam x = hillPruferAmp q lam x * Real.cos (hillPruferAngle q lam x) := by
  have hu := hillPhi_mul_cos_sub_deriv_mul_sin_eq_zero hq lam hx
  have hv := hillPhi_sin_add_deriv_cos_eq_amp hq lam hx
  linear_combination (-Real.sin (hillPruferAngle q lam x)) * hu +
    Real.cos (hillPruferAngle q lam x) * hv -
    hillPhiDeriv q lam x * Real.cos_sq_add_sin_sq (hillPruferAngle q lam x)

/-- Zero characterization of `hillPhi q lam x` via `Real.sin (hillPruferAngle q lam x) = 0`. -/
theorem hillPhi_eq_zero_iff_sin_hillPruferAngle {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi q lam x = 0 ↔ Real.sin (hillPruferAngle q lam x) = 0 := by
  rw [hillPhi_eq_polar hq lam hx, mul_eq_zero]
  exact or_iff_right (hillPruferAmp_pos hq lam hx).ne'

/-- Zero characterization of `hillPhi q lam x` via integer multiples of `π`. -/
theorem hillPhi_eq_zero_iff_hillPruferAngle {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi q lam x = 0 ↔ ∃ k : ℤ, hillPruferAngle q lam x = (k : ℝ) * Real.pi := by
  rw [hillPhi_eq_zero_iff_sin_hillPruferAngle hq lam hx, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

end PruferPhase

/-! ### 2. Upward Crossing, Positivity, Parameter Continuity, and Monotonicity -/

section MonotonicityAndBounds

private lemma hillPruferAngle_sub_eq_integral {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    hillPruferAngle q lam b - hillPruferAngle q lam a =
      ∫ s in a..b,
        (Real.cos (hillPruferAngle q lam s) ^ 2 +
          (lam - q s) * Real.sin (hillPruferAngle q lam s) ^ 2) := by
  let α := hillPruferAngle q lam
  have hα_c := continuousOn_hillPruferAngle hq lam
  have ha_eq := hillPruferAngle_eq_integral hq lam ha
  have hb_eq := hillPruferAngle_eq_integral hq lam hb
  have hcos : ContinuousOn (fun s ↦ Real.cos (α s) ^ 2) (Icc 0 1) :=
    (Real.continuous_cos.comp_continuousOn hα_c).pow 2
  have hsin : ContinuousOn (fun s ↦ Real.sin (α s) ^ 2) (Icc 0 1) :=
    (Real.continuous_sin.comp_continuousOn hα_c).pow 2
  have hqI : IntegrableOn (fun s ↦ lam - q s) (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq)
  have hfi : IntervalIntegrable
      (fun s ↦ Real.cos (α s) ^ 2 + (lam - q s) * Real.sin (α s) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hcos.integrableOn_Icc.add (hqI.mul_continuousOn hsin isCompact_Icc))
  have h1 : IntervalIntegrable
      (fun s ↦ Real.cos (α s) ^ 2 + (lam - q s) * Real.sin (α s) ^ 2) volume 0 a :=
    hfi.mono_set
      (by rw [uIcc_of_le zero_le_one, uIcc_of_le ha.1]; exact Icc_subset_Icc_right ha.2)
  have h2 : IntervalIntegrable
      (fun s ↦ Real.cos (α s) ^ 2 + (lam - q s) * Real.sin (α s) ^ 2) volume 0 b :=
    hfi.mono_set
      (by rw [uIcc_of_le zero_le_one, uIcc_of_le hb.1]; exact Icc_subset_Icc_right hb.2)
  rw [hb_eq, ha_eq, intervalIntegral.integral_interval_sub_left h2 h1]

private lemma hillPruferAngle_sub_lower_bound {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) {a b M : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hcos : ∀ s ∈ Icc a b, 1 / 2 ≤ Real.cos (hillPruferAngle q lam s) ^ 2)
    (hsin : ∀ s ∈ Icc a b, Real.sin (hillPruferAngle q lam s) ^ 2 ≤ M ^ 2) :
    (b - a) / 2 - M ^ 2 * ∫ s in a..b, |lam - q s| ≤
      hillPruferAngle q lam b - hillPruferAngle q lam a := by
  let α := hillPruferAngle q lam
  have hα_c := continuousOn_hillPruferAngle hq lam
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
  have hqI : IntegrableOn (fun s ↦ lam - q s) (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq)
  have hsin2 : ContinuousOn (fun s ↦ Real.sin (α s) ^ 2) (Icc 0 1) :=
    (Real.continuous_sin.comp_continuousOn hα_c).pow 2
  have hi1 : IntervalIntegrable (fun s ↦ Real.cos (α s) ^ 2) volume a b :=
    (((Real.continuous_cos.comp_continuousOn hα_c).pow 2).mono hsub).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun s ↦ (lam - q s) * Real.sin (α s) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hqI.mul_continuousOn hsin2 isCompact_Icc) |>.mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact hsub)
  have hi_abs : IntervalIntegrable (fun s ↦ |lam - q s|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hqI.norm |>.mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact hsub)
  have h_i1 : (b - a) / 2 ≤ ∫ s in a..b, Real.cos (α s) ^ 2 := by
    have hconst : (b - a) / 2 = ∫ s in a..b, (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hi1 hcos
  have h_i2 : -M ^ 2 * ∫ s in a..b, |lam - q s| ≤
      ∫ s in a..b, (lam - q s) * Real.sin (α s) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hi_abs.const_mul _) hi2 fun s hs ↦ ?_
    have hsb := hsin s hs
    calc -M ^ 2 * |lam - q s| = -|lam - q s| * M ^ 2 := by ring
      _ ≤ -|lam - q s| * Real.sin (α s) ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hsb (abs_nonneg (lam - q s))]
      _ ≤ (lam - q s) * Real.sin (α s) ^ 2 :=
          mul_le_mul_of_nonneg_right (neg_abs_le (lam - q s)) (sq_nonneg _)
  rw [hillPruferAngle_sub_eq_integral hq lam ha hb, intervalIntegral.integral_add hi1 hi2]
  linarith

private lemma hillPruferAngle_abs_sub_le_pi_div_four {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - c| ≤ δ →
      |hillPruferAngle q lam s - hillPruferAngle q lam c| ≤ Real.pi / 4 := by
  have hcont := (continuousOn_hillPruferAngle hq lam).continuousWithinAt hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (Real.pi / 4) (by positivity)
  refine ⟨δ / 2, by positivity, fun s hs hsd ↦ ?_⟩
  have hdist : dist s c < δ := by rw [Real.dist_eq]; linarith
  exact (Real.dist_eq _ _ ▸ hball hs hdist).le

private lemma prufer_not_le_mul_pi_right {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) {k : ℤ} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (hka : hillPruferAngle q lam a = (k : ℝ) * Real.pi) :
    ∃ s ∈ Ioc a b, (k : ℝ) * Real.pi < hillPruferAngle q lam s := by
  by_contra hle_all; push Not at hle_all
  let α := hillPruferAngle q lam
  have hα_c : ContinuousOn α (Icc 0 1) := continuousOn_hillPruferAngle hq lam
  have hq_int : IntegrableOn (fun s ↦ |lam - q s|) (Icc 0 1) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq)).norm
  obtain ⟨δ₁, hδ₁, hpi4⟩ := hillPruferAngle_abs_sub_le_pi_div_four hq lam ha
  obtain ⟨δ₂, hδ₂, hint_small⟩ := integral_sub_abs_small_of_mem_Icc zero_le_one hq_int ha
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let b' := min b (a + min δ₁ δ₂)
  have hab' : a < b' := lt_min hab (by linarith [lt_min hδ₁ hδ₂])
  have hb'1 : b' ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hab'.le, (min_le_left _ _).trans hb.2⟩
  have hsub_ab' : Icc a b' ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb'1.2
  have hle_ab' : ∀ s ∈ Icc a b', α s ≤ (k : ℝ) * Real.pi := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · exact hka.le
    · exact hle_all s ⟨has, hs.2.trans (min_le_left _ _)⟩
  have hpi4_ab' : ∀ s ∈ Icc a b', |α s - (k : ℝ) * Real.pi| ≤ Real.pi / 4 := fun s hs ↦ by
    have hsd : |s - a| ≤ δ₁ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_sub_right (hs.2.trans (min_le_right _ _)) a).trans
        (by linarith [min_le_left δ₁ δ₂])
    simpa [hka] using hpi4 s (hsub_ab' hs) hsd
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab'.le⟩
    (continuousOn_const.sub (hα_c.mono hsub_ab'))
  let M : ℝ := (k : ℝ) * Real.pi - α s₀
  have hM_nn : 0 ≤ M := sub_nonneg.mpr (hle_ab' s₀ hs₀)
  have hM_le : M ≤ Real.pi / 4 := by
    have := hpi4_ab' s₀ hs₀; rw [abs_sub_comm] at this; exact (abs_le.mp this).2
  have hsin_bd : ∀ s ∈ Icc a b', Real.sin (α s) ^ 2 ≤ M ^ 2 := fun s hs ↦ by
    have h1 : 0 ≤ (k : ℝ) * Real.pi - α s := sub_nonneg.mpr (hle_ab' s hs)
    have h3 : |α s - (k : ℝ) * Real.pi| ≤ M := by
      rw [abs_sub_comm, abs_of_nonneg h1]; exact hmax hs
    exact (sin_sq_le_sub_sq k).trans (by rw [← sq_abs, ← sq_abs M, abs_of_nonneg hM_nn]; gcongr)
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hα_eq : ∀ s ∈ Icc a b', α s = (k : ℝ) * Real.pi := fun s hs ↦ by
      have h1 : 0 ≤ (k : ℝ) * Real.pi - α s := sub_nonneg.mpr (hle_ab' s hs)
      have h2 : (k : ℝ) * Real.pi - α s ≤ M := hmax hs
      linarith
    have hint0 := hillPruferAngle_sub_eq_integral hq lam ha hb'1
    rw [show hillPruferAngle q lam b' = α b' from rfl, hα_eq b' (right_mem_Icc.mpr hab'.le),
      hka, sub_self] at hint0
    have hcongr : ∫ s in a..b', (Real.cos (α s) ^ 2 + (lam - q s) * Real.sin (α s) ^ 2) =
        ∫ s in a..b', (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hab'.le] at hs
      have hsin0 : Real.sin (α s) = 0 := by rw [hα_eq s hs]; exact Real.sin_int_mul_pi k
      have hcos1 : Real.cos (α s) ^ 2 = 1 := by
        linear_combination Real.cos_sq_add_sin_sq (α s) - Real.sin (α s) * hsin0
      rw [hcos1, hsin0]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint0
    linarith
  · have hint_lb := hillPruferAngle_sub_lower_bound hq lam ha (hsub_ab' hs₀) hs₀.1
      (fun s hs ↦ one_half_le_cos_sq_of_abs_sub_le (hpi4_ab' s ⟨hs.1, hs.2.trans hs₀.2⟩))
      (fun s hs ↦ hsin_bd s ⟨hs.1, hs.2.trans hs₀.2⟩)
    have hq_le : ∫ s in a..s₀, |lam - q s| ≤ 1 / 2 := by
      have hi_abs_b' : IntervalIntegrable (fun s ↦ |lam - q s|) volume a b' :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hq_int |>.mono_set
          (by rw [uIcc_of_le hab'.le, uIcc_of_le zero_le_one]; exact hsub_ab')
      have h1 : ∫ s in a..s₀, |lam - q s| ≤ ∫ s in a..b', |lam - q s| :=
        intervalIntegral.integral_mono_interval le_rfl hs₀.1 hs₀.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hi_abs_b'
      have h2 := hint_small b' hb'1 (by
        rw [abs_of_nonneg (sub_nonneg.mpr hab'.le)]
        linarith [min_le_right b (a + min δ₁ δ₂), min_le_right δ₁ δ₂])
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab'.le fun _ _ ↦ abs_nonneg _)] at h2
      exact h1.trans h2
    have has₀ : a < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ by
      have : M = 0 := by dsimp only [M, α]; rw [← h, hka, sub_self]
      linarith
    have hcontra1 : -(M ^ 2 / 2) < -M := by
      have h_eq : hillPruferAngle q lam s₀ - hillPruferAngle q lam a = -M := by
        dsimp only [M, α]; rw [hka]; ring
      nlinarith
    have hcontra2 : 2 < M := by nlinarith
    linarith [Real.pi_lt_four]

private lemma prufer_not_le_mul_pi_of_gt {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) {k : ℤ} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (hka : (k : ℝ) * Real.pi < hillPruferAngle q lam a) :
    (k : ℝ) * Real.pi < hillPruferAngle q lam b := by
  by_contra hle; push Not at hle
  let α := hillPruferAngle q lam
  have hα_c : ContinuousOn α (Icc 0 1) := continuousOn_hillPruferAngle hq lam
  let S : Set ℝ := {u ∈ Icc a b | α u ≤ (k : ℝ) * Real.pi}
  have hS_ne : S.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, hle⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ hu ↦ hu.1.1⟩
  let c := sInf S
  have hc_mem : c ∈ S := by
    have hcl : IsClosed S :=
      (hα_c.mono (Icc_subset_Icc ha.1 hb.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact hcl.csInf_mem hS_ne hS_bdd
  have hc_gt : a < c := by
    rcases eq_or_lt_of_le hc_mem.1.1 with heq | hlt
    · exfalso; have := hc_mem.2; rw [← heq] at this; linarith
    · exact hlt
  have hc_le : c ≤ b := hc_mem.1.2
  have hc1 : c ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hc_gt.le, hc_le.trans hb.2⟩
  have hα_c_eq : α c = (k : ℝ) * Real.pi := by
    refine le_antisymm hc_mem.2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨s, hs, hks⟩ := intermediate_value_Icc' hc_gt.le
      (hα_c.mono (Icc_subset_Icc ha.1 hc1.2)) ⟨hlt.le, hka.le⟩
    have hcs : c ≤ s := csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans hc_le⟩, hks.le⟩
    have : s = c := le_antisymm hs.2 hcs
    subst this; linarith
  have h_gt_lt_c : ∀ u ∈ Ico a c, (k : ℝ) * Real.pi < α u := fun u hu ↦ by
    by_contra hu_le; push Not at hu_le
    exact absurd (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hc_le⟩, hu_le⟩) hu.2.not_ge
  have hq_int : IntegrableOn (fun s ↦ |lam - q s|) (Icc 0 1) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq)).norm
  obtain ⟨δ₁, hδ₁, hpi4⟩ := hillPruferAngle_abs_sub_le_pi_div_four hq lam hc1
  obtain ⟨δ₂, hδ₂, hint_small⟩ := integral_sub_abs_small_of_mem_Icc zero_le_one hq_int hc1
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let a' := max a (c - min δ₁ δ₂)
  have ha'c : a' < c := max_lt hc_gt (by linarith [lt_min hδ₁ hδ₂])
  have ha'1 : a' ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left _ _), ha'c.le.trans hc1.2⟩
  have hsub_a'c : Icc a' c ⊆ Icc 0 1 := Icc_subset_Icc ha'1.1 hc1.2
  have hpi4_a'c : ∀ s ∈ Icc a' c, |α s - (k : ℝ) * Real.pi| ≤ Real.pi / 4 := fun s hs ↦ by
    have hsd : |s - c| ≤ δ₁ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      have := (le_max_right a (c - min δ₁ δ₂)).trans hs.1
      linarith [min_le_left δ₁ δ₂]
    have h := hpi4 s (hsub_a'c hs) hsd
    change |α s - α c| ≤ Real.pi / 4 at h
    rwa [hα_c_eq] at h
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a', left_mem_Icc.mpr ha'c.le⟩
    ((hα_c.mono hsub_a'c).sub (continuousOn_const (c := (k : ℝ) * Real.pi)))
  let M : ℝ := α s₀ - (k : ℝ) * Real.pi
  have hMpos : 0 < M := by
    have ha'_lt : (k : ℝ) * Real.pi < α a' := h_gt_lt_c a' ⟨le_max_left _ _, ha'c⟩
    have hmax_a' : α a' - (k : ℝ) * Real.pi ≤ α s₀ - (k : ℝ) * Real.pi :=
      hmax (left_mem_Icc.mpr ha'c.le)
    dsimp only [M]; linarith
  have hM_le : M ≤ Real.pi / 4 := (abs_le.mp (hpi4_a'c s₀ hs₀)).2
  have hsin_bd : ∀ s ∈ Icc s₀ c, Real.sin (α s) ^ 2 ≤ M ^ 2 := fun s hs ↦ by
    have hs' : s ∈ Icc a' c := ⟨hs₀.1.trans hs.1, hs.2⟩
    have h1 : 0 ≤ α s - (k : ℝ) * Real.pi := by
      rcases eq_or_lt_of_le hs.2 with rfl | hsc
      · rw [hα_c_eq, sub_self]
      · exact (sub_pos.mpr (h_gt_lt_c s ⟨(le_max_left _ _).trans hs'.1, hsc⟩)).le
    have h3 : |α s - (k : ℝ) * Real.pi| ≤ M := by rw [abs_of_nonneg h1]; exact hmax hs'
    exact (sin_sq_le_sub_sq k).trans (by rw [← sq_abs, ← sq_abs M, abs_of_nonneg hMpos.le]; gcongr)
  have hint_lb := hillPruferAngle_sub_lower_bound hq lam (hsub_a'c hs₀) hc1 hs₀.2
    (fun s hs ↦ one_half_le_cos_sq_of_abs_sub_le (hpi4_a'c s ⟨hs₀.1.trans hs.1, hs.2⟩))
    hsin_bd
  have hq_le : ∫ s in s₀..c, |lam - q s| ≤ 1 / 2 := by
    have hi_abs_a'c : IntervalIntegrable (fun s ↦ |lam - q s|) volume a' c :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hq_int |>.mono_set
        (by rw [uIcc_of_le ha'c.le, uIcc_of_le zero_le_one]; exact hsub_a'c)
    have h1 : ∫ s in s₀..c, |lam - q s| ≤ ∫ s in a'..c, |lam - q s| :=
      intervalIntegral.integral_mono_interval hs₀.1 hs₀.2 le_rfl
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hi_abs_a'c
    have h2 := hint_small a' ha'1 (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha'c.le)]
      linarith [le_max_right a (c - min δ₁ δ₂), min_le_right δ₁ δ₂])
    have hrev : ∫ s in c..a', |lam - q s| = -(∫ s in a'..c, |lam - q s|) :=
      intervalIntegral.integral_symm a' c
    rw [hrev, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg ha'c.le fun _ _ ↦ abs_nonneg _)] at h2
    exact h1.trans h2
  have hs₀c : s₀ < c := lt_of_le_of_ne hs₀.2 fun h ↦ by
    have : M = 0 := by dsimp only [M]; rw [h, hα_c_eq, sub_self]
    linarith
  have hcontra1 : -(M ^ 2 / 2) < -M := by
    have h_eq : hillPruferAngle q lam c - hillPruferAngle q lam s₀ = -M := by
      change α c - α s₀ = -M; dsimp only [M]; rw [hα_c_eq]; ring
    nlinarith
  have hcontra2 : 2 < M := by nlinarith
  linarith [Real.pi_lt_four]

/-- **Upward crossing at integer multiples of `π`**: whenever `t₁ < t₂` in `[0, 1]` and
`k * π ≤ hillPruferAngle q lam t₁`, we have `k * π < hillPruferAngle q lam t₂`. -/
theorem hillPruferAngle_gt_mul_pi_of_ge {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) {k : ℤ} {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (ht : t₁ < t₂) (hge : (k : ℝ) * Real.pi ≤ hillPruferAngle q lam t₁) :
    (k : ℝ) * Real.pi < hillPruferAngle q lam t₂ := by
  rcases eq_or_lt_of_le hge with heq | hlt
  · obtain ⟨s, hs, hgt⟩ := prufer_not_le_mul_pi_right hq lam ht₁ ht₂ ht heq.symm
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · exact hgt
    · exact prufer_not_le_mul_pi_of_gt hq lam ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩ ht₂ hst hgt
  · exact prufer_not_le_mul_pi_of_gt hq lam ht₁ ht₂ ht hlt

/-- **Strict positivity** of `hillPruferAngle q lam x` for `x ∈ (0, 1]`. -/
theorem hillPruferAngle_pos {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < hillPruferAngle q lam x := by
  have h := hillPruferAngle_gt_mul_pi_of_ge hq lam (k := 0) (left_mem_Icc.mpr zero_le_one)
    ⟨hx.1.le, hx.2⟩ hx.1 (by simp)
  simpa using h

/-- **Strict monotonicity in `λ`**: for `lam₁ < lam₂` and `x ∈ (0, 1]`,
`hillPruferAngle q lam₁ x < hillPruferAngle q lam₂ x`. -/
theorem strictMono_hillPruferAngle_at {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : StrictMono (fun lam ↦ hillPruferAngle q lam x) := by
  intro lam₁ lam₂ hlam
  let α₁ := hillPruferAngle q lam₁
  let α₂ := hillPruferAngle q lam₂
  let δ : ℝ → ℝ := fun t ↦ α₂ t - α₁ t
  let b : ℝ → ℝ := fun t ↦
    (lam₂ - q t - 1) * Real.sin (α₂ t + α₁ t) * (Real.sin (δ t) / δ t)
  have hα₁_ac := absolutelyContinuousOnInterval_hillPruferAngle hq lam₁
  have hα₂_ac := absolutelyContinuousOnInterval_hillPruferAngle hq lam₂
  have hδ_ac : AbsolutelyContinuousOnInterval δ 0 1 := hα₂_ac.sub hα₁_ac
  have hδ_c : ContinuousOn δ (Icc 0 1) := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hδ_ac.continuousOn
  have hqI : IntegrableOn q (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
  have hb_int : IntegrableOn b (Icc 0 1) := by
    have h1 : IntegrableOn (fun t ↦ lam₂ - q t - 1) (Icc 0 1) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hqI).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hsc : ContinuousOn (fun t ↦ Real.sin (α₂ t + α₁ t)) (Icc 0 1) :=
      Real.continuous_sin.comp_continuousOn
        ((continuousOn_hillPruferAngle hq lam₂).add (continuousOn_hillPruferAngle hq lam₁))
    have hdiv_m :
        AEStronglyMeasurable (fun t ↦ Real.sin (δ t) / δ t) (volume.restrict (Icc 0 1)) :=
      ((Real.continuous_sin.measurable.div measurable_id).comp_aemeasurable
        (hδ_c.aestronglyMeasurable measurableSet_Icc).aemeasurable).aestronglyMeasurable
    have hdiv_bd : ∀ᵐ t ∂volume.restrict (Icc 0 1), ‖Real.sin (δ t) / δ t‖ ≤ 1 := by
      refine Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_div]
      by_cases h0 : δ t = 0
      · simp [h0]
      · have hs : |Real.sin (δ t)| ≤ |δ t| := by simpa using Real.abs_sin_sub_sin_le (δ t) 0
        exact (div_le_one (abs_pos.mpr h0)).mpr hs
    have hfac : AEStronglyMeasurable
        (fun t ↦ Real.sin (α₂ t + α₁ t) * (Real.sin (δ t) / δ t))
        (volume.restrict (Icc 0 1)) :=
      (hsc.aestronglyMeasurable measurableSet_Icc).mul hdiv_m
    have hfac_bd : ∀ᵐ t ∂volume.restrict (Icc 0 1),
        ‖Real.sin (α₂ t + α₁ t) * (Real.sin (δ t) / δ t)‖ ≤ 1 := by
      filter_upwards [hdiv_bd] with t ht
      rw [norm_mul, Real.norm_eq_abs]
      calc |Real.sin (α₂ t + α₁ t)| * ‖Real.sin (δ t) / δ t‖
          ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) ht (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hb_eq :
        b = fun t ↦ (lam₂ - q t - 1) * (Real.sin (α₂ t + α₁ t) * (Real.sin (δ t) / δ t)) := by
      ext t; dsimp only [b]; ring
    rw [hb_eq]
    refine h1.norm.mono' ((h1.aestronglyMeasurable).mul hfac) ?_
    filter_upwards [hfac_bd] with t ht
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  have hbi : IntervalIntegrable b volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hb_int
  let B : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, b s
  let E : ℝ → ℝ := fun t ↦ Real.exp (-B t)
  let W : ℝ → ℝ := fun t ↦ E t * δ t
  have hB_ac : AbsolutelyContinuousOnInterval B 0 1 :=
    hbi.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval E 0 1 :=
    (hB_ac.neg).comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hW_ac : AbsolutelyContinuousOnInterval W 0 1 := hE_ac.mul hδ_ac
  have hderiv_W : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt W (E t * ((lam₂ - lam₁) * Real.sin (α₁ t) ^ 2)) t := by
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_hillPruferAngle hq lam₁),
      (ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_hillPruferAngle hq lam₂),
      _root_.IntervalIntegrable.ae_hasDerivAt_integral hbi, hne0, hne1] with t hd1 hd2 hBd _ _ hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hmemIcc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hmem
    have hδd : HasDerivAt δ
        (hillPruferRhs q lam₂ t (α₂ t) - hillPruferRhs q lam₁ t (α₁ t)) t :=
      (hd2 hmemIcc).sub (hd1 hmemIcc)
    have hBd' : HasDerivAt B (b t) t :=
      hBd (by rw [uIcc_of_le zero_le_one]; exact hmemIcc) 0 left_mem_uIcc
    have hEd : HasDerivAt E (-b t * E t) t :=
      ((hBd'.neg).exp).congr_deriv (by dsimp only [E]; simp only [Pi.neg_apply]; ring)
    have hid_b : (lam₂ - q t - 1) * (Real.sin (α₂ t) ^ 2 - Real.sin (α₁ t) ^ 2) = b t * δ t := by
      rw [sin_sq_sub_sin_sq_eq]
      dsimp only [b]
      by_cases h0 : δ t = 0
      · have h_eq : α₂ t - α₁ t = 0 := h0
        have hsin0 : Real.sin (α₂ t - α₁ t) = 0 := by rw [h_eq, Real.sin_zero]
        simp [h0, hsin0]
      · dsimp only [δ] at h0 ⊢
        field_simp [h0]
    have h_rhs : hillPruferRhs q lam₂ t (α₂ t) - hillPruferRhs q lam₁ t (α₁ t) =
        b t * δ t + (lam₂ - lam₁) * Real.sin (α₁ t) ^ 2 := by
      have hcos : Real.cos (α₂ t) ^ 2 - Real.cos (α₁ t) ^ 2 =
          -(Real.sin (α₂ t) ^ 2 - Real.sin (α₁ t) ^ 2) := by
        linear_combination Real.cos_sq_add_sin_sq (α₂ t) - Real.cos_sq_add_sin_sq (α₁ t)
      calc hillPruferRhs q lam₂ t (α₂ t) - hillPruferRhs q lam₁ t (α₁ t)
          = (lam₂ - q t - 1) * (Real.sin (α₂ t) ^ 2 - Real.sin (α₁ t) ^ 2) +
              (lam₂ - lam₁) * Real.sin (α₁ t) ^ 2 := by
            simp only [hillPruferRhs_def]; linear_combination hcos
        _ = b t * δ t + (lam₂ - lam₁) * Real.sin (α₁ t) ^ 2 := by rw [hid_b]
    refine (hEd.mul hδd).congr_deriv ?_
    rw [h_rhs]; ring
  have hsub : uIcc 0 x ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
  have hW_eq : W x - W 0 = ∫ t in (0 : ℝ)..x, E t * ((lam₂ - lam₁) * Real.sin (α₁ t) ^ 2) := by
    have h1 := (hW_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt
      (V := fun t ↦ E t * ((lam₂ - lam₁) * Real.sin (α₁ t) ^ 2)) ?_
    · exact h1.symm
    · filter_upwards [hderiv_W] with t ht hmem
      rw [uIoc_of_le hx.1.le] at hmem
      exact ht (uIoc_of_le (zero_le_one (α := ℝ)) ▸ Ioc_subset_Ioc_right hx.2 hmem)
  have hW0 : W 0 = 0 := by simp [W, δ, α₁, α₂]
  have hE_c : ContinuousOn E (Icc 0 1) := by
    have hBc : ContinuousOn B (Icc 0 1) := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hB_ac.continuousOn
    exact Real.continuous_exp.comp_continuousOn hBc.neg
  have h_int_pos : 0 < ∫ t in (0 : ℝ)..x, E t * ((lam₂ - lam₁) * Real.sin (α₁ t) ^ 2) := by
    have hφ_sol : IsHillSolOn q (lam₁ : ℂ) (fun t ↦ (hillPhi q lam₁ t : ℂ))
        (fun t ↦ (hillPhiDeriv q lam₁ t : ℂ)) 0 x := by
      have h0 := (isRealHillSolOn_hillPhi hq lam₁).complex
      exact ⟨hx.1.le, h0.continuousOn.mono (Icc_subset_Icc_right hx.2),
        h0.continuousOn_deriv.mono (Icc_subset_Icc_right hx.2),
        fun t ht ↦ h0.2.2.2 t ⟨ht.1, ht.2.trans hx.2⟩⟩
    obtain ⟨t₀, ht₀, hφt₀⟩ := hφ_sol.exists_ne_zero_of_init_ne_zero hx.1 (Or.inr (by simp))
    have ht₀1 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1, ht₀.2.trans hx.2⟩
    have hsin_ne : Real.sin (α₁ t₀) ≠ 0 := by
      have hne : hillPhi q lam₁ t₀ ≠ 0 := Complex.ofReal_ne_zero.mp hφt₀
      exact fun hs0 ↦ hne ((hillPhi_eq_zero_iff_sin_hillPruferAngle hq lam₁ ht₀1).mpr hs0)
    have h_cont : ContinuousOn (fun t ↦ E t * ((lam₂ - lam₁) * Real.sin (α₁ t) ^ 2)) (Icc 0 x) :=
      (hE_c.mono (Icc_subset_Icc_right hx.2)).mul
        (continuousOn_const.mul
          ((Real.continuous_sin.comp_continuousOn
            ((continuousOn_hillPruferAngle hq lam₁).mono (Icc_subset_Icc_right hx.2))).pow 2))
    refine intervalIntegral.integral_pos hx.1 h_cont (fun t _ ↦ by
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sub_nonneg.mpr hlam.le) (sq_nonneg _)))
      ⟨t₀, ht₀, mul_pos (Real.exp_pos _) (mul_pos (sub_pos.mpr hlam) (sq_pos_of_ne_zero hsin_ne))⟩
  have hEx : 0 < E x := Real.exp_pos _
  have hWx : 0 < E x * δ x := by change 0 < W x; linarith
  have hδx : 0 < δ x := (pos_iff_pos_of_mul_pos hWx).mp hEx
  exact sub_pos.mp hδx

/-- **Strict monotonicity in `λ`** at `x = 1`. -/
theorem strictMono_hillPruferAngle {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    StrictMono (fun lam ↦ hillPruferAngle q lam 1) :=
  strictMono_hillPruferAngle_at hq ⟨zero_lt_one, le_rfl⟩

private lemma hillPruferAngle_param_diff_le {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (μ lam : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |hillPruferAngle q μ x - hillPruferAngle q lam x| ≤
      |μ - lam| * Real.exp (∫ s in (0 : ℝ)..1, (1 + |μ - q s|)) := by
  have hf₁ := isCaratheodoryLipschitzOn_hillPruferRhs q μ hq
  have hf₂ := isCaratheodoryLipschitzOn_hillPruferRhs q lam hq
  have hα₁ := continuousOn_hillPruferAngle hq μ
  have hα₂ := continuousOn_hillPruferAngle hq lam
  have hsol₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      hillPruferAngle q μ t = hillPruferAngle q μ 0 +
        ∫ s in (0 : ℝ)..t, hillPruferRhs q μ s (hillPruferAngle q μ s) := fun t ht ↦ by
    rw [hillPruferAngle_zero, zero_add]; exact hillPruferAngle_eq_integral hq μ ht
  have hsol₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      hillPruferAngle q lam t = hillPruferAngle q lam 0 +
        ∫ s in (0 : ℝ)..t, hillPruferRhs q lam s (hillPruferAngle q lam s) := fun t ht ↦ by
    rw [hillPruferAngle_zero, zero_add]; exact hillPruferAngle_eq_integral hq lam ht
  have hbound := norm_sub_le_of_eq_add_intervalIntegral hf₁ hα₁ hα₂
    (hf₂.integrableOn_comp hα₂) hsol₁ hsol₂ x hx
  simp only [Real.norm_eq_abs, hillPruferAngle_zero, sub_self, abs_zero, zero_add] at hbound
  have hpt : ∀ s : ℝ, |hillPruferRhs q μ s (hillPruferAngle q lam s) -
      hillPruferRhs q lam s (hillPruferAngle q lam s)| ≤ |μ - lam| := fun s ↦ by
    simp only [hillPruferRhs_def]
    rw [show Real.cos _ ^ 2 + (μ - q s) * Real.sin _ ^ 2 -
        (Real.cos _ ^ 2 + (lam - q s) * Real.sin _ ^ 2) =
        (μ - lam) * Real.sin (hillPruferAngle q lam s) ^ 2 by ring, abs_mul, abs_pow]
    calc |μ - lam| * |Real.sin (hillPruferAngle q lam s)| ^ 2
        ≤ |μ - lam| * 1 ^ 2 := by gcongr; exact Real.abs_sin_le_one _
      _ = |μ - lam| := by ring
  have hi_diff : IntervalIntegrable (fun s ↦ |hillPruferRhs q μ s (hillPruferAngle q lam s) -
      hillPruferRhs q lam s (hillPruferAngle q lam s)|) volume 0 x :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((hf₁.integrableOn_comp hα₂).sub (hf₂.integrableOn_comp hα₂)).norm)).mono_set
      (by rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  have hint_le : (∫ s in (0 : ℝ)..x, |hillPruferRhs q μ s (hillPruferAngle q lam s) -
      hillPruferRhs q lam s (hillPruferAngle q lam s)|) ≤ |μ - lam| := by
    calc (∫ s in (0 : ℝ)..x, |hillPruferRhs q μ s (hillPruferAngle q lam s) -
          hillPruferRhs q lam s (hillPruferAngle q lam s)|)
        ≤ ∫ _ in (0 : ℝ)..x, |μ - lam| :=
          intervalIntegral.integral_mono hx.1 hi_diff intervalIntegrable_const hpt
      _ = x * |μ - lam| := by simp
      _ ≤ 1 * |μ - lam| := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
      _ = |μ - lam| := one_mul _
  have hk_int : IntervalIntegrable (fun s ↦ 1 + |μ - q s|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf₁.integrableOn_bound
  have hk_le : (∫ s in (0 : ℝ)..x, (1 + |μ - q s|)) ≤ ∫ s in (0 : ℝ)..1, (1 + |μ - q s|) :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ ↦ by positivity) hk_int
  exact hbound.trans (mul_le_mul hint_le (Real.exp_le_exp.mpr hk_le) (Real.exp_nonneg _)
    (abs_nonneg _))

/-- **Spectral-parameter continuity** of `lam ↦ hillPruferAngle q lam x` for `x ∈ [0, 1]`. -/
theorem continuous_hillPruferAngle {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Continuous (fun lam ↦ hillPruferAngle q lam x) := by
  rw [Metric.continuous_iff]
  intro lam ε hε
  let E : ℝ := Real.exp (∫ s in (0 : ℝ)..1, (2 + |lam - q s|))
  have hE : 0 < E := Real.exp_pos _
  refine ⟨min 1 (ε / (2 * E)), by positivity, fun {μ} hμ ↦ ?_⟩
  rw [Real.dist_eq] at hμ ⊢
  have h1 : |μ - lam| ≤ 1 := hμ.le.trans (min_le_left _ _)
  have hqμ : IntervalIntegrable (fun s ↦ 1 + |μ - q s|) volume 0 1 :=
    intervalIntegrable_const.add ((intervalIntegrable_const.sub hq).abs)
  have hqlam : IntervalIntegrable (fun s ↦ 2 + |lam - q s|) volume 0 1 :=
    intervalIntegrable_const.add ((intervalIntegrable_const.sub hq).abs)
  have hle_int : (∫ s in (0 : ℝ)..1, (1 + |μ - q s|)) ≤ ∫ s in (0 : ℝ)..1, (2 + |lam - q s|) := by
    refine intervalIntegral.integral_mono zero_le_one hqμ hqlam fun s ↦ ?_
    calc 1 + |μ - q s| = 1 + |(μ - lam) + (lam - q s)| := by ring_nf
      _ ≤ 1 + (|μ - lam| + |lam - q s|) := by gcongr; exact abs_add_le _ _
      _ ≤ 2 + |lam - q s| := by linarith
  have hbd := (hillPruferAngle_param_diff_le hq μ lam hx).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_int) (abs_nonneg _))
  calc |hillPruferAngle q μ x - hillPruferAngle q lam x|
      ≤ |μ - lam| * E := hbd
    _ < (ε / (2 * E)) * E := by gcongr; exact hμ.trans_le (min_le_right _ _)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Sub-`π` bound below `-(∫₀¹ |q|)²`**: if `lam < -(∫ s in 0..1, |q s|) ^ 2`, then
`hillPhi q lam` has no zeros on `(0, 1]` and `hillPruferAngle q lam 1 < Real.pi`. -/
theorem hillPruferAngle_lt_pi_of_lt {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) {lam : ℝ}
    (hlam : lam < -(∫ s in (0 : ℝ)..1, |q s|) ^ 2) : hillPruferAngle q lam 1 < Real.pi := by
  by_contra hge; push Not at hge
  obtain ⟨t, ht, hαt⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
    (continuousOn_hillPruferAngle hq lam) ⟨by simp [Real.pi_pos.le], hge⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by
    rw [← h0, hillPruferAngle_zero] at hαt; exact Real.pi_ne_zero hαt.symm
  have hφt : hillPhi q lam t = 0 :=
    (hillPhi_eq_zero_iff_hillPruferAngle hq lam ht).mpr ⟨1, by simpa using hαt⟩
  let φ := hillPhi q lam
  let φ' := hillPhiDeriv q lam
  have hφ := isRealHillSolOn_hillPhi hq lam
  have hsub : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  have hφ_ac := (hφ.absolutelyContinuousOnInterval hq).mono hsub
  have hφ'_ac := (hφ.absolutelyContinuousOnInterval_deriv hq).mono hsub
  have hprod_ac := hφ_ac.mul hφ'_ac
  have h_ibp :
      (∫ s in (0 : ℝ)..t, (φ' s ^ 2 + (q s - lam) * φ s ^ 2)) = φ t * φ' t - φ 0 * φ' 0 := by
    refine hprod_ac.integral_eq_sub_of_ae_hasDerivAt ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hφ.ae_hasDerivAt hq),
      (ae_restrict_iff' measurableSet_Icc).mp (hφ.ae_hasDerivAt_deriv hq)] with s hs1 hs2 hsm
    have hsb : s ∈ Icc (0 : ℝ) 1 :=
      uIcc_of_le (zero_le_one (α := ℝ)) ▸ hsub (uIoc_subset_uIcc hsm)
    refine ((hs1 hsb).mul (hs2 hsb)).congr_deriv ?_; ring
  have hbdry : φ t * φ' t - φ 0 * φ' 0 = 0 := by
    change hillPhi q lam t * hillPhiDeriv q lam t - hillPhi q lam 0 * hillPhiDeriv q lam 0 = 0
    simp [hφt]
  rw [hbdry] at h_ibp
  have hi_φ'2 : IntervalIntegrable (fun s ↦ φ' s ^ 2) volume 0 t :=
    ((hφ.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).pow 2).intervalIntegrable_of_Icc ht.1
  have hi_φ2 : IntervalIntegrable (fun s ↦ φ s ^ 2) volume 0 t :=
    ((hφ.continuousOn.mono (Icc_subset_Icc_right ht.2)).pow 2).intervalIntegrable_of_Icc ht.1
  have hqI : IntegrableOn q (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
  have hsub_0t : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  have hi_qφ2 : IntervalIntegrable (fun s ↦ q s * φ s ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hqI.mul_continuousOn (hφ.continuousOn.pow 2) isCompact_Icc) |>.mono_set hsub_0t
  have hi_abs_qφ2 : IntervalIntegrable (fun s ↦ |q s| * φ s ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq.abs).mul_continuousOn
        (hφ.continuousOn.pow 2) isCompact_Icc) |>.mono_set hsub_0t
  have h_energy : (∫ s in (0 : ℝ)..t, φ' s ^ 2) + (-lam) * ∫ s in (0 : ℝ)..t, φ s ^ 2 ≤
      ∫ s in (0 : ℝ)..t, |q s| * φ s ^ 2 := by
    have hsplit : (∫ s in (0 : ℝ)..t, (φ' s ^ 2 + (q s - lam) * φ s ^ 2)) =
        (∫ s in (0 : ℝ)..t, φ' s ^ 2) + (∫ s in (0 : ℝ)..t, q s * φ s ^ 2) +
          (-lam) * ∫ s in (0 : ℝ)..t, φ s ^ 2 := by
      have hfun : (fun s ↦ φ' s ^ 2 + (q s - lam) * φ s ^ 2) =
          fun s ↦ φ' s ^ 2 + (q s * φ s ^ 2 + (-lam) * φ s ^ 2) := by ext s; ring
      rw [hfun, intervalIntegral.integral_add hi_φ'2 (hi_qφ2.add (hi_φ2.const_mul _)),
        intervalIntegral.integral_add hi_qφ2 (hi_φ2.const_mul _),
        intervalIntegral.integral_const_mul]
      ring
    rw [hsplit] at h_ibp
    have hneg : -(∫ s in (0 : ℝ)..t, q s * φ s ^ 2) ≤ ∫ s in (0 : ℝ)..t, |q s| * φ s ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on ht.1 hi_qφ2.neg hi_abs_qφ2 fun s _ ↦ ?_
      have := mul_le_mul_of_nonneg_right (neg_abs_le (q s)) (sq_nonneg (φ s))
      linarith
    linarith
  let Q₁ : ℝ := ∫ s in (0 : ℝ)..1, |q s|
  have hQ₁_nn : 0 ≤ Q₁ :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
  have h_qφ2_le : ∫ s in (0 : ℝ)..t, |q s| * φ s ^ 2 ≤
      (∫ s in (0 : ℝ)..t, φ' s ^ 2) + Q₁ ^ 2 * ∫ s in (0 : ℝ)..t, φ s ^ 2 := by
    have hi_abs_prod : IntervalIntegrable (fun u ↦ |φ u| * |φ' u|) volume 0 t :=
      ((hφ.continuousOn.abs.mul hφ.continuousOn_deriv.abs).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h_sup : ∀ s ∈ Icc (0 : ℝ) t, φ s ^ 2 ≤ 2 * ∫ u in (0 : ℝ)..t, |φ u| * |φ' u| := by
      intro s hs
      have hs_sub : uIcc 0 s ⊆ uIcc 0 t := by
        rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hs.2
      have hsq_eq : φ s ^ 2 - φ 0 ^ 2 = ∫ u in (0 : ℝ)..s, 2 * (φ u * φ' u) := by
        have h1 := ((hφ_ac.mono hs_sub).mul (hφ_ac.mono hs_sub)).integral_eq_sub_of_ae_hasDerivAt
          (V := fun u ↦ 2 * (φ u * φ' u)) ?_
        · simpa only [Pi.mul_apply, sq] using h1.symm
        · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hφ.ae_hasDerivAt hq)]
            with u hu hum
          have hub : u ∈ Icc (0 : ℝ) 1 :=
            Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs_sub (uIoc_subset_uIcc hum))
          refine ((hu hub).mul (hu hub)).congr_deriv ?_; ring
      have hφ0 : φ 0 = 0 := hillPhi_zero q lam
      rw [hφ0, zero_pow two_ne_zero, sub_zero] at hsq_eq
      calc φ s ^ 2 = ∫ u in (0 : ℝ)..s, 2 * (φ u * φ' u) := hsq_eq
        _ ≤ |∫ u in (0 : ℝ)..s, 2 * (φ u * φ' u)| := le_abs_self _
        _ ≤ ∫ u in (0 : ℝ)..s, |2 * (φ u * φ' u)| :=
            intervalIntegral.abs_integral_le_integral_abs hs.1
        _ = 2 * ∫ u in (0 : ℝ)..s, |φ u| * |φ' u| := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            rw [abs_mul, abs_mul, abs_two]
        _ ≤ 2 * ∫ u in (0 : ℝ)..t, |φ u| * |φ' u| := by
            gcongr
            exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
              (Eventually.of_forall fun _ ↦ by positivity) hi_abs_prod
    have hi_amgm : (2 * Q₁) * ∫ u in (0 : ℝ)..t, |φ u| * |φ' u| ≤
        (∫ u in (0 : ℝ)..t, φ' u ^ 2) + Q₁ ^ 2 * ∫ u in (0 : ℝ)..t, φ u ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (Q₁ ^ 2),
        ← intervalIntegral.integral_add hi_φ'2 (hi_φ2.const_mul _)]
      refine intervalIntegral.integral_mono_on ht.1 (hi_abs_prod.const_mul _)
        (hi_φ'2.add (hi_φ2.const_mul _)) fun u _ ↦ ?_
      have hsq : 0 ≤ (|φ' u| - Q₁ * |φ u|) ^ 2 := sq_nonneg _
      rw [← sq_abs (φ' u), ← sq_abs (φ u)]
      nlinarith
    have hqt_le : ∫ s in (0 : ℝ)..t, |q s| ≤ Q₁ := by
      have hi_abs_q : IntervalIntegrable (fun s ↦ |q s|) volume 0 1 := hq.abs
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hi_abs_q
    rcases eq_or_lt_of_le hQ₁_nn with hQ0 | _
    · have hq0_int : ∫ s in (0 : ℝ)..t, |q s| = 0 :=
        le_antisymm (by rw [← hQ0] at hqt_le; exact hqt_le)
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hφ.continuousOn.pow 2).mono (Icc_subset_Icc_right ht.2))
      have hi_M : IntervalIntegrable (fun s ↦ |q s| * max M 0) volume 0 t :=
        (hq.abs.mono_set hsub_0t).mul_const _
      have h0 : ∫ s in (0 : ℝ)..t, |q s| * φ s ^ 2 ≤ 0 := by
        calc ∫ s in (0 : ℝ)..t, |q s| * φ s ^ 2
            ≤ ∫ s in (0 : ℝ)..t, |q s| * max M 0 := by
              refine intervalIntegral.integral_mono_on ht.1 hi_abs_qφ2 hi_M fun s hs ↦ ?_
              have hMs : φ s ^ 2 ≤ M := by simpa [Real.norm_eq_abs, abs_sq] using hM s hs
              exact mul_le_mul_of_nonneg_left (hMs.trans (le_max_left M 0)) (abs_nonneg _)
          _ = (∫ s in (0 : ℝ)..t, |q s|) * max M 0 := intervalIntegral.integral_mul_const _ _
          _ = 0 := by rw [hq0_int, zero_mul]
      have hp1 : 0 ≤ ∫ s in (0 : ℝ)..t, φ' s ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
      have hp2 : 0 ≤ Q₁ ^ 2 * ∫ s in (0 : ℝ)..t, φ s ^ 2 :=
        mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      linarith
    · let K : ℝ := 2 * ∫ u in (0 : ℝ)..t, |φ u| * |φ' u|
      have hK_nn : 0 ≤ K := mul_nonneg zero_le_two
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
      have hi_K : IntervalIntegrable (fun s ↦ |q s| * K) volume 0 t :=
        (hq.abs.mono_set hsub_0t).mul_const _
      calc ∫ s in (0 : ℝ)..t, |q s| * φ s ^ 2
          ≤ ∫ s in (0 : ℝ)..t, |q s| * K :=
            intervalIntegral.integral_mono_on ht.1 hi_abs_qφ2 hi_K fun s hs ↦
              mul_le_mul_of_nonneg_left (h_sup s hs) (abs_nonneg _)
        _ = (∫ s in (0 : ℝ)..t, |q s|) * K := intervalIntegral.integral_mul_const _ _
        _ ≤ Q₁ * K := mul_le_mul_of_nonneg_right hqt_le hK_nn
        _ = (2 * Q₁) * ∫ u in (0 : ℝ)..t, |φ u| * |φ' u| := by dsimp only [K]; ring
        _ ≤ (∫ u in (0 : ℝ)..t, φ' u ^ 2) + Q₁ ^ 2 * ∫ u in (0 : ℝ)..t, φ u ^ 2 := hi_amgm
  have hφ2_pos : 0 < ∫ s in (0 : ℝ)..t, φ s ^ 2 := by
    have hsol_t : IsHillSolOn q (lam : ℂ) (fun s ↦ (φ s : ℂ)) (fun s ↦ (φ' s : ℂ)) 0 t :=
      ⟨ht.1, (hφ.complex.continuousOn.mono (Icc_subset_Icc_right ht.2)),
        (hφ.complex.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)), fun s hs ↦
        hφ.complex.2.2.2 s ⟨hs.1, hs.2.trans ht.2⟩⟩
    obtain ⟨u, hu, hne⟩ := hsol_t.exists_ne_zero_of_init_ne_zero ht_pos (Or.inr (by simp [φ']))
    exact intervalIntegral.integral_pos ht_pos
      ((hφ.continuousOn.mono (Icc_subset_Icc_right ht.2)).pow 2) (fun _ _ ↦ sq_nonneg _)
      ⟨u, hu, sq_pos_iff.mpr (Complex.ofReal_ne_zero.mp hne)⟩
  have hle_mul : (-lam) * ∫ s in (0 : ℝ)..t, φ s ^ 2 ≤ Q₁ ^ 2 * ∫ s in (0 : ℝ)..t, φ s ^ 2 := by
    linarith
  have h_le_q : -lam ≤ Q₁ ^ 2 := le_of_mul_le_mul_right hle_mul hφ2_pos
  linarith

end MonotonicityAndBounds

end ODE
