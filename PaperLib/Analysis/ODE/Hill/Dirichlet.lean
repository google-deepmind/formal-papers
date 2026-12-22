/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hill.Prufer

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Modified Prüfer Phase and Ordered Dirichlet Eigenvalues for Hill Equations

Modified Prüfer phase, high-frequency phase asymptotics, and ordered Dirichlet eigenvalues for the
Hill equation `-y'' + q(x) y = λ y` with real integrable potential `q ∈ L¹([0, 1])`:

1. **Modified Prüfer phase and high-frequency bracketing**: `ODE.modPruferRhs`,
   `ODE.hillModPruferAngle`, `|hillPruferAngle q (s^2) x - hillModPruferAngle q s x| < π / 2`,
   quadrant-preserving threshold equivalences, `ODE.tendsto_hillPruferAngle_atTop`, and
   `ODE.hillPruferAngle_half_pi_mem_Ioo`.
2. **Ordered Dirichlet spectrum**: `ODE.existsUnique_hillPruferAngle_eq`, `ODE.hillDirichletEig`,
   `ODE.hillPruferAngle_hillDirichletEig`, `ODE.hillPhi_hillDirichletEig`,
   `ODE.strictMono_hillDirichletEig`, `ODE.sign_hillPhiDeriv_hillDirichletEig`,
   `ODE.sign_hillDiscriminant_hillDirichletEig` (`(-1)^{k+1} Δ(D_k) ≥ 2`),
   `ODE.hillDirichletEig_mem_Ioo_large`, and `ODE.tendsto_hillDirichletEig_atTop`.

## Main declarations

* `ODE.modPruferRhs`, `ODE.hillModPruferAngle`, `ODE.hillModPruferAngle_zero`,
  `ODE.continuousOn_hillModPruferAngle`, `ODE.abs_hillModPruferAngle_sub_le`,
  `ODE.abs_hillPruferAngle_sub_hillModPruferAngle_lt`,
  `ODE.hillPruferAngle_gt_mul_pi_iff_hillModPruferAngle`,
  `ODE.hillPruferAngle_lt_mul_pi_iff_hillModPruferAngle`,
  `ODE.tendsto_hillPruferAngle_atTop`, `ODE.hillPruferAngle_half_pi_mem_Ioo`.
* `ODE.existsUnique_hillPruferAngle_eq`, `ODE.hillDirichletEig`,
  `ODE.hillPruferAngle_hillDirichletEig`, `ODE.hillDirichletEig_eq_iff`,
  `ODE.hillPhi_hillDirichletEig`, `ODE.strictMono_hillDirichletEig`,
  `ODE.sign_hillPhiDeriv_hillDirichletEig`, `ODE.sign_hillDiscriminant_hillDirichletEig`,
  `ODE.hillDirichletEig_mem_Ioo_large`, `ODE.tendsto_hillDirichletEig_atTop`.

## References

* Alp Arslan Kıraç, *Some inverse problems associated with Hill operator*, arXiv:1504.06547
  (2015) (source licensed under CC-PDDC).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Modified Prüfer Phase and High-Frequency Asymptotics -/

section ModifiedPrufer

private lemma integrableOn_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- Right-hand side of the modified Prüfer phase ODE for `lam = s^2` (`s ≠ 0`):
`β'(t) = s - (q(t) / s) sin²(β)`. -/
@[expose] noncomputable def modPruferRhs (q : ℝ → ℝ) (s t β : ℝ) : ℝ :=
  s - (q t / s) * Real.sin β ^ 2

private lemma isCaratheodoryLipschitzOn_modPruferRhs (q : ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    (hq : IntervalIntegrable q volume 0 1) :
    IsCaratheodoryLipschitzOn (modPruferRhs q s) 0 1 (fun t ↦ |q t| / s) := by
  have hqI : IntegrableOn q (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
  refine ⟨zero_le_one, hqI.norm.div_const s, Eventually.of_forall fun _ ↦ by positivity,
    fun β ↦ ?_, ?_, Eventually.of_forall fun t α β ↦ ?_⟩
  · exact aestronglyMeasurable_const.sub
      (Integrable.aestronglyMeasurable ((hqI.div_const s).mul_const _))
  · simp [modPruferRhs]
  · have hsin_eq : Real.sin α ^ 2 - Real.sin β ^ 2 = Real.sin (α + β) * Real.sin (α - β) := by
      rw [Real.sin_add, Real.sin_sub]
      linear_combination Real.sin β ^ 2 * Real.cos_sq_add_sin_sq α -
        Real.sin α ^ 2 * Real.cos_sq_add_sin_sq β
    have hsin_le : |Real.sin α ^ 2 - Real.sin β ^ 2| ≤ |α - β| := by
      rw [hsin_eq, abs_mul]
      calc |Real.sin (α + β)| * |Real.sin (α - β)|
          ≤ 1 * |α - β| := mul_le_mul (Real.abs_sin_le_one _)
              (by simpa using Real.abs_sin_sub_sin_le (α - β) 0) (abs_nonneg _) zero_le_one
        _ = |α - β| := one_mul _
    have hdiff : modPruferRhs q s t α - modPruferRhs q s t β =
        -(q t / s) * (Real.sin α ^ 2 - Real.sin β ^ 2) := by
      simp only [modPruferRhs]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul, abs_neg, abs_div, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hsin_le (by positivity)

/-- Modified Prüfer phase `β(q, s, x)` for `lam = s^2` (`0 < s`), solving `β(0) = 0` and
`β'(x) = s - (q(x)/s) sin²(β(x))`. -/
noncomputable def hillModPruferAngle (q : ℝ → ℝ) (s x : ℝ) : ℝ := by
  classical
  exact if h : 0 < s ∧ IntervalIntegrable q volume 0 1 then
    (isCaratheodoryLipschitzOn_modPruferRhs q h.1 h.2).forwardSol 0 x
  else 0

private lemma hillModPruferAngle_eq_forwardSol {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {s : ℝ} (hs : 0 < s) :
    hillModPruferAngle q s = (isCaratheodoryLipschitzOn_modPruferRhs q hs hq).forwardSol 0 := by
  ext x; unfold hillModPruferAngle; rw [dite_eq_left ⟨hs, hq⟩]

@[simp, grind =]
theorem hillModPruferAngle_zero (q : ℝ → ℝ) (s : ℝ) : hillModPruferAngle q s 0 = 0 := by
  classical
  by_cases h : 0 < s ∧ IntervalIntegrable q volume 0 1
  · rw [hillModPruferAngle_eq_forwardSol h.2 h.1]
    exact (isCaratheodoryLipschitzOn_modPruferRhs q h.1 h.2).forwardSol_initial 0
  · unfold hillModPruferAngle; rw [dite_eq_right h]

/-- Spatial continuity of `hillModPruferAngle q s` on `[0, 1]` for `0 < s`. -/
theorem continuousOn_hillModPruferAngle {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {s : ℝ} (hs : 0 < s) : ContinuousOn (hillModPruferAngle q s) (Icc 0 1) := by
  rw [hillModPruferAngle_eq_forwardSol hq hs]
  exact (isCaratheodoryLipschitzOn_modPruferRhs q hs hq).continuousOn_forwardSol 0

/-- Error bound `|hillModPruferAngle q s 1 - s| ≤ (∫₀¹ |q|) / s` for `0 < s`. -/
theorem abs_hillModPruferAngle_sub_le {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {s : ℝ} (hs : 0 < s) :
    |hillModPruferAngle q s 1 - s| ≤ (∫ t in (0 : ℝ)..1, |q t|) / s := by
  rw [hillModPruferAngle_eq_forwardSol hq hs]
  have heq := (isCaratheodoryLipschitzOn_modPruferRhs q hs hq).forwardSol_eq_add_intervalIntegral
    0 1 (right_mem_Icc.mpr zero_le_one)
  simp only [zero_add, modPruferRhs] at heq
  let β := (isCaratheodoryLipschitzOn_modPruferRhs q hs hq).forwardSol 0
  have hqI : IntegrableOn q (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
  have hβ_c : ContinuousOn β (Icc 0 1) :=
    (isCaratheodoryLipschitzOn_modPruferRhs q hs hq).continuousOn_forwardSol 0
  have hsin2 : ContinuousOn (fun t ↦ Real.sin (β t) ^ 2) (Icc 0 1) :=
    (Real.continuous_sin.comp_continuousOn hβ_c).pow 2
  have hi2 : IntervalIntegrable (fun t ↦ (q t / s) * Real.sin (β t) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_mul_continuousOn (hqI.div_const s) hsin2)
  have hint_sub : ∫ t in (0 : ℝ)..1, (s - (q t / s) * Real.sin (β t) ^ 2) =
      s - ∫ t in (0 : ℝ)..1, (q t / s) * Real.sin (β t) ^ 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  rw [heq, hint_sub, sub_sub_cancel_left, abs_neg]
  calc |∫ t in (0 : ℝ)..1, (q t / s) * Real.sin (β t) ^ 2|
      ≤ ∫ t in (0 : ℝ)..1, |(q t / s) * Real.sin (β t) ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, |q t| / s := by
        refine intervalIntegral.integral_mono_on zero_le_one hi2.abs (hq.abs.div_const s)
          fun t _ ↦ ?_
        rw [abs_mul, abs_div, abs_of_pos hs, abs_pow]
        calc (|q t| / s) * |Real.sin (β t)| ^ 2
            ≤ (|q t| / s) * 1 ^ 2 := by gcongr; exact Real.abs_sin_le_one _
          _ = |q t| / s := by ring
    _ = (∫ t in (0 : ℝ)..1, |q t|) / s := intervalIntegral.integral_div s _

private lemma mod_polar_aux {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) {s : ℝ}
    (hs : 0 < s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    s * hillPhi q (s ^ 2) x * Real.cos (hillModPruferAngle q s x) -
      hillPhiDeriv q (s ^ 2) x * Real.sin (hillModPruferAngle q s x) = 0 := by
  let β := hillModPruferAngle q s
  let φ := hillPhi q (s ^ 2)
  let φ' := hillPhiDeriv q (s ^ 2)
  let u : ℝ → ℝ := fun t ↦ s * φ t * Real.cos (β t) - φ' t * Real.sin (β t)
  let g : ℝ → ℝ := fun t ↦ -(q t / s) * Real.sin (β t) * Real.cos (β t)
  have hφ_sol := isRealHillSolOn_hillPhi hq (s ^ 2)
  have hβ_ac : AbsolutelyContinuousOnInterval β 0 1 := by
    dsimp only [β]; rw [hillModPruferAngle_eq_forwardSol hq hs]
    exact (isCaratheodoryLipschitzOn_modPruferRhs q hs hq)
      |>.absolutelyContinuousOnInterval_forwardSol 0
  have hcos_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (β t)) 0 1 :=
    hβ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_cos.contDiffAt
  have hsin_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (β t)) 0 1 :=
    hβ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_sin.contDiffAt
  have hu_ac : AbsolutelyContinuousOnInterval u 0 1 :=
    (((hφ_sol.absolutelyContinuousOnInterval hq).const_mul s).mul hcos_ac).sub
      ((hφ_sol.absolutelyContinuousOnInterval_deriv hq).mul hsin_ac)
  have hu_c : ContinuousOn u (Icc 0 1) := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hu_ac.continuousOn
  have hqI : IntegrableOn q (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq
  have hgI : IntegrableOn (fun t ↦ |g t|) (Icc 0 1) := by
    have hc : ContinuousOn (fun t ↦ Real.sin (β t) * Real.cos (β t)) (Icc 0 1) :=
      (Real.continuous_sin.comp_continuousOn (continuousOn_hillModPruferAngle hq hs)).mul
        (Real.continuous_cos.comp_continuousOn (continuousOn_hillModPruferAngle hq hs))
    have hmul : IntegrableOn g (Icc 0 1) := by
      simpa only [g, Pi.neg_apply, mul_assoc] using
        integrableOn_mul_continuousOn (hqI.div_const s).neg hc
    exact hmul.norm
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 1), HasDerivAt u (g t * u t) t := by
    have hβ_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1),
        HasDerivAt β (modPruferRhs q s t (β t)) t := by
      dsimp only [β]; rw [hillModPruferAngle_eq_forwardSol hq hs]
      exact (isCaratheodoryLipschitzOn_modPruferRhs q hs hq).ae_hasDerivAt_forwardSol 0
    filter_upwards [hφ_sol.ae_hasDerivAt hq, hφ_sol.ae_hasDerivAt_deriv hq, hβ_ae]
      with t hφd hφ'd hβd
    have hcd := (Real.hasDerivAt_cos (β t)).comp t hβd
    have hsd := (Real.hasDerivAt_sin (β t)).comp t hβd
    refine (((hφd.const_mul s).mul hcd).sub (hφ'd.mul hsd)).congr_deriv ?_
    dsimp only [g, u, modPruferRhs, φ, φ', Function.comp_apply]
    have hqs : s * (q t / s) = q t := mul_div_cancel₀ (q t) hs.ne'
    have hsc : Real.cos (β t) ^ 2 + Real.sin (β t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β t)
    linear_combination s * (q t / s) * hillPhi q (s ^ 2) t * Real.sin (β t) * hsc +
      hillPhi q (s ^ 2) t * Real.sin (β t) * hqs
  have hgu_int : IntegrableOn (fun t ↦ g t * u t) (Icc 0 1) := by
    have hsc : ContinuousOn (fun t ↦ Real.sin (β t) * Real.cos (β t) * u t) (Icc 0 1) :=
      ((Real.continuous_sin.comp_continuousOn (continuousOn_hillModPruferAngle hq hs)).mul
        (Real.continuous_cos.comp_continuousOn (continuousOn_hillModPruferAngle hq hs))).mul hu_c
    simpa only [g, Pi.neg_apply, mul_assoc] using
      integrableOn_mul_continuousOn (hqI.div_const s).neg hsc
  have hint_eq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hgu_int).mp ⟨hu_ac, hderiv⟩
  have hu0 : u 0 = 0 := by simp [u, φ, φ', β]
  have hgr : ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ 0 + ∫ τ in (0 : ℝ)..t, |g τ| * |u τ| := by
    intro t ht
    have heq : u t = ∫ τ in (0 : ℝ)..t, g τ * u τ := by simpa [hu0] using hint_eq t ht
    rw [heq, zero_add]
    calc |∫ τ in (0 : ℝ)..t, g τ * u τ|
        ≤ ∫ τ in (0 : ℝ)..t, |g τ * u τ| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ = ∫ τ in (0 : ℝ)..t, |g τ| * |u τ| :=
          intervalIntegral.integral_congr fun τ _ ↦ abs_mul _ _
  have hbd := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_c.abs hgI
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hgr x hx
  rw [zero_mul] at hbd
  exact abs_nonpos_iff.mp hbd

private lemma mod_polar_amp_pos {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) {s : ℝ}
    (hs : 0 < s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < s * hillPhi q (s ^ 2) x * Real.sin (hillModPruferAngle q s x) +
      hillPhiDeriv q (s ^ 2) x * Real.cos (hillModPruferAngle q s x) := by
  let β := hillModPruferAngle q s
  let φ := hillPhi q (s ^ 2)
  let φ' := hillPhiDeriv q (s ^ 2)
  let v : ℝ → ℝ := fun t ↦ s * φ t * Real.sin (β t) + φ' t * Real.cos (β t)
  have hsq : ∀ t ∈ Icc (0 : ℝ) 1, v t ^ 2 = (s * φ t) ^ 2 + φ' t ^ 2 := fun t ht ↦ by
    have hu := mod_polar_aux hq hs ht
    dsimp only [v, φ, φ', β]
    linear_combination
      ((s * hillPhi q (s ^ 2) t) ^ 2 + hillPhiDeriv q (s ^ 2) t ^ 2) *
        Real.cos_sq_add_sin_sq (hillModPruferAngle q s t) -
      (s * hillPhi q (s ^ 2) t * Real.cos (hillModPruferAngle q s t) -
        hillPhiDeriv q (s ^ 2) t * Real.sin (hillModPruferAngle q s t)) * hu
  have hv_c : ContinuousOn v (Icc 0 1) := by
    have hφ_c := (isRealHillSolOn_hillPhi hq (s ^ 2)).continuousOn
    have hφ'_c := (isRealHillSolOn_hillPhi hq (s ^ 2)).continuousOn_deriv
    have hβ_c := continuousOn_hillModPruferAngle hq hs
    exact ((continuousOn_const.mul hφ_c).mul (Real.continuous_sin.comp_continuousOn hβ_c)).add
      (hφ'_c.mul (Real.continuous_cos.comp_continuousOn hβ_c))
  have hv_ne : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 := fun t ht hvt ↦ by
    have h := hsq t ht
    rw [hvt, zero_pow two_ne_zero] at h
    have hpos := hillPhi_sq_add_deriv_sq_pos hq (s ^ 2) ht
    have hs2 : 0 < (s * φ t) ^ 2 + φ' t ^ 2 := by
      dsimp only [φ, φ']
      rcases eq_or_ne (hillPhi q (s ^ 2) t) 0 with h0 | hne
      · simp only [h0, mul_zero, zero_pow two_ne_zero, zero_add] at hpos ⊢; exact hpos
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hs.ne' hne)) (sq_nonneg _)
    exact hs2.ne h
  by_contra hle; push Not at hle
  have hlt : v x < 0 := lt_of_le_of_ne hle (hv_ne x hx)
  obtain ⟨t, ht, hvt⟩ := intermediate_value_Icc' hx.1 (hv_c.mono (Icc_subset_Icc_right hx.2))
    ⟨hlt.le, by simp [v, φ, φ', β]⟩
  exact hv_ne t ⟨ht.1, ht.2.trans hx.2⟩ hvt

private lemma mod_polar_sin_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) {s : ℝ}
    (hs : 0 < s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    s * hillPhi q (s ^ 2) x =
      (s * hillPhi q (s ^ 2) x * Real.sin (hillModPruferAngle q s x) +
        hillPhiDeriv q (s ^ 2) x * Real.cos (hillModPruferAngle q s x)) *
      Real.sin (hillModPruferAngle q s x) := by
  have hu := mod_polar_aux hq hs hx
  linear_combination Real.cos (hillModPruferAngle q s x) * hu -
    s * hillPhi q (s ^ 2) x * Real.cos_sq_add_sin_sq (hillModPruferAngle q s x)

private lemma sin_sub_int_mul_pi (θ : ℝ) (k : ℤ) :
    Real.sin (θ - (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.sin θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, sub_add_eq_sub_sub, Real.sin_sub_pi, ih,
      zpow_add₀ (by norm_num), zpow_one]; ring
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_sub_eq_add_sub, add_sub_right_comm,
      Real.sin_add_pi, ih, zpow_sub₀ (by norm_num), zpow_one]; ring

/-- Proximity between the standard and modified Prüfer angles for `lam = s^2` (`0 < s`):
`|hillPruferAngle q (s ^ 2) x - hillModPruferAngle q s x| < Real.pi / 2`. -/
theorem abs_hillPruferAngle_sub_hillModPruferAngle_lt {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {s : ℝ} (hs : 0 < s) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |hillPruferAngle q (s ^ 2) x - hillModPruferAngle q s x| < Real.pi / 2 := by
  let α := hillPruferAngle q (s ^ 2)
  let β := hillModPruferAngle q s
  let diff : ℝ → ℝ := fun t ↦ α t - β t
  have hcos_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.cos (diff t) := fun t ht ↦ by
    let r := hillPruferAmp q (s ^ 2) t
    let R := s * hillPhi q (s ^ 2) t * Real.sin (β t) + hillPhiDeriv q (s ^ 2) t * Real.cos (β t)
    have hr : 0 < r := hillPruferAmp_pos hq (s ^ 2) ht
    have hR : 0 < R := mod_polar_amp_pos hq hs ht
    have hsφ : s * hillPhi q (s ^ 2) t = R * Real.sin (β t) := mod_polar_sin_eq hq hs ht
    have hφ' : hillPhiDeriv q (s ^ 2) t = R * Real.cos (β t) := by
      have hu := mod_polar_aux hq hs ht
      dsimp only [R, β]
      linear_combination (-Real.sin (hillModPruferAngle q s t)) * hu -
        hillPhiDeriv q (s ^ 2) t * Real.cos_sq_add_sin_sq (hillModPruferAngle q s t)
    have hprod : r * R * Real.cos (diff t) =
        s * hillPhi q (s ^ 2) t ^ 2 + hillPhiDeriv q (s ^ 2) t ^ 2 := by
      have h1 := hillPhi_eq_polar hq (s ^ 2) ht
      have h2 := hillPhiDeriv_eq_polar hq (s ^ 2) ht
      dsimp only [diff]
      rw [Real.cos_sub]
      calc r * R * (Real.cos (α t) * Real.cos (β t) + Real.sin (α t) * Real.sin (β t))
          = (r * Real.cos (α t)) * (R * Real.cos (β t)) +
              (r * Real.sin (α t)) * (R * Real.sin (β t)) := by ring
        _ = hillPhiDeriv q (s ^ 2) t * hillPhiDeriv q (s ^ 2) t +
              hillPhi q (s ^ 2) t * (s * hillPhi q (s ^ 2) t) := by rw [← h2, ← hφ', ← h1, ← hsφ]
        _ = s * hillPhi q (s ^ 2) t ^ 2 + hillPhiDeriv q (s ^ 2) t ^ 2 := by ring
    have hsum_pos : 0 < s * hillPhi q (s ^ 2) t ^ 2 + hillPhiDeriv q (s ^ 2) t ^ 2 := by
      have hpos := hillPhi_sq_add_deriv_sq_pos hq (s ^ 2) ht
      rcases eq_or_ne (hillPhi q (s ^ 2) t) 0 with h0 | hne
      · simp only [h0, zero_pow two_ne_zero, mul_zero, zero_add] at hpos ⊢; exact hpos
      · exact add_pos_of_pos_of_nonneg (mul_pos hs (sq_pos_of_ne_zero hne)) (sq_nonneg _)
    rw [← hprod] at hsum_pos
    exact (pos_iff_pos_of_mul_pos hsum_pos).mp (mul_pos hr hR)
  have hdiff_c : ContinuousOn diff (Icc 0 1) :=
    (continuousOn_hillPruferAngle hq (s ^ 2)).sub (continuousOn_hillModPruferAngle hq hs)
  by_contra hge; push Not at hge
  have hdiff0 : diff 0 = 0 := by simp [diff, α, β]
  rcases le_or_gt 0 (diff x) with hd | hd
  · rw [abs_of_nonneg hd] at hge
    have hmem : Real.pi / 2 ∈ Icc (diff 0) (diff x) := ⟨by rw [hdiff0]; positivity, hge⟩
    obtain ⟨t, ht, hdt⟩ :=
      intermediate_value_Icc hx.1 (hdiff_c.mono (Icc_subset_Icc_right hx.2)) hmem
    have hc := hcos_pos t ⟨ht.1, ht.2.trans hx.2⟩
    rw [hdt, Real.cos_pi_div_two] at hc
    exact lt_irrefl 0 hc
  · rw [abs_of_neg hd] at hge
    have hmem : -(Real.pi / 2) ∈ Icc (diff x) (diff 0) :=
      ⟨by linarith, by rw [hdiff0]; linarith [Real.pi_pos]⟩
    obtain ⟨t, ht, hdt⟩ :=
      intermediate_value_Icc' hx.1 (hdiff_c.mono (Icc_subset_Icc_right hx.2)) hmem
    have hc := hcos_pos t ⟨ht.1, ht.2.trans hx.2⟩
    rw [hdt, Real.cos_neg, Real.cos_pi_div_two] at hc
    exact lt_irrefl 0 hc

/-- Quadrant-preservation between standard and modified Prüfer angles: for `0 < s`, `x ∈ [0, 1]`,
and `k : ℤ`, `k * π < hillPruferAngle q (s^2) x` iff `k * π < hillModPruferAngle q s x`. -/
theorem hillPruferAngle_gt_mul_pi_iff_hillModPruferAngle {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {s : ℝ} (hs : 0 < s) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    (k : ℝ) * Real.pi < hillPruferAngle q (s ^ 2) x ↔
      (k : ℝ) * Real.pi < hillModPruferAngle q s x := by
  let α := hillPruferAngle q (s ^ 2) x
  let β := hillModPruferAngle q s x
  have hdiff_ab := abs_hillPruferAngle_sub_hillModPruferAngle_lt hq hs hx
  let R := s * hillPhi q (s ^ 2) x * Real.sin β + hillPhiDeriv q (s ^ 2) x * Real.cos β
  have hR : 0 < R := mod_polar_amp_pos hq hs hx
  have hsφ : s * hillPhi q (s ^ 2) x = R * Real.sin β := mod_polar_sin_eq hq hs hx
  have hφ : hillPhi q (s ^ 2) x = hillPruferAmp q (s ^ 2) x * Real.sin α :=
    hillPhi_eq_polar hq (s ^ 2) hx
  have hprod_sin : 0 ≤ Real.sin α * Real.sin β := by
    have heq : (s * hillPruferAmp q (s ^ 2) x) * (Real.sin α * Real.sin β) =
        R * Real.sin β ^ 2 := by
      calc (s * hillPruferAmp q (s ^ 2) x) * (Real.sin α * Real.sin β)
          = (s * (hillPruferAmp q (s ^ 2) x * Real.sin α)) * Real.sin β := by ring
        _ = (R * Real.sin β) * Real.sin β := by rw [← hφ, hsφ]
        _ = R * Real.sin β ^ 2 := by ring
    have hnonneg : 0 ≤ R * Real.sin β ^ 2 := mul_nonneg hR.le (sq_nonneg _)
    have hpos : 0 < s * hillPruferAmp q (s ^ 2) x :=
      mul_pos hs (hillPruferAmp_pos hq (s ^ 2) hx)
    exact nonneg_of_mul_nonneg_right (heq ▸ hnonneg) hpos
  have hprod_pos : 0 ≤ Real.sin (α - (k : ℝ) * Real.pi) * Real.sin (β - (k : ℝ) * Real.pi) := by
    rw [sin_sub_int_mul_pi α k, sin_sub_int_mul_pi β k,
      show ((-1 : ℝ) ^ k * Real.sin α) * ((-1 : ℝ) ^ k * Real.sin β) =
        ((-1 : ℝ) ^ k) ^ 2 * (Real.sin α * Real.sin β) by ring]
    exact mul_nonneg (sq_nonneg _) hprod_sin
  constructor <;> intro hgt
  · by_contra hle; push Not at hle
    have h1 : 0 < α - (k : ℝ) * Real.pi := sub_pos.mpr hgt
    have h2 : α - (k : ℝ) * Real.pi < Real.pi / 2 := by linarith [(abs_lt.mp hdiff_ab).2]
    have hs1 : 0 < Real.sin (α - (k : ℝ) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : hillPhi q (s ^ 2) x = 0 := by
        have hsinβ : Real.sin β = 0 := by dsimp only [β]; rw [heq]; exact Real.sin_int_mul_pi k
        have hsp : s * hillPhi q (s ^ 2) x = 0 := by rw [hsφ, hsinβ, mul_zero]
        exact (mul_eq_zero.mp hsp).resolve_left hs.ne'
      have hsinα : Real.sin α = 0 := (hillPhi_eq_zero_iff_sin_hillPruferAngle hq (s ^ 2) hx).mp h0
      have hsin0 : Real.sin (α - (k : ℝ) * Real.pi) = 0 := by
        rw [Real.sin_sub, Real.sin_int_mul_pi, mul_zero, sub_zero, hsinα, zero_mul]
      linarith
    · have h3 : -(Real.pi / 2) < β - (k : ℝ) * Real.pi := by linarith [(abs_lt.mp hdiff_ab).2]
      have h4 : β - (k : ℝ) * Real.pi < 0 := sub_neg.mpr hlt
      have hs2 : Real.sin (β - (k : ℝ) * Real.pi) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h4) (by linarith [Real.pi_pos])
        rwa [Real.sin_neg, neg_pos] at this
      linarith [mul_neg_of_pos_of_neg hs1 hs2]
  · by_contra hle; push Not at hle
    have h1 : 0 < β - (k : ℝ) * Real.pi := sub_pos.mpr hgt
    have h2 : β - (k : ℝ) * Real.pi < Real.pi / 2 := by linarith [(abs_lt.mp hdiff_ab).1]
    have hs2 : 0 < Real.sin (β - (k : ℝ) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : hillPhi q (s ^ 2) x = 0 :=
        (hillPhi_eq_zero_iff_hillPruferAngle hq (s ^ 2) hx).mpr ⟨k, heq⟩
      have hsinβ : Real.sin β = 0 := by
        have h := hsφ.symm; rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left hR.ne'
      have hsin0 : Real.sin (β - (k : ℝ) * Real.pi) = 0 := by
        rw [Real.sin_sub, Real.sin_int_mul_pi, mul_zero, sub_zero, hsinβ, zero_mul]
      linarith
    · have h3 : -(Real.pi / 2) < α - (k : ℝ) * Real.pi := by linarith [(abs_lt.mp hdiff_ab).1]
      have h4 : α - (k : ℝ) * Real.pi < 0 := sub_neg.mpr hlt
      have hs1 : Real.sin (α - (k : ℝ) * Real.pi) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h4) (by linarith [Real.pi_pos])
        rwa [Real.sin_neg, neg_pos] at this
      linarith [mul_neg_of_neg_of_pos hs1 hs2]

/-- Complementary threshold equivalence `< k * π` between `hillPruferAngle` and
`hillModPruferAngle`. -/
theorem hillPruferAngle_lt_mul_pi_iff_hillModPruferAngle {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {s : ℝ} (hs : 0 < s) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    hillPruferAngle q (s ^ 2) x < (k : ℝ) * Real.pi ↔
      hillModPruferAngle q s x < (k : ℝ) * Real.pi := by
  let α := hillPruferAngle q (s ^ 2) x
  let β := hillModPruferAngle q s x
  let R := s * hillPhi q (s ^ 2) x * Real.sin β + hillPhiDeriv q (s ^ 2) x * Real.cos β
  have hR : 0 < R := mod_polar_amp_pos hq hs hx
  have hsφ : s * hillPhi q (s ^ 2) x = R * Real.sin β := mod_polar_sin_eq hq hs hx
  have hdist : -(Real.pi / 2) < α - β ∧ α - β < Real.pi / 2 :=
    abs_lt.mp (abs_hillPruferAngle_sub_hillModPruferAngle_lt hq hs hx)
  have heq : α = (k : ℝ) * Real.pi ↔ β = (k : ℝ) * Real.pi := by
    constructor <;> intro h
    · have h0 : hillPhi q (s ^ 2) x = 0 :=
        (hillPhi_eq_zero_iff_hillPruferAngle hq (s ^ 2) hx).mpr ⟨k, h⟩
      have hRsin : R * Real.sin β = 0 := by rw [← hsφ, h0, mul_zero]
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hRsin).resolve_left hR.ne')
      have hab : α - β = ((k : ℝ) - m) * Real.pi := by rw [h, ← hm]; ring
      have h1 : ((k : ℝ) - m) * Real.pi < Real.pi := by linarith [hdist.2, Real.pi_pos]
      have h2 : -Real.pi < ((k : ℝ) - m) * Real.pi := by linarith [hdist.1, Real.pi_pos]
      have hk1 : (k : ℝ) < (m : ℝ) + 1 := by nlinarith [Real.pi_pos]
      have hm1 : (m : ℝ) < (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
      have hk_lt : k < m + 1 := by norm_cast at hk1
      have hm_lt : m < k + 1 := by norm_cast at hm1
      have hkm : k = m := by omega
      rw [← hm, hkm]
    · have h0 : hillPhi q (s ^ 2) x = 0 := by
        have hsinβ : Real.sin β = 0 := by rw [h]; exact Real.sin_int_mul_pi k
        have hs0 : s * hillPhi q (s ^ 2) x = 0 := by rw [hsφ, hsinβ, mul_zero]
        exact (mul_eq_zero.mp hs0).resolve_left hs.ne'
      obtain ⟨m, hm⟩ := (hillPhi_eq_zero_iff_hillPruferAngle hq (s ^ 2) hx).mp h0
      have hab : α - β = ((m : ℝ) - k) * Real.pi := by
        dsimp only [α, β] at h ⊢; rw [hm, h]; ring
      have h1 : ((m : ℝ) - k) * Real.pi < Real.pi := by linarith [hdist.2, Real.pi_pos]
      have h2 : -Real.pi < ((m : ℝ) - k) * Real.pi := by linarith [hdist.1, Real.pi_pos]
      have hm1 : (m : ℝ) < (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
      have hk1 : (k : ℝ) < (m : ℝ) + 1 := by nlinarith [Real.pi_pos]
      have hm_lt : m < k + 1 := by norm_cast at hm1
      have hk_lt : k < m + 1 := by norm_cast at hk1
      have hmk : m = k := by omega
      dsimp only [α]; rw [hm, hmk]
  have hgt := hillPruferAngle_gt_mul_pi_iff_hillModPruferAngle hq hs hx k
  change α < (k : ℝ) * Real.pi ↔ β < (k : ℝ) * Real.pi
  change (k : ℝ) * Real.pi < α ↔ (k : ℝ) * Real.pi < β at hgt
  constructor <;> intro hlt
  · exact lt_of_le_of_ne (not_lt.mp (fun h ↦ (lt_asymm hlt (hgt.mpr h))))
      (fun h ↦ hlt.ne (heq.mpr h))
  · exact lt_of_le_of_ne (not_lt.mp (fun h ↦ (lt_asymm hlt (hgt.mp h))))
      (fun h ↦ hlt.ne (heq.mp h))

/-- **High-frequency divergence**: `hillPruferAngle q lam 1 → +∞` as `lam → +∞`. -/
theorem tendsto_hillPruferAngle_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun lam ↦ hillPruferAngle q lam 1) atTop atTop := by
  let Q₁ : ℝ := ∫ t in (0 : ℝ)..1, |q t|
  have hQ₁ : 0 ≤ Q₁ :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
  rw [tendsto_atTop_atTop]
  intro B
  let s₀ : ℝ := max 1 (max (B + Real.pi / 2 + 1) Q₁)
  have hs₀_pos : 0 < s₀ := by positivity
  refine ⟨s₀ ^ 2, fun lam hlam ↦ ?_⟩
  have hmono : hillPruferAngle q (s₀ ^ 2) 1 ≤ hillPruferAngle q lam 1 :=
    (strictMono_hillPruferAngle hq).monotone hlam
  have hmod := abs_hillModPruferAngle_sub_le hq hs₀_pos
  have hdist := abs_hillPruferAngle_sub_hillModPruferAngle_lt hq hs₀_pos
    (right_mem_Icc.mpr zero_le_one)
  have hqs : Q₁ / s₀ ≤ 1 := (div_le_one hs₀_pos).mpr ((le_max_right _ _).trans (le_max_right _ _))
  have h1 := (abs_le.mp hmod).1
  have h2 := (abs_lt.mp hdist).1
  have hs₀_ge : B + Real.pi / 2 + 1 ≤ s₀ := (le_max_left _ _).trans (le_max_right _ _)
  linarith

/-- For sufficiently large `k : ℕ`,
`hillPruferAngle q (((k + 1 / 2) * π)^2) 1 ∈ (k π, (k + 1) π)`. -/
theorem hillPruferAngle_half_pi_mem_Ioo {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {k : ℕ} (hk : ∫ t in (0 : ℝ)..1, |q t| < (Real.pi / 2) * (((k : ℝ) + 1 / 2) * Real.pi)) :
    (k : ℝ) * Real.pi < hillPruferAngle q ((((k : ℝ) + 1 / 2) * Real.pi) ^ 2) 1 ∧
      hillPruferAngle q ((((k : ℝ) + 1 / 2) * Real.pi) ^ 2) 1 < ((k : ℝ) + 1) * Real.pi := by
  let s : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  have hs : 0 < s := by positivity
  have hmod := abs_hillModPruferAngle_sub_le hq hs
  have hqs : (∫ t in (0 : ℝ)..1, |q t|) / s < Real.pi / 2 := (div_lt_iff₀ hs).mpr hk
  have hβ_mem : (k : ℝ) * Real.pi < hillModPruferAngle q s 1 ∧
      hillModPruferAngle q s 1 < ((k : ℝ) + 1) * Real.pi := by
    have ha := abs_lt.mp (hmod.trans_lt hqs)
    exact ⟨by dsimp only [s] at ha; linarith, by dsimp only [s] at ha; linarith⟩
  have hk1 : (((k : ℤ) : ℝ) * Real.pi < hillPruferAngle q (s ^ 2) 1) :=
    (hillPruferAngle_gt_mul_pi_iff_hillModPruferAngle hq hs (right_mem_Icc.mpr zero_le_one) k).mpr
      (by push_cast; exact hβ_mem.1)
  have hk2 : (hillPruferAngle q (s ^ 2) 1 < (((k + 1 : ℤ) : ℝ) * Real.pi)) :=
    (hillPruferAngle_lt_mul_pi_iff_hillModPruferAngle hq hs (right_mem_Icc.mpr zero_le_one)
      (k + 1)).mpr (by push_cast; exact hβ_mem.2)
  push_cast at hk1 hk2
  exact ⟨hk1, hk2⟩

end ModifiedPrufer

/-! ### 2. Ordered Dirichlet Eigenvalues and Discriminant Extremal Sign -/

section DirichletSpectrum

/-- Existence and uniqueness of the `k`-th Dirichlet eigenvalue (`k = 0, 1, ...`), where
`hillPruferAngle q lam 1 = (k + 1) * π`. -/
theorem existsUnique_hillPruferAngle_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (k : ℕ) : ∃! lam : ℝ, hillPruferAngle q lam 1 = ((k : ℝ) + 1) * Real.pi := by
  let lamLo : ℝ := -(∫ s in (0 : ℝ)..1, |q s|) ^ 2 - 1
  have hlo : hillPruferAngle q lamLo 1 < ((k : ℝ) + 1) * Real.pi := by
    have h1 := hillPruferAngle_lt_pi_of_lt (lam := lamLo) hq (by dsimp only [lamLo]; linarith)
    have h2 : Real.pi ≤ ((k : ℝ) + 1) * Real.pi :=
      by nlinarith [Real.pi_pos, show (0 : ℝ) ≤ k by positivity]
    exact h1.trans_le h2
  obtain ⟨lamHi, hhi⟩ :=
    ((tendsto_atTop.mp (tendsto_hillPruferAngle_atTop hq) (((k : ℝ) + 1) * Real.pi)).and
      (eventually_ge_atTop lamLo)).exists
  obtain ⟨lam, _, hlam⟩ := intermediate_value_Icc hhi.2
    (continuous_hillPruferAngle hq (right_mem_Icc.mpr zero_le_one)).continuousOn
    ⟨hlo.le, hhi.1⟩
  exact ⟨lam, hlam, fun μ hμ ↦
    (strictMono_hillPruferAngle hq).injective (hμ.trans hlam.symm)⟩

/-- The `k`-th Dirichlet eigenvalue `D_k` (`k = 0, 1, ...`) of `-y'' + q(x) y = lam y` on `[0, 1]`,
uniquely characterized for `q ∈ L¹([0, 1])` by `hillPruferAngle q (D_k) 1 = (k + 1) * π`. -/
noncomputable def hillDirichletEig (q : ℝ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if hq : IntervalIntegrable q volume 0 1 then
    (existsUnique_hillPruferAngle_eq hq k).choose
  else 0

/-- Prüfer characterization of `hillDirichletEig`:
`hillPruferAngle q (hillDirichletEig q k) 1 = (k + 1) * Real.pi`. -/
@[simp]
theorem hillPruferAngle_hillDirichletEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (k : ℕ) : hillPruferAngle q (hillDirichletEig q k) 1 = ((k : ℝ) + 1) * Real.pi := by
  unfold hillDirichletEig
  rw [dite_eq_left hq]
  exact (existsUnique_hillPruferAngle_eq hq k).choose_spec.1

/-- Uniqueness characterization of `hillDirichletEig`. -/
theorem hillDirichletEig_eq_iff {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (k : ℕ)
    (lam : ℝ) :
    hillDirichletEig q k = lam ↔ hillPruferAngle q lam 1 = ((k : ℝ) + 1) * Real.pi := by
  constructor
  · rintro rfl; exact hillPruferAngle_hillDirichletEig hq k
  · intro h
    exact (strictMono_hillPruferAngle hq).injective
      ((hillPruferAngle_hillDirichletEig hq k).trans h.symm)

/-- Vanishing of `hillPhi` at `x = 1` for every Dirichlet eigenvalue `hillDirichletEig q k`. -/
theorem hillPhi_hillDirichletEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (k : ℕ) :
    hillPhi q (hillDirichletEig q k) 1 = 0 :=
  (hillPhi_eq_zero_iff_hillPruferAngle hq (hillDirichletEig q k)
    (right_mem_Icc.mpr zero_le_one)).mpr
    ⟨k + 1, by push_cast; exact hillPruferAngle_hillDirichletEig hq k⟩

/-- Strict monotonicity of the Dirichlet eigenvalues `k ↦ hillDirichletEig q k`. -/
theorem strictMono_hillDirichletEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    StrictMono (hillDirichletEig q) := by
  intro j k hjk
  by_contra hle; push Not at hle
  have h1 := (strictMono_hillPruferAngle hq).monotone hle
  rw [hillPruferAngle_hillDirichletEig hq k, hillPruferAngle_hillDirichletEig hq j] at h1
  have hj : (j : ℝ) < k := Nat.cast_lt.mpr hjk
  nlinarith [Real.pi_pos]

/-- Sign of `φ'(1)` at the `k`-th Dirichlet eigenvalue:
`0 < (-1) ^ (k + 1) * hillPhiDeriv q (hillDirichletEig q k) 1`. -/
theorem sign_hillPhiDeriv_hillDirichletEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (k : ℕ) : 0 < (-1 : ℝ) ^ (k + 1) * hillPhiDeriv q (hillDirichletEig q k) 1 := by
  rw [hillPhiDeriv_eq_polar hq (hillDirichletEig q k) (right_mem_Icc.mpr zero_le_one),
    hillPruferAngle_hillDirichletEig hq k,
    show (((k : ℝ) + 1) * Real.pi) = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi]
  have hsq : (-1 : ℝ) ^ (k + 1) * (hillPruferAmp q (hillDirichletEig q k) 1 * (-1 : ℝ) ^ (k + 1)) =
      hillPruferAmp q (hillDirichletEig q k) 1 := by
    rw [mul_left_comm, ← sq, ← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsq]
  exact hillPruferAmp_pos hq (hillDirichletEig q k) (right_mem_Icc.mpr zero_le_one)

/-- **Sign and magnitude of the Hill discriminant at Dirichlet eigenvalues**:
`2 ≤ (-1) ^ (k + 1) * hillDiscriminant q (hillDirichletEig q k)`. -/
theorem sign_hillDiscriminant_hillDirichletEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (k : ℕ) :
    2 ≤ (-1 : ℝ) ^ (k + 1) * hillDiscriminant q (hillDirichletEig q k) := by
  set D := hillDirichletEig q k
  have hdet := det_hillFundMat_eq_one hq D (right_mem_Icc.mpr zero_le_one)
  rw [Matrix.det_fin_two] at hdet
  rw [hillFundMat_def] at hdet; dsimp at hdet
  rw [hillPhi_hillDirichletEig hq k, zero_mul, sub_zero] at hdet
  set a := (-1 : ℝ) ^ (k + 1) * hillPhiDeriv q D 1
  have ha : 0 < a := sign_hillPhiDeriv_hillDirichletEig hq k
  have hinv : (-1 : ℝ) ^ (k + 1) * hillTheta q D 1 = a⁻¹ := by
    have hs : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_one_sq, one_pow]
    have hmul : a * ((-1 : ℝ) ^ (k + 1) * hillTheta q D 1) = 1 := by
      calc a * ((-1 : ℝ) ^ (k + 1) * hillTheta q D 1)
          = ((-1 : ℝ) ^ (k + 1)) ^ 2 * (hillTheta q D 1 * hillPhiDeriv q D 1) := by
            dsimp only [a]; ring
        _ = 1 := by rw [hs, hdet, mul_one]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hillDiscriminant_def, mul_add, hinv]
  change 2 ≤ a⁻¹ + a
  have hmul : 2 * a ≤ (a⁻¹ + a) * a := by
    calc 2 * a ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
      _ = a⁻¹ * a + a * a := by rw [inv_mul_cancel₀ ha.ne', sq]
      _ = (a⁻¹ + a) * a := (add_mul _ _ _).symm
  exact le_of_mul_le_mul_right hmul ha

/-- Large-`k` bracketing of the `k`-th Dirichlet eigenvalue between `((k + 1/2) π)²` and
`((k + 3/2) π)²`. -/
theorem hillDirichletEig_mem_Ioo_large {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {k : ℕ} (hk : ∫ t in (0 : ℝ)..1, |q t| < (Real.pi / 2) * (((k : ℝ) + 1 / 2) * Real.pi)) :
    (((k : ℝ) + 1 / 2) * Real.pi) ^ 2 < hillDirichletEig q k ∧
      hillDirichletEig q k < (((k : ℝ) + 3 / 2) * Real.pi) ^ 2 := by
  have hk1 := (hillPruferAngle_half_pi_mem_Ioo hq hk).2
  have hk2_cond : ∫ t in (0 : ℝ)..1, |q t| <
      (Real.pi / 2) * ((((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi) := by
    refine lt_trans hk ?_
    push_cast
    nlinarith [Real.pi_pos]
  have hk2 := (hillPruferAngle_half_pi_mem_Ioo hq hk2_cond).1
  push_cast at hk2
  rw [← hillPruferAngle_hillDirichletEig hq k] at hk1 hk2
  have hlt1 := (strictMono_hillPruferAngle hq).lt_iff_lt.mp hk1
  have hlt2 := (strictMono_hillPruferAngle hq).lt_iff_lt.mp hk2
  rw [show ((k : ℝ) + 1 + 1 / 2) = (k : ℝ) + 3 / 2 by ring] at hlt2
  exact ⟨hlt1, hlt2⟩

/-- Divergence of Dirichlet eigenvalues: `hillDirichletEig q k → +∞` as `k → ∞`. -/
theorem tendsto_hillDirichletEig_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (hillDirichletEig q) atTop atTop := by
  let Q₁ : ℝ := ∫ t in (0 : ℝ)..1, |q t|
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * Q₁ / Real.pi ^ 2)
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (max B 0)
  refine ⟨max K₀ K₁, fun k hk ↦ ?_⟩
  have hcond : Q₁ < (Real.pi / 2) * (((k : ℝ) + 1 / 2) * Real.pi) := by
    have hk0 : (K₀ : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)
    have hlt : 2 * Q₁ / Real.pi ^ 2 < (k : ℝ) := hK₀.trans_le hk0
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hmul := (div_lt_iff₀ hpi2).mp hlt
    nlinarith [Real.pi_pos]
  have hlo := (hillDirichletEig_mem_Ioo_large hq hcond).1
  have hk1 : (K₁ : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
  have hB : max B 0 < k := hK₁.trans_le hk1
  have h1 : (k : ℝ) ≤ (((k : ℝ) + 1 / 2) * Real.pi) ^ 2 := by
    have hk_nn : (0 : ℝ) ≤ k := by positivity
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlin : (k : ℝ) + 1 ≤ ((k : ℝ) + 1 / 2) * Real.pi := by nlinarith
    nlinarith
  linarith [le_max_left B 0]

end DirichletSpectrum

end ODE
