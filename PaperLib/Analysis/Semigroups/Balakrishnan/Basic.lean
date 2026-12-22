module

public import PaperLib.Analysis.Semigroups.KorevaarNewman
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds

/-!
# Balakrishnan Fractional Inverse Powers on `(0, 1)`

This module constructs the **Balakrishnan fractional inverse powers** $(-A)^{-\theta}$ for
$0 < \theta < 1$ of uniformly bounded complex-linear $C_0$-semigroups $(S(t))_{t \ge 0}$ on
complex Banach spaces $X$ with $0 \in \rho(A)$, and establishes their core analytic and algebraic
properties:

* `StronglyContinuousSemigroup.integrableOn_rpow_neg_smul_resolvent`: operator-norm
  integrability of $s \mapsto s^{-\theta} R(s, A)$ on $(0, \infty)$.
* `StronglyContinuousSemigroup.balakrishnanInv`: for $0 < \theta < 1$,
  $$(-A)^{-\theta} = \frac{\sin(\pi\theta)}{\pi} \int_0^\infty s^{-\theta} R(s, A)\,\mathrm{d}s.$$
* Moment inequality `norm_balakrishnanInv_apply_le`:
  $$\|(-A)^{-\theta} y\| \le (1 + 2 M) \|R(0, A) y\|^\theta \|y\|^{1 - \theta}.$$
* Sub-unit composition laws: `balakrishnanInv_comp_sub_one`
  ($J_\theta \circ J_{1 - \theta} = R(0, A)$) and `balakrishnanInv_comp_add`
  ($J_u \circ J_v = J_{u + v}$ for $u, v > 0$ with $u + v < 1$).
* Commutativity with resolvents (`resolvent_balakrishnanInv_comm`) and with the semigroup
  (`realOperator_balakrishnanInv_comm`).
* Nontrivial concrete witness on $\mathbb{C}$ evaluating `balakrishnanInv` for the damped
  semigroup $S(t) = e^{-t} I$ (`balakrishnanInv_expNegOne_eq_id`).

General negative fractional powers $(-A)^{-r}$ for all $r \ge 0$, their full additive semigroup
law, moment interpolation for $r \ge 1$, and resolvent product bounds are developed in
`PaperLib.Analysis.Semigroups.Balakrishnan`.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.integrableOn_rpow_neg_smul_resolvent`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.balakrishnanInv`,
  `balakrishnanInv_def`, `balakrishnanInv_apply`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_balakrishnanInv_apply_le`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.balakrishnanInv_comp_sub_one`,
  `balakrishnanInv_comp_add`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_balakrishnanInv_comm`,
  `realOperator_balakrishnanInv_comm`
* `TauCeti.Semigroups.expNegOne_isComplexLinear`,
  `TauCeti.Semigroups.balakrishnanInv_expNegOne_eq_id`
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### Section 1: Scalar Beta-function and Gamma-function integrals -/

section ScalarBeta

private lemma integrableOn_rpow_neg_div_add_Ioi {θ a : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 < a) : IntegrableOn (fun s : ℝ ↦ s ^ (-θ) / (a + s)) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioo 0 a ∪ Ici a from Set.ext fun x ↦
    ⟨fun hx ↦ (lt_or_ge x a).imp (⟨hx, ·⟩) fun hax ↦ hax,
     fun h ↦ h.elim And.left (lt_of_lt_of_le ha)⟩]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun s : ℝ ↦ a⁻¹ * s ^ (-θ)) (Ioo 0 a) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul a⁻¹
    refine h1.mono' (ContinuousOn.aestronglyMeasurable (fun s hs ↦
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs.1.ne')).div
        (continuousAt_const.add continuousAt_id)
        (show a + s ≠ 0 by linarith [hs.1])).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) (by linarith [hs.1])),
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (by linarith [hs.1]))
      (Real.rpow_nonneg hs.1.le _)
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) ha).mono'
      (ContinuousOn.aestronglyMeasurable (fun s hs ↦
        ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (lt_trans ha hs).ne')).div
          (continuousAt_const.add continuousAt_id)
          (show a + s ≠ 0 by linarith [mem_Ioi.mp hs])).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans ha hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith)),
      Real.rpow_sub hs0, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) hs0 (by linarith)

private lemma integral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(r * t)) = r ^ (-a) * Real.Gamma a := by
  have hc := Complex.integral_cpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < (a : ℂ).re by simpa) hr
  have hL : ((∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(r * t)) : ℝ) : ℂ) =
      ∫ (t : ℝ) in Ioi 0, (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((r : ℂ) * t)) := by
    rw [show ((∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(r * t)) : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ), ((t ^ (a - 1) * Real.exp (-(r * t)) : ℝ) : ℂ) from
      (integral_ofReal (f := fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t)))).symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]; congr 1
    rw [Complex.ofReal_cpow (mem_Ioi.mp ht).le]; norm_cast
  have hR : ((r ^ (-a) * Real.Gamma a : ℝ) : ℂ) =
      (1 / (r : ℂ)) ^ (a : ℂ) * Complex.Gamma (a : ℂ) := by
    rw [Complex.ofReal_mul, Complex.Gamma_ofReal]; congr 1
    rw [show (1 / (r : ℂ)) = ((r⁻¹ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (inv_pos.mpr hr).le, Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  exact Complex.ofReal_injective (hL.trans (hc.trans hR.symm))

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have hchg : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) (Ioi (r * 0)) := by
    simpa only [mul_zero] using Real.GammaIntegral_convergent ha
  have hcomp : IntegrableOn (fun t : ℝ ↦ r ^ (1 - a) * (Real.exp (-(r * t)) * (r * t) ^ (a - 1)))
      (Ioi 0) := ((integrableOn_Ioi_comp_mul_left_iff _ 0 hr).mpr hchg).const_mul (r ^ (1 - a))
  refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow hr.le (mem_Ioi.mp ht).le]
  have hrpow : r ^ (1 - a) * r ^ (a - 1) = 1 := by rw [← Real.rpow_add hr]; norm_num
  linear_combination t ^ (a - 1) * Real.exp (-(r * t)) * hrpow

private lemma integral_rpow_mul_sub_rpow_Ioo {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ u in Ioo (0 : ℝ) t, u ^ (a - 1) * (t - u) ^ (b - 1) =
      t ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hscaled := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) ht
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] at hscaled
  have hL : ((∫ u in Ioo (0 : ℝ) t, u ^ (a - 1) * (t - u) ^ (b - 1) : ℝ) : ℂ) =
      ∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) - u) ^ ((b : ℂ) - 1) := by
    rw [show ((∫ u in Ioo (0 : ℝ) t, u ^ (a - 1) * (t - u) ^ (b - 1) : ℝ) : ℂ) =
        ∫ u in Ioo (0 : ℝ) t, ((u ^ (a - 1) * (t - u) ^ (b - 1) : ℝ) : ℂ) from
      (integral_ofReal (f := fun u : ℝ ↦ u ^ (a - 1) * (t - u) ^ (b - 1))).symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
      Complex.ofReal_cpow (sub_pos.mpr hu.2).le]; norm_cast
  have hR : ((t ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) : ℝ) : ℂ) =
      (t : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) *
        (Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) / Complex.Gamma ((a : ℂ) + (b : ℂ))) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow ht.le,
      ← Complex.Gamma_ofReal]; norm_cast
  exact Complex.ofReal_injective (hL.trans (hscaled.trans hR.symm))

private lemma integrableOn_rpow_mul_sub_rpow_Ioo {a b t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (ht0 : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (t - u) ^ (b - 1)) (Ioo 0 t) := by
  have hmid : 0 < t / 2 := half_pos ht0
  rw [show Ioo (0 : ℝ) t = Ioc 0 (t / 2) ∪ Ioo (t / 2) t from Set.ext fun u ↦
    ⟨fun ⟨h0, ht⟩ ↦ (le_or_gt u (t / 2)).imp (⟨h0, ·⟩) (⟨·, ht⟩),
     fun h ↦ h.elim (fun ⟨h0, h⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h, ht⟩ ↦ ⟨by linarith, ht⟩)⟩]
  refine IntegrableOn.union ?_ ?_
  · have hdom1 : IntegrableOn (fun u : ℝ ↦ (t / 2) ^ (b - 1) * u ^ (a - 1)) (Ioc 0 (t / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hmid.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    refine hdom1.mono' (ContinuousOn.aestronglyMeasurable (fun u hu ↦
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hu.1.ne')).mul
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
          (Or.inl (show t - u ≠ 0 by linarith [hu.2])))).continuousWithinAt)
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (by linarith [hu.2]) _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hmid (by linarith [hu.2]) (by linarith))
      (Real.rpow_nonneg hu.1.le _)
  · have hdom2 : IntegrableOn (fun u : ℝ ↦ (t / 2) ^ (a - 1) * (t - u) ^ (b - 1))
        (Ioo (t / 2) t) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hsub : IntervalIntegrable (fun v : ℝ ↦ v ^ (b - 1)) volume (t - t / 2) 0 :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).symm
      exact (by simpa using hsub.comp_sub_left t :
        IntervalIntegrable (fun u : ℝ ↦ (t - u) ^ (b - 1)) volume (t / 2) t).const_mul _
    refine hdom2.mono' (ContinuousOn.aestronglyMeasurable (fun u hu ↦
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (lt_trans hmid hu.1).ne')).mul
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
          (Or.inl (sub_pos.mpr hu.2).ne'))).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := lt_trans hmid hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
      (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hmid hu.1.le (by linarith))
      (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)

end ScalarBeta

/-! ### Section 2: Balakrishnan fractional inverse powers on `(0, 1)` -/

section Balakrishnan

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma norm_realOperator_apply_le {S : StronglyContinuousSemigroup X}
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S.realOperator t x‖ ≤ M * ‖x‖ := by
  have h := hb.bound t ht; rw [zero_mul, Real.exp_zero, mul_one] at h
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

/-- Real-axis resolvent decay bound `‖R(s, A)‖ ≤ 2 ((1 + M) ‖R(0, A)‖ + M) / (1 + s)` for `s > 0`
when `S` is uniformly bounded (`HasGrowthBound 0 M`) and `0 ∈ ρ(A)`. -/
theorem norm_resolvent_real_le_div_one_add {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) {s : ℝ} (hs : 0 < s) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ)‖ ≤
      2 * ((1 + M) * ‖LinearPMap.resolvent (S.complexGenerator hS) 0‖ + M) / (1 + s) := by
  set A := S.complexGenerator hS
  have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using hs
  have hs_mem := S.mem_continuousResolventSet_complexGenerator hS hb hs_re
  have hhy : ‖A.resolvent (s : ℂ)‖ ≤ M / s := by
    simpa using S.norm_resolvent_complexGenerator_le hS hb hs_re
  have hM0 : 0 < M := zero_lt_one.trans_le hb.one_le
  rw [le_div_iff₀ (by positivity)]
  by_cases hs1 : s ≤ 1
  · have hRs : A.resolvent (s : ℂ) =
        A.resolvent 0 - (s : ℂ) • (A.resolvent 0 ∘L A.resolvent (s : ℂ)) :=
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp
        (by simpa using LinearPMap.resolvent_sub_resolvent h0 hs_mem)).symm
    have hnorm0 : ‖A.resolvent (s : ℂ)‖ ≤ (1 + M) * ‖A.resolvent 0‖ := by
      rw [hRs]
      calc ‖A.resolvent 0 - (s : ℂ) • (A.resolvent 0 ∘L A.resolvent (s : ℂ))‖
          ≤ ‖A.resolvent 0‖ + s * (‖A.resolvent 0‖ * (M / s)) :=
            (norm_sub_le _ _).trans <| add_le_add le_rfl <| by
              rw [norm_smul, Complex.norm_of_nonneg hs.le]
              exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left hhy (norm_nonneg (A.resolvent 0)))) hs.le
        _ = (1 + M) * ‖A.resolvent 0‖ := by field_simp [hs.ne']
    exact (mul_le_mul hnorm0 (by linarith : 1 + s ≤ 2) (by positivity) (by positivity)).trans
      (by linarith [norm_nonneg (A.resolvent 0)])
  · push Not at hs1
    exact (mul_le_mul hhy (by linarith : 1 + s ≤ 2 * s) (by positivity) (by positivity)).trans
      (by field_simp [hs.ne']; linarith [show 0 ≤ (1 + M) * ‖A.resolvent 0‖ by positivity])

private lemma aestronglyMeasurable_rpow_smul_resolvent_add {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) (r : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    AEStronglyMeasurable (fun s : ℝ ↦
      (s ^ (-r) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hs_re : (0 : ℝ) < ((s + ε : ℝ) : ℂ).re := by simpa using add_pos_of_pos_of_nonneg hs0 hε
  have hs_mem := S.mem_continuousResolventSet_complexGenerator hS hb hs_re
  exact ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs0.ne')).smul
    (ContinuousAt.comp (f := fun u : ℝ ↦ ((u + ε : ℝ) : ℂ))
      (LinearPMap.analyticOnNhd_resolvent _ _ hs_mem).continuousAt
      (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousAt)
    ).continuousWithinAt

/-- Integrability of `s ↦ (s ^ (-θ) : ℝ) • R(s, A)` in operator norm on `(0, ∞)` when
`0 < θ < 1`, `S` is uniformly bounded, and `0 ∈ ρ(A)`. -/
theorem integrableOn_rpow_neg_smul_resolvent {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IntegrableOn
      (fun s : ℝ ↦ (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ))
      (Ioi 0) := by
  set C₀ := 2 * ((1 + M) * ‖LinearPMap.resolvent (S.complexGenerator hS) 0‖ + M)
  have hmeas := aestronglyMeasurable_rpow_smul_resolvent_add hS hb θ le_rfl
  simp only [add_zero] at hmeas
  refine ((integrableOn_rpow_neg_div_add_Ioi hθ0 hθ1 zero_lt_one).const_mul C₀).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
  exact (mul_le_mul_of_nonneg_left (norm_resolvent_real_le_div_one_add hS hb h0 hs0)
    (Real.rpow_nonneg hs0.le _)).trans_eq (by ring)

/-- **Balakrishnan fractional inverse power** `(-A)^{-θ}` for `0 < θ < 1`:
`balakrishnanInv S hS θ = (sin (π θ) / π) • ∫ s in Ioi 0, s ^ (-θ) • R(s, A)`. -/
def balakrishnanInv (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (θ : ℝ) :
    X →L[ℂ] X :=
  (Real.sin (Real.pi * θ) / Real.pi) •
    ∫ s in Ioi (0 : ℝ), (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ)

omit [CompleteSpace X] in
/-- Definitional unfolding of `balakrishnanInv`. -/
theorem balakrishnanInv_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (θ : ℝ) :
    S.balakrishnanInv hS θ =
      (Real.sin (Real.pi * θ) / Real.pi) •
        ∫ s in Ioi (0 : ℝ),
          (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ) := (rfl)

/-- Pointwise evaluation of `balakrishnanInv`:
`(balakrishnanInv S hS θ) x = (sin (π θ) / π) • ∫ s in Ioi 0, s ^ (-θ) • R(s, A) x`. -/
theorem balakrishnanInv_apply {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : X) :
    S.balakrishnanInv hS θ x =
      (Real.sin (Real.pi * θ) / Real.pi) •
        ∫ s in Ioi (0 : ℝ),
          (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ) x := by
  rw [balakrishnanInv_def, smul_apply]; congr 1
  let ev : (X →L[ℂ] X) →L[ℝ] X := (ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ
  exact (ev.integral_comp_comm (integrableOn_rpow_neg_smul_resolvent hS hb h0 hθ0 hθ1)).symm

omit [CompleteSpace X] in
private lemma resolvent_zero_pos_of_ne_zero {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {z : X} (hz0 : z ≠ 0) : 0 < ‖LinearPMap.resolvent (S.complexGenerator hS) 0 z‖ := by
  set A := S.complexGenerator hS
  refine norm_pos_iff.mpr fun hRz ↦ hz0 ?_
  have hbij := LinearPMap.smul_sub_apply_resolvent h0 z
  have hsub : (⟨A.resolvent 0 z, LinearPMap.resolvent_mem_domain h0 z⟩ : A.domain) = 0 :=
    Subtype.ext hRz
  simpa [hsub] using hbij.symm

/-- **Moment inequality for `balakrishnanInv`**: for `0 < θ < 1`, a uniformly bounded complex-linear
semigroup `S` with `S.HasGrowthBound 0 M`, `0 ∈ ρ(A)`, and every `y ∈ X`,
`‖(-A)^{-θ} y‖ ≤ (1 + 2 * M) * ‖R(0, A) y‖ ^ θ * ‖y‖ ^ (1 - θ)`. -/
theorem norm_balakrishnanInv_apply_le {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : X) :
    ‖S.balakrishnanInv hS θ y‖ ≤
      (1 + 2 * M) * ‖LinearPMap.resolvent (S.complexGenerator hS) 0 y‖ ^ θ * ‖y‖ ^ (1 - θ) := by
  set A := S.complexGenerator hS
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  by_cases hy0 : y = 0
  · subst hy0; simp [Real.zero_rpow h1θ.ne']
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hRy_pos : 0 < ‖A.resolvent 0 y‖ := resolvent_zero_pos_of_ne_zero hS h0 hy0
  set δ : ℝ := ‖y‖ / ‖A.resolvent 0 y‖
  have hδ_pos : 0 < δ := div_pos hy_pos hRy_pos
  have hsin_pos : 0 < Real.sin (Real.pi * θ) / Real.pi :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) Real.pi_pos
  rw [balakrishnanInv_apply hS hb h0 hθ0 hθ1 y, norm_smul, Real.norm_of_nonneg hsin_pos.le]
  have hint_vec : IntegrableOn (fun s : ℝ ↦ (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) y) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ X y).restrictScalars ℝ).integrable_comp
      (integrableOn_rpow_neg_smul_resolvent hS hb h0 hθ0 hθ1)
  rw [show Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ from (Ioc_union_Ioi_eq_Ioi hδ_pos.le).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_vec.mono_set Ioc_subset_Ioi_self) (hint_vec.mono_set (Ioi_subset_Ioi hδ_pos.le))]
  have hpart1 : ‖∫ s in Ioc 0 δ, (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) y‖ ≤
      (1 + M) * ‖A.resolvent 0 y‖ * (δ ^ (1 - θ) / (1 - θ)) := by
    have hint1 : IntegrableOn (fun s : ℝ ↦ (1 + M) * ‖A.resolvent 0 y‖ * s ^ (-θ)) (Ioc 0 δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    refine (norm_integral_le_of_norm_le hint1 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hs.1
      have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using hs0
      have hs_mem := S.mem_continuousResolventSet_complexGenerator hS hb hs_re
      have hhy : ‖A.resolvent (s : ℂ)‖ ≤ M / s := by
        simpa using S.norm_resolvent_complexGenerator_le hS hb hs_re
      have hcomm := congrArg (· y) (LinearPMap.resolvent_comm h0 hs_mem)
      dsimp at hcomm
      have hRs : A.resolvent (s : ℂ) y =
          A.resolvent 0 y - (s : ℂ) • A.resolvent (s : ℂ) (A.resolvent 0 y) :=
        eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp
          (by simpa [hcomm] using LinearPMap.resolvent_sub_resolvent_apply h0 hs_mem y)).symm
      have hnorm_y : ‖A.resolvent (s : ℂ) y‖ ≤ (1 + M) * ‖A.resolvent 0 y‖ := by
        rw [hRs]
        calc ‖A.resolvent 0 y - (s : ℂ) • A.resolvent (s : ℂ) (A.resolvent 0 y)‖
            ≤ ‖A.resolvent 0 y‖ + s * ((M / s) * ‖A.resolvent 0 y‖) :=
              (norm_sub_le _ _).trans <| add_le_add le_rfl <| by
                rw [norm_smul, Complex.norm_of_nonneg hs0.le]
                exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hhy (norm_nonneg (A.resolvent 0 y)))) hs0.le
          _ = (1 + M) * ‖A.resolvent 0 y‖ := by field_simp [hs0.ne']
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm_y (Real.rpow_nonneg hs0.le _)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hδ_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < -θ)),
        Real.zero_rpow (by linarith : -θ + 1 ≠ 0), sub_zero, show -θ + 1 = 1 - θ by ring]
  have hpart2 : ‖∫ s in Ioi δ, (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) y‖ ≤
      M * ‖y‖ * (δ ^ (-θ) / θ) := by
    have hint2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) hδ_pos).const_mul
      (M * ‖y‖)
    refine (norm_integral_le_of_norm_le hint2 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans hδ_pos hs
      have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using hs0
      have hhy : ‖A.resolvent (s : ℂ)‖ ≤ M / s := by
        simpa using S.norm_resolvent_complexGenerator_le hS hb hs_re
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hhy (norm_nonneg y)))
        (Real.rpow_nonneg hs0.le _)).trans_eq ?_
      rw [Real.rpow_sub hs0, Real.rpow_one]; ring
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hδ_pos,
        show -θ - 1 + 1 = -θ by ring]; ring
  have hsin1 : (Real.sin (Real.pi * θ) / Real.pi) / (1 - θ) ≤ 1 := by
    rw [div_le_one h1θ, div_le_iff₀ Real.pi_pos,
      show Real.pi * θ = Real.pi - Real.pi * (1 - θ) by ring, Real.sin_pi_sub]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * (1 - θ))]
  have hsin2 : (Real.sin (Real.pi * θ) / Real.pi) / θ ≤ 1 := by
    rw [div_le_one hθ0, div_le_iff₀ Real.pi_pos]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * θ)]
  set Q := ‖A.resolvent 0 y‖ ^ θ * ‖y‖ ^ (1 - θ)
  have hδ1 : ‖A.resolvent 0 y‖ * δ ^ (1 - θ) = Q := by
    dsimp [δ, Q]; rw [Real.div_rpow hy_pos.le hRy_pos.le]
    have hpow : ‖A.resolvent 0 y‖ / ‖A.resolvent 0 y‖ ^ (1 - θ) = ‖A.resolvent 0 y‖ ^ θ := by
      rw [Real.rpow_sub hRy_pos, Real.rpow_one, div_div_cancel₀ hRy_pos.ne']
    linear_combination ‖y‖ ^ (1 - θ) * hpow
  have hδ2 : ‖y‖ * δ ^ (-θ) = Q := by
    dsimp [δ, Q]; rw [Real.div_rpow hy_pos.le hRy_pos.le, Real.rpow_neg hRy_pos.le, div_inv_eq_mul]
    have hpow : ‖y‖ * ‖y‖ ^ (-θ) = ‖y‖ ^ (1 - θ) := by
      rw [show 1 - θ = 1 + (-θ) by ring, Real.rpow_add hy_pos, Real.rpow_one]
    linear_combination ‖A.resolvent 0 y‖ ^ θ * hpow
  calc (Real.sin (Real.pi * θ) / Real.pi) *
          ‖(∫ s in Ioc 0 δ, (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) y) +
            ∫ s in Ioi δ, (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) y‖
      ≤ ((Real.sin (Real.pi * θ) / Real.pi) / (1 - θ)) *
            ((1 + M) * (‖A.resolvent 0 y‖ * δ ^ (1 - θ))) +
          ((Real.sin (Real.pi * θ) / Real.pi) / θ) * (M * (‖y‖ * δ ^ (-θ))) :=
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpart1 hpart2))
          hsin_pos.le).trans_eq (by ring)
    _ = ((Real.sin (Real.pi * θ) / Real.pi) / (1 - θ)) * ((1 + M) * Q) +
          ((Real.sin (Real.pi * θ) / Real.pi) / θ) * (M * Q) := by rw [hδ1, hδ2]
    _ ≤ 1 * ((1 + M) * Q) + 1 * (M * Q) := by gcongr
    _ = (1 + 2 * M) * ‖A.resolvent 0 y‖ ^ θ * ‖y‖ ^ (1 - θ) := by dsimp [Q]; ring

private lemma damped_balakrishnan_eq_laplace {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (x : X) :
    (Real.sin (Real.pi * θ) / Real.pi) •
        (∫ s in Ioi (0 : ℝ),
          (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ) x) =
      (Real.Gamma θ)⁻¹ •
        ∫ t in Ioi (0 : ℝ), (t ^ (θ - 1) * Real.exp (-(ε * t))) • S.realOperator t x := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  let F : ℝ → ℝ → X := fun s t ↦
    (s ^ (-θ) * Real.exp (-((s + ε) * t))) • S.realOperator t x
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hsc : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ (-θ) * Real.exp (-((p.1 + ε) * p.2))) (s, t) :=
      (ContinuousAt.rpow continuous_fst.continuousAt continuousAt_const
        (Or.inl (mem_Ioi.mp hs).ne')).mul (Real.continuous_exp.continuousAt.comp
          (((continuous_fst.add continuous_const).mul continuous_snd).neg.continuousAt))
    have hmaps : MapsTo Prod.snd (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun _ hp ↦ hp.2
    exact hsc.continuousWithinAt.smul
      (((S.realOperator_continuousOn_Ici x).mono Ioi_subset_Ici_self).comp
        continuous_snd.continuousOn hmaps (s, t) ⟨hs, ht⟩)
  have hF_slice_meas : ∀ s ∈ Ioi (0 : ℝ),
      AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) := fun s _ ↦
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (((ContinuousAt.mul continuousAt_const (Real.continuous_exp.continuousAt.comp
        ((continuous_const.mul continuous_id).neg.continuousAt)))).continuousWithinAt).smul
        ((S.realOperator_continuousOn_Ici x).mono Ioi_subset_Ici_self t ht)) measurableSet_Ioi
  have hF_norm_le : ∀ {s t : ℝ}, 0 < s → 0 < t →
      ‖F s t‖ ≤ s ^ (-θ) * (M * ‖x‖ * Real.exp (-((s + ε) * t))) := fun {s t} hs0 ht0 ↦ by
    dsimp [F]
    have hpos : 0 ≤ s ^ (-θ) * Real.exp (-((s + ε) * t)) :=
      mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le hb ht0.le x) hpos).trans_eq
      (by ring)
  have hdom_exp : ∀ {s : ℝ}, 0 < s → IntegrableOn
      (fun t : ℝ ↦ s ^ (-θ) * (M * ‖x‖ * Real.exp (-((s + ε) * t)))) (Ioi 0) := fun {s} hs0 ↦
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by linarith : 0 < s + ε)) 0).congr_fun
      (fun t _ ↦ by simp only [neg_mul]) measurableSet_Ioi).const_mul (M * ‖x‖) |>.const_mul _
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hF_meas]; constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      refine (hdom_exp (mem_Ioi.mp hs)).mono' (hF_slice_meas s hs) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hF_norm_le (mem_Ioi.mp hs) (mem_Ioi.mp ht)
    · refine ((integrableOn_rpow_neg_div_add_Ioi hθ0 hθ1 hε).const_mul (M * ‖x‖)).mono'
        hF_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hsε : 0 < s + ε := by linarith
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (setIntegral_mono_on ?_ (hdom_exp hs0) measurableSet_Ioi fun t ht ↦
        hF_norm_le hs0 (mem_Ioi.mp ht)).trans (le_of_eq ?_)
      · refine ((hdom_exp hs0).mono' (hF_slice_meas s hs) ?_).norm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hF_norm_le hs0 (mem_Ioi.mp hu)
      · rw [integral_const_mul, integral_const_mul,
          show ∫ t in Ioi (0 : ℝ), Real.exp (-((s + ε) * t)) =
            ∫ t in Ioi (0 : ℝ), Real.exp (-(s + ε) * t) from
            setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [neg_mul],
          integral_exp_mul_Ioi (neg_lt_zero.mpr hsε) 0, mul_zero, Real.exp_zero, add_comm s ε]
        field_simp [hsε.ne']
  have hLHS : ∫ s in Ioi (0 : ℝ),
        (s ^ (-θ) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ) x =
      ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F s t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsε_re : (0 : ℝ) < ((s + ε : ℝ) : ℂ).re := by simpa using add_pos (mem_Ioi.mp hs) hε
    rw [S.resolvent_complexGenerator_apply hS hb hsε_re x, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [F]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul]
  rw [hLHS, integral_integral_swap hF_int]
  have hRHS_inner : ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F s t =
      Real.Gamma (1 - θ) •
        ∫ t in Ioi (0 : ℝ), (t ^ (θ - 1) * Real.exp (-(ε * t))) • S.realOperator t x := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [show ∫ s in Ioi (0 : ℝ), F s t =
        (∫ s in Ioi (0 : ℝ), s ^ (-θ) * Real.exp (-((s + ε) * t))) • S.realOperator t x from
      integral_smul_const _ _, smul_smul]; congr 1
    have hsplit_exp : ∫ s in Ioi (0 : ℝ), s ^ (-θ) * Real.exp (-((s + ε) * t)) =
        Real.exp (-(ε * t)) * ∫ s in Ioi (0 : ℝ), s ^ ((1 - θ) - 1) * Real.exp (-(t * s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [show Real.exp (-((s + ε) * t)) = Real.exp (-(ε * t)) * Real.exp (-(t * s)) by
        rw [← Real.exp_add]; congr 1; ring, show (1 - θ) - 1 = -θ by ring]; ring
    rw [hsplit_exp, integral_rpow_mul_exp_neg_mul_Ioi h1θ ht0,
      show t ^ (-(1 - θ)) = t ^ (θ - 1) by congr 1; ring]; ring
  rw [hRHS_inner, smul_smul]; congr 1
  have hGamma_ne : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ0).ne'
  have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hprod : Real.Gamma θ * Real.Gamma (1 - θ) * Real.sin (Real.pi * θ) = Real.pi := by
    rw [Real.Gamma_mul_Gamma_one_sub θ, div_mul_cancel₀ _ hsin_ne]
  field_simp [hGamma_ne, Real.pi_pos.ne']; linarith

private lemma damped_laplace_conv {S : StronglyContinuousSemigroup X}
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : 0 < ε) (x : X) :
    (Real.Gamma a)⁻¹ •
        (∫ u in Ioi (0 : ℝ), (u ^ (a - 1) * Real.exp (-(ε * u))) •
          S.realOperator u ((Real.Gamma b)⁻¹ •
            ∫ v in Ioi (0 : ℝ), (v ^ (b - 1) * Real.exp (-(ε * v))) • S.realOperator v x)) =
      (Real.Gamma (a + b))⁻¹ •
        ∫ t in Ioi (0 : ℝ), (t ^ (a + b - 1) * Real.exp (-(ε * t))) • S.realOperator t x := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hint_inner : IntegrableOn
      (fun v : ℝ ↦ (v ^ (b - 1) * Real.exp (-(ε * v))) • S.realOperator v x) (Ioi 0) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi hb0 hε).const_mul (M * ‖x‖)).mono'
      (ContinuousOn.aestronglyMeasurable (fun v hv ↦
        (((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (mem_Ioi.mp hv).ne')).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
          ).continuousWithinAt).smul
          ((S.realOperator_continuousOn_Ici x).mono Ioi_subset_Ici_self v hv)) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hpos : 0 ≤ v ^ (b - 1) * Real.exp (-(ε * v)) :=
      mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le hb hv0.le x) hpos).trans_eq
      (by ring)
  let G : ℝ × ℝ → X := fun p ↦
    (p.1 ^ (a - 1) * (p.2 - p.1) ^ (b - 1) * Real.exp (-(ε * p.2))) • S.realOperator p.2 x
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let H : ℝ → ℝ → X := fun u t ↦ Set.indicator U G (u, t)
  have hopen : IsOpen U := isOpen_lt continuous_fst continuous_snd
  have hH_meas : AEStronglyMeasurable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr ?_
    rw [Measure.restrict_restrict hopen.measurableSet, inter_comm]
    refine ContinuousOn.aestronglyMeasurable ?_
      ((measurableSet_Ioi.prod measurableSet_Ioi).inter hopen.measurableSet)
    rintro ⟨u, t⟩ ⟨⟨hu, ht⟩, hut⟩
    have hsc : ContinuousAt
        (fun p : ℝ × ℝ ↦ p.1 ^ (a - 1) * (p.2 - p.1) ^ (b - 1) * Real.exp (-(ε * p.2))) (u, t) :=
      ((ContinuousAt.rpow continuous_fst.continuousAt continuousAt_const
          (Or.inl (mem_Ioi.mp hu).ne')).mul
        (ContinuousAt.rpow (continuous_snd.sub continuous_fst).continuousAt continuousAt_const
          (Or.inl (sub_pos.mpr hut).ne'))).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuous_const.mul continuous_snd).neg.continuousAt))
    have hmaps : MapsTo Prod.snd ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ U) (Ioi 0) := fun _ hp ↦ hp.1.2
    exact hsc.continuousWithinAt.smul
      (((S.realOperator_continuousOn_Ici x).mono Ioi_subset_Ici_self).comp
        continuous_snd.continuousOn hmaps (u, t) ⟨⟨hu, ht⟩, hut⟩)
  have hH_ind_Iio : ∀ t, (fun u : ℝ ↦ H u t) = Set.indicator (Iio t) (fun u ↦ G (u, t)) := fun t ↦
    funext fun u ↦ by
      by_cases hut : u < t
      · rw [show H u t = G (u, t) from Set.indicator_of_mem (s := U) hut G,
          Set.indicator_of_mem (s := Iio t) hut]
      · rw [show H u t = 0 from Set.indicator_of_notMem (s := U) hut G,
          Set.indicator_of_notMem (s := Iio t) hut]
  have hH_slice_meas : ∀ t ∈ Ioi (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ H u t) (volume.restrict (Ioi (0 : ℝ))) := fun t _ ↦ by
    rw [hH_ind_Iio t, aestronglyMeasurable_indicator_iff measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact ContinuousOn.aestronglyMeasurable (fun u hu ↦
      ((((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hu.1.ne')).mul
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
          (Or.inl (sub_pos.mpr hu.2).ne'))).mul continuousAt_const).smul
        continuousAt_const).continuousWithinAt) measurableSet_Ioo
  have hdom_u_int : ∀ {t : ℝ}, 0 < t → IntegrableOn (Set.indicator (Iio t)
      (fun u : ℝ ↦ (M * ‖x‖ * Real.exp (-(ε * t))) * (u ^ (a - 1) * (t - u) ^ (b - 1))))
      (Ioi 0) := fun {t} ht0 ↦ by
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, inter_comm, Ioi_inter_Iio]
    exact (integrableOn_rpow_mul_sub_rpow_Ioo ha0 ha1 hb0 hb1 ht0).const_mul _
  have hH_norm_le : ∀ {u t : ℝ}, 0 < u → 0 < t → ‖H u t‖ ≤ Set.indicator (Iio t)
      (fun u ↦ (M * ‖x‖ * Real.exp (-(ε * t))) * (u ^ (a - 1) * (t - u) ^ (b - 1))) u := by
    intro u t hu0 ht0
    by_cases hut : u < t
    · rw [show H u t = G (u, t) from Set.indicator_of_mem (s := U) hut G,
        Set.indicator_of_mem (s := Iio t) hut]; dsimp only [G]
      have hpos : 0 ≤ u ^ (a - 1) * (t - u) ^ (b - 1) * Real.exp (-(ε * t)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
          (Real.rpow_nonneg (sub_pos.mpr hut).le _)) (Real.exp_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg hpos]
      exact (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le hb ht0.le x) hpos).trans_eq
        (by ring)
    · rw [show H u t = 0 from Set.indicator_of_notMem (s := U) hut G,
        Set.indicator_of_notMem (s := Iio t) hut, norm_zero]
  have hH_int : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hH_meas]; constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine (hdom_u_int (mem_Ioi.mp ht)).mono' (hH_slice_meas t ht) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hH_norm_le (mem_Ioi.mp hu) (mem_Ioi.mp ht)
    · refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi (add_pos ha0 hb0) hε).const_mul
        (M * ‖x‖ * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)))).mono'
        hH_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (setIntegral_mono_on ?_ (hdom_u_int ht0) measurableSet_Ioi
        fun u hu ↦ hH_norm_le (mem_Ioi.mp hu) ht0).trans (le_of_eq ?_)
      · refine ((hdom_u_int ht0).mono' (hH_slice_meas t ht) ?_).norm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        exact hH_norm_le (mem_Ioi.mp hw) ht0
      · rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
          integral_rpow_mul_sub_rpow_Ioo ha0 hb0 ht0]; ring
  have hLHS_eq : (Real.Gamma a)⁻¹ •
        (∫ u in Ioi (0 : ℝ), (u ^ (a - 1) * Real.exp (-(ε * u))) •
          S.realOperator u ((Real.Gamma b)⁻¹ •
            ∫ v in Ioi (0 : ℝ), (v ^ (b - 1) * Real.exp (-(ε * v))) • S.realOperator v x)) =
      (Real.Gamma a * Real.Gamma b)⁻¹ •
        ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H u t := by
    rw [mul_inv, mul_smul]; congr 1
    conv_rhs => rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [map_smul, smul_comm (u ^ (a - 1) * Real.exp (-(ε * u)))]; congr 1
    rw [← (S.realOperator u).integral_comp_comm hint_inner, ← integral_smul]
    have hchg := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      (fun v _ ↦ ((hasDerivAt_id' v).const_add u).hasDerivWithinAt)
      (fun v₁ _ v₂ _ hv ↦ add_left_cancel hv) (fun t : ℝ ↦ G (u, t))
    rw [show (fun v : ℝ ↦ u + v) '' Ioi 0 = Ioi u from Set.ext fun t ↦
      ⟨fun ⟨v, hv, h⟩ ↦ h ▸ lt_add_of_pos_right u (mem_Ioi.mp hv),
       fun ht ↦ ⟨t - u, sub_pos.mpr ht, add_sub_cancel u t⟩⟩] at hchg
    have hind : (fun t : ℝ ↦ H u t) = Set.indicator (Ioi u) (fun t ↦ G (u, t)) := funext fun t ↦ by
      by_cases hut : u < t
      · rw [show H u t = G (u, t) from Set.indicator_of_mem (s := U) hut G,
          Set.indicator_of_mem (s := Ioi u) hut]
      · rw [show H u t = 0 from Set.indicator_of_notMem (s := U) hut G,
          Set.indicator_of_notMem (s := Ioi u) hut]
    rw [hind, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hu0.le), hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := mem_Ioi.mp hv
    dsimp only [G]
    rw [abs_of_pos zero_lt_one, one_smul, map_smul, ← ContinuousLinearMap.comp_apply,
      ← S.realOperator_add u v hu0.le hv0.le, smul_smul, add_sub_cancel_left]; congr 1
    rw [← show Real.exp (-(ε * u)) * Real.exp (-(ε * v)) = Real.exp (-(ε * (u + v))) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  rw [hLHS_eq, integral_integral_swap hH_int]
  have hRHS_swap : ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), H u t =
      (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) •
        ∫ t in Ioi (0 : ℝ), (t ^ (a + b - 1) * Real.exp (-(ε * t))) • S.realOperator t x := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hind : (fun u : ℝ ↦ H u t) = Set.indicator (Iio t) (fun u ↦
        (u ^ (a - 1) * (t - u) ^ (b - 1)) • (Real.exp (-(ε * t)) • S.realOperator t x)) := by
      rw [hH_ind_Iio t]; ext u; by_cases hut : u < t
      · rw [Set.indicator_of_mem (s := Iio t) hut, Set.indicator_of_mem (s := Iio t) hut]
        dsimp only [G]; rw [smul_smul]
      · rw [Set.indicator_of_notMem (s := Iio t) hut, Set.indicator_of_notMem (s := Iio t) hut]
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul_const,
      integral_rpow_mul_sub_rpow_Ioo ha0 hb0 ht0, smul_smul, smul_smul]; congr 1; ring
  rw [hRHS_swap, smul_smul]; congr 1
  field_simp [(Real.Gamma_pos_of_pos ha0).ne', (Real.Gamma_pos_of_pos hb0).ne',
    (Real.Gamma_pos_of_pos (add_pos ha0 hb0)).ne']

private lemma tendsto_damped_balakrishnan {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun ε : ℝ ↦ (Real.sin (Real.pi * r) / Real.pi) •
      ∫ s in Ioi (0 : ℝ),
        (s ^ (-r) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (S.balakrishnanInv hS r)) := by
  set A := S.complexGenerator hS
  rw [balakrishnanInv_def]; refine Tendsto.const_smul ?_ _
  set C₀ := 2 * ((1 + M) * ‖A.resolvent 0‖ + M)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ C₀ * (s ^ (-r) / (1 + s))) ?_ ?_
    ((integrableOn_rpow_neg_div_add_Ioi hr0 hr1 zero_lt_one).const_mul C₀) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact aestronglyMeasurable_rpow_smul_resolvent_add hS hb r (mem_Ioi.mp hε).le
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := mem_Ioi.mp hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hres : ‖A.resolvent ((s + ε : ℝ) : ℂ)‖ ≤ C₀ / (1 + s) :=
      (norm_resolvent_real_le_div_one_add hS hb h0 (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    exact (mul_le_mul_of_nonneg_left hres (Real.rpow_nonneg hs0.le _)).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using mem_Ioi.mp hs
    have hs_mem := S.mem_continuousResolventSet_complexGenerator hS hb hs_re
    have hcont : ContinuousAt (fun ε : ℝ ↦ A.resolvent ((s + ε : ℝ) : ℂ)) 0 :=
      ContinuousAt.comp (g := A.resolvent)
        ((show ((s + (0 : ℝ) : ℝ) : ℂ) = (s : ℂ) by simp) ▸
          (LinearPMap.analyticOnNhd_resolvent A _ hs_mem).continuousAt)
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt
    have hlim := (hcont.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    rw [show ((s + (0 : ℝ) : ℝ) : ℂ) = (s : ℂ) by simp] at hlim
    exact tendsto_const_nhds.smul hlim

private lemma damped_balakrishnan_apply {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) (x : X) :
    ((Real.sin (Real.pi * r) / Real.pi) •
        ∫ s in Ioi (0 : ℝ),
          (s ^ (-r) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ)) x =
      (Real.Gamma r)⁻¹ •
        ∫ t in Ioi (0 : ℝ), (t ^ (r - 1) * Real.exp (-(ε * t))) • S.realOperator t x := by
  rw [smul_apply]
  have hint_op : IntegrableOn (fun s : ℝ ↦
      (s ^ (-r) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ)) (Ioi 0) := by
    refine ((integrableOn_rpow_neg_div_add_Ioi hr0 hr1 hε).const_mul M).mono'
      (aestronglyMeasurable_rpow_smul_resolvent_add hS hb r hε.le) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hhy := S.norm_resolvent_complexGenerator_le hS hb
      (by simpa using add_pos hs0 hε : (0 : ℝ) < ((s + ε : ℝ) : ℂ).re)
    simp only [Complex.ofReal_re, sub_zero] at hhy
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    exact (mul_le_mul_of_nonneg_left hhy (Real.rpow_nonneg hs0.le _)).trans_eq
      (by rw [add_comm s ε]; ring)
  let ev : (X →L[ℂ] X) →L[ℝ] X := (ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ
  have hev_comm : (∫ s in Ioi (0 : ℝ),
        (s ^ (-r) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ)) x =
      ∫ s in Ioi (0 : ℝ),
        (s ^ (-r) : ℝ) • LinearPMap.resolvent (S.complexGenerator hS) ((s + ε : ℝ) : ℂ) x :=
    (ev.integral_comp_comm hint_op).symm
  rw [hev_comm]
  exact damped_balakrishnan_eq_laplace hS hb hr0 hr1 hε x

/-- **Complementary composition law for `balakrishnanInv`**: for `0 < θ < 1`, a uniformly bounded
complex-linear semigroup `S` with `0 ∈ ρ(A)` satisfies
`balakrishnanInv S hS θ ∘L balakrishnanInv S hS (1 - θ) = R(0, A)`. -/
theorem balakrishnanInv_comp_sub_one {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    S.balakrishnanInv hS θ ∘L S.balakrishnanInv hS (1 - θ) =
      LinearPMap.resolvent (S.complexGenerator hS) 0 := by
  set A := S.complexGenerator hS
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1θ1 : 1 - θ < 1 := by linarith
  let J_damped : ℝ → ℝ → X →L[ℂ] X := fun ε r ↦
    (Real.sin (Real.pi * r) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), (s ^ (-r) : ℝ) • A.resolvent ((s + ε : ℝ) : ℂ)
  have htend_comp := ((ContinuousLinearMap.compL ℂ X X X).continuous₂.tendsto _).comp
    ((tendsto_damped_balakrishnan hS hb h0 hθ0 hθ1).prodMk_nhds
      (tendsto_damped_balakrishnan hS hb h0 h1θ0 h1θ1))
  have htend_res : Tendsto (fun ε : ℝ ↦ A.resolvent (ε : ℂ)) (𝓝[>] 0) (𝓝 (A.resolvent 0)) :=
    ((ContinuousAt.comp (f := fun ε : ℝ ↦ (ε : ℂ))
      (LinearPMap.analyticOnNhd_resolvent A 0 h0).continuousAt
      Complex.continuous_ofReal.continuousAt).continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  ext x
  have htend_lhs := ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto _).comp htend_comp
  have htend_rhs := ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto _).comp htend_res
  have heq : (fun ε : ℝ ↦ (J_damped ε θ ∘L J_damped ε (1 - θ)) x) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ A.resolvent (ε : ℂ) x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := mem_Ioi.mp hε
    rw [ContinuousLinearMap.comp_apply, damped_balakrishnan_apply hS hb hθ0 hθ1 hε0,
      damped_balakrishnan_apply hS hb h1θ0 h1θ1 hε0,
      damped_laplace_conv hb hθ0 hθ1 h1θ0 h1θ1 hε0 x,
      add_sub_cancel, Real.Gamma_one, inv_one, one_smul,
      S.resolvent_complexGenerator_apply hS hb (by simpa using hε0 : (0 : ℝ) < (ε : ℂ).re) x]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.coe_smul]
  exact tendsto_nhds_unique (htend_lhs.congr' heq) htend_rhs

/-- **Sub-unit semigroup law for `balakrishnanInv`**: for `u, v > 0` with `u + v < 1`,
`balakrishnanInv S hS u ∘L balakrishnanInv S hS v = balakrishnanInv S hS (u + v)`. -/
theorem balakrishnanInv_comp_add {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {u v : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1) :
    S.balakrishnanInv hS u ∘L S.balakrishnanInv hS v = S.balakrishnanInv hS (u + v) := by
  have hu1 : u < 1 := by linarith
  have hv1 : v < 1 := by linarith
  have huv0 : 0 < u + v := add_pos hu0 hv0
  let J_damped : ℝ → ℝ → X →L[ℂ] X := fun ε r ↦
    (Real.sin (Real.pi * r) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), (s ^ (-r) : ℝ) • (S.complexGenerator hS).resolvent ((s + ε : ℝ) : ℂ)
  have htend_comp := ((ContinuousLinearMap.compL ℂ X X X).continuous₂.tendsto _).comp
    ((tendsto_damped_balakrishnan hS hb h0 hu0 hu1).prodMk_nhds
      (tendsto_damped_balakrishnan hS hb h0 hv0 hv1))
  ext x
  have htend_lhs := ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto _).comp htend_comp
  have htend_rhs := ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto _).comp
    (tendsto_damped_balakrishnan hS hb h0 huv0 huv)
  have heq : (fun ε : ℝ ↦ (J_damped ε u ∘L J_damped ε v) x) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ J_damped ε (u + v) x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := mem_Ioi.mp hε
    rw [ContinuousLinearMap.comp_apply, damped_balakrishnan_apply hS hb hu0 hu1 hε0,
      damped_balakrishnan_apply hS hb hv0 hv1 hε0, damped_balakrishnan_apply hS hb huv0 huv hε0,
      damped_laplace_conv hb hu0 hu1 hv0 hv1 hε0 x]
  exact tendsto_nhds_unique (htend_lhs.congr' heq) htend_rhs

/-- `R(z, A)` commutes with `balakrishnanInv S hS θ` for every `z ∈ ρ(A)` and `0 < θ < 1`. -/
theorem resolvent_balakrishnanInv_comm {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    LinearPMap.resolvent (S.complexGenerator hS) z ∘L S.balakrishnanInv hS θ =
      S.balakrishnanInv hS θ ∘L LinearPMap.resolvent (S.complexGenerator hS) z := by
  set A := S.complexGenerator hS
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    balakrishnanInv_apply hS hb h0 hθ0 hθ1 x, balakrishnanInv_apply hS hb h0 hθ0 hθ1,
    ← Complex.coe_smul, ← Complex.coe_smul, map_smul]; congr 1
  have hint : IntegrableOn (fun s : ℝ ↦ (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) x) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).integrable_comp
      (integrableOn_rpow_neg_smul_resolvent hS hb h0 hθ0 hθ1)
  let RzR : X →L[ℝ] X := (A.resolvent z).restrictScalars ℝ
  change RzR (∫ s in Ioi (0 : ℝ), (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) x) = _
  rw [← RzR.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using mem_Ioi.mp hs
  have hs_mem := S.mem_continuousResolventSet_complexGenerator hS hb hs_re
  change A.resolvent z ((s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) x) = _
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  exact congrArg (((s ^ (-θ) : ℝ) : ℂ) • ·) (congrArg (· x) (LinearPMap.resolvent_comm hz hs_mem))

/-- `S(t)` commutes with `balakrishnanInv S hS θ` for every `t : ℝ` and `0 < θ < 1`. -/
theorem realOperator_balakrishnanInv_comm {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℝ) (x : X) :
    S.realOperator t (S.balakrishnanInv hS θ x) =
      S.balakrishnanInv hS θ (S.realOperator t x) := by
  set A := S.complexGenerator hS
  rw [balakrishnanInv_apply hS hb h0 hθ0 hθ1 x, balakrishnanInv_apply hS hb h0 hθ0 hθ1, map_smul]
  congr 1
  have hint : IntegrableOn (fun s : ℝ ↦ (s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) x) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).integrable_comp
      (integrableOn_rpow_neg_smul_resolvent hS hb h0 hθ0 hθ1)
  rw [← (S.realOperator t).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using mem_Ioi.mp hs
  have hs_mem := S.mem_continuousResolventSet_complexGenerator hS hb hs_re
  change S.realOperator t ((s ^ (-θ) : ℝ) • A.resolvent (s : ℂ) x) = _
  rw [map_smul, S.realOperator_resolvent_comm hS hs_mem t x]

end Balakrishnan

end StronglyContinuousSemigroup

/-! ### Section 3: Nontrivial concrete witness on `ℂ` -/

section Witnesses

/-- Complex-linearity of the damped scalar semigroup `S(t) = e^{-t} I` on `ℂ`. -/
theorem expNegOne_isComplexLinear :
    ((StronglyContinuousSemigroup.id ℂ).expShift 1).IsComplexLinear := by
  refine (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t c x ↦ ?_
  rw [StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.id_apply_apply, StronglyContinuousSemigroup.id_apply_apply,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

private lemma expNegOne_hasGrowthBound :
    ((StronglyContinuousSemigroup.id ℂ).expShift 1).HasGrowthBound 0 1 := by
  simpa using ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift
    (lambda := 1)).mono_omega (by norm_num : (0 : ℝ) - 1 ≤ 0)

/-- Nonnegative real resolvent membership and explicit formula `R(s, -I) = (1 + s)⁻¹ I` for the
damped scalar semigroup `S(t) = e^{-t} I` on `ℂ`. -/
theorem expNegOne_resolvent_nonneg_eq (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ∈ (((StronglyContinuousSemigroup.id ℂ).expShift 1).complexGenerator
        expNegOne_isComplexLinear).continuousResolventSet ∧
      LinearPMap.resolvent
          (((StronglyContinuousSemigroup.id ℂ).expShift 1).complexGenerator
            expNegOne_isComplexLinear) (s : ℂ) =
        (((1 + s)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  set S := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have hb1 : S.HasGrowthBound (-1) 1 := by
    simpa using (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 1)
  have hre : (-1 : ℝ) < (s : ℂ).re := by simp; linarith
  refine ⟨S.mem_continuousResolventSet_complexGenerator expNegOne_isComplexLinear hb1 hre,
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [S.resolvent_complexGenerator_apply expNegOne_isComplexLinear hb1 hre x,
    smul_apply, ContinuousLinearMap.id_apply]
  have hcongr : ∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * (t : ℂ))) • S.realOperator t x =
      (∫ t in Ioi (0 : ℝ), Real.exp (-(1 + s) * t)) • x := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ _ (mem_Ioi.mp ht).le,
      StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply_apply,
      ← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add,
      show -((s : ℂ) * (t : ℂ)) + ((-(1 * t) : ℝ) : ℂ) = (((-(1 + s) * t) : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_exp, Complex.coe_smul]
  rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr (by linarith : 0 < 1 + s)) 0,
    mul_zero, Real.exp_zero, Complex.real_smul]
  congr 1; push_cast; field_simp [show 1 + s ≠ 0 by linarith]

/-- Nontrivial witness on `ℂ`: for the exponentially damped semigroup `S(t) = e^{-t} I`
(generator `A = -I`), `balakrishnanInv S hS θ = id` for every `0 < θ < 1`. -/
theorem balakrishnanInv_expNegOne_eq_id {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ((StronglyContinuousSemigroup.id ℂ).expShift 1).balakrishnanInv
        expNegOne_isComplexLinear θ = ContinuousLinearMap.id ℂ ℂ := by
  set S := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have h0 := (expNegOne_resolvent_nonneg_eq 0 le_rfl).1
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [S.balakrishnanInv_apply expNegOne_isComplexLinear expNegOne_hasGrowthBound h0 hθ0 hθ1 x,
    ContinuousLinearMap.id_apply]
  have hint_eq : ∫ s in Ioi (0 : ℝ),
        (s ^ (-θ) : ℝ) •
          LinearPMap.resolvent (S.complexGenerator expNegOne_isComplexLinear) (s : ℂ) x =
      (∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s)) • x := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [(expNegOne_resolvent_nonneg_eq s (mem_Ioi.mp hs).le).2, smul_apply,
      ContinuousLinearMap.id_apply, ← Complex.coe_smul, smul_smul,
      ← Complex.ofReal_mul, Complex.coe_smul, div_eq_mul_inv]
  rw [hint_eq, smul_smul]
  have hid_cl : (StronglyContinuousSemigroup.id ℂ).IsComplexLinear :=
    (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun _ _ _ ↦ by simp
  have hid_lap := StronglyContinuousSemigroup.damped_balakrishnan_eq_laplace
    hid_cl (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)) hθ0 hθ1 zero_lt_one (1 : ℂ)
  have hR_id : ∀ s : ℝ, 0 < s →
      LinearPMap.resolvent ((StronglyContinuousSemigroup.id ℂ).complexGenerator hid_cl)
        ((s + 1 : ℝ) : ℂ) (1 : ℂ) = (((1 + s)⁻¹ : ℝ) : ℂ) := fun s hs ↦ by
    rw [(StronglyContinuousSemigroup.id ℂ).resolvent_complexGenerator_apply hid_cl
      (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)) (by simp; linarith) 1]
    have hcongr : ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(((s + 1 : ℝ) : ℂ) * (t : ℂ))) •
            (StronglyContinuousSemigroup.id ℂ).realOperator t (1 : ℂ) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-(s + 1) * t) : ℝ) : ℂ) := by
      rw [show ((∫ t in Ioi (0 : ℝ), Real.exp (-(s + 1) * t) : ℝ) : ℂ) =
          ∫ t in Ioi (0 : ℝ), ((Real.exp (-(s + 1) * t) : ℝ) : ℂ) from
        (integral_ofReal (f := fun t : ℝ ↦ Real.exp (-(s + 1) * t))).symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [StronglyContinuousSemigroup.realOperator_def,
        StronglyContinuousSemigroup.id_apply_apply, smul_eq_mul, mul_one,
        show -(((s + 1 : ℝ) : ℂ) * (t : ℂ)) = (((-(s + 1) * t) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr (by linarith : 0 < s + 1)) 0,
      mul_zero, Real.exp_zero]; congr 1; field_simp [show s + 1 ≠ 0 by linarith]; ring
  have hL : (Real.sin (Real.pi * θ) / Real.pi) •
        (∫ s in Ioi (0 : ℝ), (s ^ (-θ) : ℝ) •
          LinearPMap.resolvent ((StronglyContinuousSemigroup.id ℂ).complexGenerator hid_cl)
            ((s + 1 : ℝ) : ℂ) (1 : ℂ)) =
      (((Real.sin (Real.pi * θ) / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← Complex.coe_smul]; congr 1
    rw [show ((∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s) : ℝ) : ℂ) =
        ∫ s in Ioi (0 : ℝ), ((s ^ (-θ) / (1 + s) : ℝ) : ℂ) from
      (integral_ofReal (f := fun s : ℝ ↦ s ^ (-θ) / (1 + s))).symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hR_id s (mem_Ioi.mp hs), Complex.real_smul, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hR : (Real.Gamma θ)⁻¹ •
        (∫ t in Ioi (0 : ℝ), (t ^ (θ - 1) * Real.exp (-(1 * t))) •
          (StronglyContinuousSemigroup.id ℂ).realOperator t (1 : ℂ)) = (1 : ℂ) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), (t ^ (θ - 1) * Real.exp (-(1 * t))) •
          (StronglyContinuousSemigroup.id ℂ).realOperator t (1 : ℂ) =
        ((∫ t in Ioi (0 : ℝ), t ^ (θ - 1) * Real.exp (-(1 * t)) : ℝ) : ℂ) := by
      rw [show ((∫ t in Ioi (0 : ℝ), t ^ (θ - 1) * Real.exp (-(1 * t)) : ℝ) : ℂ) =
          ∫ t in Ioi (0 : ℝ), ((t ^ (θ - 1) * Real.exp (-(1 * t)) : ℝ) : ℂ) from
        (integral_ofReal (f := fun t : ℝ ↦ t ^ (θ - 1) * Real.exp (-(1 * t)))).symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [StronglyContinuousSemigroup.realOperator_def,
        StronglyContinuousSemigroup.id_apply_apply, Complex.real_smul, mul_one]
    rw [hcongr, StronglyContinuousSemigroup.integral_rpow_mul_exp_neg_mul_Ioi hθ0 zero_lt_one,
      Real.one_rpow, one_mul, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.Gamma_pos_of_pos hθ0).ne', Complex.ofReal_one]
  have hbeta : (Real.sin (Real.pi * θ) / Real.pi) *
      ∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s) = 1 :=
    Complex.ofReal_injective (by rw [← hL, hid_lap, hR, Complex.ofReal_one])
  rw [hbeta, one_smul]

end Witnesses

end TauCeti.Semigroups

end
