module

public import PaperLib.Probability.StochasticAiryBeta.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Sz.-Nagy Interpolation and Keller's Ground-State Potential Bound on `AiryFormSpace`

Proves the sharp one-dimensional Sz.-Nagy interpolation inequality on compact intervals for
absolutely continuous functions vanishing at the endpoints, lifts it together with the pointwise
supremum interpolation bound to the global Airy form space `AiryFormSpace` (`L^*`) via density
of `airyCompactSubspace` (`L_c^*`), establishes Keller's `L^2` potential lower bound for negative
ground-state energies of Schrödinger-type operators `-κ d²/dx² + W`, and verifies non-vacuity via
an explicit compactly supported piecewise-linear test function in a constant negative square well.

## Main declarations

* `ProbabilityTheory.integrable_airyEval_sq`,
  `ProbabilityTheory.integral_airyEval_sq`,
  `ProbabilityTheory.integral_airyDeriv_sq`: `L^2(0, ∞)` integral identities for `airyEval u` and
  `airyDeriv u`.
* `ProbabilityTheory.sq_le_integral_mul_integral_deriv_interval`,
  `ProbabilityTheory.airyEval_sq_le_norm_mul_norm_deriv`: sharp Agmon-type pointwise interpolation
  `u(x)^2 ≤ ‖J u‖_{L^2} ‖u'‖_{L^2}` on compact intervals and globally on `AiryFormSpace`.
* `ProbabilityTheory.sq_integral_pow_four_le_szNagy_interval`,
  `ProbabilityTheory.integral_pow_four_le_szNagy_interval`: sharp one-dimensional Sz.-Nagy
  interpolation inequality
  `∫_a^b v(x)^4 dx ≤ 3^{-1/2} (∫_a^b v(x)^2 dx)^{3/2} (∫_a^b v'(x)^2 dx)^{1/2}`
  on compact intervals.
* `ProbabilityTheory.integrable_pow_four_airyEval`,
  `ProbabilityTheory.continuous_integral_pow_four_airyEval`,
  `ProbabilityTheory.integral_pow_four_airyEval_le_szNagy`: `L^4(0, ∞)` integrability, norm
  continuity, and the global Sz.-Nagy inequality on `AiryFormSpace`.
* `ProbabilityTheory.keller_ground_state_potential_bound`: Keller's ground-state potential bound
  `(16 / 3) √κ E^{3/2} ≤ ∫_0^∞ max(-W(x), 0)^2 dx`.
* `ProbabilityTheory.exists_keller_ground_state_witness`: explicit non-vacuity witness using a
  compactly supported tent function and a constant negative well on `(0, 1]`.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Auxiliary `L²` Cauchy--Schwarz and `AiryFormSpace` integral identities -/

/-- Restriction of `airyMeasure` to a measurable subset of `(0, ∞)` equals Lebesgue measure
restricted to that subset. -/
private lemma setIntegral_airyMeasure_eq_volume {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : s ⊆ Ioi (0 : ℝ)) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂airyMeasure = ∫ x in s, f x ∂volume := by
  rw [airyMeasure_def, Measure.restrict_restrict hs, inter_eq_left.mpr hs0]

/-- Cauchy--Schwarz inequality in integral form for two `L²(μ)` functions. -/
private lemma integral_abs_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) (hg_sq : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hf_mem : MemLp (fun x ↦ |f x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
      memLp_two_iff_integrable_sq (continuous_abs.comp_aestronglyMeasurable hf_meas)]
    simpa only [sq_abs] using hf_sq
  have hg_mem : MemLp (fun x ↦ |g x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
      memLp_two_iff_integrable_sq (continuous_abs.comp_aestronglyMeasurable hg_meas)]
    simpa only [sq_abs] using hg_sq
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hf_mem hg_mem
  have hpow_f : ∫ x, |f x| ^ (2 : ℝ) ∂μ = ∫ x, f x ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs])
  have hpow_g : ∫ x, |g x| ^ (2 : ℝ) ∂μ = ∫ x, g x ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs])
  rw [hpow_f, hpow_g, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  exact hcs

/-- Integrability of `x ↦ airyEval u x ^ 2` on `airyMeasure`. -/
theorem integrable_airyEval_sq (u : AiryFormSpace) :
    Integrable (fun x ↦ airyEval u x ^ 2) airyMeasure := by
  refine (Lp.memLp (airyFormInclusion u)).integrable_sq.congr ?_
  filter_upwards [airyFormInclusion_ae_eq u] with x hx
  rw [hx]

/-- `∫ x, airyEval u x ^ 2 ∂airyMeasure = ‖airyFormInclusion u‖ ^ 2`. -/
theorem integral_airyEval_sq (u : AiryFormSpace) :
    ∫ x, airyEval u x ^ 2 ∂airyMeasure = ‖airyFormInclusion u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [airyFormInclusion_ae_eq u] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, sq]

/-- `∫ x, (airyDeriv u : ℝ → ℝ) x ^ 2 ∂airyMeasure = ‖airyDeriv u‖ ^ 2`. -/
theorem integral_airyDeriv_sq (u : AiryFormSpace) :
    ∫ x, (airyDeriv u : ℝ → ℝ) x ^ 2 ∂airyMeasure = ‖airyDeriv u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, sq]

/-- `airyDeriv u = 0` if and only if `u = 0`. -/
private lemma airyDeriv_eq_zero_iff {u : AiryFormSpace} : airyDeriv u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, airyDeriv_zero]⟩
  rw [← airyFormInclusion_eq_zero_iff]
  apply Lp.ext
  filter_upwards [airyFormInclusion_ae_eq u, ae_pos_airyMeasure,
    Lp.coeFn_zero ℝ 2 airyMeasure] with x hj (hx : 0 < x) hz
  have hae : ((airyDeriv u : AiryL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] 0 := by
    rw [h]
    exact ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1)
      (Lp.coeFn_zero ℝ 2 airyMeasure)
  have hev : airyEval u x = 0 := by
    rw [airyEval_def, intervalIntegral.integral_of_le hx.le, integral_congr_ae hae]
    simp
  rw [hj, hev, hz]
  rfl

/-- `‖airyDeriv u‖` is strictly positive if and only if `u ≠ 0`. -/
private lemma norm_airyDeriv_pos_iff {u : AiryFormSpace} : 0 < ‖airyDeriv u‖ ↔ u ≠ 0 := by
  rw [norm_pos_iff, Ne, airyDeriv_eq_zero_iff]

/-! ### Pointwise interpolation and sharp 1D Sz.-Nagy inequality on compact intervals -/

/-- Pointwise interpolation on a compact interval `[a, b]` for an absolutely continuous function
`v(x) = ∫_a^x v'(t) dt` satisfying `v(b) = 0`:
`v(x)^2 ≤ (∫_a^b v(t)^2 dt)^{1/2} (∫_a^b v'(t)^2 dt)^{1/2}` for all `x ∈ [a, b]`. -/
theorem sq_le_integral_mul_integral_deriv_interval {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv_int : IntervalIntegrable v' volume a b)
    (hv_eq : ∀ x ∈ Icc a b, v x = ∫ t in a..x, v' t) (hvb : v b = 0)
    (hv'_sq : IntegrableOn (fun x ↦ v' x ^ 2) (Ioc a b) volume)
    {x : ℝ} (hx : x ∈ Icc a b) :
    v x ^ 2 ≤ Real.sqrt (∫ t in Ioc a b, v t ^ 2) * Real.sqrt (∫ t in Ioc a b, v' t ^ 2) := by
  let V : ℝ → ℝ := fun y ↦ ∫ t in a..y, v' t
  have hV_ac : AbsolutelyContinuousOnInterval V a b :=
    hv_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hV_cont : ContinuousOn V (Icc a b) := by
    simpa only [uIcc_of_le hab] using hV_ac.continuousOn
  have hV_eq : EqOn v V (Icc a b) := fun y hy ↦ hv_eq y hy
  have hVa : V a = 0 := intervalIntegral.integral_same
  have hVb : V b = 0 := (hv_eq b (right_mem_Icc.mpr hab)).symm.trans hvb
  have hV2_ac : AbsolutelyContinuousOnInterval (fun y ↦ V y ^ 2) a b := by
    refine (hV_ac.mul hV_ac).congr fun y _ ↦ ?_
    exact (sq (V y)).symm
  have hV2_deriv : ∀ᵐ y, y ∈ Icc a b → deriv (fun s ↦ V s ^ 2) y = 2 * V y * v' y := by
    filter_upwards [hv_int.ae_hasDerivAt_integral] with y hy hy_mem
    have hy_u : y ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hd : HasDerivAt V (v' y) y := hy hy_u a left_mem_uIcc
    refine ((hd.pow 2).deriv).trans ?_
    simp only [Nat.add_one_sub_one, pow_one]
    dsimp only [V]
    ring
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hleft : V x ^ 2 = ∫ t in a..x, 2 * V t * v' t := by
    have hsub : ∫ t in a..x, deriv (fun s ↦ V s ^ 2) t = V x ^ 2 - V a ^ 2 :=
      (hV2_ac.mono (by
        rw [uIcc_of_le hab, uIcc_of_le hax]
        exact Icc_subset_Icc_right hxb)).integral_deriv_eq_sub
    rw [hVa, zero_pow two_ne_zero, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hV2_deriv] with t ht ht_mem
    rw [uIoc_of_le hax] at ht_mem
    exact ht ⟨ht_mem.1.le, ht_mem.2.trans hxb⟩
  have hright : V x ^ 2 = - ∫ t in x..b, 2 * V t * v' t := by
    have hsub : ∫ t in x..b, deriv (fun s ↦ V s ^ 2) t = V b ^ 2 - V x ^ 2 :=
      (hV2_ac.mono (by
        rw [uIcc_of_le hab, uIcc_of_le hxb]
        exact Icc_subset_Icc_left hax)).integral_deriv_eq_sub
    rw [hVb, zero_pow two_ne_zero, zero_sub] at hsub
    have hneg : V x ^ 2 = - ∫ t in x..b, deriv (fun s ↦ V s ^ 2) t := by linarith
    rw [hneg]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hV2_deriv] with t ht ht_mem
    rw [uIoc_of_le hxb] at ht_mem
    exact ht ⟨hax.trans ht_mem.1.le, ht_mem.2⟩
  have hV_mul_int : IntervalIntegrable (fun t ↦ |V t| * |v' t|) volume a b := by
    have hV_abs : ContinuousOn (fun t ↦ |V t|) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hV_cont.abs
    exact hv_int.abs.continuousOn_mul hV_abs
  have hIoc_mul : IntegrableOn (fun t ↦ |V t| * |v' t|) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hV_mul_int
  have hIoc_ax : IntegrableOn (fun t ↦ |V t| * |v' t|) (Ioc a x) volume :=
    hIoc_mul.mono_set (Ioc_subset_Ioc_right hxb)
  have hIoc_xb : IntegrableOn (fun t ↦ |V t| * |v' t|) (Ioc x b) volume :=
    hIoc_mul.mono_set (Ioc_subset_Ioc_left hax)
  have hle_left : V x ^ 2 ≤ 2 * ∫ t in Ioc a x, |V t| * |v' t| := by
    calc V x ^ 2 = |V x ^ 2| := (abs_of_nonneg (sq_nonneg _)).symm
      _ = |∫ t in Ioc a x, 2 * V t * v' t| := by
          rw [hleft, intervalIntegral.integral_of_le hax]
      _ ≤ ∫ t in Ioc a x, |2 * V t * v' t| := abs_integral_le_integral_abs
      _ = 2 * ∫ t in Ioc a x, |V t| * |v' t| := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le, mul_assoc]
  have hle_right : V x ^ 2 ≤ 2 * ∫ t in Ioc x b, |V t| * |v' t| := by
    calc V x ^ 2 = |V x ^ 2| := (abs_of_nonneg (sq_nonneg _)).symm
      _ = |-(∫ t in Ioc x b, 2 * V t * v' t)| := by
          rw [hright, intervalIntegral.integral_of_le hxb]
      _ = |∫ t in Ioc x b, 2 * V t * v' t| := abs_neg _
      _ ≤ ∫ t in Ioc x b, |2 * V t * v' t| := abs_integral_le_integral_abs
      _ = 2 * ∫ t in Ioc x b, |V t| * |v' t| := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le, mul_assoc]
  have hdisj : Disjoint (Ioc a x) (Ioc x b) :=
    Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2.1
  have hunion : (∫ t in Ioc a x, |V t| * |v' t|) + ∫ t in Ioc x b, |V t| * |v' t| =
      ∫ t in Ioc a b, |V t| * |v' t| := by
    rw [← setIntegral_union hdisj measurableSet_Ioc hIoc_ax hIoc_xb,
      Ioc_union_Ioc_eq_Ioc hax hxb]
  have hVx_le : V x ^ 2 ≤ ∫ t in Ioc a b, |V t| * |v' t| := by linarith
  have hV_sq_int : Integrable (fun t ↦ V t ^ 2) (volume.restrict (Ioc a b)) :=
    ((hV_cont.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hV_meas : AEStronglyMeasurable V (volume.restrict (Ioc a b)) :=
    (hV_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hv'_meas : AEStronglyMeasurable v' (volume.restrict (Ioc a b)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv_int).aestronglyMeasurable
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hV_meas hv'_meas hV_sq_int hv'_sq
  have hsq_congr : ∫ t in Ioc a b, V t ^ 2 = ∫ t in Ioc a b, v t ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [hV_eq (Ioc_subset_Icc_self ht)]
  rw [hV_eq hx, ← hsq_congr]
  exact hVx_le.trans hcs

/-- **Sharp 1D Sz.-Nagy interpolation on compact intervals (squared form)**:
for `a ≤ b` and `v(x) = ∫_a^x v'(t) dt` on `[a, b]` with `v(b) = 0` and `v' ∈ L²(a, b)`,
`(∫_a^b v(x)^4 dx)^2 ≤ (1 / 3) (∫_a^b v(x)^2 dx)^3 (∫_a^b v'(x)^2 dx)`. -/
theorem sq_integral_pow_four_le_szNagy_interval {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv_int : IntervalIntegrable v' volume a b)
    (hv_eq : ∀ x ∈ Icc a b, v x = ∫ t in a..x, v' t) (hvb : v b = 0)
    (hv'_sq : IntegrableOn (fun x ↦ v' x ^ 2) (Ioc a b) volume) :
    (∫ x in Ioc a b, v x ^ 4) ^ 2 ≤
      (1 / 3 : ℝ) * (∫ x in Ioc a b, v x ^ 2) ^ 3 * ∫ x in Ioc a b, v' x ^ 2 := by
  let V : ℝ → ℝ := fun y ↦ ∫ t in a..y, v' t
  have hV_ac : AbsolutelyContinuousOnInterval V a b :=
    hv_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hV_cont : ContinuousOn V (Icc a b) := by
    simpa only [uIcc_of_le hab] using hV_ac.continuousOn
  have hV_eq : EqOn v V (Icc a b) := fun y hy ↦ hv_eq y hy
  have hVa : V a = 0 := intervalIntegral.integral_same
  have hVb : V b = 0 := (hv_eq b (right_mem_Icc.mpr hab)).symm.trans hvb
  have hcongr2 : ∫ x in Ioc a b, v x ^ 2 = ∫ x in Ioc a b, V x ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [hV_eq (Ioc_subset_Icc_self hx)]
  have hcongr4 : ∫ x in Ioc a b, v x ^ 4 = ∫ x in Ioc a b, V x ^ 4 :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [hV_eq (Ioc_subset_Icc_self hx)]
  rw [hcongr2, hcongr4]
  set M : ℝ := ∫ x in Ioc a b, V x ^ 2
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hV0 : ∫ x in Ioc a b, V x ^ 4 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_le := sq_le_integral_mul_integral_deriv_interval hab hv_int hv_eq hvb hv'_sq
        (Ioc_subset_Icc_self hx)
      rw [hcongr2, ← hM0, Real.sqrt_zero, zero_mul] at hx_le
      have hVx0 : v x = 0 := sq_eq_zero_iff.mp (le_antisymm hx_le (sq_nonneg _))
      rw [← hV_eq (Ioc_subset_Icc_self hx), hVx0, zero_pow (by decide)]
    rw [hV0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM_nn 3))
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
  · let G : ℝ → ℝ := fun x ↦ (∫ t in a..x, V t ^ 2) - M / 2
    have hV2_int : IntervalIntegrable (fun t ↦ V t ^ 2) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact hV_cont.pow 2
    have hG_int_ac : AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, V t ^ 2) a b :=
      hV2_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ M / 2) a b :=
      (LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
        fun _ _ _ _ ↦ by simp).congr (fun _ _ ↦ rfl)
    have hG_ac : AbsolutelyContinuousOnInterval G a b := hG_int_ac.sub hconst_ac
    have hG_cont : ContinuousOn G (Icc a b) := by
      simpa only [uIcc_of_le hab] using hG_ac.continuousOn
    have hGa : G a = -M / 2 := by
      dsimp only [G]
      rw [intervalIntegral.integral_same]
      ring
    have hGb : G b = M / 2 := by
      dsimp only [G]
      rw [intervalIntegral.integral_of_le hab]
      change M - M / 2 = M / 2
      ring
    have hV2_ac : AbsolutelyContinuousOnInterval (fun x ↦ V x ^ 2) a b :=
      (hV_ac.mul hV_ac).congr fun _ _ ↦ (sq _).symm
    have hG_deriv : ∀ᵐ x, x ∈ Icc a b → deriv G x = V x ^ 2 := by
      filter_upwards [hV2_int.ae_hasDerivAt_integral] with x hx hx_mem
      have hx_u : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
      exact ((hx hx_u a left_mem_uIcc).sub_const (M / 2)).deriv
    have hV2_deriv : ∀ᵐ x, x ∈ Icc a b → deriv (fun t ↦ V t ^ 2) x = 2 * V x * v' x := by
      filter_upwards [hv_int.ae_hasDerivAt_integral] with x hx hx_mem
      have hx_u : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
      refine (((hx hx_u a left_mem_uIcc).pow 2).deriv).trans ?_
      simp only [Nat.add_one_sub_one, pow_one]
      dsimp only [V]
      ring
    have hibp : ∫ x in a..b, (fun t ↦ V t ^ 2) x * deriv G x =
        V b ^ 2 * G b - V a ^ 2 * G a - ∫ x in a..b, deriv (fun t ↦ V t ^ 2) x * G x :=
      hV2_ac.integral_mul_deriv_eq_deriv_mul hG_ac
    have h_lhs : ∫ x in a..b, V x ^ 2 * deriv G x = ∫ x in Ioc a b, V x ^ 4 := by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hG_deriv] with x hx hx_mem
      rw [hx (Ioc_subset_Icc_self hx_mem)]
      ring
    have h_rhs : ∫ x in a..b, deriv (fun t ↦ V t ^ 2) x * G x =
        2 * ∫ x in Ioc a b, v' x * (G x * V x) := by
      rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hV2_deriv] with x hx hx_mem
      rw [hx (Ioc_subset_Icc_self hx_mem)]
      ring
    rw [h_lhs, hVa, hVb, zero_pow two_ne_zero, zero_mul, zero_mul, sub_self, zero_sub, h_rhs]
      at hibp
    have h_cross :
        ∫ x in Ioc a b, v' x * (G x * V x) = -(1 / 2 : ℝ) * ∫ x in Ioc a b, V x ^ 4 := by
      linarith
    have hG3_ac : AbsolutelyContinuousOnInterval (fun x ↦ (1 / 3 : ℝ) * G x ^ 3) a b := by
      have hG2 := hG_ac.mul hG_ac
      have hG3 := (hG2.mul hG_ac).const_mul (1 / 3 : ℝ)
      exact hG3.congr fun x _ ↦ by
        dsimp only [Pi.mul_apply]
        ring
    have hG3_deriv : ∀ᵐ x, x ∈ Icc a b →
        deriv (fun t ↦ (1 / 3 : ℝ) * G t ^ 3) x = (G x * V x) ^ 2 := by
      filter_upwards [hV2_int.ae_hasDerivAt_integral] with x hx hx_mem
      have hx_u : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
      have hdG : HasDerivAt G (V x ^ 2) x := (hx hx_u a left_mem_uIcc).sub_const (M / 2)
      have hd3 : HasDerivAt (fun t ↦ (1 / 3 : ℝ) * G t ^ 3)
          ((1 / 3 : ℝ) * (3 * G x ^ 2 * V x ^ 2)) x := by
        simpa using (hdG.pow 3).const_mul (1 / 3 : ℝ)
      exact hd3.deriv.trans (by ring)
    have h_ftc : ∫ x in a..b, deriv (fun t ↦ (1 / 3 : ℝ) * G t ^ 3) x =
        (1 / 3 : ℝ) * G b ^ 3 - (1 / 3 : ℝ) * G a ^ 3 :=
      hG3_ac.integral_deriv_eq_sub
    have h_G2V2 : ∫ x in Ioc a b, (G x * V x) ^ 2 = M ^ 3 / 12 := by
      have hcongr_ftc : ∫ x in a..b, deriv (fun t ↦ (1 / 3 : ℝ) * G t ^ 3) x =
          ∫ x in Ioc a b, (G x * V x) ^ 2 := by
        rw [intervalIntegral.integral_of_le hab]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [hG3_deriv] with x hx hx_mem
        exact hx (Ioc_subset_Icc_self hx_mem)
      rw [← hcongr_ftc, h_ftc, hGa, hGb]
      ring
    have hGV_cont : ContinuousOn (fun x ↦ G x * V x) (Icc a b) := hG_cont.mul hV_cont
    have hint_cross : IntegrableOn (fun x ↦ v' x * (G x * V x)) (Ioc a b) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hv_int.mul_continuousOn (by rwa [uIcc_of_le hab])
    have hint_sq : IntegrableOn (fun x ↦ (G x * V x) ^ 2) (Ioc a b) volume :=
      ((hGV_cont.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    let I4 : ℝ := ∫ x in Ioc a b, V x ^ 4
    let c : ℝ := 6 * M⁻¹ ^ 3 * I4
    have hquad_nonneg : 0 ≤ ∫ x in Ioc a b, (v' x + c * (G x * V x)) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have hquad_eq : ∫ x in Ioc a b, (v' x + c * (G x * V x)) ^ 2 =
        (∫ x in Ioc a b, v' x ^ 2) + 2 * c * (∫ x in Ioc a b, v' x * (G x * V x)) +
          c ^ 2 * (∫ x in Ioc a b, (G x * V x) ^ 2) := by
      have h1 : IntegrableOn (fun x ↦ 2 * c * (v' x * (G x * V x))) (Ioc a b) volume :=
        hint_cross.const_mul (2 * c)
      have h2 : IntegrableOn (fun x ↦ c ^ 2 * (G x * V x) ^ 2) (Ioc a b) volume :=
        hint_sq.const_mul (c ^ 2)
      have h12 : IntegrableOn (fun x ↦ v' x ^ 2 + 2 * c * (v' x * (G x * V x)))
          (Ioc a b) volume := hv'_sq.add h1
      have hcongr : ∫ x in Ioc a b, (v' x + c * (G x * V x)) ^ 2 =
          ∫ x in Ioc a b, (v' x ^ 2 + 2 * c * (v' x * (G x * V x)) +
            c ^ 2 * (G x * V x) ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
      have ha1 := integral_add h12 h2
      have ha2 := integral_add hv'_sq h1
      change ∫ x in Ioc a b, (v' x ^ 2 + 2 * c * (v' x * (G x * V x))) +
          c ^ 2 * (G x * V x) ^ 2 = _ at ha1
      change ∫ x in Ioc a b, v' x ^ 2 + 2 * c * (v' x * (G x * V x)) = _ at ha2
      rw [hcongr, ha1, ha2, integral_const_mul, integral_const_mul]
    rw [hquad_eq, h_cross, h_G2V2] at hquad_nonneg
    have h_alg : (∫ x in Ioc a b, v' x ^ 2) + 2 * c * (-(1 / 2 : ℝ) * I4) +
        c ^ 2 * (M ^ 3 / 12) =
        (∫ x in Ioc a b, v' x ^ 2) - 3 * M⁻¹ ^ 3 * I4 ^ 2 := by
      dsimp only [c]
      field_simp [hM_pos.ne']
      ring
    rw [h_alg] at hquad_nonneg
    have h_mul : 0 ≤ (M ^ 3 / 3) * ((∫ x in Ioc a b, v' x ^ 2) - 3 * M⁻¹ ^ 3 * I4 ^ 2) :=
      mul_nonneg (by positivity) hquad_nonneg
    have h_simp : (M ^ 3 / 3) * ((∫ x in Ioc a b, v' x ^ 2) - 3 * M⁻¹ ^ 3 * I4 ^ 2) =
        (1 / 3 : ℝ) * M ^ 3 * (∫ x in Ioc a b, v' x ^ 2) - I4 ^ 2 := by
      field_simp [hM_pos.ne']
    linarith

/-- **Sharp 1D Sz.-Nagy interpolation on compact intervals**:
for `a ≤ b` and `v(x) = ∫_a^x v'(t) dt` on `[a, b]` with `v(b) = 0` and `v' ∈ L²(a, b)`,
`∫_a^b v(x)^4 dx ≤ 3^{-1/2} (∫_a^b v(x)^2 dx)^{3/2} (∫_a^b v'(x)^2 dx)^{1/2}`. -/
theorem integral_pow_four_le_szNagy_interval {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv_int : IntervalIntegrable v' volume a b)
    (hv_eq : ∀ x ∈ Icc a b, v x = ∫ t in a..x, v' t) (hvb : v b = 0)
    (hv'_sq : IntegrableOn (fun x ↦ v' x ^ 2) (Ioc a b) volume) :
    ∫ x in Ioc a b, v x ^ 4 ≤
      (Real.sqrt 3)⁻¹ * (∫ x in Ioc a b, v x ^ 2) ^ ((3 : ℝ) / 2) *
        Real.sqrt (∫ x in Ioc a b, v' x ^ 2) := by
  have hsq := sq_integral_pow_four_le_szNagy_interval hab hv_int hv_eq hvb hv'_sq
  set M : ℝ := ∫ x in Ioc a b, v x ^ 2
  set D : ℝ := ∫ x in Ioc a b, v' x ^ 2
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hD_nn : 0 ≤ D := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hlhs_nn : 0 ≤ ∫ x in Ioc a b, v x ^ 4 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
  have hrhs_nn : 0 ≤ (Real.sqrt 3)⁻¹ * M ^ ((3 : ℝ) / 2) * Real.sqrt D := by positivity
  have hrhs_sq : ((Real.sqrt 3)⁻¹ * M ^ ((3 : ℝ) / 2) * Real.sqrt D) ^ 2 =
      (1 / 3 : ℝ) * M ^ 3 * D := by
    have h3 : (Real.sqrt 3)⁻¹ ^ 2 = (1 / 3 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hM3 : (M ^ ((3 : ℝ) / 2)) ^ 2 = M ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_nn]
      norm_num
    rw [mul_pow, mul_pow, h3, hM3, Real.sq_sqrt hD_nn]
  rw [← hrhs_sq] at hsq
  nlinarith

/-! ### Global pointwise, `L⁴`, and Sz.-Nagy inequalities on `AiryFormSpace` -/

/-- Global pointwise interpolation bound on `AiryFormSpace`: for every `u ∈ AiryFormSpace` and
`x ≥ 0`, `airyEval u x ^ 2 ≤ ‖airyFormInclusion u‖ * ‖airyDeriv u‖`. -/
theorem airyEval_sq_le_norm_mul_norm_deriv (u : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval u x ^ 2 ≤ ‖airyFormInclusion u‖ * ‖airyDeriv u‖ := by
  let S : Set AiryFormSpace :=
    {w : AiryFormSpace | airyEval w x ^ 2 ≤ ‖airyFormInclusion w‖ * ‖airyDeriv w‖}
  have hS_closed : IsClosed S := by
    have hcont_l : Continuous (fun w : AiryFormSpace ↦ airyEval w x ^ 2) :=
      ((airyEvalCLM hx).continuous.pow 2).congr fun w ↦ by
        dsimp only [Pi.pow_apply]
        rw [airyEvalCLM_apply]
    have hcont_r : Continuous (fun w : AiryFormSpace ↦ ‖airyFormInclusion w‖ * ‖airyDeriv w‖) :=
      airyFormInclusion.continuous.norm.mul (airyDerivCLM.continuous.norm.congr fun w ↦ by
        rw [airyDerivCLM_apply])
    exact isClosed_le hcont_l hcont_r
  have hsub : (airyCompactSubspace : Set AiryFormSpace) ⊆ S := by
    intro v hv_mem
    obtain ⟨L, _, hv⟩ := hasAiryCompactSupport_iff.mp (mem_airyCompactSubspace_iff.mp hv_mem)
    let M : ℝ := max x L
    have hM : 0 ≤ M := hx.trans (le_max_left x L)
    have hvM : airyEval v M = 0 := hv M (le_max_right x L)
    have hv_int : IntervalIntegrable (airyDeriv v : ℝ → ℝ) volume 0 M :=
      intervalIntegrable_of_airyL2 (airyDeriv v) le_rfl hM
    have hv'_sq : IntegrableOn (fun t ↦ (airyDeriv v : ℝ → ℝ) t ^ 2) (Ioc 0 M) volume :=
      ((Lp.memLp (airyDeriv v)).integrable_sq).mono_measure
        (restrict_le_airyMeasure Ioc_subset_Ioi_self)
    have hpt := sq_le_integral_mul_integral_deriv_interval hM hv_int
      (fun t _ ↦ airyEval_def v t) hvM hv'_sq ⟨hx, le_max_left x L⟩
    have hv2_int : Integrable (fun t ↦ airyEval v t ^ 2) airyMeasure := integrable_airyEval_sq v
    have hle_j : ∫ t in Ioc 0 M, airyEval v t ^ 2 ≤ ‖airyFormInclusion v‖ ^ 2 := by
      rw [← integral_airyEval_sq v]
      have h_airy_eq : ∫ t in Ioc 0 M, airyEval v t ^ 2 ∂volume =
          ∫ t in Ioc 0 M, airyEval v t ^ 2 ∂airyMeasure := by
        rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr Ioc_subset_Ioi_self]
      rw [h_airy_eq]
      exact setIntegral_le_integral hv2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hle_d : ∫ t in Ioc 0 M, (airyDeriv v : ℝ → ℝ) t ^ 2 ≤ ‖airyDeriv v‖ ^ 2 := by
      rw [← integral_airyDeriv_sq v,
        ← setIntegral_airyMeasure_eq_volume measurableSet_Ioc Ioc_subset_Ioi_self]
      exact setIntegral_le_integral (Lp.memLp (airyDeriv v)).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    calc airyEval v x ^ 2
        ≤ Real.sqrt (∫ t in Ioc 0 M, airyEval v t ^ 2) *
            Real.sqrt (∫ t in Ioc 0 M, (airyDeriv v : ℝ → ℝ) t ^ 2) := hpt
      _ ≤ Real.sqrt (‖airyFormInclusion v‖ ^ 2) * Real.sqrt (‖airyDeriv v‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hle_j) (Real.sqrt_le_sqrt hle_d)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖airyFormInclusion v‖ * ‖airyDeriv v‖ := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hcl : (univ : Set AiryFormSpace) ⊆ S := by
    rw [← dense_airyCompactSubspace.closure_eq]
    exact hS_closed.closure_subset_iff.mpr hsub
  exact hcl (mem_univ u)

/-- Uniform sup-norm bound `|airyEval u x| ≤ ‖u‖` for all `u ∈ AiryFormSpace` and `x ≥ 0`. -/
private lemma abs_airyEval_le_norm (u : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    |airyEval u x| ≤ ‖u‖ := by
  have hsq : airyEval u x ^ 2 ≤ ‖u‖ ^ 2 :=
    (airyEval_sq_le_norm_mul_norm_deriv u hx).trans
      (by
        rw [sq]
        exact mul_le_mul (norm_airyFormInclusion_le u) (norm_airyDeriv_le u)
          (norm_nonneg _) (norm_nonneg _))
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

/-- Integrability of `x ↦ airyEval u x ^ 4` on `airyMeasure` for every `u ∈ AiryFormSpace`. -/
theorem integrable_pow_four_airyEval (u : AiryFormSpace) :
    Integrable (fun x ↦ airyEval u x ^ 4) airyMeasure := by
  have hmeas : AEStronglyMeasurable (fun x ↦ airyEval u x ^ 4) airyMeasure :=
    aestronglyMeasurable_airyMeasure_of_continuousOn
      (((continuousOn_airyEval u).pow 4).mono Ioi_subset_Ici_self)
  have hdom : Integrable (fun x ↦ (‖airyFormInclusion u‖ * ‖airyDeriv u‖) * airyEval u x ^ 2)
      airyMeasure :=
    (integrable_airyEval_sq u).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  have hnn : 0 ≤ airyEval u x ^ 4 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, show airyEval u x ^ 4 =
    airyEval u x ^ 2 * airyEval u x ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (airyEval_sq_le_norm_mul_norm_deriv u hx.le) (sq_nonneg _)

/-- Continuity of `u ↦ ∫ x, airyEval u x ^ 4 ∂airyMeasure` on `AiryFormSpace`. -/
theorem continuous_integral_pow_four_airyEval :
    Continuous (fun u : AiryFormSpace ↦ ∫ x, airyEval u x ^ 4 ∂airyMeasure) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let M : ℝ := (2 * ‖u‖ + 1) * ((‖u‖ + 1) ^ 2 + ‖u‖ ^ 2) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv
  have hv1 : ‖v - u‖ < 1 := hv.trans_le (min_le_left _ _)
  have hvε : ‖v - u‖ < ε / M := hv.trans_le (min_le_right _ _)
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖(v - u) + u‖ := by congr 1; abel
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + ‖u‖ := by linarith
      _ = ‖u‖ + 1 := add_comm _ _
  have hint_diff : Integrable (fun x ↦ airyEval v x ^ 4 - airyEval u x ^ 4) airyMeasure :=
    (integrable_pow_four_airyEval v).sub (integrable_pow_four_airyEval u)
  have hint_bd : Integrable (fun x ↦
      ‖v - u‖ * (2 * ‖u‖ + 1) * (airyEval v x ^ 2 + airyEval u x ^ 2)) airyMeasure :=
    ((integrable_airyEval_sq v).add (integrable_airyEval_sq u)).const_mul _
  have hpt : ∀ᵐ x ∂airyMeasure, |airyEval v x ^ 4 - airyEval u x ^ 4| ≤
      ‖v - u‖ * (2 * ‖u‖ + 1) * (airyEval v x ^ 2 + airyEval u x ^ 2) := by
    filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
    have hdiff : |airyEval v x - airyEval u x| ≤ ‖v - u‖ := by
      rw [← airyEval_sub_of_nonneg v u hx.le]
      exact abs_airyEval_le_norm (v - u) hx.le
    have hsum : |airyEval v x + airyEval u x| ≤ 2 * ‖u‖ + 1 := by
      have hv_b : |airyEval v x| ≤ ‖v‖ := abs_airyEval_le_norm v hx.le
      have hu_b : |airyEval u x| ≤ ‖u‖ := abs_airyEval_le_norm u hx.le
      have htri : |airyEval v x + airyEval u x| ≤ |airyEval v x| + |airyEval u x| :=
        abs_add_le _ _
      linarith
    have hfac : airyEval v x ^ 4 - airyEval u x ^ 4 =
        (airyEval v x - airyEval u x) * (airyEval v x + airyEval u x) *
          (airyEval v x ^ 2 + airyEval u x ^ 2) := by ring
    rw [hfac, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ airyEval v x ^ 2 + airyEval u x ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hdiff hsum (abs_nonneg _) (norm_nonneg _)) (by positivity)
  have hnorm_J :
      ‖airyFormInclusion v‖ ^ 2 + ‖airyFormInclusion u‖ ^ 2 ≤ (‖u‖ + 1) ^ 2 + ‖u‖ ^ 2 :=
    add_le_add
      (sq_le_sq' (by linarith [norm_nonneg (airyFormInclusion v), norm_nonneg u])
        ((norm_airyFormInclusion_le v).trans hv_norm))
      (sq_le_sq' (by linarith [norm_nonneg (airyFormInclusion u), norm_nonneg u])
        (norm_airyFormInclusion_le u))
  have hint_eq : ∫ x, (airyEval v x ^ 2 + airyEval u x ^ 2) ∂airyMeasure =
      ‖airyFormInclusion v‖ ^ 2 + ‖airyFormInclusion u‖ ^ 2 := by
    rw [integral_add (integrable_airyEval_sq v) (integrable_airyEval_sq u),
      integral_airyEval_sq v, integral_airyEval_sq u]
  rw [Real.dist_eq, ← integral_sub (integrable_pow_four_airyEval v)
    (integrable_pow_four_airyEval u)]
  calc |∫ x, (airyEval v x ^ 4 - airyEval u x ^ 4) ∂airyMeasure|
      ≤ ∫ x, |airyEval v x ^ 4 - airyEval u x ^ 4| ∂airyMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ x, (‖v - u‖ * (2 * ‖u‖ + 1) * (airyEval v x ^ 2 + airyEval u x ^ 2)) ∂airyMeasure :=
        integral_mono_ae hint_diff.norm hint_bd hpt
    _ = ‖v - u‖ * (2 * ‖u‖ + 1) * (‖airyFormInclusion v‖ ^ 2 + ‖airyFormInclusion u‖ ^ 2) := by
        rw [integral_const_mul, hint_eq]
    _ ≤ ‖v - u‖ * (2 * ‖u‖ + 1) * ((‖u‖ + 1) ^ 2 + ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_J (by positivity)
    _ ≤ ‖v - u‖ * M := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        dsimp only [M]
        linarith
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hvε hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- **Global Sz.-Nagy interpolation inequality on `AiryFormSpace`**:
for every `u ∈ AiryFormSpace`,
`∫_0^∞ u(x)^4 dx ≤ 3^{-1/2} ‖J u‖_{L²}^3 ‖u'‖_{L²}`. -/
theorem integral_pow_four_airyEval_le_szNagy (u : AiryFormSpace) :
    ∫ x, airyEval u x ^ 4 ∂airyMeasure ≤
      (Real.sqrt 3)⁻¹ * ‖airyFormInclusion u‖ ^ 3 * ‖airyDeriv u‖ := by
  let S : Set AiryFormSpace := {w : AiryFormSpace |
    ∫ x, airyEval w x ^ 4 ∂airyMeasure ≤
      (Real.sqrt 3)⁻¹ * ‖airyFormInclusion w‖ ^ 3 * ‖airyDeriv w‖}
  have hS_closed : IsClosed S := by
    have hcont_r : Continuous (fun w : AiryFormSpace ↦
        (Real.sqrt 3)⁻¹ * ‖airyFormInclusion w‖ ^ 3 * ‖airyDeriv w‖) :=
      (continuous_const.mul (airyFormInclusion.continuous.norm.pow 3)).mul
        (airyDerivCLM.continuous.norm.congr fun w ↦ by rw [airyDerivCLM_apply])
    exact isClosed_le continuous_integral_pow_four_airyEval hcont_r
  have hsub : (airyCompactSubspace : Set AiryFormSpace) ⊆ S := by
    intro v hv_mem
    obtain ⟨L, hL, hv⟩ := hasAiryCompactSupport_iff.mp (mem_airyCompactSubspace_iff.mp hv_mem)
    have hv_int : IntervalIntegrable (airyDeriv v : ℝ → ℝ) volume 0 L :=
      intervalIntegrable_of_airyL2 (airyDeriv v) le_rfl hL
    have hv'_sq : IntegrableOn (fun x ↦ (airyDeriv v : ℝ → ℝ) x ^ 2) (Ioc 0 L) volume :=
      ((Lp.memLp (airyDeriv v)).integrable_sq).mono_measure
        (restrict_le_airyMeasure Ioc_subset_Ioi_self)
    have h_int_bnd := integral_pow_four_le_szNagy_interval hL hv_int
      (fun x _ ↦ airyEval_def v x) (hv L le_rfl) hv'_sq
    have h_lhs_eq : ∫ x, airyEval v x ^ 4 ∂airyMeasure = ∫ x in Ioc 0 L, airyEval v x ^ 4 := by
      have hae : (fun x ↦ airyEval v x ^ 4) =ᵐ[airyMeasure]
          Set.indicator (Ioc 0 L) (fun x ↦ airyEval v x ^ 4) := by
        filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
        by_cases hxL : x ≤ L
        · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) L from ⟨hx, hxL⟩)]
        · have hLx : L ≤ x := (not_le.mp hxL).le
          rw [Set.indicator_of_notMem (fun (hmem : x ∈ Ioc (0 : ℝ) L) ↦ hxL hmem.2),
            hv x hLx, zero_pow (by decide)]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, airyMeasure_def,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
    have hle_j : ∫ x in Ioc 0 L, airyEval v x ^ 2 ≤ ‖airyFormInclusion v‖ ^ 2 := by
      rw [← integral_airyEval_sq v]
      have h_airy_eq : ∫ x in Ioc 0 L, airyEval v x ^ 2 ∂volume =
          ∫ x in Ioc 0 L, airyEval v x ^ 2 ∂airyMeasure := by
        rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr Ioc_subset_Ioi_self]
      rw [h_airy_eq]
      exact setIntegral_le_integral (integrable_airyEval_sq v)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hle_d : ∫ x in Ioc 0 L, (airyDeriv v : ℝ → ℝ) x ^ 2 ≤ ‖airyDeriv v‖ ^ 2 := by
      rw [← integral_airyDeriv_sq v,
        ← setIntegral_airyMeasure_eq_volume measurableSet_Ioc Ioc_subset_Ioi_self]
      exact setIntegral_le_integral (Lp.memLp (airyDeriv v)).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpow3 : (∫ x in Ioc 0 L, airyEval v x ^ 2) ^ ((3 : ℝ) / 2) ≤
        ‖airyFormInclusion v‖ ^ 3 := by
      have hrpow_le := Real.rpow_le_rpow
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) hle_j
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      refine hrpow_le.trans_eq ?_
      have hexp : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), hexp, Real.rpow_natCast]
    have hsqrt_le : Real.sqrt (∫ x in Ioc 0 L, (airyDeriv v : ℝ → ℝ) x ^ 2) ≤ ‖airyDeriv v‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle_d
    calc ∫ x, airyEval v x ^ 4 ∂airyMeasure
        = ∫ x in Ioc 0 L, airyEval v x ^ 4 := h_lhs_eq
      _ ≤ (Real.sqrt 3)⁻¹ * (∫ x in Ioc 0 L, airyEval v x ^ 2) ^ ((3 : ℝ) / 2) *
            Real.sqrt (∫ x in Ioc 0 L, (airyDeriv v : ℝ → ℝ) x ^ 2) := h_int_bnd
      _ ≤ (Real.sqrt 3)⁻¹ * ‖airyFormInclusion v‖ ^ 3 * ‖airyDeriv v‖ := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hpow3 (by positivity))
            hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hcl : (univ : Set AiryFormSpace) ⊆ S := by
    rw [← dense_airyCompactSubspace.closure_eq]
    exact hS_closed.closure_subset_iff.mpr hsub
  exact hcl (mem_univ u)

/-! ### Keller's ground-state potential bound and non-vacuity witness -/

/-- **Keller's ground-state potential bound**:
if `W : ℝ → ℝ` has `W_- = max (-W) 0 ∈ L²(0, ∞)`, `κ > 0`, `E > 0`, and
there exists a nonzero `v ∈ AiryFormSpace` satisfying `W v² ∈ L¹(0, ∞)` and the Rayleigh energy
bound `κ ‖v'‖_{L²}² + ∫_0^∞ W(x) v(x)² dx ≤ -E ‖J v‖_{L²}²`, then
`(16 / 3) √κ E^{3/2} ≤ ∫_0^∞ max(-W(x), 0)^2 dx`. -/
theorem keller_ground_state_potential_bound {W : ℝ → ℝ}
    (hW_neg : MemLp (fun x ↦ max (-W x) 0) 2 airyMeasure)
    {κ E : ℝ} (hκ : 0 < κ) (hE : 0 < E) {v : AiryFormSpace} (hv : v ≠ 0)
    (hWv : Integrable (fun x ↦ W x * airyEval v x ^ 2) airyMeasure)
    (hsub : κ * ‖airyDeriv v‖ ^ 2 + ∫ x, W x * airyEval v x ^ 2 ∂airyMeasure ≤
      -E * ‖airyFormInclusion v‖ ^ 2) :
    (16 / 3 : ℝ) * Real.sqrt κ * E ^ ((3 : ℝ) / 2) ≤ ∫ x, max (-W x) 0 ^ 2 ∂airyMeasure := by
  let Wneg : ℝ → ℝ := fun x ↦ max (-W x) 0
  have hv2_mem : MemLp (fun x ↦ airyEval v x ^ 2) 2 airyMeasure := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact aestronglyMeasurable_airyMeasure_of_continuousOn
        (((continuousOn_airyEval v).pow 2).mono Ioi_subset_Ici_self)
    · simpa only [show ∀ x : ℝ, (airyEval v x ^ 2) ^ 2 = airyEval v x ^ 4 by intro x; ring] using
        integrable_pow_four_airyEval v
  have hint_prod : Integrable (fun x ↦ Wneg x * airyEval v x ^ 2) airyMeasure :=
    hW_neg.integrable_mul hv2_mem
  have hneg_le : -(∫ x, W x * airyEval v x ^ 2 ∂airyMeasure) ≤
      ∫ x, Wneg x * airyEval v x ^ 2 ∂airyMeasure := by
    rw [← integral_neg]
    refine integral_mono hWv.neg hint_prod fun x ↦ ?_
    have hW_dom : -W x ≤ Wneg x := le_max_left (-W x) 0
    have hmul := mul_le_mul_of_nonneg_right hW_dom (sq_nonneg (airyEval v x))
    simpa only [neg_mul] using hmul
  have hcs : ∫ x, Wneg x * airyEval v x ^ 2 ∂airyMeasure ≤
      Real.sqrt (∫ x, Wneg x ^ 2 ∂airyMeasure) *
        Real.sqrt (∫ x, airyEval v x ^ 4 ∂airyMeasure) := by
    have hcs_abs := integral_abs_mul_le_sqrt_mul_sqrt hW_neg.aestronglyMeasurable
      hv2_mem.aestronglyMeasurable hW_neg.integrable_sq hv2_mem.integrable_sq
    have hcongr_l : ∫ x, |Wneg x| * |airyEval v x ^ 2| ∂airyMeasure =
        ∫ x, Wneg x * airyEval v x ^ 2 ∂airyMeasure :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [Wneg]
        rw [abs_of_nonneg (le_max_right (-W x) 0), abs_of_nonneg (sq_nonneg _)])
    have hcongr_r : ∫ x, (airyEval v x ^ 2) ^ 2 ∂airyMeasure =
        ∫ x, airyEval v x ^ 4 ∂airyMeasure :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rwa [hcongr_l, hcongr_r] at hcs_abs
  have hJ_pos : 0 < ‖airyFormInclusion v‖ := norm_airyFormInclusion_pos_iff.mpr hv
  have hD_pos : 0 < ‖airyDeriv v‖ := norm_airyDeriv_pos_iff.mpr hv
  set J : ℝ := ‖airyFormInclusion v‖
  set D : ℝ := ‖airyDeriv v‖
  set N2 : ℝ := ∫ x, Wneg x ^ 2 ∂airyMeasure
  have hN2_nn : 0 ≤ N2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h_energy : E * J ^ 2 + κ * D ^ 2 ≤
      Real.sqrt N2 * Real.sqrt (∫ x, airyEval v x ^ 4 ∂airyMeasure) :=
    (by linarith : E * J ^ 2 + κ * D ^ 2 ≤ -(∫ x, W x * airyEval v x ^ 2 ∂airyMeasure)).trans
      (hneg_le.trans hcs)
  have h_energy_sq : (E * J ^ 2 + κ * D ^ 2) ^ 2 ≤
      N2 * ((Real.sqrt 3)⁻¹ * J ^ 3 * D) := by
    have hsq1 : (E * J ^ 2 + κ * D ^ 2) ^ 2 ≤
        (Real.sqrt N2 * Real.sqrt (∫ x, airyEval v x ^ 4 ∂airyMeasure)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_energy 2
    have h4_nn : 0 ≤ ∫ x, airyEval v x ^ 4 ∂airyMeasure :=
      integral_nonneg fun x ↦ by positivity
    rw [mul_pow, Real.sq_sqrt hN2_nn, Real.sq_sqrt h4_nn] at hsq1
    exact hsq1.trans (mul_le_mul_of_nonneg_left (integral_pow_four_airyEval_le_szNagy v) hN2_nn)
  set s : ℝ := Real.sqrt (D / J)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hD_pos hJ_pos)
  have hs_sq : s ^ 2 = D / J := Real.sq_sqrt (div_pos hD_pos hJ_pos).le
  have h_factor : E * J ^ 2 + κ * D ^ 2 = J ^ 2 * s * (E / s + κ * s ^ 3) := by
    calc E * J ^ 2 + κ * D ^ 2
        = E * J ^ 2 + κ * J ^ 2 * (D / J) ^ 2 := by
          field_simp [hJ_pos.ne']
      _ = E * J ^ 2 * (s / s) + κ * J ^ 2 * (s ^ 2) ^ 2 := by
          rw [div_self hs_pos.ne', mul_one, hs_sq]
      _ = J ^ 2 * s * (E / s + κ * s ^ 3) := by
          field_simp [hs_pos.ne']
  have h_factor_sq : (E * J ^ 2 + κ * D ^ 2) ^ 2 = J ^ 3 * D * (E / s + κ * s ^ 3) ^ 2 := by
    rw [h_factor, mul_pow, mul_pow, hs_sq]
    field_simp [hJ_pos.ne']
  have hJD_pos : 0 < J ^ 3 * D := by positivity
  have h_div : (E / s + κ * s ^ 3) ^ 2 ≤ (Real.sqrt 3)⁻¹ * N2 := by
    rw [h_factor_sq] at h_energy_sq
    nlinarith [mul_le_mul_of_nonneg_left h_energy_sq (inv_nonneg.mpr hJD_pos.le),
      inv_mul_cancel₀ hJD_pos.ne']
  have h_quad : (E / s + κ * s ^ 3) ^ 4 ≤ (1 / 3 : ℝ) * N2 ^ 2 := by
    have hsq2 : ((E / s + κ * s ^ 3) ^ 2) ^ 2 ≤ ((Real.sqrt 3)⁻¹ * N2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_div 2
    have h3 : (Real.sqrt 3)⁻¹ ^ 2 = (1 / 3 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    calc (E / s + κ * s ^ 3) ^ 4 = ((E / s + κ * s ^ 3) ^ 2) ^ 2 := by ring
      _ ≤ ((Real.sqrt 3)⁻¹ * N2) ^ 2 := hsq2
      _ = (1 / 3 : ℝ) * N2 ^ 2 := by rw [mul_pow, h3]
  have h_amgm : (256 / 27 : ℝ) * E ^ 3 * κ ≤ (E / s + κ * s ^ 3) ^ 4 := by
    let p1 : ℝ := 4 * E / (3 * s)
    let p4 : ℝ := 4 * κ * s ^ 3
    have hp1 : 0 ≤ p1 := by positivity
    have hp4 : 0 ≤ p4 := by positivity
    have ham := Real.geom_mean_le_arith_mean4_weighted
      (w₁ := 1 / 4) (w₂ := 1 / 4) (w₃ := 1 / 4) (w₄ := 1 / 4)
      (p₁ := p1) (p₂ := p1) (p₃ := p1) (p₄ := p4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hp1 hp1 hp1 hp4 (by norm_num)
    have h_arith : (1 / 4 : ℝ) * p1 + (1 / 4 : ℝ) * p1 + (1 / 4 : ℝ) * p1 + (1 / 4 : ℝ) * p4 =
        E / s + κ * s ^ 3 := by
      dsimp only [p1, p4]
      ring
    rw [h_arith] at ham
    have ham4 := pow_le_pow_left₀ (by positivity) ham 4
    have hrpow4 (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx]
      norm_num
    have h_geom4 : (p1 ^ ((1 : ℝ) / 4) * p1 ^ ((1 : ℝ) / 4) * p1 ^ ((1 : ℝ) / 4) *
        p4 ^ ((1 : ℝ) / 4)) ^ 4 = (256 / 27 : ℝ) * E ^ 3 * κ := by
      rw [mul_pow, mul_pow, mul_pow, hrpow4 p1 hp1, hrpow4 p4 hp4]
      dsimp only [p1, p4]
      field_simp [hs_pos.ne']
      ring
    rwa [h_geom4] at ham4
  have hN2_sq : ((16 / 3 : ℝ) * Real.sqrt κ * E ^ ((3 : ℝ) / 2)) ^ 2 ≤ N2 ^ 2 := by
    have hE3 : (E ^ ((3 : ℝ) / 2)) ^ 2 = E ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hE.le]
      norm_num
    have h_lhs_sq : ((16 / 3 : ℝ) * Real.sqrt κ * E ^ ((3 : ℝ) / 2)) ^ 2 =
        (256 / 9 : ℝ) * E ^ 3 * κ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le, hE3]
      ring
    rw [h_lhs_sq]
    linarith
  nlinarith [show (0 : ℝ) ≤ (16 / 3 : ℝ) * Real.sqrt κ * E ^ ((3 : ℝ) / 2) by positivity]

/-- **Non-vacuity witness for Keller's ground-state potential bound**:
constructs an explicit nonzero compactly supported piecewise-linear tent function `v ∈ L_c*`
supported on `[0, 1]` and a constant negative potential well `W = -65 · 1_{(0, 1]}` satisfying all
hypotheses and the conclusion of `keller_ground_state_potential_bound` with `κ = 1` and
`E = 1`. -/
theorem exists_keller_ground_state_witness :
    ∃ (c κ E : ℝ) (W : ℝ → ℝ) (v : AiryFormSpace),
      0 < c ∧ 0 < κ ∧ 0 < E ∧ v ≠ 0 ∧ HasAiryCompactSupport v ∧
        W = Set.indicator (Ioc 0 1) (fun _ ↦ -c) ∧
        MemLp (fun x ↦ max (-W x) 0) 2 airyMeasure ∧
        Integrable (fun x ↦ W x * airyEval v x ^ 2) airyMeasure ∧
        κ * ‖airyDeriv v‖ ^ 2 + ∫ x, W x * airyEval v x ^ 2 ∂airyMeasure ≤
          -E * ‖airyFormInclusion v‖ ^ 2 ∧
        (16 / 3 : ℝ) * Real.sqrt κ * E ^ ((3 : ℝ) / 2) ≤
          ∫ x, max (-W x) 0 ^ 2 ∂airyMeasure := by
  let gfun : ℝ → ℝ :=
    Set.indicator (Ioc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) -
      Set.indicator (Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hmem1 :
      MemLp (Set.indicator (Ioc (0 : ℝ) (1 / 2)) (fun _ : ℝ ↦ (1 : ℝ))) 2 airyMeasure := by
    refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr ?_)
    rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
    exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))
  have hmem2 :
      MemLp (Set.indicator (Ioc (1 / 2 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ))) 2 airyMeasure := by
    refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr ?_)
    rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
    exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))
  let g : AiryL2 := (hmem1.sub hmem2).toLp gfun
  have hprim (x : ℝ) (hx : 0 ≤ x) :
      ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t =
        max 0 (min x (1 / 2 : ℝ)) - max 0 (min x 1 - 1 / 2) := by
    have hae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] gfun :=
      ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1)
        (MemLp.coeFn_toLp (hmem1.sub hmem2))
    rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae]
    have hint1 : IntegrableOn (Set.indicator (Ioc (0 : ℝ) (1 / 2)) (fun _ : ℝ ↦ (1 : ℝ)))
        (Ioc 0 x) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc]
      exact integrableOn_const (hs :=
        ((measure_mono (inter_subset_left (s := Ioc (0 : ℝ) (1 / 2)))).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
    have hint2 : IntegrableOn (Set.indicator (Ioc (1 / 2 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)))
        (Ioc 0 x) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc]
      exact integrableOn_const (hs :=
        ((measure_mono (inter_subset_left (s := Ioc (1 / 2 : ℝ) 1))).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
    dsimp only [gfun]
    simp only [Pi.sub_apply]
    rw [integral_sub hint1 hint2]
    have hcalc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
        ∫ t in Ioc (0 : ℝ) x, Set.indicator (Ioc a b) (fun _ : ℝ ↦ (1 : ℝ)) t =
          max 0 (min x b - a) := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioc, max_eq_left ha, min_comm b x, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioc]
      rcases le_or_gt (min x b - a) 0 with hle | hgt
      · rw [max_eq_left hle, ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero]
      · rw [max_eq_right hgt.le, ENNReal.toReal_ofReal hgt.le]
    rw [hcalc 0 (1 / 2) le_rfl (by norm_num), sub_zero,
      hcalc (1 / 2) 1 (by norm_num) (by norm_num)]
  have hw : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t)
      2 airyMeasure := by
    have hcont_fn : Continuous (fun x : ℝ ↦
        max 0 (min x (1 / 2 : ℝ)) - max 0 (min x 1 - 1 / 2)) := by fun_prop
    have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) (Ici 0) :=
      hcont_fn.continuousOn.congr fun x hx ↦ hprim x hx
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) airyMeasure :=
      aestronglyMeasurable_airyMeasure_of_continuousOn
        ((Continuous.continuousOn (by fun_prop)).mul (hcont.mono Ioi_subset_Ici_self))
    have hdom :
        MemLp (Set.indicator (Ioc (0 : ℝ) 1) (fun _ : ℝ ↦ Real.sqrt 2)) 2 airyMeasure := by
      refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr ?_)
      rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
      exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hprim x hx.le]
    by_cases hx1 : x ≤ 1
    · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx, hx1⟩)]
      have h1 : Real.sqrt (1 + x) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
      have hm1_nn : 0 ≤ max 0 (min x (1 / 2 : ℝ)) := le_max_left _ _
      have hm1_le : max 0 (min x (1 / 2 : ℝ)) ≤ 1 :=
        max_le zero_le_one ((min_le_right _ _).trans (by norm_num))
      have hm2_nn : 0 ≤ max 0 (min x 1 - 1 / 2) := le_max_left _ _
      have hm2_le : max 0 (min x 1 - 1 / 2) ≤ 1 :=
        max_le zero_le_one (by linarith [min_le_right x (1 : ℝ)])
      have hdiff_abs : |max 0 (min x (1 / 2 : ℝ)) - max 0 (min x 1 - 1 / 2)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc Real.sqrt (1 + x) * |max 0 (min x (1 / 2 : ℝ)) - max 0 (min x 1 - 1 / 2)|
          ≤ Real.sqrt 2 * 1 := mul_le_mul h1 hdiff_abs (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 := mul_one _
    · have hx_gt : 1 < x := not_le.mp hx1
      rw [Set.indicator_of_notMem (fun (hmem : x ∈ Ioc (0 : ℝ) 1) ↦ hx1 hmem.2),
        min_eq_right (by linarith : (1 / 2 : ℝ) ≤ x), min_eq_right hx_gt.le]
      norm_num
  let v : AiryFormSpace := mkAiryFormSpace g hw
  have hv_eval (x : ℝ) (hx : 0 ≤ x) :
      airyEval v x = max 0 (min x (1 / 2 : ℝ)) - max 0 (min x 1 - 1 / 2) := by
    rw [airyEval_def, airyDeriv_mkAiryFormSpace]
    exact hprim x hx
  have hv_supp : HasAiryCompactSupport v := by
    rw [hasAiryCompactSupport_iff]
    refine ⟨1, zero_le_one, fun x hx ↦ ?_⟩
    rw [hv_eval x (zero_le_one.trans hx), min_eq_right (by linarith : (1 / 2 : ℝ) ≤ x),
      min_eq_right hx]
    norm_num
  have hv_J2_lb : (1 / 64 : ℝ) ≤ ‖airyFormInclusion v‖ ^ 2 := by
    rw [← integral_airyEval_sq v]
    have hsub_ioi : Ioc (1 / 4 : ℝ) (1 / 2) ⊆ Ioi (0 : ℝ) :=
      fun _ h ↦ lt_trans (by norm_num) h.1
    have hset : ∫ x in Ioc (1 / 4 : ℝ) (1 / 2), airyEval v x ^ 2 ∂airyMeasure ≤
        ∫ x, airyEval v x ^ 2 ∂airyMeasure :=
      setIntegral_le_integral (integrable_airyEval_sq v)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h_airy_eq : ∫ x in Ioc (1 / 4 : ℝ) (1 / 2), airyEval v x ^ 2 ∂airyMeasure =
        ∫ x in Ioc (1 / 4 : ℝ) (1 / 2), airyEval v x ^ 2 ∂volume := by
      rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub_ioi]
    have h_const_le : ∫ x in Ioc (1 / 4 : ℝ) (1 / 2), (1 / 16 : ℝ) ∂volume ≤
        ∫ x in Ioc (1 / 4 : ℝ) (1 / 2), airyEval v x ^ 2 ∂volume := by
      refine setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Ioc]; simp))
        ((integrable_airyEval_sq v).mono_measure (restrict_le_airyMeasure hsub_ioi))
        measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 ≤ x := by linarith [hx.1]
      rw [hv_eval x hx0, min_eq_left hx.2, max_eq_right hx0,
        min_eq_left (hx.2.trans (by norm_num)),
        max_eq_left (by linarith [hx.2] : x - 1 / 2 ≤ 0), sub_zero]
      nlinarith [hx.1]
    have h_val : ∫ x in Ioc (1 / 4 : ℝ) (1 / 2), (1 / 16 : ℝ) ∂volume = 1 / 64 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  have hv_ne : v ≠ 0 := by
    intro h0
    have hzero : ‖airyFormInclusion v‖ ^ 2 = 0 := by
      rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]
    linarith [hv_J2_lb]
  have hv_D2_ub : ‖airyDeriv v‖ ^ 2 ≤ 1 := by
    rw [← integral_airyDeriv_sq v, airyDeriv_mkAiryFormSpace]
    have hae : (fun x ↦ (g : ℝ → ℝ) x ^ 2) =ᵐ[airyMeasure] fun x ↦ gfun x ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp (hmem1.sub hmem2)] with x hx
      rw [hx]
    have hle : ∫ x, gfun x ^ 2 ∂airyMeasure ≤
        ∫ x, Set.indicator (Ioc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) x ∂airyMeasure := by
      have hint_g : Integrable (fun x ↦ gfun x ^ 2) airyMeasure :=
        (Lp.memLp g).integrable_sq.congr hae
      have hint_ind : Integrable (Set.indicator (Ioc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)))
          airyMeasure :=
        integrable_indicator_iff measurableSet_Ioc |>.mpr
          (integrableOn_const (hs := by
            rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
            exact ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne))
      refine integral_mono hint_g hint_ind fun x ↦ ?_
      dsimp only [gfun, Pi.sub_apply]
      by_cases hx1 : x ∈ Ioc (0 : ℝ) (1 / 2)
      · have hx1' : x ∈ Ioc (0 : ℝ) 1 := ⟨hx1.1, hx1.2.trans (by norm_num)⟩
        have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt_of_ge hx1.2 h.1
        rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, Set.indicator_of_mem hx1']
        norm_num
      · by_cases hx2 : x ∈ Ioc (1 / 2 : ℝ) 1
        · have hx1' : x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx2.1], hx2.2⟩
          rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, Set.indicator_of_mem hx1']
          norm_num
        · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, sub_zero, sq, mul_zero]
          exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    have hind_val :
        ∫ x, Set.indicator (Ioc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) x ∂airyMeasure = 1 := by
      rw [integral_indicator measurableSet_Ioc, airyMeasure_def,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [integral_congr_ae hae]
    exact hle.trans_eq hind_val
  let c : ℝ := 65
  let W : ℝ → ℝ := Set.indicator (Ioc 0 1) (fun _ ↦ -c)
  have hW_neg_eq : (fun x ↦ max (-W x) 0) = Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ c) := by
    ext x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · simp only [W, Set.indicator_of_mem hx]
      norm_num [c]
    · simp only [W, Set.indicator_of_notMem hx, neg_zero, max_self]
  have hW_neg : MemLp (fun x ↦ max (-W x) 0) 2 airyMeasure := by
    rw [hW_neg_eq]
    refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet c (Or.inr ?_)
    rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
    exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc]))
  have hWv_ae : (fun x ↦ W x * airyEval v x ^ 2) =ᵐ[airyMeasure]
      fun x ↦ -c * airyEval v x ^ 2 := by
    filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
    by_cases hx1 : x ≤ 1
    · dsimp only [W]
      rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx, hx1⟩)]
    · have hx_gt : 1 ≤ x := (not_le.mp hx1).le
      dsimp only [W]
      rw [Set.indicator_of_notMem (fun (hmem : x ∈ Ioc (0 : ℝ) 1) ↦ hx1 hmem.2), zero_mul]
      have h0 : airyEval v x = 0 := by
        rw [hv_eval x hx.le, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ x), min_eq_right hx_gt]
        norm_num
      rw [h0, zero_pow two_ne_zero, mul_zero]
  have hWv : Integrable (fun x ↦ W x * airyEval v x ^ 2) airyMeasure :=
    ((integrable_airyEval_sq v).const_mul (-c)).congr hWv_ae.symm
  have hWv_int : ∫ x, W x * airyEval v x ^ 2 ∂airyMeasure = -c * ‖airyFormInclusion v‖ ^ 2 := by
    rw [integral_congr_ae hWv_ae, integral_const_mul, integral_airyEval_sq v]
  have hsub : (1 : ℝ) * ‖airyDeriv v‖ ^ 2 + ∫ x, W x * airyEval v x ^ 2 ∂airyMeasure ≤
      -(1 : ℝ) * ‖airyFormInclusion v‖ ^ 2 := by
    rw [hWv_int, one_mul]
    dsimp only [c]
    linarith
  have hconc := keller_ground_state_potential_bound hW_neg zero_lt_one zero_lt_one
    hv_ne hWv hsub
  exact ⟨c, 1, 1, W, v, by norm_num, zero_lt_one, zero_lt_one, hv_ne, hv_supp, rfl,
    hW_neg, hWv, hsub, hconc⟩

end ProbabilityTheory
