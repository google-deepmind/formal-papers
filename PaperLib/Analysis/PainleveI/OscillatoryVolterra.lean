module

public import PaperLib.Analysis.PainleveI.FormalTruncation
public import PaperLib.Analysis.PainleveI.RealAnalyticity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Negative-Branch Oscillatory Volterra Contraction and Liouville Uniqueness

This module constructs smooth real Painlevé I solutions realizing the negative (*tritronquée*)
formal asymptotic series branch $Y^-(x) \sim -\sqrt{x / 6}$ as $x \to +\infty$ and establishes
their eventual uniqueness:

1. **Order-$M$ oscillatory Volterra contraction (`ODE.exists_isPainleveIOn_negBranch_order`)**: for
   every truncation order $M \ge 1$, the one-sided oscillatory Volterra integral operator
   $$(\mathcal{V} g)(s) = \cos s \int_s^\infty (\sin t)\, g(t)\,dt
     - \sin s \int_s^\infty (\cos t)\, g(t)\,dt$$
   is a strict Banach contraction in the weighted norm $w(s) = s^{-(2M + 1/2)} u(s)$ on a right
   half-line $[S_M, \infty)$, yielding a classical Painlevé I solution $y_{-, M}$ on
   $(x_M, \infty)$ with $y_{-, M}(x) - Y_M^-(x) = O(x^{-(10M + 3)/4})$ and vanishing Liouville
   phase-space velocity.
2. **Liouville-energy uniqueness (`ODE.eventuallyEq_of_painleveINeg_decay`)**: any two classical
   Painlevé I solutions $y_1, y_2$ satisfying $y_i(x) + \sqrt{x / 6} = O(x^{-2})$ and
   $x^{-1/8}(y_1'(x) - y_2'(x)) \to 0$ as $x \to +\infty$ have a nondecreasing weighted Liouville
   energy $\Phi(x) = (u(x)^2 + v(x)^2) \exp(-\frac{4}{5} L x^{-5/4})$ tending to $0$ at $+\infty$,
   forcing $y_1 =ᶠ[\mathrm{atTop}] y_2$.

## Main declarations

- `ODE.exists_isPainleveIOn_negBranch_order`: order-$M$ negative-branch Volterra existence with
  $O(x^{-(10M + 3)/4})$ remainder and Liouville derivative decay.
- `ODE.eventuallyEq_of_painleveINeg_decay`: Liouville-energy uniqueness along `atTop` on the
  negative branch.
-/

public section

namespace ODE

open Asymptotics Filter MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction

/-! ### 1. Improper Tail Integrals and Oscillatory Volterra Operator -/

section OscillatoryOperator

private lemma continuous_clamp_Ici {S : ℝ} {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Ici S)) :
    Continuous fun t : ℝ ↦ h (max t S) :=
  hcont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t S

private lemma integrableOn_Ioi_of_rpow_le {S p C : ℝ} (hS : 0 < S) (hp : 1 < p)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Ici S))
    (hbound : ∀ t ≥ S, |h t| ≤ C * t ^ (-p)) {s : ℝ} (hs : S ≤ s) :
    IntegrableOn h (Set.Ioi s) := by
  have hs_pos : 0 < s := hS.trans_le hs
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (-p)) (Set.Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hs_pos).const_mul C
  have hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi s)) :=
    (continuous_clamp_Ici hcont).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp; rw [max_eq_left (hs.trans ht.le)])
  exact Integrable.mono' hdom hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hbound t (hs.trans ht.le))

private lemma abs_setIntegral_Ioi_le_of_rpow_le {S p C : ℝ} (hS : 0 < S) (hp : 1 < p)
    {h : ℝ → ℝ} (hbound : ∀ t ≥ S, |h t| ≤ C * t ^ (-p)) {s : ℝ} (hs : S ≤ s) :
    |∫ t in Set.Ioi s, h t| ≤ C / (p - 1) * s ^ (1 - p) := by
  have hs_pos : 0 < s := hS.trans_le hs
  have hp1_pos : 0 < p - 1 := by linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (-p)) (Set.Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hs_pos).const_mul C
  have hle := norm_integral_le_of_norm_le (f := h) hdom
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hbound t (hs.trans ht.le))
  rw [Real.norm_eq_abs, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -p < -1) hs_pos] at hle
  refine hle.trans_eq ?_
  rw [show -p + 1 = 1 - p by ring]
  have hp_ne : 1 - p ≠ 0 := by linarith
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  field_simp; ring

private lemma setIntegral_Ioi_eq_sub_interval {S : ℝ} {h : ℝ → ℝ}
    (hint : IntegrableOn h (Set.Ioi S)) {s : ℝ} (hs : S ≤ s) :
    (∫ t in Set.Ioi s, h t) =
      (∫ t in Set.Ioi S, h t) - ∫ t in S..s, h (max t S) := by
  have hunion : Set.Ioi S = Set.Ioc S s ∪ Set.Ioi s := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ht ↦ le_or_gt t s |>.imp (fun hts ↦ ⟨ht, hts⟩) id,
      fun ht ↦ ht.elim (fun h1 ↦ h1.1) (fun h2 ↦ hs.trans_lt h2)⟩
  have hdisj : Disjoint (Set.Ioc S s) (Set.Ioi s) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Set.mem_Ioc, Set.mem_Ioi] at ht1 ht2; linarith
  have hint1 : IntegrableOn h (Set.Ioc S s) := hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn h (Set.Ioi s) := hint.mono_set (Set.Ioi_subset_Ioi hs)
  have hsplit : (∫ t in Set.Ioi S, h t) =
      (∫ t in Set.Ioc S s, h t) + ∫ t in Set.Ioi s, h t := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi hint1 hint2
  have hint_eq : (∫ t in S..s, h (max t S)) = ∫ t in Set.Ioc S s, h t := by
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [max_eq_left ht.1.le]
  linarith

private lemma continuousOn_setIntegral_Ioi {S : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Ici S)) (hint : IntegrableOn h (Set.Ioi S)) :
    ContinuousOn (fun s ↦ ∫ t in Set.Ioi s, h t) (Set.Ici S) := by
  have h_ext : Continuous fun t : ℝ ↦ h (max t S) := continuous_clamp_Ici hcont
  have hprim : Continuous fun s : ℝ ↦ (∫ t in Set.Ioi S, h t) - ∫ t in S..s, h (max t S) :=
    continuous_const.sub <| continuous_iff_continuousAt.mpr fun s ↦
      (h_ext.integral_hasStrictDerivAt S s).hasDerivAt.continuousAt
  exact hprim.continuousOn.congr fun s hs ↦ setIntegral_Ioi_eq_sub_interval hint hs

private lemma hasDerivAt_setIntegral_Ioi {S : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Ici S)) (hint : IntegrableOn h (Set.Ioi S))
    {s : ℝ} (hs : S < s) :
    HasDerivAt (fun u ↦ ∫ t in Set.Ioi u, h t) (-h s) s := by
  have h_ext : Continuous fun t : ℝ ↦ h (max t S) := continuous_clamp_Ici hcont
  have heq : (fun u ↦ ∫ t in Set.Ioi u, h t) =ᶠ[𝓝 s]
      fun u ↦ (∫ t in Set.Ioi S, h t) - ∫ t in S..u, h (max t S) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact setIntegral_Ioi_eq_sub_interval hint hu.le
  have hd := ((hasDerivAt_const s (∫ t in Set.Ioi S, h t)).sub
    (h_ext.integral_hasStrictDerivAt S s).hasDerivAt).congr_of_eventuallyEq heq
  exact hd.congr_deriv (by rw [zero_sub, max_eq_left hs.le])

private lemma contDiffOn_two_of_deriv_deriv_eq {S : ℝ} {w w'' : ℝ → ℝ}
    (hw_d : ∀ s > S, DifferentiableAt ℝ w s)
    (hw'_d : ∀ s > S, DifferentiableAt ℝ (deriv w) s)
    (hw''_eq : ∀ s > S, deriv (deriv w) s = w'' s)
    (hw''_cont : ContinuousOn w'' (Set.Ioi S)) :
    ContDiffOn ℝ 2 w (Set.Ioi S) := by
  have hc0 : ContDiffOn ℝ 0 (deriv (deriv w)) (Set.Ioi S) :=
    contDiffOn_zero.mpr (hw''_cont.congr fun s hs ↦ hw''_eq s hs)
  have hc1 : ContDiffOn ℝ 1 (deriv w) (Set.Ioi S) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun s hs ↦ (hw'_d s hs).differentiableWithinAt,
      fun h ↦ by simp at h, hc0⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun s hs ↦ (hw_d s hs).differentiableWithinAt,
    fun h ↦ by simp at h, hc1⟩

private noncomputable def oscillatoryVolterra (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.cos s * (∫ t in Set.Ioi s, Real.sin t * g t) -
    Real.sin s * (∫ t in Set.Ioi s, Real.cos t * g t)

private lemma oscillatoryVolterra_props {S β K : ℝ} (hS : 0 < S) (hβ : 3 ≤ β)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici S))
    (hg_bound : ∀ t ≥ S, |g t| ≤ K * t ^ (-β)) :
    ContinuousOn (oscillatoryVolterra g) (Set.Ici S) ∧
    (∀ s ≥ S, |oscillatoryVolterra g s| ≤ K * s ^ (1 - β)) ∧
    (∀ s > S, |deriv (oscillatoryVolterra g) s| ≤ K * s ^ (1 - β)) ∧
    ContDiffOn ℝ 2 (oscillatoryVolterra g) (Set.Ioi S) ∧
    (∀ s > S, deriv (deriv (oscillatoryVolterra g)) s = -oscillatoryVolterra g s + g s) := by
  have hβ1 : 1 < β := by linarith
  have hK_nonneg : 0 ≤ K := by
    have h := hg_bound S le_rfl
    have hpos : 0 < S ^ (-β) := Real.rpow_pos_of_pos hS _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hpos
  have hsin_cont : ContinuousOn (fun t ↦ Real.sin t * g t) (Set.Ici S) :=
    Real.continuous_sin.continuousOn.mul hg_cont
  have hcos_cont : ContinuousOn (fun t ↦ Real.cos t * g t) (Set.Ici S) :=
    Real.continuous_cos.continuousOn.mul hg_cont
  have hsin_bound : ∀ t ≥ S, |Real.sin t * g t| ≤ K * t ^ (-β) := fun t ht ↦ by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one t) (hg_bound t ht) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hcos_bound : ∀ t ≥ S, |Real.cos t * g t| ≤ K * t ^ (-β) := fun t ht ↦ by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one t) (hg_bound t ht) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hint_sin : IntegrableOn (fun t ↦ Real.sin t * g t) (Set.Ioi S) :=
    integrableOn_Ioi_of_rpow_le hS hβ1 hsin_cont hsin_bound le_rfl
  have hint_cos : IntegrableOn (fun t ↦ Real.cos t * g t) (Set.Ioi S) :=
    integrableOn_Ioi_of_rpow_le hS hβ1 hcos_cont hcos_bound le_rfl
  have hIsin_cont : ContinuousOn (fun s ↦ ∫ t in Set.Ioi s, Real.sin t * g t) (Set.Ici S) :=
    continuousOn_setIntegral_Ioi hsin_cont hint_sin
  have hIcos_cont : ContinuousOn (fun s ↦ ∫ t in Set.Ioi s, Real.cos t * g t) (Set.Ici S) :=
    continuousOn_setIntegral_Ioi hcos_cont hint_cos
  have hV_cont : ContinuousOn (oscillatoryVolterra g) (Set.Ici S) :=
    (Real.continuous_cos.continuousOn.mul hIsin_cont).sub
      (Real.continuous_sin.continuousOn.mul hIcos_cont)
  have h2_div : 2 * (K / (β - 1)) ≤ K := by
    rw [show 2 * (K / (β - 1)) = 2 * K / (β - 1) by ring, div_le_iff₀ (by linarith)]
    nlinarith
  have hI_bounds : ∀ s ≥ S,
      |∫ t in Set.Ioi s, Real.sin t * g t| ≤ K / (β - 1) * s ^ (1 - β) ∧
      |∫ t in Set.Ioi s, Real.cos t * g t| ≤ K / (β - 1) * s ^ (1 - β) := fun s hs ↦
    ⟨abs_setIntegral_Ioi_le_of_rpow_le hS hβ1 hsin_bound hs,
      abs_setIntegral_Ioi_le_of_rpow_le hS hβ1 hcos_bound hs⟩
  have hV_bound : ∀ s ≥ S, |oscillatoryVolterra g s| ≤ K * s ^ (1 - β) := by
    intro s hs
    have hs_pos : 0 < s := hS.trans_le hs
    obtain ⟨hb1, hb2⟩ := hI_bounds s hs
    dsimp [oscillatoryVolterra]
    calc |Real.cos s * (∫ t in Set.Ioi s, Real.sin t * g t) -
            Real.sin s * (∫ t in Set.Ioi s, Real.cos t * g t)|
      _ ≤ |Real.cos s| * |∫ t in Set.Ioi s, Real.sin t * g t| +
            |Real.sin s| * |∫ t in Set.Ioi s, Real.cos t * g t| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
      _ ≤ 1 * (K / (β - 1) * s ^ (1 - β)) + 1 * (K / (β - 1) * s ^ (1 - β)) :=
        add_le_add
          (mul_le_mul (Real.abs_cos_le_one s) hb1 (abs_nonneg _) zero_le_one)
          (mul_le_mul (Real.abs_sin_le_one s) hb2 (abs_nonneg _) zero_le_one)
      _ = 2 * (K / (β - 1)) * s ^ (1 - β) := by ring
      _ ≤ K * s ^ (1 - β) := mul_le_mul_of_nonneg_right h2_div (Real.rpow_nonneg hs_pos.le _)
  have hd1 : ∀ s > S, HasDerivAt (oscillatoryVolterra g)
      (-Real.sin s * (∫ t in Set.Ioi s, Real.sin t * g t) -
        Real.cos s * (∫ t in Set.Ioi s, Real.cos t * g t)) s := by
    intro s hs
    have hi1 := hasDerivAt_setIntegral_Ioi hsin_cont hint_sin hs
    have hi2 := hasDerivAt_setIntegral_Ioi hcos_cont hint_cos hs
    refine (((Real.hasDerivAt_cos s).mul hi1).sub ((Real.hasDerivAt_sin s).mul hi2)).congr_deriv ?_
    ring
  have hdV_bound : ∀ s > S, |deriv (oscillatoryVolterra g) s| ≤ K * s ^ (1 - β) := by
    intro s hs
    have hs_pos : 0 < s := hS.trans hs
    obtain ⟨hb1, hb2⟩ := hI_bounds s hs.le
    rw [(hd1 s hs).deriv]
    calc |-Real.sin s * (∫ t in Set.Ioi s, Real.sin t * g t) -
            Real.cos s * (∫ t in Set.Ioi s, Real.cos t * g t)|
      _ ≤ |Real.sin s| * |∫ t in Set.Ioi s, Real.sin t * g t| +
            |Real.cos s| * |∫ t in Set.Ioi s, Real.cos t * g t| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_neg, abs_mul]
      _ ≤ 1 * (K / (β - 1) * s ^ (1 - β)) + 1 * (K / (β - 1) * s ^ (1 - β)) :=
        add_le_add
          (mul_le_mul (Real.abs_sin_le_one s) hb1 (abs_nonneg _) zero_le_one)
          (mul_le_mul (Real.abs_cos_le_one s) hb2 (abs_nonneg _) zero_le_one)
      _ = 2 * (K / (β - 1)) * s ^ (1 - β) := by ring
      _ ≤ K * s ^ (1 - β) := mul_le_mul_of_nonneg_right h2_div (Real.rpow_nonneg hs_pos.le _)
  have hd2 : ∀ s > S, HasDerivAt (deriv (oscillatoryVolterra g))
      (-oscillatoryVolterra g s + g s) s := by
    intro s hs
    have heq_d : deriv (oscillatoryVolterra g) =ᶠ[𝓝 s] fun u ↦
        -Real.sin u * (∫ t in Set.Ioi u, Real.sin t * g t) -
          Real.cos u * (∫ t in Set.Ioi u, Real.cos t * g t) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact (hd1 u hu).deriv
    have hi1 := hasDerivAt_setIntegral_Ioi hsin_cont hint_sin hs
    have hi2 := hasDerivAt_setIntegral_Ioi hcos_cont hint_cos hs
    have hd_raw := (((Real.hasDerivAt_sin s).neg.mul hi1).sub
      ((Real.hasDerivAt_cos s).mul hi2)).congr_of_eventuallyEq heq_d
    refine hd_raw.congr_deriv ?_
    dsimp [oscillatoryVolterra]
    linear_combination g s * Real.sin_sq_add_cos_sq s
  have hV_c2 : ContDiffOn ℝ 2 (oscillatoryVolterra g) (Set.Ioi S) :=
    contDiffOn_two_of_deriv_deriv_eq
      (fun s hs ↦ (hd1 s hs).differentiableAt)
      (fun s hs ↦ (hd2 s hs).differentiableAt)
      (fun s hs ↦ (hd2 s hs).deriv)
      ((hV_cont.mono Set.Ioi_subset_Ici_self).neg.add (hg_cont.mono Set.Ioi_subset_Ici_self))
  exact ⟨hV_cont, hV_bound, hdV_bound, hV_c2, fun s hs ↦ (hd2 s hs).deriv⟩

end OscillatoryOperator

/-! ### 2. Order-$M$ Negative-Branch Volterra Contraction -/

section NegativeContraction

private lemma tendsto_formalSum_deriv_correction (M : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) *
      (deriv (painleveIFormalSum (-1) M) x + (2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun k ↦
    -(2 / Real.sqrt 6) * ((-1 : ℝ) ^ (k + 1) * (painleveIAlpha k : ℝ) *
      (25 / (8 * Real.sqrt 6)) ^ k)
  let term_d : ℕ → ℝ → ℝ := fun k x ↦
    c k * (-((5 * (k : ℝ) - 1) / 2)) * x ^ (-((20 * (k : ℝ) + 5) / 8))
  have hlim_sum : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 M, term_d k x) atTop (𝓝 0) := by
    have hind : ∀ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k) →
        Tendsto (fun x : ℝ ↦ ∑ k ∈ s, term_d k x) atTop (𝓝 0) := by
      intro s
      refine Finset.induction_on s (fun _ ↦ by simp) fun k s hks ih hs ↦ ?_
      simp_rw [Finset.sum_insert hks]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs k (Finset.mem_insert_self k s)
      have hp_pos : 0 < (20 * (k : ℝ) + 5) / 8 := by linarith
      have hk_lim : Tendsto (term_d k) atTop (𝓝 0) := by
        simpa only [term_d, mul_zero] using
          tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hp_pos)
      simpa only [add_zero] using
        hk_lim.add (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
    exact hind (Finset.Icc 1 M) fun k hk ↦ (Finset.mem_Icc.mp hk).1
  refine hlim_sum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hd_each : ∀ k : ℕ, HasDerivAt (painleveIBranchTerm (-1) k)
      (c k * (-((5 * (k : ℝ) - 1) / 2)) * x ^ (-((5 * (k : ℝ) + 1) / 2))) x := by
    intro k
    have hfun : painleveIBranchTerm (-1) k = fun z ↦ c k * z ^ (-((5 * (k : ℝ) - 1) / 2)) := by
      ext z; rw [painleveIBranchTerm_def]; dsimp [c]; ring
    rw [hfun]
    refine ((Real.hasDerivAt_rpow_const (p := -((5 * (k : ℝ) - 1) / 2))
      (Or.inl hx.ne')).const_mul (c k)).congr_deriv ?_
    rw [show -((5 * (k : ℝ) - 1) / 2) - 1 = -((5 * (k : ℝ) + 1) / 2) by ring]
    ring
  have hd_sum : deriv (painleveIFormalSum (-1) M) x =
      ∑ k ∈ Finset.range (M + 1),
        c k * (-((5 * (k : ℝ) - 1) / 2)) * x ^ (-((5 * (k : ℝ) + 1) / 2)) := by
    rw [funext (painleveIFormalSum_def (-1) M)]
    exact (HasDerivAt.fun_sum fun k _ ↦ hd_each k).deriv
  have hd0 : c 0 * (-((5 * ((0 : ℕ) : ℝ) - 1) / 2)) *
      x ^ (-((5 * ((0 : ℕ) : ℝ) + 1) / 2)) = -(2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ)) := by
    have h0_eq : painleveIBranchTerm (-1) 0 =ᶠ[𝓝 x]
        fun z ↦ -(Real.sqrt 6)⁻¹ * z ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      rw [painleveIBranchTerm_zero (-1) hz, Real.sqrt_div hz.le, Real.sqrt_eq_rpow]
      ring
    have hd0_alt : HasDerivAt (painleveIBranchTerm (-1) 0)
        (-(2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ))) x := by
      refine (((Real.hasDerivAt_rpow_const (x := x) (p := (1 / 2 : ℝ))
        (Or.inl hx.ne')).const_mul (-(Real.sqrt 6)⁻¹)).congr_of_eventuallyEq
          h0_eq).congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      ring
    exact (hd_each 0).unique hd0_alt
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hd_sum, hsplit, Finset.sum_insert (by simp), hd0]
  have hcancel : (-(2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ)) +
        ∑ k ∈ Finset.Icc 1 M,
          c k * (-((5 * (k : ℝ) - 1) / 2)) * x ^ (-((5 * (k : ℝ) + 1) / 2))) +
      (2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 M,
        c k * (-((5 * (k : ℝ) - 1) / 2)) * x ^ (-((5 * (k : ℝ) + 1) / 2)) := by ring
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [term_d]
  have hexp : x ^ (-(1 / 8 : ℝ)) * x ^ (-((5 * (k : ℝ) + 1) / 2)) =
      x ^ (-((20 * (k : ℝ) + 5) / 8)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  calc c k * (-((5 * (k : ℝ) - 1) / 2)) * x ^ (-((20 * (k : ℝ) + 5) / 8))
    _ = c k * (-((5 * (k : ℝ) - 1) / 2)) *
          (x ^ (-(1 / 8 : ℝ)) * x ^ (-((5 * (k : ℝ) + 1) / 2))) := by rw [hexp]
    _ = x ^ (-(1 / 8 : ℝ)) *
          (c k * (-((5 * (k : ℝ) - 1) / 2)) * x ^ (-((5 * (k : ℝ) + 1) / 2))) := by ring

/-- **Negative-branch oscillatory Volterra contraction:** for every truncation order $M \ge 1$,
there exist $x_0 > 0$ and a classical Painlevé I solution $y$ on $(x_0, \infty)$ satisfying
$y(x) - Y_M^-(x) = O(x^{-(10M + 3)/4})$, $y(x) + \sqrt{x / 6} = O(x^{-2})$, and vanishing
Liouville derivative residual $x^{-1/8}(y'(x) + (2\sqrt{6})^{-1} x^{-1/2}) \to 0$ as
$x \to +\infty$. -/
theorem exists_isPainleveIOn_negBranch_order (M : ℕ) (hM : 1 ≤ M) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Set.Ioi x₀) ∧
        IsBigO atTop (fun x : ℝ ↦ y x - painleveIFormalSum (-1) M x)
          (fun x : ℝ ↦ x ^ (-((10 * (M : ℝ) + 3) / 4))) ∧
        IsBigO atTop (fun x : ℝ ↦ y x + Real.sqrt (x / 6))
          (fun x : ℝ ↦ x ^ (-2 : ℝ)) ∧
        Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) *
          (deriv y x + (2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨C_q, C_β, C_f, hCq_pos, hCβ_pos, hCf_pos, hcoeff⟩ :=
    exists_boutrouxCoeff_bounds (by norm_num : (-1 : ℝ) ^ 2 = 1) M
  obtain ⟨hq_cont, hβ_cont, hf_cont⟩ := continuousOn_boutrouxCoeffs (-1) M
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let α : ℝ := 2 * (M : ℝ) + 1 / 2
  let β : ℝ := 2 * (M : ℝ) + 3 / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hβ_ge3 : 3 ≤ β := by dsimp [β]; linarith
  have h1_sub_β : 1 - β = -α := by dsimp [α, β]; ring
  let R₀ : ℝ := C_f
  have hR₀_pos : 0 < R₀ := hCf_pos
  let S : ℝ := max (max 1 (boutrouxVar 1)) (max (6 * C_q) (24 * R₀ * C_β))
  have hS_ge1 : 1 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hS_var1 : boutrouxVar 1 ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hS_Cq : 6 * C_q ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS_Cβ : 24 * R₀ * C_β ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hsub_pos : Set.Ici S ⊆ Set.Ioi 0 := fun t ht ↦ hS_pos.trans_le ht
  let g_of : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun u t ↦
    boutrouxLinCoeff (-1) M t * (t ^ (-α) * u t) +
      boutrouxQuadCoeff t * (t ^ (-α) * u t) ^ 2 +
      boutrouxForcing (-1) M t
  have hg_cont : ∀ u : ℝ →ᵇ ℝ, ContinuousOn (g_of u) (Set.Ici S) := fun u ↦ by
    have hrp : ContinuousOn (fun t : ℝ ↦ t ^ (-α) * u t) (Set.Ici S) :=
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hS_pos.trans_le ht).ne').mul
        u.continuous.continuousOn
    exact (((hq_cont.mono hsub_pos).mul hrp).add
      ((hβ_cont.mono hsub_pos).mul (hrp.pow 2))).add (hf_cont.mono hsub_pos)
  have hg_bound : ∀ u : ℝ →ᵇ ℝ, ∀ t ≥ S,
      |g_of u t| ≤ (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f) * t ^ (-β) := by
    intro u t ht
    have ht_ge1 : 1 ≤ t := hS_ge1.trans ht
    have ht_pos : 0 < t := hS_pos.trans_le ht
    have ht_max : max 1 (boutrouxVar 1) ≤ t := (max_le hS_ge1 hS_var1).trans ht
    obtain ⟨hq_le, hβ_le, hf_le⟩ := hcoeff t ht_max
    have hf_le' : |boutrouxForcing (-1) M t| ≤ C_f * t ^ (-β) := hf_le
    have hu_le : |u t| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm t
    have ht_inv : t ^ (-1 : ℝ) ≤ S⁻¹ := by
      rw [← Real.rpow_neg_one S]
      exact Real.rpow_le_rpow_of_nonpos hS_pos ht (by norm_num)
    have ht_q : |boutrouxLinCoeff (-1) M t * (t ^ (-α) * u t)| ≤
        C_q / S * ‖u‖ * t ^ (-β) := by
      have hp_lin : t ^ (-2 : ℝ) * t ^ (-α) ≤ S⁻¹ * t ^ (-β) := by
        rw [← Real.rpow_add ht_pos, show (-2 : ℝ) + -α = (-1 : ℝ) + -β by dsimp [α, β]; ring,
          Real.rpow_add ht_pos]
        exact mul_le_mul_of_nonneg_right ht_inv (Real.rpow_nonneg ht_pos.le _)
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      calc |boutrouxLinCoeff (-1) M t| * (t ^ (-α) * |u t|)
        _ ≤ (C_q * t ^ (-2 : ℝ)) * (t ^ (-α) * ‖u‖) :=
          mul_le_mul hq_le (mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg ht_pos.le _))
            (by positivity) (by positivity)
        _ = C_q * (t ^ (-2 : ℝ) * t ^ (-α)) * ‖u‖ := by ring
        _ ≤ C_q * (S⁻¹ * t ^ (-β)) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_lin hCq_pos.le) (norm_nonneg u)
        _ = C_q / S * ‖u‖ * t ^ (-β) := by ring
    have ht_quad : |boutrouxQuadCoeff t * (t ^ (-α) * u t) ^ 2| ≤
        C_β / S * ‖u‖ ^ 2 * t ^ (-β) := by
      have hp_quad : t ^ (-(1 / 2 : ℝ)) * (t ^ (-α)) ^ 2 ≤ S⁻¹ * t ^ (-β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos,
          show -(1 / 2 : ℝ) + -α * ((2 : ℕ) : ℝ) = -2 * (M : ℝ) + -β by
            dsimp [α, β]; ring,
          Real.rpow_add ht_pos]
        have h2M_le : t ^ (-2 * (M : ℝ)) ≤ S⁻¹ :=
          (Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)).trans ht_inv
        exact mul_le_mul_of_nonneg_right h2M_le (Real.rpow_nonneg ht_pos.le _)
      rw [mul_pow, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.rpow_pos_of_pos ht_pos _) 2),
        abs_pow]
      calc |boutrouxQuadCoeff t| * ((t ^ (-α)) ^ 2 * |u t| ^ 2)
        _ ≤ (C_β * t ^ (-(1 / 2 : ℝ))) * ((t ^ (-α)) ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul hβ_le
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_le 2) (by positivity))
            (by positivity) (by positivity)
        _ = C_β * (t ^ (-(1 / 2 : ℝ)) * (t ^ (-α)) ^ 2) * ‖u‖ ^ 2 := by ring
        _ ≤ C_β * (S⁻¹ * t ^ (-β)) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_quad hCβ_pos.le) (sq_nonneg _)
        _ = C_β / S * ‖u‖ ^ 2 * t ^ (-β) := by ring
    calc |g_of u t|
      _ ≤ |boutrouxLinCoeff (-1) M t * (t ^ (-α) * u t)| +
            (|boutrouxQuadCoeff t * (t ^ (-α) * u t) ^ 2| +
              |boutrouxForcing (-1) M t|) := by
        dsimp [g_of]; rw [add_assoc]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ C_q / S * ‖u‖ * t ^ (-β) +
            (C_β / S * ‖u‖ ^ 2 * t ^ (-β) + C_f * t ^ (-β)) :=
        add_le_add ht_q (add_le_add ht_quad hf_le')
      _ = (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f) * t ^ (-β) := by ring
  let F_raw : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun u s ↦
    (max s S) ^ α * oscillatoryVolterra (g_of u) (max s S)
  have hF_props : ∀ u : ℝ →ᵇ ℝ, Continuous (F_raw u) ∧
      ∀ s : ℝ, ‖F_raw u s‖ ≤ C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f := by
    intro u
    let K_u := C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f
    obtain ⟨hV_c, hV_b, _, _, _⟩ :=
      oscillatoryVolterra_props hS_pos hβ_ge3 (hg_cont u) (hg_bound u)
    have hcont : Continuous (F_raw u) := by
      dsimp [F_raw]
      exact (Continuous.rpow_const (continuous_id.max continuous_const)
        fun s ↦ Or.inl (lt_of_lt_of_le hS_pos (le_max_right s S)).ne').mul
        (continuous_clamp_Ici hV_c)
    refine ⟨hcont, fun s ↦ ?_⟩
    rw [Real.norm_eq_abs]
    dsimp [F_raw]
    set m := max s S
    have hm_ge : S ≤ m := le_max_right s S
    have hm_pos : 0 < m := hS_pos.trans_le hm_ge
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
    have hm_b := hV_b m hm_ge
    rw [h1_sub_β] at hm_b
    calc m ^ α * |oscillatoryVolterra (g_of u) m|
      _ ≤ m ^ α * (K_u * m ^ (-α)) :=
        mul_le_mul_of_nonneg_left hm_b (Real.rpow_nonneg hm_pos.le _)
      _ = K_u * (m ^ α * m ^ (-α)) := by ring
      _ = K_u := by rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  let T : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun u ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (F_raw u) (hF_props u).1
      (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f) (hF_props u).2
  let B := Metric.closedBall (0 : ℝ →ᵇ ℝ) (2 * R₀)
  have h1_small : C_q / S ≤ 1 / 6 := by
    rw [div_le_iff₀ hS_pos]; linarith
  have h2_small : 4 * R₀ * C_β / S ≤ 1 / 6 := by
    rw [div_le_iff₀ hS_pos]; linarith
  have hmaps : Set.MapsTo T B B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hnorm_T : ‖T u‖ ≤ C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hF_props u).1
        (by positivity) (hF_props u).2
    have hq_part : C_q / S * ‖u‖ ≤ 1 / 6 * (2 * R₀) :=
      mul_le_mul h1_small hu (norm_nonneg u) (by norm_num)
    have hquad_part : C_β / S * ‖u‖ ^ 2 ≤ 1 / 6 * (2 * R₀) := by
      have hu_sq : ‖u‖ ^ 2 ≤ 4 * R₀ ^ 2 := by nlinarith [norm_nonneg u]
      calc C_β / S * ‖u‖ ^ 2
        _ ≤ C_β / S * (4 * R₀ ^ 2) := mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = (4 * R₀ * C_β / S) * R₀ := by ring
        _ ≤ 1 / 6 * R₀ := mul_le_mul_of_nonneg_right h2_small hR₀_pos.le
        _ ≤ 1 / 6 * (2 * R₀) := by linarith
    calc ‖T u‖
      _ ≤ C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + R₀ := hnorm_T
      _ ≤ 2 * R₀ := by linarith
  have hV_sub : ∀ u₁ u₂ : ℝ →ᵇ ℝ, ∀ s ≥ S,
      oscillatoryVolterra (g_of u₁) s - oscillatoryVolterra (g_of u₂) s =
        oscillatoryVolterra (fun t ↦ g_of u₁ t - g_of u₂ t) s := by
    intro u₁ u₂ s hs
    have htrig_int : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ t, |trig t| ≤ 1) →
        ∀ u : ℝ →ᵇ ℝ, IntegrableOn (fun t ↦ trig t * g_of u t) (Set.Ioi s) := by
      intro trig htc htb u
      refine integrableOn_Ioi_of_rpow_le (C := C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f)
        hS_pos (by linarith : 1 < β) (htc.continuousOn.mul (hg_cont u)) (fun t ht ↦ ?_) hs
      rw [Pi.mul_apply, abs_mul]
      exact (mul_le_mul (htb t) (hg_bound u t ht) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsub_sin : (∫ t in Set.Ioi s, Real.sin t * g_of u₁ t) -
          (∫ t in Set.Ioi s, Real.sin t * g_of u₂ t) =
        ∫ t in Set.Ioi s, Real.sin t * (g_of u₁ t - g_of u₂ t) := by
      rw [← integral_sub (htrig_int Real.sin Real.continuous_sin Real.abs_sin_le_one u₁)
        (htrig_int Real.sin Real.continuous_sin Real.abs_sin_le_one u₂)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hsub_cos : (∫ t in Set.Ioi s, Real.cos t * g_of u₁ t) -
          (∫ t in Set.Ioi s, Real.cos t * g_of u₂ t) =
        ∫ t in Set.Ioi s, Real.cos t * (g_of u₁ t - g_of u₂ t) := by
      rw [← integral_sub (htrig_int Real.cos Real.continuous_cos Real.abs_cos_le_one u₁)
        (htrig_int Real.cos Real.continuous_cos Real.abs_cos_le_one u₂)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    dsimp [oscillatoryVolterra]
    linear_combination Real.cos s * hsub_sin - Real.sin s * hsub_cos
  have hcontract : ContractingWith (1 / 3 : ℝ≥0) (hmaps.restrict T B B) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    push_cast
    change dist (T x.val) (T y.val) ≤ (1 / 3 : ℝ) * dist x.val y.val
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro s
    have hxB : ‖x.val‖ ≤ 2 * R₀ := by
      have hx2 : x.val ∈ B := x.property
      rwa [Metric.mem_closedBall, dist_zero_right] at hx2
    have hyB : ‖y.val‖ ≤ 2 * R₀ := by
      have hy2 : y.val ∈ B := y.property
      rwa [Metric.mem_closedBall, dist_zero_right] at hy2
    let d := dist x.val y.val
    have hd_nonneg : 0 ≤ d := dist_nonneg
    let K_diff := (C_q / S + 4 * R₀ * C_β / S) * d
    have hg_diff_bound : ∀ t ≥ S, |g_of x.val t - g_of y.val t| ≤ K_diff * t ^ (-β) := by
      intro t ht
      have ht_ge1 : 1 ≤ t := hS_ge1.trans ht
      have ht_pos : 0 < t := hS_pos.trans_le ht
      have ht_max : max 1 (boutrouxVar 1) ≤ t := (max_le hS_ge1 hS_var1).trans ht
      obtain ⟨hq_le, hβ_le, _⟩ := hcoeff t ht_max
      have hxy_t : |x.val t - y.val t| ≤ d := by
        simpa [Real.dist_eq] using
          BoundedContinuousFunction.dist_coe_le_dist (f := x.val) (g := y.val) t
      have hsum_t : |x.val t + y.val t| ≤ 4 * R₀ := by
        have hx_t : |x.val t| ≤ ‖x.val‖ := by
            simpa [Real.norm_eq_abs] using x.val.norm_coe_le_norm t
        have hy_t : |y.val t| ≤ ‖y.val‖ := by
            simpa [Real.norm_eq_abs] using y.val.norm_coe_le_norm t
        linarith [abs_add_le (x.val t) (y.val t)]
      have ht_inv : t ^ (-1 : ℝ) ≤ S⁻¹ := by
        rw [← Real.rpow_neg_one S]
        exact Real.rpow_le_rpow_of_nonpos hS_pos ht (by norm_num)
      have hp_lin : t ^ (-2 : ℝ) * t ^ (-α) ≤ S⁻¹ * t ^ (-β) := by
        rw [← Real.rpow_add ht_pos, show (-2 : ℝ) + -α = (-1 : ℝ) + -β by dsimp [α, β]; ring,
          Real.rpow_add ht_pos]
        exact mul_le_mul_of_nonneg_right ht_inv (Real.rpow_nonneg ht_pos.le _)
      have hp_quad : t ^ (-(1 / 2 : ℝ)) * (t ^ (-α)) ^ 2 ≤ S⁻¹ * t ^ (-β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos,
          show -(1 / 2 : ℝ) + -α * ((2 : ℕ) : ℝ) = -2 * (M : ℝ) + -β by
            dsimp [α, β]; ring,
          Real.rpow_add ht_pos]
        have h2M_le : t ^ (-2 * (M : ℝ)) ≤ S⁻¹ :=
          (Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)).trans ht_inv
        exact mul_le_mul_of_nonneg_right h2M_le (Real.rpow_nonneg ht_pos.le _)
      have hdiff_alg : g_of x.val t - g_of y.val t =
          boutrouxLinCoeff (-1) M t * t ^ (-α) * (x.val t - y.val t) +
            boutrouxQuadCoeff t * (t ^ (-α)) ^ 2 * (x.val t + y.val t) * (x.val t - y.val t) := by
        dsimp [g_of]; ring
      rw [hdiff_alg]
      have hpart1 : |boutrouxLinCoeff (-1) M t * t ^ (-α) * (x.val t - y.val t)| ≤
          C_q / S * d * t ^ (-β) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        calc |boutrouxLinCoeff (-1) M t| * t ^ (-α) * |x.val t - y.val t|
          _ ≤ (C_q * t ^ (-2 : ℝ)) * t ^ (-α) * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right hq_le (Real.rpow_nonneg ht_pos.le _))
              hxy_t (abs_nonneg _) (by positivity)
          _ = C_q * (t ^ (-2 : ℝ) * t ^ (-α)) * d := by ring
          _ ≤ C_q * (S⁻¹ * t ^ (-β)) * d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_lin hCq_pos.le) hd_nonneg
          _ = C_q / S * d * t ^ (-β) := by ring
      have hpart2 : |boutrouxQuadCoeff t * (t ^ (-α)) ^ 2 * (x.val t +
          y.val t) * (x.val t - y.val t)| ≤
          4 * R₀ * C_β / S * d * t ^ (-β) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.rpow_pos_of_pos ht_pos _) 2)]
        calc |boutrouxQuadCoeff t| * (t ^ (-α)) ^ 2 * |x.val t + y.val t| * |x.val t - y.val t|
          _ ≤ (C_β * t ^ (-(1 / 2 : ℝ))) * (t ^ (-α)) ^ 2 * (4 * R₀) * d :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right hβ_le (by positivity))
                hsum_t (abs_nonneg _) (by positivity))
              hxy_t (abs_nonneg _) (by positivity)
          _ = 4 * R₀ * C_β * (t ^ (-(1 / 2 : ℝ)) * (t ^ (-α)) ^ 2) * d := by ring
          _ ≤ 4 * R₀ * C_β * (S⁻¹ * t ^ (-β)) * d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_quad (by positivity)) hd_nonneg
          _ = 4 * R₀ * C_β / S * d * t ^ (-β) := by ring
      exact (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp [K_diff]; ring))
    obtain ⟨_, hV_diff_b, _, _, _⟩ :=
      oscillatoryVolterra_props hS_pos hβ_ge3 ((hg_cont x.val).sub (hg_cont y.val)) hg_diff_bound
    set m := max s S
    have hm_ge : S ≤ m := le_max_right s S
    have hm_pos : 0 < m := hS_pos.trans_le hm_ge
    rw [Real.dist_eq]
    change |F_raw x.val s - F_raw y.val s| ≤ (1 / 3 : ℝ) * d
    dsimp [F_raw]
    rw [← mul_sub, hV_sub x.val y.val m hm_ge, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
    have hm_b := hV_diff_b m hm_ge
    rw [h1_sub_β] at hm_b
    calc m ^ α * |oscillatoryVolterra (fun t ↦ g_of x.val t - g_of y.val t) m|
      _ ≤ m ^ α * (K_diff * m ^ (-α)) :=
        mul_le_mul_of_nonneg_left hm_b (Real.rpow_nonneg hm_pos.le _)
      _ = (C_q / S + 4 * R₀ * C_β / S) * d * (m ^ α * m ^ (-α)) := by dsimp [K_diff]; ring
      _ = (C_q / S + 4 * R₀ * C_β / S) * d := by
        rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (1 / 6 + 1 / 6) * d := mul_le_mul_of_nonneg_right (add_le_add h1_small h2_small) hd_nonneg
      _ = (1 / 3 : ℝ) * d := by ring
  have h0_mem : (0 : ℝ →ᵇ ℝ) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  obtain ⟨u, hu_mem, hfp, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontract h0_mem (edist_ne_top _ _)
  have hu_eq : T u = u := hfp
  have hu_norm : ‖u‖ ≤ 2 * R₀ := by
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hu_mem
  let w : ℝ → ℝ := oscillatoryVolterra (g_of u)
  obtain ⟨_, _, hdw_b, hw_c2, hw_ode_g⟩ :=
    oscillatoryVolterra_props hS_pos hβ_ge3 (hg_cont u) (hg_bound u)
  have hw_eq_u : ∀ s ≥ S, w s = s ^ (-α) * u s := by
    intro s hs
    have hs_pos : 0 < s := hS_pos.trans_le hs
    have heval : F_raw u s = u s := by
      simpa [T] using congrArg (fun f : ℝ →ᵇ ℝ ↦ f s) hu_eq
    dsimp [F_raw] at heval
    rw [max_eq_left hs] at heval
    calc w s = (s ^ (-α) * s ^ α) * w s := by
          rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = s ^ (-α) * u s := by dsimp [w]; linear_combination s ^ (-α) * heval
  have hw_ode : ∀ s > S, deriv (deriv w) s = (-1) * w s + boutrouxNonlinearRHS (-1) M s (w s) := by
    intro s hs
    rw [hw_ode_g s hs, show oscillatoryVolterra (g_of u) s = w s from rfl, neg_one_mul,
      boutrouxNonlinearRHS_eq_decomp (-1) M (hS_pos.trans hs)]
    dsimp [g_of]
    rw [hw_eq_u s hs.le]
  let x₀ := boutrouxInv S
  have hx₀_pos : 0 < x₀ := boutrouxInv_pos hS_pos
  let r : ℝ → ℝ := fun x ↦ x ^ (-(1 / 8 : ℝ)) * w (boutrouxVar x)
  let y : ℝ → ℝ := fun x ↦ painleveIFormalSum (-1) M x + r x
  have hy_ode : IsPainleveIOn y (Set.Ioi x₀) := isPainleveIOn_of_boutrouxEq hS_pos hw_c2 hw_ode
  let κ_v : ℝ := 4 / 5 * boutrouxScale
  have hκv_pos : 0 < κ_v := by dsimp [κ_v]; have := boutrouxScale_pos; positivity
  have hr_bigO : IsBigO atTop (fun x : ℝ ↦ y x - painleveIFormalSum (-1) M x)
      (fun x : ℝ ↦ x ^ (-((10 * (M : ℝ) + 3) / 4))) := by
    rw [isBigO_iff]
    refine ⟨2 * R₀ * κ_v ^ (-α), ?_⟩
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀_pos.trans hx
    have hs_gt : S < boutrouxVar x := by
      have := boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
      rwa [boutrouxVar_boutrouxInv hS_pos.le] at this
    have hy_sub : y x - painleveIFormalSum (-1) M x = r x := by dsimp [y]; ring
    have hs_rpow : (boutrouxVar x) ^ (-α) = κ_v ^ (-α) * x ^ ((5 / 4 : ℝ) * -α) := by
      rw [boutrouxVar_def,
        show 4 / 5 * boutrouxScale * x ^ (5 / 4 : ℝ) = κ_v * x ^ (5 / 4 : ℝ) from rfl,
        Real.mul_rpow hκv_pos.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
    have hu_at : |u (boutrouxVar x)| ≤ 2 * R₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm (boutrouxVar x)) hu_norm
    have hpow_eq : x ^ (-(1 / 8 : ℝ)) * x ^ ((5 / 4 : ℝ) * -α) =
        x ^ (-((10 * (M : ℝ) + 3) / 4)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; dsimp [α]; ring
    rw [hy_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [r]
    rw [hw_eq_u (boutrouxVar x) hs_gt.le, hs_rpow, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos (Real.rpow_pos_of_pos hκv_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    calc x ^ (-(1 / 8 : ℝ)) * (κ_v ^ (-α) * x ^ ((5 / 4 : ℝ) * -α) * |u (boutrouxVar x)|)
      _ ≤ x ^ (-(1 / 8 : ℝ)) * (κ_v ^ (-α) * x ^ ((5 / 4 : ℝ) * -α) * (2 * R₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_at (by positivity)) (by positivity)
      _ = 2 * R₀ * κ_v ^ (-α) * x ^ (-((10 * (M : ℝ) + 3) / 4)) := by
        linear_combination 2 * R₀ * κ_v ^ (-α) * hpow_eq
  have hy_sqrt_bigO : IsBigO atTop (fun x : ℝ ↦ y x + Real.sqrt (x / 6))
      (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
    obtain ⟨D_t, _, hDt⟩ := exists_abs_painleveIFormalTail_le (-1) M
    have htail_O : IsBigO atTop (fun x : ℝ ↦ painleveIFormalSum (-1) M x + Real.sqrt (x / 6))
        (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
      refine isBigO_iff.mpr ⟨D_t, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      simpa [neg_one_mul] using hDt x hx
    have hr_O2 : IsBigO atTop (fun x : ℝ ↦ y x - painleveIFormalSum (-1) M x)
        (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
      refine hr_bigO.trans (isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    exact (htail_O.add hr_O2).congr_left fun x ↦ by ring
  have hy_deriv_lim : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) *
      (deriv y x + (2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    let K_u := C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f
    have hs_tendsto : Tendsto (fun x : ℝ ↦ (boutrouxVar x) ^ (-α)) atTop (𝓝 0) := by
      have hp : 0 < (5 / 4 : ℝ) * α := by positivity
      have hlim0 : Tendsto (fun x : ℝ ↦ κ_v ^ (-α) * x ^ (-((5 / 4 : ℝ) * α))) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hp)
      refine hlim0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [boutrouxVar_def,
        show 4 / 5 * boutrouxScale * x ^ (5 / 4 : ℝ) = κ_v * x ^ (5 / 4 : ℝ) from rfl,
        Real.mul_rpow hκv_pos.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      ring_nf
    have hw_lim : Tendsto (fun x : ℝ ↦ w (boutrouxVar x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ 2 * R₀ * (boutrouxVar x) ^ (-α)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hs_tendsto
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
      filter_upwards [eventually_gt_atTop x₀] with x hx
      have hs_gt : S < boutrouxVar x := by
        have := boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
        rwa [boutrouxVar_boutrouxInv hS_pos.le] at this
      have hs_pos : 0 < boutrouxVar x := hS_pos.trans hs_gt
      have hu_at : |u (boutrouxVar x)| ≤ 2 * R₀ :=
        le_trans (by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm (boutrouxVar x)) hu_norm
      rw [Real.norm_eq_abs, hw_eq_u (boutrouxVar x) hs_gt.le, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
      exact (mul_le_mul_of_nonneg_left hu_at (Real.rpow_nonneg hs_pos.le _)).trans_eq (mul_comm _ _)
    have hdw_lim : Tendsto (fun x : ℝ ↦ deriv w (boutrouxVar x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ K_u * (boutrouxVar x) ^ (-α)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hs_tendsto
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
      filter_upwards [eventually_gt_atTop x₀] with x hx
      have hs_gt : S < boutrouxVar x := by
        have := boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
        rwa [boutrouxVar_boutrouxInv hS_pos.le] at this
      rw [Real.norm_eq_abs]
      simpa [w, h1_sub_β] using hdw_b (boutrouxVar x) hs_gt
    have hr_deriv_lim : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) * deriv r x) atTop (𝓝 0) := by
      have hcomb : Tendsto (fun x : ℝ ↦
          -(1 / 8 : ℝ) * x ^ (-(5 / 4 : ℝ)) * w (boutrouxVar x) +
            boutrouxScale * deriv w (boutrouxVar x)) atTop (𝓝 0) := by
        have hp1 : Tendsto (fun x : ℝ ↦ -(1 / 8 : ℝ) * x ^ (-(5 / 4 : ℝ)) * w (boutrouxVar x))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using
            ((tendsto_const_nhds (x := -(1 / 8 : ℝ))).mul
              (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4))).mul hw_lim
        have hp2 : Tendsto (fun x : ℝ ↦ boutrouxScale * deriv w (boutrouxVar x)) atTop (𝓝 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul hdw_lim
        simpa only [add_zero] using hp1.add hp2
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop x₀] with x hx
      have hx_pos : 0 < x := hx₀_pos.trans hx
      have hs_gt : S < boutrouxVar x := by
        have := boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
        rwa [boutrouxVar_boutrouxInv hS_pos.le] at this
      have hdw_at : DifferentiableAt ℝ w (boutrouxVar x) :=
        (hw_c2.contDiffAt (isOpen_Ioi.mem_nhds hs_gt)).differentiableAt (by norm_num)
      have hdr : HasDerivAt r
          (-(1 / 8) * x ^ (-(9 / 8 : ℝ)) * w (boutrouxVar x) +
            boutrouxScale * x ^ (1 / 8 : ℝ) * deriv w (boutrouxVar x)) x := by
        have h1 := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 8 : ℝ)) (Or.inl hx_pos.ne')
        have h2 := hdw_at.hasDerivAt.comp x (hasDerivAt_boutrouxVar hx_pos)
        refine (h1.mul h2).congr_deriv ?_
        dsimp only [Function.comp_apply]
        have hexp : x ^ (-(1 / 8 : ℝ)) * x ^ (1 / 4 : ℝ) = x ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        rw [show -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) by norm_num]
        linear_combination boutrouxScale * deriv w (boutrouxVar x) * hexp
      rw [hdr.deriv]
      have hexp1 : x ^ (-(1 / 8 : ℝ)) * x ^ (-(9 / 8 : ℝ)) = x ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hexp2 : x ^ (-(1 / 8 : ℝ)) * x ^ (1 / 8 : ℝ) = 1 := by
        rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
      calc -(1 / 8 : ℝ) * x ^ (-(5 / 4 : ℝ)) * w (boutrouxVar x) +
              boutrouxScale * deriv w (boutrouxVar x)
        _ = -(1 / 8 : ℝ) * (x ^ (-(1 / 8 : ℝ)) * x ^ (-(9 / 8 : ℝ))) * w (boutrouxVar x) +
              boutrouxScale * (x ^ (-(1 / 8 : ℝ)) * x ^ (1 / 8 : ℝ)) *
                deriv w (boutrouxVar x) := by rw [hexp1, hexp2]; ring
        _ = x ^ (-(1 / 8 : ℝ)) * (-(1 / 8) * x ^ (-(9 / 8 : ℝ)) * w (boutrouxVar x) +
              boutrouxScale * x ^ (1 / 8 : ℝ) * deriv w (boutrouxVar x)) := by ring
    have hsum_lim : Tendsto (fun x : ℝ ↦
        x ^ (-(1 / 8 : ℝ)) *
          (deriv (painleveIFormalSum (-1) M) x + (2 * Real.sqrt 6)⁻¹ * x ^ (-(1 / 2 : ℝ))) +
        x ^ (-(1 / 8 : ℝ)) * deriv r x) atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_formalSum_deriv_correction M).add hr_deriv_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀_pos.trans hx
    have hs_gt : S < boutrouxVar x := by
      have := boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
      rwa [boutrouxVar_boutrouxInv hS_pos.le] at this
    have hds : DifferentiableAt ℝ (painleveIFormalSum (-1) M) x :=
      ((contDiffOn_painleveIFormalSum (-1) M).contDiffAt
        (isOpen_Ioi.mem_nhds hx_pos)).differentiableAt (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
    have hdr : DifferentiableAt ℝ r x :=
      (DifferentiableAt.rpow_const differentiableAt_id (Or.inl hx_pos.ne')).mul
        (((hw_c2.contDiffAt (isOpen_Ioi.mem_nhds hs_gt)).differentiableAt (by norm_num)).comp x
          (hasDerivAt_boutrouxVar hx_pos).differentiableAt)
    have hdy : deriv y x = deriv (painleveIFormalSum (-1) M) x + deriv r x :=
      (hds.hasDerivAt.add hdr.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.deriv
    rw [hdy]; ring
  exact ⟨x₀, hx₀_pos, y, hy_ode, hr_bigO, hy_sqrt_bigO, hy_deriv_lim⟩

end NegativeContraction

/-! ### 3. Liouville-Energy Uniqueness on the Negative Branch -/

section LiouvilleUniqueness

/-- **Liouville-energy uniqueness on the negative branch:** any two classical Painlevé I solutions
$y_1, y_2$ on right half-lines satisfying $y_i(x) + \sqrt{x / 6} = O(x^{-2})$ and
$x^{-1/8}(y_1'(x) - y_2'(x)) \to 0$ as $x \to +\infty$ coincide eventually along `atTop`. -/
theorem eventuallyEq_of_painleveINeg_decay {x₁ x₂ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsPainleveIOn y₁ (Set.Ioi x₁))
    (hy₂ : IsPainleveIOn y₂ (Set.Ioi x₂))
    (hO₁ : IsBigO atTop (fun x : ℝ ↦ y₁ x + Real.sqrt (x / 6)) (fun x : ℝ ↦ x ^ (-2 : ℝ)))
    (hO₂ : IsBigO atTop (fun x : ℝ ↦ y₂ x + Real.sqrt (x / 6)) (fun x : ℝ ↦ x ^ (-2 : ℝ)))
    (hv : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 8 : ℝ)) * (deriv y₁ x - deriv y₂ x)) atTop (𝓝 0)) :
    y₁ =ᶠ[atTop] y₂ := by
  let δ : ℝ → ℝ := fun x ↦ y₁ x - y₂ x
  let E : ℝ → ℝ := fun x ↦ 6 * (y₁ x + y₂ x) + boutrouxScale ^ 2 * x ^ (1 / 2 : ℝ)
  have hδ_O : IsBigO atTop δ (fun x : ℝ ↦ x ^ (-2 : ℝ)) :=
    (hO₁.sub hO₂).congr_left fun x ↦ by dsimp [δ]; ring
  have hE_O : IsBigO atTop E (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
    refine ((hO₁.const_mul_left 6).add (hO₂.const_mul_left 6)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [E]
    have h12 : 12 * Real.sqrt (x / 6) = 2 * Real.sqrt 6 * x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_div hx.le, Real.sqrt_eq_rpow]
      have : Real.sqrt 6 ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [boutrouxScale_sq, ← h12]
    ring
  obtain ⟨C_δ0, hCδ0⟩ := isBigO_iff.mp hδ_O
  obtain ⟨C_E0, hCE0⟩ := isBigO_iff.mp hE_O
  obtain ⟨X_O, hXO⟩ := eventually_atTop.mp (hCδ0.and hCE0)
  let C_E : ℝ := max C_E0 1
  have hCE_pos : 0 < C_E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let X : ℝ := max (max x₁ x₂ + 1) (max 1 X_O)
  have hX_x12 : max x₁ x₂ + 1 ≤ X := le_max_left _ _
  have hX_gt1 : x₁ < X := lt_of_lt_of_le (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one) hX_x12
  have hX_gt2 : x₂ < X := lt_of_lt_of_le (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one) hX_x12
  have hX_ge1 : 1 ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hX_XO : X_O ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  have hκ_pos : 0 < boutrouxScale := boutrouxScale_pos
  have hκ_ne : boutrouxScale ≠ 0 := hκ_pos.ne'
  let u : ℝ → ℝ := fun x ↦ x ^ (1 / 8 : ℝ) * δ x
  let v : ℝ → ℝ := fun x ↦
    boutrouxScale⁻¹ * (1 / 8 * x ^ (-(9 / 8 : ℝ)) * δ x +
      x ^ (-(1 / 8 : ℝ)) * (deriv y₁ x - deriv y₂ x))
  let L : ℝ := boutrouxScale⁻¹ * (C_E + 9 / 64)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let μ : ℝ → ℝ := fun x ↦ Real.exp (-(4 / 5) * L * x ^ (-(5 / 4 : ℝ)))
  let Φ : ℝ → ℝ := fun x ↦ (u x ^ 2 + v x ^ 2) * μ x
  have hΦ_deriv : ∀ z > X - 1 / 2, HasDerivAt Φ
      ((2 * boutrouxScale⁻¹ * (E z * z ^ (-(1 / 4 : ℝ)) - 9 / 64 * z ^ (-(9 / 4 : ℝ))) *
          (u z * v z) +
        L * z ^ (-(9 / 4 : ℝ)) * (u z ^ 2 + v z ^ 2)) * μ z) z := by
    intro z hz
    have hz_pos : 0 < z := by linarith
    have hz_x1 : x₁ < z := by linarith [le_max_left x₁ x₂]
    have hz_x2 : x₂ < z := by linarith [le_max_right x₁ x₂]
    have hd_δ : HasDerivAt δ (deriv y₁ z - deriv y₂ z) z :=
      ((hy₁.differentiableAt hz_x1).hasDerivAt.sub
        (hy₂.differentiableAt hz_x2).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_dδ : HasDerivAt (fun w ↦ deriv y₁ w - deriv y₂ w)
        ((E z - boutrouxScale ^ 2 * z ^ (1 / 2 : ℝ)) * δ z) z := by
      have h1 := hy₁.differentiableAt_deriv hz_x1 |>.hasDerivAt
      have h2 := hy₂.differentiableAt_deriv hz_x2 |>.hasDerivAt
      refine ((h1.sub h2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hy₁.deriv_deriv_eq hz_x1, hy₂.deriv_deriv_eq hz_x2]
      dsimp [E, δ]; ring
    have hd_u : HasDerivAt u (boutrouxScale * z ^ (1 / 4 : ℝ) * v z) z := by
      have hrp := Real.hasDerivAt_rpow_const (x := z) (p := (1 / 8 : ℝ)) (Or.inl hz_pos.ne')
      refine (hrp.mul hd_δ).congr_deriv ?_
      dsimp [v]
      have hexp1 : z ^ (1 / 4 : ℝ) * z ^ (-(9 / 8 : ℝ)) = z ^ ((1 / 8 : ℝ) - 1) := by
        rw [← Real.rpow_add hz_pos]; norm_num
      have hexp2 : z ^ (1 / 4 : ℝ) * z ^ (-(1 / 8 : ℝ)) = z ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hz_pos]; norm_num
      calc 1 / 8 * z ^ ((1 / 8 : ℝ) - 1) * δ z + z ^ (1 / 8 : ℝ) * (deriv y₁ z - deriv y₂ z)
        _ = 1 * (1 / 8 * (z ^ (1 / 4 : ℝ) * z ^ (-(9 / 8 : ℝ))) * δ z +
              (z ^ (1 / 4 : ℝ) * z ^ (-(1 / 8 : ℝ))) * (deriv y₁ z - deriv y₂ z)) := by
          rw [hexp1, hexp2, one_mul]
        _ = (boutrouxScale * boutrouxScale⁻¹) * z ^ (1 / 4 : ℝ) *
              (1 / 8 * z ^ (-(9 / 8 : ℝ)) * δ z +
                z ^ (-(1 / 8 : ℝ)) * (deriv y₁ z - deriv y₂ z)) := by
          rw [mul_inv_cancel₀ hκ_ne]; ring
        _ = boutrouxScale * z ^ (1 / 4 : ℝ) * (boutrouxScale⁻¹ *
              (1 / 8 * z ^ (-(9 / 8 : ℝ)) * δ z +
                z ^ (-(1 / 8 : ℝ)) * (deriv y₁ z - deriv y₂ z))) := by ring
    have hd_v : HasDerivAt v
        (-boutrouxScale * z ^ (1 / 4 : ℝ) * u z +
          boutrouxScale⁻¹ * (E z * z ^ (-(1 / 4 : ℝ)) - 9 / 64 * z ^ (-(9 / 4 : ℝ))) * u z) z := by
      have hp1 := ((Real.hasDerivAt_rpow_const (x := z) (p := -(9 / 8 : ℝ))
        (Or.inl hz_pos.ne')).const_mul (1 / 8 : ℝ)).mul hd_δ
      have hp2 := (Real.hasDerivAt_rpow_const (x := z) (p := -(1 / 8 : ℝ))
        (Or.inl hz_pos.ne')).mul hd_dδ
      refine (((hp1.add hp2).const_mul boutrouxScale⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp [u]
      rw [show -(9 / 8 : ℝ) - 1 = -(17 / 8 : ℝ) by norm_num,
        show -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) by norm_num]
      have he1 : z ^ (-(9 / 4 : ℝ)) * z ^ (1 / 8 : ℝ) = z ^ (-(17 / 8 : ℝ)) := by
        rw [← Real.rpow_add hz_pos]; norm_num
      have he2 : z ^ (-(1 / 4 : ℝ)) * z ^ (1 / 8 : ℝ) = z ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hz_pos]; norm_num
      have he3 : z ^ (-(1 / 8 : ℝ)) * z ^ (1 / 2 : ℝ) = z ^ (1 / 4 : ℝ) * z ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; norm_num
      have hκc : boutrouxScale⁻¹ * boutrouxScale ^ 2 = boutrouxScale := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hκ_ne, one_mul]
      linear_combination
        9 / 64 * boutrouxScale⁻¹ * δ z * he1 -
          boutrouxScale⁻¹ * E z * δ z * he2 -
          boutrouxScale⁻¹ * boutrouxScale ^ 2 * δ z * he3 -
          z ^ (1 / 4 : ℝ) * z ^ (1 / 8 : ℝ) * δ z * hκc
    have hd_sq : HasDerivAt (fun w ↦ u w ^ 2 + v w ^ 2)
        (2 * boutrouxScale⁻¹ * (E z * z ^ (-(1 / 4 : ℝ)) - 9 / 64 * z ^ (-(9 / 4 : ℝ))) *
          (u z * v z)) z := by
      refine (((hd_u.pow 2).add (hd_v.pow 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hd_μ : HasDerivAt μ (L * z ^ (-(9 / 4 : ℝ)) * μ z) z := by
      have hin := (Real.hasDerivAt_rpow_const (x := z) (p := -(5 / 4 : ℝ))
        (Or.inl hz_pos.ne')).const_mul (-(4 / 5) * L)
      refine ((Real.hasDerivAt_exp _).comp z hin).congr_deriv ?_
      dsimp [μ]
      rw [show -(5 / 4 : ℝ) - 1 = -(9 / 4 : ℝ) by norm_num]
      ring
    exact (hd_sq.mul hd_μ).congr_deriv (by ring)
  have hΦ_cont : ContinuousOn Φ (Set.Ici X) := fun z hz ↦
    (hΦ_deriv z (by linarith [Set.mem_Ici.mp hz])).continuousAt.continuousWithinAt
  have hΦ_mono : MonotoneOn Φ (Set.Ici X) :=
    monotoneOn_of_deriv_nonneg (convex_Ici X) hΦ_cont
      (fun z hz ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hz
        exact (hΦ_deriv z (by linarith)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hz
        rw [(hΦ_deriv z (by linarith)).deriv]
        have hz_pos : 0 < z := by linarith
        have hE_z : |E z| ≤ C_E * z ^ (-2 : ℝ) := by
          have h := (hXO z (hX_XO.trans hz.le)).2
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)] at h
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hcoeff_abs :
            |E z * z ^ (-(1 / 4 : ℝ)) - 9 / 64 * z ^ (-(9 / 4 : ℝ))| ≤
              (C_E + 9 / 64) * z ^ (-(9 / 4 : ℝ)) := by
          have h1 : |E z * z ^ (-(1 / 4 : ℝ))| ≤ C_E * z ^ (-(9 / 4 : ℝ)) := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
            exact (mul_le_mul_of_nonneg_right hE_z (by positivity)).trans_eq (by
              rw [mul_assoc, ← Real.rpow_add hz_pos]; norm_num)
          have h2 : |9 / 64 * z ^ (-(9 / 4 : ℝ))| = 9 / 64 * z ^ (-(9 / 4 : ℝ)) := by
            rw [abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
          exact (abs_sub _ _).trans ((add_le_add h1 h2.le).trans_eq (by ring))
        have hprod_abs :
            |2 * boutrouxScale⁻¹ * (E z * z ^ (-(1 / 4 : ℝ)) - 9 / 64 * z ^ (-(9 / 4 : ℝ))) *
                (u z * v z)| ≤
              L * z ^ (-(9 / 4 : ℝ)) * (u z ^ 2 + v z ^ 2) := by
          have huv : 2 * |u z * v z| ≤ u z ^ 2 + v z ^ 2 := by
            rw [abs_mul]
            nlinarith [sq_nonneg (|u z| - |v z|), sq_abs (u z), sq_abs (v z)]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
            abs_of_pos (inv_pos.mpr hκ_pos)]
          calc 2 * boutrouxScale⁻¹ * |E z * z ^ (-(1 / 4 : ℝ)) - 9 / 64 * z ^ (-(9 / 4 : ℝ))| *
                |u z * v z|
            _ ≤ 2 * boutrouxScale⁻¹ * ((C_E + 9 / 64) * z ^ (-(9 / 4 : ℝ))) * |u z * v z| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcoeff_abs (by positivity)) (abs_nonneg _)
            _ = L * z ^ (-(9 / 4 : ℝ)) * (2 * |u z * v z|) := by dsimp [L]; ring
            _ ≤ L * z ^ (-(9 / 4 : ℝ)) * (u z ^ 2 + v z ^ 2) :=
              mul_le_mul_of_nonneg_left huv (by positivity)
        have hsum_nonneg : 0 ≤
            2 * boutrouxScale⁻¹ * (E z * z ^ (-(1 / 4 : ℝ)) - 9 / 64 * z ^ (-(9 / 4 : ℝ))) *
              (u z * v z) + L * z ^ (-(9 / 4 : ℝ)) * (u z ^ 2 + v z ^ 2) := by
          linarith [(abs_le.mp hprod_abs).1]
        exact mul_nonneg hsum_nonneg (Real.exp_pos _).le)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    let C_δ := max C_δ0 0
    have h0 : Tendsto (fun z : ℝ ↦ C_δ * z ^ (-(15 / 8 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 8))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
    filter_upwards [eventually_ge_atTop X] with z hz
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one (hX_ge1.trans hz)
    have hδ_z : |δ z| ≤ C_δ * z ^ (-2 : ℝ) := by
      have h := (hXO z (hX_XO.trans hz)).1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [Real.norm_eq_abs]
    dsimp [u]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
    exact (mul_le_mul_of_nonneg_left hδ_z (by positivity)).trans_eq (by
      rw [← mul_assoc, mul_comm (z ^ (1 / 8 : ℝ)) C_δ, mul_assoc, ← Real.rpow_add hz_pos]
      norm_num)
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hp1 : Tendsto (fun z : ℝ ↦ 1 / 8 * z ^ (-(5 / 4 : ℝ)) * u z) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4))).mul hu_lim
    have hcomb : Tendsto (fun z : ℝ ↦
        boutrouxScale⁻¹ * (1 / 8 * z ^ (-(5 / 4 : ℝ)) * u z +
          z ^ (-(1 / 8 : ℝ)) * (deriv y₁ z - deriv y₂ z))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hp1.add hv)
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    dsimp [v, u]
    have hexp : z ^ (-(5 / 4 : ℝ)) * z ^ (1 / 8 : ℝ) = z ^ (-(9 / 8 : ℝ)) := by
      rw [← Real.rpow_add hz]; norm_num
    linear_combination 1 / 8 * boutrouxScale⁻¹ * δ z * hexp
  have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
    have hμ_lim : Tendsto μ atTop (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp <| by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4))
    simpa [Φ] using ((hu_lim.pow 2).add (hv_lim.pow 2)).mul hμ_lim
  filter_upwards [eventually_ge_atTop X] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hX_ge1.trans hx)
  have hΦ_le : Φ x ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hΦ_lim
      ((eventually_ge_atTop x).mono fun b hb ↦ hΦ_mono hx (hx.trans hb) hb)
  have hΦ_nonneg : 0 ≤ Φ x :=
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
  have hΦ_zero : (u x ^ 2 + v x ^ 2) * μ x = 0 := le_antisymm hΦ_le hΦ_nonneg
  have hsq_zero : u x ^ 2 + v x ^ 2 = 0 :=
    (mul_eq_zero.mp hΦ_zero).resolve_right (Real.exp_pos _).ne'
  have hu_zero : u x = 0 := by nlinarith [sq_nonneg (u x), sq_nonneg (v x)]
  dsimp [u, δ] at hu_zero
  have hδ_zero : y₁ x - y₂ x = 0 :=
    (mul_eq_zero.mp hu_zero).resolve_left (Real.rpow_pos_of_pos hx_pos _).ne'
  exact sub_eq_zero.mp hδ_zero

end LiouvilleUniqueness

end ODE

end
