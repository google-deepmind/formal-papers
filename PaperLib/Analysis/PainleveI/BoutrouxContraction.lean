module

public import PaperLib.Analysis.PainleveI.FormalTruncation
public import PaperLib.Analysis.PainleveI.RealAnalyticity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Positive-Branch Boutroux Green's Contraction and Maximum Principle

This module constructs a smooth real Painlevé I solution realizing the positive (*tronquée*) formal
asymptotic series branch $Y^+(x) \sim +\sqrt{x / 6}$ as $x \to +\infty$:

1. **Hyperbolic Green's contraction (`ODE.exists_isPainleveIOn_sub_sqrt_isBigO`)**: a two-sided
   hyperbolic Green's operator contraction on $\mathbb{R} \to^b \mathbb{R}$ in the Boutroux
   coordinate $s = \frac{4}{5} \cdot 24^{1/4} x^{5/4}$ at truncation order $M = 0$ constructs a
   classical Painlevé I solution $y_+$ on $(x_0, \infty)$ satisfying
   $y_+(x) - \sqrt{x / 6} = O(x^{-2})$.
2. **Elliptic maximum-principle upgrade (`ODE.hasPainleveIPosExpansion_of_tendsto_sub_sqrt`)**: an
   elementary comparison-barrier argument proves that *every* classical Painlevé I solution on a
   right half-line satisfying $y(x) - \sqrt{x / 6} \to 0$ admits the full all-orders positive
   Poincaré asymptotic expansion `ODE.HasPainleveIPosExpansion`.

## Main declarations

- `ODE.exists_isPainleveIOn_sub_sqrt_isBigO`: existence of a positive-branch Painlevé I solution
  with $O(x^{-2})$ remainder.
- `ODE.hasPainleveIPosExpansion_of_tendsto_sub_sqrt`: maximum-principle upgrade from leading
  asymptotic convergence to `ODE.HasPainleveIPosExpansion`.
-/

public section

namespace ODE

open Asymptotics Filter MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction

/-! ### 1. Clamped Improper Tail Integrals on $(s, \infty)$ -/

section TailIntegrals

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

private lemma setIntegral_Ioi_eq_sub_interval {S : ℝ} {h : ℝ → ℝ}
    (_hcont : ContinuousOn h (Set.Ici S)) (hint : IntegrableOn h (Set.Ioi S))
    {s : ℝ} (hs : S ≤ s) :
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
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [max_eq_left ht.1.le]
  linarith

private lemma continuousOn_setIntegral_Ioi {S : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Ici S)) (hint : IntegrableOn h (Set.Ioi S)) :
    ContinuousOn (fun s ↦ ∫ t in Set.Ioi s, h t) (Set.Ici S) := by
  have h_ext : Continuous fun t : ℝ ↦ h (max t S) := continuous_clamp_Ici hcont
  have hprim : Continuous fun s : ℝ ↦ (∫ t in Set.Ioi S, h t) - ∫ t in S..s, h (max t S) :=
    continuous_const.sub <| continuous_iff_continuousAt.mpr fun s ↦
      (h_ext.integral_hasStrictDerivAt S s).hasDerivAt.continuousAt
  exact hprim.continuousOn.congr fun s hs ↦ setIntegral_Ioi_eq_sub_interval hcont hint hs

private lemma hasDerivAt_setIntegral_Ioi {S : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Ici S)) (hint : IntegrableOn h (Set.Ioi S))
    {s : ℝ} (hs : S < s) :
    HasDerivAt (fun u ↦ ∫ t in Set.Ioi u, h t) (-h s) s := by
  have h_ext : Continuous fun t : ℝ ↦ h (max t S) := continuous_clamp_Ici hcont
  have heq : (fun u ↦ ∫ t in Set.Ioi u, h t) =ᶠ[𝓝 s]
      fun u ↦ (∫ t in Set.Ioi S, h t) - ∫ t in S..u, h (max t S) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact setIntegral_Ioi_eq_sub_interval hcont hint hu.le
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

private lemma rpow_neg_le_inv {S p : ℝ} (hS : 1 ≤ S) (hp : 1 ≤ p) :
    S ^ (-p) ≤ S⁻¹ := by
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hS (by linarith)

end TailIntegrals

/-! ### 2. Positive Branch: Hyperbolic Green's Contraction and Maximum Principle -/

section PositiveBranch

private noncomputable def hyperbolicGreen (S : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / 2) * Real.exp (-s) * (∫ t in S..s, Real.exp t * g (max t S)) -
    (1 / 2) * Real.exp s * (∫ t in Set.Ioi s, Real.exp (-t) * g t)

private lemma exp_integral_rpow_le {S β : ℝ} (hS : 0 < S) (h2β : 2 * β ≤ S)
    {s : ℝ} (hs : S ≤ s) :
    (∫ t in S..s, Real.exp t * (max t S) ^ (-β)) ≤ 2 * Real.exp s * s ^ (-β) := by
  let ψ : ℝ → ℝ := fun u ↦
    2 * Real.exp u * (max u S) ^ (-β) - ∫ t in S..u, Real.exp t * (max t S) ^ (-β)
  have hf_cont : Continuous fun t : ℝ ↦ Real.exp t * (max t S) ^ (-β) :=
    Real.continuous_exp.mul <| Continuous.rpow_const (continuous_id.max continuous_const)
      fun t ↦ Or.inl (lt_of_lt_of_le hS (le_max_right t S)).ne'
  have hψ_cont : ContinuousOn ψ (Set.Ici S) :=
    ((Real.continuous_exp.const_mul 2 |>.mul
      (Continuous.rpow_const (continuous_id.max continuous_const)
        fun t ↦ Or.inl (lt_of_lt_of_le hS (le_max_right t S)).ne')).sub
      (continuous_iff_continuousAt.mpr fun u ↦
        (hf_cont.integral_hasStrictDerivAt S u).hasDerivAt.continuousAt)).continuousOn
  have hψ_deriv : ∀ u > S, HasDerivAt ψ
      (Real.exp u * u ^ (-β) * (1 - 2 * β / u)) u := by
    intro u hu
    have hu_pos : 0 < u := hS.trans hu
    have heq : ψ =ᶠ[𝓝 u] fun v ↦
        2 * Real.exp v * v ^ (-β) - ∫ t in S..v, Real.exp t * (max t S) ^ (-β) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      dsimp [ψ]; rw [max_eq_left hv.le]
    have hd1 := ((Real.hasDerivAt_exp u).const_mul 2).mul
      (Real.hasDerivAt_rpow_const (p := -β) (Or.inl hu_pos.ne'))
    have hd2 := (hf_cont.integral_hasStrictDerivAt S u).hasDerivAt
    refine ((hd1.sub hd2).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [max_eq_left hu.le]
    have hrp : u ^ (-β - 1) = u ^ (-β) / u := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one]
    rw [hrp]
    have hu_ne : u ≠ 0 := hu_pos.ne'
    field_simp; ring
  have hmono : MonotoneOn ψ (Set.Ici S) :=
    monotoneOn_of_deriv_nonneg (convex_Ici S) hψ_cont
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        exact (hψ_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hu
        rw [(hψ_deriv u hu).deriv]
        have hu_pos : 0 < u := hS.trans hu
        have h1 : 0 ≤ 1 - 2 * β / u := by
          rw [sub_nonneg, div_le_one hu_pos]; linarith
        exact mul_nonneg (mul_nonneg (Real.exp_pos u).le (Real.rpow_nonneg hu_pos.le _)) h1)
  have hle := hmono (le_rfl : S ∈ Set.Ici S) hs hs
  have hψS : 0 ≤ ψ S := by
    dsimp [ψ]
    rw [intervalIntegral.integral_same, sub_zero, max_self]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hS.le _)
  have hψs : 0 ≤ ψ s := hψS.trans hle
  dsimp [ψ] at hψs
  rw [max_eq_left hs] at hψs
  linarith

private lemma hyperbolicGreen_props {S β K : ℝ} (hS : 0 < S) (hβ : 1 < β) (hK : 0 ≤ K)
    (h2β : 2 * β ≤ S) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici S))
    (hg_bound : ∀ t ≥ S, |g t| ≤ K * t ^ (-β)) :
    ContinuousOn (hyperbolicGreen S g) (Set.Ici S) ∧
    (∀ s ≥ S, |hyperbolicGreen S g s| ≤ 3 / 2 * K * s ^ (-β)) ∧
    ContDiffOn ℝ 2 (hyperbolicGreen S g) (Set.Ioi S) ∧
    (∀ s > S, deriv (deriv (hyperbolicGreen S g)) s = hyperbolicGreen S g s + g s) := by
  have hg_exp_cont : ContinuousOn (fun t ↦ Real.exp (-t) * g t) (Set.Ici S) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hg_cont
  have hg_exp_bound : ∀ t ≥ S, |Real.exp (-t) * g t| ≤ K * t ^ (-β) := fun t ht ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-t) * |g t|
      _ ≤ 1 * (K * t ^ (-β)) :=
        mul_le_mul hexp1 (hg_bound t ht) (abs_nonneg _) zero_le_one
      _ = K * t ^ (-β) := one_mul _
  have hint_S : IntegrableOn (fun t ↦ Real.exp (-t) * g t) (Set.Ioi S) :=
    integrableOn_Ioi_of_rpow_le hS hβ hg_exp_cont hg_exp_bound le_rfl
  have hf_clamp_cont : Continuous fun t : ℝ ↦ Real.exp t * g (max t S) :=
    Real.continuous_exp.mul (continuous_clamp_Ici hg_cont)
  have hI1_cont : Continuous fun s : ℝ ↦ ∫ t in S..s, Real.exp t * g (max t S) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hf_clamp_cont.integral_hasStrictDerivAt S s).hasDerivAt.continuousAt
  have hI2_cont : ContinuousOn (fun s ↦ ∫ t in Set.Ioi s, Real.exp (-t) * g t) (Set.Ici S) :=
    continuousOn_setIntegral_Ioi hg_exp_cont hint_S
  have hG_cont : ContinuousOn (hyperbolicGreen S g) (Set.Ici S) :=
    ((continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      hI1_cont.continuousOn).sub
      ((continuousOn_const.mul Real.continuous_exp.continuousOn).mul hI2_cont)
  have hG_bound : ∀ s ≥ S, |hyperbolicGreen S g s| ≤ 3 / 2 * K * s ^ (-β) := by
    intro s hs
    have hs_pos : 0 < s := hS.trans_le hs
    have hdom_cont : Continuous fun t : ℝ ↦ K * (Real.exp t * (max t S) ^ (-β)) :=
      continuous_const.mul <| Real.continuous_exp.mul <|
        Continuous.rpow_const (continuous_id.max continuous_const)
          fun t ↦ Or.inl (lt_of_lt_of_le hS (le_max_right t S)).ne'
    have h1_int : |∫ t in S..s, Real.exp t * g (max t S)| ≤
        2 * K * Real.exp s * s ^ (-β) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun t ↦ Real.exp t * g (max t S))
        (g := fun t ↦ K * (Real.exp t * (max t S) ^ (-β))) hs
        (Filter.Eventually.of_forall fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, max_eq_left ht.1.le,
            show |Real.exp t| = Real.exp t from abs_of_pos (Real.exp_pos t)]
          calc Real.exp t * |g t|
            _ ≤ Real.exp t * (K * t ^ (-β)) :=
              mul_le_mul_of_nonneg_left (hg_bound t ht.1.le) (Real.exp_pos t).le
            _ = K * (Real.exp t * t ^ (-β)) := by ring)
        (hdom_cont.intervalIntegrable S s)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hle
      exact hle.trans (by
        have hexp_le := exp_integral_rpow_le hS h2β hs
        nlinarith)
    have h2_int : |∫ t in Set.Ioi s, Real.exp (-t) * g t| ≤
        K * s ^ (-β) * Real.exp (-s) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ K * s ^ (-β) * Real.exp (-t)) (Set.Ioi s) :=
        (integrableOn_exp_neg_Ioi s).const_mul (K * s ^ (-β))
      have hle := norm_integral_le_of_norm_le
        (f := fun t ↦ Real.exp (-t) * g t) hdom
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            show |Real.exp (-t)| = Real.exp (-t) from abs_of_pos (Real.exp_pos (-t))]
          calc Real.exp (-t) * |g t|
            _ ≤ Real.exp (-t) * (K * t ^ (-β)) :=
              mul_le_mul_of_nonneg_left (hg_bound t (hs.trans ht.le)) (Real.exp_pos (-t)).le
            _ ≤ Real.exp (-t) * (K * s ^ (-β)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hs_pos ht.le (by linarith)) hK)
                (Real.exp_pos (-t)).le
            _ = K * s ^ (-β) * Real.exp (-t) := by ring)
      rw [Real.norm_eq_abs, integral_const_mul, integral_exp_neg_Ioi s] at hle
      exact hle
    have hexp_cancel : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp [hyperbolicGreen]
    calc |-(1 / 2) * Real.exp (-s) * (∫ t in S..s, Real.exp t * g (max t S)) -
            1 / 2 * Real.exp s * (∫ t in Set.Ioi s, Real.exp (-t) * g t)|
      _ ≤ 1 / 2 * Real.exp (-s) * |∫ t in S..s, Real.exp t * g (max t S)| +
            1 / 2 * Real.exp s * |∫ t in Set.Ioi s, Real.exp (-t) * g t| := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
            abs_of_pos (Real.exp_pos (-s))]
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos s)]
      _ ≤ 1 / 2 * Real.exp (-s) * (2 * K * Real.exp s * s ^ (-β)) +
            1 / 2 * Real.exp s * (K * s ^ (-β) * Real.exp (-s)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1_int (by positivity))
          (mul_le_mul_of_nonneg_left h2_int (by positivity))
      _ = 3 / 2 * K * s ^ (-β) := by linear_combination 3 / 2 * K * s ^ (-β) * hexp_cancel
  have hd1 : ∀ s > S, HasDerivAt (hyperbolicGreen S g)
      (1 / 2 * Real.exp (-s) * (∫ t in S..s, Real.exp t * g (max t S)) -
        1 / 2 * Real.exp s * (∫ t in Set.Ioi s, Real.exp (-t) * g t)) s := by
    intro s hs
    have he1 : HasDerivAt (fun u ↦ -(1 / 2) * Real.exp (-u)) (1 / 2 * Real.exp (-s)) s :=
      (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg).const_mul
        (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have hi1 : HasDerivAt (fun u ↦ ∫ t in S..u, Real.exp t * g (max t S))
        (Real.exp s * g s) s := by
      have h := (hf_clamp_cont.integral_hasStrictDerivAt S s).hasDerivAt
      rwa [max_eq_left hs.le] at h
    have he2 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * Real.exp u) (1 / 2 * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul (1 / 2)
    have hi2 : HasDerivAt (fun u ↦ ∫ t in Set.Ioi u, Real.exp (-t) * g t)
        (-(Real.exp (-s) * g s)) s :=
      hasDerivAt_setIntegral_Ioi hg_exp_cont hint_S hs
    have hexp_c : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine ((he1.mul hi1).sub (he2.mul hi2)).congr_deriv ?_
    linear_combination -(1 / 2) * g s * hexp_c + 1 / 2 * g s * hexp_c
  have hd2 : ∀ s > S, HasDerivAt (deriv (hyperbolicGreen S g))
      (hyperbolicGreen S g s + g s) s := by
    intro s hs
    have heq_d : deriv (hyperbolicGreen S g) =ᶠ[𝓝 s] fun u ↦
        1 / 2 * Real.exp (-u) * (∫ t in S..u, Real.exp t * g (max t S)) -
          1 / 2 * Real.exp u * (∫ t in Set.Ioi u, Real.exp (-t) * g t) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact (hd1 u hu).deriv
    have he1 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * Real.exp (-u)) (-(1 / 2) * Real.exp (-s)) s := by
      simpa using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg).const_mul (1 / 2 : ℝ)
    have hi1 : HasDerivAt (fun u ↦ ∫ t in S..u, Real.exp t * g (max t S))
        (Real.exp s * g s) s := by
      have h := (hf_clamp_cont.integral_hasStrictDerivAt S s).hasDerivAt
      rwa [max_eq_left hs.le] at h
    have he2 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * Real.exp u) (1 / 2 * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul (1 / 2)
    have hi2 : HasDerivAt (fun u ↦ ∫ t in Set.Ioi u, Real.exp (-t) * g t)
        (-(Real.exp (-s) * g s)) s :=
      hasDerivAt_setIntegral_Ioi hg_exp_cont hint_S hs
    have hexp_c : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine (((he1.mul hi1).sub (he2.mul hi2)).congr_of_eventuallyEq heq_d).congr_deriv ?_
    dsimp [hyperbolicGreen]
    linear_combination g s * hexp_c
  have hG_c2 : ContDiffOn ℝ 2 (hyperbolicGreen S g) (Set.Ioi S) :=
    contDiffOn_two_of_deriv_deriv_eq
      (fun s hs ↦ (hd1 s hs).differentiableAt)
      (fun s hs ↦ (hd2 s hs).differentiableAt)
      (fun s hs ↦ (hd2 s hs).deriv)
      ((hG_cont.mono Set.Ioi_subset_Ici_self).add (hg_cont.mono Set.Ioi_subset_Ici_self))
  exact ⟨hG_cont, hG_bound, hG_c2, fun s hs ↦ (hd2 s hs).deriv⟩

/-- **Positive-branch hyperbolic Green's contraction:** there exist $x_0 > 0$ and a classical
Painlevé I solution $y_+$ on $(x_0, \infty)$ satisfying $y_+(x) - \sqrt{x / 6} = O(x^{-2})$ as
$x \to +\infty$. -/
theorem exists_isPainleveIOn_sub_sqrt_isBigO :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∃ y : ℝ → ℝ,
      IsPainleveIOn y (Set.Ioi x₀) ∧
        IsBigO atTop (fun x : ℝ ↦ y x - Real.sqrt (x / 6)) (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
  obtain ⟨C_q, C_β, C_f, hCq_pos, hCβ_pos, hCf_pos, hcoeff⟩ :=
    exists_boutrouxCoeff_bounds (by norm_num : (1 : ℝ) ^ 2 = 1) 0
  obtain ⟨hq_cont, hβ_cont, hf_cont⟩ := continuousOn_boutrouxCoeffs 1 0
  let R₀ : ℝ := 3 / 2 * C_f
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let S : ℝ := max (max 3 (boutrouxVar 1)) (max (9 * C_q) (36 * R₀ * C_β))
  have hS_ge3 : 3 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hS_pos : 0 < S := by linarith
  have hS_ge1 : 1 ≤ S := by linarith
  have hS_var1 : boutrouxVar 1 ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hS_Cq : 9 * C_q ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS_Cβ : 36 * R₀ * C_β ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hsub_pos : Set.Ici S ⊆ Set.Ioi 0 := fun t ht ↦ hS_pos.trans_le ht
  let g_of : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun u t ↦
    boutrouxLinCoeff 1 0 t * (t ^ (-(3 / 2 : ℝ)) * u t) +
      boutrouxQuadCoeff t * (t ^ (-(3 / 2 : ℝ)) * u t) ^ 2 +
      boutrouxForcing 1 0 t
  have hg_cont : ∀ u : ℝ →ᵇ ℝ, ContinuousOn (g_of u) (Set.Ici S) := fun u ↦ by
    have hrp : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * u t) (Set.Ici S) :=
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hS_pos.trans_le ht).ne').mul
        u.continuous.continuousOn
    exact (((hq_cont.mono hsub_pos).mul hrp).add
      ((hβ_cont.mono hsub_pos).mul (hrp.pow 2))).add (hf_cont.mono hsub_pos)
  have hg_bound : ∀ u : ℝ →ᵇ ℝ, ∀ t ≥ S,
      |g_of u t| ≤ (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f) * t ^ (-(3 / 2 : ℝ)) := by
    intro u t ht
    have ht_pos : 0 < t := hS_pos.trans_le ht
    have ht_max : max 1 (boutrouxVar 1) ≤ t := (max_le hS_ge1 hS_var1).trans ht
    obtain ⟨hq_le, hβ_le, hf_le⟩ := hcoeff t ht_max
    rw [Nat.cast_zero, mul_zero, zero_add] at hf_le
    have hu_le : |u t| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm t
    have ht_inv : t ^ (-2 : ℝ) ≤ S⁻¹ :=
      (Real.rpow_le_rpow_of_nonpos hS_pos ht (by norm_num)).trans
        (rpow_neg_le_inv hS_ge1 (by norm_num))
    have ht_q : |boutrouxLinCoeff 1 0 t * (t ^ (-(3 / 2 : ℝ)) * u t)| ≤
        C_q / S * ‖u‖ * t ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      calc |boutrouxLinCoeff 1 0 t| * (t ^ (-(3 / 2 : ℝ)) * |u t|)
        _ ≤ (C_q * t ^ (-2 : ℝ)) * (t ^ (-(3 / 2 : ℝ)) * ‖u‖) :=
          mul_le_mul hq_le (mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg ht_pos.le _))
            (by positivity) (by positivity)
        _ ≤ (C_q * S⁻¹) * (t ^ (-(3 / 2 : ℝ)) * ‖u‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_inv hCq_pos.le) (by positivity)
        _ = C_q / S * ‖u‖ * t ^ (-(3 / 2 : ℝ)) := by ring
    have ht_quad : |boutrouxQuadCoeff t * (t ^ (-(3 / 2 : ℝ)) * u t) ^ 2| ≤
        C_β / S * ‖u‖ ^ 2 * t ^ (-(3 / 2 : ℝ)) := by
      have hp_comb : t ^ (-(1 / 2 : ℝ)) * (t ^ (-(3 / 2 : ℝ))) ^ 2 =
          t ^ (-2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos,
          ← Real.rpow_add ht_pos]
        congr 1; push_cast; norm_num
      rw [mul_pow, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.rpow_pos_of_pos ht_pos _) 2),
        abs_pow]
      calc |boutrouxQuadCoeff t| * ((t ^ (-(3 / 2 : ℝ))) ^ 2 * |u t| ^ 2)
        _ ≤ (C_β * t ^ (-(1 / 2 : ℝ))) * ((t ^ (-(3 / 2 : ℝ))) ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul hβ_le
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_le 2) (by positivity))
            (by positivity) (by positivity)
        _ = C_β * (t ^ (-2 : ℝ) * t ^ (-(3 / 2 : ℝ))) * ‖u‖ ^ 2 := by
          linear_combination C_β * ‖u‖ ^ 2 * hp_comb
        _ ≤ C_β * (S⁻¹ * t ^ (-(3 / 2 : ℝ))) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ht_inv (Real.rpow_nonneg ht_pos.le _)) hCβ_pos.le)
            (sq_nonneg _)
        _ = C_β / S * ‖u‖ ^ 2 * t ^ (-(3 / 2 : ℝ)) := by ring
    calc |g_of u t|
      _ ≤ |boutrouxLinCoeff 1 0 t * (t ^ (-(3 / 2 : ℝ)) * u t)| +
            (|boutrouxQuadCoeff t * (t ^ (-(3 / 2 : ℝ)) * u t) ^ 2| +
              |boutrouxForcing 1 0 t|) := by
        dsimp [g_of]; rw [add_assoc]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ C_q / S * ‖u‖ * t ^ (-(3 / 2 : ℝ)) +
            (C_β / S * ‖u‖ ^ 2 * t ^ (-(3 / 2 : ℝ)) + C_f * t ^ (-(3 / 2 : ℝ))) :=
        add_le_add ht_q (add_le_add ht_quad hf_le)
      _ = (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f) * t ^ (-(3 / 2 : ℝ)) := by ring
  let F_raw : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun u s ↦
    (max s S) ^ (3 / 2 : ℝ) * hyperbolicGreen S (g_of u) (max s S)
  have hF_props : ∀ u : ℝ →ᵇ ℝ, Continuous (F_raw u) ∧
      ∀ s : ℝ, ‖F_raw u s‖ ≤ 3 / 2 * (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f) := by
    intro u
    let K_u := C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f
    have hKu : 0 ≤ K_u := by dsimp [K_u]; positivity
    obtain ⟨hG_c, hG_b, _, _⟩ :=
      hyperbolicGreen_props hS_pos (by norm_num : (1 : ℝ) < 3 / 2) hKu
        (by linarith : 2 * (3 / 2 : ℝ) ≤ S) (hg_cont u) (hg_bound u)
    have hcont : Continuous (F_raw u) := by
      dsimp [F_raw]
      exact (Continuous.rpow_const (continuous_id.max continuous_const)
        fun s ↦ Or.inl (lt_of_lt_of_le hS_pos (le_max_right s S)).ne').mul
        (continuous_clamp_Ici hG_c)
    refine ⟨hcont, fun s ↦ ?_⟩
    rw [Real.norm_eq_abs]
    dsimp [F_raw]
    set m := max s S
    have hm_ge : S ≤ m := le_max_right s S
    have hm_pos : 0 < m := hS_pos.trans_le hm_ge
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
    calc m ^ (3 / 2 : ℝ) * |hyperbolicGreen S (g_of u) m|
      _ ≤ m ^ (3 / 2 : ℝ) * (3 / 2 * K_u * m ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hG_b m hm_ge) (Real.rpow_nonneg hm_pos.le _)
      _ = 3 / 2 * K_u * (m ^ (3 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ))) := by ring
      _ = 3 / 2 * K_u := by rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  let T : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun u ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (F_raw u) (hF_props u).1
      (3 / 2 * (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f)) (hF_props u).2
  let B := Metric.closedBall (0 : ℝ →ᵇ ℝ) (2 * R₀)
  have h1_small : 3 / 2 * (C_q / S) ≤ 1 / 6 := by
    rw [show 3 / 2 * (C_q / S) = 3 * C_q / (2 * S) by ring,
      div_le_iff₀ (by positivity : 0 < 2 * S)]
    linarith
  have h2_small : 3 / 2 * (4 * R₀ * C_β / S) ≤ 1 / 6 := by
    rw [show 3 / 2 * (4 * R₀ * C_β / S) = 6 * R₀ * C_β / S by ring, div_le_iff₀ hS_pos]
    linarith
  have hmaps : Set.MapsTo T B B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hnorm_T : ‖T u‖ ≤ 3 / 2 * (C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f) :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hF_props u).1
        (by positivity) (hF_props u).2
    have hq_part : 3 / 2 * (C_q / S) * ‖u‖ ≤ 1 / 6 * (2 * R₀) :=
      mul_le_mul h1_small hu (norm_nonneg u) (by norm_num)
    have hquad_part : 3 / 2 * (C_β / S) * ‖u‖ ^ 2 ≤ 1 / 6 * (2 * R₀) := by
      have hu_sq : ‖u‖ ^ 2 ≤ 4 * R₀ ^ 2 := by
        nlinarith [norm_nonneg u]
      calc 3 / 2 * (C_β / S) * ‖u‖ ^ 2
        _ ≤ 3 / 2 * (C_β / S) * (4 * R₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = (3 / 2 * (4 * R₀ * C_β / S)) * R₀ := by ring
        _ ≤ 1 / 6 * R₀ := mul_le_mul_of_nonneg_right h2_small hR₀_pos.le
        _ ≤ 1 / 6 * (2 * R₀) := by linarith
    calc ‖T u‖
      _ ≤ 3 / 2 * (C_q / S) * ‖u‖ + 3 / 2 * (C_β / S) * ‖u‖ ^ 2 + R₀ := by
        dsimp [R₀]; linarith
      _ ≤ 2 * R₀ := by linarith
  have hG_sub : ∀ u₁ u₂ : ℝ →ᵇ ℝ, ∀ s ≥ S,
      hyperbolicGreen S (g_of u₁) s - hyperbolicGreen S (g_of u₂) s =
        hyperbolicGreen S (fun t ↦ g_of u₁ t - g_of u₂ t) s := by
    intro u₁ u₂ s hs
    let K₁ := C_q / S * ‖u₁‖ + C_β / S * ‖u₁‖ ^ 2 + C_f
    let K₂ := C_q / S * ‖u₂‖ + C_β / S * ‖u₂‖ ^ 2 + C_f
    have hexp_b : ∀ (u : ℝ →ᵇ ℝ) (K : ℝ),
        (∀ t ≥ S, |g_of u t| ≤ K * t ^ (-(3 / 2 : ℝ))) →
        ∀ t ≥ S, |Real.exp (-t) * g_of u t| ≤ K * t ^ (-(3 / 2 : ℝ)) := by
      intro u K hb t ht
      rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (hb t ht)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hint1 : IntegrableOn (fun t ↦ Real.exp (-t) * g_of u₁ t) (Set.Ioi s) :=
      integrableOn_Ioi_of_rpow_le hS_pos (by norm_num)
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul (hg_cont u₁))
        (hexp_b u₁ K₁ (hg_bound u₁)) hs
    have hint2 : IntegrableOn (fun t ↦ Real.exp (-t) * g_of u₂ t) (Set.Ioi s) :=
      integrableOn_Ioi_of_rpow_le hS_pos (by norm_num)
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul (hg_cont u₂))
        (hexp_b u₂ K₂ (hg_bound u₂)) hs
    have hc1 : Continuous fun t : ℝ ↦ Real.exp t * g_of u₁ (max t S) :=
      Real.continuous_exp.mul (continuous_clamp_Ici (hg_cont u₁))
    have hc2 : Continuous fun t : ℝ ↦ Real.exp t * g_of u₂ (max t S) :=
      Real.continuous_exp.mul (continuous_clamp_Ici (hg_cont u₂))
    have h_int_sub1 : (∫ t in S..s, Real.exp t * g_of u₁ (max t S)) -
          (∫ t in S..s, Real.exp t * g_of u₂ (max t S)) =
        ∫ t in S..s, Real.exp t * (g_of u₁ (max t S) - g_of u₂ (max t S)) := by
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable S s)
        (hc2.intervalIntegrable S s)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have h_int_sub2 : (∫ t in Set.Ioi s, Real.exp (-t) * g_of u₁ t) -
          (∫ t in Set.Ioi s, Real.exp (-t) * g_of u₂ t) =
        ∫ t in Set.Ioi s, Real.exp (-t) * (g_of u₁ t - g_of u₂ t) := by
      rw [← integral_sub hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    dsimp [hyperbolicGreen]
    linear_combination
      -(1 / 2) * Real.exp (-s) * h_int_sub1 - 1 / 2 * Real.exp s * h_int_sub2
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
    have hg_diff_bound : ∀ t ≥ S, |g_of x.val t - g_of y.val t| ≤ K_diff * t ^ (-(3 / 2 : ℝ)) := by
      intro t ht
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
      have ht_inv : t ^ (-2 : ℝ) ≤ S⁻¹ :=
        (Real.rpow_le_rpow_of_nonpos hS_pos ht (by norm_num)).trans
          (rpow_neg_le_inv hS_ge1 (by norm_num))
      have hdiff_alg : g_of x.val t - g_of y.val t =
          boutrouxLinCoeff 1 0 t * t ^ (-(3 / 2 : ℝ)) * (x.val t - y.val t) +
            boutrouxQuadCoeff t * (t ^ (-(3 / 2 : ℝ))) ^ 2 *
              (x.val t + y.val t) * (x.val t - y.val t) := by
        dsimp [g_of]; ring
      have hp_comb : t ^ (-(1 / 2 : ℝ)) * (t ^ (-(3 / 2 : ℝ))) ^ 2 =
          t ^ (-2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos,
          ← Real.rpow_add ht_pos]
        congr 1; push_cast; norm_num
      rw [hdiff_alg]
      have hpart1 : |boutrouxLinCoeff 1 0 t * t ^ (-(3 / 2 : ℝ)) * (x.val t - y.val t)| ≤
          C_q / S * d * t ^ (-(3 / 2 : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        calc |boutrouxLinCoeff 1 0 t| * t ^ (-(3 / 2 : ℝ)) * |x.val t - y.val t|
          _ ≤ (C_q * t ^ (-2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right hq_le (Real.rpow_nonneg ht_pos.le _))
              hxy_t (abs_nonneg _) (by positivity)
          _ ≤ (C_q * S⁻¹) * t ^ (-(3 / 2 : ℝ)) * d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_inv hCq_pos.le)
                (Real.rpow_nonneg ht_pos.le _)) hd_nonneg
          _ = C_q / S * d * t ^ (-(3 / 2 : ℝ)) := by ring
      have hpart2 : |boutrouxQuadCoeff t * (t ^ (-(3 / 2 : ℝ))) ^ 2 *
            (x.val t + y.val t) * (x.val t - y.val t)| ≤
          4 * R₀ * C_β / S * d * t ^ (-(3 / 2 : ℝ)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.rpow_pos_of_pos ht_pos _) 2)]
        calc |boutrouxQuadCoeff t| * (t ^ (-(3 / 2 : ℝ))) ^ 2 *
              |x.val t + y.val t| * |x.val t - y.val t|
          _ ≤ (C_β * t ^ (-(1 / 2 : ℝ))) * (t ^ (-(3 / 2 : ℝ))) ^ 2 * (4 * R₀) * d :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_right hβ_le (by positivity))
                hsum_t (abs_nonneg _) (by positivity))
              hxy_t (abs_nonneg _) (by positivity)
          _ = 4 * R₀ * C_β * (t ^ (-2 : ℝ) * t ^ (-(3 / 2 : ℝ))) * d := by
            linear_combination 4 * R₀ * C_β * d * hp_comb
          _ ≤ 4 * R₀ * C_β * (S⁻¹ * t ^ (-(3 / 2 : ℝ))) * d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ht_inv (Real.rpow_nonneg ht_pos.le _))
                (by positivity)) hd_nonneg
          _ = 4 * R₀ * C_β / S * d * t ^ (-(3 / 2 : ℝ)) := by ring
      exact (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp [K_diff]; ring))
    obtain ⟨_, hG_diff_b, _, _⟩ :=
      hyperbolicGreen_props hS_pos (by norm_num : (1 : ℝ) < 3 / 2) (by dsimp [K_diff]; positivity)
        (by linarith : 2 * (3 / 2 : ℝ) ≤ S) ((hg_cont x.val).sub (hg_cont y.val)) hg_diff_bound
    set m := max s S
    have hm_ge : S ≤ m := le_max_right s S
    have hm_pos : 0 < m := hS_pos.trans_le hm_ge
    rw [Real.dist_eq]
    change |F_raw x.val s - F_raw y.val s| ≤ (1 / 3 : ℝ) * d
    dsimp [F_raw]
    rw [← mul_sub, hG_sub x.val y.val m hm_ge, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
    calc m ^ (3 / 2 : ℝ) * |hyperbolicGreen S (fun t ↦ g_of x.val t - g_of y.val t) m|
      _ ≤ m ^ (3 / 2 : ℝ) * (3 / 2 * K_diff * m ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hG_diff_b m hm_ge) (Real.rpow_nonneg hm_pos.le _)
      _ = 3 / 2 * K_diff * (m ^ (3 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ))) := by ring
      _ = (3 / 2 * (C_q / S) + 3 / 2 * (4 * R₀ * C_β / S)) * d := by
        rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        dsimp [K_diff]; ring
      _ ≤ (1 / 6 + 1 / 6) * d := mul_le_mul_of_nonneg_right (add_le_add h1_small h2_small) hd_nonneg
      _ = (1 / 3 : ℝ) * d := by ring
  have h0_mem : (0 : ℝ →ᵇ ℝ) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  obtain ⟨u, hu_mem, hfp, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontract h0_mem (edist_ne_top _ _)
  have hu_eq : T u = u := hfp
  have hu_norm : ‖u‖ ≤ 2 * R₀ := by
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hu_mem
  let w : ℝ → ℝ := hyperbolicGreen S (g_of u)
  obtain ⟨_, _, hw_c2, hw_ode_g⟩ :=
    hyperbolicGreen_props hS_pos (by norm_num : (1 : ℝ) < 3 / 2)
      (by positivity : 0 ≤ C_q / S * ‖u‖ + C_β / S * ‖u‖ ^ 2 + C_f)
      (by linarith : 2 * (3 / 2 : ℝ) ≤ S) (hg_cont u) (hg_bound u)
  have hw_eq_u : ∀ s ≥ S, w s = s ^ (-(3 / 2 : ℝ)) * u s := by
    intro s hs
    have hs_pos : 0 < s := hS_pos.trans_le hs
    have heval : F_raw u s = u s := by
      simpa [T] using congrArg (fun f : ℝ →ᵇ ℝ ↦ f s) hu_eq
    dsimp [F_raw] at heval
    rw [max_eq_left hs] at heval
    calc w s = (s ^ (-(3 / 2 : ℝ)) * s ^ (3 / 2 : ℝ)) * w s := by
          rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = s ^ (-(3 / 2 : ℝ)) * u s := by dsimp [w]; linear_combination s ^ (-(3 / 2 : ℝ)) * heval
  have hw_ode : ∀ s > S, deriv (deriv w) s = 1 * w s + boutrouxNonlinearRHS 1 0 s (w s) := by
    intro s hs
    rw [hw_ode_g s hs, show hyperbolicGreen S (g_of u) s = w s from rfl, one_mul,
      boutrouxNonlinearRHS_eq_decomp 1 0 (hS_pos.trans hs)]
    dsimp [g_of]
    rw [hw_eq_u s hs.le]
  let x₀ := boutrouxInv S
  have hx₀_pos : 0 < x₀ := boutrouxInv_pos hS_pos
  let y : ℝ → ℝ := fun x ↦ painleveIFormalSum 1 0 x + x ^ (-(1 / 8 : ℝ)) * w (boutrouxVar x)
  refine ⟨x₀, hx₀_pos, y, isPainleveIOn_of_boutrouxEq hS_pos hw_c2 hw_ode, ?_⟩
  rw [isBigO_iff]
  let κ_v : ℝ := 4 / 5 * boutrouxScale
  have hκv_pos : 0 < κ_v := by dsimp [κ_v]; have := boutrouxScale_pos; positivity
  refine ⟨2 * R₀ * κ_v ^ (-(3 / 2 : ℝ)), ?_⟩
  filter_upwards [eventually_gt_atTop x₀] with x hx
  have hx_pos : 0 < x := hx₀_pos.trans hx
  have hs_gt : S < boutrouxVar x := by
    have := boutrouxVar_lt_boutrouxVar hx₀_pos.le hx
    rwa [boutrouxVar_boutrouxInv hS_pos.le] at this
  have hy_sub : y x - Real.sqrt (x / 6) = x ^ (-(1 / 8 : ℝ)) * w (boutrouxVar x) := by
    dsimp [y]
    rw [painleveIFormalSum_def, Finset.range_one, Finset.sum_singleton,
      painleveIBranchTerm_zero 1 hx_pos, one_mul, add_sub_cancel_left]
  have hs_rpow : (boutrouxVar x) ^ (-(3 / 2 : ℝ)) =
      κ_v ^ (-(3 / 2 : ℝ)) * x ^ ((5 / 4 : ℝ) * -(3 / 2 : ℝ)) := by
    rw [boutrouxVar_def,
      show 4 / 5 * boutrouxScale * x ^ (5 / 4 : ℝ) = κ_v * x ^ (5 / 4 : ℝ) from rfl,
      Real.mul_rpow hκv_pos.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
  have hu_at : |u (boutrouxVar x)| ≤ 2 * R₀ :=
    le_trans (by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm (boutrouxVar x)) hu_norm
  have hpow_eq : x ^ (-(1 / 8 : ℝ)) * x ^ ((5 / 4 : ℝ) * -(3 / 2 : ℝ)) = x ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; congr 1; norm_num
  rw [hy_sub, Real.norm_eq_abs, Real.norm_eq_abs, hw_eq_u (boutrouxVar x) hs_gt.le, hs_rpow,
    abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hκv_pos _), abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  calc x ^ (-(1 / 8 : ℝ)) * (κ_v ^ (-(3 / 2 : ℝ)) * x ^ ((5 / 4 : ℝ) * -(3 / 2 : ℝ)) *
          |u (boutrouxVar x)|)
    _ ≤ x ^ (-(1 / 8 : ℝ)) * (κ_v ^ (-(3 / 2 : ℝ)) * x ^ ((5 / 4 : ℝ) * -(3 / 2 : ℝ)) *
          (2 * R₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_at (by positivity)) (by positivity)
    _ = 2 * R₀ * κ_v ^ (-(3 / 2 : ℝ)) * x ^ (-2 : ℝ) := by
      linear_combination 2 * R₀ * κ_v ^ (-(3 / 2 : ℝ)) * hpow_eq

private lemma not_isLocalMax_of_deriv_zero_of_hasDerivAt_pos {w : ℝ → ℝ} {X R z₀ L : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo X R) (hw_diff : DifferentiableOn ℝ w (Set.Ioo X R))
    (hmax : IsLocalMax w z₀) (hd0 : deriv w z₀ = 0)
    (hd2 : HasDerivAt (deriv w) L z₀) (hL : 0 < L) : False := by
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd2).eventually (lt_mem_nhds hL)
  simp only [hd0, sub_zero, smul_eq_mul, eventually_nhdsWithin_iff] at hslope
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hslope
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hmax
  let δ := min (min (δ₁ / 2) (δ₂ / 2)) ((R - z₀) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith [hz₀.2])
  have hsub_Ioo : Set.Icc z₀ (z₀ + δ) ⊆ Set.Ioo X R := fun u hu ↦
    ⟨by linarith [hz₀.1, hu.1], by
      have : δ ≤ (R - z₀) / 2 := min_le_right _ _
      linarith [hz₀.2, hu.2]⟩
  have hmono : StrictMonoOn w (Set.Icc z₀ (z₀ + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hw_diff.continuousOn.mono hsub_Ioo)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have ht_pos : 0 < u - z₀ := by linarith [hu.1]
        have ht_lt : dist (u - z₀) 0 < δ₁ := by
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
          have : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith [hu.2]
        have hpos_prod := hδ₁ ht_lt ht_pos.ne'
        rw [show z₀ + (u - z₀) = u by ring] at hpos_prod
        exact pos_of_mul_pos_right hpos_prod (inv_nonneg.mpr ht_pos.le))
  have hlt : w z₀ < w (z₀ + δ) :=
    hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hle : w (z₀ + δ) ≤ w z₀ := hδ₂ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    have : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith)
  linarith

/-- **Maximum-principle asymptotic upgrade (Boutroux–Joshi–Kitaev):** every classical Painlevé I
solution $y$ on a right half-line $(x_0, \infty)$ satisfying $y(x) - \sqrt{x / 6} \to 0$ as
$x \to +\infty$ admits the full all-orders positive Poincaré asymptotic expansion
`ODE.HasPainleveIPosExpansion y`. -/
theorem hasPainleveIPosExpansion_of_tendsto_sub_sqrt {x₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsPainleveIOn y (Set.Ioi x₀))
    (hlim : Tendsto (fun x : ℝ ↦ y x - Real.sqrt (x / 6)) atTop (𝓝 0)) :
    HasPainleveIPosExpansion y := by
  suffices hposN : ∀ N : ℕ, 1 ≤ N →
      IsBigO atTop (fun x : ℝ ↦ y x - painleveIFormalSum 1 N x)
        (fun x : ℝ ↦ x ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) by
    rw [hasPainleveIPosExpansion_iff]
    intro N
    simp_rw [← painleveIFormalSum_one_eq]
    rcases eq_or_ne N 0 with rfl | hN0
    · have h1 := hposN 1 le_rfl
      have h1_w : IsBigO atTop (fun x : ℝ ↦ y x - painleveIFormalSum 1 1 x)
          (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
        refine h1.trans (isBigO_iff.mpr ⟨1, ?_⟩)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
        exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; norm_num)
      have hterm1 : IsBigO atTop (painleveIBranchTerm 1 1) (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
        refine isBigO_iff.mpr ⟨1 / 48, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [painleveIBranchTerm_one_eq_posTerm, painleveIPosTerm_one, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num),
          abs_of_pos (Real.rpow_pos_of_pos hx _)]
      have hsum := h1_w.add hterm1
      rw [show -((5 * ((0 + 1 : ℕ) : ℝ) - 1) / 2) = (-2 : ℝ) by push_cast; norm_num]
      refine hsum.congr_left fun x ↦ ?_
      rw [painleveIFormalSum_def, painleveIFormalSum_def, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton]
      ring
    · exact hposN N (Nat.pos_of_ne_zero hN0)
  intro N _hN
  let γ : ℝ := (5 * ((N + 1 : ℕ) : ℝ) - 1) / 2
  have hγ_pos : 0 < γ := by
    dsimp [γ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨C_res, hCres_pos, hCres⟩ :=
    exists_abs_painleveIFormalResidual_le (by norm_num : (1 : ℝ) ^ 2 = 1) N
  obtain ⟨D_tail, _hDtail_nonneg, hDtail⟩ := exists_abs_painleveIFormalTail_le 1 N
  let rN : ℝ → ℝ := fun x ↦ y x - painleveIFormalSum 1 N x
  have htail_lim : Tendsto (fun x : ℝ ↦ painleveIFormalSum 1 N x - 1 * Real.sqrt (x / 6))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ D_tail * x ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs]; exact hDtail x hx
  have hrN_lim : Tendsto rN atTop (𝓝 0) := by
    simpa [rN, one_mul] using hlim.sub htail_lim
  obtain ⟨X_y, hXy⟩ := eventually_atTop.mp <|
    (Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)).and
      (Metric.tendsto_nhds.mp htail_lim (1 / 2) (by norm_num))
  let X : ℝ := max (max (x₀ + 1) 6) (max X_y (γ * (γ + 1) + 1))
  have hX_x₀1 : x₀ + 1 ≤ X := (le_max_left _ _).trans (le_max_left _ _)
  have hX_gt_x₀ : x₀ < X := by linarith
  have hX_ge6 : 6 ≤ X := (le_max_right _ _).trans (le_max_left _ _)
  have hX_ge1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hX_Xy : X_y ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hX_γ : γ * (γ + 1) + 1 ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  let A : ℝ := max (C_res + 1) (|rN X| * X ^ γ + 1)
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsign_bound : ∀ σ_s : ℝ, σ_s ^ 2 = 1 → ∀ ε > 0, ∀ x ≥ X,
      σ_s * rN x ≤ A * x ^ (-γ) + ε := by
    intro σ_s hσ_s ε hε x₁ hx₁
    by_contra hlt_not
    push Not at hlt_not
    let φ : ℝ → ℝ := fun z ↦ A * z ^ (-γ) + ε
    let w : ℝ → ℝ := fun z ↦ σ_s * rN z - φ z
    have hw_X : w X < 0 := by
      dsimp [w, φ]
      have habs_s : |σ_s| = 1 := sq_eq_one_iff.mp hσ_s |>.elim (fun h ↦ by rw [h]; norm_num)
        (fun h ↦ by rw [h]; norm_num)
      have hsr : σ_s * rN X ≤ |rN X| := by
        calc σ_s * rN X ≤ |σ_s * rN X| := le_abs_self _
          _ = |rN X| := by rw [abs_mul, habs_s, one_mul]
      have hAX : |rN X| * X ^ γ + 1 ≤ A := le_max_right _ _
      have hrp_cancel : X ^ γ * X ^ (-γ) = 1 := by
        rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero]
      have hlt_A : |rN X| < A * X ^ (-γ) := by
        have hpos_neg : 0 < X ^ (-γ) := Real.rpow_pos_of_pos hX_pos _
        have hmul := mul_lt_mul_of_pos_right (by linarith : |rN X| * X ^ γ < A) hpos_neg
        rwa [mul_assoc, hrp_cancel, mul_one] at hmul
      linarith
    have hw_lim : Tendsto w atTop (𝓝 (-ε)) := by
      have h1 : Tendsto (fun z ↦ σ_s * rN z) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hrN_lim
      have h2 : Tendsto φ atTop (𝓝 ε) := by
        dsimp [φ]
        simpa only [mul_zero, zero_add] using
          (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hγ_pos)).add tendsto_const_nhds
      simpa only [zero_sub] using h1.sub h2
    obtain ⟨R_top, hR_top⟩ :=
      eventually_atTop.mp (hw_lim.eventually (Iio_mem_nhds (by linarith : -ε < 0)))
    let R : ℝ := max (x₁ + 1) R_top
    have hx₁_lt_R : x₁ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hX_lt_R : X < R := hx₁.trans_lt hx₁_lt_R
    have hw_R : w R < 0 := hR_top R (le_max_right _ _)
    have hw_c2 : ContDiffOn ℝ 2 w (Set.Ioo (X - 1 / 2) (R + 1)) := by
      have hsub_x₀ : Set.Ioo (X - 1 / 2) (R + 1) ⊆ Set.Ioi x₀ :=
        fun z hz ↦ by rw [Set.mem_Ioi]; linarith [(Set.mem_Ioo.mp hz).1]
      have hsub_0 : Set.Ioo (X - 1 / 2) (R + 1) ⊆ Set.Ioi 0 :=
        fun z hz ↦ by rw [Set.mem_Ioi]; linarith [(Set.mem_Ioo.mp hz).1]
      have hrN_c2 : ContDiffOn ℝ 2 rN (Set.Ioo (X - 1 / 2) (R + 1)) :=
        (hy.contDiffOn.mono hsub_x₀).sub
          ((contDiffOn_painleveIFormalSum 1 N).mono hsub_0 |>.of_le le_top)
      have hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioo (X - 1 / 2) (R + 1)) :=
        (contDiffOn_const.mul fun z hz ↦
          (ContDiffAt.rpow_const_of_ne contDiffAt_id (hsub_0 hz).ne').contDiffWithinAt).add
          contDiffOn_const
      exact (contDiffOn_const.mul hrN_c2).sub hφ_c2
    have hsub_Icc : Set.Icc X R ⊆ Set.Ioo (X - 1 / 2) (R + 1) :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hX_lt_R.le) (hw_c2.continuousOn.mono hsub_Icc)
    have hw_z₀_pos : 0 < w z₀ := by
      have h1 : w x₁ ≤ w z₀ := hz₀_max ⟨hx₁, hx₁_lt_R.le⟩
      dsimp [w, φ] at hlt_not ⊢; linarith
    have hz₀_Ioo : z₀ ∈ Set.Ioo X R := by
      refine ⟨lt_of_le_of_ne hz₀_mem.1 ?_, lt_of_le_of_ne hz₀_mem.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    have hloc : IsLocalMax w z₀ :=
      hz₀_max.isLocalMax (Icc_mem_nhds hz₀_Ioo.1 hz₀_Ioo.2)
    have hd0 : deriv w z₀ = 0 := hloc.deriv_eq_zero
    have hz₀_ge_X : X ≤ z₀ := hz₀_Ioo.1.le
    have hz₀_pos : 0 < z₀ := hX_pos.trans_le hz₀_ge_X
    have hz₀_ge1 : 1 ≤ z₀ := hX_ge1.trans hz₀_ge_X
    have hQ_ge : 2 * z₀ ^ (1 / 2 : ℝ) ≤ 6 * (y z₀ + painleveIFormalSum 1 N z₀) := by
      obtain ⟨hy_d, hsum_d⟩ := hXy z₀ (hX_Xy.trans hz₀_ge_X)
      rw [Real.dist_eq, sub_zero] at hy_d hsum_d
      rw [one_mul] at hsum_d
      have hsq_ge1 : 1 ≤ Real.sqrt (z₀ / 6) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hy_lo : 1 / 2 * Real.sqrt (z₀ / 6) ≤ y z₀ := by
        linarith [(abs_lt.mp hy_d).1]
      have hsum_lo : 1 / 2 * Real.sqrt (z₀ / 6) ≤ painleveIFormalSum 1 N z₀ := by
        linarith [(abs_lt.mp hsum_d).1]
      have h6_gt2 : (2 : ℝ) ≤ Real.sqrt 6 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h6sq : 6 * Real.sqrt (z₀ / 6) = Real.sqrt 6 * z₀ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_div hz₀_pos.le, Real.sqrt_eq_rpow z₀]
        have : Real.sqrt 6 ≠ 0 := by positivity
        field_simp
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      calc 2 * z₀ ^ (1 / 2 : ℝ)
        _ ≤ Real.sqrt 6 * z₀ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h6_gt2 (Real.rpow_nonneg hz₀_pos.le _)
        _ = 6 * Real.sqrt (z₀ / 6) := h6sq.symm
        _ ≤ 6 * (y z₀ + painleveIFormalSum 1 N z₀) := by linarith
    have hw_d2_val : HasDerivAt (deriv w)
        (σ_s * (6 * (y z₀ + painleveIFormalSum 1 N z₀) * rN z₀ -
            painleveIFormalResidual 1 N z₀) -
          A * γ * (γ + 1) * z₀ ^ (-γ - 2)) z₀ := by
      have heq_w' : deriv w =ᶠ[𝓝 z₀] fun u ↦
          σ_s * (deriv y u - deriv (painleveIFormalSum 1 N) u) -
            A * (-γ * u ^ (-γ - 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz₀_Ioo] with u hu
        have hu_x₀ : x₀ < u := hX_gt_x₀.trans hu.1
        have hu_pos : 0 < u := hX_pos.trans hu.1
        have hdu_y := hy.differentiableAt hu_x₀ |>.hasDerivAt
        have hdu_s := ((contDiffOn_painleveIFormalSum 1 N).contDiffAt
          (isOpen_Ioi.mem_nhds hu_pos)).differentiableAt
          (by simp : (⊤ : WithTop ℕ∞) ≠ 0) |>.hasDerivAt
        have hdu_φ := ((Real.hasDerivAt_rpow_const (x := u) (p := -γ)
          (Or.inl hu_pos.ne')).const_mul A).add_const ε
        have hdu_w : HasDerivAt w
            (σ_s * (deriv y u - deriv (painleveIFormalSum 1 N) u) -
              A * (-γ * u ^ (-γ - 1))) u :=
          (((hdu_y.sub hdu_s).const_mul σ_s).sub hdu_φ).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        exact hdu_w.deriv
      have hz_x₀ : x₀ < z₀ := hX_gt_x₀.trans hz₀_Ioo.1
      have hd_y' := hy.differentiableAt_deriv hz_x₀ |>.hasDerivAt
      have hd_s' := (((contDiffOn_painleveIFormalSum 1 N).deriv_of_isOpen isOpen_Ioi
        le_top).contDiffAt (isOpen_Ioi.mem_nhds hz₀_pos)).differentiableAt one_ne_zero |>.hasDerivAt
      have hd_φ' := ((Real.hasDerivAt_rpow_const (x := z₀) (p := -γ - 1)
        (Or.inl hz₀_pos.ne')).const_mul (-γ)).const_mul A
      refine ((((hd_y'.sub hd_s').const_mul σ_s).sub hd_φ').congr_of_eventuallyEq
        heq_w').congr_deriv ?_
      rw [hy.deriv_deriv_eq hz_x₀, painleveIFormalResidual_def,
        show -γ - 1 - 1 = -γ - 2 by ring]
      dsimp [rN]
      ring
    have hL_pos : 0 < σ_s * (6 * (y z₀ + painleveIFormalSum 1 N z₀) * rN z₀ -
          painleveIFormalResidual 1 N z₀) - A * γ * (γ + 1) * z₀ ^ (-γ - 2) := by
      let Q := 6 * (y z₀ + painleveIFormalSum 1 N z₀)
      have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_ge
      have hsr_eq : σ_s * rN z₀ = w z₀ + A * z₀ ^ (-γ) + ε := by dsimp [w, φ]; ring
      have hres_le : -(σ_s * painleveIFormalResidual 1 N z₀) ≥
          -(C_res * z₀ ^ (-γ + 1 / 2)) := by
        have habs_s : |σ_s| = 1 := sq_eq_one_iff.mp hσ_s |>.elim (fun h ↦ by rw [h]; norm_num)
          (fun h ↦ by rw [h]; norm_num)
        have h1 : |σ_s * painleveIFormalResidual 1 N z₀| ≤ C_res * z₀ ^ (-γ + 1 / 2) := by
          rw [abs_mul, habs_s, one_mul,
            show -γ + 1 / 2 = -((5 * (N : ℝ) + 3) / 2) by dsimp [γ]; push_cast; ring]
          exact hCres z₀ hz₀_ge1
        linarith [(abs_le.mp h1).2]
      have hγ_rpow : γ * (γ + 1) * z₀ ^ (-γ - 2) ≤ z₀ ^ (-γ + 1 / 2) := by
        have hz52 : γ * (γ + 1) ≤ z₀ ^ (5 / 2 : ℝ) := by
          calc γ * (γ + 1) ≤ z₀ := by linarith [hX_γ]
            _ = z₀ ^ (1 : ℝ) := (Real.rpow_one z₀).symm
            _ ≤ z₀ ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz₀_ge1 (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hz52 (Real.rpow_nonneg hz₀_pos.le (-γ - 2))
        rwa [← Real.rpow_add hz₀_pos, show (5 / 2 : ℝ) + (-γ - 2) = -γ + 1 / 2 by ring] at hmul
      have hQA : 2 * A * z₀ ^ (-γ + 1 / 2) ≤ Q * (A * z₀ ^ (-γ)) := by
        have hmul := mul_le_mul_of_nonneg_right hQ_ge
          (mul_nonneg hA_pos.le (Real.rpow_nonneg hz₀_pos.le (-γ)))
        have hexp : 2 * z₀ ^ (1 / 2 : ℝ) * (A * z₀ ^ (-γ)) = 2 * A * z₀ ^ (-γ + 1 / 2) := by
          calc 2 * z₀ ^ (1 / 2 : ℝ) * (A * z₀ ^ (-γ))
            _ = 2 * A * (z₀ ^ (1 / 2 : ℝ) * z₀ ^ (-γ)) := by ring
            _ = 2 * A * z₀ ^ (-γ + 1 / 2) := by
              rw [← Real.rpow_add hz₀_pos, show (1 / 2 : ℝ) + -γ = -γ + 1 / 2 by ring]
        rwa [hexp] at hmul
      have hA_Cres : C_res + 1 ≤ A := le_max_left _ _
      have hz_pos_rp : 0 < z₀ ^ (-γ + 1 / 2) := Real.rpow_pos_of_pos hz₀_pos _
      have hdecomp : σ_s * (Q * rN z₀ - painleveIFormalResidual 1 N z₀) -
            A * γ * (γ + 1) * z₀ ^ (-γ - 2) =
          Q * w z₀ + Q * ε + Q * (A * z₀ ^ (-γ)) - σ_s * painleveIFormalResidual 1 N z₀ -
            A * (γ * (γ + 1) * z₀ ^ (-γ - 2)) := by
        linear_combination Q * hsr_eq
      rw [hdecomp]
      have hQw : 0 < Q * w z₀ := mul_pos hQ_pos hw_z₀_pos
      have hQε : 0 < Q * ε := mul_pos hQ_pos hε
      nlinarith
    exact not_isLocalMax_of_deriv_zero_of_hasDerivAt_pos hz₀_Ioo
      (hw_c2.differentiableOn (by norm_num) |>.mono
        (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩))
      hloc hd0 hw_d2_val hL_pos
  rw [isBigO_iff]
  refine ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop X] with x hx
  have hx_pos : 0 < x := hX_pos.trans_le hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h : -rN x ≤ A * x ^ (-γ) := le_of_forall_pos_lt_add fun ε hε ↦ by
      have hle := hsign_bound (-1) (by norm_num) (ε / 2) (by linarith) x hx
      linarith
    dsimp [rN, γ] at h
    linarith
  · exact le_of_forall_pos_lt_add fun ε hε ↦ by
      have hle := hsign_bound 1 (by norm_num) (ε / 2) (by linarith) x hx
      dsimp [rN, γ] at hle
      linarith

end PositiveBranch

end ODE

end
