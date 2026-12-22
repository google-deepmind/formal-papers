module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Lelong Numbers and Riemann's Removable Singularity Theorem for Subharmonic Functions

This module defines the pointwise Lelong number (`Complex.lelongNumber`) of an `EReal`-valued
function on a normed additive commutative group `V` (in particular, any complex normed space) and
proves Riemann's removable singularity theorem for subharmonic functions on punctured open discs in
`ℂ`, together with quadratic and logarithmic witnesses.

1. **Lelong number (`Complex.lelongNumber`)**: for `u : V → EReal` and `z₀ : V`, defines
   `lelongNumber u z₀ := Filter.liminf (fun z ↦ u z / (Real.log ‖z - z₀‖ : EReal)) (𝓝[≠] z₀)`.
   Establishes congruence on punctured neighborhoods, order reversal under eventual pointwise
   inequalities (from division by negative `log ‖z - z₀‖`), positive real homogeneity,
   nonnegativity for locally upper-bounded and plurisubharmonic functions, vanishing for locally
   bounded or convergent real-valued functions in nontrivial complex normed spaces, and exact
   evaluation on the model poles `log ‖z - z₀‖` and `c * log ‖z - z₀‖` (`0 < c`).
2. **Riemann's removable singularity theorem on punctured discs in `ℂ`**: proves that every
   `EReal`-valued plurisubharmonic function on `Metric.ball z₀ R \ {z₀}` that is locally bounded
   above on a punctured neighborhood of `z₀` extends plurisubharmonically across `z₀` via
   `Filter.limsup u (𝓝[≠] z₀)`. Specializes to real-valued functions with a finite punctured limit
   `Tendsto u (𝓝[≠] z₀) (𝓝 L)` (yielding continuity at `z₀`, plurisubharmonicity on
   `Metric.ball z₀ R`, and vanishing Lelong number at `z₀` with no continuity assumption away from
   `z₀`, and global continuity on `Metric.ball z₀ R` when `u` is continuous on the punctured disc).
3. **Positive and negative witnesses on `ℂ`**: `z ↦ ‖z‖ ^ 2` extends continuously and
   subharmonically across `0` with Lelong number `0`, whereas `z ↦ Real.log ‖z‖` is subharmonic on
   `ℂ \ {0}` with Lelong number `1 ≠ 0` at `0` and admits no finite punctured limit at `0`.

## Main declarations

* `Complex.lelongNumber`, `Complex.lelongNumber_def`, `Complex.lelongNumber_congr_eventuallyEq`,
  `Complex.lelongNumber_anti_of_eventually_le`, `Complex.lelongNumber_const_mul`,
  `Complex.lelongNumber_coe_eq_zero_of_isBounded`, `Complex.lelongNumber_coe_eq_zero_of_tendsto`,
  `Complex.lelongNumber_nonneg_of_eventually_le`,
  `Complex.IsPlurisubharmonicOn.lelongNumber_nonneg`, `Complex.lelongNumber_log_norm`,
  `Complex.lelongNumber_const_mul_log_norm`: definition, basic calculus, vanishing criteria, and
  logarithmic pole evaluation of the Lelong number.
* `Complex.isPlurisubharmonicOn_of_harmonicOnNhd`,
  `Complex.isPlurisubharmonicOn_ball_of_punctured_bddAbove`,
  `Complex.isPlurisubharmonicOn_ball_of_punctured_tendsto`,
  `Complex.continuousOn_update_ball_of_punctured_tendsto`,
  `Complex.isPlurisubharmonicOn_ball_of_continuousOn_punctured_tendsto`: plurisubharmonicity of
  planar harmonic functions and Riemann's removable singularity theorem for subharmonic functions
  on punctured discs in `ℂ`.
* `Complex.norm_sq_isPlurisubharmonicOn_ball_and_lelongNumber_zero`,
  `Complex.log_norm_lelongNumber_zero_eq_one`: positive quadratic and negative logarithmic
  witnesses on `ℂ`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Complex

/-! ### Lelong numbers on normed spaces -/

section LelongBasic

variable {V : Type*} [NormedAddCommGroup V]

private lemma eventually_log_norm_sub_neg (z₀ : V) :
    ∀ᶠ z in 𝓝[≠] z₀, Real.log ‖z - z₀‖ < 0 := by
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z₀ zero_lt_one), self_mem_nhdsWithin]
    with z hz hne
  exact Real.log_neg (norm_pos_iff.2 (sub_ne_zero.2 hne))
    (by simpa [mem_ball, dist_eq_norm] using hz)

private lemma tendsto_log_norm_sub_atBot (z₀ : V) :
    Tendsto (fun z : V ↦ Real.log ‖z - z₀‖) (𝓝[≠] z₀) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · have hcont : Continuous (fun z : V ↦ ‖z - z₀‖) := by fun_prop
    simpa using (hcont.tendsto z₀).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hne using norm_pos_iff.2 (sub_ne_zero.2 hne)

/-- The **Lelong number** of an extended-real function `u : V → EReal` at a point `z₀ ∈ V`, defined
as the punctured lower limit `liminf_{z → z₀, z ≠ z₀} u z / log ‖z - z₀‖`. -/
noncomputable def lelongNumber (u : V → EReal) (z₀ : V) : EReal :=
  Filter.liminf (fun z ↦ u z / (Real.log ‖z - z₀‖ : EReal)) (𝓝[≠] z₀)

/-- Explicit unfolding of `Complex.lelongNumber`. -/
theorem lelongNumber_def (u : V → EReal) (z₀ : V) :
    lelongNumber u z₀ =
      Filter.liminf (fun z ↦ u z / (Real.log ‖z - z₀‖ : EReal)) (𝓝[≠] z₀) :=
  rfl

/-- Functions agreeing on a punctured neighborhood of `z₀` have the same Lelong number at `z₀`. -/
theorem lelongNumber_congr_eventuallyEq {u₁ u₂ : V → EReal} {z₀ : V}
    (h : u₁ =ᶠ[𝓝[≠] z₀] u₂) :
    lelongNumber u₁ z₀ = lelongNumber u₂ z₀ :=
  Filter.liminf_congr (h.mono fun _ hz ↦ by simp only [hz])

/-- The Lelong number is antitone under eventual pointwise inequalities on a punctured neighborhood
of `z₀`, because dividing by `log ‖z - z₀‖ < 0` reverses order on `EReal`. -/
theorem lelongNumber_anti_of_eventually_le {u₁ u₂ : V → EReal} {z₀ : V}
    (h : u₁ ≤ᶠ[𝓝[≠] z₀] u₂) :
    lelongNumber u₂ z₀ ≤ lelongNumber u₁ z₀ := by
  refine Filter.liminf_le_liminf ?_
  filter_upwards [h, eventually_log_norm_sub_neg z₀] with z hle hlog
  exact EReal.div_le_div_right_of_nonpos (EReal.coe_nonpos.2 hlog.le) hle

/-- Scaling `u` by a positive real constant `0 < c` scales its Lelong number at `z₀` by `c`. -/
theorem lelongNumber_const_mul (u : V → EReal) (z₀ : V) {c : ℝ} (hc : 0 < c) :
    lelongNumber (fun z ↦ (c : EReal) * u z) z₀ = (c : EReal) * lelongNumber u z₀ := by
  simp_rw [lelongNumber_def, ← EReal.mul_div]
  rcases (𝓝[≠] z₀).eq_or_neBot with hbot | _
  · rw [hbot, Filter.liminf_bot, Filter.liminf_bot, EReal.coe_mul_top_of_pos hc]
  · exact EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)

end LelongBasic

section LelongNormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma nhdsWithin_compl_singleton_neBot [Nontrivial V] (z₀ : V) :
    (𝓝[≠] z₀).NeBot := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  have hr : 0 < ε / (2 * ‖v‖) := div_pos hε (mul_pos two_pos (norm_pos_iff.2 hv))
  refine ⟨z₀ + ((ε / (2 * ‖v‖) : ℝ) : ℂ) • v, ?_, ?_⟩
  · intro heq
    have h0 : ((ε / (2 * ‖v‖) : ℝ) : ℂ) • v = 0 := by simpa using sub_eq_zero.2 heq
    rcases smul_eq_zero.1 h0 with h1 | h2
    · exact hr.ne' (Complex.ofReal_eq_zero.1 h1)
    · exact hv h2
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    have hmul : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [(norm_pos_iff.2 hv).ne']
    linarith

/-- If `u : V → ℝ` is locally bounded on a punctured neighborhood of `z₀` in a nontrivial complex
normed space `V`, then its Lelong number at `z₀` vanishes. -/
theorem lelongNumber_coe_eq_zero_of_isBounded [Nontrivial V] {u : V → ℝ} {z₀ : V}
    (hbdd : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] z₀, |u z| ≤ C) :
    lelongNumber (fun z ↦ (u z : EReal)) z₀ = 0 := by
  have : (𝓝[≠] z₀).NeBot := nhdsWithin_compl_singleton_neBot z₀
  obtain ⟨C, hC⟩ := hbdd
  have hlog_inv : Tendsto (fun z : V ↦ (Real.log ‖z - z₀‖)⁻¹) (𝓝[≠] z₀) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp (tendsto_log_norm_sub_atBot z₀)
  have hmaj : Tendsto (fun z : V ↦ |C| * |Real.log ‖z - z₀‖|⁻¹) (𝓝[≠] z₀) (𝓝 0) := by
    have habs : Tendsto (fun z : V ↦ |Real.log ‖z - z₀‖|⁻¹) (𝓝[≠] z₀) (𝓝 0) := by
      simpa only [abs_inv, abs_zero] using hlog_inv.abs
    simpa only [mul_zero] using habs.const_mul |C|
  have hquot : Tendsto (fun z : V ↦ u z / Real.log ‖z - z₀‖) (𝓝[≠] z₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [hC] with z hz
    rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self C)) (inv_nonneg.2 (abs_nonneg _))
  have hquot_ereal :
      Tendsto (fun z : V ↦ (u z : EReal) / (Real.log ‖z - z₀‖ : EReal)) (𝓝[≠] z₀) (𝓝 0) := by
    simpa only [EReal.coe_div, EReal.coe_zero] using EReal.tendsto_coe.2 hquot
  exact hquot_ereal.liminf_eq

/-- If `u : V → ℝ` converges to a finite real limit along `𝓝[≠] z₀` in a nontrivial complex normed
space `V`, then its Lelong number at `z₀` vanishes. -/
theorem lelongNumber_coe_eq_zero_of_tendsto [Nontrivial V] {u : V → ℝ} {z₀ : V} {L : ℝ}
    (htend : Tendsto u (𝓝[≠] z₀) (𝓝 L)) :
    lelongNumber (fun z ↦ (u z : EReal)) z₀ = 0 := by
  refine lelongNumber_coe_eq_zero_of_isBounded ⟨|L| + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 htend 1 zero_lt_one] with z hz
  rw [Real.dist_eq] at hz
  have htri : |u z| ≤ |u z - L| + |L| := by simpa [sub_add_cancel] using abs_add_le (u z - L) L
  linarith

/-- If `u : V → EReal` is locally bounded above on a punctured neighborhood of `z₀` in a nontrivial
complex normed space `V`, then its Lelong number at `z₀` is nonnegative. -/
theorem lelongNumber_nonneg_of_eventually_le [Nontrivial V] {u : V → EReal} {z₀ : V}
    (hbdd : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] z₀, u z ≤ (C : EReal)) :
    0 ≤ lelongNumber u z₀ := by
  obtain ⟨C, hC⟩ := hbdd
  have h0 : lelongNumber (fun _ : V ↦ (C : EReal)) z₀ = 0 :=
    lelongNumber_coe_eq_zero_of_isBounded ⟨|C|, Eventually.of_forall fun _ ↦ le_rfl⟩
  exact h0 ▸ lelongNumber_anti_of_eventually_le hC

/-- A plurisubharmonic function on a neighborhood of `z₀` in a nontrivial complex normed space `V`
has nonnegative Lelong number at `z₀`. -/
theorem IsPlurisubharmonicOn.lelongNumber_nonneg [Nontrivial V] {u : V → EReal} {U : Set V}
    (hu : IsPlurisubharmonicOn u U) {z₀ : V} (hz₀ : U ∈ 𝓝 z₀) :
    0 ≤ lelongNumber u z₀ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, u z₀ < (C : EReal) := by
    rcases eq_bot_or_bot_lt (u z₀) with hbot | hbot
    · exact ⟨0, hbot.symm ▸ EReal.bot_lt_coe 0⟩
    · lift u z₀ to ℝ using ⟨hu.ne_top (mem_of_mem_nhds hz₀), hbot.ne'⟩ with r
      exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (lt_add_one r)⟩
  refine lelongNumber_nonneg_of_eventually_le ⟨C, ?_⟩
  have husc := hu.upperSemicontinuousOn z₀ (mem_of_mem_nhds hz₀) (C : EReal) hC
  rw [nhdsWithin_eq_nhds.2 hz₀] at husc
  exact (husc.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le

/-- In a nontrivial complex normed space `V`, `z ↦ Real.log ‖z - z₀‖` has Lelong number `1` at
`z₀`. -/
theorem lelongNumber_log_norm [Nontrivial V] (z₀ : V) :
    lelongNumber (fun z ↦ (Real.log ‖z - z₀‖ : EReal)) z₀ = 1 := by
  have : (𝓝[≠] z₀).NeBot := nhdsWithin_compl_singleton_neBot z₀
  have hev : (fun z : V ↦ (Real.log ‖z - z₀‖ : EReal) / (Real.log ‖z - z₀‖ : EReal)) =ᶠ[𝓝[≠] z₀]
      fun _ ↦ (1 : EReal) := by
    filter_upwards [eventually_log_norm_sub_neg z₀] with z hlog
    rw [← EReal.coe_div, div_self hlog.ne, EReal.coe_one]
  rw [lelongNumber_def, Filter.liminf_congr hev, Filter.liminf_const]

/-- For `0 < c` in a nontrivial complex normed space `V`, `z ↦ c * Real.log ‖z - z₀‖` has Lelong
number `c` at `z₀`. -/
theorem lelongNumber_const_mul_log_norm [Nontrivial V] (z₀ : V) {c : ℝ} (hc : 0 < c) :
    lelongNumber (fun z ↦ ((c * Real.log ‖z - z₀‖ : ℝ) : EReal)) z₀ = (c : EReal) := by
  simp_rw [EReal.coe_mul]
  rw [lelongNumber_const_mul _ z₀ hc, lelongNumber_log_norm z₀, mul_one]

end LelongNormedSpace

/-! ### Riemann's removable singularity theorem on punctured discs in `ℂ` -/

section RemovableSingularity

private lemma circleAverage_affine_eq {f : ℂ → ℝ} (w v : ℂ) :
    Real.circleAverage (fun ζ ↦ f (w + ζ • v)) 0 1 = Real.circleAverage f w ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Real.circleAverage_const]
  · rw [Real.circleAverage_def, Real.circleAverage_eq_integral_add (Complex.arg v)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
    rw [← mul_assoc, mul_comm (Complex.exp (θ * I)) (‖v‖ : ℂ), mul_assoc, ← Complex.exp_add,
      ← add_mul]
    simp

/-- Every real-valued function harmonic on an open neighborhood of each point of `U ⊆ ℂ` is
plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_of_harmonicOnNhd {h : ℂ → ℝ} {U : Set ℂ}
    (hh : InnerProductSpace.HarmonicOnNhd h U) :
    IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hh.continuousOn).2 fun w _ v hD ↦ ?_
  rw [circleAverage_affine_eq w v]
  have hcb : closedBall w |‖v‖| ⊆ U := by
    rw [abs_of_nonneg (norm_nonneg v)]
    intro y hy
    rcases eq_or_ne v 0 with rfl | hv
    · have hyw : y = w := by simpa [mem_closedBall, dist_eq_norm] using hy
      exact hyw ▸ hD ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    · refine hD ⟨(y - w) / v, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 hv)]
        simpa [mem_closedBall, dist_eq_norm] using hy
      · dsimp only
        rw [smul_eq_mul, div_mul_cancel₀ _ hv, add_sub_cancel]
  exact (InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hh.mono hcb)).ge

private lemma exists_planarPoissonExtension {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 1) ∧
      InnerProductSpace.HarmonicOnNhd P (ball 0 1) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ) ∧
      P 0 = Real.circleAverage g 0 1 := by
  classical
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral g 0 1) g
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral g 0 1 ζ :=
    fun ζ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ := fun ζ hζ ↦ by
    refine piecewise_eq_of_notMem _ _ _ ?_
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]
    exact lt_irrefl 1
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  refine ⟨P, ?_, ?_, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · have hζc : ζ ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
        simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
        exact (mem_ball_zero_iff.1 hζb).ne
      have heq : P =ᶠ[𝓝 ζ] TauCeti.planarPoissonIntegral g 0 1 := by
        filter_upwards [isOpen_ball.mem_nhds hζb] with w hw using hPb w hw
      exact ((hhar ζ hζc).1.continuousAt.congr heq.symm).continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by simpa using hζs)
      simp only [abs_one] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · intro w hw
    have hwc : w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
      simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
      exact (mem_ball_zero_iff.1 hw).ne
    have heq : P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hPb y hy
    exact (InnerProductSpace.harmonicAt_congr_nhds heq).2 (hhar w hwc)
  · rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    simp [poissonKernel_def, show ‖ζ‖ = 1 by simpa using hζ]

private lemma exists_real_upper_bound_of_usc_closedBall {g : ℂ → EReal}
    (hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤)
    (hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1)) :
    ∃ B : ℝ, ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ ≤ (B : EReal) := by
  obtain ⟨ζ₀, hζ₀, hmax⟩ := hg_usc.exists_isMaxOn (nonempty_closedBall.2 zero_le_one)
    (isCompact_closedBall 0 1)
  have hmax_le : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ ≤ g ζ₀ := isMaxOn_iff.1 hmax
  rcases eq_bot_or_bot_lt (g ζ₀) with hbot | hbot
  · exact ⟨0, fun ζ hζ ↦ (hmax_le ζ hζ).trans (hbot.trans_le (by simp))⟩
  · lift g ζ₀ to ℝ using ⟨(hg_top ζ₀ hζ₀).ne, hbot.ne'⟩ with r
    exact ⟨r, hmax_le⟩

private lemma frontier_closedBall_sdiff_ball_subset (ζ₀ : ℂ) (δ : ℝ) :
    frontier (closedBall (0 : ℂ) 1 \ ball ζ₀ δ) ⊆ sphere (0 : ℂ) 1 ∪ sphere ζ₀ δ := by
  intro ζ hζ
  rw [(isClosed_closedBall.sdiff isOpen_ball).frontier_eq] at hζ
  by_contra hnot
  rw [mem_union, not_or] at hnot
  have hζb : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 <|
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 hζ.1.1)
      (by simpa [mem_sphere_zero_iff_norm] using hnot.1)
  have hζ_out : ζ ∈ (closedBall ζ₀ δ)ᶜ := by
    have hge : δ ≤ ‖ζ - ζ₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hζ.1.2
    have hne : ‖ζ - ζ₀‖ ≠ δ := by simpa [mem_sphere, dist_eq_norm] using hnot.2
    simpa [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using lt_of_le_of_ne hge hne.symm
  have hsub : ball (0 : ℂ) 1 ∩ (closedBall ζ₀ δ)ᶜ ⊆ closedBall (0 : ℂ) 1 \ ball ζ₀ δ := fun y hy ↦
    ⟨ball_subset_closedBall hy.1, fun hyb ↦ hy.2 (ball_subset_closedBall hyb)⟩
  exact hζ.2
    (interior_maximal hsub (isOpen_ball.inter isClosed_closedBall.isOpen_compl) ⟨hζb, hζ_out⟩)

private lemma le_poissonExtension_of_punctured_psh
    {g : ℂ → EReal} {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ closedBall (0 : ℂ) 1)
    (hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤)
    (hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1))
    (hg_psh : IsPlurisubharmonicOn g (ball (0 : ℂ) 1 \ {ζ₀}))
    {φ : ℂ → ℝ} (hg_le : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (φ ζ : EReal))
    {P : ℂ → ℝ} (hP_cont : ContinuousOn P (closedBall (0 : ℂ) 1))
    (hP_har : InnerProductSpace.HarmonicOnNhd P (ball (0 : ℂ) 1))
    (hP_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = φ ζ) :
    ∀ w ∈ ball (0 : ℂ) 1 \ {ζ₀}, g w ≤ (P w : EReal) := by
  intro w hw
  rcases eq_bot_or_bot_lt (g w) with hbot | hbot
  · exact hbot.trans_le bot_le
  lift g w to ℝ using ⟨(hg_top w (ball_subset_closedBall hw.1)).ne, hbot.ne'⟩ with rw_val hrw
  rw [EReal.coe_le_coe_iff]
  have hw_ne : w ≠ ζ₀ := hw.2
  have hw_dist_pos : 0 < ‖w - ζ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw_ne)
  have hlog_neg : Real.log (‖w - ζ₀‖ / 3) < 0 := by
    have hlt1 : ‖w - ζ₀‖ / 3 < 1 := by
      linarith [norm_sub_le w ζ₀, mem_ball_zero_iff.1 hw.1, mem_closedBall_zero_iff.1 hζ₀]
    exact Real.log_neg (div_pos hw_dist_pos (by norm_num)) hlt1
  obtain ⟨B_g, hB_g⟩ := exists_real_upper_bound_of_usc_closedBall hg_top hg_usc
  obtain ⟨B_P, hB_P⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hP_cont
  let C : ℝ := max (B_g + B_P) 0
  suffices ∀ ε : ℝ, 0 < ε → rw_val - P w + ε * Real.log (‖w - ζ₀‖ / 3) ≤ 0 by
    by_contra! hlt
    have hε : 0 < (rw_val - P w) / (2 * (-Real.log (‖w - ζ₀‖ / 3))) :=
      div_pos (sub_pos.2 hlt) (mul_pos two_pos (neg_pos.2 hlog_neg))
    have hkey := this _ hε
    have hsimp : (rw_val - P w) / (2 * (-Real.log (‖w - ζ₀‖ / 3))) * Real.log (‖w - ζ₀‖ / 3) =
        -(rw_val - P w) / 2 := by field_simp [hlog_neg.ne]
    linarith
  intro ε hε
  let δ : ℝ := min (‖w - ζ₀‖ / 2) (3 * Real.exp (-C / ε))
  have hδ_pos : 0 < δ := lt_min (half_pos hw_dist_pos) (mul_pos (by norm_num) (Real.exp_pos _))
  have hδ_log : ε * Real.log (δ / 3) ≤ -C := by
    have hle_exp : δ / 3 ≤ Real.exp (-C / ε) := by
      linarith [min_le_right (‖w - ζ₀‖ / 2) (3 * Real.exp (-C / ε))]
    have hlog_le : Real.log (δ / 3) ≤ -C / ε :=
      (Real.log_le_log (div_pos hδ_pos (by norm_num)) hle_exp).trans_eq (Real.log_exp _)
    have hmul := mul_le_mul_of_nonneg_left hlog_le hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  let K : Set ℂ := closedBall (0 : ℂ) 1 \ ball ζ₀ δ
  have hK_closed : IsClosed K := isClosed_closedBall.sdiff isOpen_ball
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hK_closed sdiff_subset
  have hwK : w ∈ K := ⟨ball_subset_closedBall hw.1, by
    have hlt : δ < ‖w - ζ₀‖ := (min_le_left _ _).trans_lt (half_lt_self hw_dist_pos)
    simpa [mem_ball, dist_eq_norm, not_lt] using hlt.le⟩
  have hK_int_sub : interior K ⊆ ball (0 : ℂ) 1 \ {ζ₀} := fun ζ hζ ↦
    ⟨interior_closedBall (0 : ℂ) one_ne_zero ▸ interior_mono sdiff_subset hζ,
      fun heq ↦ (interior_subset hζ).2 (heq ▸ mem_ball_self hδ_pos)⟩
  let b : ℂ → EReal := fun ζ ↦ (ε : EReal) * ENNReal.log (ENNReal.ofReal ‖(ζ - ζ₀) / (3 : ℂ)‖)
  have hb_psh : IsPlurisubharmonicOn b univ :=
    (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      ((differentiableOn_id.sub (differentiableOn_const ζ₀)).div_const (3 : ℂ))).const_mul hε.le
  have hb_eq : ∀ ζ : ℂ, ζ ≠ ζ₀ → b ζ = ((ε * Real.log (‖ζ - ζ₀‖ / 3) : ℝ) : EReal) := fun ζ hne ↦ by
    have hnorm : ‖(ζ - ζ₀) / (3 : ℂ)‖ = ‖ζ - ζ₀‖ / 3 := by simp
    have hpos : 0 < ‖(ζ - ζ₀) / (3 : ℂ)‖ := by
      rw [hnorm]; exact div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) (by norm_num)
    dsimp only [b]
    rw [ENNReal.log_ofReal_of_pos hpos, hnorm, EReal.coe_mul]
  let h : ℂ → EReal := fun ζ ↦ (g ζ + ((-P ζ : ℝ) : EReal)) + b ζ
  have hP_neg_psh : IsPlurisubharmonicOn (fun ζ ↦ ((-P ζ : ℝ) : EReal)) (ball (0 : ℂ) 1) :=
    isPlurisubharmonicOn_of_harmonicOnNhd (fun ζ hζ ↦ (hP_har ζ hζ).neg)
  have hh_psh : IsPlurisubharmonicOn h (interior K) :=
    ((hg_psh.mono hK_int_sub).add (hP_neg_psh.mono (hK_int_sub.trans sdiff_subset))).add
      (hb_psh.mono (subset_univ _))
  have hh_usc : UpperSemicontinuousOn h K := by
    have h1 : UpperSemicontinuousOn (fun ζ ↦ g ζ + ((-P ζ : ℝ) : EReal)) K :=
      (hg_usc.mono sdiff_subset).add'
        (((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
          hP_cont.neg).upperSemicontinuousOn.mono sdiff_subset)
        fun ζ hζ ↦ EReal.continuousAt_add (.inl (hg_top ζ hζ.1).ne) (.inr (EReal.coe_ne_top _))
    exact h1.add' (hb_psh.upperSemicontinuousOn.mono (subset_univ _)) fun ζ hζ ↦
      EReal.continuousAt_add
        (.inl (EReal.add_ne_top (hg_top ζ hζ.1).ne (EReal.coe_ne_top _)))
        (.inr (hb_psh.ne_top (mem_univ ζ)))
  obtain ⟨ζ_star, hζ_fr, hζ_max⟩ := hh_psh.exists_mem_frontier_forall_le hK_comp ⟨w, hwK⟩ hh_usc
  have hζ_K : ζ_star ∈ K := hK_closed.frontier_subset hζ_fr
  have hζ_ne : ζ_star ≠ ζ₀ := fun heq ↦ hζ_K.2 (heq ▸ mem_ball_self hδ_pos)
  have hζ_le_zero : h ζ_star ≤ 0 := by
    rcases frontier_closedBall_sdiff_ball_subset ζ₀ δ hζ_fr with hsph | hsph
    · have h1 : g ζ_star + ((-P ζ_star : ℝ) : EReal) ≤ 0 :=
        (add_le_add (hg_le ζ_star hsph) le_rfl).trans_eq <| by
          rw [hP_sph ζ_star hsph, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      have h2 : b ζ_star ≤ 0 := by
        rw [hb_eq ζ_star hζ_ne, EReal.coe_nonpos]
        have hlt1 : ‖ζ_star - ζ₀‖ / 3 < 1 := by
          linarith [norm_sub_le ζ_star ζ₀, mem_sphere_zero_iff_norm.1 hsph,
            mem_closedBall_zero_iff.1 hζ₀]
        exact mul_nonpos_of_nonneg_of_nonpos hε.le
          (Real.log_nonpos (div_nonneg (norm_nonneg _) (by norm_num)) hlt1.le)
      exact (add_le_add h1 h2).trans_eq (add_zero 0)
    · have hdist : ‖ζ_star - ζ₀‖ = δ := by simpa [mem_sphere, dist_eq_norm] using hsph
      have hP_le : -P ζ_star ≤ B_P :=
        (neg_le_abs (P ζ_star)).trans (by simpa [Real.norm_eq_abs] using hB_P ζ_star hζ_K.1)
      have h1 : g ζ_star + ((-P ζ_star : ℝ) : EReal) ≤ (C : EReal) :=
        (add_le_add (hB_g ζ_star hζ_K.1) (EReal.coe_le_coe_iff.2 hP_le)).trans
          (by rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (le_max_left _ _))
      have h2 : b ζ_star ≤ ((-C : ℝ) : EReal) := by
        rw [hb_eq ζ_star hζ_ne, hdist, EReal.coe_le_coe_iff]; exact hδ_log
      exact (add_le_add h1 h2).trans_eq (by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero])
  have hhw : h w ≤ 0 := (hζ_max w hwK).trans hζ_le_zero
  have hhw_eq : h w = ((rw_val - P w + ε * Real.log (‖w - ζ₀‖ / 3) : ℝ) : EReal) := by
    simp only [h, ← hrw, hb_eq w hw_ne, ← EReal.coe_add, sub_eq_add_neg]
  rwa [hhw_eq, EReal.coe_nonpos] at hhw

private lemma exists_antitone_continuous_approx_of_usc {K : Set ℂ} (hne : K.Nonempty)
    {g : ℂ → EReal} (hg_usc : UpperSemicontinuousOn g K) {M : ℝ}
    (hg_le : ∀ ζ ∈ K, g ζ ≤ (M : EReal)) :
    ∃ φ : ℕ → ℂ → ℝ,
      (∀ n, Continuous (φ n)) ∧
      (∀ n ζ, φ (n + 1) ζ ≤ φ n ζ) ∧
      (∀ n, ∀ ζ ∈ K, g ζ ≤ (φ n ζ : EReal) ∧ φ n ζ ≤ M) ∧
      (∀ ζ ∈ K, ⨅ n, (φ n ζ : EReal) = g ζ) := by
  let g_trunc : ℕ → ℂ → ℝ := fun n η ↦ (max (g η) (((M - (n : ℝ) : ℝ) : EReal))).toReal
  have hgt_coe : ∀ n, ∀ η ∈ K,
      (g_trunc n η : EReal) = max (g η) (((M - (n : ℝ) : ℝ) : EReal)) := fun n η hη ↦
    EReal.coe_toReal
      ((max_le (hg_le η hη)
          (EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) n]))).trans_lt
        (EReal.coe_lt_top M)).ne
      ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'
  have hgt_le_M : ∀ n, ∀ η ∈ K, g_trunc n η ≤ M := fun n η hη ↦ by
    rw [← EReal.coe_le_coe_iff, hgt_coe n η hη]
    exact max_le (hg_le η hη) (EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hgt_anti : ∀ n, ∀ η ∈ K, g_trunc (n + 1) η ≤ g_trunc n η := fun n η hη ↦ by
    rw [← EReal.coe_le_coe_iff, hgt_coe (n + 1) η hη, hgt_coe n η hη]
    exact max_le_max_left _ (EReal.coe_le_coe_iff.2 (by push_cast; linarith))
  let φ : ℕ → ℂ → ℝ := fun n ζ ↦ sSup ((fun η ↦ g_trunc n η - (n : ℝ) * dist ζ η) '' K)
  have hbdd : ∀ n ζ, BddAbove ((fun η ↦ g_trunc n η - (n : ℝ) * dist ζ η) '' K) := fun n ζ ↦
    ⟨M, by
      rintro _ ⟨η, hη, rfl⟩
      have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := ζ) (y := η))
      linarith [hgt_le_M n η hη]⟩
  have hφ_ge : ∀ n, ∀ ζ ∈ K, g ζ ≤ (φ n ζ : EReal) := fun n ζ hζ ↦ by
    have h1 : g ζ ≤ (g_trunc n ζ : EReal) := hgt_coe n ζ hζ ▸ le_max_left _ _
    have h2 : g_trunc n ζ ≤ φ n ζ := by
      simpa [dist_self] using le_csSup (hbdd n ζ) ⟨ζ, hζ, rfl⟩
    exact h1.trans (EReal.coe_le_coe_iff.2 h2)
  have hφ_lip : ∀ n ζ₁ ζ₂, φ n ζ₁ ≤ φ n ζ₂ + (n : ℝ) * dist ζ₁ ζ₂ := fun n ζ₁ ζ₂ ↦
    csSup_le (hne.image _) <| by
      rintro _ ⟨η, hη, rfl⟩
      have hle : g_trunc n η - (n : ℝ) * dist ζ₂ η ≤ φ n ζ₂ := le_csSup (hbdd n ζ₂) ⟨η, hη, rfl⟩
      have htri : dist ζ₂ η ≤ dist ζ₁ ζ₂ + dist ζ₁ η := dist_comm ζ₁ ζ₂ ▸ dist_triangle ζ₂ ζ₁ η
      linarith [mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro n
    refine Metric.continuous_iff.2 fun ζ ε hε ↦ ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity),
      fun ζ' hdist ↦ ?_⟩
    have hbound : (n : ℝ) * dist ζ' ζ < ε := by
      refine (mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg (α := ℝ) n)).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := hφ_lip n ζ ζ'
    rw [dist_comm ζ ζ'] at h1
    have h2 := hφ_lip n ζ' ζ
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro n ζ
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨η, hη, rfl⟩
    have hle : g_trunc n η - (n : ℝ) * dist ζ η ≤ φ n ζ := le_csSup (hbdd n ζ) ⟨η, hη, rfl⟩
    have h2 : (n : ℝ) * dist ζ η ≤ ((n + 1 : ℕ) : ℝ) * dist ζ η := by
      push_cast; nlinarith [dist_nonneg (x := ζ) (y := η)]
    linarith [hgt_anti n η hη]
  · intro n ζ hζ
    refine ⟨hφ_ge n ζ hζ, csSup_le (hne.image _) ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := ζ) (y := η))
    linarith [hgt_le_M n η hη]
  · intro ζ hζ
    refine le_antisymm ?_ (le_iInf fun n ↦ hφ_ge n ζ hζ)
    by_contra! hlt
    obtain ⟨q, hgq, hqinf⟩ := EReal.exists_rat_btwn_of_lt hlt
    let c : ℝ := (q : ℝ)
    have hc_lt : ∀ n, c < φ n ζ := fun n ↦ EReal.coe_lt_coe_iff.1
      ((by exact_mod_cast hqinf : (c : EReal) < ⨅ k, (φ k ζ : EReal)).trans_le (iInf_le _ n))
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hg_usc ζ hζ (c : EReal) (by exact_mod_cast hgq)))
    obtain ⟨N, hN⟩ := exists_nat_ge (max (M - c) ((M - c) / δ))
    have hφN : φ N ζ ≤ c := csSup_le (hne.image _) <| by
      rintro _ ⟨η, hη, rfl⟩
      by_cases hdist : dist η ζ < δ
      · have hgt_c : g_trunc N η ≤ c := by
          rw [← EReal.coe_le_coe_iff, hgt_coe N η hη]
          exact max_le (hδ_lt hdist hη).le
            (EReal.coe_le_coe_iff.2 (by linarith [(le_max_left _ _).trans hN]))
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (dist_nonneg (x := ζ) (y := η))]
      · push Not at hdist
        rw [dist_comm] at hdist
        have hmul : M - c ≤ (N : ℝ) * dist ζ η := calc
          M - c = (M - c) / δ * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
          _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hN) hδ_pos.le
          _ ≤ (N : ℝ) * dist ζ η := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg N)
        linarith [hgt_le_M N η hη]
    linarith [hc_lt N]

private lemma exists_mem_Ioc_circleMap_eq {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), circleMap 0 1 θ = ζ := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
  have hexp : Complex.exp (Complex.arg ζ * I) = ζ := by
    simpa [hζ1] using Complex.norm_mul_exp_arg_mul_I ζ
  by_cases harg : 0 < Complex.arg ζ
  · refine ⟨Complex.arg ζ, ⟨harg, (Complex.arg_le_pi ζ).trans (by linarith [Real.pi_pos])⟩, ?_⟩
    simpa [circleMap] using hexp
  · push Not at harg
    refine ⟨Complex.arg ζ + 2 * Real.pi,
      ⟨by linarith [Complex.neg_pi_lt_arg ζ, Real.pi_pos], by linarith⟩, ?_⟩
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, ofReal_add, add_mul, Complex.exp_add]
    simpa [Complex.exp_two_pi_mul_I] using hexp

private lemma circle_deficit_ofReal_eq {φ : ℂ → ℝ} (hφ : Continuous φ) {M : ℝ}
    (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ ≤ M) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (M - φ (circleMap 0 1 θ))) =
      ENNReal.ofReal (M - Real.circleAverage φ 0 1) := by
  have hγ : Continuous fun θ : ℝ ↦ φ (circleMap 0 1 θ) := hφ.comp (by fun_prop)
  have hint : IntegrableOn (fun θ : ℝ ↦ M - φ (circleMap 0 1 θ)) (Ioc (0 : ℝ) (2 * Real.pi)) :=
    ((continuous_const.sub hγ).intervalIntegrable 0 (2 * Real.pi)).1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
      fun θ : ℝ ↦ M - φ (circleMap 0 1 θ) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦
      sub_nonneg.2 (hM _ (circleMap_mem_sphere 0 zero_le_one θ))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le)]
  congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hγ.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, Real.circleAverage_def, smul_eq_mul]

private lemma continuousAt_update_of_tendsto_nhdsWithin {z₀ : ℂ} {u : ℂ → ℝ} {L : ℝ}
    (htend : Tendsto u (𝓝[≠] z₀) (𝓝 L)) :
    ContinuousAt (Function.update u z₀ L) z₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 htend ε hε))
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  by_cases hw0 : w = z₀
  · simpa [hw0] using hε
  · simpa [Function.update_of_ne hw0] using hlt hw hw0

/-- **Riemann's removable singularity theorem for subharmonic functions (general `EReal` form).**
Let `z₀ : ℂ`, `R : ℝ`, and let `u : ℂ → EReal` be plurisubharmonic on `Metric.ball z₀ R \ {z₀}`
and locally bounded above on a punctured neighborhood of `z₀`. Then extending `u` across `z₀` by
`Filter.limsup u (𝓝[≠] z₀)` yields a plurisubharmonic function on `Metric.ball z₀ R`. -/
theorem isPlurisubharmonicOn_ball_of_punctured_bddAbove {z₀ : ℂ} {R : ℝ}
    {u : ℂ → EReal} (hu : IsPlurisubharmonicOn u (ball z₀ R \ {z₀}))
    (hbdd : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] z₀, u z ≤ (C : EReal)) :
    IsPlurisubharmonicOn (Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))) (ball z₀ R) := by
  let L : EReal := Filter.limsup u (𝓝[≠] z₀)
  let uExt : ℂ → EReal := Function.update u z₀ L
  have hL_lt_top : L < ⊤ := by
    obtain ⟨C, hC⟩ := hbdd
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hC).trans_lt (EReal.coe_lt_top C)
  have huExt_top : ∀ z ∈ ball z₀ R, uExt z < ⊤ := fun z hz ↦ by
    by_cases h : z = z₀
    · simpa [uExt, h] using hL_lt_top
    · simpa [uExt, h] using hu.lt_top ⟨hz, h⟩
  have huExt_usc : UpperSemicontinuousOn uExt (ball z₀ R) := by
    intro z hz y hy
    rcases eq_or_ne z z₀ with rfl | h
    · have hLy : L < y := by simpa [uExt] using hy
      have hev := eventually_nhdsWithin_iff.1 (Filter.eventually_lt_of_limsup_lt hLy)
      refine (hev.filter_mono nhdsWithin_le_nhds).mono fun w hw ↦ ?_
      by_cases hw0 : w = z
      · simpa [uExt, hw0] using hLy
      · simpa [uExt, Function.update_of_ne hw0] using hw hw0
    · have hmem : ball z₀ R \ {z₀} ∈ 𝓝 z := (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, h⟩
      have husc := hu.upperSemicontinuousOn z ⟨hz, h⟩ y (by simpa [uExt, h] using hy)
      rw [nhdsWithin_eq_nhds.2 hmem] at husc
      filter_upwards [(husc.and hmem).filter_mono nhdsWithin_le_nhds] with w ⟨hw_lt, hw_mem⟩
      simpa [uExt, Function.update_of_ne hw_mem.2] using hw_lt
  refine ⟨huExt_top, huExt_usc, fun z hz v hD M hM ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [smul_zero, add_zero, setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [mul_comm ((M : EReal) - uExt z).toENNReal, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_mul]
  let ζ₀ : ℂ := (z₀ - z) / v
  have haff_eq : ∀ ζ : ℂ, z + ζ • v = z₀ ↔ ζ = ζ₀ := fun ζ ↦ by
    simp only [ζ₀, smul_eq_mul]
    exact ⟨fun h ↦ by rw [← h, add_sub_cancel_left, mul_div_cancel_right₀ _ hv],
      fun h ↦ by rw [h, div_mul_cancel₀ _ hv, add_sub_cancel]⟩
  by_cases hζ₀ : ζ₀ ∈ closedBall (0 : ℂ) 1
  · let g : ℂ → EReal := fun ζ ↦ uExt (z + ζ • v)
    have hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤ :=
      fun ζ hζ ↦ huExt_top _ (hD ⟨ζ, hζ, rfl⟩)
    have hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1) :=
      huExt_usc.comp (by fun_prop : Continuous fun ζ : ℂ ↦ z + ζ • v).continuousOn
        fun ζ hζ ↦ hD ⟨ζ, hζ, rfl⟩
    have hg_psh : IsPlurisubharmonicOn g (ball (0 : ℂ) 1 \ {ζ₀}) := by
      let T : ℂ →L[ℂ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight v
      have hpull := hu.comp_continuousLinearMap_add_const T z
      have hsub : ball (0 : ℂ) 1 \ {ζ₀} ⊆ {w : ℂ | T w + z ∈ ball z₀ R \ {z₀}} := fun ζ hζ ↦ by
        simpa [T, add_comm] using And.intro (hD ⟨ζ, ball_subset_closedBall hζ.1, rfl⟩)
          (fun heq ↦ hζ.2 ((haff_eq ζ).1 heq))
      refine (hpull.mono hsub).congr fun ζ hζ ↦ ?_
      have hne : z + ζ • v ≠ z₀ := fun heq ↦ hζ.2 ((haff_eq ζ).1 heq)
      simp only [T, g, uExt, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        add_comm (ζ • v) z, Function.update_of_ne hne]
    have hg_sph_le : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (M : EReal) := fun ζ hζ ↦ by
      obtain ⟨θ, hθ, rfl⟩ := exists_mem_Ioc_circleMap_eq hζ; exact hM θ hθ
    obtain ⟨φ, hφ_cont, hφ_anti, hφ_bounds, hφ_iInf⟩ := exists_antitone_continuous_approx_of_usc
      (⟨1, by simp⟩ : (sphere (0 : ℂ) 1).Nonempty) (hg_usc.mono sphere_subset_closedBall) hg_sph_le
    have hg0_le : ∀ n, g 0 ≤ ((Real.circleAverage (φ n) 0 1 : ℝ) : EReal) := fun n ↦ by
      obtain ⟨P, hP_cont, hP_har, hP_sph, hP0⟩ :=
        exists_planarPoissonExtension (hφ_cont n).continuousOn
      rw [← hP0]
      have hle_punc := le_poissonExtension_of_punctured_psh hζ₀ hg_top hg_usc hg_psh
        (fun ζ hζ ↦ (hφ_bounds n ζ hζ).1) hP_cont hP_har hP_sph
      by_cases hζ₀_zero : ζ₀ = 0
      · have hz_eq : z = z₀ := by simpa [hζ₀_zero] using (haff_eq 0).2 hζ₀_zero.symm
        rw [show g 0 = L by simp [g, hz_eq, uExt]]
        refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
        obtain ⟨q, hPq, hqy⟩ := EReal.exists_rat_btwn_of_lt hy
        let c : ℝ := (q : ℝ)
        obtain ⟨ρ, hρ_pos, hρ_lt⟩ := Metric.eventually_nhds_iff.1
          ((hP_har 0 (mem_ball_self zero_lt_one)).1.continuousAt.eventually
            (Iio_mem_nhds (EReal.coe_lt_coe_iff.1 (by exact_mod_cast hPq))))
        let ρ' : ℝ := min ρ 1
        have hev_u : ∀ᶠ y' in 𝓝[≠] z₀, u y' ≤ (c : EReal) := by
          filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z₀ (mul_pos (lt_min hρ_pos zero_lt_one)
            (norm_pos_iff.2 hv))), self_mem_nhdsWithin] with y' hy'_ball hy'_ne
          let w : ℂ := (y' - z₀) / v
          have hw_norm : ‖w‖ < ρ' := by
            rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hv)]
            simpa [mem_ball, dist_eq_norm] using hy'_ball
          have hw_punc : w ∈ ball (0 : ℂ) 1 \ {ζ₀} :=
            ⟨mem_ball_zero_iff.2 (hw_norm.trans_le (min_le_right ρ 1)),
              hζ₀_zero ▸ div_ne_zero (sub_ne_zero.2 hy'_ne) hv⟩
          have hgw : g w = u y' := by
            simp [g, hz_eq, w, smul_eq_mul, div_mul_cancel₀ _ hv, uExt,
              Function.update_of_ne hy'_ne]
          have hPw : P w < c :=
            hρ_lt (by simpa [dist_zero_right] using hw_norm.trans_le (min_le_left ρ 1))
          exact hgw ▸ (hle_punc w hw_punc).trans (EReal.coe_le_coe_iff.2 hPw.le)
        exact (Filter.limsup_le_of_le (by isBoundedDefault) hev_u).trans (by exact_mod_cast hqy.le)
      · exact hle_punc 0 ⟨mem_ball_self zero_lt_one, Ne.symm hζ₀_zero⟩
    rcases eq_bot_or_bot_lt (g 0) with hbot | hbot
    · have huz_bot : Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) z = ⊥ := by
        simpa [g, uExt, L] using hbot
      rw [huz_bot]; simp
    · lift g 0 to ℝ using ⟨(hg_top 0 (mem_closedBall_self zero_le_one)).ne, hbot.ne'⟩ with r hr
      have hpoint : ∀ θ : ℝ,
          ((M : EReal) - Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀))
            (z + circleMap 0 1 θ • v)).toENNReal =
          ⨆ n, ENNReal.ofReal (M - φ n (circleMap 0 1 θ)) := fun θ ↦ by
        change ((M : EReal) - g (circleMap 0 1 θ)).toENNReal = _
        rw [← hφ_iInf _ (circleMap_mem_sphere 0 zero_le_one θ), EReal.coe_sub_iInf,
          EReal.toENNReal_iSup]
        exact iSup_congr fun n ↦ by rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      have hmeas : ∀ n, AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal (M - φ n (circleMap 0 1 θ)))
          (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := fun n ↦
        (ENNReal.continuous_ofReal.comp (continuous_const.sub ((hφ_cont n).comp
          (by fun_prop)))).measurable.aemeasurable
      have hmono : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)),
          Monotone fun n ↦ ENNReal.ofReal (M - φ n (circleMap 0 1 θ)) :=
        Eventually.of_forall fun θ ↦ monotone_nat_of_le_succ fun n ↦
          ENNReal.ofReal_le_ofReal (sub_le_sub_left (hφ_anti n _) M)
      simp_rw [hpoint]
      rw [lintegral_iSup' hmeas hmono, ENNReal.mul_iSup]
      refine iSup_le fun n ↦ ?_
      rw [circle_deficit_ofReal_eq (hφ_cont n) fun ζ hζ ↦ (hφ_bounds n ζ hζ).2]
      have huz_eq : Function.update u z₀ (Filter.limsup u (𝓝[≠] z₀)) z = (r : EReal) := by
        simpa [g, uExt, L] using hr.symm
      rw [huz_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (EReal.coe_le_coe_iff.1 (hg0_le n)) M)
  · have hD' : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ ball z₀ R \ {z₀} := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact ⟨hD ⟨ζ, hζ, rfl⟩, fun heq ↦ hζ₀ ((haff_eq ζ).1 heq ▸ hζ)⟩
    have hz_ne : z ≠ z₀ := fun heq ↦ hζ₀ (by simp [ζ₀, heq])
    have hθ_ne : ∀ θ : ℝ, z + circleMap 0 1 θ • v ≠ z₀ := fun θ heq ↦
      hζ₀ ((haff_eq _).1 heq ▸ sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))
    have hM' : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (z + circleMap 0 1 θ • v) ≤ (M : EReal) :=
      fun θ hθ ↦ by simpa only [Function.update_of_ne (hθ_ne θ)] using hM θ hθ
    have hdef := hu.deficit_lintegral_le ⟨hz, hz_ne⟩ hD' hM'
    simpa only [Function.update_of_ne hz_ne, Function.update_of_ne (hθ_ne _)] using hdef

/-- **Riemann's removable singularity theorem for real-valued subharmonic functions with a finite
punctured limit.** If `u : ℂ → ℝ` is plurisubharmonic on `Metric.ball z₀ R \ {z₀}` and
`Tendsto u (𝓝[≠] z₀) (𝓝 L)`, then `uExt := Function.update u z₀ L` is continuous at `z₀`,
plurisubharmonic on `Metric.ball z₀ R`, and has Lelong number `0` at `z₀`. -/
theorem isPlurisubharmonicOn_ball_of_punctured_tendsto {z₀ : ℂ} {R : ℝ}
    {u : ℂ → ℝ} {L : ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball z₀ R \ {z₀}))
    (htend : Tendsto u (𝓝[≠] z₀) (𝓝 L)) :
    ContinuousAt (Function.update u z₀ L) z₀ ∧
      IsPlurisubharmonicOn (fun z ↦ (Function.update u z₀ L z : EReal)) (ball z₀ R) ∧
      lelongNumber (fun z ↦ (Function.update u z₀ L z : EReal)) z₀ = 0 := by
  have : (𝓝[≠] z₀).NeBot := nhdsWithin_compl_singleton_neBot z₀
  have hlimsup : Filter.limsup (fun z ↦ (u z : EReal)) (𝓝[≠] z₀) = (L : EReal) :=
    (EReal.tendsto_coe.2 htend).limsup_eq
  have hbdd : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] z₀, (u z : EReal) ≤ (C : EReal) :=
    ⟨L + 1, (htend.eventually (Iio_mem_nhds (lt_add_one L))).mono fun _ h ↦
      EReal.coe_le_coe_iff.2 h.le⟩
  have hpsh_raw := isPlurisubharmonicOn_ball_of_punctured_bddAbove hu hbdd
  have hfn_eq : (fun z ↦ (Function.update u z₀ L z : EReal)) =
      Function.update (fun z ↦ (u z : EReal)) z₀
        (Filter.limsup (fun z ↦ (u z : EReal)) (𝓝[≠] z₀)) := by
    funext z
    by_cases h : z = z₀
    · simp [h, hlimsup]
    · simp [h]
  have hlelong : lelongNumber (fun z ↦ (Function.update u z₀ L z : EReal)) z₀ = 0 := by
    rw [lelongNumber_congr_eventuallyEq (u₂ := fun z ↦ (u z : EReal))]
    · exact lelongNumber_coe_eq_zero_of_tendsto htend
    · filter_upwards [self_mem_nhdsWithin] with z hne
      exact congrArg Real.toEReal (Function.update_of_ne hne L u)
  exact ⟨continuousAt_update_of_tendsto_nhdsWithin htend, hfn_eq ▸ hpsh_raw, hlelong⟩

/-- Updating a function continuous on a punctured open disc `Metric.ball z₀ R \ {z₀}` by its
punctured limit `L` at `z₀` yields a function continuous on `Metric.ball z₀ R`. -/
theorem continuousOn_update_ball_of_punctured_tendsto {z₀ : ℂ} {R : ℝ}
    {u : ℂ → ℝ} {L : ℝ} (hu_cont : ContinuousOn u (ball z₀ R \ {z₀}))
    (htend : Tendsto u (𝓝[≠] z₀) (𝓝 L)) :
    ContinuousOn (Function.update u z₀ L) (ball z₀ R) := by
  intro z hz
  rcases eq_or_ne z z₀ with rfl | h
  · exact (continuousAt_update_of_tendsto_nhdsWithin htend).continuousWithinAt
  · have hmem : ball z₀ R \ {z₀} ∈ 𝓝 z := (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, h⟩
    have hcont_u : ContinuousAt u z := (hu_cont z ⟨hz, h⟩).continuousAt hmem
    have heq : u =ᶠ[𝓝 z] Function.update u z₀ L := by
      filter_upwards [hmem] with w hw using (Function.update_of_ne hw.2 L u).symm
    exact (hcont_u.congr heq).continuousWithinAt

/-- **Continuous Riemann removable singularity theorem on a punctured disc.** If `u : ℂ → ℝ` is
continuous and plurisubharmonic on `Metric.ball z₀ R \ {z₀}` with `Tendsto u (𝓝[≠] z₀) (𝓝 L)`,
then `uExt := Function.update u z₀ L` is continuous on `Metric.ball z₀ R`, plurisubharmonic on
`Metric.ball z₀ R`, and has Lelong number `0` at `z₀`. -/
theorem isPlurisubharmonicOn_ball_of_continuousOn_punctured_tendsto {z₀ : ℂ} {R : ℝ}
    {u : ℂ → ℝ} {L : ℝ}
    (hu_cont : ContinuousOn u (ball z₀ R \ {z₀}))
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball z₀ R \ {z₀}))
    (htend : Tendsto u (𝓝[≠] z₀) (𝓝 L)) :
    ContinuousOn (Function.update u z₀ L) (ball z₀ R) ∧
      IsPlurisubharmonicOn (fun z ↦ (Function.update u z₀ L z : EReal)) (ball z₀ R) ∧
      lelongNumber (fun z ↦ (Function.update u z₀ L z : EReal)) z₀ = 0 :=
  have ⟨_, hpsh, hlelong⟩ := isPlurisubharmonicOn_ball_of_punctured_tendsto hu htend
  ⟨continuousOn_update_ball_of_punctured_tendsto hu_cont htend, hpsh, hlelong⟩

end RemovableSingularity

/-! ### Nontrivial positive and negative witnesses on `ℂ` -/

section Witnesses

/-- **Positive witness on `ℂ`:** for every `R : ℝ`, `z ↦ ‖z‖ ^ 2` extends continuously and
plurisubharmonically across `0` on `Metric.ball 0 R` with Lelong number `0` at `0`. -/
theorem norm_sq_isPlurisubharmonicOn_ball_and_lelongNumber_zero (R : ℝ) :
    ContinuousOn (fun z : ℂ ↦ ‖z‖ ^ 2) (ball 0 R) ∧
      IsPlurisubharmonicOn (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) (ball 0 R) ∧
      lelongNumber (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) 0 = 0 := by
  let u : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
  have hu_cont : ContinuousOn u (ball (0 : ℂ) R \ {0}) := (by fun_prop : Continuous u).continuousOn
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball (0 : ℂ) R \ {0}) := by
    have h2 : IsPlurisubharmonicOn (fun z : ℂ ↦ ((‖z‖ ^ (2 : ℝ) : ℝ) : EReal))
        (ball (0 : ℂ) R \ {0}) :=
      isPlurisubharmonicOn_norm_rpow (isOpen_ball.sdiff isClosed_singleton) differentiableOn_id
        two_pos
    simpa [u, Real.rpow_two] using h2
  have htend : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h0 : u 0 = 0 := by simp [u]
    simpa [h0] using ((by fun_prop : Continuous u).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hupd : Function.update u 0 0 = u := by
    funext z
    by_cases h : z = 0
    · simp [h, u]
    · simp [h]
  simpa only [hupd, u] using
    isPlurisubharmonicOn_ball_of_continuousOn_punctured_tendsto hu_cont hu_psh htend

/-- **Negative witness on `ℂ`:** `z ↦ Real.log ‖z‖` is plurisubharmonic on `ℂ \ {0}`, has Lelong
number `1 ≠ 0` at `0`, and admits no finite limit along `𝓝[≠] 0`. -/
theorem log_norm_lelongNumber_zero_eq_one :
    lelongNumber (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) 0 = 1 ∧
      lelongNumber (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) 0 ≠ 0 ∧
      IsPlurisubharmonicOn (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) ({(0 : ℂ)}ᶜ) ∧
      ¬ ∃ L : ℝ, Tendsto (fun z : ℂ ↦ Real.log ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
  have hlelong : lelongNumber (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) 0 = 1 := by
    simpa only [sub_zero] using lelongNumber_log_norm (0 : ℂ)
  have hne : lelongNumber (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) 0 ≠ 0 := by
    rw [hlelong]
    exact one_ne_zero
  have hpsh : IsPlurisubharmonicOn (fun z : ℂ ↦ (Real.log ‖z‖ : EReal)) ({(0 : ℂ)}ᶜ) := by
    have hlog := isPlurisubharmonicOn_log_ofReal_norm isClosed_singleton.isOpen_compl
      (differentiableOn_id (s := ({(0 : ℂ)}ᶜ)))
    refine hlog.congr fun z hz ↦ ?_
    exact ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hz)
  have hnot_tend : ¬ ∃ L : ℝ, Tendsto (fun z : ℂ ↦ Real.log ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
    rintro ⟨L, htend⟩
    exact hne (lelongNumber_coe_eq_zero_of_tendsto htend)
  exact ⟨hlelong, hne, hpsh, hnot_tend⟩

end Witnesses

end Complex
