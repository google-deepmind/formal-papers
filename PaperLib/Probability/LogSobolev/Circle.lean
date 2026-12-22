module

public import PaperLib.Probability.LogSobolev.Entropy
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded-Observable Entropy Bounds and Logarithmic Sobolev Inequalities on Compact Circles

This module establishes elementary large-oscillation (`Ent_μ(g) ≤ M`) and centered
small-oscillation (`Ent_μ((1 + w)²) ≤ 10 ∫ w² dμ`) functional entropy bounds on arbitrary
probability spaces, introduces the first-order circle derivative `addCircleDeriv` on `AddCircle T`,
and proves explicit quadratic and Fisher-information logarithmic Sobolev inequalities on compact
additive circles `AddCircle T` (`T > 0`, both for normalized Haar probability measure
`AddCircle.haarAddCircle` and for unnormalized Haar `volume` of total mass `T`) and on the unit
circle `UnitAddCircle`, verified under standard Lean axioms.

## Main declarations

* `MeasureTheory.Measure.entropy_le_of_ae_bdd`, `MeasureTheory.Measure.entropy_le_of_bdd`,
  `MeasureTheory.Measure.entropy_one_add_sq_le`: bounded-observable and centered small-oscillation
  functional entropy bounds on probability spaces.
* `AddCircle.addCircleDeriv`, `AddCircle.addCircleDeriv_def`,
  `AddCircle.addCircleDeriv_apply`, `AddCircle.addCircleDeriv_coe`,
  `AddCircle.hasDerivAt_addCircle`, `AddCircle.continuous_addCircleDeriv`,
  `AddCircle.addCircleDeriv_sqrt`,
  `AddCircle.abs_sub_le_integral_abs_addCircleDeriv`,
  `AddCircle.abs_sub_integral_haarAddCircle_le`: circle derivative on `AddCircle T`,
  square-root chain rule, and oscillation bounds.
* `MeasureTheory.Measure.entropy_haarAddCircle_sq_le`,
  `MeasureTheory.Measure.entropy_haarAddCircle_le_fisher`,
  `MeasureTheory.Measure.entropy_addCircle_sq_add_log_mul_integral_le`,
  `MeasureTheory.Measure.entropy_addCircle_add_log_mul_integral_le_fisher`,
  `MeasureTheory.Measure.entropy_addCircle_sq_le`,
  `MeasureTheory.Measure.entropy_addCircle_le_fisher`,
  `MeasureTheory.Measure.not_forall_entropy_addCircle_sq_le_of_lt_one`,
  `MeasureTheory.Measure.entropy_unitAddCircle_sq_le`,
  `MeasureTheory.Measure.entropy_unitAddCircle_le_fisher`: quadratic and Fisher-information
  logarithmic Sobolev inequalities on `AddCircle T` and `UnitAddCircle`.
* `MeasureTheory.Measure.circleCosineDensity`, `MeasureTheory.Measure.circleCosineDensity_zero`,
  `MeasureTheory.Measure.circleCosineDensity_one_half`,
  `MeasureTheory.Measure.entropy_circleCosineDensity_pos`,
  `MeasureTheory.Measure.exists_unitAddCircle_entropy_pos_and_zero`: `[Nontrivial]` positive and
  zero-entropy witnesses on `UnitAddCircle`.

## References

* M. Bruna, M. Burger, A. Esposito, S. M. Schulz, *Phase Separation in Systems of Interacting
  Active Brownian Particles*, arXiv:2110.07054 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### Bounded-observable and small-oscillation entropy bounds on probability spaces -/

namespace MeasureTheory.Measure

section ProbabilityBounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Bounded-observable entropy bound (a.e. form)**: on a probability space, if `0 ≤ g ≤ M` holds
`μ`-almost everywhere and both `g` and `g * log g` are `μ`-integrable, then `μ.entropy g ≤ M`. -/
theorem entropy_le_of_ae_bdd {g : α → ℝ} {M : ℝ} (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ)
    (hg0 : 0 ≤ᵐ[μ] g) (hgM : g ≤ᵐ[μ] fun _ ↦ M) :
    μ.entropy g ≤ M := by
  obtain ⟨_, hx0, hxM⟩ := (hg0.and hgM).exists
  have hM0 : 0 ≤ M := hx0.trans hxM
  set S : ℝ := ∫ x, g x ∂μ
  have hS0 : 0 ≤ S := integral_nonneg_of_ae hg0
  rcases hS0.eq_or_lt with hSeq | hSpos
  · have hgae : g =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hSeq.symm
    rw [entropy_congr_ae μ hgae, entropy_zero]
    exact hM0
  · have hSM : S ≤ M := by
      calc S ≤ ∫ _, M ∂μ := integral_mono_ae hg (integrable_const M) hgM
        _ = M := by simp [probReal_univ]
    have hMpos : 0 < M := hSpos.trans_le hSM
    have hpt : ∀ᵐ x ∂μ, g x * Real.log (g x) ≤ g x * Real.log M := by
      filter_upwards [hg0, hgM] with x hxg0 hxgM
      rcases hxg0.eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hxgM) hpos.le
    have hint_le : ∫ x, g x * Real.log (g x) ∂μ ≤ S * Real.log M := by
      calc ∫ x, g x * Real.log (g x) ∂μ
          ≤ ∫ x, g x * Real.log M ∂μ := integral_mono_ae hglog (hg.mul_const _) hpt
        _ = S * Real.log M := integral_mul_const _ _
    have hlog := Real.log_le_sub_one_of_pos (div_pos hMpos hSpos)
    rw [Real.log_div hMpos.ne' hSpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hSpos.le
    have hdiv : S * (M / S - 1) = M - S := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hSpos.ne']
    rw [entropy_def]
    linarith

/-- **Bounded-observable entropy bound (pointwise form)**: on a probability space, if `0 ≤ g x ≤ M`
for all `x` and `g` and `g * log g` are `μ`-integrable, then `μ.entropy g ≤ M`. -/
theorem entropy_le_of_bdd {g : α → ℝ} {M : ℝ} (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ)
    (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) :
    μ.entropy g ≤ M :=
  entropy_le_of_ae_bdd hg hglog (Eventually.of_forall hg0) (Eventually.of_forall hgM)

private lemma one_add_sq_mul_log_le {s : ℝ} (hs : |s| ≤ 1) :
    (1 + s) ^ 2 * Real.log ((1 + s) ^ 2) ≤ 2 * s + 10 * s ^ 2 := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp hs
  rcases eq_or_ne (1 + s) 0 with h0 | hne
  · have hs_eq : s = -1 := by linarith
    subst hs_eq; norm_num
  · have hpos : 0 < (1 + s) ^ 2 := sq_pos_of_ne_zero hne
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
    have hpoly : 0 ≤ s ^ 2 * (1 - s) * (5 + s) :=
      mul_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) (by linarith)
    nlinarith

private lemma abs_mul_log_le_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4) :
    |t * Real.log t| ≤ 12 := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simp
  · rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : t * Real.log t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos htpos.le (Real.log_nonpos htpos.le ht1)
      have h2 : t - 1 ≤ t * Real.log t := Real.self_sub_one_le_mul_log htpos.le
      rw [abs_of_nonpos h1]; linarith
    · have h1 : 0 ≤ t * Real.log t :=
        mul_nonneg htpos.le (Real.log_nonneg ht1.le)
      have h2 : t * Real.log t ≤ t * (t - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos htpos) htpos.le
      rw [abs_of_nonneg h1]; nlinarith

/-- **Small-oscillation quadratic entropy bound**: for any centered `μ`-integrable function `w` on a
probability space satisfying `|w x| ≤ 1` `μ`-almost everywhere,
`μ.entropy (fun x ↦ (1 + w x) ^ 2) ≤ 10 * ∫ x, w x ^ 2 ∂μ`. -/
theorem entropy_one_add_sq_le {w : α → ℝ} (hw : Integrable w μ)
    (hw0 : ∫ x, w x ∂μ = 0) (hwbdd : ∀ᵐ x ∂μ, |w x| ≤ 1) :
    μ.entropy (fun x ↦ (1 + w x) ^ 2) ≤ 10 * ∫ x, w x ^ 2 ∂μ := by
  have hw2 : Integrable (fun x ↦ w x ^ 2) μ :=
    (integrable_const (1 : ℝ)).mono' (hw.aestronglyMeasurable.pow 2)
      (hwbdd.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [abs_nonneg (w x)])
  have h1w_meas : AEStronglyMeasurable (fun x ↦ (1 + w x) ^ 2) μ :=
    ((continuous_const.add continuous_id).pow 2).comp_aestronglyMeasurable hw.aestronglyMeasurable
  have h1w_le4 : ∀ᵐ x ∂μ, (1 + w x) ^ 2 ≤ 4 :=
    hwbdd.mono fun x hx ↦ by obtain ⟨h1, h2⟩ := abs_le.mp hx; nlinarith
  have hlog_int : Integrable (fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2)) μ :=
    (integrable_const (12 : ℝ)).mono' (Real.continuous_mul_log.comp_aestronglyMeasurable h1w_meas)
      (h1w_le4.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_of_mem_Icc (sq_nonneg _) hx)
  have hrhs_int : Integrable (fun x ↦ 2 * w x + 10 * w x ^ 2) μ :=
    (hw.const_mul 2).add (hw2.const_mul 10)
  have hint_le : ∫ x, (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2) ∂μ ≤ 10 * ∫ x, w x ^ 2 ∂μ := by
    calc ∫ x, (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2) ∂μ
        ≤ ∫ x, (2 * w x + 10 * w x ^ 2) ∂μ :=
          integral_mono_ae hlog_int hrhs_int (hwbdd.mono fun x hx ↦ one_add_sq_mul_log_le hx)
      _ = 2 * (∫ x, w x ∂μ) + 10 * ∫ x, w x ^ 2 ∂μ := by
          rw [integral_add (hw.const_mul 2) (hw2.const_mul 10),
            integral_const_mul, integral_const_mul]
      _ = 10 * ∫ x, w x ^ 2 ∂μ := by rw [hw0]; ring
  have hmean_ge1 : 1 ≤ ∫ x, (1 + w x) ^ 2 ∂μ := by
    have hexp : (fun x ↦ (1 + w x) ^ 2) = fun x ↦ (1 + 2 * w x) + w x ^ 2 :=
      funext fun x ↦ by ring
    have ha1 := integral_add ((integrable_const (1 : ℝ)).add (hw.const_mul 2)) hw2
    have ha2 := integral_add (integrable_const (1 : ℝ)) (hw.const_mul 2)
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [hexp, ha1, ha2, integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_const_mul, hw0, mul_zero, add_zero]
    linarith [integral_nonneg (μ := μ) fun x : α ↦ sq_nonneg (w x)]
  have hsub_nn : 0 ≤ (∫ x, (1 + w x) ^ 2 ∂μ) * Real.log (∫ x, (1 + w x) ^ 2 ∂μ) :=
    mul_nonneg (by linarith) (Real.log_nonneg hmean_ge1)
  rw [entropy_def]
  linarith

end ProbabilityBounds

end MeasureTheory.Measure

/-! ### Circle derivative and oscillation bounds on `AddCircle T` -/

namespace AddCircle

section AddCircleCalculus

/-- The circle derivative of `u : AddCircle T → ℝ` at `x : AddCircle T`, defined as the derivative
at `0` of `s ↦ u (x + (s : AddCircle T))`. -/
def addCircleDeriv {T : ℝ} (u : AddCircle T → ℝ) (x : AddCircle T) : ℝ :=
  deriv (fun s : ℝ ↦ u (x + (s : AddCircle T))) 0

/-- Function-level unfolding of `AddCircle.addCircleDeriv`. -/
theorem addCircleDeriv_def {T : ℝ} (u : AddCircle T → ℝ) :
    addCircleDeriv u = fun x ↦ deriv (fun s : ℝ ↦ u (x + (s : AddCircle T))) 0 := by
  rfl

/-- Pointwise evaluation of `AddCircle.addCircleDeriv`. -/
@[simp, grind =]
theorem addCircleDeriv_apply {T : ℝ} (u : AddCircle T → ℝ) (x : AddCircle T) :
    addCircleDeriv u x = deriv (fun s : ℝ ↦ u (x + (s : AddCircle T))) 0 := by
  rfl

/-- At a lifted point `(t : AddCircle T)`, `addCircleDeriv u (t : AddCircle T)` agrees with the real
derivative of the periodic lift `s ↦ u (s : AddCircle T)` at `t`. -/
theorem addCircleDeriv_coe {T : ℝ} (u : AddCircle T → ℝ) (t : ℝ) :
    addCircleDeriv u (t : AddCircle T) = deriv (fun s : ℝ ↦ u (s : AddCircle T)) t := by
  rw [addCircleDeriv_apply]
  have hcomp := deriv_comp_const_add (fun s : ℝ ↦ u (s : AddCircle T)) t 0
  have heq : (fun s : ℝ ↦ u ((t : AddCircle T) + (s : AddCircle T))) =
      fun s : ℝ ↦ u ((t + s : ℝ) : AddCircle T) :=
    funext fun s ↦ by rw [AddCircle.coe_add]
  rw [heq]
  simpa only [add_zero] using hcomp

private lemma continuous_of_continuous_addCircle_coe {T : ℝ} {u : AddCircle T → ℝ}
    (hu : Continuous fun s : ℝ ↦ u (s : AddCircle T)) : Continuous u :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hu

/-- If `s ↦ u (s : AddCircle T)` is `C¹`, then `s ↦ u (x + (s : AddCircle T))` has derivative
`addCircleDeriv u (x + (r : AddCircle T))` at every `r : ℝ`. -/
theorem hasDerivAt_addCircle {T : ℝ} {u : AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) (x : AddCircle T) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (x + (s : AddCircle T)))
      (addCircleDeriv u (x + (r : AddCircle T))) r := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have heq : (fun s : ℝ ↦ u ((t : AddCircle T) + (s : AddCircle T))) =
      (fun s : ℝ ↦ u (s : AddCircle T)) ∘ fun s : ℝ ↦ t + s :=
    funext fun s ↦ by simp
  rw [heq, ← AddCircle.coe_add, addCircleDeriv_coe]
  exact (hu.differentiable one_ne_zero (t + r)).hasDerivAt.comp r
    (((hasDerivAt_id r).const_add t)) |>.congr_deriv (mul_one _)

/-- If `s ↦ u (s : AddCircle T)` is `C¹`, then `addCircleDeriv u` is continuous on `AddCircle T`. -/
theorem continuous_addCircleDeriv {T : ℝ} {u : AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) : Continuous (addCircleDeriv u) := by
  refine continuous_of_continuous_addCircle_coe ?_
  rw [show (fun s : ℝ ↦ addCircleDeriv u (s : AddCircle T)) =
      deriv (fun s : ℝ ↦ u (s : AddCircle T)) from funext (addCircleDeriv_coe u)]
  exact hu.continuous_deriv le_rfl

/-- Chain rule for `Real.sqrt ∘ g` on `AddCircle T` when `g` is strictly positive with `C¹` lift. -/
theorem addCircleDeriv_sqrt {T : ℝ} {g : AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : AddCircle T)) (hg_pos : ∀ x, 0 < g x)
    (x : AddCircle T) :
    addCircleDeriv (fun y ↦ Real.sqrt (g y)) x =
      addCircleDeriv g x / (2 * Real.sqrt (g x)) := by
  have h0 : HasDerivAt (fun s : ℝ ↦ g (x + (s : AddCircle T))) (addCircleDeriv g x) 0 := by
    simpa using hasDerivAt_addCircle hg x 0
  have hsq := (h0.sqrt (by simpa using (hg_pos x).ne')).deriv
  simpa [addCircleDeriv_apply] using hsq

/-- Pointwise oscillation bound on `AddCircle T` (`T > 0`): for any `u` with `C¹` lift,
`|u x - u y| ≤ ∫ z : AddCircle T, |addCircleDeriv u z|`. -/
theorem abs_sub_le_integral_abs_addCircleDeriv {T : ℝ} [hT : Fact (0 < T)] {u : AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) (x y : AddCircle T) :
    |u x - u y| ≤ ∫ z : AddCircle T, |addCircleDeriv u z| := by
  have hTpos : 0 < T := hT.out
  let U : ℝ → ℝ := fun s ↦ u (s : AddCircle T)
  obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (y - (s₁ : AddCircle T))
  let r : ℝ := T * Int.fract (d / T)
  have hr0 : 0 ≤ r := mul_nonneg hTpos.le (Int.fract_nonneg _)
  have hrT : r ≤ T := by
    calc T * Int.fract (d / T) ≤ T * 1 :=
          mul_le_mul_of_nonneg_left (Int.fract_lt_one _).le hTpos.le
      _ = T := mul_one T
  have hr_coe : (r : AddCircle T) = y - (s₁ : AddCircle T) := by
    rw [← hd, QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨⌊d / T⌋, ?_⟩
    simp only [r, Int.fract, zsmul_eq_mul]
    have hmul : T * (d / T) = d := mul_div_cancel₀ d hTpos.ne'
    linarith
  have hy : y = ((s₁ + r : ℝ) : AddCircle T) := by
    rw [AddCircle.coe_add, hr_coe, add_sub_cancel]
  have hU'cont : Continuous (deriv U) := hu.continuous_deriv le_rfl
  have hftc : ∫ s in s₁..(s₁ + r), deriv U s = U (s₁ + r) - U s₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hu.differentiable one_ne_zero s).hasDerivAt)
      (hU'cont.intervalIntegrable s₁ (s₁ + r))
  have hle1 : |u (s₁ : AddCircle T) - u y| ≤ ∫ s in s₁..(s₁ + r), |deriv U s| := by
    rw [show u (s₁ : AddCircle T) - u y = -(U (s₁ + r) - U s₁) by simp [U, hy],
      abs_neg, ← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hle2 : ∫ s in s₁..(s₁ + r), |deriv U s| ≤ ∫ s in s₁..(s₁ + T), |deriv U s| := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set
      (hU'cont.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith)⟩)
  have heq3 : ∫ s in s₁..(s₁ + T), |deriv U s| = ∫ z : AddCircle T, |addCircleDeriv u z| := by
    dsimp only [U]
    simp_rw [← addCircleDeriv_coe u]
    exact AddCircle.intervalIntegral_preimage T s₁ (fun z ↦ |addCircleDeriv u z|)
  exact (hle1.trans hle2).trans_eq heq3

/-- Mean-deviation bound on `AddCircle T` (`T > 0`) under `AddCircle.haarAddCircle`:
`|u x - ∫ y, u y ∂haarAddCircle| ≤ T * √(∫ z, addCircleDeriv u z ^ 2 ∂haarAddCircle)`. -/
theorem abs_sub_integral_haarAddCircle_le {T : ℝ} [hT : Fact (0 < T)] {u : AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) (x : AddCircle T) :
    |u x - ∫ y, u y ∂AddCircle.haarAddCircle| ≤
      T * Real.sqrt (∫ z, addCircleDeriv u z ^ 2 ∂AddCircle.haarAddCircle) := by
  have hTpos : 0 < T := hT.out
  let ν : Measure (AddCircle T) := AddCircle.haarAddCircle
  have hu_cont : Continuous u := continuous_of_continuous_addCircle_coe hu.continuous
  have hdu_cont : Continuous (addCircleDeriv u) := continuous_addCircleDeriv hu
  have hsub : u x - ∫ y, u y ∂ν = ∫ y, (u x - u y) ∂ν := by
    rw [integral_sub (integrable_const _)
      (hu_cont.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hstep1 : |u x - ∫ y, u y ∂ν| ≤ ∫ z : AddCircle T, |addCircleDeriv u z| := by
    rw [hsub]
    calc |∫ y, (u x - u y) ∂ν|
        ≤ ∫ y, |u x - u y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (∫ z : AddCircle T, |addCircleDeriv u z|) ∂ν :=
          integral_mono
            ((continuous_const.sub hu_cont).abs.integrable_of_hasCompactSupport
              (.of_compactSpace _))
            (integrable_const _) (fun y ↦ abs_sub_le_integral_abs_addCircleDeriv hu x y)
      _ = ∫ z : AddCircle T, |addCircleDeriv u z| := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hhaar : ∫ z : AddCircle T, |addCircleDeriv u z| = T * ∫ z, |addCircleDeriv u z| ∂ν := by
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hTpos.ne',
      one_mul]
  have hcs : ∫ z, |addCircleDeriv u z| ∂ν ≤ Real.sqrt (∫ z, addCircleDeriv u z ^ 2 ∂ν) := by
    refine Real.le_sqrt_of_sq_le ?_
    set m := ∫ z, |addCircleDeriv u z| ∂ν
    have hnn : 0 ≤ ∫ z, (|addCircleDeriv u z| - m) ^ 2 ∂ν :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun z ↦ (|addCircleDeriv u z| - m) ^ 2) =
        fun z ↦ (addCircleDeriv u z ^ 2 - 2 * m * |addCircleDeriv u z|) + m ^ 2 :=
      funext fun z ↦ by have := sq_abs (addCircleDeriv u z); nlinarith
    have hc1 : Integrable (fun z ↦ addCircleDeriv u z ^ 2) ν :=
      (hdu_cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hc2 : Integrable (fun z ↦ 2 * m * |addCircleDeriv u z|) ν :=
      (hdu_cont.abs.const_mul (2 * m)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have ha1 := integral_add (hc1.sub hc2) (integrable_const (m ^ 2))
    have ha2 := integral_sub hc1 hc2
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2
    rw [hexp, ha1, ha2, integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hnn
    nlinarith
  exact hstep1.trans (hhaar ▸ mul_le_mul_of_nonneg_left hcs hTpos.le)

end AddCircleCalculus

end AddCircle

/-! ### Logarithmic Sobolev inequalities on `AddCircle T` and `UnitAddCircle` -/

namespace MeasureTheory.Measure

open AddCircle

private lemma integrable_of_continuous_compact_circle {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma entropy_smul_ofReal_circle {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℝ} (hT : 0 < T) (f : X → ℝ) :
    (ENNReal.ofReal T • μ).entropy f + Real.log T * ∫ x, f x ∂(ENNReal.ofReal T • μ) =
      T * μ.entropy f := by
  rw [entropy_smul_measure μ (ENNReal.ofReal T) f, integral_smul_measure,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  ring

section CircleLSI

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Logarithmic Sobolev inequality on `AddCircle T` (normalized Haar probability measure)**:
for every `T > 0` and every `u : AddCircle T → ℝ` with `C¹` periodic lift,
`haarAddCircle.entropy (u²) ≤ 10 * T² * ∫ (addCircleDeriv u)² ∂haarAddCircle`. -/
theorem entropy_haarAddCircle_sq_le {u : AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) :
    (AddCircle.haarAddCircle (T := T)).entropy (fun x ↦ u x ^ 2) ≤
      10 * T ^ 2 * ∫ x, addCircleDeriv u x ^ 2 ∂AddCircle.haarAddCircle := by
  have hTpos : 0 < T := hT.out
  let ν : Measure (AddCircle T) := AddCircle.haarAddCircle
  have hu_cont : Continuous u := continuous_of_continuous_addCircle_coe hu.continuous
  have hu2_int : Integrable (fun x ↦ u x ^ 2) ν :=
    integrable_of_continuous_compact_circle (hu_cont.pow 2)
  have hu2log_int : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) ν :=
    integrable_of_continuous_compact_circle (Real.continuous_mul_log.comp (hu_cont.pow 2))
  set m : ℝ := ∫ y, u y ∂ν
  set I : ℝ := ∫ x, addCircleDeriv u x ^ 2 ∂ν
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  set B : ℝ := T * Real.sqrt I
  have hB0 : 0 ≤ B := mul_nonneg hTpos.le (Real.sqrt_nonneg _)
  have hB2 : B ^ 2 = T ^ 2 * I := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt hI0]
  have hdev : ∀ x : AddCircle T, |u x - m| ≤ B := abs_sub_integral_haarAddCircle_le hu
  rcases le_or_gt |m| B with hmB | hmB
  · have hbdd : ∀ x : AddCircle T, u x ^ 2 ≤ 4 * B ^ 2 := fun x ↦ by
      have habs : |u x| ≤ 2 * B := by
        calc |u x| = |(u x - m) + m| := by ring_nf
          _ ≤ |u x - m| + |m| := abs_add_le _ _
          _ ≤ B + B := add_le_add (hdev x) hmB
          _ = 2 * B := by ring
      rw [← sq_abs]
      nlinarith [abs_nonneg (u x)]
    calc ν.entropy (fun x ↦ u x ^ 2)
        ≤ 4 * B ^ 2 := entropy_le_of_bdd hu2_int hu2log_int (fun x ↦ sq_nonneg _) hbdd
      _ = 4 * T ^ 2 * I := by rw [hB2]; ring
      _ ≤ 10 * T ^ 2 * I := by nlinarith [mul_nonneg (sq_nonneg T) hI0]
  · have hm_pos : 0 < |m| := hB0.trans_lt hmB
    have hm_ne : m ≠ 0 := abs_pos.mp hm_pos
    let w : AddCircle T → ℝ := fun x ↦ (u x - m) / m
    have hw_cont : Continuous w := (hu_cont.sub continuous_const).div_const m
    have hw_int : Integrable w ν := integrable_of_continuous_compact_circle hw_cont
    have hw_mean : ∫ x, w x ∂ν = 0 := by
      dsimp only [w]
      rw [integral_div, integral_sub (integrable_of_continuous_compact_circle hu_cont)
        (integrable_const m), integral_const, probReal_univ, smul_eq_mul, one_mul]
      simp [m]
    have hw_bdd : ∀ᵐ x ∂ν, |w x| ≤ 1 := Eventually.of_forall fun x ↦ by
      dsimp only [w]
      rw [abs_div, div_le_one hm_pos]
      exact (hdev x).trans hmB.le
    have h1w_cont : Continuous fun x : AddCircle T ↦ (1 + w x) ^ 2 :=
      (continuous_const.add hw_cont).pow 2
    have hscale : (fun x : AddCircle T ↦ u x ^ 2) = fun x ↦ m ^ 2 * (1 + w x) ^ 2 :=
      funext fun x ↦ by
        have : 1 + w x = u x / m := by dsimp only [w]; field_simp; ring
        rw [this]; field_simp
    have hw2_eq : ∀ x : AddCircle T, m ^ 2 * w x ^ 2 = (u x - m) ^ 2 := fun x ↦ by
      dsimp only [w]; field_simp
    have hsub_le : ∫ x, (u x - m) ^ 2 ∂ν ≤ B ^ 2 := by
      calc ∫ x, (u x - m) ^ 2 ∂ν
          ≤ ∫ _, B ^ 2 ∂ν := integral_mono
              (integrable_of_continuous_compact_circle ((hu_cont.sub continuous_const).pow 2))
              (integrable_const _) fun x ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdev x) 2
        _ = B ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hscale, entropy_const_mul ν (m ^ 2) _ (integrable_of_continuous_compact_circle h1w_cont)
      (integrable_of_continuous_compact_circle (Real.continuous_mul_log.comp h1w_cont))]
    calc m ^ 2 * ν.entropy (fun x ↦ (1 + w x) ^ 2)
        ≤ m ^ 2 * (10 * ∫ x, w x ^ 2 ∂ν) :=
          mul_le_mul_of_nonneg_left (entropy_one_add_sq_le hw_int hw_mean hw_bdd) (sq_nonneg m)
      _ = 10 * (m ^ 2 * ∫ x, w x ^ 2 ∂ν) := by ring
      _ = 10 * ∫ x, (m ^ 2 * w x ^ 2) ∂ν := by rw [integral_const_mul]
      _ = 10 * ∫ x, (u x - m) ^ 2 ∂ν := by simp_rw [hw2_eq]
      _ ≤ 10 * B ^ 2 := by linarith
      _ = 10 * T ^ 2 * I := by rw [hB2]; ring

/-- **Fisher-information logarithmic Sobolev inequality on `AddCircle T` (normalized Haar
probability measure)**: for every `T > 0` and every strictly positive `g : AddCircle T → ℝ` with
`C¹` lift, `haarAddCircle.entropy g ≤ (5 / 2) * T² * ∫ (addCircleDeriv g)² / g ∂haarAddCircle`. -/
theorem entropy_haarAddCircle_le_fisher {g : AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : AddCircle T)) (hg_pos : ∀ x, 0 < g x) :
    (AddCircle.haarAddCircle (T := T)).entropy g ≤
      (5 / 2) * T ^ 2 * ∫ x, addCircleDeriv g x ^ 2 / g x ∂AddCircle.haarAddCircle := by
  let u : AddCircle T → ℝ := fun x ↦ Real.sqrt (g x)
  have hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T) :=
    hg.sqrt fun s ↦ (hg_pos _).ne'
  have hu2 : (fun x ↦ u x ^ 2) = g := funext fun x ↦ Real.sq_sqrt (hg_pos x).le
  have hderiv : ∀ x : AddCircle T,
      addCircleDeriv u x ^ 2 = (1 / 4 : ℝ) * (addCircleDeriv g x ^ 2 / g x) := fun x ↦ by
    rw [addCircleDeriv_sqrt hg hg_pos x, div_pow, mul_pow, Real.sq_sqrt (hg_pos x).le]
    ring
  calc (AddCircle.haarAddCircle (T := T)).entropy g
      = (AddCircle.haarAddCircle (T := T)).entropy (fun x ↦ u x ^ 2) := by rw [hu2]
    _ ≤ 10 * T ^ 2 * ∫ x, addCircleDeriv u x ^ 2 ∂AddCircle.haarAddCircle :=
        entropy_haarAddCircle_sq_le hu
    _ = (5 / 2) * T ^ 2 * ∫ x, addCircleDeriv g x ^ 2 / g x ∂AddCircle.haarAddCircle := by
        simp_rw [hderiv]; rw [integral_const_mul]; ring

/-- **Mass-rescaled logarithmic Sobolev inequality on `AddCircle T` (Haar `volume`, all `T > 0`)**:
for every `T > 0` and every `u : AddCircle T → ℝ` with `C¹` lift,
`volume.entropy (u²) + log T * ∫ u² ≤ 10 * T² * ∫ (addCircleDeriv u)²`. -/
theorem entropy_addCircle_sq_add_log_mul_integral_le {u : AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) :
    (volume : Measure (AddCircle T)).entropy (fun x ↦ u x ^ 2) +
        Real.log T * ∫ x : AddCircle T, u x ^ 2 ≤
      10 * T ^ 2 * ∫ x : AddCircle T, addCircleDeriv u x ^ 2 := by
  have hTpos : 0 < T := hT.out
  rw [AddCircle.volume_eq_smul_haarAddCircle, entropy_smul_ofReal_circle hTpos,
    integral_smul_measure, ENNReal.toReal_ofReal hTpos.le, smul_eq_mul]
  calc T * (AddCircle.haarAddCircle (T := T)).entropy (fun x ↦ u x ^ 2)
      ≤ T * (10 * T ^ 2 * ∫ x, addCircleDeriv u x ^ 2 ∂AddCircle.haarAddCircle) :=
        mul_le_mul_of_nonneg_left (entropy_haarAddCircle_sq_le hu) hTpos.le
    _ = 10 * T ^ 2 * (T * ∫ x, addCircleDeriv u x ^ 2 ∂AddCircle.haarAddCircle) := by ring

/-- **Mass-rescaled Fisher-information inequality on `AddCircle T` (Haar `volume`, all `T > 0`)**:
for every `T > 0` and every strictly positive `g : AddCircle T → ℝ` with `C¹` lift,
`volume.entropy g + log T * ∫ g ≤ (5 / 2) * T² * ∫ (addCircleDeriv g)² / g`. -/
theorem entropy_addCircle_add_log_mul_integral_le_fisher {g : AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : AddCircle T)) (hg_pos : ∀ x, 0 < g x) :
    (volume : Measure (AddCircle T)).entropy g + Real.log T * ∫ x : AddCircle T, g x ≤
      (5 / 2) * T ^ 2 * ∫ x : AddCircle T, addCircleDeriv g x ^ 2 / g x := by
  have hTpos : 0 < T := hT.out
  rw [AddCircle.volume_eq_smul_haarAddCircle, entropy_smul_ofReal_circle hTpos,
    integral_smul_measure, ENNReal.toReal_ofReal hTpos.le, smul_eq_mul]
  calc T * (AddCircle.haarAddCircle (T := T)).entropy g
      ≤ T * ((5 / 2) * T ^ 2 * ∫ x, addCircleDeriv g x ^ 2 / g x ∂AddCircle.haarAddCircle) :=
        mul_le_mul_of_nonneg_left (entropy_haarAddCircle_le_fisher hg hg_pos) hTpos.le
    _ = (5 / 2) * T ^ 2 *
          (T * ∫ x, addCircleDeriv g x ^ 2 / g x ∂AddCircle.haarAddCircle) := by ring

/-- **Logarithmic Sobolev inequality on `AddCircle T` (Haar `volume` of total mass `T ≥ 1`)**:
when `1 ≤ T`, `volume.entropy (u²) ≤ 10 * T² * ∫ (addCircleDeriv u)²` for every `u` with `C¹`
periodic lift. -/
theorem entropy_addCircle_sq_le (hT1 : 1 ≤ T) {u : AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) :
    (volume : Measure (AddCircle T)).entropy (fun x ↦ u x ^ 2) ≤
      10 * T ^ 2 * ∫ x : AddCircle T, addCircleDeriv u x ^ 2 := by
  have hshift := entropy_addCircle_sq_add_log_mul_integral_le hu
  have hnn : 0 ≤ Real.log T * ∫ x : AddCircle T, u x ^ 2 :=
    mul_nonneg (Real.log_nonneg hT1) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- **Fisher-information logarithmic Sobolev inequality on `AddCircle T` (Haar `volume`, `T ≥ 1`)**:
when `1 ≤ T`, `volume.entropy g ≤ (5 / 2) * T² * ∫ (addCircleDeriv g)² / g` for every strictly
positive `g : AddCircle T → ℝ` with `C¹` lift. -/
theorem entropy_addCircle_le_fisher (hT1 : 1 ≤ T) {g : AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : AddCircle T)) (hg_pos : ∀ x, 0 < g x) :
    (volume : Measure (AddCircle T)).entropy g ≤
      (5 / 2) * T ^ 2 * ∫ x : AddCircle T, addCircleDeriv g x ^ 2 / g x := by
  have hshift := entropy_addCircle_add_log_mul_integral_le_fisher hg hg_pos
  have hnn : 0 ≤ Real.log T * ∫ x : AddCircle T, g x :=
    mul_nonneg (Real.log_nonneg hT1) (integral_nonneg fun x ↦ (hg_pos x).le)
  linarith

/-- **Sharpness of `1 ≤ T` for unshifted Haar `volume` on `AddCircle T`**: when `0 < T < 1`, no
constant `C : ℝ` satisfies `volume.entropy (u²) ≤ C * ∫ (addCircleDeriv u)²` for all `C¹` functions
on `AddCircle T`, since `u ≡ 1` has `volume.entropy (1²) = -T * log T > 0` and zero derivative. -/
theorem not_forall_entropy_addCircle_sq_le_of_lt_one (hTlt : T < 1) (C : ℝ) :
    ¬ ∀ u : AddCircle T → ℝ, (ContDiff ℝ 1 fun s : ℝ ↦ u (s : AddCircle T)) →
      (volume : Measure (AddCircle T)).entropy (fun x ↦ u x ^ 2) ≤
        C * ∫ x : AddCircle T, addCircleDeriv u x ^ 2 := by
  intro h
  have h1 := h (fun _ ↦ 1) contDiff_const
  have hent : (volume : Measure (AddCircle T)).entropy (fun _ : AddCircle T ↦ (1 : ℝ) ^ 2) =
      -(T * Real.log T) := by
    simp [entropy_def, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hT.out.le]
  have hder : ∫ x : AddCircle T, addCircleDeriv (fun _ ↦ (1 : ℝ)) x ^ 2 = 0 := by
    simp [addCircleDeriv_apply]
  rw [hent, hder, mul_zero] at h1
  have hneg : Real.log T < 0 := Real.log_neg hT.out hTlt
  nlinarith [mul_neg_of_pos_of_neg hT.out hneg]

/-- **Logarithmic Sobolev inequality on `UnitAddCircle`**: for every `u : UnitAddCircle → ℝ` with
`C¹` lift, `volume.entropy (u²) ≤ 10 * ∫ (addCircleDeriv u)²`. -/
theorem entropy_unitAddCircle_sq_le {u : UnitAddCircle → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : UnitAddCircle)) :
    (volume : Measure UnitAddCircle).entropy (fun x ↦ u x ^ 2) ≤
      10 * ∫ x : UnitAddCircle, addCircleDeriv u x ^ 2 := by
  simpa using entropy_addCircle_sq_le (T := 1) le_rfl hu

/-- **Fisher-information logarithmic Sobolev inequality on `UnitAddCircle`**: for every strictly
positive `g : UnitAddCircle → ℝ` with `C¹` lift,
`volume.entropy g ≤ (5 / 2) * ∫ (addCircleDeriv g)² / g`. -/
theorem entropy_unitAddCircle_le_fisher {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle)) (hg_pos : ∀ x, 0 < g x) :
    (volume : Measure UnitAddCircle).entropy g ≤
      (5 / 2) * ∫ x : UnitAddCircle, addCircleDeriv g x ^ 2 / g x := by
  simpa using entropy_addCircle_le_fisher (T := 1) le_rfl hg hg_pos

end CircleLSI

/-! ### Domain-authentic `[Nontrivial]` witnesses on `UnitAddCircle` -/

section CircleWitnesses

private lemma toCircle_coe_re_eq_cos_circle (s : ℝ) :
    (AddCircle.toCircle (s : UnitAddCircle) : ℂ).re = Real.cos (2 * Real.pi * s) := by
  have h := AddCircle.fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := s)
  rw [AddCircle.fourier_one] at h
  rw [show (AddCircle.toCircle (s : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Smooth strictly positive density `x ↦ 2 + cos(2π x)` on `UnitAddCircle`. -/
def circleCosineDensity (x : UnitAddCircle) : ℝ :=
  2 + (AddCircle.toCircle x : ℂ).re

/-- Function-level unfolding of `MeasureTheory.Measure.circleCosineDensity`. -/
theorem circleCosineDensity_def :
    circleCosineDensity = fun x ↦ 2 + (AddCircle.toCircle x : ℂ).re := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.Measure.circleCosineDensity`. -/
@[simp, grind =]
theorem circleCosineDensity_apply (x : UnitAddCircle) :
    circleCosineDensity x = 2 + (AddCircle.toCircle x : ℂ).re := by
  rfl

/-- `circleCosineDensity` is strictly positive everywhere on `UnitAddCircle` (`≥ 1 > 0`). -/
theorem circleCosineDensity_pos (x : UnitAddCircle) : 0 < circleCosineDensity x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleCosineDensity_apply, toCircle_coe_re_eq_cos_circle]
  linarith [Real.neg_one_le_cos (2 * Real.pi * s)]

/-- The periodic lift of `circleCosineDensity` is `C¹` on `ℝ`. -/
theorem contDiff_circleCosineDensity_coe :
    ContDiff ℝ 1 fun s : ℝ ↦ circleCosineDensity (s : UnitAddCircle) := by
  rw [show (fun s : ℝ ↦ circleCosineDensity (s : UnitAddCircle)) =
      fun s : ℝ ↦ 2 + Real.cos (2 * Real.pi * s) from
      funext fun s ↦ by rw [circleCosineDensity_apply, toCircle_coe_re_eq_cos_circle]]
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Evaluation of `circleCosineDensity` at `0 : UnitAddCircle`. -/
theorem circleCosineDensity_zero :
    circleCosineDensity ((0 : ℝ) : UnitAddCircle) = 3 := by
  rw [circleCosineDensity_apply, toCircle_coe_re_eq_cos_circle]
  simp
  norm_num

/-- Evaluation of `circleCosineDensity` at `1 / 2 : UnitAddCircle`. -/
theorem circleCosineDensity_one_half :
    circleCosineDensity ((1 / 2 : ℝ) : UnitAddCircle) = 1 := by
  rw [circleCosineDensity_apply, toCircle_coe_re_eq_cos_circle,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  norm_num

/-- `circleCosineDensity` has strictly positive functional entropy on `UnitAddCircle`. -/
theorem entropy_circleCosineDensity_pos :
    0 < (volume : Measure UnitAddCircle).entropy circleCosineDensity := by
  have hcont : Continuous circleCosineDensity :=
    continuous_of_continuous_addCircle_coe contDiff_circleCosineDensity_coe.continuous
  have hg_int : Integrable circleCosineDensity (volume : Measure UnitAddCircle) :=
    integrable_of_continuous_compact_circle hcont
  have hglog_int : Integrable (fun x ↦ circleCosineDensity x * Real.log (circleCosineDensity x))
      (volume : Measure UnitAddCircle) :=
    integrable_of_continuous_compact_circle (Real.continuous_mul_log.comp hcont)
  have hg0 : 0 ≤ᵐ[volume] circleCosineDensity :=
    Eventually.of_forall fun x ↦ (circleCosineDensity_pos x).le
  have hnn := entropy_nonneg volume hg0 hg_int hglog_int
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hae := (entropy_eq_zero_iff volume hg0 hg_int hglog_int).mp hzero.symm
  have heq : circleCosineDensity = fun _ ↦ ∫ y : UnitAddCircle, circleCosineDensity y :=
    hcont.ae_eq_iff_eq volume continuous_const |>.mp hae
  have hsame : circleCosineDensity ((0 : ℝ) : UnitAddCircle) =
      circleCosineDensity ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [congrFun heq, congrFun heq]
  linarith [circleCosineDensity_zero, circleCosineDensity_one_half]

/-- Explicit `[Nontrivial]` positive and zero-entropy witnesses on `UnitAddCircle` satisfying the
Fisher-information logarithmic Sobolev inequality. -/
theorem exists_unitAddCircle_entropy_pos_and_zero :
    Nontrivial UnitAddCircle ∧
      ∃ gPos gZero : UnitAddCircle → ℝ,
        (∀ x, 0 < gPos x) ∧ (∀ x, 0 < gZero x) ∧
        (ContDiff ℝ 1 fun s : ℝ ↦ gPos (s : UnitAddCircle)) ∧
        (ContDiff ℝ 1 fun s : ℝ ↦ gZero (s : UnitAddCircle)) ∧
        0 < (volume : Measure UnitAddCircle).entropy gPos ∧
        (volume : Measure UnitAddCircle).entropy gPos ≤
          (5 / 2) * ∫ x : UnitAddCircle, addCircleDeriv gPos x ^ 2 / gPos x ∧
        (volume : Measure UnitAddCircle).entropy gZero = 0 := by
  have hnt : Nontrivial UnitAddCircle := ⟨((0 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle),
    fun h ↦ by
      have := congrArg circleCosineDensity h
      linarith [circleCosineDensity_zero, circleCosineDensity_one_half]⟩
  exact ⟨hnt, circleCosineDensity, fun _ ↦ 1,
    circleCosineDensity_pos, fun _ ↦ zero_lt_one,
    contDiff_circleCosineDensity_coe, contDiff_const,
    entropy_circleCosineDensity_pos,
    entropy_unitAddCircle_le_fisher contDiff_circleCosineDensity_coe circleCosineDensity_pos,
    entropy_const_of_isProbabilityMeasure (volume : Measure UnitAddCircle) 1⟩

end CircleWitnesses

end MeasureTheory.Measure
