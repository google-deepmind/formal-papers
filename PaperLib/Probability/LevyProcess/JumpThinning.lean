module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import PaperLib.Probability.LevyProcess.LargeJumps
public import PaperLib.Probability.LevyProcess.RealExponentialMoments
public import PaperLib.Probability.LevyProcess.RealLevySemigroup
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.Lp
import TauCeti.MeasureTheory.Integral.Prod.MulLog
import TauCeti.MeasureTheory.Integral.Prod.Support
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.MeasureTheory.Integral.Prod.WeightedSeries

/-!
# Large-Jump Thinning Independence and Compound Poisson Law for Real Lévy Processes

Establishes the Lévy–Itô thinning theorem for real càdlàg Lévy processes at any positive jump
threshold `a > 0`: finiteness of `ν.restrict (Set.Ici a)`, the joint characteristic-function
factorization of `smallJumpPart ξ a t` and `largeJumpPart (ξ ·) a t`, the compound Poisson
semigroup law of `largeJumpPart (ξ ·) a t`, and independence at any fixed time `t ≥ 0`.

## Main declarations

* `ProbabilityTheory.isFiniteMeasure_levy_restrict_Ici`: finiteness of `ν.restrict (Set.Ici a)`.
* `ProbabilityTheory.joint_charFun_small_large_of_nonneg`: joint Fourier factorization.
* `ProbabilityTheory.charFun_largeJumpPart`: characteristic function of `largeJumpPart`.
* `ProbabilityTheory.hasLaw_largeJumpPart_compoundPoissonSemigroup`: compound Poisson law.
* `ProbabilityTheory.indepFun_smallJumpPart_largeJumpPart_at`: independence at `t ≥ 0`.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

namespace ProbabilityTheory

section ThinningAndCanonicalCPP

private def jumpRamp (a ε x : ℝ) : ℝ :=
  if x ≤ a - ε then 0 else if x ≤ a then ((x - (a - ε)) / ε) * x else x

private lemma continuous_jumpRamp {a ε : ℝ} (hε : 0 < ε) : Continuous (jumpRamp a ε) := by
  unfold jumpRamp
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun x hx ↦ ?_
  · refine Continuous.if_le (((continuous_id.sub continuous_const).div_const ε).mul continuous_id)
      continuous_id continuous_id continuous_const fun x hx ↦ ?_
    simp [hx, div_self hε.ne']
  · simp [hx, hε.le]

private lemma jumpRamp_of_le {a ε x : ℝ} (hx : x ≤ a - ε) : jumpRamp a ε x = 0 := by
  simp [jumpRamp, hx]

private lemma jumpRamp_of_ge {a ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : a ≤ x) :
    jumpRamp a ε x = x := by
  have h1 : ¬ x ≤ a - ε := by linarith
  rcases hx.eq_or_lt with rfl | hgt
  · simp [jumpRamp, h1, div_self hε.ne']
  · simp [jumpRamp, h1, hgt.not_ge]

private lemma tendsto_rampSum {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ ∑ s ∈ (finite_largeJumpSet hf (show 0 < a - a / ((m : ℝ) + 4) by
        have : a / ((m : ℝ) + 4) ≤ a / 4 := div_le_div_of_nonneg_left ha.le (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith) t).toFinset, jumpRamp a (a / ((m : ℝ) + 4)) (pathJump f s))
      atTop (𝓝 (largeJumpPart f a t)) := by
  let ε (m : ℕ) : ℝ := a / ((m : ℝ) + 4)
  have hε_pos (m : ℕ) : 0 < ε m := by dsimp only [ε]; positivity
  have hε_le (m : ℕ) : ε m ≤ a / 4 := div_le_div_of_nonneg_left ha.le (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hδ_pos (m : ℕ) : 0 < a - ε m := by linarith [hε_le m]
  let S := (finite_largeJumpSet hf (by positivity : 0 < a / 2) t).toFinset
  let L := (S.filter (fun s ↦ pathJump f s < a)).image (pathJump f)
  have hM : ∃ M : ℕ, ∀ s ∈ S, pathJump f s < a → pathJump f s ≤ a - ε M := by
    by_cases hL : L.Nonempty
    · let gap := a - L.max' hL
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem L hL)
      have hgap : 0 < gap := sub_pos.mpr (hy_eq ▸ (Finset.mem_filter.mp hy).2)
      obtain ⟨M, hM⟩ := exists_nat_gt (a / gap)
      refine ⟨M, fun s hs hlt ↦ ?_⟩
      have hεM : ε M < gap := by
        dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
        have h1 : a < gap * (M : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hgap).mp hM
        linarith [show 0 < 4 * gap by positivity]
      linarith [Finset.le_max' L _
        (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩, rfl⟩)]
    · exact ⟨0, fun s hs hlt ↦ False.elim (hL ⟨pathJump f s,
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩, rfl⟩⟩)⟩
  obtain ⟨M, hM⟩ := hM
  rw [largeJumpPart_eq_sum hf ha t]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
  have hεm : ε m ≤ ε M := by dsimp only [ε]; gcongr
  have hδm : a / 2 ≤ a - ε m := by linarith [hε_le m]
  have hsub : (finite_largeJumpSet hf ha t).toFinset ⊆
      (finite_largeJumpSet hf (hδ_pos m) t).toFinset := fun s hs ↦ by
    simp only [Set.Finite.mem_toFinset, mem_largeJumpSet_iff] at hs ⊢
    exact ⟨hs.1, by linarith [hε_pos m, hs.2]⟩
  dsimp only; rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Set.Finite.mem_toFinset, mem_largeJumpSet_iff] at hs
    exact (jumpRamp_of_ge (hε_pos m) hs.2).symm
  · intro s hs hnot
    simp only [Set.Finite.mem_toFinset, mem_largeJumpSet_iff] at hs
    have hs_lt : pathJump f s < a := by
      by_contra! hge
      exact hnot ((finite_largeJumpSet hf ha t).mem_toFinset.mpr
        ((mem_largeJumpSet_iff f a t s).mpr ⟨hs.1, hge⟩))
    have hsS : s ∈ S := (finite_largeJumpSet hf (by positivity : 0 < a / 2) t).mem_toFinset.mpr
      ((mem_largeJumpSet_iff f (a / 2) t s).mpr ⟨hs.1, hδm.trans hs.2⟩)
    exact jumpRamp_of_le ((hM s hsS hs_lt).trans (by linarith))

private lemma one_sub_sinc_eq_integral (x : ℝ) :
    (1 - Real.sinc x : ℂ) =
      (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1, (1 - Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (((s * x : ℝ) : ℂ) * Complex.I))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const _ _) hi,
    intervalIntegral.integral_const, Complex.real_smul]
  have hsinc : ∫ s in (-1 : ℝ)..1, Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) =
      2 * (Real.sinc x : ℂ) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.sinc_zero]; norm_num
    · have h1 := intervalIntegral.integral_comp_mul_right
        (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) hx (a := (-1 : ℝ)) (b := 1)
      simp only [neg_one_mul, one_mul, Complex.real_smul, Complex.ofReal_inv] at h1
      rw [h1, integral_exp_mul_I_eq_sinc x]; field_simp [Complex.ofReal_ne_zero.mpr hx]
  rw [hsinc]; push_cast; ring

private lemma one_sub_sinc_le_two_min (x : ℝ) :
    0 ≤ 1 - Real.sinc x ∧ 1 - Real.sinc x ≤ 2 * min (1 : ℝ) (x ^ 2) := by
  refine ⟨sub_nonneg.mpr (Real.sinc_le_one x), ?_⟩
  rw [mul_min_of_nonneg _ _ zero_le_two]
  refine le_min (by linarith [Real.neg_one_le_sinc x]) ?_
  have hre := congrArg Complex.re (one_sub_sinc_eq_integral x)
  have hi : IntervalIntegrable (fun s : ℝ ↦ (1 : ℂ) - Complex.exp (((s * x : ℝ) : ℂ) * Complex.I))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hre_int : ((1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1,
      (1 - Complex.exp (((s * x : ℝ) : ℂ) * Complex.I))).re =
      (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, (1 - Real.cos (s * x)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi]
    simp only [Complex.reCLM_apply, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  rw [show (1 - Real.sinc x : ℂ).re = 1 - Real.sinc x by norm_cast, hre_int] at hre
  have hmono : ∫ s in (-1 : ℝ)..1, (1 - Real.cos (s * x)) ≤
      ∫ _ in (-1 : ℝ)..1, (x ^ 2 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable continuous_const _ _) fun s hs ↦ ?_
    have hcos : 1 - Real.cos (s * x) ≤ (s * x) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := s * x)]
    nlinarith [sq_nonneg x, show s ^ 2 ≤ 1 by nlinarith [hs.1, hs.2]]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith [sq_nonneg x]

private lemma lower_bound_one_sub_sinc {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ x, δ ≤ x → c ≤ 1 - Real.sinc x := by
  by_cases hδ2 : 2 < δ
  · refine ⟨1 / 2, by positivity, fun x hx ↦ ?_⟩
    have hsinc : Real.sinc x ≤ 1 / 2 := (Real.sinc_le_inv_abs (by linarith)).trans
      (by rw [abs_of_pos (by linarith)]; exact inv_le_of_inv_le₀ (by positivity) (by linarith))
    linarith
  · obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (not_lt.mp hδ2))
      (continuous_const.sub Real.continuous_sinc).continuousOn
    have hx₀_pos : 0 < x₀ := hδ.trans_le hx₀.1
    have hpos0 : 0 < 1 - Real.sinc x₀ := by
      rw [sub_pos, Real.sinc_of_ne_zero hx₀_pos.ne', div_lt_one hx₀_pos]; exact Real.sin_lt hx₀_pos
    refine ⟨min (1 / 2) (1 - Real.sinc x₀), lt_min (by positivity) hpos0, fun x hx ↦ ?_⟩
    by_cases hx2 : x ≤ 2
    · exact (min_le_right _ _).trans (hmin ⟨hx, hx2⟩)
    · have hsinc : Real.sinc x ≤ 1 / 2 := (Real.sinc_le_inv_abs (by linarith)).trans
        (by rw [abs_of_pos (by linarith)]
            exact inv_le_of_inv_le₀ (by positivity) (by linarith [not_le.mp hx2]))
      exact (min_le_left _ _).trans (by linarith)

private lemma integrable_min_one_sq {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2)) ν :=
  ⟨Continuous.aestronglyMeasurable (by fun_prop), (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x ↦ le_min zero_le_one (sq_nonneg x))).mpr
    (by simpa only [min_comm, Real.norm_eq_abs, sq_abs] using (isLevyMeasure_iff.mp hν).2)⟩

private lemma charFun_withDensity_one_sub_sinc (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    charFun (μ.withDensity fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) u =
      (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1, (charFun μ u - charFun μ (u + s)) := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (1 - Real.sinc x)).toReal •
      Complex.exp (↑(inner ℝ x u) * Complex.I)) = fun x : ℝ ↦
      (1 / 2 : ℂ) * ∫ s in Ioc (-1 : ℝ) 1,
        (Complex.exp (((x * u : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((x * (u + s) : ℝ) : ℂ) * Complex.I)) := by
    ext x
    rw [ENNReal.toReal_ofReal (one_sub_sinc_le_two_min x).1, Complex.real_smul]; push_cast
    rw [one_sub_sinc_eq_integral x, mul_assoc, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    congr 2; ext s; rw [sub_mul, one_mul, ← Complex.exp_add]
    simp only [RCLike.inner_apply, conj_trivial]; congr 2 <;> push_cast <;> ring
  rw [heq, integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  congr 1
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (((p.1 * u : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((p.1 * (u + p.2) : ℝ) : ℂ) * Complex.I))
      (μ.prod (volume.restrict (Ioc (-1 : ℝ) 1))) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 2 (ae_of_all _ fun _ ↦
      (norm_sub_le _ _).trans_eq (by simp only [Complex.norm_exp_ofReal_mul_I]; norm_num))
  rw [integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hi (v : ℝ) : Integrable (fun x : ℝ ↦ Complex.exp (((x * v : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [integral_sub (hi u) (hi (u + s)), charFun_apply, charFun_apply]
  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x ↦ ?_) <;>
    simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma continuous_realLevyExponent (τ : RealLevyTriplet) : Continuous (realLevyExponent τ) :=
  (continuous_levyKhintchineExponent τ.toLevyTriplet |>.comp realEquivEuc1.continuous).congr
    fun u ↦ (realLevyExponent_eq_levyKhintchineExponent τ u).symm

private lemma isFiniteMeasure_withDensity_one_sub_sinc (σ : RealLevyTriplet) :
    IsFiniteMeasure (σ.levyMeasure.withDensity fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) := by
  refine isFiniteMeasure_withDensity ?_
  have hle : (fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) ≤
      fun x ↦ ENNReal.ofReal (2 * min (1 : ℝ) (x ^ 2)) :=
    fun x ↦ ENNReal.ofReal_le_ofReal (one_sub_sinc_le_two_min x).2
  have hfin : (∫⁻ x, ENNReal.ofReal (2 * min (1 : ℝ) (x ^ 2)) ∂σ.levyMeasure) < ∞ := by
    refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_)
      ((integrable_min_one_sq σ.isLevyMeasure).const_mul 2).2
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg zero_le_two
      (le_min zero_le_one (sq_nonneg x)))]
  exact ((lintegral_mono hle).trans_lt hfin).ne

private lemma tendsto_nat_add_one_mul_cexp_div_sub_one (c : ℂ) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) * (Complex.exp (c / ((N + 1 : ℕ) : ℂ)) - 1))
      atTop (𝓝 c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h0 : Tendsto (fun N : ℕ ↦ c / ((N + 1 : ℕ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (.of_forall fun N ↦ div_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)))
      have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hmul : Tendsto (fun N : ℕ ↦ c * ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (c * 0)) :=
        tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0 |>.comp hinv)
      rw [mul_zero] at hmul
      exact hmul.congr fun N ↦ by push_cast; rw [div_eq_mul_inv]
    have hs := ((Complex.hasDerivAt_exp 0).tendsto_slope_zero).comp h0
    simp only [zero_add, Complex.exp_zero, smul_eq_mul] at hs
    have hsc := hs.const_mul c; rw [mul_one] at hsc
    refine hsc.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    field_simp [hc, (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N) : ((N + 1 : ℕ) : ℂ) ≠ 0)]

private lemma measurable_realLevyKernel_prod :
    Measurable (fun p : ℝ × ℝ ↦ realLevyKernel p.1 p.2) := by
  have hind : Measurable (fun x : ℝ ↦ Set.indicator {y : ℝ | |y| ≤ 1} id x) :=
    measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)
  simp_rw [realLevyKernel_def]
  exact ((Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_snd.mul measurable_fst)).mul measurable_const)).sub
    measurable_const).sub ((Complex.continuous_ofReal.measurable.comp
    (measurable_fst.mul (hind.comp measurable_snd))).mul measurable_const)

private lemma integral_dirac_add_withDensity_sinc (σ : RealLevyTriplet) {c t : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) (φ : ℝ → ℂ) (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∫ x, φ x ∂(ENNReal.ofReal c • Measure.dirac 0 +
      ((ENNReal.ofReal t) • σ.levyMeasure).withDensity
        fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) =
      (c : ℂ) * φ 0 + (t : ℂ) * ∫ x, ((1 - Real.sinc x : ℝ) : ℂ) * φ x ∂σ.levyMeasure := by
  have := sigmaFinite_of_isLevyMeasure σ.isLevyMeasure
  have _ := isFiniteMeasure_withDensity_one_sub_sinc σ
  have _ : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac (0 : ℝ)) :=
    ⟨by simp [smul_apply, smul_eq_mul]⟩
  have _ : IsFiniteMeasure (((ENNReal.ofReal t) • σ.levyMeasure).withDensity
      fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) := by
    rw [MeasureTheory.withDensity_smul_measure]; refine ⟨?_⟩; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)
  have hi1 : Integrable φ (ENNReal.ofReal c • Measure.dirac 0) :=
    Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ hB)
  have hi2 : Integrable φ (((ENNReal.ofReal t) • σ.levyMeasure).withDensity
      fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) :=
    Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hc, Complex.real_smul, MeasureTheory.withDensity_smul_measure,
    integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal ht, Complex.real_smul]
  congr 2; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (one_sub_sinc_le_two_min x).1, Complex.real_smul]

private lemma tendsto_integral_sinc_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {t : ℝ} (ht : 0 ≤ t)
    (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) *
        ∫ ω, ((1 - Real.sinc (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) : ℝ) : ℂ) *
          F (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P)
      atTop (𝓝 ((t * hξ.realLevyTriplet.var / 6 : ℂ) * F 0 +
        (t : ℂ) * ∫ x, ((1 - Real.sinc x : ℝ) : ℂ) * F x ∂hξ.realLevyTriplet.levyMeasure)) := by
  have hprob := hξ.isProbabilityMeasure; let σ := hξ.realLevyTriplet
  have := sigmaFinite_of_isLevyMeasure σ.isLevyMeasure
  let μ_N (N : ℕ) : Measure ℝ := P.map (ξ (t / ((N + 1 : ℕ) : ℝ)))
  have hμ_N (N : ℕ) : IsProbabilityMeasure (μ_N N) :=
    (Measure.isProbabilityMeasure_map_iff (hξ.measurable_eval (by positivity)).aemeasurable).mpr
      hprob
  let ρ_N (N : ℕ) : Measure ℝ :=
    ((N + 1 : ℕ) : ℝ≥0∞) • ((μ_N N).withDensity fun x ↦ ENNReal.ofReal (1 - Real.sinc x))
  have hρ_N_fin (N : ℕ) : IsFiniteMeasure (ρ_N N) := by
    have hfd : IsFiniteMeasure ((μ_N N).withDensity fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) :=
      isFiniteMeasure_withDensity ((lintegral_mono (μ := μ_N N) fun x ↦
        (ENNReal.ofReal_le_ofReal (by linarith [Real.neg_one_le_sinc x])).trans_eq
          (by norm_num : ENNReal.ofReal 2 = 2)).trans_lt (by simp)).ne
    refine ⟨?_⟩; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ univ)
  have hσ_fin := isFiniteMeasure_withDensity_one_sub_sinc σ
  have hσ_smul : IsFiniteMeasure (((ENNReal.ofReal t) • σ.levyMeasure).withDensity
      fun x ↦ ENNReal.ofReal (1 - Real.sinc x)) := by
    rw [MeasureTheory.withDensity_smul_measure]; refine ⟨?_⟩; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)
  let ρ_lim : Measure ℝ := ENNReal.ofReal (t * σ.var / 6) • Measure.dirac 0 +
    ((ENNReal.ofReal t) • σ.levyMeasure).withDensity fun x ↦ ENNReal.ofReal (1 - Real.sinc x)
  have hdir_fin : IsFiniteMeasure (ENNReal.ofReal (t * σ.var / 6) • Measure.dirac (0 : ℝ)) :=
    ⟨by simp [smul_apply, smul_eq_mul]⟩
  have hρ_lim_fin : IsFiniteMeasure ρ_lim := inferInstance
  have htvar : 0 ≤ t * σ.var / 6 := div_nonneg (mul_nonneg ht σ.var_nonneg) (by norm_num)
  have hchar_tend (u : ℝ) : Tendsto (fun N ↦ charFun (ρ_N N) u) atTop (𝓝 (charFun ρ_lim u)) := by
    have hchar_N (N : ℕ) : charFun (ρ_N N) u = (1 / 2 : ℂ) * ∫ s in Ioc (-1 : ℝ) 1,
        ((N + 1 : ℕ) : ℂ) * (charFun (μ_N N) u - charFun (μ_N N) (u + s)) := by
      dsimp only [ρ_N]
      rw [charFun_apply, integral_smul_measure, ENNReal.toReal_natCast,
        ← charFun_apply, charFun_withDensity_one_sub_sinc,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        Complex.real_smul, ← mul_assoc, mul_comm (((N + 1 : ℕ) : ℝ) : ℂ) (1 / 2 : ℂ), mul_assoc,
        ← integral_const_mul]
      congr 2
    have hchar_lim_eq : charFun ρ_lim u = (t * σ.var / 6 : ℂ) + (t : ℂ) * ∫ x,
        Complex.exp (((x * u : ℝ) : ℂ) * Complex.I) * ((1 - Real.sinc x : ℝ) : ℂ)
        ∂σ.levyMeasure := by
      rw [charFun_apply, integral_dirac_add_withDensity_sinc σ htvar ht _ (by fun_prop) (B := 1)
        fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le]
      simp only [RCLike.inner_apply, conj_trivial, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one]
      push_cast; congr 1
      refine congrArg ((t : ℂ) * ·) (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only; rw [mul_comm (↑u : ℂ) ↑x, mul_comm (1 - (Real.sinc x : ℂ))]
    have hlim_rhs : (1 / 2 : ℂ) * ∫ s in Ioc (-1 : ℝ) 1,
        (t : ℂ) * (realLevyExponent σ u - realLevyExponent σ (u + s)) = charFun ρ_lim u := by
      rw [hchar_lim_eq]
      have h_exp_sub (s : ℝ) : realLevyExponent σ u - realLevyExponent σ (u + s) =
          -(((σ.drift * s : ℝ) : ℂ) * Complex.I) +
            ((σ.var : ℂ) * ((u : ℂ) * (s : ℂ) + (s : ℂ) ^ 2 / 2)) +
            ∫ x, (realLevyKernel u x - realLevyKernel (u + s) x) ∂σ.levyMeasure := by
        simp_rw [realLevyExponent_def]
        rw [show ((σ.drift * u : ℝ) : ℂ) * Complex.I - ((σ.var * u ^ 2 / 2 : ℝ) : ℂ) +
              ∫ x, realLevyKernel u x ∂σ.levyMeasure -
            (((σ.drift * (u + s) : ℝ) : ℂ) * Complex.I - ((σ.var * (u + s) ^ 2 / 2 : ℝ) : ℂ) +
              ∫ x, realLevyKernel (u + s) x ∂σ.levyMeasure) =
            (-(((σ.drift * s : ℝ) : ℂ) * Complex.I) +
              ((σ.var : ℂ) * ((u : ℂ) * (s : ℂ) + (s : ℂ) ^ 2 / 2))) +
            (∫ x, realLevyKernel u x ∂σ.levyMeasure -
              ∫ x, realLevyKernel (u + s) x ∂σ.levyMeasure) by push_cast; ring,
          ← integral_sub (integrable_realLevyKernel σ.isLevyMeasure u)
            (integrable_realLevyKernel σ.isLevyMeasure (u + s))]
      have h_int_s : ∫ s in Ioc (-1 : ℝ) 1, (s : ℂ) = 0 := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume)
          (Continuous.intervalIntegrable continuous_id (-1) 1)
        simpa [Complex.ofRealCLM_apply, integral_id] using this
      have h_int_s2 : ∫ s in Ioc (-1 : ℝ) 1, ((s : ℂ) ^ 2) = 2 / 3 := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume)
          (Continuous.intervalIntegrable (continuous_pow 2) (-1) 1)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow, integral_pow] at this
        rw [this]; norm_num
      have h_drift_int : Integrable (fun s : ℝ ↦ -(((σ.drift * s : ℝ) : ℂ) * Complex.I))
          (volume.restrict (Ioc (-1 : ℝ) 1)) := Continuous.integrableOn_Ioc (by fun_prop)
      have h_var_int : Integrable (fun s : ℝ ↦
          (σ.var : ℂ) * ((u : ℂ) * (s : ℂ) + (s : ℂ) ^ 2 / 2))
          (volume.restrict (Ioc (-1 : ℝ) 1)) := Continuous.integrableOn_Ioc (by fun_prop)
      let G : ℝ → ℝ → ℂ := fun x s ↦ realLevyKernel u x - realLevyKernel (u + s) x
      have hG_int : Integrable (Function.uncurry G)
          (σ.levyMeasure.prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
        let C : ℝ := 4 + 3 * u ^ 2 + 3 * (|u| + 1) ^ 2
        refine (((integrable_min_one_sq σ.isLevyMeasure).const_mul C).comp_fst
          (volume.restrict (Ioc (-1 : ℝ) 1))).mono'
          ((measurable_realLevyKernel_prod.comp (measurable_const.prodMk measurable_fst)).sub
            (measurable_realLevyKernel_prod.comp
              ((measurable_const.add measurable_snd).prodMk
                measurable_fst))).aestronglyMeasurable ?_
        filter_upwards [TauCeti.ae_of_ae_snd (ae_restrict_mem measurableSet_Ioc)] with p hp
        have h3 : |u + p.2| ≤ |u| + 1 := by linarith [abs_add_le u p.2, abs_le.mpr ⟨hp.1.le, hp.2⟩]
        have hus : |u + p.2| ^ 2 ≤ (|u| + 1) ^ 2 := by
          nlinarith [abs_nonneg (u + p.2), abs_nonneg u]
        calc ‖G p.1 p.2‖ ≤ ‖realLevyKernel u p.1‖ + ‖realLevyKernel (u + p.2) p.1‖ :=
              norm_sub_le _ _
          _ ≤ (2 + 3 * u ^ 2) * min 1 (p.1 ^ 2) + (2 + 3 * (u + p.2) ^ 2) * min 1 (p.1 ^ 2) :=
              add_le_add (norm_realLevyKernel_le _ _) (norm_realLevyKernel_le _ _)
          _ ≤ C * min 1 (p.1 ^ 2) := by
              rw [← add_mul]
              refine mul_le_mul_of_nonneg_right ?_ (le_min zero_le_one (sq_nonneg _))
              rw [← sq_abs (u + p.2)]; dsimp only [C]; linarith
      have h_levy_int : Integrable (fun s : ℝ ↦ ∫ x, G x s ∂σ.levyMeasure)
          (volume.restrict (Ioc (-1 : ℝ) 1)) := hG_int.integral_prod_right
      simp_rw [h_exp_sub, integral_const_mul]
      rw [integral_add (h_drift_int.fun_add h_var_int) h_levy_int,
        integral_add h_drift_int h_var_int]
      have hd0 : ∫ s in Ioc (-1 : ℝ) 1, -(((σ.drift * s : ℝ) : ℂ) * Complex.I) = 0 := by
        rw [show (fun s : ℝ ↦ -(((σ.drift * s : ℝ) : ℂ) * Complex.I)) =
            fun s : ℝ ↦ (-((σ.drift : ℂ) * Complex.I)) * (s : ℂ) by ext s; push_cast; ring,
          integral_const_mul, h_int_s, mul_zero]
      have hv0 : ∫ s in Ioc (-1 : ℝ) 1,
          (σ.var : ℂ) * ((u : ℂ) * (s : ℂ) + (s : ℂ) ^ 2 / 2) = (σ.var : ℂ) / 3 := by
        rw [integral_const_mul, integral_add (Continuous.integrableOn_Ioc (by fun_prop))
          (Continuous.integrableOn_Ioc (by fun_prop)), integral_const_mul, h_int_s, mul_zero,
          zero_add, integral_div, h_int_s2]; ring
      have hswap : ∫ s in Ioc (-1 : ℝ) 1, ∫ x, G x s ∂σ.levyMeasure =
          2 * ∫ x, Complex.exp (((x * u : ℝ) : ℂ) * Complex.I) * ((1 - Real.sinc x : ℝ) : ℂ)
            ∂σ.levyMeasure := by
        rw [← integral_integral_swap hG_int, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hGx (s : ℝ) : G x s = Complex.exp (((x * u : ℝ) : ℂ) * Complex.I) *
            (1 - Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) +
            ((Set.indicator {y : ℝ | |y| ≤ 1} id x : ℝ) : ℂ) * Complex.I * (s : ℂ) := by
          simp only [G, realLevyKernel_def, mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring
        simp_rw [hGx]
        rw [integral_add (Continuous.integrableOn_Ioc (by fun_prop))
          (Continuous.integrableOn_Ioc (by fun_prop)), integral_const_mul, integral_const_mul,
          h_int_s, mul_zero, add_zero,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have h2s := congrArg (2 * ·) (one_sub_sinc_eq_integral x)
        rw [← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul] at h2s
        rw [← h2s]; push_cast; ring
      rw [hd0, zero_add, hv0, hswap]; ring
    obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
      (by linarith : u - 1 ≤ u + 1)) ((continuous_realLevyExponent σ).norm.continuousOn)
    let M : ℝ := ‖realLevyExponent σ x_max‖
    have hM_bd : ∀ s ∈ Ioc (-1 : ℝ) 1, ‖realLevyExponent σ (u + s)‖ ≤ M := fun s hs ↦
      hx_max ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hM_u : ‖realLevyExponent σ u‖ ≤ M := hx_max ⟨by linarith, by linarith⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t * M)
    rw [← hlim_rhs, ← tendsto_add_atTop_iff_nat N₀]; simp_rw [hchar_N]
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun _ ↦ 4 * t * M) (fun N ↦ (continuous_const.mul (continuous_const.sub
        (MeasureTheory.continuous_charFun.comp
          (continuous_const.add continuous_id)))).aestronglyMeasurable)
      (integrableOn_const (by simp)) (fun N ↦ ?_) ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hN_ge : t * M ≤ ((N + N₀ + 1 : ℕ) : ℝ) := by
        have h1 : (N₀ : ℝ) ≤ (N + N₀ + 1 : ℕ) := by exact_mod_cast (by omega : N₀ ≤ N + N₀ + 1)
        linarith
      have h_norm_le (v : ℝ) (hv : ‖realLevyExponent σ v‖ ≤ M) :
          ‖((N + N₀ + 1 : ℕ) : ℂ) * (charFun (μ_N (N + N₀)) v - 1)‖ ≤ 2 * t * M := by
        rw [hξ.charFun_map_eq (by positivity)]
        let z : ℂ := ((t / ((N + N₀ + 1 : ℕ) : ℝ) : ℝ) : ℂ) * realLevyExponent σ v
        have hz1 : ‖z‖ ≤ 1 := by
          dsimp only [z]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
          exact (div_le_one (by positivity)).mpr ((mul_le_mul_of_nonneg_left hv ht).trans hN_ge)
        calc ‖((N + N₀ + 1 : ℕ) : ℂ) * (Complex.exp z - 1)‖
            = ((N + N₀ + 1 : ℕ) : ℝ) * ‖Complex.exp z - 1‖ := by rw [norm_mul, Complex.norm_natCast]
          _ ≤ ((N + N₀ + 1 : ℕ) : ℝ) * (2 * ‖z‖) :=
                mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hz1) (by positivity)
          _ = 2 * (t * ‖realLevyExponent σ v‖) := by
                dsimp only [z]
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                field_simp [(by positivity : ((N + N₀ + 1 : ℕ) : ℝ) ≠ 0)]
          _ ≤ 2 * t * M := by linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * t)]
      calc ‖((N + N₀ + 1 : ℕ) : ℂ) * (charFun (μ_N (N + N₀)) u - charFun (μ_N (N + N₀)) (u + s))‖
          = ‖((N + N₀ + 1 : ℕ) : ℂ) * (charFun (μ_N (N + N₀)) u - 1) -
              ((N + N₀ + 1 : ℕ) : ℂ) * (charFun (μ_N (N + N₀)) (u + s) - 1)‖ := by congr 1; ring
        _ ≤ ‖((N + N₀ + 1 : ℕ) : ℂ) * (charFun (μ_N (N + N₀)) u - 1)‖ +
              ‖((N + N₀ + 1 : ℕ) : ℂ) * (charFun (μ_N (N + N₀)) (u + s) - 1)‖ := norm_sub_le _ _
        _ ≤ 4 * t * M := by linarith [h_norm_le u hM_u, h_norm_le (u + s) (hM_bd s hs)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have h1 (v : ℝ) : Tendsto (fun N ↦ ((N + N₀ + 1 : ℕ) : ℂ) * (charFun (μ_N (N + N₀)) v - 1))
          atTop (𝓝 ((t : ℂ) * realLevyExponent σ v)) := by
        refine ((tendsto_nat_add_one_mul_cexp_div_sub_one ((t : ℂ) * realLevyExponent σ v)).comp
          (tendsto_add_atTop_nat N₀)).congr fun N ↦ ?_
        rw [hξ.charFun_map_eq (by positivity), show ((t / ((N + N₀ + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            realLevyExponent σ v = ((t : ℂ) * realLevyExponent σ v) / ((N + N₀ + 1 : ℕ) : ℂ) by
          push_cast; ring]
        simp only [Function.comp_apply, add_comm N N₀]
      have hd := (h1 u).sub (h1 (u + s)); rw [← mul_sub] at hd; exact hd.congr fun N ↦ by ring
  have hmass : Tendsto (fun N ↦ (ρ_N N).real univ) atTop (𝓝 (ρ_lim.real univ)) := by
    simpa [Function.comp_def, charFun_zero] using
      (Complex.continuous_re.tendsto _).comp (hchar_tend 0)
  have hint_N (N : ℕ) : ∫ x, F x ∂ρ_N N = ((N + 1 : ℕ) : ℂ) *
      ∫ ω, ((1 - Real.sinc (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) : ℝ) : ℂ) *
        F (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P := by
    dsimp only [ρ_N, μ_N]
    have hc_fun : Continuous (fun x : ℝ ↦ ((1 - Real.sinc x : ℝ) : ℂ) * F x) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub Real.continuous_sinc)).mul F.continuous
    rw [integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (one_sub_sinc_le_two_min _).1, Complex.real_smul]
    rw [integral_map (hξ.measurable_eval (by positivity)).aemeasurable hc_fun.aestronglyMeasurable]
    push_cast; rfl
  have hint_lim : ∫ x, F x ∂ρ_lim = (t * hξ.realLevyTriplet.var / 6 : ℂ) * F 0 +
      (t : ℂ) * ∫ x, ((1 - Real.sinc x : ℝ) : ℂ) * F x ∂hξ.realLevyTriplet.levyMeasure := by
    simpa [ρ_lim] using integral_dirac_add_withDensity_sinc σ htvar ht F F.continuous
      fun x ↦ F.norm_coe_le_norm x
  simp_rw [← hint_N, ← hint_lim]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ρ_lim) (s := univ)) with hL0 | hLpos
  · have hρ0 : ρ_lim = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_lt_top ρ_lim univ).ne] at hL0; exact hL0)
    rw [hρ0, integral_zero_measure]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa [← hL0] using hmass.const_mul ‖F‖) (fun _ ↦ norm_nonneg _)
      fun N ↦ ?_)
    calc ‖∫ x, F x ∂ρ_N N‖ ≤ ∫ x, ‖F x‖ ∂ρ_N N := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖F‖ ∂ρ_N N := integral_mono (Integrable.of_bound
            F.continuous.aestronglyMeasurable.norm ‖F‖
            (ae_of_all _ fun _ ↦ by simpa using F.norm_coe_le_norm _))
            (integrable_const _) (fun _ ↦ F.norm_coe_le_norm _)
      _ = ‖F‖ * (ρ_N N).real univ := by simp [integral_const, smul_eq_mul, mul_comm]
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hmass.eventually (lt_mem_nhds hLpos))
    let m_N (N : ℕ) := (ρ_N (N + N₀)) univ
    have hm_pos (N : ℕ) : m_N N ≠ 0 := fun h ↦ by
      have := hN₀ (N + N₀) (Nat.le_add_left _ _); simp [measureReal_def, m_N, h] at this
    let ν_N (N : ℕ) : ProbabilityMeasure ℝ := ⟨(m_N N)⁻¹ • ρ_N (N + N₀), ⟨by rw [smul_apply,
      smul_eq_mul, ENNReal.inv_mul_cancel (hm_pos N) (measure_lt_top (ρ_N (N + N₀)) univ).ne]⟩⟩
    have hρ_lim_pos : ρ_lim univ ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hLpos
    let ν_lim : ProbabilityMeasure ℝ := ⟨(ρ_lim univ)⁻¹ • ρ_lim, ⟨by
      rw [smul_apply, smul_eq_mul,
        ENNReal.inv_mul_cancel hρ_lim_pos (measure_lt_top ρ_lim univ).ne]⟩⟩
    have hν_tend : Tendsto ν_N atTop (𝓝 ν_lim) := by
      refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
      have hch_N (N : ℕ) : charFun (↑(ν_N N)) u =
          ((ρ_N (N + N₀)).real univ : ℂ)⁻¹ * charFun (ρ_N (N + N₀)) u := by
        simp [ν_N, m_N, charFun_apply, integral_smul_measure, measureReal_def, ENNReal.toReal_inv,
          Complex.real_smul]
      have hch_lim : charFun (↑ν_lim) u = (ρ_lim.real univ : ℂ)⁻¹ * charFun ρ_lim u := by
        simp [ν_lim, charFun_apply, integral_smul_measure, measureReal_def, ENNReal.toReal_inv,
          Complex.real_smul]
      simp_rw [hch_N, hch_lim]
      exact ((Complex.continuous_ofReal.tendsto _ |>.comp
        (hmass.comp (tendsto_add_atTop_nat N₀))).inv₀
        (Complex.ofReal_ne_zero.mpr hLpos.ne')).mul ((hchar_tend u).comp (tendsto_add_atTop_nat N₀))
    have hint_ν := ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν_tend) F
    have hlim_eq : (ρ_lim.real univ : ℂ) * ∫ x, F x ∂↑ν_lim = ∫ x, F x ∂ρ_lim := by
      simp only [ν_lim, ProbabilityMeasure.coe_mk, integral_smul_measure, measureReal_def,
        ENNReal.toReal_inv, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by simpa [measureReal_def] using hLpos.ne')),
        one_mul]
    rw [← tendsto_add_atTop_iff_nat N₀, ← hlim_eq]
    refine (((Complex.continuous_ofReal.tendsto _ |>.comp
        (hmass.comp (tendsto_add_atTop_nat N₀))).mul hint_ν)).congr fun N ↦ ?_
    simp only [ν_N, m_N, ProbabilityMeasure.coe_mk, integral_smul_measure, measureReal_def,
      ENNReal.toReal_inv, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, Function.comp_def]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (by simpa [measureReal_def] using (hN₀ (N + N₀) (Nat.le_add_left _ _)).ne')), one_mul]

/-- For every real Lévy measure `ν` and positive threshold `a > 0`, the restricted measure
`ν.restrict (Set.Ici a)` is finite. -/
theorem isFiniteMeasure_levy_restrict_Ici {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    {a : ℝ} (ha : 0 < a) : IsFiniteMeasure (ν.restrict (Set.Ici a)) :=
  ⟨by simpa [Measure.restrict_apply_univ] using (lt_of_le_of_lt
    (measure_mono fun x hx ↦ ((Set.mem_Ici.mp hx).trans (le_abs_self x) : a ≤ ‖x‖))
    (hν.measure_norm_ge_lt_top ha))⟩

/-- Joint characteristic-function factorization for `smallJumpPart ξ a t` and
`largeJumpPart (ξ ·) a t` at any `t ≥ 0` and `a > 0`. -/
theorem joint_charFun_small_large_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (u v : ℝ) :
    ∫ ω, Complex.exp (((u * smallJumpPart ξ a t ω + v * largeJumpPart (ξ · ω) a t : ℝ) : ℂ) *
        Complex.I) ∂P =
      Complex.exp ((t : ℂ) * (realLevyExponent hξ.realLevyTriplet u +
        ∫ x in Set.Ici a, (Complex.exp ((v * x : ℝ) * Complex.I) -
          Complex.exp ((u * x : ℝ) * Complex.I)) ∂hξ.realLevyTriplet.levyMeasure)) := by
  have hprob := hξ.isProbabilityMeasure; let ν := hξ.realLevyTriplet.levyMeasure
  have hν := hξ.realLevyTriplet.isLevyMeasure
  have h_eps {ε : ℝ} (hε : 0 < ε) (hε2 : ε < a / 2) :
      ∫ ω, Complex.exp (((u * (ξ t ω - ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω)
        (hξ.isCadlag ω) (by linarith : 0 < a - ε) t).toFinset,
          jumpRamp a ε (pathJump (fun r ↦ ξ r ω) s)) +
        v * ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω)
          (by linarith : 0 < a - ε) t).toFinset,
          jumpRamp a ε (pathJump (fun r ↦ ξ r ω) s) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp ((t : ℂ) * (realLevyExponent hξ.realLevyTriplet u +
        ∫ x, (Complex.exp (((u * (x - jumpRamp a ε x) + v * jumpRamp a ε x : ℝ) : ℂ) *
          Complex.I) - Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) ∂ν)) := by
    have hδ : 0 < a - ε := by linarith
    obtain ⟨c, hc, h_sinc⟩ := lower_bound_one_sub_sinc hδ
    let φ := jumpRamp a ε
    let g : ℝ → ℂ := fun x ↦ Complex.exp (((u * (x - φ x) + v * φ x : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
    have hg_zero : ∀ x ≤ a - ε, g x = 0 := fun x hx ↦ by simp [g, φ, jumpRamp_of_le hx]
    have hg_norm (x : ℝ) : ‖g x‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by simp only [Complex.norm_exp_ofReal_mul_I]; norm_num)
    have hg_cont : Continuous g := by have := continuous_jumpRamp (a := a) hε; unfold g; fun_prop
    let denom : ℝ → ℝ := fun x ↦ max (1 - Real.sinc x) c
    let f_raw : ℝ → ℂ := fun x ↦ g x / ((denom x : ℝ) : ℂ)
    have hf_cont : Continuous f_raw := hg_cont.div (by fun_prop) fun x ↦
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hc (le_max_right _ _)).ne'
    have hf_norm (x : ℝ) : ‖f_raw x‖ ≤ 2 / c := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hc.le.trans (le_max_right _ _))]
      exact div_le_div₀ (by positivity) (hg_norm x) hc (le_max_right _ _)
    let F : BoundedContinuousFunction ℝ ℂ := BoundedContinuousFunction.mkOfBound
      ⟨f_raw, hf_cont⟩ (4 / c) fun x y ↦ (dist_le_norm_add_norm _ _).trans (by
        simpa [Real.norm_eq_abs, two_mul] using
          (add_le_add (hf_norm x) (hf_norm y)).trans_eq (by ring))
    have hF0 : F 0 = 0 := by simp [F, f_raw, hg_zero 0 hδ.le]
    have hF_mul (x : ℝ) : ((1 - Real.sinc x : ℝ) : ℂ) * F x = g x := by
      change ((1 - Real.sinc x : ℝ) : ℂ) * (g x / ((denom x : ℝ) : ℂ)) = g x
      by_cases hx : x ≤ a - ε
      · simp [hg_zero x hx]
      · dsimp only [denom]
        rw [max_eq_left (h_sinc x (not_le.mp hx).le), mul_div_cancel₀ _
          (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hc (h_sinc x (not_le.mp hx).le)).ne')]
    let ψ : ℝ → ℂ := fun x ↦ Complex.exp (((u * (x - φ x) + v * φ x : ℝ) : ℂ) * Complex.I)
    have hψ_cont : Continuous ψ := by have := continuous_jumpRamp (a := a) hε; unfold ψ; fun_prop
    have h_N_eq (N : ℕ) :
        ∫ ω, Complex.exp (((u * (ξ t ω - dyadicJumpSum φ (ξ · ω) t N) +
          v * dyadicJumpSum φ (ξ · ω) t N : ℝ) : ℂ) * Complex.I) ∂P =
        (∫ ω, ψ (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P) ^ (N + 1) := by
      let grid : Fin ((N + 1) + 1) → ℝ≥0 :=
        fun k ↦ ⟨(k.val : ℝ) / ((N + 1 : ℕ) : ℝ) * t, by positivity⟩
      have hgrid : Monotone grid := fun i j hij ↦ mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)) ht
      let X : Fin (N + 1) → Ω → ℝ := fun k ω ↦
        ξ (((k.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * t) ω -
          ξ ((k.val : ℝ) / ((N + 1 : ℕ) : ℝ) * t) ω
      have hX_eq : X = fun k : Fin (N + 1) ↦ fun ω ↦
          ξ ((grid k.succ : ℝ≥0) : ℝ) ω - ξ ((grid k.castSucc : ℝ≥0) : ℝ) ω := by
        ext k ω; dsimp only [X, grid]; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
          Nat.cast_one]; rfl
      have hind : iIndepFun X P := hX_eq ▸ hξ.hasIndepIncrements (N + 1) grid hgrid
      have hmX (k : Fin (N + 1)) : Measurable (X k) :=
        (hξ.measurable_eval (by positivity)).sub (hξ.measurable_eval (by positivity))
      have hLHS : (fun ω ↦ Complex.exp (((u * (ξ t ω - dyadicJumpSum φ (ξ · ω) t N) +
          v * dyadicJumpSum φ (ξ · ω) t N : ℝ) : ℂ) * Complex.I)) =
          fun ω ↦ ∏ k : Fin (N + 1), ψ (X k ω) := by
        ext ω
        have htele : ∑ k : Fin (N + 1), X k ω = ξ t ω := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ ξ (((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * t) ω -
            ξ ((k : ℝ) / ((N + 1 : ℕ) : ℝ) * t) ω), Finset.sum_range_sub (fun k ↦
            ξ ((k : ℝ) / ((N + 1 : ℕ) : ℝ) * t) ω) (N + 1),
            div_self (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0), one_mul, Nat.cast_zero, zero_div,
            zero_mul, hξ.zero_apply ω, sub_zero]
        have hdyad : ∑ k : Fin (N + 1), φ (X k ω) = dyadicJumpSum φ (ξ · ω) t N := by
          rw [dyadicJumpSum_def, Fin.sum_univ_eq_sum_range (fun k ↦ φ (ξ (((k + 1 : ℕ) : ℝ) /
            ((N + 1 : ℕ) : ℝ) * t) ω - ξ ((k : ℝ) / ((N + 1 : ℕ) : ℝ) * t) ω))]
        simp only [ψ, ← Complex.exp_sum]; congr 1; rw [← Finset.sum_mul, ← Complex.ofReal_sum]
        refine congrArg (fun z : ℝ ↦ (z : ℂ) * Complex.I) ?_
        simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
          htele, hdyad]
      rw [hLHS, hind.integral_fun_prod_comp (fun k ↦ (hmX k).aemeasurable)
        (fun k ↦ hψ_cont.aestronglyMeasurable)]
      have hfac (k : Fin (N + 1)) : ∫ ω, ψ (X k ω) ∂P =
          ∫ ω, ψ (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P := by
        have hm1 : P.map (X k) = P.map (ξ (t / ((N + 1 : ℕ) : ℝ))) := by
          rw [hξ.map_sub_eq (by positivity) (by gcongr; exact_mod_cast Nat.le_succ _)]
          congr 2; push_cast; ring
        rw [← integral_map (hmX k).aemeasurable hψ_cont.aestronglyMeasurable, hm1,
          integral_map (hξ.measurable_eval (by positivity)).aemeasurable
            hψ_cont.aestronglyMeasurable]
      simp_rw [hfac]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hLHS_tend : Tendsto (fun N ↦ ∫ ω, Complex.exp (((u * (ξ t ω -
        dyadicJumpSum φ (ξ · ω) t N) + v * dyadicJumpSum φ (ξ · ω) t N : ℝ) : ℂ) *
        Complex.I) ∂P) atTop
        (𝓝 (∫ ω, Complex.exp (((u * (ξ t ω - ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω)
          (hξ.isCadlag ω) hδ t).toFinset, φ (pathJump (fun r ↦ ξ r ω) s)) +
          v * ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω) hδ t).toFinset,
            φ (pathJump (fun r ↦ ξ r ω) s) : ℝ) : ℂ) * Complex.I) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun N ↦ ?_)
        (integrable_const _) (fun _ ↦ ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
        (ae_of_all _ fun ω ↦ ?_)
      · have h_dyad : Measurable (fun ω ↦ dyadicJumpSum φ (ξ · ω) t N) := by
          simp_rw [dyadicJumpSum_def]
          exact Finset.measurable_sum _ fun k _ ↦ (continuous_jumpRamp (a := a) hε).measurable.comp
            ((hξ.measurable_eval (by positivity)).sub (hξ.measurable_eval (by positivity)))
        exact (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul ((hξ.measurable_eval ht).sub h_dyad)).add
            (measurable_const.mul h_dyad))).mul measurable_const)).aestronglyMeasurable
      · exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (((u * (p.1 - p.2) + v * p.2 : ℝ) : ℂ) * Complex.I)).tendsto _).comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_dyadicJumpSum (continuous_jumpRamp (a := a) hε)
            hδ (fun x hx ↦ jumpRamp_of_le hx) (hξ.isCadlag ω) ht))
    have hRHS_tend : Tendsto (fun N ↦ (∫ ω, ψ (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P) ^ (N + 1)) atTop
        (𝓝 (Complex.exp ((t : ℂ) * (realLevyExponent hξ.realLevyTriplet u +
          ∫ x, g x ∂ν)))) := by
      let w (N : ℕ) : ℂ := (∫ ω, ψ (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P) - 1
      have hw_split (N : ℕ) : ((N + 1 : ℕ) : ℂ) * w N =
          ((N + 1 : ℕ) : ℂ) * (charFun (P.map (ξ (t / ((N + 1 : ℕ) : ℝ)))) u - 1) +
          ((N + 1 : ℕ) : ℂ) * ∫ ω, g (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P := by
        have hi1 : Integrable (fun ω ↦ g (ξ (t / ((N + 1 : ℕ) : ℝ)) ω)) P :=
          Integrable.of_bound (hg_cont.aestronglyMeasurable.comp_measurable
            (hξ.measurable_eval (by positivity))) 2 (ae_of_all _ fun _ ↦ hg_norm _)
        have hi2 : Integrable (fun ω ↦ Complex.exp (((ξ (t / ((N + 1 : ℕ) : ℝ)) ω * u : ℝ) : ℂ) *
            Complex.I)) P := Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (((x * u : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.comp_measurable
          (hξ.measurable_eval (by positivity))) 1
          (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
        have hch : charFun (P.map (ξ (t / ((N + 1 : ℕ) : ℝ)))) u =
            ∫ ω, Complex.exp (((ξ (t / ((N + 1 : ℕ) : ℝ)) ω * u : ℝ) : ℂ) * Complex.I) ∂P := by
          rw [charFun_apply, integral_map (hξ.measurable_eval (by positivity)).aemeasurable
            (Continuous.aestronglyMeasurable (by fun_prop))]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [mul_comm])
        have hw_eq : w N = (charFun (P.map (ξ (t / ((N + 1 : ℕ) : ℝ)))) u - 1) +
            ∫ ω, g (ξ (t / ((N + 1 : ℕ) : ℝ)) ω) ∂P := by
          dsimp only [w]; rw [hch, sub_add_eq_add_sub, ← integral_add hi2 hi1]
          exact congrArg (· - 1) (integral_congr_ae (ae_of_all _ fun ω ↦ by
            simp [g, ψ, mul_comm (ξ _ ω) u]))
        rw [hw_eq, mul_add]
      have hw_lim : Tendsto (fun N ↦ ((N + 1 : ℕ) : ℂ) * w N) atTop
          (𝓝 ((t : ℂ) * (realLevyExponent hξ.realLevyTriplet u + ∫ x, g x ∂ν))) := by
        dsimp only [ν]
        have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) *
            (charFun (P.map (ξ (t / ((N + 1 : ℕ) : ℝ)))) u - 1)) atTop
            (𝓝 ((t : ℂ) * realLevyExponent hξ.realLevyTriplet u)) := by
          refine (tendsto_nat_add_one_mul_cexp_div_sub_one
            ((t : ℂ) * realLevyExponent hξ.realLevyTriplet u)).congr fun N ↦ ?_
          rw [hξ.charFun_map_eq (by positivity), show ((t / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              realLevyExponent hξ.realLevyTriplet u =
              ((t : ℂ) * realLevyExponent hξ.realLevyTriplet u) / ((N + 1 : ℕ) : ℂ) by
            push_cast; ring]
        have h2 := tendsto_integral_sinc_weighted hξ ht F
        simp_rw [hF0, mul_zero, zero_add, hF_mul] at h2
        have hsum := h1.add h2; rw [← mul_add] at hsum; exact hsum.congr fun N ↦ (hw_split N).symm
      let g_seq (n : ℕ) : ℂ := if n = 0 then 0 else w (n - 1)
      have hg_tend : Tendsto (fun n : ℕ ↦ (n : ℂ) * g_seq n) atTop
          (𝓝 ((t : ℂ) * (realLevyExponent hξ.realLevyTriplet u + ∫ x, g x ∂ν))) := by
        rw [← tendsto_add_atTop_iff_nat 1]; exact hw_lim.congr fun n ↦ by simp [g_seq]
      have hpow := Complex.tendsto_one_add_pow_exp_of_tendsto hg_tend
      rw [← tendsto_add_atTop_iff_nat 1] at hpow; exact hpow.congr fun N ↦ by simp [g_seq, w]
    exact tendsto_nhds_unique hLHS_tend (hRHS_tend.congr fun N ↦ (h_N_eq N).symm)
  let ε (m : ℕ) : ℝ := a / ((m : ℝ) + 4)
  have hε_pos (m : ℕ) : 0 < ε m := by dsimp only [ε]; positivity
  have hε2 (m : ℕ) : ε m < a / 2 := by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ha, Nat.cast_nonneg (α := ℝ) m]
  have hLHS_m : Tendsto (fun m : ℕ ↦ ∫ ω, Complex.exp (((u * (ξ t ω -
      ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω)
        (by linarith [hε2 m] : 0 < a - ε m) t).toFinset,
        jumpRamp a (ε m) (pathJump (fun r ↦ ξ r ω) s)) +
      v * ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω) (hξ.isCadlag ω)
        (by linarith [hε2 m] : 0 < a - ε m) t).toFinset,
        jumpRamp a (ε m) (pathJump (fun r ↦ ξ r ω) s) : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (((u * smallJumpPart ξ a t ω +
        v * largeJumpPart (ξ · ω) a t : ℝ) : ℂ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun m ↦ ?_)
      (integrable_const _) (fun _ ↦ ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      (ae_of_all _ fun ω ↦ ?_)
    · have hsum_m : Measurable (fun ω ↦ ∑ s ∈ (finite_largeJumpSet (f := fun r ↦ ξ r ω)
          (hξ.isCadlag ω) (by linarith [hε2 m] : 0 < a - ε m) t).toFinset,
          jumpRamp a (ε m) (pathJump (fun r ↦ ξ r ω) s)) := by
        refine measurable_of_tendsto_metrizable
          (f := fun N ω ↦ dyadicJumpSum (jumpRamp a (ε m)) (fun r ↦ ξ r ω) t N)
          (fun N ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦ tendsto_dyadicJumpSum
            (continuous_jumpRamp (a := a) (hε_pos m)) (by linarith [hε2 m])
            (fun x hx ↦ jumpRamp_of_le hx) (hξ.isCadlag ω) ht)
        simp_rw [dyadicJumpSum_def]
        exact Finset.measurable_sum _ fun k _ ↦
          (continuous_jumpRamp (a := a) (hε_pos m)).measurable.comp
            ((hξ.measurable_eval (by positivity)).sub (hξ.measurable_eval (by positivity)))
      exact (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul ((hξ.measurable_eval ht).sub hsum_m)).add
          (measurable_const.mul hsum_m))).mul measurable_const)).aestronglyMeasurable
    · rw [smallJumpPart_def]
      exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (((u * (p.1 - p.2) +
          v * p.2 : ℝ) : ℂ) * Complex.I)).tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_rampSum (hξ.isCadlag ω) ha t))
  have hRHS_m : Tendsto (fun m : ℕ ↦ Complex.exp ((t : ℂ) *
      (realLevyExponent hξ.realLevyTriplet u + ∫ x, (Complex.exp (((u * (x - jumpRamp a (ε m) x) +
        v * jumpRamp a (ε m) x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) ∂ν))) atTop
      (𝓝 (Complex.exp ((t : ℂ) * (realLevyExponent hξ.realLevyTriplet u +
        ∫ x in Set.Ici a, (Complex.exp ((v * x : ℝ) * Complex.I) -
          Complex.exp ((u * x : ℝ) * Complex.I)) ∂ν)))) := by
    refine (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
      (tendsto_const_nhds.add ?_))
    rw [← integral_indicator measurableSet_Ici]
    have hbd_int : Integrable (Set.indicator (Set.Ioi (a / 2)) (fun _ : ℝ ↦ (2 : ℝ))) ν := by
      have hfin : ν (Set.Ioi (a / 2)) < ∞ := (measure_mono fun x hx ↦
        ((Set.mem_Ioi.mp hx).le.trans (le_abs_self x) : a / 2 ≤ ‖x‖)).trans_lt
        (hν.measure_norm_ge_lt_top (by positivity : 0 < a / 2))
      exact (integrableOn_const hfin.ne).integrable_indicator measurableSet_Ioi
    refine tendsto_integral_of_dominated_convergence (Set.indicator (Set.Ioi (a / 2)) (fun _ ↦ 2))
      (fun m ↦ Continuous.aestronglyMeasurable
        (by have := continuous_jumpRamp (a := a) (hε_pos m); fun_prop))
      hbd_int (fun m ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : a / 2 < x
      · rw [Set.indicator_of_mem hx]
        exact (norm_sub_le _ _).trans_eq (by simp only [Complex.norm_exp_ofReal_mul_I]; norm_num)
      · rw [Set.indicator_of_notMem hx]
        simp [jumpRamp_of_le (by linarith [not_lt.mp hx, hε2 m] : x ≤ a - ε m)]
    · by_cases hxa : a ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hxa)]
        refine tendsto_const_nhds.congr fun m ↦ ?_
        rw [jumpRamp_of_ge (hε_pos m) hxa]; simp [mul_comm]
      · rw [Set.indicator_of_notMem (fun hx ↦ hxa (Set.mem_Ici.mp hx))]
        obtain ⟨M, hM⟩ := exists_nat_gt (a / (a - x))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
        have hxlt : x < a := not_le.mp hxa
        have hεm : ε m < a - x := by
          dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
          have h1 : a < (a - x) * (M : ℝ) := by
            rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hxlt)).mp hM
          have h2 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [sub_pos.mpr hxlt]
        simp [jumpRamp_of_le (by linarith : x ≤ a - ε m)]
  exact tendsto_nhds_unique hLHS_m (hRHS_m.congr fun m ↦ (h_eps (hε_pos m) (hε2 m)).symm)

/-- Characteristic function of `largeJumpPart (ξ · ω) a t` for any `t ≥ 0` and `a > 0`. -/
theorem charFun_largeJumpPart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun (P.map (fun ω ↦ largeJumpPart (ξ · ω) a t)) u = Complex.exp ((t : ℂ) *
      ∫ x in Set.Ici a, (Complex.exp ((u * x : ℝ) * Complex.I) - 1)
        ∂hξ.realLevyTriplet.levyMeasure) := by
  have hm := measurable_largeJumpPart hξ ha t
  rw [charFun_apply, integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simpa [realLevyExponent_zero, RCLike.inner_apply, conj_trivial, mul_comm] using
    joint_charFun_small_large_of_nonneg hξ ha ht 0 u

/-- For `t ≥ 0` and `a > 0`, `largeJumpPart (ξ · ω) a t` has law
`compoundPoissonSemigroup (hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a)) t.toNNReal`. -/
theorem hasLaw_largeJumpPart_compoundPoissonSemigroup {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ largeJumpPart (ξ · ω) a t)
      (compoundPoissonSemigroup (hξ.realLevyTriplet.levyMeasure.restrict (Set.Ici a)) t.toNNReal)
      P := by
  have hprob := hξ.isProbabilityMeasure; have hm := measurable_largeJumpPart hξ ha t
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ largeJumpPart (ξ · ω) a t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hprob
  have _ := isFiniteMeasure_levy_restrict_Ici hξ.realLevyTriplet.isLevyMeasure ha
  refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  rw [charFun_largeJumpPart hξ ha ht u, charFun_compoundPoissonSemigroup, Real.coe_toNNReal t ht]
  rfl

/-- At any fixed time `t ≥ 0` and threshold `a > 0`, the small-jump part `smallJumpPart ξ a t` and
large-jump sum `largeJumpPart (ξ ·) a t` are independent under `P`. -/
theorem indepFun_smallJumpPart_largeJumpPart_at {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 ≤ t) :
    IndepFun (smallJumpPart ξ a t) (fun ω ↦ largeJumpPart (ξ · ω) a t) P := by
  have hprob := hξ.isProbabilityMeasure
  have hm1 := measurable_smallJumpPart hξ ha ht; have hm2 := measurable_largeJumpPart hξ ha t
  have _ := isFiniteMeasure_levy_restrict_Ici hξ.realLevyTriplet.isLevyMeasure ha
  rw [indepFun_iff_charFun_prod hm1.aemeasurable hm2.aemeasurable]; intro p
  let u := p.ofLp.1; let v := p.ofLp.2
  have hLHS : charFun (P.map (fun ω ↦ WithLp.toLp 2 (smallJumpPart ξ a t ω,
      largeJumpPart (ξ · ω) a t))) p = ∫ ω, Complex.exp (((u * smallJumpPart ξ a t ω +
        v * largeJumpPart (ξ · ω) a t : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply, integral_map (Measurable.aemeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hin : inner ℝ (WithLp.toLp 2 (smallJumpPart ξ a t ω, largeJumpPart (ξ · ω) a t)) p =
        u * smallJumpPart ξ a t ω + v * largeJumpPart (ξ · ω) a t := by
      simp [u, v, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    dsimp only; rw [hin]
  have hsm : charFun (P.map (smallJumpPart ξ a t)) u = Complex.exp ((t : ℂ) *
      (realLevyExponent hξ.realLevyTriplet u + ∫ x in Set.Ici a,
        (1 - Complex.exp ((u * x : ℝ) * Complex.I)) ∂hξ.realLevyTriplet.levyMeasure)) := by
    rw [charFun_apply, integral_map hm1.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using
      joint_charFun_small_large_of_nonneg hξ ha ht u 0
  have hlg : charFun (P.map (fun ω ↦ largeJumpPart (ξ · ω) a t)) v =
      Complex.exp ((t : ℂ) * ∫ x in Set.Ici a,
        (Complex.exp ((v * x : ℝ) * Complex.I) - 1) ∂hξ.realLevyTriplet.levyMeasure) :=
    charFun_largeJumpPart hξ ha ht v
  rw [hLHS, joint_charFun_small_large_of_nonneg hξ ha ht u v, hsm, hlg, ← Complex.exp_add]
  have hbd (c : ℝ) : ∀ x : ℝ, ‖Complex.exp ((c * x : ℝ) * Complex.I) - 1‖ ≤ 2 := fun _ ↦
    (norm_sub_le _ _).trans_eq (by simp only [Complex.norm_exp_ofReal_mul_I]; norm_num)
  have hi2 : IntegrableOn (fun x : ℝ ↦ Complex.exp ((v * x : ℝ) * Complex.I) - 1) (Set.Ici a)
      hξ.realLevyTriplet.levyMeasure :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 2 (ae_of_all _ (hbd v))
  have hi1 : IntegrableOn (fun x : ℝ ↦ 1 - Complex.exp ((u * x : ℝ) * Complex.I)) (Set.Ici a)
      hξ.realLevyTriplet.levyMeasure := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by fun_prop)) 2
    (ae_of_all _ fun x ↦ by simpa [norm_sub_rev] using hbd u x)
  congr 1; rw [← mul_add]; congr 1
  rw [add_assoc (realLevyExponent hξ.realLevyTriplet u), add_comm (∫ x in Set.Ici a,
    (1 - Complex.exp ((u * x : ℝ) * Complex.I)) ∂hξ.realLevyTriplet.levyMeasure),
    ← integral_add hi2 hi1]
  congr 2; ext x; ring

end ThinningAndCanonicalCPP

end ProbabilityTheory
