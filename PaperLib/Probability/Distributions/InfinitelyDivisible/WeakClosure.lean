module

public import PaperLib.Analysis.Complex.DistinguishedLog
public import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic
public import PaperLib.Probability.LevyProcess.ConvSemigroup

import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Linear-Affine Invariance, Continuous-Log Roots, and Weak Closure of Infinitely Divisible Laws

This module extends `PaperLib.Probability.Distributions.InfinitelyDivisible.Basic` with:

1. **Continuous linear, inner-product, and affine pushforward closure**
   (`PaperLib.ProbabilityTheory.IsInfinitelyDivisible.map_continuousLinearMap`,
   `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.map_inner`,
   `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.map_affine`,
   `PaperLib.ProbabilityTheory.isInfinitelyDivisible_map_cle_add_iff`) and continuous-time
   convolution semigroup marginals
   (`PaperLib.ProbabilityTheory.isInfinitelyDivisible_of_isConvSemigroup`,
   `PaperLib.ProbabilityTheory.isInfinitelyDivisible_compoundPoissonSemigroup`).
2. **Continuous-logarithm formula for $n$-th convolution roots**
   (`PaperLib.ProbabilityTheory.IsInfinitelyDivisible.charFun_eq_exp_div_of_convolutionPower`):
   for any infinitely divisible measure `μ` and probability root `ν.convolutionPower n = μ`
   (`0 < n`), `charFun ν z = exp (PaperLib.Complex.continuousLog (charFun μ) z / n)`.
3. **Weak-convergence closure** (`PaperLib.ProbabilityTheory.isInfinitelyDivisible_of_tendsto`):
   on any finite-dimensional real inner product space, weak limits of `ProbabilityMeasure`s with
   infinitely divisible underlying measures are infinitely divisible.

## Main declarations

* `PaperLib.ProbabilityTheory.isInfinitelyDivisible_iff_of_isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_of_isConvSemigroup`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_compoundPoissonSemigroup`.
* `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.map_continuousLinearMap`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.map_inner`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.map_affine`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_map_cle_add_iff`.
* `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.charFun_eq_exp_div_of_convolutionPower`.
* `PaperLib.ProbabilityTheory.isInfinitelyDivisible_of_tendsto`,
  `PaperLib.ProbabilityTheory.not_isInfinitelyDivisible_bernoulli_half`.

## References

* David Berger, Alexander Lindner, *A Cram\'er--Wold device for infinite divisibility of
  $\mathbb{Z}^d$-valued distributions*, arXiv:2011.08530 (2020) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory PaperLib.MeasureTheory.Measure

/-! ### Section 1: Semigroup Marginals and Linear-Affine Pushforward Closure -/

section AddMonoid

variable {E : Type*} [MeasurableSpace E] [AddMonoid E]

/-- Characterization of `IsInfinitelyDivisible μ` when `μ` is already known to be a probability
measure. -/
theorem isInfinitelyDivisible_iff_of_isProbabilityMeasure (μ : Measure E)
    [hμ : IsProbabilityMeasure μ] :
    IsInfinitelyDivisible μ ↔
      ∀ n : ℕ, 0 < n → ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hμ, h⟩⟩

/-- Every marginal `P t` of a continuous-time convolution semigroup `P` is infinitely divisible. -/
theorem isInfinitelyDivisible_of_isConvSemigroup {P : ℝ≥0 → Measure E}
    (hP : IsConvSemigroup P) (t : ℝ≥0) : IsInfinitelyDivisible (P t) := by
  have hmul : ∀ (m : ℕ) (s : ℝ≥0), (P s).convolutionPower m = P ((m : ℝ≥0) * s) := by
    intro m s
    induction m with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, Measure.convolutionPower_zero] using hP.zero.symm
    | succ m ih =>
      rw [Measure.convolutionPower_succ, ih, Nat.cast_succ, add_mul, one_mul, hP.conv]
  refine ⟨hP.isProbabilityMeasure t, fun n hn ↦ ⟨P (t / n), hP.isProbabilityMeasure _, ?_⟩⟩
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hmul n (t / n), mul_div_cancel₀ t hn0]

/-- Every marginal of `compoundPoissonSemigroup ν` for a finite jump intensity `ν` is infinitely
divisible. -/
theorem isInfinitelyDivisible_compoundPoissonSemigroup [MeasurableAdd₂ E]
    (ν : Measure E) [IsFiniteMeasure ν] (t : ℝ≥0) :
    IsInfinitelyDivisible (compoundPoissonSemigroup ν t) :=
  isInfinitelyDivisible_of_isConvSemigroup (isConvSemigroup_compoundPoissonSemigroup ν) t

end AddMonoid

section NormedSpace

/-- Pushforward of an infinitely divisible distribution along a continuous linear map between real
normed spaces is infinitely divisible. -/
theorem IsInfinitelyDivisible.map_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [MeasurableAdd₂ F]
    {μ : Measure E} (hμ : IsInfinitelyDivisible μ) (L : E →L[ℝ] F) :
    IsInfinitelyDivisible (μ.map L) :=
  hμ.map L.toAddMonoidHom L.continuous.measurable

/-- Every one-dimensional inner-product projection `x ↦ ⟪a, x⟫_ℝ` of an infinitely divisible
distribution on a real inner product space is infinitely divisible. -/
theorem IsInfinitelyDivisible.map_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E]
    {μ : Measure E} (hμ : IsInfinitelyDivisible μ) (a : E) :
    IsInfinitelyDivisible (μ.map (fun x ↦ ⟪a, x⟫_ℝ)) :=
  hμ.map_continuousLinearMap (innerSL ℝ a)

/-- Pushforward of an infinitely divisible distribution along a continuous affine map
`x ↦ L x + v` is infinitely divisible. -/
theorem IsInfinitelyDivisible.map_affine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [MeasurableAdd₂ F]
    {μ : Measure E} (hμ : IsInfinitelyDivisible μ) (L : E →L[ℝ] F) (v : F) :
    IsInfinitelyDivisible (μ.map (fun x ↦ L x + v)) := by
  have hL : IsInfinitelyDivisible (μ.map L) := hμ.map_continuousLinearMap L
  let _ := hL.isProbabilityMeasure
  have hconv : (μ.map L) ∗ Measure.dirac v = μ.map (fun x ↦ L x + v) := by
    rw [Measure.conv_dirac,
      Measure.map_map (measurable_add_const v) L.continuous.measurable]
    rfl
  exact hconv ▸ hL.conv (isInfinitelyDivisible_dirac v)

/-- Invariance of `IsInfinitelyDivisible` under invertible continuous affine transformations
`x ↦ L x + v` (`L : E ≃L[ℝ] F`). -/
theorem isInfinitelyDivisible_map_cle_add_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [MeasurableAdd₂ F]
    {μ : Measure E} (L : E ≃L[ℝ] F) (v : F) :
    IsInfinitelyDivisible (μ.map (fun x ↦ L x + v)) ↔ IsInfinitelyDivisible μ := by
  constructor
  · intro h
    have hback := h.map_affine L.symm.toContinuousLinearMap (-L.symm v)
    have h1 : Measurable (fun y : F ↦ L.symm.toContinuousLinearMap y + (-L.symm v)) :=
      (L.symm.continuous.add continuous_const).measurable
    have h2 : Measurable (fun x : E ↦ L x + v) :=
      (L.continuous.add continuous_const).measurable
    have hcomp : (μ.map (fun x ↦ L x + v)).map
        (fun y ↦ L.symm.toContinuousLinearMap y + (-L.symm v)) = μ := by
      rw [Measure.map_map h1 h2]
      have hid : ((fun y : F ↦ L.symm.toContinuousLinearMap y + (-L.symm v)) ∘
          fun x : E ↦ L x + v) = id := by
        ext x
        simp
      rw [hid, Measure.map_id]
    rwa [hcomp] at hback
  · exact fun h ↦ h.map_affine L.toContinuousLinearMap v

end NormedSpace

/-! ### Section 2: Continuous-Logarithm $n$-th Roots and Weak Closure -/

section WeakClosureHelpers

private theorem continuous_charFun_of_isFiniteMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (charFun μ) := by
  have heq : charFun μ = fun t ↦ VectorFourier.fourierIntegral Real.probChar μ (innerₗ E) 1 (-t) :=
    funext charFun_eq_fourierIntegral
  rw [heq]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_probChar continuous_inner
    (integrable_const (1 : ℂ))).comp continuous_neg

private theorem one_sub_cos_two_mul_le (θ : ℝ) :
    1 - Real.cos (2 * θ) ≤ 4 * (1 - Real.cos θ) := by
  nlinarith [Real.cos_two_mul θ, Real.cos_le_one θ, Real.neg_one_le_cos θ]

private theorem forall_ne_zero_of_doubling_rpow_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℂ} (hcont : Continuous φ) (h0 : φ 0 = 1)
    (hdoub : ∀ m : ℕ, 0 < m → ∀ u : E,
      1 - ‖φ ((2 : ℝ) • u)‖ ^ (2 / (m : ℝ)) ≤ 4 * (1 - ‖φ u‖ ^ (2 / (m : ℝ)))) :
    ∀ z : E, φ z ≠ 0 := by
  have hstep : ∀ u : E, φ u ≠ 0 → φ ((2 : ℝ) • u) ≠ 0 := fun u hu hzero ↦ by
    have hexp_lim : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have hmul := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at hmul
      exact hmul.congr fun k ↦ (div_eq_mul_one_div 2 ((k : ℝ) + 1)).symm
    have hrpow_lim : Tendsto (fun k : ℕ ↦ ‖φ u‖ ^ (2 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
      have hc := (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hu) (b := 0)).tendsto.comp
        hexp_lim
      rw [Real.rpow_zero] at hc
      exact hc
    have hrhs_lim : Tendsto (fun k : ℕ ↦ 4 * (1 - ‖φ u‖ ^ (2 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrpow_lim).const_mul 4
      simpa using h1
    obtain ⟨k, hk⟩ := (hrhs_lim.eventually (gt_mem_nhds zero_lt_one)).exists
    have hm_pos : 0 < k + 1 := Nat.succ_pos k
    have hbd := hdoub (k + 1) hm_pos u
    have hexp_ne : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hzero, norm_zero, Real.zero_rpow hexp_ne, sub_zero, Nat.cast_succ] at hbd
    linarith
  have hiter : ∀ (k : ℕ) (u : E), φ u ≠ 0 → φ (((2 : ℝ) ^ k) • u) ≠ 0 := by
    intro k
    induction k with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      rw [pow_succ', mul_smul]
      exact hstep _ (ih u hu)
  have hnhds : {v : E | (1 / 2 : ℝ) < ‖φ v‖} ∈ 𝓝 (0 : E) :=
    (isOpen_lt continuous_const hcont.norm).mem_nhds (by simp [h0]; norm_num)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  intro z
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖z‖ / δ) one_lt_two
  let u : E := ((2 : ℝ) ^ k)⁻¹ • z
  have hu_ball : u ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div,
      div_lt_iff₀ (by positivity)]
    have hk' := (div_lt_iff₀ hδ_pos).mp hk
    linarith
  have hu_ne : φ u ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans (hball hu_ball))
  have hz_eq : ((2 : ℝ) ^ k) • u = z := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  exact hz_eq ▸ hiter k u hu_ne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem one_sub_norm_charFun_two_smul_sq_le (ν : Measure E) [IsProbabilityMeasure ν]
    (u : E) :
    1 - ‖charFun ν ((2 : ℝ) • u)‖ ^ 2 ≤ 4 * (1 - ‖charFun ν u‖ ^ 2) := by
  rw [one_sub_norm_sq_charFun_eq_integral ν ((2 : ℝ) • u),
    one_sub_norm_sq_charFun_eq_integral ν u, ← integral_const_mul]
  have h1 : Integrable (fun x : E ↦ 1 - Real.cos ⟪x, (2 : ℝ) • u⟫_ℝ) (symmetrize ν) :=
    (integrable_const 1).sub ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
  have h2 : Integrable (fun x : E ↦ 4 * (1 - Real.cos ⟪x, u⟫_ℝ)) (symmetrize ν) :=
    ((integrable_const 1).sub ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))).const_mul 4
  refine integral_mono_ae h1 h2 (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_right]
  exact one_sub_cos_two_mul_le ⟪x, u⟫_ℝ

private theorem one_sub_norm_charFun_two_smul_rpow_le {μ : Measure E}
    (hμ : IsInfinitelyDivisible μ) {m : ℕ} (hm : 0 < m) (u : E) :
    1 - ‖charFun μ ((2 : ℝ) • u)‖ ^ (2 / (m : ℝ)) ≤
      4 * (1 - ‖charFun μ u‖ ^ (2 / (m : ℝ))) := by
  obtain ⟨ν, hν_prob, hpow⟩ := hμ.exists_convolutionPower hm
  have hnorm_eq : ∀ w : E, ‖charFun μ w‖ ^ (2 / (m : ℝ)) = ‖charFun ν w‖ ^ 2 := fun w ↦ by
    have hcf : ‖charFun μ w‖ = ‖charFun ν w‖ ^ m := by
      rw [← hpow, Measure.charFun_convolutionPower, norm_pow]
    rw [hcf, ← Real.rpow_natCast ‖charFun ν w‖ m, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_two]
  rw [hnorm_eq ((2 : ℝ) • u), hnorm_eq u]
  exact one_sub_norm_charFun_two_smul_sq_le ν u

/-- If `μ` is infinitely divisible and `ν.convolutionPower n = μ` for a probability measure `ν`
(`0 < n`), then `charFun ν z = exp (continuousLog (charFun μ) z / n)` for all `z : E`. -/
theorem IsInfinitelyDivisible.charFun_eq_exp_div_of_convolutionPower {μ ν : Measure E}
    (hμ : IsInfinitelyDivisible μ) {n : ℕ} (hn : 0 < n)
    (hν : IsProbabilityMeasure ν) (hpow : ν.convolutionPower n = μ) (z : E) :
    charFun ν z = Complex.exp (PaperLib.Complex.continuousLog (charFun μ) z / n) := by
  let _ := hμ.isProbabilityMeasure
  have hν_ne : ∀ w : E, charFun ν w ≠ 0 := fun w hw ↦ by
    apply hμ.charFun_ne_zero w
    rw [← hpow, Measure.charFun_convolutionPower, hw, zero_pow hn.ne']
  have hdlog_ν : PaperLib.Complex.IsDistinguishedLog (charFun ν)
      (PaperLib.Complex.continuousLog (charFun ν)) :=
    PaperLib.Complex.isDistinguishedLog_continuousLog (continuous_charFun_of_isFiniteMeasure ν)
      (by simp) hν_ne
  have hpow_fn : charFun μ = charFun ν ^ n := funext fun w ↦ by
    rw [← hpow, Measure.charFun_convolutionPower, Pi.pow_apply]
  have hdlog_eq : PaperLib.Complex.continuousLog (charFun μ) =
      n • PaperLib.Complex.continuousLog (charFun ν) :=
    (hpow_fn ▸ hdlog_ν.pow n).continuousLog_eq
  have hdiv : PaperLib.Complex.continuousLog (charFun ν) z =
      PaperLib.Complex.continuousLog (charFun μ) z / n := by
    have hz := congrFun hdlog_eq z
    simp only [Pi.smul_apply, nsmul_eq_mul] at hz
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hz, mul_div_cancel_left₀ _ hn_c]
  rw [← hdiv,
    PaperLib.Complex.exp_continuousLog (continuous_charFun_of_isFiniteMeasure ν) hν_ne z]

end WeakClosureHelpers

section WeakClosure

private theorem norm_exp_inner_sub_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u₁ u₂ : E) :
    ‖Complex.exp (⟪x, u₁⟫_ℝ * Complex.I) - Complex.exp (⟪x, u₂⟫_ℝ * Complex.I)‖ ≤
      ‖x‖ * ‖u₁ - u₂‖ := by
  have hfactor : Complex.exp (⟪x, u₁⟫_ℝ * Complex.I) - Complex.exp (⟪x, u₂⟫_ℝ * Complex.I) =
      Complex.exp (⟪x, u₂⟫_ℝ * Complex.I) *
        (Complex.exp (Complex.I * ((⟪x, u₁ - u₂⟫_ℝ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right, Complex.ofReal_sub]
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ⟪x, u₁ - u₂⟫_ℝ)).trans
    (norm_inner_le_norm x (u₁ - u₂))

private theorem norm_charFun_sub_le_of_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    {K : Set E} (hK : IsCompact K) {R : ℝ} (hR0 : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (u₁ u₂ : E) :
    ‖charFun ρ u₁ - charFun ρ u₂‖ ≤ R * ‖u₁ - u₂‖ + 2 * ρ.real Kᶜ := by
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let diff : E → ℂ := fun x ↦
    Complex.exp (⟪x, u₁⟫_ℝ * Complex.I) - Complex.exp (⟪x, u₂⟫_ℝ * Complex.I)
  have hdiff_int : Integrable diff ρ :=
    (TauCeti.integrable_exp_inner_mul_I u₁).sub (TauCeti.integrable_exp_inner_mul_I u₂)
  have hdiff_le_two : ∀ x : E, ‖diff x‖ ≤ 2 := fun x ↦ by
    calc
      ‖diff x‖ ≤ ‖Complex.exp (⟪x, u₁⟫_ℝ * Complex.I)‖ +
          ‖Complex.exp (⟪x, u₂⟫_ℝ * Complex.I)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [Complex.norm_exp_ofReal_mul_I]
      _ = 2 := one_add_one_eq_two
  calc
    ‖charFun ρ u₁ - charFun ρ u₂‖ = ‖∫ x, diff x ∂ρ‖ := by
      rw [charFun_apply, charFun_apply, ← integral_sub
        (TauCeti.integrable_exp_inner_mul_I u₁) (TauCeti.integrable_exp_inner_mul_I u₂)]
    _ ≤ ∫ x, ‖diff x‖ ∂ρ := norm_integral_le_integral_norm diff
    _ = (∫ x in K, ‖diff x‖ ∂ρ) + ∫ x in Kᶜ, ‖diff x‖ ∂ρ :=
      (integral_add_compl hK_meas hdiff_int.norm).symm
    _ ≤ (∫ _ in K, R * ‖u₁ - u₂‖ ∂ρ) + ∫ _ in Kᶜ, (2 : ℝ) ∂ρ := by
      refine add_le_add ?_ ?_
      · refine setIntegral_mono_on hdiff_int.norm.integrableOn integrableOn_const hK_meas
          fun x hx ↦ (norm_exp_inner_sub_le x u₁ u₂).trans ?_
        exact mul_le_mul_of_nonneg_right (hKR x hx) (norm_nonneg _)
      · exact setIntegral_mono_on hdiff_int.norm.integrableOn integrableOn_const hK_meas.compl
          fun x _ ↦ hdiff_le_two x
    _ = ρ.real K * (R * ‖u₁ - u₂‖) + ρ.real Kᶜ * 2 := by simp [smul_eq_mul]
    _ ≤ 1 * (R * ‖u₁ - u₂‖) + 2 * ρ.real Kᶜ := by
      have hK_le : ρ.real K ≤ 1 := by simp
      have hprod_nonneg : 0 ≤ R * ‖u₁ - u₂‖ := mul_nonneg hR0 (norm_nonneg _)
      linarith [mul_le_mul_of_nonneg_right hK_le hprod_nonneg]
    _ = R * ‖u₁ - u₂‖ + 2 * ρ.real Kᶜ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem tendstoUniformlyOn_charFun_segment
    {μseq : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h_lim : Tendsto μseq atTop (𝓝 μ₀)) (z : E) :
    TendstoUniformlyOn (fun k (t : ℝ) ↦ charFun (μseq k : Measure E) (t • z))
      (fun t ↦ charFun (μ₀ : Measure E) (t • z)) atTop (Icc 0 1) := by
  have hchar_lim := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h_lim
  have htight_seq : IsTightMeasureSet (Set.range fun k ↦ (μseq k : Measure E)) :=
    isTightMeasureSet_of_tendsto_charFun
      (continuous_charFun_of_isFiniteMeasure (μ₀ : Measure E)).continuousAt hchar_lim
  have hunif_0 : UniformContinuousOn
      (fun t : ℝ ↦ charFun (μ₀ : Measure E) (t • z)) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuous_charFun_of_isFiniteMeasure (μ₀ : Measure E)).comp
        (continuous_id.smul continuous_const)).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η : ℝ := ε / 8
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif_0 (3 * ε / 8) (by positivity)
  obtain ⟨K, hK_compact, hK_compl⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight_seq
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
  obtain ⟨R₀, hKR₀⟩ := hK_compact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hKR₀ hx)).trans (le_max_left _ _)
  have hcompl_real : ∀ k : ℕ, (μseq k : Measure E).real Kᶜ ≤ η := fun k ↦ by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_compl _ ⟨k, rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal hη_pos.le)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (R * ‖z‖ / η) (1 / δ₀))
  have hN_gt1 : R * ‖z‖ / η < N := (le_max_left _ _).trans_lt hN_gt
  have hN_gt2 : 1 / δ₀ < N := (le_max_right _ _).trans_lt hN_gt
  have hN_real_pos : (0 : ℝ) < N := (div_pos one_pos hδ₀_pos).trans hN_gt2
  have hinv_lt_δ₀ : 1 / (N : ℝ) < δ₀ :=
    (div_lt_iff₀ hN_real_pos).mpr ((div_lt_iff₀ hδ₀_pos).mp hN_gt2 |>.trans_eq (mul_comm _ _))
  have hstep_lt : R * (‖z‖ / N) < η := by
    have h1 : R * (‖z‖ / N) = (R * ‖z‖) / N := (mul_div_assoc R ‖z‖ N).symm
    rw [h1, div_lt_iff₀ hN_real_pos]
    have h2 := (div_lt_iff₀ hη_pos).mp hN_gt1
    linarith
  have hev_grid : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (N + 1),
      ‖charFun (μseq k : Measure E) (((j : ℝ) / N) • z) -
        charFun (μ₀ : Measure E) (((j : ℝ) / N) • z)‖ < ε / 4 := by
    rw [eventually_all_finset]
    intro j _
    have hpt := hchar_lim (((j : ℝ) / N) • z)
    refine (Metric.tendsto_nhds.mp hpt (ε / 4) (by positivity)).mono fun k hk ↦ ?_
    simpa [dist_eq_norm] using hk
  filter_upwards [hev_grid] with k hk t ht
  let j : ℕ := min ⌊t * N⌋₊ N
  have hj_le : j ≤ N := min_le_right _ _
  have hj_mem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
  have hj_Icc : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg j) hN_real_pos.le,
      (div_le_one hN_real_pos).mpr (by exact_mod_cast hj_le)⟩
  have hdist_t : |t - (j : ℝ) / N| ≤ 1 / (N : ℝ) := by
    have htN_nonneg : 0 ≤ t * N := mul_nonneg ht.1 hN_real_pos.le
    by_cases hle : ⌊t * N⌋₊ ≤ N
    · have hj_eq : j = ⌊t * N⌋₊ := min_eq_left hle
      rw [hj_eq, abs_le]
      have hlo : (⌊t * N⌋₊ : ℝ) ≤ t * N := Nat.floor_le htN_nonneg
      have hhi : t * N < (⌊t * N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t * N)
      have h1 : (⌊t * N⌋₊ : ℝ) / N ≤ t := (div_le_iff₀ hN_real_pos).mpr hlo
      have h2 : t ≤ ((⌊t * N⌋₊ : ℝ) + 1) / N := (le_div_iff₀ hN_real_pos).mpr hhi.le
      rw [add_div] at h2
      have hinv_nn : 0 ≤ 1 / (N : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
    · have hj_eq : j = N := min_eq_right (le_of_not_ge hle)
      have ht1 : t = 1 := by
        have hgt : N < ⌊t * N⌋₊ := not_le.mp hle
        have hN1 : (N : ℝ) < t * N :=
          (Nat.cast_lt.mpr hgt).trans_le (Nat.floor_le htN_nonneg)
        have : 1 < t := (lt_mul_iff_one_lt_left hN_real_pos).mp (by linarith)
        linarith [ht.2]
      rw [hj_eq, ht1, div_self hN_real_pos.ne', sub_self, abs_zero]
      positivity
  have hnorm_diff : ‖t • z - ((j : ℝ) / N) • z‖ ≤ ‖z‖ / N := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      |t - (j : ℝ) / N| * ‖z‖ ≤ (1 / (N : ℝ)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right hdist_t (norm_nonneg z)
      _ = ‖z‖ / N := by ring
  have hbd_k : ‖charFun (μseq k : Measure E) (t • z) -
      charFun (μseq k : Measure E) (((j : ℝ) / N) • z)‖ < 3 * ε / 8 := by
    have h1 := norm_charFun_sub_le_of_compact (μseq k : Measure E) hK_compact hR0 hKR
      (t • z) (((j : ℝ) / N) • z)
    have h2 : R * ‖t • z - ((j : ℝ) / N) • z‖ ≤ R * (‖z‖ / N) :=
      mul_le_mul_of_nonneg_left hnorm_diff hR0
    have h3 : (μseq k : Measure E).real Kᶜ ≤ η := hcompl_real k
    dsimp only [η] at hstep_lt h3
    linarith
  have hbd_0 : ‖charFun (μ₀ : Measure E) (((j : ℝ) / N) • z) -
      charFun (μ₀ : Measure E) (t • z)‖ < 3 * ε / 8 := by
    have hd : dist ((j : ℝ) / N) t < δ₀ := by
      rw [dist_comm, Real.dist_eq]
      exact hdist_t.trans_lt hinv_lt_δ₀
    simpa only [dist_eq_norm] using hδ₀ ((j : ℝ) / N) hj_Icc t ht hd
  have hbd_mid := hk j hj_mem
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖charFun (μseq k : Measure E) (t • z) - charFun (μ₀ : Measure E) (t • z)‖ ≤
        ‖charFun (μseq k : Measure E) (t • z) -
            charFun (μseq k : Measure E) (((j : ℝ) / N) • z)‖ +
          ‖charFun (μseq k : Measure E) (((j : ℝ) / N) • z) -
            charFun (μ₀ : Measure E) (((j : ℝ) / N) • z)‖ +
          ‖charFun (μ₀ : Measure E) (((j : ℝ) / N) • z) -
            charFun (μ₀ : Measure E) (t • z)‖ := by
      have htri1 := norm_sub_le
        (charFun (μseq k : Measure E) (t • z) - charFun (μ₀ : Measure E) (((j : ℝ) / N) • z))
        (charFun (μ₀ : Measure E) (t • z) - charFun (μ₀ : Measure E) (((j : ℝ) / N) • z))
      rw [sub_sub_sub_cancel_right, norm_sub_rev (charFun (μ₀ : Measure E) (t • z))] at htri1
      have htri2 := norm_sub_le
        (charFun (μseq k : Measure E) (t • z) -
          charFun (μseq k : Measure E) (((j : ℝ) / N) • z))
        (charFun (μ₀ : Measure E) (((j : ℝ) / N) • z) -
          charFun (μseq k : Measure E) (((j : ℝ) / N) • z))
      rw [sub_sub_sub_cancel_right,
        norm_sub_rev (charFun (μ₀ : Measure E) (((j : ℝ) / N) • z))] at htri2
      linarith
    _ < 3 * ε / 8 + ε / 4 + 3 * ε / 8 := by linarith
    _ = ε := by ring

/-- **Weak closure of infinitely divisible laws**: on a finite-dimensional real inner product space,
any weak limit of infinitely divisible probability measures is infinitely divisible. -/
theorem isInfinitelyDivisible_of_tendsto {μseq : ℕ → ProbabilityMeasure E}
    {μ₀ : ProbabilityMeasure E}
    (h_id : ∀ k, IsInfinitelyDivisible (μseq k : Measure E))
    (h_lim : Tendsto μseq atTop (𝓝 μ₀)) :
    IsInfinitelyDivisible (μ₀ : Measure E) := by
  have hchar_lim := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h_lim
  have hdoub_lim : ∀ m : ℕ, 0 < m → ∀ u : E,
      1 - ‖charFun (μ₀ : Measure E) ((2 : ℝ) • u)‖ ^ (2 / (m : ℝ)) ≤
        4 * (1 - ‖charFun (μ₀ : Measure E) u‖ ^ (2 / (m : ℝ))) := fun m hm u ↦ by
    have hexp_nn : 0 ≤ 2 / (m : ℝ) := by positivity
    have hcont_rpow : Continuous fun x : ℝ ↦ x ^ (2 / (m : ℝ)) :=
      Real.continuous_rpow_const hexp_nn
    have hlhs : Tendsto
        (fun k ↦ 1 - ‖charFun (μseq k : Measure E) ((2 : ℝ) • u)‖ ^ (2 / (m : ℝ))) atTop
        (𝓝 (1 - ‖charFun (μ₀ : Measure E) ((2 : ℝ) • u)‖ ^ (2 / (m : ℝ)))) :=
      tendsto_const_nhds.sub ((hcont_rpow.tendsto _).comp (hchar_lim ((2 : ℝ) • u)).norm)
    have hrhs : Tendsto
        (fun k ↦ 4 * (1 - ‖charFun (μseq k : Measure E) u‖ ^ (2 / (m : ℝ)))) atTop
        (𝓝 (4 * (1 - ‖charFun (μ₀ : Measure E) u‖ ^ (2 / (m : ℝ))))) :=
      (tendsto_const_nhds.sub ((hcont_rpow.tendsto _).comp (hchar_lim u).norm)).const_mul 4
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun k ↦ one_sub_norm_charFun_two_smul_rpow_le (h_id k) hm u)
  have hμ₀_ne : ∀ z : E, charFun (μ₀ : Measure E) z ≠ 0 :=
    forall_ne_zero_of_doubling_rpow_bound (continuous_charFun_of_isFiniteMeasure (μ₀ : Measure E))
      (by simp) hdoub_lim
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  choose νraw hνraw_prob hνraw_pow using fun k ↦ (h_id k).exists_convolutionPower hn
  let νseq : ℕ → ProbabilityMeasure E := fun k ↦ ⟨νraw k, hνraw_prob k⟩
  let g : E → ℂ := fun z ↦
    Complex.exp (PaperLib.Complex.continuousLog (charFun (μ₀ : Measure E)) z / n)
  have hg_cont : Continuous g :=
    Complex.continuous_exp.comp
      ((PaperLib.Complex.continuous_continuousLog
        (continuous_charFun_of_isFiniteMeasure (μ₀ : Measure E)) hμ₀_ne).div_const (n : ℂ))
  have hν_tendsto : ∀ z : E,
      Tendsto (fun k ↦ charFun (νseq k : Measure E) z) atTop (𝓝 (g z)) := fun z ↦ by
    have hdlog := PaperLib.Complex.tendsto_continuousLog_of_tendstoUniformlyOn_segment
      (fun k ↦ continuous_charFun_of_isFiniteMeasure (μseq k : Measure E))
      (fun _ ↦ by simp)
      (fun k y ↦ (h_id k).charFun_ne_zero y)
      (continuous_charFun_of_isFiniteMeasure (μ₀ : Measure E))
      (by simp) hμ₀_ne
      (tendstoUniformlyOn_charFun_segment h_lim z)
    have hexp_lim := (Complex.continuous_exp.tendsto _).comp (hdlog.div_const (n : ℂ))
    refine hexp_lim.congr fun k ↦ ?_
    exact ((h_id k).charFun_eq_exp_div_of_convolutionPower hn (hνraw_prob k) (hνraw_pow k) z).symm
  obtain ⟨ν₀, ⟨hν₀_char, _⟩, _⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := νseq) hg_cont.continuousAt hν_tendsto
  refine ⟨(ν₀ : Measure E), inferInstance, Measure.ext_of_charFun <| funext fun z ↦ ?_⟩
  rw [Measure.charFun_convolutionPower, hν₀_char]
  dsimp only [g]
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    PaperLib.Complex.exp_continuousLog (continuous_charFun_of_isFiniteMeasure (μ₀ : Measure E))
      hμ₀_ne z]

/-- Negative witness on `ℝ`: the symmetric Bernoulli distribution
`(1 / 2) • δ_0 + (1 / 2) • δ_1` is not infinitely divisible because its characteristic function
vanishes at `π`. -/
theorem not_isInfinitelyDivisible_bernoulli_half :
    ¬ IsInfinitelyDivisible
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by
  intro h
  apply h.charFun_ne_zero Real.pi
  let μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have h1 : Integrable (fun x : ℝ ↦ Complex.exp (Real.pi * x * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable (fun x : ℝ ↦ Complex.exp (Real.pi * x * Complex.I))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  change charFun μ Real.pi = 0
  rw [charFun_apply_real, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have htoReal : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [htoReal, Complex.real_smul, Complex.real_smul]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
  push_cast
  ring

end WeakClosure

end PaperLib.ProbabilityTheory
