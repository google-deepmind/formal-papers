module

public import PaperLib.Probability.RandomWalk.BarrierWalk.CauchyCLT
public import PaperLib.Probability.RandomWalk.BarrierWalk.Renewal

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Cauchy-Domain Scale Relations and First-Passage Limit for Barrier Random Walks

First-passage (exceedance-time) distributional limit theorem and auxiliary regular-variation
bridges in the asymmetric Cauchy domain (`α = 1`, `β = -1`), serving as the first-passage stage of
Iksanov and Möhle (2008), Theorem 1.4 under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.cauchyDrift`, `ProbabilityTheory.cauchyDrift_def`,
  `ProbabilityTheory.cauchyDrift_apply`: truncated-mean drift `φ(x) = x ∫_0^{c(x)} P(X > y) dy`.
* `ProbabilityTheory.integral_tailLt_natCast`, `ProbabilityTheory.integral_tailLt_eq_floor_add`,
  `ProbabilityTheory.not_integrable_natCast_of_tendsto_tailSum_atTop`,
  `ProbabilityTheory.exists_isSlowlyVarying_sum_tail_of_cauchyTail`: truncated-mean representations,
  infinite-expectation criterion, and slow-variation bridge without measurability on `ℓ`.
* `ProbabilityTheory.tendsto_cauchyScale_comp_atTop`, `ProbabilityTheory.tendsto_b_atTop`,
  `ProbabilityTheory.tendsto_a_mul_tailLt_div_cauchyScale`, `ProbabilityTheory.tendsto_a_atTop`,
  `ProbabilityTheory.tendsto_a_div_b_zero`, `ProbabilityTheory.tendsto_c_ratio_of_equiv`,
  `ProbabilityTheory.tendsto_mul_tailLe_const_mul_cauchyScale`,
  `ProbabilityTheory.eventually_cauchyScale_le_floor_two_mul`: scale divergence, asymptotic
  inversion, ratio invariance, and tail-multiplier limits.
* `ProbabilityTheory.tendstoInDistribution_walkExceedTime_cauchyDomain`,
  `ProbabilityTheory.tendsto_charFun_walkExceedTime_cauchyDomain`: first-passage distributional and
  characteristic-function limit theorems for `walkExceedTime`.

## References

* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, CUP, 1987.
* A. Iksanov and M. Möhle, *On the number of jumps of random walks with a barrier*, Advances in
  Applied Probability **40** (2008), 206–228.
* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Real
open scoped Asymptotics BigOperators ENNReal Interval Topology

namespace ProbabilityTheory

private lemma equiv_div_one {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (h : u ~[l] v) (hv : ∀ᶠ i in l, v i ≠ 0) :
    Tendsto (fun i ↦ u i / v i) l (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one hv).mp h

private lemma measurable_natCast_affine {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ}
    (hf : Measurable f) (a b : ℝ) : Measurable (fun ω ↦ ((f ω : ℝ) - a) / b) :=
  (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp hf).sub_const a).div_const b

private lemma tendsto_nat_of_cast {f : ℕ → ℕ}
    (hf : Tendsto (fun n ↦ (f n : ℝ)) atTop atTop) : Tendsto f atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_ge_atTop (M : ℝ))
    exact ⟨N, fun n hn ↦ Nat.cast_le.mp (hN n hn)⟩

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-! ### 1. Truncated-Mean Drift and Mean Slow-Variation Bridge -/

section MeanSlowVariation

/-- Truncated-mean drift function `φ(x) = x * ∫ y in (0 : ℝ)..(c x), P.real {ω | y < X ω}`. -/
noncomputable def cauchyDrift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℕ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * ∫ y in (0 : ℝ)..(c x), P.real {ω | y < (X ω : ℝ)}

/-- Definitional expansion of `ProbabilityTheory.cauchyDrift` as a function. -/
lemma cauchyDrift_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℕ) (c : ℝ → ℝ) :
    cauchyDrift P X c =
      fun x ↦ x * ∫ y in (0 : ℝ)..(c x), P.real {ω | y < (X ω : ℝ)} := by rfl

/-- Evaluation of `ProbabilityTheory.cauchyDrift` at `x : ℝ`. -/
@[simp, grind =]
lemma cauchyDrift_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℕ) (c : ℝ → ℝ) (x : ℝ) :
    cauchyDrift P X c x = x * ∫ y in (0 : ℝ)..(c x), P.real {ω | y < (X ω : ℝ)} := by rfl

private lemma antitone_tailLt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℕ) : Antitone (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) :=
  fun _ _ hab ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt hab h

private lemma integral_tailLt_Icc_unit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℕ) (j : ℕ) :
    ∫ y in (j : ℝ)..((j + 1 : ℕ) : ℝ), P.real {ω | y < (X ω : ℝ)} =
      P.real {ω | j + 1 ≤ X ω} := by
  have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ι (j : ℝ) ((j + 1 : ℕ) : ℝ) →
      P.real {ω | y < (X ω : ℝ)} = P.real {ω | j + 1 ≤ X ω} :=
    (ae_iff.mpr (by simp) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ ((j + 1 : ℕ) : ℝ)).mono
      fun y hy hm ↦ by
        rw [uIoc_of_le hle] at hm
        have hlt := lt_of_le_of_ne hm.2 hy
        refine congrArg P.real (Set.ext fun ω ↦ ?_)
        simp only [mem_ofPred_eq]
        exact ⟨fun h ↦ Nat.succ_le_of_lt (Nat.cast_lt.mp (hm.1.trans h)),
          fun h ↦ hlt.trans_le (Nat.cast_le.mpr h)⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
    show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, smul_eq_mul, one_mul]

/-- Layer-cake identity on `[0, n]` for `ℕ`-valued random variables:
`∫ y in (0 : ℝ)..(n : ℝ), P.real {ω | y < X ω} = ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}`. -/
theorem integral_tailLt_natCast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℕ) (n : ℕ) :
    ∫ y in (0 : ℝ)..(n : ℝ), P.real {ω | y < (X ω : ℝ)} =
      ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((antitone_tailLt P X).intervalIntegrable (μ := volume) (a := 0) (b := n))
      ((antitone_tailLt P X).intervalIntegrable (μ := volume) (a := n) (b := ((n + 1 : ℕ) : ℝ)))
    rw [← h1, ih, integral_tailLt_Icc_unit, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- Layer-cake identity on `[0, x]` (`0 ≤ x`) decomposing `∫_0^x P(X > y) dy` into the truncated
tail sum up to `⌊x⌋₊` plus the fractional remainder `(x - ⌊x⌋₊) * P(⌊x⌋₊ < X)`. -/
theorem integral_tailLt_eq_floor_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)} =
      (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, P.real {ω | j ≤ X ω}) +
        (x - (⌊x⌋₊ : ℝ)) * P.real {ω | ⌊x⌋₊ < X ω} := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((antitone_tailLt P X).intervalIntegrable (μ := volume) (a := 0) (b := ⌊x⌋₊))
    ((antitone_tailLt P X).intervalIntegrable (μ := volume) (a := ⌊x⌋₊) (b := x))
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ι (⌊x⌋₊ : ℝ) x →
      P.real {ω | y < (X ω : ℝ)} = P.real {ω | ⌊x⌋₊ < X ω} :=
    Eventually.of_forall fun y hy ↦ by
      rw [uIoc_of_le (Nat.floor_le hx)] at hy
      refine congrArg P.real (Set.ext fun ω ↦ ?_)
      simp only [mem_ofPred_eq]
      exact ⟨fun h ↦ Nat.cast_lt.mp (hy.1.trans h), fun h ↦
        (hy.2.trans_lt (Nat.lt_floor_add_one x)).trans_le (by exact_mod_cast Nat.succ_le_of_lt h)⟩
  rw [← hsplit, integral_tailLt_natCast, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_const, smul_eq_mul]

/-- Infinite-expectation criterion for `ℕ`-valued random variables: if the truncated tail sum
`∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}` diverges to `+∞`, then `ω ↦ (X ω : ℝ)` is not
`P`-integrable. -/
theorem not_integrable_natCast_of_tendsto_tailSum_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} (hX : Measurable X)
    (htop : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}) atTop atTop) :
    ¬ Integrable (fun ω ↦ (X ω : ℝ)) P := by
  intro hint
  have hle : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω} ≤ ∫ ω, (X ω : ℝ) ∂P := by
    intro n
    have hm : ∀ j : ℕ, MeasurableSet {ω | j ≤ X ω} := fun _ ↦ hX measurableSet_Ici
    have hi : ∀ j : ℕ, Integrable ({ω | j ≤ X ω}.indicator fun _ ↦ (1 : ℝ)) P :=
      fun j ↦ (integrable_const (1 : ℝ)).indicator (hm j)
    have hsum_eq : ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω} =
        ∫ ω, ∑ j ∈ Finset.Icc 1 n, {ω' | j ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [integral_finsetSum (Finset.Icc 1 n) fun j _ ↦ hi j]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_indicator_const (1 : ℝ) (hm j), smul_eq_mul, mul_one]
    rw [hsum_eq]
    refine integral_mono (integrable_finsetSum _ fun j _ ↦ hi j) hint fun ω ↦ ?_
    have hpt : ∑ j ∈ Finset.Icc 1 n, {ω' | j ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ)) ω =
        (((Finset.Icc 1 n).filter (· ≤ X ω)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator]
    rw [hpt]
    exact Nat.cast_le.mpr ((Finset.card_le_card fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      exact Finset.mem_Icc.mpr ⟨hj.1.1, hj.2⟩).trans_eq (by rw [Nat.card_Icc]; omega))
  obtain ⟨n, hn⟩ := (htop.eventually_gt_atTop (∫ ω, (X ω : ℝ) ∂P)).exists
  exact hn.not_ge (hle n)

private noncomputable def stepSlowTail (m : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x < 1 then 1 else m ⌊x⌋₊

private lemma tailSum_mono_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω) :
    let m : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}
    Monotone m ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ m n := by
  refine ⟨fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun _ _ _ ↦ measureReal_nonneg, fun n hn ↦ ?_⟩
  have hae : {ω | 1 ≤ X ω} =ᵐ[P] Set.univ := hpos.mono fun _ h ↦ by simp [h]
  exact (measureReal_congr hae ▸ probReal_univ).symm.trans_le <| Finset.single_le_sum
    (f := fun j ↦ P.real {ω | j ≤ X ω}) (fun _ _ ↦ measureReal_nonneg)
    (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)

private lemma stepSlowTail_pos {m : ℕ → ℝ} (hm1 : ∀ n, 1 ≤ n → 1 ≤ m n) (x : ℝ) :
    0 < stepSlowTail m x := by
  dsimp only [stepSlowTail]; split_ifs with hx
  · exact zero_lt_one
  · exact zero_lt_one.trans_le (hm1 _ (Nat.le_floor (by simpa using not_lt.mp hx)))

private lemma monotone_stepSlowTail {m : ℕ → ℝ} (hmono : Monotone m)
    (hm1 : ∀ n, 1 ≤ n → 1 ≤ m n) : Monotone (stepSlowTail m) := fun x y hxy ↦ by
  dsimp only [stepSlowTail]; split_ifs with hx hy hy
  · exact le_rfl
  · exact hm1 _ (Nat.le_floor (by simpa using not_lt.mp hy))
  · linarith
  · exact hmono (Nat.floor_mono hxy)

private lemma tendsto_aux_div_integral_tailLt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {L : ℝ → ℝ}
    (hL_meas : Measurable L) (hL : Asymptotics.IsSlowlyVarying L)
    (hL_lt : (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ L y / y)) :
    Tendsto (fun x : ℝ ↦ L x / ∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)}) atTop (𝓝 0) := by
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (X ω : ℝ)}
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop (1 : ℝ)).and
    (hL.eventually_pos.and ((tendsto_id_mul_tail_div hL hL_lt).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := Real.exp (8 / ε)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hε)
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt
  obtain ⟨U₂, hU₂⟩ := eventually_atTop.mp <| Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div hL_meas (a := R⁻¹) (b := 1) (inv_pos.mpr hR_pos))
    (1 / 2) (by norm_num)
  refine ⟨max U₂ (R * U₁), fun x hx ↦ ?_⟩
  have hU₁_pos : 0 < U₁ := zero_lt_one.trans_le (hU₁ U₁ le_rfl).1
  have hRx_ge : U₁ ≤ R⁻¹ * x := by
    rw [inv_mul_eq_div, le_div_iff₀ hR_pos, mul_comm]; exact (le_max_right _ _).trans hx
  have hx_pos : 0 < x :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hR_pos)).mp (hU₁_pos.trans_le hRx_ge)
  have hRx_le : R⁻¹ * x ≤ x := mul_le_of_le_one_left hx_pos.le (inv_le_one_of_one_le₀ hR_gt.le)
  have hLx_pos : 0 < L x := (hU₁ x (hRx_ge.trans hRx_le)).2.1
  have h_inv_int : IntervalIntegrable (fun y : ℝ ↦ (1 / 4 : ℝ) * L x * y⁻¹) volume (R⁻¹ * x) x :=
    (continuousOn_inv₀.mono fun _ hy ↦ (hU₁_pos.trans_le
      (hRx_ge.trans (uIcc_of_le hRx_le ▸ hy).1)).ne').intervalIntegrable.const_mul _
  have h_low_on : ∫ y in (R⁻¹ * x)..x, (1 / 4 : ℝ) * L x * y⁻¹ ≤ ∫ y in (R⁻¹ * x)..x, G y := by
    refine intervalIntegral.integral_mono_on hRx_le h_inv_int
      ((antitone_tailLt P X).intervalIntegrable (μ := volume)) fun y hy ↦ ?_
    have hy_U₁ := hRx_ge.trans hy.1; have hy_pos := hU₁_pos.trans_le hy_U₁
    have h_u := hU₂ x ((le_max_left _ _).trans hx) (y / x)
      ⟨(le_div_iff₀ hx_pos).mpr hy.1, (div_le_one hx_pos).mpr hy.2⟩
    rw [div_mul_cancel₀ _ hx_pos.ne', Real.dist_eq] at h_u
    have hLy_ge : (1 / 2) * L x ≤ L y := (le_div_iff₀ hLx_pos).mp (by linarith [(abs_lt.mp h_u).2])
    have hyGy : (1 / 2) * L y ≤ y * G y :=
      ((lt_div_iff₀ (hU₁ y hy_U₁).2.1).mp (hU₁ y hy_U₁).2.2).le
    exact ((mul_le_mul_of_nonneg_right (by linarith : (1 / 4 : ℝ) * L x ≤ (1 / 2) * L y)
      (inv_nonneg.mpr hy_pos.le)).trans_eq (div_eq_mul_inv _ _).symm).trans
      ((div_le_iff₀ hy_pos).mpr (by linarith))
  have h_eval : ∫ y in (R⁻¹ * x)..x, (1 / 4 : ℝ) * L x * y⁻¹ = 2 * L x / ε := by
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (mul_pos (inv_pos.mpr hR_pos) hx_pos) hx_pos,
      show x / (R⁻¹ * x) = R by field_simp [hx_pos.ne', hR_pos.ne'], Real.log_exp]; ring
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    ((antitone_tailLt P X).intervalIntegrable (μ := volume) (a := 0) (b := R⁻¹ * x))
    ((antitone_tailLt P X).intervalIntegrable (μ := volume) (a := R⁻¹ * x) (b := x))
  have h_nn : 0 ≤ ∫ y in (0 : ℝ)..(R⁻¹ * x), G y :=
    intervalIntegral.integral_nonneg (mul_nonneg (inv_nonneg.mpr hR_pos.le) hx_pos.le)
      fun _ _ ↦ measureReal_nonneg
  have h_int_low : 2 * L x / ε ≤ ∫ y in (0 : ℝ)..x, G y := by linarith
  have h_int_pos := lt_of_lt_of_le (div_pos (mul_pos two_pos hLx_pos) hε) h_int_low
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hLx_pos.le h_int_pos.le)]
  exact ((div_le_div_of_nonneg_left hLx_pos.le (div_pos (mul_pos two_pos hLx_pos) hε)
    h_int_low).trans_eq (by field_simp [hLx_pos.ne', hε.ne'])).trans_lt (half_lt_self hε)

private lemma stepSlowTail_isSlowlyVarying_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω) {L₀ : ℝ → ℝ} (hL₀_meas : Measurable L₀)
    (hL₀ : Asymptotics.IsSlowlyVarying L₀)
    (hL₀_nat : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ L₀ (n : ℝ) / (n : ℝ)))
    (hL₀_lt : (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ L₀ y / y)) :
    let m : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}
    Asymptotics.IsSlowlyVarying (stepSlowTail m) := by
  intro m; let L : ℝ → ℝ := stepSlowTail m
  obtain ⟨hm_mono, hm1⟩ := tailSum_mono_one_le hpos
  have hL₀_div_L : Tendsto (fun x : ℝ ↦ L₀ x / L x) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ ↦
        2 * (L₀ x / ∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)})) atTop (𝓝 0) := by
      simpa using (tendsto_aux_div_integral_tailLt_zero hL₀_meas hL₀ hL₀_lt).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (hL₀.eventually_pos.mono fun x hLx ↦ div_nonneg hLx.le (stepSlowTail_pos hm1 x).le) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hL₀.eventually_pos] with x hx hLx
    have hL_fl : L x = m ⌊x⌋₊ := by simp [L, stepSlowTail, not_lt.mpr hx]
    have h1 : 1 ≤ L x := hL_fl ▸ hm1 _ (Nat.le_floor (by simpa using hx))
    have h_eq := integral_tailLt_eq_floor_add P X (zero_le_one.trans hx)
    have hprob_le1 : P.real {ω | ⌊x⌋₊ < X ω} ≤ 1 := measureReal_le_one P _
    have h_m_pos : 0 < ∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)} := by
      rw [h_eq, show (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, P.real {ω | j ≤ X ω}) = L x from hL_fl.symm]
      linarith [mul_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans hx)))
        (measureReal_nonneg : 0 ≤ P.real {ω | ⌊x⌋₊ < X ω})]
    have h_le2 : ∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)} ≤ 2 * L x := by
      rw [h_eq, show (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, P.real {ω | j ≤ X ω}) = L x from hL_fl.symm]
      nlinarith [Nat.lt_floor_add_one x, sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans hx)),
        (measureReal_nonneg : 0 ≤ P.real {ω | ⌊x⌋₊ < X ω})]
    exact (div_le_div_of_nonneg_left hLx.le (half_pos h_m_pos) (by linarith)).trans_eq (by ring)
  have hL_gt : ∀ c : ℝ, 1 < c → Tendsto (fun x : ℝ ↦ L (c * x) / L x) atTop (𝓝 1) := by
    intro c hc
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp <| Metric.tendstoUniformlyOn_iff.mp
      (hL₀.tendstoUniformlyOn_div hL₀_meas (a := 1) (b := c) zero_lt_one) (1 : ℝ) zero_lt_one
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <| (equiv_div_one hL₀_nat (by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hL₀.eventually_ne_zero,
        eventually_gt_atTop 0] with n hn h0
      exact div_ne_zero hn (Nat.cast_pos.mpr h0).ne')).eventually
        (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have h_diff_le : ∀ᶠ x : ℝ in atTop,
        0 ≤ L (c * x) / L x - 1 ∧ L (c * x) / L x - 1 ≤ 4 * c * (L₀ x / L x) := by
      filter_upwards [eventually_ge_atTop (max (max U₁ 1) (N₁ : ℝ)), hL₀.eventually_pos]
        with x hx hLx0
      have hxU₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
      have hx1 := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
      have hx_pos : 0 < x := zero_lt_one.trans_le hx1
      have hLx_pos : 0 < L x := stepSlowTail_pos hm1 x
      have h_sub_ge : 0 ≤ L (c * x) / L x - 1 := sub_nonneg.mpr ((one_le_div hLx_pos).mpr
        (monotone_stepSlowTail hm_mono hm1 (le_mul_of_one_le_left hx_pos.le hc.le)))
      have h_diff : L (c * x) - L x =
          ∑ j ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊c * x⌋₊, P.real {ω | j ≤ X ω} := by
        simp only [L, stepSlowTail, not_lt.mpr (one_le_mul_of_one_le_of_one_le hc.le hx1),
          not_lt.mpr hx1, ↓reduceIte, m]
        have hfl_le : ⌊x⌋₊ ≤ ⌊c * x⌋₊ := Nat.floor_mono (le_mul_of_one_le_left hx_pos.le hc.le)
        have h_union : Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Icc (⌊x⌋₊ + 1) ⌊c * x⌋₊ =
            Finset.Icc 1 ⌊c * x⌋₊ := by ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [← h_union, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega), add_sub_cancel_left]
      have h_term : ∀ j ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊c * x⌋₊,
          P.real {ω | j ≤ X ω} ≤ 4 * L₀ x / x := fun j hj ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
        have hj_gt_x : x < (j : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hj_lo)
        have hj_le_cx : (j : ℝ) ≤ c * x :=
          (Nat.cast_le.mpr hj_hi).trans (Nat.floor_le (by positivity))
        have h_un := hU₁ x hxU₁ ((j : ℝ) / x)
          ⟨(one_le_div hx_pos).mpr hj_gt_x.le, (div_le_iff₀ hx_pos).mpr hj_le_cx⟩
        rw [div_mul_cancel₀ _ hx_pos.ne', Real.dist_eq] at h_un
        have hL₀j_pos : 0 < L₀ (j : ℝ) :=
          (div_pos_iff_of_pos_right hLx0).mp (by linarith [(abs_lt.mp h_un).2])
        have h_p_le : P.real {ω | j ≤ X ω} ≤ 2 * (L₀ (j : ℝ) / (j : ℝ)) :=
          ((div_lt_iff₀ (div_pos hL₀j_pos (hx_pos.trans hj_gt_x))).mp
            (hN₁ j (Nat.cast_le.mp (((le_max_right _ _).trans hx).trans hj_gt_x.le)))).le
        have hL₀j_le : L₀ (j : ℝ) ≤ 2 * L₀ x :=
          ((div_lt_iff₀ hLx0).mp (by linarith [(abs_lt.mp h_un).1])).le
        calc P.real {ω | j ≤ X ω} ≤ 2 * (L₀ (j : ℝ) / (j : ℝ)) := h_p_le
          _ ≤ 2 * (2 * L₀ x / x) := by gcongr
          _ = 4 * L₀ x / x := by ring
      have h_card : ((Finset.Icc (⌊x⌋₊ + 1) ⌊c * x⌋₊).card : ℝ) ≤ c * x := by
        rw [Nat.card_Icc]
        exact (Nat.cast_le.mpr (by omega : ⌊c * x⌋₊ + 1 - (⌊x⌋₊ + 1) ≤ ⌊c * x⌋₊)).trans
          (Nat.floor_le (by positivity))
      have h_sum_le : L (c * x) - L x ≤ 4 * c * L₀ x := by
        rw [h_diff]
        have h_bd : ∑ j ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊c * x⌋₊, P.real {ω | j ≤ X ω} ≤
            ((Finset.Icc (⌊x⌋₊ + 1) ⌊c * x⌋₊).card : ℝ) * (4 * L₀ x / x) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h_term
        exact (h_bd.trans (mul_le_mul_of_nonneg_right h_card (by positivity))).trans_eq
          (by field_simp [hx_pos.ne'])
      refine ⟨h_sub_ge, ?_⟩
      rw [div_sub_one hLx_pos.ne']
      exact (div_le_div_of_nonneg_right h_sum_le hLx_pos.le).trans_eq (by ring)
    have h4c : Tendsto (fun x : ℝ ↦ 4 * c * (L₀ x / L x)) atTop (𝓝 0) := by
      simpa using hL₀_div_L.const_mul (4 * c)
    have h_sub_zero : Tendsto (fun x : ℝ ↦ L (c * x) / L x - 1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4c
        (h_diff_le.mono fun _ h ↦ h.1) (h_diff_le.mono fun _ h ↦ h.2)
    simpa using h_sub_zero.add_const 1
  refine ⟨Eventually.of_forall (stepSlowTail_pos hm1), fun c hc ↦ ?_⟩
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · have h_comp := ((hL_gt c⁻¹ ((one_lt_inv₀ hc).mpr hc1)).comp
      (tendsto_id.const_mul_atTop hc)).inv₀ one_ne_zero
    rw [inv_one] at h_comp
    exact h_comp.congr' (Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
        inv_div])
  · simpa only [one_mul] using tendsto_const_nhds.congr'
      (Eventually.of_forall fun x ↦ (div_self (stepSlowTail_pos hm1 x).ne').symm)
  · exact hL_gt c hc1

private lemma integral_tailLt_isEquivalent_stepSlowTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω) {L₀ : ℝ → ℝ} (hL₀_meas : Measurable L₀)
    (hL₀ : Asymptotics.IsSlowlyVarying L₀)
    (hL₀_lt : (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ L₀ y / y)) :
    let m : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}
    (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)}) ~[atTop] stepSlowTail m := by
  intro m; let L : ℝ → ℝ := stepSlowTail m
  obtain ⟨_, hm1⟩ := tailSum_mono_one_le hpos
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun x ↦ (stepSlowTail_pos hm1 x).ne')]
  have h_tail_zero : Tendsto (fun x : ℝ ↦ P.real {ω | ⌊x⌋₊ < X ω}) atTop (𝓝 0) := by
    have h_L₀_zero : Tendsto (fun y : ℝ ↦ L₀ y / y) atTop (𝓝 0) := by
      simpa [Real.rpow_neg_one, mul_comm, div_eq_mul_inv] using
        hL₀.tendsto_rpow_neg_mul_nhds_zero hL₀_meas zero_lt_one
    have h_one := equiv_div_one hL₀_lt (hL₀.eventually_ne_zero.mp
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hyp hy0 ↦ div_ne_zero hy0 hyp.ne'))
    have h_G_zero : Tendsto (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) atTop (𝓝 0) := by
      simpa using (h_one.mul h_L₀_zero).congr' (hL₀.eventually_ne_zero.mp
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hyp hy0 ↦
          div_mul_cancel₀ _ (div_ne_zero hy0 hyp.ne')))
    exact ((h_G_zero.comp tendsto_natCast_atTop_atTop).comp tendsto_nat_floor_atTop).congr
      fun _ ↦ by simp only [Function.comp_apply, Nat.cast_lt]
  have h_bound : ∀ x : ℝ, 1 ≤ x →
      0 ≤ (∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)}) / L x - 1 ∧
      (∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)}) / L x - 1 ≤ P.real {ω | ⌊x⌋₊ < X ω} := by
    intro x hx
    rw [integral_tailLt_eq_floor_add P X (zero_le_one.trans hx)]
    have hLx : L x = m ⌊x⌋₊ := by simp [L, stepSlowTail, not_lt.mpr hx]
    have h1 : 1 ≤ L x := hLx ▸ hm1 _ (Nat.le_floor (by simpa using hx))
    have h_nn : 0 ≤ (x - (⌊x⌋₊ : ℝ)) * P.real {ω | ⌊x⌋₊ < X ω} :=
      mul_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans hx))) measureReal_nonneg
    have hx_sub : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
    rw [show (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, P.real {ω | j ≤ X ω}) = L x from hLx.symm,
      div_sub_one (zero_lt_one.trans_le h1).ne', add_sub_cancel_left]
    exact ⟨div_nonneg h_nn (zero_lt_one.trans_le h1).le, (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left measureReal_nonneg hx_sub) (zero_lt_one.trans_le h1).le).trans
      (div_le_self measureReal_nonneg h1)⟩
  have h_diff_zero : Tendsto (fun x : ℝ ↦
      (∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)}) / L x - 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tail_zero
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ (h_bound x hx).1)
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ (h_bound x hx).2)
  simpa [Pi.div_def] using h_diff_zero.add_const 1

/-- **Mean slow-variation bridge from a Cauchy-domain tail**: if `P(X ≥ n) ~ ℓ(n) / n` for a (not
necessarily measurable) slowly varying function `ℓ` and `1 ≤ X` almost surely, then there exists a
Borel-measurable slowly varying function `L : ℝ → ℝ` satisfying both
`∑_{j=1}^n P(X ≥ j) ~ L(n)` and `∫_0^x P(X > y) dy ~ L(x)` (whether `E[X] = ∞` or `E[X] < ∞`). -/
theorem exists_isSlowlyVarying_sum_tail_of_cauchyTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hpos : ∀ᵐ ω ∂P, 1 ≤ X ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ))) :
    ∃ L : ℝ → ℝ, Measurable L ∧ Asymptotics.IsSlowlyVarying L ∧
      ((fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}) ~[atTop]
        (fun n : ℕ ↦ L (n : ℝ))) ∧
      ((fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, P.real {ω | y < (X ω : ℝ)}) ~[atTop] L) := by
  let m : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ X ω}
  obtain ⟨hm_mono, hm1⟩ := tailSum_mono_one_le hpos
  obtain ⟨L₀, hL₀_meas, hL₀, hL₀_nat, hL₀_lt, _⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  refine ⟨stepSlowTail m, (monotone_stepSlowTail hm_mono hm1).measurable,
    stepSlowTail_isSlowlyVarying_aux hpos hL₀_meas hL₀ hL₀_nat hL₀_lt,
    Asymptotics.IsEquivalent.refl.congr_right ((eventually_ge_atTop 1).mono fun n hn ↦ by
      simp [stepSlowTail, not_lt.mpr (Nat.one_le_cast.mpr hn), m]),
    integral_tailLt_isEquivalent_stepSlowTail hpos hL₀_meas hL₀ hL₀_lt⟩

end MeanSlowVariation

/-! ### 2. Scale Divergence, Asymptotic Inversion, and Slow-Variation Ratio of `c` -/

section ScaleRelations

private lemma cauchyScale_pos_of_drift_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {c : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (hφ : 0 < cauchyDrift P X c u) : 0 < c u := by
  by_contra hc_le; push Not at hc_le
  have hint : ∫ y in (0 : ℝ)..(c u), P.real {ω | y < (X ω : ℝ)} ≤ 0 := by
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hc_le fun _ _ ↦ measureReal_nonneg
  rw [cauchyDrift_apply] at hφ; linarith [mul_nonpos_of_nonneg_of_nonpos hu.le hint]

private lemma cauchyDrift_le_mul_cauchyScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {c : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (hcu : 0 < c u) : cauchyDrift P X c u ≤ u * c u := by
  rw [cauchyDrift_apply]
  refine mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on hcu.le
    ((antitone_tailLt P X).intervalIntegrable (μ := volume)) intervalIntegrable_const
    fun _ _ ↦ measureReal_le_one P _).trans_eq (by simp)) hu.le

/-- **Scale composition divergence**: if `b > 0` eventually, `x P(ξ₀ ≥ c(x)) → 1`, and
`cauchyDrift P (ξ 0) c (b x) ~ x`, then `c(b(x)) → +∞` as `x → +∞`. -/
theorem tendsto_cauchyScale_comp_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id) :
    Tendsto (fun x : ℝ ↦ c (b x)) atTop atTop := by
  have hc_top := tendsto_cauchyScale_atTop hℓ htail hc_lim
  rw [tendsto_atTop]; intro K
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hc_top.eventually_gt_atTop (max K 0))
  filter_upwards [hb_pos, ((Asymptotics.IsEquivalent.tendsto_atTop hb_phi.symm)
    tendsto_id).eventually_gt_atTop (max (max T₁ 0 * max K 0) 0)] with x hbx hφx
  by_contra hc_le; push Not at hc_le
  have hc_pos := cauchyScale_pos_of_drift_pos hbx (lt_of_le_of_lt (le_max_right _ _) hφx)
  have hbx_lt : b x < T₁ := by
    by_contra hT; push Not at hT; linarith [hT₁ (b x) hT, le_max_left K 0]
  have hbd := (cauchyDrift_le_mul_cauchyScale (P := P) (X := ξ 0) hbx hc_pos).trans <|
    mul_le_mul (hbx_lt.le.trans (le_max_left T₁ 0)) (hc_le.le.trans (le_max_left K 0))
      hc_pos.le (le_max_right T₁ 0)
  linarith [le_max_left (max T₁ 0 * max K 0) 0]

/-- **Divergence of the centering sequence `b`**: if `b > 0` eventually, `c` is bounded above on
every interval `[0, M]`, and `cauchyDrift P X c (b x) ~ x`, then `b x → +∞` as `x → +∞`. -/
theorem tendsto_b_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℕ} {b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_bdd : ∀ M : ℝ, BddAbove (c '' Icc 0 M))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P X c (b x)) ~[atTop] id) :
    Tendsto b atTop atTop := by
  rw [tendsto_atTop]; intro M
  obtain ⟨C, hC⟩ := hc_bdd (max M 0)
  filter_upwards [hb_pos, ((Asymptotics.IsEquivalent.tendsto_atTop hb_phi.symm)
    tendsto_id).eventually_gt_atTop (max (max M 0 * max C 0) 0)] with x hbx hφx
  by_contra hle; push Not at hle
  have hc_pos := cauchyScale_pos_of_drift_pos hbx (lt_of_le_of_lt (le_max_right _ _) hφx)
  have hcx_le : c (b x) ≤ max C 0 :=
    (hC (Set.mem_image_of_mem c ⟨hbx.le, hle.le.trans (le_max_left M 0)⟩)).trans (le_max_left C 0)
  have hbd := (cauchyDrift_le_mul_cauchyScale (P := P) (X := X) hbx hc_pos).trans <|
    mul_le_mul (hle.le.trans (le_max_left M 0)) hcx_le hc_pos.le (le_max_right M 0)
  linarith [le_max_left (max M 0 * max C 0) 0]

private lemma tendsto_b_nat_atTop_of_center {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {b c : ℝ → ℝ}
    (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P X c (b x)) ~[atTop] id)
    (hcenter : Tendsto (fun n : ℕ ↦ ((n : ℝ) - cauchyDrift P X c (b (n : ℝ)) +
      Real.eulerMascheroniConstant * c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ b (n : ℝ)) atTop atTop := by
  let φ : ℝ → ℝ := cauchyDrift P X c
  have hφ_nat := hb_phi.comp_tendsto tendsto_natCast_atTop_atTop
  have hφ_pos := hφ_nat.eventually_pos (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0)
  have hbn_pos := tendsto_natCast_atTop_atTop.eventually hb_pos
  have hcb_pos := hbn_pos.mp (hφ_pos.mono fun _ hφ hbn ↦ cauchyScale_pos_of_drift_pos hbn hφ)
  have hn_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / φ (b (n : ℝ)) - 1) atTop (𝓝 0) := by
    have h1 := (equiv_div_one hφ_nat.symm (hφ_pos.mono fun _ h ↦ h.ne')).sub_const 1
    rw [sub_self] at h1; exact h1
  have hden_lim := hcenter.sub_const Real.eulerMascheroniConstant
  have hγ_ne : 0 - Real.eulerMascheroniConstant ≠ 0 := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have h_c_div_φ : Tendsto (fun n : ℕ ↦ c (b (n : ℝ)) / φ (b (n : ℝ))) atTop (𝓝 0) := by
    have hq := hn_div.div hden_lim hγ_ne; rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [hφ_pos, hcb_pos, hden_lim.eventually_ne hγ_ne] with n hφ hcb hden
    have heq : ((n : ℝ) - φ (b (n : ℝ)) + Real.eulerMascheroniConstant * c (b (n : ℝ))) /
        c (b (n : ℝ)) - Real.eulerMascheroniConstant =
        ((n : ℝ) - φ (b (n : ℝ))) / c (b (n : ℝ)) := by field_simp [hcb.ne']; ring
    have hnum_ne : (n : ℝ) - φ (b (n : ℝ)) ≠ 0 := fun h0 ↦
      hden (by dsimp only [φ] at heq ⊢; rw [heq, h0, zero_div])
    dsimp only [Function.comp_apply, Pi.div_apply, φ] at hφ hcb heq hnum_ne ⊢
    rw [heq]; field_simp [hφ.ne', hcb.ne', hnum_ne]
  have h_inv_b : Tendsto (fun n : ℕ ↦ (b (n : ℝ))⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_c_div_φ
      (hbn_pos.mono fun _ h ↦ (inv_pos.mpr h).le) ?_
    filter_upwards [hbn_pos, hφ_pos, hcb_pos] with n hbn hφ hcb
    dsimp only [Function.comp_apply] at hφ
    rw [← one_div, div_le_div_iff₀ hbn hφ, one_mul]
    simpa [φ, mul_comm] using cauchyDrift_le_mul_cauchyScale (P := P) (X := X) hbn hcb
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h_inv_b, hbn_pos.mono fun _ h ↦ inv_pos.mpr h⟩)).congr fun _ ↦ inv_inv _

/-- **Truncated-mean product normalization**: under the first-order scale relations,
`a(x) * (∫_0^{c(b(x))} P(ξ₀ > y) dy) / c(b(x)) → 1` as `x → +∞`. -/
theorem tendsto_a_mul_tailLt_div_cauchyScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x))) :
    Tendsto (fun x : ℝ ↦
      a x * (∫ y in (0 : ℝ)..(c (b x)), P.real {ω | y < (ξ 0 ω : ℝ)}) / c (b x))
      atTop (𝓝 1) := by
  have hcb_top := tendsto_cauchyScale_comp_atTop hℓ htail hb_pos hc_lim hb_phi
  have ha_rat := equiv_div_one ha_equiv (by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hb_pos, hcb_top.eventually_gt_atTop 0]
      with x hx hbx hcb
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hx.ne') hbx.ne') hcb.ne')
  have hφ_rat := equiv_div_one hb_phi ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')
  have hprod : Tendsto (fun x : ℝ ↦ (a x / (x⁻¹ * b x * c (b x))) *
      (cauchyDrift P (ξ 0) c (b x) / x)) atTop (𝓝 1) := by simpa using ha_rat.mul hφ_rat
  refine hprod.congr' (eventually_gt_atTop (0 : ℝ) |>.mp (hb_pos.mp
    (hcb_top.eventually_gt_atTop 0 |>.mono fun x hcb hbx hx ↦ ?_)))
  rw [cauchyDrift_apply]; field_simp [hx.ne', hbx.ne', hcb.ne']

/-- **Divergence of the norming sequence `a`**: if `a(x) ~ x⁻¹ b(x) c(b(x))` under the Cauchy-domain
and first-order drift assumptions, then `a x → +∞` as `x → +∞` (without local boundedness of
`c`). -/
theorem tendsto_a_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℕ} (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x))) :
    Tendsto a atTop atTop := by
  obtain ⟨L_m, hL_m_meas, hL_m, _, h_int_eq⟩ :=
    exists_isSlowlyVarying_sum_tail_of_cauchyTail hpos hℓ htail
  have hcb_top := tendsto_cauchyScale_comp_atTop hℓ htail hb_pos hc_lim hb_phi
  have h_u_div_L : Tendsto (fun u : ℝ ↦ u / L_m u) atTop atTop :=
    (hL_m.inv.tendsto_rpow_mul_atTop hL_m_meas.inv zero_lt_one).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
        dsimp only; rw [Real.rpow_one, div_eq_mul_inv])
  have h_int_pos := h_int_eq.eventually_pos hL_m.eventually_pos
  have h_u_div_m : Tendsto (fun u : ℝ ↦
      u / ∫ y in (0 : ℝ)..u, P.real {ω | y < (ξ 0 ω : ℝ)}) atTop atTop := by
    refine (Tendsto.atTop_mul_pos one_pos h_u_div_L
      (equiv_div_one h_int_eq.symm (h_int_pos.mono fun _ h ↦ h.ne'))).congr' ?_
    filter_upwards [hL_m.eventually_ne_zero] with _ hLu; field_simp [hLu]
  have h_am := tendsto_a_mul_tailLt_div_cauchyScale hℓ htail hb_pos hc_lim hb_phi ha_equiv
  refine (Tendsto.pos_mul_atTop one_pos h_am (h_u_div_m.comp hcb_top)).congr' ?_
  filter_upwards [hcb_top.eventually_gt_atTop 0, hcb_top.eventually h_int_pos] with x hcb hm
  dsimp only [Function.comp_apply]; field_simp [hcb.ne', hm.ne']

private lemma tendsto_a_div_b_zero_along {ι : Type*} {l : Filter ι}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℕ} {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} {f : ι → ℝ} (hf_top : Tendsto f l atTop)
    (hbf_top : Tendsto (fun i : ι ↦ b (f i)) l atTop)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x))) :
    Tendsto (fun i : ι ↦ a (f i) / b (f i)) l (𝓝 0) := by
  have hc_top := tendsto_cauchyScale_atTop hℓ htail hc_lim
  have h_a_rat := equiv_div_one (ha_equiv.comp_tendsto hf_top) (by
    filter_upwards [hf_top.eventually_gt_atTop 0, hbf_top.eventually_gt_atTop 0,
      hbf_top.eventually (hc_top.eventually_gt_atTop 0)] with i hi hbi hcb
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hi.ne') hbi.ne') hcb.ne')
  have h_φ_rat := equiv_div_one (hb_phi.comp_tendsto hf_top)
    (hf_top.eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')
  have h_prod := (h_a_rat.mul h_φ_rat).mul ((tendsto_cauchyScale_div_phi hℓ htail hc_lim).comp
    hbf_top)
  rw [one_mul, mul_zero] at h_prod
  refine h_prod.congr' (hf_top.eventually_gt_atTop 0 |>.mp (hbf_top.eventually_gt_atTop 0 |>.mp
    (hbf_top.eventually (hc_top.eventually_gt_atTop 0) |>.mp
      (h_φ_rat.eventually_ne one_ne_zero |>.mono fun i hφne hcb hbi hi ↦ ?_))))
  have hφ_ne := left_ne_zero_of_mul hφne
  dsimp only [Function.comp_apply, Pi.div_apply, id_eq] at hφ_ne ⊢
  have hm_ne : ∫ y in (0 : ℝ)..(c (b (f i))), P.real {ω | y < (ξ 0 ω : ℝ)} ≠ 0 := fun h0 ↦
    hφ_ne (by rw [cauchyDrift_apply, h0, mul_zero])
  rw [cauchyDrift_apply]; field_simp [hi.ne', hbi.ne', hcb.ne', hm_ne]

/-- **Scale-ratio vanishing**: whenever `b x → +∞`, `a(x) / b(x) → 0` as `x → +∞`. -/
theorem tendsto_a_div_b_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_top : Tendsto b atTop atTop)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x))) :
    Tendsto (fun x : ℝ ↦ a x / b x) atTop (𝓝 0) :=
  tendsto_a_div_b_zero_along hℓ htail tendsto_id hb_top hc_lim hb_phi ha_equiv

private lemma tendsto_cauchyScale_div_slow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {L c : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hL_le : (fun y : ℝ ↦ P.real {ω | y ≤ (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ L y / y))
    (hc_top : Tendsto c atTop atTop)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun y : ℝ ↦ (c y / L (c y)) / y) atTop (𝓝 1) := by
  have hq := ((tendsto_id_mul_tail_div hL hL_le).comp hc_top).div hc_lim one_ne_zero
  rw [div_one] at hq
  refine hq.congr' (eventually_gt_atTop (0 : ℝ) |>.mp (hc_top.eventually_gt_atTop 0 |>.mp
    (hc_top.eventually hL.eventually_ne_zero |>.mp (hc_lim.eventually_ne one_ne_zero |>.mono
      fun y hyG hLc hcy hy ↦ ?_))))
  have hGne := right_ne_zero_of_mul hyG
  dsimp only [Function.comp_apply, Pi.div_apply] at hGne ⊢
  field_simp [hy.ne', hcy.ne', hLc, hGne]

private lemma potter_div_slow_ge_of_le {L : ℝ → ℝ} {T A x y : ℝ}
    (hT : 0 < T) (hA : 0 < A) (hL_pos : ∀ z ≥ T, 0 < L z)
    (hpot : ∀ u ≥ T, ∀ v ≥ T,
      L v / L u ≤ A * max ((v / u) ^ (1 / 2 : ℝ)) ((v / u) ^ (-(1 / 2 : ℝ))))
    (hx : T ≤ x) (hy : T ≤ y) (hyx : y ≤ x) :
    A⁻¹ * (x / y) ^ (1 / 2 : ℝ) ≤ (x / L x) / (y / L y) := by
  have hx_pos := hT.trans_le hx; have hy_pos := hT.trans_le hy
  have hLx := hL_pos _ hx; have hLy := hL_pos _ hy
  have hpot_u := hpot y hy x hx
  rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hy_pos).mpr hyx) (by norm_num)] at hpot_u
  have hL_low : A⁻¹ * (x / y) ^ (-(1 / 2 : ℝ)) ≤ L y / L x := by
    have h1 : L x ≤ A * (x / y) ^ (1 / 2 : ℝ) * L y := (div_le_iff₀ hLy).mp hpot_u
    rw [Real.rpow_neg (div_nonneg hx_pos.le hy_pos.le), ← mul_inv, mul_comm A, ← one_div,
      div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (div_pos hx_pos hy_pos) _) hA) hLx, one_mul]
    linarith
  have hpow : (x / y) ^ (1 / 2 : ℝ) = (x / y) * (x / y) ^ (-(1 / 2 : ℝ)) := by
    conv_rhs => lhs; rw [← Real.rpow_one (x / y)]
    rw [← Real.rpow_add (div_pos hx_pos hy_pos)]; norm_num
  calc A⁻¹ * (x / y) ^ (1 / 2 : ℝ)
      = (x / y) * (A⁻¹ * (x / y) ^ (-(1 / 2 : ℝ))) := by rw [hpow]; ring
    _ ≤ (x / y) * (L y / L x) := mul_le_mul_of_nonneg_left hL_low (div_nonneg hx_pos.le hy_pos.le)
    _ = (x / L x) / (y / L y) := by field_simp [hy_pos.ne', hLx.ne', hLy.ne']

/-- **Ratio invariance of the Cauchy scale `c`**: if `u, v : ι → ℝ` satisfy `u → +∞` and `u ~ v`
along a filter `l`, then `c(u i) / c(v i) → 1` along `l`. -/
theorem tendsto_c_ratio_of_equiv {ι : Type*} {l : Filter ι} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1))
    {u v : ι → ℝ} (hu_top : Tendsto u l atTop) (huv : u ~[l] v) :
    Tendsto (fun i : ι ↦ c (u i) / c (v i)) l (𝓝 1) := by
  obtain ⟨L, hL_meas, hL, hL_nat, _, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  have hc_top := tendsto_cauchyScale_atTop hL (ξ := fun _ ↦ X) hL_nat hc_lim
  have hv_top := (Asymptotics.IsEquivalent.tendsto_atTop huv) hu_top
  have h_cL_div_y := tendsto_cauchyScale_div_slow hL hL_le hc_top hc_lim
  have h_ratio : Tendsto (fun i : ι ↦ (c (u i) / L (c (u i))) / (c (v i) / L (c (v i))))
      l (𝓝 1) := by
    have hprod := ((h_cL_div_y.comp hu_top).mul (equiv_div_one huv
      (hv_top.eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne'))).div
      (h_cL_div_y.comp hv_top) one_ne_zero
    rw [one_mul, div_one] at hprod
    refine hprod.congr' (hu_top.eventually_gt_atTop 0 |>.mp (hv_top.eventually_gt_atTop 0 |>.mp
      ((hc_top.comp hu_top).eventually hL.eventually_ne_zero |>.mp
        ((hc_top.comp hv_top).eventually hL.eventually_ne_zero |>.mono
          fun i hLv hLu hvi hui ↦ ?_))))
    dsimp only [Function.comp_apply, Pi.div_apply]; field_simp [hui.ne', hvi.ne', hLu, hLv]
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ε' : ℝ := δ / (1 - δ)
  have hε'_pos : 0 < ε' := div_pos hδ_pos (sub_pos.mpr hδ_lt1)
  let A : ℝ := (1 + ε') ^ (1 / 4 : ℝ)
  have hA_gt1 : 1 < A := Real.one_lt_rpow (by linarith) (by norm_num)
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt1
  have hA_sq : A ^ 2 = (1 + ε') ^ (1 / 2 : ℝ) := by
    dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  obtain ⟨T, hT_pos, hL_pos, hpot⟩ :=
    hL.exists_potter_bound hL_meas hA_gt1 (by norm_num : (0 : ℝ) < 1 / 2)
  have h_key : ∀ {x y : ℝ}, T ≤ x → T ≤ y → (x / L x) / (y / L y) < A → x / y < 1 + ε' :=
    fun {x y} hx hy hxy ↦ by
      by_contra hr_ge; push Not at hr_ge
      have h_ge : A ≤ (x / L x) / (y / L y) := calc
        A = A⁻¹ * A ^ 2 := by field_simp [hA_pos.ne']
        _ = A⁻¹ * (1 + ε') ^ (1 / 2 : ℝ) := by rw [hA_sq]
        _ ≤ A⁻¹ * (x / y) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) hr_ge (by norm_num)) (inv_nonneg.mpr hA_pos.le)
        _ ≤ (x / L x) / (y / L y) := potter_div_slow_ge_of_le hT_pos hA_pos hL_pos hpot hx hy
            ((one_le_div (hT_pos.trans_le hy)).mp ((by linarith : (1 : ℝ) ≤ 1 + ε').trans hr_ge))
      linarith
  filter_upwards [(hc_top.comp hu_top).eventually_ge_atTop T,
    (hc_top.comp hv_top).eventually_ge_atTop T, h_ratio.eventually (gt_mem_nhds hA_gt1),
    h_ratio.eventually (lt_mem_nhds (inv_lt_one_of_one_lt₀ hA_gt1))] with i hui hvi hlt hgt
  have hcui_pos := hT_pos.trans_le hui; have hcvi_pos := hT_pos.trans_le hvi
  have h_upper := h_key hui hvi hlt
  have h_gt_inv : (c (v i) / L (c (v i))) / (c (u i) / L (c (u i))) < A := by
    have hq_pos := div_pos (div_pos hcui_pos (hL_pos _ hui)) (div_pos hcvi_pos (hL_pos _ hvi))
    rw [← inv_div (c (u i) / L (c (u i))) (c (v i) / L (c (v i)))]
    exact (inv_lt_comm₀ hA_pos hq_pos).mp hgt
  have h_inv_upper := h_key hvi hui h_gt_inv
  have hpos1m := sub_pos.mpr hδ_lt1
  have h1 : 1 + ε' = (1 - δ)⁻¹ := by dsimp only [ε']; field_simp [hpos1m.ne']; ring
  have h_lower : 1 - δ < c (u i) / c (v i) :=
    (inv_lt_inv₀ (div_pos hcui_pos hcvi_pos) hpos1m).mp (by rw [inv_div]; exact h1 ▸ h_inv_upper)
  have hε'_lt : ε' ≤ ε := calc
    ε' = δ / (1 - δ) := rfl
    _ ≤ δ / (1 / 2) := div_le_div_of_nonneg_left hδ_pos.le (by norm_num)
        (by linarith [min_le_right (ε / 2) (1 / 2)])
    _ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  dsimp only [Function.comp_apply] at h_upper; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (1 / 2)], by linarith⟩

/-- **Scaled tail-probability limit at `ρ * c(x)`**: for any `ρ > 0`,
`x * P.real {ω | ρ * c x ≤ X ω} → ρ⁻¹` as `x → +∞`. -/
theorem tendsto_mul_tailLe_const_mul_cauchyScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1))
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun x : ℝ ↦ x * P.real {ω | ρ * c x ≤ (X ω : ℝ)}) atTop (𝓝 ρ⁻¹) := by
  obtain ⟨L, _, hL, hL_nat, _, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  have hc_top := tendsto_cauchyScale_atTop hL (ξ := fun _ ↦ X) hL_nat hc_lim
  have hG_rat := tendsto_id_mul_tail_div hL hL_le
  have h_prod := (hc_lim.div (hG_rat.comp hc_top) one_ne_zero).mul
    (((hG_rat.comp (hc_top.const_mul_atTop hρ)).mul ((hL.tendsto_div hρ).comp hc_top)).const_mul
      ρ⁻¹)
  simp only [div_one, mul_one, one_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hc_top.eventually_gt_atTop 0,
    hc_top.eventually hL.eventually_ne_zero,
    (hc_top.const_mul_atTop hρ).eventually hL.eventually_ne_zero,
    hc_lim.eventually_ne one_ne_zero] with x hx hcx hLc hLρc hxG
  have hGne := right_ne_zero_of_mul hxG
  dsimp only [Function.comp_apply, Pi.div_apply]
  simp only [mul_comm ρ (c x)] at hLρc ⊢
  field_simp [hx.ne', hcx.ne', hρ.ne', hLc, hLρc, hGne]

private lemma tendsto_floor_add_div_atTop {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) (a : ℝ) :
    Tendsto (fun i ↦ ((⌊f i⌋₊ : ℝ) + a) / f i) l (𝓝 1) := by
  have h_lo : Tendsto (fun i ↦ 1 + (a - 1) * (f i)⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hf).const_mul (a - 1))
  have h_hi : Tendsto (fun i ↦ 1 + a * (f i)⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hf).const_mul a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi
    (hf.eventually_gt_atTop 0 |>.mono fun i hi ↦ ?_)
    (hf.eventually_gt_atTop 0 |>.mono fun i hi ↦ ?_)
  · have h1 : 1 + (a - 1) * (f i)⁻¹ = (f i + a - 1) / f i := by field_simp [hi.ne']; ring
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (f i)]) hi.le
  · have h1 : 1 + a * (f i)⁻¹ = (f i + a) / f i := by field_simp [hi.ne']
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith [Nat.floor_le hi.le]) hi.le

private lemma tendsto_floor_two_mul_div {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) :
    Tendsto (fun i ↦ (⌊2 * f i⌋₊ : ℝ) / f i) l (𝓝 2) := by
  have h1 :=
    (tendsto_floor_add_div_atTop (hf.const_mul_atTop (by norm_num : (0 : ℝ) < 2)) 0).const_mul 2
  rw [mul_one] at h1
  exact h1.congr' (hf.eventually_gt_atTop 0 |>.mono fun i hi ↦ by
    dsimp only [id_eq]; rw [add_zero]; field_simp [hi.ne'])

/-- **Doubling monotonicity of the Cauchy scale `c`**: under `P(X ≥ n) ~ ℓ(n) / n` and
`x P(X ≥ c(x)) → 1`, eventually `c x ≤ c (⌊2 * x⌋₊)` as `x → +∞`. -/
theorem eventually_cauchyScale_le_floor_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1)) :
    ∀ᶠ x : ℝ in atTop, c x ≤ c (⌊2 * x⌋₊ : ℝ) := by
  obtain ⟨L, hL_meas, hL, hL_nat, _, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  have hc_top := tendsto_cauchyScale_atTop hL (ξ := fun _ ↦ X) hL_nat hc_lim
  have h_cL := tendsto_cauchyScale_div_slow hL hL_le hc_top hc_lim
  let u : ℝ → ℝ := fun x ↦ (⌊2 * x⌋₊ : ℝ)
  have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono
    (fun x ↦ show 2 * x + -1 ≤ u x by dsimp [u]; linarith [Nat.lt_floor_add_one (2 * x)])
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
  have h_ratio : Tendsto (fun x : ℝ ↦ (c (u x) / L (c (u x))) / (c x / L (c x))) atTop (𝓝 2) := by
    have hprod := ((h_cL.comp hu_top).mul (tendsto_floor_two_mul_div tendsto_id)).div
      h_cL one_ne_zero
    rw [one_mul, div_one] at hprod
    refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mp (hu_top.eventually_gt_atTop 0 |>.mp
      ((hc_top.comp hu_top).eventually hL.eventually_ne_zero |>.mp
        (hc_top.eventually hL.eventually_ne_zero |>.mono fun x hLx hLux hux hx ↦ ?_))))
    dsimp only [u] at hux; dsimp only [Function.comp_apply, Pi.div_apply, id_eq, u]
    field_simp [hx.ne', hux.ne', hLx, hLux]
  obtain ⟨T, hT_pos, hL_pos, hpot⟩ :=
    hL.exists_potter_bound hL_meas (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hc_top.eventually_ge_atTop T, (hc_top.comp hu_top).eventually_ge_atTop T,
    h_ratio.eventually (lt_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2))] with x hcx hcux hgt
  dsimp only [Function.comp_apply] at hcux; by_contra hlt; push Not at hlt
  have hcx_pos := hT_pos.trans_le hcx; have hcux_pos := hT_pos.trans_le hcux
  have h_inv_ge : (3 / 2 : ℝ)⁻¹ ≤ (c x / L (c x)) / (c (u x) / L (c (u x))) := by
    refine le_trans ?_ (potter_div_slow_ge_of_le hT_pos (by norm_num) hL_pos hpot hcx hcux hlt.le)
    simpa using mul_le_mul_of_nonneg_left
      (Real.one_le_rpow ((one_le_div hcux_pos).mpr hlt.le) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ)⁻¹)
  have hq_pos : 0 < (c (u x) / L (c (u x))) / (c x / L (c x)) :=
    div_pos (div_pos hcux_pos (hL_pos _ hcux)) (div_pos hcx_pos (hL_pos _ hcx))
  rw [← inv_div (c (u x) / L (c (u x))) (c x / L (c x))] at h_inv_ge
  linarith [(inv_le_inv₀ (by norm_num : (0 : ℝ) < 3 / 2) hq_pos).mp h_inv_ge]

end ScaleRelations

/-! ### 3. First-Passage Distributional Limit for `walkExceedTime` -/

section ExceedanceLimit

/-- **First-passage limit theorem in the asymmetric Cauchy domain**: under i.i.d. positive integer
steps with `P(ξ₀ ≥ n) ~ ℓ(n) / n` and the second-order centering condition
`(n - φ(b(n)) + γ c(b(n))) / c(b(n)) → 0`, the normalized first exceedance time
`(walkExceedTime ξ n - b(n)) / a(n)` converges in distribution to the spectrally negative
1-stable law `spectrallyNegOneStableMeasure`. -/
theorem tendstoInDistribution_walkExceedTime_cauchyDomain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x)))
    (hcenter : Tendsto (fun n : ℕ ↦ ((n : ℝ) - cauchyDrift P (ξ 0) c (b (n : ℝ)) +
      Real.eulerMascheroniConstant * c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ ((walkExceedTime ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ))
      atTop id (fun _ ↦ P) spectrallyNegOneStableMeasure := by
  have hb_nat_top := tendsto_b_nat_atTop_of_center hb_pos hb_phi hcenter
  have ha_top := (tendsto_a_atTop hpos hℓ htail hb_pos hc_lim hb_phi ha_equiv).comp
    tendsto_natCast_atTop_atTop
  have ha_div_b := tendsto_a_div_b_zero_along hℓ htail tendsto_natCast_atTop_atTop hb_nat_top
    hc_lim hb_phi ha_equiv
  have hcb_top := (tendsto_cauchyScale_atTop hℓ htail hc_lim).comp hb_nat_top
  have h_half_tail :=
    tendsto_mul_tailLe_const_mul_cauchyScale hℓ htail hc_lim (by norm_num : (0 : ℝ) < 1 / 2)
  have hX_meas : ∀ n : ℕ, Measurable
      (fun ω ↦ ((walkExceedTime ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ)) :=
    fun n ↦ measurable_natCast_affine (measurable_walkExceedTime hmeas n) _ _
  refine TendstoInDistribution.of_tendsto_cdf (fun n ↦ (hX_meas n).aemeasurable)
    measurable_id.aemeasurable fun z ↦ ?_
  rw [Measure.map_id]
  let φ : ℝ → ℝ := cauchyDrift P (ξ 0) c
  let m_star : ℝ → ℝ := fun u ↦ ∫ y in (0 : ℝ)..u, P.real {ω | y < (ξ 0 ω : ℝ)}
  let k : ℕ → ℕ := fun n ↦ ⌊b (n : ℝ) + z * a (n : ℝ)⌋₊
  have h_ba_eq : (fun n : ℕ ↦ b (n : ℝ) + z * a (n : ℝ)) ~[atTop] (fun n : ℕ ↦ b (n : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (hb_nat_top.eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')]
    have h1 : Tendsto (fun n : ℕ ↦ 1 + z * (a (n : ℝ) / b (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (ha_div_b.const_mul z)
    exact h1.congr' (hb_nat_top.eventually_gt_atTop 0 |>.mono fun n hbn ↦ by
      dsimp only [Pi.div_apply]; field_simp [hbn.ne'])
  have h_ba_top := (Asymptotics.IsEquivalent.tendsto_atTop h_ba_eq.symm) hb_nat_top
  have hk_real_eq : (fun n : ℕ ↦ (k n : ℝ)) ~[atTop] (fun n : ℕ ↦ b (n : ℝ)) :=
    Asymptotics.IsEquivalent.trans ((Asymptotics.isEquivalent_iff_tendsto_one
      (h_ba_top.eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')).mpr
      ((tendsto_floor_add_div_atTop h_ba_top 0).congr fun _ ↦ by
        dsimp only [Pi.div_apply, k]; rw [add_zero])) h_ba_eq
  have hk_real_top := (Asymptotics.IsEquivalent.tendsto_atTop hk_real_eq.symm) hb_nat_top
  have hk_top : Tendsto k atTop atTop := tendsto_nat_of_cast hk_real_top
  have hck_top := (tendsto_cauchyScale_atTop hℓ htail hc_lim).comp hk_real_top
  have hk_sub_a : Tendsto (fun n : ℕ ↦ ((k n : ℝ) - b (n : ℝ)) / a (n : ℝ)) atTop (𝓝 z) := by
    have hlo : Tendsto (fun n : ℕ ↦ z - (a (n : ℝ))⁻¹) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).sub (tendsto_inv_atTop_zero.comp ha_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (h_ba_top.eventually_ge_atTop 0 |>.mp (ha_top.eventually_gt_atTop 0 |>.mono fun n han _ ↦ by
        dsimp only [Function.comp_apply] at han
        have h1 : z - (a (n : ℝ))⁻¹ = (z * a (n : ℝ) - 1) / a (n : ℝ) := by
          rw [← one_div]; field_simp [han.ne']
        dsimp only [k]; rw [h1]
        exact div_le_div_of_nonneg_right
          (by linarith [Nat.lt_floor_add_one (b (n : ℝ) + z * a (n : ℝ))]) han.le))
      (h_ba_top.eventually_ge_atTop 0 |>.mp (ha_top.eventually_gt_atTop 0 |>.mono fun n han hba ↦
        (div_le_iff₀ (by dsimp only [Function.comp_apply] at han; exact han)).mpr
          (by dsimp only [k]; linarith [Nat.floor_le hba])))
  have hc_rat := tendsto_c_ratio_of_equiv hℓ htail hc_lim hk_real_top hk_real_eq
  have h_term1 : Tendsto (fun n : ℕ ↦
      ((k n : ℝ) - b (n : ℝ)) * m_star (c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 z) := by
    have h_am := (tendsto_a_mul_tailLt_div_cauchyScale hℓ htail hb_pos hc_lim hb_phi
      ha_equiv).comp tendsto_natCast_atTop_atTop
    have hprod : Tendsto (fun n : ℕ ↦ (((k n : ℝ) - b (n : ℝ)) / a (n : ℝ)) *
        (a (n : ℝ) * m_star (c (b (n : ℝ))) / c (b (n : ℝ)))) atTop (𝓝 z) := by
      simpa using hk_sub_a.mul h_am
    refine hprod.congr' (ha_top.eventually_gt_atTop 0 |>.mono fun n han ↦ ?_)
    dsimp only [Function.comp_apply] at han; field_simp [han.ne']
  have h_term2 : Tendsto (fun n : ℕ ↦
      (k n : ℝ) * (m_star (c (k n : ℝ)) - m_star (c (b (n : ℝ)))) / c (b (n : ℝ)))
      atTop (𝓝 0) := by
    have hk_div_b :=
      equiv_div_one hk_real_eq (hb_nat_top.eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')
    have hlim4 : Tendsto (fun n : ℕ ↦
        4 * ((k n : ℝ) / b (n : ℝ)) * |c (k n : ℝ) / c (b (n : ℝ)) - 1|) atTop (𝓝 0) := by
      simpa [Pi.div_apply] using (hk_div_b.const_mul 4).mul (hc_rat.sub_const 1).abs
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim4 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hb_nat_top.eventually_gt_atTop 0, hcb_top.eventually_gt_atTop 0,
      hc_rat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hb_nat_top.eventually
        (h_half_tail.eventually (gt_mem_nhds (by norm_num : ((1 / 2 : ℝ)⁻¹) < 4)))]
      with n hbn hcb hcr htail4
    dsimp only [Function.comp_apply] at hcb htail4
    have hle_half : 1 / 2 * c (b (n : ℝ)) ≤ min (c (b (n : ℝ))) (c (k n : ℝ)) :=
      le_min (by linarith) (by linarith [(lt_div_iff₀ hcb).mp hcr])
    have habs_int : |m_star (c (k n : ℝ)) - m_star (c (b (n : ℝ)))| ≤
        (4 / b (n : ℝ)) * |c (k n : ℝ) - c (b (n : ℝ))| := by
      have hsub_int : m_star (c (k n : ℝ)) - m_star (c (b (n : ℝ))) =
          ∫ y in (c (b (n : ℝ)))..(c (k n : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)} := by
        dsimp only [m_star]; exact intervalIntegral.integral_interval_sub_left
          ((antitone_tailLt P (ξ 0)).intervalIntegrable (μ := volume))
          ((antitone_tailLt P (ξ 0)).intervalIntegrable (μ := volume))
      rw [hsub_int, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      have hmono : P.real {ω | y < (ξ 0 ω : ℝ)} ≤
          P.real {ω | 1 / 2 * c (b (n : ℝ)) ≤ (ξ 0 ω : ℝ)} :=
        measureReal_mono fun _ (h : y < (ξ 0 _ : ℝ)) ↦
          (hle_half.trans (Set.uIoc_subset_uIcc hy).1).trans h.le
      exact hmono.trans ((le_div_iff₀ hbn).mpr (by linarith [htail4.le]))
    have h_abs_rat : |c (k n : ℝ) / c (b (n : ℝ)) - 1| =
        |c (k n : ℝ) - c (b (n : ℝ))| / c (b (n : ℝ)) := by
      rw [show c (k n : ℝ) / c (b (n : ℝ)) - 1 = (c (k n : ℝ) - c (b (n : ℝ))) / c (b (n : ℝ)) by
        have := hcb.ne'; field_simp [this], abs_div, abs_of_pos hcb]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hcb.le]
    calc (k n : ℝ) * |m_star (c (k n : ℝ)) - m_star (c (b (n : ℝ)))| / c (b (n : ℝ))
        ≤ (k n : ℝ) * ((4 / b (n : ℝ)) * |c (k n : ℝ) - c (b (n : ℝ))|) / c (b (n : ℝ)) := by gcongr
      _ = 4 * ((k n : ℝ) / b (n : ℝ)) * |c (k n : ℝ) / c (b (n : ℝ)) - 1| := by
          rw [h_abs_rat]; field_simp [hbn.ne', hcb.ne']
  have h_zk : Tendsto (fun n : ℕ ↦
      ((n : ℝ) - φ (k n : ℝ) + Real.eulerMascheroniConstant * c (k n : ℝ)) / c (k n : ℝ))
      atTop (𝓝 (-z)) := by
    have h_drift_diff : Tendsto (fun n : ℕ ↦ (φ (k n : ℝ) - φ (b (n : ℝ))) / c (b (n : ℝ)))
        atTop (𝓝 z) := by
      simpa using (h_term1.add h_term2).congr' (hcb_top.eventually_gt_atTop 0 |>.mono fun n hcb ↦ by
        dsimp only [Function.comp_apply, φ, m_star] at hcb ⊢
        rw [cauchyDrift_apply, cauchyDrift_apply]; field_simp [hcb.ne']; ring)
    have hlim := ((hcenter.sub h_drift_diff).div hc_rat one_ne_zero).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hc_rat.inv₀ one_ne_zero)).const_mul
        Real.eulerMascheroniConstant)
    simp only [zero_sub, div_one, inv_one, sub_self, mul_zero, add_zero] at hlim
    refine hlim.congr' (hcb_top.eventually_gt_atTop 0 |>.mp
      (hck_top.eventually_gt_atTop 0 |>.mono fun n hck hcb ↦ ?_))
    dsimp only [Function.comp_apply, Pi.div_apply, φ] at hck hcb ⊢
    field_simp [hcb.ne', hck.ne']; ring
  let α : ℕ → ℝ := fun n ↦ -(((n : ℝ) - φ (k n : ℝ) +
    Real.eulerMascheroniConstant * c (k n : ℝ)) / c (k n : ℝ)) + (1 / 2 : ℝ) / c (k n : ℝ)
  let W : ℕ → Ω → ℝ := fun m ω ↦ -(((∑ i ∈ Finset.range m, (ξ i ω : ℝ)) -
    (m : ℝ) * m_star (c (m : ℝ)) + Real.eulerMascheroniConstant * c (m : ℝ)) / c (m : ℝ))
  have hW_neg := (tendstoInDistribution_partialSum_cauchyDomain hmeas hindep hid hℓ htail
    hc_lim).continuous_comp continuous_neg
  have hY_dist : TendstoInDistribution (fun n ↦ W (k n)) atTop id (fun _ ↦ P)
      spectrallyNegOneStableMeasure := by
    refine ⟨fun n ↦ hW_neg.forall_aemeasurable (k n), measurable_id.aemeasurable, ?_⟩
    have h2 : (spectrallyNegOneStableMeasure.map id).toProbabilityMeasure =
        (spectrallyNegOneStableMeasure.map ((fun a ↦ -a) ∘ fun x ↦ -x)).toProbabilityMeasure := by
      ext1; simp
    rw [h2]; exact hW_neg.tendsto.comp hk_top
  have hα : Tendsto α atTop (𝓝 z) := by
    have h_inv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / c (k n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hck_top
    simpa [α, one_div] using h_zk.neg.add h_inv
  have hY_cdf : ∀ y : ℝ, Tendsto (fun n ↦ cdf (P.map (W (k n))) y) atTop
      (𝓝 (cdf spectrallyNegOneStableMeasure y)) := fun y ↦ by
    have hcont : ContinuousAt (cdf (spectrallyNegOneStableMeasure.map id)) y := by
      simpa [Measure.map_id] using
        continuous_cdf_spectrallyNegOneStableMeasure.continuousAt (x := y)
    simpa [Measure.map_id] using hY_dist.tendsto_cdf_of_continuousAt hcont
  refine tendsto_cdf_of_eventually_ae_le_iff_lt (fun n ↦ (hX_meas n).aemeasurable)
    (fun n ↦ hW_neg.forall_aemeasurable (k n))
    continuous_cdf_spectrallyNegOneStableMeasure.continuousAt hα hY_cdf ?_
  filter_upwards [eventually_ge_atTop 1, ha_top.eventually_gt_atTop 0,
    hk_top.eventually_ge_atTop 1, h_ba_top.eventually_ge_atTop 0,
    hck_top.eventually_gt_atTop 0] with n hn han hk1 hba hck
  dsimp only [Function.comp_apply] at han hck
  filter_upwards [ae_forall_one_le hid hpos] with ω hω
  have h_half : n ≤ stepPartialSum ξ (k n) ω ↔ (n : ℝ) - 1 / 2 < (stepPartialSum ξ (k n) ω : ℝ) :=
    ⟨fun h ↦ lt_of_lt_of_le (by linarith) (Nat.cast_le.mpr h), fun h ↦ by
      by_contra hlt; push Not at hlt
      have : (stepPartialSum ξ (k n) ω : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith⟩
  rw [div_le_iff₀ han, sub_le_iff_le_add', ← Nat.le_floor_iff hba,
    walkExceedTime_le_iff hω hn hk1, h_half, stepPartialSum_def, Nat.cast_sum]
  dsimp only [α, W, φ, m_star]; rw [cauchyDrift_apply]
  change _ ↔ ((fun a ↦ -a) ∘ _) ω < _
  dsimp only [Function.comp_apply]
  rw [← neg_div, ← neg_div, ← add_div, div_lt_div_iff_of_pos_right hck]
  constructor <;> intro h <;> linarith

/-- **Characteristic-function convergence for `walkExceedTime`**: under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_walkExceedTime_cauchyDomain`, the characteristic function
of `(walkExceedTime ξ n - b(n)) / a(n)` converges pointwise to
`exp (i t log |t| - (π / 2) |t|)`. -/
theorem tendsto_charFun_walkExceedTime_cauchyDomain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x)))
    (hcenter : Tendsto (fun n : ℕ ↦ ((n : ℝ) - cauchyDrift P (ξ 0) c (b (n : ℝ)) +
      Real.eulerMascheroniConstant * c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map
        (fun ω ↦ ((walkExceedTime ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ))) t)
      atTop (𝓝 (Complex.exp (Complex.I * t * Real.log |t| - (Real.pi / 2 : ℝ) * |t|))) := by
  have h_dist := tendstoInDistribution_walkExceedTime_cauchyDomain hmeas hindep hid hpos hℓ htail
    hb_pos hc_lim hb_phi ha_equiv hcenter
  simpa [Measure.map_id, charFun_spectrallyNegOneStableMeasure] using h_dist.tendsto_charFun t

end ExceedanceLimit

end ProbabilityTheory
