module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.Basic

import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Breiman's Lemma, Two-Sided Tail Balance, and Regularly Varying Norming Sequences

This module develops two-sided regular variation of probability tails, uniform Potter-type
multiplicative tail ratio bounds, Breiman's lemma for the product of an independent multiplier
with a regularly varying heavy-tailed random variable, norming-sequence asymptotics for antitone
regularly varying functions, and concrete Pareto product witnesses.

## Main declarations

* `ProbabilityTheory.tendsto_abs_tail_div_rightTail`,
  `ProbabilityTheory.isRegularlyVarying_abs_tail`,
  `ProbabilityTheory.isRegularlyVarying_leftTail`,
  `ProbabilityTheory.tendsto_mul_tail_div_rightTail`: two-sided tail balance, regular variation
  of the absolute-value and left tails, and pointwise scaled tail ratios.
* `ProbabilityTheory.exists_div_tail_div_le_of_isRegularlyVarying`,
  `ProbabilityTheory.exists_nonneg_mul_tail_div_le_of_one_le`,
  `ProbabilityTheory.exists_nonneg_mul_tail_div_le_of_isRegularlyVarying`,
  `ProbabilityTheory.exists_mul_tail_div_le_of_isRegularlyVarying`: Potter-type uniform
  multiplicative tail ratio bounds in the one-sided and two-sided settings.
* `ProbabilityTheory.integrable_abs_rpow_of_integrable_rpow`,
  `ProbabilityTheory.integrable_posPart_rpow_of_abs`,
  `ProbabilityTheory.integrable_negPart_rpow_of_abs`,
  `ProbabilityTheory.breiman_mul_tail_div`,
  `ProbabilityTheory.breiman_mul_tail_div_of_nonneg_right`,
  `ProbabilityTheory.breiman_mul_tail_div_of_nonneg`,
  `ProbabilityTheory.tendsto_norming_mul_tail_of_breiman`,
  `ProbabilityTheory.tendsto_norming_mul_tail_of_breiman_nonneg`: Breiman's lemma for two-sided
  and nonnegative random variables and its norming-sequence corollaries.
* `ProbabilityTheory.tendsto_mul_tail_of_isRegularlyVarying`,
  `ProbabilityTheory.exists_normingSeq_of_isRegularlyVarying`: convergence and existence of
  norming sequences for antitone regularly varying functions.
* `ProbabilityTheory.isRegularlyVarying_tail_paretoMeasure`,
  `ProbabilityTheory.tendsto_rpow_mul_tail_prod_paretoMeasure`,
  `ProbabilityTheory.tendsto_mul_tail_div_balancedPareto`: concrete Pareto product witnesses.

## References

Follows Breiman (1965) and Embrechts–Klüppelberg–Mikosch (1997), *Modelling Extremal Events*.
* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped Asymptotics ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Two-Sided Tail Balance and Absolute-Value Regular Variation -/

section TailBalance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Under right-tail regular variation and two-sided tail balance with weight `p ∈ (0, 1]`,
the absolute-value tail ratio `P(|Z| > x) / P(Z > x)` converges to `p⁻¹` as `x → +∞`. -/
theorem tendsto_abs_tail_div_rightTail [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {ρ p : ℝ} (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) ρ)
    (hp : p ∈ Set.Ioc 0 1)
    (hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - p) / p))) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < |Z ω|} / P.real {ω | x < Z ω}) atTop (𝓝 p⁻¹) := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have hsum : Tendsto (fun x : ℝ ↦ 1 + P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 p⁻¹) := by
    have hlim := tendsto_const_nhds (x := (1 : ℝ)).add hbal
    rwa [show (1 : ℝ) + (1 - p) / p = p⁻¹ by field_simp [hp0]; ring] at hlim
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hrv.eventually_pos] with x hx hpos
  have hset : {ω | x < |Z ω|} = {ω | x < Z ω} ∪ {ω | Z ω < -x} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, lt_neg]
  have hdisj : Disjoint {ω | x < Z ω} {ω | Z ω < -x} := by
    rw [disjoint_left]; intro ω h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  rw [hset, measureReal_union₀ (nullMeasurableSet_lt hZ aemeasurable_const) hdisj.aedisjoint,
    add_div, div_self hpos.ne']

/-- Under right-tail regular variation of index `ρ` and two-sided tail balance with
`p ∈ (0, 1]`, the absolute-value tail `x ↦ P(|Z| > x)` is regularly varying of index `ρ`. -/
theorem isRegularlyVarying_abs_tail [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {ρ p : ℝ} (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) ρ)
    (hp : p ∈ Set.Ioc 0 1)
    (hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - p) / p))) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < |Z ω|}) ρ := by
  have hscaled : Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ p⁻¹ * P.real {ω | x < Z ω}) ρ := by
    simpa only [zero_add] using
      (Asymptotics.isSlowlyVarying_const (inv_pos.mpr hp.1)).isRegularlyVarying.mul hrv
  have hratio := (tendsto_abs_tail_div_rightTail hZ hrv hp hbal).const_mul p
  rw [mul_inv_cancel₀ hp.1.ne'] at hratio
  have hequiv : (fun x : ℝ ↦ P.real {ω | x < |Z ω|}) ~[atTop]
      (fun x : ℝ ↦ p⁻¹ * P.real {ω | x < Z ω}) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hscaled.eventually_ne_zero]
    refine hratio.congr' (hrv.eventually_ne_zero.mono fun x hx ↦ ?_)
    dsimp only [Pi.div_apply]; field_simp [hp.1.ne', hx]
  exact hscaled.of_isEquivalent hequiv

/-- Under right-tail regular variation of index `ρ` and two-sided tail balance with `p ∈ (0, 1)`,
the left tail `x ↦ P(Z < -x)` is regularly varying of index `ρ`. -/
theorem isRegularlyVarying_leftTail {Z : Ω → ℝ} {ρ p : ℝ}
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) ρ)
    (hp : p ∈ Set.Ioo 0 1)
    (hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - p) / p))) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | Z ω < -x}) ρ := by
  set q : ℝ := (1 - p) / p
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hp.2) hp.1
  have hscaled : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ q * P.real {ω | x < Z ω}) ρ := by
    simpa only [zero_add] using
      (Asymptotics.isSlowlyVarying_const hq_pos).isRegularlyVarying.mul hrv
  have hratio := hbal.const_mul q⁻¹
  rw [inv_mul_cancel₀ hq_pos.ne'] at hratio
  have hequiv : (fun x : ℝ ↦ P.real {ω | Z ω < -x}) ~[atTop]
      (fun x : ℝ ↦ q * P.real {ω | x < Z ω}) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hscaled.eventually_ne_zero]
    refine hratio.congr' (hrv.eventually_ne_zero.mono fun x hx ↦ ?_)
    dsimp only [Pi.div_apply]; field_simp [hq_pos.ne', hx]
  exact hscaled.of_isEquivalent hequiv

/-- Pointwise limit of the scaled tail ratio `P(y * Z > x) / P(Z > x)` for fixed `y : ℝ`
under right-tail regular variation of index `-α` (`0 < α`) and tail balance `(1 - p) / p`. -/
theorem tendsto_mul_tail_div_rightTail {Z : Ω → ℝ} {α p : ℝ} (hα : 0 < α)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α))
    (hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - p) / p))) (y : ℝ) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < y * Z ω} / P.real {ω | x < Z ω}) atTop
      (𝓝 ((max y 0) ^ α + ((1 - p) / p) * (max (-y) 0) ^ α)) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · set u : ℝ := -y
    have hu_pos : 0 < u := neg_pos.mpr hy
    have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
    rw [max_eq_right hy.le, max_eq_left hu_pos.le, Real.zero_rpow hα.ne', zero_add]
    have hcomp1 := hbal.comp (tendsto_id.const_mul_atTop hinv_pos)
    have hcomp2 : Tendsto (fun x : ℝ ↦ P.real {ω | u⁻¹ * x < Z ω} / P.real {ω | x < Z ω})
        atTop (𝓝 (u ^ α)) := by
      have hdiv := hrv.tendsto_div hinv_pos
      rwa [Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le, neg_neg] at hdiv
    refine (hcomp1.mul hcomp2).congr' ?_
    filter_upwards [(tendsto_id.const_mul_atTop hinv_pos).eventually hrv.eventually_ne_zero]
      with x hne_x
    have hset : {ω | x < y * Z ω} = {ω | Z ω < -(u⁻¹ * x)} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [show y = -u from (neg_neg y).symm, neg_mul, lt_neg, ← lt_div_iff₀' hu_pos, neg_div,
        div_eq_inv_mul]
    dsimp only [Function.comp_apply, id_eq] at hne_x ⊢
    rw [hset, div_mul_div_cancel₀ hne_x]
  · simp only [zero_mul, max_self, neg_zero, Real.zero_rpow hα.ne', mul_zero, add_zero]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    have hset : {ω : Ω | x < (0 : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ h.not_ge hx.le
    rw [hset, measureReal_empty, zero_div]
  · rw [max_eq_left hy.le, max_eq_right (neg_nonpos.mpr hy.le), Real.zero_rpow hα.ne', mul_zero,
      add_zero]
    have hdiv := hrv.tendsto_div (inv_pos.mpr hy)
    rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg] at hdiv
    refine hdiv.congr fun x ↦ ?_
    have hset : {ω | x < y * Z ω} = {ω | y⁻¹ * x < Z ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, ← inv_mul_lt_iff₀ hy]
    rw [hset]

end TailBalance

/-! ### 2. Potter-Type Uniform Multiplicative Ratio Bounds -/

section PotterRatioBounds

private lemma exists_antitone_div_le_of_isRegularlyVarying {f : ℝ → ℝ}
    (hf_anti : Antitone f) (hf_le : ∀ x : ℝ, f x ≤ 1) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hf_rv : Asymptotics.IsRegularlyVarying f (-α)) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ≥ (1 : ℝ), f (x / y) / f x ≤ c * y ^ γ := by
  have hf_meas : Measurable f := hf_anti.measurable
  have hδ_pos : 0 < γ - α := sub_pos.mpr hαγ
  obtain ⟨A, hA_pos, T, hT_pos, hf_pos, hpot⟩ := hf_rv.hasPotterBound hf_meas (γ - α) hδ_pos
  let L : ℝ → ℝ := fun x ↦ x ^ α * f x
  have hL : Asymptotics.IsSlowlyVarying L := by
    have h := Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf_rv
    simpa only [neg_neg] using h
  have hL_meas : Measurable L := (measurable_id.pow_const α).mul hf_meas
  have htop : Tendsto (fun x : ℝ ↦ x ^ γ * f x) atTop atTop := by
    have hlim := hL.tendsto_rpow_mul_atTop hL_meas hδ_pos
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [L]
    rw [← mul_assoc, ← Real.rpow_add hx, show γ - α + α = γ by ring]
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (htop.eventually (eventually_ge_atTop (1 : ℝ)))
  let x₀ : ℝ := max T X₁
  let c : ℝ := max A (T ^ γ)
  refine ⟨c, hA_pos.trans_le (le_max_left _ _), x₀, hT_pos.trans_le (le_max_left _ _),
    fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := (hT_pos.trans_le (le_max_left T X₁)).trans_le hx
  have hx_T : T ≤ x := (le_max_left T X₁).trans hx
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hfx_pos : 0 < f x := hf_pos x hx_T
  rcases le_or_gt y (x / T) with hy_le | hy_gt
  · have hxy_T : T ≤ x / y := (le_div_iff₀ hy_pos).mpr (by rwa [mul_comm, ← le_div_iff₀ hT_pos])
    have hbound := hpot x hx_T (x / y) hxy_T
    have hdiv_eq : (x / y) / x = y⁻¹ := by field_simp [hx_pos.ne', hy_pos.ne']
    rw [hdiv_eq, Asymptotics.max_rpow_eq_of_le_one (inv_pos.mpr hy_pos)
      (inv_le_one_of_one_le₀ hy) hδ_pos] at hbound
    simp_rw [Real.inv_rpow hy_pos.le, ← Real.rpow_neg hy_pos.le, neg_neg] at hbound
    rw [mul_assoc, ← Real.rpow_add hy_pos, show α + (γ - α) = γ by ring] at hbound
    exact hbound.trans
      (mul_le_mul_of_nonneg_right (le_max_left A (T ^ γ)) (rpow_nonneg hy_pos.le γ))
  · have hinv_le : 1 / f x ≤ x ^ γ :=
      (div_le_iff₀ hfx_pos).mpr (by linarith [hX₁ x ((le_max_right T X₁).trans hx)])
    have hx_lt_Ty : x ≤ T * y := by
      have h' := ((div_lt_iff₀ hT_pos).mp hy_gt).le; rwa [mul_comm] at h'
    have hpow_le : x ^ γ ≤ T ^ γ * y ^ γ :=
      (Real.rpow_le_rpow hx_pos.le hx_lt_Ty (hα.trans hαγ).le).trans_eq
        (Real.mul_rpow hT_pos.le hy_pos.le)
    calc f (x / y) / f x ≤ 1 / f x := div_le_div_of_nonneg_right (hf_le _) hfx_pos.le
      _ ≤ x ^ γ := hinv_le
      _ ≤ T ^ γ * y ^ γ := hpow_le
      _ ≤ c * y ^ γ :=
        mul_le_mul_of_nonneg_right (le_max_right A (T ^ γ)) (rpow_nonneg hy_pos.le γ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measureReal_le_one (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using measure_mono (μ := P) (Set.subset_univ s))

private lemma antitone_rightTail (P : Measure Ω) [IsFiniteMeasure P] (R : Ω → ℝ) :
    Antitone (fun x : ℝ ↦ P.real {ω | x < R ω}) := fun _ _ hxy ↦
  measureReal_mono (fun _ h ↦ hxy.trans_lt h) (measure_ne_top P _)

/-- Potter-type uniform multiplicative bound on `P(R > x / y) / P(R > x)` for `y ≥ 1` and
large `x`, for any regularly varying right tail of negative index `-α` with `α < γ`. -/
theorem exists_div_tail_div_le_of_isRegularlyVarying [IsProbabilityMeasure P] (R : Ω → ℝ)
    {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < R ω}) (-α)) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ≥ (1 : ℝ),
      P.real {ω | x / y < R ω} / P.real {ω | x < R ω} ≤ c * y ^ γ :=
  exists_antitone_div_le_of_isRegularlyVarying (antitone_rightTail P R)
    (fun _ ↦ measureReal_le_one P _) hα hαγ hrv

/-- Potter-type uniform multiplicative bound on `P(y * R > x) / P(R > x)` for `y ≥ 1` and
large `x`, for any regularly varying right tail of negative index `-α` with `α < γ`. -/
theorem exists_nonneg_mul_tail_div_le_of_one_le [IsProbabilityMeasure P] (R : Ω → ℝ)
    {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < R ω}) (-α)) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ≥ (1 : ℝ),
      P.real {ω | x < y * R ω} / P.real {ω | x < R ω} ≤ c * y ^ γ := by
  obtain ⟨c, hc, x₀, hx₀, hbound⟩ :=
    exists_div_tail_div_le_of_isRegularlyVarying R hα hαγ hrv
  refine ⟨c, hc, x₀, hx₀, fun x hx y hy ↦ ?_⟩
  have hset : {ω | x < y * R ω} = {ω | x / y < R ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' (zero_lt_one.trans_le hy)]
  exact hset ▸ hbound x hx y hy

/-- Potter-type uniform multiplicative bound for a nonnegative random variable `R ≥ 0` with
regularly varying right tail of index `-α`: for all `x ≥ x₀` and all `y : ℝ`,
`P(y * R > x) / P(R > x) ≤ c * (max y 1) ^ γ`. -/
theorem exists_nonneg_mul_tail_div_le_of_isRegularlyVarying [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR : ∀ ω, 0 ≤ R ω) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < R ω}) (-α)) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y : ℝ,
      P.real {ω | x < y * R ω} / P.real {ω | x < R ω} ≤ c * (max y 1) ^ γ := by
  obtain ⟨c₁, hc₁, x₁, hx₁, hbound⟩ := exists_nonneg_mul_tail_div_le_of_one_le R hα hαγ hrv
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hrv.eventually_pos
  refine ⟨max c₁ 1, hc₁.trans_le (le_max_left _ _), max x₁ x₂, hx₁.trans_le (le_max_left _ _),
    fun x hx y ↦ ?_⟩
  have hx_pos : 0 < x := (hx₁.trans_le (le_max_left x₁ x₂)).trans_le hx
  have hfx_pos : 0 < P.real {ω | x < R ω} := hx₂ x ((le_max_right x₁ x₂).trans hx)
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [max_eq_right hy1, Real.one_rpow, mul_one]
    have hsub : {ω | x < y * R ω} ⊆ {ω | x < R ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rcases le_or_gt y 0 with hy0 | hy0
      · exact False.elim (hx_pos.not_ge (hω.le.trans (mul_nonpos_of_nonpos_of_nonneg hy0 (hR ω))))
      · exact hω.trans_le (mul_le_of_le_one_left (hR ω) hy1)
    exact ((div_le_one hfx_pos).mpr (measureReal_mono hsub (measure_ne_top P _))).trans
      (le_max_right c₁ 1)
  · rw [max_eq_left hy1.le]
    exact (hbound x ((le_max_left x₁ x₂).trans hx) y hy1.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left c₁ 1) (rpow_nonneg (zero_lt_one.trans hy1).le γ))

/-- Potter-type uniform multiplicative bound for a two-sided regularly varying random variable `Z`:
for `AEMeasurable Z P`, `0 < α < γ`, right-tail regular variation of index `-α`, and tail balance
with `p ∈ (0, 1]`, there exist `c > 0` and `x₀ > 0` such that for all `x ≥ x₀` and all `y : ℝ`,
`P(y * Z > x) / P(Z > x) ≤ c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0)`. -/
theorem exists_mul_tail_div_le_of_isRegularlyVarying [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) {α γ p : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α))
    (hp : p ∈ Set.Ioc 0 1)
    (hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - p) / p))) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y : ℝ,
      P.real {ω | x < y * Z ω} / P.real {ω | x < Z ω} ≤
        c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) := by
  have habs_rv := isRegularlyVarying_abs_tail hZ hrv hp hbal
  obtain ⟨c₁, hc₁, x₁, hx₁, hbound⟩ :=
    exists_nonneg_mul_tail_div_le_of_isRegularlyVarying (fun ω ↦ abs_nonneg (Z ω)) hα hαγ habs_rv
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp <| hrv.eventually_pos.and
    ((tendsto_abs_tail_div_rightTail hZ hrv hp hbal).eventually
      (eventually_le_nhds (lt_add_one p⁻¹)))
  let c : ℝ := (p⁻¹ + 1) * c₁
  have hc_pos : 0 < c := mul_pos (add_pos (inv_pos.mpr hp.1) zero_lt_one) hc₁
  refine ⟨c, hc_pos, max x₁ x₂, hx₁.trans_le (le_max_left _ _), fun x hx y ↦ ?_⟩
  obtain ⟨hfx_pos, hrat_le⟩ := hx₂ x ((le_max_right x₁ x₂).trans hx)
  have hsub : {ω | x < y * Z ω} ⊆ {ω | x < |y| * |Z ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans_le (by rw [← abs_mul]; exact le_abs_self _)
  have hmono : P.real {ω | x < y * Z ω} / P.real {ω | x < Z ω} ≤
      P.real {ω | x < |y| * |Z ω|} / P.real {ω | x < Z ω} :=
    div_le_div_of_nonneg_right (measureReal_mono hsub (measure_ne_top P _)) hfx_pos.le
  have hfac : P.real {ω | x < |y| * |Z ω|} / P.real {ω | x < Z ω} =
      (P.real {ω | x < |y| * |Z ω|} / P.real {ω | x < |Z ω|}) *
        (P.real {ω | x < |Z ω|} / P.real {ω | x < Z ω}) := by
    have habs_pos : 0 < P.real {ω | x < |Z ω|} :=
      hfx_pos.trans_le (measureReal_mono (fun _ h ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢
        exact h.trans_le (le_abs_self _)) (measure_ne_top P _))
    rw [div_mul_div_cancel₀ habs_pos.ne']
  have hprod_bound : (P.real {ω | x < |y| * |Z ω|} / P.real {ω | x < |Z ω|}) *
      (P.real {ω | x < |Z ω|} / P.real {ω | x < Z ω}) ≤ c * (max |y| 1) ^ γ := by
    calc _ ≤ (c₁ * (max |y| 1) ^ γ) * (p⁻¹ + 1) :=
          mul_le_mul (hbound x ((le_max_left x₁ x₂).trans hx) |y|) hrat_le
            (div_nonneg measureReal_nonneg hfx_pos.le)
            (mul_nonneg hc₁.le (rpow_nonneg (zero_le_one.trans (le_max_right |y| 1)) γ))
      _ = c * (max |y| 1) ^ γ := by dsimp [c]; ring
  have hmax_le : (max |y| 1) ^ γ ≤ |y| ^ γ + if |y| ≤ 1 then 1 else 0 := by
    split_ifs with h
    · rw [max_eq_right h, Real.one_rpow]; linarith [rpow_nonneg (abs_nonneg y) γ]
    · rw [max_eq_left (not_le.mp h).le, add_zero]
  exact hmono.trans (hfac ▸ hprod_bound.trans (mul_le_mul_of_nonneg_left hmax_le hc_pos.le))

end PotterRatioBounds

/-! ### 3. Breiman's Lemma -/

section Breiman

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma rpow_le_one_add_rpow {t α γ : ℝ} (ht : 0 ≤ t) (hα : 0 < α) (hαγ : α < γ) :
    t ^ α ≤ 1 + t ^ γ := by
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [Real.rpow_le_one ht ht1 hα.le, Real.rpow_nonneg ht γ]
  · linarith [Real.rpow_le_rpow_of_exponent_le ht1.le hαγ.le]

/-- If `|Y| ^ γ` is integrable on a finite measure space and `0 < α < γ`, then `|Y| ^ α` is
integrable. -/
theorem integrable_abs_rpow_of_integrable_rpow [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ |Y ω| ^ γ) P) :
    Integrable (fun ω ↦ |Y ω| ^ α) P := by
  refine (hYγ.add (integrable_const (1 : ℝ))).mono' ?_ ?_
  · exact ((continuous_abs.measurable.pow_const α).comp_aemeasurable hY).aestronglyMeasurable
  · filter_upwards with ω
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg (Y ω)) α)]
    linarith [rpow_le_one_add_rpow (abs_nonneg (Y ω)) hα hαγ]

/-- If `|Y| ^ γ` is integrable on a finite measure space and `0 < α < γ`, then `(max Y 0) ^ α` is
integrable. -/
theorem integrable_posPart_rpow_of_abs [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ |Y ω| ^ γ) P) :
    Integrable (fun ω ↦ (max (Y ω) 0) ^ α) P := by
  refine (integrable_abs_rpow_of_integrable_rpow hY hα hαγ hYγ).mono' ?_ ?_
  · exact (((measurable_id.max measurable_const).pow_const α).comp_aemeasurable
      hY).aestronglyMeasurable
  · filter_upwards with ω
    have hnn : 0 ≤ max (Y ω) 0 := le_max_right _ _
    rw [Real.norm_of_nonneg (rpow_nonneg hnn α)]
    exact Real.rpow_le_rpow hnn (max_le (le_abs_self (Y ω)) (abs_nonneg (Y ω))) hα.le

/-- If `|Y| ^ γ` is integrable on a finite measure space and `0 < α < γ`, then `(max (-Y) 0) ^ α`
is integrable. -/
theorem integrable_negPart_rpow_of_abs [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ |Y ω| ^ γ) P) :
    Integrable (fun ω ↦ (max (-Y ω) 0) ^ α) P := by
  have hY' : AEMeasurable (fun ω ↦ -Y ω) P := hY.neg
  have hYγ' : Integrable (fun ω ↦ |-Y ω| ^ γ) P := by simpa only [abs_neg] using hYγ
  simpa only using integrable_posPart_rpow_of_abs hY' hα hαγ hYγ'

private lemma measurable_mul_tail_section [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) (x : ℝ) :
    Measurable (fun y : ℝ ↦ P.real {ω | x < y * Z ω}) := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | x < q.1 * q.2}
  have hS : MeasurableSet S := measurableSet_Ioi.preimage (measurable_fst.mul measurable_snd)
  have hfun : (fun y : ℝ ↦ P.real {ω | x < y * Z ω}) =
      fun y : ℝ ↦ ((P.map Z) (Prod.mk y ⁻¹' S)).toReal := by
    ext y
    have hSy : MeasurableSet (Prod.mk y ⁻¹' S) :=
      measurableSet_Ioi.preimage (measurable_const_mul y)
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hZ hSy]
    rfl
  rw [hfun]
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

private lemma measureReal_mul_eq_integral [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (x : ℝ) :
    P.real {ω | x < Y ω * Z ω} = ∫ ω, P.real {ω' | x < Y ω * Z ω'} ∂P := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | x < q.1 * q.2}
  have hS : MeasurableSet S := measurableSet_Ioi.preimage (measurable_fst.mul measurable_snd)
  have hprod : P {ω | x < Y ω * Z ω} = ∫⁻ y, (P.map Z) (Prod.mk y ⁻¹' S) ∂(P.map Y) := by
    have hpre : {ω | x < Y ω * Z ω} = (fun ω ↦ (Y ω, Z ω)) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hY.prodMk hZ) hS,
      hYZ.map_prod_eq_prod_map_map hY hZ, Measure.prod_apply hS]
  let g : ℝ → ℝ := fun y ↦ P.real {ω' | x < y * Z ω'}
  have hg_meas : Measurable g := measurable_mul_tail_section hZ x
  have hlint : ∫⁻ y, (P.map Z) (Prod.mk y ⁻¹' S) ∂(P.map Y) =
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P.map Y) := by
    refine lintegral_congr fun y ↦ ?_
    have hSy : MeasurableSet (Prod.mk y ⁻¹' S) :=
      measurableSet_Ioi.preimage (measurable_const_mul y)
    rw [Measure.map_apply_of_aemeasurable hZ hSy]
    have hpre : Z ⁻¹' (Prod.mk y ⁻¹' S) = {ω' | x < y * Z ω'} := rfl
    dsimp only [g]
    rw [hpre, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [measureReal_def, hprod, hlint,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
      hg_meas.aestronglyMeasurable]
  change ∫ y, g y ∂(P.map Y) = ∫ ω, g (Y ω) ∂P
  exact integral_map hY hg_meas.aestronglyMeasurable

/-- **Breiman's Lemma**: if `Y` and `Z` are independent on a probability space `(Ω, P)`, `Z` has
a regularly varying right tail of index `-α` (`0 < α`) with two-sided tail balance `p ∈ (0, 1]`,
and `𝔼[|Y|^γ] < ∞` for some `γ > α`, then
`P(Y * Z > x) / P(Z > x) → 𝔼[(Y⁺)^α] + ((1 - p) / p) * 𝔼[(Y⁻)^α]` as `x → +∞`. -/
theorem breiman_mul_tail_div [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {α γ p : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ |Y ω| ^ γ) P)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α))
    (hp : p ∈ Set.Ioc 0 1)
    (hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - p) / p))) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < Y ω * Z ω} / P.real {ω | x < Z ω}) atTop
      (𝓝 ((∫ ω, (max (Y ω) 0) ^ α ∂P) + ((1 - p) / p) * (∫ ω, (max (-Y ω) 0) ^ α ∂P))) := by
  obtain ⟨c, hc_pos, x₀, hx₀_pos, hbound⟩ :=
    exists_mul_tail_div_le_of_isRegularlyVarying hZ hα hαγ hrv hp hbal
  let F : ℝ → Ω → ℝ := fun x ω ↦ P.real {ω' | x < Y ω * Z ω'} / P.real {ω' | x < Z ω'}
  let f : Ω → ℝ := fun ω ↦ (max (Y ω) 0) ^ α + ((1 - p) / p) * (max (-Y ω) 0) ^ α
  let bound : Ω → ℝ := fun ω ↦ c * (|Y ω| ^ γ + 1)
  have hF_meas : ∀ᶠ x in atTop, AEStronglyMeasurable (F x) P := Eventually.of_forall fun x ↦
    (((measurable_mul_tail_section hZ x).div_const _).comp_aemeasurable hY).aestronglyMeasurable
  have hF_bound : ∀ᶠ x in atTop, ∀ᵐ ω ∂P, ‖F x ω‖ ≤ bound ω := by
    refine (eventually_ge_atTop x₀).mono fun x hx ↦ ae_of_all P fun ω ↦ ?_
    rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
    have hite : (if |Y ω| ≤ 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    exact (hbound x hx (Y ω)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hite _) hc_pos.le)
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    ((hYγ.add (integrable_const (1 : ℝ))).const_mul c)
    (ae_of_all P fun ω ↦ tendsto_mul_tail_div_rightTail hα hrv hbal (Y ω))
  have hf_int : ∫ ω, f ω ∂P =
      (∫ ω, (max (Y ω) 0) ^ α ∂P) + ((1 - p) / p) * (∫ ω, (max (-Y ω) 0) ^ α ∂P) := by
    dsimp only [f]
    rw [integral_add (integrable_posPart_rpow_of_abs hY hα hαγ hYγ)
      ((integrable_negPart_rpow_of_abs hY hα hαγ hYγ).const_mul _), integral_const_mul]
  refine (hf_int ▸ hdct).congr fun x ↦ ?_
  dsimp only [F]
  rw [integral_div, ← measureReal_mul_eq_integral hYZ hY hZ x]

/-- One-sided Breiman's lemma for an almost-everywhere nonnegative heavy-tailed variable `Z`
and general multiplier `Y` with `𝔼[|Y|^γ] < ∞` (`γ > α`). -/
theorem breiman_mul_tail_div_of_nonneg_right [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ |Y ω| ^ γ) P)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α)) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < Y ω * Z ω} / P.real {ω | x < Z ω}) atTop
      (𝓝 (∫ ω, (max (Y ω) 0) ^ α ∂P)) := by
  have hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - 1) / (1 : ℝ))) := by
    rw [sub_self, zero_div]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hnull : P {ω | Z ω < -x} = 0 := by
      refine measure_mono_null (fun ω h ↦ ?_) (ae_iff.mp hZ0)
      simp only [Set.mem_ofPred_eq] at h ⊢; linarith
    dsimp only; rw [measureReal_def, hnull, ENNReal.toReal_zero, zero_div]
  simpa only [sub_self, zero_div, zero_mul, add_zero] using
    breiman_mul_tail_div hYZ hY hZ hα hαγ hYγ hrv ⟨zero_lt_one, le_rfl⟩ hbal

/-- Nonnegative Breiman's lemma: if `Y` and `Z` are independent and almost-everywhere
nonnegative, `Z` has regularly varying tail of index `-α` (`0 < α`), and `𝔼[Y^γ] < ∞`
(`γ > α`), then `P(Y * Z > x) / P(Z > x) → 𝔼[Y^α]` as `x → +∞`. -/
theorem breiman_mul_tail_div_of_nonneg [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ Y ω ^ γ) P)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α)) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < Y ω * Z ω} / P.real {ω | x < Z ω}) atTop
      (𝓝 (∫ ω, Y ω ^ α ∂P)) := by
  have hYγ' : Integrable (fun ω ↦ |Y ω| ^ γ) P :=
    hYγ.congr (hY0.mono fun ω hω ↦ by dsimp only; rw [abs_of_nonneg hω])
  have h := breiman_mul_tail_div_of_nonneg_right hYZ hY hZ hZ0 hα hαγ hYγ' hrv
  have hint_eq : ∫ ω, (max (Y ω) 0) ^ α ∂P = ∫ ω, Y ω ^ α ∂P :=
    integral_congr_ae (hY0.mono fun ω hω ↦ by dsimp only; rw [max_eq_left hω])
  rwa [hint_eq] at h

end Breiman

/-! ### 4. Norming Sequences for Antitone Regularly Varying Tails -/

section NormingSequences

private lemma antitone_pos_everywhere {f : ℝ → ℝ} (hf_anti : Antitone f)
    (hpos : ∀ᶠ x in atTop, 0 < f x) (x : ℝ) : 0 < f x := by
  obtain ⟨y, hyx, hy_pos⟩ := ((eventually_ge_atTop x).and hpos).exists
  exact hy_pos.trans_le (hf_anti hyx)

private lemma antitone_tendsto_zero_of_isRegularlyVarying {f : ℝ → ℝ} (hf_anti : Antitone f)
    {α : ℝ} (hα : 0 < α) (hf_rv : Asymptotics.IsRegularlyVarying f (-α)) :
    Tendsto f atTop (𝓝 0) := by
  have h2_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  let r : ℝ := (1 + (2 : ℝ) ^ (-α)) / 2
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith [Real.rpow_pos_of_pos two_pos (-α)]
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and
      ((hf_rv.tendsto_div two_pos).eventually
        (Iio_mem_nhds (by dsimp [r]; linarith : (2 : ℝ) ^ (-α) < r)))
  have hT_pos : 0 < T := (hT T le_rfl).1
  have hstep (k : ℕ) : f (2 ^ k * T) ≤ r ^ k * f T := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_ge : T ≤ 2 ^ k * T := le_mul_of_one_le_left hT_pos.le (one_le_pow₀ one_le_two)
      have hk_pos : 0 < f (2 ^ k * T) := antitone_pos_everywhere hf_anti hf_rv.eventually_pos _
      have hdiv_lt : f (2 * (2 ^ k * T)) / f (2 ^ k * T) < r := (hT (2 ^ k * T) hk_ge).2
      have hmul_le : f (2 ^ (k + 1) * T) ≤ r * f (2 ^ k * T) := by
        rw [pow_succ', mul_assoc]
        exact ((div_lt_iff₀ hk_pos).mp hdiv_lt).le
      calc f (2 ^ (k + 1) * T) ≤ r * f (2 ^ k * T) := hmul_le
        _ ≤ r * (r ^ k * f T) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = r ^ (k + 1) * f T := by rw [pow_succ', mul_assoc]
  have hr_lim : Tendsto (fun k : ℕ ↦ r ^ k * f T) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const _
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (hr_lim.eventually (Iio_mem_nhds hε)).exists
  refine eventually_atTop.mpr ⟨2 ^ k * T, fun x hx ↦ ?_⟩
  have hfx_pos : 0 < f x := antitone_pos_everywhere hf_anti hf_rv.eventually_pos x
  rw [Real.dist_eq, sub_zero, abs_of_pos hfx_pos]
  exact (hf_anti hx).trans_lt ((hstep k).trans_lt hk)

/-- If `f` is antitone and regularly varying of index `ρ`, `d n → +∞`, and `d n * f (a n) → 1`,
then `a n → +∞` and `d n * f (a n * x) → x ^ ρ` for every `x > 0`. -/
theorem tendsto_mul_tail_of_isRegularlyVarying {f : ℝ → ℝ} (hf_anti : Antitone f) {ρ : ℝ}
    (hf_rv : Asymptotics.IsRegularlyVarying f ρ) {d a : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (ha : Tendsto (fun n ↦ d n * f (a n)) atTop (𝓝 1)) :
    Tendsto a atTop atTop ∧
      ∀ x > 0, Tendsto (fun n ↦ d n * f (a n * x)) atTop (𝓝 (x ^ ρ)) := by
  have hf_pos : ∀ t : ℝ, 0 < f t := antitone_pos_everywhere hf_anti hf_rv.eventually_pos
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    have hfM_pos : 0 < f M := hf_pos M
    filter_upwards [ha.eventually (Iio_mem_nhds one_lt_two),
      hd.eventually (eventually_gt_atTop (2 / f M)),
      hd.eventually (eventually_gt_atTop (0 : ℝ))] with n hprod hd_gt hd_pos
    have hfan_lt : f (a n) < f M := by
      have h1 : f (a n) < 2 / d n := (lt_div_iff₀' hd_pos).mpr hprod
      have h2 : 2 / d n < f M := (div_lt_iff₀ hd_pos).mpr (by
        have := (div_lt_iff₀ hfM_pos).mp hd_gt
        linarith)
      exact h1.trans h2
    by_contra! hlt
    exact hfan_lt.not_ge (hf_anti hlt.le)
  refine ⟨ha_top, fun x hx ↦ ?_⟩
  have hprod := ha.mul ((hf_rv.tendsto_div_mul_right hx).comp ha_top)
  rw [one_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [mul_assoc, mul_div_cancel₀ _ (hf_pos (a n)).ne']

/-- For any antitone regularly varying function `f` of negative index `-α` (`0 < α`) and any
scaling sequence `d n → +∞`, there exists a norming sequence `a n → +∞` with
`d n * f (a n) → 1`. -/
theorem exists_normingSeq_of_isRegularlyVarying {f : ℝ → ℝ} (hf_anti : Antitone f) {α : ℝ}
    (hα : 0 < α) (hf_rv : Asymptotics.IsRegularlyVarying f (-α)) {d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ Tendsto (fun n ↦ d n * f (a n)) atTop (𝓝 1) := by
  have hf_pos : ∀ t : ℝ, 0 < f t := antitone_pos_everywhere hf_anti hf_rv.eventually_pos
  have hf_zero : Tendsto f atTop (𝓝 0) :=
    antitone_tendsto_zero_of_isRegularlyVarying hf_anti hα hf_rv
  let S : ℕ → Set ℝ := fun n ↦ {x : ℝ | 1 ≤ x ∧ f x ≤ (d n)⁻¹}
  let a : ℕ → ℝ := fun n ↦ sInf (S n)
  have hS_bdd (n : ℕ) : BddBelow (S n) := ⟨1, fun _ hx ↦ hx.1⟩
  have hS_ne : ∀ᶠ n in atTop, (S n).Nonempty := by
    filter_upwards [hd.eventually (eventually_gt_atTop (0 : ℝ))] with n hd_pos
    obtain ⟨x, hx1, hfx⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hf_zero.eventually (Iio_mem_nhds (inv_pos.mpr hd_pos)))).exists
    exact ⟨x, hx1, hfx.le⟩
  have ha_ge1 : ∀ᶠ n in atTop, 1 ≤ a n :=
    hS_ne.mono fun n hne ↦ le_csInf hne fun _ hx ↦ hx.1
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    let M' : ℝ := max M 1
    filter_upwards [hS_ne, hd.eventually (eventually_gt_atTop (0 : ℝ)),
      hd.eventually (eventually_gt_atTop (f M')⁻¹)] with n hne _ hd_inv
    have hinv_lt : (d n)⁻¹ < f M' := inv_lt_of_inv_lt₀ (hf_pos M') hd_inv
    have hle : M' ≤ a n := le_csInf hne fun x hx ↦ by
      by_contra! hlt
      exact hinv_lt.not_ge ((hf_anti hlt.le).trans hx.2)
    exact (le_max_left M 1).trans hle
  refine ⟨a, ha_top, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hcont : ContinuousAt (fun r : ℝ ↦ r ^ α) 1 := by fun_prop (disch := norm_num)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.tendsto.eventually (by rw [Real.one_rpow]; exact Metric.ball_mem_nhds (1 : ℝ) hε))
  let m : ℝ := min (δ / 2) (1 / 2)
  have hm_pos : 0 < m := lt_min (half_pos hδ_pos) (by norm_num)
  have hm_lt_δ : m < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let c : ℝ := 1 - m
  let C : ℝ := 1 + m
  have hc_pos : 0 < c := by dsimp [c, m]; linarith [min_le_right (δ / 2) (1 / 2)]
  have hc_lt : c < 1 := by dsimp [c]; linarith
  have hC_gt : 1 < C := by dsimp [C]; linarith
  have hc_ball : c ^ α ∈ Metric.ball (1 : ℝ) ε := by
    simpa [Metric.mem_ball] using hball (by
      rw [Metric.mem_ball, Real.dist_eq, show c - 1 = -m by dsimp [c]; ring, abs_neg,
        abs_of_pos hm_pos]
      exact hm_lt_δ)
  have hC_ball : C ^ α ∈ Metric.ball (1 : ℝ) ε := by
    simpa [Metric.mem_ball] using hball (by
      rw [Metric.mem_ball, Real.dist_eq, show C - 1 = m by dsimp [C]; ring, abs_of_pos hm_pos]
      exact hm_lt_δ)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc_ball hC_ball
  have hlim_c : Tendsto (fun n ↦ (f (c * a n) / f (a n))⁻¹) atTop (𝓝 (c ^ α)) := by
    have h := ((hf_rv.tendsto_div hc_pos).comp ha_top).inv₀
      (Real.rpow_pos_of_pos hc_pos (-α)).ne'
    rwa [← Real.rpow_neg hc_pos.le, neg_neg] at h
  have hlim_C : Tendsto (fun n ↦ (f (C * a n) / f (a n))⁻¹) atTop (𝓝 (C ^ α)) := by
    have h := ((hf_rv.tendsto_div (zero_lt_one.trans hC_gt)).comp ha_top).inv₀
      (Real.rpow_pos_of_pos (zero_lt_one.trans hC_gt) (-α)).ne'
    rwa [← Real.rpow_neg (zero_lt_one.trans hC_gt).le, neg_neg] at h
  filter_upwards [hS_ne, ha_ge1, hd.eventually (eventually_gt_atTop (0 : ℝ)),
    ha_top.eventually (eventually_ge_atTop c⁻¹),
    hlim_c.eventually (Ioi_mem_nhds (by linarith [hc_ball.1] : 1 - ε < c ^ α)),
    hlim_C.eventually (Iio_mem_nhds (by linarith [hC_ball.2] : C ^ α < 1 + ε))] with
    n hne ha1 hd_pos ha_cinv hlo hhi
  have ha_pos : 0 < a n := zero_lt_one.trans_le ha1
  obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt hne (lt_mul_of_one_lt_left ha_pos hC_gt)
  have hfCa_le : d n * f (C * a n) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((hf_anti hx_lt.le).trans hxS.2) hd_pos.le).trans_eq
      (mul_inv_cancel₀ hd_pos.ne')
  have hca_ge1 : 1 ≤ c * a n := (inv_le_iff_one_le_mul₀' hc_pos).mp ha_cinv
  have hnot : c * a n ∉ S n :=
    fun hmem ↦ (mul_lt_of_lt_one_left ha_pos hc_lt).not_ge (csInf_le (hS_bdd n) hmem)
  simp only [S, Set.mem_ofPred_eq, hca_ge1, true_and, not_le] at hnot
  have hfca_gt : 1 < d n * f (c * a n) := by
    simpa only [mul_inv_cancel₀ hd_pos.ne'] using mul_lt_mul_of_pos_left hnot hd_pos
  have hup : d n * f (a n) < 1 + ε := by
    have heq : d n * f (a n) = (d n * f (C * a n)) * (f (C * a n) / f (a n))⁻¹ := by
      field_simp [(hf_pos (C * a n)).ne', (hf_pos (a n)).ne']
    exact (heq ▸ mul_le_of_le_one_left (inv_nonneg.mpr
      (div_pos (hf_pos (C * a n)) (hf_pos (a n))).le) hfCa_le).trans_lt hhi
  have hdn : 1 - ε < d n * f (a n) := by
    have heq : d n * f (c * a n) = (d n * f (a n)) * (f (c * a n) / f (a n)) := by
      field_simp [(hf_pos (a n)).ne']
    exact hlo.trans ((inv_lt_iff_one_lt_mul₀
      (div_pos (hf_pos (c * a n)) (hf_pos (a n)))).mpr (heq ▸ hfca_gt))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_norming_mul_tail_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → ℝ} {α L : ℝ}
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α))
    (hbrei : Tendsto (fun x : ℝ ↦ P.real {ω | x < Y ω * Z ω} / P.real {ω | x < Z ω})
      atTop (𝓝 L))
    {d a : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (ha : Tendsto (fun n ↦ d n * P.real {ω | a n < Z ω}) atTop (𝓝 1))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ d n * P.real {ω | a n * x < Y ω * Z ω}) atTop (𝓝 (x ^ (-α) * L)) := by
  have hanti := antitone_rightTail P Z
  have hpos := antitone_pos_everywhere hanti hrv.eventually_pos
  obtain ⟨ha_top, htail⟩ := tendsto_mul_tail_of_isRegularlyVarying hanti hrv hd ha
  refine ((htail x hx).mul (hbrei.comp (ha_top.atTop_mul_const hx))).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [mul_assoc, mul_div_cancel₀ _ (hpos (a n * x)).ne']

/-- Norming-sequence corollary of Breiman's lemma: if `d n → +∞` and `d n * P(Z > a n) → 1`,
then for every `x > 0`,
`d n * P(Y * Z > a n * x) → x ^ (-α) * (𝔼[(Y⁺)^α] + ((1 - p) / p) * 𝔼[(Y⁻)^α])`. -/
theorem tendsto_norming_mul_tail_of_breiman {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) {α γ p : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ |Y ω| ^ γ) P)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α))
    (hp : p ∈ Set.Ioc 0 1)
    (hbal : Tendsto (fun x : ℝ ↦ P.real {ω | Z ω < -x} / P.real {ω | x < Z ω})
      atTop (𝓝 ((1 - p) / p)))
    {d a : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (ha : Tendsto (fun n ↦ d n * P.real {ω | a n < Z ω}) atTop (𝓝 1))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ d n * P.real {ω | a n * x < Y ω * Z ω}) atTop
      (𝓝 (x ^ (-α) *
        ((∫ ω, (max (Y ω) 0) ^ α ∂P) + ((1 - p) / p) * (∫ ω, (max (-Y ω) 0) ^ α ∂P)))) :=
  tendsto_norming_mul_tail_aux hrv
    (breiman_mul_tail_div hYZ hY hZ hα hαγ hYγ hrv hp hbal) hd ha hx

/-- Nonnegative norming-sequence corollary of Breiman's lemma: when `Y` and `Z` are a.e.
nonnegative, `d n * P(Y * Z > a n * x) → x ^ (-α) * 𝔼[Y^α]` for every `x > 0`. -/
theorem tendsto_norming_mul_tail_of_breiman_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ) (hYγ : Integrable (fun ω ↦ Y ω ^ γ) P)
    (hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z ω}) (-α))
    {d a : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (ha : Tendsto (fun n ↦ d n * P.real {ω | a n < Z ω}) atTop (𝓝 1))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ d n * P.real {ω | a n * x < Y ω * Z ω}) atTop
      (𝓝 (x ^ (-α) * ∫ ω, Y ω ^ α ∂P)) :=
  tendsto_norming_mul_tail_aux hrv
    (breiman_mul_tail_div_of_nonneg hYZ hY hZ hY0 hZ0 hα hαγ hYγ hrv) hd ha hx

end NormingSequences

/-! ### 5. Concrete Pareto Product Witnesses -/

section Witnesses

private lemma paretoMeasure_real_Ioi {x₀ α x : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (hx : x₀ ≤ x) :
    (paretoMeasure x₀ α).real {z : ℝ | x < z} = x₀ ^ α * x ^ (-α) := by
  have : IsProbabilityMeasure (paretoMeasure x₀ α) := isProbabilityMeasure_paretoMeasure hx₀ hα
  have hx_pos : 0 < x := hx₀.trans_le hx
  have hset : {z : ℝ | x < z} = (Set.Iic x)ᶜ := by ext z; simp
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq hx₀ hα, ite_eq_right (not_lt.mpr hx),
    sub_sub_cancel, Real.div_rpow hx₀.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]

/-- The right tail `x ↦ (paretoMeasure x₀ α).real {z | x < z}` of a valid Pareto law
(`x₀ > 0`, `α > 0`) is regularly varying of index `-α`. -/
theorem isRegularlyVarying_tail_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ (paretoMeasure x₀ α).real {z | x < z}) (-α) := by
  have hpow : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ x₀ ^ α * x ^ (-α)) (-α) := by
    simpa only [zero_add] using (Asymptotics.isSlowlyVarying_const
      (rpow_pos_of_pos hx₀ α)).isRegularlyVarying.mul (Asymptotics.isRegularlyVarying_rpow (-α))
  exact hpow.congr
    ((eventually_ge_atTop x₀).mono fun x hx ↦ (paretoMeasure_real_Ioi hx₀ hα hx).symm)

/-- Concrete Pareto product witness for Breiman's lemma: for independent `Y ~ paretoMeasure x₀ β`
and `Z ~ paretoMeasure z₀ α` (`0 < α < β`, `x₀ > 0`, `z₀ > 0`),
`x ^ α * P(Y * Z > x) → z₀ ^ α * (β * x₀ ^ α / (β - α))` as `x → +∞`. -/
theorem tendsto_rpow_mul_tail_prod_paretoMeasure {x₀ z₀ α β : ℝ}
    (hx₀ : 0 < x₀) (hz₀ : 0 < z₀) (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun x : ℝ ↦ x ^ α * ((paretoMeasure x₀ β).prod (paretoMeasure z₀ α)).real
        {ω | x < ω.1 * ω.2}) atTop (𝓝 (z₀ ^ α * (β * x₀ ^ α / (β - α)))) := by
  have hβ : 0 < β := hα.trans hαβ
  have : IsProbabilityMeasure (paretoMeasure x₀ β) := isProbabilityMeasure_paretoMeasure hx₀ hβ
  have : IsProbabilityMeasure (paretoMeasure z₀ α) := isProbabilityMeasure_paretoMeasure hz₀ hα
  let P : Measure (ℝ × ℝ) := (paretoMeasure x₀ β).prod (paretoMeasure z₀ α)
  let γ : ℝ := (α + β) / 2
  have hαγ : α < γ := by dsimp [γ]; linarith
  have hγβ : γ < β := by dsimp [γ]; linarith
  have hYZ : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have h1 := measurePreserving_fst (μ := paretoMeasure x₀ β) (ν := paretoMeasure z₀ α)
  have h2 := measurePreserving_snd (μ := paretoMeasure x₀ β) (ν := paretoMeasure z₀ α)
  have hY0 : ∀ᵐ ω ∂P, 0 ≤ ω.1 :=
    (h1.quasiMeasurePreserving.ae (TauCeti.Probability.ae_paretoMeasure_mem_Ici x₀ β)).mono
      fun _ h ↦ hx₀.le.trans h
  have hZ0 : ∀ᵐ ω ∂P, 0 ≤ ω.2 :=
    (h2.quasiMeasurePreserving.ae (TauCeti.Probability.ae_paretoMeasure_mem_Ici z₀ α)).mono
      fun _ h ↦ hz₀.le.trans h
  have hYγ : Integrable (fun ω : ℝ × ℝ ↦ ω.1 ^ γ) P :=
    h1.integrable_comp_of_integrable
      ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff hx₀ hβ γ).mpr hγβ)
  have hP_snd (x : ℝ) : P.real {ω | x < ω.2} = (paretoMeasure z₀ α).real {z | x < z} := by
    have hpre : {ω : ℝ × ℝ | x < ω.2} = Prod.snd ⁻¹' Set.Ioi x := rfl
    rw [measureReal_def, measureReal_def, hpre,
      h2.measure_preimage measurableSet_Ioi.nullMeasurableSet]
    rfl
  have hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < ω.2}) (-α) := by
    rw [show (fun x : ℝ ↦ P.real {ω | x < ω.2}) =
      fun x : ℝ ↦ (paretoMeasure z₀ α).real {z | x < z} from funext hP_snd]
    exact isRegularlyVarying_tail_paretoMeasure hz₀ hα
  have hbrei := breiman_mul_tail_div_of_nonneg hYZ measurable_fst.aemeasurable
    measurable_snd.aemeasurable hY0 hZ0 hα hαγ hYγ hrv
  have hint_val : ∫ ω : ℝ × ℝ, ω.1 ^ α ∂P = β * x₀ ^ α / (β - α) := by
    have hmap_int : ∫ y : ℝ, y ^ α ∂(P.map Prod.fst) = ∫ ω : ℝ × ℝ, ω.1 ^ α ∂P :=
      integral_map measurable_fst.aemeasurable (measurable_id.pow_const α).aestronglyMeasurable
    rw [← hmap_int, show P.map Prod.fst = paretoMeasure x₀ β from h1.map_eq]
    exact TauCeti.Probability.integral_rpow_paretoMeasure hx₀ hβ hαβ
  rw [hint_val] at hbrei
  have htail_lim : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < ω.2}) atTop (𝓝 (z₀ ^ α)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop z₀).mono fun x hx ↦ ?_)
    have hx_pos : 0 < x := hz₀.trans_le hx
    dsimp only
    rw [hP_snd, paretoMeasure_real_Ioi hz₀ hα hx, mul_left_comm, ← Real.rpow_add hx_pos,
      add_neg_cancel, Real.rpow_zero, mul_one]
  refine (htail_lim.mul hbrei).congr' ((eventually_ge_atTop z₀).mono fun x hx ↦ ?_)
  dsimp only
  have hx_pos : 0 < x := hz₀.trans_le hx
  have hpos : 0 < P.real {ω | x < ω.2} := by
    rw [hP_snd, paretoMeasure_real_Ioi hz₀ hα hx]
    exact mul_pos (rpow_pos_of_pos hz₀ α) (rpow_pos_of_pos hx_pos (-α))
  rw [mul_assoc, mul_div_cancel₀ _ hpos.ne']

/-- Two-sided balanced Pareto witness for Breiman's lemma with weight `p ∈ (0, 1)` and
sign-changing Pareto multiplier `Y ω = ω.1 - 2`. -/
theorem tendsto_mul_tail_div_balancedPareto {p α β : ℝ} (hp : p ∈ Set.Ioo 0 1) (hα : 0 < α)
    (hαβ : α < β) :
    let μ : Measure ℝ := ENNReal.ofReal p • paretoMeasure 1 α +
      ENNReal.ofReal (1 - p) • (paretoMeasure 1 α).map Neg.neg
    let P : Measure (ℝ × ℝ) := (paretoMeasure 1 β).prod μ
    Tendsto (fun x : ℝ ↦ P.real {ω | x < (ω.1 - 2) * ω.2} / P.real {ω | x < ω.2}) atTop
      (𝓝 ((∫ ω, (max (ω.1 - 2) 0) ^ α ∂P) +
        ((1 - p) / p) * (∫ ω, (max (-(ω.1 - 2)) 0) ^ α ∂P))) := by
  intro μ P
  have hβ : 0 < β := hα.trans hαβ
  have : IsProbabilityMeasure (paretoMeasure 1 β) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ,
      mul_one, mul_one, ← ENNReal.ofReal_add hp.1.le (sub_nonneg.mpr hp.2.le), add_sub_cancel,
      ENNReal.ofReal_one]⟩
  let γ : ℝ := (α + β) / 2
  have hαγ : α < γ := by dsimp [γ]; linarith
  have hγβ : γ < β := by dsimp [γ]; linarith
  have hYZ : IndepFun (fun ω : ℝ × ℝ ↦ ω.1 - 2) Prod.snd P :=
    (indepFun_prod measurable_id measurable_id).comp (measurable_id.sub_const 2) measurable_id
  have h1 := measurePreserving_fst (μ := paretoMeasure 1 β) (ν := μ)
  have h2 := measurePreserving_snd (μ := paretoMeasure 1 β) (ν := μ)
  have hYγ : Integrable (fun ω : ℝ × ℝ ↦ |ω.1 - 2| ^ γ) P := by
    have hint : Integrable (fun y : ℝ ↦ (3 : ℝ) ^ γ * y ^ γ) (paretoMeasure 1 β) :=
      ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hβ γ).mpr hγβ).const_mul _
    have hm : AEStronglyMeasurable (fun y : ℝ ↦ |y - 2| ^ γ) (paretoMeasure 1 β) :=
      ((continuous_abs.measurable.comp
        (measurable_id.sub_const 2)).pow_const γ).aestronglyMeasurable
    refine h1.integrable_comp_of_integrable (hint.mono' hm ?_)
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 β] with y hy
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) γ),
      ← Real.mul_rpow (by norm_num) (zero_le_one.trans hy)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (hα.trans hαγ).le
  have hneg_null (x : ℝ) (hx : 1 ≤ x) : paretoMeasure 1 α {z : ℝ | z < -x} = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_)
      (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α))
    simp only [Set.mem_ofPred_eq] at hz ⊢; linarith
  have hμ_right (x : ℝ) (hx : 1 ≤ x) : μ.real (Set.Ioi x) = p * x ^ (-α) := by
    have hmap0 : ((paretoMeasure 1 α).map Neg.neg) (Set.Ioi x) = 0 := by
      rw [Measure.map_apply measurable_neg measurableSet_Ioi]
      have hpre : Neg.neg ⁻¹' Set.Ioi x = {z : ℝ | z < -x} := by ext z; simp
      rw [hpre, hneg_null x hx]
    dsimp only [μ]
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hmap0,
      mul_zero, add_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1.le, ← measureReal_def]
    rw [show Set.Ioi x = {z : ℝ | x < z} from rfl, paretoMeasure_real_Ioi zero_lt_one hα hx,
      Real.one_rpow, one_mul]
  have hμ_left (x : ℝ) (hx : 1 ≤ x) : μ.real (Set.Iio (-x)) = (1 - p) * x ^ (-α) := by
    have hmap_eq : ((paretoMeasure 1 α).map Neg.neg) (Set.Iio (-x)) =
        paretoMeasure 1 α {z : ℝ | x < z} := by
      rw [Measure.map_apply measurable_neg measurableSet_Iio]
      congr 1; ext z; simp
    dsimp only [μ]
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      show paretoMeasure 1 α (Set.Iio (-x)) = 0 from hneg_null x hx, mul_zero, zero_add, hmap_eq,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), ← measureReal_def,
      paretoMeasure_real_Ioi zero_lt_one hα hx, Real.one_rpow, one_mul]
  have hP_snd (s : Set ℝ) (hs : MeasurableSet s) : P.real {ω | ω.2 ∈ s} = μ.real s := by
    have hpre : {ω : ℝ × ℝ | ω.2 ∈ s} = Prod.snd ⁻¹' s := rfl
    rw [measureReal_def, measureReal_def, hpre, h2.measure_preimage hs.nullMeasurableSet]
  have hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < ω.2}) (-α) := by
    have hpow : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ p * x ^ (-α)) (-α) := by
      simpa only [zero_add] using (Asymptotics.isSlowlyVarying_const
        hp.1).isRegularlyVarying.mul (Asymptotics.isRegularlyVarying_rpow (-α))
    refine hpow.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [show {ω : ℝ × ℝ | x < ω.2} = {ω : ℝ × ℝ | ω.2 ∈ Set.Ioi x} from rfl,
      hP_snd _ measurableSet_Ioi, hμ_right x hx]
  have hbal : Tendsto (fun x : ℝ ↦ P.real {ω | ω.2 < -x} / P.real {ω | x < ω.2})
      atTop (𝓝 ((1 - p) / p)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [show {ω : ℝ × ℝ | ω.2 < -x} = {ω : ℝ × ℝ | ω.2 ∈ Set.Iio (-x)} from rfl,
      show {ω : ℝ × ℝ | x < ω.2} = {ω : ℝ × ℝ | ω.2 ∈ Set.Ioi x} from rfl,
      hP_snd _ measurableSet_Iio, hP_snd _ measurableSet_Ioi, hμ_left x hx, hμ_right x hx,
      mul_div_mul_right _ _ (rpow_pos_of_pos (zero_lt_one.trans_le hx) (-α)).ne']
  exact breiman_mul_tail_div hYZ (measurable_fst.sub_const 2).aemeasurable
    measurable_snd.aemeasurable hα hαγ hYγ hrv ⟨hp.1, hp.2.le⟩ hbal

end Witnesses

end ProbabilityTheory
