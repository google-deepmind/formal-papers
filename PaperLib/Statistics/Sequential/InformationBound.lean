module

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Binary KL Divergence and the Wald–Hoeffding Sample-Size Lower Bound

This module develops `InformationTheory.binaryKLDiv`, its event data-processing inequality against
`InformationTheory.klDiv`, and the Wald–Hoeffding information
lower bound on the expected sample size of sequential procedures
, together with an active `[Nontrivial]` witness on
`ℕ → Bool`.

## Main declarations

- `InformationTheory.binaryKLDiv`, `InformationTheory.binaryKLDiv_eq_add_mul_klFun`,
  `InformationTheory.binaryKLDiv_nonneg`, `InformationTheory.binaryKLDiv_eq_zero_iff`,
  `InformationTheory.convexOn_binaryKLDiv_right`,
  `InformationTheory.ofReal_binaryKLDiv_measureReal_le_klDiv`,
  `InformationTheory.binaryKLDiv_measureReal_le_toReal_klDiv`.
- `ProbabilityTheory.binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv`,
  `ProbabilityTheory.binaryKLDiv_le_toReal_lintegral_mul_integral_llr`,
  `ProbabilityTheory.ofReal_binaryKLDiv_le_lintegral_mul_klDiv`,
  `ProbabilityTheory.div_toReal_klDiv_le_toReal_lintegral`,
  `ProbabilityTheory.exists_nontrivial_wald_hoeffding_witness`.

## References

* Yuling Yan, Gen Li, Yuxin Chen, Jianqing Fan, *Model-Based Reinforcement Learning for Offline
  Zero-Sum Markov Games*, arXiv:2206.04044 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Binary Kullback–Leibler divergence and event data-processing inequality -/
namespace InformationTheory

/-- The binary Kullback–Leibler divergence
`kl(p ‖ q) = p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))` for `p, q : ℝ`, representing the
KL divergence between Bernoulli laws of parameters `p ∈ [0, 1]` and `q ∈ (0, 1)` (agreeing with
`0 * log 0 = 0` at `p = 0` and `p = 1`). -/
noncomputable def binaryKLDiv (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Definitional formula for `binaryKLDiv`. -/
theorem binaryKLDiv_def (p q : ℝ) :
    binaryKLDiv p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := rfl

/-- Diagonal vanishing `binaryKLDiv q q = 0` for all `q : ℝ`. -/
@[simp, grind =]
theorem binaryKLDiv_self (q : ℝ) : binaryKLDiv q q = 0 := by
  by_cases hq0 : q = 0
  · simp [binaryKLDiv, hq0]
  · by_cases hq1 : q = 1
    · simp [binaryKLDiv, hq1]
    · simp [binaryKLDiv, div_self hq0, div_self (sub_ne_zero.mpr (Ne.symm hq1))]

/-- Evaluation of `binaryKLDiv` at `p = 0`. -/
@[simp, grind =]
theorem binaryKLDiv_zero_left (q : ℝ) : binaryKLDiv 0 q = -Real.log (1 - q) := by simp [binaryKLDiv]

/-- Evaluation of `binaryKLDiv` at `p = 1`. -/
@[simp, grind =]
theorem binaryKLDiv_one_left (q : ℝ) : binaryKLDiv 1 q = -Real.log q := by simp [binaryKLDiv]

/-- Complement symmetry `kl(1 - p ‖ 1 - q) = kl(p ‖ q)`. -/
theorem binaryKLDiv_one_sub (p q : ℝ) : binaryKLDiv (1 - p) (1 - q) = binaryKLDiv p q := by
  simp only [binaryKLDiv, sub_sub_cancel]; ring

private lemma mul_log_div_eq_sub {x y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hy]; ring)]

private lemma binaryKLDiv_eq_neg_binEntropy_sub (p : ℝ) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    binaryKLDiv p q = -Real.binEntropy p - p * Real.log q - (1 - p) * Real.log (1 - q) := by
  rw [binaryKLDiv, mul_log_div_eq_sub hq0, mul_log_div_eq_sub (sub_ne_zero.mpr (Ne.symm hq1)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

/-- Decomposition of `binaryKLDiv p q` as a `q`-weighted combination of `klFun` whenever
`q ≠ 0` and `q ≠ 1`. -/
theorem binaryKLDiv_eq_add_mul_klFun_of_ne (p : ℝ) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    binaryKLDiv p q = q * klFun (p / q) + (1 - q) * klFun ((1 - p) / (1 - q)) := by
  have hk1 : q * klFun (p / q) = p * Real.log (p / q) + q - p := by
    rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ p hq0]
  have hk2 : (1 - q) * klFun ((1 - p) / (1 - q)) =
      (1 - p) * Real.log ((1 - p) / (1 - q)) + (1 - q) - (1 - p) := by
    rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc,
      mul_div_cancel₀ (1 - p) (sub_ne_zero.mpr (Ne.symm hq1))]
  rw [hk1, hk2, binaryKLDiv]; ring

/-- Decomposition `kl(p ‖ q) = q * klFun (p / q) + (1 - q) * klFun ((1 - p) / (1 - q))` for
`q ∈ Set.Ioo 0 1`. -/
theorem binaryKLDiv_eq_add_mul_klFun (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    binaryKLDiv p q = q * klFun (p / q) + (1 - q) * klFun ((1 - p) / (1 - q)) :=
  binaryKLDiv_eq_add_mul_klFun_of_ne p hq.1.ne' hq.2.ne

/-- Nonnegativity of `binaryKLDiv p q` for `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`. -/
theorem binaryKLDiv_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ binaryKLDiv p q := by
  rw [binaryKLDiv_eq_add_mul_klFun p hq]
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  exact add_nonneg (mul_nonneg hq.1.le (klFun_nonneg (div_nonneg hp.1 hq.1.le)))
    (mul_nonneg hq1.le (klFun_nonneg (div_nonneg (sub_nonneg.mpr hp.2) hq1.le)))

/-- On `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`, `binaryKLDiv p q = 0` if and only if `p = q`. -/
theorem binaryKLDiv_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    binaryKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ binaryKLDiv_self q⟩
  rw [binaryKLDiv_eq_add_mul_klFun p hq] at h
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  have ht1 : 0 ≤ q * klFun (p / q) := mul_nonneg hq.1.le (klFun_nonneg (div_nonneg hp.1 hq.1.le))
  have ht2 : 0 ≤ (1 - q) * klFun ((1 - p) / (1 - q)) :=
    mul_nonneg hq1.le (klFun_nonneg (div_nonneg (sub_nonneg.mpr hp.2) hq1.le))
  have hkl0 : klFun (p / q) = 0 :=
    (mul_eq_zero.mp (by linarith : q * klFun (p / q) = 0)).resolve_left hq.1.ne'
  exact (div_eq_one_iff_eq hq.1.ne').mp ((klFun_eq_zero_iff (div_nonneg hp.1 hq.1.le)).mp hkl0)

/-- On `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`, `0 < binaryKLDiv p q` if and only if `p ≠ q`. -/
theorem binaryKLDiv_pos_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 < binaryKLDiv p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, and_iff_right (binaryKLDiv_nonneg hp hq), ne_comm]
  exact (binaryKLDiv_eq_zero_iff hp hq).not

/-- Joint continuity of `(p, q) ↦ binaryKLDiv p q` on `Set.univ ×ˢ Set.Ioo 0 1`. -/
theorem continuousOn_binaryKLDiv_prod :
    ContinuousOn (Function.uncurry binaryKLDiv) (Set.univ ×ˢ Set.Ioo 0 1) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 1
  have hlog1 : ContinuousOn (fun x : ℝ × ℝ ↦ Real.log x.2) S :=
    ContinuousOn.log continuousOn_snd fun _ hx ↦ hx.2.1.ne'
  have hlog2 : ContinuousOn (fun x : ℝ × ℝ ↦ Real.log (1 - x.2)) S :=
    ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_snd)
      fun _ hx ↦ (sub_pos.mpr hx.2.2).ne'
  have hg : ContinuousOn
      (fun x : ℝ × ℝ ↦ -Real.binEntropy x.1 - x.1 * Real.log x.2 - (1 - x.1) * Real.log (1 - x.2))
      S :=
    (((Real.binEntropy_continuous.comp continuous_fst).neg.continuousOn).sub
      (continuousOn_fst.mul hlog1)).sub
      (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_fst).mul hlog2)
  exact hg.congr fun x hx ↦ binaryKLDiv_eq_neg_binEntropy_sub x.1 hx.2.1.ne' hx.2.2.ne

/-- Filter limit rule for `binaryKLDiv`: if `f a → p` and `g a → q ∈ Set.Ioo 0 1`, then
`binaryKLDiv (f a) (g a) → binaryKLDiv p q`. -/
theorem tendsto_binaryKLDiv {α : Type*} {l : Filter α} {f g : α → ℝ} {p q : ℝ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 q)) (hq : q ∈ Set.Ioo 0 1) :
    Tendsto (fun a ↦ binaryKLDiv (f a) (g a)) l (𝓝 (binaryKLDiv p q)) :=
  (continuousOn_binaryKLDiv_prod.continuousAt
    (prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds hq.1 hq.2))).tendsto.comp (hf.prodMk_nhds hg)

/-- For every `p : ℝ`, `q ↦ binaryKLDiv p q` is continuous on `Set.Ioo 0 1`. -/
theorem continuousOn_binaryKLDiv_right (p : ℝ) : ContinuousOn (binaryKLDiv p) (Set.Ioo 0 1) :=
  continuousOn_binaryKLDiv_prod.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hq ↦ ⟨trivial, hq⟩

/-- Convexity of `q ↦ binaryKLDiv p q` on `Set.Ioo 0 1` for `p ∈ Set.Icc 0 1`. -/
theorem convexOn_binaryKLDiv_right {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ConvexOn ℝ (Set.Ioo 0 1) (binaryKLDiv p) := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Set.Ioo 0 1 := (convex_Ioo 0 1) hx hy ha hb hab
  have hlog1 : -(Real.log (a * x + b * y)) ≤ a * (-Real.log x) + b * (-Real.log y) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 0 < x from hx.1) (show 0 < y from hy.1)
      ha hb hab
    simp only [smul_eq_mul] at h; linarith
  have hlog2 : -(Real.log (1 - (a * x + b * y))) ≤
      a * (-Real.log (1 - x)) + b * (-Real.log (1 - y)) := by
    have hlin : 1 - (a * x + b * y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]; linarith
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
    rw [← hlin] at h; simp only [smul_eq_mul] at h; linarith
  rw [binaryKLDiv_eq_neg_binEntropy_sub p hxy.1.ne' hxy.2.ne,
    binaryKLDiv_eq_neg_binEntropy_sub p hx.1.ne' hx.2.ne,
    binaryKLDiv_eq_neg_binEntropy_sub p hy.1.ne' hy.2.ne]
  simp only [smul_eq_mul]
  have hmul1 := mul_le_mul_of_nonneg_left hlog1 hp.1
  have hmul2 := mul_le_mul_of_nonneg_left hlog2 (sub_nonneg.mpr hp.2)
  have hconst : (a + b) * (-Real.binEntropy p) = -Real.binEntropy p := by rw [hab, one_mul]
  linarith [show a * (-Real.binEntropy p - p * Real.log x - (1 - p) * Real.log (1 - x)) +
    b * (-Real.binEntropy p - p * Real.log y - (1 - p) * Real.log (1 - y)) =
    (a + b) * (-Real.binEntropy p) + p * (a * (-Real.log x) + b * (-Real.log y)) +
    (1 - p) * (a * (-Real.log (1 - x)) + b * (-Real.log (1 - y))) by ring]

/-- Interval-endpoint bound in the second argument: for `p ∈ Set.Icc 0 1` and
`0 < q₁ ≤ q ≤ q₂ < 1`, `binaryKLDiv p q ≤ max (binaryKLDiv p q₁) (binaryKLDiv p q₂)`. -/
theorem binaryKLDiv_le_max_right {p q q₁ q₂ : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq₁ : 0 < q₁) (hle₁ : q₁ ≤ q) (hle₂ : q ≤ q₂) (hq₂ : q₂ < 1) :
    binaryKLDiv p q ≤ max (binaryKLDiv p q₁) (binaryKLDiv p q₂) :=
  (convexOn_binaryKLDiv_right hp).le_max_of_mem_Icc
    ⟨hq₁, (hle₁.trans hle₂).trans_lt hq₂⟩ ⟨hq₁.trans_le (hle₁.trans hle₂), hq₂⟩ ⟨hle₁, hle₂⟩

private lemma measureReal_compl_prob {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {E : Set Ω} (hE : MeasurableSet E) : ν.real Eᶜ = 1 - ν.real E := by
  linarith [show ν.real E + ν.real Eᶜ = 1 by
    rw [← measureReal_union disjoint_compl_right hE.compl, Set.union_compl_self, probReal_univ]]

private lemma mul_klFun_div_le_setIntegral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {g : Ω → ℝ} {S : Set Ω} (hS_pos : 0 < ν.real S)
    (hg_nn : ∀ᵐ ω ∂ν, 0 ≤ g ω) (hg_int : Integrable g ν)
    (hkl_int : Integrable (fun ω ↦ klFun (g ω)) ν) :
    ν.real S * klFun ((∫ ω in S, g ω ∂ν) / ν.real S) ≤ ∫ ω in S, klFun (g ω) ∂ν := by
  have hS0 : ν S ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hS_pos
  have hj := convexOn_klFun.map_set_average_le continuous_klFun.continuousOn isClosed_Ici
    hS0 (measure_ne_top ν S) (ae_restrict_of_ae hg_nn) hg_int.integrableOn hkl_int.integrableOn
  rwa [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div,
    le_div_iff₀ hS_pos, mul_comm] at hj

/-- Event-partition Jensen inequality for `klFun`: if `g` is `ν`-a.e. nonnegative with
`∫ ω, g ω ∂ν = 1` on a probability space `(Ω, ν)` and `klFun ∘ g` is `ν`-integrable, then for any
measurable event `E` with `ν.real E ∈ Set.Ioo 0 1`,
`binaryKLDiv (∫ ω in E, g ω ∂ν) (ν.real E) ≤ ∫ ω, klFun (g ω) ∂ν`. -/
theorem binaryKLDiv_setIntegral_le_integral_klFun {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ} {E : Set Ω}
    (hg_nn : ∀ᵐ ω ∂ν, 0 ≤ g ω) (hg_int : Integrable g ν) (hg_one : ∫ ω, g ω ∂ν = 1)
    (hkl_int : Integrable (fun ω ↦ klFun (g ω)) ν) (hE : MeasurableSet E)
    (hq : ν.real E ∈ Set.Ioo 0 1) :
    binaryKLDiv (∫ ω in E, g ω ∂ν) (ν.real E) ≤ ∫ ω, klFun (g ω) ∂ν := by
  have hEc_meas := measureReal_compl_prob ν hE
  have hEc_int : ∫ ω in Eᶜ, g ω ∂ν = 1 - ∫ ω in E, g ω ∂ν := by
    linarith [integral_add_compl hE hg_int]
  have h1 := mul_klFun_div_le_setIntegral hq.1 hg_nn hg_int hkl_int
  have h2 := mul_klFun_div_le_setIntegral (hEc_meas.symm ▸ sub_pos.mpr hq.2) hg_nn hg_int hkl_int
  rw [hEc_meas, hEc_int] at h2
  rw [binaryKLDiv_eq_add_mul_klFun _ hq, ← integral_add_compl hE hkl_int]
  exact add_le_add h1 h2

/-- **Event data-processing inequality (`ℝ≥0∞` form).** For any probability measures `μ, ν` on
`Ω` and any measurable event `E` with `ν.real E ∈ Set.Ioo 0 1`,
`ENNReal.ofReal (binaryKLDiv (μ.real E) (ν.real E)) ≤ klDiv μ ν` without requiring `μ ≪ ν` or
finiteness of `klDiv μ ν`. -/
theorem ofReal_binaryKLDiv_measureReal_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {E : Set Ω}
    (hE : MeasurableSet E) (hq : ν.real E ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (binaryKLDiv (μ.real E) (ν.real E)) ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  swap; · rw [klDiv_of_not_ac hμν]; exact le_top
  by_cases h_int : Integrable (llr μ ν) μ
  swap; · rw [klDiv_of_not_integrable h_int]; exact le_top
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hμν h_int)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [toReal_klDiv_eq_integral_klFun hμν, ← Measure.setIntegral_toReal_rnDeriv hμν E]
  refine binaryKLDiv_setIntegral_le_integral_klFun
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) Measure.integrable_toReal_rnDeriv ?_
    ((integrable_klFun_rnDeriv_iff hμν).mpr h_int) hE hq
  rw [Measure.integral_toReal_rnDeriv hμν, probReal_univ]

/-- **Event data-processing inequality (`ℝ` form).** For probability measures `μ, ν` with
`klDiv μ ν ≠ ⊤` and any measurable event `E` with `ν.real E ∈ Set.Ioo 0 1`,
`binaryKLDiv (μ.real E) (ν.real E) ≤ (klDiv μ ν).toReal`. -/
theorem binaryKLDiv_measureReal_le_toReal_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {E : Set Ω}
    (hE : MeasurableSet E) (hq : ν.real E ∈ Set.Ioo 0 1) (h_kl : klDiv μ ν ≠ ⊤) :
    binaryKLDiv (μ.real E) (ν.real E) ≤ (klDiv μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h_kl).mp (ofReal_binaryKLDiv_measureReal_le_klDiv hE hq)

end InformationTheory

/-! ### Wald–Hoeffding information lower bound on expected sample size -/
namespace ProbabilityTheory
open InformationTheory

section MeasureTrimHelpers
private lemma prefixFiltration_succ_eq_sup {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [m𝓧 : MeasurableSpace 𝓧] (X : ℕ → Ω → 𝓧) (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    prefixFiltration X hX (n + 1) =
      prefixFiltration X hX n ⊔ MeasurableSpace.comap (X n) m𝓧 := by
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_)
    (sup_le ((prefixFiltration X hX).mono (Nat.le_succ n))
      (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl))
  exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
    (fun hlt ↦ le_sup_of_le_left (le_iSup₂_of_le k hlt le_rfl)) (fun h ↦ h ▸ le_sup_right)

private lemma trim_sup_eq_of_inter_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hfin : μ Set.univ ≠ ⊤)
    (hinter : ∀ A B : Set Ω, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      μ (A ∩ B) = ν (A ∩ B)) :
    μ.trim (sup_le hm₁ hm₂ : m₁ ⊔ m₂ ≤ mΩ) = ν.trim (sup_le hm₁ hm₂ : m₁ ⊔ m₂ ≤ mΩ) := by
  let hm : m₁ ⊔ m₂ ≤ mΩ := sup_le hm₁ hm₂
  let C : Set (Set Ω) := {S | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ S = A ∩ B}
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le (fun A hA ↦ ?_) (fun B hB ↦ ?_)) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, @MeasurableSet.univ _ m₂, (Set.inter_univ A).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, @MeasurableSet.univ _ m₁, hB, (Set.univ_inter B).symm⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (@le_sup_left _ _ m₁ m₂ A hA).inter (@le_sup_right _ _ m₁ m₂ B hB)
  have hpi : IsPiSystem C := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂,
      by ext ω; simp only [Set.mem_inter_iff]; tauto⟩
  have htrim_fin : IsFiniteMeasure (μ.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ (m₁ ⊔ m₂))]; exact hfin.lt_top⟩
  refine @ext_of_generate_finite Ω (m₁ ⊔ m₂) (μ.trim hm) (ν.trim hm) C hgen hpi htrim_fin ?_ ?_
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    have hAB := (@le_sup_left _ _ m₁ m₂ A hA).inter (@le_sup_right _ _ m₁ m₂ B hB)
    rw [trim_measurableSet_eq hm hAB, trim_measurableSet_eq hm hAB]; exact hinter A B hA hB
  · rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ (m₁ ⊔ m₂)),
      trim_measurableSet_eq hm (@MeasurableSet.univ _ (m₁ ⊔ m₂)), ← Set.univ_inter Set.univ]
    exact hinter Set.univ Set.univ (@MeasurableSet.univ _ m₁) (@MeasurableSet.univ _ m₂)

private lemma trim_iSup_filtration_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (heq : ∀ n : ℕ, μ.trim (ℱ.le n) = ν.trim (ℱ.le n)) :
    μ.trim (iSup_le ℱ.le) = ν.trim (iSup_le ℱ.le) := by
  let hm : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  let C : Set (Set Ω) := {S | ∃ n : ℕ, MeasurableSet[ℱ n] S}
  have hgen : (⨆ n, ℱ n) = MeasurableSpace.generateFrom C :=
    le_antisymm (iSup_le fun n S hS ↦ MeasurableSpace.measurableSet_generateFrom ⟨n, hS⟩)
      (MeasurableSpace.generateFrom_le fun S ⟨n, hS⟩ ↦ le_iSup ℱ n S hS)
  have hpi : IsPiSystem C := fun _ ⟨i, hS₁⟩ _ ⟨j, hS₂⟩ _ ↦
    ⟨max i j, (ℱ.mono (le_max_left i j) _ hS₁).inter (ℱ.mono (le_max_right i j) _ hS₂)⟩
  refine @ext_of_generate_finite Ω (⨆ n, ℱ n) (μ.trim hm) (ν.trim hm) C hgen hpi inferInstance ?_ ?_
  · rintro S ⟨n, hS⟩
    have hS' : MeasurableSet[⨆ k, ℱ k] S := le_iSup ℱ n S hS
    rw [trim_measurableSet_eq hm hS', trim_measurableSet_eq hm hS',
      ← trim_measurableSet_eq (ℱ.le n) hS, ← trim_measurableSet_eq (ℱ.le n) hS, heq n]
  · rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ (⨆ k, ℱ k)),
      trim_measurableSet_eq hm (@MeasurableSet.univ _ (⨆ k, ℱ k)),
      ← trim_measurableSet_eq (ℱ.le 0) (@MeasurableSet.univ _ (ℱ 0)),
      ← trim_measurableSet_eq (ℱ.le 0) (@MeasurableSet.univ _ (ℱ 0)), heq 0]

private lemma setIntegral_stoppedValue_min_const {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (N : ℕ)
    {Q : Measure Ω} {u : ℕ → Ω → ℝ} (hu : Integrable (stoppedValue u (fun ω ↦ min (τ ω) N)) Q)
    {H : Set Ω} (hH : MeasurableSet[(hτ.min_const N).measurableSpace] H) :
    ∫ ω in H, stoppedValue u (fun ω' ↦ min (τ ω') N) ω ∂Q =
      ∑ k ∈ Finset.range (N + 1),
        ∫ ω in H ∩ {ω | min (τ ω) (N : WithTop ℕ) = (k : WithTop ℕ)}, u k ω ∂Q := by
  let τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) N
  have hτN : IsStoppingTime ℱ τN := hτ.min_const N
  have hHk_amb : ∀ k : ℕ, MeasurableSet (H ∩ {ω | τN ω = (k : WithTop ℕ)}) := fun k ↦
    ℱ.le k _ ((hτN.measurableSet_inter_eq_iff H k).mp (hH.inter (hτN.measurableSet_eq' k)))
  have hunion : (⋃ k ∈ Finset.range (N + 1), (H ∩ {ω | τN ω = (k : WithTop ℕ)})) = H := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, hωH, _⟩ ↦ hωH, fun hωH ↦ ?_⟩
    have hlt_top : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    cases hmin : τN ω with
    | top => exact absurd hmin hlt_top
    | coe k =>
      exact ⟨k, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hmin ▸ min_le_right (τ ω) _)), hωH, rfl⟩
  have hdisj : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint
      (fun k : ℕ ↦ H ∩ {ω | τN ω = (k : WithTop ℕ)}) :=
    fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hωi hωj ↦
      hij (WithTop.coe_inj.mp (hωi.2.symm.trans hωj.2))
  conv_lhs => rw [← hunion]
  rw [integral_biUnion_finset (Finset.range (N + 1)) (fun k _ ↦ hHk_amb k) hdisj
    (fun _ _ ↦ hu.integrableOn)]
  refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun (hHk_amb k) fun ω hω ↦ ?_
  change u (τN ω).untopA ω = u k ω; rw [hω.2]; rfl

private lemma stopped_trunc_limits {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {D : Set Ω}
    (hD : MeasurableSet[hτ.measurableSpace] D) :
    (∀ N, MeasurableSet[(hτ.min_const N).measurableSpace] (D ∩ {ω | τ ω ≤ (N : WithTop ℕ)})) ∧
    (∀ N, MeasurableSet[(hτ.min_const N).measurableSpace] (D ∪ {ω | (N : WithTop ℕ) < τ ω})) ∧
    (∀ (Q : Measure Ω) [IsFiniteMeasure Q],
      Tendsto (fun N : ℕ ↦ Q.real (D ∩ {ω | τ ω ≤ (N : WithTop ℕ)}))
        atTop (𝓝 (Q.real (D ∩ {ω | τ ω ≠ ⊤})))) ∧
    (∀ (Q : Measure Ω) [IsFiniteMeasure Q],
      Tendsto (fun N : ℕ ↦ Q.real (D ∪ {ω | (N : WithTop ℕ) < τ ω}))
        atTop (𝓝 (Q.real (D ∪ {ω | τ ω = ⊤})))) := by
  let DN : ℕ → Set Ω := fun N ↦ D ∩ {ω | τ ω ≤ (N : WithTop ℕ)}
  let EN : ℕ → Set Ω := fun N ↦ D ∪ {ω | (N : WithTop ℕ) < τ ω}
  have hDN_stop : ∀ N, MeasurableSet[(hτ.min_const N).measurableSpace] (DN N) := fun N ↦
    (hτ.measurableSet_inter_le_const_iff D N).mp (hD.inter (hτ.measurableSet_le' N))
  have hEN_stop : ∀ N, MeasurableSet[(hτ.min_const N).measurableSpace] (EN N) := fun N ↦ by
    have hle_N : MeasurableSet[(hτ.min_const N).measurableSpace] {ω | τ ω ≤ (N : WithTop ℕ)} :=
      (hτ.measurableSet_min_const_iff _).mpr ⟨hτ.measurableSet_le' N, hτ N⟩
    have heq : EN N = DN N ∪ {ω | τ ω ≤ (N : WithTop ℕ)}ᶜ := by
      ext ω; simp only [EN, DN, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_le]
      rcases le_or_gt (τ ω) (N : WithTop ℕ) with hle | hgt <;> [simp [hle]; simp [hgt]]
    exact heq ▸ (hDN_stop N).union hle_N.compl
  have hDN_mono : Monotone DN := fun _ _ hij _ hω ↦
    ⟨hω.1, hω.2.trans (WithTop.coe_le_coe.mpr hij)⟩
  have hEN_anti : Antitone EN := fun _ _ hij _ hω ↦
    hω.imp_right fun hgt ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hij) hgt
  have hDN_union : (⋃ N : ℕ, DN N) = D ∩ {ω | τ ω ≠ ⊤} := by
    ext ω; simp only [DN, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hωD, hle⟩ ↦ ⟨hωD, ne_top_of_le_ne_top WithTop.coe_ne_top hle⟩, ?_⟩
    rintro ⟨hωD, hfin⟩; cases hτw : τ ω with
    | top => exact absurd hτw hfin
    | coe k => exact ⟨k, hωD, le_rfl⟩
  have hEN_inter : (⋂ N : ℕ, EN N) = D ∪ {ω | τ ω = ⊤} := by
    ext ω; simp only [EN, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h N ↦ h.imp_right fun htop ↦ by rw [htop]; exact WithTop.coe_lt_top N⟩
    by_cases hωD : ω ∈ D
    · exact Or.inl hωD
    · cases hτw : τ ω with
      | top => exact Or.inr rfl
      | coe k =>
        exact (h k).elim (fun hkD ↦ absurd hkD hωD) fun hlt ↦ absurd (hτw ▸ hlt) (lt_irrefl _)
  refine ⟨hDN_stop, hEN_stop, fun Q _ ↦ ?_, fun Q _ ↦ ?_⟩
  · rw [← hDN_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp (tendsto_measure_iUnion_atTop hDN_mono)
  · rw [← hEN_inter]
    exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
      (tendsto_measure_iInter_atTop
        (fun N ↦ ((hτ.min_const N).measurableSpace_le _ (hEN_stop N)).nullMeasurableSet)
        hEN_anti ⟨0, measure_ne_top Q _⟩)
end MeasureTrimHelpers

section ProdRNDerivAlgebra
variable {Ω 𝓧 : Type*} [MeasurableSpace 𝓧]
private noncomputable def prodRNDeriv (μ₀ μ₁ : Measure 𝓧) (X : ℕ → Ω → 𝓧) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range n, (μ₀.rnDeriv μ₁ (X k ω)).toReal

private lemma prodRNDeriv_zero (μ₀ μ₁ : Measure 𝓧) (X : ℕ → Ω → 𝓧) (ω : Ω) :
    prodRNDeriv μ₀ μ₁ X 0 ω = 1 := by simp [prodRNDeriv]

private lemma prodRNDeriv_succ (μ₀ μ₁ : Measure 𝓧) (X : ℕ → Ω → 𝓧) (n : ℕ) (ω : Ω) :
    prodRNDeriv μ₀ μ₁ X (n + 1) ω =
      prodRNDeriv μ₀ μ₁ X n ω * (μ₀.rnDeriv μ₁ (X n ω)).toReal :=
  Finset.prod_range_succ (fun k ↦ (μ₀.rnDeriv μ₁ (X k ω)).toReal) n

private lemma prodRNDeriv_nonneg (μ₀ μ₁ : Measure 𝓧) (X : ℕ → Ω → 𝓧) (n : ℕ) (ω : Ω) :
    0 ≤ prodRNDeriv μ₀ μ₁ X n ω := Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma prodRNDeriv_mul_log_eq (μ₀ μ₁ : Measure 𝓧) (X : ℕ → Ω → 𝓧) (n : ℕ) (ω : Ω) :
    prodRNDeriv μ₀ μ₁ X n ω * Real.log (prodRNDeriv μ₀ μ₁ X n ω) =
      prodRNDeriv μ₀ μ₁ X n ω * partialSumProcess (fun j ω' ↦ llr μ₀ μ₁ (X j ω')) n ω := by
  by_cases h0 : prodRNDeriv μ₀ μ₁ X n ω = 0
  · simp [h0]
  · congr 1
    rw [prodRNDeriv, partialSumProcess_def,
      Real.log_prod fun k hk ↦ (Finset.prod_ne_zero_iff.mp h0) k hk]; rfl
end ProdRNDerivAlgebra

section WaldHoeffdingDensity
variable {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
private lemma measurable_prodRNDeriv_prefix (μ₀ μ₁ : Measure 𝓧) {X : ℕ → Ω → 𝓧}
    (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable[prefixFiltration X hX n] (prodRNDeriv μ₀ μ₁ X n) := by
  induction n with
  | zero => rw [funext (prodRNDeriv_zero μ₀ μ₁ X)]; exact measurable_const
  | succ n ih =>
    rw [funext (prodRNDeriv_succ μ₀ μ₁ X n)]
    exact (ih.mono ((prefixFiltration X hX).mono (Nat.le_succ n)) le_rfl).mul
      ((Measure.measurable_rnDeriv μ₀ μ₁).ennreal_toReal.comp
        (measurable_prefixFiltration_succ X hX n))
variable {μ₀ μ₁ : Measure 𝓧} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
  {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {X : ℕ → Ω → 𝓧}
private lemma withDensity_prodRNDeriv_trim_eq (h_ac : μ₀ ≪ μ₁) (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ k, P₀.map (X k) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ k, P₁.map (X k) = μ₁) (n : ℕ) :
    (P₁.withDensity (fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₁ X n ω))).trim
        ((prefixFiltration X hX).le n) = P₀.trim ((prefixFiltration X hX).le n) := by
  let ℱ := prefixFiltration X hX
  induction n with
  | zero =>
    have h1 : (fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₁ X 0 ω)) = 1 :=
      funext fun _ ↦ by simp [prodRNDeriv_zero]
    rw [h1, withDensity_one]
    refine @Measure.ext Ω (ℱ 0) _ _ fun S hS ↦ ?_
    rw [trim_measurableSet_eq (ℱ.le 0) hS, trim_measurableSet_eq (ℱ.le 0) hS]
    change MeasurableSet[prefixFiltration X hX 0] S at hS; rw [prefixFiltration_zero] at hS
    rcases MeasurableSpace.measurableSet_bot_iff.mp hS with rfl | rfl <;> simp
  | succ n ih =>
    have hstep_lint : ∀ {S : Set 𝓧}, MeasurableSet S →
        ∫⁻ ω in X n ⁻¹' S, ENNReal.ofReal ((μ₀.rnDeriv μ₁ (X n ω)).toReal) ∂P₁ =
          P₀ (X n ⁻¹' S) := fun {S} hS ↦ by
      have hmeas_g : Measurable (fun x ↦ ENNReal.ofReal ((μ₀.rnDeriv μ₁ x).toReal)) :=
        ENNReal.measurable_ofReal.comp (Measure.measurable_rnDeriv μ₀ μ₁).ennreal_toReal
      have hind_comp : (X n ⁻¹' S).indicator
          (fun ω ↦ ENNReal.ofReal ((μ₀.rnDeriv μ₁ (X n ω)).toReal)) =
          fun ω ↦ (S.indicator fun x ↦ ENNReal.ofReal ((μ₀.rnDeriv μ₁ x).toReal)) (X n ω) := by
        ext ω; by_cases hω : X n ω ∈ S <;> simp [hω]
      rw [← lintegral_indicator ((hX n) hS), hind_comp,
        ← lintegral_map (hmeas_g.indicator hS) (hX n), hmap₁ n, lintegral_indicator hS]
      have hae : ∀ᵐ x ∂μ₁.restrict S,
          ENNReal.ofReal ((μ₀.rnDeriv μ₁ x).toReal) = μ₀.rnDeriv μ₁ x := by
        filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top μ₀ μ₁)] with x hx
          using ENNReal.ofReal_toReal hx.ne
      rw [lintegral_congr_ae hae, Measure.setLIntegral_rnDeriv h_ac S, ← hmap₀ n,
        Measure.map_apply (hX n) hS]
    have hinter : ∀ A B : Set Ω, MeasurableSet[ℱ n] A →
        MeasurableSet[MeasurableSpace.comap (X n) m𝓧] B →
        (P₁.withDensity (fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₁ X (n + 1) ω))) (A ∩ B) =
          P₀ (A ∩ B) := by
      rintro A B hA ⟨S, hS, rfl⟩
      have hA_amb : MeasurableSet A := ℱ.le n A hA
      have hB_amb : MeasurableSet (X n ⁻¹' S) := (hX n) hS
      rw [withDensity_apply _ (hA_amb.inter hB_amb), ← lintegral_indicator (hA_amb.inter hB_amb)]
      let φ₁ : Ω → ℝ≥0∞ := A.indicator fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₁ X n ω)
      let φ₂ : Ω → ℝ≥0∞ :=
        (X n ⁻¹' S).indicator fun ω ↦ ENNReal.ofReal ((μ₀.rnDeriv μ₁ (X n ω)).toReal)
      have hprod_eq : (A ∩ X n ⁻¹' S).indicator
          (fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₁ X (n + 1) ω)) = fun ω ↦ φ₁ ω * φ₂ ω := by
        ext ω; by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ X n ⁻¹' S <;>
          simp [φ₁, φ₂, hωA, hωB, prodRNDeriv_succ,
            ENNReal.ofReal_mul (prodRNDeriv_nonneg μ₀ μ₁ X n ω)]
      have hφ₁_meas : Measurable[ℱ n] φ₁ :=
        (ENNReal.measurable_ofReal.comp (measurable_prodRNDeriv_prefix μ₀ μ₁ hX n)).indicator hA
      have hφ₂_meas : Measurable[MeasurableSpace.comap (X n) m𝓧] φ₂ :=
        (ENNReal.measurable_ofReal.comp ((Measure.measurable_rnDeriv μ₀ μ₁).ennreal_toReal.comp
          (comap_measurable (X n)))).indicator ⟨S, hS, rfl⟩
      rw [hprod_eq, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (ℱ.le n) (hX n).comap_le (hindep₁.indep_prefixFiltration hX n) hφ₁_meas hφ₂_meas]
      have hφ₁_int : ∫⁻ ω, φ₁ ω ∂P₁ = P₀ A := by
        dsimp [φ₁]; rw [lintegral_indicator hA_amb, ← withDensity_apply _ hA_amb,
          ← trim_measurableSet_eq (ℱ.le n) hA, ih, trim_measurableSet_eq (ℱ.le n) hA]
      have hφ₂_int : ∫⁻ ω, φ₂ ω ∂P₁ = P₀ (X n ⁻¹' S) := by
        dsimp [φ₂]; rw [lintegral_indicator hB_amb, hstep_lint hS]
      rw [hφ₁_int, hφ₂_int, ← (Indep_iff _ _ P₀).mp (hindep₀.indep_prefixFiltration hX n) A
        (X n ⁻¹' S) hA ⟨S, hS, rfl⟩]
    have huniv :
        (P₁.withDensity (fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₁ X (n + 1) ω))) Set.univ ≠ ⊤ := by
      rw [← Set.univ_inter Set.univ, hinter Set.univ Set.univ (@MeasurableSet.univ _ (ℱ n))
        ⟨Set.univ, MeasurableSet.univ, Set.preimage_univ⟩, Set.univ_inter]
      exact measure_ne_top P₀ Set.univ
    have hsup := trim_sup_eq_of_inter_eq (ℱ.le n) (hX n).comap_le huniv hinter
    have hm_sup : ℱ n ⊔ MeasurableSpace.comap (X n) m𝓧 ≤ mΩ := sup_le (ℱ.le n) (hX n).comap_le
    refine @Measure.ext Ω (ℱ (n + 1)) _ _ fun S hS ↦ ?_
    have hS' : MeasurableSet[ℱ n ⊔ MeasurableSpace.comap (X n) m𝓧] S :=
      prefixFiltration_succ_eq_sup X hX n ▸ hS
    rw [trim_measurableSet_eq (ℱ.le (n + 1)) hS, trim_measurableSet_eq (ℱ.le (n + 1)) hS,
      ← trim_measurableSet_eq hm_sup hS', hsup, trim_measurableSet_eq hm_sup hS']

private lemma integrable_and_setIntegral_mul_prodRNDeriv (h_ac : μ₀ ≪ μ₁)
    (hX : ∀ k, Measurable (X k)) (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ k, P₀.map (X k) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ k, P₁.map (X k) = μ₁) {n : ℕ} {h : Ω → ℝ}
    (hh_meas : Measurable[prefixFiltration X hX n] h) (hh_int : Integrable h P₀) :
    Integrable (fun ω ↦ prodRNDeriv μ₀ μ₁ X n ω * h ω) P₁ ∧
      ∀ {F : Set Ω}, MeasurableSet[prefixFiltration X hX n] F →
        ∫ ω in F, prodRNDeriv μ₀ μ₁ X n ω * h ω ∂P₁ = ∫ ω in F, h ω ∂P₀ := by
  let ℱ := prefixFiltration X hX
  let φ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₁ X n ω)
  have hφ_meas : Measurable φ :=
    ENNReal.measurable_ofReal.comp ((measurable_prodRNDeriv_prefix μ₀ μ₁ hX n).mono (ℱ.le n) le_rfl)
  have hφ_lt : ∀ᵐ ω ∂P₁, φ ω < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have htrim_eq := withDensity_prodRNDeriv_trim_eq h_ac hX hindep₀ hmap₀ hindep₁ hmap₁ n
  have hgen : ∀ {g : Ω → ℝ}, Measurable[ℱ n] g → Integrable g P₀ →
      Integrable (fun ω ↦ prodRNDeriv μ₀ μ₁ X n ω * g ω) P₁ ∧
        ∫ ω, prodRNDeriv μ₀ μ₁ X n ω * g ω ∂P₁ = ∫ ω, g ω ∂P₀ := fun {g} hg_meas hg_int ↦ by
    have hg_wd : Integrable g (P₁.withDensity φ) := integrable_of_integrable_trim (ℱ.le n)
      (htrim_eq.symm ▸ hg_int.trim (ℱ.le n) hg_meas.stronglyMeasurable)
    refine ⟨((integrable_withDensity_iff hφ_meas hφ_lt (g := g)).mp hg_wd).congr
      (ae_of_all _ fun ω ↦ by
        simp [φ, ENNReal.toReal_ofReal (prodRNDeriv_nonneg μ₀ μ₁ X n ω), mul_comm]), ?_⟩
    have heq_fn : (fun ω ↦ prodRNDeriv μ₀ μ₁ X n ω * g ω) = fun ω ↦ (φ ω).toReal • g ω :=
      funext fun ω ↦ by simp [φ, ENNReal.toReal_ofReal (prodRNDeriv_nonneg μ₀ μ₁ X n ω)]
    rw [heq_fn, ← integral_withDensity_eq_integral_toReal_smul hφ_meas hφ_lt g,
      integral_trim (ℱ.le n) hg_meas.stronglyMeasurable, htrim_eq,
      ← integral_trim (ℱ.le n) hg_meas.stronglyMeasurable]
  refine ⟨(hgen hh_meas hh_int).1, fun {F} hF ↦ ?_⟩
  have hF_amb : MeasurableSet F := ℱ.le n F hF
  have h_ind := (hgen (hh_meas.indicator hF) (hh_int.indicator hF_amb)).2
  have hlhs : (fun ω ↦ prodRNDeriv μ₀ μ₁ X n ω * F.indicator h ω) =
      F.indicator (fun ω ↦ prodRNDeriv μ₀ μ₁ X n ω * h ω) := by
    ext ω; by_cases hω : ω ∈ F <;> simp [hω]
  rwa [hlhs, integral_indicator hF_amb, integral_indicator hF_amb] at h_ind

private lemma bounded_wald_hoeffding_step (h_ac : μ₀ ≪ μ₁) (h_int : Integrable (llr μ₀ μ₁) μ₀)
    (hX : ∀ k, Measurable (X k)) (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ k, P₀.map (X k) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ k, P₁.map (X k) = μ₁) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤) (N : ℕ) {G : Set Ω}
    (hG : MeasurableSet[(hτ.min_const N).measurableSpace] G) (hqG : P₁.real G ∈ Set.Ioo 0 1) :
    binaryKLDiv (P₀.real G) (P₁.real G) ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * (klDiv μ₀ μ₁).toReal := by
  let ℱ := prefixFiltration X hX
  let τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) N
  have hτN : IsStoppingTime ℱ τN := hτ.min_const N
  have hbddN : ∀ ω, τN ω ≤ N := fun _ ↦ min_le_right _ _
  let M : ℕ → Ω → ℝ := prodRNDeriv μ₀ μ₁ X
  let Y : ℕ → Ω → ℝ := fun j ω ↦ llr μ₀ μ₁ (X j ω)
  let Λ : ℕ → Ω → ℝ := partialSumProcess Y
  have hM1 := fun n ↦ integrable_and_setIntegral_mul_prodRNDeriv h_ac hX hindep₀ hmap₀ hindep₁
    hmap₁ (measurable_const : Measurable[ℱ n] fun _ : Ω ↦ (1 : ℝ)) (integrable_const 1)
  have hM_int : ∀ n, Integrable (M n) P₁ := fun n ↦ by simpa only [mul_one] using (hM1 n).1
  have hM_set : ∀ {n : ℕ} {F : Set Ω}, MeasurableSet[ℱ n] F →
      ∫ ω in F, M n ω ∂P₁ = P₀.real F := fun {n F} hF ↦ by
    simpa only [mul_one, setIntegral_const, smul_eq_mul] using (hM1 n).2 hF
  have hY_meas_succ : ∀ k, Measurable[ℱ (k + 1)] (Y k) := fun k ↦
    (measurable_llr μ₀ μ₁).comp (measurable_prefixFiltration_succ X hX k)
  have hY_int : ∀ k, Integrable (Y k) P₀ := fun k ↦ by
    have hm : Integrable (llr μ₀ μ₁) (P₀.map (X k)) := (hmap₀ k).symm ▸ h_int
    exact (integrable_map_measure hm.aestronglyMeasurable (hX k).aemeasurable).mp hm
  have hΛ_meas : ∀ n, Measurable[ℱ n] (Λ n) := fun n ↦
    (stronglyAdapted_partialSumProcess (fun k ↦ (hY_meas_succ k).stronglyMeasurable) n).measurable
  have hΛ_int : ∀ n, Integrable (Λ n) P₀ := integrable_partialSumProcess hY_int
  have hMlog : ∀ n : ℕ, Integrable (fun ω ↦ M n ω * Real.log (M n ω)) P₁ ∧
      ∀ {F : Set Ω}, MeasurableSet[ℱ n] F →
        ∫ ω in F, M n ω * Real.log (M n ω) ∂P₁ = ∫ ω in F, Λ n ω ∂P₀ := fun n ↦ by
    rw [funext (prodRNDeriv_mul_log_eq μ₀ μ₁ X n)]
    exact integrable_and_setIntegral_mul_prodRNDeriv h_ac hX hindep₀ hmap₀ hindep₁ hmap₁
      (hΛ_meas n) (hΛ_int n)
  have hstop_M_int : Integrable (stoppedValue M τN) P₁ :=
    MeasureTheory.integrable_stoppedValue ℕ hτN hM_int hbddN
  have hstop_kl_int : Integrable (fun ω ↦ klFun (stoppedValue M τN ω)) P₁ :=
    MeasureTheory.integrable_stoppedValue ℕ hτN
      (fun n ↦ ((hMlog n).1.add (integrable_const 1)).sub (hM_int n)) hbddN
  have hstop_set : ∀ {H : Set Ω}, MeasurableSet[hτN.measurableSpace] H →
      ∫ ω in H, stoppedValue M τN ω ∂P₁ = P₀.real H := fun {H} hH ↦ by
    have hHk_meas : ∀ k : ℕ, MeasurableSet[ℱ k] (H ∩ {ω | τN ω = (k : WithTop ℕ)}) :=
      fun k ↦ (hτN.measurableSet_inter_eq_iff H k).mp (hH.inter (hτN.measurableSet_eq' k))
    calc ∫ ω in H, stoppedValue M τN ω ∂P₁
        = ∑ k ∈ Finset.range (N + 1), P₀.real (H ∩ {ω | τN ω = (k : WithTop ℕ)}) := by
            rw [setIntegral_stoppedValue_min_const hτ N hstop_M_int hH]
            exact Finset.sum_congr rfl fun k _ ↦ hM_set (hHk_meas k)
      _ = ∫ ω in H, stoppedValue (fun _ _ ↦ (1 : ℝ)) τN ω ∂P₀ := by
            rw [setIntegral_stoppedValue_min_const hτ N (integrable_const 1) hH]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp; rfl
      _ = P₀.real H := by change ∫ _ in H, (1 : ℝ) ∂P₀ = P₀.real H; simp
  have hstop_one : ∫ ω, stoppedValue M τN ω ∂P₁ = 1 := by
    rw [← setIntegral_univ (f := stoppedValue M τN),
      hstop_set (@MeasurableSet.univ _ hτN.measurableSpace), probReal_univ]
  have hjensen := binaryKLDiv_setIntegral_le_integral_klFun (g := stoppedValue M τN)
    (ae_of_all _ fun ω ↦ prodRNDeriv_nonneg μ₀ μ₁ X (τN ω).untopA ω)
    hstop_M_int hstop_one hstop_kl_int (hτN.measurableSpace_le G hG) hqG
  rw [hstop_set hG] at hjensen
  have hstop_Mlog_int : Integrable (stoppedValue (fun n ω ↦ M n ω * Real.log (M n ω)) τN) P₁ :=
    MeasureTheory.integrable_stoppedValue ℕ hτN (fun n ↦ (hMlog n).1) hbddN
  have hstop_Λ_int : Integrable (stoppedValue Λ τN) P₀ :=
    MeasureTheory.integrable_stoppedValue ℕ hτN hΛ_int hbddN
  have hkl_eq_Mlog : ∫ ω, klFun (stoppedValue M τN ω) ∂P₁ =
      ∫ ω, stoppedValue (fun n ω' ↦ M n ω' * Real.log (M n ω')) τN ω ∂P₁ := by
    change ∫ ω, (stoppedValue (fun n ω' ↦ M n ω' * Real.log (M n ω')) τN ω + 1) -
      stoppedValue M τN ω ∂P₁ = _
    rw [integral_sub (f := fun ω ↦ stoppedValue (fun n ω' ↦ M n ω' * Real.log (M n ω')) τN ω + 1)
        (g := stoppedValue M τN) (hstop_Mlog_int.add (integrable_const 1)) hstop_M_int,
      integral_add (f := stoppedValue (fun n ω' ↦ M n ω' * Real.log (M n ω')) τN)
        (g := fun _ ↦ (1 : ℝ)) hstop_Mlog_int (integrable_const 1),
      integral_const, probReal_univ, one_smul, hstop_one]; ring
  have hMlog_eq_Λ : ∫ ω, stoppedValue (fun n ω' ↦ M n ω' * Real.log (M n ω')) τN ω ∂P₁ =
      ∫ ω, stoppedValue Λ τN ω ∂P₀ := by
    rw [← setIntegral_univ, ← setIntegral_univ (μ := P₀),
      setIntegral_stoppedValue_min_const hτ N hstop_Mlog_int
        (@MeasurableSet.univ _ hτN.measurableSpace),
      setIntegral_stoppedValue_min_const hτ N hstop_Λ_int
        (@MeasurableSet.univ _ hτN.measurableSpace)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Set.univ_inter]; exact (hMlog k).2 (hτN.measurableSet_eq k)
  have hY_mean : ∀ k, P₀[Y k | ℱ k] =ᵐ[P₀] fun _ ↦ (klDiv μ₀ μ₁).toReal := fun k ↦ by
    have hsm : StronglyMeasurable[MeasurableSpace.comap (X k) inferInstance] (Y k) :=
      (stronglyMeasurable_llr μ₀ μ₁).comp_measurable (comap_measurable (X k))
    have hexp : ∫ ω, Y k ω ∂P₀ = (klDiv μ₀ μ₁).toReal := by
      dsimp [Y]
      rw [← integral_map (hX k).aemeasurable (stronglyMeasurable_llr μ₀ μ₁).aestronglyMeasurable,
        hmap₀ k, toReal_klDiv_of_measure_eq h_ac (by simp)]
    filter_upwards [condExp_indep_eq (hX k).comap_le (ℱ.le k) hsm
      (hindep₀.indep_prefixFiltration hX k).symm] with ω hω using hω.trans hexp
  have hwald := integral_stoppedValue_partialSumProcess_of_le
    (fun k ↦ (hY_meas_succ k).stronglyMeasurable) hY_int hY_mean hτN hbddN
  have hτN_le : (∫⁻ ω, ENat.toENNReal (τN ω) ∂P₀).toReal ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal :=
    ENNReal.toReal_mono hτ_int
      (lintegral_mono fun ω ↦ ENat.toENNReal_mono (min_le_left (τ ω) (N : WithTop ℕ)))
  calc binaryKLDiv (P₀.real G) (P₁.real G)
      ≤ ∫ ω, klFun (stoppedValue M τN ω) ∂P₁ := hjensen
    _ = (klDiv μ₀ μ₁).toReal * (∫⁻ ω, ENat.toENNReal (τN ω) ∂P₀).toReal := by
        rw [hkl_eq_Mlog, hMlog_eq_Λ, hwald]
    _ ≤ (klDiv μ₀ μ₁).toReal * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal :=
        mul_le_mul_of_nonneg_left hτN_le ENNReal.toReal_nonneg
    _ = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * (klDiv μ₀ μ₁).toReal := mul_comm _ _
end WaldHoeffdingDensity

section WaldHoeffdingTheorems
variable {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
  {μ₀ μ₁ : Measure 𝓧} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
  {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
  {X : ℕ → Ω → 𝓧} {τ : Ω → WithTop ℕ} {D : Set Ω}

/-- **Wald–Hoeffding Information Lower Bound on Expected Sample Size (`ℝ` `klDiv` form).**
Let `X : ℕ → Ω → 𝓧` be i.i.d. with law `μ₀` under `P₀` and i.i.d. with law `μ₁` under `P₁` where
`klDiv μ₀ μ₁ ≠ ⊤`. For any `prefixFiltration X hX`-stopping time `τ` with
`∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤` and any stopped event `D ∈ ℱ_τ^X` with
`P₁.real D ∈ Set.Ioo 0 1`, the binary KL divergence of `D` is bounded by
`(∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * (klDiv μ₀ μ₁).toReal`. -/
theorem binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv
    (h_kl : klDiv μ₀ μ₁ ≠ ⊤) (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ k, P₀.map (X k) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ k, P₁.map (X k) = μ₁)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤)
    (hD : MeasurableSet[hτ.measurableSpace] D) (hq : P₁.real D ∈ Set.Ioo 0 1) :
    binaryKLDiv (P₀.real D) (P₁.real D) ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * (klDiv μ₀ μ₁).toReal := by
  obtain ⟨h_ac, h_int⟩ := klDiv_ne_top_iff.mp h_kl
  obtain ⟨hDN_stop, hEN_stop, hDN_tendsto, hEN_tendsto⟩ := stopped_trunc_limits hτ hD
  let ℱ := prefixFiltration X hX
  set B : ℝ := (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * (klDiv μ₀ μ₁).toReal
  let DN : ℕ → Set Ω := fun N ↦ D ∩ {ω | τ ω ≤ (N : WithTop ℕ)}
  let EN : ℕ → Set Ω := fun N ↦ D ∪ {ω | (N : WithTop ℕ) < τ ω}
  have hp : P₀.real D ∈ Set.Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hP0_top : P₀ {ω | τ ω = ⊤} = 0 :=
    measure_mono_null (fun _ (hω : _ = ⊤) ↦ (congrArg ENat.toENNReal hω).trans ENat.toENNReal_top)
      (measure_eq_top_of_lintegral_ne_top (f := fun ω ↦ ENat.toENNReal (τ ω))
        (((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
          hτ.measurable').aemeasurable) hτ_int)
  have hP0_DN_lim : P₀.real (D ∩ {ω | τ ω ≠ ⊤}) = P₀.real D := by
    simp only [measureReal_def]; congr 1
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc P₀ D ≤ P₀ ((D ∩ {ω | τ ω ≠ ⊤}) ∪ {ω | τ ω = ⊤}) :=
            measure_mono fun ω hω ↦ by
              by_cases ht : τ ω = ⊤ <;> [exact Or.inr ht; exact Or.inl ⟨hω, ht⟩]
      _ ≤ P₀ (D ∩ {ω | τ ω ≠ ⊤}) + P₀ {ω | τ ω = ⊤} := measure_union_le _ _
      _ = P₀ (D ∩ {ω | τ ω ≠ ⊤}) := by rw [hP0_top, add_zero]
  have hP0_EN_lim : P₀.real (D ∪ {ω | τ ω = ⊤}) = P₀.real D := by
    simp only [measureReal_def]; congr 1
    exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hP0_top, add_zero]))
      (measure_mono Set.subset_union_left)
  have hP0_DN : Tendsto (fun N ↦ P₀.real (DN N)) atTop (𝓝 (P₀.real D)) :=
    hP0_DN_lim ▸ hDN_tendsto P₀
  have hP0_EN : Tendsto (fun N ↦ P₀.real (EN N)) atTop (𝓝 (P₀.real D)) :=
    hP0_EN_lim ▸ hEN_tendsto P₀
  set q_lo : ℝ := P₁.real (D ∩ {ω | τ ω ≠ ⊤})
  set q_hi : ℝ := P₁.real (D ∪ {ω | τ ω = ⊤})
  have hq_lo_le : q_lo ≤ P₁.real D := measureReal_mono Set.inter_subset_left (measure_ne_top P₁ D)
  have hq_le_hi : P₁.real D ≤ q_hi := measureReal_mono Set.subset_union_left (measure_ne_top P₁ _)
  have hnull_real : ∀ {N : ℕ} {F : Set Ω}, MeasurableSet[ℱ N] F → P₁.real F = 0 →
      P₀.real F = 0 := fun {N F} hF hP1_r0 ↦ by
    have hP1_m0 := ((ENNReal.toReal_eq_zero_iff _).mp hP1_r0).resolve_right (measure_ne_top P₁ _)
    have htrim := withDensity_prodRNDeriv_trim_eq h_ac hX hindep₀ hmap₀ hindep₁ hmap₁ N
    have hP0_m0 : P₀ F = 0 := by
      rw [← trim_measurableSet_eq (ℱ.le N) hF, ← htrim, trim_measurableSet_eq (ℱ.le N) hF,
        withDensity_apply _ (ℱ.le N _ hF), Measure.restrict_eq_zero.mpr hP1_m0,
        lintegral_zero_measure]
    simp [measureReal_def, hP0_m0]
  have hp_zero_of_q_lo_zero : q_lo = 0 → P₀.real D = 0 := fun hq0 ↦ by
    have hDN_zero : ∀ N : ℕ, P₀.real (DN N) = 0 := fun N ↦ by
      have hsub : DN N ⊆ D ∩ {ω | τ ω ≠ ⊤} := fun _ ⟨h1, h2⟩ ↦
        ⟨h1, ne_top_of_le_ne_top WithTop.coe_ne_top h2⟩
      have hDN_FN : MeasurableSet[ℱ N] (DN N) :=
        ((hτ.min_const N).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _) _ (hDN_stop N)
      exact hnull_real hDN_FN
        (le_antisymm ((measureReal_mono hsub (measure_ne_top P₁ _)).trans_eq hq0)
          measureReal_nonneg)
    exact tendsto_nhds_unique hP0_DN (by simp_rw [hDN_zero]; exact tendsto_const_nhds)
  have hp_one_of_q_hi_one : q_hi = 1 → P₀.real D = 1 := fun hq1 ↦ by
    have hEN_one : ∀ N : ℕ, P₀.real (EN N) = 1 := fun N ↦ by
      have hsub : D ∪ {ω | τ ω = ⊤} ⊆ EN N := fun _ hω ↦
        hω.imp_right fun htop ↦ by
          change (N : WithTop ℕ) < _; rw [show _ = (⊤ : WithTop ℕ) from htop]
          exact WithTop.coe_lt_top N
      have hP1_r1 : P₁.real (EN N) = 1 :=
        le_antisymm measureReal_le_one (hq1 ▸ measureReal_mono hsub (measure_ne_top P₁ _))
      have hEN_FN : MeasurableSet[ℱ N] (EN N) :=
        ((hτ.min_const N).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _) _ (hEN_stop N)
      have hEN_amb : MeasurableSet (EN N) := ℱ.le N _ hEN_FN
      have hP0_c0 := hnull_real hEN_FN.compl (by linarith [measureReal_compl_prob P₁ hEN_amb])
      linarith [measureReal_compl_prob P₀ hEN_amb]
    exact tendsto_nhds_unique hP0_EN (by simp_rw [hEN_one]; exact tendsto_const_nhds)
  have hkl_lim : ∀ {A : ℕ → Set Ω} {r : ℝ},
      (∀ N, MeasurableSet[(hτ.min_const N).measurableSpace] (A N)) →
      Tendsto (fun N ↦ P₀.real (A N)) atTop (𝓝 (P₀.real D)) →
      Tendsto (fun N ↦ P₁.real (A N)) atTop (𝓝 r) → r ∈ Set.Ioo 0 1 →
      binaryKLDiv (P₀.real D) r ≤ B := fun hA_stop hA0 hA1 hr ↦ by
    refine le_of_tendsto (tendsto_binaryKLDiv hA0 hA1 hr) ?_
    filter_upwards [hA1.eventually (Ioo_mem_nhds hr.1 hr.2)] with N hN
    exact bounded_wald_hoeffding_step h_ac h_int hX hindep₀ hmap₀ hindep₁ hmap₁ hτ hτ_int N
      (hA_stop N) hN
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ q_lo) with hq_lo0 | hq_lo_pos
  · have hp0 : P₀.real D = 0 := hp_zero_of_q_lo_zero hq_lo0.symm
    have hq_hi_lt : q_hi < 1 :=
      (eq_or_lt_of_le (measureReal_le_one : q_hi ≤ 1)).resolve_left fun hq_hi1 ↦
        zero_ne_one (hp0.symm.trans (hp_one_of_q_hi_one hq_hi1))
    have hleB := hkl_lim hEN_stop hP0_EN (hEN_tendsto P₁) ⟨hq.1.trans_le hq_le_hi, hq_hi_lt⟩
    rw [hp0, binaryKLDiv_zero_left] at hleB ⊢
    exact (neg_le_neg (Real.log_le_log (sub_pos.mpr hq_hi_lt) (sub_le_sub_left hq_le_hi 1))).trans
      hleB
  · rcases eq_or_lt_of_le (measureReal_le_one : q_hi ≤ 1) with hq_hi1 | hq_hi_lt
    · have hp1 : P₀.real D = 1 := hp_one_of_q_hi_one hq_hi1
      have hleB := hkl_lim hDN_stop hP0_DN (hDN_tendsto P₁) ⟨hq_lo_pos, hq_lo_le.trans_lt hq.2⟩
      rw [hp1, binaryKLDiv_one_left] at hleB ⊢
      exact (neg_le_neg (Real.log_le_log hq_lo_pos hq_lo_le)).trans hleB
    · exact (binaryKLDiv_le_max_right hp hq_lo_pos hq_lo_le hq_le_hi hq_hi_lt).trans
        (max_le (hkl_lim hDN_stop hP0_DN (hDN_tendsto P₁) ⟨hq_lo_pos, hq_lo_le.trans_lt hq.2⟩)
          (hkl_lim hEN_stop hP0_EN (hEN_tendsto P₁) ⟨hq.1.trans_le hq_le_hi, hq_hi_lt⟩))

/-- **Wald–Hoeffding Information Lower Bound (`ℝ` `llr` integral form).**
When `μ₀ ≪ μ₁` and `llr μ₀ μ₁` is `μ₀`-integrable, `binaryKLDiv (P₀.real D) (P₁.real D)` is at
most `(∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * ∫ x, llr μ₀ μ₁ x ∂μ₀`. -/
theorem binaryKLDiv_le_toReal_lintegral_mul_integral_llr
    (h_ac : μ₀ ≪ μ₁) (h_int : Integrable (llr μ₀ μ₁) μ₀) (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ k, P₀.map (X k) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ k, P₁.map (X k) = μ₁)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤)
    (hD : MeasurableSet[hτ.measurableSpace] D) (hq : P₁.real D ∈ Set.Ioo 0 1) :
    binaryKLDiv (P₀.real D) (P₁.real D) ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * ∫ x, llr μ₀ μ₁ x ∂μ₀ := by
  rw [← toReal_klDiv_of_measure_eq h_ac (by simp)]
  exact binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv (klDiv_ne_top h_ac h_int)
    hX hindep₀ hmap₀ hindep₁ hmap₁ hτ hτ_int hD hq

/-- **Wald–Hoeffding Information Lower Bound (`ℝ≥0∞` unconditional form).**
Without requiring `μ₀ ≪ μ₁`, finiteness of `klDiv μ₀ μ₁`, or finiteness of `E₀[τ]`, any
`prefixFiltration X hX`-stopping time `τ` and stopped event `D ∈ ℱ_τ^X` with
`P₁.real D ∈ Set.Ioo 0 1` satisfy the extended-real bound
`ENNReal.ofReal (binaryKLDiv (P₀.real D) (P₁.real D)) ≤`
`(∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀) * klDiv μ₀ μ₁`. -/
theorem ofReal_binaryKLDiv_le_lintegral_mul_klDiv (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ k, P₀.map (X k) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ k, P₁.map (X k) = μ₁)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hD : MeasurableSet[hτ.measurableSpace] D) (hq : P₁.real D ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (binaryKLDiv (P₀.real D) (P₁.real D)) ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀) * klDiv μ₀ μ₁ := by
  have hτ_ne_zero : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ 0 := fun h0 ↦ by
    have hle0 : MeasurableSet[prefixFiltration X hX 0] {ω | τ ω ≤ (0 : ℕ)} := hτ 0
    rw [prefixFiltration_zero] at hle0
    rcases MeasurableSpace.measurableSet_bot_iff.mp hle0 with hempty | huniv
    · have hge1 : ∀ ω, (1 : ℝ≥0∞) ≤ ENat.toENNReal (τ ω) := fun ω ↦ by
        have hnot : ¬ τ ω ≤ ((0 : ℕ) : WithTop ℕ) := fun h ↦ (hempty ▸ h : ω ∈ (∅ : Set Ω)).elim
        have h1le : (1 : ℕ∞) ≤ τ ω := by
          cases hτw : τ ω with
          | top => exact le_top
          | coe k =>
            exact WithTop.coe_le_coe.mpr
              (Nat.one_le_iff_ne_zero.mpr fun hk ↦ hnot (by simp [hτw, hk]))
        exact ENat.toENNReal_one.symm.trans_le (ENat.toENNReal_mono h1le)
      have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := by
        calc (1 : ℝ≥0∞) = ∫⁻ _ : Ω, 1 ∂P₀ := by simp
          _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := lintegral_mono hge1
      exact one_ne_zero (le_bot_iff.mp (h0 ▸ h1))
    · have hle_all : ∀ ω, τ ω ≤ (0 : ℕ) := fun ω ↦ by
        have hmem : ω ∈ {ω' | τ ω' ≤ (0 : ℕ)} := by rw [huniv]; trivial
        exact hmem
      have hD_bot : MeasurableSet[⊥] D :=
        prefixFiltration_zero X hX ▸ (hτ.measurableSpace_le_of_le_const hle_all) D hD
      rcases MeasurableSpace.measurableSet_bot_iff.mp hD_bot with rfl | rfl
      · exact hq.1.ne' (by simp)
      · exact hq.2.ne probReal_univ
  by_cases h_kl : klDiv μ₀ μ₁ = ⊤
  · rw [h_kl, ENNReal.mul_top hτ_ne_zero]; exact le_top
  by_cases hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ = ⊤
  · by_cases hkl0 : klDiv μ₀ μ₁ = 0
    · have hμ_eq : μ₀ = μ₁ := klDiv_eq_zero_iff.mp hkl0; subst hμ_eq
      have hrn1 : ∀ k, ∀ᵐ ω ∂P₁, (μ₀.rnDeriv μ₀ (X k ω)).toReal = 1 := fun k ↦ by
        refine ae_of_ae_map (p := fun x ↦ (μ₀.rnDeriv μ₀ x).toReal = 1) (hX k).aemeasurable ?_
        rw [hmap₁ k]; filter_upwards [μ₀.rnDeriv_self] with x hx using by simp [hx]
      have hM1 : ∀ n, (fun ω ↦ ENNReal.ofReal (prodRNDeriv μ₀ μ₀ X n ω)) =ᵐ[P₁]
          (1 : Ω → ℝ≥0∞) := fun n ↦ by
        have hprod1 : ∀ᵐ ω ∂P₁, prodRNDeriv μ₀ μ₀ X n ω = 1 := by
          induction n with
          | zero => exact Eventually.of_forall (prodRNDeriv_zero μ₀ μ₀ X)
          | succ m ih =>
            filter_upwards [ih, hrn1 m] with ω h1 h2 using by rw [prodRNDeriv_succ, h1, h2, one_mul]
        filter_upwards [hprod1] with ω hω using by simp [hω]
      have htrim_n : ∀ n, P₀.trim ((prefixFiltration X hX).le n) =
          P₁.trim ((prefixFiltration X hX).le n) := fun n ↦ by
        have h := withDensity_prodRNDeriv_trim_eq Measure.AbsolutelyContinuous.rfl hX
          hindep₀ hmap₀ hindep₁ hmap₁ n
        rw [withDensity_congr_ae (hM1 n), withDensity_one] at h; exact h.symm
      have htrim_sup := trim_iSup_filtration_eq (prefixFiltration X hX) htrim_n
      have hD_sup : MeasurableSet[⨆ n, prefixFiltration X hX n] D := hτ.measurableSpace_le' D hD
      have hP_eq : P₀ D = P₁ D := by
        rw [← trim_measurableSet_eq (iSup_le (prefixFiltration X hX).le) hD_sup, htrim_sup,
          trim_measurableSet_eq (iSup_le (prefixFiltration X hX).le) hD_sup]
      simp [measureReal_def, hP_eq]
    · rw [hτ_int, ENNReal.top_mul hkl0]; exact le_top
  · calc ENNReal.ofReal (binaryKLDiv (P₀.real D) (P₁.real D))
      ≤ ENNReal.ofReal ((∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * (klDiv μ₀ μ₁).toReal) :=
          ENNReal.ofReal_le_ofReal (binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv h_kl hX
            hindep₀ hmap₀ hindep₁ hmap₁ hτ hτ_int hD hq)
    _ = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀) * klDiv μ₀ μ₁ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hτ_int,
          ENNReal.ofReal_toReal h_kl]

/-- **Wald–Hoeffding Expected Sample-Size Ratio Lower Bound.**
When `μ₀ ≠ μ₁` and `klDiv μ₀ μ₁ ≠ ⊤`, any `prefixFiltration X hX`-stopping time `τ` with
`∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤` and stopped event `D ∈ ℱ_τ^X` with
`P₁.real D ∈ Set.Ioo 0 1` satisfy
`binaryKLDiv (P₀.real D) (P₁.real D) / (klDiv μ₀ μ₁).toReal ≤`
`(∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal`. -/
theorem div_toReal_klDiv_le_toReal_lintegral
    (h_ne : μ₀ ≠ μ₁) (h_kl : klDiv μ₀ μ₁ ≠ ⊤) (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ k, P₀.map (X k) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ k, P₁.map (X k) = μ₁)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤)
    (hD : MeasurableSet[hτ.measurableSpace] D) (hq : P₁.real D ∈ Set.Ioo 0 1) :
    binaryKLDiv (P₀.real D) (P₁.real D) / (klDiv μ₀ μ₁).toReal ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal := by
  rw [div_le_iff₀ (ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr h_ne) h_kl)]
  exact binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv h_kl hX hindep₀ hmap₀ hindep₁ hmap₁
    hτ hτ_int hD hq
end WaldHoeffdingTheorems

/-! ### Active `[Nontrivial]` sequential witness -/
section NontrivialWitness
private noncomputable def boolMixMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_boolMixMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (boolMixMeasure p) := by
  refine ⟨?_⟩
  simp only [boolMixMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma boolMixMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) :
    (boolMixMeasure p).real {true} = p := by
  simp only [measureReal_def, boolMixMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true), Set.mem_singleton_iff,
    Set.indicator_of_mem, Bool.false_eq_true, not_false_eq_true, Set.indicator_of_notMem,
    Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal hp0

/-- Active `[Nontrivial]` witness on `ℕ → Bool` (biased vs fair i.i.d. Bernoulli observations at a
non-constant stopping time `τ`) simultaneously instantiating the event data-processing inequalities
and the Wald–Hoeffding sample-size lower bound with strictly positive `binaryKLDiv`. -/
theorem exists_nontrivial_wald_hoeffding_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (μ₀ μ₁ : Measure Bool) (P₀ P₁ : Measure (ℕ → Bool))
        (X : ℕ → (ℕ → Bool) → Bool) (hX : ∀ k, Measurable (X k))
        (τ : (ℕ → Bool) → WithTop ℕ) (D : Set (ℕ → Bool)),
        IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧
        IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        μ₀ ≪ μ₁ ∧ klDiv μ₀ μ₁ ≠ ⊤ ∧
        iIndepFun X P₀ ∧ (∀ k, P₀.map (X k) = μ₀) ∧
        iIndepFun X P₁ ∧ (∀ k, P₁.map (X k) = μ₁) ∧
        (∃ hτ : IsStoppingTime (prefixFiltration X hX) τ,
          (∃ ω₁ ω₂, τ ω₁ ≠ τ ω₂) ∧ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤ ∧
          MeasurableSet[hτ.measurableSpace] D ∧ P₁.real D ∈ Set.Ioo 0 1 ∧
          0 < binaryKLDiv (μ₀.real {true}) (μ₁.real {true}) ∧
          binaryKLDiv (μ₀.real {true}) (μ₁.real {true}) ≤ (klDiv μ₀ μ₁).toReal ∧
          0 < binaryKLDiv (P₀.real D) (P₁.real D) ∧
          ENNReal.ofReal (binaryKLDiv (P₀.real D) (P₁.real D)) ≤ klDiv P₀ P₁ ∧
          binaryKLDiv (P₀.real D) (P₁.real D) ≤
            (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀).toReal * (klDiv μ₀ μ₁).toReal) := by
  let μ₀ : Measure Bool := boolMixMeasure (3 / 4); let μ₁ : Measure Bool := boolMixMeasure (1 / 2)
  have hμ₀_prob := isProbabilityMeasure_boolMixMeasure (p := 3 / 4) (by norm_num) (by norm_num)
  have hμ₁_prob := isProbabilityMeasure_boolMixMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  let P₀ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let P₁ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ₁)
  let X : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  have hX : ∀ k, Measurable (X k) := measurable_pi_apply
  have hindep₀ : iIndepFun X P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
  have hindep₁ : iIndepFun X P₁ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
  have hmap₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀)
  have hmap₁ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁)
  have h_ac : μ₀ ≪ μ₁ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by
    cases b <;> [ (simp [μ₁, boolMixMeasure]; norm_num); simp [μ₁, boolMixMeasure] ]
  have h_kl : klDiv μ₀ μ₁ ≠ ⊤ := klDiv_ne_top h_ac Integrable.of_finite
  let τ₀ : (ℕ → Bool) → ℕ := fun ω ↦ if ω 0 then 1 else 2; let τ ω : WithTop ℕ := τ₀ ω
  have hτ : IsStoppingTime (prefixFiltration X hX) τ := fun n ↦ by
    rcases n with _ | _ | n
    · convert @MeasurableSet.empty _ (prefixFiltration X hX 0) using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, τ, τ₀]
      cases ω 0 <;> decide
    · convert measurable_prefixFiltration_succ X hX 0 (measurableSet_singleton true) using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, τ, τ₀, X]
      cases ω 0 <;> decide
    · convert @MeasurableSet.univ _ (prefixFiltration X hX (n + 2)) using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, τ]
      exact WithTop.coe_le_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega)
  have hτ_bdd : ∀ ω, τ ω ≤ ((2 : ℕ) : WithTop ℕ) :=
    fun ω ↦ WithTop.coe_le_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega)
  have hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hτ_bdd ω)) ?_)
    have hc : (fun _ : ℕ → Bool ↦ ENat.toENNReal ((2 : ℕ) : WithTop ℕ)) = fun _ ↦ (2 : ℝ≥0∞) :=
      funext fun _ ↦ ENat.toENNReal_coe 2
    rw [hc]; simp
  let D : Set (ℕ → Bool) := {ω | τ ω ≤ (1 : ℕ)}; have hD := hτ.measurableSet_le' 1
  have hD_eq : D = X 0 ⁻¹' {true} := by
    ext ω; simp only [D, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, τ, τ₀, X]
    cases ω 0 <;> decide
  have hμ0_t := boolMixMeasure_real_true (p := 3 / 4) (by norm_num)
  have hμ1_t := boolMixMeasure_real_true (p := 1 / 2) (by norm_num)
  have hq_t : μ₁.real {true} ∈ Set.Ioo 0 1 := by rw [hμ1_t]; constructor <;> norm_num
  have hpos_t : 0 < binaryKLDiv (μ₀.real {true}) (μ₁.real {true}) := by
    rw [binaryKLDiv_pos_iff ⟨measureReal_nonneg, measureReal_le_one⟩ hq_t, hμ0_t, hμ1_t]; norm_num
  have hP0_D : P₀.real D = 3 / 4 := by
    rw [measureReal_def, hD_eq, ← Measure.map_apply (hX 0) (measurableSet_singleton true),
      hmap₀ 0, ← measureReal_def, hμ0_t]
  have hP1_D : P₁.real D = 1 / 2 := by
    rw [measureReal_def, hD_eq, ← Measure.map_apply (hX 0) (measurableSet_singleton true),
      hmap₁ 0, ← measureReal_def, hμ1_t]
  have hq : P₁.real D ∈ Set.Ioo 0 1 := by rw [hP1_D]; constructor <;> norm_num
  have hpos : 0 < binaryKLDiv (P₀.real D) (P₁.real D) := by
    rw [binaryKLDiv_pos_iff ⟨measureReal_nonneg, measureReal_le_one⟩ hq, hP0_D, hP1_D]; norm_num
  exact ⟨inferInstance, μ₀, μ₁, P₀, P₁, X, hX, τ, D, hμ₀_prob, hμ₁_prob, inferInstance,
    inferInstance, h_ac, h_kl, hindep₀, hmap₀, hindep₁, hmap₁, hτ,
    ⟨fun _ ↦ true, fun _ ↦ false, by decide⟩, hτ_int, hD, hq, hpos_t,
    binaryKLDiv_measureReal_le_toReal_klDiv (measurableSet_singleton true) hq_t h_kl, hpos,
    ofReal_binaryKLDiv_measureReal_le_klDiv (hτ.measurableSpace_le D hD) hq,
    binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv h_kl hX hindep₀ hmap₀ hindep₁ hmap₁
      hτ hτ_int hD hq⟩
end NontrivialWitness

end ProbabilityTheory
