module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Sanov's Large Deviation Theorem on Polish Borel Spaces

Sanov's large deviation principle for empirical probability measures of independent and identically
distributed sequences on arbitrary Polish Borel spaces `E` equipped with the weak topology on
`ProbabilityMeasure E`.

We reuse `TauCeti.Probability.sanovRate` (`PaperLib.Probability.LargeDeviations.Sanov`),
`HasWeakLDP`, `IsExponentiallyTight`, and `HasWeakLDP.hasLDP_of_isExponentiallyTight`
(`PaperLib.Probability.LargeDeviations.Basic`), Donsker–Varadhan duality and sublevel tightness
(`TauCeti.InformationTheory.KullbackLeibler.Variational`), Prokhorov's theorem, product
Radon–Nikodym densities (`TauCeti.MeasureTheory.Measure.PiWithDensity`), and Etemadi's strong law
of large numbers (`Mathlib.Probability.StrongLaw`).

## Main declarations

- `TauCeti.Probability.isGoodRateFunction_sanovRate_polish`
- `TauCeti.Probability.isExponentiallyTight_empiricalMeasure_polish`
- `TauCeti.Probability.limsup_empiricalMeasure_isCompact_le`,
  `TauCeti.Probability.le_liminf_empiricalMeasure_isOpen`
- `TauCeti.Probability.hasWeakLDP_empiricalMeasure_polish`,
  `TauCeti.Probability.hasLDP_empiricalMeasure_polish`,
  `TauCeti.Probability.hasLDP_empiricalMeasure_polish_of_iIndepFun`
- `TauCeti.Probability.hasLDP_empiricalMeasure_gaussianReal`,
  `TauCeti.Probability.exists_tendsto_sanovRate_eq_top_gaussianReal`,
  `TauCeti.Probability.not_continuousAt_sanovRate_gaussianReal`,
  `TauCeti.Probability.not_continuous_sanovRate_gaussianReal`,
  `TauCeti.Probability.exists_tendsto_sanovRate_ne_top_tendsto_atTop_gaussianReal`,
  `TauCeti.Probability.not_continuous_toReal_sanovRate_gaussianReal`,
  `TauCeti.Probability.not_continuous_toReal_sanovRate_gaussianReal_finite`
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.Probability

/-! ### 1. Shared helpers -/

section Helpers

private lemma speed_tendsto_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]; simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma speed_pos (n : ℕ) : (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ := inv_pos.2 (by positivity)

private lemma speed_nonneg_ereal (n : ℕ) :
    (0 : EReal) ≤ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
  EReal.coe_nonneg.2 (((n + 1 : ℝ≥0))⁻¹).coe_nonneg

private lemma speed_coe_ereal (n : ℕ) :
    (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = ((((n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
  push_cast; rfl

private lemma speed_mul_log_ofReal_exp_le (n : ℕ) (r : ℝ) :
    (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * r)))) ≤ ((-r : ℝ) : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, speed_coe_ereal, ← EReal.coe_mul,
    EReal.coe_le_coe_iff]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

private lemma ofReal_neg_lt_of_neg_lt {r : ℝ} (hr0 : 0 ≤ -r) {b : ℝ≥0∞}
    (h : -(b : EReal) < (r : EReal)) : ENNReal.ofReal (-r) < b := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0,
    EReal.coe_neg]
  simpa using EReal.neg_lt_neg_iff.2 h

private lemma tsum_inv_two_pow_succ_ennreal : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]; norm_num [ENNReal.inv_two_add_inv_two]]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma map_empiricalMeasure_eq_map_pi {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α} {μ : ProbabilityMeasure α}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P) (n : ℕ) :
    P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map empiricalMeasureOfFintype := by
  have h_eq : (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω := funext fun ω ↦
    ProbabilityMeasure.toMeasure_injective <| by
      rw [empiricalMeasure_toMeasure, Function.comp_apply, empiricalMeasureOfFintype_toMeasure,
        Fintype.card_fin]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω)) (n + 1)).symm
  have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
    measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable, hpi.map_eq]

private lemma prod_ofReal_exp_eq_ofReal_exp_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, ENNReal.ofReal (Real.exp (f i))) = ENNReal.ofReal (Real.exp (∑ i : ι, f i)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]

private lemma ofReal_exp_neg_mul_cancel (x : ℝ) :
    ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp x) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one]

end Helpers

/-! ### 2. Goodness of the Sanov rate functional on Polish Borel spaces -/

section GoodRate

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma lowerSemicontinuous_sanovRate_polish (μ : ProbabilityMeasure E) :
    LowerSemicontinuous (sanovRate μ) := by
  rw [show sanovRate μ = fun ν : ProbabilityMeasure E ↦ klDiv (ν : Measure E) (μ : Measure E) from
    funext fun ν ↦ sanovRate_def μ ν]
  exact (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := E)).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ProbabilityMeasure E ↦ μ))

/-- **Goodness of the Sanov rate functional on Polish Borel spaces.** For every probability measure
`μ` on a Polish Borel space `E`, `sanovRate μ` is lower semicontinuous for the weak topology and
has compact finite sublevel sets `{ν | sanovRate μ ν ≤ α}` (`α ≠ ∞`). -/
theorem isGoodRateFunction_sanovRate_polish (μ : ProbabilityMeasure E) :
    IsGoodRateFunction (sanovRate μ) where
  lowerSemicontinuous := lowerSemicontinuous_sanovRate_polish μ
  isCompact_sublevel α hα := by
    have hclosed : IsClosed {ν : ProbabilityMeasure E | sanovRate μ ν ≤ α} :=
      (lowerSemicontinuous_sanovRate_polish μ).isClosed_preimage α
    have htight : IsTightMeasureSet
        {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ {ν | sanovRate μ ν ≤ α}} :=
      (TauCeti.isTightMeasureSet_setOf_klDiv_le (ν := (μ : Measure E))
        isTightMeasureSet_singleton hα).subset
        fun _ ⟨ν, hν, hEq⟩ ↦ hEq ▸ ⟨inferInstance, by rwa [← sanovRate_def]⟩
    simpa only [hclosed.closure_eq] using isCompact_closure_of_isTightMeasureSet htight

end GoodRate

/-! ### 3. Exponential tightness of empirical measures on Polish Borel spaces -/

section ExponentialTightness

private lemma pi_empirical_tail_le {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure E)
    {s : Set E} (hs : MeasurableSet s) {u : ℝ≥0} {t : ℝ} (ht : 0 ≤ t)
    (hμs : (μ : Measure E) s ≤ ENNReal.ofReal (Real.exp (-t))) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure E))
        {x : Fin (n + 1) → E | u < (empiricalMeasureOfFintype x) s} ≤
      (2 * ENNReal.ofReal (Real.exp (-(t * (u : ℝ))))) ^ (n + 1) := by
  classical
  let mμ : Measure (Fin (n + 1) → E) := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)
  let g : E → ℝ≥0∞ := fun y ↦ if y ∈ s then ENNReal.ofReal (Real.exp t) else 1
  have hgm : Measurable g := measurable_const.ite hs measurable_const
  have hg_int : ∫⁻ y, g y ∂(μ : Measure E) ≤ 2 := by
    calc ∫⁻ y, g y ∂(μ : Measure E)
        ≤ ∫⁻ y, (1 + s.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) y) ∂(μ : Measure E) :=
          lintegral_mono fun y ↦ by by_cases hy : y ∈ s <;> simp [g, hy]
      _ = (μ : Measure E) Set.univ + ENNReal.ofReal (Real.exp t) * (μ : Measure E) s := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul, lintegral_indicator hs,
            setLIntegral_const]
      _ ≤ 1 + ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (Real.exp (-t)) := by
          rw [measure_univ]; gcongr
      _ = 2 := by rw [mul_comm, ofReal_exp_neg_mul_cancel]; norm_num
  have hG_int : ∫⁻ x, (∏ i : Fin (n + 1), g (x i)) ∂mμ ≤ (2 : ℝ≥0∞) ^ (n + 1) := by
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ (μ : Measure E)) fun _ ↦ hgm]
    exact (Finset.prod_le_prod fun _ _ ↦ hg_int).trans_eq (by simp)
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * (t * (u : ℝ))))
  have hsub : {x : Fin (n + 1) → E | u < (empiricalMeasureOfFintype x) s} ⊆
      {x : Fin (n + 1) → E | c ≤ ∏ i : Fin (n + 1), g (x i)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hlt_enn : (u : ℝ≥0∞) < (empiricalMeasureOfFintype x : Measure E) s := by
      rwa [ProbabilityMeasure.coeFn_def, ← ENNReal.coe_lt_coe,
        ENNReal.coe_toNNReal (measure_ne_top _ _)] at hx
    rw [empiricalMeasureOfFintype_apply hs, Fintype.card_fin] at hlt_enn
    set cnt : ℕ := (Finset.univ.filter fun i : Fin (n + 1) ↦ x i ∈ s).card
    rw [show ∑ i : Fin (n + 1), s.indicator (1 : E → ℝ≥0∞) (x i) = (cnt : ℝ≥0∞) by
      dsimp only [cnt]; rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i ∈ s <;> simp [hi]] at hlt_enn
    have hcnt_ge : (n + 1 : ℝ) * (u : ℝ) ≤ (cnt : ℝ) := by
      have hreal := ENNReal.toReal_mono (by finiteness) hlt_enn.le
      rw [ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast] at hreal
      have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      simpa [← mul_assoc, mul_inv_cancel₀ hn.ne'] using mul_le_mul_of_nonneg_left hreal hn.le
    rw [show (∏ i : Fin (n + 1), g (x i)) = ENNReal.ofReal (Real.exp (t * (cnt : ℝ))) by
      simp_rw [show ∀ i : Fin (n + 1),
          g (x i) = ENNReal.ofReal (Real.exp (if x i ∈ s then t else 0)) from
        fun i ↦ by by_cases hi : x i ∈ s <;> simp [g, hi], prod_ofReal_exp_eq_ofReal_exp_sum]
      congr 2; rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
        nsmul_eq_mul, mul_comm]]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 <|
      (by ring : (n + 1 : ℝ) * (t * (u : ℝ)) = t * ((n + 1 : ℝ) * (u : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left hcnt_ge ht))
  have hmarkov : c * mμ {x | u < (empiricalMeasureOfFintype x) s} ≤ (2 : ℝ≥0∞) ^ (n + 1) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans <|
      (mul_meas_ge_le_lintegral₀ (Finset.measurable_prod _ fun i _ ↦
        hgm.comp (measurable_pi_apply i)).aemeasurable c).trans hG_int
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (t * (u : ℝ)))))
  calc mμ {x | u < (empiricalMeasureOfFintype x) s}
      = d * (c * mμ {x | u < (empiricalMeasureOfFintype x) s}) := by
        rw [← mul_assoc, ofReal_exp_neg_mul_cancel, one_mul]
    _ ≤ d * (2 : ℝ≥0∞) ^ (n + 1) := mul_le_mul_of_nonneg_left hmarkov bot_le
    _ = (2 * ENNReal.ofReal (Real.exp (-(t * (u : ℝ))))) ^ (n + 1) := by
        rw [mul_comm, mul_pow]; congr 1; dsimp only [d]
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        congr 2; push_cast; ring

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Exponential tightness of empirical measures on Polish Borel spaces.** For every probability
measure `μ` on a Polish Borel space `E`, the laws of the `(n + 1)`-sample empirical measures
`(Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype` are
exponentially tight at speed `(n + 1)⁻¹`. -/
theorem isExponentiallyTight_empiricalMeasure_polish (μ : ProbabilityMeasure E) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        empiricalMeasureOfFintype) := by
  rw [isExponentiallyTight_def]; intro M
  set L : ℝ := (M : ℝ) + 1
  let u : ℕ → ℝ≥0 := fun k ↦ ((k + 1 : ℝ≥0))⁻¹
  let t : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * (L + (k + 2 : ℝ) * Real.log 2)
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦
    mul_nonneg (by positivity) (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
  choose C hC_comp hC_meas using fun k : ℕ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := (μ : Measure E)))
      (ENNReal.ofReal (Real.exp (-t k))) (ENNReal.ofReal_pos.2 (Real.exp_pos _))
  let K : Set (ProbabilityMeasure E) := {ν : ProbabilityMeasure E | ∀ k : ℕ, ν (C k)ᶜ ≤ u k}
  have hK_comp : IsCompact K := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    speed_tendsto_zero hC_comp (.inl inferInstance)
  refine ⟨K, hK_comp, ?_⟩
  have hmeas_bound : ∀ n : ℕ,
      ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype) Kᶜ ≤
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * L))) := fun n ↦ by
    rw [Measure.map_apply measurable_empiricalMeasureOfFintype
      hK_comp.isClosed.isOpen_compl.measurableSet,
      show empiricalMeasureOfFintype ⁻¹' Kᶜ =
        ⋃ k : ℕ, {x : Fin (n + 1) → E | u k < (empiricalMeasureOfFintype x) (C k)ᶜ} by
          ext x; simp [K, not_forall]]
    calc Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure E))
            (⋃ k : ℕ, {x | u k < (empiricalMeasureOfFintype x) (C k)ᶜ})
        ≤ ∑' k : ℕ, Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure E))
            {x | u k < (empiricalMeasureOfFintype x) (C k)ᶜ} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, (ENNReal.ofReal (Real.exp (-L)) ^ (n + 1) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) := by
          refine tsum_le_tsum fun k ↦ ?_
          have htk_u : t k * (u k : ℝ) = L + (k + 2 : ℝ) * Real.log 2 := by
            simp only [t, u, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
            have hk : (k + 1 : ℝ) ≠ 0 := by positivity
            field_simp
          have hbase : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t k * (u k : ℝ)))) =
              ENNReal.ofReal (Real.exp (-L)) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
            have hexp2 : Real.exp (-((k + 2 : ℝ) * Real.log 2)) = (2 : ℝ)⁻¹ ^ (k + 2) := by
              rw [Real.exp_neg, show (k + 2 : ℝ) * Real.log 2 =
                  ((k + 2 : ℕ) : ℝ) * Real.log 2 by push_cast; rfl,
                Real.exp_natCast_mul, Real.exp_log (by norm_num), inv_pow]
            rw [htk_u, neg_add, Real.exp_add, hexp2, ENNReal.ofReal_mul (Real.exp_pos _).le,
              mul_left_comm]; congr 1
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
              pow_succ', ← mul_assoc]; norm_num [ENNReal.mul_inv_cancel]
          refine (pi_empirical_tail_le μ (hC_comp k).isClosed.isOpen_compl.measurableSet
            (ht_nonneg k) (hC_meas k _ rfl) n).trans ?_
          rw [hbase, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one bot_le
            (pow_le_one (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) _) (Nat.succ_ne_zero n)) bot_le
      _ = ENNReal.ofReal (Real.exp (-L)) ^ (n + 1) * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * L))) := by
          rw [tsum_inv_two_pow_succ_ennreal, mul_one, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
            ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  refine ((limsup_le_limsup (Eventually.of_forall fun n ↦
    (mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_bound n))
      (speed_nonneg_ereal n)).trans (speed_mul_log_ofReal_exp_le n L))).trans_eq
    (limsup_const _)).trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; dsimp only [L]; linarith

end ExponentialTightness

/-! ### 4. Compact-set upper bound via Donsker–Varadhan duality -/

section CompactUpperBound

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma map_empirical_boundedContinuous_open_le (μ : ProbabilityMeasure E) (f : E →ᵇ ℝ)
    (α : ℝ) (n : ℕ) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype)
        {τ : ProbabilityMeasure E |
          α < ∫ y, f y ∂(τ : Measure E) - Real.log (∫ y, Real.exp (f y) ∂(μ : Measure E))} ≤
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * α))) := by
  let Z : ℝ := ∫ y, Real.exp (f y) ∂(μ : Measure E)
  have hf_int : Integrable (fun y ↦ Real.exp (f y)) (μ : Measure E) :=
    .of_bound (Real.continuous_exp.comp f.continuous).aestronglyMeasurable (Real.exp ‖f‖)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm y))))
  have hZ_pos : 0 < Z := integral_exp_pos hf_int
  let U : Set (ProbabilityMeasure E) := {τ | α < ∫ y, f y ∂(τ : Measure E) - Real.log Z}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    ((ProbabilityMeasure.continuous_integral f).sub continuous_const)
  rw [Measure.map_apply measurable_empiricalMeasureOfFintype hU_open.measurableSet]
  let mμ : Measure (Fin (n + 1) → E) := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)
  let g : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (f y))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp f.continuous.measurable.exp
  have hG_int : ∫⁻ x, (∏ i : Fin (n + 1), g (x i)) ∂mμ = ENNReal.ofReal (Z ^ (n + 1)) := by
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ (μ : Measure E)) fun _ ↦ hgm]
    have hg_int : ∫⁻ y, g y ∂(μ : Measure E) = ENNReal.ofReal Z :=
      (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    simp [hg_int, ENNReal.ofReal_pow hZ_pos.le]
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * (α + Real.log Z)))
  have hsub : empiricalMeasureOfFintype ⁻¹' U ⊆
      {x : Fin (n + 1) → E | c ≤ ∏ i : Fin (n + 1), g (x i)} := fun x hx ↦ by
    simp only [Set.mem_preimage, U, Set.mem_ofPred_eq] at hx ⊢
    rw [integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable, Fintype.card_fin,
      smul_eq_mul] at hx
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) * (α + Real.log Z) < ∑ i : Fin (n + 1), f (x i) := by
      simpa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne'] using mul_lt_mul_of_pos_left
        (by linarith : α + Real.log Z < (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) hn_pos
    rw [show (∏ i : Fin (n + 1), g (x i)) = ENNReal.ofReal (Real.exp (∑ i, f (x i))) from
      prod_ofReal_exp_eq_ofReal_exp_sum fun i ↦ f (x i)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2.le)
  have hmarkov : c * mμ (empiricalMeasureOfFintype ⁻¹' U) ≤ ENNReal.ofReal (Z ^ (n + 1)) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans <|
      (mul_meas_ge_le_lintegral₀ (Finset.measurable_prod _ fun i _ ↦
        hgm.comp (measurable_pi_apply i)).aemeasurable c).trans hG_int.le
  let w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (α + Real.log Z))))
  calc mμ (empiricalMeasureOfFintype ⁻¹' U)
      = w * (c * mμ (empiricalMeasureOfFintype ⁻¹' U)) := by
        rw [← mul_assoc, ofReal_exp_neg_mul_cancel, one_mul]
    _ ≤ w * ENNReal.ofReal (Z ^ (n + 1)) := mul_le_mul_of_nonneg_left hmarkov bot_le
    _ = ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * α))) := by
        have hZpow : Real.exp ((n + 1 : ℝ) * (α + Real.log Z)) =
            Real.exp ((n + 1 : ℝ) * α) * Z ^ (n + 1) := by
          rw [mul_add, Real.exp_add, show (n + 1 : ℝ) * Real.log Z =
              ((n + 1 : ℕ) : ℝ) * Real.log Z by push_cast; rfl,
            Real.exp_natCast_mul, Real.exp_log hZ_pos]
        dsimp only [w]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_neg, hZpow, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_pos hZ_pos _).ne', mul_one, ← Real.exp_neg]

/-- **Compact-set upper bound for Sanov's theorem on Polish Borel spaces.** For every probability
measure `μ` on a Polish Borel space `E` and every compact subset `K ⊆ ProbabilityMeasure E`,
`limsup ((n + 1)⁻¹ * log μ_n K) ≤ -inf_{ν ∈ K} sanovRate μ ν`. -/
theorem limsup_empiricalMeasure_isCompact_le (μ : ProbabilityMeasure E)
    {K : Set (ProbabilityMeasure E)} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          empiricalMeasureOfFintype) K)) atTop ≤
      -((⨅ ν ∈ K, sanovRate μ ν : ℝ≥0∞) : EReal) := by
  let laws : ℕ → Measure (ProbabilityMeasure E) := fun n ↦
    (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype
  change limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (laws n K)) atTop ≤ -((⨅ ν ∈ K, sanovRate μ ν : ℝ≥0∞) : EReal)
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · exact (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (speed_nonneg_ereal n)
        ((ENNReal.log_monotone (prob_le_one (μ := laws n))).trans_eq ENNReal.log_one))).trans
      ((limsup_const _).trans_le (EReal.coe_nonneg.2 hz0))
  · set α : ℝ := -z
    have hinf_gt : ENNReal.ofReal α < ⨅ ν ∈ K, sanovRate μ ν :=
      ofReal_neg_lt_of_neg_lt (neg_pos.2 hzn).le hz
    choose f hf using fun ν : K ↦ show ∃ f : E →ᵇ ℝ,
        α < ∫ y, f y ∂(ν.val : Measure E) - Real.log (∫ y, Real.exp (f y) ∂(μ : Measure E)) by
      have hkl : ENNReal.ofReal α < klDiv (ν.val : Measure E) (μ : Measure E) := by
        rw [← sanovRate_def]; exact hinf_gt.trans_le (biInf_le (sanovRate μ) ν.property)
      rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp] at hkl
      obtain ⟨f, hf⟩ := lt_iSup_iff.1 hkl
      exact ⟨f, lt_of_not_ge fun hle ↦ hf.not_ge (ENNReal.ofReal_le_ofReal hle)⟩
    let U : K → Set (ProbabilityMeasure E) := fun ν ↦
      {τ | α < ∫ y, f ν y ∂(τ : Measure E) - Real.log (∫ y, Real.exp (f ν y) ∂(μ : Measure E))}
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun ν ↦ isOpen_lt continuous_const
      ((ProbabilityMeasure.continuous_integral (f ν)).sub
        continuous_const)) fun ν hν ↦ Set.mem_iUnion.2 ⟨⟨ν, hν⟩, hf ⟨ν, hν⟩⟩
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono ht))
        (speed_nonneg_ereal n))).trans ?_
    rw [limsup_mul_log_measure_biUnion_finset speed_tendsto_zero
      (Eventually.of_forall speed_pos) laws t U]
    refine Finset.sup_le fun ν _ ↦ (limsup_le_limsup (Eventually.of_forall fun n ↦
      ((mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (map_empirical_boundedContinuous_open_le μ (f ν) α n))
        (speed_nonneg_ereal n)).trans (speed_mul_log_ofReal_exp_le n α)).trans_eq
        (by congr 1; simp [α]))).trans_eq (limsup_const _)

end CompactUpperBound

/-! ### 5. Open-set lower bound via change of measure and strong law of large numbers -/

section OpenLowerBound

private lemma coe_toWeakDualBCNN_eq_integral {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (τ : ProbabilityMeasure E) (g : E →ᵇ ℝ≥0) :
    ((τ.toWeakDualBCNN g : ℝ≥0) : ℝ) = ∫ y, (g y : ℝ) ∂(τ : Measure E) := by
  have hmeas : Measurable fun y : E ↦ (g y : ℝ) :=
    NNReal.continuous_coe.measurable.comp g.continuous.measurable
  rw [ProbabilityMeasure.toWeakDualBCNN_apply, ← ENNReal.coe_toReal,
    ENNReal.coe_toNNReal (g.lintegral_lt_top_of_nnreal (τ : Measure E)).ne,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
      hmeas.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm)

private lemma strong_law_ae_infinitePi {E : Type*} [MeasurableSpace E] {ν : ProbabilityMeasure E}
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (ν : Measure E)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E)),
      Tendsto (fun n : ℕ ↦ (∑ i : Fin (n + 1), f (ω i)) / (n + 1 : ℝ)) atTop
        (𝓝 (∫ y, f y ∂(ν : Measure E))) := by
  let P : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E)
  let X : ℕ → (ℕ → E) → ℝ := fun k ω ↦ f (ω k)
  have heval : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → E ↦ ω k) P (ν : Measure E) := fun k ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (ν : Measure E)) k
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun _ _ hij ↦
    ((iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun hij).comp
      hf_meas hf_meas
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    { aemeasurable_fst := (hf_meas.comp (measurable_pi_apply k)).aemeasurable
      aemeasurable_snd := (hf_meas.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change Measure.map (f ∘ fun ω : ℕ → E ↦ ω k) P = Measure.map (f ∘ fun ω : ℕ → E ↦ ω 0) P
        rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable
            (measurable_pi_apply k).aemeasurable, ← AEMeasurable.map_map_of_aemeasurable
            hf_meas.aemeasurable (measurable_pi_apply 0).aemeasurable,
          (heval k).map_eq, (heval 0).map_eq] }
  filter_upwards [strong_law_ae_real X ((heval 0).integrable_comp_of_integrable hf_int) hpair
    hident] with ω hω
  have hmean : ∫ x : ℕ → E, f (x 0) ∂P = ∫ y, f y ∂(ν : Measure E) := by
    rw [← (heval 0).map_eq,
      integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable]
  dsimp only [X] at hω
  change Tendsto (fun n ↦ (∑ i ∈ Finset.range n, f (ω i)) / ↑n) atTop
      (𝓝 (∫ x : ℕ → E, f (x 0) ∂P)) at hω
  rw [hmean] at hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  congr 1; exact (Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) (n + 1)).symm

private lemma pi_eq_infinitePi_preimage {E : Type*} [MeasurableSpace E] (ν : ProbabilityMeasure E)
    (n : ℕ) {S : Set (Fin (n + 1) → E)} (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure E)) S =
      (Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E))
        ((fun (ω : ℕ → E) (i : Fin (n + 1)) ↦ ω i) ⁻¹' S) := by
  let P : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E)
  have hpi : HasLaw (fun (ω : ℕ → E) (i : Fin (n + 1)) ↦ ω i)
      (Measure.pi fun _ : Fin (n + 1) ↦ (ν : Measure E)) P :=
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ (ν : Measure E)) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (ν : Measure E)) i).hasLaw
  have hproj : Measurable fun (ω : ℕ → E) (i : Fin (n + 1)) ↦ ω i :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
  rw [← hpi.map_eq, Measure.map_apply hproj hS]

private lemma ae_eventually_mem_open_empiricalMeasure {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ν : ProbabilityMeasure E)
    {G : Set (ProbabilityMeasure E)} (hG : IsOpen G) (hνG : ν ∈ G) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E)),
      ∀ᶠ n : ℕ in atTop, empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ ω i) ∈ G := by
  let Φ : ProbabilityMeasure E → (E →ᵇ ℝ≥0) → ℝ≥0 := fun τ ↦ τ.toWeakDualBCNN
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (E →ᵇ ℝ≥0) ↦
        (φ : (E →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (Topology.IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := E)) rfl).comp
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).isInducing
  obtain ⟨W, hW, hGW⟩ := hΦ.isOpen_iff.1 hG
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hW (Φ ν) (by rwa [← Set.mem_preimage, hGW])
  have hg_ae : ∀ g ∈ I, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E)),
      ∀ᶠ n : ℕ in atTop,
        Φ (empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ ω i)) g ∈ u g := fun g hgI ↦ by
    have hgm : Measurable fun y : E ↦ (g y : ℝ) :=
      NNReal.continuous_coe.measurable.comp g.continuous.measurable
    have hgi : Integrable (fun y : E ↦ (g y : ℝ)) (ν : Measure E) :=
      ⟨hgm.aestronglyMeasurable, by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal] using g.lintegral_lt_top_of_nnreal (ν : Measure E)⟩
    filter_upwards [strong_law_ae_infinitePi hgm hgi] with ω hω
    have htend : Tendsto (fun n : ℕ ↦
        Φ (empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ ω i)) g) atTop (𝓝 (Φ ν g)) := by
      rw [← NNReal.tendsto_coe, coe_toWeakDualBCNN_eq_integral ν g]
      refine hω.congr fun n ↦ ?_
      rw [coe_toWeakDualBCNN_eq_integral,
        integral_empiricalMeasureOfFintype (f := fun y : E ↦ (g y : ℝ))
          (NNReal.continuous_coe.comp g.continuous).stronglyMeasurable,
        Fintype.card_fin, smul_eq_mul, div_eq_inv_mul]; push_cast; rfl
    exact htend.eventually ((hu g hgI).1.mem_nhds (hu g hgI).2)
  filter_upwards [(ae_ball_iff I.countable_toSet).2 hg_ae] with ω hω
  exact (I.eventually_all.2 hω).mono fun n hn ↦ by rw [← hGW]; exact hIu hn

private lemma measurableSet_sanovGoodSet {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : ProbabilityMeasure E)
    {G : Set (ProbabilityMeasure E)} (hG : IsOpen G) (c : ℝ) (n : ℕ) :
    MeasurableSet {x : Fin (n + 1) → E | empiricalMeasureOfFintype x ∈ G ∧
      (∀ i : Fin (n + 1), (ν : Measure E).rnDeriv (μ : Measure E) (x i) ≠ 0 ∧
        (ν : Measure E).rnDeriv (μ : Measure E) (x i) ≠ ∞) ∧
      (∑ i : Fin (n + 1), llr (ν : Measure E) (μ : Measure E) (x i)) ≤ (n + 1 : ℝ) * c} := by
  have h2 : MeasurableSet {x : Fin (n + 1) → E |
      ∀ i, (ν : Measure E).rnDeriv (μ : Measure E) (x i) ≠ 0 ∧
        (ν : Measure E).rnDeriv (μ : Measure E) (x i) ≠ ∞} := by
    convert MeasurableSet.iInter fun i : Fin (n + 1) ↦
      ((Measure.measurable_rnDeriv (ν : Measure E) (μ : Measure E)).comp
        (measurable_pi_apply i)) ((measurableSet_singleton 0).compl.inter
          (measurableSet_singleton ∞).compl) using 1
    ext; simp
  exact (measurable_empiricalMeasureOfFintype hG.measurableSet).inter <| h2.inter <|
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_llr (ν : Measure E) (μ : Measure E)).comp (measurable_pi_apply i))
      measurable_const

private lemma changeOfMeasure_empiricalMeasure_lower {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {μ ν : ProbabilityMeasure E}
    (hac : (ν : Measure E) ≪ (μ : Measure E)) {G : Set (ProbabilityMeasure E)} (hG : IsOpen G)
    (c : ℝ) (n : ℕ) :
    let f : E → ℝ≥0∞ := (ν : Measure E).rnDeriv (μ : Measure E)
    let S : Set (Fin (n + 1) → E) :=
      {x | empiricalMeasureOfFintype x ∈ G ∧
        (∀ i : Fin (n + 1), f (x i) ≠ 0 ∧ f (x i) ≠ ∞) ∧
        (∑ i : Fin (n + 1), llr (ν : Measure E) (μ : Measure E) (x i)) ≤ (n + 1 : ℝ) * c}
    ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))) *
        Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure E)) S ≤
      ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype) G := by
  intro f S
  have hS_meas : MeasurableSet S := measurableSet_sanovGoodSet μ ν hG c n
  let mμ : Measure (Fin (n + 1) → E) := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)
  let mν : Measure (Fin (n + 1) → E) := Measure.pi fun _ : Fin (n + 1) ↦ (ν : Measure E)
  have hpi_dens : mν = mμ.withDensity (fun x : Fin (n + 1) → E ↦ ∏ i, f (x i)) := by
    have : ∀ _ : Fin (n + 1), SigmaFinite ((μ : Measure E).withDensity f) := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hac]; infer_instance
    have hfactor : (fun _ : Fin (n + 1) ↦ (μ : Measure E).withDensity f) =
        fun _ ↦ (ν : Measure E) := funext fun _ ↦ Measure.withDensity_rnDeriv_eq _ _ hac
    simpa [hfactor, mμ, mν] using
      TauCeti.pi_withDensity (fun _ : Fin (n + 1) ↦ (μ : Measure E)) (f := fun _ ↦ f)
        (fun _ ↦ Measure.measurable_rnDeriv _ _)
  have hupper : mν S ≤ ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * c)) * mμ S := by
    rw [hpi_dens, withDensity_apply _ hS_meas]
    refine (setLIntegral_mono' hS_meas fun x hx ↦ ?_).trans_eq (setLIntegral_const _ _)
    rw [show (∏ i : Fin (n + 1), f (x i)) = ENNReal.ofReal (Real.exp
        (∑ i : Fin (n + 1), llr (ν : Measure E) (μ : Measure E) (x i))) by
      rw [← prod_ofReal_exp_eq_ofReal_exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [llr_def, Real.exp_log (ENNReal.toReal_pos (hx.2.1 i).1 (hx.2.1 i).2),
          ENNReal.ofReal_toReal (hx.2.1 i).2]]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx.2.2)
  have hmul := mul_le_mul_of_nonneg_left hupper (bot_le :
    (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))))
  rw [← mul_assoc, ofReal_exp_neg_mul_cancel, one_mul] at hmul
  rw [Measure.map_apply measurable_empiricalMeasureOfFintype hG.measurableSet]
  exact hmul.trans (measure_mono fun _ hx ↦ hx.1)

private lemma ae_rnDeriv_ne_zero_and_ne_top {E : Type*} [MeasurableSpace E]
    {μ ν : ProbabilityMeasure E} (hac : (ν : Measure E) ≪ (μ : Measure E)) :
    ∀ᵐ y ∂(ν : Measure E),
      (ν : Measure E).rnDeriv (μ : Measure E) y ≠ 0 ∧
      (ν : Measure E).rnDeriv (μ : Measure E) y ≠ ∞ := by
  let f : E → ℝ≥0∞ := (ν : Measure E).rnDeriv (μ : Measure E)
  have hne0 : ∀ᵐ y ∂(ν : Measure E), f y ≠ 0 := by
    rw [ae_iff]; push Not
    have h0 : MeasurableSet {y : E | f y = 0} :=
      (Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_apply _ h0,
      setLIntegral_congr_fun h0 fun _ hy ↦ hy]; simp
  filter_upwards [hac (Measure.rnDeriv_lt_top (ν : Measure E) (μ : Measure E)), hne0]
    with _ h1 h2 using ⟨h2, h1.ne⟩

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma le_liminf_empiricalMeasure_point (μ ν : ProbabilityMeasure E)
    {G : Set (ProbabilityMeasure E)} (hG : IsOpen G) (hνG : ν ∈ G) :
    -((sanovRate μ ν : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          empiricalMeasureOfFintype) G)) atTop := by
  by_cases htop : sanovRate μ ν = ∞
  · simp [htop]
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1
    (by rwa [← sanovRate_def] : klDiv (ν : Measure E) (μ : Measure E) ≠ ∞)
  set D : ℝ := (sanovRate μ ν).toReal
  have hD_eq : D = ∫ y, llr (ν : Measure E) (μ : Measure E) y ∂(ν : Measure E) := by
    have hnn := integral_llr_add_sub_measure_univ_nonneg hac hint
    simp only [probReal_univ, add_sub_cancel_right] at hnn
    dsimp only [D]; rw [sanovRate_def, klDiv_of_ac_of_integrable hac hint]
    simpa only [probReal_univ, add_sub_cancel_right] using ENNReal.toReal_ofReal hnn
  rw [← EReal.coe_ennreal_toReal htop]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
  have hr_lt : r < -D := by rw [← EReal.coe_neg] at hr; exact EReal.coe_lt_coe_iff.1 hr
  set ε : ℝ := (-D - r) / 2
  let E_set : (n : ℕ) → Set (Fin (n + 1) → E) := fun n ↦
    {x | empiricalMeasureOfFintype x ∈ G ∧
      (∀ i : Fin (n + 1), (ν : Measure E).rnDeriv (μ : Measure E) (x i) ≠ 0 ∧
        (ν : Measure E).rnDeriv (μ : Measure E) (x i) ≠ ∞) ∧
      (∑ i : Fin (n + 1), llr (ν : Measure E) (μ : Measure E) (x i)) ≤ (n + 1 : ℝ) * (D + ε)}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E_set n) := fun n ↦
    measurableSet_sanovGoodSet μ ν hG (D + ε) n
  let P : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ (ν : Measure E)
  let B : ℕ → Set (ℕ → E) := fun n ↦ (fun (ω : ℕ → E) (i : Fin (n + 1)) ↦ ω i) ⁻¹' E_set n
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (measurable_pi_iff.2 fun i : Fin (n + 1) ↦ measurable_pi_apply (i : ℕ)) (hE_meas n)
  have hB_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∈ B n := by
    have hgood := ae_all_iff.2 fun k : ℕ ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (ν : Measure E)) k).quasiMeasurePreserving.ae (ae_rnDeriv_ne_zero_and_ne_top hac)
    filter_upwards [hgood, strong_law_ae_infinitePi (measurable_llr _ _) hint,
      ae_eventually_mem_open_empiricalMeasure ν hG hνG] with ω hg hl ho
    rw [← hD_eq] at hl
    filter_upwards [ho, hl.eventually (Iio_mem_nhds (lt_add_of_pos_right D
      (div_pos (sub_pos.2 hr_lt) two_pos)))] with n hno hnl
    exact ⟨hno, fun i ↦ hg i, ((div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).1 hnl).le.trans_eq
      (mul_comm _ _)⟩
  have hfatou : (1 : ℝ≥0∞) ≤ liminf (fun n ↦ P (B n)) atTop := by
    have hae : ∀ᵐ ω ∂P,
        (1 : ℝ≥0∞) = liminf (fun n ↦ (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) atTop := by
      filter_upwards [hB_ae] with ω hω
      have hev : (fun n ↦ (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =ᶠ[atTop] fun _ ↦ 1 :=
        hω.mono fun n hn ↦ by simp [hn]
      rw [liminf_congr hev, liminf_const]
    calc (1 : ℝ≥0∞) = ∫⁻ _ : ℕ → E, 1 ∂P := by simp
      _ = ∫⁻ ω, liminf (fun n ↦ (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) atTop ∂P :=
          lintegral_congr_ae hae
      _ ≤ liminf (fun n ↦ ∫⁻ ω, (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) atTop :=
          lintegral_liminf_le fun n ↦ measurable_const.indicator (hB_meas n)
      _ = liminf (fun n ↦ P (B n)) atTop := by
          simp_rw [lintegral_indicator (hB_meas _), setLIntegral_const, one_mul]
  have hhalf : ∀ᶠ n : ℕ in atTop, (2 : ℝ≥0∞)⁻¹ < P (B n) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (by norm_num) hfatou)
  have htail : ∀ᶠ n : ℕ in atTop, -(D + ε) + ((n + 1 : ℝ))⁻¹ * Real.log (2⁻¹) > r := by
    have hlog_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (2⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log (2⁻¹))
    exact (tendsto_const_nhds.add hlog_inv).eventually (Ioi_mem_nhds (by dsimp only [ε]; linarith))
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hhalf, htail] with n hn_half hn_tail
  have h1 : ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (D + ε)))) * (2 : ℝ≥0∞)⁻¹ ≤
      ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype) G :=
    (mul_le_mul_of_nonneg_left hn_half.le bot_le).trans <| by
      rw [← pi_eq_infinitePi_preimage ν n (hE_meas n)]
      exact changeOfMeasure_empiricalMeasure_lower hac hG (D + ε) n
  have hmono := mul_le_mul_of_nonneg_left (ENNReal.log_monotone h1) (speed_nonneg_ereal n)
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
    ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_add, speed_coe_ereal,
    ← EReal.coe_mul] at hmono
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hmono
  have hcalc : ((n + 1 : ℝ))⁻¹ * (-((n + 1 : ℝ) * (D + ε)) + Real.log 2⁻¹) =
      -(D + ε) + ((n + 1 : ℝ))⁻¹ * Real.log 2⁻¹ := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- **Open-set lower bound for Sanov's theorem on Polish Borel spaces.** For every probability
measure `μ` on a Polish Borel space `E` and every open subset `G ⊆ ProbabilityMeasure E`,
`-inf_{ν ∈ G} sanovRate μ ν ≤ liminf ((n + 1)⁻¹ * log μ_n G)`. -/
theorem le_liminf_empiricalMeasure_isOpen (μ : ProbabilityMeasure E)
    {G : Set (ProbabilityMeasure E)} (hG : IsOpen G) :
    -((⨅ ν ∈ G, sanovRate μ ν : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          empiricalMeasureOfFintype) G)) atTop := by
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  exact le_iInf fun ν ↦ by
    rw [EReal.coe_ennreal_iInf]
    exact le_iInf fun hνG ↦ EReal.neg_le.1 (le_liminf_empiricalMeasure_point μ ν hG hνG)

end OpenLowerBound

/-! ### 6. Weak and full Sanov's theorem on Polish Borel spaces -/

section SanovPolishTheorem

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Weak Sanov large deviation principle on Polish Borel spaces.** -/
theorem hasWeakLDP_empiricalMeasure_polish (μ : ProbabilityMeasure E) :
    HasWeakLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        empiricalMeasureOfFintype) (sanovRate μ) where
  lowerSemicontinuous := (isGoodRateFunction_sanovRate_polish μ).lowerSemicontinuous
  lower_bound G hG := sInf_image (f := sanovRate μ) (s := G) ▸
    le_liminf_empiricalMeasure_isOpen μ hG
  upper_bound K hK := sInf_image (f := sanovRate μ) (s := K) ▸
    limsup_empiricalMeasure_isCompact_le μ hK

/-- **Sanov's large deviation theorem on Polish Borel spaces.** For any probability measure `μ` on
a Polish Borel space `E`, the empirical probability measures
`(Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype` satisfy the full
large deviation principle on `ProbabilityMeasure E` at speed `(n + 1)⁻¹` with good rate function
`sanovRate μ`. -/
theorem hasLDP_empiricalMeasure_polish (μ : ProbabilityMeasure E) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        empiricalMeasureOfFintype) (sanovRate μ) :=
  (hasWeakLDP_empiricalMeasure_polish μ).hasLDP_of_isExponentiallyTight speed_tendsto_zero
    (isExponentiallyTight_empiricalMeasure_polish μ)

/-- **Sanov's large deviation theorem on Polish Borel spaces (i.i.d. random variable form).** For
independent and identically distributed `X : ℕ → Ω → E` with common law `μ` on a Polish Borel space
`E`, `P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)` satisfies the full large deviation
principle at speed `(n + 1)⁻¹` with good rate function `sanovRate μ`. -/
theorem hasLDP_empiricalMeasure_polish_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E} {μ : ProbabilityMeasure E}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure E) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) (sanovRate μ) := by
  rw [show (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) =
      fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype from
    funext fun n ↦ map_empiricalMeasure_eq_map_pi hind hX n]
  exact hasLDP_empiricalMeasure_polish μ

end SanovPolishTheorem

/-! ### 7. Gaussian witness and weak non-continuity of `sanovRate` on `ℝ` -/

section GaussianWitnesses

/-- Active domain-authentic witness of Sanov's theorem on `ℝ` for the standard Gaussian law
`gaussianReal 0 1`. -/
theorem hasLDP_empiricalMeasure_gaussianReal :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦
        ((gaussianReal 0 1).toProbabilityMeasure : Measure ℝ)).map empiricalMeasureOfFintype)
      (sanovRate (gaussianReal 0 1).toProbabilityMeasure) :=
  hasLDP_empiricalMeasure_polish (gaussianReal 0 1).toProbabilityMeasure

private def mixProbMeasure {α : Type*} [MeasurableSpace α] (a : ℝ≥0) (ha : a ≤ 1)
    (μ τ : ProbabilityMeasure α) : ProbabilityMeasure α :=
  have : IsProbabilityMeasure
      (((1 - a : ℝ≥0) : ℝ≥0∞) • (μ : Measure α) + (a : ℝ≥0∞) • (τ : Measure α)) :=
    ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.coe_add, tsub_add_cancel_of_le ha, ENNReal.coe_one]⟩
  (((1 - a : ℝ≥0) : ℝ≥0∞) • (μ : Measure α) + (a : ℝ≥0∞) • (τ : Measure α)).toProbabilityMeasure

private lemma mixProbMeasure_toMeasure {α : Type*} [MeasurableSpace α] (a : ℝ≥0) (ha : a ≤ 1)
    (μ τ : ProbabilityMeasure α) :
    (mixProbMeasure a ha μ τ : Measure α) =
      ((1 - a : ℝ≥0) : ℝ≥0∞) • (μ : Measure α) + (a : ℝ≥0∞) • (τ : Measure α) := rfl

private lemma mixWeight_le_one (n : ℕ) : ((n + 2 : ℝ≥0))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by norm_cast; omega)

private lemma tendsto_mixWeight_zero : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp only [Function.comp_apply, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_ofNat, one_div]; push_cast; ring_nf

private lemma tendsto_mixProbMeasure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : ProbabilityMeasure α) {a : ℕ → ℝ≥0} (ha : ∀ n, a n ≤ 1)
    (ha0 : Tendsto a atTop (𝓝 0)) (τ : ℕ → ProbabilityMeasure α) :
    Tendsto (fun n ↦ mixProbMeasure (a n) (ha n) μ (τ n)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (NNReal.tendsto_coe.2 ha0).mul_const (2 * ‖f‖))
  rw [mixProbMeasure_toMeasure,
    integral_add_measure ((f.integrable _).smul_measure ENNReal.coe_ne_top)
      ((f.integrable _).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, NNReal.coe_sub (ha n), NNReal.coe_one, smul_eq_mul]
  rw [show (1 - (a n : ℝ)) * (∫ x, f x ∂(μ : Measure α)) +
      (a n : ℝ) * (∫ x, f x ∂(τ n : Measure α)) - ∫ x, f x ∂(μ : Measure α) =
      (a n : ℝ) * ((∫ x, f x ∂(τ n : Measure α)) - ∫ x, f x ∂(μ : Measure α)) by ring,
    norm_mul, Real.norm_of_nonneg (a n).coe_nonneg]
  have hbd : ∀ ρ : ProbabilityMeasure α, ‖∫ x, f x ∂(ρ : Measure α)‖ ≤ ‖f‖ := fun ρ ↦
    (norm_integral_le_integral_norm _).trans <| (integral_mono (f.integrable _).norm
      (integrable_const _) f.norm_coe_le_norm).trans_eq (by simp)
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add (hbd _) (hbd _)).trans_eq (by ring))) (a n).coe_nonneg

/-- Atomic perturbation sequence converging weakly to `gaussianReal 0 1` while having infinite
Sanov rate at every step `n`. -/
theorem exists_tendsto_sanovRate_eq_top_gaussianReal :
    ∃ ρ : ℕ → ProbabilityMeasure ℝ,
      Tendsto ρ atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) ∧
        ∀ n : ℕ, sanovRate (gaussianReal 0 1).toProbabilityMeasure (ρ n) = ∞ := by
  let γ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  let δ : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
  refine ⟨fun n ↦ mixProbMeasure ((n + 2 : ℝ≥0))⁻¹ (mixWeight_le_one n) γ δ,
    tendsto_mixProbMeasure γ mixWeight_le_one tendsto_mixWeight_zero (fun _ ↦ δ), fun n ↦ ?_⟩
  refine sanovRate_of_not_ac fun hac ↦ ?_
  have hγ0 : (γ : Measure ℝ) {0} = 0 := by
    change gaussianReal 0 1 {0} = 0
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.2 (by simp)]; simp
  have hρ0 : (mixProbMeasure ((n + 2 : ℝ≥0))⁻¹ (mixWeight_le_one n) γ δ : Measure ℝ) {0} ≠ 0 := by
    rw [mixProbMeasure_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hγ0, mul_zero, zero_add]
    change (((((n + 2 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac (0 : ℝ) {0}) ≠ 0
    simp
  exact hρ0 (hac hγ0)

/-- The Sanov rate functional `sanovRate (gaussianReal 0 1).toProbabilityMeasure` is not continuous
at `(gaussianReal 0 1).toProbabilityMeasure` for the weak topology on `ProbabilityMeasure ℝ`. -/
theorem not_continuousAt_sanovRate_gaussianReal :
    ¬ ContinuousAt (sanovRate (gaussianReal 0 1).toProbabilityMeasure)
        (gaussianReal 0 1).toProbabilityMeasure := fun hcont ↦ by
  obtain ⟨ρ, hρ_lim, hρ_top⟩ := exists_tendsto_sanovRate_eq_top_gaussianReal
  exact ENNReal.top_ne_zero <| tendsto_nhds_unique tendsto_const_nhds <|
    show Tendsto (fun _ : ℕ ↦ (∞ : ℝ≥0∞)) atTop (𝓝 (0 : ℝ≥0∞)) by
      simpa [Function.comp_def, sanovRate_self, hρ_top] using hcont.tendsto.comp hρ_lim

/-- The Sanov rate functional `sanovRate (gaussianReal 0 1).toProbabilityMeasure` is not continuous
for the weak topology on `ProbabilityMeasure ℝ`. -/
theorem not_continuous_sanovRate_gaussianReal :
    ¬ Continuous (sanovRate (gaussianReal 0 1).toProbabilityMeasure) :=
  fun h ↦ not_continuousAt_sanovRate_gaussianReal h.continuousAt

private lemma gaussianReal_Ici_pos (r : ℝ) : (0 : ℝ≥0∞) < gaussianReal 0 1 (Set.Ici r) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ measurableSet_Ici]
  exact (setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).2 <|
    lt_of_lt_of_le (pos_iff_ne_zero.2 (by simp))
      (measure_mono fun x hx ↦ ⟨(gaussianPDF_pos 0 one_ne_zero x).ne', hx⟩)

/-- Finite-KL perturbation sequence converging weakly to `gaussianReal 0 1`: every `ν n` has finite
Sanov rate (`sanovRate γ (ν n) ≠ ∞`), yet `(sanovRate γ (ν n)).toReal → +∞`. -/
theorem exists_tendsto_sanovRate_ne_top_tendsto_atTop_gaussianReal :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      Tendsto ν atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) ∧
        (∀ n : ℕ, sanovRate (gaussianReal 0 1).toProbabilityMeasure (ν n) ≠ ∞) ∧
        Tendsto (fun n : ℕ ↦
          (sanovRate (gaussianReal 0 1).toProbabilityMeasure (ν n)).toReal) atTop atTop := by
  let γ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  have hIci_lim : Tendsto (fun k : ℕ ↦ (γ : Measure ℝ) (Set.Ici (k : ℝ))) atTop (𝓝 0) := by
    have hempty : (⋂ k : ℕ, Set.Ici (k : ℝ)) = ∅ := by
      ext x; simpa only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
        using exists_nat_gt x
    simpa [Function.comp_def, hempty] using tendsto_measure_iInter_atTop
      (fun k : ℕ ↦ (measurableSet_Ici : MeasurableSet (Set.Ici (k : ℝ))).nullMeasurableSet)
      (fun a b hab ↦ Set.Ici_subset_Ici.2 (Nat.cast_le.2 hab)) ⟨0, measure_ne_top _ _⟩
  choose k hk_lt using fun n : ℕ ↦ (hIci_lim.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.2 (Real.exp_pos (-((n + 2 : ℝ) ^ 2)))))).exists
  let s : ℕ → Set ℝ := fun n ↦ Set.Ici (k n : ℝ)
  have hs_ne0 : ∀ n, (γ : Measure ℝ) (s n) ≠ 0 := fun n ↦ (gaussianReal_Ici_pos (k n : ℝ)).ne'
  have hs_netop : ∀ n, (γ : Measure ℝ) (s n) ≠ ∞ := fun n ↦ measure_ne_top _ _
  let dens : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (s n).indicator fun _ ↦ ((γ : Measure ℝ) (s n))⁻¹
  let τ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    have : IsProbabilityMeasure ((γ : Measure ℝ).withDensity (dens n)) := ⟨by
      rw [withDensity_apply _ .univ, Measure.restrict_univ, lintegral_indicator measurableSet_Ici,
        setLIntegral_const, ENNReal.inv_mul_cancel (hs_ne0 n) (hs_netop n)]⟩
    ((γ : Measure ℝ).withDensity (dens n)).toProbabilityMeasure
  have hτ_kl_ne_top : ∀ n, klDiv (τ n : Measure ℝ) (γ : Measure ℝ) ≠ ∞ := fun n ↦ by
    have hac : (τ n : Measure ℝ) ≪ (γ : Measure ℝ) := withDensity_absolutelyContinuous _ _
    have hrn : (τ n : Measure ℝ).rnDeriv (γ : Measure ℝ) =ᵐ[(γ : Measure ℝ)] dens n :=
      Measure.rnDeriv_withDensity _ (measurable_const.indicator measurableSet_Ici)
    have hsupp : ∀ᵐ x ∂(τ n : Measure ℝ), x ∈ s n := by
      rw [ae_iff]; change ((γ : Measure ℝ).withDensity (dens n)) (s n)ᶜ = 0
      rw [withDensity_apply _ measurableSet_Ici.compl,
        setLIntegral_congr_fun measurableSet_Ici.compl fun _ hx ↦ indicator_of_notMem hx _,
        lintegral_zero]
    have hllr_ae : llr (τ n : Measure ℝ) (γ : Measure ℝ) =ᵐ[(τ n : Measure ℝ)]
        fun _ ↦ Real.log (((γ : Measure ℝ) (s n))⁻¹).toReal := by
      filter_upwards [hac hrn, hsupp] with x hx hxs
      rw [llr_def]; dsimp only; rw [hx]; simp [dens, hxs]
    exact klDiv_ne_top hac ((integrable_const _).congr hllr_ae.symm)
  let ν : ℕ → ProbabilityMeasure ℝ := fun n ↦
    mixProbMeasure ((n + 2 : ℝ≥0))⁻¹ (mixWeight_le_one n) γ (τ n)
  have hfin : ∀ n, sanovRate γ (ν n) ≠ ∞ := fun n ↦ by
    rw [sanovRate_def, mixProbMeasure_toMeasure]
    have hle := TauCeti.klDiv_smul_add_smul_le (μ := (γ : Measure ℝ)) (ν := (τ n : Measure ℝ))
      (ρ := (γ : Measure ℝ)) (tsub_add_cancel_of_le (mixWeight_le_one n))
    rw [klDiv_self, mul_zero, zero_add] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hτ_kl_ne_top n)) hle
  have hlower : ∀ n : ℕ, (n + 1 : ℝ) ≤ (sanovRate γ (ν n)).toReal := fun n ↦ by
    set t : ℝ := (n + 2 : ℝ) ^ 2
    have hent := TauCeti.ofReal_mul_measureReal_sub_le_klDiv
      (μ := (ν n : Measure ℝ)) (ν := (γ : Measure ℝ)) (s := s n) t
    have hνs : ((n + 2 : ℝ))⁻¹ ≤ (ν n : Measure ℝ).real (s n) := by
      have hτs : (τ n : Measure ℝ) (s n) = 1 := by
        change ((γ : Measure ℝ).withDensity (dens n)) (s n) = 1
        rw [withDensity_apply _ measurableSet_Ici, lintegral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici, inter_self, setLIntegral_const,
          ENNReal.inv_mul_cancel (hs_ne0 n) (hs_netop n)]
      have hge : (((((n + 2 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞)) ≤ (ν n : Measure ℝ) (s n) := by
        rw [show (ν n : Measure ℝ) = ((1 - ((n + 2 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • (γ : Measure ℝ) +
            ((((n + 2 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • (τ n : Measure ℝ) from rfl,
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hτs, mul_one]
        exact le_add_self
      have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hge
      rwa [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_ofNat] at hreal
    have hγs : (γ : Measure ℝ).real (s n) ≤ Real.exp (-t) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hk_lt n).le
    have h1 : (n + 2 : ℝ) ≤ t * (ν n : Measure ℝ).real (s n) := le_trans (le_of_eq <| by
      have hn : (n + 2 : ℝ) ≠ 0 := by positivity
      dsimp only [t]; rw [sq, mul_assoc, mul_inv_cancel₀ hn, mul_one])
      (mul_le_mul_of_nonneg_left hνs (by positivity : (0 : ℝ) ≤ t))
    have h2 : (Real.exp t - 1) * (γ : Measure ℝ).real (s n) ≤ 1 :=
      (mul_le_mul (sub_le_self _ zero_le_one) hγs measureReal_nonneg (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [← sanovRate_def] at hent
    exact (by linarith : (n + 1 : ℝ) ≤ t * (ν n : Measure ℝ).real (s n) -
      (Real.exp t - 1) * (γ : Measure ℝ).real (s n)).trans
        ((ENNReal.ofReal_le_iff_le_toReal (hfin n)).1 hent)
  exact ⟨ν, tendsto_mixProbMeasure γ mixWeight_le_one tendsto_mixWeight_zero τ, hfin,
    tendsto_atTop_mono hlower (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩

/-- The real-valued function `ν ↦ (sanovRate (gaussianReal 0 1).toProbabilityMeasure ν).toReal`
is not continuous on `ProbabilityMeasure ℝ` (witnessed by finite-KL perturbations whose KL diverges
to `+∞`). -/
theorem not_continuous_toReal_sanovRate_gaussianReal :
    ¬ Continuous (fun ν : ProbabilityMeasure ℝ ↦
      (sanovRate (gaussianReal 0 1).toProbabilityMeasure ν).toReal) := fun hcont ↦ by
  obtain ⟨ν, hν_lim, _, hν_top⟩ := exists_tendsto_sanovRate_ne_top_tendsto_atTop_gaussianReal
  exact not_tendsto_nhds_of_tendsto_atTop hν_top 0 <| by
    simpa [Function.comp_def, sanovRate_self] using (hcont.tendsto _).comp hν_lim

/-- Even restricted to the finite-entropy domain `{ν | sanovRate γ ν ≠ ∞}`, the real-valued Sanov
rate `ν ↦ (sanovRate γ ν).toReal` fails to be continuous at `γ = gaussianReal 0 1`. -/
theorem not_continuous_toReal_sanovRate_gaussianReal_finite :
    ¬ Continuous (fun ν : {ν : ProbabilityMeasure ℝ |
        sanovRate (gaussianReal 0 1).toProbabilityMeasure ν ≠ ∞} ↦
      (sanovRate (gaussianReal 0 1).toProbabilityMeasure ν.val).toReal) := fun hcont ↦ by
  obtain ⟨ν, hν_lim, hν_fin, hν_top⟩ := exists_tendsto_sanovRate_ne_top_tendsto_atTop_gaussianReal
  let S := {ν : ProbabilityMeasure ℝ | sanovRate (gaussianReal 0 1).toProbabilityMeasure ν ≠ ∞}
  let γ_sub : S := ⟨(gaussianReal 0 1).toProbabilityMeasure, by simp [S, sanovRate_self]⟩
  have hsub_lim : Tendsto (fun n ↦ (⟨ν n, hν_fin n⟩ : S)) atTop (𝓝 γ_sub) :=
    tendsto_subtype_rng.2 hν_lim
  exact not_tendsto_nhds_of_tendsto_atTop hν_top 0 <| by
    simpa [Function.comp_def, γ_sub, sanovRate_self] using (hcont.tendsto γ_sub).comp hsub_lim

end GaussianWitnesses

end TauCeti.Probability
