module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Finance.BinomialModel.Hedging
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.Distributions.Tilted

/-!
# Closed-Form CRR Option Pricing Formulas, Put--Call Parity, and Stock-Numéraire Esscher Tilt

This module derives the closed-form Cox--Ross--Rubinstein (CRR) option pricing formulas, put--call
parity, the stock-numéraire Esscher tilt bridge to `TauCeti.Probability.binomial_tilted_mul`, and
concrete two-period CRR witnesses on `Fin 2 → Bool`, building on
`PaperLib.Probability.Finance.BinomialModel.Hedging` and `ProbabilityTheory.callPayoff`:

1. Binomial pushforward law `ProbabilityTheory.map_crrUpCount_crrMeasure` and closed-form terminal
   spot payoff expectation `ProbabilityTheory.integral_crrStock_payoff`.
2. European call and put option prices `ProbabilityTheory.crrCallPrice` and
   `ProbabilityTheory.crrPutPrice`, expected terminal stock price
   `ProbabilityTheory.integral_crrStock_terminal`, and put--call parity
   `ProbabilityTheory.crrCallPrice_sub_crrPutPrice`.
3. Stock-numéraire up-probability `ProbabilityTheory.crrStockNumeraireProb`, its exponential
   Esscher tilt identity `ProbabilityTheory.binomial_tilted_crrRiskNeutralProb`, the closed-form
   two-tail CRR call formula `ProbabilityTheory.crrCallPrice_eq_sub_binomial_tails`, and positive
   and negative two-period CRR witnesses on `Fin 2 → Bool`.

## Main declarations

* `ProbabilityTheory.map_crrUpCount_crrMeasure`, `ProbabilityTheory.integral_crrStock_payoff`:
  pushforward of `crrMeasure N q` under `crrUpCount N` to `ProbabilityTheory.binomial N` and
  closed-form binomial sum for spot payoffs.
* `ProbabilityTheory.crrCallPrice`, `ProbabilityTheory.crrPutPrice`,
  `ProbabilityTheory.integral_crrStock_terminal`,
  `ProbabilityTheory.crrCallPrice_sub_crrPutPrice`: European call/put prices and put--call parity.
* `ProbabilityTheory.crrStockNumeraireProb`,
  `ProbabilityTheory.one_sub_crrStockNumeraireProb`,
  `ProbabilityTheory.crrStockNumeraireProb_mem_Ioo`,
  `ProbabilityTheory.binomial_tilted_crrRiskNeutralProb`,
  `ProbabilityTheory.crrCallPrice_eq_sub_binomial_tails`: stock-numéraire probability
  `(u / R) * q*`, Esscher binomial tilt identity, and closed-form CRR call tail formula.
* `ProbabilityTheory.exists_nontrivial_crr_two_period_call_and_delta`,
  `ProbabilityTheory.exists_nontrivial_crr_arbitrage_of_rate_ge_up`: concrete two-period CRR
  witnesses on `Fin 2 → Bool`.

## References

* Wanchaloem Wunkaew, Yuqing Liu, Kirill V. Golubnichiy, *Using the Newton-Raphson Method with
  Automatic Differentiation to Numerically Solve the Implied Volatility of Stock Options via the
  Binomial Model*, arXiv:2207.09033 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Finset
open scoped MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Closed-form CRR option pricing, put--call parity, and stock-numéraire Esscher tilt -/

section OptionPricingFormulas

private lemma card_crrUpCount_eq (N j : ℕ) :
    (univ.filter fun ω : Fin N → Bool ↦ crrUpCount N ω = j).card = N.choose j := by
  have hbij : (univ.filter fun ω : Fin N → Bool ↦ crrUpCount N ω = j).card =
      ((univ : Finset (Fin N)).powersetCard j).card := by
    refine Finset.card_bij (fun ω _ ↦ univ.filter fun i : Fin N ↦ ω i = true) ?_ ?_ ?_
    · intro ω hω
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [← (mem_filter.mp hω).2, crrUpCount_def]
      congr 1
      ext i
      simp
    · intro ω₁ _ ω₂ _ heq
      ext i
      have hiff := Finset.ext_iff.mp heq i
      simp only [mem_filter, mem_univ, true_and] at hiff
      cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp_all
    · intro s hs
      rw [mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [crrUpCount_def, ← hs.2]
        congr 1
        ext i
        simp
      · ext i
        simp
  rw [hbij, card_powersetCard, card_fin]

/-- Pushforward of `crrMeasure N q` under the terminal up-count `crrUpCount N` equals Mathlib's
native `ProbabilityTheory.binomial N ⟨q, hq⟩`. -/
theorem map_crrUpCount_crrMeasure (N : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    (crrMeasure N q).map (crrUpCount N) = binomial N ⟨q, hq⟩ := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton j),
    binomial_singleton]
  have hq_nonneg : ∀ ω : Fin N → Bool, 0 ≤ crrPathWeight q ω := fun ω ↦ by
    rw [crrPathWeight_def]
    exact mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _)
  let _ : IsProbabilityMeasure (crrMeasure N q) :=
    isProbabilityMeasure_crrMeasure N hq.1 hq.2
  have hreal : ((crrMeasure N q) (crrUpCount N ⁻¹' {j})).toReal =
      (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) := by
    have hind : ((crrMeasure N q) (crrUpCount N ⁻¹' {j})).toReal =
        ∫ ω, (crrUpCount N ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) ω ∂crrMeasure N q := by
      rw [integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _), setIntegral_const,
        Measure.real, smul_eq_mul, mul_one]
    rw [hind, crrMeasure_def, integral_finiteWeightMeasure hq_nonneg, dotProduct]
    have hpt : ∀ ω : Fin N → Bool,
        crrPathWeight q ω * (crrUpCount N ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) ω =
          if crrUpCount N ω = j then q ^ j * (1 - q) ^ (N - j) else 0 := fun ω ↦ by
      by_cases h : crrUpCount N ω = j
      · have hmem : ω ∈ crrUpCount N ⁻¹' {j} := h
        rw [Set.indicator_of_mem hmem, mul_one, ite_eq_left_of_eq_true _ _ (eq_true h),
          crrPathWeight_def, h]
      · have hnot : ω ∉ crrUpCount N ⁻¹' {j} := h
        rw [Set.indicator_of_notMem hnot, mul_zero, ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp_rw [hpt]
    rw [← sum_filter, sum_const, card_crrUpCount_eq, nsmul_eq_mul, mul_assoc]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (crrMeasure N q) _), hreal]

/-- **Closed-form binomial expectation formula for terminal CRR spot payoffs:** for `q ∈ [0, 1]` and
any spot payoff `h : ℝ → ℝ`, integrating `h (crrStock S₀ R u d N ω)` against `crrMeasure N q`
reduces to the `(N + 1)`-term binomial sum over `j ∈ Finset.range (N + 1)`. -/
theorem integral_crrStock_payoff (N : ℕ) (S₀ R u d : ℝ) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (h : ℝ → ℝ) :
    ∫ ω, h (crrStock S₀ R u d N ω) ∂crrMeasure N q =
      ∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
          h (S₀ * u ^ j * d ^ (N - j)) := by
  have hstock : (fun ω : Fin N → Bool ↦ h (crrStock S₀ R u d N ω)) =
      (fun j : ℕ ↦ h (S₀ * u ^ j * d ^ (N - j))) ∘ crrUpCount N := by
    ext ω
    simp [crrStock_eq_pow_crrUpCount S₀ R u d le_rfl]
  have hmap := map_crrUpCount_crrMeasure N hq
  rw [hstock]
  have hint : Integrable (fun j : ℕ ↦ h (S₀ * u ^ j * d ^ (N - j)))
      ((crrMeasure N q).map (crrUpCount N)) := by
    rw [hmap]
    exact integrable_binomial _
  rw [Function.comp_def,
    ← integral_map Measurable.of_discrete.aemeasurable hint.aestronglyMeasurable,
    hmap, integral_binomial, ← Nat.range_succ_eq_Iic]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul]

/-- Initial arbitrage-free European call price in the `N`-period CRR binomial model at strike `K`,
defined via `ProbabilityTheory.callPayoff K` and `crrMeasure N (crrRiskNeutralProb R u d)`. -/
noncomputable def crrCallPrice (N : ℕ) (S₀ R u d K : ℝ) : ℝ :=
  (R ^ N)⁻¹ * ∫ ω, callPayoff K (crrStock S₀ R u d N ω)
    ∂crrMeasure N (crrRiskNeutralProb R u d)

/-- Definitional formula for `crrCallPrice`. -/
theorem crrCallPrice_def (N : ℕ) (S₀ R u d K : ℝ) :
    crrCallPrice N S₀ R u d K =
      (R ^ N)⁻¹ * ∫ ω, callPayoff K (crrStock S₀ R u d N ω)
        ∂crrMeasure N (crrRiskNeutralProb R u d) :=
  (rfl)

/-- At horizon `0`, `crrCallPrice` equals the intrinsic call payoff `callPayoff K S₀`. -/
@[simp]
theorem crrCallPrice_zero (S₀ R u d K : ℝ) :
    crrCallPrice 0 S₀ R u d K = callPayoff K S₀ := by
  have hwt : ∀ ω : Fin 0 → Bool, 0 ≤ crrPathWeight (crrRiskNeutralProb R u d) ω := fun ω ↦ by
    simp [crrPathWeight_def]
  let _ : IsProbabilityMeasure (crrMeasure 0 (crrRiskNeutralProb R u d)) := by
    rw [crrMeasure_def]
    exact isProbabilityMeasure_finiteWeightMeasure hwt (sum_crrPathWeight 0 _)
  simp [crrCallPrice_def]

/-- Initial arbitrage-free European put price in the `N`-period CRR binomial model at strike `K`,
defined via `callPayoff (crrStock S₀ R u d N ω) K = (K - S_N(ω))⁺`. -/
noncomputable def crrPutPrice (N : ℕ) (S₀ R u d K : ℝ) : ℝ :=
  (R ^ N)⁻¹ * ∫ ω, callPayoff (crrStock S₀ R u d N ω) K
    ∂crrMeasure N (crrRiskNeutralProb R u d)

/-- Definitional formula for `crrPutPrice`. -/
theorem crrPutPrice_def (N : ℕ) (S₀ R u d K : ℝ) :
    crrPutPrice N S₀ R u d K =
      (R ^ N)⁻¹ * ∫ ω, callPayoff (crrStock S₀ R u d N ω) K
        ∂crrMeasure N (crrRiskNeutralProb R u d) :=
  (rfl)

/-- At horizon `0`, `crrPutPrice` equals the intrinsic put payoff `callPayoff S₀ K`. -/
@[simp]
theorem crrPutPrice_zero (S₀ R u d K : ℝ) :
    crrPutPrice 0 S₀ R u d K = callPayoff S₀ K := by
  have hwt : ∀ ω : Fin 0 → Bool, 0 ≤ crrPathWeight (crrRiskNeutralProb R u d) ω := fun ω ↦ by
    simp [crrPathWeight_def]
  let _ : IsProbabilityMeasure (crrMeasure 0 (crrRiskNeutralProb R u d)) := by
    rw [crrMeasure_def]
    exact isProbabilityMeasure_finiteWeightMeasure hwt (sum_crrPathWeight 0 _)
  simp [crrPutPrice_def]

/-- Expected terminal CRR stock price under `crrMeasure N (crrRiskNeutralProb R u d)` equals the
forward price `S₀ * R ^ N` when `d < R < u`. -/
theorem integral_crrStock_terminal (N : ℕ) (S₀ : ℝ) {R u d : ℝ}
    (hdR : d < R) (hRu : R < u) :
    ∫ ω, crrStock S₀ R u d N ω ∂crrMeasure N (crrRiskNeutralProb R u d) = S₀ * R ^ N := by
  have hdu : d < u := hdR.trans hRu
  have hud : u ≠ d := hdu.ne'
  obtain ⟨hq0, hq1⟩ := (crrRiskNeutralProb_mem_Ioo_iff hdu).mpr ⟨hdR, hRu⟩
  have hpay := integral_crrStock_payoff N S₀ R u d ⟨hq0.le, hq1.le⟩ (fun x ↦ x)
  rw [hpay]
  set q := crrRiskNeutralProb R u d
  calc ∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) * (S₀ * u ^ j * d ^ (N - j))
      = S₀ * ∑ j ∈ range (N + 1),
          (q * u) ^ j * ((1 - q) * d) ^ (N - j) * (N.choose j : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_pow]; ring
    _ = S₀ * (q * u + (1 - q) * d) ^ N := by
        rw [add_pow]
    _ = S₀ * R ^ N := by
        rw [crrRiskNeutralProb_mul_add hud]

/-- **CRR Put--Call Parity:** when `0 < d < R < u`, for every initial spot `S₀` and strike `K`,
`crrCallPrice N S₀ R u d K - crrPutPrice N S₀ R u d K = S₀ - K * (R ^ N)⁻¹`. -/
theorem crrCallPrice_sub_crrPutPrice (N : ℕ) (S₀ : ℝ) {R u d : ℝ} (K : ℝ)
    (hd : 0 < d) (hdR : d < R) (hRu : R < u) :
    crrCallPrice N S₀ R u d K - crrPutPrice N S₀ R u d K = S₀ - K * (R ^ N)⁻¹ := by
  have hR : 0 < R := hd.trans hdR
  have hdu : d < u := hdR.trans hRu
  obtain ⟨hq0, hq1⟩ := (crrRiskNeutralProb_mem_Ioo_iff hdu).mpr ⟨hdR, hRu⟩
  set Q := crrMeasure N (crrRiskNeutralProb R u d)
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_crrMeasure N hq0.le hq1.le
  have hdiff : ∀ x : ℝ, callPayoff K x - callPayoff x K = x - K := fun x ↦ by
    simp only [callPayoff_apply]
    rcases le_total K x with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  rw [crrCallPrice_def, crrPutPrice_def, ← mul_sub,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  simp_rw [hdiff]
  rw [integral_sub Integrable.of_finite (integrable_const K),
    integral_crrStock_terminal N S₀ hdR hRu, integral_const, probReal_univ, one_smul]
  have hRN : R ^ N ≠ 0 := (pow_pos hR N).ne'
  field_simp [hRN]

/-- The CRR stock-numéraire single-step up-probability `q̃ = (u / R) * crrRiskNeutralProb R u d`. -/
noncomputable def crrStockNumeraireProb (R u d : ℝ) : ℝ :=
  (u / R) * crrRiskNeutralProb R u d

/-- Definitional formula for `crrStockNumeraireProb`. -/
theorem crrStockNumeraireProb_def (R u d : ℝ) :
    crrStockNumeraireProb R u d = (u / R) * crrRiskNeutralProb R u d :=
  (rfl)

/-- Complementary stock-numéraire probability identity:
`1 - crrStockNumeraireProb R u d = (d / R) * (1 - crrRiskNeutralProb R u d)` when `R ≠ 0` and
`u ≠ d`. -/
theorem one_sub_crrStockNumeraireProb {R u d : ℝ} (hR : R ≠ 0) (hud : u ≠ d) :
    1 - crrStockNumeraireProb R u d = (d / R) * (1 - crrRiskNeutralProb R u d) := by
  have hstep : crrRiskNeutralProb R u d * u + (1 - crrRiskNeutralProb R u d) * d = R :=
    crrRiskNeutralProb_mul_add hud
  rw [crrStockNumeraireProb_def]
  field_simp [hR]
  linarith

/-- When `0 < d < R < u`, the stock-numéraire up-probability satisfies
`0 < crrStockNumeraireProb R u d ∧ crrStockNumeraireProb R u d < 1`. -/
theorem crrStockNumeraireProb_mem_Ioo {R u d : ℝ} (hd : 0 < d) (hdR : d < R) (hRu : R < u) :
    0 < crrStockNumeraireProb R u d ∧ crrStockNumeraireProb R u d < 1 := by
  have hR : 0 < R := hd.trans hdR
  have hu : 0 < u := hR.trans hRu
  have hdu : d < u := hdR.trans hRu
  obtain ⟨hq0, hq1⟩ := (crrRiskNeutralProb_mem_Ioo_iff hdu).mpr ⟨hdR, hRu⟩
  have hpos : 0 < crrStockNumeraireProb R u d := by
    rw [crrStockNumeraireProb_def]
    exact mul_pos (div_pos hu hR) hq0
  have hsub_pos : 0 < 1 - crrStockNumeraireProb R u d := by
    rw [one_sub_crrStockNumeraireProb hR.ne' hdu.ne']
    exact mul_pos (div_pos hd hR) (sub_pos.mpr hq1)
  exact ⟨hpos, by linarith⟩

/-- **Exponential Esscher tilt bridge to `TauCeti.Probability.binomial_tilted_mul`:** when
`0 < d < R < u` and `Real.exp t = u / d`, tilting `binomial N ⟨crrRiskNeutralProb R u d, ...⟩` by
`j ↦ t * j` yields `binomial N ⟨crrStockNumeraireProb R u d, ...⟩`. -/
theorem binomial_tilted_crrRiskNeutralProb (N : ℕ) {R u d t : ℝ}
    (hd : 0 < d) (hdR : d < R) (hRu : R < u) (ht : Real.exp t = u / d) :
    let hq := (crrRiskNeutralProb_mem_Ioo_iff (hdR.trans hRu)).mpr ⟨hdR, hRu⟩
    let hq_tilde := crrStockNumeraireProb_mem_Ioo hd hdR hRu
    (binomial N ⟨crrRiskNeutralProb R u d, hq.1.le, hq.2.le⟩).tilted (fun j ↦ t * (j : ℝ)) =
      binomial N ⟨crrStockNumeraireProb R u d, hq_tilde.1.le, hq_tilde.2.le⟩ := by
  intro hq hq_tilde
  have hR : 0 < R := hd.trans hdR
  have hud : u ≠ d := (hdR.trans hRu).ne'
  refine TauCeti.Probability.binomial_tilted_mul N
    ⟨crrRiskNeutralProb R u d, hq.1.le, hq.2.le⟩ t ?_
  change crrStockNumeraireProb R u d =
    crrRiskNeutralProb R u d * Real.exp t /
      (1 - crrRiskNeutralProb R u d + crrRiskNeutralProb R u d * Real.exp t)
  rw [ht, crrStockNumeraireProb_def]
  have hstep : crrRiskNeutralProb R u d * u + (1 - crrRiskNeutralProb R u d) * d = R :=
    crrRiskNeutralProb_mul_add hud
  have hd0 : d ≠ 0 := hd.ne'
  have hden_eq : 1 - crrRiskNeutralProb R u d + crrRiskNeutralProb R u d * (u / d) = R / d := by
    field_simp [hd0]
    linarith
  rw [hden_eq]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hd0, hR0]

/-- **Closed-form CRR European call option formula:** for `0 < d < R < u` and any threshold
`m ≤ N + 1` separating out-of-the-money (`j < m → S₀ * u ^ j * d ^ (N - j) ≤ K`) and in-the-money
(`m ≤ j → K ≤ S₀ * u ^ j * d ^ (N - j)`) terminal up-counts, `crrCallPrice N S₀ R u d K` equals
`S₀` times the `Binomial(N, crrStockNumeraireProb R u d)` upper tail minus `K * (R ^ N)⁻¹` times
the `Binomial(N, crrRiskNeutralProb R u d)` upper tail. -/
theorem crrCallPrice_eq_sub_binomial_tails (N : ℕ) (S₀ : ℝ) {R u d : ℝ} (K : ℝ)
    (hd : 0 < d) (hdR : d < R) (hRu : R < u) {m : ℕ} (hm : m ≤ N + 1)
    (hsplit : ∀ j ≤ N,
      (m ≤ j → K ≤ S₀ * u ^ j * d ^ (N - j)) ∧
      (j < m → S₀ * u ^ j * d ^ (N - j) ≤ K)) :
    crrCallPrice N S₀ R u d K =
      S₀ * (∑ j ∈ Ico m (N + 1),
          (N.choose j : ℝ) * crrStockNumeraireProb R u d ^ j *
            (1 - crrStockNumeraireProb R u d) ^ (N - j)) -
        K * (R ^ N)⁻¹ * (∑ j ∈ Ico m (N + 1),
          (N.choose j : ℝ) * crrRiskNeutralProb R u d ^ j *
            (1 - crrRiskNeutralProb R u d) ^ (N - j)) := by
  have hR : 0 < R := hd.trans hdR
  have hdu : d < u := hdR.trans hRu
  have hud : u ≠ d := hdu.ne'
  obtain ⟨hq0, hq1⟩ := (crrRiskNeutralProb_mem_Ioo_iff hdu).mpr ⟨hdR, hRu⟩
  rw [crrCallPrice_def, integral_crrStock_payoff N S₀ R u d ⟨hq0.le, hq1.le⟩ (callPayoff K),
    ← sum_range_add_sum_Ico _ hm]
  have hlow : ∑ j ∈ range m,
      (N.choose j : ℝ) * crrRiskNeutralProb R u d ^ j *
        (1 - crrRiskNeutralProb R u d) ^ (N - j) *
          callPayoff K (S₀ * u ^ j * d ^ (N - j)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hjm : j < m := mem_range.mp hj
    have hjN : j ≤ N := by omega
    rw [callPayoff_of_le ((hsplit j hjN).2 hjm), mul_zero]
  rw [hlow, zero_add, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hmj, hj1⟩ := mem_Ico.mp hj
  have hjN : j ≤ N := by omega
  rw [callPayoff_of_ge ((hsplit j hjN).1 hmj), one_sub_crrStockNumeraireProb hR.ne' hud,
    crrStockNumeraireProb_def, mul_pow, mul_pow, div_pow, div_pow]
  have hRN : R ^ N ≠ 0 := (pow_pos hR N).ne'
  have hRj : R ^ j ≠ 0 := (pow_pos hR j).ne'
  have hRnj : R ^ (N - j) ≠ 0 := (pow_pos hR (N - j)).ne'
  have hRsplit : R ^ N = R ^ j * R ^ (N - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjN]
  field_simp [hRN, hRj, hRnj]
  rw [hRsplit]
  ring

end OptionPricingFormulas

/-! ### Concrete two-period CRR witnesses on `Fin 2 → Bool` -/

section Witnesses

/-- **Positive two-period CRR witness on `Fin 2 → Bool` (`Nontrivial (Fin 2 → Bool)`):** in the
two-period CRR model with `S₀ = 100`, `R = 5 / 4`, `u = 2`, `d = 1 / 2`, and strike `K = 100`,
the risk-neutral up-probability is `q* = 1 / 2`, the stock-numéraire up-probability is `q̃ = 4 / 5`,
the European call price is `48` (`> 0`), and the initial replicating delta is `4 / 5` (`> 0`). -/
theorem exists_nontrivial_crr_two_period_call_and_delta :
    crrRiskNeutralProb (5 / 4) 2 (1 / 2) = 1 / 2 ∧
      crrStockNumeraireProb (5 / 4) 2 (1 / 2) = 4 / 5 ∧
      crrCallPrice 2 100 (5 / 4) 2 (1 / 2) 100 = 48 ∧
      (∀ ω : Fin 2 → Bool,
        crrDelta 100 (5 / 4) 2 (1 / 2)
          (fun ω' : Fin 2 → Bool ↦ callPayoff 100 (crrStock 100 (5 / 4) 2 (1 / 2) 2 ω')) 0 ω =
            4 / 5) := by
  have hq : crrRiskNeutralProb (5 / 4) 2 (1 / 2) = 1 / 2 := by
    rw [crrRiskNeutralProb_def]
    norm_num
  have hqt : crrStockNumeraireProb (5 / 4) 2 (1 / 2) = 4 / 5 := by
    rw [crrStockNumeraireProb_def, hq]
    norm_num
  have hcall : crrCallPrice 2 100 (5 / 4) 2 (1 / 2) 100 = 48 := by
    rw [crrCallPrice_eq_sub_binomial_tails 2 100 100 (by norm_num) (by norm_num) (by norm_num)
      (m := 1) (by omega)]
    · rw [hq, hqt]
      have hIco : Ico 1 3 = {1, 2} := by decide
      rw [hIco]
      norm_num
    · intro j hj
      interval_cases j <;> norm_num
  refine ⟨hq, hqt, hcall, fun ω ↦ ?_⟩
  let H : (Fin 2 → Bool) → ℝ :=
    fun ω' ↦ callPayoff 100 (crrStock 100 (5 / 4) 2 (1 / 2) 2 ω')
  have hstock2 : ∀ (b₀ b₁ : Bool) (ω' : Fin 2 → Bool),
      crrStock 100 (5 / 4) 2 (1 / 2) 2 (crrBranch 1 b₁ (crrBranch 0 b₀ ω')) =
        100 * crrStepFactor 2 (1 / 2) b₀ * crrStepFactor 2 (1 / 2) b₁ := fun b₀ b₁ ω' ↦ by
    rw [crrStock_succ_of_lt _ _ _ _ (by omega), crrStock_succ_of_lt _ _ _ _ (by omega),
      crrStock_zero]
    simp [crrBranch_apply]
  have hv1_t : crrValueProcess (5 / 4) 2 (1 / 2) H 1 (crrBranch 0 true ω) = 120 := by
    rw [crrValueProcess_of_lt _ _ _ _ (by omega), crrValueProcess_self, crrValueProcess_self, hq]
    simp only [H, hstock2, crrStepFactor_true, crrStepFactor_false, callPayoff_apply]
    norm_num
  have hv1_f : crrValueProcess (5 / 4) 2 (1 / 2) H 1 (crrBranch 0 false ω) = 0 := by
    rw [crrValueProcess_of_lt _ _ _ _ (by omega), crrValueProcess_self, crrValueProcess_self, hq]
    simp only [H, hstock2, crrStepFactor_true, crrStepFactor_false, callPayoff_apply]
    norm_num
  rw [crrDelta_def, hv1_t, hv1_f, crrStock_zero]
  norm_num

/-- **Negative CRR arbitrage witness on `Fin 2 → Bool`:** when the gross riskless return `R = 3`
exceeds the up-factor `u = 2` (`S₀ = 100`, `d = 1 / 2`), the two-period CRR market fails
`IsArbitrageFreeMarket` under the uniform path measure. -/
theorem exists_nontrivial_crr_arbitrage_of_rate_ge_up :
    ¬ IsArbitrageFreeMarket (crrFiltration 2) (crrMeasure 2 (1 / 2)) 2
        (crrBond 3) (fun _ : Unit ↦ crrStock 100 3 2 (1 / 2)) := by
  have hP : ∀ ω : Fin 2 → Bool, crrMeasure 2 (1 / 2) {ω} ≠ 0 := fun ω ↦ by
    rw [crrMeasure_def, finiteWeightMeasure_singleton, crrPathWeight_def]
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))).ne'
  rw [isArbitrageFreeMarket_crr_iff (by omega) hP (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

end Witnesses

end ProbabilityTheory
