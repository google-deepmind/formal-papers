module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Finance.Defs.Arbitrage
public import PaperLib.Probability.Finance.Defs.MartingaleGains
public import PaperLib.Probability.Finance.Defs.Portfolio
public import PaperLib.Probability.OptimalStopping.SnellEnvelope

/-!
# Discounted American Contingent Claims and Merton's No-Early-Exercise Theorem

This module develops discrete-time valuation of American contingent claims via finite-horizon Snell
envelopes (`ProbabilityTheory.discountedAmericanValue`), proves conditional and expected Bellman
optimal stopping attainment, establishes Merton's theorem equating the discounted American call
value almost everywhere with the European call martingale `Q[(S_N - K)⁺ / S₀_N | ℱ n]` for any
nondecreasing positive numéraire and martingale `S / S₀`, and provides a nontrivial two-period CRR
American put witness on `Fin 2 → Bool` where early exercise strictly beats holding (`12 < 20`).

## Main declarations

* `ProbabilityTheory.discountedAmericanValue`, `ProbabilityTheory.discountedAmericanValue_def`,
  `ProbabilityTheory.discountedAmericanValue_self`,
  `ProbabilityTheory.discountedAmericanValue_of_ge`,
  `ProbabilityTheory.discountedAmericanValue_of_lt`,
  `ProbabilityTheory.le_discountedAmericanValue`.
* `ProbabilityTheory.condExp_stoppedValue_ae_le_discountedAmericanValue`,
  `ProbabilityTheory.condExp_stoppedValue_firstOptimalStoppingTime_eq_discountedAmericanValue`,
  `ProbabilityTheory.isGreatest_integral_discountedAmerican_stoppedValue`.
* `ProbabilityTheory.condExp_discounted_callPayoff_ae_ge`,
  `ProbabilityTheory.discountedAmericanValue_callPayoff_ae_eq`,
  `ProbabilityTheory.integral_americanCall_zero_eq`,
  `ProbabilityTheory.IsEquivalentMartingaleMeasure.integral_americanCall_zero_eq`.
* `ProbabilityTheory.exists_nontrivial_americanPut_early_exercise_strict`.

## References

* Hossein Nohrouzian, Anatoliy Malyarenko, Ying Ni, *Constructing Trinomial Models Based on
  Cubature Method on Wiener Space: Applications to Pricing Financial Derivatives*,
  arXiv:2204.10692 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set MeasureTheory Finset
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### Discounted American option value process -/

section DiscountedAmericanDefs
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **discounted American option value process** under a measure `Q` on horizon `N`, defined as
the finite-horizon Snell envelope `snellEnvelope (fun k ω ↦ Y k ω / S₀ k ω) ℱ Q N` of the
discounted exercise payoff process `Y / S₀`. -/
noncomputable def discountedAmericanValue (ℱ : Filtration ℕ mΩ) (Q : Measure Ω) (N : ℕ)
    (S₀ : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  snellEnvelope (fun k ω' ↦ Y k ω' / S₀ k ω') ℱ Q N n ω

/-- Definitional formula for `discountedAmericanValue` via `snellEnvelope`. -/
theorem discountedAmericanValue_def (ℱ : Filtration ℕ mΩ) (Q : Measure Ω) (N : ℕ)
    (S₀ : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discountedAmericanValue ℱ Q N S₀ Y n ω =
      snellEnvelope (fun k ω' ↦ Y k ω' / S₀ k ω') ℱ Q N n ω := (rfl)

/-- At the maturity horizon `N`, `discountedAmericanValue` equals `Y N ω / S₀ N ω`. -/
@[simp, grind =]
theorem discountedAmericanValue_self (ℱ : Filtration ℕ mΩ) (Q : Measure Ω) (N : ℕ)
    (S₀ : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    discountedAmericanValue ℱ Q N S₀ Y N ω = Y N ω / S₀ N ω :=
  snellEnvelope_self (fun k ω' ↦ Y k ω' / S₀ k ω') ℱ Q N ω

/-- Beyond the horizon (`N ≤ n`), `discountedAmericanValue` equals `Y n ω / S₀ n ω`. -/
theorem discountedAmericanValue_of_ge (ℱ : Filtration ℕ mΩ) (Q : Measure Ω) {N n : ℕ}
    (hn : N ≤ n) (S₀ : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    discountedAmericanValue ℱ Q N S₀ Y n ω = Y n ω / S₀ n ω :=
  snellEnvelope_of_ge (fun k ω' ↦ Y k ω' / S₀ k ω') ℱ Q hn ω

/-- One-step backward Bellman equation for `discountedAmericanValue` at dates `n < N`. -/
theorem discountedAmericanValue_of_lt (ℱ : Filtration ℕ mΩ) (Q : Measure Ω) {N n : ℕ}
    (hn : n < N) (S₀ : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    discountedAmericanValue ℱ Q N S₀ Y n ω =
      max (Y n ω / S₀ n ω) (Q[discountedAmericanValue ℱ Q N S₀ Y (n + 1) | ℱ n] ω) :=
  snellEnvelope_of_lt (fun k ω' ↦ Y k ω' / S₀ k ω') ℱ Q hn ω

/-- `discountedAmericanValue` pointwise dominates immediate discounted exercise `Y n ω / S₀ n ω`. -/
theorem le_discountedAmericanValue (ℱ : Filtration ℕ mΩ) (Q : Measure Ω) (N : ℕ)
    (S₀ : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Y n ω / S₀ n ω ≤ discountedAmericanValue ℱ Q N S₀ Y n ω :=
  le_snellEnvelope (fun k ω' ↦ Y k ω' / S₀ k ω') ℱ Q N n ω
end DiscountedAmericanDefs

/-! ### Bellman representation of American claims and Merton's no-early-exercise theorem -/

section AmericanClaims
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Conditional Bellman upper bound for discounted American claims:** for any `[n, N]`-admissible
stopping time `τ`, `Q[stoppedValue (Y / S₀) τ | ℱ n] ≤ᵐ[Q] discountedAmericanValue ℱ Q N S₀ Y n`. -/
theorem condExp_stoppedValue_ae_le_discountedAmericanValue
    {ℱ : Filtration ℕ mΩ} {Q : Measure Ω} [SigmaFiniteFiltration Q ℱ]
    {N n : ℕ} {S₀ Y : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ n N τ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω ↦ Y k ω / S₀ k ω))
    (hZ_int : ∀ k ≤ N, Integrable (fun ω ↦ Y k ω / S₀ k ω) Q) :
    Q[stoppedValue (fun k ω ↦ Y k ω / S₀ k ω) τ | ℱ n] ≤ᵐ[Q]
      discountedAmericanValue ℱ Q N S₀ Y n :=
  condExp_stoppedValue_ae_le_snellEnvelope hτ hZ_meas hZ_int

/-- **Conditional Bellman attainment for discounted American claims:** at `firstOptimalStoppingTime`
the conditional expectation of the stopped discounted payoff equals `discountedAmericanValue`. -/
theorem condExp_stoppedValue_firstOptimalStoppingTime_eq_discountedAmericanValue
    {ℱ : Filtration ℕ mΩ} {Q : Measure Ω} [SigmaFiniteFiltration Q ℱ]
    {N n : ℕ} {S₀ Y : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω ↦ Y k ω / S₀ k ω))
    (hZ_int : ∀ k ≤ N, Integrable (fun ω ↦ Y k ω / S₀ k ω) Q) :
    Q[stoppedValue (fun k ω ↦ Y k ω / S₀ k ω)
        (firstOptimalStoppingTime (fun k ω ↦ Y k ω / S₀ k ω) ℱ Q N n) | ℱ n] =ᵐ[Q]
      discountedAmericanValue ℱ Q N S₀ Y n :=
  condExp_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int

/-- **Bellman optimal stopping representation of the discounted American option value:** for
`n ≤ N`, `∫ ω, discountedAmericanValue ℱ Q N S₀ Y n ω ∂Q` is the greatest expected stopped
discounted payoff over all `[n, N]`-admissible stopping times. -/
theorem isGreatest_integral_discountedAmerican_stoppedValue
    {ℱ : Filtration ℕ mΩ} {Q : Measure Ω} [SigmaFiniteFiltration Q ℱ]
    {N n : ℕ} {S₀ Y : ℕ → Ω → ℝ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω ↦ Y k ω / S₀ k ω))
    (hZ_int : ∀ k ≤ N, Integrable (fun ω ↦ Y k ω / S₀ k ω) Q) :
    IsGreatest
      ((fun τ ↦ ∫ ω, stoppedValue (fun k ω' ↦ Y k ω' / S₀ k ω') τ ω ∂Q) ''
        {τ | IsAdmissibleStoppingTime ℱ n N τ})
      (∫ ω, discountedAmericanValue ℱ Q N S₀ Y n ω ∂Q) :=
  isGreatest_integral_stoppedValue hnN hZ_meas hZ_int

private lemma callPayoff_div_eq {K s b : ℝ} (hb : 0 < b) :
    callPayoff K s / b = callPayoff (K / b) (s / b) := by
  rw [callPayoff_apply, callPayoff_apply]
  rcases le_total K s with hKs | hsK
  · rw [max_eq_left (sub_nonneg.mpr hKs),
      max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right hKs hb.le)), sub_div]
  · rw [max_eq_right (sub_nonpos.mpr hsK),
      max_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_right hsK hb.le)), zero_div]

private lemma abs_callPayoff_div_le {K s b : ℝ} (hK : 0 ≤ K) (hb : 0 < b) :
    |callPayoff K s / b| ≤ |s / b| := by
  rw [abs_of_nonneg (div_nonneg (callPayoff_nonneg K s) hb.le), callPayoff_div_eq hb,
    callPayoff_apply]
  exact max_le (by linarith [div_nonneg hK hb.le, le_abs_self (s / b)]) (abs_nonneg _)

private lemma stronglyMeasurable_discounted_callPayoff {m : MeasurableSpace Ω} {K : ℝ}
    {S₀ S : Ω → ℝ} (hS0_pos : ∀ ω, 0 < S₀ ω) (hS0_meas : StronglyMeasurable[m] S₀)
    (hX_meas : StronglyMeasurable[m] (fun ω ↦ S ω / S₀ ω)) :
    StronglyMeasurable[m] (fun ω ↦ callPayoff K (S ω) / S₀ ω) := by
  let : MeasurableSpace Ω := m
  have heq : (fun ω ↦ callPayoff K (S ω) / S₀ ω) = fun ω ↦ max (S ω / S₀ ω - K / S₀ ω) 0 :=
    funext fun ω ↦ by rw [callPayoff_div_eq (hS0_pos ω), callPayoff_apply]
  rw [heq]
  exact (hX_meas.sub (stronglyMeasurable_const.div hS0_meas)).sup stronglyMeasurable_const

private lemma integrable_discounted_callPayoff {Q : Measure Ω} {K : ℝ} (hK : 0 ≤ K)
    {S₀ S : Ω → ℝ} (hS0_pos : ∀ ω, 0 < S₀ ω)
    (hmeas : AEStronglyMeasurable (fun ω ↦ callPayoff K (S ω) / S₀ ω) Q)
    (hX_int : Integrable (fun ω ↦ S ω / S₀ ω) Q) :
    Integrable (fun ω ↦ callPayoff K (S ω) / S₀ ω) Q :=
  hX_int.mono hmeas (ae_of_all Q fun ω ↦ by
    simpa only [Real.norm_eq_abs] using abs_callPayoff_div_le hK (hS0_pos ω))

private lemma condExp_discounted_martingale {ℱ : Filtration ℕ mΩ} {Q : Measure Ω}
    [IsFiniteMeasure Q] {X : ℕ → Ω → ℝ} {N n j : ℕ}
    (hXm : ∀ k ≤ N, StronglyMeasurable[ℱ k] (X k)) (hXi : ∀ k ≤ N, Integrable (X k) Q)
    (hX : ∀ k < N, Q[X (k + 1) | ℱ k] =ᵐ[Q] X k) (hnj : n ≤ j) (hjN : j ≤ N) :
    Q[X j | ℱ n] =ᵐ[Q] X n := by
  induction j, hnj using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le n) (hXm n hjN) (hXi n hjN)).eventuallyEq
  | succ m hnm ih =>
    have hmN : m < N := Nat.lt_of_succ_le hjN
    exact ((ℱ.condExp_condExp (X (m + 1)) hnm).symm.trans (condExp_congr_ae (hX m hmN))).trans
      (ih hmN.le)

/-- **Merton's European-above-intrinsic bound for discounted call options:** if `0 ≤ K`, the
adapted numéraire `S₀` satisfies `0 < S₀ k ω` (`k ≤ N`) and `S₀ n ω ≤ S₀ N ω` (`n ≤ N`), and
`S / S₀` is an `(ℱ, Q)`-martingale up to `N`, then the discounted European call martingale
`Q[fun ω ↦ callPayoff K (S N ω) / S₀ N ω | ℱ n]` dominates immediate discounted exercise
`callPayoff K (S n ω) / S₀ n ω` `Q`-almost everywhere. -/
theorem condExp_discounted_callPayoff_ae_ge {ℱ : Filtration ℕ mΩ} {Q : Measure Ω}
    [IsFiniteMeasure Q] {N n : ℕ} (hnN : n ≤ N) {K : ℝ} (hK : 0 ≤ K) {S₀ S : ℕ → Ω → ℝ}
    (hS0_pos : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω) (hS0_le : ∀ ω, S₀ n ω ≤ S₀ N ω)
    (hS0_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S₀ k))
    (hXm : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω ↦ S k ω / S₀ k ω))
    (hXi : ∀ k ≤ N, Integrable (fun ω ↦ S k ω / S₀ k ω) Q)
    (hX : ∀ k < N, Q[fun ω ↦ S (k + 1) ω / S₀ (k + 1) ω | ℱ k] =ᵐ[Q]
      fun ω ↦ S k ω / S₀ k ω) :
    (fun ω ↦ callPayoff K (S n ω) / S₀ n ω) ≤ᵐ[Q]
      Q[fun ω ↦ callPayoff K (S N ω) / S₀ N ω | ℱ n] := by
  let ZN : Ω → ℝ := fun ω ↦ callPayoff K (S N ω) / S₀ N ω
  have hZN_sm : StronglyMeasurable[ℱ N] ZN :=
    stronglyMeasurable_discounted_callPayoff (hS0_pos N le_rfl) (hS0_meas N le_rfl) (hXm N le_rfl)
  have hZN_int : Integrable ZN Q :=
    integrable_discounted_callPayoff hK (hS0_pos N le_rfl)
      (hZN_sm.mono (ℱ.le N)).aestronglyMeasurable (hXi N le_rfl)
  have hM_nonneg : 0 ≤ᵐ[Q] Q[ZN | ℱ n] :=
    condExp_nonneg (ae_of_all Q fun ω ↦ div_nonneg (callPayoff_nonneg K _) (hS0_pos N le_rfl ω).le)
  have hmart : Q[fun ω ↦ S N ω / S₀ N ω | ℱ n] =ᵐ[Q] fun ω ↦ S n ω / S₀ n ω :=
    condExp_discounted_martingale hXm hXi hX hnN le_rfl
  have hB : ∀ m : ℕ, ∀ᵐ ω ∂Q, ((1 : ℝ) / (m + 1 : ℝ) ≤ S₀ n ω) →
      S n ω / S₀ n ω - K / S₀ n ω ≤ Q[ZN | ℱ n] ω := fun m ↦ by
    let B : Set Ω := {ω | (1 : ℝ) / (m + 1 : ℝ) ≤ S₀ n ω}
    have hB_meas_Fn : MeasurableSet[ℱ n] B := by
      let : MeasurableSpace Ω := ℱ n
      exact measurableSet_le measurable_const (hS0_meas n hnN).measurable
    have hB_meas : MeasurableSet B := ℱ.le n B hB_meas_Fn
    have hKB_sm : StronglyMeasurable[ℱ n] (B.indicator fun ω ↦ K / S₀ n ω) := by
      let : MeasurableSpace Ω := ℱ n
      exact (stronglyMeasurable_const.div (hS0_meas n hnN)).indicator hB_meas_Fn
    have hKB_int : Integrable (B.indicator fun ω ↦ K / S₀ n ω) Q := by
      refine Integrable.of_bound (hKB_sm.mono (ℱ.le n)).aestronglyMeasurable
        (K * (m + 1 : ℝ)) (ae_of_all Q fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (div_nonneg hK (hS0_pos n hnN ω).le),
          div_eq_mul_inv]
        have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        have hinv : (S₀ n ω)⁻¹ ≤ (m + 1 : ℝ) := by
          simpa [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hm_pos) hω
        exact mul_le_mul_of_nonneg_left hinv hK
      · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
    have hpt : B.indicator (fun ω ↦ S N ω / S₀ N ω) - B.indicator (fun ω ↦ K / S₀ n ω) ≤
        B.indicator ZN := fun ω ↦ by
      by_cases hω : ω ∈ B
      · simp only [Pi.sub_apply, Set.indicator_of_mem hω, ZN,
          callPayoff_div_eq (hS0_pos N le_rfl ω)]
        linarith [div_le_div_of_nonneg_left hK (hS0_pos n hnN ω) (hS0_le ω),
          sub_le_callPayoff (K / S₀ N ω) (S N ω / S₀ N ω)]
      · simp [Set.indicator_of_notMem hω]
    have hXNB_int : Integrable (B.indicator fun ω ↦ S N ω / S₀ N ω) Q :=
      (hXi N le_rfl).indicator hB_meas
    have hZNB_int : Integrable (B.indicator ZN) Q := hZN_int.indicator hB_meas
    have hKB_ce : Q[B.indicator (fun ω ↦ K / S₀ n ω) | ℱ n] = B.indicator (fun ω ↦ K / S₀ n ω) :=
      condExp_of_stronglyMeasurable (ℱ.le n) hKB_sm hKB_int
    filter_upwards [condExp_mono (m := ℱ n) (hXNB_int.sub hKB_int) hZNB_int (ae_of_all Q hpt),
      condExp_sub hXNB_int hKB_int (ℱ n), condExp_indicator (m := ℱ n) (hXi N le_rfl) hB_meas_Fn,
      condExp_indicator (m := ℱ n) hZN_int hB_meas_Fn, hmart] with ω hm hs hx hz hmX hωB
    have hω : ω ∈ B := hωB
    have hlhs : Q[B.indicator (fun ω' ↦ S N ω' / S₀ N ω') -
        B.indicator (fun ω' ↦ K / S₀ n ω') | ℱ n] ω = S n ω / S₀ n ω - K / S₀ n ω := by
      rw [hs, Pi.sub_apply, hx, hKB_ce, Set.indicator_of_mem hω, Set.indicator_of_mem hω, hmX]
    have hrhs : Q[B.indicator ZN | ℱ n] ω = Q[ZN | ℱ n] ω := by rw [hz, Set.indicator_of_mem hω]
    linarith
  filter_upwards [hM_nonneg, ae_all_iff.mpr hB] with ω hnn hall
  rw [callPayoff_div_eq (hS0_pos n hnN ω), callPayoff_apply]
  refine max_le ?_ hnn
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / S₀ n ω)
  refine hall m ?_
  simpa [one_div_one_div] using
    one_div_le_one_div_of_le (div_pos zero_lt_one (hS0_pos n hnN ω)) (hm.trans (lt_add_one _)).le

/-- **Merton's theorem (Snell-envelope form):** for `0 ≤ K`, adapted positive numéraire `S₀` with
`S₀ k ω ≤ S₀ N ω` (`k ≤ N`), and `(ℱ, Q)`-martingale `S / S₀`, the discounted American call value
`discountedAmericanValue ℱ Q N S₀ (fun k ω ↦ callPayoff K (S k ω)) n` coincides `Q`-almost
everywhere with `Q[fun ω ↦ callPayoff K (S N ω) / S₀ N ω | ℱ n]` for every `n ≤ N`. -/
theorem discountedAmericanValue_callPayoff_ae_eq {ℱ : Filtration ℕ mΩ} {Q : Measure Ω}
    [IsFiniteMeasure Q] {N n : ℕ} (hnN : n ≤ N) {K : ℝ} (hK : 0 ≤ K) {S₀ S : ℕ → Ω → ℝ}
    (hS0_pos : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω) (hS0_le : ∀ k ≤ N, ∀ ω, S₀ k ω ≤ S₀ N ω)
    (hS0_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S₀ k))
    (hXm : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω ↦ S k ω / S₀ k ω))
    (hXi : ∀ k ≤ N, Integrable (fun ω ↦ S k ω / S₀ k ω) Q)
    (hX : ∀ k < N, Q[fun ω ↦ S (k + 1) ω / S₀ (k + 1) ω | ℱ k] =ᵐ[Q]
      fun ω ↦ S k ω / S₀ k ω) :
    discountedAmericanValue ℱ Q N S₀ (fun k ω ↦ callPayoff K (S k ω)) n =ᵐ[Q]
      Q[fun ω ↦ callPayoff K (S N ω) / S₀ N ω | ℱ n] := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ callPayoff K (S k ω) / S₀ k ω
  let M : ℕ → Ω → ℝ := fun k ↦ Q[Z N | ℱ k]
  have hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k) := fun k hk ↦
    stronglyMeasurable_discounted_callPayoff (hS0_pos k hk) (hS0_meas k hk) (hXm k hk)
  have hZ_int : ∀ k ≤ N, Integrable (Z k) Q := fun k hk ↦
    integrable_discounted_callPayoff hK (hS0_pos k hk)
      ((hZ_meas k hk).mono (ℱ.le k)).aestronglyMeasurable (hXi k hk)
  have hupper : discountedAmericanValue ℱ Q N S₀ (fun k ω ↦ callPayoff K (S k ω)) n ≤ᵐ[Q] M n :=
    snellEnvelope_ae_le_of_dom hZ_int (fun _ _ ↦ integrable_condExp)
      (fun k hk ↦ condExp_discounted_callPayoff_ae_ge hk hK hS0_pos (hS0_le k hk)
        hS0_meas hXm hXi hX)
      (fun k _ ↦ (ℱ.condExp_condExp (Z N) (Nat.le_succ k)).le) hnN
  have hconst_adm : IsAdmissibleStoppingTime ℱ n N (fun _ ↦ (N : WithTop ℕ)) :=
    ⟨isStoppingTime_const ℱ N, fun _ ↦ WithTop.coe_le_coe.mpr hnN, fun _ ↦ le_rfl⟩
  have hlower : M n ≤ᵐ[Q] discountedAmericanValue ℱ Q N S₀ (fun k ω ↦ callPayoff K (S k ω)) n := by
    have hbell := condExp_stoppedValue_ae_le_discountedAmericanValue
      (S₀ := S₀) (Y := fun k ω ↦ callPayoff K (S k ω)) hconst_adm hZ_meas hZ_int
    have hst : stoppedValue (fun k ω ↦ callPayoff K (S k ω) / S₀ k ω)
        (fun _ ↦ (N : WithTop ℕ)) = Z N := stoppedValue_const _ N
    rwa [hst] at hbell
  exact EventuallyLE.antisymm hupper hlower

/-- **Merton's theorem (non-optimality of early exercise for American calls):** under the
hypotheses of `ProbabilityTheory.discountedAmericanValue_callPayoff_ae_eq`, the initial expected
discounted American call value equals the discounted European call expectation, and deterministic
terminal exercise `τ ≡ N` is optimal among all `[0, N]`-admissible stopping times. -/
theorem integral_americanCall_zero_eq {ℱ : Filtration ℕ mΩ} {Q : Measure Ω}
    [IsFiniteMeasure Q] {N : ℕ} {K : ℝ} (hK : 0 ≤ K) {S₀ S : ℕ → Ω → ℝ}
    (hS0_pos : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω) (hS0_le : ∀ k ≤ N, ∀ ω, S₀ k ω ≤ S₀ N ω)
    (hS0_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S₀ k))
    (hXm : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω ↦ S k ω / S₀ k ω))
    (hXi : ∀ k ≤ N, Integrable (fun ω ↦ S k ω / S₀ k ω) Q)
    (hX : ∀ k < N, Q[fun ω ↦ S (k + 1) ω / S₀ (k + 1) ω | ℱ k] =ᵐ[Q]
      fun ω ↦ S k ω / S₀ k ω) :
    ∫ ω, discountedAmericanValue ℱ Q N S₀ (fun k ω' ↦ callPayoff K (S k ω')) 0 ω ∂Q =
      ∫ ω, callPayoff K (S N ω) / S₀ N ω ∂Q ∧
    IsGreatest
      ((fun τ ↦ ∫ ω, stoppedValue (fun k ω' ↦ callPayoff K (S k ω') / S₀ k ω') τ ω ∂Q) ''
        {τ | IsAdmissibleStoppingTime ℱ 0 N τ})
      (∫ ω, callPayoff K (S N ω) / S₀ N ω ∂Q) := by
  have hae := discountedAmericanValue_callPayoff_ae_eq (Nat.zero_le N) hK hS0_pos hS0_le
    hS0_meas hXm hXi hX
  have hint_eq := (integral_congr_ae hae).trans (integral_condExp (ℱ.le 0))
  have hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω ↦ callPayoff K (S k ω) / S₀ k ω) :=
    fun k hk ↦ stronglyMeasurable_discounted_callPayoff (hS0_pos k hk) (hS0_meas k hk) (hXm k hk)
  have hZ_int : ∀ k ≤ N, Integrable (fun ω ↦ callPayoff K (S k ω) / S₀ k ω) Q := fun k hk ↦
    integrable_discounted_callPayoff hK (hS0_pos k hk)
      ((hZ_meas k hk).mono (ℱ.le k)).aestronglyMeasurable (hXi k hk)
  exact ⟨hint_eq, hint_eq ▸ isGreatest_integral_discountedAmerican_stoppedValue (Nat.zero_le N)
    hZ_meas hZ_int⟩

/-- Specialization of Merton's American call theorem to asset `i` in a multi-asset market equipped
with an equivalent martingale measure `Q`. -/
theorem IsEquivalentMartingaleMeasure.integral_americanCall_zero_eq
    {ι : Type*} {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (i : ι) {K : ℝ} (hK : 0 ≤ K)
    (hS0_pos : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω) (hS0_le : ∀ k ≤ N, ∀ ω, S₀ k ω ≤ S₀ N ω)
    (hS0_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S₀ k)) :
    ∫ ω, discountedAmericanValue ℱ Q N S₀ (fun k ω' ↦ callPayoff K (S i k ω')) 0 ω ∂Q =
      ∫ ω, callPayoff K (S i N ω) / S₀ N ω ∂Q ∧
    IsGreatest
      ((fun τ ↦ ∫ ω, stoppedValue (fun k ω' ↦ callPayoff K (S i k ω') / S₀ k ω') τ ω ∂Q) ''
        {τ | IsAdmissibleStoppingTime ℱ 0 N τ})
      (∫ ω, callPayoff K (S i N ω) / S₀ N ω ∂Q) := by
  let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  have hdisc : ∀ k, (fun ω ↦ S i k ω / S₀ k ω) = discountedAssetPrice S₀ S i k :=
    fun k ↦ funext fun ω ↦ (discountedAssetPrice_apply S₀ S i k ω).symm
  exact ProbabilityTheory.integral_americanCall_zero_eq hK hS0_pos hS0_le
    hS0_meas (fun k hk ↦ (hdisc k).symm ▸ hemm.stronglyMeasurable_discountedAssetPrice i hk)
    (fun k hk ↦ (hdisc k).symm ▸ hemm.integrable_discountedAssetPrice i hk)
    (fun k hk ↦ by rw [hdisc (k + 1), hdisc k]; exact hemm.condExp_discountedAssetPrice i hk)
end AmericanClaims

/-! ### Nontrivial two-period CRR American put early-exercise witness -/

section Witnesses
private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ ω : Fin 2 → Bool, f ω =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2, invFun := fun ω ↦ (ω 0, ω 1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ω ↦ funext fun i ↦ by fin_cases i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
  have h00 : e (false, false) = ![false, false] := funext fun i ↦ by fin_cases i <;> rfl
  have h01 : e (false, true) = ![false, true] := funext fun i ↦ by fin_cases i <;> rfl
  have h10 : e (true, false) = ![true, false] := funext fun i ↦ by fin_cases i <;> rfl
  have h11 : e (true, true) = ![true, true] := funext fun i ↦ by fin_cases i <;> rfl
  rw [h00, h01, h10, h11]; ring

private noncomputable def crrPutFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
    | _ + 2 => ⊤
  mono' i j hij := by
    match i, j with
    | 0, _ => exact bot_le
    | 1, 0 => omega | 1, 1 => exact le_rfl | 1, _ + 2 => exact le_top
    | _ + 2, 0 => omega | _ + 2, 1 => omega | _ + 2, _ + 2 => exact le_rfl
  le' := fun _ _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _

private noncomputable def crrPutBond (k : ℕ) : (Fin 2 → Bool) → ℝ := fun _ ↦ (5 / 4 : ℝ) ^ k

private noncomputable def crrPutStep (b : Bool) : ℝ := if b then 2 else 1 / 2

private noncomputable def crrPutStock : ℕ → (Fin 2 → Bool) → ℝ
  | 0, _ => 100 | 1, ω => 100 * crrPutStep (ω 0)
  | k + 2, ω => 100 * crrPutStep (ω 0) * crrPutStep (ω 1) * (5 / 4 : ℝ) ^ k

private noncomputable def crrPutPayoff (k : ℕ) (ω : Fin 2 → Bool) : ℝ :=
  max (100 - crrPutStock k ω) 0

/-- Nontrivial two-period CRR separation witness on `Fin 2 → Bool` (`Nontrivial (Fin 2 → Bool)`)
contrasting Merton's American call theorem with a positive-rate American put: on `N = 2` with
coordinate filtration `ℱ`, bond `S₀ n = (5 / 4) ^ n`, `S 0 = K = 100`, up/down factors `u = 2`,
`d = 1 / 2`, and uniform risk-neutral measure `Q {ω} = 1 / 4`, the discounted European put value is
`∫ Y 2 / S₀ 2 ∂Q = 12` whereas the initial American put value is
`∫ discountedAmericanValue ℱ Q 2 S₀ Y 0 ∂Q = 20`, so early exercise strictly beats holding
(`12 < 20`). -/
theorem exists_nontrivial_americanPut_early_exercise_strict :
    ∃ (Q : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (S₀ S Y : ℕ → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure Q ∧ (∀ ω, Q {ω} = 1 / 4) ∧ (∀ k ω, S₀ k ω = (5 / 4 : ℝ) ^ k) ∧
      (∀ k ≤ 2, ∀ ω, 0 < S₀ k ω) ∧ (∀ k ≤ 2, ∀ ω, S₀ k ω ≤ S₀ 2 ω) ∧
      (∀ k ≤ 2, StronglyMeasurable[ℱ k] (S₀ k)) ∧
      (∀ k ≤ 2, StronglyMeasurable[ℱ k] (fun ω ↦ S k ω / S₀ k ω)) ∧
      (∀ k < 2, Q[fun ω ↦ S (k + 1) ω / S₀ (k + 1) ω | ℱ k] =ᵐ[Q] fun ω ↦ S k ω / S₀ k ω) ∧
      (∀ k ω, Y k ω = max (100 - S k ω) 0) ∧
      ∫ ω, Y 2 ω / S₀ 2 ω ∂Q = 12 ∧
      ∫ ω, discountedAmericanValue ℱ Q 2 S₀ Y 0 ω ∂Q = 20 ∧
      ∫ ω, Y 2 ω / S₀ 2 ω ∂Q < ∫ ω, discountedAmericanValue ℱ Q 2 S₀ Y 0 ω ∂Q := by
  let Q : Measure (Fin 2 → Bool) := (1 / 4 : ℝ≥0∞) • Measure.count
  have hQ_sing : ∀ ω, Q {ω} = 1 / 4 := fun ω ↦ by
    simp [Q, Measure.count_singleton']
  let hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    simp [Fintype.card_bool, Fintype.card_fin, ENNReal.inv_mul_cancel]⟩
  have hQ_pos : ∀ ω, Q {ω} ≠ 0 := fun ω ↦ by rw [hQ_sing]; norm_num
  have hQ_int : ∀ f : (Fin 2 → Bool) → ℝ, ∫ ω, f ω ∂Q = ∑ ω, (1 / 4 : ℝ) * f ω := fun f ↦ by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Measure.real, hQ_sing, smul_eq_mul]
    norm_num
  have hae_iff : ∀ {f g : (Fin 2 → Bool) → ℝ}, (f =ᵐ[Q] g) ↔ f = g := fun {f g} ↦
    ⟨fun h ↦ funext fun ω ↦ by
      by_contra hne
      exact hQ_pos ω (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)),
     fun h ↦ h ▸ EventuallyEq.rfl⟩
  have hXm : ∀ k ≤ 2, StronglyMeasurable[crrPutFiltration k]
      (fun ω ↦ crrPutStock k ω / crrPutBond k ω) := by
    intro k hk; interval_cases k
    · change StronglyMeasurable[⊥] (fun _ : Fin 2 → Bool ↦ (100 : ℝ) / (5 / 4 : ℝ) ^ 0)
      exact stronglyMeasurable_const
    · exact (Measurable.of_discrete (f := fun b : Bool ↦ 100 * crrPutStep b / (5 / 4 : ℝ) ^ 1)
        ).stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    · let : MeasurableSpace (Fin 2 → Bool) := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hcond1 : ∀ f : (Fin 2 → Bool) → ℝ,
      Q[f | crrPutFiltration 1] = fun ω ↦ (1 / 2 : ℝ) * (f ![ω 0, false] + f ![ω 0, true]) := by
    intro f
    let g : (Fin 2 → Bool) → ℝ := fun ω ↦ (1 / 2 : ℝ) * (f ![ω 0, false] + f ![ω 0, true])
    have hg_sm : StronglyMeasurable[crrPutFiltration 1] g :=
      (Measurable.of_discrete (f := fun b : Bool ↦ (1 / 2 : ℝ) * (f ![b, false] + f ![b, true]))
        ).stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    refine hae_iff.mp (ae_eq_condExp_of_forall_setIntegral_eq (crrPutFiltration.le 1)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
      hg_sm.aestronglyMeasurable).symm
    rintro _ ⟨B, _, rfl⟩ _
    rw [← integral_indicator (crrPutFiltration.le 1 _ ⟨B, trivial, rfl⟩),
      ← integral_indicator (crrPutFiltration.le 1 _ ⟨B, trivial, rfl⟩),
      hQ_int, hQ_int, sum_fin2_bool, sum_fin2_bool]
    by_cases hBf : false ∈ B <;> by_cases hBt : true ∈ B <;> simp [g, hBf, hBt] <;> ring
  have hcond0 : ∀ f : (Fin 2 → Bool) → ℝ,
      Q[f | crrPutFiltration 0] = fun _ ↦ ∫ x, f x ∂Q := fun f ↦ by
    refine hae_iff.mp (ae_eq_condExp_of_forall_setIntegral_eq (crrPutFiltration.le 0)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    intro s hs _
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;>
      simp [Measure.restrict_univ]
  have hmart : ∀ k < 2,
      Q[fun ω ↦ crrPutStock (k + 1) ω / crrPutBond (k + 1) ω | crrPutFiltration k] =ᵐ[Q]
        fun ω ↦ crrPutStock k ω / crrPutBond k ω := by
    intro k hk; interval_cases k
    · rw [hcond0]; refine ae_of_all Q fun _ ↦ ?_
      rw [hQ_int, sum_fin2_bool]
      norm_num [crrPutStock, crrPutBond, crrPutStep]
    · rw [hcond1]; refine ae_of_all Q fun ω ↦ ?_
      rcases hω0 : ω 0 with _ | _ <;> norm_num [hω0, crrPutStock, crrPutBond, crrPutStep]
  have hint2 : ∫ ω, crrPutPayoff 2 ω / crrPutBond 2 ω ∂Q = 12 := by
    rw [hQ_int, sum_fin2_bool]
    norm_num [crrPutPayoff, crrPutStock, crrPutBond, crrPutStep]
  have hval1 : discountedAmericanValue crrPutFiltration Q 2 crrPutBond crrPutPayoff 1 =
      fun ω ↦ if ω 0 then 0 else 40 := by
    ext ω; rw [discountedAmericanValue_of_lt _ _ (by omega)]
    have h2 : discountedAmericanValue crrPutFiltration Q 2 crrPutBond crrPutPayoff 2 =
        fun ω' ↦ crrPutPayoff 2 ω' / crrPutBond 2 ω' :=
      funext (discountedAmericanValue_self _ _ _ _ _)
    rw [h2, hcond1]; rcases hω0 : ω 0 with _ | _ <;>
      norm_num [hω0, crrPutPayoff, crrPutStock, crrPutBond, crrPutStep]
  have hval0 : ∀ ω,
      discountedAmericanValue crrPutFiltration Q 2 crrPutBond crrPutPayoff 0 ω = 20 := fun ω ↦ by
    rw [discountedAmericanValue_of_lt _ _ (by omega), hval1, hcond0, hQ_int, sum_fin2_bool]
    norm_num [crrPutPayoff, crrPutStock, crrPutBond, crrPutStep]
  have hint0 : ∫ ω,
      discountedAmericanValue crrPutFiltration Q 2 crrPutBond crrPutPayoff 0 ω ∂Q = 20 := by
    simp only [hval0, integral_const, probReal_univ, one_smul]
  refine ⟨Q, crrPutFiltration, crrPutBond, crrPutStock, crrPutPayoff, hQ_prob, hQ_sing,
    fun _ _ ↦ rfl, fun k _ _ ↦ pow_pos (by norm_num) k,
    fun k hk _ ↦ by interval_cases k <;> norm_num [crrPutBond],
    fun _ _ ↦ stronglyMeasurable_const,
    hXm, hmart, fun _ _ ↦ rfl, hint2, hint0, by linarith⟩
end Witnesses

end ProbabilityTheory
