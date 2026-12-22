module

public import PaperLib.Probability.Finance.BinomialModel.Basic

/-!
# CRR Backward Pricing Tree, Explicit Delta-Hedging, Completeness, and No-Arbitrage

This module establishes completeness, explicit pathwise delta-hedging replication, unique
equivalent martingale measure, the sharp two-sided no-arbitrage criterion `d < R < u`, and
risk-neutral conditional expectation pricing for the multi-period Cox--Ross--Rubinstein (CRR)
binomial model built in `PaperLib.Probability.Finance.BinomialModel.Basic`:

1. Path-branching operator `ProbabilityTheory.crrBranch`, backward pricing tree
   `ProbabilityTheory.crrValueProcess`, and explicit delta and bond holdings
   `ProbabilityTheory.crrDelta` and `ProbabilityTheory.crrBondHolding`, with adaptedness and
   predictability (`ProbabilityTheory.stronglyMeasurable_crrValueProcess`,
   `ProbabilityTheory.isPredictableStrategy_crrDelta`,
   `ProbabilityTheory.stronglyMeasurable_crrBondHolding`).
2. Self-financing property (`ProbabilityTheory.isSelfFinancingPortfolio_crrBondHolding_crrDelta`,
   `ProbabilityTheory.isSelfFinancing_crrBondHolding_crrDelta`), exact pathwise wealth replication
   (`ProbabilityTheory.portfolioWealth_crrBondHolding_crrDelta_eq`), and market completeness
   (`ProbabilityTheory.isCompleteMarket_crr`).
3. Equivalent martingale measure existence and uniqueness
   (`ProbabilityTheory.isEquivalentMartingaleMeasure_crrMeasure`,
   `ProbabilityTheory.isEquivalentMartingaleMeasure_crr_iff`), sharp no-arbitrage criterion
   (`ProbabilityTheory.isArbitrageFreeMarket_crr_iff`), and dynamic/initial risk-neutral valuation
   (`ProbabilityTheory.crrValueProcess_eq_condExp`, `ProbabilityTheory.crrValueProcess_zero_eq`).

## Main declarations

* `ProbabilityTheory.crrBranch`, `ProbabilityTheory.crrValueProcess`,
  `ProbabilityTheory.crrDelta`, `ProbabilityTheory.crrBondHolding`: path-branching operator,
  backward pricing tree, and explicit delta-hedging portfolio.
* `ProbabilityTheory.isPredictableStrategy_crrDelta`,
  `ProbabilityTheory.stronglyMeasurable_crrBondHolding`,
  `ProbabilityTheory.isSelfFinancingPortfolio_crrBondHolding_crrDelta`,
  `ProbabilityTheory.isSelfFinancing_crrBondHolding_crrDelta`,
  `ProbabilityTheory.portfolioWealth_crrBondHolding_crrDelta_eq`: predictability, self-financing
  replication, and exact pathwise wealth identity.
* `ProbabilityTheory.isCompleteMarket_crr`,
  `ProbabilityTheory.isEquivalentMartingaleMeasure_crrMeasure`,
  `ProbabilityTheory.isEquivalentMartingaleMeasure_crr_iff`,
  `ProbabilityTheory.isArbitrageFreeMarket_crr_iff`: market completeness, unique EMM, and sharp
  no-arbitrage criterion `d < R < u`.
* `ProbabilityTheory.crrValueProcess_eq_condExp`, `ProbabilityTheory.crrValueProcess_zero_eq`:
  risk-neutral conditional expectation and date-`0` valuation representations.

## References

* Wanchaloem Wunkaew, Yuqing Liu, Kirill V. Golubnichiy, *Using the Newton-Raphson Method with
  Automatic Differentiation to Numerically Solve the Implied Volatility of Stock Options via the
  Binomial Model*, arXiv:2207.09033 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Finset
open scoped MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Backward pricing tree, explicit delta-hedging, completeness, and no-arbitrage -/

section CompletenessAndHedging

/-- Path-branching update setting coordinate `k` of `ω : Fin N → Bool` to `b : Bool` while leaving
all other coordinates unchanged. -/
def crrBranch {N : ℕ} (k : ℕ) (b : Bool) (ω : Fin N → Bool) : Fin N → Bool :=
  fun j ↦ if j.val = k then b else ω j

/-- Evaluation formula for `crrBranch`. -/
@[simp, grind =]
theorem crrBranch_apply {N : ℕ} (k : ℕ) (b : Bool) (ω : Fin N → Bool) (j : Fin N) :
    crrBranch k b ω j = if j.val = k then b else ω j :=
  (rfl)

/-- Updating `ω` at coordinate `k < N` with its actual step `ω ⟨k, hk⟩` recovers `ω`. -/
@[simp]
theorem crrBranch_self {N : ℕ} {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    crrBranch k (ω ⟨k, hk⟩) ω = ω := by
  ext j
  rw [crrBranch_apply]
  split_ifs with h
  · have hj : j = ⟨k, hk⟩ := Fin.ext h
    subst hj
    rfl
  · rfl

/-- If `ω₁` and `ω₂` agree on `< k`, then `crrBranch k b ω₁` and `crrBranch k b ω₂` agree on
`< k + 1`. -/
private lemma crrBranch_prefix_eq {N k : ℕ} (b : Bool) {ω₁ ω₂ : Fin N → Bool}
    (hpre : ∀ j : Fin N, j.val < k → ω₁ j = ω₂ j) :
    ∀ j : Fin N, j.val < k + 1 → crrBranch k b ω₁ j = crrBranch k b ω₂ j := by
  intro j hj
  simp only [crrBranch_apply]
  split_ifs with hjk
  · rfl
  · exact hpre j (by omega)

/-- Auxiliary backward induction operator `m ↦ V_{N - m}` for the CRR pricing tree. -/
private noncomputable def crrValueAux {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) :
    ℕ → (Fin N → Bool) → ℝ
  | 0, ω => H ω
  | m + 1, ω =>
    let q := crrRiskNeutralProb R u d
    R⁻¹ * (q * crrValueAux R u d H m (crrBranch (N - (m + 1)) true ω) +
      (1 - q) * crrValueAux R u d H m (crrBranch (N - (m + 1)) false ω))

/-- The backward CRR pricing tree `V_k(ω)` on `Fin N → Bool`: equal to `H ω` for `N ≤ k`, and
satisfying `V_k(ω) = R⁻¹ * (q* V_{k+1}(crrBranch k true ω) + (1 - q*) V_{k+1}(crrBranch k false ω))`
for `k < N`. -/
noncomputable def crrValueProcess {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) (k : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  crrValueAux R u d H (N - k) ω

/-- Definitional piecewise backward recursion for `crrValueProcess`. -/
theorem crrValueProcess_def {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) (k : ℕ)
    (ω : Fin N → Bool) :
    crrValueProcess R u d H k ω =
      if k < N then
        R⁻¹ * (crrRiskNeutralProb R u d * crrValueProcess R u d H (k + 1) (crrBranch k true ω) +
          (1 - crrRiskNeutralProb R u d) *
            crrValueProcess R u d H (k + 1) (crrBranch k false ω))
      else H ω := by
  split_ifs with hk
  · obtain ⟨m, hm⟩ : ∃ m, N - k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hsub1 : N - (k + 1) = m := by omega
    have hsub2 : N - (m + 1) = k := by omega
    change crrValueAux R u d H (N - k) ω =
      R⁻¹ * (crrRiskNeutralProb R u d * crrValueAux R u d H (N - (k + 1)) (crrBranch k true ω) +
        (1 - crrRiskNeutralProb R u d) *
          crrValueAux R u d H (N - (k + 1)) (crrBranch k false ω))
    rw [hm, crrValueAux, hsub1, hsub2]
  · have h0 : N - k = 0 := by omega
    change crrValueAux R u d H (N - k) ω = H ω
    rw [h0, crrValueAux]

/-- Beyond or at horizon `N`, `crrValueProcess R u d H k ω` equals the terminal payoff `H ω`. -/
theorem crrValueProcess_of_ge {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) {k : ℕ}
    (hk : N ≤ k) (ω : Fin N → Bool) :
    crrValueProcess R u d H k ω = H ω := by
  rw [crrValueProcess_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hk))]

/-- At maturity `N`, `crrValueProcess R u d H N ω` equals `H ω`. -/
@[simp, grind =]
theorem crrValueProcess_self {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) (ω : Fin N → Bool) :
    crrValueProcess R u d H N ω = H ω :=
  crrValueProcess_of_ge R u d H le_rfl ω

/-- Backward Bellman-free one-step pricing recursion of `crrValueProcess` for `k < N`. -/
theorem crrValueProcess_of_lt {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) {k : ℕ}
    (hk : k < N) (ω : Fin N → Bool) :
    crrValueProcess R u d H k ω =
      R⁻¹ * (crrRiskNeutralProb R u d * crrValueProcess R u d H (k + 1) (crrBranch k true ω) +
        (1 - crrRiskNeutralProb R u d) *
          crrValueProcess R u d H (k + 1) (crrBranch k false ω)) := by
  rw [crrValueProcess_def, ite_eq_left_of_eq_true _ _ (eq_true hk)]

/-- Adaptedness of `crrValueProcess R u d H k` to `crrFiltration N k` for every `k : ℕ`. -/
theorem stronglyMeasurable_crrValueProcess {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ)
    (k : ℕ) :
    StronglyMeasurable[crrFiltration N k] (crrValueProcess R u d H k) := by
  by_cases hge : N ≤ k
  · exact stronglyMeasurable_crrFiltration_of_ge hge _
  · push Not at hge
    suffices haux : ∀ m ≤ N,
        StronglyMeasurable[crrFiltration N (N - m)] (crrValueProcess R u d H (N - m)) by
      have h := haux (N - k) (Nat.sub_le N k)
      rwa [Nat.sub_sub_self hge.le] at h
    intro m hm
    induction m with
    | zero =>
      rw [Nat.sub_zero]
      exact stronglyMeasurable_crrFiltration_of_ge le_rfl _
    | succ r ih =>
      rw [stronglyMeasurable_crrFiltration_iff]
      intro ω₁ ω₂ hpre
      set k' := N - (r + 1)
      have hk' : k' < N := by omega
      have hnext : N - r = k' + 1 := by omega
      have ih' := stronglyMeasurable_crrFiltration_iff.mp (ih (by omega))
      rw [hnext] at ih'
      rw [crrValueProcess_of_lt R u d H hk', crrValueProcess_of_lt R u d H hk',
        ih' _ _ (crrBranch_prefix_eq true hpre), ih' _ _ (crrBranch_prefix_eq false hpre)]

/-- The explicit CRR delta-hedging stock position at date `k`:
`(V_{k+1}(crrBranch k true ω) - V_{k+1}(crrBranch k false ω)) / ((u - d) * S_k(ω))`. -/
noncomputable def crrDelta {N : ℕ} (S₀ R u d : ℝ) (H : (Fin N → Bool) → ℝ) (k : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  (crrValueProcess R u d H (k + 1) (crrBranch k true ω) -
    crrValueProcess R u d H (k + 1) (crrBranch k false ω)) /
      ((u - d) * crrStock S₀ R u d k ω)

/-- Definitional formula for `crrDelta`. -/
theorem crrDelta_def {N : ℕ} (S₀ R u d : ℝ) (H : (Fin N → Bool) → ℝ) (k : ℕ)
    (ω : Fin N → Bool) :
    crrDelta S₀ R u d H k ω =
      (crrValueProcess R u d H (k + 1) (crrBranch k true ω) -
        crrValueProcess R u d H (k + 1) (crrBranch k false ω)) /
          ((u - d) * crrStock S₀ R u d k ω) :=
  (rfl)

/-- The explicit CRR replicating bond position at date `k`:
`(u * V_{k+1}(crrBranch k false ω) - d * V_{k+1}(crrBranch k true ω)) / (R ^ (k + 1) * (u - d))`. -/
noncomputable def crrBondHolding {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) (k : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  (u * crrValueProcess R u d H (k + 1) (crrBranch k false ω) -
    d * crrValueProcess R u d H (k + 1) (crrBranch k true ω)) /
      (R ^ (k + 1) * (u - d))

/-- Definitional formula for `crrBondHolding`. -/
theorem crrBondHolding_def {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ) (k : ℕ)
    (ω : Fin N → Bool) :
    crrBondHolding R u d H k ω =
      (u * crrValueProcess R u d H (k + 1) (crrBranch k false ω) -
        d * crrValueProcess R u d H (k + 1) (crrBranch k true ω)) /
          (R ^ (k + 1) * (u - d)) :=
  (rfl)

/-- Predictability of the CRR delta-hedging risky strategy on horizon `N`. -/
theorem isPredictableStrategy_crrDelta {N : ℕ} (S₀ R u d : ℝ) (H : (Fin N → Bool) → ℝ) :
    IsPredictableStrategy (crrFiltration N) N (fun _ : Unit ↦ crrDelta S₀ R u d H) := by
  rw [isPredictableStrategy_iff]
  intro _ k _
  rw [stronglyMeasurable_crrFiltration_iff]
  intro ω₁ ω₂ hpre
  have hv := stronglyMeasurable_crrFiltration_iff.mp
    (stronglyMeasurable_crrValueProcess R u d H (k + 1))
  have hs := stronglyMeasurable_crrFiltration_iff.mp
    (stronglyMeasurable_crrStock (N := N) S₀ R u d k)
  rw [crrDelta_def, crrDelta_def, hv _ _ (crrBranch_prefix_eq true hpre),
    hv _ _ (crrBranch_prefix_eq false hpre), hs _ _ hpre]

/-- Adaptedness (`crrFiltration N k`-strong measurability) of `crrBondHolding R u d H k` at every
date `k`. -/
theorem stronglyMeasurable_crrBondHolding {N : ℕ} (R u d : ℝ) (H : (Fin N → Bool) → ℝ)
    (k : ℕ) :
    StronglyMeasurable[crrFiltration N k] (crrBondHolding R u d H k) := by
  rw [stronglyMeasurable_crrFiltration_iff]
  intro ω₁ ω₂ hpre
  have hv := stronglyMeasurable_crrFiltration_iff.mp
    (stronglyMeasurable_crrValueProcess R u d H (k + 1))
  rw [crrBondHolding_def, crrBondHolding_def, hv _ _ (crrBranch_prefix_eq false hpre),
    hv _ _ (crrBranch_prefix_eq true hpre)]

private lemma portfolioCost_crrBondHolding_crrDelta {N : ℕ} {S₀ R u d : ℝ}
    (hS₀ : 0 < S₀) (hR : 0 < R) (hu : 0 < u) (hd : 0 < d) (hud : u ≠ d)
    (H : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    portfolioCost (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d)
      (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta S₀ R u d H) k ω =
      crrValueProcess R u d H k ω := by
  have hSk : crrStock S₀ R u d k ω ≠ 0 := (crrStock_pos hS₀ hR hu hd k ω).ne'
  have hRk : R ^ k ≠ 0 := (pow_pos hR k).ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hud' : u - d ≠ 0 := sub_ne_zero.mpr hud
  simp only [portfolioCost_apply, Finset.univ_unique, PUnit.default_eq_unit, sum_singleton,
    crrBond_apply, crrBondHolding_def, crrDelta_def]
  rw [crrValueProcess_of_lt R u d H hk, one_sub_crrRiskNeutralProb hud, crrRiskNeutralProb_def,
    pow_succ]
  field_simp [hSk, hRk, hR0, hud']
  ring

private lemma portfolioPayoff_crrBondHolding_crrDelta {N : ℕ} {S₀ R u d : ℝ}
    (hS₀ : 0 < S₀) (hR : 0 < R) (hu : 0 < u) (hd : 0 < d) (hud : u ≠ d)
    (H : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    portfolioPayoff (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d)
      (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta S₀ R u d H) k ω =
      crrValueProcess R u d H (k + 1) ω := by
  have hSk : crrStock S₀ R u d k ω ≠ 0 := (crrStock_pos hS₀ hR hu hd k ω).ne'
  have hRk1 : R ^ (k + 1) ≠ 0 := (pow_pos hR (k + 1)).ne'
  have hud' : u - d ≠ 0 := sub_ne_zero.mpr hud
  have hself := crrBranch_self hk ω
  simp only [portfolioPayoff_apply, Finset.univ_unique, PUnit.default_eq_unit, sum_singleton,
    crrBond_apply, crrBondHolding_def, crrDelta_def, crrStock_succ_of_lt S₀ R u d hk]
  cases hω : ω ⟨k, hk⟩
  · rw [hω] at hself
    simp only [crrStepFactor_false]
    conv_rhs => rw [← hself]
    field_simp [hSk, hRk1, hud']
    ring
  · rw [hω] at hself
    simp only [crrStepFactor_true]
    conv_rhs => rw [← hself]
    field_simp [hSk, hRk1, hud']
    ring

/-- **Self-financing property of the CRR delta-hedging portfolio:** for any claim `H`,
`(crrBondHolding R u d H, crrDelta S₀ R u d H)` is self-financing on horizon `N`. -/
theorem isSelfFinancingPortfolio_crrBondHolding_crrDelta {N : ℕ} {S₀ R u d : ℝ}
    (hS₀ : 0 < S₀) (hR : 0 < R) (hu : 0 < u) (hd : 0 < d) (hud : u ≠ d)
    (H : (Fin N → Bool) → ℝ) :
    IsSelfFinancingPortfolio N (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d)
      (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta S₀ R u d H) := by
  rw [isSelfFinancingPortfolio_iff]
  intro k hk ω
  rw [portfolioCost_crrBondHolding_crrDelta hS₀ hR hu hd hud H hk ω,
    portfolioPayoff_crrBondHolding_crrDelta hS₀ hR hu hd hud H (by omega) ω]

/-- Layer 2 `TauCeti.Finance.IsSelfFinancing` form of CRR delta-hedging self-financing. -/
theorem isSelfFinancing_crrBondHolding_crrDelta {N : ℕ} {S₀ R u d : ℝ}
    (hS₀ : 0 < S₀) (hR : 0 < R) (hu : 0 < u) (hd : 0 < d) (hud : u ≠ d)
    (H : (Fin N → Bool) → ℝ) :
    TauCeti.Finance.IsSelfFinancing id N (crrDelta S₀ R u d H) (crrBondHolding R u d H)
      (crrStock S₀ R u d) (crrBond R) :=
  (isSelfFinancingPortfolio_unique_iff N (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d)
    (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta S₀ R u d H)).mp
      (isSelfFinancingPortfolio_crrBondHolding_crrDelta hS₀ hR hu hd hud H)

/-- **Exact pathwise wealth and terminal replication of the CRR delta-hedging portfolio:** for
`1 ≤ N` and `k ≤ N`, `portfolioWealth` of `(crrBondHolding, crrDelta)` equals
`crrValueProcess R u d H k ω`, and at maturity `k = N` it equals `H ω` identically. -/
theorem portfolioWealth_crrBondHolding_crrDelta_eq {N : ℕ} (hN : 1 ≤ N) {S₀ R u d : ℝ}
    (hS₀ : 0 < S₀) (hR : 0 < R) (hu : 0 < u) (hd : 0 < d) (hud : u ≠ d)
    (H : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k ≤ N) (ω : Fin N → Bool) :
    portfolioWealth (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d)
      (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta S₀ R u d H) k ω =
      crrValueProcess R u d H k ω := by
  cases k with
  | zero =>
    rw [portfolioWealth_zero]
    exact portfolioCost_crrBondHolding_crrDelta hS₀ hR hu hd hud H hN ω
  | succ m =>
    rw [portfolioWealth_succ]
    exact portfolioPayoff_crrBondHolding_crrDelta hS₀ hR hu hd hud H hk ω

/-- **Market completeness of the multi-period CRR binomial model:** whenever `0 < S₀`, `0 < R`,
`0 < u`, `0 < d`, and `u ≠ d`, every contingent claim `H : (Fin N → Bool) → ℝ` is attainable on
horizon `N`. -/
theorem isCompleteMarket_crr {N : ℕ} {S₀ R u d : ℝ}
    (hS₀ : 0 < S₀) (hR : 0 < R) (hu : 0 < u) (hd : 0 < d) (hud : u ≠ d) :
    IsCompleteMarket (crrFiltration N) N (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d) := by
  rw [isCompleteMarket_iff]
  intro H
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [isAttainableClaim_iff]
    refine ⟨H Fin.elim0, 0, isPredictableStrategy_zero _ 0, fun ω ↦ ?_⟩
    have hω : ω = Fin.elim0 := funext fun j ↦ j.elim0
    rw [hω, crrBond_apply, pow_zero, div_one, multiAssetGains_zero, add_zero]
  · have hS₀_ne : ∀ k ≤ N, ∀ ω : Fin N → Bool, crrBond R k ω ≠ 0 :=
      fun k _ ω ↦ (crrBond_pos hR k ω).ne'
    rw [isAttainableClaim_iff_exists_selfFinancingPortfolio hS₀_ne]
    have hv0_const : ∀ ω : Fin N → Bool,
        crrValueProcess R u d H 0 ω = crrValueProcess R u d H 0 (fun _ ↦ false) := by
      intro ω
      exact stronglyMeasurable_crrFiltration_iff.mp
        (stronglyMeasurable_crrValueProcess R u d H 0) ω _ fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
    refine ⟨crrValueProcess R u d H 0 (fun _ ↦ false), crrBondHolding R u d H,
      fun _ : Unit ↦ crrDelta S₀ R u d H, isPredictableStrategy_crrDelta S₀ R u d H,
      isSelfFinancingPortfolio_crrBondHolding_crrDelta hS₀ hR hu hd hud H,
      fun ω ↦ ?_, fun ω ↦ ?_⟩
    · rw [portfolioWealth_crrBondHolding_crrDelta_eq hN hS₀ hR hu hd hud H (Nat.zero_le N) ω,
        hv0_const ω, crrBond_apply, pow_zero, mul_one]
    · rw [portfolioWealth_crrBondHolding_crrDelta_eq hN hS₀ hR hu hd hud H le_rfl ω,
        crrValueProcess_self]

/-- Single-step Bernoulli branch expectation identity on `Fin N → Bool` for `k < N`: for any
function `f` and any `A ∈ crrFiltration N k`, splitting paths according to `ω ⟨k, hk⟩` shows that
if `g ω = q * f (crrBranch k true ω) + (1 - q) * f (crrBranch k false ω)`, then
`∫ ω in A, f ω ∂crrMeasure N q = ∫ ω in A, g ω ∂crrMeasure N q` whenever `0 ≤ q ≤ 1`. -/
private lemma setIntegral_crrMeasure_branch {N k : ℕ} (hk : k < N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {A : Set (Fin N → Bool)}
    (hA : MeasurableSet[crrFiltration N k] A) (f : (Fin N → Bool) → ℝ) :
    ∫ ω in A, f ω ∂crrMeasure N q =
      ∫ ω in A,
        (q * f (crrBranch k true ω) + (1 - q) * f (crrBranch k false ω)) ∂crrMeasure N q := by
  have hAm : MeasurableSet A := (crrFiltration N).le k A hA
  have hq_nonneg : ∀ ω : Fin N → Bool, 0 ≤ crrPathWeight q ω := fun ω ↦ by
    rw [crrPathWeight_def]
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)
  rw [← integral_indicator hAm, ← integral_indicator hAm, crrMeasure_def,
    integral_finiteWeightMeasure hq_nonneg, integral_finiteWeightMeasure hq_nonneg, dotProduct,
    dotProduct]
  classical
  let rest : (Fin N → Bool) → ℝ := fun ω ↦
    ∏ j ∈ univ.erase ⟨k, hk⟩, (if ω j then q else 1 - q)
  have hweight : ∀ ω : Fin N → Bool,
      crrPathWeight q ω = (if ω ⟨k, hk⟩ then q else 1 - q) * rest ω := fun ω ↦ by
    rw [crrPathWeight_eq_prod, ← mul_prod_erase univ _ (mem_univ ⟨k, hk⟩)]
  have hrest_flip : ∀ (b : Bool) (ω : Fin N → Bool), rest (crrBranch k b ω) = rest ω :=
    fun b ω ↦ prod_congr rfl fun j hj ↦ by
      have hne : j.val ≠ k := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
      simp [crrBranch_apply, hne]
  have hA_flip : ∀ (b : Bool) (ω : Fin N → Bool), crrBranch k b ω ∈ A ↔ ω ∈ A :=
    fun b ω ↦ measurableSet_crrFiltration_iff.mp hA _ _ fun j hj ↦ by
      have hne : j.val ≠ k := by omega
      simp [crrBranch_apply, hne]
  let Ut := univ.filter fun ω : Fin N → Bool ↦ ω ⟨k, hk⟩ = true
  let Uf := univ.filter fun ω : Fin N → Bool ↦ ω ⟨k, hk⟩ = false
  have hunion : (univ : Finset (Fin N → Bool)) = Ut ∪ Uf := by
    ext ω; simp only [Ut, Uf, mem_union, mem_filter, mem_univ, true_and]; cases ω ⟨k, hk⟩ <;> simp
  have hdisj : Disjoint Ut Uf := by
    rw [disjoint_filter]; intro ω _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  have hbij : ∀ G : (Fin N → Bool) → ℝ,
      ∑ ω ∈ Uf, G ω = ∑ ω ∈ Ut, G (crrBranch k false ω) := fun G ↦ by
    refine (Finset.sum_bij (fun ω _ ↦ crrBranch k false ω) ?_ ?_ ?_ ?_).symm
    · intro ω _
      simp [Uf, crrBranch_apply]
    · intro ω₁ h₁ ω₂ h₂ heq
      ext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        exact (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
      · have hj := congrFun heq j
        have hne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
        simpa [crrBranch_apply, hne] using hj
    · intro ω hω
      refine ⟨crrBranch k true ω, by simp [Ut, crrBranch_apply], ?_⟩
      ext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        simp [crrBranch_apply, (mem_filter.mp hω).2]
      · have hne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
        simp [crrBranch_apply, hne]
    · intro _ _; rfl
  rw [hunion, sum_union hdisj, sum_union hdisj, hbij, hbij, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun ω hω ↦ ?_
  have hωt : ω ⟨k, hk⟩ = true := (mem_filter.mp hω).2
  have hbt : crrBranch k true ω = ω := by rw [← hωt, crrBranch_self hk]
  have hbf_t : crrBranch k true (crrBranch k false ω) = ω := by
    ext j
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hj
      simp [crrBranch_apply, hωt]
    · simp [crrBranch_apply, hjk]
  have hbf_f : crrBranch k false (crrBranch k false ω) = crrBranch k false ω := by
    ext j
    by_cases hjk : j.val = k <;> simp [crrBranch_apply, hjk]
  rw [hweight ω, hweight (crrBranch k false ω), hrest_flip false ω]
  have hkf : crrBranch k false ω ⟨k, hk⟩ = false := by simp [crrBranch_apply]
  rw [hωt, hkf]
  by_cases hmem : ω ∈ A
  · have hmem' : crrBranch k false ω ∈ A := (hA_flip false ω).mpr hmem
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hbt, hbf_t, hbf_f,
      ↓reduceIte, Bool.false_eq_true]
    ring
  · have hmem' : crrBranch k false ω ∉ A := fun hm ↦ hmem ((hA_flip false ω).mp hm)
    simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero, add_zero]

/-- **Equivalent martingale measure property of `crrMeasure N (crrRiskNeutralProb R u d)`:** when
`0 < d < R < u` and `P` assigns nonzero mass to every path,
`crrMeasure N (crrRiskNeutralProb R u d)` is an equivalent martingale measure for the CRR market
on horizon `N`. -/
theorem isEquivalentMartingaleMeasure_crrMeasure {N : ℕ} {S₀ R u d : ℝ}
    {P : Measure (Fin N → Bool)} (hP : ∀ ω, P {ω} ≠ 0)
    (hd : 0 < d) (hdR : d < R) (hRu : R < u) :
    IsEquivalentMartingaleMeasure (crrFiltration N) P
      (crrMeasure N (crrRiskNeutralProb R u d)) N
      (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d) := by
  have hdu : d < u := hdR.trans hRu
  have hud : u ≠ d := hdu.ne'
  have hR : 0 < R := hd.trans hdR
  obtain ⟨hq0, hq1⟩ := (crrRiskNeutralProb_mem_Ioo_iff hdu).mpr ⟨hdR, hRu⟩
  set q := crrRiskNeutralProb R u d
  have hprob : IsProbabilityMeasure (crrMeasure N q) :=
    isProbabilityMeasure_crrMeasure N hq0.le hq1.le
  have hpos_wt : ∀ ω : Fin N → Bool, 0 < crrPathWeight q ω := fun ω ↦ by
    rw [crrPathWeight_def]
    exact mul_pos (pow_pos hq0 _) (pow_pos (sub_pos.mpr hq1) _)
  have hac := absolutelyContinuous_finiteWeightMeasure hP hpos_wt
  rw [← crrMeasure_def] at hac
  rw [isEquivalentMartingaleMeasure_iff]
  refine ⟨hprob, hac.1, hac.2, fun u' k _ ↦ ?_, fun _ _ _ ↦ Integrable.of_finite,
    fun u' k hk ↦ ?_⟩
  · cases u'
    exact stronglyMeasurable_discounted_crrStock S₀ R u d k
  · cases u'
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((crrFiltration N).le k) Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
      (stronglyMeasurable_discounted_crrStock S₀ R u d k).aestronglyMeasurable).symm
    intro A hA _
    rw [setIntegral_crrMeasure_branch hk hq0.le hq1.le hA
      (discountedAssetPrice (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d) () (k + 1))]
    refine setIntegral_congr_fun ((crrFiltration N).le k A hA) fun ω _ ↦ ?_
    have hSk_t : crrStock S₀ R u d k (crrBranch k true ω) = crrStock S₀ R u d k ω :=
      stronglyMeasurable_crrFiltration_iff.mp (stronglyMeasurable_crrStock (N := N) S₀ R u d k) _ _
        fun j hj ↦ by simp [crrBranch_apply, show j.val ≠ k by omega]
    have hSk_f : crrStock S₀ R u d k (crrBranch k false ω) = crrStock S₀ R u d k ω :=
      stronglyMeasurable_crrFiltration_iff.mp (stronglyMeasurable_crrStock (N := N) S₀ R u d k) _ _
        fun j hj ↦ by simp [crrBranch_apply, show j.val ≠ k by omega]
    simp only [discountedAssetPrice_apply, crrBond_apply, crrStock_succ_of_lt S₀ R u d hk,
      hSk_t, hSk_f, crrBranch_apply, ↓reduceIte, crrStepFactor_true, crrStepFactor_false,
      pow_succ]
    have hstep : q * u + (1 - q) * d = R := crrRiskNeutralProb_mul_add hud
    have hRk : R ^ k ≠ 0 := (pow_pos hR k).ne'
    have hR0 : R ≠ 0 := hR.ne'
    field_simp [hRk, hR0]
    linear_combination -crrStock S₀ R u d k ω * hstep

/-- **Uniqueness of the CRR equivalent martingale measure:** when `0 < S₀`, `0 < d < R < u`, and
`P` assigns nonzero mass to every path, `Q` is an equivalent martingale measure for the CRR market
on horizon `N` if and only if `Q = crrMeasure N (crrRiskNeutralProb R u d)`. -/
theorem isEquivalentMartingaleMeasure_crr_iff {N : ℕ} {S₀ R u d : ℝ}
    {P Q : Measure (Fin N → Bool)} (hP : ∀ ω, P {ω} ≠ 0)
    (hS₀ : 0 < S₀) (hd : 0 < d) (hdR : d < R) (hRu : R < u) :
    IsEquivalentMartingaleMeasure (crrFiltration N) P Q N
      (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d) ↔
      Q = crrMeasure N (crrRiskNeutralProb R u d) := by
  have hR : 0 < R := hd.trans hdR
  have hu : 0 < u := hR.trans hRu
  have hud : u ≠ d := (hdR.trans hRu).ne'
  have hemm_crr := isEquivalentMartingaleMeasure_crrMeasure (S₀ := S₀) hP hd hdR hRu
  have hadp : ∀ i : Unit, ∀ k ≤ N,
      StronglyMeasurable[crrFiltration N k]
        (discountedAssetPrice (crrBond R) (fun _ ↦ crrStock S₀ R u d) i k) := by
    intro i k _
    cases i
    exact stronglyMeasurable_discounted_crrStock S₀ R u d k
  have hNA : IsArbitrageFreeMarket (crrFiltration N) P N
      (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d) :=
    (isArbitrageFreeMarket_iff_exists_emm hP hadp).mpr ⟨_, hemm_crr⟩
  have hcomp := isCompleteMarket_crr (N := N) hS₀ hR hu hd hud
  have hsub := (isCompleteMarket_iff_subsingleton_emm hP
    (fun ω ↦ (crrBond_pos hR N ω).ne') hadp hNA).mp hcomp
  exact ⟨fun hQ ↦ hsub Q _ hQ hemm_crr, fun hQ ↦ hQ ▸ hemm_crr⟩

/-- **Sharp no-arbitrage criterion for the CRR binomial model:** for `1 ≤ N`, `0 < S₀`, `0 < d < u`,
`0 < R`, and any full-support reference measure `P` on `Fin N → Bool`, the CRR market is
arbitrage-free on horizon `N` if and only if `d < R ∧ R < u`. -/
theorem isArbitrageFreeMarket_crr_iff {N : ℕ} (hN : 1 ≤ N) {S₀ R u d : ℝ}
    {P : Measure (Fin N → Bool)} (hP : ∀ ω, P {ω} ≠ 0)
    (hS₀ : 0 < S₀) (hR : 0 < R) (hd : 0 < d) (hdu : d < u) :
    IsArbitrageFreeMarket (crrFiltration N) P N
      (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d) ↔ d < R ∧ R < u := by
  have hadp : ∀ i : Unit, ∀ k ≤ N,
      StronglyMeasurable[crrFiltration N k]
        (discountedAssetPrice (crrBond R) (fun _ ↦ crrStock S₀ R u d) i k) := by
    intro i k _
    cases i
    exact stronglyMeasurable_discounted_crrStock S₀ R u d k
  rw [isArbitrageFreeMarket_iff_exists_emm hP hadp]
  constructor
  · rintro ⟨Q, hemm⟩
    let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
    obtain ⟨hq_pos, hq_sum, hq_ortho⟩ := hemm.real_singleton_pos_and_ortho hP
    have hpred : IsPredictableStrategy (crrFiltration N) N
        (singleStepStrategy () 0 (fun _ ↦ 1)) :=
      isPredictableStrategy_singleStepStrategy _ N () 0 stronglyMeasurable_const
    have hortho0 := hq_ortho _ (multiAssetGains_mem_discountedGainSubmodule hpred)
    have hstep : ∀ ω : Fin N → Bool,
        multiAssetGains (discountedAssetPrice (crrBond R) (fun _ ↦ crrStock S₀ R u d))
          (singleStepStrategy () 0 (fun _ ↦ 1)) N ω =
          (S₀ / R) * (crrStepFactor u d (ω ⟨0, hN⟩) - R) := fun ω ↦ by
      rw [multiAssetGains_singleStepStrategy _ () hN]
      simp only [discountedAssetPrice_apply, crrBond_apply, zero_add, pow_one, pow_zero, div_one,
        crrStock_succ_of_lt S₀ R u d hN, crrStock_zero, one_mul]
      have hR0 : R ≠ 0 := hR.ne'
      field_simp [hR0]
    simp only [dotProduct, hstep] at hortho0
    have hfactor : ∑ ω : Fin N → Bool,
        Q.real {ω} * ((S₀ / R) * (crrStepFactor u d (ω ⟨0, hN⟩) - R)) =
        (S₀ / R) * ∑ ω : Fin N → Bool,
          Q.real {ω} * (crrStepFactor u d (ω ⟨0, hN⟩) - R) := by
      rw [mul_sum]
      refine sum_congr rfl fun ω _ ↦ by ring
    rw [hfactor] at hortho0
    have hsum0 : ∑ ω : Fin N → Bool,
        Q.real {ω} * (crrStepFactor u d (ω ⟨0, hN⟩) - R) = 0 :=
      (mul_eq_zero.mp hortho0).resolve_left (div_pos hS₀ hR).ne'
    let ω_up : Fin N → Bool := fun _ ↦ true
    let ω_dn : Fin N → Bool := fun _ ↦ false
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hnonneg : ∀ ω : Fin N → Bool,
          0 ≤ Q.real {ω} * (crrStepFactor u d (ω ⟨0, hN⟩) - R) := fun ω ↦ by
        refine mul_nonneg (hq_pos ω).le ?_
        cases ω ⟨0, hN⟩
        · simp only [crrStepFactor_false]; linarith
        · simp only [crrStepFactor_true]; linarith
      have hpos_up : 0 < Q.real {ω_up} * (crrStepFactor u d (ω_up ⟨0, hN⟩) - R) := by
        simp only [ω_up, crrStepFactor_true]
        exact mul_pos (hq_pos ω_up) (by linarith)
      have hsum_pos : 0 < ∑ ω : Fin N → Bool,
          Q.real {ω} * (crrStepFactor u d (ω ⟨0, hN⟩) - R) :=
        Finset.sum_pos' (fun ω _ ↦ hnonneg ω) ⟨ω_up, mem_univ _, hpos_up⟩
      linarith
    · by_contra hge
      push Not at hge
      have hnonpos : ∀ ω : Fin N → Bool,
          Q.real {ω} * (crrStepFactor u d (ω ⟨0, hN⟩) - R) ≤ 0 := fun ω ↦ by
        refine mul_nonpos_of_nonneg_of_nonpos (hq_pos ω).le ?_
        cases ω ⟨0, hN⟩
        · simp only [crrStepFactor_false]; linarith
        · simp only [crrStepFactor_true]; linarith
      have hneg_dn : Q.real {ω_dn} * (crrStepFactor u d (ω_dn ⟨0, hN⟩) - R) < 0 := by
        simp only [ω_dn, crrStepFactor_false]
        exact mul_neg_of_pos_of_neg (hq_pos ω_dn) (by linarith)
      have hsum_neg : ∑ ω : Fin N → Bool,
          Q.real {ω} * (crrStepFactor u d (ω ⟨0, hN⟩) - R) < 0 := by
        have h1 : ∑ ω : Fin N → Bool,
            -(Q.real {ω} * (crrStepFactor u d (ω ⟨0, hN⟩) - R)) > 0 :=
          Finset.sum_pos' (fun ω _ ↦ neg_nonneg.mpr (hnonpos ω))
            ⟨ω_dn, mem_univ _, neg_pos.mpr hneg_dn⟩
        rw [sum_neg_distrib] at h1
        linarith
      linarith
  · rintro ⟨hdR, hRu⟩
    exact ⟨_, isEquivalentMartingaleMeasure_crrMeasure hP hd hdR hRu⟩

/-- **Risk-neutral conditional expectation representation of `crrValueProcess`:** for `1 ≤ N`,
`0 < d < R < u`, and `k ≤ N`, `crrValueProcess R u d H k ω / R ^ k` equals the conditional
expectation of `H / R ^ N` under `Q* = crrMeasure N (crrRiskNeutralProb R u d)` given
`crrFiltration N k`. -/
theorem crrValueProcess_eq_condExp {N : ℕ} (hN : 1 ≤ N) {R u d : ℝ}
    (hd : 0 < d) (hdR : d < R) (hRu : R < u) (H : (Fin N → Bool) → ℝ)
    {k : ℕ} (hk : k ≤ N) (ω : Fin N → Bool) :
    crrValueProcess R u d H k ω / R ^ k =
      (crrMeasure N (crrRiskNeutralProb R u d))[fun ω' ↦ H ω' / R ^ N | crrFiltration N k] ω := by
  have hR : 0 < R := hd.trans hdR
  have hu : 0 < u := hR.trans hRu
  have hud : u ≠ d := (hdR.trans hRu).ne'
  have hP : ∀ ω' : Fin N → Bool, crrMeasure N (1 / 2) {ω'} ≠ 0 := fun ω' ↦ by
    rw [crrMeasure_def, finiteWeightMeasure_singleton, crrPathWeight_def]
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))).ne'
  have hemm := isEquivalentMartingaleMeasure_crrMeasure (S₀ := (1 : ℝ)) hP hd hdR hRu
  have hsf := isSelfFinancingPortfolio_crrBondHolding_crrDelta zero_lt_one hR hu hd hud H
  have hS₀_ne : ∀ j ≤ N, ∀ ω' : Fin N → Bool, crrBond R j ω' ≠ 0 :=
    fun j _ ω' ↦ (crrBond_pos hR j ω').ne'
  have hvm : StronglyMeasurable[crrFiltration N 0]
      (fun ω' ↦ portfolioCost (crrBond R) (fun _ : Unit ↦ crrStock 1 R u d)
        (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta 1 R u d H) 0 ω' / crrBond R 0 ω') := by
    have hfn : (fun ω' ↦ portfolioCost (crrBond R) (fun _ : Unit ↦ crrStock 1 R u d)
        (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta 1 R u d H) 0 ω' / crrBond R 0 ω') =
        fun ω' ↦ crrValueProcess R u d H 0 ω' / 1 := by
      ext ω'
      rw [portfolioCost_crrBondHolding_crrDelta zero_lt_one hR hu hd hud H hN ω', crrBond_zero]
    rw [hfn]
    exact (stronglyMeasurable_crrValueProcess R u d H 0).div stronglyMeasurable_const
  have hterm : ∀ ω', portfolioWealth (crrBond R) (fun _ : Unit ↦ crrStock 1 R u d)
      (crrBondHolding R u d H) (fun _ : Unit ↦ crrDelta 1 R u d H) N ω' = H ω' := fun ω' ↦ by
    rw [portfolioWealth_crrBondHolding_crrDelta_eq hN zero_lt_one hR hu hd hud H le_rfl ω',
      crrValueProcess_self]
  have hval := hemm.discounted_wealth_eq_condExp hP hsf hS₀_ne hvm
    (isPredictableStrategy_crrDelta 1 R u d H) hterm hk ω
  simp_rw [crrBond_apply] at hval
  rwa [portfolioWealth_crrBondHolding_crrDelta_eq hN zero_lt_one hR hu hd hud H hk ω] at hval

/-- Initial risk-neutral valuation identity at date `0`: for any `N : ℕ` and `0 < d < R < u`,
`crrValueProcess R u d H 0 ω = (R ^ N)⁻¹ * ∫ ω', H ω' ∂crrMeasure N (crrRiskNeutralProb R u d)`. -/
theorem crrValueProcess_zero_eq {N : ℕ} {R u d : ℝ}
    (hd : 0 < d) (hdR : d < R) (hRu : R < u) (H : (Fin N → Bool) → ℝ) (ω : Fin N → Bool) :
    crrValueProcess R u d H 0 ω =
      (R ^ N)⁻¹ * ∫ ω', H ω' ∂crrMeasure N (crrRiskNeutralProb R u d) := by
  have hdu : d < u := hdR.trans hRu
  obtain ⟨hq0, hq1⟩ := (crrRiskNeutralProb_mem_Ioo_iff hdu).mpr ⟨hdR, hRu⟩
  let _ : IsProbabilityMeasure (crrMeasure N (crrRiskNeutralProb R u d)) :=
    isProbabilityMeasure_crrMeasure N hq0.le hq1.le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hω : ∀ ω' : Fin 0 → Bool, ω' = ω := fun ω' ↦ funext fun j ↦ j.elim0
    have hconst : H = fun _ ↦ H ω := funext fun ω' ↦ congrArg H (hω ω')
    rw [crrValueProcess_self, pow_zero, inv_one, one_mul, hconst, integral_const, probReal_univ,
      one_smul]
  · have hcond := crrValueProcess_eq_condExp hN hd hdR hRu H (Nat.zero_le N) ω
    rw [pow_zero, div_one] at hcond
    have hbot : StronglyMeasurable[⊥]
        ((crrMeasure N (crrRiskNeutralProb R u d))[fun ω' ↦ H ω' / R ^ N |
          crrFiltration N 0]) := by
      rw [← crrFiltration_zero N]
      exact stronglyMeasurable_condExp
    have hconst_ce : ∀ ω' : Fin N → Bool,
        (crrMeasure N (crrRiskNeutralProb R u d))[fun x ↦ H x / R ^ N | crrFiltration N 0] ω' =
        (crrMeasure N (crrRiskNeutralProb R u d))[fun x ↦ H x / R ^ N | crrFiltration N 0] ω := by
      intro ω'
      rw [← crrFiltration_zero N] at hbot
      exact stronglyMeasurable_crrFiltration_iff.mp hbot ω' ω fun _ hj ↦
        absurd hj (Nat.not_lt_zero _)
    have hint_ce : ∫ ω', (crrMeasure N (crrRiskNeutralProb R u d))[fun x ↦ H x / R ^ N |
        crrFiltration N 0] ω' ∂crrMeasure N (crrRiskNeutralProb R u d) =
        ∫ ω', H ω' / R ^ N ∂crrMeasure N (crrRiskNeutralProb R u d) :=
      integral_condExp ((crrFiltration N).le 0)
    have hint_lhs : ∫ ω', (crrMeasure N (crrRiskNeutralProb R u d))[fun x ↦ H x / R ^ N |
        crrFiltration N 0] ω' ∂crrMeasure N (crrRiskNeutralProb R u d) =
        (crrMeasure N (crrRiskNeutralProb R u d))[fun x ↦ H x / R ^ N |
          crrFiltration N 0] ω := by
      simp_rw [hconst_ce, integral_const, probReal_univ, one_smul]
    have hint_rhs : ∫ ω', H ω' / R ^ N ∂crrMeasure N (crrRiskNeutralProb R u d) =
        (R ^ N)⁻¹ * ∫ ω', H ω' ∂crrMeasure N (crrRiskNeutralProb R u d) := by
      simp_rw [div_eq_inv_mul, integral_const_mul]
    exact hcond.trans (hint_lhs.symm.trans (hint_ce.trans hint_rhs))

end CompletenessAndHedging

end ProbabilityTheory
