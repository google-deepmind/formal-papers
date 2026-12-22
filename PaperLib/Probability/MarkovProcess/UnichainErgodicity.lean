/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import TauCeti.Probability.MarkovChain.FiniteEntrance

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Continuous-Time Unichain Ergodicity and Kernel Hitting-Time Tail Bounds

This module develops continuous-time Markov chain (CTMC) unichain ergodicity via Poisson
uniformization together with geometric tail bounds and polynomial moment integrability for
finite-state Markov kernel hitting times into reachable closed sets:

1. **Aperiodicity from diagonal positivity and strict uniformization**: any entrywise nonnegative
   matrix with strictly positive diagonal entries has strictly positive diagonal powers and is
   aperiodic (`Matrix.pow_apply_self_pos_of_nonneg`, `Matrix.isAperiodic_of_nonneg_of_diag_pos`).
   Consequently, for any finite-state Markov generator `Q` and uniformization rate `Λ` strictly
   dominating all departure rates, `uniformizedChain Q Λ` is aperiodic
   (`Matrix.IsMarkovGenerator.isAperiodic_uniformizedChain`).
2. **Unichain equivalence and continuous-time convergence to equilibrium**: for `0 < Λ` dominating
   all departure rates of a Markov generator `Q`, `uniformizedChain Q Λ` is unichain if and only
   if `Q` admits a unique stationary probability distribution `π`
   (`Matrix.IsMarkovGenerator.isUnichain_uniformizedChain_iff`,
   `Matrix.IsMarkovGenerator.isUnichain_uniformizedChain_iff_of_le`). In this regime, the CTMC
   semigroup `NormedSpace.exp (t • Q)` converges to `π` as `t → ∞` in worst-case total variation
   (`Matrix.IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_isUnichain`,
   `Matrix.IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_unique_stationary`), pointwise initial
   distribution total variation
   (`Matrix.IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_isUnichain`,
   `Matrix.IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_unique_stationary`), and
   entrywise state probabilities
   (`Matrix.IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_isUnichain`,
   `Matrix.IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_unique_stationary`), without requiring
   irreducibility of `Q`.
3. **Kernel hitting-time geometric tail decay and moment integrability**: on a finite measurable
   space, if a Markov kernel `κ` leaves a measurable set `A` invariant (`∀ x ∈ A, κ x Aᶜ = 0`)
   and reaches `A` with positive probability from every state (`∀ x, ∃ n, 0 < (κ ^ n) x A`),
   there exist `M > 0` and `p₀ ∈ (0, 1]` such that `(κ ^ M) x A ≥ ENNReal.ofReal p₀` for all `x`
   (`ProbabilityTheory.Kernel.exists_uniform_step_pos_of_isClosed`). Iterating the Markov property
   at multiples of `M` yields geometric tail decay
   `markovChainLaw (Measure.dirac x) κ {w | (k * M : ℕ∞) < Function.hittingAfter w A 0} ≤`
   `ENNReal.ofReal ((1 - p₀) ^ k)`
   (`ProbabilityTheory.Kernel.markovChainLaw_hittingAfter_gt_mul_le`), establishing integrability
   of all polynomial moments `(ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r` and dominated
   path functions under any finite initial measure
   (`ProbabilityTheory.Kernel.integrable_pow_hittingAfter_of_finite`,
   `ProbabilityTheory.Kernel.integrable_of_le_pow_hittingAfter`,
   `ProbabilityTheory.Kernel.integrable_of_le_add_pow_hittingAfter`,
   `ProbabilityTheory.Kernel.integrable_rpow_hittingAfter_of_finite`,
   `ProbabilityTheory.Kernel.integrable_of_le_rpow_hittingAfter`).
4. **Concrete `[Nontrivial]` witnesses**: a 3-state absorbing unichain generator
   `Matrix.absorbingUnichainGenFinThree` that is not irreducible (illustrating both CTMC unichain
   convergence and finite-state hitting-time moment integrability), contrasted with the zero
   generator on `Fin 2`.

## Main declarations

* `Matrix.pow_apply_self_pos_of_nonneg`, `Matrix.isAperiodic_of_nonneg_of_diag_pos`,
  `Matrix.IsMarkovGenerator.isAperiodic_uniformizedChain`.
* `Matrix.IsMarkovGenerator.isUnichain_uniformizedChain_iff_of_le`,
  `Matrix.IsMarkovGenerator.isUnichain_uniformizedChain_iff`,
  `Matrix.IsUnichain.tendsto_maxTvDist_of_isAperiodic`,
  `Matrix.IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_unique_stationary`,
  `Matrix.IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_isUnichain`,
  `Matrix.IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_unique_stationary`,
  `Matrix.IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_isUnichain`,
  `Matrix.IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_unique_stationary`,
  `Matrix.IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_isUnichain`,
  `Matrix.IsMarkovGenerator.exists_tvDistVec_vecMul_exp_le_of_isUnichain`,
  `Matrix.IsMarkovGenerator.ctmcMaxTvDist_ctmcMixingTime_le_of_isUnichain`.
* `ProbabilityTheory.Kernel.pow_apply_monotone_of_isClosed`,
  `ProbabilityTheory.Kernel.exists_uniform_step_pos_of_isClosed`,
  `ProbabilityTheory.Kernel.markovChainLaw_hittingAfter_gt_mul_le`,
  `ProbabilityTheory.Kernel.integrable_pow_hittingAfter_of_finite`,
  `ProbabilityTheory.Kernel.integrable_of_le_pow_hittingAfter`,
  `ProbabilityTheory.Kernel.integrable_of_le_add_pow_hittingAfter`,
  `ProbabilityTheory.Kernel.integrable_rpow_hittingAfter_of_finite`,
  `ProbabilityTheory.Kernel.integrable_of_le_rpow_hittingAfter`.
* `Matrix.absorbingUnichainGenFinThree`, `Matrix.isMarkovGenerator_absorbingUnichainGenFinThree`,
  `Matrix.isUnichain_uniformizedChain_absorbingUnichainGenFinThree`,
  `Matrix.not_isIrreducible_uniformizedChain_absorbingUnichainGenFinThree`,
  `Matrix.tendsto_vecMul_exp_smul_absorbingUnichainGenFinThree`,
  `ProbabilityTheory.Kernel.integrable_pow_hittingAfter_absorbingUnichainGenFinThree`,
  `Matrix.not_isUnichain_uniformizedChain_zero_fin_two`,
  `Matrix.exists_not_tendsto_vecMul_exp_smul_zero_fin_two`.

## References

* María Jesús Lopez-Herrero, Diana Taipe, *Disease Incidence in a Stochastic SVIRS Model with
  Waning Immunity*, arXiv:2410.14883 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Matrix

/-! ### 1. Aperiodicity from positive diagonal and strict uniformization -/

section Aperiodicity

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every natural-number power of an entrywise nonnegative real matrix with strictly positive
diagonal has strictly positive diagonal entries. -/
theorem pow_apply_self_pos_of_nonneg {A : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) (k : ℕ) (i : S) : 0 < (A ^ k) i i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 < (A ^ 1) i i := by simpa using hdiag i
    rw [pow_succ]
    exact pow_apply_add_pos_of_pos hnn ih h1

/-- An entrywise nonnegative real matrix with strictly positive diagonal entries is aperiodic. -/
theorem isAperiodic_of_nonneg_of_diag_pos {A : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) : A.IsAperiodic := by
  rw [isAperiodic_iff]
  exact fun i ↦ ⟨0, fun k _ ↦ pow_apply_self_pos_of_nonneg hnn hdiag k i⟩

/-- If `Q` is a Markov generator and `Λ` strictly dominates every departure rate
`departureRate Q i < Λ`, then `uniformizedChain Q Λ` is aperiodic. -/
theorem IsMarkovGenerator.isAperiodic_uniformizedChain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hbound : ∀ i, departureRate Q i < Λ) :
    (uniformizedChain Q Λ).IsAperiodic := by
  by_cases hE : IsEmpty S
  · rw [isAperiodic_iff]
    exact fun i ↦ IsEmpty.elim hE i
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hE
    have hΛ : 0 < Λ := (departureRate_nonneg hQ.isMetzler i₀).trans_lt (hbound i₀)
    have hstoch := isStochasticMatrix_uniformizedChain hQ hΛ fun i ↦ (hbound i).le
    refine isAperiodic_of_nonneg_of_diag_pos hstoch.nonneg fun i ↦ ?_
    rw [uniformizedChain_diag, hQ.diag_eq_neg_departureRate i]
    have hdiv : departureRate Q i / Λ < 1 := (div_lt_one hΛ).mpr (hbound i)
    linarith [show Λ⁻¹ * -departureRate Q i = -(departureRate Q i / Λ) by ring]

end Aperiodicity

/-! ### 2. Unichain characterization and continuous-time convergence to equilibrium -/

section UnichainErgodicity

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a Markov generator `Q` and `0 < Λ` dominating all departure rates (`departureRate Q i ≤ Λ`),
`uniformizedChain Q Λ` is unichain if and only if `Q` admits a unique stationary probability
distribution. -/
theorem IsMarkovGenerator.isUnichain_uniformizedChain_iff_of_le {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) :
    (uniformizedChain Q Λ).IsUnichain ↔ ∃! π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0 := by
  rw [isUnichain_iff_existsUnique_stationary (isStochasticMatrix_uniformizedChain hQ hΛ hbound)]
  exact existsUnique_congr fun π ↦ and_congr_right fun _ ↦
    isStationaryMeasure_uniformizedChain_iff Q hΛ.ne' π

/-- For a Markov generator `Q` and `0 < Λ` strictly dominating all departure rates,
`uniformizedChain Q Λ` is unichain if and only if `Q` admits a unique stationary probability
distribution. -/
theorem IsMarkovGenerator.isUnichain_uniformizedChain_iff {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i < Λ) :
    (uniformizedChain Q Λ).IsUnichain ↔ ∃! π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0 :=
  hQ.isUnichain_uniformizedChain_iff_of_le hΛ fun i ↦ (hbound i).le

/-- Worst-case discrete total-variation convergence for an aperiodic finite matrix unichain. -/
theorem IsUnichain.tendsto_maxTvDist_of_isAperiodic {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : P.IsAperiodic) : Tendsto (P.maxTvDist hP.stationary) atTop (𝓝 0) := by
  have : Nonempty S := hP.nonempty
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpick (i : S) : ∃ N : ℕ, ∀ t ≥ N, tvDistVec ((P ^ t) i) hP.stationary < ε := by
    have hrow : Tendsto (fun t : ℕ ↦ tvDistVec ((P ^ t) i) hP.stationary) atTop (𝓝 0) := by
      have heq (t : ℕ) : (P ^ t) i = Pi.single i (1 : ℝ) ᵥ* P ^ t := by
        ext j
        simp [vecMul, dotProduct, Pi.single_apply]
      simpa only [heq] using
        hP.tendsto_tvDistVec_vecMul_pow_of_isAperiodic hAp (isProbDist_pi_single i)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrow ε hε
    exact ⟨N, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (tvDistVec_nonneg _ _)] using hN t ht⟩
  choose N hN using hpick
  refine ⟨Finset.univ.sup N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxTvDist_nonneg P hP.stationary t),
    maxTvDist_eq_sup']
  exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
    hN i t ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans ht)

/-- Continuous-time worst-case total-variation convergence to equilibrium when a Markov generator
`Q` has a unique stationary probability distribution `π`. -/
theorem IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_unique_stationary {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (huniq : ∃! π' : S → ℝ, IsProbDist π' ∧ π' ᵥ* Q = 0)
    {π : S → ℝ} (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π) :
    Tendsto (Q.ctmcMaxTvDist π) atTop (𝓝 0) := by
  have : Nonempty S := hπ_prob.nonempty
  set Λ : ℝ := maxDepartureRate Q + 1
  have hΛ : 0 < Λ := by linarith [maxDepartureRate_nonneg hQ.isMetzler]
  have hbound_lt : ∀ i, departureRate Q i < Λ := fun i ↦ by
    linarith [departureRate_le_maxDepartureRate Q i]
  have hbound_le : ∀ i, departureRate Q i ≤ Λ := fun i ↦ (hbound_lt i).le
  have hUni : (uniformizedChain Q Λ).IsUnichain :=
    (hQ.isUnichain_uniformizedChain_iff hΛ hbound_lt).mpr huniq
  have hAp : (uniformizedChain Q Λ).IsAperiodic := hQ.isAperiodic_uniformizedChain hbound_lt
  have hπ_eq : π = hUni.stationary :=
    hUni.eq_stationary hπ_prob ((isStationaryMeasure_uniformizedChain_iff Q hΛ.ne' π).mpr hπ)
  have hdisc : Tendsto ((uniformizedChain Q Λ).maxTvDist π) atTop (𝓝 0) :=
    hπ_eq ▸ hUni.tendsto_maxTvDist_of_isAperiodic hAp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdisc (ε / 2) (half_pos hε)
  have hPN : (uniformizedChain Q Λ).maxTvDist π N < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (maxTvDist_nonneg (uniformizedChain Q Λ) π N)] using
      hN N le_rfl
  have hterm (n : ℕ) : Tendsto (fun t : ℝ ↦
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (Tendsto.const_mul_atTop hΛ tendsto_id)
    have hdiv := hpow.div_const (n.factorial : ℝ)
    rw [zero_div] at hdiv
    exact hdiv.congr fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring
  have hfin : Tendsto (fun t : ℝ ↦ ∑ n ∈ Finset.range N,
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N) fun n _ ↦ hterm n
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (half_pos hε)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htail : ∑ n ∈ Finset.range N, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) <
      ε / 2 := by
    have hnn : 0 ≤ ∑ n ∈ Finset.range N,
        Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg hΛ.le ht0) n) (Nat.cast_nonneg _))
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hT t ((le_max_left T 0).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ctmcMaxTvDist_nonneg Q π t)]
  exact (ctmcMaxTvDist_le_poisson_split hQ hΛ hbound_le hπ hπ_prob ht0 N).trans_lt (by linarith)

/-- Continuous-time worst-case total-variation convergence to equilibrium when a uniformized chain
`uniformizedChain Q Λ` is unichain. -/
theorem IsMarkovGenerator.tendsto_ctmcMaxTvDist_of_isUnichain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hUni : (uniformizedChain Q Λ).IsUnichain) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) : Tendsto (Q.ctmcMaxTvDist π) atTop (𝓝 0) :=
  hQ.tendsto_ctmcMaxTvDist_of_unique_stationary
    ((hQ.isUnichain_uniformizedChain_iff_of_le hΛ hbound).mp hUni) hπ hπ_prob

/-- Total-variation convergence `tvDistVec (μ ᵥ* exp (t • Q)) π → 0` for any initial probability
distribution `μ` when `Q` has a unique stationary probability distribution `π`. -/
theorem IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_unique_stationary {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (huniq : ∃! π' : S → ℝ, IsProbDist π' ∧ π' ᵥ* Q = 0)
    {π : S → ℝ} (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π)
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun t : ℝ ↦ tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
    (fun t ↦ tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hμ)
    (hQ.tendsto_ctmcMaxTvDist_of_unique_stationary huniq hπ hπ_prob)

/-- Total-variation convergence `tvDistVec (μ ᵥ* exp (t • Q)) π → 0` for any initial probability
distribution `μ` when `uniformizedChain Q Λ` is unichain. -/
theorem IsMarkovGenerator.tendsto_tvDistVec_vecMul_exp_smul_of_isUnichain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hUni : (uniformizedChain Q Λ).IsUnichain) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun t : ℝ ↦ tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
    (fun t ↦ tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hμ)
    (hQ.tendsto_ctmcMaxTvDist_of_isUnichain hΛ hbound hUni hπ hπ_prob)

omit [DecidableEq S] in
private lemma abs_apply_sub_le_two_mul_tvDistVec (ν π : S → ℝ) (x : S) :
    |ν x - π x| ≤ 2 * tvDistVec ν π := by
  rw [tvDistVec_apply, show 2 * ((1 / 2 : ℝ) * ∑ y : S, |ν y - π y|) = ∑ y : S, |ν y - π y| by ring]
  exact Finset.single_le_sum (f := fun y : S ↦ |ν y - π y|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)

/-- Entrywise convergence `(μ ᵥ* exp (t • Q)) x → π x` for any initial probability distribution `μ`
and state `x : S` when `Q` has a unique stationary probability distribution `π`. -/
theorem IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_unique_stationary {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (huniq : ∃! π' : S → ℝ, IsProbDist π' ∧ π' ᵥ* Q = 0)
    {π : S → ℝ} (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π)
    {μ : S → ℝ} (hμ : IsProbDist μ) (x : S) :
    Tendsto (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • Q)) x) atTop (𝓝 (π x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ ↦ 2 * tvDistVec (μ ᵥ* NormedSpace.exp (t • Q)) π) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (hQ.tendsto_tvDistVec_vecMul_exp_smul_of_unique_stationary huniq hπ hπ_prob hμ)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ by rw [Real.norm_eq_abs]; exact abs_apply_sub_le_two_mul_tvDistVec _ π x) hlim

/-- Entrywise convergence `(μ ᵥ* exp (t • Q)) x → π x` for any initial probability distribution `μ`
and state `x : S` when `uniformizedChain Q Λ` is unichain. -/
theorem IsMarkovGenerator.tendsto_vecMul_exp_smul_apply_of_isUnichain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hUni : (uniformizedChain Q Λ).IsUnichain) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) {μ : S → ℝ} (hμ : IsProbDist μ) (x : S) :
    Tendsto (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • Q)) x) atTop (𝓝 (π x)) :=
  hQ.tendsto_vecMul_exp_smul_apply_of_unique_stationary
    ((hQ.isUnichain_uniformizedChain_iff_of_le hΛ hbound).mp hUni) hπ hπ_prob hμ x

/-- Existence of a finite uniform mixing time for a unichain uniformized CTMC (`0 < ε`). -/
theorem IsMarkovGenerator.exists_tvDistVec_vecMul_exp_le_of_isUnichain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hUni : (uniformizedChain Q Λ).IsUnichain) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
      tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) π ≤ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp
    (hQ.tendsto_ctmcMaxTvDist_of_isUnichain hΛ hbound hUni hπ hπ_prob)) ε hε
  refine ⟨max T 0, le_max_right T 0, fun ν hν ↦ ?_⟩
  have hd : Q.ctmcMaxTvDist π (max T 0) ≤ ε := by
    simpa [Real.dist_eq, abs_of_nonneg (ctmcMaxTvDist_nonneg Q π (max T 0))] using
      (hT (max T 0) (le_max_left T 0)).le
  exact (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π (max T 0) hν).trans hd

/-- Unconditional attainment of `ctmcMaxTvDist` at `ctmcMixingTime` for a unichain uniformized
CTMC (`0 < ε`). -/
theorem IsMarkovGenerator.ctmcMaxTvDist_ctmcMixingTime_le_of_isUnichain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ)
    (hUni : (uniformizedChain Q Λ).IsUnichain) {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    Q.ctmcMaxTvDist π (Q.ctmcMixingTime π ε) ≤ ε := by
  obtain ⟨t, ht, hforall⟩ :=
    hQ.exists_tvDistVec_vecMul_exp_le_of_isUnichain hΛ hbound hUni hπ hπ_prob hε
  exact ctmcMaxTvDist_ctmcMixingTime_le ⟨t, ht, ctmcMaxTvDist_le_of_forall hε.le hforall⟩

end UnichainErgodicity

end Matrix

/-! ### 3. Finite-state kernel hitting-time geometric tail decay and moment integrability -/

namespace ProbabilityTheory.Kernel

section HittingTimeTailAndMoments

/-- Monotonicity of `n ↦ (κ ^ n) x A` when `A` is closed under `κ`. -/
theorem pow_apply_monotone_of_isClosed {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    (hclosed : ∀ x ∈ A, κ x Aᶜ = 0) (x : S) :
    Monotone (fun n : ℕ ↦ (κ ^ n) x A) := by
  intro m M hle
  have hcl : κ.IsClosedSet A := (isClosedSet_def κ A).mpr hclosed
  calc (κ ^ m) x A
      = ∫⁻ _ in A, 1 ∂(κ ^ m) x := by simp
    _ = ∫⁻ y in A, (κ ^ (M - m)) y A ∂(κ ^ m) x :=
        setLIntegral_congr_fun hA fun y hy ↦
          ((prob_compl_eq_zero_iff hA).mp (pow_apply_compl_eq_zero κ hA hcl (M - m) hy)).symm
    _ ≤ ∫⁻ y, (κ ^ (M - m)) y A ∂(κ ^ m) x := setLIntegral_le_lintegral _ _
    _ = (κ ^ M) x A := by
        rw [← pow_add_apply_eq_lintegral _ _ _ _ hA, Nat.add_sub_cancel' hle]

/-- Uniform multi-step hitting lower bound: on a finite measurable space, if `A` is measurable,
closed under `κ`, and reachable from every state, there exist `M > 0` and `p₀ ∈ (0, 1]` such that
`ENNReal.ofReal p₀ ≤ (κ ^ M) x A` for every `x : S`. -/
theorem exists_uniform_step_pos_of_isClosed {S : Type*} [MeasurableSpace S] [Finite S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    (hclosed : ∀ x ∈ A, κ x Aᶜ = 0) (hreach : ∀ x, ∃ n, 0 < (κ ^ n) x A) :
    ∃ M : ℕ, 0 < M ∧ ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧
      ∀ x : S, ENNReal.ofReal p₀ ≤ (κ ^ M) x A := by
  by_cases hE : IsEmpty S
  · exact ⟨1, Nat.one_pos, 1, zero_lt_one, le_rfl, fun x ↦ IsEmpty.elim hE x⟩
  · have : Fintype S := Fintype.ofFinite S
    have hne : (Finset.univ : Finset S).Nonempty :=
      Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hE)
    choose n hn using hreach
    set M : ℕ := Finset.univ.sup n + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have hpos (x : S) : 0 < (κ ^ M) x A :=
      (hn x).trans_le (pow_apply_monotone_of_isClosed κ hA hclosed x
        ((Finset.le_sup (f := n) (Finset.mem_univ x)).trans (Nat.le_succ _)))
    set p₀_enn : ℝ≥0∞ := Finset.univ.inf' hne (fun x ↦ (κ ^ M) x A)
    have hp₀_enn_pos : 0 < p₀_enn := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hpos x
    have hp₀_enn_le : p₀_enn ≤ 1 := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact (Finset.inf'_le (fun x ↦ (κ ^ M) x A) hx₀).trans prob_le_one
    have hp₀_enn_ne_top : p₀_enn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp₀_enn_le
    refine ⟨M, hM_pos, p₀_enn.toReal, ENNReal.toReal_pos hp₀_enn_pos.ne' hp₀_enn_ne_top,
      (ENNReal.toReal_mono ENNReal.one_ne_top hp₀_enn_le).trans_eq ENNReal.toReal_one, fun x ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hp₀_enn_ne_top]
    exact Finset.inf'_le (fun y ↦ (κ ^ M) y A) (Finset.mem_univ x)

/-- Geometric tail bound for the first hitting time of `A`: if every state enters `A` within `M`
steps with probability at least `p₀ ∈ [0, 1]`, then for all `x : S` and `k : ℕ`,
`markovChainLaw (Measure.dirac x) κ {w | (k * M : ℕ∞) < Function.hittingAfter w A 0} ≤`
`ENNReal.ofReal ((1 - p₀) ^ k)`. -/
theorem markovChainLaw_hittingAfter_gt_mul_le {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    {M : ℕ} {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1)
    (hstep : ∀ y : S, ENNReal.ofReal p₀ ≤ (κ ^ M) y A) (x : S) (k : ℕ) :
    markovChainLaw (Measure.dirac x) κ
      {w : ℕ → S | (k * M : ℕ∞) < Function.hittingAfter w A 0} ≤
      ENNReal.ofReal ((1 - p₀) ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul, CharP.cast_eq_zero, pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ k ih =>
    set n : ℕ := k * M
    let τ : (ℕ → S) → ℕ∞ := fun w ↦ Function.hittingAfter w A 0
    have hτ_stop : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter hA
    set B₁ : Set (ℕ → S) := {w | (n : ℕ∞) < τ w}
    set B₂ : Set (ℕ → S) := {z | (M : ℕ∞) < τ z}
    have hsub : {w : ℕ → S | ((k + 1) * M : ℕ∞) < τ w} ⊆ B₁ ∩ (shift S)^[n] ⁻¹' B₂ := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      have h1 : (n : ℕ∞) < τ w :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Nat.mul_le_mul_right M (Nat.le_succ k))) hw
      have h2 : (M : ℕ∞) < τ ((shift S)^[n] w) := by
        by_contra hle
        rw [not_lt] at hle
        obtain ⟨j, hj, hjA⟩ := Function.hittingAfter_le_iff.mp hle
        have hjA' : w (j + n) ∈ A := by simpa [shift_iterate_apply] using hjA
        have hjm : j + n ≤ (k + 1) * M := by
          have hjM : j ≤ M := hj.2
          have hnM : n + M = (k + 1) * M := by simp [n, Nat.add_mul]
          omega
        have hle' : τ w ≤ (((k + 1) * M : ℕ) : ℕ∞) :=
          (Function.hittingAfter_le_of_mem (Nat.zero_le (j + n)) hjA').trans (Nat.cast_le.mpr hjm)
        exact (not_le.mpr hw) hle'
      exact ⟨h1, h2⟩
    have hB₁_pi : MeasurableSet[Filtration.piLE n] B₁ := hτ_stop.measurableSet_gt n
    have hB₂_meas : MeasurableSet B₂ := Filtration.piLE.le M _ (hτ_stop.measurableSet_gt M)
    rw [Filtration.piLE_eq_comap_prefix] at hB₁_pi
    obtain ⟨C, hC, hB₁_eq⟩ := hB₁_pi
    have hshift : ((markovChainLaw (Measure.dirac x) κ).restrict B₁).map (shift S)^[n] =
        markovChainLaw (((markovChainLaw (Measure.dirac x) κ).restrict B₁).map fun w ↦ w n) κ := by
      rw [← hB₁_eq]
      exact Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ n hC
    have hdirac_B₂ (y : S) : markovChainLaw (Measure.dirac y) κ B₂ ≤ ENNReal.ofReal (1 - p₀) := by
      have hB₂_sub : B₂ ⊆ (fun z : ℕ → S ↦ z M) ⁻¹' Aᶜ := by
        intro z hz
        simp only [B₂, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff] at hz ⊢
        intro hzA
        exact (not_le.mpr hz) (Function.hittingAfter_le_of_mem (Nat.zero_le M) hzA)
      calc markovChainLaw (Measure.dirac y) κ B₂
          ≤ markovChainLaw (Measure.dirac y) κ ((fun z : ℕ → S ↦ z M) ⁻¹' Aᶜ) :=
            measure_mono hB₂_sub
        _ = (κ ^ M) y Aᶜ := by
            rw [← Measure.map_apply (measurable_pi_apply M) hA.compl,
              Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ M).measurable]
        _ = 1 - (κ ^ M) y A := by
            rw [measure_compl hA (measure_ne_top _ _), measure_univ]
        _ ≤ 1 - ENNReal.ofReal p₀ := tsub_le_tsub_left (hstep y) 1
        _ = ENNReal.ofReal (1 - p₀) := by rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp₀]
    let μ₁ : Measure S := ((markovChainLaw (Measure.dirac x) κ).restrict B₁).map fun w ↦ w n
    have hμ₁_univ : μ₁ Set.univ ≤ ENNReal.ofReal ((1 - p₀) ^ k) := by
      rw [Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ]
      exact ih
    calc markovChainLaw (Measure.dirac x) κ {w : ℕ → S | ((k + 1) * M : ℕ∞) < τ w}
        ≤ markovChainLaw (Measure.dirac x) κ (B₁ ∩ (shift S)^[n] ⁻¹' B₂) := measure_mono hsub
      _ = ((markovChainLaw (Measure.dirac x) κ).restrict B₁) ((shift S)^[n] ⁻¹' B₂) := by
          rw [Set.inter_comm,
            Measure.restrict_apply (hB₂_meas.preimage (measurable_shift_iterate n))]
      _ = (((markovChainLaw (Measure.dirac x) κ).restrict B₁).map (shift S)^[n]) B₂ :=
          (Measure.map_apply (measurable_shift_iterate n) hB₂_meas).symm
      _ = (κ.markovChainKernel ∘ₘ μ₁) B₂ := by rw [hshift, Measure.markovChainLaw_eq_comp]
      _ = ∫⁻ y, κ.markovChainKernel y B₂ ∂μ₁ :=
          Measure.bind_apply hB₂_meas (Kernel.aemeasurable _)
      _ ≤ ∫⁻ _, ENNReal.ofReal (1 - p₀) ∂μ₁ :=
          lintegral_mono fun y ↦ by simpa [Kernel.markovChainKernel_apply] using hdirac_B₂ y
      _ = ENNReal.ofReal (1 - p₀) * μ₁ Set.univ := MeasureTheory.lintegral_const _
      _ ≤ ENNReal.ofReal (1 - p₀) * ENNReal.ofReal ((1 - p₀) ^ k) :=
          mul_le_mul_right hμ₁_univ _
      _ = ENNReal.ofReal ((1 - p₀) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp₁), pow_succ']

private lemma summable_nat_add_one_pow_mul_geometric (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ r * q ^ k) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · rw [← summable_nat_add_iff 1]
    simp
  · have h0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ r * q ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one r (by rw [Real.norm_of_nonneg hq0]; exact hq1)
    have h1 := ((summable_nat_add_iff 1).mpr h0).mul_right q⁻¹
    refine h1.congr fun k ↦ ?_
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one]

private lemma measurable_hittingAfter_coord {S : Type*} [MeasurableSpace S]
    {A : Set S} (hA : MeasurableSet A) :
    Measurable (fun w : ℕ → S ↦ Function.hittingAfter w A 0) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter hA).measurable'

private lemma measurable_toNat_hittingAfter {S : Type*} [MeasurableSpace S]
    {A : Set S} (hA : MeasurableSet A) :
    Measurable (fun w : ℕ → S ↦ ENat.toNat (Function.hittingAfter w A 0)) :=
  (measurable_of_countable (f := WithTop.untopD (0 : ℕ))).comp
    (measurable_hittingAfter_coord hA)

private lemma lintegral_pow_hittingAfter_dirac_le {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    {M : ℕ} (hM : 0 < M) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (hstep : ∀ y : S, ENNReal.ofReal p₀ ≤ (κ ^ M) y A) (r : ℕ) (y : S) :
    ∫⁻ w, ENNReal.ofReal ((ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r)
      ∂markovChainLaw (Measure.dirac y) κ ≤
      1 + ∑' k : ℕ, ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r * (1 - p₀) ^ k) := by
  set μ := markovChainLaw (Measure.dirac y) κ
  let T : (ℕ → S) → ℕ := fun w ↦ ENat.toNat (Function.hittingAfter w A 0)
  have hT_meas : Measurable T := measurable_toNat_hittingAfter hA
  let g : (ℕ → S) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((T w : ℝ) ^ r)
  set E₀ : Set (ℕ → S) := {w | T w = 0}
  set E : ℕ → Set (ℕ → S) := fun k ↦ {w | k * M < T w ∧ T w ≤ (k + 1) * M}
  have huniv : Set.univ ⊆ E₀ ∪ ⋃ k : ℕ, E k := by
    intro w _
    by_cases h0 : T w = 0
    · exact Or.inl h0
    · have hpos : 0 < T w := Nat.pos_of_ne_zero h0
      refine Or.inr (Set.mem_iUnion.mpr ⟨(T w - 1) / M, ?_, ?_⟩)
      · exact lt_of_le_of_lt (Nat.div_mul_le_self (T w - 1) M) (Nat.sub_lt hpos Nat.one_pos)
      · have hlt : T w - 1 < ((T w - 1) / M + 1) * M := by
          simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (T w - 1) hM
        omega
  have hE₀ : ∫⁻ w in E₀, g w ∂μ ≤ 1 := by
    have hE₀_meas : MeasurableSet E₀ := (measurableSet_singleton 0).preimage hT_meas
    have hle : ∫⁻ w in E₀, g w ∂μ ≤ ∫⁻ _ in E₀, 1 ∂μ := by
      refine setLIntegral_mono_ae' hE₀_meas (ae_of_all _ fun w hw ↦ ?_)
      simp only [g, E₀, Set.mem_ofPred_eq] at hw ⊢
      rw [hw, Nat.cast_zero, ENNReal.ofReal_le_one]
      cases r with
      | zero => simp
      | succ r => simp
    exact hle.trans (by simpa using prob_le_one (μ := μ) (s := E₀))
  have hEk (k : ℕ) : ∫⁻ w in E k, g w ∂μ ≤
      ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r * (1 - p₀) ^ k) := by
    have hE_meas : MeasurableSet (E k) :=
      (measurableSet_lt measurable_const hT_meas).inter (measurableSet_le hT_meas measurable_const)
    have hle1 : ∫⁻ w in E k, g w ∂μ ≤
        ∫⁻ _ in E k, ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r) ∂μ := by
      refine setLIntegral_mono_ae' hE_meas (ae_of_all _ fun w hw ↦ ?_)
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ r)
      exact Nat.cast_le.mpr hw.2
    have hE_sub : E k ⊆ {w : ℕ → S | (k * M : ℕ∞) < Function.hittingAfter w A 0} := by
      intro w hw
      have hlt : k * M < WithTop.untopD 0 (Function.hittingAfter w A 0) := hw.1
      change ((k * M : ℕ) : WithTop ℕ) < Function.hittingAfter w A 0
      rcases eq_or_ne (Function.hittingAfter w A 0) ⊤ with htop | hne
      · rw [htop]
        exact WithTop.coe_lt_top _
      · lift Function.hittingAfter w A 0 to ℕ using hne with m
        have hlt' : k * M < m := hlt
        exact WithTop.coe_lt_coe.mpr hlt'
    have hle2 : μ (E k) ≤ ENNReal.ofReal ((1 - p₀) ^ k) :=
      (measure_mono hE_sub).trans
        (markovChainLaw_hittingAfter_gt_mul_le κ hA hp₀.le hp₁ hstep y k)
    calc ∫⁻ w in E k, g w ∂μ
        ≤ ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r) * μ (E k) := by
          simpa [MeasureTheory.setLIntegral_const] using hle1
      _ ≤ ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r) * ENNReal.ofReal ((1 - p₀) ^ k) :=
          mul_le_mul_right hle2 _
      _ = ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r * (1 - p₀) ^ k) :=
          (ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) r)).symm
  calc ∫⁻ w, g w ∂μ
      = ∫⁻ w in Set.univ, g w ∂μ := (setLIntegral_univ g).symm
    _ ≤ ∫⁻ w in E₀ ∪ ⋃ k : ℕ, E k, g w ∂μ := lintegral_mono_set huniv
    _ ≤ (∫⁻ w in E₀, g w ∂μ) + ∫⁻ w in ⋃ k : ℕ, E k, g w ∂μ := lintegral_union_le g E₀ _
    _ ≤ 1 + ∑' k : ℕ, ∫⁻ w in E k, g w ∂μ := add_le_add hE₀ (lintegral_iUnion_le E g)
    _ ≤ 1 + ∑' k : ℕ, ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r * (1 - p₀) ^ k) :=
        add_le_add le_rfl (tsum_le_tsum hEk)

/-- Polynomial moment integrability for the hitting time of a reachable closed set: under any
finite initial measure `ν`, `w ↦ (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r` is
`markovChainLaw ν κ`-integrable for every `r : ℕ`. -/
theorem integrable_pow_hittingAfter_of_finite {S : Type*} [MeasurableSpace S] [Finite S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    (hclosed : ∀ x ∈ A, κ x Aᶜ = 0) (hreach : ∀ x, ∃ n, 0 < (κ ^ n) x A)
    (ν : Measure S) [IsFiniteMeasure ν] (r : ℕ) :
    Integrable (fun w : ℕ → S ↦ (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r)
      (markovChainLaw ν κ) := by
  obtain ⟨M, hM, p₀, hp₀, hp₁, hstep⟩ := exists_uniform_step_pos_of_isClosed κ hA hclosed hreach
  have hT_meas : Measurable
      (fun w : ℕ → S ↦ (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r) :=
    (measurable_from_top.comp (measurable_toNat_hittingAfter hA)).pow_const r
  refine ⟨hT_meas.aestronglyMeasurable, ?_⟩
  have hsum : Summable (fun k : ℕ ↦ (((k + 1) * M : ℕ) : ℝ) ^ r * (1 - p₀) ^ k) := by
    have hbase := (summable_nat_add_one_pow_mul_geometric r (sub_nonneg.mpr hp₁)
      (sub_lt_self 1 hp₀)).mul_left ((M : ℝ) ^ r)
    refine hbase.congr fun k ↦ ?_
    rw [Nat.cast_mul, mul_pow]
    ring
  set C : ℝ≥0∞ := 1 + ∑' k : ℕ, ENNReal.ofReal ((((k + 1) * M : ℕ) : ℝ) ^ r * (1 - p₀) ^ k)
  have hC_lt : C < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hsum.tsum_ofReal_lt_top⟩
  let g : (ℕ → S) → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal ((ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hT_meas
  have h_enorm : (fun w : ℕ → S ↦
      ‖(ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r‖ₑ) = g := by
    funext w
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) r)]
  rw [HasFiniteIntegral, h_enorm, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hg_meas.aemeasurable]
  have hle : (∫⁻ y, ∫⁻ w, g w ∂κ.markovChainKernel y ∂ν) ≤ ∫⁻ _, C ∂ν := by
    refine lintegral_mono fun y ↦ ?_
    rw [Kernel.markovChainKernel_apply]
    exact lintegral_pow_hittingAfter_dirac_le κ hA hM hp₀ hp₁ hstep r y
  refine hle.trans_lt ?_
  rw [MeasureTheory.lintegral_const]
  exact ENNReal.mul_lt_top hC_lt (measure_lt_top ν Set.univ)

/-- Dominated integrability by a power of the hitting time of a reachable closed set. -/
theorem integrable_of_le_pow_hittingAfter {S E : Type*} [MeasurableSpace S] [Finite S]
    [NormedAddCommGroup E] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hA : MeasurableSet A) (hclosed : ∀ x ∈ A, κ x Aᶜ = 0)
    (hreach : ∀ x, ∃ n, 0 < (κ ^ n) x A) (ν : Measure S) [IsFiniteMeasure ν]
    {f : (ℕ → S) → E} (hf : AEStronglyMeasurable f (markovChainLaw ν κ))
    {C : ℝ} {r : ℕ}
    (hbound : ∀ᵐ w ∂markovChainLaw ν κ,
      ‖f w‖ ≤ C * (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r) :
    Integrable f (markovChainLaw ν κ) :=
  ((integrable_pow_hittingAfter_of_finite κ hA hclosed hreach ν r).const_mul C).mono' hf hbound

/-- Affine-dominated integrability `‖f w‖ ≤ C₁ + C₂ * T(w) ^ r` for the hitting time of a
reachable closed set. -/
theorem integrable_of_le_add_pow_hittingAfter {S E : Type*} [MeasurableSpace S] [Finite S]
    [NormedAddCommGroup E] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hA : MeasurableSet A) (hclosed : ∀ x ∈ A, κ x Aᶜ = 0)
    (hreach : ∀ x, ∃ n, 0 < (κ ^ n) x A) (ν : Measure S) [IsFiniteMeasure ν]
    {f : (ℕ → S) → E} (hf : AEStronglyMeasurable f (markovChainLaw ν κ))
    {C₁ C₂ : ℝ} {r : ℕ}
    (hbound : ∀ᵐ w ∂markovChainLaw ν κ,
      ‖f w‖ ≤ C₁ + C₂ * (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r) :
    Integrable f (markovChainLaw ν κ) :=
  ((integrable_const C₁).add
    ((integrable_pow_hittingAfter_of_finite κ hA hclosed hreach ν r).const_mul C₂)).mono' hf hbound

/-- Real-exponent moment integrability for the hitting time of a reachable closed set. -/
theorem integrable_rpow_hittingAfter_of_finite {S : Type*} [MeasurableSpace S] [Finite S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    (hclosed : ∀ x ∈ A, κ x Aᶜ = 0) (hreach : ∀ x, ∃ n, 0 < (κ ^ n) x A)
    (ν : Measure S) [IsFiniteMeasure ν] (r : ℝ) :
    Integrable (fun w : ℕ → S ↦ (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r)
      (markovChainLaw ν κ) := by
  have hm : AEStronglyMeasurable
      (fun w : ℕ → S ↦ (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r)
      (markovChainLaw ν κ) :=
    ((measurable_of_countable (f := fun n : ℕ ↦ (n : ℝ) ^ r)).comp
      (measurable_toNat_hittingAfter hA)).aestronglyMeasurable
  refine integrable_of_le_add_pow_hittingAfter κ hA hclosed hreach ν hm
    (C₁ := 1) (C₂ := 1) (r := Nat.ceil r) (ae_of_all _ fun w ↦ ?_)
  set n : ℕ := ENat.toNat (Function.hittingAfter w A 0)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r), one_mul]
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, Nat.cast_zero]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [Real.zero_rpow hr0]
      exact le_add_of_le_of_nonneg zero_le_one (pow_nonneg le_rfl _)
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
    have hr_le : (n : ℝ) ^ r ≤ (n : ℝ) ^ Nat.ceil r := by
      rw [← Real.rpow_natCast (n : ℝ) (Nat.ceil r)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil r)
    linarith

/-- Real-exponent dominated integrability for the hitting time of a reachable closed set. -/
theorem integrable_of_le_rpow_hittingAfter {S E : Type*} [MeasurableSpace S] [Finite S]
    [NormedAddCommGroup E] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hA : MeasurableSet A) (hclosed : ∀ x ∈ A, κ x Aᶜ = 0)
    (hreach : ∀ x, ∃ n, 0 < (κ ^ n) x A) (ν : Measure S) [IsFiniteMeasure ν]
    {f : (ℕ → S) → E} (hf : AEStronglyMeasurable f (markovChainLaw ν κ))
    {C : ℝ} {r : ℝ}
    (hbound : ∀ᵐ w ∂markovChainLaw ν κ,
      ‖f w‖ ≤ C * (ENat.toNat (Function.hittingAfter w A 0) : ℝ) ^ r) :
    Integrable f (markovChainLaw ν κ) :=
  ((integrable_rpow_hittingAfter_of_finite κ hA hclosed hreach ν r).const_mul C).mono' hf hbound

end HittingTimeTailAndMoments

end ProbabilityTheory.Kernel

/-! ### 4. Concrete `[Nontrivial]` positive and negative witnesses -/

namespace Matrix

/-- Three-state absorbing unichain Markov generator on `Fin 3`: states `0` and `1` are transient
with off-diagonal rates `1` to each other and to state `2`, while state `2` is absorbing. -/
noncomputable def absorbingUnichainGenFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 2 then 0 else if i = j then -2 else 1

/-- Definitional equality for `Matrix.absorbingUnichainGenFinThree`. -/
theorem absorbingUnichainGenFinThree_def :
    absorbingUnichainGenFinThree =
      Matrix.of fun i j : Fin 3 ↦ if i = 2 then 0 else if i = j then -2 else 1 :=
  rfl

/-- Entrywise evaluation of `Matrix.absorbingUnichainGenFinThree`. -/
@[simp, grind =]
theorem absorbingUnichainGenFinThree_apply (i j : Fin 3) :
    absorbingUnichainGenFinThree i j = if i = 2 then 0 else if i = j then -2 else 1 :=
  rfl

/-- `Matrix.absorbingUnichainGenFinThree` is a valid Markov generator on `Nontrivial` `Fin 3`. -/
theorem isMarkovGenerator_absorbingUnichainGenFinThree :
    Nontrivial (Fin 3) ∧ absorbingUnichainGenFinThree.IsMarkovGenerator := by
  refine ⟨inferInstance, ?_⟩
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- Uniformization of `Matrix.absorbingUnichainGenFinThree` at clock rate `Λ = 3` is unichain
and aperiodic, with unique stationary distribution `(0, 0, 1)`. -/
theorem isUnichain_uniformizedChain_absorbingUnichainGenFinThree :
    (uniformizedChain absorbingUnichainGenFinThree 3).IsUnichain ∧
      (uniformizedChain absorbingUnichainGenFinThree 3).IsAperiodic := by
  have hQ := isMarkovGenerator_absorbingUnichainGenFinThree.2
  have hbound : ∀ i : Fin 3, departureRate absorbingUnichainGenFinThree i < 3 := by
    intro i
    rw [hQ.departureRate_eq_neg_diag i]
    fin_cases i <;> norm_num
  have hstoch := isStochasticMatrix_uniformizedChain hQ (by norm_num) fun i ↦ (hbound i).le
  have hUni : (uniformizedChain absorbingUnichainGenFinThree 3).IsUnichain := by
    rw [isUnichain_iff_exists_forall_pow_pos hstoch]
    refine ⟨2, fun x ↦ ⟨1, ?_⟩⟩
    fin_cases x <;> norm_num [uniformizedChain_apply]
  exact ⟨hUni, hQ.isAperiodic_uniformizedChain hbound⟩

private lemma uniformizedChain_absorbingUnichainGenFinThree_pow_two_zero (k : ℕ) :
    (uniformizedChain absorbingUnichainGenFinThree 3 ^ k) 2 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    have h20 : uniformizedChain absorbingUnichainGenFinThree 3 2 0 = 0 := by norm_num
    have h21 : uniformizedChain absorbingUnichainGenFinThree 3 2 1 = 0 := by norm_num
    have h22 : uniformizedChain absorbingUnichainGenFinThree 3 2 2 = 1 := by norm_num
    rw [h20, h21, h22, ih]
    norm_num

/-- `Matrix.absorbingUnichainGenFinThree` is NOT irreducible (its uniformized chain cannot reach
state `0` from the absorbing state `2`), separating unichain ergodicity from irreducibility. -/
theorem not_isIrreducible_uniformizedChain_absorbingUnichainGenFinThree :
    ¬ (uniformizedChain absorbingUnichainGenFinThree 3).IsIrreducible := by
  intro hIrr
  obtain ⟨n, _, hn⟩ := hIrr.hasAccess 2 0
  linarith [uniformizedChain_absorbingUnichainGenFinThree_pow_two_zero n]

/-- Continuous-time convergence of `absorbingUnichainGenFinThree` to `(0, 0, 1)` from any initial
probability distribution `μ`. -/
theorem tendsto_vecMul_exp_smul_absorbingUnichainGenFinThree {μ : Fin 3 → ℝ} (hμ : IsProbDist μ)
    (x : Fin 3) :
    Tendsto (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • absorbingUnichainGenFinThree)) x)
      atTop (𝓝 (if x = 2 then (1 : ℝ) else 0)) := by
  have hQ := isMarkovGenerator_absorbingUnichainGenFinThree.2
  have hbound : ∀ i : Fin 3, departureRate absorbingUnichainGenFinThree i ≤ 3 := fun i ↦ by
    rw [hQ.departureRate_eq_neg_diag i]
    fin_cases i <;> norm_num
  have hπ_prob : IsProbDist (fun j : Fin 3 ↦ if j = 2 then (1 : ℝ) else 0) :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hπ_stat : (fun j : Fin 3 ↦ if j = 2 then (1 : ℝ) else 0) ᵥ*
      absorbingUnichainGenFinThree = 0 := by
    ext j
    fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_three]
  exact hQ.tendsto_vecMul_exp_smul_apply_of_isUnichain (by norm_num) hbound
    isUnichain_uniformizedChain_absorbingUnichainGenFinThree.1 hπ_stat hπ_prob hμ x

/-- Negative witness on `Nontrivial` `Fin 2`: the zero Markov generator has stochastic uniformized
chain `uniformizedChain 0 Λ = 1` for `Λ > 0`, which is not unichain. -/
theorem not_isUnichain_uniformizedChain_zero_fin_two {Λ : ℝ} (hΛ : 0 < Λ) :
    Nontrivial (Fin 2) ∧ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsMarkovGenerator ∧
      IsStochasticMatrix (uniformizedChain (0 : Matrix (Fin 2) (Fin 2) ℝ) Λ) ∧
      ¬ (uniformizedChain (0 : Matrix (Fin 2) (Fin 2) ℝ) Λ).IsUnichain := by
  refine ⟨inferInstance, isMarkovGenerator_zero,
    isStochasticMatrix_uniformizedChain isMarkovGenerator_zero hΛ (fun _ ↦ by simpa using hΛ.le),
    ?_⟩
  rw [uniformizedChain_def, smul_zero, add_zero]
  exact not_isUnichain_one_fin_two.2

/-- Negative convergence witness on `Fin 2`: for the zero generator, the Dirac mass at `0`
remains constant and does not converge to the Dirac mass at `1`. -/
theorem exists_not_tendsto_vecMul_exp_smul_zero_fin_two :
    ∃ μ π : Fin 2 → ℝ, IsProbDist μ ∧ IsProbDist π ∧
      μ ᵥ* (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      π ᵥ* (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      ¬ Tendsto (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • (0 : Matrix (Fin 2) (Fin 2) ℝ))) 0)
        atTop (𝓝 (π 0)) := by
  refine ⟨Pi.single 0 1, Pi.single 1 1, isProbDist_pi_single 0, isProbDist_pi_single 1,
    vecMul_zero _, vecMul_zero _, fun h ↦ ?_⟩
  have hconst : (fun t : ℝ ↦
      (Pi.single (0 : Fin 2) (1 : ℝ) ᵥ*
        NormedSpace.exp (t • (0 : Matrix (Fin 2) (Fin 2) ℝ))) 0) = fun _ ↦ 1 := by
    funext t
    simp [vecMul, dotProduct, Pi.single_apply]
  rw [hconst] at h
  have h01 := tendsto_nhds_unique h tendsto_const_nhds
  norm_num [Pi.single_apply] at h01

end Matrix

namespace ProbabilityTheory.Kernel

/-- Positive hitting-time moment witness: for the uniformized kernel of
`Matrix.absorbingUnichainGenFinThree` at rate `3`, all polynomial moments of the hitting time into
`{2}` are integrable under every finite initial measure. -/
theorem integrable_pow_hittingAfter_absorbingUnichainGenFinThree
    (ν : Measure (Fin 3)) [IsFiniteMeasure ν] (r : ℕ) :
    let _ : MeasurableSpace (Fin 3) := ⊤
    let _ : DiscreteMeasurableSpace (Fin 3) := ⟨fun _ ↦ trivial⟩
    let hQ := Matrix.isMarkovGenerator_absorbingUnichainGenFinThree.2
    let hbound : ∀ i : Fin 3, Matrix.departureRate Matrix.absorbingUnichainGenFinThree i ≤ 3 :=
      fun i ↦ by rw [hQ.departureRate_eq_neg_diag i]; fin_cases i <;> norm_num
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic
        (Matrix.isStochasticMatrix_uniformizedChain hQ (by norm_num) hbound))
    Integrable
      (fun w : ℕ → Fin 3 ↦
        (ENat.toNat (Function.hittingAfter w ({2} : Set (Fin 3)) 0) : ℝ) ^ r)
      (markovChainLaw ν κ) := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  have _ : DiscreteMeasurableSpace (Fin 3) := ⟨fun _ ↦ trivial⟩
  have hQ := Matrix.isMarkovGenerator_absorbingUnichainGenFinThree.2
  have hbound : ∀ i : Fin 3, Matrix.departureRate Matrix.absorbingUnichainGenFinThree i ≤ 3 :=
    fun i ↦ by rw [hQ.departureRate_eq_neg_diag i]; fin_cases i <;> norm_num
  have hstoch := Matrix.isStochasticMatrix_uniformizedChain hQ (by norm_num) hbound
  set M := IsStochasticMatrix.toRowStochastic hstoch
  set κ := Matrix.rowStochastic.toKernel M
  refine integrable_pow_hittingAfter_of_finite κ (measurableSet_singleton 2) ?_ ?_ ν r
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [measure_null_iff_singleton (Set.to_countable ({2} : Set (Fin 3))ᶜ)]
    intro z hz
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
      IsStochasticMatrix.coe_toRowStochastic_apply hstoch]
    fin_cases z
    · norm_num
    · norm_num
    · exact absurd rfl hz
  · intro x
    refine ⟨1, ?_⟩
    rw [pow_one, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_apply hstoch]
    fin_cases x <;> norm_num

end ProbabilityTheory.Kernel
