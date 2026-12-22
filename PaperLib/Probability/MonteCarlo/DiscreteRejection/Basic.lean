module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unbounded Geometric Retry and Terminating Radix-B Fractional Comparison

This module develops exact discrete rejection-sampling primitives in the `PMF` and
`ProbabilityTheory` namespaces on top of
`PaperLib.Probability.ProbabilityMassFunction.Subdistribution`:

1. **Unbounded geometric retry (`PMF.retryPMF`)**: given `μ : PMF (Option α)` with strict positive
   acceptance probability (`μ none < 1`), `PMF.retryPMF μ hacc` normalizes `μ (some a)` by
   `1 - μ none`, connects directly to `PMF.filter`, and proves pointwise convergence of the
   finite-horizon retry distribution `PMF.firstSome r μ` from
   `PaperLib.Probability.ProbabilityMassFunction.Subdistribution` to `PMF.retryPMF μ hacc`,
   along with exact finite-horizon truncation residuals, `Bool × α` trial conditioning
   (`PMF.optionOfBoolProd`), randomized acceptance kernels (`PMF.rejectionTrialPMF`), and
   acceptance-predicate filtering (`PMF.acceptPredOptionPMF`).
2. **Terminating radix-$B$ fractional comparison**: big-endian radix-$B$ digit extraction
   (`ProbabilityTheory.radixDigit`, `ProbabilityTheory.radixDigits`), positional value
   (`ProbabilityTheory.radixDigitVal`, `ProbabilityTheory.radixFracEval`), the canonical bijection
   `(Fin D → Fin B) ≃ Fin (B ^ D)` (`ProbabilityTheory.radixDigitValEquiv`) and exact prefix
   counts, the sequential early-exit digit comparison loop (`ProbabilityTheory.radixCompareStepPMF`,
   `ProbabilityTheory.radixCompareLoopPMF`) over uniform digits `PMF.uniformFin B hB`, exact
   coupling to `PMF.iidPMF`, exact Bernoulli acceptance probability `(radixDigitVal B D d) / B ^ D`,
   dyadic rational fractional-part representation (`ProbabilityTheory.dyadicFractDigit`,
   `ProbabilityTheory.radixFracEval_dyadicFractDigit`), worst-case step bound `≤ D`, and exact
   expected step count $\sum_{k=0}^{D-1} B^{-k} \le B / (B - 1) \le 2$ for $B \ge 2$.
3. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` biased retry witness, concrete
   base-$4$ two-digit radix comparison witness, negative dyadic rational fractional-part witness,
   and combined rejection-with-radix-comparison witness on `Fin 2`.

## Main declarations

- `PMF.retryPMF`, `PMF.retryPMF_def`, `PMF.retryPMF_apply`, `PMF.retryPMF_toReal_apply`,
  `PMF.map_some_retryPMF_eq_filter`, `PMF.retryPMF_eq_map_filter`,
  `PMF.tendsto_firstSome_none_zero`, `PMF.tendsto_firstSome_some_retryPMF`,
  `PMF.toReal_retryPMF_sub_firstSome_some`, `PMF.tsum_toReal_retryPMF_sub_firstSome_some`.
- `PMF.optionOfBoolProd`, `PMF.retryPMF_optionOfBoolProd_apply`,
  `PMF.retryPMF_optionOfBoolProd_eq_map_filter`, `PMF.coinPMF`, `PMF.rejectionTrialPMF`,
  `PMF.retryPMF_rejectionTrialPMF_apply`, `PMF.retryPMF_rejectionTrialPMF_eq_target`,
  `PMF.retryPMF_rejectionTrialPMF_eq_target_of_envelope`, `PMF.acceptPredOptionPMF`,
  `PMF.retryPMF_acceptPredOptionPMF_eq_map_filter`.
- `PMF.uniformFin`, `ProbabilityTheory.radixDigit`,
  `ProbabilityTheory.radixDigits`, `ProbabilityTheory.radixDigitVal`,
  `ProbabilityTheory.radixFracEval`, `ProbabilityTheory.radixDigitVal_lt`,
  `ProbabilityTheory.radixDigitValEquiv`, `ProbabilityTheory.card_filter_radixDigitVal_lt`.
- `ProbabilityTheory.radixCompareStepPMF`, `ProbabilityTheory.radixCompareLoopPMF`,
  `ProbabilityTheory.radixCompareEval`, `ProbabilityTheory.radixCompareLoopPMF_eq_map_iidPMF`,
  `ProbabilityTheory.mem_support_radixCompareLoopPMF_steps_le`,
  `ProbabilityTheory.map_fst_radixCompareLoopPMF_true`,
  `ProbabilityTheory.tsum_steps_radixCompareLoopPMF`,
  `ProbabilityTheory.tsum_steps_radixCompareLoopPMF_le`,
  `ProbabilityTheory.tsum_steps_radixCompareLoopPMF_le_two`,
  `ProbabilityTheory.dyadicFractDigit`, `ProbabilityTheory.radixFracEval_dyadicFractDigit`,
  `ProbabilityTheory.map_fst_radixCompareLoopPMF_dyadicFractDigit`.
- `PMF.exists_biased_retryPMF_witness`, `ProbabilityTheory.exists_radixCompareLoopPMF_four_witness`,
  `ProbabilityTheory.exists_dyadicFract_neg_witness`, `PMF.exists_rejection_radix_witness`.

## References

* Lilith Orion Hafner, Adriano Meligrana, *Exact and Efficient Sampling from Dynamic Discrete
  Distributions with Finite-Precision Weights*, arXiv:2506.14062 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

namespace PMF

private lemma tsum_option_ennreal {α : Type*} (g : Option α → ℝ≥0∞) :
    ∑' x : Option α, g x = g none + ∑' a : α, g (some a) := by
  rw [← tsum_comp_eq_tsum_of_equiv (Equiv.optionEquivSumPUnit.{0} α).symm,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp [tsum_fintype, Equiv.optionEquivSumPUnit_symm_inl,
    Equiv.optionEquivSumPUnit_symm_inr, add_comm]

section RetryPMF

variable {α : Type*}

private lemma one_sub_apply_none_ne_zero {μ : PMF (Option α)} (hacc : μ none < 1) :
    1 - μ none ≠ 0 :=
  ne_of_gt (tsub_pos_of_lt hacc)

private lemma one_sub_apply_none_ne_top (μ : PMF (Option α)) : 1 - μ none ≠ ⊤ :=
  ENNReal.sub_ne_top ENNReal.one_ne_top

/-- The `some` point masses of `μ : PMF (Option α)` sum to `1 - μ none`. -/
lemma tsum_apply_some_eq_one_sub_none (μ : PMF (Option α)) :
    ∑' a : α, μ (some a) = 1 - μ none := by
  have htot : (∑' a : α, μ (some a)) + μ none = 1 := by
    rw [add_comm, ← tsum_option_ennreal, μ.tsum_coe]
  exact ENNReal.eq_sub_of_add_eq (μ.apply_ne_top none) htot

/-- Whenever `μ none < 1`, `μ.support` intersects `Set.range some`. -/
lemma exists_some_mem_support_of_apply_none_lt_one {μ : PMF (Option α)} (hacc : μ none < 1) :
    ∃ x ∈ Set.range (some : α → Option α), x ∈ μ.support := by
  have hsum_pos : 0 < ∑' a : α, μ (some a) := by
    rw [tsum_apply_some_eq_one_sub_none]; exact tsub_pos_of_lt hacc
  obtain ⟨a, ha⟩ := CompleteLattice.summable.tsum_ne_zero_iff.mp (ne_of_gt hsum_pos)
  exact ⟨some a, ⟨a, rfl⟩, (μ.mem_support_iff (some a)).mpr ha⟩

/-- Unbounded geometric retry distribution associated to an `Option α` trial `μ` with strict
positive acceptance mass (`μ none < 1`), conditioning on the first non-`none` outcome. -/
noncomputable def retryPMF (μ : PMF (Option α)) (hacc : μ none < 1) : PMF α :=
  ⟨fun a ↦ μ (some a) / (1 - μ none), by
    rw [CompleteLattice.summable.hasSum_iff]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, tsum_apply_some_eq_one_sub_none, ← div_eq_mul_inv]
    exact ENNReal.div_self (one_sub_apply_none_ne_zero hacc) (one_sub_apply_none_ne_top μ)⟩

/-- Function-level unfolding formula for `PMF.retryPMF`. -/
lemma retryPMF_def (μ : PMF (Option α)) (hacc : μ none < 1) :
    (retryPMF μ hacc : α → ℝ≥0∞) = fun a ↦ μ (some a) / (1 - μ none) := rfl

/-- Pointwise `ℝ≥0∞` evaluation of `PMF.retryPMF`. -/
@[simp, grind =]
lemma retryPMF_apply (μ : PMF (Option α)) (hacc : μ none < 1) (a : α) :
    retryPMF μ hacc a = μ (some a) / (1 - μ none) := rfl

/-- Pointwise real-valued evaluation of `PMF.retryPMF`. -/
lemma retryPMF_toReal_apply (μ : PMF (Option α)) (hacc : μ none < 1) (a : α) :
    (retryPMF μ hacc a).toReal = (μ (some a)).toReal / (1 - (μ none).toReal) := by
  rw [retryPMF_apply, ENNReal.toReal_div, ENNReal.toReal_sub_of_le hacc.le ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Support characterization for `PMF.retryPMF`. -/
@[grind =]
lemma mem_support_retryPMF_iff (μ : PMF (Option α)) (hacc : μ none < 1) (a : α) :
    a ∈ (retryPMF μ hacc).support ↔ some a ∈ μ.support := by
  rw [mem_support_iff, mem_support_iff, retryPMF_apply, div_eq_mul_inv, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ENNReal.inv_ne_zero.mpr (one_sub_apply_none_ne_top μ)⟩⟩

/-- Pushing `PMF.retryPMF μ hacc` forward along `some` agrees with filtering `μ` onto
`Set.range some`. -/
theorem map_some_retryPMF_eq_filter (μ : PMF (Option α)) (hacc : μ none < 1) :
    (retryPMF μ hacc).map some =
      μ.filter (Set.range some) (exists_some_mem_support_of_apply_none_lt_one hacc) := by
  classical
  have hnorm : ∑' x : Option α, (Set.range (some : α → Option α)).indicator μ x =
      1 - μ none := by
    rw [tsum_option_ennreal, Set.indicator_of_notMem (by simp)]
    have hsome : ∑' a : α, (Set.range (some : α → Option α)).indicator μ (some a) =
        ∑' a : α, μ (some a) :=
      tsum_congr fun a ↦ Set.indicator_of_mem (Set.mem_range_self a) μ
    rw [zero_add, hsome, tsum_apply_some_eq_one_sub_none]
  ext x
  cases x with
  | none =>
    rw [PMF.map_apply, PMF.filter_apply, Set.indicator_of_notMem (by simp), zero_mul]; simp
  | some a =>
    rw [PMF.map_apply, PMF.filter_apply, hnorm, Set.indicator_of_mem (Set.mem_range_self a),
      ← div_eq_mul_inv, tsum_eq_single a]
    · simp [retryPMF_apply]
    · intro b hb; simp [hb.symm]

/-- `PMF.retryPMF` equals the filtered distribution on `Set.range some` projected via
`Option.getD · d` for any default `d : α`. -/
theorem retryPMF_eq_map_filter (μ : PMF (Option α)) (hacc : μ none < 1) (d : α) :
    retryPMF μ hacc =
      (μ.filter (Set.range some) (exists_some_mem_support_of_apply_none_lt_one hacc)).map
        (fun x ↦ x.getD d) := by
  rw [← map_some_retryPMF_eq_filter μ hacc, PMF.map_comp]
  have hcomp : ((fun x : Option α ↦ x.getD d) ∘ some) = id := funext fun _ ↦ rfl
  rw [hcomp, PMF.map_id]

/-- Finite-horizon retry failure probabilities `PMF.firstSome r μ none` converge to `0` as the
retry budget `r → ∞` whenever `μ none < 1`. -/
theorem tendsto_firstSome_none_zero (μ : PMF (Option α)) (hacc : μ none < 1) :
    Filter.Tendsto (fun r ↦ firstSome r μ none) Filter.atTop (𝓝 0) := by
  simp_rw [firstSome_none]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hacc

/-- Finite-horizon retry acceptance probabilities `PMF.firstSome r μ (some a)` converge to
`PMF.retryPMF μ hacc a` as the retry budget `r → ∞` whenever `μ none < 1`. -/
theorem tendsto_firstSome_some_retryPMF (μ : PMF (Option α)) (hacc : μ none < 1) (a : α) :
    Filter.Tendsto (fun r ↦ firstSome r μ (some a)) Filter.atTop (𝓝 (retryPMF μ hacc a)) := by
  simp_rw [firstSome_some]
  have hgeom : Filter.Tendsto (fun r ↦ ∑ k ∈ Finset.range r, (μ none) ^ k)
      Filter.atTop (𝓝 (1 - μ none)⁻¹) := by
    simpa only [ENNReal.tsum_geometric] using
      (CompleteLattice.summable (f := fun k : ℕ ↦ (μ none) ^ k)).hasSum.tendsto_sum_nat
  have hmul := ENNReal.Tendsto.const_mul hgeom (Or.inr (μ.apply_ne_top (some a)))
  simpa only [retryPMF_apply, div_eq_mul_inv] using hmul

/-- Exact finite-horizon truncation residual at `a : α` after `r` independent retry trials. -/
theorem toReal_retryPMF_sub_firstSome_some (μ : PMF (Option α)) (hacc : μ none < 1)
    (r : ℕ) (a : α) :
    (retryPMF μ hacc a).toReal - (firstSome r μ (some a)).toReal =
      (μ none).toReal ^ r * (retryPMF μ hacc a).toReal := by
  have hnone_lt : (μ none).toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hacc
  have h1m : 1 - (μ none).toReal ≠ 0 := sub_ne_zero.mpr hnone_lt.ne'
  rw [retryPMF_toReal_apply, firstSome_some, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun k _ ↦ ENNReal.pow_ne_top (μ.apply_ne_top none)]
  have hpow_sum : ∑ k ∈ Finset.range r, ((μ none) ^ k).toReal =
      (1 - (μ none).toReal ^ r) / (1 - (μ none).toReal) := by
    have hcongr : ∑ k ∈ Finset.range r, ((μ none) ^ k).toReal =
        ∑ k ∈ Finset.range r, (μ none).toReal ^ k :=
      Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_pow (μ none) k
    rw [hcongr, geom_sum_eq hnone_lt.ne, div_eq_div_iff (sub_ne_zero.mpr hnone_lt.ne) h1m]
    ring
  rw [hpow_sum]; field_simp [h1m]; ring

/-- Total real-valued truncation mass missing from `PMF.firstSome r μ` on `some` outcomes equals
`(μ none).toReal ^ r`. -/
theorem tsum_toReal_retryPMF_sub_firstSome_some (μ : PMF (Option α)) (hacc : μ none < 1)
    (r : ℕ) :
    ∑' a : α, ((retryPMF μ hacc a).toReal - (firstSome r μ (some a)).toReal) =
      (μ none).toReal ^ r := by
  simp_rw [toReal_retryPMF_sub_firstSome_some μ hacc r, tsum_mul_left]
  have hsum_one : ∑' a : α, (retryPMF μ hacc a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ (retryPMF μ hacc).apply_ne_top a),
      (retryPMF μ hacc).tsum_coe, ENNReal.toReal_one]
  rw [hsum_one, mul_one]

section Specializations

/-- Convert a joint `(accepted?, sample)` probability mass function on `Bool × α` into an
`Option α` trial distribution returning `some a` on `(true, a)` and `none` on `(false, _)`. -/
noncomputable def optionOfBoolProd (τ : PMF (Bool × α)) : PMF (Option α) :=
  τ.map fun p ↦ cond p.1 (some p.2) none

/-- Unfolding formula for `PMF.optionOfBoolProd`. -/
lemma optionOfBoolProd_def (τ : PMF (Bool × α)) :
    optionOfBoolProd τ = τ.map fun p ↦ cond p.1 (some p.2) none := rfl

/-- Evaluation of `PMF.optionOfBoolProd` at `some a`. -/
@[simp, grind =]
lemma optionOfBoolProd_apply_some (τ : PMF (Bool × α)) (a : α) :
    optionOfBoolProd τ (some a) = τ (true, a) := by
  classical
  rw [optionOfBoolProd_def, PMF.map_apply, _root_.tsum_prod', tsum_eq_single true]
  · rw [tsum_eq_single a]
    · simp
    · intro b hb; simp [hb.symm]
  · intro b hb; simp [Bool.eq_false_iff.mpr hb]

/-- Evaluation of `PMF.optionOfBoolProd` at `none`. -/
@[simp, grind =]
lemma optionOfBoolProd_apply_none (τ : PMF (Bool × α)) :
    optionOfBoolProd τ none = (τ.map Prod.fst) false := by
  classical
  rw [optionOfBoolProd_def, PMF.map_apply, PMF.map_apply]
  exact tsum_congr fun ⟨b, a⟩ ↦ by cases b <;> simp

/-- Acceptance mass `1 - optionOfBoolProd τ none` equals the `true` marginal of `τ`. -/
lemma one_sub_optionOfBoolProd_none (τ : PMF (Bool × α)) :
    1 - optionOfBoolProd τ none = (τ.map Prod.fst) true := by
  rw [optionOfBoolProd_apply_none]
  have htot : (τ.map Prod.fst) true + (τ.map Prod.fst) false = 1 := by
    have hsum := (τ.map Prod.fst).tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at hsum
  exact (ENNReal.eq_sub_of_add_eq ((τ.map Prod.fst).apply_ne_top false) htot).symm

/-- `optionOfBoolProd τ` has strict positive acceptance probability if and only if
`0 < (τ.map Prod.fst) true`. -/
lemma optionOfBoolProd_none_lt_one_iff (τ : PMF (Bool × α)) :
    optionOfBoolProd τ none < 1 ↔ 0 < (τ.map Prod.fst) true := by
  rw [← tsub_pos_iff_lt, one_sub_optionOfBoolProd_none]

/-- Pointwise evaluation of `PMF.retryPMF` on `PMF.optionOfBoolProd τ`. -/
theorem retryPMF_optionOfBoolProd_apply (τ : PMF (Bool × α))
    (hacc : 0 < (τ.map Prod.fst) true) (a : α) :
    retryPMF (optionOfBoolProd τ) ((optionOfBoolProd_none_lt_one_iff τ).mpr hacc) a =
      τ (true, a) / (τ.map Prod.fst) true := by
  rw [retryPMF_apply, optionOfBoolProd_apply_some, one_sub_optionOfBoolProd_none]

/-- Whenever `(τ.map Prod.fst) true > 0`, `τ.support` intersects `{p : Bool × α | p.1 = true}`. -/
lemma exists_true_mem_support_of_map_fst_pos (τ : PMF (Bool × α))
    (hacc : 0 < (τ.map Prod.fst) true) :
    ∃ p ∈ {p : Bool × α | p.1 = true}, p ∈ τ.support := by
  classical
  have hmap : (τ.map Prod.fst) true =
      ∑' p : Bool × α, ({p : Bool × α | p.1 = true}).indicator τ p := by
    rw [PMF.map_apply]
    exact tsum_congr fun ⟨b, x⟩ ↦ by cases b <;> simp
  obtain ⟨p, hp⟩ := CompleteLattice.summable.tsum_ne_zero_iff.mp (ne_of_gt (hmap ▸ hacc))
  by_cases hp1 : p.1 = true
  · exact ⟨p, hp1, (τ.mem_support_iff p).mpr (by simpa [hp1] using hp)⟩
  · simp [hp1] at hp

/-- Retrying `optionOfBoolProd τ` equals conditioning `τ` on `p.1 = true` and projecting onto
the second coordinate. -/
theorem retryPMF_optionOfBoolProd_eq_map_filter (τ : PMF (Bool × α))
    (hacc : 0 < (τ.map Prod.fst) true) :
    retryPMF (optionOfBoolProd τ) ((optionOfBoolProd_none_lt_one_iff τ).mpr hacc) =
      (τ.filter {p : Bool × α | p.1 = true}
        (exists_true_mem_support_of_map_fst_pos τ hacc)).map Prod.snd := by
  classical
  have hnorm : ∑' p : Bool × α, ({p : Bool × α | p.1 = true}).indicator τ p =
      (τ.map Prod.fst) true := by
    rw [PMF.map_apply]
    exact tsum_congr fun ⟨b, x⟩ ↦ by cases b <;> simp
  ext a
  rw [retryPMF_optionOfBoolProd_apply τ hacc a]
  conv_rhs => rw [PMF.map_apply, _root_.tsum_prod']
  have hfirst : ∀ b : Bool, ∑' x : α,
      (if a = x then (τ.filter {p : Bool × α | p.1 = true}
        (exists_true_mem_support_of_map_fst_pos τ hacc) (b, x)) else 0) =
      if b = true then τ (true, a) / (τ.map Prod.fst) true else 0 := by
    intro b
    cases b with
    | false =>
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      split_ifs <;> simp [PMF.filter_apply]
    | true =>
      rw [tsum_eq_single a]
      · simp only [↓reduceIte, PMF.filter_apply, hnorm]
        rw [Set.indicator_of_mem (by simp), ← div_eq_mul_inv]
      · intro x hx; simp [hx.symm]
  dsimp only
  simp_rw [hfirst, tsum_fintype, Fintype.sum_bool]
  simp

/-- Two-outcome Bernoulli probability mass function on `Bool` assigning mass `p` to `true` and
`1 - p` to `false` for `p ≤ 1`. -/
noncomputable def coinPMF (p : ℝ≥0∞) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ cond b p (1 - p))
    (by rw [Fintype.sum_bool]; exact add_tsub_cancel_of_le hp)

/-- Unfolding formula for `PMF.coinPMF`. -/
lemma coinPMF_def (p : ℝ≥0∞) (hp : p ≤ 1) :
    coinPMF p hp =
      PMF.ofFintype (fun b ↦ cond b p (1 - p))
        (by rw [Fintype.sum_bool]; exact add_tsub_cancel_of_le hp) :=
  rfl

/-- Acceptance probability of `PMF.coinPMF p hp`. -/
@[simp, grind =]
lemma coinPMF_apply_true (p : ℝ≥0∞) (hp : p ≤ 1) : coinPMF p hp true = p := rfl

/-- Rejection probability of `PMF.coinPMF p hp`. -/
@[simp, grind =]
lemma coinPMF_apply_false (p : ℝ≥0∞) (hp : p ≤ 1) : coinPMF p hp false = 1 - p := rfl

/-- Single rejection-sampling trial drawing `a ~ q` and accepting according to
`acc a : PMF Bool`. -/
noncomputable def rejectionTrialPMF (q : PMF α) (acc : α → PMF Bool) : PMF (Option α) :=
  q.bind fun a ↦ (acc a).map fun b ↦ cond b (some a) none

/-- Unfolding formula for `PMF.rejectionTrialPMF`. -/
lemma rejectionTrialPMF_def (q : PMF α) (acc : α → PMF Bool) :
    rejectionTrialPMF q acc = q.bind fun a ↦ (acc a).map fun b ↦ cond b (some a) none := rfl

/-- Evaluation of `PMF.rejectionTrialPMF q acc` at `some a`. -/
@[simp, grind =]
lemma rejectionTrialPMF_apply_some (q : PMF α) (acc : α → PMF Bool) (a : α) :
    rejectionTrialPMF q acc (some a) = q a * acc a true := by
  classical
  rw [rejectionTrialPMF_def, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  · intro x hx; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [hx.symm]

/-- Evaluation of `PMF.rejectionTrialPMF q acc` at `none`. -/
@[simp, grind =]
lemma rejectionTrialPMF_apply_none (q : PMF α) (acc : α → PMF Bool) :
    rejectionTrialPMF q acc none = ∑' a : α, q a * acc a false := by
  classical
  rw [rejectionTrialPMF_def, PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp

/-- Acceptance probability of a single rejection trial `PMF.rejectionTrialPMF q acc`. -/
lemma one_sub_rejectionTrialPMF_none (q : PMF α) (acc : α → PMF Bool) :
    1 - rejectionTrialPMF q acc none = ∑' a : α, q a * acc a true := by
  rw [← tsum_apply_some_eq_one_sub_none]
  exact tsum_congr fun a ↦ rejectionTrialPMF_apply_some q acc a

/-- Pointwise evaluation of `PMF.retryPMF` applied to `PMF.rejectionTrialPMF q acc`. -/
theorem retryPMF_rejectionTrialPMF_apply (q : PMF α) (acc : α → PMF Bool)
    (hacc : rejectionTrialPMF q acc none < 1) (a : α) :
    retryPMF (rejectionTrialPMF q acc) hacc a =
      (q a * acc a true) / ∑' x : α, q x * acc x true := by
  rw [retryPMF_apply, rejectionTrialPMF_apply_some, one_sub_rejectionTrialPMF_none]

/-- Fundamental correctness theorem of discrete rejection sampling: if `q a * acc a true = c * ν a`
for a nonzero finite constant `c : ℝ≥0∞`, then retrying `PMF.rejectionTrialPMF q acc` recovers the
target distribution `ν` exactly. -/
theorem retryPMF_rejectionTrialPMF_eq_target (q ν : PMF α) (acc : α → PMF Bool)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hrel : ∀ a : α, q a * acc a true = c * ν a) :
    ∃ hacc : rejectionTrialPMF q acc none < 1,
      retryPMF (rejectionTrialPMF q acc) hacc = ν := by
  have hsum : ∑' a : α, q a * acc a true = c := by
    rw [tsum_congr hrel, ENNReal.tsum_mul_left, ν.tsum_coe, mul_one]
  have hacc : rejectionTrialPMF q acc none < 1 := by
    rw [← tsub_pos_iff_lt, one_sub_rejectionTrialPMF_none, hsum]
    exact pos_iff_ne_zero.mpr hc0
  refine ⟨hacc, PMF.ext fun a ↦ ?_⟩
  rw [retryPMF_rejectionTrialPMF_apply, hrel a, hsum, mul_comm c (ν a),
    ENNReal.mul_div_cancel_right hc0 hctop]

/-- Rejection sampling from a proposal `q : PMF α` dominating a target `ν : PMF α` with finite
envelope `0 < M` (`(ν a).toReal ≤ M * (q a).toReal`): accepting `a` with probability
`(ν a).toReal / (M * (q a).toReal)` (and `0` when `q a = 0`) recovers `ν` with exact acceptance
probability `M⁻¹`. -/
theorem retryPMF_rejectionTrialPMF_eq_target_of_envelope (q ν : PMF α)
    (acc : α → PMF Bool) {M : ℝ} (hM : 0 < M)
    (hdom : ∀ a : α, (ν a).toReal ≤ M * (q a).toReal)
    (hacc_prob : ∀ a : α, q a ≠ 0 →
      acc a true = ENNReal.ofReal ((ν a).toReal / (M * (q a).toReal))) :
    ∃ hacc : rejectionTrialPMF q acc none < 1,
      (1 - (rejectionTrialPMF q acc none).toReal = M⁻¹) ∧
        retryPMF (rejectionTrialPMF q acc) hacc = ν := by
  have hM_top : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM_ne : ENNReal.ofReal M ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hM)
  have hrel : ∀ a : α, q a * acc a true = (ENNReal.ofReal M)⁻¹ * ν a := by
    intro a
    by_cases hqa : q a = 0
    · have hν0 : (ν a).toReal ≤ 0 := by simpa [hqa] using hdom a
      have hν_eq0 : ν a = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hν0 ENNReal.toReal_nonneg) |>.resolve_right
          (ν.apply_ne_top a)
      simp [hqa, hν_eq0]
    · have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      rw [hacc_prob a hqa, ENNReal.ofReal_div_of_pos (mul_pos hM hq_pos),
        ENNReal.ofReal_mul hM.le, ENNReal.ofReal_toReal (q.apply_ne_top a),
        ENNReal.ofReal_toReal (ν.apply_ne_top a), div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (q.apply_ne_top a)) (Or.inl hM_top)]
      calc
        q a * (ν a * ((ENNReal.ofReal M)⁻¹ * (q a)⁻¹))
            = (q a * (q a)⁻¹) * ((ENNReal.ofReal M)⁻¹ * ν a) := by ring
        _ = (ENNReal.ofReal M)⁻¹ * ν a := by
            rw [ENNReal.mul_inv_cancel hqa (q.apply_ne_top a), one_mul]
  obtain ⟨hacc, hretry⟩ := retryPMF_rejectionTrialPMF_eq_target q ν acc
    (ENNReal.inv_ne_zero.mpr hM_top) (ENNReal.inv_ne_top.mpr hM_ne) hrel
  refine ⟨hacc, ?_, hretry⟩
  have hnone_eq : 1 - rejectionTrialPMF q acc none = (ENNReal.ofReal M)⁻¹ := by
    rw [one_sub_rejectionTrialPMF_none, tsum_congr hrel, ENNReal.tsum_mul_left, ν.tsum_coe, mul_one]
  have hreal := congrArg ENNReal.toReal hnone_eq
  rwa [ENNReal.toReal_sub_of_le hacc.le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le] at hreal

/-- Converting a proposal `q : PMF α` with a decidable acceptance predicate `P : α → Prop` into
an `Option α` trial distribution. -/
noncomputable def acceptPredOptionPMF (q : PMF α) (P : α → Prop) [DecidablePred P] :
    PMF (Option α) :=
  q.map fun a ↦ if P a then some a else none

/-- Unfolding formula for `PMF.acceptPredOptionPMF`. -/
lemma acceptPredOptionPMF_def (q : PMF α) (P : α → Prop) [DecidablePred P] :
    acceptPredOptionPMF q P = q.map fun a ↦ if P a then some a else none := rfl

/-- Evaluation of `PMF.acceptPredOptionPMF q P` at `some a`. -/
@[simp, grind =]
lemma acceptPredOptionPMF_apply_some (q : PMF α) (P : α → Prop) [DecidablePred P] (a : α) :
    acceptPredOptionPMF q P (some a) = if P a then q a else 0 := by
  classical
  rw [acceptPredOptionPMF_def, PMF.map_apply]
  by_cases hPa : P a
  · rw [ite_eq_left hPa, tsum_eq_single a]
    · simp [hPa]
    · intro x hx; by_cases hPx : P x <;> simp [hPx, hx.symm]
  · rw [ite_eq_right hPa]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hPx : P x
    · split_ifs with heq
      · cases Option.some.inj heq; exact absurd hPx hPa
      · rfl
    · simp [hPx]

/-- Evaluation of `PMF.acceptPredOptionPMF q P` at `none`. -/
@[simp, grind =]
lemma acceptPredOptionPMF_apply_none (q : PMF α) (P : α → Prop) [DecidablePred P] :
    acceptPredOptionPMF q P none = ∑' a : α, if P a then 0 else q a := by
  classical
  rw [acceptPredOptionPMF_def, PMF.map_apply]
  exact tsum_congr fun a ↦ by by_cases hPa : P a <;> simp [hPa]

/-- Retrying `PMF.acceptPredOptionPMF q P` equals `q.filter {a | P a}`. -/
theorem retryPMF_acceptPredOptionPMF_eq_map_filter (q : PMF α) (P : α → Prop)
    [DecidablePred P] (hsupp : ∃ a ∈ {a : α | P a}, a ∈ q.support) :
    ∃ hacc : acceptPredOptionPMF q P none < 1,
      retryPMF (acceptPredOptionPMF q P) hacc = q.filter {a : α | P a} hsupp := by
  have hnorm : ∑' a : α, ({a : α | P a}).indicator q a = 1 - acceptPredOptionPMF q P none := by
    rw [← tsum_apply_some_eq_one_sub_none]
    exact tsum_congr fun a ↦ by
      rw [acceptPredOptionPMF_apply_some]
      by_cases hPa : P a <;> simp [hPa]
  have hacc : acceptPredOptionPMF q P none < 1 := by
    rw [← tsub_pos_iff_lt, ← hnorm]; exact tsum_indicator_pos q hsupp
  refine ⟨hacc, PMF.ext fun a ↦ ?_⟩
  rw [retryPMF_apply, acceptPredOptionPMF_apply_some, PMF.filter_apply, hnorm, div_eq_mul_inv]
  by_cases hPa : P a <;> simp [hPa]

end Specializations

end RetryPMF

section UniformPMF

/-- Uniform probability mass function on `Fin B` for `1 ≤ B`. -/
noncomputable def uniformFin (B : ℕ) (hB : 1 ≤ B) : PMF (Fin B) :=
  @uniformFintype (Fin B) _ ⟨⟨0, hB⟩⟩

/-- Unfolding formula for `PMF.uniformFin`. -/
lemma uniformFin_def (B : ℕ) (hB : 1 ≤ B) :
    uniformFin B hB = @uniformFintype (Fin B) _ ⟨⟨0, hB⟩⟩ := rfl

/-- Pointwise evaluation of `PMF.uniformFin`. -/
@[simp, grind =]
lemma uniformFin_apply (B : ℕ) (hB : 1 ≤ B) (r : Fin B) :
    uniformFin B hB r = (B : ℝ≥0∞)⁻¹ := by simp [uniformFin]

end UniformPMF

end PMF

namespace ProbabilityTheory

section RadixDigits

/-- The `k`-th most-significant-first base-`B` digit `(h / B ^ (D - 1 - k.val)) % B` of `h : ℕ`
over a `D`-digit register. -/
def radixDigit (B D h : ℕ) (k : Fin D) : ℕ :=
  (h / B ^ (D - 1 - k.val)) % B

/-- Unfolding formula for `ProbabilityTheory.radixDigit`. -/
lemma radixDigit_def (B D h : ℕ) (k : Fin D) :
    radixDigit B D h k = (h / B ^ (D - 1 - k.val)) % B := rfl

/-- Base-`B` digit vector `Fin D → Fin B` of `h : ℕ` from most-significant index `0` to
least-significant index `D - 1` when `1 ≤ B`. -/
def radixDigits (B : ℕ) (hB : 1 ≤ B) (D h : ℕ) : Fin D → Fin B :=
  fun k ↦ ⟨radixDigit B D h k, Nat.mod_lt _ hB⟩

/-- Unfolding formula for `ProbabilityTheory.radixDigits`. -/
lemma radixDigits_def (B : ℕ) (hB : 1 ≤ B) (D h : ℕ) :
    radixDigits B hB D h = fun k ↦ ⟨radixDigit B D h k, Nat.mod_lt _ hB⟩ := rfl

/-- Coordinate value of `ProbabilityTheory.radixDigits`. -/
@[simp, grind =]
lemma radixDigits_apply (B : ℕ) (hB : 1 ≤ B) (D h : ℕ) (k : Fin D) :
    (radixDigits B hB D h k : ℕ) = (h / B ^ (D - 1 - k.val)) % B := rfl

/-- Integer value $\sum_{k=0}^{D-1} r_k B^{D - 1 - k}$ of a big-endian base-$B$ digit vector
`r : Fin D → Fin B`. -/
def radixDigitVal (B D : ℕ) (r : Fin D → Fin B) : ℕ :=
  ∑ k : Fin D, (r k : ℕ) * B ^ (D - 1 - k.val)

/-- Unfolding formula for `ProbabilityTheory.radixDigitVal`. -/
lemma radixDigitVal_def (B D : ℕ) (r : Fin D → Fin B) :
    radixDigitVal B D r = ∑ k : Fin D, (r k : ℕ) * B ^ (D - 1 - k.val) := rfl

/-- Base case `D = 0` for `ProbabilityTheory.radixDigitVal`. -/
@[simp, grind =]
lemma radixDigitVal_zero (B : ℕ) (r : Fin 0 → Fin B) : radixDigitVal B 0 r = 0 := by
  simp [radixDigitVal]

/-- Leading-digit recurrence for `ProbabilityTheory.radixDigitVal`. -/
lemma radixDigitVal_succ (B D : ℕ) (r : Fin (D + 1) → Fin B) :
    radixDigitVal B (D + 1) r = (r 0 : ℕ) * B ^ D + radixDigitVal B D (Fin.tail r) := by
  rw [radixDigitVal, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ, radixDigitVal, Fin.tail]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [show D - (k.val + 1) = D - 1 - k.val by omega]

/-- Normalized fractional value $\mathrm{radixDigitVal}(B, D, d) / B^D \in [0, 1)$ of a
`D`-digit base-`B` register. -/
noncomputable def radixFracEval (B D : ℕ) (d : Fin D → Fin B) : ℝ :=
  (radixDigitVal B D d : ℝ) / (B : ℝ) ^ D

/-- Unfolding formula for `ProbabilityTheory.radixFracEval`. -/
lemma radixFracEval_def (B D : ℕ) (d : Fin D → Fin B) :
    radixFracEval B D d = (radixDigitVal B D d : ℝ) / (B : ℝ) ^ D := rfl

/-- Strict upper bound `radixDigitVal B D r < B ^ D` for any digit vector `r : Fin D → Fin B`. -/
theorem radixDigitVal_lt (B D : ℕ) (r : Fin D → Fin B) : radixDigitVal B D r < B ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [radixDigitVal_succ, pow_succ']
    calc
      (r 0 : ℕ) * B ^ D + radixDigitVal B D (Fin.tail r)
          < (r 0 : ℕ) * B ^ D + B ^ D := Nat.add_lt_add_left (ih (Fin.tail r)) _
      _ = ((r 0 : ℕ) + 1) * B ^ D := by ring
      _ ≤ B * B ^ D := Nat.mul_le_mul_right _ (r 0).isLt

/-- Every `d : Fin D → Fin B` with `1 ≤ B` satisfies `0 ≤ radixFracEval B D d < 1`. -/
lemma radixFracEval_mem_Ico (B : ℕ) (hB : 1 ≤ B) (D : ℕ) (d : Fin D → Fin B) :
    radixFracEval B D d ∈ Set.Ico 0 1 := by
  have hBpos : (0 : ℝ) < (B : ℝ) ^ D := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hBpos.le, ?_⟩
  rw [radixFracEval_def, div_lt_one hBpos]
  exact_mod_cast radixDigitVal_lt B D d

private lemma radixDigitVal_eq_finFunctionFinEquiv (B D : ℕ) (r : Fin D → Fin B) :
    radixDigitVal B D r = (finFunctionFinEquiv (r ∘ Fin.rev) : ℕ) := by
  rw [radixDigitVal_def, finFunctionFinEquiv_apply]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Equiv.sum_comp Fin.revPerm (fun i : Fin D ↦ ((r ∘ Fin.rev) i : ℕ) * B ^ i.val))
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, Fin.val_rev]
  rw [show D - 1 - k.val = D - (k.val + 1) by omega]

/-- Evaluating `radixDigitVal` on `radixDigits B hB D h` recovers `h % B ^ D`. -/
theorem radixDigitVal_radixDigits_mod (B : ℕ) (hB : 1 ≤ B) (D h : ℕ) :
    radixDigitVal B D (radixDigits B hB D h) = h % B ^ D := by
  induction D generalizing h with
  | zero => simp [Nat.mod_one]
  | succ D ih =>
    rw [radixDigitVal_succ]
    have htail : Fin.tail (radixDigits B hB (D + 1) h) = radixDigits B hB D h := by
      ext k
      simp only [Fin.tail, radixDigits, radixDigit, Fin.val_succ]
      rw [show D + 1 - 1 - (k.val + 1) = D - 1 - k.val by omega]
    rw [htail, ih h]
    have hpow : 0 < B ^ D := Nat.pow_pos hB
    have hdiv_lt : (h % B ^ (D + 1)) / B ^ D < B := by
      rw [Nat.div_lt_iff_lt_mul hpow, ← pow_succ']
      exact Nat.mod_lt h (Nat.pow_pos hB)
    have hhead : (radixDigits B hB (D + 1) h 0 : ℕ) = (h % B ^ (D + 1)) / B ^ D := by
      simp only [radixDigits_apply, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
      have hdecomp : h = h % B ^ (D + 1) + B ^ D * (B * (h / B ^ (D + 1))) := by
        rw [← mul_assoc, mul_comm (B ^ D) B, ← pow_succ', Nat.mod_add_div]
      have hdiv_eq : h / B ^ D = (h % B ^ (D + 1)) / B ^ D + B * (h / B ^ (D + 1)) := by
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_div_left _ _ hpow]
      rw [hdiv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdiv_lt]
    have hmod_eq : h % B ^ D = (h % B ^ (D + 1)) % B ^ D :=
      (Nat.mod_mod_of_dvd _ (pow_dvd_pow B (Nat.le_succ D))).symm
    rw [hhead, hmod_eq, mul_comm _ (B ^ D), Nat.div_add_mod]

/-- For `h < B ^ D`, `radixDigitVal` inverts `radixDigits`. -/
theorem radixDigitVal_radixDigits (B : ℕ) (hB : 1 ≤ B) (D h : ℕ) (hh : h < B ^ D) :
    radixDigitVal B D (radixDigits B hB D h) = h := by
  rw [radixDigitVal_radixDigits_mod, Nat.mod_eq_of_lt hh]

/-- `radixDigits` inverts `radixDigitVal` on all digit vectors `r : Fin D → Fin B`. -/
theorem radixDigits_radixDigitVal (B : ℕ) (hB : 1 ≤ B) (D : ℕ) (r : Fin D → Fin B) :
    radixDigits B hB D (radixDigitVal B D r) = r := by
  have heq : radixDigitVal B D (radixDigits B hB D (radixDigitVal B D r)) =
      radixDigitVal B D r :=
    radixDigitVal_radixDigits B hB D _ (radixDigitVal_lt B D r)
  have hinj : Function.Injective (fun s : Fin D → Fin B ↦ radixDigitVal B D s) := by
    intro s₁ s₂ h12
    dsimp only at h12
    have hfin : finFunctionFinEquiv (s₁ ∘ Fin.rev) = finFunctionFinEquiv (s₂ ∘ Fin.rev) := by
      ext; rw [← radixDigitVal_eq_finFunctionFinEquiv, ← radixDigitVal_eq_finFunctionFinEquiv, h12]
    have hrev := finFunctionFinEquiv.injective hfin
    funext k
    simpa only [Function.comp_apply, Fin.rev_rev] using congrFun hrev (Fin.rev k)
  exact hinj heq

/-- Canonical bijection `(Fin D → Fin B) ≃ Fin (B ^ D)` realized by `radixDigitVal`. -/
def radixDigitValEquiv (B D : ℕ) : (Fin D → Fin B) ≃ Fin (B ^ D) where
  toFun r := ⟨radixDigitVal B D r, radixDigitVal_lt B D r⟩
  invFun a :=
    if hB : 1 ≤ B then radixDigits B hB D a.val
    else match D with
      | 0 => Fin.elim0
      | _ + 1 => (a.cast (by simp [show B = 0 by omega])).elim0
  left_inv r := by
    by_cases hB : 1 ≤ B
    · simp [dite_eq_left hB, radixDigits_radixDigitVal]
    · cases D with
      | zero => ext i; exact Fin.elim0 i
      | succ D => exact Fin.elim0 ((r 0).cast (by omega))
  right_inv a := by
    by_cases hB : 1 ≤ B
    · ext; simp [dite_eq_left hB, radixDigitVal_radixDigits B hB D a.val a.isLt]
    · cases D with
      | zero =>
        simp only [dite_eq_right hB]
        exact Fin.ext (Fin.val_eq_zero a).symm
      | succ D => exact (a.cast (by simp [show B = 0 by omega])).elim0

/-- Underlying natural number value of `radixDigitValEquiv B D r` is `radixDigitVal B D r`. -/
@[simp, grind =]
lemma val_radixDigitValEquiv (B D : ℕ) (r : Fin D → Fin B) :
    (radixDigitValEquiv B D r : ℕ) = radixDigitVal B D r := rfl

/-- Exact prefix cardinality: for any `h ≤ B ^ D`, there are exactly `h` digit vectors
`r : Fin D → Fin B` with `radixDigitVal B D r < h`. -/
theorem card_filter_radixDigitVal_lt (B D h : ℕ) (hh : h ≤ B ^ D) :
    (Finset.univ.filter fun r : Fin D → Fin B ↦ radixDigitVal B D r < h).card = h := by
  have hbij : (Finset.univ.filter fun r : Fin D → Fin B ↦ radixDigitVal B D r < h).card =
      (Finset.univ.filter fun a : Fin (B ^ D) ↦ (a : ℕ) < h).card := by
    refine Finset.card_bij (fun r _ ↦ radixDigitValEquiv B D r) ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_filter] at hr ⊢; exact ⟨Finset.mem_univ _, hr.2⟩
    · intro r₁ _ r₂ _ h12; exact (radixDigitValEquiv B D).injective h12
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨(radixDigitValEquiv B D).symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (radixDigitValEquiv B D).apply_symm_apply a⟩
      simpa only [← val_radixDigitValEquiv, (radixDigitValEquiv B D).apply_symm_apply] using ha.2
  rw [hbij]
  have hcard : (Finset.univ.filter fun a : Fin (B ^ D) ↦ (a : ℕ) < h).card =
      (Finset.univ : Finset (Fin h)).card := by
    refine Finset.card_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h12; exact Fin.ext (Fin.mk.inj h12)
    · intro b _; exact ⟨Fin.castLE hh b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  rw [hcard, Finset.card_fin]

end RadixDigits

section RadixCompareLoop

/-- Single step of the sequential radix-`B` comparison loop against digit `d₀ : Fin B`: draws
`r ~ PMF.uniformFin B hB`, accepts `(true, 1)` when `r < d₀`, rejects `(false, 1)` when
`d₀ < r`, and on a tie `r = d₀` invokes `cont` and increments the step counter by `1`. -/
noncomputable def radixCompareStepPMF (B : ℕ) (hB : 1 ≤ B) (d₀ : Fin B)
    (cont : PMF (Bool × ℕ)) : PMF (Bool × ℕ) :=
  (PMF.uniformFin B hB).bind fun r ↦
    if r < d₀ then PMF.pure (true, 1)
    else if d₀ < r then PMF.pure (false, 1)
    else cont.map fun p ↦ (p.1, p.2 + 1)

/-- Unfolding formula for `ProbabilityTheory.radixCompareStepPMF`. -/
lemma radixCompareStepPMF_def (B : ℕ) (hB : 1 ≤ B) (d₀ : Fin B) (cont : PMF (Bool × ℕ)) :
    radixCompareStepPMF B hB d₀ cont =
      (PMF.uniformFin B hB).bind fun r ↦
        if r < d₀ then PMF.pure (true, 1)
        else if d₀ < r then PMF.pure (false, 1)
        else cont.map fun p ↦ (p.1, p.2 + 1) := rfl

/-- Sequential early-exit radix-`B` comparison loop over `D` digits `d : Fin D → Fin B`, returning
`(accepted?, stepsUsed)`. At horizon `D = 0` it rejects immediately in `0` steps; at step
`k = 0, ..., D - 1` it draws `r ~ PMF.uniformFin B hB`, returns `(true, k + 1)` if `r < d k`,
`(false, k + 1)` if `r > d k`, and if `r = d k` either returns `(false, D)` when `k + 1 = D` or
advances to `k + 1`. -/
noncomputable def radixCompareLoopPMF (B : ℕ) (hB : 1 ≤ B) :
    ∀ D : ℕ, (Fin D → Fin B) → PMF (Bool × ℕ)
  | 0, _ => PMF.pure (false, 0)
  | D + 1, d => radixCompareStepPMF B hB (d 0) (radixCompareLoopPMF B hB D (Fin.tail d))

/-- Zero-horizon base case for `ProbabilityTheory.radixCompareLoopPMF`. -/
@[simp, grind =]
lemma radixCompareLoopPMF_zero (B : ℕ) (hB : 1 ≤ B) (d : Fin 0 → Fin B) :
    radixCompareLoopPMF B hB 0 d = PMF.pure (false, 0) := rfl

/-- Successor recurrence for `ProbabilityTheory.radixCompareLoopPMF`. -/
lemma radixCompareLoopPMF_succ (B : ℕ) (hB : 1 ≤ B) (D : ℕ) (d : Fin (D + 1) → Fin B) :
    radixCompareLoopPMF B hB (D + 1) d =
      radixCompareStepPMF B hB (d 0) (radixCompareLoopPMF B hB D (Fin.tail d)) := rfl

/-- Deterministic early-exit lexicographic evaluation of `r : Fin D → Fin B` against target
digits `d : Fin D → Fin B`, returning `(accepted?, stepsUsed)`. -/
def radixCompareEval {B : ℕ} : ∀ {D : ℕ}, (Fin D → Fin B) → (Fin D → Fin B) → Bool × ℕ
  | 0, _, _ => (false, 0)
  | _ + 1, d, r =>
    if r 0 < d 0 then (true, 1)
    else if d 0 < r 0 then (false, 1)
    else
      let p := radixCompareEval (Fin.tail d) (Fin.tail r)
      (p.1, p.2 + 1)

/-- Zero-horizon base case for `ProbabilityTheory.radixCompareEval`. -/
@[simp, grind =]
lemma radixCompareEval_zero {B : ℕ} (d r : Fin 0 → Fin B) :
    radixCompareEval d r = (false, 0) := rfl

/-- Evaluation of `ProbabilityTheory.radixCompareEval` on `Fin.cons`. -/
lemma radixCompareEval_cons {B D : ℕ} (d : Fin (D + 1) → Fin B) (r₀ : Fin B)
    (tl : Fin D → Fin B) :
    radixCompareEval d (Fin.cons r₀ tl) =
      if r₀ < d 0 then (true, 1)
      else if d 0 < r₀ then (false, 1)
      else
        let p := radixCompareEval (Fin.tail d) tl
        (p.1, p.2 + 1) := by
  simp [radixCompareEval, Fin.cons_zero, Fin.tail_cons]

/-- `ProbabilityTheory.radixCompareEval d r` accepts if and only if
`radixDigitVal B D r < radixDigitVal B D d`. -/
theorem radixCompareEval_fst_eq_true_iff {B D : ℕ} (d r : Fin D → Fin B) :
    (radixCompareEval d r).1 = true ↔ radixDigitVal B D r < radixDigitVal B D d := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [radixCompareEval, radixDigitVal_succ, radixDigitVal_succ]
    have hlt_tail_r := radixDigitVal_lt B D (Fin.tail r)
    have hlt_tail_d := radixDigitVal_lt B D (Fin.tail d)
    rcases lt_trichotomy (r 0) (d 0) with hlt | heq | hgt
    · rw [ite_eq_left hlt]; simp only [true_iff]
      calc
        (r 0 : ℕ) * B ^ D + radixDigitVal B D (Fin.tail r)
            < (r 0 : ℕ) * B ^ D + B ^ D := Nat.add_lt_add_left hlt_tail_r _
        _ = ((r 0 : ℕ) + 1) * B ^ D := by ring
        _ ≤ (d 0 : ℕ) * B ^ D := Nat.mul_le_mul_right _ hlt
        _ ≤ (d 0 : ℕ) * B ^ D + radixDigitVal B D (Fin.tail d) := Nat.le_add_right _ _
    · rw [ite_eq_right (by rw [heq]; exact lt_irrefl _),
        ite_eq_right (by rw [heq]; exact lt_irrefl _)]
      simp only [heq, Nat.add_lt_add_iff_left]; exact ih (Fin.tail d) (Fin.tail r)
    · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]
      simp only [Bool.false_eq_true, false_iff, not_lt]
      calc
        (d 0 : ℕ) * B ^ D + radixDigitVal B D (Fin.tail d)
            ≤ (d 0 : ℕ) * B ^ D + B ^ D := Nat.add_le_add_left hlt_tail_d.le _
        _ = ((d 0 : ℕ) + 1) * B ^ D := by ring
        _ ≤ (r 0 : ℕ) * B ^ D := Nat.mul_le_mul_right _ hgt
        _ ≤ (r 0 : ℕ) * B ^ D + radixDigitVal B D (Fin.tail r) := Nat.le_add_right _ _

/-- Coupling identity: the early-exit sequential comparison loop `radixCompareLoopPMF B hB D d`
has the exact same law on `Bool × ℕ` as evaluating `radixCompareEval d` on `D` i.i.d. uniform
digits from `PMF.iidPMF D (PMF.uniformFin B hB)`. -/
theorem radixCompareLoopPMF_eq_map_iidPMF (B : ℕ) (hB : 1 ≤ B) (D : ℕ) (d : Fin D → Fin B) :
    radixCompareLoopPMF B hB D d =
      (PMF.iidPMF D (PMF.uniformFin B hB)).map (radixCompareEval d) := by
  induction D with
  | zero => rw [radixCompareLoopPMF_zero, PMF.iidPMF_zero, PMF.pure_map, radixCompareEval_zero]
  | succ D ih =>
    rw [radixCompareLoopPMF_succ, radixCompareStepPMF_def, PMF.iidPMF_succ, PMF.map_bind]
    refine congr_arg ((PMF.uniformFin B hB).bind ·) (funext fun r₀ ↦ ?_)
    rw [PMF.map_comp]
    by_cases hlt : r₀ < d 0
    · rw [ite_eq_left hlt]
      have hfn : (radixCompareEval d ∘ Fin.cons r₀) =
          Function.const (Fin D → Fin B) (true, 1) := by
        funext tl; simp [Function.comp_apply, radixCompareEval_cons, ite_eq_left hlt]
      rw [hfn, PMF.map_const]
    · rw [ite_eq_right hlt]
      by_cases hgt : d 0 < r₀
      · rw [ite_eq_left hgt]
        have hfn : (radixCompareEval d ∘ Fin.cons r₀) =
            Function.const (Fin D → Fin B) (false, 1) := by
          funext tl
          simp [Function.comp_apply, radixCompareEval_cons, ite_eq_right hlt, ite_eq_left hgt]
        rw [hfn, PMF.map_const]
      · rw [ite_eq_right hgt, ih (Fin.tail d), PMF.map_comp]
        have hfn : (radixCompareEval d ∘ Fin.cons r₀) =
            (fun p : Bool × ℕ ↦ (p.1, p.2 + 1)) ∘ radixCompareEval (Fin.tail d) := by
          funext tl
          simp [Function.comp_apply, radixCompareEval_cons, ite_eq_right hlt, ite_eq_right hgt]
        rw [hfn]

/-- Worst-case step bound: every outcome `p = (accepted?, stepsUsed)` in the support of
`radixCompareLoopPMF B hB D d` uses at most `D` digit draws. -/
theorem mem_support_radixCompareLoopPMF_steps_le {B : ℕ} {hB : 1 ≤ B} {D : ℕ}
    {d : Fin D → Fin B} {p : Bool × ℕ} (hp : p ∈ (radixCompareLoopPMF B hB D d).support) :
    p.2 ≤ D := by
  induction D generalizing p with
  | zero =>
    rw [radixCompareLoopPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hp; simp [hp]
  | succ D ih =>
    rw [radixCompareLoopPMF_succ, radixCompareStepPMF_def, PMF.mem_support_bind_iff] at hp
    obtain ⟨r, _, hp'⟩ := hp
    by_cases hlt : r < d 0
    · rw [ite_eq_left hlt, PMF.support_pure, Set.mem_singleton_iff] at hp'; simp [hp']
    · rw [ite_eq_right hlt] at hp'
      by_cases hgt : d 0 < r
      · rw [ite_eq_left hgt, PMF.support_pure, Set.mem_singleton_iff] at hp'; simp [hp']
      · rw [ite_eq_right hgt, PMF.mem_support_map_iff] at hp'
        obtain ⟨q, hq, rfl⟩ := hp'; exact Nat.succ_le_succ (ih hq)

/-- Positivity of step count on support when `1 ≤ D` (`D = D' + 1`). -/
theorem one_le_steps_of_mem_support_radixCompareLoopPMF {B : ℕ} {hB : 1 ≤ B} {D : ℕ}
    {d : Fin (D + 1) → Fin B} {p : Bool × ℕ}
    (hp : p ∈ (radixCompareLoopPMF B hB (D + 1) d).support) : 1 ≤ p.2 := by
  rw [radixCompareLoopPMF_succ, radixCompareStepPMF_def, PMF.mem_support_bind_iff] at hp
  obtain ⟨r, _, hp'⟩ := hp
  by_cases hlt : r < d 0
  · rw [ite_eq_left hlt, PMF.support_pure, Set.mem_singleton_iff] at hp'; simp [hp']
  · rw [ite_eq_right hlt] at hp'
    by_cases hgt : d 0 < r
    · rw [ite_eq_left hgt, PMF.support_pure, Set.mem_singleton_iff] at hp'; simp [hp']
    · rw [ite_eq_right hgt, PMF.mem_support_map_iff] at hp'
      obtain ⟨q, _, rfl⟩ := hp'; exact Nat.succ_le_succ (Nat.zero_le q.2)

/-- Exact `ℝ≥0∞` Bernoulli acceptance probability of `radixCompareLoopPMF B hB D d`. -/
theorem map_fst_radixCompareLoopPMF_true_ennreal (B : ℕ) (hB : 1 ≤ B) (D : ℕ)
    (d : Fin D → Fin B) :
    ((radixCompareLoopPMF B hB D d).map Prod.fst) true =
      (radixDigitVal B D d : ℝ≥0∞) / (B : ℝ≥0∞) ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [radixCompareLoopPMF_succ, radixCompareStepPMF_def, PMF.map_bind, PMF.bind_apply]
    have hterm : ∀ r : Fin B,
        PMF.uniformFin B hB r *
          ((if r < d 0 then PMF.pure (true, 1)
            else if d 0 < r then PMF.pure (false, 1)
            else (radixCompareLoopPMF B hB D (Fin.tail d)).map fun p ↦ (p.1, p.2 + 1)).map
              Prod.fst) true =
          (B : ℝ≥0∞)⁻¹ *
            (if r < d 0 then (1 : ℝ≥0∞)
            else if r = d 0 then ((radixDigitVal B D (Fin.tail d) : ℝ≥0∞) / (B : ℝ≥0∞) ^ D)
            else 0) := by
      intro r; rw [PMF.uniformFin_apply]; congr 1
      rcases lt_trichotomy r (d 0) with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_left hlt, PMF.pure_map, PMF.pure_apply]; simp
      · subst heq
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
          ite_eq_left rfl, PMF.map_comp]
        exact ih (Fin.tail d)
      · have hne : r ≠ d 0 := ne_of_gt hgt
        rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt,
          ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hne, PMF.pure_map, PMF.pure_apply]; simp
    simp_rw [hterm, tsum_fintype, ← Finset.mul_sum]
    have hsplit : ∀ r : Fin B,
        (if r < d 0 then (1 : ℝ≥0∞)
        else if r = d 0 then (radixDigitVal B D (Fin.tail d) : ℝ≥0∞) / (B : ℝ≥0∞) ^ D
        else 0) =
          (if r < d 0 then (1 : ℝ≥0∞) else 0) +
            (if r = d 0 then (radixDigitVal B D (Fin.tail d) : ℝ≥0∞) / (B : ℝ≥0∞) ^ D else 0) := by
      intro r
      rcases lt_trichotomy r (d 0) with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt]
      · simp [heq]
      · simp [not_lt.mpr hgt.le, ne_of_gt hgt]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hlt_sum : ∑ r : Fin B, (if r < d 0 then (1 : ℝ≥0∞) else 0) = ((d 0 : ℕ) : ℝ≥0∞) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun r : Fin B ↦ r < d 0).card = (d 0 : ℕ) := by
        have hbij : (Finset.univ.filter fun r : Fin B ↦ r < d 0).card =
            (Finset.univ : Finset (Fin (d 0 : ℕ))).card :=
          Finset.card_bij (fun r hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
            (fun j _ ↦ ⟨Fin.castLE (d 0).isLt.le j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        rw [hbij, Finset.card_fin]
      rw [hcard]
    have heq_sum : ∑ r : Fin B,
        (if r = d 0 then (radixDigitVal B D (Fin.tail d) : ℝ≥0∞) / (B : ℝ≥0∞) ^ D else 0) =
        (radixDigitVal B D (Fin.tail d) : ℝ≥0∞) / (B : ℝ≥0∞) ^ D := by simp
    rw [hlt_sum, heq_sum, radixDigitVal_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hBtop : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
    have hpow0 : (B : ℝ≥0∞) ^ D ≠ 0 := pow_ne_zero D hB0
    have hpowtop : (B : ℝ≥0∞) ^ D ≠ ⊤ := ENNReal.pow_ne_top hBtop
    rw [pow_succ', mul_comm ((B : ℝ≥0∞)⁻¹), ← div_eq_mul_inv,
      ENNReal.div_eq_div_iff (mul_ne_zero hB0 hpow0) (ENNReal.mul_ne_top hBtop hpowtop) hB0 hBtop,
      mul_add]
    conv_lhs =>
      rhs; rw [mul_assoc, mul_comm ((B : ℝ≥0∞) ^ D), ENNReal.div_mul_cancel hpow0 hpowtop]
    ring

/-- Exact Bernoulli correctness: `radixCompareLoopPMF B hB D d` outputs `true` with probability
`ENNReal.ofReal ((radixDigitVal B D d : ℝ) / (B : ℝ) ^ D)`. -/
theorem map_fst_radixCompareLoopPMF_true (B : ℕ) (hB : 1 ≤ B) (D : ℕ) (d : Fin D → Fin B) :
    ((radixCompareLoopPMF B hB D d).map Prod.fst) true =
      ENNReal.ofReal ((radixDigitVal B D d : ℝ) / (B : ℝ) ^ D) := by
  have hBpos : (0 : ℝ) < (B : ℝ) ^ D := by positivity
  rw [map_fst_radixCompareLoopPMF_true_ennreal, ENNReal.ofReal_div_of_pos hBpos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg B), ENNReal.ofReal_natCast]

/-- Real-valued acceptance probability of `radixCompareLoopPMF B hB D d`. -/
theorem toReal_map_fst_radixCompareLoopPMF_true (B : ℕ) (hB : 1 ≤ B) (D : ℕ)
    (d : Fin D → Fin B) :
    (((radixCompareLoopPMF B hB D d).map Prod.fst) true).toReal =
      (radixDigitVal B D d : ℝ) / (B : ℝ) ^ D := by
  have hBpos : (0 : ℝ) < (B : ℝ) ^ D := by positivity
  rw [map_fst_radixCompareLoopPMF_true,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hBpos.le)]

/-- Exact `ℝ≥0∞` rejection probability of `radixCompareLoopPMF B hB D d`. -/
theorem map_fst_radixCompareLoopPMF_false_ennreal (B : ℕ) (hB : 1 ≤ B) (D : ℕ)
    (d : Fin D → Fin B) :
    ((radixCompareLoopPMF B hB D d).map Prod.fst) false =
      1 - (radixDigitVal B D d : ℝ≥0∞) / (B : ℝ≥0∞) ^ D := by
  have htot : ((radixCompareLoopPMF B hB D d).map Prod.fst) false +
      ((radixCompareLoopPMF B hB D d).map Prod.fst) true = 1 := by
    have hsum := ((radixCompareLoopPMF B hB D d).map Prod.fst).tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool, add_comm] at hsum
  rw [← map_fst_radixCompareLoopPMF_true_ennreal B hB D d]
  exact ENNReal.eq_sub_of_add_eq
    (((radixCompareLoopPMF B hB D d).map Prod.fst).apply_ne_top true) htot

private lemma tsum_steps_eq_sum_range (ν : PMF (Bool × ℕ)) (D : ℕ)
    (hsupp : ∀ p ∈ ν.support, p.2 ≤ D) :
    ∑' p : Bool × ℕ, (ν p).toReal * (p.2 : ℝ) =
      ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (D + 1), (ν p).toReal * (p.2 : ℝ) := by
  refine tsum_eq_sum fun p hp ↦ ?_
  by_cases hmem : p ∈ ν.support
  · exact absurd (Finset.mem_product.mpr ⟨Finset.mem_univ p.1,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp p hmem))⟩) hp
  · rw [(ν.apply_eq_zero_iff p).mpr hmem, ENNReal.toReal_zero, zero_mul]

private lemma tsum_toReal_mul_bind_fintype {ι : Type*} [Fintype ι] (μ : PMF ι)
    (K : ι → PMF (Bool × ℕ)) (M : ℕ) (hK : ∀ i, ∀ p ∈ (K i).support, p.2 ≤ M) :
    ∑' p : Bool × ℕ, ((μ.bind K) p).toReal * (p.2 : ℝ) =
      ∑ i : ι, (μ i).toReal * ∑' p : Bool × ℕ, (K i p).toReal * (p.2 : ℝ) := by
  let S : Finset (Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ Finset.range (M + 1)
  have hbind_supp : ∀ p ∈ (μ.bind K).support, p.2 ≤ M := by
    intro p hp; rw [PMF.mem_support_bind_iff] at hp; obtain ⟨i, _, hpi⟩ := hp; exact hK i p hpi
  rw [tsum_steps_eq_sum_range _ M hbind_supp]
  have hpt : ∀ p ∈ S, ((μ.bind K) p).toReal = ∑ i : ι, (μ i).toReal * (K i p).toReal := by
    intro p _
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_mul
    · intro i _; exact ENNReal.mul_ne_top (μ.apply_ne_top i) ((K i).apply_ne_top p)
  calc
    ∑ p ∈ S, ((μ.bind K) p).toReal * (p.2 : ℝ)
        = ∑ p ∈ S, ∑ i : ι, (μ i).toReal * ((K i p).toReal * (p.2 : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [hpt p hp, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i : ι, (μ i).toReal * ∑ p ∈ S, (K i p).toReal * (p.2 : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : ι, (μ i).toReal * ∑' p : Bool × ℕ, (K i p).toReal * (p.2 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [tsum_steps_eq_sum_range (K i) M (hK i)]

private lemma map_succ_apply_zero (ν : PMF (Bool × ℕ)) (b : Bool) :
    (ν.map fun q ↦ (q.1, q.2 + 1)) (b, 0) = 0 := by
  classical rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun q ↦ by simp

private lemma map_succ_apply_succ (ν : PMF (Bool × ℕ)) (b : Bool) (n : ℕ) :
    (ν.map fun q ↦ (q.1, q.2 + 1)) (b, n + 1) = ν (b, n) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (b, n)]
  · simp
  · intro q hq; split_ifs with heq
    · exfalso; apply hq; ext <;> simp_all
    · rfl

private lemma tsum_steps_map_succ (ν : PMF (Bool × ℕ)) (D : ℕ)
    (hsupp : ∀ p ∈ ν.support, p.2 ≤ D) :
    ∑' p : Bool × ℕ, ((ν.map fun q ↦ (q.1, q.2 + 1)) p).toReal * (p.2 : ℝ) =
      (∑' q : Bool × ℕ, (ν q).toReal * (q.2 : ℝ)) + 1 := by
  have hsupp_map : ∀ p ∈ (ν.map fun q ↦ (q.1, q.2 + 1)).support, p.2 ≤ D + 1 := by
    intro p hp; rw [PMF.mem_support_map_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp; exact Nat.succ_le_succ (hsupp q hq)
  have hsum_one : ∑ b : Bool, ∑ n ∈ Finset.range (D + 1), (ν (b, n)).toReal = 1 := by
    have hts : ∑' q : Bool × ℕ, (ν q).toReal =
        ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (D + 1), (ν q).toReal := by
      refine tsum_eq_sum fun q hq ↦ ?_
      by_cases hmem : q ∈ ν.support
      · exact absurd (Finset.mem_product.mpr ⟨Finset.mem_univ q.1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp q hmem))⟩) hq
      · rw [(ν.apply_eq_zero_iff q).mpr hmem, ENNReal.toReal_zero]
    rw [Finset.sum_product] at hts
    rw [← hts, ← ENNReal.tsum_toReal_eq (fun q ↦ ν.apply_ne_top q), ν.tsum_coe, ENNReal.toReal_one]
  rw [tsum_steps_eq_sum_range _ (D + 1) hsupp_map, tsum_steps_eq_sum_range ν D hsupp,
    Finset.sum_product, Finset.sum_product]
  have hinner : ∀ b : Bool,
      ∑ n ∈ Finset.range (D + 2),
        ((ν.map fun q ↦ (q.1, q.2 + 1)) (b, n)).toReal * (n : ℝ) =
      ∑ n ∈ Finset.range (D + 1), (ν (b, n)).toReal * ((n + 1 : ℕ) : ℝ) := by
    intro b
    rw [Finset.sum_range_succ', map_succ_apply_zero, ENNReal.toReal_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_succ_apply_succ]
  simp_rw [hinner]
  calc
    ∑ b : Bool, ∑ n ∈ Finset.range (D + 1), (ν (b, n)).toReal * ((n + 1 : ℕ) : ℝ)
        = ∑ b : Bool, ∑ n ∈ Finset.range (D + 1),
            ((ν (b, n)).toReal * (n : ℝ) + (ν (b, n)).toReal) := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          push_cast; ring
    _ = (∑ b : Bool, ∑ n ∈ Finset.range (D + 1), (ν (b, n)).toReal * (n : ℝ)) + 1 := by
          simp_rw [Finset.sum_add_distrib, hsum_one]

/-- Exact expected step count of `radixCompareLoopPMF B hB D d`: equals the truncated geometric
series `∑ k ∈ Finset.range D, (1 : ℝ) / (B : ℝ) ^ k`. -/
theorem tsum_steps_radixCompareLoopPMF (B : ℕ) (hB : 1 ≤ B) (D : ℕ) (d : Fin D → Fin B) :
    ∑' p : Bool × ℕ, ((radixCompareLoopPMF B hB D d p).toReal) * (p.2 : ℝ) =
      ∑ k ∈ Finset.range D, (1 : ℝ) / (B : ℝ) ^ k := by
  induction D with
  | zero =>
    rw [tsum_steps_eq_sum_range _ 0 (fun _ hp ↦ mem_support_radixCompareLoopPMF_steps_le hp)]
    simp [Finset.product_singleton]
  | succ D ih =>
    have hsupp_tail : ∀ p ∈ (radixCompareLoopPMF B hB D (Fin.tail d)).support, p.2 ≤ D :=
      fun _ hp ↦ mem_support_radixCompareLoopPMF_steps_le hp
    let K : Fin B → PMF (Bool × ℕ) := fun r ↦
      if r < d 0 then PMF.pure (true, 1)
      else if d 0 < r then PMF.pure (false, 1)
      else (radixCompareLoopPMF B hB D (Fin.tail d)).map fun p ↦ (p.1, p.2 + 1)
    have hK_supp : ∀ r, ∀ p ∈ (K r).support, p.2 ≤ D + 1 := by
      intro r p hp; dsimp [K] at hp; split_ifs at hp
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hp; simp [hp]
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hp; simp [hp]
      · rw [PMF.mem_support_map_iff] at hp
        obtain ⟨q, hq, rfl⟩ := hp; exact Nat.succ_le_succ (hsupp_tail q hq)
    have hK_exp : ∀ r : Fin B,
        ∑' p : Bool × ℕ, (K r p).toReal * (p.2 : ℝ) =
          1 + if r = d 0 then
            ∑' q : Bool × ℕ, ((radixCompareLoopPMF B hB D (Fin.tail d) q).toReal) * (q.2 : ℝ)
          else 0 := by
      intro r; dsimp [K]
      rcases lt_trichotomy r (d 0) with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_right (ne_of_lt hlt), tsum_eq_single (true, 1)]
        · simp
        · intro p hp; simp [hp]
      · subst heq
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
          tsum_steps_map_succ _ D hsupp_tail, add_comm]
      · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, ite_eq_right (ne_of_gt hgt),
          tsum_eq_single (false, 1)]
        · simp
        · intro p hp; simp [hp]
    rw [radixCompareLoopPMF_succ, radixCompareStepPMF_def,
      tsum_toReal_mul_bind_fintype (PMF.uniformFin B hB) K (D + 1) hK_supp]
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      ∑ r : Fin B, (PMF.uniformFin B hB r).toReal * ∑' p : Bool × ℕ, (K r p).toReal * (p.2 : ℝ)
          = ∑ r : Fin B, (B : ℝ)⁻¹ *
              (1 + if r = d 0 then ∑ k ∈ Finset.range D, (1 : ℝ) / (B : ℝ) ^ k else 0) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [PMF.uniformFin_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hK_exp r,
              ih (Fin.tail d)]
      _ = (∑ _r : Fin B, (B : ℝ)⁻¹) +
            ∑ r : Fin B,
              (if r = d 0 then (B : ℝ)⁻¹ * ∑ k ∈ Finset.range D, (1 : ℝ) / (B : ℝ) ^ k else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      _ = 1 + (B : ℝ)⁻¹ * ∑ k ∈ Finset.range D, (1 : ℝ) / (B : ℝ) ^ k := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hBne]; simp
      _ = 1 + ∑ k ∈ Finset.range D, (1 : ℝ) / (B : ℝ) ^ (k + 1) := by
            rw [Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', one_div, one_div, mul_inv]
      _ = ∑ k ∈ Finset.range (D + 1), (1 : ℝ) / (B : ℝ) ^ k := by
            rw [Finset.sum_range_succ', pow_zero, div_one, add_comm]

/-- Geometric upper bound on the expected step count of `radixCompareLoopPMF B hB D d` for any
radix `B ≥ 2`: `∑' p, (radixCompareLoopPMF B hB D d p).toReal * p.2 ≤ B / (B - 1)`. -/
theorem tsum_steps_radixCompareLoopPMF_le {B : ℕ} (hB2 : 2 ≤ B) (D : ℕ) (d : Fin D → Fin B) :
    ∑' p : Bool × ℕ, ((radixCompareLoopPMF B (by omega) D d p).toReal) * (p.2 : ℝ) ≤
      (B : ℝ) / ((B : ℝ) - 1) := by
  rw [tsum_steps_radixCompareLoopPMF B (by omega) D d]
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < (B : ℝ) := zero_lt_one.trans hB1
  have hq0 : (0 : ℝ) ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hB0.le
  have hq1 : (B : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB1
  have h1q : 0 < 1 - (B : ℝ)⁻¹ := sub_pos.mpr hq1
  have hrew : ∑ k ∈ Finset.range D, (1 : ℝ) / (B : ℝ) ^ k =
      ∑ k ∈ Finset.range D, ((B : ℝ)⁻¹) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [one_div, inv_pow]
  rw [hrew, geom_sum_eq hq1.ne, ← neg_sub 1 ((B : ℝ)⁻¹ ^ D), ← neg_sub 1 (B : ℝ)⁻¹, neg_div_neg_eq]
  have hdiv : (1 - (B : ℝ)⁻¹ ^ D) / (1 - (B : ℝ)⁻¹) ≤ 1 / (1 - (B : ℝ)⁻¹) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 D)) h1q.le
  have hfrac : 1 / (1 - (B : ℝ)⁻¹) = (B : ℝ) / ((B : ℝ) - 1) := by
    field_simp [hB0.ne', (sub_pos.mpr hB1).ne']
  exact hdiv.trans_eq hfrac

/-- Universal constant bound: for any radix `B ≥ 2` and any digit horizon `D`, the expected step
count of `radixCompareLoopPMF B hB D d` is at most `2`. -/
theorem tsum_steps_radixCompareLoopPMF_le_two {B : ℕ} (hB2 : 2 ≤ B) (D : ℕ)
    (d : Fin D → Fin B) :
    ∑' p : Bool × ℕ, ((radixCompareLoopPMF B (by omega) D d p).toReal) * (p.2 : ℝ) ≤ 2 := by
  have hB2R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
  have hBsub : (0 : ℝ) < (B : ℝ) - 1 := by linarith
  refine (tsum_steps_radixCompareLoopPMF_le hB2 D d).trans ?_
  rw [div_le_iff₀ hBsub]; linarith

end RadixCompareLoop

section DyadicFractional

/-- The `k`-th radix-`2 ^ b` fractional digit of the dyadic rational `m * 2 ^ g` after `k + 1`
base-`2 ^ b` shifts, reduced via Euclidean modulo `2 ^ b` so that negative integers `m` match
`Int.fract ((m : ℝ) * 2 ^ g)` exactly. -/
noncomputable def dyadicFractDigit (b : ℕ) (m g : ℤ) (D : ℕ) (k : Fin D) : Fin (2 ^ b) :=
  ⟨((Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)))) %
      ((2 ^ b : ℕ) : ℤ)).toNat, by
    have hpos : (0 : ℤ) < ((2 ^ b : ℕ) : ℤ) := by positivity
    have hlt := Int.emod_lt_of_pos
      (Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)))) hpos
    omega⟩

/-- Unfolding formula for `ProbabilityTheory.dyadicFractDigit`. -/
lemma dyadicFractDigit_def (b : ℕ) (m g : ℤ) (D : ℕ) (k : Fin D) :
    (dyadicFractDigit b m g D k : ℕ) =
      ((Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)))) %
        ((2 ^ b : ℕ) : ℤ)).toNat := rfl

/-- When `0 ≤ m`, `dyadicFractDigit` simplifies to `(Int.floor ...).toNat % 2 ^ b`. -/
lemma dyadicFractDigit_eq_toNat_mod (b : ℕ) {m : ℤ} (hm : 0 ≤ m) (g : ℤ) (D : ℕ) (k : Fin D) :
    (dyadicFractDigit b m g D k : ℕ) =
      (Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)))).toNat % 2 ^ b := by
  have hnonneg : 0 ≤ Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ))) :=
    Int.floor_nonneg.mpr (mul_nonneg (Int.cast_nonneg hm) (by positivity))
  rw [dyadicFractDigit_def]
  set z := Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)))
  have hmod : z % ((2 ^ b : ℕ) : ℤ) = ((z.toNat % 2 ^ b : ℕ) : ℤ) := by
    conv_lhs => rw [← Int.toNat_of_nonneg hnonneg]
    exact Int.natCast_emod z.toNat (2 ^ b)
  rw [hmod, Int.toNat_natCast]

/-- Minimal positive number of radix-`2 ^ b` digits required to represent `Int.fract (m * 2 ^ g)`
exactly without truncation error when `1 ≤ b`. -/
def dyadicMinDigits (b : ℕ) (g : ℤ) : ℕ :=
  max 1 (((-g).toNat + b - 1) / b)

/-- `dyadicMinDigits b g` is always at least `1`. -/
lemma one_le_dyadicMinDigits (b : ℕ) (g : ℤ) : 1 ≤ dyadicMinDigits b g := le_max_left _ _

/-- For `1 ≤ b`, `dyadicMinDigits b g` satisfies `0 ≤ g + (dyadicMinDigits b g * b : ℕ)`. -/
lemma le_add_dyadicMinDigits_mul {b : ℕ} (hb : 1 ≤ b) (g : ℤ) :
    0 ≤ g + ((dyadicMinDigits b g * b : ℕ) : ℤ) := by
  have hceil : (-g).toNat ≤ (((-g).toNat + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod ((-g).toNat + b - 1) b
    have hrem : ((-g).toNat + b - 1) % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hb)
    have hmul : (((-g).toNat + b - 1) / b) * b = b * (((-g).toNat + b - 1) / b) := mul_comm _ _
    omega
  have hnat : (-g).toNat ≤ dyadicMinDigits b g * b :=
    hceil.trans (Nat.mul_le_mul_right b (le_max_right _ _))
  omega

/-- Exact dyadic representation: for any `b : ℕ`, `m g : ℤ`, and any digit length `D : ℕ`
satisfying `0 ≤ g + ((D * b : ℕ) : ℤ)`, the radix-`2 ^ b` fractional evaluation of
`dyadicFractDigit b m g D` equals `Int.fract ((m : ℝ) * (2 : ℝ) ^ g)`. -/
theorem radixFracEval_dyadicFractDigit (b : ℕ) (m g : ℤ) (D : ℕ)
    (hg : 0 ≤ g + ((D * b : ℕ) : ℤ)) :
    radixFracEval (2 ^ b) D (dyadicFractDigit b m g D) = Int.fract ((m : ℝ) * (2 : ℝ) ^ g) := by
  let x : ℝ := (m : ℝ) * (2 : ℝ) ^ g
  let B : ℕ := 2 ^ b
  have hB1 : 1 ≤ B := Nat.one_le_pow b 2 (by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) ^ D := by positivity
  let e : ℕ := (g + ((D * b : ℕ) : ℤ)).toNat
  have he : (e : ℤ) = g + ((D * b : ℕ) : ℤ) := Int.toNat_of_nonneg hg
  have hx_mul : x * (B : ℝ) ^ D = (m : ℝ) * (2 : ℝ) ^ e := by
    dsimp [x, B]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have hpow_mul : ((2 ^ b : ℕ) : ℝ) ^ D = (2 : ℝ) ^ ((D * b : ℕ) : ℤ) := by
      norm_cast; rw [← pow_mul, mul_comm b D]
    rw [hpow_mul, mul_assoc, ← zpow_add₀ h2, ← he, zpow_natCast]
  let H : ℤ := m * ((2 ^ e : ℕ) : ℤ) - Int.floor x * ((B ^ D : ℕ) : ℤ)
  have hH_real : (H : ℝ) = Int.fract x * (B : ℝ) ^ D := by
    have hfl' : x * (B : ℝ) ^ D = (Int.floor x : ℝ) * (B : ℝ) ^ D + Int.fract x * (B : ℝ) ^ D := by
      rw [← add_mul, Int.floor_add_fract]
    dsimp [H]; push_cast; linarith [hx_mul, hfl']
  have hH_nonneg : 0 ≤ H :=
    Int.cast_nonneg_iff.mp (by rw [hH_real]; exact mul_nonneg (Int.fract_nonneg x) hBpos.le)
  have hH_lt : H < ((B ^ D : ℕ) : ℤ) := by
    have hltR : (H : ℝ) < ((B ^ D : ℕ) : ℝ) := by
      rw [hH_real]; have hfr : Int.fract x < 1 := Int.fract_lt_one x; push_cast; nlinarith
    exact Int.cast_lt.mp hltR
  let h : ℕ := H.toNat
  have hh_cast : (h : ℤ) = H := Int.toNat_of_nonneg hH_nonneg
  have hh_lt : h < B ^ D := by omega
  have hfract_eq : Int.fract x = (h : ℝ) / (B : ℝ) ^ D := by
    rw [eq_div_iff hBpos.ne', ← hH_real, ← hh_cast]; norm_cast
  have hdig : dyadicFractDigit b m g D = radixDigits B hB1 D h := by
    ext k
    rw [dyadicFractDigit_def, radixDigits_apply]
    have hpow_split : (B : ℝ) ^ D = (B : ℝ) ^ (k.val + 1) * (B : ℝ) ^ (D - 1 - k.val) := by
      have hkD : D = (k.val + 1) + (D - 1 - k.val) := by omega
      conv_lhs => rw [hkD, pow_add]
    have hxk : (m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)) =
        ((Int.floor x * ((B ^ (k.val + 1) : ℕ) : ℤ) : ℤ) : ℝ) +
          (h : ℝ) / (B : ℝ) ^ (D - 1 - k.val) := by
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      have hleft : (m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)) =
          x * (B : ℝ) ^ (k.val + 1) := by
        dsimp [x, B]
        rw [zpow_add₀ h2, ← mul_assoc]
        congr 1
        rw [show ((k.val : ℤ) + 1) * (b : ℤ) = (((k.val + 1) * b : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm b (k.val + 1)]
      have hx_decomp : x = (Int.floor x : ℝ) + (h : ℝ) / (B : ℝ) ^ D := by
        rw [← hfract_eq, Int.floor_add_fract]
      have hBstep_ne : (B : ℝ) ^ (k.val + 1) ≠ 0 := by positivity
      have hBrem_ne : (B : ℝ) ^ (D - 1 - k.val) ≠ 0 := by positivity
      conv_lhs => rw [hleft, hx_decomp]
      rw [add_mul, hpow_split]; push_cast; congr 1
      field_simp [hBstep_ne, hBrem_ne]
    have hfl_k : Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ))) =
        Int.floor x * ((B ^ (k.val + 1) : ℕ) : ℤ) +
          ((h / B ^ (D - 1 - k.val) : ℕ) : ℤ) := by
      rw [hxk, Int.floor_intCast_add]; congr 1
      have hdiv_fl : Int.floor ((h : ℝ) / (B : ℝ) ^ (D - 1 - k.val)) =
          ⌊(h : ℝ)⌋ / ((B ^ (D - 1 - k.val) : ℕ) : ℤ) := by
        simpa [Nat.cast_pow] using Int.floor_div_natCast (h : ℝ) (B ^ (D - 1 - k.val))
      rw [hdiv_fl, Int.floor_natCast]
      exact (Int.natCast_ediv h (B ^ (D - 1 - k.val))).symm
    have hpow_eq : Int.floor x * ((B ^ (k.val + 1) : ℕ) : ℤ) =
        ((B : ℕ) : ℤ) * (Int.floor x * ((B ^ k.val : ℕ) : ℤ)) := by
      rw [pow_succ']; push_cast; ring
    have hmod_z : Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ))) %
        ((B : ℕ) : ℤ) = (((h / B ^ (D - 1 - k.val)) % B : ℕ) : ℤ) := by
      rw [hfl_k, hpow_eq, add_comm, Int.add_mul_emod_self_left, Int.natCast_emod]
    rw [hmod_z, Int.toNat_natCast]
  rw [radixFracEval_def, hdig, radixDigitVal_radixDigits B hB1 D h hh_lt, hfract_eq]

/-- Nonnegative specialization matching `(Int.floor ...).toNat % 2 ^ b` digit extraction. -/
theorem radixFracEval_dyadicFractDigit_of_nonneg (b : ℕ) {m : ℤ} (hm : 0 ≤ m) (g : ℤ) (D : ℕ)
    (hg : 0 ≤ g + ((D * b : ℕ) : ℤ)) :
    (radixDigitVal (2 ^ b) D (fun k : Fin D ↦
      ⟨(Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)))).toNat % 2 ^ b,
        Nat.mod_lt _ (Nat.two_pow_pos b)⟩) : ℝ) / ((2 ^ b : ℕ) : ℝ) ^ D =
      Int.fract ((m : ℝ) * (2 : ℝ) ^ g) := by
  have hfun : (fun k : Fin D ↦
      (⟨(Int.floor ((m : ℝ) * (2 : ℝ) ^ (g + (((k.val + 1) * b : ℕ) : ℤ)))).toNat % 2 ^ b,
        Nat.mod_lt _ (Nat.two_pow_pos b)⟩ : Fin (2 ^ b))) = dyadicFractDigit b m g D := by
    ext k; exact (dyadicFractDigit_eq_toNat_mod b hm g D k).symm
  rw [hfun]; exact radixFracEval_dyadicFractDigit b m g D hg

/-- End-to-end Bernoulli correctness for dyadic rationals: running `radixCompareLoopPMF` with
radix `2 ^ b` on `dyadicFractDigit b m g D` accepts with exact probability
`ENNReal.ofReal (Int.fract ((m : ℝ) * (2 : ℝ) ^ g))`. -/
theorem map_fst_radixCompareLoopPMF_dyadicFractDigit (b : ℕ) (m g : ℤ) (D : ℕ)
    (hg : 0 ≤ g + ((D * b : ℕ) : ℤ)) :
    ((radixCompareLoopPMF (2 ^ b) (Nat.one_le_pow b 2 (by omega)) D
      (dyadicFractDigit b m g D)).map Prod.fst) true =
      ENNReal.ofReal (Int.fract ((m : ℝ) * (2 : ℝ) ^ g)) := by
  rw [map_fst_radixCompareLoopPMF_true, ← radixFracEval_def,
    radixFracEval_dyadicFractDigit b m g D hg]

end DyadicFractional

end ProbabilityTheory

section Witnesses

namespace PMF

private noncomputable def biasedRetryWitnessPMF : PMF (Option (Fin 2)) :=
  PMF.ofFintype (fun x : Option (Fin 2) ↦
    match x with
    | some 0 => ENNReal.ofReal (1 / 3)
    | some 1 => ENNReal.ofReal (1 / 6)
    | none => ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_option, Fin.sum_univ_two,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Concrete `Fin 2` biased geometric retry witness: a trial distribution with masses
`(1 / 3, 1 / 6, 1 / 2)` on `(some 0, some 1, none)` yields `retryPMF μ = (2 / 3, 1 / 3)`. -/
theorem exists_biased_retryPMF_witness :
    ∃ (μ : PMF (Option (Fin 2))) (hacc : μ none < 1),
      μ (some 0) = 3⁻¹ ∧ μ (some 1) = 6⁻¹ ∧ μ none = 2⁻¹ ∧
        (retryPMF μ hacc 0).toReal = 2 / 3 ∧ (retryPMF μ hacc 1).toReal = 1 / 3 := by
  have h0 : biasedRetryWitnessPMF (some 0) = (3 : ℝ≥0∞)⁻¹ := by
    change ENNReal.ofReal (1 / 3) = 3⁻¹
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h1 : biasedRetryWitnessPMF (some 1) = (6 : ℝ≥0∞)⁻¹ := by
    change ENNReal.ofReal (1 / 6) = 6⁻¹
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hn : biasedRetryWitnessPMF none = (2 : ℝ≥0∞)⁻¹ := by
    change ENNReal.ofReal (1 / 2) = 2⁻¹
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hacc : biasedRetryWitnessPMF none < 1 := by rw [hn]; norm_num
  refine ⟨biasedRetryWitnessPMF, hacc, h0, h1, hn, ?_, ?_⟩
  · rw [retryPMF_toReal_apply, h0, hn]; norm_num
  · rw [retryPMF_toReal_apply, h1, hn]; norm_num

private noncomputable def uniformFinTwoTargetPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private noncomputable def threeQuartersFinTwoPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun a : Fin 2 ↦
      if a = 0 then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4))
    (by
      rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Combined rejection-sampling and radix-comparison witness on `Fin 2`: drawing `a` uniformly from
`Fin 2` and accepting with `ProbabilityTheory.radixCompareLoopPMF 4 _ 1` using digits `![3]` at
`0` and `![1]` at `1` realizes the `(3 / 4, 1 / 4)` target distribution under `PMF.retryPMF`. -/
theorem exists_rejection_radix_witness :
    ∃ (q ν : PMF (Fin 2)) (acc : Fin 2 → PMF Bool)
      (hacc : rejectionTrialPMF q acc none < 1),
      retryPMF (rejectionTrialPMF q acc) hacc = ν ∧
        (ν 0).toReal = 3 / 4 ∧ (ν 1).toReal = 1 / 4 := by
  let d : Fin 2 → Fin 1 → Fin 4 := fun a ↦ if a = 0 then ![3] else ![1]
  let acc : Fin 2 → PMF Bool := fun a ↦
    (ProbabilityTheory.radixCompareLoopPMF 4 (by omega) 1 (d a)).map Prod.fst
  have hacc0 : acc 0 true = ENNReal.ofReal (3 / 4) := by
    dsimp [acc, d]; rw [ProbabilityTheory.map_fst_radixCompareLoopPMF_true]
    simp [ProbabilityTheory.radixDigitVal]
  have hacc1 : acc 1 true = ENNReal.ofReal (1 / 4) := by
    dsimp [acc, d]; rw [ProbabilityTheory.map_fst_radixCompareLoopPMF_true]
    simp [ProbabilityTheory.radixDigitVal]
  have hrel : ∀ a : Fin 2, uniformFinTwoTargetPMF a * acc a true =
      (2 : ℝ≥0∞)⁻¹ * threeQuartersFinTwoPMF a := by
    intro a
    fin_cases a
    · simp [uniformFinTwoTargetPMF, threeQuartersFinTwoPMF, hacc0]
    · simp [uniformFinTwoTargetPMF, threeQuartersFinTwoPMF, hacc1]
  obtain ⟨hacc, hretry⟩ := retryPMF_rejectionTrialPMF_eq_target uniformFinTwoTargetPMF
    threeQuartersFinTwoPMF acc (by norm_num) (by norm_num) hrel
  refine ⟨uniformFinTwoTargetPMF, threeQuartersFinTwoPMF, acc, hacc, hretry, ?_, ?_⟩
  · change (ENNReal.ofReal (3 / 4)).toReal = 3 / 4
    exact ENNReal.toReal_ofReal (by norm_num)
  · change (ENNReal.ofReal (1 / 4)).toReal = 1 / 4
    exact ENNReal.toReal_ofReal (by norm_num)

end PMF

namespace ProbabilityTheory

/-- Concrete base-`4`, two-digit radix comparison witness: `d = ![2, 1]` evaluates to `9 / 16`,
gives exact acceptance probability `9 / 16` under `radixCompareLoopPMF 4 _ 2 d`, expected step
count `5 / 4 ≤ 4 / 3 ≤ 2`, and worst-case step count at most `2` on support. -/
theorem exists_radixCompareLoopPMF_four_witness :
    ∃ (d : Fin 2 → Fin 4),
      radixDigitVal 4 2 d = 9 ∧
        ((radixCompareLoopPMF 4 (by omega) 2 d).map Prod.fst) true = ENNReal.ofReal (9 / 16) ∧
        (((radixCompareLoopPMF 4 (by omega) 2 d).map Prod.fst) true).toReal = 9 / 16 ∧
        (∑' p : Bool × ℕ, ((radixCompareLoopPMF 4 (by omega) 2 d p).toReal) * (p.2 : ℝ)) =
          5 / 4 ∧
        (∀ p ∈ (radixCompareLoopPMF 4 (by omega) 2 d).support, p.2 ≤ 2) := by
  let d : Fin 2 → Fin 4 := ![2, 1]
  have hval : radixDigitVal 4 2 d = 9 := by simp [radixDigitVal, Fin.sum_univ_two, d]
  refine ⟨d, hval, ?_, ?_, ?_, fun _ hp ↦ mem_support_radixCompareLoopPMF_steps_le hp⟩
  · rw [map_fst_radixCompareLoopPMF_true, hval]; norm_num
  · rw [toReal_map_fst_radixCompareLoopPMF_true, hval]; norm_num
  · rw [tsum_steps_radixCompareLoopPMF, Finset.sum_range_succ, Finset.sum_range_one]; norm_num

/-- Concrete negative dyadic rational witness: `m = -1`, `g = -2`, `b = 1`, `D = 2` satisfies
`radixFracEval 2 2 (dyadicFractDigit 1 (-1) (-2) 2) = 3 / 4 = Int.fract ((-1 : ℝ) * 2 ^ (-2))`. -/
theorem exists_dyadicFract_neg_witness :
    radixFracEval 2 2 (dyadicFractDigit 1 (-1) (-2) 2) = 3 / 4 ∧
      radixFracEval 2 2 (dyadicFractDigit 1 (-1) (-2) 2) =
        Int.fract ((-1 : ℝ) * (2 : ℝ) ^ (-2 : ℤ)) := by
  have heq : radixFracEval 2 2 (dyadicFractDigit 1 (-1) (-2) 2) =
      Int.fract ((-1 : ℝ) * (2 : ℝ) ^ (-2 : ℤ)) := by
    simpa [pow_one] using radixFracEval_dyadicFractDigit 1 (-1) (-2) 2 (by norm_num)
  have hfr : Int.fract ((-1 : ℝ) * (2 : ℝ) ^ (-2 : ℤ)) = 3 / 4 := by
    have hval : (-1 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) = -(1 / 4 : ℝ) := by norm_num
    rw [hval, Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
  exact ⟨heq.trans hfr, heq⟩

end ProbabilityTheory

end Witnesses
