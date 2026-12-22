module

public import PaperLib.Probability.MonteCarlo.DiscreteRejection.Basic
public import PaperLib.Probability.MonteCarlo.RejectionSampling

/-!
# Stopped Trace Law and Wald Cost Identities for Geometric Retry Sampling

This module models full stopped execution traces of unbounded geometric retry sampling over an
arbitrary round state space `β : Type*` without finiteness or countability assumptions, and derives
exact Wald-type cost identities, event-entry bounds, and two-stage subroutine cost theorems in the
`PMF` and `ProbabilityTheory` namespaces:

1. **Stopped execution traces (`PMF.RetryTrace`, `PMF.retryTracePMF`)**:
   - `PMF.RetryTrace β := Σ k : ℕ, (Fin k → β) × β` represents `k` rejected rounds followed by one
     accepting round (`PMF.traceLength t = t.1 + 1`, `PMF.traceAccept t = t.2.2`).
   - `PMF.traceCost cost t` sums an arbitrary per-round nonnegative cost `cost : β → ℝ` over all
     `t.1 + 1` rounds, and `PMF.traceEventCount S t` counts entries into `S : Set β` across both
     rejected and accepted rounds.
   - `PMF.geometricPMF` constructs the geometric `PMF` on `ℕ` for `0 < p ≤ 1` and bridges via
     `PMF.toMeasure` to `ProbabilityTheory.geometricMeasure`.
   - `PMF.retryTracePMF round decode hacc` samples the failure count geometrically, draws `k`
     i.i.d. failing rounds via `PMF.iidPMF` conditioned on `{b | decode b = none}` (handling
     zero failure probability smoothly), and draws the accepting round conditioned on
     `{b | (decode b).isSome}`, with exact pointwise evaluations and marginals matching
     `ProbabilityTheory.geometricMeasure` and `PMF.retryPMF`.
2. **Exact Wald / geometric-stopping cost identities**:
   - Via `ℝ≥0∞`-expectation linearity (`PMF.tsum_traceCost_ennreal_retryTracePMF`), proves
     summability (`PMF.summable_traceCost_retryTracePMF`) and the exact identity
     `PMF.tsum_traceCost_retryTracePMF`:
     `∑' t, (retryTracePMF round decode hacc t).toReal * traceCost cost t =`
     `(∑' b, (round b).toReal * cost b) / (1 - (round.map decode none).toReal)`.
   - Specializes to bounded costs, total round counts (`PMF.tsum_traceLength_retryTracePMF`,
     bridged to `ProbabilityTheory.tsum_add_one_mul_geometricMeasure`), and event-entry counts
     (`PMF.tsum_traceEventCount_retryTracePMF`, `PMF.tsum_traceEventCount_retryTracePMF_le`).
   - Proves two-stage subroutine expected cost theorems (`PMF.tsum_traceCost_bind_inner`,
     `PMF.tsum_traceCost_bind_inner_of_bdd`) for `outer.bind inner` with `Option α × ℕ` steps.
3. **Non-vacuity and sharpness witnesses**:
   - Concrete `Fin 3` event-entry witness separating `PMF.traceEventCount` from failure-only
     counts when accepting outcomes also lie inside `S`.
   - Concrete two-stage bounded-step witness.

## Main declarations

- `PMF.RetryTrace`, `PMF.traceLength`, `PMF.traceAccept`, `PMF.traceCost`, `PMF.traceEventCount`.
- `PMF.geometricPMF`, `PMF.geometricUnitInterval`, `PMF.toMeasure_geometricPMF`,
  `PMF.tsum_add_one_mul_geometricPMF`.
- `PMF.retryFailPMF`, `PMF.retryAcceptPMF`, `PMF.retryTracePMF`, `PMF.retryTracePMF_apply`,
  `PMF.retryTracePMF_toReal_apply`, `PMF.map_fst_retryTracePMF`,
  `PMF.toMeasure_map_fst_retryTracePMF`, `PMF.map_traceAccept_retryTracePMF`,
  `PMF.map_decode_traceAccept_retryTracePMF`, `PMF.map_getD_decode_traceAccept_retryTracePMF`.
- `PMF.summable_traceCost_retryTracePMF`, `PMF.tsum_traceCost_retryTracePMF`,
  `PMF.tsum_traceCost_retryTracePMF_of_bdd`, `PMF.tsum_traceLength_retryTracePMF`,
  `PMF.tsum_traceLength_retryTracePMF_eq_tsum_geometricMeasure`,
  `PMF.tsum_traceEventCount_retryTracePMF`, `PMF.tsum_traceEventCount_retryTracePMF_le`,
  `PMF.tsum_traceCost_bind_inner`, `PMF.tsum_traceCost_bind_inner_of_bdd`.
- `PMF.exists_retryTracePMF_event_entry_witness`, `PMF.exists_twoStage_bounded_step_witness`.

## References

* Lilith Orion Hafner, Adriano Meligrana, *Exact and Efficient Sampling from Dynamic Discrete
  Distributions with Finite-Precision Weights*, arXiv:2506.14062 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PMF

section RetryTrace

variable {β : Type*}

/-- Stopped geometric retry execution trace over round state space `β`: `k` rejected rounds
`Fin k → β` followed by one accepting round `β`, for a total of `k + 1` rounds. -/
abbrev RetryTrace (β : Type*) := Σ k : ℕ, (Fin k → β) × β

/-- Total number of rounds executed in a stopped retry trace (`k + 1` for `k` failures). -/
def traceLength (t : RetryTrace β) : ℕ := t.1 + 1

/-- Unfolding formula for `PMF.traceLength`. -/
lemma traceLength_def (t : RetryTrace β) : traceLength t = t.1 + 1 := rfl

/-- Evaluation of `PMF.traceLength` on a sigma trace constructor. -/
@[simp, grind =]
lemma traceLength_mk (k : ℕ) (p : (Fin k → β) × β) :
    traceLength (⟨k, p⟩ : RetryTrace β) = k + 1 := rfl

/-- Every stopped retry trace executes at least one round. -/
lemma one_le_traceLength (t : RetryTrace β) : 1 ≤ traceLength t :=
  Nat.le_add_left 1 t.1

/-- Final accepting round state of a stopped retry trace. -/
def traceAccept (t : RetryTrace β) : β := t.2.2

/-- Unfolding formula for `PMF.traceAccept`. -/
lemma traceAccept_def (t : RetryTrace β) : traceAccept t = t.2.2 := rfl

/-- Evaluation of `PMF.traceAccept` on a sigma trace constructor. -/
@[simp, grind =]
lemma traceAccept_mk (k : ℕ) (p : (Fin k → β) × β) :
    traceAccept (⟨k, p⟩ : RetryTrace β) = p.2 := rfl

/-- Total per-round cost accumulated across all `t.1` rejected rounds and the final accepting
round of `t : RetryTrace β`. -/
def traceCost (cost : β → ℝ) (t : RetryTrace β) : ℝ :=
  (∑ i : Fin t.1, cost (t.2.1 i)) + cost t.2.2

/-- Unfolding formula for `PMF.traceCost`. -/
lemma traceCost_def (cost : β → ℝ) (t : RetryTrace β) :
    traceCost cost t = (∑ i : Fin t.1, cost (t.2.1 i)) + cost t.2.2 := rfl

/-- Evaluation of `PMF.traceCost` on a sigma trace constructor. -/
@[simp, grind =]
lemma traceCost_mk (cost : β → ℝ) (k : ℕ) (fails : Fin k → β) (last : β) :
    traceCost cost ⟨k, (fails, last)⟩ = (∑ i : Fin k, cost (fails i)) + cost last := rfl

/-- Nonnegativity of `PMF.traceCost` for nonnegative per-round cost functions. -/
lemma traceCost_nonneg {cost : β → ℝ} (hcost : ∀ b, 0 ≤ cost b) (t : RetryTrace β) :
    0 ≤ traceCost cost t :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ hcost (t.2.1 i)) (hcost t.2.2)

/-- Unit per-round cost evaluates to the real-valued total round count `(t.1 : ℝ) + 1`. -/
lemma traceCost_const_one (t : RetryTrace β) :
    traceCost (fun _ ↦ (1 : ℝ)) t = (t.1 : ℝ) + 1 := by
  simp [traceCost_def]

/-- Unit per-round cost evaluates to `(traceLength t : ℝ)`. -/
lemma traceCost_const_one_eq_traceLength (t : RetryTrace β) :
    traceCost (fun _ ↦ (1 : ℝ)) t = (traceLength t : ℝ) := by
  rw [traceCost_const_one, traceLength_def]; push_cast; rfl

/-- Additivity of `PMF.traceCost` in the per-round cost function. -/
lemma traceCost_add (cost₁ cost₂ : β → ℝ) (t : RetryTrace β) :
    traceCost (fun b ↦ cost₁ b + cost₂ b) t = traceCost cost₁ t + traceCost cost₂ t := by
  simp only [traceCost_def, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `PMF.traceCost` in the per-round cost function. -/
lemma traceCost_smul (c : ℝ) (cost : β → ℝ) (t : RetryTrace β) :
    traceCost (fun b ↦ c * cost b) t = c * traceCost cost t := by
  simp only [traceCost_def, ← Finset.mul_sum]
  ring

/-- Uniform upper bound on `PMF.traceCost` in terms of `traceLength`. -/
lemma traceCost_le_mul_traceLength {cost : β → ℝ} {C : ℝ} (hC : ∀ b, cost b ≤ C)
    (t : RetryTrace β) : traceCost cost t ≤ C * (traceLength t : ℝ) := by
  have h1 : (∑ i : Fin t.1, cost (t.2.1 i)) + cost t.2.2 ≤
      (∑ _i : Fin t.1, C) + C :=
    add_le_add (Finset.sum_le_sum fun i _ ↦ hC (t.2.1 i)) (hC t.2.2)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
  refine h1.trans_eq ?_
  rw [traceLength_def]
  push_cast
  ring

/-- Total number of rounds in a stopped trace `t` whose state enters `S : Set β`, counting both
rejected and accepting rounds. -/
noncomputable def traceEventCount (S : Set β) (t : RetryTrace β) : ℝ :=
  traceCost (S.indicator (fun _ ↦ (1 : ℝ))) t

/-- Unfolding formula for `PMF.traceEventCount`. -/
lemma traceEventCount_def (S : Set β) (t : RetryTrace β) :
    traceEventCount S t = traceCost (S.indicator (fun _ ↦ (1 : ℝ))) t := rfl

/-- Evaluation of `PMF.traceEventCount` on a sigma trace constructor. -/
@[simp, grind =]
lemma traceEventCount_mk (S : Set β) (k : ℕ) (fails : Fin k → β) (last : β) :
    traceEventCount S ⟨k, (fails, last)⟩ =
      (∑ i : Fin k, S.indicator (fun _ ↦ (1 : ℝ)) (fails i)) +
        S.indicator (fun _ ↦ (1 : ℝ)) last := rfl

/-- Nonnegativity of `PMF.traceEventCount`. -/
lemma traceEventCount_nonneg (S : Set β) (t : RetryTrace β) :
    0 ≤ traceEventCount S t :=
  traceCost_nonneg (fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b) t

/-- Explicit cardinal representation of `PMF.traceEventCount` for a decidable predicate. -/
lemma traceEventCount_eq_natCast (S : Set β) (t : RetryTrace β) [DecidablePred (· ∈ S)] :
    traceEventCount S t =
      (((Finset.univ.filter fun i : Fin t.1 ↦ t.2.1 i ∈ S).card +
        if t.2.2 ∈ S then 1 else 0 : ℕ) : ℝ) := by
  rw [traceEventCount_def, traceCost_def]
  have hsum : ∑ i : Fin t.1, S.indicator (fun _ ↦ (1 : ℝ)) (t.2.1 i) =
      ((Finset.univ.filter fun i : Fin t.1 ↦ t.2.1 i ∈ S).card : ℝ) := by
    simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlast : S.indicator (fun _ ↦ (1 : ℝ)) t.2.2 =
      ((if t.2.2 ∈ S then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    by_cases h : t.2.2 ∈ S <;> simp [h]
  rw [hsum, hlast]
  push_cast
  rfl

end RetryTrace

section GeometricPMF

/-- Geometric probability mass function on `ℕ` with success probability `p : ℝ≥0∞` (`0 < p ≤ 1`),
counting the number of failures before the first success. -/
noncomputable def geometricPMF (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  ⟨fun k ↦ (1 - p) ^ k * p, by
    rw [CompleteLattice.summable.hasSum_iff, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1]
    exact ENNReal.inv_mul_cancel hp0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)⟩

/-- Function-level unfolding formula for `PMF.geometricPMF`. -/
lemma geometricPMF_def (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (geometricPMF p hp0 hp1 : ℕ → ℝ≥0∞) = fun k ↦ (1 - p) ^ k * p := rfl

/-- Pointwise `ℝ≥0∞` evaluation of `PMF.geometricPMF`. -/
@[simp, grind =]
lemma geometricPMF_apply (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    geometricPMF p hp0 hp1 k = (1 - p) ^ k * p := rfl

/-- Pointwise real-valued evaluation of `PMF.geometricPMF`. -/
lemma geometricPMF_toReal_apply (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    (geometricPMF p hp0 hp1 k).toReal = (1 - p.toReal) ^ k * p.toReal := by
  rw [geometricPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Degenerate success probability `p = 1` concentrates `PMF.geometricPMF` at `0`. -/
@[simp]
lemma geometricPMF_one : geometricPMF 1 zero_lt_one le_rfl = PMF.pure 0 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp

/-- Real part `p.toReal` packaged as a `unitInterval` element whenever `p ≤ 1`. -/
noncomputable def geometricUnitInterval (p : ℝ≥0∞) (hp1 : p ≤ 1) : unitInterval :=
  ⟨p.toReal, ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top hp1).trans_eq ENNReal.toReal_one⟩

/-- Unfolding formula for `PMF.geometricUnitInterval`. -/
lemma geometricUnitInterval_def (p : ℝ≥0∞) (hp1 : p ≤ 1) :
    (geometricUnitInterval p hp1 : ℝ) = p.toReal := rfl

/-- When `0 < p ≤ 1`, `PMF.geometricUnitInterval p hp1` is nonzero. -/
lemma geometricUnitInterval_ne_zero {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    geometricUnitInterval p hp1 ≠ 0 := by
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  intro h
  have h0 : p.toReal = 0 := congrArg Subtype.val h
  exact hp0.ne' ((ENNReal.toReal_eq_zero_iff p).mp h0 |>.resolve_right hp_top)

/-- Measure-theoretic identification: `(geometricPMF p hp0 hp1).toMeasure` agrees with
`ProbabilityTheory.geometricMeasure` at parameter `geometricUnitInterval p hp1`. -/
theorem toMeasure_geometricPMF (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (geometricPMF p hp0 hp1).toMeasure =
      ProbabilityTheory.geometricMeasure (geometricUnitInterval p hp1) := by
  apply MeasureTheory.Measure.ext_of_singleton
  intro k
  rw [PMF.toMeasure_apply_singleton _ k (MeasurableSet.singleton k),
    ProbabilityTheory.geometricMeasure_singleton (geometricUnitInterval_ne_zero hp0 hp1) k,
    geometricUnitInterval_def, ← geometricPMF_toReal_apply p hp0 hp1 k,
    ENNReal.ofReal_toReal ((geometricPMF p hp0 hp1).apply_ne_top k)]

/-- Representing `ProbabilityTheory.geometricMeasure p` (for `p ≠ 0`) as the measure of
`PMF.geometricPMF`. -/
theorem geometricMeasure_eq_toMeasure_geometricPMF {p : unitInterval} (hp : p ≠ 0) :
    ProbabilityTheory.geometricMeasure p =
      (geometricPMF (ENNReal.ofReal p)
        (ENNReal.ofReal_pos.mpr (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)))
        (ENNReal.ofReal_le_one.mpr p.property.2)).toMeasure := by
  rw [toMeasure_geometricPMF]
  congr 1
  ext
  rw [geometricUnitInterval_def, ENNReal.toReal_ofReal p.property.1]

/-- Real-valued expected trial count `(k + 1)` under `PMF.geometricPMF` equals `(p.toReal)⁻¹`,
bridging directly to `ProbabilityTheory.tsum_add_one_mul_geometricMeasure`. -/
theorem tsum_add_one_mul_geometricPMF (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, (geometricPMF p hp0 hp1 k).toReal * ((k : ℝ) + 1) = (p.toReal)⁻¹ := by
  have hunit := ProbabilityTheory.tsum_add_one_mul_geometricMeasure
    (geometricUnitInterval_ne_zero hp0 hp1)
  have hpt : (fun k : ℕ ↦ (geometricPMF p hp0 hp1 k).toReal * ((k : ℝ) + 1)) =
      fun k : ℕ ↦ ((k : ℝ) + 1) * ((1 - (geometricUnitInterval p hp1 : ℝ)) ^ k *
        (geometricUnitInterval p hp1 : ℝ)) := by
    ext k
    rw [geometricPMF_toReal_apply, geometricUnitInterval_def, mul_comm]
  rw [hpt, hunit, geometricUnitInterval_def, one_div]

/-- `ℝ≥0∞`-valued expected trial count `(k + 1)` under `PMF.geometricPMF` equals `p⁻¹`. -/
theorem tsum_add_one_mul_geometricPMF_ennreal (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, geometricPMF p hp0 hp1 k * ((k : ℝ≥0∞) + 1) = p⁻¹ := by
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hsumm : Summable (fun k : ℕ ↦ (geometricPMF p hp0 hp1 k).toReal * ((k : ℝ) + 1)) := by
    refine (ProbabilityTheory.summable_add_one_mul_geometricMeasure
      (geometricUnitInterval_ne_zero hp0 hp1)).congr fun k ↦ ?_
    rw [geometricPMF_toReal_apply, geometricUnitInterval_def, mul_comm]
  have hnn : ∀ k : ℕ, 0 ≤ (geometricPMF p hp0 hp1 k).toReal * ((k : ℝ) + 1) :=
    fun k ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hof := congrArg ENNReal.ofReal (tsum_add_one_mul_geometricPMF p hp0 hp1)
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hsumm,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hp0.ne' hp_top),
    ENNReal.ofReal_toReal hp_top] at hof
  refine (tsum_congr fun k ↦ ?_).trans hof
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((geometricPMF p hp0 hp1).apply_ne_top k),
    ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- `ℝ≥0∞`-valued expected failure count `k` under `PMF.geometricPMF` equals `(1 - p) * p⁻¹`. -/
theorem tsum_mul_geometricPMF_ennreal (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, geometricPMF p hp0 hp1 k * (k : ℝ≥0∞) = (1 - p) * p⁻¹ := by
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have h1 : (∑' k : ℕ, geometricPMF p hp0 hp1 k * (k : ℝ≥0∞)) + 1 = p⁻¹ := by
    calc
      (∑' k : ℕ, geometricPMF p hp0 hp1 k * (k : ℝ≥0∞)) + 1
          = (∑' k : ℕ, geometricPMF p hp0 hp1 k * (k : ℝ≥0∞)) +
              ∑' k : ℕ, geometricPMF p hp0 hp1 k := by rw [(geometricPMF p hp0 hp1).tsum_coe]
      _ = ∑' k : ℕ, (geometricPMF p hp0 hp1 k * (k : ℝ≥0∞) + geometricPMF p hp0 hp1 k) :=
            tsum_add.symm
      _ = ∑' k : ℕ, geometricPMF p hp0 hp1 k * ((k : ℝ≥0∞) + 1) :=
            tsum_congr fun k ↦ by ring
      _ = p⁻¹ := tsum_add_one_mul_geometricPMF_ennreal p hp0 hp1
  have h2 : (1 - p) * p⁻¹ + 1 = p⁻¹ := by
    calc
      (1 - p) * p⁻¹ + 1 = (1 - p) * p⁻¹ + p * p⁻¹ := by
        rw [ENNReal.mul_inv_cancel hp0.ne' hp_top]
      _ = ((1 - p) + p) * p⁻¹ := (add_mul _ _ _).symm
      _ = 1 * p⁻¹ := by rw [tsub_add_cancel_of_le hp1]
      _ = p⁻¹ := one_mul _
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (h1.trans h2.symm)

end GeometricPMF

section RetryTracePMF

variable {α β : Type*}

/-- Total mass of `{b : β | decode b = none}` under `round` equals `(round.map decode) none`. -/
lemma tsum_indicator_eq_none_eq_map_none (round : PMF β) (decode : β → Option α) :
    ∑' b : β, ({b : β | decode b = none}).indicator round b = round.map decode none := by
  classical
  rw [PMF.map_apply]
  refine tsum_congr fun b ↦ ?_
  by_cases hb : decode b = none
  · simp [hb]
  · simp [hb, Ne.symm hb]

/-- Total mass of `{b : β | (decode b).isSome}` under `round` equals
`1 - (round.map decode) none`. -/
lemma tsum_indicator_isSome_eq_one_sub_map_none (round : PMF β) (decode : β → Option α) :
    ∑' b : β, ({b : β | (decode b).isSome}).indicator round b = 1 - round.map decode none := by
  have hadd : ∀ b : β,
      ({b : β | decode b = none}).indicator round b +
        ({b : β | (decode b).isSome}).indicator round b = round b := by
    intro b
    cases h : decode b with
    | none =>
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simp [h]), add_zero]
    | some a =>
      rw [Set.indicator_of_notMem (by simp [h]), Set.indicator_of_mem (by simp [h]), zero_add]
  have htot : (∑' b : β, ({b : β | (decode b).isSome}).indicator round b) +
      round.map decode none = 1 := by
    rw [add_comm, ← tsum_indicator_eq_none_eq_map_none, ← tsum_add, tsum_congr hadd, round.tsum_coe]
  exact ENNReal.eq_sub_of_add_eq ((round.map decode).apply_ne_top none) htot

/-- Whenever `round.map decode none < 1`, `round.support` intersects
`{b : β | (decode b).isSome}`. -/
lemma exists_isSome_mem_support_of_map_none_lt_one {round : PMF β} {decode : β → Option α}
    (hacc : round.map decode none < 1) :
    ∃ b ∈ {b : β | (decode b).isSome}, b ∈ round.support := by
  have hpos : 0 < ∑' b : β, ({b : β | (decode b).isSome}).indicator round b := by
    rw [tsum_indicator_isSome_eq_one_sub_map_none]
    exact tsub_pos_of_lt hacc
  obtain ⟨b, hb⟩ := CompleteLattice.summable.tsum_ne_zero_iff.mp hpos.ne'
  by_cases hsb : (decode b).isSome
  · exact ⟨b, hsb, (round.mem_support_iff b).mpr (by simpa [hsb] using hb)⟩
  · simp [hsb] at hb

/-- Whenever `round.map decode none ≠ 0`, `round.support` intersects
`{b : β | decode b = none}`. -/
lemma exists_eq_none_mem_support_of_map_none_ne_zero {round : PMF β} {decode : β → Option α}
    (hq0 : round.map decode none ≠ 0) :
    ∃ b ∈ {b : β | decode b = none}, b ∈ round.support := by
  have hne : ∑' b : β, ({b : β | decode b = none}).indicator round b ≠ 0 := by
    rwa [tsum_indicator_eq_none_eq_map_none]
  obtain ⟨b, hb⟩ := CompleteLattice.summable.tsum_ne_zero_iff.mp hne
  by_cases hnb : decode b = none
  · exact ⟨b, hnb, (round.mem_support_iff b).mpr (by simpa [hnb] using hb)⟩
  · simp [hnb] at hb

/-- Conditional distribution of a failing round state given `decode b = none` (defaulting to `round`
when failure probability is `0`). -/
noncomputable def retryFailPMF (round : PMF β) (decode : β → Option α) : PMF β :=
  @dite _ (round.map decode none ≠ 0) (Classical.propDecidable _)
    (fun hq0 ↦ round.filter {b : β | decode b = none}
      (exists_eq_none_mem_support_of_map_none_ne_zero hq0))
    (fun _ ↦ round)

/-- Unfolding formula for `PMF.retryFailPMF`. -/
lemma retryFailPMF_def (round : PMF β) (decode : β → Option α) :
    retryFailPMF round decode =
      @dite _ (round.map decode none ≠ 0) (Classical.propDecidable _)
        (fun hq0 ↦ round.filter {b : β | decode b = none}
          (exists_eq_none_mem_support_of_map_none_ne_zero hq0))
        (fun _ ↦ round) := rfl

/-- Conditional distribution of an accepting round state given `(decode b).isSome`. -/
noncomputable def retryAcceptPMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) : PMF β :=
  round.filter {b : β | (decode b).isSome}
    (exists_isSome_mem_support_of_map_none_lt_one hacc)

/-- Unfolding formula for `PMF.retryAcceptPMF`. -/
lemma retryAcceptPMF_def (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    retryAcceptPMF round decode hacc =
      round.filter {b : β | (decode b).isSome}
        (exists_isSome_mem_support_of_map_none_lt_one hacc) := rfl

/-- Stopped execution trace distribution `PMF.retryTracePMF round decode hacc` on arbitrary
`β : Type*`: draws failure count `k` geometrically with success probability
`1 - round.map decode none`, draws `k` i.i.d. failed rounds conditioned on `decode b = none`
(defaulting to `round` when failure probability is `0`, where `k = 0` a.s.), and draws one
accepting round conditioned on `(decode b).isSome`. -/
noncomputable def retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) : PMF (RetryTrace β) :=
  (geometricPMF (1 - round.map decode none) (tsub_pos_of_lt hacc) tsub_le_self).bind fun k ↦
    (iidPMF k (retryFailPMF round decode)).bind fun fails ↦
      (retryAcceptPMF round decode hacc).map fun last ↦ ⟨k, (fails, last)⟩

/-- Unfolding formula for `PMF.retryTracePMF`. -/
lemma retryTracePMF_def (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    retryTracePMF round decode hacc =
      (geometricPMF (1 - round.map decode none) (tsub_pos_of_lt hacc) tsub_le_self).bind fun k ↦
        (iidPMF k (retryFailPMF round decode)).bind fun fails ↦
          (retryAcceptPMF round decode hacc).map fun last ↦ ⟨k, (fails, last)⟩ := rfl

private lemma retryTracePMF_apply_prod (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (t : RetryTrace β) :
    retryTracePMF round decode hacc t =
      geometricPMF (1 - round.map decode none) (tsub_pos_of_lt hacc) tsub_le_self t.1 *
        iidPMF t.1 (retryFailPMF round decode) t.2.1 *
        retryAcceptPMF round decode hacc t.2.2 := by
  classical
  rcases t with ⟨k, ⟨fails, last⟩⟩
  let f : (Fin k → β) → β → RetryTrace β := fun fails' last' ↦ ⟨k, (fails', last')⟩
  have hf_same : ∀ (fails' : Fin k → β), fails' ≠ fails →
      (retryAcceptPMF round decode hacc).map (f fails') (f fails last) = 0 := by
    intro fails' hne
    rw [PMF.map_apply (f fails')]
    refine tsum_eq_zero_iff.mpr fun last' ↦ ?_
    split_ifs with heq
    · exact absurd (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj heq).2)).symm hne
    · rfl
  rw [retryTracePMF_def, PMF.bind_apply, tsum_eq_single k]
  · rw [PMF.bind_apply, tsum_eq_single fails]
    · rw [PMF.map_apply (f fails), tsum_eq_single last]
      · simp [f, mul_assoc]
      · intro last' hne
        split_ifs with heq
        · exact absurd (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj heq).2)).symm hne
        · rfl
    · intro fails' hne; rw [hf_same fails' hne, mul_zero]
  · intro k' hk'
    rw [PMF.bind_apply]
    have h0 : ∑' fails' : Fin k' → β, iidPMF k' (retryFailPMF round decode) fails' *
        ((retryAcceptPMF round decode hacc).map fun last' ↦
          (⟨k', (fails', last')⟩ : RetryTrace β)) ⟨k, (fails, last)⟩ = 0 := by
      refine tsum_eq_zero_iff.mpr fun fails' ↦ mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply (fun last' : β ↦ (⟨k', (fails', last')⟩ : RetryTrace β))]
      refine tsum_eq_zero_iff.mpr fun last' ↦ ?_
      split_ifs with heq
      · exact absurd (congrArg Sigma.fst heq).symm hk'
      · rfl
    rw [h0, mul_zero]

private lemma apply_eq_zero_of_decode_eq_none_of_map_none_eq_zero {round : PMF β}
    {decode : β → Option α} (hq0 : round.map decode none = 0) {b : β}
    (hb : decode b = none) : round b = 0 := by
  have hle : round b ≤ round.map decode none := by
    rw [← tsum_indicator_eq_none_eq_map_none]
    calc
      round b = ({b : β | decode b = none}).indicator round b :=
        (Set.indicator_of_mem hb round).symm
      _ ≤ ∑' x : β, ({x : β | decode x = none}).indicator round x := le_tsum _ b
  exact bot_unique (hle.trans_eq hq0)

/-- Pointwise `ℝ≥0∞` evaluation of `PMF.retryTracePMF` as the product of single-round restricted
probabilities. -/
@[simp, grind =]
theorem retryTracePMF_apply (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (t : RetryTrace β) :
    retryTracePMF round decode hacc t =
      (∏ i : Fin t.1, ({b : β | decode b = none}).indicator round (t.2.1 i)) *
        ({b : β | (decode b).isSome}).indicator round t.2.2 := by
  rcases t with ⟨k, ⟨fails, last⟩⟩
  rw [retryTracePMF_apply_prod, geometricPMF_apply,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hacc.le, iidPMF_apply]
  have hacc_eval : retryAcceptPMF round decode hacc last =
      ({b : β | (decode b).isSome}).indicator round last * (1 - round.map decode none)⁻¹ := by
    rw [retryAcceptPMF_def, PMF.filter_apply, tsum_indicator_isSome_eq_one_sub_map_none]
  have hp0 : 1 - round.map decode none ≠ 0 := (tsub_pos_of_lt hacc).ne'
  have hp_top : 1 - round.map decode none ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  by_cases hq0 : round.map decode none = 0
  · cases k with
    | zero =>
      simp only [hacc_eval, pow_zero, one_mul, hq0, tsub_zero, inv_one, mul_one,
        Finset.univ_eq_empty, Finset.prod_empty]
    | succ m =>
      rw [hq0, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_mul, zero_mul]
      have h0 : ({b : β | decode b = none}).indicator round (fails 0) = 0 := by
        by_cases hdec : decode (fails 0) = none
        · rw [Set.indicator_of_mem hdec]
          exact apply_eq_zero_of_decode_eq_none_of_map_none_eq_zero hq0 hdec
        · exact Set.indicator_of_notMem hdec _
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) h0, zero_mul]
  · have hq_top : round.map decode none ≠ ⊤ := (round.map decode).apply_ne_top none
    have hfail_eval : ∀ i : Fin k, retryFailPMF round decode (fails i) =
        ({b : β | decode b = none}).indicator round (fails i) * (round.map decode none)⁻¹ := by
      intro i
      rw [retryFailPMF_def, dite_eq_left hq0, PMF.filter_apply, tsum_indicator_eq_none_eq_map_none]
    simp_rw [hfail_eval]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hacc_eval, ← ENNReal.inv_pow]
    have hpow0 : (round.map decode none) ^ k ≠ 0 := pow_ne_zero k hq0
    have hpow_top : (round.map decode none) ^ k ≠ ⊤ := ENNReal.pow_ne_top hq_top
    calc
      (round.map decode none) ^ k * (1 - round.map decode none) *
          ((∏ i : Fin k, ({b : β | decode b = none}).indicator round (fails i)) *
            ((round.map decode none) ^ k)⁻¹) *
          (({b : β | (decode b).isSome}).indicator round last * (1 - round.map decode none)⁻¹)
          = ((round.map decode none) ^ k * ((round.map decode none) ^ k)⁻¹) *
              ((1 - round.map decode none) * (1 - round.map decode none)⁻¹) *
              ((∏ i : Fin k, ({b : β | decode b = none}).indicator round (fails i)) *
                ({b : β | (decode b).isSome}).indicator round last) := by ring
      _ = (∏ i : Fin k, ({b : β | decode b = none}).indicator round (fails i)) *
            ({b : β | (decode b).isSome}).indicator round last := by
          rw [ENNReal.mul_inv_cancel hpow0 hpow_top, ENNReal.mul_inv_cancel hp0 hp_top,
            one_mul, one_mul]

/-- Pointwise real-valued evaluation of `PMF.retryTracePMF`. -/
theorem retryTracePMF_toReal_apply (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (t : RetryTrace β) :
    (retryTracePMF round decode hacc t).toReal =
      (∏ i : Fin t.1, ({b : β | decode b = none}).indicator
        (fun b ↦ (round b).toReal) (t.2.1 i)) *
        ({b : β | (decode b).isSome}).indicator (fun b ↦ (round b).toReal) t.2.2 := by
  have hind1 : ∀ b : β, (({b : β | decode b = none}).indicator round b).toReal =
      ({b : β | decode b = none}).indicator (fun x ↦ (round x).toReal) b := fun b ↦ by
    by_cases h : decode b = none <;> simp [h]
  have hind2 : ∀ b : β, (({b : β | (decode b).isSome}).indicator round b).toReal =
      ({b : β | (decode b).isSome}).indicator (fun x ↦ (round x).toReal) b := fun b ↦ by
    by_cases h : (decode b).isSome <;> simp [h]
  rw [retryTracePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_prod, hind2]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ hind1 (t.2.1 i))

/-- Support characterization for `PMF.retryTracePMF`: every prefix round fails and belongs to
`round.support`, and the final round accepts and belongs to `round.support`. -/
@[grind =]
theorem mem_support_retryTracePMF_iff (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (t : RetryTrace β) :
    t ∈ (retryTracePMF round decode hacc).support ↔
      (∀ i : Fin t.1, decode (t.2.1 i) = none ∧ t.2.1 i ∈ round.support) ∧
        (decode t.2.2).isSome ∧ t.2.2 ∈ round.support := by
  rw [PMF.mem_support_iff, retryTracePMF_apply, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  have h1 : ∀ b : β, ({x : β | decode x = none}).indicator round b ≠ 0 ↔
      decode b = none ∧ b ∈ round.support := fun b ↦ by
    rw [Set.indicator_apply_ne_zero, round.mem_support_iff]; rfl
  have h2 : ∀ b : β, ({x : β | (decode x).isSome}).indicator round b ≠ 0 ↔
      (decode b).isSome ∧ b ∈ round.support := fun b ↦ by
    rw [Set.indicator_apply_ne_zero, round.mem_support_iff]; rfl
  simp only [Finset.mem_univ, forall_const, h1, h2]

/-- Marginal failure-count distribution of `PMF.retryTracePMF` is `PMF.geometricPMF` with
success probability `1 - round.map decode none`. -/
theorem map_fst_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    (retryTracePMF round decode hacc).map Sigma.fst =
      geometricPMF (1 - round.map decode none) (tsub_pos_of_lt hacc) tsub_le_self := by
  rw [retryTracePMF_def, PMF.map_bind]
  have hinner : (fun k : ℕ ↦ ((iidPMF k (retryFailPMF round decode)).bind fun fails ↦
      (retryAcceptPMF round decode hacc).map
        fun last ↦ (⟨k, (fails, last)⟩ : RetryTrace β)).map Sigma.fst) = PMF.pure := by
    funext k
    rw [PMF.map_bind]
    have hconst : (fun fails : Fin k → β ↦ ((retryAcceptPMF round decode hacc).map
        fun last ↦ (⟨k, (fails, last)⟩ : RetryTrace β)).map Sigma.fst) = fun _ ↦ PMF.pure k := by
      funext fails; rw [PMF.map_comp]; exact PMF.map_const _ _
    simp_rw [hconst, PMF.bind_const]
  rw [hinner, PMF.bind_pure]

/-- Pointwise evaluation of the failure-count marginal of `PMF.retryTracePMF`. -/
@[grind =]
theorem map_fst_retryTracePMF_apply (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (k : ℕ) :
    ((retryTracePMF round decode hacc).map Sigma.fst) k =
      (round.map decode none) ^ k * (1 - round.map decode none) := by
  rw [map_fst_retryTracePMF, geometricPMF_apply, ENNReal.sub_sub_cancel ENNReal.one_ne_top hacc.le]

/-- The failure-count marginal of `PMF.retryTracePMF` induces `ProbabilityTheory.geometricMeasure`
with success probability `1 - (round.map decode none).toReal`. -/
theorem toMeasure_map_fst_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    ((retryTracePMF round decode hacc).map Sigma.fst).toMeasure =
      ProbabilityTheory.geometricMeasure
        (geometricUnitInterval (1 - round.map decode none) tsub_le_self) := by
  rw [map_fst_retryTracePMF, toMeasure_geometricPMF]

/-- Marginal law of the accepting round state `t.2.2` equals `round` conditioned on
`(decode b).isSome`. -/
theorem map_traceAccept_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    (retryTracePMF round decode hacc).map traceAccept =
      round.filter {b : β | (decode b).isSome}
        (exists_isSome_mem_support_of_map_none_lt_one hacc) := by
  rw [retryTracePMF_def, PMF.map_bind]
  have hinner : (fun k : ℕ ↦ ((iidPMF k (retryFailPMF round decode)).bind fun fails ↦
      (retryAcceptPMF round decode hacc).map
        fun last ↦ (⟨k, (fails, last)⟩ : RetryTrace β)).map traceAccept) =
      fun _ ↦ retryAcceptPMF round decode hacc := by
    funext k
    rw [PMF.map_bind]
    have hconst : (fun fails : Fin k → β ↦ ((retryAcceptPMF round decode hacc).map
        fun last ↦ (⟨k, (fails, last)⟩ : RetryTrace β)).map traceAccept) =
        fun _ ↦ retryAcceptPMF round decode hacc := by
      funext fails
      rw [PMF.map_comp]
      have hid : (traceAccept ∘ fun last : β ↦ (⟨k, (fails, last)⟩ : RetryTrace β)) = id := rfl
      rw [hid, PMF.map_id]
    simp_rw [hconst, PMF.bind_const]
  rw [hinner, PMF.bind_const]
  rfl

/-- Marginal law of the decoded accepted outcome `decode t.2.2` matches
`(PMF.retryPMF (round.map decode) hacc).map some`. -/
theorem map_decode_traceAccept_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    (retryTracePMF round decode hacc).map (fun t ↦ decode t.2.2) =
      (retryPMF (round.map decode) hacc).map some := by
  classical
  have hcomp : (fun t : RetryTrace β ↦ decode t.2.2) = decode ∘ traceAccept := rfl
  rw [hcomp, ← PMF.map_comp, map_traceAccept_retryTracePMF]
  ext x
  cases x with
  | none =>
    rw [PMF.map_apply decode, PMF.map_apply some]
    have h1 : ∑' b : β, (if (none : Option α) = decode b then
        round.filter {b : β | (decode b).isSome}
          (exists_isSome_mem_support_of_map_none_lt_one hacc) b else 0) = 0 := by
      refine tsum_eq_zero_iff.mpr fun b ↦ ?_
      split_ifs with heq
      · rw [PMF.filter_apply, Set.indicator_of_notMem (by simp [← heq]), zero_mul]
      · rfl
    have h2 : ∑' a : α, (if (none : Option α) = some a then
        retryPMF (round.map decode) hacc a else 0) = 0 :=
      tsum_eq_zero_iff.mpr fun _ ↦ by simp
    convert h1.trans h2.symm
  | some a =>
    rw [PMF.map_apply decode, PMF.map_apply some, tsum_eq_single a]
    · simp only [↓reduceIte, retryPMF_apply, PMF.filter_apply,
        tsum_indicator_isSome_eq_one_sub_map_none, div_eq_mul_inv, PMF.map_apply decode,
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun b ↦ ?_
      by_cases hba : some a = decode b
      · simp [← hba]
      · simp [hba]
    · intro a' ha'; simp [ha'.symm]

/-- Projecting the decoded accepted outcome via `Option.getD · d` recovers
`PMF.retryPMF (round.map decode) hacc` exactly. -/
theorem map_getD_decode_traceAccept_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (d : α) :
    (retryTracePMF round decode hacc).map (fun t ↦ (decode t.2.2).getD d) =
      retryPMF (round.map decode) hacc := by
  have hcomp : (fun t : RetryTrace β ↦ (decode t.2.2).getD d) =
      (fun x : Option α ↦ x.getD d) ∘ (fun t : RetryTrace β ↦ decode t.2.2) := rfl
  rw [hcomp, ← PMF.map_comp, map_decode_traceAccept_retryTracePMF, PMF.map_comp]
  have hid : ((fun x : Option α ↦ x.getD d) ∘ some) = id := funext fun _ ↦ rfl
  rw [hid, PMF.map_id]

end RetryTracePMF

section WaldIdentities

variable {α β γ : Type*}

private lemma tsum_bind_ennreal {ι κ : Type*} (μ : PMF ι) (K : ι → PMF κ) (f : κ → ℝ≥0∞) :
    ∑' y : κ, (μ.bind K) y * f y = ∑' x : ι, μ x * ∑' y : κ, K x y * f y := by
  calc
    ∑' y : κ, (μ.bind K) y * f y
        = ∑' y : κ, (∑' x : ι, μ x * K x y) * f y := by simp_rw [PMF.bind_apply]
    _ = ∑' y : κ, ∑' x : ι, μ x * (K x y * f y) := by
          refine tsum_congr fun y ↦ ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun x ↦ mul_assoc _ _ _
    _ = ∑' x : ι, ∑' y : κ, μ x * (K x y * f y) := tsum_comm
    _ = ∑' x : ι, μ x * ∑' y : κ, K x y * f y := tsum_congr fun _ ↦ ENNReal.tsum_mul_left

private lemma tsum_map_ennreal {ι κ : Type*} (μ : PMF ι) (g : ι → κ) (f : κ → ℝ≥0∞) :
    ∑' y : κ, (μ.map g) y * f y = ∑' x : ι, μ x * f (g x) := by
  rw [← PMF.bind_pure_comp, tsum_bind_ennreal]
  refine tsum_congr fun x ↦ congrArg (μ x * ·) ?_
  classical
  rw [tsum_eq_single (g x)] <;> simp_all

private lemma tsum_iidPMF_sum_ennreal (k : ℕ) (ν : PMF β) (c : β → ℝ≥0∞) :
    ∑' fails : Fin k → β, iidPMF k ν fails * ∑ i : Fin k, c (fails i) =
      (k : ℝ≥0∞) * ∑' b : β, ν b * c b := by
  have hfin : ∑' fails : Fin k → β, ∑ i : Fin k, iidPMF k ν fails * c (fails i) =
      ∑ i : Fin k, ∑' fails : Fin k → β, iidPMF k ν fails * c (fails i) := by
    calc
      ∑' fails : Fin k → β, ∑ i : Fin k, iidPMF k ν fails * c (fails i)
          = ∑' fails : Fin k → β, ∑' i : Fin k, iidPMF k ν fails * c (fails i) :=
            tsum_congr fun _ ↦ (tsum_fintype _).symm
      _ = ∑' i : Fin k, ∑' fails : Fin k → β, iidPMF k ν fails * c (fails i) := tsum_comm
      _ = ∑ i : Fin k, ∑' fails : Fin k → β, iidPMF k ν fails * c (fails i) := tsum_fintype _
  calc
    ∑' fails : Fin k → β, iidPMF k ν fails * ∑ i : Fin k, c (fails i)
        = ∑' fails : Fin k → β, ∑ i : Fin k, iidPMF k ν fails * c (fails i) :=
          tsum_congr fun _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i : Fin k, ∑' fails : Fin k → β, iidPMF k ν fails * c (fails i) := hfin
    _ = ∑ i : Fin k, ∑' b : β, ((iidPMF k ν).map (fun fails ↦ fails i)) b * c b :=
          Finset.sum_congr rfl fun i _ ↦ (tsum_map_ennreal (iidPMF k ν) (fun f ↦ f i) c).symm
    _ = ∑ _i : Fin k, ∑' b : β, ν b * c b :=
          Finset.sum_congr rfl fun i _ ↦ by rw [PMF.map_eval_iidPMF]
    _ = (k : ℝ≥0∞) * ∑' b : β, ν b * c b := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Exact `ℝ≥0∞`-valued Wald stopping identity on arbitrary `β : Type*` without countability or
summability hypotheses: the `PMF.retryTracePMF` expectation of accumulated nonnegative extended
costs `ecost : β → ℝ≥0∞` equals `(∑' b, round b * ecost b) / (1 - round.map decode none)`. -/
theorem tsum_traceCost_ennreal_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (ecost : β → ℝ≥0∞) :
    ∑' t : RetryTrace β,
        retryTracePMF round decode hacc t * ((∑ i : Fin t.1, ecost (t.2.1 i)) + ecost t.2.2) =
      (∑' b : β, round b * ecost b) / (1 - round.map decode none) := by
  let q := round.map decode none
  let p := 1 - q
  have hp0 : 0 < p := tsub_pos_of_lt hacc
  have hp1 : p ≤ 1 := tsub_le_self
  let sFail := ∑' b : β, ({b : β | decode b = none}).indicator round b * ecost b
  let sAcc := ∑' b : β, ({b : β | (decode b).isSome}).indicator round b * ecost b
  have hsplit_round : sFail + sAcc = ∑' b : β, round b * ecost b := by
    rw [← tsum_add]
    refine tsum_congr fun b ↦ ?_
    cases hb : decode b with
    | none => rw [Set.indicator_of_mem hb, Set.indicator_of_notMem (by simp [hb]),
        zero_mul, add_zero]
    | some _ => rw [Set.indicator_of_notMem (by simp [hb]), Set.indicator_of_mem (by simp [hb]),
        zero_mul, zero_add]
  have hEacc : ∑' last : β, retryAcceptPMF round decode hacc last * ecost last = sAcc * p⁻¹ := by
    calc
      ∑' last : β, retryAcceptPMF round decode hacc last * ecost last
          = ∑' last : β, ({b : β | (decode b).isSome}).indicator round last * ecost last * p⁻¹ :=
            tsum_congr fun last ↦ by
              rw [retryAcceptPMF_def, PMF.filter_apply, tsum_indicator_isSome_eq_one_sub_map_none]
              ring
      _ = sAcc * p⁻¹ := ENNReal.tsum_mul_right
  have hEfail : ∑' b : β, retryFailPMF round decode b * ecost b =
      if q = 0 then ∑' b : β, round b * ecost b else sFail * q⁻¹ := by
    by_cases hq0 : q = 0
    · rw [ite_eq_left hq0]
      exact tsum_congr fun b ↦ by rw [retryFailPMF_def, dite_eq_right (not_not.mpr hq0)]
    · rw [ite_eq_right hq0, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun b ↦ by
        rw [retryFailPMF_def, dite_eq_left hq0, PMF.filter_apply,
          tsum_indicator_eq_none_eq_map_none]
        ring
  have hinner_last : ∀ (k : ℕ) (fails : Fin k → β),
      ∑' last : β, retryAcceptPMF round decode hacc last *
          ((∑ i : Fin k, ecost (fails i)) + ecost last) =
        (∑ i : Fin k, ecost (fails i)) + sAcc * p⁻¹ := fun k fails ↦ by
    rw [tsum_congr fun _ ↦ mul_add _ _ _, tsum_add, ENNReal.tsum_mul_right, hEacc,
      (retryAcceptPMF round decode hacc).tsum_coe, one_mul]
  have hinner_fails : ∀ k : ℕ,
      ∑' fails : Fin k → β, iidPMF k (retryFailPMF round decode) fails *
          ((∑ i : Fin k, ecost (fails i)) + sAcc * p⁻¹) =
        (k : ℝ≥0∞) * (∑' b : β, retryFailPMF round decode b * ecost b) + sAcc * p⁻¹ := fun k ↦ by
    rw [tsum_congr fun _ ↦ mul_add _ _ _, tsum_add, tsum_iidPMF_sum_ennreal, ENNReal.tsum_mul_right,
      (iidPMF k (retryFailPMF round decode)).tsum_coe, one_mul]
  have hmain : ∑' t : RetryTrace β,
        retryTracePMF round decode hacc t * ((∑ i : Fin t.1, ecost (t.2.1 i)) + ecost t.2.2) =
      ∑' k : ℕ, geometricPMF p hp0 hp1 k *
        ((k : ℝ≥0∞) * (∑' b : β, retryFailPMF round decode b * ecost b) + sAcc * p⁻¹) := by
    rw [retryTracePMF_def, tsum_bind_ennreal]
    refine tsum_congr fun k ↦ congrArg (geometricPMF p hp0 hp1 k * ·) ?_
    rw [tsum_bind_ennreal]
    calc
      ∑' fails : Fin k → β, iidPMF k (retryFailPMF round decode) fails *
            ∑' t : RetryTrace β,
              ((retryAcceptPMF round decode hacc).map fun last ↦ ⟨k, (fails, last)⟩) t *
                ((∑ i : Fin t.1, ecost (t.2.1 i)) + ecost t.2.2)
          = ∑' fails : Fin k → β, iidPMF k (retryFailPMF round decode) fails *
              ((∑ i : Fin k, ecost (fails i)) + sAcc * p⁻¹) :=
            tsum_congr fun fails ↦ congrArg _
              ((tsum_map_ennreal _ _ _).trans (hinner_last k fails))
      _ = (k : ℝ≥0∞) * (∑' b : β, retryFailPMF round decode b * ecost b) + sAcc * p⁻¹ :=
            hinner_fails k
  have hgeom_sum : ∑' k : ℕ, geometricPMF p hp0 hp1 k *
      ((k : ℝ≥0∞) * (∑' b : β, retryFailPMF round decode b * ecost b) + sAcc * p⁻¹) =
      ((1 - p) * p⁻¹) * (∑' b : β, retryFailPMF round decode b * ecost b) + sAcc * p⁻¹ := by
    calc
      ∑' k : ℕ, geometricPMF p hp0 hp1 k *
            ((k : ℝ≥0∞) * (∑' b : β, retryFailPMF round decode b * ecost b) + sAcc * p⁻¹)
          = (∑' k : ℕ, geometricPMF p hp0 hp1 k * (k : ℝ≥0∞) *
              (∑' b : β, retryFailPMF round decode b * ecost b)) +
              (∑' k : ℕ, geometricPMF p hp0 hp1 k * (sAcc * p⁻¹)) := by
            rw [← tsum_add]; exact tsum_congr fun k ↦ by ring
      _ = ((1 - p) * p⁻¹) * (∑' b : β, retryFailPMF round decode b * ecost b) + sAcc * p⁻¹ := by
            rw [ENNReal.tsum_mul_right, tsum_mul_geometricPMF_ennreal p hp0 hp1,
              ENNReal.tsum_mul_right, (geometricPMF p hp0 hp1).tsum_coe, one_mul]
  rw [hmain, hgeom_sum, hEfail]
  have h1p : 1 - p = q := ENNReal.sub_sub_cancel ENNReal.one_ne_top hacc.le
  rw [h1p]
  by_cases hq0 : q = 0
  · have hp_one : p = 1 := by simp [p, q, hq0]
    have hp_rhs : 1 - round.map decode none = 1 := hp_one
    have hsFail0 : sFail = 0 := by
      refine tsum_eq_zero_iff.mpr fun b ↦ ?_
      by_cases hb : decode b = none
      · rw [Set.indicator_of_mem hb,
          apply_eq_zero_of_decode_eq_none_of_map_none_eq_zero hq0 hb, zero_mul]
      · rw [Set.indicator_of_notMem hb, zero_mul]
    rw [ite_eq_left hq0, hq0, hp_one, hp_rhs, inv_one, zero_mul, zero_mul, zero_add, mul_one,
      div_one, ← hsplit_round, hsFail0, zero_add]
  · have hq_top : q ≠ ⊤ := (round.map decode).apply_ne_top none
    rw [ite_eq_right hq0]
    calc
      q * p⁻¹ * (sFail * q⁻¹) + sAcc * p⁻¹
          = (q * q⁻¹) * (sFail * p⁻¹) + sAcc * p⁻¹ := by ring
      _ = (sFail + sAcc) * p⁻¹ := by
            rw [ENNReal.mul_inv_cancel hq0 hq_top, one_mul, add_mul]
      _ = (∑' b : β, round b * ecost b) / p := by rw [hsplit_round, div_eq_mul_inv]

/-- `ℝ≥0∞`-valued Wald stopping identity for `ENNReal.ofReal (traceCost cost t)` whenever
`0 ≤ cost b` everywhere. -/
theorem tsum_ofReal_traceCost_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) {cost : β → ℝ} (hcost : ∀ b, 0 ≤ cost b) :
    ∑' t : RetryTrace β,
        retryTracePMF round decode hacc t * ENNReal.ofReal (traceCost cost t) =
      (∑' b : β, round b * ENNReal.ofReal (cost b)) / (1 - round.map decode none) := by
  have hpt : ∀ t : RetryTrace β,
      ENNReal.ofReal (traceCost cost t) =
        (∑ i : Fin t.1, ENNReal.ofReal (cost (t.2.1 i))) + ENNReal.ofReal (cost t.2.2) := by
    intro t
    rw [traceCost_def,
      ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ hcost (t.2.1 i)) (hcost t.2.2),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hcost (t.2.1 i)]
  simp_rw [hpt]
  exact tsum_traceCost_ennreal_retryTracePMF round decode hacc (fun b ↦ ENNReal.ofReal (cost b))

private lemma tsum_round_mul_ofReal_eq (round : PMF β) {cost : β → ℝ}
    (hcost : ∀ b, 0 ≤ cost b) (hsum : Summable (fun b ↦ (round b).toReal * cost b)) :
    ∑' b : β, round b * ENNReal.ofReal (cost b) =
      ENNReal.ofReal (∑' b : β, (round b).toReal * cost b) := by
  have hpt : ∀ b : β,
      round b * ENNReal.ofReal (cost b) = ENNReal.ofReal ((round b).toReal * cost b) := by
    intro b
    conv_lhs => rw [← ENNReal.ofReal_toReal (round.apply_ne_top b)]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [hpt]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (hcost b)) hsum).symm

/-- Summability of `traceCost` against `PMF.retryTracePMF` on an arbitrary type `β` whenever
`cost` is nonnegative and integrable against `round`. -/
theorem summable_traceCost_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) {cost : β → ℝ} (hcost : ∀ b, 0 ≤ cost b)
    (hsum : Summable (fun b ↦ (round b).toReal * cost b)) :
    Summable (fun t : RetryTrace β ↦
      (retryTracePMF round decode hacc t).toReal * traceCost cost t) := by
  have hne_top : ∑' t : RetryTrace β,
      retryTracePMF round decode hacc t * ENNReal.ofReal (traceCost cost t) ≠ ⊤ := by
    rw [tsum_ofReal_traceCost_retryTracePMF round decode hacc hcost,
      tsum_round_mul_ofReal_eq round hcost hsum]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (tsub_pos_of_lt hacc).ne'
  refine (ENNReal.summable_toReal hne_top).congr fun t ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (traceCost_nonneg hcost t)]

/-- Exact Wald / geometric-stopping expected cost identity: for any nonnegative per-round cost
`cost : β → ℝ` with summable single-round expectation, the total expected cost over a stopped
execution trace equals `(∑' b, (round b).toReal * cost b) / (1 - (round.map decode none).toReal)`.
-/
theorem tsum_traceCost_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) {cost : β → ℝ} (hcost : ∀ b, 0 ≤ cost b)
    (hsum : Summable (fun b ↦ (round b).toReal * cost b)) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * traceCost cost t =
      (∑' b : β, (round b).toReal * cost b) / (1 - (round.map decode none).toReal) := by
  have hpt : (fun t : RetryTrace β ↦
        (retryTracePMF round decode hacc t).toReal * traceCost cost t) =
      fun t ↦ (retryTracePMF round decode hacc t * ENNReal.ofReal (traceCost cost t)).toReal := by
    ext t
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (traceCost_nonneg hcost t)]
  have hfin : ∀ t : RetryTrace β,
      retryTracePMF round decode hacc t * ENNReal.ofReal (traceCost cost t) ≠ ⊤ := fun t ↦
    ENNReal.mul_ne_top ((retryTracePMF round decode hacc).apply_ne_top t) ENNReal.ofReal_ne_top
  rw [hpt, ← ENNReal.tsum_toReal_eq hfin,
    tsum_ofReal_traceCost_retryTracePMF round decode hacc hcost,
    tsum_round_mul_ofReal_eq round hcost hsum, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (tsum_nonneg fun b ↦ mul_nonneg ENNReal.toReal_nonneg (hcost b)),
    ENNReal.toReal_sub_of_le hacc.le ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Bounded nonnegative functions are automatically integrable against any `PMF β`. -/
lemma summable_toReal_mul_of_nonneg_of_le (μ : PMF β) {cost : β → ℝ}
    (hcost : ∀ b, 0 ≤ cost b) {C : ℝ} (hC : ∀ b, cost b ≤ C) :
    Summable (fun b ↦ (μ b).toReal * cost b) := by
  have hμ : Summable (fun b : β ↦ (μ b).toReal) :=
    ENNReal.summable_toReal (μ.tsum_coe_ne_top)
  exact Summable.of_nonneg_of_le
    (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (hcost b))
    (fun b ↦ mul_le_mul_of_nonneg_left (hC b) ENNReal.toReal_nonneg)
    (hμ.mul_right C)

/-- Automatic summability of `traceCost` against `PMF.retryTracePMF` for bounded nonnegative
costs. -/
theorem summable_traceCost_retryTracePMF_of_bdd (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) {cost : β → ℝ} (hcost : ∀ b, 0 ≤ cost b)
    {C : ℝ} (hC : ∀ b, cost b ≤ C) :
    Summable (fun t : RetryTrace β ↦
      (retryTracePMF round decode hacc t).toReal * traceCost cost t) :=
  summable_traceCost_retryTracePMF round decode hacc hcost
    (summable_toReal_mul_of_nonneg_of_le round hcost hC)

/-- Exact Wald expected cost identity for bounded nonnegative per-round costs. -/
theorem tsum_traceCost_retryTracePMF_of_bdd (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) {cost : β → ℝ} (hcost : ∀ b, 0 ≤ cost b)
    {C : ℝ} (hC : ∀ b, cost b ≤ C) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * traceCost cost t =
      (∑' b : β, (round b).toReal * cost b) / (1 - (round.map decode none).toReal) :=
  tsum_traceCost_retryTracePMF round decode hacc hcost
    (summable_toReal_mul_of_nonneg_of_le round hcost hC)

/-- Upper bound on expected trace cost from an upper bound on single-round expected cost and a
positive lower bound on the acceptance probability. -/
theorem tsum_traceCost_retryTracePMF_le (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) {cost : β → ℝ} (hcost : ∀ b, 0 ≤ cost b)
    (hsum : Summable (fun b ↦ (round b).toReal * cost b)) {B p_acc : ℝ}
    (hp_acc : 0 < p_acc) (hB : ∑' b : β, (round b).toReal * cost b ≤ B)
    (hacc_lb : p_acc ≤ 1 - (round.map decode none).toReal) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * traceCost cost t ≤
      B / p_acc := by
  rw [tsum_traceCost_retryTracePMF round decode hacc hcost hsum, div_eq_mul_inv, div_eq_mul_inv]
  have hreal_lt : (round.map decode none).toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hacc
  have h1q : 0 < 1 - (round.map decode none).toReal := sub_pos.mpr hreal_lt
  have hS_nonneg : 0 ≤ ∑' b : β, (round b).toReal * cost b :=
    tsum_nonneg fun b ↦ mul_nonneg ENNReal.toReal_nonneg (hcost b)
  exact mul_le_mul hB ((inv_le_inv₀ h1q hp_acc).mpr hacc_lb)
    (inv_nonneg.mpr h1q.le) (hS_nonneg.trans hB)

/-- Automatic summability of total round count `(t.1 : ℝ) + 1` under `PMF.retryTracePMF`. -/
theorem summable_traceLength_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    Summable (fun t : RetryTrace β ↦
      (retryTracePMF round decode hacc t).toReal * ((t.1 : ℝ) + 1)) := by
  have hs := summable_traceCost_retryTracePMF_of_bdd round decode hacc
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  refine hs.congr fun t ↦ ?_
  rw [traceCost_const_one]

/-- Expected number of rounds executed in a stopped retry trace equals the reciprocal acceptance
probability `(1 - (round.map decode none).toReal)⁻¹`. -/
theorem tsum_traceLength_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * ((t.1 : ℝ) + 1) =
      (1 - (round.map decode none).toReal)⁻¹ := by
  have h1 := tsum_traceCost_retryTracePMF_of_bdd round decode hacc
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simp_rw [traceCost_const_one, mul_one] at h1
  have hsum_round : ∑' b : β, (round b).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun b ↦ round.apply_ne_top b), round.tsum_coe, ENNReal.toReal_one]
  rwa [hsum_round, one_div] at h1

/-- Expected round count written in terms of `PMF.traceLength`. -/
theorem tsum_traceLength_retryTracePMF_eq_traceLength (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * (traceLength t : ℝ) =
      (1 - (round.map decode none).toReal)⁻¹ := by
  simpa only [← traceCost_const_one_eq_traceLength, traceCost_const_one] using
    tsum_traceLength_retryTracePMF round decode hacc

/-- Bridging expected trace length to `ProbabilityTheory.tsum_add_one_mul_geometricMeasure` from
`PaperLib.Probability.MonteCarlo.RejectionSampling`. -/
theorem tsum_traceLength_retryTracePMF_eq_tsum_geometricMeasure (round : PMF β)
    (decode : β → Option α) (hacc : round.map decode none < 1) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * ((t.1 : ℝ) + 1) =
      ∑' k : ℕ, ((k : ℝ) + 1) *
        ((1 - (geometricUnitInterval (1 - round.map decode none) tsub_le_self : ℝ)) ^ k *
          (geometricUnitInterval (1 - round.map decode none) tsub_le_self : ℝ)) := by
  rw [tsum_traceLength_retryTracePMF,
    ProbabilityTheory.tsum_add_one_mul_geometricMeasure
      (geometricUnitInterval_ne_zero (tsub_pos_of_lt hacc) tsub_le_self)]
  rw [geometricUnitInterval_def, ENNReal.toReal_sub_of_le hacc.le ENNReal.one_ne_top,
    ENNReal.toReal_one, one_div]

/-- Bridging expected trace length to `ProbabilityTheory.integral_add_one_geometricMeasure` over
the failure-count marginal measure. -/
theorem tsum_traceLength_retryTracePMF_eq_integral_geometricMeasure (round : PMF β)
    (decode : β → Option α) (hacc : round.map decode none < 1) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * ((t.1 : ℝ) + 1) =
      ∫ k : ℕ, ((k : ℝ) + 1) ∂((retryTracePMF round decode hacc).map Sigma.fst).toMeasure := by
  rw [toMeasure_map_fst_retryTracePMF,
    ProbabilityTheory.integral_add_one_geometricMeasure
      (geometricUnitInterval_ne_zero (tsub_pos_of_lt hacc) tsub_le_self),
    tsum_traceLength_retryTracePMF, geometricUnitInterval_def,
    ENNReal.toReal_sub_of_le hacc.le ENNReal.one_ne_top, ENNReal.toReal_one, one_div]

/-- Automatic summability of event-entry counts `PMF.traceEventCount S` under
`PMF.retryTracePMF` for any subset `S : Set β`. -/
theorem summable_traceEventCount_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (S : Set β) :
    Summable (fun t : RetryTrace β ↦
      (retryTracePMF round decode hacc t).toReal * traceEventCount S t) :=
  summable_traceCost_retryTracePMF_of_bdd round decode hacc
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))

/-- Exact expected event-entry count across a stopped execution trace: for any `S : Set β`,
counts both rejected and accepted entries into `S` and equals
`(∑' b, (S.indicator round b).toReal) / (1 - (round.map decode none).toReal)`. -/
theorem tsum_traceEventCount_retryTracePMF (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (S : Set β) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * traceEventCount S t =
      (∑' b : β, (S.indicator round b).toReal) / (1 - (round.map decode none).toReal) := by
  have hpt : ∀ b : β,
      (round b).toReal * S.indicator (fun _ ↦ (1 : ℝ)) b = (S.indicator round b).toReal := by
    intro b
    by_cases hb : b ∈ S <;> simp [hb]
  have h1 := tsum_traceCost_retryTracePMF_of_bdd round decode hacc
    (cost := S.indicator (fun _ ↦ (1 : ℝ)))
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
  simpa only [← traceEventCount_def, hpt] using h1

/-- Real-valued sum of indicator probabilities matches `(μ.toOuterMeasure S).toReal`. -/
lemma tsum_toReal_indicator_eq_toOuterMeasure (μ : PMF β) (S : Set β) :
    ∑' b : β, (S.indicator μ b).toReal = (μ.toOuterMeasure S).toReal := by
  have hfin : ∀ b : β, S.indicator μ b ≠ ⊤ := fun b ↦
    ne_top_of_le_ne_top (μ.apply_ne_top b) (Set.indicator_apply_le fun _ ↦ le_rfl)
  rw [← ENNReal.tsum_toReal_eq hfin, μ.toOuterMeasure_apply]

/-- Expected event-entry upper bound: whenever single-round probability of entering `S` is at
most `p_S` and single-round acceptance probability is at least `p_acc > 0`, the expected number
of entries into `S` across the entire retry execution is at most `p_S / p_acc`. -/
theorem tsum_traceEventCount_retryTracePMF_le (round : PMF β) (decode : β → Option α)
    (hacc : round.map decode none < 1) (S : Set β) {p_S p_acc : ℝ}
    (hp_acc : 0 < p_acc) (hS : ∑' b : β, (S.indicator round b).toReal ≤ p_S)
    (hacc_lb : p_acc ≤ 1 - (round.map decode none).toReal) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * traceEventCount S t ≤
      p_S / p_acc := by
  have hpt : ∀ b : β, (round b).toReal * S.indicator (fun _ ↦ (1 : ℝ)) b =
      (S.indicator round b).toReal := fun b ↦ by
    by_cases hb : b ∈ S <;> simp [hb]
  have hsum : Summable (fun b : β ↦ (round b).toReal * S.indicator (fun _ ↦ (1 : ℝ)) b) :=
    summable_toReal_mul_of_nonneg_of_le round
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
  exact tsum_traceCost_retryTracePMF_le round decode hacc
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hsum hp_acc
    (by simpa only [hpt] using hS) hacc_lb

/-- Expected event-entry upper bound phrased via `(round.toOuterMeasure S).toReal ≤ p_S`. -/
theorem tsum_traceEventCount_retryTracePMF_le_of_toOuterMeasure (round : PMF β)
    (decode : β → Option α) (hacc : round.map decode none < 1) (S : Set β) {p_S p_acc : ℝ}
    (hp_acc : 0 < p_acc) (hS : (round.toOuterMeasure S).toReal ≤ p_S)
    (hacc_lb : p_acc ≤ 1 - (round.map decode none).toReal) :
    ∑' t : RetryTrace β, (retryTracePMF round decode hacc t).toReal * traceEventCount S t ≤
      p_S / p_acc :=
  tsum_traceEventCount_retryTracePMF_le round decode hacc S hp_acc
    ((tsum_toReal_indicator_eq_toOuterMeasure round S).trans_le hS) hacc_lb

section TwoStage

private lemma tsum_inner_mul_steps_eq_ofReal (outer : PMF γ)
    (inner : γ → PMF (Option α × ℕ))
    (hinner : ∀ c ∈ outer.support,
      Summable (fun p : Option α × ℕ ↦ (inner c p).toReal * (p.2 : ℝ)))
    (c : γ) :
    outer c * (∑' p : Option α × ℕ, inner c p * (p.2 : ℝ≥0∞)) =
      ENNReal.ofReal ((outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ)) := by
  by_cases hc : c ∈ outer.support
  · have hpt : ∀ p : Option α × ℕ,
        inner c p * (p.2 : ℝ≥0∞) = ENNReal.ofReal ((inner c p).toReal * (p.2 : ℝ)) := by
      intro p
      conv_lhs => rw [← ENNReal.ofReal_toReal ((inner c).apply_ne_top p)]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_natCast]
    have hnn : ∀ p : Option α × ℕ, 0 ≤ (inner c p).toReal * (p.2 : ℝ) :=
      fun p ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg p.2)
    have hsum_eq : ∑' p : Option α × ℕ, inner c p * (p.2 : ℝ≥0∞) =
        ENNReal.ofReal (∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ)) := by
      simp_rw [hpt]
      exact (ENNReal.ofReal_tsum_of_nonneg hnn (hinner c hc)).symm
    rw [hsum_eq]
    conv_lhs => rw [← ENNReal.ofReal_toReal (outer.apply_ne_top c)]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · have hc0 : outer c = 0 := (outer.apply_eq_zero_iff c).mpr hc
    simp [hc0]

/-- Summability of expected inner steps under the two-stage round distribution `outer.bind inner`.
-/
lemma summable_bind_innerSteps (outer : PMF γ) (inner : γ → PMF (Option α × ℕ))
    (hinner : ∀ c ∈ outer.support,
      Summable (fun p : Option α × ℕ ↦ (inner c p).toReal * (p.2 : ℝ)))
    (houter : Summable
      (fun c : γ ↦ (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ))) :
    Summable (fun p : Option α × ℕ ↦ ((outer.bind inner) p).toReal * (p.2 : ℝ)) := by
  have hnn : ∀ c : γ,
      0 ≤ (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ) := fun c ↦
    mul_nonneg ENNReal.toReal_nonneg
      (tsum_nonneg fun p ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg p.2))
  have hne_top : ∑' p : Option α × ℕ, (outer.bind inner) p * (p.2 : ℝ≥0∞) ≠ ⊤ := by
    rw [tsum_bind_ennreal outer inner (fun p ↦ (p.2 : ℝ≥0∞))]
    simp_rw [tsum_inner_mul_steps_eq_ofReal outer inner hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn houter]; exact ENNReal.ofReal_ne_top
  refine (ENNReal.summable_toReal hne_top).congr fun p ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Disintegration of expected inner steps under a two-stage round `outer.bind inner`. -/
theorem tsum_bind_innerSteps (outer : PMF γ) (inner : γ → PMF (Option α × ℕ))
    (hinner : ∀ c ∈ outer.support,
      Summable (fun p : Option α × ℕ ↦ (inner c p).toReal * (p.2 : ℝ)))
    (houter : Summable
      (fun c : γ ↦ (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ))) :
    ∑' p : Option α × ℕ, ((outer.bind inner) p).toReal * (p.2 : ℝ) =
      ∑' c : γ, (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ) := by
  have hnn : ∀ c : γ,
      0 ≤ (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ) := fun c ↦
    mul_nonneg ENNReal.toReal_nonneg
      (tsum_nonneg fun p ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg p.2))
  have hpt : (fun p : Option α × ℕ ↦ ((outer.bind inner) p).toReal * (p.2 : ℝ)) =
      fun p ↦ ((outer.bind inner) p * (p.2 : ℝ≥0∞)).toReal :=
    funext fun p ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hfin : ∀ p : Option α × ℕ, (outer.bind inner) p * (p.2 : ℝ≥0∞) ≠ ⊤ := fun p ↦
    ENNReal.mul_ne_top ((outer.bind inner).apply_ne_top p) (ENNReal.natCast_ne_top p.2)
  rw [hpt, ← ENNReal.tsum_toReal_eq hfin, tsum_bind_ennreal outer inner (fun p ↦ (p.2 : ℝ≥0∞))]
  simp_rw [tsum_inner_mul_steps_eq_ofReal outer inner hinner]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn houter, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Summability of total expected inner steps across a stopped two-stage retry execution. -/
theorem summable_traceCost_bind_inner (outer : PMF γ) (inner : γ → PMF (Option α × ℕ))
    (hacc : (outer.bind inner).map Prod.fst none < 1)
    (hinner : ∀ c ∈ outer.support,
      Summable (fun p : Option α × ℕ ↦ (inner c p).toReal * (p.2 : ℝ)))
    (houter : Summable
      (fun c : γ ↦ (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ))) :
    Summable (fun t : RetryTrace (Option α × ℕ) ↦
      (retryTracePMF (outer.bind inner) Prod.fst hacc t).toReal *
        traceCost (fun p ↦ (p.2 : ℝ)) t) :=
  summable_traceCost_retryTracePMF (outer.bind inner) Prod.fst hacc
    (fun p ↦ Nat.cast_nonneg p.2) (summable_bind_innerSteps outer inner hinner houter)

/-- Two-stage / inner-subroutine expected cost theorem: when each round samples `c ~ outer` and
runs `inner c : PMF (Option α × ℕ)` returning `(outcome, steps)`, the total expected inner steps
across the full retry execution equals the expected inner steps per outer round divided by the
acceptance probability `1 - ((outer.bind inner).map Prod.fst none).toReal`. -/
theorem tsum_traceCost_bind_inner (outer : PMF γ) (inner : γ → PMF (Option α × ℕ))
    (hacc : (outer.bind inner).map Prod.fst none < 1)
    (hinner : ∀ c ∈ outer.support,
      Summable (fun p : Option α × ℕ ↦ (inner c p).toReal * (p.2 : ℝ)))
    (houter : Summable
      (fun c : γ ↦ (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ))) :
    ∑' t : RetryTrace (Option α × ℕ),
        (retryTracePMF (outer.bind inner) Prod.fst hacc t).toReal *
          traceCost (fun p ↦ (p.2 : ℝ)) t =
      (∑' c : γ, (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ)) /
        (1 - ((outer.bind inner).map Prod.fst none).toReal) := by
  rw [tsum_traceCost_retryTracePMF (outer.bind inner) Prod.fst hacc
      (fun p ↦ Nat.cast_nonneg p.2) (summable_bind_innerSteps outer inner hinner houter),
    tsum_bind_innerSteps outer inner hinner houter]

private lemma summable_of_pmf_mul_le {ι : Type*} (μ : PMF ι) (g : ι → ℝ) (hg0 : ∀ i, 0 ≤ g i)
    (C : ℝ) (hC : ∀ i ∈ μ.support, g i ≤ C) :
    Summable (fun i ↦ (μ i).toReal * g i) ∧ ∑' i : ι, (μ i).toReal * g i ≤ C := by
  have hμ : Summable (fun i : ι ↦ (μ i).toReal) := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hle : ∀ i : ι, (μ i).toReal * g i ≤ (μ i).toReal * C := fun i ↦ by
    by_cases hi : i ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hC i hi) ENNReal.toReal_nonneg
    · have hi0 : μ i = 0 := (μ.apply_eq_zero_iff i).mpr hi
      simp [hi0]
  have hs : Summable (fun i : ι ↦ (μ i).toReal * g i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 i)) hle
      (hμ.mul_right C)
  refine ⟨hs, (hs.tsum_le_tsum hle (hμ.mul_right C)).trans_eq ?_⟩
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun i ↦ μ.apply_ne_top i), μ.tsum_coe,
    ENNReal.toReal_one, one_mul]

private lemma summable_inner_of_bdd (ν : PMF (Option α × ℕ)) {M : ℕ}
    (hM : ∀ p ∈ ν.support, p.2 ≤ M) :
    Summable (fun p : Option α × ℕ ↦ (ν p).toReal * (p.2 : ℝ)) :=
  (summable_of_pmf_mul_le ν (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2) (M : ℝ)
    (fun p hp ↦ Nat.cast_le.mpr (hM p hp))).1

private lemma tsum_inner_le_of_bdd (ν : PMF (Option α × ℕ)) {M : ℕ}
    (hM : ∀ p ∈ ν.support, p.2 ≤ M) :
    ∑' p : Option α × ℕ, (ν p).toReal * (p.2 : ℝ) ≤ (M : ℝ) :=
  (summable_of_pmf_mul_le ν (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2) (M : ℝ)
    (fun p hp ↦ Nat.cast_le.mpr (hM p hp))).2

private lemma summable_outer_of_inner_le (outer : PMF γ) (inner : γ → PMF (Option α × ℕ))
    {C : ℝ} (hinner_le : ∀ c ∈ outer.support,
      ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ) ≤ C) :
    Summable (fun c : γ ↦
      (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ)) ∧
      ∑' c : γ, (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ) ≤ C :=
  summable_of_pmf_mul_le outer
    (fun c ↦ ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ))
    (fun _ ↦ tsum_nonneg fun p ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg p.2))
    C hinner_le

/-- Automatic summability of total expected inner steps under a uniform step bound on support. -/
theorem summable_traceCost_bind_inner_of_bdd (outer : PMF γ)
    (inner : γ → PMF (Option α × ℕ)) (hacc : (outer.bind inner).map Prod.fst none < 1)
    {M : ℕ} (hM : ∀ c ∈ outer.support, ∀ p ∈ (inner c).support, p.2 ≤ M) :
    Summable (fun t : RetryTrace (Option α × ℕ) ↦
      (retryTracePMF (outer.bind inner) Prod.fst hacc t).toReal *
        traceCost (fun p ↦ (p.2 : ℝ)) t) :=
  summable_traceCost_bind_inner outer inner hacc
    (fun c hc ↦ summable_inner_of_bdd (inner c) (hM c hc))
    (summable_outer_of_inner_le outer inner
      (fun c hc ↦ tsum_inner_le_of_bdd (inner c) (hM c hc))).1

/-- Exact two-stage expected inner-step identity under a uniform step bound on support. -/
theorem tsum_traceCost_bind_inner_of_bdd (outer : PMF γ)
    (inner : γ → PMF (Option α × ℕ)) (hacc : (outer.bind inner).map Prod.fst none < 1)
    {M : ℕ} (hM : ∀ c ∈ outer.support, ∀ p ∈ (inner c).support, p.2 ≤ M) :
    ∑' t : RetryTrace (Option α × ℕ),
        (retryTracePMF (outer.bind inner) Prod.fst hacc t).toReal *
          traceCost (fun p ↦ (p.2 : ℝ)) t =
      (∑' c : γ, (outer c).toReal * ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ)) /
        (1 - ((outer.bind inner).map Prod.fst none).toReal) :=
  tsum_traceCost_bind_inner outer inner hacc
    (fun c hc ↦ summable_inner_of_bdd (inner c) (hM c hc))
    (summable_outer_of_inner_le outer inner
      (fun c hc ↦ tsum_inner_le_of_bdd (inner c) (hM c hc))).1

/-- Upper bound on total expected inner steps when every `c ∈ outer.support` has expected inner
steps at most `C` and single-round acceptance probability is at least `p_acc > 0`. -/
theorem tsum_traceCost_bind_inner_le (outer : PMF γ) (inner : γ → PMF (Option α × ℕ))
    (hacc : (outer.bind inner).map Prod.fst none < 1)
    (hinner : ∀ c ∈ outer.support,
      Summable (fun p : Option α × ℕ ↦ (inner c p).toReal * (p.2 : ℝ)))
    {C p_acc : ℝ} (hinner_le : ∀ c ∈ outer.support,
      ∑' p : Option α × ℕ, (inner c p).toReal * (p.2 : ℝ) ≤ C)
    (hp_acc : 0 < p_acc)
    (hacc_lb : p_acc ≤ 1 - ((outer.bind inner).map Prod.fst none).toReal) :
    ∑' t : RetryTrace (Option α × ℕ),
        (retryTracePMF (outer.bind inner) Prod.fst hacc t).toReal *
          traceCost (fun p ↦ (p.2 : ℝ)) t ≤
      C / p_acc := by
  obtain ⟨houter, hround_le⟩ := summable_outer_of_inner_le outer inner hinner_le
  rw [← tsum_bind_innerSteps outer inner hinner houter] at hround_le
  exact tsum_traceCost_retryTracePMF_le (outer.bind inner) Prod.fst hacc
    (fun p ↦ Nat.cast_nonneg p.2) (summable_bind_innerSteps outer inner hinner houter)
    hp_acc hround_le hacc_lb

/-- Upper bound on total expected inner steps under a uniform step bound `M` on support and a
positive lower bound `p_acc` on the acceptance probability. -/
theorem tsum_traceCost_bind_inner_le_of_bdd (outer : PMF γ)
    (inner : γ → PMF (Option α × ℕ)) (hacc : (outer.bind inner).map Prod.fst none < 1)
    {M : ℕ} (hM : ∀ c ∈ outer.support, ∀ p ∈ (inner c).support, p.2 ≤ M)
    {p_acc : ℝ} (hp_acc : 0 < p_acc)
    (hacc_lb : p_acc ≤ 1 - ((outer.bind inner).map Prod.fst none).toReal) :
    ∑' t : RetryTrace (Option α × ℕ),
        (retryTracePMF (outer.bind inner) Prod.fst hacc t).toReal *
          traceCost (fun p ↦ (p.2 : ℝ)) t ≤
      (M : ℝ) / p_acc :=
  tsum_traceCost_bind_inner_le outer inner hacc
    (fun c hc ↦ summable_inner_of_bdd (inner c) (hM c hc))
    (fun c hc ↦ tsum_inner_le_of_bdd (inner c) (hM c hc)) hp_acc hacc_lb

end TwoStage

end WaldIdentities

section Witnesses

private noncomputable def fin3EventWitnessPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun x : Fin 3 ↦
    match x with
    | 0 => ENNReal.ofReal (1 / 2)
    | 1 => ENNReal.ofReal (1 / 4)
    | 2 => ENNReal.ofReal (1 / 4)) (by
    rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private def fin3EventWitnessDecode : Fin 3 → Option (Fin 2)
  | 0 => some 0
  | 1 => some 1
  | 2 => none

/-- Non-vacuity and sharpness witness on `Fin 3`: outcome `0` is accepted outside `S = {1, 2}`,
outcome `1` is accepted inside `S`, and outcome `2` rejects inside `S`. Because accepted entries
into `S` are also counted by `PMF.traceEventCount`, the expected number of entries into `S`
(`2 / 3`) strictly exceeds the expected failure-only count (`1 / 3`). -/
theorem exists_retryTracePMF_event_entry_witness :
    ∃ (round : PMF (Fin 3)) (decode : Fin 3 → Option (Fin 2))
      (hacc : round.map decode none < 1) (S : Set (Fin 3)),
      decode 0 = some 0 ∧ (0 : Fin 3) ∉ S ∧
      decode 1 = some 1 ∧ (1 : Fin 3) ∈ S ∧
      decode 2 = none ∧ (2 : Fin 3) ∈ S ∧
      (∑' t : RetryTrace (Fin 3),
        (retryTracePMF round decode hacc t).toReal * traceEventCount S t) = 2 / 3 ∧
      (round.map decode none).toReal / (1 - (round.map decode none).toReal) = 1 / 3 ∧
      (round.map decode none).toReal / (1 - (round.map decode none).toReal) <
        ∑' t : RetryTrace (Fin 3),
          (retryTracePMF round decode hacc t).toReal * traceEventCount S t := by
  let S : Set (Fin 3) := {(1 : Fin 3), 2}
  have hmap_none :
      fin3EventWitnessPMF.map fin3EventWitnessDecode none = ENNReal.ofReal (1 / 4) := by
    classical
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp [fin3EventWitnessPMF, fin3EventWitnessDecode]
  have hacc : fin3EventWitnessPMF.map fin3EventWitnessDecode none < 1 := by
    rw [hmap_none, ENNReal.ofReal_lt_one]; norm_num
  have hmap_none_real : (fin3EventWitnessPMF.map fin3EventWitnessDecode none).toReal = 1 / 4 := by
    rw [hmap_none, ENNReal.toReal_ofReal (by norm_num)]
  have hS_sum : ∑' b : Fin 3, (S.indicator fin3EventWitnessPMF b).toReal = 1 / 2 := by
    rw [tsum_fintype, Fin.sum_univ_three]
    have h0 : (0 : Fin 3) ∉ S := by simp [S]
    have h1 : (1 : Fin 3) ∈ S := by simp [S]
    have h2 : (2 : Fin 3) ∈ S := by simp [S]
    rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    change (0 : ℝ≥0∞).toReal + (ENNReal.ofReal (1 / 4)).toReal + (ENNReal.ofReal (1 / 4)).toReal =
      1 / 2
    rw [ENNReal.toReal_zero, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have htrace : ∑' t : RetryTrace (Fin 3),
      (retryTracePMF fin3EventWitnessPMF fin3EventWitnessDecode hacc t).toReal *
        traceEventCount S t = 2 / 3 := by
    rw [tsum_traceEventCount_retryTracePMF, hS_sum, hmap_none_real]; norm_num
  have hfail : (fin3EventWitnessPMF.map fin3EventWitnessDecode none).toReal /
      (1 - (fin3EventWitnessPMF.map fin3EventWitnessDecode none).toReal) = 1 / 3 := by
    rw [hmap_none_real]; norm_num
  refine ⟨fin3EventWitnessPMF, fin3EventWitnessDecode, hacc, S, rfl, by simp [S], rfl,
    by simp [S], rfl, by simp [S], htrace, hfail, ?_⟩
  rw [htrace, hfail]; norm_num

private noncomputable def twoStageOuterPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2))
    (by rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

private noncomputable def twoStageInner0PMF : PMF (Option (Fin 2) × ℕ) :=
  PMF.ofFinset (fun p ↦ if p = (some 0, 1) then ENNReal.ofReal (1 / 2)
      else if p = (none, 2) then ENNReal.ofReal (1 / 2) else 0)
    {(some 0, 1), (none, 2)}
    (by
      rw [Finset.sum_pair (by decide)]
      simp only [↓reduceIte, show ((none, 2) : Option (Fin 2) × ℕ) ≠ (some 0, 1) by decide]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [ite_eq_right hp.1, ite_eq_right hp.2])

private noncomputable def twoStageInner1PMF : PMF (Option (Fin 2) × ℕ) :=
  PMF.ofFinset (fun p ↦ if p = (some 1, 1) then ENNReal.ofReal (1 / 4)
      else if p = (none, 3) then ENNReal.ofReal (3 / 4) else 0)
    {(some 1, 1), (none, 3)}
    (by
      rw [Finset.sum_pair (by decide)]
      simp only [↓reduceIte, show ((none, 3) : Option (Fin 2) × ℕ) ≠ (some 1, 1) by decide]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [ite_eq_right hp.1, ite_eq_right hp.2])

private noncomputable def twoStageInnerPMF : Fin 2 → PMF (Option (Fin 2) × ℕ)
  | 0 => twoStageInner0PMF
  | 1 => twoStageInner1PMF

/-- Concrete two-stage bounded-step witness: `outer` chooses uniformly on `Fin 2`, `inner 0`
returns `(some 0, 1)` or `(none, 2)` with probabilities `(1 / 2, 1 / 2)` (expected steps `3 / 2`),
and `inner 1` returns `(some 1, 1)` or `(none, 3)` with probabilities `(1 / 4, 3 / 4)` (expected
steps `5 / 2`). Every inner round executes at most `3` steps, expected inner steps per outer
round equal `2`, acceptance probability is `3 / 8`, and total expected inner steps across the
stopped retry execution equal `16 / 3`. -/
theorem exists_twoStage_bounded_step_witness :
    ∃ (outer : PMF (Fin 2)) (inner : Fin 2 → PMF (Option (Fin 2) × ℕ))
      (hacc : (outer.bind inner).map Prod.fst none < 1),
      (∀ c ∈ outer.support, ∀ p ∈ (inner c).support, p.2 ≤ 3) ∧
      (∑' c : Fin 2, (outer c).toReal * ∑' p : Option (Fin 2) × ℕ,
        (inner c p).toReal * (p.2 : ℝ)) = 2 ∧
      1 - ((outer.bind inner).map Prod.fst none).toReal = 3 / 8 ∧
      (∑' t : RetryTrace (Option (Fin 2) × ℕ),
        (retryTracePMF (outer.bind inner) Prod.fst hacc t).toReal *
          traceCost (fun p ↦ (p.2 : ℝ)) t) = 16 / 3 := by
  classical
  have hsupp : ∀ c ∈ twoStageOuterPMF.support, ∀ p ∈ (twoStageInnerPMF c).support, p.2 ≤ 3 := by
    intro c _ p hp
    fin_cases c
    · change p ∈ twoStageInner0PMF.support at hp
      rw [twoStageInner0PMF, PMF.mem_support_ofFinset_iff] at hp
      rcases Finset.mem_insert.mp hp.1 with rfl | hp'
      · norm_num
      · rw [Finset.mem_singleton.mp hp']; norm_num
    · change p ∈ twoStageInner1PMF.support at hp
      rw [twoStageInner1PMF, PMF.mem_support_ofFinset_iff] at hp
      rcases Finset.mem_insert.mp hp.1 with rfl | hp'
      · norm_num
      · rw [Finset.mem_singleton.mp hp']
  have h0_sum : ∑' p : Option (Fin 2) × ℕ, (twoStageInner0PMF p).toReal * (p.2 : ℝ) = 3 / 2 := by
    rw [tsum_eq_sum (s := {(some 0, 1), (none, 2)})]
    · rw [Finset.sum_pair (by decide)]
      simp only [twoStageInner0PMF, PMF.ofFinset_apply, ↓reduceIte,
        show ((none, 2) : Option (Fin 2) × ℕ) ≠ (some 0, 1) by decide,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    · intro p hp
      rw [twoStageInner0PMF, PMF.ofFinset_apply_of_notMem _ _ hp, ENNReal.toReal_zero, zero_mul]
  have h1_sum : ∑' p : Option (Fin 2) × ℕ, (twoStageInner1PMF p).toReal * (p.2 : ℝ) = 5 / 2 := by
    rw [tsum_eq_sum (s := {(some 1, 1), (none, 3)})]
    · rw [Finset.sum_pair (by decide)]
      simp only [twoStageInner1PMF, PMF.ofFinset_apply, ↓reduceIte,
        show ((none, 3) : Option (Fin 2) × ℕ) ≠ (some 1, 1) by decide,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      norm_num
    · intro p hp
      rw [twoStageInner1PMF, PMF.ofFinset_apply_of_notMem _ _ hp, ENNReal.toReal_zero, zero_mul]
  have houter_exp : ∑' c : Fin 2, (twoStageOuterPMF c).toReal *
      ∑' p : Option (Fin 2) × ℕ, (twoStageInnerPMF c p).toReal * (p.2 : ℝ) = 2 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    change (ENNReal.ofReal (1 / 2)).toReal *
        (∑' p, (twoStageInner0PMF p).toReal * (p.2 : ℝ)) +
      (ENNReal.ofReal (1 / 2)).toReal *
        (∑' p, (twoStageInner1PMF p).toReal * (p.2 : ℝ)) = 2
    rw [h0_sum, h1_sum, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have h0_none : ((twoStageInner0PMF).map Prod.fst) none = ENNReal.ofReal (1 / 2) := by
    rw [PMF.map_apply, tsum_eq_sum (s := {(some 0, 1), (none, 2)})]
    · rw [Finset.sum_pair (by decide)]; simp [twoStageInner0PMF]
    · intro p hp; split_ifs <;> [exact PMF.ofFinset_apply_of_notMem _ _ hp; rfl]
  have h1_none : ((twoStageInner1PMF).map Prod.fst) none = ENNReal.ofReal (3 / 4) := by
    rw [PMF.map_apply, tsum_eq_sum (s := {(some 1, 1), (none, 3)})]
    · rw [Finset.sum_pair (by decide)]; simp [twoStageInner1PMF]
    · intro p hp; split_ifs <;> [exact PMF.ofFinset_apply_of_notMem _ _ hp; rfl]
  have hmap_none : ((twoStageOuterPMF.bind twoStageInnerPMF).map Prod.fst) none =
      ENNReal.ofReal (5 / 8) := by
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    change ENNReal.ofReal (1 / 2) * ((twoStageInner0PMF).map Prod.fst) none +
      ENNReal.ofReal (1 / 2) * ((twoStageInner1PMF).map Prod.fst) none = ENNReal.ofReal (5 / 8)
    rw [h0_none, h1_none, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hacc : (twoStageOuterPMF.bind twoStageInnerPMF).map Prod.fst none < 1 := by
    rw [hmap_none, ENNReal.ofReal_lt_one]; norm_num
  have hacc_real : 1 - ((twoStageOuterPMF.bind twoStageInnerPMF).map Prod.fst none).toReal =
      3 / 8 := by
    rw [hmap_none, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have htot : ∑' t : RetryTrace (Option (Fin 2) × ℕ),
      (retryTracePMF (twoStageOuterPMF.bind twoStageInnerPMF) Prod.fst hacc t).toReal *
        traceCost (fun p ↦ (p.2 : ℝ)) t = 16 / 3 := by
    rw [tsum_traceCost_bind_inner_of_bdd twoStageOuterPMF twoStageInnerPMF hacc hsupp,
      houter_exp, hacc_real]
    norm_num
  exact ⟨twoStageOuterPMF, twoStageInnerPMF, hacc, hsupp, houter_exp, hacc_real, htot⟩

end Witnesses

end PMF
