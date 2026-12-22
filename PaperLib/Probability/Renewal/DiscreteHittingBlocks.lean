module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.StrongLaw

/-!
# Geometric Moments and Discrete I.I.D. Hitting-Time Renewal Blocks

This module develops discrete-time renewal theory on countable i.i.d. product probability spaces
`Measure.infinitePi (fun _ : ℕ ↦ μ)`:

1. First and second moments (and `L²` membership) of `ProbabilityTheory.geometricMeasure p` for
   nonzero success probabilities `p : unitInterval`.
2. Pathwise successive hitting times (`ProbabilityTheory.hitTime`), inter-hit waiting gaps
   (`ProbabilityTheory.renewalGap`), and renewal blocks (`ProbabilityTheory.renewalBlock`) for an
   arbitrary target set `A : Set E`, together with the cycle law
   (`ProbabilityTheory.cycleMeasure`), almost-sure infinitely often recurrence, measurability, and
   the i.i.d. product distribution of renewal blocks.
3. A strong law of large numbers for 1-dependent functions of consecutive renewal blocks
   (`ProbabilityTheory.strong_law_one_dependent_ae`).

## Main declarations

- `ProbabilityTheory.integrable_geometricMeasure_cast`,
  `ProbabilityTheory.integrable_geometricMeasure_sq`,
  `ProbabilityTheory.memLp_two_geometricMeasure_cast`,
  `ProbabilityTheory.integral_geometricMeasure_cast`,
  `ProbabilityTheory.integral_geometricMeasure_sq`,
  `ProbabilityTheory.integral_geometricMeasure_succ`,
  `ProbabilityTheory.integral_geometricMeasure_succ_sq`: integrability, `L²` membership, and exact
  first and second moments of `geometricMeasure p` and its shifted trial count `n + 1`.
- `ProbabilityTheory.infinitelyOften`, `ProbabilityTheory.firstHitFrom`,
  `ProbabilityTheory.hitTime`, `ProbabilityTheory.renewalGap`, `ProbabilityTheory.renewalBlock`:
  deterministic pathwise hitting times, inter-hit gaps, and renewal blocks.
- `ProbabilityTheory.cycleMeasure`, `ProbabilityTheory.isProbabilityMeasure_cycleMeasure`,
  `ProbabilityTheory.ae_infinitelyOften`, `ProbabilityTheory.measurable_firstHitFrom`,
  `ProbabilityTheory.measurable_hitTime`, `ProbabilityTheory.measurable_renewalGap`,
  `ProbabilityTheory.measurable_renewalBlock`: renewal cycle distribution, recurrence, and
  measurability.
- `ProbabilityTheory.map_renewalBlocks_eq_infinitePi`, `ProbabilityTheory.hasLaw_renewalBlock`,
  `ProbabilityTheory.iIndepFun_renewalBlock`: i.i.d. product law of hitting-time renewal blocks.
- `ProbabilityTheory.strong_law_one_dependent_ae`: almost-sure strong law for 1-dependent functions
  of consecutive renewal blocks.

## References

* Qian Wang, He Chen, *Age of Information in Reservation Multi-Access Networks with Stochastic
  Arrivals*, arXiv:2206.00874 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Function NNReal Topology

namespace ProbabilityTheory

/-! ### Geometric distribution moments -/

section GeometricMoments

private lemma unitInterval_pos_of_ne_zero (p : unitInterval) (hp : p ≠ 0) :
    0 < (p : ℝ) :=
  lt_of_le_of_ne p.property.1 (Ne.symm fun h ↦ hp (Subtype.ext h))

private lemma norm_one_sub_lt_one (p : unitInterval) (hp : p ≠ 0) :
    ‖(1 - (p : ℝ))‖ < 1 := by
  have hp_pos := unitInterval_pos_of_ne_zero p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [p.property.2])]
  linarith

private lemma hasSum_geometric_cast (p : unitInterval) (hp : p ≠ 0) :
    HasSum (fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * (n : ℝ))
      ((1 - (p : ℝ)) / (p : ℝ)) := by
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt (unitInterval_pos_of_ne_zero p hp)
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (norm_one_sub_lt_one p hp)).mul_left (p : ℝ)
  have hsub : 1 - (1 - (p : ℝ)) = (p : ℝ) := by ring
  rw [hsub] at h1
  have hsum : (p : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) = (1 - (p : ℝ)) / (p : ℝ) := by
    field_simp
  rw [hsum] at h1
  exact h1.congr_fun fun n ↦ by ring

private lemma hasSum_geometric_sq (p : unitInterval) (hp : p ≠ 0) :
    HasSum (fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * (n : ℝ) ^ 2)
      (((p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 2) := by
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt (unitInterval_pos_of_ne_zero p hp)
  have h2 := (hasSum_sq_mul_geometric_of_norm_lt_one
    (norm_one_sub_lt_one p hp)).mul_left (p : ℝ)
  have hsub : 1 - (1 - (p : ℝ)) = (p : ℝ) := by ring
  rw [hsub] at h2
  have hsum : (p : ℝ) * ((1 - (p : ℝ)) * (1 + (1 - (p : ℝ))) / (p : ℝ) ^ 3) =
      ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 2 := by
    field_simp; ring
  rw [hsum] at h2
  exact h2.congr_fun fun n ↦ by ring

/-- The natural-to-real coercion is integrable with respect to `geometricMeasure p`
for every nonzero success probability `p`. -/
theorem integrable_geometricMeasure_cast (p : unitInterval) (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (geometricMeasure p) := by
  rw [integrable_geometricMeasure_iff hp]
  refine (hasSum_geometric_cast p hp).summable.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]

/-- The square of the natural-to-real coercion is integrable with respect to
`geometricMeasure p` for every nonzero success probability `p`. -/
theorem integrable_geometricMeasure_sq (p : unitInterval) (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (geometricMeasure p) := by
  rw [integrable_geometricMeasure_iff hp]
  refine (hasSum_geometric_sq p hp).summable.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]

/-- The natural-to-real coercion belongs to `L²` of `geometricMeasure p`
for every nonzero success probability `p`. -/
theorem memLp_two_geometricMeasure_cast (p : unitInterval) (hp : p ≠ 0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (geometricMeasure p) := by
  rw [memLp_two_iff_integrable_sq measurable_from_top.aestronglyMeasurable]
  exact integrable_geometricMeasure_sq p hp

/-- The mean of `geometricMeasure p` (number of failures before the first success)
equals `(1 - p) / p`. -/
theorem integral_geometricMeasure_cast (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ∂geometricMeasure p = (1 - (p : ℝ)) / (p : ℝ) := by
  rw [integral_geometricMeasure hp]
  simpa [smul_eq_mul] using (hasSum_geometric_cast p hp).tsum_eq

/-- The second moment of `geometricMeasure p` equals `(p^2 - 3p + 2) / p^2`. -/
theorem integral_geometricMeasure_sq (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂geometricMeasure p =
      ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 2 := by
  rw [integral_geometricMeasure hp]
  simpa [smul_eq_mul] using (hasSum_geometric_sq p hp).tsum_eq

/-- The mean of `n + 1` under `geometricMeasure p` (number of trials up to and
including the first success) equals `1 / p`. -/
theorem integral_geometricMeasure_succ (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂geometricMeasure p = 1 / (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt (unitInterval_pos_of_ne_zero p hp)
  have hcast : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n; push_cast; rfl
  rw [hcast, integral_add (integrable_geometricMeasure_cast p hp) (integrable_const _),
    integral_geometricMeasure_cast p hp, integral_const, probReal_univ, one_smul]
  field_simp; ring

/-- The second moment of `n + 1` under `geometricMeasure p` equals `(2 - p) / p^2`. -/
theorem integral_geometricMeasure_succ_sq (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 ∂geometricMeasure p =
      (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt (unitInterval_pos_of_ne_zero p hp)
  have hcast : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) =
      fun n : ℕ ↦ ((n : ℝ) ^ 2 + 2 * (n : ℝ)) + 1 := by
    ext n; push_cast; ring
  have hsq := integrable_geometricMeasure_sq p hp
  have hlin := (integrable_geometricMeasure_cast p hp).const_mul 2
  have hsum : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2 + 2 * (n : ℝ)) (geometricMeasure p) :=
    hsq.add hlin
  rw [hcast, integral_add hsum (integrable_const _), integral_add hsq hlin,
    integral_const_mul, integral_geometricMeasure_sq p hp, integral_geometricMeasure_cast p hp,
    integral_const, probReal_univ, one_smul]
  field_simp; ring

end GeometricMoments

/-! ### Pathwise hitting times, renewal gaps, and renewal blocks -/

section DeterministicRenewal

variable {E : Type*}

/-- The event that an infinite sequence `ω : ℕ → E` visits the set `A` infinitely often. -/
def infinitelyOften (A : Set E) : Set (ℕ → E) :=
  {ω | ∀ n, ∃ k ≥ n, ω k ∈ A}

/-- Membership characterization of `ProbabilityTheory.infinitelyOften`. -/
theorem mem_infinitelyOften_iff {A : Set E} {ω : ℕ → E} :
    ω ∈ infinitelyOften A ↔ ∀ n, ∃ k ≥ n, ω k ∈ A :=
  Iff.rfl

/-- Number of non-`A` steps starting from time `start` until the first visit to `A`
(totalized to `0` if `A` is never visited from `start` onward). -/
noncomputable def firstHitFrom (A : Set E) (ω : ℕ → E) (start : ℕ) : ℕ := by
  classical exact if h : ∃ d : ℕ, ω (start + d) ∈ A then Nat.find h else 0

/-- When `A` is visited at or after `start`, `firstHitFrom A ω start` equals `Nat.find` for any
decidability instance on the visit predicate. -/
theorem firstHitFrom_eq_find {A : Set E} {ω : ℕ → E} {start : ℕ}
    [DecidablePred fun d : ℕ ↦ ω (start + d) ∈ A]
    (h : ∃ d : ℕ, ω (start + d) ∈ A) :
    firstHitFrom A ω start = Nat.find h := by
  have hdef : firstHitFrom A ω start =
      @Nat.find (fun d : ℕ ↦ ω (start + d) ∈ A) (fun _ ↦ Classical.propDecidable _) h := by
    change (@dite _ (∃ d : ℕ, ω (start + d) ∈ A) (Classical.propDecidable _)
      (fun h' ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h') (fun _ ↦ 0)) = _
    simp [h]
  rw [hdef]
  exact ((Nat.find_eq_iff h).mpr
    ⟨@Nat.find_spec (fun d : ℕ ↦ ω (start + d) ∈ A) (fun _ ↦ Classical.propDecidable _) h,
      fun m hm ↦ @Nat.find_min (fun d : ℕ ↦ ω (start + d) ∈ A)
        (fun _ ↦ Classical.propDecidable _) h m hm⟩).symm

/-- When `A` is never visited at or after `start`, `firstHitFrom A ω start` equals `0`. -/
theorem firstHitFrom_eq_zero_of_not_exists {A : Set E} {ω : ℕ → E} {start : ℕ}
    (h : ¬ ∃ d : ℕ, ω (start + d) ∈ A) :
    firstHitFrom A ω start = 0 := by
  classical
  change (if h' : ∃ d : ℕ, ω (start + d) ∈ A then Nat.find h' else 0) = 0
  simp [h]

/-- Unfolding formula for `ProbabilityTheory.firstHitFrom` under arbitrary decidability
instances. -/
theorem firstHitFrom_def (A : Set E) (ω : ℕ → E) (start : ℕ)
    [DecidablePred fun d : ℕ ↦ ω (start + d) ∈ A]
    [Decidable (∃ d : ℕ, ω (start + d) ∈ A)] :
    firstHitFrom A ω start =
      if h : ∃ d : ℕ, ω (start + d) ∈ A then Nat.find h else 0 := by
  split_ifs with h
  · exact firstHitFrom_eq_find h
  · exact firstHitFrom_eq_zero_of_not_exists h

/-- The `i`-th hitting time of `A` along the sample path `ω : ℕ → E` (0-indexed). -/
noncomputable def hitTime (A : Set E) (ω : ℕ → E) : ℕ → ℕ
  | 0 => firstHitFrom A ω 0
  | i + 1 => hitTime A ω i + 1 + firstHitFrom A ω (hitTime A ω i + 1)

/-- Base case `i = 0` of `ProbabilityTheory.hitTime`. -/
theorem hitTime_zero (A : Set E) (ω : ℕ → E) :
    hitTime A ω 0 = firstHitFrom A ω 0 := by
  rfl

/-- Recursive step of `ProbabilityTheory.hitTime`. -/
theorem hitTime_succ (A : Set E) (ω : ℕ → E) (i : ℕ) :
    hitTime A ω (i + 1) = hitTime A ω i + 1 + firstHitFrom A ω (hitTime A ω i + 1) := by
  rfl

/-- The `i`-th inter-hit waiting gap (number of non-`A` steps before the `i`-th hit). -/
noncomputable def renewalGap (A : Set E) (ω : ℕ → E) : ℕ → ℕ
  | 0 => firstHitFrom A ω 0
  | i + 1 => firstHitFrom A ω (hitTime A ω i + 1)

/-- Base case `i = 0` of `ProbabilityTheory.renewalGap`. -/
theorem renewalGap_zero (A : Set E) (ω : ℕ → E) :
    renewalGap A ω 0 = firstHitFrom A ω 0 := by
  rfl

/-- Step formula of `ProbabilityTheory.renewalGap`. -/
theorem renewalGap_succ (A : Set E) (ω : ℕ → E) (i : ℕ) :
    renewalGap A ω (i + 1) = firstHitFrom A ω (hitTime A ω i + 1) := by
  rfl

/-- The `i`-th renewal block `(gap, landing state)` at the `i`-th visit to `A`. -/
noncomputable def renewalBlock (A : Set E) (ω : ℕ → E) (i : ℕ) : ℕ × E :=
  (renewalGap A ω i, ω (hitTime A ω i))

/-- Unfolding formula for `ProbabilityTheory.renewalBlock`. -/
theorem renewalBlock_def (A : Set E) (ω : ℕ → E) (i : ℕ) :
    renewalBlock A ω i = (renewalGap A ω i, ω (hitTime A ω i)) := by
  rfl

private lemma exists_hitFrom_of_infinitelyOften {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (start : ℕ) : ∃ d : ℕ, ω (start + d) ∈ A := by
  obtain ⟨k, hk, hmem⟩ := hω start
  exact ⟨k - start, by rwa [Nat.add_sub_of_le hk]⟩

private lemma firstHitFrom_spec {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (start : ℕ) : ω (start + firstHitFrom A ω start) ∈ A := by
  classical
  have h := exists_hitFrom_of_infinitelyOften hω start
  rw [firstHitFrom_eq_find h]
  exact Nat.find_spec h

private lemma firstHitFrom_min {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (start d : ℕ) (hd : d < firstHitFrom A ω start) :
    ω (start + d) ∉ A := by
  classical
  have h := exists_hitFrom_of_infinitelyOften hω start
  rw [firstHitFrom_eq_find h] at hd
  exact Nat.find_min h hd

/-- Along any sample path visiting `A` infinitely often, the sample at every hitting time
belongs to `A`. -/
theorem hitTime_mem_of_infinitelyOften {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (i : ℕ) : ω (hitTime A ω i) ∈ A := by
  cases i with
  | zero => simpa [hitTime_zero] using firstHitFrom_spec hω 0
  | succ i => simpa [hitTime_succ] using firstHitFrom_spec hω (hitTime A ω i + 1)

/-- The hitting times are strictly increasing. -/
theorem hitTime_strictMono (A : Set E) (ω : ℕ → E) : StrictMono (hitTime A ω) :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [hitTime_succ]; omega

/-- Recurrence relating consecutive hitting times and the intervening renewal gap. -/
theorem hitTime_succ_eq (A : Set E) (ω : ℕ → E) (i : ℕ) :
    hitTime A ω (i + 1) = hitTime A ω i + 1 + renewalGap A ω (i + 1) := by
  rfl

/-- Along any sample path visiting `A` infinitely often, no visit to `A` occurs strictly
between consecutive hitting times. -/
theorem no_hit_between_of_infinitelyOften {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (i t : ℕ)
    (ht1 : hitTime A ω i < t) (ht2 : t < hitTime A ω (i + 1)) : ω t ∉ A := by
  have hd : t - (hitTime A ω i + 1) < firstHitFrom A ω (hitTime A ω i + 1) := by
    rw [hitTime_succ] at ht2; omega
  have h := firstHitFrom_min hω (hitTime A ω i + 1) (t - (hitTime A ω i + 1)) hd
  rwa [Nat.add_sub_of_le (by omega)] at h

/-- Along any sample path visiting `A` infinitely often, no visit to `A` occurs strictly
before the zeroth hitting time. -/
theorem no_hit_before_zero_of_infinitelyOften {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (t : ℕ) (ht : t < hitTime A ω 0) : ω t ∉ A := by
  simpa [hitTime_zero] using firstHitFrom_min hω 0 t ht

private noncomputable def nextStart (A : Set E) (ω : ℕ → E) : ℕ → ℕ
  | 0 => 0
  | i + 1 => hitTime A ω i + 1

private lemma renewalGap_eq_firstHitFrom_nextStart (A : Set E) (ω : ℕ → E) (i : ℕ) :
    renewalGap A ω i = firstHitFrom A ω (nextStart A ω i) := by
  cases i <;> rfl

private lemma hitTime_eq_nextStart_add_gap (A : Set E) (ω : ℕ → E) (i : ℕ) :
    hitTime A ω i = nextStart A ω i + renewalGap A ω i := by
  cases i with
  | zero => simp [hitTime_zero, nextStart, renewalGap_zero]
  | succ i => rfl

private def prefixEnd : ∀ {k : ℕ}, (Fin k → ℕ × E) → ℕ
  | 0, _ => 0
  | _ + 1, f => prefixEnd (Fin.init f) + (f (Fin.last _)).1 + 1

private def slotSet (A : Set E) : ∀ {k : ℕ}, (Fin k → ℕ × E) → ℕ → Set E
  | 0, _, _ => Set.univ
  | _ + 1, f, n =>
    let N₀ := prefixEnd (Fin.init f)
    let d := (f (Fin.last _)).1
    let x := (f (Fin.last _)).2
    if n < N₀ then slotSet A (Fin.init f) n
    else if n < N₀ + d then Aᶜ
    else if n = N₀ + d then {x}
    else Set.univ

private lemma slotSet_succ_lt (A : Set E) {k : ℕ} (f : Fin (k + 1) → ℕ × E) {n : ℕ}
    (h : n < prefixEnd (Fin.init f)) :
    slotSet A f n = slotSet A (Fin.init f) n := by
  simp [slotSet, h]

private lemma slotSet_succ_mid (A : Set E) {k : ℕ} (f : Fin (k + 1) → ℕ × E) {n : ℕ}
    (h1 : prefixEnd (Fin.init f) ≤ n) (h2 : n < prefixEnd (Fin.init f) + (f (Fin.last k)).1) :
    slotSet A f n = Aᶜ := by
  have h1' : ¬ (n < prefixEnd (Fin.init f)) := not_lt.mpr h1
  simp [slotSet, h1', h2]

private lemma slotSet_succ_hit (A : Set E) {k : ℕ} (f : Fin (k + 1) → ℕ × E) :
    slotSet A f (prefixEnd (Fin.init f) + (f (Fin.last k)).1) = {(f (Fin.last k)).2} := by
  have h1 : ¬ (prefixEnd (Fin.init f) + (f (Fin.last k)).1 < prefixEnd (Fin.init f)) := by omega
  simp [slotSet, h1]

private lemma firstHitFrom_and_eval_eq_iff (A : Set E) (ω : ℕ → E) (N₀ d : ℕ) {x : E}
    (hx : x ∈ A) :
    (firstHitFrom A ω N₀ = d ∧ ω (N₀ + firstHitFrom A ω N₀) = x) ↔
      (∀ m < d, ω (N₀ + m) ∉ A) ∧ ω (N₀ + d) = x := by
  classical
  constructor
  · rintro ⟨hd, hval⟩
    have hex : ∃ m : ℕ, ω (N₀ + m) ∈ A := ⟨d, by rwa [← hd, hval]⟩
    have hfind : Nat.find hex = d := by rwa [← firstHitFrom_eq_find hex]
    exact ⟨fun m hm ↦ Nat.find_min hex (by omega), by rwa [← hd]⟩
  · rintro ⟨hmiss, hhit⟩
    have hex : ∃ m : ℕ, ω (N₀ + m) ∈ A := ⟨d, by rwa [hhit]⟩
    have hfind : Nat.find hex = d := (Nat.find_eq_iff hex).mpr ⟨by rwa [hhit], hmiss⟩
    have hfirst : firstHitFrom A ω N₀ = d := (firstHitFrom_eq_find hex).trans hfind
    exact ⟨hfirst, by rwa [hfirst]⟩

private lemma renewalBlock_prefix_eq_cylinder (A : Set E) :
    ∀ {k : ℕ} (f : Fin k → ℕ × E), (∀ j : Fin k, (f j).2 ∈ A) →
      ∀ ω : ℕ → E,
        ((∀ j : Fin k, renewalBlock A ω j = f j) ↔
          ω ∈ Set.pi (Finset.range (prefixEnd f) : Set ℕ) (slotSet A f)) ∧
        ((∀ j : Fin k, renewalBlock A ω j = f j) → nextStart A ω k = prefixEnd f)
  | 0, _, _, _ => ⟨by simp [prefixEnd], fun _ ↦ rfl⟩
  | k + 1, f, hfA, ω => by
    obtain ⟨ih_iff, ih_end⟩ :=
      renewalBlock_prefix_eq_cylinder A (Fin.init f) (fun j ↦ hfA j.castSucc) ω
    have hiff : (∀ j : Fin (k + 1), renewalBlock A ω j = f j) ↔
        ω ∈ Set.pi (Finset.range (prefixEnd f) : Set ℕ) (slotSet A f) := by
      rw [Fin.forall_fin_succ']
      constructor
      · rintro ⟨hinit, hlast⟩
        have hpi' := ih_iff.mp hinit
        have hstart := ih_end hinit
        have hpair : firstHitFrom A ω (prefixEnd (Fin.init f)) = (f (Fin.last k)).1 ∧
            ω (prefixEnd (Fin.init f) + firstHitFrom A ω (prefixEnd (Fin.init f))) =
              (f (Fin.last k)).2 := by
          have h1 : renewalGap A ω k = (f (Fin.last k)).1 := congrArg Prod.fst hlast
          have h2 : ω (hitTime A ω k) = (f (Fin.last k)).2 := congrArg Prod.snd hlast
          rw [renewalGap_eq_firstHitFrom_nextStart, hstart] at h1
          rw [hitTime_eq_nextStart_add_gap, renewalGap_eq_firstHitFrom_nextStart, hstart] at h2
          exact ⟨h1, h2⟩
        obtain ⟨hmiss, hhit⟩ := (firstHitFrom_and_eval_eq_iff A ω _ _ (hfA (Fin.last k))).mp hpair
        intro n hn
        simp only [Finset.coe_range, Set.mem_Iio, prefixEnd] at hn
        by_cases h1 : n < prefixEnd (Fin.init f)
        · rw [slotSet_succ_lt A f h1]
          exact hpi' n (by simpa using h1)
        · by_cases h2 : n < prefixEnd (Fin.init f) + (f (Fin.last k)).1
          · rw [slotSet_succ_mid A f (not_lt.mp h1) h2]
            have hnm := hmiss (n - prefixEnd (Fin.init f)) (by omega)
            rwa [Nat.add_sub_of_le (not_lt.mp h1)] at hnm
          · have h3 : n = prefixEnd (Fin.init f) + (f (Fin.last k)).1 := by omega
            rw [h3, slotSet_succ_hit A f, Set.mem_singleton_iff]
            exact hhit
      · intro hpi
        have hpi' : ω ∈ Set.pi (Finset.range (prefixEnd (Fin.init f)) : Set ℕ)
            (slotSet A (Fin.init f)) := fun n hn ↦ by
          simp only [Finset.coe_range, Set.mem_Iio] at hn
          have h := hpi n (by simp only [Finset.coe_range, Set.mem_Iio, prefixEnd]; omega)
          rwa [slotSet_succ_lt A f hn] at h
        have hinit := ih_iff.mpr hpi'
        have hstart := ih_end hinit
        have hmiss : ∀ m < (f (Fin.last k)).1, ω (prefixEnd (Fin.init f) + m) ∉ A := fun m hm ↦ by
          have h := hpi (prefixEnd (Fin.init f) + m)
            (by simp only [Finset.coe_range, Set.mem_Iio, prefixEnd]; omega)
          rwa [slotSet_succ_mid A f (by omega) (by omega)] at h
        have hhit : ω (prefixEnd (Fin.init f) + (f (Fin.last k)).1) = (f (Fin.last k)).2 := by
          have h := hpi (prefixEnd (Fin.init f) + (f (Fin.last k)).1)
            (by simp only [Finset.coe_range, Set.mem_Iio, prefixEnd]; omega)
          rwa [slotSet_succ_hit A f, Set.mem_singleton_iff] at h
        obtain ⟨hgap, hval⟩ :=
          (firstHitFrom_and_eval_eq_iff A ω _ _ (hfA (Fin.last k))).mpr ⟨hmiss, hhit⟩
        refine ⟨hinit, Prod.ext ?_ ?_⟩
        · simpa [renewalBlock_def, renewalGap_eq_firstHitFrom_nextStart, hstart] using hgap
        · simpa [renewalBlock_def, hitTime_eq_nextStart_add_gap,
            renewalGap_eq_firstHitFrom_nextStart, hstart] using hval
    refine ⟨hiff, fun hall ↦ ?_⟩
    have hstart := ih_end (fun j ↦ hall j.castSucc)
    have hgap : renewalGap A ω k = (f (Fin.last k)).1 := congrArg Prod.fst (hall (Fin.last k))
    change hitTime A ω k + 1 = prefixEnd (Fin.init f) + (f (Fin.last k)).1 + 1
    rw [hitTime_eq_nextStart_add_gap, hstart, hgap]

end DeterministicRenewal

/-! ### Cycle law, i.i.d. renewal blocks, and 1-dependent strong law -/

section RenewalMeasure

variable {E : Type*} [MeasurableSpace E]

/-- The product distribution on `ℕ × E` of one renewal block: geometric waiting gap with
success probability `μ.real A` paired independently with `μ` conditioned on `A`. -/
noncomputable def cycleMeasure (μ : Measure E) [IsProbabilityMeasure μ] (A : Set E) :
    Measure (ℕ × E) :=
  (geometricMeasure ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩).prod (cond μ A)

/-- Unfolding formula for `ProbabilityTheory.cycleMeasure`. -/
theorem cycleMeasure_def (μ : Measure E) [IsProbabilityMeasure μ] (A : Set E) :
    cycleMeasure μ A =
      (geometricMeasure ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩).prod (cond μ A) := by
  rfl

private lemma measure_ne_zero_of_measureReal_pos {μ : Measure E} {A : Set E}
    (hA : 0 < μ.real A) : μ A ≠ 0 := fun h ↦ by
  have : μ.real A = 0 := by simp [measureReal_def, h]
  linarith

/-- If `μ.real A > 0`, then `cycleMeasure μ A` is a probability measure. -/
theorem isProbabilityMeasure_cycleMeasure {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) : IsProbabilityMeasure (cycleMeasure μ A) := by
  have : IsProbabilityMeasure (cond μ A) :=
    cond_isProbabilityMeasure (measure_ne_zero_of_measureReal_pos hA)
  rw [cycleMeasure_def]
  infer_instance

variable [DiscreteMeasurableSpace E]

/-- Under an i.i.d. product measure with `μ.real A > 0`, sample paths visit `A`
infinitely often almost surely. -/
theorem ae_infinitelyOften {μ : Measure E} [IsProbabilityMeasure μ] {A : Set E}
    (hA : 0 < μ.real A) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ), ω ∈ infinitelyOften A := by
  let P : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hmem : ∀ n : ℕ, ∀ᵐ ω ∂P, ∃ k ≥ n, ω k ∈ A := fun n ↦ by
    rw [ae_iff]
    set S : Set (ℕ → E) := {ω | ¬∃ k ≥ n, ω k ∈ A}
    have hle : ∀ m : ℕ, P.real S ≤ (1 - μ.real A) ^ m := fun m ↦ by
      have hsub : S ⊆ Set.pi (Finset.Ico n (n + m) : Set ℕ) (fun _ ↦ Aᶜ) := fun ω hω k hk ↦ by
        simp only [Finset.coe_Ico, Set.mem_Ico] at hk
        simp only [S, Set.mem_ofPred_eq, not_exists, not_and] at hω
        exact hω k hk.1
      have h1 := measureReal_mono (μ := P) hsub
      have h2 : P (Set.pi (Finset.Ico n (n + m) : Set ℕ) (fun _ ↦ Aᶜ)) = (μ Aᶜ) ^ m := by
        rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]; simp
      have h3 : P.real (Set.pi (Finset.Ico n (n + m) : Set ℕ) (fun _ ↦ Aᶜ)) =
          (1 - μ.real A) ^ m := by
        rw [measureReal_def, h2, ENNReal.toReal_pow]
        change (μ.real Aᶜ) ^ m = _
        rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      linarith
    have htend : Tendsto (fun m : ℕ ↦ (1 - μ.real A) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [measureReal_le_one (μ := μ) (s := A)])
        (by linarith)
    exact (measureReal_eq_zero_iff (μ := P) (s := S)).mp
      (le_antisymm (ge_of_tendsto' htend hle) measureReal_nonneg)
  simpa [mem_infinitelyOften_iff, ae_all_iff] using hmem

/-- The waiting time `firstHitFrom A · start` is measurable. -/
theorem measurable_firstHitFrom (A : Set E) (start : ℕ) :
    Measurable (fun ω : ℕ → E ↦ firstHitFrom A ω start) := by
  refine measurable_to_countable' fun d ↦ ?_
  cases d with
  | zero =>
    have hset : (fun ω : ℕ → E ↦ firstHitFrom A ω start) ⁻¹' {0} =
        ((fun ω : ℕ → E ↦ ω start) ⁻¹' A) ∪ ⋂ m : ℕ, (fun ω : ℕ → E ↦ ω (start + m)) ⁻¹' Aᶜ := by
      ext ω; classical
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_compl_iff, firstHitFrom_def]
      split_ifs with h
      · exact ⟨fun h0 ↦ Or.inl (by simpa [h0] using Nat.find_spec h),
          fun h0 ↦ h0.elim (fun ha ↦ Nat.eq_zero_of_le_zero (Nat.find_min' h (by simpa using ha)))
            fun hall ↦ let ⟨m, hm⟩ := h; False.elim (hall m hm)⟩
      · exact ⟨fun _ ↦ Or.inr fun m hm ↦ h ⟨m, hm⟩, fun _ ↦ rfl⟩
    rw [hset]
    exact ((measurable_pi_apply start) MeasurableSet.of_discrete).union
      (MeasurableSet.iInter fun m ↦ (measurable_pi_apply (start + m)) MeasurableSet.of_discrete)
  | succ d =>
    have hset : (fun ω : ℕ → E ↦ firstHitFrom A ω start) ⁻¹' {d + 1} =
        (⋂ m ∈ Finset.range (d + 1), (fun ω : ℕ → E ↦ ω (start + m)) ⁻¹' Aᶜ) ∩
          ((fun ω : ℕ → E ↦ ω (start + (d + 1))) ⁻¹' A) := by
      ext ω; classical
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, firstHitFrom_def]
      split_ifs with h
      · rw [Nat.find_eq_iff]; tauto
      · exact ⟨fun h0 ↦ False.elim h0, fun ⟨_, hmem⟩ ↦ False.elim (h ⟨d + 1, hmem⟩)⟩
    rw [hset]
    exact (Finset.measurableSet_biInter _ fun m _ ↦
      (measurable_pi_apply (start + m)) MeasurableSet.of_discrete).inter
      ((measurable_pi_apply (start + (d + 1))) MeasurableSet.of_discrete)

private lemma measurable_eval_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : ℕ → Ω → α} (hf : ∀ n, Measurable (f n)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable (fun ω ↦ f (N ω) ω) := fun s hs ↦ by
  have hpre : (fun ω ↦ f (N ω) ω) ⁻¹' s = ⋃ n : ℕ, (N ⁻¹' {n} ∩ f n ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hω ↦ ⟨N ω, rfl, hω⟩, fun ⟨_, h, hω⟩ ↦ h ▸ hω⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hN (MeasurableSet.singleton n)).inter (hf n hs)

/-- The `i`-th hitting time `hitTime A · i` is measurable. -/
theorem measurable_hitTime (A : Set E) (i : ℕ) :
    Measurable (fun ω : ℕ → E ↦ hitTime A ω i) := by
  induction i with
  | zero => exact measurable_firstHitFrom A 0
  | succ i ih =>
    exact (ih.add measurable_const).add
      (measurable_eval_nat (fun n ↦ measurable_firstHitFrom A (n + 1)) ih)

/-- The `i`-th inter-hit renewal gap `renewalGap A · i` is measurable. -/
theorem measurable_renewalGap (A : Set E) (i : ℕ) :
    Measurable (fun ω : ℕ → E ↦ renewalGap A ω i) := by
  cases i with
  | zero => exact measurable_firstHitFrom A 0
  | succ i =>
    exact measurable_eval_nat (fun n ↦ measurable_firstHitFrom A (n + 1)) (measurable_hitTime A i)

/-- The `i`-th renewal block `renewalBlock A · i` is measurable. -/
theorem measurable_renewalBlock (A : Set E) (i : ℕ) :
    Measurable (fun ω : ℕ → E ↦ renewalBlock A ω i) :=
  (measurable_renewalGap A i).prodMk
    (measurable_eval_nat (fun n ↦ measurable_pi_apply n) (measurable_hitTime A i))

private lemma cycleMeasure_singleton_of_mem {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) (d : ℕ) {x : E} (hx : x ∈ A) :
    cycleMeasure μ A {(d, x)} = (μ Aᶜ) ^ d * μ {x} := by
  let p : unitInterval := ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩
  have hp : p ≠ 0 := fun h ↦ by
    have h0 : μ.real A = 0 := congrArg Subtype.val h
    linarith
  have hsing : ({(d, x)} : Set (ℕ × E)) = {d} ×ˢ {x} := by ext ⟨a, b⟩; simp
  have : IsProbabilityMeasure (cond μ A) :=
    cond_isProbabilityMeasure (measure_ne_zero_of_measureReal_pos hA)
  rw [cycleMeasure_def, hsing, Measure.prod_prod, geometricMeasure_singleton hp,
    cond_apply MeasurableSet.of_discrete,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)]
  have hcompl : (1 - (p : ℝ)) = μ.real Aᶜ := by
    change 1 - μ.real A = μ.real Aᶜ
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hgeom : ENNReal.ofReal ((1 - (p : ℝ)) ^ d * (p : ℝ)) = (μ Aᶜ) ^ d * μ A := by
    rw [hcompl, ENNReal.ofReal_mul (pow_nonneg measureReal_nonneg d),
      ENNReal.ofReal_pow measureReal_nonneg]
    simp [p, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [hgeom, mul_assoc, ← mul_assoc (μ A),
    ENNReal.mul_inv_cancel (measure_ne_zero_of_measureReal_pos hA) (measure_ne_top μ A), one_mul]

private lemma cycleMeasure_singleton_of_notMem {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (d : ℕ) {x : E} (hx : x ∉ A) :
    cycleMeasure μ A {(d, x)} = 0 := by
  have hsing : ({(d, x)} : Set (ℕ × E)) = {d} ×ˢ {x} := by ext ⟨a, b⟩; simp
  rw [cycleMeasure_def, hsing, Measure.prod_prod,
    cond_apply MeasurableSet.of_discrete,
    Set.inter_singleton_eq_empty.mpr hx]
  simp

private lemma prod_slotSet_eq_prod_cycleMeasure {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) :
    ∀ {k : ℕ} (f : Fin k → ℕ × E), (∀ j : Fin k, (f j).2 ∈ A) →
      ∏ n ∈ Finset.range (prefixEnd f), μ (slotSet A f n) =
        ∏ j : Fin k, cycleMeasure μ A {f j}
  | 0, _, _ => by simp [prefixEnd]
  | k + 1, f, hfA => by
    have ih := prod_slotSet_eq_prod_cycleMeasure hA (Fin.init f) (fun j ↦ hfA j.castSucc)
    change ∏ n ∈ Finset.range (prefixEnd (Fin.init f) + (f (Fin.last k)).1 + 1),
      μ (slotSet A f n) = _
    rw [Finset.prod_range_succ, Finset.prod_range_add]
    have h1 : ∏ n ∈ Finset.range (prefixEnd (Fin.init f)), μ (slotSet A f n) =
        ∏ n ∈ Finset.range (prefixEnd (Fin.init f)), μ (slotSet A (Fin.init f) n) :=
      Finset.prod_congr rfl fun n hn ↦ by
        rw [slotSet_succ_lt A f (Finset.mem_range.mp hn)]
    have h2 : ∏ m ∈ Finset.range (f (Fin.last k)).1,
        μ (slotSet A f (prefixEnd (Fin.init f) + m)) = (μ Aᶜ) ^ (f (Fin.last k)).1 := by
      have : ∀ m ∈ Finset.range (f (Fin.last k)).1,
          μ (slotSet A f (prefixEnd (Fin.init f) + m)) = μ Aᶜ := fun m hm ↦ by
        have hlt : m < (f (Fin.last k)).1 := Finset.mem_range.mp hm
        rw [slotSet_succ_mid A f (by omega) (by omega)]
      rw [Finset.prod_congr rfl this]; simp
    have h3 : μ (slotSet A f (prefixEnd (Fin.init f) + (f (Fin.last k)).1)) =
        μ {(f (Fin.last k)).2} := by
      rw [slotSet_succ_hit A f]
    rw [h1, ih, h2, h3, mul_assoc, Fin.prod_univ_castSucc]
    congr 1
    exact (cycleMeasure_singleton_of_mem hA (f (Fin.last k)).1 (hfA (Fin.last k))).symm

private lemma measure_renewalBlock_prefix_eq {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) (k : ℕ) (f : Fin k → ℕ × E) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | ∀ j : Fin k, renewalBlock A ω j = f j} =
      ∏ j : Fin k, cycleMeasure μ A {f j} := by
  classical
  by_cases hfA : ∀ j : Fin k, (f j).2 ∈ A
  · have hset : {ω : ℕ → E | ∀ j : Fin k, renewalBlock A ω j = f j} =
        Set.pi (Finset.range (prefixEnd f) : Set ℕ) (slotSet A f) :=
      Set.ext fun ω ↦ (renewalBlock_prefix_eq_cylinder A f hfA ω).1
    rw [hset, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    exact prod_slotSet_eq_prod_cycleMeasure hA f hfA
  · push Not at hfA
    obtain ⟨j₀, hj₀⟩ := hfA
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (cycleMeasure_singleton_of_notMem (f j₀).1 hj₀)]
    have hsub : {ω : ℕ → E | ∀ j : Fin k, renewalBlock A ω j = f j} ⊆
        {ω : ℕ → E | ω ∉ infinitelyOften A} := fun ω hω hio ↦
      hj₀ ((congrArg Prod.snd (hω j₀)) ▸ hitTime_mem_of_infinitelyOften hio j₀)
    exact measure_mono_null hsub (ae_iff.mp (ae_infinitelyOften hA))

variable [Countable E]

/-- The sequence of renewal blocks under `Measure.infinitePi (fun _ ↦ μ)` has the i.i.d.
product law `Measure.infinitePi (fun _ ↦ cycleMeasure μ A)`. -/
theorem map_renewalBlocks_eq_infinitePi {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun ω i ↦ renewalBlock A ω i) =
      Measure.infinitePi (fun _ : ℕ ↦ cycleMeasure μ A) := by
  let ν : Measure (ℕ × E) := cycleMeasure μ A
  have : IsProbabilityMeasure ν := isProbabilityMeasure_cycleMeasure hA
  have hB_meas : Measurable (fun (ω : ℕ → E) (i : ℕ) ↦ renewalBlock A ω i) :=
    measurable_pi_iff.mpr (measurable_renewalBlock A)
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let k : ℕ := s.sup (· + 1)
  have hs_sub : ∀ i ∈ s, i < k := fun i hi ↦
    Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hi)
  let t' : ℕ → Set (ℕ × E) := fun i ↦ if i ∈ s then t i else Set.univ
  have ht'_meas : ∀ i, MeasurableSet (t' i) := fun i ↦ by
    dsimp only [t']; split_ifs with his; exacts [ht i his, MeasurableSet.univ]
  have hpi_eq : (s : Set ℕ).pi t = ((Finset.range k : Finset ℕ) : Set ℕ).pi t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, t']
    refine ⟨fun hx i _ ↦ ?_, fun hx i his ↦ ?_⟩
    · split_ifs with his; exacts [hx i his, trivial]
    · have := hx i (hs_sub i his)
      rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h his))] at this
  have hprod_eq : ∏ i ∈ s, ν (t i) = ∏ i ∈ Finset.range k, ν (t' i) := by
    rw [← Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr (hs_sub i hi))
      (fun i _ his ↦ by simp [t', his])]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [t', hi]
  rw [hpi_eq, hprod_eq, Measure.map_apply hB_meas
    (MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ ht'_meas i)]
  let S : Set (Fin k → ℕ × E) := Set.univ.pi (fun j : Fin k ↦ t' j)
  have hpre : (fun (ω : ℕ → E) (i : ℕ) ↦ renewalBlock A ω i) ⁻¹'
      ((Finset.range k : Finset ℕ) : Set ℕ).pi t' =
      ⋃ f : S, {ω : ℕ → E | ∀ j : Fin k, renewalBlock A ω j = f.val j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨⟨fun j ↦ renewalBlock A ω j, fun j _ ↦ hω j.val j.isLt⟩, fun _ ↦ rfl⟩,
      fun ⟨⟨f, hf⟩, hω⟩ i hi ↦ hω ⟨i, hi⟩ ▸ hf ⟨i, hi⟩ (Set.mem_univ _)⟩
  have hdisj : Pairwise (Disjoint on fun f : S ↦
      {ω : ℕ → E | ∀ j : Fin k, renewalBlock A ω j = f.val j}) := fun f₁ f₂ hne ↦ by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (Subtype.ext (funext fun j ↦ (h1 j).symm.trans (h2 j)))
  have hmeas_cyl : ∀ f : S,
      MeasurableSet {ω : ℕ → E | ∀ j : Fin k, renewalBlock A ω j = f.val j} := fun f ↦ by
    have : {ω : ℕ → E | ∀ j : Fin k, renewalBlock A ω j = f.val j} =
        ⋂ j : Fin k, (fun ω ↦ renewalBlock A ω j) ⁻¹' {f.val j} := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ (measurable_renewalBlock A j) (MeasurableSet.singleton _)
  have hS_union : S = ⋃ f : S, ({f.val} : Set (Fin k → ℕ × E)) := by
    ext g; simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hg ↦ ⟨⟨g, hg⟩, rfl⟩, fun ⟨⟨_, hf⟩, h⟩ ↦ h ▸ hf⟩
  have hdisj_sing : Pairwise (Disjoint on fun f : S ↦ ({f.val} : Set (Fin k → ℕ × E))) :=
    fun _ _ hne ↦ by simp [Subtype.coe_ne_coe.mpr hne]
  have hQ_sum : ∏ i ∈ Finset.range k, ν (t' i) =
      ∑' f : S, Measure.pi (fun _ : Fin k ↦ ν) {f.val} := by
    rw [← Fin.prod_univ_eq_prod_range, ← Measure.pi_pi]
    conv_lhs => rw [show Set.univ.pi (fun j : Fin k ↦ t' j) = S from rfl, hS_union]
    exact measure_iUnion hdisj_sing (fun _ ↦ MeasurableSet.singleton _)
  rw [hpre, measure_iUnion hdisj hmeas_cyl, hQ_sum]
  refine tsum_congr fun f ↦ ?_
  rw [Measure.pi_singleton]
  exact measure_renewalBlock_prefix_eq hA k f.val

/-- Each renewal block `renewalBlock A · i` has distribution `cycleMeasure μ A`. -/
theorem hasLaw_renewalBlock {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) (i : ℕ) :
    HasLaw (fun ω ↦ renewalBlock A ω i) (cycleMeasure μ A)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) where
  aemeasurable := (measurable_renewalBlock A i).aemeasurable
  map_eq := by
    have : IsProbabilityMeasure (cycleMeasure μ A) := isProbabilityMeasure_cycleMeasure hA
    have hB_meas : Measurable (fun (ω : ℕ → E) (j : ℕ) ↦ renewalBlock A ω j) :=
      measurable_pi_iff.mpr (measurable_renewalBlock A)
    have hcomp : (fun ω : ℕ → E ↦ renewalBlock A ω i) =
        (fun x : ℕ → ℕ × E ↦ x i) ∘ (fun ω j ↦ renewalBlock A ω j) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hB_meas,
      map_renewalBlocks_eq_infinitePi hA, Measure.infinitePi_map_eval]

/-- The renewal blocks `(renewalBlock A · i)_{i : ℕ}` are mutually independent under
`Measure.infinitePi (fun _ ↦ μ)`. -/
theorem iIndepFun_renewalBlock {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) :
    iIndepFun (fun i ω ↦ renewalBlock A ω i)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_renewalBlock A),
    map_renewalBlocks_eq_infinitePi hA]
  congr 1; funext i
  exact (hasLaw_renewalBlock hA i).map_eq.symm

private lemma measurable_uncurry_discrete {α β γ : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ] (g : α → β → γ) :
    Measurable (Function.uncurry g) := fun s _ ↦ by
  have hsing : ∀ p : α × β, MeasurableSet ({p} : Set (α × β)) := fun ⟨a, b⟩ ↦ by
    have : ({(a, b)} : Set (α × β)) = {a} ×ˢ {b} := by ext ⟨x, y⟩; simp
    rw [this]; exact MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have hunion : Function.uncurry g ⁻¹' s =
      ⋃ p : Function.uncurry g ⁻¹' s, ({p.val} : Set (α × β)) := by
    ext p; simp
  rw [hunion]
  exact MeasurableSet.iUnion fun p ↦ hsing p.val

private lemma sum_range_split_even_odd (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a i =
      (∑ k ∈ Finset.range ((n + 1) / 2), a (2 * k)) +
      (∑ k ∈ Finset.range (n / 2), a (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m) / 2 = m by omega, Finset.sum_range_succ]; ring
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1) / 2 = m by omega,
        Finset.sum_range_succ (f := fun k ↦ a (2 * k + 1))]; ring

private lemma tendsto_half_ratio_floor :
    Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n : ℝ))
    (h := fun _ ↦ (1 / 2 : ℝ))
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hreal : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    rw [le_div_iff₀ hn_pos]; nlinarith [mul_one_div_cancel (ne_of_gt hn_pos)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    rw [div_le_iff₀ hn_pos]; linarith

private lemma tendsto_half_ratio_ceil :
    Tendsto (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (1 / 2 : ℝ))
    (h := fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / (n : ℝ)) tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hreal : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
    rw [le_div_iff₀ hn_pos]; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hreal : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
    rw [div_le_iff₀ hn_pos]; nlinarith [mul_one_div_cancel (ne_of_gt hn_pos)]

private lemma tendsto_cesaro_of_even_odd {a : ℕ → ℝ} {L : ℝ}
    (he : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, a (2 * k)) / (m : ℝ)) atTop (nhds L))
    (ho : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, a (2 * k + 1)) / (m : ℝ)) atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, a i) / (n : ℝ)) atTop (nhds L) := by
  have hsucc : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hcomb := (tendsto_half_ratio_ceil.mul (he.comp hsucc)).add
    (tendsto_half_ratio_floor.mul (ho.comp hdiv))
  rw [show (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L = L by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hme_pos : 0 < (n + 1) / 2 := by omega
  have hmo_pos : 0 < n / 2 := by omega
  have hme : (((n + 1) / 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmo : ((n / 2 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [sum_range_split_even_odd a n, add_div]
  congr 1 <;> [field_simp [hme]; field_simp [hmo]]

/-- Strong law of large numbers for 1-dependent functions of consecutive renewal blocks. -/
theorem strong_law_one_dependent_ae {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) (g : (ℕ × E) → (ℕ × E) → ℝ)
    (hint : Integrable (fun ω ↦ g (renewalBlock A ω 0) (renewalBlock A ω 1))
      (Measure.infinitePi (fun _ : ℕ ↦ μ))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      Filter.Tendsto
        (fun n : ℕ ↦
          (∑ i ∈ Finset.range n, g (renewalBlock A ω i) (renewalBlock A ω (i + 1))) / (n : ℝ))
        Filter.atTop
        (nhds (∫ ω', g (renewalBlock A ω' 0) (renewalBlock A ω' 1)
          ∂Measure.infinitePi (fun _ : ℕ ↦ μ))) := by
  let P : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let B : ℕ → (ℕ → E) → ℕ × E := fun i ω ↦ renewalBlock A ω i
  let X : ℕ → (ℕ → E) → ℝ := fun i ω ↦ g (B i ω) (B (i + 1) ω)
  have hindep : iIndepFun B P := iIndepFun_renewalBlock hA
  have hB_meas : ∀ i, Measurable (B i) := measurable_renewalBlock A
  have hg_meas : Measurable (Function.uncurry g) := measurable_uncurry_discrete g
  have hpair_law : ∀ i : ℕ, HasLaw (fun ω ↦ (B i ω, B (i + 1) ω))
      ((cycleMeasure μ A).prod (cycleMeasure μ A)) P := fun i ↦ by
    have : IsProbabilityMeasure (cycleMeasure μ A) := isProbabilityMeasure_cycleMeasure hA
    refine ⟨((hB_meas i).prodMk (hB_meas (i + 1))).aemeasurable, ?_⟩
    rw [(hindep.indepFun (by omega : i ≠ i + 1)).map_prod_eq_prod_map_map
      (hB_meas i).aemeasurable (hB_meas (i + 1)).aemeasurable,
      (hasLaw_renewalBlock hA i).map_eq, (hasLaw_renewalBlock hA (i + 1)).map_eq]
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦
    ((hpair_law i).identDistrib (hpair_law 0)).comp hg_meas
  have hpair_indep : ∀ {i₁ i₂ : ℕ}, i₁ + 1 < i₂ ∨ i₂ + 1 < i₁ → IndepFun (X i₁) (X i₂) P := by
    intro i₁ i₂ hsep
    let S : Finset ℕ := {i₁, i₁ + 1}
    let T : Finset ℕ := {i₂, i₂ + 1}
    have hST : Disjoint S T := Finset.disjoint_left.mpr fun a ha hb ↦ by
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at ha hb; omega
    have hφ : Measurable (Function.uncurry g ∘
        fun u : S → ℕ × E ↦ (u ⟨i₁, by simp [S]⟩, u ⟨i₁ + 1, by simp [S]⟩)) :=
      hg_meas.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hψ : Measurable (Function.uncurry g ∘
        fun v : T → ℕ × E ↦ (v ⟨i₂, by simp [T]⟩, v ⟨i₂ + 1, by simp [T]⟩)) :=
      hg_meas.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    exact (hindep.indepFun_finset S T hST hB_meas).comp hφ hψ
  have heven := strong_law_ae_real (fun m ↦ X (2 * m))
    (by simpa using hint) (fun _ _ hne ↦ hpair_indep (by omega)) (fun m ↦ hident (2 * m))
  have hodd := strong_law_ae_real (fun m ↦ X (2 * m + 1))
    ((hident 1).integrable_iff.mpr hint) (fun _ _ hne ↦ hpair_indep (by omega))
    (fun m ↦ (hident (2 * m + 1)).trans (hident 1).symm)
  filter_upwards [heven, hodd] with ω hωe hωo
  rw [(hident 1).integral_eq] at hωo
  exact tendsto_cesaro_of_even_odd hωe hωo

end RenewalMeasure

end ProbabilityTheory
