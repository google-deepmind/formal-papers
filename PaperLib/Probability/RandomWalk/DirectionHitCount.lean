module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Direction Hit Counts and Level Occupation Expectations for Independent Streams

This module develops hit-count and level-occupation theory for discrete-time instruction streams
`ξ : ℕ → V`. Given a target direction `y : V`, `prefixHitCount ξ y m` counts the indices `k < m`
with `ξ k = y`, and `levelOccupation ξ y k : ℝ≥0∞` counts the total number of times `m : ℕ` at
which `prefixHitCount ξ y m = k`.

## Main declarations

* `ProbabilityTheory.prefixHitCount`, `ProbabilityTheory.levelOccupation`: prefix hit counts and
  `ℝ≥0∞`-valued level occupations on `ℕ → V`, with basic API (`prefixHitCount_def`,
  `prefixHitCount_zero`, `prefixHitCount_succ`, `prefixHitCount_eq_sum`, `prefixHitCount_mono`,
  `prefixHitCount_le`, `prefixHitCount_congr`, `levelOccupation_def`,
  `levelOccupation_eq_tsum_indicator`).
* `ProbabilityTheory.measurable_prefixHitCount`, `ProbabilityTheory.measurable_levelOccupation`,
  `ProbabilityTheory.measurable_levelOccupation_uncurry`: measurability on `ℕ → V` and
  `(ℕ → V) × ℕ`.
* `ProbabilityTheory.tsum_choose_mul_pow_eq`, `ProbabilityTheory.tsum_choose_mul_pow_mul_pow`:
  negative-binomial and geometric series identities in `ℝ≥0∞`.
* `ProbabilityTheory.measure_prefixHitCount_eq`,
  `ProbabilityTheory.lintegral_levelOccupation_eq_inv`,
  `ProbabilityTheory.ae_levelOccupation_ne_top`: exact binomial finite-horizon distribution,
  exact expected level occupation `p⁻¹`, and almost-sure finiteness for a single independent stream.
* `ProbabilityTheory.lintegral_mul_prod_levelOccupation_eq`,
  `ProbabilityTheory.lintegral_prod_levelOccupation_eq`,
  `ProbabilityTheory.ae_prod_levelOccupation_ne_top`,
  `ProbabilityTheory.integrable_prod_levelOccupation_toReal`,
  `ProbabilityTheory.condExp_prod_levelOccupation_toReal_ae_eq`,
  `ProbabilityTheory.condExp_toReal_ae_le_of_le_prod_levelOccupation`: conditional Lebesgue
  integral factorization, integrability, exact conditional expectation, and domination bound for
  products of `levelOccupation` across a finite family of mutually independent streams evaluated at
  `m₀`-measurable random levels.
* `ProbabilityTheory.exists_nontrivial_directionHitCount_witness`: non-vacuity witness on fair coin
  flips `ℕ → Bool` under `Measure.infinitePi`.

## References

* Yiping Hu, *Active Phase for Activated Random Walk on $\mathbb Z^2$*, arXiv:2203.14406 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### Prefix hit counts, level occupations, and measurability -/

section Deterministic

variable {V : Type*} [DecidableEq V]

/-- Number of indices `k < m` at which the instruction stream `ξ : ℕ → V` takes value `y`. -/
def prefixHitCount (ξ : ℕ → V) (y : V) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k ↦ ξ k = y)).card

/-- Definitional expansion of `prefixHitCount`. -/
theorem prefixHitCount_def (ξ : ℕ → V) (y : V) (m : ℕ) :
    prefixHitCount ξ y m = ((Finset.range m).filter (fun k ↦ ξ k = y)).card := (rfl)

/-- The prefix hit count up to time `0` is `0`. -/
@[simp]
theorem prefixHitCount_zero (ξ : ℕ → V) (y : V) : prefixHitCount ξ y 0 = 0 := by
  simp [prefixHitCount_def]

/-- One-step recurrence for `prefixHitCount`. -/
@[simp]
theorem prefixHitCount_succ (ξ : ℕ → V) (y : V) (m : ℕ) :
    prefixHitCount ξ y (m + 1) = prefixHitCount ξ y m + if ξ m = y then 1 else 0 := by
  rw [prefixHitCount_def, prefixHitCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

/-- Sum-of-indicators representation of `prefixHitCount`. -/
theorem prefixHitCount_eq_sum (ξ : ℕ → V) (y : V) (m : ℕ) :
    prefixHitCount ξ y m = ∑ k ∈ Finset.range m, if ξ k = y then 1 else 0 := by
  rw [prefixHitCount_def, Finset.card_filter]

/-- `prefixHitCount ξ y` is monotone nondecreasing in the horizon `m`. -/
theorem prefixHitCount_mono (ξ : ℕ → V) (y : V) : Monotone (prefixHitCount ξ y) := by
  intro m n hmn
  rw [prefixHitCount_def, prefixHitCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- The prefix hit count up to time `m` is at most `m`. -/
theorem prefixHitCount_le (ξ : ℕ → V) (y : V) (m : ℕ) : prefixHitCount ξ y m ≤ m := by
  rw [prefixHitCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

/-- Two streams agreeing on indices `< m` have the same prefix hit count up to `m`. -/
theorem prefixHitCount_congr {ξ₁ ξ₂ : ℕ → V} {y : V} {m : ℕ}
    (h : ∀ k < m, ξ₁ k = ξ₂ k) : prefixHitCount ξ₁ y m = prefixHitCount ξ₂ y m := by
  rw [prefixHitCount_def, prefixHitCount_def]
  congr 1
  exact Finset.filter_congr fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

/-- Total number (in `ℝ≥0∞`) of time indices `m : ℕ` at which `prefixHitCount ξ y m = k`. -/
noncomputable def levelOccupation (ξ : ℕ → V) (y : V) (k : ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, if prefixHitCount ξ y m = k then (1 : ℝ≥0∞) else 0

/-- Definitional expansion of `levelOccupation`. -/
theorem levelOccupation_def (ξ : ℕ → V) (y : V) (k : ℕ) :
    levelOccupation ξ y k = ∑' m : ℕ, if prefixHitCount ξ y m = k then (1 : ℝ≥0∞) else 0 := (rfl)

/-- Representation of `levelOccupation` as a series of indicator functions on `ℕ → V`. -/
theorem levelOccupation_eq_tsum_indicator (ξ : ℕ → V) (y : V) (k : ℕ) :
    levelOccupation ξ y k =
      ∑' m : ℕ,
        ({ξ' : ℕ → V | prefixHitCount ξ' y m = k}.indicator (1 : (ℕ → V) → ℝ≥0∞)) ξ := by
  rw [levelOccupation_def]
  exact tsum_congr fun m ↦ by simp [Set.indicator_apply]

end Deterministic

section Measurability

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]

/-- For fixed `y : V` and `m : ℕ`, `prefixHitCount · y m` is measurable on `ℕ → V`. -/
theorem measurable_prefixHitCount (y : V) (m : ℕ) :
    Measurable (fun ξ : ℕ → V ↦ prefixHitCount ξ y m) := by
  have hfun : (fun ξ : ℕ → V ↦ prefixHitCount ξ y m) =
      fun ξ ↦ ∑ k ∈ Finset.range m, if ξ k = y then 1 else 0 :=
    funext fun ξ ↦ prefixHitCount_eq_sum ξ y m
  rw [hfun]
  refine Finset.measurable_sum (Finset.range m) fun k _ ↦ ?_
  have hmeas_set : MeasurableSet {ξ : ℕ → V | ξ k = y} :=
    measurableSet_singleton y |>.preimage (measurable_pi_apply k)
  exact measurable_const.ite hmeas_set measurable_const

/-- For fixed `y : V` and `k : ℕ`, `levelOccupation · y k` is measurable on `ℕ → V`. -/
theorem measurable_levelOccupation (y : V) (k : ℕ) :
    Measurable (fun ξ : ℕ → V ↦ levelOccupation ξ y k) := by
  have hfun : (fun ξ : ℕ → V ↦ levelOccupation ξ y k) =
      fun ξ ↦ ∑' m : ℕ,
        ({ξ' : ℕ → V | prefixHitCount ξ' y m = k}.indicator (1 : (ℕ → V) → ℝ≥0∞)) ξ :=
    funext fun ξ ↦ levelOccupation_eq_tsum_indicator ξ y k
  rw [hfun]
  simp_rw [tsum_eq_iSup_sum]
  refine .iSup fun s ↦ s.measurable_fun_sum fun m _ ↦ ?_
  have hset : MeasurableSet {ξ' : ℕ → V | prefixHitCount ξ' y m = k} :=
    (measurableSet_singleton k).preimage (measurable_prefixHitCount y m)
  exact measurable_const.indicator hset

/-- Joint measurability of `levelOccupation` in the stream and the level `(ξ, k) : (ℕ → V) × ℕ`. -/
theorem measurable_levelOccupation_uncurry (y : V) :
    Measurable (fun p : (ℕ → V) × ℕ ↦ levelOccupation p.1 y p.2) :=
  measurable_from_prod_countable_left fun k ↦ measurable_levelOccupation y k

end Measurability

/-! ### Negative-binomial and geometric series identities in `ℝ≥0∞` -/

section Series

/-- Hockey-stick binomial identity: `∑_{j=0}^n C(k + j, k) = C(k + 1 + n, k + 1)`. -/
private theorem sum_range_choose_add (k n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), Nat.choose (k + j) k) = Nat.choose (k + 1 + n) (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + (n + 1) = (k + 1 + n) + 1 := by omega
    have h2 : k + (n + 1) = k + 1 + n := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-- Negative-binomial power series in `ℝ≥0∞`: for every `k : ℕ` and `r : ℝ≥0∞`,
`∑' j, C(k + j, k) * r ^ j = (1 - r)⁻¹ ^ (k + 1)`.

Unlike the real-valued version, this identity holds unconditionally in `ℝ≥0∞` (including `r ≥ 1`,
where both sides equal `⊤`), generalizing `ENNReal.tsum_geometric`. -/
theorem tsum_choose_mul_pow_eq (k : ℕ) (r : ℝ≥0∞) :
    (∑' j : ℕ, (Nat.choose (k + j) k : ℝ≥0∞) * r ^ j) = (1 - r)⁻¹ ^ (k + 1) := by
  induction k with
  | zero => simp [Nat.choose_zero_right]
  | succ k ih =>
    have hmul :
        (1 - r)⁻¹ ^ (k + 1 + 1) =
          (∑' i : ℕ, r ^ i) * ∑' j : ℕ, (Nat.choose (k + j) k : ℝ≥0∞) * r ^ j := by
      rw [pow_succ', ENNReal.tsum_geometric, ih]
    rw [hmul, ← ENNReal.tsum_mul_right]
    have hprod :
        (∑' i : ℕ, r ^ i * ∑' j : ℕ, (Nat.choose (k + j) k : ℝ≥0∞) * r ^ j) =
          ∑' p : ℕ × ℕ, (Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ (p.1 + p.2) := by
      calc
        _ = ∑' i : ℕ, ∑' j : ℕ, r ^ i * ((Nat.choose (k + j) k : ℝ≥0∞) * r ^ j) :=
              tsum_congr fun i ↦ ENNReal.tsum_mul_left.symm
        _ = ∑' p : ℕ × ℕ, r ^ p.1 * ((Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ p.2) :=
              (tsum_prod' (f := fun p : ℕ × ℕ ↦
                r ^ p.1 * ((Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ p.2))).symm
        _ = ∑' p : ℕ × ℕ, (Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ (p.1 + p.2) :=
              tsum_congr fun p ↦ by rw [pow_add]; ring
    rw [hprod]
    let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    rw [← e.tsum_eq (fun p : ℕ × ℕ ↦ (Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ (p.1 + p.2))]
    have hsig :
        (∑' c : (n : ℕ) × {p : ℕ × ℕ // p ∈ Finset.antidiagonal n},
            (Nat.choose (k + (e c).2) k : ℝ≥0∞) * r ^ ((e c).1 + (e c).2)) =
          ∑' n : ℕ, ∑' x : {p : ℕ × ℕ // p ∈ Finset.antidiagonal n},
            (Nat.choose (k + x.val.2) k : ℝ≥0∞) * r ^ (x.val.1 + x.val.2) :=
      tsum_sigma (f := fun (_ : ℕ) (x : {p : ℕ × ℕ // p ∈ Finset.antidiagonal _}) ↦
        (Nat.choose (k + x.val.2) k : ℝ≥0∞) * r ^ (x.val.1 + x.val.2))
    rw [hsig]
    refine (tsum_congr fun n ↦ ?_).symm
    have hfib :
        (∑' x : {p : ℕ × ℕ // p ∈ Finset.antidiagonal n},
            (Nat.choose (k + x.val.2) k : ℝ≥0∞) * r ^ (x.val.1 + x.val.2)) =
          ∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ (p.1 + p.2) := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.antidiagonal n)
        (fun p ↦ (Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ (p.1 + p.2))
    rw [hfib]
    have hsum :
        (∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ (p.1 + p.2)) =
          (∑ j ∈ Finset.range (n + 1), (Nat.choose (k + j) k : ℝ≥0∞)) * r ^ n := by
      calc
        _ = ∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.2) k : ℝ≥0∞) * r ^ n :=
              Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]
        _ = (∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.2) k : ℝ≥0∞)) * r ^ n :=
              (Finset.sum_mul _ _ _).symm
        _ = (∑ j ∈ Finset.range (n + 1), (Nat.choose (k + j) k : ℝ≥0∞)) * r ^ n := by
              congr 1
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun _ j ↦ (Nat.choose (k + j) k : ℝ≥0∞))]
              exact Finset.sum_range_reflect (fun j ↦ (Nat.choose (k + j) k : ℝ≥0∞)) (n + 1)
    rw [hsum, ← Nat.cast_sum, sum_range_choose_add k n]

/-- Negative-binomial normalization in `ℝ≥0∞`: for `p ≠ 0` and `p ≤ 1`, summing the binomial
probabilities `C(m, k) * p ^ k * (1 - p) ^ (m - k)` over `m ≥ k` yields `p⁻¹`. -/
theorem tsum_choose_mul_pow_mul_pow (k : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    (∑' m : ℕ, if k ≤ m then (Nat.choose m k : ℝ≥0∞) * p ^ k * (1 - p) ^ (m - k) else 0) =
      p⁻¹ := by
  let f : ℕ → ℝ≥0∞ := fun m ↦
    if k ≤ m then (Nat.choose m k : ℝ≥0∞) * p ^ k * (1 - p) ^ (m - k) else 0
  have hshift : (∑' m : ℕ, f m) = ∑' j : ℕ, f (j + k) := by
    have hhas : HasSum f ((∑ i ∈ Finset.range k, f i) + ∑' j : ℕ, f (j + k)) :=
      (CompleteLattice.summable (f := fun j ↦ f (j + k))).hasSum.sum_range_add
    have hzero : (∑ i ∈ Finset.range k, f i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [f, not_le.mpr (Finset.mem_range.mp hi)]
    rw [hhas.tsum_eq, hzero, zero_add]
  have hpull :
      (∑' j : ℕ, f (j + k)) =
        p ^ k * ∑' j : ℕ, (Nat.choose (k + j) k : ℝ≥0∞) * (1 - p) ^ j := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hle : k ≤ j + k := Nat.le_add_left k j
    simp only [f, hle, ↓reduceIte, Nat.add_sub_cancel]
    rw [add_comm j k]
    ring
  rw [hshift, hpull, tsum_choose_mul_pow_eq k (1 - p)]
  have hsub : 1 - (1 - p) = p := ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  rw [hsub, pow_succ, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hp0 hptop, one_pow, one_mul]

end Series

/-! ### Single-stream exact distribution and occupation expectation -/

section SingleStream

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]

/-- Exact binomial distribution of `prefixHitCount` for an independent stream `ξ : ℕ → Ω → V`
with constant hit probability `μ {ω | ξ n ω = y} = p`. -/
theorem measure_prefixHitCount_eq {ξ : ℕ → Ω → V}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    {y : V} {p : ℝ≥0∞} (hp : ∀ n, μ {ω | ξ n ω = y} = p) (m k : ℕ) :
    μ {ω | prefixHitCount (fun j ↦ ξ j ω) y m = k} =
      if k ≤ m then (Nat.choose m k : ℝ≥0∞) * p ^ k * (1 - p) ^ (m - k) else 0 := by
  split_ifs with hkm
  · let A : Finset ℕ → Set Ω := fun s ↦
      ⋂ j ∈ Finset.range m, ξ j ⁻¹' (if j ∈ s then ({y} : Set V) else {y}ᶜ)
    have hmemA : ∀ s ⊆ Finset.range m, ∀ ω,
        ω ∈ A s ↔ (Finset.range m).filter (fun j ↦ ξ j ω = y) = s := by
      intro s hs ω
      simp only [A, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hω
        ext j
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hj, hhit⟩ ↦ ?_, fun hjs ↦ ?_⟩
        · by_contra hjs
          have h := hω j hj
          simp only [hjs, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at h
          exact h hhit
        · have hj : j ∈ Finset.range m := hs hjs
          have h := hω j hj
          simp only [hjs, ↓reduceIte, Set.mem_singleton_iff] at h
          exact ⟨hj, h⟩
      · rintro rfl j hj
        by_cases hhit : ξ j ω = y
        · have hjmem : j ∈ (Finset.range m).filter (fun j ↦ ξ j ω = y) :=
            Finset.mem_filter.mpr ⟨hj, hhit⟩
          simp [hjmem, hhit]
        · have hjmem : j ∉ (Finset.range m).filter (fun j ↦ ξ j ω = y) := by simp [hhit]
          simp [hjmem, hhit]
    have hEq :
        {ω | prefixHitCount (fun j ↦ ξ j ω) y m = k} =
          ⋃ s ∈ (Finset.range m).powersetCard k, A s := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hcard
        refine ⟨(Finset.range m).filter (fun j ↦ ξ j ω = y),
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by rwa [← prefixHitCount_def]⟩,
          (hmemA _ (Finset.filter_subset _ _) ω).mpr rfl⟩
      · rintro ⟨s, hs, hω⟩
        rw [Finset.mem_powersetCard] at hs
        rw [prefixHitCount_def, (hmemA s hs.1 ω).mp hω, hs.2]
    have hdisj : Set.PairwiseDisjoint (↑((Finset.range m).powersetCard k)) A := by
      intro s hs t ht hst
      rw [Function.onFun, Set.disjoint_left]
      intro ω hωs hωt
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs ht
      exact hst (((hmemA s hs.1 ω).mp hωs).symm.trans ((hmemA t ht.1 ω).mp hωt))
    have hmeasA : ∀ s ∈ (Finset.range m).powersetCard k, MeasurableSet (A s) := fun s _ ↦
      Finset.measurableSet_biInter _ fun j _ ↦ hmeas j <| by
        split_ifs
        · exact measurableSet_singleton y
        · exact (measurableSet_singleton y).compl
    rw [hEq, measure_biUnion_finset hdisj hmeasA]
    have hAs : ∀ s ∈ (Finset.range m).powersetCard k,
        μ (A s) = p ^ k * (1 - p) ^ (m - k) := by
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hfactor :
          μ (A s) =
            ∏ j ∈ Finset.range m,
              μ (ξ j ⁻¹' (if j ∈ s then ({y} : Set V) else {y}ᶜ)) :=
        hindep.measure_inter_preimage_eq_mul (Finset.range m) fun j _ ↦ by
          split_ifs
          · exact measurableSet_singleton y
          · exact (measurableSet_singleton y).compl
      rw [hfactor]
      have hval :
          ∀ j ∈ Finset.range m,
            μ (ξ j ⁻¹' (if j ∈ s then ({y} : Set V) else {y}ᶜ)) =
              if j ∈ s then p else 1 - p := by
        intro j _
        split_ifs
        · exact hp j
        · rw [Set.preimage_compl, prob_compl_eq_one_sub (hmeas j (measurableSet_singleton y)),
            ← hp j]
          rfl
      rw [Finset.prod_congr rfl hval, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hfilt1 : (Finset.range m).filter (· ∈ s) = s := by
        ext j; exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
          fun h ↦ Finset.mem_filter.mpr ⟨hs.1 h, h⟩⟩
      have hfilt2 : (Finset.range m).filter (· ∉ s) = Finset.range m \ s := by
        ext j; simp [Finset.mem_sdiff]
      rw [hfilt1, hfilt2, hs.2, Finset.card_sdiff_of_subset hs.1, Finset.card_range, hs.2]
    rw [Finset.sum_congr rfl hAs, Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
      nsmul_eq_mul, mul_assoc]
  · have hempty : {ω | prefixHitCount (fun j ↦ ξ j ω) y m = k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hkm (h ▸ prefixHitCount_le (fun j ↦ ξ j ω) y m)
    rw [hempty, measure_empty]

/-- Exact Lebesgue integral of `levelOccupation` for an independent stream `ξ : ℕ → Ω → V` with
constant positive hit probability `p ≠ 0`: `∫⁻ ω, levelOccupation (fun j ↦ ξ j ω) y k ∂μ = p⁻¹`. -/
theorem lintegral_levelOccupation_eq_inv {ξ : ℕ → Ω → V}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    {y : V} {p : ℝ≥0∞} (hp : ∀ n, μ {ω | ξ n ω = y} = p) (hp0 : p ≠ 0) (k : ℕ) :
    ∫⁻ ω, levelOccupation (fun j ↦ ξ j ω) y k ∂μ = p⁻¹ := by
  have hp1 : p ≤ 1 := by rw [← hp 0]; exact prob_le_one
  have hstream : Measurable (fun ω j ↦ ξ j ω) := measurable_pi_iff.mpr hmeas
  have hmeas_evt : ∀ m : ℕ,
      MeasurableSet {ω' | prefixHitCount (fun j ↦ ξ j ω') y m = k} := fun m ↦
    (measurableSet_singleton k).preimage ((measurable_prefixHitCount y m).comp hstream)
  let ind : ℕ → Ω → ℝ≥0∞ := fun m ↦
    {ω' | prefixHitCount (fun j ↦ ξ j ω') y m = k}.indicator (1 : Ω → ℝ≥0∞)
  have hfun : (fun ω ↦ levelOccupation (fun j ↦ ξ j ω) y k) = fun ω ↦ ∑' m : ℕ, ind m ω := by
    funext ω
    rw [levelOccupation_eq_tsum_indicator]
    exact tsum_congr fun m ↦ by simp [ind, Set.indicator_apply]
  have hind_meas : ∀ m : ℕ, AEMeasurable (ind m) μ := fun m ↦
    (measurable_const.indicator (hmeas_evt m)).aemeasurable
  rw [hfun, lintegral_tsum hind_meas]
  have hterm : ∀ m : ℕ, (∫⁻ ω, ind m ω ∂μ) =
      if k ≤ m then (Nat.choose m k : ℝ≥0∞) * p ^ k * (1 - p) ^ (m - k) else 0 := by
    intro m
    rw [lintegral_indicator_one (hmeas_evt m)]
    exact measure_prefixHitCount_eq hmeas hindep hp m k
  simp_rw [hterm]
  exact tsum_choose_mul_pow_mul_pow k hp0 hp1

/-- Almost-sure finiteness of `levelOccupation` for an independent stream with constant hit
probability `p ≠ 0`. -/
theorem ae_levelOccupation_ne_top {ξ : ℕ → Ω → V}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    {y : V} {p : ℝ≥0∞} (hp : ∀ n, μ {ω | ξ n ω = y} = p) (hp0 : p ≠ 0) (k : ℕ) :
    ∀ᵐ ω ∂μ, levelOccupation (fun j ↦ ξ j ω) y k ≠ ⊤ := by
  have hmeas_occ : Measurable (fun ω ↦ levelOccupation (fun j ↦ ξ j ω) y k) :=
    (measurable_levelOccupation y k).comp (measurable_pi_iff.mpr hmeas)
  have hlt : ∫⁻ ω, levelOccupation (fun j ↦ ξ j ω) y k ∂μ ≠ ⊤ := by
    rw [lintegral_levelOccupation_eq_inv hmeas hindep hp hp0 k]
    exact ENNReal.inv_ne_top.mpr hp0
  filter_upwards [ae_lt_top hmeas_occ hlt] with ω hω
  exact hω.ne

end SingleStream

/-! ### Multi-stream conditional factorization (`lintegral` and `condExp`) -/

section MultiStream

variable {α Ω V : Type*} {m₀ mΩ : MeasurableSpace Ω}
  {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]

/-- Helper: measurability of the product of `levelOccupation` evaluated at `m₀`-measurable
random levels `K i ω`. -/
private theorem measurable_prod_levelOccupation
    (hm₀ : m₀ ≤ mΩ) {I : Finset α} {y : α → V} {K : α → Ω → ℕ}
    (hK : ∀ i ∈ I, Measurable[m₀] (K i)) {ξ : α → ℕ → Ω → V}
    (hξ : ∀ i ∈ I, ∀ m, Measurable[mΩ] (ξ i m)) :
    Measurable[mΩ] (fun ω ↦ ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω)) := by
  refine Finset.measurable_prod I fun i hi ↦ ?_
  have hξi : Measurable[mΩ] (fun ω m ↦ ξ i m ω) := measurable_pi_iff.mpr (hξ i hi)
  have hKi : Measurable[mΩ] (K i) := (hK i hi).mono hm₀ le_rfl
  exact (measurable_levelOccupation_uncurry (y i)).comp (hξi.prodMk hKi)

/-- Conditional Lebesgue integral factorization for a finite family `I : Finset α` of mutually
independent instruction streams `ξ : α → ℕ → Ω → V` that are jointly independent of a
sub-σ-algebra `m₀ ≤ mΩ`, evaluated at `m₀`-measurable random levels `K : α → Ω → ℕ`. -/
theorem lintegral_mul_prod_levelOccupation_eq
    (hm₀ : m₀ ≤ mΩ) {I : Finset α} {y : α → V} {p : α → ℝ≥0∞}
    {K : α → Ω → ℕ} (hK : ∀ i ∈ I, Measurable[m₀] (K i))
    {f : Ω → ℝ≥0∞} (hf : Measurable[m₀] f)
    {ξ : α → ℕ → Ω → V} (hξ : ∀ i ∈ I, ∀ m, Measurable[mΩ] (ξ i m))
    (hsingle : ∀ i ∈ I, iIndepFun (ξ i) μ)
    (hp : ∀ i ∈ I, ∀ m, μ {ω | ξ i m ω = y i} = p i)
    (hp0 : ∀ i ∈ I, p i ≠ 0)
    (hstreams : iIndepFun (fun (i : I) ω m ↦ ξ i m ω) μ)
    (hind : Indep m₀
      (MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance) μ) :
    ∫⁻ ω, f ω * ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω) ∂μ =
      (∏ i ∈ I, (p i)⁻¹) * ∫⁻ ω, f ω ∂μ := by
  classical
  have hξ_all : Measurable[mΩ] (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr (hξ i.val i.property)
  have hmξ : MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance ≤ mΩ :=
    measurable_iff_comap_le.mp hξ_all
  let A : (I → ℕ) → Set Ω := fun k ↦ {ω | ∀ i : I, K i ω = k i}
  let F : (I → ℕ) → Ω → ℝ≥0∞ := fun k ↦ (A k).indicator f
  let G : (I → ℕ) → Ω → ℝ≥0∞ := fun k ω ↦
    ∏ i : I, levelOccupation (fun m ↦ ξ i m ω) (y i) (k i)
  have hA_meas : ∀ k : I → ℕ, MeasurableSet[m₀] (A k) := fun k ↦ by
    have hEq : A k = ⋂ i : I, (K i) ⁻¹' {k i} := by ext ω; simp [A]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ (hK i.val i.property) (measurableSet_singleton (k i))
  have hF_meas₀ : ∀ k : I → ℕ, Measurable[m₀] (F k) := fun k ↦ hf.indicator (hA_meas k)
  have hG_measξ : ∀ k : I → ℕ,
      Measurable[MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance] (G k) := by
    intro k
    let Φ : (I → ℕ → V) → ℝ≥0∞ := fun x ↦ ∏ i : I, levelOccupation (x i) (y i) (k i)
    have hΦ : Measurable Φ := Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_levelOccupation (y i) (k i)).comp (measurable_pi_apply i)
    exact hΦ.comp (comap_measurable _)
  have hnot_mem : ∀ (ω : Ω) (k : I → ℕ), k ≠ (fun i : I ↦ K i ω) → ω ∉ A k := fun ω k hk hmem ↦
    hk (funext fun i ↦ (hmem i).symm)
  have hF_sum : ∀ ω : Ω, (∑' k : I → ℕ, F k ω) = f ω := fun ω ↦ by
    rw [tsum_eq_single (fun i : I ↦ K i ω)]
    · simp [F, A]
    · intro k hk; simp [F, hnot_mem ω k hk]
  have hFG_sum : ∀ ω : Ω,
      f ω * ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω) =
        ∑' k : I → ℕ, F k ω * G k ω := fun ω ↦ by
    symm
    rw [tsum_eq_single (fun i : I ↦ K i ω)]
    · have hmem : ω ∈ A (fun i : I ↦ K i ω) := fun _ ↦ rfl
      rw [show F (fun i : I ↦ K i ω) ω = f ω by simp [F, hmem]]
      congr 1
      exact Finset.prod_coe_sort I (fun i ↦ levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω))
    · intro k hk; simp [F, hnot_mem ω k hk]
  have hG_lint : ∀ k : I → ℕ, ∫⁻ ω, G k ω ∂μ = ∏ i ∈ I, (p i)⁻¹ := fun k ↦ by
    have hind_occ : iIndepFun (fun (i : I) ω ↦ levelOccupation (fun m ↦ ξ i m ω) (y i) (k i)) μ :=
      hstreams.comp (fun (i : I) (x : ℕ → V) ↦ levelOccupation x (y i) (k i))
        (fun i ↦ measurable_levelOccupation (y i) (k i))
    have hmeas_occ : ∀ i : I,
        Measurable[mΩ] (fun ω ↦ levelOccupation (fun m ↦ ξ i m ω) (y i) (k i)) := fun i ↦
      (measurable_levelOccupation (y i) (k i)).comp (measurable_pi_iff.mpr (hξ i.val i.property))
    calc
      ∫⁻ ω, G k ω ∂μ
          = ∏ i : I, ∫⁻ ω, levelOccupation (fun m ↦ ξ i m ω) (y i) (k i) ∂μ :=
            lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
              (fun (i : I) ω ↦ levelOccupation (fun m ↦ ξ i m ω) (y i) (k i))
              hind_occ hmeas_occ
      _ = ∏ i : I, (p i)⁻¹ := Finset.prod_congr rfl fun i _ ↦
            lintegral_levelOccupation_eq_inv (hξ i.val i.property) (hsingle i.val i.property)
              (hp i.val i.property) (hp0 i.val i.property) (k i)
      _ = ∏ i ∈ I, (p i)⁻¹ := Finset.prod_coe_sort I (fun i ↦ (p i)⁻¹)
  calc
    ∫⁻ ω, f ω * ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω) ∂μ
        = ∫⁻ ω, ∑' k : I → ℕ, F k ω * G k ω ∂μ := lintegral_congr hFG_sum
    _ = ∑' k : I → ℕ, ∫⁻ ω, F k ω * G k ω ∂μ :=
          lintegral_tsum fun k ↦
            (((hF_meas₀ k).mono hm₀ le_rfl).mul ((hG_measξ k).mono hmξ le_rfl)).aemeasurable
    _ = ∑' k : I → ℕ, (∫⁻ ω, F k ω ∂μ) * ∫⁻ ω, G k ω ∂μ := tsum_congr fun k ↦
          lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
            hm₀ hmξ hind (hF_meas₀ k) (hG_measξ k)
    _ = ∑' k : I → ℕ, (∫⁻ ω, F k ω ∂μ) * ∏ i ∈ I, (p i)⁻¹ :=
          tsum_congr fun k ↦ by rw [hG_lint k]
    _ = (∑' k : I → ℕ, ∫⁻ ω, F k ω ∂μ) * ∏ i ∈ I, (p i)⁻¹ := ENNReal.tsum_mul_right
    _ = (∏ i ∈ I, (p i)⁻¹) * ∑' k : I → ℕ, ∫⁻ ω, F k ω ∂μ := mul_comm _ _
    _ = (∏ i ∈ I, (p i)⁻¹) * ∫⁻ ω, ∑' k : I → ℕ, F k ω ∂μ := by
          rw [← lintegral_tsum fun k ↦ ((hF_meas₀ k).mono hm₀ le_rfl).aemeasurable]
    _ = (∏ i ∈ I, (p i)⁻¹) * ∫⁻ ω, f ω ∂μ := by rw [lintegral_congr hF_sum]

/-- Exact Lebesgue integral of the product of `levelOccupation` across a finite family of mutually
independent streams at `m₀`-measurable random levels (`f = 1` case of
`lintegral_mul_prod_levelOccupation_eq`). -/
theorem lintegral_prod_levelOccupation_eq
    (hm₀ : m₀ ≤ mΩ) {I : Finset α} {y : α → V} {p : α → ℝ≥0∞}
    {K : α → Ω → ℕ} (hK : ∀ i ∈ I, Measurable[m₀] (K i))
    {ξ : α → ℕ → Ω → V} (hξ : ∀ i ∈ I, ∀ m, Measurable[mΩ] (ξ i m))
    (hsingle : ∀ i ∈ I, iIndepFun (ξ i) μ)
    (hp : ∀ i ∈ I, ∀ m, μ {ω | ξ i m ω = y i} = p i)
    (hp0 : ∀ i ∈ I, p i ≠ 0)
    (hstreams : iIndepFun (fun (i : I) ω m ↦ ξ i m ω) μ)
    (hind : Indep m₀
      (MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance) μ) :
    ∫⁻ ω, ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω) ∂μ =
      ∏ i ∈ I, (p i)⁻¹ := by
  simpa [one_mul] using lintegral_mul_prod_levelOccupation_eq hm₀ hK
    (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const hξ hsingle hp hp0 hstreams hind

/-- Almost-sure finiteness of the product of `levelOccupation` across a finite family of mutually
independent streams at `m₀`-measurable random levels. -/
theorem ae_prod_levelOccupation_ne_top
    (hm₀ : m₀ ≤ mΩ) {I : Finset α} {y : α → V} {p : α → ℝ≥0∞}
    {K : α → Ω → ℕ} (hK : ∀ i ∈ I, Measurable[m₀] (K i))
    {ξ : α → ℕ → Ω → V} (hξ : ∀ i ∈ I, ∀ m, Measurable[mΩ] (ξ i m))
    (hsingle : ∀ i ∈ I, iIndepFun (ξ i) μ)
    (hp : ∀ i ∈ I, ∀ m, μ {ω | ξ i m ω = y i} = p i)
    (hp0 : ∀ i ∈ I, p i ≠ 0)
    (hstreams : iIndepFun (fun (i : I) ω m ↦ ξ i m ω) μ)
    (hind : Indep m₀
      (MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance) μ) :
    ∀ᵐ ω ∂μ, (∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω)) ≠ ⊤ := by
  have hmeas_prod := measurable_prod_levelOccupation hm₀ (y := y) hK hξ
  have hne_top : ∫⁻ ω, ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω) ∂μ ≠ ⊤ := by
    rw [lintegral_prod_levelOccupation_eq hm₀ hK hξ hsingle hp hp0 hstreams hind]
    exact ENNReal.prod_ne_top fun i hi ↦ ENNReal.inv_ne_top.mpr (hp0 i hi)
  filter_upwards [ae_lt_top hmeas_prod hne_top] with ω hω
  exact hω.ne

/-- Integrability of the real-valued product of `levelOccupation` across a finite family of
mutually independent streams at `m₀`-measurable random levels. -/
theorem integrable_prod_levelOccupation_toReal
    (hm₀ : m₀ ≤ mΩ) {I : Finset α} {y : α → V} {p : α → ℝ≥0∞}
    {K : α → Ω → ℕ} (hK : ∀ i ∈ I, Measurable[m₀] (K i))
    {ξ : α → ℕ → Ω → V} (hξ : ∀ i ∈ I, ∀ m, Measurable[mΩ] (ξ i m))
    (hsingle : ∀ i ∈ I, iIndepFun (ξ i) μ)
    (hp : ∀ i ∈ I, ∀ m, μ {ω | ξ i m ω = y i} = p i)
    (hp0 : ∀ i ∈ I, p i ≠ 0)
    (hstreams : iIndepFun (fun (i : I) ω m ↦ ξ i m ω) μ)
    (hind : Indep m₀
      (MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance) μ) :
    Integrable
      (fun ω ↦ (∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω)).toReal) μ := by
  have hmeas_prod := measurable_prod_levelOccupation hm₀ (y := y) hK hξ
  refine integrable_toReal_of_lintegral_ne_top hmeas_prod.aemeasurable ?_
  rw [lintegral_prod_levelOccupation_eq hm₀ hK hξ hsingle hp hp0 hstreams hind]
  exact ENNReal.prod_ne_top fun i hi ↦ ENNReal.inv_ne_top.mpr (hp0 i hi)

/-- Exact conditional expectation of the real-valued product of `levelOccupation` given `m₀`:
it equals a.e. the constant `(∏ i ∈ I, (p i)⁻¹).toReal`. -/
theorem condExp_prod_levelOccupation_toReal_ae_eq
    (hm₀ : m₀ ≤ mΩ) {I : Finset α} {y : α → V} {p : α → ℝ≥0∞}
    {K : α → Ω → ℕ} (hK : ∀ i ∈ I, Measurable[m₀] (K i))
    {ξ : α → ℕ → Ω → V} (hξ : ∀ i ∈ I, ∀ m, Measurable[mΩ] (ξ i m))
    (hsingle : ∀ i ∈ I, iIndepFun (ξ i) μ)
    (hp : ∀ i ∈ I, ∀ m, μ {ω | ξ i m ω = y i} = p i)
    (hp0 : ∀ i ∈ I, p i ≠ 0)
    (hstreams : iIndepFun (fun (i : I) ω m ↦ ξ i m ω) μ)
    (hind : Indep m₀
      (MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance) μ) :
    μ[fun ω ↦ (∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω)).toReal | m₀] =ᵐ[μ]
      fun _ ↦ (∏ i ∈ I, (p i)⁻¹).toReal := by
  let H : Ω → ℝ≥0∞ := fun ω ↦ ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω)
  have hH_meas : Measurable[mΩ] H := measurable_prod_levelOccupation hm₀ hK hξ
  have hH_int : Integrable (fun ω ↦ (H ω).toReal) μ :=
    integrable_prod_levelOccupation_toReal hm₀ hK hξ hsingle hp hp0 hstreams hind
  have hH_ne_top : ∀ᵐ ω ∂μ, H ω ≠ ⊤ :=
    ae_prod_levelOccupation_ne_top hm₀ hK hξ hsingle hp hp0 hstreams hind
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀ hH_int
    (fun s _ _ ↦ (integrable_const _).integrableOn) ?_ aestronglyMeasurable_const).symm
  intro s hs _
  have hsΩ : MeasurableSet[mΩ] s := hm₀ s hs
  have hH_lt_top_s : ∀ᵐ ω ∂μ.restrict s, H ω < ⊤ := by
    filter_upwards [ae_restrict_of_ae hH_ne_top] with ω hω
    exact hω.lt_top
  rw [setIntegral_const, smul_eq_mul, measureReal_def,
    integral_toReal hH_meas.aemeasurable.restrict hH_lt_top_s]
  have hset_lint : ∫⁻ ω in s, H ω ∂μ = (∏ i ∈ I, (p i)⁻¹) * μ s := by
    calc
      ∫⁻ ω in s, H ω ∂μ
          = ∫⁻ ω, s.indicator H ω ∂μ := (lintegral_indicator hsΩ H).symm
      _ = ∫⁻ ω, s.indicator (1 : Ω → ℝ≥0∞) ω * H ω ∂μ :=
            lintegral_congr fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
      _ = (∏ i ∈ I, (p i)⁻¹) * ∫⁻ ω, s.indicator (1 : Ω → ℝ≥0∞) ω ∂μ :=
            lintegral_mul_prod_levelOccupation_eq hm₀ hK
              (measurable_const.indicator hs) hξ hsingle hp hp0 hstreams hind
      _ = (∏ i ∈ I, (p i)⁻¹) * μ s := by rw [lintegral_indicator_one hsΩ]
  rw [hset_lint, ENNReal.toReal_mul, mul_comm]

/-- Conditional expectation domination bound: any measurable `g : Ω → ℝ≥0∞` dominated a.e. by
the product of `levelOccupation` at `m₀`-measurable random levels has `m₀`-conditional expectation
of `(g ·).toReal` bounded a.e. by `(∏ i ∈ I, (p i)⁻¹).toReal`. -/
theorem condExp_toReal_ae_le_of_le_prod_levelOccupation
    (hm₀ : m₀ ≤ mΩ) {I : Finset α} {y : α → V} {p : α → ℝ≥0∞}
    {K : α → Ω → ℕ} (hK : ∀ i ∈ I, Measurable[m₀] (K i))
    {ξ : α → ℕ → Ω → V} (hξ : ∀ i ∈ I, ∀ m, Measurable[mΩ] (ξ i m))
    (hsingle : ∀ i ∈ I, iIndepFun (ξ i) μ)
    (hp : ∀ i ∈ I, ∀ m, μ {ω | ξ i m ω = y i} = p i)
    (hp0 : ∀ i ∈ I, p i ≠ 0)
    (hstreams : iIndepFun (fun (i : I) ω m ↦ ξ i m ω) μ)
    (hind : Indep m₀
      (MeasurableSpace.comap (fun ω (i : I) (m : ℕ) ↦ ξ i m ω) inferInstance) μ)
    {g : Ω → ℝ≥0∞} (hg : Measurable[mΩ] g)
    (hle : ∀ᵐ ω ∂μ, g ω ≤ ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω)) :
    μ[fun ω ↦ (g ω).toReal | m₀] ≤ᵐ[μ] fun _ ↦ (∏ i ∈ I, (p i)⁻¹).toReal := by
  let H : Ω → ℝ≥0∞ := fun ω ↦ ∏ i ∈ I, levelOccupation (fun m ↦ ξ i m ω) (y i) (K i ω)
  have hH_int : Integrable (fun ω ↦ (H ω).toReal) μ :=
    integrable_prod_levelOccupation_toReal hm₀ hK hξ hsingle hp hp0 hstreams hind
  have hH_ne_top : ∀ᵐ ω ∂μ, H ω ≠ ⊤ :=
    ae_prod_levelOccupation_ne_top hm₀ hK hξ hsingle hp hp0 hstreams hind
  have htoReal_le : (fun ω ↦ (g ω).toReal) ≤ᵐ[μ] fun ω ↦ (H ω).toReal := by
    filter_upwards [hle, hH_ne_top] with ω hω_le hω_top
    exact ENNReal.toReal_mono hω_top hω_le
  have hg_int : Integrable (fun ω ↦ (g ω).toReal) μ := by
    refine hH_int.mono' (ENNReal.measurable_toReal.comp hg).aestronglyMeasurable ?_
    filter_upwards [htoReal_le] with ω hω
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hω
  exact (condExp_mono hg_int hH_int htoReal_le).trans_eq
    (condExp_prod_levelOccupation_toReal_ae_eq hm₀ hK hξ hsingle hp hp0 hstreams hind)

end MultiStream

/-! ### Non-vacuity witness on fair coin flips -/

section Witness

/-- Non-vacuity witness on fair coin flips `ℕ → Bool` under `Measure.infinitePi`: the coordinate
projections form an independent sequence with hit probability `2⁻¹` for `true`, every level
occupation has exact expectation `2` and is a.e. finite, and at horizon `m = 2` the exact
binomial probability of hitting `true` once is `2⁻¹`. -/
theorem exists_nontrivial_directionHitCount_witness :
    ∃ (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ ∧
      iIndepFun (fun n (ω : ℕ → Bool) ↦ ω n) μ ∧
      (∀ n, μ {ω : ℕ → Bool | ω n = true} = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ k, ∫⁻ ω, levelOccupation ω true k ∂μ = 2) ∧
      (∀ k, ∀ᵐ ω ∂μ, levelOccupation ω true k ≠ ⊤) ∧
      μ {ω : ℕ → Bool | prefixHitCount ω true 2 = 1} = (2 : ℝ≥0∞)⁻¹ := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hν_true : ν {true} = (2 : ℝ≥0∞)⁻¹ := by simp [ν]
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hmeas : ∀ n : ℕ, Measurable (fun ω : ℕ → Bool ↦ ω n) := fun n ↦ measurable_pi_apply n
  have hindep : iIndepFun (fun n (ω : ℕ → Bool) ↦ ω n) μ := by
    simpa [μ] using iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun (_ : ℕ) b ↦ b)
      (fun _ ↦ measurable_id)
  have hp : ∀ n : ℕ, μ {ω : ℕ → Bool | ω n = true} = (2 : ℝ≥0∞)⁻¹ := by
    intro n
    have heval := (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet
    simpa [μ, Set.preimage, hν_true] using heval
  have hp0 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  refine ⟨μ, hμ_prob, hindep, hp, ?_, ?_, ?_⟩
  · intro k
    simpa using lintegral_levelOccupation_eq_inv (μ := μ) hmeas hindep hp hp0 k
  · intro k
    exact ae_levelOccupation_ne_top (μ := μ) hmeas hindep hp hp0 k
  · have h := measure_prefixHitCount_eq (μ := μ) hmeas hindep hp 2 1
    have hchoose : (Nat.choose 2 1 : ℝ≥0∞) = 2 := by norm_num
    rw [h]
    simp only [Nat.reduceLeDiff, ↓reduceIte, hchoose, pow_one, Nat.reduceSub,
      ENNReal.one_sub_inv_two]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

end Witness

end ProbabilityTheory
