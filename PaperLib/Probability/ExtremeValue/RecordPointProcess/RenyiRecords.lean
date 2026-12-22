module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Data.Set.Card
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Rényi Record Indicators, Record Times, and Threshold Count Duality

This module develops the discrete theory of upper strict records for real sequences `Y : ℕ → ℝ`
and i.i.d. atomless real random sequences `Y : ℕ → Ω → ℝ` (Resnick, *Extreme Values, Regular
Variation and Point Processes*, §4.1–4.2):

1. **Deterministic strict records, record times, and record values**:
   `IsStrictRecord`, `recordIndicator`, `recordBool`, `nthRecordTime`, `nthRecordValue`,
   `recordCountLe`, strict monotonicity of record times and record values, finiteness of
   bounded-threshold records, and threshold record-count duality
   `ncard_records_Ioc_ge_iff_nthRecordValue_le`.
2. **Lehmer-code permutation bijection and chamber sorting**:
   an explicit bijection `permEquivLeftMaxCode : Equiv.Perm (Fin n) ≃ ∀ k : Fin n, Fin (k.1 + 1)`
   recording how many indices `m < k` satisfy `σ m < σ k`, so strict records of `z ∘ σ` at `k`
   correspond exactly to maximal code entries `(permEquivLeftMaxCode n σ k).1 = k.1`.
3. **Rényi's record independence theorem**:
   for i.i.d. atomless real random variables `Y : ℕ → Ω → ℝ`, the strict record indicators
   `j ↦ recordIndicator (fun m ↦ Y m ω) j` are mutually independent Bernoulli variables with
   `P.real {ω | IsStrictRecord (fun m ↦ Y m ω) j} = (j + 1 : ℝ)⁻¹`; every finite prefix of record
   indicators is jointly independent of the sorted order statistics (and hence of both the prefix
   maximum and minimum); and the partial record count `R_n = ∑ j < n, I_j` has exact probability
   generating function `∏ j ∈ Finset.range n, (1 + (s - 1) / (j + 1))`.
4. **Domain-authentic witnesses**:
   constant sequences fail the atomless probability formula (`0 ≠ 1/2`), whereas atomless i.i.d.
   samples realize Rényi's independence law.

## Main declarations

- `ProbabilityTheory.IsStrictRecord`, `ProbabilityTheory.recordIndicator`,
  `ProbabilityTheory.recordBool`, `ProbabilityTheory.nthRecordTime`,
  `ProbabilityTheory.nthRecordValue`, `ProbabilityTheory.recordCountLe`.
- `ProbabilityTheory.ncard_records_Ioc_ge_iff_nthRecordValue_le`: exact threshold duality between
  counting strict records in `(u, u + r]` and bounding the `(N(u) + k - 1)`-th record value.
- `ProbabilityTheory.permEquivLeftMaxCode`: Lehmer-code bijection on `Equiv.Perm (Fin n)`.
- `ProbabilityTheory.probReal_isStrictRecord_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.iIndepFun_recordBool_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.iIndepFun_recordIndicator_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.indepFun_recordIndicators_orderStatistics_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.indepFun_recordIndicators_prefixMax_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.indepFun_recordIndicators_prefixMin_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.integral_pow_recordCount_of_iIndepFun_noAtoms`: Rényi's theorem, independence
  from prefix order statistics/maxima/minima, and the generating function of record counts.
- `ProbabilityTheory.probReal_isStrictRecord_const_one_ne_half`: negative atomic witness.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic Strict Records, Record Times, and Threshold Duality -/

section DeterministicRecords

/-- Index `j : ℕ` is a **strict upper record time** of `Y : ℕ → ℝ` if `Y m < Y j` for every
strictly earlier index `m < j`. In particular `j = 0` is always a strict record time. -/
def IsStrictRecord (Y : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ m < j, Y m < Y j

/-- Definitional unfolding of `ProbabilityTheory.IsStrictRecord`. -/
theorem isStrictRecord_def (Y : ℕ → ℝ) (j : ℕ) :
    IsStrictRecord Y j = ∀ m < j, Y m < Y j := (rfl)

/-- Logical characterization of `ProbabilityTheory.IsStrictRecord`. -/
theorem isStrictRecord_iff (Y : ℕ → ℝ) (j : ℕ) :
    IsStrictRecord Y j ↔ ∀ m < j, Y m < Y j := Iff.rfl

/-- Index `0` is always a strict record time of any sequence `Y : ℕ → ℝ`. -/
@[simp]
theorem isStrictRecord_zero (Y : ℕ → ℝ) : IsStrictRecord Y 0 :=
  fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)

/-- Index `j + 1` is a strict record time if and only if `Y (j + 1)` strictly exceeds the maximum
of `Y` over `{0, …, j}`. -/
theorem isStrictRecord_succ_iff (Y : ℕ → ℝ) (j : ℕ) :
    IsStrictRecord Y (j + 1) ↔
      (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one Y < Y (j + 1) := by
  rw [isStrictRecord_iff, Finset.sup'_lt_iff]
  simp only [Finset.mem_range]

/-- Indicator in `ℕ` (`1` at a strict record time, `0` otherwise). -/
def recordIndicator (Y : ℕ → ℝ) (j : ℕ) : ℕ := by
  classical exact if IsStrictRecord Y j then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.recordIndicator`. -/
theorem recordIndicator_def (Y : ℕ → ℝ) (j : ℕ) :
    recordIndicator Y j = (by classical exact if IsStrictRecord Y j then 1 else 0) := (rfl)

/-- `recordIndicator Y j = 1` if and only if `IsStrictRecord Y j`. -/
@[simp, grind =]
theorem recordIndicator_eq_one_iff (Y : ℕ → ℝ) (j : ℕ) :
    recordIndicator Y j = 1 ↔ IsStrictRecord Y j := by
  classical
  rw [recordIndicator_def]
  split_ifs with h <;> simp [h]

/-- `recordIndicator Y j = 0` if and only if `¬ IsStrictRecord Y j`. -/
@[simp, grind =]
theorem recordIndicator_eq_zero_iff (Y : ℕ → ℝ) (j : ℕ) :
    recordIndicator Y j = 0 ↔ ¬ IsStrictRecord Y j := by
  classical
  rw [recordIndicator_def]
  split_ifs with h <;> simp [h]

/-- At `j = 0`, `recordIndicator Y 0 = 1`. -/
@[simp, grind =]
theorem recordIndicator_zero (Y : ℕ → ℝ) : recordIndicator Y 0 = 1 :=
  (recordIndicator_eq_one_iff Y 0).mpr (isStrictRecord_zero Y)

/-- Boolean strict-record indicator (`true` at a strict record time, `false` otherwise). -/
def recordBool (Y : ℕ → ℝ) (j : ℕ) : Bool := by
  classical exact decide (IsStrictRecord Y j)

/-- Definitional unfolding of `ProbabilityTheory.recordBool`. -/
theorem recordBool_def (Y : ℕ → ℝ) (j : ℕ) :
    recordBool Y j = (by classical exact decide (IsStrictRecord Y j)) := (rfl)

/-- `recordBool Y j = true` if and only if `IsStrictRecord Y j`. -/
@[simp, grind =]
theorem recordBool_eq_true_iff (Y : ℕ → ℝ) (j : ℕ) :
    recordBool Y j = true ↔ IsStrictRecord Y j := by
  classical
  rw [recordBool_def, decide_eq_true_eq]

/-- `recordBool Y j = false` if and only if `¬ IsStrictRecord Y j`. -/
@[simp, grind =]
theorem recordBool_eq_false_iff (Y : ℕ → ℝ) (j : ℕ) :
    recordBool Y j = false ↔ ¬ IsStrictRecord Y j := by
  classical
  rw [recordBool_def, decide_eq_false_iff_not]

/-- At `j = 0`, `recordBool Y 0 = true`. -/
@[simp, grind =]
theorem recordBool_zero (Y : ℕ → ℝ) : recordBool Y 0 = true :=
  (recordBool_eq_true_iff Y 0).mpr (isStrictRecord_zero Y)

/-- `recordIndicator` is obtained from `recordBool` by mapping `true ↦ 1` and `false ↦ 0`. -/
theorem recordIndicator_eq_toNat_recordBool (Y : ℕ → ℝ) (j : ℕ) :
    recordIndicator Y j = (recordBool Y j).toNat := by
  by_cases h : IsStrictRecord Y j
  · rw [(recordIndicator_eq_one_iff Y j).mpr h, (recordBool_eq_true_iff Y j).mpr h]; rfl
  · rw [(recordIndicator_eq_zero_iff Y j).mpr h, (recordBool_eq_false_iff Y j).mpr h]; rfl

/-- The `k`-th strict record time `L_k` (zero-indexed, so `L_0 = 0`), defined via `Nat.nth`. -/
def nthRecordTime (Y : ℕ → ℝ) (k : ℕ) : ℕ :=
  Nat.nth (IsStrictRecord Y) k

/-- Definitional unfolding of `ProbabilityTheory.nthRecordTime`. -/
theorem nthRecordTime_def (Y : ℕ → ℝ) (k : ℕ) :
    nthRecordTime Y k = Nat.nth (IsStrictRecord Y) k := (rfl)

/-- The `k`-th strict record value `Y (L_k)`. -/
def nthRecordValue (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  Y (nthRecordTime Y k)

/-- Definitional unfolding of `ProbabilityTheory.nthRecordValue`. -/
theorem nthRecordValue_def (Y : ℕ → ℝ) (k : ℕ) :
    nthRecordValue Y k = Y (nthRecordTime Y k) := (rfl)

/-- The `0`-th strict record time is always `0`. -/
@[simp, grind =]
theorem nthRecordTime_zero (Y : ℕ → ℝ) : nthRecordTime Y 0 = 0 := by
  rw [nthRecordTime_def, Nat.nth_zero]
  exact Nat.sInf_eq_zero.mpr (Or.inl (isStrictRecord_zero Y))

/-- The `0`-th strict record value is `Y 0`. -/
@[simp, grind =]
theorem nthRecordValue_zero (Y : ℕ → ℝ) : nthRecordValue Y 0 = Y 0 := by
  rw [nthRecordValue_def, nthRecordTime_zero]

/-- When `Y` has infinitely many strict record times, `nthRecordTime Y k` is a strict record time
for every `k : ℕ`. -/
theorem isStrictRecord_nthRecordTime {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite) (k : ℕ) :
    IsStrictRecord Y (nthRecordTime Y k) :=
  Nat.nth_mem_of_infinite hinf k

/-- When `Y` has infinitely many strict record times, `nthRecordTime Y` is strictly increasing. -/
theorem strictMono_nthRecordTime {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite) :
    StrictMono (nthRecordTime Y) :=
  Nat.nth_strictMono hinf

/-- When `Y` has infinitely many strict record times, `nthRecordValue Y` is strictly increasing. -/
theorem strictMono_nthRecordValue {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite) :
    StrictMono (nthRecordValue Y) := by
  intro a b hab
  exact isStrictRecord_nthRecordTime hinf b _ (strictMono_nthRecordTime hinf hab)

/-- When `Y` has infinitely many strict record times, every strict record time `j` equals
`nthRecordTime Y k` for a unique `k : ℕ`. -/
theorem existsUnique_nthRecordTime_eq {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite) {j : ℕ} (hj : IsStrictRecord Y j) :
    ∃! k : ℕ, nthRecordTime Y k = j := by
  classical
  refine ⟨Nat.count (IsStrictRecord Y) j, Nat.nth_count hj, fun k hk ↦ ?_⟩
  exact (strictMono_nthRecordTime hinf).injective (hk.trans (Nat.nth_count hj).symm)

/-- A sequence `Y : ℕ → ℝ` whose range is not bounded above has infinitely many strict records. -/
theorem infinite_isStrictRecord_of_not_bddAbove {Y : ℕ → ℝ} (hnb : ¬ BddAbove (Set.range Y)) :
    {j : ℕ | IsStrictRecord Y j}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let M : ℝ := if hne : hfin.toFinset.Nonempty then hfin.toFinset.sup' hne Y else Y 0
  have hbound : ∀ n : ℕ, Y n ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hrec : IsStrictRecord Y n
      · have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hrec
        have hne : hfin.toFinset.Nonempty := ⟨n, hmem⟩
        simp only [M, hne, ↓reduceDIte]
        exact Finset.le_sup' Y hmem
      · rw [isStrictRecord_iff] at hrec
        push Not at hrec
        obtain ⟨m, hmn, hle⟩ := hrec
        exact hle.trans (ih m hmn)
  exact hnb ⟨M, by rintro _ ⟨n, rfl⟩; exact hbound n⟩

/-- If `Y : ℕ → ℝ` has unbounded range above, then `nthRecordValue Y k → +∞` as `k → ∞`. -/
theorem tendsto_nthRecordValue_atTop_of_not_bddAbove {Y : ℕ → ℝ}
    (hnb : ¬ BddAbove (Set.range Y)) :
    Tendsto (nthRecordValue Y) atTop atTop := by
  have hinf := infinite_isStrictRecord_of_not_bddAbove hnb
  rw [tendsto_atTop_atTop]
  intro b
  have hex : ∃ n : ℕ, b < Y n := by
    by_contra h
    push Not at h
    exact hnb ⟨b, by rintro _ ⟨n, rfl⟩; exact h n⟩
  obtain ⟨n, hn⟩ := hex
  have hle_rec : ∀ m : ℕ, ∃ k : ℕ, Y m ≤ nthRecordValue Y k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hrec : IsStrictRecord Y m
      · obtain ⟨k, hk, -⟩ := existsUnique_nthRecordTime_eq hinf hrec
        exact ⟨k, by rw [nthRecordValue_def, hk]⟩
      · rw [isStrictRecord_iff] at hrec
        push Not at hrec
        obtain ⟨r, hrm, hle⟩ := hrec
        obtain ⟨k, hk⟩ := ih r hrm
        exact ⟨k, hle.trans hk⟩
  obtain ⟨k, hk⟩ := hle_rec n
  refine ⟨k, fun m hm ↦ ?_⟩
  exact hn.le.trans (hk.trans ((strictMono_nthRecordValue hinf).monotone hm))

/-- Number of strict records of `Y` with value at most `u`. -/
def recordCountLe (Y : ℕ → ℝ) (u : ℝ) : ℕ :=
  {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u}.ncard

/-- Definitional unfolding of `ProbabilityTheory.recordCountLe`. -/
theorem recordCountLe_def (Y : ℕ → ℝ) (u : ℝ) :
    recordCountLe Y u = {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u}.ncard := (rfl)

/-- If `Y` has infinitely many strict records with `nthRecordValue Y k → +∞`, then for every
threshold `u : ℝ` only finitely many strict records satisfy `Y j ≤ u`. -/
theorem finite_records_le_of_tendsto_atTop {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite)
    (htend : Tendsto (nthRecordValue Y) atTop atTop) (u : ℝ) :
    {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u}.Finite := by
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp htend) (u + 1)
  have hsub : {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u} ⊆ nthRecordTime Y '' Set.Iio K := by
    intro j ⟨hj, hju⟩
    obtain ⟨k, hk, -⟩ := existsUnique_nthRecordTime_eq hinf hj
    refine ⟨k, ?_, hk⟩
    by_contra hkge
    have h1 : u + 1 ≤ nthRecordValue Y k := hK k (not_lt.mp hkge)
    rw [nthRecordValue_def, hk] at h1
    linarith
  exact ((Set.finite_Iio K).image (nthRecordTime Y)).subset hsub

private lemma ncard_Iio_nat (k : ℕ) : (Set.Iio k).ncard = k := by
  have heq : (Set.Iio k : Set ℕ) = ↑(Finset.range k) := by ext m; simp
  rw [heq, Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_Iic_nat (k : ℕ) : (Set.Iic k).ncard = k + 1 := by
  have heq : (Set.Iic k : Set ℕ) = ↑(Finset.range (k + 1)) := by
    ext m; simp
  rw [heq, Set.ncard_coe_finset, Finset.card_range]

/-- Characterization of the strict records below `u` as the initial segment
`nthRecordTime Y '' Set.Iio (recordCountLe Y u)`. -/
theorem records_le_eq_image_Iio {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite)
    (htend : Tendsto (nthRecordValue Y) atTop atTop) (u : ℝ) :
    {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u} = nthRecordTime Y '' Set.Iio (recordCountLe Y u) := by
  let S : Set ℕ := {k : ℕ | nthRecordValue Y k ≤ u}
  have hbij : nthRecordTime Y '' S = {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u} := by
    ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq, S, nthRecordValue_def]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨isStrictRecord_nthRecordTime hinf k, hk⟩
    · rintro ⟨hj, hju⟩
      obtain ⟨k, hk, -⟩ := existsUnique_nthRecordTime_eq hinf hj
      exact ⟨k, hk.symm ▸ hju, hk⟩
  have hSfin : S.Finite := by
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp htend) (u + 1)
    exact (Set.finite_Iio K).subset fun k hk ↦ by
      by_contra hge
      have h1 : u + 1 ≤ nthRecordValue Y k := hK k (not_lt.mp hge)
      have h2 : nthRecordValue Y k ≤ u := hk
      linarith
  have hSdown : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦
    ((strictMono_nthRecordValue hinf).monotone hab).trans hb
  have hSIio : S = Set.Iio S.ncard := by
    by_cases hne : S.Nonempty
    · have hmem : ∀ k < S.ncard, k ∈ S := by
        intro k hk
        by_contra hnot
        have hsub : S ⊆ Set.Iio k := fun m hm ↦ by
          by_contra hmge
          exact hnot (hSdown k m (not_lt.mp hmge) hm)
        have hle : S.ncard ≤ (Set.Iio k).ncard := Set.ncard_le_ncard hsub (Set.finite_Iio k)
        rw [ncard_Iio_nat] at hle
        omega
      ext k
      simp only [Set.mem_Iio]
      constructor
      · intro hk
        by_contra hkge
        have hsub : Set.Iic k ⊆ S := fun m hm ↦ hSdown m k hm hk
        have hle : (Set.Iic k).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hSfin
        rw [ncard_Iic_nat] at hle
        omega
      · exact hmem k
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hcard : recordCountLe Y u = S.ncard := by
    rw [recordCountLe_def, ← hbij,
      Set.ncard_image_of_injective S (strictMono_nthRecordTime hinf).injective]
  rw [← hbij, hcard]
  exact congrArg (nthRecordTime Y '' ·) hSIio

/-- **Threshold record-count duality.** Suppose `Y : ℕ → ℝ` has infinitely many strict records
with `nthRecordValue Y k → +∞`. Then for all `u : ℝ`, `r > 0`, and `k ≥ 1`, there are at least
`k` strict records in `(u, u + r]` if and only if the `(recordCountLe Y u + k - 1)`-th record
value is at most `u + r`. -/
theorem ncard_records_Ioc_ge_iff_nthRecordValue_le {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord Y j}.Infinite)
    (htend : Tendsto (nthRecordValue Y) atTop atTop)
    {u r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ {j : ℕ | IsStrictRecord Y j ∧ u < Y j ∧ Y j ≤ u + r}.ncard ↔
      nthRecordValue Y (recordCountLe Y u + k - 1) ≤ u + r := by
  let A : Set ℕ := {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u}
  let B : Set ℕ := {j : ℕ | IsStrictRecord Y j ∧ u < Y j ∧ Y j ≤ u + r}
  let C : Set ℕ := {j : ℕ | IsStrictRecord Y j ∧ Y j ≤ u + r}
  have hAfin : A.Finite := finite_records_le_of_tendsto_atTop hinf htend u
  have hCfin : C.Finite := finite_records_le_of_tendsto_atTop hinf htend (u + r)
  have hBfin : B.Finite := hCfin.subset fun j hj ↦ ⟨hj.1, hj.2.2⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun j hjA hjB ↦ not_lt_of_ge hjA.2 hjB.2.1
  have hunion : A ∪ B = C := by
    ext j
    simp only [Set.mem_union, Set.mem_ofPred_eq, A, B, C]
    constructor
    · rintro (⟨hj, hle⟩ | ⟨hj, -, hle⟩)
      · exact ⟨hj, by linarith⟩
      · exact ⟨hj, hle⟩
    · rintro ⟨hj, hle⟩
      rcases le_or_gt (Y j) u with hju | hju
      · exact Or.inl ⟨hj, hju⟩
      · exact Or.inr ⟨hj, hju, hle⟩
  have hadd : recordCountLe Y u + B.ncard = recordCountLe Y (u + r) := by
    rw [recordCountLe_def, recordCountLe_def, ← Set.ncard_union_eq hdisj hAfin hBfin, hunion]
  have hCeq : C = nthRecordTime Y '' Set.Iio (recordCountLe Y (u + r)) :=
    records_le_eq_image_Iio hinf htend (u + r)
  have hidx_iff : ∀ m : ℕ, nthRecordValue Y m ≤ u + r ↔ m < recordCountLe Y (u + r) := by
    intro m
    constructor
    · intro hm
      have hmem : nthRecordTime Y m ∈ C := ⟨isStrictRecord_nthRecordTime hinf m, hm⟩
      rw [hCeq] at hmem
      obtain ⟨m', hm', heq⟩ := hmem
      have hm_eq : m' = m := (strictMono_nthRecordTime hinf).injective heq
      exact hm_eq ▸ hm'
    · intro hm
      have hmem : nthRecordTime Y m ∈ nthRecordTime Y '' Set.Iio (recordCountLe Y (u + r)) :=
        ⟨m, hm, rfl⟩
      rw [← hCeq] at hmem
      exact hmem.2
  rw [hidx_iff]
  change k ≤ B.ncard ↔ recordCountLe Y u + k - 1 < recordCountLe Y (u + r)
  omega

end DeterministicRecords

/-! ### 2. Lehmer-Code Bijection on `Equiv.Perm (Fin n)` -/

section LehmerCode

/-- The left-rank (reverse Lehmer) code of a permutation `σ : Equiv.Perm (Fin n)`: at position `k`,
count how many earlier indices `m < k` satisfy `σ m < σ k`. Thus `σ` has a strict record at `k`
(i.e. `∀ m < k, σ m < σ k`) if and only if coordinate `k` equals `k.1`. -/
def leftMaxCode {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Fin (k.val + 1) :=
  ⟨#{m : Fin n | m < k ∧ σ m < σ k}, by
    have hsub : (Finset.univ.filter fun m : Fin n ↦ m < k ∧ σ m < σ k) ⊆
        Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < (k : ℕ) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hm.1
    have hcard : #(Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < (k : ℕ)) = k.val := by
      rw [Fin.card_filter_val_lt]
      exact Nat.min_eq_right k.isLt.le
    exact Nat.lt_succ_of_le ((Finset.card_le_card hsub).trans_eq hcard)⟩

/-- Coordinate `k` of `leftMaxCode σ` equals `k.1` if and only if `σ m < σ k` for all `m < k`. -/
theorem leftMaxCode_eq_last_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (leftMaxCode σ k).val = k.val ↔ ∀ m : Fin n, m < k → σ m < σ k := by
  let A : Finset (Fin n) := Finset.univ.filter fun m ↦ (m : ℕ) < (k : ℕ)
  let B : Finset (Fin n) := Finset.univ.filter fun m ↦ m < k ∧ σ m < σ k
  have hBA : B ⊆ A := fun m hm ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hm.1
  have hAcard : #A = k.val := by
    rw [Fin.card_filter_val_lt]
    exact Nat.min_eq_right k.isLt.le
  change #B = k.val ↔ ∀ m : Fin n, m < k → σ m < σ k
  rw [← hAcard]
  constructor
  · intro heq m hm
    have hBeq : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
    have hmB : m ∈ B := hBeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    exact (Finset.mem_filter.mp hmB).2.2
  · intro hall
    have hBeq : B = A := by
      ext m
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall m h⟩⟩
    rw [hBeq]

private lemma leftMaxCode_injective {n : ℕ} :
    Function.Injective (leftMaxCode (n := n)) := by
  intro σ τ hst
  suffices ∀ d : ℕ, ∀ k : Fin n, n - 1 - k.val ≤ d → σ k = τ k by
    ext k
    exact congrArg Fin.val (this n k (by omega))
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk_last : ∀ m : Fin n, m ≤ k := fun m ↦ by
      change m.val ≤ k.val
      omega
    have hcnt (ρ : Equiv.Perm (Fin n)) :
        #(Finset.univ.filter fun m : Fin n ↦ m < k ∧ ρ m < ρ k) = (ρ k).val := by
      have hset : (Finset.univ.filter fun m : Fin n ↦ m < k ∧ ρ m < ρ k) =
          Finset.univ.filter fun m : Fin n ↦ ρ m < ρ k := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_ne (hk_last m) ?_, h⟩⟩
        rintro rfl
        exact lt_irrefl _ h
      rw [hset]
      have himg : (Finset.univ.filter fun m : Fin n ↦ ρ m < ρ k).image ρ =
          Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (ρ k : ℕ) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨by rintro ⟨m, hm, rfl⟩; exact hm,
          fun hj ↦ ⟨ρ.symm j, by simpa using hj, ρ.apply_symm_apply j⟩⟩
      rw [← Finset.card_image_of_injective _ ρ.injective, himg, Fin.card_filter_val_lt]
      exact Nat.min_eq_right (ρ k).isLt.le
    have hval := congrArg (fun f : ∀ j : Fin n, Fin (j.val + 1) ↦ (f k).val) hst
    simp only [leftMaxCode] at hval
    rw [hcnt σ, hcnt τ] at hval
    exact Fin.ext hval
  | succ d ih =>
    intro k hk
    have hgt : ∀ m : Fin n, k < m → σ m = τ m := fun m hm ↦ ih m (by
      change k.val < m.val at hm
      omega)
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ ∀ m : Fin n, k < m → σ m ≠ j
    have hσmem : σ k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm heq ↦
      (ne_of_gt hm) (σ.injective heq)⟩
    have hτmem : τ k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm heq ↦
      (ne_of_gt hm) (τ.injective ((hgt m hm).symm.trans heq))⟩
    have hcnt (ρ : Equiv.Perm (Fin n)) (hρgt : ∀ m : Fin n, k < m → ρ m = σ m) :
        #(Finset.univ.filter fun m : Fin n ↦ m < k ∧ ρ m < ρ k) = #{j ∈ S | j < ρ k} := by
      have himg : (Finset.univ.filter fun m : Fin n ↦ m < k ∧ ρ m < ρ k).image ρ =
          S.filter fun j ↦ j < ρ k := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨m, ⟨hmk, hlt⟩, rfl⟩
          refine ⟨fun r hr heq ↦ ?_, hlt⟩
          have hr' : ρ r = ρ m := (hρgt r hr).trans heq
          have : r = m := ρ.injective hr'
          subst this
          exact (lt_trans hmk hr).false
        · rintro ⟨hS, hlt⟩
          refine ⟨ρ.symm j, ⟨?_, by simpa using hlt⟩, ρ.apply_symm_apply j⟩
          rcases lt_trichotomy (ρ.symm j) k with hlt' | heq' | hgt'
          · exact hlt'
          · exfalso
            have : j = ρ k := by rw [← heq', ρ.apply_symm_apply]
            exact lt_irrefl _ (this ▸ hlt)
          · exfalso
            exact hS (ρ.symm j) hgt' ((hρgt _ hgt').symm.trans (ρ.apply_symm_apply j))
      rw [← Finset.card_image_of_injective _ ρ.injective, himg]
    have hval := congrArg (fun f : ∀ j : Fin n, Fin (j.val + 1) ↦ (f k).val) hst
    simp only [leftMaxCode] at hval
    rw [hcnt σ (fun _ _ ↦ rfl), hcnt τ (fun m hm ↦ (hgt m hm).symm)] at hval
    rcases lt_trichotomy (σ k) (τ k) with hlt | heq | hgt'
    · exfalso
      have hss : (S.filter fun j ↦ j < σ k) ⊂ (S.filter fun j ↦ j < τ k) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hj.2.trans hlt⟩
        · have hmem : σ k ∈ S.filter fun j ↦ j < τ k := Finset.mem_filter.mpr ⟨hσmem, hlt⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      exact (Finset.card_lt_card hss).ne hval
    · exact heq
    · exfalso
      have hss : (S.filter fun j ↦ j < τ k) ⊂ (S.filter fun j ↦ j < σ k) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hj.2.trans hgt'⟩
        · have hmem : τ k ∈ S.filter fun j ↦ j < σ k := Finset.mem_filter.mpr ⟨hτmem, hgt'⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      exact (Finset.card_lt_card hss).ne hval.symm

/-- **Lehmer-code bijection** `Equiv.Perm (Fin n) ≃ ∀ k : Fin n, Fin (k.1 + 1)` mapping `σ` to
`k ↦ #{m < k | σ m < σ k}`. -/
def permEquivLeftMaxCode (n : ℕ) : Equiv.Perm (Fin n) ≃ ∀ k : Fin n, Fin (k.val + 1) :=
  Equiv.ofBijective (leftMaxCode (n := n)) <| by
    have hcard : Fintype.card (Equiv.Perm (Fin n)) =
      Fintype.card (∀ k : Fin n, Fin (k.val + 1)) := by
      rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
      simp only [Fintype.card_fin]
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ k + 1) n, Finset.prod_range_add_one_eq_factorial]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨leftMaxCode_injective, hcard⟩

/-- Evaluation of `ProbabilityTheory.permEquivLeftMaxCode`. -/
@[simp, grind =]
theorem permEquivLeftMaxCode_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    permEquivLeftMaxCode n σ k = leftMaxCode σ k := (rfl)

/-- For a strictly increasing tuple `z : Fin n → ℝ` and a permutation `σ : Equiv.Perm (Fin n)`,
index `k` is a strict record of `z ∘ σ` if and only if `(permEquivLeftMaxCode n σ k).1 = k.1`. -/
theorem isStrictRecord_comp_perm_iff {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (∀ m : Fin n, m < k → z (σ m) < z (σ k)) ↔ (permEquivLeftMaxCode n σ k).val = k.val := by
  rw [permEquivLeftMaxCode_apply, leftMaxCode_eq_last_iff]
  exact ⟨fun h m hm ↦ hz.lt_iff_lt.mp (h m hm), fun h m hm ↦ hz (h m hm)⟩

end LehmerCode

/-! ### 3. Rényi's Record Independence Theorem -/

section RenyiIndependence

private def prefixRecordBool (n : ℕ) (x : Fin n → ℝ) (k : Fin n) : Bool := by
  classical exact decide (∀ m : Fin n, m < k → x m < x k)

private lemma measurable_prefixRecordBool (n : ℕ) :
    Measurable (prefixRecordBool n) := by
  classical
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hset : MeasurableSet {x : Fin n → ℝ | ∀ m : Fin n, m < k → x m < x k} := by
    have heq : {x : Fin n → ℝ | ∀ m : Fin n, m < k → x m < x k} =
        ⋂ m : {m : Fin n // m < k}, {x : Fin n → ℝ | x m.val < x k} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_lt (measurable_pi_apply m.val) (measurable_pi_apply k)
  have hite : (fun x : Fin n → ℝ ↦ prefixRecordBool n x k) =
      fun x ↦ if x ∈ {y : Fin n → ℝ | ∀ m : Fin n, m < k → y m < y k} then true else false := by
    ext x
    simp only [prefixRecordBool, Set.mem_ofPred_eq]
    by_cases hx : ∀ m : Fin n, m < k → x m < x k <;> simp [hx]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

private def recordBoolOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Bool :=
  decide ((permEquivLeftMaxCode n σ k).val = k.val)

private def recordBoolBernoulli (k : ℕ) : Measure Bool :=
  (((k + 1 : ℝ≥0∞)⁻¹) • Measure.dirac true) +
    (((k : ℝ≥0∞) / (k + 1 : ℝ≥0∞)) • Measure.dirac false)

private lemma isProbabilityMeasure_recordBoolBernoulli (k : ℕ) :
    IsProbabilityMeasure (recordBoolBernoulli k) := by
  refine ⟨?_⟩
  simp only [recordBoolBernoulli, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  have hpos : (k + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have htop : (k + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
  calc
    (k + 1 : ℝ≥0∞)⁻¹ + (k : ℝ≥0∞) / (k + 1 : ℝ≥0∞)
        = (1 : ℝ≥0∞) / (k + 1 : ℝ≥0∞) + (k : ℝ≥0∞) / (k + 1 : ℝ≥0∞) := by rw [one_div]
    _ = (1 + (k : ℝ≥0∞)) / (k + 1 : ℝ≥0∞) := (ENNReal.add_div).symm
    _ = (k + 1 : ℝ≥0∞) / (k + 1 : ℝ≥0∞) := by rw [add_comm]
    _ = 1 := ENNReal.div_self hpos htop

private lemma recordBoolBernoulli_singleton_true (k : ℕ) :
    recordBoolBernoulli k {true} = (k + 1 : ℝ≥0∞)⁻¹ := by
  simp [recordBoolBernoulli]

private lemma recordBoolBernoulli_singleton_false (k : ℕ) :
    recordBoolBernoulli k {false} = (k : ℝ≥0∞) / (k + 1 : ℝ≥0∞) := by
  simp [recordBoolBernoulli]

private lemma sum_dirac_recordBoolOfPerm_symm (n : ℕ) :
    (Measure.sum fun σ : Equiv.Perm (Fin n) ↦ Measure.dirac (recordBoolOfPerm σ.symm)) =
      (n.factorial : ℝ≥0∞) • Measure.pi (fun k : Fin n ↦ recordBoolBernoulli k.val) := by
  classical
  have (k : Fin n) : IsProbabilityMeasure (recordBoolBernoulli k.val) :=
    isProbabilityMeasure_recordBoolBernoulli k.val
  have hcount_b (b : Fin n → Bool) :
      (Measure.sum fun σ : Equiv.Perm (Fin n) ↦ Measure.dirac (recordBoolOfPerm σ.symm)) {b} =
        ((n.factorial : ℝ≥0∞) • Measure.pi (fun k : Fin n ↦ recordBoolBernoulli k.val)) {b} := by
    rw [Measure.sum_apply _ (measurableSet_singleton b)]
    simp_rw [Measure.dirac_apply' _ (measurableSet_singleton b)]
    have htsum : (∑' σ : Equiv.Perm (Fin n),
          ({b} : Set _).indicator 1 (recordBoolOfPerm σ.symm)) =
        (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          recordBoolOfPerm σ.symm = b) : ℝ≥0∞) := by
      rw [tsum_fintype, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases h : recordBoolOfPerm σ.symm = b <;> simp [h]
    rw [htsum]
    -- Reindex by `σ ↦ permEquivLeftMaxCode n σ.symm`
    let e : Equiv.Perm (Fin n) ≃ ∀ k : Fin n, Fin (k.val + 1) :=
      (Equiv.inv (Equiv.Perm (Fin n))).trans (permEquivLeftMaxCode n)
    let T (k : Fin n) : Finset (Fin (k.val + 1)) :=
      Finset.univ.filter fun j ↦ decide (j.val = k.val) = b k
    have hbij : #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ recordBoolOfPerm σ.symm = b) =
        #(Fintype.piFinset T) := by
      refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ e.injective h)
        (fun c hc ↦ ?_)
      · rw [Fintype.mem_piFinset]
        intro k
        have hσ' := congrFun (Finset.mem_filter.mp hσ).2 k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'⟩
      · refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply c⟩
        funext k
        have hck := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hc) k)).2
        have happly : leftMaxCode (e.symm c).symm k = c k :=
          congrFun (e.apply_symm_apply c) k
        simpa [recordBoolOfPerm, happly] using hck
    rw [hbij, Fintype.card_piFinset, Nat.cast_prod]
    have hfac : (n.factorial : ℝ≥0∞) = ∏ k : Fin n, (k.val + 1 : ℝ≥0∞) := by
      have hnat : n.factorial = ∏ k : Fin n, (k.val + 1) := by
        rw [Fin.prod_univ_eq_prod_range (fun k ↦ k + 1) n, Finset.prod_range_add_one_eq_factorial]
      rw [hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun k _ ↦ by push_cast; rfl
    rw [smul_apply, smul_eq_mul, ← Set.univ_pi_singleton, Measure.pi_pi, hfac,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hne0 : (k.val + 1 : ℝ≥0∞) ≠ 0 := by positivity
    have hnetop : (k.val + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
    cases hbk : b k
    · have hTk : T k = Finset.univ.erase (Fin.last k.val) := by
        ext j
        simp only [T, hbk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, decide_eq_false_iff_not, ne_eq, Fin.ext_iff, Fin.val_last]
      rw [hTk, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, recordBoolBernoulli_singleton_false,
        ENNReal.mul_div_cancel hne0 hnetop]
    · have hTk : T k = {Fin.last k.val} := by
        ext j
        simp only [T, hbk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          decide_eq_true_eq, Fin.ext_iff, Fin.val_last]
      rw [hTk, Finset.card_singleton, Nat.cast_one, recordBoolBernoulli_singleton_true,
        ENNReal.mul_inv_cancel hne0 hnetop]
  ext s _
  have hmeas (μ : Measure (Fin n → Bool)) :
      μ s = ∑ b : Fin n → Bool, if b ∈ s then μ {b} else 0 := by
    have hs : s = ⋃ b ∈ (Finset.univ.filter fun b : Fin n → Bool ↦ b ∈ s), ({b} : Set _) := by
      ext b; simp
    conv_lhs => rw [hs]
    rw [measure_biUnion_finset]
    · rw [Finset.sum_filter]
    · intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    · intro _ _
      exact MeasurableSet.of_discrete
  rw [hmeas, hmeas]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hb
  · exact hcount_b b
  · rfl

private lemma map_recordBool_and_orderStatistics_pi {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin n ↦ μ).map
        (fun x ↦ (prefixRecordBool n x, fun i : Fin n ↦ TauCeti.orderStatistic i x)) =
      (Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val).prod
        ((Measure.pi fun _ : Fin n ↦ μ).map (fun x i ↦ TauCeti.orderStatistic i x)) := by
  classical
  let ρ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  let F : (Fin n → ℝ) → (Fin n → Bool) × (Fin n → ℝ) := fun x ↦ (prefixRecordBool n x, S x)
  have hS : Measurable S := by fun_prop
  have hR : Measurable (prefixRecordBool n) := measurable_prefixRecordBool n
  have hF : Measurable F := hR.prodMk hS
  let C : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦ {x | StrictMono (x ∘ σ)}
  have hmono : MeasurableSet {x : Fin n → ℝ | StrictMono x} :=
    TauCeti.measurableSet_setOf_strictMono
  have hC (σ : Equiv.Perm (Fin n)) : MeasurableSet (C σ) :=
    hmono.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
  have hdis : Pairwise (Disjoint on C) := by
    intro σ τ hστ
    refine Set.disjoint_left.mpr fun x hxσ hxτ ↦ hστ ?_
    have heq := Tuple.unique_monotone hxσ.monotone hxτ.monotone
    have hinj : Function.Injective x := hxσ.injective.of_comp_right σ.surjective
    exact DFunLike.ext _ _ fun i ↦ hinj (congrFun heq i)
  have hcover : ∀ᵐ x ∂ρ, x ∈ ⋃ σ, C σ := by
    have hne : ∀ᵐ x ∂ρ, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
      · simpa only [Measure.infinitePi_eq_pi] using
          (TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : Fin n ↦ μ) hij).mono
            fun _ hx _ ↦ hx
    filter_upwards [hne] with x hx
    refine Set.mem_iUnion.mpr ⟨Tuple.sort x, ?_⟩
    exact (Tuple.monotone_sort x).strictMono_of_injective
      ((Function.injective_iff_pairwise_ne.mpr hx).comp (Tuple.sort x).injective)
  have hpart : ρ = Measure.sum fun σ ↦ ρ.restrict (C σ) := by
    rw [← Measure.restrict_iUnion hdis hC, Measure.restrict_eq_self_of_ae_mem hcover]
  have hchamber (σ : Equiv.Perm (Fin n)) :
      (ρ.restrict (C σ)).map F =
        (Measure.dirac (recordBoolOfPerm σ.symm)).prod (ρ.restrict {x | StrictMono x}) := by
    have hperm : MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) ρ ρ := by
      convert measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm using 1
      funext x i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hbase : (ρ.restrict (C σ)).map (fun x : Fin n → ℝ ↦ x ∘ σ) =
        ρ.restrict {x | StrictMono x} := by
      have h1 := Measure.restrict_map hperm.measurable hmono (μ := ρ)
      rw [hperm.map_eq] at h1
      exact h1.symm
    have hdirac : (Measure.dirac (recordBoolOfPerm σ.symm)).prod (ρ.restrict {x | StrictMono x}) =
        (ρ.restrict {x | StrictMono x}).map (fun z ↦ (recordBoolOfPerm σ.symm, z)) := by
      rw [Measure.dirac_prod]
    have hpair_meas : Measurable (fun z : Fin n → ℝ ↦ (recordBoolOfPerm σ.symm, z)) :=
      measurable_const.prodMk measurable_id
    rw [hdirac, ← hbase, Measure.map_map hpair_meas hperm.measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem (hC σ)] with x hx
    refine Prod.ext ?_ ?_
    · funext k
      simp only [F, prefixRecordBool, recordBoolOfPerm, Function.comp_apply]
      have hiff : (∀ m : Fin n, m < k → x m < x k) ↔
          (permEquivLeftMaxCode n σ.symm k).val = k.val := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          isStrictRecord_comp_perm_iff hx σ.symm k
      exact decide_eq_decide.mpr hiff
    · funext i
      change TauCeti.orderStatistic i x = x (σ i)
      rw [TauCeti.orderStatistic_def]
      exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hx.monotone) i
  have (k : Fin n) : IsProbabilityMeasure (recordBoolBernoulli k.val) :=
    isProbabilityMeasure_recordBoolBernoulli k.val
  have : IsFiniteMeasure ((n.factorial : ℝ≥0∞) • Measure.pi fun k : Fin n ↦
      recordBoolBernoulli k.val) :=
    Measure.smul_finite _ (by finiteness)
  have hsum_prod :
      (Measure.sum fun σ : Equiv.Perm (Fin n) ↦
          (Measure.dirac (recordBoolOfPerm σ.symm)).prod (ρ.restrict {x | StrictMono x})) =
        (Measure.sum fun σ : Equiv.Perm (Fin n) ↦ Measure.dirac (recordBoolOfPerm σ.symm)).prod
          (ρ.restrict {x | StrictMono x}) := by
    have : IsFiniteMeasure (Measure.sum fun σ : Equiv.Perm (Fin n) ↦
        Measure.dirac (recordBoolOfPerm σ.symm)) := by
      rw [sum_dirac_recordBoolOfPerm_symm n]
      infer_instance
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.sum_apply _ (hs.prod ht), Measure.sum_apply _ hs]
    simp_rw [Measure.prod_prod]
    rw [ENNReal.tsum_mul_right]
  have hsmul_prod :
      ((n.factorial : ℝ≥0∞) • Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val).prod
          (ρ.restrict {x | StrictMono x}) =
        (Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val).prod
          (n.factorial • ρ.restrict {x | StrictMono x}) := by
    have : IsFiniteMeasure (n.factorial • ρ.restrict {x | StrictMono x}) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
      exact Measure.smul_finite _ (by finiteness)
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.prod_prod]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  calc
    ρ.map F = (Measure.sum fun σ ↦ ρ.restrict (C σ)).map F := congrArg (Measure.map F) hpart
    _ = Measure.sum fun σ : Equiv.Perm (Fin n) ↦
          (Measure.dirac (recordBoolOfPerm σ.symm)).prod (ρ.restrict {x | StrictMono x}) := by
        rw [Measure.map_sum hF.aemeasurable]
        simp_rw [hchamber]
    _ = (Measure.sum fun σ : Equiv.Perm (Fin n) ↦ Measure.dirac (recordBoolOfPerm σ.symm)).prod
          (ρ.restrict {x | StrictMono x}) := hsum_prod
    _ = ((n.factorial : ℝ≥0∞) • Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val).prod
          (ρ.restrict {x | StrictMono x}) := by
        rw [sum_dirac_recordBoolOfPerm_symm n]
    _ = (Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val).prod
          (n.factorial • ρ.restrict {x | StrictMono x}) := hsmul_prod
    _ = (Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val).prod (ρ.map S) := by
        rw [TauCeti.Probability.map_orderStatistics_pi]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}

/-- Prefix-level independence between the first `n` strict record indicators (as `Fin n → Bool`)
and the sorted order statistics of `(Y 0, …, Y (n - 1))` for i.i.d. atomless real random
variables. -/
theorem indepFun_recordIndicators_orderStatistics_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] (n : ℕ) :
    IndepFun (fun ω (k : Fin n) ↦ recordBool (fun m ↦ Y m ω) k.val)
      (fun ω (i : Fin n) ↦ TauCeti.orderStatistic i (fun j : Fin n ↦ Y j ω)) P := by
  let μ : Measure ℝ := P.map (Y 0)
  have hYmeas (j : ℕ) : AEMeasurable (Y j) P := (hid j).aemeasurable_fst
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hYmeas 0)).mpr inferInstance
  have hlaw (j : Fin n) : HasLaw (Y j.val) μ P :=
    ⟨hYmeas j.val, (hid j.val).map_eq⟩
  have hindFin : iIndepFun (fun j : Fin n ↦ Y j.val) P :=
    hind.precomp Fin.val_injective
  have hpi : HasLaw (fun ω (j : Fin n) ↦ Y j.val ω) (Measure.pi fun _ : Fin n ↦ μ) P :=
    hindFin.hasLaw_pi hlaw
  have hS : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ TauCeti.orderStatistic i x) := by
    fun_prop
  have hR : Measurable (prefixRecordBool n) := measurable_prefixRecordBool n
  have hpair : HasLaw
      (fun ω ↦ (prefixRecordBool n (fun j : Fin n ↦ Y j.val ω),
        fun i : Fin n ↦ TauCeti.orderStatistic i (fun j : Fin n ↦ Y j.val ω)))
      ((Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val).prod
        ((Measure.pi fun _ : Fin n ↦ μ).map (fun x i ↦ TauCeti.orderStatistic i x))) P := by
    have hcomp := (hasLaw_map (hR.prodMk hS).aemeasurable).comp hpi
    rwa [map_recordBool_and_orderStatistics_pi] at hcomp
  have hrec_eq : (fun ω (k : Fin n) ↦ recordBool (fun m ↦ Y m ω) k.val) =
      fun ω ↦ prefixRecordBool n (fun j : Fin n ↦ Y j.val ω) := by
    funext ω k
    classical
    simp only [recordBool_def, prefixRecordBool, IsStrictRecord]
    refine decide_eq_decide.mpr ⟨fun h m hm ↦ h m.val hm, fun h m hm ↦ h ⟨m, lt_trans hm k.isLt⟩ hm⟩
  rw [hrec_eq]
  have (k : Fin n) : IsProbabilityMeasure (recordBoolBernoulli k.val) :=
    isProbabilityMeasure_recordBoolBernoulli k.val
  have hlawR : HasLaw (fun ω ↦ prefixRecordBool n (fun j : Fin n ↦ Y j.val ω))
      (Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val) P := by
    have h := (hasLaw_map measurable_fst.aemeasurable).comp hpair
    simpa [Function.comp_def, Measure.map_fst_prod] using h
  have hlawS : HasLaw (fun ω (i : Fin n) ↦ TauCeti.orderStatistic i (fun j : Fin n ↦ Y j.val ω))
      ((Measure.pi fun _ : Fin n ↦ μ).map (fun x i ↦ TauCeti.orderStatistic i x)) P := by
    have h := (hasLaw_map measurable_snd.aemeasurable).comp hpair
    simpa [Function.comp_def, Measure.map_snd_prod] using h
  exact (indepFun_iff_map_prod_eq_prod_map_map hlawR.aemeasurable hlawS.aemeasurable).mpr <| by
    rw [hlawR.map_eq, hlawS.map_eq, ← hpair.map_eq]

/-- For every `n ≥ 1`, the first `n` strict record indicators are independent of the prefix
maximum `max_{0 ≤ i < n} Y i`. -/
theorem indepFun_recordIndicators_prefixMax_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] {n : ℕ} (hn : 1 ≤ n) :
    IndepFun (fun ω (k : Fin n) ↦ recordIndicator (fun m ↦ Y m ω) k.val)
      (fun ω ↦ (Finset.univ : Finset (Fin n)).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun i ↦ Y i.val ω)) P := by
  have hind0 := indepFun_recordIndicators_orderStatistics_of_iIndepFun_noAtoms hind hid n
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hcomp := hind0.comp (φ := fun (b : Fin n → Bool) (k : Fin n) ↦ (b k).toNat)
    (ψ := fun (z : Fin n → ℝ) ↦ z lastIdx) Measurable.of_discrete
    (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) lastIdx)
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  · funext k
    exact (recordIndicator_eq_toNat_recordBool (fun m ↦ Y m ω) k.val).symm
  · dsimp only [Function.comp_apply]
    have hmax : TauCeti.orderStatistic lastIdx (fun j : Fin n ↦ Y j.val ω) =
        (Finset.univ : Finset (Fin n)).sup' (Finset.univ_nonempty_iff.mpr hne)
          (fun i ↦ Y i.val ω) := by
      refine le_antisymm ?_ ?_
      · rw [TauCeti.orderStatistic_def]
        exact Finset.le_sup' (fun i : Fin n ↦ Y i.val ω) (Finset.mem_univ _)
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rw [TauCeti.orderStatistic_def]
        have hle : (Tuple.sort (fun j : Fin n ↦ Y j.val ω)).symm i ≤ lastIdx := by
          change ((Tuple.sort (fun j : Fin n ↦ Y j.val ω)).symm i).val ≤ n - 1
          omega
        simpa using Tuple.monotone_sort (fun j : Fin n ↦ Y j.val ω) hle
    exact hmax

/-- For every `n ≥ 1`, the first `n` strict record indicators are independent of the prefix
minimum `min_{0 ≤ i < n} Y i`. -/
theorem indepFun_recordIndicators_prefixMin_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] {n : ℕ} (hn : 1 ≤ n) :
    IndepFun (fun ω (k : Fin n) ↦ recordIndicator (fun m ↦ Y m ω) k.val)
      (fun ω ↦ (Finset.univ : Finset (Fin n)).inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun i ↦ Y i.val ω)) P := by
  have hind0 := indepFun_recordIndicators_orderStatistics_of_iIndepFun_noAtoms hind hid n
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let firstIdx : Fin n := ⟨0, by omega⟩
  have hcomp := hind0.comp (φ := fun (b : Fin n → Bool) (k : Fin n) ↦ (b k).toNat)
    (ψ := fun (z : Fin n → ℝ) ↦ z firstIdx) Measurable.of_discrete
    (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) firstIdx)
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  · funext k
    exact (recordIndicator_eq_toNat_recordBool (fun m ↦ Y m ω) k.val).symm
  · dsimp only [Function.comp_apply]
    have hmin : TauCeti.orderStatistic firstIdx (fun j : Fin n ↦ Y j.val ω) =
        (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr hne)
          (fun i ↦ Y i.val ω) := by
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' _ _ fun i _ ↦ ?_
        rw [TauCeti.orderStatistic_def]
        have hle : firstIdx ≤ (Tuple.sort (fun j : Fin n ↦ Y j.val ω)).symm i := Nat.zero_le _
        simpa using Tuple.monotone_sort (fun j : Fin n ↦ Y j.val ω) hle
      · rw [TauCeti.orderStatistic_def]
        exact Finset.inf'_le (fun i : Fin n ↦ Y i.val ω) (Finset.mem_univ _)
    exact hmin

/-- Joint Bernoulli law of the first `n` Boolean strict record indicators for i.i.d. atomless real
random variables. -/
private theorem hasLaw_prefixRecordBool_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] (n : ℕ) :
    HasLaw (fun ω (k : Fin n) ↦ recordBool (fun m ↦ Y m ω) k.val)
      (Measure.pi fun k : Fin n ↦ recordBoolBernoulli k.val) P := by
  let μ : Measure ℝ := P.map (Y 0)
  have hYmeas (j : ℕ) : AEMeasurable (Y j) P := (hid j).aemeasurable_fst
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hYmeas 0)).mpr inferInstance
  have (k : Fin n) : IsProbabilityMeasure (recordBoolBernoulli k.val) :=
    isProbabilityMeasure_recordBoolBernoulli k.val
  have hpi : HasLaw (fun ω (j : Fin n) ↦ Y j.val ω) (Measure.pi fun _ : Fin n ↦ μ) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun j ↦ ⟨hYmeas j.val, (hid j.val).map_eq⟩
  have hS : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ TauCeti.orderStatistic i x) := by
    fun_prop
  have hR : Measurable (prefixRecordBool n) := measurable_prefixRecordBool n
  have hpair := (hasLaw_map (hR.prodMk hS).aemeasurable).comp hpi
  rw [map_recordBool_and_orderStatistics_pi] at hpair
  have hfst := (hasLaw_map measurable_fst.aemeasurable).comp hpair
  have hrec_eq : (fun ω (k : Fin n) ↦ recordBool (fun m ↦ Y m ω) k.val) =
      fun ω ↦ prefixRecordBool n (fun j : Fin n ↦ Y j.val ω) := by
    funext ω k
    classical
    simp only [recordBool_def, prefixRecordBool, IsStrictRecord]
    refine decide_eq_decide.mpr ⟨fun h m hm ↦ h m.val hm, fun h m hm ↦ h ⟨m, lt_trans hm k.isLt⟩ hm⟩
  rw [hrec_eq]
  simpa [Function.comp_def, Measure.map_fst_prod] using hfst

/-- **Rényi's marginal record probability:** for i.i.d. atomless real random variables, index `j`
is a strict record with probability `(j + 1)⁻¹`. -/
theorem probReal_isStrictRecord_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] (j : ℕ) :
    P.real {ω | IsStrictRecord (fun m ↦ Y m ω) j} = ((j : ℝ) + 1)⁻¹ := by
  have hlaw := hasLaw_prefixRecordBool_of_iIndepFun_noAtoms hind hid (j + 1)
  have (k : Fin (j + 1)) : IsProbabilityMeasure (recordBoolBernoulli k.val) :=
    isProbabilityMeasure_recordBoolBernoulli k.val
  have hmarg : HasLaw (fun ω ↦ recordBool (fun m ↦ Y m ω) j) (recordBoolBernoulli j) P := by
    have hev := (hasLaw_map (measurable_pi_apply (Fin.last j)).aemeasurable).comp hlaw
    have hmp := (measurePreserving_eval (fun k : Fin (j + 1) ↦ recordBoolBernoulli k.val)
      (Fin.last j)).map_eq
    simpa only [Function.comp_def, Fin.val_last, hmp] using hev
  have hset : {ω | IsStrictRecord (fun m ↦ Y m ω) j} =
      (fun ω ↦ recordBool (fun m ↦ Y m ω) j) ⁻¹' {true} := by
    ext ω; simp
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hmarg.aemeasurable
    (measurableSet_singleton true), hmarg.map_eq, recordBoolBernoulli_singleton_true,
    ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top j) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]

/-- **Rényi's record independence theorem (Boolean form):** for i.i.d. atomless real random
variables, the Boolean strict record indicators `j ↦ recordBool (Y · ω) j` are mutually
independent. -/
theorem iIndepFun_recordBool_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] :
    iIndepFun (fun j ω ↦ recordBool (fun m ↦ Y m ω) j) P := by
  refine iIndepFun_iff_finset.mpr fun s ↦ ?_
  let n : ℕ := s.sup id + 1
  have (k : Fin n) : IsProbabilityMeasure (recordBoolBernoulli k.val) :=
    isProbabilityMeasure_recordBoolBernoulli k.val
  have hlaw := hasLaw_prefixRecordBool_of_iIndepFun_noAtoms hind hid n
  have hmarg (k : Fin n) : HasLaw (fun ω ↦ recordBool (fun m ↦ Y m ω) k.val)
      (recordBoolBernoulli k.val) P := by
    have hev := (hasLaw_map (measurable_pi_apply k).aemeasurable).comp hlaw
    have hmp := (measurePreserving_eval (fun j : Fin n ↦ recordBoolBernoulli j.val) k).map_eq
    simpa only [Function.comp_def, hmp] using hev
  have hindFin : iIndepFun (fun (k : Fin n) ω ↦ recordBool (fun m ↦ Y m ω) k.val) P :=
    (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hlaw
  let emb : s → Fin n := fun i ↦ ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg Fin.val hab)
  exact hindFin.precomp (g := emb) hemb

/-- **Rényi's record independence theorem (`ℕ`-indicator form):** for i.i.d. atomless real random
variables, the strict record indicators `j ↦ recordIndicator (Y · ω) j` are mutually independent. -/
theorem iIndepFun_recordIndicator_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] :
    iIndepFun (fun j ω ↦ recordIndicator (fun m ↦ Y m ω) j) P := by
  have hindB := iIndepFun_recordBool_of_iIndepFun_noAtoms hind hid
  have hcomp := hindB.comp (fun _ (b : Bool) ↦ b.toNat) (fun _ ↦ Measurable.of_discrete)
  refine hcomp.congr fun j ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  exact (recordIndicator_eq_toNat_recordBool (fun m ↦ Y m ω) j).symm

/-- **Probability generating function of the record count `R_n = ∑ j < n, I_j`:** for every
`s : ℝ` and `n : ℕ`,
`E[s ^ R_n] = ∏ j ∈ Finset.range n, (1 + (s - 1) / (j + 1))`. -/
theorem integral_pow_recordCount_of_iIndepFun_noAtoms
    [IsProbabilityMeasure P] (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    [NullSingletonClass (P.map (Y 0))] (n : ℕ) (s : ℝ) :
    ∫ ω, s ^ (∑ j ∈ Finset.range n, recordIndicator (fun m ↦ Y m ω) j) ∂P =
      ∏ j ∈ Finset.range n, (1 + (s - 1) / ((j : ℝ) + 1)) := by
  have hlaw := hasLaw_prefixRecordBool_of_iIndepFun_noAtoms hind hid n
  have (k : Fin n) : IsProbabilityMeasure (recordBoolBernoulli k.val) :=
    isProbabilityMeasure_recordBoolBernoulli k.val
  have heq :
      (fun ω ↦ s ^ (∑ j ∈ Finset.range n, recordIndicator (fun m ↦ Y m ω) j)) =
      fun ω ↦ ∏ k : Fin n, s ^ (recordBool (fun m ↦ Y m ω) k.val).toNat := by
    funext ω
    simp only [← Fin.sum_univ_eq_sum_range, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ recordIndicator_eq_toNat_recordBool _ k.val
  rw [heq, ← integral_map hlaw.aemeasurable
    (f := fun b : Fin n → Bool ↦ ∏ k : Fin n, s ^ (b k).toNat) AEStronglyMeasurable.of_discrete,
    hlaw.map_eq]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin n) (b : Bool) ↦ s ^ b.toNat)]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [integral_fintype (Integrable.of_finite)]
  simp only [Fintype.sum_bool, Bool.toNat_true, pow_one, Bool.toNat_false, pow_zero,
    smul_eq_mul, measureReal_def, recordBoolBernoulli_singleton_true,
    recordBoolBernoulli_singleton_false, ENNReal.toReal_inv, ENNReal.toReal_div,
    ENNReal.toReal_add (ENNReal.natCast_ne_top k.val) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]
  have hkpos : (k.val : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hkpos]
  ring

/-- **Negative atomic witness:** for a constant real sequence `Y j ω = 0`, index `1` is never a
strict record, so its record probability is `0 ≠ (1 + 1 : ℝ)⁻¹`. This shows that the atomless
hypothesis `NullSingletonClass (P.map (Y 0))` in Rényi's theorem cannot be dropped. -/
theorem probReal_isStrictRecord_const_one_ne_half :
    P.real {ω : Ω | IsStrictRecord (fun _ ↦ (0 : ℝ)) 1 ∧ ω = ω} = 0 ∧
      P.real {ω : Ω | IsStrictRecord (fun _ ↦ (0 : ℝ)) 1 ∧ ω = ω} ≠ ((1 : ℝ) + 1)⁻¹ := by
  have hempty : {ω : Ω | IsStrictRecord (fun _ ↦ (0 : ℝ)) 1 ∧ ω = ω} = ∅ := by
    ext _
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    exact lt_irrefl (0 : ℝ) (h 0 Nat.zero_lt_one)
  rw [hempty, measureReal_empty]
  exact ⟨rfl, by norm_num⟩

end RenyiIndependence

end ProbabilityTheory
