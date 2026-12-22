module

public import PaperLib.Probability.CoveringHittingTimes.CoverTime
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting

/-!
# Submultiplicative Survival Tails and Finite-State Hitting Moments

For a discrete-time homogeneous Markov kernel `κ : Kernel S S` on a measurable state space `S`, if
the coordinate trajectory avoids (or fails to cover) a target set `A ⊆ S` up to time `m + n`, the
Markov property at deterministic horizon `m` decouples survival over the final `n` steps from the
history up to time `m`. Bounding the post-`m` conditional survival probability uniformly over the
time-`m` state yields submultiplicativity of worst-case survival tails and geometric upper bounds on
mean hitting and covering times whenever some positive block horizon `m` achieves uniform survival
probability strictly below `1`.

First, we define the worst-case hitting survival tail `Kernel.maxHittingTail κ A n` and the
worst-case covering survival tail `Kernel.maxCoverTail κ A n` on `ℝ≥0∞`, together with their
complete lattice, horizon-zero, empty/singleton/universal-set, and monotonicity APIs.

Second, for arbitrary (not necessarily finite or `σ`-finite) initial measures `ν : Measure S`, we
prove the shift-survival inequalities bounding the `(m + n)`-step hitting and covering survival
measures under `markovChainLaw ν κ` by the `m`-step survival measure times `κ.maxHittingTail A n`
(for measurable `A`) or `κ.maxCoverTail A n` (for finite `A` with measurable singletons), and
deduce submultiplicativity `q (m + n) ≤ q m * q n` and geometric block decay `q (k * m) ≤ q m ^ k`.

Third, we establish Markov lower bounds `m * q m ≤ ⨆ x, 𝔼_x[τ]`, geometric moment upper bounds
`𝔼_x[τ] ≤ m * (1 - q m)⁻¹ < ⊤` from strict block contraction `q m < 1` at `m > 0`, uniform block
contraction and finiteness of worst-case `meanSetHittingTime` for universally accessible targets on
finite state spaces (`exists_maxHittingTail_lt_one_of_finite`,
`iSup_meanSetHittingTime_lt_top_of_finite`), uniform finiteness of pairwise `meanHittingTime` and
`commuteTime` for finite irreducible chains (`iSup_meanHittingTime_lt_top_of_isIrreducible`), and
sharp `[Nontrivial S]` witnesses for both contracting and non-contracting kernels.

## Main declarations

* `ProbabilityTheory.Kernel.maxHittingTail`, `ProbabilityTheory.Kernel.maxCoverTail`: worst-case
  hitting and covering survival probabilities at horizon `n : ℕ` across all starting states `x : S`.
* `ProbabilityTheory.Kernel.markovChainLaw_hittingAfter_ge_add_le`,
  `ProbabilityTheory.Kernel.maxHittingTail_add_le`,
  `ProbabilityTheory.Kernel.maxHittingTail_mul_le`: submultiplicativity and geometric block decay of
  hitting survival tails for arbitrary initial measures `ν : Measure S`.
* `ProbabilityTheory.Kernel.markovChainLaw_coverAfter_ge_add_le`,
  `ProbabilityTheory.Kernel.maxCoverTail_add_le`,
  `ProbabilityTheory.Kernel.maxCoverTail_mul_le`: submultiplicativity and geometric block decay of
  covering survival tails over finite target sets with measurable singletons.
* `ProbabilityTheory.Kernel.mul_maxHittingTail_le_iSup_meanSetHittingTime`,
  `ProbabilityTheory.Kernel.mul_maxCoverTail_le_iSup_lintegral_coverAfter`: Markov lower bounds on
  worst-case expected hitting and covering times.
* `ProbabilityTheory.Kernel.meanSetHittingTime_le_of_maxHittingTail_lt_one`,
  `ProbabilityTheory.Kernel.iSup_meanSetHittingTime_le_of_maxHittingTail_lt_one`,
  `ProbabilityTheory.Kernel.iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one`,
  `ProbabilityTheory.Kernel.lintegral_coverAfter_le_of_maxCoverTail_lt_one`,
  `ProbabilityTheory.Kernel.iSup_lintegral_coverAfter_le_of_maxCoverTail_lt_one`,
  `ProbabilityTheory.Kernel.iSup_lintegral_coverAfter_lt_top_of_maxCoverTail_lt_one`: geometric
  expectation upper bounds from single-block survival contraction.
* `ProbabilityTheory.Kernel.exists_maxHittingTail_lt_one_of_finite`,
  `ProbabilityTheory.Kernel.iSup_meanSetHittingTime_lt_top_of_finite`,
  `ProbabilityTheory.Kernel.iSup_meanHittingTime_lt_top_of_isIrreducible`,
  `ProbabilityTheory.Kernel.iSup_commuteTime_lt_top_of_isIrreducible`: finite-state uniform block
  contraction and finiteness of worst-case hitting and commute expectations.
* `ProbabilityTheory.Kernel.exists_maxHittingTail_one_and_two_eq_zero`,
  `ProbabilityTheory.Kernel.exists_forall_maxHittingTail_eq_one`,
  `ProbabilityTheory.Kernel.exists_pair_maxCoverTail_three_eq_zero`: `[Nontrivial S]` witnesses
  exhibiting both strict multi-step contraction and persistent non-contraction.

## References

* Mark Gluzman, *Processing Network Controls via Deep Reinforcement Learning*, arXiv:2205.02119
  (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

/-! ### Worst-case hitting and covering survival tails -/

section SurvivalTailDefs

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The **worst-case hitting survival tail** of a Markov kernel `κ` for a target set `A : Set S` at
horizon `n : ℕ`, defined as the supremum over all starting states `x : S` of the probability under
`markovChainLaw (Measure.dirac x) κ` that the coordinate process has not yet entered `A` before time
`n` (`(n : WithTop ℕ) ≤ Function.hittingAfter ω A 0`), taking value `0` when `S` is empty. -/
noncomputable def maxHittingTail (A : Set S) (n : ℕ) : ℝ≥0∞ :=
  ⨆ x : S, markovChainLaw (Measure.dirac x) κ
    {ω | (n : WithTop ℕ) ≤ Function.hittingAfter ω A 0}

/-- The **worst-case covering survival tail** of a Markov kernel `κ` for a target set `A : Set S` at
horizon `n : ℕ`, defined as the supremum over all starting states `x : S` of the probability under
`markovChainLaw (Measure.dirac x) κ` that the coordinate process has not yet covered `A` before time
`n` (`(n : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω`), taking value `0` when `S` is empty. -/
noncomputable def maxCoverTail (A : Set S) (n : ℕ) : ℝ≥0∞ :=
  ⨆ x : S, markovChainLaw (Measure.dirac x) κ
    {ω | (n : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω}

/-- Definitional expansion of `Kernel.maxHittingTail`. -/
theorem maxHittingTail_def (A : Set S) (n : ℕ) :
    κ.maxHittingTail A n =
      ⨆ x : S, markovChainLaw (Measure.dirac x) κ
        {ω | (n : WithTop ℕ) ≤ Function.hittingAfter ω A 0} := by
  rfl

/-- Definitional expansion of `Kernel.maxCoverTail`. -/
theorem maxCoverTail_def (A : Set S) (n : ℕ) :
    κ.maxCoverTail A n =
      ⨆ x : S, markovChainLaw (Measure.dirac x) κ
        {ω | (n : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω} := by
  rfl

/-- For every starting state `x : S`, the `n`-step hitting survival probability from `x` is bounded
above by `κ.maxHittingTail A n`. -/
theorem le_maxHittingTail (A : Set S) (n : ℕ) (x : S) :
    markovChainLaw (Measure.dirac x) κ
        {ω | (n : WithTop ℕ) ≤ Function.hittingAfter ω A 0} ≤
      κ.maxHittingTail A n := by
  rw [maxHittingTail_def]
  exact le_iSup
    (fun y ↦ markovChainLaw (Measure.dirac y) κ
      {ω | (n : WithTop ℕ) ≤ Function.hittingAfter ω A 0}) x

/-- For every starting state `x : S`, the `n`-step covering survival probability from `x` is bounded
above by `κ.maxCoverTail A n`. -/
theorem le_maxCoverTail (A : Set S) (n : ℕ) (x : S) :
    markovChainLaw (Measure.dirac x) κ
        {ω | (n : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω} ≤
      κ.maxCoverTail A n := by
  rw [maxCoverTail_def]
  exact le_iSup
    (fun y ↦ markovChainLaw (Measure.dirac y) κ
      {ω | (n : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω}) x

/-- The worst-case hitting survival tail never exceeds `1`. -/
theorem maxHittingTail_le_one (A : Set S) (n : ℕ) : κ.maxHittingTail A n ≤ 1 := by
  rw [maxHittingTail_def]
  exact iSup_le fun _ ↦ prob_le_one

/-- The worst-case covering survival tail never exceeds `1`. -/
theorem maxCoverTail_le_one (A : Set S) (n : ℕ) : κ.maxCoverTail A n ≤ 1 := by
  rw [maxCoverTail_def]
  exact iSup_le fun _ ↦ prob_le_one

/-- On an empty state space, `κ.maxHittingTail A n` vanishes. -/
theorem maxHittingTail_of_isEmpty [IsEmpty S] (A : Set S) (n : ℕ) :
    κ.maxHittingTail A n = 0 := by
  simp [maxHittingTail_def]

/-- On an empty state space, `κ.maxCoverTail A n` vanishes. -/
theorem maxCoverTail_of_isEmpty [IsEmpty S] (A : Set S) (n : ℕ) :
    κ.maxCoverTail A n = 0 := by
  simp [maxCoverTail_def]

/-- On a nonempty state space, the hitting survival tail at horizon `0` equals `1`. -/
@[simp, grind =]
theorem maxHittingTail_zero [Nonempty S] (A : Set S) : κ.maxHittingTail A 0 = 1 := by
  rw [maxHittingTail_def]
  simp

/-- On a nonempty state space, the covering survival tail at horizon `0` equals `1`. -/
@[simp, grind =]
theorem maxCoverTail_zero [Nonempty S] (A : Set S) : κ.maxCoverTail A 0 = 1 := by
  rw [maxCoverTail_def]
  simp

/-- The worst-case hitting survival tail `n ↦ κ.maxHittingTail A n` is antitone in the horizon
`n`. -/
theorem maxHittingTail_antitone (A : Set S) : Antitone (κ.maxHittingTail A) := by
  intro m n hmn
  rw [maxHittingTail_def, maxHittingTail_def]
  exact iSup_mono fun _ ↦ measure_mono fun _ hω ↦ (WithTop.coe_le_coe.mpr hmn).trans hω

/-- The worst-case covering survival tail `n ↦ κ.maxCoverTail A n` is antitone in the horizon
`n`. -/
theorem maxCoverTail_antitone (A : Set S) : Antitone (κ.maxCoverTail A) := by
  intro m n hmn
  rw [maxCoverTail_def, maxCoverTail_def]
  exact iSup_mono fun _ ↦ measure_mono fun _ hω ↦ (WithTop.coe_le_coe.mpr hmn).trans hω

/-- Enlarging the target set `A` can only decrease `κ.maxHittingTail A n`. -/
theorem maxHittingTail_anti_set (n : ℕ) : Antitone (fun A ↦ κ.maxHittingTail A n) := by
  intro A B hAB
  dsimp only
  rw [maxHittingTail_def, maxHittingTail_def]
  exact iSup_mono fun _ ↦ measure_mono fun ω hω ↦
    hω.trans (Function.hittingAfter_set_antitone ω 0 hAB)

/-- Enlarging the target set `A` can only increase `κ.maxCoverTail A n`. -/
theorem maxCoverTail_mono_set (n : ℕ) : Monotone (fun A ↦ κ.maxCoverTail A n) := by
  intro A B hAB
  dsimp only
  rw [maxCoverTail_def, maxCoverTail_def]
  exact iSup_mono fun _ ↦ measure_mono fun ω hω ↦
    hω.trans (coverAfter_apply_mono (fun k w ↦ w k) 0 ω hAB)

/-- Covering a singleton `{y}` coincides with hitting `{y}`, so their worst-case survival tails
agree at every horizon `n`. -/
@[simp, grind =]
theorem maxCoverTail_singleton (y : S) (n : ℕ) :
    κ.maxCoverTail {y} n = κ.maxHittingTail {y} n := by
  simp only [maxCoverTail_def, maxHittingTail_def, coverAfter_singleton_apply]

/-- Because the empty set is covered immediately at time `0`, `κ.maxCoverTail ∅ n = 0` for every
strictly positive horizon `n > 0`. -/
@[simp, grind =]
theorem maxCoverTail_empty (n : ℕ) (hn : 0 < n) : κ.maxCoverTail ∅ n = 0 := by
  rw [maxCoverTail_def]
  have hempty :
      {ω : ℕ → S | (n : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) ∅ 0 ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, coverAfter_empty_apply, Nat.cast_withTop, WithTop.coe_le_coe,
      Nat.le_zero, Set.mem_empty_iff_false, iff_false]
    exact hn.ne'
  rw [hempty]
  simp

/-- Because `Set.univ` is entered immediately at time `0`, `κ.maxHittingTail Set.univ n = 0` for
every strictly positive horizon `n > 0`. -/
@[simp, grind =]
theorem maxHittingTail_univ (n : ℕ) (hn : 0 < n) : κ.maxHittingTail Set.univ n = 0 := by
  rw [maxHittingTail_def]
  have hempty :
      {ω : ℕ → S | (n : WithTop ℕ) ≤ Function.hittingAfter ω Set.univ 0} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.hittingAfter_univ, Set.mem_empty_iff_false, iff_false]
    intro hle
    have h0 : n ≤ 0 := WithTop.coe_le_coe.mp (by simpa only [Nat.cast_withTop] using hle)
    omega
  rw [hempty]
  simp

/-- On a nonempty state space, the empty set is never entered, so `κ.maxHittingTail ∅ n = 1` at
every horizon `n`. -/
@[simp, grind =]
theorem maxHittingTail_empty [Nonempty S] (n : ℕ) : κ.maxHittingTail ∅ n = 1 := by
  rw [maxHittingTail_def]
  simp

end SurvivalTailDefs

/-! ### Submultiplicativity of hitting and covering survival tails -/

section Submultiplicativity

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

private lemma measurableSet_piLE_ge_of_isStoppingTime {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) (m : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) m]
      {ω : ℕ → S | (m : WithTop ℕ) ≤ τ ω} := by
  simpa only [Nat.cast_withTop] using hτ.measurableSet_ge_of_countable m

private lemma measurableSet_ge_of_isStoppingTime {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) (m : ℕ) :
    MeasurableSet {ω : ℕ → S | (m : WithTop ℕ) ≤ τ ω} :=
  Filtration.le _ m _ (measurableSet_piLE_ge_of_isStoppingTime hτ m)

private lemma markovChainLaw_stoppingTime_ge_add_le (ν : Measure S)
    {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ)
    (hsub : ∀ (m n : ℕ) (ω : ℕ → S), ((m + n : ℕ) : WithTop ℕ) ≤ τ ω →
      (m : WithTop ℕ) ≤ τ ω ∧ (n : WithTop ℕ) ≤ τ ((shift S)^[m] ω))
    (m n : ℕ) :
    markovChainLaw ν κ {ω | ((m + n : ℕ) : WithTop ℕ) ≤ τ ω} ≤
      markovChainLaw ν κ {ω | (m : WithTop ℕ) ≤ τ ω} *
        (⨆ y : S, markovChainLaw (Measure.dirac y) κ {ω | (n : WithTop ℕ) ≤ τ ω}) := by
  set Em : Set (ℕ → S) := {ω | (m : WithTop ℕ) ≤ τ ω}
  set Bn : Set (ℕ → S) := {ω | (n : WithTop ℕ) ≤ τ ω}
  set Hmn : Set (ℕ → S) := {ω | ((m + n : ℕ) : WithTop ℕ) ≤ τ ω}
  set q : ℝ≥0∞ := ⨆ y : S, markovChainLaw (Measure.dirac y) κ Bn
  have hEm_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) m] Em :=
    measurableSet_piLE_ge_of_isStoppingTime hτ m
  have hEm : MeasurableSet Em := Filtration.le _ m _ hEm_pi
  have hBn : MeasurableSet Bn := measurableSet_ge_of_isStoppingTime hτ n
  have hHmn : MeasurableSet Hmn := measurableSet_ge_of_isStoppingTime hτ (m + n)
  obtain ⟨C, hC, hCE⟩ := (Filtration.piLE_eq_comap_prefix (α := S) m) ▸ hEm_pi
  have hdirac : ∀ x : S,
      markovChainLaw (Measure.dirac x) κ Hmn ≤
        markovChainLaw (Measure.dirac x) κ Em * q := fun x ↦ by
    set P := markovChainLaw (Measure.dirac x) κ
    calc P Hmn
        ≤ P ((shift S)^[m] ⁻¹' Bn ∩ Em) :=
          measure_mono fun ω hω ↦ ⟨(hsub m n ω hω).2, (hsub m n ω hω).1⟩
      _ = (P.restrict Em) ((shift S)^[m] ⁻¹' Bn) :=
          (Measure.restrict_apply (hBn.preimage (measurable_shift_iterate m))).symm
      _ = ((P.restrict Em).map (shift S)^[m]) Bn :=
          (Measure.map_apply (measurable_shift_iterate m) hBn).symm
      _ = (markovChainLaw ((P.restrict Em).map fun ω ↦ ω m) κ) Bn := by
          rw [← hCE, Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ m hC]
      _ = ∫⁻ y, κ.markovChainKernel y Bn ∂((P.restrict Em).map fun ω ↦ ω m) := by
          rw [Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hBn κ.markovChainKernel.measurable.aemeasurable]
      _ = ∫⁻ ω in Em, κ.markovChainKernel (ω m) Bn ∂P :=
          MeasureTheory.lintegral_map (κ.markovChainKernel.measurable_coe hBn)
            (measurable_pi_apply m)
      _ ≤ ∫⁻ _ in Em, q ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [markovChainKernel_apply]
          exact le_iSup (fun y ↦ markovChainLaw (Measure.dirac y) κ Bn) (ω m)
      _ = q * P Em := MeasureTheory.setLIntegral_const Em q
      _ = P Em * q := mul_comm q (P Em)
  calc markovChainLaw ν κ Hmn
      = ∫⁻ x, κ.markovChainKernel x Hmn ∂ν := by
        rw [Measure.markovChainLaw_eq_comp,
          Measure.bind_apply hHmn κ.markovChainKernel.measurable.aemeasurable]
    _ ≤ ∫⁻ x, κ.markovChainKernel x Em * q ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        rw [markovChainKernel_apply]
        exact hdirac x
    _ = (∫⁻ x, κ.markovChainKernel x Em ∂ν) * q :=
        lintegral_mul_const q (κ.markovChainKernel.measurable_coe hEm)
    _ = markovChainLaw ν κ Em * q := by
        rw [Measure.markovChainLaw_eq_comp,
          Measure.bind_apply hEm κ.markovChainKernel.measurable.aemeasurable]

private lemma submultiplicative_mul_le {q : ℕ → ℝ≥0∞} (hq0 : q 0 ≤ 1)
    (hadd : ∀ m n : ℕ, q (m + n) ≤ q m * q n) (k m : ℕ) :
    q (k * m) ≤ q m ^ k := by
  induction k with
  | zero =>
    simpa only [Nat.zero_mul, pow_zero] using hq0
  | succ k ih =>
    calc q ((k + 1) * m)
        = q (k * m + m) := by rw [Nat.succ_mul]
      _ ≤ q (k * m) * q m := hadd (k * m) m
      _ ≤ q m ^ k * q m := mul_le_mul_left ih (q m)
      _ = q m ^ (k + 1) := (pow_succ (q m) k).symm

/-- **Markov shift-survival inequality for `Function.hittingAfter`.** For any initial measure `ν`
(finite or not), any measurable target set `A`, and any horizons `m, n : ℕ`, the measure of
surviving `m + n` steps without hitting `A` is at most the `m`-step survival measure times
`κ.maxHittingTail A n`. -/
theorem markovChainLaw_hittingAfter_ge_add_le (ν : Measure S) {A : Set S}
    (hA : MeasurableSet A) (m n : ℕ) :
    markovChainLaw ν κ
        {ω | ((m + n : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω A 0} ≤
      markovChainLaw ν κ
        {ω | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0} *
        κ.maxHittingTail A n := by
  rw [maxHittingTail_def]
  exact κ.markovChainLaw_stoppingTime_ge_add_le ν
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA)
    (fun m' n' ω ↦ (hittingAfter_coord_ge_add_iff A m' n' ω).mp) m n

/-- **Submultiplicativity of worst-case hitting survival tails.** For a measurable target set `A`
and all `m, n : ℕ`, `κ.maxHittingTail A (m + n) ≤ κ.maxHittingTail A m * κ.maxHittingTail A n`. -/
theorem maxHittingTail_add_le {A : Set S} (hA : MeasurableSet A) (m n : ℕ) :
    κ.maxHittingTail A (m + n) ≤ κ.maxHittingTail A m * κ.maxHittingTail A n := by
  rw [maxHittingTail_def]
  refine iSup_le fun x ↦ ?_
  exact (κ.markovChainLaw_hittingAfter_ge_add_le (Measure.dirac x) hA m n).trans
    (mul_le_mul_left (κ.le_maxHittingTail A m x) (κ.maxHittingTail A n))

/-- **Geometric block decay of worst-case hitting survival tails.** For a measurable target set `A`
and all `k, m : ℕ`, `κ.maxHittingTail A (k * m) ≤ κ.maxHittingTail A m ^ k`. -/
theorem maxHittingTail_mul_le {A : Set S} (hA : MeasurableSet A) (k m : ℕ) :
    κ.maxHittingTail A (k * m) ≤ κ.maxHittingTail A m ^ k :=
  submultiplicative_mul_le (κ.maxHittingTail_le_one A 0) (κ.maxHittingTail_add_le hA) k m

/-- **Markov shift-survival inequality for `coverAfter`.** For any initial measure `ν` (finite or
not), any finite target set `A` with measurable singletons, and any horizons `m, n : ℕ`, the
measure of failing to cover `A` before time `m + n` is at most the `m`-step failure measure times
`κ.maxCoverTail A n`. -/
theorem markovChainLaw_coverAfter_ge_add_le (ν : Measure S) {A : Set S}
    (hAf : A.Finite) (hAm : ∀ y ∈ A, MeasurableSet ({y} : Set S)) (m n : ℕ) :
    markovChainLaw ν κ
        {ω | ((m + n : ℕ) : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω} ≤
      markovChainLaw ν κ
        {ω | (m : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω} *
        κ.maxCoverTail A n := by
  rw [maxCoverTail_def]
  exact κ.markovChainLaw_stoppingTime_ge_add_le ν
    (Filtration.adapted_piLE.isStoppingTime_coverAfter (n := 0) hAf hAm)
    (fun _ _ _ h ↦ coverAfter_coord_ge_of_ge_add h) m n

/-- **Submultiplicativity of worst-case covering survival tails.** For a finite target set `A` with
measurable singletons and all `m, n : ℕ`,
`κ.maxCoverTail A (m + n) ≤ κ.maxCoverTail A m * κ.maxCoverTail A n`. -/
theorem maxCoverTail_add_le {A : Set S} (hAf : A.Finite)
    (hAm : ∀ y ∈ A, MeasurableSet ({y} : Set S)) (m n : ℕ) :
    κ.maxCoverTail A (m + n) ≤ κ.maxCoverTail A m * κ.maxCoverTail A n := by
  rw [maxCoverTail_def]
  refine iSup_le fun x ↦ ?_
  exact (κ.markovChainLaw_coverAfter_ge_add_le (Measure.dirac x) hAf hAm m n).trans
    (mul_le_mul_left (κ.le_maxCoverTail A m x) (κ.maxCoverTail A n))

/-- **Geometric block decay of worst-case covering survival tails.** For a finite target set `A`
with measurable singletons and all `k, m : ℕ`,
`κ.maxCoverTail A (k * m) ≤ κ.maxCoverTail A m ^ k`. -/
theorem maxCoverTail_mul_le {A : Set S} (hAf : A.Finite)
    (hAm : ∀ y ∈ A, MeasurableSet ({y} : Set S)) (k m : ℕ) :
    κ.maxCoverTail A (k * m) ≤ κ.maxCoverTail A m ^ k :=
  submultiplicative_mul_le (κ.maxCoverTail_le_one A 0) (κ.maxCoverTail_add_le hAf hAm) k m

/-- Specialization of `markovChainLaw_coverAfter_ge_add_le` under `[MeasurableSingletonClass S]`. -/
theorem markovChainLaw_coverAfter_ge_add_le_of_finite [MeasurableSingletonClass S]
    (ν : Measure S) {A : Set S} (hAf : A.Finite) (m n : ℕ) :
    markovChainLaw ν κ
        {ω | ((m + n : ℕ) : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω} ≤
      markovChainLaw ν κ
        {ω | (m : WithTop ℕ) ≤ coverAfter (fun k ω ↦ ω k) A 0 ω} *
        κ.maxCoverTail A n :=
  κ.markovChainLaw_coverAfter_ge_add_le ν hAf (fun y _ ↦ measurableSet_singleton y) m n

/-- Specialization of `maxCoverTail_add_le` under `[MeasurableSingletonClass S]`. -/
theorem maxCoverTail_add_le_of_finite [MeasurableSingletonClass S] {A : Set S}
    (hAf : A.Finite) (m n : ℕ) :
    κ.maxCoverTail A (m + n) ≤ κ.maxCoverTail A m * κ.maxCoverTail A n :=
  κ.maxCoverTail_add_le hAf (fun y _ ↦ measurableSet_singleton y) m n

/-- Specialization of `maxCoverTail_mul_le` under `[MeasurableSingletonClass S]`. -/
theorem maxCoverTail_mul_le_of_finite [MeasurableSingletonClass S] {A : Set S}
    (hAf : A.Finite) (k m : ℕ) :
    κ.maxCoverTail A (k * m) ≤ κ.maxCoverTail A m ^ k :=
  κ.maxCoverTail_mul_le hAf (fun y _ ↦ measurableSet_singleton y) k m

end Submultiplicativity

/-! ### Markov block decay, geometric moment bounds, and finite-state hitting finiteness -/

section MomentBoundsAndFiniteState

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

private lemma mul_measure_stoppingTime_ge_le_lintegral {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) (m : ℕ) (x : S) :
    (m : ℝ≥0∞) * markovChainLaw (Measure.dirac x) κ {ω | (m : WithTop ℕ) ≤ τ ω} ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw (Measure.dirac x) κ := by
  set P := markovChainLaw (Measure.dirac x) κ
  set Em : Set (ℕ → S) := {ω | (m : WithTop ℕ) ≤ τ ω}
  have hEm : MeasurableSet Em := measurableSet_ge_of_isStoppingTime hτ m
  calc (m : ℝ≥0∞) * P Em
      = ∫⁻ ω, Em.indicator (fun _ ↦ (m : ℝ≥0∞)) ω ∂P :=
        (lintegral_indicator_const hEm (m : ℝ≥0∞)).symm
    _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := lintegral_mono fun ω ↦ by
        by_cases hω : ω ∈ Em
        · rw [Set.indicator_of_mem hω, ← ENat.toENNReal_coe m]
          exact ENat.toENNReal_mono hω
        · rw [Set.indicator_of_notMem hω]
          exact zero_le

private lemma tsum_pow_eq_inv_one_sub_and_lt_top {q : ℝ≥0∞} (hq : q < 1) :
    (∑' k : ℕ, q ^ k) = (1 - q)⁻¹ ∧ (1 - q)⁻¹ < ⊤ := by
  have hq_ne : q ≠ ⊤ := hq.ne_top
  set r : ℝ≥0 := q.toNNReal
  have hr_coe : (r : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_ne
  have hr_lt : r < 1 := ENNReal.coe_lt_coe.mp (by simpa only [hr_coe, ENNReal.coe_one] using hq)
  have hsub_ne : (1 - r : ℝ≥0) ≠ 0 := (tsub_pos_iff_lt.mpr hr_lt).ne'
  have hcoe_sub : ((1 - r : ℝ≥0) : ℝ≥0∞) = 1 - q := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, hr_coe]
  have hinv_coe : (((1 - r)⁻¹ : ℝ≥0) : ℝ≥0∞) = (1 - q)⁻¹ := by
    rw [ENNReal.coe_inv hsub_ne, hcoe_sub]
  refine ⟨?_, hinv_coe ▸ ENNReal.coe_lt_top⟩
  calc ∑' k : ℕ, q ^ k
      = ∑' k : ℕ, ((r ^ k : ℝ≥0) : ℝ≥0∞) := by simp_rw [ENNReal.coe_pow, hr_coe]
    _ = ((∑' k : ℕ, r ^ k : ℝ≥0) : ℝ≥0∞) :=
        (ENNReal.coe_tsum (NNReal.summable_geometric hr_lt)).symm
    _ = (((1 - r)⁻¹ : ℝ≥0) : ℝ≥0∞) := by rw [(NNReal.hasSum_geometric hr_lt).tsum_eq]
    _ = (1 - q)⁻¹ := hinv_coe

private lemma lintegral_stoppingTime_le_of_tail_lt_one {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ)
    {q : ℕ → ℝ≥0∞}
    (hle_q : ∀ (n : ℕ) (x : S),
      markovChainLaw (Measure.dirac x) κ {ω | (n : WithTop ℕ) ≤ τ ω} ≤ q n)
    (hmul_q : ∀ k m : ℕ, q (k * m) ≤ q m ^ k)
    {m : ℕ} (hm : 0 < m) (hq : q m < 1) (x : S) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw (Measure.dirac x) κ ≤
      (m : ℝ≥0∞) * (1 - q m)⁻¹ := by
  calc ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw (Measure.dirac x) κ
      ≤ (m : ℝ≥0∞) * ∑' k : ℕ,
          markovChainLaw (Measure.dirac x) κ {ω | ((k * m : ℕ) : WithTop ℕ) ≤ τ ω} :=
        lintegral_toENNReal_le_mul_tsum_measure_ge_mul
          (markovChainLaw (Measure.dirac x) κ) hτ.measurable' hm
    _ ≤ (m : ℝ≥0∞) * ∑' k : ℕ, q (k * m) :=
        mul_le_mul_right (tsum_le_tsum fun k ↦ hle_q (k * m) x) (m : ℝ≥0∞)
    _ ≤ (m : ℝ≥0∞) * ∑' k : ℕ, q m ^ k :=
        mul_le_mul_right (tsum_le_tsum fun k ↦ hmul_q k m) (m : ℝ≥0∞)
    _ = (m : ℝ≥0∞) * (1 - q m)⁻¹ := by rw [(tsum_pow_eq_inv_one_sub_and_lt_top hq).1]

/-- **Pointwise Markov lower bound for `meanSetHittingTime`.** For any measurable target set `A`,
horizon `m : ℕ`, and starting state `x : S`, `m` times the `m`-step hitting survival probability
from `x` is at most `κ.meanSetHittingTime A x`. -/
theorem mul_markovChainLaw_hittingAfter_ge_le_meanSetHittingTime {A : Set S}
    (hA : MeasurableSet A) (m : ℕ) (x : S) :
    (m : ℝ≥0∞) * markovChainLaw (Measure.dirac x) κ
        {ω | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0} ≤
      κ.meanSetHittingTime A x := by
  rw [meanSetHittingTime_def]
  exact κ.mul_measure_stoppingTime_ge_le_lintegral
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA) m x

/-- **Markov lower bound for worst-case `meanSetHittingTime`.** For any measurable target set `A`
and horizon `m : ℕ`, `(m : ℝ≥0∞) * κ.maxHittingTail A m ≤ ⨆ x : S, κ.meanSetHittingTime A x`. -/
theorem mul_maxHittingTail_le_iSup_meanSetHittingTime {A : Set S} (hA : MeasurableSet A)
    (m : ℕ) :
    (m : ℝ≥0∞) * κ.maxHittingTail A m ≤ ⨆ x : S, κ.meanSetHittingTime A x := by
  rw [maxHittingTail_def, ENNReal.mul_iSup]
  exact iSup_mono (κ.mul_markovChainLaw_hittingAfter_ge_le_meanSetHittingTime hA m)

/-- **Markov lower bound for worst-case expected covering time.** For any finite target set `A`
with measurable singletons and horizon `m : ℕ`, `(m : ℝ≥0∞) * κ.maxCoverTail A m` is bounded above
by `⨆ x : S, ∫⁻ ω, ENat.toENNReal (coverAfter (fun k ω ↦ ω k) A 0 ω) ∂ℙ_x`. -/
theorem mul_maxCoverTail_le_iSup_lintegral_coverAfter {A : Set S} (hAf : A.Finite)
    (hAm : ∀ y ∈ A, MeasurableSet ({y} : Set S)) (m : ℕ) :
    (m : ℝ≥0∞) * κ.maxCoverTail A m ≤
      ⨆ x : S, ∫⁻ ω, ENat.toENNReal (coverAfter (fun k ω ↦ ω k) A 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ := by
  rw [maxCoverTail_def, ENNReal.mul_iSup]
  exact iSup_mono
    (κ.mul_measure_stoppingTime_ge_le_lintegral
      (Filtration.adapted_piLE.isStoppingTime_coverAfter (n := 0) hAf hAm) m)

/-- **Geometric expectation bound for `meanSetHittingTime` from single-block contraction.** If `A`
is measurable and `κ.maxHittingTail A m < 1` at some positive block horizon `m > 0`, then
`κ.meanSetHittingTime A x ≤ (m : ℝ≥0∞) * (1 - κ.maxHittingTail A m)⁻¹` for every `x : S`. -/
theorem meanSetHittingTime_le_of_maxHittingTail_lt_one {A : Set S} (hA : MeasurableSet A)
    {m : ℕ} (hm : 0 < m) (hq : κ.maxHittingTail A m < 1) (x : S) :
    κ.meanSetHittingTime A x ≤ (m : ℝ≥0∞) * (1 - κ.maxHittingTail A m)⁻¹ := by
  rw [meanSetHittingTime_def]
  exact κ.lintegral_stoppingTime_le_of_tail_lt_one
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA)
    (κ.le_maxHittingTail A) (κ.maxHittingTail_mul_le hA) hm hq x

/-- **Uniform supremum bound for `meanSetHittingTime` from single-block contraction.** If `A` is
measurable and `κ.maxHittingTail A m < 1` at `m > 0`, then
`(⨆ x : S, κ.meanSetHittingTime A x) ≤ (m : ℝ≥0∞) * (1 - κ.maxHittingTail A m)⁻¹`. -/
theorem iSup_meanSetHittingTime_le_of_maxHittingTail_lt_one {A : Set S} (hA : MeasurableSet A)
    {m : ℕ} (hm : 0 < m) (hq : κ.maxHittingTail A m < 1) :
    (⨆ x : S, κ.meanSetHittingTime A x) ≤ (m : ℝ≥0∞) * (1 - κ.maxHittingTail A m)⁻¹ :=
  iSup_le (κ.meanSetHittingTime_le_of_maxHittingTail_lt_one hA hm hq)

/-- **Uniform finiteness of `meanSetHittingTime` from single-block contraction.** If `A` is
measurable and `κ.maxHittingTail A m < 1` at `m > 0`, then
`(⨆ x : S, κ.meanSetHittingTime A x) < ⊤`. -/
theorem iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one {A : Set S}
    (hA : MeasurableSet A) {m : ℕ} (hm : 0 < m) (hq : κ.maxHittingTail A m < 1) :
    (⨆ x : S, κ.meanSetHittingTime A x) < ⊤ :=
  (κ.iSup_meanSetHittingTime_le_of_maxHittingTail_lt_one hA hm hq).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (tsum_pow_eq_inv_one_sub_and_lt_top hq).2)

/-- **Geometric expectation bound for `coverAfter` from single-block contraction.** If `A` is finite
with measurable singletons and `κ.maxCoverTail A m < 1` at `m > 0`, then the expected covering time
from every state `x : S` is at most `(m : ℝ≥0∞) * (1 - κ.maxCoverTail A m)⁻¹`. -/
theorem lintegral_coverAfter_le_of_maxCoverTail_lt_one {A : Set S} (hAf : A.Finite)
    (hAm : ∀ y ∈ A, MeasurableSet ({y} : Set S)) {m : ℕ} (hm : 0 < m)
    (hq : κ.maxCoverTail A m < 1) (x : S) :
    ∫⁻ ω, ENat.toENNReal (coverAfter (fun k ω ↦ ω k) A 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ ≤
      (m : ℝ≥0∞) * (1 - κ.maxCoverTail A m)⁻¹ :=
  κ.lintegral_stoppingTime_le_of_tail_lt_one
    (Filtration.adapted_piLE.isStoppingTime_coverAfter (n := 0) hAf hAm)
    (κ.le_maxCoverTail A) (κ.maxCoverTail_mul_le hAf hAm) hm hq x

/-- **Uniform supremum bound for expected `coverAfter` from single-block contraction.** If `A` is
finite with measurable singletons and `κ.maxCoverTail A m < 1` at `m > 0`, then
`(⨆ x : S, 𝔼_x[coverAfter A 0]) ≤ (m : ℝ≥0∞) * (1 - κ.maxCoverTail A m)⁻¹`. -/
theorem iSup_lintegral_coverAfter_le_of_maxCoverTail_lt_one {A : Set S} (hAf : A.Finite)
    (hAm : ∀ y ∈ A, MeasurableSet ({y} : Set S)) {m : ℕ} (hm : 0 < m)
    (hq : κ.maxCoverTail A m < 1) :
    (⨆ x : S, ∫⁻ ω, ENat.toENNReal (coverAfter (fun k ω ↦ ω k) A 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ) ≤
      (m : ℝ≥0∞) * (1 - κ.maxCoverTail A m)⁻¹ :=
  iSup_le (κ.lintegral_coverAfter_le_of_maxCoverTail_lt_one hAf hAm hm hq)

/-- **Uniform finiteness of expected `coverAfter` from single-block contraction.** If `A` is finite
with measurable singletons and `κ.maxCoverTail A m < 1` at `m > 0`, then
`(⨆ x : S, 𝔼_x[coverAfter A 0]) < ⊤`. -/
theorem iSup_lintegral_coverAfter_lt_top_of_maxCoverTail_lt_one {A : Set S} (hAf : A.Finite)
    (hAm : ∀ y ∈ A, MeasurableSet ({y} : Set S)) {m : ℕ} (hm : 0 < m)
    (hq : κ.maxCoverTail A m < 1) :
    (⨆ x : S, ∫⁻ ω, ENat.toENNReal (coverAfter (fun k ω ↦ ω k) A 0 ω)
        ∂markovChainLaw (Measure.dirac x) κ) < ⊤ :=
  (κ.iSup_lintegral_coverAfter_le_of_maxCoverTail_lt_one hAf hAm hm hq).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (tsum_pow_eq_inv_one_sub_and_lt_top hq).2)

/-- **Finite-state accessibility implies uniform block contraction.** On a finite state space `S`,
if a measurable target set `A` is accessible with positive multi-step probability from every state
(`∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A`), then there exists a positive horizon `m > 0` such that
`κ.maxHittingTail A m < 1`. -/
theorem exists_maxHittingTail_lt_one_of_finite [Finite S] {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A) :
    ∃ m : ℕ, 0 < m ∧ κ.maxHittingTail A m < 1 := by
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [κ.maxHittingTail_of_isEmpty A 1]
    exact zero_lt_one
  · cases nonempty_fintype S
    choose n hn using hreach
    let m : ℕ := 1 + Finset.univ.sup n
    have hm : 0 < m := by omega
    refine ⟨m, hm, ?_⟩
    let f : S → ℝ≥0∞ := fun x ↦
      markovChainLaw (Measure.dirac x) κ
        {ω | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0}
    have hf_lt : ∀ x : S, f x < 1 := fun x ↦ by
      have hnx_le : n x ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ x)
      have hnx_lt : n x < m := by omega
      have hsub : {ω : ℕ → S | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0} ⊆
          (fun ω : ℕ → S ↦ ω (n x)) ⁻¹' Aᶜ := fun ω hω hmem ↦ by
        have hhit : Function.hittingAfter ω A 0 ≤ ((n x : ℕ) : WithTop ℕ) :=
          Function.hittingAfter_le_of_mem (Nat.zero_le (n x)) hmem
        have hle : m ≤ n x := WithTop.coe_le_coe.mp (hω.trans hhit)
        omega
      calc f x
          ≤ markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → S ↦ ω (n x)) ⁻¹' Aᶜ) :=
            measure_mono hsub
        _ = ((markovChainLaw (Measure.dirac x) κ).map fun ω ↦ ω (n x)) Aᶜ :=
            (Measure.map_apply (measurable_pi_apply (n x)) hA.compl).symm
        _ = ((κ ^ n x) x) Aᶜ := by
            rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ n x).measurable]
        _ = 1 - (κ ^ n x) x A := prob_compl_eq_one_sub hA
        _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hn x).ne'
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max f
    rw [maxHittingTail_def]
    exact (iSup_le hx₀).trans_lt (hf_lt x₀)

/-- **Uniform finiteness of `meanSetHittingTime` on finite state spaces.** On a finite state space
`S`, if a measurable target set `A` is accessible with positive multi-step probability from every
state, then `(⨆ x : S, κ.meanSetHittingTime A x) < ⊤`. -/
theorem iSup_meanSetHittingTime_lt_top_of_finite [Finite S] {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A) :
    (⨆ x : S, κ.meanSetHittingTime A x) < ⊤ := by
  obtain ⟨m, hm, hq⟩ := κ.exists_maxHittingTail_lt_one_of_finite hA hreach
  exact κ.iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one hA hm hq

/-- Pointwise finiteness (`≠ ⊤`) of `meanSetHittingTime` for accessible targets on finite state
spaces. -/
theorem meanSetHittingTime_ne_top_of_finite [Finite S] {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A) (x : S) :
    κ.meanSetHittingTime A x ≠ ⊤ :=
  ((le_iSup (κ.meanSetHittingTime A) x).trans_lt
    (κ.iSup_meanSetHittingTime_lt_top_of_finite hA hreach)).ne

/-- **Uniform finiteness of pairwise `meanHittingTime` for finite irreducible chains.** On a finite
state space `S` with measurable singletons, if `κ` is irreducible with respect to `Measure.count`,
then `(⨆ p : S × S, κ.meanHittingTime p.1 p.2) < ⊤`. -/
theorem iSup_meanHittingTime_lt_top_of_isIrreducible [Finite S] [MeasurableSingletonClass S]
    [IsIrreducible Measure.count κ] :
    (⨆ p : S × S, κ.meanHittingTime p.1 p.2) < ⊤ := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp
  · let g : S → ℝ≥0∞ := fun y ↦ ⨆ x : S, κ.meanHittingTime x y
    have hg_lt : ∀ y : S, g y < ⊤ := fun y ↦ by
      have heq : g y = ⨆ x : S, κ.meanSetHittingTime {y} x := by
        simp_rw [g, meanHittingTime_def]
      rw [heq]
      exact κ.iSup_meanSetHittingTime_lt_top_of_finite (measurableSet_singleton y)
        fun x ↦ exists_pos_pow_apply_singleton x y
    obtain ⟨y₀, hy₀⟩ := Finite.exists_max g
    refine (iSup_le fun p ↦ ?_).trans_lt (hg_lt y₀)
    exact (le_iSup (fun x ↦ κ.meanHittingTime x p.2) p.1).trans (hy₀ p.2)

/-- Pointwise finiteness (`≠ ⊤`) of `meanHittingTime` for finite irreducible chains. -/
theorem meanHittingTime_ne_top_of_isIrreducible [Finite S] [MeasurableSingletonClass S]
    [IsIrreducible Measure.count κ] (x y : S) :
    κ.meanHittingTime x y ≠ ⊤ :=
  ((le_iSup (fun p : S × S ↦ κ.meanHittingTime p.1 p.2) (x, y)).trans_lt
    κ.iSup_meanHittingTime_lt_top_of_isIrreducible).ne

/-- **Uniform finiteness of `commuteTime` for finite irreducible chains.** On a finite state space
`S` with measurable singletons, if `κ` is irreducible with respect to `Measure.count`, then
`(⨆ p : S × S, κ.commuteTime p.1 p.2) < ⊤`. -/
theorem iSup_commuteTime_lt_top_of_isIrreducible [Finite S] [MeasurableSingletonClass S]
    [IsIrreducible Measure.count κ] :
    (⨆ p : S × S, κ.commuteTime p.1 p.2) < ⊤ := by
  set M := ⨆ q : S × S, κ.meanHittingTime q.1 q.2
  have hM : M < ⊤ := κ.iSup_meanHittingTime_lt_top_of_isIrreducible
  refine (iSup_le fun p ↦ ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨hM, hM⟩)
  rw [commuteTime_def]
  exact add_le_add
    (le_iSup (fun q : S × S ↦ κ.meanHittingTime q.1 q.2) p)
    (le_iSup (fun q : S × S ↦ κ.meanHittingTime q.1 q.2) (p.2, p.1))

end MomentBoundsAndFiniteState

/-! ### Non-vacuity and sharpness witnesses on `[Nontrivial S]` -/

section Witnesses

/-- **Multi-step contraction witness (`q(1) = 1` and `q(2) = 0`).** On any nontrivial measurable
state space `S` with measurable singletons, there exist a Markov kernel `κ` and a state `b : S` such
that `κ.maxHittingTail {b} 1 = 1` while `κ.maxHittingTail {b} 2 = 0` and
`κ.maxCoverTail {b} 2 = 0`. -/
theorem exists_maxHittingTail_one_and_two_eq_zero (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (b : S),
      κ.maxHittingTail {b} 1 = 1 ∧ κ.maxHittingTail {b} 2 = 0 ∧
        κ.maxCoverTail {b} 2 = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let κ : Kernel S S := Kernel.const S (Measure.dirac b)
  have h1 : κ.maxHittingTail {b} 1 = 1 := by
    refine le_antisymm (κ.maxHittingTail_le_one {b} 1) ?_
    refine le_trans ?_ (κ.le_maxHittingTail {b} 1 a)
    have hsub : (fun ω : ℕ → S ↦ ω 0) ⁻¹' ({b} : Set S)ᶜ ⊆
        {ω : ℕ → S | ((1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {b} 0} := by
      intro ω hω0
      change ((1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {b} 0
      by_contra! hlt
      rw [Nat.cast_withTop, Function.hittingAfter_lt_iff] at hlt
      obtain ⟨j, ⟨_, hj1⟩, hjb⟩ := hlt
      have hj0 : j = 0 := by omega
      subst hj0
      exact hω0 hjb
    calc (1 : ℝ≥0∞)
        = (Measure.dirac a) ({b} : Set S)ᶜ := by
          rw [Measure.dirac_apply' a (measurableSet_singleton b).compl]
          simp [hab]
      _ = ((markovChainLaw (Measure.dirac a) κ).map fun ω ↦ ω 0) ({b} : Set S)ᶜ := by
          rw [markovChainLaw_map_eval_zero]
      _ = markovChainLaw (Measure.dirac a) κ ((fun ω : ℕ → S ↦ ω 0) ⁻¹' ({b} : Set S)ᶜ) :=
          Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b).compl
      _ ≤ markovChainLaw (Measure.dirac a) κ
            {ω | ((1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {b} 0} :=
          measure_mono hsub
  have h2 : κ.maxHittingTail {b} 2 = 0 := by
    refine le_antisymm ?_ zero_le
    rw [maxHittingTail_def]
    refine iSup_le fun x ↦ ?_
    have hsub : {ω : ℕ → S | ((2 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {b} 0} ⊆
        (fun ω : ℕ → S ↦ ω 1) ⁻¹' ({b} : Set S)ᶜ := fun ω hω hmem ↦ by
      have hhit : Function.hittingAfter ω {b} 0 ≤ ((1 : ℕ) : WithTop ℕ) :=
        Function.hittingAfter_le_of_mem (Nat.zero_le 1) hmem
      have hle : (2 : ℕ) ≤ 1 := WithTop.coe_le_coe.mp (hω.trans hhit)
      omega
    calc markovChainLaw (Measure.dirac x) κ
          {ω | ((2 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω {b} 0}
        ≤ markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → S ↦ ω 1) ⁻¹' ({b} : Set S)ᶜ) :=
          measure_mono hsub
      _ = ((markovChainLaw (Measure.dirac x) κ).map fun ω ↦ ω 1) ({b} : Set S)ᶜ :=
          (Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton b).compl).symm
      _ = 0 := by
          rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable,
            Kernel.const_apply, Measure.dirac_apply' b (measurableSet_singleton b).compl]
          simp
  refine ⟨κ, inferInstance, b, h1, h2, ?_⟩
  rw [maxCoverTail_singleton, h2]

/-- **Persistent non-contraction witness (`∀ m, q(m) = 1`).** On any nontrivial measurable state
space `S` with measurable singletons, the identity kernel `Kernel.id` satisfies
`κ.maxHittingTail {b} m = 1` and `κ.maxCoverTail {b} m = 1` at every horizon `m : ℕ`. -/
theorem exists_forall_maxHittingTail_eq_one (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (b : S),
      ∀ m : ℕ, κ.maxHittingTail {b} m = 1 ∧ κ.maxCoverTail {b} m = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let κ : Kernel S S := Kernel.id
  have hmap : ∀ k : ℕ,
      (markovChainLaw (Measure.dirac a) κ).map (fun ω ↦ ω k) = Measure.dirac a := by
    intro k
    induction k with
    | zero => exact markovChainLaw_map_eval_zero (Measure.dirac a) κ
    | succ k ih =>
      rw [markovChainLaw_map_eval_succ, ih, Measure.dirac_bind κ.measurable, Kernel.id_apply]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ, ∀ k : ℕ, ω k ≠ b := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    simp only [not_not]
    change markovChainLaw (Measure.dirac a) κ ((fun ω : ℕ → S ↦ ω k) ⁻¹' {b}) = 0
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton b), hmap k,
      Measure.dirac_apply' a (measurableSet_singleton b)]
    simp [hab]
  refine ⟨κ, inferInstance, b, fun m ↦ ?_⟩
  have hm : κ.maxHittingTail {b} m = 1 := by
    refine le_antisymm (κ.maxHittingTail_le_one {b} m) ?_
    refine le_trans ?_ (κ.le_maxHittingTail {b} m a)
    have hae_top : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ,
        (m : WithTop ℕ) ≤ Function.hittingAfter ω {b} 0 := by
      filter_upwards [hae] with ω hω
      have htop : Function.hittingAfter ω {b} 0 = ⊤ :=
        Function.hittingAfter_eq_top_iff.mpr fun k _ hk ↦ hω k (Set.mem_singleton_iff.mp hk)
      rw [htop]
      exact le_top
    rw [measure_congr (ae_eq_univ.mpr hae_top), measure_univ]
  exact ⟨hm, (κ.maxCoverTail_singleton b m).trans hm⟩

/-- **Multi-element covering contraction witness.** On any nontrivial measurable state space `S`
with measurable singletons, there exist a Markov kernel `κ` and distinct states `a ≠ b` such that
`κ.maxCoverTail {a, b} 3 = 0`. -/
theorem exists_pair_maxCoverTail_three_eq_zero (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (a b : S),
      a ≠ b ∧ κ.maxCoverTail {a, b} 3 = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let f : S → S := fun z ↦ if z = a then b else a
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
  let κ : Kernel S S := Kernel.deterministic f hf
  refine ⟨κ, inferInstance, a, b, hab, le_antisymm ?_ zero_le⟩
  rw [maxCoverTail_def]
  refine iSup_le fun x ↦ ?_
  set P := markovChainLaw (Measure.dirac x) κ
  have hmap : ∀ k : ℕ, P.map (fun ω ↦ ω k) = Measure.dirac (f^[k] x) := by
    intro k
    induction k with
    | zero => exact markovChainLaw_map_eval_zero (Measure.dirac x) κ
    | succ k ih =>
      rw [markovChainLaw_map_eval_succ, ih, Measure.dirac_bind κ.measurable,
        Kernel.deterministic_apply, Function.iterate_succ_apply']
  have hae_coord : ∀ k : ℕ, ∀ᵐ ω ∂P, ω k = f^[k] x := fun k ↦
    HasLaw.ae_eq_of_dirac ⟨(measurable_pi_apply k).aemeasurable, hmap k⟩
  have hae_cov : ∀ᵐ ω ∂P, coverAfter (fun k w ↦ w k) {a, b} 0 ω ≤ ((2 : ℕ) : WithTop ℕ) := by
    filter_upwards [hae_coord 0, hae_coord 1, hae_coord 2] with ω h0 h1 h2
    have hcov : coverAfter (fun k w ↦ w k) {a, b} 0 ω ≤ (WithTop.some 2) := by
      rw [coverAfter_le_coe_iff]
      refine ⟨Nat.zero_le 2, fun y hy ↦ ?_⟩
      by_cases hxa : x = a
      · rcases hy with rfl | hyb
        · exact ⟨0, ⟨le_rfl, Nat.zero_le 2⟩, h0.trans hxa⟩
        · rw [Set.mem_singleton_iff] at hyb
          subst hyb
          exact ⟨1, ⟨Nat.zero_le 1, by omega⟩, by simp [h1, f, hxa]⟩
      · rcases hy with rfl | hyb
        · exact ⟨1, ⟨Nat.zero_le 1, by omega⟩, by simp [h1, f, hxa]⟩
        · rw [Set.mem_singleton_iff] at hyb
          subst hyb
          exact ⟨2, ⟨Nat.zero_le 2, le_rfl⟩, by simp [h2, f, hxa]⟩
    simpa only [Nat.cast_withTop] using hcov
  have hdisj : {ω : ℕ → S | ((3 : ℕ) : WithTop ℕ) ≤ coverAfter (fun k w ↦ w k) {a, b} 0 ω} ⊆
      {ω : ℕ → S | coverAfter (fun k w ↦ w k) {a, b} 0 ω ≤ ((2 : ℕ) : WithTop ℕ)}ᶜ := by
    intro ω h3 h2_le
    have hcontra : (3 : ℕ) ≤ 2 := WithTop.coe_le_coe.mp (h3.trans h2_le)
    omega
  exact (measure_mono hdisj).trans_eq (ae_iff.mp hae_cov)

end Witnesses

end ProbabilityTheory.Kernel

end
