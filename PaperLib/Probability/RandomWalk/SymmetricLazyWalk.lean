module

public import Mathlib.Probability.HasLaw

/-!
# Symmetric Lazy Random Walks, Reflection Principle, and Uniform Hitting Bounds

Finite-horizon laws and uniform barrier-avoidance bounds for the symmetric lazy nearest-neighbor
random walk on `ℤ` with activity parameter `q ∈ [0, 1]`, whose increments take values `-1`, `0`,
and `1` with probabilities `q / 2`, `1 - q`, and `q / 2`.

## Main declarations

- `ProbabilityTheory.lazyWalkStepMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_lazyWalkStepMeasure`,
  `ProbabilityTheory.map_neg_lazyWalkStepMeasure`,
  `ProbabilityTheory.lazyWalkPrefixMeasure`, `ProbabilityTheory.lazyWalkPartialSum`:
  symmetric lazy step distribution, product prefix measure on `Fin n → ℤ`, and partial sums.
- `ProbabilityTheory.reflectAfterHitOne`, `ProbabilityTheory.reflectAfterHitOne_involutive`,
  `ProbabilityTheory.measurePreserving_reflectAfterHitOne`,
  `ProbabilityTheory.measure_lazyWalk_max_lt_one_eq`,
  `ProbabilityTheory.measureReal_lazyWalk_max_lt_one_eq`,
  `ProbabilityTheory.measureReal_lazyWalk_max_lt_one_le`:
  post-hitting reflection involution and exact finite-horizon reflection identity.
- `ProbabilityTheory.centralBinom_div_two_pow_le`, `ProbabilityTheory.binomial_inv_sqrt_sum_le`,
  `ProbabilityTheory.measureReal_lazyWalk_partialSum_eq_le_sum`,
  `ProbabilityTheory.measureReal_lazyWalk_partialSum_eq_le_div_sqrt`,
  `ProbabilityTheory.measureReal_lazyWalk_max_lt_one_le_div_sqrt`,
  `ProbabilityTheory.measureReal_lazyWalk_max_lt_one_le_div_sqrt_pos`:
  central binomial bound, binomial conditioning, and uniform `O((q n)^{-1/2})` bounds.
- `ProbabilityTheory.measureReal_forall_le_sum_lt_one_le_of_lazyWalk`,
  `ProbabilityTheory.measureReal_forall_le_sum_lt_one_le_of_lazyWalk_pos`,
  `ProbabilityTheory.measureReal_forall_le_neg_one_lt_sum_le_of_lazyWalk`,
  `ProbabilityTheory.measureReal_forall_le_neg_one_lt_sum_le_of_lazyWalk_pos`:
  general i.i.d. process transfer theorems for positive and negative unit barriers.
- `ProbabilityTheory.measureReal_lazyWalk_max_lt_one_one_one`,
  `ProbabilityTheory.measureReal_lazyWalk_max_lt_one_half_one`,
  `ProbabilityTheory.measureReal_lazyWalk_max_lt_one_zero`:
  concrete non-vacuity and `q = 0` sharpness witnesses.
-/

public section

open Finset MeasureTheory

open scoped ENNReal

namespace ProbabilityTheory

/-! ### Symmetric lazy walk step distribution and finite-horizon prefix measures -/

section LazyWalkMeasures

/-- The symmetric lazy nearest-neighbor step measure on `ℤ` with activity parameter `q : ℝ`,
assigning weight `q / 2` to `-1` and `1`, and weight `1 - q` to `0` (clamped at `0` via
`ENNReal.ofReal` outside `[0, 1]`). -/
noncomputable def lazyWalkStepMeasure (q : ℝ) : Measure ℤ :=
  ENNReal.ofReal (q / 2) • Measure.dirac (-1 : ℤ) +
    ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℤ) +
    ENNReal.ofReal (q / 2) • Measure.dirac (1 : ℤ)

/-- Definitional expansion of `lazyWalkStepMeasure`. -/
theorem lazyWalkStepMeasure_def (q : ℝ) :
    lazyWalkStepMeasure q =
      ENNReal.ofReal (q / 2) • Measure.dirac (-1 : ℤ) +
        ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℤ) +
        ENNReal.ofReal (q / 2) • Measure.dirac (1 : ℤ) := by rfl

@[simp]
theorem lazyWalkStepMeasure_singleton_neg_one (q : ℝ) :
    lazyWalkStepMeasure q {-1} = ENNReal.ofReal (q / 2) := by
  simp [lazyWalkStepMeasure]

@[simp]
theorem lazyWalkStepMeasure_singleton_zero (q : ℝ) :
    lazyWalkStepMeasure q {0} = ENNReal.ofReal (1 - q) := by
  simp [lazyWalkStepMeasure]

@[simp]
theorem lazyWalkStepMeasure_singleton_one (q : ℝ) :
    lazyWalkStepMeasure q {1} = ENNReal.ofReal (q / 2) := by
  simp [lazyWalkStepMeasure]

/-- Singletons outside `{-1, 0, 1}` have zero mass under `lazyWalkStepMeasure q`. -/
theorem lazyWalkStepMeasure_singleton_of_not_mem {q : ℝ} {k : ℤ}
    (hk_neg : k ≠ -1) (hk_zero : k ≠ 0) (hk_one : k ≠ 1) :
    lazyWalkStepMeasure q {k} = 0 := by
  simp [lazyWalkStepMeasure, Set.indicator_of_notMem, hk_neg.symm, hk_zero.symm, hk_one.symm]

/-- Singleton mass of `lazyWalkStepMeasure q` is invariant under integer negation. -/
theorem lazyWalkStepMeasure_singleton_neg (q : ℝ) (k : ℤ) :
    lazyWalkStepMeasure q {-k} = lazyWalkStepMeasure q {k} := by
  by_cases h1 : k = -1
  · subst h1; simp
  · by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h2 : k = 1
      · subst h2; simp
      · rw [lazyWalkStepMeasure_singleton_of_not_mem (by omega) (by omega) (by omega),
          lazyWalkStepMeasure_singleton_of_not_mem h1 h0 h2]

/-- For every real parameter `q`, `lazyWalkStepMeasure q` is a finite measure on `ℤ`. -/
instance instIsFiniteMeasureLazyWalkStepMeasure (q : ℝ) :
    IsFiniteMeasure (lazyWalkStepMeasure q) := by
  refine ⟨?_⟩
  simp only [lazyWalkStepMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2
    ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

/-- For `0 ≤ q ≤ 1`, `lazyWalkStepMeasure q` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_lazyWalkStepMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (lazyWalkStepMeasure q) := by
  refine ⟨?_⟩
  simp only [lazyWalkStepMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show q / 2 + (1 - q) + q / 2 = 1 by ring, ENNReal.ofReal_one]

/-- The step distribution `lazyWalkStepMeasure q` is symmetric under negation on `ℤ`. -/
theorem map_neg_lazyWalkStepMeasure (q : ℝ) :
    (lazyWalkStepMeasure q).map Neg.neg = lazyWalkStepMeasure q := by
  have hmeas : Measurable (Neg.neg : ℤ → ℤ) := measurable_neg
  unfold lazyWalkStepMeasure
  rw [Measure.map_add _ _ hmeas, Measure.map_add _ _ hmeas,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_dirac' hmeas, Measure.map_dirac' hmeas,
    Measure.map_dirac' hmeas, neg_neg, neg_zero]
  ac_rfl

/-- The finite-horizon product measure on `Fin n → ℤ` of `n` independent increments distributed
according to `lazyWalkStepMeasure q`. -/
noncomputable def lazyWalkPrefixMeasure (q : ℝ) (n : ℕ) : Measure (Fin n → ℤ) :=
  Measure.pi fun _ : Fin n ↦ lazyWalkStepMeasure q

/-- Definitional expansion of `lazyWalkPrefixMeasure`. -/
theorem lazyWalkPrefixMeasure_def (q : ℝ) (n : ℕ) :
    lazyWalkPrefixMeasure q n = Measure.pi fun _ : Fin n ↦ lazyWalkStepMeasure q := by rfl

@[simp]
theorem lazyWalkPrefixMeasure_singleton (q : ℝ) {n : ℕ} (w : Fin n → ℤ) :
    lazyWalkPrefixMeasure q n {w} = ∏ i : Fin n, lazyWalkStepMeasure q {w i} := by
  simp [lazyWalkPrefixMeasure, Measure.pi_singleton]

/-- For every `q : ℝ` and `n : ℕ`, `lazyWalkPrefixMeasure q n` is a finite measure. -/
instance instIsFiniteMeasureLazyWalkPrefixMeasure (q : ℝ) (n : ℕ) :
    IsFiniteMeasure (lazyWalkPrefixMeasure q n) := by
  unfold lazyWalkPrefixMeasure; infer_instance

/-- For `0 ≤ q ≤ 1` and `n : ℕ`, `lazyWalkPrefixMeasure q n` is a probability measure. -/
theorem isProbabilityMeasure_lazyWalkPrefixMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    IsProbabilityMeasure (lazyWalkPrefixMeasure q n) := by
  have _ : IsProbabilityMeasure (lazyWalkStepMeasure q) :=
    isProbabilityMeasure_lazyWalkStepMeasure hq0 hq1
  unfold lazyWalkPrefixMeasure; infer_instance

/-- The clamped partial sum after `k` steps of a finite increment word `w : Fin n → ℤ`. -/
def lazyWalkPartialSum {n : ℕ} (w : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then w i else 0

/-- Definitional expansion of `lazyWalkPartialSum`. -/
theorem lazyWalkPartialSum_def {n : ℕ} (w : Fin n → ℤ) (k : ℕ) :
    lazyWalkPartialSum w k = ∑ i : Fin n, if i.val < k then w i else 0 := by rfl

@[simp, grind =]
theorem lazyWalkPartialSum_zero {n : ℕ} (w : Fin n → ℤ) :
    lazyWalkPartialSum w 0 = 0 := by
  simp [lazyWalkPartialSum]

/-- One-step increment recursion for `lazyWalkPartialSum` when `k < n`. -/
theorem lazyWalkPartialSum_succ_of_lt {n : ℕ} (w : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    lazyWalkPartialSum w (k + 1) = lazyWalkPartialSum w k + w ⟨k, hk⟩ := by
  unfold lazyWalkPartialSum
  have hsplit : ∀ i : Fin n,
      (if i.val < k + 1 then w i else 0) =
        (if i.val < k then w i else 0) + (if i = ⟨k, hk⟩ then w i else 0) := by
    intro i
    by_cases hi : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl k hi
      simp [hi, Nat.lt_succ_of_lt hi, hne]
    · by_cases heq : i.val = k
      · obtain rfl : i = ⟨k, hk⟩ := Fin.ext heq; simp
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ heq (congrArg Fin.val h)
        simp [hi, show ¬ i.val < k + 1 by omega, hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

/-- Beyond the horizon `n`, `lazyWalkPartialSum w k` equals the full sum `∑ i : Fin n, w i`. -/
theorem lazyWalkPartialSum_of_ge {n : ℕ} (w : Fin n → ℤ) {k : ℕ} (hk : n ≤ k) :
    lazyWalkPartialSum w k = ∑ i : Fin n, w i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left (lt_of_lt_of_le i.isLt hk)

@[simp]
theorem lazyWalkPartialSum_self {n : ℕ} (w : Fin n → ℤ) :
    lazyWalkPartialSum w n = ∑ i : Fin n, w i :=
  lazyWalkPartialSum_of_ge w le_rfl

@[simp]
theorem lazyWalkPartialSum_neg {n : ℕ} (w : Fin n → ℤ) (k : ℕ) :
    lazyWalkPartialSum (-w) k = -lazyWalkPartialSum w k := by
  simp only [lazyWalkPartialSum, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

end LazyWalkMeasures

/-! ### Pathwise post-hitting reflection and exact finite-horizon reflection identity -/

section ReflectionPrinciple

private def lazyWalkSupport (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)

private lemma mem_lazyWalkSupport_iff {n : ℕ} {w : Fin n → ℤ} :
    w ∈ lazyWalkSupport n ↔ ∀ i : Fin n, w i = -1 ∨ w i = 0 ∨ w i = 1 := by
  simp [lazyWalkSupport, Fintype.mem_piFinset]

private lemma lazyWalkPrefixMeasure_singleton_eq_zero_of_not_mem {q : ℝ} {n : ℕ} {w : Fin n → ℤ}
    (hw : w ∉ lazyWalkSupport n) :
    lazyWalkPrefixMeasure q n {w} = 0 := by
  rw [mem_lazyWalkSupport_iff] at hw; push Not at hw
  rcases hw with ⟨i, h1, h0, h2⟩
  rw [lazyWalkPrefixMeasure_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (lazyWalkStepMeasure_singleton_of_not_mem h1 h0 h2)

private lemma lazyWalkPrefixMeasure_apply_eq_sum {q : ℝ} {n : ℕ} (s : Set (Fin n → ℤ)) :
    lazyWalkPrefixMeasure q n s =
      ∑ w ∈ lazyWalkSupport n, s.indicator (fun w ↦ lazyWalkPrefixMeasure q n {w}) w := by
  rw [← Measure.tsum_indicator_apply_singleton _ s MeasurableSet.of_discrete,
    tsum_eq_sum (s := lazyWalkSupport n)]
  intro w hw
  by_cases hws : w ∈ s
  · rw [Set.indicator_of_mem hws, lazyWalkPrefixMeasure_singleton_eq_zero_of_not_mem hw]
  · exact Set.indicator_of_notMem hws _

private lemma lazyWalkPrefixMeasure_real_apply_eq_sum {q : ℝ} {n : ℕ} (s : Set (Fin n → ℤ)) :
    (lazyWalkPrefixMeasure q n).real s =
      ∑ w ∈ lazyWalkSupport n, s.indicator (fun w ↦ (lazyWalkPrefixMeasure q n).real {w}) w := by
  rw [Measure.real, lazyWalkPrefixMeasure_apply_eq_sum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hws : w ∈ s <;> simp [hws, Measure.real]
  · intro w _; by_cases hws : w ∈ s
    · rw [Set.indicator_of_mem hws]; exact measure_ne_top _ _
    · rw [Set.indicator_of_notMem hws]; exact ENNReal.zero_ne_top

private lemma measurePreserving_of_bijective_singleton {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] {μ : Measure α} {f : α → α}
    (hbij : Function.Bijective f) (hμ : ∀ x, μ {f x} = μ {x}) :
    MeasurePreserving f μ μ := by
  refine ⟨measurable_of_countable f, ?_⟩
  ext s _
  rw [Measure.map_apply (measurable_of_countable f) MeasurableSet.of_discrete]
  calc μ (f ⁻¹' s)
      = ∑' x, (f ⁻¹' s).indicator (fun x ↦ μ {x}) x :=
        (Measure.tsum_indicator_apply_singleton μ _ MeasurableSet.of_discrete).symm
    _ = ∑' x, s.indicator (fun y ↦ μ {y}) (f x) := tsum_congr fun x ↦ by
        by_cases hx : f x ∈ s <;> simp [Set.mem_preimage, hx, hμ]
    _ = ∑' y, s.indicator (fun y ↦ μ {y}) y := (Equiv.ofBijective f hbij).tsum_eq _
    _ = μ s := Measure.tsum_indicator_apply_singleton μ s MeasurableSet.of_discrete

/-- Post-hitting reflection on `Fin n → ℤ`: if `w` hits level `1` at some step `m + 1 ≤ n`,
negate all increments `w i` with index `i` strictly after the first such `m`; otherwise leave `w`
unchanged. -/
def reflectAfterHitOne {n : ℕ} (w : Fin n → ℤ) : Fin n → ℤ :=
  if h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1 then
    fun i ↦ if Nat.find h < i.val then -w i else w i
  else
    w

/-- Definitional expansion of `reflectAfterHitOne`. -/
theorem reflectAfterHitOne_def {n : ℕ} (w : Fin n → ℤ) :
    reflectAfterHitOne w =
      if h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1 then
        fun i ↦ if Nat.find h < i.val then -w i else w i
      else
        w := by rfl

private lemma reflectAfterHitOne_apply_of_hit {n : ℕ} {w : Fin n → ℤ}
    (h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1) (i : Fin n) :
    reflectAfterHitOne w i = if Nat.find h < i.val then -w i else w i := by
  unfold reflectAfterHitOne; rw [dite_eq_left h]

private lemma reflectAfterHitOne_of_not_hit {n : ℕ} {w : Fin n → ℤ}
    (h : ¬ ∃ m < n, lazyWalkPartialSum w (m + 1) = 1) :
    reflectAfterHitOne w = w := by
  unfold reflectAfterHitOne; exact dite_eq_right h

private lemma lazyWalkPartialSum_reflectAfterHitOne_of_le {n : ℕ} {w : Fin n → ℤ}
    (h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1) {k : ℕ} (hk : k ≤ Nat.find h + 1) :
    lazyWalkPartialSum (reflectAfterHitOne w) k = lazyWalkPartialSum w k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i.val < k
  · rw [ite_eq_left hik, ite_eq_left hik, reflectAfterHitOne_apply_of_hit h,
      ite_eq_right (show ¬ Nat.find h < i.val by omega)]
  · rw [ite_eq_right hik, ite_eq_right hik]

private lemma lazyWalkPartialSum_reflectAfterHitOne_of_ge {n : ℕ} {w : Fin n → ℤ}
    (h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1) {k : ℕ} (hk : Nat.find h + 1 ≤ k) :
    lazyWalkPartialSum (reflectAfterHitOne w) k = 2 - lazyWalkPartialSum w k := by
  set m₀ := Nat.find h
  have hm₀_eq : lazyWalkPartialSum w (m₀ + 1) = 1 := (Nat.find_spec h).2
  have hsum : lazyWalkPartialSum (reflectAfterHitOne w) k + lazyWalkPartialSum w k =
      2 * lazyWalkPartialSum w (m₀ + 1) := by
    simp only [lazyWalkPartialSum, ← Finset.sum_add_distrib, two_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reflectAfterHitOne_apply_of_hit h]
    change (if i.val < k then if m₀ < i.val then -w i else w i else 0) +
      (if i.val < k then w i else 0) =
      (if i.val < m₀ + 1 then w i else 0) + (if i.val < m₀ + 1 then w i else 0)
    by_cases hi1 : i.val < m₀ + 1
    · simp only [hi1, lt_of_lt_of_le hi1 hk, show ¬ m₀ < i.val by omega, ↓reduceIte]
    · by_cases hik : i.val < k
      · simp only [hi1, hik, show m₀ < i.val by omega, ↓reduceIte, neg_add_cancel, add_zero]
      · simp only [hi1, hik, ↓reduceIte, add_zero]
  linarith

private lemma exists_hitOne_reflectAfterHitOne_iff {n : ℕ} (w : Fin n → ℤ) :
    (∃ m < n, lazyWalkPartialSum (reflectAfterHitOne w) (m + 1) = 1) ↔
      (∃ m < n, lazyWalkPartialSum w (m + 1) = 1) := by
  constructor
  · intro hr; by_contra h; exact h (reflectAfterHitOne_of_not_hit h ▸ hr)
  · intro h; refine ⟨Nat.find h, (Nat.find_spec h).1, ?_⟩
    rw [lazyWalkPartialSum_reflectAfterHitOne_of_le h le_rfl]; exact (Nat.find_spec h).2

private lemma find_hitOne_reflectAfterHitOne {n : ℕ} {w : Fin n → ℤ}
    (h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1) :
    Nat.find ((exists_hitOne_reflectAfterHitOne_iff w).2 h) = Nat.find h := by
  have hr := (exists_hitOne_reflectAfterHitOne_iff w).2 h
  apply le_antisymm
  · exact Nat.find_le ⟨(Nat.find_spec h).1, by
      rw [lazyWalkPartialSum_reflectAfterHitOne_of_le h le_rfl]; exact (Nat.find_spec h).2⟩
  · by_contra hlt; push Not at hlt
    have hspec := Nat.find_spec hr
    rw [lazyWalkPartialSum_reflectAfterHitOne_of_le h (by omega)] at hspec
    exact Nat.find_min h hlt hspec

/-- The post-hitting reflection `reflectAfterHitOne` is an involution on `Fin n → ℤ`. -/
theorem reflectAfterHitOne_involutive {n : ℕ} :
    Function.Involutive (reflectAfterHitOne (n := n)) := by
  intro w
  by_cases h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1
  · have hr := (exists_hitOne_reflectAfterHitOne_iff w).2 h
    ext i
    rw [reflectAfterHitOne_apply_of_hit hr, find_hitOne_reflectAfterHitOne h,
      reflectAfterHitOne_apply_of_hit h]
    split_ifs <;> simp only [neg_neg]
  · rw [reflectAfterHitOne_of_not_hit h, reflectAfterHitOne_of_not_hit h]

/-- The post-hitting reflection `reflectAfterHitOne` preserves `lazyWalkPrefixMeasure q n`. -/
theorem measurePreserving_reflectAfterHitOne (q : ℝ) (n : ℕ) :
    MeasurePreserving (reflectAfterHitOne (n := n))
      (lazyWalkPrefixMeasure q n) (lazyWalkPrefixMeasure q n) := by
  refine measurePreserving_of_bijective_singleton reflectAfterHitOne_involutive.bijective fun w ↦ ?_
  rw [lazyWalkPrefixMeasure_singleton, lazyWalkPrefixMeasure_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1
  · rw [reflectAfterHitOne_apply_of_hit h]; split_ifs
    · exact lazyWalkStepMeasure_singleton_neg q (w i)
    · rfl
  · rw [reflectAfterHitOne_of_not_hit h]

private lemma measurePreserving_neg_lazyWalkPrefixMeasure (q : ℝ) (n : ℕ) :
    MeasurePreserving (Neg.neg : (Fin n → ℤ) → (Fin n → ℤ))
      (lazyWalkPrefixMeasure q n) (lazyWalkPrefixMeasure q n) :=
  measurePreserving_of_bijective_singleton neg_involutive.bijective fun w ↦ by
    rw [lazyWalkPrefixMeasure_singleton, lazyWalkPrefixMeasure_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ lazyWalkStepMeasure_singleton_neg q (w i)

private lemma exists_hitOne_iff_exists_ge_one_of_mem_support {n : ℕ} {w : Fin n → ℤ}
    (hw : w ∈ lazyWalkSupport n) :
    (∃ m < n, lazyWalkPartialSum w (m + 1) = 1) ↔
      (∃ k ≤ n, 1 ≤ lazyWalkPartialSum w k) := by
  classical
  rw [mem_lazyWalkSupport_iff] at hw
  constructor
  · rintro ⟨m, hmn, hm⟩; exact ⟨m + 1, by omega, by omega⟩
  · intro hex
    have hk₀ := Nat.find_spec hex
    have hk₀_pos : 0 < Nat.find hex := by
      by_contra h0; have hge := hk₀.2
      rw [show Nat.find hex = 0 by omega, lazyWalkPartialSum_zero] at hge; omega
    have hsub : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    refine ⟨Nat.find hex - 1, by omega, ?_⟩
    rw [hsub]
    have hprev := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hstep := lazyWalkPartialSum_succ_of_lt w (k := Nat.find hex - 1) (by omega)
    rw [hsub] at hstep
    have hwi : w ⟨Nat.find hex - 1, by omega⟩ ≤ 1 := by
      rcases hw ⟨Nat.find hex - 1, by omega⟩ with h | h | h <;> omega
    omega

private lemma reflectAfterHitOne_mem_support {n : ℕ} {w : Fin n → ℤ}
    (hw : w ∈ lazyWalkSupport n) :
    reflectAfterHitOne w ∈ lazyWalkSupport n := by
  rw [mem_lazyWalkSupport_iff] at hw ⊢
  intro i
  by_cases h : ∃ m < n, lazyWalkPartialSum w (m + 1) = 1
  · rw [reflectAfterHitOne_apply_of_hit h]; split_ifs
    · rcases hw i with h1 | h0 | h2 <;> [right; right; left] <;> omega
    · exact hw i
  · rw [reflectAfterHitOne_of_not_hit h]; exact hw i

/-- Exact `ℝ≥0∞`-valued finite-horizon reflection identity for the symmetric lazy walk on `ℤ`:
the measure of trajectories staying strictly below `1` up to time `n` equals the sum of the
measures of trajectories ending at `0` and at `1`. -/
theorem measure_lazyWalk_max_lt_one_eq (q : ℝ) (n : ℕ) :
    lazyWalkPrefixMeasure q n {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1} =
      lazyWalkPrefixMeasure q n {w | lazyWalkPartialSum w n = 0} +
        lazyWalkPrefixMeasure q n {w | lazyWalkPartialSum w n = 1} := by
  set μ := lazyWalkPrefixMeasure q n
  set A_lt : Set (Fin n → ℤ) := {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1}
  set A_hit : Set (Fin n → ℤ) := {w | ∃ k ≤ n, 1 ≤ lazyWalkPartialSum w k}
  set E_neg : Set (Fin n → ℤ) := {w | lazyWalkPartialSum w n ≤ -1}
  set E_0 : Set (Fin n → ℤ) := {w | lazyWalkPartialSum w n = 0}
  set E_1 : Set (Fin n → ℤ) := {w | lazyWalkPartialSum w n = 1}
  set E_ge2 : Set (Fin n → ℤ) := {w | 2 ≤ lazyWalkPartialSum w n}
  have hlt_hit : μ Set.univ = μ A_lt + μ A_hit := by
    have hcompl : A_ltᶜ = A_hit := by ext w; simp [A_lt, A_hit]
    rw [← hcompl, measure_add_measure_compl MeasurableSet.of_discrete]
  have hrefl_le0 : μ (A_hit ∩ {w | lazyWalkPartialSum w n ≤ 0}) = μ E_ge2 := by
    have hpre : μ (reflectAfterHitOne ⁻¹' E_ge2) = μ E_ge2 :=
      (measurePreserving_reflectAfterHitOne q n).measure_preimage
        MeasurableSet.of_discrete.nullMeasurableSet
    rw [← hpre, lazyWalkPrefixMeasure_apply_eq_sum, lazyWalkPrefixMeasure_apply_eq_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hiff : w ∈ A_hit ∩ {w | lazyWalkPartialSum w n ≤ 0} ↔
        w ∈ reflectAfterHitOne ⁻¹' E_ge2 := by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, A_hit, E_ge2]
      constructor
      · rintro ⟨hhit, hle0⟩
        have hh := (exists_hitOne_iff_exists_ge_one_of_mem_support hw).2 hhit
        rw [lazyWalkPartialSum_reflectAfterHitOne_of_ge hh (Nat.find_spec hh).1]; omega
      · intro hge2
        have hh_r := (exists_hitOne_iff_exists_ge_one_of_mem_support
          (reflectAfterHitOne_mem_support hw)).2 ⟨n, le_rfl, by omega⟩
        have hh := (exists_hitOne_reflectAfterHitOne_iff w).1 hh_r
        have hsum_r := lazyWalkPartialSum_reflectAfterHitOne_of_ge hh (Nat.find_spec hh).1
        exact ⟨(exists_hitOne_iff_exists_ge_one_of_mem_support hw).1 hh, by omega⟩
    by_cases hm : w ∈ A_hit ∩ {w | lazyWalkPartialSum w n ≤ 0}
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.1 hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.2 hm)]
  have hhit_eq : μ A_hit = μ E_ge2 + μ E_1 + μ E_ge2 := by
    have hunion : A_hit = (A_hit ∩ {w | lazyWalkPartialSum w n ≤ 0}) ∪ E_1 ∪ E_ge2 := by
      ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, A_hit, E_1, E_ge2]
      exact ⟨fun hhit ↦ if h0 : lazyWalkPartialSum w n ≤ 0 then Or.inl (Or.inl ⟨hhit, h0⟩)
        else if h1 : lazyWalkPartialSum w n = 1 then Or.inl (Or.inr h1) else Or.inr (by omega),
        fun h ↦ by rcases h with (⟨h, _⟩ | h) | h <;> first | exact h | exact ⟨n, le_rfl, by omega⟩⟩
    rw [hunion,
      measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        rcases h1 with ⟨_, h⟩ | h <;> simp only [Set.mem_ofPred_eq, E_1, E_ge2] at h h2 <;> omega)
        MeasurableSet.of_discrete,
      measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_1] at h1 h2; omega)
        MeasurableSet.of_discrete, hrefl_le0]
  have hneg_eq : μ E_neg = μ E_1 + μ E_ge2 := by
    have hset : (Neg.neg : (Fin n → ℤ) → (Fin n → ℤ)) ⁻¹' (E_1 ∪ E_ge2) = E_neg := by
      ext w; simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, lazyWalkPartialSum_neg,
        E_1, E_ge2, E_neg]; omega
    rw [← hset, (measurePreserving_neg_lazyWalkPrefixMeasure q n).measure_preimage
        MeasurableSet.of_discrete.nullMeasurableSet,
      measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq, E_1, E_ge2] at h1 h2; omega) MeasurableSet.of_discrete]
  have huniv_eq : μ Set.univ = μ E_neg + μ E_0 + μ E_1 + μ E_ge2 := by
    have hunion : E_neg ∪ E_0 ∪ E_1 ∪ E_ge2 = Set.univ := by
      ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        E_neg, E_0, E_1, E_ge2]; omega
    rw [← hunion,
      measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        rcases h1 with (h | h) | h <;>
          simp only [Set.mem_ofPred_eq, E_neg, E_0, E_1, E_ge2] at h h2 <;> omega)
        MeasurableSet.of_discrete,
      measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        rcases h1 with h | h <;>
          simp only [Set.mem_ofPred_eq, E_neg, E_0, E_1] at h h2 <;> omega)
        MeasurableSet.of_discrete,
      measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq, E_neg, E_0] at h1 h2; omega) MeasurableSet.of_discrete]
  exact (ENNReal.add_left_inj (measure_ne_top μ A_hit)).1
    (by rw [← hlt_hit, huniv_eq, hneg_eq, hhit_eq]; ac_rfl)

/-- Exact real-valued finite-horizon reflection identity for the symmetric lazy walk on `ℤ`:
`(lazyWalkPrefixMeasure q n).real {w | ∀ k ≤ n, S_k(w) < 1} = P(S_n = 0) + P(S_n = 1)`. -/
theorem measureReal_lazyWalk_max_lt_one_eq (q : ℝ) (n : ℕ) :
    (lazyWalkPrefixMeasure q n).real {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1} =
      (lazyWalkPrefixMeasure q n).real {w | lazyWalkPartialSum w n = 0} +
        (lazyWalkPrefixMeasure q n).real {w | lazyWalkPartialSum w n = 1} := by
  simp only [Measure.real, measure_lazyWalk_max_lt_one_eq,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Upper bound corollary of the exact finite-horizon reflection identity in terms of the event
`{S_n = 0 ∨ S_n = 1}`. -/
theorem measureReal_lazyWalk_max_lt_one_le (q : ℝ) (n : ℕ) :
    (lazyWalkPrefixMeasure q n).real {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1} ≤
      2 * (lazyWalkPrefixMeasure q n).real
        {w | lazyWalkPartialSum w n = 0 ∨ lazyWalkPartialSum w n = 1} := by
  have hunion : {w : Fin n → ℤ | lazyWalkPartialSum w n = 0 ∨ lazyWalkPartialSum w n = 1} =
      {w | lazyWalkPartialSum w n = 0} ∪ {w | lazyWalkPartialSum w n = 1} := rfl
  rw [measureReal_lazyWalk_max_lt_one_eq, hunion,
    measureReal_union (Set.disjoint_left.2 fun _ h0 h1 ↦ by
      simp only [Set.mem_ofPred_eq] at h0 h1; omega) MeasurableSet.of_discrete]
  linarith [measureReal_nonneg (μ := lazyWalkPrefixMeasure q n)
    (s := {w | lazyWalkPartialSum w n = 0}),
    measureReal_nonneg (μ := lazyWalkPrefixMeasure q n) (s := {w | lazyWalkPartialSum w n = 1})]

end ReflectionPrinciple

/-! ### Central binomial bound and binomial inverse-square-root moment estimate -/

section BinomialBounds

private lemma mul_centralBinom_sq_le (k : ℕ) :
    (2 * k + 1) * (Nat.centralBinom k) ^ 2 ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    have hmul : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2) ≤
        (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) :=
      calc (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2)
          = (2 * k + 3) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by ring
        _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.centralBinom k) ^ 2) := by
            rw [Nat.succ_mul_centralBinom_succ]; ring
        _ ≤ 4 * (2 * k + 3) * (2 * k + 1) * 4 ^ (2 * k) := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (k + 1) ^ 2 * 4 ^ (2 * k) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma mul_choose_half_sq_le (m : ℕ) :
    (m + 1) * (m.choose (m / 2)) ^ 2 ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · simpa [Nat.centralBinom_eq_two_mul_choose] using mul_centralBinom_sq_le k
  · rw [show (2 * k + 1) / 2 = k by omega]
    have habs : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
      have h := Nat.add_one_mul_choose_eq (2 * k) k
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [show k + 1 = (2 * k + 1) - k by omega, Nat.choose_symm (by omega)]
      rw [hsymm] at h; linarith
    have hmul : (k + 1) ^ 2 * ((2 * k + 1 + 1) * ((2 * k + 1).choose k) ^ 2) ≤
        (k + 1) ^ 2 * 4 ^ (2 * k + 1) :=
      calc (k + 1) ^ 2 * ((2 * k + 1 + 1) * ((2 * k + 1).choose k) ^ 2)
          = (2 * k + 2) * ((k + 1) * (2 * k + 1).choose k) ^ 2 := by ring
        _ = (2 * k + 2) * (2 * k + 1) * ((2 * k + 1) * (Nat.centralBinom k) ^ 2) := by
            rw [habs, Nat.centralBinom_eq_two_mul_choose]; ring
        _ ≤ (2 * k + 2) * (2 * k + 1) * 4 ^ (2 * k) :=
            Nat.mul_le_mul_left _ (mul_centralBinom_sq_le k)
        _ ≤ 4 * (k + 1) ^ 2 * 4 ^ (2 * k) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (k + 1) ^ 2 * 4 ^ (2 * k + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Elementary central binomial upper bound: for every `m : ℕ`,
`(m.choose (m / 2) : ℝ) / 2 ^ m ≤ 1 / Real.sqrt (m + 1)`. -/
theorem centralBinom_div_two_pow_le (m : ℕ) :
    (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt (m + 1) := by
  have hnat : ((m + 1 : ℕ) * (m.choose (m / 2)) ^ 2 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
    exact_mod_cast mul_choose_half_sq_le m
  have hsq : ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ (1 / Real.sqrt (m + 1)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    push_cast at hnat; linarith [hnat, h4]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Elementary inverse-square-root moment bound for the `Binomial(n, q)` distribution:
for `0 < q ≤ 1` and `n : ℕ`,
`∑ m = 0..n, C(n, m) q^m (1 - q)^(n - m) / √(m + 1) ≤ 1 / √(q (n + 1))`. -/
theorem binomial_inv_sqrt_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) / Real.sqrt (m + 1) ≤
      1 / Real.sqrt (q * (n + 1)) := by
  set p : ℕ → ℝ := fun m ↦ (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m)
  have h1q : 0 ≤ 1 - q := by linarith
  have hp_nn : ∀ m, 0 ≤ p m := fun m ↦ by dsimp [p]; positivity
  have hsum_p : ∑ m ∈ Finset.range (n + 1), p m = 1 := by
    have hbin := add_pow q (1 - q) n
    rw [show q + (1 - q) = 1 by ring, one_pow] at hbin
    rw [hbin]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp [p]; ring
  have hinv_sum : ∑ m ∈ Finset.range (n + 1), p m / (m + 1 : ℝ) ≤ 1 / (q * (n + 1)) := by
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    have hmul : ∑ m ∈ Finset.range (n + 1), p m / (m + 1 : ℝ) * (q * (n + 1 : ℝ)) =
        ∑ m ∈ Finset.range (n + 1),
          ((n + 1).choose (m + 1) : ℝ) * q ^ (m + 1) * (1 - q) ^ ((n + 1) - (m + 1)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have habs : ((n + 1 : ℕ) * n.choose m : ℝ) = ((n + 1).choose (m + 1) * (m + 1) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n m
      push_cast at habs; dsimp [p]; rw [Nat.succ_sub_succ, pow_succ]
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hm1]; linear_combination (1 - q) ^ (n - m) * habs
    rw [hmul]
    have hbin1 := add_pow q (1 - q) (n + 1)
    rw [show q + (1 - q) = 1 by ring, one_pow, Finset.sum_range_succ'] at hbin1
    have h0 : q ^ 0 * (1 - q) ^ (n + 1 - 0) * ((n + 1).choose 0 : ℝ) = (1 - q) ^ (n + 1) := by simp
    have heq : ∑ k ∈ Finset.range (n + 1),
        q ^ (k + 1) * (1 - q) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) =
        ∑ m ∈ Finset.range (n + 1),
          ((n + 1).choose (m + 1) : ℝ) * q ^ (m + 1) * (1 - q) ^ (n + 1 - (m + 1)) :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    linarith [hbin1, h0, heq, pow_nonneg h1q (n + 1)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun m ↦ Real.sqrt (p m)) (fun m ↦ Real.sqrt (p m / (m + 1 : ℝ)))
  have hlhs : ∑ m ∈ Finset.range (n + 1),
      Real.sqrt (p m) * Real.sqrt (p m / (m + 1 : ℝ)) =
      ∑ m ∈ Finset.range (n + 1), p m / Real.sqrt (m + 1) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [Real.sqrt_div (hp_nn m), ← mul_div_assoc, Real.mul_self_sqrt (hp_nn m)]
  have hrhs1 : ∑ m ∈ Finset.range (n + 1), (Real.sqrt (p m)) ^ 2 = 1 := by
    rw [← hsum_p]; exact Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hp_nn m)
  have hrhs2 : ∑ m ∈ Finset.range (n + 1), (Real.sqrt (p m / (m + 1 : ℝ))) ^ 2 =
      ∑ m ∈ Finset.range (n + 1), p m / (m + 1 : ℝ) :=
    Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (div_nonneg (hp_nn m) (by positivity))
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  have hsq : (∑ m ∈ Finset.range (n + 1), p m / Real.sqrt (m + 1)) ^ 2 ≤
      (1 / Real.sqrt (q * (n + 1))) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]; exact hcs.trans hinv_sum
  exact le_of_sq_le_sq hsq (by positivity)

end BinomialBounds

/-! ### Binomial conditioning and uniform `O((q n)^{-1/2})` barrier bounds -/

section UniformBounds

private def activeSteps {n : ℕ} (w : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ w i ≠ 0

private lemma lazyWalkPrefixMeasure_real_singleton_of_mem_support {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ} {w : Fin n → ℤ} (hw : w ∈ lazyWalkSupport n) :
    (lazyWalkPrefixMeasure q n).real {w} =
      (q / 2) ^ (activeSteps w).card * (1 - q) ^ (n - (activeSteps w).card) := by
  rw [mem_lazyWalkSupport_iff] at hw
  rw [Measure.real, lazyWalkPrefixMeasure_singleton, ENNReal.toReal_prod,
    ← Finset.prod_mul_prod_compl (activeSteps w)]
  have hact : ∏ i ∈ activeSteps w, (lazyWalkStepMeasure q {w i}).toReal =
      (q / 2) ^ (activeSteps w).card := by
    rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const]
    have hne : w i ≠ 0 := (Finset.mem_filter.1 hi).2
    rcases hw i with h1 | h0 | h2
    · rw [h1, lazyWalkStepMeasure_singleton_neg_one, ENNReal.toReal_ofReal (by linarith)]
    · exact absurd h0 hne
    · rw [h2, lazyWalkStepMeasure_singleton_one, ENNReal.toReal_ofReal (by linarith)]
  have hzero : ∏ i ∈ (activeSteps w)ᶜ, (lazyWalkStepMeasure q {w i}).toReal =
      (1 - q) ^ (n - (activeSteps w).card) := by
    rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    have h0 : w i = 0 := by simpa [activeSteps] using hi
    rw [h0, lazyWalkStepMeasure_singleton_zero, ENNReal.toReal_ofReal (by linarith)]
  rw [hact, hzero]

private lemma card_support_fiber_le_choose_half {n : ℕ} (I : Finset (Fin n)) (a : ℤ) :
    ((lazyWalkSupport n).filter fun w ↦ activeSteps w = I ∧ lazyWalkPartialSum w n = a).card ≤
      I.card.choose (I.card / 2) := by
  classical
  set F := (lazyWalkSupport n).filter fun w ↦ activeSteps w = I ∧ lazyWalkPartialSum w n = a
  by_cases hne : F.Nonempty
  · rcases hne with ⟨w₀, hw₀⟩
    set u : ℕ := (I.filter fun i ↦ w₀ i = 1).card
    have hsum_formula : ∀ w ∈ F,
        lazyWalkPartialSum w n = 2 * ((I.filter fun i ↦ w i = 1).card : ℤ) - (I.card : ℤ) := by
      intro w hw
      have hwS := mem_lazyWalkSupport_iff.1 (Finset.mem_filter.1 hw).1
      have hwI : activeSteps w = I := (Finset.mem_filter.1 hw).2.1
      rw [lazyWalkPartialSum_self, ← Finset.sum_add_sum_compl I]
      have hcompl : ∑ i ∈ Iᶜ, w i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hnot : i ∉ activeSteps w := by rw [hwI]; exact Finset.mem_compl.1 hi
        simpa [activeSteps] using hnot
      rw [hcompl, add_zero, ← Finset.sum_filter_add_sum_filter_not I (fun i ↦ w i = 1)]
      have hpos : ∑ i ∈ I.filter (fun i ↦ w i = 1), w i =
          ((I.filter fun i ↦ w i = 1).card : ℤ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.1 hi).2, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      have hneg : ∑ i ∈ I.filter (fun i ↦ ¬ w i = 1), w i =
          -((I.filter fun i ↦ ¬ w i = 1).card : ℤ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
        have hi_act : i ∈ activeSteps w := by rw [hwI]; exact (Finset.mem_filter.1 hi).1
        rcases hwS i with h1 | h0 | h2
        · exact h1
        · exact absurd h0 (Finset.mem_filter.1 hi_act).2
        · exact absurd h2 (Finset.mem_filter.1 hi).2
      have hcard := Finset.card_filter_add_card_filter_not (s := I) (p := fun i ↦ w i = 1)
      rw [hpos, hneg]; omega
    have hmaps : ∀ w ∈ F, I.filter (fun i ↦ w i = 1) ∈ I.powersetCard u := fun w hw ↦
      Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, by
        have := hsum_formula w hw; have := hsum_formula w₀ hw₀
        have := (Finset.mem_filter.1 hw).2.2; have := (Finset.mem_filter.1 hw₀).2.2; omega⟩
    have hinj : Set.InjOn (fun w : Fin n → ℤ ↦ I.filter fun i ↦ w i = 1) (F : Set (Fin n → ℤ)) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hw₁S := mem_lazyWalkSupport_iff.1 (Finset.mem_filter.1 hw₁).1
      have hw₂S := mem_lazyWalkSupport_iff.1 (Finset.mem_filter.1 hw₂).1
      have hw₁I : activeSteps w₁ = I := (Finset.mem_filter.1 hw₁).2.1
      have hw₂I : activeSteps w₂ = I := (Finset.mem_filter.1 hw₂).2.1
      ext i; by_cases hi : i ∈ I
      · have hne1 : w₁ i ≠ 0 :=
          (Finset.mem_filter.1 (show i ∈ activeSteps w₁ from hw₁I.symm ▸ hi)).2
        have hne2 : w₂ i ≠ 0 :=
          (Finset.mem_filter.1 (show i ∈ activeSteps w₂ from hw₂I.symm ▸ hi)).2
        have hiff1 : w₁ i = 1 ↔ w₂ i = 1 := by simpa [hi] using Finset.ext_iff.1 heq i
        rcases hw₁S i with h1 | h0 | h2
        · rcases hw₂S i with g1 | g0 | g2
          · rw [h1, g1]
          · exact absurd g0 hne2
          · exact absurd (hiff1.2 g2) (by omega)
        · exact absurd h0 hne1
        · rw [h2, hiff1.1 h2]
      · have h1 : w₁ i = 0 := by
          by_contra hne; exact hi (hw₁I ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        have h2 : w₂ i = 0 := by
          by_contra hne; exact hi (hw₂I ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        rw [h1, h2]
    calc F.card ≤ (I.powersetCard u).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = I.card.choose u := Finset.card_powersetCard u I
      _ ≤ I.card.choose (I.card / 2) := Nat.choose_le_middle u I.card
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

/-- Conditioning on the binomial count of active (nonzero) steps bounds every endpoint probability
`P(S_n = a)` by the binomial average of central binomial probabilities. -/
theorem measureReal_lazyWalk_partialSum_eq_le_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (a : ℤ) :
    (lazyWalkPrefixMeasure q n).real {w | lazyWalkPartialSum w n = a} ≤
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) *
          ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) := by
  classical
  rw [lazyWalkPrefixMeasure_real_apply_eq_sum]
  set s : Set (Fin n → ℤ) := {w | lazyWalkPartialSum w n = a}
  have hfib1 := (Finset.sum_fiberwise_of_maps_to (s := lazyWalkSupport n) (t := Finset.univ)
    (g := activeSteps) (f := fun w ↦ s.indicator (fun w ↦ (lazyWalkPrefixMeasure q n).real {w}) w)
    (fun _ _ ↦ Finset.mem_univ _)).symm
  have hfib2 := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := Finset.range (n + 1)) (g := Finset.card)
    (f := fun I ↦ ∑ w ∈ (lazyWalkSupport n).filter (fun w ↦ activeSteps w = I),
      s.indicator (fun w ↦ (lazyWalkPrefixMeasure q n).real {w}) w)
    (fun I _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)))).symm
  rw [hfib1, hfib2]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hpowcard :
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m)).card = n.choose m := by
    have hset : (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m) =
        (Finset.univ : Finset (Fin n)).powersetCard m := by ext I; simp [Finset.mem_powersetCard]
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ ∑ _I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m),
          ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) * q ^ m * (1 - q) ^ (n - m) := by
        refine Finset.sum_le_sum fun I hI ↦ ?_
        have hIcard : I.card = m := (Finset.mem_filter.1 hI).2
        simp only [Set.indicator_apply]
        rw [← Finset.sum_filter]
        have hfilt : ((lazyWalkSupport n).filter (fun w ↦ activeSteps w = I)).filter (· ∈ s) =
            (lazyWalkSupport n).filter
              (fun w ↦ activeSteps w = I ∧ lazyWalkPartialSum w n = a) := by
          ext w; simp [s, and_assoc]
        rw [hfilt]
        have hconst : ∀ w ∈ (lazyWalkSupport n).filter
            (fun w ↦ activeSteps w = I ∧ lazyWalkPartialSum w n = a),
            (lazyWalkPrefixMeasure q n).real {w} = (q / 2) ^ m * (1 - q) ^ (n - m) := fun w hw ↦ by
          have hwS := (Finset.mem_filter.1 hw).1
          rw [lazyWalkPrefixMeasure_real_singleton_of_mem_support hq0 hq1 hwS,
            (Finset.mem_filter.1 hw).2.1, hIcard]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (((lazyWalkSupport n).filter
            (fun w ↦ activeSteps w = I ∧ lazyWalkPartialSum w n = a)).card : ℝ) ≤
            (m.choose (m / 2) : ℝ) := by
          exact_mod_cast hIcard ▸ card_support_fiber_le_choose_half I a
        have h1q : 0 ≤ 1 - q := by linarith
        calc _ ≤ (m.choose (m / 2) : ℝ) * ((q / 2) ^ m * (1 - q) ^ (n - m)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) * q ^ m * (1 - q) ^ (n - m) := by
              rw [div_pow]; ring
    _ = (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) *
          ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul, hpowcard]; ring

/-- Uniform `O((q (n + 1))^{-1/2})` point-probability upper bound for `lazyWalkPrefixMeasure q n`:
for all `0 < q ≤ 1`, `n : ℕ`, and `a : ℤ`, `P(S_n = a) ≤ 1 / √(q (n + 1))`. -/
theorem measureReal_lazyWalk_partialSum_eq_le_div_sqrt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (n : ℕ) (a : ℤ) :
    (lazyWalkPrefixMeasure q n).real {w | lazyWalkPartialSum w n = a} ≤
      1 / Real.sqrt (q * (n + 1)) := by
  calc _ ≤ ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) *
            ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) :=
        measureReal_lazyWalk_partialSum_eq_le_sum hq0.le hq1 n a
    _ ≤ ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) / Real.sqrt (m + 1) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have h1q : 0 ≤ 1 - q := by linarith
        calc _ ≤ (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * (1 / Real.sqrt (m + 1)) :=
              mul_le_mul_of_nonneg_left (centralBinom_div_two_pow_le m) (by positivity)
          _ = (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) / Real.sqrt (m + 1) := by ring
    _ ≤ 1 / Real.sqrt (q * (n + 1)) := binomial_inv_sqrt_sum_le hq0 hq1 n

private lemma two_div_sqrt_mul_add_one_le {q : ℝ} (hq0 : 0 < q) {n : ℕ} (hn : 1 ≤ n) :
    2 / Real.sqrt (q * (n + 1)) ≤ 2 / Real.sqrt (q * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (mul_pos hq0 hn_pos))
    (Real.sqrt_le_sqrt (by nlinarith))

/-- Uniform non-asymptotic barrier-avoidance bound for the symmetric lazy random walk on `ℤ`:
for all `0 < q ≤ 1` and `n : ℕ`,
`(lazyWalkPrefixMeasure q n).real {w | ∀ k ≤ n, S_k(w) < 1} ≤ 2 / √(q (n + 1))`. -/
theorem measureReal_lazyWalk_max_lt_one_le_div_sqrt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (n : ℕ) :
    (lazyWalkPrefixMeasure q n).real {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1} ≤
      2 / Real.sqrt (q * (n + 1)) := by
  rw [measureReal_lazyWalk_max_lt_one_eq]
  calc _ ≤ 1 / Real.sqrt (q * (n + 1)) + 1 / Real.sqrt (q * (n + 1)) :=
        add_le_add (measureReal_lazyWalk_partialSum_eq_le_div_sqrt hq0 hq1 n 0)
          (measureReal_lazyWalk_partialSum_eq_le_div_sqrt hq0 hq1 n 1)
    _ = 2 / Real.sqrt (q * (n + 1)) := by ring

/-- Positive-horizon form of `measureReal_lazyWalk_max_lt_one_le_div_sqrt`: for all `0 < q ≤ 1`
and `1 ≤ n`, `(lazyWalkPrefixMeasure q n).real {w | ∀ k ≤ n, S_k(w) < 1} ≤ 2 / √(q n)`. -/
theorem measureReal_lazyWalk_max_lt_one_le_div_sqrt_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (lazyWalkPrefixMeasure q n).real {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1} ≤
      2 / Real.sqrt (q * n) :=
  (measureReal_lazyWalk_max_lt_one_le_div_sqrt hq0 hq1 n).trans
    (two_div_sqrt_mul_add_one_le hq0 hn)

end UniformBounds

/-! ### General i.i.d. process transfer theorems -/

section ProcessTransfer

private lemma lazyWalkPartialSum_fin_eq_sum_range {n : ℕ} (f : ℕ → ℤ) {k : ℕ} (hk : k ≤ n) :
    lazyWalkPartialSum (fun i : Fin n ↦ f i.val) k = ∑ i ∈ Finset.range k, f i := by
  unfold lazyWalkPartialSum
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun (i : Fin n) _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.1 hj) hk⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- General i.i.d. process transfer theorem for the positive unit barrier: if `V : ℕ → Ω → ℤ` is
an independent sequence of random variables each with law `lazyWalkStepMeasure q` (`0 < q ≤ 1`),
then for every `n : ℕ`,
`P.real {ω | ∀ k ≤ n, ∑ i ∈ range k, V i ω < 1} ≤ 2 / √(q (n + 1))`. -/
theorem measureReal_forall_le_sum_lt_one_le_of_lazyWalk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {V : ℕ → Ω → ℤ}
    (hIndep : iIndepFun V P) (hLaw : ∀ i, HasLaw (V i) (lazyWalkStepMeasure q) P) (n : ℕ) :
    P.real {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, V i ω < 1} ≤
      2 / Real.sqrt (q * (n + 1)) := by
  have hpi : HasLaw (fun ω (i : Fin n) ↦ V i.val ω) (lazyWalkPrefixMeasure q n) P :=
    (hIndep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hLaw i.val
  have hset : {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, V i ω < 1} =
      {ω | ∀ k ≤ n, lazyWalkPartialSum (fun i : Fin n ↦ V i.val ω) k < 1} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun k ↦ imp_congr_right fun hk ↦ by
      rw [lazyWalkPartialSum_fin_eq_sum_range (fun i ↦ V i ω) hk]
  rw [hset, hpi.measureReal_eq (p := fun w ↦ ∀ k ≤ n, lazyWalkPartialSum w k < 1)
    MeasurableSet.of_discrete]
  exact measureReal_lazyWalk_max_lt_one_le_div_sqrt hq0 hq1 n

/-- Positive-horizon form of `measureReal_forall_le_sum_lt_one_le_of_lazyWalk`: for `1 ≤ n`,
`P.real {ω | ∀ k ≤ n, ∑ i ∈ range k, V i ω < 1} ≤ 2 / √(q n)`. -/
theorem measureReal_forall_le_sum_lt_one_le_of_lazyWalk_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {V : ℕ → Ω → ℤ}
    (hIndep : iIndepFun V P) (hLaw : ∀ i, HasLaw (V i) (lazyWalkStepMeasure q) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, V i ω < 1} ≤
      2 / Real.sqrt (q * n) :=
  (measureReal_forall_le_sum_lt_one_le_of_lazyWalk hq0 hq1 hIndep hLaw n).trans
    (two_div_sqrt_mul_add_one_le hq0 hn)

/-- Symmetric negative-barrier transfer theorem: for i.i.d. increments `V : ℕ → Ω → ℤ` with law
`lazyWalkStepMeasure q` (`0 < q ≤ 1`) and any `n : ℕ`,
`P.real {ω | ∀ k ≤ n, -1 < ∑ i ∈ range k, V i ω} ≤ 2 / √(q (n + 1))`. -/
theorem measureReal_forall_le_neg_one_lt_sum_le_of_lazyWalk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {V : ℕ → Ω → ℤ}
    (hIndep : iIndepFun V P) (hLaw : ∀ i, HasLaw (V i) (lazyWalkStepMeasure q) P) (n : ℕ) :
    P.real {ω | ∀ k ≤ n, -1 < ∑ i ∈ Finset.range k, V i ω} ≤
      2 / Real.sqrt (q * (n + 1)) := by
  have hIndep_neg : iIndepFun (fun i ω ↦ -V i ω) P :=
    hIndep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hLaw_neg : ∀ i, HasLaw (fun ω ↦ -V i ω) (lazyWalkStepMeasure q) P := fun i ↦
    (MeasurePreserving.mk measurable_neg (map_neg_lazyWalkStepMeasure q)).fun_comp_hasLaw (hLaw i)
  have hset : {ω | ∀ k ≤ n, -1 < ∑ i ∈ Finset.range k, V i ω} =
      {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, (-V i ω) < 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    exact forall_congr' fun k ↦ imp_congr_right fun _ ↦ by omega
  rw [hset]
  exact measureReal_forall_le_sum_lt_one_le_of_lazyWalk hq0 hq1 hIndep_neg hLaw_neg n

/-- Positive-horizon symmetric negative-barrier transfer theorem: for `1 ≤ n`,
`P.real {ω | ∀ k ≤ n, -1 < ∑ i ∈ range k, V i ω} ≤ 2 / √(q n)`. -/
theorem measureReal_forall_le_neg_one_lt_sum_le_of_lazyWalk_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {V : ℕ → Ω → ℤ}
    (hIndep : iIndepFun V P) (hLaw : ∀ i, HasLaw (V i) (lazyWalkStepMeasure q) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | ∀ k ≤ n, -1 < ∑ i ∈ Finset.range k, V i ω} ≤
      2 / Real.sqrt (q * n) :=
  (measureReal_forall_le_neg_one_lt_sum_le_of_lazyWalk hq0 hq1 hIndep hLaw n).trans
    (two_div_sqrt_mul_add_one_le hq0 hn)

end ProcessTransfer

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma measureReal_lazyWalk_one_step_eq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (lazyWalkPrefixMeasure q 1).real {w | ∀ k ≤ 1, lazyWalkPartialSum w k < 1} = 1 - q / 2 := by
  rw [measureReal_lazyWalk_max_lt_one_eq]
  have h0 : {w : Fin 1 → ℤ | lazyWalkPartialSum w 1 = 0} = {fun _ ↦ 0} := by
    ext w; simp [lazyWalkPartialSum_self, funext_iff, Fin.forall_fin_one]
  have h1 : {w : Fin 1 → ℤ | lazyWalkPartialSum w 1 = 1} = {fun _ ↦ 1} := by
    ext w; simp [lazyWalkPartialSum_self, funext_iff, Fin.forall_fin_one]
  rw [h0, h1, Measure.real, Measure.real, lazyWalkPrefixMeasure_singleton,
    lazyWalkPrefixMeasure_singleton]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    lazyWalkStepMeasure_singleton_zero, lazyWalkStepMeasure_singleton_one,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - q),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ q / 2)]
  ring

/-- Non-vacuity witness at `q = 1` (simple symmetric walk) and horizon `n = 1`:
`P(∀ k ≤ 1, S_k < 1) = 1 / 2`. -/
theorem measureReal_lazyWalk_max_lt_one_one_one :
    (lazyWalkPrefixMeasure 1 1).real {w | ∀ k ≤ 1, lazyWalkPartialSum w k < 1} = 1 / 2 := by
  rw [measureReal_lazyWalk_one_step_eq 1 (by norm_num) (by norm_num)]; norm_num

/-- Non-vacuity witness at `q = 1 / 2` (half-lazy symmetric walk) and horizon `n = 1`:
`P(∀ k ≤ 1, S_k < 1) = 3 / 4`. -/
theorem measureReal_lazyWalk_max_lt_one_half_one :
    (lazyWalkPrefixMeasure (1 / 2) 1).real {w | ∀ k ≤ 1, lazyWalkPartialSum w k < 1} = 3 / 4 := by
  rw [measureReal_lazyWalk_one_step_eq (1 / 2) (by norm_num) (by norm_num)]; norm_num

/-- Sharpness witness at `q = 0` (completely lazy walk): for every horizon `n : ℕ`,
`P(∀ k ≤ n, S_k < 1) = 1`, showing that `0 < q` is necessary for any `O((q n)^{-1/2})` decay. -/
theorem measureReal_lazyWalk_max_lt_one_zero (n : ℕ) :
    (lazyWalkPrefixMeasure 0 n).real {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1} = 1 := by
  have hdirac : lazyWalkPrefixMeasure 0 n = Measure.dirac (fun _ : Fin n ↦ (0 : ℤ)) := by
    ext s _
    rw [lazyWalkPrefixMeasure_apply_eq_sum, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have h0_mem : (fun _ : Fin n ↦ (0 : ℤ)) ∈ lazyWalkSupport n :=
      mem_lazyWalkSupport_iff.2 fun _ ↦ Or.inr (Or.inl rfl)
    rw [Finset.sum_eq_single (fun _ : Fin n ↦ (0 : ℤ))]
    · by_cases hs : (fun _ : Fin n ↦ (0 : ℤ)) ∈ s <;> simp [hs, lazyWalkPrefixMeasure_singleton]
    · intro w _ hne
      have hex : ∃ i : Fin n, w i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨i, hi⟩
      have hzi : lazyWalkStepMeasure 0 {w i} = 0 := by
        by_cases h1 : w i = -1
        · simp [h1]
        · by_cases h2 : w i = 1
          · simp [h2]
          · exact lazyWalkStepMeasure_singleton_of_not_mem h1 hi h2
      have hzw : lazyWalkPrefixMeasure 0 n {w} = 0 := by
        rw [lazyWalkPrefixMeasure_singleton]; exact Finset.prod_eq_zero (Finset.mem_univ i) hzi
      by_cases hs : w ∈ s
      · rw [Set.indicator_of_mem hs, hzw]
      · exact Set.indicator_of_notMem hs _
    · exact fun h ↦ absurd h0_mem h
  rw [hdirac, Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hmem : (fun _ : Fin n ↦ (0 : ℤ)) ∈ {w | ∀ k ≤ n, lazyWalkPartialSum w k < 1} := by
    intro k _; simp [lazyWalkPartialSum]
  simp [hmem]

end Witnesses

end ProbabilityTheory
