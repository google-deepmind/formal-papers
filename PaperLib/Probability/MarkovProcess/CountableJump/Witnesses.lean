module

public import PaperLib.Probability.MarkovProcess.CountableJump.RateConvergence

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Countable-State Continuous-Time Jump Witnesses

Explicit positive, periodic-embedded, infinite-state, and non-irreducible counterexample
witnesses on `Bool` and `ℕ` for the countable-state continuous-time Markov jump process stack:

1. **Two-state telegraph flip chain on `Bool`** (`ProbabilityTheory.twoStateFlipQ`):
   conservative, uniformly bounded non-explosive, periodic embedded discrete-time jump kernel of
   period `2` (`ProbabilityTheory.period_embeddedJumpKernel_twoStateFlipQ`,
   `ProbabilityTheory.not_isAperiodic_embeddedJumpKernel_twoStateFlipQ`) while the continuous-time
   semigroup is aperiodic and irreducible, invariant uniform distribution
   (`ProbabilityTheory.twoStateFlipUniform`), total-variation convergence to equilibrium
   (`ProbabilityTheory.tendsto_tvDist_twoStateFlipQ_atTop`), and uniform-on-compact rate-matrix
   perturbation convergence (`ProbabilityTheory.tendsto_biSup_tvDist_twoStateFlipQ_rate`,
   `ProbabilityTheory.tendsto_tvDist_twoStateFlipQ_rate`).
2. **Infinite-state reset-and-step chain on `ℕ`** (`ProbabilityTheory.natResetStepQ`):
   conservative, uniformly bounded non-explosive, and irreducible embedded jump chain on `ℕ`.
3. **Reducible zero-rate counterexample on `Bool`** (`ProbabilityTheory.zeroRateBool`):
   conservative, non-explosive rate matrix leaving `Measure.dirac false` invariant while failing
   total-variation convergence from `true` (`ProbabilityTheory.not_tendsto_tvDist_zeroRateBool`).

## Main declarations

* `ProbabilityTheory.twoStateFlipQ`, `ProbabilityTheory.twoStateFlipQ_def`,
  `ProbabilityTheory.twoStateFlipQ_apply`,
  `ProbabilityTheory.isConservativeRateMatrix_twoStateFlipQ`,
  `ProbabilityTheory.isNonExplosive_twoStateFlipQ`,
  `ProbabilityTheory.isIrreducible_embeddedJumpKernel_twoStateFlipQ`,
  `ProbabilityTheory.period_embeddedJumpKernel_twoStateFlipQ`,
  `ProbabilityTheory.not_isAperiodic_embeddedJumpKernel_twoStateFlipQ`,
  `ProbabilityTheory.twoStateFlipUniform`, `ProbabilityTheory.twoStateFlipUniform_def`,
  `ProbabilityTheory.twoStateFlipUniform_apply`,
  `ProbabilityTheory.invariant_jumpTransitionKernel_twoStateFlipQ_uniform`,
  `ProbabilityTheory.tendsto_tvDist_twoStateFlipQ_atTop`,
  `ProbabilityTheory.tendsto_biSup_tvDist_twoStateFlipQ_rate`,
  `ProbabilityTheory.tendsto_tvDist_twoStateFlipQ_rate`.
* `ProbabilityTheory.natResetStepQ`, `ProbabilityTheory.natResetStepQ_def`,
  `ProbabilityTheory.natResetStepQ_apply`,
  `ProbabilityTheory.instIsConservativeRateMatrixNatResetStepQ`,
  `ProbabilityTheory.isNonExplosive_natResetStepQ`,
  `ProbabilityTheory.isIrreducible_embeddedJumpKernel_natResetStepQ`.
* `ProbabilityTheory.zeroRateBool`, `ProbabilityTheory.zeroRateBool_def`,
  `ProbabilityTheory.zeroRateBool_apply`,
  `ProbabilityTheory.instIsConservativeRateMatrixZeroRateBool`,
  `ProbabilityTheory.not_tendsto_tvDist_zeroRateBool`.

## References

* Peter W. Glynn, Zeyu Zheng, *Approximation of Markov chain expectations and the key role of
  stationary distribution convergence*, arXiv:2505.03168 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Symmetric two-state telegraph rate matrix on `Bool` with flip rate `r : ℝ`. -/
def twoStateFlipQ (r : ℝ) (x y : Bool) : ℝ := if x = y then -r else r

/-- Definitional unfolding of `ProbabilityTheory.twoStateFlipQ`. -/
theorem twoStateFlipQ_def (r : ℝ) :
    twoStateFlipQ r = fun x y ↦ if x = y then -r else r := rfl

/-- Evaluation of `ProbabilityTheory.twoStateFlipQ` on `(x, y)`. -/
@[simp, grind =]
theorem twoStateFlipQ_apply (r : ℝ) (x y : Bool) :
    twoStateFlipQ r x y = if x = y then -r else r := rfl

/-- `twoStateFlipQ r` is a conservative rate matrix whenever `0 ≤ r`. -/
theorem isConservativeRateMatrix_twoStateFlipQ {r : ℝ} (hr : 0 ≤ r) :
    IsConservativeRateMatrix (twoStateFlipQ r) where
  offDiag_nonneg x y hxy := by simp [twoStateFlipQ, hxy, hr]
  summable_row _ := summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦
    absurd (Finset.mem_univ y) hy
  tsum_row x := by cases x <;> simp [twoStateFlipQ, tsum_fintype]

/-- `twoStateFlipQ r` is uniformly bounded and therefore non-explosive for `0 ≤ r`. -/
theorem isNonExplosive_twoStateFlipQ {r : ℝ} (hr : 0 ≤ r) :
    IsNonExplosive (twoStateFlipQ r) := by
  have := isConservativeRateMatrix_twoStateFlipQ hr
  refine isNonExplosive_of_bdd ⟨r, hr, fun x ↦ ?_⟩
  simp [jumpHoldingRate_def, twoStateFlipQ]

private lemma embeddedJumpKernel_twoStateFlipQ_eq_deterministic {r : ℝ} (hr : 0 < r) :
    embeddedJumpKernel (twoStateFlipQ r) =
      Kernel.deterministic Bool.not (measurable_of_countable Bool.not) := by
  have := isConservativeRateMatrix_twoStateFlipQ hr.le
  ext1 x
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [embeddedJumpKernel_apply_singleton, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y), embeddedJumpMatrix_def,
    rawEmbeddedJumpMatrix_def]
  have hq : jumpHoldingRate (twoStateFlipQ r) x = r := by simp [jumpHoldingRate_def, twoStateFlipQ]
  rw [hq, ite_eq_right hr.ne']
  cases x <;> cases y <;> simp [twoStateFlipQ, div_self hr.ne']

/-- For `0 < r`, every state of `embeddedJumpKernel (twoStateFlipQ r)` has period `2`. -/
theorem period_embeddedJumpKernel_twoStateFlipQ {r : ℝ} (hr : 0 < r) (x : Bool) :
    (embeddedJumpKernel (twoStateFlipQ r)).period x = 2 := by
  rw [embeddedJumpKernel_twoStateFlipQ_eq_deterministic hr, Kernel.period_deterministic]
  have h2 : Function.IsPeriodicPt Bool.not 2 x := by cases x <;> decide
  have h1 : ¬ Function.IsPeriodicPt Bool.not 1 x := by cases x <;> decide
  have hdvd : Function.minimalPeriod Bool.not x ∣ 2 :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h2
  have hpos : 0 < Function.minimalPeriod Bool.not x :=
    h2.minimalPeriod_pos (by decide)
  have hne1 : Function.minimalPeriod Bool.not x ≠ 1 := fun heq ↦
    h1 (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (heq ▸ dvd_rfl))
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For `0 < r`, the embedded jump chain of `twoStateFlipQ r` is periodic (not aperiodic), whereas
its continuous-time jump semigroup is aperiodic at every `t ≥ 0`. -/
theorem not_isAperiodic_embeddedJumpKernel_twoStateFlipQ {r : ℝ} (hr : 0 < r) :
    ¬ (embeddedJumpKernel (twoStateFlipQ r)).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro h
  have h2 := period_embeddedJumpKernel_twoStateFlipQ hr false
  have h1 := h false
  omega

/-- For `0 < r`, the embedded jump chain of `twoStateFlipQ r` deterministically flips state and is
therefore irreducible on `Bool`. -/
theorem isIrreducible_embeddedJumpKernel_twoStateFlipQ {r : ℝ} (hr : 0 < r) :
    Kernel.IsIrreducible Measure.count (embeddedJumpKernel (twoStateFlipQ r)) := by
  have := isConservativeRateMatrix_twoStateFlipQ hr.le
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hstep : ∀ x : Bool, 0 < embeddedJumpKernel (twoStateFlipQ r) x {!x} := fun x ↦ by
    rw [embeddedJumpKernel_twoStateFlipQ_eq_deterministic hr, Kernel.deterministic_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact zero_lt_one
  intro x y
  rcases Bool.eq_or_eq_not x y with rfl | hxy
  · refine (Kernel.reaches_def x x).mpr ⟨2, ?_⟩
    rw [pow_two]
    change 0 < ((embeddedJumpKernel (twoStateFlipQ r) ∘ₖ
      embeddedJumpKernel (twoStateFlipQ r)) x) {x}
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton x),
      lintegral_countable' fun z ↦ embeddedJumpKernel (twoStateFlipQ r) z {x}]
    have hterm : 0 < embeddedJumpKernel (twoStateFlipQ r) (!x) {x} *
        embeddedJumpKernel (twoStateFlipQ r) x {!x} := by
      have h2 := hstep !x
      rw [Bool.not_not] at h2
      exact ENNReal.mul_pos h2.ne' (hstep x).ne'
    exact lt_of_lt_of_le hterm (le_tsum
      (fun z ↦ embeddedJumpKernel (twoStateFlipQ r) z {x} *
        embeddedJumpKernel (twoStateFlipQ r) x {z}) (!x))
  · rw [hxy]
    have hs := hstep (!y)
    rw [Bool.not_not] at hs
    exact (Kernel.reaches_def (!y) y).mpr ⟨1, by rw [pow_one]; exact hs⟩

/-- Uniform probability measure `(1 / 2 : ℝ≥0∞) • Measure.count` on `Bool` for the two-state
telegraph flip chain. -/
def twoStateFlipUniform : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

/-- Definitional unfolding of `ProbabilityTheory.twoStateFlipUniform`. -/
theorem twoStateFlipUniform_def :
    twoStateFlipUniform = (1 / 2 : ℝ≥0∞) • Measure.count := rfl

/-- Evaluation of `ProbabilityTheory.twoStateFlipUniform` on a set. -/
@[simp, grind =]
theorem twoStateFlipUniform_apply (s : Set Bool) :
    twoStateFlipUniform s = (1 / 2 : ℝ≥0∞) * Measure.count s := rfl

instance instIsProbabilityMeasureTwoStateFlipUniform :
    IsProbabilityMeasure twoStateFlipUniform := by
  refine ⟨?_⟩
  have hun : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
  have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
  rw [twoStateFlipUniform_apply, hun, measure_union hdisj (measurableSet_singleton _),
    Measure.count_singleton, Measure.count_singleton, one_div,
    show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Uniform probability measure on `Bool` is invariant under
`jumpTransitionKernel (twoStateFlipQ r) t` for all `t ≥ 0` and `0 ≤ r`. -/
theorem invariant_jumpTransitionKernel_twoStateFlipQ_uniform {r : ℝ} (hr : 0 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) :
    (jumpTransitionKernel (twoStateFlipQ r) t).Invariant twoStateFlipUniform := by
  have := isConservativeRateMatrix_twoStateFlipQ hr
  have hnot_step : ∀ k (t' : ℝ), 0 ≤ t' → ∀ x' y' : Bool,
      jumpStepProbENNReal (twoStateFlipQ r) k t' (!x') (!y') =
        jumpStepProbENNReal (twoStateFlipQ r) k t' x' y' := by
    intro k
    induction k with
    | zero =>
      intro t' ht' x' y'
      rw [jumpStepProbENNReal_zero (twoStateFlipQ r) ht' x' y',
        jumpStepProbENNReal_zero (twoStateFlipQ r) ht' (!x') (!y')]
      have hq : jumpHoldingRate (twoStateFlipQ r) (!x') =
          jumpHoldingRate (twoStateFlipQ r) x' := by
        simp [jumpHoldingRate_def, twoStateFlipQ]
      rw [hq]
      cases x' <;> cases y' <;> simp
    | succ k ih =>
      intro t' ht' x' y'
      rw [jumpStepProbENNReal_succ_eq_backward (twoStateFlipQ r) k ht' x' y',
        jumpStepProbENNReal_succ_eq_backward (twoStateFlipQ r) k ht' (!x') (!y')]
      have hq : jumpHoldingRate (twoStateFlipQ r) (!x') =
          jumpHoldingRate (twoStateFlipQ r) x' := by
        simp [jumpHoldingRate_def, twoStateFlipQ]
      rw [hq]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      congr 1
      let e : {z : Bool // z ≠ x'} ≃ {z : Bool // z ≠ !x'} :=
        { toFun := fun z ↦ ⟨!z.val, fun h ↦ z.property
            (by cases hz : z.val <;> cases hx' : x' <;> simp_all)⟩
          invFun := fun z ↦ ⟨!z.val, fun h ↦ z.property
              (by cases hz : z.val <;> cases hx' : x' <;> simp_all)⟩
          left_inv := fun z ↦ Subtype.ext (Bool.not_not z.val)
          right_inv := fun z ↦ Subtype.ext (Bool.not_not z.val) }
      rw [← e.tsum_eq]
      refine tsum_congr fun z ↦ ?_
      have hq_eq : twoStateFlipQ r (!x') (e z).val = twoStateFlipQ r x' z.val := by
        simp [e, twoStateFlipQ, Bool.not_inj]
      rw [hq_eq, show (e z).val = !z.val from rfl, ih (t' - s) (sub_nonneg.mpr hs.2) z.val y']
  have hsymm : ∀ x y : Bool,
      jumpTransitionKernel (twoStateFlipQ r) t (!x) {!y} =
        jumpTransitionKernel (twoStateFlipQ r) t x {y} := by
    intro x y
    rcases eq_or_lt_of_le ht with rfl | _
    · rw [jumpTransitionKernel_zero, Kernel.id_apply, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      cases x <;> cases y <;> simp
    · rw [jumpTransitionKernel_singleton_eq_tsum_jumpStepProb (twoStateFlipQ r)
          (isNonExplosive_twoStateFlipQ hr) ht (!x) (!y),
        jumpTransitionKernel_singleton_eq_tsum_jumpStepProb (twoStateFlipQ r)
          (isNonExplosive_twoStateFlipQ hr) ht x y]
      exact tsum_congr fun k ↦ hnot_step k t ht x y
  rw [Kernel.Invariant]
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y)
      (jumpTransitionKernel (twoStateFlipQ r) t).measurable.aemeasurable,
    lintegral_countable' fun x ↦ jumpTransitionKernel (twoStateFlipQ r) t x {y},
    tsum_fintype, Fintype.sum_bool]
  have h1 : jumpTransitionKernel (twoStateFlipQ r) t false {y} =
      jumpTransitionKernel (twoStateFlipQ r) t true {!y} := by
    simpa using hsymm true (!y)
  have htot : jumpTransitionKernel (twoStateFlipQ r) t true {y} +
      jumpTransitionKernel (twoStateFlipQ r) t true {!y} = 1 := by
    have hprob : jumpTransitionKernel (twoStateFlipQ r) t true Set.univ = 1 := measure_univ
    have hun : ({y, !y} : Set Bool) = Set.univ := by ext b; cases y <;> cases b <;> simp
    have hdisj : Disjoint ({y} : Set Bool) {!y} := by
      rw [Set.disjoint_singleton]; cases y <;> simp
    rw [← hprob, ← hun, show ({y, !y} : Set Bool) = {y} ∪ {!y} from rfl,
      measure_union hdisj (measurableSet_singleton _)]
  simp only [twoStateFlipUniform_apply, Measure.count_singleton, mul_one]
  rw [h1, ← add_mul, htot, one_mul]

/-- Positive continuous-time ergodicity witness on `Bool`: the symmetric flip-flop jump chain
(`r = 1`, whose embedded chain is periodic of period `2`) converges in total variation to the
uniform law as `t → ∞`. -/
theorem tendsto_tvDist_twoStateFlipQ_atTop (x : Bool) :
    Tendsto (fun t : ℝ ↦ tvDist (jumpTransitionKernel (twoStateFlipQ 1) t x) twoStateFlipUniform)
      atTop (𝓝 0) := by
  have := isConservativeRateMatrix_twoStateFlipQ zero_le_one
  have := isIrreducible_embeddedJumpKernel_twoStateFlipQ zero_lt_one
  exact tendsto_tvDist_jumpTransitionKernel_atTop_of_invariant (twoStateFlipQ 1)
    (isNonExplosive_twoStateFlipQ zero_le_one)
    (fun _ ht ↦ invariant_jumpTransitionKernel_twoStateFlipQ_uniform zero_le_one ht) x

/-- Uniform-on-compact-time rate-convergence witness on `Bool`: perturbing the flip rate
`1 + 1 / (n + 1) → 1` converges uniformly on `[0, T]` in total variation for every `T ≥ 0`. -/
theorem tendsto_biSup_tvDist_twoStateFlipQ_rate {T : ℝ} (hT : 0 ≤ T) (x : Bool) :
    Tendsto (fun n : ℕ ↦
        ⨆ t ∈ Set.Icc (0 : ℝ) T,
          tvDist (jumpTransitionKernel (twoStateFlipQ (1 + 1 / ((n : ℝ) + 1))) t x)
            (jumpTransitionKernel (twoStateFlipQ 1) t x))
      atTop (𝓝 0) := by
  have : ∀ n : ℕ, IsConservativeRateMatrix (twoStateFlipQ (1 + 1 / ((n : ℝ) + 1))) :=
    fun _ ↦ isConservativeRateMatrix_twoStateFlipQ (by positivity)
  have : IsConservativeRateMatrix (twoStateFlipQ 1) :=
    isConservativeRateMatrix_twoStateFlipQ zero_le_one
  refine tendsto_biSup_tvDist_jumpTransitionKernel_of_tendsto_rate
    (Qseq := fun n : ℕ ↦ twoStateFlipQ (1 + 1 / ((n : ℝ) + 1))) (Q := twoStateFlipQ 1)
    (isNonExplosive_twoStateFlipQ zero_le_one) (fun a b ↦ ?_) hT x
  have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hab : a = b
  · simpa [twoStateFlipQ, hab] using h1.neg
  · simpa [twoStateFlipQ, hab] using h1

/-- Fixed-time rate-convergence witness on `Bool` for `1 + 1 / (n + 1) → 1`. -/
theorem tendsto_tvDist_twoStateFlipQ_rate {t : ℝ} (ht : 0 ≤ t) (x : Bool) :
    Tendsto (fun n : ℕ ↦
        tvDist (jumpTransitionKernel (twoStateFlipQ (1 + 1 / ((n : ℝ) + 1))) t x)
          (jumpTransitionKernel (twoStateFlipQ 1) t x))
      atTop (𝓝 0) := by
  have : ∀ n : ℕ, IsConservativeRateMatrix (twoStateFlipQ (1 + 1 / ((n : ℝ) + 1))) :=
    fun _ ↦ isConservativeRateMatrix_twoStateFlipQ (by positivity)
  have : IsConservativeRateMatrix (twoStateFlipQ 1) :=
    isConservativeRateMatrix_twoStateFlipQ zero_le_one
  refine tendsto_tvDist_jumpTransitionKernel_of_tendsto_rate
    (Qseq := fun n : ℕ ↦ twoStateFlipQ (1 + 1 / ((n : ℝ) + 1))) (Q := twoStateFlipQ 1)
    (isNonExplosive_twoStateFlipQ zero_le_one) (fun a b ↦ ?_) ht x
  have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hab : a = b
  · simpa [twoStateFlipQ, hab] using h1.neg
  · simpa [twoStateFlipQ, hab] using h1

/-- Countably infinite-state reset-and-step conservative rate matrix on `ℕ`: from `0`, jumps to `1`
at rate `1`; from `x > 0`, jumps to `0` at rate `1/2` and to `x + 1` at rate `1/2`. -/
def natResetStepQ (x y : ℕ) : ℝ :=
  if x = 0 then (if y = 0 then -1 else if y = 1 then 1 else 0)
  else (if y = x then -1 else if y = 0 then 1 / 2 else if y = x + 1 then 1 / 2 else 0)

/-- Definitional unfolding of `ProbabilityTheory.natResetStepQ`. -/
theorem natResetStepQ_def :
    natResetStepQ = fun x y : ℕ ↦
      if x = 0 then (if y = 0 then -1 else if y = 1 then 1 else 0)
      else (if y = x then -1 else if y = 0 then 1 / 2 else if y = x + 1 then 1 / 2 else 0) := rfl

/-- Evaluation of `ProbabilityTheory.natResetStepQ` on `(x, y)`. -/
@[simp, grind =]
theorem natResetStepQ_apply (x y : ℕ) :
    natResetStepQ x y =
      if x = 0 then (if y = 0 then -1 else if y = 1 then 1 else 0)
      else (if y = x then -1 else if y = 0 then 1 / 2 else if y = x + 1 then 1 / 2 else 0) := rfl

/-- `natResetStepQ` is a conservative rate matrix on `ℕ`. -/
instance instIsConservativeRateMatrixNatResetStepQ : IsConservativeRateMatrix natResetStepQ where
  offDiag_nonneg x y hxy := by
    by_cases hx : x = 0
    · subst hx; simp only [natResetStepQ, ite_true, ite_eq_right hxy.symm]; split_ifs <;> norm_num
    · simp only [natResetStepQ, ite_eq_right hx, ite_eq_right hxy.symm]; split_ifs <;> norm_num
  summable_row x := by
    refine summable_of_ne_finset_zero (s := {0, 1, x, x + 1}) fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    by_cases hx : x = 0 <;> simp [natResetStepQ, hx, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  tsum_row x := by
    by_cases hx : x = 0
    · subst hx
      have hfin0 : ∀ y ∉ ({0, 1} : Finset ℕ), natResetStepQ 0 y = 0 := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp [natResetStepQ, hy.1, hy.2]
      rw [tsum_eq_sum hfin0]
      simp [natResetStepQ]
    · have hfin : ∀ y ∉ ({0, x, x + 1} : Finset ℕ), natResetStepQ x y = 0 := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp [natResetStepQ, hx, hy.1, hy.2.1, hy.2.2]
      rw [tsum_eq_sum hfin]
      have h0x : (0 : ℕ) ≠ x := Ne.symm hx
      rw [Finset.sum_insert (by simp [h0x]), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [natResetStepQ, hx, h0x]
      norm_num

/-- `natResetStepQ` is uniformly bounded (`jumpHoldingRate = 1`) and hence non-explosive on `ℕ`. -/
theorem isNonExplosive_natResetStepQ : IsNonExplosive natResetStepQ := by
  refine isNonExplosive_of_bdd ⟨1, zero_le_one, fun x ↦ ?_⟩
  by_cases hx : x = 0 <;> simp [jumpHoldingRate_def, natResetStepQ, hx]

/-- The embedded jump chain of `natResetStepQ` is irreducible on the infinite state space `ℕ`. -/
theorem isIrreducible_embeddedJumpKernel_natResetStepQ :
    Kernel.IsIrreducible Measure.count (embeddedJumpKernel natResetStepQ) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hstep_succ : ∀ k : ℕ, 0 < embeddedJumpKernel natResetStepQ k {k + 1} := fun k ↦ by
    rw [embeddedJumpKernel_apply_singleton, ENNReal.ofReal_pos, embeddedJumpMatrix_def,
      rawEmbeddedJumpMatrix_def]
    have hq : jumpHoldingRate natResetStepQ k = 1 := by
      by_cases hk : k = 0 <;> simp [jumpHoldingRate_def, natResetStepQ, hk]
    rw [hq, ite_eq_right one_ne_zero, ite_eq_right (Nat.succ_ne_self k), div_one]
    by_cases hk : k = 0
    · subst hk; simp [natResetStepQ]
    · simp [natResetStepQ, hk]
  have hreach_zero : ∀ y : ℕ, (embeddedJumpKernel natResetStepQ).Reaches 0 y := by
    intro y
    induction y with
    | zero =>
      refine (Kernel.reaches_def 0 0).mpr ⟨2, ?_⟩
      rw [pow_two]
      change 0 < ((embeddedJumpKernel natResetStepQ ∘ₖ embeddedJumpKernel natResetStepQ) 0) {0}
      rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton 0),
        lintegral_countable' fun z ↦ embeddedJumpKernel natResetStepQ z {0}]
      have h10 : 0 < embeddedJumpKernel natResetStepQ 1 {0} := by
        rw [embeddedJumpKernel_apply_singleton, ENNReal.ofReal_pos, embeddedJumpMatrix_def,
          rawEmbeddedJumpMatrix_def]
        have hq : jumpHoldingRate natResetStepQ 1 = 1 := by
          simp [jumpHoldingRate_def, natResetStepQ]
        rw [hq, ite_eq_right one_ne_zero, ite_eq_right zero_ne_one, div_one]
        simp [natResetStepQ]
      exact lt_of_lt_of_le (ENNReal.mul_pos h10.ne' (hstep_succ 0).ne')
        (le_tsum (fun z ↦
          embeddedJumpKernel natResetStepQ z {0} * embeddedJumpKernel natResetStepQ 0 {z}) 1)
    | succ y ih =>
      exact ih.trans ((Kernel.reaches_def y (y + 1)).mpr ⟨1, by rw [pow_one]; exact hstep_succ y⟩)
  intro x y
  by_cases hx : x = 0
  · subst hx; exact hreach_zero y
  · have hto0 : (embeddedJumpKernel natResetStepQ).Reaches x 0 := by
      refine (Kernel.reaches_def x 0).mpr ⟨1, ?_⟩
      rw [pow_one, embeddedJumpKernel_apply_singleton, ENNReal.ofReal_pos, embeddedJumpMatrix_def,
        rawEmbeddedJumpMatrix_def]
      have hq : jumpHoldingRate natResetStepQ x = 1 := by
        simp [jumpHoldingRate_def, natResetStepQ, hx]
      rw [hq, ite_eq_right one_ne_zero, ite_eq_right (Ne.symm hx), div_one]
      simp [natResetStepQ, hx, Ne.symm hx]
    exact hto0.trans (hreach_zero y)

/-- Zero rate matrix on `Bool` (`0` everywhere), providing a reducible counterexample where
convergence to a fixed invariant distribution fails. -/
def zeroRateBool (_ _ : Bool) : ℝ := 0

/-- Definitional unfolding of `ProbabilityTheory.zeroRateBool`. -/
theorem zeroRateBool_def : zeroRateBool = fun (_ _ : Bool) ↦ (0 : ℝ) := rfl

/-- Evaluation of `ProbabilityTheory.zeroRateBool` on `(x, y)`. -/
@[simp, grind =]
theorem zeroRateBool_apply (x y : Bool) : zeroRateBool x y = 0 := rfl

/-- `zeroRateBool` is a conservative rate matrix on `Bool`. -/
instance instIsConservativeRateMatrixZeroRateBool : IsConservativeRateMatrix zeroRateBool where
  offDiag_nonneg _ _ _ := le_rfl
  summable_row _ := summable_zero
  tsum_row _ := tsum_zero

/-- `zeroRateBool` is a conservative, non-explosive rate matrix leaving `Measure.dirac false`
invariant, yet `tvDist (jumpTransitionKernel zeroRateBool t true) (Measure.dirac false) = 2` for
all `t ≥ 0` — demonstrating that irreducibility cannot be omitted from
`tendsto_tvDist_jumpTransitionKernel_atTop_of_invariant`. -/
theorem not_tendsto_tvDist_zeroRateBool :
    IsNonExplosive zeroRateBool ∧
    (∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel zeroRateBool t).Invariant (Measure.dirac false)) ∧
    ¬ Tendsto (fun t : ℝ ↦ tvDist (jumpTransitionKernel zeroRateBool t true) (Measure.dirac false))
      atTop (𝓝 0) := by
  have hnonexp : IsNonExplosive zeroRateBool :=
    isNonExplosive_of_bdd ⟨0, le_rfl, fun _ ↦ by simp [jumpHoldingRate_def]⟩
  have hker : ∀ t : ℝ, 0 ≤ t → ∀ x : Bool,
      jumpTransitionKernel zeroRateBool t x = Measure.dirac x := by
    intro t ht x
    refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    have hsum : jumpTransitionKernel zeroRateBool t x {y} =
        ∑' k : ℕ, jumpStepProbENNReal zeroRateBool k t x y :=
      jumpTransitionKernel_singleton_eq_tsum_jumpStepProb zeroRateBool hnonexp ht x y
    have h0 : jumpStepProbENNReal zeroRateBool 0 t x y = if y = x then 1 else 0 := by
      rw [jumpStepProbENNReal_zero zeroRateBool ht x y]
      have hq : jumpHoldingRate zeroRateBool x = 0 := by simp [jumpHoldingRate_def]
      by_cases hyx : y = x <;> simp [hq, hyx]
    have hsucc : ∀ k : ℕ, jumpStepProbENNReal zeroRateBool (k + 1) t x y = 0 := fun k ↦ by
      rw [jumpStepProbENNReal_succ_eq_backward zeroRateBool k ht x y]
      simp
    rw [hsum, tsum_eq_single 0 (fun k hk ↦ by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; exact hsucc k'),
      h0, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hyx : y = x <;> simp [hyx]
  refine ⟨hnonexp, fun t ht ↦ ?_, fun htend ↦ ?_⟩
  · rw [Kernel.Invariant]
    ext s hs
    rw [Measure.bind_apply hs (jumpTransitionKernel zeroRateBool t).measurable.aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs), hker t ht false]
  · have hconst : ∀ t : ℝ, 0 ≤ t →
        tvDist (jumpTransitionKernel zeroRateBool t true) (Measure.dirac false) = 2 := by
      intro t ht
      rw [hker t ht true, tvDist_dirac_left]
      simp
    have hlim : Tendsto (fun t : ℝ ↦ tvDist (jumpTransitionKernel zeroRateBool t true)
        (Measure.dirac false)) atTop (𝓝 2) :=
      tendsto_const_nhds.congr' (eventually_ge_atTop 0 |>.mono fun _ ht ↦ (hconst _ ht).symm)
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique hlim htend
    norm_num at h20

end ProbabilityTheory
