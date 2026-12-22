module

public import PaperLib.Probability.MarkovProcess.CountableJump.Basic

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.ProductMeasure

/-!
# Exact k-Jump Step Probabilities and Gillespie Shift Recursions

Exact `k`-jump transition probabilities `ProbabilityTheory.jumpStepProbENNReal` and their
Gillespie shift-invariance recursions, Chapman–Kolmogorov convolution identity, forward/backward
integral equations, and `m`-jump truncation `ProbabilityTheory.jumpTruncProb`:

1. **Shift invariance and `k`-jump step probabilities**: `ProbabilityTheory.jumpStepEvent`,
   disjointness and measurability, `ProbabilityTheory.jumpStepProbENNReal`, exact `k = 0` survival
   formula (`ProbabilityTheory.jumpStepProbENNReal_zero`), backward step recursion
   (`ProbabilityTheory.jumpStepProbENNReal_succ_eq_backward`), Chapman–Kolmogorov step convolution
   (`ProbabilityTheory.jumpStepProbENNReal_add`), and forward step recursion
   (`ProbabilityTheory.jumpStepProbENNReal_succ_eq_forward`).
2. **Truncated jump transition probabilities**: `ProbabilityTheory.jumpTruncProb` with its
   elementary API (`jumpTruncProb_def`, `jumpTruncProb_zero`, `jumpTruncProb_of_neg`,
   `jumpTruncProb_nonneg`, `jumpTruncProb_le_one`, `jumpTruncProb_one_eq`,
   `measurable_jumpTruncProb`), exact finite-sum decomposition
   `ProbabilityTheory.ofReal_jumpTruncProb_eq_sum`, and non-explosive transition kernel series
   `ProbabilityTheory.jumpTransitionKernel_singleton_eq_tsum_jumpStepProb`.

## Main declarations

* `ProbabilityTheory.jumpStepEvent`, `ProbabilityTheory.measurableSet_jumpStepEvent`,
  `ProbabilityTheory.pairwiseDisjoint_jumpStepEvent`,
  `ProbabilityTheory.jumpStepProbENNReal`, `ProbabilityTheory.jumpStepProbENNReal_def`,
  `ProbabilityTheory.jumpStepProbENNReal_of_neg`, `ProbabilityTheory.jumpStepProbENNReal_le_one`,
  `ProbabilityTheory.measurable_jumpStepProbENNReal`, `ProbabilityTheory.jumpStepProbENNReal_zero`,
  `ProbabilityTheory.jumpStepProbENNReal_succ_eq_backward`,
  `ProbabilityTheory.jumpStepProbENNReal_add`,
  `ProbabilityTheory.jumpStepProbENNReal_succ_eq_forward`,
  `ProbabilityTheory.jumpStepProbENNReal_le_jumpTransitionKernel`,
  `ProbabilityTheory.jumpTransitionKernel_singleton_eq_tsum_jumpStepProb`.
* `ProbabilityTheory.jumpTruncProb`, `ProbabilityTheory.jumpTruncProb_def`,
  `ProbabilityTheory.jumpTruncProb_zero`, `ProbabilityTheory.jumpTruncProb_of_neg`,
  `ProbabilityTheory.jumpTruncProb_nonneg`, `ProbabilityTheory.jumpTruncProb_le_one`,
  `ProbabilityTheory.ofReal_jumpTruncProb_eq_sum`, `ProbabilityTheory.measurable_jumpTruncProb`,
  `ProbabilityTheory.jumpTruncProb_one_eq`.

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

/-! ### 1. Gillespie Shift Lemmas and `k`-Jump Step Probabilities -/

section ShiftHelpers

variable {S : Type*}

private def jumpShift (ω : JumpSampleSpace S) : JumpSampleSpace S :=
  (shift S ω.1, shift ℝ ω.2)

private lemma measurable_jumpShift [MeasurableSpace S] : Measurable (jumpShift (S := S)) :=
  (measurable_shift.comp measurable_fst).prodMk (measurable_shift.comp measurable_snd)

private lemma jumpHoldingTime_jumpShift (Q : S → S → ℝ) (ω : JumpSampleSpace S) (i : ℕ) :
    jumpHoldingTime Q (jumpShift ω) i = jumpHoldingTime Q ω (i + 1) := by
  classical
  simp only [jumpHoldingTime_def, jumpShift, shift_apply]
  congr 1

private lemma jumpSampleEpoch_succ_eq_add_jumpShift (Q : S → S →
    ℝ) (ω : JumpSampleSpace S) (k : ℕ) :
    jumpSampleEpoch Q ω (k + 1) = jumpHoldingTime Q ω 0 + jumpSampleEpoch Q (jumpShift ω) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [jumpSampleEpoch_succ, ih, jumpSampleEpoch_succ, jumpHoldingTime_jumpShift, add_assoc]

private lemma infinitePi_expOne_map_zero_shift :
    (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun η : ℕ → ℝ ↦ (η 0, shift ℝ η)) =
      (expMeasure 1).prod (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ Option.casesOn o 0 Nat.succ
      invFun := fun n ↦ Nat.casesOn n none some
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  have hcongr := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ ↦ ℝ)
    (fun _ : ℕ ↦ expMeasure 1) e
  have hmeas_split : Measurable (fun η : ℕ → ℝ ↦ (η 0, shift ℝ η)) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  have h1 : (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map
      (fun η : ℕ → ℝ ↦ (η 0, shift ℝ η)) =
      (Measure.infinitePi (fun _ : Option ℕ ↦ expMeasure 1)).map
        (fun x : Option ℕ → ℝ ↦ (x none, fun i : ℕ ↦ x (some i))) := by
    rw [← hcongr, Measure.map_map hmeas_split (MeasurableEquiv.measurable _)]
    rfl
  rw [h1, TauCeti.MeasureTheory.Measure.infinitePi_map_none_some (fun _ : Option ℕ ↦ expMeasure 1)]

end ShiftHelpers

section JumpSteps

variable {S : Type*}

/-- Path-space event `{ω | J_k(ω) ≤ t < J_{k+1}(ω) ∧ ω.1 k = y}` that the process is in state
`y` at time `t` after exactly `k` jumps. -/
def jumpStepEvent (Q : S → S → ℝ) (k : ℕ) (t : ℝ) (y : S) : Set (JumpSampleSpace S) :=
  {ω | jumpSampleEpoch Q ω k ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < jumpSampleEpoch Q ω (k + 1) ∧
    ω.1 k = y}

/-- Definitional membership characterization of `ProbabilityTheory.jumpStepEvent`. -/
@[simp, grind =]
theorem mem_jumpStepEvent {Q : S → S → ℝ} {k : ℕ} {t : ℝ} {y : S} {ω : JumpSampleSpace S} :
    ω ∈ jumpStepEvent Q k t y ↔
      jumpSampleEpoch Q ω k ≤ ENNReal.ofReal t ∧
        ENNReal.ofReal t < jumpSampleEpoch Q ω (k + 1) ∧ ω.1 k = y := Iff.rfl

/-- Pairwise disjointness of `jumpStepEvent Q k t y` across jump counts `k : ℕ`. -/
theorem pairwiseDisjoint_jumpStepEvent (Q : S → S → ℝ) (t : ℝ) (y : S) :
    Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (jumpStepEvent Q k₁ t y) (jumpStepEvent Q k₂ t y) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_iff]
  intro ω ⟨h1, h2⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact not_le_of_gt h1.2.1 ((jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hlt)).trans h2.1)
  · exact hne rfl
  · exact not_le_of_gt h2.2.1 ((jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hgt)).trans h1.1)

end JumpSteps

section StepProbabilities

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma markovChainLaw_restrict_coord_one_map_shift (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (x z : S) :
    ((markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)).restrict {ξ | ξ 1 = z}).map
        (shift S) =
      (embeddedJumpKernel Q x {z}) • markovChainLaw (Measure.dirac z) (embeddedJumpKernel Q) := by
  set κ := embeddedJumpKernel Q
  let A : Set (Fin 2 → S) := {w | w 1 = z}
  have hA : MeasurableSet A := (measurableSet_singleton z).preimage (measurable_pi_apply 1)
  have hpre : ((fun (ξ : ℕ → S) (i : Fin 2) ↦ ξ i.val) ⁻¹' A) = {ξ : ℕ → S | ξ 1 = z} := rfl
  have hshift := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ 1 hA
  rw [Function.iterate_one, hpre] at hshift
  rw [hshift]
  have hmap_const : ((markovChainLaw (Measure.dirac x) κ).restrict {ξ | ξ 1 = z}).map
      (fun ξ ↦ ξ 1) = (κ x {z}) • Measure.dirac z := by
    have hS : MeasurableSet {ξ : ℕ → S | ξ 1 = z} :=
      (measurableSet_singleton z).preimage (measurable_pi_apply 1)
    rw [Measure.map_congr (ae_restrict_of_forall_mem hS fun ξ hξ ↦ hξ), Measure.map_const,
      Measure.restrict_apply_univ, Measure.markovChainLaw_setOf_apply_eq_comp, pow_one,
      Measure.dirac_bind κ.measurable]
  rw [hmap_const, Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
  exact Measure.bind_smul _ _ κ.markovChainKernel.measurable.aemeasurable

private lemma markovChainLaw_map_shift_eq_sum (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (x : S) :
    (markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)).map (shift S) =
      Measure.sum fun z : S ↦
        (embeddedJumpKernel Q x {z}) • markovChainLaw (Measure.dirac z) (embeddedJumpKernel Q) := by
  ext E hE
  rw [Measure.map_apply measurable_shift hE, Measure.sum_apply _ hE]
  have hpart : shift S ⁻¹' E = ⋃ z : S, shift S ⁻¹' E ∩ {ξ : ℕ → S | ξ 1 = z} := by
    ext ξ; simp
  have hdisj : Pairwise fun z₁ z₂ : S ↦
      Disjoint (shift S ⁻¹' E ∩ {ξ : ℕ → S | ξ 1 = z₁})
        (shift S ⁻¹' E ∩ {ξ : ℕ → S | ξ 1 = z₂}) :=
    fun z₁ z₂ hne ↦ Set.disjoint_iff.mpr fun ξ ⟨h₁, h₂⟩ ↦ hne (h₁.2.symm.trans h₂.2)
  have hm : ∀ z : S, MeasurableSet (shift S ⁻¹' E ∩ {ξ : ℕ → S | ξ 1 = z}) := fun z ↦
    (hE.preimage measurable_shift).inter
      ((measurableSet_singleton z).preimage (measurable_pi_apply 1))
  rw [hpart, measure_iUnion hdisj hm]
  refine tsum_congr fun z ↦ ?_
  have hsub := congrArg (fun ν : Measure (ℕ → S) ↦ ν E)
    (markovChainLaw_restrict_coord_one_map_shift Q x z)
  rwa [Measure.map_apply measurable_shift hE,
    Measure.restrict_apply (hE.preimage measurable_shift), smul_apply, smul_eq_mul] at hsub

/-- Measurability of `jumpStepEvent Q k t y` on `JumpSampleSpace S`. -/
theorem measurableSet_jumpStepEvent (Q : S → S → ℝ) (k : ℕ) (t : ℝ) (y : S) :
    MeasurableSet (jumpStepEvent Q k t y) := by
  have heq : jumpStepEvent Q k t y =
      ({ω : JumpSampleSpace S | jumpSampleEpoch Q ω k ≤ ENNReal.ofReal t} ∩
        {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpSampleEpoch Q ω (k + 1)}) ∩
      {ω : JumpSampleSpace S | ω.1 k = y} := by
    ext ω; simp [jumpStepEvent, and_assoc]
  rw [heq]
  exact ((measurableSet_le (measurable_jumpSampleEpoch Q k) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_jumpSampleEpoch Q (k + 1)))).inter
    ((measurableSet_singleton y).preimage (measurable_jumpCoord k))

/-- Exact `k`-jump transition probability `ℙ_x(J_k ≤ t < J_{k+1}, Y_k = y)` in `ℝ≥0∞` (defined
as `0` for `t < 0`). -/
def jumpStepProbENNReal (Q : S → S → ℝ) (k : ℕ) (t : ℝ) (x y : S) : ℝ≥0∞ :=
  if t < 0 then 0 else jumpSampleLaw Q x (jumpStepEvent Q k t y)

/-- Definitional unfolding of `ProbabilityTheory.jumpStepProbENNReal`. -/
theorem jumpStepProbENNReal_def (Q : S → S → ℝ) (k : ℕ) (t : ℝ) (x y : S) :
    jumpStepProbENNReal Q k t x y =
      if t < 0 then 0 else jumpSampleLaw Q x (jumpStepEvent Q k t y) := rfl

@[simp, grind =]
theorem jumpStepProbENNReal_of_neg (Q : S → S → ℝ) (k : ℕ) {t : ℝ} (ht : t < 0) (x y : S) :
    jumpStepProbENNReal Q k t x y = 0 := by
  rw [jumpStepProbENNReal_def, ite_eq_left ht]

/-- Every `k`-jump transition probability is bounded above by `1`. -/
theorem jumpStepProbENNReal_le_one (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (k : ℕ) (t : ℝ)
    (x y : S) : jumpStepProbENNReal Q k t x y ≤ 1 := by
  rw [jumpStepProbENNReal_def]
  split_ifs
  · exact zero_le
  · exact prob_le_one

/-- Measurability of `t ↦ jumpStepProbENNReal Q k t x y` on `ℝ`. -/
theorem measurable_jumpStepProbENNReal (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (k : ℕ)
    (x y : S) : Measurable (fun t : ℝ ↦ jumpStepProbENNReal Q k t x y) := by
  have hneg : MeasurableSet {t : ℝ | t < 0} := measurableSet_lt measurable_id measurable_const
  let B : Set (JumpSampleSpace S × ℝ) :=
    {p | jumpSampleEpoch Q p.1 k ≤ ENNReal.ofReal p.2 ∧
      ENNReal.ofReal p.2 < jumpSampleEpoch Q p.1 (k + 1) ∧ p.1.1 k = y}
  have hB : MeasurableSet B := by
    have heq : B =
        ({p : JumpSampleSpace S × ℝ | jumpSampleEpoch Q p.1 k ≤ ENNReal.ofReal p.2} ∩
          {p : JumpSampleSpace S × ℝ | ENNReal.ofReal p.2 < jumpSampleEpoch Q p.1 (k + 1)}) ∩
        {p : JumpSampleSpace S × ℝ | p.1.1 k = y} := by
      ext p; simp [B, and_assoc]
    rw [heq]
    exact ((measurableSet_le ((measurable_jumpSampleEpoch Q k).comp measurable_fst)
        (ENNReal.measurable_ofReal.comp measurable_snd)).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((measurable_jumpSampleEpoch Q (k + 1)).comp measurable_fst))).inter
      ((measurableSet_singleton y).preimage ((measurable_jumpCoord k).comp measurable_fst))
  have hm_int : Measurable (fun t : ℝ ↦ jumpSampleLaw Q x (jumpStepEvent Q k t y)) := by
    have heq : (fun t : ℝ ↦ jumpSampleLaw Q x (jumpStepEvent Q k t y)) =
        fun t : ℝ ↦ ∫⁻ ω, B.indicator (1 : JumpSampleSpace S × ℝ → ℝ≥0∞) (ω, t)
          ∂jumpSampleLaw Q x := by
      ext t
      rw [← lintegral_indicator_one (measurableSet_jumpStepEvent Q k t y)]
      rfl
    rw [heq]
    exact (((measurable_const.indicator hB).comp measurable_swap).lintegral_prod_right')
  exact Measurable.ite hneg measurable_const hm_int

/-- Exact `0`-jump survival formula: for `t ≥ 0`,
`jumpStepProbENNReal Q 0 t x y = ENNReal.ofReal (exp (-q(x) t) 𝟙_{y = x})`. -/
theorem jumpStepProbENNReal_zero (Q : S → S → ℝ) [IsConservativeRateMatrix Q] {t : ℝ}
    (ht : 0 ≤ t) (x y : S) [Decidable (y = x)] :
    jumpStepProbENNReal Q 0 t x y =
      ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * t) * if y = x then 1 else 0) := by
  rw [jumpStepProbENNReal_def, ite_eq_right (not_lt.mpr ht)]
  have hae : jumpStepEvent Q 0 t y =ᵐ[jumpSampleLaw Q x]
      {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpHoldingTime Q ω 0 ∧ x = y} := by
    filter_upwards [ae_jumpSampleLaw_coord_zero Q x] with ω hx0
    simp only [jumpStepEvent, jumpSampleEpoch_zero, jumpSampleEpoch_succ, zero_add, zero_le,
      true_and, Set.mem_ofPred_eq, hx0]
  rw [measure_congr hae]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left (rfl : y = y), mul_one]
    have hset : {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpHoldingTime Q ω 0 ∧ y = y} =
        {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpHoldingTime Q ω 0} := by
      ext ω; simp
    rw [hset]
    by_cases hq : jumpHoldingRate Q y ≤ 0
    · have hq0 : jumpHoldingRate Q y = 0 := le_antisymm hq (jumpHoldingRate_nonneg Q y)
      rw [hq0, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      have hae1 :
          {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpHoldingTime Q ω 0} =ᵐ[jumpSampleLaw Q y]
            Set.univ := by
        filter_upwards [ae_jumpSampleLaw_coord_zero Q y] with ω hω
        simp [jumpHoldingTime_def, hω, hq0, ENNReal.ofReal_lt_top]
      rw [measure_congr hae1, measure_univ]
    · have hq_pos : 0 < jumpHoldingRate Q y := not_le.mp hq
      have hae_clock :
          {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpHoldingTime Q ω 0} =ᵐ[jumpSampleLaw Q y]
            {ω : JumpSampleSpace S | jumpHoldingRate Q y * t < ω.2 0} := by
        filter_upwards [ae_jumpSampleLaw_coord_zero Q y] with ω hω
        rw [jumpHoldingTime_def, hω, ite_eq_right hq]
        constructor
        · intro hlt
          have hpos : 0 < ω.2 0 / jumpHoldingRate Q y := by
            by_contra hle
            rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hlt
            exact not_lt_zero hlt
          rw [ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
          exact (lt_div_iff₀ hq_pos).mp hlt |>.trans_eq' (mul_comm _ _)
        · intro hlt
          have hdiv : t < ω.2 0 / jumpHoldingRate Q y :=
            (lt_div_iff₀ hq_pos).mpr (by linarith)
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht hdiv)).mpr hdiv
      rw [measure_congr hae_clock]
      have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
      have := isProbabilityMeasure_infinitePi_expOne
      have hsnd : (jumpSampleLaw Q y).map Prod.snd =
          Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
        rw [jumpSampleLaw_def, ← Measure.snd, Measure.snd_prod]
      have hpre : {ω : JumpSampleSpace S | jumpHoldingRate Q y * t < ω.2 0} =
          Prod.snd ⁻¹' ((fun η : ℕ → ℝ ↦ η 0) ⁻¹' Set.Ioi (jumpHoldingRate Q y * t)) := rfl
      have hmap0 : (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun η : ℕ → ℝ ↦ η 0) =
          expMeasure 1 := by
        simpa using (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) 0).map_eq
      rw [hpre, ← Measure.map_apply measurable_snd
          (measurableSet_Ioi.preimage (measurable_pi_apply 0)),
        hsnd, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, hmap0]
      have hcdf := cdf_expMeasure_eq zero_lt_one (jumpHoldingRate Q y * t)
      have hnn : 0 ≤ jumpHoldingRate Q y * t := mul_nonneg hq_pos.le ht
      rw [cdf_eq_real, ite_eq_left hnn, one_mul] at hcdf
      have hcompl : expMeasure 1 (Set.Ioi (jumpHoldingRate Q y * t)) =
          1 - expMeasure 1 (Set.Iic (jumpHoldingRate Q y * t)) := by
        rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
      rw [hcompl, ← ofReal_measureReal, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 measureReal_nonneg, hcdf]
      congr 1
      ring_nf
  · rw [ite_eq_right hyx, mul_zero, ENNReal.ofReal_zero]
    have hsub : {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpHoldingTime Q ω 0 ∧ x = y} = ∅ := by
      ext ω; simp [Ne.symm hyx]
    rw [hsub, measure_empty]

/-- Backward Kolmogorov recursion for exact `k`-jump probabilities. -/
theorem jumpStepProbENNReal_succ_eq_backward (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    jumpStepProbENNReal Q (k + 1) t x y =
      ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
        (∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have := isProbabilityMeasure_infinitePi_expOne
  rw [jumpStepProbENNReal_def, ite_eq_right (not_lt.mpr ht)]
  by_cases hq : jumpHoldingRate Q x ≤ 0
  · have hq0 : jumpHoldingRate Q x = 0 := le_antisymm hq (jumpHoldingRate_nonneg Q x)
    have hlhs : jumpSampleLaw Q x (jumpStepEvent Q (k + 1) t y) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_jumpSampleLaw_coord_zero Q x))
      intro hω0
      have htop : jumpSampleEpoch Q ω (k + 1) = ⊤ := by
        rw [jumpSampleEpoch_succ_eq_add_jumpShift, jumpHoldingTime_def, hω0, hq0,
          ite_eq_left le_rfl,
          top_add]
      exact ENNReal.ofReal_ne_top (top_unique (htop ▸ hω.1))
    have hrhs : (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
        (∑' z : {z // z ≠ x},
          ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y)) = 0 := by
      have hzero : ∀ z : {z // z ≠ x}, Q x z = 0 := fun z ↦
        le_antisymm ((le_jumpHoldingRate_of_ne Q z.property.symm).trans_eq hq0)
          (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
      simp [hzero]
    rw [hlhs, hrhs]
  · have hq_pos : 0 < jumpHoldingRate Q x := not_le.mp hq
    let B : Set (ℝ × JumpSampleSpace S) :=
      {p | 0 < p.1 ∧ p.1 / jumpHoldingRate Q x ≤ t ∧
        jumpSampleEpoch Q p.2 k ≤ ENNReal.ofReal (t - p.1 / jumpHoldingRate Q x) ∧
        ENNReal.ofReal (t - p.1 / jumpHoldingRate Q x) < jumpSampleEpoch Q p.2 (k + 1) ∧
        p.2.1 k = y}
    have hB_meas : MeasurableSet B := by
      have hdiv : Measurable (fun p : ℝ × JumpSampleSpace S ↦ p.1 / jumpHoldingRate Q x) :=
        measurable_fst.div_const _
      have hsub : Measurable (fun p : ℝ × JumpSampleSpace S ↦ t - p.1 / jumpHoldingRate Q x) :=
        measurable_const.sub hdiv
      have heq : B =
          ({p : ℝ × JumpSampleSpace S | 0 < p.1} ∩
            {p : ℝ × JumpSampleSpace S | p.1 / jumpHoldingRate Q x ≤ t}) ∩
          (({p : ℝ × JumpSampleSpace S | jumpSampleEpoch Q p.2 k ≤
              ENNReal.ofReal (t - p.1 / jumpHoldingRate Q x)} ∩
            {p : ℝ × JumpSampleSpace S | ENNReal.ofReal (t - p.1 / jumpHoldingRate Q x) <
              jumpSampleEpoch Q p.2 (k + 1)}) ∩
            {p : ℝ × JumpSampleSpace S | p.2.1 k = y}) := by
        ext p; simp [B, and_assoc]
      rw [heq]
      exact ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le hdiv measurable_const)).inter
        (((measurableSet_le ((measurable_jumpSampleEpoch Q k).comp measurable_snd)
            (ENNReal.measurable_ofReal.comp hsub)).inter
          (measurableSet_lt (ENNReal.measurable_ofReal.comp hsub)
            ((measurable_jumpSampleEpoch Q (k + 1)).comp measurable_snd))).inter
          ((measurableSet_singleton y).preimage ((measurable_jumpCoord k).comp measurable_snd)))
    let Φ : JumpSampleSpace S → ℝ × JumpSampleSpace S := fun ω ↦ (ω.2 0, jumpShift ω)
    have hΦ_meas : Measurable Φ := (measurable_jumpClock 0).prodMk measurable_jumpShift
    have hae_equiv : jumpStepEvent Q (k + 1) t y =ᵐ[jumpSampleLaw Q x] (Φ ⁻¹' B) := by
      filter_upwards [ae_jumpSampleLaw_coord_zero Q x, ae_jumpSampleLaw_clock_pos Q x]
        with ω hω0 hclk
      have hclk0 : 0 < ω.2 0 := hclk 0
      set s := ω.2 0 / jumpHoldingRate Q x
      have hs_pos : 0 < s := div_pos hclk0 hq_pos
      have hτ0 : jumpHoldingTime Q ω 0 = ENNReal.ofReal s := by
        rw [jumpHoldingTime_def, hω0, ite_eq_right hq]
      have hsh_coord : (jumpShift ω).1 k = ω.1 (k + 1) := by
        simp [jumpShift, shift_apply]
      change ω ∈ jumpStepEvent Q (k + 1) t y ↔ ω ∈ Φ ⁻¹' B
      simp only [jumpStepEvent, B, Φ, Set.mem_preimage, Set.mem_ofPred_eq, hsh_coord]
      rw [jumpSampleEpoch_succ_eq_add_jumpShift Q ω k,
        jumpSampleEpoch_succ_eq_add_jumpShift Q ω (k + 1), hτ0]
      refine ⟨fun ⟨hle, hlt, hy⟩ ↦ ?_, fun ⟨_, hs_le, hle, hlt, hy⟩ ↦ ?_⟩
      · have hs_le : s ≤ t := (ENNReal.ofReal_le_ofReal_iff ht).mp (le_self_add.trans hle)
        have hts : ENNReal.ofReal t = ENNReal.ofReal s + ENNReal.ofReal (t - s) := by
          rw [← ENNReal.ofReal_add hs_pos.le (sub_nonneg.mpr hs_le), add_sub_cancel]
        rw [hts] at hle hlt
        exact ⟨hclk0, hs_le, (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle,
          (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hlt, hy⟩
      · have hts : ENNReal.ofReal t = ENNReal.ofReal s + ENNReal.ofReal (t - s) := by
          rw [← ENNReal.ofReal_add hs_pos.le (sub_nonneg.mpr hs_le), add_sub_cancel]
        rw [hts]
        exact ⟨add_le_add le_rfl hle,
          (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mpr hlt, hy⟩
    rw [measure_congr hae_equiv, ← lintegral_indicator_one (hB_meas.preimage hΦ_meas),
      jumpSampleLaw_def, lintegral_prod (f := (Φ ⁻¹' B).indicator 1)
        ((measurable_const.indicator (hB_meas.preimage hΦ_meas)).aemeasurable)]
    set μS := markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)
    set μR := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
    have hinner : ∀ ξ : ℕ → S,
        (∫⁻ η, (Φ ⁻¹' B).indicator 1 (ξ, η) ∂μR) =
          ∫⁻ u, ∫⁻ η', B.indicator 1 (u, (shift S ξ, η')) ∂μR ∂expMeasure 1 := fun ξ ↦ by
      have hm_ξ : Measurable (fun p : ℝ × (ℕ → ℝ) ↦ B.indicator (1 : ℝ × JumpSampleSpace S → ℝ≥0∞)
          (p.1, (shift S ξ, p.2))) :=
        (measurable_const.indicator hB_meas).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      calc (∫⁻ η, (Φ ⁻¹' B).indicator 1 (ξ, η) ∂μR)
          = ∫⁻ η, B.indicator 1 (η 0, (shift S ξ, shift ℝ η)) ∂μR := rfl
        _ = ∫⁻ p, B.indicator 1 (p.1, (shift S ξ, p.2))
              ∂(μR.map (fun η : ℕ → ℝ ↦ (η 0, shift ℝ η))) :=
            (lintegral_map hm_ξ ((measurable_pi_apply 0).prodMk measurable_shift)).symm
        _ = ∫⁻ p, B.indicator 1 (p.1, (shift S ξ, p.2)) ∂((expMeasure 1).prod μR) := by
            rw [infinitePi_expOne_map_zero_shift]
        _ = ∫⁻ u, ∫⁻ η', B.indicator 1 (u, (shift S ξ, η')) ∂μR ∂expMeasure 1 :=
            lintegral_prod _ hm_ξ.aemeasurable
    simp_rw [hinner]
    have hm_joint : Measurable (fun p : (ℕ → S) × ℝ ↦
        ∫⁻ η', B.indicator (1 : ℝ × JumpSampleSpace S → ℝ≥0∞) (p.2, (shift S p.1, η')) ∂μR) := by
      have hm3 : Measurable (fun q : ((ℕ → S) × ℝ) × (ℕ → ℝ) ↦
          B.indicator (1 : ℝ × JumpSampleSpace S → ℝ≥0∞) (q.1.2, (shift S q.1.1, q.2))) :=
        (measurable_const.indicator hB_meas).comp
          ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_shift.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
      exact hm3.lintegral_prod_right'
    rw [lintegral_lintegral_swap hm_joint.aemeasurable]
    have houter : ∀ u : ℝ,
        (∫⁻ ξ, ∫⁻ η', B.indicator 1 (u, (shift S ξ, η')) ∂μR ∂μS) =
          (Set.Ioc 0 (jumpHoldingRate Q x * t)).indicator
            (fun u ↦ ∑' z : S, (embeddedJumpKernel Q x {z}) *
              jumpStepProbENNReal Q k (t - u / jumpHoldingRate Q x) z y) u := fun u ↦ by
      by_cases hu : u ∈ Set.Ioc 0 (jumpHoldingRate Q x * t)
      · rw [Set.indicator_of_mem hu]
        have hu0 : 0 < u := hu.1
        have hus : u / jumpHoldingRate Q x ≤ t := (div_le_iff₀ hq_pos).mpr (by linarith [hu.2])
        have hts_nn : 0 ≤ t - u / jumpHoldingRate Q x := sub_nonneg.mpr hus
        have hm_z : Measurable (fun ξ' : ℕ → S ↦
            ∫⁻ η', B.indicator (1 : ℝ × JumpSampleSpace S → ℝ≥0∞) (u, (ξ', η')) ∂μR) := by
          have hm2 : Measurable (fun q : (ℕ → S) × (ℕ → ℝ) ↦
              B.indicator (1 : ℝ × JumpSampleSpace S → ℝ≥0∞) (u, (q.1, q.2))) :=
            (measurable_const.indicator hB_meas).comp (measurable_const.prodMk measurable_id)
          exact hm2.lintegral_prod_right'
        rw [← lintegral_map hm_z measurable_shift, markovChainLaw_map_shift_eq_sum Q x,
          lintegral_sum_measure]
        refine tsum_congr fun z ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul]
        congr 1
        have hind_eq : ∀ ξ' η', B.indicator (1 : ℝ × JumpSampleSpace S → ℝ≥0∞) (u, (ξ', η')) =
            (jumpStepEvent Q k (t - u / jumpHoldingRate Q x) y).indicator 1 (ξ', η') := by
          intro ξ' η'
          by_cases hmem : (ξ', η') ∈ jumpStepEvent Q k (t - u / jumpHoldingRate Q x) y
          · have hBmem : (u, (ξ', η')) ∈ B := ⟨hu0, hus, hmem.1, hmem.2.1, hmem.2.2⟩
            rw [Set.indicator_of_mem hBmem, Set.indicator_of_mem hmem]; rfl
          · have hBnot : (u, (ξ', η')) ∉ B := fun h ↦ hmem ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
            rw [Set.indicator_of_notMem hBnot, Set.indicator_of_notMem hmem]
        simp_rw [hind_eq]
        rw [← lintegral_prod (f := (jumpStepEvent Q k (t - u / jumpHoldingRate Q x) y).indicator 1)
            (measurable_const.indicator
              (measurableSet_jumpStepEvent Q k (t - u / jumpHoldingRate Q x) y)).aemeasurable,
          ← jumpSampleLaw_def, lintegral_indicator_one (measurableSet_jumpStepEvent _ _ _ _),
          jumpStepProbENNReal_def, ite_eq_right (not_lt.mpr hts_nn)]
      · rw [Set.indicator_of_notMem hu]
        have hzero : ∀ ξ η',
            B.indicator (1 : ℝ × JumpSampleSpace S → ℝ≥0∞) (u, (shift S ξ, η')) = 0 := by
          intro ξ η'
          refine Set.indicator_of_notMem (fun hBmem ↦ ?_) _
          have hBmem' : 0 < u ∧ u / jumpHoldingRate Q x ≤ t ∧
              jumpSampleEpoch Q (shift S ξ, η') k ≤ ENNReal.ofReal (t - u / jumpHoldingRate Q x) ∧
              ENNReal.ofReal (t - u / jumpHoldingRate Q x) < jumpSampleEpoch Q (shift S ξ, η') (k +
                1) ∧
              (shift S ξ) k = y := hBmem
          have := (div_le_iff₀ hq_pos).mp hBmem'.2.1
          exact hu ⟨hBmem'.1, by linarith⟩
        simp_rw [hzero]
        simp
    simp_rw [houter]
    let g : ℝ → ℝ≥0∞ := (Set.Ioc 0 t).indicator fun s ↦
      ∑' z : S, (embeddedJumpKernel Q x {z}) * jumpStepProbENNReal Q k (t - s) z y
    have hg_meas : Measurable g :=
      (Measurable.tsum fun z ↦ measurable_const.mul
        ((measurable_jumpStepProbENNReal Q k z y).comp
          (measurable_const.sub measurable_id))).indicator
        measurableSet_Ioc
    have hg_comp : ∀ u : ℝ,
        (Set.Ioc 0 (jumpHoldingRate Q x * t)).indicator
          (fun u ↦ ∑' z : S, (embeddedJumpKernel Q x {z}) *
            jumpStepProbENNReal Q k (t - u / jumpHoldingRate Q x) z y) u =
          g ((jumpHoldingRate Q x)⁻¹ * u) := fun u ↦ by
      have hmem_iff : u ∈ Set.Ioc 0 (jumpHoldingRate Q x * t) ↔
          (jumpHoldingRate Q x)⁻¹ * u ∈ Set.Ioc 0 t := by
        simp only [Set.mem_Ioc]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_pos (inv_pos.mpr hq_pos) h1, ?_⟩,
          fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
        · rw [inv_mul_eq_div, div_le_iff₀ hq_pos]; linarith
        · exact (mul_pos_iff_of_pos_left (inv_pos.mpr hq_pos)).mp h1
        · rw [inv_mul_eq_div, div_le_iff₀ hq_pos] at h2; linarith
      by_cases hu : u ∈ Set.Ioc 0 (jumpHoldingRate Q x * t)
      · rw [Set.indicator_of_mem hu,
          show g ((jumpHoldingRate Q x)⁻¹ * u) = _ from Set.indicator_of_mem (hmem_iff.mp hu) _]
        simp_rw [inv_mul_eq_div]
      · rw [Set.indicator_of_notMem hu,
          show g ((jumpHoldingRate Q x)⁻¹ * u) = 0 from
            Set.indicator_of_notMem (mt hmem_iff.mpr hu) _]
    simp_rw [hg_comp]
    have hexp_scale : (expMeasure 1).map ((jumpHoldingRate Q x)⁻¹ * ·) =
        expMeasure (jumpHoldingRate Q x) := by
      rw [expMeasure_map_const_mul (inv_pos.mpr hq_pos), one_div, inv_inv]
    have hm_pdf : Measurable (exponentialPDF (jumpHoldingRate Q x)) :=
      ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
    have hind_g : (fun s : ℝ ↦ (exponentialPDF (jumpHoldingRate Q x) * g) s) =
        (Set.Ioc 0 t).indicator (fun s : ℝ ↦ exponentialPDF (jumpHoldingRate Q x) s *
          ∑' z : S, embeddedJumpKernel Q x {z} * jumpStepProbENNReal Q k (t - s) z y) := by
      ext s
      by_cases hs : s ∈ Set.Ioc 0 t
      · simp [g, hs]
      · simp [g, hs]
    rw [← lintegral_map hg_meas (measurable_const_mul _), hexp_scale, expMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hm_pdf hg_meas, hind_g,
      lintegral_indicator measurableSet_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    classical
    rw [exponentialPDF_of_nonneg hs.1.le, ENNReal.ofReal_mul hq_pos.le, neg_mul_eq_neg_mul,
      mul_assoc, mul_left_comm (ENNReal.ofReal (jumpHoldingRate Q x)), ← ENNReal.tsum_mul_left]
    congr 1
    have hterm : ∀ z : S,
        ENNReal.ofReal (jumpHoldingRate Q x) *
          (embeddedJumpKernel Q x {z} * jumpStepProbENNReal Q k (t - s) z y) =
          if z = x then 0 else ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y := by
      intro z
      rw [embeddedJumpKernel_apply_singleton, ← mul_assoc,
        ← ENNReal.ofReal_mul (jumpHoldingRate_nonneg Q x), mul_embeddedJumpMatrix_eq Q x z]
      by_cases hzx : z = x <;> simp [hzx]
    have hsum_ite : (∑' z : S, ENNReal.ofReal (jumpHoldingRate Q x) *
          (embeddedJumpKernel Q x {z} * jumpStepProbENNReal Q k (t - s) z y)) =
        ∑' z : S, if z = x then 0
          else ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y :=
      tsum_congr hterm
    have hind_sub : (∑' z : S, if z = x then 0 else
          ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y) =
        ∑' z : S, {z : S | z ≠ x}.indicator
          (fun z ↦ ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y) z := by
      refine tsum_congr fun z ↦ ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [ite_eq_right hzx, Set.indicator_of_mem hzx]
    rw [hsum_ite, hind_sub, ← tsum_subtype {z : S | z ≠ x}
      (fun z ↦ ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - s) z y)]
    rfl

/-- Chapman–Kolmogorov convolution identity for exact `n`-jump transition probabilities. -/
theorem jumpStepProbENNReal_add (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : S) :
    jumpStepProbENNReal Q n (s + t) x y =
      ∑' z : S, ∑ i ∈ Finset.range (n + 1),
        jumpStepProbENNReal Q i s x z * jumpStepProbENNReal Q (n - i) t z y := by
  induction n generalizing s x with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_self]
    classical
    have hterm : ∀ z : S, jumpStepProbENNReal Q 0 s x z * jumpStepProbENNReal Q 0 t z y =
        if z = x then jumpStepProbENNReal Q 0 s x x * jumpStepProbENNReal Q 0 t x y else 0 :=
      fun z ↦ by
        rw [jumpStepProbENNReal_zero Q hs x z]
        by_cases hzx : z = x
        · subst hzx; rw [ite_eq_left rfl, jumpStepProbENNReal_zero Q hs z z]
          simp only [ite_true, mul_one]
        · simp [hzx]
    rw [tsum_congr hterm, tsum_ite_eq]
    rw [jumpStepProbENNReal_zero Q (add_nonneg hs ht) x y, jumpStepProbENNReal_zero Q hs x x,
      jumpStepProbENNReal_zero Q ht x y, ite_eq_left rfl, mul_one]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, mul_one, mul_one, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
      congr 1; ring_nf
    · simp [hyx]
  | succ k ih =>
    rw [jumpStepProbENNReal_succ_eq_backward Q k (add_nonneg hs ht) x y]
    have hsplit : Set.Ioc 0 (s + t) = Set.Ioc 0 s ∪ Set.Ioc s (s + t) := by
      ext u; simp only [Set.mem_Ioc, Set.mem_union]; constructor
      · rintro ⟨h1, h2⟩; rcases le_or_gt u s with hus | hsu
        · exact Or.inl ⟨h1, hus⟩
        · exact Or.inr ⟨hsu, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans (le_add_of_nonneg_right ht)⟩
        · exact ⟨lt_of_le_of_lt hs h1, h2⟩
    have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s (s + t)) := by
      rw [Set.disjoint_iff]; intro u ⟨h1, h2⟩; linarith [h1.2, h2.1]
    let F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
      (∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (s + t - u) z y)
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
        (Measurable.tsum (f := fun (z : {z // z ≠ x}) (u : ℝ) ↦
          ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (s + t - u) z y) fun z ↦
          measurable_const.mul
            ((measurable_jumpStepProbENNReal Q k z.val y).comp
                (measurable_const.sub measurable_id)))
    have hI1 : ∫⁻ u in Set.Ioc 0 s, F u =
        ∑' w : S, ∑ i ∈ Finset.range (k + 1),
          jumpStepProbENNReal Q (i + 1) s x w * jumpStepProbENNReal Q (k - i) t w y := by
      have hrew : ∀ u ∈ Set.Ioc 0 s, F u =
          ∑' w : S, ∑ i ∈ Finset.range (k + 1),
            (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              (∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) *
                jumpStepProbENNReal Q i (s - u) z w)) *
              jumpStepProbENNReal Q (k - i) t w y := fun u hu ↦ by
        have hus : 0 ≤ s - u := sub_nonneg.mpr hu.2
        have hsub_eq : s + t - u = (s - u) + t := by ring
        simp only [F, hsub_eq]
        have htsum_rew :
            (∑' z : {z // z ≠ x},
              ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k ((s - u) + t) z y) =
            ∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) *
              ∑' w : S, ∑ i ∈ Finset.range (k + 1),
                jumpStepProbENNReal Q i (s - u) z w * jumpStepProbENNReal Q (k - i) t w y := by
          refine tsum_congr fun z ↦ ?_
          rw [ih hus z.val]
        rw [htsum_rew]
        have hpull1 : ∀ z : {z // z ≠ x},
            ENNReal.ofReal (Q x z) * ∑' w : S, ∑ i ∈ Finset.range (k + 1),
              jumpStepProbENNReal Q i (s - u) z w * jumpStepProbENNReal Q (k - i) t w y =
            ∑' w : S, ENNReal.ofReal (Q x z) * ∑ i ∈ Finset.range (k + 1),
              jumpStepProbENNReal Q i (s - u) z w * jumpStepProbENNReal Q (k - i) t w y :=
          fun z ↦ (ENNReal.tsum_mul_left).symm
        have hpull1_sum : (∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) *
              ∑' w : S, ∑ i ∈ Finset.range (k + 1),
                jumpStepProbENNReal Q i (s - u) z w * jumpStepProbENNReal Q (k - i) t w y) =
            ∑' z : {z // z ≠ x}, ∑' w : S, ENNReal.ofReal (Q x z) * ∑ i ∈ Finset.range (k + 1),
              jumpStepProbENNReal Q i (s - u) z w * jumpStepProbENNReal Q (k - i) t w y :=
          tsum_congr hpull1
        rw [hpull1_sum, tsum_comm]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun w ↦ ?_
        have hmul_sum : ∀ z : {z // z ≠ x},
            ENNReal.ofReal (Q x z) * ∑ i ∈ Finset.range (k + 1),
              jumpStepProbENNReal Q i (s - u) z w * jumpStepProbENNReal Q (k - i) t w y =
            ∑ i ∈ Finset.range (k + 1),
              (ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q i (s - u) z w) *
                jumpStepProbENNReal Q (k - i) t w y := fun z ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hmul_sum, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.tsum_mul_right, mul_assoc]
      rw [setLIntegral_congr_fun measurableSet_Ioc hrew]
      have hm_inner : ∀ (i : ℕ) (w : S), Measurable fun u : ℝ ↦
          ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
            ∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q i (s - u) z w :=
        fun i w ↦ (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
          (Measurable.tsum (f := fun (z : {z // z ≠ x}) (u : ℝ) ↦
            ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q i (s - u) z w) fun z ↦
            measurable_const.mul
              ((measurable_jumpStepProbENNReal Q i z.val w).comp
                (measurable_const.sub measurable_id)))
      have hm_sub : ∀ (i : ℕ) (w : S), Measurable fun u : ℝ ↦
          (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
            ∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q i (s - u) z w) *
            jumpStepProbENNReal Q (k - i) t w y := fun i w ↦
        (hm_inner i w).mul measurable_const
      rw [lintegral_tsum fun w ↦
        (Finset.measurable_sum _ fun i _ ↦ hm_sub i w).aemeasurable.restrict]
      refine tsum_congr fun w ↦ ?_
      rw [lintegral_finsetSum (Finset.range (k + 1)) fun i _ ↦ hm_sub i w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_mul_const _ (hm_inner i w), ← jumpStepProbENNReal_succ_eq_backward Q i hs x w]
    have hI2 : ∫⁻ u in Set.Ioc s (s + t), F u =
        jumpStepProbENNReal Q 0 s x x * jumpStepProbENNReal Q (k + 1) t x y := by
      have htrans : volume.restrict (Set.Ioc s (s + t)) =
          (volume.restrict (Set.Ioc 0 t)).map (fun v ↦ s + v) := by
        have hmap_add : (volume : Measure ℝ).map (fun v ↦ s + v) = volume :=
          MeasureTheory.map_add_left_eq_self volume s
        conv_lhs => rw [← hmap_add, Measure.restrict_map (measurable_const_add s) measurableSet_Ioc]
        have hpre : (fun v : ℝ ↦ s + v) ⁻¹' Set.Ioc s (s + t) = Set.Ioc 0 t := by
          ext v; simp only [Set.mem_preimage, Set.mem_Ioc]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        rw [hpre]
      rw [htrans, lintegral_map hF_meas (measurable_const_add s)]
      have hrew2 : ∀ v : ℝ, F (s + v) = ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
          (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * v)) *
            (∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - v) z y)) :=
        fun v ↦ by
        simp only [F, show s + t - (s + v) = t - v by ring,
          show -jumpHoldingRate Q x * (s + v) = -jumpHoldingRate Q x * s + -jumpHoldingRate Q x * v
            by ring,
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
      have hm_v : Measurable fun v : ℝ ↦
          ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * v)) *
            ∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - v) z y :=
        (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
          (Measurable.tsum (f := fun (z : {z // z ≠ x}) (v : ℝ) ↦
            ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q k (t - v) z y) fun z ↦
            measurable_const.mul
              ((measurable_jumpStepProbENNReal Q k z.val y).comp
                (measurable_const.sub measurable_id)))
      simp_rw [hrew2]
      rw [lintegral_const_mul _ hm_v, ← jumpStepProbENNReal_succ_eq_backward Q k ht x y]
      classical
      rw [jumpStepProbENNReal_zero Q hs x x, ite_eq_left rfl, mul_one]
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj, hI1, hI2]
    have hsplit_sum : ∀ w : S,
        (∑ i ∈ Finset.range (k + 2),
          jumpStepProbENNReal Q i s x w * jumpStepProbENNReal Q (k + 1 - i) t w y) =
          jumpStepProbENNReal Q 0 s x w * jumpStepProbENNReal Q (k + 1) t w y +
            ∑ i ∈ Finset.range (k + 1),
              jumpStepProbENNReal Q (i + 1) s x w * jumpStepProbENNReal Q (k - i) t w y :=
      fun w ↦ by
        rw [Finset.sum_range_succ']
        simp [add_comm]
    simp_rw [hsplit_sum]
    classical
    have hterm0 : ∀ w : S,
        jumpStepProbENNReal Q 0 s x w * jumpStepProbENNReal Q (k + 1) t w y =
          if w = x then jumpStepProbENNReal Q 0 s x x * jumpStepProbENNReal Q (k + 1) t x y
          else 0 :=
      fun w ↦ by
        rw [jumpStepProbENNReal_zero Q hs x w]
        by_cases hwx : w = x
        · subst hwx; rw [ite_eq_left rfl, jumpStepProbENNReal_zero Q hs w w]
          simp only [ite_true, mul_one]
        · simp [hwx]
    rw [tsum_add, tsum_congr hterm0, tsum_ite_eq, add_comm]

private lemma lintegral_Ioc_Ioc_swap_add {t : ℝ} (G : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hG : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    (∫⁻ u in Set.Ioc 0 t, ∫⁻ v in Set.Ioc 0 (t - u), G u v (u + v)) =
      ∫⁻ s in Set.Ioc 0 t, ∫⁻ u in Set.Ioc 0 s, G u (s - u) s := by
  have hm_sub : Measurable (fun p : ℝ × ℝ ↦
      (Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        (Set.Ioc p.1 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
        G p.1 (p.2 - p.1) p.2) := by
    have hS2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 t} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have h1 : Measurable (fun p : ℝ × ℝ ↦ (Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) :=
      measurable_const.indicator measurableSet_Ioc |>.comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ ↦ (Set.Ioc p.1 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ (Set.Ioc p.1 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) =
          {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 t}.indicator 1 := by
        ext p
        by_cases hp : p.2 ∈ Set.Ioc p.1 t
        · rw [Set.indicator_of_mem hp]
          have hp' : p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 t} := hp
          rw [Set.indicator_of_mem hp']; rfl
        · rw [Set.indicator_of_notMem hp]
          have hp' : p ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 t} := hp
          rw [Set.indicator_of_notMem hp']
      rw [heq]; exact measurable_const.indicator hS2
    exact (h1.mul h2).mul (hG.comp
      ((measurable_fst.prodMk (measurable_snd.sub measurable_fst)).prodMk measurable_snd))
  have hlhs_eq : (∫⁻ u in Set.Ioc 0 t, ∫⁻ v in Set.Ioc 0 (t - u), G u v (u + v)) =
      ∫⁻ u : ℝ, ∫⁻ s : ℝ,
        (Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
          (Set.Ioc u t).indicator (fun _ ↦ (1 : ℝ≥0∞)) s * G u (s - u) s ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_add_left_eq_self
          (fun s : ℝ ↦ (Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
            (Set.Ioc u t).indicator (fun _ ↦ (1 : ℝ≥0∞)) s * G u (s - u) s) u]
      refine lintegral_congr fun v ↦ ?_
      rw [Set.indicator_of_mem hu, one_mul, add_sub_cancel_left]
      by_cases hv : v ∈ Set.Ioc 0 (t - u)
      · have huv : u + v ∈ Set.Ioc u t := ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem huv, one_mul]
      · have huv : u + v ∉ Set.Ioc u t := fun h ↦ hv ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem huv, zero_mul]
    · rw [Set.indicator_of_notMem hu]
      symm
      refine (lintegral_eq_zero_iff (hm_sub.comp (measurable_const.prodMk measurable_id))).mpr
        (ae_of_all _ fun s ↦ ?_)
      simp [Set.indicator_of_notMem hu]
  have hrhs_eq : (∫⁻ s in Set.Ioc 0 t, ∫⁻ u in Set.Ioc 0 s, G u (s - u) s) =
      ∫⁻ s : ℝ, ∫⁻ u : ℝ,
        (Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
          (Set.Ioc u t).indicator (fun _ ↦ (1 : ℝ≥0∞)) s * G u (s - u) s ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hs, ← restrict_Ioo_eq_restrict_Ioc,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      have hae : ∀ᵐ u : ℝ ∂volume, u ≠ s := by
        rw [ae_iff]
        have : {u : ℝ | ¬u ≠ s} = {s} := by ext u; simp
        rw [this, Real.volume_singleton]
      filter_upwards [hae] with u hus
      by_cases hu : u ∈ Set.Ioo 0 s
      · have hu' : u ∈ Set.Ioc 0 t := ⟨hu.1, hu.2.le.trans hs.2⟩
        have hs' : s ∈ Set.Ioc u t := ⟨hu.2, hs.2⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', Set.indicator_of_mem hs',
          one_mul, one_mul]
      · rw [Set.indicator_of_notMem hu]
        by_cases hu' : u ∈ Set.Ioc 0 t
        · have hs' : s ∉ Set.Ioc u t := fun h ↦ hu ⟨hu'.1, h.1⟩
          rw [Set.indicator_of_mem hu', Set.indicator_of_notMem hs', one_mul, zero_mul]
        · rw [Set.indicator_of_notMem hu', zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hs]
      symm
      refine (lintegral_eq_zero_iff (hm_sub.comp (measurable_id.prodMk measurable_const))).mpr
        (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioc 0 t
      · have hs' : s ∉ Set.Ioc u t := fun h ↦ hs ⟨lt_trans hu.1 h.1, h.2⟩
        simp [Set.indicator_of_notMem hs']
      · simp [Set.indicator_of_notMem hu]
  rw [hlhs_eq, hrhs_eq, lintegral_lintegral_swap hm_sub.aemeasurable]

/-- Forward Kolmogorov recursion for exact `k`-jump probabilities. -/
theorem jumpStepProbENNReal_succ_eq_forward (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    jumpStepProbENNReal Q (k + 1) t x y =
      ∫⁻ s in Set.Ioc 0 t,
        (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k s x z * ENNReal.ofReal (Q z y)) *
          ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) := by
  induction k generalizing t x with
  | zero =>
    classical
    rw [jumpStepProbENNReal_succ_eq_backward Q 0 ht x y]
    have hrew_l : ∀ s ∈ Set.Ioc 0 t,
        ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
          (∑' z : {z // z ≠ x}, ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q 0 (t - s) z y) =
          if y = x then 0 else
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) * ENNReal.ofReal (Q x y) *
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) := fun s hs ↦ by
      have hterm : ∀ z : {z // z ≠ x},
          ENNReal.ofReal (Q x z) * jumpStepProbENNReal Q 0 (t - s) z y =
            if z.val = y then ENNReal.ofReal (Q x y) *
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) else 0 := fun z ↦ by
        rw [jumpStepProbENNReal_zero Q (sub_nonneg.mpr hs.2) z.val y]
        by_cases hzy : z.val = y
        · subst hzy; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hzy, ite_eq_right (Ne.symm hzy), mul_zero, ENNReal.ofReal_zero, mul_zero]
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl]
        have hz0 : ∀ z : {z // z ≠ y},
            ENNReal.ofReal (Q y z) * jumpStepProbENNReal Q 0 (t - s) z y = 0 := fun z ↦ by
          rw [hterm z, ite_eq_right z.property]
        simp [hz0]
      · rw [ite_eq_right hyx, tsum_congr hterm,
          tsum_eq_single (⟨y, hyx⟩ : {z // z ≠ x}) (fun z hz ↦ by
            rw [ite_eq_right]; exact fun h ↦ hz (Subtype.ext h)),
          ite_eq_left rfl, mul_assoc]
    have hrew_r : ∀ s ∈ Set.Ioc 0 t,
        (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q 0 s x z * ENNReal.ofReal (Q z y)) *
          ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) =
          if y = x then 0 else
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) * ENNReal.ofReal (Q x y) *
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) := fun s hs ↦ by
      have hterm : ∀ z : {z // z ≠ y},
          jumpStepProbENNReal Q 0 s x z * ENNReal.ofReal (Q z y) =
            if z.val = x then ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * s)) *
              ENNReal.ofReal (Q x y) else 0 := fun z ↦ by
        rw [jumpStepProbENNReal_zero Q hs.1.le x z.val]
        by_cases hzx : z.val = x
        · subst hzx; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hzx, ite_eq_right hzx, mul_zero, ENNReal.ofReal_zero, zero_mul]
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl]
        have hz0 : ∀ z : {z // z ≠ y},
            jumpStepProbENNReal Q 0 s y z * ENNReal.ofReal (Q z y) = 0 := fun z ↦ by
          rw [hterm z, ite_eq_right z.property]
        simp [hz0]
      · rw [ite_eq_right hyx, tsum_congr hterm,
          tsum_eq_single (⟨x, Ne.symm hyx⟩ : {z // z ≠ y}) (fun z hz ↦ by
            rw [ite_eq_right]; exact fun h ↦ hz (Subtype.ext h)),
          ite_eq_left rfl]
    rw [setLIntegral_congr_fun measurableSet_Ioc hrew_l,
      setLIntegral_congr_fun measurableSet_Ioc hrew_r]
  | succ k ih =>
    rw [jumpStepProbENNReal_succ_eq_backward Q (k + 1) ht x y]
    let G : ℝ → ℝ → ℝ → ℝ≥0∞ := fun u v s ↦
      ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
        (∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) *
          (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y))) *
        ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s)))
    have hG_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) := by
      have hm_inner : ∀ w : {w // w ≠ x}, Measurable fun v : ℝ ↦
          ∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y) := fun w ↦
        Measurable.tsum (f := fun (z : {z // z ≠ y}) (v : ℝ) ↦
          jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) fun z ↦
          (measurable_jumpStepProbENNReal Q k w.val z.val).mul measurable_const
      have hm_mid : Measurable fun v : ℝ ↦
          ∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) *
            ∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y) :=
        Measurable.tsum (f := fun (w : {w // w ≠ x}) (v : ℝ) ↦
          ENNReal.ofReal (Q x w) *
            ∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) fun w ↦
          measurable_const.mul (hm_inner w)
      exact ((ENNReal.measurable_ofReal.comp ((measurable_const_mul _).comp
        (measurable_fst.comp measurable_fst)).exp).mul
        (hm_mid.comp (measurable_snd.comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).comp
          (measurable_const.sub measurable_snd)).exp)
    have hlhs : ∀ u ∈ Set.Ioc 0 t,
        ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
          (∑' w : {w // w ≠ x},
            ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q (k + 1) (t - u) w y) =
          ∫⁻ v in Set.Ioc 0 (t - u), G u v (u + v) := fun u hu ↦ by
      have ihw : ∀ w : {w // w ≠ x},
          jumpStepProbENNReal Q (k + 1) (t - u) w y =
            ∫⁻ v in Set.Ioc 0 (t - u),
              (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
                ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * ((t - u) - v))) :=
        fun w ↦ ih (sub_nonneg.mpr hu.2) w.val
      have hm_z : ∀ w : {w // w ≠ x}, Measurable fun v : ℝ ↦
          (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * ((t - u) - v))) := fun w ↦
        (Measurable.tsum (f := fun (z : {z // z ≠ y}) (v : ℝ) ↦
          jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) fun z ↦
          (measurable_jumpStepProbENNReal Q k w.val z.val).mul measurable_const).mul
          (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).comp
            (measurable_const.sub measurable_id)).exp)
      simp_rw [ihw]
      have hpull_w : ∀ w : {w // w ≠ x},
          ENNReal.ofReal (Q x w) * ∫⁻ v in Set.Ioc 0 (t - u),
              (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
                ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * ((t - u) - v))) =
            ∫⁻ v in Set.Ioc 0 (t - u),
              ENNReal.ofReal (Q x w) *
                ((∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
                  ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * ((t - u) - v)))) :=
        fun w ↦ (lintegral_const_mul _ (hm_z w)).symm
      simp_rw [hpull_w]
      rw [← lintegral_tsum (f := fun (w : {w // w ≠ x}) (v : ℝ) ↦
            ENNReal.ofReal (Q x w) *
              ((∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
                ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * ((t - u) - v)))))
          fun w ↦ (measurable_const.mul (hm_z w)).aemeasurable.restrict,
        ← lintegral_const_mul _ (Measurable.tsum (f := fun (w : {w // w ≠ x}) (v : ℝ) ↦
          ENNReal.ofReal (Q x w) *
            ((∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * ((t - u) - v))))) fun w ↦
          measurable_const.mul (hm_z w))]
      refine setLIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      simp only [G, show (t - u) - v = t - (u + v) by ring]
      have hrew_w : ∀ w : {w // w ≠ x},
          ENNReal.ofReal (Q x w) *
            ((∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - (u + v))))) =
          (ENNReal.ofReal (Q x w) *
            ∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k v w z * ENNReal.ofReal (Q z y)) *
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - (u + v)))) := fun w ↦ by ring
      rw [tsum_congr hrew_w, ENNReal.tsum_mul_right, mul_assoc]
    have hrhs : ∀ s ∈ Set.Ioc 0 t,
        (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q (k + 1) s x z * ENNReal.ofReal (Q z y)) *
          ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) =
          ∫⁻ u in Set.Ioc 0 s, G u (s - u) s := fun s hs ↦ by
      have hbw : ∀ z : {z // z ≠ y},
          jumpStepProbENNReal Q (k + 1) s x z =
            ∫⁻ u in Set.Ioc 0 s,
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
                (∑' w : {w // w ≠ x},
                  ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) :=
        fun z ↦ jumpStepProbENNReal_succ_eq_backward Q k hs.1.le x z.val
      have hm_bw : ∀ z : {z // z ≠ y}, Measurable fun u : ℝ ↦
          ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
            ∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z :=
        fun z ↦ (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
          (Measurable.tsum (f := fun (w : {w // w ≠ x}) (u : ℝ) ↦
            ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) fun w ↦
            measurable_const.mul
              ((measurable_jumpStepProbENNReal Q k w.val z.val).comp
                (measurable_const.sub measurable_id)))
      simp_rw [hbw]
      have hpull_z : ∀ z : {z // z ≠ y},
          (∫⁻ u in Set.Ioc 0 s,
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
                (∑' w : {w // w ≠ x},
                  ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z)) *
              ENNReal.ofReal (Q z y) =
            ∫⁻ u in Set.Ioc 0 s,
              (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
                (∑' w : {w // w ≠ x},
                  ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z)) *
                ENNReal.ofReal (Q z y) := fun z ↦ (lintegral_mul_const _ (hm_bw z)).symm
      simp_rw [hpull_z]
      rw [← lintegral_tsum (f := fun (z : {z // z ≠ y}) (u : ℝ) ↦
            (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              ∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) *
              ENNReal.ofReal (Q z y))
          fun z ↦ ((hm_bw z).mul measurable_const).aemeasurable.restrict,
        ← lintegral_mul_const _ (Measurable.tsum (f := fun (z : {z // z ≠ y}) (u : ℝ) ↦
          (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
            ∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) *
            ENNReal.ofReal (Q z y)) fun z ↦ (hm_bw z).mul measurable_const)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp only [G]
      have hswap :
          (∑' z : {z // z ≠ y},
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              (∑' w : {w // w ≠ x},
                ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) *
              ENNReal.ofReal (Q z y)) *
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) =
            (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              ∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) *
                ∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k (s - u) w z * ENNReal.ofReal (Q z y)) *
              ENNReal.ofReal (Real.exp (-jumpHoldingRate Q y * (t - s))) := by
        congr 1
        have h1 : ∀ z : {z // z ≠ y},
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              (∑' w : {w // w ≠ x}, ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) *
              ENNReal.ofReal (Q z y) =
            ∑' w : {w // w ≠ x}, ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              (ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) *
              ENNReal.ofReal (Q z y) := fun z ↦ by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        simp_rw [h1]
        rw [tsum_comm (f := fun (z : {z // z ≠ y}) (w : {w // w ≠ x}) ↦
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              (ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) *
              ENNReal.ofReal (Q z y)),
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w ↦ ?_
        have h2 : ∀ z : {z // z ≠ y},
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              (ENNReal.ofReal (Q x w) * jumpStepProbENNReal Q k (s - u) w z) *
              ENNReal.ofReal (Q z y) =
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q x * u)) *
              (ENNReal.ofReal (Q x w) *
                (jumpStepProbENNReal Q k (s - u) w z * ENNReal.ofReal (Q z y))) :=
          fun z ↦ by ring
        simp_rw [h2, ENNReal.tsum_mul_left]
      exact hswap
    rw [setLIntegral_congr_fun measurableSet_Ioc hlhs,
      setLIntegral_congr_fun measurableSet_Ioc hrhs]
    exact lintegral_Ioc_Ioc_swap_add G hG_meas

/-- Lower bound comparing a single `k`-jump probability to the full transition kernel mass. -/
theorem jumpStepProbENNReal_le_jumpTransitionKernel (Q : S → S → ℝ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (x y : S) :
    jumpStepProbENNReal Q k t x y ≤ jumpTransitionKernel Q t x {y} := by
  rw [jumpStepProbENNReal_def, ite_eq_right (not_lt.mpr ht.le),
    jumpTransitionKernel_apply_of_pos Q ht x,
    Measure.map_apply (measurable_jumpProcessState_left Q x t) (measurableSet_singleton y)]
  refine measure_mono fun ω hω ↦ ?_
  change jumpProcessState Q x ω t = y
  exact (jumpProcessState_eq_of_mem_Ico Q x ω ht.le hω.1 hω.2.1).trans hω.2.2

/-- For a non-explosive conservative rate matrix `Q`, the full transition probability at `t ≥ 0`
equals the infinite sum over jump counts `∑' k : ℕ, jumpStepProbENNReal Q k t x y`. -/
theorem jumpTransitionKernel_singleton_eq_tsum_jumpStepProb (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    jumpTransitionKernel Q t x {y} = ∑' k : ℕ, jumpStepProbENNReal Q k t x y := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [jumpTransitionKernel_zero, Kernel.id_apply]
    classical
    have h0 : jumpStepProbENNReal Q 0 0 x y = if y = x then 1 else 0 := by
      rw [jumpStepProbENNReal_zero Q le_rfl x y]
      by_cases hyx : y = x <;> simp [hyx]
    have hsucc : ∀ k : ℕ, jumpStepProbENNReal Q (k + 1) 0 x y = 0 := fun k ↦ by
      rw [jumpStepProbENNReal_succ_eq_backward Q k le_rfl x y]
      simp
    rw [tsum_eq_single 0 (fun k hk ↦ by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; exact hsucc k'),
      h0, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hyx : y = x <;> simp [hyx]
  · rw [jumpTransitionKernel_apply_of_pos Q ht_pos x,
      Measure.map_apply (measurable_jumpProcessState_left Q x t) (measurableSet_singleton y)]
    have hae_un : {ω : JumpSampleSpace S | jumpProcessState Q x ω t = y} =ᵐ[jumpSampleLaw Q x]
        ⋃ k : ℕ, jumpStepEvent Q k t y := by
      filter_upwards [hnonexp x] with ω hω
      have hex : ∃ m : ℕ, ENNReal.ofReal t < jumpSampleEpoch Q ω (m + 1) := by
        have hlt : ENNReal.ofReal t < ⨆ m : ℕ, jumpSampleEpoch Q ω m := by
          rw [← jumpExplosionTime_eq_iSup_jumpSampleEpoch, hω]; exact ENNReal.ofReal_lt_top
        obtain ⟨m, hm⟩ := lt_iSup_iff.mp hlt
        exact ⟨m, lt_of_lt_of_le hm (jumpSampleEpoch_mono Q ω (Nat.le_succ m))⟩
      classical
      have hk_low : jumpSampleEpoch Q ω (Nat.find hex) ≤ ENNReal.ofReal t := by
        rcases hk_eq : Nat.find hex with _ | j
        · rw [jumpSampleEpoch_zero]; exact zero_le
        · exact not_lt.mp (Nat.find_min hex (hk_eq ▸ Nat.lt_succ_self j))
      have hk_spec : ENNReal.ofReal t < jumpSampleEpoch Q ω (Nat.find hex + 1) := Nat.find_spec hex
      rw [jumpProcessState_eq_of_mem_Ico Q x ω ht_pos.le hk_low hk_spec]
      refine ⟨fun hy ↦ Set.mem_iUnion.mpr ⟨Nat.find hex, hk_low, hk_spec, hy⟩, fun hmem ↦ ?_⟩
      obtain ⟨m, hm_low, hm_spec, hmy⟩ := Set.mem_iUnion.mp hmem
      have hkm : Nat.find hex = m := by
        rcases lt_trichotomy (Nat.find hex) m with hlt | heq | hgt
        · exact False.elim (not_le_of_gt hk_spec
            ((jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hlt)).trans hm_low))
        · exact heq
        · exact False.elim (not_le_of_gt hm_spec
            ((jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hgt)).trans hk_low))
      rwa [hkm]
    rw [show (fun ω ↦ jumpProcessState Q x ω t) ⁻¹' {y} =
        {ω : JumpSampleSpace S | jumpProcessState Q x ω t = y} from rfl,
      measure_congr hae_un, measure_iUnion (pairwiseDisjoint_jumpStepEvent Q t y)
        (fun k ↦ measurableSet_jumpStepEvent Q k t y)]
    refine tsum_congr fun k ↦ ?_
    rw [jumpStepProbENNReal_def, ite_eq_right (not_lt.mpr ht_pos.le)]

/-- Truncated transition probability `P^{(m)}(t, x, y) := ℙ_x(X_t = y, t < J_m)` using fewer
than `m` jumps on `[0, t]`. -/
def jumpTruncProb (Q : S → S → ℝ) (m : ℕ) (t : ℝ) (x y : S) : ℝ :=
  if t < 0 then 0 else
    (jumpSampleLaw Q x).real {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧
      jumpProcessState Q x ω t = y}

/-- Definitional unfolding of `ProbabilityTheory.jumpTruncProb`. -/
theorem jumpTruncProb_def (Q : S → S → ℝ) (m : ℕ) (t : ℝ) (x y : S) :
    jumpTruncProb Q m t x y =
      if t < 0 then 0 else
        (jumpSampleLaw Q x).real
          {ω | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧ jumpProcessState Q x ω t = y} := rfl

@[simp, grind =]
theorem jumpTruncProb_zero (Q : S → S → ℝ) (t : ℝ) (x y : S) :
    jumpTruncProb Q 0 t x y = 0 := by
  rw [jumpTruncProb_def]
  split_ifs <;> simp

@[simp, grind =]
theorem jumpTruncProb_of_neg (Q : S → S → ℝ) (m : ℕ) {t : ℝ} (ht : t < 0) (x y : S) :
    jumpTruncProb Q m t x y = 0 := by
  rw [jumpTruncProb_def, ite_eq_left ht]

/-- Truncated jump transition probabilities are nonnegative. -/
theorem jumpTruncProb_nonneg (Q : S → S → ℝ) (m : ℕ) (t : ℝ) (x y : S) :
    0 ≤ jumpTruncProb Q m t x y := by
  rw [jumpTruncProb_def]
  split_ifs
  · exact le_rfl
  · exact measureReal_nonneg

/-- Truncated jump transition probabilities are at most `1`. -/
theorem jumpTruncProb_le_one (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ) (t : ℝ)
    (x y : S) : jumpTruncProb Q m t x y ≤ 1 := by
  rw [jumpTruncProb_def]
  split_ifs
  · exact zero_le_one
  · exact measureReal_le_one

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma truncEvent_eq_biUnion_jumpStepEvent (Q : S → S → ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x y : S) :
    {ω : JumpSampleSpace S | ENNReal.ofReal t < jumpSampleEpoch Q ω m ∧
      jumpProcessState Q x ω t = y} =
      ⋃ k ∈ Finset.range m, jumpStepEvent Q k t y := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨hlt_m, hy⟩
    have hex : ∃ j : ℕ, ENNReal.ofReal t < jumpSampleEpoch Q ω (j + 1) := by
      rcases m with _ | m'
      · simp at hlt_m
      · exact ⟨m', hlt_m⟩
    classical
    have hk_lt_m : Nat.find hex < m := by
      by_contra hle
      have hle' : m ≤ Nat.find hex := not_lt.mp hle
      rcases m with _ | m'
      · simp at hlt_m
      · exact Nat.find_min hex (Nat.lt_of_lt_of_le (Nat.lt_succ_self m') hle') hlt_m
    have hk_low : jumpSampleEpoch Q ω (Nat.find hex) ≤ ENNReal.ofReal t := by
      rcases hk_eq : Nat.find hex with _ | j
      · rw [jumpSampleEpoch_zero]; exact zero_le
      · exact not_lt.mp (Nat.find_min hex (hk_eq ▸ Nat.lt_succ_self j))
    have hk_spec : ENNReal.ofReal t < jumpSampleEpoch Q ω (Nat.find hex + 1) := Nat.find_spec hex
    have hstate := jumpProcessState_eq_of_mem_Ico Q x ω ht hk_low hk_spec
    exact ⟨Nat.find hex, hk_lt_m, hk_low, hk_spec, hstate ▸ hy⟩
  · rintro ⟨k, hk_m, hle, hlt, hy⟩
    have hstate := jumpProcessState_eq_of_mem_Ico Q x ω ht hle hlt
    exact ⟨lt_of_lt_of_le hlt (jumpSampleEpoch_mono Q ω (Nat.succ_le_of_lt hk_m)), hstate.symm ▸ hy⟩

/-- Finite-sum decomposition of `ENNReal.ofReal (jumpTruncProb Q m t x y)` into `k`-jump
probabilities for `k < m`. -/
theorem ofReal_jumpTruncProb_eq_sum (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    ENNReal.ofReal (jumpTruncProb Q m t x y) =
      ∑ k ∈ Finset.range m, jumpStepProbENNReal Q k t x y := by
  rw [jumpTruncProb_def, ite_eq_right (not_lt.mpr ht), ofReal_measureReal,
    truncEvent_eq_biUnion_jumpStepEvent Q m ht x y,
    measure_biUnion_finset (fun k₁ _ k₂ _ h ↦ pairwiseDisjoint_jumpStepEvent Q t y h)
      (fun k _ ↦ measurableSet_jumpStepEvent Q k t y)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jumpStepProbENNReal_def, ite_eq_right (not_lt.mpr ht)]

/-- Measurability of `t ↦ jumpTruncProb Q m t x y` on `ℝ`. -/
theorem measurable_jumpTruncProb (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (m : ℕ)
    (x y : S) : Measurable (fun t : ℝ ↦ jumpTruncProb Q m t x y) := by
  have heq : (fun t : ℝ ↦ jumpTruncProb Q m t x y) =
      fun t : ℝ ↦ if t < 0 then 0 else
        (∑ k ∈ Finset.range m, jumpStepProbENNReal Q k t x y).toReal := by
    ext t
    split_ifs with ht
    · exact jumpTruncProb_of_neg Q m ht x y
    · rw [← ofReal_jumpTruncProb_eq_sum Q m (not_lt.mp ht) x y,
        ENNReal.toReal_ofReal (jumpTruncProb_nonneg Q m t x y)]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (ENNReal.measurable_toReal.comp
      (Finset.measurable_sum _ fun k _ ↦ measurable_jumpStepProbENNReal Q k x y))

/-- Exact one-jump truncated probability `jumpTruncProb Q 1 t x y = exp (-q(x) t) 𝟙_{y = x}` for
`t ≥ 0`. -/
theorem jumpTruncProb_one_eq (Q : S → S → ℝ) [IsConservativeRateMatrix Q] {t : ℝ}
    (ht : 0 ≤ t) (x y : S) [Decidable (y = x)] :
    jumpTruncProb Q 1 t x y =
      Real.exp (-jumpHoldingRate Q x * t) * if y = x then 1 else 0 := by
  have h1 := ofReal_jumpTruncProb_eq_sum Q 1 ht x y
  rw [Finset.range_one, Finset.sum_singleton, jumpStepProbENNReal_zero Q ht x y] at h1
  have hnn : 0 ≤ Real.exp (-jumpHoldingRate Q x * t) * if y = x then 1 else 0 :=
    mul_nonneg (Real.exp_nonneg _) (by split_ifs <;> norm_num)
  exact (ENNReal.ofReal_eq_ofReal_iff (jumpTruncProb_nonneg Q 1 t x y) hnn).mp h1

end StepProbabilities

end ProbabilityTheory
