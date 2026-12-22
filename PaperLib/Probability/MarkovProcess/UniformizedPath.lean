module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Canonical Uniformized Path Realization for Finite-State CTMCs

This module constructs the canonical sample-path realization of a finite-state continuous-time
Markov chain (CTMC) with Markov generator `Q : Matrix S S ℝ` via Poisson uniformization, using
`TauCeti.Probability.renewalCountNat` for the rate-`Λ` exponential renewal clock and
`TauCeti.Probability.markovChainLaw` for the embedded discrete-time Markov chain.

On the full-measure event `ProbabilityTheory.GoodClock` of strictly positive non-explosive
inter-arrival times, the canonical path `ProbabilityTheory.uniformizedCTMC` jumps along the
embedded chain at the renewal arrivals and stays at its initial state on the complementary null
event. Every sample path (for every `ω`, with no almost-sure qualifier) starts at `ω.2 0` and is
càdlàg under every observable `φ : S → E`.

## Main declarations

* `ProbabilityTheory.unifRate`, `ProbabilityTheory.unifRate_pos`,
  `ProbabilityTheory.maxDepartureRate_le_unifRate`: strictly positive canonical uniformization
  clock rate `Q.maxDepartureRate + 1`.
* `ProbabilityTheory.uniformizedMarkovKernel`,
  `ProbabilityTheory.uniformizedMarkovKernel_apply_singleton`,
  `ProbabilityTheory.uniformizedMarkovKernel_pow_apply_singleton`: canonical Markov kernel for
  the uniformized transition matrix `Q.uniformizedChain (unifRate Q)`.
* `ProbabilityTheory.expSeqLaw`, `ProbabilityTheory.uniformizedCTMCLaw`,
  `ProbabilityTheory.uniformizedCTMCLawDirac`: canonical product path measure combining i.i.d.
  exponential inter-arrival times with `TauCeti.Probability.markovChainLaw`.
* `ProbabilityTheory.GoodClock`, `ProbabilityTheory.ae_goodClock_expSeq`,
  `ProbabilityTheory.uniformizedCTMC`, `ProbabilityTheory.uniformizedCTMC_zero`,
  `ProbabilityTheory.isRightContinuous_comp_uniformizedCTMC`,
  `ProbabilityTheory.isCadlag_comp_uniformizedCTMC`,
  `ProbabilityTheory.measurable_uniformizedCTMC`,
  `ProbabilityTheory.measurable_uniformizedCTMC_eval`: canonical càdlàg path process and its
  measurability.
* `ProbabilityTheory.integral_uniformizedCTMC_eq_exp_smul_mulVec`,
  `ProbabilityTheory.integral_uniformizedCTMC_eq_integral_exp_smul_mulVec`,
  `ProbabilityTheory.continuousOn_integral_uniformizedCTMC`,
  `ProbabilityTheory.hasDerivWithinAt_integral_uniformizedCTMC`,
  `ProbabilityTheory.hasDerivAt_integral_uniformizedCTMC`: exact matrix-exponential marginals and
  forward Kolmogorov ODE.
* `ProbabilityTheory.integral_mul_uniformizedCTMC_eq_exp_smul`,
  `ProbabilityTheory.integral_mul_dynkin_uniformizedCTMC_eq_zero`,
  `ProbabilityTheory.integral_sq_sub_uniformizedCTMC_eq_of_mulVec_eq_zero`: finite-past Markov
  property, Dynkin martingale identity, and second-moment variance identity for harmonic
  observables.
* Non-vacuity and sharpness witnesses on `Fin 2` via `Matrix.flipGeneratorFinTwo`.

## References

* Siva Athreya, Frank den Hollander, Adrian Röllin, *The Moran model with random resampling
  rates*, arXiv:2402.01333 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Matrix

namespace ProbabilityTheory

/-! ### 1. Canonical uniformization rate and discrete Markov kernel -/

section UniformizedKernel

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Canonical strictly positive uniformization clock rate `Q.maxDepartureRate + 1` (or `1` when
`S` is empty) for a real square matrix `Q : Matrix S S ℝ`. -/
def unifRate (Q : Matrix S S ℝ) : ℝ≥0 :=
  if h : (Finset.univ : Finset S).Nonempty then
    have _ : Nonempty S := ⟨h.choose⟩
    Real.toNNReal (Q.maxDepartureRate + 1)
  else
    1

/-- Definitional expansion of `ProbabilityTheory.unifRate`. -/
theorem unifRate_def (Q : Matrix S S ℝ) :
    unifRate Q =
      if h : (Finset.univ : Finset S).Nonempty then
        have _ : Nonempty S := ⟨h.choose⟩
        Real.toNNReal (Q.maxDepartureRate + 1)
      else 1 := rfl

/-- When `S` is nonempty and `Q` is a Markov generator, `(unifRate Q : ℝ) = maxDepartureRate Q + 1`.
-/
@[grind =]
theorem coe_unifRate [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    (unifRate Q : ℝ) = Q.maxDepartureRate + 1 := by
  have hnn : 0 ≤ Q.maxDepartureRate + 1 := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  rw [unifRate_def, dite_eq_left Finset.univ_nonempty]
  exact Real.coe_toNNReal _ hnn

/-- The canonical uniformization rate of a Markov generator is strictly positive. -/
theorem unifRate_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) : 0 < unifRate Q := by
  by_cases hS : (Finset.univ : Finset S).Nonempty
  · have _ : Nonempty S := ⟨hS.choose⟩
    rw [← NNReal.coe_pos, coe_unifRate hQ]
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  · rw [unifRate_def, dite_eq_right hS]
    exact zero_lt_one

/-- The canonical uniformization rate dominates `Q.maxDepartureRate` on a nonempty state space. -/
theorem maxDepartureRate_le_unifRate [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    Q.maxDepartureRate ≤ (unifRate Q : ℝ) := by
  rw [coe_unifRate hQ]
  linarith

/-- The canonical uniformization rate dominates every state's departure rate. -/
theorem departureRate_le_unifRate {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (i : S) :
    Q.departureRate i ≤ (unifRate Q : ℝ) := by
  have _ : Nonempty S := ⟨i⟩
  exact (Matrix.departureRate_le_maxDepartureRate Q i).trans (maxDepartureRate_le_unifRate hQ)

/-- The uniformized transition matrix at rate `unifRate Q` is row-stochastic. -/
theorem isStochasticMatrix_uniformizedChain_unifRate {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    IsStochasticMatrix (Q.uniformizedChain (unifRate Q : ℝ)) :=
  Matrix.isStochasticMatrix_uniformizedChain hQ (NNReal.coe_pos.mpr (unifRate_pos hQ))
    (departureRate_le_unifRate hQ)

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Canonical Markov transition kernel associated with the uniformized chain
`Q.uniformizedChain (unifRate Q)` of a finite-state Markov generator `Q`. -/
def uniformizedMarkovKernel (Q : Matrix S S ℝ) (_hQ : Q.IsMarkovGenerator) : Kernel S S :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ y : S, ENNReal.ofReal (Q.uniformizedChain (unifRate Q : ℝ) x y) • Measure.dirac y

/-- Evaluation of `ProbabilityTheory.uniformizedMarkovKernel` at a state `x`. -/
@[simp, grind =]
theorem uniformizedMarkovKernel_apply (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (x : S) :
    uniformizedMarkovKernel Q hQ x =
      ∑ y : S, ENNReal.ofReal (Q.uniformizedChain (unifRate Q : ℝ) x y) • Measure.dirac y := rfl

instance isMarkovKernel_uniformizedMarkovKernel (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) :
    IsMarkovKernel (uniformizedMarkovKernel Q hQ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hP := isStochasticMatrix_uniformizedChain_unifRate hQ
  simp only [uniformizedMarkovKernel_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hP.nonneg x y), hP.row_sum x, ENNReal.ofReal_one]

/-- Singleton transition probability under `ProbabilityTheory.uniformizedMarkovKernel`. -/
@[grind =]
theorem uniformizedMarkovKernel_apply_singleton (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (x y : S) :
    uniformizedMarkovKernel Q hQ x {y} =
      ENNReal.ofReal (Q.uniformizedChain (unifRate Q : ℝ) x y) := by
  simp only [uniformizedMarkovKernel_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy])
    (fun hy ↦ absurd (Finset.mem_univ y) hy)]
  simp

/-- The `n`-step transition probability of `ProbabilityTheory.uniformizedMarkovKernel` equals the
`(x, y)` entry of the `n`-th power of the uniformized transition matrix. -/
theorem uniformizedMarkovKernel_pow_apply_singleton (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (n : ℕ) (x y : S) :
    ((uniformizedMarkovKernel Q hQ) ^ n) x {y} =
      ENNReal.ofReal ((Q.uniformizedChain (unifRate Q : ℝ) ^ n) x y) := by
  have hP := isStochasticMatrix_uniformizedChain_unifRate hQ
  have hpow_nonneg (k : ℕ) : ∀ a b, 0 ≤ (Q.uniformizedChain (unifRate Q : ℝ) ^ k) a b :=
    (Matrix.isStochasticMatrix_uniformizedChain_pow hQ (NNReal.coe_pos.mpr (unifRate_pos hQ))
      (departureRate_le_unifRate hQ) k).nonneg
  induction n generalizing x with
  | zero =>
    change (Kernel.id : Kernel S S) x {y} = ENNReal.ofReal ((1 : Matrix S S ℝ) x y)
    rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y), Matrix.one_apply]
    by_cases hxy : x = y <;> simp [hxy]
  | succ n ih =>
    rw [show (uniformizedMarkovKernel Q hQ) ^ (n + 1) =
        ((uniformizedMarkovKernel Q hQ) ^ n) ∘ₖ (uniformizedMarkovKernel Q hQ) by
      simpa only [pow_one, Nat.add_comm] using Kernel.pow_add (uniformizedMarkovKernel Q hQ) n 1,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype]
    simp_rw [ih, uniformizedMarkovKernel_apply_singleton]
    rw [pow_succ', Matrix.mul_apply,
      ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ mul_nonneg (hP.nonneg x z) (hpow_nonneg n z y))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.ofReal_mul (hP.nonneg x z), mul_comm]

/-- Integrating `f : S → ℝ` against the `n`-step uniformized kernel gives `(P_Λ^n *ᵥ f) x`. -/
theorem integral_uniformizedMarkovKernel_pow (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (n : ℕ) (f : S → ℝ) (x : S) :
    ∫ y, f y ∂((uniformizedMarkovKernel Q hQ) ^ n) x =
      ((Q.uniformizedChain (unifRate Q : ℝ) ^ n) *ᵥ f) x := by
  have hpow_nonneg : ∀ a b, 0 ≤ (Q.uniformizedChain (unifRate Q : ℝ) ^ n) a b :=
    (Matrix.isStochasticMatrix_uniformizedChain_pow hQ (NNReal.coe_pos.mpr (unifRate_pos hQ))
      (departureRate_le_unifRate hQ) n).nonneg
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, uniformizedMarkovKernel_pow_apply_singleton,
    ENNReal.toReal_ofReal (hpow_nonneg x y)]

end UniformizedKernel

/-! ### 2. Canonical exponential clock law, path law, and càdlàg process -/

section ClockAndPath

/-- Canonical i.i.d. sequence law on `ℕ → ℝ≥0` of exponential inter-arrival times at rate `r`. -/
def expSeqLaw (r : ℝ≥0) : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure (r : ℝ)).map Real.toNNReal

/-- Definitional expansion of `ProbabilityTheory.expSeqLaw`. -/
theorem expSeqLaw_def (r : ℝ≥0) :
    expSeqLaw r = Measure.infinitePi fun _ : ℕ ↦ (expMeasure (r : ℝ)).map Real.toNNReal := rfl

/-- For every strictly positive rate `r`, `ProbabilityTheory.expSeqLaw r` is a probability measure.
-/
theorem isProbabilityMeasure_expSeqLaw {r : ℝ≥0} (hr : 0 < r) :
    IsProbabilityMeasure (expSeqLaw r) := by
  have _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have _ : ∀ _ : ℕ, IsProbabilityMeasure ((expMeasure (r : ℝ)).map Real.toNNReal) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  rw [expSeqLaw_def]
  infer_instance

private lemma hasLaw_coord_coe_expSeqLaw {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    HasLaw (fun w : ℕ → ℝ≥0 ↦ (w n : ℝ)) (expMeasure (r : ℝ)) (expSeqLaw r) := by
  have _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have _ : ∀ _ : ℕ, IsProbabilityMeasure ((expMeasure (r : ℝ)).map Real.toNNReal) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
  have hcomp :
      (fun w : ℕ → ℝ≥0 ↦ (w n : ℝ)) = NNReal.toReal ∘ (fun w : ℕ → ℝ≥0 ↦ w n) := rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply n), expSeqLaw_def,
    Measure.infinitePi_map_eval,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure (r : ℝ)] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (r : ℝ)] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

private lemma iIndepFun_coord_expSeqLaw {r : ℝ≥0} (hr : 0 < r) :
    iIndepFun (fun n (w : ℕ → ℝ≥0) ↦ w n) (expSeqLaw r) := by
  have _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have _ : ∀ _ : ℕ, IsProbabilityMeasure ((expMeasure (r : ℝ)).map Real.toNNReal) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  rw [expSeqLaw_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ≥0) ↦ x) fun _ ↦ measurable_id

/-- Full-measure event of strictly positive, non-explosive inter-arrival sequences in `ℕ → ℝ≥0`. -/
def GoodClock (w : ℕ → ℝ≥0) : Prop :=
  (∀ n, 0 < w n) ∧
    Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n w) atTop atTop

/-- Definitional expansion of `ProbabilityTheory.GoodClock`. -/
theorem goodClock_def (w : ℕ → ℝ≥0) :
    GoodClock w ↔
      (∀ n, 0 < w n) ∧
        Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n w)
          atTop atTop := Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.GoodClock`. -/
@[simp, grind =]
theorem goodClock_iff {w : ℕ → ℝ≥0} :
    GoodClock w ↔
      (∀ n, 0 < w n) ∧
        Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n w)
          atTop atTop := Iff.rfl

/-- `ProbabilityTheory.GoodClock` is a measurable subset of `ℕ → ℝ≥0`. -/
theorem measurableSet_goodClock : MeasurableSet {w : ℕ → ℝ≥0 | GoodClock w} := by
  have h1 : MeasurableSet {w : ℕ → ℝ≥0 | ∀ n, 0 < w n} := by
    have : {w : ℕ → ℝ≥0 | ∀ n, 0 < w n} = ⋂ n : ℕ, {w : ℕ → ℝ≥0 | 0 < w n} := by ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (measurable_pi_apply n)
  have h2 : MeasurableSet
      {w : ℕ → ℝ≥0 |
        Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n w)
          atTop atTop} :=
    measurableSet_tendsto atTop
      (TauCeti.Probability.measurable_arrival (fun k ↦ measurable_pi_apply k))
  exact h1.inter h2

/-- Under `ProbabilityTheory.expSeqLaw r` (`0 < r`), almost every clock sequence satisfies
`ProbabilityTheory.GoodClock`. -/
theorem ae_goodClock_expSeq {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ w ∂expSeqLaw r, GoodClock w := by
  have hpos : ∀ᵐ w ∂expSeqLaw r, ∀ n, 0 < w n := by
    rw [ae_all_iff]
    intro n
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (hasLaw_coord_coe_expSeqLaw hr n)] with w hw
    exact NNReal.coe_pos.mp hw
  have hnonexp : ∀ᵐ w ∂expSeqLaw r,
      Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n w)
        atTop atTop :=
    TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure (iIndepFun_coord_expSeqLaw hr)
      (hasLaw_coord_coe_expSeqLaw hr)
  filter_upwards [hpos, hnonexp] with w h1 h2
  exact ⟨h1, h2⟩

/-- On a `GoodClock` sequence, the renewal count at time `0` is `0`. -/
theorem renewalCountNat_zero_of_goodClock {w : ℕ → ℝ≥0} (hw : GoodClock w) :
    TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) 0 w = 0 := by
  rw [TauCeti.Probability.renewalCountNat_eq_iff hw.2]
  simp [TauCeti.Probability.arrival_succ, hw.1 0]

/-- Canonical path process of a uniformized finite-state CTMC on `(ℕ → ℝ≥0) × (ℕ → S)`: on
`GoodClock ω.1`, evaluate the embedded chain `ω.2` at the renewal count at time `t`; on the
complementary null set, remain at `ω.2 0`. -/
def uniformizedCTMC {S : Type*} (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → S)) : S := by
  classical
  exact if GoodClock ω.1 then
    ω.2 (TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) t ω.1)
  else
    ω.2 0

/-- Definitional expansion of `ProbabilityTheory.uniformizedCTMC`. -/
theorem uniformizedCTMC_def {S : Type*} (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
    uniformizedCTMC t ω =
      (by
        classical
        exact if GoodClock ω.1 then
          ω.2 (TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) t ω.1)
        else
          ω.2 0) := rfl

/-- Evaluation of `ProbabilityTheory.uniformizedCTMC` on a `GoodClock` path. -/
@[grind =]
theorem uniformizedCTMC_of_goodClock {S : Type*} {t : ℝ≥0} {ω : (ℕ → ℝ≥0) × (ℕ → S)}
    (hω : GoodClock ω.1) :
    uniformizedCTMC t ω =
      ω.2 (TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) t ω.1) := by
  rw [uniformizedCTMC_def, ite_eq_left hω]

/-- Evaluation of `ProbabilityTheory.uniformizedCTMC` off `GoodClock`. -/
@[grind =]
theorem uniformizedCTMC_of_not_goodClock {S : Type*} {t : ℝ≥0} {ω : (ℕ → ℝ≥0) × (ℕ → S)}
    (hω : ¬ GoodClock ω.1) :
    uniformizedCTMC t ω = ω.2 0 := by
  rw [uniformizedCTMC_def, ite_eq_right hω]

/-- For EVERY `ω`, the canonical uniformized CTMC starts at `ω.2 0` at time `t = 0`. -/
@[simp, grind =]
theorem uniformizedCTMC_zero {S : Type*} (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
    uniformizedCTMC 0 ω = ω.2 0 := by
  by_cases hω : GoodClock ω.1
  · rw [uniformizedCTMC_of_goodClock hω, renewalCountNat_zero_of_goodClock hω]
  · exact uniformizedCTMC_of_not_goodClock hω

private lemma eventually_uniformizedCTMC_eq_nhdsGE {S : Type*} (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
    ∀ᶠ s in 𝓝[≥] t, uniformizedCTMC s ω = uniformizedCTMC t ω := by
  by_cases hω : GoodClock ω.1
  · filter_upwards [TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE
      (fun k (u : ℕ → ℝ≥0) ↦ u k) t ω.1] with s hs
    simp [uniformizedCTMC_of_goodClock hω, hs]
  · exact Eventually.of_forall fun s ↦ by simp [uniformizedCTMC_of_not_goodClock hω]

private lemma exists_eventually_uniformizedCTMC_eq_nhdsLT {S : Type*} (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
    ∃ x : S, ∀ᶠ s in 𝓝[<] t, uniformizedCTMC s ω = x := by
  by_cases hω : GoodClock ω.1
  · by_cases ht : t = 0
    · refine ⟨ω.2 0, ?_⟩
      subst ht
      simp [nhdsWithin]
    · set T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k u ↦ u k
      set n := TauCeti.Probability.renewalCountNat T t ω.1 with hn_def
      have hle : TauCeti.Probability.arrival T n ω.1 ≤ t :=
        TauCeti.Probability.arrival_renewalCountNat_le hω.2 t
      have hlt : t < TauCeti.Probability.arrival T (n + 1) ω.1 :=
        TauCeti.Probability.lt_arrival_renewalCountNat_succ hω.2 t
      rcases lt_or_eq_of_le hle with hstrict | heq
      · refine ⟨ω.2 n, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hstrict] with s hs
        have hcount : TauCeti.Probability.renewalCountNat T s ω.1 = n :=
          (TauCeti.Probability.renewalCountNat_eq_iff hω.2).mpr ⟨hs.1.le, hs.2.trans hlt⟩
        rw [uniformizedCTMC_of_goodClock hω, hcount]
      · cases hm : n with
        | zero =>
          rw [hm, TauCeti.Probability.arrival_zero] at heq
          exact absurd heq.symm ht
        | succ m =>
          rw [hm] at heq
          refine ⟨ω.2 m, ?_⟩
          have hmlt : TauCeti.Probability.arrival T m ω.1 < t := by
            rw [← heq, TauCeti.Probability.arrival_succ]
            exact lt_add_of_pos_right _ (hω.1 m)
          filter_upwards [Ioo_mem_nhdsLT hmlt] with s hs
          have hcount : TauCeti.Probability.renewalCountNat T s ω.1 = m :=
            (TauCeti.Probability.renewalCountNat_eq_iff hω.2).mpr ⟨hs.1.le, heq.symm ▸ hs.2⟩
          rw [uniformizedCTMC_of_goodClock hω, hcount]
  · exact ⟨ω.2 0, Eventually.of_forall fun s ↦ uniformizedCTMC_of_not_goodClock hω⟩

/-- For any topological space `E` and any observable `φ : S → E`, every sample path
`t ↦ φ (uniformizedCTMC t ω)` is right-continuous on `ℝ≥0`. -/
theorem isRightContinuous_comp_uniformizedCTMC {S E : Type*} [TopologicalSpace E] (φ : S → E)
    (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
    IsRightContinuous (fun t : ℝ≥0 ↦ φ (uniformizedCTMC t ω)) := by
  intro t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_mono t Ioi_subset_Ici_self
    (eventually_uniformizedCTMC_eq_nhdsGE t ω)] with s hs
  exact congrArg φ hs.symm

/-- For any topological space `E` and any observable `φ : S → E`, every sample path
`t ↦ φ (uniformizedCTMC t ω)` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_comp_uniformizedCTMC {S E : Type*} [TopologicalSpace E] (φ : S → E)
    (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
    IsCadlag (fun t : ℝ≥0 ↦ φ (uniformizedCTMC t ω)) where
  isRightContinuous := isRightContinuous_comp_uniformizedCTMC φ ω
  tendsto_nhdsLT t := by
    obtain ⟨x, hx⟩ := exists_eventually_uniformizedCTMC_eq_nhdsLT t ω
    exact ⟨φ x, tendsto_const_nhds.congr' (hx.mono fun _ hs ↦ congrArg φ hs.symm)⟩

/-- Joint measurability of `(t, ω) ↦ uniformizedCTMC t ω` on `ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → S))`. -/
theorem measurable_uniformizedCTMC {S : Type*} [MeasurableSpace S] :
    Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → S)) ↦ uniformizedCTMC p.1 p.2) := by
  classical
  have hcount :
      Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) p.1 p.2) := by
    have harr (n : ℕ) :
        Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
          TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n p.2) :=
      (TauCeti.Probability.measurable_arrival (fun k ↦ measurable_pi_apply k) n).comp measurable_snd
    have hrc :
        Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
          TauCeti.Probability.renewalCount (fun k (u : ℕ → ℝ≥0) ↦ u k) p.1 p.2) := by
      simp only [TauCeti.Probability.renewalCount_def]
      refine Measurable.tsum fun n ↦
        Measurable.ite (measurableSet_le (harr (n + 1)) measurable_fst)
          measurable_const measurable_const
    have hgood :
        MeasurableSet {p : ℝ≥0 × (ℕ → ℝ≥0) |
          Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n p.2)
            atTop atTop} :=
      measurableSet_tendsto atTop harr
    have hfun :
        (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
          TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) p.1 p.2) =
        fun p ↦
          if Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n p.2)
              atTop atTop then
            ⌊(TauCeti.Probability.renewalCount (fun k (u : ℕ → ℝ≥0) ↦ u k) p.1 p.2).toReal⌋₊
          else 0 := by
      funext p
      exact TauCeti.Probability.renewalCountNat_def _ p.1 p.2
    rw [hfun]
    exact Measurable.ite hgood hrc.ennreal_toReal.nat_floor measurable_const
  have hset : MeasurableSet {p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → S)) | GoodClock p.2.1} :=
    measurableSet_goodClock.preimage (measurable_fst.comp measurable_snd)
  have heval : Measurable (fun q : (ℕ → S) × ℕ ↦ q.1 q.2) :=
    measurable_from_prod_countable_left fun n ↦ measurable_pi_apply n
  have hbranch :
      Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → S)) ↦
        p.2.2 (TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) p.1 p.2.1)) :=
    heval.comp ((measurable_snd.comp measurable_snd).prodMk
      (hcount.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
  have h0 : Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → S)) ↦ p.2.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
  have hfun : (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → S)) ↦ uniformizedCTMC p.1 p.2) =
      fun p ↦ if GoodClock p.2.1 then
        p.2.2 (TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) p.1 p.2.1)
      else p.2.2 0 := by
    funext p
    exact uniformizedCTMC_def p.1 p.2
  rw [hfun]
  exact Measurable.ite hset hbranch h0

/-- Fixed-time measurability of `ω ↦ uniformizedCTMC t ω`. -/
@[fun_prop]
theorem measurable_uniformizedCTMC_eval {S : Type*} [MeasurableSpace S] (t : ℝ≥0) :
    Measurable (uniformizedCTMC t (S := S)) :=
  measurable_uniformizedCTMC.comp (measurable_const.prodMk measurable_id)

section PathLaw

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Canonical product path law of the uniformized finite-state CTMC with Markov generator `Q` and
initial law `μ₀`: independent rate-`unifRate Q` exponential inter-arrival times paired with the
embedded discrete-time Markov chain `TauCeti.Probability.markovChainLaw`. -/
def uniformizedCTMCLaw (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (μ₀ : Measure S) :
    Measure ((ℕ → ℝ≥0) × (ℕ → S)) :=
  (expSeqLaw (unifRate Q)).prod
    (TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ))

/-- Definitional expansion of `ProbabilityTheory.uniformizedCTMCLaw`. -/
theorem uniformizedCTMCLaw_def (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (μ₀ : Measure S) :
    uniformizedCTMCLaw Q hQ μ₀ =
      (expSeqLaw (unifRate Q)).prod
        (TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ)) := rfl

instance isProbabilityMeasure_uniformizedCTMCLaw (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (uniformizedCTMCLaw Q hQ μ₀) := by
  have _ : IsProbabilityMeasure (expSeqLaw (unifRate Q)) :=
    isProbabilityMeasure_expSeqLaw (unifRate_pos hQ)
  rw [uniformizedCTMCLaw_def]
  infer_instance

/-- Canonical path law of the uniformized CTMC started deterministically at `x₀ : S`. -/
def uniformizedCTMCLawDirac (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (x₀ : S) :
    Measure ((ℕ → ℝ≥0) × (ℕ → S)) :=
  uniformizedCTMCLaw Q hQ (Measure.dirac x₀)

/-- Definitional expansion of `ProbabilityTheory.uniformizedCTMCLawDirac`. -/
theorem uniformizedCTMCLawDirac_def (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (x₀ : S) :
    uniformizedCTMCLawDirac Q hQ x₀ = uniformizedCTMCLaw Q hQ (Measure.dirac x₀) := rfl

instance isProbabilityMeasure_uniformizedCTMCLawDirac (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (x₀ : S) : IsProbabilityMeasure (uniformizedCTMCLawDirac Q hQ x₀) :=
  inferInstanceAs (IsProbabilityMeasure (uniformizedCTMCLaw Q hQ (Measure.dirac x₀)))

/-- Under `uniformizedCTMCLaw Q hQ μ₀`, almost every sample path has a `GoodClock` first coordinate.
-/
theorem ae_goodClock_uniformizedCTMCLaw (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (μ₀ : Measure S) :
    ∀ᵐ ω ∂uniformizedCTMCLaw Q hQ μ₀, GoodClock ω.1 := by
  have _ : IsProbabilityMeasure (expSeqLaw (unifRate Q)) :=
    isProbabilityMeasure_expSeqLaw (unifRate_pos hQ)
  rw [uniformizedCTMCLaw_def]
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_goodClock_expSeq (unifRate_pos hQ))

end PathLaw

end ClockAndPath

/-! ### 3. Exact matrix-exponential semigroup and Kolmogorov ODE -/

section SemigroupAndKolmogorov

private lemma integrable_comp_uniformizedCTMC {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {μ : Measure ((ℕ → ℝ≥0) × (ℕ → S))}
    [IsFiniteMeasure μ] (f : S → ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (uniformizedCTMC t ω)) μ := by
  have _ := Fintype.ofFinite S
  have hbdd : ∃ C, ∀ ω, ‖f (uniformizedCTMC t ω)‖ ≤ C := by
    by_cases hS : Nonempty S
    · exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖f x‖), fun ω ↦
        Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_univ (uniformizedCTMC t ω))⟩
    · exact ⟨0, fun ω ↦ False.elim (hS ⟨uniformizedCTMC t ω⟩)⟩
  obtain ⟨C, hC⟩ := hbdd
  have hmeas : Measurable (fun ω : (ℕ → ℝ≥0) × (ℕ → S) ↦ f (uniformizedCTMC t ω)) :=
    (Measurable.of_discrete (f := f)).comp (measurable_uniformizedCTMC_eval t)
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall hC)

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma integral_markovChainLaw_eval_uniformized (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (n : ℕ) (f : S → ℝ) :
    ∫ y, f (y n) ∂TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ) =
      ∫ x, ((Q.uniformizedChain (unifRate Q : ℝ) ^ n) *ᵥ f) x ∂μ₀ := by
  set κn : Kernel S S := (uniformizedMarkovKernel Q hQ) ^ n
  have h1 :
      ∫ y, f (y n) ∂TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ) =
        ∫ z, f z ∂κn ∘ₘ μ₀ := by
    rw [← Measure.markovChainLaw_map_eval μ₀ (uniformizedMarkovKernel Q hQ) n,
      integral_map (measurable_pi_apply n).aemeasurable
        (Measurable.of_discrete (f := f)).aestronglyMeasurable]
  rw [h1, Measure.comp_eq_comp_const_apply (κ := κn) (μ := μ₀)]
  have hint : Integrable f ((κn ∘ₖ Kernel.const Unit μ₀) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact Integrable.of_finite
  rw [Kernel.integral_comp hint, Kernel.const_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact integral_uniformizedMarkovKernel_pow Q hQ n f x

/-- Exact semigroup identity for the uniformized CTMC with arbitrary initial probability law `μ₀`:
`𝔼_{μ₀}[f(X_t)] = ∫ x, (exp (t • Q) *ᵥ f) x ∂μ₀`. -/
theorem integral_uniformizedCTMC_eq_integral_exp_smul_mulVec (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (t : ℝ≥0) (f : S → ℝ) :
    ∫ ω, f (uniformizedCTMC t ω) ∂uniformizedCTMCLaw Q hQ μ₀ =
      ∫ x, (NormedSpace.exp ((t : ℝ) • Q) *ᵥ f) x ∂μ₀ := by
  have hr : 0 < unifRate Q := unifRate_pos hQ
  have _ : IsProbabilityMeasure (expSeqLaw (unifRate Q)) := isProbabilityMeasure_expSeqLaw hr
  set Λ : ℝ≥0 := unifRate Q
  set P : Matrix S S ℝ := Q.uniformizedChain (Λ : ℝ)
  set N : (ℕ → ℝ≥0) → ℕ :=
    TauCeti.Probability.renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) t
  have hae : (fun ω : (ℕ → ℝ≥0) × (ℕ → S) ↦ f (uniformizedCTMC t ω)) =ᵐ[uniformizedCTMCLaw Q hQ μ₀]
      fun ω ↦ f (ω.2 (N ω.1)) := by
    filter_upwards [ae_goodClock_uniformizedCTMCLaw Q hQ μ₀] with ω hω
    rw [uniformizedCTMC_of_goodClock hω]
  rw [integral_congr_ae hae]
  have hint : Integrable (fun ω : (ℕ → ℝ≥0) × (ℕ → S) ↦ f (ω.2 (N ω.1)))
      (uniformizedCTMCLaw Q hQ μ₀) :=
    (integrable_comp_uniformizedCTMC f t).congr hae
  rw [uniformizedCTMCLaw_def, integral_prod _ hint]
  have hinner (w : ℕ → ℝ≥0) :
      ∫ y, f (y (N w)) ∂TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ) =
        ∫ x, ((P ^ (N w)) *ᵥ f) x ∂μ₀ :=
    integral_markovChainLaw_eval_uniformized Q hQ μ₀ (N w) f
  simp_rw [hinner]
  have hN_law : HasLaw N (poissonMeasure (Λ * t)) (expSeqLaw Λ) :=
    TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
      (iIndepFun_coord_expSeqLaw hr) (hasLaw_coord_coe_expSeqLaw hr) t
  have hg_comp :
      ∫ w, (∫ x, ((P ^ (N w)) *ᵥ f) x ∂μ₀) ∂expSeqLaw Λ =
        ∫ n, (∫ x, ((P ^ n) *ᵥ f) x ∂μ₀) ∂poissonMeasure (Λ * t) := by
    change ∫ w, ((fun n : ℕ ↦ ∫ x, ((P ^ n) *ᵥ f) x ∂μ₀) ∘ N) w ∂expSeqLaw Λ = _
    exact hN_law.integral_comp .of_discrete
  rw [hg_comp, integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hP_sum :
      HasSum (fun n : ℕ ↦
        (Real.exp (-((Λ : ℝ) * (t : ℝ))) * (((Λ : ℝ) * (t : ℝ)) ^ n / (n.factorial : ℝ))) •
          (P ^ n))
        (NormedSpace.exp ((t : ℝ) • Q)) :=
    Matrix.hasSum_exp_smul_uniformizedChain Q (NNReal.coe_pos.mpr hr).ne' (t : ℝ)
  let Φ : Matrix S S ℝ →+ ℝ :=
    ⟨⟨fun A ↦ ∫ x, (A *ᵥ f) x ∂μ₀, by simp⟩,
      fun A B ↦ by
        simp only [Matrix.add_mulVec, Pi.add_apply]
        exact integral_add Integrable.of_finite Integrable.of_finite⟩
  have hΦ_cont : Continuous Φ := by
    have heq : (Φ : Matrix S S ℝ → ℝ) = fun A ↦ ∑ x : S, μ₀.real {x} * (A *ᵥ f) x := by
      funext A
      change ∫ x, (A *ᵥ f) x ∂μ₀ = _
      rw [integral_fintype Integrable.of_finite]
      simp [smul_eq_mul]
    rw [heq]
    refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun y _ ↦ (continuous_apply_apply x y).mul continuous_const
  have hsum := hP_sum.map Φ hΦ_cont
  have hterm (n : ℕ) :
      Real.exp (-((Λ * t : ℝ≥0) : ℝ)) * ((Λ * t : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) *
          (∫ x, ((P ^ n) *ᵥ f) x ∂μ₀) =
        Φ ((Real.exp (-((Λ : ℝ) * (t : ℝ))) * (((Λ : ℝ) * (t : ℝ)) ^ n / (n.factorial : ℝ))) •
          (P ^ n)) := by
    change _ = ∫ x, (((Real.exp (-((Λ : ℝ) * (t : ℝ))) *
      (((Λ : ℝ) * (t : ℝ)) ^ n / (n.factorial : ℝ))) • (P ^ n)) *ᵥ f) x ∂μ₀
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, integral_const_mul, NNReal.coe_mul]
    ring
  simp_rw [hterm]
  exact hsum.tsum_eq

/-- Exact semigroup identity for the uniformized CTMC started deterministically at `x₀ : S`:
`𝔼_{x₀}[f(X_t)] = (exp (t • Q) *ᵥ f) x₀`. -/
theorem integral_uniformizedCTMC_eq_exp_smul_mulVec (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (x₀ : S) (t : ℝ≥0) (f : S → ℝ) :
    ∫ ω, f (uniformizedCTMC t ω) ∂uniformizedCTMCLawDirac Q hQ x₀ =
      (NormedSpace.exp ((t : ℝ) • Q) *ᵥ f) x₀ := by
  rw [uniformizedCTMCLawDirac_def, integral_uniformizedCTMC_eq_integral_exp_smul_mulVec,
    integral_dirac]

private lemma hasDerivAt_integral_exp_smul_mulVec (Q : Matrix S S ℝ) (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] (f : S → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ x, (NormedSpace.exp (u • Q) *ᵥ f) x ∂μ₀)
      (∫ x, (NormedSpace.exp (t • Q) *ᵥ (Q *ᵥ f)) x ∂μ₀) t := by
  have heq (u : ℝ) :
      ∫ x, (NormedSpace.exp (u • Q) *ᵥ f) x ∂μ₀ =
        ∑ x : S, μ₀.real {x} * ∑ y : S, NormedSpace.exp (u • Q) x y * f y := by
    rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul, Matrix.mulVec, dotProduct]
  have heq_deriv :
      ∫ x, (NormedSpace.exp (t • Q) *ᵥ (Q *ᵥ f)) x ∂μ₀ =
        ∑ x : S, μ₀.real {x} * ∑ y : S, (NormedSpace.exp (t • Q) * Q) x y * f y := by
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, Matrix.mulVec_mulVec]
    rfl
  simp_rw [heq]
  rw [heq_deriv]
  refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.const_mul (μ₀.real {x}) ?_
  refine HasDerivAt.fun_sum fun y _ ↦ ?_
  have hentry :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) x y) ((NormedSpace.exp (t • Q) * Q) x y) t :=
    HasFDerivAtFilter.of_isLittleOTVS
      ((((Matrix.hasDerivAt_exp_smul Q t).isLittleOTVS).proj x).proj y)
  exact hentry.mul_const (f y)

/-- Forward Kolmogorov derivative on `[0, ∞)` of `t ↦ 𝔼_{μ₀}[f(X_{t₊})]`. -/
theorem hasDerivWithinAt_integral_uniformizedCTMC (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (f : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ ∫ ω, f (uniformizedCTMC u.toNNReal ω) ∂uniformizedCTMCLaw Q hQ μ₀)
      (∫ ω, (Q *ᵥ f) (uniformizedCTMC t.toNNReal ω) ∂uniformizedCTMCLaw Q hQ μ₀)
      (Ici (0 : ℝ)) t := by
  have hd :
      HasDerivWithinAt (fun u : ℝ ↦ ∫ x, (NormedSpace.exp (u • Q) *ᵥ f) x ∂μ₀)
        (∫ x, (NormedSpace.exp (t • Q) *ᵥ (Q *ᵥ f)) x ∂μ₀) (Ici (0 : ℝ)) t :=
    (hasDerivAt_integral_exp_smul_mulVec Q μ₀ f t).hasDerivWithinAt
  have hval :
      ∫ ω, (Q *ᵥ f) (uniformizedCTMC t.toNNReal ω) ∂uniformizedCTMCLaw Q hQ μ₀ =
        ∫ x, (NormedSpace.exp (t • Q) *ᵥ (Q *ᵥ f)) x ∂μ₀ := by
    rw [integral_uniformizedCTMC_eq_integral_exp_smul_mulVec, Real.coe_toNNReal t ht]
  rw [hval]
  refine hd.congr (fun u hu ↦ ?_) ?_
  · rw [integral_uniformizedCTMC_eq_integral_exp_smul_mulVec, Real.coe_toNNReal u hu]
  · rw [integral_uniformizedCTMC_eq_integral_exp_smul_mulVec, Real.coe_toNNReal t ht]

/-- Forward Kolmogorov derivative at every strictly positive time `0 < t`. -/
theorem hasDerivAt_integral_uniformizedCTMC (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (f : S → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ ω, f (uniformizedCTMC u.toNNReal ω) ∂uniformizedCTMCLaw Q hQ μ₀)
      (∫ ω, (Q *ᵥ f) (uniformizedCTMC t.toNNReal ω) ∂uniformizedCTMCLaw Q hQ μ₀) t :=
  (hasDerivWithinAt_integral_uniformizedCTMC Q hQ μ₀ f ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Continuity on `[0, ∞)` of `t ↦ 𝔼_{μ₀}[f(X_{t₊})]`. -/
theorem continuousOn_integral_uniformizedCTMC (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (f : S → ℝ) :
    ContinuousOn
      (fun u : ℝ ↦ ∫ ω, f (uniformizedCTMC u.toNNReal ω) ∂uniformizedCTMCLaw Q hQ μ₀)
      (Ici (0 : ℝ)) :=
  fun _ ht ↦ (hasDerivWithinAt_integral_uniformizedCTMC Q hQ μ₀ f ht).continuousWithinAt

end SemigroupAndKolmogorov

/-! ### 4. Markov property, Dynkin martingale identity, and harmonic second moment -/

section MarkovAndDynkin

private lemma norm_prod_bound_of_finite {S : Type*} [Finite S] {m : ℕ} (hs : Fin m → S → ℝ) :
    ∃ C ≥ 0, ∀ (xs : Fin m → S), ‖∏ i : Fin m, hs i (xs i)‖ ≤ C := by
  have _ := Fintype.ofFinite S
  by_cases hS : Nonempty S
  · set M : Fin m → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖hs i x‖)
    have hM0 (i : Fin m) : 0 ≤ M i := by
      obtain ⟨x₀⟩ := hS
      exact (norm_nonneg (hs i x₀)).trans
        (Finset.le_sup' (fun x ↦ ‖hs i x‖) (Finset.mem_univ x₀))
    refine ⟨∏ i : Fin m, M i, Finset.prod_nonneg fun i _ ↦ hM0 i, fun xs ↦ ?_⟩
    rw [norm_prod]
    have hprod_le : ∀ s : Finset (Fin m),
        ∏ i ∈ s, ‖hs i (xs i)‖ ≤ ∏ i ∈ s, M i := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (Finset.le_sup' (fun x ↦ ‖hs a x‖) (Finset.mem_univ (xs a))) ih
          (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) (hM0 a)
    exact hprod_le Finset.univ
  · by_cases hm : m = 0
    · subst hm; exact ⟨1, zero_le_one, fun _ ↦ by simp⟩
    · exact ⟨0, le_rfl, fun xs ↦ False.elim (hS ⟨xs ⟨0, Nat.pos_of_ne_zero hm⟩⟩)⟩

private lemma integrable_prod_past_uniformizedCTMC {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {μ : Measure ((ℕ → ℝ≥0) × (ℕ → S))}
    [IsFiniteMeasure μ] {m : ℕ} (ts : Fin m → ℝ≥0) (hs : Fin m → S → ℝ) (g : S → ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)) *
      g (uniformizedCTMC t ω)) μ := by
  have _ := Fintype.ofFinite S
  have hm : Measurable (fun ω ↦ (∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)) *
      g (uniformizedCTMC t ω)) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (Measurable.of_discrete (f := hs i)).comp (measurable_uniformizedCTMC_eval (ts i))).mul
      ((Measurable.of_discrete (f := g)).comp (measurable_uniformizedCTMC_eval t))
  obtain ⟨C, hC0, hC⟩ := norm_prod_bound_of_finite hs
  by_cases hS : Nonempty S
  · set Mg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖g x‖)
    refine Integrable.of_bound hm.aestronglyMeasurable (C * Mg) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hC (fun i ↦ uniformizedCTMC (ts i) ω))
      (Finset.le_sup' (fun x ↦ ‖g x‖) (Finset.mem_univ _)) (norm_nonneg _) hC0
  · exact Integrable.of_bound hm.aestronglyMeasurable 0
      (Eventually.of_forall fun ω ↦ False.elim (hS ⟨uniformizedCTMC t ω⟩))

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma integral_markovChainLaw_past_mul_shift (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (n k : ℕ) (G : (Fin (n + 1) → S) → ℝ) (f : S → ℝ) :
    ∫ y, G (fun j : Fin (n + 1) ↦ y j.val) * f (y (n + k))
        ∂TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ) =
      ∫ y, G (fun j : Fin (n + 1) ↦ y j.val) *
          ((Q.uniformizedChain (unifRate Q : ℝ) ^ k) *ᵥ f) (y n)
        ∂TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ) := by
  set κ := uniformizedMarkovKernel Q hQ
  set P := TauCeti.Probability.markovChainLaw μ₀ κ
  have hpre : Measurable (fun y : ℕ → S ↦ fun j : Fin (n + 1) ↦ y j.val) := by fun_prop
  have hpair :
      Measurable (fun y : ℕ → S ↦
        ((fun j : Fin (n + 1) ↦ y j.val), (TauCeti.Probability.shift S)^[n] y)) :=
    hpre.prodMk (TauCeti.Probability.measurable_shift_iterate n)
  set F : (Fin (n + 1) → S) × (ℕ → S) → ℝ := fun p ↦ G p.1 * f (p.2 k)
  have hF_meas : Measurable F :=
    ((Measurable.of_discrete (f := G)).comp measurable_fst).mul
      ((Measurable.of_discrete (f := f)).comp ((measurable_pi_apply k).comp measurable_snd))
  have hF_bdd : ∃ C, ∀ p, ‖F p‖ ≤ C := by
    by_cases hS : Nonempty S
    · set MG := Finset.univ.sup' Finset.univ_nonempty (fun u : Fin (n + 1) → S ↦ ‖G u‖)
      set Mf := Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ ‖f x‖)
      refine ⟨MG * Mf, fun p ↦ ?_⟩
      rw [norm_mul]
      exact mul_le_mul
        (Finset.le_sup' (fun u : Fin (n + 1) → S ↦ ‖G u‖) (Finset.mem_univ p.1))
        (Finset.le_sup' (fun x : S ↦ ‖f x‖) (Finset.mem_univ (p.2 k)))
        (norm_nonneg _)
        (le_trans (norm_nonneg _) (Finset.le_sup' (fun u : Fin (n + 1) → S ↦ ‖G u‖)
          (Finset.mem_univ p.1)))
    · exact ⟨0, fun p ↦ False.elim (hS ⟨p.2 k⟩)⟩
  have hshift_eval (y : ℕ → S) :
      G (fun j : Fin (n + 1) ↦ y j.val) * f (y (n + k)) =
        F ((fun j : Fin (n + 1) ↦ y j.val), (TauCeti.Probability.shift S)^[n] y) := by
    simp [F, TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
  simp_rw [hshift_eval]
  rw [← integral_map hpair.aemeasurable hF_meas.aestronglyMeasurable,
    Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd μ₀ κ n]
  obtain ⟨C, hC⟩ := hF_bdd
  have hF_int : Integrable F
      ((P.map fun y (j : Fin (n + 1)) ↦ y j.val) ⊗ₘ
        κ.markovChainKernel.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
          (measurable_pi_apply _)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [Measure.integral_compProd hF_int]
  have hinner (u : Fin (n + 1) → S) :
      ∫ z, F (u, z)
          ∂(κ.markovChainKernel.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
            (measurable_pi_apply _)) u =
        G u * ((Q.uniformizedChain (unifRate Q : ℝ) ^ k) *ᵥ f) (u (Fin.last n)) := by
    simp only [F, Kernel.comap_apply, Kernel.markovChainKernel_apply, integral_const_mul]
    congr 1
    rw [integral_markovChainLaw_eval_uniformized Q hQ (Measure.dirac (u (Fin.last n))) k f,
      integral_dirac]
  simp_rw [hinner]
  rw [integral_map hpre.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rfl

/-- **Markov property for finite past products**: for any `m` past times `ts i ≤ s ≤ t`,
past observables `hs`, and future observable `f`,
`𝔼[(∏ i, hs i (X_{ts i})) * f(X_t)] = 𝔼[(∏ i, hs i (X_{ts i})) * (exp ((t - s) • Q) *ᵥ f)(X_s)]`.
-/
theorem integral_mul_uniformizedCTMC_eq_exp_smul (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    {m : ℕ} (ts : Fin m → ℝ≥0) {s t : ℝ≥0} (hts : ∀ i, ts i ≤ s) (hst : s ≤ t)
    (hs : Fin m → S → ℝ) (f : S → ℝ) :
    ∫ ω, (∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)) * f (uniformizedCTMC t ω)
        ∂uniformizedCTMCLaw Q hQ μ₀ =
      ∫ ω, (∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)) *
          (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) (uniformizedCTMC s ω)
        ∂uniformizedCTMCLaw Q hQ μ₀ := by
  have hr : 0 < unifRate Q := unifRate_pos hQ
  set Λ : ℝ≥0 := unifRate Q
  have _ : IsProbabilityMeasure (expSeqLaw Λ) := isProbabilityMeasure_expSeqLaw hr
  set P_mat : Matrix S S ℝ := Q.uniformizedChain (Λ : ℝ)
  set T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k u ↦ u k
  set N : ℝ≥0 → (ℕ → ℝ≥0) → ℕ := fun u w ↦ TauCeti.Probability.renewalCountNat T u w
  set Δ : ℝ≥0 := t - s
  have ht_eq : s + Δ = t := add_tsub_cancel_of_le hst
  have hΔ_coe : (Δ : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  set M_law := TauCeti.Probability.markovChainLaw μ₀ (uniformizedMarkovKernel Q hQ)
  obtain ⟨CZ, hCZ0, hCZ⟩ := norm_prod_bound_of_finite hs
  have haeL :
      (fun ω : (ℕ → ℝ≥0) × (ℕ → S) ↦
        (∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)) * f (uniformizedCTMC t ω)) =ᵐ[
          uniformizedCTMCLaw Q hQ μ₀]
      fun ω ↦ (∏ i : Fin m, hs i (ω.2 (N (ts i) ω.1))) * f (ω.2 (N t ω.1)) := by
    filter_upwards [ae_goodClock_uniformizedCTMCLaw Q hQ μ₀] with ω hω
    simp [uniformizedCTMC_of_goodClock hω, N, T]
  have haeR :
      (fun ω : (ℕ → ℝ≥0) × (ℕ → S) ↦
        (∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)) *
          (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) (uniformizedCTMC s ω)) =ᵐ[
          uniformizedCTMCLaw Q hQ μ₀]
      fun ω ↦ (∏ i : Fin m, hs i (ω.2 (N (ts i) ω.1))) *
        (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) (ω.2 (N s ω.1)) := by
    filter_upwards [ae_goodClock_uniformizedCTMCLaw Q hQ μ₀] with ω hω
    simp [uniformizedCTMC_of_goodClock hω, N, T]
  rw [integral_congr_ae haeL, integral_congr_ae haeR]
  have hintL : Integrable (fun ω : (ℕ → ℝ≥0) × (ℕ → S) ↦
      (∏ i : Fin m, hs i (ω.2 (N (ts i) ω.1))) * f (ω.2 (N t ω.1)))
      (uniformizedCTMCLaw Q hQ μ₀) :=
    (integrable_prod_past_uniformizedCTMC ts hs f t).congr haeL
  have hintR : Integrable (fun ω : (ℕ → ℝ≥0) × (ℕ → S) ↦
      (∏ i : Fin m, hs i (ω.2 (N (ts i) ω.1))) *
        (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) (ω.2 (N s ω.1)))
      (uniformizedCTMCLaw Q hQ μ₀) :=
    (integrable_prod_past_uniformizedCTMC ts hs
      (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) s).congr haeR
  rw [uniformizedCTMCLaw_def, integral_prod _ hintL, integral_prod _ hintR]
  have hinner_L (w : ℕ → ℝ≥0) :
      ∫ y, (∏ i : Fin m, hs i (y (N (ts i) w))) * f (y (N t w)) ∂M_law =
        ∫ y, (∏ i : Fin m, hs i (y (N (ts i) w))) *
            ((P_mat ^ (N t w - N s w)) *ᵥ f) (y (N s w)) ∂M_law := by
    set n := N s w
    set k := N t w - N s w
    have hle_i (i : Fin m) : N (ts i) w ≤ n :=
      TauCeti.Probability.monotone_renewalCountNat T w (hts i)
    have hle_st : n ≤ N t w :=
      TauCeti.Probability.monotone_renewalCountNat T w hst
    have hnt : N t w = n + k := (Nat.add_sub_of_le hle_st).symm
    let G : (Fin (n + 1) → S) → ℝ := fun u ↦
      ∏ i : Fin m, hs i (u ⟨N (ts i) w, Nat.lt_succ_of_le (hle_i i)⟩)
    have hG (y : ℕ → S) :
        G (fun j : Fin (n + 1) ↦ y j.val) = ∏ i : Fin m, hs i (y (N (ts i) w)) := rfl
    rw [hnt]
    simpa only [hG] using integral_markovChainLaw_past_mul_shift Q hQ μ₀ n k G f
  rw [integral_congr_ae (Eventually.of_forall hinner_L)]
  set K : (ℕ → ℝ≥0) → ℕ := fun w ↦ N (s + Δ) w - N s w
  set H : (ℕ → ℝ≥0) → (Iic s → ℕ) := fun w u ↦ N u.val w
  have hH_meas : Measurable H :=
    measurable_pi_iff.2 fun u ↦
      TauCeti.Probability.measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) u.val
  have hK_meas : Measurable K :=
    (TauCeti.Probability.measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) (s + Δ)).sub
      (TauCeti.Probability.measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) s)
  have hindep_KH : IndepFun K H (expSeqLaw Λ) := by
    have hfut := TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      (fun k ↦ measurable_pi_apply k) (iIndepFun_coord_expSeqLaw hr)
      (hasLaw_coord_coe_expSeqLaw hr) s
    exact hfut.comp (measurable_pi_apply Δ) measurable_id
  have hK_law : HasLaw K (poissonMeasure (Λ * Δ)) (expSeqLaw Λ) :=
    TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure
      (fun k ↦ measurable_pi_apply k) (iIndepFun_coord_expSeqLaw hr)
      (hasLaw_coord_coe_expSeqLaw hr) s Δ
  let pastCoeff (x : S) (h : Iic s → ℕ) : ℝ :=
    ∫ y, (if y (h ⟨s, le_rfl⟩) = x then ∏ i : Fin m, hs i (y (h ⟨ts i, hts i⟩)) else 0) ∂M_law
  have hpast_meas (x : S) : Measurable (pastCoeff x) := by
    let idx (h : Iic s → ℕ) : Fin (m + 1) → ℕ :=
      Fin.cases (h ⟨s, le_rfl⟩) (fun i ↦ h ⟨ts i, hts i⟩)
    have hidx : Measurable idx :=
      measurable_pi_iff.2 (Fin.cases (measurable_pi_apply _) (fun i ↦ measurable_pi_apply _))
    let ψ (v : Fin (m + 1) → ℕ) : ℝ :=
      ∫ y, (if y (v 0) = x then ∏ i : Fin m, hs i (y (v i.succ)) else 0) ∂M_law
    have hcomp : pastCoeff x = ψ ∘ idx := by
      funext h
      simp only [pastCoeff, ψ, idx, Function.comp_apply, Fin.cases_zero, Fin.cases_succ]
      rfl
    rw [hcomp]
    exact (Measurable.of_discrete (f := ψ)).comp hidx
  have hpast_bdd (x : S) (h : Iic s → ℕ) : ‖pastCoeff x h‖ ≤ CZ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const CZ) (Eventually.of_forall fun y ↦ ?_)).trans ?_
    · dsimp only
      split_ifs
      · exact hCZ (fun i ↦ y (h ⟨ts i, hts i⟩))
      · rw [norm_zero]; exact hCZ0
    · simp
  have hsplit (w : ℕ → ℝ≥0) (g : S → ℝ) :
      ∫ y, (∏ i : Fin m, hs i (y (N (ts i) w))) * g (y (N s w)) ∂M_law =
        ∑ x : S, pastCoeff x (H w) * g x := by
    have hpt (y : ℕ → S) :
        (∏ i : Fin m, hs i (y (N (ts i) w))) * g (y (N s w)) =
          ∑ x : S, (if y (N s w) = x then ∏ i : Fin m, hs i (y (N (ts i) w)) else 0) * g x := by
      rw [Finset.sum_eq_single (y (N s w)) (fun x _ hx ↦ by simp [Ne.symm hx])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp
    simp_rw [hpt]
    have hint_term (x : S) :
        Integrable (fun y : ℕ → S ↦
          (if y (N s w) = x then ∏ i : Fin m, hs i (y (N (ts i) w)) else 0) * g x) M_law := by
      have hm_y : Measurable (fun y : ℕ → S ↦
          (if y (N s w) = x then ∏ i : Fin m, hs i (y (N (ts i) w)) else 0) * g x) :=
        (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (Measurable.of_discrete (f := hs i)).comp (measurable_pi_apply _))
          measurable_const).mul measurable_const
      refine Integrable.of_bound hm_y.aestronglyMeasurable (CZ * ‖g x‖)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      split_ifs
      · exact hCZ (fun i ↦ y (N (ts i) w))
      · rw [norm_zero]; exact hCZ0
    rw [integral_finsetSum _ fun x _ ↦ hint_term x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_mul_const]
  have hL_split :
      (fun w : ℕ → ℝ≥0 ↦
        ∫ y, (∏ i : Fin m, hs i (y (N (ts i) w))) *
          ((P_mat ^ (N t w - N s w)) *ᵥ f) (y (N s w)) ∂M_law) =
      fun w ↦ ∑ x : S, pastCoeff x (H w) * ((P_mat ^ (K w)) *ᵥ f) x := by
    funext w
    rw [← ht_eq]
    exact hsplit w ((P_mat ^ (K w)) *ᵥ f)
  have hR_split :
      (fun w : ℕ → ℝ≥0 ↦
        ∫ y, (∏ i : Fin m, hs i (y (N (ts i) w))) *
          (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) (y (N s w)) ∂M_law) =
      fun w ↦ ∑ x : S, pastCoeff x (H w) *
        (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) x := by
    funext w
    exact hsplit w (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f)
  change (∫ w, (∫ y, (∏ i : Fin m, hs i (y (N (ts i) w))) *
      ((P_mat ^ (N t w - N s w)) *ᵥ f) (y (N s w)) ∂M_law) ∂expSeqLaw Λ) =
    ∫ w, (∫ y, (∏ i : Fin m, hs i (y (N (ts i) w))) *
      (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) *ᵥ f) (y (N s w)) ∂M_law) ∂expSeqLaw Λ
  rw [hL_split, hR_split]
  have hint_coeff (x : S) : Integrable (fun w ↦ pastCoeff x (H w)) (expSeqLaw Λ) :=
    Integrable.of_bound ((hpast_meas x).comp hH_meas).aestronglyMeasurable CZ
      (Eventually.of_forall fun w ↦ hpast_bdd x (H w))
  have hint_fut (x : S) :
      Integrable (fun w ↦ ((P_mat ^ (K w)) *ᵥ f) x) (expSeqLaw Λ) := by
    have hm_fut : Measurable (fun w ↦ ((P_mat ^ (K w)) *ᵥ f) x) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ ((P_mat ^ k) *ᵥ f) x)).comp hK_meas
    refine Integrable.of_bound hm_fut.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun w ↦ ?_)
    have hst_pow := Matrix.isStochasticMatrix_uniformizedChain_pow hQ
      (NNReal.coe_pos.mpr hr) (departureRate_le_unifRate hQ) (K w)
    exact (norm_le_pi_norm ((P_mat ^ (K w)) *ᵥ f) x).trans
      (Matrix.norm_mulVec_le_of_isStochasticMatrix hst_pow f)
  have hint_prod_x (x : S) :
      Integrable (fun w ↦ pastCoeff x (H w) * ((P_mat ^ (K w)) *ᵥ f) x) (expSeqLaw Λ) :=
    (hint_fut x).bdd_mul ((hpast_meas x).comp hH_meas).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ hpast_bdd x (H w))
  rw [integral_finsetSum _ fun x _ ↦ hint_prod_x x,
    integral_finsetSum _ fun x _ ↦ (hint_coeff x).mul_const _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hindep_x : IndepFun (fun w ↦ pastCoeff x (H w)) (fun w ↦ ((P_mat ^ (K w)) *ᵥ f) x)
      (expSeqLaw Λ) :=
    hindep_KH.symm.comp (hpast_meas x)
      (Measurable.of_discrete (f := fun k : ℕ ↦ ((P_mat ^ k) *ᵥ f) x))
  rw [hindep_x.integral_fun_mul_eq_mul_integral
    ((hpast_meas x).comp hH_meas).aestronglyMeasurable
    ((Measurable.of_discrete (f := fun k : ℕ ↦ ((P_mat ^ k) *ᵥ f) x)).comp
      hK_meas).aestronglyMeasurable,
    integral_mul_const]
  congr 1
  have hK_int :
      ∫ w, ((P_mat ^ (K w)) *ᵥ f) x ∂expSeqLaw Λ =
        ∫ k, ((P_mat ^ k) *ᵥ f) x ∂poissonMeasure (Λ * Δ) := by
    change ∫ w, ((fun k : ℕ ↦ ((P_mat ^ k) *ᵥ f) x) ∘ K) w ∂expSeqLaw Λ = _
    exact hK_law.integral_comp .of_discrete
  rw [hK_int, integral_poissonMeasure]
  simp only [smul_eq_mul]
  let Φ : Matrix S S ℝ →+ ℝ :=
    ⟨⟨fun A ↦ (A *ᵥ f) x, by simp⟩, fun A B ↦ by simp [Matrix.add_mulVec]⟩
  have hΦ_cont : Continuous Φ := by
    change Continuous fun A : Matrix S S ℝ ↦ ∑ y : S, A x y * f y
    exact continuous_finsetSum _ fun y _ ↦ (continuous_apply_apply x y).mul continuous_const
  have hsum := (Matrix.hasSum_exp_smul_uniformizedChain Q (NNReal.coe_pos.mpr hr).ne'
    (Δ : ℝ)).map Φ hΦ_cont
  have hterm (k : ℕ) :
      Real.exp (-((Λ * Δ : ℝ≥0) : ℝ)) * ((Λ * Δ : ℝ≥0) : ℝ) ^ k / (k.factorial : ℝ) *
          ((P_mat ^ k) *ᵥ f) x =
        Φ ((Real.exp (-((Λ : ℝ) * (Δ : ℝ))) * (((Λ : ℝ) * (Δ : ℝ)) ^ k / (k.factorial : ℝ))) •
          (P_mat ^ k)) := by
    change _ = (((Real.exp (-((Λ : ℝ) * (Δ : ℝ))) *
      (((Λ : ℝ) * (Δ : ℝ)) ^ k / (k.factorial : ℝ))) • (P_mat ^ k)) *ᵥ f) x
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  simp_rw [hterm]
  rw [← hΔ_coe]
  exact hsum.tsum_eq

/-- **Dynkin martingale identity for finite past products**: for any `m` past times `ts i ≤ s ≤ t`,
past observables `hs`, and test observable `f`,
`𝔼[(∏ i, hs i (X_{ts i})) * (f(X_t) - f(X_s) - ∫ u in s..t, (Q *ᵥ f)(X_u))] = 0`. -/
theorem integral_mul_dynkin_uniformizedCTMC_eq_zero (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    {m : ℕ} (ts : Fin m → ℝ≥0) {s t : ℝ≥0} (hts : ∀ i, ts i ≤ s) (hst : s ≤ t)
    (hs : Fin m → S → ℝ) (f : S → ℝ) :
    ∫ ω, (∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)) *
        (f (uniformizedCTMC t ω) - f (uniformizedCTMC s ω) -
          ∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω))
        ∂uniformizedCTMCLaw Q hQ μ₀ = 0 := by
  set P := uniformizedCTMCLaw Q hQ μ₀
  set Z : ((ℕ → ℝ≥0) × (ℕ → S)) → ℝ := fun ω ↦ ∏ i : Fin m, hs i (uniformizedCTMC (ts i) ω)
  have hZ_meas : Measurable Z :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (Measurable.of_discrete (f := hs i)).comp (measurable_uniformizedCTMC_eval (ts i))
  obtain ⟨CZ, hCZ0, hCZ_raw⟩ := norm_prod_bound_of_finite hs
  have hCZ (ω : (ℕ → ℝ≥0) × (ℕ → S)) : ‖Z ω‖ ≤ CZ :=
    hCZ_raw (fun i ↦ uniformizedCTMC (ts i) ω)
  have hQf_bdd : ∃ CQ ≥ 0, ∀ x : S, ‖(Q *ᵥ f) x‖ ≤ CQ := by
    by_cases hS : Nonempty S
    · obtain ⟨x₀⟩ := hS
      have _ : Nonempty S := ⟨x₀⟩
      refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖(Q *ᵥ f) x‖),
        (norm_nonneg _).trans (Finset.le_sup' (fun y ↦ ‖(Q *ᵥ f) y‖) (Finset.mem_univ x₀)),
        fun x ↦ Finset.le_sup' (fun y ↦ ‖(Q *ᵥ f) y‖) (Finset.mem_univ x)⟩
    · exact ⟨0, le_rfl, fun x ↦ False.elim (hS ⟨x⟩)⟩
  have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hjoint_meas :
      Measurable (fun p : ℝ × ((ℕ → ℝ≥0) × (ℕ → S)) ↦
        Z p.2 * (Q *ᵥ f) (uniformizedCTMC p.1.toNNReal p.2)) :=
    (hZ_meas.comp measurable_snd).mul
      ((Measurable.of_discrete (f := Q *ᵥ f)).comp
        (measurable_uniformizedCTMC.comp
          ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)))
  have hjoint_int :
      Integrable (fun p : ℝ × ((ℕ → ℝ≥0) × (ℕ → S)) ↦
          Z p.2 * (Q *ᵥ f) (uniformizedCTMC p.1.toNNReal p.2))
        ((volume.restrict (Ioc (s : ℝ) (t : ℝ))).prod P) := by
    obtain ⟨CQ, _, hCQ⟩ := hQf_bdd
    have _ : IsFiniteMeasure (volume.restrict (Ioc (s : ℝ) (t : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hjoint_meas.aestronglyMeasurable (CZ * CQ)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hCZ p.2) (hCQ _) (norm_nonneg _) hCZ0
  have hint_int_part :
      Integrable (fun ω ↦ Z ω *
        (∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω))) P := by
    have hEq (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
        Z ω * (∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω)) =
          ∫ u in Ioc (s : ℝ) (t : ℝ), Z ω * (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω) := by
      rw [intervalIntegral.integral_of_le hstR, ← integral_const_mul]
    simp_rw [hEq]
    exact hjoint_int.integral_prod_right
  have hfubini :
      ∫ ω, Z ω * (∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω)) ∂P =
        ∫ u in (s : ℝ)..(t : ℝ), ∫ ω, Z ω * (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω) ∂P := by
    have hL (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
        Z ω * (∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω)) =
          ∫ u, Z ω * (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω)
            ∂volume.restrict (Ioc (s : ℝ) (t : ℝ)) := by
      rw [intervalIntegral.integral_of_le hstR, ← integral_const_mul]
    simp_rw [hL]
    rw [← integral_prod_symm _ hjoint_int, integral_prod _ hjoint_int,
      intervalIntegral.integral_of_le hstR]
  have hint_t : Integrable (fun ω ↦ Z ω * f (uniformizedCTMC t ω)) P :=
    integrable_prod_past_uniformizedCTMC ts hs f t
  have hint_s : Integrable (fun ω ↦ Z ω * f (uniformizedCTMC s ω)) P :=
    integrable_prod_past_uniformizedCTMC ts hs f s
  have hsplit_sub :
      (fun ω ↦ Z ω * (f (uniformizedCTMC t ω) - f (uniformizedCTMC s ω) -
        ∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω))) =
      fun ω ↦ (Z ω * f (uniformizedCTMC t ω) - Z ω * f (uniformizedCTMC s ω)) -
        Z ω * (∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω)) := by
    funext ω; ring
  have hsub_int :
      ∫ ω, ((Z ω * f (uniformizedCTMC t ω) - Z ω * f (uniformizedCTMC s ω)) -
        Z ω * (∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω))) ∂P =
      (∫ ω, Z ω * f (uniformizedCTMC t ω) ∂P - ∫ ω, Z ω * f (uniformizedCTMC s ω) ∂P) -
        ∫ ω, Z ω * (∫ u in (s : ℝ)..(t : ℝ), (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω)) ∂P := by
    have h1 := integral_sub (hint_t.sub hint_s) hint_int_part
    have h2 := integral_sub hint_t hint_s
    dsimp only [Pi.sub_apply] at h1
    linarith
  rw [hsplit_sub, hsub_int, hfubini]
  have hmarkov_u (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      ∫ ω, Z ω * (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω) ∂P =
        ∫ ω, Z ω *
          ((NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) *ᵥ f) (uniformizedCTMC s ω) ∂P := by
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u (le_trans s.coe_nonneg hu.1)]
      exact hu.1
    have h := integral_mul_uniformizedCTMC_eq_exp_smul Q hQ μ₀ ts hts hsu hs (Q *ᵥ f)
    rw [Real.coe_toNNReal u (le_trans s.coe_nonneg hu.1)] at h
    simpa only [Matrix.mulVec_mulVec] using h
  have hint_u_eq :
      ∫ u in (s : ℝ)..(t : ℝ), ∫ ω, Z ω * (Q *ᵥ f) (uniformizedCTMC u.toNNReal ω) ∂P =
        ∫ u in (s : ℝ)..(t : ℝ),
          ∫ ω, Z ω *
            ((NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) *ᵥ f) (uniformizedCTMC s ω) ∂P := by
    refine intervalIntegral.integral_congr fun u hu ↦ hmarkov_u u ?_
    rwa [uIcc_of_le hstR] at hu
  rw [hint_u_eq]
  let Φ (u : ℝ) : ℝ :=
    ∫ ω, Z ω * (NormedSpace.exp ((u - (s : ℝ)) • Q) *ᵥ f) (uniformizedCTMC s ω) ∂P
  let Φ' (u : ℝ) : ℝ :=
    ∫ ω, Z ω * ((NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) *ᵥ f) (uniformizedCTMC s ω) ∂P
  have hΦ_sum (A : Matrix S S ℝ) :
      ∫ ω, Z ω * (A *ᵥ f) (uniformizedCTMC s ω) ∂P =
        ∑ x : S, (∫ ω, (if uniformizedCTMC s ω = x then Z ω else 0) ∂P) * (A *ᵥ f) x := by
    have hpt (ω : (ℕ → ℝ≥0) × (ℕ → S)) :
        Z ω * (A *ᵥ f) (uniformizedCTMC s ω) =
          ∑ x : S, (if uniformizedCTMC s ω = x then Z ω else 0) * (A *ᵥ f) x := by
      rw [Finset.sum_eq_single (uniformizedCTMC s ω) (fun x _ hx ↦ by simp [Ne.symm hx])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp
    simp_rw [hpt]
    have hint_x (x : S) :
        Integrable (fun ω ↦ (if uniformizedCTMC s ω = x then Z ω else 0) * (A *ᵥ f) x) P := by
      have hm_x : Measurable (fun ω ↦ (if uniformizedCTMC s ω = x then Z ω else 0) * (A *ᵥ f) x) :=
        (Measurable.ite (measurableSet_eq_fun (measurable_uniformizedCTMC_eval s) measurable_const)
          hZ_meas measurable_const).mul measurable_const
      refine Integrable.of_bound hm_x.aestronglyMeasurable (CZ * ‖(A *ᵥ f) x‖)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      split_ifs
      · exact hCZ ω
      · rw [norm_zero]; exact hCZ0
    rw [integral_finsetSum _ fun x _ ↦ hint_x x]
    exact Finset.sum_congr rfl fun x _ ↦ integral_mul_const _ _
  have hΦ_deriv (u : ℝ) : HasDerivAt Φ (Φ' u) u := by
    have h1 :
        Φ = fun v : ℝ ↦ ∑ x : S, (∫ ω, (if uniformizedCTMC s ω = x then Z ω else 0) ∂P) *
          ∑ y : S, NormedSpace.exp ((v - (s : ℝ)) • Q) x y * f y := by
      funext v
      simpa [Φ, Matrix.mulVec, dotProduct] using hΦ_sum (NormedSpace.exp ((v - (s : ℝ)) • Q))
    have h2 :
        Φ' u = ∑ x : S, (∫ ω, (if uniformizedCTMC s ω = x then Z ω else 0) ∂P) *
          ∑ y : S, (NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) x y * f y := by
      simpa [Φ', Matrix.mulVec, dotProduct] using
        hΦ_sum (NormedSpace.exp ((u - (s : ℝ)) • Q) * Q)
    rw [h1, h2]
    refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun y _ ↦ ?_
    have hentry_base :
        HasDerivAt (fun w : ℝ ↦ NormedSpace.exp (w • Q) x y)
          ((NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) x y) (u - (s : ℝ)) :=
      HasFDerivAtFilter.of_isLittleOTVS
        ((((Matrix.hasDerivAt_exp_smul Q (u - (s : ℝ))).isLittleOTVS).proj x).proj y)
    have hsub : HasDerivAt (fun v : ℝ ↦ v - (s : ℝ)) 1 u := (hasDerivAt_id u).sub_const (s : ℝ)
    have hentry :
        HasDerivAt (fun v : ℝ ↦ NormedSpace.exp ((v - (s : ℝ)) • Q) x y)
          ((NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) x y) u := by
      simpa only [Function.comp_def, mul_one] using hentry_base.comp u hsub
    exact hentry.mul_const (f y)
  have hΦ'_cont : Continuous Φ' := by
    have h2 (u : ℝ) :
        Φ' u = ∑ x : S, (∫ ω, (if uniformizedCTMC s ω = x then Z ω else 0) ∂P) *
          ∑ y : S, (NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) x y * f y := by
      simpa [Φ', Matrix.mulVec, dotProduct] using
        hΦ_sum (NormedSpace.exp ((u - (s : ℝ)) • Q) * Q)
    have hfun : Φ' = fun u ↦ ∑ x : S, (∫ ω, (if uniformizedCTMC s ω = x then Z ω else 0) ∂P) *
        ∑ y : S, (NormedSpace.exp ((u - (s : ℝ)) • Q) * Q) x y * f y := funext h2
    rw [hfun]
    refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
    refine continuous_finsetSum _ fun y _ ↦ Continuous.mul ?_ continuous_const
    exact (continuous_apply_apply x y).comp
      (((Matrix.continuous_exp_smul Q).comp (continuous_id.sub continuous_const)).matrix_mul
        continuous_const)
  have hFTC : ∫ u in (s : ℝ)..(t : ℝ), Φ' u = Φ (t : ℝ) - Φ (s : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hΦ_deriv u)
      (hΦ'_cont.intervalIntegrable _ _)
  have hΦ_t : Φ (t : ℝ) = ∫ ω, Z ω * f (uniformizedCTMC t ω) ∂P :=
    (integral_mul_uniformizedCTMC_eq_exp_smul Q hQ μ₀ ts hts hst hs f).symm
  have hΦ_s : Φ (s : ℝ) = ∫ ω, Z ω * f (uniformizedCTMC s ω) ∂P := by
    simp [Φ]
  change (∫ ω, Z ω * f (uniformizedCTMC t ω) ∂P - ∫ ω, Z ω * f (uniformizedCTMC s ω) ∂P) -
    (∫ u in (s : ℝ)..(t : ℝ), Φ' u) = 0
  rw [hFTC, hΦ_t, hΦ_s, sub_self]

/-- **Second-moment variance identity for harmonic observables**: if `Q *ᵥ f = 0`, then for all
`s ≤ t`,
`𝔼[(f(X_t) - f(X_s)) ^ 2] = ∫ u in s..t, 𝔼[(Q *ᵥ (f ^ 2))(X_u)]`. -/
theorem integral_sq_sub_uniformizedCTMC_eq_of_mulVec_eq_zero (Q : Matrix S S ℝ)
    (hQ : Q.IsMarkovGenerator) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    {s t : ℝ≥0} (hst : s ≤ t) {f : S → ℝ} (hf : Q *ᵥ f = 0) :
    ∫ ω, (f (uniformizedCTMC t ω) - f (uniformizedCTMC s ω)) ^ 2 ∂uniformizedCTMCLaw Q hQ μ₀ =
      ∫ u in (s : ℝ)..(t : ℝ),
        ∫ ω, (Q *ᵥ (fun x ↦ f x ^ 2)) (uniformizedCTMC u.toNNReal ω)
          ∂uniformizedCTMCLaw Q hQ μ₀ := by
  set P := uniformizedCTMCLaw Q hQ μ₀
  have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hcross_dyn := integral_mul_dynkin_uniformizedCTMC_eq_zero Q hQ μ₀
    (m := 1) (fun _ ↦ s) (fun _ ↦ le_rfl) hst (fun _ ↦ f) f
  simp only [Fin.prod_univ_one, hf, Pi.zero_apply, intervalIntegral.integral_zero, sub_zero]
    at hcross_dyn
  have hint_ft2 : Integrable (fun ω ↦ f (uniformizedCTMC t ω) ^ 2) P :=
    integrable_comp_uniformizedCTMC (fun x ↦ f x ^ 2) t
  have hint_fs2 : Integrable (fun ω ↦ f (uniformizedCTMC s ω) ^ 2) P :=
    integrable_comp_uniformizedCTMC (fun x ↦ f x ^ 2) s
  have hint_prod : Integrable (fun ω ↦ f (uniformizedCTMC s ω) * f (uniformizedCTMC t ω)) P := by
    simpa [Fin.prod_univ_one] using
      integrable_prod_past_uniformizedCTMC (μ := P) (m := 1) (fun _ ↦ s) (fun _ ↦ f) f t
  have hcross_eq :
      ∫ ω, f (uniformizedCTMC s ω) * f (uniformizedCTMC t ω) ∂P =
        ∫ ω, f (uniformizedCTMC s ω) ^ 2 ∂P := by
    have hsub :
        (fun ω ↦ f (uniformizedCTMC s ω) * (f (uniformizedCTMC t ω) - f (uniformizedCTMC s ω))) =
        fun ω ↦ f (uniformizedCTMC s ω) * f (uniformizedCTMC t ω) -
          f (uniformizedCTMC s ω) ^ 2 := by
      funext ω; ring
    rw [hsub, integral_sub hint_prod hint_fs2] at hcross_dyn
    linarith
  have hexpand :
      (fun ω ↦ (f (uniformizedCTMC t ω) - f (uniformizedCTMC s ω)) ^ 2) =
        fun ω ↦ (f (uniformizedCTMC t ω) ^ 2 -
          2 * (f (uniformizedCTMC s ω) * f (uniformizedCTMC t ω))) +
          f (uniformizedCTMC s ω) ^ 2 := by
    funext ω; ring
  have hint_2prod :
      Integrable (fun ω ↦ 2 * (f (uniformizedCTMC s ω) * f (uniformizedCTMC t ω))) P :=
    hint_prod.const_mul 2
  have hvar_sub :
      ∫ ω, (f (uniformizedCTMC t ω) - f (uniformizedCTMC s ω)) ^ 2 ∂P =
        ∫ ω, f (uniformizedCTMC t ω) ^ 2 ∂P - ∫ ω, f (uniformizedCTMC s ω) ^ 2 ∂P := by
    rw [hexpand]
    have hadd := integral_add (hint_ft2.sub hint_2prod) hint_fs2
    have hsub := integral_sub hint_ft2 hint_2prod
    have hcmul :
        ∫ ω, 2 * (f (uniformizedCTMC s ω) * f (uniformizedCTMC t ω)) ∂P =
          2 * ∫ ω, f (uniformizedCTMC s ω) * f (uniformizedCTMC t ω) ∂P :=
      integral_const_mul 2 _
    dsimp only [Pi.sub_apply] at hadd
    linarith
  rw [hvar_sub]
  have hFTC :
      ∫ u in (s : ℝ)..(t : ℝ),
        ∫ ω, (Q *ᵥ (fun x ↦ f x ^ 2)) (uniformizedCTMC u.toNNReal ω) ∂P =
      ∫ ω, f (uniformizedCTMC t ω) ^ 2 ∂P - ∫ ω, f (uniformizedCTMC s ω) ^ 2 ∂P := by
    have hderiv (u : ℝ) (_ : u ∈ uIcc (s : ℝ) (t : ℝ)) :
        HasDerivAt (fun v : ℝ ↦ ∫ x, (NormedSpace.exp (v • Q) *ᵥ (fun y ↦ f y ^ 2)) x ∂μ₀)
          (∫ x, (NormedSpace.exp (u • Q) *ᵥ (Q *ᵥ (fun y ↦ f y ^ 2))) x ∂μ₀) u :=
      hasDerivAt_integral_exp_smul_mulVec Q μ₀ (fun y ↦ f y ^ 2) u
    have hcont : Continuous
        (fun u : ℝ ↦ ∫ x, (NormedSpace.exp (u • Q) *ᵥ (Q *ᵥ (fun y ↦ f y ^ 2))) x ∂μ₀) := by
      have heq (u : ℝ) :
          ∫ x, (NormedSpace.exp (u • Q) *ᵥ (Q *ᵥ (fun y ↦ f y ^ 2))) x ∂μ₀ =
            ∑ x : S, μ₀.real {x} *
              ∑ y : S, NormedSpace.exp (u • Q) x y * (Q *ᵥ (fun z ↦ f z ^ 2)) y := by
        rw [integral_fintype Integrable.of_finite]
        simp [smul_eq_mul, Matrix.mulVec, dotProduct]
      have hfun :
          (fun u : ℝ ↦ ∫ x, (NormedSpace.exp (u • Q) *ᵥ (Q *ᵥ (fun y ↦ f y ^ 2))) x ∂μ₀) =
          fun u ↦ ∑ x : S, μ₀.real {x} *
            ∑ y : S, NormedSpace.exp (u • Q) x y * (Q *ᵥ (fun z ↦ f z ^ 2)) y := funext heq
      rw [hfun]
      refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
      refine continuous_finsetSum _ fun y _ ↦
        ((continuous_apply_apply x y).comp (Matrix.continuous_exp_smul Q)).mul continuous_const
    have hcongr :
        ∫ u in (s : ℝ)..(t : ℝ),
          ∫ ω, (Q *ᵥ (fun x ↦ f x ^ 2)) (uniformizedCTMC u.toNNReal ω) ∂P =
        ∫ u in (s : ℝ)..(t : ℝ),
          ∫ x, (NormedSpace.exp (u • Q) *ᵥ (Q *ᵥ (fun y ↦ f y ^ 2))) x ∂μ₀ := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hstR] at hu
      rw [integral_uniformizedCTMC_eq_integral_exp_smul_mulVec,
        Real.coe_toNNReal u (le_trans s.coe_nonneg hu.1)]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable _ _),
      ← integral_uniformizedCTMC_eq_integral_exp_smul_mulVec Q hQ μ₀ t (fun y ↦ f y ^ 2),
      ← integral_uniformizedCTMC_eq_integral_exp_smul_mulVec Q hQ μ₀ s (fun y ↦ f y ^ 2)]
  exact hFTC.symm

end MarkovAndDynkin

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- For `Matrix.flipGeneratorFinTwo`, the canonical uniformization clock rate equals `2`. -/
theorem unifRate_flipGeneratorFinTwo : unifRate Matrix.flipGeneratorFinTwo = 2 := by
  apply NNReal.coe_injective
  rw [coe_unifRate Matrix.isMarkovGenerator_flipGeneratorFinTwo,
    Matrix.maxDepartureRate_flipGeneratorFinTwo]
  norm_num

/-- Positive non-vacuity witness on `Fin 2`: the uniformized CTMC for `Matrix.flipGeneratorFinTwo`
started at state `0` satisfies the exact semigroup expectation formula and has càdlàg paths. -/
theorem integral_uniformizedCTMC_flipGeneratorFinTwo (t : ℝ≥0) (f : Fin 2 → ℝ) :
    ∫ ω, f (uniformizedCTMC t ω)
        ∂uniformizedCTMCLawDirac Matrix.flipGeneratorFinTwo
          Matrix.isMarkovGenerator_flipGeneratorFinTwo 0 =
      (NormedSpace.exp ((t : ℝ) • Matrix.flipGeneratorFinTwo) *ᵥ f) 0 :=
  integral_uniformizedCTMC_eq_exp_smul_mulVec Matrix.flipGeneratorFinTwo
    Matrix.isMarkovGenerator_flipGeneratorFinTwo 0 t f

/-- Sharpness witness for `ProbabilityTheory.GoodClock`: the identically zero sequence fails
`GoodClock` (both strict positivity and divergence to infinity fail). -/
theorem not_goodClock_zero_seq : ¬ GoodClock (fun _ : ℕ ↦ (0 : ℝ≥0)) := fun h ↦
  lt_irrefl (0 : ℝ≥0) (h.1 0)

/-- Non-tautology witness: there exists a clock sequence in `ℕ → ℝ≥0` failing `GoodClock`, while
every constant positive sequence satisfies `GoodClock`. -/
theorem exists_not_goodClock_and_exists_goodClock :
    (∃ w : ℕ → ℝ≥0, ¬ GoodClock w) ∧ (∃ w : ℕ → ℝ≥0, GoodClock w) := by
  refine ⟨⟨fun _ ↦ 0, not_goodClock_zero_seq⟩, ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩⟩
  have harr (n : ℕ) :
      TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) n (fun _ ↦ 1) = (n : ℝ≥0) := by
    simp [TauCeti.Probability.arrival_def]
  simpa only [harr] using tendsto_natCast_atTop_atTop (R := ℝ≥0)

end Witnesses

end ProbabilityTheory
