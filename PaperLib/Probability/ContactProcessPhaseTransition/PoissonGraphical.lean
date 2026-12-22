module

public import PaperLib.Probability.ContactProcessPhaseTransition.GraphicalEnvironment
public import PaperLib.Probability.ContactProcessPhaseTransition.SubcriticalExtinction
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Canonical Poisson Graphical Representation of the Contact Process

This module constructs the canonical product-exponential probability space underlying Harris's
space-time graphical representation of the continuous-time contact process on arbitrary vertex
types `V`, establishes measurability and almost-sure non-simultaneity of Poisson marks on
countable graphs, and proves exact equality between graphical expectations/survival probabilities,
the finite-graph Markov semigroup `ProbabilityTheory.contactSemigroup`, and the countable
exhaustion survival probability `ProbabilityTheory.exhaustionSurvProb`.

## Main declarations

* `ContactStreamIndex`, `ContactGraphicalSample`, `poissonStreamMeasure`,
  `contactGraphicalMeasure`, `comapGraphicalSample`, `measurePreserving_comapGraphicalSample`.
* `streamPartialSum`, `streamArrival`, `recoveryArrival`, `arrowArrival`,
  `canonicalHarrisEnv`, `canonicalHarrisEnv_comapGraphicalSample`.
* `poissonStreamMeasure_real_noMark`, `poissonStreamMeasure_streamArrival_eq_zero`,
  `ae_noSimultaneousArrows_canonicalHarrisEnv`.
* `measurableSet_hasOpenPath`, `measurableSet_mem_infectedSet`,
  `measurableSet_nonempty_infectedSet`.
* `integral_canonicalHarrisEnv_eq_contactSemigroup`,
  `contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup`,
  `contactGraphicalMeasure_real_nonempty_infectedSet_eq_exhaustionSurvProb`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Canonical Poisson graphical probability space -/

section CanonicalSpace
/-- Index type `V ⊕ (V × V)` labeling vertex recovery and ordered-pair arrow streams. -/
abbrev ContactStreamIndex (V : Type*) := V ⊕ (V × V)
/-- Canonical sample space `ContactStreamIndex V → ℕ → ℝ` of i.i.d. unit-rate exponential
inter-arrival streams on vertex type `V`. -/
abbrev ContactGraphicalSample (V : Type*) := ContactStreamIndex V → ℕ → ℝ
/-- Law of a single i.i.d. unit-rate exponential inter-arrival stream on `ℕ → ℝ`. -/
def poissonStreamMeasure : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
/-- Definitional expansion of `poissonStreamMeasure`. -/
theorem poissonStreamMeasure_def :
    poissonStreamMeasure = Measure.infinitePi fun _ : ℕ ↦ expMeasure 1 := rfl
/-- `poissonStreamMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePoissonStreamMeasure : IsProbabilityMeasure poissonStreamMeasure :=
  by let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
     rw [poissonStreamMeasure_def]; infer_instance
/-- Canonical product probability measure of independent unit-rate Poisson clock streams indexed
by `ContactStreamIndex V`. -/
def contactGraphicalMeasure (V : Type*) : Measure (ContactGraphicalSample V) :=
  Measure.infinitePi fun _ : ContactStreamIndex V ↦ poissonStreamMeasure
/-- Definitional expansion of `contactGraphicalMeasure`. -/
theorem contactGraphicalMeasure_def (V : Type*) : contactGraphicalMeasure V =
    Measure.infinitePi fun _ : ContactStreamIndex V ↦ poissonStreamMeasure := rfl
/-- `contactGraphicalMeasure V` is a probability measure for every vertex type `V`. -/
instance instIsProbabilityMeasureContactGraphicalMeasure (V : Type*) :
    IsProbabilityMeasure (contactGraphicalMeasure V) := by
  rw [contactGraphicalMeasure_def]; infer_instance
/-- Contravariant pullback of a canonical graphical sample along a vertex map `f : W → V`. -/
def comapGraphicalSample {W V : Type*} (f : W → V) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample W
  | .inl w => ω (.inl (f w))
  | .inr (w₁, w₂) => ω (.inr (f w₁, f w₂))
/-- Definitional expansion of `comapGraphicalSample` via `Sum.map` and `Prod.map`. -/
theorem comapGraphicalSample_def {W V : Type*} (f : W → V) (ω : ContactGraphicalSample V) :
    comapGraphicalSample f ω = fun i ↦ ω (Sum.map f (Prod.map f f) i) :=
  funext fun i ↦ by rcases i with w | ⟨w₁, w₂⟩ <;> rfl
/-- Evaluation of `comapGraphicalSample f ω` on a vertex recovery clock index `.inl w`. -/
@[simp, grind =] theorem comapGraphicalSample_inl {W V : Type*} (f : W → V)
    (ω : ContactGraphicalSample V) (w : W) :
    comapGraphicalSample f ω (.inl w) = ω (.inl (f w)) := rfl
/-- Evaluation of `comapGraphicalSample f ω` on an arrow clock index `.inr (w₁, w₂)`. -/
@[simp, grind =] theorem comapGraphicalSample_inr {W V : Type*} (f : W → V)
    (ω : ContactGraphicalSample V) (w₁ w₂ : W) :
    comapGraphicalSample f ω (.inr (w₁, w₂)) = ω (.inr (f w₁, f w₂)) := rfl
/-- `comapGraphicalSample f` is measurable for every vertex map `f : W → V`. -/
theorem measurable_comapGraphicalSample {W V : Type*} (f : W → V) :
    Measurable (comapGraphicalSample f) :=
  measurable_pi_iff.mpr fun i ↦ match i with
    | .inl w => measurable_pi_apply (Sum.inl (f w))
    | .inr (w₁, w₂) => measurable_pi_apply (Sum.inr (f w₁, f w₂))
/-- Pulling back a canonical graphical sample along an injective vertex map `f : W → V` preserves
the canonical Poisson graphical probability measure. -/
theorem measurePreserving_comapGraphicalSample {W V : Type*} {f : W → V}
    (hf : Function.Injective f) :
    MeasurePreserving (comapGraphicalSample f)
      (contactGraphicalMeasure V) (contactGraphicalMeasure W) where
  measurable := measurable_comapGraphicalSample f
  map_eq := by
    rw [show comapGraphicalSample f = fun ω i ↦ ω (Sum.map f (Prod.map f f) i) from
        funext (comapGraphicalSample_def f), contactGraphicalMeasure_def,
      contactGraphicalMeasure_def, Measure.map_infinitePi_infinitePi_of_inj
        (hf.sumMap (hf.prodMap hf))]
end CanonicalSpace

/-! ### Stream arrivals and canonical Harris graphical environment -/

section StreamArrivals
/-- Partial sum `∑ k < n, max (w k) 0` of clamped inter-arrival times of a clock stream `w`. -/
def streamPartialSum (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range n, max (w k) 0
/-- The zeroth partial sum `streamPartialSum 0 w` equals `0`. -/
@[simp, grind =] theorem streamPartialSum_zero (w : ℕ → ℝ) : streamPartialSum 0 w = 0 := by
  simp [streamPartialSum]
/-- Recursive step `streamPartialSum (n + 1) w = streamPartialSum n w + max (w n) 0`. -/
@[simp, grind =] theorem streamPartialSum_succ (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum (n + 1) w = streamPartialSum n w + max (w n) 0 := by
  simp [streamPartialSum, Finset.sum_range_succ]
/-- Every partial sum `streamPartialSum n w` is nonnegative. -/
theorem streamPartialSum_nonneg (n : ℕ) (w : ℕ → ℝ) : 0 ≤ streamPartialSum n w :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
/-- For a fixed stream `w`, `n ↦ streamPartialSum n w` is monotone. -/
theorem monotone_streamPartialSum (w : ℕ → ℝ) : Monotone fun n ↦ streamPartialSum n w :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [streamPartialSum_succ]; exact le_add_of_nonneg_right (le_max_right _ 0)
/-- `streamPartialSum n` is measurable for every `n : ℕ`. -/
theorem measurable_streamPartialSum (n : ℕ) : Measurable (streamPartialSum n) :=
  Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).max measurable_const
/-- The `(n + 1)`-st arrival time of a rate-`rate` Poisson clock stream `w`, equal to
`streamPartialSum (n + 1) w / rate` when `0 < rate` and `-1` otherwise. -/
def streamArrival (rate : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  if 0 < rate then streamPartialSum (n + 1) w / rate else -1
/-- Definitional expansion of `streamArrival`. -/
theorem streamArrival_def (rate : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    streamArrival rate n w = if 0 < rate then streamPartialSum (n + 1) w / rate else -1 := rfl
/-- `streamArrival rate n` is measurable for every `rate : ℝ` and `n : ℕ`. -/
theorem measurable_streamArrival (rate : ℝ) (n : ℕ) : Measurable (streamArrival rate n) := by
  by_cases hr : 0 < rate
  · rw [show streamArrival rate n = fun w ↦ streamPartialSum (n + 1) w / rate from
      funext fun w ↦ by simp [streamArrival, hr]]
    exact (measurable_streamPartialSum (n + 1)).div_const rate
  · rw [show streamArrival rate n = fun _ ↦ -1 from funext fun w ↦ by simp [streamArrival, hr]]
    exact measurable_const
/-- For fixed `rate` and stream `w`, `n ↦ streamArrival rate n w` is monotone. -/
theorem monotone_streamArrival (rate : ℝ) (w : ℕ → ℝ) :
    Monotone fun n ↦ streamArrival rate n w := fun _ _ hmn ↦ by
  by_cases hr : 0 < rate
  · simp only [streamArrival, hr, ↓reduceIte]
    exact div_le_div_of_nonneg_right
      (monotone_streamPartialSum w (Nat.add_le_add_right hmn 1)) hr.le
  · simp only [streamArrival, hr, ↓reduceIte, le_rfl]
/-- The `(n + 1)`-st unit-rate recovery arrival time at vertex `u` in sample `ω`. -/
def recoveryArrival {V : Type*} (u : V) (n : ℕ) (ω : ContactGraphicalSample V) : ℝ :=
  streamArrival 1 n (ω (.inl u))
/-- Definitional expansion of `recoveryArrival`. -/
theorem recoveryArrival_def {V : Type*} (u : V) (n : ℕ) (ω : ContactGraphicalSample V) :
    recoveryArrival u n ω = streamArrival 1 n (ω (.inl u)) := rfl
/-- `recoveryArrival u n` is measurable for every vertex `u` and index `n`. -/
theorem measurable_recoveryArrival {V : Type*} (u : V) (n : ℕ) :
    Measurable (recoveryArrival u n) :=
  (measurable_streamArrival 1 n).comp (measurable_pi_apply (Sum.inl u))
/-- The `(n + 1)`-st zero-threshold transmission arrow `(t, 0)` from `u` to `v` at rate `rate`. -/
def arrowArrival {V : Type*} (rate : ℝ) (u v : V) (n : ℕ) (ω : ContactGraphicalSample V) :
    ℝ × ℝ := (streamArrival rate n (ω (.inr (u, v))), 0)
/-- Definitional expansion of `arrowArrival`. -/
theorem arrowArrival_def {V : Type*} (rate : ℝ) (u v : V) (n : ℕ)
    (ω : ContactGraphicalSample V) :
    arrowArrival rate u v n ω = (streamArrival rate n (ω (.inr (u, v))), 0) := rfl
/-- `arrowArrival rate u v n` is measurable for every `rate`, `u`, `v`, and `n`. -/
theorem measurable_arrowArrival {V : Type*} (rate : ℝ) (u v : V) (n : ℕ) :
    Measurable (arrowArrival rate u v n) :=
  ((measurable_streamArrival rate n).comp (measurable_pi_apply (Sum.inr (u, v)))).prodMk
    measurable_const
/-- The canonical Harris graphical environment associated to a sample `ω` at rate `rate`. -/
def canonicalHarrisEnv {V : Type*} (rate : ℝ) (ω : ContactGraphicalSample V) : HarrisEnv V where
  recoveries u := Set.range fun n ↦ recoveryArrival u n ω
  arrows u v := Set.range fun n ↦ arrowArrival rate u v n ω
/-- Definitional expansion of `canonicalHarrisEnv`. -/
theorem canonicalHarrisEnv_def {V : Type*} (rate : ℝ) (ω : ContactGraphicalSample V) :
    canonicalHarrisEnv rate ω = ⟨fun u ↦ Set.range fun n ↦ recoveryArrival u n ω,
      fun u v ↦ Set.range fun n ↦ arrowArrival rate u v n ω⟩ := rfl
/-- Membership characterization for recovery marks in `canonicalHarrisEnv rate ω`. -/
@[simp, grind =] theorem mem_recoveries_canonicalHarrisEnv_iff {V : Type*} (rate : ℝ)
    (ω : ContactGraphicalSample V) (u : V) (t : ℝ) :
    t ∈ (canonicalHarrisEnv rate ω).recoveries u ↔ ∃ n : ℕ, recoveryArrival u n ω = t := Iff.rfl
/-- Membership characterization for transmission arrows in `canonicalHarrisEnv rate ω`. -/
@[simp, grind =] theorem mem_arrows_canonicalHarrisEnv_iff {V : Type*} (rate : ℝ)
    (ω : ContactGraphicalSample V) (u v : V) (p : ℝ × ℝ) :
    p ∈ (canonicalHarrisEnv rate ω).arrows u v ↔ ∃ n : ℕ, arrowArrival rate u v n ω = p := Iff.rfl
/-- Characterization of active transmission arrows in `canonicalHarrisEnv rate ω`. -/
theorem hasActiveArrow_canonicalHarrisEnv_iff {V : Type*} (G : SimpleGraph V) (rate : ℝ)
    (ω : ContactGraphicalSample V) (u v : V) (t : ℝ) :
    (canonicalHarrisEnv rate ω).HasActiveArrow G rate u v t ↔
      G.Adj u v ∧ 0 < rate ∧ ∃ n : ℕ, streamArrival rate n (ω (.inr (u, v))) = t := by
  simp only [HarrisEnv.hasActiveArrow_iff, mem_arrows_canonicalHarrisEnv_iff, arrowArrival_def,
    Prod.mk.injEq, Set.mem_Ico]
  exact ⟨fun ⟨hadj, _, ⟨hr0, hrr⟩, n, ht, _⟩ ↦ ⟨hadj, hr0.trans_lt hrr, n, ht⟩,
    fun ⟨hadj, hr, n, ht⟩ ↦ ⟨hadj, 0, ⟨le_rfl, hr⟩, n, ht, rfl⟩⟩
/-- `canonicalHarrisEnv` commutes with pullback along any vertex map `f : W → V`. -/
theorem canonicalHarrisEnv_comapGraphicalSample {W V : Type*} (f : W → V) (rate : ℝ)
    (ω : ContactGraphicalSample V) :
    canonicalHarrisEnv rate (comapGraphicalSample f ω) = (canonicalHarrisEnv rate ω).comap f := by
  ext w t <;> rfl
end StreamArrivals

/-! ### Poisson stream almost-sure laws -/

section PoissonStreamLaws

/-- Under `poissonStreamMeasure`, the probability of observing no mark of a rate-`rate` stream in
`[0, t]` equals `Real.exp (-rate * t)`. -/
theorem poissonStreamMeasure_real_noMark {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) :
    poissonStreamMeasure.real {w | rate * t < max (w 0) 0} = Real.exp (-rate * t) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hrt : 0 ≤ rate * t := mul_nonneg hrate.le ht
  rw [show {w : ℕ → ℝ | rate * t < max (w 0) 0} = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi (rate * t)
      from by ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, lt_max_iff]
              exact ⟨fun h ↦ h.resolve_right (not_lt_of_ge hrt), Or.inl⟩,
    ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioi, poissonStreamMeasure_def,
    Measure.infinitePi_map_eval, measureReal_Ioi_expMeasure one_pos, ite_eq_left hrt, one_mul,
    neg_mul]

private theorem hasLaw_eval_poissonStreamMeasure (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply k).aemeasurable, by rw [poissonStreamMeasure_def,
    Measure.infinitePi_map_eval]⟩

private theorem hasLaw_streamPartialSum_gammaMeasure (n : ℕ) :
    HasLaw (streamPartialSum (n + 1)) (gammaMeasure (n + 1 : ℕ) 1) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let T : ℕ → (ℕ → ℝ) → ℝ≥0 := fun k w ↦ Real.toNNReal (w k)
  have hindep : iIndepFun T poissonStreamMeasure := by
    rw [poissonStreamMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)
  have hlaw (k : ℕ) : HasLaw (fun w ↦ (T k w : ℝ)) (expMeasure (1 : ℝ≥0)) poissonStreamMeasure :=
    (hasLaw_eval_poissonStreamMeasure k).congr <|
      (ae_pos_of_hasLaw_expMeasure (hasLaw_eval_poissonStreamMeasure k)).mono fun w hw ↦
        Real.coe_toNNReal (w k) hw.le
  exact (hasLaw_arrival_gammaMeasure hindep hlaw (Nat.succ_ne_zero n)).congr
    (ae_of_all _ fun w ↦ by
      simp only [arrival_def, NNReal.coe_sum, streamPartialSum, T]
      exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal' (w k))

/-- Every individual arrival time `streamArrival rate n` of a positive-rate Poisson stream has
atomless law: it hits any fixed real number `c` with probability zero. -/
theorem poissonStreamMeasure_streamArrival_eq_zero {rate : ℝ} (hrate : 0 < rate)
    (n : ℕ) (c : ℝ) : poissonStreamMeasure {w | streamArrival rate n w = c} = 0 := by
  rw [show {w | streamArrival rate n w = c} = streamPartialSum (n + 1) ⁻¹' {rate * c} from by
      ext w; simp [streamArrival, hrate, div_eq_iff hrate.ne', mul_comm],
    ← Measure.map_apply (measurable_streamPartialSum (n + 1)) (measurableSet_singleton _),
    (hasLaw_streamPartialSum_gammaMeasure n).map_eq]
  exact measure_singleton (rate * c)

private theorem ae_ne_of_infinitePi_null {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {i₁ i₂ : ι} (hne : i₁ ≠ i₂) {f₁ f₂ : α → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hnull : ∀ c : ℝ, μ {a | f₂ a = c} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ι ↦ μ), f₁ (ω i₁) ≠ f₂ (ω i₂) := by
  let S : Set (α × α) := {p | f₁ p.1 = f₂ p.2}
  have hS : MeasurableSet S := measurableSet_eq_fun (hf₁.comp measurable_fst)
    (hf₂.comp measurable_snd)
  rw [ae_iff, show {ω : ι → α | ¬ f₁ (ω i₁) ≠ f₂ (ω i₂)} = (fun ω : ι → α ↦ (ω i₁, ω i₂)) ⁻¹' S
      from by ext; simp [S],
    ← Measure.map_apply ((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)) hS,
    Measure.infinitePi_map_eval_prod hne, Measure.prod_apply hS]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).mpr (ae_of_all _ fun a₁ ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [show Prod.mk a₁ ⁻¹' S = {a₂ | f₂ a₂ = f₁ a₁} from by ext; simp [S, eq_comm]]
  exact hnull (f₁ a₁)

/-- On any countable vertex set `V`, almost surely under `contactGraphicalMeasure V` there is no
active transmission arrow at time `0` and no two distinct ordered pairs carry simultaneous active
transmission arrows. -/
theorem ae_noSimultaneousArrows_canonicalHarrisEnv {V : Type*} [Countable V]
    (G : SimpleGraph V) (rate : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (∀ u v : V, ¬ (canonicalHarrisEnv rate ω).HasActiveArrow G rate u v 0) ∧
      (∀ (t : ℝ) (u₁ v₁ u₂ v₂ : V),
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate u₁ v₁ t →
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate u₂ v₂ t → u₁ = u₂ ∧ v₁ = v₂) := by
  by_cases hrate : 0 < rate
  · have hzero : ∀ᵐ ω ∂(contactGraphicalMeasure V),
        ∀ (u v : V) (n : ℕ), streamArrival rate n (ω (.inr (u, v))) ≠ 0 :=
      ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ ae_all_iff.mpr fun n ↦ by
        rw [ae_iff, show {ω : ContactGraphicalSample V | ¬ streamArrival rate n (ω (.inr (u, v))) ≠
            0} = (fun ω ↦ ω (.inr (u, v))) ⁻¹' {w | streamArrival rate n w = 0} from by ext; simp,
          ← Measure.map_apply (measurable_pi_apply (Sum.inr (u, v)))
            ((measurable_streamArrival rate n) (measurableSet_singleton 0)),
          contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
        exact poissonStreamMeasure_streamArrival_eq_zero hrate n 0
    have hpair : ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ (p₁ p₂ : V × V) (n₁ n₂ : ℕ), p₁ ≠ p₂ →
          streamArrival rate n₁ (ω (.inr p₁)) ≠ streamArrival rate n₂ (ω (.inr p₂)) :=
      ae_all_iff.mpr fun p₁ ↦ ae_all_iff.mpr fun p₂ ↦ ae_all_iff.mpr fun n₁ ↦
        ae_all_iff.mpr fun n₂ ↦ by
        by_cases hp : p₁ = p₂
        · exact ae_of_all _ fun _ hne ↦ absurd hp hne
        · exact (ae_ne_of_infinitePi_null (by simpa using hp) (measurable_streamArrival rate n₁)
            (measurable_streamArrival rate n₂)
            (poissonStreamMeasure_streamArrival_eq_zero hrate n₂)).mono fun _ hω _ ↦ hω
    filter_upwards [hzero, hpair] with ω h0 h2
    refine ⟨fun u v h ↦ ?_, fun t u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_⟩
    · rcases (hasActiveArrow_canonicalHarrisEnv_iff G rate ω u v 0).mp h with ⟨_, _, n, hn⟩
      exact h0 u v n hn
    · rcases (hasActiveArrow_canonicalHarrisEnv_iff G rate ω u₁ v₁ t).mp h₁ with ⟨_, _, n₁, hn₁⟩
      rcases (hasActiveArrow_canonicalHarrisEnv_iff G rate ω u₂ v₂ t).mp h₂ with ⟨_, _, n₂, hn₂⟩
      by_contra hne
      exact h2 (u₁, v₁) (u₂, v₂) n₁ n₂ (fun h ↦ hne (Prod.mk.inj h)) (hn₁.trans hn₂.symm)
  · exact ae_of_all _ fun ω ↦ ⟨fun u v ↦
      HarrisEnv.not_hasActiveArrow_of_nonpos (not_lt.mp hrate) u v 0, fun t u₁ v₁ _ _ h₁ _ ↦
      (HarrisEnv.not_hasActiveArrow_of_nonpos (not_lt.mp hrate) u₁ v₁ t h₁).elim⟩

end PoissonStreamLaws

/-! ### Measurability of open infection paths and infected sets on countable graphs -/

section Measurability

private def HasOpenPathSteps {V : Type*} (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) :
    ℕ → ℝ → V → ℝ → V → Prop
  | 0, s, u, t, v => u = v ∧ s ≤ t ∧ ω.IsRecoveryFree u s t
  | k + 1, s, u, t, v => ∃ (w : V) (m : ℝ), s ≤ m ∧ m ≤ t ∧ ω.IsRecoveryFree u s m ∧
      ω.HasActiveArrow G rate u w m ∧ HasOpenPathSteps ω G rate k m w t v

private theorem hasOpenPath_iff_exists_steps {V : Type*} (ω : HarrisEnv V) (G : SimpleGraph V)
    (rate s t : ℝ) (u v : V) :
    ω.HasOpenPath G rate s u t v ↔ ∃ k : ℕ, HasOpenPathSteps ω G rate k s u t v := by
  constructor
  · intro h; induction h with
    | residence hst hf => exact ⟨0, rfl, hst, hf⟩
    | arrowStep hsm hmt hf ha _ ih =>
      obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, _, hsm, hmt, hf, ha, hk⟩
  · rintro ⟨k, hk⟩; induction k generalizing s u with
    | zero => rcases hk with ⟨rfl, hst, hf⟩; exact .residence hst hf
    | succ k ih =>
      rcases hk with ⟨w, m, hsm, hmt, hf, ha, hr⟩; exact .arrowStep hsm hmt hf ha (ih m w hr)

private theorem measurableSet_isRecoveryFree_comp {α V : Type*} [MeasurableSpace α]
    (rate : ℝ) (u : V) {φ : α → ContactGraphicalSample V} {fs ft : α → ℝ}
    (hφ : Measurable φ) (hfs : Measurable fs) (hft : Measurable ft) :
    MeasurableSet {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (ft a)} := by
  rw [show {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (ft a)} =
      ⋂ n : ℕ, {a | fs a ≤ recoveryArrival u n (φ a) ∧ recoveryArrival u n (φ a) ≤ ft a}ᶜ from by
        ext a; simp only [Set.mem_ofPred_eq, HarrisEnv.isRecoveryFree_iff, Set.mem_Icc,
          mem_recoveries_canonicalHarrisEnv_iff, Set.mem_iInter, Set.mem_compl_iff]
        exact ⟨fun h n hle ↦ h _ hle ⟨n, rfl⟩, fun h _ hτ ⟨n, hn⟩ ↦ h n (hn ▸ hτ)⟩]
  exact MeasurableSet.iInter fun n ↦ ((measurableSet_le hfs ((measurable_recoveryArrival u n).comp
    hφ)).inter (measurableSet_le ((measurable_recoveryArrival u n).comp hφ) hft)).compl

private theorem measurableSet_hasOpenPathSteps_comp {α V : Type*} [MeasurableSpace α]
    [Countable V] (G : SimpleGraph V) (rate : ℝ) (k : ℕ) :
    ∀ (u v : V) {φ : α → ContactGraphicalSample V} {fs ft : α → ℝ},
      Measurable φ → Measurable fs → Measurable ft →
      MeasurableSet {a | HasOpenPathSteps (canonicalHarrisEnv rate (φ a)) G rate k
        (fs a) u (ft a) v} := by
  induction k with
  | zero =>
    intro u v φ fs ft hφ hfs hft
    rw [show {a | HasOpenPathSteps (canonicalHarrisEnv rate (φ a)) G rate 0 (fs a) u (ft a) v} =
        {a | u = v} ∩ ({a | fs a ≤ ft a} ∩
          {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (ft a)}) from by
        ext; simp [HasOpenPathSteps]]
    exact (MeasurableSet.const _).inter
      ((measurableSet_le hfs hft).inter (measurableSet_isRecoveryFree_comp rate u hφ hfs hft))
  | succ k ih =>
    intro u v φ fs ft hφ hfs hft
    let m (w : V) (n : ℕ) (a : α) : ℝ := streamArrival rate n (φ a (.inr (u, w)))
    rw [show {a | HasOpenPathSteps (canonicalHarrisEnv rate (φ a)) G rate (k + 1)
          (fs a) u (ft a) v} = ⋃ (w : V) (n : ℕ), {a | G.Adj u w ∧ 0 < rate} ∩
            {a | fs a ≤ m w n a} ∩ {a | m w n a ≤ ft a} ∩
            {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (m w n a)} ∩
            {a | HasOpenPathSteps (canonicalHarrisEnv rate (φ a)) G rate k (m w n a) w (ft a) v}
        from by
        ext a; simp only [Set.mem_ofPred_eq, HasOpenPathSteps,
          hasActiveArrow_canonicalHarrisEnv_iff, Set.mem_iUnion, Set.mem_inter_iff, m]
        exact ⟨fun ⟨w, _, hsm, hmt, hf, ⟨hadj, hr, n, hm⟩, hrst⟩ ↦ by
            subst hm; exact ⟨w, n, ⟨⟨⟨⟨hadj, hr⟩, hsm⟩, hmt⟩, hf⟩, hrst⟩,
          fun ⟨w, n, ⟨⟨⟨⟨hadj, hr⟩, hsm⟩, hmt⟩, hf⟩, hrst⟩ ↦
            ⟨w, m w n a, hsm, hmt, hf, ⟨hadj, hr, n, rfl⟩, hrst⟩⟩]
    refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun n ↦ ?_
    have hm : Measurable (m w n) :=
      (measurable_streamArrival rate n).comp (measurable_pi_iff.mp hφ (Sum.inr (u, w)))
    exact ((((MeasurableSet.const _).inter (measurableSet_le hfs hm)).inter
      (measurableSet_le hm hft)).inter
      (measurableSet_isRecoveryFree_comp rate u hφ hfs hm)).inter (ih w v hφ hm hft)

private theorem measurableSet_hasOpenPath_comp {α V : Type*} [MeasurableSpace α] [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (u v : V) {φ : α → ContactGraphicalSample V}
    {fs ft : α → ℝ} (hφ : Measurable φ) (hfs : Measurable fs) (hft : Measurable ft) :
    MeasurableSet {a | (canonicalHarrisEnv rate (φ a)).HasOpenPath G rate (fs a) u (ft a) v} := by
  rw [show {a | (canonicalHarrisEnv rate (φ a)).HasOpenPath G rate (fs a) u (ft a) v} =
      ⋃ k : ℕ, {a | HasOpenPathSteps (canonicalHarrisEnv rate (φ a)) G rate k (fs a) u (ft a) v}
      from by ext; simp [hasOpenPath_iff_exists_steps]]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_hasOpenPathSteps_comp G rate k u v hφ hfs hft

/-- On a countable vertex set `V`, the open-path event `(fs ω, u) ⇝ (ft ω, v)` in
`canonicalHarrisEnv rate ω` is measurable for measurable endpoint times `fs` and `ft`. -/
theorem measurableSet_hasOpenPath {V : Type*} [Countable V] (G : SimpleGraph V) (rate : ℝ)
    (u v : V) {fs ft : ContactGraphicalSample V → ℝ} (hfs : Measurable fs) (hft : Measurable ft) :
    MeasurableSet {ω | (canonicalHarrisEnv rate ω).HasOpenPath G rate (fs ω) u (ft ω) v} :=
  measurableSet_hasOpenPath_comp G rate u v measurable_id hfs hft

private theorem measurableSet_mem_infectedSet_comp {α V : Type*} [MeasurableSpace α] [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (A : Set V) (x : V) {φ : α → ContactGraphicalSample V}
    {ft : α → ℝ} (hφ : Measurable φ) (hft : Measurable ft) :
    MeasurableSet {a | x ∈ (canonicalHarrisEnv rate (φ a)).infectedSet G rate A (ft a)} := by
  rw [show {a | x ∈ (canonicalHarrisEnv rate (φ a)).infectedSet G rate A (ft a)} =
      ⋃ (u : V) (_ : u ∈ A), {a | (canonicalHarrisEnv rate (φ a)).HasOpenPath G rate 0 u (ft a) x}
      from by ext; simp [HarrisEnv.mem_infectedSet]]
  exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_hasOpenPath_comp G rate u x hφ measurable_const hft

/-- On a countable vertex set `V`, the event that `x` belongs to the infected set at measurable
time `ft ω` starting from `A` is measurable. -/
theorem measurableSet_mem_infectedSet {V : Type*} [Countable V] (G : SimpleGraph V) (rate : ℝ)
    (A : Set V) (x : V) {ft : ContactGraphicalSample V → ℝ} (hft : Measurable ft) :
    MeasurableSet {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A (ft ω)} :=
  measurableSet_mem_infectedSet_comp G rate A x measurable_id hft

/-- On a countable vertex set `V`, the survival event that the infected set at measurable time
`ft ω` starting from `A` is nonempty is measurable. -/
theorem measurableSet_nonempty_infectedSet {V : Type*} [Countable V] (G : SimpleGraph V)
    (rate : ℝ) (A : Set V) {ft : ContactGraphicalSample V → ℝ} (hft : Measurable ft) :
    MeasurableSet {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate A (ft ω)).Nonempty} := by
  rw [show {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate A (ft ω)).Nonempty} =
      ⋃ x : V, {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A (ft ω)} from by
        ext; simp [Set.Nonempty]]
  exact MeasurableSet.iUnion fun x ↦ measurableSet_mem_infectedSet G rate A x hft

end Measurability

/-! ### Finite-graph graphical-semigroup bridge and countable exhaustion -/

section FiniteSemigroupBridge

private def consStream (a : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => w k

private theorem measurable_consStream : Measurable fun p : ℝ × (ℕ → ℝ) ↦ consStream p.1 p.2 :=
  measurable_pi_iff.mpr fun k ↦ match k with
    | 0 => measurable_fst
    | k + 1 => (measurable_pi_apply k).comp measurable_snd

private theorem measurePreserving_consStream :
    MeasurePreserving (fun p : ℝ × (ℕ → ℝ) ↦ consStream p.1 p.2)
      ((expMeasure 1).prod poissonStreamMeasure) poissonStreamMeasure where
  measurable := measurable_consStream
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [poissonStreamMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ expMeasure 1) fun s t ht ↦ ?_
    classical
    let s' : Finset ℕ := s.preimage Nat.succ fun _ _ _ _ h ↦ Nat.succ.inj h
    have hpre : (fun p : ℝ × (ℕ → ℝ) ↦ consStream p.1 p.2) ⁻¹' (s : Set ℕ).pi t =
        (if 0 ∈ s then t 0 else Set.univ) ×ˢ (s' : Set ℕ).pi (fun k ↦ t (k + 1)) := by
      ext ⟨a, w⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s']
      refine ⟨fun h ↦ ⟨by split_ifs with h0 <;> [exact h 0 h0; trivial],
        fun k hk ↦ h (Nat.succ k) (Finset.mem_preimage.mp hk)⟩, fun ⟨h0, hs'⟩ k hk ↦ ?_⟩
      cases k with
      | zero => simpa [consStream, hk] using h0
      | succ k => exact hs' k (Finset.mem_preimage.mpr hk)
    have hprod : ∏ i ∈ s', expMeasure 1 (t (i + 1)) = ∏ n ∈ s.erase 0, expMeasure 1 (t n) :=
      Finset.prod_bij (fun k _ ↦ Nat.succ k)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, Finset.mem_preimage.mp hk⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ by
          rcases Finset.mem_erase.mp hn with ⟨hn0, hns⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          exact ⟨k, Finset.mem_preimage.mpr hns, rfl⟩) (fun _ _ ↦ rfl)
    rw [Measure.map_apply measurable_consStream
          (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi),
      hpre, Measure.prod_prod,
      Measure.infinitePi_pi _ (s := s') fun k hk ↦
        ht (k + 1) (show Nat.succ k ∈ s from Finset.mem_preimage.mp hk), hprod]
    split_ifs with h0
    · exact Finset.mul_prod_erase s (fun n ↦ expMeasure 1 (t n)) h0
    · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

private def prependFinset {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x : ↥S → ℝ) (y : ι → ℕ → ℝ) (i : ι) : ℕ → ℝ :=
  if hi : i ∈ S then consStream (x ⟨i, hi⟩) (y i) else y i

private theorem measurable_prependFinset {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    Measurable fun p : (↥S → ℝ) × (ι → ℕ → ℝ) ↦ prependFinset S p.1 p.2 :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [prependFinset, hi, ↓reduceDIte]
      have h1 : Measurable fun p : (↥S → ℝ) × (ι → ℕ → ℝ) ↦ p.1 ⟨i, hi⟩ :=
        (measurable_pi_apply (⟨i, hi⟩ : ↥S)).comp measurable_fst
      have h2 : Measurable fun p : (↥S → ℝ) × (ι → ℕ → ℝ) ↦ p.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      exact measurable_consStream.comp (h1.prodMk h2)
    · simp only [prependFinset, hi, ↓reduceDIte]
      exact (measurable_pi_apply i).comp measurable_snd

private theorem measurePreserving_prependFinset {ι : Type*} [Finite ι] [DecidableEq ι]
    (S : Finset ι) :
    MeasurePreserving (fun p : (↥S → ℝ) × (ι → ℕ → ℝ) ↦ prependFinset S p.1 p.2)
      ((Measure.pi fun _ : ↥S ↦ expMeasure 1).prod
        (Measure.infinitePi fun _ : ι ↦ poissonStreamMeasure))
      (Measure.infinitePi fun _ : ι ↦ poissonStreamMeasure) where
  measurable := measurable_prependFinset S
  map_eq := by
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [Measure.infinitePi_eq_pi]; refine (Measure.pi_eq fun t ht ↦ ?_).symm
    let c : ℝ × (ℕ → ℝ) → ℕ → ℝ := fun q ↦ consStream q.1 q.2
    let A : Set ((↥S → ℝ) × (ι → ℕ → ℝ)) := (fun p ↦ prependFinset S p.1 p.2) ⁻¹' Set.univ.pi t
    let g (i : ↥S) (a : ℝ) : ℝ≥0∞ := poissonStreamMeasure (Prod.mk a ⁻¹' (c ⁻¹' t i.val))
    rw [Measure.map_apply (measurable_prependFinset S) (MeasurableSet.univ_pi ht),
      Measure.prod_apply ((MeasurableSet.univ_pi ht).preimage (measurable_prependFinset S))]
    have hsec (x : ↥S → ℝ) : (Measure.pi fun _ : ι ↦ poissonStreamMeasure) (Prod.mk x ⁻¹' A) =
        (∏ i : ↥S, g i (x i)) * ∏ i ∈ Sᶜ, poissonStreamMeasure (t i) := by
      rw [show Prod.mk x ⁻¹' A = Set.univ.pi fun i : ι ↦ if hi : i ∈ S then
          Prod.mk (x ⟨i, hi⟩) ⁻¹' (c ⁻¹' t i) else t i from Set.ext fun y ↦ by
            simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, A,
              prependFinset, c]
            exact forall_congr' fun i ↦ by split_ifs with hi <;> rfl,
        Measure.pi_pi, ← Finset.prod_mul_prod_compl S]; congr 1
      · rw [← Finset.prod_coe_sort S]; exact Finset.prod_congr rfl fun i _ ↦ by simp [i.property, g]
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
    have hmi (i : ↥S) : Measurable (g i) := measurable_measure_prodMk_left
      (ν := poissonStreamMeasure) ((ht i.val).preimage measurable_consStream)
    have hmeas_prod : Measurable fun a : ↥S → ℝ ↦ ∏ i : ↥S, g i (a i) :=
      Finset.measurable_prod _ fun i _ ↦ (hmi i).comp (measurable_pi_apply i)
    have hindep : iIndepFun (fun (i : ↥S) (x : ↥S → ℝ) ↦ g i (x i))
        (Measure.pi fun _ : ↥S ↦ expMeasure 1) := by
      rw [← Measure.infinitePi_eq_pi]; exact iIndepFun_infinitePi hmi
    rw [lintegral_congr hsec, lintegral_mul_const _ hmeas_prod,
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hindep
        fun i ↦ (hmi i).comp (measurable_pi_apply i)]
    simp_rw [show ∀ i : ↥S, ∫⁻ x : ↥S → ℝ, g i (x i) ∂(Measure.pi fun _ : ↥S ↦ expMeasure 1) =
        poissonStreamMeasure (t i.val) from fun i ↦ by
      rw [← Measure.infinitePi_eq_pi, ← lintegral_map (hmi i) (measurable_pi_apply i),
        Measure.infinitePi_map_eval, ← Measure.prod_apply
            ((ht i.val).preimage measurable_consStream),
        ← Measure.map_apply measurable_consStream (ht i.val), measurePreserving_consStream.map_eq]]
    rw [Finset.prod_coe_sort S fun i ↦ poissonStreamMeasure (t i), Finset.prod_mul_prod_compl]

private def insertAt {ι : Type*} [DecidableEq ι] {I : Finset ι} (i₀ : ι)
    (a : ℝ) (x : ↥(I.erase i₀) → ℝ) (j : ↥I) : ℝ :=
  if hj : j.val = i₀ then a else x ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩

private theorem measurable_insertAt {ι : Type*} [DecidableEq ι] {I : Finset ι} (i₀ : ι) :
    Measurable fun p : ℝ × (↥(I.erase i₀) → ℝ) ↦ insertAt (I := I) i₀ p.1 p.2 :=
  measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j.val = i₀
    · simp only [insertAt, hj, ↓reduceDIte]; exact measurable_fst
    · simp only [insertAt, hj, ↓reduceDIte]
      exact (measurable_pi_apply
          (⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩ : ↥(I.erase i₀))).comp
        measurable_snd

private theorem measurePreserving_insertAt {ι : Type*} [DecidableEq ι] {I : Finset ι}
    (i₀ : ι) (hi₀ : i₀ ∈ I) :
    MeasurePreserving (fun p : ℝ × (↥(I.erase i₀) → ℝ) ↦ insertAt (I := I) i₀ p.1 p.2)
      ((expMeasure 1).prod (Measure.pi fun _ : ↥(I.erase i₀) ↦ expMeasure 1))
      (Measure.pi fun _ : ↥I ↦ expMeasure 1) where
  measurable := measurable_insertAt i₀
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : (fun p : ℝ × (↥(I.erase i₀) → ℝ) ↦ insertAt (I := I) i₀ p.1 p.2) ⁻¹'
        Set.univ.pi s = s ⟨i₀, hi₀⟩ ×ˢ Set.univ.pi fun j : ↥(I.erase i₀) ↦
          s ⟨j.val, Finset.mem_of_mem_erase j.property⟩ := by
      ext ⟨a, x⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_prod, insertAt]
      refine ⟨fun h ↦ ⟨by simpa using h ⟨i₀, hi₀⟩, fun j ↦ by
        simpa [(Finset.mem_erase.mp j.property).1] using h ⟨j.val, Finset.mem_of_mem_erase
            j.property⟩⟩,
        fun ⟨ha, hx⟩ ⟨j, hj⟩ ↦ by split_ifs with hji; · subst hji; exact ha
                                  · exact hx ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩⟩
    have hprod : (∏ i : ↥(I.erase i₀), expMeasure 1
        (s ⟨i.val, Finset.mem_of_mem_erase i.property⟩)) =
        ∏ i ∈ (Finset.univ : Finset ↥I).erase ⟨i₀, hi₀⟩, expMeasure 1 (s i) :=
      Finset.prod_bij (fun (j : ↥(I.erase i₀)) _ ↦
          (⟨j.val, Finset.mem_of_mem_erase j.property⟩ : ↥I))
        (fun j _ ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp j.property).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥I → ι) h))
        (fun j hj ↦ ⟨⟨j.val, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1
            (Subtype.ext h),
          j.property⟩⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [Measure.map_apply (measurable_insertAt i₀) (MeasurableSet.univ_pi hs), hpre,
      Measure.prod_prod, Measure.pi_pi, hprod,
      Finset.mul_prod_erase Finset.univ (fun j : ↥I ↦ expMeasure 1 (s j)) (Finset.mem_univ _)]

private theorem map_sub_restrict_pi_expMeasure_one {J : Type*} [Fintype J]
    (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) :
    ((Measure.pi fun _ : J ↦ expMeasure 1).restrict (Set.univ.pi fun j ↦ Set.Ioi (c j))).map
        (fun x j ↦ x j - c j) =
      ENNReal.ofReal (Real.exp (-(∑ j : J, c j))) • Measure.pi fun _ : J ↦ expMeasure 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure (J → ℝ) := Measure.pi fun _ : J ↦ expMeasure 1
  let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(∑ j : J, c j)))
  have hm : Measurable fun (x : J → ℝ) (j : J) ↦ x j - c j :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const
  have hne0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hinv_eq : e⁻¹ • ((μ.restrict (Set.univ.pi fun j ↦ Set.Ioi (c j))).map
      (fun x j ↦ x j - c j)) = μ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [smul_apply, smul_eq_mul, Measure.map_apply hm (MeasurableSet.univ_pi hs),
      Measure.restrict_apply ((MeasurableSet.univ_pi hs).preimage hm),
      show (fun x j ↦ x j - c j) ⁻¹' Set.univ.pi s ∩ Set.univ.pi (fun j ↦ Set.Ioi (c j)) =
        Set.univ.pi fun j ↦ (fun a ↦ a - c j) ⁻¹' s j ∩ Set.Ioi (c j) from by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
            forall_const]; exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩,
              fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩, Measure.pi_pi]
    have hcoord (j : J) : expMeasure 1 ((fun a ↦ a - c j) ⁻¹' s j ∩ Set.Ioi (c j)) =
        ENNReal.ofReal (Real.exp (-c j)) * expMeasure 1 (s j) := by
      have hm_j : expMeasure 1 (Set.Ioi (c j)) = ENNReal.ofReal (Real.exp (-c j)) := by
        rw [measure_Ioi_expMeasure one_pos, ite_eq_left (hc j), one_mul]
      have hne_j : expMeasure 1 (Set.Ioi (c j)) ≠ 0 :=
        hm_j ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have h1 := congrArg (fun ν : Measure ℝ ↦ expMeasure 1 (Set.Ioi (c j)) * ν (s j))
        (map_sub_cond_expMeasure one_pos (hc j))
      rwa [Measure.map_apply (measurable_sub_const _) (hs j), cond_apply measurableSet_Ioi,
        ← mul_assoc, ENNReal.mul_inv_cancel hne_j (measure_ne_top _ _), one_mul, Set.inter_comm,
        hm_j] at h1
    simp_rw [hcoord, Finset.prod_mul_distrib]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
      Finset.sum_neg_distrib, ← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top,
      one_mul]
  simpa only [smul_smul, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_smul] using
    congrArg (e • ·) hinv_eq

private def activeClocks {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (rate : ℝ) : Finset (ContactStreamIndex W) :=
  (Finset.univ.image Sum.inl) ∪
    if 0 < rate then (Finset.univ.filter fun p : W × W ↦ H.Adj p.1 p.2).image Sum.inr else ∅

private def clockRate {W : Type*} (rate : ℝ) : ContactStreamIndex W → ℝ
  | .inl _ => 1
  | .inr _ => rate

private def clockJump {W : Type*} (H : SimpleGraph W) :
    ContactStreamIndex W → Finset W → Finset W
  | .inl u => contactRecoveryJump u
  | .inr (u, v) => contactArrowJump H u v

private def infectedFinset {W : Type*} [Fintype W] (H : SimpleGraph W) (rate : ℝ)
    (ξ : Finset W) (t : ℝ) (ω : ContactGraphicalSample W) : Finset W :=
  Finset.univ.filter fun v ↦
    @decide (v ∈ (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t)
      (Classical.propDecidable _)

private theorem mem_infectedFinset {W : Type*} [Fintype W] (H : SimpleGraph W) (rate : ℝ)
    (ξ : Finset W) (t : ℝ) (ω : ContactGraphicalSample W) (v : W) :
    v ∈ infectedFinset H rate ξ t ω ↔
      v ∈ (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t := by simp [infectedFinset]

private theorem mem_activeClocks_inl {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (u : W) : Sum.inl u ∈ activeClocks H rate :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)

private theorem mem_activeClocks_inr_iff {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (p : W × W) :
    Sum.inr p ∈ activeClocks H rate ↔ 0 < rate ∧ H.Adj p.1 p.2 := by
  simp only [activeClocks, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    reduceCtorEq, exists_false, false_or]; split_ifs with hr <;> simp [hr]

private theorem clockRate_pos {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {rate : ℝ} {i : ContactStreamIndex W} (hi : i ∈ activeClocks H rate) :
    0 < clockRate rate i := by
  rcases i with u | p; exacts [one_pos, ((mem_activeClocks_inr_iff H rate p).mp hi).1]

private theorem sum_clockRate_mul_sub {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (g : Finset W → ℝ) (ξ : Finset W) :
    (∑ i ∈ activeClocks H rate, clockRate rate i * g (clockJump H i ξ)) -
        (∑ i ∈ activeClocks H rate, clockRate rate i) * g ξ = contactGenerator H rate g ξ := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, contactGenerator_apply, activeClocks,
    Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; split_ifs at hy
      · rcases Finset.mem_image.mp hy with ⟨_, _, hp⟩; exact Sum.inr_ne_inl hp
      · exact Finset.notMem_empty _ hy)]; congr 1
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Sum.inl.inj h]; simp [clockRate, clockJump]
  · by_cases hr : 0 < rate
    · simp only [hr, ↓reduceIte, max_eq_left hr.le]
      rw [Finset.sum_image fun _ _ _ _ h ↦ Sum.inr.inj h]
      simp_rw [clockRate, clockJump, ← mul_sub, ← Finset.mul_sum]; congr 1
      rw [← Fintype.sum_prod_type, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by
        by_cases h : H.Adj p.1 p.2 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
    · simp [hr, max_eq_right (not_lt.mp hr)]

private theorem streamPartialSum_succ_consStream {a : ℝ} (ha : 0 ≤ a) (w : ℕ → ℝ) (k : ℕ) :
    streamPartialSum (k + 1) (consStream a w) = a + streamPartialSum k w := by
  induction k with
  | zero => simp [streamPartialSum, consStream, max_eq_left ha]
  | succ k ih => rw [streamPartialSum_succ, ih, streamPartialSum_succ, add_assoc]; rfl

private theorem infectedFinset_eq_of_no_mark {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (ξ : Finset W) {t : ℝ} (ht : 0 ≤ t)
    {ω : ContactGraphicalSample W}
    (hno : ∀ i ∈ activeClocks H rate, clockRate rate i * t < max (ω i 0) 0) :
    infectedFinset H rate ξ t ω = ξ := by
  have hrec (u : W) : (canonicalHarrisEnv rate ω).IsRecoveryFree u 0 t :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun _ ⟨_, hτt⟩ ⟨n, hn⟩ ↦ by
      subst hn; have h0 := hno (.inl u) (mem_activeClocks_inl H rate u)
      have hge : max (ω (.inl u) 0) 0 ≤ recoveryArrival u n ω := by
        simpa [recoveryArrival, streamArrival, streamPartialSum] using
          monotone_streamArrival 1 (ω (.inl u)) (Nat.zero_le n)
      simp only [clockRate, one_mul] at h0; linarith
  have harr (u v : W) (m : ℝ) (hm : m ≤ t) :
      ¬ (canonicalHarrisEnv rate ω).HasActiveArrow H rate u v m := fun h ↦ by
    rcases (hasActiveArrow_canonicalHarrisEnv_iff H rate ω u v m).mp h with ⟨hadj, hr, n, rfl⟩
    have h0 := hno (.inr (u, v)) ((mem_activeClocks_inr_iff H rate (u, v)).mpr ⟨hr, hadj⟩)
    have hge : max (ω (.inr (u, v)) 0) 0 / rate ≤ streamArrival rate n (ω (.inr (u, v))) := by
      simpa [streamArrival, hr, streamPartialSum] using
        monotone_streamArrival rate (ω (.inr (u, v))) (Nat.zero_le n)
    simp only [clockRate] at h0
    have hgt : t < max (ω (.inr (u, v)) 0) 0 / rate := (lt_div_iff₀ hr).mpr (by linarith); linarith
  ext v; rw [mem_infectedFinset, HarrisEnv.mem_infectedSet]
  refine ⟨fun ⟨u, hu, hp⟩ ↦ ?_, fun hv ↦ ⟨v, hv, .residence ht (hrec v)⟩⟩
  cases hp with
  | residence _ _ => exact hu
  | arrowStep _ hmt _ ha _ => exact (harr _ _ _ hmt ha).elim

private theorem infectedSet_eq_of_eq_pos {W : Type*} {E₁ E₂ : HarrisEnv W}
    {H : SimpleGraph W} {rate τ : ℝ} {η : Set W}
    (hrec : ∀ u t, 0 < t → (t ∈ E₁.recoveries u ↔ t ∈ E₂.recoveries u))
    (harr : ∀ u w t, 0 < t → (E₁.HasActiveArrow H rate u w t ↔ E₂.HasActiveArrow H rate u w t))
    (hE₂_rec0 : ∀ u, (0 : ℝ) ∉ E₂.recoveries u) (hE₂_arr0 : ∀ u w, ¬ E₂.HasActiveArrow H rate u w 0)
    (hE₁_rec0 : ∀ u ∈ η, (0 : ℝ) ∉ E₁.recoveries u)
    (hE₁_arr0 : ∀ u w, E₁.HasActiveArrow H rate u w 0 → u ∈ η → w ∈ η) :
    E₁.infectedSet H rate η τ = E₂.infectedSet H rate η τ := by
  have hfree {a b : ℝ} {x : W} (ha0 : 0 ≤ a)
      (h0 : 0 < a ∨ (0 ∉ E₁.recoveries x ∧ 0 ∉ E₂.recoveries x)) :
      E₁.IsRecoveryFree x a b ↔ E₂.IsRecoveryFree x a b := by
    simp only [HarrisEnv.isRecoveryFree_iff, Set.mem_Icc]
    refine forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_
    rcases h0 with ha | ⟨h1, h2⟩
    · exact not_congr (hrec x t (ha.trans_le ht.1))
    · by_cases ht0 : t = 0
      · subst ht0; exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · exact not_congr (hrec x t (lt_of_le_of_ne (ha0.trans ht.1) (Ne.symm ht0)))
  have hpos_imp {F₁ F₂ : HarrisEnv W}
      (hr : ∀ u t, 0 < t → (t ∈ F₁.recoveries u ↔ t ∈ F₂.recoveries u))
      (ha : ∀ u w t, 0 < t → (F₁.HasActiveArrow H rate u w t ↔ F₂.HasActiveArrow H rate u w t))
      {a b : ℝ} {x z : W} (h : F₁.HasOpenPath H rate a x b z) (ha0 : 0 < a) :
      F₂.HasOpenPath H rate a x b z := by
    have hrf {u a' b'} (ha' : 0 < a') (hf : F₁.IsRecoveryFree u a' b') :
        F₂.IsRecoveryFree u a' b' := (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun t ht hm ↦
      (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf t ht ((hr u t (ha'.trans_le ht.1)).mpr hm)
    induction h with
    | residence hab hf => exact .residence hab (hrf ha0 hf)
    | arrowStep ham hmb hf harr' _ ih =>
      exact .arrowStep ham hmb (hrf ha0 hf) ((ha _ _ _ (ha0.trans_le ham)).mp harr')
        (ih (ha0.trans_le ham))
  have h12 {a b : ℝ} {x z : W} (h : E₁.HasOpenPath H rate a x b z) :
      a = 0 → x ∈ η → ∃ x' ∈ η, E₂.HasOpenPath H rate 0 x' b z := by
    induction h with
    | residence hab hf => rintro rfl hx; exact ⟨_, hx, .residence hab
        ((hfree le_rfl (.inr ⟨hE₁_rec0 _ hx, hE₂_rec0 _⟩)).mp hf)⟩
    | @arrowStep a₀ m b₀ x₀ w₀ z₀ ham hmb hf harr' hrest ih =>
      rintro rfl hx
      by_cases hm0 : m = 0
      · subst hm0; exact ih rfl (hE₁_arr0 x₀ w₀ harr' hx)
      · have hm : 0 < m := lt_of_le_of_ne ham (Ne.symm hm0)
        exact ⟨x₀, hx, .arrowStep ham hmb ((hfree le_rfl (.inr ⟨hE₁_rec0 _ hx, hE₂_rec0 _⟩)).mp hf)
          ((harr x₀ w₀ m hm).mp harr') (hpos_imp hrec harr hrest hm)⟩
  ext z; simp only [HarrisEnv.mem_infectedSet]; refine ⟨fun ⟨x, hx, hp⟩ ↦ h12 hp rfl hx, ?_⟩
  rintro ⟨x, hx, hp⟩; refine ⟨x, hx, ?_⟩
  cases hp with
  | residence hab hf =>
    exact .residence hab ((hfree le_rfl (.inr ⟨hE₁_rec0 _ hx, hE₂_rec0 _⟩)).mpr hf)
  | @arrowStep _ m _ _ w _ ham hmb hf harr' hrest =>
    have hm : 0 < m := lt_of_le_of_ne ham fun h0 ↦ hE₂_arr0 _ w (h0 ▸ harr')
    exact .arrowStep ham hmb ((hfree le_rfl (.inr ⟨hE₁_rec0 _ hx, hE₂_rec0 _⟩)).mpr hf)
      ((harr _ w m hm).mpr harr')
      (hpos_imp (fun u t ht ↦ (hrec u t ht).symm) (fun u w t ht ↦ (harr u w t ht).symm) hrest hm)

private theorem infectedFinset_first_mark {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (ξ : Finset W)
    {i₀ : ContactStreamIndex W} (hi₀ : i₀ ∈ activeClocks H rate) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) {x' : ↥((activeClocks H rate).erase i₀) → ℝ} {y : ContactGraphicalSample W}
    (hx' : ∀ j : ↥((activeClocks H rate).erase i₀), clockRate rate j.val * s < x' j)
    (hy : ∀ i ∈ activeClocks H rate, ∀ k : ℕ, 0 < y i k) :
    infectedFinset H rate ξ t (prependFinset (activeClocks H rate)
        (insertAt (I := activeClocks H rate) i₀ (clockRate rate i₀ * s) x') y) =
      infectedFinset H rate (clockJump H i₀ ξ) (t - s) (prependFinset
        ((activeClocks H rate).erase i₀) (fun j ↦ x' j - clockRate rate j.val * s) y) := by
  let I := activeClocks H rate; let J := I.erase i₀
  let r : ContactStreamIndex W → ℝ := clockRate rate
  let ω := prependFinset I (insertAt (I := I) i₀ (r i₀ * s) x') y
  let ω' := prependFinset J (fun j ↦ x' j - r j.val * s) y
  let E := canonicalHarrisEnv rate ω; let E' := canonicalHarrisEnv rate ω'
  have hr₀ : 0 < r i₀ := clockRate_pos H hi₀; have hi₀I : i₀ ∈ I := hi₀
  have hω_i₀ : ω i₀ = consStream (r i₀ * s) (y i₀) := by simp [ω, prependFinset, hi₀I, insertAt]
  have hω0 : streamArrival (r i₀) 0 (ω i₀) = s := by
    rw [hω_i₀, streamArrival, ite_eq_left hr₀, streamPartialSum_succ_consStream (mul_pos hr₀ hs).le,
      streamPartialSum_zero, add_zero, mul_div_cancel_left₀ s hr₀.ne']
  have hωs (k : ℕ) : streamArrival (r i₀) (k + 1) (ω i₀) = s + streamArrival (r i₀) k (ω' i₀) := by
    rw [hω_i₀, show ω' i₀ = y i₀ by simp [ω', prependFinset, J], streamArrival, streamArrival,
      ite_eq_left hr₀, ite_eq_left hr₀, streamPartialSum_succ_consStream (mul_pos hr₀ hs).le,
      add_div, mul_div_cancel_left₀ s hr₀.ne']
  have hω'_pos (i : ContactStreamIndex W) (hi : i ∈ I) (k : ℕ) :
      0 < streamArrival (r i) k (ω' i) := by
    have hri := clockRate_pos H hi
    have h0 : 0 < ω' i 0 := by
      by_cases hji : i = i₀
      · subst hji; simpa [ω', prependFinset, J] using hy i hi 0
      · have hj : i ∈ J := Finset.mem_erase.mpr ⟨hji, hi⟩
        simpa [ω', prependFinset, hj, consStream] using sub_pos.mpr (hx' ⟨i, hj⟩)
    exact (div_pos (lt_max_of_lt_left (c := (0 : ℝ)) h0) hri).trans_le <| by
      simpa [r, streamArrival, hri, streamPartialSum] using
        monotone_streamArrival (r i) (ω' i) (Nat.zero_le k)
  have hω_oth (j : ContactStreamIndex W) (hj : j ∈ J) (k : ℕ) :
      streamArrival (r j) k (ω j) = s + streamArrival (r j) k (ω' j) := by
    have hjI := Finset.mem_of_mem_erase hj; have hne := (Finset.mem_erase.mp hj).1
    have hrj := clockRate_pos H hjI; have hxj := hx' ⟨j, hj⟩
    rw [show ω j = consStream (x' ⟨j, hj⟩) (y j) by simp [ω, prependFinset, hjI, insertAt, hne],
      show ω' j = consStream (x' ⟨j, hj⟩ - r j * s) (y j) by simp [ω', prependFinset, hj],
      streamArrival, streamArrival, ite_eq_left hrj, ite_eq_left hrj,
      streamPartialSum_succ_consStream (lt_trans (mul_pos hrj hs) hxj).le,
      streamPartialSum_succ_consStream (sub_pos.mpr hxj).le,
      show x' ⟨j, hj⟩ + streamPartialSum k (y j) =
        r j * s + (x' ⟨j, hj⟩ - r j * s + streamPartialSum k (y j)) by ring,
      add_div, mul_div_cancel_left₀ s hrj.ne']
  have hshift_pos (i : ContactStreamIndex W) (hi : i ∈ I) {τ : ℝ} (hτ : 0 < τ) :
      (∃ k, streamArrival (r i) k (ω i) = s + τ) ↔ ∃ k, streamArrival (r i) k (ω' i) = τ := by
    by_cases hij : i = i₀
    · subst hij; refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [hωs k, hk]⟩⟩
      cases k with | zero => linarith [hω0] | succ k => exact ⟨k, by linarith [hωs k]⟩
    · refine exists_congr fun k ↦ ?_
      rw [hω_oth i (Finset.mem_erase.mpr ⟨hij, hi⟩) k]; exact add_left_cancel_iff
  have hrec_oth (u : W) (hne : Sum.inl u ≠ i₀) : E.IsRecoveryFree u 0 s :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun _ ⟨_, hτs⟩ ⟨k, hk⟩ ↦ by
      have h1 := hω_oth (.inl u) (Finset.mem_erase.mpr ⟨hne, mem_activeClocks_inl H rate u⟩) k
      have h2 := hω'_pos (.inl u) (mem_activeClocks_inl H rate u) k
      simp only [r, clockRate] at h1 h2; dsimp only [recoveryArrival] at hk; linarith
  have harr_oth {u w : W} {m : ℝ} (hm : m ≤ s) (hne : Sum.inr (u, w) ≠ i₀) :
      ¬ E.HasActiveArrow H rate u w m := fun h ↦ by
    rcases (hasActiveArrow_canonicalHarrisEnv_iff H rate ω u w m).mp h with ⟨hadj, hr, k, rfl⟩
    have hi : Sum.inr (u, w) ∈ I := (mem_activeClocks_inr_iff H rate (u, w)).mpr ⟨hr, hadj⟩
    have h1 := hω_oth (.inr (u, w)) (Finset.mem_erase.mpr ⟨hne, hi⟩) k
    have h2 := hω'_pos (.inr (u, w)) hi k; simp only [r, clockRate] at h1 h2; linarith
  have hrec_pos (u : W) (τ : ℝ) (hτ : 0 < τ) :
      τ ∈ (E.timeShift s).recoveries u ↔ τ ∈ E'.recoveries u := by
    simpa [E, E', HarrisEnv.mem_recoveries_timeShift, recoveryArrival_def, r, clockRate] using
      hshift_pos (.inl u) (mem_activeClocks_inl H rate u) hτ
  have harr_pos (u w : W) (τ : ℝ) (hτ : 0 < τ) :
      (E.timeShift s).HasActiveArrow H rate u w τ ↔ E'.HasActiveArrow H rate u w τ := by
    simp only [E, E', HarrisEnv.hasActiveArrow_timeShift_iff, hasActiveArrow_canonicalHarrisEnv_iff]
    exact and_congr_right fun hadj ↦ and_congr_right fun hr ↦
      hshift_pos (.inr (u, w)) ((mem_activeClocks_inr_iff H rate (u, w)).mpr ⟨hr, hadj⟩) hτ
  have hE₂_rec0 (u : W) : (0 : ℝ) ∉ E'.recoveries u := fun ⟨k, hk⟩ ↦
    (hω'_pos (.inl u) (mem_activeClocks_inl H rate u) k).ne' hk
  have hE₂_arr0 (u w : W) : ¬ E'.HasActiveArrow H rate u w 0 := fun h ↦ by
    rcases (hasActiveArrow_canonicalHarrisEnv_iff H rate ω' u w 0).mp h with ⟨hadj, hr, k, hk⟩
    exact (hω'_pos (.inr (u, w)) ((mem_activeClocks_inr_iff H rate (u, w)).mpr ⟨hr, hadj⟩) k).ne' hk
  ext v; rw [mem_infectedFinset, mem_infectedFinset,
    HarrisEnv.infectedSet_eq_infectedSet_timeShift hs.le hst.le]
  rcases i₀ with u₀ | ⟨u₀, v₀⟩
  · simp only [r, clockRate] at hω0
    have hset_s : E.infectedSet H rate (ξ : Set W) s = (contactRecoveryJump u₀ ξ : Set W) := by
      ext z; simp only [HarrisEnv.mem_infectedSet, Finset.mem_coe, mem_contactRecoveryJump]
      refine ⟨fun ⟨x, hx, hp⟩ ↦ ?_, fun ⟨hz, hzu⟩ ↦
        ⟨z, hz, .residence hs.le (hrec_oth z (by simpa using hzu))⟩⟩
      cases hp with
      | residence _ hf => exact ⟨hx, fun hzu ↦ (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf s
          ⟨hs.le, le_rfl⟩ (hzu ▸ ⟨0, hω0⟩)⟩
      | arrowStep _ hms _ ha _ => exact (harr_oth hms Sum.inr_ne_inl ha).elim
    rw [show (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) s = _ from hset_s,
      clockJump, infectedSet_eq_of_eq_pos hrec_pos harr_pos hE₂_rec0 hE₂_arr0
      (fun u hu hm ↦ (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp
        (hrec_oth u (by simpa using (mem_contactRecoveryJump.mp hu).2)) s ⟨hs.le, le_rfl⟩
        (by simpa using hm))
      (fun u w h _ ↦ (harr_oth le_rfl Sum.inr_ne_inl
        (by simpa [HarrisEnv.hasActiveArrow_timeShift_iff] using h)).elim)]
  · simp only [r, clockRate] at hω0 hωs
    have hpair : 0 < rate ∧ H.Adj u₀ v₀ := (mem_activeClocks_inr_iff H rate (u₀, v₀)).mp hi₀
    have harr_only {u w : W} {m : ℝ} (hm : m ≤ s) (h : E.HasActiveArrow H rate u w m) :
        u = u₀ ∧ w = v₀ ∧ m = s := by
      by_cases hp : (u, w) = (u₀, v₀)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rcases (hasActiveArrow_canonicalHarrisEnv_iff H rate ω u w m).mp h with ⟨_, _, k, rfl⟩
        refine ⟨rfl, rfl, ?_⟩
        cases k with
        | zero => exact hω0
        | succ k =>
          have h2 := hω'_pos (.inr (u, w)) hi₀ k; simp only [r, clockRate] at h2; linarith [hωs k]
      · exact (harr_oth hm (by simpa using hp) h).elim
    have hset_s : E.infectedSet H rate (ξ : Set W) s = (contactArrowJump H u₀ v₀ ξ : Set W) := by
      ext z; simp only [HarrisEnv.mem_infectedSet, Finset.mem_coe, mem_contactArrowJump]
      refine ⟨fun ⟨x, hx, hp⟩ ↦ ?_, fun h ↦ ?_⟩
      · cases hp with
        | residence _ _ => exact .inl hx
        | arrowStep _ hms _ ha hrest =>
          rcases harr_only hms ha with ⟨rfl, rfl, rfl⟩
          cases hrest with
          | residence _ _ => exact .inr ⟨rfl, hx, hpair.2⟩
          | arrowStep _ hms₂ _ ha₂ _ =>
            rcases harr_only hms₂ ha₂ with ⟨hvu, _, _⟩; exact (hpair.2.ne hvu.symm).elim
      · rcases h with hz | ⟨rfl, hu₀, _⟩
        · exact ⟨z, hz, .residence hs.le (hrec_oth z Sum.inl_ne_inr)⟩
        · exact ⟨u₀, hu₀, .arrowStep hs.le le_rfl (hrec_oth u₀ Sum.inl_ne_inr)
            ((hasActiveArrow_canonicalHarrisEnv_iff H rate ω u₀ z s).mpr ⟨hpair.2, hpair.1, 0, hω0⟩)
            (.residence le_rfl ((hrec_oth z Sum.inl_ne_inr).mono hs.le le_rfl))⟩
    rw [show (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) s = _ from hset_s,
      clockJump, infectedSet_eq_of_eq_pos hrec_pos harr_pos hE₂_rec0 hE₂_arr0
      (fun u _ hm ↦ (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp
        (hrec_oth u Sum.inl_ne_inr) s ⟨hs.le, le_rfl⟩ (by simpa using hm))
      (fun u w h hu ↦ by
        rcases harr_only le_rfl (by simpa [HarrisEnv.hasActiveArrow_timeShift_iff] using h) with
          ⟨rfl, rfl, _⟩
        rcases mem_contactArrowJump.mp hu with hξ | ⟨huv, _, _⟩
        · exact mem_contactArrowJump.mpr (.inr ⟨rfl, hξ, hpair.2⟩)
        · exact (hpair.2.ne huv).elim)]

private theorem measurable_comp_infectedFinset {α W : Type*} [MeasurableSpace α] [Fintype W]
    (H : SimpleGraph W) (rate : ℝ) (f : Finset W → ℝ) (ξ : Finset W)
    {φ : α → ContactGraphicalSample W} {ft : α → ℝ} (hφ : Measurable φ) (hft : Measurable ft) :
    Measurable fun a ↦ f (infectedFinset H rate ξ (ft a) (φ a)) := by
  classical
  let E (η : Finset W) : Set α :=
    {b | ∀ v : W, v ∈ η ↔ v ∈ (canonicalHarrisEnv rate (φ b)).infectedSet H rate (ξ : Set W) (ft b)}
  rw [show (fun a ↦ f (infectedFinset H rate ξ (ft a) (φ a))) =
      fun a ↦ ∑ η : Finset W, Set.indicator (E η) (fun _ ↦ f η) a from funext fun a ↦ by
        rw [Finset.sum_eq_single (infectedFinset H rate ξ (ft a) (φ a))]
        · exact (Set.indicator_of_mem (s := E (infectedFinset H rate ξ (ft a) (φ a)))
            (show a ∈ E (infectedFinset H rate ξ (ft a) (φ a)) from
              fun v ↦ mem_infectedFinset H rate ξ (ft a) (φ a) v)
            (fun _ ↦ f (infectedFinset H rate ξ (ft a) (φ a)))).symm
        · exact fun η _ hη ↦ Set.indicator_of_notMem (fun hm ↦ hη <| by
            ext v; exact (hm v).trans (mem_infectedFinset H rate ξ (ft a) (φ a) v).symm) _
        · exact fun habs ↦ (habs (Finset.mem_univ _)).elim]
  refine Finset.measurable_sum _ fun η _ ↦ measurable_const.indicator ?_
  rw [show E η = ⋂ v : W, if v ∈ η then
        {b | v ∈ (canonicalHarrisEnv rate (φ b)).infectedSet H rate (ξ : Set W) (ft b)}
      else {b | v ∈ (canonicalHarrisEnv rate (φ b)).infectedSet H rate (ξ : Set W) (ft b)}ᶜ from by
        ext b; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
        exact forall_congr' fun v ↦ by by_cases hv : v ∈ η <;> simp [hv]]
  exact MeasurableSet.iInter fun v ↦ by
    split_ifs <;> [exact measurableSet_mem_infectedSet_comp H rate (ξ : Set W) v hφ hft;
      exact (measurableSet_mem_infectedSet_comp H rate (ξ : Set W) v hφ hft).compl]

private theorem abs_comp_infectedFinset_le {W : Type*} [Fintype W] (H : SimpleGraph W) (rate : ℝ)
    (f : Finset W → ℝ) (ξ : Finset W) (t : ℝ) (ω : ContactGraphicalSample W) :
    |f (infectedFinset H rate ξ t ω)| ≤ ∑ η : Finset W, |f η| :=
  Finset.single_le_sum (f := fun η : Finset W ↦ |f η|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

private theorem stronglyMeasurable_graphicalExpect {W : Type*} [Fintype W] (H : SimpleGraph W)
    (rate : ℝ) (f : Finset W → ℝ) (η : Finset W) : StronglyMeasurable fun τ : ℝ ↦
      ∫ ω, f (infectedFinset H rate η τ ω) ∂(contactGraphicalMeasure W) :=
  (measurable_comp_infectedFinset H rate f η measurable_snd measurable_fst).stronglyMeasurable
    |>.integral_prod_right

private theorem abs_graphicalExpect_le {W : Type*} [Fintype W] (H : SimpleGraph W) (rate : ℝ)
    (f : Finset W → ℝ) (η : Finset W) (τ : ℝ) :
    |∫ ω, f (infectedFinset H rate η τ ω) ∂(contactGraphicalMeasure W)| ≤ ∑ ζ : Finset W, |f ζ| :=
  (abs_integral_le_integral_abs).trans <| (integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    abs_nonneg _) (integrable_const _) (ae_of_all _ fun ω ↦
      abs_comp_infectedFinset_le H rate f η τ ω)).trans (by simp)

private theorem integrable_prepend_infectedFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (rate : ℝ) (f : Finset W → ℝ) (ξ : Finset W) (t : ℝ)
    (S : Finset (ContactStreamIndex W)) : Integrable (fun p : (↥S → ℝ) × ContactGraphicalSample W ↦
      f (infectedFinset H rate ξ t (prependFinset S p.1 p.2)))
      ((Measure.pi fun _ : ↥S ↦ expMeasure 1).prod (contactGraphicalMeasure W)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact Integrable.of_bound (measurable_comp_infectedFinset H rate f ξ (measurable_prependFinset S)
    measurable_const).aestronglyMeasurable (∑ η : Finset W, |f η|)
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_comp_infectedFinset_le H rate f ξ t _)

private theorem integral_prepend_infectedFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (rate : ℝ) (f : Finset W → ℝ) (ξ : Finset W) (t : ℝ)
    (S : Finset (ContactStreamIndex W)) : ∫ p : (↥S → ℝ) × ContactGraphicalSample W,
      f (infectedFinset H rate ξ t (prependFinset S p.1 p.2))
      ∂((Measure.pi fun _ : ↥S ↦ expMeasure 1).prod (contactGraphicalMeasure W)) =
      ∫ ω, f (infectedFinset H rate ξ t ω) ∂(contactGraphicalMeasure W) := by
  have hmp : MeasurePreserving (fun p : (↥S → ℝ) × ContactGraphicalSample W ↦
      prependFinset S p.1 p.2)
      ((Measure.pi fun _ : ↥S ↦ expMeasure 1).prod (contactGraphicalMeasure W))
      (contactGraphicalMeasure W) := measurePreserving_prependFinset S
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by
    rw [hmp.map_eq]
    exact (measurable_comp_infectedFinset H rate f ξ measurable_id
      measurable_const).aestronglyMeasurable)]

private theorem intervalIntegrable_of_abs_le {g : ℝ → ℝ} {a b : ℝ} (hg : StronglyMeasurable g)
    (C : ℝ) (hC : ∀ᵐ τ ∂(volume.restrict (Set.uIoc a b)), |g τ| ≤ C) :
    IntervalIntegrable g volume a b := by
  let _ : Fact (volume (Set.uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  exact intervalIntegrable_iff.mpr <| Integrable.of_bound hg.aestronglyMeasurable C <|
    hC.mono fun _ hτ ↦ by rwa [Real.norm_eq_abs]

private def firstMarkEvent {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (rate t : ℝ) (i₀ : ↥(activeClocks H rate)) :
    Set (↥(activeClocks H rate) → ℝ) :=
  {x | 0 < x i₀ ∧ x i₀ < clockRate rate i₀.val * t ∧
    ∀ j : ↥(activeClocks H rate), j ≠ i₀ →
        x i₀ / clockRate rate i₀.val < x j / clockRate rate j.val}

private theorem measurableSet_firstMarkEvent {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate t : ℝ) (i₀ : ↥(activeClocks H rate)) :
    MeasurableSet (firstMarkEvent H rate t i₀) := by
  rw [show firstMarkEvent H rate t i₀ = {x | 0 < x i₀} ∩ {x | x i₀ < clockRate rate i₀.val * t} ∩
      ⋂ (j : ↥(activeClocks H rate)) (_ : j ≠ i₀),
        {x | x i₀ / clockRate rate i₀.val < x j / clockRate rate j.val} from by
          ext; simp [firstMarkEvent, and_assoc]]
  exact ((measurableSet_lt measurable_const (measurable_pi_apply i₀)).inter
    (measurableSet_lt (measurable_pi_apply i₀) measurable_const)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((measurable_pi_apply i₀).div_const _)
        ((measurable_pi_apply j).div_const _))

private theorem ae_cover_firstMark {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate t : ℝ) :
    let I := activeClocks H rate
    ∀ᵐ x ∂(Measure.pi fun _ : ↥I ↦ expMeasure 1),
      x ∈ (Set.univ.pi fun i : ↥I ↦ Set.Ioi (clockRate rate i.val * t)) ∪
        ⋃ i₀ : ↥I, firstMarkEvent H rate t i₀ := by
  intro I; let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ_I : Measure (↥I → ℝ) := Measure.pi fun _ : ↥I ↦ expMeasure 1
  have hμ_inf : μ_I = Measure.infinitePi fun _ : ↥I ↦ expMeasure 1 :=
    (Measure.infinitePi_eq_pi _).symm
  have hpos : ∀ᵐ x ∂μ_I, ∀ i : ↥I, 0 < x i := ae_all_iff.mpr fun i ↦ ae_pos_of_hasLaw_expMeasure
    ⟨(measurable_pi_apply i).aemeasurable, by rw [hμ_inf, Measure.infinitePi_map_eval]⟩
  have hnet : ∀ᵐ x ∂μ_I, ∀ i : ↥I, x i ≠ clockRate rate i.val * t := ae_all_iff.mpr fun i ↦ by
    rw [ae_iff, show {x : ↥I → ℝ | ¬ x i ≠ clockRate rate i.val * t} =
        (fun x : ↥I → ℝ ↦ x i) ⁻¹' {clockRate rate i.val * t} from by ext; simp,
      ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _), hμ_inf,
      Measure.infinitePi_map_eval]; exact measure_singleton _
  have hnepair : ∀ᵐ x ∂μ_I, ∀ i₁ i₂ : ↥I, i₁ ≠ i₂ →
      x i₁ / clockRate rate i₁.val ≠ x i₂ / clockRate rate i₂.val :=
    ae_all_iff.mpr fun i₁ ↦ ae_all_iff.mpr fun i₂ ↦ by
      by_cases hne : i₁ = i₂
      · exact ae_of_all _ fun _ h ↦ absurd hne h
      · have hr2 := clockRate_pos H i₂.property; rw [hμ_inf]
        filter_upwards [ae_ne_of_infinitePi_null (μ := expMeasure 1) hne
          (measurable_id.div_const (clockRate rate i₁.val))
          (measurable_id.div_const (clockRate rate i₂.val)) fun c ↦ by
            rw [show {a : ℝ | id a / clockRate rate i₂.val = c} =
                {c * clockRate rate i₂.val} from by
              ext; simp [div_eq_iff hr2.ne']]; exact measure_singleton _] with x hx _; exact hx
  filter_upwards [hpos, hnet, hnepair] with x hxpos hxnet hxpair
  by_cases hx0 : x ∈ Set.univ.pi fun i : ↥I ↦ Set.Ioi (clockRate rate i.val * t)
  · exact .inl hx0
  · right
    have ⟨i_le, hi_le⟩ : ∃ i : ↥I, x i ≤ clockRate rate i.val * t := by
      simpa only [Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left, not_forall, not_lt]
        using hx0
    obtain ⟨i₀, _, hi₀min⟩ := Finset.exists_min_image Finset.univ
      (fun i : ↥I ↦ x i / clockRate rate i.val) ⟨i_le, Finset.mem_univ _⟩
    refine Set.mem_iUnion.mpr ⟨i₀, hxpos i₀, ?_, fun j hj ↦
      lt_of_le_of_ne (hi₀min j (Finset.mem_univ _)) (hxpair i₀ j hj.symm)⟩
    have hle_t : x i₀ / clockRate rate i₀.val ≤ t := (hi₀min i_le (Finset.mem_univ _)).trans
      ((div_le_iff₀ (clockRate_pos H i_le.property)).mpr (by linarith))
    exact lt_of_le_of_ne (by linarith [(div_le_iff₀ (clockRate_pos H i₀.property)).mp hle_t])
        (hxnet i₀)

private theorem integral_firstMark_branch {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (f : Finset W → ℝ) (ξ : Finset W)
    {t : ℝ} (ht : 0 ≤ t) (i₀ : ↥(activeClocks H rate)) :
    let I := activeClocks H rate; let Λ := ∑ i ∈ I, clockRate rate i
    ∫ p : (↥I → ℝ) × ContactGraphicalSample W,
        Set.indicator (firstMarkEvent H rate t i₀ ×ˢ Set.univ)
          (fun p ↦ f (infectedFinset H rate ξ t (prependFinset I p.1 p.2))) p
        ∂((Measure.pi fun _ : ↥I ↦ expMeasure 1).prod (contactGraphicalMeasure W)) =
      ∫ s in (0 : ℝ)..t, clockRate rate i₀.val * Real.exp (-Λ * s) *
        ∫ ω, f (infectedFinset H rate (clockJump H i₀.val ξ) (t - s) ω)
          ∂(contactGraphicalMeasure W) := by
  intro I Λ; let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ_I : Measure (↥I → ℝ) := Measure.pi fun _ : ↥I ↦ expMeasure 1
  let μ_Ω := contactGraphicalMeasure W; let J := I.erase i₀.val
  let μ_J : Measure (↥J → ℝ) := Measure.pi fun _ : ↥J ↦ expMeasure 1
  let r₀ : ℝ := clockRate rate i₀.val; have hr₀ : 0 < r₀ := clockRate_pos H i₀.property
  let E₁ := firstMarkEvent H rate t i₀
  let G : (↥I → ℝ) × ContactGraphicalSample W → ℝ :=
    fun p ↦ f (infectedFinset H rate ξ t (prependFinset I p.1 p.2))
  let ψ : ℝ × ((↥J → ℝ) × ContactGraphicalSample W) → (↥I → ℝ) × ContactGraphicalSample W :=
    fun q ↦ (insertAt (I := I) i₀.val q.1 q.2.1, q.2.2)
  have hmp_ψ : MeasurePreserving ψ ((expMeasure 1).prod (μ_J.prod μ_Ω)) (μ_I.prod μ_Ω) :=
    ((measurePreserving_insertAt i₀.val i₀.property).prod (MeasurePreserving.id μ_Ω)).comp
      (measurePreserving_prodAssoc (expMeasure 1) μ_J μ_Ω).symm
  have hind_int : Integrable (Set.indicator (E₁ ×ˢ Set.univ) G) (μ_I.prod μ_Ω) :=
    (integrable_prepend_infectedFinset H rate f ξ t I).indicator
      ((measurableSet_firstMarkEvent H rate t i₀).prod MeasurableSet.univ)
  change ∫ p, Set.indicator (E₁ ×ˢ Set.univ) G p ∂(μ_I.prod μ_Ω) = _
  rw [← hmp_ψ.map_eq, integral_map hmp_ψ.measurable.aemeasurable
      (by rw [hmp_ψ.map_eq]; exact hind_int.aestronglyMeasurable),
    integral_prod (f := fun x ↦ Set.indicator (E₁ ×ˢ Set.univ) G (ψ x))
      (hmp_ψ.integrable_comp_of_integrable hind_int),
    integral_expMeasure_eq_integral_Ioi one_pos]; simp_rw [one_mul, smul_eq_mul]
  have hae_y : ∀ᵐ y ∂μ_Ω, ∀ i ∈ I, ∀ k : ℕ, 0 < y i k :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun _ ↦ ae_all_iff.mpr fun k ↦
      ae_pos_of_hasLaw_expMeasure (r := 1)
        ⟨((measurable_pi_apply k).comp (measurable_pi_apply i)).aemeasurable, by
          change Measure.map ((fun w : ℕ → ℝ ↦ w k) ∘ fun y ↦ y i) μ_Ω = _
          rw [← Measure.map_map (measurable_pi_apply k) (measurable_pi_apply i),
            show Measure.map (fun y : ContactGraphicalSample W ↦ y i) μ_Ω = poissonStreamMeasure by
              rw [show μ_Ω = contactGraphicalMeasure W from rfl, contactGraphicalMeasure_def,
                Measure.infinitePi_map_eval], (hasLaw_eval_poissonStreamMeasure k).map_eq]⟩
  have hinner (a : ℝ) (ha : a ∈ Set.Ioo 0 (r₀ * t)) :
      (∫ q : (↥J → ℝ) × ContactGraphicalSample W,
          Set.indicator (E₁ ×ˢ Set.univ) G (ψ (a, q)) ∂(μ_J.prod μ_Ω)) =
        Real.exp (-(∑ j : ↥J, clockRate rate j.val * (a / r₀))) *
          ∫ ω, f (infectedFinset H rate (clockJump H i₀.val ξ) (t - a / r₀) ω) ∂μ_Ω := by
    let s : ℝ := a / r₀; have hs : 0 < s := div_pos ha.1 hr₀
    have hst : s < t := (div_lt_iff₀ hr₀).mpr (by linarith [ha.2])
    let B : Set (↥J → ℝ) := Set.univ.pi fun j : ↥J ↦ Set.Ioi (clockRate rate j.val * s)
    have hmem_iff (q : (↥J → ℝ) × ContactGraphicalSample W) :
        ψ (a, q) ∈ E₁ ×ˢ Set.univ ↔ q.1 ∈ B := by
      simp only [Set.mem_prod, Set.mem_univ, and_true, E₁, firstMarkEvent, B, Set.mem_ofPred_eq,
        Set.mem_pi, Set.mem_Ioi, ψ, show insertAt (I := I) i₀.val a q.1 i₀ = a by simp [insertAt]]
      have ha2 : a < clockRate rate i₀.val * t := ha.2; simp only [ha.1, ha2, true_and]
      refine ⟨fun h j _ ↦ ?_, fun h j hj ↦ ?_⟩
      · have hne := (Finset.mem_erase.mp j.property).1; have hjI :=
          Finset.mem_of_mem_erase j.property
        have hlt := h ⟨j.val, hjI⟩ (fun heq ↦ hne (congrArg Subtype.val heq))
        rw [show insertAt (I := I) i₀.val a q.1 ⟨j.val, hjI⟩ = q.1 j by simp [insertAt, hne]] at hlt
        dsimp only [s, r₀] at *; linarith [(lt_div_iff₀ (clockRate_pos H hjI)).mp hlt]
      · have hne : j.val ≠ i₀.val := fun heq ↦ hj (Subtype.ext heq)
        have hjJ : j.val ∈ J := Finset.mem_erase.mpr ⟨hne, j.property⟩
        rw [show insertAt (I := I) i₀.val a q.1 j = q.1 ⟨j.val, hjJ⟩ by simp [insertAt, hne]]
        exact (lt_div_iff₀ (clockRate_pos H j.property)).mpr (by
          have hlt : clockRate rate j.val * (a / clockRate rate i₀.val) < q.1 ⟨j.val, hjJ⟩ :=
            h ⟨j.val, hjJ⟩ trivial
          linarith)
    let shift : (↥J → ℝ) → (↥J → ℝ) := fun x' j ↦ x' j - clockRate rate j.val * s
    have hshift : Measurable shift :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const
    let F : (↥J → ℝ) × ContactGraphicalSample W → ℝ :=
      fun q ↦ f (infectedFinset H rate (clockJump H i₀.val ξ) (t - s) (prependFinset J q.1 q.2))
    have hcongr_ae : (fun q : (↥J → ℝ) × ContactGraphicalSample W ↦
        Set.indicator (E₁ ×ˢ Set.univ) G (ψ (a, q))) =ᵐ[μ_J.prod μ_Ω]
        Set.indicator (B ×ˢ Set.univ) (fun q ↦ F (Prod.map shift id q)) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_y] with ⟨x', y⟩ hy
      by_cases hx' : x' ∈ B
      · rw [Set.indicator_of_mem ((hmem_iff (x', y)).mpr hx'),
          Set.indicator_of_mem (s := B ×ˢ Set.univ) ⟨hx', Set.mem_univ _⟩]
        dsimp only [G, F, ψ, shift, Prod.map, id]
        rw [show a = r₀ * s from (mul_div_cancel₀ a hr₀.ne').symm]
        exact congrArg f (infectedFinset_first_mark H rate ξ i₀.property hs hst
          (fun j ↦ hx' j (Set.mem_univ _)) hy)
      · rw [Set.indicator_of_notMem (fun h ↦ hx' ((hmem_iff (x', y)).mp h)),
          Set.indicator_of_notMem (s := B ×ˢ Set.univ) (fun h ↦ hx' h.1)]
    rw [integral_congr_ae hcongr_ae, integral_indicator
        ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).prod MeasurableSet.univ),
      ← Measure.restrict_prod_eq_prod_univ,
      ← integral_map (hshift.prodMap measurable_id).aemeasurable
        (measurable_comp_infectedFinset H rate f _ (measurable_prependFinset J)
          measurable_const).aestronglyMeasurable,
      ← Measure.map_prod_map _ _ hshift measurable_id, Measure.map_id,
      map_sub_restrict_pi_expMeasure_one (fun j : ↥J ↦ clockRate rate j.val * s)
        (fun j ↦ mul_nonneg (clockRate_pos H (Finset.mem_of_mem_erase j.property)).le hs.le),
      Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      smul_eq_mul, integral_prepend_infectedFinset H rate f (clockJump H i₀.val ξ) (t - s) J]
  have hcongr_Ioo : Set.EqOn
      (fun a ↦ Real.exp (-a) * ∫ q : (↥J → ℝ) × ContactGraphicalSample W,
        Set.indicator (E₁ ×ˢ Set.univ) G (ψ (a, q)) ∂(μ_J.prod μ_Ω))
      (fun a ↦ Real.exp (-Λ * (a / r₀)) *
        ∫ ω, f (infectedFinset H rate (clockJump H i₀.val ξ) (t - a / r₀) ω) ∂μ_Ω)
      (Set.Ioo 0 (r₀ * t)) := fun a ha ↦ by
    dsimp only; rw [hinner a ha, ← mul_assoc, ← Real.exp_add]; congr 2
    have hsplit : r₀ + ∑ j ∈ J, clockRate rate j = Λ :=
      Finset.add_sum_erase I (fun j ↦ clockRate rate j) i₀.property
    rw [← Finset.sum_mul, Finset.sum_coe_sort J (fun j ↦ clockRate rate j)]
    linear_combination (mul_div_cancel₀ a hr₀.ne') - (a / r₀) * hsplit
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := Set.Ioo 0 (r₀ * t))
    measurableSet_Ioi.nullMeasurableSet Set.Ioo_subset_Ioi_self (ae_of_all _ fun a ⟨ha, hna⟩ ↦ by
      have hge : r₀ * t ≤ a := by
        simp only [Set.mem_Ioi, Set.mem_Ioo, not_and, not_lt] at ha hna; exact hna ha
      have h0 (q : (↥J → ℝ) × ContactGraphicalSample W) :
          Set.indicator (E₁ ×ˢ Set.univ) G (ψ (a, q)) = 0 := Set.indicator_of_notMem (fun h ↦ by
        have hlt := h.1.2.1; dsimp only [ψ] at hlt
        rw [show insertAt (I := I) i₀.val a q.1 i₀ = a by simp [insertAt]] at hlt; linarith) _
      simp_rw [h0]; rw [integral_zero, mul_zero]),
    setIntegral_congr_fun measurableSet_Ioo hcongr_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mul_nonneg hr₀.le ht)]
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun a ↦ Real.exp (-Λ * (a / r₀)) *
      ∫ ω, f (infectedFinset H rate (clockJump H i₀.val ξ) (t - a / r₀) ω) ∂μ_Ω)
    (a := 0) (b := t) hr₀.ne'
  simp only [mul_zero, mul_div_cancel_left₀ _ hr₀.ne', smul_eq_mul] at hsub
  have hmul := congrArg (r₀ * ·) hsub
  rw [← mul_assoc, mul_inv_cancel₀ hr₀.ne', one_mul] at hmul
  rw [← hmul, ← intervalIntegral.integral_const_mul]; congr 1; funext s; ring

private theorem graphicalExpect_integral_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (f : Finset W → ℝ)
    (ξ : Finset W) {t : ℝ} (ht : 0 ≤ t) :
    let I := activeClocks H rate; let Λ := ∑ i ∈ I, clockRate rate i
    let u (τ : ℝ) (η : Finset W) : ℝ :=
      ∫ ω, f (infectedFinset H rate η τ ω) ∂(contactGraphicalMeasure W)
    Real.exp (Λ * t) * u t ξ = f ξ + ∫ τ in (0 : ℝ)..t,
      Real.exp (Λ * τ) * ∑ i ∈ I, clockRate rate i * u τ (clockJump H i ξ) := by
  intro I Λ u
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ_I : Measure (↥I → ℝ) := Measure.pi fun _ : ↥I ↦ expMeasure 1
  let μ_Ω := contactGraphicalMeasure W
  let E₀ := Set.univ.pi fun i : ↥I ↦ Set.Ioi (clockRate rate i.val * t)
  let G : (↥I → ℝ) × ContactGraphicalSample W → ℝ :=
    fun p ↦ f (infectedFinset H rate ξ t (prependFinset I p.1 p.2))
  have hG_int : Integrable G (μ_I.prod μ_Ω) := integrable_prepend_infectedFinset H rate f ξ t I
  let E₁ (i₀ : ↥I) := firstMarkEvent H rate t i₀
  have hE₀_meas : MeasurableSet E₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hG_decomp : G =ᵐ[μ_I.prod μ_Ω] Set.indicator (E₀ ×ˢ Set.univ) G +
      ∑ i₀ : ↥I, Set.indicator (E₁ i₀ ×ˢ Set.univ) G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cover_firstMark H rate t)] with p hp
    simp only [Pi.add_apply, Finset.sum_apply]
    rcases hp with h0 | h1
    · rw [Set.indicator_of_mem (s := E₀ ×ˢ Set.univ) ⟨h0, Set.mem_univ _⟩, Finset.sum_eq_zero,
        add_zero]
      exact fun i₀ _ ↦ Set.indicator_of_notMem (s := E₁ i₀ ×ˢ Set.univ)
        (fun h ↦ not_lt_of_gt (h0 i₀ (Set.mem_univ _)) h.1.2.1) _
    · rcases Set.mem_iUnion.mp h1 with ⟨i₀, hi₀⟩
      rw [Set.indicator_of_notMem (s := E₀ ×ˢ Set.univ)
          (fun h ↦ not_lt_of_gt (h.1 i₀ (Set.mem_univ _)) hi₀.2.1),
        zero_add, Finset.sum_eq_single i₀]
      · exact (Set.indicator_of_mem (s := E₁ i₀ ×ˢ Set.univ) ⟨hi₀, Set.mem_univ _⟩ G).symm
      · exact fun j _ hji ↦ Set.indicator_of_notMem (s := E₁ j ×ˢ Set.univ)
          (fun h ↦ lt_asymm (h.1.2.2 i₀ hji.symm) (hi₀.2.2 j hji)) _
      · exact fun habs ↦ (habs (Finset.mem_univ _)).elim
  have hterm0 : ∫ p, Set.indicator (E₀ ×ˢ Set.univ) G p ∂(μ_I.prod μ_Ω) =
      Real.exp (-Λ * t) * f ξ := by
    rw [show Set.indicator (E₀ ×ˢ Set.univ) G = Set.indicator (E₀ ×ˢ Set.univ) (fun _ ↦ f ξ) from by
        ext ⟨x, y⟩; by_cases h : (x, y) ∈ E₀ ×ˢ Set.univ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          exact congrArg f (infectedFinset_eq_of_no_mark H rate ξ ht fun i hi ↦ by
            have hi' : i ∈ I := hi
            simpa [prependFinset, hi', consStream] using
              lt_max_of_lt_left (h.1 ⟨i, hi⟩ (Set.mem_univ _)))
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h],
      integral_indicator (hE₀_meas.prod MeasurableSet.univ), setIntegral_const, smul_eq_mul,
      measureReal_def, Measure.prod_prod, measure_univ, mul_one, Measure.pi_pi]
    simp_rw [show ∀ i : ↥I, expMeasure 1 (Set.Ioi (clockRate rate i.val * t)) =
      ENNReal.ofReal (Real.exp (-(clockRate rate i.val * t))) from fun i ↦ by
        rw [measure_Ioi_expMeasure one_pos,
          ite_eq_left (mul_nonneg (clockRate_pos H i.property).le ht), one_mul]]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), Finset.sum_neg_distrib, ← Finset.sum_mul,
      Finset.sum_coe_sort I fun i ↦ clockRate rate i, neg_mul]
  have hsum_all : u t ξ = Real.exp (-Λ * t) * f ξ + ∫ s in (0 : ℝ)..t,
      Real.exp (-Λ * s) * ∑ i ∈ I, clockRate rate i * u (t - s) (clockJump H i ξ) := by
    have hE₁_int (i₀ : ↥I) : Integrable (Set.indicator (E₁ i₀ ×ˢ Set.univ) G) (μ_I.prod μ_Ω) :=
      hG_int.indicator ((measurableSet_firstMarkEvent H rate t i₀).prod MeasurableSet.univ)
    conv_lhs => dsimp only [u]
    rw [← integral_prepend_infectedFinset H rate f ξ t I, integral_congr_ae hG_decomp]
    simp_rw [Pi.add_apply]
    rw [integral_add (hG_int.indicator (hE₀_meas.prod MeasurableSet.univ))
      (integrable_finsetSum' _ fun i₀ _ ↦ hE₁_int i₀),
      show ∫ p, (∑ i₀ : ↥I, Set.indicator (E₁ i₀ ×ˢ Set.univ) G) p ∂(μ_I.prod μ_Ω) =
        ∑ i₀ : ↥I, ∫ p, Set.indicator (E₁ i₀ ×ˢ Set.univ) G p ∂(μ_I.prod μ_Ω) by
          simpa only [Finset.sum_apply] using integral_finsetSum Finset.univ fun i₀ _ ↦ hE₁_int i₀,
      hterm0, Finset.sum_congr rfl fun i₀ _ ↦ integral_firstMark_branch H rate f ξ ht i₀]; congr 1
    rw [← intervalIntegral.integral_finsetSum fun i₀ _ ↦
      ((show IntervalIntegrable (fun s ↦ u (t - s) (clockJump H i₀.val ξ)) volume 0 t by
        simpa using ((intervalIntegrable_of_abs_le (a := 0) (b := t)
          (stronglyMeasurable_graphicalExpect H rate f (clockJump H i₀.val ξ))
          (∑ ζ : Finset W, |f ζ|)
          (ae_of_all _ (abs_graphicalExpect_le H rate f _))).comp_sub_left t).symm).continuousOn_mul
        (show Continuous fun s : ℝ ↦ clockRate rate i₀.val * Real.exp (-Λ * s) by
          fun_prop).continuousOn)]
    congr 1; funext s
    rw [← Finset.sum_coe_sort I fun i ↦ clockRate rate i * u (t - s) (clockJump H i ξ),
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub := intervalIntegral.integral_comp_sub_left (f := fun τ ↦ Real.exp (-Λ * (t - τ)) *
    ∑ i ∈ I, clockRate rate i * u τ (clockJump H i ξ)) (a := (0 : ℝ)) (b := t) t
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub; rw [hsub] at hsum_all
  have hmul := congrArg (Real.exp (Λ * t) * ·) hsum_all
  rw [mul_add, ← mul_assoc, ← Real.exp_add, show Λ * t + -Λ * t = 0 by ring, Real.exp_zero,
    one_mul, ← intervalIntegral.integral_const_mul] at hmul
  rw [hmul]; congr 2; funext τ
  rw [← mul_assoc, ← Real.exp_add, show Λ * t + -Λ * (t - τ) = Λ * τ by ring]

private theorem contactSemigroup_integral_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (rate : ℝ) (f : Finset W → ℝ) (ξ : Finset W) (t : ℝ) :
    let I := activeClocks H rate; let Λ := ∑ i ∈ I, clockRate rate i
    Real.exp (Λ * t) * contactSemigroup H rate t f ξ = f ξ + ∫ τ in (0 : ℝ)..t,
      Real.exp (Λ * τ) *
        ∑ i ∈ I, clockRate rate i * contactSemigroup H rate τ f (clockJump H i ξ) := by
  intro I Λ
  let g (τ : ℝ) : ℝ := Real.exp (Λ * τ) * contactSemigroup H rate τ f ξ
  let g' (τ : ℝ) : ℝ := Real.exp (Λ * τ) *
    ∑ i ∈ I, clockRate rate i * contactSemigroup H rate τ f (clockJump H i ξ)
  have hderiv (τ : ℝ) : HasDerivAt g (g' τ) τ := by
    have h1 : HasDerivAt (fun r ↦ Real.exp (Λ * r)) (Λ * Real.exp (Λ * τ)) τ :=
      (((hasDerivAt_id' τ).const_mul Λ).exp).congr_deriv (by ring)
    refine (h1.mul (hasDerivAt_contactSemigroup H rate f ξ τ)).congr_deriv ?_
    dsimp only [g']; linear_combination -Real.exp (Λ * τ) *
      sum_clockRate_mul_sub H rate (contactSemigroup H rate τ f) ξ
  have hcont : Continuous g' := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_jumpSemigroup_eval (contactJumpRate H rate) f (clockJump H i ξ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    (hcont.intervalIntegrable 0 t)
  simp only [g, mul_zero, Real.exp_zero, one_mul, contactSemigroup_zero] at hftc; linarith

/-- Exact graphical-semigroup bridge on finite simple graphs: for any finite vertex type `W`,
graph `H`, transmission rate `rate`, observable `f : Finset W → ℝ`, initial configuration `ξ`,
and horizon `t ≥ 0`, the expectation of `f` evaluated on the canonical Poisson graphical infected
set equals `contactSemigroup H rate t f ξ`. -/
theorem integral_canonicalHarrisEnv_eq_contactSemigroup {W : Type*} [Fintype W]
    (H : SimpleGraph W) (rate : ℝ) (f : Finset W → ℝ) (ξ : Finset W) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (Finset.univ.filter fun v ↦
        @decide (v ∈ (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t)
          (Classical.propDecidable _)) ∂(contactGraphicalMeasure W) =
      contactSemigroup H rate t f ξ := by
  classical
  let I := activeClocks H rate; let Λ : ℝ := ∑ i ∈ I, clockRate rate i
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun i hi ↦ (clockRate_pos H hi).le
  let u (τ : ℝ) (η : Finset W) : ℝ :=
    ∫ ω, f (infectedFinset H rate η τ ω) ∂(contactGraphicalMeasure W)
  let d (τ : ℝ) (η : Finset W) : ℝ := Real.exp (Λ * τ) * (u τ η - contactSemigroup H rate τ f η)
  let M : ℝ := ∑ ζ : Finset W, |f ζ|; let C : ℝ := Real.exp (Λ * t) * (2 * M)
  have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp (Λ * τ) := by fun_prop
  have hd_sm (η : Finset W) : StronglyMeasurable fun τ : ℝ ↦ d τ η :=
    hexp_cont.stronglyMeasurable.mul ((stronglyMeasurable_graphicalExpect H rate f η).sub
      (continuous_jumpSemigroup_eval (contactJumpRate H rate) f η).stronglyMeasurable)
  have hd_bound (τ : ℝ) (hτ : τ ∈ Set.Icc 0 t) (η : Finset W) : |d τ η| ≤ C := by
    have hM_le (ζ : Finset W) : |f ζ| ≤ M :=
      Finset.single_le_sum (f := fun z ↦ |f z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ζ)
    have hp_le : |contactSemigroup H rate τ f η| ≤ M := abs_le.mpr ⟨by
      simpa using contactSemigroup_mono_fun H rate hτ.1 (f := fun _ ↦ -M) (g := f)
        (fun ζ ↦ neg_le_of_abs_le (hM_le ζ)) η, by
      simpa using contactSemigroup_mono_fun H rate hτ.1 (f := f) (g := fun _ ↦ M)
        (fun ζ ↦ (le_abs_self _).trans (hM_le ζ)) η⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hΛ))
      ((abs_sub _ _).trans (by linarith [abs_graphicalExpect_le H rate f η τ]))
      (abs_nonneg _) (Real.exp_nonneg _)
  have hsum_int {φ : ContactStreamIndex W → ℝ → ℝ} {s : ℝ}
      (hφ : ∀ i ∈ I, IntervalIntegrable (φ i) volume 0 s) :
      IntervalIntegrable (fun τ ↦ ∑ i ∈ I, clockRate rate i * φ i τ) volume 0 s := by
    rw [show (fun τ ↦ ∑ i ∈ I, clockRate rate i * φ i τ) = ∑ i ∈ I, fun τ ↦ clockRate rate i * φ i τ
      from funext fun τ ↦ by simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum I fun i hi ↦ (hφ i hi).const_mul _
  have hd_eq (s : ℝ) (hs : 0 ≤ s) (η : Finset W) :
      d s η = ∫ τ in (0 : ℝ)..s, ∑ i ∈ I, clockRate rate i * d τ (clockJump H i η) := by
    have h1 := graphicalExpect_integral_eq H rate f η hs
    have h2 := contactSemigroup_integral_eq H rate f η s; dsimp only [I, Λ, u] at h1 h2
    rw [show d s η = (∫ τ in (0 : ℝ)..s, Real.exp (Λ * τ) *
        ∑ i ∈ I, clockRate rate i * u τ (clockJump H i η)) -
        (∫ τ in (0 : ℝ)..s, Real.exp (Λ * τ) *
          ∑ i ∈ I, clockRate rate i * contactSemigroup H rate τ f (clockJump H i η)) by
        dsimp only [d]; linarith, ← intervalIntegral.integral_sub]
    · congr 1; funext τ; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; ring
    · exact (hsum_int fun i _ ↦ intervalIntegrable_of_abs_le
        (stronglyMeasurable_graphicalExpect H rate f _) M
        (ae_of_all _ (abs_graphicalExpect_le H rate f _))).continuousOn_mul hexp_cont.continuousOn
    · exact (hexp_cont.mul (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_jumpSemigroup_eval (contactJumpRate H rate) f (clockJump H i η))))
        |>.intervalIntegrable 0 s
  have hiter (n : ℕ) : ∀ s ∈ Set.Icc 0 t, ∀ η : Finset W,
      |d s η| ≤ C * (Λ * s) ^ n / (n.factorial : ℝ) := by
    induction n with
    | zero => intro s hs η; simpa using hd_bound s hs η
    | succ n ih =>
      intro s hs η; rw [hd_eq s hs.1 η]
      have hint_lhs : IntervalIntegrable
          (fun τ ↦ ∑ i ∈ I, clockRate rate i * d τ (clockJump H i η)) volume 0 s :=
        hsum_int fun i _ ↦ intervalIntegrable_of_abs_le (hd_sm (clockJump H i η)) C <| by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
          rw [Set.uIoc_of_le hs.1] at hτ; exact hd_bound τ ⟨hτ.1.le, hτ.2.trans hs.2⟩ _
      refine ((intervalIntegral.abs_integral_le_integral_abs hs.1).trans <|
        intervalIntegral.integral_mono_on hs.1 hint_lhs.abs
          (Continuous.intervalIntegrable
            (u := fun τ ↦ Λ * (C * (Λ * τ) ^ n / (n.factorial : ℝ))) (by fun_prop) 0 s)
          fun τ hτ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun i hi ↦ by
              rw [abs_mul, abs_of_pos (clockRate_pos H hi)]
              exact mul_le_mul_of_nonneg_left
                (ih τ ⟨hτ.1, hτ.2.trans hs.2⟩ (clockJump H i η)) (clockRate_pos H hi).le).trans_eq
              (Finset.sum_mul I _ _).symm).trans_eq ?_
      rw [show (fun τ : ℝ ↦ Λ * (C * (Λ * τ) ^ n / (n.factorial : ℝ))) =
          fun τ ↦ (C * Λ ^ (n + 1) / (n.factorial : ℝ)) * τ ^ n from funext fun τ ↦ by
            rw [mul_pow, pow_succ]; ring,
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
        Nat.factorial_succ, Nat.cast_mul, mul_pow]
      have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast at hn1 ⊢; field_simp [hfn, hn1]
  have hd_zero : d t ξ = 0 := abs_nonpos_iff.mp <| ge_of_tendsto
    (by simpa only [mul_zero, mul_div_assoc] using
      (Real.summable_pow_div_factorial (Λ * t)).tendsto_atTop_zero.const_mul C)
    (Eventually.of_forall fun n ↦ hiter n t ⟨ht, le_rfl⟩ ξ)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd_zero).resolve_left (Real.exp_pos _).ne')

/-- On any finite simple graph `H`, the survival probability of the canonical Poisson graphical
infected set at horizon `t ≥ 0` equals `contactSemigroup H rate t contactSurvObs ξ`. -/
theorem contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup {W : Type*}
    [Fintype W] (H : SimpleGraph W) (rate : ℝ) (ξ : Finset W) {t : ℝ} (ht : 0 ≤ t) :
    (contactGraphicalMeasure W).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t).Nonempty} =
      contactSemigroup H rate t contactSurvObs ξ := by
  rw [← integral_canonicalHarrisEnv_eq_contactSemigroup H rate contactSurvObs ξ ht]
  let S := {ω | ((canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t).Nonempty}
  change (contactGraphicalMeasure W).real S =
    ∫ ω, contactSurvObs (infectedFinset H rate ξ t ω) ∂(contactGraphicalMeasure W)
  rw [show (∫ ω, contactSurvObs (infectedFinset H rate ξ t ω) ∂(contactGraphicalMeasure W)) =
      ∫ ω, Set.indicator S (fun _ ↦ (1 : ℝ)) ω ∂(contactGraphicalMeasure W) from
      congrArg (integral _) <| funext fun ω ↦ by
        by_cases h : ω ∈ S
        · rcases h with ⟨v, hv⟩; rw [Set.indicator_of_mem (show ω ∈ S from ⟨v, hv⟩),
            contactSurvObs_of_nonempty ⟨v, (mem_infectedFinset H rate ξ t ω v).mpr hv⟩]
        · rw [Set.indicator_of_notMem h, show infectedFinset H rate ξ t ω = ∅ from by
            ext v; exact ⟨fun hv ↦ (h ⟨v, (mem_infectedFinset H rate ξ t ω v).mp hv⟩).elim,
              fun hv ↦ (Finset.notMem_empty v hv).elim⟩, contactSurvObs_empty],
    integral_indicator (measurableSet_nonempty_infectedSet H rate (ξ : Set W) (ft := fun _ ↦ t)
      measurable_const), setIntegral_const, smul_eq_mul, mul_one]

/-- On any countable simple graph `G`, the survival probability of the canonical Poisson graphical
infected set starting from a finite set `A` at horizon `t ≥ 0` equals
`exhaustionSurvProb G rate t A`. -/
theorem contactGraphicalMeasure_real_nonempty_infectedSet_eq_exhaustionSurvProb {V : Type*}
    [Countable V] (G : SimpleGraph V) (rate : ℝ) (A : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    (contactGraphicalMeasure V).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t).Nonempty} =
      exhaustionSurvProb G rate t A := by
  classical
  let E := {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t).Nonempty}
  let E_fin (F : Finset V) : Set (ContactGraphicalSample V) :=
    comapGraphicalSample (Subtype.val : ↥(F : Set V) → V) ⁻¹' {ω' |
      ((canonicalHarrisEnv rate ω').infectedSet (G.induce (F : Set V)) rate
        ((@restrictFinset V (F : Set V) F.fintypeCoeSort A : Finset ↥(F : Set V)) :
          Set ↥(F : Set V)) t).Nonempty}
  have hE_fin_prob (F : Finset V) :
      (contactGraphicalMeasure V).real (E_fin F) = finiteSubgraphSurv G rate t F A := by
    let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
    rw [measureReal_def, (measurePreserving_comapGraphicalSample
      (Subtype.val_injective (p := (· ∈ (F : Set V))))).measure_preimage
        (measurableSet_nonempty_infectedSet (G.induce (F : Set V)) rate _ (ft := fun _ ↦ t)
          measurable_const).nullMeasurableSet, ← measureReal_def,
      contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup
        (G.induce (F : Set V)) rate _ ht, finiteSubgraphSurv_def]
  have hE_fin_sub (F : Finset V) : E_fin F ⊆ E := by
    rintro ω ⟨⟨v, hv⟩, ⟨u, hu⟩, huA, hp⟩; rw [canonicalHarrisEnv_comapGraphicalSample] at hp
    let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
    exact ⟨v, u, (mem_restrictFinset (S := (F : Set V))).mp huA,
      hp.map_hom (SimpleGraph.Hom.comap Subtype.val G)⟩
  have hE_fin_mono {F₁ F₂ : Finset V} (hF : F₁ ⊆ F₂) : E_fin F₁ ⊆ E_fin F₂ := by
    rintro ω ⟨⟨v, hv⟩, ⟨u, hu⟩, huA, hp⟩
    simp only [E_fin, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [canonicalHarrisEnv_comapGraphicalSample] at hp ⊢
    let ι := (G.induceHomOfLE (Finset.coe_subset.mpr hF)).toHom
    let _ : Fintype ↥(F₁ : Set V) := F₁.fintypeCoeSort
    let _ : Fintype ↥(F₂ : Set V) := F₂.fintypeCoeSort
    exact ⟨⟨v, hF hv⟩, ⟨u, hF hu⟩, (mem_restrictFinset (S := (F₂ : Set V))).mpr
      ((mem_restrictFinset (S := (F₁ : Set V))).mp huA), (show (((canonicalHarrisEnv rate ω).comap
        Subtype.val).comap ι).HasOpenPath (G.induce (F₁ : Set V)) rate 0 ⟨u, hu⟩ t ⟨v, hv⟩
        from hp).map_hom ι⟩
  refine le_antisymm ?_ ((exhaustionSurvProb_le_iff G rate ht A).mpr fun F _ ↦
    hE_fin_prob F ▸ measureReal_mono (hE_fin_sub F))
  change (contactGraphicalMeasure V).real E ≤ exhaustionSurvProb G rate t A
  rcases isEmpty_or_nonempty V with hV | hV
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A; subst hA
    rw [show E = ∅ from by ext; simp [E], measureReal_empty, exhaustionSurvProb_empty G rate ht]
  · obtain ⟨g, hg⟩ := exists_surjective_nat V
    let F : ℕ → Finset V := fun n ↦ A ∪ (Finset.range n).image g
    have hF_mono : Monotone F := fun _ _ hmn ↦
      Finset.union_subset_union_right (Finset.image_subset_image (Finset.range_mono hmn))
    have hE_eq : E = ⋃ n : ℕ, E_fin (F n) := Set.Subset.antisymm (fun ω ⟨v, u, huA, hp⟩ ↦ by
      obtain ⟨F₀, hu₀, hv₀, hp₀⟩ := HarrisEnv.hasOpenPath_iff_exists_finset_induce.mp hp
      have hex : ∀ x ∈ F₀, ∃ n : ℕ, x ∈ F n := fun x _ ↦ by
        obtain ⟨k, rfl⟩ := hg x; exact ⟨k + 1, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)⟩
      choose idx hidx using hex; let N : ℕ := F₀.attach.sup fun x ↦ idx x.val x.property
      have hF₀N : F₀ ⊆ F N := fun x hx ↦
        hF_mono (Finset.le_sup (f :=
            fun z : ↥F₀ ↦ idx z.val z.property) (Finset.mem_attach F₀ ⟨x, hx⟩))
          (hidx x hx)
      let _ : Fintype ↥(F₀ : Set V) := F₀.fintypeCoeSort
      exact Set.mem_iUnion.mpr ⟨N, hE_fin_mono hF₀N ⟨⟨v, hv₀⟩, ⟨u, hu₀⟩,
        (mem_restrictFinset (S := (F₀ : Set V))).mpr huA,
        by rwa [canonicalHarrisEnv_comapGraphicalSample]⟩⟩)
      (Set.iUnion_subset fun n ↦ hE_fin_sub (F n))
    have htend : Tendsto (fun n ↦ (contactGraphicalMeasure V).real (E_fin (F n))) atTop
        (𝓝 ((contactGraphicalMeasure V).real E)) := by
      rw [hE_eq]; exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (tendsto_measure_iUnion_atTop fun _ _ hmn ↦ hE_fin_mono (hF_mono hmn))
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦
      hE_fin_prob (F n) ▸ le_exhaustionSurvProb G rate ht Finset.subset_union_left)

end FiniteSemigroupBridge

end ProbabilityTheory
