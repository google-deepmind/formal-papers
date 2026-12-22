module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.SourceCoding.ArithmeticCoding
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.Exactness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Process Entropy Rate, Shannon–McMillan–Breiman, and the Cover–King Lower Bound

This module formalizes the process-level Shannon–McMillan–Breiman theorem in nats and bits,
the Cover–King / Barron sequential cross-entropy lower bound for ergodic finite-alphabet
processes, the ergodic limit theorem for stationary finite-memory causal predictors, and
non-degenerate binary Bernoulli witnesses:

1. **Base-$2$ process entropy rate and process Shannon–McMillan–Breiman**:
   `PaperLib.InformationTheory.coordFinpartition`,
   `PaperLib.InformationTheory.processEntropyRate`, and
   `PaperLib.InformationTheory.processEntropyRateBits`, together with the exact cylinder-fiber
   identification for the partition information function, nonnegativity, the alphabet bound
   $\log_2 |A|$, almost-everywhere positivity of realized prefix probabilities, and
   almost-everywhere convergence of $-\frac{1}{n}\log_2 p_n(X_0^{n-1})$ to
   `processEntropyRateBits μ X`.
2. **Cover–King (1978) / Barron (1985) sequential cross-entropy lower bound**:
   for any full-support causal source `src : CausalSource A` and any ergodic finite-alphabet
   process, the likelihood ratio $q_n(X_0^{n-1}) / p_n(X_0^{n-1})$ has expectation at most $1$,
   yielding the unconditional extended-real `liminf` bound
   `PaperLib.InformationTheory.CausalSource`
   `.ae_processEntropyRateBits_le_liminf_ereal_crossEntropyRateBits`, the real-valued `liminf` bound
   `PaperLib.InformationTheory.CausalSource`
   `.ae_processEntropyRateBits_le_liminf_crossEntropyRateBits` (together with its
   uniform-positivity specialization), and the convergent-rate bound
   `PaperLib.InformationTheory.CausalSource.ae_processEntropyRateBits_le_of_tendsto`.
3. **Stationary finite-memory causal predictors**:
   `PaperLib.InformationTheory.CausalSource.ofFiniteMemory` embeds any memory-$M$ predictor
   `(Fin M → A) → PMF A` into `CausalSource A`, and Birkhoff's pointwise ergodic theorem yields
   almost-everywhere convergence of its empirical cross-entropy rate to the stationary expected
   log-loss, bounded below by `processEntropyRateBits μ X`.
4. **Concrete non-degenerate witnesses**:
   on the fair coin-flip Bernoulli shift on `ℕ → Bool`, the process entropy rate is $1$ bit, the
   uniform predictor attains equality $1$, and the biased $(1/4, 3/4)$ predictor converges a.s.
   to a deterministic limit strictly greater than $1$.

## Main declarations

- `PaperLib.InformationTheory.coordFinpartition`,
  `PaperLib.InformationTheory.coordFinpartition_def`,
  `PaperLib.InformationTheory.measurableSet_of_mem_coordFinpartition`,
  `PaperLib.InformationTheory.dynamicalRefinement_coordFinpartition`,
  `PaperLib.InformationTheory.infoFun_pathLaw_dynamicalRefinement_coordFinpartition`
- `PaperLib.InformationTheory.processEntropyRate`,
  `PaperLib.InformationTheory.processEntropyRate_def`,
  `PaperLib.InformationTheory.processEntropyRateBits`,
  `PaperLib.InformationTheory.processEntropyRateBits_def`,
  `PaperLib.InformationTheory.processEntropyRate_nonneg`,
  `PaperLib.InformationTheory.processEntropyRateBits_nonneg`,
  `PaperLib.InformationTheory.processEntropyRateBits_le_logb_card`,
  `PaperLib.InformationTheory.ae_prefixLaw_pos`,
  `PaperLib.InformationTheory.ae_tendsto_neg_log_prefixLaw_div`,
  `PaperLib.InformationTheory.ae_tendsto_neg_logb_prefixLaw_div`
- `PaperLib.InformationTheory.CausalSource.ae_processEntropyRateBits_le_liminf_*`
  (`ereal_crossEntropyRateBits`, `crossEntropyRateBits`, `crossEntropyRateBits_of_pos`, and
  `ae_processEntropyRateBits_le_of_tendsto`)
- `PaperLib.InformationTheory.CausalSource.ofFiniteMemory`,
  `PaperLib.InformationTheory.CausalSource.ofFiniteMemory_def`,
  `PaperLib.InformationTheory.CausalSource.ofFiniteMemory_of_le`,
  `PaperLib.InformationTheory.CausalSource.ofFiniteMemory_of_lt`,
  `PaperLib.InformationTheory.CausalSource.ofFiniteMemory_zero`,
  `PaperLib.InformationTheory.CausalSource.ofFiniteMemory_ne_zero`,
  `PaperLib.InformationTheory.CausalSource.ae_tendsto_crossEntropyRateBits_ofFiniteMemory`,
  `PaperLib.InformationTheory.CausalSource.processEntropyRateBits_le_integral_ofFiniteMemory`
- `PaperLib.InformationTheory.processEntropyRateBits_uniformBoolShift`,
  `PaperLib.InformationTheory.exists_causalSource_uniformBoolShift_eq_processEntropyRateBits`,
  `PaperLib.InformationTheory.exists_causalSource_uniformBoolShift_strict_gt_processEntropyRateBits`

## References

* Chandra Shekhara Kaushik Valmeekam, Krishna Narayanan, Dileep Kalathil, Jean-Francois
  Chamberland, Srinivas Shakkottai, *LLMZip: Lossless Text Compression using Large Language
  Models*, arXiv:2306.04050 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Process entropy rate and process Shannon–McMillan–Breiman -/

section ProcessEntropyRate

private lemma preimage_ofFibers {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (Finpartition.ofFibers g).preimage f = Finpartition.ofFibers (g ∘ f) := by
  ext B
  simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts,
    Function.comp_apply]
  refine ⟨?_, fun ⟨x, h⟩ ↦
    ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  rintro ⟨hB, -, ⟨y, rfl⟩, rfl⟩
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma ofFibers_inf {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] (g₁ : X → κ₁)
    (g₂ : X → κ₂) :
    Finpartition.ofFibers g₁ ⊓ Finpartition.ofFibers g₂ =
      Finpartition.ofFibers fun x ↦ (g₁ x, g₂ x) := by
  ext C
  simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
    Finset.mem_product, Prod.exists, Finpartition.mem_ofFibers_parts]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, _,
    ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, by rw [← h]; ext z; simp [Prod.ext_iff]⟩⟩
  rintro ⟨hC, -, -, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
  obtain ⟨x, hx₁, hx₂⟩ := Set.ne_empty_iff_nonempty.1 hC
  exact ⟨x, by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂; ext; simp [hx₁, hx₂]⟩

private lemma ofFibers_comp_injective {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] {e : κ₁ → κ₂}
    (he : Function.Injective e) (g : X → κ₁) :
    Finpartition.ofFibers (e ∘ g) = Finpartition.ofFibers g := by
  ext s
  simp only [Finpartition.mem_ofFibers_parts, Function.comp_apply]
  refine exists_congr fun x ↦ ?_
  rw [show (e ∘ g) ⁻¹' {e (g x)} = g ⁻¹' {g x} by ext; simp [he.eq_iff]]

/-- Canonical time-zero coordinate partition of path space `ℕ → A` into fibers of `x ↦ x 0`. -/
noncomputable def coordFinpartition (A : Type*) [Finite A] :
    Finpartition (Set.univ : Set (ℕ → A)) :=
  Finpartition.ofFibers fun x : ℕ → A ↦ x 0

/-- Definitional unfolding of `PaperLib.InformationTheory.coordFinpartition`. -/
lemma coordFinpartition_def (A : Type*) [Finite A] :
    coordFinpartition A = Finpartition.ofFibers fun x : ℕ → A ↦ x 0 := by
  rw [coordFinpartition]

/-- Every part of `coordFinpartition A` is measurable when singletons in `A` are measurable. -/
lemma measurableSet_of_mem_coordFinpartition (A : Type*) [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {S : Set (ℕ → A)} (hS : S ∈ (coordFinpartition A).parts) :
    MeasurableSet S := by
  rw [coordFinpartition_def] at hS
  exact Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0) hS

/-- The `n`-fold dynamical refinement of `coordFinpartition A` under the one-sided shift `shift A`
is the partition into `n`-prefix fibers `Finpartition.ofFibers (prefixProj A n)`. -/
theorem dynamicalRefinement_coordFinpartition (A : Type*) [Finite A] (n : ℕ) :
    (coordFinpartition A).dynamicalRefinement (shift A) n =
      Finpartition.ofFibers (prefixProj A n) := by
  induction n with
  | zero =>
    by_cases hne : Nonempty A
    · have huniv : (Set.univ : Set (ℕ → A)) ≠ ⊥ :=
        Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ Classical.arbitrary A, Set.mem_univ _⟩
      ext B
      rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv,
        Finset.mem_singleton, Finpartition.mem_ofFibers_parts]
      have h0 (ω₁ ω₂ : ℕ → A) : prefixProj A 0 ω₁ = prefixProj A 0 ω₂ := funext fun i ↦ i.elim0
      exact ⟨fun h ↦ h ▸ ⟨fun _ ↦ Classical.arbitrary A,
          Set.eq_univ_of_forall fun ω ↦ h0 ω (fun _ ↦ Classical.arbitrary A)⟩,
        fun ⟨ω₀, h⟩ ↦ h.symm.trans (Set.eq_univ_of_forall fun ω ↦ h0 ω ω₀)⟩
    · have hempty : IsEmpty (ℕ → A) := ⟨fun f ↦ hne ⟨f 0⟩⟩
      ext B
      have hB : B = ∅ := Set.eq_empty_of_isEmpty B
      subst hB
      rw [Finpartition.dynamicalRefinement_zero]
      exact ⟨fun h ↦ absurd h (Finpartition.bot_notMem _),
        fun h ↦ absurd h (Finpartition.bot_notMem _)⟩
  | succ n ih =>
    rw [coordFinpartition_def, Finpartition.dynamicalRefinement_succ, ← coordFinpartition_def, ih,
      preimage_ofFibers, coordFinpartition_def, ofFibers_inf]
    have hcomp : prefixProj A (n + 1) =
        (Fin.consEquiv fun _ : Fin (n + 1) ↦ A) ∘
          fun ω : ℕ → A ↦ (ω 0, prefixProj A n (shift A ω)) :=
      funext fun ω ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
    rw [hcomp]
    exact (ofFibers_comp_injective
      (Fin.consEquiv fun _ : Fin (n + 1) ↦ A).injective _).symm

/-- Exact evaluation of the partition information function of the `n`-fold dynamical refinement of
`coordFinpartition A` under `pathLaw μ X` in terms of `prefixLaw μ X n`. -/
theorem infoFun_pathLaw_dynamicalRefinement_coordFinpartition {Ω A : Type*} [MeasurableSpace Ω]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω)
    {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k)) (n : ℕ) (y : ℕ → A) :
    infoFun (pathLaw μ X) ((coordFinpartition A).dynamicalRefinement (shift A) n) y =
      -Real.log ((prefixLaw μ X n).real {prefixProj A n y}) := by
  rw [dynamicalRefinement_coordFinpartition]
  have hmem : prefixProj A n ⁻¹' {prefixProj A n y} ∈
      (Finpartition.ofFibers (prefixProj A n)).parts :=
    Finpartition.mem_ofFibers_parts.mpr ⟨y, rfl⟩
  rw [infoFun_apply_of_mem (pathLaw μ X) hmem (Set.mem_singleton (prefixProj A n y))]
  have hmeas_eval : AEMeasurable (fun ω k ↦ X k ω) μ := (Measurable.of_eval hX).aemeasurable
  have hmap : (pathLaw μ X).real (prefixProj A n ⁻¹' {prefixProj A n y}) =
      (prefixLaw μ X n).real {prefixProj A n y} := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton _),
      map_prefixProj_pathLaw μ hmeas_eval n]
  rw [hmap]

/-- Dynamical entropy rate (in nats per symbol) of a finite-alphabet stochastic process `X`
under `μ`, defined as `dynamicalPartitionEntropy (shift A) (pathLaw μ X) (coordFinpartition A)`. -/
noncomputable def processEntropyRate {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] (μ : Measure Ω) (X : ℕ → Ω → A) : ℝ :=
  dynamicalPartitionEntropy (shift A) (pathLaw μ X) (coordFinpartition A)

/-- Definitional unfolding of `PaperLib.InformationTheory.processEntropyRate`. -/
lemma processEntropyRate_def {Ω A : Type*} [MeasurableSpace Ω] [Finite A] [MeasurableSpace A]
    (μ : Measure Ω) (X : ℕ → Ω → A) :
    processEntropyRate μ X =
      dynamicalPartitionEntropy (shift A) (pathLaw μ X) (coordFinpartition A) := by
  rw [processEntropyRate]

/-- Base-$2$ dynamical entropy rate (in bits per symbol) of a finite-alphabet stochastic process
`X` under `μ`. -/
noncomputable def processEntropyRateBits {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] (μ : Measure Ω) (X : ℕ → Ω → A) : ℝ :=
  processEntropyRate μ X / Real.log 2

/-- Definitional unfolding of `PaperLib.InformationTheory.processEntropyRateBits`. -/
lemma processEntropyRateBits_def {Ω A : Type*} [MeasurableSpace Ω] [Finite A] [MeasurableSpace A]
    (μ : Measure Ω) (X : ℕ → Ω → A) :
    processEntropyRateBits μ X = processEntropyRate μ X / Real.log 2 := by
  rw [processEntropyRateBits]

private lemma isProbabilityMeasure_pathLaw {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (hX : ∀ k, Measurable (X k)) :
    IsProbabilityMeasure (pathLaw μ X) := by
  rw [pathLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval hX).aemeasurable).mpr
    ‹IsProbabilityMeasure μ›

/-- Process entropy rate in nats is nonnegative for any measurable process on a probability
space. -/
theorem processEntropyRate_nonneg {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (hX : ∀ k, Measurable (X k)) :
    0 ≤ processEntropyRate μ X := by
  have := isProbabilityMeasure_pathLaw μ hX
  rw [processEntropyRate_def]
  exact dynamicalPartitionEntropy_nonneg (shift A) (coordFinpartition A)

/-- Process entropy rate in bits is nonnegative for any measurable process on a probability
space. -/
theorem processEntropyRateBits_nonneg {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (hX : ∀ k, Measurable (X k)) :
    0 ≤ processEntropyRateBits μ X := by
  rw [processEntropyRateBits_def]
  exact div_nonneg (processEntropyRate_nonneg μ hX) (Real.log_nonneg (by norm_num))

/-- Process entropy rate in bits is bounded above by `Real.logb 2 (Fintype.card A)` for any
measurable finite-alphabet process on a probability space. -/
theorem processEntropyRateBits_le_logb_card {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k)) :
    processEntropyRateBits μ X ≤ Real.logb 2 (Fintype.card A) := by
  have hprob := isProbabilityMeasure_pathLaw μ hX
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [processEntropyRateBits_def, Real.logb]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have hbdd : BddBelow ((fun n : ℕ ↦
      partitionEntropy (pathLaw μ X) ((coordFinpartition A).dynamicalRefinement (shift A) n) /
        (n : ℝ)) '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)
  have hle_part : processEntropyRate μ X ≤
      partitionEntropy (pathLaw μ X) (coordFinpartition A) := by
    rw [processEntropyRate_def, dynamicalPartitionEntropy_def]
    calc sInf ((fun n : ℕ ↦
            partitionEntropy (pathLaw μ X)
              ((coordFinpartition A).dynamicalRefinement (shift A) n) / (n : ℝ)) '' Set.Ici 1)
        ≤ partitionEntropy (pathLaw μ X)
            ((coordFinpartition A).dynamicalRefinement (shift A) 1) / ((1 : ℕ) : ℝ) :=
          csInf_le hbdd ⟨1, Set.mem_Ici.mpr le_rfl, by simp⟩
      _ = partitionEntropy (pathLaw μ X) (coordFinpartition A) := by
          rw [Finpartition.dynamicalRefinement_one]
          simp
  have hcard_le : (coordFinpartition A).parts.card ≤ Fintype.card A := by
    have hsub : (coordFinpartition A).parts ⊆
        Finset.univ.image (fun a : A ↦ (fun x : ℕ → A ↦ x 0) ⁻¹' {a}) := by
      intro S hS
      rw [coordFinpartition_def, Finpartition.mem_ofFibers_parts] at hS
      obtain ⟨x, rfl⟩ := hS
      exact Finset.mem_image.mpr ⟨x 0, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have huniv_ne : (Set.univ : Set (ℕ → A)) ≠ ⊥ := by
    intro h
    have h1 : (pathLaw μ X) Set.univ = 1 := measure_univ
    rw [h, Set.bot_eq_empty, measure_empty] at h1
    exact zero_ne_one h1
  have hcard_pos : 0 < ((coordFinpartition A).parts.card : ℝ) :=
    Nat.cast_pos.mpr ((coordFinpartition A).parts_nonempty huniv_ne).card_pos
  exact hle_part.trans ((partitionEntropy_le_log_card fun _ hS ↦
    measurableSet_of_mem_coordFinpartition A hS).trans
    (Real.log_le_log hcard_pos (Nat.cast_le.mpr hcard_le)))

/-- Almost every trajectory has strictly positive empirical prefix mass
`(prefixLaw μ X n).real {fun i : Fin n ↦ X i.1 ω}` at every horizon `n : ℕ`. -/
theorem ae_prefixLaw_pos {Ω A : Type*} [MeasurableSpace Ω] [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → A}
    (hX : ∀ k, Measurable (X k)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < (prefixLaw μ X n).real {fun i : Fin n ↦ X i.val ω} := by
  have hmeas_eval : AEMeasurable (fun ω k ↦ X k ω) μ := (Measurable.of_eval hX).aemeasurable
  have hnull : ∀ n : ℕ,
      μ {ω : Ω | (prefixLaw μ X n).real {prefixProj A n (fun k ↦ X k ω)} = 0} = 0 := by
    intro n
    have hset : {ω : Ω | (prefixLaw μ X n).real {prefixProj A n (fun k ↦ X k ω)} = 0} =
        ⋃ w : {w : Fin n → A // (prefixLaw μ X n).real {w} = 0},
          (fun ω ↦ prefixProj A n (fun k ↦ X k ω)) ⁻¹' {w.val} := by
      ext ω
      simp [Set.mem_iUnion]
    rw [hset]
    refine measure_iUnion_null fun w ↦ ?_
    have hmap : μ ((fun ω ↦ prefixProj A n (fun k ↦ X k ω)) ⁻¹' {w.val}) =
        prefixLaw μ X n {w.val} := by
      calc μ ((fun ω ↦ prefixProj A n (fun k ↦ X k ω)) ⁻¹' {w.val})
          = (pathLaw μ X) (prefixProj A n ⁻¹' {w.val}) := by
              rw [pathLaw_def, Measure.map_apply (Measurable.of_eval hX)
                ((measurable_prefixProj n) (measurableSet_singleton w.val))]
              rfl
        _ = ((pathLaw μ X).map (prefixProj A n)) {w.val} :=
              (Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton w.val)).symm
        _ = prefixLaw μ X n {w.val} := by rw [map_prefixProj_pathLaw μ hmeas_eval n]
    rw [hmap]
    exact (measureReal_eq_zero_iff (measure_ne_top (prefixLaw μ X n) {w.val})).mp w.property
  have hAll : ∀ᵐ ω ∂μ, ∀ n : ℕ, (prefixLaw μ X n).real {prefixProj A n (fun k ↦ X k ω)} ≠ 0 :=
    ae_all_iff.mpr fun n ↦ by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using hnull n
  filter_upwards [hAll] with ω hω n
  exact lt_of_le_of_ne measureReal_nonneg (hω n).symm

/-- **Process Shannon–McMillan–Breiman Theorem (nats)**: for any measurable finite-alphabet
process on a probability space whose path law is ergodic for the one-sided shift `shift A`,
$-\frac{1}{n} \log p_n(X_0^{n-1}(\omega)) \to h(X)$ for $\mu$-almost every $\omega$. -/
theorem ae_tendsto_neg_log_prefixLaw_div {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k)) (hErg : Ergodic (shift A) (pathLaw μ X)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      -(1 / (n : ℝ)) * Real.log ((prefixLaw μ X n).real {fun i : Fin n ↦ X i.val ω}))
      atTop (𝓝 (processEntropyRate μ X)) := by
  have hprob := isProbabilityMeasure_pathLaw μ hX
  have hP : ∀ S ∈ (coordFinpartition A).parts, MeasurableSet S := fun _ hS ↦
    measurableSet_of_mem_coordFinpartition A hS
  have hSMB := hErg.ae_tendsto_infoFun_dynamicalRefinement_div hP
  have hmeas_eval : AEMeasurable (fun ω k ↦ X k ω) μ := (Measurable.of_eval hX).aemeasurable
  have hpull : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * infoFun (pathLaw μ X)
        ((coordFinpartition A).dynamicalRefinement (shift A) n) (fun k ↦ X k ω))
      atTop (𝓝 (processEntropyRate μ X)) := by
    rw [processEntropyRate_def]
    exact ae_of_ae_map hmeas_eval hSMB
  filter_upwards [hpull] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [infoFun_pathLaw_dynamicalRefinement_coordFinpartition μ hX n (fun k ↦ X k ω)]
  have hproj : prefixProj A n (fun k ↦ X k ω) = fun i : Fin n ↦ X i.val ω := by
    ext i
    exact prefixProj_apply n (fun k ↦ X k ω) i
  rw [hproj]
  ring

/-- **Process Shannon–McMillan–Breiman Theorem (bits)**: under the hypotheses of
`ae_tendsto_neg_log_prefixLaw_div`, $-\frac{1}{n} \log_2 p_n(X_0^{n-1}(\omega)) \to h_2(X)$ for
$\mu$-almost every $\omega$. -/
theorem ae_tendsto_neg_logb_prefixLaw_div {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k)) (hErg : Ergodic (shift A) (pathLaw μ X)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      -(1 / (n : ℝ)) * Real.logb 2 ((prefixLaw μ X n).real {fun i : Fin n ↦ X i.val ω}))
      atTop (𝓝 (processEntropyRateBits μ X)) := by
  filter_upwards [ae_tendsto_neg_log_prefixLaw_div hX hErg] with ω hω
  have hdiv := hω.div_const (Real.log 2)
  rw [← processEntropyRateBits_def] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [Real.logb]
  ring

end ProcessEntropyRate

/-! ### Cover–King / Barron sequential cross-entropy lower bound -/

section CoverKingLowerBound

private noncomputable def likelihoodRatio {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (X : ℕ → Ω → A) [Fintype A] (src : CausalSource A) (n : ℕ) (ω : Ω) : ℝ :=
  (src.seqPMF n (prefixProj A n (fun k ↦ X k ω))).toReal /
    (prefixLaw μ X n).real {prefixProj A n (fun k ↦ X k ω)}

private lemma likelihoodRatio_nonneg {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (X : ℕ → Ω → A) [Fintype A] (src : CausalSource A) (n : ℕ) (ω : Ω) :
    0 ≤ likelihoodRatio μ X src n ω :=
  div_nonneg ENNReal.toReal_nonneg measureReal_nonneg

private lemma likelihoodRatio_eq_sum_indicator {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] (μ : Measure Ω) (X : ℕ → Ω → A) [Fintype A] (src : CausalSource A)
    (n : ℕ) (ω : Ω) :
    likelihoodRatio μ X src n ω =
      ∑ x : Fin n → A,
        ({ω' : Ω | prefixProj A n (fun k ↦ X k ω') = x}).indicator
          (fun _ ↦ (src.seqPMF n x).toReal / (prefixLaw μ X n).real {x}) ω := by
  classical
  let w : Fin n → A := prefixProj A n (fun k ↦ X k ω)
  rw [Finset.sum_eq_single w]
  · simp [likelihoodRatio, w]
  · intro x _ hxw
    rw [Set.indicator_of_notMem]
    simpa [Set.mem_ofPred_eq, w] using hxw.symm
  · intro hw
    exact absurd (Finset.mem_univ w) hw

private lemma integrable_likelihoodRatio {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k)) (src : CausalSource A) (n : ℕ) :
    Integrable (likelihoodRatio μ X src n) μ := by
  have hproj : Measurable (fun ω ↦ prefixProj A n (fun k ↦ X k ω)) :=
    (measurable_prefixProj n).comp (Measurable.of_eval hX)
  have heq : likelihoodRatio μ X src n = fun ω ↦ ∑ x : Fin n → A,
      ((fun ω' ↦ prefixProj A n (fun k ↦ X k ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (src.seqPMF n x).toReal / (prefixLaw μ X n).real {x}) ω :=
    funext (likelihoodRatio_eq_sum_indicator μ X src n)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun x _ ↦
    (integrable_const _).indicator (hproj (measurableSet_singleton x))

private lemma integral_likelihoodRatio_le_one {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k)) (src : CausalSource A) (n : ℕ) :
    ∫ ω, likelihoodRatio μ X src n ω ∂μ ≤ 1 := by
  have hproj : Measurable (fun ω ↦ prefixProj A n (fun k ↦ X k ω)) :=
    (measurable_prefixProj n).comp (Measurable.of_eval hX)
  have heq : likelihoodRatio μ X src n = fun ω ↦ ∑ x : Fin n → A,
      ((fun ω' ↦ prefixProj A n (fun k ↦ X k ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (src.seqPMF n x).toReal / (prefixLaw μ X n).real {x}) ω :=
    funext (likelihoodRatio_eq_sum_indicator μ X src n)
  rw [heq]
  change ∫ ω, ∑ x : Fin n → A,
      ((fun ω' ↦ prefixProj A n (fun k ↦ X k ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (src.seqPMF n x).toReal / (prefixLaw μ X n).real {x}) ω ∂μ ≤ 1
  rw [integral_finsetSum Finset.univ fun x _ ↦
    (integrable_const _).indicator (hproj (measurableSet_singleton x))]
  have hmeas_eval : AEMeasurable (fun ω k ↦ X k ω) μ := (Measurable.of_eval hX).aemeasurable
  have hterm : ∀ x : Fin n → A,
      (∫ ω, ((fun ω' ↦ prefixProj A n (fun k ↦ X k ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (src.seqPMF n x).toReal / (prefixLaw μ X n).real {x}) ω ∂μ) ≤
        (src.seqPMF n x).toReal := by
    intro x
    rw [integral_indicator_const _ (hproj (measurableSet_singleton x)), smul_eq_mul]
    have hreal : μ.real ((fun ω' ↦ prefixProj A n (fun k ↦ X k ω')) ⁻¹' {x}) =
        (prefixLaw μ X n).real {x} := by
      rw [Measure.real, Measure.real, ← map_prefixProj_pathLaw μ hmeas_eval n,
        Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton x), pathLaw_def,
        Measure.map_apply (Measurable.of_eval hX)
          (measurable_prefixProj n (measurableSet_singleton x))]
      rfl
    rw [hreal]
    by_cases hx : (prefixLaw μ X n).real {x} = 0
    · rw [hx, zero_mul]
      exact ENNReal.toReal_nonneg
    · rw [mul_div_cancel₀ _ hx]
  exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq (PMF.sum_toReal_eq_one (src.seqPMF n))

private lemma ae_eventually_likelihoodRatio_lt_sq {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k)) (src : CausalSource A) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, likelihoodRatio μ X src n ω < (n : ℝ) ^ 2 := by
  let S : ℕ → Set Ω := fun n ↦
    if n = 0 then ∅ else {ω : Ω | (n : ℝ) ^ 2 ≤ likelihoodRatio μ X src n ω}
  have hS_le : ∀ n : ℕ, μ (S n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [S, hn]
    · have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall (likelihoodRatio_nonneg μ X src n))
        (integrable_likelihoodRatio μ hX src n) ((n : ℝ) ^ 2)
      have hint_le : (n : ℝ) ^ 2 * μ.real {ω : Ω | (n : ℝ) ^ 2 ≤ likelihoodRatio μ X src n ω} ≤
          1 := hmarkov.trans (integral_likelihoodRatio_le_one hX src n)
      have hreal_le : μ.real (S n) ≤ 1 / (n : ℝ) ^ 2 := by
        simpa [S, hn, one_div, mul_comm] using (le_div_iff₀' hn_pos).mpr hint_le
      have hof : μ (S n) = ENNReal.ofReal (μ.real (S n)) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (S n))]
      rw [hof]
      exact ENNReal.ofReal_le_ofReal hreal_le
  have hsum_real : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsum_ne_top : (∑' n : ℕ, μ (S n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hS_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hnS hn1
  have hn0 : n ≠ 0 := by omega
  have hnot : ¬ (n : ℝ) ^ 2 ≤ likelihoodRatio μ X src n ω := by
    simpa [S, hn0] using hnS
  exact lt_of_not_ge hnot

private lemma ae_eventually_lower_bound_crossEntropyRateBits {Ω A : Type*} [MeasurableSpace Ω]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k))
    (hErg : Ergodic (shift A) (pathLaw μ X)) (src : CausalSource A)
    (hsrc : ∀ ctx a, src ctx a ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ u : ℕ → ℝ,
      Tendsto u atTop (𝓝 (processEntropyRateBits μ X)) ∧
      (∀ᶠ n : ℕ in atTop, u n ≤ src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω))) := by
  have : Fintype A := Fintype.ofFinite A
  filter_upwards [ae_tendsto_neg_logb_prefixLaw_div hX hErg, ae_prefixLaw_pos hX,
    ae_eventually_likelihoodRatio_lt_sq hX src] with ω hSMB hpos hratio
  refine ⟨fun n : ℕ ↦
    -(1 / (n : ℝ)) * Real.logb 2 ((prefixLaw μ X n).real {fun i : Fin n ↦ X i.val ω}) -
      2 * Real.logb 2 (n : ℝ) / (n : ℝ), ?_, ?_⟩
  · have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hlogb_div : Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun n : ℕ ↦ (2 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)))
          atTop (𝓝 ((2 / Real.log 2) * 0)) := hlog_div.const_mul (2 / Real.log 2)
      rw [mul_zero] at hconst
      refine hconst.congr fun n ↦ ?_
      rw [Real.logb]
      ring
    simpa only [sub_zero] using hSMB.sub hlogb_div
  · filter_upwards [hratio, eventually_ge_atTop 1] with n hn_rat hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let w : Fin n → A := prefixProj A n (fun k ↦ X k ω)
    have hp_pos : 0 < (prefixLaw μ X n).real {w} := hpos n
    have hq_ne : src.seqPMF n w ≠ 0 := (src.seqPMF_ne_zero_iff n w).mpr fun i ↦ hsrc _ _
    have hq_pos : 0 < (src.seqPMF n w).toReal :=
      ENNReal.toReal_pos hq_ne ((src.seqPMF n).apply_ne_top w)
    have hrat_lt : (src.seqPMF n w).toReal / (prefixLaw μ X n).real {w} < (n : ℝ) ^ 2 := by
      simpa [likelihoodRatio, w] using hn_rat
    have hmul_lt : (src.seqPMF n w).toReal < (n : ℝ) ^ 2 * (prefixLaw μ X n).real {w} :=
      (div_lt_iff₀ hp_pos).mp hrat_lt
    have hlogb_lt : Real.logb 2 (src.seqPMF n w).toReal <
        Real.logb 2 ((n : ℝ) ^ 2 * (prefixLaw μ X n).real {w}) :=
      Real.logb_lt_logb one_lt_two hq_pos hmul_lt
    have hlogb_split : Real.logb 2 ((n : ℝ) ^ 2 * (prefixLaw μ X n).real {w}) =
        2 * Real.logb 2 (n : ℝ) + Real.logb 2 ((prefixLaw μ X n).real {w}) := by
      rw [Real.logb_mul (pow_pos hn_pos 2).ne' hp_pos.ne',
        show ((n : ℝ) ^ 2 : ℝ) = (n : ℝ) ^ (2 : ℕ) from rfl, Real.logb_pow]
      norm_num
    rw [hlogb_split] at hlogb_lt
    have hneg_le : -Real.logb 2 ((prefixLaw μ X n).real {w}) - 2 * Real.logb 2 (n : ℝ) ≤
        -Real.logb 2 (src.seqPMF n w).toReal := by linarith
    have hdiv_le : (-Real.logb 2 ((prefixLaw μ X n).real {w}) - 2 * Real.logb 2 (n : ℝ)) /
        (n : ℝ) ≤ -Real.logb 2 (src.seqPMF n w).toReal / (n : ℝ) :=
      div_le_div_of_nonneg_right hneg_le hn_pos.le
    rw [src.neg_logb_seqPMF_div_eq_crossEntropyRateBits hq_ne] at hdiv_le
    have hEqL : -(1 / (n : ℝ)) * Real.logb 2 ((prefixLaw μ X n).real {fun i : Fin n ↦ X i.val ω}) -
        2 * Real.logb 2 (n : ℝ) / (n : ℝ) =
        (-Real.logb 2 ((prefixLaw μ X n).real {w}) - 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) := by
      have hw : (fun i : Fin n ↦ X i.val ω) = w := rfl
      rw [hw]
      ring
    rwa [hEqL]

/-- **Cover–King / Barron Sequential Cross-Entropy Lower Bound (extended-real `liminf` form)**:
for any full-support causal source `src : CausalSource A` and any measurable ergodic
finite-alphabet process on a probability space, the extended-real $\liminf$ of the empirical
cross-entropy rate in bits per symbol is almost surely at least `processEntropyRateBits μ X`. -/
theorem CausalSource.ae_processEntropyRateBits_le_liminf_ereal_crossEntropyRateBits
    {Ω A : Type*} [MeasurableSpace Ω] [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (hX : ∀ k, Measurable (X k)) (hErg : Ergodic (shift A) (pathLaw μ X))
    (src : CausalSource A) (hsrc : ∀ ctx a, src ctx a ≠ 0) :
    ∀ᵐ ω ∂μ, (processEntropyRateBits μ X : EReal) ≤
      Filter.liminf (fun n : ℕ ↦
        (src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω)) : EReal)) atTop := by
  filter_upwards [ae_eventually_lower_bound_crossEntropyRateBits hX hErg src hsrc]
    with ω ⟨u, hu_tend, hu_le⟩
  have hu_ereal : Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 (processEntropyRateBits μ X : EReal)) :=
    EReal.tendsto_coe.mpr hu_tend
  rw [← hu_ereal.liminf_eq]
  exact Filter.liminf_le_liminf (hu_le.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)

/-- **Cover–King / Barron Sequential Cross-Entropy Lower Bound (real `liminf` form)**:
under the hypotheses of `ae_processEntropyRateBits_le_liminf_ereal_crossEntropyRateBits` together
with `IsCoboundedUnder (· ≥ ·)` of the cross-entropy sequence (ruling out divergence to $+\infty$,
for which real-valued `Filter.liminf` totalizes to `0`), the real `Filter.liminf` of
`src.crossEntropyRateBits` is almost surely at least `processEntropyRateBits μ X`. -/
theorem CausalSource.ae_processEntropyRateBits_le_liminf_crossEntropyRateBits
    {Ω A : Type*} [MeasurableSpace Ω] [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (hX : ∀ k, Measurable (X k)) (hErg : Ergodic (shift A) (pathLaw μ X))
    (src : CausalSource A) (hsrc : ∀ ctx a, src ctx a ≠ 0)
    (hcobdd : ∀ᵐ ω ∂μ, Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω)))) :
    ∀ᵐ ω ∂μ, processEntropyRateBits μ X ≤
      Filter.liminf (fun n : ℕ ↦
        src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω))) atTop := by
  filter_upwards [ae_eventually_lower_bound_crossEntropyRateBits hX hErg src hsrc, hcobdd]
    with ω ⟨u, hu_tend, hu_le⟩ hω_cobdd
  rw [← hu_tend.liminf_eq]
  exact Filter.liminf_le_liminf hu_le hu_tend.isBoundedUnder_ge hω_cobdd

/-- **Cover–King / Barron Lower Bound under uniform conditional probability positivity**:
when `src` satisfies `∃ c > 0, ∀ ctx a, c ≤ (src ctx a).toReal`, the real `Filter.liminf` of
`src.crossEntropyRateBits` is almost surely at least `processEntropyRateBits μ X`. -/
theorem CausalSource.ae_processEntropyRateBits_le_liminf_crossEntropyRateBits_of_pos
    {Ω A : Type*} [MeasurableSpace Ω] [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (hX : ∀ k, Measurable (X k)) (hErg : Ergodic (shift A) (pathLaw μ X))
    (src : CausalSource A) (hpos : ∃ c : ℝ, 0 < c ∧ ∀ ctx a, c ≤ (src ctx a).toReal) :
    ∀ᵐ ω ∂μ, processEntropyRateBits μ X ≤
      Filter.liminf (fun n : ℕ ↦
        src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω))) atTop := by
  obtain ⟨c, hc_pos, hc_le⟩ := hpos
  have hsrc : ∀ ctx a, src ctx a ≠ 0 := fun ctx a h0 ↦ by
    have h := hc_le ctx a
    rw [h0, ENNReal.toReal_zero] at h
    exact not_lt_of_ge h hc_pos
  have hcobdd : ∀ᵐ ω ∂μ, Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω))) := by
    refine Filter.Eventually.of_forall fun ω ↦
      Filter.isCoboundedUnder_ge_of_le atTop (x := -Real.logb 2 c) fun n ↦ ?_
    rw [CausalSource.crossEntropyRateBits_def]
    by_cases hn : n = 0
    · subst hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, div_zero]
      have hc1 : c ≤ 1 :=
        (hc_le [] (X 0 ω)).trans (ENNReal.toReal_mono ENNReal.one_ne_top ((src []).coe_le_one _))
      exact neg_nonneg.mpr (Real.logb_nonpos one_lt_two hc_pos.le hc1)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      refine (div_le_iff₀ hn_pos).mpr ?_
      calc ∑ i : Fin n, -Real.logb 2 (src (seqPrefix (prefixProj A n (fun k ↦ X k ω)) i)
            (prefixProj A n (fun k ↦ X k ω) i)).toReal
          ≤ ∑ _ : Fin n, -Real.logb 2 c := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact neg_le_neg ((Real.logb_le_logb one_lt_two hc_pos
              (ENNReal.toReal_pos (hsrc _ _) ((src _).apply_ne_top _))).mpr (hc_le _ _))
        _ = -Real.logb 2 c * (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  exact src.ae_processEntropyRateBits_le_liminf_crossEntropyRateBits hX hErg hsrc hcobdd

/-- **Cover–King / Barron Sequential Cross-Entropy Lower Bound (convergent-rate form)**:
if the empirical cross-entropy rate `src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω))`
converges almost surely to `L ω`, then `processEntropyRateBits μ X ≤ L ω` almost surely. -/
theorem CausalSource.ae_processEntropyRateBits_le_of_tendsto {Ω A : Type*} [MeasurableSpace Ω]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k))
    (hErg : Ergodic (shift A) (pathLaw μ X)) (src : CausalSource A)
    (hsrc : ∀ ctx a, src ctx a ≠ 0) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω))) atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂μ, processEntropyRateBits μ X ≤ L ω := by
  have hcobdd : ∀ᵐ ω ∂μ, Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ src.crossEntropyRateBits (prefixProj A n (fun k ↦ X k ω))) := by
    filter_upwards [hL] with ω hω
    exact hω.isCoboundedUnder_ge
  filter_upwards [src.ae_processEntropyRateBits_le_liminf_crossEntropyRateBits hX hErg hsrc hcobdd,
    hL] with ω hinf hω
  rwa [hω.liminf_eq] at hinf

end CoverKingLowerBound

/-! ### Stationary finite-memory predictors -/

section FiniteMemoryPredictor

/-- Causal sequential probability source induced by a finite-memory Markov predictor
`memPred : (Fin M → A) → PMF A`: for contexts `ctx` of length at least `M`, it applies `memPred`
to the last `M` symbols of `ctx`, and on shorter contexts it defaults to `PMF.uniformFintype A`. -/
noncomputable def CausalSource.ofFiniteMemory {A : Type*} [Fintype A] [Nonempty A] (M : ℕ)
    (memPred : (Fin M → A) → PMF A) : CausalSource A :=
  fun ctx ↦
    if h : M ≤ ctx.length then
      memPred fun j : Fin M ↦ ctx[(ctx.length - M) + j.val]'(by omega)
    else
      PMF.uniformFintype A

/-- Definitional unfolding of `CausalSource.ofFiniteMemory`. -/
lemma CausalSource.ofFiniteMemory_def {A : Type*} [Fintype A] [Nonempty A] (M : ℕ)
    (memPred : (Fin M → A) → PMF A) :
    CausalSource.ofFiniteMemory M memPred = fun ctx ↦
      if h : M ≤ ctx.length then
        memPred fun j : Fin M ↦ ctx[(ctx.length - M) + j.val]'(by omega)
      else
        PMF.uniformFintype A := by
  funext ctx
  rw [CausalSource.ofFiniteMemory]

/-- On contexts of length at least `M`, `CausalSource.ofFiniteMemory M memPred` evaluates
`memPred` on the trailing `M`-symbol window. -/
@[simp, grind =]
lemma CausalSource.ofFiniteMemory_of_le {A : Type*} [Fintype A] [Nonempty A] (M : ℕ)
    (memPred : (Fin M → A) → PMF A) {ctx : List A} (h : M ≤ ctx.length) :
    CausalSource.ofFiniteMemory M memPred ctx =
      memPred fun j : Fin M ↦ ctx[(ctx.length - M) + j.val]'(by omega) := by
  simp [CausalSource.ofFiniteMemory_def, h]

/-- On contexts shorter than `M`, `CausalSource.ofFiniteMemory M memPred` evaluates to the
uniform distribution `PMF.uniformFintype A`. -/
@[simp, grind =]
lemma CausalSource.ofFiniteMemory_of_lt {A : Type*} [Fintype A] [Nonempty A] (M : ℕ)
    (memPred : (Fin M → A) → PMF A) {ctx : List A} (h : ctx.length < M) :
    CausalSource.ofFiniteMemory M memPred ctx = PMF.uniformFintype A := by
  simp [CausalSource.ofFiniteMemory_def, Nat.not_le.mpr h]

/-- A memory-`0` causal source evaluates `memPred Fin.elim0` on every context. -/
lemma CausalSource.ofFiniteMemory_zero {A : Type*} [Fintype A] [Nonempty A]
    (memPred : (Fin 0 → A) → PMF A) (ctx : List A) :
    CausalSource.ofFiniteMemory 0 memPred ctx = memPred Fin.elim0 := by
  rw [CausalSource.ofFiniteMemory_of_le 0 memPred (Nat.zero_le _)]
  congr 1
  exact funext fun j ↦ j.elim0

/-- If `memPred` has full support on every `M`-symbol context, then `ofFiniteMemory M memPred`
has full support on every context `List A`. -/
theorem CausalSource.ofFiniteMemory_ne_zero {A : Type*} [Fintype A] [Nonempty A] {M : ℕ}
    {memPred : (Fin M → A) → PMF A} (hmem : ∀ w a, memPred w a ≠ 0) (ctx : List A) (a : A) :
    CausalSource.ofFiniteMemory M memPred ctx a ≠ 0 := by
  by_cases h : M ≤ ctx.length
  · rw [CausalSource.ofFiniteMemory_of_le M memPred h]
    exact hmem _ a
  · rw [CausalSource.ofFiniteMemory_of_lt M memPred (Nat.lt_of_not_ge h), PMF.uniformFintype_apply]
    simp [ENNReal.natCast_ne_top]

/-- **Ergodic Limit Theorem for Finite-Memory Causal Predictors**: for any measurable ergodic
finite-alphabet process and any full-support memory-`M` predictor `memPred`
(`∀ w a, memPred w a ≠ 0`), the empirical cross-entropy rate of
`CausalSource.ofFiniteMemory M memPred` converges almost surely to the stationary expected
one-step log-loss `∫ y, -Real.logb 2 (memPred (fun j ↦ y j.1) (y M)).toReal ∂(pathLaw μ X)`. -/
theorem CausalSource.ae_tendsto_crossEntropyRateBits_ofFiniteMemory {Ω A : Type*}
    [MeasurableSpace Ω] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k))
    (hErg : Ergodic (shift A) (pathLaw μ X)) (M : ℕ) (memPred : (Fin M → A) → PMF A)
    (hmem : ∀ w a, memPred w a ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (CausalSource.ofFiniteMemory M memPred).crossEntropyRateBits
        (prefixProj A n (fun k ↦ X k ω)))
      atTop (𝓝 (∫ y : ℕ → A,
        -Real.logb 2 (memPred (fun j : Fin M ↦ y j.val) (y M)).toReal ∂(pathLaw μ X))) := by
  have hprob := isProbabilityMeasure_pathLaw μ hX
  let src := CausalSource.ofFiniteMemory M memPred
  let f : (ℕ → A) → ℝ := fun y ↦ -Real.logb 2 (memPred (fun j : Fin M ↦ y j.val) (y M)).toReal
  have hf_meas : Measurable f := by
    let φ : (ℕ → A) → (Fin M → A) × A := fun y ↦ (fun j : Fin M ↦ y j.val, y M)
    have hφ : Measurable φ :=
      Measurable.prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.val)
        (measurable_pi_apply M)
    have hψ : Measurable (fun p : (Fin M → A) × A ↦ -Real.logb 2 (memPred p.1 p.2).toReal) :=
      fun s _ ↦ (Set.toFinite _).measurableSet
    exact hψ.comp hφ
  have hf_bdd : ∃ C : ℝ, ∀ y : ℕ → A, ‖f y‖ ≤ C := by
    let g : (Fin M → A) × A → ℝ := fun p ↦ -Real.logb 2 (memPred p.1 p.2).toReal
    have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦
      neg_nonneg.mpr (Real.logb_nonpos one_lt_two
        (ENNReal.toReal_pos (hmem p.1 p.2) ((memPred p.1).apply_ne_top p.2)).le
        (ENNReal.toReal_mono ENNReal.one_ne_top ((memPred p.1).coe_le_one p.2)))
    have hne : (Finset.univ : Finset ((Fin M → A) × A)).Nonempty := Finset.univ_nonempty
    refine ⟨Finset.univ.sup' hne g, fun y ↦ ?_⟩
    rw [Real.norm_of_nonneg (hg_nonneg (fun j : Fin M ↦ y j.val, y M))]
    exact Finset.le_sup' g (Finset.mem_univ (fun j : Fin M ↦ y j.val, y M))
  obtain ⟨C, hC⟩ := hf_bdd
  have hf_int : Integrable f (pathLaw μ X) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hbirk : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      birkhoffAverage ℝ (shift A) f n (fun k ↦ X k ω))
      atTop (𝓝 (∫ y : ℕ → A, f y ∂(pathLaw μ X))) :=
    ae_of_ae_map (Measurable.of_eval hX).aemeasurable
      (hErg.ae_tendsto_birkhoffAverage_integral hf_int)
  filter_upwards [hbirk] with ω hω
  let path : ℕ → A := fun k ↦ X k ω
  let gterm : ℕ → ℝ := fun r ↦
    -Real.logb 2 (src (List.ofFn fun j : Fin r ↦ path j.val) (path r)).toReal
  let C₀ : ℝ := ∑ r ∈ Finset.range M, gterm r
  have hterm_ge : ∀ k : ℕ, gterm (M + k) = f ((shift A)^[k] path) := by
    intro k
    dsimp only [f, gterm, src]
    rw [CausalSource.ofFiniteMemory_of_le M memPred (by simp)]
    simp only [List.length_ofFn, Nat.add_sub_cancel_left]
    have hwin : (fun j : Fin M ↦
        (List.ofFn fun i : Fin (M + k) ↦ path i.val)[k + j.val]'(by rw [List.length_ofFn]; omega)) =
        fun j : Fin M ↦ ((shift A)^[k] path) j.val := by
      funext j
      rw [List.getElem_ofFn, shift_iterate_apply]
      dsimp only
      congr 1
      omega
    have hpt : path (M + k) = ((shift A)^[k] path) M := by
      rw [shift_iterate_apply]
    rw [hwin, hpt]
  have hrate_eq : ∀ n : ℕ, M ≤ n →
      src.crossEntropyRateBits (prefixProj A n path) =
        C₀ / (n : ℝ) +
          ((n - M : ℕ) : ℝ) / (n : ℝ) * birkhoffAverage ℝ (shift A) f (n - M) path := by
    intro n hn
    rw [CausalSource.crossEntropyRateBits_def]
    have hsum_eq : (∑ i : Fin n, -Real.logb 2
        (src (seqPrefix (prefixProj A n path) i) (prefixProj A n path i)).toReal) =
        ∑ r ∈ Finset.range n, gterm r := by
      have hfin : (∑ i : Fin n, -Real.logb 2
          (src (seqPrefix (prefixProj A n path) i) (prefixProj A n path i)).toReal) =
          ∑ i : Fin n, gterm i.val := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [gterm]
        have hpre : seqPrefix (prefixProj A n path) i =
            List.ofFn fun j : Fin i.val ↦ path j.val := by
          rw [seqPrefix_def]
          rfl
        rw [hpre, prefixProj_apply n path i]
      rw [hfin, Fin.sum_univ_eq_sum_range gterm n]
    rw [hsum_eq]
    nth_rw 1 [show n = M + (n - M) by omega]
    rw [Finset.sum_range_add]
    have hbirk_sum : ∑ k ∈ Finset.range (n - M), gterm (M + k) =
        birkhoffSum (shift A) f (n - M) path := by
      change ∑ k ∈ Finset.range (n - M), gterm (M + k) =
        ∑ k ∈ Finset.range (n - M), f ((shift A)^[k] path)
      exact Finset.sum_congr rfl fun k _ ↦ hterm_ge k
    rw [hbirk_sum, add_div]
    congr 1
    by_cases hnm : n - M = 0
    · simp [hnm]
    · have hnm_ne : ((n - M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnm
      rw [birkhoffAverage, smul_eq_mul]
      (calc birkhoffSum (shift A) f (n - M) path / (n : ℝ)
          = (((n - M : ℕ) : ℝ) / (n : ℝ)) *
              (((n - M : ℕ) : ℝ)⁻¹ * birkhoffSum (shift A) f (n - M) path) := by
              field_simp)
  have hC0_tend : Tendsto (fun n : ℕ ↦ C₀ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcoef_tend : Tendsto (fun n : ℕ ↦ ((n - M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (M : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max M 1)] with n hn
    have hnM : M ≤ n := le_trans (le_max_left M 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right M 1) hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hnM, sub_div, div_self hn_ne]
  have hsub_tend : Tendsto (fun n : ℕ ↦ n - M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + M, fun n hn ↦ by omega⟩
  have havg_tend : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ (shift A) f (n - M) path)
      atTop (𝓝 (∫ y : ℕ → A, f y ∂(pathLaw μ X))) := hω.comp hsub_tend
  have hcomb : Tendsto (fun n : ℕ ↦
      C₀ / (n : ℝ) + ((n - M : ℕ) : ℝ) / (n : ℝ) * birkhoffAverage ℝ (shift A) f (n - M) path)
      atTop (𝓝 (0 + 1 * ∫ y : ℕ → A, f y ∂(pathLaw μ X))) :=
    hC0_tend.add (hcoef_tend.mul havg_tend)
  rw [zero_add, one_mul] at hcomb
  exact hcomb.congr' ((eventually_ge_atTop M).mono fun n hn ↦ (hrate_eq n hn).symm)

/-- For any full-support memory-`M` causal predictor on an ergodic finite-alphabet process,
its stationary expected one-step log-loss is bounded below by `processEntropyRateBits μ X`. -/
theorem CausalSource.processEntropyRateBits_le_integral_ofFiniteMemory {Ω A : Type*}
    [MeasurableSpace Ω] [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → A} (hX : ∀ k, Measurable (X k))
    (hErg : Ergodic (shift A) (pathLaw μ X)) (M : ℕ) {memPred : (Fin M → A) → PMF A}
    (hmem : ∀ w a, memPred w a ≠ 0) :
    processEntropyRateBits μ X ≤
      ∫ y : ℕ → A, -Real.logb 2 (memPred (fun j : Fin M ↦ y j.val)
          (y M)).toReal ∂(pathLaw μ X) := by
  have : Fintype A := Fintype.ofFinite A
  have : Nonempty Ω := by
    by_contra hempty
    have h0 : μ Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty), measure_empty]
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)
  have : Nonempty A := ⟨X 0 (Classical.arbitrary Ω)⟩
  let src := CausalSource.ofFiniteMemory M memPred
  have hsrc : ∀ ctx a, src ctx a ≠ 0 := CausalSource.ofFiniteMemory_ne_zero hmem
  have hae := src.ae_processEntropyRateBits_le_of_tendsto hX hErg hsrc
    (CausalSource.ae_tendsto_crossEntropyRateBits_ofFiniteMemory hX hErg M memPred hmem)
  obtain ⟨_, hω⟩ := hae.exists
  exact hω

end FiniteMemoryPredictor

/-! ### Concrete non-degenerate Bernoulli witnesses -/

section Witnesses

private noncomputable def uniformBoolMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)

private instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  rw [uniformBoolMeasure]
  infer_instance

private noncomputable def biasedBoolPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (1 / 4 : ℝ≥0∞) else (3 / 4 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)])

private lemma biasedBoolPMF_true : (biasedBoolPMF true).toReal = 1 / 4 := by
  change ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4
  rw [ENNReal.toReal_div]
  norm_num

private lemma biasedBoolPMF_false : (biasedBoolPMF false).toReal = 3 / 4 := by
  change ((3 / 4 : ℝ≥0∞)).toReal = 3 / 4
  rw [ENNReal.toReal_div]
  norm_num

private lemma biasedBoolPMF_ne_zero (b : Bool) : biasedBoolPMF b ≠ 0 := by
  cases b <;> simp [biasedBoolPMF]

/-- The fair coin-flip Bernoulli shift on `ℕ → Bool` has base-$2$ process entropy rate `1` bit
per symbol. -/
theorem processEntropyRateBits_uniformBoolShift :
    processEntropyRateBits (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
      (fun k (ω : ℕ → Bool) ↦ ω k) = 1 := by
  let μ := uniformBoolMeasure
  let X : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  have hpath : pathLaw μ X = μ := pathLaw_coord μ
  have hmp : MeasurePreserving (shift Bool) μ μ := by
    have hshift : shift Bool = fun ω i ↦ ω (i + 1) := funext fun ω ↦ funext (shift_apply ω)
    refine ⟨measurable_shift, ?_⟩
    rw [hshift]
    exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective 1)
  have hP : ∀ S ∈ (coordFinpartition Bool).parts, MeasurableSet S := fun _ hS ↦
    measurableSet_of_mem_coordFinpartition Bool hS
  have htend := hmp.tendsto_partitionEntropy_div hP
  have hconst : ∀ n : ℕ, 1 ≤ n →
      partitionEntropy μ ((coordFinpartition Bool).dynamicalRefinement (shift Bool) n) /
        (n : ℝ) = Real.log 2 := by
    intro n hn
    rw [dynamicalRefinement_coordFinpartition]
    have hpart_ent : partitionEntropy μ (Finpartition.ofFibers (prefixProj Bool n)) =
        ∑ w : Fin n → Bool, Real.negMulLog (μ.real (prefixProj Bool n ⁻¹' {w})) := by
      have hparts : (Finpartition.ofFibers (prefixProj Bool n)).parts =
          (Finset.univ.image fun w : Fin n → Bool ↦ prefixProj Bool n ⁻¹' {w}).erase ∅ := by
        ext B
        simp only [Finpartition.mem_ofFibers_parts, Finset.mem_erase, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, rfl⟩, prefixProj Bool n x, rfl⟩
        · rintro ⟨hB, w, rfl⟩
          obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
          exact ⟨x, by simpa using hx ▸ rfl⟩
      rw [partitionEntropy_def, hparts]
      have hdisj : ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
          fun w ↦ prefixProj Bool n ⁻¹' {w} :=
        fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage _
      have heq : (Finset.univ.image fun w : Fin n → Bool ↦ prefixProj Bool n ⁻¹' {w}).erase ∅ =
          (Finset.univ.filter fun w : Fin n → Bool ↦ prefixProj Bool n ⁻¹' {w} ≠ ∅).image
            fun w ↦ prefixProj Bool n ⁻¹' {w} := by
        ext B
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter]
        exact ⟨fun ⟨hB, w, h⟩ ↦ ⟨w, h ▸ hB, h⟩, fun ⟨w, hne, h⟩ ↦ ⟨h ▸ hne, w, h⟩⟩
      have hinj : Set.InjOn (fun w : Fin n → Bool ↦ prefixProj Bool n ⁻¹' {w})
          ↑(Finset.univ.filter fun w : Fin n → Bool ↦ prefixProj Bool n ⁻¹' {w} ≠ ∅) := by
        intro w₁ h₁ w₂ h₂ h12
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
        by_contra hne
        have hd : Disjoint (prefixProj Bool n ⁻¹' {w₁}) (prefixProj Bool n ⁻¹' {w₂}) :=
          hdisj (Finset.mem_coe.mpr (Finset.mem_univ w₁))
            (Finset.mem_coe.mpr (Finset.mem_univ w₂)) hne
        rw [show prefixProj Bool n ⁻¹' {w₁} = prefixProj Bool n ⁻¹' {w₂} from h12] at hd
        exact h₂ (Set.bot_eq_empty ▸ disjoint_self.mp hd)
      rw [heq, Finset.sum_image hinj,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun w : Fin n → Bool ↦ prefixProj Bool n ⁻¹' {w} ≠ ∅),
        Finset.sum_eq_zero (s := Finset.univ.filter
          (fun w : Fin n → Bool ↦ ¬prefixProj Bool n ⁻¹' {w} ≠ ∅))
          fun w hw ↦ by rw [Classical.not_not.mp (Finset.mem_filter.mp hw).2]; simp,
        add_zero]
    have hcyl : ∀ w : Fin n → Bool, μ.real (prefixProj Bool n ⁻¹' {w}) = (1 / 2 : ℝ) ^ n := by
      intro w
      have hpre : prefixProj Bool n ⁻¹' {w} =
          (Finset.range n : Set ℕ).pi fun j ↦ if h : j < n then {w ⟨j, h⟩} else Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
          Finset.mem_range]
        exact ⟨fun hw j hj ↦ by
            rw [dite_eq_left hj, Set.mem_singleton_iff]
            exact congrFun hw ⟨j, hj⟩,
          fun hw ↦ funext fun i ↦ by
            have hi := hw i.val i.isLt
            rwa [dite_eq_left i.isLt, Set.mem_singleton_iff] at hi⟩
      rw [Measure.real, hpre,
        show μ = Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool) from rfl,
        Measure.infinitePi_pi (fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
          (fun _ _ ↦ MeasurableSet.of_discrete), ← Fin.prod_univ_eq_prod_range,
        Finset.prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt], ENNReal.toReal_prod]
      have hpt : ∀ b : Bool, (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := fun b ↦ by
        rw [Measure.real, uniformOn_univ, Measure.count_singleton b, ENNReal.toReal_div,
          ENNReal.toReal_one]
        norm_num
      simp only [← Measure.real_def, hpt, Finset.prod_const, Finset.card_fin]
    rw [hpart_ent]
    simp_rw [hcyl]
    have hnegml : Real.negMulLog ((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ n * ((n : ℝ) * Real.log 2) := by
      rw [Real.negMulLog, Real.log_pow, one_div, Real.log_inv]
      ring
    simp_rw [hnegml, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have hpow2 : ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = 1 := by
      push_cast
      rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero n (by norm_num))]
    rw [← mul_assoc, hpow2, one_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))]
  have hent : processEntropyRate μ X = Real.log 2 := by
    rw [processEntropyRate_def, hpath]
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hconst n hn).symm))
  rw [processEntropyRateBits_def]
  change processEntropyRate μ X / Real.log 2 = 1
  rw [hent, div_self (Real.log_pos one_lt_two).ne']

/-- **Sharpness Witness (Equality)**: on the fair coin-flip Bernoulli shift on `ℕ → Bool`, the
uniform causal predictor `fun _ ↦ PMF.uniformFintype Bool` attains `crossEntropyRateBits = 1`
at every positive horizon and matches `processEntropyRateBits = 1` everywhere. -/
theorem exists_causalSource_uniformBoolShift_eq_processEntropyRateBits :
    ∃ src : CausalSource Bool, (∀ ctx a, src ctx a ≠ 0) ∧
      processEntropyRateBits (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
        (fun k (ω : ℕ → Bool) ↦ ω k) = 1 ∧
      (∀ (n : ℕ) (ω : ℕ → Bool), 1 ≤ n →
        src.crossEntropyRateBits (prefixProj Bool n ω) = 1) ∧
      (∀ ω : ℕ → Bool, Tendsto (fun n : ℕ ↦ src.crossEntropyRateBits (prefixProj Bool n ω))
        atTop (𝓝 (processEntropyRateBits
          (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
          (fun k (ω : ℕ → Bool) ↦ ω k)))) := by
  let src : CausalSource Bool := CausalSource.ofFiniteMemory 0 (fun _ ↦ PMF.uniformFintype Bool)
  have hsrc : ∀ ctx a, src ctx a ≠ 0 := CausalSource.ofFiniteMemory_ne_zero fun _ _ ↦ by simp
  have hent := processEntropyRateBits_uniformBoolShift
  have hpt : ∀ (n : ℕ) (ω : ℕ → Bool), 1 ≤ n →
      src.crossEntropyRateBits (prefixProj Bool n ω) = 1 := by
    intro n ω hn
    rw [CausalSource.crossEntropyRateBits_def]
    have hterm : ∀ i : Fin n,
        -Real.logb 2 (src (seqPrefix (prefixProj Bool n ω) i)
          (prefixProj Bool n ω i)).toReal = 1 := by
      intro i
      dsimp only [src]
      rw [CausalSource.ofFiniteMemory_zero, PMF.uniformFintype_apply, Fintype.card_bool,
        Nat.cast_ofNat, ENNReal.toReal_inv, show ((2 : ℝ≥0∞).toReal) = 2 by norm_num,
        show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num),
        neg_neg]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨src, hsrc, hent, hpt, fun ω ↦ ?_⟩
  rw [hent]
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hpt n ω hn).symm)

/-- **Strict Gap Witness**: on the fair coin-flip Bernoulli shift on `ℕ → Bool`, the biased
constant predictor (`p(true) = 1/4`, `p(false) = 3/4`) has an almost-sure cross-entropy rate limit
`L` strictly greater than `1 = processEntropyRateBits`. -/
theorem exists_causalSource_uniformBoolShift_strict_gt_processEntropyRateBits :
    ∃ (src : CausalSource Bool) (L : ℝ), (∀ ctx a, src ctx a ≠ 0) ∧
      processEntropyRateBits (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
        (fun k (ω : ℕ → Bool) ↦ ω k) = 1 ∧
      1 < L ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)),
        Tendsto (fun n : ℕ ↦ src.crossEntropyRateBits (prefixProj Bool n ω)) atTop (𝓝 L)) := by
  let μ := uniformBoolMeasure
  let X : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  let memPred : (Fin 0 → Bool) → PMF Bool := fun _ ↦ biasedBoolPMF
  let src : CausalSource Bool := CausalSource.ofFiniteMemory 0 memPred
  have hsrc : ∀ ctx a, src ctx a ≠ 0 :=
    CausalSource.ofFiniteMemory_ne_zero fun _ b ↦ biasedBoolPMF_ne_zero b
  have hErg : Ergodic (shift Bool) (pathLaw μ X) := by
    rw [pathLaw_coord μ]
    exact (Measure.isExact_shift_infinitePi_const (uniformOn (Set.univ : Set Bool))).ergodic
  have hlim := CausalSource.ae_tendsto_crossEntropyRateBits_ofFiniteMemory
    (fun k ↦ measurable_pi_apply k) hErg 0 memPred (fun _ b ↦ biasedBoolPMF_ne_zero b)
  let L : ℝ := ∫ y : ℕ → Bool, -Real.logb 2 (memPred (fun j : Fin 0 ↦ y j.val) (y 0)).toReal
    ∂(pathLaw μ X)
  have hL_eq : L = (1 / 2 : ℝ) * (-Real.logb 2 (1 / 4) + -Real.logb 2 (3 / 4)) := by
    dsimp only [L]
    rw [pathLaw_coord μ]
    let g : Bool → ℝ := fun b ↦ -Real.logb 2 (biasedBoolPMF b).toReal
    have hg_eq : (fun y : ℕ → Bool ↦
        -Real.logb 2 (memPred (fun j : Fin 0 ↦ y j.val) (y 0)).toReal) = fun y ↦ g (y 0) := by
      ext y
      simp [g, memPred]
    rw [hg_eq]
    have hmap0 : μ.map (fun y : ℕ → Bool ↦ y 0) = uniformOn (Set.univ : Set Bool) :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) 0
    have hg_meas : Measurable g := fun s _ ↦ (Set.toFinite _).measurableSet
    have hint_map : ∫ y : ℕ → Bool, g (y 0) ∂μ =
        ∫ b : Bool, g b ∂(uniformOn (Set.univ : Set Bool)) := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable]
    rw [hint_map, integral_fintype (f := g) Integrable.of_finite, Fintype.sum_bool]
    have hpt : ∀ b : Bool, (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := fun b ↦ by
      rw [Measure.real, uniformOn_univ, Measure.count_singleton b, ENNReal.toReal_div,
        ENNReal.toReal_one]
      norm_num
    simp only [smul_eq_mul, hpt, g, biasedBoolPMF_true, biasedBoolPMF_false]
    ring
  have hL_gt : 1 < L := by
    rw [hL_eq]
    have hlog_add : Real.logb 2 (1 / 4) + Real.logb 2 (3 / 4) = Real.logb 2 (3 / 16) := by
      rw [← Real.logb_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog_lt : Real.logb 2 (3 / 16) < -2 := by
      refine (Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)).mpr ?_
      have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
      rw [h2]
      norm_num
    linarith
  exact ⟨src, L, hsrc, processEntropyRateBits_uniformBoolShift, hL_gt, hlim⟩

end Witnesses

end PaperLib.InformationTheory
