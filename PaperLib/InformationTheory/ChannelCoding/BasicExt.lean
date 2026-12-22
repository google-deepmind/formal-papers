module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Random Channel Codes, Maximum-Likelihood Decoding, and Feinstein's Bound

This module develops measure-theoretic random channel codes on arbitrary measurable spaces,
the uniform finite message distribution, induced encoder/channel joint distributions, average error
probability, measurable tie-breaking maximum-likelihood decoding, the independent random-codebook
ensemble, and Feinstein's / maximum-likelihood random-coding error bound (in both threshold and
log-likelihood-ratio forms), together with a non-vacuous witness on `Bool`.

## Main declarations

* `InformationTheory.uniformFinMeasure`: uniform probability measure `(M₀ : ℝ≥0∞)⁻¹ • Measure.count`
  on `Fin M₀`.
* `InformationTheory.RandomCode`: data-only structure bundling `seedMeasure : Measure Ω`,
  `enc : Kernel (Ω × Fin M₀) α`, and `dec : Kernel (Ω × β) (Fin M₀)`.
* `InformationTheory.RandomCode.inputJoint`, `InformationTheory.RandomCode.inputDist`,
  `InformationTheory.RandomCode.channelJoint`, `InformationTheory.RandomCode.avgErrorProb`:
  induced input joint law, input marginal, channel joint law, and average error probability, with
  `RandomCode.map_channelJoint_eq_compProd` showing that the `(α × β)` marginal equals
  `c.inputDist ⊗ₘ W`.
* `InformationTheory.mlDecoder`, `InformationTheory.measurable_mlDecoder`: measurable
  smallest-index tie-breaking maximum-likelihood decoder.
* `InformationTheory.randomCodebook`, `InformationTheory.inputDist_randomCodebook`,
  `InformationTheory.avgErrorProb_randomCodebook_ml_le`,
  `InformationTheory.avgErrorProb_randomCodebook_ml_log_le`: independent i.i.d. random codebook
  ensemble and Feinstein / ML random-coding upper bounds.
* `InformationTheory.exists_randomCodebook_bool_witness`: nontrivial binary symmetric channel
  witness on `Bool` achieving `0 < avgErrorProb < 1` and verifying the Feinstein upper bound.

## References

* Adeel Mahmood, Aaron B. Wagner, *Channel Coding for Gaussian Channels With Mean and Variance
  Constraints*, arXiv:2501.10953 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Uniform message measure on `Fin M₀` -/

section UniformFinMeasure

/-- The uniform probability measure on `Fin M₀`, given by `(M₀ : ℝ≥0∞)⁻¹ • Measure.count`.
When `M₀ = 0`, `Fin 0` is empty and this evaluates to the zero measure. -/
noncomputable def uniformFinMeasure (M₀ : ℕ) : Measure (Fin M₀) :=
  (M₀ : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `InformationTheory.uniformFinMeasure`. -/
lemma uniformFinMeasure_def (M₀ : ℕ) :
    uniformFinMeasure M₀ = (M₀ : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- Evaluation of `uniformFinMeasure M₀` on any set `s : Set (Fin M₀)`. -/
@[simp, grind =]
lemma uniformFinMeasure_apply (M₀ : ℕ) (s : Set (Fin M₀)) :
    uniformFinMeasure M₀ s = (M₀ : ℝ≥0∞)⁻¹ * s.encard := by
  rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.of_discrete]

/-- Singleton mass under `uniformFinMeasure M₀`. -/
@[grind =]
lemma uniformFinMeasure_singleton (M₀ : ℕ) (m : Fin M₀) :
    uniformFinMeasure M₀ {m} = (M₀ : ℝ≥0∞)⁻¹ := by
  simp

/-- Real-valued singleton mass under `uniformFinMeasure M₀`. -/
lemma uniformFinMeasure_real_singleton (M₀ : ℕ) (m : Fin M₀) :
    (uniformFinMeasure M₀).real {m} = (M₀ : ℝ)⁻¹ := by
  simp [measureReal_def]

/-- Finite-measure instance for `InformationTheory.uniformFinMeasure M₀`. -/
instance instIsFiniteMeasureUniformFinMeasure (M₀ : ℕ) :
    IsFiniteMeasure (uniformFinMeasure M₀) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_apply, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin,
    ENat.toENNReal_coe]
  rcases Nat.eq_zero_or_pos M₀ with rfl | hM
  · simp
  · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M₀)]
    exact ENNReal.one_lt_top

/-- Probability-measure instance for `InformationTheory.uniformFinMeasure M₀` when `M₀ ≠ 0`. -/
instance instIsProbabilityMeasureUniformFinMeasure (M₀ : ℕ) [NeZero M₀] :
    IsProbabilityMeasure (uniformFinMeasure M₀) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_apply, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M₀)) (ENNReal.natCast_ne_top M₀)

/-- When `0 < M₀`, `uniformFinMeasure M₀` is a probability measure. -/
lemma isProbabilityMeasure_uniformFinMeasure {M₀ : ℕ} (hM : 0 < M₀) :
    IsProbabilityMeasure (uniformFinMeasure M₀) := by
  let _ : NeZero M₀ := ⟨hM.ne'⟩
  exact instIsProbabilityMeasureUniformFinMeasure M₀

/-- Lebesgue integral of a function on `Fin M₀` against `uniformFinMeasure M₀`. -/
lemma lintegral_uniformFinMeasure {M₀ : ℕ} (f : Fin M₀ → ℝ≥0∞) :
    ∫⁻ m, f m ∂uniformFinMeasure M₀ = (M₀ : ℝ≥0∞)⁻¹ * ∑ m : Fin M₀, f m := by
  rw [uniformFinMeasure_def, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

/-- Bochner integral of a real function on `Fin M₀` against `uniformFinMeasure M₀`. -/
lemma integral_uniformFinMeasure {M₀ : ℕ} (f : Fin M₀ → ℝ) :
    ∫ m, f m ∂uniformFinMeasure M₀ = (M₀ : ℝ)⁻¹ * ∑ m : Fin M₀, f m := by
  rw [uniformFinMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_count]

end UniformFinMeasure

/-! ### Random channel codes and induced distributions -/

section RandomCode

/-- A random channel code with `M₀` messages over input space `α`, output space `β`, and
shared randomness space `Ω`: consists of a seed measure `seedMeasure`, an encoder kernel
`enc : Kernel (Ω × Fin M₀) α`, and a decoder kernel `dec : Kernel (Ω × β) (Fin M₀)`. -/
@[ext]
structure RandomCode (α β Ω : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] (M₀ : ℕ) where
  /-- Distribution of the shared encoder/decoder randomness. -/
  seedMeasure : Measure Ω
  /-- Encoder kernel mapping seed and message `(ω, m)` to channel input laws on `α`. -/
  enc : Kernel (Ω × Fin M₀) α
  /-- Decoder kernel mapping seed and channel output `(ω, y)` to decoded message laws. -/
  dec : Kernel (Ω × β) (Fin M₀)

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] {M₀ : ℕ}

/-- The joint distribution of `(ω, m, x)` on `(Ω × Fin M₀) × α` induced by sampling `ω` from
`c.seedMeasure`, `m` uniformly from `Fin M₀`, and `x` from `c.enc (ω, m)`. -/
noncomputable def RandomCode.inputJoint (c : RandomCode α β Ω M₀) :
    Measure ((Ω × Fin M₀) × α) :=
  (c.seedMeasure.prod (uniformFinMeasure M₀)) ⊗ₘ c.enc

/-- Definitional unfolding of `RandomCode.inputJoint`. -/
lemma RandomCode.inputJoint_def (c : RandomCode α β Ω M₀) :
    c.inputJoint = (c.seedMeasure.prod (uniformFinMeasure M₀)) ⊗ₘ c.enc := rfl

/-- The marginal channel input distribution on `α` induced by `c`. -/
noncomputable def RandomCode.inputDist (c : RandomCode α β Ω M₀) : Measure α :=
  c.inputJoint.snd

/-- Definitional unfolding of `RandomCode.inputDist`. -/
lemma RandomCode.inputDist_def (c : RandomCode α β Ω M₀) :
    c.inputDist = c.inputJoint.snd := rfl

/-- The marginal input distribution equals the composition of `c.enc` with the seed-message
product measure. -/
lemma RandomCode.inputDist_eq_comp (c : RandomCode α β Ω M₀)
    [SFinite c.seedMeasure] [IsSFiniteKernel c.enc] :
    c.inputDist = c.enc ∘ₘ (c.seedMeasure.prod (uniformFinMeasure M₀)) := by
  rw [RandomCode.inputDist_def, RandomCode.inputJoint_def, Measure.snd_compProd]

/-- The first marginal of `c.inputJoint` is `c.seedMeasure.prod (uniformFinMeasure M₀)`. -/
@[simp, grind =]
lemma RandomCode.fst_inputJoint (c : RandomCode α β Ω M₀)
    [SFinite c.seedMeasure] [IsMarkovKernel c.enc] :
    c.inputJoint.fst = c.seedMeasure.prod (uniformFinMeasure M₀) := by
  rw [RandomCode.inputJoint_def, Measure.fst_compProd]

/-- `SFinite` instance for `RandomCode.inputJoint`. -/
instance instSFiniteInputJoint (c : RandomCode α β Ω M₀) : SFinite c.inputJoint := by
  rw [RandomCode.inputJoint_def]; infer_instance

/-- Finite-measure instance for `RandomCode.inputJoint`. -/
instance instIsFiniteMeasureInputJoint (c : RandomCode α β Ω M₀)
    [IsFiniteMeasure c.seedMeasure] [IsFiniteKernel c.enc] :
    IsFiniteMeasure c.inputJoint := by
  rw [RandomCode.inputJoint_def]; infer_instance

/-- Probability-measure instance for `RandomCode.inputJoint` when `M₀ ≠ 0`. -/
instance instIsProbabilityMeasureInputJoint (c : RandomCode α β Ω M₀)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [NeZero M₀] :
    IsProbabilityMeasure c.inputJoint := by
  rw [RandomCode.inputJoint_def]; infer_instance

/-- `SFinite` instance for `RandomCode.inputDist`. -/
instance instSFiniteInputDist (c : RandomCode α β Ω M₀) : SFinite c.inputDist := by
  rw [RandomCode.inputDist_def]; infer_instance

/-- Finite-measure instance for `RandomCode.inputDist`. -/
instance instIsFiniteMeasureInputDist (c : RandomCode α β Ω M₀)
    [IsFiniteMeasure c.seedMeasure] [IsFiniteKernel c.enc] :
    IsFiniteMeasure c.inputDist := by
  rw [RandomCode.inputDist_def]; infer_instance

/-- Probability-measure instance for `RandomCode.inputDist` when `M₀ ≠ 0`. -/
instance instIsProbabilityMeasureInputDist (c : RandomCode α β Ω M₀)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [NeZero M₀] :
    IsProbabilityMeasure c.inputDist := by
  rw [RandomCode.inputDist_def]; infer_instance

/-- When `0 < M₀`, `c.inputJoint` is a probability measure. -/
lemma RandomCode.isProbabilityMeasure_inputJoint (c : RandomCode α β Ω M₀)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] (hM : 0 < M₀) :
    IsProbabilityMeasure c.inputJoint := by
  let _ : NeZero M₀ := ⟨hM.ne'⟩
  infer_instance

/-- When `0 < M₀`, `c.inputDist` is a probability measure. -/
lemma RandomCode.isProbabilityMeasure_inputDist (c : RandomCode α β Ω M₀)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] (hM : 0 < M₀) :
    IsProbabilityMeasure c.inputDist := by
  let _ : NeZero M₀ := ⟨hM.ne'⟩
  infer_instance

/-- The joint distribution of `((ω, m, x), y)` on `((Ω × Fin M₀) × α) × β` induced by sending
the encoded input `x` through a channel kernel `W : Kernel α β`. -/
noncomputable def RandomCode.channelJoint (c : RandomCode α β Ω M₀) (W : Kernel α β) :
    Measure (((Ω × Fin M₀) × α) × β) :=
  c.inputJoint ⊗ₘ (W.comap Prod.snd measurable_snd)

/-- Definitional unfolding of `RandomCode.channelJoint`. -/
lemma RandomCode.channelJoint_def (c : RandomCode α β Ω M₀) (W : Kernel α β) :
    c.channelJoint W = c.inputJoint ⊗ₘ (W.comap Prod.snd measurable_snd) := rfl

/-- The first marginal of `c.channelJoint W` is `c.inputJoint`. -/
@[simp, grind =]
lemma RandomCode.fst_channelJoint (c : RandomCode α β Ω M₀) (W : Kernel α β) [IsMarkovKernel W] :
    (c.channelJoint W).fst = c.inputJoint := by
  rw [RandomCode.channelJoint_def, Measure.fst_compProd]

/-- Finite-measure instance for `RandomCode.channelJoint`. -/
instance instIsFiniteMeasureChannelJoint (c : RandomCode α β Ω M₀) (W : Kernel α β)
    [IsFiniteMeasure c.seedMeasure] [IsFiniteKernel c.enc] [IsFiniteKernel W] :
    IsFiniteMeasure (c.channelJoint W) := by
  rw [RandomCode.channelJoint_def]; infer_instance

/-- Probability-measure instance for `RandomCode.channelJoint` when `M₀ ≠ 0`. -/
instance instIsProbabilityMeasureChannelJoint (c : RandomCode α β Ω M₀) (W : Kernel α β)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel W] [NeZero M₀] :
    IsProbabilityMeasure (c.channelJoint W) := by
  rw [RandomCode.channelJoint_def]; infer_instance

/-- When `0 < M₀`, `c.channelJoint W` is a probability measure. -/
lemma RandomCode.isProbabilityMeasure_channelJoint (c : RandomCode α β Ω M₀) (W : Kernel α β)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel W]
    (hM : 0 < M₀) :
    IsProbabilityMeasure (c.channelJoint W) := by
  let _ : NeZero M₀ := ⟨hM.ne'⟩
  infer_instance

/-- **Marginal factorization**: pushing `c.channelJoint W` forward to the `(x, y)` coordinates
recovers `c.inputDist ⊗ₘ W`. -/
@[simp, grind =]
theorem RandomCode.map_channelJoint_eq_compProd (c : RandomCode α β Ω M₀) (W : Kernel α β)
    [IsSFiniteKernel W] :
    (c.channelJoint W).map (fun p ↦ (p.1.2, p.2)) = c.inputDist ⊗ₘ W := by
  have hm : Measurable (fun p : ((Ω × Fin M₀) × α) × β ↦ (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, RandomCode.channelJoint_def,
    Measure.compProd_apply (hs.preimage hm), Measure.compProd_apply hs]
  simp_rw [Kernel.comap_apply]
  rw [RandomCode.inputDist_def, Measure.snd,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
  rfl

/-- Average probability of decoding error of `c` over channel `W`. -/
noncomputable def RandomCode.avgErrorProb (c : RandomCode α β Ω M₀) (W : Kernel α β) : ℝ :=
  ∫ p, (c.dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ) ∂(c.channelJoint W)

/-- Definitional unfolding of `RandomCode.avgErrorProb`. -/
lemma RandomCode.avgErrorProb_def (c : RandomCode α β Ω M₀) (W : Kernel α β) :
    c.avgErrorProb W =
      ∫ p, (c.dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ) ∂(c.channelJoint W) := rfl

private lemma measurable_dec_real_compl_singleton (c : RandomCode α β Ω M₀) :
    Measurable (fun p : ((Ω × Fin M₀) × α) × β ↦ (c.dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ)) := by
  have heq : (fun p : ((Ω × Fin M₀) × α) × β ↦ (c.dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ)) =
      fun p ↦ ∑ m : Fin M₀, if m = p.1.1.2 then (c.dec (p.1.1.1, p.2)).real ({m}ᶜ) else 0 := by
    ext p; simp
  rw [heq]
  refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_eq_fun measurable_const
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
  · exact ((c.dec.measurable_coe (measurableSet_singleton m).compl).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).ennreal_toReal

/-- The average error probability of any random code is nonnegative. -/
theorem RandomCode.avgErrorProb_nonneg (c : RandomCode α β Ω M₀) (W : Kernel α β) :
    0 ≤ c.avgErrorProb W :=
  integral_nonneg fun _ ↦ measureReal_nonneg

/-- The average error probability of any Markov random code over a Markov channel is at most `1`. -/
theorem RandomCode.avgErrorProb_le_one (c : RandomCode α β Ω M₀) (W : Kernel α β)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel c.dec]
    [IsMarkovKernel W] :
    c.avgErrorProb W ≤ 1 := by
  rcases Nat.eq_zero_or_pos M₀ with rfl | hM
  · rw [RandomCode.avgErrorProb_def,
      integral_eq_zero_of_ae (ae_of_all _ fun p ↦ Fin.elim0 p.1.1.2)]
    exact zero_le_one
  · have _ : IsProbabilityMeasure (c.channelJoint W) := c.isProbabilityMeasure_channelJoint W hM
    rw [RandomCode.avgErrorProb_def]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun _ ↦ measureReal_le_one)).trans_eq ?_
    simp

/-- Correct-decoding probability `1 - c.avgErrorProb W` equals the average probability that
`c.dec` outputs the transmitted message `m`. -/
theorem RandomCode.one_sub_avgErrorProb_eq_integral (c : RandomCode α β Ω M₀) (W : Kernel α β)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel c.dec]
    [IsMarkovKernel W] (hM : 0 < M₀) :
    1 - c.avgErrorProb W =
      ∫ p, (c.dec (p.1.1.1, p.2)).real {p.1.1.2} ∂(c.channelJoint W) := by
  have _ : IsProbabilityMeasure (c.channelJoint W) := c.isProbabilityMeasure_channelJoint W hM
  have hint_compl : Integrable
      (fun p : ((Ω × Fin M₀) × α) × β ↦ (c.dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ))
      (c.channelJoint W) :=
    Integrable.of_mem_Icc 0 1 (measurable_dec_real_compl_singleton c).aemeasurable
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have h1 : (1 : ℝ) = ∫ _, (1 : ℝ) ∂(c.channelJoint W) := by simp
  rw [RandomCode.avgErrorProb_def, h1, ← integral_sub (integrable_const 1) hint_compl]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [probReal_compl_eq_one_sub (measurableSet_singleton p.1.1.2), sub_sub_cancel]

end RandomCode

/-! ### Measurable ML decoder and random codebook ensemble -/

section RandomCodebook

/-- Smallest-index tie-breaking maximum-likelihood decoder for score function `w : α → β → ℝ`
and nonempty finite codebook `cb : Fin M₀ → α` (`0 < M₀`). -/
noncomputable def mlDecoder {α β : Type*} (w : α → β → ℝ) {M₀ : ℕ} (hM : 0 < M₀)
    (cb : Fin M₀ → α) (y : β) : Fin M₀ := by
  classical
  exact (Finset.univ.filter (fun m : Fin M₀ ↦ ∀ j : Fin M₀, w (cb j) y ≤ w (cb m) y)).min'
    (by
      obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M₀))
        (fun j ↦ w (cb j) y) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hm j (Finset.mem_univ j)⟩⟩)

/-- Definitional unfolding of `InformationTheory.mlDecoder`. -/
lemma mlDecoder_def {α β : Type*} (w : α → β → ℝ) {M₀ : ℕ} (hM : 0 < M₀)
    (cb : Fin M₀ → α) (y : β) :
    mlDecoder w hM cb y = by
      classical
      exact (Finset.univ.filter (fun m : Fin M₀ ↦ ∀ j : Fin M₀, w (cb j) y ≤ w (cb m) y)).min'
        (by
          obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M₀))
            (fun j ↦ w (cb j) y) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hm j (Finset.mem_univ j)⟩⟩) :=
  rfl

/-- Every codeword score is bounded above by the score of `mlDecoder w hM cb y`. -/
lemma le_mlDecoder {α β : Type*} (w : α → β → ℝ) {M₀ : ℕ} (hM : 0 < M₀)
    (cb : Fin M₀ → α) (y : β) (j : Fin M₀) :
    w (cb j) y ≤ w (cb (mlDecoder w hM cb y)) y := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun m : Fin M₀ ↦ ∀ i : Fin M₀, w (cb i) y ≤ w (cb m) y))
    (by
      obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M₀))
        (fun j ↦ w (cb j) y) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hm j (Finset.mem_univ j)⟩⟩)
  exact (Finset.mem_filter.mp hmem).2 j

/-- If `m` maximizes `w (cb ·) y`, then `mlDecoder w hM cb y ≤ m`. -/
lemma mlDecoder_le_of_forall_le {α β : Type*} (w : α → β → ℝ) {M₀ : ℕ} (hM : 0 < M₀)
    (cb : Fin M₀ → α) (y : β) {m : Fin M₀} (hm : ∀ j : Fin M₀, w (cb j) y ≤ w (cb m) y) :
    mlDecoder w hM cb y ≤ m := by
  classical
  exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)

/-- Exact characterization of `mlDecoder w hM cb y = m`: `m` attains the maximum score and
strictly beats every smaller index `j < m`. -/
theorem mlDecoder_eq_iff {α β : Type*} (w : α → β → ℝ) {M₀ : ℕ} (hM : 0 < M₀)
    (cb : Fin M₀ → α) (y : β) (m : Fin M₀) :
    mlDecoder w hM cb y = m ↔
      (∀ j : Fin M₀, j < m → w (cb j) y < w (cb m) y) ∧
        (∀ j : Fin M₀, w (cb j) y ≤ w (cb m) y) := by
  constructor
  · rintro rfl
    refine ⟨fun j hjm ↦ ?_, fun j ↦ le_mlDecoder w hM cb y j⟩
    by_contra! hle
    have hjmax : ∀ i : Fin M₀, w (cb i) y ≤ w (cb j) y :=
      fun i ↦ (le_mlDecoder w hM cb y i).trans hle
    exact not_le_of_gt hjm (mlDecoder_le_of_forall_le w hM cb y hjmax)
  · rintro ⟨hstrict, hmax⟩
    refine le_antisymm (mlDecoder_le_of_forall_le w hM cb y hmax) ?_
    by_contra! hlt
    exact not_le_of_gt (hstrict _ hlt) (le_mlDecoder w hM cb y m)

/-- Whenever `mlDecoder w hM cb y ≠ m`, there exists another index `j ≠ m` whose codeword
achieves at least the score of codeword `m`. -/
lemma exists_ne_le_of_mlDecoder_ne {α β : Type*} {w : α → β → ℝ} {M₀ : ℕ} {hM : 0 < M₀}
    {cb : Fin M₀ → α} {y : β} {m : Fin M₀} (hne : mlDecoder w hM cb y ≠ m) :
    ∃ j : Fin M₀, j ≠ m ∧ w (cb m) y ≤ w (cb j) y :=
  ⟨mlDecoder w hM cb y, hne, le_mlDecoder w hM cb y m⟩

/-- Product-measurability of `mlDecoder` whenever `Function.uncurry w` is measurable. -/
theorem measurable_mlDecoder {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {w : α → β → ℝ} (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀) :
    Measurable (fun p : (Fin M₀ → α) × β ↦ mlDecoder w hM p.1 p.2) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (fun p : (Fin M₀ → α) × β ↦ mlDecoder w hM p.1 p.2) ⁻¹' {m} =
      (⋂ j ∈ Finset.univ.filter (fun j : Fin M₀ ↦ j < m),
          {p : (Fin M₀ → α) × β | w (p.1 j) p.2 < w (p.1 m) p.2}) ∩
        (⋂ j : Fin M₀, {p : (Fin M₀ → α) × β | w (p.1 j) p.2 ≤ w (p.1 m) p.2}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mlDecoder_eq_iff, mem_inter_iff, mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  rw [hpre]
  have hcomp : ∀ j : Fin M₀, Measurable (fun p : (Fin M₀ → α) × β ↦ w (p.1 j) p.2) := fun j ↦
    hw.comp (f := fun p : (Fin M₀ → α) × β ↦ (p.1 j, p.2))
      (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
  exact MeasurableSet.inter
    (MeasurableSet.biInter
      (Finset.countable_toSet (Finset.univ.filter (fun j : Fin M₀ ↦ j < m))) fun j _ ↦
        measurableSet_lt (hcomp j) (hcomp m))
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hcomp j) (hcomp m))

private lemma measurable_uncurry_eval {α : Type*} [MeasurableSpace α] (M₀ : ℕ) :
    Measurable (fun p : (Fin M₀ → α) × Fin M₀ ↦ p.1 p.2) :=
  measurable_from_prod_countable_left fun m ↦ measurable_pi_apply m

/-- The independent i.i.d. random codebook ensemble drawing `M₀` codewords independently from
`P` and using the measurable tie-breaking ML decoder `mlDecoder w hM`. -/
noncomputable def randomCodebook {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (w : α → β → ℝ) (hw : Measurable (Function.uncurry w))
    {M₀ : ℕ} (hM : 0 < M₀) :
    RandomCode α β (Fin M₀ → α) M₀ where
  seedMeasure := Measure.pi (fun _ : Fin M₀ ↦ P)
  enc := Kernel.deterministic (fun p ↦ p.1 p.2)
    (measurable_from_prod_countable_left fun m ↦ measurable_pi_apply m)
  dec := Kernel.deterministic (fun p ↦ mlDecoder w hM p.1 p.2) (measurable_mlDecoder hw hM)

/-- Seed measure of `randomCodebook`. -/
@[simp, grind =]
lemma randomCodebook_seedMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (w : α → β → ℝ) (hw : Measurable (Function.uncurry w))
    {M₀ : ℕ} (hM : 0 < M₀) :
    (randomCodebook P w hw hM).seedMeasure = Measure.pi (fun _ : Fin M₀ ↦ P) := rfl

/-- Encoder kernel of `randomCodebook`. -/
@[simp, grind =]
lemma randomCodebook_enc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (w : α → β → ℝ) (hw : Measurable (Function.uncurry w))
    {M₀ : ℕ} (hM : 0 < M₀) (p : (Fin M₀ → α) × Fin M₀) :
    (randomCodebook P w hw hM).enc p = Measure.dirac (p.1 p.2) := rfl

/-- Decoder kernel of `randomCodebook`. -/
@[simp, grind =]
lemma randomCodebook_dec {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (w : α → β → ℝ) (hw : Measurable (Function.uncurry w))
    {M₀ : ℕ} (hM : 0 < M₀) (p : (Fin M₀ → α) × β) :
    (randomCodebook P w hw hM).dec p = Measure.dirac (mlDecoder w hM p.1 p.2) := rfl

/-- Probability-measure instance for `(randomCodebook P w hw hM).seedMeasure`. -/
instance instIsProbabilityMeasureRandomCodebookSeed {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α) [IsProbabilityMeasure P]
    (w : α → β → ℝ) (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀) :
    IsProbabilityMeasure (randomCodebook P w hw hM).seedMeasure := by
  rw [randomCodebook_seedMeasure]; infer_instance

/-- Markov kernel instance for `(randomCodebook P w hw hM).enc`. -/
instance instIsMarkovKernelRandomCodebookEnc {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    (w : α → β → ℝ) (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀) :
    IsMarkovKernel (randomCodebook P w hw hM).enc := by
  change IsMarkovKernel (Kernel.deterministic (fun p : (Fin M₀ → α) × Fin M₀ ↦ p.1 p.2)
    (measurable_from_prod_countable_left fun m ↦ measurable_pi_apply m))
  infer_instance

/-- Markov kernel instance for `(randomCodebook P w hw hM).dec`. -/
instance instIsMarkovKernelRandomCodebookDec {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    (w : α → β → ℝ) (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀) :
    IsMarkovKernel (randomCodebook P w hw hM).dec := by
  change IsMarkovKernel (Kernel.deterministic (fun p : (Fin M₀ → α) × β ↦ mlDecoder w hM p.1 p.2)
    (measurable_mlDecoder hw hM))
  infer_instance

/-- The marginal input distribution induced by `randomCodebook P w hw hM` equals `P`. -/
@[simp, grind =]
theorem inputDist_randomCodebook {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (w : α → β → ℝ)
    (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀) :
    (randomCodebook P w hw hM).inputDist = P := by
  have _ : IsProbabilityMeasure (uniformFinMeasure M₀) := isProbabilityMeasure_uniformFinMeasure hM
  ext s hs
  rw [RandomCode.inputDist_eq_comp,
    Measure.bind_apply hs ((randomCodebook P w hw hM).enc.aemeasurable),
    lintegral_prod_symm _ (((randomCodebook P w hw hM).enc.measurable_coe hs).aemeasurable)]
  have hinner : ∀ m : Fin M₀,
      ∫⁻ cb : Fin M₀ → α, (randomCodebook P w hw hM).enc (cb, m) s ∂(Measure.pi fun _ ↦ P) =
        P s := fun m ↦ by
    simp_rw [randomCodebook_enc, Measure.dirac_apply' _ hs]
    rw [← lintegral_map (measurable_one.indicator hs) (measurable_pi_apply m),
      (measurePreserving_eval (fun _ : Fin M₀ ↦ P) m).map_eq, lintegral_indicator_one hs]
  simp_rw [randomCodebook_seedMeasure, hinner, lintegral_const, measure_univ, mul_one]

end RandomCodebook

/-! ### ML random-coding / Feinstein error bound -/

section FeinsteinBound

private lemma lintegral_pi_eval_mul {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {M₀ : ℕ} {j m : Fin M₀} (hjm : j ≠ m)
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ cb : Fin M₀ → α, f (cb j) * g (cb m) ∂(Measure.pi fun _ ↦ P) =
      (∫⁻ x, f x ∂P) * (∫⁻ x, g x ∂P) := by
  have hind : IndepFun (Function.eval j) (Function.eval m) (Measure.pi fun _ : Fin M₀ ↦ P) :=
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hjm
  have hmap := hind.map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
    (measurable_pi_apply m).aemeasurable
  rw [(measurePreserving_eval (fun _ : Fin M₀ ↦ P) j).map_eq,
    (measurePreserving_eval (fun _ : Fin M₀ ↦ P) m).map_eq] at hmap
  have hmp : Measurable (fun cb : Fin M₀ → α ↦ (cb j, cb m)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply m)
  have hmap_int :
      ∫⁻ p : α × α, f p.1 * g p.2 ∂((Measure.pi fun _ : Fin M₀ ↦ P).map (fun cb ↦ (cb j, cb m))) =
        ∫⁻ cb : Fin M₀ → α, f (cb j) * g (cb m) ∂(Measure.pi fun _ ↦ P) :=
    lintegral_map ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) hmp
  rw [← hmap_int, hmap, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

private lemma lintegral_channel_of_randomCodebook_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α) [IsProbabilityMeasure P]
    (W : Kernel α β) [IsMarkovKernel W] (w : α → β → ℝ)
    (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀)
    {f : (Fin M₀ → α) × Fin M₀ × α × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (p.1.1.1, p.1.1.2, p.1.2, p.2) ∂((randomCodebook P w hw hM).channelJoint W) =
      (M₀ : ℝ≥0∞)⁻¹ * ∑ m : Fin M₀,
        ∫⁻ cb : Fin M₀ → α, ∫⁻ y : β, f (cb, m, cb m, y) ∂(W (cb m)) ∂(Measure.pi fun _ ↦ P) := by
  have hf1 : Measurable (fun p : (((Fin M₀ → α) × Fin M₀) × α) × β ↦
      f (p.1.1.1, p.1.1.2, p.1.2, p.2)) :=
    hf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [RandomCode.channelJoint_def, Measure.lintegral_compProd hf1]
  have hstep : Measurable (fun q : ((Fin M₀ → α) × Fin M₀) × α ↦
      ∫⁻ y : β, f (q.1.1, q.1.2, q.2, y) ∂W q.2) := by
    simpa [Kernel.comap_apply] using
      (Measurable.lintegral_kernel_prod_right' (κ := W.comap Prod.snd measurable_snd) hf1)
  simp_rw [Kernel.comap_apply]
  rw [RandomCode.inputJoint_def, Measure.lintegral_compProd hstep]
  have hdirac : ∀ q : (Fin M₀ → α) × Fin M₀,
      ∫⁻ x, ∫⁻ y, f (q.1, q.2, x, y) ∂W x ∂(randomCodebook P w hw hM).enc q =
        ∫⁻ y, f (q.1, q.2, q.1 q.2, y) ∂W (q.1 q.2) := fun q ↦ by
    rw [randomCodebook_enc, lintegral_dirac' _]
    have hq_m : Measurable (fun p : α × β ↦ f (q.1, q.2, p.1, p.2)) :=
      hf.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd)))
    simpa [Kernel.comap_apply] using
      (Measurable.lintegral_kernel_prod_right' (κ := W.comap id measurable_id) hq_m)
  simp_rw [hdirac, randomCodebook_seedMeasure]
  have hmeas_q : Measurable (fun q : (Fin M₀ → α) × Fin M₀ ↦
      ∫⁻ y, f (q.1, q.2, q.1 q.2, y) ∂W (q.1 q.2)) := by
    have hm1 : Measurable (fun p : ((Fin M₀ → α) × Fin M₀) × β ↦
        f (p.1.1, p.1.2, p.1.1 p.1.2, p.2)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          (((measurable_uncurry_eval M₀).comp measurable_fst).prodMk measurable_snd)))
    exact Measurable.lintegral_kernel_prod_right'
      (κ := W.comap (fun q : (Fin M₀ → α) × Fin M₀ ↦ q.1 q.2) (measurable_uncurry_eval M₀)) hm1
  rw [lintegral_prod_symm _ hmeas_q.aemeasurable, lintegral_uniformFinMeasure]

/-- Exact representation of `avgErrorProb` for `randomCodebook` as the uniform average over
messages `m` of `(Measure.pi ... ⊗ₘ W.comap ...).real { ... mlDecoder ≠ m }`. -/
lemma avgErrorProb_randomCodebook {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (W : Kernel α β) [IsMarkovKernel W]
    (w : α → β → ℝ) (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀) :
    (randomCodebook P w hw hM).avgErrorProb W =
      (M₀ : ℝ)⁻¹ * ∑ m : Fin M₀,
        ((Measure.pi fun _ : Fin M₀ ↦ P) ⊗ₘ
          W.comap (fun cb : Fin M₀ → α ↦ cb m) (measurable_pi_apply m)).real
            {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} := by
  have _ : IsProbabilityMeasure ((randomCodebook P w hw hM).channelJoint W) :=
    (randomCodebook P w hw hM).isProbabilityMeasure_channelJoint W hM
  let f : (Fin M₀ → α) × Fin M₀ × α × β → ℝ≥0∞ :=
    fun r ↦ if mlDecoder w hM r.1 r.2.2.2 ≠ r.2.1 then 1 else 0
  have hmeas_ml : Measurable (fun r : (Fin M₀ → α) × Fin M₀ × α × β ↦
      mlDecoder w hM r.1 r.2.2.2) :=
    (measurable_mlDecoder hw hM).comp
      (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hmeas_f : Measurable f :=
    Measurable.ite (measurableSet_eq_fun hmeas_ml (measurable_fst.comp measurable_snd)).compl
      measurable_const measurable_const
  have hdec : ∀ p : (((Fin M₀ → α) × Fin M₀) × α) × β,
      ENNReal.ofReal (((randomCodebook P w hw hM).dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ)) =
        f (p.1.1.1, p.1.1.2, p.1.2, p.2) := fun p ↦ by
    rw [randomCodebook_dec, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    by_cases hne : mlDecoder w hM p.1.1.1 p.2 = p.1.1.2 <;> simp [f, hne]
  have hint_lhs : Integrable (fun p : (((Fin M₀ → α) × Fin M₀) × α) × β ↦
      ((randomCodebook P w hw hM).dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ))
      ((randomCodebook P w hw hM).channelJoint W) := by
    refine Integrable.of_mem_Icc 0 1 ?_
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    have : (fun p : (((Fin M₀ → α) × Fin M₀) × α) × β ↦
        ((randomCodebook P w hw hM).dec (p.1.1.1, p.2)).real ({p.1.1.2}ᶜ)) =
        fun p ↦ if mlDecoder w hM p.1.1.1 p.2 ≠ p.1.1.2 then (1 : ℝ) else 0 := by
      ext p
      rw [randomCodebook_dec, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      by_cases hne : mlDecoder w hM p.1.1.1 p.2 = p.1.1.2 <;> simp [hne]
    rw [this]
    exact Measurable.aemeasurable <| Measurable.ite
      (measurableSet_eq_fun ((measurable_mlDecoder hw hM).comp
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
        (measurable_snd.comp (measurable_fst.comp measurable_fst))).compl
      measurable_const measurable_const
  have hofReal : ENNReal.ofReal ((randomCodebook P w hw hM).avgErrorProb W) =
      ∫⁻ p, f (p.1.1.1, p.1.1.2, p.1.2, p.2)
        ∂((randomCodebook P w hw hM).channelJoint W) := by
    rw [RandomCode.avgErrorProb_def,
      ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun p ↦ hdec p
  rw [lintegral_channel_of_randomCodebook_eq P W w hw hM hmeas_f] at hofReal
  have hterm : ∀ m : Fin M₀,
      ∫⁻ cb : Fin M₀ → α, ∫⁻ y : β, f (cb, m, cb m, y) ∂(W (cb m)) ∂(Measure.pi fun _ ↦ P) =
        ((Measure.pi fun _ : Fin M₀ ↦ P) ⊗ₘ
          W.comap (fun cb : Fin M₀ → α ↦ cb m) (measurable_pi_apply m))
            {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} := fun m ↦ by
    have hsm : MeasurableSet {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} :=
      (measurableSet_eq_fun (measurable_mlDecoder hw hM) measurable_const).compl
    rw [Measure.compProd_apply hsm]
    refine lintegral_congr fun cb ↦ ?_
    rw [Kernel.comap_apply, ← lintegral_indicator_one (measurable_prodMk_left hsm)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hne : mlDecoder w hM cb y = m <;> simp [f, hne]
  simp_rw [hterm] at hofReal
  have hreal := congrArg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal (RandomCode.avgErrorProb_nonneg _ _), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hreal
  simpa [measureReal_def] using hreal

/-- **Feinstein / Maximum-Likelihood Random-Coding Upper Bound**: for any input probability
measure `P`, Markov channel `W` with measurable `μ`-density `w ≥ 0`, codebook size `M₀ > 0`, and
threshold `τ > 0`, the average error probability of `randomCodebook P w hw hM` satisfies
`(randomCodebook P w hw hM).avgErrorProb W ≤ (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * ∫ x, w x p.2 ∂P} +
  ((M₀ - 1 : ℕ) : ℝ) / τ`. -/
theorem avgErrorProb_randomCodebook_ml_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} [IsProbabilityMeasure P] {W : Kernel α β} [IsMarkovKernel W]
    {μ : Measure β} [SigmaFinite μ] {w : α → β → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hW : ∀ x, W x = μ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    {M₀ : ℕ} (hM : 0 < M₀) {τ : ℝ} (hτ : 0 < τ) :
    (randomCodebook P w hw_meas hM).avgErrorProb W ≤
      (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * ∫ x, w x p.2 ∂P} + ((M₀ - 1 : ℕ) : ℝ) / τ := by
  let qReal : β → ℝ := fun y ↦ ∫ x, w x y ∂P
  let qEnn : β → ℝ≥0∞ := fun y ↦ ∫⁻ x, ENNReal.ofReal (w x y) ∂P
  have hqReal_meas : Measurable qReal :=
    (MeasureTheory.StronglyMeasurable.integral_prod_left' hw_meas.stronglyMeasurable).measurable
  have hqEnn_meas : Measurable qEnn :=
    Measurable.lintegral_prod_left (μ := P) (f := fun x y ↦ ENNReal.ofReal (w x y))
      hw_meas.ennreal_ofReal
  have hqEnn_int : ∫⁻ y, qEnn y ∂μ = 1 := by
    have hswap : ∫⁻ y, qEnn y ∂μ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (w x y) ∂μ ∂P :=
      (lintegral_lintegral_swap (hw_meas.ennreal_ofReal).aemeasurable).symm
    have hinner : ∀ x : α, ∫⁻ y, ENNReal.ofReal (w x y) ∂μ = 1 := fun x ↦ by
      have h := measure_univ (μ := W x)
      rwa [hW x, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [hswap]
    simp_rw [hinner, lintegral_const, measure_univ, one_mul]
  have hq_eq : ∀ᵐ y ∂μ, Integrable (fun x ↦ w x y) P ∧ qEnn y = ENNReal.ofReal (qReal y) := by
    filter_upwards [ae_lt_top hqEnn_meas (by rw [hqEnn_int]; exact ENNReal.one_ne_top)] with y hy
    have hw_y : Measurable (fun x ↦ w x y) :=
      hw_meas.comp (f := fun x : α ↦ (x, y)) (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun x ↦ w x y) P :=
      ⟨hw_y.aestronglyMeasurable, by
        simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (hw_nonneg _ y)] using hy⟩
    exact ⟨hint, (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ hw_nonneg x y)).symm⟩
  have hbad_meas : MeasurableSet {p : α × β | w p.1 p.2 ≤ τ * qReal p.2} :=
    measurableSet_le hw_meas (measurable_const.mul (hqReal_meas.comp measurable_snd))
  have hgood_meas : ∀ y : β, MeasurableSet {x : α | τ * qReal y < w x y} := fun y ↦
    measurableSet_lt measurable_const
      (hw_meas.comp (f := fun x : α ↦ (x, y)) (measurable_id.prodMk measurable_const))
  have hpair_meas : ∀ j : Fin M₀,
      MeasurableSet {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2} := fun j ↦
    measurableSet_lt (measurable_const.mul (hqReal_meas.comp measurable_snd))
      (hw_meas.comp (f := fun q : (Fin M₀ → α) × β ↦ (q.1 j, q.2))
        (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd))
  have hterm_le : ∀ m : Fin M₀,
      ((Measure.pi fun _ : Fin M₀ ↦ P) ⊗ₘ
        W.comap (fun cb : Fin M₀ → α ↦ cb m) (measurable_pi_apply m)).real
          {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} ≤
        (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * qReal p.2} + ((M₀ - 1 : ℕ) : ℝ) / τ := by
    intro m
    let μm : Measure ((Fin M₀ → α) × β) :=
      (Measure.pi fun _ : Fin M₀ ↦ P) ⊗ₘ
        W.comap (fun cb : Fin M₀ → α ↦ cb m) (measurable_pi_apply m)
    have hsub : {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} ⊆
        {q : (Fin M₀ → α) × β | w (q.1 m) q.2 ≤ τ * qReal q.2} ∪
          ⋃ j ∈ Finset.univ.filter (fun j : Fin M₀ ↦ j ≠ m),
            {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2} := by
      intro q hq
      by_cases hbad : w (q.1 m) q.2 ≤ τ * qReal q.2
      · exact Or.inl hbad
      · refine Or.inr (Set.mem_iUnion₂.mpr ?_)
        obtain ⟨j, hjm, hjle⟩ := exists_ne_le_of_mlDecoder_ne hq
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, (not_le.mp hbad).trans_le hjle⟩
    have hbad_eq : μm.real {q : (Fin M₀ → α) × β | w (q.1 m) q.2 ≤ τ * qReal q.2} =
        (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * qReal p.2} := by
      have hm' : Measurable (fun q : (Fin M₀ → α) × β ↦ (q.1 m, q.2)) :=
        ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
      have hmap : μm.map (fun q : (Fin M₀ → α) × β ↦ (q.1 m, q.2)) = P ⊗ₘ W := by
        ext s hs
        rw [Measure.map_apply hm' hs, Measure.compProd_apply (hs.preimage hm'),
          Measure.compProd_apply hs]
        simp_rw [Kernel.comap_apply]
        have hmap_int := lintegral_map (μ := Measure.pi fun _ : Fin M₀ ↦ P)
          (Kernel.measurable_kernel_prodMk_left (κ := W) hs) (measurable_pi_apply m)
        rw [(measurePreserving_eval (fun _ : Fin M₀ ↦ P) m).map_eq] at hmap_int
        exact hmap_int.symm
      rw [← hmap, map_measureReal_apply hm' hbad_meas]
      rfl
    have hpair_le : ∀ j : Fin M₀, j ≠ m →
        μm.real {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2} ≤ 1 / τ := by
      intro j hjm
      have hmeasure_le : μm {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2} ≤
          ENNReal.ofReal (1 / τ) := by
        rw [Measure.compProd_apply (hpair_meas j)]
        have hstep1 : ∀ cb : Fin M₀ → α,
            (W.comap (fun cb : Fin M₀ → α ↦ cb m) (measurable_pi_apply m) cb)
              (Prod.mk cb ⁻¹' {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2}) =
              ∫⁻ y, (if τ * qReal y < w (cb j) y then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (w (cb m) y) ∂μ := fun cb ↦ by
          rw [Kernel.comap_apply, hW (cb m),
            withDensity_apply _ (measurable_prodMk_left (hpair_meas j)),
            ← lintegral_indicator (measurable_prodMk_left (hpair_meas j))]
          refine lintegral_congr fun y ↦ ?_
          by_cases hlt : τ * qReal y < w (cb j) y <;> simp [hlt, mul_comm]
        simp_rw [hstep1]
        have hm1 : Measurable (fun p : (Fin M₀ → α) × β ↦
            if τ * qReal p.2 < w (p.1 j) p.2 then (1 : ℝ≥0∞) else 0) :=
          Measurable.ite (hpair_meas j) measurable_const measurable_const
        have hm2 : Measurable (fun p : (Fin M₀ → α) × β ↦ ENNReal.ofReal (w (p.1 m) p.2)) :=
          (hw_meas.comp (f := fun p : (Fin M₀ → α) × β ↦ (p.1 m, p.2))
            (((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
        rw [lintegral_lintegral_swap (hm1.mul hm2).aemeasurable]
        have hinner_eq : ∀ y : β,
            ∫⁻ cb : Fin M₀ → α, (if τ * qReal y < w (cb j) y then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (w (cb m) y) ∂(Measure.pi fun _ ↦ P) =
              P {x : α | τ * qReal y < w x y} * qEnn y := fun y ↦ by
          have hf1 : Measurable (fun x : α ↦ if τ * qReal y < w x y then (1 : ℝ≥0∞) else 0) :=
            Measurable.ite (hgood_meas y) measurable_const measurable_const
          have hf2 : Measurable (fun x : α ↦ ENNReal.ofReal (w x y)) :=
            (hw_meas.comp (f := fun x : α ↦ (x, y))
              (measurable_id.prodMk measurable_const)).ennreal_ofReal
          rw [lintegral_pi_eval_mul P hjm hf1 hf2]
          congr 1
          rw [← lintegral_indicator_one (hgood_meas y)]
          refine lintegral_congr fun x ↦ ?_
          by_cases hlt : τ * qReal y < w x y <;> simp [hlt]
        simp_rw [hinner_eq]
        have hmarkov : ∀ᵐ y ∂μ, P {x : α | τ * qReal y < w x y} * qEnn y ≤
            ENNReal.ofReal (1 / τ) * qEnn y := by
          filter_upwards [hq_eq] with y ⟨hint, hqenn⟩
          rcases eq_or_lt_of_le (integral_nonneg fun x ↦ hw_nonneg x y : 0 ≤ qReal y) with
              hq0 | hqpos
          · have hqenn0 : qEnn y = 0 := by
              rw [hqenn, show qReal y = 0 from hq0.symm, ENNReal.ofReal_zero]
            simp [hqenn0]
          · have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun x ↦ hw_nonneg x y)
              hint (τ * qReal y)
            have hle_real : P.real {x : α | τ * qReal y < w x y} ≤ 1 / τ := by
              have hmono : P.real {x : α | τ * qReal y < w x y} ≤
                  P.real {x : α | τ * qReal y ≤ w x y} :=
                measureReal_mono fun _ (hlt : τ * qReal y < _) ↦ le_of_lt hlt
              have hdiv : (τ * qReal y) * P.real {x : α | τ * qReal y < w x y} ≤ qReal y :=
                (mul_le_mul_of_nonneg_left hmono (mul_pos hτ hqpos).le).trans hmark
              rw [le_div_iff₀ hτ, mul_comm]
              exact le_of_mul_le_mul_right (by linarith) hqpos
            have hle_enn : P {x : α | τ * qReal y < w x y} ≤ ENNReal.ofReal (1 / τ) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal hle_real
            gcongr
        calc ∫⁻ y, P {x : α | τ * qReal y < w x y} * qEnn y ∂μ
            ≤ ∫⁻ y, ENNReal.ofReal (1 / τ) * qEnn y ∂μ := lintegral_mono_ae hmarkov
          _ = ENNReal.ofReal (1 / τ) * ∫⁻ y, qEnn y ∂μ := lintegral_const_mul _ hqEnn_meas
          _ = ENNReal.ofReal (1 / τ) := by rw [hqEnn_int, mul_one]
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeasure_le
    calc μm.real {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m}
        ≤ μm.real ({q : (Fin M₀ → α) × β | w (q.1 m) q.2 ≤ τ * qReal q.2} ∪
            ⋃ j ∈ Finset.univ.filter (fun j : Fin M₀ ↦ j ≠ m),
              {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2}) := measureReal_mono hsub
      _ ≤ μm.real {q : (Fin M₀ → α) × β | w (q.1 m) q.2 ≤ τ * qReal q.2} +
            μm.real (⋃ j ∈ Finset.univ.filter (fun j : Fin M₀ ↦ j ≠ m),
              {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2}) :=
          measureReal_union_le _ _
      _ ≤ (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * qReal p.2} +
            ∑ j ∈ Finset.univ.filter (fun j : Fin M₀ ↦ j ≠ m),
              μm.real {q : (Fin M₀ → α) × β | τ * qReal q.2 < w (q.1 j) q.2} :=
          add_le_add hbad_eq.le (measureReal_biUnion_finset_le _ _)
      _ ≤ (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * qReal p.2} +
            ∑ _j ∈ Finset.univ.filter (fun j : Fin M₀ ↦ j ≠ m), (1 / τ) := by
          gcongr with j hj
          exact hpair_le j (Finset.mem_filter.mp hj).2
      _ = (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * qReal p.2} + ((M₀ - 1 : ℕ) : ℝ) / τ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_ne', Finset.card_erase_of_mem
            (Finset.mem_univ m), Finset.card_fin, mul_one_div]
  rw [avgErrorProb_randomCodebook P W w hw_meas hM]
  calc (M₀ : ℝ)⁻¹ * ∑ m : Fin M₀,
          ((Measure.pi fun _ : Fin M₀ ↦ P) ⊗ₘ
            W.comap (fun cb : Fin M₀ → α ↦ cb m) (measurable_pi_apply m)).real
              {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m}
      ≤ (M₀ : ℝ)⁻¹ * ∑ _m : Fin M₀,
          ((P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * qReal p.2} + ((M₀ - 1 : ℕ) : ℝ) / τ) := by
        gcongr with m
        exact hterm_le m
    _ = (P ⊗ₘ W).real {p | w p.1 p.2 ≤ τ * qReal p.2} + ((M₀ - 1 : ℕ) : ℝ) / τ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]

/-- **Logarithmic-ratio Feinstein / ML Random-Coding Upper Bound**: when `w x y > 0` everywhere
and the output marginal density `y ↦ ∫ x, w x y ∂P` is strictly positive everywhere,
`(randomCodebook P w hw_meas hM).avgErrorProb W ≤
  (P ⊗ₘ W).real {p | Real.log (w p.1 p.2 / ∫ x, w x p.2 ∂P) ≤ γ} +
    ((M₀ - 1 : ℕ) : ℝ) * Real.exp (-γ)` for every real threshold `γ : ℝ`. -/
theorem avgErrorProb_randomCodebook_ml_log_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} [IsProbabilityMeasure P] {W : Kernel α β} [IsMarkovKernel W]
    {μ : Measure β} [SigmaFinite μ] {w : α → β → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_pos : ∀ x y, 0 < w x y)
    (hW : ∀ x, W x = μ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    {M₀ : ℕ} (hM : 0 < M₀) (hq_pos : ∀ y, 0 < ∫ x, w x y ∂P) (γ : ℝ) :
    (randomCodebook P w hw_meas hM).avgErrorProb W ≤
      (P ⊗ₘ W).real {p | Real.log (w p.1 p.2 / ∫ x, w x p.2 ∂P) ≤ γ} +
        ((M₀ - 1 : ℕ) : ℝ) * Real.exp (-γ) := by
  have hbound := avgErrorProb_randomCodebook_ml_le (P := P) (W := W) (μ := μ)
    hw_meas (fun x y ↦ (hw_pos x y).le) hW hM (Real.exp_pos γ)
  have hevent : {p : α × β | w p.1 p.2 ≤ Real.exp γ * ∫ x, w x p.2 ∂P} =
      {p : α × β | Real.log (w p.1 p.2 / ∫ x, w x p.2 ∂P) ≤ γ} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq]
    rw [Real.log_le_iff_le_exp (div_pos (hw_pos x y) (hq_pos y)), div_le_iff₀ (hq_pos y)]
  rw [hevent, div_eq_mul_inv, ← Real.exp_neg] at hbound
  exact hbound

/-- **Logarithmic-ratio Feinstein Bound with explicit output density `q_y`**: if `q_y : β → ℝ`
is measurable and positive everywhere and `W ∘ₘ P = μ.withDensity (fun y ↦ ENNReal.ofReal (q_y y))`,
then `(randomCodebook P w hw_meas hM).avgErrorProb W ≤
  (P ⊗ₘ W).real {p | Real.log (w p.1 p.2 / q_y p.2) ≤ γ} + ((M₀ - 1 : ℕ) : ℝ) * Real.exp (-γ)`. -/
theorem avgErrorProb_randomCodebook_ml_log_le_of_withDensity {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure α} [IsProbabilityMeasure P]
    {W : Kernel α β} [IsMarkovKernel W] {μ : Measure β} [SigmaFinite μ]
    {w : α → β → ℝ} (hw_meas : Measurable (Function.uncurry w)) (hw_pos : ∀ x y, 0 < w x y)
    (hW : ∀ x, W x = μ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    {q_y : β → ℝ} (hq_meas : Measurable q_y) (hq_pos : ∀ y, 0 < q_y y)
    (hq_comp : W ∘ₘ P = μ.withDensity (fun y ↦ ENNReal.ofReal (q_y y)))
    {M₀ : ℕ} (hM : 0 < M₀) (γ : ℝ) :
    (randomCodebook P w hw_meas hM).avgErrorProb W ≤
      (P ⊗ₘ W).real {p | Real.log (w p.1 p.2 / q_y p.2) ≤ γ} +
        ((M₀ - 1 : ℕ) : ℝ) * Real.exp (-γ) := by
  classical
  have hcomp_w : W ∘ₘ P = μ.withDensity (fun y ↦ ∫⁻ x, ENNReal.ofReal (w x y) ∂P) := by
    ext s hs
    rw [Measure.bind_apply hs W.aemeasurable, withDensity_apply _ hs]
    have h1 : ∀ x, W x s = ∫⁻ y, (if y ∈ s then ENNReal.ofReal (w x y) else 0) ∂μ := fun x ↦ by
      rw [hW x, withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ s <;> simp [hy]
    simp_rw [h1]
    have hm_ind : Measurable (fun p : α × β ↦
        if p.2 ∈ s then ENNReal.ofReal (w p.1 p.2) else 0) :=
      Measurable.ite (measurable_snd hs) (hw_meas.ennreal_ofReal) measurable_const
    rw [lintegral_lintegral_swap hm_ind.aemeasurable, ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s <;> simp [hy]
  have hrn_q := Measure.rnDeriv_withDensity μ hq_meas.ennreal_ofReal
  have hrn_w := Measure.rnDeriv_withDensity μ
    (Measurable.lintegral_prod_left (μ := P) (f := fun x y ↦ ENNReal.ofReal (w x y))
      hw_meas.ennreal_ofReal)
  have hμ_ae : (fun y ↦ ENNReal.ofReal (q_y y)) =ᵐ[μ]
      fun y ↦ ∫⁻ x, ENNReal.ofReal (w x y) ∂P := by
    filter_upwards [hrn_q, hrn_w] with y hy1 hy2
    rw [← hy1, ← hq_comp, hcomp_w, hy2]
  have hq_real_ae : q_y =ᵐ[μ] fun y ↦ ∫ x, w x y ∂P := by
    filter_upwards [hμ_ae] with y hy
    have hlt : ∫⁻ x, ENNReal.ofReal (w x y) ∂P < ∞ := by rw [← hy]; exact ENNReal.ofReal_lt_top
    have hw_y : Measurable (fun x ↦ w x y) :=
      hw_meas.comp (f := fun x : α ↦ (x, y)) (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun x ↦ w x y) P :=
      ⟨hw_y.aestronglyMeasurable, by
        simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (hw_pos _ y).le] using hlt⟩
    have hy' : ENNReal.ofReal (q_y y) = ENNReal.ofReal (∫ x, w x y ∂P) := by
      rw [hy, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (hw_pos x y).le)]
    exact (ENNReal.ofReal_eq_ofReal_iff (hq_pos y).le
      (integral_nonneg fun x ↦ (hw_pos x y).le)).mp hy'
  have hPW_ae : ∀ᵐ p : α × β ∂(P ⊗ₘ W), q_y p.2 = ∫ x, w x p.2 ∂P := by
    rw [Measure.ae_compProd_iff]
    · refine ae_of_all P fun x ↦ ?_
      rw [hW x]
      exact (withDensity_absolutelyContinuous _ _).ae_le hq_real_ae
    · exact (measurableSet_eq_fun hq_meas
        (MeasureTheory.StronglyMeasurable.integral_prod_left'
          hw_meas.stronglyMeasurable).measurable).preimage measurable_snd
  have hbound := avgErrorProb_randomCodebook_ml_le (P := P) (W := W) (μ := μ)
    hw_meas (fun x y ↦ (hw_pos x y).le) hW hM (Real.exp_pos γ)
  have hevent_eq : (P ⊗ₘ W).real {p | w p.1 p.2 ≤ Real.exp γ * ∫ x, w x p.2 ∂P} =
      (P ⊗ₘ W).real {p | Real.log (w p.1 p.2 / q_y p.2) ≤ γ} := by
    refine measureReal_congr ?_
    filter_upwards [hPW_ae] with ⟨x, y⟩ hy
    change (w x y ≤ Real.exp γ * ∫ x', w x' y ∂P) ↔ (Real.log (w x y / q_y y) ≤ γ)
    rw [← hy, Real.log_le_iff_le_exp (div_pos (hw_pos x y) (hq_pos y)), div_le_iff₀ (hq_pos y)]
  rw [hevent_eq, div_eq_mul_inv, ← Real.exp_neg] at hbound
  exact hbound

end FeinsteinBound

/-! ### Non-vacuity witness on `Bool` -/

section Witness

private noncomputable def bscWeight (x y : Bool) : ℝ :=
  if x = y then 9 / 10 else 1 / 10

private noncomputable def bscChannel : Kernel Bool Bool :=
  (Kernel.const Bool (Measure.count : Measure Bool)).withDensity
    (fun x y ↦ ENNReal.ofReal (bscWeight x y))

private noncomputable def uniformBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_uniformBool : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  simp only [uniformBool, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private lemma isMarkovKernel_bscChannel : IsMarkovKernel bscChannel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [bscChannel, Kernel.withDensity_apply _ (by fun_prop), Kernel.const_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, tsum_fintype]
  have h10 : ENNReal.ofReal (1 / 10 : ℝ) + ENNReal.ofReal (9 / 10 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h10' : ENNReal.ofReal (9 / 10 : ℝ) + ENNReal.ofReal (1 / 10 : ℝ) = 1 := by
    rw [add_comm]; exact h10
  cases x <;> simp only [Fintype.sum_bool, bscWeight, Bool.false_eq_true, ↓reduceIte]
  · exact h10
  · exact h10'

/-- Domain-authentic non-vacuity witness on `Bool` for the binary symmetric channel with crossover
probability `1/10`, uniform input distribution, and `M₀ = 2`: `inputDist = P`, `0 < avgErrorProb`,
and the Feinstein ML bound is strictly below `1`. -/
theorem exists_randomCodebook_bool_witness :
    ∃ (P : Measure Bool) (W : Kernel Bool Bool) (w : Bool → Bool → ℝ)
      (hw : Measurable (Function.uncurry w)),
      IsProbabilityMeasure P ∧ IsMarkovKernel W ∧ (∀ x y, 0 < w x y) ∧
        (∀ x, W x = (Measure.count : Measure Bool).withDensity
          (fun y ↦ ENNReal.ofReal (w x y))) ∧
        (randomCodebook P w hw (by norm_num : 0 < 2)).inputDist = P ∧
        0 < (randomCodebook P w hw (by norm_num : 0 < 2)).avgErrorProb W ∧
        (randomCodebook P w hw (by norm_num : 0 < 2)).avgErrorProb W ≤
          (P ⊗ₘ W).real {p | w p.1 p.2 ≤ (3 / 2 : ℝ) * ∫ x, w x p.2 ∂P} +
            ((2 - 1 : ℕ) : ℝ) / (3 / 2 : ℝ) ∧
        (P ⊗ₘ W).real {p | w p.1 p.2 ≤ (3 / 2 : ℝ) * ∫ x, w x p.2 ∂P} +
          ((2 - 1 : ℕ) : ℝ) / (3 / 2 : ℝ) < 1 := by
  have _ : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  have _ : IsMarkovKernel bscChannel := isMarkovKernel_bscChannel
  have hw_meas : Measurable (Function.uncurry bscWeight) := by fun_prop
  have hw_pos : ∀ x y, 0 < bscWeight x y := fun x y ↦ by
    cases x <;> cases y <;> norm_num [bscWeight]
  have hW : ∀ x, bscChannel x = (Measure.count : Measure Bool).withDensity
      (fun y ↦ ENNReal.ofReal (bscWeight x y)) := fun x ↦ by
    rw [bscChannel, Kernel.withDensity_apply _ hw_meas.ennreal_ofReal, Kernel.const_apply]
  have hfein := avgErrorProb_randomCodebook_ml_le (P := uniformBool) (W := bscChannel)
    hw_meas (fun x y ↦ (hw_pos x y).le) hW (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 3 / 2)
  have hint_q : ∀ y : Bool, ∫ x, bscWeight x y ∂uniformBool = 1 / 2 := fun y ↦ by
    have hint1 : Integrable (fun x ↦ bscWeight x y) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by norm_num)
    have hint2 : Integrable (fun x ↦ bscWeight x y) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (Integrable.of_finite (μ := Measure.dirac true)).smul_measure (by norm_num)
    rw [uniformBool, integral_add_measure hint1 hint2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    cases y <;> norm_num [bscWeight]
  have hbad_eval : (uniformBool ⊗ₘ bscChannel).real
      {p | bscWeight p.1 p.2 ≤ (3 / 2 : ℝ) * ∫ x, bscWeight x p.2 ∂uniformBool} = 1 / 10 := by
    have hset : {p : Bool × Bool |
        bscWeight p.1 p.2 ≤ (3 / 2 : ℝ) * ∫ x, bscWeight x p.2 ∂uniformBool} =
        {p : Bool × Bool | p.1 ≠ p.2} := by
      ext ⟨x, y⟩
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hint_q y]
      cases x <;> cases y <;> norm_num [bscWeight]
    rw [hset, measureReal_def, Measure.compProd_apply MeasurableSet.of_discrete]
    have hslice : ∀ x : Bool,
        bscChannel x (Prod.mk x ⁻¹' {p : Bool × Bool | p.1 ≠ p.2}) = (1 / 10 : ℝ≥0∞) := fun x ↦ by
      rw [hW x, withDensity_apply _ MeasurableSet.of_discrete,
        ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype]
      cases x <;> norm_num [bscWeight, ENNReal.ofReal_div_of_pos]
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
    norm_num [ENNReal.toReal_div]
  have hpos_err : 0 <
      (randomCodebook uniformBool bscWeight hw_meas (by norm_num : 0 < 2)).avgErrorProb
        bscChannel := by
    rw [avgErrorProb_randomCodebook uniformBool bscChannel bscWeight hw_meas (by norm_num : 0 < 2)]
    refine mul_pos (by norm_num) ?_
    have hge : (0 : ℝ) <
        ((Measure.pi fun _ : Fin 2 ↦ uniformBool) ⊗ₘ
          bscChannel.comap (fun cb : Fin 2 → Bool ↦ cb 1) (measurable_pi_apply 1)).real
            {q | mlDecoder bscWeight (by norm_num : 0 < 2) q.1 q.2 ≠ 1} := by
      let cb0 : Fin 2 → Bool := fun _ ↦ false
      have hcb0_ml : ∀ y : Bool, mlDecoder bscWeight (by norm_num : 0 < 2) cb0 y = 0 := fun y ↦ by
        refine (mlDecoder_eq_iff _ _ _ _ _).mpr ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
        · exact absurd hj (Fin.not_lt_zero j)
        · simp [cb0]
      have hmeas_q : MeasurableSet {q : (Fin 2 → Bool) × Bool |
          mlDecoder bscWeight (by norm_num : 0 < 2) q.1 q.2 ≠ 1} :=
        (measurableSet_eq_fun (measurable_mlDecoder hw_meas (by norm_num : 0 < 2))
          measurable_const).compl
      have hpi_cb0 : (Measure.pi fun _ : Fin 2 ↦ uniformBool) {cb0} = 1 / 4 := by
        have : ({cb0} : Set (Fin 2 → Bool)) = (Set.univ : Set (Fin 2)).pi (fun _ ↦ {false}) := by
          ext cb
          simp [cb0, funext_iff, Fin.forall_fin_two]
        rw [this, Measure.pi_pi]
        have hfalse : uniformBool {false} = 1 / 2 := by
          simp [uniformBool, add_apply, smul_apply]
        simp only [hfalse, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div,
          ← ENNReal.inv_pow]
        norm_num
      have hmono : (1 / 4 : ℝ≥0∞) ≤
          ((Measure.pi fun _ : Fin 2 ↦ uniformBool) ⊗ₘ
            bscChannel.comap (fun cb : Fin 2 → Bool ↦ cb 1) (measurable_pi_apply 1))
              {q : (Fin 2 → Bool) × Bool |
                mlDecoder bscWeight (by norm_num : 0 < 2) q.1 q.2 ≠ 1} := by
        rw [Measure.compProd_apply hmeas_q]
        have hpt : (1 / 4 : ℝ≥0∞) = ∫⁻ cb, ({cb0} : Set (Fin 2 → Bool)).indicator 1 cb ∂
            (Measure.pi fun _ ↦ uniformBool) := by
          rw [lintegral_indicator_one (measurableSet_singleton cb0), hpi_cb0]
        rw [hpt]
        refine lintegral_mono fun cb ↦ ?_
        by_cases hcb : cb = cb0
        · subst hcb
          simp only [Set.mem_singleton_iff, indicator_of_mem, Pi.one_apply, Kernel.comap_apply]
          have hsub : (Set.univ : Set Bool) ⊆
              Prod.mk cb0 ⁻¹' {q : (Fin 2 → Bool) × Bool |
                mlDecoder bscWeight (by norm_num : 0 < 2) q.1 q.2 ≠ 1} := fun y _ ↦ by
            simp [hcb0_ml y]
          exact (measure_univ (μ := bscChannel (cb0 1))).symm.trans_le (measure_mono hsub)
        · simp [hcb]
      rw [measureReal_def]
      exact ENNReal.toReal_pos (lt_of_lt_of_le (by norm_num) hmono).ne' (measure_ne_top _ _)
    rw [Fin.sum_univ_two]
    exact add_pos_of_nonneg_of_pos measureReal_nonneg hge
  refine ⟨uniformBool, bscChannel, bscWeight, hw_meas, isProbabilityMeasure_uniformBool,
    isMarkovKernel_bscChannel, hw_pos, hW, inputDist_randomCodebook _ _ _ _, hpos_err, hfein, ?_⟩
  rw [hbad_eval]
  norm_num

end Witness

end InformationTheory
