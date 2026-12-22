/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Rat.Denumerable
public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Probability.Percolation.BernoulliProduct
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Basic

import Mathlib.Probability.Independence.Integration
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE
import TauCeti.Probability.DeFinetti.Barycenter

/-!
# Measure-Relative Martin-Löf Randomness, Bernoulli Strong Law, and Exchangeable Sequences

This module generalizes Martin-Löf tests and randomness on binary Cantor space `ℕ → Bool` from
`Computability.fairCoinMeasure` to arbitrary measures `μ : MeasureTheory.Measure (ℕ → Bool)`,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It
establishes the computable vanishing-rate characterization and full-measure property for arbitrary
probability measures, proves the effective Strong Law of Large Numbers for homogeneous Bernoulli
product measures `ProbabilityTheory.bernoulliHomMeasure ℕ p` via a fourth-moment tail bound, and
lifts empirical frequency convergence to every exchangeable probability law
`TauCeti.Probability.ExchangeableLaw μ` via de Finetti's barycenter representation and a
parameter-free Cauchy deviation test.

## Main definitions

- `Computability.IsMartinLofTestFor`: uniformly c.e. open sequences `(V m)` satisfying
  `μ (V m) ≤ 2⁻¹ ^ m` for every `m : ℕ`.
- `Computability.IsMartinLofRandomFor`: `μ`-Martin-Löf randomness on `ℕ → Bool`.

## Main results

- `Computability.isMartinLofTestFor_fairCoinMeasure`,
  `Computability.isMartinLofRandomFor_fairCoinMeasure`: reduction to classical Martin-Löf tests and
  randomness at `fairCoinMeasure`.
- `Computability.isMartinLofRandomFor_iff_forall_pos_test`,
  `Computability.IsMartinLofRandomFor.not_mem_iInter_of_computable_rate`,
  `Computability.isMartinLofRandomFor_iff_forall_computable_rate`: positive-index and computable
  vanishing rational-rate characterizations of `μ`-Martin-Löf randomness.
- `Computability.countable_isMartinLofTestFor`, `Computability.measurableSet_isMartinLofRandomFor`,
  `Computability.measure_not_isMartinLofRandomFor_eq_zero`, `Computability.ae_isMartinLofRandomFor`,
  `Computability.measure_isMartinLofRandomFor_eq_one`, `Computability.exists_isMartinLofRandomFor`:
  countability of tests, measurability, full measure, and existence of `μ`-random sequences.
- `Computability.bernoulliHomMeasure_wordCylinder`,
  `Computability.bernoulliHomMeasure_one_half_eq_fairCoinMeasure`: exact cylinder probabilities and
  fair-coin specialization for `ProbabilityTheory.bernoulliHomMeasure ℕ p`.
- `Computability.bernoulliHomMeasure_abs_freq_sub_ge_le`,
  `Computability.IsMartinLofRandomFor.tendsto_freq_of_bernoulliHomMeasure`: fourth-moment deviation
  bound and effective Strong Law of Large Numbers for homogeneous Bernoulli measures.
- `Computability.exchangeableLaw_measure_le_of_forall_bernoulliHomMeasure`,
  `Computability.IsMartinLofRandomFor.exists_tendsto_freq_of_exchangeableLaw`: de Finetti
  barycenter measure lifting and convergence of empirical frequencies for sequences random under an
  exchangeable probability law.

## References

- A. K. Zvonkin and L. A. Levin, *The complexity of finite objects and the development of the
  concepts of information and randomness by means of the theory of algorithms*, Russian Mathematical
  Surveys **25** (1970), no. 6, 83–124, `doi:10.1070/rm1970v025n06abeh001269`.
- M. Hoyrup and C. Rojas, *Computability of probability measures and Martin-Löf randomness over
  metric spaces*, Information and Computation **207** (2009), no. 7, 830–847,
  `doi:10.1016/j.ic.2008.12.009`.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Theory and
  Applications of Computability, Springer, New York, 2010, ISBN 978-0-387-95567-4.
- B. de Finetti, *La prévision : ses lois logiques, ses sources subjectives*, Annales de l'Institut
  Henri Poincaré **7** (1937), 1–68.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN 978-3-030-61871-1.
* Brani Vidakovic, *Adjusted Kolmogorov Complexity of Binary Words with Empirical Entropy
  Normalization*, arXiv:2512.21193 (2025) (source licensed under CC BY 4.0).

## Tags

algorithmic randomness, Martin-Löf randomness, Bernoulli measure, strong law of large numbers,
exchangeable law, de Finetti
-/

public section

namespace Computability

open scoped ENNReal

section MeasureMartinLof

private lemma eq_zero_of_forall_le_two_inv_pow {x : ℝ≥0∞}
    (h : ∀ m : ℕ, x ≤ (2 : ℝ≥0∞)⁻¹ ^ m) : x = 0 :=
  nonpos_iff_eq_zero.mp <|
    ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) h

private lemma ofReal_half_pow (k : ℕ) : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a ↦ p (f a)) := by
  obtain ⟨b, hb, hEq⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨fun a ↦ b (f a), hb.comp hf, by simp [hEq]⟩

/-- A sequence `V : ℕ → Set (ℕ → Bool)` is a `μ`-Martin-Löf test if it is uniformly c.e. open
and satisfies `μ (V m) ≤ 2⁻¹ ^ m` for every `m : ℕ`. -/
def IsMartinLofTestFor (μ : MeasureTheory.Measure (ℕ → Bool)) (V : ℕ → Set (ℕ → Bool)) : Prop :=
  IsUniformCEOpenSeq V ∧ ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m

/-- Definitional equality unfolding `Computability.IsMartinLofTestFor`. -/
lemma isMartinLofTestFor_def (μ : MeasureTheory.Measure (ℕ → Bool)) (V : ℕ → Set (ℕ → Bool)) :
    IsMartinLofTestFor μ V = (IsUniformCEOpenSeq V ∧ ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) := by
  rfl

/-- Logical characterization of `Computability.IsMartinLofTestFor`. -/
@[simp, grind =] lemma isMartinLofTestFor_iff {μ : MeasureTheory.Measure (ℕ → Bool)}
    {V : ℕ → Set (ℕ → Bool)} :
    IsMartinLofTestFor μ V ↔ IsUniformCEOpenSeq V ∧ ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
  Iff.rfl

/-- Every `μ`-Martin-Löf test is a uniformly c.e. open sequence. -/
lemma IsMartinLofTestFor.isUniformCEOpenSeq {μ : MeasureTheory.Measure (ℕ → Bool)}
    {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTestFor μ V) : IsUniformCEOpenSeq V := hV.1

/-- Level-`m` dyadic measure bound `μ (V m) ≤ 2⁻¹ ^ m` for a `μ`-Martin-Löf test `V`. -/
lemma IsMartinLofTestFor.measure_le {μ : MeasureTheory.Measure (ℕ → Bool)}
    {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTestFor μ V) (m : ℕ) :
    μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := hV.2 m

/-- Every level `V m` of a `μ`-Martin-Löf test is open in `ℕ → Bool`. -/
lemma IsMartinLofTestFor.isOpen {μ : MeasureTheory.Measure (ℕ → Bool)}
    {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTestFor μ V) (m : ℕ) : IsOpen (V m) :=
  hV.1.isOpen m

/-- Every level `V m` of a `μ`-Martin-Löf test is measurable in `ℕ → Bool`. -/
@[measurability]
lemma IsMartinLofTestFor.measurableSet {μ : MeasureTheory.Measure (ℕ → Bool)}
    {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTestFor μ V) (m : ℕ) : MeasurableSet (V m) :=
  hV.1.measurableSet m

/-- For every `μ`-Martin-Löf test `V`, `⋂ m : ℕ, V m` has `μ`-measure `0`. -/
theorem IsMartinLofTestFor.measure_iInter_eq_zero {μ : MeasureTheory.Measure (ℕ → Bool)}
    {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTestFor μ V) : μ (⋂ m : ℕ, V m) = 0 :=
  eq_zero_of_forall_le_two_inv_pow fun m ↦
    (MeasureTheory.measure_mono (Set.iInter_subset V m)).trans (hV.measure_le m)

/-- At `fairCoinMeasure`, `IsMartinLofTestFor` coincides with `IsMartinLofTest`. -/
theorem isMartinLofTestFor_fairCoinMeasure {V : ℕ → Set (ℕ → Bool)} :
    IsMartinLofTestFor fairCoinMeasure V ↔ IsMartinLofTest V := by
  rw [isMartinLofTestFor_iff, isMartinLofTest_iff]

/-- `X : ℕ → Bool` is `μ`-Martin-Löf random if it avoids `⋂ m, V m` for every `μ`-test `V`. -/
def IsMartinLofRandomFor (μ : MeasureTheory.Measure (ℕ → Bool)) (X : ℕ → Bool) : Prop :=
  ∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTestFor μ V → X ∉ ⋂ m : ℕ, V m

/-- Definitional equality unfolding `Computability.IsMartinLofRandomFor`. -/
lemma isMartinLofRandomFor_def (μ : MeasureTheory.Measure (ℕ → Bool)) (X : ℕ → Bool) :
    IsMartinLofRandomFor μ X =
      (∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTestFor μ V → X ∉ ⋂ m : ℕ, V m) := by rfl

/-- Logical characterization of `Computability.IsMartinLofRandomFor`. -/
@[simp, grind =] lemma isMartinLofRandomFor_iff {μ : MeasureTheory.Measure (ℕ → Bool)}
    {X : ℕ → Bool} :
    IsMartinLofRandomFor μ X ↔
      ∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTestFor μ V → X ∉ ⋂ m : ℕ, V m := Iff.rfl

/-- `X` fails to be `μ`-Martin-Löf random iff `X ∈ ⋂ m, V m` for some `μ`-Martin-Löf test `V`. -/
theorem not_isMartinLofRandomFor_iff {μ : MeasureTheory.Measure (ℕ → Bool)} {X : ℕ → Bool} :
    ¬ IsMartinLofRandomFor μ X ↔
      ∃ V : ℕ → Set (ℕ → Bool), IsMartinLofTestFor μ V ∧ X ∈ ⋂ m : ℕ, V m := by
  rw [isMartinLofRandomFor_iff]; push Not; rfl

/-- At `fairCoinMeasure`, `IsMartinLofRandomFor` coincides with `IsMartinLofRandom`. -/
theorem isMartinLofRandomFor_fairCoinMeasure {X : ℕ → Bool} :
    IsMartinLofRandomFor fairCoinMeasure X ↔ IsMartinLofRandom X := by
  simp [isMartinLofRandomFor_iff, isMartinLofRandom_iff]

/-- Positive-index (`m ≥ 1`) characterization of `Computability.IsMartinLofRandomFor`. -/
theorem isMartinLofRandomFor_iff_forall_pos_test {μ : MeasureTheory.Measure (ℕ → Bool)}
    {X : ℕ → Bool} :
    IsMartinLofRandomFor μ X ↔
      ∀ V : ℕ → Set (ℕ → Bool), IsUniformCEOpenSeq V →
        (∀ m : ℕ, 1 ≤ m → μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) → X ∉ ⋂ (m : ℕ) (_ : 1 ≤ m), V m := by
  rw [isMartinLofRandomFor_iff]
  refine ⟨fun hX V hV hmeas hmem ↦ ?_, fun h V hV hmem ↦ ?_⟩
  · obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV
    let shift : ℕ → ℕ := fun m ↦ max m 1
    have hshift : Computable shift := (Primrec.nat_max.comp Primrec.id (Primrec.const 1)).to_comp
    have hV'ce : IsUniformCEOpenSeq (fun m ↦ V (shift m)) := isUniformCEOpenSeq_iff.mpr
      ⟨fun p ↦ R (shift p.1, p.2), hR.comp ((hshift.comp Computable.fst).pair Computable.snd),
        fun m ↦ hVEq (shift m)⟩
    have hV'test : IsMartinLofTestFor μ (fun m ↦ V (shift m)) := by
      refine isMartinLofTestFor_iff.mpr ⟨hV'ce, fun m ↦ ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; rw [show shift 0 = 1 from rfl, pow_zero]
        exact (hmeas 1 le_rfl).trans (by rw [pow_one]; exact ENNReal.inv_le_one.mpr (by norm_num))
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        rw [show shift m = m from max_eq_left hm1]; exact hmeas m hm1
    exact hX (fun m ↦ V (shift m)) hV'test
      (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter₂.mp hmem (shift m) (le_max_right m 1))
  · exact h V hV.isUniformCEOpenSeq (fun m _ ↦ hV.measure_le m)
      (Set.mem_iInter₂.mpr fun m _ ↦ Set.mem_iInter.mp hmem m)

/-- A `μ`-Martin-Löf random sequence avoids any uniformly c.e. open sequence whose
`μ`-measures are bounded by a computable vanishing rational sequence `g : ℕ → ℚ`. -/
theorem IsMartinLofRandomFor.not_mem_iInter_of_computable_rate
    {μ : MeasureTheory.Measure (ℕ → Bool)} {X : ℕ → Bool} (hX : IsMartinLofRandomFor μ X)
    {V : ℕ → Set (ℕ → Bool)} {g : ℕ → ℚ} (hg : Computable g)
    (htend : Filter.Tendsto (fun m : ℕ ↦ (g m : ℝ)) Filter.atTop (nhds 0))
    (hV : IsUniformCEOpenSeq V) (hμ : ∀ m : ℕ, μ (V m) ≤ ENNReal.ofReal (g m)) :
    X ∉ ⋂ m : ℕ, V m := by
  have hex : ∀ k : ℕ, ∃ m : ℕ, g m ≤ (1 / 2 : ℚ) ^ k := fun k ↦ by
    obtain ⟨m, hm⟩ :=
      (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k))).exists
    refine ⟨m, le_of_lt ?_⟩; rw [← Rat.cast_lt (K := ℝ)]; simpa [one_div] using hm
  classical
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hpow : Computable (fun k : ℕ ↦ (1 / 2 : ℚ) ^ k) :=
    computable_rat_pow.comp (Computable.const (1 / 2 : ℚ)) Computable.id
  have hidx_comp : Computable idx := Computable.find
    (computablePred_comp computablePred_rat_le
      ((hg.comp Computable.snd).pair (hpow.comp Computable.fst))) hex
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV
  have hW_ce : IsUniformCEOpenSeq (fun k ↦ V (idx k)) := isUniformCEOpenSeq_iff.mpr
    ⟨fun p ↦ R (idx p.1, p.2), hR.comp ((hidx_comp.comp Computable.fst).pair Computable.snd),
      fun k ↦ hVEq (idx k)⟩
  have hW_test : IsMartinLofTestFor μ (fun k ↦ V (idx k)) := by
    refine isMartinLofTestFor_iff.mpr ⟨hW_ce, fun k ↦ (hμ (idx k)).trans ?_⟩
    have hspec : g (idx k) ≤ (1 / 2 : ℚ) ^ k := Nat.find_spec (hex k)
    have hgle : (g (idx k) : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by
      simpa [one_div] using (Rat.cast_le (K := ℝ)).mpr hspec
    exact (ENNReal.ofReal_le_ofReal hgle).trans_eq (ofReal_half_pow k)
  intro hmem
  exact hX (fun k ↦ V (idx k)) hW_test (Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mp hmem (idx k))

/-- Equivalence of `μ`-Martin-Löf randomness with avoiding every uniformly c.e. open test
whose `μ`-measures are bounded by a computable vanishing rational sequence `g : ℕ → ℚ`. -/
theorem isMartinLofRandomFor_iff_forall_computable_rate
    {μ : MeasureTheory.Measure (ℕ → Bool)} {X : ℕ → Bool} :
    IsMartinLofRandomFor μ X ↔ ∀ (V : ℕ → Set (ℕ → Bool)) (g : ℕ → ℚ), Computable g →
      Filter.Tendsto (fun m : ℕ ↦ (g m : ℝ)) Filter.atTop (nhds 0) →
      IsUniformCEOpenSeq V → (∀ m : ℕ, μ (V m) ≤ ENNReal.ofReal (g m)) →
      X ∉ ⋂ m : ℕ, V m := by
  refine ⟨fun hX _ _ hg htend hV hμ ↦
    hX.not_mem_iInter_of_computable_rate hg htend hV hμ, fun h V hV ↦ ?_⟩
  let g : ℕ → ℚ := fun m ↦ (1 / 2 : ℚ) ^ m
  have hg : Computable g := computable_rat_pow.comp (Computable.const (1 / 2 : ℚ)) Computable.id
  have htend : Filter.Tendsto (fun m : ℕ ↦ (g m : ℝ)) Filter.atTop (nhds 0) := by
    simpa [g, one_div] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  have hμ : ∀ m : ℕ, μ (V m) ≤ ENNReal.ofReal (g m) := fun m ↦ by
    have hpow : ENNReal.ofReal (g m) = (2 : ℝ≥0∞)⁻¹ ^ m := by
      simpa [g, one_div] using ofReal_half_pow m
    exact hpow ▸ hV.measure_le m
  exact h V g hg htend hV.isUniformCEOpenSeq hμ

/-- The collection of all `μ`-Martin-Löf tests is countable. -/
theorem countable_isMartinLofTestFor (μ : MeasureTheory.Measure (ℕ → Bool)) :
    {V : ℕ → Set (ℕ → Bool) | IsMartinLofTestFor μ V}.Countable :=
  countable_isUniformCEOpenSeq.mono fun _ hV ↦ hV.isUniformCEOpenSeq

private lemma setOf_not_isMartinLofRandomFor_eq (μ : MeasureTheory.Measure (ℕ → Bool)) :
    {X : ℕ → Bool | ¬ IsMartinLofRandomFor μ X} =
      ⋃ V ∈ {V : ℕ → Set (ℕ → Bool) | IsMartinLofTestFor μ V}, ⋂ m : ℕ, V m := by
  ext X; simp only [Set.mem_ofPred_eq, not_isMartinLofRandomFor_iff, Set.mem_iUnion, exists_prop]

/-- The set `{X | ¬ IsMartinLofRandomFor μ X}` is measurable. -/
@[measurability]
theorem measurableSet_not_isMartinLofRandomFor (μ : MeasureTheory.Measure (ℕ → Bool)) :
    MeasurableSet {X : ℕ → Bool | ¬ IsMartinLofRandomFor μ X} := by
  rw [setOf_not_isMartinLofRandomFor_eq]
  exact MeasurableSet.biUnion (countable_isMartinLofTestFor μ) fun _ hV ↦
    MeasurableSet.iInter hV.measurableSet

/-- The set `{X | IsMartinLofRandomFor μ X}` is measurable. -/
@[measurability]
theorem measurableSet_isMartinLofRandomFor (μ : MeasureTheory.Measure (ℕ → Bool)) :
    MeasurableSet {X : ℕ → Bool | IsMartinLofRandomFor μ X} := by
  rw [← compl_compl {X : ℕ → Bool | IsMartinLofRandomFor μ X}, Set.compl_ofPred]
  exact (measurableSet_not_isMartinLofRandomFor μ).compl

/-- The set `{X | ¬ IsMartinLofRandomFor μ X}` has `μ`-measure `0`. -/
theorem measure_not_isMartinLofRandomFor_eq_zero (μ : MeasureTheory.Measure (ℕ → Bool)) :
    μ {X : ℕ → Bool | ¬ IsMartinLofRandomFor μ X} = 0 := by
  rw [setOf_not_isMartinLofRandomFor_eq,
    MeasureTheory.measure_biUnion_null_iff (countable_isMartinLofTestFor μ)]
  exact fun _ hV ↦ hV.measure_iInter_eq_zero

/-- Almost every sequence `X : ℕ → Bool` with respect to `μ` is `μ`-Martin-Löf random. -/
theorem ae_isMartinLofRandomFor (μ : MeasureTheory.Measure (ℕ → Bool)) :
    ∀ᵐ X ∂μ, IsMartinLofRandomFor μ X :=
  MeasureTheory.mem_ae_iff.mpr <| by
    rw [Set.compl_ofPred]; exact measure_not_isMartinLofRandomFor_eq_zero μ

/-- For any probability measure `μ`, `{X | IsMartinLofRandomFor μ X}` has `μ`-measure `1`. -/
theorem measure_isMartinLofRandomFor_eq_one (μ : MeasureTheory.Measure (ℕ → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] : μ {X : ℕ → Bool | IsMartinLofRandomFor μ X} = 1 :=
  (MeasureTheory.prob_compl_eq_zero_iff (measurableSet_isMartinLofRandomFor μ)).mp <| by
    rw [Set.compl_ofPred]; exact measure_not_isMartinLofRandomFor_eq_zero μ

/-- Every probability measure `μ` on `ℕ → Bool` admits a `μ`-Martin-Löf random sequence. -/
theorem exists_isMartinLofRandomFor (μ : MeasureTheory.Measure (ℕ → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] : ∃ X : ℕ → Bool, IsMartinLofRandomFor μ X :=
  (ae_isMartinLofRandomFor μ).exists

end MeasureMartinLof

section BernoulliMeasures

private lemma bernoulliMeasure_singleton_true (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
    (measurableSet_singleton true) rfl (by decide)]
  exact (ENNReal.ofReal_eq_coe_nnreal p.property.1).symm

private lemma bernoulliMeasure_singleton_false (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by decide) rfl]
  exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.property.2)).symm

private lemma prod_fin_bool_eq_pow_count (f : Bool → ℝ) (σ : List Bool) :
    (∏ i : Fin σ.length, f (σ[i])) = f true ^ (σ.count true) * f false ^ (σ.count false) := by
  induction σ with
  | nil => simp
  | cons b τ ih =>
    simp only [List.length_cons, Fin.prod_univ_succ]
    have hhead : f ((b :: τ)[(0 : Fin (τ.length + 1))]) = f b := rfl
    have htail : (∏ i : Fin τ.length, f ((b :: τ)[(i.succ : Fin (τ.length + 1))])) =
        ∏ i : Fin τ.length, f (τ[i]) := Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [hhead, htail, ih, List.count_cons]; cases b <;> simp <;> ring

/-- Exact `ProbabilityTheory.bernoulliHomMeasure ℕ p` measure of `PiNat.wordCylinder σ`. -/
@[simp, grind =] theorem bernoulliHomMeasure_wordCylinder (p : unitInterval) (σ : List Bool) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p (PiNat.wordCylinder σ) =
      ENNReal.ofReal ((p : ℝ) ^ (σ.count true) * (1 - (p : ℝ)) ^ (σ.count false)) := by
  let t : ℕ → Set Bool := fun i ↦ if h : i < σ.length then {σ[i]} else Set.univ
  have hpi : PiNat.wordCylinder σ = Set.pi (Finset.range σ.length : Set ℕ) t := by
    ext X; simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [t, hi, h i hi], fun h i hi ↦ by simpa [t, hi] using h i hi⟩
  rw [ProbabilityTheory.bernoulliHomMeasure_def, ProbabilityTheory.bernoulliProdMeasure_def,
    hpi, MeasureTheory.Measure.infinitePi_pi]
  · let f : Bool → ℝ := fun b ↦ if b then (p : ℝ) else 1 - (p : ℝ)
    have hf_nonneg : ∀ b, 0 ≤ f b := fun b ↦ by
      cases b <;> [simp [f, sub_nonneg, p.property.2]; simp [f, p.property.1]]
    have hbit : ∀ b : Bool, ProbabilityTheory.bernoulliMeasure true false p {b} =
        ENNReal.ofReal (f b) := fun b ↦ by
      cases b
      · simp only [f, Bool.false_eq_true, ↓reduceIte]; exact bernoulliMeasure_singleton_false p
      · simp only [f, ↓reduceIte]; exact bernoulliMeasure_singleton_true p
    have hprod : (∏ i ∈ Finset.range σ.length,
          ProbabilityTheory.bernoulliMeasure true false p (t i)) =
        ∏ i : Fin σ.length, ENNReal.ofReal (f (σ[i])) := by
      rw [← Fin.prod_univ_eq_prod_range
        (fun i ↦ ProbabilityTheory.bernoulliMeasure true false p (t i))]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt, hbit]
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hf_nonneg (σ[i])),
      prod_fin_bool_eq_pow_count f σ]
    simp [f]
  · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- At `p = 1 / 2`, `ProbabilityTheory.bernoulliHomMeasure ℕ p` coincides with `fairCoinMeasure`.
-/
theorem bernoulliHomMeasure_one_half_eq_fairCoinMeasure :
    ProbabilityTheory.bernoulliHomMeasure ℕ ⟨1 / 2, by constructor <;> norm_num⟩ =
      fairCoinMeasure := by
  rw [ProbabilityTheory.bernoulliHomMeasure_def, ProbabilityTheory.bernoulliProdMeasure_def,
    fairCoinMeasure_def,
    show ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ =
      fairCoinBitMeasure from fairCoinBitMeasure_def.symm]

end BernoulliMeasures

section FourthMomentAndBernoulliSLLN

private lemma count_true_prefixWord_eq_sum (X : ℕ → Bool) (m : ℕ) :
    ((prefixWord X m).count true : ℝ) = ∑ i ∈ Finset.range m, if X i then (1 : ℝ) else 0 := by
  induction m with
  | zero => simp [prefixWord_zero]
  | succ m ih =>
    rw [prefixWord_succ, List.count_append, List.count_singleton, Finset.sum_range_succ]
    cases X m <;> simp [ih]

private lemma integrable_of_abs_le {μ : MeasureTheory.Measure (ℕ → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ] {f : (ℕ → Bool) → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ X, |f X| ≤ C) : MeasureTheory.Integrable f μ :=
  MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun X ↦ by simpa [Real.norm_eq_abs] using hC X)

private lemma abs_indicator_sub_unitInterval_le_one (p : unitInterval) (b : Bool) :
    |(if b then (1 : ℝ) else 0) - (p : ℝ)| ≤ 1 := by
  cases b <;> simp [abs_le] <;> constructor <;> linarith [p.property.1, p.property.2]

private def centeredBernoulliTerm (p : unitInterval) (i : ℕ) (X : ℕ → Bool) : ℝ :=
  (if X i then (1 : ℝ) else 0) - (p : ℝ)

private def centeredBernoulliSum (p : unitInterval) (m : ℕ) (X : ℕ → Bool) : ℝ :=
  ∑ i ∈ Finset.range m, centeredBernoulliTerm p i X

private lemma measurable_centeredBernoulliTerm (p : unitInterval) (i : ℕ) :
    Measurable (centeredBernoulliTerm p i) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ (if b then (1 : ℝ) else 0) - (p : ℝ))).comp
    (measurable_pi_apply i)

private lemma measurable_centeredBernoulliSum (p : unitInterval) (m : ℕ) :
    Measurable (centeredBernoulliSum p m) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_centeredBernoulliTerm p i

private lemma abs_centeredBernoulliSum_le (p : unitInterval) (m : ℕ) (X : ℕ → Bool) :
    |centeredBernoulliSum p m X| ≤ (m : ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ abs_indicator_sub_unitInterval_le_one p (X i)).trans (by simp)

private lemma integral_centeredBernoulliTerm_eq_zero (p : unitInterval) (n : ℕ) :
    ∫ X, centeredBernoulliTerm p n X ∂(ProbabilityTheory.bernoulliHomMeasure ℕ p) = 0 := by
  have hmap : (ProbabilityTheory.bernoulliHomMeasure ℕ p).map (fun X : ℕ → Bool ↦ X n) =
      ProbabilityTheory.bernoulliMeasure true false p := by
    rw [ProbabilityTheory.bernoulliHomMeasure_def, ProbabilityTheory.map_eval_bernoulliProdMeasure]
  rw [show ∫ X, centeredBernoulliTerm p n X ∂(ProbabilityTheory.bernoulliHomMeasure ℕ p) =
      ∫ b, ((if b then (1 : ℝ) else 0) - (p : ℝ))
        ∂(ProbabilityTheory.bernoulliMeasure true false p) by
    rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply n).aemeasurable
      MeasureTheory.AEStronglyMeasurable.of_discrete]; rfl,
    ProbabilityTheory.integral_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring

private lemma integral_centered_bernoulli_sum_fourth_le (p : unitInterval) (m : ℕ) :
    ∫ X, (centeredBernoulliSum p m X) ^ 4
        ∂(ProbabilityTheory.bernoulliHomMeasure ℕ p) ≤ 3 * (m : ℝ) ^ 2 := by
  let μ := ProbabilityTheory.bernoulliHomMeasure ℕ p
  let Y := centeredBernoulliTerm p
  let S := centeredBernoulliSum p
  -- Step 1: boundedness and integrability of all monomials `S n ^ a * Y n ^ b`
  have hY_meas : ∀ i : ℕ, Measurable (Y i) := measurable_centeredBernoulliTerm p
  have hS_meas : ∀ n : ℕ, Measurable (S n) := measurable_centeredBernoulliSum p
  have hY_bound : ∀ i X, |Y i X| ≤ 1 := fun i X ↦ abs_indicator_sub_unitInterval_le_one p (X i)
  have hSY_int : ∀ n a b : ℕ, MeasureTheory.Integrable (fun X ↦ S n X ^ a * Y n X ^ b) μ :=
    fun n a b ↦ integrable_of_abs_le (((hS_meas n).pow_const a).mul ((hY_meas n).pow_const b))
      ((n : ℝ) ^ a) fun X ↦ by
        rw [abs_mul, abs_pow, abs_pow]
        have h2 : |Y n X| ^ b ≤ 1 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (hY_bound n X) b
        simpa using mul_le_mul
          (pow_le_pow_left₀ (abs_nonneg _) (abs_centeredBernoulliSum_le p n X) a) h2
          (pow_nonneg (abs_nonneg _) b) (by positivity)
  have hS_int : ∀ n k, MeasureTheory.Integrable (fun X ↦ S n X ^ k) μ := fun n k ↦ by
    simpa using hSY_int n k 0
  have hY_int : ∀ n k, MeasureTheory.Integrable (fun X ↦ Y n X ^ k) μ := fun n k ↦ by
    simpa using hSY_int n 0 k
  -- Step 2: independence of `S n` and `Y n`, vanishing first moments, and unit moment bounds
  have hInd : ProbabilityTheory.iIndepFun Y μ :=
    (ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (fun _ : ℕ ↦ p)).comp
      (fun _ (b : Bool) ↦ (if b then (1 : ℝ) else 0) - (p : ℝ)) fun _ ↦ Measurable.of_discrete
  have hInd_SY : ∀ n : ℕ, ProbabilityTheory.IndepFun (S n) (Y n) μ := fun n ↦ by
    have hdisj : Disjoint (Finset.range n) {n} :=
      Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    have hcomp := (hInd.indepFun_finset (Finset.range n) {n} hdisj hY_meas).comp
      (Finset.measurable_sum (Finset.univ : Finset (Finset.range n)) fun i _ ↦
        measurable_pi_apply i)
      (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
    have hS_eq : (fun a ↦ ∑ i : Finset.range n, (fun i a ↦ Y i a) i a) = S n :=
      funext fun X ↦ Finset.sum_coe_sort (Finset.range n) (fun i ↦ Y i X)
    simpa only [Function.comp_def, hS_eq] using hcomp
  have hEY : ∀ n : ℕ, ∫ X, Y n X ∂μ = 0 := integral_centeredBernoulliTerm_eq_zero p
  have hES : ∀ n : ℕ, ∫ X, S n X ∂μ = 0 := fun n ↦ by
    induction n with
    | zero => simp [S, centeredBernoulliSum]
    | succ n ih =>
      simp_rw [show ∀ X, S (n + 1) X = S n X + Y n X from fun X ↦ Finset.sum_range_succ _ n]
      rw [MeasureTheory.integral_add (by simpa using hS_int n 1) (by simpa using hY_int n 1),
        ih, hEY n, add_zero]
  have hprod_eq : ∀ n a b : ℕ,
      ∫ X, S n X ^ a * Y n X ^ b ∂μ = (∫ X, S n X ^ a ∂μ) * (∫ X, Y n X ^ b ∂μ) :=
    fun n a b ↦ ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
      ((hInd_SY n).comp (measurable_id.pow_const a) (measurable_id.pow_const b))
      ((hS_meas n).pow_const a).aestronglyMeasurable
      ((hY_meas n).pow_const b).aestronglyMeasurable
  have hprod0 : ∀ n a b : ℕ, (a = 1 ∨ b = 1) → ∫ X, S n X ^ a * Y n X ^ b ∂μ = 0 := by
    rintro n a b (rfl | rfl)
    · rw [hprod_eq]; simp [hES n]
    · rw [hprod_eq]; simp [hEY n]
  have hEY_pow_le_one : ∀ n k : ℕ, ∫ X, Y n X ^ k ∂μ ≤ 1 := fun n k ↦ by
    have hbound : ∀ X, Y n X ^ k ≤ 1 := fun X ↦ (le_abs_self _).trans <| by
      simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hY_bound n X) k
    exact (MeasureTheory.integral_mono (hY_int n k) (MeasureTheory.integrable_const 1)
      hbound).trans_eq (by simp [μ])
  -- Step 3: inductive second-moment bound `E[S n ^ 2] ≤ n`
  have hES2 : ∀ n : ℕ, ∫ X, S n X ^ 2 ∂μ ≤ (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp [S, centeredBernoulliSum]
    | succ n ih =>
      have hSn1 : ∀ X, S (n + 1) X ^ 2 = (S n X ^ 2 + 2 * (S n X * Y n X)) + Y n X ^ 2 :=
        fun X ↦ by rw [show S (n + 1) X = S n X + Y n X from Finset.sum_range_succ _ n]; ring
      have hcross : ∫ X, 2 * (S n X * Y n X) ∂μ = 0 := by
        rw [MeasureTheory.integral_const_mul]; simpa using hprod0 n 1 1 (Or.inl rfl)
      have hI11 : MeasureTheory.Integrable (fun X ↦ 2 * (S n X * Y n X)) μ := by
        simpa using (hSY_int n 1 1).const_mul 2
      simp_rw [hSn1]
      rw [MeasureTheory.integral_add ((hS_int n 2).fun_add hI11) (hY_int n 2),
        MeasureTheory.integral_add (hS_int n 2) hI11, hcross, add_zero]
      push_cast; linarith [hEY_pow_le_one n 2]
  -- Step 4: inductive fourth-moment bound `E[S n ^ 4] ≤ 3 * n ^ 2`
  have hES4 : ∀ n : ℕ, ∫ X, S n X ^ 4 ∂μ ≤ 3 * (n : ℝ) ^ 2 := fun n ↦ by
    induction n with
    | zero => simp [S, centeredBernoulliSum]
    | succ n ih =>
      have hSn1 : ∀ X, S (n + 1) X ^ 4 =
          (((S n X ^ 4 + 4 * (S n X ^ 3 * Y n X)) + 6 * (S n X ^ 2 * Y n X ^ 2)) +
            4 * (S n X * Y n X ^ 3)) + Y n X ^ 4 := fun X ↦ by
        rw [show S (n + 1) X = S n X + Y n X from Finset.sum_range_succ _ n]; ring
      have h31 : ∫ X, 4 * (S n X ^ 3 * Y n X) ∂μ = 0 := by
        rw [MeasureTheory.integral_const_mul]; simpa using hprod0 n 3 1 (Or.inr rfl)
      have h13 : ∫ X, 4 * (S n X * Y n X ^ 3) ∂μ = 0 := by
        rw [MeasureTheory.integral_const_mul]; simpa using hprod0 n 1 3 (Or.inl rfl)
      have h22 : ∫ X, 6 * (S n X ^ 2 * Y n X ^ 2) ∂μ ≤ 6 * (n : ℝ) := by
        rw [MeasureTheory.integral_const_mul, hprod_eq]
        linarith [mul_le_mul (hES2 n) (hEY_pow_le_one n 2)
          (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)]
      have hI31 : MeasureTheory.Integrable (fun X ↦ 4 * (S n X ^ 3 * Y n X)) μ := by
        simpa using (hSY_int n 3 1).const_mul 4
      have hI13 : MeasureTheory.Integrable (fun X ↦ 4 * (S n X * Y n X ^ 3)) μ := by
        simpa using (hSY_int n 1 3).const_mul 4
      have hA := (hS_int n 4).fun_add hI31
      have hB := hA.fun_add ((hSY_int n 2 2).const_mul 6)
      simp_rw [hSn1]
      rw [MeasureTheory.integral_add (hB.fun_add hI13) (hY_int n 4),
        MeasureTheory.integral_add hB hI13,
        MeasureTheory.integral_add hA ((hSY_int n 2 2).const_mul 6),
        MeasureTheory.integral_add (hS_int n 4) hI31, h31, add_zero, h13, add_zero]
      push_cast; nlinarith [hEY_pow_le_one n 4]
  exact hES4 m

/-- Fourth-moment Chebyshev/Markov deviation bound for empirical frequencies under
`ProbabilityTheory.bernoulliHomMeasure ℕ p`. -/
theorem bernoulliHomMeasure_abs_freq_sub_ge_le (p : unitInterval) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p
        {X : ℕ → Bool | ε ≤ |((prefixWord X m).count true : ℝ) / m - (p : ℝ)|} ≤
      ENNReal.ofReal (3 / ((m : ℝ) ^ 2 * ε ^ 4)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- Step 1: rewrite the frequency-deviation event in terms of `(centeredBernoulliSum p m X) ^ 4`
  have hS_eq : ∀ X,
      ((prefixWord X m).count true : ℝ) / m - (p : ℝ) = centeredBernoulliSum p m X / (m : ℝ) :=
    fun X ↦ by
      simp only [centeredBernoulliSum, centeredBernoulliTerm, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← count_true_prefixWord_eq_sum]
      field_simp
  have hset : {X : ℕ → Bool | ε ≤ |((prefixWord X m).count true : ℝ) / m - (p : ℝ)|} =
      {X : ℕ → Bool | ((m : ℝ) * ε) ^ 4 ≤ (centeredBernoulliSum p m X) ^ 4} := by
    ext X
    simp only [Set.mem_ofPred_eq, hS_eq X, abs_div, abs_of_pos hm_pos, le_div_iff₀ hm_pos]
    rw [mul_comm ε (m : ℝ), show (centeredBernoulliSum p m X) ^ 4 = |centeredBernoulliSum p m X| ^ 4
      by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by decide : 4 ≠ 0)).symm
  -- Step 2: apply Markov's inequality and the fourth-moment upper bound `3 * m ^ 2`
  have hint4 : MeasureTheory.Integrable (fun X ↦ (centeredBernoulliSum p m X) ^ 4)
      (ProbabilityTheory.bernoulliHomMeasure ℕ p) :=
    integrable_of_abs_le ((measurable_centeredBernoulliSum p m).pow_const 4) ((m : ℝ) ^ 4)
      fun X ↦ by
        simpa [abs_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_centeredBernoulliSum_le p m X) 4
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun X ↦ by positivity :
      (0 : (ℕ → Bool) → ℝ) ≤ᵐ[ProbabilityTheory.bernoulliHomMeasure ℕ p]
        fun X ↦ (centeredBernoulliSum p m X) ^ 4)
    hint4 (((m : ℝ) * ε) ^ 4)
  have hreal : (ProbabilityTheory.bernoulliHomMeasure ℕ p).real
        {X | ((m : ℝ) * ε) ^ 4 ≤ (centeredBernoulliSum p m X) ^ 4} ≤
      3 / ((m : ℝ) ^ 2 * ε ^ 4) := by
    have hle := (le_div_iff₀' (by positivity)).mpr
      (hmarkov.trans (integral_centered_bernoulli_sum_fourth_le p m))
    exact hle.trans_eq (by field_simp)
  rw [hset, ← MeasureTheory.ofReal_measureReal
    (μ := ProbabilityTheory.bernoulliHomMeasure ℕ p)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma primrec_list_count_true : Primrec (fun σ : List Bool ↦ σ.count true) := by
  have hpred : PrimrecPred (fun p : List Bool × Bool × List Bool × ℕ ↦ p.2.1 = true) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true)
  have hacc : Primrec (fun p : List Bool × Bool × List Bool × ℕ ↦ p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_rec Primrec.id (Primrec.const 0)
    (Primrec.ite hpred (Primrec.succ.comp hacc) hacc).to₂).of_eq fun σ ↦ ?_
  induction σ with | nil => rfl | cons b τ ih => dsimp only [id_eq] at ih ⊢; cases b <;> simp [ih]

private lemma tsum_ofReal_div_sq_le (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal (C / ((n + 2 + k : ℕ) : ℝ) ^ 2)) ≤
      ENNReal.ofReal (C / ((n + 1 : ℕ) : ℝ)) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (∑ k ∈ Finset.range N, C / ((n + 2 + k : ℕ) : ℝ) ^ 2) =
        C * ∑ k ∈ Finset.range N, 1 / ((n + 2 + k : ℕ) : ℝ) ^ 2 by
      simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]; simp, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hterm : ∀ k : ℕ, 1 / ((n + 2 + k : ℕ) : ℝ) ^ 2 ≤
      1 / ((n + 1 + k : ℕ) : ℝ) - 1 / ((n + 1 + (k + 1) : ℕ) : ℝ) := fun k ↦ by
    rw [show ((n + 1 + (k + 1) : ℕ) : ℝ) = ((n + 2 + k : ℕ) : ℝ) by push_cast; ring,
      div_sub_div _ _ (by positivity) (by positivity),
      show 1 * ((n + 2 + k : ℕ) : ℝ) - ((n + 1 + k : ℕ) : ℝ) * 1 = 1 by push_cast; ring]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : n + 1 + k ≤ n + 2 + k)) (by positivity)
  calc (∑ k ∈ Finset.range N, 1 / ((n + 2 + k : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range N, (1 / ((n + 1 + k : ℕ) : ℝ) - 1 / ((n + 1 + (k + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 1 / ((n + 1 + 0 : ℕ) : ℝ) - 1 / ((n + 1 + N : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun k ↦ 1 / ((n + 1 + k : ℕ) : ℝ)) N
    _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
        simpa [one_div] using sub_le_self (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)

private lemma tail_freq_eventually_false (p : unitInterval) {X : ℕ → Bool}
    (hX : IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) X)
    {P : ℕ → ℕ → Prop} (hP_comp : ComputablePred (fun q : ℕ × ℕ ↦ P q.1 q.2)) {C : ℚ} (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, 2 ≤ m →
      ProbabilityTheory.bernoulliHomMeasure ℕ p
          {Y : ℕ → Bool | P m ((prefixWord Y m).count true)} ≤
        ENNReal.ofReal ((C : ℝ) / (m : ℝ) ^ 2)) :
    ∃ N : ℕ, ∀ m : ℕ, N + 2 ≤ m → ¬ P m ((prefixWord X m).count true) := by
  let V : ℕ → Set (ℕ → Bool) := fun n ↦
    {Y : ℕ → Bool | ∃ m : ℕ, n + 2 ≤ m ∧ P m ((prefixWord Y m).count true)}
  -- Step 1: present `V` as a uniformly c.e. open sequence of prefix cylinders
  have hV_eq : ∀ n : ℕ, V n =
      ⋃ (σ : List Bool) (_ : n + 2 ≤ σ.length ∧ P σ.length (σ.count true)),
        PiNat.wordCylinder σ := fun n ↦ by
    ext Y; simp only [V, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨m, hm, hPm⟩ ↦ ⟨prefixWord Y m, ⟨by simpa, by simpa⟩, by simp⟩, ?_⟩
    rintro ⟨σ, ⟨hlen, hPσ⟩, hYσ⟩
    exact ⟨σ.length, hlen, by rw [mem_wordCylinder_iff_prefixWord.mp hYσ]; exact hPσ⟩
  have hlen : Computable (fun q : ℕ × List Bool ↦ q.2.length) :=
    Primrec.list_length.to_comp.comp Computable.snd
  have hR_comp : ComputablePred (fun q : ℕ × List Bool ↦
      q.1 + 2 ≤ q.2.length ∧ P q.2.length (q.2.count true)) :=
    (computablePred_comp (PrimrecPred.computablePred Primrec.nat_le)
      ((Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp.pair hlen)).and
      (computablePred_comp hP_comp
        (hlen.pair (primrec_list_count_true.to_comp.comp Computable.snd)))
  -- Step 2: bound `μ_p (V n)` by the computable vanishing rational rate `C / (n + 1)`
  let g : ℕ → ℚ := fun n ↦ C / ((n + 1 : ℕ) : ℚ)
  have hg_comp : Computable g :=
    computable_rat_div.comp (Computable.const C) (computable_rat_ofNat.comp Primrec.succ.to_comp)
  have hg_tend : Filter.Tendsto (fun n : ℕ ↦ (g n : ℝ)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simp_rw [Nat.cast_add, Nat.cast_one]
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [g, div_eq_mul_inv] using (tendsto_const_nhds (x := (C : ℝ))).mul hinv
  have hV_meas : ∀ n : ℕ,
      ProbabilityTheory.bernoulliHomMeasure ℕ p (V n) ≤ ENNReal.ofReal (g n) := fun n ↦ by
    have hsub : V n ⊆
        ⋃ k : ℕ, {Y : ℕ → Bool | P (n + 2 + k) ((prefixWord Y (n + 2 + k)).count true)} := by
      rintro Y ⟨m, hm, hPm⟩
      exact Set.mem_iUnion.mpr ⟨m - (n + 2), by simpa [show n + 2 + (m - (n + 2)) = m by omega]⟩
    refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_iUnion_le _).trans ?_)
    refine (tsum_le_tsum fun k ↦ hbound (n + 2 + k) (by omega)).trans ?_
    simpa [g] using tsum_ofReal_div_sq_le (C : ℝ) (by exact_mod_cast hC) n
  -- Step 3: apply computable-rate randomness to obtain an index `N` with `X ∉ V N`
  have hnot := hX.not_mem_iInter_of_computable_rate hg_comp hg_tend
    (isUniformCEOpenSeq_iff.mpr ⟨_, hR_comp.to_re, hV_eq⟩) hV_meas
  rw [Set.mem_iInter, not_forall] at hnot; obtain ⟨N, hN⟩ := hnot
  exact ⟨N, fun m hm hPm ↦ hN ⟨m, hm, hPm⟩⟩

/-- Strong Law of Large Numbers for Martin-Löf random sequences under
`ProbabilityTheory.bernoulliHomMeasure ℕ p`. -/
theorem IsMartinLofRandomFor.tendsto_freq_of_bernoulliHomMeasure (p : unitInterval)
    {X : ℕ → Bool} (hX : IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) X) :
    Filter.Tendsto (fun m : ℕ ↦ ((prefixWord X m).count true : ℝ) / (m : ℝ))
      Filter.atTop (nhds (p : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r₁, hr₁_lt, hr₁_gt⟩ := exists_rat_btwn (sub_lt_self (p : ℝ) hε)
  obtain ⟨r₂, hr₂_lt, hr₂_gt⟩ := exists_rat_btwn (lt_add_of_pos_right (p : ℝ) hε)
  have htail : ∀ (δ : ℝ) (_ : 0 < δ) (P : ℕ → ℕ → Prop),
      ComputablePred (fun q : ℕ × ℕ ↦ P q.1 q.2) →
      (∀ m ≥ 2, ∀ Y : ℕ → Bool, P m ((prefixWord Y m).count true) →
        δ ≤ |((prefixWord Y m).count true : ℝ) / (m : ℝ) - (p : ℝ)|) →
      ∃ N : ℕ, ∀ m : ℕ, N + 2 ≤ m → ¬ P m ((prefixWord X m).count true) := by
    intro δ hδ P hP hsub
    obtain ⟨C, hC⟩ := exists_rat_gt (3 / δ ^ 4)
    have hC0 : 0 ≤ C := by exact_mod_cast (lt_of_le_of_lt (by positivity) hC : (0 : ℝ) < C).le
    refine tail_freq_eventually_false p hX (P := P) hP hC0 fun m hm ↦ ?_
    refine (MeasureTheory.measure_mono fun Y hY ↦ hsub m hm Y hY).trans
      ((bernoulliHomMeasure_abs_freq_sub_ge_le p (by omega) hδ).trans
        (ENNReal.ofReal_le_ofReal ?_))
    rw [show 3 / ((m : ℝ) ^ 2 * δ ^ 4) = (3 / δ ^ 4) / (m : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right hC.le (by positivity)
  have hdiv_comp : Computable (fun q : ℕ × ℕ ↦ (q.2 : ℚ) / (q.1 : ℚ)) :=
    computable_rat_div.comp (computable_rat_ofNat.comp Computable.snd)
      (computable_rat_ofNat.comp Computable.fst)
  let P₁ : ℕ → ℕ → Prop := fun m c ↦ (c : ℚ) / (m : ℚ) ≤ r₁
  let P₂ : ℕ → ℕ → Prop := fun m c ↦ r₂ ≤ (c : ℚ) / (m : ℚ)
  obtain ⟨N₁, hN₁⟩ := htail ((p : ℝ) - r₁) (sub_pos.mpr hr₁_gt) P₁
    (computablePred_comp computablePred_rat_le (hdiv_comp.pair (Computable.const r₁)))
    fun m _ Y hY ↦ by
      have hYr : ((prefixWord Y m).count true : ℝ) / m ≤ r₁ := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hY
      rw [abs_sub_comm]; exact (sub_le_sub_left hYr (p : ℝ)).trans (le_abs_self _)
  obtain ⟨N₂, hN₂⟩ := htail (r₂ - (p : ℝ)) (sub_pos.mpr hr₂_lt) P₂
    (computablePred_comp computablePred_rat_le ((Computable.const r₂).pair hdiv_comp))
    fun m _ Y hY ↦ by
      have hYr : (r₂ : ℝ) ≤ ((prefixWord Y m).count true : ℝ) / m := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hY
      exact (sub_le_sub_right hYr (p : ℝ)).trans (le_abs_self _)
  refine ⟨max N₁ N₂ + 2, fun m hm ↦ ?_⟩
  have h1 : (r₁ : ℝ) < ((prefixWord X m).count true : ℝ) / m := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (not_le.mp (hN₁ m (by omega)))
  have h2 : ((prefixWord X m).count true : ℝ) / m < r₂ := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (not_le.mp (hN₂ m (by omega)))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end FourthMomentAndBernoulliSLLN

section ExchangeableSLLN

private lemma exists_bernoulliMeasure_eq (P : MeasureTheory.ProbabilityMeasure Bool) :
    ∃ p : unitInterval,
      (P : MeasureTheory.Measure Bool) = ProbabilityTheory.bernoulliMeasure true false p := by
  let μP : MeasureTheory.Measure Bool := (P : MeasureTheory.Measure Bool)
  let r : ℝ := μP.real {true}
  have hr0 : 0 ≤ r := MeasureTheory.measureReal_nonneg
  have huniv : μP.real Set.univ = 1 := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  refine ⟨⟨r, hr0, (MeasureTheory.measureReal_mono (Set.subset_univ {true})).trans_eq huniv⟩,
    MeasureTheory.Measure.ext_iff_singleton.mpr fun b ↦ ?_⟩
  cases b
  · have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext x; cases x <;> simp
    rw [bernoulliMeasure_singleton_false]; change μP {false} = ENNReal.ofReal (1 - r)
    rw [hcompl, MeasureTheory.measure_compl (measurableSet_singleton true)
        (MeasureTheory.measure_ne_top μP _), MeasureTheory.measure_univ,
      ← MeasureTheory.ofReal_measureReal (μ := μP) (s := {true}),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr0]
  · rw [bernoulliMeasure_singleton_true]
    exact (MeasureTheory.ofReal_measureReal (μ := μP) (s := {true})).symm

/-- Lifting uniform Bernoulli-sequence measure bounds to any exchangeable probability law on
`ℕ → Bool` via de Finetti's mixing representation. -/
theorem exchangeableLaw_measure_le_of_forall_bernoulliHomMeasure
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : TauCeti.Probability.ExchangeableLaw μ) {s : Set (ℕ → Bool)} (hs : MeasurableSet s)
    {c : ℝ≥0∞}
    (hle : ∀ p : unitInterval, ProbabilityTheory.bernoulliHomMeasure ℕ p s ≤ c) : μ s ≤ c := by
  obtain ⟨π, hπ, -⟩ := hμ.existsUnique_mixingLaw
  rw [hπ, MeasureTheory.Measure.deFinettiBarycenter_apply
    (π : MeasureTheory.Measure (MeasureTheory.ProbabilityMeasure Bool)) hs]
  have hpoint : ∀ P : MeasureTheory.ProbabilityMeasure Bool,
      (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (P : MeasureTheory.Measure Bool)) s ≤ c :=
    fun P ↦ by
      obtain ⟨p, hp⟩ := exists_bernoulliMeasure_eq P
      simpa [hp, ProbabilityTheory.bernoulliHomMeasure_def,
        ProbabilityTheory.bernoulliProdMeasure_def] using hle p
  refine (MeasureTheory.lintegral_mono hpoint).trans_eq ?_
  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

private abbrev CauchyArg := ((ℕ × List Bool) × ℕ) × ℕ

private def cauchyCutoff (k t : ℕ) : ℕ := 48 * (k + 1) ^ 4 * 2 ^ t + 2

private def cauchyFreqTest (k t : ℕ) : Set (ℕ → Bool) :=
  {X : ℕ → Bool | ∃ m₁ ≥ cauchyCutoff k t, ∃ m₂ ≥ cauchyCutoff k t,
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      |((prefixWord X m₁).count true : ℝ) / (m₁ : ℝ) -
        ((prefixWord X m₂).count true : ℝ) / (m₂ : ℝ)|}

private def cauchyFreqRel (k : ℕ) (q : ℕ × List Bool) (m₁ m₂ : ℕ) : Prop :=
  cauchyCutoff k q.1 ≤ m₁ ∧ cauchyCutoff k q.1 ≤ m₂ ∧ m₁ ≤ q.2.length ∧ m₂ ≤ q.2.length ∧
    (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ≤
      |((q.2.take m₁).count true : ℚ) / (m₁ : ℚ) - ((q.2.take m₂).count true : ℚ) / (m₂ : ℚ)|

private lemma computable_cauchyCutoff (k : ℕ) : Computable (cauchyCutoff k) := by
  have hpow2 : Primrec (fun t : ℕ ↦ 2 ^ t) :=
    (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq
      fun t ↦ by induction t with | zero => rfl | succ t ih => simp [Nat.pow_succ, ih]
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (48 * (k + 1) ^ 4)) hpow2)
    (Primrec.const 2)).to_comp

private lemma computablePred_cauchyFreqRel (k : ℕ) :
    ComputablePred (fun p : CauchyArg ↦ cauchyFreqRel k p.1.1 p.1.2 p.2) := by
  have hq : Computable (fun p : CauchyArg ↦ p.1.1) := Computable.fst.comp Computable.fst
  have hm1 : Computable (fun p : CauchyArg ↦ p.1.2) := Computable.snd.comp Computable.fst
  have hm2 : Computable (fun p : CauchyArg ↦ p.2) := Computable.snd
  have hlen : Computable (fun p : CauchyArg ↦ p.1.1.2.length) :=
    Primrec.list_length.to_comp.comp (Computable.snd.comp hq)
  have hnat : ComputablePred (fun p : ℕ × ℕ ↦ p.1 ≤ p.2) :=
    PrimrecPred.computablePred Primrec.nat_le
  have hf : ∀ {m : CauchyArg → ℕ}, Computable m →
      Computable (fun p ↦ ((p.1.1.2.take (m p)).count true : ℚ) / (m p : ℚ)) := fun hm ↦
    computable_rat_div.comp (computable_rat_ofNat.comp (primrec_list_count_true.to_comp.comp
      (Primrec.list_take.to_comp.comp hm (Computable.snd.comp hq))))
      (computable_rat_ofNat.comp hm)
  have hcut := (computable_cauchyCutoff k).comp (Computable.fst.comp hq)
  have hc5 : ComputablePred (fun p : CauchyArg ↦ (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ≤
      |((p.1.1.2.take p.1.2).count true : ℚ) / (p.1.2 : ℚ) -
        ((p.1.1.2.take p.2).count true : ℚ) / (p.2 : ℚ)|) :=
    computablePred_comp computablePred_rat_le
      ((Computable.const ((1 : ℚ) / ((k + 1 : ℕ) : ℚ))).pair
        (computable_rat_abs.comp (computable_rat_sub.comp (hf hm1) (hf hm2))))
  exact (computablePred_comp hnat (hcut.pair hm1)).and ((computablePred_comp hnat
    (hcut.pair hm2)).and ((computablePred_comp hnat (hm1.pair hlen)).and
    ((computablePred_comp hnat (hm2.pair hlen)).and hc5)))

private lemma isUniformCEOpenSeq_cauchyFreqTest (k : ℕ) :
    IsUniformCEOpenSeq (cauchyFreqTest k) := by
  have hlen_succ : Computable (fun p : (ℕ × List Bool) × ℕ ↦ p.1.2.length + 1) :=
    Primrec.succ.to_comp.comp
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))
  have hQ_ex2 : ComputablePred (fun p : (ℕ × List Bool) × ℕ ↦
      ∃ m₂ < p.1.2.length + 1, cauchyFreqRel k p.1 p.2 m₂) :=
    computablePred_comp (ComputablePred.exists_lt (p := fun p m₂ ↦ cauchyFreqRel k p.1 p.2 m₂)
      (computablePred_cauchyFreqRel k)) (Computable.id.pair hlen_succ)
  have hQ_ex1 : ComputablePred (fun q : ℕ × List Bool ↦
      ∃ m₁ < q.2.length + 1, ∃ m₂ < q.2.length + 1, cauchyFreqRel k q m₁ m₂) :=
    computablePred_comp (ComputablePred.exists_lt
      (p := fun q m₁ ↦ ∃ m₂ < q.2.length + 1, cauchyFreqRel k q m₁ m₂) hQ_ex2)
      (Computable.id.pair (Primrec.succ.to_comp.comp
        (Primrec.list_length.to_comp.comp Computable.snd)))
  refine isUniformCEOpenSeq_iff.mpr ⟨_, hQ_ex1.to_re, fun t ↦ ?_⟩
  ext X; simp only [cauchyFreqTest, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨m₁, hm₁, m₂, hm₂, hdist⟩ ↦ ?_, ?_⟩
  · refine ⟨prefixWord X (max m₁ m₂), ⟨m₁, by rw [length_prefixWord]; omega,
      m₂, by rw [length_prefixWord]; omega, hm₁, hm₂,
      by rw [length_prefixWord]; exact le_max_left _ _,
      by rw [length_prefixWord]; exact le_max_right _ _, ?_⟩, by simp⟩
    rw [take_prefixWord X (le_max_left _ _), take_prefixWord X (le_max_right _ _),
      ← Rat.cast_le (K := ℝ)]; push_cast; rw [← Nat.cast_add_one k]; exact hdist
  · rintro ⟨σ, ⟨m₁, -, m₂, -, hm₁, hm₂, hlen₁, hlen₂, hdist⟩, hXσ⟩
    have hσeq : prefixWord X σ.length = σ := mem_wordCylinder_iff_prefixWord.mp hXσ
    dsimp only at hm₁ hm₂ hlen₁ hlen₂ hdist; refine ⟨m₁, hm₁, m₂, hm₂, ?_⟩
    rw [← Rat.cast_le (K := ℝ)] at hdist; push_cast at hdist; rw [← Nat.cast_add_one k] at hdist
    rw [show prefixWord X m₁ = σ.take m₁ by rw [← hσeq, take_prefixWord X hlen₁],
      show prefixWord X m₂ = σ.take m₂ by rw [← hσeq, take_prefixWord X hlen₂]]
    exact hdist

private lemma bernoulliHomMeasure_cauchyFreqTest_le (p : unitInterval) (k t : ℕ) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p (cauchyFreqTest k t) ≤ (2 : ℝ≥0∞)⁻¹ ^ t := by
  let M : ℕ := cauchyCutoff k t
  let ε : ℝ := (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  have hsub : cauchyFreqTest k t ⊆ ⋃ j : ℕ, {X : ℕ → Bool |
      ε ≤ |((prefixWord X (M + j)).count true : ℝ) / ((M + j : ℕ) : ℝ) - (p : ℝ)|} := by
    intro X ⟨m₁, hm₁, m₂, hm₂, hdist⟩
    have hor : ε ≤ |((prefixWord X m₁).count true : ℝ) / (m₁ : ℝ) - (p : ℝ)| ∨
        ε ≤ |((prefixWord X m₂).count true : ℝ) / (m₂ : ℝ) - (p : ℝ)| := by
      have htri : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          |((prefixWord X m₁).count true : ℝ) / (m₁ : ℝ) - (p : ℝ)| +
            |((prefixWord X m₂).count true : ℝ) / (m₂ : ℝ) - (p : ℝ)| :=
        hdist.trans ((abs_sub_le _ (p : ℝ) _).trans_eq (by rw [abs_sub_comm (p : ℝ)]))
      by_contra hnot; push Not at hnot
      linarith [show ε + ε = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) by simp [ε]; ring]
    rcases hor with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨m₁ - M, by simpa [show M + (m₁ - M) = m₁ by omega]⟩
    · exact Set.mem_iUnion.mpr ⟨m₂ - M, by simpa [show M + (m₂ - M) = m₂ by omega]⟩
  let n : ℕ := 48 * (k + 1) ^ 4 * 2 ^ t
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_iUnion_le _).trans ?_)
  have hterm : ∀ j : ℕ, ProbabilityTheory.bernoulliHomMeasure ℕ p {X : ℕ → Bool |
        ε ≤ |((prefixWord X (M + j)).count true : ℝ) / ((M + j : ℕ) : ℝ) - (p : ℝ)|} ≤
      ENNReal.ofReal ((48 * ((k + 1 : ℕ) : ℝ) ^ 4) / ((n + 2 + j : ℕ) : ℝ) ^ 2) := fun j ↦ by
    refine (bernoulliHomMeasure_abs_freq_sub_ge_le p
      (by dsimp [M, cauchyCutoff]; omega) hε).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [show ((M + j : ℕ) : ℝ) = ((n + 2 + j : ℕ) : ℝ) by rfl]
    simp only [ε]; field_simp; ring
  refine (tsum_le_tsum hterm).trans
    ((tsum_ofReal_div_sq_le (48 * ((k + 1 : ℕ) : ℝ) ^ 4) (by positivity) n).trans ?_)
  have hbound : (48 * ((k + 1 : ℕ) : ℝ) ^ 4) / ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ)⁻¹ ^ t := by
    have hge : 48 * ((k + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ t ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [show 48 * ((k + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ t = (n : ℝ) by simp [n]]
      exact_mod_cast Nat.le_succ n
    rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  exact (ENNReal.ofReal_le_ofReal hbound).trans_eq (ofReal_half_pow t)

/-- Every sequence Martin-Löf random with respect to an exchangeable probability measure `μ` on
`ℕ → Bool` has a convergent empirical frequency of `true` bits in `[0, 1]`. -/
theorem IsMartinLofRandomFor.exists_tendsto_freq_of_exchangeableLaw
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : TauCeti.Probability.ExchangeableLaw μ) {X : ℕ → Bool}
    (hX : IsMartinLofRandomFor μ X) :
    ∃ p : unitInterval, Filter.Tendsto (fun m : ℕ ↦ ((prefixWord X m).count true : ℝ) / (m : ℝ))
      Filter.atTop (nhds (p : ℝ)) := by
  -- Step 1: lift uniform Bernoulli bounds on `cauchyFreqTest k` to a `μ`-Martin-Löf test
  have htest : ∀ k : ℕ, IsMartinLofTestFor μ (cauchyFreqTest k) := fun k ↦
    isMartinLofTestFor_iff.mpr ⟨isUniformCEOpenSeq_cauchyFreqTest k, fun t ↦
      exchangeableLaw_measure_le_of_forall_bernoulliHomMeasure hμ
        ((isUniformCEOpenSeq_cauchyFreqTest k).measurableSet t)
        fun p ↦ bernoulliHomMeasure_cauchyFreqTest_le p k t⟩
  -- Step 2: deduce that the empirical frequency sequence is Cauchy from test avoidance
  have hcauchy : CauchySeq (fun m : ℕ ↦ ((prefixWord X m).count true : ℝ) / (m : ℝ)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ht⟩ : ∃ t, X ∉ cauchyFreqTest k t := by
      simpa using hX (cauchyFreqTest k) (htest k)
    refine ⟨cauchyCutoff k t, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    simp only [cauchyFreqTest, Set.mem_ofPred_eq, not_exists, not_and, not_le] at ht
    rw [Real.dist_eq]; exact (ht m₁ hm₁ m₂ hm₂).trans (by simpa using hk)
  -- Step 3: conclude convergence to a limit in `[0, 1]`
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hl0 : 0 ≤ l := ge_of_tendsto hl (Filter.Eventually.of_forall fun m ↦ by positivity)
  have hl1 : l ≤ 1 := by
    refine le_of_tendsto hl (Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩)
    rw [div_le_one (by positivity)]
    exact_mod_cast (by simpa [length_prefixWord] using
      List.count_le_length (a := true) (l := prefixWord X m))
  exact ⟨⟨l, hl0, hl1⟩, hl⟩

end ExchangeableSLLN

end Computability
