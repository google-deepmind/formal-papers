module

public import PaperLib.Probability.SublinearExpectation.PengSpace

import TauCeti.Data.EReal.Operations

/-!
# Credal Realizations and Witnesses for Peng Sublinear Expectation Spaces

This module constructs concrete credal measure-envelope realizations of Peng sublinear expectation
spaces and non-degenerate Knightian separation witnesses, building on
`PaperLib.Probability.SublinearExpectation.PengSpace`:
1. **Bounded measurable Peng domain**: `boundedMeasurablePengDomain Ω` forms an
   `IsPengObservableSpace` on any measurable space `Ω`.
2. **All-moment credal Peng domain and extended bridge**: `credalMomentPengDomain 𝓟` forms an
   `IsPengObservableSpace` for any family `𝓟` of probability measures, and restricting an
   `IsExtendedSublinearExpectation` yields an `IsPengSublinearExpectation`.
3. **Credal Peng upper expectation**: `credalPengUpperExpectation 𝓟` forms a Peng sublinear
   expectation space on both `boundedMeasurablePengDomain Ω` and `credalMomentPengDomain 𝓟`
   whenever `𝓟` is nonempty, recovering `upperExpectation`, `lowerExpectationMeasure`,
   `upperProb`, and `lowerProb`.
4. **Non-degenerate witnesses**: `boolDiracCredal` exhibits strict capacity separation
   `0 = pengLowerCapacity < pengUpperCapacity = 1` on `Bool`, and `natDiracCredal` exhibits an
   unbounded `⊤`-valued observable alongside strict Knightian gap on `ℕ`.

## Main declarations

* `ProbabilityTheory.boundedMeasurablePengDomain`,
  `ProbabilityTheory.isPengObservableSpace_boundedMeasurablePengDomain`: bounded measurable Peng
  observable domain.
* `ProbabilityTheory.IsExtendedSublinearExpectation.isPengSublinearExpectation`: restriction of an
  extended sublinear expectation to a Peng observable space.
* `ProbabilityTheory.credalMomentPengDomain`,
  `ProbabilityTheory.isPengObservableSpace_credalMomentPengDomain`,
  `ProbabilityTheory.credalPengUpperExpectation`: all-moment-integrable credal Peng domain and
  credal Peng upper expectation.
* `ProbabilityTheory.isPengSublinearExpectation_credalMomentPengDomain`,
  `ProbabilityTheory.isPengSublinearExpectation_boundedMeasurablePengDomain`,
  `ProbabilityTheory.credalPengUpperExpectation_eq_upperExpectation_of_bounded`,
  `ProbabilityTheory.pengLowerExpectation_credal_eq_lowerExpectationMeasure_of_bounded`,
  `ProbabilityTheory.pengUpperCapacity_boundedMeasurable_eq_upperProb`,
  `ProbabilityTheory.pengLowerCapacity_boundedMeasurable_eq_lowerProb`,
  `ProbabilityTheory.pengUpperCapacity_credalMoment_eq_upperProb`,
  `ProbabilityTheory.pengLowerCapacity_credalMoment_eq_lowerProb`: credal sublinear expectation
  axioms and recovery of real-valued credal expectations and capacities.
* `ProbabilityTheory.isPengSublinearExpectation_boolDiracCredal`,
  `ProbabilityTheory.pengLowerCapacity_boolDiracCredal_singleton_true`,
  `ProbabilityTheory.pengUpperCapacity_boolDiracCredal_singleton_true`,
  `ProbabilityTheory.pengLowerCapacity_lt_pengUpperCapacity_boolDiracCredal`,
  `ProbabilityTheory.isPengSublinearExpectation_natDiracCredal`,
  `ProbabilityTheory.credalPengUpperExpectation_natDiracCredal_natCast`,
  `ProbabilityTheory.pengLowerCapacity_natDiracCredal_singleton_zero`,
  `ProbabilityTheory.pengUpperCapacity_natDiracCredal_singleton_zero`,
  `ProbabilityTheory.pengLowerExpectation_natDiracCredal_indicator_zero`,
  `ProbabilityTheory.credalPengUpperExpectation_natDiracCredal_indicator_zero`,
  `ProbabilityTheory.exists_isPengSublinearExpectation_unbounded_strict_gap_nat`: non-degenerate
  witnesses and exact Knightian separation evaluations on `Bool` and `ℕ`.

## References

* Yi Wu, Xuejun Wang, *The von Bahr-Esseen type inequality under sub-linear expectations and
  applications*, arXiv:2312.08781 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bounded measurable Peng domain -/

section BoundedMeasurablePengDomain

/-- **Bounded measurable Peng domain** `{X : Ω → ℝ | Measurable X ∧ ∃ M, ∀ ω, |X ω| ≤ M}`. -/
def boundedMeasurablePengDomain (Ω : Type*) [MeasurableSpace Ω] : Set (Ω → ℝ) :=
  {X : Ω → ℝ | Measurable X ∧ ∃ M : ℝ, ∀ ω : Ω, |X ω| ≤ M}

/-- Definitional unfolding of `boundedMeasurablePengDomain Ω`. -/
theorem boundedMeasurablePengDomain_def (Ω : Type*) [MeasurableSpace Ω] :
    boundedMeasurablePengDomain Ω =
      {X : Ω → ℝ | Measurable X ∧ ∃ M : ℝ, ∀ ω : Ω, |X ω| ≤ M} := by rfl

/-- Membership characterization for `boundedMeasurablePengDomain Ω`. -/
@[simp, grind =] theorem mem_boundedMeasurablePengDomain_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} :
    X ∈ boundedMeasurablePengDomain Ω ↔ Measurable X ∧ ∃ M : ℝ, ∀ ω : Ω, |X ω| ≤ M := by rfl

/-- `boundedMeasurablePengDomain Ω` is a Peng observable space. -/
theorem isPengObservableSpace_boundedMeasurablePengDomain (Ω : Type*) [MeasurableSpace Ω] :
    IsPengObservableSpace (boundedMeasurablePengDomain Ω) := by
  refine isPengObservableSpace_iff.mpr ⟨fun _ hX ↦ hX.1, fun n X φ hX hφ ↦ ⟨?_, ?_⟩⟩
  · exact hφ.continuous.measurable.comp (Measurable.of_eval fun i ↦ (hX i).1)
  · choose M_X hM_X using fun i ↦ (hX i).2
    obtain ⟨A, _, k, hpoly⟩ := hφ.polynomial_growth
    set M : ℝ := ∑ i : Fin n, max (M_X i) 0
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ le_max_right _ 0
    refine ⟨A * (1 + M ^ k), fun ω ↦ ?_⟩
    have hnorm : ‖fun i ↦ X i ω‖ ≤ M := (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦ by
      rw [Real.norm_eq_abs]
      exact (hM_X i ω).trans ((le_max_left (M_X i) 0).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_right (M_X j) 0) (Finset.mem_univ i)))
    exact (hpoly _).trans (by gcongr)

end BoundedMeasurablePengDomain

/-! ### 2. Credal realizations on all-moment and bounded domains -/

section CredalPengRealization
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (1 + a) ^ m ≤ (2 : ℝ) ^ m * (1 + a ^ m) := by
  have h1 : 1 + a ≤ 2 * max 1 a := by linarith [le_max_left 1 a, le_max_right 1 a]
  calc (1 + a) ^ m ≤ (2 * max 1 a) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = (2 : ℝ) ^ m * (max 1 a) ^ m := mul_pow 2 (max 1 a) m
    _ ≤ (2 : ℝ) ^ m * (1 + a ^ m) := by
      gcongr; rcases le_total 1 a with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
      · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (pow_nonneg ha m)

private lemma sum_pow_le_card_pow_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (r : ℕ) :
    (∑ i ∈ s, f i) ^ r ≤ (s.card : ℝ) ^ r * (1 + ∑ i ∈ s, f i ^ r) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_mem_eq_sup' hs f
    have hle : ∑ i ∈ s, f i ≤ (s.card : ℝ) * f i₀ := by
      calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f i₀ := Finset.sum_le_sum fun i hi ↦ by
            rw [← hmax]; exact Finset.le_sup' f hi
        _ = (s.card : ℝ) * f i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hf i) hle r
    calc (∑ i ∈ s, f i) ^ r ≤ (s.card : ℝ) ^ r * f i₀ ^ r := by rwa [mul_pow] at hpow
      _ ≤ (s.card : ℝ) ^ r * (1 + ∑ i ∈ s, f i ^ r) := by
        gcongr
        exact (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hf j) r) hi₀).trans
          (le_add_of_nonneg_left zero_le_one)

/-- **Extended-to-Peng bridge**: restricting any extended sublinear expectation
`(𝓗_ext, Eh_ext)` to a Peng observable space `𝓗` embedding into `𝓗_ext` yields a Peng sublinear
expectation space. -/
theorem IsExtendedSublinearExpectation.isPengSublinearExpectation
    {𝓗_ext : Set (Ω → EReal)} {Eh_ext : (Ω → EReal) → EReal}
    (hExt : IsExtendedSublinearExpectation 𝓗_ext Eh_ext) {𝓗 : Set (Ω → ℝ)}
    (h𝓗 : IsPengObservableSpace 𝓗) (hmem : ∀ X ∈ 𝓗, (fun ω ↦ (X ω : EReal)) ∈ 𝓗_ext) :
    IsPengSublinearExpectation 𝓗 (fun X ↦ Eh_ext (fun ω ↦ (X ω : EReal))) := by
  refine isPengSublinearExpectation_iff.mpr
    ⟨h𝓗, fun X Y hX hY hXY ↦
      hExt.mono (hmem X hX) (hmem Y hY) fun ω ↦ EReal.coe_le_coe_iff.mpr (hXY ω),
      fun c ↦ hExt.map_const c, ?_, ?_⟩
  · intro X Y hX hY htb hbt
    have hsum : (fun ω ↦ ((X + Y) ω : EReal)) =
        (fun ω ↦ (X ω : EReal)) + fun ω ↦ (Y ω : EReal) := by ext ω; simp [EReal.coe_add]
    rw [hsum]
    exact hExt.map_add_le (hmem X hX) (hmem Y hY) (hsum ▸ hmem (X + Y) (h𝓗.add_mem hX hY)) htb hbt
  · intro lam X hlam hX
    have hmul : (fun ω ↦ ((lam * X ω : ℝ) : EReal)) =
        fun ω ↦ (lam : EReal) * (X ω : EReal) := by ext ω; exact EReal.coe_mul lam (X ω)
    rw [hmul]; exact hExt.map_smul_of_nonneg hlam.le (hmem X hX)

/-- **All-moment credal Peng domain** `{X | Measurable X ∧ ∀ k P ∈ 𝓟, Integrable |X|^k P}`. -/
def credalMomentPengDomain (𝓟 : Set (Measure Ω)) : Set (Ω → ℝ) :=
  {X : Ω → ℝ | Measurable X ∧ ∀ k : ℕ, ∀ P ∈ 𝓟, Integrable (fun ω ↦ |X ω| ^ k) P}

/-- Definitional unfolding of `credalMomentPengDomain 𝓟`. -/
theorem credalMomentPengDomain_def (𝓟 : Set (Measure Ω)) :
    credalMomentPengDomain 𝓟 =
      {X : Ω → ℝ | Measurable X ∧ ∀ k : ℕ, ∀ P ∈ 𝓟, Integrable (fun ω ↦ |X ω| ^ k) P} := by rfl

/-- Membership characterization for `credalMomentPengDomain 𝓟`. -/
@[simp, grind =] theorem mem_credalMomentPengDomain_iff {𝓟 : Set (Measure Ω)} {X : Ω → ℝ} :
    X ∈ credalMomentPengDomain 𝓟 ↔
      Measurable X ∧ ∀ k : ℕ, ∀ P ∈ 𝓟, Integrable (fun ω ↦ |X ω| ^ k) P := by rfl

/-- Every bounded measurable observable belongs to `credalMomentPengDomain 𝓟`. -/
theorem boundedMeasurablePengDomain_subset_credalMomentPengDomain {𝓟 : Set (Measure Ω)}
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    boundedMeasurablePengDomain Ω ⊆ credalMomentPengDomain 𝓟 := by
  rintro X ⟨hXm, M, hM⟩; refine ⟨hXm, fun k P hP ↦ ?_⟩; have := hprob P hP
  refine (integrable_const ((max M 0) ^ k)).mono'
    ((continuous_abs.measurable.comp hXm).pow_const k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hM ω).trans (le_max_left M 0)) k

/-- Every observable in `credalMomentPengDomain 𝓟` is `P`-integrable for all `P ∈ 𝓟`. -/
theorem integrable_of_mem_credalMomentPengDomain {𝓟 : Set (Measure Ω)} {X : Ω → ℝ}
    (hX : X ∈ credalMomentPengDomain 𝓟) {P : Measure Ω} (hP : P ∈ 𝓟) : Integrable X P :=
  (hX.2 1 P hP).mono' hX.1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

/-- `credalMomentPengDomain 𝓟` is a Peng observable space whenever `𝓟` consists of probability
measures. -/
theorem isPengObservableSpace_credalMomentPengDomain {𝓟 : Set (Measure Ω)}
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    IsPengObservableSpace (credalMomentPengDomain 𝓟) := by
  refine isPengObservableSpace_iff.mpr ⟨fun _ hX ↦ hX.1, fun n X φ hX hφ ↦ ?_⟩
  have hmeas : Measurable (fun ω ↦ φ (fun i ↦ X i ω)) :=
    hφ.continuous.measurable.comp (Measurable.of_eval fun i ↦ (hX i).1)
  refine ⟨hmeas, fun k P hP ↦ ?_⟩; have := hprob P hP
  obtain ⟨A, hA, m, hpoly⟩ := hφ.polynomial_growth
  set C : ℝ := (A * (1 + (n : ℝ) ^ m)) ^ k * (2 : ℝ) ^ k * (1 + (n : ℝ) ^ k)
  have hint_dom : Integrable (fun ω ↦ C * (1 + ∑ i : Fin n, |X i ω| ^ (m * k))) P :=
    ((integrable_const (1 : ℝ)).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (hX i).2 (m * k) P hP)).const_mul C
  refine hint_dom.mono' ((continuous_abs.measurable.comp hmeas).pow_const k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]
  have hnorm_le : ‖fun i ↦ X i ω‖ ≤ ∑ i : Fin n, |X i ω| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).mpr fun i ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j ↦ |X j ω|) (fun j _ ↦ abs_nonneg (X j ω))
        (Finset.mem_univ i)
  have h1 : (∑ i : Fin n, |X i ω|) ^ m ≤ (n : ℝ) ^ m * (1 + ∑ i : Fin n, |X i ω| ^ m) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sum_pow_le_card_pow_mul Finset.univ (fun i ↦ |X i ω|) (fun i ↦ abs_nonneg _) m
  have h2 : |φ (fun i ↦ X i ω)| ≤ A * (1 + (n : ℝ) ^ m) * (1 + ∑ i : Fin n, |X i ω| ^ m) := by
    have : 0 ≤ ∑ i : Fin n, |X i ω| ^ m := Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) m
    calc |φ (fun i ↦ X i ω)| ≤ A * (1 + ‖fun i ↦ X i ω‖ ^ m) := hpoly _
      _ ≤ A * (1 + (∑ i : Fin n, |X i ω|) ^ m) := by gcongr
      _ ≤ A * (1 + (n : ℝ) ^ m * (1 + ∑ i : Fin n, |X i ω| ^ m)) := by gcongr
      _ ≤ A * (1 + (n : ℝ) ^ m) * (1 + ∑ i : Fin n, |X i ω| ^ m) := by
        have : 0 ≤ (n : ℝ) ^ m := by positivity
        nlinarith [hA.le]
  have h3 : (∑ i : Fin n, |X i ω| ^ m) ^ k ≤
      (n : ℝ) ^ k * (1 + ∑ i : Fin n, |X i ω| ^ (m * k)) := by
    simpa only [Finset.card_univ, Fintype.card_fin, ← pow_mul] using
      sum_pow_le_card_pow_mul Finset.univ (fun i ↦ |X i ω| ^ m)
        (fun i ↦ pow_nonneg (abs_nonneg _) m) k
  have h4 : (1 + ∑ i : Fin n, |X i ω| ^ m) ^ k ≤
      (2 : ℝ) ^ k * (1 + (n : ℝ) ^ k) * (1 + ∑ i : Fin n, |X i ω| ^ (m * k)) := by
    have : 0 ≤ ∑ i : Fin n, |X i ω| ^ (m * k) :=
      Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) (m * k)
    calc (1 + ∑ i : Fin n, |X i ω| ^ m) ^ k
        ≤ (2 : ℝ) ^ k * (1 + (∑ i : Fin n, |X i ω| ^ m) ^ k) :=
          one_add_pow_le (Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) m) k
      _ ≤ (2 : ℝ) ^ k * (1 + (n : ℝ) ^ k * (1 + ∑ i : Fin n, |X i ω| ^ (m * k))) := by gcongr
      _ ≤ (2 : ℝ) ^ k * (1 + (n : ℝ) ^ k) * (1 + ∑ i : Fin n, |X i ω| ^ (m * k)) := by
        have : 0 ≤ (n : ℝ) ^ k := by positivity
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  calc |φ (fun i ↦ X i ω)| ^ k
      ≤ (A * (1 + (n : ℝ) ^ m) * (1 + ∑ i : Fin n, |X i ω| ^ m)) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) h2 k
    _ = (A * (1 + (n : ℝ) ^ m)) ^ k * (1 + ∑ i : Fin n, |X i ω| ^ m) ^ k := mul_pow _ _ k
    _ ≤ (A * (1 + (n : ℝ) ^ m)) ^ k *
          ((2 : ℝ) ^ k * (1 + (n : ℝ) ^ k) * (1 + ∑ i : Fin n, |X i ω| ^ (m * k))) := by gcongr
    _ = C * (1 + ∑ i : Fin n, |X i ω| ^ (m * k)) := by ring

/-- **Credal Peng upper expectation** `⨆ P ∈ 𝓟, extendedIntegral P (fun ω ↦ (X ω : EReal))`. -/
noncomputable def credalPengUpperExpectation (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : EReal :=
  credalExtendedUpperExpectation 𝓟 (fun ω ↦ (X ω : EReal))

/-- Function-level unfolding of `credalPengUpperExpectation 𝓟`. -/
theorem credalPengUpperExpectation_def (𝓟 : Set (Measure Ω)) :
    credalPengUpperExpectation 𝓟 =
      fun X ↦ credalExtendedUpperExpectation 𝓟 (fun ω ↦ (X ω : EReal)) := by rfl

/-- Pointwise evaluation of `credalPengUpperExpectation 𝓟 X`. -/
@[simp, grind =] theorem credalPengUpperExpectation_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    credalPengUpperExpectation 𝓟 X = credalExtendedUpperExpectation 𝓟 (fun ω ↦ (X ω : EReal)) := by
  rfl

private lemma mem_credalExtendedDom_of_mem_credalMoment {𝓟 : Set (Measure Ω)} {X : Ω → ℝ}
    (hX : X ∈ credalMomentPengDomain 𝓟) : (fun ω ↦ (X ω : EReal)) ∈ credalExtendedDom 𝓟 := by
  refine mem_credalExtendedDom_iff.mpr
    ⟨hX.1.coe_real_ereal, fun ω ↦ EReal.coe_ne_bot (X ω), fun P hP ↦ ?_⟩
  have hneg : Integrable (-X) P := (integrable_of_mem_credalMomentPengDomain hX hP).neg
  have hfun : (fun ω ↦ (-(X ω : EReal)).toENNReal) = fun ω ↦ ENNReal.ofReal (-X ω) := by
    ext ω; rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [hfun]
  exact (lintegral_mono fun ω ↦ Real.ofReal_le_eNorm (-X ω)).trans_lt hneg.hasFiniteIntegral

/-- For any nonempty credal set `𝓟` of probability measures,
`(credalMomentPengDomain 𝓟, credalPengUpperExpectation 𝓟)` is a Peng sublinear expectation
space. -/
theorem isPengSublinearExpectation_credalMomentPengDomain {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    IsPengSublinearExpectation (credalMomentPengDomain 𝓟) (credalPengUpperExpectation 𝓟) :=
  (isExtendedSublinearExpectation_credalExtendedUpperExpectation hne hprob)
    |>.isPengSublinearExpectation (isPengObservableSpace_credalMomentPengDomain hprob)
      fun _ hX ↦ mem_credalExtendedDom_of_mem_credalMoment hX

/-- For any nonempty credal set `𝓟` of probability measures,
`(boundedMeasurablePengDomain Ω, credalPengUpperExpectation 𝓟)` is a Peng sublinear expectation
space. -/
theorem isPengSublinearExpectation_boundedMeasurablePengDomain {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    IsPengSublinearExpectation (boundedMeasurablePengDomain Ω) (credalPengUpperExpectation 𝓟) :=
  (isExtendedSublinearExpectation_credalExtendedUpperExpectation hne hprob)
    |>.isPengSublinearExpectation (isPengObservableSpace_boundedMeasurablePengDomain Ω)
      fun _ hX ↦ mem_credalExtendedDom_of_mem_credalMoment
        (boundedMeasurablePengDomain_subset_credalMomentPengDomain hprob hX)

private lemma bddAbove_image_integral_of_bounded {𝓟 : Set (Measure Ω)}
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : X ∈ boundedMeasurablePengDomain Ω) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) := by
  rcases hX.2 with ⟨M, hM⟩
  refine ⟨max M 0, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hprob Q hQ
  have hint := integrable_of_mem_credalMomentPengDomain
    (boundedMeasurablePengDomain_subset_credalMomentPengDomain hprob hX) hQ
  calc ∫ ω, X ω ∂Q ≤ |∫ ω, X ω ∂Q| := le_abs_self _
    _ ≤ ∫ ω, |X ω| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, max M 0 ∂Q := integral_mono hint.abs (integrable_const (max M 0))
        fun ω ↦ (hM ω).trans (le_max_left M 0)
    _ = max M 0 := by simp [probReal_univ]

/-- On bounded measurable observables, `credalPengUpperExpectation 𝓟 X` agrees with
`(upperExpectation 𝓟 X : EReal)`. -/
theorem credalPengUpperExpectation_eq_upperExpectation_of_bounded {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : X ∈ boundedMeasurablePengDomain Ω) :
    credalPengUpperExpectation 𝓟 X = (upperExpectation 𝓟 X : EReal) := by
  have hS := isPengSublinearExpectation_boundedMeasurablePengDomain hne hprob
  rcases hX.2 with ⟨M, hM⟩
  have hcoe := (hS.eq_coe_toReal_of_abs_le_const hX hM).1
  have hQeq : ∀ Q ∈ 𝓟,
      extendedIntegral Q (fun ω ↦ (X ω : EReal)) = ((∫ ω, X ω ∂Q : ℝ) : EReal) :=
    fun Q hQ ↦ extendedIntegral_coe_of_integrable
      (integrable_of_mem_credalMomentPengDomain
        (boundedMeasurablePengDomain_subset_credalMomentPengDomain hprob hX) hQ)
  have hbdd := bddAbove_image_integral_of_bounded hprob hX
  rw [← hcoe, EReal.coe_eq_coe_iff]; apply le_antisymm
  · rw [← EReal.coe_le_coe_iff, hcoe, credalPengUpperExpectation_apply,
      credalExtendedUpperExpectation_apply]
    refine iSup₂_le fun Q hQ ↦ ?_
    rw [hQeq Q hQ, EReal.coe_le_coe_iff, upperExpectation_apply]
    exact le_csSup hbdd ⟨Q, hQ, rfl⟩
  · rw [upperExpectation_apply]; refine csSup_le (hne.image _) ?_; rintro _ ⟨Q, hQ, rfl⟩
    rw [← EReal.coe_le_coe_iff, ← hQeq Q hQ, hcoe, credalPengUpperExpectation_apply,
      credalExtendedUpperExpectation_apply]
    exact le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' _) Q hQ

/-- On bounded measurable observables, `pengLowerExpectation (credalPengUpperExpectation 𝓟) X`
agrees with `(lowerExpectationMeasure 𝓟 X : EReal)`. -/
theorem pengLowerExpectation_credal_eq_lowerExpectationMeasure_of_bounded {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : X ∈ boundedMeasurablePengDomain Ω) :
    pengLowerExpectation (credalPengUpperExpectation 𝓟) X =
      (lowerExpectationMeasure 𝓟 X : EReal) := by
  have hneg := (isPengObservableSpace_boundedMeasurablePengDomain Ω).neg_mem hX
  have hbdd := bddAbove_image_integral_of_bounded hprob hneg
  rw [pengLowerExpectation_apply,
    credalPengUpperExpectation_eq_upperExpectation_of_bounded hne hprob hneg,
    ← EReal.coe_neg, lowerExpectationMeasure_eq_neg_upperExpectation_neg hne hbdd]

private lemma credalPengUpperExpectation_indicator_one {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : Set Ω} (hA : MeasurableSet A) :
    credalPengUpperExpectation 𝓟 (A.indicator (1 : Ω → ℝ)) = (upperProb 𝓟 A : EReal) := by
  have hfun : (fun ω ↦ ((A.indicator (1 : Ω → ℝ) ω : ℝ) : EReal)) =
      A.indicator (1 : Ω → EReal) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [credalPengUpperExpectation_apply, hfun]
  exact credalExtendedUpperExpectation_indicator_one hne hprob hA

/-- On measurable sets `A`, `pengUpperCapacity` over `boundedMeasurablePengDomain Ω` equals
`upperProb 𝓟 A`. -/
theorem pengUpperCapacity_boundedMeasurable_eq_upperProb {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : Set Ω}
    (hA : MeasurableSet A) :
    pengUpperCapacity (boundedMeasurablePengDomain Ω) (credalPengUpperExpectation 𝓟) A =
      upperProb 𝓟 A := by
  have hind : A.indicator (1 : Ω → ℝ) ∈ boundedMeasurablePengDomain Ω :=
    ⟨measurable_const.indicator hA, 1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩
  exact EReal.coe_eq_coe_iff.mp <|
    ((isPengSublinearExpectation_boundedMeasurablePengDomain hne hprob)
      |>.coe_pengUpperCapacity_eq_of_indicator_mem hind).trans
      (credalPengUpperExpectation_indicator_one hne hprob hA)

/-- On measurable sets `A`, `pengLowerCapacity` over `boundedMeasurablePengDomain Ω` equals
`lowerProb 𝓟 A`. -/
theorem pengLowerCapacity_boundedMeasurable_eq_lowerProb {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : Set Ω}
    (hA : MeasurableSet A) :
    pengLowerCapacity (boundedMeasurablePengDomain Ω) (credalPengUpperExpectation 𝓟) A =
      lowerProb 𝓟 A := by
  rw [pengLowerCapacity_apply, pengUpperCapacity_boundedMeasurable_eq_upperProb hne hprob hA.compl,
    lowerProb_eq_one_sub_upperProb_compl hne hprob hA]

/-- On measurable sets `A`, `pengUpperCapacity` over `credalMomentPengDomain 𝓟` equals
`upperProb 𝓟 A`. -/
theorem pengUpperCapacity_credalMoment_eq_upperProb {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : Set Ω}
    (hA : MeasurableSet A) :
    pengUpperCapacity (credalMomentPengDomain 𝓟) (credalPengUpperExpectation 𝓟) A =
      upperProb 𝓟 A := by
  have hind : A.indicator (1 : Ω → ℝ) ∈ credalMomentPengDomain 𝓟 :=
    boundedMeasurablePengDomain_subset_credalMomentPengDomain hprob
      ⟨measurable_const.indicator hA, 1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩
  exact EReal.coe_eq_coe_iff.mp <|
    ((isPengSublinearExpectation_credalMomentPengDomain hne hprob)
      |>.coe_pengUpperCapacity_eq_of_indicator_mem hind).trans
      (credalPengUpperExpectation_indicator_one hne hprob hA)

/-- On measurable sets `A`, `pengLowerCapacity` over `credalMomentPengDomain 𝓟` equals
`lowerProb 𝓟 A`. -/
theorem pengLowerCapacity_credalMoment_eq_lowerProb {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : Set Ω}
    (hA : MeasurableSet A) :
    pengLowerCapacity (credalMomentPengDomain 𝓟) (credalPengUpperExpectation 𝓟) A =
      lowerProb 𝓟 A := by
  rw [pengLowerCapacity_apply, pengUpperCapacity_credalMoment_eq_upperProb hne hprob hA.compl,
    lowerProb_eq_one_sub_upperProb_compl hne hprob hA]

end CredalPengRealization

/-! ### 3. Non-degenerate witnesses on `Bool` and `ℕ` -/

section NonDegenerateWitnesses

/-- `boolDiracCredal` realizes a Peng sublinear expectation space on `Bool`. -/
theorem isPengSublinearExpectation_boolDiracCredal :
    IsPengSublinearExpectation (boundedMeasurablePengDomain Bool)
      (credalPengUpperExpectation boolDiracCredal) :=
  isPengSublinearExpectation_boundedMeasurablePengDomain nonempty_boolDiracCredal
    fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP

/-- Under `boolDiracCredal`, `pengLowerCapacity` on `{true}` equals `0`. -/
theorem pengLowerCapacity_boolDiracCredal_singleton_true :
    pengLowerCapacity (boundedMeasurablePengDomain Bool)
      (credalPengUpperExpectation boolDiracCredal) {true} = 0 := by
  rw [pengLowerCapacity_boundedMeasurable_eq_lowerProb nonempty_boolDiracCredal
      (fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP) trivial]
  exact lowerProb_boolDiracCredal_singleton_true

/-- Under `boolDiracCredal`, `pengUpperCapacity` on `{true}` equals `1`. -/
theorem pengUpperCapacity_boolDiracCredal_singleton_true :
    pengUpperCapacity (boundedMeasurablePengDomain Bool)
      (credalPengUpperExpectation boolDiracCredal) {true} = 1 := by
  rw [pengUpperCapacity_boundedMeasurable_eq_upperProb nonempty_boolDiracCredal
      (fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP) trivial]
  exact upperProb_boolDiracCredal_singleton_true

/-- Strict capacity Knightian gap `0 = pengLowerCapacity < pengUpperCapacity = 1` on `{true}`
under `boolDiracCredal`. -/
theorem pengLowerCapacity_lt_pengUpperCapacity_boolDiracCredal :
    pengLowerCapacity (boundedMeasurablePengDomain Bool)
      (credalPengUpperExpectation boolDiracCredal) {true} <
    pengUpperCapacity (boundedMeasurablePengDomain Bool)
      (credalPengUpperExpectation boolDiracCredal) {true} := by
  rw [pengLowerCapacity_boolDiracCredal_singleton_true,
    pengUpperCapacity_boolDiracCredal_singleton_true]
  exact zero_lt_one

/-- `natDiracCredal` realizes a Peng sublinear expectation space on `credalMomentPengDomain`. -/
theorem isPengSublinearExpectation_natDiracCredal :
    IsPengSublinearExpectation (credalMomentPengDomain natDiracCredal)
      (credalPengUpperExpectation natDiracCredal) :=
  isPengSublinearExpectation_credalMomentPengDomain nonempty_natDiracCredal
    fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP

/-- The unbounded identity observable `n ↦ (n : ℝ)` belongs to
`credalMomentPengDomain natDiracCredal`. -/
theorem natCast_mem_credalMomentPengDomain_natDiracCredal :
    (fun n : ℕ ↦ (n : ℝ)) ∈ credalMomentPengDomain natDiracCredal := by
  refine mem_credalMomentPengDomain_iff.mpr ⟨measurable_from_top, fun k P hP ↦ ?_⟩
  obtain ⟨m, rfl⟩ := mem_natDiracCredal_iff.mp hP
  exact integrable_dirac (by simp)

/-- The unbounded observable `n ↦ (n : ℝ)` has `credalPengUpperExpectation natDiracCredal = ⊤`. -/
theorem credalPengUpperExpectation_natDiracCredal_natCast :
    credalPengUpperExpectation natDiracCredal (fun n : ℕ ↦ (n : ℝ)) = ⊤ := by
  by_contra hne_top
  have hS := isPengSublinearExpectation_natDiracCredal
  have h0 := hS.nonneg_of_nonneg natCast_mem_credalMomentPengDomain_natDiracCredal
    fun n ↦ Nat.cast_nonneg n
  have hbot : credalPengUpperExpectation natDiracCredal (fun n : ℕ ↦ (n : ℝ)) ≠ ⊥ :=
    ((EReal.bot_lt_coe 0).trans_le h0).ne'
  set S := credalPengUpperExpectation natDiracCredal (fun n : ℕ ↦ (n : ℝ))
  obtain ⟨N, hN⟩ := exists_nat_gt S.toReal
  have hle : ((N : ℝ) : EReal) ≤ S := by
    have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) (Measure.dirac N) := integrable_dirac (by simp)
    have hdir : extendedIntegral (Measure.dirac N) (fun n : ℕ ↦ ((n : ℝ) : EReal)) =
        ((N : ℝ) : EReal) := by
      rw [extendedIntegral_coe_of_integrable hint, integral_dirac]
    rw [← hdir]
    dsimp only [S]
    rw [credalPengUpperExpectation_apply, credalExtendedUpperExpectation_apply]
    exact le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q (fun n : ℕ ↦ ((n : ℝ) : EReal)))
      (Measure.dirac N) (mem_natDiracCredal_iff.mpr ⟨N, rfl⟩)
  rw [← EReal.coe_toReal hne_top hbot, EReal.coe_le_coe_iff] at hle
  linarith

/-- Under `natDiracCredal`, `pengLowerCapacity` on `{0}` equals `0`. -/
theorem pengLowerCapacity_natDiracCredal_singleton_zero :
    pengLowerCapacity (credalMomentPengDomain natDiracCredal)
      (credalPengUpperExpectation natDiracCredal) {0} = 0 := by
  rw [pengLowerCapacity_credalMoment_eq_lowerProb nonempty_natDiracCredal
    (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP) trivial]
  apply le_antisymm _ (lowerProb_nonneg natDiracCredal {0})
  simpa using lowerProb_le_of_mem (P := Measure.dirac 1)
    (mem_natDiracCredal_iff.mpr ⟨1, rfl⟩) ({0} : Set ℕ)

/-- Under `natDiracCredal`, `pengUpperCapacity` on `{0}` equals `1`. -/
theorem pengUpperCapacity_natDiracCredal_singleton_zero :
    pengUpperCapacity (credalMomentPengDomain natDiracCredal)
      (credalPengUpperExpectation natDiracCredal) {0} = 1 := by
  rw [pengUpperCapacity_credalMoment_eq_upperProb nonempty_natDiracCredal
    (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP) trivial]
  apply le_antisymm (upperProb_le_one nonempty_natDiracCredal
    (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP) {0})
  simpa using le_upperProb_of_mem (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP)
    (mem_natDiracCredal_iff.mpr ⟨0, rfl⟩) ({0} : Set ℕ)

/-- Under `natDiracCredal`, `pengLowerExpectation` of `({0} : Set ℕ).indicator 1` equals `0`. -/
theorem pengLowerExpectation_natDiracCredal_indicator_zero :
    pengLowerExpectation (credalPengUpperExpectation natDiracCredal)
      (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) = 0 := by
  have hY : (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) ∈ credalMomentPengDomain natDiracCredal :=
    boundedMeasurablePengDomain_subset_credalMomentPengDomain
      (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP)
      ⟨measurable_const.indicator trivial, 1, fun n ↦ by
        by_cases hn : n ∈ ({0} : Set ℕ) <;> simp [hn]⟩
  rw [← isPengSublinearExpectation_natDiracCredal.coe_pengLowerCapacity_eq_of_indicator_mem hY,
    pengLowerCapacity_natDiracCredal_singleton_zero, EReal.coe_zero]

/-- Under `natDiracCredal`, `credalPengUpperExpectation` of `({0} : Set ℕ).indicator 1`
equals `1`. -/
theorem credalPengUpperExpectation_natDiracCredal_indicator_zero :
    credalPengUpperExpectation natDiracCredal (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) = 1 := by
  have hY : (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) ∈ credalMomentPengDomain natDiracCredal :=
    boundedMeasurablePengDomain_subset_credalMomentPengDomain
      (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP)
      ⟨measurable_const.indicator trivial, 1, fun n ↦ by
        by_cases hn : n ∈ ({0} : Set ℕ) <;> simp [hn]⟩
  rw [← isPengSublinearExpectation_natDiracCredal.coe_pengUpperCapacity_eq_of_indicator_mem hY,
    pengUpperCapacity_natDiracCredal_singleton_zero, EReal.coe_one]

/-- **Non-degenerate witness on `ℕ`**: there exists a Peng sublinear expectation space `(𝓗, Eh)`
on `ℕ` admitting an unbounded observable `X ∈ 𝓗` with `Eh X = ⊤`, an indicator observable `Y ∈ 𝓗`
with `pengLowerExpectation Eh Y = 0` and `Eh Y = 1`, and an event `A` with
`pengLowerCapacity 𝓗 Eh A = 0` and `pengUpperCapacity 𝓗 Eh A = 1`. -/
theorem exists_isPengSublinearExpectation_unbounded_strict_gap_nat :
    ∃ (𝓗 : Set (ℕ → ℝ)) (Eh : (ℕ → ℝ) → EReal) (X Y : ℕ → ℝ) (A : Set ℕ),
      IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧ Eh X = ⊤ ∧
        Y ∈ 𝓗 ∧ pengLowerExpectation Eh Y = 0 ∧ Eh Y = 1 ∧
        pengLowerCapacity 𝓗 Eh A = 0 ∧ pengUpperCapacity 𝓗 Eh A = 1 := by
  refine ⟨credalMomentPengDomain natDiracCredal, credalPengUpperExpectation natDiracCredal,
    fun n : ℕ ↦ (n : ℝ), ({0} : Set ℕ).indicator (1 : ℕ → ℝ), {0},
    isPengSublinearExpectation_natDiracCredal, natCast_mem_credalMomentPengDomain_natDiracCredal,
    credalPengUpperExpectation_natDiracCredal_natCast, ?_,
    pengLowerExpectation_natDiracCredal_indicator_zero,
    credalPengUpperExpectation_natDiracCredal_indicator_zero,
    pengLowerCapacity_natDiracCredal_singleton_zero,
    pengUpperCapacity_natDiracCredal_singleton_zero⟩
  exact boundedMeasurablePengDomain_subset_credalMomentPengDomain
    (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP)
    ⟨measurable_const.indicator trivial, 1, fun n ↦ by
      by_cases hn : n ∈ ({0} : Set ℕ) <;> simp [hn]⟩

end NonDegenerateWitnesses

end ProbabilityTheory
