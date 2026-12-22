module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet Simplex, Typicality, and Type-Counting Infrastructure

Method-of-types, typicality, and compact-simplex continuity/intersection estimates on finite
alphabets used in the Stein-regime and Shimokawa–Han–Amari achievability proofs:

- `PaperLib.InformationTheory.pmfToProb`, `PaperLib.InformationTheory.probOfVec`,
  `PaperLib.InformationTheory.simplexSet`, `PaperLib.InformationTheory.probToVec`: conversions
  between finite `PMF`s, `ProbabilityMeasure`s, and coordinate vectors in `α → ℝ`.
- `PaperLib.InformationTheory.vecTypicalSet`, `PaperLib.InformationTheory.vecEntropy`,
  `PaperLib.InformationTheory.continuousOn_discreteKLDiv`: continuous real-valued entropy and
  Kullback–Leibler functionals on the simplex and nested typical neighborhoods.
- `PaperLib.InformationTheory.exists_empty_of_iInter_empty`,
  `PaperLib.InformationTheory.exists_forall_lt_of_iInter`: compactness extraction of uniform
  divergence separation on decreasing closed simplex subsets.
- `PaperLib.InformationTheory.pi_not_vecTypicalSet_tendsto_zero`: exponential decay of
  non-typicality probability under i.i.d. sampling.
- `PaperLib.InformationTheory.card_filter_empiricalMeasure_prod_le`,
  `PaperLib.InformationTheory.card_filter_jointEntropy_le`,
  `PaperLib.InformationTheory.card_filter_vecTypicalSet_le`: combinatorial bounds on conditional
  and entropy-constrained type classes.

## References

* Shun Watanabe, *On Sub-optimality of Random Binning for Distributed Hypothesis Testing*,
  arXiv:2201.13005 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace PaperLib.InformationTheory

section TypicalityAndSimplex

/-- Embed a `PMF α` into `ProbabilityMeasure α`. -/
@[expose] def pmfToProb {α : Type*} [MeasurableSpace α] (P : PMF α) : ProbabilityMeasure α :=
  ⟨P.toMeasure, inferInstance⟩

theorem pmfToProb_def {α : Type*} [MeasurableSpace α] (P : PMF α) :
    (pmfToProb P : Measure α) = P.toMeasure := rfl

/-- Construct a `PMF α` on a finite type from a nonnegative vector summing to `1`. -/
@[expose] def probOfVec {α : Type*} [Fintype α] (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hw0 a, hw1, ENNReal.ofReal_one])

theorem probOfVec_def {α : Type*} [Fintype α] (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) :
    probOfVec w hw0 hw1 = PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a))
      (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hw0 a, hw1, ENNReal.ofReal_one]) := rfl

@[simp]
theorem probOfVec_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) (a : α) :
    (probOfVec w hw0 hw1 a).toReal = w a := by
  rw [probOfVec, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 a)]

/-- The standard probability simplex `{w : α → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}`. -/
@[expose] def simplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {w : α → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a : α, w a = 1}

theorem simplexSet_def (α : Type*) [Fintype α] :
    simplexSet α = {w : α → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a : α, w a = 1} := rfl

/-- Closedness of the standard probability simplex `simplexSet α` in `α → ℝ`. -/
theorem isClosed_simplexSet (α : Type*) [Fintype α] : IsClosed (simplexSet α) := by
  rw [simplexSet_def, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_eq (by fun_prop : Continuous fun w : α → ℝ ↦ ∑ a : α, w a) continuous_const)

/-- Compactness of the standard probability simplex `simplexSet α` in `α → ℝ`. -/
theorem isCompact_simplexSet (α : Type*) [Fintype α] : IsCompact (simplexSet α) :=
  isCompact_Icc.of_isClosed_subset (isClosed_simplexSet α) fun _ ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun a ↦ (Finset.single_le_sum (fun b _ ↦ hw0 b) (Finset.mem_univ a)).trans_eq hw1⟩

/-- Real-valued probability vector `(τ : Measure α).real {a}` of `τ : ProbabilityMeasure α`. -/
@[expose] def probToVec {α : Type*} [MeasurableSpace α] (τ : ProbabilityMeasure α) (a : α) : ℝ :=
  (τ : Measure α).real {a}

theorem probToVec_def {α : Type*} [MeasurableSpace α] (τ : ProbabilityMeasure α) :
    probToVec τ = fun a ↦ (τ : Measure α).real {a} := rfl

theorem probToVec_apply {α : Type*} [MeasurableSpace α] (τ : ProbabilityMeasure α) (a : α) :
    probToVec τ a = (τ : Measure α).real {a} := rfl

/-- Nonnegativity of each coordinate of `probToVec τ`. -/
theorem probToVec_nonneg {α : Type*} [MeasurableSpace α] (τ : ProbabilityMeasure α) (a : α) :
    0 ≤ probToVec τ a :=
  measureReal_nonneg

/-- Coordinates of `probToVec τ` sum to `1` on a finite measurable singleton space. -/
theorem probToVec_sum_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (τ : ProbabilityMeasure α) :
    ∑ a : α, probToVec τ a = 1 := by
  have h1 : ∑ a : α, (τ : Measure α) {a} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

/-- `probToVec τ` belongs to `simplexSet α`. -/
theorem probToVec_mem_simplexSet {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (τ : ProbabilityMeasure α) :
    probToVec τ ∈ simplexSet α :=
  ⟨probToVec_nonneg τ, probToVec_sum_eq_one τ⟩

/-- Reconstructing a `PMF` from `probToVec τ` recovers `(τ : Measure α)`. -/
theorem toMeasure_probOfVec_probToVec {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (τ : ProbabilityMeasure α) :
    (probOfVec (probToVec τ) (probToVec_nonneg τ) (probToVec_sum_eq_one τ)).toMeasure =
      (τ : Measure α) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), probOfVec, PMF.ofFintype_apply,
    probToVec_apply, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

@[simp]
theorem probToVec_pmfToProb {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF α) (a : α) :
    probToVec (pmfToProb P) a = (P a).toReal := by
  rw [probToVec_apply, Measure.real, pmfToProb_def,
    PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)]

/-- Support-preserving $\delta$-neighborhood around a reference probability vector `p`. -/
@[expose] def vecTypicalSet {α : Type*} (p : α → ℝ) (δ : ℝ) : Set (α → ℝ) :=
  {w : α → ℝ | (∀ a, |w a - p a| ≤ δ) ∧ (∀ a, p a = 0 → w a = 0)}

theorem vecTypicalSet_def {α : Type*} (p : α → ℝ) (δ : ℝ) :
    vecTypicalSet p δ = {w : α → ℝ | (∀ a, |w a - p a| ≤ δ) ∧ (∀ a, p a = 0 → w a = 0)} := rfl

/-- Closedness of `vecTypicalSet p δ` in `α → ℝ`. -/
theorem isClosed_vecTypicalSet {α : Type*} (p : α → ℝ) (δ : ℝ) :
    IsClosed (vecTypicalSet p δ) := by
  rw [vecTypicalSet_def, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  refine (isClosed_iInter fun a ↦
    isClosed_le ((continuous_apply a).sub
      (continuous_const : Continuous fun _ : α → ℝ ↦ p a)).abs
      (continuous_const : Continuous fun _ : α → ℝ ↦ δ)).inter
    (isClosed_iInter fun a ↦ ?_)
  by_cases hpa : p a = 0
  · simp only [hpa, true_implies]; exact isClosed_eq (continuous_apply a) continuous_const
  · simp only [hpa, false_implies, Set.ofPred_true, isClosed_univ]

/-- Monotonicity of `vecTypicalSet p δ` in the tolerance `δ`. -/
theorem vecTypicalSet_mono {α : Type*} (p : α → ℝ) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    vecTypicalSet p δ₁ ⊆ vecTypicalSet p δ₂ := fun _ ⟨h1, h2⟩ ↦
  ⟨fun a ↦ (h1 a).trans h, h2⟩

/-- Real-valued Shannon entropy on `α → ℝ`. -/
@[expose] def vecEntropy {α : Type*} [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (w a)

theorem vecEntropy_def {α : Type*} [Fintype α] (w : α → ℝ) :
    vecEntropy w = ∑ a : α, Real.negMulLog (w a) := rfl

/-- Continuity of `vecEntropy` on `α → ℝ`. -/
theorem continuous_vecEntropy {α : Type*} [Fintype α] :
    Continuous (vecEntropy : (α → ℝ) → ℝ) := by
  unfold vecEntropy; fun_prop

/-- Explicit uniform modulus of continuity for `vecEntropy` around `p : α → ℝ`. -/
theorem exists_delta_vecEntropy {α : Type*} [Fintype α] (p : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : α → ℝ, (∀ a, |w a - p a| ≤ δ) → |vecEntropy w - vecEntropy p| ≤ ε := by
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.mp continuous_vecEntropy p ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀, fun w hw ↦ ?_⟩
  have hdist : dist w p < δ₀ := (dist_pi_lt_iff hδ₀).2 fun a ↦ by
    rw [Real.dist_eq]
    exact (hw a).trans_lt (half_lt_self hδ₀)
  exact (Real.dist_eq _ _ ▸ hcont w hdist).le

/-- Agreement between `finiteShannonEntropy τ` and `vecEntropy (probToVec τ)`. -/
theorem finiteShannonEntropy_eq_vecEntropy {α : Type*} [Fintype α] [MeasurableSpace α]
    (τ : ProbabilityMeasure α) :
    finiteShannonEntropy τ = vecEntropy (probToVec τ) := rfl

/-- Agreement between `pmfShannonEntropyReal P` and `vecEntropy (probToVec (pmfToProb P))`. -/
theorem pmfShannonEntropyReal_eq_vecEntropy {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : PMF α) :
    pmfShannonEntropyReal P = vecEntropy (probToVec (pmfToProb P)) := by
  rw [pmfShannonEntropyReal_def, vecEntropy]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [probToVec_pmfToProb]

/-- Continuity of `w ↦ discreteKLDiv w q` on `{w : α → ℝ | ∀ a, q a = 0 → w a = 0}`. -/
theorem continuousOn_discreteKLDiv {α : Type*} [Fintype α] (q : α → ℝ) :
    ContinuousOn (fun w : α → ℝ ↦ discreteKLDiv w q)
      {w : α → ℝ | ∀ a, q a = 0 → w a = 0} := by
  let g : (α → ℝ) → ℝ := fun w ↦
    ∑ a : α, if q a = 0 then 0 else -Real.negMulLog (w a) - w a * Real.log (q a)
  have hg_cont : Continuous g := by
    suffices ∀ s : Finset α, Continuous fun w : α → ℝ ↦
        ∑ a ∈ s, if q a = 0 then 0 else -Real.negMulLog (w a) - w a * Real.log (q a)
      from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      by_cases hqa : q a = 0
      · simpa [hqa] using ih
      · simp only [hqa, ↓reduceIte]
        exact ((Real.continuous_negMulLog.comp (continuous_apply a)).neg.sub
          ((continuous_apply a).mul continuous_const)).add ih
  refine hg_cont.continuousOn.congr fun w hw ↦ ?_
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hqa : q a = 0
  · simp [hqa, hw a hqa]
  · rw [ite_eq_right hqa]
    rcases eq_or_ne (w a) 0 with hwa | hwa
    · simp [hwa]
    · rw [Real.log_div hwa hqa, Real.negMulLog]; ring

/-- Measure-theoretic `klDiv` of `probOfVec p` with respect to `probOfVec q` equals
`ENNReal.ofReal (discreteKLDiv p q)` whenever `q a = 0 → p a = 0`. -/
theorem klDiv_probOfVec_eq_discreteKLDiv {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    klDiv (probOfVec p hp0 hp1).toMeasure (probOfVec q hq0 hq1).toMeasure =
      ENNReal.ofReal (discreteKLDiv p q) := by
  have hPQ : ∀ a : α, probOfVec p hp0 hp1 a ≠ 0 → probOfVec q hq0 hq1 a ≠ 0 := by
    intro a hpa hqa
    have hq_le : q a ≤ 0 := by simpa [probOfVec] using hqa
    have hq_eq : q a = 0 := le_antisymm hq_le (hq0 a)
    exact hpa (by simp [probOfVec, hsupp a hq_eq])
  rw [klDiv_pmf_eq_ofReal_sum hPQ, discreteKLDiv_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [probOfVec_toReal, probOfVec_toReal]

/-- Sanov rate `sanovRate μ τ` equals `ENNReal.ofReal (discreteKLDiv (probToVec τ) (probToVec μ))`
whenever `probToVec μ a = 0 → probToVec τ a = 0`. -/
theorem sanovRate_eq_ofReal_discreteKLDiv {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ τ : ProbabilityMeasure α)
    (hsupp : ∀ a : α, probToVec μ a = 0 → probToVec τ a = 0) :
    sanovRate μ τ = ENNReal.ofReal (discreteKLDiv (probToVec τ) (probToVec μ)) := by
  rw [sanovRate_def, ← toMeasure_probOfVec_probToVec τ, ← toMeasure_probOfVec_probToVec μ]
  exact klDiv_probOfVec_eq_discreteKLDiv (probToVec τ) (probToVec μ)
    (probToVec_nonneg τ) (probToVec_sum_eq_one τ)
    (probToVec_nonneg μ) (probToVec_sum_eq_one μ) hsupp

/-- Finite empty intersection property for decreasing sequences of closed subsets of
`simplexSet α`. -/
theorem exists_empty_of_iInter_empty {α : Type*} [Fintype α]
    (F : ℕ → Set (α → ℝ)) (hF_closed : ∀ k, IsClosed (F k))
    (hF_sub : ∀ k, F k ⊆ simplexSet α) (hF_anti : Antitone F)
    (hempty : ⋂ k, F k = ∅) :
    ∃ k : ℕ, F k = ∅ := by
  by_contra hall
  push Not at hall
  have hcomp : ∀ k, IsCompact (F k) := fun k ↦
    (isCompact_simplexSet α).of_isClosed_subset (hF_closed k) (hF_sub k)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun i ↦ hF_anti (Nat.le_succ i)) hall (hcomp 0) hF_closed
  rw [hempty] at hw
  exact hw

/-- Compactness extraction of uniform `discreteKLDiv · q` separation on nested closed simplex
subsets supported inside `{a | q a ≠ 0}`. -/
theorem exists_forall_lt_of_iInter {α : Type*} [Fintype α]
    (q : α → ℝ) (F : ℕ → Set (α → ℝ)) (hF_closed : ∀ k, IsClosed (F k))
    (hF_sub : ∀ k, F k ⊆ simplexSet α)
    (hF_supp : ∀ k, F k ⊆ {w : α → ℝ | ∀ a, q a = 0 → w a = 0})
    (hF_anti : Antitone F)
    {L : ℝ} (hL : ∀ w ∈ ⋂ k, F k, L < discreteKLDiv w q) :
    ∃ k : ℕ, ∀ w ∈ F k, L < discreteKLDiv w q := by
  let S : Set (α → ℝ) := {w : α → ℝ | ∀ a, q a = 0 → w a = 0}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ a : α, {w : α → ℝ | q a = 0 → w a = 0} by ext; simp [S]]
    refine isClosed_iInter fun a ↦ ?_
    by_cases hqa : q a = 0
    · simp only [hqa, true_implies]; exact isClosed_eq (continuous_apply a) continuous_const
    · simp only [hqa, false_implies, Set.ofPred_true, isClosed_univ]
  have hsub_closed : IsClosed (S ∩ {w : α → ℝ | discreteKLDiv w q ≤ L}) :=
    (continuousOn_discreteKLDiv q).preimage_isClosed_of_isClosed hS_closed isClosed_Iic
  let C : ℕ → Set (α → ℝ) := fun k ↦ F k ∩ {w : α → ℝ | discreteKLDiv w q ≤ L}
  have hC_eq : ∀ k, C k = F k ∩ (S ∩ {w : α → ℝ | discreteKLDiv w q ≤ L}) := fun k ↦ by
    ext w
    simp only [C, Set.mem_inter_iff]
    exact ⟨fun ⟨hwF, hwL⟩ ↦ ⟨hwF, hF_supp k hwF, hwL⟩, fun ⟨hwF, _, hwL⟩ ↦ ⟨hwF, hwL⟩⟩
  have hC_closed : ∀ k, IsClosed (C k) := fun k ↦ by
    rw [hC_eq k]
    exact (hF_closed k).inter hsub_closed
  have hC_sub : ∀ k, C k ⊆ simplexSet α := fun k ↦ Set.inter_subset_left.trans (hF_sub k)
  have hC_anti : Antitone C := fun i j hij ↦ Set.inter_subset_inter_left _ (hF_anti hij)
  have hC_empty : ⋂ k, C k = ∅ := by
    ext w
    simp only [C, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro hw
    exact (hL w (Set.mem_iInter.mpr fun k ↦ (hw k).1)).not_ge (hw 0).2
  obtain ⟨k, hk⟩ := exists_empty_of_iInter_empty C hC_closed hC_sub hC_anti hC_empty
  refine ⟨k, fun w hw ↦ ?_⟩
  by_contra hle
  have hwC : w ∈ C k := ⟨hw, not_lt.mp hle⟩
  rw [hk] at hwC
  exact hwC

/-- Sanov preimage upper bound on `empiricalMeasureOfFintype ⁻¹' Γ` in terms of `sanovRate`. -/
theorem pi_preimage_empiricalMeasure_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ProbabilityMeasure α) (n : ℕ) (Γ : Set (ProbabilityMeasure α)) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (empiricalMeasureOfFintype ⁻¹' Γ) ≤
      ((n + 2 : ℝ≥0∞) ^ Fintype.card α) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) := by
  classical
  let mμ := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)
  let R := empiricalTypes α n
  have hR_fin : R.Finite := finite_empiricalTypes n
  have hsub_fin : (Γ ∩ R).Finite := hR_fin.subset inter_subset_right
  have hpre_eq : empiricalMeasureOfFintype ⁻¹' Γ =
      ⋃ τ ∈ hsub_fin.toFinset, typeClass n τ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, hsub_fin.mem_toFinset, Set.mem_inter_iff,
      mem_typeClass_iff]
    exact ⟨fun hx ↦ ⟨empiricalMeasureOfFintype x, ⟨hx, ⟨x, rfl⟩⟩, rfl⟩,
      fun ⟨_, ⟨hτ, _⟩, hx⟩ ↦ hx ▸ hτ⟩
  have hmap_le : mμ (empiricalMeasureOfFintype ⁻¹' Γ) ≤
      ∑ τ ∈ hsub_fin.toFinset, mμ (typeClass n τ) := by
    rw [hpre_eq, measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_typeClass hne)
      (fun _ _ ↦ .of_discrete)]
  have hcard_le : (hsub_fin.toFinset.card : ℝ≥0∞) ≤ (n + 2 : ℝ≥0∞) ^ Fintype.card α := by
    have h1 : hsub_fin.toFinset.card ≤ hR_fin.toFinset.card :=
      Finset.card_le_card fun τ hτ ↦ hR_fin.mem_toFinset.mpr (hsub_fin.mem_toFinset.mp hτ).2
    have h2 := (ncard_empiricalTypes_bounds (α := α) n).2
    rw [Set.ncard_eq_toFinset_card _ hR_fin] at h2; exact_mod_cast h1.trans h2
  let E := EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal))
  have hsum_le : ∑ τ ∈ hsub_fin.toFinset, mμ (typeClass n τ) ≤ ∑ _τ ∈ hsub_fin.toFinset, E :=
    Finset.sum_le_sum fun τ hτ ↦ (pi_typeClass_le_exp_neg_mul_sanovRate μ τ n).trans <|
      EReal.exp_monotone <| by
        have hinf : sInf (sanovRate μ '' Γ) ≤ sanovRate μ τ :=
          sInf_le ⟨τ, (hsub_fin.mem_toFinset.mp hτ).1, rfl⟩
        rw [mul_comm (-((n + 1 : ℝ) : EReal)) ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal),
          mul_comm (-((n + 1 : ℝ) : EReal)) ((sanovRate μ τ : ℝ≥0∞) : EReal)]
        exact EReal.mul_le_mul_of_nonpos_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf)
          (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
  exact (hmap_le.trans hsum_le).trans <| by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

/-- Polynomial-exponential decay `((n + 2) ^ d) * exp(-(n + 1) * c) → 0` for `c > 0`. -/
theorem tendsto_pow_add_two_mul_exp_neg_atTop (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) ^ d) * Real.exp (-((n + 1 : ℝ)) * c))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ d * Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have hlin : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * c) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hc
  have hcomp := h0.comp hlin
  have hconst_pos : 0 < c ^ d * Real.exp (-c) := mul_pos (pow_pos hc d) (Real.exp_pos (-c))
  have hdiv := hcomp.div_const (c ^ d * Real.exp (-c))
  rw [zero_div] at hdiv
  refine hdiv.congr fun n ↦ ?_
  have hexp : Real.exp (-(((n : ℝ) + 2) * c)) =
      Real.exp (-c) * Real.exp (-((n + 1 : ℝ)) * c) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Function.comp_apply, mul_pow, hexp]
  have h1 : c ^ d ≠ 0 := (pow_pos hc d).ne'
  have h2 : Real.exp (-c) ≠ 0 := (Real.exp_pos (-c)).ne'
  field_simp

/-- Eventual dominance `((n + 2) ^ d) * exp(-(n + 1) * L) ≤ exp(-(n + 1) * E)` for `E < L`. -/
theorem eventually_pow_add_two_mul_exp_le {d : ℕ} {E L : ℝ} (hEL : E < L) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 2 : ℝ) ^ d) * Real.exp (-((n + 1 : ℝ)) * L) ≤ Real.exp (-((n + 1 : ℝ)) * E) := by
  have hc : 0 < L - E := sub_pos.mpr hEL
  filter_upwards [(tendsto_pow_add_two_mul_exp_neg_atTop d hc).eventually
    (ge_mem_nhds zero_lt_one)] with n hn
  have hexp : Real.exp (-((n + 1 : ℝ)) * L) =
      Real.exp (-((n + 1 : ℝ)) * (L - E)) * Real.exp (-((n + 1 : ℝ)) * E) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq (one_mul _)

/-- Vanishing probability of non-typical empirical vectors under i.i.d. sampling from `P`. -/
theorem pi_not_vecTypicalSet_tendsto_zero {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF α) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
        {x : Fin (n + 1) → α |
          probToVec (empiricalMeasureOfFintype x) ∉
            vecTypicalSet (probToVec (pmfToProb P)) δ}).toReal)
      Filter.atTop (nhds 0) := by
  classical
  cases nonempty_fintype α
  let μ := pmfToProb P
  let p := probToVec μ
  let Γ : Set (ProbabilityMeasure α) :=
    {τ : ProbabilityMeasure α | ∃ a : α, δ ≤ |probToVec τ a - p a|}
  have hmeas_le : ∀ n : ℕ,
      (Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
        {x : Fin (n + 1) → α |
          probToVec (empiricalMeasureOfFintype x) ∉ vecTypicalSet p δ} ≤
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α))
        (empiricalMeasureOfFintype ⁻¹' Γ) := by
    intro n
    let B : Set (Fin (n + 1) → α) :=
      {x : Fin (n + 1) → α | ¬ ((empiricalMeasureOfFintype x : Measure α) ≪ (μ : Measure α))}
    have hB0 : (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)) B = 0 := by
      have hB_fin : B.Finite := Set.toFinite B
      rw [← hB_fin.coe_toFinset, ← sum_measure_singleton]
      exact Finset.sum_eq_zero fun x hx ↦
        (pi_singleton_eq_zero_and_sanovRate_eq_top μ (hB_fin.mem_toFinset.mp hx)).1
    have hsub_set :
        {x : Fin (n + 1) → α | probToVec (empiricalMeasureOfFintype x) ∉ vecTypicalSet p δ} ⊆
          B ∪ (empiricalMeasureOfFintype ⁻¹' Γ) := by
      intro x hx
      rw [Set.mem_ofPred_eq, vecTypicalSet, Set.mem_ofPred_eq, not_and_or] at hx
      rcases hx with hnot_le | hnot_supp
      · right
        rw [Set.mem_preimage, Set.mem_ofPred_eq]
        push Not at hnot_le
        obtain ⟨a, ha⟩ := hnot_le
        exact ⟨a, ha.le⟩
      · left
        rw [Set.mem_ofPred_eq]
        push Not at hnot_supp
        obtain ⟨a, hpa, hxa⟩ := hnot_supp
        intro hac
        apply hxa
        have hμ0 : (μ : Measure α) {a} = 0 := by
          have hpa' : (P a).toReal = 0 := by rw [← probToVec_pmfToProb P a]; exact hpa
          rcases (ENNReal.toReal_eq_zero_iff (P a)).mp hpa' with h0 | htop
          · simp [μ, pmfToProb_def, PMF.toMeasure_apply_singleton P a (measurableSet_singleton a),
              h0]
          · exact absurd htop (P.apply_ne_top a)
        have hx0 := hac hμ0
        rw [probToVec_apply, Measure.real, hx0, ENNReal.toReal_zero]
    have hμ_eq : (Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure) =
        Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α) := rfl
    rw [hμ_eq]
    refine (measure_mono hsub_set).trans ((measure_union_le B _).trans_eq ?_)
    rw [hB0, zero_add]
  let K : Set (α → ℝ) :=
    simplexSet α ∩ (⋃ a : α, {w : α → ℝ | δ ≤ |w a - p a|}) ∩
      {w : α → ℝ | ∀ a, p a = 0 → w a = 0}
  have hK_closed : IsClosed K := by
    refine ((isClosed_simplexSet α).inter
      (isClosed_iUnion_of_finite fun a ↦
        isClosed_le continuous_const ((continuous_apply a).sub continuous_const).abs)).inter
      (?_)
    rw [show {w : α → ℝ | ∀ a, p a = 0 → w a = 0} =
        ⋂ a : α, {w : α → ℝ | p a = 0 → w a = 0} by ext; simp]
    refine isClosed_iInter fun a ↦ ?_
    by_cases hpa : p a = 0
    · simp only [hpa, true_implies]; exact isClosed_eq (continuous_apply a) continuous_const
    · simp only [hpa, false_implies, Set.ofPred_true, isClosed_univ]
  have hK_comp : IsCompact K :=
    (isCompact_simplexSet α).of_isClosed_subset hK_closed
      (Set.inter_subset_left.trans Set.inter_subset_left)
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · have h_zero : ∀ n : ℕ,
        ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
          {x : Fin (n + 1) → α |
            probToVec (empiricalMeasureOfFintype x) ∉ vecTypicalSet p δ}).toReal = 0 := by
      intro n
      have htop : sInf (sanovRate μ '' Γ) = ∞ := by
        rw [sInf_eq_top]
        rintro r ⟨τ, hτ, rfl⟩
        by_contra hne
        have hac : (τ : Measure α) ≪ (μ : Measure α) := by
          by_contra hnac
          exact hne (sanovRate_of_not_ac hnac)
        have hwK : probToVec τ ∈ K := by
          refine ⟨⟨probToVec_mem_simplexSet τ, Set.mem_iUnion.mpr hτ⟩, fun a hpa ↦ ?_⟩
          have hμ0 : (μ : Measure α) {a} = 0 := by
            have hpa' : (P a).toReal = 0 := by rw [← probToVec_pmfToProb P a]; exact hpa
            rcases (ENNReal.toReal_eq_zero_iff (P a)).mp hpa' with h0 | htop'
            · simp [μ, pmfToProb_def,
                PMF.toMeasure_apply_singleton P a (measurableSet_singleton a), h0]
            · exact absurd htop' (P.apply_ne_top a)
          simp [probToVec_apply, Measure.real, hac hμ0]
        rw [hK_emp] at hwK
        exact hwK
      have hpi := (hmeas_le n).trans (pi_preimage_empiricalMeasure_le μ n Γ)
      rw [htop, EReal.coe_ennreal_top,
        EReal.mul_top_of_neg
          (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith)),
        EReal.exp_bot, mul_zero, nonpos_iff_eq_zero] at hpi
      simp [hpi]
    have hfun : (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
          {x : Fin (n + 1) → α |
            probToVec (empiricalMeasureOfFintype x) ∉
              vecTypicalSet (probToVec (pmfToProb P)) δ}).toReal) = fun _ ↦ 0 :=
      funext h_zero
    rw [hfun]
    exact tendsto_const_nhds
  · have hK_supp : K ⊆ {w : α → ℝ | ∀ a, p a = 0 → w a = 0} := Set.inter_subset_right
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      hK_comp.exists_isMinOn hK_ne ((continuousOn_discreteKLDiv p).mono hK_supp)
    obtain ⟨⟨hw₀_simp, hw₀_Γ⟩, hw₀_supp⟩ := hw₀_mem
    let P₀ : PMF α := probOfVec w₀ hw₀_simp.1 hw₀_simp.2
    have hc_pos : 0 < discreteKLDiv w₀ p := by
      have hkl_eq : klDiv P₀.toMeasure P.toMeasure = ENNReal.ofReal (discreteKLDiv w₀ p) := by
        have h1 : P.toMeasure =
            (probOfVec p (probToVec_nonneg μ) (probToVec_sum_eq_one μ)).toMeasure := by
          calc P.toMeasure = (μ : Measure α) := rfl
            _ = (probOfVec (probToVec μ) (probToVec_nonneg μ) (probToVec_sum_eq_one μ)).toMeasure :=
                (toMeasure_probOfVec_probToVec μ).symm
        rw [h1]
        exact klDiv_probOfVec_eq_discreteKLDiv w₀ p hw₀_simp.1 hw₀_simp.2
          (probToVec_nonneg μ) (probToVec_sum_eq_one μ) hw₀_supp
      have hne_P : P₀ ≠ P := by
        intro heq
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hw₀_Γ
        have hwa : w₀ a = p a := by
          have h1 := congrArg (fun q : PMF α ↦ (q a).toReal) heq
          rw [probOfVec_toReal] at h1
          rw [h1, ← probToVec_pmfToProb P a]
        rw [Set.mem_ofPred_eq, hwa, sub_self, abs_zero] at ha
        linarith
      have hkl_pos : 0 < klDiv P₀.toMeasure P.toMeasure := by
        rw [pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff, PMF.toMeasure_inj]
        exact hne_P
      rw [hkl_eq, ENNReal.ofReal_pos] at hkl_pos
      exact hkl_pos
    have hinf_ge : ENNReal.ofReal (discreteKLDiv w₀ p) ≤ sInf (sanovRate μ '' Γ) := by
      refine le_sInf ?_
      rintro r ⟨τ, hτ, rfl⟩
      by_cases hτ_supp : ∀ a, p a = 0 → probToVec τ a = 0
      · rw [sanovRate_eq_ofReal_discreteKLDiv μ τ hτ_supp]
        exact ENNReal.ofReal_le_ofReal
          (hw₀_min ⟨⟨probToVec_mem_simplexSet τ, Set.mem_iUnion.mpr hτ⟩, hτ_supp⟩)
      · push Not at hτ_supp
        obtain ⟨a, hpa, hτa⟩ := hτ_supp
        have hnac : ¬ ((τ : Measure α) ≪ (μ : Measure α)) := fun hac ↦ by
          have hμ0 : (μ : Measure α) {a} = 0 := by
            have hpa' : (P a).toReal = 0 := by rw [← probToVec_pmfToProb P a]; exact hpa
            rcases (ENNReal.toReal_eq_zero_iff (P a)).mp hpa' with h0 | htop'
            · simp [μ, pmfToProb_def,
                PMF.toMeasure_apply_singleton P a (measurableSet_singleton a), h0]
            · exact absurd htop' (P.apply_ne_top a)
          exact hτa (by simp [probToVec_apply, Measure.real, hac hμ0])
        rw [sanovRate_of_not_ac hnac]
        exact le_top
    have hub : ∀ n : ℕ,
        ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
          {x : Fin (n + 1) → α |
            probToVec (empiricalMeasureOfFintype x) ∉ vecTypicalSet p δ}).toReal ≤
        ((n + 2 : ℝ) ^ Fintype.card α) * Real.exp (-((n + 1 : ℝ)) * discreteKLDiv w₀ p) := by
      intro n
      have hpi := (hmeas_le n).trans (pi_preimage_empiricalMeasure_le μ n Γ)
      have hbound :
          ((n + 2 : ℝ≥0∞) ^ Fintype.card α) *
            EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) ≤
          ENNReal.ofReal
            (((n + 2 : ℝ) ^ Fintype.card α) *
              Real.exp (-((n + 1 : ℝ)) * discreteKLDiv w₀ p)) := by
        have hexp_le :
            EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) ≤
              ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * discreteKLDiv w₀ p)) := by
          rw [← EReal.exp_coe]
          refine EReal.exp_monotone ?_
          rw [mul_comm (-((n + 1 : ℝ) : EReal)) ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal),
            mul_comm (-((n + 1 : ℝ))) (discreteKLDiv w₀ p)]
          have h1 : ((ENNReal.ofReal (discreteKLDiv w₀ p) : ℝ≥0∞) : EReal) ≤
              ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_ge
          have h2 :
              ((discreteKLDiv w₀ p : ℝ) : EReal) =
                ((ENNReal.ofReal (discreteKLDiv w₀ p) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le]
          have h3 : (((discreteKLDiv w₀ p * -((n + 1 : ℝ)) : ℝ) : EReal)) =
              ((discreteKLDiv w₀ p : ℝ) : EReal) * (-((n + 1 : ℝ) : EReal)) := by
            rw [← EReal.coe_neg, ← EReal.coe_mul]
          rw [h3, h2]
          exact EReal.mul_le_mul_of_nonpos_right h1
            (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
        have hpow_eq : ((n + 2 : ℝ≥0∞) ^ Fintype.card α) =
            ENNReal.ofReal ((n + 2 : ℝ) ^ Fintype.card α) := by
          rw [ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        rw [hpow_eq, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_left hexp_le bot_le
      have htot := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpi.trans hbound)
      rwa [ENNReal.toReal_ofReal (by positivity)] at htot
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hub
      (tendsto_pow_add_two_mul_exp_neg_atTop (Fintype.card α) hc_pos)

private lemma probToVec_empiricalMeasureOfFintype_eq {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {n : ℕ}
    (z : Fin (n + 1) → Z) (c : Z) :
    probToVec (empiricalMeasureOfFintype z) c =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ({c} : Set Z).indicator (1 : Z → ℝ) (z i) := by
  classical
  rw [probToVec_apply, Measure.real, empiricalMeasureOfFintype_apply (measurableSet_singleton _),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ by
      by_cases h : z i = c
      · rw [Set.indicator_of_mem h]; exact ENNReal.one_ne_top
      · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : z i = c
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, Pi.one_apply,
      ENNReal.toReal_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.toReal_zero]

/-- First coordinate marginal of the joint empirical probability vector equals the marginal
empirical probability vector. -/
theorem probToVec_empiricalMeasureOfFintype_fst {X Y : Type*} [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n : ℕ}
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) (a : X) :
    ∑ b : Y, probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b) =
      probToVec (empiricalMeasureOfFintype x) a := by
  classical
  simp_rw [probToVec_empiricalMeasureOfFintype_eq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxa : x i = a
  · have h1 : ∀ b : Y,
        ({(a, b)} : Set (X × Y)).indicator (1 : X × Y → ℝ) (x i, y i) =
          ({y i} : Set Y).indicator (1 : Y → ℝ) b := fun b ↦ by
      by_cases hyb : y i = b
      · rw [Set.indicator_of_mem (Prod.ext hxa hyb), Set.indicator_of_mem hyb.symm,
          Pi.one_apply, Pi.one_apply]
      · have hne : (x i, y i) ≠ (a, b) := fun h ↦ hyb (Prod.ext_iff.mp h).2
        rw [Set.indicator_of_notMem hne, Set.indicator_of_notMem (Ne.symm hyb)]
    simp_rw [h1]
    rw [Set.indicator_of_mem hxa, Pi.one_apply, Finset.sum_eq_single (y i)]
    · rw [Set.indicator_of_mem rfl, Pi.one_apply]
    · intro b _ hb
      rw [Set.indicator_of_notMem hb]
    · intro hyi
      exact absurd (Finset.mem_univ (y i)) hyi
  · rw [Set.indicator_of_notMem hxa]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (x i, y i) ≠ (a, b) := fun h ↦ hxa (Prod.ext_iff.mp h).1
    rw [Set.indicator_of_notMem hne]

/-- Second coordinate marginal of the joint empirical probability vector equals the marginal
empirical probability vector. -/
theorem probToVec_empiricalMeasureOfFintype_snd {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n : ℕ}
    (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y) (b : Y) :
    ∑ a : X, probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b) =
      probToVec (empiricalMeasureOfFintype y) b := by
  classical
  simp_rw [probToVec_empiricalMeasureOfFintype_eq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hyb : y i = b
  · have h1 : ∀ a : X,
        ({(a, b)} : Set (X × Y)).indicator (1 : X × Y → ℝ) (x i, y i) =
          ({x i} : Set X).indicator (1 : X → ℝ) a := fun a ↦ by
      by_cases hxa : x i = a
      · rw [Set.indicator_of_mem (Prod.ext hxa hyb), Set.indicator_of_mem hxa.symm,
          Pi.one_apply, Pi.one_apply]
      · have hne : (x i, y i) ≠ (a, b) := fun h ↦ hxa (Prod.ext_iff.mp h).1
        rw [Set.indicator_of_notMem hne, Set.indicator_of_notMem (Ne.symm hxa)]
    simp_rw [h1]
    rw [Set.indicator_of_mem hyb, Pi.one_apply, Finset.sum_eq_single (x i)]
    · rw [Set.indicator_of_mem rfl, Pi.one_apply]
    · intro a _ ha
      rw [Set.indicator_of_notMem ha]
    · intro hxi
      exact absurd (Finset.mem_univ (x i)) hxi
  · rw [Set.indicator_of_notMem hyb]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : (x i, y i) ≠ (a, b) := fun h ↦ hyb (Prod.ext_iff.mp h).2
    rw [Set.indicator_of_notMem hne]

/-- Marginalizing a jointly `δ`-typical vector over `Y` yields a `(|Y| * δ)`-typical vector on
`X`. -/
theorem probToVec_fst_mem_vecTypicalSet {X Y : Type*} [Fintype Y]
    (P : PMF (X × Y)) {w : X × Y → ℝ} {δ : ℝ}
    (hw : w ∈ vecTypicalSet (fun z : X × Y ↦ (P z).toReal) δ) :
    (fun a : X ↦ ∑ b : Y, w (a, b)) ∈
      vecTypicalSet (fun a : X ↦ (P.map Prod.fst a).toReal) ((Fintype.card Y : ℝ) * δ) := by
  refine ⟨fun a ↦ ?_, fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ hw.2 (a, b) ?_⟩
  · dsimp only
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun b _ ↦ P.apply_ne_top (a, b),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun b _ ↦ hw.1 (a, b)).trans_eq (by simp [mul_comm])
  · dsimp only at ha
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun b' _ ↦ P.apply_ne_top (a, b')] at ha
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp ha
      b (Finset.mem_univ b)

/-- Marginalizing a jointly `δ`-typical vector over `X` yields a `(|X| * δ)`-typical vector on
`Y`. -/
theorem probToVec_snd_mem_vecTypicalSet {X Y : Type*} [Fintype X]
    (P : PMF (X × Y)) {w : X × Y → ℝ} {δ : ℝ}
    (hw : w ∈ vecTypicalSet (fun z : X × Y ↦ (P z).toReal) δ) :
    (fun b : Y ↦ ∑ a : X, w (a, b)) ∈
      vecTypicalSet (fun b : Y ↦ (P.map Prod.snd b).toReal) ((Fintype.card X : ℝ) * δ) := by
  refine ⟨fun b ↦ ?_, fun b hb ↦ Finset.sum_eq_zero fun a _ ↦ hw.2 (a, b) ?_⟩
  · dsimp only
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun a _ ↦ P.apply_ne_top (a, b),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun a _ ↦ hw.1 (a, b)).trans_eq (by simp [mul_comm])
  · dsimp only at hb
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun a' _ ↦ P.apply_ne_top (a', b)] at hb
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hb
      a (Finset.mem_univ a)

/-- Method-of-types upper bound on the cardinality of a single type class `typeClass n τ`. -/
theorem card_typeClass_le_exp {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (τ : ProbabilityMeasure α) :
    ((typeClass n τ).ncard : ℝ) ≤ Real.exp ((n + 1 : ℝ) * finiteShannonEntropy τ) := by
  classical
  have hfin : (typeClass n τ).Finite := Set.toFinite _
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin, hemp, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hterm : ∀ x ∈ hfin.toFinset,
        (∏ i : Fin (n + 1), probToVec τ (x i)) =
          Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τ) := by
      intro x hx
      have hx_eq : empiricalMeasureOfFintype x = τ := hfin.mem_toFinset.mp hx
      have hac : (empiricalMeasureOfFintype x : Measure α) ≪ (τ : Measure α) := by
        rw [hx_eq]
      have hpi := (pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate τ hac).2
      rw [hx_eq, sanovRate_self, EReal.coe_ennreal_zero, add_zero] at hpi
      have hreal :
          ((Measure.pi fun _ : Fin (n + 1) ↦ (τ : Measure α)) {x}).toReal =
            Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τ) := by
        have heq : (-((n + 1 : ℝ) : EReal) * (finiteShannonEntropy τ : EReal)) =
            (((-((n + 1 : ℝ)) * finiteShannonEntropy τ : ℝ) : EReal)) := by
          rw [← EReal.coe_neg, ← EReal.coe_mul]
        rw [hpi, heq, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [Measure.pi_singleton, ENNReal.toReal_prod] at hreal
      exact hreal
    have hsum_le :
        ((typeClass n τ).ncard : ℝ) * Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τ) ≤ 1 := by
      calc ((typeClass n τ).ncard : ℝ) * Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τ)
          = (hfin.toFinset.card : ℝ) * Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τ) := by
              rw [Set.ncard_eq_toFinset_card _ hfin]
        _ = ∑ x ∈ hfin.toFinset, ∏ i : Fin (n + 1), probToVec τ (x i) := by
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x : Fin (n + 1) → α, ∏ i : Fin (n + 1), probToVec τ (x i) :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦
                Finset.prod_nonneg fun i _ ↦ probToVec_nonneg τ (x i)
        _ = ∏ _i : Fin (n + 1), ∑ a : α, probToVec τ a :=
              (Fintype.prod_sum fun (_ : Fin (n + 1)) (a : α) ↦ probToVec τ a).symm
        _ = 1 := by
              rw [Finset.prod_const, Finset.card_fin, probToVec_sum_eq_one τ, one_pow]
    have hexp_pos : 0 < Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τ) := Real.exp_pos _
    rw [← le_div_iff₀ hexp_pos, one_div, ← Real.exp_neg] at hsum_le
    refine hsum_le.trans_eq (congrArg Real.exp ?_)
    ring

/-- Upper bound on the number of sequences whose empirical vector lies in `vecTypicalSet p δ`. -/
theorem card_filter_vecTypicalSet_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (p : α → ℝ) (δ Hbound : ℝ)
    (hH : ∀ w ∈ simplexSet α ∩ vecTypicalSet p δ, vecEntropy w ≤ Hbound) :
    ({x : Fin (n + 1) → α |
        probToVec (empiricalMeasureOfFintype x) ∈ vecTypicalSet p δ}.ncard : ℝ) ≤
      ((n + 2 : ℝ) ^ Fintype.card α) * Real.exp ((n + 1 : ℝ) * Hbound) := by
  classical
  let S : Set (Fin (n + 1) → α) :=
    {x : Fin (n + 1) → α | probToVec (empiricalMeasureOfFintype x) ∈ vecTypicalSet p δ}
  have hS_fin : S.Finite := Set.toFinite S
  let R := (finite_empiricalTypes (α := α) n).toFinset
  let T := R.filter fun τ : ProbabilityMeasure α ↦ probToVec τ ∈ vecTypicalSet p δ
  have hsub : hS_fin.toFinset ⊆
      T.biUnion fun τ ↦ (Set.toFinite (typeClass n τ)).toFinset := by
    intro x hx
    have hxS : probToVec (empiricalMeasureOfFintype x) ∈ vecTypicalSet p δ :=
      hS_fin.mem_toFinset.mp hx
    refine Finset.mem_biUnion.mpr ⟨empiricalMeasureOfFintype x, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨(finite_empiricalTypes n).mem_toFinset.mpr ⟨x, rfl⟩, hxS⟩
    · exact (Set.toFinite _).mem_toFinset.mpr rfl
  have hcard1 :
      hS_fin.toFinset.card ≤
      ∑ τ ∈ T, (Set.toFinite (typeClass n τ)).toFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ τ ∈ T,
      ((Set.toFinite (typeClass n τ)).toFinset.card : ℝ) ≤
        Real.exp ((n + 1 : ℝ) * Hbound) := by
    intro τ hτ
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine (card_typeClass_le_exp n τ).trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hH (probToVec τ) ⟨probToVec_mem_simplexSet τ, (Finset.mem_filter.mp hτ).2⟩
  calc (S.ncard : ℝ)
      = (hS_fin.toFinset.card : ℝ) := by rw [Set.ncard_eq_toFinset_card _ hS_fin]
    _ ≤ ∑ τ ∈ T, ((Set.toFinite (typeClass n τ)).toFinset.card : ℝ) := by exact_mod_cast hcard1
    _ ≤ ∑ _τ ∈ T, Real.exp ((n + 1 : ℝ) * Hbound) := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * Real.exp ((n + 1 : ℝ) * Hbound) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 2 : ℝ) ^ Fintype.card α) * Real.exp ((n + 1 : ℝ) * Hbound) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hT : T.card ≤ R.card := Finset.card_filter_le _ _
          have hR := (ncard_empiricalTypes_bounds (α := α) n).2
          rw [Set.ncard_eq_toFinset_card _ (finite_empiricalTypes n)] at hR
          exact_mod_cast hT.trans hR

/-- Conditional type-class fiber cardinality bound for a fixed `y : Fin (n + 1) → Y` and joint
type `σ`. -/
theorem card_filter_empiricalMeasure_prod_le {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (y : Fin (n + 1) → Y) (σ : ProbabilityMeasure (X × Y)) :
    ({x : Fin (n + 1) → X |
        empiricalMeasureOfFintype (fun i ↦ (x i, y i)) = σ}.ncard : ℝ) ≤
      Real.exp ((n + 1 : ℝ) *
        (finiteShannonEntropy σ - finiteShannonEntropy (empiricalMeasureOfFintype y))) := by
  classical
  let S : Set (Fin (n + 1) → X) :=
    {x : Fin (n + 1) → X | empiricalMeasureOfFintype (fun i ↦ (x i, y i)) = σ}
  have hS_fin : S.Finite := Set.toFinite S
  let F := hS_fin.toFinset
  rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
  · rw [Set.ncard_eq_toFinset_card _ hS_fin]
    change (F.card : ℝ) ≤ _
    rw [hF, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hσ_eq : empiricalMeasureOfFintype (fun i ↦ (x₀ i, y i)) = σ :=
      hS_fin.mem_toFinset.mp hx₀
    let τy := empiricalMeasureOfFintype y
    have hmarg : ∀ b : Y, ∑ a : X, probToVec σ (a, b) = probToVec τy b := fun b ↦ by
      rw [← hσ_eq]
      exact probToVec_empiricalMeasureOfFintype_snd x₀ y b
    have hterm_eq : ∀ x ∈ F,
        (∏ i : Fin (n + 1), probToVec σ (x i, y i)) =
          Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy σ) := by
      intro x hx
      have hxy : empiricalMeasureOfFintype (fun i ↦ (x i, y i)) = σ :=
        hS_fin.mem_toFinset.mp hx
      have hac :
          (empiricalMeasureOfFintype (fun i ↦ (x i, y i)) : Measure (X × Y)) ≪
            (σ : Measure (X × Y)) := by
        rw [hxy]
      have hpi := (pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate σ hac).2
      rw [hxy, sanovRate_self, EReal.coe_ennreal_zero, add_zero] at hpi
      have hreal :
          ((Measure.pi fun _ : Fin (n + 1) ↦ (σ : Measure (X × Y)))
            {fun i ↦ (x i, y i)}).toReal =
          Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy σ) := by
        have heq : (-((n + 1 : ℝ) : EReal) * (finiteShannonEntropy σ : EReal)) =
            (((-((n + 1 : ℝ)) * finiteShannonEntropy σ : ℝ) : EReal)) := by
          rw [← EReal.coe_neg, ← EReal.coe_mul]
        rw [hpi, heq, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [Measure.pi_singleton, ENNReal.toReal_prod] at hreal
      exact hreal
    have hy_eq :
        (∏ i : Fin (n + 1), probToVec τy (y i)) =
          Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τy) := by
      have hpi := (pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate τy
        Measure.AbsolutelyContinuous.rfl).2
      rw [sanovRate_self, EReal.coe_ennreal_zero, add_zero] at hpi
      have hreal :
          ((Measure.pi fun _ : Fin (n + 1) ↦ (τy : Measure Y)) {y}).toReal =
          Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τy) := by
        have heq : (-((n + 1 : ℝ) : EReal) * (finiteShannonEntropy τy : EReal)) =
            (((-((n + 1 : ℝ)) * finiteShannonEntropy τy : ℝ) : EReal)) := by
          rw [← EReal.coe_neg, ← EReal.coe_mul]
        rw [hpi, heq, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [Measure.pi_singleton, ENNReal.toReal_prod] at hreal
      exact hreal
    have hsum_le :
        (S.ncard : ℝ) * Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy σ) ≤
          Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τy) := by
      calc (S.ncard : ℝ) * Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy σ)
          = (F.card : ℝ) * Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy σ) := by
              rw [Set.ncard_eq_toFinset_card _ hS_fin]
        _ = ∑ x ∈ F, ∏ i : Fin (n + 1), probToVec σ (x i, y i) := by
              rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x : Fin (n + 1) → X, ∏ i : Fin (n + 1), probToVec σ (x i, y i) :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦
                Finset.prod_nonneg fun i _ ↦ probToVec_nonneg σ (x i, y i)
        _ = ∏ i : Fin (n + 1), ∑ a : X, probToVec σ (a, y i) :=
              (Fintype.prod_sum fun (i : Fin (n + 1)) (a : X) ↦ probToVec σ (a, y i)).symm
        _ = ∏ i : Fin (n + 1), probToVec τy (y i) :=
              Finset.prod_congr rfl fun i _ ↦ hmarg (y i)
        _ = Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy τy) := hy_eq
    have hexp_pos : 0 < Real.exp (-((n + 1 : ℝ)) * finiteShannonEntropy σ) := Real.exp_pos _
    rw [← le_div_iff₀ hexp_pos, ← Real.exp_sub] at hsum_le
    refine hsum_le.trans_eq (congrArg Real.exp ?_)
    ring

/-- Upper bound on the number of `x' : Fin (n + 1) → X` whose joint empirical entropy with `y` is
at most `Hbound`. -/
theorem card_filter_jointEntropy_le {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty (X × Y)] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) (y : Fin (n + 1) → Y) (Hbound : ℝ) :
    ({x' : Fin (n + 1) → X |
        finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤ Hbound}.ncard :
        ℝ) ≤
      ((n + 2 : ℝ) ^ Fintype.card (X × Y)) *
        Real.exp ((n + 1 : ℝ) * (Hbound - finiteShannonEntropy (empiricalMeasureOfFintype y))) := by
  classical
  let S : Set (Fin (n + 1) → X) :=
    {x' : Fin (n + 1) → X |
      finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤ Hbound}
  have hS_fin : S.Finite := Set.toFinite S
  let R := (finite_empiricalTypes (α := X × Y) n).toFinset
  let T := R.filter fun σ : ProbabilityMeasure (X × Y) ↦ finiteShannonEntropy σ ≤ Hbound
  have hsub : hS_fin.toFinset ⊆
      T.biUnion fun σ ↦
        (Set.toFinite {x' : Fin (n + 1) → X |
          empiricalMeasureOfFintype (fun i ↦ (x' i, y i)) = σ}).toFinset := by
    intro x' hx'
    have hx'S : finiteShannonEntropy (empiricalMeasureOfFintype (fun i ↦ (x' i, y i))) ≤ Hbound :=
      hS_fin.mem_toFinset.mp hx'
    refine Finset.mem_biUnion.mpr
      ⟨empiricalMeasureOfFintype (fun i ↦ (x' i, y i)), ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨(finite_empiricalTypes n).mem_toFinset.mpr ⟨_, rfl⟩, hx'S⟩
    · exact (Set.toFinite _).mem_toFinset.mpr rfl
  have hcard1 :
      hS_fin.toFinset.card ≤
      ∑ σ ∈ T,
        (Set.toFinite {x' : Fin (n + 1) → X |
          empiricalMeasureOfFintype (fun i ↦ (x' i, y i)) = σ}).toFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ σ ∈ T,
      ((Set.toFinite {x' : Fin (n + 1) → X |
          empiricalMeasureOfFintype (fun i ↦ (x' i, y i)) = σ}).toFinset.card : ℝ) ≤
      Real.exp ((n + 1 : ℝ) * (Hbound - finiteShannonEntropy (empiricalMeasureOfFintype y))) := by
    intro σ hσ
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine (card_filter_empiricalMeasure_prod_le y σ).trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sub_le_sub_right (Finset.mem_filter.mp hσ).2 _
  calc (S.ncard : ℝ)
      = (hS_fin.toFinset.card : ℝ) := by rw [Set.ncard_eq_toFinset_card _ hS_fin]
    _ ≤ ∑ σ ∈ T,
          ((Set.toFinite {x' : Fin (n + 1) → X |
              empiricalMeasureOfFintype (fun i ↦ (x' i, y i)) = σ}).toFinset.card : ℝ) := by
          exact_mod_cast hcard1
    _ ≤ ∑ _σ ∈ T, Real.exp ((n + 1 : ℝ) *
          (Hbound - finiteShannonEntropy (empiricalMeasureOfFintype y))) :=
          Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * Real.exp ((n + 1 : ℝ) *
          (Hbound - finiteShannonEntropy (empiricalMeasureOfFintype y))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp ((n + 1 : ℝ) *
          (Hbound - finiteShannonEntropy (empiricalMeasureOfFintype y))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hT : T.card ≤ R.card := Finset.card_filter_le _ _
          have hR := (ncard_empiricalTypes_bounds (α := X × Y) n).2
          rw [Set.ncard_eq_toFinset_card _ (finite_empiricalTypes n)] at hR
          exact_mod_cast hT.trans hR

/-- Real-valued single type-class probability upper bound from
`ENNReal.ofReal L ≤ sanovRate μ ν`. -/
theorem toReal_pi_typeClass_le_exp {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : ProbabilityMeasure α) (n : ℕ)
    {L : ℝ} (hL : ENNReal.ofReal L ≤ sanovRate μ ν) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν)).toReal ≤
      Real.exp (-((n + 1 : ℝ)) * L) := by
  have hpi := pi_typeClass_le_exp_neg_mul_sanovRate μ ν n
  have hL_ereal : ((L : ℝ) : EReal) ≤ (sanovRate μ ν : EReal) := by
    refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hL)
    rcases le_total 0 L with h0 | h0
    · rw [EReal.coe_ennreal_ofReal, max_eq_left h0]
    · rw [ENNReal.ofReal_of_nonpos h0, EReal.coe_ennreal_zero]
      exact EReal.coe_le_coe_iff.mpr h0
  have hmul : -((n + 1 : ℝ) : EReal) * (sanovRate μ ν : EReal) ≤
      (((-((n + 1 : ℝ)) * L : ℝ) : EReal)) := by
    rw [show (((-((n + 1 : ℝ)) * L : ℝ) : EReal)) = -((n + 1 : ℝ) : EReal) * ((L : ℝ) : EReal) by
      rw [← EReal.coe_neg, ← EReal.coe_mul]]
    rw [mul_comm (-((n + 1 : ℝ) : EReal)) (sanovRate μ ν : EReal),
      mul_comm (-((n + 1 : ℝ) : EReal)) ((L : ℝ) : EReal)]
    exact EReal.mul_le_mul_of_nonpos_right hL_ereal
      (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
  have hbound : Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν) ≤
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * L)) := by
    rw [← EReal.exp_coe]
    exact hpi.trans (EReal.exp_monotone hmul)
  have htot := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at htot

end TypicalityAndSimplex

end PaperLib.InformationTheory

end
